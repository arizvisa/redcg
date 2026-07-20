:- module(redcg, [
    op(1200, xfx, '-->>'),      % EDCG rule operator (mirrors EDCG)
    op(1200, xfx, '==>>'),      % reserved (SSU variant) — not yet implemented
    redcg_import_sentinel/0
]).

/** <module> redcg — EDCG front-end over a record-threaded (Ludemann) back-end

Write multi-accumulator predicates in *exactly* EDCG's surface syntax — the
declarations `redcg:acc_info/5`, `redcg:pass_info/1`, `redcg:pred_info/3` and
`-->>` rules with `Term:Acc` (accumulate) and `V/Acc` (read) — but have them
expand onto Peter Ludemann's record-threading technique: all hidden state is
packed into a single `:- record` term (library(record)) threaded through one
hidden In/Out pair, with every field read/write inlined to plain unification at
expansion time (the outcome Ludemann gets from `goal_expansion`).

Like EDCG, this module *exports nothing* but its operators and the opt-in
sentinel. You declare accumulators/passed-args/predicates with the `redcg:`
module prefix, as multifile facts:

```
:- redcg:acc_info(count, X, In, Out, plus(X, In, Out)).
:- redcg:pass_info(limit).
:- redcg:pred_info(sum_e, 1, [count]).
```

The *public* calling convention is EDCG's: each predicate gets per-accumulator
`In`/`Out` argument pairs appended (an accumulator adds 2, a passed arg adds 1),
so `sum_e([10,20,30], 0, Total)` works just as under `library(edcg)`. A generated
wrapper packs those seeds into the state record, runs the record-threaded inner
predicate, and unpacks the results.

Enable expansion in a module by importing this one (`:- use_module(library(redcg))`);
the import is the opt-in signal, exactly as EDCG uses its own sentinel.

See README.md for the design write-up, the honest EDCG-vs-record benchmark, and
the deliberate limits (single shared record layout per file; `X/Acc/Y` and
`Acc/X` difference-list reads are unsupported).
*/

:- use_module(library(record)).
:- use_module(library(lists), [member/2, nth1/3, append/3]).

% ---- user-facing declaration hooks (multifile, `redcg:`-qualified) ----------
% These are the EDCG-style contract: users add clauses/facts with the redcg:
% prefix. Declared multifile so a client file can contribute them; zero clauses
% fail cleanly (verified), which is what the expansion probes rely on.

:- multifile
    acc_info/5,          % acc_info(Name, Term, In, Out, Joiner)
    pass_info/1,         % pass_info(Name)
    pred_info/3.         % pred_info(Name, BaseArity, HiddenList)

% ---- per-source-file expansion state ----------------------------------------
% Keyed by source file so a re-consult re-emits the record directive + wrappers
% (a persistent flag would survive reload and leave wrappers missing — verified).

:- dynamic record_emitted/1.     % record_emitted(SourceFile)
:- dynamic wrapper_done/3.        % wrapper_done(SourceFile, Name, BaseArity)

% Reset this file's emission state at the start of every (re)load. NOT gated on
% wants_expansion: begin_of_file fires BEFORE the client's use_module(library(redcg))
% runs, so the sentinel isn't visible yet. Resetting a non-redcg file's (absent)
% flags is a harmless no-op, and this guarantees a clean slate on every re-consult.
user:term_expansion(begin_of_file, _) :-
    prolog_load_context(source, File),
    retractall(record_emitted(File)),
    retractall(wrapper_done(File, _, _)),
    fail.                          % never consume begin_of_file

redcg_import_sentinel.

% opt-in detection: only expand in modules that imported us
wants_expansion :-
    prolog_load_context(module, M),
    M \== redcg,
    predicate_property(M:redcg_import_sentinel, imported_from(redcg)).

% ---- field layout -----------------------------------------------------------
% Derived from the declared facts, recomputed each expansion (no imperative
% accumulation): all accumulators first, then passed args. sort/2 makes the
% layout deterministic and independent of clause/load order — the only
% requirement is that every rule in a file sees the same set of declarations.

field_order(Fields) :-
    findall(A, acc_info(A,_,_,_,_), As0),  sort(As0, As),
    findall(P, pass_info(P),        Ps0),  sort(Ps0, Ps),
    append(As, Ps, Fields).

% ---- clause expansion -------------------------------------------------------

user:term_expansion((H -->> B), Clauses) :-
    wants_expansion,
    expand_rule(H, B, Clauses).

expand_rule(H, B, Clauses) :-
    functor(H, Name, BaseArity),
    ( pred_info(Name, BaseArity, Hidden) -> true
    ; throw(error(redcg(no_pred_info(Name/BaseArity)), _)) ),
    field_order(Fields),
    H =.. [Name | BaseArgs],
    internal_name(Name, IName),
    IHead =.. [IName | BaseArgs],
    add_state_pair(IHead, S0, S, IHeadS),
    expand_body(B, S0, S, Fields, TBody),
    Clause = (IHeadS :- TBody),
    preamble(Name, BaseArity, Hidden, Fields, Pre),
    append(Pre, [Clause], Clauses).

internal_name(Name, IName) :- atom_concat('$redcg$', Name, IName).

add_state_pair(Goal, S0, S, GoalS) :-
    Goal =.. L,
    append(L, [S0, S], L2),
    GoalS =.. L2.

% Emit (once per file) the :- record directive, and (once per file per
% predicate) the public EDCG-arity wrapper.
preamble(Name, BaseArity, Hidden, Fields, Pre) :-
    prolog_load_context(source, File),
    ( record_emitted(File) -> RecPre = []
    ; assertz(record_emitted(File)),
      record_directive(Fields, RecDir),
      RecPre = [RecDir] ),
    ( wrapper_done(File, Name, BaseArity) -> WPre = []
    ; assertz(wrapper_done(File, Name, BaseArity)),
      wrapper_clause(Name, BaseArity, Hidden, Wrapper),
      WPre = [Wrapper] ),
    append(RecPre, WPre, Pre).

record_directive(Fields, (:- record RecSpec)) :-
    RecSpec =.. [redcg_state | Fields].   % fields, no type/default => unbound if unset

% public wrapper: sum_e(Base..., CountIn, CountOut) :-
%   make_redcg_state([count(CountIn)], S0), '$redcg$sum_e'(Base..., S0, S),
%   redcg_state_count(S, CountOut).
wrapper_clause(Name, BaseArity, Hidden, Wrapper) :-
    length(BaseArgs, BaseArity),
    hidden_public_args(Hidden, PubArgs, SeedPairs, OutGoals),
    append(BaseArgs, PubArgs, PubAll),
    Head =.. [Name | PubAll],
    internal_name(Name, IName),
    ICall0 =.. [IName | BaseArgs],
    add_state_pair(ICall0, S0, S, ICall),
    ( SeedPairs == [] -> MakeGoal = (S0 = _) ; MakeGoal = make_redcg_state(SeedPairs, S0) ),
    bind_out_goals(OutGoals, S, OutConj),
    Wrapper = (Head :- MakeGoal, ICall, OutConj).

% For each hidden param: acc => [In,Out] public args, seed In, read Out from S.
%                        pass => [In] public arg, seed In, no output.
hidden_public_args([], [], [], []).
hidden_public_args([Nm|T], Pub, Seeds, Outs) :-
    ( acc_info(Nm, _,_,_,_) ->
        Seed =.. [Nm, In], Pub = [In,Out|PubT], Seeds = [Seed|SeedsT],
        Outs = [out(Nm,Out)|OutsT]
    ; pass_info(Nm) ->
        Seed =.. [Nm, In], Pub = [In|PubT], Seeds = [Seed|SeedsT], Outs = OutsT
    ; throw(error(redcg(unknown_hidden(Nm)), _))
    ),
    hidden_public_args(T, PubT, SeedsT, OutsT).

bind_out_goals([], _, true).
bind_out_goals([out(Nm,Var)|T], S, (Get, Rest)) :-
    atom_concat(redcg_state_, Nm, Getter),
    Get =.. [Getter, S, Var],
    bind_out_goals(T, S, Rest).

% ---- body expansion (record threaded as S_in -> S_out) ----------------------

% expand_body(+Body, +Sin, +Sout, +Fields, -Goal)
expand_body((A, B), Sin, Sout, F, (GA, GB)) :- !,
    expand_body(A, Sin, Smid, F, GA),
    expand_body(B, Smid, Sout, F, GB).
% If-then-else and disjunction: each arm may advance the record differently, so
% each threads to its OWN fresh output var and is reconciled to the shared Sout
% by a RUNTIME `Sout = SbranchOut` goal. Sharing one Sout term across arms at
% expansion time would wrongly cross-link their field vars — the exact hazard
% EDCG's `_merge_acc` exists to handle.
expand_body((C -> T ; E), Sin, Sout, F, (GC -> GT2 ; GE2)) :- !,
    expand_body(C, Sin, Sc, F, GC),
    expand_body(T, Sc, St, F, GT), close_branch(St, Sout, GT, GT2),
    expand_body(E, Sin, Se, F, GE), close_branch(Se, Sout, GE, GE2).
expand_body((C *-> T ; E), Sin, Sout, F, (GC *-> GT2 ; GE2)) :- !,
    expand_body(C, Sin, Sc, F, GC),
    expand_body(T, Sc, St, F, GT), close_branch(St, Sout, GT, GT2),
    expand_body(E, Sin, Se, F, GE), close_branch(Se, Sout, GE, GE2).
expand_body((A ; B), Sin, Sout, F, (GA2 ; GB2)) :- !,
    expand_body(A, Sin, Sa, F, GA), close_branch(Sa, Sout, GA, GA2),
    expand_body(B, Sin, Sb, F, GB), close_branch(Sb, Sout, GB, GB2).
expand_body((C -> T), Sin, Sout, F, (GC -> GT)) :- !,
    expand_body(C, Sin, Sc, F, GC),
    expand_body(T, Sc, Sout, F, GT).
expand_body((\+ A), Sin, Sout, F, (\+ GA)) :- !,
    Sout = Sin,
    expand_body(A, Sin, _, F, GA).
expand_body({G}, Sin, Sout, _, G) :- !, Sout = Sin.
expand_body([], Sin, Sout, _, true) :- !, Sout = Sin.   % empty step, no accumulation
expand_body(List, Sin, _Sout, F, _Goal) :-
    is_list(List), List \== [], !,                       % a bare list has no accumulator
    _ = Sin, _ = F,
    throw(error(redcg(bare_list_needs_acc(List)), _)).
expand_body(insert(L,R):Acc, Sin, Sout, F, Goal) :-
    atom(Acc), acc_info(Acc,_,_,_,_), !,                 % insert(Left,Right):Acc endpoints
    insert_acc(Acc, L, R, Sin, Sout, F, Goal).
expand_body(List:Acc, Sin, Sout, F, Goal) :-
    is_list(List), !,                                    % [Term,...]:Acc -> accumulate
    accumulate_list(List, Acc, Sin, Sout, F, Goal).
expand_body(V/Acc/V2, _Sin, _Sout, _F, _Goal) :-
    atom(Acc), acc_info(Acc,_,_,_,_), !,                 % X/Acc/Y spanning read (unsupported)
    throw(error(redcg(unsupported_span(V/Acc/V2)), _)).
expand_body(V/Name, Sin, Sout, F, Goal) :-
    atom(Name), ( acc_info(Name,_,_,_,_) ; pass_info(Name) ), !,  % V/Acc or V/Pass: read current
    Sout = Sin,
    read_field(Name, Sin, V, F, Goal).
expand_body(Name/V, _Sin, _Sout, _F, _Goal) :-
    atom(Name), acc_info(Name,_,_,_,_), !,               % Acc/X read-final (unsupported)
    throw(error(redcg(unsupported_final(Name/V)), _)).
expand_body(G, Sin, Sout, _, GT) :-
    functor(G, Nm, Ar),
    pred_info(Nm, Ar, _), !,                             % hidden-param predicate call
    internal_name(Nm, INm),
    G =.. [Nm | Args],
    G2 =.. [INm | Args],
    add_state_pair(G2, Sin, Sout, GT).
expand_body(G, Sin, Sout, _, G) :- Sout = Sin.           % plain goal, no threading

% close a branch: reconcile the branch's own output record Sbr to the shared
% Sout via a runtime unification appended to the branch goal.
close_branch(Sbr, Sout, G, (G, Sout = Sbr)).

% accumulate each element of List into accumulator Acc, threading the record.
accumulate_list(List, Acc, Sin, Sout, Fields, Goal) :-
    ( acc_info(Acc, _,_,_,_) -> true
    ; throw(error(redcg(unknown_accumulator(Acc)), _)) ),
    nth1(P, Fields, Acc), !,
    read_field_at(P, Fields, Sin, In0),                  % current value
    chain_joiner(List, Acc, In0, InN, Joiners),
    set_field_at(P, Fields, Sin, Sout, InN),             % rebuild record w/ new value
    Goal = Joiners.

chain_joiner([], _, In, In, true).
chain_joiner([E|Es], Acc, In0, InN, (J, Js)) :-
    acc_info(Acc, TermT, InT, OutT, JoinerT),
    copy_term(acc(TermT,InT,OutT,JoinerT), acc(TermC,InC,OutC,JoinerC)),
    TermC = E, InC = In0, OutC = In1,
    J = JoinerC,
    chain_joiner(Es, Acc, In1, InN, Js).

% insert(Left,Right):Acc — Left unifies with the accumulator's current value,
% Right becomes the new value. Mirrors EDCG's insert/2 for endpoint control.
insert_acc(Acc, Left, Right, Sin, Sout, Fields, (Left = In0)) :-
    nth1(P, Fields, Acc), !,
    read_field_at(P, Fields, Sin, In0),
    set_field_at(P, Fields, Sin, Sout, Right).

% read the current value of a named field (no record advance)
read_field(Name, S, V, Fields, Goal) :-
    nth1(P, Fields, Name), !,
    read_field_at(P, Fields, S, V),
    Goal = true.

% read_field_at: unify V with position P of record S (S = redcg_state(...))
read_field_at(P, Fields, S, V) :-
    length(Fields, N),
    functor(S, redcg_state, N),
    arg(P, S, V).

% set_field_at: Sout is Sin with position P replaced by NewVal (rebuild compound)
set_field_at(P, Fields, Sin, Sout, NewVal) :-
    length(Fields, N),
    functor(Sin,  redcg_state, N),
    functor(Sout, redcg_state, N),
    set_args(1, N, P, Sin, Sout, NewVal).

set_args(I, N, _, _, _, _) :- I > N, !.
set_args(I, N, P, Sin, Sout, NewVal) :-
    ( I =:= P -> arg(I, Sout, NewVal)
    ; arg(I, Sin, A), arg(I, Sout, A) ),
    I1 is I + 1,
    set_args(I1, N, P, Sin, Sout, NewVal).

% ---- messages ---------------------------------------------------------------

:- multifile prolog:message//1.
prolog:message(error(redcg(Detail), _)) --> redcg_detail(Detail).
redcg_detail(no_pred_info(PI)) -->
    ['redcg: no pred_info/3 declared for ~w'-[PI]].
redcg_detail(unknown_hidden(N)) -->
    ['redcg: ~w is not a declared accumulator or passed argument'-[N]].
redcg_detail(unknown_accumulator(N)) -->
    ['redcg: ~w is not a declared accumulator'-[N]].
redcg_detail(bare_list_needs_acc(L)) -->
    ['redcg: bare list ~w in a body needs an explicit :Accumulator'-[L]].
redcg_detail(unsupported_span(T)) -->
    ['redcg: ~w (spanning X/Acc/Y read) is unsupported by the eager-record back-end'-[T]].
redcg_detail(unsupported_final(T)) -->
    ['redcg: ~w (read-final Acc/X) is unsupported by the eager-record back-end'-[T]].
