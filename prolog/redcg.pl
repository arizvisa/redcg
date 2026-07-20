:- module(redcg, [
    op(1200, xfx, '-->>'),      % EDCG rule operator (mirrors EDCG)
    op(1200, xfx, '==>>'),      % reserved (SSU variant) — not yet implemented
    redcg_import_sentinel/0
]).

/** <module> redcg — EDCG-compatible front-end over a record-threaded back-end

Write multi-accumulator predicates in EDCG's surface syntax — the declarations
`redcg:acc_info/5`, `redcg:pass_info/1`, `redcg:pred_info/3` and `-->>` rules
with `[Term]:Acc` (accumulate), bare `[Term]` (accumulate onto the built-in
`dcg` list), `X/Acc` (read current), `Acc/X` (read final), `X/Acc/Y` (read both)
and `insert/2` — but have them expand onto Peter Ludemann's record-threading
technique: all hidden state is packed into a single `:- record` term
(library(record)) threaded through one hidden In/Out pair, with every field
read/write inlined to plain unification at expansion time.

**Backwards compatibility with library(edcg).** An EDCG program should run under
redcg by swapping `library(edcg)` for `library(redcg)` and the `edcg:`
declaration prefix for `redcg:`. redcg matches EDCG on: the built-in `dcg`
accumulator, bare-list terminals, the `[T]:Acc` / `X/Acc` / `Acc/X` / `X/Acc/Y`
/ `insert/2` operators, cuts and `{}` in bodies, arbitrary-arity base
predicates, and the per-accumulator `In`/`Out` public-argument convention
(accumulator = +2 args, passed arg = +1, in `pred_info` order). Accumulator
*direction* follows your `acc_info/5` declaration positionally, exactly as EDCG.

Like EDCG, this module *exports nothing* but its operators and the opt-in
sentinel. Declarations are `redcg:`-qualified multifile facts:

```
redcg:acc_info(count, X, In, Out, plus(X, In, Out)).
redcg:pass_info(limit).
redcg:pred_info(sum_e, 1, [count]).
```

Enable expansion in a module by importing this one (`:- use_module(library(redcg))`);
the import is the opt-in signal, exactly as EDCG uses its own sentinel.

See README.md for the design write-up and the honest EDCG-vs-record benchmark.
*/

:- use_module(library(record)).
:- use_module(library(lists), [nth1/3, append/3]).

% ---- user-facing declaration hooks (multifile, `redcg:`-qualified) ----------
% EDCG-style contract: users add facts with the redcg: prefix. Declared
% multifile so a client file can contribute them; zero clauses fail cleanly.

:- multifile
    acc_info/5,          % acc_info(Name, Term, Left, Right, Joiner)
    pass_info/1,         % pass_info(Name)
    pred_info/3.         % pred_info(Name, BaseArity, HiddenList)

% ---- built-in accumulators (EDCG parity) ------------------------------------
% `dcg` is the standard DCG list accumulator, always available (as in EDCG):
% threading Left = [Term|Right] builds the list in forward order.
builtin_acc_info(dcg, T, S0, S, S0 = [T|S]).

% acc_lookup/5: resolve a name against user acc_info first, then the built-ins.
acc_lookup(Name, Term, Left, Right, Joiner) :-
    ( acc_info(Name, Term, Left, Right, Joiner) *-> true
    ; builtin_acc_info(Name, Term, Left, Right, Joiner) ).

% is_acc/1: is Name an accumulator (user-declared or built-in)?
is_acc(Name) :- acc_info(Name, _,_,_,_), !.
is_acc(Name) :- builtin_acc_info(Name, _,_,_,_).

% ---- per-source-file expansion state ----------------------------------------
% Keyed by source file so a re-consult re-emits the record directive + wrappers
% (a persistent flag would survive reload and leave wrappers missing).

:- dynamic record_emitted/1.     % record_emitted(SourceFile)
:- dynamic wrapper_done/3.        % wrapper_done(SourceFile, Name, BaseArity)

% Reset this file's emission state at the start of every (re)load. NOT gated on
% wants_expansion: begin_of_file fires BEFORE the client's use_module(library(redcg))
% runs, so the sentinel isn't visible yet. Resetting a non-redcg file's (absent)
% flags is a harmless no-op, and guarantees a clean slate on every re-consult.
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
% Derived from the declared facts plus the built-in `dcg`, recomputed each
% expansion. sort/2 makes the layout deterministic and order-independent; the
% only requirement is that every rule in a file sees the same declarations.

field_order(Fields) :-
    findall(A, acc_info(A,_,_,_,_), As0),
    findall(P, pass_info(P),        Ps0),
    sort([dcg|As0], As),           % `dcg` is always an available accumulator
    sort(Ps0, Ps),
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
    % S is the clause-final record; Acc/X and X/Acc/Y read their final values
    % from it. (It is the same variable threaded out of the last body goal.)
    expand_body(B, S0, S, S, Fields, TBody),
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
    ( is_acc(Nm) ->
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

% ---- body expansion ---------------------------------------------------------
% expand_body(+Body, +Sin, -Sout, +SFinal, +Fields, -Goal)
%   Sin/Sout : the record threaded through this goal.
%   SFinal   : the clause-final record (constant across the clause) — the source
%              of an accumulator's "final" value for Acc/X and X/Acc/Y.

expand_body((A, B), Sin, Sout, SF, F, (GA, GB)) :- !,
    expand_body(A, Sin, Smid, SF, F, GA),
    expand_body(B, Smid, Sout, SF, F, GB).
% If-then-else and disjunction: each arm may advance the record differently, so
% each threads to its OWN fresh output var and is reconciled to the shared Sout
% by a RUNTIME `Sout = SbranchOut` goal. Sharing one Sout term across arms at
% expansion time would wrongly cross-link their field vars — the exact hazard
% EDCG's `_merge_acc` exists to handle.
expand_body((C -> T ; E), Sin, Sout, SF, F, (GC -> GT2 ; GE2)) :- !,
    expand_body(C, Sin, Sc, SF, F, GC),
    expand_body(T, Sc, St, SF, F, GT), close_branch(St, Sout, GT, GT2),
    expand_body(E, Sin, Se, SF, F, GE), close_branch(Se, Sout, GE, GE2).
expand_body((C *-> T ; E), Sin, Sout, SF, F, (GC *-> GT2 ; GE2)) :- !,
    expand_body(C, Sin, Sc, SF, F, GC),
    expand_body(T, Sc, St, SF, F, GT), close_branch(St, Sout, GT, GT2),
    expand_body(E, Sin, Se, SF, F, GE), close_branch(Se, Sout, GE, GE2).
expand_body((A ; B), Sin, Sout, SF, F, (GA2 ; GB2)) :- !,
    expand_body(A, Sin, Sa, SF, F, GA), close_branch(Sa, Sout, GA, GA2),
    expand_body(B, Sin, Sb, SF, F, GB), close_branch(Sb, Sout, GB, GB2).
expand_body((C -> T), Sin, Sout, SF, F, (GC -> GT)) :- !,
    expand_body(C, Sin, Sc, SF, F, GC),
    expand_body(T, Sc, Sout, SF, F, GT).
expand_body((\+ A), Sin, Sout, SF, F, (\+ GA)) :- !,
    Sout = Sin,
    expand_body(A, Sin, _, SF, F, GA).
expand_body(!, Sin, Sout, _SF, _F, !) :- !, Sout = Sin.       % cut: preserved literally
expand_body({G}, Sin, Sout, _SF, _F, G) :- !, Sout = Sin.     % {Goal}: no threading
expand_body([], Sin, Sout, _SF, _F, true) :- !, Sout = Sin.   % empty terminal
% bare list terminal => accumulate onto the built-in `dcg` accumulator (EDCG).
expand_body(List, Sin, Sout, _SF, F, Goal) :-
    is_list(List), List \== [], !,
    accumulate_list(List, dcg, Sin, Sout, F, Goal).
expand_body(insert(L,R):Acc, Sin, Sout, _SF, F, Goal) :-
    atom(Acc), is_acc(Acc), !,                           % insert(Left,Right):Acc endpoints
    insert_acc(Acc, L, R, Sin, Sout, F, Goal).
expand_body(insert(L,R), Sin, Sout, _SF, F, Goal) :- !,  % bare insert => dcg
    insert_acc(dcg, L, R, Sin, Sout, F, Goal).
expand_body(List:Acc, Sin, Sout, _SF, F, Goal) :-
    is_list(List), !,                                    % [Term,...]:Acc -> accumulate
    accumulate_list(List, Acc, Sin, Sout, F, Goal).
expand_body(X/Acc/Y, Sin, Sout, SF, F, (GC, GFin)) :-
    atom(Acc), is_acc(Acc), !,                           % X/Acc/Y: read current AND final
    Sout = Sin,
    read_field(Acc, Sin, X, F, GC),
    read_field(Acc, SF,  Y, F, GFin).
expand_body(V/Name, Sin, Sout, _SF, F, Goal) :-
    atom(Name), ( is_acc(Name) ; pass_info(Name) ), !,   % V/Acc or V/Pass: read current
    Sout = Sin,
    read_field(Name, Sin, V, F, Goal).
expand_body(Name/V, Sin, Sout, SF, F, Goal) :-
    atom(Name), is_acc(Name), !,                         % Acc/X: read FINAL value
    Sout = Sin,
    read_field(Name, SF, V, F, Goal).
expand_body(G, Sin, Sout, _SF, _F, GT) :-
    functor(G, Nm, Ar),
    pred_info(Nm, Ar, _), !,                             % hidden-param predicate call
    internal_name(Nm, INm),
    G =.. [Nm | Args],
    G2 =.. [INm | Args],
    add_state_pair(G2, Sin, Sout, GT).
expand_body(G, Sin, Sout, _SF, _F, G) :- Sout = Sin.     % plain goal, no threading

% close a branch: reconcile the branch's own output record Sbr to the shared
% Sout via a runtime unification appended to the branch goal.
close_branch(Sbr, Sout, G, (G, Sout = Sbr)).

% accumulate each element of List into accumulator Acc, threading the record.
accumulate_list(List, Acc, Sin, Sout, Fields, Goal) :-
    ( is_acc(Acc) -> true
    ; throw(error(redcg(unknown_accumulator(Acc)), _)) ),
    nth1(P, Fields, Acc), !,
    read_field_at(P, Fields, Sin, In0),                  % current value
    chain_joiner(List, Acc, In0, InN, Joiners),
    set_field_at(P, Fields, Sin, Sout, InN),             % rebuild record w/ new value
    Goal = Joiners.

chain_joiner([], _, In, In, true).
chain_joiner([E|Es], Acc, In0, InN, (J, Js)) :-
    acc_lookup(Acc, TermT, LeftT, RightT, JoinerT),
    copy_term(acc(TermT,LeftT,RightT,JoinerT), acc(TermC,LeftC,RightC,JoinerC)),
    TermC = E, LeftC = In0, RightC = In1,
    J = JoinerC,
    chain_joiner(Es, Acc, In1, InN, Js).

% insert(Left,Right):Acc — Left unifies with the accumulator's current value,
% Right becomes the new value. Mirrors EDCG's insert/2 for endpoint control.
insert_acc(Acc, Left, Right, Sin, Sout, Fields, (Left = In0)) :-
    ( is_acc(Acc) -> true
    ; throw(error(redcg(unknown_accumulator(Acc)), _)) ),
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
