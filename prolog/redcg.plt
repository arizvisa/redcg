:- module(test_redcg_pack, []).
:- use_module(library(redcg)).      % opt-in: enables -->> expansion in THIS module
:- use_module(library(plunit)).

% ---- declarations: EDCG-style, but redcg:-qualified (module exports nothing) --
% NB: ALL acc_info/pass_info must precede the first -->> rule, because redcg
% emits one shared :- record at the first rule (EDCG's example files all do this).
redcg:acc_info(count, X, In, Out, plus(X, In, Out)).
redcg:acc_info(items, X, In, Out, Out = [X|In]).       % collecthead-style (reversed)
redcg:pass_info(limit).

% EDCG-compat fixtures: built-in dcg, arity-0, cut, reads, reversed move.
redcg:acc_info(adder, X, In, Out, plus(X, In, Out)).
redcg:acc_info(c,     X, In, Out, plus(X, In, Out)).
redcg:acc_info(move,  T, Out, In, Out = [T|In]).       % produce-style (reversed), like puzzle.pl

redcg:pred_info(sum_e, 1, [count]).
redcg:pred_info(tag_e, 1, [count, items, limit]).
redcg:pred_info(both_e, 1, [count, items]).
redcg:pred_info(seq,   0, [dcg]).
redcg:pred_info(len,   0, [adder, dcg]).
redcg:pred_info(reads, 4, [c]).
redcg:pred_info(gen,   0, [move]).

% ---- rules ------------------------------------------------------------------
sum_e([])    -->> [].
sum_e([H|T]) -->> [H]:count, sum_e(T).

tag_e([])    -->> [].
tag_e([H|T]) -->> L/limit,
                  ( { H < L } -> [1]:count, [H]:items ; [] ),
                  tag_e(T).

both_e([])    -->> [].
both_e([H|T]) -->> [H]:count, [H]:items, both_e(T).

% built-in dcg: bare [a]/[c] terminals + explicit [b]:dcg, forward order.
seq -->> [a], [b]:dcg, [c].

% arity-0 base pred, cut in body, recursion (EDCG synopsis shape).
len -->> [_], !, [1]:adder, len.
len -->> [].

% Cur = c now (0); after [5]:c, X2/c/Y2 reads current(5) and final(15);
% then [10]:c; Fin = c/Fin final value (15).
reads(Cur, Fin, Spc, Spf) -->>
    Cur/c,
    [5]:c,
    Spc/c/Spf,
    [10]:c,
    c/Fin.

% produce-style accumulator (Out/In reversed), forward-ordered output.
gen -->> [a]:move, [b]:move, [c]:move.

:- begin_tests(redcg).

test(sum_matches_edcg, [true(Total == 60)]) :-
    sum_e([10,20,30], 0, Total).

test(sum_empty, [true(Total == 0)]) :-
    sum_e([], 0, Total).

test(tag_ite_and_pass, [true(Count-Items == 3-[5,20,10])]) :-
    tag_e([10,30,20,40,5], 0, Count, [], Items, 25).

test(tag_all_below, [true(Count-Items == 3-[3,2,1])]) :-
    tag_e([1,2,3], 0, Count, [], Items, 100).

test(tag_none_below, [true(Count-Items == 0-[])]) :-
    tag_e([50,60], 0, Count, [], Items, 10).

test(two_accs, [true(C-I == 6-[3,2,1])]) :-
    both_e([1,2,3], 0, C, [], I).

test(qualified_decls_not_exported, [true(Exports == [])]) :-
    % redcg must export no user predicates — only its operators + sentinel.
    module_property(redcg, exports(Es)),
    exclude([P]>>member(P, [redcg_import_sentinel/0]), Es, Exports).

test(missing_pred_info_throws, [error(redcg(no_pred_info(oops/1)))]) :-
    % Expanding a -->> rule with no pred_info is a clear compile-time error.
    redcg:expand_rule(oops([]), [], _).

% ---- EDCG backwards-compatibility regressions -------------------------------

test(dcg_builtin_and_bare_list, [true(L == [a,b,c])]) :-
    % bare [a]/[c] and explicit [b]:dcg push onto the built-in dcg accumulator.
    seq(L, []).

test(len_dcg_plus_adder, [true(N == 3)]) :-
    % two hidden params incl. dcg; arity-0 base pred; cut in body (EDCG synopsis).
    len(0, N, [x,y,z], []).

test(read_current_final_span, [true(Cur-Fin-Spc-Spf == 0-15-5-15)]) :-
    % X/c current(0), c/Y final(15), X2/c/Y2 current-after-first-add(5)+final(15).
    reads(Cur, Fin, Spc, Spf, 0, _).

test(move_direction_matches_edcg, [true(Moves == [a,b,c])]) :-
    % produce-style accumulator declared Out/In-reversed, as in EDCG's puzzle.pl.
    gen(Moves, []).

:- end_tests(redcg).
