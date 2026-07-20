:- module(test_redcg_pack, []).
:- use_module(library(redcg)).      % opt-in: enables -->> expansion in THIS module
:- use_module(library(plunit)).

% ---- declarations: EDCG-style, but redcg:-qualified (module exports nothing) --
redcg:acc_info(count, X, In, Out, plus(X, In, Out)).
redcg:acc_info(items, X, In, Out, Out = [X|In]).       % collecthead-style (reversed)
redcg:pass_info(limit).

redcg:pred_info(sum_e, 1, [count]).
redcg:pred_info(tag_e, 1, [count, items, limit]).
redcg:pred_info(both_e, 1, [count, items]).

% ---- rules ------------------------------------------------------------------
sum_e([])    -->> [].
sum_e([H|T]) -->> [H]:count, sum_e(T).

tag_e([])    -->> [].
tag_e([H|T]) -->> L/limit,
                  ( { H < L } -> [1]:count, [H]:items ; [] ),
                  tag_e(T).

both_e([])    -->> [].
both_e([H|T]) -->> [H]:count, [H]:items, both_e(T).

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

:- end_tests(redcg).
