/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Press–Dyson zero-determinant strategies enforce linear payoff relations

All definitions and theorems (`dotProduct_eq_div_pdDet`, `equalizer_score`, `payoffX`,
`zeroDeterminant_linear_relation`, `exists_strategy_fixing_score`, and `own_score_singular`) are
now proved in `Domains.Biology.Ecology.ZeroDeterminantStrategy` (together with its imported
companion modules), which this module re-exports.

Sources: W. H. Press and F. J. Dyson, "Iterated Prisoner's Dilemma contains strategies that
dominate any evolutionary opponent", Proc. Natl. Acad. Sci. USA 109 (2012) 10409–10413,
"Zero-determinant strategies", eqs. (1)–(7), and "X unilaterally sets Y's score", eqs. (8)–(10).
-/
module

public import Domains.Biology.Ecology.ZeroDeterminantStrategy
