/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FranelLandau

/-! # Consequences of the Franel–Landau theorem and Littlewood's criterion -/

open Filter Asymptotics
open scoped ArithmeticFunction.Moebius

-- Under RH the Farey discrepancy sum is `O(N^{-1/2})` (take `ε = 1/2`).
example (hRH : RiemannHypothesis) :
    (fun N : ℕ => ∑ k : Fin (Farey.fareySeq N).length,
      ((((Farey.fareySeq N).get k : ℚ) : ℝ) -
        ((k : ℕ) : ℝ) / (((Farey.fareySeq N).length - 1 : ℕ) : ℝ)) ^ 2)
        =O[atTop] (fun N : ℕ => (N : ℝ) ^ (-1 + (1 / 2 : ℝ))) :=
  MetaMathlibExt.franel_landau.mp hRH (1 / 2) (by norm_num)

-- Under RH the Mertens function is `O(n^{3/4})`.
example (hRH : RiemannHypothesis) :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / 4) :=
  MetaMathlibExt.riemannHypothesis_iff_mertens_bound.mp hRH (1 / 4) (by norm_num)

-- The Franel–Landau bound and the Mertens bound are equivalent, through RH.
example :
    (∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => ∑ k : Fin (Farey.fareySeq N).length,
        ((((Farey.fareySeq N).get k : ℚ) : ℝ) -
          ((k : ℕ) : ℝ) / (((Farey.fareySeq N).length - 1 : ℕ) : ℝ)) ^ 2)
          =O[atTop] (fun N : ℕ => (N : ℝ) ^ (-1 + ε))) ↔
    ∀ ε > 0, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
  MetaMathlibExt.franel_landau.symm.trans MetaMathlibExt.riemannHypothesis_iff_mertens_bound
