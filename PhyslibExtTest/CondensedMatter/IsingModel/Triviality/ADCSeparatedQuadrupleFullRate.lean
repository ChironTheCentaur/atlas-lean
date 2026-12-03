/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCSeparatedQuadrupleFullRate
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCSeparatedQuadrupleFullRate`

* The all-quadruple multiplicity hypothesis fails with no hypothesis, for `M_R = R`.
* The weighted ball bound specializes to the boxes `B_{2R}` at a fixed radius.
* `L_R = ⌊√R⌋` gives the full-rate decay `(2 L_R + 1)² / (2R+1)² → 0`, and is excluded by the
  `L_R² / R → 0` hypothesis of `ADCSeparatedQuadrupleCLT`.
* A constant separation scale satisfies the full-rate hypothesis.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCSeparatedQuadrupleFullRate

open StatMech.Ising.Triviality StatMech.Lattice StatMech.Sharpness Filter
open StatMech.Ising (boxFinset betaC)

-- The diagonal obstruction for the concrete choice `M_R = R`.
example : ¬ ∀ᶠ R : ℕ in atTop,
      let G := graphS 4 (boxFinset 4 (2 * R))
      ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
        ∃ (K : ℕ) (A : Fin K → Finset {v // v ∈ boxFinset 4 (2 * R)}) (δ : Fin K → ℝ),
          (Set.univ : Set (Fin K)).PairwiseDisjoint A ∧
          (R : ℝ) ≤ ∑ j : Fin K, δ j ∧
          ∀ j : Fin K,
            δ j * fourCurrentClusterIntersectSum G (betaC 4) (unitEdgeCoupling G)
                (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ ≤
              fourCurrentAnnulusIntersectCardSum G (betaC 4) (unitEdgeCoupling G)
                (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ (A j) x₁ x₃ :=
  adc_4d_hmult_not (fun R => (R : ℝ)) tendsto_natCast_atTop_atTop

-- The weighted ball bound on `B_{2R}` at radius `5`, uniformly in `R`, the centre and `u`.
example : ∃ Kb : ℝ, 0 < Kb ∧ ∀ (R : ℕ) (a u : {v // v ∈ boxFinset 4 (2 * R)}),
    ∑ b ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 (2 * R)}).filter
        (fun b => supDist a.1 b.1 < 5),
      twoPt (graphS 4 (boxFinset 4 (2 * R))) (betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 (2 * R)))) b u ≤
      Kb * (2 * ((5 : ℕ) : ℝ) + 1) ^ 2 := by
  obtain ⟨Kb, hKb, h⟩ := box4_critical_ball_twoPt_le
  exact ⟨Kb, hKb, fun R a u => h (boxFinset 4 (2 * R)) 5 a u⟩

-- `L_R = ⌊√R⌋` is admissible at the full rate.
example : Tendsto (fun R : ℕ => (2 * (Nat.sqrt R : ℝ) + 1) ^ 2 / (2 * R + 1) ^ 2)
    atTop (nhds 0) :=
  full_rate_tendsto_zero Nat.sqrt sqrt_scale_full_rate

-- ... but not under the `L_R² / R → 0` hypothesis.
example : ¬ Tendsto (fun R : ℕ => (Nat.sqrt R : ℝ) ^ 2 / R) atTop (nhds 0) :=
  sqrt_scale_not_old_rate

-- A constant separation scale satisfies the full-rate hypothesis.
example : Tendsto (fun R : ℕ => ((fun _ : ℕ => 3) R : ℝ) / R) atTop (nhds 0) :=
  (tendsto_const_nhds (x := (3 : ℝ))).div_atTop tendsto_natCast_atTop_atTop

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCSeparatedQuadrupleFullRate
