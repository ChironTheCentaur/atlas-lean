/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TruncatedEvenLawJ
public import Mathlib

/-!
# Tests for `Scaling.TruncatedEvenLawJ`

Controls:
* the uniform-in-`j` input is not available for `h⁻¹`-normalised blocks: `(hEven 1 1 0 2^j)⁻¹` is
  unbounded in `j` (it exceeds every `K` at some `j < 0`), which is why `K₄` now depends on `j`;
* `qiuKernelU` with `U = id` is `qiuKernel`, and the shift really enters: the `U` of the composite
  is applied before the kernel coefficient.

Axiom audit of 13 declarations.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TruncatedEvenLawJ

open StatMech.Ising.Scaling.DyadicGaussianSum StatMech.Ising.Scaling.KernelWiring
open StatMech.Ising.Scaling.TruncatedEvenLawJ

/-- Control: `h⁻¹` at the dyadic scales is unbounded (as `j → -∞`), so no `K₄` uniform in `j`
can bound blocks carrying `h⁻²`. -/
example (K : ℝ) : ∃ j : ℤ, K < (hEven 1 1 0 ((2 : ℝ) ^ j))⁻¹ := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt K (by norm_num : (1 : ℝ) < 2)
  refine ⟨-(n : ℤ), ?_⟩
  have hR : (0 : ℝ) < 2 ^ (-(n : ℤ)) := zpow_pos two_pos _
  have hpos := hEven_pos (μ := 1) (Y := 0) one_pos hR
  have hle : hEven 1 1 0 ((2 : ℝ) ^ (-(n : ℤ))) ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
    unfold hEven
    rw [one_mul]
    refine (min_le_right _ _).trans ?_
    have : Real.exp (-(2 * (0 + 2))) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    nlinarith
  have h2 := (inv_le_inv₀ hR hpos).mpr hle
  have e : ((2 : ℝ) ^ (-(n : ℤ)))⁻¹ = 2 ^ n := by rw [zpow_neg, inv_inv, zpow_natCast]
  rw [e] at h2
  linarith

/-- Control: with `U = id` the shifted kernel is Qiu's kernel without shift. -/
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Φ : ℂ → H →L[ℂ] H) (χ : (Fin 4 → ℝ) → ℂ) (η : ℝ → ℂ) (σ m h R : ℝ) (n : Fin 4 → ℤ) (z : ℂ)
    (v : ℝ) :
    qiuKernelU Φ χ η σ m h R (fun _ => ContinuousLinearMap.id ℂ H) n z v =
      qiuKernel Φ χ η σ m h R n z v := by
  simp [qiuKernelU]

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawJ.summable_hEven_gauss_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawJ.summable_hEven_gauss_pow

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawJ.summable_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawJ.summable_weight

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawJ.summable_and_tsum_le_J' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawJ.summable_and_tsum_le_J

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawJ.tailGain_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawJ.tailGain_eq_mul

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawJ.rpow_le_of_le_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawJ.rpow_le_of_le_mul

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawJ.qiuKernelU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawJ.qiuKernelU

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawJ.blockHyp_of_cost₂S' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawJ.blockHyp_of_cost₂S

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawJ.tendsto_dyadic_of_edges_qiuU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawJ.tendsto_dyadic_of_edges_qiuU

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawJ.eq_two_of_cost_truncations_offCentreJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawJ.eq_two_of_cost_truncations_offCentreJ

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawJ.eq_two_of_truncations_qiuJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawJ.eq_two_of_truncations_qiuJ

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawJ.eq_two_of_polar_truncations_qiuJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawJ.eq_two_of_polar_truncations_qiuJ

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawJ.eq_two_of_lawPolar_qiuJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawJ.eq_two_of_lawPolar_qiuJ

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawJ.eq_two_of_lawPolar_sepTwoJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawJ.eq_two_of_lawPolar_sepTwoJ

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TruncatedEvenLawJ
