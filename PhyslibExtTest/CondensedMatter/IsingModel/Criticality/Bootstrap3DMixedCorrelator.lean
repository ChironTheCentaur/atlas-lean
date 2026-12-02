/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedCorrelator
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedCorrelator`

* At `δ = 0` the `⟨σεσε⟩` and reflection-positive relations collapse to the equal-external ones.
* The even identity vector at `a = 1/2` is `(1, 0, -4)`.
* At `Δ = 3`, `δ² = 1/2` the scalar coefficient `b₂^{RP}` equals `1 + 9/20` (the bound
  `rpB2Scalar_ge` is attained at `Δ = 3`).
* The two packet-P9 functionals are positive on the identity.
* A positive-semidefinite `2 × 2` example gives a nonnegative quadratic form.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedCorrelator

open StatMech.Ising.Criticality.Bootstrap3D

example (C2 g0 g1 g2 : ℝ) : pmTransverse02 C2 0 g0 g1 g2 = eqTransverse02 C2 g0 g1 g2 :=
  (pmTransverse_zero C2 g0 g1 g2 0).1

example (C2 g0 g1 g2 g3 : ℝ) :
    rpTransverse12 C2 0 g0 g1 g2 g3 = eqTransverse12 C2 g0 g1 g2 g3 :=
  (rpTransverse_zero C2 g0 g1 g2 g3).2

example : identityEvenVec (1 / 2) 1 = 0 := by simp; norm_num

example : identityEvenVec (1 / 2) 2 = -4 := by simp; norm_num

example : rpB2Scalar 3 (Real.sqrt (1 / 2)) = 1 + 9 / 20 := by
  have h : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  simp only [rpB2Scalar, h]
  norm_num

example : 0 < mixedPair mixedCert1Alpha (mixedIdentityVec (51815 / 100000) 1) :=
  mixedCert1Alpha_identity_pos

example : 0 < mixedPair mixedCert2Alpha (mixedIdentityVec (51815 / 100000) (101815 / 100000)) :=
  mixedCert2Alpha_identity_pos

example (x y : ℝ) : 0 ≤ x ^ 2 * 2 + 2 * x * y * 1 + y ^ 2 * 1 :=
  quadForm_nonneg_of_psd (by norm_num) (by norm_num) (by norm_num) x y

example : (141421356237 : ℝ) / 100000000000 < Real.sqrt 2 := sqrt_two_gt_141421356237

example : 6 / 5 ≤ casimir3d_b2 3 0 := casimir3d_b2_scalar_ge_six_fifths le_rfl

example {f : ℝ → ℝ} (hf : ∀ C, f C = f 0 + C * (f 1 - f 0)) (h0 : 0 ≤ f 0) (h2 : 0 ≤ f 2) :
    0 ≤ f 1 :=
  nonneg_of_affine hf zero_le_one one_le_two h0 h2

example {Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockData (51815 / 100000) 1 Δ ℓ) (h : 3 ≤ Δ) :
    0 ≤ mixedPair mixedCert1Alpha B.vec :=
  mixedCert1_odd_nonneg B fun _ => h

example {Δ : ℝ} {ℓ : ℕ} (B : MixedEvenBlockData (51815 / 100000) 1 Δ ℓ) (h : 3 ≤ Δ) (x y : ℝ) :
    0 ≤ mixedPair mixedCert1Alpha (B.vec x y) :=
  mixedCert1_even_nonneg B (fun _ => h) x y

example {Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockData (51815 / 100000) (101815 / 100000) Δ ℓ)
    (h : 3 ≤ Δ) : 0 ≤ mixedPair mixedCert2Alpha B.vec :=
  mixedCert2_odd_nonneg B fun _ => h

example {Δ : ℝ} {ℓ : ℕ} (B : MixedEvenBlockData (51815 / 100000) (101815 / 100000) Δ ℓ)
    (h : 3 ≤ Δ) (x y : ℝ) : 0 ≤ mixedPair mixedCert2Alpha (B.vec x y) :=
  mixedCert2_even_nonneg B (fun _ => h) x y

example (S : MixedCorrelator3DSolution (51815 / 100000) 1) : False := mixedCert1_excludes S

example (S : MixedCorrelator3DSolution (51815 / 100000) (101815 / 100000)) : False :=
  mixedCert2_excludes S

example {de : ℝ} (S : MixedCorrelator3DSolution (51815 / 100000) de) :
    de < 42 / 25 ∧ de ≠ 1 :=
  ⟨S.ising_combined.1, S.ising_combined.2.2.1⟩

example : mixedSigmaLead mixedCert2Alpha (51815 / 100000) (101815 / 100000) ≥ 0 :=
  mixedCert2_sigmaLead_nonneg

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedCorrelator
