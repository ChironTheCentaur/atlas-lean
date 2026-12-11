/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Spherical.BachocVallentinAddition
public import MathlibExt.Geometry.Spherical.BachocVallentinFour

/-!
# Bachoc–Vallentin bound: API checks

Consumers with the exact binders of the public statements, an end-to-end non-vacuity run
(Rankin's `A(4, -1/3) ≤ 4` from a circle certificate with `G(t) = 3t`), and an axiom audit of
every public theorem of the `BachocVallentin*` files.
-/

@[expose] public section

set_option linter.style.longLine false

namespace MathlibExtTest.Geometry.Spherical.BachocVallentin

open MathlibExt.Geometry.BachocVallentin MathlibExt.Geometry.NearTangencyShells
open MathlibExt.Geometry.SpherePackingDensityFourWanted
open scoped RealInnerProductSpace

noncomputable section

/-- The counting inequality with its exact binders. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : Finset E)
    (hne : C.Nonempty) (hC : ∀ x ∈ C, ‖x‖ = 1) {s : ℝ}
    (hs : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ⟪x, y⟫ ≤ s) (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (b₁₁ b₁₂ b₂₂ : ℝ) (hG : 0 ≤ ∑ x ∈ C, ∑ y ∈ C, G ⟪x, y⟫)
    (hF : 0 ≤ ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, F ⟪x, y⟫ ⟪x, z⟫ ⟪y, z⟫)
    (hB : ∀ m : ℝ, 0 ≤ b₁₁ + 2 * b₁₂ * m + b₂₂ * m ^ 2)
    (hpair : ∀ u, -1 ≤ u → u ≤ s → G u + 2 * b₁₂ + b₂₂ + (F 1 u u + F u 1 u + F u u 1) ≤ -1)
    (htriple : ∀ u v t, TripleDomain s u v t → b₂₂ + F u v t ≤ 0) :
    (C.card : ℝ) ≤ 1 + G 1 + b₁₁ + F 1 1 1 :=
  card_le_of_bachocVallentin C hne hC hs G F b₁₁ b₁₂ b₂₂ hG hF hB hpair htriple

/-- **Non-vacuity: Rankin's simplex bound** `A(4, -1/3) ≤ 4` as a circle certificate, with
`G(t) = 3t` (positive by `circleDecomposition_id`) and `F = 0`. -/
theorem rankin_circleCert : BachocVallentinCircleCert (-1 / 3) 4 :=
  ⟨fun t => 3 * t, fun u v t => 0 * bvQ 0 u v t, 0, 0, 0,
    circleDecomposition_id.smul (by norm_num), circleDecomposition_bvQ_zero.smul le_rfl,
    le_rfl, le_rfl, by norm_num,
    fun u _ hu => by simp only [sym3, zero_mul]; linarith,
    fun u v t _ => by simp [sym3],
    by simp [sym3]; norm_num⟩

/-- The non-vacuity run reaches the target type of rung 2. -/
example : SphericalCodeBound4 (-1 / 3) 4 := sphericalCodeBound4_of_circleCert rankin_circleCert

/-- The three-point kernels `w(u) w(v) Q_k(u,v,t)` are three-point positive on `S³`. -/
example (w : ℝ → ℝ) : ThreePointPositive Space (fun u v t => w u * w v * bvQ 10 u v t) :=
  threePointPositive_of_circleDecomposition finrank_space (circleDecomposition_bvQ_10.mul_outer w)

/-- Delsarte's positivity of `P_8^4 = U_8/9` on `S³`. -/
example : TwoPointPositive Space (gegenbauer4 8) :=
  twoPointPositive_of_circleDecomposition finrank_space circleDecomposition_gegenbauer4_8

/-- The cap of rung 2 from a circle certificate, with its exact binders. -/
example {ε : ℝ} {U : ℕ} (hε : 0 ≤ ε) (hφ : (1 + ε) ^ 2 ≤ 2 + ε)
    (h : BachocVallentinCircleCert (1 - 1 / (2 * (1 + ε) ^ 2)) U) : NearTangencyCap4 ε U :=
  nearTangencyCap4_of_circleCert hε hφ h

/-- info:
'MathlibExt.Geometry.BachocVallentin.quad_nonneg_of_psd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.quad_nonneg_of_psd

/-- info:
'MathlibExt.Geometry.BachocVallentin.neg_one_le_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.neg_one_le_inner

/-- info:
'MathlibExt.Geometry.BachocVallentin.gram_det_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.gram_det_nonneg

/-- info:
'MathlibExt.Geometry.BachocVallentin.tripleDomain_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.tripleDomain_of_mem

/-- info:
'MathlibExt.Geometry.BachocVallentin.card_le_of_bachocVallentin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.card_le_of_bachocVallentin

/-- info:
'MathlibExt.Geometry.BachocVallentin.encard_le_of_forall_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.encard_le_of_forall_finset

/-- info:
'MathlibExt.Geometry.BachocVallentin.sphericalCodeBound_of_bachocVallentinCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.sphericalCodeBound_of_bachocVallentinCert

/-- info:
'MathlibExt.Geometry.BachocVallentin.ThreePointPositive.swap₁₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.ThreePointPositive.swap₁₂

/-- info:
'MathlibExt.Geometry.BachocVallentin.ThreePointPositive.swap₂₃' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.ThreePointPositive.swap₂₃

/-- info:
'MathlibExt.Geometry.BachocVallentin.ThreePointPositive.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.ThreePointPositive.add

/-- info:
'MathlibExt.Geometry.BachocVallentin.ThreePointPositive.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.ThreePointPositive.smul

/-- info:
'MathlibExt.Geometry.BachocVallentin.ThreePointPositive.sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.ThreePointPositive.sum

/-- info:
'MathlibExt.Geometry.BachocVallentin.ThreePointPositive.symmetrize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.ThreePointPositive.symmetrize

/-- info:
'MathlibExt.Geometry.BachocVallentin.TwoPointPositive.sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.TwoPointPositive.sum

/-- info:
'MathlibExt.Geometry.BachocVallentin.TwoPointPositive.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.TwoPointPositive.smul

/-- info:
'MathlibExt.Geometry.BachocVallentin.sum_re_pow_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.sum_re_pow_nonneg

/-- info:
'MathlibExt.Geometry.BachocVallentin.exists_orthonormalBasis_fin4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.exists_orthonormalBasis_fin4

/-- info:
'MathlibExt.Geometry.BachocVallentin.sum_kernel_nonneg_of_circleDecomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.sum_kernel_nonneg_of_circleDecomposition

/-- info:
'MathlibExt.Geometry.BachocVallentin.threePointPositive_of_circleDecomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.threePointPositive_of_circleDecomposition

/-- info:
'MathlibExt.Geometry.BachocVallentin.twoPointPositive_of_circleDecomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.twoPointPositive_of_circleDecomposition

/-- info:
'MathlibExt.Geometry.BachocVallentin.CircleDecomposition.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.CircleDecomposition.add

/-- info:
'MathlibExt.Geometry.BachocVallentin.CircleDecomposition.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.CircleDecomposition.smul

/-- info:
'MathlibExt.Geometry.BachocVallentin.CircleDecomposition.mul_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.CircleDecomposition.mul_outer

/-- info:
'MathlibExt.Geometry.BachocVallentin.chebKernel_add_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.chebKernel_add_two

/-- info:
'MathlibExt.Geometry.BachocVallentin.re_pow_eq_chebKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.re_pow_eq_chebKernel

/-- info:
'MathlibExt.Geometry.BachocVallentin.circleDecomposition_of_cheb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.circleDecomposition_of_cheb

/-- info:
'MathlibExt.Geometry.BachocVallentin.BachocVallentinCircleCert.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.BachocVallentinCircleCert.cert

/-- info:
'MathlibExt.Geometry.BachocVallentin.sphericalCodeBound_of_circleCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.sphericalCodeBound_of_circleCert

/-- info:
'MathlibExt.Geometry.BachocVallentin.legendreKernel_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.legendreKernel_two

/-- info:
'MathlibExt.Geometry.BachocVallentin.circleDecomposition_bvQ_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.circleDecomposition_bvQ_zero

/-- info:
'MathlibExt.Geometry.BachocVallentin.circleDecomposition_bvQ_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.circleDecomposition_bvQ_one

/-- info:
'MathlibExt.Geometry.BachocVallentin.circleDecomposition_bvQ_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.circleDecomposition_bvQ_two

/-- info:
'MathlibExt.Geometry.BachocVallentin.circleDecomposition_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.circleDecomposition_id

/-- info:
'MathlibExt.Geometry.BachocVallentin.circleDecomposition_bvQ_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.circleDecomposition_bvQ_3

/-- info:
'MathlibExt.Geometry.BachocVallentin.circleDecomposition_bvQ_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.circleDecomposition_bvQ_4

/-- info:
'MathlibExt.Geometry.BachocVallentin.circleDecomposition_bvQ_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.circleDecomposition_bvQ_5

/-- info:
'MathlibExt.Geometry.BachocVallentin.circleDecomposition_bvQ_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.circleDecomposition_bvQ_6

/-- info:
'MathlibExt.Geometry.BachocVallentin.circleDecomposition_bvQ_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.circleDecomposition_bvQ_7

/-- info:
'MathlibExt.Geometry.BachocVallentin.circleDecomposition_bvQ_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.circleDecomposition_bvQ_8

/-- info:
'MathlibExt.Geometry.BachocVallentin.circleDecomposition_bvQ_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.circleDecomposition_bvQ_9

/-- info:
'MathlibExt.Geometry.BachocVallentin.circleDecomposition_bvQ_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.circleDecomposition_bvQ_10

/-- info:
'MathlibExt.Geometry.BachocVallentin.circleDecomposition_gegenbauer4_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.circleDecomposition_gegenbauer4_2

/-- info:
'MathlibExt.Geometry.BachocVallentin.circleDecomposition_gegenbauer4_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.circleDecomposition_gegenbauer4_3

/-- info:
'MathlibExt.Geometry.BachocVallentin.circleDecomposition_gegenbauer4_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.circleDecomposition_gegenbauer4_4

/-- info:
'MathlibExt.Geometry.BachocVallentin.circleDecomposition_gegenbauer4_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.circleDecomposition_gegenbauer4_5

/-- info:
'MathlibExt.Geometry.BachocVallentin.circleDecomposition_gegenbauer4_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.circleDecomposition_gegenbauer4_6

/-- info:
'MathlibExt.Geometry.BachocVallentin.circleDecomposition_gegenbauer4_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.circleDecomposition_gegenbauer4_7

/-- info:
'MathlibExt.Geometry.BachocVallentin.circleDecomposition_gegenbauer4_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.circleDecomposition_gegenbauer4_8

/-- info:
'MathlibExt.Geometry.NearTangencyShells.finrank_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.NearTangencyShells.finrank_space

/-- info:
'MathlibExt.Geometry.NearTangencyShells.sphericalCodeBound4_of_bachocVallentinCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.NearTangencyShells.sphericalCodeBound4_of_bachocVallentinCert

/-- info:
'MathlibExt.Geometry.NearTangencyShells.sphericalCodeBound4_of_circleCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.NearTangencyShells.sphericalCodeBound4_of_circleCert

/-- info:
'MathlibExt.Geometry.NearTangencyShells.nearTangencyCap4_of_circleCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.NearTangencyShells.nearTangencyCap4_of_circleCert

/-- info:
'MathlibExtTest.Geometry.Spherical.BachocVallentin.rankin_circleCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExtTest.Geometry.Spherical.BachocVallentin.rankin_circleCert

end

end MathlibExtTest.Geometry.Spherical.BachocVallentin
