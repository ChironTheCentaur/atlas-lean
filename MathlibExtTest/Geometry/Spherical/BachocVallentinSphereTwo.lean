/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Spherical.TammesSmall

/-!
# Bachoc–Vallentin on `S²` and the Tammes value for 8 points: API checks

Consumers with the exact binders of the public statements, a non-vacuity run of the `S²` circle
certificate (Rankin's `A(3, -1/3) ≤ 4` from `G(t) = 3t`), and an axiom audit of every public
theorem of `BachocVallentinSphereTwo` and `TammesSmall`.
-/

@[expose] public section

set_option linter.style.longLine false

namespace MathlibExtTest.Geometry.Spherical.BachocVallentinSphereTwo

open MathlibExt.Geometry.BachocVallentin
open scoped RealInnerProductSpace ComplexConjugate

noncomputable section

/-- The Tammes value for 8 points, with the binders of Jaswal's `TammesValues` (second
conjunct). -/
example : ∀ p : Fin 8 → EuclideanSpace ℝ (Fin 3), (∀ i, ‖p i‖ = 1) →
    ∃ i j, i ≠ j ∧ (0.2612 : ℝ) ≤ inner ℝ (p i) (p j) := tammes8

/-- The pigeonhole step with its exact binders. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : ℝ} {U N : ℕ}
    (hs : s < 1) (hUN : U < N) (h : SphericalCodeBound E s U) (p : Fin N → E)
    (hp : ∀ i, ‖p i‖ = 1) : ∃ i j, i ≠ j ∧ s ≤ ⟪p i, p j⟫ :=
  exists_le_inner_of_sphericalCodeBound hs hUN h p hp

/-- `A(3, s) ≤ U` from an `S²` circle certificate, with its exact binders. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 3) {s : ℝ} {U : ℕ} (h : BachocVallentinCircleCert2 s U) :
    SphericalCodeBound E s U :=
  sphericalCodeBound_of_circleCert2 hE h

/-- `t ↦ 3t` decomposes on `S²`: `3(uv + Re(ζ conj ξ)) = 3uv·Re((ζ conj ξ)⁰) + 3 Re(ζ conj ξ)`. -/
theorem circleDecomposition2_three_t : CircleDecomposition2 (fun _ _ t => 3 * t) := by
  have h0 : CircleDecomposition2 (fun u v _ => u * v * 3) :=
    ((circleDecomposition2_chebR 0).mul_outer id).smul (a := 3) (by norm_num) |>.congr
      fun u v t => by simp [chebR, chebKernel]; ring
  have h1 : CircleDecomposition2 (fun u v t => 3 * (t - u * v)) :=
    (circleDecomposition2_chebR 1).smul (a := 3) (by norm_num) |>.congr
      fun u v t => by simp [chebR, chebKernel]
  exact (h0.add h1).congr fun u v t => by ring

/-- **Non-vacuity:** Rankin's `A(3, -1/3) ≤ 4` (the tetrahedron) from an `S²` circle certificate
with `G(t) = 3t`, `K = 0`, `b = 0`. -/
theorem rankin_circleCert2 : BachocVallentinCircleCert2 (-1 / 3) 4 := by
  refine ⟨fun t => 3 * t, fun _ _ _ => 0, 0, 0, 0, circleDecomposition2_three_t,
    circleDecomposition2_zero, le_rfl, le_rfl, by norm_num, ?_, ?_, ?_⟩
  · intro u _ hu; simp only [sym3]; linarith
  · intro u v t _; simp [sym3]
  · simp [sym3]; norm_num

example : SphericalCodeBound (EuclideanSpace ℝ (Fin 3)) (-1 / 3) 4 :=
  sphericalCodeBound_of_circleCert2 finrank_euclideanSpace_three rankin_circleCert2

end

/-! ### Axiom audit -/

/-- info: 'MathlibExt.Geometry.BachocVallentin.exists_orthonormalBasis_fin3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.exists_orthonormalBasis_fin3

/-- info: 'MathlibExt.Geometry.BachocVallentin.sum_kernel_nonneg_of_circleDecomposition2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.sum_kernel_nonneg_of_circleDecomposition2

/-- info: 'MathlibExt.Geometry.BachocVallentin.threePointPositive_of_circleDecomposition2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.threePointPositive_of_circleDecomposition2

/-- info: 'MathlibExt.Geometry.BachocVallentin.twoPointPositive_of_circleDecomposition2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.twoPointPositive_of_circleDecomposition2

/-- info: 'MathlibExt.Geometry.BachocVallentin.CircleDecomposition2.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.CircleDecomposition2.add

/-- info: 'MathlibExt.Geometry.BachocVallentin.CircleDecomposition2.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.CircleDecomposition2.smul

/-- info: 'MathlibExt.Geometry.BachocVallentin.CircleDecomposition2.mul_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.CircleDecomposition2.mul_outer

/-- info: 'MathlibExt.Geometry.BachocVallentin.CircleDecomposition2.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.CircleDecomposition2.congr

/-- info: 'MathlibExt.Geometry.BachocVallentin.circleDecomposition2_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.circleDecomposition2_zero

/-- info: 'MathlibExt.Geometry.BachocVallentin.circleDecomposition2_list_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.circleDecomposition2_list_sum

/-- info: 'MathlibExt.Geometry.BachocVallentin.circleDecomposition2_chebR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.circleDecomposition2_chebR

/-- info: 'MathlibExt.Geometry.BachocVallentin.BachocVallentinCircleCert2.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.BachocVallentinCircleCert2.cert

/-- info: 'MathlibExt.Geometry.BachocVallentin.sphericalCodeBound_of_circleCert2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.sphericalCodeBound_of_circleCert2

/-- info: 'MathlibExt.Geometry.BachocVallentin.PolyCheck.eval_chebRPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.PolyCheck.eval_chebRPair

/-- info: 'MathlibExt.Geometry.BachocVallentin.PolyCheck.eval_chebRP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.PolyCheck.eval_chebRP

/-- info: 'MathlibExt.Geometry.BachocVallentin.PolyCheck.eval_gAux2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.PolyCheck.eval_gAux2

/-- info: 'MathlibExt.Geometry.BachocVallentin.PolyCheck.eval_kAux2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.PolyCheck.eval_kAux2

/-- info: 'MathlibExt.Geometry.BachocVallentin.PolyCheck.circleDecomposition2_kFun2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.PolyCheck.circleDecomposition2_kFun2

/-- info: 'MathlibExt.Geometry.BachocVallentin.PolyCheck.BVData.eval_symKP2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.PolyCheck.BVData.eval_symKP2

/-- info: 'MathlibExt.Geometry.BachocVallentin.PolyCheck.BVData.eval_gP2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.PolyCheck.BVData.eval_gP2

/-- info: 'MathlibExt.Geometry.BachocVallentin.PolyCheck.BVData.tripleP2_eval_zero_of_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.PolyCheck.BVData.tripleP2_eval_zero_of_split

/-- info: 'MathlibExt.Geometry.BachocVallentin.PolyCheck.BVData.circleCert2Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.PolyCheck.BVData.circleCert2Of

/-- info: 'MathlibExt.Geometry.BachocVallentin.exists_le_inner_of_sphericalCodeBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.exists_le_inner_of_sphericalCodeBound

/-- info: 'MathlibExt.Geometry.BachocVallentin.finrank_euclideanSpace_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.finrank_euclideanSpace_three

/-- info: 'MathlibExt.Geometry.BachocVallentin.sphericalCodeBound_three_tammes8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.sphericalCodeBound_three_tammes8

/-- info: 'MathlibExt.Geometry.BachocVallentin.tammes8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.tammes8

/-- info: 'MathlibExt.Geometry.BachocVallentin.PolyCheck.BVData.circleCert2Of'' depends on axioms: [propext, Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Geometry.BachocVallentin.PolyCheck.BVData.circleCert2Of'

/-- info: 'MathlibExt.Geometry.BachocVallentin.PolyCheck.Tammes7.circleCert' depends on axioms: [propext, Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Geometry.BachocVallentin.PolyCheck.Tammes7.circleCert

/-- info: 'MathlibExt.Geometry.BachocVallentin.sphericalCodeBound_three_tammes7' depends on axioms: [propext, Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Geometry.BachocVallentin.sphericalCodeBound_three_tammes7

/-- info: 'MathlibExt.Geometry.BachocVallentin.tammes7' depends on axioms: [propext, Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Geometry.BachocVallentin.tammes7

/-- info: 'MathlibExt.Geometry.BachocVallentin.PolyCheck.Tammes8.circleCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.BachocVallentin.PolyCheck.Tammes8.circleCert

end MathlibExtTest.Geometry.Spherical.BachocVallentinSphereTwo
