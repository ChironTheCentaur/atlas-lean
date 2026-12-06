/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPhysicalConeCert

/-!
# Tests for `Bootstrap3DPhysicalConeCert` (`P46-C2b-3`)

Verifies kernel-fast `by decide` physical-cone positivity at `Λ = 15` (`L = 15`, `dC = 7`),
automatic `2 × 2` PSD cone certification with zero manual determinant identity, extended
scalar cone bounds, `ZSqrt2Interval` soundness, and standard axiom hygiene.
-/

open StatMech.Ising.Criticality.Bootstrap3D

namespace Bootstrap3DPhysicalConeCertTest

/-- Test `L = 15` weighted polynomial with negative cross terms:
`P(C, p) = 4 p¹⁵ - 3 C p¹³ + C² p¹¹ + √2 C⁷ p - 100 p¹³`.
Notice `P(C, p)` is NEGATIVE in the unphysical quadrant `C ≫ 2 p²`, yet strictly nonnegative
on the entire physical CFT cone `0 ≤ C ≤ 2 p²`, `p ≥ 20`. -/
def testConePolyL15 (i j : ℕ) : ZSqrt2 :=
  if i = 0 ∧ j = 15 then ZSqrt2.ofInt 4
  else if i = 1 ∧ j = 13 then ZSqrt2.ofInt (-3)
  else if i = 2 ∧ j = 11 then ZSqrt2.ofInt 1
  else if i = 7 ∧ j = 1 then ⟨0, 1⟩
  else if i = 0 ∧ j = 13 then ZSqrt2.ofInt (-100)
  else ZSqrt2.zero

/-- **Real `Λ = 15` (`L = 15`, `dC = 7`) partitioned physical-cone positivity in milliseconds
via `by decide`**, covering `0 ≤ C ≤ 2 p²` and `p ≥ 20`. -/
theorem testConePolyL15_nonneg {C p : ℝ} (hp : (20 : ℝ) ≤ p)
    (hC0 : 0 ≤ C) (hC1 : C ≤ 2 * p ^ 2) :
    0 ≤ evalWeightedPolyZSqrt2 15 testConePolyL15 C p := by
  have hp' : ((20 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ≤ p := by norm_num; exact hp
  have hC0' : 2 * (((0 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) * p ^ 2 ≤ C := by simpa using hC0
  have hC1' : C ≤ 2 * (((2 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) * p ^ 2 := by
    have : 2 * (((2 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) * p ^ 2 = 2 * p ^ 2 := by norm_num
    linarith
  exact evalWeightedPolyZSqrt2_nonneg_on_cone testConePolyL15 0 2 20 2 1 [0, 1, 2]
    (by decide) (by decide) rfl rfl (by decide) hp' (by linarith) hC0' hC1'

/-- Test `2 × 2` PSD weighted-degree-`7` polynomial matrix on the physical cone `0 ≤ C ≤ 2 p²`,
`p ≥ 10`, with nontrivial negative off-diagonal coupling `m₁₂`. -/
def testM11 (i j : ℕ) : ZSqrt2 :=
  if i = 0 ∧ j = 7 then ZSqrt2.ofInt 5
  else if i = 1 ∧ j = 5 then ZSqrt2.ofInt (-1)
  else if i = 3 ∧ j = 1 then ⟨1, 1⟩
  else ZSqrt2.zero

def testM12 (i j : ℕ) : ZSqrt2 :=
  if i = 0 ∧ j = 7 then ZSqrt2.ofInt (-1)
  else if i = 1 ∧ j = 5 then ZSqrt2.ofInt 1
  else ZSqrt2.zero

def testM22 (i j : ℕ) : ZSqrt2 :=
  if i = 0 ∧ j = 7 then ZSqrt2.ofInt 4
  else if i = 1 ∧ j = 5 then ZSqrt2.ofInt (-1)
  else if i = 2 ∧ j = 3 then ZSqrt2.ofInt 1
  else ZSqrt2.zero

/-- **Automatic `2 × 2` PSD cone certification with zero manual determinant identity.** -/
theorem testPsdCone_nonneg {C p : ℝ} (hp : (10 : ℝ) ≤ p)
    (hC0 : 0 ≤ C) (hC1 : C ≤ 2 * p ^ 2) (x y : ℝ) :
    0 ≤ x ^ 2 * evalWeightedPolyZSqrt2 7 testM11 C p +
      2 * x * y * evalWeightedPolyZSqrt2 7 testM12 C p +
      y ^ 2 * evalWeightedPolyZSqrt2 7 testM22 C p := by
  have hp' : ((10 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ≤ p := by norm_num; exact hp
  have hC0' : 2 * (((0 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) * p ^ 2 ≤ C := by simpa using hC0
  have hC1' : C ≤ 2 * (((2 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) * p ^ 2 := by
    have : 2 * (((2 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) * p ^ 2 = 2 * p ^ 2 := by norm_num
    linarith
  exact quadForm_nonneg_on_cone testM11 testM12 testM22 0 2 10 2 1 [0, 1, 2]
    (by decide) (by decide) rfl rfl (by decide) hp' (by linarith) hC0' hC1' x y

/-- Extended scalar cone test covering negative Casimir `C = Δ(Δ - 3) ≥ -9/4` for `0 ≤ Δ ≤ p`,
`p ≥ 5`. -/
def testScalarExtPoly (i j : ℕ) : ZSqrt2 :=
  if i = 0 ∧ j = 3 then ZSqrt2.ofInt 2
  else if i = 1 ∧ j = 1 then ZSqrt2.ofInt 1
  else if i = 0 ∧ j = 1 then ZSqrt2.ofInt (-10)
  else ZSqrt2.zero

theorem testScalarExtPoly_nonneg {Δ p : ℝ} (hΔ0 : 0 ≤ Δ) (hΔp : Δ ≤ p) (hp5 : 5 ≤ p) :
    0 ≤ evalWeightedPolyZSqrt2 3 testScalarExtPoly (casimir3d Δ 0) p := by
  have hc := casimir3d_scalar_in_extended_cone hΔ0 hΔp hp5
  have hp' : ((5 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ≤ p := by norm_num; exact hp5
  have hC0' : 2 * (((-1 : ℤ) : ℝ) / ((16 : ℕ) : ℝ)) * p ^ 2 ≤ casimir3d Δ 0 := by
    simpa using hc.1
  have hC1' : casimir3d Δ 0 ≤ 2 * (((16 : ℤ) : ℝ) / ((16 : ℕ) : ℝ)) * p ^ 2 := by
    have : 2 * (((16 : ℤ) : ℝ) / ((16 : ℕ) : ℝ)) * p ^ 2 = 2 * p ^ 2 := by norm_num
    linarith [hc.2]
  exact evalWeightedPolyZSqrt2_nonneg_on_cone testScalarExtPoly (-1) 16 5 16 1 [-1, 0, 16]
    (by decide) (by decide) rfl rfl (by decide) hp' (by linarith) hC0' hC1'

/-- Soundness smoke test for `ZSqrt2Interval.mem_mul`. -/
theorem testZSqrt2Interval_mul :
    (ZSqrt2Interval.mul ⟨⟨-1, 0⟩, ⟨0, 1⟩⟩ ⟨⟨1, 0⟩, ⟨2, 0⟩⟩).Mem (Real.sqrt 2 * (3 / 2)) := by
  have h1 : (⟨⟨-1, 0⟩, ⟨0, 1⟩⟩ : ZSqrt2Interval).Mem (Real.sqrt 2) := by
    refine ⟨?_, ?_⟩
    · simp only [ZSqrt2.toReal]; push_cast; linarith [Real.sqrt_nonneg 2]
    · simp only [ZSqrt2.toReal]; norm_num
  have h2 : (⟨⟨1, 0⟩, ⟨2, 0⟩⟩ : ZSqrt2Interval).Mem (3 / 2) := by
    refine ⟨?_, ?_⟩ <;> simp only [ZSqrt2.toReal] <;> norm_num
  exact ZSqrt2Interval.mem_mul h1 h2

/--
info: 'Bootstrap3DPhysicalConeCertTest.testConePolyL15_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms testConePolyL15_nonneg

/--
info: 'Bootstrap3DPhysicalConeCertTest.testPsdCone_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms testPsdCone_nonneg

/--
info: 'Bootstrap3DPhysicalConeCertTest.testScalarExtPoly_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms testScalarExtPoly_nonneg

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.MixedEvenBlockDataL.pair_nonneg_of_cone_K0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms StatMech.Ising.Criticality.Bootstrap3D.MixedEvenBlockDataL.pair_nonneg_of_cone_K0

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.MixedOddBlockDataL.pair_nonneg_of_cone_K0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms StatMech.Ising.Criticality.Bootstrap3D.MixedOddBlockDataL.pair_nonneg_of_cone_K0

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.MixedEvenBlockDataL.pair_nonneg_of_trunc_and_cone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms StatMech.Ising.Criticality.Bootstrap3D.MixedEvenBlockDataL.pair_nonneg_of_trunc_and_cone

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.MixedOddBlockDataL.pair_nonneg_of_trunc_and_cone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms StatMech.Ising.Criticality.Bootstrap3D.MixedOddBlockDataL.pair_nonneg_of_trunc_and_cone

end Bootstrap3DPhysicalConeCertTest
