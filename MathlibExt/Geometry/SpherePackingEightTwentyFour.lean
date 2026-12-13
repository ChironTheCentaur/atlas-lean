/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.ViazovskaDimEightEigenfuncs
public import MathlibExt.Analysis.Fourier.ViazovskaDimTwentyFourEigenfuncs
public import MathlibExt.Geometry.CohnElkiesBound
public import MathlibExt.Geometry.E8LeechPackings

/-!
# Optimal sphere packing densities in dimensions 8 and 24

This module combines:
1. The general Cohn–Elkies linear programming upper bound
   (`MathlibExt.Geometry.CohnElkiesBound.optimalPackingDensity_le_of_cohnElkies_even`),
2. The `E₈` and Leech lattice `Λ₂₄` packing lower bounds
   (`MathlibExt.Geometry.E8LeechPackings.optimalPackingDensity_eight_ge`,
   `MathlibExt.Geometry.E8LeechPackings.optimalPackingDensity_twentyFour_ge`),
3. Viazovska's dimension-8 magic function (`exists_cohnElkiesFunction_dimEight`), and
4. The Cohn–Kumar–Miller–Radchenko–Viazovska dimension-24 magic function
   (`exists_cohnElkiesFunction_dimTwentyFour`),

to establish the unconditional exact optimal sphere packing densities in `ℝ⁸` and `ℝ²⁴`:

* `optimalPackingDensity 8 = π⁴ / 384` (Viazovska, Ann. of Math. 185 (2017), 991–1015),
* `optimalPackingDensity 24 = π¹² / 12!` (Cohn–Kumar–Miller–Radchenko–Viazovska,
  Ann. of Math. 185 (2017), 1017–1033).
-/

@[expose] public section

namespace MathlibExt.Geometry.SpherePackingEightTwentyFour

open MathlibExt.Geometry.CohnElkiesBound
open MathlibExt.Geometry.E8LeechPackings
open MathlibExt.Analysis.Fourier.ViazovskaDimEight
open MathlibExt.Analysis.Fourier.ViazovskaDimTwentyFour

/-- **Dimension-8 sphere-packing upper bound (Viazovska 2017):**
`optimalPackingDensity 8 ≤ π⁴ / 384`. -/
theorem optimalPackingDensity_eight_le :
    optimalPackingDensity 8 ≤ Real.pi ^ 4 / 384 := by
  obtain ⟨f, _, hf0, hfhat0, hfle, hfhat⟩ := exists_cohnElkiesFunction_dimEight
  have hle := optimalPackingDensity_le_of_cohnElkies_even (k := 4) (by norm_num)
    (r := Real.sqrt 2) (Real.sqrt_pos.mpr (by norm_num)) ⟨hf0, hfhat0, hfle, hfhat⟩
  have hr : (Real.sqrt 2 / 2) ^ (2 * 4) = (1 / 16 : ℝ) := by
    rw [div_pow, show 2 * 4 = 2 * 4 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  have hfac : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hr, hfac] at hle
  change optimalPackingDensity 8 ≤ _ at hle
  linarith

/-- **Viazovska's Theorem (Ann. of Math. 185 (2017), Theorem 1):**
The optimal unit-sphere packing density in `ℝ⁸` is `π⁴ / 384`, attained by the `E₈` lattice. -/
theorem optimalPackingDensity_eight :
    optimalPackingDensity 8 = Real.pi ^ 4 / 384 :=
  le_antisymm optimalPackingDensity_eight_le optimalPackingDensity_eight_ge

/-- **Dimension-24 sphere-packing upper bound (Cohn–Kumar–Miller–Radchenko–Viazovska 2017):**
`optimalPackingDensity 24 ≤ π¹² / 12!`. -/
theorem optimalPackingDensity_twentyFour_le :
    optimalPackingDensity 24 ≤ Real.pi ^ 12 / (Nat.factorial 12 : ℝ) := by
  obtain ⟨f, _, hf0, hfhat0, hfle, hfhat⟩ := exists_cohnElkiesFunction_dimTwentyFour
  have hle := optimalPackingDensity_le_of_cohnElkies_even (k := 12) (by norm_num)
    (r := 2) (by norm_num) ⟨hf0, hfhat0, hfle, hfhat⟩
  have hr : ((2 : ℝ) / 2) ^ (2 * 12) = 1 := by norm_num
  rw [hr, one_mul] at hle
  exact hle

/-- **Cohn–Kumar–Miller–Radchenko–Viazovska Theorem (Ann. of Math. 185 (2017), Theorem 1.1):**
The optimal unit-sphere packing density in `ℝ²⁴` is `π¹² / 12!`, attained by the Leech lattice. -/
theorem optimalPackingDensity_twentyFour :
    optimalPackingDensity 24 = Real.pi ^ 12 / (Nat.factorial 12 : ℝ) :=
  le_antisymm optimalPackingDensity_twentyFour_le optimalPackingDensity_twentyFour_ge

/-- Combined exact optimal sphere-packing densities in dimensions `8` and `24`. -/
theorem spherePackingDensity_eight_and_twentyFour :
    optimalPackingDensity 8 = Real.pi ^ 4 / 384 ∧
      optimalPackingDensity 24 = Real.pi ^ 12 / (Nat.factorial 12 : ℝ) :=
  ⟨optimalPackingDensity_eight, optimalPackingDensity_twentyFour⟩

end MathlibExt.Geometry.SpherePackingEightTwentyFour
