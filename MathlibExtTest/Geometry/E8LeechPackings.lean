/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Geometry.E8LeechPackings

/-!
# Tests for `MathlibExt.Geometry.E8LeechPackings`

Verifies:
1. `E₈` lattice packing density lower bound `π⁴ / 384 ≤ optimalPackingDensity 8` and
   Leech lattice `Λ₂₄` lower bound `π¹² / 12! ≤ optimalPackingDensity 24`.
2. Combining `optimalPackingDensity_eight_ge` / `optimalPackingDensity_twentyFour_ge` with
   any Cohn–Elkies test function yields exact equality `Δ(8) = π⁴ / 384` and `Δ(24) = π¹² / 12!`.
3. Extended binary Golay code `𝒢₂₄` properties (`B * Bᵀ = 1`, `G * Gᵀ = 0`, doubly even,
   min weight `8`).
4. Standard axiom hygiene (`[propext, Classical.choice, Quot.sound]`).
-/

namespace MathlibExtTest.Geometry.E8LeechPackings

open MathlibExt.Geometry.CohnElkiesBound MathlibExt.Geometry.E8LeechPackings
open scoped SchwartzMap

/-- Combining `E₈` with any dimension-8 Cohn–Elkies test function pins down `Δ(8) = π⁴ / 384`. -/
example {f : 𝓢(E 8, ℝ)} (hf : IsCohnElkiesTestFunction (Real.sqrt 2) f) :
    optimalPackingDensity 8 = Real.pi ^ 4 / 384 := by
  apply le_antisymm _ optimalPackingDensity_eight_ge
  have h := optimalPackingDensity_le_of_cohnElkies_even (k := 4) (by norm_num)
    (Real.sqrt_pos.mpr (by norm_num)) hf
  have hpow : (Real.sqrt 2 / 2) ^ 8 = (1 : ℝ) / 16 := by
    rw [div_pow, show (8 : ℕ) = 2 * 4 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  have hfac : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [show 2 * 4 = 8 by rfl, hpow, hfac] at h
  linarith

/-- Combining `Λ₂₄` with any dimension-24 Cohn–Elkies test function pins down
`Δ(24) = π¹² / 12!`. -/
example {f : 𝓢(E 24, ℝ)} (hf : IsCohnElkiesTestFunction 2 f) :
    optimalPackingDensity 24 = Real.pi ^ 12 / (Nat.factorial 12 : ℝ) := by
  apply le_antisymm _ optimalPackingDensity_twentyFour_ge
  have h := optimalPackingDensity_le_of_cohnElkies_even (k := 12) (by norm_num) (by norm_num) hf
  simpa using h

#print axioms MathlibExt.Geometry.E8LeechPackings.golayCode_doublyEven
#print axioms MathlibExt.Geometry.E8LeechPackings.golayCode_minWeight
#print axioms MathlibExt.Geometry.E8LeechPackings.e8DoubleSubmodule_min_norm_sq
#print axioms MathlibExt.Geometry.E8LeechPackings.leechIntSubmodule_min_norm_sq
#print axioms MathlibExt.Geometry.E8LeechPackings.optimalPackingDensity_eight_ge
#print axioms MathlibExt.Geometry.E8LeechPackings.optimalPackingDensity_twentyFour_ge

end MathlibExtTest.Geometry.E8LeechPackings
