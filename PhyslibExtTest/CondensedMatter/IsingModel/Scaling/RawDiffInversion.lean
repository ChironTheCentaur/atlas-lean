/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RawDiffInversion

/-! Tests for `RawDiffInversion` (Qiu `sec:raw`, piece 3e inversion side): orthogonality at a
nonzero and at the zero frequency vector, the majorant at `ξ = 0`, the flattening round trip, and
the `#print axioms` audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.RawDiffInversion

open StatMech.Ising.Scaling.RawDiffInversion StatMech.Ising.Scaling.CutoffBinomial

/-- Orthogonality: a nonzero integer vector integrates to `0` over the cube. -/
example : ∫ ξ in freqCube 2 5, phase 5 ξ ![1, 0] = 0 := by
  rw [integral_freqCube_phase 5 (by norm_num)]
  have h : (![1, 0] : Fin 2 → ℤ) ≠ 0 := by intro h; have := congrFun h 0; simp at this
  simp [h]

/-- Orthogonality: the zero vector integrates to the volume `(2π·5)^2`. -/
example : ∫ ξ in freqCube 2 5, phase 5 ξ 0 = ((2 * Real.pi * 5 : ℝ) : ℂ) ^ 2 := by
  rw [integral_freqCube_phase 5 (by norm_num)]; simp

/-- The majorant is `C` at `ξ = 0` (not `0`, which a `min 1 ((C₀q/R)^…)` form would give). -/
example (C C₀ η : ℝ) (q : ℕ) : decayMajorant C C₀ η q (0 : Fin 3 → ℝ) = C := by
  simp [decayMajorant]

/-- Inversion at a point mass: `F = 1`, `ψ = δ_0`, `w = 0` gives `(2π)^D`. -/
example (n : ℕ) (hn : 0 < n) (Y : Fin 2 → ℤ) :
    ∫ ξ in freqCube 2 n, Hcut n ξ (fun _ => 1) (Finsupp.single 0 1) Y * zw n ξ 0 =
      ((2 * Real.pi : ℝ) : ℂ) ^ 2 := by
  rw [integral_Hcut_mul_zw n hn]; simp

/-- Flattening round trip. -/
example (k : ℕ) (X : Fin k → StatMech.Lattice.Site 3) : unflat k (flatSite k X) = X :=
  unflat_flatSite k X

/--
info: 'StatMech.Ising.Scaling.RawDiffInversion.integral_Hcut_mul_zw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms integral_Hcut_mul_zw

/--
info: 'StatMech.Ising.Scaling.RawDiffInversion.integrable_one_add_norm_mul_decayMajorant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms integrable_one_add_norm_mul_decayMajorant

/--
info: 'StatMech.Ising.Scaling.RawDiffInversion.rawDiffBound_of_hcutDecay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms rawDiffBound_of_hcutDecay

/--
info: 'StatMech.Ising.Scaling.RawDiffInversion.eq_defect_of_hcutDecay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eq_defect_of_hcutDecay

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.RawDiffInversion
