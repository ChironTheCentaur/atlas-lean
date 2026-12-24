/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RawDiffOrder

/-! Tests for `RawDiffOrder`: lattice second differences of `z²`, order-2 inversion of a
constant (it vanishes), and the `#print axioms` audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.RawDiffOrder

open StatMech.Ising.Scaling.RawDiffOrder StatMech.Ising.Scaling.RawDiffInversion
open StatMech.Ising.Scaling.CutoffBinomial

/-- `Δ_1^2 (z ↦ z²) = 2` on `ℤ`. -/
example : latDiff (fun z : ℤ => ((z : ℝ)) ^ 2) 1 2 0 = 2 := by
  simp [latDiff, Finset.sum_range_succ]
  norm_num

/-- The second difference of a constant vanishes, so its order-2 inversion integral is `0`. -/
example (n : ℕ) (hn : 0 < n) (ψ : (Fin 2 → ℤ) →₀ ℂ) (Y w : Fin 2 → ℤ)
    (hψ : ∀ j ≤ 2, ψ (j • w) = 1) :
    ∫ ξ in freqCube 2 n, Hcut n ξ (fun _ => 1) ψ Y * (zw n ξ w - 1) ^ 2 = 0 := by
  rw [integral_Hcut_mul_zw_sub_one_pow n hn _ ψ Y w 2 hψ]
  simp [latDiff, Finset.sum_range_succ]
  norm_num

/--
info: 'StatMech.Ising.Scaling.RawDiffOrder.integral_Hcut_mul_zw_sub_one_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.RawDiffOrder.integral_Hcut_mul_zw_sub_one_pow

/--
info: 'StatMech.Ising.Scaling.RawDiffOrder.pow_mul_norm_latDiff_le_of_Hcut_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.RawDiffOrder.pow_mul_norm_latDiff_le_of_Hcut_le

/--
info: 'StatMech.Ising.Scaling.RawDiffOrder.integrable_one_add_norm_pow_mul_decayMajorant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.RawDiffOrder.integrable_one_add_norm_pow_mul_decayMajorant

/--
info: 'StatMech.Ising.Scaling.RawDiffOrder.rawDiffBoundOrd_of_hcutDecayOrd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.RawDiffOrder.rawDiffBoundOrd_of_hcutDecayOrd

/--
info: 'StatMech.Ising.Scaling.RawDiffOrder.hcutDecay_of_hcutDecayOrd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.RawDiffOrder.hcutDecay_of_hcutDecayOrd

/--
info: 'StatMech.Ising.Scaling.RawDiffOrder.rawDiffBound_of_rawDiffBoundOrd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.RawDiffOrder.rawDiffBound_of_rawDiffBoundOrd

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.RawDiffOrder
