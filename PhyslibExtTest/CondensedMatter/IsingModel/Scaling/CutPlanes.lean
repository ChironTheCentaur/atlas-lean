/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CutPlanes

/-! Tests for `HcutSmeared`, `CutBound` and `CutPlanes` (Qiu `sec:raw` piece 3e-3d): the
difference of `H` across an axial gap (normal `e_0`), and an axiom audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.CutPlanes

open StatMech.Ising.Scaling.CutPlanes StatMech.Ising.Scaling.CutBound
open StatMech.Ising.Scaling.HcutSmeared StatMech.Ising.Scaling.CutoffBinomial
open StatMech.Ising.Scaling.RawDiffInversion StatMech.Ising.Scaling.CutGeometry
open StatMech.Ising.Scaling.SmearedObservables StatMech.Ising.Scaling.Transfer
open StatMech.Lattice StatMech.Ising.Scaling Finset

/-- The axial normal `e_0` is allowed for the coordinate `0`. -/
example : IsAllowedNormal (Pi.single 0 1) (0 : Fin 3) := Or.inl rfl

/-- The difference of `H` along `e_0 · 𝟙_U` across a gap in the `0`-th coordinates. -/
example {k n : ℕ} (hn : 2 ≤ n) (ξ : Fin (k * 3) → ℝ) (Y : Fin k → Site 3)
    (φ : Fin k → Site 3 →₀ ℂ) (U : Finset (Fin k)) (S : ℤ)
    (hS : ∀ i, ∀ z ∈ (φ i).support, ∀ l, |z l| ≤ S) (ℓ p : ℕ) (hℓ : 1 ≤ ℓ) (G : ℤ)
    (hG : 4 * (ℓ : ℤ) + 4 * S ≤ G)
    (hgap : ∀ i ∈ U, ∀ i' ∈ Uᶜ, Y i' 0 + G ≤ Y i 0)
    {K R : ℕ} (hR : R ≤ K * n) (hY : ∀ i, ∀ z ∈ (φ i).support, Y i + z ∈ symBox 3 R) :
    ‖((shiftY (flatSite k (cutDir (Pi.single 0 1) U)) - 1) ^ p)
        (Hcut n ξ (flatCorr n k) (ptCut k φ)) (flatSite k Y)‖ ≤
      (fieldNorm 3 n ^ k)⁻¹ * (fixedB 3 K n Uᶜ.card * fixedB 3 K n U.card *
        ∏ i, l2 (φ i)) * ((p : ℝ) / (2 * ℓ)) ^ p :=
  norm_Hcut_diff_le_of_gap (Or.inl rfl) hn ξ Y φ U S hS ℓ p hℓ G hG
    (fun i hi i' hi' => by simpa only [dotZ_single] using hgap i hi i' hi') hR hY

/--
info: 'StatMech.Ising.Scaling.HcutSmeared.Hcut_ptCut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.HcutSmeared.Hcut_ptCut

/--
info: 'StatMech.Ising.Scaling.CutBound.norm_toLp_prod_smAt_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutBound.norm_toLp_prod_smAt_le

/--
info: 'StatMech.Ising.Scaling.CutPlanes.norm_Hcut_diff_le_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutPlanes.norm_Hcut_diff_le_of_gap

/--
info: 'StatMech.Ising.Scaling.CutPlanes.exists_Hcut_slice_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutPlanes.exists_Hcut_slice_of_gap

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.CutPlanes
