/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchSheetProduct3D
import MathlibExt.Analysis.Scattering.LaunchJointCurved3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchSheetProduct3D`

Non-vacuity of the wiring: at the curved box of `LaunchJointCurved3D` (`curvPsi 1`, `c = 0`,
`p = (0, e₁)`, `a = 1/2`, `t = 2⁻²²`, `M₂ = 16`, `M₃ = 0`, `F = S = χ₀ = 1`, floor `m = 2`) all six
sheet factors are `Rel` pairs (`sheet_rels`, every hypothesis discharged, the ratio factor `Q` set to
the constant `1` as its NAMED-input placeholder), and `sheet_factor_bounds` applies with the trivial
envelope `Γ = 1`. The constants here are the factors' own; their uniformity over the box is the
consumer's (axis cone, region B, `t ≤ t₀(F)`), not this test's.
-/

namespace MathlibExtTest.LaunchSheetProduct3D

open MathlibExt.Analysis.Scattering.LaunchSheetProduct3D
open MathlibExt.Analysis.Scattering.LaunchPsiFacts3D (LaunchPsiFacts)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxMapA)
open MathlibExt.Analysis.Scattering.LaunchBoxCurved3D (curvPsi curved_boxHyp ownA₁_curv ownA₂_curv
  ownB_curv boxV_Δ₁)
open MathlibExt.Analysis.Scattering.LaunchBoxFlat3D (Δ₁ sqrt_Δ₁)
open MathlibExt.Analysis.Scattering.LaunchJointCurved3D (curv_diag)
open MathlibExt.Analysis.Scattering.LaunchCoordJoint3D (jVv)
open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D (cylS)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)
open MathlibExt.Analysis.Scattering.LaunchRelCalc3D (Rel)
open Finset

/-- info:
'MathlibExt.Analysis.Scattering.LaunchSheetProduct3D.sheet_factor_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sheet_factor_bounds

/-- info:
'MathlibExt.Analysis.Scattering.LaunchSheetProduct3D.sheet_rels'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sheet_rels

/-- info:
'MathlibExt.Analysis.Scattering.LaunchSheetProduct3D.sheet_invS2_rel'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sheet_invS2_rel

theorem curved_psiFacts :
    LaunchPsiFacts (curvPsi 1) 0 0 Δ₁ (1 / 2) (1 / 4194304) 16 0 := by
  have hB := curved_boxHyp 1 (boxMapA (1 / 2) (1 / 4194304) 0 (0 : EuclideanSpace ℝ (Fin 3))) Δ₁
    (a := 1 / 2) (t := 1 / 4194304) (by norm_num) (by norm_num) (by norm_num)
  rw [abs_one, mul_one] at hB
  exact ⟨hB, (curv_diag 1 _).1, (curv_diag 1 _).2⟩

theorem hΔ : ‖Δ₁‖ = 1 := by simp [Δ₁]

/-- The constant ratio placeholder is a `Rel` pair. -/
theorem rel_one (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    Rel (fun _ => (1 : ℝ)) (fun _ => 1) 0 0 p 1 0 0 0 :=
  ⟨hasFDerivAt_const _ _, hasFDerivAt_const _ _, by simp, by simp, by simp, by simp, by simp,
    by simp⟩

/-- **The six-factor sheet product at the curved box**: `sheet_factor_bounds` applies. -/
example (i j : Fin 6) : ∃ C : ℝ,
    |(∏ k, sheetTrue (curvPsi 1) 0 (1 / 2) (1 / 4194304) 1 1 (fun _ => 1) i j (fun _ => 1) k
        ((0 : EuclideanSpace ℝ (Fin 3)), Δ₁) -
      ∏ k, sheetFrozen (curvPsi 1) 0 (1 / 2) (1 / 4194304) 1 1 (fun _ => 1) i j (fun _ => 1) k
        ((0 : EuclideanSpace ℝ (Fin 3)), Δ₁)) / 1| ≤ C := by
  have hz0 : boxMapA (1 / 2) (1 / 4194304) 0 (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
    simp [MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D.boxMapA]
  have hV : jVv (curvPsi 1) 0 (1 / 2) (1 / 4194304) ((0 : EuclideanSpace ℝ (Fin 3)), Δ₁) =
      MathlibExt.Analysis.Scattering.LaunchBoxFeed3D.boxV (curvPsi 1) 0 (1 / 2) Δ₁ := by
    change MathlibExt.Analysis.Scattering.LaunchBoxFeed3D.boxV (curvPsi 1)
      (boxMapA (1 / 2) (1 / 4194304) 0 (0 : EuclideanSpace ℝ (Fin 3))) (1 / 2) Δ₁ = _
    rw [hz0]
  obtain ⟨v1, v2⟩ := boxV_Δ₁ 1 (1 / 2)
  have hsV : cylS (MathlibExt.Analysis.Scattering.LaunchBoxFeed3D.boxV (curvPsi 1) 0 (1 / 2)
      Δ₁) = 1 := by
    unfold cylS; rw [v1, v2]; norm_num
  have hgm : (2 : ℝ) ≤ |bendForm (MathlibExt.Analysis.Scattering.BoxModelOwnBend3D.ownA₁ (1 / 2)
      (curvPsi 1) (boxMapA (1 / 2) (1 / 4194304) 0 0))
      (MathlibExt.Analysis.Scattering.BoxModelOwnBend3D.ownA₂ (1 / 2) (curvPsi 1)
        (boxMapA (1 / 2) (1 / 4194304) 0 0))
      (MathlibExt.Analysis.Scattering.BoxModelOwnBend3D.ownB (1 / 2) (curvPsi 1)
        (boxMapA (1 / 2) (1 / 4194304) 0 0))
      (jVv (curvPsi 1) 0 (1 / 2) (1 / 4194304) (0, Δ₁) 1 /
        cylS (jVv (curvPsi 1) 0 (1 / 2) (1 / 4194304) (0, Δ₁)))
      (jVv (curvPsi 1) 0 (1 / 2) (1 / 4194304) (0, Δ₁) 2 /
        cylS (jVv (curvPsi 1) 0 (1 / 2) (1 / 4194304) (0, Δ₁)))| := by
    rw [hV, hsV, v1, v2, ownA₁_curv, ownA₂_curv, ownB_curv]
    simp [bendForm]
  obtain ⟨f', g', G, η, η', L, hR⟩ := sheet_rels curved_psiFacts (by rw [sqrt_Δ₁]; norm_num)
    (by rw [sqrt_Δ₁, hΔ]; norm_num) (by rw [sqrt_Δ₁, hΔ]; norm_num)
    (F := 1) (S := 1) (χ₀ := 1) (χ := fun _ => 1) (by norm_num) (by norm_num)
    continuous_const (fun _ _ => by norm_num) (m := 2) (by norm_num) hgm
    (by rw [ownA₁_curv, ownA₂_curv, ownB_curv, sqrt_Δ₁, hΔ]; norm_num)
    (by simp only [ownA₁_curv, ownA₂_curv, ownB_curv, hΔ]; norm_num) i j
    (rel_one ((0 : EuclideanSpace ℝ (Fin 3)), Δ₁))
  have sη : 0 ≤ ∑ k, η k := sum_nonneg fun k _ => (hR k).2.1
  have sη' : 0 ≤ ∑ k, η' k := sum_nonneg fun k _ => (hR k).2.2.1
  have sL : 0 ≤ ∑ k, L k := sum_nonneg fun k _ => (hR k).2.2.2
  have hB : 0 ≤ ∏ k, G k := prod_nonneg fun k _ => (hR k).1.G_nonneg
  obtain ⟨h1, -⟩ := sheet_factor_bounds hR (Γ := fun _ => 1) (Γ' := 0) (LΓ := 0)
    (B := ∏ k, G k) (C₀ := ∑ k, η k) (C₁ := (∑ k, η k) * (0 + ∑ k, L k)) (C₂ := ∑ k, η' k)
    (x := 1) (d := 1) (w := 1) le_rfl hB sη (by positivity) sη' zero_le_one zero_le_one
    zero_le_one (hasFDerivAt_const _ _) one_pos (by simp) (by simp) (by simp) (by simp)
    (by simp)
  exact ⟨_, h1⟩

end MathlibExtTest.LaunchSheetProduct3D
