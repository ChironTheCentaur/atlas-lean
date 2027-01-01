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
sheet factors are `Rel` pairs, each from its own factor lemma with its stated constants (every
hypothesis discharged, the ratio factor `Q` set to the constant `1` as its NAMED-input placeholder),
and `sheet_factor_bounds_six` applies with the trivial
envelope `Γ = 1`. The constants here are the factors' own; their uniformity over the box is the
consumer's (axis cone, region B, `t ≤ t₀(F)`), not this test's.
-/

local notation "E3" => EuclideanSpace ℝ (Fin 3)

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
open MathlibExt.Analysis.Scattering.LaunchSheetFactors3D (sheet_density_rel sheet_weightConj_rel
  sheet_tensor_rel)
open MathlibExt.Analysis.Scattering.LaunchWeightConj3D (sumExp)
open Real

/-- info:
'MathlibExt.Analysis.Scattering.LaunchSheetProduct3D.sheet_factor_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sheet_factor_bounds

/-- info:
'MathlibExt.Analysis.Scattering.LaunchSheetProduct3D.sheet_factor_bounds_six'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sheet_factor_bounds_six

/-- info:
'MathlibExt.Analysis.Scattering.LaunchSheetProduct3D.weightEnv_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms weightEnv_le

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

/-- The wiring with the constants kept abstract: six `Rel` pairs with nonnegative constants give
`sheet_factor_bounds_six` with `Γ = 1`, `x = d = w = 1` and the sums as `C₀, C₁, C₂`, `B`. -/
theorem wire {ψ : E3 × E3 → E3} {c Z Δ : E3} {a t F S : ℝ} {χ : ℝ → ℝ}
    {i j : Fin 6} {Q₁ Q₀ : E3 × E3 → ℝ} {f₀ f₁ f₂ f₃ f₄ f₅ g₀ g₁ g₂ g₃ g₄ g₅ : E3 × E3 →L[ℝ] ℝ}
    {G₀ G₁ G₂ G₃ G₄ G₅ η₀ η₁ η₂ η₃ η₄ η₅ η₀' η₁' η₂' η₃' η₄' η₅' L₀ L₁ L₂ L₃ L₄ L₅ : ℝ}
    (h₀ : Rel (sheetTrue ψ c a t F S χ i j Q₁ 0) (sheetFrozen ψ c a t F S χ i j Q₀ 0) f₀ g₀
      (Z, Δ) G₀ η₀ η₀' L₀)
    (h₁ : Rel (sheetTrue ψ c a t F S χ i j Q₁ 1) (sheetFrozen ψ c a t F S χ i j Q₀ 1) f₁ g₁
      (Z, Δ) G₁ η₁ η₁' L₁)
    (h₂ : Rel (sheetTrue ψ c a t F S χ i j Q₁ 2) (sheetFrozen ψ c a t F S χ i j Q₀ 2) f₂ g₂
      (Z, Δ) G₂ η₂ η₂' L₂)
    (h₃ : Rel (sheetTrue ψ c a t F S χ i j Q₁ 3) (sheetFrozen ψ c a t F S χ i j Q₀ 3) f₃ g₃
      (Z, Δ) G₃ η₃ η₃' L₃)
    (h₄ : Rel (sheetTrue ψ c a t F S χ i j Q₁ 4) (sheetFrozen ψ c a t F S χ i j Q₀ 4) f₄ g₄
      (Z, Δ) G₄ η₄ η₄' L₄)
    (h₅ : Rel (sheetTrue ψ c a t F S χ i j Q₁ 5) (sheetFrozen ψ c a t F S χ i j Q₀ 5) f₅ g₅
      (Z, Δ) G₅ η₅ η₅' L₅)
    (hn₀ : 0 ≤ η₀ ∧ 0 ≤ η₀' ∧ 0 ≤ L₀) (hn₁ : 0 ≤ η₁ ∧ 0 ≤ η₁' ∧ 0 ≤ L₁)
    (hn₂ : 0 ≤ η₂ ∧ 0 ≤ η₂' ∧ 0 ≤ L₂) (hn₃ : 0 ≤ η₃ ∧ 0 ≤ η₃' ∧ 0 ≤ L₃)
    (hn₄ : 0 ≤ η₄ ∧ 0 ≤ η₄' ∧ 0 ≤ L₄) (hn₅ : 0 ≤ η₅ ∧ 0 ≤ η₅' ∧ 0 ≤ L₅)
    (hG₀ : 0 ≤ G₀) (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂) (hG₃ : 0 ≤ G₃) (hG₄ : 0 ≤ G₄) (hG₅ : 0 ≤ G₅) :
    ∃ C : ℝ, |(∏ k, sheetTrue ψ c a t F S χ i j Q₁ k (Z, Δ) -
        ∏ k, sheetFrozen ψ c a t F S χ i j Q₀ k (Z, Δ)) / 1| ≤ C := by
  obtain ⟨n0, n0', l0⟩ := hn₀; obtain ⟨n1, n1', l1⟩ := hn₁; obtain ⟨n2, n2', l2⟩ := hn₂
  obtain ⟨n3, n3', l3⟩ := hn₃; obtain ⟨n4, n4', l4⟩ := hn₄; obtain ⟨n5, n5', l5⟩ := hn₅
  obtain ⟨h1, -⟩ := sheet_factor_bounds_six h₀ h₁ h₂ h₃ h₄ h₅ ⟨n0, n0', l0⟩ ⟨n1, n1', l1⟩
    ⟨n2, n2', l2⟩ ⟨n3, n3', l3⟩ ⟨n4, n4', l4⟩ ⟨n5, n5', l5⟩ (Γ := fun _ => 1) (Γ' := 0)
    (LΓ := 0) (B := G₀ * G₁ * G₂ * G₃ * G₄ * G₅) (C₀ := η₀ + η₁ + η₂ + η₃ + η₄ + η₅)
    (C₁ := (η₀ + η₁ + η₂ + η₃ + η₄ + η₅) * (0 + (L₀ + L₁ + L₂ + L₃ + L₄ + L₅)))
    (C₂ := η₀' + η₁' + η₂' + η₃' + η₄' + η₅') (x := 1) (d := 1) (w := 1) le_rfl
    (by positivity) (by positivity) (by positivity) (by positivity) zero_le_one zero_le_one
    zero_le_one (hasFDerivAt_const _ _) one_pos (by simp) (by simp) (by simp) (by simp)
    (by simp)
  exact ⟨_, h1⟩

/-- **The six-factor sheet product at the curved box**: `sheet_factor_bounds_six` applies. -/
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
  have h := curved_psiFacts
  have hs0 : (0 : ℝ) < √(Δ₁ 1 ^ 2 + Δ₁ 2 ^ 2) := by rw [sqrt_Δ₁]; norm_num
  have hsm : (1 / 4194304 : ℝ) * (2 * 16 * ‖Δ₁‖ ^ 2 + 0 / (2 * (1 / 2)) * ‖Δ₁‖ ^ 3) ≤
      √(Δ₁ 1 ^ 2 + Δ₁ 2 ^ 2) / 2 := by rw [sqrt_Δ₁, hΔ]; norm_num
  -- each factor from its own lemma, with the constants that lemma states
  obtain ⟨D₁, D₀, rD⟩ := sheet_density_rel h
    (by simp only [ownA₁_curv, ownA₂_curv, ownB_curv, hΔ]; norm_num)
  obtain ⟨S₁, S₀, rS⟩ := sheet_invS2_rel h hs0 hsm
  have hWC := sheet_weightConj_rel h hs0 hsm (by rw [sqrt_Δ₁, hΔ]; norm_num)
    (F := 1) (S := 1) (χ₀ := 1) (χ := fun _ => 1) (by norm_num) (by norm_num)
    continuous_const (fun _ _ => by norm_num) (m := 2) (by norm_num) hgm
    (by rw [ownA₁_curv, ownA₂_curv, ownB_curv, sqrt_Δ₁, hΔ]; norm_num)
  dsimp only at hWC
  obtain ⟨ηκ, ηκ', Bκ, Lκ, -, -, -, -, W₁, W₀, Gw, rW, -⟩ := hWC
  obtain ⟨Ti₁, Ti₀, rTi⟩ := sheet_tensor_rel h hs0 hsm i
  obtain ⟨Tj₁, Tj₀, rTj⟩ := sheet_tensor_rel h hs0 hsm j
  obtain ⟨r0, n0⟩ := rel_max_zero rD
  obtain ⟨r1, n1⟩ := rel_max_zero rS
  obtain ⟨r2, n2⟩ := rel_max_zero rW
  obtain ⟨r3, n3⟩ := rel_max_zero rTi
  obtain ⟨r4, n4⟩ := rel_max_zero rTj
  obtain ⟨r5, n5⟩ := rel_max_zero (rel_one ((0 : EuclideanSpace ℝ (Fin 3)), Δ₁))
  have g0 := r0.G_nonneg; have g1 := r1.G_nonneg; have g2 := r2.G_nonneg
  have g3 := r3.G_nonneg; have g4 := r4.G_nonneg; have g5 := r5.G_nonneg
  exact wire r0 r1 r2 r3 r4 r5 n0 n1 n2 n3 n4 n5 g0 g1 g2 g3 g4 g5

/-- `weightEnv_le` at `F = 4`, `κ = s = 1`, `η = 1` (its hypothesis holds with equality). -/
example (l : ℝ) : rexp 1 * rexp (sumExp 4 1 l l 1) ≤
    rexp (-(4 / 4 * 1 * 1 ^ 2)) * rexp (-(4 / (2 * 1) * (l + 1 * 1) ^ 2)) :=
  weightEnv_le one_pos (by norm_num)

end MathlibExtTest.LaunchSheetProduct3D
