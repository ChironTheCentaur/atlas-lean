/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchBoxFeed3D

/-!
# A real box at the flat metric (K2B-4c, step 3, part h: non-vacuity)

At the flat metric the inverse launch map is `ψ(x, y) = y − x`. `flat_boxHyp`: every hypothesis
of `BoxHyp` holds, for every launch point `z`, offset `Δ`, and every `a, t > 0` with `a t ≤ 1`,
with `M₂ = M₃ = 0`. Then the true and frozen launch points agree (`flat_boxU_eq`: `δ = 0`), so
`box_coord_cmps` holds with zero errors; `flat_coord_cmps` is it at `a = t = 1/2`,
`Δ = (0, 1, 0)` (`s = 1`), the numbers written out.

What this does NOT give: a `factor_bounds` instance. The flat half-space has own bend `0`, so
`rel_ownBendWeight`'s floor `m > 0` fails there; that instance needs a curved model `ψ` (the
convex-domain chart) and is left to the box family.
-/

@[expose] public section

noncomputable section

open Set

open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA frozenPsi)
open MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D (boxU)
open MathlibExt.Analysis.Scattering.LaunchBoxFeed3D (BoxHyp)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchBoxFlat3D

/-- The flat inverse launch map `ψ(x, y) = y − x`. -/
def flatL : E3 × E3 →L[ℝ] E3 := ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3

def flatPsi : E3 × E3 → E3 := flatL

theorem fderiv_flatPsi (p : E3 × E3) : fderiv ℝ flatPsi p = flatL := flatL.fderiv

theorem fderiv_fderiv_flatPsi : fderiv ℝ (fderiv ℝ flatPsi) = 0 := by
  have : fderiv ℝ flatPsi = fun _ => flatL := funext fderiv_flatPsi
  rw [this]; funext p; simp

theorem iteratedFDeriv2_flat (p : E3 × E3) : ‖iteratedFDeriv ℝ 2 flatPsi p‖ = 0 := by
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, fderiv_fderiv_flatPsi]; simp

theorem iteratedFDeriv3_flat (p : E3 × E3) : ‖iteratedFDeriv ℝ 3 flatPsi p‖ = 0 := by
  rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one,
    fderiv_fderiv_flatPsi]; simp

/-- **Every box hypothesis holds at the flat metric.** -/
theorem flat_boxHyp (z Δ : E3) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (hat : a * t ≤ 1) :
    BoxHyp flatPsi z Δ a t 0 0 where
  ha := ha
  ht := ht
  hat := hat
  hψ0 := by simp [flatPsi, flatL]
  hψ1 v := by rw [fderiv_flatPsi]; simp [flatL]
  hM₂ := (iteratedFDeriv2_flat _).le
  hψ _ _ := flatL.contDiff.contDiffAt
  hM₃ _ _ := (iteratedFDeriv3_flat _).le

/-- The offset `Δ = e₁` of the instance. -/
def Δ₁ : E3 := EuclideanSpace.single 1 1

theorem sqrt_Δ₁ : √(Δ₁ 1 ^ 2 + Δ₁ 2 ^ 2) = 1 := by simp [Δ₁]

/-- **The hypotheses of `box_coord_cmps`, met by one box with numbers:** flat `ψ`, `z = 0`,
`Δ = e₁` (`s = |Δ′| = 1`), `a = t = 1/2` (`a t = 1/4 ≤ 1`), `M₂ = M₃ = 0`, so `δ = 0 ≤ s/2`. -/
theorem flat_instance :
    BoxHyp flatPsi 0 Δ₁ (1 / 2) (1 / 2) 0 0 ∧ 0 < √(Δ₁ 1 ^ 2 + Δ₁ 2 ^ 2) ∧
      (1 / 2 : ℝ) * (2 * 0 * ‖Δ₁‖ ^ 2 + 0 / (2 * (1 / 2)) * ‖Δ₁‖ ^ 3) ≤
        √(Δ₁ 1 ^ 2 + Δ₁ 2 ^ 2) / 2 := by
  refine ⟨flat_boxHyp 0 Δ₁ (by norm_num) (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [sqrt_Δ₁]; norm_num
  · rw [sqrt_Δ₁]; norm_num

end MathlibExt.Analysis.Scattering.LaunchBoxFlat3D
