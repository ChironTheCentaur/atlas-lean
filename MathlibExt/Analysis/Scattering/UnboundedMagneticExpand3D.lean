/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticTwist3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D

/-!
# Step 0 on a CGO pair (Theorem A, MS6b)

For `u₁ = e^{x·ζ} f₁` and `u₂ = e^{−x·ζ} f₂` (gradients `e^{±x·ζ}(Dfⱼ ± ζ fⱼ)`) the Step 0
integrand is exactly
`−2i (ζ·H) f₁ f₂ + stepZeroIntegrand P₁ P₂ f₁ Df₁ f₂ Df₂`, `H = A₁ − A₂`
(`stepZero_cgo`): the exponentials cancel, the `ζ` in the `q`-gradient terms cancel, and the only
`ζ` left is the main term of Haberman's I (H:l.1160-1170). Sign sub-test: the coefficient is
`−2i`, not `+2i` and not `−i` (gate plants).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D

open MeasureTheory
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticConjForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D

/-- The Step 0 integrand of a pair scaled by `c, d` with `c d = 1`. -/
theorem stepZero_scale (P₁ P₂ : MagPot) {c d : ℂ} (hcd : c * d = 1) (ζ : Fin 3 → ℂ)
    (f₁ : R3 → ℂ) (Df₁ : Fin 3 → R3 → ℂ) (f₂ : R3 → ℂ) (Df₂ : Fin 3 → R3 → ℂ) (x : R3) :
    stepZeroIntegrand P₁ P₂ (fun y => c * f₁ y) (fun j y => c * (Df₁ j y + ζ j * f₁ y))
        (fun y => d * f₂ y) (fun j y => d * (Df₂ j y + -ζ j * f₂ y)) x =
      -2 * Complex.I * (∑ j, ζ j * ((P₁.A j x : ℂ) - P₂.A j x)) * (f₁ x * f₂ x) +
        stepZeroIntegrand P₁ P₂ f₁ Df₁ f₂ Df₂ x := by
  rw [← one_mul (_ + stepZeroIntegrand P₁ P₂ f₁ Df₁ f₂ Df₂ x), ← hcd]
  simp only [stepZeroIntegrand, Fin.sum_univ_three]
  ring

/-- **MS6b: Step 0 on a CGO pair.** `u₁ = e^{x·ζ}f₁` (frame `F`), `u₂ = e^{−x·ζ}f₂` (frame
`F.neg`): `stepZero(u₁, u₂) = −2i(ζ·H) f₁f₂ + stepZero(f₁, f₂)`. -/
theorem stepZero_cgo (P₁ P₂ : MagPot) (τ : ℝ) (F : HabFrame) (f₁ : R3 → ℂ)
    (Df₁ : Fin 3 → R3 → ℂ) (f₂ : R3 → ℂ) (Df₂ : Fin 3 → R3 → ℂ) (x : R3) :
    stepZeroIntegrand P₁ P₂ (cgoU τ F f₁) (cgoG τ F f₁ Df₁) (cgoU τ F.neg f₂)
        (cgoG τ F.neg f₂ Df₂) x =
      -2 * Complex.I * (∑ j, habZeta τ F j * ((P₁.A j x : ℂ) - P₂.A j x)) * (f₁ x * f₂ x) +
        stepZeroIntegrand P₁ P₂ f₁ Df₁ f₂ Df₂ x := by
  have h := stepZero_scale P₁ P₂ (habCGOExp_mul_neg τ F x) (habZeta τ F) f₁ Df₁ f₂ Df₂ x
  rw [← h]
  simp only [stepZeroIntegrand, cgoU, cgoG, habZeta_neg]

/-- Haberman's frame `ζ(τ, U) = τ U(e₁ + i e₂)` as a kit frame: `e1 = U e₁`, `e2 = −U e₂`
(the kit writes `ζ = τ(e1 − i e2)`). -/
def rotHabFrame (U : Rot) : HabFrame where
  e1 := rotU U (bv 0)
  e2 := -rotU U (bv 1)
  norm_e1 := by rw [LinearIsometryEquiv.norm_map, norm_bv]
  norm_e2 := by rw [norm_neg, LinearIsometryEquiv.norm_map, norm_bv]
  inner_e1_e2 := by
    rw [inner_neg_right, LinearIsometryEquiv.inner_map_map, neg_eq_zero]
    simp [bv, EuclideanSpace.inner_single_left]

theorem habZeta_rotHabFrame (τ : ℝ) (U : Rot) (j : Fin 3) :
    habZeta τ (rotHabFrame U) j = τ * rotFrameZ U j := by
  simp only [habZeta, rotHabFrame, rotFrameZ, PiLp.neg_apply]
  push_cast; ring

/-- **MS6b in Haberman's frame.** `stepZero(u₁, u₂) = −2iτ Σⱼ U(e₁+ie₂)ⱼ Hⱼ f₁f₂ +
stepZero(f₁, f₂)`. -/
theorem stepZero_cgo_rot (P₁ P₂ : MagPot) (τ : ℝ) (U : Rot) (f₁ : R3 → ℂ)
    (Df₁ : Fin 3 → R3 → ℂ) (f₂ : R3 → ℂ) (Df₂ : Fin 3 → R3 → ℂ) (x : R3) :
    stepZeroIntegrand P₁ P₂ (cgoU τ (rotHabFrame U) f₁) (cgoG τ (rotHabFrame U) f₁ Df₁)
        (cgoU τ (rotHabFrame U).neg f₂) (cgoG τ (rotHabFrame U).neg f₂ Df₂) x =
      -2 * Complex.I * τ * (∑ j, rotFrameZ U j * ((P₁.A j x : ℂ) - P₂.A j x)) * (f₁ x * f₂ x) +
        stepZeroIntegrand P₁ P₂ f₁ Df₁ f₂ Df₂ x := by
  rw [stepZero_cgo]
  simp only [habZeta_rotHabFrame, mul_assoc, ← Finset.mul_sum]

end MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
