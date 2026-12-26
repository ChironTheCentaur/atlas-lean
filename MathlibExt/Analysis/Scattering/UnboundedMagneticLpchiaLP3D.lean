/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaSlice3D

/-!
# Plane frequency pieces and their ellipticity (rung A2-3d-4b of Lemma lpchia)

Plan: `haberman-mag-stab-3d/a2/LPCHIA_D4.md` (tool (E)). Theorem A is **possibly new**; this file is
one step of Lemma lpchia (arXiv 1512.01580), not the theorem.

`lpK κ` is the plane kernel with the product symbol `φ(η₁/κ)φ(η₂/κ) − φ(2η₁/κ)φ(2η₂/κ)`
(`φ = phiB`, `= 1` on `[-1, 1]`). The symbol vanishes on the square `|ηᵢ| ≤ κ/2` and is at most
`2`, so it is `≤ (4/κ)|η₁ + iη₂|`; by `slice_elliptic'` every slice of `lpK κ ∗ G` has
`L²` mass `≤ (2/(πκ))²` times that of `∂̄G`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

open MeasureTheory Real FourierTransform
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open scoped ENNReal ContDiff

local notation "R3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The plane symbol of a kernel. -/
def symK (K : ℝ × ℝ → ℂ) (η : E2) : ℂ := ∫ y, (𝐞 (-inner ℝ (ofPl y) η) : ℂ) * K y

theorem symK_scaleK {μ l : ℝ} (hμ : 0 < μ) (hl : 0 < l) (k1 k2 : ℝ → ℂ) (η : E2) :
    symK (scaleK μ l k1 k2) η = 𝓕 k1 (η 0 / μ) * 𝓕 k2 (η 1 / l) := by
  unfold symK
  simp_rw [inner_ofPl, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul, scaleK]
  have : ∀ y : ℝ × ℝ, (𝐞 (-(y.1 * η 0)) : ℂ) * (𝐞 (-(y.2 * η 1)) : ℂ) *
      ((μ : ℂ) * k1 (μ * y.1) * ((l : ℂ) * k2 (l * y.2))) =
      ((𝐞 (-(y.1 * η 0)) : ℂ) * ((μ : ℂ) * k1 (μ * y.1))) *
      ((𝐞 (-(y.2 * η 1)) : ℂ) * ((l : ℂ) * k2 (l * y.2))) := fun y => by ring
  simp_rw [this]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod_mul (fun s => (𝐞 (-(s * η 0)) : ℂ) * ((μ : ℂ) * k1 (μ * s)))
      (fun t => (𝐞 (-(t * η 1)) : ℂ) * ((l : ℂ) * k2 (l * t))),
    integral_fourierChar_scale hμ, integral_fourierChar_scale hl]

theorem integrable_scaleK' {μ l : ℝ} (hμ : 0 < μ) (hl : 0 < l) {k1 k2 : ℝ → ℂ}
    (hk1 : Integrable k1) (hk2 : Integrable k2) : Integrable (scaleK μ l k1 k2) := by
  unfold scaleK
  exact ((hk1.comp_mul_left' hμ.ne').const_mul _).mul_prod
    ((hk2.comp_mul_left' hl.ne').const_mul _)

theorem symK_sub {K L : ℝ × ℝ → ℂ} (hK : Integrable K) (hL : Integrable L) (η : E2) :
    symK (K - L) η = symK K η - symK L η := by
  unfold symK
  simp_rw [Pi.sub_apply, mul_sub]
  refine integral_sub ?_ ?_
  · exact hK.bdd_mul (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun y => by simp)
  · exact hL.bdd_mul (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun y => by simp)

/-- The plane frequency piece at scale `κ`. -/
def lpK (κ : ℝ) : ℝ × ℝ → ℂ := scaleK κ κ kB kB - scaleK (κ / 2) (κ / 2) kB kB

theorem integrable_lpK {κ : ℝ} (hκ : 0 < κ) : Integrable (lpK κ) :=
  (integrable_scaleK' hκ hκ integrable_kB integrable_kB).sub
    (integrable_scaleK' (by positivity) (by positivity) integrable_kB integrable_kB)

theorem measurable_lpK (κ : ℝ) : Measurable (lpK κ) :=
  (measurable_scaleK measurable_kB measurable_kB).sub
    (measurable_scaleK measurable_kB measurable_kB)

theorem fourier_kB (t : ℝ) : 𝓕 kB t = (phiB t : ℂ) := by
  rw [kB, isBump_kB.fourier_kerOf, one_mul]

theorem symK_lpK {κ : ℝ} (hκ : 0 < κ) (η : E2) :
    symK (lpK κ) η = (phiB (η 0 / κ) * phiB (η 1 / κ) -
      phiB (η 0 / (κ / 2)) * phiB (η 1 / (κ / 2)) : ℝ) := by
  rw [lpK, symK_sub (integrable_scaleK' hκ hκ integrable_kB integrable_kB)
    (integrable_scaleK' (by positivity) (by positivity) integrable_kB integrable_kB),
    symK_scaleK hκ hκ kB kB,
    symK_scaleK (by positivity) (by positivity) kB kB]
  simp only [fourier_kB]; push_cast; ring

theorem norm_symK_lpK_le {κ : ℝ} (hκ : 0 < κ) (η : E2) :
    ‖symK (lpK κ) η‖ ≤ 4 / κ * ‖(η 0 : ℂ) + Complex.I * η 1‖ := by
  rw [symK_lpK hκ, Complex.norm_real, Real.norm_eq_abs]
  have hn0 : |η 0| ≤ ‖(η 0 : ℂ) + Complex.I * η 1‖ := by
    have := Complex.abs_re_le_norm ((η 0 : ℂ) + Complex.I * η 1); simpa using this
  have hn1 : |η 1| ≤ ‖(η 0 : ℂ) + Complex.I * η 1‖ := by
    have := Complex.abs_im_le_norm ((η 0 : ℂ) + Complex.I * η 1); simpa using this
  by_cases h : |η 0| ≤ κ / 2 ∧ |η 1| ≤ κ / 2
  · have e : ∀ a : ℝ, |a| ≤ κ / 2 → phiB (a / κ) = 1 ∧ phiB (a / (κ / 2)) = 1 := fun a ha =>
      ⟨phiB_eq_one (by rw [abs_div, abs_of_pos hκ, div_le_one hκ]; linarith),
        phiB_eq_one (by rw [abs_div, abs_of_pos (by positivity : 0 < κ / 2),
          div_le_one (by positivity)]; exact ha)⟩
    rw [(e _ h.1).1, (e _ h.2).1, (e _ h.1).2, (e _ h.2).2]
    simp only [mul_one, sub_self, abs_zero]; positivity
  · have hbig : κ / 2 ≤ ‖(η 0 : ℂ) + Complex.I * η 1‖ := by
      rcases not_and_or.1 h with h | h <;> rw [not_le] at h <;> linarith
    have hb : |phiB (η 0 / κ) * phiB (η 1 / κ) - phiB (η 0 / (κ / 2)) * phiB (η 1 / (κ / 2))|
        ≤ 2 := by
      have := fun t => phiB_nonneg t; have := fun t => phiB_le_one t
      rw [abs_le]; constructor <;> nlinarith [phiB_nonneg (η 0 / κ), phiB_nonneg (η 1 / κ),
        phiB_le_one (η 0 / κ), phiB_le_one (η 1 / κ), phiB_nonneg (η 0 / (κ / 2)),
        phiB_nonneg (η 1 / (κ / 2)), phiB_le_one (η 0 / (κ / 2)), phiB_le_one (η 1 / (κ / 2))]
    calc _ ≤ 2 := hb
      _ = 4 / κ * (κ / 2) := by field_simp; ring
      _ ≤ _ := by gcongr

/-- **Ellipticity of the plane pieces** on one slice. -/
theorem lintegral_lpK_slice_le {κ : ℝ} (hκ : 0 < κ) {F : E2 → ℂ} (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) :
    ∫⁻ z, ‖planeConv2 (lpK κ) F z‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 / (π * κ)) ^ 2) * ∫⁻ z, ‖dbarS F z‖ₑ ^ 2 := by
  have h := slice_elliptic' (integrable_lpK hκ) (measurable_lpK κ)
    (c := 4 / κ) (fun η => norm_symK_lpK_le hκ η) hF hFc
  have e : 4 / κ / (2 * π) = 2 / (π * κ) := by field_simp; ring
  rwa [e] at h

/-- The plane `∂̄` in the standard frame: `∂₁ + i ∂₂` (Lean indices `0, 1`). -/
def dbar3 (G : R3 → ℂ) (x : R3) : ℂ := pd 0 G x + Complex.I * pd 1 G x

theorem dbarS_sl {G : R3 → ℂ} (hG : ContDiff ℝ ∞ G) (h : ℝ) :
    dbarS (sl G h) = sl (dbar3 G) h := by
  funext z
  have e0 := sl_pd hG h 0 z
  have e1 := sl_pd hG h 1 z
  simp only [sl, dbar3] at e0 e1 ⊢
  simp only [dbarS]
  rw [← e0, ← e1]; rfl

/-- **Ellipticity of the plane pieces, 3D form**: every slice of `lpK κ ∗ G` has `L²` mass at most
`(2/(πκ))²` times that of `∂̄G`. -/
theorem sliceP_lpK_le {κ : ℝ} (hκ : 0 < κ) {G : R3 → ℂ} (hG : ContDiff ℝ ∞ G)
    (hGc : HasCompactSupport G) (h : ℝ) :
    sliceP 2 (planeConv (lpK κ) G) (hgt h) ≤
      ENNReal.ofReal ((2 / (π * κ)) ^ 2) * sliceP 2 (dbar3 G) (hgt h) := by
  have hPm : Measurable (planeConv (lpK κ) G) :=
    measurable_planeConv (measurable_lpK κ) hG.continuous.measurable
  have hDm : Measurable (dbar3 G) := by
    have h0 := (hG.continuous_fderiv (n := ∞) (by simp))
    unfold dbar3 pd
    exact (by fun_prop : Continuous fun x => fderiv ℝ G x (EuclideanSpace.single 0 1) +
      Complex.I * fderiv ℝ G x (EuclideanSpace.single 1 1)).measurable
  rw [← lintegral_sl_eq_sliceP hPm, ← lintegral_sl_eq_sliceP hDm, sl_planeConv,
    ← dbarS_sl hG h]
  have hF := contDiff_sl hG h
  have hFc := hasCompactSupport_sl hGc h
  have := lintegral_lpK_slice_le hκ hF hFc
  simp only [ENNReal.rpow_two]
  exact this

end MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
