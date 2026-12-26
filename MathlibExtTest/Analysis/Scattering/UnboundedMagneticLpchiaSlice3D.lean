/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaSlice3D

open MeasureTheory Real
open scoped ENNReal FourierTransform ContDiff
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

/-! Statement freeze for rung A2-3d-4a (slices and slice ellipticity, Lemma lpchia). -/

example {G : EuclideanSpace ℝ (Fin 3) → ℂ} (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G)
    (h : ℝ) (a : Fin 2) (η : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (sl (pd (Fin.castSucc a) G) h) η = 2 * π * Complex.I * (η a : ℂ) * 𝓕 (sl G h) η :=
  fourier_sl_pd hG hc h a η

example (K : ℝ × ℝ → ℂ) (G : EuclideanSpace ℝ (Fin 3) → ℂ) (h : ℝ) :
    sl (planeConv K G) h = planeConv2 K (sl G h) := sl_planeConv K G h

example {G : EuclideanSpace ℝ (Fin 3) → ℂ} (hG : Measurable G) (h : ℝ) :
    ∫⁻ z, ‖sl G h z‖ₑ ^ (2 : ℝ) = sliceP 2 G (hgt h) := lintegral_sl_eq_sliceP hG h

example {K : ℝ × ℝ → ℂ} (hK : Integrable K) (hKm : Measurable K) {c : ℝ}
    (hm : ∀ η : EuclideanSpace ℝ (Fin 2),
      ‖∫ y, (𝐞 (-inner ℝ (ofPl y) η) : ℂ) * K y‖ ≤ c * ‖(η 0 : ℂ) + Complex.I * η 1‖)
    {F : EuclideanSpace ℝ (Fin 2) → ℂ} (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) :
    ∫⁻ z, ‖planeConv2 K F z‖ₑ ^ 2 ≤
      ENNReal.ofReal ((c / (2 * π)) ^ 2) * ∫⁻ z, ‖dbarS F z‖ₑ ^ 2 :=
  slice_elliptic' hK hKm hm hF hFc
