/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaLP3D

open MeasureTheory Real
open scoped ENNReal FourierTransform ContDiff
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

/-! Statement freeze for rung A2-3d-4b (plane pieces and their ellipticity, Lemma lpchia). -/

example (κ : ℝ) : lpK κ = scaleK κ κ kB kB - scaleK (κ / 2) (κ / 2) kB kB := rfl

example {κ : ℝ} (hκ : 0 < κ) (η : EuclideanSpace ℝ (Fin 2)) :
    ‖symK (lpK κ) η‖ ≤ 4 / κ * ‖(η 0 : ℂ) + Complex.I * η 1‖ := norm_symK_lpK_le hκ η

example {κ : ℝ} (hκ : 0 < κ) {G : EuclideanSpace ℝ (Fin 3) → ℂ} (hG : ContDiff ℝ ∞ G)
    (hGc : HasCompactSupport G) (h : ℝ) :
    sliceP 2 (planeConv (lpK κ) G) (hgt h) ≤
      ENNReal.ofReal ((2 / (π * κ)) ^ 2) * sliceP 2 (dbar3 G) (hgt h) :=
  sliceP_lpK_le hκ hG hGc h
