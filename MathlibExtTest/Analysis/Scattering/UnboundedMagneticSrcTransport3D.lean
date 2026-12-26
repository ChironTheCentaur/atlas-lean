/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcTransport3D

open MeasureTheory LineDeriv
open scoped SchwartzMap ENNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D

/-! Statement freeze for assembly rung A2-3a (the transport identity). -/

example (τ : ℝ) (F : HabFrame) (Alow : Fin 3 → R3 → ℝ) (a : 𝓢(R3, ℂ)) (x : R3) :
    transDefect τ F Alow a x = (∑ m, habZeta τ F m * (∂_{unitE m} a : 𝓢(R3, ℂ)) x) +
      Complex.I * (∑ m, habZeta τ F m * (Alow m x : ℂ)) * a x := rfl

example (τ : ℝ) (F : HabFrame) (P : MagPot) (Alow : Fin 3 → R3 → ℝ) (a w : 𝓢(R3, ℂ)) (x : R3) :
    srcAzetaI τ F P w (schwartzConj a) x - conj (habDeltaZeta τ F a x) * w x =
      (∑ j, 2 * Complex.I * conj (habZeta τ F j) * ((P.A j x - Alow j x : ℝ) : ℂ) *
          (w x * conj (a x))) -
        conj (lapS a x) * w x - 2 * conj (transDefect τ F Alow a x) * w x :=
  srcAzetaI_sub_delta τ F P Alow a w x

example (τ : ℝ) (F : HabFrame) {P : MagPot} (hP : MagIntCoeff P)
    {Alow : Fin 3 → R3 → ℝ} (hA : ∀ m, Integrable fun x => (Alow m x : ℂ)) (a w : 𝓢(R3, ℂ)) :
    srcA τ F P a w = (∫ x, srcA2I P w (schwartzConj a) x) +
      ((∫ x, srcQI (gradDatum P) w (schwartzConj a) x) +
        ∫ x, ∑ j, 2 * Complex.I * (P.A j x : ℂ) * sGrad (schwartzConj a) j x * w x) +
      ((∫ x, srcHighI τ F P Alow a w x) - (∫ x, conj (lapS a x) * w x) -
        2 * ∫ x, conj (transDefect τ F Alow a x) * w x) :=
  srcA_eq τ F hP hA a w
