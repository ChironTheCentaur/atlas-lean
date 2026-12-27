/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcGrad3D

open MeasureTheory
open scoped SchwartzMap ENNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D

/-! Statement freeze for assembly rung A2-2 (the `A·∇` piece of the source). -/

example (P : MagPot) :
    gradDatum P = ⟨P.A, 0, fun j x => -(Complex.I * (P.A j x : ℂ))⟩ := rfl

example {P : MagPot} (hP : MagIntCoeff P) (v w : 𝓢(R3, ℂ)) :
    ∫ x, srcAgradI P w v x = (∫ x, srcQI (gradDatum P) w v x) +
      ∫ x, ∑ j, 2 * Complex.I * (P.A j x : ℂ) * sGrad v j x * w x :=
  integral_srcAgradI_eq hP v w

example {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {P : MagPot} (hP : MagIntCoeff P)
    (v w : 𝓢(R3, ℂ)) :
    ‖∫ x, ∑ j, 2 * Complex.I * (P.A j x : ℂ) * sGrad v j x * w x‖ₑ ≤
      2 * (∑ j, eLpNorm (fun x => (P.A j x : ℂ)) 4 volume * eLpNorm (sGrad v j) 4 volume) *
        ((ENNReal.ofReal τ)⁻¹ * habX τ F (1 / 2) w) ^ (1 / 2 : ℝ) :=
  norm_integral_gradRest_le hτ F hP v w
