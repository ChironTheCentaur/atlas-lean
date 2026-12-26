/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D

open MeasureTheory
open scoped SchwartzMap ENNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrc3D

/-! Statement freeze for assembly rung A2-1 (split of the source functional). -/

example (τ : ℝ) (F : HabFrame) (P : MagPot) (a w : 𝓢(R3, ℂ)) :
    srcA τ F P a w = (∫ x, srcA2I P w (schwartzConj a) x) +
      (∫ x, srcAgradI P w (schwartzConj a) x) + (∫ x, srcAzetaI τ F P w (schwartzConj a) x) -
        ∫ x, conj (habDeltaZeta τ F a x) * w x := rfl

example (P : MagPot) (u v : 𝓢(R3, ℂ)) (x : R3) :
    srcA2I P u v x = ∑ j, (P.A j x : ℂ) ^ 2 * (u x * v x) := rfl

example (τ : ℝ) (F : HabFrame) {P : MagPot} (hP : MagIntCoeff P) (a w : 𝓢(R3, ℂ)) :
    magSrc τ F hP a w = srcA τ F P a w + srcQ P a w :=
  magSrc_eq_srcA_add_srcQ τ F hP a w

example {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {P : MagPot} (hP : MagIntCoeff P)
    (v w : 𝓢(R3, ℂ)) :
    ‖∫ x, srcA2I P w v x‖ₑ ≤ (∑ j, eLpNorm (fun x => (P.A j x : ℂ)) 4 volume ^ 2) *
      eLpNorm (⇑v) ⊤ volume * ((ENNReal.ofReal τ)⁻¹ * habX τ F (1 / 2) w) ^ (1 / 2 : ℝ) :=
  norm_integral_srcA2I_le hτ F hP v w
