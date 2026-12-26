/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcA2_3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D MeasureTheory
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open scoped ENNReal SchwartzMap

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! Statement freeze for assembly rung A2-0 (the `A²` term of the source). -/

example {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (w : 𝓢(R3, ℂ)) :
    eLpNorm (⇑w) 2 volume ^ 2 ≤ (ENNReal.ofReal τ)⁻¹ * habX τ F (1 / 2) w :=
  eLpNorm_two_sq_le_habX hτ F w

example {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {A B a : R3 → ℂ}
    (hA : AEStronglyMeasurable A volume) (hB : AEStronglyMeasurable B volume)
    (ha : AEStronglyMeasurable a volume) (w : 𝓢(R3, ℂ)) :
    ‖∫ x, A x * B x * a x * w x‖ₑ ^ 2 ≤
      (eLpNorm A 4 volume * eLpNorm B 4 volume * eLpNorm a ⊤ volume) ^ 2 *
        ((ENNReal.ofReal τ)⁻¹ * habX τ F (1 / 2) w) :=
  habA2_src_le hτ F hA hB ha w
