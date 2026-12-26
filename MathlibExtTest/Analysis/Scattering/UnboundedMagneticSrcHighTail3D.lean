/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcHighTail3D

open MeasureTheory
open scoped SchwartzMap ENNReal FourierTransform ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D (tri)
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D (lpLow lpBump kerW)

/-! Statement freeze for assembly rung A2-3c-3b (far tail; `P_{≤N}` keeps real functions real). -/

example {ψ : R3 → ℂ} (hψm : AEStronglyMeasurable ψ volume) (hψ : ∀ x, ‖ψ x‖ ≤ 1)
    {s : ℝ} (hs0 : -1 < s) (hs1 : s ≤ 1) {M : ℝ} (hM : 0 < M) {A : R3 → ℂ} (hA : Integrable A)
    {b : R3 → ℂ} (hb : AEStronglyMeasurable b volume) {τ : ℝ} (hτ : 0 < τ) (F : HabFrame)
    (v : 𝓢(R3, ℂ)) :
    ‖tri (fun x => ψ x * (A x - lpLow M A x)) b v‖ₑ ≤
      kerW s (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ) * ENNReal.ofReal (M ^ (-s)) *
        slobD s A ^ (1 / 3 : ℝ) * eLpNorm b 6 volume *
          ((ENNReal.ofReal τ)⁻¹ * habX τ F (1 / 2) v) ^ (1 / 2 : ℝ) :=
  tri_tail_le hψm hψ hs0 hs1 hM hA hb hτ F v

example (N : ℝ) {A : R3 → ℂ} (hA : ∀ x, conj (A x) = A x) (x : R3) :
    conj (lpLow N A x) = lpLow N A x :=
  conj_lpLow N hA x
