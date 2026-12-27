/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcHighData3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticU1Full3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcA2_3D
public import MathlibExt.Analysis.Scattering.HabermanLemma42Low3D

/-!
# The far tail of the high part (assembly rung A2-3c-3b)

Rung A2-3c of `haberman-mag-stab-3d/a2/HANDOFF_A2.md`. Wording: Theorem A is **possibly new**;
this file bounds one term of the source, it does not prove the theorem.

`tri_tail_le`: Hölder `(3, 6, 2)` with `‖A − P_{≤M} A‖₃ ≲ M^{-s} D_s(A)^{1/3}` and
`‖v‖₂² ≤ τ⁻¹ X`:
`‖∫ ψ (A − P_{≤M} A) b v̄‖ ≤ W M^{-s} D_s(A)^{1/3} ‖b‖₆ (τ⁻¹ X)^{1/2}` for `|ψ| ≤ 1`.
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D

open MeasureTheory Real Set
open scoped SchwartzMap ENNReal FourierTransform ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D (tri)
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D (lpLow lpBump kerW)

theorem continuous_lpLow {N : ℝ} (hN : 0 < N) {A : R3 → ℂ} (hA : Integrable A) :
    Continuous (lpLow N A) := by
  rw [show lpLow N A = mcut lpBump N A by
    unfold lpLow mcut; simp only [HabermanDyadicSlob3D.lpBump_apply]]
  exact HabermanAvgInterp3D.continuous_mcut hN lpBump hA

theorem eLpNorm_mul_le_of_norm_le_one {ψ f : R3 → ℂ}
    (hm : AEStronglyMeasurable (fun x => ψ x * f x) volume) (hψ : ∀ x, ‖ψ x‖ ≤ 1) :
    eLpNorm (fun x => ψ x * f x) 3 volume ≤ eLpNorm f 3 volume := by
  refine eLpNorm_mono hm fun x => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hψ x)

/-- **Far tail.** -/
theorem tri_tail_le {ψ : R3 → ℂ} (hψm : AEStronglyMeasurable ψ volume) (hψ : ∀ x, ‖ψ x‖ ≤ 1)
    {s : ℝ} (hs0 : -1 < s) (hs1 : s ≤ 1) {M : ℝ} (hM : 0 < M) {A : R3 → ℂ} (hA : Integrable A)
    {b : R3 → ℂ} (hb : AEStronglyMeasurable b volume) {τ : ℝ} (hτ : 0 < τ) (F : HabFrame)
    (v : 𝓢(R3, ℂ)) :
    ‖tri (fun x => ψ x * (A x - lpLow M A x)) b v‖ₑ ≤
      kerW s (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ) * ENNReal.ofReal (M ^ (-s)) *
        slobD s A ^ (1 / 3 : ℝ) * eLpNorm b 6 volume *
          ((ENNReal.ofReal τ)⁻¹ * habX τ F (1 / 2) v) ^ (1 / 2 : ℝ) := by
  have hd : AEStronglyMeasurable (fun x => ψ x * (A x - lpLow M A x)) volume :=
    hψm.mul (hA.aestronglyMeasurable.sub (continuous_lpLow hM hA).aestronglyMeasurable)
  have h1 := UnboundedMagneticUniformA3D.enorm_integral_mul_conj_le' hd hb
    v.continuous.aestronglyMeasurable
  have h2 : eLpNorm (fun x => ψ x * (A x - lpLow M A x)) 3 volume ≤
      kerW s (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ) * ENNReal.ofReal (M ^ (-s)) *
        slobD s A ^ (1 / 3 : ℝ) :=
    (eLpNorm_mul_le_of_norm_le_one hd hψ).trans (eLpNorm_sub_lpLow_le hs0 hs1 hM hA)
  have h3 : eLpNorm (⇑v) 2 volume ≤ ((ENNReal.ofReal τ)⁻¹ * habX τ F (1 / 2) v) ^ (1 / 2 : ℝ) := by
    have h := eLpNorm_two_sq_le_habX hτ F v
    calc eLpNorm (⇑v) 2 volume = (eLpNorm (⇑v) 2 volume ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
      _ ≤ _ := ENNReal.rpow_le_rpow h (by norm_num)
  unfold tri
  refine h1.trans ?_
  gcongr

/-! ## `P_{≤N}` keeps real functions real -/

theorem bumpF_neg (η : R3) : HabermanDyadicSlob3D.bumpF (-η) = HabermanDyadicSlob3D.bumpF η := by
  simp only [HabermanDyadicSlob3D.bumpF, ContDiffBump.neg]

theorem conj_bumpF (η : R3) :
    conj (HabermanDyadicSlob3D.bumpF η) = HabermanDyadicSlob3D.bumpF η := by
  simp only [HabermanDyadicSlob3D.bumpF, Complex.conj_ofReal]

theorem conj_lpLow (N : ℝ) {A : R3 → ℂ} (hA : ∀ x, conj (A x) = A x) (x : R3) :
    conj (lpLow N A x) = lpLow N A x := by
  unfold lpLow
  rw [← fourierInv_conj]
  refine congrArg (fun G : R3 → ℂ => 𝓕⁻ G x) (funext fun ξ => ?_)
  have hF : conj (𝓕 A (-ξ)) = 𝓕 A ξ := by
    rw [← fourier_conj]; simp only [hA]
  simp only [map_mul, smul_neg, bumpF_neg, conj_bumpF, hF]

end MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
