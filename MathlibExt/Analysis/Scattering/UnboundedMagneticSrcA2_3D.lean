/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
public import MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
public import MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D

/-!
# The `A²` term of the CGO source, bounded directly (assembly rung A2-0)

Rung A2-0 of `haberman-mag-stab-3d/a2/HANDOFF_A2.md`. Wording: Theorem A is **possibly new**; this
file is one term of the source bound `HabMagSrcSmall`, it does not prove the theorem.

The source functional of MS5c contains `∫ A_j² w a`. Haberman feeds `A²` to the `q`-lemma as
`W^{-1+2s,3}` data; here it is bounded directly, since `‖w‖²_{L²} ≤ τ⁻¹ ‖w‖²_{X^{1/2}_ζ}`
(`eLpNorm_two_sq_le_habX`) and `A ∈ L⁴` (MS4 Q1, `eLpNorm_four_le`, every `s > 1/3`):
* `habA2_src_le`: `|∫ A B a w|² ≤ (‖A‖₄ ‖B‖₄ ‖a‖_∞)² τ⁻¹ ‖w‖²_{X^{1/2}_ζ}`.
So the `A²` part of the source size is `O(τ⁻¹)`.
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2 (eLpNorm_two_fourier)
open MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D (eLpNorm_two_sq_eq)

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- Hölder for a product of two complex functions. -/
theorem eLpNorm_mul_le_c {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r] {f g : R3 → ℂ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    eLpNorm (fun x => f x * g x) r volume ≤ eLpNorm f p volume * eLpNorm g q volume := by
  have := eLpNorm_le_eLpNorm_mul_eLpNorm (p := p) (q := q) (r := r) (μ := volume)
    (fun a b : ℂ => a * b) 1 continuous_mul hf hg (Filter.Eventually.of_forall fun x => by
      simp)
  simpa using this

/-- `4⁻¹ + 4⁻¹ = 2⁻¹`. -/
instance habHolderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 := ⟨by
  rw [show (4 : ENNReal) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← two_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩

/-- `‖w‖²_{L²} ≤ τ⁻¹ ‖w‖²_{X^{1/2}_ζ}`. -/
theorem eLpNorm_two_sq_le_habX {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (w : 𝓢(R3, ℂ)) :
    eLpNorm (⇑w) 2 volume ^ 2 ≤ (ENNReal.ofReal τ)⁻¹ * habX τ F (1 / 2) w := by
  have h1 := eLpNorm_two_fourier w.integrable (w.memLp 2)
  have e : ⇑(𝓕 w : 𝓢(R3, ℂ)) = 𝓕 (⇑w) := by ext; simp [SchwartzMap.fourier_coe]
  have h2 := eLpNorm_two_sq_eq
    (𝓕 w : 𝓢(R3, ℂ)).continuous.aestronglyMeasurable (ν := volume)
  have h3 := L2_le_habXHat_half τ F ⇑(𝓕 w : 𝓢(R3, ℂ))
  rw [e] at h2 h3
  have h0 : ENNReal.ofReal τ ≠ 0 := by simpa using hτ
  rw [← h1, h2]
  calc ∫⁻ x, ‖𝓕 (⇑w) x‖ₑ ^ 2
      = (ENNReal.ofReal τ)⁻¹ * (ENNReal.ofReal τ * ∫⁻ x, ‖𝓕 (⇑w) x‖ₑ ^ 2) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal τ)⁻¹ * habX τ F (1 / 2) w := by
        gcongr
        simpa [habX, e] using h3

/-- **The `A²` term of the source.** `|∫ AB a w|² ≤ (‖A‖₄‖B‖₄‖a‖∞)² τ⁻¹ ‖w‖²_{X^{1/2}}`:
no `q`-type representation of `A²` is needed, only `A ∈ L⁴`. -/
theorem habA2_src_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {A B a : R3 → ℂ}
    (hA : AEStronglyMeasurable A volume) (hB : AEStronglyMeasurable B volume)
    (ha : AEStronglyMeasurable a volume) (w : 𝓢(R3, ℂ)) :
    ‖∫ x, A x * B x * a x * w x‖ₑ ^ 2 ≤
      (eLpNorm A 4 volume * eLpNorm B 4 volume * eLpNorm a ⊤ volume) ^ 2 *
        ((ENNReal.ofReal τ)⁻¹ * habX τ F (1 / 2) w) := by
  have hw := (w.continuous.aestronglyMeasurable : AEStronglyMeasurable (⇑w) volume)
  have hAB : eLpNorm (fun x => A x * B x) 2 volume ≤ eLpNorm A 4 volume * eLpNorm B 4 volume :=
    eLpNorm_mul_le_c (p := 4) (q := 4) (r := 2) hA hB
  have hABa : eLpNorm (fun x => A x * B x * a x) 2 volume ≤
      eLpNorm A 4 volume * eLpNorm B 4 volume * eLpNorm a ⊤ volume :=
    (eLpNorm_mul_le_c (p := 2) (q := ⊤) (r := 2) (hA.mul hB) ha).trans (mul_le_mul_left hAB _)
  have h1 : ‖∫ x, A x * B x * a x * w x‖ₑ ≤
      eLpNorm (fun x => A x * B x * a x) 2 volume * eLpNorm (⇑w) 2 volume := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_eNorm]
    · exact eLpNorm_mul_le_c (p := 2) (q := 2) (r := 1) ((hA.mul hB).mul ha) hw
    · exact ((hA.mul hB).mul ha).mul hw
  calc ‖∫ x, A x * B x * a x * w x‖ₑ ^ 2
      ≤ (eLpNorm (fun x => A x * B x * a x) 2 volume * eLpNorm (⇑w) 2 volume) ^ 2 := by gcongr
    _ = eLpNorm (fun x => A x * B x * a x) 2 volume ^ 2 * eLpNorm (⇑w) 2 volume ^ 2 := mul_pow ..
    _ ≤ _ := by gcongr; exact eLpNorm_two_sq_le_habX hτ F w

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
