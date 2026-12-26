/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D

/-!
# The `A·∇` piece of the source as Lemma aq data plus a Hölder term (assembly rung A2-2)

Rung A2-2 of `haberman-mag-stab-3d/a2/HANDOFF_A2.md`. Wording: Theorem A is **possibly new**;
this file treats one term of the source, it does not prove the theorem.

The `A·∇` integrand `Σⱼ iAⱼ (w ∂ⱼv − ∂ⱼw v)` (`v = conj a`) is, pointwise (`srcAgradI_eq`),
the `q`-integrand `srcQI` of the datum `gradDatum P = (g₀ = 0, gⱼ = −iAⱼ)` plus
`2i Σⱼ Aⱼ (∂ⱼv) w`. So (`integral_srcAgradI_eq`) its integral is a Lemma aq pairing with data
`(0, −iA)` (`magIntCoeff_gradDatum`) plus a term bounded by Hölder (`norm_integral_gradRest_le`):
`≤ 2 Σⱼ ‖Aⱼ‖₄ ‖∂ⱼv‖₄ (τ⁻¹ ‖w‖²_{X^{1/2}})^{1/2}`. `∂ⱼv ∈ L⁴` is the amplitude's job (A2-3).
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D

open MeasureTheory Metric Filter LineDeriv
open scoped SchwartzMap ENNReal NNReal ComplexConjugate InnerProductSpace
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrc3D

/-- The `q`-type datum carried by the `A·∇` term: `g₀ = 0`, `gⱼ = −i Aⱼ`. -/
def gradDatum (P : MagPot) : MagPot := ⟨P.A, 0, fun j x => -(Complex.I * (P.A j x : ℂ))⟩

/-- `A·∇` = (`q`-integrand of `(0, −iA)`) `+ 2i Σⱼ Aⱼ (∂ⱼv) u`. -/
theorem srcAgradI_eq (P : MagPot) (u v : 𝓢(R3, ℂ)) (x : R3) :
    srcAgradI P u v x = srcQI (gradDatum P) u v x +
      ∑ j, 2 * Complex.I * (P.A j x : ℂ) * sGrad v j x * u x := by
  simp only [srcAgradI, srcQI, gradDatum, Fin.sum_univ_three, map_neg, map_mul,
    Complex.conj_I, Complex.conj_ofReal, Pi.zero_apply, map_zero]
  ring

/-- The Hölder term: `|∫ 2i Σⱼ Aⱼ (∂ⱼv) w| ≤ 2 Σⱼ ‖Aⱼ‖₄ ‖∂ⱼv‖₄ (τ⁻¹ X^{1/2}(w))^{1/2}`. -/
theorem norm_integral_gradRest_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {P : MagPot}
    (hP : MagIntCoeff P) (v w : 𝓢(R3, ℂ)) :
    ‖∫ x, ∑ j, 2 * Complex.I * (P.A j x : ℂ) * sGrad v j x * w x‖ₑ ≤
      2 * (∑ j, eLpNorm (fun x => (P.A j x : ℂ)) 4 volume * eLpNorm (sGrad v j) 4 volume) *
        ((ENNReal.ofReal τ)⁻¹ * habX τ F (1 / 2) w) ^ (1 / 2 : ℝ) := by
  have hw : AEStronglyMeasurable (⇑w) volume := w.continuous.aestronglyMeasurable
  have hw2 : eLpNorm (⇑w) 2 volume ≤ ((ENNReal.ofReal τ)⁻¹ * habX τ F (1 / 2) w) ^ (1 / 2 : ℝ) := by
    have h := le_mul_rpow_half_of_sq_le (x := eLpNorm (⇑w) 2 volume) (c := 1)
      (y := (ENNReal.ofReal τ)⁻¹ * habX τ F (1 / 2) w)
      (by rw [one_pow, one_mul]; exact eLpNorm_two_sq_le_habX hτ F w)
    rwa [one_mul] at h
  have hj : ∀ j, ‖∫ x, 2 * Complex.I * (P.A j x : ℂ) * sGrad v j x * w x‖ₑ ≤
      2 * (eLpNorm (fun x => (P.A j x : ℂ)) 4 volume * eLpNorm (sGrad v j) 4 volume) *
        ((ENNReal.ofReal τ)⁻¹ * habX τ F (1 / 2) w) ^ (1 / 2 : ℝ) := fun j => by
    have hA := (hP.A j).aestronglyMeasurable
    have hD : AEStronglyMeasurable (sGrad v j) volume :=
      (∂_{unitE j} v : 𝓢(R3, ℂ)).continuous.aestronglyMeasurable
    have e : ∫ x, 2 * Complex.I * (P.A j x : ℂ) * sGrad v j x * w x =
        2 * Complex.I * ∫ x, ((P.A j x : ℂ) * sGrad v j x) * w x := by
      rw [← integral_const_mul]; congr 1; funext x; ring
    rw [e, eNorm_mul]
    have h2I : ‖2 * Complex.I‖ₑ = 2 := by
      rw [← ofReal_norm, norm_mul, Complex.norm_I, mul_one]; simp
    rw [h2I, mul_assoc]
    gcongr
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_eNorm]
    · refine (eLpNorm_mul_le_c (p := 2) (q := 2) (r := 1) (hA.mul hD) hw).trans ?_
      gcongr
      exact eLpNorm_mul_le_c (p := 4) (q := 4) (r := 2) hA hD
    · exact (hA.mul hD).mul hw
  have hint : ∀ j, Integrable fun x => 2 * Complex.I * (P.A j x : ℂ) * sGrad v j x * w x :=
    fun j => (integrable_coeff_mul₂ ((hP.A j).const_mul (2 * Complex.I)) (∂_{unitE j} v) w).congr
      (Eventually.of_forall fun x => by simp only [sGrad]; ring)
  rw [integral_finsetSum _ fun j _ => hint j, Finset.mul_sum, Finset.sum_mul]
  exact (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hj j)

theorem magIntCoeff_gradDatum {P : MagPot} (hP : MagIntCoeff P) : MagIntCoeff (gradDatum P) :=
  ⟨hP.A, hP.A2, integrable_zero _ _ _, fun j => ((hP.A j).const_mul Complex.I).neg⟩

/-- **The `A·∇` piece, integrated**: Lemma aq's pairing with data `(0, −iA)` plus the Hölder
term. -/
theorem integral_srcAgradI_eq {P : MagPot} (hP : MagIntCoeff P) (v w : 𝓢(R3, ℂ)) :
    ∫ x, srcAgradI P w v x = (∫ x, srcQI (gradDatum P) w v x) +
      ∫ x, ∑ j, 2 * Complex.I * (P.A j x : ℂ) * sGrad v j x * w x := by
  have hint : ∀ j, Integrable fun x => 2 * Complex.I * (P.A j x : ℂ) * sGrad v j x * w x :=
    fun j => (integrable_coeff_mul₂ ((hP.A j).const_mul (2 * Complex.I)) (∂_{unitE j} v) w).congr
      (Eventually.of_forall fun x => by simp only [sGrad]; ring)
  simp_rw [srcAgradI_eq]
  exact integral_add (integrable_srcQI (magIntCoeff_gradDatum hP) w v)
    (integrable_finsetSum _ fun j _ => hint j)

end MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
