/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLemmaH1Frame3D
public import MathlibExt.Analysis.Scattering.HabermanLemmaH1Cap3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D

/-!
# Haberman's Lemma h1: the frame average of the cut-off Cauchy symbol

With `κ̂ = 𝓕 kapC` and Haberman's frame `ζ₀ = U(e₁ + i e₂)` (`rotFrameZ U`):

* `lintegral_rot_symbol_le`: `∫_{O(3)} |ξ|² |κ̂(projC ζ₀ ξ)|² dρ(U) ≤ h1Bound ‖ξ‖`, where
  `h1Bound r = (6/π) K₁² (1 + log (1 + r² K₀² / K₁²))`.

On a single frame the left side is unbounded in `ξ` (it is `≈ |ξ|²` when `ξ` is normal to the plane
of `ζ₀`); averaged over frames it grows only like `log |ξ|`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real Complex FourierTransform
open scoped ENNReal

namespace MathlibExt.Analysis.Scattering.HabermanLemmaH1

open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem continuous_fourier_kapC : Continuous (𝓕 kapC) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ integrable_kapC

theorem kapK1_pos : 0 < kapK1 := by
  have h : 0 ≤ ∫ w, ‖w⁻¹ * dChi w‖ := integral_nonneg fun _ => norm_nonneg _
  unfold kapK1; positivity

theorem kapK0_nonneg : 0 ≤ kapK0 := integral_nonneg fun _ => norm_nonneg _

/-- The first two coordinates of `y` as a complex number. -/
def toC (y : R3) : ℂ := ⟨y 0, y 1⟩

theorem norm_toC_sq (y : R3) : ‖toC y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [toC, sq]

theorem norm_sq_eq (y : R3) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_three]; simp [sq_abs]

theorem inner_bv_right (y : R3) (j : Fin 3) : inner ℝ y (bv j) = y j := by
  simp [bv, EuclideanSpace.inner_single_right]

theorem reVec_rotFrameZ (U : Rot) : reVec (rotFrameZ U) = rotU U (bv 0) := by
  ext j; simp [reVec, rotFrameZ]

theorem imVec_rotFrameZ (U : Rot) : imVec (rotFrameZ U) = rotU U (bv 1) := by
  ext j; simp [imVec, rotFrameZ]

theorem inner_rotU_right (U : Rot) (ξ : R3) (j : Fin 3) :
    inner ℝ ξ (rotU U (bv j)) = ((rotU U).symm ξ) j := by
  conv_lhs => rw [← (rotU U).apply_symm_apply ξ]
  rw [(rotU U).inner_map_map, inner_bv_right]

theorem projC_rotFrameZ (U : Rot) (ξ : R3) :
    projC (rotFrameZ U) ξ = toC ((rotU U).symm ξ) := by
  simp only [projC, toC, reVec_rotFrameZ, imVec_rotFrameZ, inner_rotU_right]

/-- The sphere-side integrand `|y|² |κ̂(y₀ + i y₁)|²`. -/
def hSym (y : R3) : ℝ := ‖y‖ ^ 2 * ‖𝓕 kapC (toC y)‖ ^ 2

theorem continuous_toC : Continuous toC := by
  have h : toC = fun y : R3 => Complex.equivRealProdCLM.symm (y 0, y 1) := by
    funext y; apply Complex.ext <;> simp [toC]
  rw [h]
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1))

theorem continuous_hSym : Continuous hSym := by
  unfold hSym
  exact (continuous_norm.pow 2).mul ((continuous_fourier_kapC.comp continuous_toC).norm.pow 2)

/-- `h1Bound r = 24 K₁² (1 + log (1 + r² K₀² / K₁²)) / (4π)`. -/
def h1Bound (r : ℝ) : ℝ :=
  24 * kapK1 ^ 2 * (1 + Real.log (1 + r ^ 2 * kapK0 ^ 2 / kapK1 ^ 2)) / (4 * π)

/-- The sphere integral of `hSym (r ω)`. -/
theorem lintegral_sph_hSym_le {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ ω, ENNReal.ofReal (hSym (r • (ω : R3))) ∂sph ≤
      ENNReal.ofReal (24 * kapK1 ^ 2 * (1 + Real.log (1 + r ^ 2 * kapK0 ^ 2 / kapK1 ^ 2))) := by
  have hK1 := kapK1_pos
  have hm : Measurable fun ω : Metric.sphere (0 : R3) 1 => hSym (r • (ω : R3)) :=
    (continuous_hSym.comp (continuous_subtype_val.const_smul r)).measurable
  have hB : 0 < kapK1 ^ 2 := by positivity
  refine lintegral_sph_log_le (u := bv 2) (A := r ^ 2 * kapK0 ^ 2) (B := kapK1 ^ 2) (norm_bv 2) hm
    (fun ω => by unfold hSym; positivity) hB (fun ω => ?_) (fun ω => ?_)
  · have hn : ‖r • (ω : R3)‖ = r := by simp [norm_smul, abs_of_nonneg hr]
    simp only [hSym, hn]
    have := norm_fourier_kapC_le (toC (r • (ω : R3)))
    have h0 := norm_nonneg (𝓕 kapC (toC (r • (ω : R3))))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 this 2) (by positivity)
  · have hω : ‖(ω : R3)‖ = 1 := by simp
    have hs := norm_sq_eq (ω : R3)
    rw [hω] at hs
    have hn : ‖r • (ω : R3)‖ ^ 2 = r ^ 2 := by simp [norm_smul, abs_of_nonneg hr]
    have hc : ‖toC (r • (ω : R3))‖ ^ 2 = r ^ 2 * (1 - inner ℝ (ω : R3) (bv 2) ^ 2) := by
      rw [norm_toC_sq, inner_bv_right]; simp only [PiLp.smul_apply, smul_eq_mul]; nlinarith
    simp only [hSym, hn]
    have hK := norm_mul_fourier_kapC_le (toC (r • (ω : R3)))
    have h0 := mul_nonneg (norm_nonneg (toC (r • (ω : R3)))) (norm_nonneg (𝓕 kapC (toC (r • (ω : R3)))))
    calc r ^ 2 * ‖𝓕 kapC (toC (r • (ω : R3)))‖ ^ 2 * (1 - inner ℝ (ω : R3) (bv 2) ^ 2)
        = (‖toC (r • (ω : R3))‖ * ‖𝓕 kapC (toC (r • (ω : R3)))‖) ^ 2 := by rw [mul_pow, hc]; ring
      _ ≤ kapK1 ^ 2 := pow_le_pow_left₀ h0 hK 2

/-- **Haberman's Lemma h1, symbol form**: the Haar average over frames of
`|ξ|² |κ̂(projC (U(e₁ + i e₂)) ξ)|²` is at most `h1Bound ‖ξ‖`. -/
theorem lintegral_rot_symbol_le (ξ : R3) :
    ∫⁻ U, ENNReal.ofReal (‖ξ‖ ^ 2 * ‖𝓕 kapC (projC (rotFrameZ U) ξ)‖ ^ 2) ∂rotRho ≤
      ENNReal.ofReal (h1Bound ‖ξ‖) := by
  have hG : Measurable fun y : R3 => ENNReal.ofReal (hSym y) :=
    continuous_hSym.measurable.ennreal_ofReal
  have heq : ∀ U : Rot, ENNReal.ofReal (‖ξ‖ ^ 2 * ‖𝓕 kapC (projC (rotFrameZ U) ξ)‖ ^ 2) =
      ENNReal.ofReal (hSym ((rotU U).symm ξ)) := fun U => by
    rw [hSym, LinearIsometryEquiv.norm_map, projC_rotFrameZ]
  simp_rw [heq]
  rw [lintegral_rot_apply _ hG ξ, sphAvg, sph_univ]
  have hpi : 0 < 4 * π := by positivity
  calc (ENNReal.ofReal (4 * π))⁻¹ * ∫⁻ ω, ENNReal.ofReal (hSym (‖ξ‖ • (ω : R3))) ∂sph
      ≤ (ENNReal.ofReal (4 * π))⁻¹ *
          ENNReal.ofReal (24 * kapK1 ^ 2 * (1 + Real.log (1 + ‖ξ‖ ^ 2 * kapK0 ^ 2 / kapK1 ^ 2))) :=
        by gcongr; exact lintegral_sph_hSym_le (norm_nonneg ξ)
    _ = ENNReal.ofReal (h1Bound ‖ξ‖) := by
        rw [h1Bound, ENNReal.ofReal_div_of_pos hpi, ENNReal.div_eq_inv_mul]

end MathlibExt.Analysis.Scattering.HabermanLemmaH1
