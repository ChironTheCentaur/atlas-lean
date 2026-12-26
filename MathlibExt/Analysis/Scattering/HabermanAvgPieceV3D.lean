/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D
public import MathlibExt.Analysis.Scattering.HabermanAvgSlab3D
public import MathlibExt.Analysis.Scattering.HabermanLemma33Log3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieceHH3D

/-!
# Unbounded magnetic stability: piece `V` of Haberman's Lemma aq, averaged over rotations

Haberman, arXiv 1512.01580, Lemma aq, piece `V` (`magnetic-paper.tex` l.776-805), by the one-slab route
(ms4/PRICE_Q3_V.md REVISION 2, ms4/REVIEW_Q3_V.md): no Carleson–Sjölin.

Kill test (this part): the **rotation-averaged slab gain** `𝔼_U ‖P^{U e₁}_{≤ν} P_λ f‖₃ ≤ (C ν/λ)^{1/3} ‖f‖₃`,
from K0's truncation bound on `(O(3), ρ)` (`lintegral_rot_slab_le`).
-/

@[expose] public noncomputable section

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate

namespace MathlibExt.Analysis.Scattering.HabermanAvgPieceV3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### The slab multiplier of a frame, and its rotated family -/

/-- The direction `F.e1` as a point of the unit sphere. -/
def e1S (F : HabFrame) : Metric.sphere (0 : R3) 1 :=
  ⟨F.e1, by rw [mem_sphere_zero_iff_norm]; exact F.norm_e1⟩

/-- `U ↦ ψ(⟨U e₁, ξ⟩/ν) d(ξ/λ)`: the slab multiplier of the rotated frame. -/
def slabR (ν lam : ℝ) (F : HabFrame) (U : Rot) : R3 → ℂ := slabM ν lam (e1S (F.map (rotU U)))

theorem continuous_e1S_rot (F : HabFrame) :
    Continuous fun U : Rot => e1S (F.map (rotU U)) := by
  refine Continuous.subtype_mk ?_ _
  change Continuous fun U : Rot => (U : R3 →L[ℝ] R3) F.e1
  exact (continuous_subtype_val.clm_apply continuous_const)

theorem measurable_slabR (ν lam : ℝ) (F : HabFrame) :
    Measurable (Function.uncurry (slabR ν lam F)) := by
  have h : Measurable fun p : Rot × R3 => (e1S (F.map (rotU p.1)), p.2) :=
    ((continuous_e1S_rot F).measurable.comp measurable_fst).prodMk measurable_snd
  change Measurable ((Function.uncurry (slabM ν lam)) ∘
    fun p : Rot × R3 => (e1S (F.map (rotU p.1)), p.2))
  exact (measurable_slabM ν lam).comp h

theorem eLpNorm_three_eq {g : R3 → ℂ} (hg : AEStronglyMeasurable g volume) :
    eLpNorm g 3 volume = (∫⁻ x, ‖g x‖ₑ ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg]
  norm_num

/-- The rotation mean of `|m_U(ξ)|²` is the sphere mean: `≤ 96 ν/λ`. -/
theorem lintegral_slabR_sq_le {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (F : HabFrame)
    (ξ : R3) : ∫⁻ U, ‖slabR ν lam F U ξ‖ₑ ^ 2 ∂rotRho ≤ ENNReal.ofReal (96 * ν / lam) := by
  set G : R3 → ℝ≥0∞ := fun x =>
    ‖psi1 (ν⁻¹ * inner ℝ x ξ) * dBumpF (lam⁻¹ • ξ)‖ₑ ^ 2 with hG
  have hGm : Measurable G := by
    refine (Measurable.pow_const ?_ 2)
    refine Measurable.eNorm ?_
    exact ((contDiff_psi1.continuous.comp (continuous_const.mul
      (continuous_id.inner continuous_const))).mul continuous_const).measurable
  have e : ∀ U : Rot, ‖slabR ν lam F U ξ‖ₑ ^ 2 = G (rotU U F.e1) := fun U => rfl
  simp_rw [e]
  rw [lintegral_rot_apply' G hGm F.e1, F.norm_e1, sphAvg, sph_univ]
  have h1 : ∫⁻ ω, G ((1 : ℝ) • (ω : R3)) ∂sph = ∫⁻ ω, ‖slabM ν lam ω ξ‖ₑ ^ 2 ∂sph := by
    refine lintegral_congr fun ω => ?_
    simp only [G, one_smul, slabM]
  rw [h1]
  calc (ENNReal.ofReal (4 * Real.pi))⁻¹ * ∫⁻ ω, ‖slabM ν lam ω ξ‖ₑ ^ 2 ∂sph
      ≤ 1 * ENNReal.ofReal (96 * ν / lam) := by
        gcongr
        · rw [ENNReal.inv_le_one, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_gt_three])
        · exact lintegral_slabM_sq_le hν hlam ξ
    _ = _ := one_mul _

/-- The rotated slab family satisfies the K0 hypotheses on `(O(3), ρ)`. -/
theorem avgMult_slabR {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (F : HabFrame) :
    AvgMult rotRho (slabR ν lam F) (2 * lam) (96 * ν / lam) (kapB * annB + 1) where
  meas := measurable_slabR ν lam F
  bdd _ ξ := norm_slabM_le ν lam _ ξ
  supp _ ξ hξ := (avgMult_slabM hν hlam).supp _ ξ hξ
  sup _ f hf c hc x := (avgMult_slabM hν hlam).sup _ f hf c hc x
  slab ξ := lintegral_slabR_sq_le hν hlam F ξ

/-- `U ↦ ‖T_U f‖₃` is measurable. -/
theorem measurable_eLpNorm_slabR {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (F : HabFrame)
    {f : R3 → ℂ} (hf : Integrable f) :
    Measurable fun U : Rot => eLpNorm (avgOp (slabR ν lam F) U f) 3 volume := by
  have hF := ((avgMult_slabR hν hlam F).stronglyMeasurable_avgOp hf).measurable
  have h3 : Measurable fun U : Rot => ∫⁻ x, ‖avgOp (slabR ν lam F) U f x‖ₑ ^ (3 : ℝ) :=
    (hF.eNorm.pow_const _).lintegral_prod_right'
  have e : (fun U : Rot => eLpNorm (avgOp (slabR ν lam F) U f) 3 volume) = fun U =>
      (∫⁻ x, ‖avgOp (slabR ν lam F) U f x‖ₑ ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) := by
    funext U
    exact eLpNorm_three_eq (HabermanAvgInterp3D.continuous_fourierInv_of_integrable
      ((avgMult_slabR hν hlam F).integrable_mul U hf)).aestronglyMeasurable
  rw [e]
  exact h3.pow_const _

/-- **Kill test of `V`**: the rotation-averaged slab gain
`∫ ‖P^{U e₁}_{≤ν} P_λ f‖₃ dρ(U) ≤ (24 · 96 ν/λ · (‖κ‖₁‖𝓕⁻d‖₁ + 1))^{1/3} ‖f‖₃`. -/
theorem lintegral_rot_slab_le {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (F : HabFrame)
    {f : R3 → ℂ} (hfm : Measurable f) (hf : Integrable f) (hf2 : MemLp f 2) :
    ∫⁻ U, eLpNorm (avgOp (slabR ν lam F) U f) 3 volume ∂rotRho ≤
      (24 * ENNReal.ofReal (96 * ν / lam) * ENNReal.ofReal (kapB * annB + 1)) ^ (1 / (3 : ℝ)) *
        eLpNorm f 3 volume := by
  have hA := avgMult_slabR hν hlam F
  have hb : 0 < kapB * annB + 1 := by linarith [mul_nonneg kapB_nonneg annB_nonneg]
  have hK := hA.lintegral_avgOp_three_le hb hfm hf hf2
  have hF := (hA.stronglyMeasurable_avgOp hf).measurable
  set X : Rot → ℝ≥0∞ := fun U => eLpNorm (avgOp (slabR ν lam F) U f) 3 volume
  have hXm : Measurable X := measurable_eLpNorm_slabR hν hlam F hf
  -- `X U ^ 3 = ∫ ‖T_U f‖³`
  have hX3 : ∀ U, X U ^ (3 : ℝ) = ∫⁻ x, ‖avgOp (slabR ν lam F) U f x‖ₑ ^ (3 : ℝ) := by
    intro U
    simp only [X]
    rw [show avgOp (slabR ν lam F) U f = 𝓕⁻ fun ξ => slabR ν lam F U ξ * 𝓕 f ξ from rfl,
      eLpNorm_three_eq (HabermanAvgInterp3D.continuous_fourierInv_of_integrable
      (hA.integrable_mul U hf)).aestronglyMeasurable, ← ENNReal.rpow_mul]
    norm_num
  -- Tonelli
  have hT : ∫⁻ U, X U ^ (3 : ℝ) ∂rotRho =
      ∫⁻ p, ‖avgOp (slabR ν lam F) p.1 f p.2‖ₑ ^ (3 : ℝ) ∂(rotRho.prod volume) := by
    simp_rw [hX3]
    rw [lintegral_prod _ (hF.eNorm.pow_const _).aemeasurable]
  -- Hölder on the probability `ρ`
  have hH : ∫⁻ U, X U ∂rotRho ≤ (∫⁻ U, X U ^ (3 : ℝ) ∂rotRho) ^ (1 / (3 : ℝ)) := by
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq rotRho (p := 3) (q := 3 / 2)
      ⟨by norm_num, by norm_num, by norm_num⟩ hXm.aemeasurable aemeasurable_const (f := X)
      (g := fun _ => (1 : ℝ≥0∞))
    simp only [mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at this
    simpa using this
  have hf3 : ∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ) = eLpNorm f 3 volume ^ (3 : ℝ) := by
    rw [eLpNorm_three_eq hfm.aestronglyMeasurable, ← ENNReal.rpow_mul]
    norm_num
  calc ∫⁻ U, X U ∂rotRho ≤ (∫⁻ U, X U ^ (3 : ℝ) ∂rotRho) ^ (1 / (3 : ℝ)) := hH
    _ ≤ (24 * ENNReal.ofReal (96 * ν / lam) * ENNReal.ofReal (kapB * annB + 1) *
          eLpNorm f 3 volume ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) := by
        rw [hT, ← hf3]; gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
        norm_num

/-! ### The slab identity on the `q`-side

Against `w = vCut S v` (modulation `≤ m` on `S`) and an amplitude band `b_{(c₁,c₂]}`, the support shift cuts
the `q`-side to modulation `≤ m' = m + 4π max c₁ c₂`, where `|⟨e₁, 2πξ⟩| ≤ m'`. There the smooth slab
`ψ(⟨e₁, ξ⟩/ν)`, `ν = m'/(2π)`, equals `1`, so it can replace the sharp cut. -/

open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D
open MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D

theorem psi1_eq_one {y : ℝ} (h : |y| ≤ 1) : psi1 y = 1 := by
  have hy : y ∈ Metric.closedBall (0 : ℝ) bump1R.rIn := by
    change dist y 0 ≤ 1
    simpa [Real.dist_eq] using h
  rw [psi1, bump1R.one_of_mem_closedBall hy]
  simp

/-- The slab radius seen by an amplitude band `b_{(c₁,c₂]}` against modulation `≤ m`. -/
def nuS (m c1 c2 : ℝ) : ℝ := (m + 4 * Real.pi * max c1 c2) / (2 * Real.pi)

theorem nuS_pos {m c1 c2 : ℝ} (hm : 0 ≤ m) (h2 : 0 < c2) : 0 < nuS m c1 c2 := by
  unfold nuS
  have : 0 < max c1 c2 := lt_of_lt_of_le h2 (le_max_right _ _)
  positivity

/-- On the low-modulation set `{m(2πξ) ≤ m'}` the slab `ψ(⟨e₁,ξ⟩/ν)` is `1`. -/
theorem psi1_eq_one_of_mem_lowSet {τ m c1 c2 : ℝ} (hm : 0 ≤ m) (h2 : 0 < c2) (F : HabFrame)
    {ξ : R3} (hξ : ξ ∈ lowSet τ F (m + 4 * Real.pi * max c1 c2)) :
    psi1 ((nuS m c1 c2)⁻¹ * inner ℝ (e1S F : R3) ξ) = 1 := by
  refine psi1_eq_one ?_
  have hν := nuS_pos (c1 := c1) hm h2
  have h1 : |inner ℝ F.e1 (freq ξ)| ≤ m + 4 * Real.pi * max c1 c2 :=
    (le_max_left _ _).trans hξ
  rw [freq, inner_smul_right, abs_mul, abs_of_pos Real.two_pi_pos] at h1
  change |(nuS m c1 c2)⁻¹ * inner ℝ F.e1 ξ| ≤ 1
  rw [abs_mul, abs_of_pos (inv_pos.2 hν), inv_mul_le_iff₀ hν, mul_one, nuS,
    le_div_iff₀ Real.two_pi_pos]
  linarith

/-- **Slab identity** (one band, one shell): if the `q`-side is `𝓕⁻ G` with `G = d(ξ/λ) 𝓕 f`, then
`tri (𝓕⁻ G) b_{(c₁,c₂]} w = tri (P^{e₁}_{≤ν} P_λ f) b_{(c₁,c₂]} w`, `ν = nuS m c₁ c₂`. -/
theorem tri_slab_eq {τ : ℝ} {F : HabFrame} {G b f : R3 → ℂ} (hG : Integrable G)
    (hb : Integrable b) (hf : Integrable f) {c1 c2 lam : ℝ} (h1 : 0 < c1) (h2 : 0 < c2)
    (hlam : 0 < lam) (hGf : ∀ ξ, G ξ = dBumpF (lam⁻¹ • ξ) * 𝓕 f ξ) {S : Set R3}
    (hS : MeasurableSet S) {m : ℝ} (hm : 0 ≤ m) (hSm : ∀ ζ ∈ S, habMod τ F (freq ζ) ≤ m)
    (v : 𝓢(R3, ℂ)) :
    tri (𝓕⁻ G) (bBand c1 c2 b) (vCut S v) =
      tri (avgOp (slabM (nuS m c1 c2) lam) (e1S F) f) (bBand c1 c2 b) (vCut S v) := by
  have hν := nuS_pos (c1 := c1) hm h2
  set G' : R3 → ℂ := fun ξ => slabM (nuS m c1 c2) lam (e1S F) ξ * 𝓕 f ξ
  have hG' : Integrable G' := (avgMult_slabM hν hlam).integrable_mul (e1S F) hf
  rw [tri_bBand_vCut_shift hG hb h1 h2 hS hSm v, show avgOp (slabM (nuS m c1 c2) lam) (e1S F) f =
    𝓕⁻ G' from rfl, tri_bBand_vCut_shift hG' hb h1 h2 hS hSm v]
  have e : (lowSet τ F (m + 4 * Real.pi * max c1 c2)).indicator G =
      (lowSet τ F (m + 4 * Real.pi * max c1 c2)).indicator G' := by
    funext ξ
    by_cases hξ : ξ ∈ lowSet τ F (m + 4 * Real.pi * max c1 c2)
    · rw [indicator_of_mem hξ, indicator_of_mem hξ, hGf ξ]
      simp only [G', slabM, psi1_eq_one_of_mem_lowSet hm h2 F hξ, one_mul]
    · rw [indicator_of_notMem hξ, indicator_of_notMem hξ]
  rw [e]


/-! ### The fattened `λ`-pieces carrying the `q`-side

For `k ≥ 1` the ladder piece is `d(ξ/λ) 𝓕 g`, `λ = 2^k`. The band `b(ξ/2λ) - b(4ξ/λ)` is `1` on the support of
`d(ξ/λ)`, so `qG0 k g0 = d(ξ/λ) 𝓕 (fq0 λ g0)` and `qGi k g i = d(ξ/λ) 𝓕 (fqi λ g i)`. -/

open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieceI3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieceHH3D (fourier_sub_of_integrable)

/-- The fattened piece `g_{(λ/4, 2λ]}`. -/
def fq0 (lam : ℝ) (g0 : R3 → ℂ) : R3 → ℂ := lpLow (2 * lam) g0 - lpLow (lam / 4) g0

/-- The fattened derivative piece `∂ᵢ g_{(λ/4, 2λ]}`. -/
def fqi (lam : ℝ) (g : Fin 3 → R3 → ℂ) (i : Fin 3) : R3 → ℂ :=
  mcutD lpBump (2 * lam) (g i) i - mcutD lpBump (lam / 4) (g i) i

theorem dBumpF_mul_band (y : R3) :
    dBumpF y * (bumpF ((1 / 2 : ℝ) • y) - bumpF ((4 : ℝ) • y)) = dBumpF y := by
  by_cases h0 : dBumpF y = 0
  · rw [h0, zero_mul]
  have hlo : 1 / 2 < ‖y‖ := by
    by_contra h; exact h0 (dBumpF_eq_zero_of_le (not_lt.1 h))
  have hhi : ‖y‖ < 2 := by
    by_contra h
    apply h0
    have h2 : 2 ≤ ‖(2 : ℝ) • y‖ := by rw [norm_smul, Real.norm_two]; linarith [not_lt.1 h]
    rw [dBumpF, bumpF_eq_zero (not_lt.1 h), bumpF_eq_zero h2, sub_self]
  have e1 : bumpF ((1 / 2 : ℝ) • y) = 1 := bumpF_eq_one (by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)
  have e2 : bumpF ((4 : ℝ) • y) = 0 := bumpF_eq_zero (by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)
  rw [e1, e2, sub_zero, mul_one]

theorem band_smul_eq {lam : ℝ} (hlam : 0 < lam) (ξ : R3) :
    bumpF ((2 * lam)⁻¹ • ξ) - bumpF ((lam / 4)⁻¹ • ξ) =
      bumpF ((1 / 2 : ℝ) • (lam⁻¹ • ξ)) - bumpF ((4 : ℝ) • (lam⁻¹ • ξ)) := by
  rw [smul_smul, smul_smul]
  congr 3 <;> field_simp

theorem fourier_const_mul' (c : ℂ) (h : R3 → ℂ) (ξ : R3) :
    𝓕 (fun x => c * h x) ξ = c * 𝓕 h ξ := by
  simp only [Real.fourier_eq]
  rw [← integral_const_mul]
  congr 1; funext v
  rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]; ring

theorem fourier_fq0 {lam : ℝ} (hlam : 0 < lam) {g0 : R3 → ℂ} (hg0 : Integrable g0) (ξ : R3) :
    𝓕 (fq0 lam g0) ξ = (bumpF ((2 * lam)⁻¹ • ξ) - bumpF ((lam / 4)⁻¹ • ξ)) * 𝓕 g0 ξ := by
  rw [fq0, fourier_sub_of_integrable (integrable_lpLow (by positivity) hg0)
    (integrable_lpLow (by positivity) hg0), Pi.sub_apply, fourier_lpLow (by positivity) hg0,
    fourier_lpLow (by positivity) hg0, sub_mul]

theorem fourier_mcutD {c : ℝ} (hc : 0 < c) (m : 𝓢(R3, ℂ)) {g : R3 → ℂ} (hg : Integrable g)
    (i : Fin 3) (ξ : R3) :
    𝓕 (mcutD m c g i) ξ = dMul (habE i) (fun ξ => m (c⁻¹ • ξ) * 𝓕 g ξ) ξ := by
  rw [mcutD_eq hc, show ((c : ℂ) • mcut (mDer (habE i) m) c g) =
    fun x => (c : ℂ) * mcut (mDer (habE i) m) c g x from rfl, fourier_const_mul',
    fourier_mcut hc _ hg, dMul_piece _ hc]

theorem fourier_fqi {lam : ℝ} (hlam : 0 < lam) {g : Fin 3 → R3 → ℂ} (hg : ∀ i, Integrable (g i))
    (i : Fin 3) (ξ : R3) :
    𝓕 (fqi lam g i) ξ = (2 * Real.pi * Complex.I) * (inner ℝ ξ (habE i) : ℝ) *
      ((bumpF ((2 * lam)⁻¹ • ξ) - bumpF ((lam / 4)⁻¹ • ξ)) * 𝓕 (g i) ξ) := by
  have h1 : Integrable (mcutD lpBump (2 * lam) (g i) i) :=
    integrable_fourierInv_dMul_piece _ (by positivity) lpBump (hg i)
  have h2 : Integrable (mcutD lpBump (lam / 4) (g i) i) :=
    integrable_fourierInv_dMul_piece _ (by positivity) lpBump (hg i)
  rw [fqi, fourier_sub_of_integrable h1 h2, Pi.sub_apply, fourier_mcutD (by positivity) _ (hg i),
    fourier_mcutD (by positivity) _ (hg i)]
  simp only [dMul, lpBump_apply]
  ring

theorem qG0_eq_slab {k : ℕ} (hk : 1 ≤ k) {g0 : R3 → ℂ} (hg0 : Integrable g0) (ξ : R3) :
    qG0 k g0 ξ = dBumpF (((2 : ℝ) ^ k)⁻¹ • ξ) * 𝓕 (fq0 ((2 : ℝ) ^ k) g0) ξ := by
  have hl : (0 : ℝ) < 2 ^ k := by positivity
  rw [fourier_fq0 hl hg0, band_smul_eq hl, ← mul_assoc, dBumpF_mul_band, qG0, qm_eq]
  simp only [show k ≠ 0 by omega, ↓reduceIte]

theorem qGi_eq_slab {k : ℕ} (hk : 1 ≤ k) {g : Fin 3 → R3 → ℂ} (hg : ∀ i, Integrable (g i))
    (i : Fin 3) (ξ : R3) :
    qGi k g i ξ = dBumpF (((2 : ℝ) ^ k)⁻¹ • ξ) * 𝓕 (fqi ((2 : ℝ) ^ k) g i) ξ := by
  have hl : (0 : ℝ) < 2 ^ k := by positivity
  rw [fourier_fqi hl hg, band_smul_eq hl]
  have e := dBumpF_mul_band (((2 : ℝ) ^ k)⁻¹ • ξ)
  simp only [qGi, dMul, qm_eq, show k ≠ 0 by omega, ↓reduceIte]
  linear_combination (2 * Real.pi * Complex.I) * (inner ℝ ξ (habE i) : ℝ) * 𝓕 (g i) ξ * e.symm


/-! ### Dyadic split of the amplitude band `b_{[B, λ)}` -/

theorem exists_band {B : ℝ} (hB : 0 < B) (lam : ℝ) : ∃ M : ℕ, lam ≤ B * 2 ^ M := by
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (lam / B) (by norm_num : (1 : ℝ) < 2)
  refine ⟨M, ?_⟩
  rw [div_lt_iff₀ hB] at hM
  linarith [mul_comm B ((2 : ℝ) ^ M)]

open Classical in
/-- The number of dyadic bands `[B 2^m, B 2^{m+1})` needed to reach `λ`. -/
def nBand (B lam : ℝ) : ℕ := if h : ∃ M : ℕ, lam ≤ B * 2 ^ M then Nat.find h else 0

theorem le_nBand {B : ℝ} (hB : 0 < B) (lam : ℝ) : lam ≤ B * 2 ^ nBand B lam := by
  classical
  have h := exists_band hB lam
  simp only [nBand, h, ↓reduceDIte]
  exact Nat.find_spec h

theorem lt_of_lt_nBand {B lam : ℝ} (hB : 0 < B) {m : ℕ} (hm : m < nBand B lam) :
    B * 2 ^ m < lam := by
  classical
  have h := exists_band hB lam
  simp only [nBand, h, ↓reduceDIte] at hm
  exact not_le.1 (Nat.find_min h hm)

/-- The band edges `c₁ = B 2^m`, `c₂ = min (B 2^{m+1}) λ`. -/
def bandHi (B lam : ℝ) (m : ℕ) : ℝ := min (B * 2 ^ (m + 1)) lam

theorem bBand_eq_sum {B lam : ℝ} (hB : 0 < B) (hBl : B ≤ lam) (b : R3 → ℂ) :
    bBand B lam b = ∑ m ∈ Finset.range (nBand B lam), bBand (B * 2 ^ m) (bandHi B lam m) b := by
  set f : ℕ → R3 → ℂ := fun m => lpLow (min (B * 2 ^ m) lam) b
  have hs := Finset.sum_range_sub f (nBand B lam)
  have hM : f (nBand B lam) = lpLow lam b := by
    simp only [f, min_eq_right (le_nBand hB lam)]
  have h0 : f 0 = lpLow B b := by simp only [f, pow_zero, mul_one, min_eq_left hBl]
  rw [hM, h0] at hs
  rw [bBand, ← hs]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hlt := lt_of_lt_nBand hB (Finset.mem_range.1 hm)
  simp only [f, bBand, bandHi, min_eq_left hlt.le]

theorem tri_sum_mid {f w : R3 → ℂ} {ι : Type*} (s : Finset ι) {β : ι → R3 → ℂ}
    (hf : Integrable f) (hβ : ∀ m, MemLp (β m) ⊤ volume) (hw : MemLp w ⊤ volume) :
    tri f (∑ m ∈ s, β m) w = ∑ m ∈ s, tri f (β m) w := by
  unfold tri
  rw [← integral_finsetSum s fun m _ => integrable_tri hf (hβ m) hw]
  congr 1; funext x
  rw [Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]

/-! ### One `(k, j)` term of `V` -/

open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieceIII3D

/-- The `m`-th dyadic band term of `V`, with the derivative moved onto `q`. -/
def termV (τ : ℝ) (F : HabFrame) (J : ℕ) (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) (b : R3 → ℂ)
    (v : 𝓢(R3, ℂ)) (k j : ℕ) (c1 c2 : ℝ) : ℂ :=
  tri (qLad k g0) (bBand c1 c2 b) (vCut (modSet τ F J j) v) + ∑ i,
    tri (mcutD (qm k) ((2 : ℝ) ^ k) (g i) i) (bBand c1 c2 b) (vCut (modSet τ F J j) v)

theorem aqKJ_V_eq {τ B : ℝ} (hB : 0 < B) {k : ℕ} (hBl : B ≤ (2 : ℝ) ^ k) (F : HabFrame) (J : ℕ)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i))
    {b : R3 → ℂ} (hb : Integrable b) (hbd : Differentiable ℝ b) (hb' : Integrable (fderiv ℝ b))
    {db : Fin 3 → R3 → ℂ} (hdb : ∀ i, db i = fun x => fderiv ℝ b x (habE i)) (v : 𝓢(R3, ℂ))
    (j : ℕ) :
    aqKJ τ F J g0 g (bBand B ((2 : ℝ) ^ k) b) (fun i => bBand B ((2 : ℝ) ^ k) (db i)) v k j =
      ∑ m ∈ Finset.range (nBand B ((2 : ℝ) ^ k)),
        termV τ F J g0 g b v k j (B * 2 ^ m) (bandHi B ((2 : ℝ) ^ k) m) := by
  have hl : (0 : ℝ) < 2 ^ k := by positivity
  have hw := memLp_top_vCut (measurableSet_modSet τ F J j) v
  have hβ : ∀ m, MemLp (bBand (B * 2 ^ m) (bandHi B ((2 : ℝ) ^ k) m) b) ⊤ volume := fun m =>
    memLp_top_bBand (by positivity) (lt_min (by positivity) hl) hb
  rw [aqKJ_band_eq hB hl F J hg hb hbd hb' hdb v k j, bBand_eq_sum hB hBl b,
    tri_sum_mid _ (integrable_qLad k hg0) hβ hw]
  have hsi : ∀ i, tri (mcutD (qm k) ((2 : ℝ) ^ k) (g i) i)
      (∑ m ∈ Finset.range (nBand B ((2 : ℝ) ^ k)), bBand (B * 2 ^ m) (bandHi B ((2 : ℝ) ^ k) m) b)
        (vCut (modSet τ F J j) v) = ∑ m ∈ Finset.range (nBand B ((2 : ℝ) ^ k)),
          tri (mcutD (qm k) ((2 : ℝ) ^ k) (g i) i) (bBand (B * 2 ^ m) (bandHi B ((2 : ℝ) ^ k) m) b)
            (vCut (modSet τ F J j) v) := fun i =>
    tri_sum_mid _ (integrable_fourierInv_dMul_piece _ hl (qm k) (hg i)) hβ hw
  simp_rw [hsi]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  rfl

/-- The `q`-side factor of one band on the frame `F`: `‖P^{e₁}_{≤ν} P_λ f‖₃` summed over the four `q`-parts. -/
def slabQ (F : HabFrame) (ν lam : ℝ) (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) : ℝ≥0∞ :=
  eLpNorm (avgOp (slabM ν lam) (e1S F) (fq0 lam g0)) 3 volume +
    ∑ i, eLpNorm (avgOp (slabM ν lam) (e1S F) (fqi lam g i)) 3 volume

theorem integrable_fq0 {lam : ℝ} (hlam : 0 < lam) {g0 : R3 → ℂ} (hg0 : Integrable g0) :
    Integrable (fq0 lam g0) :=
  (integrable_lpLow (by positivity) hg0).sub (integrable_lpLow (by positivity) hg0)

theorem integrable_fqi {lam : ℝ} (hlam : 0 < lam) {g : Fin 3 → R3 → ℂ}
    (hg : ∀ i, Integrable (g i)) (i : Fin 3) : Integrable (fqi lam g i) :=
  (integrable_fourierInv_dMul_piece _ (by positivity) lpBump (hg i)).sub
    (integrable_fourierInv_dMul_piece _ (by positivity) lpBump (hg i))

/-- **One band term for `k ≥ 1`**: `‖termV‖ ≤ slabQ · ‖b_{[c₁,c₂)}‖₂ ‖w‖₆` with the slab radius
`ν = nuS μ_j c₁ c₂`. -/
theorem termV_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {J j : ℕ} (hjJ : j ≤ J) {k : ℕ} (hk : 1 ≤ k)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i))
    {b : R3 → ℂ} (hb : Integrable b) {c1 c2 : ℝ} (h1 : 0 < c1) (h2 : 0 < c2) (v : 𝓢(R3, ℂ)) :
    ‖termV τ F J g0 g b v k j c1 c2‖ₑ ≤
      slabQ F (nuS (habLev τ j) c1 c2) ((2 : ℝ) ^ k) g0 g *
        (eLpNorm (bBand c1 c2 b) 2 volume * eLpNorm (vCut (modSet τ F J j) v) 6 volume) := by
  unfold termV
  have hl : (0 : ℝ) < 2 ^ k := by positivity
  have hS := measurableSet_modSet τ F J j
  have hSm := fun ζ (hζ : ζ ∈ modSet τ F J j) => habMod_le_of_mem_modSet hjJ hζ
  have hm0 : 0 ≤ habLev τ j := (habLev_pos hτ j).le
  set ν := nuS (habLev τ j) c1 c2
  have hν : 0 < ν := nuS_pos hm0 h2
  set w := vCut (modSet τ F J j) v
  set β := bBand c1 c2 b
  have hβm : AEStronglyMeasurable β volume := (memLp_top_bBand h1 h2 hb).aestronglyMeasurable
  have hwm : AEStronglyMeasurable w volume := (memLp_top_vCut hS v).aestronglyMeasurable
  have e0 : qLad k g0 = 𝓕⁻ (qG0 k g0) := by rw [qLad_eq_mcut]; rfl
  have ei : ∀ i, mcutD (qm k) ((2 : ℝ) ^ k) (g i) i = 𝓕⁻ (qGi k g i) := fun i => rfl
  have h0 : tri (qLad k g0) β w = tri (avgOp (slabM ν ((2 : ℝ) ^ k)) (e1S F)
      (fq0 ((2 : ℝ) ^ k) g0)) β w := by
    rw [e0]
    exact tri_slab_eq (integrable_qG0 k hg0) hb (integrable_fq0 hl hg0) h1 h2 hl
      (qG0_eq_slab hk hg0) hS hm0 hSm v
  have hi : ∀ i, tri (mcutD (qm k) ((2 : ℝ) ^ k) (g i) i) β w =
      tri (avgOp (slabM ν ((2 : ℝ) ^ k)) (e1S F) (fqi ((2 : ℝ) ^ k) g i)) β w := fun i => by
    rw [ei]
    exact tri_slab_eq (integrable_qGi k hg i) hb (integrable_fqi hl hg i) h1 h2 hl
      (qGi_eq_slab hk hg i) hS hm0 hSm v
  have hA := avgMult_slabM hν hl
  have hT : ∀ f : R3 → ℂ, Integrable f →
      ‖tri (avgOp (slabM ν ((2 : ℝ) ^ k)) (e1S F) f) β w‖ₑ ≤
        eLpNorm (avgOp (slabM ν ((2 : ℝ) ^ k)) (e1S F) f) 3 volume *
          (eLpNorm β 2 volume * eLpNorm w 6 volume) := fun f hf =>
    tri_le' (HabermanAvgInterp3D.continuous_fourierInv_of_integrable
      (hA.integrable_mul (e1S F) hf)).aestronglyMeasurable hβm hwm
  rw [h0]
  simp_rw [hi]
  calc ‖tri (avgOp (slabM ν ((2 : ℝ) ^ k)) (e1S F) (fq0 ((2 : ℝ) ^ k) g0)) β w +
        ∑ i, tri (avgOp (slabM ν ((2 : ℝ) ^ k)) (e1S F) (fqi ((2 : ℝ) ^ k) g i)) β w‖ₑ
      ≤ ‖tri (avgOp (slabM ν ((2 : ℝ) ^ k)) (e1S F) (fq0 ((2 : ℝ) ^ k) g0)) β w‖ₑ +
        ∑ i, ‖tri (avgOp (slabM ν ((2 : ℝ) ^ k)) (e1S F) (fqi ((2 : ℝ) ^ k) g i)) β w‖ₑ :=
        (eNorm_add_le _ _).trans (add_le_add le_rfl (eNorm_sum_le _ _))
    _ ≤ _ := by
        unfold slabQ
        rw [add_mul, Finset.sum_mul]
        exact add_le_add (hT _ (integrable_fq0 hl hg0))
          (Finset.sum_le_sum fun i _ => hT _ (integrable_fqi hl hg i))

/-- The `q`-side factor at `k = 0` (no annulus, no slab). -/
def q0V (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) : ℝ≥0∞ :=
  eLpNorm (qLad 0 g0) 3 volume + ∑ i, eLpNorm (mcutD (qm 0) ((2 : ℝ) ^ 0) (g i) i) 3 volume

theorem termV_zero_le {τ : ℝ} (F : HabFrame) (J j : ℕ) {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ}
    (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) {b : R3 → ℂ} (hb : Integrable b)
    {c1 c2 : ℝ} (h1 : 0 < c1) (h2 : 0 < c2) (v : 𝓢(R3, ℂ)) :
    ‖termV τ F J g0 g b v 0 j c1 c2‖ₑ ≤
      q0V g0 g * (eLpNorm (bBand c1 c2 b) 2 volume * eLpNorm (vCut (modSet τ F J j) v) 6 volume) := by
  have hS := measurableSet_modSet τ F J j
  set w := vCut (modSet τ F J j) v
  set β := bBand c1 c2 b
  have hβm : AEStronglyMeasurable β volume := (memLp_top_bBand h1 h2 hb).aestronglyMeasurable
  have hwm : AEStronglyMeasurable w volume := (memLp_top_vCut hS v).aestronglyMeasurable
  unfold termV q0V
  rw [add_mul, Finset.sum_mul]
  refine (eNorm_add_le _ _).trans (add_le_add ?_ ((eNorm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)))
  · exact tri_le' (integrable_qLad 0 hg0).aestronglyMeasurable hβm hwm
  · exact tri_le' (integrable_fourierInv_dMul_piece _ (by positivity) (qm 0) (hg i)).aestronglyMeasurable
      hβm hwm


end MathlibExt.Analysis.Scattering.HabermanAvgPieceV3D
