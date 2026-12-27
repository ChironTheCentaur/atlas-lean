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
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D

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


/-! ### `L⁶` bounds of the modulation cuts from a shell gain `HabShellGain a C`

Shells by the gain; the bottom `Q_{≤ habLev τ J}` (`habLev τ J ≤ 1`) by MS2's `eLpNorm_habTail_six_le`,
which sums the shells below `1` (Haberman's `Q₁`). With `C = 10⁵/(2 - 6a)` the gain holds for every
`a ∈ (1/6, 1/3)` (`habShellGain_body_of_lt_third`). -/

/-- The `L⁶` factor of `vCut (modSet τ F J j) v`: `(C (μ_j/τ)^{6a})^{1/6}` on a shell, `lowConst · τ^{-a}`
at the bottom. -/
def Wv (a C τ : ℝ) (J j : ℕ) : ℝ :=
  if j < J then (C * (habLev τ j / τ) ^ (6 * a)) ^ (1 / 6 : ℝ) else lowConst a C * τ ^ (-a)

theorem eLpNorm_vCut_modSet_six_le {a C τ : ℝ} (hg : HabShellGain a C) (ha0 : 0 < a)
    (ha : a ≤ 1 / 2) (hC : 0 ≤ C) (hτ : 0 < τ) (F : HabFrame) {J : ℕ} (hJ : habLev τ J ≤ 1)
    (j : ℕ) (v : 𝓢(R3, ℂ)) :
    eLpNorm (vCut (modSet τ F J j) v) 6 volume ≤
      ENNReal.ofReal (Wv a C τ J j) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ) := by
  unfold Wv
  split_ifs with hj
  · have e : vCut (modSet τ F J j) v = habQ τ F (habLev τ j) v := by
      simp only [modSet, hj, ↓reduceIte]; rfl
    rw [e]
    refine (eLpNorm_habQ_six_le_of_gain hg hτ (habLev_pos hτ j) (eight_habLev_le hτ j) F v).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by have := habLev_pos hτ j; positivity) (by norm_num)]
    gcongr
    exact (le_tsum _ j).trans (tsum_habQX_le hτ F v)
  · have e : vCut (modSet τ F J j) v =
        𝓕⁻ ((habTail τ F J).indicator ⇑(𝓕 v : 𝓢(R3, ℂ))) := by
      simp only [modSet, hj, ↓reduceIte]; rfl
    rw [e]
    refine (eLpNorm_habTail_six_le hg ha0 ha hC hτ F v hJ).trans ?_
    gcongr
    refine habXHat_mono F fun ξ => ?_
    by_cases h : ξ ∈ habTail τ F J
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, norm_zero]; exact norm_nonneg _

/-! ### `V` on any frame -/

/-- The `(k, j)` factor of `V` (all its dyadic bands), without the amplitude and `v`. -/
def vKJ (τ : ℝ) (F : HabFrame) (J : ℕ) (ε a C : ℝ) (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ)
    (k j : ℕ) : ℝ≥0∞ :=
  if k = 0 then
    q0V g0 g * ENNReal.ofReal ((cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ)⁻¹ * Wv a C τ J j)
  else ∑ m ∈ Finset.range (nBand (cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ) ((2 : ℝ) ^ k)),
    slabQ F (nuS (habLev τ j) (cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ * 2 ^ m)
        (bandHi (cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ) ((2 : ℝ) ^ k) m)) ((2 : ℝ) ^ k) g0 g *
      ENNReal.ofReal ((cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ * 2 ^ m)⁻¹ * Wv a C τ J j)

/-- **The frame factor of `V`**: `‖aqV‖ ≤ YV · ‖∇b‖₂ · ‖v‖_{X^{1/2}}`; `YV` does not depend on `b` or `v`. -/
def YV (τ : ℝ) (F : HabFrame) (K J : ℕ) (ε a C : ℝ) (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (J + 1),
    if isI ε τ k j then 0 else vKJ τ F J ε a C g0 g k j

theorem cutB_pos {ε mu lam τ : ℝ} (hmu : 0 < mu) (hlam : 0 < lam) (hτ : 0 < τ) :
    0 < cutB ε mu lam τ := by
  unfold cutB; exact lt_min hlam (by positivity)

theorem aqKJ_V_le {a C τ ε : ℝ} (hg : HabShellGain a C) (ha0 : 0 < a) (ha : a ≤ 1 / 2)
    (hC : 0 ≤ C) (hτ : 0 < τ) (F : HabFrame) {J : ℕ} (hJ : habLev τ J ≤ 1) {j : ℕ} (hjJ : j ≤ J)
    (k : ℕ) {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg' : ∀ i, Integrable (g i))
    {b : R3 → ℂ} (hb : Integrable b) (hbd : Differentiable ℝ b) (hb' : Integrable (fderiv ℝ b))
    (hb2 : MemLp (fderiv ℝ b) 2 volume) {db : Fin 3 → R3 → ℂ}
    (hdb : ∀ i, db i = fun x => fderiv ℝ b x (habE i)) (v : 𝓢(R3, ℂ)) :
    ‖aqKJ τ F J g0 g (bBand (cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ) ((2 : ℝ) ^ k) b)
        (fun i => bBand (cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ) ((2 : ℝ) ^ k) (db i)) v k j‖ₑ ≤
      vKJ τ F J ε a C g0 g k j * eLpNorm (fderiv ℝ b) 2 volume *
        habX τ F (1 / 2) v ^ (1 / 2 : ℝ) := by
  have hl : (0 : ℝ) < 2 ^ k := by positivity
  set B := cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ
  have hB : 0 < B := cutB_pos (habLev_pos hτ j) hl hτ
  have hBl : B ≤ (2 : ℝ) ^ k := min_le_left _ _
  set D := eLpNorm (fderiv ℝ b) 2 volume
  set Xh := habX τ F (1 / 2) v ^ (1 / 2 : ℝ)
  have hW := eLpNorm_vCut_modSet_six_le hg ha0 ha hC hτ F hJ j v
  have hWv : 0 ≤ Wv a C τ J j := by
    unfold Wv lowConst; split_ifs
    · exact Real.rpow_nonneg (by have := habLev_pos hτ j; positivity) _
    · have : 0 ≤ 1 - (1 / 2 : ℝ) ^ a := by
        rw [sub_nonneg]; exact Real.rpow_le_one (by norm_num) (by norm_num) ha0.le
      have := Real.rpow_nonneg hC (1 / 6 : ℝ)
      positivity
  rw [aqKJ_V_eq hB hBl F J hg0 hg' hb hbd hb' hdb v j]
  have hband : ∀ m, m < nBand B ((2 : ℝ) ^ k) →
      eLpNorm (bBand (B * 2 ^ m) (bandHi B ((2 : ℝ) ^ k) m) b) 2 volume *
      eLpNorm (vCut (modSet τ F J j) v) 6 volume ≤
        ENNReal.ofReal ((B * 2 ^ m)⁻¹ * Wv a C τ J j) * D * Xh := fun m hm => by
    have hc : B * 2 ^ m ≤ bandHi B ((2 : ℝ) ^ k) m :=
      le_min (by gcongr; norm_num; omega) (lt_of_lt_nBand hB hm).le
    calc _ ≤ ENNReal.ofReal (B * 2 ^ m)⁻¹ * D * (ENNReal.ofReal (Wv a C τ J j) * Xh) :=
          mul_le_mul' (eLpNorm_bBand_two_le (by positivity) hc hb hbd hb' hb2 hdb) hW
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; ring
  unfold vKJ
  split_ifs with hk
  · subst hk
    -- `nBand B 1 ≤ 1` bands, each bounded crudely; here we use the full band `[B, 1)`
    rw [← aqKJ_V_eq hB hBl F J hg0 hg' hb hbd hb' hdb v j,
      aqKJ_band_eq hB hl F J hg' hb hbd hb' hdb v 0 j]
    have h1 := termV_zero_le (τ := τ) F J j hg0 hg' hb hB hl v
    unfold termV at h1
    refine h1.trans ?_
    have hc := eLpNorm_bBand_two_le hB hBl hb hbd hb' hb2 hdb
    calc q0V g0 g * (eLpNorm (bBand B ((2 : ℝ) ^ 0) b) 2 volume *
          eLpNorm (vCut (modSet τ F J j) v) 6 volume)
        ≤ q0V g0 g * (ENNReal.ofReal B⁻¹ * D * (ENNReal.ofReal (Wv a C τ J j) * Xh)) := by
          gcongr
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; ring
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
    rw [Finset.sum_mul, Finset.sum_mul]
    refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    have hc2 : 0 < bandHi B ((2 : ℝ) ^ k) m := lt_min (by positivity) hl
    refine (termV_le hτ F hjJ hk1 hg0 hg' hb (by positivity) hc2 v).trans ?_
    calc _ ≤ slabQ F (nuS (habLev τ j) (B * 2 ^ m) (bandHi B ((2 : ℝ) ^ k) m)) ((2 : ℝ) ^ k) g0 g *
          (ENNReal.ofReal ((B * 2 ^ m)⁻¹ * Wv a C τ J j) * D * Xh) :=
          mul_le_mul' le_rfl (hband m (Finset.mem_range.1 hm))
      _ = _ := by ring

/-- **Piece `V` on any frame** (H:l.776-805): `‖aqV‖ ≤ YV · ampNorm τ b · ‖v‖_{X^{1/2}}`. -/
theorem aqV_le_frame {a C τ : ℝ} (hg : HabShellGain a C) (ha0 : 0 < a) (ha : a ≤ 1 / 2)
    (hC : 0 ≤ C) (hτ : 0 < τ) (F : HabFrame) (K J : ℕ) (hJ : habLev τ J ≤ 1) (ε : ℝ)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg' : ∀ i, Integrable (g i))
    {b : R3 → ℂ} (hb : Integrable b) (hbd : Differentiable ℝ b) (hb' : Integrable (fderiv ℝ b))
    (hb2 : MemLp (fderiv ℝ b) 2 volume) {db : Fin 3 → R3 → ℂ}
    (hdb : ∀ i, db i = fun x => fderiv ℝ b x (habE i)) (v : 𝓢(R3, ℂ)) :
    ‖aqV τ F K J ε g0 g b db v‖ₑ ≤
      YV τ F K J ε a C g0 g * ampNorm τ b * habX τ F (1 / 2) v ^ (1 / 2 : ℝ) := by
  unfold aqV YV
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hjJ : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  split_ifs with h
  · simp
  · refine (aqKJ_V_le hg ha0 ha hC hτ F hJ hjJ k hg0 hg' hb hbd hb' hb2 hdb v).trans ?_
    gcongr
    exact UnboundedMagneticAqPieceHH3D.ampNorm_ge_two τ b


/-! ### Measurability in the rotation, and the rotation average of the `q`-side -/

theorem memLp_two_fourierInv {G : R3 → ℂ} (_hG : Integrable G) (hGi : Integrable (𝓕⁻ G)) :
    MemLp (𝓕⁻ G) 2 volume := by
  refine UnboundedMagneticAqPieceHH3D.memLp_two_of_bdd hGi (M := ENNReal.ofReal (∫ ξ, ‖G ξ‖))
    (fun x => ?_) ENNReal.ofReal_ne_top
  rw [← ofReal_norm, Real.fourierInv_eq_fourier_neg]
  exact ENNReal.ofReal_le_ofReal (Real.norm_fourier_le_integral_norm G (-x))

theorem memLp_two_mcut {c : ℝ} (hc : 0 < c) (m : 𝓢(R3, ℂ)) {A : R3 → ℂ} (hA : Integrable A) :
    MemLp (mcut m c A) 2 volume :=
  memLp_two_fourierInv (integrable_piece hc m hA) (integrable_mcut hc m hA)

theorem memLp_two_fq0 {lam : ℝ} (hlam : 0 < lam) {g0 : R3 → ℂ} (hg0 : Integrable g0) :
    MemLp (fq0 lam g0) 2 volume :=
  (memLp_two_fourierInv (integrable_piece (by positivity) lpBump hg0)
    (integrable_lpLow (by positivity) hg0)).sub
    (memLp_two_fourierInv (integrable_piece (by positivity) lpBump hg0)
      (integrable_lpLow (by positivity) hg0))

theorem memLp_two_mcutD {c : ℝ} (hc : 0 < c) (m : 𝓢(R3, ℂ)) {A : R3 → ℂ} (hA : Integrable A)
    (i : Fin 3) : MemLp (mcutD m c A i) 2 volume := by
  rw [mcutD_eq hc]
  exact (memLp_two_mcut hc _ hA).const_smul _

theorem memLp_two_fqi {lam : ℝ} (hlam : 0 < lam) {g : Fin 3 → R3 → ℂ}
    (hg : ∀ i, Integrable (g i)) (i : Fin 3) : MemLp (fqi lam g i) 2 volume :=
  (memLp_two_mcutD (by positivity) lpBump (hg i) i).sub
    (memLp_two_mcutD (by positivity) lpBump (hg i) i)

theorem measurable_fq0 {lam : ℝ} (hlam : 0 < lam) {g0 : R3 → ℂ} (hg0 : Integrable g0) :
    Measurable (fq0 lam g0) :=
  ((HabermanAvgInterp3D.continuous_fourierInv_of_integrable
    (integrable_piece (by positivity) lpBump hg0)).measurable).sub
    ((HabermanAvgInterp3D.continuous_fourierInv_of_integrable
      (integrable_piece (by positivity) lpBump hg0)).measurable)

theorem measurable_mcutD {c : ℝ} (hc : 0 < c) (m : 𝓢(R3, ℂ)) {A : R3 → ℂ} (hA : Integrable A)
    (i : Fin 3) : Measurable (mcutD m c A i) := by
  rw [mcutD_eq hc]
  exact ((HabermanAvgInterp3D.continuous_fourierInv_of_integrable
    (integrable_piece hc (mDer (habE i) m) hA)).measurable).const_smul _

theorem measurable_fqi {lam : ℝ} (hlam : 0 < lam) {g : Fin 3 → R3 → ℂ}
    (hg : ∀ i, Integrable (g i)) (i : Fin 3) : Measurable (fqi lam g i) :=
  (measurable_mcutD (by positivity) lpBump (hg i) i).sub
    (measurable_mcutD (by positivity) lpBump (hg i) i)

theorem slabQ_map_eq (F : HabFrame) (ν lam : ℝ) (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) (U : Rot) :
    slabQ (F.map (rotU U)) ν lam g0 g = eLpNorm (avgOp (slabR ν lam F) U (fq0 lam g0)) 3 volume +
      ∑ i, eLpNorm (avgOp (slabR ν lam F) U (fqi lam g i)) 3 volume := rfl

theorem measurable_slabQ_rot {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (F : HabFrame)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) :
    Measurable fun U : Rot => slabQ (F.map (rotU U)) ν lam g0 g := by
  simp_rw [slabQ_map_eq]
  exact (measurable_eLpNorm_slabR hν hlam F (integrable_fq0 hlam hg0)).add
    (Finset.measurable_sum _ fun i _ =>
      measurable_eLpNorm_slabR hν hlam F (integrable_fqi hlam hg i))

/-- The `L³` size of the fattened `q`-pieces at `λ`. -/
def qPieceV (lam : ℝ) (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) : ℝ≥0∞ :=
  eLpNorm (fq0 lam g0) 3 volume + ∑ i, eLpNorm (fqi lam g i) 3 volume

/-- The constant of the averaged slab gain, `(24 · 96 · (‖κ‖₁‖𝓕⁻d‖₁ + 1))`. -/
def cAv : ℝ := 24 * 96 * (kapB * annB + 1)

theorem cAv_nonneg : 0 ≤ cAv := by
  unfold cAv; have := mul_nonneg kapB_nonneg annB_nonneg; positivity

theorem lintegral_slabQ_rot_le {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (F : HabFrame)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) :
    ∫⁻ U, slabQ (F.map (rotU U)) ν lam g0 g ∂rotRho ≤
      ENNReal.ofReal ((cAv * (ν / lam)) ^ (1 / (3 : ℝ))) * qPieceV lam g0 g := by
  have hK : (24 * ENNReal.ofReal (96 * ν / lam) * ENNReal.ofReal (kapB * annB + 1)) ^
      (1 / (3 : ℝ)) = ENNReal.ofReal ((cAv * (ν / lam)) ^ (1 / (3 : ℝ))) := by
    have hb : 0 ≤ kapB * annB + 1 := by linarith [mul_nonneg kapB_nonneg annB_nonneg]
    rw [← ENNReal.ofReal_rpow_of_nonneg (by have := cAv_nonneg; positivity) (by norm_num)]
    congr 1
    rw [show (24 : ℝ≥0∞) = ENNReal.ofReal 24 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), cAv]
    congr 1; ring
  simp_rw [slabQ_map_eq]
  rw [lintegral_add_left (measurable_eLpNorm_slabR hν hlam F (integrable_fq0 hlam hg0)),
    lintegral_finsetSum _ fun i _ =>
      measurable_eLpNorm_slabR hν hlam F (integrable_fqi hlam hg i)]
  unfold qPieceV
  rw [mul_add, Finset.mul_sum, ← hK]
  refine add_le_add (lintegral_rot_slab_le hν hlam F (measurable_fq0 hlam hg0)
    (integrable_fq0 hlam hg0) (memLp_two_fq0 hlam hg0)) (Finset.sum_le_sum fun i _ => ?_)
  exact lintegral_rot_slab_le hν hlam F (measurable_fqi hlam hg i) (integrable_fqi hlam hg i)
    (memLp_two_fqi hlam hg i)


/-! ### The real sums of `V` -/

section RealSums

open Real

theorem two_rpow_neg_two_thirds_le : (2 : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 2 / 3 := by
  have h0 : (0 : ℝ) ≤ 2 ^ (-(2 / 3 : ℝ)) := by positivity
  have h3 : ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ (3 : ℕ) = 1 / 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have : ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ (3 : ℕ) ≤ (2 / 3) ^ (3 : ℕ) := by rw [h3]; norm_num
  exact (pow_le_pow_iff_left₀ h0 (by norm_num) (by norm_num)).1 this

theorem geom_two_thirds (M : ℕ) : ∑ m ∈ Finset.range M, ((2 : ℝ) ^ m) ^ (-(2 / 3 : ℝ)) ≤ 3 := by
  simp_rw [HabermanAvgPieceII3D.pow_rpow_swap (by norm_num : (0 : ℝ) ≤ 2)]
  refine (HabermanAvgPieceII3D.geom_range_le (by positivity)
    (by linarith [two_rpow_neg_two_thirds_le]) M).trans ?_
  rw [div_le_iff₀ (by linarith [two_rpow_neg_two_thirds_le])]
  linarith [two_rpow_neg_two_thirds_le]

theorem nuS_band_le {B lam μ : ℝ} (hB : 0 < B) (_hμ0 : 0 ≤ μ) (hμ : μ ≤ 2 * B) (m : ℕ) :
    nuS μ (B * 2 ^ m) (bandHi B lam m) ≤ 5 * (B * 2 ^ m) := by
  have hx : 0 < B * 2 ^ m := by positivity
  have h1 : 1 ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hmax : max (B * 2 ^ m) (bandHi B lam m) ≤ 2 * (B * 2 ^ m) := by
    refine max_le (by linarith) ((min_le_left _ _).trans (le_of_eq ?_))
    rw [pow_succ]; ring
  have hπ : 3 < π := Real.pi_gt_three
  unfold nuS
  rw [div_le_iff₀ (by positivity)]
  have hμx : μ ≤ 2 * (B * 2 ^ m) := hμ.trans (by nlinarith)
  nlinarith [mul_le_mul_of_nonneg_left hmax (by positivity : (0 : ℝ) ≤ 4 * π)]

/-- **The band sum of one `(k, j)`**: `Σ_m (c ν_m/λ)^{1/3} (B 2^m)⁻¹ ≤ 3 (5c)^{1/3} λ^{-1/3} B^{-2/3}`. -/
theorem msum_le {B lam μ : ℝ} (hB : 0 < B) (hlam : 0 < lam) (hμ0 : 0 ≤ μ) (hμ : μ ≤ 2 * B)
    (M : ℕ) :
    ∑ m ∈ Finset.range M, (cAv * (nuS μ (B * 2 ^ m) (bandHi B lam m) / lam)) ^ (1 / (3 : ℝ)) *
        (B * 2 ^ m)⁻¹ ≤
      3 * (5 * cAv) ^ (1 / (3 : ℝ)) * lam ^ (-(1 / 3 : ℝ)) * B ^ (-(2 / 3 : ℝ)) := by
  have hc := cAv_nonneg
  have hterm : ∀ m, (cAv * (nuS μ (B * 2 ^ m) (bandHi B lam m) / lam)) ^ (1 / (3 : ℝ)) *
      (B * 2 ^ m)⁻¹ ≤ (5 * cAv) ^ (1 / (3 : ℝ)) * lam ^ (-(1 / 3 : ℝ)) * B ^ (-(2 / 3 : ℝ)) *
        ((2 : ℝ) ^ m) ^ (-(2 / 3 : ℝ)) := by
    intro m
    have hx : 0 < B * 2 ^ m := by positivity
    have hn0 : 0 ≤ nuS μ (B * 2 ^ m) (bandHi B lam m) := by
      unfold nuS; have : 0 < max (B * 2 ^ m) (bandHi B lam m) := lt_max_of_lt_left hx
      positivity
    calc (cAv * (nuS μ (B * 2 ^ m) (bandHi B lam m) / lam)) ^ (1 / (3 : ℝ)) * (B * 2 ^ m)⁻¹
        ≤ (5 * cAv * (B * 2 ^ m) * lam⁻¹) ^ (1 / (3 : ℝ)) * (B * 2 ^ m)⁻¹ := by
          have hle : cAv * (nuS μ (B * 2 ^ m) (bandHi B lam m) / lam) ≤
              5 * cAv * (B * 2 ^ m) * lam⁻¹ := by
            rw [div_eq_mul_inv]
            have h1 := mul_le_mul_of_nonneg_left (nuS_band_le (lam := lam) hB hμ0 hμ m) hc
            have hi : 0 ≤ lam⁻¹ := by positivity
            nlinarith
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hle (by norm_num))
            (by positivity)
      _ = (5 * cAv) ^ (1 / (3 : ℝ)) * lam ^ (-(1 / 3 : ℝ)) *
            ((B * 2 ^ m) ^ (1 / (3 : ℝ)) * (B * 2 ^ m) ^ (-1 : ℝ)) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) hx.le, Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le,
            Real.rpow_neg_one]
          ring
      _ = _ := by
          rw [← Real.rpow_add hx, Real.mul_rpow hB.le (by positivity)]
          norm_num
          ring
  calc _ ≤ ∑ m ∈ Finset.range M, (5 * cAv) ^ (1 / (3 : ℝ)) * lam ^ (-(1 / 3 : ℝ)) *
        B ^ (-(2 / 3 : ℝ)) * ((2 : ℝ) ^ m) ^ (-(2 / 3 : ℝ)) := Finset.sum_le_sum fun m _ => hterm m
    _ = (5 * cAv) ^ (1 / (3 : ℝ)) * lam ^ (-(1 / 3 : ℝ)) * B ^ (-(2 / 3 : ℝ)) *
        ∑ m ∈ Finset.range M, ((2 : ℝ) ^ m) ^ (-(2 / 3 : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ (5 * cAv) ^ (1 / (3 : ℝ)) * lam ^ (-(1 / 3 : ℝ)) * B ^ (-(2 / 3 : ℝ)) * 3 := by
        gcongr; exact geom_two_thirds M
    _ = _ := by ring

/-- **`B` on `V`**: if `μ < A(λ,τ)`, `λ ≤ 2τ` and `B < λ`, then `μ ≤ 2B` and
`B^{-2/3} = μ^{-1/3} τ^{-(1-4ε)/3} λ^{-4ε/3}`. -/
theorem cutB_facts {ε μ lam τ : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (hlτ : lam ≤ 2 * τ)
    (hμ : 0 < μ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 6) (hA : μ < cutA ε lam τ)
    (hB : cutB ε μ lam τ < lam) :
    μ ≤ 2 * cutB ε μ lam τ ∧ cutB ε μ lam τ ^ (-(2 / 3 : ℝ)) =
      μ ^ (-(1 / 3 : ℝ)) * τ ^ (-((1 - 4 * ε) / 3)) * lam ^ (-(4 * ε / 3)) := by
  have eB : cutB ε μ lam τ = μ ^ (1 / 2 : ℝ) * τ ^ (1 / 2 - 2 * ε) * lam ^ (2 * ε) := by
    unfold cutB at hB ⊢
    exact min_eq_right (le_of_not_ge fun h => by rw [min_eq_left h] at hB; exact lt_irrefl _ hB)
  rw [eB]
  unfold cutA at hA
  simp only [Real.rpow_def_of_pos hμ, Real.rpow_def_of_pos hτ, Real.rpow_def_of_pos hlam] at hA ⊢
  set x := Real.log μ
  set y := Real.log τ
  set z := Real.log lam
  have hμe : μ = Real.exp x := (Real.exp_log hμ).symm
  rw [hμe] at hA ⊢
  rw [← Real.exp_add] at hA
  constructor
  · rw [← Real.exp_add, ← Real.exp_add]
    have hA' := Real.exp_lt_exp.1 hA
    have hzy : z - y ≤ Real.log 2 := by
      have := Real.log_le_log hlam hlτ
      rw [Real.log_mul (by norm_num) hτ.ne'] at this
      linarith
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have key : x ≤ Real.log 2 + (x * (1 / 2) + y * (1 / 2 - 2 * ε) + z * (2 * ε)) := by
      rcases le_total 0 (z - y) with h | h
      · nlinarith [mul_le_mul_of_nonneg_left hzy (by linarith : (0 : ℝ) ≤ 1 - 3 * ε)]
      · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 3 * ε) (neg_nonneg.2 h)]
    have := Real.exp_le_exp.2 key
    rwa [Real.exp_add, Real.exp_log (x := 2) (by norm_num)] at this
  · rw [← Real.exp_add, ← Real.exp_add, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring

/-- The real factor of the averaged `(k, j)` term of `V` (without the data norm). -/
def rV (a C t ε τ : ℝ) (J k j : ℕ) : ℝ :=
  if k = 0 then (cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ)⁻¹ * Wv a C τ J j
  else ∑ m ∈ Finset.range (nBand (cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ) ((2 : ℝ) ^ k)),
    (cAv * (nuS (habLev τ j) (cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ * 2 ^ m)
      (bandHi (cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ) ((2 : ℝ) ^ k) m) / (2 : ℝ) ^ k)) ^ (1 / (3 : ℝ)) *
      ((2 : ℝ) ^ k) ^ (1 - t) *
      ((cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ * 2 ^ m)⁻¹ * Wv a C τ J j)

theorem Wv_nonneg {a C τ : ℝ} (ha0 : 0 < a) (hC : 0 ≤ C) (hτ : 0 < τ) (J j : ℕ) :
    0 ≤ Wv a C τ J j := by
  unfold Wv lowConst; split_ifs
  · exact Real.rpow_nonneg (by have := habLev_pos hτ j; positivity) _
  · have : 0 ≤ 1 - (1 / 2 : ℝ) ^ a := by
      rw [sub_nonneg]; exact Real.rpow_le_one (by norm_num) (by norm_num) ha0.le
    have := Real.rpow_nonneg hC (1 / 6 : ℝ)
    positivity

theorem nBand_eq_zero {B lam : ℝ} (hB : 0 < B) (h : lam ≤ B) : nBand B lam = 0 := by
  by_contra h0
  have := lt_of_lt_nBand hB (Nat.pos_of_ne_zero h0)
  simp at this; linarith

/-- **One `(k, j)` with `k ≥ 1`, `μ_j < A`**:
`rV ≤ 3 (5c)^{1/3} λ^{2/3 - t - 4ε/3} τ^{-(1-4ε)/3} μ_j^{-1/3} W_j`. -/
theorem rV_le {a C t ε τ : ℝ} (ha0 : 0 < a) (hC : 0 ≤ C) (hτ : 0 < τ) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 6) {J k j : ℕ} (hk : k ≠ 0) (hlτ : (2 : ℝ) ^ k ≤ 2 * τ)
    (hI : ¬ isI ε τ k j) :
    rV a C t ε τ J k j ≤ 3 * (5 * cAv) ^ (1 / (3 : ℝ)) * ((2 : ℝ) ^ k) ^ (2 / 3 - t - 4 * ε / 3) *
      τ ^ (-((1 - 4 * ε) / 3)) * habLev τ j ^ (-(1 / 3 : ℝ)) * Wv a C τ J j := by
  unfold rV
  simp only [hk, ↓reduceIte]
  have hl : (0 : ℝ) < 2 ^ k := by positivity
  have hμ := habLev_pos hτ j
  set B := cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ
  have hB : 0 < B := cutB_pos hμ hl hτ
  have hW := Wv_nonneg ha0 hC hτ J j
  have hR : 0 ≤ 3 * (5 * cAv) ^ (1 / (3 : ℝ)) * ((2 : ℝ) ^ k) ^ (2 / 3 - t - 4 * ε / 3) *
      τ ^ (-((1 - 4 * ε) / 3)) * habLev τ j ^ (-(1 / 3 : ℝ)) * Wv a C τ J j := by
    have := cAv_nonneg; positivity
  by_cases hBl : B < (2 : ℝ) ^ k
  · have hA : habLev τ j < cutA ε ((2 : ℝ) ^ k) τ := lt_of_not_ge hI
    obtain ⟨h2B, hBe⟩ := cutB_facts hτ hl hlτ hμ hε0 hε hA hBl
    have hm := msum_le (lam := (2 : ℝ) ^ k) hB hl hμ.le h2B (nBand B ((2 : ℝ) ^ k))
    have e : ∀ m, (cAv * (nuS (habLev τ j) (B * 2 ^ m) (bandHi B ((2 : ℝ) ^ k) m) /
        (2 : ℝ) ^ k)) ^ (1 / (3 : ℝ)) * ((2 : ℝ) ^ k) ^ (1 - t) * ((B * 2 ^ m)⁻¹ * Wv a C τ J j) =
        ((cAv * (nuS (habLev τ j) (B * 2 ^ m) (bandHi B ((2 : ℝ) ^ k) m) /
          (2 : ℝ) ^ k)) ^ (1 / (3 : ℝ)) * (B * 2 ^ m)⁻¹) *
          (((2 : ℝ) ^ k) ^ (1 - t) * Wv a C τ J j) := fun m => by ring
    simp_rw [e]
    rw [← Finset.sum_mul]
    calc _ ≤ 3 * (5 * cAv) ^ (1 / (3 : ℝ)) * ((2 : ℝ) ^ k) ^ (-(1 / 3 : ℝ)) * B ^ (-(2 / 3 : ℝ)) *
          (((2 : ℝ) ^ k) ^ (1 - t) * Wv a C τ J j) :=
          mul_le_mul_of_nonneg_right hm (by positivity)
      _ = _ := by
          rw [hBe]
          have e2 : ((2 : ℝ) ^ k) ^ (-(1 / 3 : ℝ)) * ((2 : ℝ) ^ k) ^ (-(4 * ε / 3)) *
              ((2 : ℝ) ^ k) ^ (1 - t) = ((2 : ℝ) ^ k) ^ (2 / 3 - t - 4 * ε / 3) := by
            rw [← Real.rpow_add hl, ← Real.rpow_add hl]; congr 1; ring
          rw [← e2]; ring
  · rw [nBand_eq_zero hB (not_lt.1 hBl), Finset.sum_range_zero]
    exact hR

theorem habLev_eq_mul {τ : ℝ} {j J : ℕ} (hjJ : j ≤ J) :
    habLev τ j = habLev τ J * 2 ^ (J - j) := by
  unfold habLev
  have : (2 : ℝ) ^ J = 2 ^ j * 2 ^ (J - j) := by rw [← pow_add, Nat.add_sub_cancel' hjJ]
  rw [this]; field_simp

theorem Wv_shell_mul {a C τ : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ) {J j : ℕ} (hj : j < J) :
    habLev τ j ^ (-(1 / 3 : ℝ)) * Wv a C τ J j =
      C ^ (1 / 6 : ℝ) * τ ^ (-a) * habLev τ j ^ (a - 1 / 3) := by
  have hμ := habLev_pos hτ j
  unfold Wv
  rw [if_pos hj, Real.mul_rpow hC (by positivity), ← Real.rpow_mul (by positivity),
    Real.div_rpow hμ.le hτ.le, show 6 * a * (1 / 6 : ℝ) = a by ring, Real.rpow_sub hμ,
    Real.rpow_neg hτ.le, Real.rpow_neg hμ.le]
  field_simp

/-- **The shells of `V`**: `Σ_{j<J} μ_j^{a-1/3} ≤ (1 - 2^{a-1/3})⁻¹` when `μ_J > 1/2`. -/
theorem sum_shell_V_le {a τ : ℝ} (ha : a < 1 / 3) (hτ : 0 < τ) {J : ℕ}
    (hJlo : 1 / 2 < habLev τ J) :
    ∑ j ∈ Finset.range J, habLev τ j ^ (a - 1 / 3) ≤ 1 / (1 - (2 : ℝ) ^ (a - 1 / 3)) := by
  have hr0 : 0 ≤ (2 : ℝ) ^ (a - 1 / 3) := by positivity
  have hr1 : (2 : ℝ) ^ (a - 1 / 3) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hterm : ∀ j ∈ Finset.range J, habLev τ j ^ (a - 1 / 3) ≤
      ((2 : ℝ) ^ (a - 1 / 3)) ^ (J - 1 - j) := by
    intro j hj
    have hjJ := Finset.mem_range.1 hj
    have hlow : (2 : ℝ) ^ (J - 1 - j) ≤ habLev τ j := by
      rw [habLev_eq_mul hjJ.le]
      have : (2 : ℝ) ^ (J - j) = 2 * 2 ^ (J - 1 - j) := by
        rw [← pow_succ']; congr 1; omega
      rw [this]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (J - 1 - j)]
    calc habLev τ j ^ (a - 1 / 3) ≤ ((2 : ℝ) ^ (J - 1 - j)) ^ (a - 1 / 3) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith)
      _ = _ := HabermanAvgPieceII3D.pow_rpow_swap (by norm_num) _ _
  calc _ ≤ ∑ j ∈ Finset.range J, ((2 : ℝ) ^ (a - 1 / 3)) ^ (J - 1 - j) := Finset.sum_le_sum hterm
    _ = ∑ i ∈ Finset.range J, ((2 : ℝ) ^ (a - 1 / 3)) ^ i :=
        Finset.sum_range_reflect (fun i => ((2 : ℝ) ^ (a - 1 / 3)) ^ i) J
    _ ≤ _ := HabermanAvgPieceII3D.geom_range_le hr0 hr1 J

/-- The `j`-sum constant of `V`. -/
def kJV (a C : ℝ) : ℝ := C ^ (1 / 6 : ℝ) * (1 / (1 - (2 : ℝ) ^ (a - 1 / 3))) + 2 ^ (1 / 3 : ℝ) * lowConst a C

/-- **The `j`-sum of `V` at one `k ≥ 1`**. -/
theorem jsum_V_le {a C t ε τ : ℝ} (ha0 : 0 < a) (ha : a < 1 / 3) (hC : 0 ≤ C) (hτ : 0 < τ)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 6) {J k : ℕ} (hk : k ≠ 0) (hlτ : (2 : ℝ) ^ k ≤ 2 * τ)
    (hJlo : 1 / 2 < habLev τ J) :
    ∑ j ∈ Finset.range (J + 1), (if isI ε τ k j then 0 else rV a C t ε τ J k j) ≤
      3 * (5 * cAv) ^ (1 / (3 : ℝ)) * ((2 : ℝ) ^ k) ^ (2 / 3 - t - 4 * ε / 3) *
        τ ^ (-((1 - 4 * ε) / 3)) * τ ^ (-a) * kJV a C := by
  set P := 3 * (5 * cAv) ^ (1 / (3 : ℝ)) * ((2 : ℝ) ^ k) ^ (2 / 3 - t - 4 * ε / 3) *
    τ ^ (-((1 - 4 * ε) / 3))
  have hP : 0 ≤ P := by have := cAv_nonneg; positivity
  have hterm : ∀ j, (if isI ε τ k j then 0 else rV a C t ε τ J k j) ≤
      P * (habLev τ j ^ (-(1 / 3 : ℝ)) * Wv a C τ J j) := by
    intro j
    have hR : 0 ≤ P * (habLev τ j ^ (-(1 / 3 : ℝ)) * Wv a C τ J j) := by
      have := Wv_nonneg ha0 hC hτ J j; have := habLev_pos hτ j; positivity
    split_ifs with hI
    · exact hR
    · refine (rV_le ha0 hC hτ hε0 hε hk hlτ hI).trans (le_of_eq ?_)
      simp only [P]; ring
  refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_succ]
  have hshell : ∑ j ∈ Finset.range J, habLev τ j ^ (-(1 / 3 : ℝ)) * Wv a C τ J j ≤
      C ^ (1 / 6 : ℝ) * τ ^ (-a) * (1 / (1 - (2 : ℝ) ^ (a - 1 / 3))) := by
    rw [Finset.sum_congr rfl fun j hj => Wv_shell_mul hC hτ (Finset.mem_range.1 hj),
      ← Finset.mul_sum]
    gcongr
    exact sum_shell_V_le ha hτ hJlo
  have hbot : habLev τ J ^ (-(1 / 3 : ℝ)) * Wv a C τ J J ≤
      2 ^ (1 / 3 : ℝ) * lowConst a C * τ ^ (-a) := by
    unfold Wv
    rw [if_neg (lt_irrefl J)]
    have hlc : 0 ≤ lowConst a C * τ ^ (-a) := by
      have := Wv_nonneg ha0 hC hτ J J; unfold Wv at this; rwa [if_neg (lt_irrefl J)] at this
    have h2 : habLev τ J ^ (-(1 / 3 : ℝ)) ≤ 2 ^ (1 / 3 : ℝ) := by
      calc habLev τ J ^ (-(1 / 3 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(1 / 3 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hJlo.le (by norm_num)
        _ = 2 ^ (1 / 3 : ℝ) := by
            rw [Real.rpow_neg (by norm_num), Real.div_rpow (by norm_num) (by norm_num),
              Real.one_rpow]; field_simp
    calc _ ≤ 2 ^ (1 / 3 : ℝ) * (lowConst a C * τ ^ (-a)) := mul_le_mul_of_nonneg_right h2 hlc
      _ = _ := by ring
  calc P * (∑ j ∈ Finset.range J, habLev τ j ^ (-(1 / 3 : ℝ)) * Wv a C τ J j +
        habLev τ J ^ (-(1 / 3 : ℝ)) * Wv a C τ J J)
      ≤ P * (C ^ (1 / 6 : ℝ) * τ ^ (-a) * (1 / (1 - (2 : ℝ) ^ (a - 1 / 3))) +
        2 ^ (1 / 3 : ℝ) * lowConst a C * τ ^ (-a)) := by gcongr
    _ = _ := by simp only [P, kJV]; ring

end RealSums





/-! ### The q-side constants -/

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D (slobNorm)

/-- The q-side constant of `V`. -/
def qVc (t : ℝ) : ℝ≥0∞ := 2 * kLow + wD t + 6 * cD t

theorem qVc_ne_top {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : qVc t ≠ ⊤ := by
  unfold qVc
  have := kLow_ne_top; have := wD_ne_top ht0 ht1; have := cD_ne_top ht0 ht1
  simp_all [ENNReal.mul_ne_top]

theorem rpow_le_two_mul {t c lam : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc : 0 < c) (hcl : c ≤ 2 * lam) :
    c ^ (1 - t) ≤ 2 * lam ^ (1 - t) := by
  have hl : 0 < lam := by linarith
  calc c ^ (1 - t) ≤ (2 * lam) ^ (1 - t) := Real.rpow_le_rpow hc.le hcl (by linarith)
    _ = 2 ^ (1 - t) * lam ^ (1 - t) := Real.mul_rpow (by norm_num) hl.le
    _ ≤ 2 * lam ^ (1 - t) := by
        gcongr
        calc (2 : ℝ) ^ (1 - t) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2

theorem eLpNorm_mcutD_lpBump_le {t c lam : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hc : 0 < c)
    (hcl : c ≤ 2 * lam) {g : R3 → ℂ} (hg : Integrable g) (i : Fin 3) :
    eLpNorm (mcutD lpBump c g i) 3 volume ≤
      2 * cD t * ENNReal.ofReal (lam ^ (1 - t)) * slobNorm t g := by
  refine (eLpNorm_mcutD_le (by linarith) ht1 hc lpBump hg i).trans ?_
  have hK : kD t lpBump i ≤ cD t :=
    le_trans le_self_add (Finset.single_le_sum (f := fun i => kD t lpBump i + kD t dBump i)
      (fun _ _ => bot_le) (Finset.mem_univ i))
  have hpow : ENNReal.ofReal c * ENNReal.ofReal (c ^ (-t)) ≤ 2 * ENNReal.ofReal (lam ^ (1 - t)) := by
    rw [← ENNReal.ofReal_mul hc.le, show c * c ^ (-t) = c ^ (1 - t) by
        rw [sub_eq_add_neg, Real.rpow_add hc, Real.rpow_one], ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (rpow_le_two_mul ht0.le ht1 hc hcl)
  calc ENNReal.ofReal c * (kD t lpBump i * ENNReal.ofReal (c ^ (-t)) * slobD t g ^ (1 / 3 : ℝ))
      = kD t lpBump i * (ENNReal.ofReal c * ENNReal.ofReal (c ^ (-t))) *
        slobD t g ^ (1 / 3 : ℝ) := by ring
    _ ≤ cD t * (2 * ENNReal.ofReal (lam ^ (1 - t))) * slobNorm t g := by
        gcongr; exact slobD_rpow_le_slobNorm t g
    _ = _ := by ring

theorem eLpNorm_le_slobNorm (t : ℝ) (g : R3 → ℂ) : eLpNorm g 3 volume ≤ slobNorm t g :=
  le_self_add

/-- `qPieceV λ ≤ qVc · λ^{1-t} · dataNorm` for `λ ≥ 1`. -/
theorem qPieceV_le {t lam : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hlam : 1 ≤ lam) {g0 : R3 → ℂ}
    {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) :
    qPieceV lam g0 g ≤ qVc t * ENNReal.ofReal (lam ^ (1 - t)) * dataNorm t g0 g := by
  have hl : 0 < lam := by linarith
  have h1 : 1 ≤ ENNReal.ofReal (lam ^ (1 - t)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hlam (by linarith))
  set L := ENNReal.ofReal (lam ^ (1 - t))
  have hq0 : eLpNorm (fq0 lam g0) 3 volume ≤ 2 * kLow * L * slobNorm t g0 := by
    refine (eLpNorm_sub_le (by norm_num)).trans ?_
    have hN : ∀ N : ℝ, 0 < N → eLpNorm (lpLow N g0) 3 volume ≤ kLow * L * slobNorm t g0 :=
      fun N hN => (eLpNorm_lpLow_le hN hg0).trans (by
        rw [← kLow, mul_assoc]
        gcongr
        calc eLpNorm g0 3 volume ≤ 1 * slobNorm t g0 := by rw [one_mul]; exact le_self_add
          _ ≤ L * slobNorm t g0 := by gcongr)
    calc _ ≤ kLow * L * slobNorm t g0 + kLow * L * slobNorm t g0 :=
          add_le_add (hN _ (by positivity)) (hN _ (by positivity))
      _ = _ := by ring
  have hqi : ∀ i, eLpNorm (fqi lam g i) 3 volume ≤ 6 * cD t * L * slobNorm t (g i) := by
    intro i
    refine (eLpNorm_sub_le (by norm_num)).trans ?_
    calc _ ≤ 2 * cD t * L * slobNorm t (g i) + 2 * cD t * L * slobNorm t (g i) :=
          add_le_add (eLpNorm_mcutD_lpBump_le ht0 ht1 (by positivity) le_rfl (hg i) i)
            (eLpNorm_mcutD_lpBump_le ht0 ht1 (by positivity) (by linarith) (hg i) i)
      _ = 4 * cD t * L * slobNorm t (g i) := by ring
      _ ≤ _ := by gcongr; norm_num
  unfold qPieceV dataNorm qVc
  calc _ ≤ 2 * kLow * L * slobNorm t g0 + ∑ i, 6 * cD t * L * slobNorm t (g i) :=
        add_le_add hq0 (Finset.sum_le_sum fun i _ => hqi i)
    _ ≤ (2 * kLow + wD t + 6 * cD t) * L * (slobNorm t g0 + ∑ i, slobNorm t (g i)) := by
        rw [← Finset.mul_sum, mul_add]
        exact add_le_add (mul_le_mul' (mul_le_mul' (le_self_add.trans le_self_add) le_rfl) le_rfl)
          (mul_le_mul' (mul_le_mul' le_add_self le_rfl) le_rfl)

/-- `q0V ≤ qVc · dataNorm`. -/
theorem q0V_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ}
    (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) :
    q0V g0 g ≤ qVc t * dataNorm t g0 g := by
  have e := eLpNorm_qLad_le ht0 ht1 0 hg0
  have ei := fun i => eLpNorm_qLadD_le ht0 ht1 0 (hg i) i
  simp only [pow_zero, Real.one_rpow, ENNReal.ofReal_one, mul_one] at e ei
  unfold q0V dataNorm qVc
  calc _ ≤ (kLow + wD t) * slobNorm t g0 + ∑ i, cD t * slobNorm t (g i) :=
        add_le_add e (Finset.sum_le_sum fun i _ => ei i)
    _ ≤ _ := by
        rw [← Finset.mul_sum, mul_add]
        refine add_le_add (mul_le_mul' ?_ le_rfl) (mul_le_mul' ?_ le_rfl)
        · calc kLow + wD t ≤ 2 * kLow + wD t :=
              add_le_add (le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 2)) le_rfl
            _ ≤ _ := le_self_add
        · calc cD t ≤ 6 * cD t := le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 6)
            _ ≤ _ := le_add_self


/-! ### The rotation average of `YV` -/

theorem measurable_vKJ_rot {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (J : ℕ) (ε a C : ℝ)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i))
    (k j : ℕ) : Measurable fun U : Rot => vKJ τ (F.map (rotU U)) J ε a C g0 g k j := by
  unfold vKJ
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte]; exact measurable_const
  · simp only [hk, ↓reduceIte]
    have hl : (0 : ℝ) < 2 ^ k := by positivity
    have hB : 0 < cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ := cutB_pos (habLev_pos hτ j) hl hτ
    refine Finset.measurable_sum _ fun m _ =>
      (measurable_slabQ_rot (nuS_pos (habLev_pos hτ j).le ?_) hl F hg0 hg).mul_const _
    unfold bandHi; exact lt_min (by positivity) hl

/-- **(b)**: `U ↦ YV τ (F.map (rotU U)) …` is measurable. -/
theorem measurable_YV_rot {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (K J : ℕ) (ε a C : ℝ)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) :
    Measurable fun U : Rot => YV τ (F.map (rotU U)) K J ε a C g0 g := by
  unfold YV
  refine Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun j _ => ?_
  by_cases h : isI ε τ k j
  · simp only [h, ↓reduceIte]; exact measurable_const
  · simp only [h, ↓reduceIte]; exact measurable_vKJ_rot hτ F J ε a C hg0 hg k j

theorem rV_nonneg {a C t ε τ : ℝ} (ha0 : 0 < a) (hC : 0 ≤ C) (hτ : 0 < τ) (J k j : ℕ) :
    0 ≤ rV a C t ε τ J k j := by
  have hW := Wv_nonneg ha0 hC hτ J j
  have hB : 0 < cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ := cutB_pos (habLev_pos hτ j) (by positivity) hτ
  unfold rV; split_ifs
  · exact mul_nonneg (inv_nonneg.2 hB.le) hW
  · refine Finset.sum_nonneg fun m _ => ?_
    have hBm' : 0 < cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ * 2 ^ m := mul_pos hB (by positivity)
    have hBm : 0 ≤ (cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ * 2 ^ m)⁻¹ * Wv a C τ J j :=
      mul_nonneg (inv_nonneg.2 hBm'.le) hW
    have hX : 0 ≤ cAv * (nuS (habLev τ j) (cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ * 2 ^ m)
      (bandHi (cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ) ((2 : ℝ) ^ k) m) / (2 : ℝ) ^ k) :=
      mul_nonneg cAv_nonneg (div_nonneg (nuS_pos (habLev_pos hτ j).le
        (by unfold bandHi; exact lt_min (mul_pos hB (by positivity)) (by positivity))).le
        (by positivity))
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hX _)
      (Real.rpow_nonneg (by positivity) _)) hBm

theorem lintegral_vKJ_le {a C t ε τ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (ha0 : 0 < a) (hC : 0 ≤ C)
    (hτ : 0 < τ) (F : HabFrame) (J k j : ℕ) {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ}
    (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) :
    ∫⁻ U, vKJ τ (F.map (rotU U)) J ε a C g0 g k j ∂rotRho ≤
      qVc t * dataNorm t g0 g * ENNReal.ofReal (rV a C t ε τ J k j) := by
  have hW := Wv_nonneg ha0 hC hτ J j
  have hl : (0 : ℝ) < 2 ^ k := by positivity
  have hB : 0 < cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ := cutB_pos (habLev_pos hτ j) hl hτ
  unfold vKJ rV
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte, lintegral_const, measure_univ, mul_one]
    simp only [hk, pow_zero] at hB ⊢
    exact mul_le_mul' (q0V_le ht0 ht1 hg0 hg) le_rfl
  · simp only [hk, ↓reduceIte]
    set B := cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ
    have hν : ∀ m, 0 < nuS (habLev τ j) (B * 2 ^ m) (bandHi B ((2 : ℝ) ^ k) m) := fun m =>
      nuS_pos (habLev_pos hτ j).le (by unfold bandHi; exact lt_min (by positivity) hl)
    rw [lintegral_finsetSum _ fun m _ =>
      ((measurable_slabQ_rot (hν m) hl F hg0 hg).mul_const _)]
    have hnn : ∀ m, 0 ≤ (cAv * (nuS (habLev τ j) (B * 2 ^ m) (bandHi B ((2 : ℝ) ^ k) m) /
        (2 : ℝ) ^ k)) ^ (1 / (3 : ℝ)) :=
      fun m => Real.rpow_nonneg (mul_nonneg cAv_nonneg (div_nonneg (hν m).le hl.le)) _
    rw [ENNReal.ofReal_sum_of_nonneg fun m _ => by
      have := hnn m; have := Real.rpow_nonneg hl.le (1 - t); positivity, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [lintegral_mul_const _ (measurable_slabQ_rot (hν m) hl F hg0 hg)]
    have hk1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    calc (∫⁻ U, slabQ (F.map (rotU U)) _ _ g0 g ∂rotRho) * ENNReal.ofReal ((B * 2 ^ m)⁻¹ * Wv a C τ J j)
        ≤ ENNReal.ofReal ((cAv * (nuS (habLev τ j) (B * 2 ^ m) (bandHi B ((2 : ℝ) ^ k) m) /
            (2 : ℝ) ^ k)) ^ (1 / (3 : ℝ))) *
          (qVc t * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (1 - t)) * dataNorm t g0 g) *
          ENNReal.ofReal ((B * 2 ^ m)⁻¹ * Wv a C τ J j) := by
          refine mul_le_mul' ((lintegral_slabQ_rot_le (hν m) hl F hg0 hg).trans ?_) le_rfl
          rw [← mul_div_assoc]
          exact mul_le_mul' le_rfl (qPieceV_le ht0 ht1 hk1 hg0 hg)
      _ = _ := by
          rw [ENNReal.ofReal_mul (mul_nonneg (hnn m) (Real.rpow_nonneg hl.le _)),
            ENNReal.ofReal_mul (hnn m)]
          ring


/-- The real total of `V`: `Σ_k Σ_j [¬I] rV`. -/
def RV (a C t ε τ : ℝ) (K J : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (J + 1),
    if isI ε τ k j then 0 else rV a C t ε τ J k j

theorem lintegral_YV_le {a C t ε τ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (ha0 : 0 < a) (hC : 0 ≤ C)
    (hτ : 0 < τ) (F : HabFrame) (K J : ℕ) {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ}
    (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) :
    ∫⁻ U, YV τ (F.map (rotU U)) K J ε a C g0 g ∂rotRho ≤
      qVc t * dataNorm t g0 g * ENNReal.ofReal (RV a C t ε τ K J) := by
  have hmeas : ∀ k j, Measurable fun U : Rot =>
      (if isI ε τ k j then 0 else vKJ τ (F.map (rotU U)) J ε a C g0 g k j) := by
    intro k j
    by_cases h : isI ε τ k j
    · simp only [h, ↓reduceIte]; exact measurable_const
    · simp only [h, ↓reduceIte]; exact measurable_vKJ_rot hτ F J ε a C hg0 hg k j
  have hnn : ∀ k j, 0 ≤ (if isI ε τ k j then 0 else rV a C t ε τ J k j) := fun k j => by
    split_ifs
    · exact le_rfl
    · exact rV_nonneg ha0 hC hτ J k j
  unfold YV RV
  rw [lintegral_finsetSum _ fun k _ => Finset.measurable_sum _ fun j _ => hmeas k j,
    ENNReal.ofReal_sum_of_nonneg fun k _ => Finset.sum_nonneg fun j _ => hnn k j,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [lintegral_finsetSum _ fun j _ => hmeas k j,
    ENNReal.ofReal_sum_of_nonneg fun j _ => hnn k j, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : isI ε τ k j
  · simp [h]
  · simp only [h, ↓reduceIte]
    exact lintegral_vKJ_le ht0 ht1 ha0 hC hτ F J k j hg0 hg


/-! ### The real total -/

section RealTotal

open Real

/-- **The `k = 0` slice**: only the bottom shell survives, `B ≥ 1/2`. -/
theorem slice0_le {a C t ε τ : ℝ} (ha0 : 0 < a) (hC : 0 ≤ C) (hτ : 1 ≤ τ) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 6) {J : ℕ} (hJlo : 1 / 2 < habLev τ J) (hJ : habLev τ J ≤ 1) :
    ∑ j ∈ Finset.range (J + 1), (if isI ε τ 0 j then 0 else rV a C t ε τ J 0 j) ≤
      2 * (lowConst a C * τ ^ (-a)) := by
  have hτ0 : 0 < τ := by linarith
  have hlc : 0 ≤ lowConst a C * τ ^ (-a) := by
    have := Wv_nonneg ha0 hC hτ0 J J; unfold Wv at this; rwa [if_neg (lt_irrefl J)] at this
  rw [Finset.sum_range_succ]
  have hzero : ∑ j ∈ Finset.range J, (if isI ε τ 0 j then 0 else rV a C t ε τ J 0 j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjJ := Finset.mem_range.1 hj
    have hI : isI ε τ 0 j := by
      unfold isI cutA
      rw [pow_zero, Real.one_rpow, one_mul]
      have h1 : τ ^ (-1 + 2 * ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hτ (by linarith)
      have h2 : 1 ≤ habLev τ j := by
        rw [habLev_eq_mul hjJ.le]
        have : (2 : ℝ) ≤ 2 ^ (J - j) := by
          calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ (J - j) := pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith
      linarith
    simp [hI]
  rw [hzero, zero_add]
  split_ifs
  · positivity
  · unfold rV Wv
    simp only [↓reduceIte, lt_irrefl, pow_zero]
    have hB : 1 / 2 ≤ cutB ε (habLev τ J) 1 τ := by
      unfold cutB
      rw [Real.one_rpow, mul_one]
      refine le_min (by norm_num) ?_
      have hμ := habLev_pos hτ0 J
      have h1 : habLev τ J ≤ habLev τ J ^ (1 / 2 : ℝ) := by
        calc habLev τ J = habLev τ J ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hμ hJ (by norm_num)
      have h2 : 1 ≤ τ ^ (1 / 2 - 2 * ε) := Real.one_le_rpow hτ (by linarith)
      nlinarith [Real.rpow_nonneg hμ.le (1 / 2 : ℝ)]
    have hBp : 0 < cutB ε (habLev τ J) 1 τ := by linarith
    have : (cutB ε (habLev τ J) 1 τ)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hBp (by norm_num)]; linarith
    calc (cutB ε (habLev τ J) 1 τ)⁻¹ * (lowConst a C * τ ^ (-a)) ≤ 2 * (lowConst a C * τ ^ (-a)) :=
        mul_le_mul_of_nonneg_right this hlc

/-- **The `k`-sum**: `Σ_{k<K} (2^{k+1})^e ≤ r/(r-1) (2τ)^{e'}`, `e' = max e δ`, `r = 2^{e'}`. -/
theorem ksum_le {e δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) {K : ℕ} (hK : (2 : ℝ) ^ K ≤ 2 * τ) :
    ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (k + 1)) ^ e ≤
      (2 : ℝ) ^ max e δ / ((2 : ℝ) ^ max e δ - 1) * (2 * τ) ^ max e δ := by
  set e' := max e δ
  set r := (2 : ℝ) ^ e'
  have he' : 0 < e' := lt_of_lt_of_le hδ (le_max_right _ _)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) he'
  have hterm : ∀ k ∈ Finset.range K, ((2 : ℝ) ^ (k + 1)) ^ e ≤ r * r ^ k := by
    intro k _
    calc ((2 : ℝ) ^ (k + 1)) ^ e ≤ ((2 : ℝ) ^ (k + 1)) ^ e' :=
          Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (le_max_left _ _)
      _ = r ^ (k + 1) := HabermanAvgPieceII3D.pow_rpow_swap (by norm_num) _ _
      _ = r * r ^ k := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, geom_sum_eq hr.ne' K]
  have hrK : r ^ K ≤ (2 * τ) ^ e' := by
    rw [← HabermanAvgPieceII3D.pow_rpow_swap (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) hK he'.le
  have hr1 : 0 < r - 1 := by linarith
  rw [div_mul_eq_mul_div, mul_div_assoc]
  calc r * ((r ^ K - 1) / (r - 1)) ≤ r * ((2 * τ) ^ e' / (r - 1)) := by
        gcongr; linarith
    _ = _ := by ring

theorem kJV_nonneg {a C : ℝ} (ha0 : 0 < a) (ha : a < 1 / 3) (hC : 0 ≤ C) : 0 ≤ kJV a C := by
  have hr1 : (2 : ℝ) ^ (a - 1 / 3) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1 : 0 ≤ 1 / (1 - (2 : ℝ) ^ (a - 1 / 3)) := by
    have : 0 < 1 - (2 : ℝ) ^ (a - 1 / 3) := by linarith
    positivity
  unfold kJV lowConst
  have := Real.rpow_nonneg hC (1 / 6 : ℝ)
  have : 0 ≤ (1 - (1 / 2 : ℝ) ^ a)⁻¹ := by
    rw [inv_nonneg, sub_nonneg]
    exact Real.rpow_le_one (by norm_num) (by norm_num) ha0.le
  positivity

/-- The exponent of the `k`-sum. -/
def eV (t ε : ℝ) : ℝ := max (2 / 3 - t - 4 * ε / 3) (1 / 36)

/-- **The real total, explicit**. -/
theorem RV_le {a C t ε τ : ℝ} (ha0 : 0 < a) (ha : a < 1 / 3) (hC : 0 ≤ C) (hτ : 1 ≤ τ)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 6) {K J : ℕ} (hJlo : 1 / 2 < habLev τ J)
    (hJ : habLev τ J ≤ 1) (hK : (2 : ℝ) ^ K ≤ 2 * τ) :
    RV a C t ε τ K J ≤ 2 * (lowConst a C * τ ^ (-a)) +
      3 * (5 * cAv) ^ (1 / (3 : ℝ)) * τ ^ (-((1 - 4 * ε) / 3)) * τ ^ (-a) * kJV a C *
        ((2 : ℝ) ^ eV t ε / ((2 : ℝ) ^ eV t ε - 1) * (2 * τ) ^ eV t ε) := by
  have hτ0 : 0 < τ := by linarith
  set P0 := 3 * (5 * cAv) ^ (1 / (3 : ℝ)) * τ ^ (-((1 - 4 * ε) / 3)) * τ ^ (-a) * kJV a C
  have hP0 : 0 ≤ P0 := by
    have := cAv_nonneg; have := kJV_nonneg ha0 ha hC; simp only [P0]; positivity
  unfold RV
  rw [Finset.sum_range_succ', add_comm]
  refine add_le_add (slice0_le ha0 hC hτ hε0 hε hJlo hJ) ?_
  have hsl : ∀ k ∈ Finset.range K,
      ∑ j ∈ Finset.range (J + 1), (if isI ε τ (k + 1) j then 0 else rV a C t ε τ J (k + 1) j) ≤
        P0 * ((2 : ℝ) ^ (k + 1)) ^ (2 / 3 - t - 4 * ε / 3) := by
    intro k hk
    have hkK : k + 1 ≤ K := Finset.mem_range.1 hk
    have hl : (2 : ℝ) ^ (k + 1) ≤ 2 * τ :=
      (pow_le_pow_right₀ (by norm_num) hkK).trans hK
    refine (jsum_V_le ha0 ha hC hτ0 hε0 hε (Nat.succ_ne_zero k) hl hJlo).trans (le_of_eq ?_)
    simp only [P0]; ring
  refine (Finset.sum_le_sum hsl).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (ksum_le (by norm_num) hτ0 hK) hP0

/-- The constant of the real total. -/
def cRV (a C t ε : ℝ) : ℝ :=
  2 * lowConst a C + 3 * (5 * cAv) ^ (1 / (3 : ℝ)) * kJV a C *
    ((2 : ℝ) ^ eV t ε / ((2 : ℝ) ^ eV t ε - 1) * (2 : ℝ) ^ eV t ε)

/-- **The real total decays**: `RV ≤ cRV · τ^{-c}` whenever `c ≤ a` and `c ≤ a + t - 1/3`. -/
theorem RV_le_rate {a C t ε τ c : ℝ} (ha0 : 0 < a) (ha : a < 1 / 3) (hC : 0 ≤ C) (hτ : 1 ≤ τ)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 6) (hca : c ≤ a) (hct : c ≤ a + t - 1 / 3) {K J : ℕ}
    (hJlo : 1 / 2 < habLev τ J) (hJ : habLev τ J ≤ 1) (hK : (2 : ℝ) ^ K ≤ 2 * τ) :
    RV a C t ε τ K J ≤ cRV a C t ε * τ ^ (-c) := by
  have hτ0 : 0 < τ := by linarith
  refine (RV_le ha0 ha hC hτ hε0 hε hJlo hJ hK).trans ?_
  have he : 0 < eV t ε := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr : 1 < (2 : ℝ) ^ eV t ε := Real.one_lt_rpow (by norm_num) he
  have hq : 0 ≤ (2 : ℝ) ^ eV t ε / ((2 : ℝ) ^ eV t ε - 1) * (2 : ℝ) ^ eV t ε := by
    have : 0 < (2 : ℝ) ^ eV t ε - 1 := by linarith
    positivity
  have hG : 0 ≤ 3 * (5 * cAv) ^ (1 / (3 : ℝ)) * kJV a C := by
    have := cAv_nonneg; have := kJV_nonneg ha0 ha hC; positivity
  have hlc : 0 ≤ lowConst a C := by
    have := Wv_nonneg ha0 hC hτ0 0 0; unfold Wv at this
    rw [if_neg (lt_irrefl 0)] at this
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos hτ0 _)
  have h1 : τ ^ (-a) ≤ τ ^ (-c) := Real.rpow_le_rpow_of_exponent_le hτ (by linarith)
  have h2 : τ ^ (-((1 - 4 * ε) / 3)) * τ ^ (-a) * τ ^ eV t ε ≤ τ ^ (-c) := by
    rw [← Real.rpow_add hτ0, ← Real.rpow_add hτ0]
    refine Real.rpow_le_rpow_of_exponent_le hτ ?_
    unfold eV
    rcases le_total (2 / 3 - t - 4 * ε / 3) (1 / 36) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  rw [Real.mul_rpow (by norm_num) hτ0.le]
  unfold cRV
  calc 2 * (lowConst a C * τ ^ (-a)) +
        3 * (5 * cAv) ^ (1 / (3 : ℝ)) * τ ^ (-((1 - 4 * ε) / 3)) * τ ^ (-a) * kJV a C *
          ((2 : ℝ) ^ eV t ε / ((2 : ℝ) ^ eV t ε - 1) * ((2 : ℝ) ^ eV t ε * τ ^ eV t ε))
      = 2 * lowConst a C * τ ^ (-a) + (3 * (5 * cAv) ^ (1 / (3 : ℝ)) * kJV a C *
          ((2 : ℝ) ^ eV t ε / ((2 : ℝ) ^ eV t ε - 1) * (2 : ℝ) ^ eV t ε)) *
          (τ ^ (-((1 - 4 * ε) / 3)) * τ ^ (-a) * τ ^ eV t ε) := by ring
    _ ≤ 2 * lowConst a C * τ ^ (-c) + (3 * (5 * cAv) ^ (1 / (3 : ℝ)) * kJV a C *
          ((2 : ℝ) ^ eV t ε / ((2 : ℝ) ^ eV t ε - 1) * (2 : ℝ) ^ eV t ε)) * τ ^ (-c) := by
        gcongr
    _ = _ := by ring

end RealTotal


/-! ### Piece V: the statement the averaged assembly uses -/

/-- The shell-gain exponent used for `V`: `a = 1/3 - min(t, 1/6)/2 ∈ [1/4, 1/3)`. -/
def aV (t : ℝ) : ℝ := 1 / 3 - min t (1 / 6) / 2

/-- The shell-gain constant `10⁵/(2 - 6a)` of `HabermanLemma33Log3D`. -/
def CV (t : ℝ) : ℝ := 10 ^ 5 / (2 - 6 * aV t)

/-- The rate of `V`: `c = min(t/2, 1/4)`. -/
def cV (t : ℝ) : ℝ := min (t / 2) (1 / 4)

/-- The frame factor of `V` at the chosen exponent. -/
def YVt (t τ : ℝ) (F : HabFrame) (K J : ℕ) (ε : ℝ) (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) : ℝ≥0∞ :=
  YV τ F K J ε (aV t) (CV t) g0 g

/-- The constant of `V`. -/
def CVtot (t ε : ℝ) : ℝ≥0∞ := qVc t * ENNReal.ofReal (cRV (aV t) (CV t) t ε)

theorem aV_facts {t : ℝ} (ht0 : 0 < t) :
    1 / 6 < aV t ∧ aV t < 1 / 3 ∧ cV t ≤ aV t ∧ cV t ≤ aV t + t - 1 / 3 ∧ 0 < cV t := by
  unfold aV cV
  rcases le_total t (1 / 6) with h | h
  · rw [min_eq_left h]
    refine ⟨by linarith, by linarith, ?_, ?_, lt_min (by linarith) (by norm_num)⟩
    · exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right h]
    refine ⟨by norm_num, by norm_num, ?_, ?_, lt_min (by linarith) (by norm_num)⟩
    · exact (min_le_right _ _).trans (by norm_num)
    · exact (min_le_left _ _).trans (by linarith)

theorem CV_pos {t : ℝ} (ht0 : 0 < t) : 0 < CV t := by
  obtain ⟨-, h2, -⟩ := aV_facts ht0
  unfold CV; exact div_pos (by norm_num) (by linarith)

theorem habShellGain_aV {t : ℝ} (ht0 : 0 < t) : HabShellGain (aV t) (CV t) := by
  obtain ⟨h1, h2, -⟩ := aV_facts ht0
  exact habShellGain_body_of_lt_third h1 h2

theorem CVtot_ne_top {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (ε : ℝ) : CVtot t ε ≠ ⊤ :=
  ENNReal.mul_ne_top (qVc_ne_top ht0 ht1) ENNReal.ofReal_ne_top

/-- **Piece V, (a)**: frame by frame, `‖aqV‖ ≤ YVt · ampNorm · X^{1/2}`; `YVt` does not depend
on `b` or `v`. -/
theorem aqV_le_YVt {t τ : ℝ} (ht0 : 0 < t) (hτ : 0 < τ) (F : HabFrame) (K J : ℕ)
    (hJ : habLev τ J ≤ 1) (ε : ℝ)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg' : ∀ i, Integrable (g i))
    {b : R3 → ℂ} (hb : Integrable b) (hbd : Differentiable ℝ b) (hb' : Integrable (fderiv ℝ b))
    (hb2 : MemLp (fderiv ℝ b) 2 volume) {db : Fin 3 → R3 → ℂ}
    (hdb : ∀ i, db i = fun x => fderiv ℝ b x (habE i)) (v : 𝓢(R3, ℂ)) :
    ‖aqV τ F K J ε g0 g b db v‖ₑ ≤
      YVt t τ F K J ε g0 g * ampNorm τ b * habX τ F (1 / 2) v ^ (1 / 2 : ℝ) := by
  obtain ⟨h1, h2, -⟩ := aV_facts ht0
  exact aqV_le_frame (habShellGain_aV ht0) (by linarith) (by linarith) (CV_pos ht0).le hτ F K J
    hJ ε hg0 hg' hb hbd hb' hb2 hdb v

/-- **Piece V, (b)**: `U ↦ YVt τ (F.map (rotU U)) …` is measurable. -/
theorem measurable_YVt_rot {t τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (K J : ℕ) (ε : ℝ)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) :
    Measurable fun U : Rot => YVt t τ (F.map (rotU U)) K J ε g0 g :=
  measurable_YV_rot hτ F K J ε _ _ hg0 hg

/-- **Piece V, (c)**: the rotation average of the frame factor decays,
`∫ YVt(F ∘ U) dU ≤ CVtot · τ^{-min(t/2, 1/4)} · dataNorm`, for every `t ∈ (0, 1]`, with `J` least
such that `habLev τ J ≤ 1` (so `1/2 < habLev τ J ≤ 1`) and `τ ≤ 2^K ≤ 2τ`. -/
theorem lintegral_rot_YVt_le {t τ ε : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hτ : 1 ≤ τ)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 6) (F : HabFrame) {K J : ℕ} (hJlo : 1 / 2 < habLev τ J)
    (hJ : habLev τ J ≤ 1) (_hKlo : τ ≤ (2 : ℝ) ^ K) (hK : (2 : ℝ) ^ K ≤ 2 * τ)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) :
    ∫⁻ U, YVt t τ (F.map (rotU U)) K J ε g0 g ∂rotRho ≤
      CVtot t ε * ENNReal.ofReal (τ ^ (-cV t)) * dataNorm t g0 g := by
  obtain ⟨h1, h2, hca, hct, -⟩ := aV_facts ht0
  have hτ0 : 0 < τ := by linarith
  have hC := (CV_pos ht0).le
  refine (lintegral_YV_le ht0 ht1 (by linarith) hC hτ0 F K J hg0 hg).trans ?_
  have hR := RV_le_rate (by linarith) h2 hC hτ hε0 hε hca hct hJlo hJ hK (t := t)
  have hc0 : 0 ≤ cRV (aV t) (CV t) t ε := by
    have := RV_le_rate (by linarith) h2 hC hτ hε0 hε hca hct hJlo hJ hK (t := t)
    by_contra hn; push_neg at hn
    have hnn : 0 ≤ RV (aV t) (CV t) t ε τ K J := Finset.sum_nonneg fun k _ =>
      Finset.sum_nonneg fun j _ => by
        split_ifs
        · exact le_rfl
        · exact rV_nonneg (by linarith) hC hτ0 J k j
    have := mul_neg_of_neg_of_pos hn (Real.rpow_pos_of_pos hτ0 (-cV t)); linarith
  unfold CVtot
  calc qVc t * dataNorm t g0 g * ENNReal.ofReal (RV (aV t) (CV t) t ε τ K J)
      ≤ qVc t * dataNorm t g0 g * ENNReal.ofReal (cRV (aV t) (CV t) t ε * τ ^ (-cV t)) :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hR)
    _ = _ := by rw [ENNReal.ofReal_mul hc0]; ring

end MathlibExt.Analysis.Scattering.HabermanAvgPieceV3D
