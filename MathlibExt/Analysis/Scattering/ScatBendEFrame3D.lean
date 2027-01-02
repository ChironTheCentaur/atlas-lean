/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatCutOpL23D
public import MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D

/-!
# `C¹` Complex Multiplier `L²` & Weak-`H¹` Bounds (`P3-C2a`, Part 2)

Provides the `C¹` complex multiplier helpers consumed by `ScatScaleBendEFrame3D`:
* `mulOpC`, `mulOpC_ae`, `norm_mulOpC_le`: bounded measurable complex multiplier `m • f` on `L2`.
* `weak_deriv_mul_le`: weak-`H¹` pairing bound
  `‖⟪(∂_{ej j} ψ).toLp 2, mulOpC m h⟫‖ ≤ (M₁ + 2π M₀) * B * ‖ψ.toLp 2‖`
  via weighted `L²(volume)` Schwartz approximation and 1D integration by parts.

No mathematical novelty is claimed; this supports the frozen-coefficient parameter-freezing step
of Stefanov–Uhlmann–Vasy (J. Anal. Math. 136 (2018), arXiv:1410.5145).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Real Set MeasureTheory Filter Topology SchwartzMap LineDeriv
open scoped ComplexInnerProductSpace FourierTransform ComplexConjugate ContDiff

namespace MathlibExt.Analysis.Scattering.ScatBendEFrame3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (wSq WInt halfWeight norm_sq_L2)
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D (ej)

local notation "L2" => Lp ℂ 2 (volume : Measure E3)
local notation "𝓕₂" => Lp.fourierTransformₗᵢ E3 ℂ

section ComplexMulH1

private lemma norm_ej_eq_one (j : Fin 3) : ‖ej j‖ = 1 := by
  unfold ej
  rw [PiLp.norm_single, norm_one]

private lemma schwartz_bdd (f : 𝓢(E3, ℂ)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E3, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := f.decay' 0 0
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have h1 := hC x
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h1
  exact h1.trans (le_max_left _ _)

private lemma schwartz_decay_sq (f : 𝓢(E3, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E3, (1 + ‖x‖ ^ 2) * ‖f x‖ ≤ C := by
  obtain ⟨C0, hC0⟩ := f.decay' 0 0
  obtain ⟨C2, hC2⟩ := f.decay' 2 0
  refine ⟨max C0 0 + max C2 0, by positivity, fun x => ?_⟩
  have h0 := hC0 x
  have h2 := hC2 x
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0 h2
  have h0' : ‖f x‖ ≤ max C0 0 := h0.trans (le_max_left _ _)
  have h2' : ‖x‖ ^ 2 * ‖f x‖ ≤ max C2 0 := h2.trans (le_max_left _ _)
  nlinarith

lemma memLp_mul_of_bdd {m : E3 → ℂ} (hm : Measurable m) {M : ℝ} (hb : ∀ z, ‖m z‖ ≤ M)
    (f : L2) : MemLp (fun z => m z * (f : E3 → ℂ) z) 2 :=
  MemLp.of_le_mul (Lp.memLp f)
    (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall fun z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _))

lemma norm_toLp_mul_le {m : E3 → ℂ} (hm : Measurable m) {M : ℝ} (hb : ∀ z, ‖m z‖ ≤ M)
    (f : L2) : ‖(memLp_mul_of_bdd hm hb f).toLp _‖ ≤ M * ‖f‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  have hsq : ‖(memLp_mul_of_bdd hm hb f).toLp _‖ ^ 2 ≤ (M * ‖f‖) ^ 2 := by
    rw [norm_sq_L2, mul_pow, norm_sq_L2, ← integral_const_mul]
    have h1 : Integrable (fun z : E3 => ‖((memLp_mul_of_bdd hm hb f).toLp _ : E3 → ℂ) z‖ ^ 2) :=
      (Lp.memLp ((memLp_mul_of_bdd hm hb f).toLp _)).norm.integrable_sq
    have h2 : Integrable (fun z : E3 => M ^ 2 * ‖(f : E3 → ℂ) z‖ ^ 2) :=
      (Lp.memLp f).norm.integrable_sq.const_mul (M ^ 2)
    refine integral_mono_ae h1 h2 ?_
    filter_upwards [(memLp_mul_of_bdd hm hb f).coeFn_toLp] with z hz
    rw [hz, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb z) 2) (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg hM (norm_nonneg f))

/-- Bounded measurable complex multiplier `m • f` on `L2 = Lp ℂ 2 volume`. -/
def mulOpC {m : E3 → ℂ} (hm : Measurable m) {M : ℝ} (hb : ∀ z, ‖m z‖ ≤ M) : L2 →L[ℂ] L2 :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mul_of_bdd hm hb f).toLp _
      map_add' := fun f g => Lp.ext (by
        filter_upwards [(memLp_mul_of_bdd hm hb (f + g)).coeFn_toLp,
          (memLp_mul_of_bdd hm hb f).coeFn_toLp, (memLp_mul_of_bdd hm hb g).coeFn_toLp,
          Lp.coeFn_add f g,
          Lp.coeFn_add ((memLp_mul_of_bdd hm hb f).toLp _)
            ((memLp_mul_of_bdd hm hb g).toLp _)] with z h1 h2 h3 h4 h5
        rw [h5, h1, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add])
      map_smul' := fun a f => Lp.ext (by
        filter_upwards [(memLp_mul_of_bdd hm hb (a • f)).coeFn_toLp,
          (memLp_mul_of_bdd hm hb f).coeFn_toLp, Lp.coeFn_smul a f,
          Lp.coeFn_smul a ((memLp_mul_of_bdd hm hb f).toLp _)] with z h1 h2 h3 h4
        rw [RingHom.id_apply, h4, h1, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        ring) }
    M (norm_toLp_mul_le hm hb)

lemma mulOpC_ae {m : E3 → ℂ} (hm : Measurable m) {M : ℝ} (hb : ∀ z, ‖m z‖ ≤ M) (f : L2) :
    (mulOpC hm hb f : E3 → ℂ) =ᵐ[volume] fun z => m z * f z :=
  (memLp_mul_of_bdd hm hb f).coeFn_toLp

lemma norm_mulOpC_le {m : E3 → ℂ} (hm : Measurable m) {M : ℝ} (hb : ∀ z, ‖m z‖ ≤ M) (f : L2) :
    ‖mulOpC hm hb f‖ ≤ M * ‖f‖ :=
  norm_toLp_mul_le hm hb f

/-- 1D total derivative along `z₀ + t • ej j` integrates to `0`. -/
private lemma line_total_deriv_integral_zero {m : E3 → ℂ} {M₀ M₁ : ℝ} (hm : ContDiff ℝ 1 m)
    (hM₀ : ∀ z, ‖m z‖ ≤ M₀) (hM₁ : ∀ z, ‖fderiv ℝ m z‖ ≤ M₁)
    (j : Fin 3) (ψ φ : 𝓢(E3, ℂ)) {z₀ : E3} (hz0j : z₀ j = 0) :
    ∫ t : ℝ, (conj ((∂_{ej j} ψ) (z₀ + t • ej j)) *
        (m (z₀ + t • ej j) * φ (z₀ + t • ej j)) +
      conj (ψ (z₀ + t • ej j)) * (fderiv ℝ m (z₀ + t • ej j) (ej j) * φ (z₀ + t • ej j) +
        m (z₀ + t • ej j) * (∂_{ej j} φ) (z₀ + t • ej j))) = 0 := by
  have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  have hline_cont : Continuous (fun t : ℝ => z₀ + t • ej j) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hderiv : ∀ t : ℝ, HasDerivAt (fun r : ℝ => conj (ψ (z₀ + r • ej j)) *
        (m (z₀ + r • ej j) * φ (z₀ + r • ej j)))
      (conj ((∂_{ej j} ψ) (z₀ + t • ej j)) * (m (z₀ + t • ej j) * φ (z₀ + t • ej j)) +
        conj (ψ (z₀ + t • ej j)) * (fderiv ℝ m (z₀ + t • ej j) (ej j) * φ (z₀ + t • ej j) +
          m (z₀ + t • ej j) * (∂_{ej j} φ) (z₀ + t • ej j))) t := by
    intro t
    have hline : HasDerivAt (fun r : ℝ => z₀ + r • ej j) (ej j) t := by
      simpa using ((hasDerivAt_id t).smul_const (ej j)).const_add z₀
    have hdψ : HasDerivAt (fun r => conj (ψ (z₀ + r • ej j)))
        (conj ((∂_{ej j} ψ) (z₀ + t • ej j))) t := by
      have h1 : HasDerivAt (fun r => ψ (z₀ + r • ej j)) ((∂_{ej j} ψ) (z₀ + t • ej j)) t := by
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
        exact ψ.differentiableAt.hasFDerivAt.comp_hasDerivAt t hline
      exact Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t h1
    have hdm : HasDerivAt (fun r => m (z₀ + r • ej j))
        (fderiv ℝ m (z₀ + t • ej j) (ej j)) t :=
      ((hm.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t hline
    have hdφ : HasDerivAt (fun r => φ (z₀ + r • ej j)) ((∂_{ej j} φ) (z₀ + t • ej j)) t := by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      exact φ.differentiableAt.hasFDerivAt.comp_hasDerivAt t hline
    exact (hdψ.mul (hdm.mul hdφ)).congr_deriv (by simp only [Pi.mul_apply])
  have hnorm_ge : ∀ t : ℝ, 1 + t ^ 2 ≤ 1 + ‖z₀ + t • ej j‖ ^ 2 := fun t => by
    have h1 := PiLp.norm_apply_le (z₀ + t • ej j) j
    simp only [PiLp.add_apply, PiLp.smul_apply, hz0j, zero_add, ej, PiLp.single_apply,
      ↓reduceIte, smul_eq_mul, mul_one, Real.norm_eq_abs] at h1
    nlinarith [sq_abs t, abs_nonneg t, norm_nonneg (z₀ + t • ej j)]
  have h1d_int : Integrable (fun t : ℝ => conj (ψ (z₀ + t • ej j)) *
      (m (z₀ + t • ej j) * φ (z₀ + t • ej j))) := by
    obtain ⟨C, hC0, hC⟩ := schwartz_decay_sq ψ
    obtain ⟨Cφ, hCφ0, hCφ⟩ := schwartz_bdd φ
    have hcont_1d : Continuous (fun t : ℝ => conj (ψ (z₀ + t • ej j)) *
        (m (z₀ + t • ej j) * φ (z₀ + t • ej j))) :=
      (Complex.continuous_conj.comp (ψ.continuous.comp hline_cont)).mul
        ((hm.continuous.comp hline_cont).mul (φ.continuous.comp hline_cont))
    refine (integrable_inv_one_add_sq.const_mul (C * (M₀ * Cφ))).mono'
      hcont_1d.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    have hψt : (1 + t ^ 2) * ‖ψ (z₀ + t • ej j)‖ ≤ C :=
      (mul_le_mul_of_nonneg_right (hnorm_ge t) (norm_nonneg _)).trans (hC (z₀ + t • ej j))
    have h0 : ‖ψ (z₀ + t • ej j)‖ * (‖m (z₀ + t • ej j)‖ * ‖φ (z₀ + t • ej j)‖) *
        (1 + t ^ 2) ≤ C * (M₀ * Cφ) := by
      calc _ = ((1 + t ^ 2) * ‖ψ (z₀ + t • ej j)‖) *
              (‖m (z₀ + t • ej j)‖ * ‖φ (z₀ + t • ej j)‖) := by ring
        _ ≤ C * (M₀ * Cφ) :=
            mul_le_mul hψt (mul_le_mul (hM₀ _) (hCφ _) (norm_nonneg _) hM₀0)
              (by positivity) hC0
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact h0
  have h1d_int' : Integrable (fun t : ℝ =>
      conj ((∂_{ej j} ψ) (z₀ + t • ej j)) * (m (z₀ + t • ej j) * φ (z₀ + t • ej j)) +
      conj (ψ (z₀ + t • ej j)) * (fderiv ℝ m (z₀ + t • ej j) (ej j) * φ (z₀ + t • ej j) +
        m (z₀ + t • ej j) * (∂_{ej j} φ) (z₀ + t • ej j))) := by
    obtain ⟨C1, hC10, hC1⟩ := schwartz_decay_sq (∂_{ej j} ψ)
    obtain ⟨C2, hC20, hC2⟩ := schwartz_decay_sq ψ
    obtain ⟨D1, hD10, hD1⟩ := schwartz_bdd φ
    obtain ⟨D2, hD20, hD2⟩ := schwartz_bdd (∂_{ej j} φ)
    have hcont_d : Continuous (fun t : ℝ =>
        conj ((∂_{ej j} ψ) (z₀ + t • ej j)) * (m (z₀ + t • ej j) * φ (z₀ + t • ej j)) +
        conj (ψ (z₀ + t • ej j)) * (fderiv ℝ m (z₀ + t • ej j) (ej j) * φ (z₀ + t • ej j) +
          m (z₀ + t • ej j) * (∂_{ej j} φ) (z₀ + t • ej j))) :=
      ((Complex.continuous_conj.comp ((∂_{ej j} ψ).continuous.comp hline_cont)).mul
        ((hm.continuous.comp hline_cont).mul (φ.continuous.comp hline_cont))).add
        ((Complex.continuous_conj.comp (ψ.continuous.comp hline_cont)).mul
          (((((hm.continuous_fderiv one_ne_zero).comp hline_cont).clm_apply continuous_const).mul
            (φ.continuous.comp hline_cont)).add
            ((hm.continuous.comp hline_cont).mul ((∂_{ej j} φ).continuous.comp hline_cont))))
    refine (integrable_inv_one_add_sq.const_mul
      (C1 * M₀ * D1 + C2 * (M₁ * D1 + M₀ * D2))).mono'
      hcont_d.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    have hp1 : ‖(∂_{ej j} ψ) (z₀ + t • ej j)‖ ≤ C1 / (1 + t ^ 2) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (mul_le_mul_of_nonneg_right (hnorm_ge t) (norm_nonneg _)).trans (hC1 (z₀ + t • ej j))
    have hp2 : ‖ψ (z₀ + t • ej j)‖ ≤ C2 / (1 + t ^ 2) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (mul_le_mul_of_nonneg_right (hnorm_ge t) (norm_nonneg _)).trans (hC2 (z₀ + t • ej j))
    have hdm : ‖fderiv ℝ m (z₀ + t • ej j) (ej j)‖ ≤ M₁ := by
      calc _ ≤ ‖fderiv ℝ m (z₀ + t • ej j)‖ * ‖ej j‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M₁ * 1 := by rw [norm_ej_eq_one]; exact mul_le_mul_of_nonneg_right (hM₁ _) zero_le_one
        _ = M₁ := mul_one _
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj, norm_mul, RCLike.norm_conj]
    have hq : ‖fderiv ℝ m (z₀ + t • ej j) (ej j) * φ (z₀ + t • ej j) +
        m (z₀ + t • ej j) * (∂_{ej j} φ) (z₀ + t • ej j)‖ ≤ M₁ * D1 + M₀ * D2 := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_mul hdm (hD1 (z₀ + t • ej j)) (norm_nonneg _) hM₁0
      · rw [norm_mul]
        exact mul_le_mul (hM₀ _) (hD2 (z₀ + t • ej j)) (norm_nonneg _) hM₀0
    have hterm1 : ‖(∂_{ej j} ψ) (z₀ + t • ej j)‖ *
        (‖m (z₀ + t • ej j)‖ * ‖φ (z₀ + t • ej j)‖) ≤ (C1 / (1 + t ^ 2)) * (M₀ * D1) :=
      mul_le_mul hp1 (mul_le_mul (hM₀ _) (hD1 _) (norm_nonneg _) hM₀0)
        (by positivity) (by positivity)
    have hterm2 : ‖ψ (z₀ + t • ej j)‖ *
        ‖fderiv ℝ m (z₀ + t • ej j) (ej j) * φ (z₀ + t • ej j) +
          m (z₀ + t • ej j) * (∂_{ej j} φ) (z₀ + t • ej j)‖ ≤
        (C2 / (1 + t ^ 2)) * (M₁ * D1 + M₀ * D2) :=
      mul_le_mul hp2 hq (norm_nonneg _) (by positivity)
    calc _ ≤ (C1 / (1 + t ^ 2)) * (M₀ * D1) + (C2 / (1 + t ^ 2)) * (M₁ * D1 + M₀ * D2) :=
          add_le_add hterm1 hterm2
      _ = (C1 * M₀ * D1 + C2 * (M₁ * D1 + M₀ * D2)) * (1 + t ^ 2)⁻¹ := by ring
  exact MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hderiv h1d_int' h1d_int

/-- Fubini slicing along coordinate `j`: if every 1D line integral vanishes,
the 3D integral is `0`. -/
private lemma integral_eq_zero_of_line_integral_zero (F : E3 → ℂ) (hF : Integrable F volume)
    (j : Fin 3) (hline : ∀ z₀ : E3, z₀ j = 0 → ∫ t : ℝ, F (z₀ + t • ej j) = 0) :
    ∫ z : E3, F z = 0 := by
  let eE : E3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) j)
  have hmp : MeasurePreserving eE volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) j)
  have hmp_s : MeasurePreserving eE.symm volume volume := hmp.symm eE
  have hcomp_int : Integrable (fun x : ℝ × (Fin 2 → ℝ) => F (eE.symm x)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hmp_s.integrable_comp_of_integrable hF
  rw [← hmp_s.integral_comp eE.symm.measurableEmbedding, Measure.volume_eq_prod,
    MeasureTheory.integral_prod_symm _ hcomp_int]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  set z₀ := eE.symm (0, y)
  have hz0j : z₀ j = 0 := by simp [z₀, eE]
  have hslice : ∀ t : ℝ, eE.symm (t, y) = z₀ + t • ej j := fun t => by
    ext i
    by_cases hi : i = j
    · subst hi; simp [eE, ej, z₀]
    · rcases Fin.exists_succAbove_eq hi with ⟨k, rfl⟩
      simp [eE, ej, z₀, hi]
  simp_rw [hslice]
  exact hline z₀ hz0j

/-- 3D integration-by-parts identity on Schwartz functions against a `C¹` bounded multiplier. -/
private lemma inner_lineDeriv_mul_schwartz {m : E3 → ℂ} {M₀ M₁ : ℝ} (hm : ContDiff ℝ 1 m)
    (hM₀ : ∀ z, ‖m z‖ ≤ M₀) (hM₁ : ∀ z, ‖fderiv ℝ m z‖ ≤ M₁)
    (j : Fin 3) (ψ φ : 𝓢(E3, ℂ)) :
    ⟪(∂_{ej j} ψ).toLp 2 volume, mulOpC hm.continuous.measurable hM₀ (φ.toLp 2 volume)⟫ =
      -(∫ z : E3, conj (ψ z) * (fderiv ℝ m z (ej j) * φ z + m z * (∂_{ej j} φ) z)) := by
  rw [L2.inner_def]
  have hlhs : ∫ z : E3, ⟪((∂_{ej j} ψ).toLp 2 volume : E3 → ℂ) z,
        (mulOpC hm.continuous.measurable hM₀ (φ.toLp 2 volume) : E3 → ℂ) z⟫ =
      ∫ z : E3, conj ((∂_{ej j} ψ) z) * (m z * φ z) := by
    refine integral_congr_ae ?_
    filter_upwards [(∂_{ej j} ψ).coeFn_toLp 2 volume,
      mulOpC_ae hm.continuous.measurable hM₀ (φ.toLp 2 volume), φ.coeFn_toLp 2 volume]
      with z h1 h2 h3
    rw [h1, h2, h3, RCLike.inner_apply', mul_comm]
  rw [hlhs]
  have hInt1 : Integrable (fun z : E3 => conj ((∂_{ej j} ψ) z) * (m z * φ z)) := by
    have h1 := ((∂_{ej j} ψ).memLp 2 volume).integrable_mul (φ.memLp 2 volume)
    have hcont1 : Continuous (fun z : E3 => conj ((∂_{ej j} ψ) z) * (m z * φ z)) :=
      (Complex.continuous_conj.comp (∂_{ej j} ψ).continuous).mul
        (hm.continuous.mul φ.continuous)
    refine (h1.norm.const_mul M₀).mono' hcont1.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    calc ‖(∂_{ej j} ψ) z‖ * (‖m z‖ * ‖φ z‖)
        ≤ ‖(∂_{ej j} ψ) z‖ * (M₀ * ‖φ z‖) := by gcongr; exact hM₀ z
      _ = M₀ * ‖(∂_{ej j} ψ) z * φ z‖ := by rw [norm_mul]; ring
  have hInt2 : Integrable (fun z : E3 =>
      conj (ψ z) * (fderiv ℝ m z (ej j) * φ z + m z * (∂_{ej j} φ) z)) := by
    have hA := (ψ.memLp 2 volume).integrable_mul (φ.memLp 2 volume)
    have hB' := (ψ.memLp 2 volume).integrable_mul ((∂_{ej j} φ).memLp 2 volume)
    have hcont2 : Continuous (fun z : E3 =>
        conj (ψ z) * (fderiv ℝ m z (ej j) * φ z + m z * (∂_{ej j} φ) z)) :=
      (Complex.continuous_conj.comp ψ.continuous).mul
        ((((hm.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul φ.continuous).add
          (hm.continuous.mul (∂_{ej j} φ).continuous))
    refine ((hA.norm.const_mul M₁).add (hB'.norm.const_mul M₀)).mono'
      hcont2.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul, RCLike.norm_conj]
    have hdm : ‖fderiv ℝ m z (ej j)‖ ≤ M₁ := by
      calc ‖fderiv ℝ m z (ej j)‖ ≤ ‖fderiv ℝ m z‖ * ‖ej j‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M₁ * 1 := by rw [norm_ej_eq_one]; exact mul_le_mul_of_nonneg_right (hM₁ z) zero_le_one
        _ = M₁ := mul_one _
    calc ‖ψ z‖ * ‖fderiv ℝ m z (ej j) * φ z + m z * (∂_{ej j} φ) z‖
        ≤ ‖ψ z‖ * (‖fderiv ℝ m z (ej j)‖ * ‖φ z‖ + ‖m z‖ * ‖(∂_{ej j} φ) z‖) := by
          gcongr; exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ ‖ψ z‖ * (M₁ * ‖φ z‖ + M₀ * ‖(∂_{ej j} φ) z‖) := by gcongr; exact hM₀ z
      _ = M₁ * ‖ψ z * φ z‖ + M₀ * ‖ψ z * (∂_{ej j} φ) z‖ := by rw [norm_mul, norm_mul]; ring
  have hzero : ∫ z : E3, (conj ((∂_{ej j} ψ) z) * (m z * φ z) +
      conj (ψ z) * (fderiv ℝ m z (ej j) * φ z + m z * (∂_{ej j} φ) z)) = 0 :=
    integral_eq_zero_of_line_integral_zero _ (hInt1.add hInt2) j fun z₀ hz0j =>
      line_total_deriv_integral_zero hm hM₀ hM₁ j ψ φ hz0j
  rw [integral_add hInt1 hInt2] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

/-- 1D integration-by-parts pairing bound on Schwartz functions. -/
private lemma weak_deriv_mul_schwartz_le {m : E3 → ℂ} {M₀ M₁ : ℝ} (hm : ContDiff ℝ 1 m)
    (hM₀ : ∀ z, ‖m z‖ ≤ M₀) (hM₁ : ∀ z, ‖fderiv ℝ m z‖ ≤ M₁)
    (j : Fin 3) (ψ φ : 𝓢(E3, ℂ)) :
    ‖⟪(∂_{ej j} ψ).toLp 2 volume, mulOpC hm.continuous.measurable hM₀ (φ.toLp 2 volume)⟫‖ ≤
      (M₁ * ‖φ.toLp 2 volume‖ + M₀ * ‖(∂_{ej j} φ).toLp 2 volume‖) * ‖ψ.toLp 2 volume‖ := by
  rw [inner_lineDeriv_mul_schwartz hm hM₀ hM₁ j ψ φ, norm_neg]
  have hdm_bd : ∀ z : E3, ‖fderiv ℝ m z (ej j)‖ ≤ M₁ := fun z =>
    (ContinuousLinearMap.le_opNorm _ _).trans (by
      rw [norm_ej_eq_one, mul_one]; exact hM₁ z)
  have hdm_meas : Measurable (fun z : E3 => fderiv ℝ m z (ej j)) :=
    ((hm.continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable
  set rhsL2 : L2 :=
    mulOpC hdm_meas hdm_bd (φ.toLp 2 volume) +
      mulOpC hm.continuous.measurable hM₀ ((∂_{ej j} φ).toLp 2 volume)
  have hcs : ‖⟪ψ.toLp 2 volume, rhsL2⟫‖ ≤ ‖ψ.toLp 2 volume‖ * ‖rhsL2‖ :=
    norm_inner_le_norm (𝕜 := ℂ) _ _
  have heq : ⟪ψ.toLp 2 volume, rhsL2⟫ =
      ∫ z : E3, conj (ψ z) * (fderiv ℝ m z (ej j) * φ z + m z * (∂_{ej j} φ) z) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ψ.coeFn_toLp 2 volume,
      Lp.coeFn_add (mulOpC hdm_meas hdm_bd (φ.toLp 2 volume))
        (mulOpC hm.continuous.measurable hM₀ ((∂_{ej j} φ).toLp 2 volume)),
      mulOpC_ae hdm_meas hdm_bd (φ.toLp 2 volume),
      mulOpC_ae hm.continuous.measurable hM₀ ((∂_{ej j} φ).toLp 2 volume),
      φ.coeFn_toLp 2 volume, (∂_{ej j} φ).coeFn_toLp 2 volume] with z h1 h2 h3 h4 h5 h6
    rw [h1, h2, Pi.add_apply, h3, h4, h5, h6, RCLike.inner_apply', mul_comm]
  rw [← heq]
  have hrhs : ‖rhsL2‖ ≤ M₁ * ‖φ.toLp 2 volume‖ + M₀ * ‖(∂_{ej j} φ).toLp 2 volume‖ := by
    dsimp only [rhsL2]
    exact (norm_add_le _ _).trans (add_le_add (norm_mulOpC_le hdm_meas hdm_bd _)
      (norm_mulOpC_le hm.continuous.measurable hM₀ _))
  exact (hcs.trans (mul_le_mul_of_nonneg_left hrhs (norm_nonneg _))).trans_eq (by ring)

private lemma halfWeight_one_ge_one (ν : E3) : 1 ≤ halfWeight 1 ν := by
  unfold halfWeight
  exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖ν‖, sq_nonneg Real.pi])

private lemma contDiff_halfWeight_one : ContDiff ℝ ∞ (fun ν : E3 => halfWeight 1 ν) := by
  have hsq : ContDiff ℝ ∞ (fun ν : E3 => 1 + π ^ 2 * ‖ν‖ ^ 2) :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.norm_sq ℝ))
  have hpos : ∀ ν : E3, 1 + π ^ 2 * ‖ν‖ ^ 2 ≠ 0 := fun ν => by positivity
  exact hsq.sqrt hpos

private lemma norm_le_of_ae_norm_le {u v : L2}
    (h : ∀ᵐ x ∂(volume : Measure E3), ‖(u : E3 → ℂ) x‖ ≤ ‖(v : E3 → ℂ) x‖) :
    ‖u‖ ≤ ‖v‖ := by
  have hsq : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_L2, norm_sq_L2]
    refine integral_mono_ae (Lp.memLp u).norm.integrable_sq (Lp.memLp v).norm.integrable_sq ?_
    filter_upwards [h] with x hx
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  exact le_of_sq_le_sq hsq (norm_nonneg v)

/-- Smooth `H¹` approximation of `h` on plain `L²(volume)` by Schwartz functions `φ`. -/
private lemma exists_schwartz_approx_H1 (h : L2) {B : ℝ} (hB : 0 ≤ B)
    (hH1 : WInt (halfWeight 1) (𝓕₂ h) ∧ wSq (halfWeight 1) (𝓕₂ h) ≤ B ^ 2)
    {ε' : ℝ} (hε' : 0 < ε') (j : Fin 3) :
    ∃ φ : 𝓢(E3, ℂ), ‖φ.toLp 2 volume - h‖ ≤ ε' ∧ ‖φ.toLp 2 volume‖ ≤ B + ε' ∧
      ‖(∂_{ej j} φ).toLp 2 volume‖ ≤ 2 * (B + ε') := by
  let f : E3 → ℂ := fun ν => (halfWeight 1 ν : ℂ) * (𝓕₂ h : E3 → ℂ) ν
  have hf_meas : AEStronglyMeasurable f volume :=
    (Complex.continuous_ofReal.comp contDiff_halfWeight_one.continuous).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (𝓕₂ h))
  have hf_mem : MemLp f 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hf_meas]
    have heq : (fun ν => ‖f ν‖ ^ 2) = fun ν => halfWeight 1 ν ^ 2 * ‖(𝓕₂ h : E3 → ℂ) ν‖ ^ 2 := by
      funext ν
      simp only [f, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (lt_of_lt_of_le zero_lt_one (halfWeight_one_ge_one ν)).le, mul_pow]
    rw [heq]
    exact hH1.1
  set F : L2 := hf_mem.toLp f
  have hF_norm : ‖F‖ ≤ B := by
    have hsq : ‖F‖ ^ 2 = wSq (halfWeight 1) (𝓕₂ h) := by
      rw [norm_sq_L2, wSq]
      refine integral_congr_ae ?_
      filter_upwards [hf_mem.coeFn_toLp] with ν hν
      dsimp only [F]
      rw [hν]
      simp only [f, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (lt_of_lt_of_le zero_lt_one (halfWeight_one_ge_one ν)).le, mul_pow]
    exact le_of_sq_le_sq (hsq.symm ▸ hH1.2) hB
  have hD := MeasureTheory.Lp.dense_hasCompactSupport_contDiff (E := E3) (F := ℂ) (μ := volume)
    (p := 2) ENNReal.ofNat_ne_top
  obtain ⟨g, ⟨θ₀, hgθ₀, hθ₀c, hθ₀d⟩, hdist⟩ :=
    Metric.mem_closure_iff.1 (hD.closure_eq ▸ mem_univ F) ε' hε'
  let θ : E3 → ℂ := fun ν => (((halfWeight 1 ν)⁻¹ : ℝ) : ℂ) * θ₀ ν
  have hhw_neR : ∀ ν : E3, halfWeight 1 ν ≠ 0 := fun ν =>
    (lt_of_lt_of_le zero_lt_one (halfWeight_one_ge_one ν)).ne'
  have hhw_ne : ∀ ν : E3, (halfWeight 1 ν : ℂ) ≠ 0 := fun ν =>
    Complex.ofReal_ne_zero.2 (hhw_neR ν)
  have hθd : ContDiff ℝ ∞ θ :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_halfWeight_one.inv hhw_neR)).mul hθ₀d
  have hθc : HasCompactSupport θ := hθ₀c.mul_left
  let χ : 𝓢(E3, ℂ) := hθc.toSchwartzMap hθd
  let φ : 𝓢(E3, ℂ) := 𝓕⁻ χ
  have hFφ : 𝓕₂ (φ.toLp 2 volume) = χ.toLp 2 volume := by
    have h1 : 𝓕₂ (φ.toLp 2 volume) = (𝓕 φ).toLp 2 volume := SchwartzMap.toLp_fourier_eq φ
    simpa [φ, FourierTransform.fourier_fourierInv_eq] using h1
  have hg_le : ‖g‖ ≤ B + ε' := by
    calc ‖g‖ ≤ ‖F‖ + dist g F := by rw [dist_eq_norm]; exact norm_le_insert' g F
      _ ≤ B + ε' := by rw [dist_comm] at hdist; linarith
  refine ⟨φ, ?_, ?_, ?_⟩
  · rw [← (𝓕₂).norm_map, map_sub, hFφ]
    have hle : ‖χ.toLp 2 volume - 𝓕₂ h‖ ≤ ‖g - F‖ := by
      refine norm_le_of_ae_norm_le ?_
      filter_upwards [Lp.coeFn_sub (χ.toLp 2 volume) (𝓕₂ h), χ.coeFn_toLp 2 volume,
        Lp.coeFn_sub g F, hgθ₀, hf_mem.coeFn_toLp] with ν a1 a2 a3 a4 a5
      rw [a1, a3, Pi.sub_apply, Pi.sub_apply, a2, a4]
      dsimp only [F]; rw [a5]
      change ‖(((halfWeight 1 ν)⁻¹ : ℝ) : ℂ) * θ₀ ν - (𝓕₂ h : E3 → ℂ) ν‖ ≤
        ‖θ₀ ν - (halfWeight 1 ν : ℂ) * (𝓕₂ h : E3 → ℂ) ν‖
      have hhw1 := halfWeight_one_ge_one ν
      have hhw0 : 0 < halfWeight 1 ν := lt_of_lt_of_le zero_lt_one hhw1
      have hid : (((halfWeight 1 ν)⁻¹ : ℝ) : ℂ) * θ₀ ν - (𝓕₂ h : E3 → ℂ) ν =
          (θ₀ ν - (halfWeight 1 ν : ℂ) * (𝓕₂ h : E3 → ℂ) ν) / (halfWeight 1 ν : ℂ) := by
        rw [Complex.ofReal_inv]
        field_simp [hhw_ne ν]
      rw [hid, norm_div, Complex.norm_real, Real.norm_of_nonneg hhw0.le]
      exact div_le_self (norm_nonneg _) hhw1
    exact hle.trans (by rw [← dist_eq_norm, dist_comm]; exact hdist.le)
  · calc ‖φ.toLp 2 volume‖ ≤ ‖g‖ := by
          rw [← (𝓕₂).norm_map, hFφ]
          refine norm_le_of_ae_norm_le ?_
          filter_upwards [χ.coeFn_toLp 2 volume, hgθ₀] with ν a1 a2
          rw [a1, a2]
          change ‖(((halfWeight 1 ν)⁻¹ : ℝ) : ℂ) * θ₀ ν‖ ≤ ‖θ₀ ν‖
          have hhw1 := halfWeight_one_ge_one ν
          have hhw0 : 0 < halfWeight 1 ν := lt_of_lt_of_le zero_lt_one hhw1
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hhw0.le),
            inv_mul_eq_div]
          exact div_le_self (norm_nonneg _) hhw1
      _ ≤ B + ε' := hg_le
  · have hFdφ : 𝓕₂ ((∂_{ej j} φ).toLp 2 volume) = (𝓕 (∂_{ej j} φ)).toLp 2 volume :=
      SchwartzMap.toLp_fourier_eq (∂_{ej j} φ)
    rw [← (𝓕₂).norm_map, hFdφ, SchwartzMap.fourier_lineDerivOp_eq]
    set wS : 𝓢(E3, ℂ) :=
      (2 * π * Complex.I) • smulLeftCLM ℂ (fun ν : E3 => inner ℝ ν (ej j)) (𝓕 φ)
    have h2g : ‖wS.toLp 2 volume‖ ≤ 2 * ‖g‖ := by
      have hsq : ‖wS.toLp 2 volume‖ ^ 2 ≤ (2 * ‖g‖) ^ 2 := by
        rw [norm_sq_L2, mul_pow, norm_sq_L2, ← integral_const_mul]
        refine integral_mono_ae (Lp.memLp (wS.toLp 2 volume)).norm.integrable_sq
          ((Lp.memLp g).norm.integrable_sq.const_mul _) ?_
        filter_upwards [wS.coeFn_toLp 2 volume, hgθ₀] with ν h1 h2
        rw [h1, h2]
        simp only [wS, smul_apply,
          smulLeftCLM_apply_apply (Function.hasTemperateGrowth_inner_left _),
          φ, FourierTransform.fourier_fourierInv_eq, norm_mul, norm_smul, Complex.norm_real,
          Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
          χ, HasCompactSupport.toSchwartzMap_toFun, θ]
        have hhw0 : 0 < halfWeight 1 ν := lt_of_lt_of_le zero_lt_one (halfWeight_one_ge_one ν)
        rw [abs_of_nonneg (inv_nonneg.2 hhw0.le), inv_mul_eq_div]
        have hνj : |inner ℝ ν (ej j)| ≤ ‖ν‖ := by
          simpa [norm_ej_eq_one j] using abs_real_inner_le_norm ν (ej j)
        have hratio : 2 * π * |inner ℝ ν (ej j)| ≤ 2 * halfWeight 1 ν := by
          have hsq' : (π * |inner ℝ ν (ej j)|) ^ 2 ≤ halfWeight 1 ν ^ 2 := by
            unfold halfWeight
            rw [Real.sq_sqrt (by positivity)]
            have : |inner ℝ ν (ej j)| ^ 2 ≤ ‖ν‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hνj 2
            nlinarith [sq_nonneg Real.pi]
          have hpi : π * |inner ℝ ν (ej j)| ≤ halfWeight 1 ν := le_of_sq_le_sq hsq' hhw0.le
          linarith
        have hle1 : 2 * π * (|inner ℝ ν (ej j)| * (‖θ₀ ν‖ / halfWeight 1 ν)) ≤ 2 * ‖θ₀ ν‖ := by
          calc _ = (2 * π * |inner ℝ ν (ej j)|) / halfWeight 1 ν * ‖θ₀ ν‖ := by ring
            _ ≤ (2 * halfWeight 1 ν) / halfWeight 1 ν * ‖θ₀ ν‖ := by gcongr
            _ = 2 * ‖θ₀ ν‖ := by field_simp [hhw0.ne']
        exact pow_le_pow_left₀ (by positivity) hle1 2 |> fun h => by
          simpa [mul_pow] using h
      exact le_of_sq_le_sq hsq (by positivity)
    linarith [h2g, hg_le]

/-- **`C¹` bounded complex multiplier on an `H¹` function `h : L2`**:
`‖⟪(∂_{ej j} ψ).toLp 2, mulOpC m h⟫‖ ≤ (M₁ + 2π M₀) * B * ‖ψ.toLp 2‖`. -/
lemma weak_deriv_mul_le {m : E3 → ℂ} {M₀ M₁ : ℝ} (hm : ContDiff ℝ 1 m)
    (hM₀ : ∀ z, ‖m z‖ ≤ M₀) (hM₁ : ∀ z, ‖fderiv ℝ m z‖ ≤ M₁)
    (h : L2) {B : ℝ} (hB : 0 ≤ B)
    (hH1 : WInt (halfWeight 1) (𝓕₂ h) ∧ wSq (halfWeight 1) (𝓕₂ h) ≤ B ^ 2)
    (j : Fin 3) (ψ : 𝓢(E3, ℂ)) :
    ‖⟪(∂_{ej j} ψ).toLp 2 volume, mulOpC hm.continuous.measurable hM₀ h⟫‖ ≤
      (M₁ + 2 * π * M₀) * B * ‖ψ.toLp 2 volume‖ := by
  have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set Dden := (M₁ + 2 * M₀ + 1) * (‖ψ.toLp 2 volume‖ + ‖(∂_{ej j} ψ).toLp 2 volume‖ + 1) + 1
  have hDden : 0 < Dden := by positivity
  set ε' := δ / Dden
  have hε' : 0 < ε' := by positivity
  obtain ⟨φ, hφ_sub, hφ_norm, hdφ_norm⟩ := exists_schwartz_approx_H1 h hB hH1 hε' j
  set φL : L2 := φ.toLp 2 volume
  set dψL : L2 := (∂_{ej j} ψ).toLp 2 volume
  have htri : ‖⟪dψL, mulOpC hm.continuous.measurable hM₀ h⟫‖ ≤
      ‖⟪dψL, mulOpC hm.continuous.measurable hM₀ φL⟫‖ +
      ‖⟪dψL, mulOpC hm.continuous.measurable hM₀ (h - φL)⟫‖ := by
    have hsplit : h = φL + (h - φL) := by abel
    conv_lhs => rw [hsplit, map_add, inner_add_right]
    exact norm_add_le _ _
  have herr : ‖⟪dψL, mulOpC hm.continuous.measurable hM₀ (h - φL)⟫‖ ≤ ‖dψL‖ * M₀ * ε' := by
    calc _ ≤ ‖dψL‖ * ‖mulOpC hm.continuous.measurable hM₀ (h - φL)‖ :=
          norm_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ ‖dψL‖ * (M₀ * ‖h - φL‖) := by gcongr; exact norm_mulOpC_le _ _ _
      _ ≤ ‖dψL‖ * (M₀ * ε') := by rw [norm_sub_rev]; gcongr
      _ = ‖dψL‖ * M₀ * ε' := by ring
  have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have hcoeff_le : (M₁ + 2 * M₀) * ‖ψ.toLp 2 volume‖ + ‖dψL‖ * M₀ ≤ Dden := by
    dsimp only [Dden, dψL]
    nlinarith [norm_nonneg (ψ.toLp 2 volume), norm_nonneg ((∂_{ej j} ψ).toLp 2 volume), hM₀0, hM₁0]
  have hrem_le : ((M₁ + 2 * M₀) * ‖ψ.toLp 2 volume‖ + ‖dψL‖ * M₀) * ε' ≤ δ := by
    calc _ ≤ Dden * ε' := by gcongr
      _ = δ := mul_div_cancel₀ δ hDden.ne'
  have hsch := weak_deriv_mul_schwartz_le hm hM₀ hM₁ j ψ φ
  have hsch2 : (M₁ * ‖φ.toLp 2 volume‖ + M₀ * ‖(∂_{ej j} φ).toLp 2 volume‖) * ‖ψ.toLp 2 volume‖ ≤
      (M₁ + 2 * M₀) * B * ‖ψ.toLp 2 volume‖ + (M₁ + 2 * M₀) * ‖ψ.toLp 2 volume‖ * ε' := by
    dsimp only [φL] at hφ_norm
    have h1 : M₁ * ‖φ.toLp 2 volume‖ + M₀ * ‖(∂_{ej j} φ).toLp 2 volume‖ ≤
        (M₁ + 2 * M₀) * (B + ε') := by nlinarith [hM₀0, hM₁0, hφ_norm, hdφ_norm]
    calc (M₁ * ‖φ.toLp 2 volume‖ + M₀ * ‖(∂_{ej j} φ).toLp 2 volume‖) * ‖ψ.toLp 2 volume‖
        ≤ (M₁ + 2 * M₀) * (B + ε') * ‖ψ.toLp 2 volume‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = (M₁ + 2 * M₀) * B * ‖ψ.toLp 2 volume‖ +
          (M₁ + 2 * M₀) * ‖ψ.toLp 2 volume‖ * ε' := by ring
  have hB2 : (M₁ + 2 * M₀) * B * ‖ψ.toLp 2 volume‖ ≤
      (M₁ + 2 * π * M₀) * B * ‖ψ.toLp 2 volume‖ := by
    have hM2 : M₁ + 2 * M₀ ≤ M₁ + 2 * π * M₀ := by nlinarith
    gcongr
  linarith [htri, hsch, hsch2, herr, hrem_le, hB2]

end ComplexMulH1

end MathlibExt.Analysis.Scattering.ScatBendEFrame3D
