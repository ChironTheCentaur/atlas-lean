/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Krupchyk–Uhlmann rung M1: the integral identity from exterior Cauchy data

For bounded magnetic potentials `A₁, A₂` and electric potentials `q₁, q₂` supported in
`closedBall 0 R`, `R < R'`, and `ExteriorMagDataSubset R R' A₁ q₁ A₂ q₂`
(`BoundedMagneticCalderonStatement3D`), every weak solution `u₁` of `L_{A₁,q₁} u₁ = 0` and every
weak solution `v` of the transposed equation `L_{-A₂,q₂} v = 0` in `ball 0 R'` satisfy
(`magnetic_integral_identity`)

`∑ⱼ ∫ [(A₁ⱼ - A₂ⱼ) (i ∂ⱼu₁ v - i u₁ ∂ⱼv) + (A₂ⱼ² - A₁ⱼ²) u₁ v] + ∫ (q₂ - q₁) u₁ v = 0`.

This is Krupchyk–Uhlmann (arXiv:1206.4727) Prop. 3.2 in bilinear form (`v` solves the transpose
`L_{-A₂,q₂} = L_{A₂,q₂}ᵀ` instead of the adjoint `L_{Ā₂,q̄₂}`, `v ↦ v̄`).

## Route

`w = u₁ - u₂` (with `u₂` from the data) vanishes on the shell, so its weak gradient does too
(`weakGrad_ae_zero_of_ae_zero`), and `w` extended by zero is a global `H¹` function. So is
`χ v` for a cutoff `χ = 1` near `closedBall 0 R`. Mollifications of both are test functions in
`ball 0 R'` and converge in `H¹` (`tendsto_eLpNorm_mollify_sub`, `pd_mollify`); pairing against
`L²` coefficients passes to the limit. The mollifier lemmas are AH97a's (`LpPotentialCalderon3D`,
atlas-lean #1159), copied so this file needs only Mathlib.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Convolution Pointwise

local notation "Lc" => ContinuousLinearMap.lsmul ℝ ℂ

namespace MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D

open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D

/-! ### Young's inequality and mollifiers (from AH85/AH97a, atlas-lean #1071, #1159) -/

theorem lintegral_mul_rpow_le {T : Type*} [MeasurableSpace T] (ν : Measure T) {r : ℝ} (hr : 1 ≤ r)
    {w φ : T → ℝ≥0∞} (hw : AEMeasurable w ν) (hφ : AEMeasurable φ ν) :
    (∫⁻ t, w t * φ t ∂ν) ^ r ≤ (∫⁻ t, w t ∂ν) ^ (r - 1) * ∫⁻ t, w t * φ t ^ r ∂ν := by
  rcases hr.eq_or_lt with rfl | hr1
  · simp
  set q := Real.conjExponent r
  have hpq : r.HolderConjugate q := .conjExponent hr1
  have hr0 : 0 < r := by linarith
  have hq0 : 0 < q := hpq.symm.pos
  have hsplit : ∀ t, w t * φ t = w t ^ (1 / q) * (w t ^ (1 / r) * φ t) := by
    intro t
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
      add_comm, hpq.one_div_add_one_div, div_one, ENNReal.rpow_one]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq.symm
    (f := fun t => w t ^ (1 / q)) (g := fun t => w t ^ (1 / r) * φ t)
    (hw.pow_const _) ((hw.pow_const _).mul (hφ))
  simp only [Pi.mul_apply] at hH
  have e1 : ∀ t, (w t ^ (1 / q)) ^ q = w t := fun t => by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  have e2 : ∀ t, (w t ^ (1 / r) * φ t) ^ r = w t * φ t ^ r := fun t => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne',
      ENNReal.rpow_one]
  simp only [e1, e2, ← hsplit] at hH
  calc (∫⁻ t, w t * φ t ∂ν) ^ r
      ≤ ((∫⁻ t, w t ∂ν) ^ (1 / q) * (∫⁻ t, w t * φ t ^ r ∂ν) ^ (1 / r)) ^ r :=
        ENNReal.rpow_le_rpow hH hr0.le
    _ = (∫⁻ t, w t ∂ν) ^ (r - 1) * ∫⁻ t, w t * φ t ^ r ∂ν := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hr0.ne']
        have hq' : 1 / q = 1 - 1 / r := by
          have h := hpq.one_div_add_one_div; rw [div_one] at h; linarith
        rw [hq', ENNReal.rpow_one]
        congr 2
        field_simp

/-- Young in `ℝ≥0∞` form, measurable data. -/
theorem eLpNorm_lconv_le_of_measurable {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : R3 → ℝ≥0∞}
    (hk : Measurable k) {f : R3 → ℂ} (hf : Measurable f) :
    eLpNorm (fun x => ∫⁻ t, k t * ‖f (x - t)‖ₑ) p volume ≤ (∫⁻ t, k t) * eLpNorm f p volume := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp1).ne'
  set r := p.toReal
  have hr1 : 1 ≤ r := by
    have := ENNReal.toReal_mono hp hp1; simpa using this
  have hr0 : 0 < r := by linarith
  set W := ∫⁻ t, k t
  set X := ∫⁻ x, ‖f x‖ₑ ^ r
  have hmeas : Measurable (fun z : R3 × R3 => ‖f (z.1 - z.2)‖ₑ) :=
    (hf.comp (measurable_fst.sub measurable_snd)).eNorm
  have hgm : AEStronglyMeasurable (fun x => ∫⁻ t, k t * ‖f (x - t)‖ₑ) volume :=
    (((hk.comp measurable_snd).mul hmeas).lintegral_prod_right').aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hgm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf.aestronglyMeasurable]
  have key : ∫⁻ x, ‖∫⁻ t, k t * ‖f (x - t)‖ₑ‖ₑ ^ r ≤ W ^ r * X := by
    calc ∫⁻ x, ‖∫⁻ t, k t * ‖f (x - t)‖ₑ‖ₑ ^ r
        = ∫⁻ x, ((∫⁻ t, k t * ‖f (x - t)‖ₑ) ^ r) := by simp
      _ ≤ ∫⁻ x, W ^ (r - 1) * (∫⁻ t, k t * ‖f (x - t)‖ₑ ^ r) :=
          lintegral_mono fun x => lintegral_mul_rpow_le volume hr1 hk.aemeasurable
            (hmeas.comp (measurable_const.prodMk measurable_id)).aemeasurable
      _ = W ^ (r - 1) * ∫⁻ t, k t * (∫⁻ x, ‖f (x - t)‖ₑ ^ r) := by
          have hG : Measurable (fun z : R3 × R3 => k z.2 * ‖f (z.1 - z.2)‖ₑ ^ r) :=
            (hk.comp measurable_snd).mul (hmeas.pow_const r)
          rw [lintegral_const_mul _ hG.lintegral_prod_right']
          congr 1
          rw [lintegral_lintegral_swap (f := fun x t => k t * ‖f (x - t)‖ₑ ^ r)
            hG.aemeasurable]
          congr 1; ext t
          exact lintegral_const_mul _ ((hf.comp (measurable_id.sub_const t)).eNorm.pow_const r)
      _ = W ^ (r - 1) * (W * X) := by
          congr 1
          rw [← lintegral_mul_const _ hk]
          congr 1; ext t
          congr 1
          exact lintegral_sub_right_eq_self (fun x => ‖f x‖ₑ ^ r) t
      _ = W ^ r * X := by
          rw [← mul_assoc]
          congr 1
          conv_lhs => rhs; rw [← ENNReal.rpow_one W]
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one]
          ring_nf
  calc (∫⁻ x, ‖∫⁻ t, k t * ‖f (x - t)‖ₑ‖ₑ ^ r) ^ (1 / r)
      ≤ (W ^ r * X) ^ (1 / r) := ENNReal.rpow_le_rpow key (by positivity)
    _ = W * X ^ (1 / r) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hr0.ne', ENNReal.rpow_one]

/-- **Young's inequality in `ℝ≥0∞` form** (rung 5b). -/
theorem eLpNorm_lconv_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : R3 → ℝ≥0∞}
    (hk : Measurable k) {f : R3 → ℂ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x => ∫⁻ t, k t * ‖f (x - t)‖ₑ) p volume ≤ (∫⁻ t, k t) * eLpNorm f p volume := by
  have hfm := hf.stronglyMeasurable_mk.measurable
  have heq : (fun x => ∫⁻ t, k t * ‖f (x - t)‖ₑ) = fun x => ∫⁻ t, k t * ‖hf.mk f (x - t)‖ₑ := by
    funext x
    refine lintegral_congr_ae ?_
    have hq : ∀ᵐ t ∂(volume : Measure R3), f (x - t) = hf.mk f (x - t) :=
      (QuasiMeasurePreserving.ae_eq_comp
        ((volume : Measure R3).measurePreserving_sub_left x).quasiMeasurePreserving hf.ae_eq_mk)
    filter_upwards [hq] with t ht
    rw [ht]
  rw [heq, eLpNorm_congr_ae hf.ae_eq_mk]
  exact eLpNorm_lconv_le_of_measurable hp1 hp hk hfm



/-- The bump of outer radius `1/(n+1)`. -/
def bump3 (n : ℕ) : ContDiffBump (0 : R3) :=
  ⟨1 / (2 * (n + 1)), 1 / (n + 1), by positivity, by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith⟩

/-- The mollifier of radius `1/(n+1)`, complex-valued. -/
def moll (n : ℕ) (x : R3) : ℂ := ((bump3 n).normed volume x : ℂ)

theorem contDiff_moll (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (moll n) :=
  Complex.ofRealCLM.contDiff.comp (bump3 n).contDiff_normed

theorem hasCompactSupport_moll (n : ℕ) : HasCompactSupport (moll n) :=
  (bump3 n).hasCompactSupport_normed.comp_left Complex.ofReal_zero

theorem moll_eq_zero (n : ℕ) {x : R3} (hx : 1 / ((n : ℝ) + 1) ≤ ‖x‖) : moll n x = 0 := by
  have : x ∉ Function.support ((bump3 n).normed volume) := by
    rw [(bump3 n).support_normed_eq]; simp [bump3]; rw [one_div] at hx; linarith
  simp [moll, Function.notMem_support.1 this]

/-- Mollification `f ⋆ ρₙ`. -/
def mollify (n : ℕ) (f : R3 → ℂ) : R3 → ℂ := f ⋆[Lc, volume] moll n

theorem mollify_eq_real (n : ℕ) (f : R3 → ℂ) (x : R3) :
    mollify n f x = ((bump3 n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x := by
  rw [mollify, convolution_eq_swap, convolution_def]
  congr 1; funext t
  simp [moll, ContinuousLinearMap.lsmul_apply, Complex.real_smul, mul_comm]

theorem enorm_mollify_le (n : ℕ) (f : R3 → ℂ) (x : R3) :
    ‖mollify n f x‖ₑ ≤ ∫⁻ t, ‖(bump3 n).normed volume t‖ₑ * ‖f (x - t)‖ₑ := by
  rw [mollify_eq_real, convolution_def]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t => ?_)
  rw [ContinuousLinearMap.lsmul_apply, eNorm_smul]

theorem lintegral_enorm_bump (n : ℕ) : ∫⁻ t, ‖(bump3 n).normed volume t‖ₑ = 1 := by
  have h := (bump3 n).integral_normed (μ := volume)
  have h2 := ofReal_integral_eq_lintegral_ofReal ((bump3 n).integrable_normed (μ := volume))
    (Eventually.of_forall (bump3 n).nonneg_normed)
  rw [h] at h2
  simp only [ENNReal.ofReal_one] at h2
  rw [h2]
  congr 1; funext t
  exact (Real.eNorm_of_nonneg ((bump3 n).nonneg_normed t))


theorem continuous_mollify (n : ℕ) {f : R3 → ℂ} (hf : LocallyIntegrable f volume) :
    Continuous (mollify n f) :=
  (hasCompactSupport_moll n).continuous_convolution_right Lc hf (contDiff_moll n).continuous

theorem eLpNorm_mollify_le (n : ℕ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {f : R3 → ℂ}
    (hf : MemLp f p volume) :
    eLpNorm (mollify n f) p volume ≤ eLpNorm f p volume := by
  have h := eLpNorm_lconv_le hp1 hp (k := fun t => ‖(bump3 n).normed volume t‖ₑ)
    ((bump3 n).continuous_normed.measurable.eNorm) hf.aestronglyMeasurable
  rw [lintegral_enorm_bump, one_mul] at h
  have hm : AEStronglyMeasurable (mollify n f) volume :=
    (continuous_mollify n (hf.locallyIntegrable hp1)).aestronglyMeasurable
  refine le_trans (eLpNorm_mono_eNorm hm fun x => ?_) h
  rw [eNorm_eq_self]
  exact enorm_mollify_le n f x

theorem support_moll_subset (n : ℕ) : Function.support (moll n) ⊆ closedBall 0 1 := by
  intro x hx
  by_contra h
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at h
  have h1 : 1 / ((n : ℝ) + 1) ≤ ‖x‖ := by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    linarith
  exact hx (moll_eq_zero n h1)

theorem mollify_eq_zero_of_notMem (n : ℕ) {c : R3 → ℂ} {x : R3}
    (hx : x ∉ tsupport c + closedBall (0 : R3) 1) : mollify n c x = 0 := by
  by_contra h
  have := support_convolution_subset Lc (μ := volume) (f := c) (g := moll n) h
  exact hx (Set.add_subset_add (subset_tsupport c) (support_moll_subset n) this)

theorem tendsto_mollify {c : R3 → ℂ} (hc : Continuous c) (x : R3) :
    Tendsto (fun n => mollify n c x) atTop (𝓝 (c x)) := by
  have hr : Tendsto (fun n => (bump3 n).rOut) atTop (𝓝 0) := by
    simpa [bump3] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have := ContDiffBump.convolution_tendsto_right_of_continuous (G := R3) (E' := ℂ)
    (μ := volume) hr hc x
  simpa only [← mollify_eq_real] using this

theorem tendsto_eLpNorm_mollify_sub_of_continuous {c : R3 → ℂ} (hc : Continuous c)
    (hcs : HasCompactSupport c) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    Tendsto (fun n => eLpNorm (mollify n c - c) p volume) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp1).ne'
  set r := p.toReal with hr
  have hr0 : 0 < r := ENNReal.toReal_pos hp0 hp
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hcs
  set K := tsupport c + closedBall (0 : R3) 1
  have hK : IsCompact K := hcs.isCompact.add (isCompact_closedBall (0 : R3) 1)
  have hloc : LocallyIntegrable c volume := hc.locallyIntegrable
  have hmeas : ∀ n, AEStronglyMeasurable (mollify n c - c) volume := fun n =>
    ((continuous_mollify n hloc).sub hc).aestronglyMeasurable
  simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hmeas _)]
  have hbd : ∀ n x, ‖(mollify n c - c) x‖ₑ ^ r ≤
      K.indicator (fun _ => ENNReal.ofReal (2 * C) ^ r) x := by
    intro n x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      gcongr
      rw [Pi.sub_apply, ← ofReal_norm, ← dist_eq_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mollify_eq_real]
      refine ContDiffBump.dist_normed_convolution_le hc.aestronglyMeasurable fun y _ => ?_
      exact (dist_le_norm_add_norm _ _).trans (by linarith [hC y, hC x])
    · rw [indicator_of_notMem hx, Pi.sub_apply, mollify_eq_zero_of_notMem n hx]
      have : c x = 0 := by
        by_contra h
        exact hx ⟨x, subset_tsupport c h, 0, Metric.mem_closedBall_self zero_le_one, add_zero x⟩
      simp [this, hr0]
  have hlim : Tendsto (fun n => ∫⁻ x, ‖(mollify n c - c) x‖ₑ ^ r) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (μ := volume)
      (F := fun n x => ‖(mollify n c - c) x‖ₑ ^ r) (f := fun _ => 0)
      (K.indicator (fun _ => ENNReal.ofReal (2 * C) ^ r))
      (fun n => (((continuous_mollify n hloc).sub hc).measurable.eNorm.pow_const r))
      (fun n => Eventually.of_forall (hbd n)) ?_ ?_
    · simpa using this
    · rw [lintegral_indicator_const hK.measurableSet]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofReal_ne_top)
        hK.measure_lt_top.ne
    · refine Eventually.of_forall fun x => ?_
      have h1 : Tendsto (fun n => (mollify n c - c) x) atTop (𝓝 0) := by
        have := (tendsto_mollify hc x).sub_const (c x)
        simpa using this
      have h2 := (ENNReal.continuous_rpow_const (y := r)).tendsto 0
      rw [ENNReal.zero_rpow_of_pos hr0] at h2
      exact h2.comp (by simpa using h1.eNorm)
  have h3 := (ENNReal.continuous_rpow_const (y := 1 / r)).tendsto 0
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h3
  exact h3.comp hlim

theorem mollify_sub {f c : R3 → ℂ} (hf : LocallyIntegrable f volume)
    (hc : LocallyIntegrable c volume) (n : ℕ) :
    mollify n f - mollify n c = mollify n (f - c) := by
  funext x
  have h1 := (hasCompactSupport_moll n).convolutionExists_right Lc (hf.sub hc)
    (contDiff_moll n).continuous x
  have h2 := (hasCompactSupport_moll n).convolutionExists_right Lc hc (contDiff_moll n).continuous x
  have := h1.add_distrib h2
  simp only [sub_add_cancel] at this
  simp only [Pi.sub_apply, mollify, this, add_sub_cancel_right]

/-- **Mollifiers converge in `L^p`**, `1 ≤ p < ∞`. -/
theorem tendsto_eLpNorm_mollify_sub {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {f : R3 → ℂ}
    (hf : MemLp f p volume) :
    Tendsto (fun n => eLpNorm (mollify n f - f) p volume) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨η, hη0, hηpos, hηε⟩ := ENNReal.lt_iff_exists_real_btwn.1
    (ENNReal.div_pos hε.ne' (by simp) : (0 : ℝ≥0∞) < ε / 3)
  have hη : 0 < η := ENNReal.ofReal_pos.1 hηpos
  obtain ⟨c, hcs, hcd, hfc⟩ := hf.exist_eLpNorm_sub_le hp hp1 hη
  have hcc : Continuous c := hcd.continuous
  have hcm : MemLp c p volume := hcc.memLp_of_hasCompactSupport hcs
  have hloc := hf.locallyIntegrable hp1
  have hcloc := hcm.locallyIntegrable hp1
  filter_upwards [(ENNReal.tendsto_nhds_zero.1
    (tendsto_eLpNorm_mollify_sub_of_continuous hcc hcs hp1 hp)) _ hηpos] with n hn
  have hsplit : mollify n f - f = mollify n (f - c) + (mollify n c - c) + (c - f) := by
    rw [← mollify_sub hloc hcloc]; abel
  have hfcm : MemLp (f - c) p volume := hf.sub hcm
  rw [hsplit]
  have hm1 : AEStronglyMeasurable (mollify n (f - c)) volume :=
    (continuous_mollify n (hfcm.locallyIntegrable hp1)).aestronglyMeasurable
  calc eLpNorm (mollify n (f - c) + (mollify n c - c) + (c - f)) p volume
      ≤ eLpNorm (mollify n (f - c)) p volume + eLpNorm (mollify n c - c) p volume +
          eLpNorm (c - f) p volume := by
        refine (eLpNorm_add_le hp1).trans ?_
        gcongr
        exact eLpNorm_add_le hp1
    _ ≤ ENNReal.ofReal η + ENNReal.ofReal η + ENNReal.ofReal η := by
        gcongr
        · exact (eLpNorm_mollify_le n hp1 hp hfcm).trans hfc
        · rw [eLpNorm_sub_comm]; exact hfc
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by gcongr
    _ = ε := ENNReal.add_thirds ε

theorem memLp_mollify (n : ℕ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {f : R3 → ℂ}
    (hf : MemLp f p volume) : MemLp (mollify n f) p volume :=
  memLp_iff.2 ((eLpNorm_mollify_le n hp1 hp hf).trans_lt hf)

theorem norm_integral_mul_le {p p' : ℝ≥0∞} [ENNReal.HolderTriple p p' 1] {f a : R3 → ℂ}
    (hf : MemLp f p volume) (ha : MemLp a p' volume) :
    ‖∫ x, f x * a x‖ ≤ (eLpNorm f p volume * eLpNorm a p' volume).toReal := by
  have h1 : eLpNorm (f * a) 1 volume ≤ eLpNorm f p volume * eLpNorm a p' volume :=
    eLpNorm_smul_le_mul_eLpNorm (p := p) (q := p') hf.aestronglyMeasurable
      ha.aestronglyMeasurable
  refine (norm_integral_le_lintegral_norm _).trans ?_
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top ha.eLpNorm_ne_top) ?_
  refine le_trans (le_of_eq ?_) h1
  rw [eLpNorm_one_eq_lintegral_eNorm (hf.aestronglyMeasurable.mul ha.aestronglyMeasurable)]
  simp [ofReal_norm]

theorem integrable_mul_of_memLp {p p' : ℝ≥0∞} [ENNReal.HolderTriple p p' 1] {f a : R3 → ℂ}
    (hf : MemLp f p volume) (ha : MemLp a p' volume) :
    Integrable (fun x => f x * a x) volume :=
  memLp_one_iff_integrable.1 (hf.mul ha)

/-- `∫ (ρₙ ⋆ b) a → ∫ b a` for `b ∈ L^p`, `a ∈ L^{p'}`. -/
theorem tendsto_integral_mollify_mul {p p' : ℝ≥0∞} [ENNReal.HolderTriple p p' 1] (hp1 : 1 ≤ p)
    (hp : p ≠ ⊤) {b a : R3 → ℂ} (hb : MemLp b p volume) (ha : MemLp a p' volume) :
    Tendsto (fun n => ∫ x, mollify n b x * a x) atTop (𝓝 (∫ x, b x * a x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n => (eLpNorm (mollify n b - b) p volume * eLpNorm a p' volume).toReal)
      atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.mul_const (tendsto_eLpNorm_mollify_sub hp1 hp hb)
      (Or.inr ha.eLpNorm_ne_top)
    rw [zero_mul] at h
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
  have hm := memLp_mollify n hp1 hp hb
  rw [← integral_sub (integrable_mul_of_memLp hm ha) (integrable_mul_of_memLp hb ha)]
  have := norm_integral_mul_le (hm.sub hb) ha
  simpa [sub_mul] using this


/-! ### `L²` bookkeeping -/

theorem holder22 : ENNReal.HolderTriple 2 2 1 := inferInstance

theorem memLp_top_mul_two {a b : R3 → ℂ} (ha : MemLp a ⊤ volume) (hb : MemLp b 2 volume) :
    MemLp (fun x => a x * b x) 2 volume := by
  exact ha.mul (r := 2) hb

theorem memLp_indicator_ball {R' : ℝ} {u : R3 → ℂ} (hu : MemLp u 2 (volume.restrict (ball 0 R'))) :
    MemLp ((ball (0 : R3) R').indicator u) 2 volume :=
  (memLp_indicator_iff_restrict
    (measurableSet_ball (x := (0 : R3)) (ε := R')).nullMeasurableSet).2 hu

/-- `a ∈ L²(ball)`, `b ∈ L²(ℝ³)` vanishing off the ball: `a b` is integrable. -/
theorem integrable_ball_mul {R' : ℝ} {a b : R3 → ℂ} (ha : MemLp a 2 (volume.restrict (ball 0 R')))
    (hb : MemLp b 2 volume) (hb0 : ∀ x ∉ ball (0 : R3) R', b x = 0) :
    Integrable (fun x => a x * b x) volume := by
  have h : (fun x => a x * b x) = fun x => (ball (0 : R3) R').indicator a x * b x := by
    funext x; by_cases hx : x ∈ ball (0 : R3) R'
    · simp [hx]
    · simp [hx, hb0 x hx]
  rw [h]; exact integrable_mul_of_memLp (memLp_indicator_ball ha) hb

/-- `∫ c sₙ → ∫ c s` when `sₙ → s` in `L²` and `c ∈ L²`. -/
theorem tendsto_integral_mul_of_tendsto {c s : R3 → ℂ} {S : ℕ → R3 → ℂ} (hc : MemLp c 2 volume)
    (hs : MemLp s 2 volume) (hS : ∀ n, MemLp (S n) 2 volume)
    (hlim : Tendsto (fun n => eLpNorm (S n - s) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, c x * S n x) atTop (𝓝 (∫ x, c x * s x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hl : Tendsto (fun n => (eLpNorm c 2 volume * eLpNorm (S n - s) 2 volume).toReal)
      atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul hlim (Or.inr hc.eLpNorm_ne_top)
    rw [mul_zero] at h
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hl
  rw [← integral_sub (integrable_mul_of_memLp hc (hS n)) (integrable_mul_of_memLp hc hs)]
  have := norm_integral_mul_le hc ((hS n).sub hs)
  simpa [mul_sub] using this

/-! ### Mollifying an `H¹` function -/

theorem contDiff_mollify (n : ℕ) {f : R3 → ℂ} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify n f) :=
  (hasCompactSupport_moll n).contDiff_convolution_right Lc hf (contDiff_moll n)

/-- Mollifying a function that vanishes a.e. off `closedBall 0 r` gives zero off
`closedBall 0 (r + 1/(n+1))`. -/
theorem mollify_eq_zero_of_ae {f : R3 → ℂ} {r : ℝ}
    (hf : ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) r → f x = 0) (n : ℕ) {x : R3}
    (hx : r + 1 / ((n : ℝ) + 1) < ‖x‖) : mollify n f x = 0 := by
  rw [mollify_eq_real, convolution_def]
  have hq : ∀ᵐ t ∂(volume : Measure R3), x - t ∉ closedBall (0 : R3) r → f (x - t) = 0 :=
    ((volume : Measure R3).measurePreserving_sub_left x).quasiMeasurePreserving.ae hf
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hq] with t ht
  by_cases h0 : (bump3 n).normed volume t = 0
  · simp [h0]
  · have htm : t ∈ Function.support ((bump3 n).normed volume) := h0
    rw [(bump3 n).support_normed_eq] at htm
    simp only [mem_ball, dist_zero_right, bump3] at htm
    have hxt : x - t ∉ closedBall (0 : R3) r := by
      simp only [mem_closedBall, dist_zero_right, not_le]
      have := norm_sub_norm_le x t
      linarith
    simp [ht hxt]

theorem tsupport_mollify_subset {f : R3 → ℂ} {r : ℝ}
    (hf : ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) r → f x = 0) (n : ℕ) :
    tsupport (mollify n f) ⊆ closedBall (0 : R3) (r + 1 / ((n : ℝ) + 1)) := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  by_contra h
  simp only [mem_closedBall, dist_zero_right, not_le] at h
  exact hx (mollify_eq_zero_of_ae hf n h)

theorem hasCompactSupport_mollify {f : R3 → ℂ} {r : ℝ}
    (hf : ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) r → f x = 0) (n : ℕ) :
    HasCompactSupport (mollify n f) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_mollify_subset hf n)

/-- Mollifications are test functions in `ball 0 R'` once `r + 1/(n+1) < R'`. -/
theorem isTestIn_mollify {f : R3 → ℂ} {r R' : ℝ} (hloc : LocallyIntegrable f volume)
    (hf : ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) r → f x = 0) {n : ℕ}
    (hn : r + 1 / ((n : ℝ) + 1) < R') : IsTestIn R' (mollify n f) :=
  ⟨contDiff_mollify n hloc, hasCompactSupport_mollify hf n,
    (tsupport_mollify_subset hf n).trans (closedBall_subset_ball hn)⟩

theorem eventually_lt_radius {r R' : ℝ} (h : r < R') :
    ∀ᶠ n : ℕ in atTop, r + 1 / ((n : ℝ) + 1) < R' := by
  have ht : Tendsto (fun n : ℕ => r + 1 / ((n : ℝ) + 1)) atTop (𝓝 (r + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at ht
  exact ht.eventually (gt_mem_nhds h)

/-- `f ∈ H¹(ℝ³)` with weak gradient `g` (tested against all compactly supported smooth `φ`). -/
def IsGlobalH1 (f : R3 → ℂ) (g : Fin 3 → R3 → ℂ) : Prop :=
  MemLp f 2 volume ∧ (∀ j, MemLp (g j) 2 volume) ∧
  ∀ φ, IsTest φ → ∀ j, ∫ x, f x * pd j φ x = -∫ x, g j x * φ x

theorem pd_comp_sub {ρ : R3 → ℂ} (hρ : ContDiff ℝ 1 ρ) (x : R3) (j : Fin 3) (t : R3) :
    pd j (fun s => ρ (x - s)) t = -pd j ρ (x - t) := by
  have hd : HasFDerivAt ρ (fderiv ℝ ρ (x - t)) (x - t) :=
    ((hρ.differentiable (by simp)) (x - t)).hasFDerivAt
  have h2 : HasFDerivAt (fun s : R3 => x - s) (-ContinuousLinearMap.id ℝ R3) t :=
    (hasFDerivAt_id t).const_sub x
  have h3 : HasFDerivAt (fun s => ρ (x - s)) ((fderiv ℝ ρ (x - t)).comp
      (-ContinuousLinearMap.id ℝ R3)) t := hd.comp t h2
  simp [pd, h3.fderiv]

theorem isTest_moll_sub (n : ℕ) (x : R3) : IsTest (fun s => moll n (x - s)) := by
  refine ⟨(contDiff_moll n).comp (contDiff_const.sub contDiff_id), ?_⟩
  have h : HasCompactSupport (fun s => moll n (s + x)) := by
    have := (hasCompactSupport_moll n).comp_homeomorph (Homeomorph.addRight x)
    simpa [Function.comp_def] using this
  have h2 := h.comp_homeomorph (Homeomorph.neg R3)
  have e : (fun s => moll n (x - s)) = (fun s => moll n (s + x)) ∘ (Homeomorph.neg R3) := by
    funext s; simp [sub_eq_add_neg, add_comm]
  rw [e]; exact h2

/-- Derivatives of mollifications: `∂ⱼ (ρₙ ⋆ f) = ρₙ ⋆ gⱼ`. -/
theorem pd_mollify {f : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hf : IsGlobalH1 f g) (n : ℕ) (j : Fin 3) :
    pd j (mollify n f) = mollify n (g j) := by
  funext x
  have hloc : LocallyIntegrable f volume := hf.1.locallyIntegrable (by norm_num)
  have hD := (hasCompactSupport_moll n).hasFDerivAt_convolution_right Lc hloc
    ((contDiff_moll n).of_le (by exact_mod_cast le_top)) x
  have hex := ((hasCompactSupport_moll n).fderiv (𝕜 := ℝ)).convolutionExists_right
    (ContinuousLinearMap.precompR R3 Lc) hloc ((contDiff_moll n).continuous_fderiv (by simp)) x
  have h1 : pd j (mollify n f) x = ∫ t, f t * pd j (moll n) (x - t) := by
    simp only [pd, mollify, hD.fderiv, convolution_def]
    rw [ContinuousLinearMap.integral_apply hex]
    rfl
  have h2 : ∫ t, f t * pd j (moll n) (x - t) = -∫ t, f t * pd j (fun s => moll n (x - s)) t := by
    rw [← integral_neg]
    congr 1; funext t
    rw [pd_comp_sub ((contDiff_moll n).of_le (by exact_mod_cast le_top)) x j t]
    ring
  rw [h1, h2, hf.2.2 _ (isTest_moll_sub n x) j, neg_neg]
  simp only [mollify, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

theorem tendsto_mollify_H1 {f : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hf : IsGlobalH1 f g) :
    Tendsto (fun n => eLpNorm (mollify n f - f) 2 volume) atTop (𝓝 0) ∧
    ∀ j, Tendsto (fun n => eLpNorm (pd j (mollify n f) - g j) 2 volume) atTop (𝓝 0) := by
  refine ⟨tendsto_eLpNorm_mollify_sub (by norm_num) (by norm_num) hf.1, fun j => ?_⟩
  simp_rw [pd_mollify hf]
  exact tendsto_eLpNorm_mollify_sub (by norm_num) (by norm_num) (hf.2.1 j)

/-! ### The weak gradient vanishes where the function does -/

theorem pd_eq_zero_of_notMem_tsupport {φ : R3 → ℂ} {x : R3} (hx : x ∉ tsupport φ) (j : Fin 3) :
    pd j φ x = 0 := by
  have : fderiv ℝ φ x = 0 := by
    by_contra h
    exact hx (support_fderiv_subset ℝ h)
  simp [pd, this]

theorem integral_mul_pd_eq_zero {u φ : R3 → ℂ} {U : Set R3}
    (hu : ∀ᵐ x ∂volume, x ∈ U → u x = 0) (hφ : tsupport φ ⊆ U) (j : Fin 3) :
    ∫ x, u x * pd j φ x = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hu] with x hx
  by_cases hxU : x ∈ U
  · simp [hx hxU]
  · have : x ∉ tsupport φ := fun h => hxU (hφ h)
    simp [pd_eq_zero_of_notMem_tsupport this j]

/-- If `u ∈ H¹(ball 0 R')` vanishes a.e. on an open `U ⊆ ball 0 R'`, so does its weak gradient. -/
theorem weakGrad_ae_zero_of_ae_zero {R' : ℝ} {u : R3 → ℂ} {G : Fin 3 → R3 → ℂ}
    (hG : HasWeakGradIn R' u G) {U : Set R3} (hU : IsOpen U) (hUB : U ⊆ ball (0 : R3) R')
    (hu : ∀ᵐ x ∂volume, x ∈ U → u x = 0) (j : Fin 3) :
    ∀ᵐ x ∂volume, x ∈ U → G j x = 0 := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : R3) R')) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hint : IntegrableOn (G j) (ball (0 : R3) R') volume :=
    (hG.2.1 j).integrable (by norm_num)
  refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hint.mono_set hUB).locallyIntegrableOn) fun g hg hgc hgU => ?_
  set φ : R3 → ℂ := fun x => (g x : ℂ)
  have hφs : tsupport φ ⊆ U := by
    refine (closure_mono fun x hx => ?_).trans hgU
    simpa [φ] using hx
  have hφ : IsTestIn R' φ :=
    ⟨Complex.ofRealCLM.contDiff.comp hg, hgc.comp_left Complex.ofReal_zero, hφs.trans hUB⟩
  have h := hG.2.2 φ hφ j
  rw [integral_mul_pd_eq_zero hu hφs j, zero_eq_neg] at h
  rw [← h]
  congr 1; funext x
  simp [φ, Complex.real_smul, mul_comm]

/-! ### A cutoff equal to `1` near `closedBall 0 r` -/

/-- `χ = 1` on `closedBall 0 r₁`, `tsupport χ = closedBall 0 r₂`. -/
def cutoff {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h12 : r₁ < r₂) : R3 → ℂ :=
  fun x => ((⟨r₁, r₂, h0, h12⟩ : ContDiffBump (0 : R3)) x : ℂ)

section Cutoff

variable {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h12 : r₁ < r₂)

theorem contDiff_cutoff : ContDiff ℝ (⊤ : ℕ∞) (cutoff h0 h12) :=
  Complex.ofRealCLM.contDiff.comp (ContDiffBump.contDiff _)

theorem cutoff_eq_one {x : R3} (hx : x ∈ closedBall (0 : R3) r₁) : cutoff h0 h12 x = 1 := by
  simp only [cutoff]
  rw [ContDiffBump.one_of_mem_closedBall (f := (⟨r₁, r₂, h0, h12⟩ : ContDiffBump (0 : R3)))
    (by simpa using hx)]
  simp

theorem tsupport_cutoff : tsupport (cutoff h0 h12) ⊆ closedBall (0 : R3) r₂ := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  have hx' : (⟨r₁, r₂, h0, h12⟩ : ContDiffBump (0 : R3)) x ≠ 0 := by
    intro h; exact hx (by simp [cutoff, h])
  have := (⟨r₁, r₂, h0, h12⟩ : ContDiffBump (0 : R3)).support_eq ▸ (Function.mem_support.2 hx')
  exact ball_subset_closedBall this

theorem hasCompactSupport_cutoff : HasCompactSupport (cutoff h0 h12) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (tsupport_cutoff h0 h12)

theorem cutoff_eq_zero {x : R3} (hx : x ∉ closedBall (0 : R3) r₂) : cutoff h0 h12 x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_cutoff h0 h12 h)

theorem pd_cutoff_eq_zero {x : R3} (hx : x ∈ ball (0 : R3) r₁) (j : Fin 3) :
    pd j (cutoff h0 h12) x = 0 := by
  have h : cutoff h0 h12 =ᶠ[𝓝 x] fun _ => (1 : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact cutoff_eq_one h0 h12 (ball_subset_closedBall hy)
  simp [pd, h.fderiv_eq]

theorem norm_cutoff_le (x : R3) : ‖cutoff h0 h12 x‖ ≤ 1 := by
  have h1 := (⟨r₁, r₂, h0, h12⟩ : ContDiffBump (0 : R3)).le_one (x := x)
  have h2 := (⟨r₁, r₂, h0, h12⟩ : ContDiffBump (0 : R3)).nonneg (x := x)
  simp only [cutoff, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg h2]; exact h1

end Cutoff

/-! ### Cutting off an `H¹(ball)` function -/

theorem memLp_top_of_test {φ : R3 → ℂ} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    MemLp φ ⊤ volume :=
  hc.memLp_of_hasCompactSupport hs

theorem memLp_two_of_test {φ : R3 → ℂ} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    MemLp φ 2 volume :=
  hc.memLp_of_hasCompactSupport hs

/-- `a ∈ L²(ball 0 R')` times a continuous `b` with compact support inside the ball is in `L²`. -/
theorem memLp_ball_mul {R' : ℝ} {a b : R3 → ℂ} (ha : MemLp a 2 (volume.restrict (ball 0 R')))
    (hbc : Continuous b) (hbs : HasCompactSupport b) (hb0 : ∀ x ∉ ball (0 : R3) R', b x = 0) :
    MemLp (fun x => b x * a x) 2 volume := by
  have h : (fun x => b x * a x) = fun x => b x * (ball (0 : R3) R').indicator a x := by
    funext x; by_cases hx : x ∈ ball (0 : R3) R'
    · simp [hx]
    · simp [hx, hb0 x hx]
  rw [h]; exact memLp_top_mul_two (memLp_top_of_test hbc hbs) (memLp_indicator_ball ha)

theorem integrable_ball_mul_test {R' : ℝ} {a b : R3 → ℂ}
    (ha : MemLp a 2 (volume.restrict (ball 0 R'))) (hbc : Continuous b) (hbs : HasCompactSupport b)
    (hb0 : ∀ x ∉ ball (0 : R3) R', b x = 0) : Integrable (fun x => a x * b x) volume :=
  integrable_ball_mul ha (memLp_two_of_test hbc hbs) hb0

theorem continuous_pd {φ : R3 → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (j : Fin 3) :
    Continuous (pd j φ) :=
  (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

theorem hasCompactSupport_pd {φ : R3 → ℂ} (hφ : HasCompactSupport φ) (j : Fin 3) :
    HasCompactSupport (pd j φ) :=
  (hφ.fderiv (𝕜 := ℝ)).mono fun x hx h => hx (by simp [pd, h])

theorem pd_mul {a b : R3 → ℂ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (j : Fin 3) (x : R3) :
    pd j (fun y => a y * b y) x = a x * pd j b x + pd j a x * b x := by
  have hda := (ha.differentiable (by simp)) x
  have hdb := (hb.differentiable (by simp)) x
  have h : fderiv ℝ (fun y => a y * b y) x = a x • fderiv ℝ b x + b x • fderiv ℝ a x :=
    (hda.hasFDerivAt.mul hdb.hasFDerivAt).fderiv
  rw [pd, h]
  simp only [add_apply, smul_apply, smul_eq_mul, pd]
  ring

section CutoffMul

variable {r₁ r₂ R' : ℝ} (h0 : 0 < r₁) (h12 : r₁ < r₂) (h2R : r₂ < R')
include h2R

theorem cutoff_eq_zero_off {x : R3} (hx : x ∉ ball (0 : R3) R') : cutoff h0 h12 x = 0 :=
  cutoff_eq_zero h0 h12 fun h => hx (closedBall_subset_ball h2R h)

theorem pd_cutoff_eq_zero_off {x : R3} (hx : x ∉ ball (0 : R3) R') (j : Fin 3) :
    pd j (cutoff h0 h12) x = 0 :=
  pd_eq_zero_of_notMem_tsupport
    (fun h => hx (closedBall_subset_ball h2R (tsupport_cutoff h0 h12 h))) j

theorem isTestIn_cutoff_mul {φ : R3 → ℂ} (hφ : IsTest φ) :
    IsTestIn R' (fun x => cutoff h0 h12 x * φ x) := by
  refine ⟨(contDiff_cutoff h0 h12).mul hφ.1, (hasCompactSupport_cutoff h0 h12).mul_right, ?_⟩
  refine (tsupport_mul_subset_left).trans ?_
  exact (tsupport_cutoff h0 h12).trans (closedBall_subset_ball h2R)

/-- `χ v ∈ H¹(ℝ³)` with gradient `χ ∇v + (∇χ) v`. -/
theorem isGlobalH1_cutoff_mul {v : R3 → ℂ} {H : Fin 3 → R3 → ℂ} (hv : HasWeakGradIn R' v H) :
    IsGlobalH1 (fun x => cutoff h0 h12 x * v x)
      (fun j x => cutoff h0 h12 x * H j x + pd j (cutoff h0 h12) x * v x) := by
  have hχc := (contDiff_cutoff h0 h12).continuous
  have hχs := hasCompactSupport_cutoff h0 h12
  have hχ0 := fun x (hx : x ∉ ball (0 : R3) R') => cutoff_eq_zero_off h0 h12 h2R hx
  have hdc := fun j => continuous_pd (contDiff_cutoff h0 h12) j
  have hds := fun j => hasCompactSupport_pd hχs j
  have hd0 := fun j x (hx : x ∉ ball (0 : R3) R') => pd_cutoff_eq_zero_off h0 h12 h2R hx j
  refine ⟨memLp_ball_mul hv.1 hχc hχs hχ0, fun j =>
    (memLp_ball_mul (hv.2.1 j) hχc hχs hχ0).add
      (memLp_ball_mul hv.1 (hdc j) (hds j) (hd0 j)), fun φ hφ j => ?_⟩
  have hψ := isTestIn_cutoff_mul h0 h12 h2R hφ
  have hw0 := hv.2.2 _ hψ j
  have hw : ∫ x, v x * (cutoff h0 h12 x * pd j φ x + pd j (cutoff h0 h12) x * φ x) =
      -∫ x, H j x * (cutoff h0 h12 x * φ x) := by
    rw [← hw0]; congr 1; funext x; rw [pd_mul (contDiff_cutoff h0 h12) hφ.1]
  have hφc := hφ.1.continuous
  have hpφc := continuous_pd hφ.1 j
  have hpφs := hasCompactSupport_pd hφ.2 j
  -- split `∫ v (χ ∂φ + ∂χ φ)`
  have i1 : Integrable (fun x => v x * (cutoff h0 h12 x * pd j φ x)) volume :=
    integrable_ball_mul_test hv.1 (hχc.mul hpφc) hχs.mul_right
      (fun x hx => by simp [hχ0 x hx])
  have i2 : Integrable (fun x => v x * (pd j (cutoff h0 h12) x * φ x)) volume :=
    integrable_ball_mul_test hv.1 ((hdc j).mul hφc) (hds j).mul_right
      (fun x hx => by simp [hd0 j x hx])
  have i3 : Integrable (fun x => H j x * (cutoff h0 h12 x * φ x)) volume :=
    integrable_ball_mul_test (hv.2.1 j) (hχc.mul hφc) hχs.mul_right
      (fun x hx => by simp [hχ0 x hx])
  have e1 : ∫ x, v x * (cutoff h0 h12 x * pd j φ x + pd j (cutoff h0 h12) x * φ x) =
      (∫ x, v x * (cutoff h0 h12 x * pd j φ x)) + ∫ x, v x * (pd j (cutoff h0 h12) x * φ x) := by
    have e : (fun x => v x * (cutoff h0 h12 x * pd j φ x + pd j (cutoff h0 h12) x * φ x)) =
        fun x => v x * (cutoff h0 h12 x * pd j φ x) + v x * (pd j (cutoff h0 h12) x * φ x) :=
      funext fun x => by ring
    rw [e]; exact integral_add i1 i2
  rw [e1] at hw
  have e2 : ∫ x, (cutoff h0 h12 x * H j x + pd j (cutoff h0 h12) x * v x) * φ x =
      (∫ x, H j x * (cutoff h0 h12 x * φ x)) + ∫ x, v x * (pd j (cutoff h0 h12) x * φ x) := by
    have e : (fun x => (cutoff h0 h12 x * H j x + pd j (cutoff h0 h12) x * v x) * φ x) =
        fun x => H j x * (cutoff h0 h12 x * φ x) + v x * (pd j (cutoff h0 h12) x * φ x) :=
      funext fun x => by ring
    rw [e]; exact integral_add i3 i2
  have e3 : ∫ x, cutoff h0 h12 x * v x * pd j φ x = ∫ x, v x * (cutoff h0 h12 x * pd j φ x) := by
    congr 1; funext x; ring
  rw [e2, e3]
  linear_combination hw

end CutoffMul

/-! ### The weak magnetic form -/

/-- `B_{A,q}((u, G), (ψ, K)) = ∑ⱼ ∫ (-i Gⱼ + Aⱼ u)(i Kⱼ + Aⱼ ψ) + ∫ q u ψ`; `IsMagSol` asks
`B_{A,q}((u, G), (φ, ∇φ)) = 0` for every test `φ`. -/
def magForm (A : Fin 3 → R3 → ℂ) (q u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (ψ : R3 → ℂ)
    (K : Fin 3 → R3 → ℂ) : ℂ :=
  (∑ j, ∫ x, (-Complex.I * G j x + A j x * u x) * (Complex.I * K j x + A j x * ψ x)) +
    ∫ x, q x * u x * ψ x

/-- The form is symmetric under `(A, u, ψ) ↦ (-A, ψ, u)`: `L_{A,q}ᵀ = L_{-A,q}`. -/
theorem magForm_swap (A : Fin 3 → R3 → ℂ) (q u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (ψ : R3 → ℂ)
    (K : Fin 3 → R3 → ℂ) : magForm A q u G ψ K = magForm (-A) q ψ K u G := by
  unfold magForm
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; funext x
    simp only [Pi.neg_apply]
    ring
  · congr 1; funext x; ring

/-- The `(ψ, K)` slot is continuous for `L²` convergence when `A, q ∈ L^∞` and `u, G ∈ L²`. -/
theorem tendsto_magForm {A : Fin 3 → R3 → ℂ} {q u : R3 → ℂ} {G : Fin 3 → R3 → ℂ}
    (hA : ∀ j, MemLp (A j) ⊤ volume) (hq : MemLp q ⊤ volume) (hu : MemLp u 2 volume)
    (hG : ∀ j, MemLp (G j) 2 volume) {ψ : R3 → ℂ} {K : Fin 3 → R3 → ℂ} {Ψ : ℕ → R3 → ℂ}
    {KK : ℕ → Fin 3 → R3 → ℂ} (hψ : MemLp ψ 2 volume) (hK : ∀ j, MemLp (K j) 2 volume)
    (hΨ : ∀ n, MemLp (Ψ n) 2 volume) (hKK : ∀ n j, MemLp (KK n j) 2 volume)
    (hΨl : Tendsto (fun n => eLpNorm (Ψ n - ψ) 2 volume) atTop (𝓝 0))
    (hKl : ∀ j, Tendsto (fun n => eLpNorm (KK n j - K j) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => magForm A q u G (Ψ n) (KK n)) atTop (𝓝 (magForm A q u G ψ K)) := by
  set c : Fin 3 → R3 → ℂ := fun j x => -Complex.I * G j x + A j x * u x
  have hc : ∀ j, MemLp (c j) 2 volume := fun j =>
    ((hG j).const_mul (-Complex.I)).add (memLp_top_mul_two (hA j) hu)
  have hc1 : ∀ j, MemLp (fun x => c j x * Complex.I) 2 volume := fun j => (hc j).mul_const _
  have hc2 : ∀ j, MemLp (fun x => c j x * A j x) 2 volume := fun j => by
    have := memLp_top_mul_two (hA j) (hc j); simpa [mul_comm] using this
  have hc3 : MemLp (fun x => q x * u x) 2 volume := memLp_top_mul_two hq hu
  have expand : ∀ (ψ : R3 → ℂ) (K : Fin 3 → R3 → ℂ), MemLp ψ 2 volume →
      (∀ j, MemLp (K j) 2 volume) → magForm A q u G ψ K =
        (∑ j, ((∫ x, (c j x * Complex.I) * K j x) + ∫ x, (c j x * A j x) * ψ x)) +
          ∫ x, (q x * u x) * ψ x := by
    intro ψ K hψ hK
    unfold magForm
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_add (integrable_mul_of_memLp (hc1 j) (hK j))
      (integrable_mul_of_memLp (hc2 j) hψ)]
    congr 1; funext x; simp only [c]; ring
  rw [expand ψ K hψ hK]
  simp_rw [expand _ _ (hΨ _) (hKK _)]
  refine Tendsto.add (tendsto_finsetSum _ fun j _ => Tendsto.add
    (tendsto_integral_mul_of_tendsto (hc1 j) (hK j) (fun n => hKK n j) (hKl j))
    (tendsto_integral_mul_of_tendsto (hc2 j) hψ hΨ hΨl))
    (tendsto_integral_mul_of_tendsto hc3 hψ hΨ hΨl)

theorem magForm_congr_ae {A : Fin 3 → R3 → ℂ} {q u u' : R3 → ℂ} {G G' : Fin 3 → R3 → ℂ}
    {ψ : R3 → ℂ} {K : Fin 3 → R3 → ℂ} {S : Set R3}
    (hS : ∀ᵐ x ∂volume, x ∈ S → u x = u' x ∧ ∀ j, G j x = G' j x)
    (hψ : ∀ᵐ x ∂volume, x ∉ S → ψ x = 0) (hK : ∀ j, ∀ᵐ x ∂volume, x ∉ S → K j x = 0) :
    magForm A q u G ψ K = magForm A q u' G' ψ K := by
  have hK' := ae_all_iff.2 hK
  unfold magForm
  congr 1
  · refine Finset.sum_congr rfl fun j _ => integral_congr_ae ?_
    filter_upwards [hS, hψ, hK'] with x hx hx2 hx3
    by_cases hxS : x ∈ S
    · obtain ⟨h1, h2⟩ := hx hxS; simp [h1, h2 j]
    · simp [hx2 hxS, hx3 j hxS]
  · refine integral_congr_ae ?_
    filter_upwards [hS, hψ] with x hx hx2
    by_cases hxS : x ∈ S
    · simp [(hx hxS).1]
    · simp [hx2 hxS]

theorem magForm_congr_ae_right {A : Fin 3 → R3 → ℂ} {q u : R3 → ℂ} {G : Fin 3 → R3 → ℂ}
    {ψ ψ' : R3 → ℂ} {K K' : Fin 3 → R3 → ℂ} {S : Set R3}
    (hS : ∀ᵐ x ∂volume, x ∈ S → ψ x = ψ' x ∧ ∀ j, K j x = K' j x)
    (hu : ∀ᵐ x ∂volume, x ∉ S → u x = 0) (hG : ∀ j, ∀ᵐ x ∂volume, x ∉ S → G j x = 0) :
    magForm A q u G ψ K = magForm A q u G ψ' K' := by
  rw [magForm_swap, magForm_swap A q u G ψ' K']
  exact magForm_congr_ae hS hu hG

theorem magForm_sub_left {A : Fin 3 → R3 → ℂ} {q u₁ u₂ : R3 → ℂ} {G₁ G₂ : Fin 3 → R3 → ℂ}
    (hA : ∀ j, MemLp (A j) ⊤ volume) (hq : MemLp q ⊤ volume) (hu₁ : MemLp u₁ 2 volume)
    (hu₂ : MemLp u₂ 2 volume) (hG₁ : ∀ j, MemLp (G₁ j) 2 volume)
    (hG₂ : ∀ j, MemLp (G₂ j) 2 volume) {ψ : R3 → ℂ} {K : Fin 3 → R3 → ℂ}
    (hψ : MemLp ψ 2 volume) (hK : ∀ j, MemLp (K j) 2 volume) :
    magForm A q (u₁ - u₂) (G₁ - G₂) ψ K = magForm A q u₁ G₁ ψ K - magForm A q u₂ G₂ ψ K := by
  have hc : ∀ (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ), MemLp u 2 volume → (∀ j, MemLp (G j) 2 volume) →
      ∀ j, MemLp (fun x => -Complex.I * G j x + A j x * u x) 2 volume := fun u G hu hG j =>
    ((hG j).const_mul (-Complex.I)).add (memLp_top_mul_two (hA j) hu)
  have hd : ∀ j, MemLp (fun x => Complex.I * K j x + A j x * ψ x) 2 volume := fun j =>
    ((hK j).const_mul Complex.I).add (memLp_top_mul_two (hA j) hψ)
  have hqu : ∀ u : R3 → ℂ, MemLp u 2 volume → Integrable (fun x => q x * u x * ψ x) volume :=
    fun u hu => integrable_mul_of_memLp (memLp_top_mul_two hq hu) hψ
  unfold magForm
  rw [show ∀ a b c d : ℂ, a + b - (c + d) = (a - c) + (b - d) from fun _ _ _ _ => by ring,
    ← Finset.sum_sub_distrib, ← integral_sub (hqu u₁ hu₁) (hqu u₂ hu₂)]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_sub (integrable_mul_of_memLp (hc u₁ G₁ hu₁ hG₁ j) (hd j))
      (integrable_mul_of_memLp (hc u₂ G₂ hu₂ hG₂ j) (hd j))]
    congr 1; funext x; simp only [Pi.sub_apply]; ring
  · congr 1; funext x; simp only [Pi.sub_apply]; ring

theorem HasWeakGradIn.sub {R' : ℝ} {u₁ u₂ : R3 → ℂ} {G₁ G₂ : Fin 3 → R3 → ℂ}
    (h₁ : HasWeakGradIn R' u₁ G₁) (h₂ : HasWeakGradIn R' u₂ G₂) :
    HasWeakGradIn R' (u₁ - u₂) (G₁ - G₂) := by
  refine ⟨h₁.1.sub h₂.1, fun j => (h₁.2.1 j).sub (h₂.2.1 j), fun φ hφ j => ?_⟩
  have hb0 : ∀ x ∉ ball (0 : R3) R', φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hφ.2.2 h)
  have hp0 : ∀ x ∉ ball (0 : R3) R', pd j φ x = 0 := fun x hx =>
    pd_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h)) j
  have hpc := continuous_pd hφ.1 j
  have hps := hasCompactSupport_pd hφ.2.1 j
  have hc := hφ.1.continuous
  have e1 : ∫ x, (u₁ - u₂) x * pd j φ x = (∫ x, u₁ x * pd j φ x) - ∫ x, u₂ x * pd j φ x := by
    rw [← integral_sub (integrable_ball_mul_test h₁.1 hpc hps hp0)
      (integrable_ball_mul_test h₂.1 hpc hps hp0)]
    congr 1; funext x; simp only [Pi.sub_apply]; ring
  have e2 : ∫ x, (G₁ - G₂) j x * φ x = (∫ x, G₁ j x * φ x) - ∫ x, G₂ j x * φ x := by
    rw [← integral_sub (integrable_ball_mul_test (h₁.2.1 j) hc hφ.2.1 hb0)
      (integrable_ball_mul_test (h₂.2.1 j) hc hφ.2.1 hb0)]
    congr 1; funext x; simp only [Pi.sub_apply]; ring
  rw [e1, e2, h₁.2.2 φ hφ j, h₂.2.2 φ hφ j]; ring

theorem IsGlobalH1.congr_ae {f f' : R3 → ℂ} {g g' : Fin 3 → R3 → ℂ} (h : IsGlobalH1 f g)
    (hf : f =ᵐ[volume] f') (hg : ∀ j, g j =ᵐ[volume] g' j) : IsGlobalH1 f' g' := by
  refine ⟨h.1.ae_eq hf, fun j => (h.2.1 j).ae_eq (hg j), fun φ hφ j => ?_⟩
  have e1 : ∫ x, f' x * pd j φ x = ∫ x, f x * pd j φ x :=
    integral_congr_ae (by filter_upwards [hf] with x hx; rw [hx])
  have e2 : ∫ x, g' j x * φ x = ∫ x, g j x * φ x :=
    integral_congr_ae (by filter_upwards [hg j] with x hx; rw [hx])
  rw [e1, e2]; exact h.2.2 φ hφ j

theorem memLp_pd_mollify {f : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hf : IsGlobalH1 f g) (n : ℕ)
    (j : Fin 3) : MemLp (pd j (mollify n f)) 2 volume := by
  rw [pd_mollify hf]; exact memLp_mollify n (by norm_num) (by norm_num) (hf.2.1 j)

/-- Testing the form against `ρₙ ⋆ f` converges to testing against `(f, ∇f)`. -/
theorem tendsto_magForm_mollify {A : Fin 3 → R3 → ℂ} {q u : R3 → ℂ} {G : Fin 3 → R3 → ℂ}
    (hA : ∀ j, MemLp (A j) ⊤ volume) (hq : MemLp q ⊤ volume) (hu : MemLp u 2 volume)
    (hG : ∀ j, MemLp (G j) 2 volume) {f : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hf : IsGlobalH1 f g) :
    Tendsto (fun n => magForm A q u G (mollify n f) (fun j => pd j (mollify n f))) atTop
      (𝓝 (magForm A q u G f g)) :=
  tendsto_magForm hA hq hu hG hf.1 hf.2.1
    (fun n => memLp_mollify n (by norm_num) (by norm_num) hf.1) (memLp_pd_mollify hf)
    (tendsto_mollify_H1 hf).1 (tendsto_mollify_H1 hf).2

/-- Expanding the difference of the forms of two potentials. -/
theorem magForm_sub_pot {A₁ A₂ : Fin 3 → R3 → ℂ} {q₁ q₂ u : R3 → ℂ} {G : Fin 3 → R3 → ℂ}
    (hA₁ : ∀ j, MemLp (A₁ j) ⊤ volume) (hA₂ : ∀ j, MemLp (A₂ j) ⊤ volume)
    (hq₁ : MemLp q₁ ⊤ volume) (hq₂ : MemLp q₂ ⊤ volume) (hu : MemLp u 2 volume)
    (hG : ∀ j, MemLp (G j) 2 volume) {ψ : R3 → ℂ} {K : Fin 3 → R3 → ℂ}
    (hψ : MemLp ψ 2 volume) (hK : ∀ j, MemLp (K j) 2 volume) :
    magForm A₂ q₂ u G ψ K - magForm A₁ q₁ u G ψ K =
      (∑ j, ∫ x, ((A₁ j x - A₂ j x) * (Complex.I * G j x * ψ x - Complex.I * u x * K j x) +
        (A₂ j x ^ 2 - A₁ j x ^ 2) * u x * ψ x)) + ∫ x, (q₂ x - q₁ x) * u x * ψ x := by
  have hc : ∀ (A : Fin 3 → R3 → ℂ), (∀ j, MemLp (A j) ⊤ volume) →
      ∀ j, MemLp (fun x => -Complex.I * G j x + A j x * u x) 2 volume := fun A hA j =>
    ((hG j).const_mul (-Complex.I)).add (memLp_top_mul_two (hA j) hu)
  have hd : ∀ (A : Fin 3 → R3 → ℂ), (∀ j, MemLp (A j) ⊤ volume) →
      ∀ j, MemLp (fun x => Complex.I * K j x + A j x * ψ x) 2 volume := fun A hA j =>
    ((hK j).const_mul Complex.I).add (memLp_top_mul_two (hA j) hψ)
  have hqu : ∀ q : R3 → ℂ, MemLp q ⊤ volume → Integrable (fun x => q x * u x * ψ x) volume :=
    fun q hq => integrable_mul_of_memLp (memLp_top_mul_two hq hu) hψ
  unfold magForm
  rw [show ∀ a b c d : ℂ, a + b - (c + d) = (a - c) + (b - d) from fun _ _ _ _ => by ring,
    ← Finset.sum_sub_distrib, ← integral_sub (hqu q₂ hq₂) (hqu q₁ hq₁)]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_sub (integrable_mul_of_memLp (hc A₂ hA₂ j) (hd A₂ hA₂ j))
      (integrable_mul_of_memLp (hc A₁ hA₁ j) (hd A₁ hA₁ j))]
    congr 1; funext x; ring
  · congr 1; funext x; ring

/-- The form of an indicator-extended solution equals the original form on tests in the ball. -/
theorem magForm_indicator {R' : ℝ} (A : Fin 3 → R3 → ℂ) (q u : R3 → ℂ) (G : Fin 3 → R3 → ℂ)
    {φ : R3 → ℂ} (hφ : IsTestIn R' φ) :
    magForm A q ((ball (0 : R3) R').indicator u) (fun j => (ball (0 : R3) R').indicator (G j))
      φ (fun j => pd j φ) = magForm A q u G φ (fun j => pd j φ) := by
  refine magForm_congr_ae (S := ball (0 : R3) R')
    (ae_of_all _ fun x hx => ⟨indicator_of_mem hx _, fun j => indicator_of_mem hx _⟩)
    (ae_of_all _ fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hφ.2.2 h))
    fun j => ae_of_all _ fun x hx => pd_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h)) j

theorem lim_eq_of_eventually {a b : ℂ} {f g : ℕ → ℂ} (hf : Tendsto f atTop (𝓝 a))
    (hg : Tendsto g atTop (𝓝 b)) (hfg : ∀ᶠ n in atTop, f n = g n) : a = b :=
  tendsto_nhds_unique (hf.congr' hfg) hg

/-! ### The integral identity -/

/-- **Integral identity** (Krupchyk–Uhlmann, Prop. 3.2 shape). If the exterior data of
`(A₁, q₁)` is contained in that of `(A₂, q₂)`, then for every solution `u₁` of `L_{A₁,q₁} u₁ = 0`
and every solution `v` of the transposed equation `L_{-A₂,q₂} v = 0` on `ball 0 R'`,
`∑ⱼ ∫ (A₁ⱼ − A₂ⱼ)(i ∂ⱼu₁ v − i u₁ ∂ⱼv) + (A₂ⱼ² − A₁ⱼ²) u₁ v + ∫ (q₂ − q₁) u₁ v = 0`. -/
theorem magnetic_integral_identity {R R' : ℝ} (hR : 0 < R) (hRR' : R < R')
    {A₁ A₂ : Fin 3 → R3 → ℂ} {q₁ q₂ : R3 → ℂ}
    (hA₁ : ∀ j, IsBddMagPot R (A₁ j)) (hA₂ : ∀ j, IsBddMagPot R (A₂ j))
    (hq₁ : IsBddMagPot R q₁) (hq₂ : IsBddMagPot R q₂)
    (hdata : ExteriorMagDataSubset R R' A₁ q₁ A₂ q₂)
    {u₁ : R3 → ℂ} {G₁ : Fin 3 → R3 → ℂ} (hu₁ : HasWeakGradIn R' u₁ G₁)
    (he₁ : ∀ φ, IsTestIn R' φ → magForm A₁ q₁ u₁ G₁ φ (fun j => pd j φ) = 0)
    {v : R3 → ℂ} {H : Fin 3 → R3 → ℂ} (hv : HasWeakGradIn R' v H)
    (hev : ∀ φ, IsTestIn R' φ → magForm (-A₂) q₂ v H φ (fun j => pd j φ) = 0) :
    (∑ j, ∫ x, ((A₁ j x - A₂ j x) * (Complex.I * G₁ j x * v x - Complex.I * u₁ x * H j x) +
        (A₂ j x ^ 2 - A₁ j x ^ 2) * u₁ x * v x)) + ∫ x, (q₂ x - q₁ x) * u₁ x * v x = 0 := by
  obtain ⟨u₂, ⟨G₂, hu₂, he₂⟩, hshell⟩ := hdata u₁ ⟨G₁, hu₁, he₁⟩
  -- radii and the cutoff
  have hRr₁ : R < R + (R' - R) / 3 := by linarith
  have h0 : 0 < R + (R' - R) / 3 := by linarith
  have h12 : R + (R' - R) / 3 < R + 2 * (R' - R) / 3 := by linarith
  have h2R : R + 2 * (R' - R) / 3 < R' := by linarith
  have hχ1 : ∀ x ∈ closedBall (0 : R3) R, cutoff h0 h12 x = 1 := fun x hx =>
    cutoff_eq_one h0 h12 (closedBall_subset_closedBall hRr₁.le hx)
  have hdχ : ∀ x ∈ closedBall (0 : R3) R, ∀ k, pd k (cutoff h0 h12) x = 0 := fun x hx k =>
    pd_cutoff_eq_zero h0 h12 (closedBall_subset_ball hRr₁ hx) k
  have hRB : ∀ x ∈ closedBall (0 : R3) R, x ∈ ball (0 : R3) R' := fun x hx =>
    closedBall_subset_ball hRR' hx
  -- potentials
  have tA₁ := fun j => (hA₁ j).1
  have tA₂ := fun j => (hA₂ j).1
  have tA₂n : ∀ j, MemLp ((-A₂) j) ⊤ volume := fun j => (hA₂ j).1.neg
  -- globalized solutions
  have hU₁ := memLp_indicator_ball hu₁.1
  have hΓ₁ := fun j => memLp_indicator_ball (hu₁.2.1 j)
  have hU₂ := memLp_indicator_ball hu₂.1
  have hΓ₂ := fun j => memLp_indicator_ball (hu₂.2.1 j)
  have hV := memLp_indicator_ball hv.1
  have hΘ := fun j => memLp_indicator_ball (hv.2.1 j)
  set B := ball (0 : R3) R' with hB
  set U₁ := B.indicator u₁ with hU₁d
  set U₂ := B.indicator u₂ with hU₂d
  set Γ₁ : Fin 3 → R3 → ℂ := fun j => B.indicator (G₁ j) with hΓ₁d
  set Γ₂ : Fin 3 → R3 → ℂ := fun j => B.indicator (G₂ j) with hΓ₂d
  set V := B.indicator v with hVd
  set Θ : Fin 3 → R3 → ℂ := fun j => B.indicator (H j) with hΘd
  have hW : MemLp (U₁ - U₂) 2 volume := hU₁.sub hU₂
  have hΓw : ∀ j, MemLp ((Γ₁ - Γ₂) j) 2 volume := fun j => (hΓ₁ j).sub (hΓ₂ j)
  -- `w = u₁ - u₂` and its gradient vanish off `closedBall 0 R`
  have hw0 : ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) R → (U₁ - U₂) x = 0 := by
    filter_upwards [hshell] with x hx hxR
    by_cases hxB : x ∈ B
    · simp [hU₁d, hU₂d, indicator_of_mem hxB, hx hxB hxR]
    · simp [hU₁d, hU₂d, indicator_of_notMem hxB]
  have hU : IsOpen (B \ closedBall (0 : R3) R) := isOpen_ball.sdiff isClosed_closedBall
  have hwU : ∀ᵐ x ∂volume, x ∈ B \ closedBall (0 : R3) R → (u₁ - u₂) x = 0 := by
    filter_upwards [hshell] with x hx hxU
    simp [hx hxU.1 hxU.2]
  have hgU := fun j => weakGrad_ae_zero_of_ae_zero (HasWeakGradIn.sub hu₁ hu₂) hU sdiff_subset hwU j
  have hGw0 : ∀ j, ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) R → (Γ₁ - Γ₂) j x = 0 := by
    intro j
    filter_upwards [hgU j] with x hx hxR
    by_cases hxB : x ∈ B
    · have := hx ⟨hxB, hxR⟩
      simp only [Pi.sub_apply] at this
      simp [hΓ₁d, hΓ₂d, indicator_of_mem hxB, sub_eq_zero.1 this]
    · simp [hΓ₁d, hΓ₂d, indicator_of_notMem hxB]
  -- `W ∈ H¹(ℝ³)` with gradient `Γ₁ - Γ₂`
  have hwH1 : IsGlobalH1 (U₁ - U₂) (Γ₁ - Γ₂) := by
    refine (isGlobalH1_cutoff_mul h0 h12 h2R (HasWeakGradIn.sub hu₁ hu₂)).congr_ae ?_ fun j => ?_
    · filter_upwards [hshell] with x hx
      by_cases hxB : x ∈ B
      · by_cases hxR : x ∈ closedBall (0 : R3) R
        · simp [hχ1 x hxR, hU₁d, hU₂d, indicator_of_mem hxB]
        · simp [hU₁d, hU₂d, indicator_of_mem hxB, hx hxB hxR]
      · simp [cutoff_eq_zero_off h0 h12 h2R hxB, hU₁d, hU₂d, indicator_of_notMem hxB]
    · filter_upwards [hshell, hgU j] with x hx hg
      by_cases hxB : x ∈ B
      · by_cases hxR : x ∈ closedBall (0 : R3) R
        · simp [hχ1 x hxR, hdχ x hxR, hΓ₁d, hΓ₂d, indicator_of_mem hxB]
        · have h1 := hg ⟨hxB, hxR⟩
          simp only [Pi.sub_apply] at h1
          simp [hΓ₁d, hΓ₂d, indicator_of_mem hxB, hx hxB hxR, sub_eq_zero.1 h1]
      · simp [cutoff_eq_zero_off h0 h12 h2R hxB, pd_cutoff_eq_zero_off h0 h12 h2R hxB,
          hΓ₁d, hΓ₂d, indicator_of_notMem hxB]
  -- Step 1: on tests, the `A₂` form of `W` is the potential difference `D`
  have step1 : ∀ φ, IsTestIn R' φ →
      magForm A₂ q₂ (U₁ - U₂) (Γ₁ - Γ₂) φ (fun j => pd j φ) =
        magForm A₂ q₂ U₁ Γ₁ φ (fun j => pd j φ) - magForm A₁ q₁ U₁ Γ₁ φ (fun j => pd j φ) := by
    intro φ hφ
    have hφ2 := memLp_two_of_test hφ.1.continuous hφ.2.1
    have hK2 := fun j => memLp_two_of_test (continuous_pd hφ.1 j) (hasCompactSupport_pd hφ.2.1 j)
    rw [magForm_sub_left tA₂ hq₂.1 hU₁ hU₂ hΓ₁ hΓ₂ hφ2 hK2,
      (magForm_indicator A₂ q₂ u₂ G₂ hφ).trans (he₂ φ hφ),
      (magForm_indicator A₁ q₁ u₁ G₁ hφ).trans (he₁ φ hφ)]
  -- Step 2: pass to `(χ v, ∇(χ v))`
  have hvH1 := isGlobalH1_cutoff_mul h0 h12 h2R hv
  have hv0 : ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) (R + 2 * (R' - R) / 3) →
      cutoff h0 h12 x * v x = 0 :=
    ae_of_all _ fun x hx => by simp [cutoff_eq_zero h0 h12 hx]
  have step2 := lim_eq_of_eventually
    (tendsto_magForm_mollify tA₂ hq₂.1 hW hΓw hvH1)
    ((tendsto_magForm_mollify tA₂ hq₂.1 hU₁ hΓ₁ hvH1).sub
      (tendsto_magForm_mollify tA₁ hq₁.1 hU₁ hΓ₁ hvH1))
    ((eventually_lt_radius h2R).mono fun n hn =>
      step1 _ (isTestIn_mollify (hvH1.1.locallyIntegrable (by norm_num)) hv0 hn))
  -- Step 3: the transposed equation for `v`, tested against `ρₙ ⋆ W`
  have step3 := lim_eq_of_eventually
    (tendsto_magForm_mollify tA₂n hq₂.1 hV hΘ hwH1) tendsto_const_nhds
    ((eventually_lt_radius hRR').mono fun n hn =>
      (magForm_indicator (-A₂) q₂ v H
        (isTestIn_mollify (hwH1.1.locallyIntegrable (by norm_num)) hw0 hn)).trans
      (hev _ (isTestIn_mollify (hwH1.1.locallyIntegrable (by norm_num)) hw0 hn)))
  rw [← magForm_swap] at step3
  -- Step 4: `(χ v, ∇(χ v)) = (V, Θ)` on `closedBall 0 R`, where `W` lives
  have step4 : magForm A₂ q₂ (U₁ - U₂) (Γ₁ - Γ₂) (fun x => cutoff h0 h12 x * v x)
      (fun j x => cutoff h0 h12 x * H j x + pd j (cutoff h0 h12) x * v x) =
      magForm A₂ q₂ (U₁ - U₂) (Γ₁ - Γ₂) V Θ :=
    magForm_congr_ae_right (S := closedBall (0 : R3) R)
      (ae_of_all _ fun x hx => ⟨by simp [hχ1 x hx, hVd, indicator_of_mem (hRB x hx)],
        fun j => by simp [hχ1 x hx, hdχ x hx, hΘd, indicator_of_mem (hRB x hx)]⟩)
      hw0 hGw0
  rw [step4, step3, magForm_sub_pot tA₁ tA₂ hq₁.1 hq₂.1 hU₁ hΓ₁ hvH1.1 hvH1.2.1] at step2
  -- back to the unextended functions
  rw [step2]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => integral_congr_ae ?_
    filter_upwards [(hA₁ j).2, (hA₂ j).2] with x h1 h2
    by_cases hx : x ∈ closedBall (0 : R3) R
    · simp [hχ1 x hx, hdχ x hx, hU₁d, indicator_of_mem (hRB x hx)]
    · simp [h1 hx, h2 hx]
  · refine integral_congr_ae ?_
    filter_upwards [hq₁.2, hq₂.2] with x h1 h2
    by_cases hx : x ∈ closedBall (0 : R3) R
    · simp [hχ1 x hx, hU₁d, indicator_of_mem (hRB x hx)]
    · simp [h1 hx, h2 hx]

end MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D
