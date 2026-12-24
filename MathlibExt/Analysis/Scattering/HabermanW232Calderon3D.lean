/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanW13Assembly3D
public import MathlibExt.Analysis.Scattering.HabermanTestDensity3D
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-!
# Calderón uniqueness for bounded `W^{2,3/2}` conductivities in 3D (AH107, rung 1)

**This is a corollary of `haberman_w13_calderon_3D` (#1120), not new mathematics.** In three
dimensions `W^{2,3/2} ⊂ W^{1,3}`: the gradient `∇γ` is compactly supported (`γ = 1` off a ball),
lies in `L^{3/2}` and has its weak gradient in `L^{3/2}`, so the Gagliardo–Nirenberg–Sobolev
inequality with `p = 3/2`, `p* = 3` puts it in `L³`. Then `γ` satisfies `HabConductivityW13` and
Haberman's theorem (B. Haberman, *Uniqueness in Calderón's problem for conductivities with unbounded
gradient*, Forum Math. Sigma 3 (2015) e2, arXiv:1410.2201) applies verbatim.

`W^{2,3/2}(ℝ³)` is the critical space and does **not** embed in `L^∞`, so the bounds `c ≤ γ ≤ C`
are hypotheses, exactly as in #1120. The conductivities need not be Lipschitz. Boundary values are
handled as in #1120: `γ = 1` off `B(0,R)` with `R < L/2`, so nothing is unknown near `∂Q_L`.

The route proposed by the dispatch (`q = Δ√γ/√γ ∈ L^{3/2}`, the `L^{3/2}` Schrödinger theorem,
then unique continuation) would prove a weaker statement and is not used.

## Main results

* `eLpNorm_lconv_le`: Young's inequality `‖k ⋆ |f|‖_p ≤ ‖k‖₁ ‖f‖_p` (`ℝ³`-valued `f`).
* `memLp_three_of_weakGrad`: compactly supported `f` with weak gradient in `L^{3/2}` lies in `L³`.
* `HabConductivityW232` and `HabConductivityW232.toW13`.
* `haberman_w232_calderon_3D`: equal weak `H¹` DtN data on `Q_L` ⇒ `γ₁ = γ₂` a.e.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanW232Calderon3D

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal Convolution
open MathlibExt.Analysis.Scattering.HabermanTestDensity3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
open MathlibExt.Analysis.Scattering.HabermanW13Assembly3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Young's inequality for a nonnegative kernel -/

/-- Jensen/Hölder: `(∫ w φ)^r ≤ (∫ w)^{r-1} ∫ w φ^r`. -/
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
    (hk : Measurable k) {f : R3 → R3} (hf : Measurable f) :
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

/-- **Young's inequality in `ℝ≥0∞` form** for `ℝ³`-valued data. -/
theorem eLpNorm_lconv_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : R3 → ℝ≥0∞}
    (hk : Measurable k) {f : R3 → R3} (hf : AEStronglyMeasurable f volume) :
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

/-! ## The mollified gradient is bounded in `L^p` -/

section Mollifier

variable (φ : ContDiffBump (0 : R3))

theorem lintegral_eNorm_normed : ∫⁻ t, ‖φ.normed volume t‖ₑ = 1 := by
  have h := φ.integral_normed (μ := volume)
  have h2 := ofReal_integral_eq_lintegral_ofReal (φ.integrable_normed (μ := volume))
    (Eventually.of_forall φ.nonneg_normed)
  rw [h] at h2
  simp only [ENNReal.ofReal_one] at h2
  rw [h2]
  congr 1; funext t
  exact (Real.eNorm_of_nonneg (φ.nonneg_normed t))

theorem eNorm_molG_le (g : R3 → R3) (x : R3) :
    ‖molG φ g x‖ₑ ≤ ∫⁻ t, ‖φ.normed volume t‖ₑ * ‖g (x - t)‖ₑ := by
  rw [molG, convolution_def]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t => ?_)
  rw [ContinuousLinearMap.lsmul_apply, eNorm_smul]

theorem continuous_molG {g : R3 → R3} (hg : LocallyIntegrable g volume) :
    Continuous (molG φ g) :=
  (φ.hasCompactSupport_normed).continuous_convolution_left _ φ.continuous_normed hg

/-- `‖ρ ⋆ g‖_p ≤ ‖g‖_p`. -/
theorem eLpNorm_molG_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {g : R3 → R3}
    (hg : MemLp g p volume) : eLpNorm (molG φ g) p volume ≤ eLpNorm g p volume := by
  have h := eLpNorm_lconv_le hp1 hp (k := fun t => ‖φ.normed volume t‖ₑ)
    (φ.continuous_normed.measurable.eNorm) hg.aestronglyMeasurable
  rw [lintegral_eNorm_normed, one_mul] at h
  have hm : AEStronglyMeasurable (molG φ g) volume :=
    (continuous_molG φ (hg.locallyIntegrable hp1)).aestronglyMeasurable
  refine le_trans (eLpNorm_mono_eNorm hm fun x => ?_) h
  rw [eNorm_eq_self]
  exact eNorm_molG_le φ g x

end Mollifier

/-! ## Sobolev embedding `W^{1,3/2}_c ⊂ L³` -/

theorem one_le_three_halves : (1 : ℝ≥0∞) ≤ 3 / 2 := by
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num

theorem finrank_R3 : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin

/-- **GNS for weak gradients**: a compactly supported locally integrable `f` whose weak gradient
lies in `L^{3/2}` lies in `L³`, with `‖f‖₃ ≤ C ‖∇f‖_{3/2}`. -/
theorem eLpNorm_three_le_of_weakGrad {f : R3 → ℝ} {g : R3 → R3}
    (hf : LocallyIntegrable f volume) (hfc : HasCompactSupport f)
    (hg : MemLp g (3 / 2) volume) (hw : HasWeakGrad f g) :
    eLpNorm f 3 volume ≤
      (SNormLESNormFDerivOfEqConst ℝ (volume : Measure R3) (3 / 2) : ℝ≥0∞) *
        eLpNorm g (3 / 2) volume := by
  have hgl : LocallyIntegrable g volume := hg.locallyIntegrable one_le_three_halves
  set fn : ℕ → R3 → ℝ := fun n => molT (bumpSeq n) f with hfn
  have hsm : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fn n) := fun n => contDiff_molT _ hf
  have hcs : ∀ n, HasCompactSupport (fn n) := fun n => hasCompactSupport_molT _ hfc
  have e3 : ((3 : ℝ≥0) : ℝ≥0∞) = 3 := by norm_num
  have e32 : ((3 / 2 : ℝ≥0) : ℝ≥0∞) = 3 / 2 := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  have hbd : ∀ n, eLpNorm (fn n) 3 volume ≤
      (SNormLESNormFDerivOfEqConst ℝ (volume : Measure R3) (3 / 2) : ℝ≥0∞) *
        eLpNorm g (3 / 2) volume := by
    intro n
    have hgns := eLpNorm_le_eLpNorm_fderiv_of_eq (μ := (volume : Measure R3)) (F := ℝ)
      ((hsm n).of_le (by exact_mod_cast le_top)) (hcs n) (p := 3 / 2) (p' := 3)
      (by rw [← NNReal.coe_le_coe]; push_cast; norm_num) (by rw [finrank_R3]; norm_num)
      (by rw [finrank_R3]; push_cast; norm_num)
    rw [e3, e32] at hgns
    refine hgns.trans (mul_le_mul_right ?_ _)
    have hpt : ∀ x, ‖fderiv ℝ (fn n) x‖ ≤ ‖molG (bumpSeq n) g x‖ := fun x =>
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
        rw [hfn, fderiv_molT_apply _ hf hgl hw x v, Real.norm_eq_abs]
        exact abs_real_inner_le_norm _ _
    have hdm : AEStronglyMeasurable (fderiv ℝ (fn n)) volume :=
      ((hsm n).continuous_fderiv (by simp)).aestronglyMeasurable
    exact (eLpNorm_mono hdm hpt).trans
      (eLpNorm_molG_le _ one_le_three_halves (ENNReal.div_ne_top (by simp) (by simp)) hg)
  have hlim : ∀ᵐ x ∂(volume : Measure R3), Tendsto (fun n => fn n x) atTop (𝓝 (f x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
      tendsto_bumpSeq_rOut (Eventually.of_forall fun n => by
        simp only [bumpSeq]; rw [mul_one_div]) hf
  have hmeas : ∀ n, AEStronglyMeasurable (fn n) volume := fun n =>
    (hsm n).continuous.aestronglyMeasurable
  calc eLpNorm f 3 volume ≤ atTop.liminf fun n => eLpNorm (fn n) 3 volume :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm hmeas f hf.aestronglyMeasurable hlim
    _ ≤ _ := Filter.liminf_le_of_frequently_le' (Frequently.of_forall hbd)

theorem memLp_three_of_weakGrad {f : R3 → ℝ} {g : R3 → R3}
    (hf : LocallyIntegrable f volume) (hfc : HasCompactSupport f)
    (hg : MemLp g (3 / 2) volume) (hw : HasWeakGrad f g) : MemLp f 3 volume :=
  lt_of_le_of_lt (eLpNorm_three_le_of_weakGrad hf hfc hg hw)
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hg)

/-! ## Bounded `W^{2,3/2}` conductivities -/

/-- `‖x‖ ≤ ∑ᵢ |xᵢ|` on `ℝ³`. -/
theorem norm_le_sum_abs (x : R3) : ‖x‖ ≤ ∑ i, ‖x i‖ := by
  have hx : x = ∑ i, x i • EuclideanSpace.single i (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x]
    simp
  calc ‖x‖ = ‖∑ i, x i • EuclideanSpace.single i (1 : ℝ)‖ := by rw [← hx]
    _ ≤ ∑ i, ‖x i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ i, ‖x i‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_smul]; simp

/-- **Bounded `W^{2,3/2}` conductivities**, `= 1` off `B(0,R)`: the `HabConductivityW13` data with
`∇γ ∈ L^{3/2}` and weak second derivatives `∂(∂ᵢγ) = Hᵢ ∈ L^{3/2}` in place of `∇γ ∈ L³`. -/
structure HabConductivityW232 (γ : R3 → ℝ) (dγ : R3 → R3) (H : Fin 3 → R3 → R3)
    (c C R : ℝ) : Prop where
  meas : Measurable γ
  meas_grad : Measurable dγ
  pos : 0 < c
  lower : ∀ x, c ≤ γ x
  upper : ∀ x, γ x ≤ C
  out : ∀ x, R < ‖x‖ → γ x = 1
  out_grad : ∀ x, R < ‖x‖ → dγ x = 0
  grad32 : MemLp dγ (3 / 2) volume
  weak : HasWeakGrad γ dγ
  hess32 : ∀ i, MemLp (H i) (3 / 2) volume
  weak_hess : ∀ i, HasWeakGrad (fun x => dγ x i) (H i)

namespace HabConductivityW232

variable {γ : R3 → ℝ} {dγ : R3 → R3} {H : Fin 3 → R3 → R3} {c C R : ℝ}

theorem memLp_comp (hγ : HabConductivityW232 γ dγ H c C R) (i : Fin 3) :
    MemLp (fun x => dγ x i) (3 / 2) volume :=
  hγ.grad32.of_le
    (((EuclideanSpace.proj i : R3 →L[ℝ] ℝ).continuous.measurable.comp
      hγ.meas_grad).aestronglyMeasurable)
    (Eventually.of_forall fun x => PiLp.norm_apply_le (dγ x) i)

theorem memLp_three_comp (hγ : HabConductivityW232 γ dγ H c C R) (i : Fin 3) :
    MemLp (fun x => dγ x i) 3 volume := by
  refine memLp_three_of_weakGrad ((hγ.memLp_comp i).locallyIntegrable one_le_three_halves) ?_
    (hγ.hess32 i) (hγ.weak_hess i)
  refine HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) fun x hx => ?_
  have hx' : R < ‖x‖ := by simpa [mem_closedBall, dist_zero_right, not_le] using hx
  simp [hγ.out_grad x hx']

/-- **`W^{2,3/2} ⊂ W^{1,3}`**: `∇γ ∈ L³`. -/
theorem grad3 (hγ : HabConductivityW232 γ dγ H c C R) : MemLp dγ 3 volume := by
  have hsum : MemLp (fun x => ∑ i, ‖dγ x i‖) 3 volume :=
    memLp_finsetSum _ fun i _ => (hγ.memLp_three_comp i).norm
  exact hsum.of_le hγ.meas_grad.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
    exact norm_le_sum_abs (dγ x))

/-- A bounded `W^{2,3/2}` conductivity is a `HabConductivityW13` conductivity. -/
theorem toW13 (hγ : HabConductivityW232 γ dγ H c C R) : HabConductivityW13 γ dγ c C R where
  meas := hγ.meas
  meas_grad := hγ.meas_grad
  pos := hγ.pos
  lower := hγ.lower
  upper := hγ.upper
  out := hγ.out
  out_grad := hγ.out_grad
  grad3 := hγ.grad3
  weak := hγ.weak

end HabConductivityW232

variable {γ₁ γ₂ : R3 → ℝ} {dγ₁ dγ₂ : R3 → R3} {H₁ H₂ : Fin 3 → R3 → R3} {c₁ C₁ c₂ C₂ R : ℝ}

/-- **AH107 rung 1: Calderón uniqueness for bounded `W^{2,3/2}` conductivities in 3D** — a
corollary of `haberman_w13_calderon_3D` (#1120). Conductivities with `∇γᵢ, ∇²γᵢ ∈ L^{3/2}`,
`cᵢ ≤ γᵢ ≤ Cᵢ`, `γᵢ = 1` off `B(0,R)`, `R < L/2`, and equal weak `H¹` Dirichlet-to-Neumann data on
the box `Q_L` agree almost everywhere. -/
theorem haberman_w232_calderon_3D {L : ℝ} (hL : 0 < L) (hRL : R < L / 2)
    (hγ₁ : HabConductivityW232 γ₁ dγ₁ H₁ c₁ C₁ R) (hγ₂ : HabConductivityW232 γ₂ dγ₂ H₂ c₂ C₂ R)
    (hdtn : HabEqualDtN hL hγ₁.toW13 hγ₂.toW13) :
    γ₁ =ᵐ[volume] γ₂ :=
  haberman_w13_calderon_3D hL hRL hγ₁.toW13 hγ₂.toW13 hdtn

/-- Non-vacuity of the hypothesis class: the constant conductivity `1`. -/
theorem habConductivityW232_one (R : ℝ) :
    HabConductivityW232 (fun _ => 1) (fun _ => 0) (fun _ _ => 0) 1 1 R where
  meas := measurable_const
  meas_grad := measurable_const
  pos := one_pos
  lower := fun _ => le_rfl
  upper := fun _ => le_rfl
  out := fun _ _ => rfl
  out_grad := fun _ _ => rfl
  grad32 := MemLp.zero
  weak := (habConductivityW13_one R).weak
  hess32 := fun _ => MemLp.zero
  weak_hess := fun i g _ _ v => by simp

end MathlibExt.Analysis.Scattering.HabermanW232Calderon3D
