/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatCollarPoincare3D
public import MathlibExt.Analysis.Scattering.KillingWeakScatBridge3D

/-!
# Density step for the collar Poincaré estimate (tensor rigidity, rung 5b-density)

`collar_poincare` (lemma 5b) and the weak Killing bridge of `KillingWeakScatBridge3D` are stated
for `C¹` fields and for fields with weak gradients respectively. This file joins them for the
fields 5c produces, which are limits of `C¹` fields (REVIEW_1691 hand-offs C1, C2;
REVIEW_1680 B3).

* `L1locTendsto`: convergence in `L¹` on every compact subset of an open set.
* `hasWeakGradOn_of_tendsto`: weak gradients pass to `L¹_loc` limits;
  `hasWeakGradOn_of_contDiff`: a `C¹` function has its derivative as weak gradient.
* `ae_eq_of_L1locTendsto`, `ae_restrict_of_compact`: `L¹_loc` limits are unique a.e.
* `exists_norm_wdsF_le`, `wdsF_sub`: `wdsF` is linear and bounded on compacts of the region.
* `L1locTendsto_dsF`: if `v n → v₀` and `∂(v n)ⱼ → Dv₀ j` in `L¹_loc`, then
  `dsF (v n) → wdsF v₀ Dv₀` in `L¹_loc`.
* `closure_weak` (C1): the components of the limit have weak gradients `Dv₀`, and
  `wdsF v₀ Dv₀ = lim dsF (v n)` a.e. With limit `0` this is `wdsF_uniqueContinuation`'s input.
* `collar_poincare_closure` (C2): `∫_A ‖v₀‖² ≤ C ∫_{S₂} (9 ‖g‖)²`, with `collar_poincare`'s constant
  and smallness condition, for `v₀ = lim v n` in `L²(A)` and `g = lim dsF (v n)` in `L²(S₂)`,
  `v n` `C¹` and zero on `S₂ \ A`. It is used on the outer collar of `LevelSetCollarInBox3D`.

* `aestronglyMeasurable_wdsF`: `wdsF v₀ Dv₀` is measurable on `U ⊆ region` when `v₀, Dv₀` are.
* `exists_lintegral_le_measureF`, `L1locTendsto_of_measureF`: on a compact subset of the region the
  density of `μ_r` is bounded below, so C2's `L²(S₂, μ_r)` convergence gives C1's `L¹_loc`.

Left to the application (5c): that its field is such a limit, i.e. the approximating sequence,
with convergence of the full gradient in `L¹_loc` for C1 (from Korn, or from the density step).

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016)).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real MeasureTheory
open scoped ENNReal NNReal
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.KillingWeakRegularity3D
open MathlibExt.Analysis.Scattering.KillingWeakScatBridge3D
open MathlibExt.Analysis.Scattering.ScatCollarPoincare3D

namespace MathlibExt.Analysis.Scattering.CollarPoincareDensity3D

section Weak

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- `f n → f₀` in `L¹_loc(U)`: the `L¹` distance on every compact subset of `U` tends to `0`. -/
def L1locTendsto (f : ℕ → E → V) (f₀ : E → V) (U : Set E) : Prop :=
  ∀ K ⊆ U, IsCompact K → Tendsto (fun n => ∫⁻ x in K, ‖f n x - f₀ x‖ₑ) atTop (𝓝 0)

omit [CompleteSpace V] in
/-- Testing against a continuous compactly supported multiplier inside `U` is continuous for
`L¹_loc(U)` convergence. -/
theorem tendsto_integral_smul {U : Set E} {f : E → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ U) {w : ℕ → E → V} {w₀ : E → V}
    (hw : ∀ n, Integrable fun x => f x • w n x) (hw₀ : Integrable fun x => f x • w₀ x)
    (ht : L1locTendsto w w₀ U) :
    Tendsto (fun n => ∫ x, f x • w n x) atTop (𝓝 (∫ x, f x • w₀ x)) := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
  have hK := ht _ hfs hfc
  rw [tendsto_iff_edist_tendsto_0]
  have hlim : Tendsto (fun n => ENNReal.ofReal C * ∫⁻ x in tsupport f, ‖w n x - w₀ x‖ₑ) atTop
      (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hK (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
    fun n => ?_
  rw [eDist_eq_eNorm_sub, ← integral_sub (hw n) hw₀]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator (isClosed_tsupport f).measurableSet]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ tsupport f
  · rw [indicator_of_mem hx, ← smul_sub, eNorm_smul]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC x)
  · simp [image_eq_zero_of_notMem_tsupport hx]

omit [CompleteSpace V] in
/-- **Weak gradients pass to `L¹_loc` limits.** If `G n` is a weak gradient of `w n` on `U` for
every `n`, and `w n → w₀`, `G n → G₀` in `L¹_loc(U)`, then `G₀` is a weak gradient of `w₀`. -/
theorem hasWeakGradOn_of_tendsto {U : Set E} {w : ℕ → E → V} {G : ℕ → E → E →L[ℝ] V}
    {w₀ : E → V} {G₀ : E → E →L[ℝ] V} (hw : ∀ n, LocallyIntegrableOn (w n) U)
    (hG : ∀ n, LocallyIntegrableOn (G n) U) (hw₀ : LocallyIntegrableOn w₀ U)
    (hG₀ : LocallyIntegrableOn G₀ U) (hwk : ∀ n, HasWeakGradOn (w n) (G n) U)
    (htw : L1locTendsto w w₀ U) (htG : L1locTendsto G G₀ U) : HasWeakGradOn w₀ G₀ U := by
  intro ψ hψ hψc hψs u
  have hd : Continuous fun x => fderiv ℝ ψ x u :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport fun x => fderiv ℝ ψ x u :=
    (hψc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E →L[ℝ] ℝ => L u) (by simp)
  have hds : tsupport (fun x => fderiv ℝ ψ x u) ⊆ U :=
    (tsupport_comp_subset (g := fun L : E →L[ℝ] ℝ => L u) (by simp) _).trans
      ((tsupport_fderiv_subset ℝ).trans hψs)
  have h1 := tendsto_integral_smul hd hdc hds
    (fun n => integrable_smul_of_tsupport hd hdc hds (hw n))
    (integrable_smul_of_tsupport hd hdc hds hw₀) htw
  have happ : ∀ (H : ℕ → E → E →L[ℝ] V) (H₀ : E → E →L[ℝ] V), (∀ n, LocallyIntegrableOn (H n) U) →
      LocallyIntegrableOn H₀ U → L1locTendsto H H₀ U →
      Tendsto (fun n => ∫ x, ψ x • H n x u) atTop (𝓝 (∫ x, ψ x • H₀ x u)) := by
    intro H H₀ hH hH₀ ht
    have hl : ∀ K : E → E →L[ℝ] V, LocallyIntegrableOn K U →
        Integrable fun x => ψ x • K x u := fun K hK => by
      have := (integrable_smul_of_tsupport hψ.continuous hψc hψs hK).apply_continuousLinearMap u
      simpa only [smul_apply] using this
    refine tendsto_integral_smul hψ.continuous hψc hψs (fun n => hl _ (hH n)) (hl _ hH₀)
      fun K hKU hKc => ?_
    have hb := ENNReal.Tendsto.const_mul (a := ‖u‖ₑ) (ht K hKU hKc) (Or.inr eNorm_ne_top)
    rw [mul_zero] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun _ => bot_le) fun n => ?_
    rw [← lintegral_const_mul' _ _ eNorm_ne_top]
    refine lintegral_mono fun x => ?_
    rw [← sub_apply, mul_comm]
    exact ContinuousLinearMap.le_opENorm _ _
  have h2 := (happ G G₀ hG hG₀ htG).neg
  have heq : (fun n => ∫ x, fderiv ℝ ψ x u • w n x) = fun n => -∫ x, ψ x • G n x u :=
    funext fun n => hwk n ψ hψ hψc hψs u
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

omit [CompleteSpace V] in
/-- A `C¹` function has its derivative as weak gradient (integration by parts). -/
theorem hasWeakGradOn_of_contDiff {w : E → V} (hw : ContDiff ℝ 1 w) (U : Set E) :
    HasWeakGradOn w (fderiv ℝ w) U := by
  intro ψ hψ hψc _ u
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hd : Continuous fun x => fderiv ℝ ψ x u :=
    (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdc : HasCompactSupport fun x => fderiv ℝ ψ x u :=
    (hψc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E →L[ℝ] ℝ => L u) (by simp)
  have hwd : Continuous fun x => fderiv ℝ w x u :=
    (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume) (f := ψ) (g := w)
    (v := u) ((hd.smul hw.continuous).integrable_of_hasCompactSupport (hdc.smul_right))
    ((hψ1.continuous.smul hwd).integrable_of_hasCompactSupport (hψc.smul_right))
    ((hψ1.continuous.smul hw.continuous).integrable_of_hasCompactSupport (hψc.smul_right))
    (fun x _ => hψ1.differentiable one_ne_zero x) (fun x _ => hw.differentiable one_ne_zero x)
  rw [h, neg_neg]

omit [NormedSpace ℝ V] [CompleteSpace V] in
/-- `L¹_loc` limits are unique: two limits of one sequence agree a.e. on every compact set. -/
theorem ae_eq_of_L1locTendsto {U : Set E} {f : ℕ → E → V} {g h : E → V}
    (hg : L1locTendsto f g U) (hh : L1locTendsto f h U) {K : Set E} (hKU : K ⊆ U)
    (hK : IsCompact K) (hfm : ∀ n, AEStronglyMeasurable (f n) (volume.restrict K))
    (hgm : AEStronglyMeasurable g (volume.restrict K))
    (hhm : AEStronglyMeasurable h (volume.restrict K)) :
    ∀ᵐ x ∂volume.restrict K, g x = h x := by
  have hle : ∀ n, ∫⁻ x in K, ‖g x - h x‖ₑ ≤
      (∫⁻ x in K, ‖f n x - g x‖ₑ) + ∫⁻ x in K, ‖f n x - h x‖ₑ := fun n => by
    refine (lintegral_mono fun x => ?_).trans (le_of_eq (lintegral_add_left'
      (f := fun x => ‖f n x - g x‖ₑ) ((hfm n).sub hgm).eNorm _))
    calc ‖g x - h x‖ₑ = ‖(f n x - h x) - (f n x - g x)‖ₑ := by congr 1; abel
      _ ≤ ‖f n x - h x‖ₑ + ‖f n x - g x‖ₑ := eNorm_sub_le
      _ = ‖f n x - g x‖ₑ + ‖f n x - h x‖ₑ := add_comm _ _
  have h0 : ∫⁻ x in K, ‖g x - h x‖ₑ = 0 := by
    have ht := (hg K hKU hK).add (hh K hKU hK)
    rw [add_zero] at ht
    exact le_antisymm (ge_of_tendsto' ht hle) bot_le
  have h0' := (lintegral_eq_zero_iff' (f := fun x => ‖g x - h x‖ₑ) (hgm.sub hhm).eNorm).1 h0
  filter_upwards [h0'] with x hx
  simpa [sub_eq_zero] using hx

/-- A.e. equality on every compact subset of an open set gives a.e. equality on the set. -/
theorem ae_restrict_of_compact [ProperSpace E] {U : Set E} (hU : IsOpen U) {p : E → Prop}
    (hp : ∀ K ⊆ U, IsCompact K → ∀ᵐ x ∂volume.restrict K, p x) :
    ∀ᵐ x ∂volume.restrict U, p x := by
  rw [ae_restrict_iff'₀ hU.measurableSet.nullMeasurableSet, ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  have hxU : x ∈ U := (not_imp.1 hx).1
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU x hxU
  have hcl : Metric.closedBall x (δ / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hδU
  have h := hp _ hcl (isCompact_closedBall x (δ / 2))
  rw [ae_restrict_iff'₀ Metric.isClosed_closedBall.measurableSet.nullMeasurableSet, ae_iff] at h
  refine ⟨_, inter_mem_nhdsWithin _ (Metric.closedBall_mem_nhds x (half_pos hδ)), ?_⟩
  refine measure_mono_null (fun q hq => ?_) h
  exact fun h' => (not_imp.1 hq.1).2 (h' hq.2)

end Weak

section Chart

variable {ch : ScatChart} {F : ℝ}

theorem norm_le_sum_coord {n : ℕ} (u : EuclideanSpace ℂ (Fin n)) : ‖u‖ ≤ ∑ k, ‖u k‖ := by
  have hu : u = ∑ k, PiLp.single 2 k (u.ofLp k) := by
    ext i
    simp
  calc ‖u‖ = ‖∑ k, PiLp.single 2 k (u.ofLp k)‖ := by rw [← hu]
    _ ≤ ∑ k, ‖u k‖ := (norm_sum_le _ _).trans_eq (by simp)

theorem norm_toSym6_le (T : Fin 3 → Fin 3 → ℂ) {c : ℝ} (hc : ∀ i j, ‖T i j‖ ≤ c) :
    ‖toSym6 T‖ ≤ 12 * c := by
  have h2 : √2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hk : ∀ k, ‖toSym6 T k‖ ≤ 2 * c := fun k => by
    have hs : ‖(symCoef k : ℂ)‖ ≤ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      fin_cases k <;> simp [symCoef, abs_of_nonneg (Real.sqrt_nonneg _), h2]
    simp only [toSym6, PiLp.toLp_apply, norm_mul]
    exact mul_le_mul hs (hc _ _) (norm_nonneg _) (by norm_num)
  calc ‖toSym6 T‖ ≤ ∑ k, ‖toSym6 T k‖ := norm_le_sum_coord _
    _ ≤ ∑ _k : Fin 6, 2 * c := Finset.sum_le_sum fun k _ => hk k
    _ = 12 * c := by simp; ring

theorem wdsF_sub (a b : E3 → Vec3C) (Da Db : Fin 3 → E3 → E3 →L[ℝ] ℂ) (z : E3) :
    wdsF ch F a Da z - wdsF ch F b Db z = wdsF ch F (a - b) (Da - Db) z := by
  simp only [wdsF, ← smul_sub]
  congr 1
  ext k
  simp only [toSym6, PiLp.toLp_apply, PiLp.sub_apply, ← mul_sub, wdsym, conjGrad]
  congr 1
  simp only [Pi.sub_apply, add_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.smulRight_apply, sub_apply,
    PiLp.sub_apply, Complex.real_smul, mul_sub, Finset.sum_sub_distrib]
  ring

/-- **`wdsF` is bounded on compacts**, linearly in `(v, Dv)`: on a compact `K ⊆ region`,
`‖wdsF v Dv z‖ ≤ M (‖v z‖ + Σⱼ ‖Dv j z‖)`. -/
theorem exists_norm_wdsF_le {K : Set E3} (hK : IsCompact K) (hKr : K ⊆ ch.region) (F : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ z ∈ K, ∀ (a : E3 → Vec3C) (Da : Fin 3 → E3 → E3 →L[ℝ] ℂ),
      ‖wdsF ch F a Da z‖ ≤ M * (‖a z‖ + ∑ j, ‖Da j z‖) := by
  set c : E3 → ℝ := fun z => |rexp (-F / ch.x z)| + |ex ch F z| + ‖fderiv ℝ (ex ch F) z‖ +
    ∑ i, ‖ch.frame z i‖ + ∑ k, ∑ i, ∑ j, |ch.Γs z k i j| with hc_def
  have hΓ : ∀ k i j, Continuous fun z => ch.Γs z k i j := fun k i j =>
    (((ch.contDiff_Γ k i j).continuous).add ((ch.contDiff_Γ k j i).continuous)).div_const 2
  have hc : ContinuousOn c ch.region := by
    refine ((((ContinuousOn.abs (Real.continuous_exp.comp_continuousOn
      (ch.contDiffOn_div_x (-F)).continuousOn)).add (contDiffOn_ex F).continuousOn.abs).add
      ((contDiffOn_ex F).continuousOn_fderiv_of_isOpen ch.isOpen_region
        (by norm_num)).norm).add ?_).add ?_
    · exact (continuous_finsetSum _ fun i _ => (ch.contDiff_frame i).continuous.norm).continuousOn
    · exact (continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ => (hΓ k i j).abs).continuousOn
  obtain ⟨P, hP⟩ := hK.exists_bound_of_continuousOn (hc.mono hKr)
  set Q := max P 0
  have hQ : 0 ≤ Q := le_max_right _ _
  refine ⟨60 * Q ^ 3, by positivity, fun z hz a Da => ?_⟩
  have hcz : c z ≤ Q :=
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hP z hz).trans (le_max_left _ _))
  have t1 : 0 ≤ ∑ i, ‖ch.frame z i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have t2 : 0 ≤ ∑ k, ∑ i, ∑ j, |ch.Γs z k i j| := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have b1 : |rexp (-F / ch.x z)| ≤ Q := by
    simp only [hc_def] at hcz; linarith [abs_nonneg (ex ch F z), norm_nonneg (fderiv ℝ (ex ch F) z)]
  have b2 : |ex ch F z| ≤ Q := by
    simp only [hc_def] at hcz
    linarith [abs_nonneg (rexp (-F / ch.x z)), norm_nonneg (fderiv ℝ (ex ch F) z)]
  have b3 : ‖fderiv ℝ (ex ch F) z‖ ≤ Q := by
    simp only [hc_def] at hcz; linarith [abs_nonneg (rexp (-F / ch.x z)), abs_nonneg (ex ch F z)]
  have b4 : ∀ i, ‖ch.frame z i‖ ≤ Q := fun i => by
    have := Finset.single_le_sum (f := fun i => ‖ch.frame z i‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
    simp only [hc_def] at hcz
    linarith [abs_nonneg (rexp (-F / ch.x z)), abs_nonneg (ex ch F z),
      norm_nonneg (fderiv ℝ (ex ch F) z)]
  have b5 : ∀ k i j, |ch.Γs z k i j| ≤ Q := fun k i j => by
    have h1 := Finset.single_le_sum (f := fun j => |ch.Γs z k i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun i => ∑ j, |ch.Γs z k i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h3 := Finset.single_le_sum (f := fun k => ∑ i, ∑ j, |ch.Γs z k i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ k)
    simp only [hc_def] at hcz
    linarith [abs_nonneg (rexp (-F / ch.x z)), abs_nonneg (ex ch F z),
      norm_nonneg (fderiv ℝ (ex ch F) z)]
  set S := ‖a z‖ + ∑ j, ‖Da j z‖
  have hDs : 0 ≤ ∑ j, ‖Da j z‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hS : 0 ≤ S := by positivity
  have ha : ∀ j, ‖a z j‖ ≤ S := fun j => (PiLp.norm_apply_le (a z) j).trans (by linarith)
  have hD : ∀ j, ‖Da j z‖ ≤ S := fun j => by
    have := Finset.single_le_sum (f := fun j => ‖Da j z‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)
    linarith [norm_nonneg (a z)]
  have hcg : ∀ j, ‖conjGrad ch F a Da j z‖ ≤ 2 * Q * S := fun j => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs]
    nlinarith [mul_le_mul b2 (hD j) (norm_nonneg _) hQ, mul_le_mul b3 (ha j) (norm_nonneg _) hQ]
  have hcf : ∀ i j, ‖conjGrad ch F a Da j z (ch.frame z i)‖ ≤ 2 * Q ^ 2 * S := fun i j => by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have := mul_le_mul (hcg j) (b4 i) (norm_nonneg _) (by positivity)
    nlinarith
  have hsum : ∀ i j, ‖∑ k, (ch.Γs z k i j : ℂ) * (ex ch F z • a z k)‖ ≤ 3 * Q ^ 2 * S :=
    fun i j => by
    refine (norm_sum_le _ _).trans ?_
    have hk : ∀ k, ‖(ch.Γs z k i j : ℂ) * (ex ch F z • a z k)‖ ≤ Q ^ 2 * S := fun k => by
      rw [norm_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have := mul_le_mul (b5 k i j) (mul_le_mul b2 (ha k) (norm_nonneg _) hQ)
        (by positivity) hQ
      nlinarith
    calc ∑ k, ‖(ch.Γs z k i j : ℂ) * (ex ch F z • a z k)‖ ≤ ∑ _k : Fin 3, Q ^ 2 * S :=
          Finset.sum_le_sum fun k _ => hk k
      _ = 3 * Q ^ 2 * S := by simp; ring
  have hw : ∀ i j, ‖wdsym ch F a Da z i j‖ ≤ 5 * Q ^ 2 * S := fun i j => by
    simp only [wdsym]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, Complex.norm_ofNat]
    have := norm_add_le (conjGrad ch F a Da j z (ch.frame z i))
      (conjGrad ch F a Da i z (ch.frame z j))
    linarith [hcf i j, hcf j i, hsum i j]
  simp only [wdsF]
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have h6 := norm_toSym6_le (wdsym ch F a Da z) hw
  have := mul_le_mul b1 h6 (norm_nonneg _) hQ
  nlinarith

theorem differentiableAt_coord {w : E3 → Vec3C} (hw : ContDiff ℝ 1 w) (j : Fin 3) (z : E3) :
    DifferentiableAt ℝ (fun y => w y j) z :=
  ((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ).differentiableAt.comp z
    (hw.differentiable one_ne_zero z)

/-- **`wdsF` is the `L¹_loc` limit of `dsF`.** If `C¹` fields `v n` converge to `v₀`, and their
component derivatives to `Dv₀`, in `L¹_loc(U)` with `U ⊆ region`, then `dsF (v n) → wdsF v₀ Dv₀`
in `L¹_loc(U)`. -/
theorem L1locTendsto_dsF {U : Set E3} (hU : U ⊆ ch.region) (F : ℝ) {v : ℕ → E3 → Vec3C}
    (hv : ∀ n, ContDiff ℝ 1 (v n)) {v₀ : E3 → Vec3C} {Dv₀ : Fin 3 → E3 → E3 →L[ℝ] ℂ}
    (hv₀ : AEStronglyMeasurable v₀ (volume.restrict U))
    (hDv₀ : ∀ j, AEStronglyMeasurable (Dv₀ j) (volume.restrict U))
    (htv : L1locTendsto v v₀ U)
    (htD : ∀ j, L1locTendsto (fun n z => fderiv ℝ (fun y => v n y j) z) (Dv₀ j) U) :
    L1locTendsto (fun n => ch.dsF F (v n)) (wdsF ch F v₀ Dv₀) U := by
  intro K hKU hK
  obtain ⟨M, hM, hMb⟩ := exists_norm_wdsF_le hK (hKU.trans hU) F
  set dv : ℕ → Fin 3 → E3 → E3 →L[ℝ] ℂ := fun n j z => fderiv ℝ (fun y => v n y j) z
  have hdvc : ∀ n j, Continuous (dv n j) := fun n j => by
    set P : Vec3C →L[ℝ] ℂ := (EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ
    have he : dv n j = fun z => P.comp (fderiv ℝ (v n) z) := funext fun z => by
      change fderiv ℝ (P ∘ v n) z = _
      rw [fderiv_comp z P.differentiableAt ((hv n).differentiable one_ne_zero z),
        ContinuousLinearMap.fderiv]
    rw [he]
    exact continuous_const.clm_comp ((hv n).continuous_fderiv one_ne_zero)
  have hpt : ∀ n, ∀ z ∈ K, ‖ch.dsF F (v n) z - wdsF ch F v₀ Dv₀ z‖ₑ ≤
      ENNReal.ofReal M * (‖v n z - v₀ z‖ₑ + ∑ j, ‖dv n j z - Dv₀ j z‖ₑ) := fun n z hz => by
    rw [← wdsF_eq_dsF F (hU (hKU hz)) (fun j => differentiableAt_coord (hv n) j z)
      (Dv := dv n) (fun j => rfl), wdsF_sub]
    have h := hMb z hz (v n - v₀) (dv n - Dv₀)
    simp only [Pi.sub_apply] at h
    rw [← ofReal_norm, ← ofReal_norm]
    simp only [← ofReal_norm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _),
      ← ENNReal.ofReal_add (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      ← ENNReal.ofReal_mul hM]
    exact ENNReal.ofReal_le_ofReal h
  have hKm := hK.isClosed.measurableSet
  have hb : ∀ n, ∫⁻ z in K, ‖ch.dsF F (v n) z - wdsF ch F v₀ Dv₀ z‖ₑ ≤
      ENNReal.ofReal M * ((∫⁻ z in K, ‖v n z - v₀ z‖ₑ) +
        ∑ j, ∫⁻ z in K, ‖dv n j z - Dv₀ j z‖ₑ) := fun n => by
    refine (setLIntegral_mono' hKm (hpt n)).trans_eq ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left' (f := fun z => ‖v n z - v₀ z‖ₑ)
        (((hv n).continuous.aestronglyMeasurable.sub
          (hv₀.mono_measure (Measure.restrict_mono hKU le_rfl))).eNorm),
      lintegral_finsetSum' (f := fun j z => ‖dv n j z - Dv₀ j z‖ₑ) _ fun j _ =>
        ((hdvc n j).aestronglyMeasurable.sub
          ((hDv₀ j).mono_measure (Measure.restrict_mono hKU le_rfl))).eNorm]
  have hlim : Tendsto (fun n => ENNReal.ofReal M * ((∫⁻ z in K, ‖v n z - v₀ z‖ₑ) +
      ∑ j, ∫⁻ z in K, ‖dv n j z - Dv₀ j z‖ₑ)) atTop (𝓝 0) := by
    have h := (htv K hKU hK).add (tendsto_finsetSum Finset.univ fun j _ => htD j K hKU hK)
    simp only [Finset.sum_const_zero, add_zero] at h
    simpa using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) hb

/-- **`wdsF` of a measurable field is measurable** on the region (its coefficients are continuous
there). -/
theorem aestronglyMeasurable_wdsF (F : ℝ) {U : Set E3} (hr : MeasurableSet U)
    (hUr : U ⊆ ch.region) {v₀ : E3 → Vec3C} {Dv₀ : Fin 3 → E3 → E3 →L[ℝ] ℂ}
    (hv : AEStronglyMeasurable v₀ (volume.restrict U))
    (hD : ∀ j, AEStronglyMeasurable (Dv₀ j) (volume.restrict U)) :
    AEStronglyMeasurable (wdsF ch F v₀ Dv₀) (volume.restrict U) := by
  set μ := volume.restrict U
  have hex : AEStronglyMeasurable (ex ch F) μ :=
    ((contDiffOn_ex F).continuousOn.mono hUr).aestronglyMeasurable hr
  have hdex : AEStronglyMeasurable (fun z => fderiv ℝ (ex ch F) z) μ :=
    (((contDiffOn_ex F).continuousOn_fderiv_of_isOpen ch.isOpen_region
      (by norm_num)).mono hUr).aestronglyMeasurable hr
  have hem : AEStronglyMeasurable (fun z => rexp (-F / ch.x z)) μ :=
    ((Real.continuous_exp.comp_continuousOn
      (ch.contDiffOn_div_x (-F)).continuousOn).mono hUr).aestronglyMeasurable hr
  have hfr : ∀ i, AEStronglyMeasurable (fun z => ch.frame z i) μ := fun i =>
    (ch.contDiff_frame i).continuous.aestronglyMeasurable
  have hΓ : ∀ k i j, AEStronglyMeasurable (fun z => (ch.Γs z k i j : ℂ)) μ := fun k i j =>
    (Complex.continuous_ofReal.comp ((((ch.contDiff_Γ k i j).continuous).add
      ((ch.contDiff_Γ k j i).continuous)).div_const 2)).aestronglyMeasurable
  have hvj : ∀ j, AEStronglyMeasurable (fun z => v₀ z j) μ := fun j =>
    (EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp_aestronglyMeasurable hv
  have happ : ∀ {A : E3 → E3 →L[ℝ] ℂ} {b : E3 → E3}, AEStronglyMeasurable A μ →
      AEStronglyMeasurable b μ → AEStronglyMeasurable (fun z => A z (b z)) μ := fun hA hb =>
    (ContinuousLinearMap.apply ℝ ℂ).aestronglyMeasurable_comp₂ (E := E3) hb hA
  have happR : ∀ {A : E3 → E3 →L[ℝ] ℝ} {b : E3 → E3}, AEStronglyMeasurable A μ →
      AEStronglyMeasurable b μ → AEStronglyMeasurable (fun z => A z (b z)) μ := fun hA hb =>
    (ContinuousLinearMap.apply ℝ ℝ).aestronglyMeasurable_comp₂ (E := E3) hb hA
  have hcg : ∀ i j, AEStronglyMeasurable
      (fun z => conjGrad ch F v₀ Dv₀ j z (ch.frame z i)) μ := fun i j => by
    have e : (fun z => conjGrad ch F v₀ Dv₀ j z (ch.frame z i)) = fun z =>
        ((ex ch F z : ℂ) * Dv₀ j z (ch.frame z i) +
          (fderiv ℝ (ex ch F) z (ch.frame z i) : ℂ) * v₀ z j) := funext fun z => by
      simp [conjGrad, Complex.real_smul]
    rw [e]
    exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable hex).mul
      (happ (hD j) (hfr i))).add
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable (happR hdex (hfr i))).mul (hvj j))
  have hw : ∀ i j, AEStronglyMeasurable (fun z => wdsym ch F v₀ Dv₀ z i j) μ := fun i j => by
    have hk : ∀ k, AEStronglyMeasurable (fun z => (ch.Γs z k i j : ℂ) * (ex ch F z • v₀ z k)) μ :=
      fun k => by
      have e : (fun z => (ch.Γs z k i j : ℂ) * (ex ch F z • v₀ z k)) =
          fun z => (ch.Γs z k i j : ℂ) * ((ex ch F z : ℂ) * v₀ z k) :=
        funext fun z => by rw [Complex.real_smul]
      rw [e]
      exact (hΓ k i j).mul ((Complex.continuous_ofReal.comp_aestronglyMeasurable hex).mul (hvj k))
    simp only [wdsym]
    exact ((continuous_id.div_const (2 : ℂ)).comp_aestronglyMeasurable
      ((hcg i j).add (hcg j i))).sub (Finset.aestronglyMeasurable_fun_sum _ fun k _ => hk k)
  have hT : AEStronglyMeasurable (fun z => toSym6 (wdsym ch F v₀ Dv₀ z)) μ := by
    have e : (fun z => toSym6 (wdsym ch F v₀ Dv₀ z)) = fun z => ∑ k : Fin 6,
        ((symCoef k : ℂ) * wdsym ch F v₀ Dv₀ z (symIdx k).1 (symIdx k).2) •
          (PiLp.single 2 k (1 : ℂ) : Sym6) := funext fun z => by
      ext l
      simp [toSym6, Pi.single_apply]
    rw [e]
    exact Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
      (aestronglyMeasurable_const.mul (hw _ _)).smul aestronglyMeasurable_const
  exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hem).smul hT

/-! ### The closure: weak gradient and `wdsF = lim dsF` (REVIEW_1691 C1) -/

theorem L1locTendsto_coord {U : Set E3} {v : ℕ → E3 → Vec3C} {v₀ : E3 → Vec3C}
    (h : L1locTendsto v v₀ U) (j : Fin 3) :
    L1locTendsto (fun n z => v n z j) (fun z => v₀ z j) U := fun K hKU hK => by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h K hKU hK)
    (fun _ => bot_le) fun n => lintegral_mono fun z => ?_
  rw [← PiLp.sub_apply]
  exact eNorm_le_iff_norm_le.2 (PiLp.norm_apply_le _ j) |>.trans_eq rfl

/-- **The closure element (REVIEW_1691 C1).** Let `C¹` fields `v n` converge to `v₀`, and their
component derivatives to `Dv₀`, in `L¹_loc(U)`, `U ⊆ region` open. Then each component of `v₀` has
`Dv₀ j` as a weak gradient on `U`, and if `dsF (v n) → g` in `L¹_loc(U)` as well, then
`wdsF v₀ Dv₀ = g` a.e. on `U`. With `g = 0` this is the input `wdsF_uniqueContinuation` takes. -/
theorem closure_weak {U : Set E3} (hU : IsOpen U) (hUr : U ⊆ ch.region) (F : ℝ)
    {v : ℕ → E3 → Vec3C} (hv : ∀ n, ContDiff ℝ 1 (v n)) {v₀ : E3 → Vec3C}
    {Dv₀ : Fin 3 → E3 → E3 →L[ℝ] ℂ} (hv₀ : ∀ j, LocallyIntegrableOn (fun z => v₀ z j) U)
    (hDv₀ : ∀ j, LocallyIntegrableOn (Dv₀ j) U)
    (hv₀m : AEStronglyMeasurable v₀ (volume.restrict U))
    (hDv₀m : ∀ j, AEStronglyMeasurable (Dv₀ j) (volume.restrict U))
    (htv : L1locTendsto v v₀ U)
    (htD : ∀ j, L1locTendsto (fun n z => fderiv ℝ (fun y => v n y j) z) (Dv₀ j) U) :
    (∀ j, HasWeakGradOn (fun z => v₀ z j) (Dv₀ j) U) ∧
      ∀ g : E3 → Sym6, AEStronglyMeasurable g volume →
        L1locTendsto (fun n => ch.dsF F (v n)) g U →
        ∀ᵐ z ∂volume.restrict U, wdsF ch F v₀ Dv₀ z = g z := by
  have hc : ∀ n j, ContDiff ℝ 1 fun y => v n y j := fun n j =>
    ((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ).contDiff.comp (hv n)
  refine ⟨fun j => ?_, fun g hgm htg => ?_⟩
  · refine hasWeakGradOn_of_tendsto (w := fun n z => v n z j)
      (G := fun n z => fderiv ℝ (fun y => v n y j) z)
      (fun n => (hc n j).continuous.locallyIntegrable.locallyIntegrableOn U)
      (fun n => ((hc n j).continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn U)
      (hv₀ j) (hDv₀ j) (fun n => hasWeakGradOn_of_contDiff (hc n j) U)
      (L1locTendsto_coord htv j) (htD j)
  · have hw := L1locTendsto_dsF hUr F hv hv₀m hDv₀m htv htD
    refine ae_restrict_of_compact hU fun K hKU hK => ?_
    exact ae_eq_of_L1locTendsto hw htg hKU hK
      (fun n => ((continuousOn_dsF (ch := ch) F (hv n)).mono
        (hKU.trans hUr)).aestronglyMeasurable hK.isClosed.measurableSet)
      ((aestronglyMeasurable_wdsF F hU.measurableSet hUr hv₀m hDv₀m).mono_measure
        (Measure.restrict_mono hKU le_rfl)) hgm.restrict

/-! ### The collar Poincaré estimate for limits of `C¹` fields (REVIEW_1691 C2, REVIEW_1680 B3) -/

/-- Minkowski for `(∫ (c ‖·‖)²)^{1/2}`. -/
theorem rootSq_add_le {α E' : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E']
    (c : ℝ≥0∞) {f g : α → E'} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    (∫⁻ x, (c * ‖f x + g x‖ₑ) ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤
      (∫⁻ x, (c * ‖f x‖ₑ) ^ 2 ∂μ) ^ (1 / 2 : ℝ) + (∫⁻ x, (c * ‖g x‖ₑ) ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_Lp_add_le (p := 2) (μ := μ) (hf.eNorm.const_mul c)
    (hg.eNorm.const_mul c) (by norm_num)
  simp only [Pi.add_apply, ENNReal.rpow_two] at h
  refine le_trans ?_ h
  refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by norm_num)
  gcongr
  rw [← mul_add]
  gcongr
  exact eNorm_add_le _ _

variable {r : ℝ}

/-- **The collar Poincaré estimate (lemma 5b) for limits of `C¹` fields.** Let `C¹` fields `v n`
vanish on `S₂ \ A` (beyond `Σ₂`), with `∫_A ‖v n‖² < ∞`, converge to `v₀` in `L²(A)`, and let
`dsF (v n) → g` in `L²(S₂)` (weighted measure `μ_r`). Under the same smallness condition as
`collar_poincare`, `∫_A ‖v₀‖² ≤ C ∫_{S₂} (9 ‖g‖)²` with the same constant. -/
theorem collar_poincare_closure (G : CollarGeom ch r) {F : ℝ} (hF : 0 < F)
    (hsmall : G.Clin * Fintype.card G.ι *
      ((G.J * ENNReal.ofReal (2 * Real.exp (-(2 * (F * G.cone) * G.L)))) * 9 +
        2 * (G.J * ENNReal.ofReal (2 / (F * G.cone) ^ 2)) * ENNReal.ofReal (27 * G.ΓB) ^ 2) ≤ 2⁻¹)
    {v : ℕ → E3 → Vec3C} (hv : ∀ n, ContDiff ℝ 1 (v n))
    (hv0 : ∀ n, ∀ p ∈ G.S₂ \ G.A, v n p = 0)
    (hfin : ∀ n, ∫⁻ p in G.A, ‖v n p‖ₑ ^ 2 ∂ch.measureF r ≠ ∞)
    {v₀ : E3 → Vec3C} {g : E3 → Sym6}
    (hv₀ : AEStronglyMeasurable v₀ ((ch.measureF r).restrict G.A))
    (hg : AEStronglyMeasurable g ((ch.measureF r).restrict G.S₂))
    (htv : Tendsto (fun n => ∫⁻ p in G.A, ‖v n p - v₀ p‖ₑ ^ 2 ∂ch.measureF r) atTop (𝓝 0))
    (htg : Tendsto (fun n => ∫⁻ p in G.S₂, ‖ch.dsF F (v n) p - g p‖ₑ ^ 2 ∂ch.measureF r) atTop
      (𝓝 0)) :
    ∫⁻ p in G.A, ‖v₀ p‖ₑ ^ 2 ∂ch.measureF r ≤
      2 * (G.Clin * Fintype.card G.ι * (2 * (G.J * ENNReal.ofReal (2 / (F * G.cone) ^ 2)))) *
        ∫⁻ p in G.S₂, (9 * ‖g p‖ₑ) ^ 2 ∂ch.measureF r := by
  set μ := ch.measureF r
  set C := 2 * (G.Clin * Fintype.card G.ι * (2 * (G.J * ENNReal.ofReal (2 / (F * G.cone) ^ 2))))
  set e : ℝ≥0∞ := ENNReal.ofReal (2 * Real.exp (-(2 * (F * G.cone) * G.L)))
  -- the constant is finite
  have hC : C ≠ ∞ := by
    have h1 : G.Clin * Fintype.card G.ι * (G.J * e * 9) ≤ 2⁻¹ :=
      le_trans (by gcongr; exact le_self_add) hsmall
    have h1' : G.Clin * Fintype.card G.ι * G.J * (e * 9) ≠ ∞ := by
      rw [show G.Clin * Fintype.card G.ι * G.J * (e * 9) =
        G.Clin * Fintype.card G.ι * (G.J * e * 9) by ring]
      exact ne_top_of_le_ne_top (by simp) h1
    have he : e * 9 ≠ 0 := mul_ne_zero (by simp [e, Real.exp_pos]) (by norm_num)
    have hN : G.Clin * Fintype.card G.ι * G.J ≠ ∞ := fun h => h1' (by rw [h, ENNReal.top_mul he])
    rw [show C = G.Clin * Fintype.card G.ι * G.J *
      (4 * ENNReal.ofReal (2 / (F * G.cone) ^ 2)) by simp only [C]; ring]
    exact ENNReal.mul_ne_top hN (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
  have hdsm : ∀ n, AEStronglyMeasurable (ch.dsF F (v n)) (μ.restrict G.S₂) := fun n =>
    (measurable_dsF ch G.measurable_x F (hv n).continuous).aestronglyMeasurable
  have hvm : ∀ n, AEStronglyMeasurable (v n) (μ.restrict G.A) := fun n =>
    (hv n).continuous.aestronglyMeasurable
  set R : (E3 → Vec3C) → ℝ≥0∞ := fun w => (∫⁻ p in G.A, (1 * ‖w p‖ₑ) ^ 2 ∂μ) ^ (1 / 2 : ℝ)
  set R9 : (E3 → Sym6) → ℝ≥0∞ := fun w => (∫⁻ p in G.S₂, (9 * ‖w p‖ₑ) ^ 2 ∂μ) ^ (1 / 2 : ℝ)
  have hhalf : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  -- the estimate for each `v n`, rooted
  have hpn : ∀ n, R (v n) ≤ C ^ (1 / 2 : ℝ) * R9 (ch.dsF F (v n)) := fun n => by
    have h : ∫⁻ p in G.A, ‖v n p‖ₑ ^ 2 ∂μ ≤
        C * ∫⁻ p in G.S₂, (9 * ‖ch.dsF F (v n) p‖ₑ) ^ 2 ∂μ :=
      (collar_poincare G hF (hv n) (hv0 n) (hfin n) hsmall).trans_eq (by simp only [C]; ring)
    simp only [R, R9, one_mul]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    exact ENNReal.rpow_le_rpow h (by norm_num)
  have hpt : ∀ n, R v₀ ≤ R (fun p => v₀ p - v n p) +
      C ^ (1 / 2 : ℝ) * (R9 g + R9 (fun p => ch.dsF F (v n) p - g p)) := fun n => by
    have h1 : R v₀ ≤ R (fun p => v₀ p - v n p) + R (v n) := by
      have := rootSq_add_le (μ := μ.restrict G.A) 1 (hv₀.sub (hvm n)) (hvm n)
      simpa [R] using this
    have h2 : R9 (ch.dsF F (v n)) ≤ R9 g + R9 (fun p => ch.dsF F (v n) p - g p) := by
      have := rootSq_add_le (μ := μ.restrict G.S₂) 9 hg ((hdsm n).sub hg)
      simpa [R9] using this
    exact h1.trans (add_le_add le_rfl ((hpn n).trans (mul_le_mul' le_rfl h2)))
  -- the error terms tend to `0`
  have hroot : ∀ (c : ℝ≥0∞), c ≠ ∞ → ∀ t : ℕ → ℝ≥0∞, Tendsto t atTop (𝓝 0) →
      Tendsto (fun n => (c ^ 2 * t n) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := fun c hc t ht => by
    have h := ENNReal.Tendsto.const_mul ht (Or.inr (ENNReal.pow_ne_top hc (n := 2)))
    rw [mul_zero] at h
    have := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp h
    simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using this
  have he1 : Tendsto (fun n => R (fun p => v₀ p - v n p)) atTop (𝓝 0) := by
    have := hroot 1 ENNReal.one_ne_top _ htv
    refine this.congr fun n => ?_
    simp only [R, one_pow, one_mul]
    congr 1
    refine lintegral_congr fun p => ?_
    rw [← eNorm_neg, neg_sub]
  have he2 : Tendsto (fun n => R9 (fun p => ch.dsF F (v n) p - g p)) atTop (𝓝 0) := by
    have := hroot 9 (by norm_num) _ htg
    refine this.congr fun n => ?_
    simp only [R9, mul_pow]
    rw [lintegral_const_mul' _ _ (by norm_num)]
  have hlim : Tendsto (fun n => R (fun p => v₀ p - v n p) +
      C ^ (1 / 2 : ℝ) * (R9 g + R9 (fun p => ch.dsF F (v n) p - g p))) atTop
      (𝓝 (C ^ (1 / 2 : ℝ) * R9 g)) := by
    have h := ENNReal.Tendsto.const_mul ((tendsto_const_nhds (x := R9 g)).add he2)
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC)) (a := C ^ (1 / 2 : ℝ))
    simpa using he1.add h
  have hfinal : R v₀ ≤ C ^ (1 / 2 : ℝ) * R9 g := ge_of_tendsto' hlim hpt
  have hsq := ENNReal.rpow_le_rpow hfinal (by norm_num : (0 : ℝ) ≤ 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hhalf, hhalf, hhalf] at hsq
  simpa [R] using hsq

/-! ### From the weighted `L²(μ_r)` of C2 to the `L¹_loc` of C1 -/

theorem continuousOn_weight (r : ℝ) : ContinuousOn (ch.weight r) ch.region :=
  ch.contDiffOn_x.continuousOn.rpow_const fun z hz => Or.inl (ch.x_pos z hz).ne'

/-- **`L¹` on a compact set of the region is controlled by `L²(μ_r)`**: the density of `μ_r` is
bounded below there, so `∫_K f ≤ c (∫_K f² dμ_r)^{1/2}` with `c < ∞`. -/
theorem exists_lintegral_le_measureF {K : Set E3} (hK : IsCompact K) (hKr : K ⊆ ch.region)
    (r : ℝ) : ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ f : E3 → ℝ≥0∞, AEMeasurable f (volume.restrict K) →
      ∫⁻ z in K, f z ≤ c * (∫⁻ z in K, f z ^ 2 ∂ch.measureF r) ^ (1 / 2 : ℝ) := by
  rcases K.eq_empty_or_nonempty with hKe | hKn
  · exact ⟨0, ENNReal.zero_ne_top, fun f _ => by simp [hKe]⟩
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKn ((continuousOn_weight (ch := ch) r).mono hKr)
  set m := ch.weight r z₀
  have hm : 0 < m := ch.weight_pos r (hKr hz₀)
  have hKm := hK.isClosed.measurableSet
  refine ⟨ENNReal.ofReal m⁻¹ ^ (1 / 2 : ℝ) * volume K ^ (1 / 2 : ℝ),
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK.measure_lt_top.ne), fun f hf => ?_⟩
  -- Cauchy-Schwarz against `1` on `K`
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict K) Real.HolderConjugate.two_two
    hf aemeasurable_const (g := fun _ => 1)
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ,
    one_mul] at hcs
  -- the weight is at least `m` on `K`
  have hdens : ∀ z ∈ K, ENNReal.ofReal m ≤ (ch.dens r z : ℝ≥0∞) := fun z hz => by
    simp only [ScatChart.dens, indicator_of_mem (hKr hz)]
    rw [ENNReal.ofReal, ENNReal.coe_le_coe]
    exact Real.toNNReal_le_toNNReal (hmin hz)
  have hw : ∫⁻ z in K, f z ^ (2 : ℝ) ≤ ENNReal.ofReal m⁻¹ * ∫⁻ z in K, f z ^ 2 ∂ch.measureF r := by
    rw [ScatChart.measureF, restrict_withDensity hKm, lintegral_withDensity_eq_lintegral_mul₀'
      (ch.measurable_dens r).coe_nnreal_ennreal.aemeasurable
      ((hf.pow_const 2).mono_ac (withDensity_absolutelyContinuous _ _)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hKm fun z hz => ?_
    rw [ENNReal.rpow_two, Pi.mul_apply, ← mul_assoc]
    refine le_mul_of_one_le_left bot_le ?_
    calc (1 : ℝ≥0∞) = ENNReal.ofReal m⁻¹ * ENNReal.ofReal m := by
          rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hm.ne', ENNReal.ofReal_one]
      _ ≤ _ := by gcongr; exact hdens z hz
  calc ∫⁻ z in K, f z ≤ (∫⁻ z in K, f z ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * volume K ^ (1 / 2 : ℝ) := hcs
    _ ≤ (ENNReal.ofReal m⁻¹ * ∫⁻ z in K, f z ^ 2 ∂ch.measureF r) ^ (1 / 2 : ℝ) *
        volume K ^ (1 / 2 : ℝ) := by gcongr
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]; ring

/-- **C2's convergence gives C1's.** Convergence in `L²(S₂, μ_r)` gives `L¹_loc(U)` convergence
for every open `U ⊆ S₂ ∩ region` (for the Lebesgue measure). -/
theorem L1locTendsto_of_measureF {V : Type*} [NormedAddCommGroup V] {r : ℝ} {S U : Set E3}
    (hUS : U ⊆ S) (hUr : U ⊆ ch.region) {f : ℕ → E3 → V} {f₀ : E3 → V}
    (hf : ∀ n, AEStronglyMeasurable (f n) (volume.restrict U))
    (hf₀ : AEStronglyMeasurable f₀ (volume.restrict U))
    (ht : Tendsto (fun n => ∫⁻ z in S, ‖f n z - f₀ z‖ₑ ^ 2 ∂ch.measureF r) atTop (𝓝 0)) :
    L1locTendsto f f₀ U := fun K hKU hK => by
  obtain ⟨c, hc, hle⟩ := exists_lintegral_le_measureF hK (hKU.trans hUr) r
  have hK' : Tendsto (fun n => ∫⁻ z in K, ‖f n z - f₀ z‖ₑ ^ 2 ∂ch.measureF r) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
      fun n => lintegral_mono_set (hKU.trans hUS)
  have hr := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp hK'
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hr
  have hb := ENNReal.Tendsto.const_mul hr (Or.inr hc)
  rw [mul_zero] at hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => bot_le)
    fun n => hle _ ((((hf n).sub hf₀).mono_measure (Measure.restrict_mono hKU le_rfl)).eNorm)


end Chart

end MathlibExt.Analysis.Scattering.CollarPoincareDensity3D
