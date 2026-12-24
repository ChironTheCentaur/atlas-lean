/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Dynamics.Ergodic.Ergodic
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LimitFieldClustering

/-!
# Clustering of the Limit Field

Every limit field `X` of the critical three-dimensional Ising model, along any sequence of scales,
is **mixing** under translations: far away regions become independent. With
`shift b X = (f ↦ X (f(· - b)))`:

* `IsFieldLimit.mixing_L2`: `𝔼[F · (G ∘ shift b)] → 𝔼[F] 𝔼[G]` as `|b| → ∞` for all square
  integrable functions `F`, `G` of the field;
* `IsFieldLimit.mixing`: `μ (S ∩ (shift b)⁻¹ T) → μ S · μ T` for all events `S`, `T`;
* `IsFieldLimit.moment_clustering`: the moments cluster,
  `𝔼[∏ X(f_i) ∏ X(g_j(· - b))] → 𝔼[∏ X(f_i)] 𝔼[∏ X(g_j)]`;
* `IsFieldLimit.ergodic_shift`: the law is ergodic under each translation by `b ≠ 0`.

The decay of the covariance of bounded Lipschitz functions of finitely many `X f` comes from
`exists_cov_le`; these functions span a dense subspace of `L²` (`span_lipCyl_dense`).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Field

open MeasureTheory Filter Topology Finset
open scoped BoundedContinuousFunction CompactlySupported InnerProductSpace ENNReal
open StatMech.Ising.Scaling.AngularInduction StatMech.Ising.Scaling.Transfer

/-! ## Weak convergence of bounded families is tested on a dense subspace -/

lemma tendsto_inner_of_dense {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : Set H} (hS : (Submodule.span ℝ S).topologicalClosure = ⊤) {l : Filter ι} {a : ι → H}
    {c : H} {C : ℝ} (ha : ∀ b, ‖a b‖ ≤ C)
    (h : ∀ F ∈ S, Tendsto (fun b => ⟪F, a b⟫_ℝ) l (𝓝 ⟪F, c⟫_ℝ)) (F : H) :
    Tendsto (fun b => ⟪F, a b⟫_ℝ) l (𝓝 ⟪F, c⟫_ℝ) := by
  have h' : ∀ F ∈ Submodule.span ℝ S, Tendsto (fun b => ⟪F, a b⟫_ℝ) l (𝓝 ⟪F, c⟫_ℝ) := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem F hF => exact h F hF
    | zero => simpa only [inner_zero_left] using tendsto_const_nhds
    | add F G _ _ h1 h2 => simpa only [inner_add_left] using h1.add h2
    | smul r F _ h1 => simpa only [real_inner_smul_left] using h1.const_mul r
  rw [Metric.tendsto_nhds]
  intro ε hε
  set D := |C| + ‖c‖ + 1
  have hD : 0 < D := by positivity
  have hF : F ∈ closure (Submodule.span ℝ S : Set H) := by
    rw [← Submodule.topologicalClosure_coe, hS]; trivial
  obtain ⟨F', hF', hd⟩ := Metric.mem_closure_iff.mp hF (ε / (2 * D)) (by positivity)
  rw [dist_eq_norm] at hd
  filter_upwards [Metric.tendsto_nhds.mp (h' F' hF') (ε / 2) (by positivity)] with b hb
  rw [Real.dist_eq] at hb ⊢
  have e : ⟪F, a b⟫_ℝ - ⟪F, c⟫_ℝ = ⟪F - F', a b⟫_ℝ - ⟪F - F', c⟫_ℝ + (⟪F', a b⟫_ℝ - ⟪F', c⟫_ℝ) := by
    simp only [inner_sub_left]; ring
  have h1 : |⟪F - F', a b⟫_ℝ| ≤ ‖F - F'‖ * |C| := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((ha b).trans (le_abs_self C)) (norm_nonneg _))
  have h2 : |⟪F - F', c⟫_ℝ| ≤ ‖F - F'‖ * ‖c‖ := abs_real_inner_le_norm _ _
  have h3 : ‖F - F'‖ * D < ε / 2 := by
    calc _ < ε / (2 * D) * D := mul_lt_mul_of_pos_right hd hD
      _ = ε / 2 := by field_simp
  have h4 : ‖F - F'‖ * D = ‖F - F'‖ * |C| + ‖F - F'‖ * ‖c‖ + ‖F - F'‖ := by simp only [D]; ring
  rw [e]
  refine (abs_add_le _ _).trans_lt ?_
  linarith [abs_sub ⟪F - F', a b⟫_ℝ ⟪F - F', c⟫_ℝ, norm_nonneg (F - F')]

/-! ## Bounded Lipschitz functions of finitely many coordinates are dense in `L²` -/

section Dense

variable {κ : Type*}

/-- The events `{(X f₁, …, X f_k) ∈ C}` with `C` closed. -/
def closedCyl (κ : Type*) : Set (Set (κ → ℝ)) :=
  {S | ∃ (k : ℕ) (f : Fin k → κ) (C : Set (Fin k → ℝ)), IsClosed C ∧
    S = (fun X i => X (f i)) ⁻¹' C}

lemma measurable_coords {k : ℕ} (f : Fin k → κ) : Measurable fun (X : κ → ℝ) i => X (f i) :=
  Measurable.of_eval fun i => measurable_pi_apply (f i)

lemma isPiSystem_closedCyl : IsPiSystem (closedCyl κ) := by
  rintro _ ⟨k, f, C, hC, rfl⟩ _ ⟨l, g, D, hD, rfl⟩ -
  refine ⟨k + l, Fin.append f g, (fun v i => v (Fin.castAdd l i)) ⁻¹' C ∩
    (fun v i => v (Fin.natAdd k i)) ⁻¹' D, (hC.preimage (by fun_prop)).inter
      (hD.preimage (by fun_prop)), ?_⟩
  ext X
  simp

lemma generateFrom_closedCyl :
    (MeasurableSpace.pi : MeasurableSpace (κ → ℝ)) =
      MeasurableSpace.generateFrom (closedCyl κ) := by
  refine le_antisymm (iSup_le fun a => ?_) (MeasurableSpace.generateFrom_le ?_)
  · rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_isClosed,
      MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_mono ?_
    rintro _ ⟨C, hC, rfl⟩
    exact ⟨1, fun _ => a, (fun v => v 0) ⁻¹' C, IsClosed.preimage (by fun_prop) hC, rfl⟩
  · rintro _ ⟨k, f, C, hC, rfl⟩
    exact measurable_coords f hC.measurableSet

variable (μ : Measure (κ → ℝ))

/-- The classes in `L²` of bounded Lipschitz functions of finitely many coordinates. -/
def lipCyl : Set (Lp ℝ 2 μ) :=
  {F | ∃ (k : ℕ) (f : Fin k → κ) (G : (Fin k → ℝ) →ᵇ ℝ) (L : ℝ), 0 ≤ L ∧ LipOne L G ∧
    F =ᵐ[μ] fun X => G fun i => X (f i)}

variable {μ} [IsProbabilityMeasure μ]

lemma memLp_cyl {k : ℕ} (f : Fin k → κ) (G : (Fin k → ℝ) →ᵇ ℝ) (p : ℝ≥0∞) :
    MemLp (fun X : κ → ℝ => G fun i => X (f i)) p μ :=
  MemLp.of_bound (G.continuous.measurable.comp (measurable_coords f)).aestronglyMeasurable ‖G‖
    (Eventually.of_forall fun _ => G.norm_coe_le_norm _)

/-- The function `v ↦ max 0 (1 - m · dist(v, C))`. -/
noncomputable def cutFun {k : ℕ} (C : Set (Fin k → ℝ)) (m : ℕ) : (Fin k → ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun v => max 0 (1 - m * Metric.infDist v C))
    (continuous_const.max (continuous_const.sub (continuous_const.mul
      (Metric.continuous_infDist_pt C)))) 1 fun v => by
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by
      have : 0 ≤ (m : ℝ) * Metric.infDist v C := mul_nonneg m.cast_nonneg Metric.infDist_nonneg
      linarith)

lemma cutFun_apply {k : ℕ} (C : Set (Fin k → ℝ)) (m : ℕ) (v : Fin k → ℝ) :
    cutFun C m v = max 0 (1 - m * Metric.infDist v C) := rfl

lemma abs_cutFun_le {k : ℕ} (C : Set (Fin k → ℝ)) (m : ℕ) (v : Fin k → ℝ) :
    |cutFun C m v| ≤ 1 := by
  rw [cutFun_apply, abs_of_nonneg (le_max_left _ _)]
  refine max_le zero_le_one ?_
  have : 0 ≤ (m : ℝ) * Metric.infDist v C := mul_nonneg m.cast_nonneg Metric.infDist_nonneg
  linarith

lemma dist_le_sum_abs {k : ℕ} (u v : Fin k → ℝ) : dist u v ≤ ∑ i, |u i - v i| :=
  (dist_pi_le_iff (sum_nonneg fun _ _ => abs_nonneg _)).mpr fun i => by
    rw [Real.dist_eq]
    exact single_le_sum (f := fun i => |u i - v i|) (fun _ _ => abs_nonneg _) (mem_univ i)

lemma lipOne_cutFun {k : ℕ} (C : Set (Fin k → ℝ)) (m : ℕ) : LipOne (m : ℝ) (cutFun C m) :=
  fun u v => by
    rw [cutFun_apply, cutFun_apply]
    rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
    refine (abs_max_sub_max_le_abs _ _ (0 : ℝ)).trans ?_
    rw [show 1 - (m : ℝ) * Metric.infDist u C - (1 - m * Metric.infDist v C) =
      -(m * (Metric.infDist u C - Metric.infDist v C)) by ring, abs_neg, abs_mul,
      abs_of_nonneg (m.cast_nonneg : (0 : ℝ) ≤ m)]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (dist_le_sum_abs u v)) m.cast_nonneg
    have := (Metric.lipschitz_infDist_pt C).dist_le_mul u v
    simpa [Real.dist_eq] using this

lemma tendsto_cutFun {k : ℕ} {C : Set (Fin k → ℝ)} (hC : IsClosed C) (hne : C.Nonempty)
    (v : Fin k → ℝ) :
    Tendsto (fun m => cutFun C m v) atTop (𝓝 (C.indicator (fun _ => (1 : ℝ)) v)) := by
  by_cases hv : v ∈ C
  · rw [Set.indicator_of_mem hv]
    refine tendsto_const_nhds.congr fun m => ?_
    rw [cutFun_apply, Metric.infDist_zero_of_mem hv]; simp
  · rw [Set.indicator_of_notMem hv]
    have hpos : 0 < Metric.infDist v C := (hC.notMem_iff_infDist_pos hne).mp hv
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist v C)
    filter_upwards [eventually_ge_atTop N] with m hm
    have h1 : 1 < (m : ℝ) * Metric.infDist v C := by
      rw [div_lt_iff₀ hpos] at hN
      have : (N : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    rw [cutFun_apply, max_eq_left (by linarith)]

/-- **Bounded Lipschitz functions of finitely many coordinates span a dense subspace of `L²`** of
every probability measure on `κ → ℝ`. -/
theorem span_lipCyl_dense : (Submodule.span ℝ (lipCyl μ)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro F hF
  have hFi : Integrable F μ := (Lp.memLp F).integrable one_le_two
  have h0 : ∀ (k : ℕ) (f : Fin k → κ) (G : (Fin k → ℝ) →ᵇ ℝ) (L : ℝ), 0 ≤ L → LipOne L G →
      ∫ X, G (fun i => X (f i)) * F X ∂μ = 0 := fun k f G L hL hG => by
    have h1 := (Submodule.mem_orthogonal _ _).mp hF ((memLp_cyl f G 2).toLp _)
      (Submodule.subset_span ⟨k, f, G, L, hL, hG, (memLp_cyl f G 2).coeFn_toLp⟩)
    rw [L2.inner_def] at h1
    rw [← h1]
    refine integral_congr_ae ((memLp_cyl f G 2).coeFn_toLp.mono fun X hX => ?_)
    simp only [hX, RCLike.inner_apply, conj_trivial]
    ring
  have hset : ∀ S, MeasurableSet S → ∫ X in S, F X ∂μ = 0 := by
    refine fun S hS => MeasurableSpace.induction_on_inter
      (C := fun S _ => ∫ X in S, F X ∂μ = 0) generateFrom_closedCyl isPiSystem_closedCyl
      (by simp) ?_ ?_ ?_ S hS
    · rintro _ ⟨k, f, C, hC, rfl⟩
      rcases C.eq_empty_or_nonempty with rfl | hne
      · simp
      have hm := measurable_coords f hC.measurableSet
      have t : Tendsto (fun m : ℕ => ∫ X, cutFun C m (fun i => X (f i)) * F X ∂μ) atTop
          (𝓝 (∫ X, C.indicator (fun _ => (1 : ℝ)) (fun i => X (f i)) * F X ∂μ)) := by
        refine tendsto_integral_of_dominated_convergence (fun X => |F X|) (fun m => ?_) hFi.abs
          (fun m => Eventually.of_forall fun X => ?_) (Eventually.of_forall fun X => ?_)
        · exact (memLp_cyl f (cutFun C m) 2).aestronglyMeasurable.mul hFi.aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (abs_cutFun_le _ _ _)
        · exact (tendsto_cutFun hC hne _).mul_const _
      simp only [h0 k f (cutFun C _) _ (Nat.cast_nonneg _) (lipOne_cutFun C _)] at t
      rw [← integral_indicator hm]
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun X => ?_))
        (tendsto_nhds_unique t tendsto_const_nhds)
      by_cases hX : (fun i => X (f i)) ∈ C
      · simp [Set.indicator, hX]
      · simp [Set.indicator, hX]
    · intro S hS h1
      have h2 := integral_add_compl hS hFi
      have h3 := h0 0 (fun i => i.elim0) (BoundedContinuousFunction.const _ 1) 0 le_rfl
        fun _ _ => by simp
      simp only [BoundedContinuousFunction.const_apply, one_mul] at h3
      linarith
    · intro S hd hm h1
      rw [integral_iUnion hm hd hFi.integrableOn]
      simp [h1]
  have := ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => hFi.integrableOn)
    fun S hS _ => hset S hS
  exact (Lp.eq_zero_iff_ae_eq_zero).mpr this

end Dense

/-! ## Translations -/

variable {d : ℕ}

/-- The translate `f(· - b)` of a test. -/
noncomputable def translate (b : Fin d → ℝ) (f : Test d) : Test d :=
  pull (Homeomorph.addRight (-b)) f

lemma translate_apply (b : Fin d → ℝ) (f : Test d) (z : Fin d → ℝ) :
    translate b f z = f (z - b) := by simp [translate, sub_eq_add_neg]

/-- The translated field, `(shift b X) f = X (f(· - b))`. -/
noncomputable def shift (b : Fin d → ℝ) (X : Test d → ℝ) : Test d → ℝ := fun f => X (translate b f)

/-- Translations preserve the law of the limit field. -/
lemma IsFieldLimit.measurePreserving_shift {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test d → ℝ)}
    (h : IsFieldLimit φ μ) (hd : 2 < d) (hφ : Tendsto φ atTop atTop) (b : Fin d → ℝ) :
    MeasurePreserving (shift b) (μ : Measure (Test d → ℝ)) μ :=
  ⟨measurable_pull _, h.map_translate hd hφ b⟩

lemma IsFieldLimit.integral_shift {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test d → ℝ)}
    (h : IsFieldLimit φ μ) (hd : 2 < d) (hφ : Tendsto φ atTop atTop) (b : Fin d → ℝ)
    {F : (Test d → ℝ) → ℝ} (hF : AEStronglyMeasurable F (μ : Measure (Test d → ℝ))) :
    ∫ X, F (shift b X) ∂(μ : Measure (Test d → ℝ)) = ∫ X, F X ∂(μ : Measure (Test d → ℝ)) := by
  have hp := h.measurePreserving_shift hd hφ b
  conv_rhs => rw [← hp.map_eq]
  rw [integral_map hp.aemeasurable (by rwa [hp.map_eq])]

variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test 3 → ℝ)}

/-- Clustering for bounded Lipschitz functions of finitely many `X f`. -/
theorem IsFieldLimit.tendsto_cyl (h : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop) {k l : ℕ}
    (f : Fin k → Test 3) (g : Fin l → Test 3) {L L' : ℝ} (hL : 0 ≤ L) (hL' : 0 ≤ L')
    (G : (Fin k → ℝ) →ᵇ ℝ) (H : (Fin l → ℝ) →ᵇ ℝ) (hG : LipOne L G) (hH : LipOne L' H) :
    Tendsto (fun b => ∫ X, G (fun i => X (f i)) * H (fun j => shift b X (g j))
        ∂(μ : Measure (Test 3 → ℝ))) (cocompact (Fin 3 → ℝ))
      (𝓝 ((∫ X, G (fun i => X (f i)) ∂(μ : Measure (Test 3 → ℝ))) *
        ∫ X, H (fun j => X (g j)) ∂(μ : Measure (Test 3 → ℝ)))) := by
  obtain ⟨K, hK, key⟩ := exists_cov_le
  obtain ⟨A, -, hA⟩ := exists_common_box f
  obtain ⟨B, -, hB⟩ := exists_common_box g
  have hnorm : Tendsto (fun b : Fin 3 → ℝ => ‖b‖ - (A + B)) (cocompact (Fin 3 → ℝ)) atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_norm_cocompact_atTop)
  have hle : ∀ {A : ℕ} {f : Test 3} {y : Fin 3 → ℝ}, SupportedIn (A : ℝ) f → f y ≠ 0 → ‖y‖ ≤ A :=
    fun {A f y} hs hy => (pi_norm_le_iff_of_nonneg A.cast_nonneg).mpr fun i => hs y hy i
  set M := (∫ y, ∑ i, |f i y|) * ∫ y, ∑ j, |g j y|
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun b : Fin 3 → ℝ => L * L' * (K / (‖b‖ - (A + B)) * M))
      (cocompact (Fin 3 → ℝ)) (𝓝 0) := by
    have := ((hnorm.const_div_atTop K).mul_const M).const_mul (L * L')
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hnorm.eventually_ge_atTop 1] with b hb
  have h1 := key h hφ f (fun j => translate b (g j)) (‖b‖ - (A + B)) hb (fun i j y z hy hz => ?_)
    hL hL' G H hG hH
  · have h2 : ∫ X, H (fun j => X (translate b (g j))) ∂(μ : Measure (Test 3 → ℝ)) =
        ∫ X, H (fun j => X (g j)) ∂(μ : Measure (Test 3 → ℝ)) :=
      h.integral_shift two_lt_three hφ b (F := fun X => H fun j => X (g j))
        (memLp_cyl g H 2).aestronglyMeasurable
    have h3 : ∫ y, ∑ j, |translate b (g j) y| = ∫ y, ∑ j, |g j y| := by
      simp only [translate_apply]
      exact integral_sub_right_eq_self (fun y => ∑ j, |g j y|) b
    rw [h2, h3] at h1
    exact h1
  · rw [translate_apply] at hz
    have h2 := hle (hA i) hy
    have h3 := hle (hB j) hz
    have h4 : ‖b‖ ≤ ‖y - z‖ + (‖y‖ + ‖z - b‖) := by
      calc ‖b‖ = ‖-(y - z) + (y - (z - b))‖ := by congr 1; abel
        _ ≤ ‖y - z‖ + ‖y - (z - b)‖ := (norm_add_le _ _).trans_eq (by rw [norm_neg])
        _ ≤ _ := by gcongr; exact norm_sub_le _ _
    linarith

/-- **Mixing in `L²`**: `𝔼[F · (G ∘ shift b)] → 𝔼[F] 𝔼[G]` as `|b| → ∞`, for all square integrable
functions `F`, `G` of the limit field. -/
theorem IsFieldLimit.mixing_L2 (h : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop)
    {F G : (Test 3 → ℝ) → ℝ} (hF : MemLp F 2 (μ : Measure (Test 3 → ℝ)))
    (hG : MemLp G 2 (μ : Measure (Test 3 → ℝ))) :
    Tendsto (fun b => ∫ X, F X * G (shift b X) ∂(μ : Measure (Test 3 → ℝ)))
      (cocompact (Fin 3 → ℝ)) (𝓝 ((∫ X, F X ∂(μ : Measure (Test 3 → ℝ))) *
        ∫ X, G X ∂(μ : Measure (Test 3 → ℝ)))) := by
  have hp := h.measurePreserving_shift two_lt_three hφ
  let U : (Fin 3 → ℝ) →
      Lp ℝ 2 (μ : Measure (Test 3 → ℝ)) →ₗᵢ[ℝ] Lp ℝ 2 (μ : Measure (Test 3 → ℝ)) :=
    fun b => Lp.compMeasurePreservingₗᵢ ℝ (shift b) (hp b)
  let e : Lp ℝ 2 (μ : Measure (Test 3 → ℝ)) := (memLp_const (1 : ℝ)).toLp _
  have he : ∀ P : Lp ℝ 2 (μ : Measure (Test 3 → ℝ)), ⟪P, e⟫_ℝ =
      ∫ X, P X ∂(μ : Measure (Test 3 → ℝ)) := fun P => by
    rw [L2.inner_def]
    have h1 := (memLp_const (μ := (μ : Measure (Test 3 → ℝ))) (p := 2) (1 : ℝ)).coeFn_toLp
    refine integral_congr_ae (h1.mono fun X hX => ?_)
    simp only [e, hX, RCLike.inner_apply, conj_trivial, one_mul]
  have hU : ∀ (P Q : Lp ℝ 2 (μ : Measure (Test 3 → ℝ))) (b : Fin 3 → ℝ), ⟪P, U b Q⟫_ℝ =
      ∫ X, P X * Q (shift b X) ∂(μ : Measure (Test 3 → ℝ)) := fun P Q b => by
    rw [L2.inner_def]
    refine integral_congr_ae ((Lp.coeFn_compMeasurePreserving Q (hp b)).mono fun X hX => ?_)
    change ⟪P X, (Lp.compMeasurePreserving (shift b) (hp b) Q) X⟫_ℝ = _
    rw [hX, RCLike.inner_apply, conj_trivial, mul_comm]
    rfl
  -- both functions in the spanning set
  have h1 : ∀ P ∈ lipCyl (μ : Measure (Test 3 → ℝ)), ∀ Q ∈ lipCyl (μ : Measure (Test 3 → ℝ)),
      Tendsto (fun b => ⟪P, U b Q⟫_ℝ) (cocompact (Fin 3 → ℝ)) (𝓝 (⟪P, e⟫_ℝ * ⟪Q, e⟫_ℝ)) := by
    rintro P ⟨k, f, G₁, L, hL, hG₁, hP⟩ Q ⟨l, g, G₂, L', hL', hG₂, hQ⟩
    rw [he, he, integral_congr_ae hP, integral_congr_ae hQ]
    refine (h.tendsto_cyl hφ f g hL hL' G₁ G₂ hG₁ hG₂).congr fun b => ?_
    rw [hU]
    refine integral_congr_ae ?_
    filter_upwards [hP, (hp b).quasiMeasurePreserving.ae hQ] with X h1 h2
    rw [h1, h2]
  -- the first function arbitrary
  have h2 : ∀ P, ∀ Q ∈ lipCyl (μ : Measure (Test 3 → ℝ)),
      Tendsto (fun b => ⟪P, U b Q⟫_ℝ) (cocompact (Fin 3 → ℝ)) (𝓝 (⟪P, e⟫_ℝ * ⟪Q, e⟫_ℝ)) := by
    intro P Q hQ
    have := tendsto_inner_of_dense span_lipCyl_dense (a := fun b => U b Q) (c := ⟪Q, e⟫_ℝ • e)
      (fun b => ((U b).norm_map Q).le) (l := cocompact (Fin 3 → ℝ)) (fun P hP => by
        rw [real_inner_smul_right, mul_comm]; exact h1 P hP Q hQ) P
    rwa [real_inner_smul_right, mul_comm] at this
  -- both arbitrary
  have h3 : ∀ P Q, Tendsto (fun b => ⟪P, U b Q⟫_ℝ) (cocompact (Fin 3 → ℝ))
      (𝓝 (⟪P, e⟫_ℝ * ⟪Q, e⟫_ℝ)) := by
    intro P Q
    have hadj : ∀ b Q, ⟪Q, ContinuousLinearMap.adjoint (U b).toContinuousLinearMap P⟫_ℝ =
        ⟪P, U b Q⟫_ℝ := fun b Q => by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]; rfl
    have := tendsto_inner_of_dense span_lipCyl_dense
      (a := fun b => ContinuousLinearMap.adjoint (U b).toContinuousLinearMap P)
      (c := ⟪P, e⟫_ℝ • e) (C := ‖P‖) (l := cocompact (Fin 3 → ℝ)) (fun b => ?_)
      (fun Q hQ => by simp only [hadj, real_inner_smul_right]; exact h2 P Q hQ) Q
    · simpa only [hadj, real_inner_smul_right] using this
    · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_of_le_one_left (norm_nonneg _) (U b).norm_toContinuousLinearMap_le
  have h4 := h3 (hF.toLp F) (hG.toLp G)
  rw [he, he, integral_congr_ae hF.coeFn_toLp, integral_congr_ae hG.coeFn_toLp] at h4
  refine h4.congr fun b => ?_
  rw [hU]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp, (hp b).quasiMeasurePreserving.ae hG.coeFn_toLp] with X h1 h2
  rw [h1, h2]

/-- **Mixing**: distant events of the limit field become independent,
`μ (S ∩ (shift b)⁻¹ T) → μ S · μ T` as `|b| → ∞`. -/
theorem IsFieldLimit.mixing (h : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop)
    {S T : Set (Test 3 → ℝ)} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    Tendsto (fun b => (μ : Measure (Test 3 → ℝ)).real (S ∩ shift b ⁻¹' T))
      (cocompact (Fin 3 → ℝ))
      (𝓝 ((μ : Measure (Test 3 → ℝ)).real S * (μ : Measure (Test 3 → ℝ)).real T)) := by
  have hm : ∀ {S : Set (Test 3 → ℝ)}, MeasurableSet S →
      MemLp (S.indicator fun _ => (1 : ℝ)) 2 (μ : Measure (Test 3 → ℝ)) := fun hS =>
    (memLp_const (1 : ℝ)).indicator hS.nullMeasurableSet
  have hr : ∀ {S : Set (Test 3 → ℝ)}, MeasurableSet S →
      ∫ X, S.indicator (fun _ => (1 : ℝ)) X ∂(μ : Measure (Test 3 → ℝ)) =
        (μ : Measure (Test 3 → ℝ)).real S := fun hS => by
    rw [integral_indicator hS]; simp
  have key := h.mixing_L2 hφ (hm hS) (hm hT)
  rw [hr hS, hr hT] at key
  refine key.congr fun b => ?_
  rw [← hr (hS.inter ((h.measurePreserving_shift two_lt_three hφ b).measurable hT))]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  by_cases h1 : X ∈ S <;> by_cases h2 : shift b X ∈ T <;> simp [Set.indicator, h1, h2]

/-- Products of fields are square integrable. -/
lemma IsFieldLimit.memLp_prod (h : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop) {k : ℕ}
    (f : Fin k → Test 3) : MemLp (fun X => ∏ i, X (f i)) 2 (μ : Measure (Test 3 → ℝ)) := by
  refine (memLp_two_iff_integrable_sq
    (h.integrable_prod two_lt_three hφ f).aestronglyMeasurable).mpr ?_
  refine (h.integrable_prod two_lt_three hφ (Fin.append f f)).congr
    (Eventually.of_forall fun X => ?_)
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, sq]

/-- **Clustering of the moments** (Schwinger functions):
`𝔼[∏ X(f_i) ∏ X(g_j(· - b))] → 𝔼[∏ X(f_i)] 𝔼[∏ X(g_j)]` as `|b| → ∞`. -/
theorem IsFieldLimit.moment_clustering (h : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop)
    {k l : ℕ} (f : Fin k → Test 3) (g : Fin l → Test 3) :
    Tendsto (fun b => ∫ X, (∏ i, X (f i)) * ∏ j, X (translate b (g j))
        ∂(μ : Measure (Test 3 → ℝ))) (cocompact (Fin 3 → ℝ))
      (𝓝 ((∫ X, ∏ i, X (f i) ∂(μ : Measure (Test 3 → ℝ))) *
        ∫ X, ∏ j, X (g j) ∂(μ : Measure (Test 3 → ℝ)))) :=
  h.mixing_L2 hφ (h.memLp_prod hφ f) (h.memLp_prod hφ g)

lemma shift_iterate (b : Fin d → ℝ) (n : ℕ) :
    (shift b)^[n] = shift (d := d) ((n : ℝ) • b) := by
  induction n with
  | zero =>
    funext X f
    simp only [Function.iterate_zero, id_eq, shift]
    congr 1; ext z; simp [translate_apply]
  | succ n ih =>
    funext X f
    rw [Function.iterate_succ_apply, ih]
    simp only [shift]
    congr 1; ext z
    simp only [translate_apply]
    congr 1; push_cast; module

/-- **The law of the limit field is ergodic** under the translation by any `b ≠ 0`. -/
theorem IsFieldLimit.ergodic_shift (h : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop)
    {b : Fin 3 → ℝ} (hb : b ≠ 0) : Ergodic (shift b) (μ : Measure (Test 3 → ℝ)) := by
  have hp := h.measurePreserving_shift two_lt_three hφ b
  refine ⟨hp, ⟨fun s hs hinv => ?_⟩⟩
  obtain ⟨t, -, ht, hts⟩ := hs.exists_measurable_superset_ae_eq
  have hinv' : shift b ⁻¹' t =ᵐ[(μ : Measure (Test 3 → ℝ))] t :=
    (hp.quasiMeasurePreserving.preimage_ae_eq hts).trans (hinv.trans hts.symm)
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) • b) atTop (cocompact (Fin 3 → ℝ)) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simp only [norm_smul, Real.norm_natCast]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (norm_pos_iff.mpr hb)
  have t1 := (h.mixing hφ ht ht).comp hlim
  have t2 : ∀ n : ℕ, (μ : Measure (Test 3 → ℝ)).real (t ∩ shift ((n : ℝ) • b) ⁻¹' t) =
      (μ : Measure (Test 3 → ℝ)).real t := fun n => by
    refine measureReal_congr ?_
    rw [← shift_iterate]
    filter_upwards [hp.quasiMeasurePreserving.preimage_iterate_ae_eq n hinv'] with X hX
    simp only [Set.mem_inter_iff] at hX ⊢
    tauto
  have t3 := tendsto_nhds_unique (t1.congr t2) tendsto_const_nhds
  have t4 : (μ : Measure (Test 3 → ℝ)).real t = 0 ∨ (μ : Measure (Test 3 → ℝ)).real t = 1 := by
    rcases eq_or_ne ((μ : Measure (Test 3 → ℝ)).real t) 0 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (mul_right_cancel₀ h0 (by rw [t3, one_mul]))
  refine EventuallyEmptyOrUniv.congr (eventuallyEmptyOrUniv_iff.mpr ?_) hts
  rcases t4 with h0 | h1
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.mp ((measureReal_eq_zero_iff).mp h0))
  · refine Or.inl ((prob_compl_eq_zero_iff ht).mpr ?_)
    rw [← ofReal_measureReal, h1, ENNReal.ofReal_one]

end StatMech.Ising.Scaling.Field
