/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LimitFieldLaw
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LatticeLimitIdentify
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SeparatedMoment
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising3DIRBounds

/-!
# When is the Limit Field Correlated at Positive Distance?

Let `χ_n = ∑_{‖x‖ ≤ n} G(x)` be the critical two-point function summed over a box. A limit field of
the critical Ising model is never zero, but this alone does not exclude white noise. Here the
question is reduced **exactly** to the growth of `χ`.

* `IsFieldLimit.exists_separated_pos`: if for some `K` and `c > 0` infinitely many scales of `φ`
  satisfy `(1 + c) χ_{φ/K} ≤ χ_{K φ}` (`Grows φ`), then two nonnegative tests with supports at
  positive distance have positive covariance under the limit field.
* `IsFieldLimit.covariance_eq_of_not_grows`: otherwise `𝔼[X f X g] = ∫ f g` for all tests: at second
  order the limit field **is** white noise.
* `IsFieldLimit.grows_iff`: so `Grows φ` holds iff two tests with `f g = 0` are correlated.
* `forall_limit_correlated_iff`: **every** limit field, along every sequence of scales, is
  correlated at positive distance iff `(1 + c) χ_{n/K} ≤ χ_{K n}` for some `K`, some `c > 0` and
  **all large `n`**. This lower bound on the growth of `χ` at all scales is not proved here;
  `PredictionGrowth` deduces it from one named inequality.
* `exists_spreadScale_window`: for `d = 3` every window `[N, C N³]` contains a scale with
  `χ_{4n} ≥ 2 χ_n` (such scales give `Grows`,
  `grows_of_spreadScale`); it follows from `χ_n ≥ c n` and `χ_n ≤ C n²`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Field

open MeasureTheory Filter Topology Finset
open scoped BoundedContinuousFunction CompactlySupported
open StatMech.Lattice StatMech.ConfigSpace StatMech.Ising StatMech.Ising.Triviality
open StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.Contact

variable {d : ℕ}

/-- `χ_n`: the critical two-point function summed over the box of radius `n`. -/
noncomputable abbrev chi (d n : ℕ) : ℝ := boxSum (critG d) n

lemma chi_mono (hd : 2 < d) {m n : ℕ} (h : m ≤ n) : chi d m ≤ chi d n :=
  boxSum_mono (critG_nonneg (by omega)) h

lemma chi_pos (hd : 2 < d) (n : ℕ) : 0 < chi d n := critical_boxSum_pos (by omega) n

/-! ## Riemann sums -/

/-- Riemann sums over `n⁻¹ ℤ^d` converge to the integral. -/
theorem tendsto_riemann {F : (Fin d → ℝ) → ℝ} (hF : Continuous F) {A : ℕ}
    (hs : SupportedIn (A : ℝ) F) :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ d)⁻¹ * ∑ x ∈ symBox d (A * n), F (scalePt n x)) atTop
      (𝓝 (∫ y, F y)) := by
  classical
  obtain ⟨M, hM⟩ := exists_abs_le hF hs
  have hstep : ∀ n : ℕ, 1 ≤ n → ∫ x : Fin 1 → Fin d → ℝ, F (scalePt n (roundSite n x 0)) =
      ((n : ℝ) ^ d)⁻¹ * ∑ x ∈ symBox d (A * n), F (scalePt n x) := fun n hn => by
    rw [integral_roundSite_eq hn (k := 1) (Fintype.piFinset fun _ => symBox d (A * n))
      (fun X => F (scalePt n (X 0)))]
    · rw [mul_one]
      congr 1
      refine sum_bij' (fun X _ => X 0) (fun x _ _ => x) (fun X hX => Fintype.mem_piFinset.mp hX 0)
        (fun x hx => Fintype.mem_piFinset.mpr fun _ => hx) (fun X _ => ?_) (fun _ _ => rfl)
        fun _ _ => rfl
      funext i; rw [Subsingleton.elim i 0]
    · intro X hX
      by_contra h0
      exact hX (Fintype.mem_piFinset.mpr fun i => by
        rw [Subsingleton.elim i 0]; exact mem_symBox_of_supportedIn hn hs h0)
  have hint : ∫ x : Fin 1 → Fin d → ℝ, F (x 0) = ∫ y, F y :=
    (volume_preserving_funUnique (Fin 1) (Fin d → ℝ)).integral_comp
      (MeasurableEquiv.measurableEmbedding _) F
  rw [← hint]
  have key : Tendsto (fun n : ℕ => ∫ x : Fin 1 → Fin d → ℝ, F (scalePt n (roundSite n x 0))) atTop
      (𝓝 (∫ x : Fin 1 → Fin d → ℝ, F (x 0))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      ((Metric.closedBall 0 ((A : ℝ) + 1)).indicator fun _ => M) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun n => ?_
      have : (fun x : Fin 1 → Fin d → ℝ => F (scalePt n (roundSite n x 0))) =
          (fun X : Fin 1 → Site d => F (scalePt n (X 0))) ∘ roundSite n := rfl
      rw [this]
      exact ((measurable_of_countable _).comp (measurable_roundSite _ _)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 1] with n hn
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ Metric.closedBall (0 : Fin 1 → Fin d → ℝ) ((A : ℝ) + 1)
      · rw [Set.indicator_of_mem hx]; exact hM _
      · rw [Set.indicator_of_notMem hx]
        refine le_of_eq (norm_eq_zero.mpr ?_)
        by_contra h0
        have h1 := hs _ h0
        have h2 := dist_round_le hn x
        have hn1 : 1 / (n : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast hn
        refine hx (mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg (by positivity)).mpr
          fun i => (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_))
        rw [Subsingleton.elim i 0]
        have h3 := (dist_le_pi_dist _ _ j).trans ((dist_le_pi_dist _ _ (0 : Fin 1)).trans h2)
        rw [Real.dist_eq] at h3
        have h4 := h1 j
        have h5 := abs_sub_abs_le_abs_sub (x 0 j) (scalePt n (roundSite n x 0) j)
        rw [abs_sub_comm] at h5
        rw [Real.norm_eq_abs]
        linarith
    · exact (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
        (integrableOn_const (ProperSpace.isCompact_closedBall _ _).measure_ne_top)
    · refine Eventually.of_forall fun x => (hF.tendsto _).comp ?_
      refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
        dist_nonneg) ?_ tendsto_one_div_atTop_nhds_zero_nat)
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (dist_le_pi_dist (fun i => scalePt n (roundSite n x i)) x 0).trans (dist_round_le hn x)
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn using hstep n hn

/-! ## The white noise side -/

/-- If almost all the mass of `G` in the box of radius `2 A n` sits in a much smaller box of radius
`m`, the covariance of two lattice fields is close to the Riemann sum of `f g`. -/
theorem abs_fieldMoment_two_sub_le (hd : 2 < d) {n m A : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n)
    (hA : 1 ≤ A) {f g : (Fin d → ℝ) → ℝ} (hsg : SupportedIn (A : ℝ) g) {M ε c : ℝ}
    (hf : ∀ y, |f y| ≤ M) (hg : ∀ y, |g y| ≤ M) (hε : 0 ≤ ε)
    (hmod : ∀ x z : Site d, z ∈ symBox d m → |g (scalePt n (x - z)) - g (scalePt n x)| ≤ ε)
    (hc : chi d (2 * A * n) ≤ (1 + c) * chi d m) :
    |fieldMoment d n 2 (fun _ => A) ![f, g] -
      ((n : ℝ) ^ d)⁻¹ * ∑ x ∈ symBox d (A * n), f (scalePt n x) * g (scalePt n x)| ≤
      ((2 * A + 1 : ℕ) : ℝ) ^ d * (M * (ε + 2 * (M * c))) := by
  classical
  have hG := critG_nonneg (d := d) (by omega)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf 0)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hχ := chi_pos hd n
  have hχm := chi_pos hd m
  have h2A : n ≤ 2 * A * n := Nat.le_mul_of_pos_left n (by omega)
  have hmχ : chi d m ≤ chi d n := chi_mono hd hmn
  have hnχ : chi d n ≤ (1 + c) * chi d m := (chi_mono hd h2A).trans hc
  have hc0 : 0 ≤ c := by
    have h1 : chi d m * 1 ≤ chi d m * (1 + c) := by linarith
    linarith [le_of_mul_le_mul_left h1 hχm]
  have hcχ : c * chi d m ≤ c * chi d n := mul_le_mul_of_nonneg_left hmχ hc0
  -- the inner sum
  have hin : ∀ x ∈ symBox d (A * n), |∑ y ∈ symBox d (A * n), g (scalePt n y) * critG d (x - y) -
      g (scalePt n x) * chi d n| ≤ (ε + 2 * (M * c)) * chi d n := fun x hx => by
    have hre : ∑ y ∈ symBox d (A * n), g (scalePt n y) * critG d (x - y) =
        ∑ z ∈ symBox d (2 * A * n), g (scalePt n (x - z)) * critG d z := by
      have hinj : Set.InjOn (fun y : Site d => x - y) (symBox d (A * n)) :=
        fun a _ b _ h => sub_right_injective h
      rw [← sum_subset (s₁ := (symBox d (A * n)).image fun y => x - y)
        (f := fun z => g (scalePt n (x - z)) * critG d z), sum_image hinj]
      · exact sum_congr rfl fun y _ => by rw [sub_sub_cancel]
      · refine image_subset_iff.mpr fun y hy => mem_symBox.mpr fun i => ?_
        have h1 := mem_symBox.mp hx i
        have h2 := mem_symBox.mp hy i
        have h3 := abs_sub (x i) (y i)
        rw [Pi.sub_apply]
        push_cast at h1 h2 ⊢
        linarith
      · intro z _ hz
        rw [mul_eq_zero]
        left
        by_contra h0
        exact hz (mem_image.mpr ⟨x - z, mem_symBox_of_supportedIn hn hsg h0, sub_sub_cancel _ _⟩)
    have hsub : symBox d m ⊆ symBox d (2 * A * n) := symBox_mono (hmn.trans h2A)
    have hsplit := sum_sdiff (f := critG d) hsub
    have e1 : ∑ z ∈ symBox d (2 * A * n), g (scalePt n (x - z)) * critG d z -
        g (scalePt n x) * chi d n =
        ∑ z ∈ symBox d (2 * A * n) \ symBox d m, g (scalePt n (x - z)) * critG d z +
        ∑ z ∈ symBox d m, (g (scalePt n (x - z)) - g (scalePt n x)) * critG d z +
        g (scalePt n x) * (chi d m - chi d n) := by
      rw [← sum_sdiff hsub]
      simp only [sub_mul, sum_sub_distrib, ← mul_sum]
      rw [mul_sub]
      change _ = _ + (_ - g (scalePt n x) * chi d m) + _
      ring
    have b1 : |∑ z ∈ symBox d (2 * A * n) \ symBox d m, g (scalePt n (x - z)) * critG d z| ≤
        M * (c * chi d m) := by
      calc _ ≤ ∑ z ∈ symBox d (2 * A * n) \ symBox d m, |g (scalePt n (x - z)) * critG d z| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ z ∈ symBox d (2 * A * n) \ symBox d m, M * critG d z := sum_le_sum fun z _ => by
            rw [abs_mul, abs_of_nonneg (hG z)]
            exact mul_le_mul_of_nonneg_right (hg _) (hG z)
        _ ≤ M * (c * chi d m) := by
            rw [← mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ hM
            have : ∑ z ∈ symBox d (2 * A * n) \ symBox d m, critG d z =
              chi d (2 * A * n) - chi d m := by rw [chi, chi, boxSum, boxSum]; linarith
            rw [this]; linarith
    have b2 : |∑ z ∈ symBox d m, (g (scalePt n (x - z)) - g (scalePt n x)) * critG d z| ≤
        ε * chi d m := by
      calc _ ≤ ∑ z ∈ symBox d m, |(g (scalePt n (x - z)) - g (scalePt n x)) * critG d z| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ z ∈ symBox d m, ε * critG d z := sum_le_sum fun z hz => by
            rw [abs_mul, abs_of_nonneg (hG z)]
            exact mul_le_mul_of_nonneg_right (hmod x z hz) (hG z)
        _ = ε * chi d m := by rw [← mul_sum]; rfl
    have b3 : |g (scalePt n x) * (chi d m - chi d n)| ≤ M * (c * chi d m) := by
      rw [abs_mul]
      refine mul_le_mul (hg _) ?_ (abs_nonneg _) hM
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    rw [hre, e1]
    refine (abs_add_le _ _).trans ?_
    have t2 := abs_add_le
      (∑ z ∈ symBox d (2 * A * n) \ symBox d m, g (scalePt n (x - z)) * critG d z)
      (∑ z ∈ symBox d m, (g (scalePt n (x - z)) - g (scalePt n x)) * critG d z)
    have t3 := mul_le_mul_of_nonneg_left hcχ hM
    have t4 := mul_le_mul_of_nonneg_left hmχ hε
    linarith
  -- the outer sum
  have hD2 : fieldNorm d n ^ 2 = (n : ℝ) ^ d * chi d n := pow_fieldNorm_sq n
  have e2 : fieldMoment d n 2 (fun _ => A) ![f, g] -
      ((n : ℝ) ^ d)⁻¹ * ∑ x ∈ symBox d (A * n), f (scalePt n x) * g (scalePt n x) =
      (∑ x ∈ symBox d (A * n), f (scalePt n x) *
        (∑ y ∈ symBox d (A * n), g (scalePt n y) * critG d (x - y) - g (scalePt n x) * chi d n)) /
          ((n : ℝ) ^ d * chi d n) := by
    rw [fieldMoment_two_eq hd, hD2, eq_div_iff (by positivity), sub_mul,
      div_mul_cancel₀ _ (by positivity)]
    simp only [testWeights, Matrix.cons_val_zero, Matrix.cons_val_one, mul_sub, sum_sub_distrib,
      mul_sum, mul_assoc]
    congr 1
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    field_simp
  rw [e2, abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) ^ d * chi d n),
    div_le_iff₀ (by positivity)]
  have hE : 0 ≤ ε + 2 * (M * c) := by positivity
  calc _ ≤ ∑ x ∈ symBox d (A * n), M * ((ε + 2 * (M * c)) * chi d n) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => by
          rw [abs_mul]; exact mul_le_mul (hf _) (hin x hx) (abs_nonneg _) hM)
    _ = ((2 * (A * n) + 1 : ℕ) : ℝ) ^ d * (M * ((ε + 2 * (M * c)) * chi d n)) := by
        rw [sum_const, card_symBox, nsmul_eq_mul]; push_cast; ring
    _ ≤ (((2 * A + 1 : ℕ) : ℝ) * n) ^ d * (M * ((ε + 2 * (M * c)) * chi d n)) := by
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ d) (by positivity)
        have : 2 * (A * n) + 1 ≤ (2 * A + 1) * n := by nlinarith
        exact_mod_cast this
    _ = _ := by rw [mul_pow]; ring

/-- Infinitely many scales of `φ` at which `χ` grows by a fixed factor across a fixed window. -/
def Grows (d : ℕ) (φ : ℕ → ℕ) : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ ∃ c : ℝ, 0 < c ∧ ∃ᶠ n in atTop, (1 + c) * chi d (φ n / K) ≤ chi d (K * φ n)

variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test d → ℝ)}

/-- The covariance of the limit field is the limit of the lattice covariances. -/
lemma IsFieldLimit.tendsto_covariance (h : IsFieldLimit φ μ) (hd : 2 < d)
    (hφ : Tendsto φ atTop atTop) {A : ℕ} {f g : Test d} (hf : SupportedIn (A : ℝ) f)
    (hg : SupportedIn (A : ℝ) g) :
    Tendsto (fun n => fieldMoment d (φ n) 2 (fun _ => A) ![⇑f, ⇑g]) atTop
      (𝓝 (∫ X, X f * X g ∂(μ : Measure (Test d → ℝ)))) := by
  have t := h.tendsto_moment hd hφ ![f, g]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at t
  refine t.congr' ?_
  filter_upwards [hφ.eventually_ge_atTop 1] with n hn
  simp only [fieldMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    smeared_eq hn hf, smeared_eq hn hg]

/-- **Without growth of `χ` the limit field is white noise at second order**:
`𝔼[X f X g] = ∫ f g` for all tests. -/
theorem IsFieldLimit.covariance_eq_of_not_grows (h : IsFieldLimit φ μ) (hd : 2 < d)
    (hφ : Tendsto φ atTop atTop) (hno : ¬ Grows d φ) (f g : Test d) :
    ∫ X, X f * X g ∂(μ : Measure (Test d → ℝ)) = ∫ y, f y * g y := by
  set A := tbox f + tbox g
  have hA : 1 ≤ A := (one_le_tbox f).trans (Nat.le_add_right _ _)
  have hf : SupportedIn (A : ℝ) f := (supportedIn_tbox f).mono (by
    simp only [A]; push_cast; linarith [(tbox g).cast_nonneg (α := ℝ)])
  have hg : SupportedIn (A : ℝ) g := (supportedIn_tbox g).mono (by
    simp only [A]; push_cast; linarith [(tbox f).cast_nonneg (α := ℝ)])
  have hfg : SupportedIn (A : ℝ) fun y => f y * g y := fun y hy => hf y (left_ne_zero_of_mul hy)
  have t1 := h.tendsto_covariance hd hφ hf hg
  have t2 := (tendsto_riemann (f.continuous.mul g.continuous) hfg).comp hφ
  refine sub_eq_zero.mp (tendsto_nhds_unique (t1.sub t2) ?_)
  obtain ⟨M₁, hM₁⟩ := exists_bound f
  obtain ⟨M₂, hM₂⟩ := exists_bound g
  set M := max M₁ M₂
  have hfM : ∀ y, |f y| ≤ M := fun y => (hM₁ y).trans (le_max_left _ _)
  have hgM : ∀ y, |g y| ≤ M := fun y => (hM₂ y).trans (le_max_right _ _)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hfM 0)
  have hunif : UniformContinuous g :=
    g.hasCompactSupport.uniformContinuous_of_continuous g.continuous
  rw [Metric.tendsto_atTop']
  intro η hη
  set D : ℝ := ((2 * A + 1 : ℕ) : ℝ) ^ d * (M * (1 + 2 * M)) + 1
  have hD : 0 < D := by positivity
  set ε := η / (2 * D)
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ, hgδ⟩ := Metric.uniformContinuous_iff.mp hunif ε hε
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / δ)
  set K := K₀ + 2 * A + 1
  have hKδ : 1 / (K : ℝ) < δ := by
    rw [div_lt_comm₀ (by positivity) hδ]
    refine hK₀.trans ?_
    simp only [K]; push_cast; linarith [(A.cast_nonneg : (0 : ℝ) ≤ A)]
  have hev : ∀ᶠ n in atTop, chi d (K * φ n) < (1 + ε) * chi d (φ n / K) := by
    by_contra hcon
    exact hno ⟨K, by omega, ε, hε, (not_eventually.mp hcon).mono fun n hn => not_lt.mp hn⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and (hφ.eventually_ge_atTop 1))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN n (le_of_lt hn)
  have hn0 : (0 : ℝ) < φ n := by exact_mod_cast h2
  rw [Real.dist_eq, sub_zero]
  have key := abs_fieldMoment_two_sub_le hd h2 (Nat.div_le_self (φ n) K) hA hg hfM hgM hε.le
    (fun x z hz => ?_) ((chi_mono hd (Nat.mul_le_mul_right _ (by omega))).trans h1.le)
  · refine lt_of_le_of_lt key ?_
    have e : ((2 * A + 1 : ℕ) : ℝ) ^ d * (M * (ε + 2 * (M * ε))) = (D - 1) * ε := by
      simp only [D]; ring
    rw [e]
    have : D * ε = η / 2 := by simp only [ε]; field_simp
    nlinarith
  · have := hgδ (a := scalePt (φ n) (x - z)) (b := scalePt (φ n) x) ?_
    · rw [Real.dist_eq] at this; exact this.le
    · refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).mpr fun i => ?_) hKδ
      have h3 : |(z i : ℝ)| ≤ (φ n / K : ℕ) := by
        rw [← Int.cast_abs, ← Int.cast_natCast, Int.cast_le]
        exact mem_symBox.mp hz i
      have h4 : ((φ n / K : ℕ) : ℝ) ≤ φ n / K := Nat.cast_div_le
      rw [Real.dist_eq]
      simp only [scalePt, Pi.sub_apply, Int.cast_sub]
      rw [← sub_div, sub_sub_cancel_left, abs_div, abs_neg, abs_of_pos hn0, div_le_iff₀ hn0]
      calc |(z i : ℝ)| ≤ φ n / K := h3.trans h4
        _ = 1 / K * φ n := by ring

/-! ## The correlated side -/

/-- `1` on `‖y‖ ≤ 1/(16 K)`, `0` off `‖y‖ < 1/(8 K)`. -/
noncomputable def innerFun (d K : ℕ) (y : Fin d → ℝ) : ℝ := max 0 (min 1 (2 - 16 * K * ‖y‖))

/-- `1` on `3/(8 K) ≤ ‖y‖ ≤ K + 1`, `0` off `1/(4 K) < ‖y‖ < K + 2`. -/
noncomputable def outerFun (d K : ℕ) (y : Fin d → ℝ) : ℝ :=
  max 0 (min 1 (min (8 * K * ‖y‖ - 2) (K + 2 - ‖y‖)))

lemma innerFun_ne {K : ℕ} {y : Fin d → ℝ} (h : innerFun d K y ≠ 0) : 8 * K * ‖y‖ < 1 := by
  by_contra! hc
  exact h (max_eq_left ((min_le_right _ _).trans (by linarith)))

lemma outerFun_ne {K : ℕ} {y : Fin d → ℝ} (h : outerFun d K y ≠ 0) :
    2 < 8 * K * ‖y‖ ∧ ‖y‖ < K + 2 := by
  constructor <;> by_contra! hc <;> refine h (max_eq_left ((min_le_right _ _).trans ?_))
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

lemma supportedIn_innerFun {K : ℕ} (hK : 1 ≤ K) :
    SupportedIn ((K + 2 : ℕ) : ℝ) (innerFun d K) := fun y hy i => by
  have h1 := innerFun_ne hy
  have h2 := norm_le_pi_norm y i
  rw [Real.norm_eq_abs] at h2
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  push_cast
  nlinarith [norm_nonneg y]

lemma supportedIn_outerFun {K : ℕ} : SupportedIn ((K + 2 : ℕ) : ℝ) (outerFun d K) :=
  fun y hy i => by
    have h2 := norm_le_pi_norm y i
    rw [Real.norm_eq_abs] at h2
    push_cast
    linarith [(outerFun_ne hy).2]

/-- `innerFun` as a test. -/
noncomputable def innerT (d : ℕ) {K : ℕ} (hK : 1 ≤ K) : Test d where
  toFun := innerFun d K
  continuous_toFun := by unfold innerFun; fun_prop
  hasCompactSupport' := hasCompactSupport_of_supportedIn (supportedIn_innerFun hK)

/-- `outerFun` as a test. -/
noncomputable def outerT (d K : ℕ) : Test d where
  toFun := outerFun d K
  continuous_toFun := by unfold outerFun; fun_prop
  hasCompactSupport' := hasCompactSupport_of_supportedIn supportedIn_outerFun

/-- The lattice covariance of the two tests at a scale where `χ` grows. -/
theorem fieldMoment_inner_outer_ge (hd : 2 < d) {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) {c : ℝ}
    (hc : 0 < c) (hg : (1 + c) * chi d (n / K) ≤ chi d (K * n)) :
    (1 / (16 * K) : ℝ) ^ d * (c / (1 + c)) ≤
      fieldMoment d n 2 (fun _ => K + 2) ![innerFun d K, outerFun d K] := by
  classical
  have hG := critG_nonneg (d := d) (by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hχ := chi_pos hd n
  have hcoord : ∀ (x : Site d) (i : Fin d), |scalePt n x i| = |(x i : ℝ)| / n := fun x i => by
    simp [scalePt, abs_div]
  have hi0 : ∀ y, 0 ≤ innerFun d K y := fun y => le_max_left _ _
  have ho0 : ∀ y, 0 ≤ outerFun d K y := fun y => le_max_left _ _
  have hmK : (n : ℝ) / K < (n / K : ℕ) + 1 := by
    rw [div_lt_iff₀ hK0]
    have := Nat.lt_div_mul_add (a := n) (b := K) (by omega)
    have h2 : (n : ℝ) < (n / K : ℕ) * K + K := by exact_mod_cast this
    linarith
  set p := n / (16 * K)
  have hp : (p : ℝ) ≤ n / (16 * K) := by
    have := Nat.cast_div_le (α := ℝ) (m := n) (n := 16 * K)
    push_cast at this; exact this
  set Z := symBox d (K * n) \ symBox d (n / K)
  have hZ : c / (1 + c) * chi d n ≤ ∑ z ∈ Z, critG d z := by
    have hle : n / K ≤ K * n := (Nat.div_le_self n K).trans (Nat.le_mul_of_pos_left n hK)
    have h1 := sum_sdiff (f := critG d) (symBox_mono (d := d) hle)
    have h2 : chi d n ≤ chi d (K * n) := chi_mono hd (Nat.le_mul_of_pos_left n hK)
    have h3 : ∑ z ∈ Z, critG d z = chi d (K * n) - chi d (n / K) := by
      rw [chi, chi, boxSum, boxSum]; linarith
    rw [h3, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hx1 : ∀ x ∈ symBox d p, ∀ i, |(x i : ℝ)| ≤ n / (16 * K) := fun x hx i =>
    le_trans (by exact_mod_cast mem_symBox.mp hx i) hp
  have hsmall : (n : ℝ) / (16 * K) ≤ n := div_le_self hn0.le (by linarith)
  have hinner : ∀ x ∈ symBox d p, c / (1 + c) * chi d n ≤
      ∑ y ∈ symBox d ((K + 2) * n),
        testWeights n (innerFun d K) x * testWeights n (outerFun d K) y * critG d (x - y) := by
    intro x hx
    have hfx : testWeights n (innerFun d K) x = 1 := by
      have : ‖scalePt n x‖ ≤ 1 / (16 * K) := (pi_norm_le_iff_of_nonneg (by positivity)).mpr
        fun i => by
          rw [Real.norm_eq_abs, hcoord, div_le_iff₀ hn0]
          exact (hx1 x hx i).trans (le_of_eq (by ring))
      rw [le_div_iff₀ (by positivity)] at this
      rw [testWeights, innerFun, min_eq_left (by linarith), max_eq_right zero_le_one]
    have hinj : Set.InjOn (fun z : Site d => x - z) Z := fun a _ b _ h => sub_right_injective h
    have hy : ∀ z ∈ Z, x - z ∈ symBox d ((K + 2) * n) ∧
        testWeights n (outerFun d K) (x - z) = 1 := by
      intro z hz
      obtain ⟨hz4, hz1⟩ := mem_sdiff.mp hz
      have hz4' : ∀ i, |(z i : ℝ)| ≤ K * n := fun i => by exact_mod_cast mem_symBox.mp hz4 i
      have hup : ∀ i, |((x - z) i : ℝ)| ≤ (K + 1) * n := fun i => by
        have := abs_sub (x i : ℝ) (z i)
        have := hx1 x hx i
        have := hz4' i
        push_cast [Pi.sub_apply]
        linarith
      have hN1 : ‖scalePt n (x - z)‖ ≤ K + 1 := (pi_norm_le_iff_of_nonneg (by positivity)).mpr
        fun i => by rw [Real.norm_eq_abs, hcoord, div_le_iff₀ hn0]; exact hup i
      have hN2 : 3 ≤ 8 * K * ‖scalePt n (x - z)‖ := by
        simp only [mem_symBox, not_forall, not_le] at hz1
        obtain ⟨i, hi⟩ := hz1
        have hi' : ((n / K : ℕ) : ℝ) + 1 ≤ |(z i : ℝ)| := by
          have h0 : ((n / K : ℕ) : ℤ) + 1 ≤ |z i| := hi
          have h1 : ((((n / K : ℕ) : ℤ) + 1 : ℤ) : ℝ) ≤ ((|z i| : ℤ) : ℝ) := Int.cast_le.mpr h0
          rwa [Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_abs] at h1
        have h1 := abs_sub_abs_le_abs_sub (z i : ℝ) (x i)
        have h2 := hx1 x hx i
        rw [abs_sub_comm] at h1
        have h3 : (n : ℝ) / K - n / (16 * K) ≤ |((x - z) i : ℝ)| := by
          push_cast [Pi.sub_apply]; linarith
        have h4 : |((x - z) i : ℝ)| / n ≤ ‖scalePt n (x - z)‖ := by
          rw [← hcoord, ← Real.norm_eq_abs]; exact norm_le_pi_norm (scalePt n (x - z)) i
        have h5 : (15 : ℝ) / (16 * K) ≤ ‖scalePt n (x - z)‖ := by
          refine le_trans ?_ h4
          rw [le_div_iff₀ hn0]
          refine le_trans (le_of_eq ?_) h3
          field_simp; norm_num
        rw [div_le_iff₀ (by positivity)] at h5
        linarith
      refine ⟨mem_symBox.mpr fun i => ?_, ?_⟩
      · have h5 : ((K : ℝ) + 1) * n ≤ (((K + 2) * n : ℕ) : ℝ) := by push_cast; nlinarith
        exact_mod_cast (hup i).trans h5
      · rw [testWeights, outerFun, min_eq_left (le_min (by linarith) (by linarith)),
          max_eq_right zero_le_one]
    calc _ ≤ ∑ z ∈ Z, critG d z := hZ
      _ = ∑ y ∈ Z.image (fun z => x - z),
            testWeights n (innerFun d K) x * testWeights n (outerFun d K) y * critG d (x - y) := by
          rw [sum_image hinj]
          exact sum_congr rfl fun z hz => by rw [hfx, (hy z hz).2, sub_sub_cancel]; ring
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
          (image_subset_iff.mpr fun z hz => (hy z hz).1)
          fun y _ _ => mul_nonneg (mul_nonneg (hi0 _) (ho0 _)) (hG _)
  rw [fieldMoment_two_eq hd, pow_fieldNorm_sq, le_div_iff₀ (by positivity)]
  have hcount : (1 / (16 * K) : ℝ) ^ d * (n : ℝ) ^ d ≤ ((symBox d p).card : ℝ) := by
    rw [card_symBox, ← mul_pow, Nat.cast_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have h1 := Nat.lt_div_mul_add (a := n) (b := 16 * K) (by omega)
    have h2 : (n : ℝ) < p * (16 * K) + 16 * K := by exact_mod_cast h1
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [(p.cast_nonneg : (0 : ℝ) ≤ p)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hq : 0 ≤ c / (1 + c) * chi d n := by positivity
  calc (1 / (16 * K) : ℝ) ^ d * (c / (1 + c)) * ((n : ℝ) ^ d * chi d n)
      = ((1 / (16 * K) : ℝ) ^ d * (n : ℝ) ^ d) * (c / (1 + c) * chi d n) := by ring
    _ ≤ (symBox d p).card * (c / (1 + c) * chi d n) := mul_le_mul_of_nonneg_right hcount hq
    _ = ∑ _x ∈ symBox d p, c / (1 + c) * chi d n := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ symBox d p, ∑ y ∈ symBox d ((K + 2) * n),
          testWeights n (innerFun d K) x * testWeights n (outerFun d K) y * critG d (x - y) :=
        sum_le_sum hinner
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (symBox_mono ((Nat.div_le_self n _).trans (Nat.le_mul_of_pos_left n (by omega))))
        fun x _ _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (hi0 _) (ho0 _)) (hG _)

/-- **Growth of `χ` gives correlations at positive distance**: two nonnegative tests with supports
at positive distance have positive covariance under the limit field. -/
theorem IsFieldLimit.exists_separated_pos (h : IsFieldLimit φ μ) (hd : 2 < d)
    (hφ : Tendsto φ atTop atTop) (hg : Grows d φ) :
    ∃ f g : Test d, (∀ y, 0 ≤ f y) ∧ (∀ y, 0 ≤ g y) ∧
      (∃ δ > 0, ∀ y z, f y ≠ 0 → g z ≠ 0 → δ ≤ dist y z) ∧
      0 < ∫ X, X f * X g ∂(μ : Measure (Test d → ℝ)) := by
  obtain ⟨K, hK, c, hc, hfr⟩ := hg
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨innerT d hK, outerT d K, fun y => le_max_left _ _, fun y => le_max_left _ _,
    ⟨1 / (8 * K), by positivity, fun y z hy hz => ?_⟩, ?_⟩
  · have h1 := innerFun_ne hy
    have h2 := (outerFun_ne hz).1
    have h3 := norm_sub_norm_le z y
    rw [dist_comm, dist_eq_norm, div_le_iff₀ (by positivity)]
    nlinarith
  · refine lt_of_lt_of_le (by positivity : 0 < (1 / (16 * K) : ℝ) ^ d * (c / (1 + c)))
      (ge_of_tendsto_of_frequently (h.tendsto_covariance hd hφ (A := K + 2)
        (supportedIn_innerFun hK) supportedIn_outerFun) ?_)
    exact (hfr.and_eventually (hφ.eventually_ge_atTop 1)).mono fun n hn =>
      fieldMoment_inner_outer_ge hd hn.2 hK hc hn.1

/-- **The exact criterion**: the limit field along `φ` correlates two tests with `f g = 0` iff `χ`
grows across a fixed window at infinitely many scales of `φ`. Otherwise its covariance is
`∫ f g`. -/
theorem IsFieldLimit.grows_iff (h : IsFieldLimit φ μ) (hd : 2 < d) (hφ : Tendsto φ atTop atTop) :
    Grows d φ ↔ ∃ f g : Test d, (∀ y, f y * g y = 0) ∧
      ∫ X, X f * X g ∂(μ : Measure (Test d → ℝ)) ≠ 0 := by
  constructor
  · intro hg
    obtain ⟨f, g, -, -, ⟨δ, hδ, hsep⟩, hpos⟩ := h.exists_separated_pos hd hφ hg
    refine ⟨f, g, fun y => ?_, hpos.ne'⟩
    by_contra h0
    have := hsep y y (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)
    rw [dist_self] at this
    linarith
  · rintro ⟨f, g, hfg, hne⟩
    by_contra hno
    exact hne (by rw [h.covariance_eq_of_not_grows hd hφ hno]; simp [hfg])

/-- **What is missing for a statement along every sequence of scales.** All limit fields, along all
sequences of scales, are correlated at positive distance if and only if `χ` grows by a fixed factor
across a fixed window at **all** large scales. -/
theorem forall_limit_correlated_iff (hd : 2 < d) :
    (∀ (φ : ℕ → ℕ) (μ : ProbabilityMeasure (Test d → ℝ)), Tendsto φ atTop atTop →
      IsFieldLimit φ μ → ∃ f g : Test d, (∀ y, f y * g y = 0) ∧
        ∫ X, X f * X g ∂(μ : Measure (Test d → ℝ)) ≠ 0) ↔
    ∃ K : ℕ, 1 ≤ K ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, (1 + c) * chi d (n / K) ≤ chi d (K * n) := by
  constructor
  · intro hall
    by_contra hcon
    have hbad : ∀ j : ℕ, ∃ n, j ≤ n ∧
        chi d ((j + 1) * n) < (1 + 1 / ((j : ℝ) + 1)) * chi d (n / (j + 1)) := fun j => by
      by_contra! hj
      exact hcon ⟨j + 1, by omega, 1 / ((j : ℝ) + 1), by positivity,
        eventually_atTop.mpr ⟨j, hj⟩⟩
    choose ψ hψ1 hψ2 using hbad
    have hψ : Tendsto ψ atTop atTop := tendsto_atTop_mono hψ1 tendsto_id
    obtain ⟨θ, μ, hθ, hμ⟩ := exists_isFieldLimit hd hψ
    obtain ⟨K, hK, c, hc, hfr⟩ := (hμ.grows_iff hd (hψ.comp hθ)).mpr (hall _ μ (hψ.comp hθ) hμ)
    obtain ⟨J, hJ⟩ := exists_nat_gt (1 / c)
    obtain ⟨n, hn, hn2⟩ := (hfr.and_eventually (hθ.eventually_ge_atTop (K + J))).exists
    have h1 := hψ2 (θ n)
    have h2 : chi d (K * ψ (θ n)) ≤ chi d ((θ n + 1) * ψ (θ n)) :=
      chi_mono hd (Nat.mul_le_mul_right _ (by omega))
    have h3 : chi d (ψ (θ n) / (θ n + 1)) ≤ chi d (ψ (θ n) / K) :=
      chi_mono hd (Nat.div_le_div_left (by omega) (by omega))
    have h4 : 1 / ((θ n : ℝ) + 1) ≤ c := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hc] at hJ
      have : (J : ℝ) ≤ θ n := by exact_mod_cast (by omega : J ≤ θ n)
      nlinarith
    have h5 := chi_pos hd (ψ (θ n) / K)
    have h6 : (1 + 1 / ((θ n : ℝ) + 1)) * chi d (ψ (θ n) / (θ n + 1)) ≤
        (1 + c) * chi d (ψ (θ n) / K) :=
      mul_le_mul (by linarith) h3 (chi_pos hd _).le (by linarith)
    linarith
  · rintro ⟨K, hK, c, hc, hev⟩ φ μ hφ hμ
    exact (hμ.grows_iff hd hφ).mp ⟨K, hK, c, hc, (hφ.eventually hev).frequently⟩

/-! ## Growing scales in every window -/

/-- Spread scales `χ_{4n} ≥ 2 χ_n` give `Grows`. -/
lemma grows_of_spreadScale (hd : 2 < d) {φ : ℕ → ℕ} (h : ∃ᶠ n in atTop, SpreadScale d (φ n)) :
    Grows d φ :=
  ⟨4, by norm_num, 1, one_pos, h.mono fun n hn => by
    have h1 : chi d (φ n / 4) ≤ chi d (φ n) := chi_mono hd (Nat.div_le_self _ _)
    unfold SpreadScale at hn
    linarith⟩

/-- **Spread scales are abundant** (`d = 3`): for a constant `C`, every window `[N, C N³]`
contains a scale `n` with `χ_{4n} ≥ 2 χ_n`. -/
theorem exists_spreadScale_window :
    ∃ C : ℕ, ∀ N : ℕ, 1 ≤ N → ∃ n, N ≤ n ∧ n ≤ C * N ^ 3 ∧ SpreadScale 3 n := by
  obtain ⟨B, hB, hball⟩ := ising3d_critical_ball_le
  set c : ℝ := 1 / ((2 * (3 : ℕ) : ℝ) * Real.tanh (Ising.betaC 3))
  have hc : 0 < c := critical_shell_const_pos (by norm_num)
  obtain ⟨a, ha⟩ := exists_nat_gt (9 * B / c)
  have ha0 : 0 < a := by
    have : (0 : ℝ) < a := lt_trans (by positivity) ha
    exact_mod_cast this
  refine ⟨4 * a ^ 2, fun N hN => ?_⟩
  by_contra! hcon
  set J := Nat.log 2 (a * N) + 1
  have hJ1 : a * N < 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num) _
  have hJ2 : 2 ^ J ≤ 2 * (a * N) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by positivity))
  have hup : ∀ k, k ≤ J → chi 3 (4 ^ k * N) ≤ 2 ^ k * chi 3 N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have hle : 4 ^ k * N ≤ 4 * a ^ 2 * N ^ 3 := by
        have h1 : 2 ^ k ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 4 ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
        calc 4 ^ k * N = 2 ^ k * 2 ^ k * N := by rw [h2]
          _ ≤ (2 * (a * N)) * (2 * (a * N)) * N := by gcongr <;> exact h1.trans hJ2
          _ = 4 * a ^ 2 * N ^ 3 := by ring
      have h := hcon _ (Nat.le_mul_of_pos_left N (by positivity)) hle
      unfold SpreadScale at h
      rw [not_le, ← mul_assoc, ← pow_succ'] at h
      rw [pow_succ' (2 : ℝ)]
      linarith [ih (by omega)]
  have h1 := (critical_boxSum_ge (d := 3) (by norm_num) (4 ^ J * N)).trans (hup J le_rfl)
  have h2 : chi 3 N ≤ B * ((2 * N + 1 : ℝ) ^ 2) := by
    have := hball N
    rwa [← symBox_eq_boxFinset] at this
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h3 : chi 3 N ≤ 9 * B * (N : ℝ) ^ 2 := h2.trans (by
    nlinarith [mul_nonneg hB.le (sub_nonneg.mpr hN1)])
  have h4 : (a : ℝ) * N < 2 ^ J := by exact_mod_cast hJ1
  have h5 : (4 : ℝ) ^ J = 2 ^ J * 2 ^ J := by rw [← mul_pow]; norm_num
  rw [div_lt_iff₀ hc] at ha
  have h6 : (2 : ℝ) ^ J * (2 ^ J * N * c) ≤ 2 ^ J * (9 * B * (N : ℝ) ^ 2) := by
    refine le_trans ?_ (h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
    have e : (2 : ℝ) ^ J * (2 ^ J * N * c) = ((4 ^ J * N : ℕ) : ℝ) * c := by
      push_cast; rw [h5]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) hc.le
  have h7 := le_of_mul_le_mul_left h6 (by positivity)
  have h8 : (2 : ℝ) ^ J * c ≤ 9 * B * N := by
    refine le_of_mul_le_mul_right ?_ (by linarith : (0 : ℝ) < N)
    nlinarith
  have h9 := mul_lt_mul_of_pos_right h4 hc
  nlinarith

end StatMech.Ising.Scaling.Field
