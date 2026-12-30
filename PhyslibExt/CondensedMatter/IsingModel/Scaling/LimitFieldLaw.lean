/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LimitField
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSShift

/-!
# Moments and Euclidean Invariance of the Limit Field

For a limit field `μ` of the critical Ising model (`Field.IsFieldLimit`), along any scales
`φ → ∞`:

* `IsFieldLimit.ae_linear`: `X (a f + g) = a X f + X g` almost surely;
* `IsFieldLimit.integrable_cosh`, `IsFieldLimit.integral_cosh_le`: all exponential moments, with an
  explicit bound depending only on the sup norm of the test and on a box containing its support;
* `IsFieldLimit.tendsto_moment`: the moments of the smeared fields converge to those of `X`;
* `IsFieldLimit.map_neg`: `-X` and `X` have the same law;
* `IsFieldLimit.map_euclid`: for `d = 3`, **the law of the field is invariant under every Euclidean
  motion** `z ↦ O z + b`, with `O` orthogonal (reflections included) and `b` real.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Field

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction CompactlySupported Matrix
open StatMech.Lattice StatMech.ConfigSpace StatMech.Ising StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.Contact
open StatMech.Ising.Scaling.AngularInduction

variable {d : ℕ} {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test d → ℝ)}

/-- A continuous function of finitely many coordinates of the field is measurable. -/
lemma aestronglyMeasurable_coords {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E]
    (ν : Measure (Test d → ℝ)) {k : ℕ} (f : Fin k → Test d) {G : (Fin k → ℝ) → E}
    (hG : Continuous G) : AEStronglyMeasurable (fun X => G fun i => X (f i)) ν :=
  (hG.measurable.comp (Measurable.of_eval fun i =>
    measurable_pi_apply (f i))).aestronglyMeasurable

/-! ## Linearity -/

/-- **The limit field is linear in the test**, almost surely. -/
theorem IsFieldLimit.ae_linear (h : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop) (a : ℝ)
    (f g : Test d) : ∀ᵐ X ∂(μ : Measure (Test d → ℝ)), X (a • f + g) = a * X f + X g := by
  let G : (Fin 3 → ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun v => min 1 |v 0 - (a * v 1 + v 2)|) (by fun_prop) 1 fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact min_le_left _ _
  have h1 := h 3 ![a • f + g, f, g] G
  have h2 : ∫ X, G (fun i => X (![a • f + g, f, g] i)) ∂(μ : Measure (Test d → ℝ)) = 0 := by
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hφ.eventually_ge_atTop 1] with n hn
    rw [eq_comm]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun ω => ?_)
    change min 1 |smeared (φ n) (a • f + g) ω - (a * smeared (φ n) f ω + smeared (φ n) g ω)| = 0
    rw [smeared_smul_add hn, sub_self, abs_zero]
    exact min_eq_right zero_le_one
  have hm : Measurable fun X : Test d → ℝ => G fun i => X (![a • f + g, f, g] i) :=
    G.continuous.measurable.comp (Measurable.of_eval fun i => measurable_pi_apply _)
  have h3 := (integral_eq_zero_iff_of_nonneg (fun X => by
    change 0 ≤ min 1 |_|; positivity) (Integrable.of_bound hm.aestronglyMeasurable ‖G‖
      (Eventually.of_forall fun X => G.norm_coe_le_norm _))).mp h2
  filter_upwards [h3] with X hX
  have hX' : min 1 |X (a • f + g) - (a * X f + X g)| = 0 := hX
  rcases min_choice 1 |X (a • f + g) - (a * X f + X g)| with h4 | h4
  · rw [h4] at hX'; exact absurd hX' one_ne_zero
  · rw [h4, abs_eq_zero] at hX'; exact sub_eq_zero.mp hX'

/-! ## Moment bounds -/

/-- Fatou for the limit field: a bound on `⟨g(Φ(f))⟩` along the scales passes to the limit. -/
theorem IsFieldLimit.lintegral_le (h : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop)
    (f : Test d) {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t) {B : ℝ}
    (hB : ∀ᶠ n in atTop, ∫ ω, g (smeared (φ n) f ω) ∂(critFree d) ≤ B) :
    ∫⁻ X, ENNReal.ofReal (g (X f)) ∂(μ : Measure (Test d → ℝ)) ≤ ENNReal.ofReal B := by
  have hm : ∀ R : ℕ, Measurable fun X : Test d → ℝ => min (g (X f)) R := fun R =>
    (hg.measurable.comp (measurable_pi_apply f)).min measurable_const
  have hsup : ∀ X : Test d → ℝ, ENNReal.ofReal (g (X f)) =
      ⨆ R : ℕ, ENNReal.ofReal (min (g (X f)) R) := fun X => by
    refine le_antisymm ?_ (iSup_le fun R => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨R, hR⟩ := exists_nat_ge (g (X f))
    refine le_iSup_of_le R ?_
    rw [min_eq_left hR]
  simp_rw [hsup]
  rw [lintegral_iSup (fun R => (hm R).ennreal_ofReal) fun R R' hR X =>
    ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hR))]
  refine iSup_le fun R => ?_
  let G : (Fin 1 → ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun v => min (g (v 0)) R) ((hg.comp (continuous_apply 0)).min continuous_const) R
    fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hg0 _) R.cast_nonneg)]; exact min_le_right _ _
  have hint : Integrable (fun X : Test d → ℝ => min (g (X f)) R) (μ : Measure (Test d → ℝ)) :=
    Integrable.of_bound (hm R).aestronglyMeasurable R (Eventually.of_forall fun X => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hg0 _) R.cast_nonneg)]; exact min_le_right _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ => le_min (hg0 _) R.cast_nonneg)]
  refine ENNReal.ofReal_le_ofReal (le_of_tendsto (h 1 (fun _ => f) G) ?_)
  filter_upwards [hB, hφ.eventually_ge_atTop 1] with n hn hn1
  refine le_trans (integral_mono ?_ ?_ fun ω => min_le_left _ _) hn
  · exact freeState_integrable_of_continuous
      (((hg.comp (continuous_smeared hn1 f))).min continuous_const)
  · exact freeState_integrable_of_continuous (hg.comp (continuous_smeared hn1 f))

theorem IsFieldLimit.integrable_comp (h : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop)
    (f : Test d) {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t) {B : ℝ}
    (hB : ∀ᶠ n in atTop, ∫ ω, g (smeared (φ n) f ω) ∂(critFree d) ≤ B) :
    Integrable (fun X => g (X f)) (μ : Measure (Test d → ℝ)) :=
  ⟨(hg.measurable.comp (measurable_pi_apply f)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => hg0 _)).mpr
      ((h.lintegral_le hφ f hg hg0 hB).trans_lt ENNReal.ofReal_lt_top)⟩

theorem IsFieldLimit.integral_comp_le (h : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop)
    (f : Test d) {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t) {B : ℝ}
    (hB : ∀ᶠ n in atTop, ∫ ω, g (smeared (φ n) f ω) ∂(critFree d) ≤ B) :
    ∫ X, g (X f) ∂(μ : Measure (Test d → ℝ)) ≤ B := by
  have hB0 : 0 ≤ B := by
    obtain ⟨n, hn⟩ := hB.exists
    exact (integral_nonneg fun ω => hg0 _).trans hn
  have h1 := h.lintegral_le hφ f hg hg0 hB
  rw [← ofReal_integral_eq_lintegral_ofReal (h.integrable_comp hφ f hg hg0 hB)
    (Eventually.of_forall fun _ => hg0 _)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hB0).mp h1

/-- The constant of the exponential moment bound, `16 (8A+2)^d (2A+1)^d M²`. -/
noncomputable def expConst (d A : ℕ) (M : ℝ) : ℝ :=
  16 * ((8 * A + 2 : ℕ) : ℝ) ^ d * ((2 * A + 1 : ℕ) : ℝ) ^ d * M ^ 2

lemma tailBound_eq (d A : ℕ) (M : ℝ) (m : ℕ) :
    tailBound d A M m = 2 * (expConst d A M ^ m / (m.factorial : ℝ)) := by
  rw [tailBound, expConst, show 4 * (2 * A) + 2 = 8 * A + 2 by ring]

/-- **Exponential moments on the lattice**, uniformly in the scale. -/
theorem integral_cosh_smeared_le (hd : 2 < d) {A : ℕ} {f : Test d} (hs : SupportedIn (A : ℝ) f)
    {M : ℝ} (hM : ∀ y, |f y| ≤ M) {n : ℕ} (hn : 2 ≤ n) :
    ∫ ω, Real.cosh (smeared n f ω) ∂(critFree d) ≤ 2 * Real.exp (expConst d A M) := by
  set K := expConst d A M
  have hn1 : 1 ≤ n := by omega
  let F : ℕ → ConfigSpace (Site d) → ℝ := fun m ω =>
    smeared n f ω ^ (2 * m) / ((2 * m).factorial : ℝ)
  have hF0 : ∀ m ω, 0 ≤ F m ω := fun m ω =>
    div_nonneg (by rw [pow_mul]; positivity) (by positivity)
  have hFc : ∀ m, Continuous (F m) := fun m => ((continuous_smeared hn1 f).pow _).div_const _
  have hFi : ∀ m, Integrable (F m) (critFree d) := fun m =>
    freeState_integrable_of_continuous (hFc m)
  have hb : ∀ m, ∫ ω, F m ω ∂(critFree d) ≤ 2 * (K ^ m / (m.factorial : ℝ)) := fun m => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [F]
    · rw [← tailBound_eq]
      refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun ω => ?_)))
        (integral_abs_pow_div_le hd A hn hM hm)
      simp only [F]
      rw [smeared_eq hn1 hs, (even_two_mul m).pow_abs]
  have hsum : Summable fun m : ℕ => 2 * (K ^ m / (m.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial K).mul_left 2
  have hn' : ∀ m, ∫ ω, ‖F m ω‖ ∂(critFree d) = ∫ ω, F m ω ∂(critFree d) := fun m =>
    integral_congr_ae (Eventually.of_forall fun ω => Real.norm_of_nonneg (hF0 m ω))
  have hs1 : Summable fun m => ∫ ω, F m ω ∂(critFree d) :=
    Summable.of_nonneg_of_le (fun m => integral_nonneg (hF0 m)) hb hsum
  have key := hasSum_integral_of_summable_integral_norm hFi (by simpa only [hn'] using hs1)
  have e : ∀ ω, ∑' m, F m ω = Real.cosh (smeared n f ω) := fun ω =>
    (Real.hasSum_cosh _).tsum_eq
  simp only [e] at key
  rw [← key.tsum_eq]
  refine (hs1.tsum_le_tsum hb hsum).trans (le_of_eq ?_)
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- **Exponential moments of the limit field** are finite. -/
theorem IsFieldLimit.integrable_cosh (h : IsFieldLimit φ μ) (hd : 2 < d)
    (hφ : Tendsto φ atTop atTop) (f : Test d) :
    Integrable (fun X => Real.cosh (X f)) (μ : Measure (Test d → ℝ)) := by
  obtain ⟨M, hM⟩ := exists_bound f
  exact h.integrable_comp hφ f Real.continuous_cosh (fun t => (Real.cosh_pos t).le)
    ((hφ.eventually_ge_atTop 2).mono fun n hn =>
      integral_cosh_smeared_le hd (supportedIn_tbox f) hM hn)

/-- **The exponential moment bound**: `𝔼 cosh(X f) ≤ 2 exp(16 (8A+2)^d (2A+1)^d M²)` for `|f| ≤ M`
supported in `[-A, A]^d`. -/
theorem IsFieldLimit.integral_cosh_le (h : IsFieldLimit φ μ) (hd : 2 < d)
    (hφ : Tendsto φ atTop atTop) {A : ℕ} {f : Test d} (hs : SupportedIn (A : ℝ) f) {M : ℝ}
    (hM : ∀ y, |f y| ≤ M) :
    ∫ X, Real.cosh (X f) ∂(μ : Measure (Test d → ℝ)) ≤ 2 * Real.exp (expConst d A M) :=
  h.integral_comp_le hφ f Real.continuous_cosh (fun t => (Real.cosh_pos t).le)
    ((hφ.eventually_ge_atTop 2).mono fun _ hn => integral_cosh_smeared_le hd hs hM hn)

/-! ## Convergence of moments -/

lemma exists_moment_bound (hd : 2 < d) (f : Test d) (p : ℕ) :
    ∃ B, ∀ n, 2 ≤ n → ∫ ω, |smeared n f ω| ^ (p + 1) ∂(critFree d) ≤ B := by
  obtain ⟨M, hM⟩ := exists_bound f
  have hp : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
  refine ⟨2 * (Real.sqrt (8 * ((4 * (2 * tbox f) + 2 : ℕ) : ℝ) ^ d *
    ((2 * tbox f + 1 : ℕ) : ℝ) ^ d * ((p + 1 : ℕ) : ℝ)) * M) ^ (p + 1), fun n hn => ?_⟩
  have h := latticeField_moment_le hd (tbox f) hn hM hp
  simp only [Real.rpow_natCast, ← smeared_eq' (by omega : 1 ≤ n) f] at h
  exact h

lemma IsFieldLimit.integrable_abs_pow (h : IsFieldLimit φ μ) (hd : 2 < d)
    (hφ : Tendsto φ atTop atTop) (f : Test d) (p : ℕ) :
    Integrable (fun X => |X f| ^ (p + 1)) (μ : Measure (Test d → ℝ)) := by
  obtain ⟨B, hB⟩ := exists_moment_bound hd f p
  exact h.integrable_comp hφ f (g := fun t => |t| ^ (p + 1)) (by fun_prop)
    (fun t => by positivity) ((hφ.eventually_ge_atTop 2).mono fun n hn => hB _ hn)

lemma abs_prod_le_sum {k : ℕ} (a : Fin k → ℝ) :
    |∏ i, a i| ≤ 1 + ∑ i, (1 + |a i| ^ (k + 1)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => |a i|)
    Finset.univ_nonempty
  have h1 : |∏ i, a i| ≤ |a i0| ^ k := by
    rw [Finset.abs_prod]
    calc ∏ i, |a i| ≤ ∏ _i : Fin k, |a i0| :=
          Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i hi => hi0 i hi
      _ = |a i0| ^ k := by simp
  have h2 := Finset.single_le_sum (f := fun i => 1 + |a i| ^ (k + 1))
    (fun i _ => by positivity) (Finset.mem_univ i0)
  have h3 := abs_pow_le_one_add (a i0) k
  linarith

/-- Every product of coordinates is integrable under the limit field. -/
theorem IsFieldLimit.integrable_prod (h : IsFieldLimit φ μ) (hd : 2 < d)
    (hφ : Tendsto φ atTop atTop) {k : ℕ} (f : Fin k → Test d) :
    Integrable (fun X => ∏ i, X (f i)) (μ : Measure (Test d → ℝ)) := by
  refine Integrable.mono' (g := fun X => 1 + ∑ i, (1 + |X (f i)| ^ (k + 1)))
    ((integrable_const (1 : ℝ)).add (integrable_finsetSum Finset.univ fun i _ =>
      (integrable_const (1 : ℝ)).add (h.integrable_abs_pow hd hφ (f i) k)))
    (Finset.measurable_fun_prod _ fun i _ => measurable_pi_apply (f i)).aestronglyMeasurable
    (Eventually.of_forall fun X => ?_)
  rw [Real.norm_eq_abs]
  exact abs_prod_le_sum fun i => X (f i)

/-- **The moments converge**: `⟨∏ᵢ Φ(fᵢ)⟩ → 𝔼 ∏ᵢ X fᵢ` along the scales of the limit field. -/
theorem IsFieldLimit.tendsto_moment (h : IsFieldLimit φ μ) (hd : 2 < d)
    (hφ : Tendsto φ atTop atTop) {k : ℕ} (f : Fin k → Test d) :
    Tendsto (fun n => ∫ ω, ∏ i, smeared (φ n) (f i) ω ∂(critFree d)) atTop
      (𝓝 (∫ X, ∏ i, X (f i) ∂(μ : Measure (Test d → ℝ)))) := by
  have hbd : ∀ i, ∃ B, ∀ n, 2 ≤ n → ∫ ω, |smeared n (f i) ω| ^ (k + 1) ∂(critFree d) ≤ B :=
    fun i => exists_moment_bound hd (f i) k
  choose B hB using hbd
  let gR : ℝ → (Fin k → ℝ) →ᵇ ℝ := fun R => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun v => ∏ i, clip R (v i))
    (continuous_finsetProd _ fun i _ => (continuous_clip R).comp (continuous_apply i))
    (|R| ^ k) fun v => by
      rw [Real.norm_eq_abs, Finset.abs_prod]
      calc ∏ i, |clip R (v i)| ≤ ∏ _i : Fin k, |R| :=
            Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => abs_clip_le R _
        _ = |R| ^ k := by simp
  set C := ∑ i, B i
  -- the error of clipping, for any law with the moment bounds
  have key : ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) (Y : Fin k → Ω → ℝ),
      Integrable (fun ω => ∏ i, Y i ω) ν → (∀ i, Integrable (fun ω => |Y i ω| ^ (k + 1)) ν) →
      (∀ i, ∫ ω, |Y i ω| ^ (k + 1) ∂ν ≤ B i) → ∀ R, 0 < R →
      Integrable (fun ω => gR R fun i => Y i ω) ν →
      |∫ ω, ∏ i, Y i ω ∂ν - ∫ ω, gR R (fun i => Y i ω) ∂ν| ≤ 2 / R * C := by
    intro Ω _ ν Y hY hYi hYB R hR hc
    rw [← integral_sub hY hc]
    calc _ ≤ ∫ ω, |∏ i, Y i ω - gR R (fun i => Y i ω)| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ ω, 2 / R * ∑ i, |Y i ω| ^ (k + 1) ∂ν :=
          integral_mono (hY.sub hc).abs ((integrable_finsetSum _ fun i _ => hYi i).const_mul _)
            fun ω => abs_prod_sub_prod_clip_le (fun i => Y i ω) hR
      _ ≤ 2 / R * C := by
          rw [integral_const_mul, integral_finsetSum _ fun i _ => hYi i]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hYB i) (by positivity)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set R := 6 * (|C| + 1) / ε with hRdef
  have hR : 0 < R := by positivity
  have hRε : 2 / R * C ≤ ε / 3 := by
    have h1 : 2 / R * (|C| + 1) = ε / 3 := by rw [hRdef]; field_simp; norm_num
    rw [← h1]
    exact mul_le_mul_of_nonneg_left ((le_abs_self C).trans (by linarith)) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp (h k f (gR R)) (ε / 3)
    (by positivity)).and (hφ.eventually_ge_atTop 2))
  have h2 := key (μ : Measure (Test d → ℝ)) (fun i X => X (f i)) (h.integrable_prod hd hφ f)
    (fun i => h.integrable_abs_pow hd hφ (f i) k)
    (fun i => h.integral_comp_le hφ (f i) (g := fun t => |t| ^ (k + 1)) (by fun_prop)
      (fun t => by positivity) ((hφ.eventually_ge_atTop 2).mono fun n hn => hB i _ hn)) R hR
    (Integrable.of_bound ((gR R).continuous.measurable.comp (Measurable.of_eval fun i =>
      measurable_pi_apply (f i))).aestronglyMeasurable ‖gR R‖
        (Eventually.of_forall fun X => (gR R).norm_coe_le_norm _))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h3, hn2⟩ := hN n hn
  have hc : ∀ i, Continuous (smeared (φ n) (f i)) := fun i => continuous_smeared (by omega) _
  have h1 := key (critFree d) (fun i ω => smeared (φ n) (f i) ω)
    (freeState_integrable_of_continuous (continuous_finsetProd _ fun i _ => hc i))
    (fun i => freeState_integrable_of_continuous ((hc i).abs.pow _)) (fun i => hB i _ hn2) R hR
    (freeState_integrable_of_continuous ((gR R).continuous.comp (continuous_pi hc)))
  rw [Real.dist_eq] at h3 ⊢
  rw [abs_lt] at h3 ⊢
  rw [abs_le] at h1 h2
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-! ## Spin flip -/

/-- Odd moments of the lattice field vanish. -/
lemma fieldMoment_odd {n k : ℕ} (hn : 1 ≤ n) (hk : Odd k) {A : Fin k → ℕ}
    {t : Fin k → (Fin d → ℝ) → ℝ} (hs : ∀ i, SupportedIn (A i : ℝ) (t i)) :
    fieldMoment d n k A t = 0 := by
  have h0 : ∀ x : Fin k → Site d, critE d (∏ c, spinCM (x c)) = 0 := fun x => by
    have e : critE d (∏ c, spinCM (x c)) = spinCorr d k x := by
      rw [critE_apply, spinCorr]
      exact integral_congr_ae (Eventually.of_forall fun ω => by
        simp only [ContinuousMap.prod_apply]; rfl)
    rw [e, spinCorr_eq_critCorr]
    refine critCorr_odd ?_
    rw [← Nat.not_even_iff_odd, even_card_oddSites_iff, Nat.not_even_iff_odd]
    exact hk
  rw [← confSum_eq_fieldMoment hn hs, confSum]
  simp [h0]

lemma latChar_neg_sub (hd : 2 < d) (f : Test d) :
    Tendsto (fun n => latChar n (-f) - latChar n f) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := exists_bound f
  have hs := supportedIn_tbox f
  have hs' : SupportedIn (tbox f : ℝ) (-f : Test d) := fun y hy =>
    hs y fun h0 => hy (by simp [h0])
  refine (tendsto_charFn_sub hd (A := tbox f) (A' := tbox f) hM (f' := ⇑(-f)) (M' := M)
    (fun y => by simpa using hM y) tendsto_id tendsto_id fun k => ?_).congr' ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [id_eq]
    rcases Nat.even_or_odd k with hk | hk
    · have e : ∀ ω, latticeField d (tbox f) n (⇑(-f)) ω = -latticeField d (tbox f) n f ω :=
        fun ω => by
          rw [show (⇑(-f) : (Fin d → ℝ) → ℝ) = (-1 : ℝ) • ⇑f by ext; simp, latticeField_smul,
            neg_one_mul]
      simp only [fieldMoment, e, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        hk.neg_pow, sub_self]
    · rw [fieldMoment_odd hn hk fun _ => hs, fieldMoment_odd hn hk fun _ => hs', sub_self]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [id_eq, latChar_eq hn hs, latChar_eq hn hs']

/-- **Spin-flip symmetry**: `-X` and `X` have the same law. -/
theorem IsFieldLimit.map_neg (h : IsFieldLimit φ μ) (hd : 2 < d) (hφ : Tendsto φ atTop atTop) :
    (μ : Measure (Test d → ℝ)).map (fun X f => -X f) = μ := by
  have hm : Measurable fun (X : Test d → ℝ) (f : Test d) => -X f :=
    Measurable.of_eval fun f => (measurable_pi_apply f).neg
  have key : μ.map (fun X f => -X f) = μ := by
    refine eq_of_expSum fun k f c => ?_
    have h1 : ∫ X, expSum c (fun i => X (f i)) ∂((μ.map (fun X f => -X f) :
        ProbabilityMeasure (Test d → ℝ)) : Measure (Test d → ℝ)) =
        ∫ X, expSum (-c) (fun i => X (f i)) ∂(μ : Measure (Test d → ℝ)) := by
      change ∫ X, _ ∂((μ : Measure (Test d → ℝ)).map _) = _
      rw [integral_map hm.aemeasurable (aestronglyMeasurable_coords _ f (expSum c).continuous)]
      simp [expSum_apply]
    rw [h1]
    have t1 := h.tendsto_latChar hφ f c
    have t2 := h.tendsto_latChar hφ f (-c)
    have e : ∑ j, (-c) j • f j = -∑ j, c j • f j := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ext z; simp
    rw [e] at t2
    have t3 := t1.add ((latChar_neg_sub hd (∑ j, c j • f j)).comp hφ)
    rw [add_zero] at t3
    exact tendsto_nhds_unique t2 (t3.congr fun n => by simp)
  exact congrArg (fun ν : ProbabilityMeasure (Test d → ℝ) => (ν : Measure (Test d → ℝ))) key

/-! ## Transformations of the field -/

/-- The test `f ∘ e`. -/
noncomputable def pull (e : (Fin d → ℝ) ≃ₜ (Fin d → ℝ)) (f : Test d) : Test d where
  toFun := f ∘ e
  continuous_toFun := f.continuous.comp e.continuous
  hasCompactSupport' := f.hasCompactSupport.comp_homeomorph e

@[simp] lemma pull_apply (e : (Fin d → ℝ) ≃ₜ (Fin d → ℝ)) (f : Test d) (z : Fin d → ℝ) :
    pull e f z = f (e z) := rfl

lemma pull_sum (e : (Fin d → ℝ) ≃ₜ (Fin d → ℝ)) {k : ℕ} (c : Fin k → ℝ) (f : Fin k → Test d) :
    pull e (∑ j, c j • f j) = ∑ j, c j • pull e (f j) := by
  ext z; simp

lemma measurable_pull (e : (Fin d → ℝ) ≃ₜ (Fin d → ℝ)) :
    Measurable fun (X : Test d → ℝ) (f : Test d) => X (pull e f) :=
  Measurable.of_eval fun f => measurable_pi_apply (pull e f)

/-- If the characteristic functional of the lattice field is asymptotically invariant under `e`,
the law of the limit field is invariant. -/
theorem IsFieldLimit.map_pull (h : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop)
    {e : (Fin d → ℝ) ≃ₜ (Fin d → ℝ)}
    (he : ∀ f, Tendsto (fun n => latChar n (pull e f) - latChar n f) atTop (𝓝 0)) :
    (μ : Measure (Test d → ℝ)).map (fun X f => X (pull e f)) = μ := by
  have key : μ.map (fun X f => X (pull e f)) = μ := by
    refine eq_of_expSum fun k f c => ?_
    have h1 : ∫ X, expSum c (fun i => X (f i)) ∂((μ.map (fun X f => X (pull e f)) :
        ProbabilityMeasure (Test d → ℝ)) : Measure (Test d → ℝ)) =
        ∫ X, expSum c (fun i => X (pull e (f i))) ∂(μ : Measure (Test d → ℝ)) := by
      change ∫ X, _ ∂((μ : Measure (Test d → ℝ)).map _) = _
      rw [integral_map (measurable_pull e).aemeasurable
        (aestronglyMeasurable_coords _ f (expSum c).continuous)]
    rw [h1]
    have t2 := h.tendsto_latChar hφ (fun i => pull e (f i)) c
    rw [← pull_sum] at t2
    have t3 := (h.tendsto_latChar hφ f c).add ((he (∑ j, c j • f j)).comp hφ)
    rw [add_zero] at t3
    exact tendsto_nhds_unique t2 (t3.congr fun n => by simp)
  exact congrArg (fun ν : ProbabilityMeasure (Test d → ℝ) => (ν : Measure (Test d → ℝ))) key

/-- Real translations: the characteristic functional is asymptotically invariant. -/
theorem tendsto_latChar_translate (hd : 2 < d) (b : Fin d → ℝ) (f : Test d) :
    Tendsto (fun n => latChar n (pull (Homeomorph.addRight (-b)) f) - latChar n f) atTop
      (𝓝 0) := by
  set g := pull (Homeomorph.addRight (-b)) f with hg
  have hgf : (g : (Fin d → ℝ) → ℝ) = fun z => f (z - b) := by
    funext z; simp [hg, sub_eq_add_neg]
  refine tendsto_of_subseq_tendsto fun ψ hψ => ?_
  obtain ⟨s, θ, hθ, hs⟩ := exists_momentScales_comp hd hψ
  let := s
  have hsub : isingSubseq hd = fun n => ψ (θ n) := funext hs
  have hψθ : Tendsto (fun n => ψ (θ n)) atTop atTop := hψ.comp hθ
  refine ⟨θ, ?_⟩
  obtain ⟨M, hM⟩ := exists_bound f
  obtain ⟨M', hM'⟩ := exists_bound g
  have key := tendsto_charFn_sub hd (A := tbox f) (A' := tbox g) hM hM' hψθ hψθ fun k => by
    have t1 := tendsto_isingMoment hd (k := k) (A := fun _ => tbox g) (f := fun _ => ⇑g)
      (fun _ => g.continuous) fun _ => one_le_tbox g
    have t2 := tendsto_isingMoment hd (k := k) (A := fun _ => tbox f) (f := fun _ => ⇑f)
      (fun _ => f.continuous) fun _ => one_le_tbox f
    have e : isingMoment hd k (fun _ => tbox g) (fun _ => ⇑g) =
        isingMoment hd k (fun _ => tbox f) (fun _ => ⇑f) := by
      have := (isMomentLimit_isingMoment hd).translate_box hd (tendsto_isingSubseq hd) (k := k)
        (fun _ => tbox f) (fun _ => tbox g) (fun _ => one_le_tbox f) (fun _ => one_le_tbox g)
        (fun _ => ⇑f) (fun _ => f.continuous) (fun _ => supportedIn_tbox f) b
        (fun _ => by rw [← hgf]; exact supportedIn_tbox g)
      rw [← this, hgf]
    have t3 := t1.sub t2
    rw [e, sub_self, hsub] at t3
    exact t3
  refine key.congr' ?_
  filter_upwards [hψθ.eventually_ge_atTop 1] with n hn
  rw [latChar_eq hn (supportedIn_tbox g), latChar_eq hn (supportedIn_tbox f)]

/-- **The limit field is invariant in law under real translations.** -/
theorem IsFieldLimit.map_translate (h : IsFieldLimit φ μ) (hd : 2 < d)
    (hφ : Tendsto φ atTop atTop) (b : Fin d → ℝ) :
    (μ : Measure (Test d → ℝ)).map (fun X f => X (pull (Homeomorph.addRight (-b)) f)) = μ :=
  h.map_pull hφ (tendsto_latChar_translate hd b)

/-- **The limit field is invariant in law under rotations and reflections** (`d = 3`). -/
theorem IsFieldLimit.map_rot {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test 3 → ℝ)}
    (h : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop) {O : Matrix (Fin 3) (Fin 3) ℝ}
    (hO : IsOrth O) :
    (μ : Measure (Test 3 → ℝ)).map (fun X f => X (pull (rotHomeo hO) f)) = μ := by
  refine h.map_pull hφ fun f => ?_
  have hs := supportedIn_tbox (pull (rotHomeo hO) f)
  refine (tendsto_charFn_rot_sub hO (A := tbox f) (A' := tbox (pull (rotHomeo hO) f))
    f.continuous (supportedIn_tbox f) hs).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [latChar_eq hn hs, latChar_eq hn (supportedIn_tbox f)]
  rfl

/-- The Euclidean motion `z ↦ O z + b` applied to a test: `z ↦ f(Oᵀ(z - b))`. -/
noncomputable def euclid {O : Matrix (Fin d) (Fin d) ℝ} (hO : IsOrth O) (b : Fin d → ℝ)
    (f : Test d) : Test d := pull (Homeomorph.addRight (-b)) (pull (rotHomeo hO) f)

lemma euclid_apply {O : Matrix (Fin d) (Fin d) ℝ} (hO : IsOrth O) (b : Fin d → ℝ) (f : Test d)
    (z : Fin d → ℝ) : euclid hO b f z = f (Oᵀ *ᵥ (z - b)) := by
  simp [euclid, rotHomeo_apply, sub_eq_add_neg]

lemma measurable_euclid {O : Matrix (Fin d) (Fin d) ℝ} (hO : IsOrth O) (b : Fin d → ℝ) :
    Measurable fun (X : Test d → ℝ) (f : Test d) => X (euclid hO b f) :=
  Measurable.of_eval fun f => measurable_pi_apply (euclid hO b f)

/-- **Euclidean invariance in law of the limit field** (`d = 3`): for every orthogonal `O`,
reflections included, and every real `b`, the field `f ↦ X (f(Oᵀ(· - b)))` has the law of `X`. -/
theorem IsFieldLimit.map_euclid {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test 3 → ℝ)}
    (h : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop) {O : Matrix (Fin 3) (Fin 3) ℝ}
    (hO : IsOrth O) (b : Fin 3 → ℝ) :
    (μ : Measure (Test 3 → ℝ)).map (fun X f => X (euclid hO b f)) = μ := by
  have h1 := h.map_translate two_lt_three hφ b
  have h2 := h.map_rot hφ hO
  conv_rhs => rw [← h2, ← h1]
  rw [Measure.map_map (measurable_pull _) (measurable_pull _)]
  rfl

end StatMech.Ising.Scaling.Field
