/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CubeMoments

/-!
# Weighted Block Bound for the Critical Ising Model

Qiu's block estimate (arXiv:2612.26587, eq. (blockbound)) asks, for the state used in the
transfer argument, that `‖∑_x c_x σ_x‖_p ≤ C_A p √χ_n ‖c‖_2` for every real weight `c`
supported in `Q_{⌈An⌉}`, `Q_m = [-m, m]^d`, and every `p ≥ 2`. Here it is proved for the
critical infinite-volume free state `freeState d β_c 0` on `ℤ^d`, `d ≥ 3`, in the stronger form
with `√p` in place of `p`:

* `weightedSpin_mgf_le`: Newman's sub-Gaussian bound on any finite graph for real weights
  `c ≥ 0`, `⟨e^{t ∑ c σ}⟩ ≤ exp (t² ⟨(∑ c σ)²⟩ / 2)`, from the integer-weight bound
  `blockMGF_le_exp_sinh` with weights `⌊N c⌋ + 1` at `t / N`, `N → ∞`.
* `freeState_weighted_mgf_le`: the same in the infinite-volume free state, any `β ≥ 0`.
* `freeState_signed_mgf_le`: signed weights, with variance proxy `4 (⟨(X⁺)²⟩ + ⟨(X⁻)²⟩)`
  from `e^{a - b} ≤ (e^{2a} + e^{-2b}) / 2`.
* `critical_weighted_moment_le`: for `A ⊆ Q_R`, every real `c` and every `p > 0`,
  `⟨|∑_{x ∈ A} c_x σ_x|^p⟩_{β_c} ≤ 2 (√(8 p χ_{2R} ∑_{x ∈ A} c_x²))^p`, `χ_m = ∑_{Q_m} G`.
* `critical_weighted_moment_le_doubling`: Qiu's form. For `n ≥ 2` and `R ≤ K n`,
  `⟨|∑_{x ∈ A} c_x σ_x|^p⟩ ≤ 2 (√(8 (8K+2)^d p χ_n ∑ c²))^p`, i.e.
  `‖∑ c σ‖_p ≤ 2^{1/p} √(8 (8K+2)^d) √p √χ_n ‖c‖_2`, which is at most `C_K p √χ_n ‖c‖_2`
  for `p ≥ 1`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling

open Finset MeasureTheory Filter Topology
open StatMech.Lattice StatMech.Ising StatMech.Ising.Triviality StatMech.Ising.Criticality

/-! ## A. Real nonnegative weights on a finite graph -/

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The weighted block spin `∑_x c_x σ_x` with real weights. -/
noncomputable def weightedSpin (c : V → ℝ) (s : ConfigSpace V) : ℝ := ∑ x, c x * spin s x

/-- The integer weights `⌊c N⌋ + 1 ≥ 1`. -/
noncomputable def floorWeights (c : V → ℝ) (N : ℕ) : V → ℕ := fun x => ⌊c x * N⌋₊ + 1

omit [Fintype V] [DecidableEq V] in
lemma tendsto_floorWeights_div {c : V → ℝ} (hc : ∀ x, 0 ≤ c x) (x : V) :
    Tendsto (fun N : ℕ => (floorWeights c N x : ℝ) / N) atTop (𝓝 (c x)) := by
  have h1 := (tendsto_nat_floor_mul_div_atTop (hc x)).comp tendsto_natCast_atTop_atTop
  have h2 := (tendsto_one_div_atTop_nhds_zero_nat : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop _)
  have h := h1.add h2
  rw [add_zero] at h
  refine h.congr' (Eventually.of_forall fun N => ?_)
  simp only [Function.comp_apply, floorWeights]
  push_cast
  rw [add_div]

omit [DecidableEq V] in
lemma tendsto_blockSpin_floorWeights {c : V → ℝ} (hc : ∀ x, 0 ≤ c x) (s : ConfigSpace V) :
    Tendsto (fun N : ℕ => blockSpin (floorWeights c N) s / N) atTop (𝓝 (weightedSpin c s)) := by
  have h := tendsto_finsetSum (Finset.univ : Finset V)
    fun x _ => (tendsto_floorWeights_div hc x).mul_const (spin s x)
  refine h.congr' (Eventually.of_forall fun N => ?_)
  dsimp only
  unfold blockSpin
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

lemma tendsto_natCast_mul_sinh_div (t : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ) * Real.sinh (t / N)) atTop (𝓝 t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have h := (Real.hasDerivAt_sinh 0).tendsto_slope_zero
  simp only [zero_add, Real.sinh_zero, sub_zero, smul_eq_mul, Real.cosh_zero] at h
  have hu : Tendsto (fun N : ℕ => t / (N : ℝ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_const_div_atTop_nhds_zero_nat t)
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN' : (N : ℝ) ≠ 0 := by positivity
      exact div_ne_zero ht hN'
  have h2 := (h.comp hu).const_mul t
  rw [mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (N : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply]
  field_simp

/-- **Newman's sub-Gaussian bound, real nonnegative weights.** On every finite graph with
`β ≥ 0` and zero field, for weights `c ≥ 0` and every real `t`,
`⟨e^{t ∑ c σ}⟩ ≤ exp (t² ⟨(∑ c σ)²⟩ / 2)`. -/
theorem weightedSpin_mgf_le {β : ℝ} (hβ : 0 ≤ β) {c : V → ℝ} (hc : ∀ x, 0 ≤ c x) (t : ℝ) :
    isingExpectation G β 0 (fun s => Real.exp (t * weightedSpin c s)) ≤
      Real.exp (t ^ 2 * isingExpectation G β 0 (fun s => weightedSpin c s ^ 2) / 2) := by
  have hn (N : ℕ) : ∀ v, 1 ≤ floorWeights c N v := fun v => by unfold floorWeights; omega
  have hbound (N : ℕ) := blockMGF_le_exp_sinh G hβ (hn N) (t / N)
  have hL : Tendsto (fun N : ℕ => blockMGF G β (floorWeights c N) (t / N)) atTop
      (𝓝 (isingExpectation G β 0 (fun s => Real.exp (t * weightedSpin c s)))) := by
    have hlim := tendsto_finsetSum (Finset.univ : Finset (ConfigSpace V)) fun s _ =>
      (((Real.continuous_exp.tendsto _).comp
        ((tendsto_blockSpin_floorWeights hc s).const_mul t)).const_mul (isingProb G β 0 s))
    refine hlim.congr' (Eventually.of_forall fun N => ?_)
    unfold blockMGF isingExpectation
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Function.comp_apply]
    congr 2
    ring
  have hR : Tendsto (fun N : ℕ => Real.exp (blockSecondMoment G β (floorWeights c N) *
        Real.sinh (t / N) ^ 2 / 2)) atTop
      (𝓝 (Real.exp (t ^ 2 * isingExpectation G β 0 (fun s => weightedSpin c s ^ 2) / 2))) := by
    have hm := tendsto_finsetSum (Finset.univ : Finset (ConfigSpace V)) fun s _ =>
      ((tendsto_blockSpin_floorWeights hc s).pow 2).const_mul (isingProb G β 0 s)
    have hprod := (hm.mul ((tendsto_natCast_mul_sinh_div t).pow 2)).div_const 2
    refine (Real.continuous_exp.tendsto _).comp ?_
    have hval : (∑ s : ConfigSpace V, isingProb G β 0 s * weightedSpin c s ^ 2) * t ^ 2 / 2 =
        t ^ 2 * isingExpectation G β 0 (fun s => weightedSpin c s ^ 2) / 2 := by
      unfold isingExpectation; ring
    rw [hval] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (N : ℝ) ≠ 0 := by positivity
    unfold blockSecondMoment isingExpectation
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    field_simp
  exact le_of_tendsto_of_tendsto' hL hR hbound

end Finite

/-! ## B. The infinite-volume free state -/

variable {d : ℕ}

/-- The weighted magnetization `∑_{x ∈ A} c_x σ_x(ω)`. -/
noncomputable def latticeWeighted (A : Finset (Site d)) (c : Site d → ℝ)
    (ω : ConfigSpace (Site d)) : ℝ :=
  ∑ x ∈ A, c x * spin ω x

lemma continuous_latticeWeighted (A : Finset (Site d)) (c : Site d → ℝ) :
    Continuous (latticeWeighted A c) := by
  unfold latticeWeighted
  exact continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_spin_apply x)

lemma latticeWeighted_glue {n : ℕ} {A : Finset (Site d)} (hA : A ⊆ boxFinset d n)
    (c : Site d → ℝ) (ω : ConfigSpace {x // x ∈ boxFinset d n}) :
    latticeWeighted A c (glue (minusField d) (isingCfgEquiv (ivBoxEquiv d n) ω)) =
      weightedSpin (fun y : {x // x ∈ boxFinset d n} => if y.1 ∈ A then c y.1 else 0) ω := by
  unfold latticeWeighted weightedSpin
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hmap : (Finset.univ.filter fun y : {x // x ∈ boxFinset d n} => y.1 ∈ A).map
      (Function.Embedding.subtype _) = A := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hA hx⟩, hx, rfl⟩
  conv_lhs => rw [← hmap]
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Function.Embedding.subtype_apply]
  rw [spin_glue_ivBox ω y.2]

lemma freeMeasure_weighted_mgf_le {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} {A : Finset (Site d)}
    (hA : A ⊆ boxFinset d n) {c : Site d → ℝ} (hc : ∀ x, 0 ≤ c x) (t : ℝ) :
    ∫ ω, Real.exp (t * latticeWeighted A c ω)
        ∂(freeMeasure d n β 0 : Measure (ConfigSpace (Site d))) ≤
      Real.exp (t ^ 2 * (∫ ω, latticeWeighted A c ω ^ 2
        ∂(freeMeasure d n β 0 : Measure (ConfigSpace (Site d)))) / 2) := by
  rw [integral_freeMeasure_eq_graphS, integral_freeMeasure_eq_graphS]
  simp only [latticeWeighted_glue hA]
  refine weightedSpin_mgf_le _ hβ (fun y => ?_) t
  split_ifs
  · exact hc _
  · exact le_rfl

/-- **Newman's bound for nonnegative weights in the infinite-volume free state.** -/
theorem freeState_weighted_mgf_le {β : ℝ} (hβ : 0 ≤ β) (A : Finset (Site d))
    {c : Site d → ℝ} (hc : ∀ x, 0 ≤ c x) (t : ℝ) :
    ∫ ω, Real.exp (t * latticeWeighted A c ω)
        ∂(freeState d β 0 : Measure (ConfigSpace (Site d))) ≤
      Real.exp (t ^ 2 * (∫ ω, latticeWeighted A c ω ^ 2
        ∂(freeState d β 0 : Measure (ConfigSpace (Site d)))) / 2) := by
  obtain ⟨φ, hφ, hweak⟩ := freeState_isInfiniteVolumeState d β 0
  have hc1 : Continuous fun ω => Real.exp (t * latticeWeighted A c ω) :=
    (continuous_const.mul (continuous_latticeWeighted A c)).rexp
  have hc2 : Continuous fun ω => latticeWeighted A c ω ^ 2 :=
    (continuous_latticeWeighted A c).pow 2
  have h1 := hweak.tendsto_integral (BoundedContinuousFunction.mkOfCompact ⟨_, hc1⟩)
  have h2 := hweak.tendsto_integral (BoundedContinuousFunction.mkOfCompact ⟨_, hc2⟩)
  simp only [Function.comp_apply, BoundedContinuousFunction.mkOfCompact_apply,
    ContinuousMap.coe_mk] at h1 h2
  have h2' := (Real.continuous_exp.tendsto _).comp (((h2.const_mul (t ^ 2)).div_const 2))
  refine le_of_tendsto_of_tendsto h1 h2' ?_
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_subset_boxFinset A)] with k hk
  exact freeMeasure_weighted_mgf_le hβ hk hc t

/-! ## C. Signed weights and `p`-th moments -/

/-- The positive part `c⁺ = max c 0`. -/
noncomputable def posPart (c : Site d → ℝ) : Site d → ℝ := fun x => max (c x) 0

/-- The negative part `c⁻ = max (-c) 0`. -/
noncomputable def negPart (c : Site d → ℝ) : Site d → ℝ := fun x => max (-c x) 0

lemma latticeWeighted_pos_sub_neg (A : Finset (Site d)) (c : Site d → ℝ)
    (ω : ConfigSpace (Site d)) :
    latticeWeighted A c ω =
      latticeWeighted A (posPart c) ω - latticeWeighted A (negPart c) ω := by
  unfold latticeWeighted posPart negPart
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← sub_mul]
  congr 1
  rcases le_total 0 (c x) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- `e^{a - b} ≤ (e^{2a} + e^{-2b}) / 2`. -/
lemma exp_sub_le_half_add (a b : ℝ) :
    Real.exp (a - b) ≤ (Real.exp (2 * a) + Real.exp (-2 * b)) / 2 := by
  have h1 : Real.exp (a - b) = Real.exp a * Real.exp (-b) := by rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (2 * a) = Real.exp a ^ 2 := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have h3 : Real.exp (-2 * b) = Real.exp (-b) ^ 2 := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  rw [h1, h2, h3]
  nlinarith [sq_nonneg (Real.exp a - Real.exp (-b))]

/-- **Sub-Gaussian bound for signed weights.** With `X = ∑_{x ∈ A} c_x σ_x` and
`X^± = ∑_{x ∈ A} c^±_x σ_x`, `⟨e^{t X}⟩ ≤ exp (t² · 4 (⟨(X⁺)²⟩ + ⟨(X⁻)²⟩) / 2)`. -/
theorem freeState_signed_mgf_le {β : ℝ} (hβ : 0 ≤ β) (A : Finset (Site d))
    (c : Site d → ℝ) (t : ℝ) :
    ∫ ω, Real.exp (t * latticeWeighted A c ω)
        ∂(freeState d β 0 : Measure (ConfigSpace (Site d))) ≤
      Real.exp (t ^ 2 * (4 * ((∫ ω, latticeWeighted A (posPart c) ω ^ 2
          ∂(freeState d β 0 : Measure (ConfigSpace (Site d)))) +
        (∫ ω, latticeWeighted A (negPart c) ω ^ 2
          ∂(freeState d β 0 : Measure (ConfigSpace (Site d)))))) / 2) := by
  set μ := (freeState d β 0 : Measure (ConfigSpace (Site d)))
  set P := latticeWeighted A (posPart c)
  set Q := latticeWeighted A (negPart c)
  set vP := ∫ ω, P ω ^ 2 ∂μ
  set vQ := ∫ ω, Q ω ^ 2 ∂μ
  have hP := continuous_latticeWeighted A (posPart c)
  have hQ := continuous_latticeWeighted A (negPart c)
  have hI1 : Integrable (fun ω => Real.exp ((2 * t) * P ω)) μ :=
    freeState_integrable_of_continuous ((continuous_const.mul hP).rexp)
  have hI2 : Integrable (fun ω => Real.exp ((-2 * t) * Q ω)) μ :=
    freeState_integrable_of_continuous ((continuous_const.mul hQ).rexp)
  have hstep : ∫ ω, Real.exp (t * latticeWeighted A c ω) ∂μ ≤
      ∫ ω, (Real.exp ((2 * t) * P ω) + Real.exp ((-2 * t) * Q ω)) / 2 ∂μ := by
    refine integral_mono
      (freeState_integrable_of_continuous
        ((continuous_const.mul (continuous_latticeWeighted A c)).rexp))
      ((hI1.add hI2).div_const 2) fun ω => ?_
    simp only
    rw [latticeWeighted_pos_sub_neg, mul_sub]
    have := exp_sub_le_half_add (t * P ω) (t * Q ω)
    simpa only [mul_assoc, neg_mul] using this
  rw [integral_div, integral_add hI1 hI2] at hstep
  have h1 := freeState_weighted_mgf_le hβ A (c := posPart c) (fun x => le_max_right _ _) (2 * t)
  have h2 := freeState_weighted_mgf_le hβ A (c := negPart c) (fun x => le_max_right _ _)
    (-2 * t)
  have hvP : 0 ≤ vP := integral_nonneg fun ω => sq_nonneg _
  have hvQ : 0 ≤ vQ := integral_nonneg fun ω => sq_nonneg _
  have hE : Real.exp ((2 * t) ^ 2 * vP / 2) ≤
      Real.exp (t ^ 2 * (4 * (vP + vQ)) / 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) hvQ])
  have hF : Real.exp ((-2 * t) ^ 2 * vQ / 2) ≤
      Real.exp (t ^ 2 * (4 * (vP + vQ)) / 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) hvP])
  linarith

/-- **`p`-th moments from a sub-Gaussian bound.** If `⟨e^{t X}⟩ ≤ e^{t² v / 2}` for every
real `t`, with `v > 0` and `X` continuous, then `⟨|X|^p⟩ ≤ 2 (√(p v))^p` for every `p > 0`. -/
theorem freeState_moment_le_of_mgf {β : ℝ} {X : ConfigSpace (Site d) → ℝ}
    (hX : Continuous X) {v : ℝ} (hv : 0 < v)
    (hmgf : ∀ t : ℝ, ∫ ω, Real.exp (t * X ω)
        ∂(freeState d β 0 : Measure (ConfigSpace (Site d))) ≤ Real.exp (t ^ 2 * v / 2))
    {p : ℝ} (hp : 0 < p) :
    ∫ ω, |X ω| ^ p ∂(freeState d β 0 : Measure (ConfigSpace (Site d))) ≤
      2 * Real.sqrt (p * v) ^ p := by
  set μ := (freeState d β 0 : Measure (ConfigSpace (Site d)))
  set s := Real.sqrt (p * v)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = p * v := Real.sq_sqrt (by positivity)
  set t := p / s
  have ht : 0 < t := by positivity
  have hI1 : Integrable (fun ω => Real.exp (t * X ω)) μ :=
    freeState_integrable_of_continuous ((continuous_const.mul hX).rexp)
  have hI2 : Integrable (fun ω => Real.exp (-t * X ω)) μ :=
    freeState_integrable_of_continuous ((continuous_const.mul hX).rexp)
  set c := (p / (Real.exp 1 * t)) ^ p
  have hstep : ∫ ω, |X ω| ^ p ∂μ ≤ ∫ ω, c * (Real.exp (t * X ω) + Real.exp (-t * X ω)) ∂μ :=
    integral_mono (freeState_integrable_of_continuous ((hX.abs).rpow_const fun _ => Or.inr hp.le))
      ((hI1.add hI2).const_mul c) fun ω => abs_rpow_le_exp_add_exp hp ht (X ω)
  rw [integral_const_mul, integral_add hI1 hI2] at hstep
  have h1 := hmgf t
  have h2 := hmgf (-t)
  rw [neg_sq] at h2
  have htS : t ^ 2 * v / 2 = p / 2 := by
    simp only [t]; rw [div_pow, hs2]; field_simp
  rw [htS] at h1 h2
  have hc0 : 0 ≤ c := Real.rpow_nonneg (by positivity) p
  have hc : c = s ^ p / Real.exp p := by
    simp only [c, t]
    have : p / (Real.exp 1 * (p / s)) = s / Real.exp 1 := by field_simp
    rw [this, Real.div_rpow hs.le (Real.exp_pos 1).le, Real.exp_one_rpow]
  calc ∫ ω, |X ω| ^ p ∂μ
      ≤ c * (Real.exp (p / 2) + Real.exp (p / 2)) := by
        refine hstep.trans (mul_le_mul_of_nonneg_left ?_ hc0)
        exact add_le_add h1 h2
    _ = 2 * s ^ p * (Real.exp (p / 2) / Real.exp p) := by rw [hc]; ring
    _ ≤ 2 * s ^ p * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_one (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (by linarith)
    _ = 2 * s ^ p := mul_one _

/-! ## D. The second moment at `β_c` -/

/-- `⟨(∑_{x ∈ A} a_x σ_x)²⟩_{β_c} = ∑_{x, y ∈ A} a_x a_y G (x - y)`. -/
lemma critical_weighted_sq_eq (hd : 2 < d) (A : Finset (Site d)) (a : Site d → ℝ) :
    ∫ ω, latticeWeighted A a ω ^ 2
        ∂(freeState d (Ising.betaC d) 0 : Measure (ConfigSpace (Site d))) =
      ∑ x ∈ A, ∑ y ∈ A, a x * a y * critG d (x - y) := by
  have hsq : (fun ω => latticeWeighted A a ω ^ 2) =
      fun ω => ∑ x ∈ A, ∑ y ∈ A, a x * a y * (spin ω x * spin ω y) := by
    funext ω
    unfold latticeWeighted
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [hsq, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
    (freeState_integrable_of_continuous (continuous_spin_mul_spin x y)).const_mul _]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ =>
    (freeState_integrable_of_continuous (continuous_spin_mul_spin x y)).const_mul _]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, ← criticalTwoPoint_eq_integral hd x y]

lemma critical_col_sum_le (hd : 2 < d) (R : ℕ) {y : Site d} (hy : y ∈ symBox d R) :
    ∑ x ∈ symBox d R, critG d (x - y) ≤ boxSum (critG d) (2 * R) := by
  classical
  have hinj : Set.InjOn (fun x : Site d => x - y) ↑(symBox d R) :=
    fun a _ b _ h => sub_left_injective h
  rw [← Finset.sum_image (f := critG d) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => critG_nonneg (by omega) z
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
  rw [mem_symBox] at hx hy ⊢
  intro i
  have h1 := hx i
  have h2 := hy i
  simp only [Pi.sub_apply]
  rw [abs_le] at h1 h2 ⊢
  push_cast
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Schur bound.** For `A ⊆ Q_R` and any real `a`,
`∑_{x, y ∈ A} a_x a_y G (x - y) ≤ χ_{2R} ∑_{x ∈ A} a_x²`. -/
lemma critical_quadForm_le (hd : 2 < d) {R : ℕ} {A : Finset (Site d)} (hA : A ⊆ symBox d R)
    (a : Site d → ℝ) :
    ∑ x ∈ A, ∑ y ∈ A, a x * a y * critG d (x - y) ≤
      boxSum (critG d) (2 * R) * ∑ x ∈ A, a x ^ 2 := by
  have hG : ∀ z, 0 ≤ critG d z := critG_nonneg (by omega)
  have hrow : ∀ x ∈ A, ∑ y ∈ A, critG d (x - y) ≤ boxSum (critG d) (2 * R) := fun x hx =>
    (Finset.sum_le_sum_of_subset_of_nonneg hA fun y _ _ => hG _).trans
      (critical_row_sum_le hd R (hA hx))
  have hcol : ∀ y ∈ A, ∑ x ∈ A, critG d (x - y) ≤ boxSum (critG d) (2 * R) := fun y hy =>
    (Finset.sum_le_sum_of_subset_of_nonneg hA fun x _ _ => hG _).trans
      (critical_col_sum_le hd R (hA hy))
  have hpt : ∀ x y, a x * a y * critG d (x - y) ≤
      a x ^ 2 / 2 * critG d (x - y) + a y ^ 2 / 2 * critG d (x - y) := fun x y => by
    nlinarith [mul_nonneg (hG (x - y)) (sq_nonneg (a x - a y))]
  have hP1 : ∑ x ∈ A, ∑ y ∈ A, a x ^ 2 / 2 * critG d (x - y) ≤
      ∑ x ∈ A, a x ^ 2 / 2 * boxSum (critG d) (2 * R) := by
    refine Finset.sum_le_sum fun x hx => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow x hx) (by positivity)
  have hP2 : ∑ x ∈ A, ∑ y ∈ A, a y ^ 2 / 2 * critG d (x - y) ≤
      ∑ y ∈ A, a y ^ 2 / 2 * boxSum (critG d) (2 * R) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hcol y hy) (by positivity)
  calc ∑ x ∈ A, ∑ y ∈ A, a x * a y * critG d (x - y)
      ≤ ∑ x ∈ A, ∑ y ∈ A, (a x ^ 2 / 2 * critG d (x - y) + a y ^ 2 / 2 * critG d (x - y)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
    _ = ∑ x ∈ A, ∑ y ∈ A, a x ^ 2 / 2 * critG d (x - y) +
          ∑ x ∈ A, ∑ y ∈ A, a y ^ 2 / 2 * critG d (x - y) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_add_distrib
    _ ≤ ∑ x ∈ A, a x ^ 2 / 2 * boxSum (critG d) (2 * R) +
          ∑ y ∈ A, a y ^ 2 / 2 * boxSum (critG d) (2 * R) := add_le_add hP1 hP2
    _ = boxSum (critG d) (2 * R) * ∑ x ∈ A, a x ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring

lemma posPart_sq_le (c : Site d → ℝ) (x : Site d) : posPart c x ^ 2 ≤ c x ^ 2 := by
  unfold posPart
  rcases le_total (c x) 0 with h | h
  · rw [max_eq_right h, zero_pow two_ne_zero]; exact sq_nonneg _
  · rw [max_eq_left h]

lemma negPart_sq_le (c : Site d → ℝ) (x : Site d) : negPart c x ^ 2 ≤ c x ^ 2 := by
  unfold negPart
  rcases le_total (-c x) 0 with h | h
  · rw [max_eq_right h, zero_pow two_ne_zero]; exact sq_nonneg _
  · rw [max_eq_left h, neg_sq]

/-! ## E. The weighted block bound -/

/-- **Weighted block bound at `β_c`.** For `d ≥ 3`, `A ⊆ Q_R = [-R, R]^d`, every real weight
`c` and every `p > 0`, in the critical infinite-volume free state,
`⟨|∑_{x ∈ A} c_x σ_x|^p⟩ ≤ 2 (√(8 p χ_{2R} ∑_{x ∈ A} c_x²))^p`. -/
theorem critical_weighted_moment_le (hd : 2 < d) {R : ℕ} {A : Finset (Site d)}
    (hA : A ⊆ symBox d R) (c : Site d → ℝ) {p : ℝ} (hp : 0 < p) :
    ∫ ω, |latticeWeighted A c ω| ^ p
        ∂(freeState d (Ising.betaC d) 0 : Measure (ConfigSpace (Site d))) ≤
      2 * Real.sqrt (8 * p * boxSum (critG d) (2 * R) * ∑ x ∈ A, c x ^ 2) ^ p := by
  set μ := (freeState d (Ising.betaC d) 0 : Measure (ConfigSpace (Site d)))
  set χ := boxSum (critG d) (2 * R)
  have hχ : 0 < χ := critical_boxSum_pos (by omega) _
  set S := ∑ x ∈ A, c x ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun x _ => sq_nonneg _
  rcases hS.eq_or_lt with hS0 | hSpos
  · -- all weights on `A` vanish
    have hc0 : ∀ x ∈ A, c x = 0 := fun x hx => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg (c x))).mp hS0.symm x hx
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    have hX : ∀ ω, latticeWeighted A c ω = 0 := fun ω => by
      unfold latticeWeighted
      exact Finset.sum_eq_zero fun x hx => by rw [hc0 x hx, zero_mul]
    simp only [hX, abs_zero, Real.zero_rpow hp.ne', integral_zero]
    positivity
  have hvP : ∫ ω, latticeWeighted A (posPart c) ω ^ 2 ∂μ ≤ χ * S := by
    rw [critical_weighted_sq_eq hd]
    refine (critical_quadForm_le hd hA _).trans (mul_le_mul_of_nonneg_left ?_ hχ.le)
    exact Finset.sum_le_sum fun x _ => posPart_sq_le c x
  have hvQ : ∫ ω, latticeWeighted A (negPart c) ω ^ 2 ∂μ ≤ χ * S := by
    rw [critical_weighted_sq_eq hd]
    refine (critical_quadForm_le hd hA _).trans (mul_le_mul_of_nonneg_left ?_ hχ.le)
    exact Finset.sum_le_sum fun x _ => negPart_sq_le c x
  have hmgf : ∀ t : ℝ, ∫ ω, Real.exp (t * latticeWeighted A c ω) ∂μ ≤
      Real.exp (t ^ 2 * (8 * χ * S) / 2) := fun t => by
    refine (freeState_signed_mgf_le (ising_betaC_pos (by omega : 2 ≤ d)).le A c t).trans
      (Real.exp_le_exp.mpr ?_)
    have := mul_le_mul_of_nonneg_left (add_le_add hvP hvQ) (sq_nonneg t)
    nlinarith [this]
  have h := freeState_moment_le_of_mgf (continuous_latticeWeighted A c)
    (by positivity : 0 < 8 * χ * S) hmgf hp
  have hrw : p * (8 * χ * S) = 8 * p * χ * S := by ring
  rw [hrw] at h
  exact h

/-- **Qiu's block estimate (eq. (blockbound)) at `β_c`.** For `d ≥ 3`, `n ≥ 2`, `R ≤ K n`,
`A ⊆ Q_R`, every real weight `c` and every `p > 0`,
`⟨|∑_{x ∈ A} c_x σ_x|^p⟩_{β_c} ≤ 2 (√(8 (8K+2)^d p χ_n ∑_{x ∈ A} c_x²))^p`. -/
theorem critical_weighted_moment_le_doubling (hd : 2 < d) {K n R : ℕ} (hn : 2 ≤ n)
    (hR : R ≤ K * n) {A : Finset (Site d)} (hA : A ⊆ symBox d R) (c : Site d → ℝ)
    {p : ℝ} (hp : 0 < p) :
    ∫ ω, |latticeWeighted A c ω| ^ p
        ∂(freeState d (Ising.betaC d) 0 : Measure (ConfigSpace (Site d))) ≤
      2 * Real.sqrt (8 * ((4 * (2 * K) + 2 : ℕ) : ℝ) ^ d * p * boxSum (critG d) n *
        ∑ x ∈ A, c x ^ 2) ^ p := by
  refine (critical_weighted_moment_le hd hA c hp).trans ?_
  have hpos := critical_boxSum_pos (d := d) (by omega) n
  have hmass := critical_boxMass_le hd hn (2 * K)
  rw [div_le_iff₀ hpos] at hmass
  have hmono : boxSum (critG d) (2 * R) ≤ boxSum (critG d) (2 * K * n) :=
    boxSum_mono (critG_nonneg (by omega)) (by rw [mul_assoc]; omega)
  have hS : 0 ≤ ∑ x ∈ A, c x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.sqrt_nonneg _)
    (Real.sqrt_le_sqrt ?_) hp.le) (by norm_num)
  have h2 : boxSum (critG d) (2 * R) ≤ ((4 * (2 * K) + 2 : ℕ) : ℝ) ^ d * boxSum (critG d) n := by
    linarith
  have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 8 * p)
  have := mul_le_mul_of_nonneg_right this hS
  nlinarith [this]

end StatMech.Ising.Scaling
