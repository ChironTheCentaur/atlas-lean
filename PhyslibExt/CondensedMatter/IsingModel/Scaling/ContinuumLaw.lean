/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumTransferLimit
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# The Continuum Limit of the Critical Ising Field as a Probability Law

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
works with the subsequential limit `X` of the rescaled critical fields as a random field: "the
second-moment argument gives tightness and passes the symmetries and site reflection inequalities
to each limit `X`". The moment functional `isingMoment` of `ContinuumTransferLimit` only records the
mixed moments. Bounded observables such as the truncated blocks `B · 1{|B| ≤ L}` of `lem:slab` need
the law itself. This file builds it for any countable family of tests.

* `TestFamily d`: box radii `A j ≥ 1` and bounded continuous tests `f j`, `j : ℕ`.
* `latticeLaw T n`: the law on `ℕ → ℝ` of `(Φ_n^{A j}(f j))_j` under the critical free state.
* `isTight_latticeLaw`: the laws with `n ≥ 2` form a tight set (second moments, Chebyshev, and a
  product of closed balls).
* `isingLaw hd T`, `lawSubseq hd T`, `tendsto_lawSubseq`: by Prokhorov's theorem
  (`isCompact_closure_of_isTightMeasureSet`) some subsequence of `isingSubseq` has lattice laws
  converging weakly to a probability measure `isingLaw hd T` on `ℕ → ℝ`.
* `lintegral_abs_rpow_le`, `integrable_abs_rpow`: every absolute moment of every coordinate is
  finite under the limit law, with the lattice bound (Fatou for weak limits).
* `integral_prod_eval`: **the mixed moments of the law are the limit moments of the stack**,
  `∫ ∏_{i<k} x (j i) d(isingLaw) = isingMoment hd k (A ∘ j) (f ∘ j)` (uniform integrability from the
  next moment, by truncation).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law

open MeasureTheory Filter Topology Finset
open scoped ENNReal NNReal BoundedContinuousFunction
open StatMech.Lattice StatMech.Ising StatMech.Ising.Triviality StatMech.Ising.Criticality
open StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.Transfer

variable {d : ℕ}

/-- A countable family of smeared-field tests: box radii `A j ≥ 1`, continuous bounded tests. -/
structure TestFamily (d : ℕ) where
  /-- The box radius of the `j`-th test. -/
  A : ℕ → ℕ
  /-- The `j`-th test function. -/
  f : ℕ → (Fin d → ℝ) → ℝ
  one_le : ∀ j, 1 ≤ A j
  cont : ∀ j, Continuous (f j)
  bdd : ∀ j, ∃ M, ∀ y, |f j y| ≤ M

namespace TestFamily

variable (T : TestFamily d)

/-- A sup bound of the `j`-th test. -/
noncomputable def bound (j : ℕ) : ℝ := (T.bdd j).choose

theorem abs_le_bound (j : ℕ) (y : Fin d → ℝ) : |T.f j y| ≤ T.bound j :=
  (T.bdd j).choose_spec y

theorem bound_nonneg (j : ℕ) : 0 ≤ T.bound j := (abs_nonneg _).trans (T.abs_le_bound j 0)

/-- The uniform `p`-th absolute moment bound of the `j`-th smeared field
(`latticeField_moment_le`). -/
noncomputable def momBound (j : ℕ) (p : ℝ) : ℝ :=
  2 * (Real.sqrt (8 * ((4 * (2 * T.A j) + 2 : ℕ) : ℝ) ^ d * ((2 * T.A j + 1 : ℕ) : ℝ) ^ d * p) *
    T.bound j) ^ p

theorem momBound_nonneg (j : ℕ) (p : ℝ) : 0 ≤ T.momBound j p := by
  unfold momBound
  have := T.bound_nonneg j
  positivity

end TestFamily

/-- The vector `(Φ_n^{A j}(f j)(ω))_j` of smeared rescaled fields. -/
noncomputable def latticeVec (T : TestFamily d) (n : ℕ) (ω : ConfigSpace (Site d)) : ℕ → ℝ :=
  fun j => latticeField d (T.A j) n (T.f j) ω

theorem continuous_latticeVec (T : TestFamily d) (n : ℕ) : Continuous (latticeVec T n) :=
  continuous_pi fun _ => continuous_latticeField _ _ _

theorem measurable_latticeVec (T : TestFamily d) (n : ℕ) : Measurable (latticeVec T n) :=
  (continuous_latticeVec T n).measurable

/-- **The lattice law** of the smeared fields at scale `n`, a probability measure on `ℕ → ℝ`. -/
noncomputable def latticeLaw (T : TestFamily d) (n : ℕ) : ProbabilityMeasure (ℕ → ℝ) :=
  (freeState d (Ising.betaC d) 0).map (latticeVec T n)

theorem latticeLaw_toMeasure (T : TestFamily d) (n : ℕ) :
    (latticeLaw T n : Measure (ℕ → ℝ)) = (critFree d).map (latticeVec T n) :=
  rfl

theorem integral_latticeLaw (T : TestFamily d) (n : ℕ) {g : (ℕ → ℝ) → ℝ} (hg : Continuous g) :
    ∫ x, g x ∂(latticeLaw T n : Measure (ℕ → ℝ)) = ∫ ω, g (latticeVec T n ω) ∂(critFree d) := by
  rw [latticeLaw_toMeasure, integral_map (measurable_latticeVec T n).aemeasurable
    hg.aestronglyMeasurable]

theorem integrable_latticeLaw (T : TestFamily d) (n : ℕ) {g : (ℕ → ℝ) → ℝ} (hg : Continuous g) :
    Integrable g (latticeLaw T n : Measure (ℕ → ℝ)) := by
  rw [latticeLaw_toMeasure, integrable_map_measure hg.aestronglyMeasurable
    (measurable_latticeVec T n).aemeasurable]
  exact freeState_integrable_of_continuous (hg.comp (continuous_latticeVec T n))

/-- The uniform absolute moment bound for the lattice laws, `n ≥ 2`. -/
theorem integral_abs_rpow_latticeLaw_le (T : TestFamily d) (hd : 2 < d) {n : ℕ} (hn : 2 ≤ n)
    (j : ℕ) {p : ℝ} (hp : 0 < p) :
    ∫ x, |x j| ^ p ∂(latticeLaw T n : Measure (ℕ → ℝ)) ≤ T.momBound j p := by
  rw [integral_latticeLaw T n ((continuous_apply j).abs.rpow_const fun _ => Or.inr hp.le)]
  exact latticeField_moment_le hd (T.A j) hn (T.abs_le_bound j) hp

/-! ## Tightness and the limit law -/

/-- **Tightness**: the lattice laws at scales `n ≥ 2` form a tight set. -/
theorem isTight_latticeLaw (T : TestFamily d) (hd : 2 < d) {S : Set (Measure (ℕ → ℝ))}
    (hS : ∀ μ ∈ S, ∃ n, 2 ≤ n ∧ μ = (latticeLaw T n : Measure (ℕ → ℝ))) :
    IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  set c : ℕ → ℝ := fun j => |T.momBound j 2| + 1 with hc
  set R : ℕ → ℝ := fun j => Real.sqrt (c j / δ j) with hR
  have hcpos : ∀ j, 0 < c j := fun j => by positivity
  have hRsq : ∀ j, R j ^ 2 = c j / δ j := fun j =>
    Real.sq_sqrt (div_nonneg (hcpos j).le (hδ j).le)
  have hRsqpos : ∀ j, 0 < R j ^ 2 := fun j => by
    rw [hRsq]; exact div_pos (hcpos j) (by exact_mod_cast hδ j)
  refine ⟨Set.univ.pi fun j => Metric.closedBall (0 : ℝ) (R j),
    isCompact_univ_pi fun _ => isCompact_closedBall _ _, ?_⟩
  rintro μ hμ
  obtain ⟨n, hn, rfl⟩ := hS μ hμ
  have hsub : (Set.univ.pi fun j => Metric.closedBall (0 : ℝ) (R j))ᶜ ⊆
      ⋃ j, {x : ℕ → ℝ | R j < |x j|} := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall,
      Real.dist_eq, sub_zero, not_forall, not_le] at hx
    simpa using hx
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans
    ((tsum_le_tsum fun j => ?_).trans hsum.le))
  -- Chebyshev for the `j`-th coordinate
  set ν : Measure (ℕ → ℝ) := (latticeLaw T n : Measure (ℕ → ℝ))
  have hint : Integrable (fun x : ℕ → ℝ => x j ^ 2) ν :=
    integrable_latticeLaw T n ((continuous_apply j).pow 2)
  have hcheb := mul_meas_ge_le_integral_of_nonneg (μ := ν)
    (Eventually.of_forall fun x => sq_nonneg (x j)) hint (R j ^ 2)
  have hmom : ∫ x, x j ^ 2 ∂ν ≤ T.momBound j 2 := by
    have := integral_abs_rpow_latticeLaw_le T hd hn j (p := 2) two_pos
    simpa [Real.rpow_two, sq_abs] using this
  have hreal : ν.real {x | R j ^ 2 ≤ x j ^ 2} ≤ δ j := by
    have h1 : R j ^ 2 * ν.real {x | R j ^ 2 ≤ x j ^ 2} ≤ c j :=
      hcheb.trans (hmom.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
    have h2 : ν.real {x | R j ^ 2 ≤ x j ^ 2} ≤ c j / R j ^ 2 := by
      rw [le_div_iff₀ (hRsqpos j)]; linarith
    have hcR : c j / R j ^ 2 = δ j := by rw [hRsq j, div_div_cancel₀ (hcpos j).ne']
    exact h2.trans hcR.le
  have hmono : {x : ℕ → ℝ | R j < |x j|} ⊆ {x | R j ^ 2 ≤ x j ^ 2} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [← sq_abs (x j)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hx.le 2
  calc ν {x | R j < |x j|} ≤ ν {x | R j ^ 2 ≤ x j ^ 2} := measure_mono hmono
    _ = ENNReal.ofReal (ν.real {x | R j ^ 2 ≤ x j ^ 2}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (δ j) := ENNReal.ofReal_le_ofReal hreal
    _ = δ j := ENNReal.ofReal_coe_nnreal

/-- Some subsequence of `isingSubseq` has weakly convergent lattice laws (Prokhorov). -/
theorem exists_tendsto_latticeLaw [MomentScales d] (T : TestFamily d) (hd : 2 < d) :
    ∃ μ : ProbabilityMeasure (ℕ → ℝ), ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun n => latticeLaw T (isingSubseq hd (ψ n + 2))) atTop (𝓝 μ) := by
  set x : ℕ → ProbabilityMeasure (ℕ → ℝ) := fun m => latticeLaw T (isingSubseq hd (m + 2))
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure (ℕ → ℝ)) : Measure (ℕ → ℝ)) | μ ∈ Set.range x} := by
    refine isTight_latticeLaw T hd ?_
    rintro μ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨isingSubseq hd (m + 2),
      le_trans (by omega : 2 ≤ m + 2) ((strictMono_isingSubseq hd).id_le (m + 2)), rfl⟩
  have hcomp := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨μ, -, ψ, hψ, hlim⟩ :=
    hcomp.tendsto_subseq (x := x) fun m => subset_closure ⟨m, rfl⟩
  exact ⟨μ, ψ, hψ, hlim⟩

/-- **The limit law** of the critical Ising field on the test family `T`. -/
noncomputable def isingLaw [MomentScales d]
    (T : TestFamily d) (hd : 2 < d) : ProbabilityMeasure (ℕ → ℝ) :=
  (exists_tendsto_latticeLaw T hd).choose

/-- The extraction index of the limit law inside `isingSubseq`. -/
noncomputable def lawIndex [MomentScales d] (T : TestFamily d) (hd : 2 < d) : ℕ → ℕ :=
  (exists_tendsto_latticeLaw T hd).choose_spec.choose

/-- The scales along which the lattice laws converge to `isingLaw`: a subsequence of
`isingSubseq`. -/
noncomputable def lawSubseq [MomentScales d] (T : TestFamily d) (hd : 2 < d) (n : ℕ) : ℕ :=
  isingSubseq hd (lawIndex T hd n + 2)

theorem strictMono_lawIndex [MomentScales d]
    (T : TestFamily d) (hd : 2 < d) : StrictMono (lawIndex T hd) :=
  (exists_tendsto_latticeLaw T hd).choose_spec.choose_spec.1

theorem tendsto_lawSubseq [MomentScales d] (T : TestFamily d) (hd : 2 < d) :
    Tendsto (fun n => latticeLaw T (lawSubseq T hd n)) atTop (𝓝 (isingLaw T hd)) :=
  (exists_tendsto_latticeLaw T hd).choose_spec.choose_spec.2

theorem strictMono_lawSubseq [MomentScales d]
    (T : TestFamily d) (hd : 2 < d) : StrictMono (lawSubseq T hd) :=
  (strictMono_isingSubseq hd).comp fun _ _ h => by
    have := strictMono_lawIndex T hd h; omega

theorem two_le_lawSubseq [MomentScales d]
    (T : TestFamily d) (hd : 2 < d) (n : ℕ) : 2 ≤ lawSubseq T hd n :=
  le_trans (by omega : 2 ≤ lawIndex T hd n + 2) ((strictMono_isingSubseq hd).id_le _)

theorem tendsto_lawSubseq_atTop [MomentScales d] (T : TestFamily d) (hd : 2 < d) :
    Tendsto (lawSubseq T hd) atTop atTop :=
  (strictMono_lawSubseq T hd).tendsto_atTop

/-! ## Moments of the limit law -/

/-- **Fatou for the limit law**: absolute moments of a coordinate obey the lattice bound. -/
theorem lintegral_abs_rpow_le [MomentScales d]
    (T : TestFamily d) (hd : 2 < d) (j : ℕ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, ENNReal.ofReal (|x j| ^ p) ∂(isingLaw T hd : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (T.momBound j p) := by
  have hcont : Continuous fun x : ℕ → ℝ => |x j| ^ p :=
    (continuous_apply j).abs.rpow_const fun _ => Or.inr hp.le
  refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μs := fun n => (latticeLaw T (lawSubseq T hd n) : Measure (ℕ → ℝ))) hcont
    (fun x => by positivity)
    fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto (tendsto_lawSubseq T hd) hG
    ).trans ?_
  refine liminf_le_of_frequently_le (Eventually.of_forall fun n => ?_).frequently
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_latticeLaw T _ hcont)
    (Eventually.of_forall fun x => by positivity)]
  exact ENNReal.ofReal_le_ofReal
    (integral_abs_rpow_latticeLaw_le T hd (two_le_lawSubseq T hd n) j hp)

/-- Every absolute moment of every coordinate is finite under the limit law. -/
theorem integrable_abs_rpow [MomentScales d]
    (T : TestFamily d) (hd : 2 < d) (j : ℕ) {p : ℝ} (hp : 0 < p) :
    Integrable (fun x : ℕ → ℝ => |x j| ^ p) (isingLaw T hd : Measure (ℕ → ℝ)) := by
  have hcont : Continuous fun x : ℕ → ℝ => |x j| ^ p :=
    (continuous_apply j).abs.rpow_const fun _ => Or.inr hp.le
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => by positivity)]
  exact (lintegral_abs_rpow_le T hd j hp).trans_lt ENNReal.ofReal_lt_top

theorem integral_abs_rpow_le [MomentScales d]
    (T : TestFamily d) (hd : 2 < d) (j : ℕ) {p : ℝ} (hp : 0 < p) :
    ∫ x, |x j| ^ p ∂(isingLaw T hd : Measure (ℕ → ℝ)) ≤ T.momBound j p := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by positivity)
    ((continuous_apply j).abs.rpow_const fun _ => Or.inr hp.le).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (T.momBound_nonneg j p) (lintegral_abs_rpow_le T hd j hp)

/-! ### Truncation -/

/-- Clipping to `[-|R|, |R|]`. -/
noncomputable def clip (R t : ℝ) : ℝ := max (-|R|) (min |R| t)

theorem continuous_clip (R : ℝ) : Continuous (clip R) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clip_of_abs_le {R t : ℝ} (h : |t| ≤ R) : clip R t = t := by
  unfold clip
  rw [abs_of_nonneg ((abs_nonneg t).trans h)]
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

theorem abs_clip_le_abs (R t : ℝ) : |clip R t| ≤ |t| := by
  unfold clip
  have hR := abs_nonneg R
  have ht := neg_abs_le t
  have ht' := le_abs_self t
  rw [abs_le]
  constructor
  · exact le_max_of_le_right (le_min (by linarith) ht)
  · exact max_le (by linarith) ((min_le_right _ _).trans ht')

theorem abs_clip_le (R t : ℝ) : |clip R t| ≤ |R| := by
  unfold clip
  have hR := abs_nonneg R
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

/-- `|∏ a_i| ≤ 1 + Σ |a_i|^k`. -/
theorem abs_prod_le {k : ℕ} (a : Fin k → ℝ) : |∏ i, a i| ≤ 1 + ∑ i, |a i| ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image univ (fun i => |a i|)
    ⟨⟨0, hk⟩, mem_univ _⟩
  rw [abs_prod]
  calc ∏ i, |a i| ≤ ∏ _i : Fin k, |a i0| :=
        prod_le_prod₀ (fun i _ => abs_nonneg _) fun i hi => hi0 i hi
    _ = |a i0| ^ k := by simp
    _ ≤ ∑ i, |a i| ^ k := single_le_sum (f := fun i => |a i| ^ k)
        (fun i _ => by positivity) (mem_univ i0)
    _ ≤ 1 + ∑ i, |a i| ^ k := le_add_of_nonneg_left zero_le_one

/-- **Truncation error of a monomial**: `|∏ a_i - ∏ clip_R a_i| ≤ (2/R) Σ |a_i|^{k+1}`. -/
theorem abs_prod_sub_prod_clip_le {k : ℕ} (a : Fin k → ℝ) {R : ℝ} (hR : 0 < R) :
    |∏ i, a i - ∏ i, clip R (a i)| ≤ 2 / R * ∑ i, |a i| ^ (k + 1) := by
  by_cases h : ∀ i, |a i| ≤ R
  · rw [prod_congr rfl fun i _ => clip_of_abs_le (h i), sub_self, abs_zero]
    positivity
  push Not at h
  obtain ⟨i1, hi1⟩ := h
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image univ (fun i => |a i|) ⟨i1, mem_univ _⟩
  set m := |a i0|
  have hmR : R < m := hi1.trans_le (hi0 i1 (mem_univ _))
  have hm0 : 0 ≤ m := abs_nonneg _
  have hprod : ∏ i, |a i| ≤ m ^ k := by
    calc ∏ i, |a i| ≤ ∏ _i : Fin k, m :=
          prod_le_prod₀ (fun i _ => abs_nonneg _) fun i hi => hi0 i hi
      _ = m ^ k := by simp
  have hprod' : ∏ i, |clip R (a i)| ≤ m ^ k :=
    (prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => abs_clip_le_abs R (a i)).trans hprod
  have hmk : m ^ k ≤ m ^ (k + 1) / R := by
    rw [le_div_iff₀ hR, pow_succ]
    exact mul_le_mul_of_nonneg_left hmR.le (by positivity)
  have hsum : m ^ (k + 1) ≤ ∑ i, |a i| ^ (k + 1) :=
    single_le_sum (f := fun i => |a i| ^ (k + 1)) (fun i _ => by positivity) (mem_univ i0)
  calc |∏ i, a i - ∏ i, clip R (a i)| ≤ |∏ i, a i| + |∏ i, clip R (a i)| := abs_sub _ _
    _ = ∏ i, |a i| + ∏ i, |clip R (a i)| := by rw [abs_prod, abs_prod]
    _ ≤ 2 * (m ^ (k + 1) / R) := by linarith
    _ ≤ 2 / R * ∑ i, |a i| ^ (k + 1) := by
        rw [mul_div_assoc', div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by linarith) hR.le

/-- Weak convergence plus a uniform truncation bound gives convergence of the integrals of an
unbounded continuous function. -/
theorem tendsto_integral_of_truncation {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] {μs : ℕ → ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω}
    (hμ : Tendsto μs atTop (𝓝 μ)) {g h : Ω → ℝ} (gR : ℝ → Ω →ᵇ ℝ)
    (hbound : ∀ R, 0 < R → ∀ x, |g x - gR R x| ≤ h x / R)
    (hgi : ∀ n, Integrable g (μs n : Measure Ω)) (hgμ : Integrable g (μ : Measure Ω))
    (hhi : ∀ n, Integrable h (μs n : Measure Ω)) (hhμ : Integrable h (μ : Measure Ω)) {C : ℝ}
    (hC : ∀ n, ∫ x, h x ∂(μs n : Measure Ω) ≤ C) (hCμ : ∫ x, h x ∂(μ : Measure Ω) ≤ C) :
    Tendsto (fun n => ∫ x, g x ∂(μs n : Measure Ω)) atTop (𝓝 (∫ x, g x ∂(μ : Measure Ω))) := by
  have key : ∀ (ν : Measure Ω) [IsFiniteMeasure ν], Integrable g ν → Integrable h ν →
      ∫ x, h x ∂ν ≤ C → ∀ R, 0 < R → |∫ x, g x ∂ν - ∫ x, gR R x ∂ν| ≤ (|C| + 1) / R := by
    intro ν _ hg hh hCν R hR
    have hgR : Integrable (gR R) ν := (gR R).integrable ν
    rw [← integral_sub hg hgR]
    calc |∫ x, (g x - gR R x) ∂ν| ≤ ∫ x, |g x - gR R x| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ x, h x / R ∂ν :=
          integral_mono (hg.sub hgR).abs (hh.div_const R) fun x => hbound R hR x
      _ = (∫ x, h x ∂ν) / R := integral_div R _
      _ ≤ (|C| + 1) / R :=
          div_le_div_of_nonneg_right (hCν.trans ((le_abs_self C).trans (by linarith))) hR.le
  rw [Metric.tendsto_atTop]
  intro ε hε
  set R := 3 * (|C| + 1) / ε with hRdef
  have hR : 0 < R := by positivity
  have hRε : (|C| + 1) / R = ε / 3 := by
    rw [hRdef]; field_simp
  have hw := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ (gR R)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hw (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := key _ (hgi n) (hhi n) (hC n) R hR
  have h2 := key _ hgμ hhμ hCμ R hR
  have h3 := hN n hn
  rw [Real.dist_eq] at h3 ⊢
  rw [hRε] at h1 h2
  rw [abs_sub_comm] at h2
  have t1 := abs_sub_le (∫ x, g x ∂(μs n : Measure Ω)) (∫ x, gR R x ∂(μs n : Measure Ω))
    (∫ x, gR R x ∂(μ : Measure Ω))
  have t2 := abs_sub_le (∫ x, g x ∂(μs n : Measure Ω)) (∫ x, gR R x ∂(μ : Measure Ω))
    (∫ x, g x ∂(μ : Measure Ω))
  linarith

/-- The clipped monomial as a bounded continuous function. -/
noncomputable def clipMono {k : ℕ} (j : Fin k → ℕ) (R : ℝ) : (ℕ → ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => ∏ i, clip R (x (j i)))
    (continuous_finsetProd _ fun i _ => (continuous_clip R).comp (continuous_apply (j i)))
    (|R| ^ k) fun x => by
      rw [Real.norm_eq_abs, abs_prod]
      calc ∏ i, |clip R (x (j i))| ≤ ∏ _i : Fin k, |R| :=
            prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => abs_clip_le R _
        _ = |R| ^ k := by simp

theorem clipMono_apply {k : ℕ} (j : Fin k → ℕ) (R : ℝ) (x : ℕ → ℝ) :
    clipMono j R x = ∏ i, clip R (x (j i)) := rfl

theorem abs_pow_le_one_add (t : ℝ) (k : ℕ) : |t| ^ k ≤ 1 + |t| ^ (k + 1) := by
  rcases le_total |t| 1 with h | h
  · exact (pow_le_one₀ (abs_nonneg t) h).trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_right₀ h (Nat.le_succ k)).trans (le_add_of_nonneg_left zero_le_one)

/-- Every monomial in the coordinates is integrable under the limit law. -/
theorem integrable_prod_eval [MomentScales d]
    (T : TestFamily d) (hd : 2 < d) {k : ℕ} (j : Fin k → ℕ) :
    Integrable (fun x : ℕ → ℝ => ∏ i, x (j i)) (isingLaw T hd : Measure (ℕ → ℝ)) := by
  have hp : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  refine Integrable.mono'
    (g := fun x : ℕ → ℝ => 1 + ∑ i, (1 + |x (j i)| ^ ((k + 1 : ℕ) : ℝ)))
    ((integrable_const (1 : ℝ)).add (integrable_finsetSum univ fun i _ =>
      (integrable_const (1 : ℝ)).add (integrable_abs_rpow T hd (j i) hp)))
    (continuous_finsetProd _ fun i _ => continuous_apply (j i)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_prod_le fun i => x (j i)).trans (add_le_add_right (sum_le_sum fun i _ => ?_) _)
  rw [Real.rpow_natCast]
  exact abs_pow_le_one_add _ _

/-- **The mixed moments of the limit law are the limit moments** `isingMoment` of the stack. -/
theorem integral_prod_eval [MomentScales d]
    (T : TestFamily d) (hd : 2 < d) {k : ℕ} (j : Fin k → ℕ) :
    ∫ x, ∏ i, x (j i) ∂(isingLaw T hd : Measure (ℕ → ℝ)) =
      isingMoment hd k (fun i => T.A (j i)) (fun i => T.f (j i)) := by
  have hg : Continuous fun x : ℕ → ℝ => ∏ i, x (j i) :=
    continuous_finsetProd _ fun i _ => continuous_apply (j i)
  set p : ℝ := ((k + 1 : ℕ) : ℝ) with hpdef
  have hp : 0 < p := by positivity
  have hcoord : ∀ i, Continuous fun x : ℕ → ℝ => |x (j i)| ^ p := fun i =>
    (continuous_apply (j i)).abs.rpow_const fun _ => Or.inr hp.le
  set h : (ℕ → ℝ) → ℝ := fun x => 2 * ∑ i, |x (j i)| ^ p with hhdef
  have hh : Continuous h := continuous_const.mul (continuous_finsetSum _ fun i _ => hcoord i)
  set C : ℝ := 2 * ∑ i, T.momBound (j i) p
  have hbound : ∀ R, 0 < R → ∀ x, |(∏ i, x (j i)) - clipMono j R x| ≤ h x / R := by
    intro R hR x
    rw [clipMono_apply]
    have := abs_prod_sub_prod_clip_le (fun i => x (j i)) hR
    simp only [hhdef, hpdef, Real.rpow_natCast]
    calc _ ≤ 2 / R * ∑ i, |x (j i)| ^ (k + 1) := this
      _ = (2 * ∑ i, |x (j i)| ^ (k + 1)) / R := by ring
  have hintμ : Integrable h (isingLaw T hd : Measure (ℕ → ℝ)) :=
    (integrable_finsetSum _ fun i _ => integrable_abs_rpow T hd (j i) hp).const_mul 2
  have hCμ : ∫ x, h x ∂(isingLaw T hd : Measure (ℕ → ℝ)) ≤ C := by
    simp only [hhdef, C]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_abs_rpow T hd (j i) hp]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => integral_abs_rpow_le T hd (j i) hp)
      zero_le_two
  have hCn : ∀ n, ∫ x, h x ∂(latticeLaw T (lawSubseq T hd n) : Measure (ℕ → ℝ)) ≤ C := by
    intro n
    simp only [hhdef, C]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_latticeLaw T _ (hcoord i)]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
      integral_abs_rpow_latticeLaw_le T hd (two_le_lawSubseq T hd n) (j i) hp) zero_le_two
  have hlim := tendsto_integral_of_truncation (tendsto_lawSubseq T hd) (clipMono j) hbound
    (fun n => integrable_latticeLaw T _ hg) (integrable_prod_eval T hd j)
    (fun n => integrable_latticeLaw T _ hh) hintμ hCn hCμ
  have hidx : Tendsto (fun n => lawIndex T hd n + 2) atTop atTop :=
    (tendsto_add_atTop_nat 2).comp (strictMono_lawIndex T hd).tendsto_atTop
  have hmom := (tendsto_isingMoment hd (k := k) (A := fun i => T.A (j i))
    (f := fun i => T.f (j i)) (fun i => T.cont (j i)) fun i => T.one_le (j i)).comp hidx
  refine tendsto_nhds_unique hlim (hmom.congr fun n => ?_)
  simp only [Function.comp_apply]
  rw [integral_latticeLaw T _ hg]
  rfl

/-! ## Exact lattice properties pass to the limit law -/

/-- A closed set carrying every lattice law (`n ≥ 2`) carries the limit law. -/
theorem ae_mem_of_isClosed [MomentScales d]
    (T : TestFamily d) (hd : 2 < d) {F : Set (ℕ → ℝ)} (hF : IsClosed F)
    (h : ∀ n, 2 ≤ n → ∀ ω, latticeVec T n ω ∈ F) :
    ∀ᵐ x ∂(isingLaw T hd : Measure (ℕ → ℝ)), x ∈ F := by
  have hone : ∀ n, (latticeLaw T (lawSubseq T hd n) : Measure (ℕ → ℝ)) F = 1 := by
    intro n
    rw [latticeLaw_toMeasure, Measure.map_apply (measurable_latticeVec T _) hF.measurableSet]
    have : latticeVec T (lawSubseq T hd n) ⁻¹' F = Set.univ :=
      Set.eq_univ_of_forall fun ω => h _ (two_le_lawSubseq T hd n) ω
    rw [this, measure_univ]
  have hle := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (tendsto_lawSubseq T hd) hF
  simp only [hone, limsup_const] at hle
  have hF1 : (isingLaw T hd : Measure (ℕ → ℝ)) F = 1 := le_antisymm prob_le_one hle
  rw [ae_iff]
  have hc := prob_compl_eq_zero_iff (μ := (isingLaw T hd : Measure (ℕ → ℝ))) hF.measurableSet
  exact hc.2 hF1

/-- **The limit field is linear a.e.**: if `f j = f j₁ + c f j₂` on a common box, then
`x j = x j₁ + c x j₂` almost surely under the limit law. -/
theorem ae_eval_eq_add [MomentScales d] (T : TestFamily d) (hd : 2 < d) {j j₁ j₂ : ℕ} {c : ℝ}
    (hA₁ : T.A j₁ = T.A j) (hA₂ : T.A j₂ = T.A j) (hf : T.f j = T.f j₁ + c • T.f j₂) :
    ∀ᵐ x ∂(isingLaw T hd : Measure (ℕ → ℝ)), x j = x j₁ + c * x j₂ := by
  refine ae_mem_of_isClosed T hd (F := {x | x j = x j₁ + c * x j₂})
    (isClosed_eq (continuous_apply j)
      ((continuous_apply j₁).add (continuous_const.mul (continuous_apply j₂)))) ?_
  intro n _ ω
  simp only [Set.mem_ofPred_eq, latticeVec, hA₁, hA₂, hf, latticeField_add, latticeField_smul]

/-- **Exact lattice symmetries pass to the limit law**: a continuous map of `ℕ → ℝ` preserving
every lattice law (`n ≥ 2`) preserves the limit law. -/
theorem isingLaw_map_eq [MomentScales d] (T : TestFamily d) (hd : 2 < d) {Θ : (ℕ → ℝ) → (ℕ → ℝ)}
    (hΘ : Continuous Θ) (h : ∀ n, 2 ≤ n → (latticeLaw T n).map Θ = latticeLaw T n) :
    (isingLaw T hd).map Θ = isingLaw T hd := by
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_lawSubseq T hd) hΘ
  refine tendsto_nhds_unique (hlim.congr fun n => ?_) (tendsto_lawSubseq T hd)
  exact h _ (two_le_lawSubseq T hd n)

theorem measurePreserving_of_latticeLaw [MomentScales d] (T : TestFamily d) (hd : 2 < d)
    {Θ : (ℕ → ℝ) → (ℕ → ℝ)} (hΘ : Continuous Θ)
    (h : ∀ n, 2 ≤ n → (latticeLaw T n).map Θ = latticeLaw T n) :
    MeasurePreserving Θ (isingLaw T hd : Measure (ℕ → ℝ)) (isingLaw T hd : Measure (ℕ → ℝ)) := by
  refine ⟨hΘ.measurable, ?_⟩
  have := congrArg (fun ν : ProbabilityMeasure (ℕ → ℝ) => (ν : Measure (ℕ → ℝ)))
    (isingLaw_map_eq T hd hΘ h)
  simpa using this

end StatMech.Ising.Scaling.Law
