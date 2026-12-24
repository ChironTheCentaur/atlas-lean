/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LatticeDefect
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Measures on Configurations Determined by Product Tests

Let `E = ℝ^d` and let `μ`, `ν` be measures on `E^ι` that are finite on compact sets.

* `eq_of_prodTest`: if `μ` and `ν` agree on all products of nonnegative continuous compactly
  supported tests, then `μ = ν`;
* `restrict_inj_eq_of_sepTest`: if they agree on such products with supports at positive distance,
  they agree on the configurations of distinct points;
* `eq_of_inj_of_diag`: two measures that agree there and on each diagonal `{z i = z j}` are equal.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Contact

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- A nonnegative continuous compactly supported test. -/
structure IsBump (f : (Fin d → ℝ) → ℝ) : Prop where
  cont : Continuous f
  supp : HasCompactSupport f
  nonneg : ∀ y, 0 ≤ f y

/-- A product of compactly supported functions of the points is compactly supported. -/
lemma hasCompactSupport_prod {f : ι → (Fin d → ℝ) → ℝ} (hf : ∀ c, HasCompactSupport (f c)) :
    HasCompactSupport fun z : ι → Fin d → ℝ => ∏ c, f c (z c) := by
  refine HasCompactSupport.intro (isCompact_univ_pi fun c => (hf c).isCompact) fun z hz => ?_
  simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hz
  obtain ⟨c, hc⟩ := hz
  exact Finset.prod_eq_zero (Finset.mem_univ c) (image_eq_zero_of_notMem_tsupport hc)

lemma continuous_prodTest {f : ι → (Fin d → ℝ) → ℝ} (hf : ∀ c, Continuous (f c)) :
    Continuous fun z : ι → Fin d → ℝ => ∏ c, f c (z c) :=
  continuous_finsetProd _ fun c _ => (hf c).comp (continuous_apply c)

lemma integrable_prodTest (μ : Measure (ι → Fin d → ℝ)) [IsFiniteMeasureOnCompacts μ]
    {f : ι → (Fin d → ℝ) → ℝ} (hf : ∀ c, IsBump (f c)) :
    Integrable (fun z => ∏ c, f c (z c)) μ :=
  (continuous_prodTest fun c => (hf c).cont).integrable_of_hasCompactSupport
    (hasCompactSupport_prod fun c => (hf c).supp)

/-- Bounded continuous product tests determine a finite measure on configurations. -/
lemma ext_of_lintegral_prod {μ ν : Measure (ι → Fin d → ℝ)} [IsFiniteMeasure μ]
    (h : ∀ f : ι → (Fin d → ℝ) →ᵇ ℝ≥0, ∫⁻ z, ∏ c, (f c (z c) : ℝ≥0∞) ∂μ =
      ∫⁻ z, ∏ c, (f c (z c) : ℝ≥0∞) ∂ν) : μ = ν := by
  let i : (ι → Fin d → ℝ) → (ι → Fin d → ℝ) × (Empty → ℝ) := fun z => (z, fun e => e.elim)
  have hi : Measurable i := measurable_id.prodMk measurable_const
  have key : μ.map i = ν.map i := by
    refine Measure.ext_of_lintegral_prod_mul_prod_boundedContinuousFunction fun f g => ?_
    have hm : Measurable fun p : (ι → Fin d → ℝ) × (Empty → ℝ) =>
        ((∏ c, f c (p.1 c) : ℝ≥0) : ℝ≥0∞) * ((∏ j, g j (p.2 j) : ℝ≥0) : ℝ≥0∞) := by
      refine Measurable.mul (Finset.measurable_fun_prod _ fun c _ => ?_).coe_nnreal_ennreal
        (Finset.measurable_fun_prod _ fun c _ => c.elim).coe_nnreal_ennreal
      exact (f c).continuous.measurable.comp ((measurable_pi_apply c).comp measurable_fst)
    rw [lintegral_map hm hi, lintegral_map hm hi]
    simpa [i] using h f
  have h2 := congrArg (Measure.map Prod.fst) key
  rwa [Measure.map_map measurable_fst hi, Measure.map_map measurable_fst hi,
    show Prod.fst ∘ i = id from rfl, Measure.map_id, Measure.map_id] at h2

/-- **Localization.** If `μ` and `ν` agree on the products `∏ f_c h_c` with `f_c ≥ 0` bounded
continuous and `h_c` fixed bumps, they agree on every set where all `h_c = 1`. -/
theorem restrict_eq_of_prodTest {μ ν : Measure (ι → Fin d → ℝ)} [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν] {h : ι → (Fin d → ℝ) → ℝ} (hh : ∀ c, IsBump (h c))
    (H : ∀ g : ι → (Fin d → ℝ) → ℝ, (∀ c, IsBump (g c)) → (∀ c y, h c y = 0 → g c y = 0) →
      ∫ z, ∏ c, g c (z c) ∂μ = ∫ z, ∏ c, g c (z c) ∂ν)
    {V : Set (ι → Fin d → ℝ)} (hV : MeasurableSet V) (hV1 : ∀ z ∈ V, ∀ c, h c (z c) = 1) :
    μ.restrict V = ν.restrict V := by
  set w : (ι → Fin d → ℝ) → ℝ≥0∞ := fun z => ENNReal.ofReal (∏ c, h c (z c)) with hw
  have hwm : Measurable w :=
    (continuous_prodTest fun c => (hh c).cont).measurable.ennreal_ofReal
  have hfin : ∀ ρ : Measure (ι → Fin d → ℝ), [IsFiniteMeasureOnCompacts ρ] →
      IsFiniteMeasure (ρ.withDensity w) := fun ρ _ =>
    isFiniteMeasure_withDensity_ofReal (integrable_prodTest ρ hh).2
  have hval : ∀ ρ : Measure (ι → Fin d → ℝ), [IsFiniteMeasureOnCompacts ρ] →
      ∀ f : ι → (Fin d → ℝ) →ᵇ ℝ≥0, ∫⁻ z, ∏ c, (f c (z c) : ℝ≥0∞) ∂(ρ.withDensity w) =
        ENNReal.ofReal (∫ z, ∏ c, ((f c (z c) : ℝ) * h c (z c)) ∂ρ) := by
    intro ρ _ f
    have hb : ∀ c, IsBump fun y => (f c y : ℝ) * h c y := fun c =>
      ⟨(NNReal.continuous_coe.comp (f c).continuous).mul (hh c).cont, (hh c).supp.mul_left,
        fun y => mul_nonneg (f c y).2 ((hh c).nonneg y)⟩
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_prodTest ρ hb)
      (Eventually.of_forall fun z => Finset.prod_nonneg fun c _ => (hb c).nonneg _),
      lintegral_withDensity_eq_lintegral_mul _ hwm]
    · refine lintegral_congr fun z => ?_
      simp only [Pi.mul_apply, hw]
      have h0 : 0 ≤ ∏ c, (f c (z c) : ℝ) := Finset.prod_nonneg fun c _ => (f c _).2
      have h1 : ENNReal.ofReal (∏ c, (f c (z c) : ℝ)) = ∏ c, (f c (z c) : ℝ≥0∞) := by
        rw [← NNReal.coe_prod, ENNReal.ofReal_coe_nnreal]; push_cast; rfl
      rw [Finset.prod_mul_distrib, ENNReal.ofReal_mul h0, h1, mul_comm]
    · exact Finset.measurable_fun_prod _ fun c _ =>
        ((f c).continuous.measurable.comp (measurable_pi_apply c)).coe_nnreal_ennreal
  have hE : μ.withDensity w = ν.withDensity w := by
    have := hfin μ
    refine ext_of_lintegral_prod fun f => ?_
    rw [hval μ f, hval ν f, H (fun c y => (f c y : ℝ) * h c y) (fun c =>
      ⟨(NNReal.continuous_coe.comp (f c).continuous).mul (hh c).cont, (hh c).supp.mul_left,
        fun y => mul_nonneg (f c y).2 ((hh c).nonneg y)⟩) fun c y h0 => by simp [h0]]
  have hone : ∀ ρ : Measure (ι → Fin d → ℝ), (ρ.withDensity w).restrict V = ρ.restrict V := by
    intro ρ
    rw [restrict_withDensity hV]
    have : w =ᵐ[ρ.restrict V] 1 := by
      filter_upwards [ae_restrict_mem hV] with z hz
      simp [hw, hV1 z hz]
    rw [withDensity_congr_ae this, withDensity_one]
  rw [← hone μ, ← hone ν, hE]

/-! ## Tents -/

/-- `1` within distance `ρ` of `q`, `0` beyond `2 ρ`. -/
noncomputable def tent (q : Fin d → ℝ) (ρ : ℝ) (y : Fin d → ℝ) : ℝ :=
  max 0 (min 1 (2 - dist y q / ρ))

lemma tent_eq_one {q : Fin d → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {y : Fin d → ℝ} (hy : dist y q ≤ ρ) :
    tent q ρ y = 1 := by
  have : dist y q / ρ ≤ 1 := (div_le_one hρ).mpr hy
  unfold tent
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

lemma dist_le_of_tent_ne_zero {q : Fin d → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {y : Fin d → ℝ}
    (hy : tent q ρ y ≠ 0) : dist y q ≤ 2 * ρ := by
  by_contra h
  push Not at h
  have : 2 < dist y q / ρ := (lt_div_iff₀ hρ).mpr h
  exact hy (max_eq_left ((min_le_right _ _).trans (by linarith)))

lemma isBump_tent (q : Fin d → ℝ) {ρ : ℝ} (hρ : 0 < ρ) : IsBump (tent q ρ) where
  cont := by unfold tent; fun_prop
  supp := HasCompactSupport.intro (isCompact_closedBall q (2 * ρ)) fun y hy => by
    by_contra h
    exact hy (Metric.mem_closedBall.mpr (dist_le_of_tent_ne_zero hρ h))
  nonneg y := le_max_left _ _

/-! ## Product tests determine the measure -/

/-- **Product tests determine a measure that is finite on compact sets.** -/
theorem eq_of_prodTest {μ ν : Measure (ι → Fin d → ℝ)} [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν]
    (H : ∀ g : ι → (Fin d → ℝ) → ℝ, (∀ c, IsBump (g c)) →
      ∫ z, ∏ c, g c (z c) ∂μ = ∫ z, ∏ c, g c (z c) ∂ν) : μ = ν := by
  let V : ℕ → Set (ι → Fin d → ℝ) := fun m => univ.pi fun _ => Metric.closedBall 0 (m + 1)
  have hU : ⋃ m, V m = univ := by
    refine eq_univ_of_forall fun z => mem_iUnion.mpr ?_
    obtain ⟨m, hm⟩ := exists_nat_ge (∑ c, dist (z c) 0)
    refine ⟨m, fun c _ => Metric.mem_closedBall.mpr ?_⟩
    have := Finset.single_le_sum (f := fun c => dist (z c) 0) (fun _ _ => dist_nonneg)
      (Finset.mem_univ c)
    linarith
  have h := (Measure.restrict_iUnion_congr (μ := μ) (ν := ν) (s := V)).mpr fun m =>
    restrict_eq_of_prodTest (h := fun _ => tent 0 (m + 1))
      (fun _ => isBump_tent _ (by positivity)) (fun g hg _ => H g hg)
      (MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet)
      fun z hz c => tent_eq_one (by positivity) (hz c (mem_univ c))
  rwa [hU, Measure.restrict_univ, Measure.restrict_univ] at h

/-- **Separated product tests determine the measure on distinct points.** -/
theorem restrict_inj_eq_of_sepTest {μ ν : Measure (ι → Fin d → ℝ)} [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν]
    (H : ∀ g : ι → (Fin d → ℝ) → ℝ, (∀ c, IsBump (g c)) →
      (∃ δ > 0, ∀ c c', c ≠ c' → ∀ y y', g c y ≠ 0 → g c' y' ≠ 0 → δ ≤ dist y y') →
      ∫ z, ∏ c, g c (z c) ∂μ = ∫ z, ∏ c, g c (z c) ∂ν) :
    μ.restrict {z | Function.Injective z} = ν.restrict {z | Function.Injective z} := by
  classical
  let q : (ι → ℕ) → ι → Fin d → ℝ := fun a c => TopologicalSpace.denseSeq (Fin d → ℝ) (a c)
  let good : Set (ℕ × (ι → ℕ)) :=
    {p | ∀ c c', c ≠ c' → 5 * (1 / ((p.1 : ℝ) + 1)) ≤ dist (q p.2 c) (q p.2 c')}
  let V : good → Set (ι → Fin d → ℝ) := fun p =>
    univ.pi fun c => Metric.closedBall (q p.1.2 c) (1 / ((p.1.1 : ℝ) + 1))
  have hpos : ∀ m : ℕ, (0 : ℝ) < 1 / ((m : ℝ) + 1) := fun m => by positivity
  have hU : {z : ι → Fin d → ℝ | Function.Injective z} = ⋃ p, V p := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hz
      have hδ : ∃ δ > 0, ∀ c c', c ≠ c' → δ ≤ dist (z c) (z c') := by
        have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ c c', c ≠ c' → δ ≤ dist (z c) (z c') := by
          refine eventually_all.mpr fun c => eventually_all.mpr fun c' => ?_
          by_cases hcc : c = c'
          · exact Eventually.of_forall fun _ h => absurd hcc h
          · filter_upwards [Ioo_mem_nhdsGT (dist_pos.mpr (hz.ne hcc))] with δ hδ _ using hδ.2.le
        obtain ⟨δ, h1, h2⟩ := (hev.and self_mem_nhdsWithin).exists
        exact ⟨δ, h2, h1⟩
      obtain ⟨δ, hδ0, hδ⟩ := hδ
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ / 7 by positivity)
      have hq : ∀ c, ∃ a, dist (z c) (TopologicalSpace.denseSeq (Fin d → ℝ) a) <
          1 / ((m : ℝ) + 1) := fun c =>
        (TopologicalSpace.denseRange_denseSeq (Fin d → ℝ)).exists_dist_lt (z c) (hpos m)
      choose a ha using hq
      refine ⟨⟨(m, a), fun c c' hcc => ?_⟩, fun c _ => Metric.mem_closedBall.mpr (ha c).le⟩
      have h1 := hδ c c' hcc
      have h2 := dist_triangle4 (z c) (q a c) (q a c') (z c')
      have h3 : dist (q a c') (z c') < 1 / ((m : ℝ) + 1) := by rw [dist_comm]; exact ha c'
      have h4 : dist (z c) (q a c) < 1 / ((m : ℝ) + 1) := ha c
      simp only; linarith
    · rintro ⟨p, hp⟩ c c' hcc
      by_contra hne
      have h1 := p.2 c c' hne
      have h2 := Metric.mem_closedBall.mp (hp c (mem_univ c))
      have h3 := Metric.mem_closedBall.mp (hp c' (mem_univ c'))
      rw [← hcc] at h3
      have h4 := dist_triangle_left (q p.1.2 c) (q p.1.2 c') (z c)
      have := hpos p.1.1
      linarith
  rw [hU]
  refine Measure.restrict_iUnion_congr.mpr fun p => ?_
  refine restrict_eq_of_prodTest (h := fun c => tent (q p.1.2 c) (1 / ((p.1.1 : ℝ) + 1)))
    (fun c => isBump_tent _ (hpos _)) (fun g hg hgh => H g hg ⟨_, hpos p.1.1, ?_⟩)
    (MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet)
    fun z hz c => tent_eq_one (hpos _) (hz c (mem_univ c))
  intro c c' hcc y y' hy hy'
  have h1 := dist_le_of_tent_ne_zero (hpos _) fun h => hy (hgh c y h)
  have h2 := dist_le_of_tent_ne_zero (hpos _) fun h => hy' (hgh c' y' h)
  have h3 := p.2 c c' hcc
  have h4 := dist_triangle4 (q p.1.2 c) y y' (q p.1.2 c')
  rw [dist_comm] at h1
  linarith

omit [Fintype ι] in
lemma measurableSet_diag [Countable ι] (i j : ι) :
    MeasurableSet {z : ι → Fin d → ℝ | z i = z j} :=
  measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)

omit [Fintype ι] in
/-- Agreement on distinct points and on every diagonal gives equality. -/
theorem eq_of_inj_of_diag [Finite ι] {μ ν : Measure (ι → Fin d → ℝ)}
    (h0 : μ.restrict {z | Function.Injective z} = ν.restrict {z | Function.Injective z})
    (h1 : ∀ i j, i ≠ j → μ.restrict {z | z i = z j} = ν.restrict {z | z i = z j}) : μ = ν := by
  let s : Option {p : ι × ι // p.1 ≠ p.2} → Set (ι → Fin d → ℝ) := fun o =>
    o.elim {z | Function.Injective z} fun p => {z | z p.1.1 = z p.1.2}
  have hU : ⋃ o, s o = univ := by
    refine eq_univ_of_forall fun z => mem_iUnion.mpr ?_
    by_cases hz : Function.Injective z
    · exact ⟨none, hz⟩
    · simp only [Function.Injective, not_forall] at hz
      obtain ⟨i, j, hij, hne⟩ := hz
      exact ⟨some ⟨(i, j), hne⟩, hij⟩
  have h := (Measure.restrict_iUnion_congr (μ := μ) (ν := ν) (s := s)).mpr fun o => by
    rcases o with _ | p
    · exact h0
    · exact h1 _ _ p.2
  rwa [hU, Measure.restrict_univ, Measure.restrict_univ] at h

end StatMech.Ising.Scaling.Contact
