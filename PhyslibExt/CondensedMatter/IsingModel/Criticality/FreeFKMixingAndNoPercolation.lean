/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.CoarseBurtonKeane
public import PhyslibExt.StatisticalMechanics.RandomCluster.FreeTranslationInvariance
public import PhyslibExt.StatisticalMechanics.RandomCluster.FKDisjointBoxDomainMarkov
public import PhyslibExt.StatisticalMechanics.RandomCluster.InfiniteVolumeFKG
public import PhyslibExt.StatisticalMechanics.RandomCluster.InfiniteFiniteEnergy
public import PhyslibExt.StatisticalMechanics.RandomCluster.ErgodicOfUpperDecay
public import PhyslibExt.StatisticalMechanics.RandomCluster.BoxConnectionInfiniteConnection
public import PhyslibExt.StatisticalMechanics.RandomCluster.EsCorrelations
public import PhyslibExt.CondensedMatter.IsingModel.Infrared.CriticalFreeAxisDecay
public import PhyslibExt.CondensedMatter.IsingModel.PlusStateErgodic
public import PhyslibExt.CondensedMatter.IsingModel.FKRepresentation.PcUpperAllDimensions

/-!
# Strong mixing and absence of critical percolation for the free `q = 2` FK measure

This module proves:
1. Strong mixing along `cofinite` (hence ergodicity for `d ≥ 1`) of the free `q = 2`
   infinite-volume random-cluster measure `freeInfiniteVolume` via decreasing multi-closed events,
   domain Markov domination (`bdp_condBcProb_innerRestrict_ge`), and FKG (`ivp_iv_fkg`).
2. Almost-sure uniqueness of the infinite cluster (`atLeastTwoInfinite = 0`) for
   `freeInfiniteVolume` via `CoarseBurtonKeane.burton_keane_of_ergodic_merge`.
3. Absence of critical percolation for `freeInfiniteVolume` at `p_c(d) = 1 - exp(-2 β_c(d))` in
   every dimension `d ≥ 3` (`freeInfiniteVolume_percolation_eq_zero_at_betaC`), combining
   `CriticalFreeAxisDecay.freeTwoPoint_axis_tendsto_zero_at_betaC` with the Edwards–Sokal
   domination `ϕ^{free}(x ↔ y) ≤ ⟨σ_x σ_y⟩^{free}`.
4. Multipoint Edwards–Sokal representation `⟨σ_A⟩^{free} = ϕ^{free}(AllClustersEven A)` whenever
   `ϕ^{free}(0 ↔ ∞) = 0`, together with strong mixing along `cofinite` of finite spin-product
   correlations under both `freeState d (Ising.betaC d) 0` (`d ≥ 3`) and `plusState d β h`
   (`d ≥ 1`, `β, h ≥ 0`).

## References

- M. Aizenman, H. Duminil-Copin, and V. Sidoravicius, *Random currents and continuity of Ising
  model's spontaneous magnetization*, Comm. Math. Phys. 334 (2015), 719–742.
- G. Grimmett, *The Random-Cluster Model*, Springer (2006), Chapters 1 and 4.
-/

@[expose] public section

open MeasureTheory Filter Topology Set SimpleGraph Finset
open StatMech.ConfigSpace StatMech.Lattice StatMech.Percolation
open scoped BigOperators ENNReal symmDiff

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace StatMech.Ising.Criticality

open StatMech.FK StatMech.Ising StatMech.IsingFK StatMech.Ising.Infrared

/-! ## A. Multi-closed events, flip involution, and FKG for decreasing events -/

section FlipAndClosed

variable {E G : Type*} [Group G] [MulAction G E]

/-- The decreasing event that every coordinate in `T` is closed (`false`). -/
def multiClosed (T : Finset E) : Set (ConfigSpace E) :=
  {ω | ∀ e ∈ T, ω e = false}

/-- Coordinatewise Boolean negation on configuration space. -/
def flipConfig (ω : ConfigSpace E) : ConfigSpace E :=
  fun e => !(ω e)

lemma flipConfig_involutive : Function.Involutive (flipConfig (E := E)) := by
  intro ω; funext e; simp [flipConfig]

lemma flipConfig_continuous : Continuous (flipConfig (E := E)) :=
  continuous_pi fun e => continuous_of_discreteTopology.comp (continuous_apply e)

lemma flipConfig_measurable : Measurable (flipConfig (E := E)) :=
  measurable_pi_iff.mpr fun e =>
    (measurable_of_countable (fun b : Bool => !b)).comp (measurable_pi_apply e)

lemma flipConfig_shift (g : G) (ω : ConfigSpace E) :
    flipConfig (shift g ω) = shift g (flipConfig ω) := by
  funext e; rfl

lemma flipConfig_preimage_multiOpen (T : Finset E) :
    flipConfig ⁻¹' fmu_multiOpen T = multiClosed T := by
  ext ω
  simp only [Set.mem_preimage, fmu_multiOpen, multiClosed, Set.mem_ofPred_eq, flipConfig,
    Bool.not_eq_true']

lemma flipConfig_preimage_multiClosed (T : Finset E) :
    flipConfig ⁻¹' multiClosed T = fmu_multiOpen T := by
  ext ω
  simp only [Set.mem_preimage, fmu_multiOpen, multiClosed, Set.mem_ofPred_eq, flipConfig,
    Bool.not_eq_false']

lemma multiClosed_isDecreasing (T : Finset E) : IsDecreasing (multiClosed T) := by
  intro a b hab ha e he
  have hle := hab e
  rw [ha e he] at hle
  cases h : b e
  · rfl
  · rw [h] at hle; exact (by decide : ¬(true ≤ false)) hle |>.elim

lemma multiClosed_isClopen (T : Finset E) : IsClopen (multiClosed T) := by
  have h : multiClosed T = ⋂ e ∈ T, (fun ω : ConfigSpace E => ω e) ⁻¹' {false} := by
    ext ω; simp [multiClosed]
  rw [h]
  exact Set.Finite.isClopen_biInter T.finite_toSet fun e _ =>
    IsClopen.preimage (isClopen_discrete _) (continuous_apply e)

lemma multiClosed_measurableSet (T : Finset E) : MeasurableSet (multiClosed T) := by
  have h : multiClosed T = ⋂ e ∈ T, (fun ω : ConfigSpace E => ω e) ⁻¹' {false} := by
    ext ω; simp [multiClosed]
  rw [h]
  exact MeasurableSet.biInter T.countable_toSet fun e _ =>
    (measurable_pi_apply e) MeasurableSet.of_discrete

private lemma tendsto_finset_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma shift_preimage_multiClosed [DecidableEq E] (g : G) (T : Finset E) :
    (shift g : ConfigSpace E → ConfigSpace E) ⁻¹' multiClosed T =
      multiClosed (T.image (fun e => g⁻¹ • e)) := by
  ext ω
  simp only [Set.mem_preimage, multiClosed, Set.mem_ofPred_eq, shift_apply, Finset.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

lemma flipConfig_preimage_mem_cylinders {A : Set (ConfigSpace E)}
    (hA : A ∈ measurableCylinders (fun _ : E => Bool)) :
    flipConfig ⁻¹' A ∈ measurableCylinders (fun _ : E => Bool) := by
  rw [mem_measurableCylinders] at hA ⊢
  obtain ⟨F, S, _, rfl⟩ := hA
  refine ⟨F, (fun τ : ↥F → Bool => fun i => !(τ i)) ⁻¹' S, MeasurableSet.of_discrete, ?_⟩
  ext ω
  simp only [Set.mem_preimage, mem_cylinder]
  rfl

/-- Every measurable cylinder indicator expands as a finite linear combination of multi-closed
indicators. -/
lemma cylinder_expand_multiClosed (A : Set (ConfigSpace E))
    (hA : A ∈ measurableCylinders (fun _ : E => Bool)) :
    ∃ (P : Finset (Finset E)) (c : Finset E → ℝ),
      ∀ ω, A.indicator (fun _ => (1 : ℝ)) ω =
        ∑ T ∈ P, c T * (multiClosed T).indicator (fun _ => (1 : ℝ)) ω := by
  obtain ⟨P, c, hexp⟩ := fmu_cylinder_expand (flipConfig ⁻¹' A)
    (flipConfig_preimage_mem_cylinders hA)
  refine ⟨P, c, fun ω => ?_⟩
  have h1 := hexp (flipConfig ω)
  have hlhs : (flipConfig ⁻¹' A).indicator (fun _ => (1 : ℝ)) (flipConfig ω) =
      A.indicator (fun _ => (1 : ℝ)) ω := by
    by_cases hmem : ω ∈ A
    · have hf : flipConfig ω ∈ flipConfig ⁻¹' A := by
        simp [Set.mem_preimage, flipConfig_involutive ω, hmem]
      rw [Set.indicator_of_mem hf, Set.indicator_of_mem hmem]
    · have hf : flipConfig ω ∉ flipConfig ⁻¹' A := by
        simp [Set.mem_preimage, flipConfig_involutive ω, hmem]
      rw [Set.indicator_of_notMem hf, Set.indicator_of_notMem hmem]
  rw [hlhs] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun T _ => ?_
  congr 1
  rw [fmu_moInd_eq_indicator]
  by_cases hmem : ω ∈ multiClosed T
  · have hf : flipConfig ω ∈ fmu_multiOpen T := by
      rwa [← flipConfig_preimage_multiOpen T] at hmem
    rw [Set.indicator_of_mem hf, Set.indicator_of_mem hmem]
  · have hf : flipConfig ω ∉ fmu_multiOpen T := by
      rwa [← flipConfig_preimage_multiOpen T] at hmem
    rw [Set.indicator_of_notMem hf, Set.indicator_of_notMem hmem]

/-- Positive correlation is invariant under taking complements of both events. -/
lemma prob_pos_assoc_compl {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : μ.real Aᶜ * μ.real Bᶜ ≤ μ.real (Aᶜ ∩ Bᶜ)) :
    μ.real A * μ.real B ≤ μ.real (A ∩ B) := by
  have hAc : μ.real Aᶜ = 1 - μ.real A := by
    rw [probReal_compl_eq_one_sub hA]
  have hBc : μ.real Bᶜ = 1 - μ.real B := by
    rw [probReal_compl_eq_one_sub hB]
  have hABc : μ.real (Aᶜ ∩ Bᶜ) = 1 - μ.real A - μ.real B + μ.real (A ∩ B) := by
    rw [← Set.compl_union, probReal_compl_eq_one_sub (hA.union hB)]
    have hunion := measureReal_union_add_inter (μ := μ) (s := A) hB
    linarith
  rw [hAc, hBc, hABc] at h
  nlinarith

end FlipAndClosed

/-! ## B. Strong mixing and ergodicity of `freeInfiniteVolume` (`q = 2`) -/

section FreeFKStrongMixing

variable {d : ℕ}

/-- Every finite set of pairs of sites lies in `box d N` for some `N`. -/
lemma exists_box_covering_edges (T : Finset (Sym2 (Site d))) :
    ∃ (N : ℕ) (t : Finset (Sym2 (boxVerts d N))),
      t.image (edgeIncl d N) = T := by
  classical
  let Vset : Finset (Site d) := T.biUnion fun e =>
    Sym2.lift ⟨fun x y => ({x, y} : Finset (Site d)),
      fun x y => by dsimp only; rw [Finset.pair_comm]⟩ e
  obtain ⟨N, hN⟩ := finite_subset_box (Vset : Set (Site d)) Vset.finite_toSet
  have hmem : ∀ e ∈ T, ∀ x ∈ e, x ∈ box d N := by
    intro e he x hx
    apply hN
    simp only [Finset.mem_coe, Vset, Finset.mem_biUnion]
    refine ⟨e, he, ?_⟩
    induction e with
    | _ u v =>
      simp only [Sym2.lift_mk, Finset.mem_insert, Finset.mem_singleton]
      exact Sym2.mem_iff.mp hx
  let t : Finset (Sym2 (boxVerts d N)) :=
    Finset.univ.filter fun eb => edgeIncl d N eb ∈ T
  refine ⟨N, t, ?_⟩
  ext e
  simp only [Finset.mem_image, t, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨eb, heb, rfl⟩; exact heb
  · intro he
    induction e with
    | _ u v =>
      have hu : u ∈ box d N := hmem s(u, v) he u (Sym2.mem_mk_left u v)
      have hv : v ∈ box d N := hmem s(u, v) he v (Sym2.mem_mk_right u v)
      exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), he, rfl⟩

/-- The box-level multi-closed event. -/
def boxMultiClosed (N : ℕ) (t : Finset (Sym2 (boxVerts d N))) :
    Set (ConfigSpace (Sym2 (boxVerts d N))) :=
  {ω | ∀ eb ∈ t, ω eb = false}

lemma boxMultiClosed_isDecreasing (N : ℕ) (t : Finset (Sym2 (boxVerts d N))) :
    IsDecreasing (boxMultiClosed (d := d) N t) :=
  multiClosed_isDecreasing t

lemma boxRestrict_preimage_boxMultiClosed (N : ℕ) (t : Finset (Sym2 (boxVerts d N))) :
    boxRestrict d N ⁻¹' boxMultiClosed (d := d) N t =
      multiClosed (t.image (edgeIncl d N)) := by
  ext ω
  simp only [Set.mem_preimage, boxMultiClosed, multiClosed, Set.mem_ofPred_eq, boxRestrict,
    Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Convergence of free finite-volume measures on decreasing box events. -/
lemma fk_free_infinite_measure_decreasing (N : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {S : Set (ConfigSpace (Sym2 (boxVerts d N)))} (hS : IsDecreasing S) :
    Tendsto (fun m => (freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
        (boxRestrict d N ⁻¹' S)) atTop
      (𝓝 ((freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
        (boxRestrict d N ⁻¹' S))) := by
  have hcomp := fk_free_infinite_measure (d := d) N hp hp1 hS.compl
  have hmeas : MeasurableSet (boxRestrict d N ⁻¹' S) := measurableSet_boxRestrict_preimage N S
  have hsub := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hcomp
  refine hsub.congr' ?_ |>.trans ?_
  · filter_upwards with m
    rw [Set.preimage_compl, probReal_compl_eq_one_sub hmeas]
    ring
  · rw [Set.preimage_compl, probReal_compl_eq_one_sub hmeas, sub_sub_cancel]

/-- FKG for decreasing box events under `freeInfiniteVolume` (`q = 2`). -/
lemma freeIV_fkg_decreasing (N : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {S₁ S₂ : Set (ConfigSpace (Sym2 (boxVerts d N)))}
    (hS₁ : IsDecreasing S₁) (hS₂ : IsDecreasing S₂) :
    (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
        (boxRestrict d N ⁻¹' S₁) *
      (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
        (boxRestrict d N ⁻¹' S₂) ≤
      (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
        (boxRestrict d N ⁻¹' S₁ ∩ boxRestrict d N ⁻¹' S₂) := by
  apply prob_pos_assoc_compl
    (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _)
    (measurableSet_boxRestrict_preimage N S₁)
    (measurableSet_boxRestrict_preimage N S₂)
  rw [← Set.preimage_compl, ← Set.preimage_compl]
  exact ivp_iv_fkg N hp hp1 hS₁.compl hS₂.compl

/-- FKG for multi-closed events under `freeInfiniteVolume` (`q = 2`). -/
lemma freeIV_fkg_multiClosed {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (T U : Finset (Sym2 (Site d))) :
    (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real (multiClosed T) *
      (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real (multiClosed U) ≤
      (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
        (multiClosed T ∩ multiClosed U) := by
  obtain ⟨N, tu, htu⟩ := exists_box_covering_edges (T ∪ U)
  let t : Finset (Sym2 (boxVerts d N)) := tu.filter fun eb => edgeIncl d N eb ∈ T
  let u : Finset (Sym2 (boxVerts d N)) := tu.filter fun eb => edgeIncl d N eb ∈ U
  have ht : t.image (edgeIncl d N) = T := by
    ext e; simp only [Finset.mem_image, t, Finset.mem_filter]
    constructor
    · rintro ⟨eb, ⟨_, heT⟩, rfl⟩; exact heT
    · intro heT
      have : e ∈ tu.image (edgeIncl d N) := by rw [htu]; exact Finset.mem_union_left U heT
      rcases Finset.mem_image.mp this with ⟨eb, heb, rfl⟩
      exact ⟨eb, ⟨heb, heT⟩, rfl⟩
  have hu : u.image (edgeIncl d N) = U := by
    ext e; simp only [Finset.mem_image, u, Finset.mem_filter]
    constructor
    · rintro ⟨eb, ⟨_, heU⟩, rfl⟩; exact heU
    · intro heU
      have : e ∈ tu.image (edgeIncl d N) := by rw [htu]; exact Finset.mem_union_right T heU
      rcases Finset.mem_image.mp this with ⟨eb, heb, rfl⟩
      exact ⟨eb, ⟨heb, heU⟩, rfl⟩
  rw [← ht, ← hu, ← boxRestrict_preimage_boxMultiClosed N t,
    ← boxRestrict_preimage_boxMultiClosed N u]
  exact freeIV_fkg_decreasing N hp hp1 (boxMultiClosed_isDecreasing N t)
    (boxMultiClosed_isDecreasing N u)

/-- Conditional upper bound on decreasing inner events under the free measure on `Λ_m`:
every induced boundary wiring dominates free, hence decreases the probability of a decreasing
inner event. -/
lemma bdp_condBcProb_innerRestrict_le_of_decreasing {N m : ℕ} (hNm : N ≤ m)
    {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (ψ : ConfigSpace (Sym2 (boxVerts d m)))
    {S : Set (ConfigSpace (Sym2 (boxVerts d N)))} (hS : IsDecreasing S) :
    (∑ ρ, (ocd_innerRestrict (boxVertInclLE d hNm) ⁻¹' S).indicator (fun _ => (1 : ℝ)) ρ *
        condBcProb (boxGraph d m)
          (StatMech.Lattice.boundaryCliqueGraph (bdp_noBdry (Vout := boxVerts d m))) p q
          (ocd_innerEdgeFinset (boxVertInclLE d hNm)) ψ ρ) ≤
      ∑ ω, S.indicator (fun _ => (1 : ℝ)) ω * fkProb (boxGraph d N) p q ω := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hge := bdp_condBcProb_innerRestrict_ge (Gin := boxGraph d N) (Gout := boxGraph d m)
    (dfi_boxVertInclLE_injective d hNm)
    (ocd_latticeAdjMatch (boxVertInclLE d hNm) (fun _ => rfl))
    hp hp1 hq ψ hS.compl
  have hsum_in :
      (∑ ω, S.indicator (fun _ => (1 : ℝ)) ω * fkProb (boxGraph d N) p q ω) +
        (∑ ω, Sᶜ.indicator (fun _ => (1 : ℝ)) ω * fkProb (boxGraph d N) p q ω) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      (∑ ω, (S.indicator (fun _ => (1 : ℝ)) ω * fkProb (boxGraph d N) p q ω +
          Sᶜ.indicator (fun _ => (1 : ℝ)) ω * fkProb (boxGraph d N) p q ω)) =
          ∑ ω, fkProb (boxGraph d N) p q ω := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : ω ∈ S <;> simp [h]
      _ = 1 := fkProb_sum_eq_one (boxGraph d N) hp hp1 hq0
  have hsum_cond :
      (∑ ρ, (ocd_innerRestrict (boxVertInclLE d hNm) ⁻¹' S).indicator (fun _ => (1 : ℝ)) ρ *
          condBcProb (boxGraph d m)
            (StatMech.Lattice.boundaryCliqueGraph (bdp_noBdry (Vout := boxVerts d m))) p q
            (ocd_innerEdgeFinset (boxVertInclLE d hNm)) ψ ρ) +
        (∑ ρ, (ocd_innerRestrict (boxVertInclLE d hNm) ⁻¹' Sᶜ).indicator (fun _ => (1 : ℝ)) ρ *
          condBcProb (boxGraph d m)
            (StatMech.Lattice.boundaryCliqueGraph (bdp_noBdry (Vout := boxVerts d m))) p q
            (ocd_innerEdgeFinset (boxVertInclLE d hNm)) ψ ρ) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ ρ, condBcProb (boxGraph d m)
            (StatMech.Lattice.boundaryCliqueGraph (bdp_noBdry (Vout := boxVerts d m))) p q
            (ocd_innerEdgeFinset (boxVertInclLE d hNm)) ψ ρ := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        by_cases h : ocd_innerRestrict (boxVertInclLE d hNm) ρ ∈ S <;> simp [h]
      _ = 1 := condBcProb_sum_eq_one (boxGraph d m)
        (StatMech.Lattice.boundaryCliqueGraph (bdp_noBdry (Vout := boxVerts d m)))
        hp hp1 hq0 (ocd_innerEdgeFinset (boxVertInclLE d hNm)) ψ
  linarith

/-- Finite-volume disjoint-box upper bound for decreasing inner events under the free measure. -/
lemma freeFinite_disjoint_decreasing_le {N m : ℕ} (hNm : N ≤ m)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {S : Set (ConfigSpace (Sym2 (boxVerts d N)))} (hS : IsDecreasing S)
    {B : Set (ConfigSpace (Sym2 (boxVerts d m)))}
    (hB : DependsOnOutside (ocd_innerEdgeFinset (boxVertInclLE d hNm)) B) :
    (freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
        (boxRestrict d N ⁻¹' S ∩ boxRestrict d m ⁻¹' B) ≤
      (freeFiniteMeasure d N hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
          (boxRestrict d N ⁻¹' S) *
        (freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
          (boxRestrict d m ⁻¹' B) := by
  have hpre : boxRestrict d N ⁻¹' S =
      boxRestrict d m ⁻¹' (ocd_innerRestrict (boxVertInclLE d hNm) ⁻¹' S) := by
    ext ω
    simp only [Set.mem_preimage]
    have hEq : boxRestrict d N ω = ocd_innerRestrict (boxVertInclLE d hNm) (boxRestrict d m ω) := by
      funext eb
      induction eb with
      | _ a b => rfl
    rw [hEq]
  have hcap : boxRestrict d N ⁻¹' S ∩ boxRestrict d m ⁻¹' B =
      boxRestrict d m ⁻¹' (ocd_innerRestrict (boxVertInclLE d hNm) ⁻¹' S ∩ B) := by
    rw [hpre, Set.preimage_inter]
  rw [hcap,
    freeFiniteMeasure_real_boxRestrictEvent m hp hp1 (by norm_num) _
      (measurableSet_boxRestrict_preimage m _),
    freeFiniteMeasure_real_boxRestrictEvent N hp hp1 (by norm_num) _
      (measurableSet_boxRestrict_preimage N _),
    freeFiniteMeasure_real_boxRestrictEvent m hp hp1 (by norm_num) _
      (measurableSet_boxRestrict_preimage m _)]
  have hα : 0 ≤ ∑ ω, S.indicator (fun _ => (1 : ℝ)) ω * fkProb (boxGraph d N) p 2 ω :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
      (fkProb_nonneg (boxGraph d N) hp hp1 (by norm_num) ω)
  have hdom := bcProb_disjoint_product_dom (boxGraph d m)
    (StatMech.Lattice.boundaryCliqueGraph (bdp_noBdry (Vout := boxVerts d m)))
    hp hp1 (by norm_num : (0 : ℝ) < 2) hB hα
    (fun ψ _ => bdp_condBcProb_innerRestrict_le_of_decreasing hNm hp hp1 (by norm_num) ψ hS)
  simpa only [bdp_bcProb_noBdry_eq_fkProb] using hdom

/-- For any finite sets `A` and `B` of sites, the translate `x ↦ g⁻¹ • y` moves `B` completely
outside `A` for all `x` in `cofinite`. -/
lemma eventually_cofinite_disjoint_sites (N : ℕ) (U : Finset (Sym2 (Site d))) :
    ∀ᶠ x : Site d in cofinite,
      ∀ e ∈ U, ((Multiplicative.ofAdd x)⁻¹ • e) ∉ Set.range (edgeIncl d N) := by
  classical
  let Vset : Finset (Site d) := U.biUnion fun e =>
    Sym2.lift ⟨fun a b => ({a, b} : Finset (Site d)),
      fun a b => by dsimp only; rw [Finset.pair_comm]⟩ e
  let Bad : Finset (Site d) :=
    Vset.biUnion fun a => (Ising.boxFinset d N).image fun b => a - b
  refine Filter.mem_cofinite.mpr ((Bad.finite_toSet).subset ?_)
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Classical.not_not] at hx
  obtain ⟨e, heU, eb, heb⟩ := hx
  induction e with
  | _ u v =>
    induction eb with
    | _ a b =>
      simp only [edgeIncl, Sym2.map_mk, StatMech.Percolation.smul_sym2_mk, Sym2.eq_iff] at heb
      have huV : u ∈ Vset := by
        simp only [Vset, Finset.mem_biUnion]
        exact ⟨s(u, v), heU, by simp⟩
      have hvV : v ∈ Vset := by
        simp only [Vset, Finset.mem_biUnion]
        exact ⟨s(u, v), heU, by simp⟩
      have hsmul : ∀ w : Site d, (Multiplicative.ofAdd x)⁻¹ • w = w - x := by
        intro w; funext i
        rw [StatMech.Percolation.smul_site_apply]
        change Multiplicative.toAdd (Multiplicative.ofAdd x)⁻¹ i + w i = w i - x i
        rw [← ofAdd_neg, toAdd_ofAdd]
        simp [Pi.neg_apply]; ring
      simp only [Finset.mem_coe, Bad, Finset.mem_biUnion, Finset.mem_image,
        Ising.mem_boxFinset]
      rcases heb with ⟨h1, _⟩ | ⟨h1, _⟩
      · refine ⟨u, huV, a.1, a.2, ?_⟩
        rw [hsmul u] at h1
        have : u - x = a.1 := h1.symm
        ext i; have hi := congrFun this i; simp only [Pi.sub_apply] at hi ⊢; linarith
      · refine ⟨v, hvV, a.1, a.2, ?_⟩
        rw [hsmul v] at h1
        have : v - x = a.1 := h1.symm
        ext i; have hi := congrFun this i; simp only [Pi.sub_apply] at hi ⊢; linarith

/-- Strong mixing of `freeInfiniteVolume` (`q = 2`) on multi-closed events along `cofinite`. -/
theorem freeIV_multiClosed_strongMixing {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (T U : Finset (Sym2 (Site d))) :
    Tendsto
      (fun x : Site d =>
        (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
          (multiClosed T ∩
            (shift (Multiplicative.ofAdd x) : ConfigSpace _ → ConfigSpace _) ⁻¹' multiClosed U))
      cofinite
      (nhds
        ((freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
            (multiClosed T) *
          (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
            (multiClosed U))) := by
  classical
  set μ := (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
    Measure (ConfigSpace (Sym2 (Site d)))) with hμ
  have hti : IsTranslationInvariant (G := Multiplicative (Site d)) μ :=
    bdp_freeIV_isTranslationInvariant hp hp1
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N₀, t₀, ht₀⟩ := exists_box_covering_edges T
  have hconvT : Tendsto
      (fun m => (freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
        (multiClosed T)) atTop (nhds (μ.real (multiClosed T))) := by
    rw [← ht₀, ← boxRestrict_preimage_boxMultiClosed N₀ t₀]
    exact fk_free_infinite_measure_decreasing N₀ hp hp1 (boxMultiClosed_isDecreasing N₀ t₀)
  have hclose : ∀ᶠ m in atTop,
      (freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
        (multiClosed T) < μ.real (multiClosed T) + ε :=
    (tendsto_order.mp hconvT).2 _ (by linarith)
  obtain ⟨N, hN_ge, hN_lt⟩ := ((eventually_ge_atTop N₀).and hclose).exists
  let t : Finset (Sym2 (boxVerts d N)) := t₀.image (innerEdgeLE d hN_ge)
  have ht_img : t.image (edgeIncl d N) = T := by
    rw [Finset.image_image, ← ht₀]
    refine Finset.image_congr fun eb _ => ?_
    induction eb with
    | _ a b => rfl
  filter_upwards [eventually_cofinite_disjoint_sites N U] with x hx
  set g : Multiplicative (Site d) := Multiplicative.ofAdd x
  set S : Finset (Sym2 (Site d)) := U.image (fun e => g⁻¹ • e)
  have hshiftU : (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' multiClosed U = multiClosed S :=
    shift_preimage_multiClosed g U
  have hfarTI : μ.real (multiClosed S) = μ.real (multiClosed U) := by
    rw [← hshiftU]
    exact fmc_real_preimage_shift hti g (multiClosed_measurableSet U)
  have hlow : μ.real (multiClosed T) * μ.real (multiClosed U) ≤
      μ.real (multiClosed T ∩ (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' multiClosed U) := by
    rw [hshiftU, ← hfarTI]
    exact freeIV_fkg_multiClosed hp hp1 T S
  -- Upper bound via `freeFinite_disjoint_decreasing_le` and passage `m → ∞`
  obtain ⟨M₀, s₀, hs₀⟩ := exists_box_covering_edges S
  let M := max N M₀
  have hNM : N ≤ M := le_max_left _ _
  have hM₀M : M₀ ≤ M := le_max_right _ _
  let sM : Finset (Sym2 (boxVerts d M)) := s₀.image (innerEdgeLE d hM₀M)
  have hsM_img : sM.image (edgeIncl d M) = S := by
    rw [Finset.image_image, ← hs₀]
    refine Finset.image_congr fun eb _ => ?_
    induction eb with
    | _ a b => rfl
  have hbound_m : ∀ m ≥ M,
      (freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
          (multiClosed T ∩ multiClosed S) ≤
        (freeFiniteMeasure d N hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
            (multiClosed T) *
          (freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
            (multiClosed S) := by
    intro m hm
    have hNm : N ≤ m := hNM.trans hm
    let sm : Finset (Sym2 (boxVerts d m)) := sM.image (innerEdgeLE d hm)
    have hsm_img : sm.image (edgeIncl d m) = S := by
      rw [Finset.image_image, ← hsM_img]
      refine Finset.image_congr fun eb _ => ?_
      induction eb with
      | _ a b => rfl
    have hdep : DependsOnOutside (ocd_innerEdgeFinset (boxVertInclLE d hNm))
        (boxMultiClosed (d := d) m sm) := by
      intro ψ ρ hagree
      have hnot : ∀ eb ∈ sm, eb ∉ ocd_innerEdgeFinset (boxVertInclLE d hNm) := by
        intro eb heb hin
        rw [ocd_mem_innerEdgeFinset] at hin
        obtain ⟨ebN, rfl⟩ := hin
        have hinS : edgeIncl d m (ocd_innerEdge (boxVertInclLE d hNm) ebN) ∈ S := by
          rw [← hsm_img]; exact Finset.mem_image_of_mem _ heb
        rcases Finset.mem_image.mp hinS with ⟨eU, heU, heq⟩
        have heqN : edgeIncl d m (ocd_innerEdge (boxVertInclLE d hNm) ebN) = edgeIncl d N ebN := by
          induction ebN with
          | _ a b => rfl
        rw [heqN] at heq
        exact hx eU heU ⟨ebN, heq.symm⟩
      constructor
      · intro hψ eb heb; rw [hagree eb (hnot eb heb)]; exact hψ eb heb
      · intro hρ eb heb; rw [← hagree eb (hnot eb heb)]; exact hρ eb heb
    have hdisj := freeFinite_disjoint_decreasing_le hNm hp hp1
      (boxMultiClosed_isDecreasing N t) hdep
    rwa [boxRestrict_preimage_boxMultiClosed N t, ht_img,
      boxRestrict_preimage_boxMultiClosed m sm, hsm_img] at hdisj
  have hconvCross : Tendsto
      (fun m => (freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
        (multiClosed T ∩ multiClosed S)) atTop (nhds (μ.real (multiClosed T ∩ multiClosed S))) := by
    have hcap : multiClosed T ∩ multiClosed S =
        boxRestrict d M ⁻¹' (boxMultiClosed (d := d) M
          (t.image (innerEdgeLE d hNM) ∪ sM)) := by
      rw [boxRestrict_preimage_boxMultiClosed M, Finset.image_union, hsM_img]
      have htiM : (t.image (innerEdgeLE d hNM)).image (edgeIncl d M) = T := by
        rw [Finset.image_image, ← ht_img]
        refine Finset.image_congr fun eb _ => ?_
        induction eb with
        | _ a b => rfl
      rw [htiM]
      ext ω; simp [multiClosed, or_imp, forall_and]
    rw [hcap]
    exact fk_free_infinite_measure_decreasing M hp hp1 (boxMultiClosed_isDecreasing M _)
  have hconvFar : Tendsto
      (fun m => (freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
        (multiClosed S)) atTop (nhds (μ.real (multiClosed S))) := by
    rw [← hsM_img, ← boxRestrict_preimage_boxMultiClosed M sM]
    exact fk_free_infinite_measure_decreasing M hp hp1 (boxMultiClosed_isDecreasing M sM)
  have hup_lim : μ.real (multiClosed T ∩ multiClosed S) ≤
      (freeFiniteMeasure d N hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
          (multiClosed T) * μ.real (multiClosed S) :=
    le_of_tendsto_of_tendsto hconvCross (tendsto_const_nhds.mul hconvFar)
      (Filter.eventually_atTop.mpr ⟨M, hbound_m⟩)
  rw [hfarTI] at hup_lim
  have hU_nn : 0 ≤ μ.real (multiClosed U) := measureReal_nonneg
  have hU_le1 : μ.real (multiClosed U) ≤ 1 := measureReal_le_one
  have hup_strict :
      μ.real (multiClosed T ∩ (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' multiClosed U) <
        μ.real (multiClosed T) * μ.real (multiClosed U) + ε := by
    by_cases hU0 : μ.real (multiClosed U) = 0
    · have hcap0 : μ.real (multiClosed T ∩
          (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' multiClosed U) = 0 := by
        apply le_antisymm _ measureReal_nonneg
        calc
          _ ≤ μ.real ((shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' multiClosed U) :=
            measureReal_mono Set.inter_subset_right
          _ = μ.real (multiClosed U) := fmc_real_preimage_shift hti g (multiClosed_measurableSet U)
          _ = 0 := hU0
      rw [hcap0, hU0, mul_zero, zero_add]; exact hε
    · have hUpos : 0 < μ.real (multiClosed U) := lt_of_le_of_ne hU_nn (Ne.symm hU0)
      rw [hshiftU]
      calc
        μ.real (multiClosed T ∩ multiClosed S) ≤
            (freeFiniteMeasure d N hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
              (multiClosed T) * μ.real (multiClosed U) := hup_lim
        _ < (μ.real (multiClosed T) + ε) * μ.real (multiClosed U) :=
            mul_lt_mul_of_pos_right hN_lt hUpos
        _ = μ.real (multiClosed T) * μ.real (multiClosed U) + ε * μ.real (multiClosed U) := by ring
        _ ≤ μ.real (multiClosed T) * μ.real (multiClosed U) + ε := by nlinarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Strong mixing of `freeInfiniteVolume` (`q = 2`) on all measurable cylinder events along
`cofinite`. -/
theorem freeIV_cylinder_strongMixing {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {A B : Set (ConfigSpace (Sym2 (Site d)))}
    (hA : A ∈ measurableCylinders (fun _ : Sym2 (Site d) => Bool))
    (hB : B ∈ measurableCylinders (fun _ : Sym2 (Site d) => Bool)) :
    Tendsto
      (fun x : Site d =>
        (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
          (A ∩ (shift (Multiplicative.ofAdd x) : ConfigSpace _ → ConfigSpace _) ⁻¹' B))
      cofinite
      (nhds
        ((freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real A *
          (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real B)) := by
  classical
  set μ := (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
    Measure (ConfigSpace (Sym2 (Site d)))) with hμ
  obtain ⟨P, c, hc⟩ := cylinder_expand_multiClosed A hA
  obtain ⟨Q, e, he⟩ := cylinder_expand_multiClosed B hB
  have hAm : MeasurableSet A := MeasurableSet.of_mem_measurableCylinders hA
  have hBm : MeasurableSet B := MeasurableSet.of_mem_measurableCylinders hB
  have hμA : μ.real A = ∑ T ∈ P, c T * μ.real (multiClosed T) := by
    have h1 : μ.real A = ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ∂μ := by
      rw [integral_indicator_const (1 : ℝ) hAm]; simp
    rw [h1]
    simp_rw [hc]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun T _ => ?_
      rw [integral_const_mul, integral_indicator_const (1 : ℝ) (multiClosed_measurableSet T)]; simp
    · intro T _
      exact ((integrable_const (1 : ℝ)).indicator (multiClosed_measurableSet T)).const_mul _
  have hμB : μ.real B = ∑ U ∈ Q, e U * μ.real (multiClosed U) := by
    have h1 : μ.real B = ∫ ω, B.indicator (fun _ => (1 : ℝ)) ω ∂μ := by
      rw [integral_indicator_const (1 : ℝ) hBm]; simp
    rw [h1]
    simp_rw [he]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun U _ => ?_
      rw [integral_const_mul, integral_indicator_const (1 : ℝ) (multiClosed_measurableSet U)]; simp
    · intro U _
      exact ((integrable_const (1 : ℝ)).indicator (multiClosed_measurableSet U)).const_mul _
  have hcross : ∀ x : Site d,
      μ.real (A ∩ (shift (Multiplicative.ofAdd x) : ConfigSpace _ → ConfigSpace _) ⁻¹' B) =
        ∑ T ∈ P, ∑ U ∈ Q, c T * e U *
          μ.real (multiClosed T ∩
            (shift (Multiplicative.ofAdd x) : ConfigSpace _ → ConfigSpace _) ⁻¹'
              multiClosed U) := by
    intro x
    set g : Multiplicative (Site d) := Multiplicative.ofAdd x
    have hABm : MeasurableSet (A ∩ (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' B) :=
      hAm.inter (hBm.preimage (measurable_shift g))
    have h1 : μ.real (A ∩ (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' B) =
        ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω *
          B.indicator (fun _ => (1 : ℝ)) (shift g ω) ∂μ := by
      rw [show μ.real (A ∩ (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' B) =
          ∫ ω, (A ∩ (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' B).indicator
            (fun _ => (1 : ℝ)) ω ∂μ by
        rw [integral_indicator_const (1 : ℝ) hABm]; simp]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      by_cases ha : ω ∈ A <;> by_cases hb : shift g ω ∈ B <;> simp [ha, hb]
    rw [h1]
    simp_rw [hc, he]
    have hpt : ∀ ω,
        (∑ T ∈ P, c T * (multiClosed T).indicator (fun _ => (1 : ℝ)) ω) *
            (∑ U ∈ Q, e U * (multiClosed U).indicator (fun _ => (1 : ℝ)) (shift g ω)) =
          ∑ T ∈ P, ∑ U ∈ Q, (c T * e U) *
            (multiClosed T ∩ (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹'
              multiClosed U).indicator (fun _ => (1 : ℝ)) ω := by
      intro ω
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun U _ => ?_
      have hind : (multiClosed T).indicator (fun _ => (1 : ℝ)) ω *
          (multiClosed U).indicator (fun _ => (1 : ℝ)) (shift g ω) =
          (multiClosed T ∩ (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹'
            multiClosed U).indicator (fun _ => (1 : ℝ)) ω := by
        by_cases ht : ω ∈ multiClosed T <;> by_cases hu : shift g ω ∈ multiClosed U <;>
          simp [ht, hu]
      rw [← hind]; ring
    simp_rw [hpt]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun T _ => ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun U _ => ?_
        rw [integral_const_mul, integral_indicator_const (1 : ℝ)
          ((multiClosed_measurableSet T).inter
            ((multiClosed_measurableSet U).preimage (measurable_shift g)))]
        simp
      · intro U _
        exact ((integrable_const (1 : ℝ)).indicator
          ((multiClosed_measurableSet T).inter
            ((multiClosed_measurableSet U).preimage (measurable_shift g)))).const_mul _
    · intro T _
      refine integrable_finsetSum Q fun U _ => ?_
      exact ((integrable_const (1 : ℝ)).indicator
        ((multiClosed_measurableSet T).inter
          ((multiClosed_measurableSet U).preimage (measurable_shift g)))).const_mul _
  simp_rw [hcross]
  rw [hμA, hμB, Finset.sum_mul_sum]
  refine tendsto_finset_sum_real P fun T _ => tendsto_finset_sum_real Q fun U _ => ?_
  have hmul := (freeIV_multiClosed_strongMixing (d := d) hp hp1 T U).const_mul (c T * e U)
  convert hmul using 1
  congr 1; rw [hμ]; ring

/-- The free `q = 2` infinite-volume random-cluster measure is ergodic for `d ≥ 1`. -/
theorem freeIV_isErgodic (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    IsErgodic (G := Multiplicative (Site d))
      (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
        Measure (ConfigSpace (Sym2 (Site d)))) := by
  have : Infinite (Site d) := by
    let i₀ : Fin d := ⟨0, hd⟩
    exact Infinite.of_injective (fun z : ℤ => (Pi.single i₀ z : Site d))
      (fun a b hab => by
        have := congrFun hab i₀
        simpa using this)
  apply fmc_freeIV_isErgodic_of_mixing hp hp1
  intro A hA ε hε
  have htend := freeIV_cylinder_strongMixing (d := d) hp hp1 hA hA
  have hev := (Metric.tendsto_nhds.mp htend) ε hε
  obtain ⟨x, hx⟩ := hev.exists
  refine ⟨Multiplicative.ofAdd x, ?_⟩
  simpa only [Real.dist_eq, sq] using hx

/-- Almost-sure uniqueness of the infinite cluster for the free `q = 2` infinite-volume
random-cluster measure in every dimension `d ≥ 1`. -/
theorem freeIV_atLeastTwoInfinite_eq_zero (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
      Measure (ConfigSpace (Sym2 (Site d)))) (atLeastTwoInfinite d) = 0 :=
  burton_keane_of_ergodic_merge hd
    (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _)
    (freeIV_isErgodic hd hp hp1)
    (freeInfiniteVolume_hasFiniteEnergyMerge hp hp1 (by norm_num : (1 : ℝ) ≤ 2))

end FreeFKStrongMixing

/-! ## C. No percolation of `freeInfiniteVolume` at `β_c(d)` (`d ≥ 3`) -/

section FreeNoPercolation

variable {d : ℕ}

private lemma measurableSet_percolationEvent_local (d : ℕ) :
    MeasurableSet (percolationEvent d) := by
  rw [← iInter_crossingEvent_eq_percolationEvent]
  exact MeasurableSet.iInter fun n => StatMech.Percolation.measurableSet_crossingEvent n

/-- Shifted box-boundary connection event centred at `x`: `x` is connected inside `x + Λ_n` to the
boundary `x + ∂Λ_n`. -/
noncomputable def siteBoxBdryConn (d n : ℕ) (x : Site d) : Set (ConfigSpace (Sym2 (Site d))) :=
  (shift (Multiplicative.ofAdd (-x)) : ConfigSpace _ → ConfigSpace _) ⁻¹' boxBdryConnEvent d n

lemma siteBoxBdryConn_isClopen (d n : ℕ) (x : Site d) :
    IsClopen (siteBoxBdryConn d n x) :=
  (isClopen_boxBdryConnEvent d n).preimage (continuous_shift _)

lemma siteBoxBdryConn_isIncreasing (d n : ℕ) (x : Site d) :
    IsIncreasing (siteBoxBdryConn d n x) :=
  fmc_shift_isIncreasing (isIncreasing_boxBdryConnEvent d n) _

lemma siteBoxBdryConn_eq_boxRestrict (d n : ℕ) (x : Site d) :
    ∃ (M : ℕ) (S : Set (ConfigSpace (Sym2 (boxVerts d M)))),
      IsIncreasing S ∧ siteBoxBdryConn d n x = boxRestrict d M ⁻¹' S := by
  classical
  let M : ℕ := n + flc_vrad x
  have hshift_in : ∀ (v : boxVerts d n), x + v.1 ∈ box d M := by
    intro v k
    have hv : (v.1 k).natAbs ≤ n := v.2 k
    have hx : (x k).natAbs ≤ flc_vrad x := flc_vrad_le x k
    change (x k + v.1 k).natAbs ≤ n + flc_vrad x
    calc (x k + v.1 k).natAbs ≤ (x k).natAbs + (v.1 k).natAbs := Int.natAbs_add_le _ _
      _ ≤ flc_vrad x + n := Nat.add_le_add hx hv
      _ = n + flc_vrad x := Nat.add_comm _ _
  let ι : boxVerts d n → boxVerts d M := fun v => ⟨x + v.1, hshift_in v⟩
  let r : ConfigSpace (Sym2 (boxVerts d M)) → ConfigSpace (Sym2 (boxVerts d n)) :=
    fun η eb => η (Sym2.map ι eb)
  let S₀ : Set (ConfigSpace (Sym2 (boxVerts d n))) :=
    {ω' | ConnToBdry (boxGraph d n) (boxBoundary d n) ω' (IsingFK.boxOrigin d n)}
  have hS₀inc : IsIncreasing S₀ := by
    intro a b hab ⟨v, hv, hreach⟩
    refine ⟨v, hv, hreach.mono ?_⟩
    intro u w huw
    exact ⟨huw.1, le_antisymm (by simp) (huw.2 ▸ hab s(u, w))⟩
  refine ⟨M, r ⁻¹' S₀, fun a b hab ha => hS₀inc (fun eb => hab _) ha, ?_⟩
  ext ω
  simp only [siteBoxBdryConn, boxBdryConnEvent, Set.mem_preimage]
  have hreq : r (boxRestrict d M ω) = boxRestrict d n (shift (Multiplicative.ofAdd (-x)) ω) := by
    funext eb
    induction eb with
    | _ u v =>
      simp only [r, boxRestrict, edgeIncl, Sym2.map_mk, shift_apply,
        StatMech.Percolation.smul_sym2_mk]
      congr 1
      have hsm : ∀ w : Site d, (Multiplicative.ofAdd (-x))⁻¹ • w = x + w := by
        intro w; funext i
        rw [StatMech.Percolation.smul_site_apply]
        change Multiplicative.toAdd (Multiplicative.ofAdd (-x))⁻¹ i + w i = x i + w i
        rw [← ofAdd_neg, neg_neg, toAdd_ofAdd]
      rw [hsm u.1, hsm v.1]
  rw [hreq]

lemma shift_preimage_percolationEvent (x : Site d) :
    (shift (Multiplicative.ofAdd (-x)) : ConfigSpace _ → ConfigSpace _) ⁻¹'
        percolationEvent d =
      clusterInfiniteEvent d x := by
  ext ω
  simp only [Set.mem_preimage, percolationEvent, clusterInfiniteEvent, Set.mem_ofPred_eq]
  have hcl : cluster d (shift (Multiplicative.ofAdd (-x)) ω) (Percolation.origin d) =
      (fun y : Site d => y + x) ⁻¹' cluster d ω x := by
    ext y
    simp only [Set.mem_preimage, mem_cluster]
    have hsm : ∀ w : Site d, (Multiplicative.ofAdd (-x))⁻¹ • w = x + w := by
      intro w; funext i
      rw [StatMech.Percolation.smul_site_apply]
      change Multiplicative.toAdd (Multiplicative.ofAdd (-x))⁻¹ i + w i = x i + w i
      rw [← ofAdd_neg, neg_neg, toAdd_ofAdd]
    let f : openSubgraph d (shift (Multiplicative.ofAdd (-x)) ω) →g openSubgraph d ω :=
      { toFun := fun u => x + u
        map_rel' := fun {u v} huv => by
          refine ⟨?_, ?_⟩
          · have huv1 : (hypercubicLattice d).Adj u v := huv.1
            rw [hypercubicLattice_adj] at huv1 ⊢
            convert huv1 using 1
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Pi.add_apply]; ring_nf
          · have h2 := huv.2
            simp only [shift_apply, StatMech.Percolation.smul_sym2_mk, hsm] at h2
            exact h2 }
    let g : openSubgraph d ω →g openSubgraph d (shift (Multiplicative.ofAdd (-x)) ω) :=
      { toFun := fun u => u - x
        map_rel' := fun {u v} huv => by
          refine ⟨?_, ?_⟩
          · have huv1 : (hypercubicLattice d).Adj u v := huv.1
            rw [hypercubicLattice_adj] at huv1 ⊢
            convert huv1 using 1
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Pi.sub_apply]; ring_nf
          · simp only [shift_apply, StatMech.Percolation.smul_sym2_mk, hsm]
            have hu : x + (u - x) = u := by abel
            have hv : x + (v - x) = v := by abel
            rw [hu, hv]; exact huv.2 }
    constructor
    · intro h
      have hm : (openSubgraph d ω).Reachable (x + Percolation.origin d) (x + y) := h.map f
      have h0 : x + Percolation.origin d = x := by funext i; simp [Percolation.origin]
      have hy : x + y = y + x := add_comm x y
      rwa [h0, hy] at hm
    · intro h
      have hm : (openSubgraph d (shift (Multiplicative.ofAdd (-x)) ω)).Reachable
          (x - x) (y + x - x) := h.map g
      have h0 : x - x = Percolation.origin d := by funext i; simp [Percolation.origin]
      have hy : y + x - x = y := by abel
      rwa [h0, hy] at hm
  rw [hcl]
  have hbij : Function.Bijective (fun y : Site d => y + x) :=
    ⟨fun a b h => add_right_cancel h, fun b => ⟨b - x, sub_add_cancel b x⟩⟩
  exact ⟨fun h => (h.image hbij.injective.injOn).mono (Set.image_preimage_subset _ _),
    fun h => by
      have h' : ((fun y : Site d => y + x) ''
          ((fun y : Site d => y + x) ⁻¹' cluster d ω x)).Infinite := by
        rwa [Set.image_preimage_eq _ hbij.surjective]
      exact h'.of_image _⟩

lemma freeIV_fkg_clusterInfinite {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (x y : Site d) :
    (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
        (clusterInfiniteEvent d x) *
      (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
        (clusterInfiniteEvent d y) ≤
      (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
        (clusterInfiniteEvent d x ∩ clusterInfiniteEvent d y) := by
  set μ := (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
    Measure (ConfigSpace (Sym2 (Site d)))) with hμ
  have hti : IsTranslationInvariant (G := Multiplicative (Site d)) μ :=
    bdp_freeIV_isTranslationInvariant hp hp1
  have hlim_site : ∀ z : Site d,
      Tendsto (fun n => μ.real (siteBoxBdryConn d n z)) atTop
        (nhds (μ.real (clusterInfiniteEvent d z))) := by
    intro z
    have h1 := boxBdryConnEvent_real_tendsto_percolation (d := d) μ
    refine h1.congr' (Filter.Eventually.of_forall fun n => ?_) |>.trans ?_
    · exact (fmc_real_preimage_shift hti (Multiplicative.ofAdd (-z))
        (measurableSet_boxBdryConnEvent d n)).symm
    · rw [← shift_preimage_percolationEvent z,
        fmc_real_preimage_shift hti (Multiplicative.ofAdd (-z))
          (measurableSet_percolationEvent_local d)]
  have hstep : ∀ n : ℕ, 1 ≤ n →
      μ.real (siteBoxBdryConn d n x) * μ.real (siteBoxBdryConn d n y) ≤
        μ.real (siteBoxBdryConn d n x ∩ siteBoxBdryConn d n y) := by
    intro n _
    obtain ⟨Mx, Sx, hSxInc, hSxEq⟩ := siteBoxBdryConn_eq_boxRestrict d n x
    obtain ⟨My, Sy, hSyInc, hSyEq⟩ := siteBoxBdryConn_eq_boxRestrict d n y
    let M := max Mx My
    have hMx : Mx ≤ M := le_max_left _ _
    have hMy : My ≤ M := le_max_right _ _
    let Tx : Set (ConfigSpace (Sym2 (boxVerts d M))) := boxRestrictLE d hMx ⁻¹' Sx
    let Ty : Set (ConfigSpace (Sym2 (boxVerts d M))) := boxRestrictLE d hMy ⁻¹' Sy
    have hTxInc : IsIncreasing Tx := fun a b hab ha => hSxInc (boxRestrictLE_monotone d hMx hab) ha
    have hTyInc : IsIncreasing Ty := fun a b hab ha => hSyInc (boxRestrictLE_monotone d hMy hab) ha
    have hxeq : siteBoxBdryConn d n x = boxRestrict d M ⁻¹' Tx := by
      rw [hSxEq]; ext ω; simp [Tx, boxRestrictLE_boxRestrict]
    have hyeq : siteBoxBdryConn d n y = boxRestrict d M ⁻¹' Ty := by
      rw [hSyEq]; ext ω; simp [Ty, boxRestrictLE_boxRestrict]
    rw [hxeq, hyeq]
    exact ivp_iv_fkg M hp hp1 hTxInc hTyInc
  have hsub_inter : ∀ n : ℕ, 1 ≤ n →
      siteBoxBdryConn d n x ∩ siteBoxBdryConn d n y ⊆
        ((shift (Multiplicative.ofAdd (-x)) : ConfigSpace _ → ConfigSpace _) ⁻¹'
          crossingEvent d n) ∩
        ((shift (Multiplicative.ofAdd (-y)) : ConfigSpace _ → ConfigSpace _) ⁻¹'
          crossingEvent d n) := by
    intro n _
    exact Set.inter_subset_inter
      (Set.preimage_mono (boxBdryConnEvent_subset_crossingEvent n))
      (Set.preimage_mono (boxBdryConnEvent_subset_crossingEvent n))
  have hcross_inter_lim :
      Tendsto (fun n => μ.real
          (((shift (Multiplicative.ofAdd (-x)) : ConfigSpace _ → ConfigSpace _) ⁻¹'
            crossingEvent d n) ∩
           ((shift (Multiplicative.ofAdd (-y)) : ConfigSpace _ → ConfigSpace _) ⁻¹'
            crossingEvent d n)))
        atTop (nhds (μ.real (clusterInfiniteEvent d x ∩ clusterInfiniteEvent d y))) := by
    have hanti : Antitone (fun n =>
        ((shift (Multiplicative.ofAdd (-x)) : ConfigSpace _ → ConfigSpace _) ⁻¹'
          crossingEvent d n) ∩
        ((shift (Multiplicative.ofAdd (-y)) : ConfigSpace _ → ConfigSpace _) ⁻¹'
          crossingEvent d n)) :=
      fun m n hmn => Set.inter_subset_inter
        (Set.preimage_mono (crossingEvent_antitone m n hmn))
        (Set.preimage_mono (crossingEvent_antitone m n hmn))
    have hmeas : ∀ n, NullMeasurableSet
        (((shift (Multiplicative.ofAdd (-x)) : ConfigSpace _ → ConfigSpace _) ⁻¹'
          crossingEvent d n) ∩
         ((shift (Multiplicative.ofAdd (-y)) : ConfigSpace _ → ConfigSpace _) ⁻¹'
          crossingEvent d n)) μ := fun n =>
      (((StatMech.Percolation.measurableSet_crossingEvent n).preimage (measurable_shift _)).inter
        ((StatMech.Percolation.measurableSet_crossingEvent n).preimage
          (measurable_shift _))).nullMeasurableSet
    have htend := tendsto_measure_iInter_atTop (μ := μ) hmeas hanti ⟨0, measure_ne_top μ _⟩
    have hiInter : (⋂ n,
        (((shift (Multiplicative.ofAdd (-x)) : ConfigSpace _ → ConfigSpace _) ⁻¹'
          crossingEvent d n) ∩
         ((shift (Multiplicative.ofAdd (-y)) : ConfigSpace _ → ConfigSpace _) ⁻¹'
          crossingEvent d n))) =
        clusterInfiniteEvent d x ∩ clusterInfiniteEvent d y := by
      rw [Set.iInter_inter_distrib, ← Set.preimage_iInter, ← Set.preimage_iInter,
        iInter_crossingEvent_eq_percolationEvent,
        shift_preimage_percolationEvent x, shift_preimage_percolationEvent y]
    rw [hiInter] at htend
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp htend
  refine le_of_tendsto_of_tendsto ((hlim_site x).mul (hlim_site y)) hcross_inter_lim ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (hstep n hn).trans (measureReal_mono (hsub_inter n hn))

/-- Every finite-volume free-boundary Ising two-point function equals the finite-volume free FK
two-point function at `p = 1 - e^{-2β}` (for distinct vertices in the box). -/
lemma freeBoxTwoPoint_eq_twoPointFun (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (x y : boxVerts d n) (hxy : x ≠ y) :
    freeBoxTwoPoint d n β x.1 y.1 =
      twoPointFun (boxGraph d n) (pOfBeta β) 2 x y := by
  classical
  have hp0 : 0 < pOfBeta β := by
    unfold pOfBeta
    have : Real.exp (-2 * β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hp1 : pOfBeta β < 1 := (pOfBeta_mem_Ico β hβ.le).2
  have hsub : (({x.1, y.1} : Finset (Site d)) : Set (Site d)) ⊆ box d n := by
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact x.2
    · exact y.2
  have hsupp : boxSpinSupport d n ({x.1, y.1} : Finset (Site d)) =
      ({x, y} : Finset (boxVerts d n)) := by
    ext z
    simp only [boxSpinSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
  unfold freeBoxTwoPoint
  rw [integral_freeMeasure_spinProd d n β 0 {x.1, y.1} hsub, hsupp]
  change isingExpectation (boxGraph d n) β 0 (spinProd ({x, y} : Finset (boxVerts d n))) =
    twoPointFun (boxGraph d n) (pOfBeta β) 2 x y
  -- Relate `isingExpectation` to `esTwoPoint` via `Q2.isingProb_eq_pottsProb` and `EdwardsSokal`
  have hspin_toIsing : ∀ (σ : boxVerts d n → Fin 2) (z : boxVerts d n),
      spin (toIsing σ) z = -isingSpin (σ z) := by
    intro σ z
    have h : σ z = 0 ∨ σ z = 1 := by omega
    rcases h with h | h <;> simp [toIsing, spin, isingSpin, finTwoEquiv, h]
  have hpotts : isingExpectation (boxGraph d n) β 0 (spinProd ({x, y} : Finset (boxVerts d n))) =
      esTwoPoint (boxGraph d n) (pOfBeta β) x y := by
    unfold isingExpectation esTwoPoint
    rw [← (Equiv.ofBijective _ (toIsing_bijective (V := boxVerts d n))).sum_comp]
    have hpottsProb : ∀ σ : boxVerts d n → Fin 2,
        isingProb (boxGraph d n) β 0 (toIsing σ) =
          (∑ ω : ConfigSpace (Sym2 (boxVerts d n)), esWeight (boxGraph d n) (pOfBeta β) σ ω) /
            esZ (boxGraph d n) 2 (pOfBeta β) := by
      intro σ
      rw [isingProb_eq_pottsProb (boxGraph d n) β (2 * β) 1 (by ring) σ]
      have hmarg := edwardsSokal_firstMarginal (boxGraph d n) 2 (2 * β) 1 σ
      have hp_eq : 1 - Real.exp (-(2 * β * 1)) = pOfBeta β := by unfold pOfBeta; ring_nf
      rw [hp_eq] at hmarg
      exact hmarg.symm
    have hsum_eq :
        ∑ σ : boxVerts d n → Fin 2,
            isingProb (boxGraph d n) β 0 (toIsing σ) *
              spinProd ({x, y} : Finset (boxVerts d n)) (toIsing σ) =
          (∑ ω : ConfigSpace (Sym2 (boxVerts d n)), ∑ σ : boxVerts d n → Fin 2,
            esWeight (boxGraph d n) (pOfBeta β) σ ω * (isingSpin (σ x) * isingSpin (σ y))) /
            esZ (boxGraph d n) 2 (pOfBeta β) := by
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hpottsProb σ, div_mul_eq_mul_div, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun ω _ => ?_
      congr 1
      rw [spinProd, Finset.prod_pair hxy, hspin_toIsing σ x, hspin_toIsing σ y]
      ring
    simpa only [Equiv.ofBijective_apply] using hsum_eq
  rw [hpotts, esTwoPoint_eq_connProb]
  unfold connProb twoPointFun connEvent
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ω : ConfigSpace (Sym2 (boxVerts d n)) => FK.Connected (boxGraph d n) ω x y)]
  have h1 : ∑ ω ∈ Finset.univ.filter (fun ω => FK.Connected (boxGraph d n) ω x y),
      fkProb (boxGraph d n) (pOfBeta β) 2 ω =
      ∑ ω ∈ Finset.univ.filter (fun ω => FK.Connected (boxGraph d n) ω x y),
        fkProb (boxGraph d n) (pOfBeta β) 2 ω *
          ({ω | (openSub (boxGraph d n) ω).Reachable x y}).indicator (fun _ => (1 : ℝ)) ω := by
    refine Finset.sum_congr rfl fun ω hω => ?_
    have hc : ω ∈ {ω | (openSub (boxGraph d n) ω).Reachable x y} := (Finset.mem_filter.mp hω).2
    rw [Set.indicator_of_mem hc, mul_one]
  have h2 : ∑ ω ∈ Finset.univ.filter (fun ω => ¬ FK.Connected (boxGraph d n) ω x y),
      fkProb (boxGraph d n) (pOfBeta β) 2 ω *
        ({ω | (openSub (boxGraph d n) ω).Reachable x y}).indicator (fun _ => (1 : ℝ)) ω = 0 := by
    refine Finset.sum_eq_zero fun ω hω => ?_
    have hc : ω ∉ {ω | (openSub (boxGraph d n) ω).Reachable x y} := (Finset.mem_filter.mp hω).2
    rw [Set.indicator_of_notMem hc, mul_zero]
  rw [h1, h2, add_zero]

/-- Any infinite-lattice open connection between `x` and `y` takes place inside `box d N` for
sufficiently large `N`. -/
lemma connected_iff_exists_boxConnEvent (x y : Site d) (ω : ConfigSpace (Sym2 (Site d))) :
    StatMech.Lattice.Connected d ω x y ↔
      ∃ (N : ℕ) (hx : x ∈ box d N) (hy : y ∈ box d N),
        ω ∈ boxConnEvent d N ⟨x, hx⟩ ⟨y, hy⟩ := by
  constructor
  · rintro ⟨p⟩
    let S : Finset (Site d) := p.support.toFinset
    obtain ⟨N, hN⟩ := finite_subset_box (S : Set (Site d)) S.finite_toSet
    have hmem : ∀ v ∈ p.support, v ∈ box d N := fun v hv => hN (List.mem_toFinset.mpr hv)
    have hx : x ∈ box d N := hmem x p.start_mem_support
    have hy : y ∈ box d N := hmem y p.end_mem_support
    refine ⟨N, hx, hy, ?_⟩
    change (openSub (boxGraph d N) (boxRestrict d N ω)).Reachable ⟨x, hx⟩ ⟨y, hy⟩
    have hlift : ∀ {a b : Site d} (q : (openSubgraph d ω).Walk a b),
        (∀ v ∈ q.support, v ∈ box d N) →
        ∀ (ha : a ∈ box d N) (hb : b ∈ box d N),
          (openSub (boxGraph d N) (boxRestrict d N ω)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b q
      induction q with
      | nil => intro _ ha hb; exact SimpleGraph.Reachable.refl _
      | @cons u v w huv q ih =>
        intro hsup hu hw
        have hv : v ∈ box d N := hsup v (by simp [SimpleGraph.Walk.support_cons])
        have hadj : (openSub (boxGraph d N) (boxRestrict d N ω)).Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
          ⟨huv.1, huv.2⟩
        exact hadj.reachable.trans
          (ih (fun z hz => hsup z (by simp [SimpleGraph.Walk.support_cons, hz])) hv hw)
    exact hlift p hmem hx hy
  · rintro ⟨N, hx, hy, hconn⟩
    exact boxConnEvent_subset_connected d N ⟨x, hx⟩ ⟨y, hy⟩ hconn

/-- Infinite-volume Edwards–Sokal domination: for `β > 0` and `x ≠ y`,
`ϕ^{free}_{pOfBeta β, 2}(x ↔ y) ≤ ⟨σ_x σ_y⟩^{free}_β`. -/
theorem freeIV_twoPoint_le_freeTwoPoint {β : ℝ} (hβ : 0 < β)
    (hp : 0 < pOfBeta β) (hp1 : pOfBeta β < 1) {x y : Site d} (hxy : x ≠ y) :
    infiniteTwoPointReal
        (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _) x y ≤
      freeTwoPoint d β x y := by
  set μ := (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
    Measure (ConfigSpace (Sym2 (Site d)))) with hμ
  obtain ⟨N₀, hN₀⟩ := finite_subset_box (({x, y} : Finset (Site d)) : Set (Site d))
    ({x, y} : Finset (Site d)).finite_toSet
  have hx₀ : x ∈ box d N₀ := hN₀ (by simp)
  have hy₀ : y ∈ box d N₀ := hN₀ (by simp)
  let Ev : ℕ → Set (ConfigSpace (Sym2 (Site d))) := fun k =>
    boxConnEvent d (N₀ + k)
      ⟨x, box_mono d (Nat.le_add_right N₀ k) hx₀⟩
      ⟨y, box_mono d (Nat.le_add_right N₀ k) hy₀⟩
  have hEv_mono : Monotone Ev := by
    intro k l hkl ω hω
    let f : openSub (boxGraph d (N₀ + k)) (boxRestrict d (N₀ + k) ω) →g
        openSub (boxGraph d (N₀ + l)) (boxRestrict d (N₀ + l) ω) :=
      { toFun := boxVertInclLE d (Nat.add_le_add_left hkl N₀)
        map_rel' := fun {u v} huv => ⟨huv.1, huv.2⟩ }
    exact hω.map f
  have hEv_iUnion : (⋃ k, Ev k) = {ω | StatMech.Lattice.Connected d ω x y} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Ev]
    constructor
    · rintro ⟨k, hk⟩
      exact boxConnEvent_subset_connected d (N₀ + k) _ _ hk
    · intro hc
      rw [connected_iff_exists_boxConnEvent] at hc
      obtain ⟨N, hxN, hyN, hconn⟩ := hc
      refine ⟨N, ?_⟩
      let f : openSub (boxGraph d N) (boxRestrict d N ω) →g
          openSub (boxGraph d (N₀ + N)) (boxRestrict d (N₀ + N) ω) :=
        { toFun := boxVertInclLE d (Nat.le_add_left N N₀)
          map_rel' := fun {u v} huv => ⟨huv.1, huv.2⟩ }
      exact hconn.map f
  have hEv_bound : ∀ k : ℕ, μ.real (Ev k) ≤ freeTwoPoint d β x y := by
    intro k
    let N := N₀ + k
    have hxN : x ∈ box d N := box_mono d (Nat.le_add_right N₀ k) hx₀
    have hyN : y ∈ box d N := box_mono d (Nat.le_add_right N₀ k) hy₀
    have hlim := fk_free_infinite_measure (d := d) N hp hp1
      (connEvent_isIncreasing (boxGraph d N) ⟨x, hxN⟩ ⟨y, hyN⟩)
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop N] with m hNm
    have hxm : x ∈ box d m := box_mono d hNm hxN
    have hym : y ∈ box d m := box_mono d hNm hyN
    have hsub_ev : boxConnEvent d N ⟨x, hxN⟩ ⟨y, hyN⟩ ⊆ boxConnEvent d m ⟨x, hxm⟩ ⟨y, hym⟩ := by
      intro ω hω
      let f : openSub (boxGraph d N) (boxRestrict d N ω) →g
          openSub (boxGraph d m) (boxRestrict d m ω) :=
        { toFun := boxVertInclLE d hNm
          map_rel' := fun {u v} huv => ⟨huv.1, huv.2⟩ }
      exact hω.map f
    calc
      (freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
          (boxConnEvent d N ⟨x, hxN⟩ ⟨y, hyN⟩) ≤
          (freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
            (boxConnEvent d m ⟨x, hxm⟩ ⟨y, hym⟩) := measureReal_mono hsub_ev
      _ = twoPointFun (boxGraph d m) (pOfBeta β) 2 ⟨x, hxm⟩ ⟨y, hym⟩ :=
          freeFiniteMeasure_real_boxConnEvent d m hp hp1 (by norm_num) ⟨x, hxm⟩ ⟨y, hym⟩
      _ = freeBoxTwoPoint d m β x y :=
          (freeBoxTwoPoint_eq_twoPointFun m hβ ⟨x, hxm⟩ ⟨y, hym⟩
            (fun h => hxy (congrArg Subtype.val h))).symm
      _ ≤ freeTwoPoint d β x y := by
          apply freeBoxTwoPoint_le_freeTwoPoint β hβ.le m x y
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [Ising.mem_boxFinset]
          rcases hz with rfl | rfl <;> assumption
  have htend_u := tendsto_measure_iUnion_atTop (μ := μ) hEv_mono
  rw [hEv_iUnion] at htend_u
  have htend_real : Tendsto (fun k => μ.real (Ev k)) atTop
      (nhds (infiniteTwoPointReal μ x y)) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp htend_u
  exact le_of_tendsto htend_real (Filter.Eventually.of_forall hEv_bound)

/-- Positivity of `Ising.betaC d` in every dimension `d ≥ 2`. -/
lemma ising_betaC_pos_of_two_le (hd : 2 ≤ d) : 0 < Ising.betaC d := by
  rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le hd]
  obtain ⟨hpos, _, _⟩ := IsingFK.ising_transition_at_fkPc_of_two_le hd
  rw [IsingFK.isingFK_betaC_eq_fkPc_of_two_le hd]
  simpa [IsingFK.pToBeta_two] using hpos

/-- The FK parameter `pOfBeta (Ising.betaC d)` lies strictly in `(0, 1)` for `d ≥ 2`. -/
lemma pOfBeta_betaC_pos (hd : 2 ≤ d) : 0 < pOfBeta (Ising.betaC d) := by
  have hβ := ising_betaC_pos_of_two_le hd
  unfold pOfBeta
  have : Real.exp (-2 * Ising.betaC d) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

lemma pOfBeta_betaC_lt_one (hd : 2 ≤ d) : pOfBeta (Ising.betaC d) < 1 :=
  (pOfBeta_mem_Ico (Ising.betaC d) (ising_betaC_pos_of_two_le hd).le).2

/-- **Absence of critical percolation for the free `q = 2` FK measure (`d ≥ 3`):**
at `p = pOfBeta (Ising.betaC d)`, `ϕ^{free}_{p, 2}(0 ↔ ∞) = 0`. -/
theorem freeInfiniteVolume_percolation_eq_zero_at_betaC (hd : 2 < d) :
    (freeInfiniteVolume d (pOfBeta_betaC_pos (by omega : 2 ≤ d))
        (pOfBeta_betaC_lt_one (by omega : 2 ≤ d)) (by norm_num : (0 : ℝ) < 2) :
      Measure (ConfigSpace (Sym2 (Site d)))).real (percolationEvent d) = 0 := by
  have hβ : 0 < Ising.betaC d := ising_betaC_pos_of_two_le (by omega)
  have hp : 0 < pOfBeta (Ising.betaC d) := pOfBeta_betaC_pos (by omega)
  have hp1 : pOfBeta (Ising.betaC d) < 1 := pOfBeta_betaC_lt_one (by omega)
  set μ := (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
    Measure (ConfigSpace (Sym2 (Site d)))) with hμ
  by_contra hne
  have hpos : 0 < μ.real (percolationEvent d) :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
  have hti : IsTranslationInvariant (G := Multiplicative (Site d)) μ :=
    bdp_freeIV_isTranslationInvariant hp hp1
  have hTI_cl : ∀ x : Site d,
      μ.real (clusterInfiniteEvent d x) = μ.real (clusterInfiniteEvent d (origin d)) := by
    intro x
    rw [← shift_preimage_percolationEvent x]
    exact fmc_real_preimage_shift hti (Multiplicative.ofAdd (-x))
      (measurableSet_percolationEvent_local d)
  obtain ⟨c, hcpos, hc⟩ := infiniteTwoPoint_uniform_pos_of_fkg_unique μ
    (fun x => freeIV_fkg_clusterInfinite hp hp1 (origin d) x)
    hTI_cl
    (freeIV_atLeastTwoInfinite_eq_zero (by omega) hp hp1)
    hpos
  let i₀ : Fin d := ⟨0, by omega⟩
  have hdecay := freeTwoPoint_axis_tendsto_zero_at_betaC hd i₀
  have hlt : ∀ᶠ r : ℕ in atTop,
      freeTwoPoint d (Ising.betaC d) (origin d) (Pi.single i₀ (-(r : ℤ))) < c :=
    (tendsto_order.mp hdecay).2 c hcpos
  obtain ⟨r, hr_pos, hr_lt⟩ := ((eventually_ge_atTop 1).and hlt).exists
  have hne_site : origin d ≠ (Pi.single i₀ (-(r : ℤ)) : Site d) := by
    intro heq
    have := congrFun heq i₀
    simp only [origin, Pi.single_eq_same] at this
    omega
  have hle1 : c ≤ infiniteTwoPointReal μ (origin d) (Pi.single i₀ (-(r : ℤ))) :=
    hc (Pi.single i₀ (-(r : ℤ)))
  have hle2 : infiniteTwoPointReal μ (origin d) (Pi.single i₀ (-(r : ℤ))) ≤
      freeTwoPoint d (Ising.betaC d) (origin d) (Pi.single i₀ (-(r : ℤ))) :=
    freeIV_twoPoint_le_freeTwoPoint hβ hp hp1 hne_site
  linarith

end FreeNoPercolation

/-! ## D. Multipoint Edwards–Sokal and strong mixing of `freeState` and `plusState` -/

section MultipointESAndMixing

variable {d : ℕ}

open Classical in
/-- Every open cluster of `ω` in `G` contains an even number of vertices of `A`. -/
def AllClustersEven {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : ConfigSpace (Sym2 V)) (A : Finset V) : Prop :=
  ∀ c : (openSub G ω).ConnectedComponent,
    Even (A.filter fun x => (openSub G ω).connectedComponentMk x = c).card

open Classical in
/-- Infinite-lattice version: for every `x ∈ A`, the number of `y ∈ A` connected to `x` in `ω` is
even. -/
def AllClustersEvenInf (d : ℕ) (A : Finset (Site d)) :
    Set (ConfigSpace (Sym2 (Site d))) :=
  {ω | ∀ x ∈ A, Even (A.filter fun y => StatMech.Lattice.Connected d ω x y).card}

open Classical in
/-- Finite-volume multipoint Edwards–Sokal identity: for every finite graph `G`, `β > 0`, and
`A : Finset V`, `⟨σ_A⟩^{free}_{G, β} = ϕ^{free}_{G, pOfBeta β, 2}(AllClustersEven G · A)`. -/
theorem isingExpectation_spinProd_eq_fk_allClustersEven
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {β : ℝ} (_hβ : 0 < β) (A : Finset V) :
    isingExpectation G β 0 (spinProd A) =
      ∑ ω : ConfigSpace (Sym2 V),
        (if AllClustersEven G ω A then (1 : ℝ) else 0) * fkProb G (pOfBeta β) 2 ω := by
  classical
  have hspin_toIsing : ∀ (σ : V → Fin 2) (z : V), spin (toIsing σ) z = -isingSpin (σ z) := by
    intro σ z
    have h : σ z = 0 ∨ σ z = 1 := by omega
    rcases h with h | h <;> simp [toIsing, spin, isingSpin, finTwoEquiv, h]
  -- Step 1: rewrite `isingExpectation` through the Edwards–Sokal coupling
  have hES : isingExpectation G β 0 (spinProd A) =
      (∑ ω : ConfigSpace (Sym2 V), ∑ σ : V → Fin 2,
          esWeight G (pOfBeta β) σ ω * ∏ x ∈ A, (-isingSpin (σ x))) /
        esZ G 2 (pOfBeta β) := by
    unfold isingExpectation
    rw [← (Equiv.ofBijective _ (toIsing_bijective (V := V))).sum_comp,
      Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hprob : isingProb G β 0 (toIsing σ) =
        (∑ ω, esWeight G (pOfBeta β) σ ω) / esZ G 2 (pOfBeta β) := by
      rw [isingProb_eq_pottsProb G β (2 * β) 1 (by ring) σ]
      have hmarg := edwardsSokal_firstMarginal G 2 (2 * β) 1 σ
      have hp_eq : 1 - Real.exp (-(2 * β * 1)) = pOfBeta β := by unfold pOfBeta; ring_nf
      rw [hp_eq] at hmarg
      exact hmarg.symm
    rw [Equiv.ofBijective_apply, hprob, div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun ω _ => ?_
    congr 1
    unfold spinProd
    exact Finset.prod_congr rfl fun x _ => hspin_toIsing σ x
  -- Step 2: evaluate the inner spin sum for each fixed `ω`
  have hinner : ∀ ω : ConfigSpace (Sym2 V),
      (∑ σ : V → Fin 2, esWeight G (pOfBeta β) σ ω * ∏ x ∈ A, (-isingSpin (σ x))) =
        (if AllClustersEven G ω A then (1 : ℝ) else 0) * fkWeight G (pOfBeta β) 2 ω := by
    intro ω
    rw [esWeight_spinsum_factor]
    let C := (openSub G ω).ConnectedComponent
    let cnt : C → ℕ := fun c => (A.filter fun x => (openSub G ω).connectedComponentMk x = c).card
    have hsum_equiv :
        (∑ σ : V → Fin 2, (if ConstOnOpen G ω σ then (1 : ℝ) else 0) *
            ∏ x ∈ A, (-isingSpin (σ x))) =
          ∑ τ : C → Fin 2, ∏ c : C, (-isingSpin (τ c)) ^ (cnt c) := by
      have hite : ∀ σ : V → Fin 2,
          (if ConstOnOpen G ω σ then (1 : ℝ) else 0) * ∏ x ∈ A, (-isingSpin (σ x)) =
            if ConstOnOpen G ω σ then ∏ x ∈ A, (-isingSpin (σ x)) else 0 := by
        intro σ; split <;> simp
      simp_rw [hite]
      rw [← Finset.sum_filter]
      have h1 :
          (∑ σ ∈ Finset.univ.filter (fun σ : V → Fin 2 => ConstOnOpen G ω σ),
              ∏ x ∈ A, (-isingSpin (σ x))) =
            ∑ σ : {σ : V → Fin 2 // ConstOnOpen G ω σ}, ∏ x ∈ A, (-isingSpin (σ.1 x)) :=
        Finset.sum_subtype (p := fun σ : V → Fin 2 => ConstOnOpen G ω σ)
          (Finset.univ.filter (fun σ : V → Fin 2 => ConstOnOpen G ω σ))
          (fun _ => by simp) (fun σ : V → Fin 2 => ∏ x ∈ A, (-isingSpin (σ x)))
      rw [h1, ← (constOnOpenEquiv G ω).sum_comp]
      refine Finset.sum_congr rfl fun τ _ => ?_
      change (∏ x ∈ A, (-isingSpin (τ ((openSub G ω).connectedComponentMk x)))) =
        ∏ c : C, (-isingSpin (τ c)) ^ (cnt c)
      rw [← Finset.prod_fiberwise_of_maps_to
        (g := fun x : V => (openSub G ω).connectedComponentMk x)
        (t := (Finset.univ : Finset C)) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun c _ => ?_
      have hconst : ∀ x ∈ A.filter (fun x => (openSub G ω).connectedComponentMk x = c),
          -isingSpin (τ ((openSub G ω).connectedComponentMk x)) = -isingSpin (τ c) := by
        intro x hx; rw [(Finset.mem_filter.mp hx).2]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    rw [hsum_equiv, ← Fintype.prod_sum (fun c b => (-isingSpin b) ^ (cnt c))]
    have hterm : ∀ c : C,
        (∑ b : Fin 2, (-isingSpin b) ^ (cnt c)) = if Even (cnt c) then (2 : ℝ) else 0 := by
      intro c
      rw [Fin.sum_univ_two]
      simp only [isingSpin, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        neg_neg, one_pow]
      by_cases he : Even (cnt c)
      · rw [ite_eq_left he, he.neg_one_pow]; norm_num
      · rw [ite_eq_right he, (Nat.not_even_iff_odd.mp he).neg_one_pow]; norm_num
    simp_rw [hterm]
    by_cases hall : AllClustersEven G ω A
    · rw [ite_eq_left hall, one_mul]
      have hprod : (∏ c : C, if Even (cnt c) then (2 : ℝ) else 0) = (2 : ℝ) ^ numClusters G ω := by
        calc
          _ = ∏ _c : C, (2 : ℝ) := Finset.prod_congr rfl fun c _ => ite_eq_left (hall c)
          _ = (2 : ℝ) ^ Fintype.card C := by rw [Finset.prod_const, Finset.card_univ]
          _ = (2 : ℝ) ^ numClusters G ω := rfl
      rw [hprod]; unfold fkWeight; ring
    · rw [ite_eq_right hall, zero_mul]
      simp only [AllClustersEven, not_forall] at hall
      obtain ⟨c, hc⟩ := hall
      have hprod : (∏ c : C, if Even (cnt c) then (2 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ c) (ite_eq_right hc)
      rw [hprod, mul_zero]
  rw [hES]
  simp_rw [hinner]
  rw [esZ_eq_fkZ, Nat.cast_ofNat, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  unfold fkProb; ring

/-- If `x` is not connected in `x + Λ_R` to `x + ∂Λ_R` (`R ≥ 1`), then every site connected to `x`
in the entire lattice lies in `x + Λ_R`, and the connection already holds inside `x + Λ_R`. -/
lemma connected_stays_in_shiftedBox_of_not_siteBoxBdryConn {R : ℕ} (hR : 1 ≤ R)
    {x : Site d} {ω : ConfigSpace (Sym2 (Site d))} (hnot : ω ∉ siteBoxBdryConn d R x)
    {y : Site d} (hconn : StatMech.Lattice.Connected d ω x y) :
    ∃ hy : y ∈ shiftedBox d R x,
      (openSub (boxGraph d R) (boxRestrict d R (shift (Multiplicative.ofAdd (-x)) ω))).Reachable
        (IsingFK.boxOrigin d R) ⟨y - x, hy⟩ := by
  have hsm : ∀ w : Site d, (Multiplicative.ofAdd (-x))⁻¹ • w = x + w := by
    intro w; funext i
    rw [StatMech.Percolation.smul_site_apply]
    change Multiplicative.toAdd (Multiplicative.ofAdd (-x))⁻¹ i + w i = x i + w i
    rw [← ofAdd_neg, neg_neg, toAdd_ofAdd]
  let g : openSubgraph d ω →g openSubgraph d (shift (Multiplicative.ofAdd (-x)) ω) :=
    { toFun := fun u => u - x
      map_rel' := fun {u v} huv => by
        refine ⟨?_, ?_⟩
        · have huv1 : (hypercubicLattice d).Adj u v := huv.1
          rw [hypercubicLattice_adj] at huv1 ⊢
          convert huv1 using 1
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.sub_apply]; ring_nf
        · simp only [shift_apply, StatMech.Percolation.smul_sym2_mk, hsm]
          have hu : x + (u - x) = u := by abel
          have hv : x + (v - x) = v := by abel
          rw [hu, hv]; exact huv.2 }
  have hconn_s : StatMech.Lattice.Connected d (shift (Multiplicative.ofAdd (-x)) ω)
      (Percolation.origin d) (y - x) := by
    have hm : (openSubgraph d (shift (Multiplicative.ofAdd (-x)) ω)).Reachable (x - x) (y - x) :=
      hconn.map g
    have h0 : x - x = Percolation.origin d := by funext i; simp [Percolation.origin]
    rwa [h0] at hm
  obtain ⟨p⟩ := hconn_s
  have hall_in : ∀ v ∈ p.support, v ∈ box d R := by
    intro v hv
    by_contra hout
    apply hnot
    change shift (Multiplicative.ofAdd (-x)) ω ∈ boxBdryConnEvent d R
    have hreach_v : StatMech.Lattice.Connected d (shift (Multiplicative.ofAdd (-x)) ω)
        (Percolation.origin d) v := ⟨p.takeUntil v hv⟩
    exact boxBdryConn_of_crossing R hR (shift (Multiplicative.ofAdd (-x)) ω) hout hreach_v
  have hy_in : y - x ∈ box d R := hall_in (y - x) p.end_mem_support
  refine ⟨hy_in, ?_⟩
  have hlift : ∀ {a b : Site d}
      (q : (openSubgraph d (shift (Multiplicative.ofAdd (-x)) ω)).Walk a b),
      (∀ v ∈ q.support, v ∈ box d R) →
      ∀ (ha : a ∈ box d R) (hb : b ∈ box d R),
        (openSub (boxGraph d R) (boxRestrict d R (shift (Multiplicative.ofAdd (-x)) ω))).Reachable
          ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b q
    induction q with
    | nil => intro _ ha hb; exact SimpleGraph.Reachable.refl _
    | @cons u v w huv q ih =>
      intro hsup hu hw
      have hv : v ∈ box d R := hsup v (by simp [SimpleGraph.Walk.support_cons])
      have hadj : (openSub (boxGraph d R)
          (boxRestrict d R (shift (Multiplicative.ofAdd (-x)) ω))).Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
        ⟨huv.1, huv.2⟩
      exact hadj.reachable.trans
        (ih (fun z hz => hsup z (by simp [SimpleGraph.Walk.support_cons, hz])) hv hw)
  exact hlift p hall_in (IsingFK.boxOrigin d R).2 hy_in

/-- Clopen box-level approximation to `AllClustersEvenInf d A`:
`AllClustersEven` holds inside `Λ_{N + R}` and no vertex of `A` reaches `x + ∂Λ_R`. -/
noncomputable def allClustersEvenBoxGood (d N R : ℕ) (A : Finset (Site d)) :
    Set (ConfigSpace (Sym2 (Site d))) :=
  boxRestrict d (N + R) ⁻¹'
      {η | AllClustersEven (boxGraph d (N + R)) η (boxSpinSupport d (N + R) A)} ∩
    (⋃ x ∈ A, siteBoxBdryConn d R x)ᶜ

lemma allClustersEvenBoxGood_isClopen (d N R : ℕ) (A : Finset (Site d)) :
    IsClopen (allClustersEvenBoxGood d N R A) :=
  (isClopen_boxRestrict_preimage (N + R) _).inter
    (Set.Finite.isClopen_biUnion A.finite_toSet fun x _ => siteBoxBdryConn_isClopen d R x).compl

lemma allClustersEvenBoxGood_mem_cylinders (d N R : ℕ) (A : Finset (Site d)) :
    allClustersEvenBoxGood d N R A ∈ measurableCylinders (fun _ : Sym2 (Site d) => Bool) := by
  classical
  have h1 : boxRestrict d (N + R) ⁻¹'
      {η | AllClustersEven (boxGraph d (N + R)) η (boxSpinSupport d (N + R) A)} ∈
      measurableCylinders (fun _ : Sym2 (Site d) => Bool) := by
    rw [mem_measurableCylinders]
    let F : Finset (Sym2 (Site d)) := Finset.univ.image (edgeIncl d (N + R))
    let proj : (↥F → Bool) → ConfigSpace (Sym2 (boxVerts d (N + R))) :=
      fun τ eb => τ ⟨edgeIncl d (N + R) eb, Finset.mem_image_of_mem _ (Finset.mem_univ eb)⟩
    refine ⟨F, proj ⁻¹' {η | AllClustersEven (boxGraph d (N + R)) η (boxSpinSupport d (N + R) A)},
      MeasurableSet.of_discrete, ?_⟩
    ext ω
    simp only [Set.mem_preimage, mem_cylinder, Set.mem_ofPred_eq]
    have : proj (F.restrict ω) = boxRestrict d (N + R) ω := by funext eb; rfl
    rw [this]
  have h2 : (⋃ x ∈ A, siteBoxBdryConn d R x) ∈
      measurableCylinders (fun _ : Sym2 (Site d) => Bool) := by
    have hsingle : ∀ x : Site d,
        siteBoxBdryConn d R x ∈ measurableCylinders (fun _ : Sym2 (Site d) => Bool) := by
      intro x
      obtain ⟨M, S, _, hEq⟩ := siteBoxBdryConn_eq_boxRestrict d R x
      rw [hEq, mem_measurableCylinders]
      let F : Finset (Sym2 (Site d)) := Finset.univ.image (edgeIncl d M)
      let proj : (↥F → Bool) → ConfigSpace (Sym2 (boxVerts d M)) :=
        fun τ eb => τ ⟨edgeIncl d M eb, Finset.mem_image_of_mem _ (Finset.mem_univ eb)⟩
      refine ⟨F, proj ⁻¹' S, MeasurableSet.of_discrete, ?_⟩
      ext ω
      simp only [Set.mem_preimage, mem_cylinder]
      have : proj (F.restrict ω) = boxRestrict d M ω := by funext eb; rfl
      rw [this]
    have hbi : (⋃ x ∈ A, siteBoxBdryConn d R x) =
        ⋃ x ∈ (A : Set (Site d)), siteBoxBdryConn d R x := rfl
    clear h1
    induction A using Finset.induction with
    | empty =>
      have : (⋃ x ∈ (∅ : Finset (Site d)), siteBoxBdryConn d R x) = ∅ := by ext ω; simp
      rw [this]
      exact empty_mem_measurableCylinders _
    | @insert x A hx ih =>
      have : (⋃ y ∈ insert x A, siteBoxBdryConn d R y) =
          siteBoxBdryConn d R x ∪ ⋃ y ∈ A, siteBoxBdryConn d R y := by
        ext ω; simp
      rw [this]
      exact union_mem_measurableCylinders (hsingle x) (ih rfl)
  exact inter_mem_measurableCylinders h1 (compl_mem_measurableCylinders h2)

/-- Outside the boundary-escape event `⋃ x ∈ A, siteBoxBdryConn d R x`, connectivity between
vertices of `A ⊆ box d N` agrees across `boxGraph d (N + R)`, `boxGraph d m` (`m ≥ N + R`), and
the full lattice `ℤ^d`. -/
lemma connected_eq_of_not_bad {N R m : ℕ} (hR : 1 ≤ R) (hm : N + R ≤ m)
    {A : Finset (Site d)} (hA : (A : Set (Site d)) ⊆ box d N)
    {ω : ConfigSpace (Sym2 (Site d))} (hgood : ω ∉ ⋃ x ∈ A, siteBoxBdryConn d R x)
    {x y : Site d} (hx : x ∈ A) (hy : y ∈ A) :
    (StatMech.Lattice.Connected d ω x y ↔
      FK.Connected (boxGraph d (N + R)) (boxRestrict d (N + R) ω)
        ⟨x, box_mono d (Nat.le_add_right N R) (hA hx)⟩
        ⟨y, box_mono d (Nat.le_add_right N R) (hA hy)⟩) ∧
    (StatMech.Lattice.Connected d ω x y ↔
      FK.Connected (boxGraph d m) (boxRestrict d m ω)
        ⟨x, box_mono d ((Nat.le_add_right N R).trans hm) (hA hx)⟩
        ⟨y, box_mono d ((Nat.le_add_right N R).trans hm) (hA hy)⟩) := by
  have hnotx : ω ∉ siteBoxBdryConn d R x := fun h =>
    hgood (Set.mem_biUnion hx h)
  have htoBox : StatMech.Lattice.Connected d ω x y →
      FK.Connected (boxGraph d (N + R)) (boxRestrict d (N + R) ω)
        ⟨x, box_mono d (Nat.le_add_right N R) (hA hx)⟩
        ⟨y, box_mono d (Nat.le_add_right N R) (hA hy)⟩ := by
    intro hconn
    obtain ⟨hyS, hreachR⟩ := connected_stays_in_shiftedBox_of_not_siteBoxBdryConn hR hnotx hconn
    have hshift_sub : ∀ u : boxVerts d R, x + u.1 ∈ box d (N + R) := by
      intro u k
      have hxN : (x k).natAbs ≤ N := hA hx k
      have huR : (u.1 k).natAbs ≤ R := u.2 k
      change (x k + u.1 k).natAbs ≤ N + R
      calc (x k + u.1 k).natAbs ≤ (x k).natAbs + (u.1 k).natAbs := Int.natAbs_add_le _ _
        _ ≤ N + R := Nat.add_le_add hxN huR
    have hsm : ∀ w : Site d, (Multiplicative.ofAdd (-x))⁻¹ • w = x + w := by
      intro w; funext i
      rw [StatMech.Percolation.smul_site_apply]
      change Multiplicative.toAdd (Multiplicative.ofAdd (-x))⁻¹ i + w i = x i + w i
      rw [← ofAdd_neg, neg_neg, toAdd_ofAdd]
    let f : openSub (boxGraph d R)
        (boxRestrict d R (shift (Multiplicative.ofAdd (-x)) ω)) →g
        openSub (boxGraph d (N + R)) (boxRestrict d (N + R) ω) :=
      { toFun := fun u => ⟨x + u.1, hshift_sub u⟩
        map_rel' := fun {u v} huv => by
          refine ⟨?_, ?_⟩
          · change (hypercubicLattice d).Adj (x + u.1) (x + v.1)
            rw [hypercubicLattice_adj]
            have h1 : (hypercubicLattice d).Adj u.1 v.1 := huv.1
            rw [hypercubicLattice_adj] at h1
            convert h1 using 1
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Pi.add_apply]; ring_nf
          · have h2 := huv.2
            simp only [boxRestrict, edgeIncl, Sym2.map_mk, shift_apply,
              StatMech.Percolation.smul_sym2_mk, hsm] at h2 ⊢
            exact h2 }
    have hm := hreachR.map f
    have heq1 : f (IsingFK.boxOrigin d R) = ⟨x, box_mono d (Nat.le_add_right N R) (hA hx)⟩ := by
      apply Subtype.ext
      change x + Percolation.origin d = x
      funext i; simp [Percolation.origin]
    have heq2 : f ⟨y - x, hyS⟩ = ⟨y, box_mono d (Nat.le_add_right N R) (hA hy)⟩ := by
      apply Subtype.ext; change x + (y - x) = y; abel
    rwa [heq1, heq2] at hm
  have hNR_to_m :
      FK.Connected (boxGraph d (N + R)) (boxRestrict d (N + R) ω)
          ⟨x, box_mono d (Nat.le_add_right N R) (hA hx)⟩
          ⟨y, box_mono d (Nat.le_add_right N R) (hA hy)⟩ →
        FK.Connected (boxGraph d m) (boxRestrict d m ω)
          ⟨x, box_mono d ((Nat.le_add_right N R).trans hm) (hA hx)⟩
          ⟨y, box_mono d ((Nat.le_add_right N R).trans hm) (hA hy)⟩ := by
    intro h
    let f : openSub (boxGraph d (N + R)) (boxRestrict d (N + R) ω) →g
        openSub (boxGraph d m) (boxRestrict d m ω) :=
      { toFun := boxVertInclLE d hm
        map_rel' := fun {u v} huv => ⟨huv.1, huv.2⟩ }
    exact h.map f
  have hm_to_inf :
      FK.Connected (boxGraph d m) (boxRestrict d m ω)
          ⟨x, box_mono d ((Nat.le_add_right N R).trans hm) (hA hx)⟩
          ⟨y, box_mono d ((Nat.le_add_right N R).trans hm) (hA hy)⟩ →
        StatMech.Lattice.Connected d ω x y :=
    fun h => boxConnEvent_subset_connected d m _ _ h
  have hNR_to_inf :
      FK.Connected (boxGraph d (N + R)) (boxRestrict d (N + R) ω)
          ⟨x, box_mono d (Nat.le_add_right N R) (hA hx)⟩
          ⟨y, box_mono d (Nat.le_add_right N R) (hA hy)⟩ →
        StatMech.Lattice.Connected d ω x y :=
    fun h => boxConnEvent_subset_connected d (N + R) _ _ h
  exact ⟨⟨htoBox, hNR_to_inf⟩, ⟨fun h => hNR_to_m (htoBox h), hm_to_inf⟩⟩

open Classical in
/-- Equivalence between `AllClustersEven` on a box and the pointwise cluster-parity predicate on
`A`. -/
lemma allClustersEven_box_iff_pointwise (m : ℕ) {A : Finset (Site d)}
    (hA : (A : Set (Site d)) ⊆ box d m) (ω : ConfigSpace (Sym2 (Site d))) :
    AllClustersEven (boxGraph d m) (boxRestrict d m ω) (boxSpinSupport d m A) ↔
      ∀ (x : Site d) (hx : x ∈ A), Even (A.filter fun y =>
        ∃ hy : y ∈ box d m,
          FK.Connected (boxGraph d m) (boxRestrict d m ω) ⟨x, hA hx⟩ ⟨y, hy⟩).card := by
  classical
  constructor
  · intro hall x hx
    have hcard :
        (A.filter fun y => ∃ hy : y ∈ box d m,
            FK.Connected (boxGraph d m) (boxRestrict d m ω) ⟨x, hA hx⟩ ⟨y, hy⟩).card =
          ((boxSpinSupport d m A).filter fun z =>
            (openSub (boxGraph d m) (boxRestrict d m ω)).connectedComponentMk z =
              (openSub (boxGraph d m) (boxRestrict d m ω)).connectedComponentMk
                ⟨x, hA hx⟩).card := by
      refine Finset.card_bij (fun y hy => ⟨y, hA (Finset.mem_filter.mp hy).1⟩) ?_ ?_ ?_
      · intro y hy
        obtain ⟨hyA, _, hconn⟩ := Finset.mem_filter.mp hy
        simp only [Finset.mem_filter, boxSpinSupport, Finset.mem_univ, true_and]
        exact ⟨hyA, SimpleGraph.ConnectedComponent.eq.mpr hconn.symm⟩
      · intro y₁ _ y₂ _ heq; exact congrArg Subtype.val heq
      · intro z hz
        simp only [Finset.mem_filter, boxSpinSupport, Finset.mem_univ, true_and] at hz
        refine ⟨z.1, ?_, Subtype.ext rfl⟩
        exact Finset.mem_filter.mpr ⟨hz.1, z.2, (SimpleGraph.ConnectedComponent.eq.mp hz.2).symm⟩
    rw [hcard]
    exact hall ((openSub (boxGraph d m) (boxRestrict d m ω)).connectedComponentMk ⟨x, hA hx⟩)
  · intro hpt c
    by_cases hne : ((boxSpinSupport d m A).filter fun z =>
        (openSub (boxGraph d m) (boxRestrict d m ω)).connectedComponentMk z = c).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      simp only [Finset.mem_filter, boxSpinSupport, Finset.mem_univ, true_and] at hx₀
      obtain ⟨hx₀A, rfl⟩ := hx₀
      have hcard :
          ((boxSpinSupport d m A).filter fun z =>
              (openSub (boxGraph d m) (boxRestrict d m ω)).connectedComponentMk z =
                (openSub (boxGraph d m) (boxRestrict d m ω)).connectedComponentMk x₀).card =
            (A.filter fun y => ∃ hy : y ∈ box d m,
              FK.Connected (boxGraph d m) (boxRestrict d m ω) ⟨x₀.1, hA hx₀A⟩ ⟨y, hy⟩).card := by
        refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
        · intro z hz
          simp only [Finset.mem_filter, boxSpinSupport, Finset.mem_univ, true_and] at hz
          exact Finset.mem_filter.mpr
            ⟨hz.1, z.2, (SimpleGraph.ConnectedComponent.eq.mp hz.2).symm⟩
        · intro z₁ _ z₂ _ heq; exact Subtype.ext heq
        · intro y hy
          obtain ⟨hyA, hybox, hconn⟩ := Finset.mem_filter.mp hy
          refine ⟨⟨y, hybox⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, boxSpinSupport, Finset.mem_univ, true_and]
          exact ⟨hyA, SimpleGraph.ConnectedComponent.eq.mpr hconn.symm⟩
      rw [hcard]
      exact hpt x₀.1 hx₀A
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact ⟨0, rfl⟩

/-- Outside `⋃ x ∈ A, siteBoxBdryConn d R x`, the `Λ_{N+R}`, `Λ_m` (`m ≥ N + R`), and infinite
`AllClustersEven` predicates all agree. -/
lemma allClustersEven_agree_of_not_bad {N R m : ℕ} (hR : 1 ≤ R) (hm : N + R ≤ m)
    {A : Finset (Site d)} (hA : (A : Set (Site d)) ⊆ box d N)
    {ω : ConfigSpace (Sym2 (Site d))} (hgood : ω ∉ ⋃ x ∈ A, siteBoxBdryConn d R x) :
    (ω ∈ AllClustersEvenInf d A ↔
      AllClustersEven (boxGraph d (N + R)) (boxRestrict d (N + R) ω)
        (boxSpinSupport d (N + R) A)) ∧
    (ω ∈ AllClustersEvenInf d A ↔
      AllClustersEven (boxGraph d m) (boxRestrict d m ω)
        (boxSpinSupport d m A)) := by
  classical
  have hANR : (A : Set (Site d)) ⊆ box d (N + R) := hA.trans (box_mono d (Nat.le_add_right N R))
  have hAm : (A : Set (Site d)) ⊆ box d m := hANR.trans (box_mono d hm)
  rw [allClustersEven_box_iff_pointwise (N + R) hANR ω,
    allClustersEven_box_iff_pointwise m hAm ω]
  constructor
  · refine forall₂_congr fun x hx => ?_
    apply Iff.of_eq; congr 2; ext y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hy, hconn⟩
      exact ⟨hy, hANR hy, (connected_eq_of_not_bad hR hm hA hgood hx hy).1.mp hconn⟩
    · rintro ⟨hy, _, hconn⟩
      exact ⟨hy, (connected_eq_of_not_bad hR hm hA hgood hx hy).1.mpr hconn⟩
  · refine forall₂_congr fun x hx => ?_
    apply Iff.of_eq; congr 2; ext y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hy, hconn⟩
      exact ⟨hy, hAm hy, (connected_eq_of_not_bad hR hm hA hgood hx hy).2.mp hconn⟩
    · rintro ⟨hy, _, hconn⟩
      exact ⟨hy, (connected_eq_of_not_bad hR hm hA hgood hx hy).2.mpr hconn⟩

/-- Measurability of `AllClustersEvenInf d A`. -/
lemma measurableSet_allClustersEvenInf (d : ℕ) (A : Finset (Site d)) :
    MeasurableSet (AllClustersEvenInf d A) := by
  classical
  have heq : AllClustersEvenInf d A =
      ⋂ x ∈ A, ⋃ S ∈ A.powerset.filter (fun S => Even S.card),
        (⋂ y ∈ S, {ω : ConfigSpace (Sym2 (Site d)) | StatMech.Lattice.Connected d ω x y}) ∩
        (⋂ y ∈ A \ S,
          {ω : ConfigSpace (Sym2 (Site d)) | ¬ StatMech.Lattice.Connected d ω x y}) := by
    ext ω
    simp only [AllClustersEvenInf, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_inter_iff, Finset.mem_filter, Finset.mem_powerset, Finset.mem_sdiff]
    refine forall₂_congr fun x _ => ?_
    constructor
    · intro hev
      refine ⟨A.filter (fun y => StatMech.Lattice.Connected d ω x y),
        ⟨Finset.filter_subset _ A, hev⟩, ?_, ?_⟩
      · intro y hy; exact (Finset.mem_filter.mp hy).2
      · intro y ⟨hyA, hynot⟩ hc; exact hynot (Finset.mem_filter.mpr ⟨hyA, hc⟩)
    · rintro ⟨S, ⟨hSA, hSev⟩, h1, h2⟩
      have hSeq : A.filter (fun y => StatMech.Lattice.Connected d ω x y) = S := by
        ext y; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hyA, hc⟩
          by_contra hyS; exact h2 y ⟨hyA, hyS⟩ hc
        · intro hyS; exact ⟨hSA hyS, h1 y hyS⟩
      rwa [hSeq]
  rw [heq]
  have hconn_meas : ∀ x y : Site d,
      MeasurableSet {ω : ConfigSpace (Sym2 (Site d)) | StatMech.Lattice.Connected d ω x y} := by
    intro x y
    obtain ⟨N₀, hN₀⟩ := finite_subset_box (({x, y} : Finset (Site d)) : Set (Site d))
      ({x, y} : Finset (Site d)).finite_toSet
    have hu : {ω | StatMech.Lattice.Connected d ω x y} =
        ⋃ k : ℕ, boxConnEvent d (N₀ + k)
          ⟨x, box_mono d (Nat.le_add_right N₀ k) (hN₀ (by simp))⟩
          ⟨y, box_mono d (Nat.le_add_right N₀ k) (hN₀ (by simp))⟩ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h
        rw [connected_iff_exists_boxConnEvent] at h
        obtain ⟨N, hxN, hyN, hconn⟩ := h
        refine ⟨N, ?_⟩
        let f : openSub (boxGraph d N) (boxRestrict d N ω) →g
            openSub (boxGraph d (N₀ + N)) (boxRestrict d (N₀ + N) ω) :=
          { toFun := boxVertInclLE d (Nat.le_add_left N N₀)
            map_rel' := fun {u v} huv => ⟨huv.1, huv.2⟩ }
        exact hconn.map f
      · rintro ⟨k, hk⟩; exact boxConnEvent_subset_connected d (N₀ + k) _ _ hk
    rw [hu]
    exact MeasurableSet.iUnion fun k => measurableSet_boxConnEvent d (N₀ + k) _ _
  exact MeasurableSet.biInter A.countable_toSet fun x _ =>
    MeasurableSet.biUnion (A.powerset.filter _).countable_toSet fun S _ =>
      (MeasurableSet.biInter S.countable_toSet fun y _ => hconn_meas x y).inter
        (MeasurableSet.biInter (A \ S).countable_toSet fun y _ => (hconn_meas x y).compl)

/-- **Infinite-volume multipoint Edwards–Sokal identity under no free percolation:**
if `β > 0` and `ϕ^{free}_{pOfBeta β, 2}(0 ↔ ∞) = 0`, then for every `A : Finset (Site d)`,
`⟨σ_A⟩^{free}_β = ϕ^{free}_{pOfBeta β, 2}(AllClustersEvenInf d A)`. -/
theorem freeState_spinProd_eq_fk_allClustersEvenInf {β : ℝ} (hβ : 0 < β)
    (hp : 0 < pOfBeta β) (hp1 : pOfBeta β < 1)
    (hnoPerc : (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
        Measure (ConfigSpace (Sym2 (Site d)))).real (percolationEvent d) = 0)
    (A : Finset (Site d)) :
    (∫ ω, spinProd A ω ∂(freeState d β 0 : Measure (ConfigSpace (Site d)))) =
      (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
        Measure (ConfigSpace (Sym2 (Site d)))).real (AllClustersEvenInf d A) := by
  classical
  set μ := (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
    Measure (ConfigSpace (Sym2 (Site d)))) with hμ
  have hti : IsTranslationInvariant (G := Multiplicative (Site d)) μ :=
    bdp_freeIV_isTranslationInvariant hp hp1
  obtain ⟨N, hAN⟩ := finite_subset_box (A : Set (Site d)) A.finite_toSet
  obtain ⟨ψ, hψ_mono, hψ_conv⟩ :=
    freeInfiniteVolume_isLimit d hp hp1 (by norm_num : (0 : ℝ) < 2)
  have hfree_spin_lim := integral_freeMeasure_spinProd_tendsto_freeState d β hβ.le A
  have hfree_sub : Tendsto
      (fun k => ∫ ω, spinProd A ω ∂(freeMeasure d (ψ k) β 0 : Measure _))
      atTop (nhds (∫ ω, spinProd A ω ∂(freeState d β 0 : Measure _))) :=
    hfree_spin_lim.comp hψ_mono.tendsto_atTop
  have hbad_lim : Tendsto (fun R => μ.real (⋃ x ∈ A, siteBoxBdryConn d R x)) atTop (nhds 0) := by
    have hbdry : Tendsto (fun R => (A.card : ℝ) * μ.real (boxBdryConnEvent d R))
        atTop (nhds 0) := by
      have h0 := (boxBdryConnEvent_real_tendsto_percolation (d := d) μ).const_mul (A.card : ℝ)
      rwa [hnoPerc, mul_zero] at h0
    refine squeeze_zero (fun R => measureReal_nonneg) (fun R => ?_) hbdry
    calc
      μ.real (⋃ x ∈ A, siteBoxBdryConn d R x) ≤
          ∑ x ∈ A, μ.real (siteBoxBdryConn d R x) := measureReal_biUnion_finset_le A _
      _ = ∑ _x ∈ A, μ.real (boxBdryConnEvent d R) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          exact fmc_real_preimage_shift hti (Multiplicative.ofAdd (-x))
            (measurableSet_boxBdryConnEvent d R)
      _ = (A.card : ℝ) * μ.real (boxBdryConnEvent d R) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- Show `|LHS - RHS| ≤ 2 * μ.real (Bad R)` for every `R ≥ 1`
  have hdiff_le : ∀ R : ℕ, 1 ≤ R →
      |(∫ ω, spinProd A ω ∂(freeState d β 0 : Measure _)) - μ.real (AllClustersEvenInf d A)| ≤
        2 * μ.real (⋃ x ∈ A, siteBoxBdryConn d R x) := by
    intro R hR
    let Bad := ⋃ x ∈ A, siteBoxBdryConn d R x
    let Good := allClustersEvenBoxGood d N R A
    have hBad_clopen : IsClopen Bad :=
      Set.Finite.isClopen_biUnion A.finite_toSet fun x _ => siteBoxBdryConn_isClopen d R x
    have hGood_clopen : IsClopen Good := allClustersEvenBoxGood_isClopen d N R A
    -- On `ψ k ≥ N + R`, sandwich `freeMeasure (ψ k)` between `Good` and `Good ∪ Bad`
    have hsand_k : ∀ᶠ k in atTop,
        (freeFiniteMeasure d (ψ k) hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real Good ≤
          (∫ ω, spinProd A ω ∂(freeMeasure d (ψ k) β 0 : Measure _)) ∧
        (∫ ω, spinProd A ω ∂(freeMeasure d (ψ k) β 0 : Measure _)) ≤
          (freeFiniteMeasure d (ψ k) hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real Good +
          (freeFiniteMeasure d (ψ k) hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real Bad := by
      filter_upwards [(hψ_mono.tendsto_atTop.eventually (eventually_ge_atTop (N + R)))] with k hk
      set m := ψ k
      have hAm : (A : Set (Site d)) ⊆ box d m :=
        hAN.trans (box_mono d ((Nat.le_add_right N R).trans hk))
      have hspin_fk : (∫ ω, spinProd A ω ∂(freeMeasure d m β 0 : Measure _)) =
          (freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
            (boxRestrict d m ⁻¹'
              {η | AllClustersEven (boxGraph d m) η (boxSpinSupport d m A)}) := by
        rw [integral_freeMeasure_spinProd d m β 0 A hAm]
        change isingExpectation (boxGraph d m) β 0 (spinProd (boxSpinSupport d m A)) = _
        rw [isingExpectation_spinProd_eq_fk_allClustersEven (boxGraph d m) hβ _,
          freeFiniteMeasure_real_boxRestrictEvent m hp hp1 (by norm_num) _
            (measurableSet_boxRestrict_preimage m _)]
        refine Finset.sum_congr rfl fun η _ => ?_
        by_cases h : AllClustersEven (boxGraph d m) η (boxSpinSupport d m A) <;> simp [h]
      rw [hspin_fk]
      have hsub1 : Good ⊆
          boxRestrict d m ⁻¹' {η | AllClustersEven (boxGraph d m) η (boxSpinSupport d m A)} := by
        intro ω ⟨hNR, hnotBad⟩
        have hagree := allClustersEven_agree_of_not_bad hR hk hAN hnotBad
        exact hagree.2.mp (hagree.1.mpr hNR)
      have hsub2 :
          boxRestrict d m ⁻¹' {η | AllClustersEven (boxGraph d m) η (boxSpinSupport d m A)} ⊆
            Good ∪ Bad := by
        intro ω hm_ev
        by_cases hbad : ω ∈ Bad
        · exact Or.inr hbad
        · left
          have hagree := allClustersEven_agree_of_not_bad hR hk hAN hbad
          exact ⟨hagree.1.mp (hagree.2.mpr hm_ev), hbad⟩
      refine ⟨measureReal_mono hsub1, ?_⟩
      exact (measureReal_mono hsub2).trans (measureReal_union_le Good Bad)
    have hGood_lim := hψ_conv.tendsto_real_of_isClopen hGood_clopen
    have hBad_lim_k := hψ_conv.tendsto_real_of_isClopen hBad_clopen
    have hlim_lo : μ.real Good ≤ ∫ ω, spinProd A ω ∂(freeState d β 0 : Measure _) :=
      le_of_tendsto_of_tendsto hGood_lim hfree_sub (hsand_k.mono fun _ h => h.1)
    have hlim_hi : (∫ ω, spinProd A ω ∂(freeState d β 0 : Measure _)) ≤
        μ.real Good + μ.real Bad :=
      le_of_tendsto_of_tendsto hfree_sub (hGood_lim.add hBad_lim_k) (hsand_k.mono fun _ h => h.2)
    have hinf_lo : μ.real Good ≤ μ.real (AllClustersEvenInf d A) := by
      refine measureReal_mono fun ω ⟨hNR, hnotBad⟩ => ?_
      exact (allClustersEven_agree_of_not_bad hR le_rfl hAN hnotBad).1.mpr hNR
    have hinf_hi : μ.real (AllClustersEvenInf d A) ≤ μ.real Good + μ.real Bad := by
      have hsub : AllClustersEvenInf d A ⊆ Good ∪ Bad := by
        intro ω hinf
        by_cases hbad : ω ∈ Bad
        · exact Or.inr hbad
        · exact Or.inl ⟨(allClustersEven_agree_of_not_bad hR le_rfl hAN hbad).1.mp hinf, hbad⟩
      exact (measureReal_mono hsub).trans (measureReal_union_le Good Bad)
    rw [abs_le]
    constructor <;> linarith
  have hzero : |(∫ ω, spinProd A ω ∂(freeState d β 0 : Measure _)) -
      μ.real (AllClustersEvenInf d A)| = 0 := by
    apply le_antisymm _ (abs_nonneg _)
    refine ge_of_tendsto (by simpa using hbad_lim.const_mul (2 : ℝ)) ?_
    filter_upwards [eventually_ge_atTop 1] with R hR
    exact hdiff_le R hR
  linarith [abs_eq_zero.mp hzero]

/-- Translation invariance of `freeState` spin-product expectations under no free percolation. -/
theorem freeState_spinProd_shift_eq_of_noPercolation {β : ℝ} (hβ : 0 < β)
    (hp : 0 < pOfBeta β) (hp1 : pOfBeta β < 1)
    (hnoPerc : (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
        Measure (ConfigSpace (Sym2 (Site d)))).real (percolationEvent d) = 0)
    (g : Multiplicative (Site d)) (A : Finset (Site d)) :
    (∫ ω, spinProd A (shift g ω) ∂(freeState d β 0 : Measure (ConfigSpace (Site d)))) =
      ∫ ω, spinProd A ω ∂(freeState d β 0 : Measure (ConfigSpace (Site d))) := by
  classical
  set μ := (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
    Measure (ConfigSpace (Sym2 (Site d)))) with hμ
  have hti : IsTranslationInvariant (G := Multiplicative (Site d)) μ :=
    bdp_freeIV_isTranslationInvariant hp hp1
  have hshift_prod : ∀ ω, spinProd A (shift g ω) =
      spinProd (A.image (fun y => g⁻¹ • y)) ω := by
    intro ω
    unfold spinProd
    rw [Finset.prod_image (fun a _ b _ h => by simpa using h)]
    rfl
  simp_rw [hshift_prod]
  rw [freeState_spinProd_eq_fk_allClustersEvenInf hβ hp hp1 hnoPerc (A.image (fun y => g⁻¹ • y)),
    freeState_spinProd_eq_fk_allClustersEvenInf hβ hp hp1 hnoPerc A]
  have hpre : AllClustersEvenInf d (A.image (fun y => g⁻¹ • y)) =
      (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' AllClustersEvenInf d A := by
    ext ω
    simp only [Set.mem_preimage, AllClustersEvenInf, Set.mem_ofPred_eq, Finset.mem_image,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun x _ => ?_
    have hconn_iff : ∀ y : Site d,
        StatMech.Lattice.Connected d ω (g⁻¹ • x) (g⁻¹ • y) ↔
          StatMech.Lattice.Connected d (shift g ω) x y := by
      intro y
      have hsm_adj : ∀ u v : Site d,
          (hypercubicLattice d).Adj (g⁻¹ • u) (g⁻¹ • v) ↔ (hypercubicLattice d).Adj u v := by
        intro u v
        rw [hypercubicLattice_adj, hypercubicLattice_adj]
        suffices hsum :
            (∑ i : Fin d, ((g⁻¹ • u) i - (g⁻¹ • v) i).natAbs) =
              ∑ i : Fin d, (u i - v i).natAbs by
          rw [hsum]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        rw [StatMech.Percolation.smul_site_apply, StatMech.Percolation.smul_site_apply]
        ring
      let f : openSubgraph d (shift g ω) →g openSubgraph d ω :=
        { toFun := fun u => g⁻¹ • u
          map_rel' := fun {u v} huv =>
            ⟨(hsm_adj u v).mpr huv.1, by simpa [shift_apply, smul_sym2_mk] using huv.2⟩ }
      let f' : openSubgraph d ω →g openSubgraph d (shift g ω) :=
        { toFun := fun u => g • u
          map_rel' := fun {u v} huv => by
            refine ⟨?_, ?_⟩
            · rw [← hsm_adj (g • u) (g • v), inv_smul_smul, inv_smul_smul]; exact huv.1
            · simp only [shift_apply, smul_sym2_mk, inv_smul_smul]; exact huv.2 }
      exact ⟨fun h => by
        have hm : (openSubgraph d (shift g ω)).Reachable (g • (g⁻¹ • x)) (g • (g⁻¹ • y)) :=
          h.map f'
        rw [smul_inv_smul, smul_inv_smul] at hm
        exact hm, fun h => h.map f⟩
    have hcard :
        ((A.image (fun y => g⁻¹ • y)).filter
            (fun y => StatMech.Lattice.Connected d ω (g⁻¹ • x) y)).card =
          (A.filter fun y => StatMech.Lattice.Connected d (shift g ω) x y).card := by
      refine Finset.card_bij (fun y _ => g • y) ?_ ?_ ?_
      · intro y hy
        obtain ⟨hyI, hconn⟩ := Finset.mem_filter.mp hy
        rcases Finset.mem_image.mp hyI with ⟨z, hzA, rfl⟩
        rw [smul_inv_smul]
        exact Finset.mem_filter.mpr ⟨hzA, (hconn_iff z).mp hconn⟩
      · intro a _ b _ hab; exact (MulAction.injective g) hab
      · intro z hz
        obtain ⟨hzA, hconn⟩ := Finset.mem_filter.mp hz
        refine ⟨g⁻¹ • z, ?_, smul_inv_smul g z⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hzA, (hconn_iff z).mpr hconn⟩
    rw [hcard]
  rw [hpre]
  exact fmc_real_preimage_shift hti g (measurableSet_allClustersEvenInf d A)

/-- **Strong mixing of `freeState` spin-product correlations under no free percolation:**
for every `A, B : Finset (Site d)`,
`∫ ω, spinProd A ω * spinProd B (shift (ofAdd x) ω) ∂freeState → (∫ spinProd A) * (∫ spinProd B)`
along `cofinite`. -/
theorem freeState_spinProd_strongMixing_of_noPercolation {β : ℝ} (hβ : 0 < β)
    (hp : 0 < pOfBeta β) (hp1 : pOfBeta β < 1)
    (hnoPerc : (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
        Measure (ConfigSpace (Sym2 (Site d)))).real (percolationEvent d) = 0)
    (A B : Finset (Site d)) :
    Tendsto
      (fun x : Site d =>
        ∫ ω, spinProd A ω * spinProd B (shift (Multiplicative.ofAdd x) ω)
          ∂(freeState d β 0 : Measure (ConfigSpace (Site d))))
      cofinite
      (nhds
        ((∫ ω, spinProd A ω ∂(freeState d β 0 : Measure (ConfigSpace (Site d)))) *
         (∫ ω, spinProd B ω ∂(freeState d β 0 : Measure (ConfigSpace (Site d)))))) := by
  classical
  set μ := (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
    Measure (ConfigSpace (Sym2 (Site d)))) with hμ
  have hti : IsTranslationInvariant (G := Multiplicative (Site d)) μ :=
    bdp_freeIV_isTranslationInvariant hp hp1
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := finite_subset_box ((A ∪ B : Finset (Site d)) : Set (Site d))
    (A ∪ B : Finset (Site d)).finite_toSet
  have hAN : (A : Set (Site d)) ⊆ box d N :=
    (Finset.coe_subset.mpr Finset.subset_union_left).trans hN
  have hBN : (B : Set (Site d)) ⊆ box d N :=
    (Finset.coe_subset.mpr Finset.subset_union_right).trans hN
  have hbdry_lim : Tendsto (fun R => ((A.card + B.card : ℕ) : ℝ) *
      μ.real (boxBdryConnEvent d R)) atTop (nhds 0) := by
    have h0 := (boxBdryConnEvent_real_tendsto_percolation (d := d) μ).const_mul
      ((A.card + B.card : ℕ) : ℝ)
    rwa [hnoPerc, mul_zero] at h0
  have hR_ev := (tendsto_order.mp hbdry_lim).2 (ε / 8) (by linarith)
  obtain ⟨R, hR1, hR_small⟩ := ((eventually_ge_atTop 1).and hR_ev).exists
  let GoodA := allClustersEvenBoxGood d N R A
  let GoodB := allClustersEvenBoxGood d N R B
  let BadA := ⋃ a ∈ A, siteBoxBdryConn d R a
  let BadB := ⋃ b ∈ B, siteBoxBdryConn d R b
  have hBadA_le : μ.real BadA ≤ (A.card : ℝ) * μ.real (boxBdryConnEvent d R) := by
    calc
      μ.real BadA ≤ ∑ a ∈ A, μ.real (siteBoxBdryConn d R a) := measureReal_biUnion_finset_le A _
      _ = ∑ _a ∈ A, μ.real (boxBdryConnEvent d R) := Finset.sum_congr rfl fun a _ =>
          fmc_real_preimage_shift hti (Multiplicative.ofAdd (-a))
            (measurableSet_boxBdryConnEvent d R)
      _ = (A.card : ℝ) * μ.real (boxBdryConnEvent d R) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hBadB_le : μ.real BadB ≤ (B.card : ℝ) * μ.real (boxBdryConnEvent d R) := by
    calc
      μ.real BadB ≤ ∑ b ∈ B, μ.real (siteBoxBdryConn d R b) := measureReal_biUnion_finset_le B _
      _ = ∑ _b ∈ B, μ.real (boxBdryConnEvent d R) := Finset.sum_congr rfl fun b _ =>
          fmc_real_preimage_shift hti (Multiplicative.ofAdd (-b))
            (measurableSet_boxBdryConnEvent d R)
      _ = (B.card : ℝ) * μ.real (boxBdryConnEvent d R) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hBad_sum : μ.real BadA + μ.real BadB < ε / 8 := by
    have hcast : ((A.card + B.card : ℕ) : ℝ) = (A.card : ℝ) + (B.card : ℝ) := Nat.cast_add _ _
    rw [hcast] at hR_small
    nlinarith [hBadA_le, hBadB_le, hR_small]
  have hA_approx : |μ.real (AllClustersEvenInf d A) - μ.real GoodA| ≤ μ.real BadA := by
    have hlo : μ.real GoodA ≤ μ.real (AllClustersEvenInf d A) :=
      measureReal_mono fun ω ⟨hNR, hnb⟩ =>
        (allClustersEven_agree_of_not_bad hR1 le_rfl hAN hnb).1.mpr hNR
    have hhi : μ.real (AllClustersEvenInf d A) ≤ μ.real GoodA + μ.real BadA := by
      refine (measureReal_mono fun ω hinf => ?_).trans (measureReal_union_le GoodA BadA)
      by_cases hb : ω ∈ BadA
      · exact Or.inr hb
      · exact Or.inl ⟨(allClustersEven_agree_of_not_bad hR1 le_rfl hAN hb).1.mp hinf, hb⟩
    rw [abs_le]; constructor <;> linarith
  have hB_approx : |μ.real (AllClustersEvenInf d B) - μ.real GoodB| ≤ μ.real BadB := by
    have hlo : μ.real GoodB ≤ μ.real (AllClustersEvenInf d B) :=
      measureReal_mono fun ω ⟨hNR, hnb⟩ =>
        (allClustersEven_agree_of_not_bad hR1 le_rfl hBN hnb).1.mpr hNR
    have hhi : μ.real (AllClustersEvenInf d B) ≤ μ.real GoodB + μ.real BadB := by
      refine (measureReal_mono fun ω hinf => ?_).trans (measureReal_union_le GoodB BadB)
      by_cases hb : ω ∈ BadB
      · exact Or.inr hb
      · exact Or.inl ⟨(allClustersEven_agree_of_not_bad hR1 le_rfl hBN hb).1.mp hinf, hb⟩
    rw [abs_le]; constructor <;> linarith
  -- Strong mixing on the clopen cylinders `GoodA` and `GoodB`
  have hmix := (Metric.tendsto_nhds.mp
    (freeIV_cylinder_strongMixing (d := d) hp hp1
      (allClustersEvenBoxGood_mem_cylinders d N R A)
      (allClustersEvenBoxGood_mem_cylinders d N R B))) (ε / 4) (by linarith)
  -- For `x ∉ box d (2 * (N + R))`, `box d (N + R)` and `(-x) + box d (N + R)` are disjoint
  have hfar_box : ∀ᶠ x : Site d in cofinite, x ∉ box d (2 * (N + R)) :=
    Filter.mem_cofinite.mpr (by
      simpa only [Set.compl_ofPred, Classical.not_not, Set.ofPred_mem_eq] using
        box_finite d (2 * (N + R)))
  filter_upwards [hmix, hfar_box] with x hx_mix hx_far
  set g : Multiplicative (Site d) := Multiplicative.ofAdd x
  set Bx : Finset (Site d) := B.image (fun y => g⁻¹ • y)
  have hsm : ∀ y : Site d, g⁻¹ • y = y - x := by
    intro y; funext i
    rw [StatMech.Percolation.smul_site_apply]
    change Multiplicative.toAdd (Multiplicative.ofAdd x)⁻¹ i + y i = y i - x i
    rw [← ofAdd_neg, toAdd_ofAdd]; simp [Pi.neg_apply]; ring
  have hdisj_boxes : Disjoint (box d (N + R)) ((fun y : Site d => y - x) '' box d (N + R)) := by
    rw [Set.disjoint_left]
    rintro z hz1 ⟨w, hw, rfl⟩
    apply hx_far
    intro k
    have h1 : (w k - x k).natAbs ≤ N + R := hz1 k
    have h2 : (w k).natAbs ≤ N + R := hw k
    have hxk : x k = w k - (w k - x k) := by ring
    rw [hxk]
    calc (w k - (w k - x k)).natAbs ≤ (w k).natAbs + (w k - x k).natAbs := Int.natAbs_sub_le _ _
      _ ≤ (N + R) + (N + R) := Nat.add_le_add h2 h1
      _ = 2 * (N + R) := by omega
  have hdisj_ABx : Disjoint A Bx := by
    rw [Finset.disjoint_left]
    intro a haA haBx
    rcases Finset.mem_image.mp haBx with ⟨b, hbB, rfl⟩
    rw [hsm b] at haA
    exact Set.disjoint_left.mp hdisj_boxes
      (box_mono d (Nat.le_add_right N R) (hAN haA))
      ⟨b, box_mono d (Nat.le_add_right N R) (hBN hbB), rfl⟩
  have hprod_eq :
      (fun ω => spinProd A ω * spinProd B (shift g ω)) = spinProd (A ∪ Bx) := by
    funext ω
    have hBshift : spinProd B (shift g ω) = spinProd Bx ω := by
      unfold spinProd Bx
      rw [Finset.prod_image (fun a _ b _ h => by simpa using h)]
      rfl
    rw [hBshift]
    unfold spinProd
    exact (Finset.prod_union hdisj_ABx).symm
  rw [hprod_eq,
    freeState_spinProd_eq_fk_allClustersEvenInf hβ hp hp1 hnoPerc (A ∪ Bx),
    freeState_spinProd_eq_fk_allClustersEvenInf hβ hp hp1 hnoPerc A,
    freeState_spinProd_eq_fk_allClustersEvenInf hβ hp hp1 hnoPerc B]
  -- Compare `AllClustersEvenInf d (A ∪ Bx)` with `GoodA ∩ shift g ⁻¹' GoodB`
  let BadBx := (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' BadB
  have hBadBx_meas : μ.real BadBx = μ.real BadB :=
    fmc_real_preimage_shift hti g
      (Set.Finite.isClopen_biUnion B.finite_toSet fun b _ =>
        siteBoxBdryConn_isClopen d R b).isOpen.measurableSet
  have hagree_pair : ∀ ω, ω ∉ BadA → ω ∉ BadBx →
      (ω ∈ AllClustersEvenInf d (A ∪ Bx) ↔ ω ∈ GoodA ∩ (shift g ⁻¹' GoodB)) := by
    intro ω hnotA hnotBx
    have hnotB_s : shift g ω ∉ BadB := hnotBx
    -- No vertex of `A` is connected to any vertex of `Bx`
    have hno_bridge : ∀ a ∈ A, ∀ b' ∈ Bx, ¬ StatMech.Lattice.Connected d ω a b' := by
      intro a ha b' hb' hconn
      have hnota : ω ∉ siteBoxBdryConn d R a := fun h => hnotA (Set.mem_biUnion ha h)
      obtain ⟨hb'S, _⟩ := connected_stays_in_shiftedBox_of_not_siteBoxBdryConn hR1 hnota hconn
      have hb'box : b' ∈ box d (N + R) := by
        intro k
        have haN : (a k).natAbs ≤ N := hAN ha k
        have hdR : (b' k - a k).natAbs ≤ R := hb'S k
        have : b' k = a k + (b' k - a k) := by ring
        rw [this]
        calc (a k + (b' k - a k)).natAbs ≤ (a k).natAbs + (b' k - a k).natAbs :=
              Int.natAbs_add_le _ _
          _ ≤ N + R := Nat.add_le_add haN hdR
      rcases Finset.mem_image.mp hb' with ⟨b, hbB, rfl⟩
      rw [hsm b] at hb'box
      exact Set.disjoint_left.mp hdisj_boxes hb'box
        ⟨b, box_mono d (Nat.le_add_right N R) (hBN hbB), rfl⟩
    have hsplit : ω ∈ AllClustersEvenInf d (A ∪ Bx) ↔
        ω ∈ AllClustersEvenInf d A ∧ shift g ω ∈ AllClustersEvenInf d B := by
      have hBx_iff : ω ∈ AllClustersEvenInf d Bx ↔ shift g ω ∈ AllClustersEvenInf d B := by
        simp only [AllClustersEvenInf, Set.mem_ofPred_eq, Bx, Finset.mem_image,
          forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        refine forall₂_congr fun b _ => ?_
        have hconn_iff : ∀ y : Site d,
            StatMech.Lattice.Connected d ω (g⁻¹ • b) (g⁻¹ • y) ↔
              StatMech.Lattice.Connected d (shift g ω) b y := by
          intro y
          have hsm_adj : ∀ u v : Site d,
              (hypercubicLattice d).Adj (g⁻¹ • u) (g⁻¹ • v) ↔
                (hypercubicLattice d).Adj u v := by
            intro u v
            rw [hypercubicLattice_adj, hypercubicLattice_adj]
            suffices hsum :
                (∑ i : Fin d, ((g⁻¹ • u) i - (g⁻¹ • v) i).natAbs) =
                  ∑ i : Fin d, (u i - v i).natAbs by
              rw [hsum]
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
            rw [StatMech.Percolation.smul_site_apply, StatMech.Percolation.smul_site_apply]
            ring
          let f : openSubgraph d (shift g ω) →g openSubgraph d ω :=
            { toFun := fun u => g⁻¹ • u
              map_rel' := fun {u v} huv =>
                ⟨(hsm_adj u v).mpr huv.1, by simpa [shift_apply, smul_sym2_mk] using huv.2⟩ }
          let f' : openSubgraph d ω →g openSubgraph d (shift g ω) :=
            { toFun := fun u => g • u
              map_rel' := fun {u v} huv => by
                refine ⟨?_, ?_⟩
                · rw [← hsm_adj (g • u) (g • v), inv_smul_smul, inv_smul_smul]; exact huv.1
                · simp only [shift_apply, smul_sym2_mk, inv_smul_smul]; exact huv.2 }
          exact ⟨fun h => by
            have hm : (openSubgraph d (shift g ω)).Reachable (g • (g⁻¹ • b)) (g • (g⁻¹ • y)) :=
              h.map f'
            rw [smul_inv_smul, smul_inv_smul] at hm
            exact hm, fun h => h.map f⟩
        have hcard :
            ((B.image (fun y => g⁻¹ • y)).filter
                (fun y => StatMech.Lattice.Connected d ω (g⁻¹ • b) y)).card =
              (B.filter fun y => StatMech.Lattice.Connected d (shift g ω) b y).card := by
          refine Finset.card_bij (fun y _ => g • y) ?_ ?_ ?_
          · intro y hy
            obtain ⟨hyI, hconn⟩ := Finset.mem_filter.mp hy
            rcases Finset.mem_image.mp hyI with ⟨z, hzB, rfl⟩
            rw [smul_inv_smul]
            exact Finset.mem_filter.mpr ⟨hzB, (hconn_iff z).mp hconn⟩
          · intro a _ c _ hac; exact (MulAction.injective g) hac
          · intro z hz
            obtain ⟨hzB, hconn⟩ := Finset.mem_filter.mp hz
            refine ⟨g⁻¹ • z, ?_, smul_inv_smul g z⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hzB, (hconn_iff z).mpr hconn⟩
        rw [hcard]
      rw [← hBx_iff]
      simp only [AllClustersEvenInf, Set.mem_ofPred_eq, Finset.mem_union]
      constructor
      · intro hall
        refine ⟨fun a ha => ?_, fun b hb => ?_⟩
        · have heq : (A ∪ Bx).filter (fun y => StatMech.Lattice.Connected d ω a y) =
              A.filter (fun y => StatMech.Lattice.Connected d ω a y) := by
            ext y; simp only [Finset.mem_filter, Finset.mem_union]
            exact ⟨fun ⟨hy, hc⟩ => ⟨hy.elim id fun hyB => (hno_bridge a ha y hyB hc).elim, hc⟩,
              fun ⟨hy, hc⟩ => ⟨Or.inl hy, hc⟩⟩
          rw [← heq]; exact hall a (Or.inl ha)
        · have heq : (A ∪ Bx).filter (fun y => StatMech.Lattice.Connected d ω b y) =
              Bx.filter (fun y => StatMech.Lattice.Connected d ω b y) := by
            ext y; simp only [Finset.mem_filter, Finset.mem_union]
            exact ⟨fun ⟨hy, hc⟩ =>
              ⟨hy.elim (fun hyA => (hno_bridge y hyA b hb hc.symm).elim) id, hc⟩,
              fun ⟨hy, hc⟩ => ⟨Or.inr hy, hc⟩⟩
          rw [← heq]; exact hall b (Or.inr hb)
      · rintro ⟨hAev, hBev⟩ z (hzA | hzB)
        · have heq : (A ∪ Bx).filter (fun y => StatMech.Lattice.Connected d ω z y) =
              A.filter (fun y => StatMech.Lattice.Connected d ω z y) := by
            ext y; simp only [Finset.mem_filter, Finset.mem_union]
            exact ⟨fun ⟨hy, hc⟩ => ⟨hy.elim id fun hyB => (hno_bridge z hzA y hyB hc).elim, hc⟩,
              fun ⟨hy, hc⟩ => ⟨Or.inl hy, hc⟩⟩
          rw [heq]; exact hAev z hzA
        · have heq : (A ∪ Bx).filter (fun y => StatMech.Lattice.Connected d ω z y) =
              Bx.filter (fun y => StatMech.Lattice.Connected d ω z y) := by
            ext y; simp only [Finset.mem_filter, Finset.mem_union]
            exact ⟨fun ⟨hy, hc⟩ =>
              ⟨hy.elim (fun hyA => (hno_bridge y hyA z hzB hc.symm).elim) id, hc⟩,
              fun ⟨hy, hc⟩ => ⟨Or.inr hy, hc⟩⟩
          rw [heq]; exact hBev z hzB
    rw [hsplit]
    have hGA : ω ∈ GoodA ↔ ω ∈ AllClustersEvenInf d A := by
      simp only [GoodA, allClustersEvenBoxGood, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_preimage, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, _⟩ => (allClustersEven_agree_of_not_bad hR1 le_rfl hAN hnotA).1.mpr h1,
        fun h => ⟨(allClustersEven_agree_of_not_bad hR1 le_rfl hAN hnotA).1.mp h, hnotA⟩⟩
    have hGB : shift g ω ∈ GoodB ↔ shift g ω ∈ AllClustersEvenInf d B := by
      simp only [GoodB, allClustersEvenBoxGood, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_preimage, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, _⟩ => (allClustersEven_agree_of_not_bad hR1 le_rfl hBN hnotB_s).1.mpr h1,
        fun h => ⟨(allClustersEven_agree_of_not_bad hR1 le_rfl hBN hnotB_s).1.mp h, hnotB_s⟩⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, hGA, hGB]
  have hpair_diff :
      |μ.real (AllClustersEvenInf d (A ∪ Bx)) - μ.real (GoodA ∩ (shift g ⁻¹' GoodB))| ≤
        μ.real BadA + μ.real BadB := by
    have hsub1 : GoodA ∩ (shift g ⁻¹' GoodB) ⊆ AllClustersEvenInf d (A ∪ Bx) := by
      intro ω ⟨h1, h2⟩
      exact (hagree_pair ω h1.2 h2.2).mpr ⟨h1, h2⟩
    have hsub2 : AllClustersEvenInf d (A ∪ Bx) ⊆
        (GoodA ∩ (shift g ⁻¹' GoodB)) ∪ (BadA ∪ BadBx) := by
      intro ω hω
      by_cases h1 : ω ∈ BadA
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : ω ∈ BadBx
        · exact Or.inr (Or.inr h2)
        · exact Or.inl ((hagree_pair ω h1 h2).mp hω)
    have hlo : μ.real (GoodA ∩ (shift g ⁻¹' GoodB)) ≤ μ.real (AllClustersEvenInf d (A ∪ Bx)) :=
      measureReal_mono hsub1
    have hhi : μ.real (AllClustersEvenInf d (A ∪ Bx)) ≤
        μ.real (GoodA ∩ (shift g ⁻¹' GoodB)) + (μ.real BadA + μ.real BadB) := by
      calc
        μ.real (AllClustersEvenInf d (A ∪ Bx)) ≤
            μ.real ((GoodA ∩ (shift g ⁻¹' GoodB)) ∪ (BadA ∪ BadBx)) := measureReal_mono hsub2
        _ ≤ μ.real (GoodA ∩ (shift g ⁻¹' GoodB)) + μ.real (BadA ∪ BadBx) :=
            measureReal_union_le _ _
        _ ≤ μ.real (GoodA ∩ (shift g ⁻¹' GoodB)) + (μ.real BadA + μ.real BadBx) := by
            linarith [measureReal_union_le (μ := μ) BadA BadBx]
        _ = μ.real (GoodA ∩ (shift g ⁻¹' GoodB)) + (μ.real BadA + μ.real BadB) := by
            rw [hBadBx_meas]
    rw [abs_le]; constructor <;> linarith
  -- Combine all three approximations via triangle inequality
  have hprod_diff :
      |μ.real GoodA * μ.real GoodB -
        μ.real (AllClustersEvenInf d A) * μ.real (AllClustersEvenInf d B)| ≤
        μ.real BadA + μ.real BadB := by
    have h1 : μ.real GoodA * μ.real GoodB -
        μ.real (AllClustersEvenInf d A) * μ.real (AllClustersEvenInf d B) =
        (μ.real GoodA - μ.real (AllClustersEvenInf d A)) * μ.real GoodB +
          μ.real (AllClustersEvenInf d A) *
            (μ.real GoodB - μ.real (AllClustersEvenInf d B)) := by ring
    rw [h1]
    have hGB_le : |μ.real GoodB| ≤ 1 := by
      rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
    have hEA_le : |μ.real (AllClustersEvenInf d A)| ≤ 1 := by
      rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
    calc
      |(μ.real GoodA - μ.real (AllClustersEvenInf d A)) * μ.real GoodB +
          μ.real (AllClustersEvenInf d A) *
            (μ.real GoodB - μ.real (AllClustersEvenInf d B))| ≤
          |(μ.real GoodA - μ.real (AllClustersEvenInf d A)) * μ.real GoodB| +
            |μ.real (AllClustersEvenInf d A) *
              (μ.real GoodB - μ.real (AllClustersEvenInf d B))| := abs_add_le _ _
      _ = |μ.real (AllClustersEvenInf d A) - μ.real GoodA| * |μ.real GoodB| +
            |μ.real (AllClustersEvenInf d A)| *
              |μ.real (AllClustersEvenInf d B) - μ.real GoodB| := by
          rw [abs_mul, abs_mul, abs_sub_comm (μ.real GoodA), abs_sub_comm (μ.real GoodB)]
      _ ≤ μ.real BadA * 1 + 1 * μ.real BadB := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul hA_approx hGB_le (abs_nonneg _) measureReal_nonneg
          · exact mul_le_mul hEA_le hB_approx (abs_nonneg _) zero_le_one
      _ = μ.real BadA + μ.real BadB := by ring
  rw [Real.dist_eq] at hx_mix ⊢
  calc
    |μ.real (AllClustersEvenInf d (A ∪ Bx)) -
        μ.real (AllClustersEvenInf d A) * μ.real (AllClustersEvenInf d B)| ≤
        |μ.real (AllClustersEvenInf d (A ∪ Bx)) - μ.real (GoodA ∩ (shift g ⁻¹' GoodB))| +
        (|μ.real (GoodA ∩ (shift g ⁻¹' GoodB)) - μ.real GoodA * μ.real GoodB| +
          |μ.real GoodA * μ.real GoodB -
            μ.real (AllClustersEvenInf d A) * μ.real (AllClustersEvenInf d B)|) := by
      have h1 := abs_sub_le (μ.real (AllClustersEvenInf d (A ∪ Bx)))
        (μ.real (GoodA ∩ (shift g ⁻¹' GoodB)))
        (μ.real (AllClustersEvenInf d A) * μ.real (AllClustersEvenInf d B))
      have h2 := abs_sub_le (μ.real (GoodA ∩ (shift g ⁻¹' GoodB)))
        (μ.real GoodA * μ.real GoodB)
        (μ.real (AllClustersEvenInf d A) * μ.real (AllClustersEvenInf d B))
      linarith
    _ < ε := by linarith

/-- **Critical `freeState` strong mixing (`d ≥ 3`):**
`∫ ω, spinProd A ω * spinProd B (shift (ofAdd x) ω) ∂freeState_{β_c(d)} →
  (∫ spinProd A) * (∫ spinProd B)` along `cofinite`. -/
theorem freeState_spinProd_strongMixing_at_betaC (hd : 2 < d) (A B : Finset (Site d)) :
    Tendsto
      (fun x : Site d =>
        ∫ ω, spinProd A ω * spinProd B (shift (Multiplicative.ofAdd x) ω)
          ∂(freeState d (Ising.betaC d) 0 : Measure (ConfigSpace (Site d))))
      cofinite
      (nhds
        ((∫ ω, spinProd A ω ∂(freeState d (Ising.betaC d) 0 : Measure (ConfigSpace (Site d)))) *
         (∫ ω, spinProd B ω ∂(freeState d (Ising.betaC d) 0 : Measure (ConfigSpace (Site d)))))) :=
  freeState_spinProd_strongMixing_of_noPercolation
    (ising_betaC_pos_of_two_le (by omega))
    (pOfBeta_betaC_pos (by omega))
    (pOfBeta_betaC_lt_one (by omega))
    (freeInfiniteVolume_percolation_eq_zero_at_betaC hd) A B

/-- Translation invariance of `freeState` spin-product expectations at `β_c(d)` (`d ≥ 3`). -/
theorem freeState_spinProd_shift_eq_at_betaC (hd : 2 < d) (g : Multiplicative (Site d))
    (A : Finset (Site d)) :
    (∫ ω, spinProd A (shift g ω)
        ∂(freeState d (Ising.betaC d) 0 : Measure (ConfigSpace (Site d)))) =
      ∫ ω, spinProd A ω
        ∂(freeState d (Ising.betaC d) 0 : Measure (ConfigSpace (Site d))) :=
  freeState_spinProd_shift_eq_of_noPercolation
    (ising_betaC_pos_of_two_le (by omega))
    (pOfBeta_betaC_pos (by omega))
    (pOfBeta_betaC_lt_one (by omega))
    (freeInfiniteVolume_percolation_eq_zero_at_betaC hd) g A

/-! ### Strong mixing of `plusState` on all `fmu_multiOpen` events and `spinProd` observables -/

lemma eventually_cofinite_site_outside_box (N : ℕ) (T' : Finset (Site d)) :
    ∀ᶠ x : Site d in cofinite,
      ∀ y ∈ T', ((Multiplicative.ofAdd x)⁻¹ • y : Site d) ∉ box d N := by
  classical
  let Bad : Finset (Site d) :=
    T'.biUnion fun y => (Ising.boxFinset d N).image fun b => y - b
  refine Filter.mem_cofinite.mpr (Bad.finite_toSet.subset ?_)
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Classical.not_not] at hx
  obtain ⟨y, hyT', hybox⟩ := hx
  have hsm : (Multiplicative.ofAdd x)⁻¹ • y = y - x := by
    funext i
    rw [StatMech.Percolation.smul_site_apply]
    change Multiplicative.toAdd (Multiplicative.ofAdd x)⁻¹ i + y i = y i - x i
    rw [← ofAdd_neg, toAdd_ofAdd]; simp [Pi.neg_apply]; ring
  rw [hsm] at hybox
  simp only [Finset.mem_coe, Bad, Finset.mem_biUnion, Finset.mem_image, Ising.mem_boxFinset]
  refine ⟨y, hyT', y - x, hybox, ?_⟩
  ext i; simp only [Pi.sub_apply]; ring

/-- Strong mixing of `plusState d β h` (`β, h ≥ 0`) on all-plus events `fmu_multiOpen T` along
`cofinite`. -/
theorem plusState_multiOpen_strongMixing {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (T U : Finset (Site d)) :
    Tendsto
      (fun x : Site d =>
        (plusState d β h : Measure (ConfigSpace (Site d))).real
          (fmu_multiOpen T ∩
            (shift (Multiplicative.ofAdd x) : ConfigSpace _ → ConfigSpace _) ⁻¹'
              fmu_multiOpen U))
      cofinite
      (nhds
        ((plusState d β h : Measure (ConfigSpace (Site d))).real (fmu_multiOpen T) *
         (plusState d β h : Measure (ConfigSpace (Site d))).real (fmu_multiOpen U))) := by
  classical
  set μ := (plusState d β h : Measure (ConfigSpace (Site d))) with hμ
  have hti : IsTranslationInvariant (G := Multiplicative (Site d)) μ :=
    iptp_plusState_isTranslationInvariant hβ hh
  obtain ⟨φ, hφ, hconv⟩ := plusState_isInfiniteVolumeState d β h
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hconvNear : Tendsto
      (fun k => (plusMeasure d (φ k) β h : Measure (ConfigSpace (Site d))).real (fmu_multiOpen T))
      atTop (nhds (μ.real (fmu_multiOpen T))) :=
    hconv.tendsto_real_of_isClopen (ipe_multiOpen_isClopen T)
  have hclose := (tendsto_order.mp hconvNear).2 (μ.real (fmu_multiOpen T) + ε) (by linarith)
  obtain ⟨K, hK⟩ := hclose.exists
  set N₀ := φ K
  filter_upwards [eventually_cofinite_site_outside_box N₀ U] with x hx
  set g : Multiplicative (Site d) := Multiplicative.ofAdd x
  set S : Finset (Site d) := U.image (fun y => g⁻¹ • y)
  have hshiftU : (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' fmu_multiOpen U =
      fmu_multiOpen S := fmu_shift_multiOpen g U
  have hfarTI : μ.real (fmu_multiOpen S) = μ.real (fmu_multiOpen U) := by
    rw [← hshiftU]
    exact fmc_real_preimage_shift hti g (fmu_multiOpen_measurable U)
  have hlow : μ.real (fmu_multiOpen T) * μ.real (fmu_multiOpen U) ≤
      μ.real (fmu_multiOpen T ∩ (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' fmu_multiOpen U) := by
    rw [hshiftU, ← hfarTI]
    exact ipe_plusState_fkg_multiOpen hβ h T S
  have hSdisj : ∀ y ∈ S, y ∉ box d N₀ := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    exact hx z hz
  have hConvCross : Tendsto
      (fun k => (plusMeasure d (φ k) β h : Measure _).real
        (fmu_multiOpen T ∩ fmu_multiOpen S)) atTop
      (nhds (μ.real (fmu_multiOpen T ∩ fmu_multiOpen S))) :=
    hconv.tendsto_real_of_isClopen ((ipe_multiOpen_isClopen T).inter (ipe_multiOpen_isClopen S))
  have hConvFar : Tendsto
      (fun k => (plusMeasure d (φ k) β h : Measure _).real (fmu_multiOpen S)) atTop
      (nhds (μ.real (fmu_multiOpen S))) :=
    hconv.tendsto_real_of_isClopen (ipe_multiOpen_isClopen S)
  have hbound : ∀ᶠ k in atTop,
      (plusMeasure d (φ k) β h : Measure _).real (fmu_multiOpen T ∩ fmu_multiOpen S) ≤
        (plusMeasure d N₀ β h : Measure _).real (fmu_multiOpen T) *
          (plusMeasure d (φ k) β h : Measure _).real (fmu_multiOpen S) := by
    filter_upwards [eventually_ge_atTop K] with k hk
    exact icb_box_cross_cap (hφ.monotone hk) β h hβ hh
      (ipe_multiOpen_isClopen T).isOpen.measurableSet
      (fmu_multiOpen_isIncreasing T) S hSdisj
  have hlim : μ.real (fmu_multiOpen T ∩ fmu_multiOpen S) ≤
      (plusMeasure d N₀ β h : Measure _).real (fmu_multiOpen T) * μ.real (fmu_multiOpen S) :=
    le_of_tendsto_of_tendsto hConvCross (tendsto_const_nhds.mul hConvFar) hbound
  rw [hfarTI] at hlim
  have hU_nn : 0 ≤ μ.real (fmu_multiOpen U) := measureReal_nonneg
  have hU_le1 : μ.real (fmu_multiOpen U) ≤ 1 := measureReal_le_one
  have hup_strict :
      μ.real (fmu_multiOpen T ∩ (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' fmu_multiOpen U) <
        μ.real (fmu_multiOpen T) * μ.real (fmu_multiOpen U) + ε := by
    by_cases hU0 : μ.real (fmu_multiOpen U) = 0
    · have hcap0 : μ.real (fmu_multiOpen T ∩
          (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' fmu_multiOpen U) = 0 := by
        apply le_antisymm _ measureReal_nonneg
        calc
          _ ≤ μ.real ((shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' fmu_multiOpen U) :=
            measureReal_mono Set.inter_subset_right
          _ = μ.real (fmu_multiOpen U) := fmc_real_preimage_shift hti g (fmu_multiOpen_measurable U)
          _ = 0 := hU0
      rw [hcap0, hU0, mul_zero, zero_add]; exact hε
    · have hUpos : 0 < μ.real (fmu_multiOpen U) := lt_of_le_of_ne hU_nn (Ne.symm hU0)
      rw [hshiftU]
      calc
        μ.real (fmu_multiOpen T ∩ fmu_multiOpen S) ≤
            (plusMeasure d N₀ β h : Measure _).real (fmu_multiOpen T) *
              μ.real (fmu_multiOpen U) := hlim
        _ < (μ.real (fmu_multiOpen T) + ε) * μ.real (fmu_multiOpen U) :=
            mul_lt_mul_of_pos_right hK hUpos
        _ = μ.real (fmu_multiOpen T) * μ.real (fmu_multiOpen U) + ε * μ.real (fmu_multiOpen U) := by
            ring
        _ ≤ μ.real (fmu_multiOpen T) * μ.real (fmu_multiOpen U) + ε := by nlinarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Expansion of `spinProd A ω` as a finite linear combination of `fmu_moInd T ω`. -/
lemma spinProd_eq_sum_moInd (A : Finset (Site d)) (ω : ConfigSpace (Site d)) :
    spinProd A ω =
      ∑ T ∈ A.powerset, ((2 : ℝ) ^ T.card * (-1 : ℝ) ^ (A \ T).card) * fmu_moInd T ω := by
  classical
  unfold spinProd
  have hfac : ∀ y : Site d, spin ω y = 2 * fmu_xR ω y + (-1 : ℝ) := by
    intro y; unfold spin fmu_xR; cases ω y <;> norm_num
  simp_rw [hfac]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
  unfold fmu_moInd
  ring

/-- **Strong mixing of `plusState d β h` spin-product correlations (`β, h ≥ 0`):**
for every `A, B : Finset (Site d)`,
`∫ ω, spinProd A ω * spinProd B (shift (ofAdd x) ω) ∂plusState →
  (∫ spinProd A) * (∫ spinProd B)` along `cofinite`. -/
theorem plusState_spinProd_strongMixing {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (A B : Finset (Site d)) :
    Tendsto
      (fun x : Site d =>
        ∫ ω, spinProd A ω * spinProd B (shift (Multiplicative.ofAdd x) ω)
          ∂(plusState d β h : Measure (ConfigSpace (Site d))))
      cofinite
      (nhds
        ((∫ ω, spinProd A ω ∂(plusState d β h : Measure (ConfigSpace (Site d)))) *
         (∫ ω, spinProd B ω ∂(plusState d β h : Measure (ConfigSpace (Site d)))))) := by
  classical
  set μ := (plusState d β h : Measure (ConfigSpace (Site d))) with hμ
  let cA : Finset (Site d) → ℝ := fun T => (2 : ℝ) ^ T.card * (-1 : ℝ) ^ (A \ T).card
  let cB : Finset (Site d) → ℝ := fun U => (2 : ℝ) ^ U.card * (-1 : ℝ) ^ (B \ U).card
  have hintA : (∫ ω, spinProd A ω ∂μ) =
      ∑ T ∈ A.powerset, cA T * μ.real (fmu_multiOpen T) := by
    simp_rw [spinProd_eq_sum_moInd A]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun T _ => ?_
      rw [integral_const_mul, fmu_integral_moInd T]
    · intro T _; exact (fmu_integrable_moInd T).const_mul _
  have hintB : (∫ ω, spinProd B ω ∂μ) =
      ∑ U ∈ B.powerset, cB U * μ.real (fmu_multiOpen U) := by
    simp_rw [spinProd_eq_sum_moInd B]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun U _ => ?_
      rw [integral_const_mul, fmu_integral_moInd U]
    · intro U _; exact (fmu_integrable_moInd U).const_mul _
  have hcross : ∀ x : Site d,
      (∫ ω, spinProd A ω * spinProd B (shift (Multiplicative.ofAdd x) ω) ∂μ) =
        ∑ T ∈ A.powerset, ∑ U ∈ B.powerset, cA T * cB U *
          μ.real (fmu_multiOpen T ∩
            (shift (Multiplicative.ofAdd x) : ConfigSpace _ → ConfigSpace _) ⁻¹'
              fmu_multiOpen U) := by
    intro x
    set g : Multiplicative (Site d) := Multiplicative.ofAdd x
    have hpt : ∀ ω,
        spinProd A ω * spinProd B (shift g ω) =
          ∑ T ∈ A.powerset, ∑ U ∈ B.powerset, (cA T * cB U) *
            (fmu_moInd T ω * fmu_moInd U (shift g ω)) := by
      intro ω
      rw [spinProd_eq_sum_moInd A, spinProd_eq_sum_moInd B, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun U _ => by
        dsimp only [cA, cB]; ring
    simp_rw [hpt]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun T _ => ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun U _ => ?_
        rw [integral_const_mul, fmu_moInd_mul_shift_eq g T U,
          integral_indicator_const (1 : ℝ)
            ((fmu_multiOpen_measurable T).inter
              ((fmu_multiOpen_measurable U).preimage (measurable_shift g)))]
        simp
      · intro U _; exact (fmu_integrable_moInd_mul_shift g T U).const_mul _
    · intro T _
      exact integrable_finsetSum _ fun U _ => (fmu_integrable_moInd_mul_shift g T U).const_mul _
  simp_rw [hcross]
  rw [hintA, hintB, Finset.sum_mul_sum]
  refine tendsto_finset_sum_real A.powerset fun T _ =>
    tendsto_finset_sum_real B.powerset fun U _ => ?_
  have hmul := (plusState_multiOpen_strongMixing (d := d) hβ hh T U).const_mul (cA T * cB U)
  convert hmul using 1
  congr 1; rw [hμ]; ring

end MultipointESAndMixing

end StatMech.Ising.Criticality
