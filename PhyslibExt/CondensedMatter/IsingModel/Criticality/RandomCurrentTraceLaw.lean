/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.FreeFKMixingAndNoPercolation
public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.HighTempPlusBox
public import PhyslibExt.StatisticalMechanics.RandomCluster.FreeWeakLimit
public import PhyslibExt.StatisticalMechanics.RandomCluster.InfiniteFiniteEnergy
public import MathlibExt.Probability.Configuration.ProductMeasure
public import MathlibExt.Probability.Percolation.CoarseBurtonKeane

/-!
# Infinite-volume random-current trace laws and uniqueness of the infinite cluster

This module constructs the finite- and infinite-volume trace laws of the sourceless random-current
representation for the free and plus Ising boundary conditions on `ℤ^d`, together with their
independent superposition `mixedCurrentTraceLaw d β`.

## Overview

1. **Exact finite-graph trace cylinder formula** (`currentTraceProb_edgeCyl`): for any finite graph
   `G` and edge subset `F ⊆ E(G)`, the probability that a sourceless random current on `G` has trace
   `τ` on `F` is an explicit finite linear combination of even-cardinality Ising spin-product
   expectations `⟨σ_{∂S}⟩_{G, β, J}` over `S ⊆ F`.
2. **Insertion tolerance** (`currentTraceProb_singleOpen_bound`): mapping `m ↦ update m e₀ 2` on
   `{m | m e₀ = 0}` preserves `sources = ∅` and multiplies weight by `β² / 2`, yielding a uniform
   finite-energy lower bound `cCur β · P(setOpen e₀ ⁻¹' S) ≤ P(S)` with
   `cCur β = min 1 (β² / 2) / 2 > 0`.
3. **Full-sequence weak limits**: combining `itb_plus_multiOpen_full_tendsto` (plus bc) and
   `fk_free_infinite_measure` (free bc under no critical percolation) gives full-sequence cylinder
   convergence of `plusCurrentTraceMeasure d m β` to `plusCurrentTraceLaw d β` and (at `β_c(d)`,
   `d ≥ 3`) of `freeCurrentTraceMeasure d m β` to `freeCurrentTraceLaw d β`, hence of
   `mixedCurrentTraceMeasure d m β` to `mixedCurrentTraceLaw d β`.
4. **Translation invariance, strong mixing, and Burton–Keane uniqueness**: transferring spin-product
   translation invariance and strong mixing from `FreeFKMixingAndNoPercolation` yields translation
   invariance and strong mixing on all measurable events for `mixedCurrentTraceLaw d (betaC d)`
   (`d ≥ 3`). Mixing non-lattice edges with independent `Bernoulli(1/2)` coins transfers insertion
   tolerance to all of `Sym2 (Site d)` without altering `openSubgraph`, allowing
   `CoarseBurtonKeane.burton_keane_of_ergodic_merge` to prove
   `mixedCurrentTraceLaw_atLeastTwoInfinite_eq_zero_at_betaC`.

## References

- M. Aizenman, H. Duminil-Copin, and V. Sidoravicius, *Random currents and continuity of Ising
  model's spontaneous magnetization*, Comm. Math. Phys. 334 (2015), 719–742.
- R. M. Burton and M. Keane, *Density and uniqueness in percolation*, Comm. Math. Phys. 121 (1989),
  501–505.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset SimpleGraph
open scoped BigOperators symmDiff NNReal ENNReal

namespace StatMech
namespace Ising
namespace Criticality

open StatMech.Lattice StatMech.Percolation StatMech.FK StatMech.Sharpness
open StatMech.Sharpness.FieldGhostDict StatMech.IsingFK StatMech.Ising.Infrared ConfigSpace

private lemma tendsto_finset_sum_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma even_sum_iff_even_card_odd_local {ι : Type*}
    (s : Finset ι) (f : ι → ℕ) :
    Even (∑ x ∈ s, f x) ↔ Even (s.filter fun x => Odd (f x)).card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    by_cases hodd : Odd (f a)
    · rw [ite_eq_left hodd, Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)]
      rw [Nat.even_add, Nat.even_add_one, ← Nat.not_odd_iff_even]
      simp [hodd, ih]
    · rw [ite_eq_right hodd, Nat.even_add]
      have hev : Even (f a) := Nat.not_odd_iff_even.mp hodd
      simp [hev, ih]

/-! ## A. Edge boundaries, elementary cylinders, and trace coefficients -/

section TraceCombinatorics

variable {α : Type*} [DecidableEq α]

/-- The finite set of vertices belonging to an unordered pair `e : Sym2 α`. -/
def sym2Finset (e : Sym2 α) : Finset α :=
  Sym2.lift ⟨fun a b => ({a, b} : Finset α), fun _ _ => Finset.pair_comm _ _⟩ e

@[simp] lemma sym2Finset_mk (a b : α) : sym2Finset s(a, b) = ({a, b} : Finset α) := rfl

@[simp] lemma mem_sym2Finset {v : α} {e : Sym2 α} : v ∈ sym2Finset e ↔ v ∈ e := by
  induction e using Sym2.inductionOn with
  | _ a b => simp [sym2Finset, Sym2.mem_iff]

lemma card_sym2Finset_of_not_isDiag {e : Sym2 α} (he : ¬ e.IsDiag) :
    (sym2Finset e).card = 2 := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hne : a ≠ b := by
      intro h; subst h; exact he (Sym2.mk_isDiag_iff.mpr rfl)
    simp [sym2Finset, hne]

/-- The set of all endpoints of edges in a finite edge set `S`. -/
def edgeVertices (S : Finset (Sym2 α)) : Finset α :=
  S.biUnion sym2Finset

lemma mem_edgeVertices {v : α} {S : Finset (Sym2 α)} :
    v ∈ edgeVertices S ↔ ∃ e ∈ S, v ∈ e := by
  simp [edgeVertices]

/-- The mod-2 vertex boundary `∂S` of a finite edge set `S`: vertices incident to an odd number
of edges in `S`. -/
def edgeBoundary (S : Finset (Sym2 α)) : Finset α :=
  (edgeVertices S).filter fun v => Odd (S.filter fun e => v ∈ e).card

@[simp] lemma mem_edgeBoundary {v : α} {S : Finset (Sym2 α)} :
    v ∈ edgeBoundary S ↔ Odd (S.filter fun e => v ∈ e).card := by
  simp only [edgeBoundary, Finset.mem_filter, mem_edgeVertices, and_iff_right_iff_imp]
  intro hodd
  have hpos : 0 < (S.filter fun e => v ∈ e).card := hodd.pos
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  exact ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩

lemma even_card_edgeBoundary {S : Finset (Sym2 α)} (hnd : ∀ e ∈ S, ¬ e.IsDiag) :
    Even (edgeBoundary S).card := by
  have hsum : ∑ v ∈ edgeVertices S, (S.filter fun e => v ∈ e).card =
      ∑ e ∈ S, (sym2Finset e).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← Finset.card_filter]
    congr 1
    ext v
    simp only [Finset.mem_filter, mem_edgeVertices, mem_sym2Finset]
    exact ⟨fun ⟨_, hv⟩ => hv, fun hv => ⟨⟨e, he, hv⟩, hv⟩⟩
  have heven_sum : Even (∑ v ∈ edgeVertices S, (S.filter fun e => v ∈ e).card) := by
    rw [hsum]
    have h2 : ∑ e ∈ S, (sym2Finset e).card = ∑ _e ∈ S, 2 :=
      Finset.sum_congr rfl fun e he => card_sym2Finset_of_not_isDiag (hnd e he)
    rw [h2, Finset.sum_const, smul_eq_mul]
    exact ⟨S.card, by ring⟩
  exact (even_sum_iff_even_card_odd_local _ _).mp heven_sum

lemma prod_bond_eq_spinProd_edgeBoundary (s : ConfigSpace α) {S : Finset (Sym2 α)}
    (hnd : ∀ e ∈ S, ¬ e.IsDiag) :
    (∏ e ∈ S, bond s e) = spinProd (edgeBoundary S) s := by
  have hbond : ∀ e ∈ S, bond s e = ∏ v ∈ sym2Finset e, spin s v := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hne : a ≠ b := by
        intro h; subst h; exact hnd s(a, a) he (Sym2.mk_isDiag_iff.mpr rfl)
      rw [bond_mk, sym2Finset_mk, Finset.prod_pair hne]
  rw [Finset.prod_congr rfl hbond]
  have hswap : (∏ e ∈ S, ∏ v ∈ sym2Finset e, spin s v) =
      ∏ v ∈ edgeVertices S, ∏ _e ∈ S.filter (fun e => v ∈ e), spin s v := by
    refine Finset.prod_comm' (s := S) (t := sym2Finset)
      (s' := fun v => S.filter fun e => v ∈ e) (t' := edgeVertices S) ?_
    intro e v
    simp only [mem_sym2Finset, mem_edgeVertices, Finset.mem_filter]
    exact ⟨fun ⟨he, hv⟩ => ⟨⟨he, hv⟩, ⟨e, he, hv⟩⟩, fun ⟨⟨he, hv⟩, _⟩ => ⟨he, hv⟩⟩
  rw [hswap]
  have hpow : ∀ v ∈ edgeVertices S,
      (∏ _e ∈ S.filter (fun e => v ∈ e), spin s v) =
        if Odd (S.filter fun e => v ∈ e).card then spin s v else 1 := by
    intro v _
    rw [Finset.prod_const]
    have hsq : spin s v ^ 2 = 1 := by rw [sq, spin_sq]
    by_cases hodd : Odd (S.filter fun e => v ∈ e).card
    · rw [ite_eq_left hodd]
      rcases hodd with ⟨k, hk⟩
      rw [hk, pow_add, pow_mul, hsq, one_pow, one_mul, pow_one]
    · rw [ite_eq_right hodd]
      rcases Nat.not_odd_iff_even.mp hodd with ⟨k, hk⟩
      rw [hk, ← two_mul, pow_mul, hsq, one_pow]
  rw [Finset.prod_congr rfl hpow, Finset.prod_ite, Finset.prod_const_one, mul_one]
  rfl

lemma edgeBoundary_image {β : Type*} [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    (S : Finset (Sym2 α)) :
    edgeBoundary (S.image (Sym2.map f)) = (edgeBoundary S).image f := by
  ext y
  simp only [mem_edgeBoundary, Finset.mem_image]
  constructor
  · intro hodd
    have hpos : 0 < ((S.image (Sym2.map f)).filter fun e => y ∈ e).card := hodd.pos
    obtain ⟨e', he'⟩ := Finset.card_pos.mp hpos
    obtain ⟨he'I, hy⟩ := Finset.mem_filter.mp he'
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp he'I
    obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.mp hy
    refine ⟨x, ?_, rfl⟩
    have hcard : ((S.image (Sym2.map f)).filter fun e => f x ∈ e).card =
        (S.filter fun e => x ∈ e).card := by
      refine (Finset.card_bij (fun e _ => Sym2.map f e) ?_ ?_ ?_).symm
      · intro e he
        obtain ⟨heS, hxe⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ heS,
          Sym2.mem_map.mpr ⟨x, hxe, rfl⟩⟩
      · intro e₁ _ e₂ _ h; exact Sym2.map.injective hf h
      · intro e' he'
        obtain ⟨he'I, hfx⟩ := Finset.mem_filter.mp he'
        obtain ⟨e, heS, rfl⟩ := Finset.mem_image.mp he'I
        obtain ⟨z, hz, hzx⟩ := Sym2.mem_map.mp hfx
        rw [hf hzx] at hz
        exact ⟨e, Finset.mem_filter.mpr ⟨heS, hz⟩, rfl⟩
    rwa [← hcard]
  · rintro ⟨x, hodd, rfl⟩
    have hcard : ((S.image (Sym2.map f)).filter fun e => f x ∈ e).card =
        (S.filter fun e => x ∈ e).card := by
      refine (Finset.card_bij (fun e _ => Sym2.map f e) ?_ ?_ ?_).symm
      · intro e he
        obtain ⟨heS, hxe⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ heS,
          Sym2.mem_map.mpr ⟨x, hxe, rfl⟩⟩
      · intro e₁ _ e₂ _ h; exact Sym2.map.injective hf h
      · intro e' he'
        obtain ⟨he'I, hfx⟩ := Finset.mem_filter.mp he'
        obtain ⟨e, heS, rfl⟩ := Finset.mem_image.mp he'I
        obtain ⟨z, hz, hzx⟩ := Sym2.mem_map.mp hfx
        rw [hf hzx] at hz
        exact ⟨e, Finset.mem_filter.mpr ⟨heS, hz⟩, rfl⟩
    rwa [hcard]

lemma edgeBoundary_union_of_disjoint_vertices {S₁ S₂ : Finset (Sym2 α)}
    (hdisj : Disjoint (edgeVertices S₁) (edgeVertices S₂)) :
    edgeBoundary (S₁ ∪ S₂) = edgeBoundary S₁ ∪ edgeBoundary S₂ := by
  have hSdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨⟨v, w⟩, hvw⟩ := e.exists_rep
    have hv : v ∈ e := hvw ▸ Sym2.mem_mk_left v w
    exact Finset.disjoint_left.mp hdisj
      (mem_edgeVertices.mpr ⟨e, he₁, hv⟩) (mem_edgeVertices.mpr ⟨e, he₂, hv⟩)
  ext v
  simp only [mem_edgeBoundary, Finset.mem_union, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hSdisj)]
  by_cases hv₁ : v ∈ edgeVertices S₁
  · have hv₂ : v ∉ edgeVertices S₂ := Finset.disjoint_left.mp hdisj hv₁
    have hcard2 : (S₂.filter fun e => v ∈ e).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he hve; exact hv₂ (mem_edgeVertices.mpr ⟨e, he, hve⟩)
    rw [hcard2, add_zero]
    simp [Nat.not_odd_zero]
  · have hcard1 : (S₁.filter fun e => v ∈ e).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he hve; exact hv₁ (mem_edgeVertices.mpr ⟨e, he, hve⟩)
    rw [hcard1, zero_add]
    simp [Nat.not_odd_zero]

lemma edgeBoundary_subset_edgeVertices (S : Finset (Sym2 α)) :
    edgeBoundary S ⊆ edgeVertices S :=
  Finset.filter_subset _ _

/-- Elementary cylinder event fixing coordinates on `F` to match `τ`. -/
def edgeCyl {E : Type*} (F : Finset E) (τ : ↥F → Bool) : Set (ConfigSpace E) :=
  {ω | ∀ e : ↥F, ω e.1 = τ e}

lemma edgeCyl_isClopen {E : Type*} (F : Finset E) (τ : ↥F → Bool) :
    IsClopen (edgeCyl F τ) := by
  have heq : edgeCyl F τ = ⋂ e : ↥F, (fun ω : ConfigSpace E => ω e.1) ⁻¹' {τ e} := by
    ext ω; simp [edgeCyl]
  rw [heq]
  exact isClopen_iInter_of_finite fun e =>
    (isClopen_discrete {τ e}).preimage (continuous_apply e.1)

lemma edgeCyl_measurableSet {E : Type*} (F : Finset E) (τ : ↥F → Bool) :
    MeasurableSet (edgeCyl F τ) := by
  have heq : edgeCyl F τ = ⋂ e : ↥F, (fun ω : ConfigSpace E => ω e.1) ⁻¹' {τ e} := by
    ext ω; simp [edgeCyl]
  rw [heq]
  exact MeasurableSet.iInter fun e => (measurable_pi_apply e.1) MeasurableSet.of_discrete

lemma edgeCyl_mem_measurableCylinders {E : Type*}
    (F : Finset E) (τ : ↥F → Bool) :
    edgeCyl F τ ∈ measurableCylinders (fun _ : E => Bool) := by
  rw [mem_measurableCylinders]
  refine ⟨F, {τ}, MeasurableSet.of_discrete, ?_⟩
  ext ω
  simp only [cylinder, Set.mem_preimage, Set.mem_singleton_iff, edgeCyl, Set.mem_ofPred_eq]
  exact ⟨fun h => funext h, fun h e => congrFun h e⟩

/-- Inclusion-exclusion decomposition of an elementary cylinder into `fmu_multiOpen` events. -/
lemma measureReal_edgeCyl_eq_sum_multiOpen {E : Type*} [DecidableEq E]
    (μ : Measure (ConfigSpace E)) [IsProbabilityMeasure μ]
    (F : Finset E) (τ : ↥F → Bool) :
    μ.real (edgeCyl F τ) =
      ∑ U ∈ (F.attach.filter fun e => τ e = false).powerset,
        (-1 : ℝ) ^ U.card *
          μ.real (fmu_multiOpen
            (((F.attach.filter fun e => τ e = true) ∪ U).image Subtype.val)) := by
  let F1 : Finset ↥F := F.attach.filter fun e => τ e = true
  let F0 : Finset ↥F := F.attach.filter fun e => τ e = false
  have hpt : ∀ ω : ConfigSpace E,
      (edgeCyl F τ).indicator (fun _ => (1 : ℝ)) ω =
        ∑ U ∈ F0.powerset, (-1 : ℝ) ^ U.card *
          (fmu_multiOpen ((F1 ∪ U).image Subtype.val)).indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    have hprod : (edgeCyl F τ).indicator (fun _ => (1 : ℝ)) ω =
        (∏ e ∈ F1, if ω e.1 = true then (1 : ℝ) else 0) *
          (∏ e ∈ F0, ((-(if ω e.1 = true then (1 : ℝ) else 0)) + 1)) := by
      by_cases hmem : ω ∈ edgeCyl F τ
      · rw [Set.indicator_of_mem hmem]
        have h1 : (∏ e ∈ F1, if ω e.1 = true then (1 : ℝ) else 0) = 1 :=
          Finset.prod_eq_one fun e he => by
            rw [hmem e, (Finset.mem_filter.mp he).2]; simp
        have h0 : (∏ e ∈ F0, ((-(if ω e.1 = true then (1 : ℝ) else 0)) + 1)) = 1 :=
          Finset.prod_eq_one fun e he => by
            rw [hmem e, (Finset.mem_filter.mp he).2]; simp
        rw [h1, h0, mul_one]
      · rw [Set.indicator_of_notMem hmem]
        simp only [edgeCyl, Set.mem_ofPred_eq, not_forall] at hmem
        obtain ⟨e, he⟩ := hmem
        cases hτ : τ e
        · have he0 : e ∈ F0 := Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hτ⟩
          have hω : ω e.1 = true := by
            cases h' : ω e.1
            · exfalso; exact he (h'.trans hτ.symm)
            · rfl
          have hz : (∏ e' ∈ F0, ((-(if ω e'.1 = true then (1 : ℝ) else 0)) + 1)) = 0 :=
            Finset.prod_eq_zero he0 (by simp [hω])
          rw [hz, mul_zero]
        · have he1 : e ∈ F1 := Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hτ⟩
          have hω : ω e.1 = false := by
            cases h' : ω e.1
            · rfl
            · exfalso; exact he (h'.trans hτ.symm)
          have hz : (∏ e' ∈ F1, if ω e'.1 = true then (1 : ℝ) else 0) = 0 :=
            Finset.prod_eq_zero he1 (by simp [hω])
          rw [hz, zero_mul]
    rw [hprod, Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hU => ?_
    have hpow : (∏ e ∈ U, -(if ω e.1 = true then (1 : ℝ) else 0)) =
        (-1 : ℝ) ^ U.card * ∏ e ∈ U, if ω e.1 = true then (1 : ℝ) else 0 := by
      have hneg : ∀ e ∈ U, -(if ω e.1 = true then (1 : ℝ) else 0) =
          (-1 : ℝ) * (if ω e.1 = true then (1 : ℝ) else 0) := fun _ _ => by ring
      rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const]
    have hdisj : Disjoint F1 U := by
      rw [Finset.disjoint_left]
      intro e he1 heU
      have h1 := (Finset.mem_filter.mp he1).2
      have h0 := (Finset.mem_filter.mp (Finset.mem_powerset.mp hU heU)).2
      rw [h1] at h0; exact Bool.noConfusion h0
    have hind : (∏ e ∈ F1 ∪ U, if ω e.1 = true then (1 : ℝ) else 0) =
        (fmu_multiOpen ((F1 ∪ U).image Subtype.val)).indicator (fun _ => (1 : ℝ)) ω := by
      by_cases hall : ω ∈ fmu_multiOpen ((F1 ∪ U).image Subtype.val)
      · rw [Set.indicator_of_mem hall]
        refine Finset.prod_eq_one fun e he => ?_
        have hopen : ω e.1 = true := hall e.1 (Finset.mem_image_of_mem _ he)
        simp [hopen]
      · rw [Set.indicator_of_notMem hall]
        simp only [fmu_multiOpen, Set.mem_ofPred_eq, Finset.mem_image,
          forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, not_forall] at hall
        obtain ⟨e, he, hne⟩ := hall
        exact Finset.prod_eq_zero he (by simp [hne])
    rw [Finset.prod_const_one, mul_one, hpow, ← mul_assoc, mul_comm _ ((-1 : ℝ) ^ U.card),
      mul_assoc, ← Finset.prod_union hdisj, hind]
  have hint_lhs : ∫ ω, (edgeCyl F τ).indicator (fun _ => (1 : ℝ)) ω ∂μ = μ.real (edgeCyl F τ) := by
    rw [integral_indicator_const (1 : ℝ) (edgeCyl_measurableSet F τ), smul_eq_mul, mul_one]
  rw [← hint_lhs]
  simp_rw [hpt]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun U _ => ?_
    rw [integral_const_mul, integral_indicator_const (1 : ℝ), smul_eq_mul, mul_one]
    exact MeasurableSet.of_mem_measurableCylinders (by
      rw [mem_measurableCylinders]
      refine ⟨(F1 ∪ U).image Subtype.val, {fun _ => true}, MeasurableSet.of_discrete, ?_⟩
      ext ω
      simp only [cylinder, fmu_multiOpen, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_ofPred_eq]
      exact ⟨fun h => funext fun e => h e.1 e.2, fun h e he => congrFun h ⟨e, he⟩⟩)
  · intro U _
    refine Integrable.const_mul ?_ _
    refine (integrable_const (1 : ℝ)).indicator ?_
    exact MeasurableSet.of_mem_measurableCylinders (by
      rw [mem_measurableCylinders]
      refine ⟨(F1 ∪ U).image Subtype.val, {fun _ => true}, MeasurableSet.of_discrete, ?_⟩
      ext ω
      simp only [cylinder, fmu_multiOpen, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_ofPred_eq]
      exact ⟨fun h => funext fun e => h e.1 e.2, fun h e he => congrFun h ⟨e, he⟩⟩)

/-- Single-edge linear expansion coefficient for the trace cylinder identity:
`(∑'_{k : ℕ, tr(k) = t} (x s)^k / k!) = exp(x s) · (traceCoeff x t false + traceCoeff x t true · s)`
for `s ∈ {1, -1}`. -/
noncomputable def traceCoeff (x : ℝ) (t inS : Bool) : ℝ :=
  match t, inS with
  | false, false => Real.cosh x
  | false, true  => -Real.sinh x
  | true,  false => 1 - Real.cosh x
  | true,  true  => Real.sinh x

/-- Weight of a subset `S ⊆ F` in the trace cylinder expansion at uniform coupling `1`. -/
noncomputable def traceWeight (β : ℝ) {E : Type*} [DecidableEq E]
    (F : Finset E) (τ : ↥F → Bool) (S : Finset E) : ℝ :=
  ∏ e : ↥F, traceCoeff β (τ e) (decide (e.1 ∈ S))

/-- General-coupling weight of a subset `S ⊆ F` in the trace cylinder expansion. -/
noncomputable def traceWeightJ (β : ℝ) {E : Type*} [DecidableEq E] (J : E → ℝ)
    (F : Finset E) (τ : ↥F → Bool) (S : Finset E) : ℝ :=
  ∏ e : ↥F, traceCoeff (β * J e.1) (τ e) (decide (e.1 ∈ S))

lemma traceWeightJ_eq_traceWeight {β : ℝ} {E : Type*} [DecidableEq E] {J : E → ℝ}
    {F : Finset E} (hJ : ∀ e ∈ F, J e = 1) (τ : ↥F → Bool) (S : Finset E) :
    traceWeightJ β J F τ S = traceWeight β F τ S := by
  unfold traceWeightJ traceWeight
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [hJ e.1 e.2, mul_one]

lemma tsum_edge_trace_factor (x s : ℝ) (hs : s = 1 ∨ s = -1) (t : Bool) :
    (∑' k : ℕ, if decide (1 ≤ k) = t then (x * s) ^ k / (k.factorial : ℝ) else 0) =
      Real.exp (x * s) * (traceCoeff x t false + traceCoeff x t true * s) := by
  have hexp_sum : (∑' k : ℕ, (x * s) ^ k / (k.factorial : ℝ)) = Real.exp (x * s) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    exact tsum_congr fun k => by rw [smul_eq_mul, div_eq_inv_mul]
  have hsumm : Summable (fun k : ℕ => (x * s) ^ k / (k.factorial : ℝ)) := by
    have h := NormedSpace.expSeries_summable' (𝕂 := ℝ) (x * s)
    exact h.congr fun k => by rw [smul_eq_mul, div_eq_inv_mul]
  cases t
  · have hsingle : (∑' k : ℕ, if decide (1 ≤ k) = false then
        (x * s) ^ k / (k.factorial : ℝ) else 0) = 1 := by
      rw [tsum_eq_single 0]
      · simp
      · intro k hk
        have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        simp [hk1]
    rw [hsingle]
    dsimp only [traceCoeff]
    rcases hs with rfl | rfl
    · rw [mul_one, mul_one, ← sub_eq_add_neg, Real.cosh_sub_sinh, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero]
    · rw [mul_neg_one, mul_neg_one, neg_neg, Real.cosh_add_sinh, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero]
  · have hsplit : (∑' k : ℕ, (x * s) ^ k / (k.factorial : ℝ)) =
        1 + ∑' k : ℕ, if decide (1 ≤ k) = true then
          (x * s) ^ k / (k.factorial : ℝ) else 0 := by
      have hsumm1 : Summable (fun k : ℕ =>
          if k = 0 then (x * s) ^ k / (k.factorial : ℝ) else 0) :=
        summable_of_ne_finset_zero (s := {0}) fun k hk => by simp_all
      have hsumm2 : Summable (fun k : ℕ =>
          if decide (1 ≤ k) = true then (x * s) ^ k / (k.factorial : ℝ) else 0) :=
        Summable.of_norm_bounded hsumm.norm fun k => by
          by_cases h : decide (1 ≤ k) = true
          · rw [ite_eq_left h]
          · rw [ite_eq_right h, norm_zero]; exact norm_nonneg _
      have hadd := hsumm1.tsum_add hsumm2
      have hsum_eq : (fun k : ℕ =>
          (if k = 0 then (x * s) ^ k / (k.factorial : ℝ) else 0) +
          (if decide (1 ≤ k) = true then (x * s) ^ k / (k.factorial : ℝ) else 0)) =
          fun k => (x * s) ^ k / (k.factorial : ℝ) := by
        funext k; by_cases hk : k = 0 <;> simp [hk, Nat.one_le_iff_ne_zero]
      rw [hsum_eq] at hadd
      rw [hadd, tsum_eq_single 0 (fun k hk => by simp [hk])]
      simp
    have hlhs : (∑' k : ℕ, if decide (1 ≤ k) = true then
        (x * s) ^ k / (k.factorial : ℝ) else 0) = Real.exp (x * s) - 1 := by
      linarith [hexp_sum, hsplit]
    rw [hlhs]
    dsimp only [traceCoeff]
    rcases hs with rfl | rfl
    · rw [mul_one, mul_one]
      have h1 : (1 - Real.cosh x) + Real.sinh x = 1 - Real.exp (-x) := by
        linarith [Real.cosh_sub_sinh x]
      rw [h1, mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    · rw [mul_neg_one, mul_neg_one]
      have h1 : (1 - Real.cosh x) + -(Real.sinh x) = 1 - Real.exp x := by
        linarith [Real.cosh_add_sinh x]
      rw [h1, mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

end TraceCombinatorics

/-! ## B. Finite-graph sourceless random-current trace law and insertion tolerance -/

section FiniteGraphTrace

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma summable_weight_ofEdgeFun (β : ℝ) (J : Sym2 V → ℝ) (hβ : 0 ≤ β) (hJ : ∀ e, 0 ≤ J e) :
    Summable (fun m : ↥G.edgeFinset → ℕ => weight G β J (ofEdgeFun G m)) := by
  have hg : ∀ e : Sym2 V, Summable (fun k : ℕ => (β * J e) ^ k / (k.factorial : ℝ)) := fun e => by
    have h := NormedSpace.expSeries_summable' (𝕂 := ℝ) (β * J e)
    exact h.congr fun k => by rw [smul_eq_mul, div_eq_inv_mul]
  have hgnn : ∀ e k, 0 ≤ (β * J e) ^ k / (k.factorial : ℝ) := fun e k =>
    div_nonneg (pow_nonneg (mul_nonneg hβ (hJ e)) _) (Nat.cast_nonneg _)
  have hfub := (prod_tsum_fubini (fun e k => (β * J e) ^ k / (k.factorial : ℝ))
    hg hgnn G.edgeFinset).1
  exact hfub.congr fun m => (weight_ofEdgeFun G β J m).symm

lemma currentSum_empty_pos (β : ℝ) (J : Sym2 V → ℝ) :
    0 < currentSum G β J ∅ := by
  have hpart := partitionJ_eq_currentSum G β J
  have hpos := partitionJ_pos G β J
  have h2 : (0 : ℝ) < (2 : ℝ) ^ Fintype.card V := by positivity
  nlinarith

/-- Finite-graph sourceless random-current trace probability mass function. -/
noncomputable def currentTraceProb (β : ℝ) (J : Sym2 V → ℝ)
    (τ : ConfigSpace (Sym2 V)) : ℝ :=
  (∑' m : ↥G.edgeFinset → ℕ,
    if Sharpness.sources G (ofEdgeFun G m) = ∅ ∧ percolationField (ofEdgeFun G m) = τ
    then weight G β J (ofEdgeFun G m) else 0) / currentSum G β J ∅

lemma currentTraceProb_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (τ : ConfigSpace (Sym2 V)) :
    0 ≤ currentTraceProb G β J τ := by
  unfold currentTraceProb
  refine div_nonneg (tsum_nonneg fun m => ?_) (currentSum_empty_pos G β J).le
  split
  · exact weight_nonneg G β J hβ hJ _
  · exact le_rfl

lemma sum_currentTraceProb_eq_one {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e) :
    ∑ τ : ConfigSpace (Sym2 V), currentTraceProb G β J τ = 1 := by
  unfold currentTraceProb
  rw [← Finset.sum_div]
  have hsumm : ∀ τ : ConfigSpace (Sym2 V),
      Summable (fun m : ↥G.edgeFinset → ℕ =>
        if Sharpness.sources G (ofEdgeFun G m) = ∅ ∧ percolationField (ofEdgeFun G m) = τ
        then weight G β J (ofEdgeFun G m) else 0) := fun τ =>
    Summable.of_nonneg_of_le (fun m => by
      split
      · exact weight_nonneg G β J hβ hJ _
      · exact le_rfl)
      (fun m => by
        split
        · exact le_rfl
        · exact weight_nonneg G β J hβ hJ _)
      (summable_weight_ofEdgeFun G β J hβ hJ)
  rw [← Summable.tsum_finsetSum (s := Finset.univ) fun τ _ => hsumm τ]
  have hnum : (∑' m : ↥G.edgeFinset → ℕ, ∑ τ : ConfigSpace (Sym2 V),
      if Sharpness.sources G (ofEdgeFun G m) = ∅ ∧ percolationField (ofEdgeFun G m) = τ
      then weight G β J (ofEdgeFun G m) else 0) = currentSum G β J ∅ := by
    unfold currentSum
    refine tsum_congr fun m => ?_
    by_cases hs : Sharpness.sources G (ofEdgeFun G m) = ∅
    · simp [hs]
    · simp [hs]
  rw [hnum, div_self (ne_of_gt (currentSum_empty_pos G β J))]

/-- The finite-graph sourceless random-current trace distribution as a `PMF`. -/
noncomputable def currentTracePMF {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e) :
    PMF (ConfigSpace (Sym2 V)) :=
  PMF.ofFintype (fun τ => ENNReal.ofReal (currentTraceProb G β J τ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun τ _ => currentTraceProb_nonneg G hβ hJ τ,
      sum_currentTraceProb_eq_one G hβ hJ, ENNReal.ofReal_one])

open Classical in
lemma currentTracePMF_real_eq {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (S : Set (ConfigSpace (Sym2 V))) :
    (currentTracePMF G hβ hJ).toMeasure.real S =
      ∑ τ : ConfigSpace (Sym2 V), if τ ∈ S then currentTraceProb G β J τ else 0 := by
  have hsum : (currentTracePMF G hβ hJ).toMeasure S =
      ∑ τ : ConfigSpace (Sym2 V),
        if τ ∈ S then ENNReal.ofReal (currentTraceProb G β J τ) else 0 := by
    rw [PMF.toMeasure_apply_fintype]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hτ : τ ∈ S <;> simp [hτ, currentTracePMF]
  rw [Measure.real, hsum, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hτ : τ ∈ S
    · rw [ite_eq_left hτ, ite_eq_left hτ, ENNReal.toReal_ofReal (currentTraceProb_nonneg G hβ hJ τ)]
    · simp [hτ]
  · intro τ _
    by_cases hτ : τ ∈ S
    · simp [hτ]
    · simp [hτ]

open Classical in
lemma currentTracePMF_real_eq_tsum {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (S : Set (ConfigSpace (Sym2 V))) :
    (currentTracePMF G hβ hJ).toMeasure.real S =
      (∑' m : ↥G.edgeFinset → ℕ,
        if Sharpness.sources G (ofEdgeFun G m) = ∅ ∧ percolationField (ofEdgeFun G m) ∈ S
        then weight G β J (ofEdgeFun G m) else 0) / currentSum G β J ∅ := by
  rw [currentTracePMF_real_eq]
  have hite : ∀ τ : ConfigSpace (Sym2 V),
      (if τ ∈ S then currentTraceProb G β J τ else 0) =
        (∑' m : ↥G.edgeFinset → ℕ,
          if τ ∈ S ∧ Sharpness.sources G (ofEdgeFun G m) = ∅ ∧ percolationField (ofEdgeFun G m) = τ
          then weight G β J (ofEdgeFun G m) else 0) / currentSum G β J ∅ := by
    intro τ
    by_cases hτ : τ ∈ S
    · simp [hτ, currentTraceProb]
    · simp [hτ]
  simp_rw [hite]
  rw [← Finset.sum_div]
  have hsumm : ∀ τ : ConfigSpace (Sym2 V),
      Summable (fun m : ↥G.edgeFinset → ℕ =>
        if τ ∈ S ∧ Sharpness.sources G (ofEdgeFun G m) = ∅ ∧ percolationField (ofEdgeFun G m) = τ
        then weight G β J (ofEdgeFun G m) else 0) := fun τ =>
    Summable.of_nonneg_of_le (fun m => by
      split
      · exact weight_nonneg G β J hβ hJ _
      · exact le_rfl)
      (fun m => by
        split
        · exact le_rfl
        · exact weight_nonneg G β J hβ hJ _)
      (summable_weight_ofEdgeFun G β J hβ hJ)
  rw [← Summable.tsum_finsetSum (s := Finset.univ) fun τ _ => hsumm τ]
  congr 1
  refine tsum_congr fun m => ?_
  by_cases hs : Sharpness.sources G (ofEdgeFun G m) = ∅
  · by_cases hS : percolationField (ofEdgeFun G m) ∈ S
    · rw [Finset.sum_eq_single (percolationField (ofEdgeFun G m))]
      · simp [hs, hS]
      · intro τ _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right (by simp [hS])]
      refine Finset.sum_eq_zero fun τ _ => ?_
      by_cases heq : percolationField (ofEdgeFun G m) = τ
      · subst heq; simp [hS]
      · simp [heq]
  · simp [hs]

/-- **Exact finite-graph trace cylinder formula:** for any edge subset `F ⊆ G.edgeFinset` and
pattern `τ : ↥F → Bool`, the probability that a sourceless random current on `G` has trace `τ` on
`F` is `∑_{S ⊆ F} traceWeightJ β J F τ S * expectationJ G β J (edgeBoundary S)`. -/
theorem currentTraceProb_edgeCyl {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (F : Finset (Sym2 V)) (hF : F ⊆ G.edgeFinset) (τ : ↥F → Bool) :
    (currentTracePMF G hβ hJ).toMeasure.real (edgeCyl F τ) =
      ∑ S ∈ F.powerset, traceWeightJ β J F τ S * expectationJ G β J (edgeBoundary S) := by
  classical
  have hFnd : ∀ e ∈ F, ¬ e.IsDiag := fun e he =>
    G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (hF he))
  -- Step 1: evaluate the masked partition function for each fixed spin configuration `s`
  let gMask (s : ConfigSpace V) (e : Sym2 V) (k : ℕ) : ℝ :=
    if he : e ∈ F then
      (if decide (1 ≤ k) = τ ⟨e, he⟩ then gEdge β J s e k else 0)
    else gEdge β J s e k
  have hsumm_norm : ∀ s e, Summable (fun k => ‖gMask s e k‖) := fun s e => by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (summable_norm_gEdge β J s e)
    unfold gMask
    split_ifs <;> simp
  have hsumm_gMask : ∀ s e, Summable (gMask s e) := fun s e =>
    (hsumm_norm s e).of_norm
  have hprod_gMask : ∀ (s : ConfigSpace V) (m : ↥G.edgeFinset → ℕ),
      (∏ e : ↥G.edgeFinset, gMask s e.1 (m e)) =
        (if percolationField (ofEdgeFun G m) ∈ edgeCyl F τ
         then weight G β J (ofEdgeFun G m) * ∏ e : ↥G.edgeFinset, (bond s e.1) ^ (m e)
         else 0) := by
    intro s m
    by_cases hmem : percolationField (ofEdgeFun G m) ∈ edgeCyl F τ
    · rw [ite_eq_left hmem, ← prod_gEdge]
      refine Finset.prod_congr rfl fun e _ => ?_
      unfold gMask
      by_cases heF : e.1 ∈ F
      · rw [dite_eq_left heF]
        have htr : decide (1 ≤ m e) = τ ⟨e.1, heF⟩ := by
          have h := hmem ⟨e.1, heF⟩
          simpa [percolationField, ofEdgeFun, e.2] using h
        rw [ite_eq_left htr]
      · rw [dite_eq_right heF]
    · rw [ite_eq_right hmem]
      simp only [edgeCyl, Set.mem_ofPred_eq, not_forall] at hmem
      obtain ⟨eF, heF⟩ := hmem
      have heG : eF.1 ∈ G.edgeFinset := hF eF.2
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨eF.1, heG⟩ : ↥G.edgeFinset)) ?_
      unfold gMask
      rw [dite_eq_left eF.2]
      have hne : decide (1 ≤ m ⟨eF.1, heG⟩) ≠ τ eF := by
        simpa [percolationField, ofEdgeFun, heG] using heF
      rw [ite_eq_right hne]
  have hspin_eval : ∀ s : ConfigSpace V,
      (∑' m : ↥G.edgeFinset → ℕ,
        if percolationField (ofEdgeFun G m) ∈ edgeCyl F τ
        then weight G β J (ofEdgeFun G m) * ∏ e : ↥G.edgeFinset, (bond s e.1) ^ (m e)
        else 0) =
      boltzmannJ G β J s *
        ∑ S ∈ F.powerset, traceWeightJ β J F τ S * spinProd (edgeBoundary S) s := by
    intro s
    simp_rw [← hprod_gMask s]
    rw [← signed_prod_tsum_fubini (gMask s) (hsumm_gMask s) (hsumm_norm s) G.edgeFinset]
    have hfactor : ∀ e ∈ G.edgeFinset,
        (∑' k : ℕ, gMask s e k) =
          Real.exp (β * J e * bond s e) *
            if he : e ∈ F then
              (traceCoeff (β * J e) (τ ⟨e, he⟩) false +
               traceCoeff (β * J e) (τ ⟨e, he⟩) true * bond s e)
            else 1 := by
      intro e _
      unfold gMask
      by_cases he : e ∈ F
      · simp_rw [dite_eq_left he]
        have hbond_val : bond s e = 1 ∨ bond s e = -1 := by
          induction e using Sym2.inductionOn with
          | _ a b =>
            rw [bond_mk]
            cases ha : s a <;> cases hb : s b <;> simp [spin, ha, hb]
        have hrew : (fun k : ℕ => if decide (1 ≤ k) = τ ⟨e, he⟩ then gEdge β J s e k else 0) =
            fun k : ℕ => if decide (1 ≤ k) = τ ⟨e, he⟩
              then (β * J e * bond s e) ^ k / (k.factorial : ℝ) else 0 := by
          funext k; unfold gEdge; by_cases h : decide (1 ≤ k) = τ ⟨e, he⟩ <;> simp [h, mul_pow]
        rw [hrew]
        exact tsum_edge_trace_factor (β * J e) (bond s e) hbond_val (τ ⟨e, he⟩)
      · simp_rw [dite_eq_right he]
        rw [mul_one]
        exact tsum_gEdge β J s e
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
    have hboltz : (∏ e ∈ G.edgeFinset, Real.exp (β * J e * bond s e)) = boltzmannJ G β J s := by
      unfold boltzmannJ
      rw [← Real.exp_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [hboltz]
    congr 1
    have hrestrict :
        (∏ e ∈ G.edgeFinset,
          if he : e ∈ F then
            (traceCoeff (β * J e) (τ ⟨e, he⟩) false +
             traceCoeff (β * J e) (τ ⟨e, he⟩) true * bond s e)
          else 1) =
        ∏ e : ↥F,
          (traceCoeff (β * J e.1) (τ e) true * bond s e.1 +
           traceCoeff (β * J e.1) (τ e) false) := by
      rw [← Finset.prod_subset hF (fun e _ he => by rw [dite_eq_right he]),
        ← Finset.prod_attach F]
      refine Finset.prod_congr rfl fun e _ => by
        rw [dite_eq_left e.2]; ring
    rw [hrestrict, Finset.prod_add, Finset.powerset_univ]
    -- Reindex subsets of `F.attach` to `F.powerset`
    let ePow : Finset ↥F ≃ ↥F.powerset :=
      { toFun := fun T => ⟨T.image Subtype.val, Finset.mem_powerset.mpr fun x hx => by
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact y.2⟩
        invFun := fun S => F.attach.filter fun e => e.1 ∈ S.1
        left_inv := fun T => by
          ext e; simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_image]
          exact ⟨fun ⟨y, hy, heq⟩ => by rw [Subtype.ext heq] at hy; exact hy, fun h => ⟨e, h, rfl⟩⟩
        right_inv := fun S => by
          apply Subtype.ext
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
          exact ⟨fun ⟨y, hy, hxy⟩ => hxy ▸ hy,
            fun hx => ⟨⟨x, Finset.mem_powerset.mp S.2 hx⟩, hx, rfl⟩⟩ }
    rw [← Finset.sum_attach F.powerset, ← Equiv.sum_comp ePow.symm]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hSnd : ∀ e ∈ S.1, ¬ e.IsDiag := fun e he => hFnd e (Finset.mem_powerset.mp S.2 he)
    rw [← prod_bond_eq_spinProd_edgeBoundary s hSnd]
    have hprod_S : (∏ x ∈ ePow.symm S, traceCoeff (β * J x.1) (τ x) true * bond s x.1) =
        (∏ x ∈ ePow.symm S, traceCoeff (β * J x.1) (τ x) true) * ∏ e ∈ S.1, bond s e := by
      rw [Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
      · intro x hx; exact (Finset.mem_filter.mp hx).2
      · intro a _ b _ h; exact Subtype.ext h
      · intro e he
        exact ⟨⟨e, Finset.mem_powerset.mp S.2 he⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, he⟩, rfl⟩
      · intro _ _; rfl
    rw [hprod_S, mul_assoc, mul_comm (∏ e ∈ S.1, bond s e), ← mul_assoc]
    congr 1
    unfold traceWeightJ
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : ↥F => e.1 ∈ S.1)]
    congr 1
    · refine Finset.prod_congr rfl fun e he => ?_
      simp [(Finset.mem_filter.mp he).2]
    · have hcompl : (Finset.univ \ ePow.symm S) =
          Finset.univ.filter (fun e : ↥F => ¬ e.1 ∈ S.1) := by
        ext e; simp [ePow]
      rw [hcompl]
      refine Finset.prod_congr rfl fun e he => ?_
      simp [(Finset.mem_filter.mp he).2]
  -- Step 2: sum over all spin configurations `s` and divide by `partitionJ G β J`
  have hsum_spin :
      (∑ s : ConfigSpace V, boltzmannJ G β J s *
        ∑ S ∈ F.powerset, traceWeightJ β J F τ S * spinProd (edgeBoundary S) s) =
      (2 : ℝ) ^ Fintype.card V *
        ∑' m : ↥G.edgeFinset → ℕ,
          if Sharpness.sources G (ofEdgeFun G m) = ∅ ∧
              percolationField (ofEdgeFun G m) ∈ edgeCyl F τ
          then weight G β J (ofEdgeFun G m) else 0 := by
    simp_rw [← hspin_eval]
    have hsumm_m : ∀ s : ConfigSpace V,
        Summable (fun m : ↥G.edgeFinset → ℕ =>
          if percolationField (ofEdgeFun G m) ∈ edgeCyl F τ
          then weight G β J (ofEdgeFun G m) * ∏ e : ↥G.edgeFinset, (bond s e.1) ^ (m e)
          else 0) := fun s =>
      (summable_prod_signed (gMask s) (hsumm_norm s) G.edgeFinset).congr (hprod_gMask s)
    rw [← Summable.tsum_finsetSum (s := Finset.univ) fun s _ => hsumm_m s, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    by_cases hmem : percolationField (ofEdgeFun G m) ∈ edgeCyl F τ
    · simp only [hmem, and_true, ↓reduceIte]
      rw [← Finset.mul_sum]
      have hsp : (∑ s : ConfigSpace V, ∏ e : ↥G.edgeFinset, (bond s e.1) ^ (m e)) =
          if Sharpness.sources G (ofEdgeFun G m) = ∅ then (2 : ℝ) ^ Fintype.card V else 0 := by
        have h1 : ∀ s : ConfigSpace V,
            (∏ e : ↥G.edgeFinset, (bond s e.1) ^ (m e)) =
              spinProd (∅ : Finset V) s * ∏ e ∈ G.edgeFinset, (bond s e) ^ (ofEdgeFun G m e) := by
          intro s; rw [spinProd_empty, one_mul, prod_bond_pow_ofEdgeFun]
        simp_rw [h1]
        exact spinSum_monomial_eq G ∅ (ofEdgeFun G m)
      rw [hsp]
      by_cases hs : Sharpness.sources G (ofEdgeFun G m) = ∅ <;> simp [hs, mul_comm]
    · simp [hmem]
  rw [currentTracePMF_real_eq_tsum]
  have h2pos : (2 : ℝ) ^ Fintype.card V ≠ 0 := by positivity
  rw [← mul_div_mul_left _ _ h2pos, ← partitionJ_eq_currentSum, ← hsum_spin]
  have hrew : (∑ s : ConfigSpace V, boltzmannJ G β J s *
        ∑ S ∈ F.powerset, traceWeightJ β J F τ S * spinProd (edgeBoundary S) s) =
      ∑ S ∈ F.powerset, traceWeightJ β J F τ S *
        ∑ s : ConfigSpace V, spinProd (edgeBoundary S) s * boltzmannJ G β J s := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [hrew, Finset.sum_div]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold expectationJ
  ring

/-- Insertion-tolerance constant for random-current traces at inverse temperature `β`. -/
noncomputable def cCur (β : ℝ) : ℝ := min 1 (β ^ 2 / 2) / 2

lemma cCur_pos {β : ℝ} (hβ : 0 < β) : 0 < cCur β := by
  unfold cCur
  have h1 : (0 : ℝ) < β ^ 2 / 2 := by positivity
  exact div_pos (lt_min zero_lt_one h1) (by norm_num)

/-- **Single-edge insertion tolerance for finite-graph sourceless random currents:** for any edge
`e₀ ∈ G.edgeFinset` with `J e₀ = 1` and any trace event `S`,
`cCur β · P(setOpen e₀ ⁻¹' S) ≤ P(S)`. -/
theorem currentTraceProb_singleOpen_bound {β : ℝ} (hβ : 0 < β) {J : Sym2 V → ℝ}
    (hJ : ∀ e, 0 ≤ J e) {e₀ : Sym2 V} (he₀ : e₀ ∈ G.edgeFinset) (hJe₀ : J e₀ = 1)
    (S : Set (ConfigSpace (Sym2 V))) :
    cCur β * (currentTracePMF G hβ.le hJ).toMeasure.real (setOpen e₀ ⁻¹' S) ≤
      (currentTracePMF G hβ.le hJ).toMeasure.real S := by
  classical
  rw [currentTracePMF_real_eq_tsum, currentTracePMF_real_eq_tsum]
  have hZpos : 0 < currentSum G β J ∅ := currentSum_empty_pos G β J
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hZpos.le
  let e₀' : ↥G.edgeFinset := ⟨e₀, he₀⟩
  let fPos : (↥G.edgeFinset → ℕ) → ℝ := fun m =>
    if Sharpness.sources G (ofEdgeFun G m) = ∅ ∧ 1 ≤ m e₀' ∧
        setOpen e₀ (percolationField (ofEdgeFun G m)) ∈ S
    then weight G β J (ofEdgeFun G m) else 0
  let fZero : (↥G.edgeFinset → ℕ) → ℝ := fun m =>
    if Sharpness.sources G (ofEdgeFun G m) = ∅ ∧ m e₀' = 0 ∧
        setOpen e₀ (percolationField (ofEdgeFun G m)) ∈ S
    then weight G β J (ofEdgeFun G m) else 0
  let fRhs : (↥G.edgeFinset → ℕ) → ℝ := fun m =>
    if Sharpness.sources G (ofEdgeFun G m) = ∅ ∧ percolationField (ofEdgeFun G m) ∈ S
    then weight G β J (ofEdgeFun G m) else 0
  have hWsum := summable_weight_ofEdgeFun G β J hβ.le hJ
  have hSpos : Summable fPos :=
    Summable.of_nonneg_of_le
      (fun m => by unfold fPos; split <;> [exact weight_nonneg G β J hβ.le hJ _; exact le_rfl])
      (fun m => by unfold fPos; split <;> [exact le_rfl; exact weight_nonneg G β J hβ.le hJ _])
      hWsum
  have hSzero : Summable fZero :=
    Summable.of_nonneg_of_le
      (fun m => by unfold fZero; split <;> [exact weight_nonneg G β J hβ.le hJ _; exact le_rfl])
      (fun m => by unfold fZero; split <;> [exact le_rfl; exact weight_nonneg G β J hβ.le hJ _])
      hWsum
  have hSrhs : Summable fRhs :=
    Summable.of_nonneg_of_le
      (fun m => by unfold fRhs; split <;> [exact weight_nonneg G β J hβ.le hJ _; exact le_rfl])
      (fun m => by unfold fRhs; split <;> [exact le_rfl; exact weight_nonneg G β J hβ.le hJ _])
      hWsum
  have hsplit : (∑' m : ↥G.edgeFinset → ℕ,
      if Sharpness.sources G (ofEdgeFun G m) = ∅ ∧
          percolationField (ofEdgeFun G m) ∈ setOpen e₀ ⁻¹' S
      then weight G β J (ofEdgeFun G m) else 0) = (∑' m, fPos m) + (∑' m, fZero m) := by
    rw [← hSpos.tsum_add hSzero]
    refine tsum_congr fun m => ?_
    unfold fPos fZero
    by_cases h0 : m e₀' = 0
    · simp [h0]
    · have h1 : 1 ≤ m e₀' := Nat.one_le_iff_ne_zero.mpr h0
      simp [h0, h1]
  -- Piece 1: `m e₀' ≥ 1` leaves `trace` unchanged under `setOpen e₀`
  have hle1 : (∑' m, fPos m) ≤ ∑' m, fRhs m := by
    refine hSpos.tsum_le_tsum (fun m => ?_) hSrhs
    unfold fPos fRhs
    by_cases h : Sharpness.sources G (ofEdgeFun G m) = ∅ ∧ 1 ≤ m e₀' ∧
        setOpen e₀ (percolationField (ofEdgeFun G m)) ∈ S
    · obtain ⟨hsrc, hm1, hmem⟩ := h
      have heq : setOpen e₀ (percolationField (ofEdgeFun G m)) =
          percolationField (ofEdgeFun G m) := by
        funext e
        by_cases hee : e = e₀
        · subst hee; simp [percolationField, ofEdgeFun, he₀, hm1, e₀']
        · rw [setOpen_of_ne hee]
      rw [heq] at hmem
      simp [hsrc, hm1, hmem, heq]
    · rw [ite_eq_right h]
      split
      · exact weight_nonneg G β J hβ.le hJ _
      · exact le_rfl
  -- Piece 2: on `m e₀' = 0`, `m ↦ update m e₀' 2` injects into `fRhs` with factor `β² / 2`
  have hle2 : (β ^ 2 / 2) * (∑' m, fZero m) ≤ ∑' m, fRhs m := by
    let g : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) := fun m => Function.update m e₀' 2
    let hBack : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) := fun m => Function.update m e₀' 0
    have hcomp_val : ∀ m : ↥G.edgeFinset → ℕ,
        (β ^ 2 / 2) * fZero m =
          if m e₀' = 0 then (if (g m) e₀' = 2 then fRhs (g m) else 0) else 0 := by
      intro m
      by_cases hm0 : m e₀' = 0
      · have hge : (g m) e₀' = 2 := by simp [g]
        rw [ite_eq_left hm0, ite_eq_left hge]
        have hsrc_iff :
            Sharpness.sources G (ofEdgeFun G (g m)) = Sharpness.sources G (ofEdgeFun G m) := by
          ext v
          simp only [Sharpness.mem_sources]
          have hflux : Sharpness.incidentFlux G (ofEdgeFun G (g m)) v =
              Sharpness.incidentFlux G (ofEdgeFun G m) v + if v ∈ e₀ then 2 else 0 := by
            unfold Sharpness.incidentFlux
            by_cases hv : v ∈ e₀
            · rw [ite_eq_left hv]
              have hemem : e₀ ∈ G.edgeFinset.filter (fun e => v ∈ e) :=
                Finset.mem_filter.mpr ⟨he₀, hv⟩
              rw [← Finset.add_sum_erase _ _ hemem, ← Finset.add_sum_erase _ _ hemem]
              have hsame : ∑ e ∈ (G.edgeFinset.filter fun e => v ∈ e).erase e₀,
                  ofEdgeFun G (g m) e =
                ∑ e ∈ (G.edgeFinset.filter fun e => v ∈ e).erase e₀, ofEdgeFun G m e := by
                refine Finset.sum_congr rfl fun e he => ?_
                have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
                have heG : e ∈ G.edgeFinset := (Finset.mem_filter.mp (Finset.mem_erase.mp he).2).1
                have hne' : (⟨e, heG⟩ : ↥G.edgeFinset) ≠ e₀' :=
                  fun h => hne (congrArg Subtype.val h)
                simp [ofEdgeFun, heG, g, hne']
              rw [hsame]
              have hval1 : ofEdgeFun G (g m) e₀ = 2 := by
                simp [ofEdgeFun, he₀, g, e₀']
              have hval0 : ofEdgeFun G m e₀ = 0 := by
                simp [ofEdgeFun, he₀, hm0, e₀']
              rw [hval1, hval0]; omega
            · rw [ite_eq_right hv, add_zero]
              refine Finset.sum_congr rfl fun e he => ?_
              have hne : e ≠ e₀ := fun h => hv (h ▸ (Finset.mem_filter.mp he).2)
              have heG : e ∈ G.edgeFinset := (Finset.mem_filter.mp he).1
              have hne' : (⟨e, heG⟩ : ↥G.edgeFinset) ≠ e₀' := fun h => hne (congrArg Subtype.val h)
              simp [ofEdgeFun, heG, g, hne']
          rw [hflux]
          by_cases hv : v ∈ e₀
          · rw [ite_eq_left hv]
            exact ⟨fun ⟨k, hk⟩ => ⟨k - 1, by omega⟩, fun ⟨k, hk⟩ => ⟨k + 1, by omega⟩⟩
          · rw [ite_eq_right hv, add_zero]
        have htrace : percolationField (ofEdgeFun G (g m)) =
            setOpen e₀ (percolationField (ofEdgeFun G m)) := by
          funext e
          by_cases hee : e = e₀
          · subst hee; simp [percolationField, ofEdgeFun, he₀, g, e₀']
          · rw [setOpen_of_ne hee]
            by_cases heG : e ∈ G.edgeFinset
            · have hne' : (⟨e, heG⟩ : ↥G.edgeFinset) ≠ e₀' := fun h => hee (congrArg Subtype.val h)
              simp [percolationField, ofEdgeFun, heG, g, hne']
            · simp [percolationField, ofEdgeFun, heG]
        have hwt : weight G β J (ofEdgeFun G (g m)) =
            (β ^ 2 / 2) * weight G β J (ofEdgeFun G m) := by
          rw [weight_ofEdgeFun, weight_ofEdgeFun,
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ e₀'),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ e₀')]
          have hprod_eq : ∏ e ∈ Finset.univ.erase e₀',
              (β * J e.1) ^ (g m e) / ((g m e).factorial : ℝ) =
            ∏ e ∈ Finset.univ.erase e₀', (β * J e.1) ^ (m e) / ((m e).factorial : ℝ) := by
            refine Finset.prod_congr rfl fun e he => ?_
            have hne : e ≠ e₀' := (Finset.mem_erase.mp he).1
            simp [g, hne]
          rw [hprod_eq, hge, hm0]
          simp [e₀', hJe₀]
        unfold fZero fRhs
        rw [hsrc_iff, htrace, hwt]
        by_cases h1 : Sharpness.sources G (ofEdgeFun G m) = ∅ ∧
            setOpen e₀ (percolationField (ofEdgeFun G m)) ∈ S
        · simp [h1.1, h1.2, hm0]
        · rw [ite_eq_right (by tauto), ite_eq_right h1, mul_zero]
      · simp [fZero, hm0]
    rw [← tsum_mul_left]
    simp_rw [hcomp_val]
    let f2 : (↥G.edgeFinset → ℕ) → ℝ := fun m => if m e₀' = 2 then fRhs m else 0
    have hSf2 : Summable f2 :=
      Summable.of_nonneg_of_le
        (fun m => by
          unfold f2 fRhs
          split_ifs <;> [exact weight_nonneg G β J hβ.le hJ _; exact le_rfl; exact le_rfl])
        (fun m => by
          unfold f2 fRhs
          split_ifs <;>
            [exact le_rfl; exact weight_nonneg G β J hβ.le hJ _;
              exact weight_nonneg G β J hβ.le hJ _])
        hWsum
    have htsum_eq : (∑' m : ↥G.edgeFinset → ℕ,
        if m e₀' = 0 then (if g m e₀' = 2 then fRhs (g m) else 0) else 0) =
        ∑' m' : ↥G.edgeFinset → ℕ, f2 m' := by
      -- Bijection between `{m | m e₀' = 0}` and `{m' | m' e₀' = 2}` via swapping `0 ↔ 2` at `e₀'`
      let sw : (↥G.edgeFinset → ℕ) ≃ (↥G.edgeFinset → ℕ) :=
        { toFun := fun m =>
            if m e₀' = 0 then Function.update m e₀' 2
            else if m e₀' = 2 then Function.update m e₀' 0
            else m
          invFun := fun m =>
            if m e₀' = 0 then Function.update m e₀' 2
            else if m e₀' = 2 then Function.update m e₀' 0
            else m
          left_inv := fun m => by
            by_cases h0 : m e₀' = 0
            · simp only [h0, ↓reduceIte, Function.update_self, OfNat.ofNat_ne_zero]
              funext e; by_cases he : e = e₀' <;> simp [he, h0]
            · by_cases h2 : m e₀' = 2
              · simp only [h2, ↓reduceIte]
                funext e; by_cases he : e = e₀' <;> simp [he, h2]
              · simp [h0, h2]
          right_inv := fun m => by
            by_cases h0 : m e₀' = 0
            · simp only [h0, ↓reduceIte, Function.update_self, OfNat.ofNat_ne_zero]
              funext e; by_cases he : e = e₀' <;> simp [he, h0]
            · by_cases h2 : m e₀' = 2
              · simp only [h2, ↓reduceIte]
                funext e; by_cases he : e = e₀' <;> simp [he, h2]
              · simp [h0, h2] }
      rw [← sw.tsum_eq f2]
      refine tsum_congr fun m => ?_
      by_cases h0 : m e₀' = 0
      · simp [sw, f2, g, h0]
      · by_cases h2 : m e₀' = 2
        · simp [sw, f2, h2]
        · simp [sw, f2, h0, h2]
    rw [htsum_eq]
    refine hSf2.tsum_le_tsum (fun m => ?_) hSrhs
    unfold f2 fRhs
    split_ifs <;> [exact le_rfl; exact le_rfl; exact weight_nonneg G β J hβ.le hJ _; exact le_rfl]
  rw [hsplit]
  have hc1 : cCur β ≤ 1 / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hc2 : cCur β ≤ (β ^ 2 / 2) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hnn1 : 0 ≤ ∑' m, fPos m := tsum_nonneg fun m => by
    unfold fPos; split <;> [exact weight_nonneg G β J hβ.le hJ _; exact le_rfl]
  have hnn2 : 0 ≤ ∑' m, fZero m := tsum_nonneg fun m => by
    unfold fZero; split <;> [exact weight_nonneg G β J hβ.le hJ _; exact le_rfl]
  nlinarith

end FiniteGraphTrace

/-! ## C. Full-sequence convergence of finite-volume Ising spin-product correlations -/

section SpinProdFullConvergence

variable {d : ℕ}

lemma integral_spinProd_eq_sum_multiOpen (μ : Measure (ConfigSpace (Site d)))
    [IsProbabilityMeasure μ] (A : Finset (Site d)) :
    (∫ ω, spinProd A ω ∂μ) =
      ∑ T ∈ A.powerset,
        (2 : ℝ) ^ T.card * (-1 : ℝ) ^ (A \ T).card * μ.real (fmu_multiOpen T) := by
  have hpt : ∀ ω : ConfigSpace (Site d),
      spinProd A ω =
        ∑ T ∈ A.powerset, (2 : ℝ) ^ T.card * (-1 : ℝ) ^ (A \ T).card *
          (fmu_multiOpen T).indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    unfold spinProd
    have hsp : ∀ x ∈ A, spin ω x = (if ω x = true then (2 : ℝ) else 0) + (-1 : ℝ) := by
      intro x _
      cases h : ω x
      · simp [spin, h]
      · simp [spin, h]; norm_num
    rw [Finset.prod_congr rfl hsp, Finset.prod_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_const]
    have h2 : (∏ x ∈ T, if ω x = true then (2 : ℝ) else 0) =
        (2 : ℝ) ^ T.card * (fmu_multiOpen T).indicator (fun _ => (1 : ℝ)) ω := by
      by_cases hT : ω ∈ fmu_multiOpen T
      · rw [Set.indicator_of_mem hT, mul_one]
        have : ∀ x ∈ T, (if ω x = true then (2 : ℝ) else 0) = 2 := fun x hx => by
          rw [ite_eq_left (hT x hx)]
        rw [Finset.prod_congr rfl this, Finset.prod_const]
      · rw [Set.indicator_of_notMem hT, mul_zero]
        simp only [fmu_multiOpen, Set.mem_ofPred_eq, not_forall] at hT
        obtain ⟨x, hx, hne⟩ := hT
        exact Finset.prod_eq_zero hx (by simp [hne])
    rw [h2]; ring
  simp_rw [hpt]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun T _ => ?_
    rw [integral_const_mul,
      integral_indicator_const (1 : ℝ) (ipe_multiOpen_isClopen T).isOpen.measurableSet,
      smul_eq_mul, mul_one]
  · intro T _
    exact ((integrable_const (1 : ℝ)).indicator
      (ipe_multiOpen_isClopen T).isOpen.measurableSet).const_mul _

/-- Full-sequence convergence of finite-volume plus-boundary Ising spin-product correlations. -/
theorem plusMeasure_spinProd_tendsto {β : ℝ} (hβ : 0 ≤ β) (A : Finset (Site d)) :
    Tendsto (fun m => ∫ ω, spinProd A ω ∂(plusMeasure d m β 0 : Measure (ConfigSpace (Site d))))
      atTop (𝓝 (∫ ω, spinProd A ω ∂(plusState d β 0 : Measure (ConfigSpace (Site d))))) := by
  obtain ⟨φ, hφ, hconv⟩ := plusState_isInfiniteVolumeState d β 0
  simp_rw [integral_spinProd_eq_sum_multiOpen]
  refine tendsto_finset_sum_real _ fun T _ => ?_
  exact (itb_plus_multiOpen_full_tendsto hβ le_rfl T hφ hconv).const_mul _

/-- Full-sequence convergence of finite-volume free-boundary Ising spin-product correlations
(directly from GKS II monotonicity in `CriticalFreeAxisDecay`). -/
theorem freeMeasure_spinProd_tendsto {β : ℝ} (hβ : 0 ≤ β) (A : Finset (Site d)) :
    Tendsto (fun m => ∫ ω, spinProd A ω ∂(freeMeasure d m β 0 : Measure (ConfigSpace (Site d))))
      atTop (𝓝 (∫ ω, spinProd A ω ∂(freeState d β 0 : Measure (ConfigSpace (Site d))))) :=
  integral_freeMeasure_spinProd_tendsto_freeState d β hβ A

end SpinProdFullConvergence

/-! ## D. Finite- and infinite-volume lattice random-current trace measures -/

section LatticeTraceMeasures

variable {d : ℕ}

/-- The coupling on `withGhost (graphS d (boxFinset d n))` representing the `+` boundary condition
in `boxFinset d n`. -/
noncomputable def plusGhostCoupling (d n : ℕ) :
    Sym2 (Option {v : Site d // v ∈ boxFinset d n}) → ℝ :=
  vertexGhostCoupling
    (unitEdgeCoupling (graphS d (boxFinset d n)))
    (plusBoundaryField (boxFinset d n))

lemma plusGhostCoupling_nonneg (d n : ℕ)
    (e : Sym2 (Option {v : Site d // v ∈ boxFinset d n})) :
    0 ≤ plusGhostCoupling d n e := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    rcases a with _ | x <;> rcases b with _ | y
    · exact le_rfl
    · rw [Sym2.eq_swap]; exact plusBoundaryField_nonneg _ y
    · exact plusBoundaryField_nonneg _ x
    · exact unitEdgeCoupling_nonneg _ _

/-- Equivalence between `boxFinset d n` vertices and `boxVerts d n`. -/
noncomputable def boxFinsetVertsEquiv (d n : ℕ) :
    {v : Site d // v ∈ boxFinset d n} ≃ boxVerts d n where
  toFun x := ⟨x.1, mem_boxFinset.mp x.2⟩
  invFun x := ⟨x.1, mem_boxFinset.mpr x.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Inclusion of edges of `graphS d (boxFinset d n)` into `Sym2 (Site d)`. -/
def boxFinsetEdgeIncl (d n : ℕ) :
    Sym2 {v : Site d // v ∈ boxFinset d n} → Sym2 (Site d) :=
  Sym2.map Subtype.val

lemma boxFinsetEdgeIncl_injective (d n : ℕ) : Function.Injective (boxFinsetEdgeIncl d n) :=
  Sym2.map.injective Subtype.val_injective

/-- Lift a bond configuration on `boxFinset d n` to `Sym2 (Site d)`, setting edges outside
`graphS d (boxFinset d n)` to `false`. -/
noncomputable def liftBoxFinsetTrace (d n : ℕ)
    (τ : ConfigSpace (Sym2 {v : Site d // v ∈ boxFinset d n})) :
    ConfigSpace (Sym2 (Site d)) :=
  fun e =>
    if h : ∃ eb : Sym2 {v : Site d // v ∈ boxFinset d n},
        eb ∈ (graphS d (boxFinset d n)).edgeFinset ∧ boxFinsetEdgeIncl d n eb = e
    then τ h.choose else false

lemma measurable_liftBoxFinsetTrace (d n : ℕ) : Measurable (liftBoxFinsetTrace d n) :=
  Measurable.of_discrete

/-- Lift a bond configuration on `withGhost (graphS d (boxFinset d n))` to `Sym2 (Site d)` by
retaining only interior edges of `graphS d (boxFinset d n)`. -/
noncomputable def liftPlusTrace (d n : ℕ)
    (τ : ConfigSpace (Sym2 (Option {v : Site d // v ∈ boxFinset d n}))) :
    ConfigSpace (Sym2 (Site d)) :=
  liftBoxFinsetTrace d n (fun eb => τ (Sym2.map some eb))

lemma measurable_liftPlusTrace (d n : ℕ) : Measurable (liftPlusTrace d n) :=
  Measurable.of_discrete

lemma liftBoxFinsetTrace_of_mem (d n : ℕ)
    (τ : ConfigSpace (Sym2 {v : Site d // v ∈ boxFinset d n}))
    {eb : Sym2 {v : Site d // v ∈ boxFinset d n}}
    (heb : eb ∈ (graphS d (boxFinset d n)).edgeFinset) :
    liftBoxFinsetTrace d n τ (boxFinsetEdgeIncl d n eb) = τ eb := by
  unfold liftBoxFinsetTrace
  have hex : ∃ eb' : Sym2 {v : Site d // v ∈ boxFinset d n},
      eb' ∈ (graphS d (boxFinset d n)).edgeFinset ∧
        boxFinsetEdgeIncl d n eb' = boxFinsetEdgeIncl d n eb := ⟨eb, heb, rfl⟩
  rw [dite_eq_left hex]
  have heq : hex.choose = eb := boxFinsetEdgeIncl_injective d n hex.choose_spec.2
  rw [heq]

lemma liftBoxFinsetTrace_of_not_lattice (d n : ℕ)
    (τ : ConfigSpace (Sym2 {v : Site d // v ∈ boxFinset d n}))
    {e : Sym2 (Site d)} (he : e ∉ (hypercubicLattice d).edgeSet) :
    liftBoxFinsetTrace d n τ e = false := by
  unfold liftBoxFinsetTrace
  rw [dite_eq_right]
  rintro ⟨eb, heb, rfl⟩
  apply he
  induction eb using Sym2.inductionOn with
  | _ x y =>
    have hmem : s(x, y) ∈ (graphS d (boxFinset d n)).edgeSet :=
      (SimpleGraph.mem_edgeFinset (G := graphS d (boxFinset d n))).mp heb
    exact hmem

/-- Finite-volume free random-current trace measure on `boxFinset d n`. -/
noncomputable def freeCurrentTraceMeasure (d n : ℕ) {β : ℝ} (hβ : 0 < β) :
    ProbabilityMeasure (ConfigSpace (Sym2 (Site d))) :=
  ⟨((currentTracePMF (graphS d (boxFinset d n)) hβ.le
      (fun _ => zero_le_one)).toMeasure).map (liftBoxFinsetTrace d n),
    (Measure.isProbabilityMeasure_map_iff
      (measurable_liftBoxFinsetTrace d n).aemeasurable).mpr inferInstance⟩

/-- Finite-volume plus random-current trace measure on `boxFinset d n` (interior edges). -/
noncomputable def plusCurrentTraceMeasure (d n : ℕ) {β : ℝ} (hβ : 0 < β) :
    ProbabilityMeasure (ConfigSpace (Sym2 (Site d))) :=
  ⟨((currentTracePMF (withGhost (graphS d (boxFinset d n))) hβ.le
      (plusGhostCoupling_nonneg d n)).toMeasure).map (liftPlusTrace d n),
    (Measure.isProbabilityMeasure_map_iff
      (measurable_liftPlusTrace d n).aemeasurable).mpr inferInstance⟩

lemma freeCurrentTraceMeasure_nonLattice_eq_zero (d n : ℕ) {β : ℝ} (hβ : 0 < β)
    {e : Sym2 (Site d)} (he : e ∉ (hypercubicLattice d).edgeSet) :
    (freeCurrentTraceMeasure d n hβ : Measure (ConfigSpace (Sym2 (Site d)))).real
      {ω | ω e = true} = 0 := by
  have hmeas : MeasurableSet ({ω : ConfigSpace (Sym2 (Site d)) | ω e = true}) := by
    change MeasurableSet ((fun ω : ConfigSpace (Sym2 (Site d)) => ω e) ⁻¹' {true})
    exact (measurable_pi_apply e) MeasurableSet.of_discrete
  change ((currentTracePMF (graphS d (boxFinset d n)) hβ.le
    (fun _ => zero_le_one)).toMeasure.map (liftBoxFinsetTrace d n)).real _ = 0
  rw [Measure.real, Measure.map_apply (measurable_liftBoxFinsetTrace d n) hmeas]
  have hempty : liftBoxFinsetTrace d n ⁻¹' {ω | ω e = true} = ∅ := by
    ext τ; simp [liftBoxFinsetTrace_of_not_lattice d n τ he]
  rw [hempty, measure_empty, ENNReal.toReal_zero]

lemma plusCurrentTraceMeasure_nonLattice_eq_zero (d n : ℕ) {β : ℝ} (hβ : 0 < β)
    {e : Sym2 (Site d)} (he : e ∉ (hypercubicLattice d).edgeSet) :
    (plusCurrentTraceMeasure d n hβ : Measure (ConfigSpace (Sym2 (Site d)))).real
      {ω | ω e = true} = 0 := by
  have hmeas : MeasurableSet ({ω : ConfigSpace (Sym2 (Site d)) | ω e = true}) := by
    change MeasurableSet ((fun ω : ConfigSpace (Sym2 (Site d)) => ω e) ⁻¹' {true})
    exact (measurable_pi_apply e) MeasurableSet.of_discrete
  change ((currentTracePMF (withGhost (graphS d (boxFinset d n))) hβ.le
    (plusGhostCoupling_nonneg d n)).toMeasure.map (liftPlusTrace d n)).real _ = 0
  rw [Measure.real, Measure.map_apply (measurable_liftPlusTrace d n) hmeas]
  have hempty : liftPlusTrace d n ⁻¹' {ω | ω e = true} = ∅ := by
    ext τ; simp [liftPlusTrace, liftBoxFinsetTrace_of_not_lattice d n _ he]
  rw [hempty, measure_empty, ENNReal.toReal_zero]

/-- Link `expectationJ` on `graphS d (boxFinset d n)` to `freeMeasure d n β 0`. -/
lemma expectationJ_graphS_eq_integral_freeMeasure (d n : ℕ) (β : ℝ)
    (A : Finset {v : Site d // v ∈ boxFinset d n}) :
    expectationJ (graphS d (boxFinset d n)) β (fun _ => 1) A =
      ∫ ω, spinProd (A.image Subtype.val) ω
        ∂(freeMeasure d n β 0 : Measure (ConfigSpace (Site d))) := by
  classical
  have hsub : ((A.image Subtype.val : Finset (Site d)) : Set (Site d)) ⊆ box d n := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact mem_boxFinset.mp v.2
  rw [integral_freeMeasure_spinProd d n β 0 (A.image Subtype.val) hsub]
  change expectationJ (graphS d (boxFinset d n)) β (fun _ => 1) A =
    isingExpectation (boxGraph d n) β 0 (spinProd (boxSpinSupport d n (A.image Subtype.val)))
  rw [expectationJ_one_eq_isingExpectation]
  -- Transport along the graph isomorphism `boxFinsetVertsEquiv d n`
  let eV := boxFinsetVertsEquiv d n
  let eCfg : ConfigSpace {v : Site d // v ∈ boxFinset d n} ≃ ConfigSpace (boxVerts d n) :=
    Equiv.arrowCongr eV (Equiv.refl Bool)
  have hsupp : boxSpinSupport d n (A.image Subtype.val) = A.image eV := by
    ext z
    simp only [boxSpinSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨v, hvA, hvz⟩
      exact ⟨v, hvA, Subtype.ext hvz⟩
    · rintro ⟨v, hvA, rfl⟩
      exact ⟨v, hvA, rfl⟩
  have hedge : (boxGraph d n).edgeFinset =
      (graphS d (boxFinset d n)).edgeFinset.image (Sym2.map eV) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image]
      constructor
      · intro hadj
        exact ⟨s(eV.symm a, eV.symm b), hadj, by simp [Sym2.map_mk]⟩
      · rintro ⟨f, hf, hfe⟩
        induction f using Sym2.inductionOn with
        | _ x y =>
          rw [Sym2.map_mk, Sym2.eq_iff] at hfe
          rcases hfe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hf
          · exact hf.symm
  have hwt : ∀ s : ConfigSpace {v : Site d // v ∈ boxFinset d n},
      isingWeight (boxGraph d n) β 0 (eCfg s) = isingWeight (graphS d (boxFinset d n)) β 0 s := by
    intro s
    unfold isingWeight hamiltonian
    suffices hsum : (∑ e ∈ (boxGraph d n).edgeFinset, bond (eCfg s) e) =
        ∑ e ∈ (graphS d (boxFinset d n)).edgeFinset, bond s e by
      simp [hsum]
    rw [hedge, Finset.sum_image (fun a _ b _ h => Sym2.map.injective eV.injective h)]
    refine Finset.sum_congr rfl fun e _ => ?_
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp [Sym2.map_mk, bond_mk, spin, eCfg]
  have hZ : isingZ (boxGraph d n) β 0 = isingZ (graphS d (boxFinset d n)) β 0 := by
    unfold isingZ
    rw [← eCfg.sum_comp]
    exact Finset.sum_congr rfl fun s _ => hwt s
  rw [hsupp]
  unfold isingExpectation isingProb
  rw [← eCfg.sum_comp, hZ]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hwt s]
  congr 1
  unfold spinProd
  rw [Finset.prod_image (fun a _ b _ h => eV.injective h)]
  refine Finset.prod_congr rfl fun x _ => ?_
  simp [spin, eCfg]

/-- Link `expectationJ` on `withGhost (graphS d (boxFinset d n))` to `plusMeasure d n β 0` for
even-cardinality vertex sets `A`. -/
lemma expectationJ_plusGhost_eq_integral_plusMeasure (d n : ℕ) (β : ℝ)
    (A : Finset {v : Site d // v ∈ boxFinset d n}) (hA : Even A.card) :
    expectationJ (withGhost (graphS d (boxFinset d n))) β (plusGhostCoupling d n)
        (A.map someEmb) =
      ∫ ω, spinProd (A.image Subtype.val) ω
        ∂(plusMeasure d n β 0 : Measure (ConfigSpace (Site d))) := by
  rw [plusGhostCoupling, vertexGhost_expectation_eq (graphS d (boxFinset d n)) β _ _ A hA,
    ← iptp_gvPlusMeasure_eq_plusMeasure, gvPlusMeasure, integral_gvMeasure_eq_sum]
  unfold vertexFieldExpectation
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [gvPlusProb_eq_vertexField, div_mul_eq_mul_div, mul_comm]
  congr 1; congr 1
  unfold spinProd
  rw [Finset.prod_image (fun a _ b _ h => Subtype.ext h)]
  refine Finset.prod_congr rfl fun x _ => ?_
  simp [spin, gvGlue, x.2]

lemma exists_boxFinsetEdge_of_mem {d n : ℕ} {e : Sym2 (Site d)}
    (hlat : e ∈ (hypercubicLattice d).edgeSet) (hbox : ∀ v ∈ e, v ∈ box d n) :
    ∃ eb : Sym2 {v : Site d // v ∈ boxFinset d n},
      eb ∈ (graphS d (boxFinset d n)).edgeFinset ∧ boxFinsetEdgeIncl d n eb = e := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    refine ⟨s(⟨a, mem_boxFinset.mpr (hbox a (Sym2.mem_mk_left a b))⟩,
      ⟨b, mem_boxFinset.mpr (hbox b (Sym2.mem_mk_right a b))⟩), ?_, rfl⟩
    exact SimpleGraph.mem_edgeFinset.mpr hlat

/-- Exact finite-volume trace cylinder formula for `freeCurrentTraceMeasure d n hβ`. -/
theorem freeCurrentTraceMeasure_edgeCyl (d n : ℕ) {β : ℝ} (hβ : 0 < β)
    (F : Finset (Sym2 (Site d)))
    (hFlat : ∀ e ∈ F, e ∈ (hypercubicLattice d).edgeSet)
    (hFbox : (edgeVertices F : Set (Site d)) ⊆ box d n) (τ : ↥F → Bool) :
    (freeCurrentTraceMeasure d n hβ : Measure _).real (edgeCyl F τ) =
      ∑ S ∈ F.powerset, traceWeight β F τ S *
        ∫ σ, spinProd (edgeBoundary S) σ
          ∂(freeMeasure d n β 0 : Measure (ConfigSpace (Site d))) := by
  classical
  let pullE : ↥F → Sym2 {v : Site d // v ∈ boxFinset d n} := fun e =>
    (exists_boxFinsetEdge_of_mem (hFlat e.1 e.2)
      (fun v hv => hFbox (mem_edgeVertices.mpr ⟨e.1, e.2, hv⟩))).choose
  have hpull_mem : ∀ e : ↥F, pullE e ∈ (graphS d (boxFinset d n)).edgeFinset := fun e =>
    (exists_boxFinsetEdge_of_mem (hFlat e.1 e.2)
      (fun v hv => hFbox (mem_edgeVertices.mpr ⟨e.1, e.2, hv⟩))).choose_spec.1
  have hpull_eq : ∀ e : ↥F, boxFinsetEdgeIncl d n (pullE e) = e.1 := fun e =>
    (exists_boxFinsetEdge_of_mem (hFlat e.1 e.2)
      (fun v hv => hFbox (mem_edgeVertices.mpr ⟨e.1, e.2, hv⟩))).choose_spec.2
  have hpull_inj : Function.Injective pullE := fun a b hab =>
    Subtype.ext (by rw [← hpull_eq a, ← hpull_eq b, hab])
  let Fb : Finset (Sym2 {v : Site d // v ∈ boxFinset d n}) := F.attach.image pullE
  have hFb_sub : Fb ⊆ (graphS d (boxFinset d n)).edgeFinset := by
    intro eb heb
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp heb
    exact hpull_mem e
  let τb : ↥Fb → Bool := fun eb => τ (Finset.mem_image.mp eb.2).choose
  have hpre : liftBoxFinsetTrace d n ⁻¹' edgeCyl F τ = edgeCyl Fb τb := by
    ext ω
    simp only [Set.mem_preimage, edgeCyl, Set.mem_ofPred_eq]
    constructor
    · intro h eb
      have hch := (Finset.mem_image.mp eb.2).choose_spec.2
      have hval := h (Finset.mem_image.mp eb.2).choose
      have hmem := hpull_mem (Finset.mem_image.mp eb.2).choose
      rw [← hpull_eq, liftBoxFinsetTrace_of_mem d n ω hmem, hch] at hval
      exact hval
    · intro h e
      have heb : pullE e ∈ Fb := Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
      have hval := h ⟨pullE e, heb⟩
      have hch : (Finset.mem_image.mp heb).choose = e :=
        hpull_inj (Finset.mem_image.mp heb).choose_spec.2
      rw [← hpull_eq e, liftBoxFinsetTrace_of_mem d n ω (hpull_mem e)]
      dsimp only [τb] at hval
      rwa [hch] at hval
  change ((currentTracePMF (graphS d (boxFinset d n)) hβ.le
    (fun _ => zero_le_one)).toMeasure.map (liftBoxFinsetTrace d n)).real (edgeCyl F τ) = _
  rw [Measure.real, Measure.map_apply (measurable_liftBoxFinsetTrace d n)
    (edgeCyl_measurableSet F τ), hpre]
  change (currentTracePMF (graphS d (boxFinset d n)) hβ.le
    (fun _ => zero_le_one)).toMeasure.real (edgeCyl Fb τb) = _
  rw [currentTraceProb_edgeCyl (graphS d (boxFinset d n)) hβ.le _ Fb hFb_sub τb]
  -- Biject `Fb.powerset` with `F.powerset` via `boxFinsetEdgeIncl d n`
  refine Finset.sum_bij (fun Sb _ => Sb.image (boxFinsetEdgeIncl d n)) ?_ ?_ ?_ ?_
  · intro Sb hSb
    refine Finset.mem_powerset.mpr fun e he => ?_
    obtain ⟨eb, heb, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hSb heb)
    rw [hpull_eq e']; exact e'.2
  · intro S₁ _ S₂ _ hEq
    ext eb
    have hinj := boxFinsetEdgeIncl_injective d n
    constructor
    · intro h
      have hmem : boxFinsetEdgeIncl d n eb ∈ S₂.image (boxFinsetEdgeIncl d n) :=
        hEq ▸ Finset.mem_image_of_mem _ h
      obtain ⟨eb', heb', hEq'⟩ := Finset.mem_image.mp hmem
      rwa [hinj hEq'] at heb'
    · intro h
      have hmem : boxFinsetEdgeIncl d n eb ∈ S₁.image (boxFinsetEdgeIncl d n) :=
        hEq.symm ▸ Finset.mem_image_of_mem _ h
      obtain ⟨eb', heb', hEq'⟩ := Finset.mem_image.mp hmem
      rwa [hinj hEq'] at heb'
  · intro S hS
    refine ⟨(F.attach.filter fun e => e.1 ∈ S).image pullE, ?_, ?_⟩
    · refine Finset.mem_powerset.mpr fun eb heb => ?_
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp heb
      exact Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
    · ext e
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨eb, ⟨e', he'S, rfl⟩, rfl⟩
        rwa [hpull_eq e']
      · intro heS
        exact ⟨pullE ⟨e, Finset.mem_powerset.mp hS heS⟩,
          ⟨⟨e, Finset.mem_powerset.mp hS heS⟩, heS, rfl⟩, hpull_eq _⟩
  · intro Sb _
    have hwt : traceWeightJ β (fun _ => (1 : ℝ)) Fb τb Sb =
        traceWeight β F τ (Sb.image (boxFinsetEdgeIncl d n)) := by
      rw [traceWeightJ_eq_traceWeight (fun _ _ => rfl)]
      unfold traceWeight
      refine (Finset.prod_bij (fun (e : ↥F) _ => (⟨pullE e,
        Finset.mem_image_of_mem _ (Finset.mem_attach _ _)⟩ : ↥Fb)) ?_ ?_ ?_ ?_).symm
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact hpull_inj (congrArg Subtype.val h)
      · intro eb _
        obtain ⟨e, _, he⟩ := Finset.mem_image.mp eb.2
        exact ⟨e, Finset.mem_univ _, Subtype.ext he⟩
      · intro e _
        have heb : pullE e ∈ Fb := Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
        have hch : (Finset.mem_image.mp heb).choose = e :=
          hpull_inj (Finset.mem_image.mp heb).choose_spec.2
        have hmem_iff : e.1 ∈ Sb.image (boxFinsetEdgeIncl d n) ↔ pullE e ∈ Sb := by
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨eb', heb', hEq'⟩
            have : eb' = pullE e := boxFinsetEdgeIncl_injective d n (hEq'.trans (hpull_eq e).symm)
            rwa [← this]
          · intro h; exact ⟨pullE e, h, hpull_eq e⟩
        dsimp only [τb]
        rw [hch]
        simp [hmem_iff]
    rw [hwt, expectationJ_graphS_eq_integral_freeMeasure]
    have hbdry : (edgeBoundary Sb).image Subtype.val =
        edgeBoundary (Sb.image (boxFinsetEdgeIncl d n)) := by
      unfold boxFinsetEdgeIncl
      exact (edgeBoundary_image Subtype.val_injective Sb).symm
    rw [hbdry]

/-- Exact finite-volume trace cylinder formula for `plusCurrentTraceMeasure d n hβ`. -/
theorem plusCurrentTraceMeasure_edgeCyl (d n : ℕ) {β : ℝ} (hβ : 0 < β)
    (F : Finset (Sym2 (Site d)))
    (hFlat : ∀ e ∈ F, e ∈ (hypercubicLattice d).edgeSet)
    (hFbox : (edgeVertices F : Set (Site d)) ⊆ box d n) (τ : ↥F → Bool) :
    (plusCurrentTraceMeasure d n hβ : Measure _).real (edgeCyl F τ) =
      ∑ S ∈ F.powerset, traceWeight β F τ S *
        ∫ σ, spinProd (edgeBoundary S) σ
          ∂(plusMeasure d n β 0 : Measure (ConfigSpace (Site d))) := by
  classical
  let pullE : ↥F → Sym2 {v : Site d // v ∈ boxFinset d n} := fun e =>
    (exists_boxFinsetEdge_of_mem (hFlat e.1 e.2)
      (fun v hv => hFbox (mem_edgeVertices.mpr ⟨e.1, e.2, hv⟩))).choose
  have hpull_mem : ∀ e : ↥F, pullE e ∈ (graphS d (boxFinset d n)).edgeFinset := fun e =>
    (exists_boxFinsetEdge_of_mem (hFlat e.1 e.2)
      (fun v hv => hFbox (mem_edgeVertices.mpr ⟨e.1, e.2, hv⟩))).choose_spec.1
  have hpull_eq : ∀ e : ↥F, boxFinsetEdgeIncl d n (pullE e) = e.1 := fun e =>
    (exists_boxFinsetEdge_of_mem (hFlat e.1 e.2)
      (fun v hv => hFbox (mem_edgeVertices.mpr ⟨e.1, e.2, hv⟩))).choose_spec.2
  have hpull_inj : Function.Injective pullE := fun a b hab =>
    Subtype.ext (by rw [← hpull_eq a, ← hpull_eq b, hab])
  let pullG : ↥F → Sym2 (Option {v : Site d // v ∈ boxFinset d n}) := fun e =>
    Sym2.map some (pullE e)
  have hpullG_inj : Function.Injective pullG :=
    (Sym2.map.injective (Option.some_injective _)).comp hpull_inj
  let Fg : Finset (Sym2 (Option {v : Site d // v ∈ boxFinset d n})) := F.attach.image pullG
  have hFg_sub : Fg ⊆ (withGhost (graphS d (boxFinset d n))).edgeFinset := by
    intro eg heg
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp heg
    rw [withGhost_edgeFinset_eq]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hpull_mem e))
  have hJ1 : ∀ eg ∈ Fg, plusGhostCoupling d n eg = 1 := by
    intro eg heg
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp heg
    have hmem := hpull_mem e
    dsimp only [pullG]
    generalize h : pullE e = eb at hmem ⊢
    induction eb using Sym2.inductionOn with
    | _ x y =>
      rw [Sym2.map_mk, plusGhostCoupling, vertexGhostCoupling_some_some]
      exact unitEdgeCoupling_edgeFinset (graphS d (boxFinset d n)) hmem
  let τg : ↥Fg → Bool := fun eg => τ (Finset.mem_image.mp eg.2).choose
  have hpre : liftPlusTrace d n ⁻¹' edgeCyl F τ = edgeCyl Fg τg := by
    ext ω
    simp only [Set.mem_preimage, edgeCyl, Set.mem_ofPred_eq]
    constructor
    · intro h eg
      have hch := (Finset.mem_image.mp eg.2).choose_spec.2
      have hval := h (Finset.mem_image.mp eg.2).choose
      have hmem := hpull_mem (Finset.mem_image.mp eg.2).choose
      rw [← hpull_eq, liftPlusTrace, liftBoxFinsetTrace_of_mem d n _ hmem] at hval
      dsimp only [pullG] at hch
      dsimp only [τg]
      rwa [hch] at hval
    · intro h e
      have heg : pullG e ∈ Fg := Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
      have hval := h ⟨pullG e, heg⟩
      have hch : (Finset.mem_image.mp heg).choose = e :=
        hpullG_inj (Finset.mem_image.mp heg).choose_spec.2
      rw [← hpull_eq e, liftPlusTrace, liftBoxFinsetTrace_of_mem d n _ (hpull_mem e)]
      dsimp only [τg, pullG] at hval
      rwa [hch] at hval
  change ((currentTracePMF (withGhost (graphS d (boxFinset d n))) hβ.le
    (plusGhostCoupling_nonneg d n)).toMeasure.map (liftPlusTrace d n)).real (edgeCyl F τ) = _
  rw [Measure.real, Measure.map_apply (measurable_liftPlusTrace d n)
    (edgeCyl_measurableSet F τ), hpre]
  change (currentTracePMF (withGhost (graphS d (boxFinset d n))) hβ.le
    (plusGhostCoupling_nonneg d n)).toMeasure.real (edgeCyl Fg τg) = _
  rw [currentTraceProb_edgeCyl (withGhost (graphS d (boxFinset d n))) hβ.le _ Fg hFg_sub τg]
  -- Biject `Fg.powerset` with `F.powerset`
  refine Finset.sum_bij (fun Sg _ =>
    (F.attach.filter fun e => pullG e ∈ Sg).image Subtype.val) ?_ ?_ ?_ ?_
  · intro Sg _
    refine Finset.mem_powerset.mpr fun e he => ?_
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
    exact e'.2
  · intro S₁ hS₁ S₂ hS₂ hEq
    ext eg
    constructor
    · intro h1
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hS₁ h1)
      have he1 : e.1 ∈ (F.attach.filter fun e => pullG e ∈ S₁).image Subtype.val :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h1⟩)
      rw [hEq] at he1
      obtain ⟨e', he', heq⟩ := Finset.mem_image.mp he1
      have : e' = e := Subtype.ext heq
      rw [this] at he'
      exact (Finset.mem_filter.mp he').2
    · intro h2
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hS₂ h2)
      have he2 : e.1 ∈ (F.attach.filter fun e => pullG e ∈ S₂).image Subtype.val :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h2⟩)
      rw [← hEq] at he2
      obtain ⟨e', he', heq⟩ := Finset.mem_image.mp he2
      have : e' = e := Subtype.ext heq
      rw [this] at he'
      exact (Finset.mem_filter.mp he').2
  · intro S hS
    refine ⟨(F.attach.filter fun e => e.1 ∈ S).image pullG, ?_, ?_⟩
    · refine Finset.mem_powerset.mpr fun eg heg => ?_
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp heg
      exact Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
    · ext e
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨e', ⟨e'', he''S, hEq⟩, rfl⟩
        rwa [hpullG_inj hEq] at he''S
      · intro heS
        exact ⟨⟨e, Finset.mem_powerset.mp hS heS⟩,
          ⟨⟨e, Finset.mem_powerset.mp hS heS⟩, heS, rfl⟩, rfl⟩
  · intro Sg hSg
    let Sb : Finset (Sym2 {v : Site d // v ∈ boxFinset d n}) :=
      (F.attach.filter fun e => pullG e ∈ Sg).image pullE
    have hSg_eq : Sg = Sb.image (Sym2.map some) := by
      ext eg
      simp only [Sb, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
      constructor
      · intro h
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hSg h)
        exact ⟨pullE e, ⟨e, h, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩; exact he
    have hS_eq : (F.attach.filter fun e => pullG e ∈ Sg).image Subtype.val =
        Sb.image (boxFinsetEdgeIncl d n) := by
      ext e
      simp only [Sb, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨e', he', rfl⟩; exact ⟨pullE e', ⟨e', he', rfl⟩, hpull_eq e'⟩
      · rintro ⟨_, ⟨e', he', rfl⟩, rfl⟩; exact ⟨e', he', (hpull_eq e').symm⟩
    have hSb_nd : ∀ eb ∈ Sb, ¬ eb.IsDiag := by
      intro eb heb
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp heb
      exact (graphS d (boxFinset d n)).not_isDiag_of_mem_edgeSet
        (SimpleGraph.mem_edgeFinset.mp (hpull_mem e))
    have hwt : traceWeightJ β (plusGhostCoupling d n) Fg τg Sg =
        traceWeight β F τ ((F.attach.filter fun e => pullG e ∈ Sg).image Subtype.val) := by
      rw [traceWeightJ_eq_traceWeight hJ1]
      unfold traceWeight
      refine (Finset.prod_bij (fun (e : ↥F) _ => (⟨pullG e,
        Finset.mem_image_of_mem _ (Finset.mem_attach _ _)⟩ : ↥Fg)) ?_ ?_ ?_ ?_).symm
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact hpullG_inj (congrArg Subtype.val h)
      · intro eg _
        obtain ⟨e, _, he⟩ := Finset.mem_image.mp eg.2
        exact ⟨e, Finset.mem_univ _, Subtype.ext he⟩
      · intro e _
        have heg : pullG e ∈ Fg := Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
        have hch : (Finset.mem_image.mp heg).choose = e :=
          hpullG_inj (Finset.mem_image.mp heg).choose_spec.2
        have hmem_iff :
            e.1 ∈ (F.attach.filter fun e' => pullG e' ∈ Sg).image Subtype.val ↔ pullG e ∈ Sg := by
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
          exact ⟨fun ⟨e', he', hEq⟩ => by rw [Subtype.ext hEq] at he'; exact he',
            fun h => ⟨e, h, rfl⟩⟩
        dsimp only [τg]
        rw [hch]
        simp [hmem_iff]
    have hmap_some : (edgeBoundary Sb).image Option.some = (edgeBoundary Sb).map someEmb := by
      ext x; simp [someEmb]
    have hbdry_incl : (edgeBoundary Sb).image Subtype.val =
        edgeBoundary (Sb.image (boxFinsetEdgeIncl d n)) := by
      unfold boxFinsetEdgeIncl
      exact (edgeBoundary_image Subtype.val_injective Sb).symm
    rw [hwt, hS_eq, hSg_eq, edgeBoundary_image (Option.some_injective _), hmap_some,
      expectationJ_plusGhost_eq_integral_plusMeasure d n β (edgeBoundary Sb)
        (even_card_edgeBoundary hSb_nd),
      hbdry_incl]

/-- Single-edge insertion tolerance for `plusCurrentTraceMeasure d n hβ` on lattice edges inside
`box d n`. -/
lemma plusCurrentTraceMeasure_singleOpen_bound (d n : ℕ) {β : ℝ} (hβ : 0 < β)
    {e : Sym2 (Site d)} (hlat : e ∈ (hypercubicLattice d).edgeSet)
    (hbox : ∀ v ∈ e, v ∈ box d n)
    (C : Set (ConfigSpace (Sym2 (Site d)))) (hC : MeasurableSet C) :
    cCur β * (plusCurrentTraceMeasure d n hβ : Measure _).real (setOpen e ⁻¹' C) ≤
      (plusCurrentTraceMeasure d n hβ : Measure _).real C := by
  classical
  obtain ⟨eb, heb, hincl⟩ := exists_boxFinsetEdge_of_mem hlat hbox
  let eg : Sym2 (Option {v : Site d // v ∈ boxFinset d n}) := Sym2.map some eb
  have heg : eg ∈ (withGhost (graphS d (boxFinset d n))).edgeFinset := by
    rw [withGhost_edgeFinset_eq]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ heb)
  have hJeg : plusGhostCoupling d n eg = 1 := by
    have hmem := heb
    change plusGhostCoupling d n (Sym2.map some eb) = 1
    induction eb using Sym2.inductionOn with
    | _ x y =>
      rw [Sym2.map_mk, plusGhostCoupling, vertexGhostCoupling_some_some]
      exact unitEdgeCoupling_edgeFinset (graphS d (boxFinset d n)) hmem
  have hcomm : liftPlusTrace d n ∘ setOpen eg = setOpen e ∘ liftPlusTrace d n := by
    funext τ e'
    simp only [Function.comp_apply]
    by_cases he' : e' = e
    · subst he'
      rw [← hincl, liftPlusTrace, liftBoxFinsetTrace_of_mem d n _ heb]
      simp [eg]
    · rw [setOpen_of_ne he']
      unfold liftPlusTrace liftBoxFinsetTrace
      by_cases hex : ∃ eb' : Sym2 {v : Site d // v ∈ boxFinset d n},
          eb' ∈ (graphS d (boxFinset d n)).edgeFinset ∧ boxFinsetEdgeIncl d n eb' = e'
      · rw [dite_eq_left hex, dite_eq_left hex]
        dsimp only
        have hne : Sym2.map some hex.choose ≠ eg := by
          intro hEq
          have : hex.choose = eb := Sym2.map.injective (Option.some_injective _) hEq
          exact he' (by rw [← hex.choose_spec.2, this, hincl])
        rw [setOpen_of_ne hne]
      · rw [dite_eq_right hex, dite_eq_right hex]
  have hmeas_pre : MeasurableSet (setOpen e ⁻¹' C) := hC.preimage (measurable_setOpen e)
  change cCur β * ((currentTracePMF (withGhost (graphS d (boxFinset d n))) hβ.le
    (plusGhostCoupling_nonneg d n)).toMeasure.map (liftPlusTrace d n)).real (setOpen e ⁻¹' C) ≤
    ((currentTracePMF (withGhost (graphS d (boxFinset d n))) hβ.le
      (plusGhostCoupling_nonneg d n)).toMeasure.map (liftPlusTrace d n)).real C
  rw [Measure.real, Measure.real,
    Measure.map_apply (measurable_liftPlusTrace d n) hmeas_pre,
    Measure.map_apply (measurable_liftPlusTrace d n) hC]
  have hpre_eq : liftPlusTrace d n ⁻¹' (setOpen e ⁻¹' C) =
      setOpen eg ⁻¹' (liftPlusTrace d n ⁻¹' C) := by
    ext τ
    simp only [Set.mem_preimage]
    have := congrFun hcomm τ
    simpa [Function.comp_apply] using congrArg (· ∈ C) this.symm
  rw [hpre_eq]
  exact currentTraceProb_singleOpen_bound (withGhost (graphS d (boxFinset d n)))
    hβ (plusGhostCoupling_nonneg d n) heg hJeg (liftPlusTrace d n ⁻¹' C)

end LatticeTraceMeasures

/-! ## E. Infinite-volume random-current trace laws and full-sequence convergence -/

section InfiniteVolumeTraceLaws

variable {d : ℕ}

/-- The trace-spin relation linking an infinite-volume bond law `μ` to an infinite-volume spin
state `ν`: non-lattice edges are almost surely closed, and every lattice-edge elementary cylinder
probability equals the exact spin-product expansion. -/
def SatisfiesTraceFormula (d : ℕ) (β : ℝ)
    (μ : Measure (ConfigSpace (Sym2 (Site d))))
    (ν : Measure (ConfigSpace (Site d))) : Prop :=
  (∀ e : Sym2 (Site d), e ∉ (hypercubicLattice d).edgeSet → μ.real {ω | ω e = true} = 0) ∧
  (∀ (F : Finset (Sym2 (Site d))), (∀ e ∈ F, e ∈ (hypercubicLattice d).edgeSet) →
    ∀ τ : ↥F → Bool,
      μ.real (edgeCyl F τ) =
        ∑ S ∈ F.powerset, traceWeight β F τ S * ∫ σ, spinProd (edgeBoundary S) σ ∂ν)

/-- Any elementary cylinder on a possibly non-lattice edge set reduces to its lattice-edge part
under a measure putting zero mass on non-lattice edges being open. -/
lemma measureReal_edgeCyl_reduce_lattice
    (μ : Measure (ConfigSpace (Sym2 (Site d)))) [IsProbabilityMeasure μ]
    (hnonLat : ∀ e : Sym2 (Site d), e ∉ (hypercubicLattice d).edgeSet →
      μ.real {ω | ω e = true} = 0)
    (F : Finset (Sym2 (Site d))) (τ : ↥F → Bool) :
    μ.real (edgeCyl F τ) =
      if ∃ e : ↥F, e.1 ∉ (hypercubicLattice d).edgeSet ∧ τ e = true then 0
      else μ.real (edgeCyl (F.filter fun e => e ∈ (hypercubicLattice d).edgeSet)
        (fun e => τ ⟨e.1, (Finset.mem_filter.mp e.2).1⟩)) := by
  classical
  by_cases hbad : ∃ e : ↥F, e.1 ∉ (hypercubicLattice d).edgeSet ∧ τ e = true
  · rw [ite_eq_left hbad]
    obtain ⟨e, hne, hτ⟩ := hbad
    have hsub : edgeCyl F τ ⊆ {ω | ω e.1 = true} := fun ω hω => by
      simpa [hτ] using hω e
    exact le_antisymm ((measureReal_mono hsub).trans (le_of_eq (hnonLat e.1 hne)))
      measureReal_nonneg
  · rw [ite_eq_right hbad]
    push Not at hbad
    let Flat := F.filter fun e => e ∈ (hypercubicLattice d).edgeSet
    let Fnon := F.filter fun e => e ∉ (hypercubicLattice d).edgeSet
    let τlat : ↥Flat → Bool := fun e => τ ⟨e.1, (Finset.mem_filter.mp e.2).1⟩
    have hsub1 : edgeCyl F τ ⊆ edgeCyl Flat τlat :=
      fun ω hω e => hω ⟨e.1, (Finset.mem_filter.mp e.2).1⟩
    have hsub2 : edgeCyl Flat τlat ⊆ edgeCyl F τ ∪ ⋃ e ∈ Fnon, {ω | ω e = true} := by
      intro ω hω
      by_cases hmem : ω ∈ edgeCyl F τ
      · exact Or.inl hmem
      · right
        simp only [edgeCyl, Set.mem_ofPred_eq, not_forall] at hmem
        obtain ⟨e, he⟩ := hmem
        by_cases hlat : e.1 ∈ (hypercubicLattice d).edgeSet
        · exfalso
          exact he (hω ⟨e.1, Finset.mem_filter.mpr ⟨e.2, hlat⟩⟩)
        · refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨e.2, hlat⟩) ?_
          have hτf : τ e = false := Bool.eq_false_iff.mpr (hbad e hlat)
          cases hωe : ω e.1
          · exfalso; exact he (hωe.trans hτf.symm)
          · exact hωe
    have hnull : μ.real (⋃ e ∈ Fnon, {ω | ω e = true}) = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      calc
        μ.real (⋃ e ∈ Fnon, {ω | ω e = true}) ≤ ∑ e ∈ Fnon, μ.real {ω | ω e = true} :=
          measureReal_biUnion_finset_le Fnon _
        _ = ∑ _e ∈ Fnon, (0 : ℝ) :=
          Finset.sum_congr rfl fun e he => hnonLat e (Finset.mem_filter.mp he).2
        _ = 0 := Finset.sum_const_zero
    refine le_antisymm (measureReal_mono hsub1) ?_
    have hle := (measureReal_mono (μ := μ) hsub2).trans (measureReal_union_le (μ := μ) _ _)
    linarith

/-- Any probability measure sequence converging on every lattice-edge cylinder and vanishing on
non-lattice edges converges on every elementary cylinder to any subsequential weak limit. -/
lemma tendsto_edgeCyl_of_seq_limit
    (ρ : ℕ → ProbabilityMeasure (ConfigSpace (Sym2 (Site d))))
    (μ : ProbabilityMeasure (ConfigSpace (Sym2 (Site d))))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hconv : WeakConvergesTo (ρ ∘ φ) μ)
    (hnonLat : ∀ n (e : Sym2 (Site d)), e ∉ (hypercubicLattice d).edgeSet →
      (ρ n : Measure (ConfigSpace (Sym2 (Site d)))).real {ω | ω e = true} = 0)
    (hlim : ∀ (F : Finset (Sym2 (Site d))), (∀ e ∈ F, e ∈ (hypercubicLattice d).edgeSet) →
      ∀ τ : ↥F → Bool, ∃ L : ℝ,
        Tendsto (fun n => (ρ n : Measure (ConfigSpace (Sym2 (Site d)))).real (edgeCyl F τ))
          atTop (𝓝 L)) :
    (∀ e : Sym2 (Site d), e ∉ (hypercubicLattice d).edgeSet →
        (μ : Measure (ConfigSpace (Sym2 (Site d)))).real {ω | ω e = true} = 0) ∧
    (∀ (F : Finset (Sym2 (Site d))) (τ : ↥F → Bool),
        Tendsto (fun n => (ρ n : Measure (ConfigSpace (Sym2 (Site d)))).real (edgeCyl F τ)) atTop
          (𝓝 ((μ : Measure (ConfigSpace (Sym2 (Site d)))).real (edgeCyl F τ)))) := by
  classical
  have hμ_nonLat : ∀ e : Sym2 (Site d), e ∉ (hypercubicLattice d).edgeSet →
      (μ : Measure (ConfigSpace (Sym2 (Site d)))).real {ω | ω e = true} = 0 := by
    intro e he
    have hcl : IsClopen ({ω : ConfigSpace (Sym2 (Site d)) | ω e = true}) :=
      (isClopen_discrete {true}).preimage (continuous_apply e)
    have hsub := hconv.tendsto_real_of_isClopen hcl
    have hzero : Tendsto (fun k =>
        (ρ (φ k) : Measure (ConfigSpace (Sym2 (Site d)))).real {ω | ω e = true}) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun k => (hnonLat (φ k) e he).symm
    exact tendsto_nhds_unique hsub hzero
  refine ⟨hμ_nonLat, fun F τ => ?_⟩
  have hrew_n : ∀ n, (ρ n : Measure (ConfigSpace (Sym2 (Site d)))).real (edgeCyl F τ) =
      if ∃ e : ↥F, e.1 ∉ (hypercubicLattice d).edgeSet ∧ τ e = true then 0
      else (ρ n : Measure (ConfigSpace (Sym2 (Site d)))).real
        (edgeCyl (F.filter fun e => e ∈ (hypercubicLattice d).edgeSet)
          (fun e => τ ⟨e.1, (Finset.mem_filter.mp e.2).1⟩)) := fun n =>
    measureReal_edgeCyl_reduce_lattice (ρ n : Measure _) (hnonLat n) F τ
  have hrew_μ := measureReal_edgeCyl_reduce_lattice (μ : Measure _) hμ_nonLat F τ
  simp_rw [hrew_n]
  rw [hrew_μ]
  by_cases hbad : ∃ e : ↥F, e.1 ∉ (hypercubicLattice d).edgeSet ∧ τ e = true
  · simp only [hbad, ↓reduceIte]; exact tendsto_const_nhds
  · simp only [hbad, ↓reduceIte]
    let Flat := F.filter fun e => e ∈ (hypercubicLattice d).edgeSet
    let τlat : ↥Flat → Bool := fun e => τ ⟨e.1, (Finset.mem_filter.mp e.2).1⟩
    obtain ⟨L, hL⟩ := hlim Flat (fun e he => (Finset.mem_filter.mp he).2) τlat
    have hsub1 : Tendsto (fun k =>
        (ρ (φ k) : Measure (ConfigSpace (Sym2 (Site d)))).real (edgeCyl Flat τlat)) atTop (𝓝 L) :=
      hL.comp hφ.tendsto_atTop
    have hsub2 := hconv.tendsto_real_of_isClopen (edgeCyl_isClopen Flat τlat)
    have hEq : L = (μ : Measure (ConfigSpace (Sym2 (Site d)))).real (edgeCyl Flat τlat) :=
      tendsto_nhds_unique hsub1 hsub2
    rwa [← hEq]

/-- Infinite-volume plus random-current trace law on `ℤ^d` (extracted by Prokhorov compactness). -/
noncomputable def plusCurrentTraceLaw (d : ℕ) {β : ℝ} (hβ : 0 < β) :
    ProbabilityMeasure (ConfigSpace (Sym2 (Site d))) :=
  (CompactSpace.tendsto_subseq (fun n => plusCurrentTraceMeasure d n hβ)).choose

lemma plusCurrentTraceLaw_isLimit (d : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      WeakConvergesTo (fun k => plusCurrentTraceMeasure d (φ k) hβ) (plusCurrentTraceLaw d hβ) :=
  (CompactSpace.tendsto_subseq (fun n => plusCurrentTraceMeasure d n hβ)).choose_spec

/-- Full-sequence convergence and exact trace formula for `plusCurrentTraceLaw d hβ`. -/
theorem plusCurrentTraceLaw_tendsto_and_formula (d : ℕ) {β : ℝ} (hβ : 0 < β) :
    SatisfiesTraceFormula d β (plusCurrentTraceLaw d hβ : Measure _)
      (plusState d β 0 : Measure _) ∧
    (∀ (F : Finset (Sym2 (Site d))) (τ : ↥F → Bool),
      Tendsto (fun n => (plusCurrentTraceMeasure d n hβ : Measure _).real (edgeCyl F τ)) atTop
        (𝓝 ((plusCurrentTraceLaw d hβ : Measure _).real (edgeCyl F τ)))) := by
  obtain ⟨φ, hφ, hconv⟩ := plusCurrentTraceLaw_isLimit d hβ
  have hlat_lim : ∀ (F : Finset (Sym2 (Site d))), (∀ e ∈ F, e ∈ (hypercubicLattice d).edgeSet) →
      ∀ τ : ↥F → Bool,
        Tendsto (fun n => (plusCurrentTraceMeasure d n hβ : Measure _).real (edgeCyl F τ)) atTop
          (𝓝 (∑ S ∈ F.powerset, traceWeight β F τ S *
            ∫ σ, spinProd (edgeBoundary S) σ ∂(plusState d β 0 : Measure _))) := by
    intro F hFlat τ
    obtain ⟨N, hN⟩ := finite_subset_box (edgeVertices F : Set (Site d))
      (edgeVertices F).finite_toSet
    have hlim_rhs : Tendsto (fun n => ∑ S ∈ F.powerset, traceWeight β F τ S *
        ∫ σ, spinProd (edgeBoundary S) σ ∂(plusMeasure d n β 0 : Measure _)) atTop
        (𝓝 (∑ S ∈ F.powerset, traceWeight β F τ S *
          ∫ σ, spinProd (edgeBoundary S) σ ∂(plusState d β 0 : Measure _))) :=
      tendsto_finset_sum_real _ fun S _ => (plusMeasure_spinProd_tendsto hβ.le _).const_mul _
    refine hlim_rhs.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (plusCurrentTraceMeasure_edgeCyl d n hβ F hFlat (hN.trans (box_mono d hn)) τ).symm
  obtain ⟨hnonLat, htend⟩ := tendsto_edgeCyl_of_seq_limit
    (fun n => plusCurrentTraceMeasure d n hβ) (plusCurrentTraceLaw d hβ) φ hφ hconv
    (fun n _ he => plusCurrentTraceMeasure_nonLattice_eq_zero d n hβ he)
    (fun F hFlat τ => ⟨_, hlat_lim F hFlat τ⟩)
  refine ⟨⟨hnonLat, fun F hFlat τ => ?_⟩, htend⟩
  exact tendsto_nhds_unique (htend F τ) (hlat_lim F hFlat τ)

/-- Infinite-volume free random-current trace law on `ℤ^d` (extracted by Prokhorov compactness). -/
noncomputable def freeCurrentTraceLaw (d : ℕ) {β : ℝ} (hβ : 0 < β) :
    ProbabilityMeasure (ConfigSpace (Sym2 (Site d))) :=
  (CompactSpace.tendsto_subseq (fun n => freeCurrentTraceMeasure d n hβ)).choose

lemma freeCurrentTraceLaw_isLimit (d : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      WeakConvergesTo (fun k => freeCurrentTraceMeasure d (φ k) hβ) (freeCurrentTraceLaw d hβ) :=
  (CompactSpace.tendsto_subseq (fun n => freeCurrentTraceMeasure d n hβ)).choose_spec

/-- Full-sequence convergence and exact trace formula for `freeCurrentTraceLaw d hβ` for all
`β > 0`. -/
theorem freeCurrentTraceLaw_tendsto_and_formula (d : ℕ) {β : ℝ} (hβ : 0 < β) :
    SatisfiesTraceFormula d β (freeCurrentTraceLaw d hβ : Measure _)
      (freeState d β 0 : Measure _) ∧
    (∀ (F : Finset (Sym2 (Site d))) (τ : ↥F → Bool),
      Tendsto (fun n => (freeCurrentTraceMeasure d n hβ : Measure _).real (edgeCyl F τ)) atTop
        (𝓝 ((freeCurrentTraceLaw d hβ : Measure _).real (edgeCyl F τ)))) := by
  obtain ⟨φ, hφ, hconv⟩ := freeCurrentTraceLaw_isLimit d hβ
  have hlat_lim : ∀ (F : Finset (Sym2 (Site d))), (∀ e ∈ F, e ∈ (hypercubicLattice d).edgeSet) →
      ∀ τ : ↥F → Bool,
        Tendsto (fun n => (freeCurrentTraceMeasure d n hβ : Measure _).real (edgeCyl F τ)) atTop
          (𝓝 (∑ S ∈ F.powerset, traceWeight β F τ S *
            ∫ σ, spinProd (edgeBoundary S) σ ∂(freeState d β 0 : Measure _))) := by
    intro F hFlat τ
    obtain ⟨N, hN⟩ := finite_subset_box (edgeVertices F : Set (Site d))
      (edgeVertices F).finite_toSet
    have hlim_rhs : Tendsto (fun n => ∑ S ∈ F.powerset, traceWeight β F τ S *
        ∫ σ, spinProd (edgeBoundary S) σ ∂(freeMeasure d n β 0 : Measure _)) atTop
        (𝓝 (∑ S ∈ F.powerset, traceWeight β F τ S *
          ∫ σ, spinProd (edgeBoundary S) σ ∂(freeState d β 0 : Measure _))) :=
      tendsto_finset_sum_real _ fun S _ =>
        (freeMeasure_spinProd_tendsto hβ.le _).const_mul _
    refine hlim_rhs.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (freeCurrentTraceMeasure_edgeCyl d n hβ F hFlat (hN.trans (box_mono d hn)) τ).symm
  obtain ⟨hnonLat, htend⟩ := tendsto_edgeCyl_of_seq_limit
    (fun n => freeCurrentTraceMeasure d n hβ) (freeCurrentTraceLaw d hβ) φ hφ hconv
    (fun n _ he => freeCurrentTraceMeasure_nonLattice_eq_zero d n hβ he)
    (fun F hFlat τ => ⟨_, hlat_lim F hFlat τ⟩)
  refine ⟨⟨hnonLat, fun F hFlat τ => ?_⟩, htend⟩
  exact tendsto_nhds_unique (htend F τ) (hlat_lim F hFlat τ)

/-- Pointwise OR (superposition) of two bond configurations. -/
def orConfig {E : Type*} (p : ConfigSpace E × ConfigSpace E) : ConfigSpace E :=
  fun e => p.1 e || p.2 e

lemma measurable_orConfig {E : Type*} : Measurable (orConfig (E := E)) := by
  refine Measurable.of_eval fun e => ?_
  have h1 : Measurable (fun p : ConfigSpace E × ConfigSpace E => p.1 e) :=
    (measurable_pi_apply e).comp measurable_fst
  have h2 : Measurable (fun p : ConfigSpace E × ConfigSpace E => p.2 e) :=
    (measurable_pi_apply e).comp measurable_snd
  exact (measurable_of_countable (fun q : Bool × Bool => q.1 || q.2)).comp (h1.prodMk h2)

/-- Finite-volume independent superposition of plus and free random-current trace measures. -/
noncomputable def mixedCurrentTraceMeasure (d n : ℕ) {β : ℝ} (hβ : 0 < β) :
    ProbabilityMeasure (ConfigSpace (Sym2 (Site d))) :=
  ⟨(((plusCurrentTraceMeasure d n hβ : Measure _).prod
      (freeCurrentTraceMeasure d n hβ : Measure _)).map orConfig),
    (Measure.isProbabilityMeasure_map_iff measurable_orConfig.aemeasurable).mpr inferInstance⟩

/-- Infinite-volume independent superposition of plus and free random-current trace laws. -/
noncomputable def mixedCurrentTraceLaw (d : ℕ) {β : ℝ} (hβ : 0 < β) :
    ProbabilityMeasure (ConfigSpace (Sym2 (Site d))) :=
  ⟨(((plusCurrentTraceLaw d hβ : Measure _).prod
      (freeCurrentTraceLaw d hβ : Measure _)).map orConfig),
    (Measure.isProbabilityMeasure_map_iff measurable_orConfig.aemeasurable).mpr inferInstance⟩

/-- Decompose the probability of an elementary cylinder under `((μ₁ ⊗ μ₂).map orConfig)` as a
finite sum of products of elementary cylinder probabilities. -/
lemma map_orConfig_real_edgeCyl {E : Type*} [DecidableEq E]
    (μ₁ μ₂ : Measure (ConfigSpace E)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (F : Finset E) (τ : ↥F → Bool) :
    ((μ₁.prod μ₂).map orConfig).real (edgeCyl F τ) =
      ∑ τ₁ : ↥F → Bool, ∑ τ₂ : ↥F → Bool,
        if (fun e => τ₁ e || τ₂ e) = τ
        then μ₁.real (edgeCyl F τ₁) * μ₂.real (edgeCyl F τ₂) else 0 := by
  classical
  rw [Measure.real, Measure.map_apply measurable_orConfig (edgeCyl_measurableSet F τ)]
  change (μ₁.prod μ₂).real (orConfig ⁻¹' edgeCyl F τ) = _
  let pairs : Finset ((↥F → Bool) × (↥F → Bool)) :=
    Finset.univ.filter fun p => (fun e => p.1 e || p.2 e) = τ
  have hunion : orConfig ⁻¹' edgeCyl F τ =
      ⋃ p ∈ pairs, (edgeCyl F p.1 ×ˢ edgeCyl F p.2) := by
    ext ⟨ω₁, ω₂⟩
    simp only [Set.mem_preimage, edgeCyl, orConfig, Set.mem_ofPred_eq, Set.mem_iUnion,
      Set.mem_prod, pairs, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨(fun e => ω₁ e.1, fun e => ω₂ e.1), ?_, fun _ => rfl, fun _ => rfl⟩
      funext e; exact h e
    · rintro ⟨⟨τ₁, τ₂⟩, hτ, h1, h2⟩ e
      rw [h1 e, h2 e]; exact congrFun hτ e
  rw [hunion, measureReal_biUnion_finset]
  · simp only [pairs, Finset.sum_filter]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun τ₂ _ => ?_
    by_cases h : (fun e => τ₁ e || τ₂ e) = τ
    · simp only [h, ↓reduceIte]
      rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]; rfl
    · simp [h]
  · intro p _ q _ hpq
    change Disjoint (edgeCyl F p.1 ×ˢ edgeCyl F p.2) (edgeCyl F q.1 ×ˢ edgeCyl F q.2)
    rw [Set.disjoint_left]
    rintro ⟨ω₁, ω₂⟩ ⟨h1p, h2p⟩ ⟨h1q, h2q⟩
    apply hpq
    exact Prod.ext (funext fun e => (h1p e).symm.trans (h1q e))
      (funext fun e => (h2p e).symm.trans (h2q e))
  · intro p _
    exact (edgeCyl_measurableSet F p.1).prod (edgeCyl_measurableSet F p.2)

open Classical in
/-- Decompose any measurable cylinder as a finite disjoint union of elementary cylinders. -/
lemma measureReal_cylinder_eq_sum_edgeCyl {E : Type*} [DecidableEq E]
    (μ : Measure (ConfigSpace E)) [IsProbabilityMeasure μ]
    (F : Finset E) (S : Set (↥F → Bool)) :
    μ.real (cylinder F S) =
      ∑ τ : ↥F → Bool, if τ ∈ S then μ.real (edgeCyl F τ) else 0 := by
  have hunion : cylinder F S =
      ⋃ τ ∈ (Finset.univ.filter fun τ : ↥F → Bool => τ ∈ S), edgeCyl F τ := by
    ext ω
    simp only [cylinder, Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, edgeCyl, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨fun e => ω e.1, h, fun _ => rfl⟩,
      fun ⟨τ, hτ, heq⟩ => by convert hτ; funext e; exact heq e⟩
  rw [hunion, measureReal_biUnion_finset]
  · rw [Finset.sum_filter]
  · intro a _ b _ hab
    change Disjoint (edgeCyl F a) (edgeCyl F b)
    exact Set.disjoint_left.mpr fun ω ha hb => hab (funext fun e => (ha e).symm.trans (hb e))
  · intro τ _; exact edgeCyl_measurableSet F τ

/-- Full-sequence convergence of `mixedCurrentTraceMeasure d n β` to `mixedCurrentTraceLaw d β` on
every measurable cylinder for all `β > 0`. -/
theorem mixedCurrentTraceMeasure_tendsto_cylinder (d : ℕ) {β : ℝ} (hβ : 0 < β)
    {C : Set (ConfigSpace (Sym2 (Site d)))}
    (hC : C ∈ measurableCylinders (fun _ : Sym2 (Site d) => Bool)) :
    Tendsto (fun n => (mixedCurrentTraceMeasure d n hβ : Measure _).real C) atTop
      (𝓝 ((mixedCurrentTraceLaw d hβ : Measure _).real C)) := by
  classical
  rw [mem_measurableCylinders] at hC
  obtain ⟨F, S, _, rfl⟩ := hC
  have hp_lim := (plusCurrentTraceLaw_tendsto_and_formula d hβ).2
  have hf_lim := (freeCurrentTraceLaw_tendsto_and_formula d hβ).2
  simp_rw [measureReal_cylinder_eq_sum_edgeCyl]
  refine tendsto_finset_sum_real _ fun τ _ => ?_
  by_cases hτ : τ ∈ S
  · simp only [hτ, ↓reduceIte]
    change Tendsto (fun n => (((plusCurrentTraceMeasure d n hβ : Measure _).prod
        (freeCurrentTraceMeasure d n hβ : Measure _)).map orConfig).real (edgeCyl F τ)) atTop
      (𝓝 ((((plusCurrentTraceLaw d hβ : Measure _).prod
        (freeCurrentTraceLaw d hβ : Measure _)).map orConfig).real (edgeCyl F τ)))
    simp_rw [map_orConfig_real_edgeCyl]
    refine tendsto_finset_sum_real _ fun τ₁ _ => tendsto_finset_sum_real _ fun τ₂ _ => ?_
    by_cases heq : (fun e => τ₁ e || τ₂ e) = τ
    · simp only [heq, ↓reduceIte]
      exact (hp_lim F τ₁).mul (hf_lim F τ₂)
    · simp only [heq, ↓reduceIte]; exact tendsto_const_nhds
  · simp only [hτ, ↓reduceIte]; exact tendsto_const_nhds

end InfiniteVolumeTraceLaws

/-! ## F. Translation invariance and strong mixing of random-current trace laws -/

section TraceMixing

variable {d : ℕ}

lemma smul_mem_hypercubicLattice_edgeSet (g : Multiplicative (Site d)) (e : Sym2 (Site d)) :
    g • e ∈ (hypercubicLattice d).edgeSet ↔ e ∈ (hypercubicLattice d).edgeSet := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [smul_sym2_mk]
    change (hypercubicLattice d).Adj (g • u) (g • v) ↔ (hypercubicLattice d).Adj u v
    rw [hypercubicLattice_adj, hypercubicLattice_adj]
    suffices hsum :
        (∑ i : Fin d, ((g • u) i - (g • v) i).natAbs) =
          ∑ i : Fin d, (u i - v i).natAbs by
      rw [hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [StatMech.Percolation.smul_site_apply, StatMech.Percolation.smul_site_apply]
    ring

lemma shift_preimage_edgeCyl (g : Multiplicative (Site d))
    (F : Finset (Sym2 (Site d))) (τ : ↥F → Bool) :
    (shift g : ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d))) ⁻¹' edgeCyl F τ =
      edgeCyl (F.image (fun e => g⁻¹ • e))
        (fun e => τ ⟨g • e.1, by
          obtain ⟨e₀, he₀, hEq⟩ := Finset.mem_image.mp e.2
          rwa [← hEq, smul_inv_smul]⟩) := by
  ext ω
  simp only [Set.mem_preimage, edgeCyl, Set.mem_ofPred_eq, shift_apply]
  constructor
  · intro h e
    obtain ⟨e₀, he₀, hEq⟩ := Finset.mem_image.mp e.2
    have h1 := h ⟨e₀, he₀⟩
    have h2 : g • e.1 = e₀ := by rw [← hEq, smul_inv_smul]
    have h3 : g⁻¹ • e₀ = e.1 := hEq
    simpa [h2, h3] using h1
  · intro h e
    have hmem : g⁻¹ • e.1 ∈ F.image (fun e' => g⁻¹ • e') := Finset.mem_image_of_mem _ e.2
    have h1 := h ⟨g⁻¹ • e.1, hmem⟩
    have h2 : g • (g⁻¹ • e.1) = e.1 := smul_inv_smul g e.1
    simpa [h2] using h1

/-- Any probability measure satisfying `SatisfiesTraceFormula d β μ ν` for a shift-invariant spin
state `ν` is translation-invariant. -/
theorem isTranslationInvariant_of_traceFormula {β : ℝ}
    (μ : Measure (ConfigSpace (Sym2 (Site d)))) [IsProbabilityMeasure μ]
    (ν : Measure (ConfigSpace (Site d))) [IsProbabilityMeasure ν]
    (hTF : SatisfiesTraceFormula d β μ ν)
    (hν : ∀ (g : Multiplicative (Site d)) (A : Finset (Site d)),
      (∫ σ, spinProd A (shift g σ) ∂ν) = ∫ σ, spinProd A σ ∂ν) :
    IsTranslationInvariant (G := Multiplicative (Site d)) μ := by
  classical
  intro g
  refine ⟨measurable_shift g, ?_⟩
  have : IsProbabilityMeasure (μ.map (shift g)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_shift g).aemeasurable).mpr inferInstance
  refine ext_of_generate_finite
    (measurableCylinders (fun _ : Sym2 (Site d) => Bool))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_
    (by rw [measure_univ, measure_univ])
  intro C hC
  have hCmeas : MeasurableSet C := MeasurableSet.of_mem_measurableCylinders hC
  rw [mem_measurableCylinders] at hC
  obtain ⟨F, S, _, rfl⟩ := hC
  suffices hreal : (μ.map (shift g)).real (cylinder F S) = μ.real (cylinder F S) by
    unfold Measure.real at hreal
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
  rw [measureReal_cylinder_eq_sum_edgeCyl (μ.map (shift g)),
    measureReal_cylinder_eq_sum_edgeCyl μ]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases hτ : τ ∈ S
  · simp only [hτ, ↓reduceIte]
    rw [Measure.real, Measure.map_apply (measurable_shift g) (edgeCyl_measurableSet F τ)]
    change μ.real (shift g ⁻¹' edgeCyl F τ) = μ.real (edgeCyl F τ)
    rw [shift_preimage_edgeCyl]
    set F' := F.image (fun e => g⁻¹ • e)
    set τ' : ↥F' → Bool := fun e => τ ⟨g • e.1, by
      obtain ⟨e₀, he₀, hEq⟩ := Finset.mem_image.mp e.2
      rwa [← hEq, smul_inv_smul]⟩
    rw [measureReal_edgeCyl_reduce_lattice μ hTF.1 F' τ',
      measureReal_edgeCyl_reduce_lattice μ hTF.1 F τ]
    have hbad_iff :
        (∃ e : ↥F', e.1 ∉ (hypercubicLattice d).edgeSet ∧ τ' e = true) ↔
        (∃ e : ↥F, e.1 ∉ (hypercubicLattice d).edgeSet ∧ τ e = true) := by
      constructor
      · rintro ⟨e, hne, hτe⟩
        obtain ⟨e₀, he₀, hEq⟩ := Finset.mem_image.mp e.2
        refine ⟨⟨e₀, he₀⟩, ?_, ?_⟩
        · intro hlat; apply hne
          rw [← hEq]; exact (smul_mem_hypercubicLattice_edgeSet g⁻¹ e₀).mpr hlat
        · have : g • e.1 = e₀ := by rw [← hEq, smul_inv_smul]
          simpa [τ', this] using hτe
      · rintro ⟨e, hne, hτe⟩
        have hmem : g⁻¹ • e.1 ∈ F' := Finset.mem_image_of_mem _ e.2
        refine ⟨⟨g⁻¹ • e.1, hmem⟩, ?_, ?_⟩
        · intro hlat; exact hne ((smul_mem_hypercubicLattice_edgeSet g⁻¹ e.1).mp hlat)
        · simpa [τ', smul_inv_smul] using hτe
    by_cases hbad : ∃ e : ↥F, e.1 ∉ (hypercubicLattice d).edgeSet ∧ τ e = true
    · rw [ite_eq_left (hbad_iff.mpr hbad), ite_eq_left hbad]
    · rw [ite_eq_right (mt hbad_iff.mp hbad), ite_eq_right hbad]
      let Flat := F.filter fun e => e ∈ (hypercubicLattice d).edgeSet
      let Flat' := F'.filter fun e => e ∈ (hypercubicLattice d).edgeSet
      rw [hTF.2 Flat' (fun _ he => (Finset.mem_filter.mp he).2),
        hTF.2 Flat (fun _ he => (Finset.mem_filter.mp he).2)]
      have hFlat' : Flat' = Flat.image (fun e => g⁻¹ • e) := by
        ext e
        simp only [Flat', Flat, F', Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨e₀, he₀, rfl⟩, hlat⟩
          exact ⟨e₀, ⟨he₀, (smul_mem_hypercubicLattice_edgeSet g⁻¹ e₀).mp hlat⟩, rfl⟩
        · rintro ⟨e₀, ⟨he₀, hlat⟩, rfl⟩
          exact ⟨⟨e₀, he₀, rfl⟩, (smul_mem_hypercubicLattice_edgeSet g⁻¹ e₀).mpr hlat⟩
      refine Finset.sum_bij (fun S' _ => S'.image (fun e => g • e)) ?_ ?_ ?_ ?_
      · intro S' hS'
        refine Finset.mem_powerset.mpr fun e he => ?_
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
        have he'F' := Finset.mem_powerset.mp hS' he'
        rw [hFlat'] at he'F'
        obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he'F'
        rwa [smul_inv_smul]
      · intro S₁ _ S₂ _ hEq
        ext e
        constructor
        · intro h1
          have : g • e ∈ S₂.image (fun e' => g • e') := hEq ▸ Finset.mem_image_of_mem _ h1
          obtain ⟨e', he', hEq'⟩ := Finset.mem_image.mp this
          rwa [(MulAction.injective g) hEq'] at he'
        · intro h2
          have : g • e ∈ S₁.image (fun e' => g • e') := hEq.symm ▸ Finset.mem_image_of_mem _ h2
          obtain ⟨e', he', hEq'⟩ := Finset.mem_image.mp this
          rwa [(MulAction.injective g) hEq'] at he'
      · intro S0 hS0
        refine ⟨S0.image (fun e => g⁻¹ • e), ?_, ?_⟩
        · refine Finset.mem_powerset.mpr fun e he => ?_
          obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
          rw [hFlat']
          exact Finset.mem_image_of_mem _ (Finset.mem_powerset.mp hS0 he₀)
        · ext e
          simp only [Finset.mem_image]
          exact ⟨fun ⟨_, ⟨e₀, he₀, rfl⟩, hEq⟩ => by rw [smul_inv_smul] at hEq; exact hEq ▸ he₀,
            fun h => ⟨g⁻¹ • e, ⟨e, h, rfl⟩, smul_inv_smul g e⟩⟩
      · intro S' hS'
        have hwt : traceWeight β Flat' (fun e => τ' ⟨e.1, (Finset.mem_filter.mp e.2).1⟩) S' =
            traceWeight β Flat (fun e => τ ⟨e.1, (Finset.mem_filter.mp e.2).1⟩)
              (S'.image (fun e => g • e)) := by
          unfold traceWeight
          refine Finset.prod_bij (fun (e : ↥Flat') _ => (⟨g • e.1, by
            have he : e.1 ∈ Flat.image (fun e => g⁻¹ • e) := hFlat' ▸ e.2
            obtain ⟨e₀, he₀, hEq⟩ := Finset.mem_image.mp he
            rwa [← hEq, smul_inv_smul]⟩ : ↥Flat)) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ h; exact Subtype.ext ((MulAction.injective g) (congrArg Subtype.val h))
          · intro e _
            refine ⟨⟨g⁻¹ • e.1, by rw [hFlat']; exact Finset.mem_image_of_mem _ e.2⟩,
              Finset.mem_univ _, Subtype.ext (smul_inv_smul g e.1)⟩
          · intro e _
            have hmem_iff : g • e.1 ∈ S'.image (fun e' => g • e') ↔ e.1 ∈ S' := by
              simp only [Finset.mem_image]
              exact ⟨fun ⟨e', he', hEq⟩ => by rwa [(MulAction.injective g) hEq] at he',
                fun h => ⟨e.1, h, rfl⟩⟩
            simp [τ', hmem_iff]
        rw [hwt]
        congr 1
        have hS'_eq :
            S' = (S'.image (fun e => g • e)).image (Sym2.map fun v : Site d => g⁻¹ • v) := by
          ext e
          simp only [Finset.mem_image]
          constructor
          · intro h
            refine ⟨g • e, ⟨e, h, rfl⟩, ?_⟩
            induction e using Sym2.inductionOn with
            | _ u v => simp [smul_sym2_mk, Sym2.map_mk]
          · rintro ⟨_, ⟨e', he', rfl⟩, rfl⟩
            induction e' using Sym2.inductionOn with
            | _ u v => simpa [smul_sym2_mk, Sym2.map_mk] using he'
        have hbdry : edgeBoundary S' =
            (edgeBoundary (S'.image (fun e => g • e))).image (fun v => g⁻¹ • v) := by
          rw [← edgeBoundary_image (MulAction.injective g⁻¹), ← hS'_eq]
        have hsp_eq : (fun σ : ConfigSpace (Site d) =>
            spinProd ((edgeBoundary (S'.image (fun e => g • e))).image (fun v => g⁻¹ • v)) σ) =
            fun σ => spinProd (edgeBoundary (S'.image (fun e => g • e))) (shift g σ) := by
          funext σ
          unfold spinProd
          rw [Finset.prod_image (fun a _ b _ h => (MulAction.injective g⁻¹) h)]
          rfl
        rw [hbdry, hsp_eq, hν g]
  · simp [hτ]

/-- Strong mixing on elementary cylinders transferred from a spin state via
`SatisfiesTraceFormula`. -/
theorem strongMixing_edgeCyl_of_traceFormula {β : ℝ}
    (μ : Measure (ConfigSpace (Sym2 (Site d)))) [IsProbabilityMeasure μ]
    (ν : Measure (ConfigSpace (Site d))) [IsProbabilityMeasure ν]
    (hTF : SatisfiesTraceFormula d β μ ν)
    (hmix : ∀ A B : Finset (Site d),
      Tendsto (fun x : Site d =>
        ∫ σ, spinProd A σ * spinProd B (shift (Multiplicative.ofAdd x) σ) ∂ν)
        cofinite (𝓝 ((∫ σ, spinProd A σ ∂ν) * (∫ σ, spinProd B σ ∂ν))))
    (F₁ F₂ : Finset (Sym2 (Site d))) (τ₁ : ↥F₁ → Bool) (τ₂ : ↥F₂ → Bool) :
    Tendsto (fun x : Site d =>
        μ.real (edgeCyl F₁ τ₁ ∩ (shift (Multiplicative.ofAdd x) :
          ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d))) ⁻¹' edgeCyl F₂ τ₂))
      cofinite (𝓝 (μ.real (edgeCyl F₁ τ₁) * μ.real (edgeCyl F₂ τ₂))) := by
  classical
  -- Reduce both `F₁` and `F₂` to their lattice edges
  have hbad1 : (∃ e : ↥F₁, e.1 ∉ (hypercubicLattice d).edgeSet ∧ τ₁ e = true) →
      Tendsto (fun x : Site d =>
          μ.real (edgeCyl F₁ τ₁ ∩ (shift (Multiplicative.ofAdd x) :
            ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d))) ⁻¹' edgeCyl F₂ τ₂))
        cofinite (𝓝 (μ.real (edgeCyl F₁ τ₁) * μ.real (edgeCyl F₂ τ₂))) := by
    intro hb
    have h0 : μ.real (edgeCyl F₁ τ₁) = 0 := by
      rw [measureReal_edgeCyl_reduce_lattice μ hTF.1, ite_eq_left hb]
    rw [h0, zero_mul]
    refine tendsto_const_nhds.congr fun x => (le_antisymm ?_ measureReal_nonneg).symm
    exact (measureReal_mono Set.inter_subset_left).trans (le_of_eq h0)
  by_cases hb1 : ∃ e : ↥F₁, e.1 ∉ (hypercubicLattice d).edgeSet ∧ τ₁ e = true
  · exact hbad1 hb1
  by_cases hb2 : ∃ e : ↥F₂, e.1 ∉ (hypercubicLattice d).edgeSet ∧ τ₂ e = true
  · have h0 : μ.real (edgeCyl F₂ τ₂) = 0 := by
      rw [measureReal_edgeCyl_reduce_lattice μ hTF.1, ite_eq_left hb2]
    rw [h0, mul_zero]
    refine tendsto_const_nhds.congr fun x => (le_antisymm ?_ measureReal_nonneg).symm
    obtain ⟨e, hne, hτe⟩ := hb2
    set g := Multiplicative.ofAdd x
    have hsub : edgeCyl F₁ τ₁ ∩ (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' edgeCyl F₂ τ₂ ⊆
        {ω | ω (g⁻¹ • e.1) = true} := fun ω ⟨_, h2⟩ => by
      simpa [edgeCyl, shift_apply, hτe] using h2 e
    exact (measureReal_mono hsub).trans (le_of_eq (hTF.1 (g⁻¹ • e.1)
      (fun hlat => hne ((smul_mem_hypercubicLattice_edgeSet g⁻¹ e.1).mp hlat))))
  -- Both `F₁`, `F₂` have `τ = false` on all non-lattice edges; reduce to lattice filters
  let L₁ := F₁.filter fun e => e ∈ (hypercubicLattice d).edgeSet
  let L₂ := F₂.filter fun e => e ∈ (hypercubicLattice d).edgeSet
  let σ₁ : ↥L₁ → Bool := fun e => τ₁ ⟨e.1, (Finset.mem_filter.mp e.2).1⟩
  let σ₂ : ↥L₂ → Bool := fun e => τ₂ ⟨e.1, (Finset.mem_filter.mp e.2).1⟩
  have hμ1 : μ.real (edgeCyl F₁ τ₁) = μ.real (edgeCyl L₁ σ₁) := by
    rw [measureReal_edgeCyl_reduce_lattice μ hTF.1, ite_eq_right hb1]
  have hμ2 : μ.real (edgeCyl F₂ τ₂) = μ.real (edgeCyl L₂ σ₂) := by
    rw [measureReal_edgeCyl_reduce_lattice μ hTF.1, ite_eq_right hb2]
  rw [hμ1, hμ2]
  -- Pick a box containing `edgeVertices L₁ ∪ edgeVertices L₂`
  obtain ⟨N, hN⟩ := finite_subset_box
    ((edgeVertices L₁ ∪ edgeVertices L₂ : Finset (Site d)) : Set (Site d))
    (edgeVertices L₁ ∪ edgeVertices L₂).finite_toSet
  have hfar : ∀ᶠ x : Site d in cofinite, x ∉ box d (2 * N) :=
    Filter.mem_cofinite.mpr (by
      simpa only [Set.compl_ofPred, Classical.not_not, Set.ofPred_mem_eq] using
        box_finite d (2 * N))
  -- Main target limit on the lattice parts
  have htarget : Tendsto (fun x : Site d =>
      ∑ S₁ ∈ L₁.powerset, ∑ S₂ ∈ L₂.powerset,
        traceWeight β L₁ σ₁ S₁ * traceWeight β L₂ σ₂ S₂ *
          ∫ σ, spinProd (edgeBoundary S₁) σ *
            spinProd (edgeBoundary S₂) (shift (Multiplicative.ofAdd x) σ) ∂ν)
      cofinite (𝓝 (μ.real (edgeCyl L₁ σ₁) * μ.real (edgeCyl L₂ σ₂))) := by
    rw [hTF.2 L₁ (fun _ he => (Finset.mem_filter.mp he).2) σ₁,
      hTF.2 L₂ (fun _ he => (Finset.mem_filter.mp he).2) σ₂,
      Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine tendsto_finset_sum_real _ fun S₁ _ => tendsto_finset_sum_real _ fun S₂ _ => ?_
    have h := (hmix (edgeBoundary S₁) (edgeBoundary S₂)).const_mul
      (traceWeight β L₁ σ₁ S₁ * traceWeight β L₂ σ₂ S₂)
    convert h using 2; ring
  refine htarget.congr' ?_
  filter_upwards [hfar] with x hx_far
  set g : Multiplicative (Site d) := Multiplicative.ofAdd x
  have hsm_site : ∀ v : Site d, g⁻¹ • v = v - x := by
    intro v; funext i
    rw [StatMech.Percolation.smul_site_apply]
    change Multiplicative.toAdd (Multiplicative.ofAdd x)⁻¹ i + v i = v i - x i
    rw [← ofAdd_neg, toAdd_ofAdd]; simp [Pi.neg_apply]; ring
  let L₂' := L₂.image (fun e => g⁻¹ • e)
  let σ₂' : ↥L₂' → Bool := fun e => σ₂ ⟨g • e.1, by
    obtain ⟨e₀, he₀, hEq⟩ := Finset.mem_image.mp e.2
    rwa [← hEq, smul_inv_smul]⟩
  have hVdisj : Disjoint (edgeVertices L₁) (edgeVertices L₂') := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨e₂', he₂', hve₂'⟩ := mem_edgeVertices.mp hv2
    obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp he₂'
    have hgv : g • v ∈ e₂ := by
      induction e₂ using Sym2.inductionOn with
      | _ a b =>
        rw [smul_sym2_mk, Sym2.mem_iff] at hve₂'
        rw [Sym2.mem_iff]
        rcases hve₂' with rfl | rfl
        · left; exact smul_inv_smul g a
        · right; exact smul_inv_smul g b
    have hv1N : v ∈ box d N := hN (Finset.mem_union_left _ hv1)
    have hgvN : g • v ∈ box d N :=
      hN (Finset.mem_union_right _ (mem_edgeVertices.mpr ⟨e₂, he₂, hgv⟩))
    apply hx_far
    intro i
    have h1 : (v i).natAbs ≤ N := hv1N i
    have h2 : ((g • v) i).natAbs ≤ N := hgvN i
    have hgv_eq : (g • v) i = x i + v i := StatMech.Percolation.smul_site_apply g v i
    have hxi : x i = (g • v) i - v i := by linarith
    rw [hxi]
    calc ((g • v) i - v i).natAbs ≤ ((g • v) i).natAbs + (v i).natAbs := Int.natAbs_sub_le _ _
      _ ≤ N + N := Nat.add_le_add h2 h1
      _ = 2 * N := by omega
  have hLdisj : Disjoint L₁ L₂' := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨⟨v, w⟩, hvw⟩ := e.exists_rep
    have hv : v ∈ e := hvw ▸ Sym2.mem_mk_left v w
    exact Finset.disjoint_left.mp hVdisj
      (mem_edgeVertices.mpr ⟨e, he1, hv⟩) (mem_edgeVertices.mpr ⟨e, he2, hv⟩)
  -- First equate the intersection with `edgeCyl (L₁ ∪ L₂') σ₁₂` (dropping non-lattice edges)
  let σ₁₂ : ↥(L₁ ∪ L₂') → Bool := fun e =>
    if h1 : e.1 ∈ L₁ then σ₁ ⟨e.1, h1⟩
    else σ₂' ⟨e.1, (Finset.mem_union.mp e.2).resolve_left h1⟩
  have hinter_eq :
      μ.real (edgeCyl F₁ τ₁ ∩ (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' edgeCyl F₂ τ₂) =
        μ.real (edgeCyl (L₁ ∪ L₂') σ₁₂) := by
    have hsub1 : edgeCyl F₁ τ₁ ∩ (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' edgeCyl F₂ τ₂ ⊆
        edgeCyl (L₁ ∪ L₂') σ₁₂ := by
      rintro ω ⟨h1, h2⟩ e
      by_cases he1 : e.1 ∈ L₁
      · simp only [σ₁₂, dite_eq_left he1]; exact h1 ⟨e.1, (Finset.mem_filter.mp he1).1⟩
      · have he2 : e.1 ∈ L₂' := (Finset.mem_union.mp e.2).resolve_left he1
        simp only [σ₁₂, dite_eq_right he1]
        obtain ⟨e₀, he₀, hEq⟩ := Finset.mem_image.mp he2
        have h2' := h2 ⟨e₀, (Finset.mem_filter.mp he₀).1⟩
        have hge : g • e.1 = e₀ := by rw [← hEq, smul_inv_smul]
        simpa [shift_apply, hEq, σ₂', σ₂, hge] using h2'
    let Fnon := (F₁.filter fun e => e ∉ (hypercubicLattice d).edgeSet) ∪
      (F₂.filter fun e => e ∉ (hypercubicLattice d).edgeSet).image (fun e => g⁻¹ • e)
    have hsub2 : edgeCyl (L₁ ∪ L₂') σ₁₂ ⊆
        (edgeCyl F₁ τ₁ ∩ (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' edgeCyl F₂ τ₂) ∪
        ⋃ e ∈ Fnon, {ω | ω e = true} := by
      intro ω hω
      by_cases hmem :
          ω ∈ edgeCyl F₁ τ₁ ∩ (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' edgeCyl F₂ τ₂
      · exact Or.inl hmem
      · right
        push Not at hb1 hb2
        by_cases h1 : ω ∈ edgeCyl F₁ τ₁
        · have h2 : ω ∉ (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' edgeCyl F₂ τ₂ :=
            fun h => hmem ⟨h1, h⟩
          simp only [Set.mem_preimage, edgeCyl, Set.mem_ofPred_eq, shift_apply, not_forall] at h2
          obtain ⟨e, he⟩ := h2
          by_cases hlat : e.1 ∈ (hypercubicLattice d).edgeSet
          · exfalso
            have heL2 : e.1 ∈ L₂ := Finset.mem_filter.mpr ⟨e.2, hlat⟩
            have heL2' : g⁻¹ • e.1 ∈ L₂' := Finset.mem_image_of_mem _ heL2
            have heNot1 : g⁻¹ • e.1 ∉ L₁ := Finset.disjoint_right.mp hLdisj heL2'
            have hval := hω ⟨g⁻¹ • e.1, Finset.mem_union_right _ heL2'⟩
            simp only [σ₁₂, dite_eq_right heNot1, σ₂', σ₂, smul_inv_smul] at hval
            exact he hval
          · refine Set.mem_biUnion (Finset.mem_union_right _ (Finset.mem_image_of_mem _
              (Finset.mem_filter.mpr ⟨e.2, hlat⟩))) ?_
            have hτf : τ₂ e = false := Bool.eq_false_iff.mpr (hb2 e hlat)
            cases hωe : ω (g⁻¹ • e.1)
            · exfalso; exact he (hωe.trans hτf.symm)
            · exact hωe
        · simp only [edgeCyl, Set.mem_ofPred_eq, not_forall] at h1
          obtain ⟨e, he⟩ := h1
          by_cases hlat : e.1 ∈ (hypercubicLattice d).edgeSet
          · exfalso
            have heL1 : e.1 ∈ L₁ := Finset.mem_filter.mpr ⟨e.2, hlat⟩
            have hval := hω ⟨e.1, Finset.mem_union_left _ heL1⟩
            simp only [σ₁₂, dite_eq_left heL1, σ₁] at hval
            exact he hval
          · refine Set.mem_biUnion (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨e.2, hlat⟩)) ?_
            have hτf : τ₁ e = false := Bool.eq_false_iff.mpr (hb1 e hlat)
            cases hωe : ω e.1
            · exfalso; exact he (hωe.trans hτf.symm)
            · exact hωe
    have hnull : μ.real (⋃ e ∈ Fnon, {ω | ω e = true}) = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      calc
        μ.real (⋃ e ∈ Fnon, {ω | ω e = true}) ≤ ∑ e ∈ Fnon, μ.real {ω | ω e = true} :=
          measureReal_biUnion_finset_le Fnon _
        _ = ∑ _e ∈ Fnon, (0 : ℝ) := by
          refine Finset.sum_congr rfl fun e he => hTF.1 e ?_
          rcases Finset.mem_union.mp he with h | h
          · exact (Finset.mem_filter.mp h).2
          · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp h
            intro hlat
            exact (Finset.mem_filter.mp he₀).2 ((smul_mem_hypercubicLattice_edgeSet g⁻¹ e₀).mp hlat)
        _ = 0 := Finset.sum_const_zero
    refine le_antisymm (measureReal_mono hsub1) ?_
    have hle := (measureReal_mono (μ := μ) hsub2).trans (measureReal_union_le (μ := μ) _ _)
    linarith
  rw [hinter_eq, hTF.2 (L₁ ∪ L₂') (fun e he => by
    rcases Finset.mem_union.mp he with h | h
    · exact (Finset.mem_filter.mp h).2
    · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp h
      exact (smul_mem_hypercubicLattice_edgeSet g⁻¹ e₀).mpr (Finset.mem_filter.mp he₀).2) σ₁₂]
  -- Reindex `L₁.powerset ×ˢ L₂.powerset` onto `(L₁ ∪ L₂').powerset`
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun (p : Finset (Sym2 (Site d)) × Finset (Sym2 (Site d))) _ =>
      p.1 ∪ p.2.image (fun e => g⁻¹ • e)) ?_ ?_ ?_ ?_
  · rintro ⟨S₁, S₂⟩ hp
    obtain ⟨hS₁, hS₂⟩ := Finset.mem_product.mp hp
    refine Finset.mem_powerset.mpr (Finset.union_subset
      ((Finset.mem_powerset.mp hS₁).trans Finset.subset_union_left)
      ((Finset.image_subset_image (Finset.mem_powerset.mp hS₂)).trans Finset.subset_union_right))
  · rintro ⟨S₁, S₂⟩ hp ⟨T₁, T₂⟩ hq hEq
    obtain ⟨hS₁, hS₂⟩ := Finset.mem_product.mp hp
    obtain ⟨hT₁, hT₂⟩ := Finset.mem_product.mp hq
    have h1 : S₁ = T₁ := by
      ext e; constructor
      · intro h
        have hm : e ∈ T₁ ∪ T₂.image (fun e' => g⁻¹ • e') := hEq ▸ Finset.mem_union_left _ h
        exact (Finset.mem_union.mp hm).resolve_right fun h2 =>
          Finset.disjoint_left.mp hLdisj (Finset.mem_powerset.mp hS₁ h)
            (Finset.image_subset_image (Finset.mem_powerset.mp hT₂) h2)
      · intro h
        have hm : e ∈ S₁ ∪ S₂.image (fun e' => g⁻¹ • e') := hEq.symm ▸ Finset.mem_union_left _ h
        exact (Finset.mem_union.mp hm).resolve_right fun h2 =>
          Finset.disjoint_left.mp hLdisj (Finset.mem_powerset.mp hT₁ h)
            (Finset.image_subset_image (Finset.mem_powerset.mp hS₂) h2)
    have h2 : S₂ = T₂ := by
      ext e; constructor
      · intro h
        have hm : g⁻¹ • e ∈ T₁ ∪ T₂.image (fun e' => g⁻¹ • e') :=
          hEq ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
        have hmem := (Finset.mem_union.mp hm).resolve_left fun h1' =>
          Finset.disjoint_left.mp hLdisj (Finset.mem_powerset.mp hT₁ h1')
            (Finset.mem_image_of_mem _ (Finset.mem_powerset.mp hS₂ h))
        obtain ⟨e', he', hEq'⟩ := Finset.mem_image.mp hmem
        rwa [(MulAction.injective g⁻¹) hEq'] at he'
      · intro h
        have hm : g⁻¹ • e ∈ S₁ ∪ S₂.image (fun e' => g⁻¹ • e') :=
          hEq.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
        have hmem := (Finset.mem_union.mp hm).resolve_left fun h1' =>
          Finset.disjoint_left.mp hLdisj (Finset.mem_powerset.mp hS₁ h1')
            (Finset.mem_image_of_mem _ (Finset.mem_powerset.mp hT₂ h))
        obtain ⟨e', he', hEq'⟩ := Finset.mem_image.mp hmem
        rwa [(MulAction.injective g⁻¹) hEq'] at he'
    exact Prod.ext h1 h2
  · intro S hS
    refine ⟨(S ∩ L₁, (S ∩ L₂').image (fun e => g • e)), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_powerset.mpr Finset.inter_subset_right
    · refine Finset.mem_powerset.mpr fun e he => ?_
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp he').2
      rwa [smul_inv_smul]
    · ext e
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro (⟨heS, _⟩ | ⟨_, ⟨e', ⟨he'S, _⟩, rfl⟩, rfl⟩)
        · exact heS
        · rwa [inv_smul_smul]
      · intro heS
        rcases Finset.mem_union.mp (Finset.mem_powerset.mp hS heS) with h1 | h2
        · exact Or.inl ⟨heS, h1⟩
        · exact Or.inr ⟨g • e, ⟨e, ⟨heS, h2⟩, rfl⟩, inv_smul_smul g e⟩
  · rintro ⟨S₁, S₂⟩ hp
    obtain ⟨hS₁, hS₂⟩ := Finset.mem_product.mp hp
    let S₂' := S₂.image (fun e => g⁻¹ • e)
    have hVsub1 : edgeVertices S₁ ⊆ edgeVertices L₁ :=
      Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.mem_powerset.mp hS₁)
    have hVsub2 : edgeVertices S₂' ⊆ edgeVertices L₂' :=
      Finset.biUnion_subset_biUnion_of_subset_left _
        (Finset.image_subset_image (Finset.mem_powerset.mp hS₂))
    have hSVdisj : Disjoint (edgeVertices S₁) (edgeVertices S₂') :=
      hVdisj.mono hVsub1 hVsub2
    have hbdry_u : edgeBoundary (S₁ ∪ S₂') = edgeBoundary S₁ ∪ edgeBoundary S₂' :=
      edgeBoundary_union_of_disjoint_vertices hSVdisj
    have hbdry_disj : Disjoint (edgeBoundary S₁) (edgeBoundary S₂') :=
      hSVdisj.mono (edgeBoundary_subset_edgeVertices S₁) (edgeBoundary_subset_edgeVertices S₂')
    have hS₂'_map : S₂' = S₂.image (Sym2.map fun v : Site d => g⁻¹ • v) := by
      ext e; simp only [S₂', Finset.mem_image]
      refine exists_congr fun e₀ => and_congr_right fun _ => ?_
      induction e₀ using Sym2.inductionOn with
      | _ a b => simp [smul_sym2_mk, Sym2.map_mk]
    have hspin_eq : (fun σ : ConfigSpace (Site d) =>
        spinProd (edgeBoundary (S₁ ∪ S₂')) σ) =
        fun σ => spinProd (edgeBoundary S₁) σ * spinProd (edgeBoundary S₂) (shift g σ) := by
      funext σ
      rw [hbdry_u]
      unfold spinProd
      rw [Finset.prod_union hbdry_disj, hS₂'_map, edgeBoundary_image (MulAction.injective g⁻¹),
        Finset.prod_image (fun a _ b _ h => (MulAction.injective g⁻¹) h)]
      rfl
    have hwt_eq : traceWeight β (L₁ ∪ L₂') σ₁₂ (S₁ ∪ S₂') =
        traceWeight β L₁ σ₁ S₁ * traceWeight β L₂ σ₂ S₂ := by
      unfold traceWeight
      simp only [Finset.univ_eq_attach]
      have hsplit : (∏ e ∈ (L₁ ∪ L₂').attach,
            traceCoeff β (σ₁₂ e) (decide (e.1 ∈ S₁ ∪ S₂'))) =
          (∏ e ∈ L₁.attach, traceCoeff β (σ₁ e) (decide (e.1 ∈ S₁))) *
          (∏ e ∈ L₂'.attach, traceCoeff β (σ₂' e) (decide (e.1 ∈ S₂'))) := by
        rw [← Finset.prod_filter_mul_prod_filter_not (L₁ ∪ L₂').attach (fun e => e.1 ∈ L₁)]
        congr 1
        · refine Finset.prod_bij (fun e he => ⟨e.1, (Finset.mem_filter.mp he).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_attach _ _
          · intro a _ b _ h; exact Subtype.ext (congrArg (Subtype.val : ↥L₁ → _) h)
          · intro e _
            exact ⟨⟨e.1, Finset.mem_union_left _ e.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, e.2⟩, Subtype.ext rfl⟩
          · intro e he
            have he1 : e.1 ∈ L₁ := (Finset.mem_filter.mp he).2
            have heNot2 : e.1 ∉ S₂' := fun h =>
              Finset.disjoint_left.mp hLdisj he1
                (Finset.image_subset_image (Finset.mem_powerset.mp hS₂) h)
            simp [σ₁₂, dite_eq_left he1, heNot2]
        · refine Finset.prod_bij (fun e he =>
              ⟨e.1, (Finset.mem_union.mp e.2).resolve_left (Finset.mem_filter.mp he).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_attach _ _
          · intro a _ b _ h; exact Subtype.ext (congrArg (Subtype.val : ↥L₂' → _) h)
          · intro e _
            have hnot1 : e.1 ∉ L₁ := Finset.disjoint_right.mp hLdisj e.2
            exact ⟨⟨e.1, Finset.mem_union_right _ e.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hnot1⟩, Subtype.ext rfl⟩
          · intro e he
            have hnot1 : e.1 ∉ L₁ := (Finset.mem_filter.mp he).2
            have heNotS1 : e.1 ∉ S₁ := fun h => hnot1 (Finset.mem_powerset.mp hS₁ h)
            simp [σ₁₂, dite_eq_right hnot1, heNotS1]
      rw [hsplit]
      congr 1
      refine (Finset.prod_bij (fun (e : ↥L₂) _ =>
          (⟨g⁻¹ • e.1, Finset.mem_image_of_mem _ e.2⟩ : ↥L₂')) ?_ ?_ ?_ ?_).symm
      · intro _ _; exact Finset.mem_attach _ _
      · intro a _ b _ h; exact Subtype.ext ((MulAction.injective g⁻¹) (congrArg Subtype.val h))
      · intro e _
        obtain ⟨e₀, he₀, hEq⟩ := Finset.mem_image.mp e.2
        exact ⟨⟨e₀, he₀⟩, Finset.mem_attach _ _, Subtype.ext hEq⟩
      · intro e _
        have hmem_iff : g⁻¹ • e.1 ∈ S₂' ↔ e.1 ∈ S₂ := by
          simp only [S₂', Finset.mem_image]
          exact ⟨fun ⟨e', he', hEq⟩ => by rwa [(MulAction.injective g⁻¹) hEq] at he',
            fun h => ⟨e.1, h, rfl⟩⟩
        simp [σ₂', smul_inv_smul, hmem_iff]
    rw [hwt_eq, hspin_eq]

/-- Upgrade strong mixing from elementary cylinders to all measurable events for a
translation-invariant probability measure. -/
theorem strongMixing_measurable_of_edgeCyl
    (μ : Measure (ConfigSpace (Sym2 (Site d)))) [IsProbabilityMeasure μ]
    (hti : IsTranslationInvariant (G := Multiplicative (Site d)) μ)
    (hmix : ∀ (F₁ F₂ : Finset (Sym2 (Site d))) (τ₁ : ↥F₁ → Bool) (τ₂ : ↥F₂ → Bool),
      Tendsto (fun x : Site d =>
          μ.real (edgeCyl F₁ τ₁ ∩ (shift (Multiplicative.ofAdd x) :
            ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d))) ⁻¹' edgeCyl F₂ τ₂))
        cofinite (𝓝 (μ.real (edgeCyl F₁ τ₁) * μ.real (edgeCyl F₂ τ₂))))
    {A B : Set (ConfigSpace (Sym2 (Site d)))} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun x : Site d =>
        μ.real (A ∩ (shift (Multiplicative.ofAdd x) :
          ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d))) ⁻¹' B))
      cofinite (𝓝 (μ.real A * μ.real B)) := by
  classical
  -- Step 1: upgrade from elementary cylinders to all `measurableCylinders`
  have hcyl : ∀ C ∈ measurableCylinders (fun _ : Sym2 (Site d) => Bool),
      ∀ D ∈ measurableCylinders (fun _ : Sym2 (Site d) => Bool),
        Tendsto (fun x : Site d =>
            μ.real (C ∩ (shift (Multiplicative.ofAdd x) :
              ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d))) ⁻¹' D))
          cofinite (𝓝 (μ.real C * μ.real D)) := by
    intro C hC D hD
    rw [mem_measurableCylinders] at hC hD
    obtain ⟨F₁, S₁, _, rfl⟩ := hC
    obtain ⟨F₂, S₂, _, rfl⟩ := hD
    have hinter_sum : ∀ x : Site d,
        μ.real (cylinder F₁ S₁ ∩ (shift (Multiplicative.ofAdd x) :
            ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d))) ⁻¹' cylinder F₂ S₂) =
          ∑ τ₁ : ↥F₁ → Bool, ∑ τ₂ : ↥F₂ → Bool,
            if τ₁ ∈ S₁ ∧ τ₂ ∈ S₂ then
              μ.real (edgeCyl F₁ τ₁ ∩ (shift (Multiplicative.ofAdd x) :
                ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d))) ⁻¹' edgeCyl F₂ τ₂)
            else 0 := by
      intro x
      set g := Multiplicative.ofAdd x
      let pairs : Finset ((↥F₁ → Bool) × (↥F₂ → Bool)) :=
        Finset.univ.filter fun p => p.1 ∈ S₁ ∧ p.2 ∈ S₂
      have hunion : cylinder F₁ S₁ ∩ (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' cylinder F₂ S₂ =
          ⋃ p ∈ pairs,
            (edgeCyl F₁ p.1 ∩ (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' edgeCyl F₂ p.2) := by
        ext ω
        simp only [Set.mem_inter_iff, cylinder, Set.mem_preimage, Set.mem_iUnion, pairs,
          Finset.mem_filter, Finset.mem_univ, true_and, edgeCyl, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨(fun e => ω e.1, fun e => (shift g ω) e.1), ⟨h1, h2⟩, fun _ => rfl, fun _ => rfl⟩
        · rintro ⟨⟨τ₁, τ₂⟩, ⟨h1, h2⟩, he1, he2⟩
          exact ⟨by convert h1; funext e; exact he1 e, by convert h2; funext e; exact he2 e⟩
      rw [hunion, measureReal_biUnion_finset]
      · simp only [pairs, Finset.sum_filter, Fintype.sum_prod_type]
      · intro p _ q _ hpq
        change Disjoint _ _
        rw [Set.disjoint_left]
        rintro ω ⟨h1p, h2p⟩ ⟨h1q, h2q⟩
        apply hpq
        exact Prod.ext (funext fun e => (h1p e).symm.trans (h1q e))
          (funext fun e => (h2p e).symm.trans (h2q e))
      · intro p _
        exact (edgeCyl_measurableSet F₁ p.1).inter
          ((edgeCyl_measurableSet F₂ p.2).preimage (measurable_shift g))
    simp_rw [hinter_sum]
    rw [measureReal_cylinder_eq_sum_edgeCyl, measureReal_cylinder_eq_sum_edgeCyl, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine tendsto_finset_sum_real _ fun τ₁ _ => tendsto_finset_sum_real _ fun τ₂ _ => ?_
    by_cases h1 : τ₁ ∈ S₁ <;> by_cases h2 : τ₂ ∈ S₂
    · simp only [h1, h2, and_self, ↓reduceIte]
      exact hmix F₁ F₂ τ₁ τ₂
    · simp only [h1, h2, and_false, ↓reduceIte, mul_zero]; exact tendsto_const_nhds
    · simp only [h1, h2, false_and, ↓reduceIte, zero_mul]; exact tendsto_const_nhds
    · simp only [h1, h2, and_false, ↓reduceIte, zero_mul]; exact tendsto_const_nhds
  -- Step 2: approximate `A` and `B` in symmetric difference by measurable cylinders
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C, hCmem, hCA⟩ := fmc_exists_cylinder_symmDiff_lt μ hA
    (ε := ENNReal.ofReal (ε / 8)) (by simp [hε])
  obtain ⟨D, hDmem, hDB⟩ := fmc_exists_cylinder_symmDiff_lt μ hB
    (ε := ENNReal.ofReal (ε / 8)) (by simp [hε])
  have hCmeas : MeasurableSet C := MeasurableSet.of_mem_measurableCylinders hCmem
  have hDmeas : MeasurableSet D := MeasurableSet.of_mem_measurableCylinders hDmem
  have hCA_r : μ.real (C ∆ A) < ε / 8 := by
    have h := (ENNReal.toReal_lt_toReal (measure_ne_top μ _) (by simp)).2 hCA
    rwa [ENNReal.toReal_ofReal (by linarith)] at h
  have hDB_r : μ.real (D ∆ B) < ε / 8 := by
    have h := (ENNReal.toReal_lt_toReal (measure_ne_top μ _) (by simp)).2 hDB
    rwa [ENNReal.toReal_ofReal (by linarith)] at h
  have hCD_ev := (Metric.tendsto_nhds.mp (hcyl C hCmem D hDmem)) (ε / 4) (by linarith)
  filter_upwards [hCD_ev] with x hx
  set g := Multiplicative.ofAdd x
  have hD'B' : μ.real (((shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' D) ∆
      ((shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' B)) = μ.real (D ∆ B) := by
    rw [← Set.preimage_symmDiff]
    exact fmc_real_preimage_shift hti g (hDmeas.symmDiff hB)
  have hsd_sub :
      ((C ∩ (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' D) ∆
        (A ∩ (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' B)) ⊆
      (C ∆ A) ∪ (((shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' D) ∆
        ((shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' B)) := by
    intro ω hω
    simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union] at hω ⊢
    tauto
  have h1 : |μ.real (C ∩ shift g ⁻¹' D) - μ.real (A ∩ shift g ⁻¹' B)| ≤
      μ.real (C ∆ A) + μ.real (D ∆ B) := by
    calc
      |μ.real (C ∩ shift g ⁻¹' D) - μ.real (A ∩ shift g ⁻¹' B)| ≤
          μ.real ((C ∩ shift g ⁻¹' D) ∆ (A ∩ shift g ⁻¹' B)) :=
        abs_measureReal_sub_le_measureReal_symmDiff
          (hCmeas.inter (hDmeas.preimage (measurable_shift g))).nullMeasurableSet
          (hA.inter (hB.preimage (measurable_shift g))).nullMeasurableSet
      _ ≤ μ.real ((C ∆ A) ∪ ((shift g ⁻¹' D) ∆ (shift g ⁻¹' B))) := measureReal_mono hsd_sub
      _ ≤ μ.real (C ∆ A) + μ.real ((shift g ⁻¹' D) ∆ (shift g ⁻¹' B)) := measureReal_union_le _ _
      _ = μ.real (C ∆ A) + μ.real (D ∆ B) := by rw [hD'B']
  have hCA_diff : |μ.real C - μ.real A| ≤ μ.real (C ∆ A) :=
    abs_measureReal_sub_le_measureReal_symmDiff hCmeas.nullMeasurableSet hA.nullMeasurableSet
  have hDB_diff : |μ.real D - μ.real B| ≤ μ.real (D ∆ B) :=
    abs_measureReal_sub_le_measureReal_symmDiff hDmeas.nullMeasurableSet hB.nullMeasurableSet
  have hprod_diff : |μ.real C * μ.real D - μ.real A * μ.real B| ≤
      μ.real (C ∆ A) + μ.real (D ∆ B) := by
    have hid : μ.real C * μ.real D - μ.real A * μ.real B =
        (μ.real C - μ.real A) * μ.real D + μ.real A * (μ.real D - μ.real B) := by ring
    rw [hid]
    calc
      |(μ.real C - μ.real A) * μ.real D + μ.real A * (μ.real D - μ.real B)| ≤
          |(μ.real C - μ.real A) * μ.real D| + |μ.real A * (μ.real D - μ.real B)| :=
        abs_add_le _ _
      _ = |μ.real C - μ.real A| * |μ.real D| + |μ.real A| * |μ.real D - μ.real B| := by
        rw [abs_mul, abs_mul]
      _ ≤ |μ.real C - μ.real A| * 1 + 1 * |μ.real D - μ.real B| := by
        have hD1 : |μ.real D| ≤ 1 := by
          rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
        have hA1 : |μ.real A| ≤ 1 := by
          rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
        exact add_le_add (mul_le_mul_of_nonneg_left hD1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hA1 (abs_nonneg _))
      _ ≤ μ.real (C ∆ A) + μ.real (D ∆ B) := by linarith
  rw [Real.dist_eq] at hx ⊢
  have htri : |μ.real (A ∩ shift g ⁻¹' B) - μ.real A * μ.real B| ≤
      |μ.real (A ∩ shift g ⁻¹' B) - μ.real (C ∩ shift g ⁻¹' D)| +
      |μ.real (C ∩ shift g ⁻¹' D) - μ.real C * μ.real D| +
      |μ.real C * μ.real D - μ.real A * μ.real B| := by
    calc
      |μ.real (A ∩ shift g ⁻¹' B) - μ.real A * μ.real B| =
          |(μ.real (A ∩ shift g ⁻¹' B) - μ.real (C ∩ shift g ⁻¹' D)) +
            ((μ.real (C ∩ shift g ⁻¹' D) - μ.real C * μ.real D) +
              (μ.real C * μ.real D - μ.real A * μ.real B))| := by ring_nf
      _ ≤ |μ.real (A ∩ shift g ⁻¹' B) - μ.real (C ∩ shift g ⁻¹' D)| +
          |(μ.real (C ∩ shift g ⁻¹' D) - μ.real C * μ.real D) +
            (μ.real C * μ.real D - μ.real A * μ.real B)| := abs_add_le _ _
      _ ≤ _ := by
        have hab := abs_add_le (μ.real (C ∩ shift g ⁻¹' D) - μ.real C * μ.real D)
          (μ.real C * μ.real D - μ.real A * μ.real B)
        linarith
  rw [abs_sub_comm] at h1
  linarith

/-- Translation invariance of `mixedCurrentTraceLaw d (Ising.betaC d)` for `d ≥ 3`. -/
theorem mixedCurrentTraceLaw_isTranslationInvariant_at_betaC (hd : 2 < d) :
    IsTranslationInvariant (G := Multiplicative (Site d))
      (mixedCurrentTraceLaw d (ising_betaC_pos_of_two_le (by omega : 2 ≤ d)) :
        Measure (ConfigSpace (Sym2 (Site d)))) := by
  have hβ := ising_betaC_pos_of_two_le (by omega : 2 ≤ d)
  have hp := pOfBeta_pos hβ
  have hp1 := (pOfBeta_mem_Ico _ hβ.le).2
  have hnoPerc := freeInfiniteVolume_percolation_eq_zero_at_betaC hd
  have hTI_plus : IsTranslationInvariant (G := Multiplicative (Site d))
      (plusCurrentTraceLaw d hβ : Measure _) :=
    isTranslationInvariant_of_traceFormula _ _
      (plusCurrentTraceLaw_tendsto_and_formula d hβ).1 fun g A => by
        have hti := iptp_plusState_isTranslationInvariant (d := d) hβ.le le_rfl
        let eShift : MeasurableEquiv (ConfigSpace (Site d)) (ConfigSpace (Site d)) :=
          { toFun := shift g
            invFun := shift g⁻¹
            left_inv := fun ω => funext fun x => by simp [shift_apply]
            right_inv := fun ω => funext fun x => by simp [shift_apply]
            measurable_toFun := measurable_shift g
            measurable_invFun := measurable_shift g⁻¹ }
        have h := MeasurePreserving.integral_comp (hti g) eShift.measurableEmbedding (spinProd A)
        simpa [eShift] using h
  have hTI_free : IsTranslationInvariant (G := Multiplicative (Site d))
      (freeCurrentTraceLaw d hβ : Measure _) :=
    isTranslationInvariant_of_traceFormula _ _
      (freeCurrentTraceLaw_tendsto_and_formula d hβ).1
      fun g A => freeState_spinProd_shift_eq_of_noPercolation hβ hp hp1 hnoPerc g A
  intro g
  refine ⟨measurable_shift g, ?_⟩
  have hcomm :
      (shift g : ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d))) ∘ orConfig =
      orConfig ∘ Prod.map (shift g) (shift g) := by
    funext ⟨ω₁, ω₂⟩ e; rfl
  change (((plusCurrentTraceLaw d hβ).toMeasure.prod
    (freeCurrentTraceLaw d hβ).toMeasure).map orConfig).map (shift g) =
    ((plusCurrentTraceLaw d hβ).toMeasure.prod
      (freeCurrentTraceLaw d hβ).toMeasure).map orConfig
  rw [Measure.map_map (measurable_shift g) measurable_orConfig, hcomm,
    ← Measure.map_map measurable_orConfig ((measurable_shift g).prodMap (measurable_shift g)),
    ← Measure.map_prod_map _ _ (measurable_shift g) (measurable_shift g),
    (hTI_plus g).map_eq, (hTI_free g).map_eq]

/-- Strong mixing of `mixedCurrentTraceLaw d (Ising.betaC d)` (`d ≥ 3`) on all measurable events. -/
theorem mixedCurrentTraceLaw_strongMixing_at_betaC (hd : 2 < d)
    {A B : Set (ConfigSpace (Sym2 (Site d)))} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun x : Site d =>
        (mixedCurrentTraceLaw d (ising_betaC_pos_of_two_le (by omega : 2 ≤ d)) : Measure _).real
          (A ∩ (shift (Multiplicative.ofAdd x) :
            ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d))) ⁻¹' B))
      cofinite
      (𝓝 ((mixedCurrentTraceLaw d (ising_betaC_pos_of_two_le (by omega : 2 ≤ d)) :
            Measure _).real A *
          (mixedCurrentTraceLaw d (ising_betaC_pos_of_two_le (by omega : 2 ≤ d)) :
            Measure _).real B)) := by
  classical
  have hβ := ising_betaC_pos_of_two_le (by omega : 2 ≤ d)
  have hp := pOfBeta_pos hβ
  have hp1 := (pOfBeta_mem_Ico _ hβ.le).2
  have hnoPerc := freeInfiniteVolume_percolation_eq_zero_at_betaC hd
  have hmix_plus := strongMixing_edgeCyl_of_traceFormula
    (plusCurrentTraceLaw d hβ : Measure _) (plusState d (Ising.betaC d) 0 : Measure _)
    (plusCurrentTraceLaw_tendsto_and_formula d hβ).1
    (fun A B => plusState_spinProd_strongMixing (d := d) hβ.le le_rfl A B)
  have hmix_free := strongMixing_edgeCyl_of_traceFormula
    (freeCurrentTraceLaw d hβ : Measure _) (freeState d (Ising.betaC d) 0 : Measure _)
    (freeCurrentTraceLaw_tendsto_and_formula d hβ).1
    (fun A B => freeState_spinProd_strongMixing_of_noPercolation (d := d) hβ hp hp1 hnoPerc A B)
  refine strongMixing_measurable_of_edgeCyl _
    (mixedCurrentTraceLaw_isTranslationInvariant_at_betaC hd)
    (fun F₁ F₂ τ₁ τ₂ => ?_) hA hB
  -- Decompose `orConfig ⁻¹' (edgeCyl F₁ τ₁ ∩ shift g ⁻¹' edgeCyl F₂ τ₂)` into finite product sums
  have hprod_inter : ∀ x : Site d,
      (mixedCurrentTraceLaw d hβ : Measure _).real
        (edgeCyl F₁ τ₁ ∩ (shift (Multiplicative.ofAdd x) :
          ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d))) ⁻¹' edgeCyl F₂ τ₂) =
        ∑ a₁ : ↥F₁ → Bool, ∑ b₁ : ↥F₁ → Bool, ∑ a₂ : ↥F₂ → Bool, ∑ b₂ : ↥F₂ → Bool,
          if (fun e => a₁ e || b₁ e) = τ₁ ∧ (fun e => a₂ e || b₂ e) = τ₂ then
            (plusCurrentTraceLaw d hβ : Measure _).real
              (edgeCyl F₁ a₁ ∩ (shift (Multiplicative.ofAdd x) :
                ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d))) ⁻¹' edgeCyl F₂ a₂) *
            (freeCurrentTraceLaw d hβ : Measure _).real
              (edgeCyl F₁ b₁ ∩ (shift (Multiplicative.ofAdd x) :
                ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d))) ⁻¹' edgeCyl F₂ b₂)
          else 0 := by
    intro x
    set g := Multiplicative.ofAdd x
    change (((plusCurrentTraceLaw d hβ : Measure _).prod
      (freeCurrentTraceLaw d hβ : Measure _)).map orConfig).real
      (edgeCyl F₁ τ₁ ∩ (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' edgeCyl F₂ τ₂) = _
    rw [Measure.real, Measure.map_apply measurable_orConfig
      ((edgeCyl_measurableSet F₁ τ₁).inter
        ((edgeCyl_measurableSet F₂ τ₂).preimage (measurable_shift g)))]
    change ((plusCurrentTraceLaw d hβ : Measure _).prod
      (freeCurrentTraceLaw d hβ : Measure _)).real
      (orConfig ⁻¹' (edgeCyl F₁ τ₁ ∩ shift g ⁻¹' edgeCyl F₂ τ₂)) = _
    let Q : Finset (((↥F₁ → Bool) × (↥F₁ → Bool)) × ((↥F₂ → Bool) × (↥F₂ → Bool))) :=
      Finset.univ.filter fun q =>
        (fun e => q.1.1 e || q.1.2 e) = τ₁ ∧ (fun e => q.2.1 e || q.2.2 e) = τ₂
    have hunion : orConfig ⁻¹' (edgeCyl F₁ τ₁ ∩ shift g ⁻¹' edgeCyl F₂ τ₂) =
        ⋃ q ∈ Q, ((edgeCyl F₁ q.1.1 ∩ shift g ⁻¹' edgeCyl F₂ q.2.1) ×ˢ
          (edgeCyl F₁ q.1.2 ∩ shift g ⁻¹' edgeCyl F₂ q.2.2)) := by
      ext ⟨ω₁, ω₂⟩
      simp only [Set.mem_preimage, Set.mem_inter_iff, edgeCyl, orConfig, shift_apply,
        Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Q, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨((fun e => ω₁ e.1, fun e => ω₂ e.1),
          (fun e => ω₁ (g⁻¹ • e.1), fun e => ω₂ (g⁻¹ • e.1))),
          ⟨funext h1, funext h2⟩, ⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun _ => rfl, fun _ => rfl⟩⟩
      · rintro ⟨⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩, ⟨h1, h2⟩, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
        exact ⟨fun e => by rw [ha1 e, hb1 e]; exact congrFun h1 e,
          fun e => by rw [ha2 e, hb2 e]; exact congrFun h2 e⟩
    rw [hunion, measureReal_biUnion_finset]
    · simp only [Q, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
        Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      by_cases h : (fun e => a₁ e || b₁ e) = τ₁ ∧ (fun e => a₂ e || b₂ e) = τ₂
      · rw [ite_eq_left h, ite_eq_left h, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]; rfl
      · simp [h]
    · intro p _ q _ hpq
      change Disjoint _ _
      rw [Set.disjoint_left]
      rintro ⟨ω₁, ω₂⟩ ⟨⟨ha1p, ha2p⟩, ⟨hb1p, hb2p⟩⟩ ⟨⟨ha1q, ha2q⟩, ⟨hb1q, hb2q⟩⟩
      apply hpq
      refine Prod.ext
        (Prod.ext (funext fun e => (ha1p e).symm.trans (ha1q e))
          (funext fun e => (hb1p e).symm.trans (hb1q e)))
        (Prod.ext (funext fun e => (ha2p e).symm.trans (ha2q e))
          (funext fun e => (hb2p e).symm.trans (hb2q e)))
    · intro q _
      exact ((edgeCyl_measurableSet F₁ q.1.1).inter
          ((edgeCyl_measurableSet F₂ q.2.1).preimage (measurable_shift g))).prod
        ((edgeCyl_measurableSet F₁ q.1.2).inter
          ((edgeCyl_measurableSet F₂ q.2.2).preimage (measurable_shift g)))
  simp_rw [hprod_inter]
  change Tendsto _ cofinite (𝓝 (
    (((plusCurrentTraceLaw d hβ : Measure _).prod
      (freeCurrentTraceLaw d hβ : Measure _)).map orConfig).real (edgeCyl F₁ τ₁) *
    (((plusCurrentTraceLaw d hβ : Measure _).prod
      (freeCurrentTraceLaw d hβ : Measure _)).map orConfig).real (edgeCyl F₂ τ₂)))
  rw [map_orConfig_real_edgeCyl, map_orConfig_real_edgeCyl, Finset.sum_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine tendsto_finset_sum_real _ fun a₁ _ => tendsto_finset_sum_real _ fun b₁ _ =>
    tendsto_finset_sum_real _ fun a₂ _ => tendsto_finset_sum_real _ fun b₂ _ => ?_
  by_cases h1 : (fun e => a₁ e || b₁ e) = τ₁ <;> by_cases h2 : (fun e => a₂ e || b₂ e) = τ₂
  · simp only [h1, h2, and_self, ↓reduceIte]
    have hlim := (hmix_plus F₁ F₂ a₁ a₂).mul (hmix_free F₁ F₂ b₁ b₂)
    convert hlim using 2; ring
  · simp only [h1, h2, and_false, ↓reduceIte, mul_zero]; exact tendsto_const_nhds
  · simp only [h1, h2, false_and, ↓reduceIte, zero_mul]; exact tendsto_const_nhds
  · simp only [h1, h2, and_false, ↓reduceIte, zero_mul]; exact tendsto_const_nhds

end TraceMixing

/-! ## G. Insertion tolerance and Burton–Keane uniqueness for `mixedCurrentTraceLaw` -/

section TraceUniqueness

variable {d : ℕ}

/-- Single-edge insertion tolerance on lattice edges for `mixedCurrentTraceLaw d hβ` on all
elementary cylinders. -/
lemma mixedCurrentTraceLaw_singleOpen_edgeCyl (d : ℕ) {β : ℝ} (hβ : 0 < β)
    {e : Sym2 (Site d)} (hlat : e ∈ (hypercubicLattice d).edgeSet)
    (F : Finset (Sym2 (Site d))) (τ : ↥F → Bool) :
    cCur β * (mixedCurrentTraceLaw d hβ : Measure _).real (setOpen e ⁻¹' edgeCyl F τ) ≤
      (mixedCurrentTraceLaw d hβ : Measure _).real (edgeCyl F τ) := by
  classical
  -- First establish the bound for `plusCurrentTraceLaw d hβ` on any measurable cylinder `C`
  have hplus_cyl : ∀ (C : Set (ConfigSpace (Sym2 (Site d)))),
      C ∈ measurableCylinders (fun _ : Sym2 (Site d) => Bool) →
      cCur β * (plusCurrentTraceLaw d hβ : Measure _).real (setOpen e ⁻¹' C) ≤
        (plusCurrentTraceLaw d hβ : Measure _).real C := by
    intro C hC
    obtain ⟨N, hN⟩ := finite_subset_box (sym2Finset e : Set (Site d)) (sym2Finset e).finite_toSet
    have hbox : ∀ n ≥ N, ∀ v ∈ e, v ∈ box d n := fun n hn v hv =>
      box_mono d hn (hN (mem_sym2Finset.mpr hv))
    have hp_lim := (plusCurrentTraceLaw_tendsto_and_formula d hβ).2
    have hC_lim : ∀ (D : Set (ConfigSpace (Sym2 (Site d)))),
        D ∈ measurableCylinders (fun _ : Sym2 (Site d) => Bool) →
        Tendsto (fun n => (plusCurrentTraceMeasure d n hβ : Measure _).real D) atTop
          (𝓝 ((plusCurrentTraceLaw d hβ : Measure _).real D)) := by
      intro D hD
      rw [mem_measurableCylinders] at hD
      obtain ⟨Fd, Sd, _, rfl⟩ := hD
      simp_rw [measureReal_cylinder_eq_sum_edgeCyl]
      refine tendsto_finset_sum_real _ fun τd _ => ?_
      by_cases hτd : τd ∈ Sd
      · simp only [hτd, ↓reduceIte]
        exact hp_lim Fd τd
      · simp only [hτd, ↓reduceIte]
        exact tendsto_const_nhds
    have hpre_cyl : setOpen e ⁻¹' C ∈ measurableCylinders (fun _ : Sym2 (Site d) => Bool) := by
      rw [mem_measurableCylinders] at hC ⊢
      obtain ⟨Fc, Sc, _, rfl⟩ := hC
      refine ⟨insert e Fc, {η | (fun x : ↥Fc =>
          if x.1 = e then true else η ⟨x.1, Finset.mem_insert_of_mem x.2⟩) ∈ Sc},
        MeasurableSet.of_discrete, ?_⟩
      ext ω
      simp only [Set.mem_preimage, cylinder, Set.mem_ofPred_eq]
      have hfun : (fun x : ↥Fc => setOpen e ω x.1) =
          fun x : ↥Fc => if x.1 = e then true else ω x.1 := by
        funext x
        by_cases hx : x.1 = e
        · simp [hx]
        · rw [ite_eq_right hx, setOpen_of_ne hx]
      change (fun x : ↥Fc => setOpen e ω x.1) ∈ Sc ↔
        (fun x : ↥Fc => if x.1 = e then true else ω x.1) ∈ Sc
      rw [hfun]
    refine le_of_tendsto_of_tendsto ((hC_lim _ hpre_cyl).const_mul (cCur β)) (hC_lim C hC) ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact plusCurrentTraceMeasure_singleOpen_bound d n hβ hlat (hbox n hn) C
      (MeasurableSet.of_mem_measurableCylinders hC)
  -- Push through `orConfig`: `setOpen e (orConfig (ω₁, ω₂)) = orConfig (setOpen e ω₁, ω₂)`
  have hcomm : setOpen e ∘ orConfig = orConfig ∘ Prod.map (setOpen e) id := by
    funext ⟨ω₁, ω₂⟩ e'
    simp only [Function.comp_apply, Prod.map_apply, id_eq, orConfig]
    by_cases he' : e' = e
    · subst he'; simp
    · rw [setOpen_of_ne he', setOpen_of_ne he']; rfl
  have hmeas_F : MeasurableSet (edgeCyl F τ) := edgeCyl_measurableSet F τ
  change cCur β * (((plusCurrentTraceLaw d hβ : Measure _).prod
    (freeCurrentTraceLaw d hβ : Measure _)).map orConfig).real (setOpen e ⁻¹' edgeCyl F τ) ≤
    (((plusCurrentTraceLaw d hβ : Measure _).prod
      (freeCurrentTraceLaw d hβ : Measure _)).map orConfig).real (edgeCyl F τ)
  rw [Measure.real, Measure.real,
    Measure.map_apply measurable_orConfig (hmeas_F.preimage (measurable_setOpen e)),
    Measure.map_apply measurable_orConfig hmeas_F]
  have hpre_eq : orConfig ⁻¹' (setOpen e ⁻¹' edgeCyl F τ) =
      Prod.map (setOpen e) id ⁻¹' (orConfig ⁻¹' edgeCyl F τ) := by
    ext p
    simp only [Set.mem_preimage]
    have := congrFun hcomm p
    simpa [Function.comp_apply] using congrArg (· ∈ edgeCyl F τ) this
  rw [hpre_eq]
  -- Expand both sides as finite sums over `τ₂ : ↥F → Bool`
  let S2 (τ₂ : ↥F → Bool) : Set (ConfigSpace (Sym2 (Site d))) :=
    ⋃ τ₁ ∈ (Finset.univ.filter fun τ₁ : ↥F → Bool => (fun x => τ₁ x || τ₂ x) = τ), edgeCyl F τ₁
  have hS2_cyl : ∀ τ₂, S2 τ₂ ∈ measurableCylinders (fun _ : Sym2 (Site d) => Bool) := fun τ₂ => by
    rw [mem_measurableCylinders]
    refine ⟨F, {τ₁ : ↥F → Bool | (fun x => τ₁ x || τ₂ x) = τ}, MeasurableSet.of_discrete, ?_⟩
    ext ω
    simp only [cylinder, Set.mem_preimage, Set.mem_ofPred_eq, S2, Set.mem_iUnion,
      Finset.mem_filter, Finset.mem_univ, true_and, edgeCyl]
    exact ⟨fun ⟨τ₁, hτ, hEq⟩ => by
        funext x; change (ω x.1 || τ₂ x) = τ x; rw [hEq x]; exact congrFun hτ x,
      fun h => ⟨fun x => ω x.1, h, fun _ => rfl⟩⟩
  have hS2_meas : ∀ τ₂, MeasurableSet (S2 τ₂) := fun τ₂ =>
    MeasurableSet.of_mem_measurableCylinders (hS2_cyl τ₂)
  have hdecomp : orConfig ⁻¹' edgeCyl F τ =
      ⋃ τ₂ : ↥F → Bool, (S2 τ₂ ×ˢ edgeCyl F τ₂) := by
    ext ⟨ω₁, ω₂⟩
    simp only [Set.mem_preimage, edgeCyl, orConfig, Set.mem_ofPred_eq, Set.mem_iUnion,
      Set.mem_prod, S2, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨fun x => ω₂ x.1, ⟨fun x => ω₁ x.1, funext h, fun _ => rfl⟩, fun _ => rfl⟩
    · rintro ⟨τ₂, ⟨τ₁, hτ, h1⟩, h2⟩ x
      rw [h1 x, h2 x]; exact congrFun hτ x
  have hdecomp_pre : Prod.map (setOpen e) id ⁻¹' (orConfig ⁻¹' edgeCyl F τ) =
      ⋃ τ₂ : ↥F → Bool, ((setOpen e ⁻¹' S2 τ₂) ×ˢ edgeCyl F τ₂) := by
    rw [hdecomp, Set.preimage_iUnion]
    ext ⟨ω₁, ω₂⟩; simp
  have hdisj : Pairwise fun a b : ↥F → Bool =>
      Disjoint (S2 a ×ˢ edgeCyl F a) (S2 b ×ˢ edgeCyl F b) := fun a b hab =>
    Set.disjoint_left.mpr fun ⟨_, ω₂⟩ ⟨_, ha⟩ ⟨_, hb⟩ =>
      hab (funext fun x => (ha x).symm.trans (hb x))
  have hdisj_pre : Pairwise fun a b : ↥F → Bool =>
      Disjoint ((setOpen e ⁻¹' S2 a) ×ˢ edgeCyl F a) ((setOpen e ⁻¹' S2 b) ×ˢ edgeCyl F b) :=
    fun a b hab => Set.disjoint_left.mpr fun ⟨_, ω₂⟩ ⟨_, ha⟩ ⟨_, hb⟩ =>
      hab (funext fun x => (ha x).symm.trans (hb x))
  change cCur β * ((plusCurrentTraceLaw d hβ : Measure _).prod
    (freeCurrentTraceLaw d hβ : Measure _)).real
      (Prod.map (setOpen e) id ⁻¹' (orConfig ⁻¹' edgeCyl F τ)) ≤
    ((plusCurrentTraceLaw d hβ : Measure _).prod
      (freeCurrentTraceLaw d hβ : Measure _)).real (orConfig ⁻¹' edgeCyl F τ)
  rw [hdecomp_pre, hdecomp,
    measureReal_iUnion_fintype hdisj (fun τ₂ => (hS2_meas τ₂).prod (edgeCyl_measurableSet F τ₂)),
    measureReal_iUnion_fintype hdisj_pre
      (fun τ₂ => ((hS2_meas τ₂).preimage (measurable_setOpen e)).prod (edgeCyl_measurableSet F τ₂)),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun τ₂ _ => ?_
  have hl : ((plusCurrentTraceLaw d hβ : Measure _).prod
      (freeCurrentTraceLaw d hβ : Measure _)).real ((setOpen e ⁻¹' S2 τ₂) ×ˢ edgeCyl F τ₂) =
      (plusCurrentTraceLaw d hβ : Measure _).real (setOpen e ⁻¹' S2 τ₂) *
      (freeCurrentTraceLaw d hβ : Measure _).real (edgeCyl F τ₂) := by
    rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]; rfl
  have hr : ((plusCurrentTraceLaw d hβ : Measure _).prod
      (freeCurrentTraceLaw d hβ : Measure _)).real (S2 τ₂ ×ˢ edgeCyl F τ₂) =
      (plusCurrentTraceLaw d hβ : Measure _).real (S2 τ₂) *
      (freeCurrentTraceLaw d hβ : Measure _).real (edgeCyl F τ₂) := by
    rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]; rfl
  rw [hl, hr, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hplus_cyl (S2 τ₂) (hS2_cyl τ₂)) measureReal_nonneg

/-- Replace non-lattice edges of `ω` by independent fair-coin coordinates `η` without changing
`openSubgraph d ω`. -/
noncomputable def mixNonLattice (d : ℕ)
    (p : ConfigSpace (Sym2 (Site d)) × ConfigSpace (Sym2 (Site d))) :
    ConfigSpace (Sym2 (Site d)) :=
  fun e => if e ∈ (hypercubicLattice d).edgeSet then p.1 e else p.2 e

lemma measurable_mixNonLattice (d : ℕ) : Measurable (mixNonLattice d) := by
  refine Measurable.of_eval fun e => ?_
  by_cases hlat : e ∈ (hypercubicLattice d).edgeSet
  · simp only [mixNonLattice, ite_eq_left hlat]
    exact (measurable_pi_apply e).comp measurable_fst
  · simp only [mixNonLattice, ite_eq_right hlat]
    exact (measurable_pi_apply e).comp measurable_snd

lemma openSubgraph_mixNonLattice (d : ℕ)
    (p : ConfigSpace (Sym2 (Site d)) × ConfigSpace (Sym2 (Site d))) :
    openSubgraph d (mixNonLattice d p) = openSubgraph d p.1 := by
  ext x y
  simp only [openSubgraph]
  constructor
  · rintro ⟨hadj, hopen⟩
    refine ⟨hadj, ?_⟩
    have hmem : s(x, y) ∈ (hypercubicLattice d).edgeSet := hadj
    unfold mixNonLattice at hopen
    rwa [ite_eq_left hmem] at hopen
  · rintro ⟨hadj, hopen⟩
    refine ⟨hadj, ?_⟩
    have hmem : s(x, y) ∈ (hypercubicLattice d).edgeSet := hadj
    unfold mixNonLattice
    rwa [ite_eq_left hmem]

lemma fairBernoulli_real_edgeCyl (d : ℕ) (F : Finset (Sym2 (Site d))) (τ : ↥F → Bool) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) (1 / 2 : ℝ≥0) (by norm_num)).real
      (edgeCyl F τ) = (1 / 2 : ℝ) ^ F.card := by
  have hcyl : edgeCyl F τ = cylinder F ({τ} : Set (↥F → Bool)) := by
    ext ω
    simp only [edgeCyl, cylinder, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => funext h, fun h e => congrFun h e⟩
  rw [hcyl, Measure.real, bernoulliProductMeasure,
    Measure.infinitePi_cylinder _ MeasurableSet.of_discrete,
    Measure.pi_singleton]
  have hterm : ∀ e : ↥F,
      bernoulliMeasure (1 / 2 : ℝ≥0) (by norm_num) {τ e} = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    intro e
    cases τ e
    · rw [bernoulliMeasure_apply_false]
      congr 1; ext; norm_num
    · exact bernoulliMeasure_apply_true _ _
  simp_rw [hterm]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ENNReal.toReal_pow]
  norm_num

/-- **Burton–Keane uniqueness for `mixedCurrentTraceLaw d (Ising.betaC d)` (`d ≥ 3`):**
there is almost surely at most one infinite cluster in the superposed plus/free critical
random-current trace. -/
theorem mixedCurrentTraceLaw_atLeastTwoInfinite_eq_zero_at_betaC (hd : 2 < d) :
    (mixedCurrentTraceLaw d (ising_betaC_pos_of_two_le (by omega : 2 ≤ d)) : Measure _)
      (atLeastTwoInfinite d) = 0 := by
  classical
  have hβ := ising_betaC_pos_of_two_le (by omega : 2 ≤ d)
  set μ : Measure (ConfigSpace (Sym2 (Site d))) :=
    (mixedCurrentTraceLaw d hβ).toMeasure with hμ
  set ber : Measure (ConfigSpace (Sym2 (Site d))) :=
    bernoulliProductMeasure (E := Sym2 (Site d)) (1 / 2 : ℝ≥0) (by norm_num) with hber
  set μ' : Measure (ConfigSpace (Sym2 (Site d))) := (μ.prod ber).map (mixNonLattice d) with hμ'
  have : IsProbabilityMeasure μ' :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_mixNonLattice d).aemeasurable).mpr inferInstance
  -- Elementary cylinder factorization of `μ'`
  have hcyl_factor : ∀ (F : Finset (Sym2 (Site d))) (τ : ↥F → Bool),
      μ'.real (edgeCyl F τ) =
        μ.real (edgeCyl (F.filter fun e => e ∈ (hypercubicLattice d).edgeSet)
          (fun e => τ ⟨e.1, (Finset.mem_filter.mp e.2).1⟩)) *
        (1 / 2 : ℝ) ^ (F.filter fun e => e ∉ (hypercubicLattice d).edgeSet).card := by
    intro F τ
    let Flat := F.filter fun e => e ∈ (hypercubicLattice d).edgeSet
    let Fnon := F.filter fun e => e ∉ (hypercubicLattice d).edgeSet
    let τlat : ↥Flat → Bool := fun e => τ ⟨e.1, (Finset.mem_filter.mp e.2).1⟩
    let τnon : ↥Fnon → Bool := fun e => τ ⟨e.1, (Finset.mem_filter.mp e.2).1⟩
    have hpre : mixNonLattice d ⁻¹' edgeCyl F τ = edgeCyl Flat τlat ×ˢ edgeCyl Fnon τnon := by
      ext ⟨ω, η⟩
      simp only [Set.mem_preimage, Set.mem_prod, edgeCyl, mixNonLattice, Set.mem_ofPred_eq]
      constructor
      · intro h
        refine ⟨fun e => ?_, fun e => ?_⟩
        · have hlat := (Finset.mem_filter.mp e.2).2
          simpa [ite_eq_left hlat] using h ⟨e.1, (Finset.mem_filter.mp e.2).1⟩
        · have hnon := (Finset.mem_filter.mp e.2).2
          simpa [ite_eq_right hnon] using h ⟨e.1, (Finset.mem_filter.mp e.2).1⟩
      · rintro ⟨h1, h2⟩ e
        by_cases hlat : e.1 ∈ (hypercubicLattice d).edgeSet
        · rw [ite_eq_left hlat]; exact h1 ⟨e.1, Finset.mem_filter.mpr ⟨e.2, hlat⟩⟩
        · rw [ite_eq_right hlat]; exact h2 ⟨e.1, Finset.mem_filter.mpr ⟨e.2, hlat⟩⟩
    rw [hμ', Measure.real,
      Measure.map_apply (measurable_mixNonLattice d) (edgeCyl_measurableSet F τ),
      hpre, Measure.prod_prod, ENNReal.toReal_mul]
    change μ.real (edgeCyl Flat τlat) * ber.real (edgeCyl Fnon τnon) = _
    rw [fairBernoulli_real_edgeCyl]
  -- 1. Translation invariance of `μ'`
  have hTI_μ := mixedCurrentTraceLaw_isTranslationInvariant_at_betaC hd
  have hTI' : IsTranslationInvariant (G := Multiplicative (Site d)) μ' := by
    intro g
    refine ⟨measurable_shift g, ?_⟩
    have : IsProbabilityMeasure (μ'.map (shift g)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_shift g).aemeasurable).mpr inferInstance
    refine ext_of_generate_finite
      (measurableCylinders (fun _ : Sym2 (Site d) => Bool))
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_
      (by rw [measure_univ, measure_univ])
    intro C hC
    rw [mem_measurableCylinders] at hC
    obtain ⟨F, S, _, rfl⟩ := hC
    suffices hreal : (μ'.map (shift g)).real (cylinder F S) = μ'.real (cylinder F S) by
      unfold Measure.real at hreal
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
    rw [measureReal_cylinder_eq_sum_edgeCyl (μ'.map (shift g)),
      measureReal_cylinder_eq_sum_edgeCyl μ']
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hτ : τ ∈ S
    · simp only [hτ, ↓reduceIte]
      rw [Measure.real, Measure.map_apply (measurable_shift g) (edgeCyl_measurableSet F τ)]
      change μ'.real (shift g ⁻¹' edgeCyl F τ) = μ'.real (edgeCyl F τ)
      rw [shift_preimage_edgeCyl, hcyl_factor, hcyl_factor]
      have hlat_pre :
          edgeCyl ((F.image (fun e => g⁻¹ • e)).filter fun e => e ∈ (hypercubicLattice d).edgeSet)
            (fun e => τ ⟨g • e.1, by
              obtain ⟨e₀, he₀, hEq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp e.2).1
              rwa [← hEq, smul_inv_smul]⟩) =
          (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹'
            edgeCyl (F.filter fun e => e ∈ (hypercubicLattice d).edgeSet)
              (fun e => τ ⟨e.1, (Finset.mem_filter.mp e.2).1⟩) := by
        ext ω
        simp only [Set.mem_preimage, edgeCyl, Set.mem_ofPred_eq, shift_apply]
        constructor
        · intro h e
          have heI : g⁻¹ • e.1 ∈ F.image (fun e' => g⁻¹ • e') :=
            Finset.mem_image_of_mem _ (Finset.mem_filter.mp e.2).1
          have heL : g⁻¹ • e.1 ∈ (hypercubicLattice d).edgeSet :=
            (smul_mem_hypercubicLattice_edgeSet g⁻¹ e.1).mpr (Finset.mem_filter.mp e.2).2
          have h1 := h ⟨g⁻¹ • e.1, Finset.mem_filter.mpr ⟨heI, heL⟩⟩
          simpa [smul_inv_smul] using h1
        · intro h e
          obtain ⟨e₀, he₀, hEq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp e.2).1
          have hlat0 : e₀ ∈ (hypercubicLattice d).edgeSet :=
            (smul_mem_hypercubicLattice_edgeSet g⁻¹ e₀).mp
              (hEq.symm ▸ (Finset.mem_filter.mp e.2).2)
          have h1 := h ⟨e₀, Finset.mem_filter.mpr ⟨he₀, hlat0⟩⟩
          have hge : g • e.1 = e₀ := by rw [← hEq, smul_inv_smul]
          simpa [hEq, hge] using h1
      have hnon_card :
          ((F.image (fun e => g⁻¹ • e)).filter fun e => e ∉ (hypercubicLattice d).edgeSet).card =
          (F.filter fun e => e ∉ (hypercubicLattice d).edgeSet).card := by
        refine (Finset.card_bij (fun e _ => g⁻¹ • e) ?_ ?_ ?_).symm
        · intro e he
          refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp he).1, ?_⟩
          intro hlat
          exact (Finset.mem_filter.mp he).2 ((smul_mem_hypercubicLattice_edgeSet g⁻¹ e).mp hlat)
        · intro a _ b _ h; exact (MulAction.injective g⁻¹) h
        · intro e he
          obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
          refine ⟨e₀, Finset.mem_filter.mpr ⟨he₀, fun hlat => (Finset.mem_filter.mp he).2
            ((smul_mem_hypercubicLattice_edgeSet g⁻¹ e₀).mpr hlat)⟩, rfl⟩
      rw [hlat_pre, fmc_real_preimage_shift hTI_μ g (edgeCyl_measurableSet _ _), hnon_card]
    · simp [hτ]
  -- 2. Strong mixing on elementary cylinders, hence ergodicity of `μ'`
  have hmix_edge' : ∀ (F₁ F₂ : Finset (Sym2 (Site d))) (τ₁ : ↥F₁ → Bool) (τ₂ : ↥F₂ → Bool),
      Tendsto (fun x : Site d =>
          μ'.real (edgeCyl F₁ τ₁ ∩ (shift (Multiplicative.ofAdd x) :
            ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d))) ⁻¹' edgeCyl F₂ τ₂))
        cofinite (𝓝 (μ'.real (edgeCyl F₁ τ₁) * μ'.real (edgeCyl F₂ τ₂))) := by
    intro F₁ F₂ τ₁ τ₂
    let L₁ := F₁.filter fun e => e ∈ (hypercubicLattice d).edgeSet
    let L₂ := F₂.filter fun e => e ∈ (hypercubicLattice d).edgeSet
    let N₁ := F₁.filter fun e => e ∉ (hypercubicLattice d).edgeSet
    let N₂ := F₂.filter fun e => e ∉ (hypercubicLattice d).edgeSet
    let σ₁ : ↥L₁ → Bool := fun e => τ₁ ⟨e.1, (Finset.mem_filter.mp e.2).1⟩
    let σ₂ : ↥L₂ → Bool := fun e => τ₂ ⟨e.1, (Finset.mem_filter.mp e.2).1⟩
    obtain ⟨M, hM⟩ := finite_subset_box
      ((edgeVertices F₁ ∪ edgeVertices F₂ : Finset (Site d)) : Set (Site d))
      (edgeVertices F₁ ∪ edgeVertices F₂).finite_toSet
    have hfar : ∀ᶠ x : Site d in cofinite, x ∉ box d (2 * M) :=
      Filter.mem_cofinite.mpr (by
        simpa only [Set.compl_ofPred, Classical.not_not, Set.ofPred_mem_eq] using
          box_finite d (2 * M))
    have hlat_mix := mixedCurrentTraceLaw_strongMixing_at_betaC hd
      (edgeCyl_measurableSet L₁ σ₁) (edgeCyl_measurableSet L₂ σ₂)
    have htarget : Tendsto (fun x : Site d =>
        μ.real (edgeCyl L₁ σ₁ ∩ (shift (Multiplicative.ofAdd x) :
            ConfigSpace _ → ConfigSpace _) ⁻¹' edgeCyl L₂ σ₂) *
          ((1 / 2 : ℝ) ^ N₁.card * (1 / 2 : ℝ) ^ N₂.card))
        cofinite (𝓝 (μ'.real (edgeCyl F₁ τ₁) * μ'.real (edgeCyl F₂ τ₂))) := by
      rw [hcyl_factor F₁ τ₁, hcyl_factor F₂ τ₂]
      have h := hlat_mix.mul_const ((1 / 2 : ℝ) ^ N₁.card * (1 / 2 : ℝ) ^ N₂.card)
      convert h using 2; ring
    refine htarget.congr' ?_
    filter_upwards [hfar] with x hx_far
    set g := Multiplicative.ofAdd x
    let F₂' := F₂.image (fun e => g⁻¹ • e)
    have hdisjF : Disjoint F₁ F₂' := by
      rw [Finset.disjoint_left]
      intro e he1 he2'
      obtain ⟨e₂, he2, rfl⟩ := Finset.mem_image.mp he2'
      obtain ⟨⟨v, w⟩, hvw⟩ := (g⁻¹ • e₂).exists_rep
      have hv : v ∈ g⁻¹ • e₂ := hvw ▸ Sym2.mem_mk_left v w
      have hgv : g • v ∈ e₂ := by
        induction e₂ using Sym2.inductionOn with
        | _ a b =>
          rw [smul_sym2_mk, Sym2.mem_iff] at hv
          rw [Sym2.mem_iff]
          rcases hv with rfl | rfl
          · left; exact smul_inv_smul g a
          · right; exact smul_inv_smul g b
      have hv1 : v ∈ box d M := hM (Finset.mem_union_left _ (mem_edgeVertices.mpr ⟨_, he1, hv⟩))
      have hgv2 : g • v ∈ box d M :=
        hM (Finset.mem_union_right _ (mem_edgeVertices.mpr ⟨e₂, he2, hgv⟩))
      apply hx_far; intro i
      have hgv_eq : (g • v) i = x i + v i := StatMech.Percolation.smul_site_apply g v i
      have hxi : x i = (g • v) i - v i := by linarith
      rw [hxi]
      calc ((g • v) i - v i).natAbs ≤ ((g • v) i).natAbs + (v i).natAbs := Int.natAbs_sub_le _ _
        _ ≤ M + M := Nat.add_le_add (hgv2 i) (hv1 i)
        _ = 2 * M := by omega
    let τ₂' : ↥F₂' → Bool := fun e => τ₂ ⟨g • e.1, by
      obtain ⟨e₀, he₀, hEq⟩ := Finset.mem_image.mp e.2
      rwa [← hEq, smul_inv_smul]⟩
    let τ₁₂ : ↥(F₁ ∪ F₂') → Bool := fun e =>
      if h1 : e.1 ∈ F₁ then τ₁ ⟨e.1, h1⟩
      else τ₂' ⟨e.1, (Finset.mem_union.mp e.2).resolve_left h1⟩
    have hinter_eq : edgeCyl F₁ τ₁ ∩ (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' edgeCyl F₂ τ₂ =
        edgeCyl (F₁ ∪ F₂') τ₁₂ := by
      rw [shift_preimage_edgeCyl]
      ext ω
      simp only [Set.mem_inter_iff, edgeCyl, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩ e
        by_cases he1 : e.1 ∈ F₁
        · simp only [τ₁₂, dite_eq_left he1]; exact h1 ⟨e.1, he1⟩
        · have he2 : e.1 ∈ F₂' := (Finset.mem_union.mp e.2).resolve_left he1
          simp only [τ₁₂, dite_eq_right he1]; exact h2 ⟨e.1, he2⟩
      · intro h
        refine ⟨fun e => ?_, fun e => ?_⟩
        · have h1 := h ⟨e.1, Finset.mem_union_left _ e.2⟩
          simpa [τ₁₂, dite_eq_left e.2] using h1
        · have hnot1 : e.1 ∉ F₁ := Finset.disjoint_right.mp hdisjF e.2
          have h2 := h ⟨e.1, Finset.mem_union_right _ e.2⟩
          simpa [τ₁₂, dite_eq_right hnot1] using h2
    rw [hinter_eq, hcyl_factor]
    have hlat_eq : edgeCyl ((F₁ ∪ F₂').filter fun e => e ∈ (hypercubicLattice d).edgeSet)
          (fun e => τ₁₂ ⟨e.1, (Finset.mem_filter.mp e.2).1⟩) =
        edgeCyl L₁ σ₁ ∩ (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' edgeCyl L₂ σ₂ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, edgeCyl, shift_apply, Set.mem_ofPred_eq]
      constructor
      · intro h
        refine ⟨fun e => ?_, fun e => ?_⟩
        · have he1 : e.1 ∈ F₁ := (Finset.mem_filter.mp e.2).1
          have hlat := (Finset.mem_filter.mp e.2).2
          have h1 := h ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ he1, hlat⟩⟩
          simpa [τ₁₂, dite_eq_left he1, σ₁] using h1
        · have he2 : e.1 ∈ F₂ := (Finset.mem_filter.mp e.2).1
          have hlat := (Finset.mem_filter.mp e.2).2
          have he2' : g⁻¹ • e.1 ∈ F₂' := Finset.mem_image_of_mem _ he2
          have hnot1 : g⁻¹ • e.1 ∉ F₁ := Finset.disjoint_right.mp hdisjF he2'
          have hlat' : g⁻¹ • e.1 ∈ (hypercubicLattice d).edgeSet :=
            (smul_mem_hypercubicLattice_edgeSet g⁻¹ e.1).mpr hlat
          have h2 := h ⟨g⁻¹ • e.1, Finset.mem_filter.mpr ⟨Finset.mem_union_right _ he2', hlat'⟩⟩
          simpa [τ₁₂, dite_eq_right hnot1, τ₂', σ₂, smul_inv_smul] using h2
      · rintro ⟨h1, h2⟩ e
        have hlat := (Finset.mem_filter.mp e.2).2
        by_cases he1 : e.1 ∈ F₁
        · simp only [τ₁₂, dite_eq_left he1]
          exact h1 ⟨e.1, Finset.mem_filter.mpr ⟨he1, hlat⟩⟩
        · have he2' : e.1 ∈ F₂' :=
            (Finset.mem_union.mp (Finset.mem_filter.mp e.2).1).resolve_left he1
          simp only [τ₁₂, dite_eq_right he1]
          obtain ⟨e₀, he₀, hEq⟩ := Finset.mem_image.mp he2'
          have hlat0 : e₀ ∈ (hypercubicLattice d).edgeSet :=
            (smul_mem_hypercubicLattice_edgeSet g⁻¹ e₀).mp (hEq.symm ▸ hlat)
          have h2' := h2 ⟨e₀, Finset.mem_filter.mpr ⟨he₀, hlat0⟩⟩
          have hge : g • e.1 = e₀ := by rw [← hEq, smul_inv_smul]
          simpa [τ₂', σ₂, hEq, hge] using h2'
    have hnon_card :
        ((F₁ ∪ F₂').filter fun e => e ∉ (hypercubicLattice d).edgeSet).card =
          N₁.card + N₂.card := by
      rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hdisjF)]
      congr 1
      refine (Finset.card_bij (fun e _ => g⁻¹ • e) ?_ ?_ ?_).symm
      · intro e he
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp he).1, ?_⟩
        intro hlat
        exact (Finset.mem_filter.mp he).2 ((smul_mem_hypercubicLattice_edgeSet g⁻¹ e).mp hlat)
      · intro a _ b _ h; exact (MulAction.injective g⁻¹) h
      · intro e he
        obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
        refine ⟨e₀, Finset.mem_filter.mpr ⟨he₀, fun hlat => (Finset.mem_filter.mp he).2
          ((smul_mem_hypercubicLattice_edgeSet g⁻¹ e₀).mpr hlat)⟩, rfl⟩
    rw [hlat_eq, hnon_card, pow_add]
  have hErg' : IsErgodic (G := Multiplicative (Site d)) μ' := by
    refine fmc_isErgodic_of_selfMixing hTI' fun C hC ε hε => ?_
    have hCmeas := MeasurableSet.of_mem_measurableCylinders hC
    have hlim := strongMixing_measurable_of_edgeCyl μ' hTI' hmix_edge' hCmeas hCmeas
    have hev := (Metric.tendsto_nhds.mp hlim) ε hε
    have : Infinite (Site d) := by
      let i0 : Fin d := ⟨0, by omega⟩
      exact Infinite.of_injective (fun n : ℕ => Pi.single i0 (n : ℤ)) fun a b h => by
        simpa using congrFun h i0
    obtain ⟨x, hx⟩ := (Filter.cofinite_neBot.nonempty_of_mem hev)
    refine ⟨Multiplicative.ofAdd x, ?_⟩
    change Dist.dist (μ'.real (C ∩ shift (Multiplicative.ofAdd x) ⁻¹' C))
      (μ'.real C * μ'.real C) < ε at hx
    rw [Real.dist_eq] at hx
    rw [sq]
    exact hx
  -- 3. Insertion tolerance `HasFiniteEnergyMerge μ'` on ALL `e : Sym2 (Site d)`
  have hFE' : HasFiniteEnergyMerge μ' := by
    let c' : ℝ := min (cCur (Ising.betaC d)) (1 / 2)
    have hc'_pos : 0 < c' := lt_min (cCur_pos hβ) (by norm_num)
    refine hasFiniteEnergyMerge_of_singleOpen μ' fun e => ?_
    refine map_absolutelyContinuous_of_real_preimage_bound μ' (setOpen e)
      (measurable_setOpen e) c' hc'_pos fun A hA => ?_
    refine pattern_bound_of_cylinders μ' (setOpen e) (measurable_setOpen e) c' hc'_pos.le
      (fun C hC => ?_) A hA
    rw [mem_measurableCylinders] at hC
    obtain ⟨F, S, _, rfl⟩ := hC
    -- Reduce to elementary cylinders on `insert e F`
    let F' := insert e F
    let S' : Set (↥F' → Bool) := {τ | (fun x : ↥F => τ ⟨x.1, Finset.mem_insert_of_mem x.2⟩) ∈ S}
    have hCeq : cylinder F S = cylinder (α := fun _ : Sym2 (Site d) => Bool) F' S' := by
      ext ω; simp only [cylinder, Set.mem_preimage, S', Set.mem_ofPred_eq]; rfl
    rw [hCeq]
    have hpre_eq : setOpen e ⁻¹' cylinder (α := fun _ : Sym2 (Site d) => Bool) F' S' =
        ⋃ τ ∈ (Finset.univ.filter fun τ : ↥F' → Bool => τ ∈ S'), setOpen e ⁻¹' edgeCyl F' τ := by
      rw [show cylinder (α := fun _ : Sym2 (Site d) => Bool) F' S' =
            ⋃ τ ∈ (Finset.univ.filter fun τ : ↥F' → Bool => τ ∈ S'),
            edgeCyl F' τ from by
          ext ω
          simp only [cylinder, Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter,
            Finset.mem_univ, true_and, edgeCyl, Set.mem_ofPred_eq]
          exact ⟨fun h => ⟨fun x => ω x.1, h, fun _ => rfl⟩,
            fun ⟨τ, hτ, heq⟩ => by convert hτ; funext x; exact heq x⟩,
        Set.preimage_iUnion]
      ext ω; simp
    rw [hpre_eq, measureReal_biUnion_finset, measureReal_cylinder_eq_sum_edgeCyl,
      Finset.sum_filter, Finset.mul_sum]
    · refine Finset.sum_le_sum fun τ _ => ?_
      by_cases hτ : τ ∈ S'
      · simp only [hτ, ↓reduceIte]
        by_cases hlat : e ∈ (hypercubicLattice d).edgeSet
        · -- Lattice edge: use insertion tolerance of `μ`
          have hcomm : setOpen e ∘ mixNonLattice d = mixNonLattice d ∘ Prod.map (setOpen e) id := by
            funext ⟨ω, η⟩ e'
            simp only [Function.comp_apply, Prod.map_apply, id_eq, mixNonLattice]
            by_cases he' : e' = e
            · subst he'; simp [ite_eq_left hlat]
            · rw [setOpen_of_ne he', setOpen_of_ne he']; rfl
          let Flat := F'.filter fun x => x ∈ (hypercubicLattice d).edgeSet
          let Fnon := F'.filter fun x => x ∉ (hypercubicLattice d).edgeSet
          let τlat : ↥Flat → Bool := fun x => τ ⟨x.1, (Finset.mem_filter.mp x.2).1⟩
          let τnon : ↥Fnon → Bool := fun x => τ ⟨x.1, (Finset.mem_filter.mp x.2).1⟩
          have hpre_prod : mixNonLattice d ⁻¹' (setOpen e ⁻¹' edgeCyl F' τ) =
              (setOpen e ⁻¹' edgeCyl Flat τlat) ×ˢ edgeCyl Fnon τnon := by
            ext ⟨ω, η⟩
            have hc := congrFun hcomm (ω, η)
            simp only [Set.mem_preimage, Set.mem_prod, edgeCyl, Set.mem_ofPred_eq]
            change setOpen e (mixNonLattice d (ω, η)) ∈ edgeCyl F' τ ↔ _
            rw [show setOpen e (mixNonLattice d (ω, η)) = mixNonLattice d (setOpen e ω, η) from hc]
            simp only [edgeCyl, mixNonLattice, Set.mem_ofPred_eq]
            constructor
            · intro h
              refine ⟨fun x => ?_, fun x => ?_⟩
              · have hl := (Finset.mem_filter.mp x.2).2
                simpa [ite_eq_left hl] using h ⟨x.1, (Finset.mem_filter.mp x.2).1⟩
              · have hn := (Finset.mem_filter.mp x.2).2
                simpa [ite_eq_right hn] using h ⟨x.1, (Finset.mem_filter.mp x.2).1⟩
            · rintro ⟨h1, h2⟩ x
              by_cases hl : x.1 ∈ (hypercubicLattice d).edgeSet
              · rw [ite_eq_left hl]; exact h1 ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hl⟩⟩
              · rw [ite_eq_right hl]; exact h2 ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hl⟩⟩
          have hlhs : μ'.real (setOpen e ⁻¹' edgeCyl F' τ) =
              μ.real (setOpen e ⁻¹' edgeCyl Flat τlat) * (1 / 2 : ℝ) ^ Fnon.card := by
            rw [hμ', Measure.real,
              Measure.map_apply (measurable_mixNonLattice d)
                ((edgeCyl_measurableSet F' τ).preimage (measurable_setOpen e)),
              hpre_prod, Measure.prod_prod, ENNReal.toReal_mul]
            change μ.real (setOpen e ⁻¹' edgeCyl Flat τlat) * ber.real (edgeCyl Fnon τnon) = _
            rw [fairBernoulli_real_edgeCyl]
          rw [hlhs, hcyl_factor F' τ, ← mul_assoc]
          have h1 := mixedCurrentTraceLaw_singleOpen_edgeCyl d hβ hlat Flat τlat
          have hc1 : c' ≤ cCur (Ising.betaC d) := min_le_left _ _
          have h2 : c' * μ.real (setOpen e ⁻¹' edgeCyl Flat τlat) ≤ μ.real (edgeCyl Flat τlat) :=
            (mul_le_mul_of_nonneg_right hc1 measureReal_nonneg).trans h1
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
        · -- Non-lattice edge: use fair coin tolerance `1 / 2`
          by_cases hτe : τ ⟨e, Finset.mem_insert_self e F⟩ = false
          · have hempty : setOpen e ⁻¹' edgeCyl F' τ = ∅ := by
              ext ω
              simp only [Set.mem_preimage, edgeCyl, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
                iff_false, not_forall]
              exact ⟨⟨e, Finset.mem_insert_self e F⟩, by simp [hτe]⟩
            rw [hempty, measureReal_empty, mul_zero]; exact measureReal_nonneg
          · have hτe_t : τ ⟨e, Finset.mem_insert_self e F⟩ = true := by
              cases h : τ ⟨e, Finset.mem_insert_self e F⟩
              · exact absurd h hτe
              · rfl
            let F'e := F'.erase e
            let τ'e : ↥F'e → Bool := fun x => τ ⟨x.1, Finset.mem_of_mem_erase x.2⟩
            have hpre_erase : setOpen e ⁻¹' edgeCyl F' τ = edgeCyl F'e τ'e := by
              ext ω
              simp only [Set.mem_preimage, edgeCyl, Set.mem_ofPred_eq]
              constructor
              · intro h x
                have hne : x.1 ≠ e := (Finset.mem_erase.mp x.2).1
                have hx := h ⟨x.1, Finset.mem_of_mem_erase x.2⟩
                rwa [setOpen_of_ne hne] at hx
              · intro h x
                by_cases hx : x.1 = e
                · have hsub : x = ⟨e, Finset.mem_insert_self e F⟩ := Subtype.ext hx
                  rw [hsub, hτe_t]; simp
                · rw [setOpen_of_ne hx]; exact h ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
            rw [hpre_erase, hcyl_factor F'e τ'e, hcyl_factor F' τ]
            have hlat_same :
                edgeCyl (F'e.filter fun x => x ∈ (hypercubicLattice d).edgeSet)
                  (fun x => τ'e ⟨x.1, (Finset.mem_filter.mp x.2).1⟩) =
                edgeCyl (F'.filter fun x => x ∈ (hypercubicLattice d).edgeSet)
                  (fun x => τ ⟨x.1, (Finset.mem_filter.mp x.2).1⟩) := by
              ext ω; simp only [edgeCyl, Set.mem_ofPred_eq]
              constructor
              · intro h x
                have hne : x.1 ≠ e := fun hEq => hlat (hEq ▸ (Finset.mem_filter.mp x.2).2)
                exact h ⟨x.1, Finset.mem_filter.mpr
                  ⟨Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp x.2).1⟩,
                    (Finset.mem_filter.mp x.2).2⟩⟩
              · intro h x
                exact h ⟨x.1, Finset.mem_filter.mpr
                  ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp x.2).1,
                    (Finset.mem_filter.mp x.2).2⟩⟩
            have hnon_card :
                (F'.filter fun x => x ∉ (hypercubicLattice d).edgeSet).card =
                  (F'e.filter fun x => x ∉ (hypercubicLattice d).edgeSet).card + 1 := by
              have hmem_non : e ∈ F'.filter fun x => x ∉ (hypercubicLattice d).edgeSet :=
                Finset.mem_filter.mpr ⟨Finset.mem_insert_self e F, hlat⟩
              have herase : (F'.filter fun x => x ∉ (hypercubicLattice d).edgeSet).erase e =
                  F'e.filter fun x => x ∉ (hypercubicLattice d).edgeSet := by
                ext x; simp only [F'e, Finset.mem_erase, Finset.mem_filter]; tauto
              rw [← herase, Finset.card_erase_add_one hmem_non]
            rw [hlat_same, hnon_card, pow_succ]
            have hc2 : c' ≤ 1 / 2 := min_le_right _ _
            have hnn : 0 ≤ μ.real (edgeCyl (F'.filter fun x => x ∈ (hypercubicLattice d).edgeSet)
                (fun x => τ ⟨x.1, (Finset.mem_filter.mp x.2).1⟩)) *
                (1 / 2 : ℝ) ^ (F'e.filter fun x => x ∉ (hypercubicLattice d).edgeSet).card := by
              positivity
            nlinarith
      · simp [hτ]
    · intro a _ b _ hab
      change Disjoint _ _
      exact Set.disjoint_left.mpr fun ω ha hb =>
        hab (funext fun x => (ha x).symm.trans (hb x))
    · intro τ _
      exact (edgeCyl_measurableSet F' τ).preimage (measurable_setOpen e)
  -- 4. Apply insertion-only Burton–Keane to `μ'` and transfer back to `μ`
  have hnull' : μ' (atLeastTwoInfinite d) = 0 :=
    burton_keane_of_ergodic_merge (by omega : 1 ≤ d) μ' hErg' hFE'
  have hpre_atLeast : mixNonLattice d ⁻¹' atLeastTwoInfinite d =
      atLeastTwoInfinite d ×ˢ Set.univ := by
    ext ⟨ω, η⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, atLeastTwoInfinite,
      Set.mem_ofPred_eq, numInfiniteClusters]
    have hsub : openSubgraph d (mixNonLattice d (ω, η)) = openSubgraph d ω :=
      openSubgraph_mixNonLattice d (ω, η)
    have hcl : ∀ x : Site d, cluster d (mixNonLattice d (ω, η)) x = cluster d ω x := fun x => by
      ext y; change (openSubgraph d (mixNonLattice d (ω, η))).Reachable x y ↔
        (openSubgraph d ω).Reachable x y
      rw [hsub]
    have hset : infiniteClusters d (mixNonLattice d (ω, η)) = infiniteClusters d ω := by
      ext C; simp [infiniteClusters, hcl]
    rw [hset]
  have hmeas_at2 : MeasurableSet (atLeastTwoInfinite d) := by
    have hpre : atLeastTwoInfinite d = numInfiniteClusters d ⁻¹' Set.Ici (2 : ℕ∞) := rfl
    rw [hpre]
    exact (measurable_numInfiniteClusters (d := d)) (Set.to_countable _).measurableSet
  rw [hμ', Measure.map_apply (measurable_mixNonLattice d) hmeas_at2,
    hpre_atLeast, Measure.prod_prod, measure_univ, mul_one] at hnull'
  exact hnull'

end TraceUniqueness

end Criticality
end Ising
end StatMech

