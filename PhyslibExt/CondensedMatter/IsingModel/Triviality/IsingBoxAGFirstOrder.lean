/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingBoxAizenmanGrahamProof
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.UrsellSwitching
public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.HighTempSimon

/-!
# The First-Order Term of the Box Aizenman–Graham Inequality

On a finite ferromagnetic graph, the random-current expansion of `∂_β χ` through the cluster `C`
of the source `o` (Aizenman–Fernández 1986, proof of Theorem 5.6 at `h = 0`) reads

`χ' = Z⁻² ∑_x ∑_k ∑_{l ~ k} R(o, k, l, x)`,
`R(o, k, l, x) = ∑_{S ∋ x, l} ⟨σ_lσ_x⟩_{J|S} Z^{ok, ∅}[C(o)ᶜ = S]`,

where `S` ranges over the possible sets of vertices not connected to `o` in `n₁ + n₂`, and
`J|S` keeps only the couplings inside `S`. The Lieb–Simon bound then gives

`χ' ≥ agcBoxGauss - T_Λ - III_Λ`,
`III_Λ = tanh β ∑_x ∑_u ∑_{v ~ u} ∑_k ∑_{l ~ k} ⟨σ_vσ_k⟩ Z⁻² Q(o, u, k, l, x)`,
`Q(o, u, k, l, x) = ∑_{S ∌ k, S ∋ x, l} ⟨σ_lσ_x⟩_{J|S} Z^{ou, ∅}[C(o)ᶜ = S]`.

## Main results

- `agf_cov_eq` : the cluster identity `Z²(⟨σ_oσ_xσ_kσ_l⟩ - ⟨σ_oσ_x⟩⟨σ_kσ_l⟩) = R(o,k,l,x) + R(o,l,k,x)`
  (switching lemma and conditioning on the cluster of `o`).
- `agf_lieb_unit` : Lieb's inequality for `x ∈ S`,
  `⟨σ_xσ_v⟩ ≤ 1[v ∈ S]⟨σ_xσ_v⟩_{J|S} + tanh β ∑_{k ∉ S, l ∈ S, l ~ k} ⟨σ_lσ_x⟩_{J|S}⟨σ_vσ_k⟩`,
  via a pendant vertex and the Simon–Lieb bound.
- `agf_agtR_ge` : the per-site lower bound on `R`.
- `agf_hasDerivAt` : `HasDerivAt (isrBoxSusc d n) (agfBoxR d n β) β` on the free box.
- `agf_firstOrder` : `agcBoxGauss d n β - bagBoxT d n β - agfBoxIII d n β ≤ agfBoxR d n β`
  for `0 ≤ β`.

## References

- M. Aizenman and R. Fernández, *On the critical behavior of the magnetization in
  high-dimensional Ising models*, J. Stat. Phys. 44 (1986), 393–454, §5.2.
-/

@[expose] public section

open Finset SimpleGraph BigOperators
open scoped symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Ising StatMech.Ising.Criticality
open StatMech.Sharpness StatMech.Sharpness.FluxEdgeCopy StatMech.Sharpness.RandomCurrent

section FirstOrderGeneral

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- `R(o, k, l, x) = ∑_{S ∋ x, l} ⟨σ_lσ_x⟩_{J|S} Z^{ok, ∅}[C(o)ᶜ = S]` (unnormalised). -/
noncomputable def agtR (β : ℝ) (J : Sym2 V → ℝ) (o k l x : V) : ℝ :=
  ∑ S ∈ univ.filter (fun S : Finset V => x ∈ S ∧ l ∈ S),
    expectationJ G β (couplingIn J S) (pairSrc l x) *
      doubleCurrentEventSum G β J (pairSrc o k) ∅ (fun m => notConnComp G m o = S)

open Classical in
/-- `Q(o, u, k, l, x) = ∑_{S ∌ k, S ∋ x, l} ⟨σ_lσ_x⟩_{J|S} Z^{ou, ∅}[C(o)ᶜ = S]`
(unnormalised). -/
noncomputable def agtQ (β : ℝ) (J : Sym2 V → ℝ) (o u k l x : V) : ℝ :=
  ∑ S ∈ univ.filter (fun S : Finset V => k ∉ S ∧ x ∈ S ∧ l ∈ S),
    expectationJ G β (couplingIn J S) (pairSrc l x) *
      doubleCurrentEventSum G β J (pairSrc o u) ∅ (fun m => notConnComp G m o = S)


/-! ### A. Gated sums, parity, and the cluster factorization -/


lemma agf_dce_eq_gated (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V)
    (P : Current V → Prop) [DecidablePred P] :
    doubleCurrentEventSum G β J A B P = gatedSourcePairSum G β J A B P := by
  unfold doubleCurrentEventSum gatedSourcePairSum
  refine tsum_congr fun pq => ?_
  rw [ofEdgeFun_add]

lemma agf_dce_congr (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V)
    (P Q : Current V → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ m, P m ↔ Q m) :
    doubleCurrentEventSum G β J A B P = doubleCurrentEventSum G β J A B Q := by
  unfold doubleCurrentEventSum
  refine tsum_congr fun pq => ?_
  simp only [h]

lemma agf_dce_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A B : Finset V)
    (P : Current V → Prop) [DecidablePred P] :
    0 ≤ doubleCurrentEventSum G β J A B P := by
  unfold doubleCurrentEventSum
  refine tsum_nonneg fun pq => ?_
  refine mul_nonneg (mul_nonneg ?_ ?_) (by split_ifs <;> norm_num)
  · split_ifs
    · exact weight_nonneg_of_ferro G hβ hJ _
    · exact le_rfl
  · split_ifs
    · exact weight_nonneg_of_ferro G hβ hJ _
    · exact le_rfl

/-- Splitting a gated sum along an event. -/
lemma agf_dce_split (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V)
    (P Q : Current V → Prop) [DecidablePred P] [DecidablePred Q] :
    doubleCurrentEventSum G β J A B P =
      doubleCurrentEventSum G β J A B (fun m => P m ∧ Q m) +
        doubleCurrentEventSum G β J A B (fun m => P m ∧ ¬ Q m) := by
  unfold doubleCurrentEventSum
  rw [← (summable_doubleCurrentEvent G β J A B (fun m => P m ∧ Q m)).tsum_add
    (summable_doubleCurrentEvent G β J A B (fun m => P m ∧ ¬ Q m))]
  refine tsum_congr fun pq => ?_
  by_cases hP : P (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) <;>
    by_cases hQ : Q (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) <;>
    simp [hP, hQ]

/-- The event `C(o)ᶜ = S` is empty when `o ∈ S`. -/
lemma agf_dce_nc_eq_zero_of_mem (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) {o : V}
    {S : Finset V} (ho : o ∈ S) :
    doubleCurrentEventSum G β J A B (fun m => notConnComp G m o = S) = 0 := by
  unfold doubleCurrentEventSum
  refine (tsum_congr fun pq => ?_).trans tsum_zero
  have hne : notConnComp G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) o ≠ S := by
    intro h
    have := (mem_notConnComp G).mp (h ▸ ho)
    exact this (SimpleGraph.Reachable.refl o)
  simp [hne]

/-- With sources `{o, k}` the source `k` is connected to `o`, so `k ∉ C(o)ᶜ`. -/
lemma agf_dce_pair_eq_zero_of_mem (β : ℝ) (J : Sym2 V → ℝ) {o k : V} {S : Finset V}
    (hk : k ∈ S) :
    doubleCurrentEventSum G β J (pairSrc o k) ∅ (fun m => notConnComp G m o = S) = 0 := by
  unfold doubleCurrentEventSum
  refine (tsum_congr fun pq => ?_).trans tsum_zero
  by_cases hsrc : Sharpness.sources G (ofEdgeFun G pq.1) = pairSrc o k
  · have hconn := currentConnected_of_sources_pairSrc G pq.1 pq.2 hsrc
    have hne : notConnComp G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) o ≠ S := by
      intro h
      exact (mem_notConnComp G).mp (h ▸ hk) hconn
    simp [hne]
  · simp [hsrc]


/-- Flipping every spin. -/
def agfFlip (s : ConfigSpace V) : ConfigSpace V := fun v => !s v

omit [Fintype V] [DecidableEq V] in
lemma agf_spin_flip (s : ConfigSpace V) (x : V) : spin (agfFlip s) x = - spin s x := by
  unfold agfFlip spin; cases h : s x <;> simp [h]

omit [Fintype V] [DecidableEq V] in
lemma agf_bond_flip (s : ConfigSpace V) (e : Sym2 V) : bond (agfFlip s) e = bond s e := by
  induction e using Sym2.ind with
  | _ x y => simp only [bond_mk, agf_spin_flip]; ring

omit [Fintype V] in
lemma agf_spinProd_flip (A : Finset V) (s : ConfigSpace V) :
    spinProd A (agfFlip s) = (-1) ^ A.card * spinProd A s := by
  unfold spinProd
  simp_rw [agf_spin_flip]
  rw [Finset.prod_neg]

/-- Odd correlations vanish at zero field. -/
lemma agf_expectationJ_odd (β : ℝ) (J : Sym2 V → ℝ) (A : Finset V) (hA : Odd A.card) :
    expectationJ G β J A = 0 := by
  unfold expectationJ
  have hflip : Function.Involutive (agfFlip (V := V)) := fun s => by
    funext v; simp [agfFlip]
  set N := ∑ s : ConfigSpace V, spinProd A s * boltzmannJ G β J s
  have hN : N = -N := by
    have h1 : N = ∑ s : ConfigSpace V, spinProd A (agfFlip s) * boltzmannJ G β J (agfFlip s) :=
      (Fintype.sum_equiv hflip.toPerm _ _ (fun _ => rfl)).symm
    have hb : ∀ s, boltzmannJ G β J (agfFlip s) = boltzmannJ G β J s := fun s => by
      unfold boltzmannJ; simp_rw [agf_bond_flip]
    have h2 : ∑ s : ConfigSpace V, spinProd A (agfFlip s) * boltzmannJ G β J (agfFlip s) = -N := by
      simp_rw [hb, agf_spinProd_flip, hA.neg_one_pow, neg_one_mul, neg_mul,
        Finset.sum_neg_distrib]
      rfl
    linarith
  have : N = 0 := by linarith
  rw [this, zero_div]

/-- `{x} ∆ pairSrc k l` has odd cardinality when `k ≠ l`. -/
lemma agf_odd_card_single_pair (x k l : V) (hkl : k ≠ l) :
    Odd (({x} : Finset V) ∆ pairSrc k l).card := by
  rw [pairSrc_of_ne hkl]
  by_cases hxk : x = k
  · subst hxk
    have : ({x} : Finset V) ∆ {x, l} = {l} := by
      ext z; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]; aesop
    rw [this]; simp
  · by_cases hxl : x = l
    · subst hxl
      have : ({x} : Finset V) ∆ {k, x} = {k} := by
        ext z; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]; aesop
      rw [this]; simp
    · have : ({x} : Finset V) ∆ {k, l} = {x, k, l} := by
        ext z; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]; aesop
      rw [this, Finset.card_insert_of_notMem (by simp [hxk, hxl]),
        Finset.card_insert_of_notMem (by simp [hkl]), Finset.card_singleton]
      decide

/-- **Cluster factorization with split sources.** If `o ∉ S`, `A ⊆ S` and `B ⊆ Sᶜ`, then
`Z^{A ∆ B, ∅}[C(o)ᶜ = S] = ⟨σ_A⟩_{J|S} Z^{B, ∅}[C(o)ᶜ = S]`. -/
lemma agf_dce_factor (β : ℝ) (J : Sym2 V → ℝ) {o : V} {S : Finset V} (ho : o ∉ S)
    {A B : Finset V} (hA : A ⊆ S) (hB : B ⊆ Sᶜ) :
    doubleCurrentEventSum G β J (A ∆ B) ∅ (fun m => notConnComp G m o = S) =
      expectationJ G β (couplingIn J S) A *
        doubleCurrentEventSum G β J B ∅ (fun m => notConnComp G m o = S) := by
  classical
  have H1 : ∀ m, notConnComp G m o = S → NoCrossing G m S :=
    fun m hm => noCrossing_of_event G m S o ho hm
  have H2 : ∀ m m' : Current V,
      (∀ i ∈ G.edgeFinset, ¬ edgeInside S i → m i = m' i) →
        (notConnComp G m o = S ↔ notConnComp G m' o = S) :=
    fun m m' hagree => ⟨fun hm => notConnComp_congr G m m' S o ho hm hagree,
      fun hm' => notConnComp_congr G m' m S o ho hm' (fun i hi hni => (hagree i hi hni).symm)⟩
  have hE : (∅ : Finset V) = ∅ ∆ ∅ := by simp
  rw [agf_dce_eq_gated, agf_dce_eq_gated, hE,
    gatedSourcePairSum_factor G β J S _ H1 H2 A B ∅ ∅ hA hB (empty_subset _) (empty_subset _)]
  have h2 := gatedSourcePairSum_factor G β J S _ H1 H2 ∅ B ∅ ∅ (empty_subset _) hB
    (empty_subset _) (empty_subset _)
  rw [show (∅ : Finset V) ∆ B = B from bot_symmDiff B] at h2
  rw [h2, current_representation]
  have hZ : currentSum G β (couplingIn J S) ∅ ≠ 0 :=
    (currentSum_empty_pos G β (couplingIn J S)).ne'
  field_simp

omit [Fintype V] in
lemma agf_symmDiff_subset {s t S : Finset V} (hs : s ⊆ S) (ht : t ⊆ S) : s ∆ t ⊆ S :=
  (symmDiff_le_sup (a := s) (b := t)).trans (sup_le hs ht)

omit [Fintype V] in
lemma agf_pairSrc_subset {a b : V} {S : Finset V} (ha : a ∈ S) (hb : b ∈ S) :
    pairSrc a b ⊆ S :=
  agf_symmDiff_subset (singleton_subset_iff.mpr ha) (singleton_subset_iff.mpr hb)

open Classical in
/-- Decomposition of `Z^{A, ∅}[o ↮ x]` by the set `S = C(o)ᶜ`. -/
lemma agf_dce_disconn_eq_sum (β : ℝ) (J : Sym2 V → ℝ) (A : Finset V) (o x : V) :
    doubleCurrentEventSum G β J A ∅ (fun m => ¬ CurrentConnected G m o x) =
      ∑ S ∈ univ.filter (fun S : Finset V => x ∈ S),
        doubleCurrentEventSum G β J A ∅ (fun m => notConnComp G m o = S) := by
  classical
  unfold doubleCurrentEventSum
  rw [← Summable.tsum_finsetSum (fun S _ =>
    summable_doubleCurrentEvent G β J A ∅ (fun m => notConnComp G m o = S))]
  refine tsum_congr fun pq => ?_
  rw [← Finset.mul_sum]
  congr 1
  set m : Current V := fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e
  by_cases hx : CurrentConnected G m o x
  · rw [if_neg (not_not.mpr hx)]
    refine (Finset.sum_eq_zero fun S hS => ?_).symm
    rw [Finset.mem_filter] at hS
    have hne : notConnComp G m o ≠ S := fun h =>
      (mem_notConnComp G).mp (h ▸ hS.2) hx
    simp [hne]
  · rw [if_pos hx]
    have hmem : notConnComp G m o ∈ univ.filter (fun S : Finset V => x ∈ S) := by
      rw [Finset.mem_filter]; exact ⟨mem_univ _, (mem_notConnComp G).mpr hx⟩
    rw [Finset.sum_eq_single (notConnComp G m o)]
    · simp
    · intro S _ hne; simp [Ne.symm hne]
    · intro h; exact absurd hmem h

omit [Fintype V] in
/-- The quadruple source set, rearranged for the cluster factorization. -/
lemma agf_quad_eq (o x k l : V) :
    quadSrc o x k l = pairSrc l x ∆ pairSrc o k := by
  unfold quadSrc pairSrc
  ext z
  simp only [Finset.mem_symmDiff, Finset.mem_singleton]
  tauto

omit [Fintype V] in
lemma agf_quad_eq_odd (o x k l : V) :
    quadSrc o x k l = (({x} : Finset V) ∆ pairSrc k l) ∆ {o} := by
  unfold quadSrc pairSrc
  ext z
  simp only [Finset.mem_symmDiff, Finset.mem_singleton]
  tauto

omit [Fintype V] in
lemma agf_quad_eq_odd' (o x k l : V) :
    quadSrc o x k l = ({x} : Finset V) ∆ (({o} : Finset V) ∆ pairSrc k l) := by
  unfold quadSrc pairSrc
  ext z
  simp only [Finset.mem_symmDiff, Finset.mem_singleton]
  tauto

/-- **R2 for one cluster set.** For `x ∈ S` and `k ≠ l`, the gated quadruple-source sum
splits according to which of `k, l` lies in the cluster of `o`. -/
lemma agf_dce_quad_cluster (β : ℝ) (J : Sym2 V → ℝ) (o x k l : V) (hkl : k ≠ l)
    {S : Finset V} (hx : x ∈ S) :
    doubleCurrentEventSum G β J (quadSrc o x k l) ∅ (fun m => notConnComp G m o = S) =
      (if l ∈ S then expectationJ G β (couplingIn J S) (pairSrc l x) *
          doubleCurrentEventSum G β J (pairSrc o k) ∅ (fun m => notConnComp G m o = S)
        else 0) +
      (if k ∈ S then expectationJ G β (couplingIn J S) (pairSrc k x) *
          doubleCurrentEventSum G β J (pairSrc o l) ∅ (fun m => notConnComp G m o = S)
        else 0) := by
  classical
  by_cases ho : o ∈ S
  · simp [agf_dce_nc_eq_zero_of_mem G β J _ _ ho]
  have hoc : ({o} : Finset V) ⊆ Sᶜ := singleton_subset_iff.mpr (mem_compl.mpr ho)
  by_cases hk : k ∈ S <;> by_cases hl : l ∈ S
  · -- both in `S`: the inside source set is odd
    rw [if_pos hl, if_pos hk, agf_dce_pair_eq_zero_of_mem G β J hk,
      agf_dce_pair_eq_zero_of_mem G β J hl, agf_quad_eq_odd,
      agf_dce_factor G β J ho (agf_symmDiff_subset (singleton_subset_iff.mpr hx)
        (agf_pairSrc_subset hk hl)) hoc,
      agf_expectationJ_odd G β _ _ (agf_odd_card_single_pair x k l hkl)]
    ring
  · -- `k ∈ S`, `l ∉ S`
    rw [if_neg hl, if_pos hk, quadSrc, pairSrc_comm k l, ← quadSrc, agf_quad_eq,
      agf_dce_factor G β J ho (B := pairSrc o l) (agf_pairSrc_subset hk hx)
        (agf_symmDiff_subset hoc (singleton_subset_iff.mpr (mem_compl.mpr hl)))]
    ring
  · -- `k ∉ S`, `l ∈ S`
    rw [if_pos hl, if_neg hk, agf_quad_eq,
      agf_dce_factor G β J ho (B := pairSrc o k) (agf_pairSrc_subset hl hx)
        (agf_symmDiff_subset hoc (singleton_subset_iff.mpr (mem_compl.mpr hk)))]
    ring
  · -- both outside `S`: the inside source set is `{x}`
    rw [if_neg hl, if_neg hk, agf_quad_eq_odd',
      agf_dce_factor G β J ho (B := ({o} : Finset V) ∆ pairSrc k l)
        (singleton_subset_iff.mpr hx)
        (agf_symmDiff_subset hoc (agf_symmDiff_subset
          (singleton_subset_iff.mpr (mem_compl.mpr hk))
          (singleton_subset_iff.mpr (mem_compl.mpr hl)))),
      agf_expectationJ_odd G β _ _ (by simp)]
    ring

lemma agf_agtR_eq_sum (β : ℝ) (J : Sym2 V → ℝ) (o k l x : V) :
    agtR G β J o k l x =
      ∑ S ∈ univ.filter (fun S : Finset V => x ∈ S),
        if l ∈ S then expectationJ G β (couplingIn J S) (pairSrc l x) *
          doubleCurrentEventSum G β J (pairSrc o k) ∅ (fun m => notConnComp G m o = S)
        else 0 := by
  classical
  unfold agtR
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hx : x ∈ S <;> by_cases hl : l ∈ S <;> simp [hx, hl]

/-- **R1 + R2 (exact).** For `k ≠ l`,
`Z² (⟨σ_oσ_xσ_kσ_l⟩ - ⟨σ_oσ_x⟩⟨σ_kσ_l⟩) = R(o, k, l, x) + R(o, l, k, x)`. -/
theorem agf_cov_eq (β : ℝ) (J : Sym2 V → ℝ) (o x k l : V) (hkl : k ≠ l) :
    currentSum G β J ∅ ^ 2 *
        (expectationJ G β J (quadSrc o x k l) - twoPt G β J o x * twoPt G β J k l) =
      agtR G β J o k l x + agtR G β J o l k x := by
  classical
  set Q := quadSrc o x k l with hQdef
  have hZ : currentSum G β J ∅ ≠ 0 := (currentSum_empty_pos G β J).ne'
  have h1 : currentSum G β J ∅ ^ 2 * expectationJ G β J Q =
      doubleCurrentEventSum G β J Q ∅ (fun _ => True) := by
    have : doubleCurrentEventSum G β J Q ∅ (fun _ => True) = sourcePairSum G β J Q ∅ := by
      unfold doubleCurrentEventSum sourcePairSum
      simp
    rw [this, sourcePairSum_eq_mul, current_representation]
    field_simp
  have h2 : currentSum G β J ∅ ^ 2 * (twoPt G β J o x * twoPt G β J k l) =
      doubleCurrentEventSum G β J Q ∅ (fun m => CurrentConnected G m o x) := by
    have : doubleCurrentEventSum G β J Q ∅ (fun m => CurrentConnected G m o x) =
        sourcePairConnSum G β J Q ∅ o x := by
      unfold doubleCurrentEventSum sourcePairConnSum
      refine tsum_congr fun pq => ?_
      rw [ofEdgeFun_add]
    have hQ : Q ∆ pairSrc o x = pairSrc k l := by
      rw [hQdef, quadSrc, symmDiff_comm, ← symmDiff_assoc, symmDiff_self, bot_symmDiff]
    rw [this, sourcePairConnSum_pairSrc_eq_mul_currentSum, hQ]
    unfold twoPt
    rw [current_representation, current_representation]
    field_simp
  have h3 : doubleCurrentEventSum G β J Q ∅ (fun _ => True) =
      doubleCurrentEventSum G β J Q ∅ (fun m => CurrentConnected G m o x) +
        doubleCurrentEventSum G β J Q ∅ (fun m => ¬ CurrentConnected G m o x) := by
    rw [agf_dce_split G β J Q ∅ (fun _ => True) (fun m => CurrentConnected G m o x)]
    congr 1
    · exact agf_dce_congr G β J Q ∅ _ _ (fun m => by simp)
    · exact agf_dce_congr G β J Q ∅ _ _ (fun m => by simp)
  have hcov : currentSum G β J ∅ ^ 2 *
        (expectationJ G β J Q - twoPt G β J o x * twoPt G β J k l) =
      doubleCurrentEventSum G β J Q ∅ (fun m => ¬ CurrentConnected G m o x) := by
    rw [mul_sub, h1, h2, h3]; ring
  rw [hcov, agf_dce_disconn_eq_sum, agf_agtR_eq_sum, agf_agtR_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.mem_filter] at hS
  exact agf_dce_quad_cluster G β J o x k l hkl hS.2


end FirstOrderGeneral

section PendantVertex

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)

/-! ### B. A pendant vertex -/

/-- Adjacency of `G` with one pendant vertex `none` attached to `v`. -/
def agfPlusAdj : Option V → Option V → Prop
  | some a, some b => G.Adj a b
  | some a, none => a = v
  | none, some b => b = v
  | none, none => False

/-- `G` with one pendant vertex `none` attached to `v`. -/
def agfPlusGraph : SimpleGraph (Option V) where
  Adj := agfPlusAdj G v
  symm := ⟨fun a b h => by
    cases a <;> cases b <;> simp_all [agfPlusAdj, G.adj_comm]⟩
  loopless := ⟨fun a h => by
    cases a <;> simp_all [agfPlusAdj]⟩

instance agfPlusGraph_decAdj : DecidableRel (agfPlusGraph G v).Adj := fun a b =>
  match a, b with
  | some a, some b => decidable_of_iff (G.Adj a b) Iff.rfl
  | some a, none => decidable_of_iff (a = v) Iff.rfl
  | none, some b => decidable_of_iff (b = v) Iff.rfl
  | none, none => isFalse id

/-- Couplings on the graph with the pendant vertex: `J` on the edges of `G`, `K` on the
pendant edge. -/
def agfPlusC (J : Sym2 V → ℝ) (K : ℝ) : Option V → Option V → ℝ
  | some a, some b => J s(a, b)
  | some a, none => if a = v then K else 0
  | none, some b => if b = v then K else 0
  | none, none => 0

lemma agfPlusC_comm (J : Sym2 V → ℝ) (K : ℝ) (a b : Option V) :
    agfPlusC v J K a b = agfPlusC v J K b a := by
  cases a <;> cases b <;> simp [agfPlusC, Sym2.eq_swap]

/-- The pendant coupling as a function on `Sym2 (Option V)`. -/
def agfPlusCoupling (J : Sym2 V → ℝ) (K : ℝ) : Sym2 (Option V) → ℝ :=
  Sym2.lift ⟨agfPlusC v J K, agfPlusC_comm v J K⟩

lemma agfPlusCoupling_some (J : Sym2 V → ℝ) (K : ℝ) (e : Sym2 V) :
    agfPlusCoupling v J K (e.map some) = J e := by
  induction e using Sym2.ind with
  | _ a b => simp [agfPlusCoupling, agfPlusC]

lemma agfPlusCoupling_pendant (J : Sym2 V → ℝ) (K : ℝ) :
    agfPlusCoupling v J K s(some v, none) = K := by
  simp [agfPlusCoupling, agfPlusC]

/-- Edges of the pendant graph: the edges of `G`, mapped, and the pendant edge. -/
lemma agf_plus_sum_edgeFinset (f : Sym2 (Option V) → ℝ) :
    ∑ e ∈ (agfPlusGraph G v).edgeFinset, f e =
      ∑ e ∈ G.edgeFinset, f (e.map some) + f s(some v, none) := by
  classical
  have hinj : Function.Injective (Sym2.map (some : V → Option V)) :=
    Sym2.map.injective (Option.some_injective V)
  set E1 := G.edgeFinset.map ⟨Sym2.map some, hinj⟩
  have hnot : s(some v, none) ∉ E1 := by
    intro h
    obtain ⟨e, _, he⟩ := Finset.mem_map.mp h
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.eq_iff] at he
      rcases he with ⟨_, h⟩ | ⟨h, _⟩ <;> exact Option.some_ne_none _ h
  have hE : (agfPlusGraph G v).edgeFinset = Finset.cons s(some v, none) E1 hnot := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [Finset.mem_cons, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      constructor
      · intro h
        cases a with
        | none =>
          cases b with
          | none => exact absurd h id
          | some b =>
            left; change b = v at h; subst h; exact Sym2.eq_swap
        | some a =>
          cases b with
          | none => left; change a = v at h; subst h; rfl
          | some b =>
            right
            refine Finset.mem_map.mpr ⟨s(a, b), ?_, by simp⟩
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact h
      · rintro (h | h)
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (rfl : v = v)
          · exact (rfl : v = v)
        · obtain ⟨e, he, hee⟩ := Finset.mem_map.mp h
          induction e using Sym2.ind with
          | _ c d =>
            simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.eq_iff] at hee
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
            rcases hee with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he
            · exact he.symm
  rw [hE, Finset.sum_cons, Finset.sum_map, add_comm]
  rfl

/-- Configurations on `Option V`: the pendant spin and the spins on `V`. -/
abbrev agfCfg (b : Bool) (s : ConfigSpace V) : ConfigSpace (Option V) :=
  (Equiv.piOptionEquivProd (β := fun _ => Bool)).symm (b, s)

/-- `±1` from a Boolean. -/
def agfSgn (b : Bool) : ℝ := if b then 1 else -1

omit [Fintype V] [DecidableEq V] in
lemma agf_spin_cfg_some (b : Bool) (s : ConfigSpace V) (w : V) :
    spin (agfCfg b s) (some w) = spin s w := rfl

omit [Fintype V] [DecidableEq V] in
lemma agf_spin_cfg_none (b : Bool) (s : ConfigSpace V) :
    spin (agfCfg b s) none = agfSgn b := rfl

omit [Fintype V] [DecidableEq V] in
lemma agf_bond_cfg_map (b : Bool) (s : ConfigSpace V) (e : Sym2 V) :
    bond (agfCfg b s) (e.map some) = bond s e := by
  induction e using Sym2.ind with
  | _ x y => rfl

lemma agf_sum_cfg (F : ConfigSpace (Option V) → ℝ) :
    ∑ s : ConfigSpace (Option V), F s = ∑ b : Bool, ∑ s : ConfigSpace V, F (agfCfg b s) := by
  rw [← Fintype.sum_prod_type' (fun b s => F (agfCfg b s))]
  exact (Equiv.sum_comp (Equiv.piOptionEquivProd (β := fun _ => Bool)).symm F).symm

lemma agf_boltzmann_cfg (β : ℝ) (J : Sym2 V → ℝ) (K : ℝ) (b : Bool) (s : ConfigSpace V) :
    boltzmannJ (agfPlusGraph G v) β (agfPlusCoupling v J K) (agfCfg b s) =
      boltzmannJ G β J s * Real.exp (β * K * (spin s v * agfSgn b)) := by
  unfold boltzmannJ
  rw [agf_plus_sum_edgeFinset, ← Real.exp_add]
  congr 1
  simp only [agfPlusCoupling_some, agfPlusCoupling_pendant, agf_bond_cfg_map, bond_mk,
    agf_spin_cfg_some, agf_spin_cfg_none]
  ring

omit [Fintype V] [DecidableEq V] in
lemma agf_spin_sq_cases (s : ConfigSpace V) (w : V) : spin s w = 1 ∨ spin s w = -1 := by
  unfold spin; by_cases h : s w <;> simp [h]

omit [Fintype V] [DecidableEq V] in
/-- Summing out the pendant spin. -/
lemma agf_sum_pendant (c : ℝ) (s : ConfigSpace V) :
    ∑ b : Bool, Real.exp (c * (spin s v * agfSgn b)) = 2 * Real.cosh c := by
  rw [Fintype.sum_bool, Real.cosh_eq]
  simp only [agfSgn, ite_true, Bool.false_eq_true, ite_false]
  rcases agf_spin_sq_cases s v with h | h <;> rw [h] <;> ring_nf

omit [Fintype V] [DecidableEq V] in
lemma agf_sum_pendant_spin (c : ℝ) (s : ConfigSpace V) :
    ∑ b : Bool, agfSgn b * Real.exp (c * (spin s v * agfSgn b)) =
      spin s v * (2 * Real.sinh c) := by
  rw [Fintype.sum_bool, Real.sinh_eq]
  simp only [agfSgn, ite_true, Bool.false_eq_true, ite_false]
  rcases agf_spin_sq_cases s v with h | h <;> rw [h] <;> ring_nf

/-- The embedding `V ↪ Option V`. -/
def agfSome : V ↪ Option V := ⟨some, Option.some_injective V⟩

omit [Fintype V] in
lemma agf_spinProd_cfg_map (A : Finset V) (b : Bool) (s : ConfigSpace V) :
    spinProd (A.map agfSome) (agfCfg b s) = spinProd A s := by
  unfold spinProd
  rw [Finset.prod_map]
  rfl

omit [Fintype V] in
lemma agf_spinProd_cfg_insert (A : Finset V) (b : Bool) (s : ConfigSpace V) :
    spinProd (insert none (A.map agfSome)) (agfCfg b s) = agfSgn b * spinProd A s := by
  unfold spinProd
  rw [Finset.prod_insert (by simp [agfSome]), Finset.prod_map]
  rfl

lemma agf_numer_map (β : ℝ) (J : Sym2 V → ℝ) (K : ℝ) (A : Finset V) :
    ∑ s : ConfigSpace (Option V),
        spinProd (A.map agfSome) s * boltzmannJ (agfPlusGraph G v) β (agfPlusCoupling v J K) s =
      2 * Real.cosh (β * K) * ∑ s : ConfigSpace V, spinProd A s * boltzmannJ G β J s := by
  rw [agf_sum_cfg, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp_rw [agf_spinProd_cfg_map, agf_boltzmann_cfg]
  rw [← agf_sum_pendant v (β * K) s, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

lemma agf_numer_insert (β : ℝ) (J : Sym2 V → ℝ) (K : ℝ) (A : Finset V) :
    ∑ s : ConfigSpace (Option V),
        spinProd (insert none (A.map agfSome)) s *
          boltzmannJ (agfPlusGraph G v) β (agfPlusCoupling v J K) s =
      2 * Real.sinh (β * K) *
        ∑ s : ConfigSpace V, spinProd A s * spin s v * boltzmannJ G β J s := by
  rw [agf_sum_cfg, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp_rw [agf_spinProd_cfg_insert, agf_boltzmann_cfg]
  have h := agf_sum_pendant_spin v (β * K) s
  calc ∑ b : Bool, agfSgn b * spinProd A s *
        (boltzmannJ G β J s * Real.exp (β * K * (spin s v * agfSgn b)))
      = spinProd A s * boltzmannJ G β J s *
          ∑ b : Bool, agfSgn b * Real.exp (β * K * (spin s v * agfSgn b)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; ring
    _ = _ := by rw [h]; ring

/-- **Pendant vertex, inner correlations:** `⟨σ_A⟩` is unchanged by a pendant vertex. -/
lemma agf_plus_expectation_map (β : ℝ) (J : Sym2 V → ℝ) (K : ℝ) (A : Finset V) :
    expectationJ (agfPlusGraph G v) β (agfPlusCoupling v J K) (A.map agfSome) =
      expectationJ G β J A := by
  unfold expectationJ partitionJ
  have hZ := agf_numer_map G v β J K ∅
  simp only [Finset.map_empty, spinProd_empty, one_mul] at hZ
  rw [agf_numer_map, hZ]
  have hc : 0 < Real.cosh (β * K) := Real.cosh_pos _
  field_simp

/-- **Pendant vertex, outer correlations:**
`⟨σ_A σ_∗⟩ = tanh(βK) ⟨σ_A σ_v⟩` for the pendant vertex `∗` attached to `v` with coupling `K`. -/
lemma agf_plus_expectation_insert (β : ℝ) (J : Sym2 V → ℝ) (K : ℝ) (A : Finset V) :
    expectationJ (agfPlusGraph G v) β (agfPlusCoupling v J K) (insert none (A.map agfSome)) =
      Real.tanh (β * K) * expectationJ G β J (A ∆ {v}) := by
  unfold expectationJ partitionJ
  have hZ := agf_numer_map G v β J K ∅
  simp only [Finset.map_empty, spinProd_empty, one_mul] at hZ
  rw [agf_numer_insert, hZ, Real.tanh_eq_sinh_div_cosh]
  have hsp : ∀ s : ConfigSpace V, spinProd A s * spin s v = spinProd (A ∆ {v}) s := by
    intro s
    rw [spinProd_symmDiff]
    simp [spinProd]
  simp_rw [hsp]
  have hc : 0 < Real.cosh (β * K) := Real.cosh_pos _
  field_simp


end PendantVertex

section FirstOrderBox

/-- The box sum `Z⁻² ∑_x ∑_k ∑_{l ~ k} R(0, k, l, x)` on the free box `Λ_n` (unit couplings).
It equals `χ_{Λ_n}'(β)`. -/
noncomputable def agfBoxR (d n : ℕ) (β : ℝ) : ℝ :=
  (∑ x : {v // v ∈ Ising.boxFinset d n}, ∑ k : {v // v ∈ Ising.boxFinset d n},
      ∑ l ∈ (graphS d (Ising.boxFinset d n)).neighborFinset k,
        agtR (graphS d (Ising.boxFinset d n)) β (unitEdgeCoupling (graphS d (Ising.boxFinset d n)))
          (isrOrigin d n) k l x) /
    currentSum (graphS d (Ising.boxFinset d n)) β
      (unitEdgeCoupling (graphS d (Ising.boxFinset d n))) ∅ ^ 2

/-- The third term `III_Λ = tanh β ∑_x ∑_u ∑_{v ~ u} ∑_k ∑_{l ~ k} ⟨σ_vσ_k⟩ Z⁻² Q(0, u, k, l, x)`
on the free box `Λ_n` (unit couplings). -/
noncomputable def agfBoxIII (d n : ℕ) (β : ℝ) : ℝ :=
  Real.tanh β *
    (∑ x : {v // v ∈ Ising.boxFinset d n}, ∑ u : {v // v ∈ Ising.boxFinset d n},
        ∑ v ∈ (graphS d (Ising.boxFinset d n)).neighborFinset u,
          ∑ k : {v // v ∈ Ising.boxFinset d n},
            ∑ l ∈ (graphS d (Ising.boxFinset d n)).neighborFinset k,
              twoPt (graphS d (Ising.boxFinset d n)) β
                  (unitEdgeCoupling (graphS d (Ising.boxFinset d n))) v k *
                agtQ (graphS d (Ising.boxFinset d n)) β
                  (unitEdgeCoupling (graphS d (Ising.boxFinset d n))) (isrOrigin d n) u k l x) /
    currentSum (graphS d (Ising.boxFinset d n)) β
      (unitEdgeCoupling (graphS d (Ising.boxFinset d n))) ∅ ^ 2

end FirstOrderBox

section FirstOrderBound

variable {V : Type*} [Fintype V] [DecidableEq V]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma agf_couplingIn_plus (v : V) (J : Sym2 V → ℝ) (K : ℝ) (S : Finset V) :
    couplingIn (agfPlusCoupling v J K) (S.map agfSome) = agfPlusCoupling v (couplingIn J S) 0 := by
  funext e
  induction e using Sym2.ind with
  | _ a b =>
    unfold couplingIn edgeInside
    cases a <;> cases b <;> simp [agfPlusCoupling, agfPlusC, agfSome, Sym2.mem_iff]

lemma agf_twoPt_eq_twoPointJ (β : ℝ) (J : Sym2 V → ℝ) (a b : V) :
    twoPt G β J a b = twoPointJ G β J a b := rfl

omit [Fintype V] in
lemma agf_sourcePair_some (a b : V) :
    sourcePair (some a) (some b) = (sourcePair a b).map agfSome := by
  ext z
  cases z <;> simp [sourcePair, agfSome, Finset.mem_symmDiff]

omit [Fintype V] in
lemma agf_sourcePair_none (a : V) :
    sourcePair (some a) (none : Option V) = insert none (({a} : Finset V).map agfSome) := by
  ext z
  cases z <;> simp [sourcePair, agfSome, Finset.mem_symmDiff]

lemma agf_expectationJ_beta_zero (J J' : Sym2 V → ℝ) (A : Finset V) :
    expectationJ G 0 J A = expectationJ G 0 J' A := by
  unfold expectationJ partitionJ boltzmannJ
  simp

/-- **Lieb's improvement of Simon's inequality** (both endpoints inside `S`):
`⟨σ_xσ_v⟩ ≤ ⟨σ_xσ_v⟩_{J|S} + ∑_{a ∈ S} ∑_{b ∉ S} tanh(βJ_{ab}) ⟨σ_xσ_a⟩_{J|S} ⟨σ_bσ_v⟩`.
Proof: Simon–Lieb on `G` with a pendant vertex attached to `v`. -/
theorem agf_lieb_inside {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (S : Finset V) {x v : V} (hx : x ∈ S) (hv : v ∈ S) :
    twoPt G β J x v ≤ twoPt G β (couplingIn J S) x v +
      ∑ a ∈ S, ∑ b ∈ (Finset.univ \ S),
        Real.tanh (β * J s(a, b)) * twoPt G β (couplingIn J S) x a * twoPt G β J b v := by
  classical
  rcases hβ.eq_or_lt with rfl | hβpos
  · rw [agf_twoPt_eq_twoPointJ, agf_twoPt_eq_twoPointJ, twoPointJ,
      agf_expectationJ_beta_zero G J (couplingIn J S)]
    simp
    exact le_rfl
  set Gp := agfPlusGraph G v
  set Jp := agfPlusCoupling v J 1
  have hJp : ∀ e, 0 ≤ Jp e := by
    intro e
    induction e using Sym2.ind with
    | _ a b => cases a <;> cases b <;> simp [Jp, agfPlusCoupling, agfPlusC] <;>
        first | exact hJ _ | (split_ifs <;> norm_num)
  have hxS : some x ∈ S.map agfSome := Finset.mem_map_of_mem _ hx
  have hnS : (none : Option V) ∉ S.map agfSome := by simp [agfSome]
  have hSL := twoPointJ_simon_finite Gp β Jp hβpos.le hJp (S.map agfSome) (some x) none hxS hnS
  clear hβ
  -- the left side
  have hL : twoPointJ Gp β Jp (some x) none = Real.tanh β * twoPt G β J x v := by
    unfold twoPointJ
    rw [agf_sourcePair_none, agf_plus_expectation_insert, mul_one]
    rfl
  -- inner correlations
  have hin : ∀ a : V, twoPointJ Gp β (couplingIn Jp (S.map agfSome)) (some x) (agfSome a) =
      twoPt G β (couplingIn J S) x a := by
    intro a
    unfold twoPointJ
    change expectationJ Gp β _ (sourcePair (some x) (some a)) = _
    rw [agf_couplingIn_plus, agf_sourcePair_some, agf_plus_expectation_map]
    rfl
  have hout : ∀ b : V, twoPointJ Gp β Jp (agfSome b) none = Real.tanh β * twoPt G β J b v := by
    intro b
    unfold twoPointJ
    change expectationJ Gp β Jp (sourcePair (some b) none) = _
    rw [agf_sourcePair_none, agf_plus_expectation_insert, mul_one]
    rfl
  have hcompl : (Finset.univ \ S.map agfSome) =
      insert none ((Finset.univ \ S).map agfSome) := by
    ext z
    cases z <;> simp [agfSome]
  have hnone : (none : Option V) ∉ (Finset.univ \ S).map agfSome := by simp [agfSome]
  rw [hL, hcompl, Finset.sum_map] at hSL
  simp_rw [Finset.sum_insert hnone, Finset.sum_map] at hSL
  simp only [twoPointJ_self, hin, hout] at hSL
  have hJpn : ∀ a : V, Jp s(agfSome a, none) = if a = v then 1 else 0 := by
    intro a; simp [Jp, agfPlusCoupling, agfPlusC, agfSome]
  have hJps : ∀ a b : V, Jp s(agfSome a, agfSome b) = J s(a, b) := by
    intro a b; simp [Jp, agfPlusCoupling, agfPlusC, agfSome]
  simp only [hJpn, hJps, mul_one] at hSL
  rw [Finset.sum_add_distrib] at hSL
  have h1 : ∑ a ∈ S, Real.tanh (β * if a = v then 1 else 0) * twoPt G β (couplingIn J S) x a =
      Real.tanh β * twoPt G β (couplingIn J S) x v := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro a _ hav; simp [hav]
    · intro h; exact absurd hv h
  have h2 : ∑ a ∈ S, ∑ b ∈ univ \ S, Real.tanh (β * J s(a, b)) *
        twoPt G β (couplingIn J S) x a * (Real.tanh β * twoPt G β J b v) =
      Real.tanh β * ∑ a ∈ S, ∑ b ∈ univ \ S,
        Real.tanh (β * J s(a, b)) * twoPt G β (couplingIn J S) x a * twoPt G β J b v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [h1, h2, ← mul_add] at hSL
  have ht : 0 < Real.tanh β := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hβpos) (Real.cosh_pos _)
  exact le_of_mul_le_mul_left hSL ht

/-- **Lieb–Simon bound with the cluster indicator.** For `x ∈ S` and every `v`:
`⟨σ_xσ_v⟩ ≤ 1_{v ∈ S} ⟨σ_xσ_v⟩_{J|S} + ∑_{a ∈ S} ∑_{b ∉ S} tanh(βJ_{ab}) ⟨σ_xσ_a⟩_{J|S} ⟨σ_bσ_v⟩`. -/
theorem agf_lieb {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (S : Finset V) {x : V} (v : V) (hx : x ∈ S) :
    twoPt G β J x v ≤ (if v ∈ S then twoPt G β (couplingIn J S) x v else 0) +
      ∑ a ∈ S, ∑ b ∈ (Finset.univ \ S),
        Real.tanh (β * J s(a, b)) * twoPt G β (couplingIn J S) x a * twoPt G β J b v := by
  by_cases hv : v ∈ S
  · rw [if_pos hv]; exact agf_lieb_inside G hβ hJ S hx hv
  · rw [if_neg hv, zero_add]
    exact twoPointJ_simon_finite G β J hβ hJ S x v hx hv

/-- The Lieb–Simon bound for unit couplings, written over ordered neighbour pairs `(k, l)`
with `k ∉ S`, `l ∈ S`. -/
theorem agf_lieb_unit {β : ℝ} (hβ : 0 ≤ β) (S : Finset V) {x : V} (v : V) (hx : x ∈ S) :
    twoPt G β (unitEdgeCoupling G) x v ≤
      (if v ∈ S then twoPt G β (couplingIn (unitEdgeCoupling G) S) x v else 0) +
        Real.tanh β * ∑ k : V, ∑ l ∈ G.neighborFinset k,
          if k ∉ S ∧ l ∈ S then
            twoPt G β (couplingIn (unitEdgeCoupling G) S) l x * twoPt G β (unitEdgeCoupling G) v k
          else 0 := by
  classical
  refine (agf_lieb G hβ (unitEdgeCoupling_nonneg G) S v hx).trans (le_of_eq ?_)
  congr 1
  have hmem : ∀ g : V → ℝ, ∑ a ∈ S, g a = ∑ a : V, if a ∈ S then g a else 0 := fun g => by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hcomp : ∀ g : V → ℝ, ∑ b ∈ univ \ S, g b = ∑ b : V, if b ∉ S then g b else 0 := fun g => by
    rw [← Finset.sum_filter]; congr 1; ext b; simp
  have hnbr : ∀ (k : V) (g : V → ℝ),
      ∑ l ∈ G.neighborFinset k, g l = ∑ l : V, if G.Adj k l then g l else 0 := fun k g => by
    rw [← Finset.sum_filter]; congr 1; ext l; simp
  rw [hmem]
  simp_rw [hcomp, hnbr, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ S
  · rw [if_pos ha]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b ∈ S
    · simp [hb]
    · by_cases hab : G.Adj b a
      · have hu : unitEdgeCoupling G s(a, b) = 1 := by
          simp [unitEdgeCoupling, hab.symm]
        simp only [hb, not_false_eq_true, if_true, hu, mul_one, hab, ha, and_self]
        rw [show twoPt G β (couplingIn (unitEdgeCoupling G) S) x a =
            twoPt G β (couplingIn (unitEdgeCoupling G) S) a x by
              unfold twoPt; rw [pairSrc_comm],
          show twoPt G β (unitEdgeCoupling G) b v = twoPt G β (unitEdgeCoupling G) v b by
              unfold twoPt; rw [pairSrc_comm]]
        ring
      · have hu : unitEdgeCoupling G s(a, b) = 0 := by
          have hab' : ¬ G.Adj a b := fun h => hab h.symm
          simp [unitEdgeCoupling, hab']
        simp [hb, hu, hab]
  · rw [if_neg ha]
    refine (Finset.sum_eq_zero fun b _ => ?_).symm
    simp [ha]

lemma agf_twoPt_comm (β : ℝ) (J : Sym2 V → ℝ) (a b : V) : twoPt G β J a b = twoPt G β J b a := by
  unfold twoPt; rw [pairSrc_comm]

lemma agf_agtQ_eq_sum (β : ℝ) (J : Sym2 V → ℝ) (o u k l x : V) :
    agtQ G β J o u k l x =
      ∑ S ∈ univ.filter (fun S : Finset V => x ∈ S),
        if k ∉ S ∧ l ∈ S then expectationJ G β (couplingIn J S) (pairSrc l x) *
          doubleCurrentEventSum G β J (pairSrc o u) ∅ (fun m => notConnComp G m o = S)
        else 0 := by
  classical
  unfold agtQ
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hx : x ∈ S <;> by_cases hk : k ∈ S <;> by_cases hl : l ∈ S <;> simp [hx, hk, hl]

open Classical in
/-- `Z^{B, ∅}[o ↮ x] = Z(B) Z(∅) - Z(B ∆ {o, x}) Z({o, x})`. -/
lemma agf_dce_disconn_pair (β : ℝ) (J : Sym2 V → ℝ) (B : Finset V) (o x : V) :
    doubleCurrentEventSum G β J B ∅ (fun m => ¬ CurrentConnected G m o x) =
      currentSum G β J B * currentSum G β J ∅ -
        currentSum G β J (B ∆ pairSrc o x) * currentSum G β J (pairSrc o x) := by
  classical
  have h1 : doubleCurrentEventSum G β J B ∅ (fun _ => True) =
      currentSum G β J B * currentSum G β J ∅ := by
    rw [← sourcePairSum_eq_mul]
    unfold doubleCurrentEventSum sourcePairSum
    simp
  have h2 : doubleCurrentEventSum G β J B ∅ (fun m => CurrentConnected G m o x) =
      currentSum G β J (B ∆ pairSrc o x) * currentSum G β J (pairSrc o x) := by
    rw [← sourcePairConnSum_pairSrc_eq_mul_currentSum]
    unfold doubleCurrentEventSum sourcePairConnSum
    refine tsum_congr fun pq => ?_
    rw [ofEdgeFun_add]
  have h3 := agf_dce_split G β J B ∅ (fun _ => True) (fun m => CurrentConnected G m o x)
  rw [agf_dce_congr G β J B ∅ (fun m => True ∧ CurrentConnected G m o x)
      (fun m => CurrentConnected G m o x) (fun m => by simp),
    agf_dce_congr G β J B ∅ (fun m => True ∧ ¬ CurrentConnected G m o x)
      (fun m => ¬ CurrentConnected G m o x) (fun m => by simp), h1, h2] at h3
  linarith

/-- **The first-order lower bound for one ordered pair** (unit couplings):
`Z² ⟨σ_vσ_x⟩ (⟨σ_oσ_u⟩ - ⟨σ_oσ_x⟩⟨σ_xσ_u⟩) - tanh β ∑_k ∑_{l ~ k} ⟨σ_vσ_k⟩ Q(o, u, k, l, x)
≤ R(o, u, v, x)`. -/
theorem agf_agtR_ge {β : ℝ} (hβ : 0 ≤ β) (o u v x : V) :
    currentSum G β (unitEdgeCoupling G) ∅ ^ 2 * twoPt G β (unitEdgeCoupling G) v x *
        (twoPt G β (unitEdgeCoupling G) o u -
          twoPt G β (unitEdgeCoupling G) o x * twoPt G β (unitEdgeCoupling G) x u) -
      Real.tanh β * ∑ k : V, ∑ l ∈ G.neighborFinset k,
        twoPt G β (unitEdgeCoupling G) v k * agtQ G β (unitEdgeCoupling G) o u k l x ≤
      agtR G β (unitEdgeCoupling G) o u v x := by
  classical
  set J := unitEdgeCoupling G
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e := fun e _ => unitEdgeCoupling_nonneg G e
  set F := univ.filter (fun S : Finset V => x ∈ S)
  set D : Finset V → ℝ := fun S =>
    doubleCurrentEventSum G β J (pairSrc o u) ∅ (fun m => notConnComp G m o = S)
  set L : Finset V → ℝ := fun S => Real.tanh β * ∑ k : V, ∑ l ∈ G.neighborFinset k,
    if k ∉ S ∧ l ∈ S then twoPt G β (couplingIn J S) l x * twoPt G β J v k else 0
  have hD : ∀ S, 0 ≤ D S := fun S => agf_dce_nonneg G hβ hJ _ _ _
  -- the sum of the cluster weights
  have hsumD : ∑ S ∈ F, D S = currentSum G β J ∅ ^ 2 *
      (twoPt G β J o u - twoPt G β J o x * twoPt G β J x u) := by
    have := agf_dce_disconn_eq_sum G β J (pairSrc o u) o x
    simp only [D, F]
    rw [← this, agf_dce_disconn_pair G β J (pairSrc o u) o x]
    have hsd : pairSrc o u ∆ pairSrc o x = pairSrc x u := by
      unfold pairSrc; ext z; simp only [Finset.mem_symmDiff, Finset.mem_singleton]; tauto
    rw [hsd]
    unfold twoPt
    rw [current_representation, current_representation, current_representation]
    have hZ : currentSum G β J ∅ ≠ 0 := (currentSum_empty_pos G β J).ne'
    field_simp
  -- the Lieb–Simon terms
  have hsumL : ∑ S ∈ F, L S * D S = Real.tanh β * ∑ k : V, ∑ l ∈ G.neighborFinset k,
      twoPt G β J v k * agtQ G β J o u k l x := by
    simp only [L]
    simp_rw [agf_agtQ_eq_sum, mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> simp only [D, J, twoPt] <;> ring
  -- termwise bound
  have hterm : ∀ S ∈ F, (twoPt G β J x v - L S) * D S ≤
      (if v ∈ S then expectationJ G β (couplingIn J S) (pairSrc v x) * D S else 0) := by
    intro S hS
    have hxS : x ∈ S := (Finset.mem_filter.mp hS).2
    have hl := agf_lieb_unit G hβ S v hxS
    have hle : twoPt G β J x v - L S ≤ if v ∈ S then twoPt G β (couplingIn J S) x v else 0 := by
      simp only [L]; linarith
    calc (twoPt G β J x v - L S) * D S
        ≤ (if v ∈ S then twoPt G β (couplingIn J S) x v else 0) * D S :=
          mul_le_mul_of_nonneg_right hle (hD S)
      _ = _ := by
          split_ifs
          · rw [agf_twoPt_comm]; rfl
          · simp
  rw [agf_agtR_eq_sum]
  calc _ = ∑ S ∈ F, (twoPt G β J x v - L S) * D S := by
        rw [← hsumL]
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumD, agf_twoPt_comm G β J x v]
        ring
    _ ≤ _ := Finset.sum_le_sum hterm

lemma agf_sum_edgeFinset_sym
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : V → V → ℝ) :
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => h u v + h v u, fun u v => by ring⟩ e =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, h u v := by
  classical
  let S_ord : Finset (V × V) := Finset.univ.filter fun p => G.Adj p.1 p.2
  have hord : ∑ u : V, ∑ v ∈ G.neighborFinset u, h u v = ∑ p ∈ S_ord, h p.1 p.2 := by
    rw [Finset.sum_filter]
    calc ∑ u : V, ∑ v ∈ G.neighborFinset u, h u v
        = ∑ u : V, ∑ v : V, if G.Adj u v then h u v else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_filter]
            congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
      _ = ∑ p : V × V, if G.Adj p.1 p.2 then h p.1 p.2 else 0 :=
            (Fintype.sum_prod_type (fun p : V × V => if G.Adj p.1 p.2 then h p.1 p.2 else 0)).symm
  have hswap : ∑ p ∈ S_ord, h p.2 p.1 = ∑ p ∈ S_ord, h p.1 p.2 :=
    Finset.sum_bij (fun p _ => p.swap)
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.symm⟩)
      (fun _ _ _ _ heq => Prod.swap_injective heq)
      (fun p hp => ⟨p.swap, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.symm⟩, Prod.swap_swap p⟩)
      (fun _ _ => rfl)
  have hfib : ∑ e ∈ G.edgeFinset,
        ∑ p ∈ S_ord.filter (fun p => s(p.1, p.2) = e), (h p.1 p.2 + h p.2 p.1) =
      ∑ p ∈ S_ord, (h p.1 p.2 + h p.2 p.1) :=
    Finset.sum_fiberwise_of_maps_to (s := S_ord) (t := G.edgeFinset)
      (g := fun p : V × V => s(p.1, p.2))
      (fun p hp => G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr (Finset.mem_filter.mp hp).2))
      (fun p : V × V => h p.1 p.2 + h p.2 p.1)
  have hfib2 : ∀ e ∈ G.edgeFinset,
      ∑ p ∈ S_ord.filter (fun p => s(p.1, p.2) = e), (h p.1 p.2 + h p.2 p.1) =
        2 * Sym2.lift ⟨fun u v => h u v + h v u, fun u v => by ring⟩ e := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)
      have hset : S_ord.filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a', b'⟩
        simp only [S_ord, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        constructor
        · rintro ⟨_, hpair⟩; exact hpair
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩
      have hpne : (u, v) ≠ (v, u) := fun heq => huv.ne (congrArg Prod.fst heq)
      rw [hset, Finset.sum_pair hpne, Sym2.lift_mk]
      ring
  have h2 : 2 * ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v => h u v + h v u, fun u v => by ring⟩ e =
      2 * ∑ u : V, ∑ v ∈ G.neighborFinset u, h u v := by
    rw [hord, Finset.mul_sum]
    calc ∑ e ∈ G.edgeFinset, 2 * Sym2.lift ⟨fun u v => h u v + h v u, fun u v => by ring⟩ e
        = ∑ e ∈ G.edgeFinset,
            ∑ p ∈ S_ord.filter (fun p => s(p.1, p.2) = e), (h p.1 p.2 + h p.2 p.1) :=
          Finset.sum_congr rfl fun e he => (hfib2 e he).symm
      _ = ∑ p ∈ S_ord, (h p.1 p.2 + h p.2 p.1) := hfib
      _ = ∑ p ∈ S_ord, h p.1 p.2 + ∑ p ∈ S_ord, h p.2 p.1 := Finset.sum_add_distrib
      _ = 2 * ∑ p ∈ S_ord, h p.1 p.2 := by rw [hswap]; ring
  linarith

lemma agf_twoPt_unit_eq (β : ℝ) (p q : V) :
    twoPt G β (unitEdgeCoupling G) p q = isingExpectation G β 0 (fun s => spin s p * spin s q) := by
  rw [isingExpectation_eq_expectationObsJ_unitEdge]
  unfold twoPt expectationJ expectationObsJ
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [spinProd_pairSrc]

/-- **`χ'` through the cluster of the source** (unit couplings, any finite graph):
`d/dβ ∑_x ⟨σ_oσ_x⟩ = Z⁻² ∑_x ∑_k ∑_{l ~ k} R(o, k, l, x)`. -/
theorem agf_hasDerivAt_general (β : ℝ) (o : V) :
    HasDerivAt (fun b => ∑ x : V, isingExpectation G b 0 (fun s => spin s o * spin s x))
      ((∑ x : V, ∑ k : V, ∑ l ∈ G.neighborFinset k,
          agtR G β (unitEdgeCoupling G) o k l x) /
        currentSum G β (unitEdgeCoupling G) ∅ ^ 2) β := by
  let f : V → ConfigSpace V → ℝ := fun x s => spin s o * spin s x
  let dterm : V → ℝ := fun x =>
    isingExpectation G β 0 (fun s => f x s * negHam G 0 s) -
      isingExpectation G β 0 (f x) * isingExpectation G β 0 (negHam G 0)
  have hderiv : HasDerivAt
      (fun b => ∑ x : V, isingExpectation G b 0 (f x)) (∑ x : V, dterm x) β := by
    have h1 := HasDerivAt.sum (u := (Finset.univ : Finset V))
      (fun x _ => hasDerivAt_expectation_beta G β 0 (f x))
    rw [Finset.sum_fn] at h1
    exact h1
  convert hderiv using 1
  have hneg : ∀ s : ConfigSpace V, negHam G 0 s = ∑ e ∈ G.edgeFinset, bond s e := by
    intro s; unfold negHam; ring
  have hdterm_eq : ∀ x : V, dterm x =
      ∑ e ∈ G.edgeFinset,
        (isingExpectation G β 0 (fun s => f x s * bond s e) -
          isingExpectation G β 0 (f x) * isingExpectation G β 0 (fun s => bond s e)) := by
    intro x
    have h1 : isingExpectation G β 0 (fun s => f x s * negHam G 0 s) =
        ∑ e ∈ G.edgeFinset, isingExpectation G β 0 (fun s => f x s * bond s e) := by
      unfold isingExpectation
      simp_rw [hneg, Finset.mul_sum]
      rw [Finset.sum_comm]
    have h2 : isingExpectation G β 0 (negHam G 0) =
        ∑ e ∈ G.edgeFinset, isingExpectation G β 0 (fun s => bond s e) := by
      unfold isingExpectation
      simp_rw [hneg, Finset.mul_sum]
      rw [Finset.sum_comm]
    dsimp [dterm]
    rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  set Z := currentSum G β (unitEdgeCoupling G) ∅
  have hZ : Z ≠ 0 := (currentSum_empty_pos G β _).ne'
  set h : V → V → V → ℝ := fun x k l => agtR G β (unitEdgeCoupling G) o k l x / Z ^ 2
  have hedge : ∀ (x : V) (e : Sym2 V), e ∈ G.edgeFinset →
      isingExpectation G β 0 (fun s => f x s * bond s e) -
        isingExpectation G β 0 (f x) * isingExpectation G β 0 (fun s => bond s e) =
      Sym2.lift ⟨fun k l => h x k l + h x l k, fun k l => by ring⟩ e := by
    intro x e he
    induction e using Sym2.ind with
    | _ k l =>
      have hkl : k ≠ l := (G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)).ne
      simp only [Sym2.lift_mk]
      have h4 : expectationJ G β (unitEdgeCoupling G) (quadSrc o x k l) =
          isingExpectation G β 0 (fun s => f x s * bond s s(k, l)) := by
        rw [isingExpectation_eq_expectationObsJ_unitEdge]
        unfold expectationJ expectationObsJ
        congr 1
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [spinProd_quadSrc]
        simp only [f, bond_mk]
        ring
      have hcov := agf_cov_eq G β (unitEdgeCoupling G) o x k l hkl
      rw [h4, agf_twoPt_unit_eq, agf_twoPt_unit_eq] at hcov
      have hb : isingExpectation G β 0 (fun s => bond s s(k, l)) =
          isingExpectation G β 0 (fun s => spin s k * spin s l) := by
        unfold isingExpectation
        refine Finset.sum_congr rfl fun s _ => by simp [bond]
      rw [hb]
      simp only [h]
      field_simp
      linarith
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hdterm_eq, Finset.sum_congr rfl (hedge x), agf_sum_edgeFinset_sym, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_div]


omit [Fintype V] [DecidableEq V] in
lemma agf_div_aux (a q r z : ℝ) (hz : 0 < z) (h : z * a - q ≤ r) : a - q / z ≤ r / z := by
  rw [show a - q / z = (z * a - q) / z by field_simp]
  exact div_le_div_of_nonneg_right h hz.le

lemma agf_triple_sum (G : SimpleGraph V) [DecidableRel G.Adj] (Z2 t : ℝ)
    (a b q : V → V → V → ℝ) :
    (∑ x : V, ∑ u : V, ∑ v ∈ G.neighborFinset u, (Z2 * a x u v - Z2 * b x u v - t * q x u v)) =
      Z2 * ((∑ x : V, ∑ u : V, ∑ v ∈ G.neighborFinset u, a x u v) -
        ∑ x : V, ∑ u : V, ∑ v ∈ G.neighborFinset u, b x u v) -
      t * ∑ x : V, ∑ u : V, ∑ v ∈ G.neighborFinset u, q x u v := by
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- **First-order lower bound on a finite graph** (unit couplings, `β ≥ 0`):
`Gauss - T - III ≤ Z⁻² ∑_x ∑_k ∑_{l ~ k} R(o, k, l, x) (= χ')`. -/
theorem agf_firstOrder_general {β : ℝ} (hβ : 0 ≤ β) (o : V) :
    (∑ u : V, ∑ v ∈ G.neighborFinset u, twoPt G β (unitEdgeCoupling G) o u *
        ∑ x : V, twoPt G β (unitEdgeCoupling G) v x) -
      (∑ x : V, twoPt G β (unitEdgeCoupling G) o x *
        ∑ u : V, ∑ v ∈ G.neighborFinset u,
          twoPt G β (unitEdgeCoupling G) x u * twoPt G β (unitEdgeCoupling G) v x) -
      Real.tanh β * (∑ x : V, ∑ u : V, ∑ v ∈ G.neighborFinset u, ∑ k : V,
          ∑ l ∈ G.neighborFinset k,
            twoPt G β (unitEdgeCoupling G) v k * agtQ G β (unitEdgeCoupling G) o u k l x) /
        currentSum G β (unitEdgeCoupling G) ∅ ^ 2 ≤
      (∑ x : V, ∑ k : V, ∑ l ∈ G.neighborFinset k, agtR G β (unitEdgeCoupling G) o k l x) /
        currentSum G β (unitEdgeCoupling G) ∅ ^ 2 := by
  set J := unitEdgeCoupling G
  set Z := currentSum G β J ∅
  have hZ : 0 < Z ^ 2 := pow_pos (currentSum_empty_pos G β J) 2
  set τ := twoPt G β J
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ (univ : Finset V)) =>
    Finset.sum_le_sum fun u (_ : u ∈ (univ : Finset V)) =>
      Finset.sum_le_sum fun v (_ : v ∈ G.neighborFinset u) => agf_agtR_ge G hβ o u v x
  have hGauss : (∑ u : V, ∑ v ∈ G.neighborFinset u, τ o u * ∑ x : V, τ v x) =
      ∑ x : V, ∑ u : V, ∑ v ∈ G.neighborFinset u, τ v x * τ o u := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun u _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  have hT : (∑ x : V, τ o x * ∑ u : V, ∑ v ∈ G.neighborFinset u, τ x u * τ v x) =
      ∑ x : V, ∑ u : V, ∑ v ∈ G.neighborFinset u, τ v x * (τ o x * τ x u) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  have hL : (∑ x : V, ∑ u : V, ∑ v ∈ G.neighborFinset u,
      (Z ^ 2 * τ v x * (τ o u - τ o x * τ x u) -
        Real.tanh β * ∑ k : V, ∑ l ∈ G.neighborFinset k, τ v k * agtQ G β J o u k l x)) =
      Z ^ 2 * ((∑ u : V, ∑ v ∈ G.neighborFinset u, τ o u * ∑ x : V, τ v x) -
        (∑ x : V, τ o x * ∑ u : V, ∑ v ∈ G.neighborFinset u, τ x u * τ v x)) -
      Real.tanh β * (∑ x : V, ∑ u : V, ∑ v ∈ G.neighborFinset u, ∑ k : V,
          ∑ l ∈ G.neighborFinset k, τ v k * agtQ G β J o u k l x) := by
    rw [hGauss, hT, ← agf_triple_sum G (Z ^ 2) (Real.tanh β) (fun x u v => τ v x * τ o u)
      (fun x u v => τ v x * (τ o x * τ x u))
      (fun x u v => ∑ k : V, ∑ l ∈ G.neighborFinset k, τ v k * agtQ G β J o u k l x)]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [hL] at hsum
  exact agf_div_aux _ _ _ _ hZ hsum


end FirstOrderBound

section FirstOrderBoxBound

open StatMech.Lattice StatMech.Percolation StatMech.Ising.Infrared

lemma agf_twoPt_box (d : ℕ) (β : ℝ) (S : Finset (Site d)) (a b : {v // v ∈ S}) :
    twoPt (graphS d S) β (unitEdgeCoupling (graphS d S)) a b = freeCorr d β S a b := by
  rw [agf_twoPt_unit_eq, isr_expect_eq_freeCorr]

/-- **`χ_{Λ_n}' = agfBoxR`** on the free box. -/
theorem agf_hasDerivAt (d n : ℕ) (β : ℝ) :
    HasDerivAt (isrBoxSusc d n) (agfBoxR d n β) β :=
  agf_hasDerivAt_general (graphS d (Ising.boxFinset d n)) β (isrOrigin d n)

/-- **The first-order term of the box Aizenman–Graham inequality** (`β ≥ 0`):
`agcBoxGauss - T_Λ - III_Λ ≤ χ_{Λ_n}'`, with `χ_{Λ_n}' = agfBoxR` (`agf_hasDerivAt`). -/
theorem agf_firstOrder (d n : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    agcBoxGauss d n β - bagBoxT d n β - agfBoxIII d n β ≤ agfBoxR d n β := by
  have h := agf_firstOrder_general (graphS d (Ising.boxFinset d n)) hβ (isrOrigin d n)
  unfold agcBoxGauss bagBoxT agfBoxIII agfBoxR
  simp only [← agf_twoPt_box]
  exact h

end FirstOrderBoxBound

end Triviality
end Ising
end StatMech
