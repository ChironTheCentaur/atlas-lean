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

PARTIAL (work in progress): definitions only so far.

On a finite ferromagnetic graph, the random-current expansion of `∂_β χ` through the cluster `C`
of the source `o` (Aizenman–Fernández 1986, proof of Theorem 5.6 at `h = 0`) reads

`χ' = Z⁻² ∑_x ∑_k ∑_{l ~ k} R(o, k, l, x)`,
`R(o, k, l, x) = ∑_{S ∋ x, l} ⟨σ_lσ_x⟩_{J|S} Z^{ok, ∅}[C(o)ᶜ = S]`,

where `S` ranges over the possible sets of vertices not connected to `o` in `n₁ + n₂`, and
`J|S` keeps only the couplings inside `S`. The Lieb–Simon bound then gives

`χ' ≥ agcBoxGauss - T_Λ - III_Λ`,
`III_Λ = tanh β ∑_x ∑_u ∑_{v ~ u} ∑_k ∑_{l ~ k} ⟨σ_vσ_k⟩ Z⁻² Q(o, u, k, l, x)`,
`Q(o, u, k, l, x) = ∑_{S ∌ k, S ∋ x, l} ⟨σ_lσ_x⟩_{J|S} Z^{ou, ∅}[C(o)ᶜ = S]`.

Not yet done: everything after the definitions.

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

end Triviality
end Ising
end StatMech
