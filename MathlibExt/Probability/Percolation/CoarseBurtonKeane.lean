/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.HalfSpaceSlab
public import MathlibExt.Probability.Percolation.ClusterMerging
public import MathlibExt.Probability.Percolation.BurtonKeane.FiniteModification
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.BoxSurfaceVolume

/-!
# Insertion-only Burton–Keane uniqueness via coarse encounter boxes

This module proves the Burton–Keane uniqueness theorem (`μ (atLeastTwoInfinite d) = 0`) for any
translation-invariant ergodic probability measure `μ` on bond configurations `ConfigSpace (Sym2
(Site d))` (`d ≥ 1`) satisfying **insertion tolerance alone** (`HasFiniteEnergyMerge μ`), with **no
deletion tolerance** required.

This applies immediately both to random-cluster (`FK`) measures and to superposed double
random-current trace laws (which lack edge-deletion tolerance on odd-flux bridges).

## Main results

* `StatMech.Percolation.card_laminar_three_splits_le`: abstract Burton–Keane laminar 3-partition
  counting inequality: if `I` indexes a laminar family of `≥ 3`-part disjoint nonempty subsets of a
  finite set `X`, then `|I| ≤ |X|`.
* `StatMech.Percolation.isCoarseEncounter`: coarse encounter box predicate (all edges in `x + B(R)`
  open, and removing `x + B(R)` splits its cluster into at least 3 disjoint infinite components).
* `StatMech.Percolation.card_coarseEncounter_le_boundary`: deterministic upper bound on the number
  of spaced coarse encounter boxes inside `B(L)` by `|∂B(L)|`.
* `StatMech.Percolation.measure_coarseEncounter_eq_zero`: translation invariance forces
  `μ {ω | isCoarseEncounter d R ω (origin d)} = 0` for every `d ≥ 1` and `R : ℕ`.
* `StatMech.Percolation.burton_keane_of_ergodic_merge`: for every `d ≥ 1` and every ergodic
  probability measure `μ` satisfying `HasFiniteEnergyMerge μ`, `μ (atLeastTwoInfinite d) = 0` and
  `μ {ω | numInfiniteClusters d ω ≤ 1} = 1`.

## References

* R. M. Burton and M. Keane, *Density and uniqueness in percolation*, Comm. Math. Phys. 121
  (1989), 501–505.
* M. Aizenman, H. Duminil-Copin, and V. Sidoravicius, *Random currents and continuity of Ising
  model's spontaneous magnetization*, Comm. Math. Phys. 334 (2015), 719–742.
-/

@[expose] public section

open MeasureTheory Set Finset Filter Topology
open scoped ENNReal BigOperators

namespace StatMech
namespace Percolation

open StatMech.Lattice StatMech.ConfigSpace
open MathlibExt.Probability.Percolation.BurtonKeaneWanted

/-! ## A. Abstract laminar 3-partition counting inequality -/

section LaminarCounting

/-- **Laminar 3-partition counting bound:** if `I` indexes families `P i` of at least `3` pairwise
disjoint nonempty subsets of a finite set `X`, and for every `i ≠ j` in `I` either `P i` and `P j`
are completely disjoint or there exist `U ∈ P i`, `V ∈ P j` with every other part of `P j` inside
`U` and every other part of `P i` inside `V`, then `I.card ≤ X.card`. -/
theorem card_laminar_three_splits_le {α ι : Type*}
    (X : Finset α) (I : Finset ι) (P : ι → Finset (Finset α))
    (hsub : ∀ i ∈ I, ∀ W ∈ P i, W ⊆ X)
    (hne : ∀ i ∈ I, ∀ W ∈ P i, W.Nonempty)
    (hdisj : ∀ i ∈ I, Set.Pairwise (P i : Set (Finset α)) Disjoint)
    (hcard3 : ∀ i ∈ I, 3 ≤ (P i).card)
    (hlaminar : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      (∀ U ∈ P i, ∀ V ∈ P j, Disjoint U V) ∨
      ∃ U ∈ P i, ∃ V ∈ P j,
        (∀ W ∈ P j, W ≠ V → W ⊆ U) ∧ (∀ W ∈ P i, W ≠ U → W ⊆ V)) :
    I.card ≤ X.card := by
  classical
  induction hn : I.card generalizing I X P with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
    let tailU : ι × Finset α → Finset α := fun p => ((P p.1).erase p.2).biUnion id
    let Pairs : Finset (ι × Finset α) :=
      I.biUnion fun i => (P i).image fun U => (i, U)
    have hPairs_ne : Pairs.Nonempty := by
      obtain ⟨i, hi⟩ := hIne
      have hPi_ne : (P i).Nonempty := Finset.card_pos.mp (by have := hcard3 i hi; omega)
      obtain ⟨U, hU⟩ := hPi_ne
      exact ⟨(i, U), Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨U, hU, rfl⟩⟩⟩
    obtain ⟨⟨i₀, U₀⟩, hmin_mem, hmin⟩ :=
      Finset.exists_min_image Pairs (fun p => (tailU p).card) hPairs_ne
    have hi₀ : i₀ ∈ I := by
      rcases Finset.mem_biUnion.mp hmin_mem with ⟨i, hi, himg⟩
      rcases Finset.mem_image.mp himg with ⟨U, _, heq⟩
      have hiEq : i = i₀ := congrArg Prod.fst heq
      rwa [← hiEq]
    have hU₀ : U₀ ∈ P i₀ := by
      rcases Finset.mem_biUnion.mp hmin_mem with ⟨i, _, himg⟩
      rcases Finset.mem_image.mp himg with ⟨U, hU, heq⟩
      cases heq
      exact hU
    let T₀ : Finset α := tailU (i₀, U₀)
    have herase_card : 2 ≤ ((P i₀).erase U₀).card := by
      have h1 := hcard3 i₀ hi₀
      have h2 := Finset.card_erase_of_mem hU₀
      omega
    have hT₀_card : 2 ≤ T₀.card := by
      obtain ⟨W₁, hW₁, W₂, hW₂, hWne⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < ((P i₀).erase U₀).card)
      obtain ⟨w₁, hw₁⟩ := hne i₀ hi₀ W₁ (Finset.mem_of_mem_erase hW₁)
      obtain ⟨w₂, hw₂⟩ := hne i₀ hi₀ W₂ (Finset.mem_of_mem_erase hW₂)
      have hwne : w₁ ≠ w₂ := fun heq => by
        subst heq
        exact Finset.disjoint_left.mp
          (hdisj i₀ hi₀ (Finset.mem_of_mem_erase hW₁) (Finset.mem_of_mem_erase hW₂) hWne)
          hw₁ hw₂
      have hpair_sub : ({w₁, w₂} : Finset α) ⊆ T₀ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_biUnion.mpr ⟨W₁, hW₁, hw₁⟩
        · exact Finset.mem_biUnion.mpr ⟨W₂, hW₂, hw₂⟩
      have h2 : ({w₁, w₂} : Finset α).card = 2 := Finset.card_pair hwne
      exact h2 ▸ Finset.card_le_card hpair_sub
    have hT₀_sub_X : T₀ ⊆ X := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨W, hW, hxW⟩
      exact hsub i₀ hi₀ W (Finset.mem_of_mem_erase hW) hxW
    have hT₀_dichot : ∀ j ∈ I.erase i₀, ∀ W ∈ P j, Disjoint W T₀ ∨ T₀ ⊆ W := by
      intro j hj
      have hjI : j ∈ I := Finset.mem_of_mem_erase hj
      have hne_ij : i₀ ≠ j := (Finset.ne_of_mem_erase hj).symm
      rcases hlaminar i₀ hi₀ j hjI hne_ij with hAllDisj | ⟨U, hU, V, hV, hsubU, hsubV⟩
      · intro W hW
        left
        rw [Finset.disjoint_right]
        intro x hxT hxW
        rcases Finset.mem_biUnion.mp hxT with ⟨W', hW', hxW'⟩
        exact Finset.disjoint_left.mp
          (hAllDisj W' (Finset.mem_of_mem_erase hW') W hW) hxW' hxW
      · by_cases hUU₀ : U = U₀
        · subst hUU₀
          have hT₀_sub_V : T₀ ⊆ V := by
            intro x hx
            rcases Finset.mem_biUnion.mp hx with ⟨W', hW', hxW'⟩
            exact hsubV W' (Finset.mem_of_mem_erase hW') (Finset.ne_of_mem_erase hW') hxW'
          intro W hW
          by_cases hWV : W = V
          · right; exact hWV ▸ hT₀_sub_V
          · left; exact (hdisj j hjI hW hV hWV).mono_right hT₀_sub_V
        · exfalso
          have hU_erase : U ∈ (P i₀).erase U₀ := Finset.mem_erase.mpr ⟨hUU₀, hU⟩
          have htail_sub_U : tailU (j, V) ⊆ U := by
            intro x hx
            rcases Finset.mem_biUnion.mp hx with ⟨W, hW, hxW⟩
            exact hsubU W (Finset.mem_of_mem_erase hW) (Finset.ne_of_mem_erase hW) hxW
          have hU_sub_T₀ : U ⊆ T₀ := fun x hx => Finset.mem_biUnion.mpr ⟨U, hU_erase, hx⟩
          have hexW' : ∃ W' ∈ (P i₀).erase U₀, W' ≠ U := by
            obtain ⟨A, hA, B, hB, hAB⟩ :=
              Finset.one_lt_card.mp (by omega : 1 < ((P i₀).erase U₀).card)
            by_cases hAU : A = U
            · exact ⟨B, hB, fun hBU => hAB (hAU.trans hBU.symm)⟩
            · exact ⟨A, hA, hAU⟩
          obtain ⟨W', hW', hW'ne⟩ := hexW'
          obtain ⟨x', hx'⟩ := hne i₀ hi₀ W' (Finset.mem_of_mem_erase hW')
          have hx'_not_U : x' ∉ U :=
            Finset.disjoint_left.mp (hdisj i₀ hi₀ (Finset.mem_of_mem_erase hW') hU hW'ne) hx'
          have hU_strict : U.card < T₀.card := by
            have hins : insert x' U ⊆ T₀ :=
              Finset.insert_subset (Finset.mem_biUnion.mpr ⟨W', hW', hx'⟩) hU_sub_T₀
            have hle := Finset.card_le_card hins
            rw [Finset.card_insert_of_notMem hx'_not_U] at hle
            omega
          have hjV_mem : (j, V) ∈ Pairs :=
            Finset.mem_biUnion.mpr ⟨j, hjI, Finset.mem_image.mpr ⟨V, hV, rfl⟩⟩
          have hmin_jV : T₀.card ≤ (tailU (j, V)).card := hmin (j, V) hjV_mem
          have hle_U : (tailU (j, V)).card ≤ U.card := Finset.card_le_card htail_sub_U
          omega
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < T₀.card)
    let X' : Finset α := X \ T₀.erase x₀
    have hX'_card : X'.card + 1 ≤ X.card := by
      have hsub_e : T₀.erase x₀ ⊆ X := (Finset.erase_subset x₀ T₀).trans hT₀_sub_X
      have hsum := Finset.card_sdiff_add_card_eq_card hsub_e
      have he_pos : 1 ≤ (T₀.erase x₀).card := by
        have := Finset.card_erase_of_mem hx₀; omega
      dsimp only [X']; omega
    have hx₀_X' : x₀ ∈ X' :=
      Finset.mem_sdiff.mpr ⟨hT₀_sub_X hx₀, Finset.notMem_erase x₀ T₀⟩
    let P' : ι → Finset (Finset α) := fun j => (P j).image fun W => W ∩ X'
    have hne' : ∀ j ∈ I.erase i₀, ∀ W ∈ P j, (W ∩ X').Nonempty := by
      intro j hj W hW
      rcases hT₀_dichot j hj W hW with hDisj | hSub
      · obtain ⟨w, hw⟩ := hne j (Finset.mem_of_mem_erase hj) W hW
        have hwX : w ∈ X := hsub j (Finset.mem_of_mem_erase hj) W hW hw
        have hwNotT : w ∉ T₀ := Finset.disjoint_left.mp hDisj hw
        exact ⟨w, Finset.mem_inter.mpr ⟨hw, Finset.mem_sdiff.mpr ⟨hwX,
          fun h => hwNotT (Finset.mem_of_mem_erase h)⟩⟩⟩
      · exact ⟨x₀, Finset.mem_inter.mpr ⟨hSub hx₀, hx₀_X'⟩⟩
    have hinj' : ∀ j ∈ I.erase i₀, Set.InjOn (fun W => W ∩ X') (P j : Set (Finset α)) := by
      intro j hj W₁ hW₁ W₂ hW₂ heq
      by_contra hneW
      have hd : Disjoint (W₁ ∩ X') (W₂ ∩ X') :=
        (hdisj j (Finset.mem_of_mem_erase hj) hW₁ hW₂ hneW).mono
          Finset.inter_subset_left Finset.inter_subset_left
      dsimp only at heq
      rw [heq] at hd
      obtain ⟨w, hw⟩ := hne' j hj W₂ (Finset.mem_coe.mp hW₂)
      exact Finset.disjoint_left.mp hd hw hw
    have herase_eq : (I.erase i₀).card = n := by
      have := Finset.card_erase_of_mem hi₀; omega
    have hIH : n ≤ X'.card := by
      apply ih X' (I.erase i₀) P'
      · intro j _ W' hW'
        rcases Finset.mem_image.mp hW' with ⟨W, _, rfl⟩
        exact Finset.inter_subset_right
      · intro j hj W' hW'
        rcases Finset.mem_image.mp hW' with ⟨W, hW, rfl⟩
        exact hne' j hj W hW
      · intro j hj W₁' hW₁' W₂' hW₂' hne'W
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hW₁') with ⟨W₁, hW₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hW₂') with ⟨W₂, hW₂, rfl⟩
        have hneW : W₁ ≠ W₂ := fun h => hne'W (congrArg (· ∩ X') h)
        exact (hdisj j (Finset.mem_of_mem_erase hj) hW₁ hW₂ hneW).mono
          Finset.inter_subset_left Finset.inter_subset_left
      · intro j hj
        dsimp only [P']
        rw [Finset.card_image_of_injOn (hinj' j hj)]
        exact hcard3 j (Finset.mem_of_mem_erase hj)
      · intro j₁ hj₁ j₂ hj₂ hne12
        rcases hlaminar j₁ (Finset.mem_of_mem_erase hj₁) j₂ (Finset.mem_of_mem_erase hj₂) hne12
          with hD | ⟨U, hU, V, hV, hsubU, hsubV⟩
        · left
          intro U' hU' V' hV'
          rcases Finset.mem_image.mp hU' with ⟨U, hU, rfl⟩
          rcases Finset.mem_image.mp hV' with ⟨V, hV, rfl⟩
          exact (hD U hU V hV).mono Finset.inter_subset_left Finset.inter_subset_left
        · right
          refine ⟨U ∩ X', Finset.mem_image.mpr ⟨U, hU, rfl⟩,
            V ∩ X', Finset.mem_image.mpr ⟨V, hV, rfl⟩, ?_, ?_⟩
          · intro W' hW' hneV'
            rcases Finset.mem_image.mp hW' with ⟨W, hW, rfl⟩
            have hneV : W ≠ V := fun h => hneV' (congrArg (· ∩ X') h)
            exact Finset.inter_subset_inter_right (hsubU W hW hneV)
          · intro W' hW' hneU'
            rcases Finset.mem_image.mp hW' with ⟨W, hW, rfl⟩
            have hneU : W ≠ U := fun h => hneU' (congrArg (· ∩ X') h)
            exact Finset.inter_subset_inter_right (hsubV W hW hneU)
      · exact herase_eq
    omega

end LaminarCounting

/-! ## B. Coarse encounter boxes, measurability, and shift-equivariance -/

section CoarseEncounter

variable {d : ℕ}

private lemma adj_add_left (t a b : Site d) :
    (hypercubicLattice d).Adj (t + a) (t + b) ↔ (hypercubicLattice d).Adj a b := by
  simp [hypercubicLattice_adj]

/-- The shifted box `x + [-R, R]^d`. -/
def shiftedBox (d R : ℕ) (x : Site d) : Set (Site d) :=
  {y | ∀ i : Fin d, (y i - x i).natAbs ≤ R}

lemma mem_shiftedBox {R : ℕ} {x y : Site d} :
    y ∈ shiftedBox d R x ↔ ∀ i : Fin d, (y i - x i).natAbs ≤ R := Iff.rfl

lemma self_mem_shiftedBox (R : ℕ) (x : Site d) : x ∈ shiftedBox d R x := by
  intro i; simp

lemma shiftedBox_origin (d R : ℕ) : shiftedBox d R (origin d) = box d R := by
  ext y; simp [shiftedBox, box, origin]

lemma shiftedBox_eq_image_box (d R : ℕ) (x : Site d) :
    shiftedBox d R x = (fun z : Site d => x + z) '' box d R := by
  ext y
  simp only [shiftedBox, Set.mem_ofPred_eq, Set.mem_image, mem_box]
  constructor
  · intro hy
    refine ⟨y - x, fun i => by simpa [Pi.sub_apply] using hy i, by ext i; simp⟩
  · rintro ⟨z, hz, rfl⟩ i
    simpa [Pi.add_apply] using hz i

lemma shiftedBox_finite (d R : ℕ) (x : Site d) : (shiftedBox d R x).Finite := by
  rw [shiftedBox_eq_image_box]
  exact (box_finite d R).image _

/-- All nearest-neighbor edges with both endpoints in `shiftedBox d R x` are open in `ω`. -/
def isBoxAllOpen (d R : ℕ) (ω : ConfigSpace (Sym2 (Site d))) (x : Site d) : Prop :=
  ∀ y z : Site d, y ∈ shiftedBox d R x → z ∈ shiftedBox d R x →
    (hypercubicLattice d).Adj y z → ω s(y, z) = true

lemma isBoxAllOpen_connectedWithin {R : ℕ} {ω : ConfigSpace (Sym2 (Site d))} {x y z : Site d}
    (hopen : isBoxAllOpen d R ω x) (hy : y ∈ shiftedBox d R x) (hz : z ∈ shiftedBox d R x) :
    ConnectedWithin d ω (shiftedBox d R x) ⟨y, hy⟩ ⟨z, hz⟩ := by
  have hy0 : y - x ∈ box d R := fun i => by simpa [Pi.sub_apply] using hy i
  have hz0 : z - x ∈ box d R := fun i => by simpa [Pi.sub_apply] using hz i
  have hreach := box_preconnected R ⟨y - x, hy0⟩ ⟨z - x, hz0⟩
  let f : (hypercubicLattice d).induce (box d R) →g
      openSubgraphInduce d ω (shiftedBox d R x) :=
    { toFun := fun u => ⟨x + u.1, fun i => by simpa [Pi.add_apply] using u.2 i⟩
      map_rel' := fun {u v} huv => by
        have hadj : (hypercubicLattice d).Adj (x + u.1) (x + v.1) :=
          (adj_add_left x u.1 v.1).mpr huv
        have hu' : x + u.1 ∈ shiftedBox d R x := fun i => by simpa [Pi.add_apply] using u.2 i
        have hv' : x + v.1 ∈ shiftedBox d R x := fun i => by simpa [Pi.add_apply] using v.2 i
        exact ⟨hadj, hopen _ _ hu' hv' hadj⟩ }
  have hmap := hreach.map f
  have h1 : f ⟨y - x, hy0⟩ = ⟨y, hy⟩ := Subtype.ext (add_sub_cancel x y)
  have h2 : f ⟨z - x, hz0⟩ = ⟨z, hz⟩ := Subtype.ext (add_sub_cancel x z)
  rwa [h1, h2] at hmap

/-- A coarse encounter box at `x` of radius `R`: `shiftedBox d R x` is all-open, and its cluster
splits into at least `3` pairwise disjoint infinite components outside `shiftedBox d R x`. -/
def isCoarseEncounter (d R : ℕ) (ω : ConfigSpace (Sym2 (Site d))) (x : Site d) : Prop :=
  isBoxAllOpen d R ω x ∧
  ∃ a₀ a₁ a₂ : Site d,
    Connected d ω x a₀ ∧ Connected d ω x a₁ ∧ Connected d ω x a₂ ∧
    (clusterInSet d (shiftedBox d R x)ᶜ ω a₀).Infinite ∧
    (clusterInSet d (shiftedBox d R x)ᶜ ω a₁).Infinite ∧
    (clusterInSet d (shiftedBox d R x)ᶜ ω a₂).Infinite ∧
    Disjoint (clusterInSet d (shiftedBox d R x)ᶜ ω a₀)
      (clusterInSet d (shiftedBox d R x)ᶜ ω a₁) ∧
    Disjoint (clusterInSet d (shiftedBox d R x)ᶜ ω a₀)
      (clusterInSet d (shiftedBox d R x)ᶜ ω a₂) ∧
    Disjoint (clusterInSet d (shiftedBox d R x)ᶜ ω a₁)
      (clusterInSet d (shiftedBox d R x)ᶜ ω a₂)

/-- Auxiliary open chain predicate staying inside a vertex set `A`. -/
private def isChainInSet (d : ℕ) (A : Set (Site d)) (ω : ConfigSpace (Sym2 (Site d))) :
    List (Site d) → Prop
  | [] => True
  | [x] => x ∈ A
  | x :: y :: t => x ∈ A ∧ (openSubgraph d ω).Adj x y ∧ isChainInSet d A ω (y :: t)

private lemma measurableSet_edgeOpen (e : Sym2 (Site d)) :
    MeasurableSet {ω : ConfigSpace (Sym2 (Site d)) | ω e = true} :=
  measurableSet_eq_fun (measurable_pi_apply e) measurable_const

private lemma measurableSet_isChainInSet (d : ℕ) (A : Set (Site d)) :
    ∀ l : List (Site d), MeasurableSet {ω | isChainInSet d A ω l}
  | [] => MeasurableSet.univ
  | [x] => MeasurableSet.const (x ∈ A)
  | x :: y :: t => by
    have heq : {ω : ConfigSpace (Sym2 (Site d)) | isChainInSet d A ω (x :: y :: t)} =
        ({ω | x ∈ A} ∩ ({ω | (hypercubicLattice d).Adj x y} ∩ {ω | ω s(x, y) = true})) ∩
          {ω | isChainInSet d A ω (y :: t)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, isChainInSet, openSubgraph_adj]
      tauto
    rw [heq]
    exact ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter (measurableSet_edgeOpen s(x, y)))).inter
      (measurableSet_isChainInSet d A (y :: t))

private lemma walk_to_chainInSet {A : Set (Site d)} {ω : ConfigSpace (Sym2 (Site d))}
    {u v : ↥A} (p : (openSubgraphInduce d ω A).Walk u v) :
    ∃ l : List (Site d), l.head? = some u.1 ∧ l.getLast? = some v.1 ∧ isChainInSet d A ω l := by
  induction p with
  | @nil w => exact ⟨[w.1], rfl, rfl, w.2⟩
  | @cons a b c hab _ ih =>
    obtain ⟨l, hhead, hlast, hch⟩ := ih
    cases l with
    | nil => simp at hhead
    | cons b' t =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      refine ⟨a.1 :: b.1 :: t, rfl, ?_, a.2, hab, hch⟩
      simpa [List.getLast?_cons_cons] using hlast

private lemma connectedWithin_iff_exists_chainInSet {A : Set (Site d)}
    {ω : ConfigSpace (Sym2 (Site d))} {x y : Site d} :
    (∃ (hx : x ∈ A) (hy : y ∈ A), ConnectedWithin d ω A ⟨x, hx⟩ ⟨y, hy⟩) ↔
      ∃ l : List (Site d), l.head? = some x ∧ l.getLast? = some y ∧ isChainInSet d A ω l := by
  constructor
  · rintro ⟨hx, hy, ⟨p⟩⟩
    exact walk_to_chainInSet p
  · rintro ⟨l, hhead, hlast, hch⟩
    induction l generalizing x with
    | nil => simp at hhead
    | cons a t ih =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases t with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        exact ⟨hch, hch, SimpleGraph.Reachable.refl _⟩
      | cons b s =>
        simp only [List.getLast?_cons_cons] at hlast
        obtain ⟨hb, hy, hconn⟩ := ih rfl hlast hch.2.2
        have hstep : (openSubgraphInduce d ω A).Adj ⟨a, hch.1⟩ ⟨b, hb⟩ := hch.2.1
        exact ⟨hch.1, hy, (SimpleGraph.Adj.reachable hstep).trans hconn⟩

lemma measurableSet_mem_clusterInSet (d : ℕ) (A : Set (Site d)) (x y : Site d) :
    MeasurableSet {ω | y ∈ clusterInSet d A ω x} := by
  have heq : {ω | y ∈ clusterInSet d A ω x} =
      ⋃ (l : List (Site d)) (_ : l.head? = some x ∧ l.getLast? = some y),
        {ω | isChainInSet d A ω l} := by
    ext ω
    simp only [mem_clusterInSet, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    rw [connectedWithin_iff_exists_chainInSet]
    tauto
  rw [heq]
  exact MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ =>
    measurableSet_isChainInSet d A l

lemma measurableSet_clusterInSet_infinite (d : ℕ) (A : Set (Site d)) (a : Site d) :
    MeasurableSet {ω | (clusterInSet d A ω a).Infinite} := by
  have heq : {ω | (clusterInSet d A ω a).Infinite} =
      ⋂ n : ℕ, ⋃ y : Site d, ⋃ (_ : y ∉ box d n), {ω | y ∈ clusterInSet d A ω a} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, exists_prop]
    constructor
    · intro hinf n
      obtain ⟨y, hyC, hynot⟩ := (hinf.sdiff (box_finite d n)).nonempty
      exact ⟨y, hynot, hyC⟩
    · intro hall hfin
      obtain ⟨n, hn⟩ := finite_subset_box (clusterInSet d A ω a) hfin
      obtain ⟨y, hynot, hyC⟩ := hall n
      exact hynot (hn hyC)
  rw [heq]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun y =>
    MeasurableSet.iUnion fun _ => measurableSet_mem_clusterInSet d A a y

lemma clusterInSet_disjoint_iff {A : Set (Site d)} {ω : ConfigSpace (Sym2 (Site d))}
    {a b : Site d} (ha : a ∈ A) (hb : b ∈ A) :
    Disjoint (clusterInSet d A ω a) (clusterInSet d A ω b) ↔
      b ∉ clusterInSet d A ω a := by
  constructor
  · intro hdisj hba
    exact Set.disjoint_left.mp hdisj hba ⟨hb, hb, SimpleGraph.Reachable.refl _⟩
  · intro hnot
    rw [Set.disjoint_left]
    rintro y ⟨_, hy, hay⟩ ⟨_, _, hby⟩
    exact hnot ⟨ha, hb, hay.trans hby.symm⟩

lemma measurableSet_isCoarseEncounter (d R : ℕ) (x : Site d) :
    MeasurableSet {ω | isCoarseEncounter d R ω x} := by
  let A := (shiftedBox d R x)ᶜ
  have hopen_meas : MeasurableSet {ω | isBoxAllOpen d R ω x} := by
    have heq : {ω | isBoxAllOpen d R ω x} =
        ⋂ y ∈ shiftedBox d R x, ⋂ z ∈ shiftedBox d R x,
          ⋂ (_ : (hypercubicLattice d).Adj y z), {ω | ω s(y, z) = true} := by
      ext ω
      simp only [Set.mem_ofPred_eq, isBoxAllOpen, Set.mem_iInter]
      exact ⟨fun h y hy z hz hadj => h y z hy hz hadj, fun h y z hy hz hadj => h y hy z hz hadj⟩
    rw [heq]
    exact MeasurableSet.biInter (shiftedBox_finite d R x).countable fun y _ =>
      MeasurableSet.biInter (shiftedBox_finite d R x).countable fun z _ =>
        MeasurableSet.iInter fun _ => measurableSet_edgeOpen s(y, z)
  have hex_meas : MeasurableSet {ω | ∃ a₀ a₁ a₂ : Site d,
      Connected d ω x a₀ ∧ Connected d ω x a₁ ∧ Connected d ω x a₂ ∧
      (clusterInSet d A ω a₀).Infinite ∧ (clusterInSet d A ω a₁).Infinite ∧
      (clusterInSet d A ω a₂).Infinite ∧
      Disjoint (clusterInSet d A ω a₀) (clusterInSet d A ω a₁) ∧
      Disjoint (clusterInSet d A ω a₀) (clusterInSet d A ω a₂) ∧
      Disjoint (clusterInSet d A ω a₁) (clusterInSet d A ω a₂)} := by
    have heq : {ω | ∃ a₀ a₁ a₂ : Site d,
        Connected d ω x a₀ ∧ Connected d ω x a₁ ∧ Connected d ω x a₂ ∧
        (clusterInSet d A ω a₀).Infinite ∧ (clusterInSet d A ω a₁).Infinite ∧
        (clusterInSet d A ω a₂).Infinite ∧
        Disjoint (clusterInSet d A ω a₀) (clusterInSet d A ω a₁) ∧
        Disjoint (clusterInSet d A ω a₀) (clusterInSet d A ω a₂) ∧
        Disjoint (clusterInSet d A ω a₁) (clusterInSet d A ω a₂)} =
      ⋃ a₀ : Site d, ⋃ a₁ : Site d, ⋃ a₂ : Site d,
        ⋃ (_ : a₀ ∈ A ∧ a₁ ∈ A ∧ a₂ ∈ A),
        ({ω | Connected d ω x a₀} ∩ {ω | Connected d ω x a₁} ∩ {ω | Connected d ω x a₂} ∩
          {ω | (clusterInSet d A ω a₀).Infinite} ∩ {ω | (clusterInSet d A ω a₁).Infinite} ∩
          {ω | (clusterInSet d A ω a₂).Infinite} ∩
          {ω | a₁ ∈ clusterInSet d A ω a₀}ᶜ ∩ {ω | a₂ ∈ clusterInSet d A ω a₀}ᶜ ∩
          {ω | a₂ ∈ clusterInSet d A ω a₁}ᶜ) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff,
        exists_prop]
      constructor
      · rintro ⟨a₀, a₁, a₂, hc0, hc1, hc2, hi0, hi1, hi2, hd01, hd02, hd12⟩
        have ha0 : a₀ ∈ A := by obtain ⟨_, hx, _, _⟩ := hi0.nonempty; exact hx
        have ha1 : a₁ ∈ A := by obtain ⟨_, hx, _, _⟩ := hi1.nonempty; exact hx
        have ha2 : a₂ ∈ A := by obtain ⟨_, hx, _, _⟩ := hi2.nonempty; exact hx
        exact ⟨a₀, a₁, a₂, ⟨ha0, ha1, ha2⟩,
          ⟨⟨⟨⟨⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hi0⟩, hi1⟩, hi2⟩,
            (clusterInSet_disjoint_iff ha0 ha1).mp hd01⟩,
            (clusterInSet_disjoint_iff ha0 ha2).mp hd02⟩,
            (clusterInSet_disjoint_iff ha1 ha2).mp hd12⟩⟩
      · rintro ⟨a₀, a₁, a₂, ⟨ha0, ha1, ha2⟩,
          ⟨⟨⟨⟨⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hi0⟩, hi1⟩, hi2⟩, h01⟩, h02⟩, h12⟩⟩
        exact ⟨a₀, a₁, a₂, hc0, hc1, hc2, hi0, hi1, hi2,
          (clusterInSet_disjoint_iff ha0 ha1).mpr h01,
          (clusterInSet_disjoint_iff ha0 ha2).mpr h02,
          (clusterInSet_disjoint_iff ha1 ha2).mpr h12⟩
    rw [heq]
    exact MeasurableSet.iUnion fun a₀ => MeasurableSet.iUnion fun a₁ =>
      MeasurableSet.iUnion fun a₂ => MeasurableSet.iUnion fun _ =>
        ((((((((measurableSet_connected x a₀).inter (measurableSet_connected x a₁)).inter
          (measurableSet_connected x a₂)).inter
          (measurableSet_clusterInSet_infinite d A a₀)).inter
          (measurableSet_clusterInSet_infinite d A a₁)).inter
          (measurableSet_clusterInSet_infinite d A a₂)).inter
          (measurableSet_mem_clusterInSet d A a₀ a₁).compl).inter
          (measurableSet_mem_clusterInSet d A a₀ a₂).compl).inter
          (measurableSet_mem_clusterInSet d A a₁ a₂).compl
  exact hopen_meas.inter hex_meas

lemma shift_preimage_isCoarseEncounter (d R : ℕ) (x : Site d) (g : Multiplicative (Site d)) :
    shift g ⁻¹' {ω | isCoarseEncounter d R ω x} =
      {ω | isCoarseEncounter d R ω (g⁻¹ • x)} := by
  let t : Site d := Multiplicative.toAdd g⁻¹
  have hsmul_site : ∀ z : Site d, g⁻¹ • z = t + z := fun _ => rfl
  have hsmul_edge : ∀ u v : Site d, g⁻¹ • s(u, v) = s(t + u, t + v) := fun _ _ => rfl
  have hbox_iff : ∀ z : Site d, z ∈ shiftedBox d R x ↔ t + z ∈ shiftedBox d R (t + x) := by
    intro z
    simp only [mem_shiftedBox, Pi.add_apply]
    exact forall_congr' fun i => by rw [add_sub_add_left_eq_sub]
  have hconn_iff : ∀ ω u v, Connected d (shift g ω) u v ↔ Connected d ω (t + u) (t + v) := by
    intro ω u v
    constructor
    · rintro ⟨p⟩
      let f : openSubgraph d (shift g ω) →g openSubgraph d ω :=
        { toFun := fun z => t + z
          map_rel' := fun {a b} hab => by
            refine ⟨(adj_add_left t a b).mpr hab.1, ?_⟩
            simpa [shift_apply, hsmul_edge] using hab.2 }
      exact ⟨p.map f⟩
    · rintro ⟨p⟩
      let f : openSubgraph d ω →g openSubgraph d (shift g ω) :=
        { toFun := fun z => -t + z
          map_rel' := fun {a b} hab => by
            refine ⟨(adj_add_left (-t) a b).mpr hab.1, ?_⟩
            have h1 : t + (-t + a) = a := by ext i; simp
            have h2 : t + (-t + b) = b := by ext i; simp
            simpa [shift_apply, hsmul_edge, h1, h2] using hab.2 }
      have hmap := SimpleGraph.Reachable.map f ⟨p⟩
      have h1 : f (t + u) = u := neg_add_cancel_left t u
      have h2 : f (t + v) = v := neg_add_cancel_left t v
      rwa [h1, h2] at hmap
  have hcl_eq : ∀ ω a,
      (fun z => t + z) '' clusterInSet d (shiftedBox d R x)ᶜ (shift g ω) a =
        clusterInSet d (shiftedBox d R (t + x))ᶜ ω (t + a) := by
    intro ω a
    ext y
    simp only [Set.mem_image, mem_clusterInSet, Set.mem_compl_iff]
    constructor
    · rintro ⟨z, ⟨ha, hz, ⟨p⟩⟩, rfl⟩
      refine ⟨mt (hbox_iff a).mpr ha, mt (hbox_iff z).mpr hz, ?_⟩
      let f : openSubgraphInduce d (shift g ω) (shiftedBox d R x)ᶜ →g
          openSubgraphInduce d ω (shiftedBox d R (t + x))ᶜ :=
        { toFun := fun u => ⟨t + u.1, mt (hbox_iff u.1).mpr u.2⟩
          map_rel' := fun {u v} huv => by
            refine ⟨(adj_add_left t u.1 v.1).mpr huv.1, ?_⟩
            simpa [shift_apply, hsmul_edge] using huv.2 }
      exact ⟨p.map f⟩
    · rintro ⟨ha, hy, ⟨p⟩⟩
      refine ⟨-t + y, ⟨?_, ?_, ?_⟩, by ext i; simp⟩
      · exact mt (hbox_iff a).mp ha
      · have heq : t + (-t + y) = y := by ext i; simp
        exact mt (hbox_iff (-t + y)).mp (heq.symm ▸ hy)
      · let f : openSubgraphInduce d ω (shiftedBox d R (t + x))ᶜ →g
            openSubgraphInduce d (shift g ω) (shiftedBox d R x)ᶜ :=
          { toFun := fun u => ⟨-t + u.1, by
              have h1 : t + (-t + u.1) = u.1 := by ext i; simp
              exact mt (hbox_iff (-t + u.1)).mp (h1.symm ▸ u.2)⟩
            map_rel' := fun {u v} huv => by
              refine ⟨(adj_add_left (-t) u.1 v.1).mpr huv.1, ?_⟩
              have h1 : t + (-t + u.1) = u.1 := by ext i; simp
              have h2 : t + (-t + v.1) = v.1 := by ext i; simp
              simpa [shift_apply, hsmul_edge, h1, h2] using huv.2 }
        have hmap := SimpleGraph.Reachable.map f ⟨p⟩
        have hfa : f ⟨t + a, ha⟩ = ⟨a, mt (hbox_iff a).mp ha⟩ :=
          Subtype.ext (neg_add_cancel_left t a)
        have hfy : f ⟨y, hy⟩ = ⟨-t + y, by
            have h1 : t + (-t + y) = y := by ext i; simp
            exact mt (hbox_iff (-t + y)).mp (h1.symm ▸ hy)⟩ := rfl
        rwa [hfa, hfy] at hmap
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, isCoarseEncounter, hsmul_site]
  constructor
  · rintro ⟨hopen, a₀, a₁, a₂, hc0, hc1, hc2, hi0, hi1, hi2, hd01, hd02, hd12⟩
    refine ⟨fun y z hy hz hadj => ?_, t + a₀, t + a₁, t + a₂,
      (hconn_iff ω x a₀).mp hc0, (hconn_iff ω x a₁).mp hc1, (hconn_iff ω x a₂).mp hc2,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hy' : -t + y ∈ shiftedBox d R x := by
        rw [hbox_iff]; simpa [add_neg_cancel_left] using hy
      have hz' : -t + z ∈ shiftedBox d R x := by
        rw [hbox_iff]; simpa [add_neg_cancel_left] using hz
      have hadj' : (hypercubicLattice d).Adj (-t + y) (-t + z) :=
        (adj_add_left (-t) y z).mpr hadj
      have h1 : t + (-t + y) = y := by ext i; simp
      have h2 : t + (-t + z) = z := by ext i; simp
      simpa [shift_apply, hsmul_edge, h1, h2] using hopen _ _ hy' hz' hadj'
    · rw [← hcl_eq ω a₀]; exact hi0.image (add_right_injective t).injOn
    · rw [← hcl_eq ω a₁]; exact hi1.image (add_right_injective t).injOn
    · rw [← hcl_eq ω a₂]; exact hi2.image (add_right_injective t).injOn
    · rw [← hcl_eq ω a₀, ← hcl_eq ω a₁]
      exact Set.disjoint_image_of_injective (add_right_injective t) hd01
    · rw [← hcl_eq ω a₀, ← hcl_eq ω a₂]
      exact Set.disjoint_image_of_injective (add_right_injective t) hd02
    · rw [← hcl_eq ω a₁, ← hcl_eq ω a₂]
      exact Set.disjoint_image_of_injective (add_right_injective t) hd12
  · rintro ⟨hopen, b₀, b₁, b₂, hc0, hc1, hc2, hi0, hi1, hi2, hd01, hd02, hd12⟩
    have hinv : ∀ b : Site d, t + (-t + b) = b := fun b => by ext i; simp
    refine ⟨fun y z hy hz hadj => ?_, -t + b₀, -t + b₁, -t + b₂,
      (hconn_iff ω x (-t + b₀)).mpr (by rwa [hinv]),
      (hconn_iff ω x (-t + b₁)).mpr (by rwa [hinv]),
      (hconn_iff ω x (-t + b₂)).mpr (by rwa [hinv]),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hy' : t + y ∈ shiftedBox d R (t + x) := (hbox_iff y).mp hy
      have hz' : t + z ∈ shiftedBox d R (t + x) := (hbox_iff z).mp hz
      have hadj' : (hypercubicLattice d).Adj (t + y) (t + z) :=
        (adj_add_left t y z).mpr hadj
      simpa [shift_apply, hsmul_edge] using hopen _ _ hy' hz' hadj'
    · exact Set.Infinite.of_image (f := fun z => t + z) (by rwa [hcl_eq, hinv])
    · exact Set.Infinite.of_image (f := fun z => t + z) (by rwa [hcl_eq, hinv])
    · exact Set.Infinite.of_image (f := fun z => t + z) (by rwa [hcl_eq, hinv])
    · rw [Set.disjoint_left]
      intro z hz0 hz1
      have h0 : t + z ∈ clusterInSet d (shiftedBox d R (t + x))ᶜ ω b₀ := by
        rw [← hinv b₀, ← hcl_eq]; exact ⟨z, hz0, rfl⟩
      have h1 : t + z ∈ clusterInSet d (shiftedBox d R (t + x))ᶜ ω b₁ := by
        rw [← hinv b₁, ← hcl_eq]; exact ⟨z, hz1, rfl⟩
      exact Set.disjoint_left.mp hd01 h0 h1
    · rw [Set.disjoint_left]
      intro z hz0 hz2
      have h0 : t + z ∈ clusterInSet d (shiftedBox d R (t + x))ᶜ ω b₀ := by
        rw [← hinv b₀, ← hcl_eq]; exact ⟨z, hz0, rfl⟩
      have h2 : t + z ∈ clusterInSet d (shiftedBox d R (t + x))ᶜ ω b₂ := by
        rw [← hinv b₂, ← hcl_eq]; exact ⟨z, hz2, rfl⟩
      exact Set.disjoint_left.mp hd02 h0 h2
    · rw [Set.disjoint_left]
      intro z hz1 hz2
      have h1 : t + z ∈ clusterInSet d (shiftedBox d R (t + x))ᶜ ω b₁ := by
        rw [← hinv b₁, ← hcl_eq]; exact ⟨z, hz1, rfl⟩
      have h2 : t + z ∈ clusterInSet d (shiftedBox d R (t + x))ᶜ ω b₂ := by
        rw [← hinv b₂, ← hcl_eq]; exact ⟨z, hz2, rfl⟩
      exact Set.disjoint_left.mp hd12 h1 h2

end CoarseEncounter

/-! ## C. Deterministic boundary bound and zero encounter probability -/

section CoarseCount

variable {d : ℕ}

private lemma mem_vertexBoundary_of_exit (L : ℕ) (hL : 1 ≤ L) {z z' : Site d}
    (hz : z ∈ box d L) (hz' : z' ∉ box d L) (hadj : (hypercubicLattice d).Adj z z') :
    z ∈ vertexBoundary d L := by
  rw [mem_box] at hz hz'; push Not at hz'
  obtain ⟨i, hi⟩ := hz'
  rw [hypercubicLattice_adj] at hadj
  have hle1 : (z i - z' i).natAbs ≤ 1 := by
    have := Finset.single_le_sum (f := fun j => (z j - z' j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hzin : (z i).natAbs = L := by have h1 := hz i; omega
  refine ⟨fun j => hz j, ?_⟩
  rw [mem_box]; push Not
  exact ⟨i, by omega⟩

/-- First entry into a set `S`: any walk in `openSubgraph d ω` starting outside `S` and ending in
`S` reaches a first vertex `b ∈ S` from a predecessor `a ∉ S` via a prefix staying inside `Sᶜ`. -/
private lemma walk_first_entry {S : Set (Site d)} {ω : ConfigSpace (Sym2 (Site d))}
    {u v : Site d} (p : (openSubgraph d ω).Walk u v) (hu : u ∉ S) (hv : v ∈ S) :
    ∃ (a b : Site d), a ∉ S ∧ b ∈ S ∧ (openSubgraph d ω).Adj a b ∧
      ∃ (hu' : u ∈ Sᶜ) (ha' : a ∈ Sᶜ),
        Nonempty ((openSubgraphInduce d ω Sᶜ).Walk ⟨u, hu'⟩ ⟨a, ha'⟩) := by
  induction p with
  | nil => exact (hu hv).elim
  | @cons x y z hxy p' ih =>
    by_cases hy : y ∈ S
    · exact ⟨x, y, hu, hy, hxy, hu, hu, ⟨SimpleGraph.Walk.nil⟩⟩
    · obtain ⟨a, b, ha, hb, hab, hy', ha', ⟨q⟩⟩ := ih hy hv
      have hstep : (openSubgraphInduce d ω Sᶜ).Adj ⟨x, hu⟩ ⟨y, hy'⟩ := hxy
      exact ⟨a, b, ha, hb, hab, hu, ha', ⟨SimpleGraph.Walk.cons hstep q⟩⟩

/-- Last exit from a set `S`: any walk starting in `S` and ending outside `S` has a step leaving
`S` whose target is connected to the endpoint inside `Sᶜ`. -/
private lemma walk_last_exit {S : Set (Site d)} {ω : ConfigSpace (Sym2 (Site d))}
    {u v : Site d} (p : (openSubgraph d ω).Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ (a b : Site d), a ∈ S ∧ b ∉ S ∧ (openSubgraph d ω).Adj a b ∧
      b ∈ clusterInSet d Sᶜ ω v := by
  obtain ⟨b, a, hb, ha, hba, hv', hb', ⟨q⟩⟩ := walk_first_entry p.reverse hv hu
  exact ⟨a, b, ha, hb, hba.symm, ⟨hv', hb', ⟨q⟩⟩⟩

/-- Exit from a finite box `B` inside an induced open subgraph `openSubgraphInduce d ω A`. -/
private lemma walk_exit_box_in_set {A : Set (Site d)} {ω : ConfigSpace (Sym2 (Site d))}
    {L : ℕ} (hL : 1 ≤ L) {u v : ↥A}
    (p : (openSubgraphInduce d ω A).Walk u v)
    (huB : u.1 ∈ box d L) (hvB : v.1 ∉ box d L) :
    ∃ w : Site d, w ∈ vertexBoundary d L ∧ w ∈ clusterInSet d A ω u.1 := by
  induction p with
  | nil => exact (hvB huB).elim
  | @cons x y z hxy p' ih =>
    by_cases hyB : y.1 ∈ box d L
    · obtain ⟨w, hwB, ⟨_, hwA, hyw⟩⟩ := ih hyB hvB
      exact ⟨w, hwB, ⟨x.2, hwA, (SimpleGraph.Adj.reachable hxy).trans hyw⟩⟩
    · exact ⟨x.1, mem_vertexBoundary_of_exit L hL huB hyB hxy.1,
        ⟨x.2, x.2, SimpleGraph.Reachable.refl _⟩⟩

private lemma clusterInSet_eq_of_mem {A : Set (Site d)} {ω : ConfigSpace (Sym2 (Site d))}
    {x y : Site d} (hxy : y ∈ clusterInSet d A ω x) :
    clusterInSet d A ω y = clusterInSet d A ω x := by
  rcases hxy with ⟨hx, hy, hconn⟩
  ext z
  simp only [mem_clusterInSet]
  exact ⟨fun ⟨_, hz, hyz⟩ => ⟨hx, hz, hconn.trans hyz⟩,
    fun ⟨_, hz, hxz⟩ => ⟨hy, hz, hconn.symm.trans hxz⟩⟩

private lemma connected_of_mem_clusterInSet {A : Set (Site d)} {ω : ConfigSpace (Sym2 (Site d))}
    {x y : Site d} (h : y ∈ clusterInSet d A ω x) : Connected d ω x y := by
  rcases h with ⟨_, _, ⟨p⟩⟩
  let f : openSubgraphInduce d ω A →g openSubgraph d ω :=
    { toFun := Subtype.val
      map_rel' := fun huv => huv }
  exact ⟨p.map f⟩

private lemma connected_trans {ω : ConfigSpace (Sym2 (Site d))} {x y z : Site d}
    (h1 : Connected d ω x y) (h2 : Connected d ω y z) : Connected d ω x z :=
  SimpleGraph.Reachable.trans h1 h2

private lemma connected_symm {ω : ConfigSpace (Sym2 (Site d))} {x y : Site d}
    (h : Connected d ω x y) : Connected d ω y x :=
  SimpleGraph.Reachable.symm h

/-- Deterministic laminar-splitting bound: for `d ≥ 1`, `R : ℕ`, `m : ℕ`, and stride `S = 2 R + 3`,
the number of coarse grid centers `z ∈ B(m)` where `S • z` is a coarse encounter box of radius `R`
is at most the vertex boundary cardinality of `B(S * m + R + 1)`. -/
theorem card_coarseEncounter_le_boundary {d : ℕ} (R m : ℕ) (ω : ConfigSpace (Sym2 (Site d))) :
    open scoped Classical in
    let S : ℕ := 2 * R + 3
    let L : ℕ := S * m + R + 1
    let c : Site d → Site d := fun z k => (S : ℤ) * z k
    ((boxFinset d m).filter fun z => isCoarseEncounter d R ω (c z)).card ≤
      boxSV_boundaryCard d L := by
  classical
  intro S L c
  have hL1 : 1 ≤ L := by omega
  let X : Finset (Site d) := (vertexBoundary_finite d L).toFinset
  have hmemX : ∀ w : Site d, w ∈ X ↔ w ∈ vertexBoundary d L := fun w =>
    Set.Finite.mem_toFinset _
  have hXcard : X.card = boxSV_boundaryCard d L := rfl
  let I : Finset (Site d) := (boxFinset d m).filter fun z => isCoarseEncounter d R ω (c z)
  have hc_box_sub : ∀ z ∈ boxFinset d m, shiftedBox d R (c z) ⊆ box d (L - 1) := by
    intro z hz y hy k
    have hzk : (z k).natAbs ≤ m := (mem_boxFinset.mp hz) k
    have hyk : (y k - (S : ℤ) * z k).natAbs ≤ R := hy k
    have h1 : (y k).natAbs ≤ (y k - (S : ℤ) * z k).natAbs + ((S : ℤ) * z k).natAbs := by
      have heq : y k = (y k - (S : ℤ) * z k) + (S : ℤ) * z k := by ring
      conv_lhs => rw [heq]
      exact Int.natAbs_add_le _ _
    have h2 : ((S : ℤ) * z k).natAbs = S * (z k).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    have h3 : S * (z k).natAbs ≤ S * m := Nat.mul_le_mul_left S hzk
    omega
  have hc_not_bdry : ∀ z ∈ boxFinset d m, ∀ w ∈ X, w ∉ shiftedBox d R (c z) := by
    intro z hz w hwX hwB
    have hw_inner : w ∈ box d (L - 1) := hc_box_sub z hz hwB
    have hw_out : w ∉ box d (L - 1) := ((hmemX w).mp hwX).2
    exact hw_out hw_inner
  have hc_disj_box : ∀ z₁ z₂ : Site d, z₁ ≠ z₂ →
      Disjoint (shiftedBox d R (c z₁)) (shiftedBox d R (c z₂)) := by
    intro z₁ z₂ hne
    rw [Set.disjoint_left]
    intro y hy1 hy2
    apply hne
    funext k
    have h1 : (y k - (S : ℤ) * z₁ k).natAbs ≤ R := hy1 k
    have h2 : (y k - (S : ℤ) * z₂ k).natAbs ≤ R := hy2 k
    have h1z : -(R : ℤ) ≤ y k - (S : ℤ) * z₁ k ∧ y k - (S : ℤ) * z₁ k ≤ (R : ℤ) := by omega
    have h2z : -(R : ℤ) ≤ y k - (S : ℤ) * z₂ k ∧ y k - (S : ℤ) * z₂ k ≤ (R : ℤ) := by omega
    have hS : (S : ℤ) = 2 * (R : ℤ) + 3 := by dsimp only [S]; push_cast; ring
    by_contra hnek
    rcases lt_or_gt_of_ne hnek with hlt | hgt <;> nlinarith
  let branch : Site d → Site d → Finset (Site d) := fun z w =>
    X.filter fun u => u ∈ clusterInSet d (shiftedBox d R (c z))ᶜ ω w
  let P : Site d → Finset (Finset (Site d)) := fun z =>
    (X.filter fun w => Connected d ω (c z) w).image (branch z)
  have hex_bdry : ∀ z ∈ I, ∀ a : Site d, Connected d ω (c z) a →
      (clusterInSet d (shiftedBox d R (c z))ᶜ ω a).Infinite →
      ∃ w ∈ X, Connected d ω (c z) w ∧
        w ∈ clusterInSet d (shiftedBox d R (c z))ᶜ ω a := by
    intro z hz a hca hinf
    have hzbox : z ∈ boxFinset d m := (Finset.mem_filter.mp hz).1
    have haNot : a ∉ shiftedBox d R (c z) := by
      obtain ⟨_, ha', _, _⟩ := hinf.nonempty; exact ha'
    obtain ⟨p⟩ := hca
    obtain ⟨u, b, huB, _, hub, hb_in_a⟩ :=
      walk_last_exit p (self_mem_shiftedBox R (c z)) haNot
    have hb_boxL : b ∈ box d L := by
      have hu_in : u ∈ box d (L - 1) := hc_box_sub z hzbox huB
      have hadj : (hypercubicLattice d).Adj u b := hub.1
      rw [hypercubicLattice_adj] at hadj
      intro k
      have huk : (u k).natAbs ≤ L - 1 := hu_in k
      have hstep : (u k - b k).natAbs ≤ 1 := by
        have := Finset.single_le_sum (f := fun j => (u j - b j).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        omega
      omega
    have hinf_b : (clusterInSet d (shiftedBox d R (c z))ᶜ ω b).Infinite := by
      rw [clusterInSet_eq_of_mem hb_in_a]; exact hinf
    obtain ⟨y, hy_cl, hy_out⟩ := (hinf_b.sdiff (box_finite d L)).nonempty
    rcases hy_cl with ⟨hbC, hyC, ⟨q⟩⟩
    obtain ⟨w, hwB, hw_cl_b⟩ := walk_exit_box_in_set hL1 q hb_boxL hy_out
    have hw_cl_a : w ∈ clusterInSet d (shiftedBox d R (c z))ᶜ ω a := by
      rwa [clusterInSet_eq_of_mem hb_in_a] at hw_cl_b
    exact ⟨w, (hmemX w).mpr hwB,
      connected_trans ⟨p⟩ (connected_of_mem_clusterInSet hw_cl_a), hw_cl_a⟩
  have hcard3 : ∀ z ∈ I, 3 ≤ (P z).card := by
    intro z hz
    have hzbox : z ∈ boxFinset d m := (Finset.mem_filter.mp hz).1
    obtain ⟨_, a₀, a₁, a₂, hc0, hc1, hc2, hi0, hi1, hi2, hd01, hd02, hd12⟩ :=
      (Finset.mem_filter.mp hz).2
    obtain ⟨w₀, hw0X, hcw0, hw0a⟩ := hex_bdry z hz a₀ hc0 hi0
    obtain ⟨w₁, hw1X, hcw1, hw1a⟩ := hex_bdry z hz a₁ hc1 hi1
    obtain ⟨w₂, hw2X, hcw2, hw2a⟩ := hex_bdry z hz a₂ hc2 hi2
    have hbr_ne : ∀ {wi wj ai aj : Site d},
        wi ∈ X → wj ∈ X →
        wi ∈ clusterInSet d (shiftedBox d R (c z))ᶜ ω ai →
        wj ∈ clusterInSet d (shiftedBox d R (c z))ᶜ ω aj →
        Disjoint (clusterInSet d (shiftedBox d R (c z))ᶜ ω ai)
          (clusterInSet d (shiftedBox d R (c z))ᶜ ω aj) →
        branch z wi ≠ branch z wj := by
      intro wi wj ai aj hwiX _ hwi hwj hdisj heq
      have hwi_in : wi ∈ branch z wi :=
        Finset.mem_filter.mpr ⟨hwiX, ⟨hc_not_bdry z hzbox wi hwiX,
          hc_not_bdry z hzbox wi hwiX, SimpleGraph.Reachable.refl _⟩⟩
      rw [heq] at hwi_in
      have hwi_in_aj : wi ∈ clusterInSet d (shiftedBox d R (c z))ᶜ ω aj := by
        rw [← clusterInSet_eq_of_mem hwj]
        exact (Finset.mem_filter.mp hwi_in).2
      exact Set.disjoint_left.mp hdisj hwi hwi_in_aj
    have h01 : branch z w₀ ≠ branch z w₁ := hbr_ne hw0X hw1X hw0a hw1a hd01
    have h02 : branch z w₀ ≠ branch z w₂ := hbr_ne hw0X hw2X hw0a hw2a hd02
    have h12 : branch z w₁ ≠ branch z w₂ := hbr_ne hw1X hw2X hw1a hw2a hd12
    have hsub3 : ({branch z w₀, branch z w₁, branch z w₂} : Finset (Finset (Site d))) ⊆ P z := by
      intro W hW
      simp only [Finset.mem_insert, Finset.mem_singleton] at hW
      rcases hW with rfl | rfl | rfl
      · exact Finset.mem_image.mpr ⟨w₀, Finset.mem_filter.mpr ⟨hw0X, hcw0⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨w₁, Finset.mem_filter.mpr ⟨hw1X, hcw1⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨w₂, Finset.mem_filter.mpr ⟨hw2X, hcw2⟩, rfl⟩
    have hcard_tr :
        ({branch z w₀, branch z w₁, branch z w₂} : Finset (Finset (Site d))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h12]
      simp [h01, h02]
    exact hcard_tr ▸ Finset.card_le_card hsub3
  have hcard_le : I.card ≤ X.card := by
    apply card_laminar_three_splits_le X I P
    · intro z _ W hW
      rcases Finset.mem_image.mp hW with ⟨w, _, rfl⟩
      exact Finset.filter_subset _ _
    · intro z hz W hW
      rcases Finset.mem_image.mp hW with ⟨w, hw, rfl⟩
      have hwX : w ∈ X := (Finset.mem_filter.mp hw).1
      have hwNot : w ∉ shiftedBox d R (c z) := hc_not_bdry z (Finset.mem_filter.mp hz).1 w hwX
      exact ⟨w, Finset.mem_filter.mpr ⟨hwX, ⟨hwNot, hwNot, SimpleGraph.Reachable.refl _⟩⟩⟩
    · intro z _ W₁ hW₁ W₂ hW₂ hneW
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hW₁) with ⟨w₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hW₂) with ⟨w₂, _, rfl⟩
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have h1 : u ∈ clusterInSet d (shiftedBox d R (c z))ᶜ ω w₁ := (Finset.mem_filter.mp hu1).2
      have h2 : u ∈ clusterInSet d (shiftedBox d R (c z))ᶜ ω w₂ := (Finset.mem_filter.mp hu2).2
      have heq : clusterInSet d (shiftedBox d R (c z))ᶜ ω w₁ =
          clusterInSet d (shiftedBox d R (c z))ᶜ ω w₂ := by
        rw [← clusterInSet_eq_of_mem h1, clusterInSet_eq_of_mem h2]
      exact hneW (by dsimp only [branch]; rw [heq])
    · exact hcard3
    · intro z₁ hz₁ z₂ hz₂ hne12
      have hz1box : z₁ ∈ boxFinset d m := (Finset.mem_filter.mp hz₁).1
      have hz2box : z₂ ∈ boxFinset d m := (Finset.mem_filter.mp hz₂).1
      have hopen1 : isBoxAllOpen d R ω (c z₁) := (Finset.mem_filter.mp hz₁).2.1
      have hopen2 : isBoxAllOpen d R ω (c z₂) := (Finset.mem_filter.mp hz₂).2.1
      by_cases hconn12 : Connected d ω (c z₁) (c z₂)
      · right
        let B₁ := shiftedBox d R (c z₁)
        let B₂ := shiftedBox d R (c z₂)
        have hBdisj : Disjoint B₁ B₂ := hc_disj_box z₁ z₂ hne12
        have hbridge : ∀ (za zb : Site d),
            isBoxAllOpen d R ω (c za) → isBoxAllOpen d R ω (c zb) →
            Disjoint (shiftedBox d R (c za)) (shiftedBox d R (c zb)) →
            ∀ v : Site d, v ∉ shiftedBox d R (c zb) → Connected d ω (c zb) v →
              v ∉ clusterInSet d (shiftedBox d R (c zb))ᶜ ω (c za) →
              v ∈ clusterInSet d (shiftedBox d R (c za))ᶜ ω (c zb) := by
          intro za zb hopa hopb hdisjab v hvNotB hcbv hvNotU
          rcases connected_symm hcbv with ⟨p⟩
          obtain ⟨a, b, _, hbB, hab, hvC, haC, ⟨q⟩⟩ :=
            walk_first_entry p hvNotB (self_mem_shiftedBox R (c zb))
          have hsub_a_bc : shiftedBox d R (c za) ⊆ (shiftedBox d R (c zb))ᶜ :=
            fun _ hu => Set.disjoint_left.mp hdisjab hu
          have hsub_b_ac : shiftedBox d R (c zb) ⊆ (shiftedBox d R (c za))ᶜ :=
            fun _ hu => Set.disjoint_right.mp hdisjab hu
          have hq_avoids_a : ∀ r : ↥(shiftedBox d R (c zb))ᶜ, r ∈ q.support →
              r.1 ∉ shiftedBox d R (c za) := by
            intro r hr hrA
            have hvr : ConnectedWithin d ω (shiftedBox d R (c zb))ᶜ ⟨v, hvC⟩ r :=
              ⟨q.takeUntil r hr⟩
            have hra : ConnectedWithin d ω (shiftedBox d R (c zb))ᶜ r
                ⟨c za, hsub_a_bc (self_mem_shiftedBox R (c za))⟩ :=
              connectedWithin_mono_set ω hsub_a_bc
                (isBoxAllOpen_connectedWithin hopa hrA (self_mem_shiftedBox R (c za)))
            exact hvNotU ⟨hsub_a_bc (self_mem_shiftedBox R (c za)), hvC,
              (hvr.trans hra).symm⟩
          have hq_conn : ∀ {x y : ↥(shiftedBox d R (c zb))ᶜ}
              (rwalk : (openSubgraphInduce d ω (shiftedBox d R (c zb))ᶜ).Walk x y),
              (∀ t ∈ rwalk.support, t.1 ∉ shiftedBox d R (c za)) →
              ∃ (hx : x.1 ∉ shiftedBox d R (c za)) (hy : y.1 ∉ shiftedBox d R (c za)),
                ConnectedWithin d ω (shiftedBox d R (c za))ᶜ ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
            intro x y rwalk hrw
            induction rwalk with
            | nil =>
              have hx := hrw _ (SimpleGraph.Walk.start_mem_support _)
              exact ⟨hx, hx, SimpleGraph.Reachable.refl _⟩
            | @cons r s t hrs rw' ih =>
              have hr := hrw r (by simp)
              obtain ⟨hs, ht, hst⟩ := ih fun u hu => hrw u (by simp [hu])
              have hstep : (openSubgraphInduce d ω (shiftedBox d R (c za))ᶜ).Adj
                  ⟨r.1, hr⟩ ⟨s.1, hs⟩ := hrs
              exact ⟨hr, ht, (SimpleGraph.Adj.reachable hstep).trans hst⟩
          obtain ⟨hvNotA, haNotA, hva⟩ := hq_conn q hq_avoids_a
          have hbNotA : b ∉ shiftedBox d R (c za) := hsub_b_ac hbB
          have hzbNotA : c zb ∉ shiftedBox d R (c za) := hsub_b_ac (self_mem_shiftedBox R (c zb))
          have hstep_ab : ConnectedWithin d ω (shiftedBox d R (c za))ᶜ ⟨a, haNotA⟩ ⟨b, hbNotA⟩ :=
            SimpleGraph.Adj.reachable hab
          have hb_zb : ConnectedWithin d ω (shiftedBox d R (c za))ᶜ ⟨b, hbNotA⟩ ⟨c zb, hzbNotA⟩ :=
            connectedWithin_mono_set ω hsub_b_ac
              (isBoxAllOpen_connectedWithin hopb hbB (self_mem_shiftedBox R (c zb)))
          exact ⟨hzbNotA, hvNotA, ((hva.trans hstep_ab).trans hb_zb).symm⟩
        let U : Finset (Site d) := X.filter fun u => u ∈ clusterInSet d B₁ᶜ ω (c z₂)
        let V : Finset (Site d) := X.filter fun u => u ∈ clusterInSet d B₂ᶜ ω (c z₁)
        have hsubU : ∀ W ∈ P z₂, W ≠ V → W ⊆ U := by
          intro W hW hWV u hu
          rcases Finset.mem_image.mp hW with ⟨w, hw, rfl⟩
          have hcw : Connected d ω (c z₂) w := (Finset.mem_filter.mp hw).2
          have huX : u ∈ X := (Finset.mem_filter.mp hu).1
          have huw : u ∈ clusterInSet d B₂ᶜ ω w := (Finset.mem_filter.mp hu).2
          have hcu : Connected d ω (c z₂) u :=
            connected_trans hcw (connected_of_mem_clusterInSet huw)
          have huNotU2 : u ∉ clusterInSet d B₂ᶜ ω (c z₁) := by
            intro hu_in
            apply hWV
            have heq1 : clusterInSet d B₂ᶜ ω u = clusterInSet d B₂ᶜ ω (c z₁) :=
              clusterInSet_eq_of_mem hu_in
            have heq2 : clusterInSet d B₂ᶜ ω u = clusterInSet d B₂ᶜ ω w :=
              clusterInSet_eq_of_mem huw
            dsimp only [branch, V]; rw [← heq2, heq1]
          exact Finset.mem_filter.mpr ⟨huX, hbridge z₁ z₂ hopen1 hopen2 hBdisj u
            (hc_not_bdry z₂ hz2box u huX) hcu huNotU2⟩
        have hsubV : ∀ W ∈ P z₁, W ≠ U → W ⊆ V := by
          intro W hW hWU u hu
          rcases Finset.mem_image.mp hW with ⟨w, hw, rfl⟩
          have hcw : Connected d ω (c z₁) w := (Finset.mem_filter.mp hw).2
          have huX : u ∈ X := (Finset.mem_filter.mp hu).1
          have huw : u ∈ clusterInSet d B₁ᶜ ω w := (Finset.mem_filter.mp hu).2
          have hcu : Connected d ω (c z₁) u :=
            connected_trans hcw (connected_of_mem_clusterInSet huw)
          have huNotU1 : u ∉ clusterInSet d B₁ᶜ ω (c z₂) := by
            intro hu_in
            apply hWU
            have heq1 : clusterInSet d B₁ᶜ ω u = clusterInSet d B₁ᶜ ω (c z₂) :=
              clusterInSet_eq_of_mem hu_in
            have heq2 : clusterInSet d B₁ᶜ ω u = clusterInSet d B₁ᶜ ω w :=
              clusterInSet_eq_of_mem huw
            dsimp only [branch, U]; rw [← heq2, heq1]
          exact Finset.mem_filter.mpr ⟨huX, hbridge z₂ z₁ hopen2 hopen1 hBdisj.symm u
            (hc_not_bdry z₁ hz1box u huX) hcu huNotU1⟩
        have hU_mem : U ∈ P z₁ := by
          have h1lt : 1 < (P z₂).card := by have := hcard3 z₂ hz₂; omega
          obtain ⟨W₁, hW₁, W₂, hW₂, hneW⟩ := Finset.one_lt_card.mp h1lt
          have hex : ∃ W ∈ P z₂, W ≠ V := by
            by_cases h1 : W₁ = V
            · exact ⟨W₂, hW₂, fun h2 => hneW (h1.trans h2.symm)⟩
            · exact ⟨W₁, hW₁, h1⟩
          obtain ⟨W, hW, hWV⟩ := hex
          rcases Finset.mem_image.mp hW with ⟨w, hw, rfl⟩
          have hwX : w ∈ X := (Finset.mem_filter.mp hw).1
          have hww : w ∈ branch z₂ w :=
            Finset.mem_filter.mpr ⟨hwX, ⟨hc_not_bdry z₂ hz2box w hwX,
              hc_not_bdry z₂ hz2box w hwX, SimpleGraph.Reachable.refl _⟩⟩
          have hwU : w ∈ U := hsubU (branch z₂ w) hW hWV hww
          have hw_cl : w ∈ clusterInSet d B₁ᶜ ω (c z₂) := (Finset.mem_filter.mp hwU).2
          have hbr_eq : branch z₁ w = U := by
            dsimp only [branch, U]; rw [clusterInSet_eq_of_mem hw_cl]
          rw [← hbr_eq]
          exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr
            ⟨hwX, connected_trans hconn12 (Finset.mem_filter.mp hw).2⟩, rfl⟩
        have hV_mem : V ∈ P z₂ := by
          have h1lt : 1 < (P z₁).card := by have := hcard3 z₁ hz₁; omega
          obtain ⟨W₁, hW₁, W₂, hW₂, hneW⟩ := Finset.one_lt_card.mp h1lt
          have hex : ∃ W ∈ P z₁, W ≠ U := by
            by_cases h1 : W₁ = U
            · exact ⟨W₂, hW₂, fun h2 => hneW (h1.trans h2.symm)⟩
            · exact ⟨W₁, hW₁, h1⟩
          obtain ⟨W, hW, hWU⟩ := hex
          rcases Finset.mem_image.mp hW with ⟨w, hw, rfl⟩
          have hwX : w ∈ X := (Finset.mem_filter.mp hw).1
          have hww : w ∈ branch z₁ w :=
            Finset.mem_filter.mpr ⟨hwX, ⟨hc_not_bdry z₁ hz1box w hwX,
              hc_not_bdry z₁ hz1box w hwX, SimpleGraph.Reachable.refl _⟩⟩
          have hwV : w ∈ V := hsubV (branch z₁ w) hW hWU hww
          have hw_cl : w ∈ clusterInSet d B₂ᶜ ω (c z₁) := (Finset.mem_filter.mp hwV).2
          have hbr_eq : branch z₂ w = V := by
            dsimp only [branch, V]; rw [clusterInSet_eq_of_mem hw_cl]
          rw [← hbr_eq]
          exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr
            ⟨hwX, connected_trans (connected_symm hconn12) (Finset.mem_filter.mp hw).2⟩, rfl⟩
        exact ⟨U, hU_mem, V, hV_mem, hsubU, hsubV⟩
      · left
        intro U hU V hV
        rcases Finset.mem_image.mp hU with ⟨w₁, hw₁, rfl⟩
        rcases Finset.mem_image.mp hV with ⟨w₂, hw₂, rfl⟩
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        have h1 : Connected d ω (c z₁) u :=
          connected_trans (Finset.mem_filter.mp hw₁).2
            (connected_of_mem_clusterInSet (Finset.mem_filter.mp hu1).2)
        have h2 : Connected d ω (c z₂) u :=
          connected_trans (Finset.mem_filter.mp hw₂).2
            (connected_of_mem_clusterInSet (Finset.mem_filter.mp hu2).2)
        exact hconn12 (connected_trans h1 (connected_symm h2))
  exact hXcard ▸ hcard_le

/-- Translation invariance forces the coarse encounter box probability to vanish in every dimension
`d ≥ 1` and for every radius `R : ℕ`. -/
theorem measure_coarseEncounter_eq_zero {d : ℕ} (hd : 1 ≤ d) (R : ℕ)
    (μ : Measure (ConfigSpace (Sym2 (Site d)))) [IsProbabilityMeasure μ]
    (hti : IsTranslationInvariant (G := Multiplicative (Site d)) μ) :
    μ {ω | isCoarseEncounter d R ω (origin d)} = 0 := by
  let S : ℕ := 2 * R + 3
  let E0 : Set (ConfigSpace (Sym2 (Site d))) := {ω | isCoarseEncounter d R ω (origin d)}
  have hE0_meas : MeasurableSet E0 := measurableSet_isCoarseEncounter d R (origin d)
  let p : ℝ := μ.real E0
  have hp_nonneg : 0 ≤ p := measureReal_nonneg
  have hp_le_zero : p ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    let C : ℝ := 2 * (d : ℝ) * ((2 * (S : ℝ) + 2 * (R : ℝ) + 3) ^ (d - 1))
    let m : ℕ := max 1 (Nat.ceil (C / ε))
    have hm1 : 1 ≤ m := le_max_left _ _
    have hmR : (0 : ℝ) < (2 * (m : ℝ) + 1) := by positivity
    let L : ℕ := S * m + R + 1
    let c : Site d → Site d := fun z k => (S : ℤ) * z k
    have hmeas_c : ∀ z : Site d, MeasurableSet {ω | isCoarseEncounter d R ω (c z)} :=
      fun z => measurableSet_isCoarseEncounter d R (c z)
    have hprob_c_enn : ∀ z : Site d, μ {ω | isCoarseEncounter d R ω (c z)} = μ E0 := by
      intro z
      let g : Multiplicative (Site d) := Multiplicative.ofAdd (-c z)
      have hgz : g⁻¹ • origin d = c z := by
        ext k; simp [g, smul_site_apply, origin]
      have hpre : shift g ⁻¹' E0 = {ω | isCoarseEncounter d R ω (c z)} := by
        rw [shift_preimage_isCoarseEncounter, hgz]
      rw [← hpre, (hti g).measure_preimage hE0_meas.nullMeasurableSet]
    have hsum_le : ((boxFinset d m).card : ℝ) * p ≤ (boxSV_boundaryCard d L : ℝ) := by
      have hmeas_ind : ∀ z : Site d,
          Measurable (Set.indicator {ω | isCoarseEncounter d R ω (c z)} (fun _ => (1 : ℝ≥0∞))) :=
        fun z => Measurable.indicator measurable_const (hmeas_c z)
      have hlin : ∑ z ∈ boxFinset d m, μ {ω | isCoarseEncounter d R ω (c z)} =
          ∫⁻ ω, (∑ z ∈ boxFinset d m,
            Set.indicator {ω | isCoarseEncounter d R ω (c z)} (fun _ => (1 : ℝ≥0∞)) ω) ∂μ := by
        rw [MeasureTheory.lintegral_finsetSum _ fun z _ => hmeas_ind z]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [MeasureTheory.lintegral_indicator (hmeas_c z)]; simp
      have hpt : ∀ ω : ConfigSpace (Sym2 (Site d)),
          (∑ z ∈ boxFinset d m,
            Set.indicator {ω | isCoarseEncounter d R ω (c z)} (fun _ => (1 : ℝ≥0∞)) ω) ≤
          (boxSV_boundaryCard d L : ℝ≥0∞) := by
        intro ω
        classical
        have hsum_card :
            (∑ z ∈ boxFinset d m,
              Set.indicator {ω | isCoarseEncounter d R ω (c z)} (fun _ => (1 : ℝ≥0∞)) ω) =
            (((boxFinset d m).filter fun z => isCoarseEncounter d R ω (c z)).card : ℝ≥0∞) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hz : isCoarseEncounter d R ω (c z) <;> simp [Set.indicator, hz]
        rw [hsum_card]
        exact_mod_cast card_coarseEncounter_le_boundary R m ω
      have henn : ((boxFinset d m).card : ℝ≥0∞) * μ E0 ≤ (boxSV_boundaryCard d L : ℝ≥0∞) := by
        calc ((boxFinset d m).card : ℝ≥0∞) * μ E0
            = ∑ z ∈ boxFinset d m, μ {ω | isCoarseEncounter d R ω (c z)} := by
                simp [hprob_c_enn]
          _ = ∫⁻ ω, (∑ z ∈ boxFinset d m,
                Set.indicator {ω | isCoarseEncounter d R ω (c z)} (fun _ => (1 : ℝ≥0∞)) ω) ∂μ :=
              hlin
          _ ≤ ∫⁻ _ω, (boxSV_boundaryCard d L : ℝ≥0∞) ∂μ := lintegral_mono hpt
          _ = (boxSV_boundaryCard d L : ℝ≥0∞) := by simp
      have htoReal := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) henn
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, Measure.real, p] using htoReal
    have hvol : ((boxFinset d m).card : ℝ) = (2 * (m : ℝ) + 1) ^ d := by
      unfold boxFinset; rw [← boxSV_boxF_eq_toFinset, boxSV_card_boxF]; push_cast; ring
    have hL1 : 1 ≤ L := by omega
    have hbdry_le : (boxSV_boundaryCard d L : ℝ) ≤ 2 * (d : ℝ) * (2 * (L : ℝ) + 1) ^ (d - 1) := by
      have hbR : (boxSV_boundaryCard d L : ℝ) =
          (2 * (L : ℝ) + 1) ^ d - (2 * (L : ℝ) - 1) ^ d := by
        rw [boxSV_boundary_card d L hL1]
        have hle : (2 * L - 1) ^ d ≤ (2 * L + 1) ^ d := Nat.pow_le_pow_left (by omega) d
        rw [Nat.cast_sub hle]
        congr 1
        · push_cast; ring
        · have hsub1 : ((2 * L - 1 : ℕ) : ℝ) = 2 * (L : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ 2 * L)]; push_cast; ring
          rw [← hsub1]; push_cast; ring_nf
      rw [hbR]
      have hLR : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
      have hsub := boxSV_pow_sub_pow_le (2 * (L : ℝ) + 1) (2 * (L : ℝ) - 1)
        (by linarith) (by linarith) d
      calc (2 * (L : ℝ) + 1) ^ d - (2 * (L : ℝ) - 1) ^ d
          ≤ ((2 * (L : ℝ) + 1) - (2 * (L : ℝ) - 1)) * ((d : ℝ) * (2 * (L : ℝ) + 1) ^ (d - 1)) :=
            hsub
        _ = 2 * (d : ℝ) * (2 * (L : ℝ) + 1) ^ (d - 1) := by ring
    have hL_lin : 2 * (L : ℝ) + 1 ≤ (2 * (S : ℝ) + 2 * (R : ℝ) + 3) * (2 * (m : ℝ) + 1) := by
      have hLcast : (L : ℝ) = (S : ℝ) * (m : ℝ) + (R : ℝ) + 1 := by
        dsimp only [L]; push_cast; ring
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      rw [hLcast]; nlinarith
    have hpow_le : (2 * (L : ℝ) + 1) ^ (d - 1) ≤
        ((2 * (S : ℝ) + 2 * (R : ℝ) + 3) ^ (d - 1)) * (2 * (m : ℝ) + 1) ^ (d - 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hL_lin _
    have hbound : (boxSV_boundaryCard d L : ℝ) ≤ C * (2 * (m : ℝ) + 1) ^ (d - 1) := by
      calc (boxSV_boundaryCard d L : ℝ)
          ≤ 2 * (d : ℝ) * (2 * (L : ℝ) + 1) ^ (d - 1) := hbdry_le
        _ ≤ 2 * (d : ℝ) * (((2 * (S : ℝ) + 2 * (R : ℝ) + 3) ^ (d - 1)) *
              (2 * (m : ℝ) + 1) ^ (d - 1)) := by gcongr
        _ = C * (2 * (m : ℝ) + 1) ^ (d - 1) := by dsimp only [C]; ring
    have hpow_split : (2 * (m : ℝ) + 1) ^ d = (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 1) ^ (d - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hpm : (2 * (m : ℝ) + 1) * p ≤ C := by
      have h1 : (2 * (m : ℝ) + 1) ^ (d - 1) * ((2 * (m : ℝ) + 1) * p) ≤
          (2 * (m : ℝ) + 1) ^ (d - 1) * C := by
        calc (2 * (m : ℝ) + 1) ^ (d - 1) * ((2 * (m : ℝ) + 1) * p)
            = ((boxFinset d m).card : ℝ) * p := by rw [hvol, hpow_split]; ring
          _ ≤ (boxSV_boundaryCard d L : ℝ) := hsum_le
          _ ≤ C * (2 * (m : ℝ) + 1) ^ (d - 1) := hbound
          _ = (2 * (m : ℝ) + 1) ^ (d - 1) * C := mul_comm _ _
      exact le_of_mul_le_mul_left h1 (by positivity)
    have hm_ge : C / ε ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (C / ε)))
    have hC_le : C ≤ (2 * (m : ℝ) + 1) * ε := by
      have h1 : C ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp hm_ge
      nlinarith
    have h2 : (2 * (m : ℝ) + 1) * p ≤ (2 * (m : ℝ) + 1) * ε := hpm.trans hC_le
    exact le_of_mul_le_mul_left h2 hmR
  have hp0 : p = 0 := le_antisymm hp_le_zero hp_nonneg
  change μ.real E0 = 0 at hp0
  rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hp0
  exact hp0.resolve_right (measure_ne_top μ E0)

end CoarseCount

/-! ## D. Insertion-only Burton–Keane uniqueness theorem -/

section Uniqueness

variable {d : ℕ}

/-- All unordered pairs with both endpoints in `box d R`. -/
private noncomputable def cbkBoxPairs (d R : ℕ) : Finset (Sym2 (Site d)) :=
  (boxFinset d R ×ˢ boxFinset d R).image fun p => s(p.1, p.2)

private lemma mk_mem_cbkBoxPairs {R : ℕ} {a b : Site d} (ha : a ∈ box d R) (hb : b ∈ box d R) :
    s(a, b) ∈ cbkBoxPairs d R :=
  Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨mem_boxFinset.mpr ha,
    mem_boxFinset.mpr hb⟩, rfl⟩

/-- Event that at least three distinct infinite open clusters intersect `box d R`. -/
private def threeMeetBox (d R : ℕ) : Set (ConfigSpace (Sym2 (Site d))) :=
  {ω | ∃ x₀ x₁ x₂ : Site d,
    x₀ ∈ box d R ∧ x₁ ∈ box d R ∧ x₂ ∈ box d R ∧
    (cluster d ω x₀).Infinite ∧ (cluster d ω x₁).Infinite ∧ (cluster d ω x₂).Infinite ∧
    cluster d ω x₀ ≠ cluster d ω x₁ ∧
    cluster d ω x₀ ≠ cluster d ω x₂ ∧
    cluster d ω x₁ ≠ cluster d ω x₂}

private lemma top_subset_iUnion_threeMeetBox :
    {ω : ConfigSpace (Sym2 (Site d)) | numInfiniteClusters d ω = ⊤} ⊆
      ⋃ R : ℕ, threeMeetBox d R := by
  intro ω hω
  have hinf : (infiniteClusters d ω).Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    have hlt : (infiniteClusters d ω).encard < ⊤ := Set.encard_lt_top_iff.mpr hfin
    exact hlt.ne hω
  obtain ⟨C₀, hC₀⟩ := hinf.nonempty
  obtain ⟨C₁, hC₁, h01⟩ := (hinf.sdiff (Set.finite_singleton C₀)).nonempty
  obtain ⟨C₂, hC₂, h02_12⟩ :=
    (hinf.sdiff ((Set.finite_singleton C₀).union (Set.finite_singleton C₁))).nonempty
  have hne01 : C₀ ≠ C₁ := fun h => h01 (by simp [h])
  have hne02 : C₀ ≠ C₂ := fun h => h02_12 (by simp [h])
  have hne12 : C₁ ≠ C₂ := fun h => h02_12 (by simp [h])
  rcases hC₀ with ⟨hi0, x₀, rfl⟩
  rcases hC₁ with ⟨hi1, x₁, rfl⟩
  rcases hC₂ with ⟨hi2, x₂, rfl⟩
  obtain ⟨R, hR⟩ := finite_subset_box ({x₀, x₁, x₂} : Set (Site d)) (Set.toFinite _)
  exact Set.mem_iUnion.mpr ⟨R, x₀, x₁, x₂, hR (by simp), hR (by simp), hR (by simp),
    hi0, hi1, hi2, hne01, hne02, hne12⟩

private lemma threeMeetBox_subset_forceOpen_coarseEncounter (R : ℕ) :
    threeMeetBox d R ⊆
      (fun ω => forceOpenFinset (cbkBoxPairs d R) ω) ⁻¹'
        {ω | isCoarseEncounter d R ω (origin d)} := by
  rintro ω ⟨x₀, x₁, x₂, hx0, hx1, hx2, hi0, hi1, hi2, h01, h02, h12⟩
  let ω' := forceOpenFinset (cbkBoxPairs d R) ω
  have hopen : isBoxAllOpen d R ω' (origin d) := by
    intro y z hy hz _
    rw [shiftedBox_origin] at hy hz
    exact forceOpenFinset_of_mem (mk_mem_cbkBoxPairs hy hz) ω
  have hEq_out : ∀ {u v : Site d}, (u ∉ box d R ∨ v ∉ box d R) → ω' s(u, v) = ω s(u, v) := by
    intro u v hout
    have hnot : s(u, v) ∉ cbkBoxPairs d R := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨⟨a, b⟩, hab, heq⟩
      have ha : a ∈ box d R := mem_boxFinset.mp (Finset.mem_product.mp hab).1
      have hb : b ∈ box d R := mem_boxFinset.mp (Finset.mem_product.mp hab).2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hout.elim (· ha) (· hb)
      · exact hout.elim (· hb) (· ha)
    exact forceOpenFinset_of_notMem hnot ω
  have hcl_out_eq : ∀ a : Site d,
      clusterInSet d (box d R)ᶜ ω' a = clusterInSet d (box d R)ᶜ ω a := by
    intro a
    have hind : openSubgraphInduce d ω' (box d R)ᶜ = openSubgraphInduce d ω (box d R)ᶜ := by
      ext u v
      simp only [openSubgraphInduce, SimpleGraph.comap_adj, openSubgraph_adj,
        Function.Embedding.subtype_apply]
      exact and_congr Iff.rfl (by rw [hEq_out (Or.inl u.2)])
    ext y
    simp only [mem_clusterInSet, ConnectedWithin, hind]
  have hex_branch : ∀ x : Site d, x ∈ box d R → (cluster d ω x).Infinite →
      ∃ a : Site d, Connected d ω' (origin d) a ∧
        (clusterInSet d (box d R)ᶜ ω' a).Infinite ∧
        clusterInSet d (box d R)ᶜ ω' a ⊆ cluster d ω x := by
    intro x hx hinf
    let outerNbr : Set (Site d) :=
      {a | a ∉ box d R ∧ ∃ u ∈ box d R, (hypercubicLattice d).Adj u a}
    have houter_fin : outerNbr.Finite := by
      have hsub : outerNbr ⊆ box d (R + 1) := by
        rintro a ⟨_, u, hu, hadj⟩ k
        rw [hypercubicLattice_adj] at hadj
        have huk : (u k).natAbs ≤ R := hu k
        have hstep : (u k - a k).natAbs ≤ 1 := by
          have := Finset.single_le_sum (f := fun j => (u j - a j).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
          omega
        omega
      exact (box_finite d (R + 1)).subset hsub
    let outerGood : Set (Site d) :=
      {a ∈ outerNbr | ∃ u ∈ box d R, (openSubgraph d ω).Adj u a ∧ Connected d ω x u}
    have hgood_fin : outerGood.Finite := houter_fin.subset fun _ h => h.1
    have hcov : cluster d ω x \ box d R ⊆ ⋃ a ∈ outerGood, clusterInSet d (box d R)ᶜ ω a := by
      rintro y ⟨hyC, hyNot⟩
      rcases mem_cluster.mp hyC with ⟨p⟩
      obtain ⟨u, b, huB, hbNot, hub, hby⟩ := walk_last_exit p hx hyNot
      have hcu : Connected d ω x u := by
        have hbu : Connected d ω b u := SimpleGraph.Adj.reachable hub.symm
        have hcy : Connected d ω x y := mem_cluster.mp hyC
        have hyb : Connected d ω y b := connected_of_mem_clusterInSet hby
        exact connected_trans (connected_trans hcy hyb) hbu
      have hb_good : b ∈ outerGood := ⟨⟨hbNot, u, huB, hub.1⟩, u, huB, hub, hcu⟩
      have hy_in_b : y ∈ clusterInSet d (box d R)ᶜ ω b := by
        rw [clusterInSet_eq_of_mem hby]
        exact ⟨hyNot, hyNot, SimpleGraph.Reachable.refl _⟩
      exact Set.mem_biUnion hb_good hy_in_b
    have hdiff_inf : (cluster d ω x \ box d R).Infinite := hinf.sdiff (box_finite d R)
    have hunion_inf : (⋃ a ∈ outerGood, clusterInSet d (box d R)ᶜ ω a).Infinite :=
      hdiff_inf.mono hcov
    have hex_a : ∃ a ∈ outerGood, (clusterInSet d (box d R)ᶜ ω a).Infinite := by
      by_contra hall
      push Not at hall
      exact hunion_inf (hgood_fin.biUnion fun a ha => hall a ha)
    obtain ⟨a, ⟨⟨haNot, _⟩, u, huB, hub, hcu⟩, hinf_a⟩ := hex_a
    refine ⟨a, ?_, ?_, ?_⟩
    · have h0u_within : ConnectedWithin d ω' (shiftedBox d R (origin d))
          ⟨origin d, self_mem_shiftedBox R (origin d)⟩
          ⟨u, by rwa [shiftedBox_origin]⟩ :=
        isBoxAllOpen_connectedWithin hopen (self_mem_shiftedBox R (origin d))
          (by rwa [shiftedBox_origin])
      have h0u : Connected d ω' (origin d) u :=
        connected_of_mem_clusterInSet ⟨self_mem_shiftedBox R (origin d),
          by rwa [shiftedBox_origin], h0u_within⟩
      have hua : (openSubgraph d ω').Adj u a :=
        ⟨hub.1, by rw [hEq_out (Or.inr haNot)]; exact hub.2⟩
      exact connected_trans h0u (SimpleGraph.Adj.reachable hua)
    · rwa [hcl_out_eq]
    · rw [hcl_out_eq]
      intro y hy
      exact mem_cluster.mpr (connected_trans
        (connected_trans hcu (SimpleGraph.Adj.reachable hub))
        (connected_of_mem_clusterInSet hy))
  obtain ⟨a₀, hc0, hi0', hsub0⟩ := hex_branch x₀ hx0 hi0
  obtain ⟨a₁, hc1, hi1', hsub1⟩ := hex_branch x₁ hx1 hi1
  obtain ⟨a₂, hc2, hi2', hsub2⟩ := hex_branch x₂ hx2 hi2
  have hdisj_cl : ∀ {u v : Site d}, cluster d ω u ≠ cluster d ω v →
      Disjoint (cluster d ω u) (cluster d ω v) := by
    intro u v hne
    rw [Set.disjoint_left]
    intro z hzu hzv
    exact hne (cluster_eq_of_connected
      (connected_trans (mem_cluster.mp hzu) (connected_symm (mem_cluster.mp hzv))))
  refine ⟨hopen, a₀, a₁, a₂, hc0, hc1, hc2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [shiftedBox_origin]
  · rwa [shiftedBox_origin]
  · rwa [shiftedBox_origin]
  · rw [shiftedBox_origin]; exact (hdisj_cl h01).mono hsub0 hsub1
  · rw [shiftedBox_origin]; exact (hdisj_cl h02).mono hsub0 hsub2
  · rw [shiftedBox_origin]; exact (hdisj_cl h12).mono hsub1 hsub2

/-- **Insertion-only Burton–Keane uniqueness theorem:** for every `d ≥ 1` and every ergodic
probability measure `μ` on `ConfigSpace (Sym2 (Site d))` satisfying `HasFiniteEnergyMerge μ` (no
deletion tolerance required), there is almost surely at most one infinite open cluster:
`μ (atLeastTwoInfinite d) = 0`. -/
theorem burton_keane_of_ergodic_merge {d : ℕ} (hd : 1 ≤ d)
    (μ : Measure (ConfigSpace (Sym2 (Site d)))) [IsProbabilityMeasure μ]
    (herg : IsErgodic (G := Multiplicative (Site d)) μ)
    (hfe : HasFiniteEnergyMerge μ) :
    μ (atLeastTwoInfinite d) = 0 := by
  refine merge_event_null μ herg hfe ?_ (fun k hk2 _ hk => exists_mergeWitness_pos μ k hk2 hk)
  intro k hk htop
  subst htop
  have hexR : ∃ R : ℕ, 0 < μ (threeMeetBox d R) := by
    by_contra hall
    push Not at hall
    have hall0 : ∀ R : ℕ, μ (threeMeetBox d R) = 0 := fun R => le_antisymm (hall R) bot_le
    have hunion0 : μ (⋃ R : ℕ, threeMeetBox d R) = 0 := by
      refine le_antisymm ?_ bot_le
      calc μ (⋃ R : ℕ, threeMeetBox d R) ≤ ∑' R, μ (threeMeetBox d R) := measure_iUnion_le _
        _ = 0 := by simp [hall0]
    have hle : μ {ω | numInfiniteClusters d ω = ⊤} ≤ μ (⋃ R : ℕ, threeMeetBox d R) :=
      measure_mono top_subset_iUnion_threeMeetBox
    rw [hk, hunion0] at hle
    exact absurd hle (by norm_num)
  obtain ⟨R, hRpos⟩ := hexR
  have hnull : μ {ω | isCoarseEncounter d R ω (origin d)} = 0 :=
    measure_coarseEncounter_eq_zero hd R μ herg.isTranslationInvariant
  have hpush0 : (μ.map (fun ω => forceOpenFinset (cbkBoxPairs d R) ω))
      {ω | isCoarseEncounter d R ω (origin d)} = 0 :=
    hfe (cbkBoxPairs d R) hnull
  rw [Measure.map_apply (measurable_forceOpenFinset (cbkBoxPairs d R))
    (measurableSet_isCoarseEncounter d R (origin d))] at hpush0
  have hle : μ (threeMeetBox d R) ≤
      μ ((fun ω => forceOpenFinset (cbkBoxPairs d R) ω) ⁻¹'
        {ω | isCoarseEncounter d R ω (origin d)}) :=
    measure_mono (threeMeetBox_subset_forceOpen_coarseEncounter R)
  rw [hpush0] at hle
  exact absurd (le_antisymm hle bot_le) hRpos.ne'

/-- Corollary: under the same insertion-only hypotheses, `numInfiniteClusters d ω ≤ 1` a.s. -/
theorem numInfiniteClusters_le_one_ae_of_ergodic_merge {d : ℕ} (hd : 1 ≤ d)
    (μ : Measure (ConfigSpace (Sym2 (Site d)))) [IsProbabilityMeasure μ]
    (herg : IsErgodic (G := Multiplicative (Site d)) μ)
    (hfe : HasFiniteEnergyMerge μ) :
    ∀ᵐ ω ∂μ, numInfiniteClusters d ω ≤ 1 := by
  have hnull := burton_keane_of_ergodic_merge hd μ herg hfe
  rw [ae_iff]
  have heq : {ω | ¬ numInfiniteClusters d ω ≤ 1} = atLeastTwoInfinite d := by
    ext ω
    simp only [Set.mem_ofPred_eq, atLeastTwoInfinite, not_le]
    exact ⟨fun h => Order.add_one_le_of_lt h, fun h => lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) h⟩
  rwa [heq]

end Uniqueness

end Percolation
end StatMech
