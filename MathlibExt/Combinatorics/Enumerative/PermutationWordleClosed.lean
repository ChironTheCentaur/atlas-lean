/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.PermutationWordle
import all MathlibExt.Combinatorics.Enumerative.PermutationWordleDerangements
import Mathlib.Data.Fintype.Powerset
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.SetTheory.Cardinal.Finite
import MathlibExt.Combinatorics.Enumerative.PermutationWordleFirstCorrectOne
import MathlibExt.Combinatorics.Enumerative.PermutationWordleFirstCorrectThree
import MathlibExt.Combinatorics.Enumerative.PermutationWordleFirstCorrectTwo

/-!
# Extremal three-guess counts for inductive permutation Wordle strategies

Proves all 4 remaining wanted results from Aurora Hiveley (2026) in
`WantedExt.Combinatorics.Enumerative.PermutationWordleWanted`:

1. `card_solvedIn_three_firstCorrectAt_two_lt` (Theorem 13)
2. `permWordleCoeff_three_lt_cyclicShift` (Theorem 7)
3. `card_firstCorrectAt_two_cyclicShiftLeft_lt` (Theorem 16)
4. `permWordleCoeff_three_cyclicShiftLeft_lt` (Theorem 14)

## References

* Aurora Hiveley, *Experimenting with Permutation Wordle*, Journal of Integer Sequences 29
  (2026), Article 26.1.7.
-/

set_option autoImplicit false

namespace MetaMathlibExt

@[expose] public section

namespace permutationWordleExtremal

open Finset
open card_derangements_solvedIn_three_cyclicShift
  (shift shift_mem_ne shift_index shift_outside next_index rotate_ne two_step)

variable {n : ℕ}

private def third (σ : Equiv.Perm (Fin n)) (I : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  (shift I).symm.trans σ

private def misses (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => σ i ≠ π i

private noncomputable def goodSets (σ : Equiv.Perm (Fin n)) : Finset (Finset (Fin n)) := by
  classical
  exact univ.filter fun I => 2 ≤ I.card ∧ I.card < n ∧ ∀ i ∈ I, σ i ≠ shift I i

private noncomputable def midSets (n : ℕ) : Finset (Finset (Fin n)) := by
  classical
  exact univ.filter fun I => 2 ≤ I.card ∧ I.card < n

private noncomputable def indepSets (σ : Equiv.Perm (Fin n)) : Finset (Finset (Fin n)) := by
  classical
  exact (midSets n).filter fun I => ∀ i ∈ I, σ i ∉ I

private theorem cycle_pow_ne {σ : Equiv.Perm (Fin n)} (hcyc : σ.IsCycle)
    (hsupp : σ.support = univ) (i : Fin n) {k : ℕ} (hk : 0 < k) (hkn : k < n) :
    (σ ^ k) i ≠ i := by
  have hcycle : σ.IsCycleOn (↑(univ : Finset (Fin n)) : Set (Fin n)) := by
    have hset : (↑σ.support : Set (Fin n)) = {x | σ x ≠ x} := by
      ext x
      simp only [mem_coe, Equiv.Perm.mem_support, Set.mem_ofPred_eq]
    rw [← hsupp, hset]
    exact hcyc.isCycleOn
  intro h
  apply Nat.not_dvd_of_pos_of_lt hk hkn
  simpa using (hcycle.pow_apply_eq (mem_univ i)).mp h

private theorem cycle_pow_card {σ : Equiv.Perm (Fin n)} (hcyc : σ.IsCycle)
    (hsupp : σ.support = univ) (i : Fin n) : (σ ^ n) i = i := by
  have hcycle : σ.IsCycleOn (↑(univ : Finset (Fin n)) : Set (Fin n)) := by
    have hset : (↑σ.support : Set (Fin n)) = {x | σ x ≠ x} := by
      ext x
      simp only [mem_coe, Equiv.Perm.mem_support, Set.mem_ofPred_eq]
    rw [← hsupp, hset]
    exact hcyc.isCycleOn
  exact (hcycle.pow_apply_eq (mem_univ i)).mpr (by simp)

private theorem misses_third (σ : Equiv.Perm (Fin n)) (I : Finset (Fin n)) (hI : 2 ≤ I.card) :
    misses σ (third σ I) = I := by
  ext i
  simp only [misses, mem_filter, mem_univ, true_and, third, Equiv.trans_apply,
    ne_eq, Equiv.apply_eq_iff_eq, eq_comm (a := i), Equiv.symm_apply_eq]
  by_cases hi : i ∈ I
  · simpa [hi, eq_comm] using (shift_mem_ne I hI hi).2
  · simp [hi, shift_outside I hi]

private theorem derangement_third_iff {σ : Equiv.Perm (Fin n)} (hσ : ∀ i, σ i ≠ i)
    (I : Finset (Fin n)) :
    (∀ j, third σ I j ≠ j) ↔ ∀ i ∈ I, σ i ≠ shift I i := by
  have hfix (i : Fin n) : third σ I (shift I i) = σ i := by simp [third]
  constructor
  · intro hd i _ heq
    exact hd (shift I i) (by rw [hfix, heq])
  · intro h j hj
    obtain ⟨i, rfl⟩ := (shift I).surjective j
    rw [hfix] at hj
    by_cases hi : i ∈ I
    · exact h i hi hj
    · exact hσ i (hj.trans (shift_outside I hi))

private theorem card_firstCorrectAt_two_eq_good (hn : 4 ≤ n) (S : (m : ℕ) → Equiv.Perm (Fin m))
    (hS : IsInductivePermWordleStrategy n S) :
    Nat.card {π : Equiv.Perm (Fin n) //
        PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π 2} =
      (goodSets (S n)⁻¹).card := by
  classical
  let σ : Equiv.Perm (Fin n) := (S n)⁻¹
  have hσ_cyc : σ.IsCycle := hS.2.1.inv
  have hσ_supp : σ.support = univ := by
    rw [Equiv.Perm.support_inv]
    exact hS.2.2
  have hσ_ne (i : Fin n) : σ i ≠ i := by
    simpa [pow_one] using cycle_pow_ne hσ_cyc hσ_supp i (k := 1) (by decide) (by omega)
  have hthird (π : Equiv.Perm (Fin n)) (hπ : ∀ i, π i ≠ i) (hI : (misses σ π).card < n) :
      permWordleGuess S π 2 = ⇑(third σ (misses σ π)) := by
    rw [permWordleGuess_succ S π 1, permWordleGuess_one_of_forall_ne S π hπ]
    change permuteAlong (misses σ π) rfl (S _) σ = _
    rw [hS.1 _ hI]
    funext i
    by_cases hi : i ∈ misses σ π
    · simp [third, permuteAlong, shift, hi, Equiv.Perm.extendDomain_symm,
        Equiv.Perm.extendDomain_apply_subtype _ _ hi]
    · simp [third, permuteAlong, shift, hi, Equiv.Perm.extendDomain_symm,
        Equiv.Perm.extendDomain_apply_not_subtype _ _ hi]
  have hgame (π : Equiv.Perm (Fin n)) :
      (PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π 2) ↔
        (∀ i, π i ≠ i) ∧ (misses σ π).card < n ∧ 2 ≤ (misses σ π).card ∧
          third σ (misses σ π) = π := by
    change ((1 ≤ 3 ∧ permWordleGuess S π 2 = ⇑π ∧ ∀ j < 2, permWordleGuess S π j ≠ ⇑π) ∧
      1 ≤ 2 ∧ (∃ k, permWordleGuess S π 1 k = π k) ∧
      ∀ j < 1, ∀ k, permWordleGuess S π j k ≠ π k) ↔ _
    have hcard : (misses σ π).card < n ↔ ∃ k, σ k = π k := by
      simpa [eq_univ_iff_forall, misses] using (misses σ π).card_lt_iff_ne_univ
    constructor
    · rintro ⟨⟨_, h₃, hearly⟩, _, ⟨k, hk⟩, h₁⟩
      have hd (i : Fin n) : π i ≠ i := (h₁ 0 (by decide) i).symm
      have h₂ : permWordleGuess S π 1 = ⇑σ := permWordleGuess_one_of_forall_ne S π hd
      have hlt := hcard.mpr ⟨k, (congrFun h₂ k).symm.trans hk⟩
      refine ⟨hd, hlt, ?_, Equiv.coe_inj.mp ((hthird π hd hlt).symm.trans h₃)⟩
      have hs : misses σ π = Equiv.Perm.support (σ.symm * π) := by
        ext i
        simp only [misses, mem_filter, mem_univ, true_and, Equiv.Perm.mem_support,
          Equiv.Perm.mul_apply, ne_eq]
        rw [σ.symm_apply_eq, eq_comm]
      rw [hs]
      apply Equiv.Perm.two_le_card_support_of_ne_one
      intro he
      apply hearly 1 (by decide)
      rw [h₂]
      funext i
      exact (σ.symm_apply_eq.mp (Equiv.congr_fun he i)).symm
    · rintro ⟨hd, hlt, hsize, hπ⟩
      have h₂ : permWordleGuess S π 1 = ⇑σ := permWordleGuess_one_of_forall_ne S π hd
      obtain ⟨k, hk⟩ := hcard.mp hlt
      refine ⟨⟨by decide, (hthird π hd hlt).trans (congrArg DFunLike.coe hπ), ?_⟩,
        by decide, ⟨k, (congrFun h₂ k).trans hk⟩, ?_⟩
      · intro j hj he
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
        · exact hd ⟨0, by omega⟩ (congrFun he _).symm
        · obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (misses σ π).card by omega)
          exact (mem_filter.mp hi).2 (congrFun (h₂.symm.trans he) i)
      · intro j hj i
        obtain rfl : j = 0 := by omega
        exact (hd i).symm
  let e : {π : Equiv.Perm (Fin n) // PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π 2} ≃
      {I : Finset (Fin n) // I ∈ goodSets σ} := {
    toFun := fun π => by
      obtain ⟨hd, hlt, hsize, heq⟩ := (hgame π.val).mp π.property
      refine ⟨misses σ π.val, ?_⟩
      simp only [goodSets, mem_filter, mem_univ, true_and]
      exact ⟨hsize, hlt, (derangement_third_iff hσ_ne _).mp (by rwa [heq])⟩
    invFun := fun I => by
      have hI := I.property
      simp only [goodSets, mem_filter, mem_univ, true_and] at hI
      obtain ⟨hsize, hlt, hgood⟩ := hI
      refine ⟨third σ I.val, (hgame _).mpr ⟨(derangement_third_iff hσ_ne _).mpr hgood, ?_⟩⟩
      rw [misses_third σ I.val hsize]
      exact ⟨hlt, hsize, rfl⟩
    left_inv := fun π => Subtype.ext ((hgame π.val).mp π.property).2.2.2
    right_inv := fun I => by
      have hI := I.property
      simp only [goodSets, mem_filter, mem_univ, true_and] at hI
      exact Subtype.ext (misses_third σ I.val hI.1) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem shift_of_finRotate_mem {I : Finset (Fin n)} {a b : Fin n}
    (ha : a ∈ I) (hb : b ∈ I) (hab : finRotate n a = b) :
    shift I a = b := by
  let e := I.orderEmbOfFin rfl
  obtain ⟨u, rfl⟩ : a ∈ Set.range e := I.range_orderEmbOfFin rfl ▸ ha
  obtain ⟨v, rfl⟩ : b ∈ Set.range e := I.range_orderEmbOfFin rfl ▸ hb
  rw [shift_index, next_index e u v hab]

private theorem shift_triple_of_step {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hstep : finRotate n a = b) :
    shift ({a, b, c} : Finset (Fin n)) a = b ∧
    shift ({a, b, c} : Finset (Fin n)) b = c ∧
    shift ({a, b, c} : Finset (Fin n)) c = a := by
  let J : Finset (Fin n) := {a, b, c}
  have hcard : J.card = 3 := by
    simp [J, hab, hac, hbc]
  have h1 : shift J a = b := shift_of_finRotate_mem (by simp [J]) (by simp [J]) hstep
  have h2_mem := (shift_mem_ne J (by omega) (show b ∈ J by simp [J])).1
  have h2_ne := (shift_mem_ne J (by omega) (show b ∈ J by simp [J])).2
  have h2_ne_a : shift J b ≠ a := by
    intro hba
    let e := J.orderEmbOfFin rfl
    obtain ⟨u, hu⟩ : a ∈ Set.range e := J.range_orderEmbOfFin rfl ▸ (show a ∈ J by simp [J])
    have h1' : shift J (e u) = b := hu ▸ h1
    have h2' : shift J (shift J (e u)) = e u := by rw [h1', hba, hu]
    rw [shift_index, shift_index] at h2'
    have hrot := e.injective h2'
    have hle := two_step u hrot
    omega
  have h2 : shift J b = c := by
    simp only [J, mem_insert, mem_singleton] at h2_mem
    rcases h2_mem with h | h | h
    · exact (h2_ne_a h).elim
    · exact (h2_ne h).elim
    · exact h
  have h3_mem := (shift_mem_ne J (by omega) (show c ∈ J by simp [J])).1
  have h3_ne := (shift_mem_ne J (by omega) (show c ∈ J by simp [J])).2
  have h3_ne_b : shift J c ≠ b := fun h => hac ((shift J).injective (h1.trans h.symm))
  have h3 : shift J c = a := by
    simp only [J, mem_insert, mem_singleton] at h3_mem
    rcases h3_mem with h | h | h
    · exact h
    · exact (h3_ne_b h).elim
    · exact (h3_ne h).elim
  exact ⟨h1, h2, h3⟩

private theorem card_midSets (hn : 4 ≤ n) : (midSets n).card = 2 ^ n - n - 2 := by
  classical
  let excl : Finset (Finset (Fin n)) :=
    insert ∅ (insert univ ((univ : Finset (Fin n)).powersetCard 1))
  have huniv_iff (I : Finset (Fin n)) : I = univ ↔ I.card = n :=
    ⟨fun h => by simp [h], fun h => eq_univ_of_card I (by simpa using h)⟩
  have hmem_excl (I : Finset (Fin n)) : I ∈ excl ↔ I.card = 0 ∨ I.card = 1 ∨ I.card = n := by
    simp only [excl, mem_insert, mem_powersetCard_univ, card_eq_zero, huniv_iff]
    tauto
  have hexcl_card : excl.card = n + 2 := by
    have h1 : (univ : Finset (Fin n)) ∉ (univ : Finset (Fin n)).powersetCard 1 := by
      simp only [mem_powersetCard_univ, card_univ, Fintype.card_fin]
      omega
    have h2 : (∅ : Finset (Fin n)) ∉ insert univ ((univ : Finset (Fin n)).powersetCard 1) := by
      simp only [mem_insert, mem_powersetCard_univ, card_empty]
      push Not
      refine ⟨?_, by decide⟩
      intro he
      have := congrArg Finset.card he
      simp at this
      omega
    simp only [excl, card_insert_of_notMem h2, card_insert_of_notMem h1, card_powersetCard,
      card_univ, Fintype.card_fin, Nat.choose_one_right]
  have hmid : midSets n = univ \ excl := by
    ext I
    simp only [midSets, mem_filter, mem_sdiff, mem_univ, true_and, hmem_excl]
    have hle : I.card ≤ n := card_finset_fin_le I
    omega
  rw [hmid, card_sdiff_of_subset (subset_univ _), hexcl_card, card_univ, Fintype.card_finset,
    Fintype.card_fin]
  omega

private theorem permWordleCoeff_three_split (hn : 4 ≤ n) (S : (m : ℕ) → Equiv.Perm (Fin m)) :
    permWordleCoeff S n 3 =
      Nat.card {π : Equiv.Perm (Fin n) //
          PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π 1} +
        Nat.card {π : Equiv.Perm (Fin n) //
          PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π 2} +
        Nat.card {π : Equiv.Perm (Fin n) //
          PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π 3} := by
  classical
  let A := {π : Equiv.Perm (Fin n) // PermWordleSolvedIn S π 3}
  let C (r : ℕ) := {π : Equiv.Perm (Fin n) //
    PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π r}
  let P1 (π : A) : Prop := ∃ k, permWordleGuess S π.val 0 k = π.val k
  let P2 (π : {π : A // ¬ P1 π}) : Prop := ∃ k, permWordleGuess S π.val.val 1 k = π.val.val k
  let e1 : {π : A // P1 π} ≃ C 1 := {
    toFun := fun ⟨⟨π, hs⟩, h1⟩ => ⟨π, hs, ⟨le_rfl, h1, fun j hj => by omega⟩⟩
    invFun := fun ⟨π, hs, hf⟩ => ⟨⟨π, hs⟩, hf.2.1⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let e2 : {π : {π : A // ¬ P1 π} // P2 π} ≃ C 2 := {
    toFun := fun ⟨⟨⟨π, hs⟩, hn1⟩, h2⟩ => ⟨π, hs, by
      refine ⟨by decide, h2, fun j hj k hk => ?_⟩
      obtain rfl : j = 0 := by omega
      exact hn1 ⟨k, hk⟩⟩
    invFun := fun ⟨π, hs, hf⟩ => ⟨⟨⟨π, hs⟩, fun ⟨k, hk⟩ => hf.2.2 0 (by decide) k hk⟩, hf.2.1⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let e3 : {π : {π : A // ¬ P1 π} // ¬ P2 π} ≃ C 3 := {
    toFun := fun ⟨⟨⟨π, hs⟩, hn1⟩, hn2⟩ => ⟨π, hs, by
      let i0 : Fin n := ⟨0, by omega⟩
      refine ⟨by decide, ⟨i0, congrFun hs.2.1 i0⟩, fun j hj k hk => ?_⟩
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact hn1 ⟨k, hk⟩
      · exact hn2 ⟨k, hk⟩⟩
    invFun := fun ⟨π, hs, hf⟩ =>
      ⟨⟨⟨π, hs⟩, fun ⟨k, hk⟩ => hf.2.2 0 (by decide) k hk⟩,
        fun ⟨k, hk⟩ => hf.2.2 1 (by decide) k hk⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have h1 : Nat.card A = Nat.card {π : A // P1 π} + Nat.card {π : A // ¬ P1 π} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl P1).symm
  have h2 : Nat.card {π : A // ¬ P1 π} =
      Nat.card {π : {π : A // ¬ P1 π} // P2 π} + Nat.card {π : {π : A // ¬ P1 π} // ¬ P2 π} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl P2).symm
  change Nat.card A = Nat.card (C 1) + Nat.card (C 2) + Nat.card (C 3)
  rw [h1, h2, Nat.card_congr e1, Nat.card_congr e2, Nat.card_congr e3, add_assoc]

end permutationWordleExtremal

open Finset permutationWordleExtremal
open card_derangements_solvedIn_three_cyclicShift (shift shift_mem_ne rotate_ne)

/-- **Upper bound on three-guess solves first correct at guess two.** Let $n \ge 4$ and let $S$
be an inductive strategy of length $n$ whose component $S[n]$ is not the cyclic shift
$j \mapsto j + 1 \bmod n$ of $\{0, \dots, n-1\}$. Then fewer than $2^n - 2n - 2$ permutations
$\pi$ of $\{0, \dots, n-1\}$ are guessed by $S$ in exactly three guesses with the second guess
being the first guess that has a correct position.

Source: Aurora Hiveley, *Experimenting with Permutation Wordle*, Journal of Integer Sequences 29
(2026), Article 26.1.7, Theorem 13 (`jis-2026-26.1.7-thm-13`). -/
public theorem card_solvedIn_three_firstCorrectAt_two_lt (n : ℕ) (hn : 4 ≤ n)
    (S : (m : ℕ) → Equiv.Perm (Fin m)) (hS : IsInductivePermWordleStrategy n S)
    (hne : S n ≠ finRotate n) :
    Nat.card {π : Equiv.Perm (Fin n) //
      PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π 2} < 2 ^ n - 2 * n - 2 := by
  classical
  rw [card_firstCorrectAt_two_eq_good hn S hS]
  let σ : Equiv.Perm (Fin n) := (S n)⁻¹
  have hσ_cyc : σ.IsCycle := hS.2.1.inv
  have hσ_supp : σ.support = univ := by rw [Equiv.Perm.support_inv]; exact hS.2.2
  have hσ1 (i : Fin n) : σ i ≠ i := by
    simpa [pow_one] using cycle_pow_ne hσ_cyc hσ_supp i (k := 1) (by decide) (by omega)
  have hσ2 (i : Fin n) : σ (σ i) ≠ i := by
    simpa [pow_two, Equiv.Perm.mul_apply] using
      cycle_pow_ne hσ_cyc hσ_supp i (k := 2) (by decide) (by omega)
  have hsub : goodSets σ ⊆ midSets n := fun I hI => by
    simp only [goodSets, midSets, mem_filter, mem_univ, true_and] at hI ⊢
    exact ⟨hI.1, hI.2.1⟩
  let Bad := midSets n \ goodSets σ
  have hpair_sub : (univ : Finset (Fin n)).image (fun i => ({i, σ i} : Finset (Fin n))) ⊆ Bad := by
    intro I hI
    obtain ⟨i, -, rfl⟩ := mem_image.mp hI
    have hc2 : ({i, σ i} : Finset (Fin n)).card = 2 := card_pair (hσ1 i).symm
    simp only [Bad, mem_sdiff, midSets, goodSets, mem_filter, mem_univ, true_and, hc2]
    refine ⟨⟨by omega, by omega⟩, fun h => ?_⟩
    have hsh := shift_mem_ne {i, σ i} (by omega) (mem_insert_self i _)
    have hmem := hsh.1
    simp only [mem_insert, mem_singleton] at hmem
    have hEq : shift {i, σ i} i = σ i := hmem.resolve_left hsh.2
    exact h.2.2 i (mem_insert_self i _) hEq.symm
  have hpair_inj : Function.Injective (fun i : Fin n => ({i, σ i} : Finset (Fin n))) := by
    intro i j hij
    dsimp only at hij
    have hi : i ∈ ({j, σ j} : Finset (Fin n)) := hij ▸ mem_insert_self _ _
    have hj : j ∈ ({i, σ i} : Finset (Fin n)) := hij ▸ mem_insert_self _ _
    simp only [mem_insert, mem_singleton] at hi hj
    rcases hi with h | h
    · exact h
    rcases hj with h' | h'
    · exact h'.symm
    exact (hσ2 i (h' ▸ h.symm)).elim
  have hσ_ne_rot : σ ≠ (finRotate n)⁻¹ := fun h => hne (inv_injective h)
  have hex : ∃ i : Fin n, σ i ≠ (finRotate n).symm i := by
    by_contra hall
    push Not at hall
    exact hσ_ne_rot (Equiv.ext hall)
  obtain ⟨i, hi⟩ := hex
  let j := (finRotate n).symm i
  have hji : j ≠ i := by
    intro h
    exact rotate_ne (by omega) j ((Equiv.apply_symm_apply (finRotate n) i).trans h.symm)
  have hjσ : j ≠ σ i := hi.symm
  have hiσ : i ≠ σ i := (hσ1 i).symm
  let J : Finset (Fin n) := {j, i, σ i}
  have hJ_card : J.card = 3 := by simp [J, hji, hjσ, hiσ]
  have hJ_bad : J ∈ Bad := by
    have hstep := shift_triple_of_step hji hjσ hiσ (Equiv.apply_symm_apply (finRotate n) i)
    simp only [Bad, mem_sdiff, midSets, goodSets, mem_filter, mem_univ, true_and, hJ_card]
    refine ⟨⟨by omega, by omega⟩, fun h => ?_⟩
    exact h.2.2 i (by simp [J]) hstep.2.1.symm
  have hJ_not : J ∉ (univ : Finset (Fin n)).image (fun i => ({i, σ i} : Finset (Fin n))) := by
    intro hmem
    obtain ⟨x, -, hx⟩ := mem_image.mp hmem
    have hc2 : ({x, σ x} : Finset (Fin n)).card = 2 := card_pair (hσ1 x).symm
    rw [hx] at hc2
    omega
  have hbad_ge : n + 1 ≤ Bad.card := by
    have hsub' : insert J ((univ : Finset (Fin n)).image (fun i => ({i, σ i} : Finset (Fin n)))) ⊆
        Bad := insert_subset hJ_bad hpair_sub
    have hle := card_le_card hsub'
    rw [card_insert_of_notMem hJ_not, card_image_of_injective _ hpair_inj, card_univ,
      Fintype.card_fin] at hle
    exact hle
  have hsum : Bad.card + (goodSets σ).card = (midSets n).card := card_sdiff_add_card_eq_card hsub
  rw [card_midSets hn] at hsum
  have h2pow : 2 * n + 2 < 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  change (goodSets σ).card < 2 ^ n - 2 * n - 2
  omega

/-- **Cyclic shift maximizes three-guess solves among inductive strategies.** Let $n \ge 4$ and let
$S$ be an inductive strategy of length $n$ whose component $S[n]$ is not the rotation
$i \mapsto i + 1 \pmod n$. Then strictly fewer permutations of $\{0, \dots, n-1\}$ are guessed in
exactly three guesses with $S$ than with the cyclic shift strategy.

Source: Aurora Hiveley, *Experimenting with Permutation Wordle*, Journal of Integer Sequences 29
(2026), Article 26.1.7, Theorem 7 (`jis-2026-26.1.7-thm-7`). -/
public theorem permWordleCoeff_three_lt_cyclicShift (n : ℕ) (hn : 4 ≤ n)
    (S : (m : ℕ) → Equiv.Perm (Fin m)) (hS : IsInductivePermWordleStrategy n S)
    (hne : S n ≠ finRotate n) :
    permWordleCoeff S n 3 < permWordleCoeff cyclicShiftStrategy n 3 := by
  rw [permWordleCoeff_three_split hn S, permWordleCoeff_three_split hn cyclicShiftStrategy]
  have h1 : Nat.card {π : Equiv.Perm (Fin n) //
        PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π 1} =
      Nat.card {π : Equiv.Perm (Fin n) //
        PermWordleSolvedIn cyclicShiftStrategy π 3 ∧
          PermWordleFirstCorrectAt cyclicShiftStrategy π 1} := by
    have ha := card_solvedIn_three_firstCorrectAt_one n hn S hS.1
    have hb := card_solvedIn_three_firstCorrectAt_one n hn cyclicShiftStrategy (fun _ _ => rfl)
    exact_mod_cast ha.trans hb.symm
  have h3a := card_solvedIn_three_firstCorrectAt_three n hn S hS.2.1 hS.2.2
  have h3b := card_solvedIn_three_firstCorrectAt_three n hn cyclicShiftStrategy
    (isCycle_finRotate_of_le (by omega)) (support_finRotate_of_le (by omega))
  have h2lt := card_solvedIn_three_firstCorrectAt_two_lt n hn S hS hne
  have h2cs := card_solvedIn_three_firstCorrectAt_two_cyclicShift n hn
  omega

/-- **Among inductive strategies, cyclic shift left minimizes three-guess solves first correct at
guess two.** Let $n \ge 4$ and let $S$ be an inductive strategy of length $n$ whose component
$S[n]$ is not the left cyclic shift $i \mapsto i - 1 \pmod n$ of $\{0, \dots, n-1\}$. Let
$\mathrm{CSL}_n$ be the cyclic shift left strategy, whose component on $n$ positions is the left
cyclic shift and whose component on $m \ne n$ positions is the rotation $i \mapsto i + 1 \pmod m$.
Then the number of permutations $\pi$ of $\{0, \dots, n-1\}$ that $\mathrm{CSL}_n$ guesses in
exactly three guesses, with the second guess being the first guess that has a correct position,
is strictly smaller than the number of permutations $\pi$ that $S$ guesses in exactly three
guesses with the second guess being the first guess that has a correct position.

Source: Aurora Hiveley, *Experimenting with Permutation Wordle*, Journal of Integer Sequences 29
(2026), Article 26.1.7, Theorem 16 (`jis-2026-26.1.7-thm-16`). -/
public theorem card_firstCorrectAt_two_cyclicShiftLeft_lt (n : ℕ) (hn : 4 ≤ n)
    (S : (m : ℕ) → Equiv.Perm (Fin m)) (hS : IsInductivePermWordleStrategy n S)
    (hne : S n ≠ (finRotate n).symm) :
    Nat.card {π : Equiv.Perm (Fin n) //
        PermWordleSolvedIn (cyclicShiftLeftStrategy n) π 3 ∧
          PermWordleFirstCorrectAt (cyclicShiftLeftStrategy n) π 2} <
      Nat.card {π : Equiv.Perm (Fin n) //
        PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π 2} := by
  classical
  have hcsl_ind : IsInductivePermWordleStrategy n (cyclicShiftLeftStrategy n) := by
    refine ⟨fun m hm => cyclicShiftLeftStrategy_of_ne hm.ne, ?_, ?_⟩
    · rw [cyclicShiftLeftStrategy_self]
      exact (isCycle_finRotate_of_le (by omega)).inv
    · rw [cyclicShiftLeftStrategy_self]
      change ((finRotate n)⁻¹).support = univ
      rw [Equiv.Perm.support_inv]
      exact support_finRotate_of_le (by omega)
  rw [card_firstCorrectAt_two_eq_good hn (cyclicShiftLeftStrategy n) hcsl_ind,
    card_firstCorrectAt_two_eq_good hn S hS]
  have hcsl_symm : (cyclicShiftLeftStrategy n n)⁻¹ = finRotate n := by
    rw [cyclicShiftLeftStrategy_self]
    exact inv_inv (finRotate n)
  rw [hcsl_symm]
  let σ : Equiv.Perm (Fin n) := (S n)⁻¹
  have hσ_cyc : σ.IsCycle := hS.2.1.inv
  have hσ_supp : σ.support = univ := by rw [Equiv.Perm.support_inv]; exact hS.2.2
  have hσ1 (i : Fin n) : σ i ≠ i := by
    simpa [pow_one] using cycle_pow_ne hσ_cyc hσ_supp i (k := 1) (by decide) (by omega)
  have hσ2 (i : Fin n) : σ (σ i) ≠ i := by
    simpa [pow_two, Equiv.Perm.mul_apply] using
      cycle_pow_ne hσ_cyc hσ_supp i (k := 2) (by decide) (by omega)
  have hgood_rot : goodSets (finRotate n) = indepSets (finRotate n) := by
    ext I
    simp only [goodSets, indepSets, midSets, mem_filter, mem_univ, true_and, and_assoc]
    refine and_congr_right fun h2 => and_congr_right fun _ =>
      ⟨fun h i hi hri => ?_, fun h i hi heq => ?_⟩
    · exact h i hi (shift_of_finRotate_mem hi hri rfl).symm
    · exact h i hi (heq ▸ (shift_mem_ne I h2 hi).1)
  let zeroFin : Fin n := ⟨0, by omega⟩
  let τFun : Fin n → Fin n := fun k => (σ ^ k.val) zeroFin
  have hτ_inj : Function.Injective τFun := by
    intro a b hab
    by_contra hne_ab
    have hlt_or : a.val < b.val ∨ b.val < a.val := by
      have : a.val ≠ b.val := fun h => hne_ab (Fin.ext h)
      omega
    have hcontra : ∀ x y : Fin n, τFun x = τFun y → x.val < y.val → False := by
      intro x y hxy hlt
      have hpow_eq : (σ ^ (y.val - x.val)) zeroFin = zeroFin := by
        apply (σ ^ x.val).injective
        change ((σ ^ x.val) * (σ ^ (y.val - x.val))) zeroFin = (σ ^ x.val) zeroFin
        rw [← pow_add, Nat.add_sub_of_le hlt.le]
        exact hxy.symm
      exact cycle_pow_ne hσ_cyc hσ_supp zeroFin (by omega) (by omega) hpow_eq
    rcases hlt_or with hlt | hlt
    · exact hcontra a b hab hlt
    · exact hcontra b a hab.symm hlt
  let τ : Fin n ≃ Fin n := Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτ_inj)
  have hτ_conj (k : Fin n) : τ (finRotate n k) = σ (τ k) := by
    change (σ ^ (finRotate n k).val) zeroFin = σ ((σ ^ k.val) zeroFin)
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    subst hm
    by_cases hl : k = Fin.last m
    · rw [hl, finRotate_last]
      simp only [Fin.val_zero, pow_zero, Equiv.Perm.coe_one, id_eq, Fin.val_last]
      have := cycle_pow_card hσ_cyc hσ_supp zeroFin
      rw [pow_succ'] at this
      exact this.symm
    · rw [coe_finRotate_of_ne_last hl, pow_succ']
      rfl
  have hindep_eq : (indepSets (finRotate n)).card = (indepSets σ).card := by
    refine Finset.card_bij (fun I _ => I.map τ.toEmbedding) (fun I hI => ?_)
      (fun I₁ _ I₂ _ h => ?_) (fun J hJ => ?_)
    · simp only [indepSets, midSets, mem_filter, mem_univ, true_and, card_map] at hI ⊢
      refine ⟨hI.1, fun x hx hσx => ?_⟩
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hx
      obtain ⟨l, hl, hσl⟩ := mem_map.mp hσx
      have hkl : finRotate n k = l := τ.injective ((hτ_conj k).trans hσl.symm)
      exact hI.2 k hk (hkl ▸ hl)
    · ext x
      simpa using congrArg (fun S => τ x ∈ S) h
    · refine ⟨J.map τ.symm.toEmbedding, ?_, ?_⟩
      · simp only [indepSets, midSets, mem_filter, mem_univ, true_and, card_map] at hJ ⊢
        refine ⟨hJ.1, fun k hk hrk => ?_⟩
        obtain ⟨x, hx, hxk⟩ := mem_map.mp hk
        obtain ⟨y, hy, hyrk⟩ := mem_map.mp hrk
        have hτk : τ k = x := by rw [← hxk]; exact τ.apply_symm_apply x
        have hτrk : τ (finRotate n k) = y := by rw [← hyrk]; exact τ.apply_symm_apply y
        exact hJ.2 x hx (by rw [← hτk, ← hτ_conj, hτrk]; exact hy)
      · ext x
        simp
  have hindep_sub : indepSets σ ⊆ goodSets σ := by
    intro I hI
    simp only [indepSets, midSets, goodSets, mem_filter, mem_univ, true_and] at hI ⊢
    exact ⟨hI.1.1, hI.1.2, fun i hi heq => hI.2 i hi (heq ▸ (shift_mem_ne I hI.1.1 hi).1)⟩
  have hσ_ne_rot : σ ≠ finRotate n := fun h => hne (inv_eq_iff_eq_inv.mp h)
  have hex : ∃ i : Fin n, σ i ≠ finRotate n i := by
    by_contra hall
    push Not at hall
    exact hσ_ne_rot (Equiv.ext hall)
  obtain ⟨i, hi⟩ := hex
  let j := finRotate n i
  have hij : i ≠ j := (rotate_ne (by omega) i).symm
  have hiσ : i ≠ σ i := (hσ1 i).symm
  have hjσ : j ≠ σ i := hi.symm
  let J : Finset (Fin n) := {i, j, σ i}
  have hJ_card : J.card = 3 := by simp [J, hij, hiσ, hjσ]
  have hJ_good : J ∈ goodSets σ := by
    have hstep := shift_triple_of_step hij hiσ hjσ rfl
    simp only [goodSets, mem_filter, mem_univ, true_and, hJ_card]
    refine ⟨by omega, by omega, fun x hx => ?_⟩
    simp only [J, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rw [hstep.1]; exact hi
    · rw [hstep.2.1]; exact fun h => hij (σ.injective h.symm)
    · rw [hstep.2.2]; exact hσ2 i
  have hJ_not : J ∉ indepSets σ := by
    simp only [indepSets, mem_filter]
    intro h
    exact h.2 i (by simp [J]) (by simp [J])
  rw [hgood_rot, hindep_eq]
  change (indepSets σ).card < (goodSets σ).card
  exact card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hindep_sub, fun heq => hJ_not (heq ▸ hJ_good)⟩)

/-- **Cyclic shift left minimizes three-guess solves among inductive strategies.** Let $n \ge 4$
and let $S$ be an inductive strategy of length $n$ whose component $S[n]$ is not the left cyclic
shift $i \mapsto i - 1 \pmod n$. Then strictly fewer permutations of $\{0, \dots, n-1\}$ are
guessed in exactly three guesses with the cyclic shift left strategy $\mathrm{CSL}_n$ than with
$S$.

Source: Aurora Hiveley, *Experimenting with Permutation Wordle*, Journal of Integer Sequences 29
(2026), Article 26.1.7, Theorem 14 (`jis-2026-26.1.7-thm-14`). -/
public theorem permWordleCoeff_three_cyclicShiftLeft_lt (n : ℕ) (hn : 4 ≤ n)
    (S : (m : ℕ) → Equiv.Perm (Fin m)) (hS : IsInductivePermWordleStrategy n S)
    (hne : S n ≠ (finRotate n).symm) :
    permWordleCoeff (cyclicShiftLeftStrategy n) n 3 < permWordleCoeff S n 3 := by
  rw [permWordleCoeff_three_split hn (cyclicShiftLeftStrategy n),
    permWordleCoeff_three_split hn S]
  have h1 : Nat.card {π : Equiv.Perm (Fin n) //
        PermWordleSolvedIn (cyclicShiftLeftStrategy n) π 3 ∧
          PermWordleFirstCorrectAt (cyclicShiftLeftStrategy n) π 1} =
      Nat.card {π : Equiv.Perm (Fin n) //
        PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π 1} := by
    have ha := card_solvedIn_three_firstCorrectAt_one n hn (cyclicShiftLeftStrategy n)
      (fun m hm => cyclicShiftLeftStrategy_of_ne hm.ne)
    have hb := card_solvedIn_three_firstCorrectAt_one n hn S hS.1
    exact_mod_cast ha.trans hb.symm
  have h3a := card_solvedIn_three_firstCorrectAt_three n hn (cyclicShiftLeftStrategy n)
    (by rw [cyclicShiftLeftStrategy_self]; exact (isCycle_finRotate_of_le (by omega)).inv)
    (by rw [cyclicShiftLeftStrategy_self]
        change ((finRotate n)⁻¹).support = univ
        rw [Equiv.Perm.support_inv]
        exact support_finRotate_of_le (by omega))
  have h3b := card_solvedIn_three_firstCorrectAt_three n hn S hS.2.1 hS.2.2
  have h2lt := card_firstCorrectAt_two_cyclicShiftLeft_lt n hn S hS hne
  omega

end

end MetaMathlibExt
