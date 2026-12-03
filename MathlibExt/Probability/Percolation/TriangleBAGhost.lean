/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.TriangleMagnetizationBox

/-!
# Ghost averages and the "two green sites" identity

This file sets up the ghost (green) field of Aizenman–Barsky (1987) on a finite site set as an
explicit average, and proves the finite-volume form of the identity that starts the proof of
Barsky–Aizenman (1991), Proposition 3.1:

`M_n - (e^h - 1) ∂_h M_n = ℙ(the box cluster of 0 contains at least two green sites)`

(Barsky–Aizenman (1991), (3.4), first equality; green sites have density `γ = 1 - e^{-h}`).

## i. Overview

For a finite set `S` and `γ ∈ ℝ`, the ghost average of `f : Finset α → ℝ` is
`⟪f⟫_S = ∑_{G ⊆ S} γ^{|G|} (1 - γ)^{|S| - |G|} f(G)` (`tbg_gAvg`): the expectation of `f(G)`
when each site of `S` is green independently with probability `γ`. It has total mass `1`
(`tbg_gAvg_const`); a function of `G ∩ A` only, `A ⊆ S`, averages over `S` as over `A`
(`tbg_gAvg_inter`, the independence of the green field on disjoint sets); and the green count of
`A` is binomial (`tbg_gAvg_card_eq`). So the probability that `A` holds at least two green
sites is `1 - (1 - γ)^{|A|} - |A| γ (1 - γ)^{|A| - 1}` (`tbg_gAvg_two_le`).

Conditioning on the box cluster `C_n(0) = K` (the green field is independent of the bonds),
`ℙ(|C_n(0) ∩ G| ≥ 2) = ∑_K ℙ_t(C_n(0) = K) ⟪[|G ∩ K| ≥ 2]⟫_{Λ_n}`. With `γ = 1 - e^{-h}` the
weight is `1 - e^{-h|K|} - (e^h - 1) |K| e^{-h|K|}`, and comparing with the cluster forms of
`M_n` (`tmb_magBox_eq_cluster`) and `H_n = ∂_h M_n` (`tmb_magBoxH_eq`) gives the identity
(`tbg_magBox_sub_eq`). In particular `(e^h - 1) H_n ≤ M_n` (`tbg_magBoxH_le`).

## ii. Key results

- `tbg_gAvg_const`, `tbg_gAvg_inter`, `tbg_gAvg_card_eq`, `tbg_gAvg_two_le` : ghost averages
- `tbg_magBox_sub_eq` : `M_n - (e^h - 1) H_n = ∑_K ℙ(C_n(0) = K) ⟪[|G ∩ K| ≥ 2]⟫`
- `tbg_magBoxH_le` : `(e^h - 1) H_n ≤ M_n`

## iii. Table of contents

- A. Ghost averages
- B. The two-green identity in a box

## iv. References

- M. Aizenman, D. J. Barsky, *Sharpness of the phase transition in percolation models*,
  Comm. Math. Phys. 108 (1987) 489–526, Proposition 2.1, Lemma 3.5
- D. J. Barsky, M. Aizenman, *Percolation critical exponents under the triangle condition*,
  Ann. Probab. 19 (1991) 1520–1536, (3.4)
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace StatMech

namespace Percolation

open StatMech.Lattice

/-! ## A. Ghost averages -/

section Ghost

variable {α : Type*}

/-- The **ghost average** `⟪f⟫_S = ∑_{G ⊆ S} γ^{|G|} (1 - γ)^{|S| - |G|} f(G)`: the expectation of
`f(G)` for a random green set `G ⊆ S` containing each site independently with probability `γ`. -/
noncomputable def tbg_gAvg (S : Finset α) (γ : ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ G ∈ S.powerset, γ ^ G.card * (1 - γ) ^ (S.card - G.card) * f G

/-- The ghost average of a constant is that constant. -/
theorem tbg_gAvg_const (S : Finset α) (γ c : ℝ) : tbg_gAvg S γ (fun _ => c) = c := by
  unfold tbg_gAvg
  rw [← Finset.sum_mul, Finset.sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow, one_mul]

/-- The ghost average is monotone for `γ ∈ [0, 1]`. -/
theorem tbg_gAvg_mono (S : Finset α) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {f g : Finset α → ℝ}
    (hfg : ∀ G, f G ≤ g G) : tbg_gAvg S γ f ≤ tbg_gAvg S γ g := by
  unfold tbg_gAvg
  refine Finset.sum_le_sum fun G _ => mul_le_mul_of_nonneg_left (hfg G) ?_
  have : 0 ≤ 1 - γ := by linarith
  positivity

/-- **Independence of the green field on disjoint sets**: adding to `A` a set `B` disjoint from
it does not change the ghost average of a function of `G ∩ A`. -/
theorem tbg_gAvg_union_inter [DecidableEq α] (A B : Finset α) (hAB : Disjoint A B) (γ : ℝ)
    (f : Finset α → ℝ) :
    tbg_gAvg (A ∪ B) γ (fun G => f (G ∩ A)) = tbg_gAvg A γ f := by
  induction B using Finset.induction_on with
  | empty =>
    rw [Finset.union_empty]
    unfold tbg_gAvg
    refine Finset.sum_congr rfl fun G hG => ?_
    dsimp only
    rw [Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hG)]
  | insert b B hbB ih =>
    have hbA : b ∉ A := fun hb => Finset.disjoint_left.mp hAB hb (Finset.mem_insert_self b B)
    have hAB' : Disjoint A B := Finset.disjoint_of_subset_right (Finset.subset_insert b B) hAB
    have hbAB : b ∉ A ∪ B := by simp [hbA, hbB]
    rw [← ih hAB', Finset.union_insert]
    unfold tbg_gAvg
    rw [Finset.sum_powerset_insert hbAB, Finset.card_insert_of_notMem hbAB,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun G hG => ?_
    have hGs : G ⊆ A ∪ B := Finset.mem_powerset.mp hG
    have hbG : b ∉ G := fun hb => hbAB (hGs hb)
    have hcard : G.card ≤ (A ∪ B).card := Finset.card_le_card hGs
    have hins : insert b G ∩ A = G ∩ A := by
      rw [Finset.insert_inter_of_notMem hbA]
    dsimp only
    rw [hins, Finset.card_insert_of_notMem hbG]
    have e : (A ∪ B).card + 1 - G.card = (A ∪ B).card - G.card + 1 := by omega
    have e2 : (A ∪ B).card + 1 - (G.card + 1) = (A ∪ B).card - G.card := by omega
    rw [e, e2, pow_succ, pow_succ]
    ring

/-- **A function of `G ∩ A` averages over `S ⊇ A` as over `A`.** -/
theorem tbg_gAvg_inter [DecidableEq α] {A S : Finset α} (hAS : A ⊆ S) (γ : ℝ) (f : Finset α → ℝ) :
    tbg_gAvg S γ (fun G => f (G ∩ A)) = tbg_gAvg A γ f := by
  have hS : S = A ∪ (S \ A) := (Finset.union_sdiff_of_subset hAS).symm
  rw [hS]
  exact tbg_gAvg_union_inter A (S \ A) Finset.disjoint_sdiff γ f

/-- **The green count is binomial**: `⟪[|G| = k]⟫_A = C(|A|, k) γ^k (1 - γ)^{|A| - k}`. -/
theorem tbg_gAvg_card_eq (A : Finset α) (γ : ℝ) (k : ℕ) :
    tbg_gAvg A γ (fun G => if G.card = k then 1 else 0) =
      (A.card.choose k : ℝ) * γ ^ k * (1 - γ) ^ (A.card - k) := by
  unfold tbg_gAvg
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter]
  rw [Finset.sum_congr rfl fun G hG => by
    rw [(Finset.mem_powersetCard.mp hG).2]]
  rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  ring

/-- **At least two green sites**:
`⟪[|G| ≥ 2]⟫_A = 1 - (1 - γ)^{|A|} - |A| γ (1 - γ)^{|A| - 1}`. -/
theorem tbg_gAvg_two_le (A : Finset α) (γ : ℝ) :
    tbg_gAvg A γ (fun G => if 2 ≤ G.card then 1 else 0) =
      1 - (1 - γ) ^ A.card - A.card * γ * (1 - γ) ^ (A.card - 1) := by
  have hsplit : (fun G : Finset α => if 2 ≤ G.card then (1 : ℝ) else 0) = fun G =>
      1 - (if G.card = 0 then 1 else 0) - (if G.card = 1 then 1 else 0) := by
    funext G
    rcases Nat.lt_or_ge G.card 2 with h | h
    · interval_cases hc : G.card <;> simp
    · have h0 : G.card ≠ 0 := by omega
      have h1 : G.card ≠ 1 := by omega
      simp [h, h0, h1]
  have hlin : ∀ f g : Finset α → ℝ, tbg_gAvg A γ (fun G => 1 - f G - g G) =
      1 - tbg_gAvg A γ f - tbg_gAvg A γ g := by
    intro f g
    have h1 := tbg_gAvg_const A γ 1
    unfold tbg_gAvg at h1 ⊢
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib] at h1 ⊢
    rw [h1]
  rw [hsplit, hlin, tbg_gAvg_card_eq, tbg_gAvg_card_eq]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
    Nat.choose_one_right, pow_one]

end Ghost

/-! ## B. The two-green identity in a box -/

variable {d : ℕ}

/-- The per-cluster weight identity: with `q = e^{-h}` and `γ = 1 - q`,
`1 - q^k - (e^h - 1) k q^k = 1 - (1 - γ)^k - k γ (1 - γ)^{k - 1}`. -/
theorem tbg_weight_eq (h : ℝ) (k : ℕ) :
    (1 - Real.exp (-h) ^ k) - (Real.exp h - 1) * ((k : ℝ) * Real.exp (-h) ^ k) =
      1 - (1 - (1 - Real.exp (-h))) ^ k -
        k * (1 - Real.exp (-h)) * (1 - (1 - Real.exp (-h))) ^ (k - 1) := by
  rw [sub_sub_cancel]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp
  · have hq : Real.exp h * Real.exp (-h) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hpow : Real.exp (-h) ^ k = Real.exp (-h) ^ (k - 1) * Real.exp (-h) := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [hpow]
    linear_combination -(k : ℝ) * Real.exp (-h) ^ (k - 1) * hq

/-- **The two-green identity** (Barsky–Aizenman (1991), (3.4), in a box). For `t ∈ [0, 1]`,
with green density `γ = 1 - e^{-h}`,
`M_n(t, h) - (e^h - 1) H_n(t, h) = ∑_{K ⊆ Λ_n} ℙ_t(C_n(0) = K) ⟪[|G ∩ K| ≥ 2]⟫_{Λ_n}`,
the probability that the box cluster of `0` holds at least two green sites. -/
theorem tbg_magBox_sub_eq {t : ℝ} (ht0 : 0 ≤ t) (ht' : t.toNNReal ≤ 1) (n : ℕ) (h : ℝ) :
    tmb_magBox d n t h - (Real.exp h - 1) * tmb_magBoxH d n t h =
      ∑ K ∈ (boxFinset d n).powerset,
        (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
          (clusterEvent d (boxFinset d n : Set (Site d)) (origin d) (K : Set (Site d))) *
        tbg_gAvg (boxFinset d n) (1 - Real.exp (-h))
          (fun G => if 2 ≤ (G ∩ K).card then 1 else 0) := by
  classical
  rw [tmb_magBox_eq_cluster ht0 ht' n h, tmb_magBoxH_eq ht0 ht' n h, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun K hK => ?_
  have hKS : K ⊆ boxFinset d n := Finset.mem_powerset.mp hK
  rw [tbg_gAvg_inter hKS _ (fun G => if 2 ≤ G.card then 1 else 0), tbg_gAvg_two_le,
    ← tbg_weight_eq]
  ring

/-- **`(e^h - 1) ∂_h M_n ≤ M_n`** for `t ∈ [0, 1]` and `h ≥ 0`: the probability of at least two
green sites in the cluster is nonnegative. -/
theorem tbg_magBoxH_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (Real.exp h - 1) * tmb_magBoxH d n t h ≤ tmb_magBox d n t h := by
  have ht' : t.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  have hγ0 : 0 ≤ 1 - Real.exp (-h) := by
    have : Real.exp (-h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hγ1 : 1 - Real.exp (-h) ≤ 1 := by linarith [Real.exp_pos (-h)]
  have hsum := tbg_magBox_sub_eq (d := d) ht0 ht' n h
  have hnn : 0 ≤ ∑ K ∈ (boxFinset d n).powerset,
      (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
        (clusterEvent d (boxFinset d n : Set (Site d)) (origin d) (K : Set (Site d))) *
      tbg_gAvg (boxFinset d n) (1 - Real.exp (-h))
        (fun G => if 2 ≤ (G ∩ K).card then 1 else 0) := by
    refine Finset.sum_nonneg fun K _ => mul_nonneg measureReal_nonneg ?_
    have := tbg_gAvg_mono (boxFinset d n) hγ0 hγ1
      (f := fun _ => (0 : ℝ)) (g := fun G => if 2 ≤ (G ∩ K).card then 1 else 0)
      (fun G => by split_ifs <;> norm_num)
    rwa [tbg_gAvg_const] at this
  linarith

end Percolation

end StatMech
