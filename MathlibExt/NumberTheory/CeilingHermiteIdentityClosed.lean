/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.InclExclLikeSumBounds
public import MathlibExt.NumberTheory.InclExclLikeSumRelations
public import MathlibExt.NumberTheory.TverbergSumPeriodic
public import MathlibExt.Algebra.Order.Floor.HalfShift
public import MathlibExt.NumberTheory.CeilingHermiteIdentityTverbergSumRoundBounds
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp bounds for inclusion-exclusion-like and Tverberg sums

We prove the remaining statements of Onphaeng, Khemaratchatakumthorn and Pongsriiam,
*INTEGERS* 25 (2025), Article A45: the expression of Tverberg's sum through `inclExclLikeSum`
(Lemma 2), the individual extrema of `inclExclLikeSum` for floor, `round`, and half-down rounding
(Lemma 5, Theorems 2 and 3), the sharp bounds for `tverbergSum` for floor, ceiling, and half-down
rounding (Lemma 4, Theorems 4 and 6), and the sharp partial and tail sum bounds (Theorems 7–10).
-/

namespace MetaMathlibExt

open Finset

@[expose] public section

private theorem rounding_apply_zero (F : ℝ → ℤ)
    (hF : F ∈ ({Int.floor, Int.ceil, round, fun y : ℝ => ⌈y - 1 / 2⌉} : Set (ℝ → ℤ))) :
    F 0 = 0 := by
  rcases hF with rfl | rfl | rfl | h
  · exact Int.floor_zero
  · exact Int.ceil_zero
  · exact round_zero
  · obtain rfl := Set.mem_singleton_iff.mp h
    norm_num [Int.ceil_eq_iff]

private theorem neg_one_pow_sub_card {ℓ c : ℕ} (hc : c ≤ ℓ) :
    (-1 : ℤ) ^ (ℓ - c) = (-1 : ℤ) ^ ℓ * (-1 : ℤ) ^ c := by
  have h1 : (-1 : ℤ) ^ ℓ = (-1 : ℤ) ^ (ℓ - c) * (-1 : ℤ) ^ c := by
    rw [← pow_add, Nat.sub_add_cancel hc]
  have h2 : (-1 : ℤ) ^ c * (-1 : ℤ) ^ c = 1 := by
    rw [← pow_add, ← two_mul]
    exact (even_two_mul c).neg_one_pow
  calc
    (-1 : ℤ) ^ (ℓ - c) = (-1 : ℤ) ^ (ℓ - c) * ((-1 : ℤ) ^ c * (-1 : ℤ) ^ c) := by
      rw [h2, mul_one]
    _ = ((-1 : ℤ) ^ (ℓ - c) * (-1 : ℤ) ^ c) * (-1 : ℤ) ^ c := by ring
    _ = (-1 : ℤ) ^ ℓ * (-1 : ℤ) ^ c := by rw [h1]

private theorem neg_one_pow_sub_card_of_pos {ℓ c : ℕ} (hc0 : 1 ≤ c) (hc : c ≤ ℓ) :
    (-1 : ℤ) ^ (ℓ - c) = (-1 : ℤ) ^ (ℓ + 1) * (-1 : ℤ) ^ (c - 1) := by
  rw [neg_one_pow_sub_card hc, pow_succ (-1 : ℤ) ℓ]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc0
  simp only [Nat.add_sub_cancel_left, pow_add, pow_one]
  ring

private theorem tverbergSum_m_zero {ℓ : ℕ} (F : ℝ → ℤ) (h0 : F 0 = 0)
    (a : Fin ℓ → ℤ) (k : ℤ) : tverbergSum F a 0 k = 0 := by
  simp [tverbergSum, h0]

private theorem tverbergSum_neg_func {ℓ : ℕ} (F G : ℝ → ℤ) (hFG : ∀ y : ℝ, G y = -F (-y))
    (a : Fin ℓ → ℤ) (m : ℕ) (k : ℤ) :
    tverbergSum G a m k = -tverbergSum F (-a) m (-k) := by
  simp only [tverbergSum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  have harg : (((-k + ∑ i ∈ T, (-a) i : ℤ) : ℝ) / m) = -(((k + ∑ i ∈ T, a i : ℤ) : ℝ) / m) := by
    simp only [Pi.neg_apply, Finset.sum_neg_distrib]
    push_cast
    ring
  rw [harg, hFG]
  ring

private theorem ceil_eq_neg_floor_neg (y : ℝ) : Int.ceil y = -Int.floor (-y) := by
  rw [Int.floor_neg, neg_neg]

private theorem roundDown_eq_neg_round_neg (y : ℝ) : ⌈y - 1 / 2⌉ = -round (-y) := by
  rw [round_eq, ← Int.ceil_neg]
  congr 1
  ring

private theorem tverbergSum_round_eq_floor_shift {ℓ : ℕ} (a : Fin ℓ → ℤ) {m : ℕ} (hm : 0 < m)
    (k : ℤ) :
    tverbergSum round a m k = tverbergSum Int.floor a m (k + (m / 2 : ℕ)) := by
  simp only [tverbergSum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [round_eq, (floor_ceil_div_add_half (k + ∑ i ∈ T, a i) m hm).1]
  have hnum : k + ∑ i ∈ T, a i + (m / 2 : ℕ) = k + (m / 2 : ℕ) + ∑ i ∈ T, a i := by ring
  rw [hnum]

private theorem tverbergSum_roundDown_eq_ceil_shift {ℓ : ℕ} (a : Fin ℓ → ℤ) {m : ℕ} (hm : 0 < m)
    (k : ℤ) :
    tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) a m k =
      tverbergSum Int.ceil a m (k - (m / 2 : ℕ)) := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [tverbergSum]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hrew : (((k + ∑ i ∈ T, a i : ℤ) : ℝ) / m - 1 / 2) =
      (((k + ∑ i ∈ T, a i - (m : ℤ) : ℤ) : ℝ) / m + 1 / 2) := by
    push_cast
    field_simp
    ring
  rw [hrew, (floor_ceil_div_add_half (k + ∑ i ∈ T, a i - (m : ℤ)) m hm).2]
  have hnum : k + ∑ i ∈ T, a i - (m : ℤ) + (((m + 1) / 2 : ℕ) : ℤ) =
      k - (m / 2 : ℕ) + ∑ i ∈ T, a i := by omega
  rw [hnum]

private theorem tverbergSum_neg_const_eq {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (F : ℝ → ℤ)
    (hF : F ∈ ({Int.floor, Int.ceil, round, fun y : ℝ => ⌈y - 1 / 2⌉} : Set (ℝ → ℤ)))
    (r : ℕ) (k : ℤ) :
    tverbergSum F (fun _ : Fin ℓ => -(r : ℤ)) (2 * r) k =
      tverbergSum F (fun _ : Fin ℓ => (r : ℤ)) (2 * r) k := by
  suffices ∀ j : ℕ, j ≤ ℓ →
      tverbergSum F (fun i : Fin ℓ => if i.val < j then (r : ℤ) else -(r : ℤ)) (2 * r) k =
        tverbergSum F (fun _ : Fin ℓ => -(r : ℤ)) (2 * r) k by
    have h := this ℓ le_rfl
    have hfun : (fun i : Fin ℓ => if i.val < ℓ then (r : ℤ) else -(r : ℤ)) =
        fun _ : Fin ℓ => (r : ℤ) := by
      funext i
      simp [i.isLt]
    rw [hfun] at h
    exact h.symm
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    let f : Fin ℓ → ℤ := fun i => if i.val < j then (r : ℤ) else -(r : ℤ)
    let idx : Fin ℓ := ⟨j, by omega⟩
    have hstep := (tverbergSum_periodic hℓ F hF f (2 * r) k idx 1).1
    have hupd : Function.update f idx (f idx + 1 * ((2 * r : ℕ) : ℤ)) =
        fun i : Fin ℓ => if i.val < j + 1 then (r : ℤ) else -(r : ℤ) := by
      funext i
      by_cases hi : i = idx
      · subst hi
        simp only [Function.update_self, f, idx, lt_self_iff_false, ↓reduceIte,
          Nat.lt_add_one]
        push_cast
        ring
      · rw [Function.update_of_ne hi]
        have hne : i.val ≠ j := fun h => hi (Fin.ext h)
        simp only [f]
        by_cases hlt : i.val < j
        · have hlt' : i.val < j + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬ i.val < j + 1 := by omega
          simp [hlt, hlt']
    rw [hupd] at hstep
    exact hstep.trans (ih (by omega))

private theorem tverbergSum_two (F : ℝ → ℤ) (a b : ℤ) (m : ℕ) (k : ℤ) :
    tverbergSum F ![a, b] m k =
      F ((k : ℝ) / m) - F (((k + a : ℤ) : ℝ) / m) - F (((k + b : ℤ) : ℝ) / m) +
        F (((k + a + b : ℤ) : ℝ) / m) := by
  have h : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  rw [tverbergSum, h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have h01 : ∑ i ∈ ({0, 1} : Finset (Fin 2)), ![a, b] i = a + b := by
    rw [Finset.sum_pair (by decide)]
    rfl
  simp only [Finset.card_empty, Finset.sum_empty, add_zero, Finset.card_singleton,
    Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    show ({0, 1} : Finset (Fin 2)).card = 2 by decide, h01, ← add_assoc]
  ring

private theorem sum_Icc_ite_gt (K c : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (if c < k then (1 : ℤ) else 0) = ((K - c : ℕ) : ℤ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    split_ifs <;> omega

private theorem tverbergSum_ceil_const_eq_of_le {ℓ : ℕ} {r k : ℕ} (hr : 0 < r)
    (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    tverbergSum Int.ceil (fun _ : Fin ℓ => (r : ℤ)) (2 * r) k =
      tverbergSum Int.ceil (fun _ : Fin ℓ => (r : ℤ)) (2 * r) r := by
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have h2r : (0 : ℝ) < ((2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * r)
  have hceil (t j : ℕ) (ht1 : 1 ≤ t) (htr : t ≤ r) :
      ⌈(((t : ℤ) + (j : ℤ) * (r : ℤ) : ℤ) : ℝ) / ((2 * r : ℕ) : ℝ)⌉ = ((j / 2 + 1 : ℕ) : ℤ) := by
    have ht1R : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    have htrR : (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast htr
    have hq1 : 2 * ((j / 2 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 2 * (j / 2) ≤ j)
    have hq2 : (j : ℝ) ≤ 2 * ((j / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : j ≤ 2 * (j / 2) + 1)
    rw [Int.ceil_eq_iff, lt_div_iff₀ h2r, div_le_iff₀ h2r]
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_mul, Nat.cast_ofNat]
    constructor <;> nlinarith
  simp only [tverbergSum]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hsum : ∑ _i ∈ T, (r : ℤ) = (T.card : ℤ) * (r : ℤ) := by simp
  rw [hsum, hceil k T.card hk1 hkr, hceil r T.card hr le_rfl]

private theorem split_univ {n : ℕ} (hn : 2 ≤ n) :
    ∃ (a b : Fin n) (s : Finset (Fin n)), a ∉ insert b s ∧ b ∉ s ∧
      insert a (insert b s) = univ ∧ s.card = n - 2 := by
  obtain ⟨a, t, ha, ht, hc⟩ := card_eq_succ.mp
    (show (univ : Finset (Fin n)).card = (n - 2 + 1) + 1 by simp; omega)
  obtain ⟨b, s, hb, rfl, hs⟩ := card_eq_succ.mp hc
  exact ⟨a, b, s, ha, hb, ht, hs⟩

private theorem tverbergSum_group_two {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {a b : Fin ℓ} {s : Finset (Fin ℓ)}
    (ha : a ∉ insert b s) (hb : b ∉ s) (hu : insert a (insert b s) = univ) (hc : s.card = ℓ - 2)
    (F : ℝ → ℤ) (x : Fin ℓ → ℤ) (m : ℕ) (k : ℤ) :
    tverbergSum F x m k =
      ∑ S ∈ s.powerset, (-1 : ℤ) ^ (ℓ - S.card) *
        tverbergSum F ![x a, x b] m (k + ∑ i ∈ S, x i) := by
  have h1 : tverbergSum F x m k =
      ∑ T ∈ (univ : Finset (Fin ℓ)).powerset,
        (-1 : ℤ) ^ (ℓ - T.card) * F (((k + ∑ i ∈ T, x i : ℤ) : ℝ) / m) := by
    rw [tverbergSum, powerset_univ]
  rw [h1, ← hu, sum_powerset_insert ha, sum_powerset_insert hb, sum_powerset_insert hb,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  have hsub := mem_powerset.mp hS
  have hbS : b ∉ S := notMem_mono hsub hb
  have haS : a ∉ S := notMem_mono (hsub.trans (subset_insert b s)) ha
  have habS : a ∉ insert b S := notMem_mono (insert_subset_insert b hsub) ha
  have hSc : S.card ≤ ℓ - 2 := (card_le_card hsub).trans hc.le
  have cb : (insert b S).card = S.card + 1 := card_insert_of_notMem hbS
  have ca : (insert a S).card = S.card + 1 := card_insert_of_notMem haS
  have cab : (insert a (insert b S)).card = S.card + 2 := by
    rw [card_insert_of_notMem habS, cb]
  have hsb : (-1 : ℤ) ^ (ℓ - (S.card + 1)) = -(-1 : ℤ) ^ (ℓ - S.card) := by
    have hlt : 1 ≤ ℓ - S.card := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt
    have heq : ℓ - (S.card + 1) = d := by omega
    rw [heq, hd, pow_add, pow_one]
    ring
  have hsab : (-1 : ℤ) ^ (ℓ - (S.card + 2)) = (-1 : ℤ) ^ (ℓ - S.card) := by
    have hlt : 2 ≤ ℓ - S.card := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt
    have heq : ℓ - (S.card + 2) = d := by omega
    rw [heq, hd, pow_add]
    ring
  rw [cb, ca, cab, hsb, hsab, sum_insert hbS, sum_insert haS, sum_insert habS, sum_insert hbS,
    tverbergSum_two]
  have e1 : k + (x b + ∑ i ∈ S, x i) = k + ∑ i ∈ S, x i + x b := by ring
  have e2 : k + (x a + ∑ i ∈ S, x i) = k + ∑ i ∈ S, x i + x a := by ring
  have e3 : k + (x a + (x b + ∑ i ∈ S, x i)) = k + ∑ i ∈ S, x i + x a + x b := by ring
  rw [e1, e2, e3]
  ring

private theorem sum_Icc_shift (f : ℕ → ℤ) (K d : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, f (k + d) =
      (∑ j ∈ Finset.Icc 1 (K + d), f j) - ∑ j ∈ Finset.Icc 1 d, f j := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 : K + 1 + d = (K + d) + 1 := by omega
    rw [Finset.sum_Icc_succ_top (by omega), ih, h1, Finset.sum_Icc_succ_top (by omega)]
    ring

/-- **Tverberg's sum in terms of the inclusion-exclusion-like sum.** Let $F$ be one of
$\lfloor \cdot \rfloor$, $\lceil \cdot \rceil$, $r^+(y) = \lfloor y + 1/2 \rfloor$ and
$r^-(y) = \lceil y - 1/2 \rceil$. For real numbers $x_1, \dots, x_n$ let
$g(x_1, \dots, x_n) =
\sum_{\emptyset \ne U \subseteq \{1, \dots, n\}} (-1)^{|U| - 1} F(\sum_{i \in U} x_i)$
be the inclusion-exclusion-like sum of $F$. For every natural number $\ell$, integers
$a_1, \dots, a_\ell$, a natural number $m$ and an integer $k$, let
$f(a, m, k) =
\sum_{U \subseteq \{1, \dots, \ell\}} (-1)^{\ell - |U|} F((k + \sum_{i \in U} a_i)/m)$
be Tverberg's sum of $F$, with $x/0 = 0$. Then
$f(a, m, 0) = (-1)^{\ell+1} g(a_1/m, \dots, a_\ell/m)$ and
$f(a, m, k) = (-1)^{\ell} g(a_1/m, \dots, a_\ell/m, k/m) + (-1)^{\ell+1} g(a_1/m, \dots, a_\ell/m)$.

The paper assumes $\ell \ge 2$ and $m \ge 1$; the identities hold without these hypotheses.

Source: Kritkhajohn Onphaeng, Tammatada Khemaratchatakumthorn, Prapanpong Pongsriiam,
*Inequalities for Inclusion-Exclusion-Like Sums Involving the Ceiling and the Nearest Integer
Functions*, INTEGERS 25 (2025), Article A45, Lemma 2. -/
public theorem tverbergSum_eq_inclExclLikeSum {ℓ : ℕ} (F : ℝ → ℤ)
    (hF : F ∈ ({Int.floor, Int.ceil, round, fun y : ℝ => ⌈y - 1 / 2⌉} : Set (ℝ → ℤ)))
    (a : Fin ℓ → ℤ) (m : ℕ) :
    tverbergSum F a m 0 = (-1) ^ (ℓ + 1) * inclExclLikeSum F (fun i => (a i : ℝ) / m) ∧
      ∀ k : ℤ, tverbergSum F a m k =
        (-1) ^ ℓ * inclExclLikeSum F (Fin.snoc (fun i => (a i : ℝ) / m) ((k : ℝ) / m)) +
          (-1) ^ (ℓ + 1) * inclExclLikeSum F (fun i => (a i : ℝ) / m) := by
  have h0 : F 0 = 0 := rounding_apply_zero F hF
  let x : Fin ℓ → ℝ := fun i => (a i : ℝ) / m
  constructor
  · rw [tverbergSum, inclExclLikeSum, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.filter_subset (fun T : Finset (Fin ℓ) => T.Nonempty)
      Finset.univ)]
    · refine Finset.sum_congr rfl fun T hT => ?_
      have hne : T.Nonempty := (Finset.mem_filter.mp hT).2
      have hle : T.card ≤ ℓ := by simpa using T.card_le_univ
      have harg : (((0 + ∑ i ∈ T, a i : ℤ) : ℝ) / m) = ∑ i ∈ T, x i := by
        simp only [zero_add, Int.cast_sum, div_eq_mul_inv, Finset.sum_mul, x]
      rw [harg, neg_one_pow_sub_card_of_pos (Finset.card_pos.mpr hne) hle, mul_assoc]
    · intro T _ hT
      have hempty : T = ∅ := by
        by_contra hne
        exact hT (Finset.mem_filter.mpr ⟨Finset.mem_univ T, Finset.nonempty_iff_ne_empty.mpr hne⟩)
      subst hempty
      simp [h0]
  · intro k
    let c : ℝ := (k : ℝ) / m
    have hsplit : inclExclLikeSum F (Fin.snoc x c) =
        (∑ T : Finset (Fin ℓ), (-1 : ℤ) ^ T.card * F (((k + ∑ i ∈ T, a i : ℤ) : ℝ) / m)) +
          inclExclLikeSum F x := by
      rw [inclExclLikeSum, ← Finset.sum_filter_add_sum_filter_not _ (fun U => Fin.last ℓ ∈ U)]
      congr 1
      · symm
        refine Finset.sum_nbij (fun T : Finset (Fin ℓ) =>
            insert (Fin.last ℓ) (T.map Fin.castSuccEmb)) ?_ ?_ ?_ ?_
        · intro T _
          simp
        · intro T₁ _ T₂ _ hEq
          have h1 : Fin.last ℓ ∉ T₁.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
          have h2 : Fin.last ℓ ∉ T₂.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
          have herase := congrArg (fun U => U.erase (Fin.last ℓ)) hEq
          rw [Finset.erase_insert h1, Finset.erase_insert h2] at herase
          exact Finset.map_injective Fin.castSuccEmb herase
        · intro U hU
          have hlast : Fin.last ℓ ∈ U := (Finset.mem_filter.mp hU).2
          refine ⟨Finset.univ.filter (fun i : Fin ℓ => i.castSucc ∈ U), Finset.mem_univ _, ?_⟩
          ext j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · simp [hlast]
          · simp [Fin.castSucc_ne_last]
        · intro T _
          have hnot : Fin.last ℓ ∉ T.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
          rw [Finset.card_insert_of_notMem hnot, Finset.card_map, Nat.add_sub_cancel,
            Finset.sum_insert hnot, Finset.sum_map]
          have hsum : (Fin.snoc x c : Fin (ℓ + 1) → ℝ) (Fin.last ℓ) +
              ∑ i ∈ T, (Fin.snoc x c : Fin (ℓ + 1) → ℝ) (Fin.castSuccEmb i) =
              (((k + ∑ i ∈ T, a i : ℤ) : ℝ) / m) := by
            simp only [Fin.snoc_last, Fin.castSuccEmb_apply, Fin.snoc_castSucc, c, x,
              Int.cast_add, Int.cast_sum, div_eq_mul_inv]
            rw [← Finset.sum_mul, ← add_mul]
          rw [hsum]
      · symm
        rw [inclExclLikeSum]
        refine Finset.sum_nbij (fun T : Finset (Fin ℓ) => T.map Fin.castSuccEmb) ?_ ?_ ?_ ?_
        · intro T hT
          have hne : T.Nonempty := (Finset.mem_filter.mp hT).2
          simp [hne.map, Fin.castSucc_ne_last]
        · intro T₁ _ T₂ _ hEq
          exact Finset.map_injective Fin.castSuccEmb hEq
        · intro U hU
          have hU' := Finset.mem_filter.mp hU
          have hneU : U.Nonempty := (Finset.mem_filter.mp hU'.1).2
          have hlast : Fin.last ℓ ∉ U := hU'.2
          let T := Finset.univ.filter (fun i : Fin ℓ => i.castSucc ∈ U)
          have hmap : T.map Fin.castSuccEmb = U := by
            ext j
            refine Fin.lastCases ?_ (fun i => ?_) j
            · simp [hlast, Fin.castSucc_ne_last]
            · simp [T]
          have hneT : T.Nonempty := by
            obtain ⟨j, hj⟩ := hneU
            refine Fin.lastCases (fun h => (hlast h).elim) (fun i hi => ⟨i, by simp [T, hi]⟩) j hj
          exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hneT⟩, hmap⟩
        · intro T _
          simp only [Finset.card_map, Finset.sum_map, Fin.castSuccEmb_apply, Fin.snoc_castSucc]
    rw [hsplit, mul_add, pow_succ (-1 : ℤ) ℓ]
    have hcancel : (-1 : ℤ) ^ ℓ * inclExclLikeSum F x +
        (-1 : ℤ) ^ ℓ * (-1 : ℤ) * inclExclLikeSum F x = 0 := by ring
    rw [add_assoc, hcancel, add_zero, tverbergSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hle : T.card ≤ ℓ := by simpa using T.card_le_univ
    rw [neg_one_pow_sub_card hle, mul_assoc]

/-- **Sharp bounds for Tverberg's floor sum.** Let $\ell \ge 2$ and let $F = \lfloor \cdot \rfloor$.
For integers $a_1, \dots, a_\ell$, a natural number $m$ and an integer $k$, let
$f(a, m, k) =
\sum_{U \subseteq \{1, \dots, \ell\}} (-1)^{\ell - |U|} F((k + \sum_{i \in U} a_i)/m)$
be Tverberg's sum of $F$, with $x/0 = 0$. Then $-2^{\ell-2} \le f(a, m, k) \le 2^{\ell-2}$ for
all such $a$, $m$ and $k$. Both bounds are attained: for every integer $r \ge 1$, if $a_i = r$
for all $i$ and $m = 2r$, then $f(a, m, 0) = (-1)^{\ell} 2^{\ell-2}$ and
$f(a, m, r) = (-1)^{\ell+1} 2^{\ell-2}$.

This bound is due to Onphaeng and Pongsriiam. The paper states the equality cases separately for
odd and even $\ell$.

Source: Kritkhajohn Onphaeng, Tammatada Khemaratchatakumthorn, Prapanpong Pongsriiam,
*Inequalities for Inclusion-Exclusion-Like Sums Involving the Ceiling and the Nearest Integer
Functions*, INTEGERS 25 (2025), Article A45, Lemma 4. -/
public theorem tverbergSum_floor_bounds {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (∀ (a : Fin ℓ → ℤ) (m : ℕ) (k : ℤ),
      -2 ^ (ℓ - 2) ≤ tverbergSum Int.floor a m k ∧ tverbergSum Int.floor a m k ≤ 2 ^ (ℓ - 2)) ∧
      ∀ r : ℕ, 0 < r →
        tverbergSum Int.floor (fun _ : Fin ℓ => (r : ℤ)) (2 * r) 0 = (-1) ^ ℓ * 2 ^ (ℓ - 2) ∧
          tverbergSum Int.floor (fun _ : Fin ℓ => (r : ℤ)) (2 * r) r = (-1) ^ (ℓ + 1) * 2 ^ (ℓ - 2)
    := by
  obtain ⟨hB, hW⟩ := tverbergSum_round_bounds hℓ
  constructor
  · intro a m k
    rcases eq_or_ne m 0 with rfl | hm
    · rw [tverbergSum_m_zero Int.floor Int.floor_zero]
      have hpos : (0 : ℤ) ≤ 2 ^ (ℓ - 2) := by positivity
      omega
    · have hsh := tverbergSum_round_eq_floor_shift a (Nat.pos_of_ne_zero hm) (k - (m / 2 : ℕ))
      rw [sub_add_cancel] at hsh
      rw [← hsh]
      exact hB a m (k - (m / 2 : ℕ))
  · intro r hr
    have h2r : 0 < 2 * r := by omega
    have hdiv : 2 * r / 2 = r := by omega
    obtain ⟨hw0, hwr⟩ := hW r hr
    have hsh0 := tverbergSum_round_eq_floor_shift (fun _ : Fin ℓ => (r : ℤ)) h2r (-(r : ℤ))
    have hshr := tverbergSum_round_eq_floor_shift (fun _ : Fin ℓ => (r : ℤ)) h2r 0
    rw [hdiv, neg_add_cancel] at hsh0
    rw [hdiv, zero_add] at hshr
    have hper := (tverbergSum_periodic hℓ round (by simp) (fun _ : Fin ℓ => (r : ℤ)) (2 * r)
      (-(r : ℤ)) ⟨0, by omega⟩ 1).2
    have heq : -(r : ℤ) + 1 * ((2 * r : ℕ) : ℤ) = (r : ℤ) := by push_cast; ring
    rw [heq] at hper
    exact ⟨by rw [← hsh0, ← hper, hwr], by rw [← hshr, hw0]⟩

/-- **Extrema of the floor inclusion-exclusion-like sum.** Let $n \ge 2$ and let $g_1$ be the
inclusion-exclusion-like sum $g^{(F)}$ in $n$ real variables with $F$ the floor function. Then
$-2^{n-2} \le g_1(x) \le 2^{n-2} - 1$ for every $x \in \mathbb{R}^n$; the minimum $-2^{n-2}$ is
attained at the point with all coordinates $1/2$, and the maximum $2^{n-2} - 1$ at the point with
all coordinates $1/2 - 1/n^2$.

Source: Kritkhajohn Onphaeng, Tammatada Khemaratchatakumthorn, Prapanpong Pongsriiam,
*Inequalities for Inclusion-Exclusion-Like Sums Involving the Ceiling and the Nearest Integer
Functions*, INTEGERS 25 (2025), Article A45, Lemma 5. -/
public theorem inclExclLikeSum_floor_extrema {n : ℕ} (hn : 2 ≤ n) :
    (∀ x : Fin n → ℝ, -2 ^ (n - 2) ≤ inclExclLikeSum Int.floor x ∧
      inclExclLikeSum Int.floor x ≤ 2 ^ (n - 2) - 1) ∧
      inclExclLikeSum Int.floor (fun _ : Fin n => (1 / 2 : ℝ)) = -2 ^ (n - 2) ∧
      inclExclLikeSum Int.floor (fun _ : Fin n => 1 / 2 - 1 / (n : ℝ) ^ 2) = 2 ^ (n - 2) - 1 := by
  obtain ⟨hbounds, hhalf, hbelow, _⟩ := inclExclLikeSum_bounds_summary hn
  exact ⟨fun x => (hbounds x).1, hhalf.1, hbelow.1⟩

/-- **Extrema of the round-half-up inclusion-exclusion-like sum.** Let $n \ge 2$ and let $g_3$ be
the inclusion-exclusion-like sum $g^{(F)}$ in $n$ real variables with
$F(y) = \lfloor y + 1/2 \rfloor$, the nearest integer to $y$ with ties rounded up. Then
$-2^{n-2} \le g_3(x) \le 2^{n-2}$ for every $x \in \mathbb{R}^n$; the minimum $-2^{n-2}$ is
attained at the point with all coordinates $1/2 - 1/n^2$, and the maximum $2^{n-2}$ at the point
with all coordinates $1/2$.

Source: Kritkhajohn Onphaeng, Tammatada Khemaratchatakumthorn, Prapanpong Pongsriiam,
*Inequalities for Inclusion-Exclusion-Like Sums Involving the Ceiling and the Nearest Integer
Functions*, INTEGERS 25 (2025), Article A45, Theorem 2. -/
public theorem inclExclLikeSum_round_extrema {n : ℕ} (hn : 2 ≤ n) :
    (∀ x : Fin n → ℝ, -2 ^ (n - 2) ≤ inclExclLikeSum round x ∧
      inclExclLikeSum round x ≤ 2 ^ (n - 2)) ∧
      inclExclLikeSum round (fun _ : Fin n => 1 / 2 - 1 / (n : ℝ) ^ 2) = -2 ^ (n - 2) ∧
      inclExclLikeSum round (fun _ : Fin n => (1 / 2 : ℝ)) = 2 ^ (n - 2) := by
  obtain ⟨hbounds, hhalf, hbelow, _⟩ := inclExclLikeSum_bounds_summary hn
  exact ⟨fun x => (hbounds x).2.2.1, by linarith [hbelow.1, hbelow.2], hhalf.2.2.2⟩

/-- **Extrema of the round-half-down inclusion-exclusion-like sum.** Let $n \ge 2$ and let $g_4$
be the inclusion-exclusion-like sum $g^{(F)}$ in $n$ real variables with
$F(y) = \lceil y - 1/2 \rceil$, the nearest integer to $y$ with ties rounded down. Then
$-2^{n-2} \le g_4(x) \le 2^{n-2}$ for every $x \in \mathbb{R}^n$; the minimum $-2^{n-2}$ is
attained at the point with all coordinates $1/2$, and the maximum $2^{n-2}$ at the point with all
coordinates $1/2 + 1/n^2$.

Source: Kritkhajohn Onphaeng, Tammatada Khemaratchatakumthorn, Prapanpong Pongsriiam,
*Inequalities for Inclusion-Exclusion-Like Sums Involving the Ceiling and the Nearest Integer
Functions*, INTEGERS 25 (2025), Article A45, Theorem 3. -/
public theorem inclExclLikeSum_roundDown_extrema {n : ℕ} (hn : 2 ≤ n) :
    (∀ x : Fin n → ℝ, -2 ^ (n - 2) ≤ inclExclLikeSum (fun y : ℝ => ⌈y - 1 / 2⌉) x ∧
      inclExclLikeSum (fun y : ℝ => ⌈y - 1 / 2⌉) x ≤ 2 ^ (n - 2)) ∧
      inclExclLikeSum (fun y : ℝ => ⌈y - 1 / 2⌉) (fun _ : Fin n => (1 / 2 : ℝ)) = -2 ^ (n - 2) ∧
      inclExclLikeSum (fun y : ℝ => ⌈y - 1 / 2⌉) (fun _ : Fin n => 1 / 2 + 1 / (n : ℝ) ^ 2) =
        2 ^ (n - 2) := by
  obtain ⟨hbounds, hhalf, _, habove⟩ := inclExclLikeSum_bounds_summary hn
  exact ⟨fun x => (hbounds x).2.2.2, hhalf.2.1, by linarith [habove.1, habove.2]⟩

/-- **Sharp bounds for Tverberg's ceiling sum.** Let $\ell \ge 2$ and let $F = \lceil \cdot \rceil$.
For integers $a_1, \dots, a_\ell$, a natural number $m$ and an integer $k$, let
$f(a, m, k) =
\sum_{U \subseteq \{1, \dots, \ell\}} (-1)^{\ell - |U|} F((k + \sum_{i \in U} a_i)/m)$
be Tverberg's sum of $F$, with $x/0 = 0$. Then $-2^{\ell-2} \le f(a, m, k) \le 2^{\ell-2}$ for
all such $a$, $m$ and $k$. Both bounds are attained: for every integer $r \ge 1$, if $a_i = r$
for all $i$ and $m = 2r$, then $f(a, m, 0) = (-1)^{\ell+1} 2^{\ell-2}$ and
$f(a, m, r) = (-1)^{\ell} 2^{\ell-2}$.

The paper states the equality cases separately for odd and even $\ell$.

Source: Kritkhajohn Onphaeng, Tammatada Khemaratchatakumthorn, Prapanpong Pongsriiam,
*Inequalities for Inclusion-Exclusion-Like Sums Involving the Ceiling and the Nearest Integer
Functions*, INTEGERS 25 (2025), Article A45, Theorem 4. -/
public theorem tverbergSum_ceil_bounds {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (∀ (a : Fin ℓ → ℤ) (m : ℕ) (k : ℤ),
      -2 ^ (ℓ - 2) ≤ tverbergSum Int.ceil a m k ∧ tverbergSum Int.ceil a m k ≤ 2 ^ (ℓ - 2)) ∧
      ∀ r : ℕ, 0 < r →
        tverbergSum Int.ceil (fun _ : Fin ℓ => (r : ℤ)) (2 * r) 0 = (-1) ^ (ℓ + 1) * 2 ^ (ℓ - 2) ∧
          tverbergSum Int.ceil (fun _ : Fin ℓ => (r : ℤ)) (2 * r) r = (-1) ^ ℓ * 2 ^ (ℓ - 2) := by
  obtain ⟨hB, hW⟩ := tverbergSum_floor_bounds hℓ
  constructor
  · intro a m k
    rw [tverbergSum_neg_func Int.floor Int.ceil ceil_eq_neg_floor_neg]
    have h := hB (-a) m (-k)
    omega
  · intro r hr
    obtain ⟨hw0, hwr⟩ := hW r hr
    have hper := (tverbergSum_periodic hℓ Int.floor (by simp) (fun _ : Fin ℓ => (r : ℤ)) (2 * r)
      (-(r : ℤ)) ⟨0, by omega⟩ 1).2
    have heq : -(r : ℤ) + 1 * ((2 * r : ℕ) : ℤ) = (r : ℤ) := by push_cast; ring
    rw [heq] at hper
    constructor
    · rw [tverbergSum_neg_func Int.floor Int.ceil ceil_eq_neg_floor_neg, neg_zero]
      change -tverbergSum Int.floor (fun _ : Fin ℓ => -(r : ℤ)) (2 * r) 0 = _
      rw [tverbergSum_neg_const_eq hℓ Int.floor (by simp), hw0, pow_succ]
      ring
    · rw [tverbergSum_neg_func Int.floor Int.ceil ceil_eq_neg_floor_neg]
      change -tverbergSum Int.floor (fun _ : Fin ℓ => -(r : ℤ)) (2 * r) (-(r : ℤ)) = _
      rw [tverbergSum_neg_const_eq hℓ Int.floor (by simp), ← hper, hwr, pow_succ]
      ring

/-- **Sharp bounds for Tverberg's sum with rounding half down.** Let $\ell \ge 2$ and let $F$ be
rounding to the nearest integer with ties rounded down, $F(y) = \lceil y - 1/2 \rceil$.
For integers $a_1, \dots, a_\ell$, a natural number $m$ and an integer $k$, let
$f(a, m, k) =
\sum_{U \subseteq \{1, \dots, \ell\}} (-1)^{\ell - |U|} F((k + \sum_{i \in U} a_i)/m)$
be Tverberg's sum of $F$, with $x/0 = 0$. Then $-2^{\ell-2} \le f(a, m, k) \le 2^{\ell-2}$ for
all such $a$, $m$ and $k$. Both bounds are attained: for every integer $r \ge 1$, if $a_i = r$
for all $i$ and $m = 2r$, then $f(a, m, 0) = (-1)^{\ell} 2^{\ell-2}$ and
$f(a, m, r) = (-1)^{\ell+1} 2^{\ell-2}$.

The paper states the equality cases separately for odd and even $\ell$.

Source: Kritkhajohn Onphaeng, Tammatada Khemaratchatakumthorn, Prapanpong Pongsriiam,
*Inequalities for Inclusion-Exclusion-Like Sums Involving the Ceiling and the Nearest Integer
Functions*, INTEGERS 25 (2025), Article A45, Theorem 6. -/
public theorem tverbergSum_roundDown_bounds {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (∀ (a : Fin ℓ → ℤ) (m : ℕ) (k : ℤ),
      -2 ^ (ℓ - 2) ≤ tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) a m k ∧
        tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) a m k ≤ 2 ^ (ℓ - 2)) ∧
      ∀ r : ℕ, 0 < r →
        tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) (fun _ : Fin ℓ => (r : ℤ)) (2 * r) 0 =
            (-1) ^ ℓ * 2 ^ (ℓ - 2) ∧
          tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) (fun _ : Fin ℓ => (r : ℤ)) (2 * r) r =
            (-1) ^ (ℓ + 1) * 2 ^ (ℓ - 2) := by
  obtain ⟨hB, hW⟩ := tverbergSum_round_bounds hℓ
  constructor
  · intro a m k
    rw [tverbergSum_neg_func round (fun y : ℝ => ⌈y - 1 / 2⌉) roundDown_eq_neg_round_neg]
    have h := hB (-a) m (-k)
    omega
  · intro r hr
    obtain ⟨hw0, hwr⟩ := hW r hr
    have hper := (tverbergSum_periodic hℓ round (by simp) (fun _ : Fin ℓ => (r : ℤ)) (2 * r)
      (-(r : ℤ)) ⟨0, by omega⟩ 1).2
    have heq : -(r : ℤ) + 1 * ((2 * r : ℕ) : ℤ) = (r : ℤ) := by push_cast; ring
    rw [heq] at hper
    constructor
    · rw [tverbergSum_neg_func round (fun y : ℝ => ⌈y - 1 / 2⌉) roundDown_eq_neg_round_neg,
        neg_zero]
      change -tverbergSum round (fun _ : Fin ℓ => -(r : ℤ)) (2 * r) 0 = _
      rw [tverbergSum_neg_const_eq hℓ round (by simp), hw0, pow_succ]
      ring
    · rw [tverbergSum_neg_func round (fun y : ℝ => ⌈y - 1 / 2⌉) roundDown_eq_neg_round_neg]
      change -tverbergSum round (fun _ : Fin ℓ => -(r : ℤ)) (2 * r) (-(r : ℤ)) = _
      rw [tverbergSum_neg_const_eq hℓ round (by simp), ← hper, hwr, pow_succ]
      ring

/-- **Sharp bounds for two-term tail sums of Tverberg's ceiling sum.** For integers $a, b$ and
natural numbers $m, K$, let
$T(a, b, m, K) = \sum_{k=1}^{K} f^{(\lceil \cdot \rceil)}((a, b), m, k)$, where
$f^{(\lceil \cdot \rceil)}$ is Tverberg's sum with $F$ the ceiling function. Then
$0 \le T(a, b, m, K) \le \lfloor m/2 \rfloor$ for all such $a, b, m, K$. Moreover, for every
natural number $r$, $T(r, r, 2r, 2r) = 0$ and $T(r, r, 2r, r) = r$.

The paper assumes $m, K \ge 1$; for $m = 0$ or $K = 0$ the sum is $0$, so these hypotheses are
not needed.

Source: Kritkhajohn Onphaeng, Tammatada Khemaratchatakumthorn, Prapanpong Pongsriiam,
*Inequalities for Inclusion-Exclusion-Like Sums Involving the Ceiling and the Nearest Integer
Functions*, INTEGERS 25 (2025), Article A45, Theorem 7. -/
public theorem tverbergTailSum_ceil_two_bounds :
    (∀ (a b : ℤ) (m K : ℕ), 0 ≤ ∑ k ∈ Finset.Icc 1 K, tverbergSum Int.ceil ![a, b] m k ∧
      ∑ k ∈ Finset.Icc 1 K, tverbergSum Int.ceil ![a, b] m k ≤ ((m / 2 : ℕ) : ℤ)) ∧
      ∀ r : ℕ, ∑ k ∈ Finset.Icc 1 (2 * r), tverbergSum Int.ceil ![(r : ℤ), r] (2 * r) k = 0 ∧
        ∑ k ∈ Finset.Icc 1 r, tverbergSum Int.ceil ![(r : ℤ), r] (2 * r) k = r := by
  constructor
  · intro a b m K
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [tverbergSum_m_zero Int.ceil Int.ceil_zero]
    have hm : 0 < m := Nat.pos_of_ne_zero hm0
    have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    let A : ℕ := (a % (m : ℤ)).toNat
    let B : ℕ := (b % (m : ℤ)).toNat
    have hA_lt : A < m := by
      have h1 := Int.emod_lt_of_pos a hmZ
      have h2 := Int.emod_nonneg a hmZ.ne'
      omega
    have hB_lt : B < m := by
      have h1 := Int.emod_lt_of_pos b hmZ
      have h2 := Int.emod_nonneg b hmZ.ne'
      omega
    have hA_eq : (A : ℤ) + (a / (m : ℤ)) * (m : ℤ) = a := by
      have h1 := Int.emod_nonneg a hmZ.ne'
      have h2 := Int.emod_add_mul_ediv a (m : ℤ)
      have h3 : (A : ℤ) = a % (m : ℤ) := Int.toNat_of_nonneg h1
      linarith
    have hB_eq : (B : ℤ) + (b / (m : ℤ)) * (m : ℤ) = b := by
      have h1 := Int.emod_nonneg b hmZ.ne'
      have h2 := Int.emod_add_mul_ediv b (m : ℤ)
      have h3 : (B : ℤ) = b % (m : ℤ) := Int.toNat_of_nonneg h1
      linarith
    have hredA : ∑ k ∈ Finset.Icc 1 K, tverbergSum Int.ceil ![a, b] m k =
        ∑ k ∈ Finset.Icc 1 K, tverbergSum Int.ceil ![(A : ℤ), b] m k := by
      have hper := (((tverbergPartialSum_vanish_and_periodic (by decide : 2 ≤ 2)
        ![(A : ℤ), b] m).2 Int.ceil (by simp)).2 0 0).2 K 0 (a / (m : ℤ))
      have hupd : Function.update ![(A : ℤ), b] 0
          (![(A : ℤ), b] 0 + (a / (m : ℤ)) * (m : ℤ)) = ![a, b] := by
        funext i; fin_cases i <;> simp [hA_eq]
      rw [hupd] at hper
      exact hper
    have hredB : ∑ k ∈ Finset.Icc 1 K, tverbergSum Int.ceil ![(A : ℤ), b] m k =
        ∑ k ∈ Finset.Icc 1 K, tverbergSum Int.ceil ![(A : ℤ), (B : ℤ)] m k := by
      have hper := (((tverbergPartialSum_vanish_and_periodic (by decide : 2 ≤ 2)
        ![(A : ℤ), (B : ℤ)] m).2 Int.ceil (by simp)).2 0 0).2 K 1 (b / (m : ℤ))
      have hupd : Function.update ![(A : ℤ), (B : ℤ)] 1
          (![(A : ℤ), (B : ℤ)] 1 + (b / (m : ℤ)) * (m : ℤ)) = ![(A : ℤ), b] := by
        funext i; fin_cases i <;> simp [hB_eq]
      rw [hupd] at hper
      exact hper
    have hredK : ∑ k ∈ Finset.Icc 1 K, tverbergSum Int.ceil ![(A : ℤ), (B : ℤ)] m k =
        ∑ k ∈ Finset.Icc 1 (K % m), tverbergSum Int.ceil ![(A : ℤ), (B : ℤ)] m k := by
      have hper := (((tverbergPartialSum_vanish_and_periodic (by decide : 2 ≤ 2)
        ![(A : ℤ), (B : ℤ)] m).2 Int.ceil (by simp)).2 (K % m) (K / m)).1
      have hK : K % m + K / m * m = K := by
        rw [mul_comm]
        exact Nat.mod_add_div K m
      rw [hK] at hper
      exact hper
    rw [hredA, hredB, hredK]
    set K' := K % m
    have hK'_lt : K' < m := Nat.mod_lt K hm
    have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 K') :
        tverbergSum Int.ceil ![(A : ℤ), (B : ℤ)] m k =
          (if m - (A + B) < k then (1 : ℤ) else 0) +
            (if 2 * m - (A + B) < k then (1 : ℤ) else 0) -
            (if m - A < k then (1 : ℤ) else 0) -
            (if m - B < k then (1 : ℤ) else 0) := by
      rw [Finset.mem_Icc] at hk
      rw [tverbergSum_two]
      have hc0 : ⌈((k : ℤ) : ℝ) / (m : ℝ)⌉ = 1 := by
        rw [Int.ceil_eq_iff, lt_div_iff₀ hmR, div_le_iff₀ hmR]
        push_cast; norm_num
        exact ⟨by exact_mod_cast (by omega : 0 < k), by exact_mod_cast (by omega : k ≤ m)⟩
      have hc1 (X : ℕ) (hX : X < m) :
          ⌈(((k : ℤ) + (X : ℤ) : ℤ) : ℝ) / (m : ℝ)⌉ =
            1 + if m - X < k then (1 : ℤ) else 0 := by
        split_ifs with hlt <;>
          (rw [Int.ceil_eq_iff, lt_div_iff₀ hmR, div_le_iff₀ hmR]; push_cast; norm_num;
            constructor <;> exact_mod_cast (by omega : _))
      have hc2 : ⌈(((k : ℤ) + (A : ℤ) + (B : ℤ) : ℤ) : ℝ) / (m : ℝ)⌉ =
          1 + (if m - (A + B) < k then (1 : ℤ) else 0) +
            (if 2 * m - (A + B) < k then (1 : ℤ) else 0) := by
        split_ifs with h1 h2 <;>
          (rw [Int.ceil_eq_iff, lt_div_iff₀ hmR, div_le_iff₀ hmR]; push_cast; norm_num;
            constructor <;> exact_mod_cast (by omega : _))
      rw [hc0, hc1 A hA_lt, hc1 B hB_lt, hc2]
      ring
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_Icc_ite_gt]
    omega
  · intro r
    constructor
    · exact ((tverbergPartialSum_vanish_and_periodic (by decide : 2 ≤ 2)
        ![(r : ℤ), r] (2 * r)).2 Int.ceil (by simp)).1
    · rcases eq_or_ne r 0 with rfl | hr0
      · simp
      have hr : 0 < r := Nat.pos_of_ne_zero hr0
      have hvec : ![(r : ℤ), (r : ℤ)] = fun _ : Fin 2 => (r : ℤ) := by
        funext i; fin_cases i <;> rfl
      rw [hvec]
      have hcongr : ∑ k ∈ Finset.Icc 1 r,
          tverbergSum Int.ceil (fun _ : Fin 2 => (r : ℤ)) (2 * r) k =
          ∑ _k ∈ Finset.Icc 1 r, (1 : ℤ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_Icc] at hk
        rw [tverbergSum_ceil_const_eq_of_le hr hk.1 hk.2,
          ((tverbergSum_ceil_bounds (by decide : 2 ≤ 2)).2 r hr).2]
        norm_num
      rw [hcongr, Finset.sum_const, Nat.card_Icc]
      simp

private theorem sum_Icc_tverbergSum_ceil_two_shift (a b : ℤ) {m : ℕ} (hm : 0 < m) (c : ℤ)
    (K : ℕ) :
    -((m / 2 : ℕ) : ℤ) ≤
        ∑ k ∈ Finset.Icc 1 K, tverbergSum Int.ceil ![a, b] m ((k : ℤ) + c) ∧
      ∑ k ∈ Finset.Icc 1 K, tverbergSum Int.ceil ![a, b] m ((k : ℤ) + c) ≤
        ((m / 2 : ℕ) : ℤ) := by
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  let d : ℕ := (c % (m : ℤ)).toNat
  have hc_eq : (d : ℤ) + (c / (m : ℤ)) * (m : ℤ) = c := by
    have h1 := Int.emod_nonneg c hmZ.ne'
    have h2 := Int.emod_add_mul_ediv c (m : ℤ)
    have h3 : (d : ℤ) = c % (m : ℤ) := Int.toNat_of_nonneg h1
    linarith
  have hcongr : ∑ k ∈ Finset.Icc 1 K, tverbergSum Int.ceil ![a, b] m ((k : ℤ) + c) =
      ∑ k ∈ Finset.Icc 1 K, tverbergSum Int.ceil ![a, b] m (((k + d : ℕ) : ℤ)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hper := (tverbergSum_periodic (by decide : 2 ≤ 2) Int.ceil (by simp)
      ![a, b] m ((k + d : ℕ) : ℤ) 0 (c / (m : ℤ))).2
    have harg : ((k + d : ℕ) : ℤ) + (c / (m : ℤ)) * (m : ℤ) = (k : ℤ) + c := by
      push_cast
      linarith
    rw [harg] at hper
    exact hper
  rw [hcongr, sum_Icc_shift (fun j => tverbergSum Int.ceil ![a, b] m (j : ℤ)) K d]
  have h1 := tverbergTailSum_ceil_two_bounds.1 a b m (K + d)
  have h2 := tverbergTailSum_ceil_two_bounds.1 a b m d
  omega

/-- **Bounds for tail sums of Tverberg's ceiling sum.** Let $\ell \ge 2$. For a tuple
$a = (a_1, \dots, a_\ell)$ of integers and natural numbers $m, K$, let
$T(a, m, K) = \sum_{k=1}^{K} f^{(\lceil \cdot \rceil)}(a, m, k)$, where $f^{(\lceil \cdot \rceil)}$
is Tverberg's sum with $F$ the ceiling function. Then
$-2^{\ell-2} \lfloor m/2 \rfloor \le T(a, m, K) \le 2^{\ell-2} \lfloor m/2 \rfloor$ for all such
$a, m, K$. Moreover, for every natural number $r$, if $a_i = r$ for every $i$, then
$T(a, 2r, r) = (-1)^\ell \, 2^{\ell-2} \, r$.

Theorem 8 as recorded asserts this equality for every $K$, which is false: for $\ell = 3$, $m = 2$,
$a_i = 1$ and $K = 2$ the sum is $0$, not $-2$. The paper's proof establishes it at $K = m/2$,
which is what is stated here.

Source: Kritkhajohn Onphaeng, Tammatada Khemaratchatakumthorn, Prapanpong Pongsriiam,
*Inequalities for Inclusion-Exclusion-Like Sums Involving the Ceiling and the Nearest Integer
Functions*, INTEGERS 25 (2025), Article A45, Theorem 8. -/
public theorem tverbergTailSum_ceil_bounds {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (∀ (a : Fin ℓ → ℤ) (m K : ℕ),
      -(2 ^ (ℓ - 2) * ((m / 2 : ℕ) : ℤ)) ≤ ∑ k ∈ Finset.Icc 1 K, tverbergSum Int.ceil a m k ∧
        ∑ k ∈ Finset.Icc 1 K, tverbergSum Int.ceil a m k ≤ 2 ^ (ℓ - 2) * ((m / 2 : ℕ) : ℤ)) ∧
      ∀ r : ℕ, ∑ k ∈ Finset.Icc 1 r, tverbergSum Int.ceil (fun _ : Fin ℓ => (r : ℤ)) (2 * r) k =
        (-1) ^ ℓ * 2 ^ (ℓ - 2) * r := by
  constructor
  · intro a m K
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [tverbergSum_m_zero Int.ceil Int.ceil_zero]
    have hm : 0 < m := Nat.pos_of_ne_zero hm0
    obtain ⟨i₀, i₁, s, hi₀, hi₁, hu, hc⟩ := split_univ hℓ
    have hgroup : ∑ k ∈ Finset.Icc 1 K, tverbergSum Int.ceil a m k =
        ∑ S ∈ s.powerset, (-1 : ℤ) ^ (ℓ - S.card) *
          ∑ k ∈ Finset.Icc 1 K, tverbergSum Int.ceil ![a i₀, a i₁] m ((k : ℤ) + ∑ j ∈ S, a j)
        := by
      simp_rw [tverbergSum_group_two hℓ hi₀ hi₁ hu hc Int.ceil a m]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum]
    rw [hgroup]
    have hterm (S : Finset (Fin ℓ)) :
        -((m / 2 : ℕ) : ℤ) ≤ (-1 : ℤ) ^ (ℓ - S.card) *
            ∑ k ∈ Finset.Icc 1 K, tverbergSum Int.ceil ![a i₀, a i₁] m ((k : ℤ) + ∑ j ∈ S, a j) ∧
          (-1 : ℤ) ^ (ℓ - S.card) *
            ∑ k ∈ Finset.Icc 1 K, tverbergSum Int.ceil ![a i₀, a i₁] m ((k : ℤ) + ∑ j ∈ S, a j) ≤
            ((m / 2 : ℕ) : ℤ) := by
      have h := sum_Icc_tverbergSum_ceil_two_shift (a i₀) (a i₁) hm (∑ j ∈ S, a j) K
      rcases neg_one_pow_eq_or ℤ (ℓ - S.card) with hsign | hsign <;>
        simp only [hsign, one_mul, neg_one_mul] <;> omega
    have hlo := Finset.sum_le_sum (s := s.powerset) (fun S _ => (hterm S).1)
    have hhi := Finset.sum_le_sum (s := s.powerset) (fun S _ => (hterm S).2)
    have hcard : (s.powerset.card : ℤ) = 2 ^ (ℓ - 2) := by
      rw [Finset.card_powerset, hc]
      push_cast
      rfl
    simp only [Finset.sum_const, nsmul_eq_mul, hcard, mul_neg] at hlo hhi
    exact ⟨hlo, hhi⟩
  · intro r
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    have hr : 0 < r := Nat.pos_of_ne_zero hr0
    have hcongr : ∑ k ∈ Finset.Icc 1 r,
        tverbergSum Int.ceil (fun _ : Fin ℓ => (r : ℤ)) (2 * r) k =
        ∑ _k ∈ Finset.Icc 1 r, ((-1 : ℤ) ^ ℓ * 2 ^ (ℓ - 2)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      rw [tverbergSum_ceil_const_eq_of_le hr hk.1 hk.2, ((tverbergSum_ceil_bounds hℓ).2 r hr).2]
    rw [hcongr, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp only [Nat.add_sub_cancel]
    ring

/-- **Bounds for partial Tverberg sums of two integers under rounding half up.** Let
$r^+(y) = \lfloor y + 1/2 \rfloor$ be rounding to the nearest integer with ties rounded up. For
integers $a, b, k$ and a natural number $m$, let
$f(a, b; m, k) = r^+(k/m) - r^+((k + a)/m) - r^+((k + b)/m) + r^+((k + a + b)/m)$ be
Tverberg's sum of $r^+$ at $(a, b)$, with $x/0 = 0$. For all integers $a, b$ and natural
numbers $m, K$,
$-\lfloor m/2 \rfloor \le \sum_{k=0}^{K} f(a, b; m, k) \le \lfloor m/2 \rfloor$. The lower bound
is attained: for every natural number $r$,
$\sum_{k=0}^{r} f(r + 1, r + 1; 2(r + 1), k) = -(r + 1)$.

Source: Kritkhajohn Onphaeng, Tammatada Khemaratchatakumthorn, Prapanpong Pongsriiam,
*Inequalities for Inclusion-Exclusion-Like Sums Involving the Ceiling and the Nearest Integer
Functions*, INTEGERS 25 (2025), Article A45, Theorem 9. -/
public theorem tverbergPartialSum_round_two_bounds :
    (∀ (a b : ℤ) (m K : ℕ),
      -((m / 2 : ℕ) : ℤ) ≤ ∑ k ∈ Finset.range (K + 1), tverbergSum round ![a, b] m k ∧
        ∑ k ∈ Finset.range (K + 1), tverbergSum round ![a, b] m k ≤ ((m / 2 : ℕ) : ℤ)) ∧
      ∀ r : ℕ, ∑ k ∈ Finset.range (r + 1),
        tverbergSum round ![((r + 1 : ℕ) : ℤ), ((r + 1 : ℕ) : ℤ)] (2 * (r + 1)) k =
          -((r + 1 : ℕ) : ℤ) := by
  have hdual (a b : ℤ) {m : ℕ} (hm : 0 < m) (k : ℤ) :
      tverbergSum round ![a, b] m k =
        -tverbergSum Int.ceil ![-a, -b] m (-(k + (m / 2 : ℕ))) := by
    rw [tverbergSum_round_eq_floor_shift ![a, b] hm k]
    have hneg := tverbergSum_neg_func Int.floor Int.ceil ceil_eq_neg_floor_neg
      ![-a, -b] m (-(k + (m / 2 : ℕ)))
    have hvv : -(![-a, -b] : Fin 2 → ℤ) = ![a, b] := by
      funext i; fin_cases i <;> simp
    rw [hvv, neg_neg] at hneg
    linarith
  constructor
  · intro a b m K
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [tverbergSum_m_zero round round_zero]
    have hm : 0 < m := Nat.pos_of_ne_zero hm0
    let c : ℤ := -(K : ℤ) - 1 - ((m / 2 : ℕ) : ℤ)
    have hrew : ∑ k ∈ Finset.range (K + 1), tverbergSum round ![a, b] m k =
        -∑ j ∈ Finset.Icc 1 (K + 1), tverbergSum Int.ceil ![-a, -b] m ((j : ℤ) + c) := by
      rw [← Finset.sum_range_reflect (fun k => tverbergSum round ![a, b] m k) (K + 1)]
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
        ← Finset.sum_neg_distrib]
      rw [Nat.add_sub_cancel (K + 1) 1]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Nat.add_sub_add_right, Nat.sub_zero, hdual a b hm]
      have harg : -(((K - k : ℕ) : ℤ) + (m / 2 : ℕ)) = ((1 + k : ℕ) : ℤ) + c := by
        dsimp only [c]
        omega
      rw [harg]
    rw [hrew]
    have h := sum_Icc_tverbergSum_ceil_two_shift (-a) (-b) hm c (K + 1)
    omega
  · intro r
    let R : ℕ := r + 1
    have hR : 0 < R := Nat.succ_pos r
    have h2R : 0 < 2 * R := by omega
    have hdiv : 2 * R / 2 = R := by omega
    have hrew : ∑ k ∈ Finset.range R, tverbergSum round ![(R : ℤ), (R : ℤ)] (2 * R) k =
        -∑ j ∈ Finset.Icc 1 R, tverbergSum Int.ceil ![(R : ℤ), (R : ℤ)] (2 * R) j := by
      rw [← Finset.sum_range_reflect (fun k => tverbergSum round ![(R : ℤ), (R : ℤ)] (2 * R) k) R]
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
        ← Finset.sum_neg_distrib]
      have hsub : R + 1 - 1 = R := Nat.add_sub_cancel R 1
      rw [hsub]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < R := Finset.mem_range.mp hk
      rw [hdual (R : ℤ) (R : ℤ) h2R, hdiv]
      have hv1 : ![-(R : ℤ), -(R : ℤ)] = fun _ : Fin 2 => -(R : ℤ) := by
        funext i; fin_cases i <;> rfl
      have hv2 : ![(R : ℤ), (R : ℤ)] = fun _ : Fin 2 => (R : ℤ) := by
        funext i; fin_cases i <;> rfl
      rw [hv1, tverbergSum_neg_const_eq (by decide : 2 ≤ 2) Int.ceil (by simp), ← hv2]
      have hper := (tverbergSum_periodic (by decide : 2 ≤ 2) Int.ceil (by simp)
        ![(R : ℤ), (R : ℤ)] (2 * R) (-(((R - 1 - k : ℕ) : ℤ) + (R : ℤ))) 0 1).2
      have harg : -(((R - 1 - k : ℕ) : ℤ) + (R : ℤ)) + 1 * ((2 * R : ℕ) : ℤ) =
          ((1 + k : ℕ) : ℤ) := by omega
      rw [harg] at hper
      rw [hper]
    change ∑ k ∈ Finset.range R, tverbergSum round ![(R : ℤ), (R : ℤ)] (2 * R) k = -(R : ℤ)
    rw [hrew, (tverbergTailSum_ceil_two_bounds.2 R).2]

/-- **Bounds for two-term tail sums of Tverberg's sum with half-down rounding.** Let
$r^-(x) = \lceil x - 1/2 \rceil$. For integers $a, b$ and natural numbers $m, K$, let
$T(a, b, m, K) = \sum_{k=1}^{K} f^{(r^-)}((a, b), m, k)$, where $f^{(r^-)}$ is Tverberg's sum
with $F = r^-$. Then $-\lfloor m/2 \rfloor \le T(a, b, m, K) \le \lfloor m/2 \rfloor$ for all
such $a, b, m, K$, and the lower bound is attained: for every natural number $r$,
$T(r, r, 2r, r) = -r$.

The paper assumes $m, K \ge 1$ and states attainment as an existence claim; here it is stated
through the witness of the paper's proof, and the claims hold trivially at $m = 0$ or $K = 0$.

Source: Kritkhajohn Onphaeng, Tammatada Khemaratchatakumthorn, Prapanpong Pongsriiam,
*Inequalities for Inclusion-Exclusion-Like Sums Involving the Ceiling and the Nearest Integer
Functions*, INTEGERS 25 (2025), Article A45, Theorem 10. -/
public theorem tverbergTailSum_roundDown_two_bounds :
    (∀ (a b : ℤ) (m K : ℕ),
      -((m / 2 : ℕ) : ℤ) ≤
          ∑ k ∈ Finset.Icc 1 K, tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) ![a, b] m k ∧
        ∑ k ∈ Finset.Icc 1 K, tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) ![a, b] m k ≤
          ((m / 2 : ℕ) : ℤ)) ∧
      ∀ r : ℕ,
        ∑ k ∈ Finset.Icc 1 r, tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) ![(r : ℤ), r] (2 * r) k =
          -(r : ℤ) := by
  constructor
  · intro a b m K
    rcases eq_or_ne m 0 with rfl | hm0
    · have h0 : (fun y : ℝ => ⌈y - 1 / 2⌉) 0 = 0 := by norm_num [Int.ceil_eq_iff]
      have hsum : ∑ k ∈ Finset.Icc 1 K,
          tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) ![a, b] 0 (k : ℤ) = 0 :=
        Finset.sum_eq_zero fun k _ => tverbergSum_m_zero (fun y : ℝ => ⌈y - 1 / 2⌉) h0 ![a, b] k
      rw [hsum]
      simp
    have hm : 0 < m := Nat.pos_of_ne_zero hm0
    have hcongr : ∑ k ∈ Finset.Icc 1 K, tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) ![a, b] m k =
        ∑ k ∈ Finset.Icc 1 K, tverbergSum Int.ceil ![a, b] m ((k : ℤ) + -((m / 2 : ℕ) : ℤ)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [tverbergSum_roundDown_eq_ceil_shift ![a, b] hm, sub_eq_add_neg]
    rw [hcongr]
    exact sum_Icc_tverbergSum_ceil_two_shift a b hm (-((m / 2 : ℕ) : ℤ)) K
  · intro r
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    have hr : 0 < r := Nat.pos_of_ne_zero hr0
    have h2r : 0 < 2 * r := by omega
    have hdiv : 2 * r / 2 = r := by omega
    have hcongr : ∑ k ∈ Finset.Icc 1 r,
        tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) ![(r : ℤ), r] (2 * r) k =
        ∑ k ∈ Finset.Icc 1 r, tverbergSum Int.ceil ![(r : ℤ), r] (2 * r) (((k + r : ℕ) : ℤ)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [tverbergSum_roundDown_eq_ceil_shift ![(r : ℤ), r] h2r, hdiv]
      have hper := (tverbergSum_periodic (by decide : 2 ≤ 2) Int.ceil (by simp)
        ![(r : ℤ), r] (2 * r) ((k : ℤ) - (r : ℤ)) 0 1).2
      have harg : (k : ℤ) - (r : ℤ) + 1 * ((2 * r : ℕ) : ℤ) = ((k + r : ℕ) : ℤ) := by
        push_cast
        ring
      rw [harg] at hper
      exact hper.symm
    rw [hcongr, sum_Icc_shift (fun j => tverbergSum Int.ceil ![(r : ℤ), r] (2 * r) (j : ℤ)) r r,
      ← two_mul]
    obtain ⟨h2, h1⟩ := tverbergTailSum_ceil_two_bounds.2 r
    rw [h2, h1, zero_sub]

end

end MetaMathlibExt
