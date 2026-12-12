/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.NumberTheory.Divisors
public import MathlibExt.Combinatorics.Additive.Kneser.Kneser
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.LinearCombination

/-!
# Plagne's theorem on the smallest iterated sumsets in cyclic groups

For natural numbers `1 ≤ k ≤ m` and `h ≥ 1`, the minimum of `|hA|` over all `k`-element subsets
`A ⊆ ℤ/mℤ` equals `min {(h ⌈k/d⌉ - h + 1) d : d ∣ m}`.

The lower bound follows from Kneser's theorem (`Finset.add_kneser`) applied to the periodic
hull `A + H` of `A`, where `H` is the stabilizer of `hA`; the upper bound is attained by a union of
`⌈k/d⌉` consecutive cosets of the subgroup of order `d`.

## Main declarations

* `MetaMathlibExt.card_nsmul_ge_kneser`: `|hA| ≥ (h ⌈k/d⌉ - h + 1) d` with `d = |Stab(hA)|`.
* `MetaMathlibExt.plagne_min_nsmul_card`: Plagne's theorem.

## References

* Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*, INTEGERS 25 (2025),
  Article A12, Theorem 6.
* Alain Plagne, *Additive number theory sheds extra light on the Hopf–Stiefel `∘` function*,
  L'Enseignement Math. 49 (2003).
-/

open Finset
open scoped Pointwise

public section

namespace MetaMathlibExt

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- `j • (A + H) = j • A + H` when `H + H = H` and `j ≥ 1`. -/
private lemma nsmul_add_stab (A H : Finset G) (hH : H + H = H) :
    ∀ j : ℕ, 1 ≤ j → j • (A + H) = j • A + H
  | 0, h => by omega
  | 1, _ => by simp
  | j + 2, _ => by
    rw [succ_nsmul, nsmul_add_stab A H hH (j + 1) (by omega), succ_nsmul A (j + 1),
      add_add_add_comm, hH]

/-- The stabilizers of the iterated sumsets of a nonempty set increase. -/
private lemma addStab_nsmul_mono (B : Finset G) (hB : B.Nonempty) {i j : ℕ} (hij : i ≤ j) :
    (i • B).addStab ⊆ (j • B).addStab := by
  induction hij with
  | refl => exact subset_rfl
  | step _ ih =>
    rw [succ_nsmul]
    exact ih.trans (subset_addStab_add_left hB)

/-- **Kneser's bound for iterated sumsets.** If `H` is the stabilizer of `h • A` then
`h * |A + H| ≤ |h • A| + (h - 1) * |H|`. -/
theorem card_add_addStab_mul_le (A : Finset G) (hA : A.Nonempty) (h : ℕ) (hh : 1 ≤ h) :
    h * #(A + (h • A).addStab) ≤ #(h • A) + (h - 1) * #(h • A).addStab := by
  set H := (h • A).addStab with hHdef
  have hHH : H + H = H := addStab_add_addStab _
  set B := A + H with hBdef
  have hHne : H.Nonempty := (hA.nsmul).addStab
  have hBne : B.Nonempty := hA.add hHne
  -- `h • B = h • A`.
  have hhB : h • B = h • A := by
    rw [nsmul_add_stab A H hHH h hh, hHdef, add_addStab]
  -- For `1 ≤ j ≤ h`, the stabilizer of `j • B` is `H`.
  have hstab : ∀ j, 1 ≤ j → j ≤ h → (j • B).addStab = H := by
    intro j hj hjh
    apply Subset.antisymm
    · have := addStab_nsmul_mono B hBne hjh
      rwa [hhB] at this
    · rw [nsmul_add_stab A H hHH j hj]
      calc H = H.addStab := by rw [hHdef, addStab_idem]
        _ ⊆ (j • A + H).addStab := subset_addStab_add_right (hA.nsmul)
  -- Induction: `j * |B| ≤ |j • B| + (j - 1) * |H|`.
  have key : ∀ j, 1 ≤ j → j ≤ h → j * #B ≤ #(j • B) + (j - 1) * #H := by
    intro j hj hjh
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp
      have ih := ih hj0 (by omega)
      have hk := add_kneser (j • B) B
      rw [← succ_nsmul, hstab (j + 1) (by omega) hjh] at hk
      have h1 : #(j • B) ≤ #(j • B + H) :=
        card_le_card (subset_add_left _ (zero_mem_addStab.2 (hA.nsmul)))
      have h2 : #B ≤ #(B + H) :=
        card_le_card (subset_add_left _ (zero_mem_addStab.2 (hA.nsmul)))
      have : (j + 1 - 1) * #H = (j - 1) * #H + #H := by
        rw [Nat.add_sub_cancel, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hj0]
      rw [this, Nat.succ_mul]
      omega
  have := key h hh le_rfl
  rwa [hhB] at this

/-- Arithmetic step of the lower bound. -/
private lemma plagne_arith (h k d q N : ℕ) (hh : 1 ≤ h) (hk1 : 1 ≤ k) (hd : 1 ≤ d)
    (hk : k ≤ q * d) (hN : h * (q * d) ≤ N + (h - 1) * d) :
    (h * ((k + d - 1) / d) - h + 1) * d ≤ N := by
  have hc : (k + d - 1) / d ≤ q := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega)]
    rw [Nat.succ_mul]; omega
  have hq : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp at hk; omega
    · exact hq
  have h1 : h * ((k + d - 1) / d) - h + 1 ≤ h * q - h + 1 := by
    have := Nat.mul_le_mul_left h hc
    omega
  have h2 : h ≤ h * q := Nat.le_mul_of_pos_right h hq
  calc (h * ((k + d - 1) / d) - h + 1) * d ≤ (h * q - h + 1) * d := Nat.mul_le_mul_right d h1
    _ ≤ N := by
      zify [h2, hh] at hN ⊢
      nlinarith

/-- **Lower bound in Plagne's theorem.** Every `k`-element subset `A` of `ℤ/mℤ` has
`|hA| ≥ (h ⌈k/d⌉ - h + 1) d` for some positive divisor `d` of `m` (namely `d = |Stab(hA)|`). -/
theorem exists_dvd_le_card_nsmul_zmod {m : ℕ} [NeZero m] (A : Finset (ZMod m)) (hA : A.Nonempty)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ d ∈ m.divisors, (h * ((#A + d - 1) / d) - h + 1) * d ≤ #(h • A) := by
  set H := (h • A).addStab
  have hHne : H.Nonempty := hA.nsmul.addStab
  have hd1 : 1 ≤ #H := hHne.card_pos
  have hdvd_m : #H ∣ m := by
    have := card_addStab_dvd_card_add_addStab (univ : Finset (ZMod m)) (h • A)
    have hu : (univ : Finset (ZMod m)) + H = univ := eq_univ_iff_forall.2 fun x =>
      mem_add.2 ⟨x, mem_univ _, 0, zero_mem_addStab.2 hA.nsmul, add_zero x⟩
    rwa [hu, card_univ, ZMod.card] at this
  obtain ⟨q, hq⟩ := card_addStab_dvd_card_add_addStab A (h • A)
  refine ⟨#H, Nat.mem_divisors.2 ⟨hdvd_m, NeZero.ne m⟩, ?_⟩
  have hAB : #A ≤ #(A + H) :=
    card_le_card (subset_add_left _ (zero_mem_addStab.2 hA.nsmul))
  have key := card_add_addStab_mul_le A hA h hh
  rw [hq] at hAB key
  exact plagne_arith h #A #H q _ hh hA.card_pos hd1 (by rw [mul_comm]; exact hAB)
    (by rw [mul_comm q]; exact key)

/-- The cast map `(i, j) ↦ i + n j` into `ℤ/mℤ`. -/
private def plagneMap (m n : ℕ) (x : ℕ × ℕ) : ZMod m := ((x.1 + n * x.2 : ℕ) : ZMod m)

/-- The `h`-fold sumset of the block `{i + n j : i < c, j < d}` lies in the block
`{i + n j : i ≤ h (c - 1), j < d}` when `n d = m`. -/
private lemma nsmul_block_subset {m n d c : ℕ} (hd : 0 < d) (hnd : n * d = m) :
    ∀ h : ℕ, h • (range c ×ˢ range d).image (plagneMap m n) ⊆
      (range (h * (c - 1) + 1) ×ˢ range d).image (plagneMap m n)
  | 0 => by
    intro x hx
    rw [zero_nsmul, mem_zero] at hx
    subst hx
    exact mem_image.2 ⟨(0, 0), by simp [hd], by simp [plagneMap]⟩
  | h + 1 => by
    intro x hx
    rw [succ_nsmul, mem_add] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.1 (nsmul_block_subset hd hnd h hy)
    obtain ⟨⟨i', j'⟩, hij', rfl⟩ := mem_image.1 hz
    simp only [mem_product, mem_range] at hij hij'
    refine mem_image.2 ⟨(i + i', (j + j') % d), ?_, ?_⟩
    · simp only [mem_product, mem_range]
      refine ⟨?_, Nat.mod_lt _ hd⟩
      have : i' ≤ c - 1 := by omega
      rw [Nat.add_mul, one_mul]; omega
    · have e := Nat.mod_add_div (j + j') d
      have hnat : i + n * j + (i' + n * j') =
          (i + i' + n * ((j + j') % d)) + m * ((j + j') / d) := by
        rw [← hnd]
        zify at e ⊢
        linear_combination (-(n : ℤ)) * e
      change ((i + i' + n * ((j + j') % d) : ℕ) : ZMod m) =
        ((i + n * j : ℕ) : ZMod m) + ((i' + n * j' : ℕ) : ZMod m)
      rw [← Nat.cast_add, hnat, Nat.cast_add (i + i' + _), Nat.cast_mul m, ZMod.natCast_self,
        zero_mul, add_zero]

/-- **Upper bound in Plagne's theorem.** For every positive divisor `d` of `m` and `1 ≤ k ≤ m`
there is a `k`-element subset `A` of `ℤ/mℤ` with `|hA| ≤ (h ⌈k/d⌉ - h + 1) d`. -/
theorem exists_card_nsmul_le_zmod {m k d : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hd : d ∣ m) (h : ℕ) :
    ∃ A : Finset (ZMod m), #A = k ∧ #(h • A) ≤ (h * ((k + d - 1) / d) - h + 1) * d := by
  have hm : 0 < m := by omega
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hm
  obtain ⟨n, hn⟩ := hd
  have hnd : n * d = m := by rw [hn, mul_comm]
  set c := (k + d - 1) / d with hc
  have hcd : k ≤ c * d := by
    have e := Nat.div_add_mod (k + d - 1) d
    have := Nat.mod_lt (k + d - 1) hd0
    rw [← hc] at e
    rw [mul_comm]; omega
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, zero_mul] at hcd; omega
    · exact h0
  have hcn : c ≤ n := by
    rw [hc, Nat.div_le_iff_le_mul_add_pred hd0]
    have : k ≤ d * n := by rw [mul_comm, hnd]; exact hkm
    omega
  set S := (range c ×ˢ range d).image (plagneMap m n)
  have hinj : Set.InjOn (plagneMap m n) ((range c ×ˢ range d : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' heq
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hij hij'
    simp only [plagneMap] at heq
    have hlt : ∀ a b, a < c → b < d → a + n * b < m := by
      intro a b ha hb
      have : n * b + n ≤ n * d := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left n hb
      omega
    have := (ZMod.natCast_eq_natCast_iff' _ _ m).1 heq
    rw [Nat.mod_eq_of_lt (hlt _ _ hij.1 hij.2), Nat.mod_eq_of_lt (hlt _ _ hij'.1 hij'.2)] at this
    have hn0 : 0 < n := by omega
    have e1 : (i + n * j) % n = (i' + n * j') % n := by rw [this]
    have e2 : (i + n * j) / n = (i' + n * j') / n := by rw [this]
    simp only [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hn0] at e1 e2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e1
    rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at e2
    simp only [Prod.mk.injEq]
    omega
  have hScard : #S = c * d := by
    rw [card_image_of_injOn hinj, card_product, card_range, card_range]
  obtain ⟨A, hAS, hAk⟩ := exists_subset_card_eq (s := S) (n := k) (by rw [hScard]; exact hcd)
  refine ⟨A, hAk, ?_⟩
  calc #(h • A) ≤ #(h • S) := card_le_card (nsmul_subset_nsmul_left hAS)
    _ ≤ #((range (h * (c - 1) + 1) ×ˢ range d).image (plagneMap m n)) :=
        card_le_card (nsmul_block_subset hd0 hnd h)
    _ ≤ (h * (c - 1) + 1) * d := by
        refine card_image_le.trans ?_
        rw [card_product, card_range, card_range]
    _ = (h * c - h + 1) * d := by
        rw [Nat.mul_sub, mul_one]

/-- **Plagne's theorem on the smallest iterated sumsets in cyclic groups.** Let $m$, $k$ and $h$
be natural numbers with $1 \le k \le m$ and $h \ge 1$. For a subset $A$ of
$\mathbb{Z}_m = \mathbb{Z}/m\mathbb{Z}$ let $hA = \{a_1 + \dots + a_h : a_1, \dots, a_h \in A\}$
be its $h$-fold sumset. Then the minimum of $|hA|$ over all $k$-element subsets
$A \subseteq \mathbb{Z}_m$ is
$$\min\{(h \lceil k/d \rceil - h + 1)\, d : d \text{ a positive divisor of } m\}.$$

Source: Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*, INTEGERS 25 (2025),
Article A12, Theorem 6 (Plagne) (`integers-2025-A12-thm-6`). -/
theorem plagne_min_nsmul_card (m k h : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m)
    (hh : 1 ≤ h) :
    sInf ((fun A : Finset (ZMod m) => (h • A).card) '' {A | A.card = k}) =
      sInf ((fun d => (h * ((k + d - 1) / d) - h + 1) * d) '' (m.divisors : Set ℕ)) := by
  have : NeZero m := ⟨by omega⟩
  have hLne : ((fun A : Finset (ZMod m) => (h • A).card) '' {A | A.card = k}).Nonempty := by
    obtain ⟨A, hAk, -⟩ := exists_card_nsmul_le_zmod hk hkm (dvd_refl m) h
    exact ⟨_, A, hAk, rfl⟩
  have hRne : ((fun d => (h * ((k + d - 1) / d) - h + 1) * d) ''
      (m.divisors : Set ℕ)).Nonempty :=
    ⟨_, 1, by simp [NeZero.ne m], rfl⟩
  apply le_antisymm
  · refine le_csInf hRne ?_
    rintro _ ⟨d, hd, rfl⟩
    obtain ⟨A, hAk, hA⟩ := exists_card_nsmul_le_zmod hk hkm (Nat.dvd_of_mem_divisors hd) h
    exact (Nat.sInf_le (Set.mem_image_of_mem _ hAk)).trans hA
  · refine le_csInf hLne ?_
    rintro _ ⟨A, hAk, rfl⟩
    have hA : A.Nonempty := by
      rw [← Finset.card_pos]; simp only [Set.mem_ofPred_eq] at hAk; omega
    obtain ⟨d, hd, hle⟩ := exists_dvd_le_card_nsmul_zmod A hA h hh
    simp only [Set.mem_ofPred_eq] at hAk
    rw [hAk] at hle
    exact (Nat.sInf_le (Set.mem_image_of_mem _ (mem_coe.2 hd))).trans hle

end MetaMathlibExt
