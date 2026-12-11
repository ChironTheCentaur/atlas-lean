/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import MathlibExt.Combinatorics.AP.Basic
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import MathlibExt.Combinatorics.Additive.Kneser.Kneser

/-! # Lev's lower bound for iterated sumsets and Freiman's `3k - 4` theorem

Let `A` be a finite set of integers with `|A| = k`, `min A = 0`, `max A = ℓ` and `gcd A = 1`.
Lev's theorem says `|hA| ≥ |(h - 1)A| + min(ℓ, h(k - 2) + 1)` for every `h ≥ 2`
(`lev_nsmul_card_ge`). Its case `h = 2` is Freiman's lemma `|2A| ≥ min(3k - 3, k + ℓ)`, which
gives Freiman's `3k - 4` theorem (`freiman_three_k_sub_four`): if `|2A| = 2k - 1 + b ≤ 3k - 4`
then `ℓ ≤ k - 1 + b`, so `A` lies in the progression `{0, 1, …, ℓ}` of length at most `k + b`.

## Route

Reduce modulo `ℓ` with `ρ : ℤ → ℤ/ℓℤ`; then `B = ρ(A)` has `k - 1` elements.

1. *Lifting.* In each residue class `r`, the largest element of `(h - 1)A` plus `ℓ` lies in `hA`
   but not in `(h - 1)A`, and `(h - 1)A ⊆ hA` since `0 ∈ A`. Summing over the classes,
   `|hA| - |(h - 1)A|` is at least the number of classes `hB \ C` plus the number of elements
   of `hA` in classes `C` that `(h - 1)A` misses (`card_nsmul_add_card_image_sdiff_le`).
2. *Kneser.* Let `H` be the stabiliser of `hB` and `E_j = jB + H`. The stabiliser of
   `E_1 + E_j = E_{j+1}` lies in `H` for `j < h`, so Kneser's theorem gives
   `|E_{j+1}| + |H| ≥ |E_1| + |E_j|` and hence `|hB| + (h - 1)|H| ≥ h|E_1|`.
3. If `B ⊆ H`, then `H` is everything because `gcd A = 1`, so `hB = ℤ/ℓℤ` and the gain is `ℓ`.
   Otherwise `|E_1| > |H|`, so some `x ∈ hB` lies outside `(h - 1)B + H`; its coset `C = x + H`
   misses `(h - 1)B`, and the integer Cauchy–Davenport bound `|P + Q| ≥ |P| + |Q| - 1`, applied
   along a representation `x = b_1 + ⋯ + b_h`, puts at least
   `h|B| + h|H| - h|E_1| - (h - 1)` elements of `hA` over `C`. Adding up, the gain is at least
   `h(|B| - 1) + 1 = h(k - 2) + 1`.

Kneser's theorem is `Finset.add_kneser` (Bakšys–Dillies,
`MathlibExt.Combinatorics.Additive.Kneser.Kneser`).

## References

* V. F. Lev, *Structure theorem for multiple addition and the Frobenius problem*,
  J. Number Theory 58 (1996), 79–88.
* V. F. Lev and P. Y. Smeliansky, *On addition of two distinct sets of integers*,
  Acta Arith. 70 (1995), 85–91.
* Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*, INTEGERS 25 (2025),
  Article A12, Theorems 5 and 13.
-/

namespace MetaMathlibExt

@[expose] public section

open scoped Pointwise
open Finset

namespace LevIteratedSumset

/-! ### Step 1: lifting residue classes -/

/-- With `0 ∈ A`, `mA ⊆ (m + 1)A`. -/
private lemma nsmul_subset_succ_nsmul {A : Finset ℤ} (h0 : (0 : ℤ) ∈ A) (m : ℕ) :
    m • A ⊆ (m + 1) • A := by
  intro z hz
  rw [succ_nsmul]
  simpa using add_mem_add hz h0

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- **Lifting count.** Let `ρ : ℤ →+ G` kill an element `L > 0` of `A ∋ 0`, and let `C` be a set
of classes that `mA` misses. Then `(m + 1)A` has at least as many elements as `mA`, plus one
per class of `ρ((m + 1)A)` outside `C`, plus all its elements over `C`. -/
private lemma card_nsmul_add_card_image_sdiff_le (ρ : ℤ →+ G) {A : Finset ℤ} {L : ℤ}
    (h0 : (0 : ℤ) ∈ A) (hL : L ∈ A) (hLpos : 0 < L) (hρL : ρ L = 0) (m : ℕ) (C : Finset G)
    (hC : ∀ z ∈ m • A, ρ z ∉ C) :
    #(m • A) + #(((m + 1) • A).image ρ \ C) + #(((m + 1) • A).filter (fun z ↦ ρ z ∈ C)) ≤
      #((m + 1) • A) := by
  set S := m • A with hSdef
  set T := (m + 1) • A with hTdef
  have hST : S ⊆ T := nsmul_subset_succ_nsmul h0 m
  classical
  -- per-class inequality
  have key : ∀ r : G, #(S.filter (fun z ↦ ρ z = r)) +
      (if r ∈ T.image ρ \ C then 1 else 0) +
      (if r ∈ C then #(T.filter (fun z ↦ ρ z = r)) else 0) ≤ #(T.filter (fun z ↦ ρ z = r)) := by
    intro r
    have hsub : S.filter (fun z ↦ ρ z = r) ⊆ T.filter (fun z ↦ ρ z = r) :=
      filter_subset_filter _ hST
    by_cases hrC : r ∈ C
    · have hempty : S.filter (fun z ↦ ρ z = r) = ∅ := by
        refine filter_eq_empty_iff.2 fun z hz hzr ↦ hC z hz ?_
        rw [hzr]; exact hrC
      simp [hrC, hempty]
    · simp only [hrC, ite_false, add_zero, mem_sdiff, not_false_eq_true, and_true]
      split_ifs with hrT
      · -- the class `r` meets `T`; show the inclusion is strict
        have hlt : #(S.filter (fun z ↦ ρ z = r)) < #(T.filter (fun z ↦ ρ z = r)) := by
          by_cases hne : (S.filter (fun z ↦ ρ z = r)).Nonempty
          · apply card_lt_card
            refine Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun heq ↦ ?_⟩
            set z := (S.filter (fun z ↦ ρ z = r)).max' hne
            have hzmem := max'_mem _ hne
            have hzS : z ∈ S := (mem_filter.1 hzmem).1
            have hzr : ρ z = r := (mem_filter.1 hzmem).2
            have hnew : z + L ∈ T.filter (fun z ↦ ρ z = r) := by
              refine mem_filter.2 ⟨?_, ?_⟩
              · rw [hTdef, succ_nsmul]; exact add_mem_add hzS hL
              · rw [map_add, hρL, add_zero, hzr]
            rw [← heq] at hnew
            have := le_max' _ _ hnew
            linarith
          · rw [not_nonempty_iff_eq_empty.1 hne, card_empty, card_pos]
            obtain ⟨z, hzT, hzr⟩ := mem_image.1 hrT
            exact ⟨z, mem_filter.2 ⟨hzT, hzr⟩⟩
        omega
      · simpa using card_le_card hsub
  -- sum the per-class inequalities over the (finite) set of relevant classes
  set R := T.image ρ ∪ C with hR
  have hSR : ∀ z ∈ S, ρ z ∈ R := fun z hz ↦ mem_union_left _ (mem_image_of_mem _ (hST hz))
  have hTR : ∀ z ∈ T, ρ z ∈ R := fun z hz ↦ mem_union_left _ (mem_image_of_mem _ hz)
  have hS := card_eq_sum_card_fiberwise hSR
  have hT := card_eq_sum_card_fiberwise hTR
  have hTC : #(T.filter (fun z ↦ ρ z ∈ C)) =
      ∑ r ∈ R, if r ∈ C then #(T.filter (fun z ↦ ρ z = r)) else 0 := by
    rw [← sum_filter]
    have hRC : R.filter (· ∈ C) = C := by
      ext r; simp only [hR, mem_filter, mem_union]; tauto
    rw [hRC, card_eq_sum_card_fiberwise (s := T.filter (fun z ↦ ρ z ∈ C)) (f := ρ) (t := C)
      (fun z hz ↦ (mem_filter.1 hz).2)]
    refine sum_congr rfl fun r hr ↦ ?_
    rw [filter_filter]
    congr 1
    refine filter_congr fun z _ ↦ ?_
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro h; exact ⟨h ▸ hr, h⟩
  have himg : #(T.image ρ \ C) = ∑ r ∈ R, if r ∈ T.image ρ \ C then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext r
    simp only [mem_filter, mem_sdiff, hR, mem_union]
    tauto
  rw [hS, hT, hTC, himg, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun r _ ↦ key r

/-! ### Step 2: Kneser along the multiples of `B` -/

section Kneser

variable {B : Finset G} {h : ℕ}

/-- The stabiliser of `hB` is closed under addition. -/
private lemma add_mem_stab {s : Finset G} {x y : G} (hx : x ∈ s.addStab) (hy : y ∈ s.addStab) :
    x + y ∈ s.addStab := by
  rw [← addStab_add_addStab]; exact add_mem_add hx hy

/-- The stabiliser of a nonempty finset is closed under negation. -/
private lemma neg_mem_stab {s : Finset G} (hs : s.Nonempty) {x : G} (hx : x ∈ s.addStab) :
    -x ∈ s.addStab := by
  rw [← Finset.mem_coe, coe_addStab hs] at hx ⊢
  exact neg_mem hx

/-- One Kneser step: for `1 ≤ j` and `j + 1 ≤ h`, with `H` the stabiliser of `hB`,
`|B + H| + |jB + H| ≤ |(j + 1)B + H| + |H|`. -/
private lemma kneser_step (hB : B.Nonempty) {j : ℕ} (hjh : j + 1 ≤ h) :
    #(B + (h • B).addStab) + #(j • B + (h • B).addStab) ≤
      #((j + 1) • B + (h • B).addStab) + #(h • B).addStab := by
  set H := (h • B).addStab with hHdef
  have hhB : (h • B).Nonempty := hB.nsmul
  set X := B + H
  set Y := j • B + H
  have hXY : X + Y = (j + 1) • B + H := by
    simp only [X, Y, succ_nsmul]
    rw [add_add_add_comm, addStab_add_addStab, add_comm B]
  have hXYne : (X + Y).Nonempty := (hB.add hhB.addStab).add ((hB.nsmul).add hhB.addStab)
  have hKH : (X + Y).addStab ⊆ H := by
    intro x hx
    rw [mem_addStab' hXYne] at hx
    rw [hHdef, mem_addStab' hhB]
    intro c hc
    have hdecomp : h • B = (X + Y) + (h - (j + 1)) • B := by
      rw [hXY, add_right_comm, ← add_nsmul, Nat.add_sub_cancel' hjh, hHdef, add_addStab]
    rw [hdecomp] at hc ⊢
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hc
    have := add_mem_add (hx hu) hv
    simpa [vadd_eq_add, add_assoc] using this
  have h0K : (0 : G) ∈ (X + Y).addStab := zero_mem_addStab.2 hXYne
  have hk := add_kneser X Y
  have h1 : #X ≤ #(X + (X + Y).addStab) := card_le_card (subset_add_left _ h0K)
  have h2 : #Y ≤ #(Y + (X + Y).addStab) := card_le_card (subset_add_left _ h0K)
  have h3 : #(X + Y).addStab ≤ #H := card_le_card hKH
  rw [← hXY]
  omega

/-- Iterated Kneser: `j |B + H| ≤ |jB + H| + (j - 1)|H|` for `1 ≤ j ≤ h`, stated for `j + 1`. -/
private lemma kneser_iter (hB : B.Nonempty) : ∀ j : ℕ, j + 1 ≤ h →
    (j + 1) * #(B + (h • B).addStab) ≤
      #((j + 1) • B + (h • B).addStab) + j * #(h • B).addStab
  | 0, _ => by simp
  | j + 1, hj => by
    have ih := kneser_iter hB j (by omega)
    have hs := kneser_step (B := B) hB (j := j + 1) hj
    nlinarith

/-- A finset is covered by the part of `B + H` outside the coset `a + H` and the part of `B` in
it: `|B| + |H| ≤ |B + H| + |B ∩ (a + H)|` for `a ∈ B`. -/
private lemma card_add_card_le (H : Finset G) (h0H : (0 : G) ∈ H) {a : G} (ha : a ∈ B) :
    #B + #H ≤ #(B + H) + #(B.filter (fun r ↦ r - a ∈ H)) := by
  classical
  have hCa : #H ≤ #((B + H).filter (fun r ↦ r - a ∈ H)) := by
    rw [← card_image_of_injective H (add_right_injective a)]
    refine card_le_card fun r hr ↦ ?_
    obtain ⟨η, hη, rfl⟩ := mem_image.1 hr
    exact mem_filter.2 ⟨add_mem_add ha hη, by simpa using hη⟩
  have hcov : B ⊆ (B + H).filter (fun r ↦ ¬ r - a ∈ H) ∪ B.filter (fun r ↦ r - a ∈ H) := by
    intro r hr
    by_cases hra : r - a ∈ H
    · exact mem_union_right _ (mem_filter.2 ⟨hr, hra⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨subset_add_left _ h0H hr, hra⟩)
  have := (card_le_card hcov).trans (card_union_le _ _)
  have hsplit := card_filter_add_card_filter_not (s := B + H) (fun r ↦ r - a ∈ H)
  omega

end Kneser

/-! ### Step 3: many elements over a new coset -/

/-- For `y ∈ (j + 1)B`, the elements of `(j + 1)A` in the classes `y + H` number at least
`(j + 1)(|B| + |H| - |B + H|) - j`. -/
private lemma card_fiber_ge (ρ : ℤ →+ G) {A : Finset ℤ} (H : Finset G) (h0H : (0 : G) ∈ H)
    (hHadd : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H) :
    ∀ j : ℕ, ∀ y ∈ (j + 1) • A.image ρ,
      (j + 1) * #(A.image ρ) + (j + 1) * #H ≤
        #(((j + 1) • A).filter (fun z ↦ ρ z - y ∈ H)) + (j + 1) * #(A.image ρ + H) + j := by
  classical
  -- the base estimate, used at every step
  have base : ∀ a ∈ A.image ρ,
      #(A.image ρ) + #H ≤ #(A.image ρ + H) + #(A.filter (fun z ↦ ρ z - a ∈ H)) := by
    intro a ha
    have h1 := card_add_card_le (B := A.image ρ) H h0H ha
    have h2 : (A.image ρ).filter (fun r ↦ r - a ∈ H) ⊆
        (A.filter (fun z ↦ ρ z - a ∈ H)).image ρ := by
      intro r hr
      obtain ⟨hr, hra⟩ := mem_filter.1 hr
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hr
      exact mem_image_of_mem _ (mem_filter.2 ⟨hz, hra⟩)
    have h3 := (card_le_card h2).trans card_image_le
    omega
  intro j
  induction j with
  | zero =>
    intro y hy
    simp only [zero_add, one_nsmul] at hy ⊢
    have := base y hy
    omega
  | succ j ih =>
    intro y hy
    rw [succ_nsmul] at hy
    obtain ⟨y', hy', a, ha, rfl⟩ := mem_add.1 hy
    have hF := ih y' hy'
    have hP := base a ha
    set F := ((j + 1) • A).filter (fun z ↦ ρ z - y' ∈ H)
    set P := A.filter (fun z ↦ ρ z - a ∈ H)
    have hFne : F.Nonempty := by
      rw [← image_nsmul] at hy'
      obtain ⟨z, hz, hzy⟩ := mem_image.1 hy'
      exact ⟨z, mem_filter.2 ⟨hz, by simpa [hzy] using h0H⟩⟩
    have hPne : P.Nonempty := by
      obtain ⟨z, hz, hza⟩ := mem_image.1 ha
      exact ⟨z, mem_filter.2 ⟨hz, by simpa [hza] using h0H⟩⟩
    have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd hFne hPne
    have hsub : F + P ⊆ ((j + 1 + 1) • A).filter (fun z ↦ ρ z - (y' + a) ∈ H) := by
      intro w hw
      obtain ⟨f, hf, p, hp, rfl⟩ := mem_add.1 hw
      obtain ⟨hf, hfy⟩ := mem_filter.1 hf
      obtain ⟨hp, hpa⟩ := mem_filter.1 hp
      refine mem_filter.2 ⟨?_, ?_⟩
      · rw [succ_nsmul _ (j + 1)]; exact add_mem_add hf hp
      · have := hHadd _ hfy _ hpa
        rw [map_add]
        convert this using 1
        abel
    have hle := card_le_card hsub
    have hcd' : #F + #P ≤ #(F + P) + 1 := by omega
    nlinarith

/-! ### Step 4: the generic bound -/

/-- **Generic Lev bound.** With `ρ : ℤ →+ G` killing `L ∈ A`, `L > 0`, `0 ∈ A` and `B = ρ(A)`,
either `B` lies in the stabiliser of `hB`, or `|hA| ≥ |(h - 1)A| + h(|B| - 1) + 1`. -/
private lemma generic (ρ : ℤ →+ G) {A : Finset ℤ} {L : ℤ} (h0 : (0 : ℤ) ∈ A) (hL : L ∈ A)
    (hLpos : 0 < L) (hρL : ρ L = 0) (m : ℕ) (hm : 1 ≤ m) :
    A.image ρ ⊆ ((m + 1) • A.image ρ).addStab ∨
      #(m • A) + (m + 1) * #(A.image ρ) + 1 ≤ #((m + 1) • A) + (m + 1) := by
  classical
  set B := A.image ρ with hBdef
  set h := m + 1 with hhdef
  set H := (h • B).addStab with hHdef
  by_cases hBH : B ⊆ H
  · exact Or.inl hBH
  right
  have hBne : B.Nonempty := ⟨ρ 0, mem_image_of_mem _ h0⟩
  have h0B : (0 : G) ∈ B := mem_image.2 ⟨0, h0, map_zero ρ⟩
  have hhB : (h • B).Nonempty := hBne.nsmul
  have h0H : (0 : G) ∈ H := zero_mem_addStab.2 hhB
  have hHadd : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H := fun x hx y hy ↦ add_mem_stab hx hy
  have hhBH : h • B + H = h • B := add_addStab _
  -- `|B + H| > |H|`
  have hE1 : #H < #(B + H) := by
    obtain ⟨b, hb, hbH⟩ := not_subset.1 hBH
    refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨subset_add_right _ h0B, fun heq ↦ hbH ?_⟩)
    rw [heq]; exact subset_add_left _ h0H hb
  -- a new element `x ∈ hB \ (mB + H)`
  have hstep := kneser_step (h := h) hBne (j := m) le_rfl
  rw [← hHdef, hhBH] at hstep
  obtain ⟨x, hxh, hxm⟩ : ∃ x ∈ h • B, x ∉ m • B + H := by
    by_contra hcon
    push Not at hcon
    have := card_le_card (show h • B ⊆ m • B + H from hcon)
    omega
  -- the coset `C = x + H`
  set C := (h • B).filter (fun r ↦ r - x ∈ H) with hCdef
  have hCcard : #C ≤ #H := by
    have : C ⊆ H.image (x + ·) := by
      intro r hr
      exact mem_image.2 ⟨r - x, (mem_filter.1 hr).2, by abel⟩
    exact (card_le_card this).trans card_image_le
  have hCsub : C ⊆ h • B := filter_subset _ _
  have hC : ∀ z ∈ m • A, ρ z ∉ C := by
    intro z hz hzC
    apply hxm
    have hzB : ρ z ∈ m • B := by rw [hBdef, ← image_nsmul]; exact mem_image_of_mem _ hz
    have hneg := neg_mem_stab hhB (mem_filter.1 hzC).2
    exact mem_add.2 ⟨ρ z, hzB, -(ρ z - x), hneg, by abel⟩
  have hgain := card_nsmul_add_card_image_sdiff_le ρ h0 hL hLpos hρL m C hC
  have himg : (h • A).image ρ = h • B := by rw [hBdef, image_nsmul]
  rw [himg] at hgain
  have hsd : #(h • B) ≤ #(h • B \ C) + #C := by
    rw [card_sdiff_of_subset hCsub]; omega
  have hfilt : ((h • A).filter (fun z ↦ ρ z ∈ C)) =
      ((h • A).filter (fun z ↦ ρ z - x ∈ H)) := by
    refine filter_congr fun z hz ↦ ?_
    simp only [hCdef, mem_filter, and_iff_right_iff_imp]
    intro _
    rw [← himg]; exact mem_image_of_mem _ hz
  rw [hfilt] at hgain
  have hfib := card_fiber_ge ρ H h0H hHadd m x hxh
  have hit := kneser_iter (h := h) hBne m le_rfl
  rw [← hHdef, hhBH] at hit
  nlinarith

/-! ### Step 5: the case `B ⊆ H` -/

/-- An additive subgroup of `ℤ` containing a finset contains its gcd. -/
private lemma gcd_mem (I : AddSubgroup ℤ) (s : Finset ℤ) (hs : ∀ a ∈ s, a ∈ I) :
    s.gcd id ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [gcd_insert, id, ← Int.coe_gcd, Int.gcd_eq_gcd_ab]
    have ha : a ∈ I := hs a (mem_insert_self _ _)
    have hg : s.gcd id ∈ I := ih fun b hb ↦ hs b (mem_insert_of_mem hb)
    refine I.add_mem ?_ ?_
    · rw [mul_comm, ← smul_eq_mul]; exact I.zsmul_mem ha _
    · rw [mul_comm, ← smul_eq_mul]; exact I.zsmul_mem hg _

end LevIteratedSumset

open LevIteratedSumset in
/-- **Lev's lower bound for iterated sumsets.** Let $A$ be a finite set of integers with
$k = |A| \ge 3$ elements, smallest element $\min A = 0$ and $\gcd(A) = 1$. For $n \ge 1$ let
$nA = \{a_1 + \dots + a_n : a_1, \dots, a_n \in A\}$ be the $n$-fold sumset of $A$. Then for
every integer $h \ge 2$,
$$|hA| \ge |(h - 1)A| + \min\{\max A,\ h(k - 2) + 1\}.$$

Source: Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*, INTEGERS 25 (2025),
Article A12, Theorem 13 (Lev) (`integers-2025-A12-thm-13`). -/
theorem lev_nsmul_card_ge (A : Finset ℤ) (hk : 3 ≤ A.card) (h0 : 0 ∈ A)
    (hnonneg : ∀ a ∈ A, 0 ≤ a) (hgcd : A.gcd id = 1) (h : ℕ) (hh : 2 ≤ h) :
    (((h - 1) • A).card : ℤ) + min (A.max' ⟨0, h0⟩) ((h : ℤ) * (A.card - 2) + 1) ≤
      ((h • A).card : ℤ) := by
  classical
  set L := A.max' ⟨0, h0⟩ with hLdef
  have hLA : L ∈ A := max'_mem _ _
  have hle : ∀ a ∈ A, a ≤ L := fun a ha ↦ le_max' _ _ ha
  have hLpos : 0 < L := by
    by_contra hcon
    have hsub : A ⊆ {0} := fun a ha ↦ by
      have := hnonneg a ha; have := hle a ha; rw [mem_singleton]; omega
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, (ℓ : ℤ) = L := ⟨L.toNat, Int.toNat_of_nonneg hLpos.le⟩
  have : NeZero ℓ := ⟨by omega⟩
  set ρ : ℤ →+ ZMod ℓ := Int.castAddHom (ZMod ℓ) with hρdef
  have hρL : ρ L = 0 := by simp [ρ, ← hℓ]
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  simp only [Nat.add_sub_cancel]
  set B := A.image ρ with hBdef
  -- `|B| ≥ k - 1`: reduction is injective on `A \ {L} ⊆ [0, L)`
  have hBcard : A.card - 1 ≤ #B := by
    have hinj : Set.InjOn ρ (A.erase L : Set ℤ) := by
      intro a ha a' ha' heq
      simp only [coe_erase, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff] at ha ha'
      have h1 := hnonneg a ha.1
      have h1' := hnonneg a' ha'.1
      have h2 : a < ℓ := by have := hle a ha.1; have := ha.2; omega
      have h2' : a' < ℓ := by have := hle a' ha'.1; have := ha'.2; omega
      have heq' : ((a : ℤ) : ZMod ℓ) = ((a' : ℤ) : ZMod ℓ) := heq
      rw [ZMod.intCast_eq_intCast_iff', Int.emod_eq_of_lt h1 h2, Int.emod_eq_of_lt h1' h2'] at heq'
      exact heq'
    have h3 := card_image_of_injOn hinj
    rw [card_erase_of_mem hLA] at h3
    have h4 : #((A.erase L).image ρ) ≤ #B := card_le_card (image_subset_image (erase_subset L A))
    omega
  rcases generic ρ h0 hLA hLpos hρL m hm with hBH | hgen
  · -- `B ⊆ H`: then `H` is everything and `(m + 1)B` is all of `ℤ/ℓℤ`
    set H := ((m + 1) • B).addStab with hHdef
    have hBne : B.Nonempty := ⟨ρ 0, mem_image_of_mem _ h0⟩
    have hhB : ((m + 1) • B).Nonempty := hBne.nsmul
    have hmemH : ∀ g, g ∈ H ↔
        g ∈ AddAction.stabilizer (ZMod ℓ) ((((m + 1) • B : Finset (ZMod ℓ))) : Set (ZMod ℓ)) :=
      fun g ↦ by rw [← mem_coe (s := H), hHdef, coe_addStab hhB]; exact SetLike.mem_coe
    set I := (AddAction.stabilizer (ZMod ℓ)
      ((((m + 1) • B : Finset (ZMod ℓ))) : Set (ZMod ℓ))).comap ρ
    have hAI : ∀ a ∈ A, a ∈ I := fun a ha ↦ by
      rw [AddSubgroup.mem_comap, ← hmemH]; exact hBH (mem_image_of_mem _ ha)
    have h1I : (1 : ℤ) ∈ I := by simpa [hgcd] using gcd_mem I A hAI
    have hall : ∀ g : ZMod ℓ, g ∈ H := by
      intro g
      have hg : ((g.val : ℤ) : ℤ) ∈ I := by
        have := I.zsmul_mem h1I (g.val : ℤ); simpa using this
      rw [hmemH]
      have := (AddSubgroup.mem_comap).1 hg
      simpa [ρ] using this
    have huniv : (m + 1) • B = univ := by
      refine eq_univ_of_forall fun g ↦ ?_
      obtain ⟨b, hb⟩ := hhB
      have : g = (g - b) + b := by abel
      rw [this, ← addStab_add ((m + 1) • B)]
      exact add_mem_add (hall _) hb
    have hgain := card_nsmul_add_card_image_sdiff_le ρ h0 hLA hLpos hρL m ∅ (by simp)
    rw [sdiff_empty, image_nsmul, ← hBdef, huniv, card_univ, ZMod.card] at hgain
    have : ((m • A).card : ℤ) + ℓ ≤ ((m + 1) • A).card := by exact_mod_cast (by omega)
    have hmin := min_le_left L (((m + 1 : ℕ) : ℤ) * (A.card - 2) + 1)
    omega
  · -- the generic bound
    have h1 : ((A.card : ℤ) - 1) ≤ (#B : ℤ) := by omega
    have h2 : ((#(m • A) : ℕ) : ℤ) + ((m : ℤ) + 1) * #B + 1 ≤ #((m + 1) • A) + ((m : ℤ) + 1) := by
      exact_mod_cast hgen
    have h3 := min_le_right L (((m + 1 : ℕ) : ℤ) * (A.card - 2) + 1)
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℤ) ≤ m + 1)
    push_cast at h3 ⊢
    nlinarith

open LevIteratedSumset in
/-- **Freiman's $3k - 4$ theorem.** Let $A$ be a finite set of integers with $|A| = k \ge 3$,
$\min A = 0$ and $\gcd(A) = 1$, and let $b$ be a natural number. If
$|2A| = 2k - 1 + b \le 3k - 4$, where $2A = \{a + a' : a, a' \in A\}$, then $A$ is contained in
an arithmetic progression of length at most $k + b$.

Since $|2A| \ge 2k - 1$ always, taking $b$ to be a natural number loses nothing.

Source: Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*, INTEGERS 25 (2025),
Article A12, Theorem 5 (Freiman's `3k - 4` theorem) (`integers-2025-A12-thm-5`). -/
theorem freiman_three_k_sub_four (A : Finset ℤ) (hk : 3 ≤ A.card) (h0 : 0 ∈ A)
    (hnonneg : ∀ a ∈ A, 0 ≤ a) (hgcd : A.gcd id = 1) (b : ℕ)
    (hcard : (2 • A).card = 2 * A.card - 1 + b) (hb : 2 * A.card - 1 + b ≤ 3 * A.card - 4) :
    ∃ (P : Set ℤ) (l : ℕ), l ≤ A.card + b ∧ P.IsAPOfLength l ∧ (A : Set ℤ) ⊆ P := by
  classical
  have hlev := lev_nsmul_card_ge A hk h0 hnonneg hgcd 2 le_rfl
  set L := A.max' ⟨0, h0⟩ with hLdef
  have hle : ∀ a ∈ A, a ≤ L := fun a ha ↦ le_max' _ _ ha
  have hL0 : 0 ≤ L := hle 0 h0
  simp only [show 2 - 1 = 1 from rfl, one_nsmul, hcard] at hlev
  -- `max A ≤ k - 1 + b`
  have hLle : L ≤ (A.card : ℤ) - 1 + b := by
    rcases le_total L ((2 : ℕ) * ((A.card : ℤ) - 2) + 1) with hmin | hmin
    · rw [min_eq_left hmin] at hlev; push_cast at hlev; omega
    · rw [min_eq_right hmin] at hlev; push_cast at hlev hmin; omega
  refine ⟨{x | ∃ (n : ℕ) (_ : (n : ℕ∞) < ((L.toNat + 1 : ℕ) : ℕ∞)), 0 + n • (1 : ℤ) = x},
    L.toNat + 1, by omega, ⟨0, 1, ?_, rfl⟩, ?_⟩
  · have hP : {x | ∃ (n : ℕ) (_ : (n : ℕ∞) < ((L.toNat + 1 : ℕ) : ℕ∞)), 0 + n • (1 : ℤ) = x} =
        (((Finset.range (L.toNat + 1)).image (Nat.cast : ℕ → ℤ) : Finset ℤ) : Set ℤ) := by
      ext x
      simp only [Set.mem_ofPred_eq, coe_image, coe_range, Set.mem_image, Set.mem_Iio, zero_add,
        nsmul_eq_mul, mul_one, exists_prop]
      constructor
      · rintro ⟨n, hn, rfl⟩; exact ⟨n, by exact_mod_cast hn, rfl⟩
      · rintro ⟨n, hn, rfl⟩; exact ⟨n, by exact_mod_cast hn, rfl⟩
    rw [hP, ← Set.encard, Set.encard_coe_eq_coe_finsetCard,
      card_image_of_injective _ Nat.cast_injective, card_range]
  · intro a ha
    have h1 := hnonneg a ha
    have h2 := hle a ha
    refine ⟨a.toNat, ?_, ?_⟩
    · exact_mod_cast (show a.toNat < L.toNat + 1 by omega)
    · simp [Int.toNat_of_nonneg h1]

end

end MetaMathlibExt
