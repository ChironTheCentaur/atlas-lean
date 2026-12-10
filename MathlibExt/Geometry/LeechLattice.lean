/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib

/-!
# The Leech lattice from the binary Golay code

The binary Golay code is spanned by twelve octads of the Witt design `S(5,8,24)`; the octads
are taken from our octad list in `WittDesignS5824FC` (ChironTheCentaur/formal-conjectures-proofs,
generated there from the cyclic `[23,12,7]` Golay code). The kernel checks that all `4096`
codewords have weight `0, 8, 12, 16` or `24`.

The Leech lattice `Λ₂₄` is the set of `x/√8`, `x ∈ ℤ²⁴`, with `xᵢ ≡ m + 2cᵢ (mod 4)` and
`∑ xᵢ ≡ 4m (mod 8)` for some `m ∈ {0,1}` and Golay codeword `c` (J. H. Conway and
N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 4, §11). We prove:

* `thirtytwo_le_sum_sq`: nonzero `x` satisfying the conditions have `∑ xᵢ² ≥ 32`;
* `leechBasis`: an explicit triangular basis whose rows satisfy the conditions;
* `two_le_norm_of_mem_span`: its `ℤ`-span has minimal norm `2`;
* `volume_fundamentalDomain_leech`: its covolume is `1`.

The route is the standard textbook one, written here from scratch. A Lean proof of the 8- and
24-dimensional sphere packing theorems also exists in thefundamentaltheor3m/Sphere-Packing-Lean
(Apache-2.0); no code is taken from it.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Geometry.LeechLattice

/-! ## The binary Golay code -/

/-- **Generators of the binary Golay code.** Twelve octads of `S(5,8,24)` as 24-bit masks
(bit `i` = coordinate `i`); they are entries 0, 1, 3, 6, 13, 25, 45, 78, 130, 210, 330, 506 of the
octad list of `WittDesignS5824FC` (ChironTheCentaur/formal-conjectures-proofs). -/
def golayGens : List ℕ := [7973, 8559, 17118, 34236, 68472, 133589, 265359, 525883, 1051766,
  2099145, 4198290, 8391395]

/-- **Subset sums of generators.** `combo l a` is the XOR of the entries of `l` selected by the
binary digits of `a`. -/
def combo : List ℕ → ℕ → ℕ
  | [], _ => 0
  | g :: gs, a => (if a.testBit 0 then g else 0) ^^^ combo gs (a / 2)

/-- `combo l` turns XOR of selectors into XOR of codewords. -/
theorem combo_xor (l : List ℕ) (a b : ℕ) : combo l (a ^^^ b) = combo l a ^^^ combo l b := by
  induction l generalizing a b with
  | nil => simp [combo]
  | cons g gs ih =>
    have hd : (a ^^^ b) / 2 = a / 2 ^^^ b / 2 := by
      exact Nat.xor_div_two
    simp only [combo, Nat.testBit_xor, hd, ih]
    cases a.testBit 0 <;> cases b.testBit 0 <;> simp [Nat.xor_assoc, Nat.xor_left_comm]

/-- **The binary Golay code.** The `2¹²` XOR combinations of `golayGens`. -/
def IsGolay (c : ℕ) : Prop := ∃ a < 4096, combo golayGens a = c

/-- The zero word is a codeword. -/
theorem isGolay_zero : IsGolay 0 := ⟨0, by norm_num, by decide⟩

/-- The Golay code is closed under XOR. -/
theorem isGolay_xor {c d : ℕ} (hc : IsGolay c) (hd : IsGolay d) : IsGolay (c ^^^ d) := by
  obtain ⟨a, ha, rfl⟩ := hc
  obtain ⟨b, hb, rfl⟩ := hd
  refine ⟨a ^^^ b, ?_, combo_xor _ _ _⟩
  have := Nat.xor_lt_two_pow (n := 12) (by simpa using ha) (by simpa using hb)
  simpa using this

/-- The all-ones word of length `24`. -/
def allOnes : ℕ := 16777215

/-- The all-ones word is a codeword. -/
theorem isGolay_allOnes : IsGolay allOnes := ⟨4095, by norm_num, by decide +kernel⟩

/-- The `i`-th coordinate of a codeword, as an integer `0` or `1`. -/
def bit (c : ℕ) (i : Fin 24) : ℤ := if c.testBit i then 1 else 0

/-- Coordinates are `0` or `1`. -/
theorem bit_zero_or_one (c : ℕ) (i : Fin 24) : bit c i = 0 ∨ bit c i = 1 := by
  unfold bit; split_ifs <;> simp

/-- Coordinates of an XOR add modulo `2`. -/
theorem two_dvd_bit_xor (c d : ℕ) (i : Fin 24) :
    (2 : ℤ) ∣ bit (c ^^^ d) i - bit c i - bit d i := by
  unfold bit
  rw [Nat.testBit_xor]
  cases c.testBit i <;> cases d.testBit i <;> decide

/-- Every coordinate of the all-ones word is `1`. -/
theorem bit_allOnes (i : Fin 24) : bit allOnes i = 1 := by
  fin_cases i <;> decide

/-- Every coordinate of the zero word is `0`. -/
theorem bit_zero (i : Fin 24) : bit 0 i = 0 := by simp [bit]

/-- The weight of a codeword. -/
def wt (c : ℕ) : ℤ := ∑ i : Fin 24, bit c i

/-- The weight of a word, computed on its low `24` bits as a list count. -/
def wtNat (c : ℕ) : ℕ := ((List.range 24).filter fun i => c.testBit i).length

/-- The Golay weights `0, 8, 12, 16, 24`. -/
def wtOK (w : ℕ) : Bool := w == 0 || w == 8 || w == 12 || w == 16 || w == 24

/-- **Weight enumeration.** Each of the `4096` codewords has weight `0, 8, 12, 16` or `24`
(checked by the kernel). -/
theorem allWts : (List.range 4096).all (fun a => wtOK (wtNat (combo golayGens a))) = true := by
  decide +kernel

/-- The two weight functions agree. -/
theorem wt_eq_wtNat (c : ℕ) : wt c = wtNat c := by
  unfold wt wtNat bit
  rw [Fin.sum_univ_eq_sum_range (fun i => if c.testBit i then (1 : ℤ) else 0) 24]
  generalize 24 = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.filter_append, List.length_append]
    cases h : c.testBit n <;> simp [h]

/-- **Golay weights.** Every codeword has weight `0, 8, 12, 16` or `24`. -/
theorem wt_of_isGolay {c : ℕ} (hc : IsGolay c) :
    wt c = 0 ∨ wt c = 8 ∨ wt c = 12 ∨ wt c = 16 ∨ wt c = 24 := by
  obtain ⟨a, ha, rfl⟩ := hc
  have h := List.all_eq_true.1 allWts a (List.mem_range.2 ha)
  rw [wt_eq_wtNat]
  simp only [wtOK, Bool.or_eq_true, beq_iff_eq] at h
  omega


/-! ## The Leech predicate on `ℤ²⁴` (coordinates scaled by `√8`) -/

/-- **The Leech conditions** (Conway–Sloane, *SPLAG* Ch. 4 §11) on `x ∈ ℤ²⁴`, the coordinates
of a Leech vector scaled by `√8`: for some `m ∈ {0,1}` and codeword `c`, `xᵢ ≡ m + 2cᵢ (mod 4)`
for all `i` and `∑ xᵢ ≡ 4m (mod 8)`. -/
def LeechPred (x : Fin 24 → ℤ) : Prop :=
  ∃ m : ℤ, (m = 0 ∨ m = 1) ∧ ∃ c, IsGolay c ∧ (∀ i, (4 : ℤ) ∣ x i - m - 2 * bit c i) ∧
    (8 : ℤ) ∣ ∑ i, x i - 4 * m

/-- `0` satisfies the Leech conditions. -/
theorem leechPred_zero : LeechPred 0 :=
  ⟨0, Or.inl rfl, 0, isGolay_zero, fun i => by simp [bit_zero], by simp⟩

/-- The Leech conditions are closed under addition. -/
theorem leechPred_add {x y : Fin 24 → ℤ} (hx : LeechPred x) (hy : LeechPred y) :
    LeechPred (x + y) := by
  obtain ⟨m, hm, c, hc, hxi, hxs⟩ := hx
  obtain ⟨m', hm', c', hc', hyi, hys⟩ := hy
  have hs : ∑ i, (x + y) i = ∑ i, x i + ∑ i, y i := by
    simp [Finset.sum_add_distrib]
  by_cases h11 : m = 1 ∧ m' = 1
  · obtain ⟨rfl, rfl⟩ := h11
    refine ⟨0, Or.inl rfl, c ^^^ c' ^^^ allOnes,
      isGolay_xor (isGolay_xor hc hc') isGolay_allOnes, fun i => ?_, ?_⟩
    · have h1 := hxi i
      have h2 := hyi i
      have h3 := two_dvd_bit_xor (c ^^^ c') allOnes i
      have h4 := two_dvd_bit_xor c c' i
      have h5 := bit_allOnes i
      simp only [Pi.add_apply]
      omega
    · rw [hs]; omega
  · refine ⟨m + m', by omega, c ^^^ c', isGolay_xor hc hc', fun i => ?_, ?_⟩
    · have h1 := hxi i
      have h2 := hyi i
      have h4 := two_dvd_bit_xor c c' i
      simp only [Pi.add_apply]
      omega
    · rw [hs]; omega

/-- The Leech conditions are closed under negation. -/
theorem leechPred_neg {x : Fin 24 → ℤ} (hx : LeechPred x) : LeechPred (-x) := by
  obtain ⟨m, hm, c, hc, hxi, hxs⟩ := hx
  have hs : ∑ i, (-x) i = -∑ i, x i := by simp
  rcases hm with rfl | rfl
  · refine ⟨0, Or.inl rfl, c, hc, fun i => ?_, ?_⟩
    · have h1 := hxi i
      have h2 := bit_zero_or_one c i
      simp only [Pi.neg_apply]
      omega
    · rw [hs]; omega
  · refine ⟨1, Or.inr rfl, c ^^^ allOnes, isGolay_xor hc isGolay_allOnes, fun i => ?_, ?_⟩
    · have h1 := hxi i
      have h2 := bit_zero_or_one c i
      have h3 := two_dvd_bit_xor c allOnes i
      have h5 := bit_allOnes i
      have h6 := bit_zero_or_one (c ^^^ allOnes) i
      simp only [Pi.neg_apply]
      omega
    · rw [hs]; omega

/-- The Leech lattice in `√8`-scaled integer coordinates, as an additive subgroup of `ℤ²⁴`. -/
def leechInt : AddSubgroup (Fin 24 → ℤ) where
  carrier := {x | LeechPred x}
  zero_mem' := leechPred_zero
  add_mem' := leechPred_add
  neg_mem' := leechPred_neg

/-! ## Minimal norm -/

/-- An integer `≡ 2 (mod 4)` has square at least `4`. -/
theorem four_le_sq_of_dvd {z : ℤ} (h : (4 : ℤ) ∣ z - 2) : 4 ≤ z ^ 2 := by
  have : z ≤ -2 ∨ 2 ≤ z := by omega
  rcases this with h | h <;> nlinarith

/-- A nonzero multiple of `4` has square at least `16`. -/
theorem sixteen_le_sq {z : ℤ} (h : (4 : ℤ) ∣ z) (hz : z ≠ 0) : 16 ≤ z ^ 2 := by
  have : z ≤ -4 ∨ 4 ≤ z := by omega
  rcases this with h | h <;> nlinarith

/-- A nonzero multiple of `8` has square at least `64`. -/
theorem sixtyfour_le_sq {z : ℤ} (h : (8 : ℤ) ∣ z) (hz : z ≠ 0) : 64 ≤ z ^ 2 := by
  have : z ≤ -8 ∨ 8 ≤ z := by omega
  rcases this with h | h <;> nlinarith

/-- An odd square is `1` modulo `8`. -/
theorem eight_dvd_sq_sub_one {z : ℤ} (h : (2 : ℤ) ∣ z - 1) : (8 : ℤ) ∣ z ^ 2 - 1 := by
  obtain ⟨k, hk⟩ := h
  have hz : z = 2 * k + 1 := by omega
  obtain ⟨j, hj⟩ := Int.even_mul_succ_self k
  refine ⟨j, ?_⟩
  subst hz
  have : (2 * k + 1) ^ 2 - 1 = 4 * (k * (k + 1)) := by ring
  rw [this, hj]; ring

/-- A word of weight `0` has all coordinates `0`. -/
theorem bit_eq_zero_of_wt_eq_zero {c : ℕ} (h : wt c = 0) (i : Fin 24) : bit c i = 0 := by
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin 24)), 0 ≤ bit c j := fun j _ => by
    rcases bit_zero_or_one c j with h | h <;> rw [h]; norm_num
  exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h i (Finset.mem_univ _)

/-- **Minimal norm of the Leech lattice.** A nonzero `x` satisfying the Leech conditions has
`∑ xᵢ² ≥ 32` (that is, squared length `≥ 4` after scaling by `1/√8`). -/
theorem thirtytwo_le_sum_sq {x : Fin 24 → ℤ} (hx : LeechPred x) (h0 : x ≠ 0) :
    32 ≤ ∑ i, x i ^ 2 := by
  obtain ⟨m, hm, c, hc, hxi, hxs⟩ := hx
  have hw := wt_of_isGolay hc
  rcases hm with rfl | rfl
  · -- even case
    by_cases hwz : wt c = 0
    · have hb := bit_eq_zero_of_wt_eq_zero hwz
      have h4 : ∀ i, (4 : ℤ) ∣ x i := fun i => by have := hxi i; rw [hb i] at this; simpa using this
      by_contra hlt
      push Not at hlt
      obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
      replace hj : x j ≠ 0 := hj
      have hothers : ∀ k, k ≠ j → x k = 0 := by
        intro k hkj
        by_contra hk
        have hsub : ({j, k} : Finset (Fin 24)) ⊆ Finset.univ := Finset.subset_univ _
        have := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun i => x i ^ 2)
          (fun i _ _ => sq_nonneg (x i))
        rw [Finset.sum_pair (Ne.symm hkj)] at this
        have := sixteen_le_sq (h4 j) hj
        have := sixteen_le_sq (h4 k) hk
        omega
      have hsum : ∑ i, x i = x j :=
        Finset.sum_eq_single j (fun k _ hk => hothers k hk) (by simp)
      have h8 : (8 : ℤ) ∣ x j := by rw [hsum] at hxs; simpa using hxs
      have := sixtyfour_le_sq h8 hj
      have := Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg (x i))
        (Finset.mem_univ j)
      omega
    · have hw8 : 8 ≤ wt c := by omega
      have hle : ∀ i, 4 * bit c i ≤ x i ^ 2 := by
        intro i
        rcases bit_zero_or_one c i with h | h
        · rw [h]; nlinarith [sq_nonneg (x i)]
        · rw [h]; have := hxi i; rw [h] at this; have := four_le_sq_of_dvd (z := x i) (by omega)
          omega
      calc (32 : ℤ) ≤ 4 * wt c := by omega
        _ = ∑ i, 4 * bit c i := by rw [wt, Finset.mul_sum]
        _ ≤ ∑ i, x i ^ 2 := Finset.sum_le_sum fun i _ => hle i
  · -- odd case
    by_contra hlt
    push Not at hlt
    have h8 : ∀ i, (8 : ℤ) ∣ x i ^ 2 - 1 := fun i => eight_dvd_sq_sub_one (by have := hxi i; omega)
    have hpos : ∀ i, 1 ≤ x i ^ 2 := fun i => by
      have := hxi i
      have : x i ≠ 0 := by omega
      have : 0 < x i ^ 2 := by positivity
      omega
    have hone : ∀ i, x i ^ 2 = 1 := by
      intro i
      by_contra hne
      have h9 : 9 ≤ x i ^ 2 := by have := h8 i; have := hpos i; omega
      have hsplit : ∑ k, x k ^ 2 = ∑ k, (x k ^ 2 - 1) + 24 := by
        rw [Finset.sum_sub_distrib]; simp
      have hle := Finset.single_le_sum (f := fun k => x k ^ 2 - 1)
        (fun k _ => by have := hpos k; omega) (Finset.mem_univ i)
      omega
    have hxv : ∀ i, x i = 1 - 2 * bit c i := by
      intro i
      have h1 := hone i
      have h2 := hxi i
      have h3 := bit_zero_or_one c i
      have : x i = 1 ∨ x i = -1 := by
        have : (x i - 1) * (x i + 1) = 0 := by ring_nf; omega
        rcases mul_eq_zero.1 this with h | h
        · left; omega
        · right; omega
      omega
    have hsum : ∑ i, x i = 24 - 2 * wt c := by
      rw [Finset.sum_congr rfl fun i _ => hxv i, Finset.sum_sub_distrib, wt, Finset.mul_sum]
      simp
    rw [hsum] at hxs
    omega

/-! ## A triangular basis -/

/-- **A triangular basis of the Leech lattice** in `√8`-scaled coordinates: the Hermite normal
form (rows upper triangular, diagonal `1, 2¹¹, 4¹¹, 8`) of the lattice generated by `2·`octads,
`8eᵢ`, `4(e₀ + eᵢ)` and `(-3, 1²³)`, computed outside Lean; every property used is re-checked
below by the kernel. -/
def leechRowsList : List (List ℤ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5],
  [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 2, 2, 2, 0, 2, 2],
  [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 2, 2, 0, 2, 0, 0, 0],
  [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 2, 2, 0, 2, 0, 0],
  [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 2, 2, 0, 2, 0],
  [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2],
  [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 0, 2, 2, 0, 2],
  [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 0, 2, 2, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 2, 0, 2, 2, 2, 0, 0, 0, 2, 2, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 0, 2, 0, 0, 2, 0, 2, 2, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, 2, 2, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 2, 2, 2, 0, 2, 0, 2, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 4],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 4],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 4],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 4],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 4],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 4],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 4],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 4],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8]]

/-- The `k`-th basis row. -/
def leechRow (k j : Fin 24) : ℤ := (leechRowsList.getD k []).getD j 0

/-- The parity class `m` of each row. -/
def rowM (k : Fin 24) : ℤ := if k = 0 then 1 else 0

/-- Selectors of the codeword `c` of each row. -/
def rowCodeList : List ℕ := [0, 3526, 367, 734, 1468, 2459, 2870, 3692, 1595, 3733, 1993, 3441,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The selector of the codeword of row `k`. -/
def rowCode (k : Fin 24) : ℕ := rowCodeList.getD k 0

/-- Each row satisfies the Leech conditions with the listed witnesses (kernel check). -/
theorem rows_check : ∀ k : Fin 24, rowCode k < 4096 ∧
    (∀ i, (4 : ℤ) ∣ leechRow k i - rowM k - 2 * bit (combo golayGens (rowCode k)) i) ∧
    (8 : ℤ) ∣ ∑ i, leechRow k i - 4 * rowM k := by
  decide +kernel

/-- Each basis row satisfies the Leech conditions. -/
theorem leechPred_row (k : Fin 24) : LeechPred (leechRow k) := by
  obtain ⟨h1, h2, h3⟩ := rows_check k
  refine ⟨rowM k, ?_, _, ⟨rowCode k, h1, rfl⟩, h2, h3⟩
  unfold rowM; split_ifs <;> simp

/-- The rows are upper triangular. -/
theorem leechRow_triangular : ∀ k j : Fin 24, j < k → leechRow k j = 0 := by decide +kernel

/-- The diagonal product is `2³⁶ = 8¹²`. -/
theorem prod_leechRow_diag : ∏ k : Fin 24, leechRow k k = 2 ^ 36 := by decide +kernel

/-! ## The Leech lattice in `ℝ²⁴` -/

open MeasureTheory

/-- `ℝ²⁴`. -/
abbrev E24 := EuclideanSpace ℝ (Fin 24)

/-- Integer coordinates to `ℝ²⁴`, scaled by `1/√8`. -/
noncomputable def toE : (Fin 24 → ℤ) →+ E24 where
  toFun x := (Real.sqrt 8)⁻¹ • WithLp.toLp 2 (fun j => (x j : ℝ))
  map_zero' := by ext j; simp
  map_add' x y := by ext j; simp [mul_add]

/-- Coordinates of `toE x`. -/
theorem toE_apply (x : Fin 24 → ℤ) (j : Fin 24) : toE x j = (Real.sqrt 8)⁻¹ * x j := by
  simp [toE]

/-- `‖toE x‖² = (∑ xᵢ²)/8`. -/
theorem norm_toE_sq (x : Fin 24 → ℤ) : ‖toE x‖ ^ 2 = (∑ i, (x i : ℝ) ^ 2) / 8 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [toE_apply, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
  rw [← Finset.mul_sum]; ring

/-- **Minimal length `2`.** A nonzero Leech vector has length at least `2`. -/
theorem two_le_norm_toE {x : Fin 24 → ℤ} (hx : LeechPred x) (h0 : x ≠ 0) : 2 ≤ ‖toE x‖ := by
  have h := thirtytwo_le_sum_sq hx h0
  have h' : (32 : ℝ) ≤ ∑ i, (x i : ℝ) ^ 2 := by exact_mod_cast h
  have h4 : 4 ≤ ‖toE x‖ ^ 2 := by rw [norm_toE_sq]; linarith
  nlinarith [norm_nonneg (toE x)]

/-- **The Leech basis vectors** `leechRow k / √8` in `ℝ²⁴`. -/
noncomputable def leechVec (k : Fin 24) : E24 := toE (leechRow k)

/-- Every point of the `ℤ`-span of the basis is `toE x` for some `x` satisfying the Leech
conditions. -/
theorem exists_of_mem_span {v : E24} (hv : v ∈ Submodule.span ℤ (Set.range leechVec)) :
    ∃ x, LeechPred x ∧ v = toE x := by
  have hle : Submodule.span ℤ (Set.range leechVec) ≤ (leechInt.map toE).toIntSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact ⟨leechRow k, leechPred_row k, rfl⟩
  obtain ⟨x, hx, rfl⟩ := hle hv
  exact ⟨x, hx, rfl⟩

/-- **The Leech lattice has minimal norm `2`.** -/
theorem two_le_norm_of_mem_span {v : E24} (hv : v ∈ Submodule.span ℤ (Set.range leechVec))
    (h0 : v ≠ 0) : 2 ≤ ‖v‖ := by
  obtain ⟨x, hx, rfl⟩ := exists_of_mem_span hv
  refine two_le_norm_toE hx ?_
  rintro rfl
  exact h0 (map_zero toE)

/-- The standard basis of `ℝ²⁴`. -/
noncomputable def b₀ : Module.Basis (Fin 24) ℝ E24 := (EuclideanSpace.basisFun (Fin 24) ℝ).toBasis

/-- **Covolume `1`.** The basis has determinant `8¹² / √8²⁴ = 1`. -/
theorem det_leechVec : b₀.det leechVec = 1 := by
  rw [Module.Basis.det_apply]
  have hM : (b₀.toMatrix leechVec) = Matrix.of fun i j => (Real.sqrt 8)⁻¹ * (leechRow j i : ℝ) := by
    ext i j
    simp [Module.Basis.toMatrix_apply, b₀, leechVec, toE_apply]
  rw [hM, Matrix.det_of_isLowerTriangular]
  · simp only [Matrix.of_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    have : (∏ k : Fin 24, (leechRow k k : ℝ)) = 2 ^ 36 := by exact_mod_cast prod_leechRow_diag
    rw [this]
    have h8 : (Real.sqrt 8)⁻¹ ^ 24 = (8⁻¹ : ℝ) ^ 12 := by
      rw [show (24 : ℕ) = 2 * 12 from rfl, pow_mul, inv_pow, Real.sq_sqrt (by norm_num)]
    rw [h8]; norm_num
  · intro i j hij
    simp only [Matrix.of_apply]
    rw [leechRow_triangular j i hij]; simp


/-- The Leech vectors form a basis of `ℝ²⁴`. -/
theorem leechVec_isBasis :
    LinearIndependent ℝ leechVec ∧ Submodule.span ℝ (Set.range leechVec) = ⊤ :=
  (Module.Basis.is_basis_iff_det b₀).2 (by rw [det_leechVec]; exact isUnit_one)

/-- **The Leech basis** of `ℝ²⁴`. -/
noncomputable def leechBasis : Module.Basis (Fin 24) ℝ E24 :=
  Module.Basis.mk leechVec_isBasis.1 leechVec_isBasis.2.ge

/-- The Leech basis consists of the vectors `leechVec`. -/
theorem leechBasis_coe : ⇑leechBasis = leechVec := Module.Basis.coe_mk _ _

/-- **The Leech lattice has covolume `1`.** -/
theorem volume_fundamentalDomain_leech :
    volume (ZSpan.fundamentalDomain leechBasis) = 1 := by
  rw [ZSpan.measure_fundamentalDomain leechBasis volume b₀, leechBasis_coe, det_leechVec,
    measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped b₀ volume)]
  have := (EuclideanSpace.basisFun (Fin 24) ℝ).volume_parallelepiped
  simp only [b₀, OrthonormalBasis.coe_toBasis] at this ⊢
  simp [this]

end MathlibExt.Geometry.LeechLattice
