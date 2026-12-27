/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Ring

/-!
# Lists of natural numbers packed into one natural number

`Nat.ofLanes w l` packs the list `l` into one natural number, entry `i` in bits `w*i` to
`w*i + w - 1` (lane `i`). When every entry is below `2 ^ w`, each lane is read back exactly
(`Nat.testBit_ofLanes`), and arithmetic on whole packed numbers acts lane by lane: sums
(`Nat.ofLanes_add`), differences (`Nat.ofLanes_sub`), multiples (`Nat.ofLanes_mul`), a shift by one
lane (`Nat.ofLanes_shiftRight`), a bitwise and (`Nat.ofLanes_land`). The kernel evaluates `+`, `-`,
`*`, `>>>` and `&&&` on natural number literals with GMP, so one such operation on a packed
number does the work of one operation per lane.

The packed floor average of neighbouring lanes, one level of a de Casteljau halving, is
`Nat.avgPacked`; `Nat.avgPacked_ofLanes` shows that it is the list
`Nat.avgList l` of the floors `⌊(lᵢ + lᵢ₊₁)/2⌋` (the last lane averaged with `0`).
-/

@[expose] public section

namespace Nat

/-- The list `l` packed into one natural number in lanes of `w` bits, entry `0` lowest. -/
def ofLanes (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => a + 2 ^ w * ofLanes w l

@[simp] theorem ofLanes_nil (w : ℕ) : ofLanes w [] = 0 := rfl

@[simp] theorem ofLanes_cons (w a : ℕ) (l : List ℕ) :
    ofLanes w (a :: l) = a + 2 ^ w * ofLanes w l := rfl

/-- Every entry of `l` is below `2 ^ w`. -/
def LanesFit (w : ℕ) (l : List ℕ) : Prop := ∀ x ∈ l, x < 2 ^ w

theorem LanesFit.of_cons {w a : ℕ} {l : List ℕ} (h : LanesFit w (a :: l)) : LanesFit w l :=
  fun x hx => h x (List.mem_cons_of_mem a hx)

theorem LanesFit.head {w a : ℕ} {l : List ℕ} (h : LanesFit w (a :: l)) : a < 2 ^ w :=
  h a List.mem_cons_self

/-- Bit `i` of a packed number is bit `i % w` of lane `i / w`, when every entry fits. -/
theorem testBit_ofLanes {w : ℕ} (hw : 0 < w) :
    ∀ (l : List ℕ), LanesFit w l → ∀ i, (ofLanes w l).testBit i = (l.getD (i / w) 0).testBit (i % w)
  | [], _, i => by simp
  | a :: l, h, i => by
    rw [ofLanes_cons, Nat.add_comm, testBit_two_pow_mul_add _ h.head]
    by_cases hi : i < w
    · simp only [hi, ↓reduceIte]
      rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
      rfl
    · simp only [hi, ↓reduceIte]
      rw [testBit_ofLanes hw l h.of_cons (i - w)]
      have hiw : w ≤ i := Nat.le_of_not_lt hi
      have h1 : i / w = (i - w) / w + 1 := by
        rw [← Nat.sub_add_cancel hiw, Nat.add_div_right _ hw, Nat.sub_add_cancel hiw]
      have h2 : i % w = (i - w) % w := by
        conv_lhs => rw [← Nat.sub_add_cancel hiw]
        exact Nat.add_mod_right _ _
      rw [h1, h2]
      rfl

/-- Lane `j` of a packed number, when every entry fits. -/
theorem ofLanes_shiftRight_mod {w : ℕ} :
    ∀ (l : List ℕ), LanesFit w l → ∀ j, (ofLanes w l >>> (w * j)) % 2 ^ w = l.getD j 0
  | [], _, j => by simp [Nat.shiftRight_eq_div_pow]
  | a :: l, h, 0 => by
    rw [Nat.mul_zero, Nat.shiftRight_zero, ofLanes_cons, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h.head]
    rfl
  | a :: l, h, j + 1 => by
    rw [Nat.mul_succ, Nat.add_comm (w * j) w, Nat.shiftRight_add, ofLanes_cons,
      Nat.shiftRight_eq_div_pow (a + _) w, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
      Nat.div_eq_of_lt h.head, Nat.zero_add]
    exact ofLanes_shiftRight_mod l h.of_cons j

/-- Sums act lane by lane (no condition: carries are part of the packed value). -/
theorem ofLanes_add (w : ℕ) :
    ∀ (a b : List ℕ), a.length = b.length →
      ofLanes w (List.zipWith (· + ·) a b) = ofLanes w a + ofLanes w b
  | [], [], _ => rfl
  | x :: a, y :: b, h => by
    simp only [List.zipWith_cons_cons, ofLanes_cons]
    rw [ofLanes_add w a b (by simpa using h)]
    ring

/-- Multiples act lane by lane. -/
theorem ofLanes_mul (w c : ℕ) : ∀ (a : List ℕ), ofLanes w (a.map (c * ·)) = c * ofLanes w a
  | [] => by simp
  | x :: a => by
    simp only [List.map_cons, ofLanes_cons]
    rw [ofLanes_mul w c a]
    ring

/-- Packing is monotone in each entry. -/
theorem ofLanes_le_ofLanes (w : ℕ) :
    ∀ (a b : List ℕ), a.length = b.length → (∀ i, b.getD i 0 ≤ a.getD i 0) →
      ofLanes w b ≤ ofLanes w a
  | [], [], _, _ => le_rfl
  | x :: a, y :: b, h, hle => by
    have h1 := ofLanes_le_ofLanes w a b (by simpa using h) (fun i => hle (i + 1))
    have h0 : y ≤ x := hle 0
    simp only [ofLanes_cons]
    exact Nat.add_le_add h0 (Nat.mul_le_mul_left _ h1)

/-- Differences act lane by lane when no lane borrows. -/
theorem ofLanes_sub (w : ℕ) :
    ∀ (a b : List ℕ), a.length = b.length → (∀ i, b.getD i 0 ≤ a.getD i 0) →
      ofLanes w (List.zipWith (· - ·) a b) = ofLanes w a - ofLanes w b
  | [], [], _, _ => rfl
  | x :: a, y :: b, h, hle => by
    have hl : a.length = b.length := by simpa using h
    have hrest : ∀ i, b.getD i 0 ≤ a.getD i 0 := fun i => hle (i + 1)
    have h0 : y ≤ x := hle 0
    have hm := ofLanes_le_ofLanes w a b hl hrest
    simp only [List.zipWith_cons_cons, ofLanes_cons]
    rw [ofLanes_sub w a b hl hrest, Nat.mul_sub]
    have : 2 ^ w * ofLanes w b ≤ 2 ^ w * ofLanes w a := Nat.mul_le_mul_left _ hm
    omega

/-- A shift by one lane drops the lowest entry, when it fits. -/
theorem ofLanes_shiftRight {w a : ℕ} {l : List ℕ} (ha : a < 2 ^ w) :
    ofLanes w (a :: l) >>> w = ofLanes w l := by
  rw [ofLanes_cons, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
    Nat.div_eq_of_lt ha, Nat.zero_add]

theorem LanesFit.zipWith {w : ℕ} {f : ℕ → ℕ → ℕ} (hf : ∀ x y, x < 2 ^ w → f x y < 2 ^ w)
    {a : List ℕ} (ha : LanesFit w a) (b : List ℕ) : LanesFit w (List.zipWith f a b) := by
  intro z hz
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  rw [List.getElem_zipWith]
  exact hf _ _ (ha _ (List.getElem_mem _))

/-- Bitwise and acts lane by lane, when every entry of the first list fits. -/
theorem ofLanes_land {w : ℕ} (hw : 0 < w) (a b : List ℕ) (hab : a.length = b.length)
    (ha : LanesFit w a) (hb : LanesFit w b) :
    ofLanes w a &&& ofLanes w b = ofLanes w (List.zipWith (· &&& ·) a b) := by
  have hz : LanesFit w (List.zipWith (· &&& ·) a b) :=
    LanesFit.zipWith (fun x y hx => lt_of_le_of_lt Nat.and_le_left hx) ha b
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_land, testBit_ofLanes hw a ha, testBit_ofLanes hw b hb, testBit_ofLanes hw _ hz,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_zipWith]
  rcases h : a[i / w]? with _ | x
  · have : b[i / w]? = none := by
      rw [List.getElem?_eq_none_iff] at h ⊢; omega
    simp [this]
  · obtain ⟨y, hy⟩ : ∃ y, b[i / w]? = some y := by
      have : i / w < b.length := by
        rw [← hab]; exact (List.getElem?_eq_some_iff.mp h).1
      exact ⟨_, List.getElem?_eq_getElem this⟩
    simp [hy]

/-- The list of floors `⌊(lᵢ + lᵢ₊₁)/2⌋`, the last entry averaged with `0`. -/
def avgList (l : List ℕ) : List ℕ := List.zipWith (fun x y => (x + y) / 2) l (l.tail ++ [0])

@[simp] theorem length_avgList (l : List ℕ) : (avgList l).length = l.length := by
  simp [avgList]; cases l <;> simp

/-- The packed number with every one of `n` lanes equal to `1`. -/
def onesLanes (w n : ℕ) : ℕ := ofLanes w (List.replicate n 1)

/-- The packed floor average of neighbouring lanes: `S = C + (C >>> w)`, its lane parities
cleared, then halved. -/
def avgPacked (w n C : ℕ) : ℕ :=
  let S := C + (C >>> w)
  (S - (S &&& onesLanes w n)) >>> 1

theorem ofLanes_append_zero (w : ℕ) : ∀ (l : List ℕ), ofLanes w (l ++ [0]) = ofLanes w l
  | [] => by simp
  | a :: l => by simp only [List.cons_append, ofLanes_cons, ofLanes_append_zero w l]

theorem ofLanes_tail_shift {w : ℕ} {l : List ℕ} (h : LanesFit w l) :
    ofLanes w l >>> w = ofLanes w (l.tail ++ [0]) := by
  cases l with
  | nil => simp [Nat.shiftRight_eq_div_pow, ofLanes]
  | cons a l => rw [ofLanes_shiftRight h.head, List.tail_cons, ofLanes_append_zero]

/-- **One packed de Casteljau level.** If every entry of `l` is below `2 ^ (w - 1)`, the packed
floor average of `ofLanes w l` is `ofLanes w (avgList l)`. -/
theorem avgPacked_ofLanes {w : ℕ} (hw : 0 < w) (l : List ℕ) (h : ∀ x ∈ l, x < 2 ^ (w - 1)) :
    avgPacked w l.length (ofLanes w l) = ofLanes w (avgList l) := by
  by_cases hne : l = []
  · subst hne; simp [avgPacked, avgList, onesLanes, ofLanes, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ (w - 1) + 2 ^ (w - 1) = 2 ^ w := by
    rw [← Nat.two_mul, ← Nat.pow_succ']
    congr 1
    omega
  have hfit : LanesFit w l := fun x hx =>
    lt_of_lt_of_le (h x hx) (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le w 1))
  set t := l.tail ++ [0] with ht
  have hlen : l.length = t.length := by
    rw [ht, List.length_append, List.length_tail]
    have := List.length_pos_iff.mpr hne
    simp; omega
  have ht' : ∀ x ∈ t, x < 2 ^ (w - 1) := by
    intro x hx
    rw [ht, List.mem_append] at hx
    rcases hx with hx | hx
    · exact h x (List.mem_of_mem_tail hx)
    · rw [List.mem_singleton] at hx; subst hx; exact Nat.two_pow_pos _
  set s := List.zipWith (· + ·) l t with hs
  have hslen : s.length = l.length := by simp [hs, hlen]
  have hsfit : LanesFit w s := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < l.length := by rw [← hslen]; exact hi
    rw [List.getElem_zipWith]
    have := h _ (List.getElem_mem (l := l) hi')
    have := ht' _ (List.getElem_mem (l := t) (by rw [← hlen]; exact hi'))
    omega
  have hS : ofLanes w l + (ofLanes w l >>> w) = ofLanes w s := by
    rw [ofLanes_tail_shift hfit, hs, ofLanes_add w l t hlen]
  have hones : LanesFit w (List.replicate l.length 1) := by
    intro x hx; rw [List.eq_of_mem_replicate hx]; exact Nat.one_lt_two_pow (by omega)
  set par := List.zipWith (· &&& ·) s (List.replicate l.length 1) with hpar
  have hand : ofLanes w s &&& onesLanes w l.length = ofLanes w par := by
    rw [onesLanes, ofLanes_land hw s _ (by simp [hslen]) hsfit hones]
  have hparlen : par.length = s.length := by simp [hpar, hslen]
  have hparle : ∀ i, par.getD i 0 ≤ s.getD i 0 := by
    intro i
    rw [hpar, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
    rcases s[i]? with _ | x
    · simp
    · cases (List.replicate l.length 1)[i]? <;> simp [Nat.and_le_left]
  have hdiff : List.zipWith (· - ·) s par = (avgList l).map (2 * ·) := by
    apply List.ext_getElem
    · simp [hparlen, hslen]
    · intro i h1 h2
      simp only [List.getElem_zipWith, List.getElem_map, hpar, List.getElem_replicate,
        Nat.and_one_is_mod, avgList]
      simp only [hs, ht, List.getElem_zipWith]
      omega
  simp only [avgPacked]
  rw [hS, hand, ← ofLanes_sub w s par hparlen.symm hparle, hdiff, ofLanes_mul,
    Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.mul_div_cancel_left _ (by decide)]

end Nat
