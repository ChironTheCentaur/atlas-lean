/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Natural numbers as tensors of lanes

`Nat.lanePack w L f = Σ_{i<L} f i · 2^(w i)` packs the values `f 0, …, f (L−1)` into one natural
number, lane `i` in bits `w i` to `w i + w − 1`; `Nat.lane w x i` reads lane `i` back
(`Nat.lane_lanePack`, when every value is below `2^w`). The kernel evaluates `+`, `-`, `*`, `<<<`,
`>>>` and `&&&` on natural number literals with GMP, so one such operation on a packed number acts
on all lanes at once. This file proves what each operation does lane by lane:

* sums, multiples and (borrow-free) differences (`lanePack_add`, `lanePack_mul`, `lanePack_sub`);
* shifts by whole lanes (`lanePack_shiftLeft`, `lanePack_shiftRight`);
* bitwise and (`lanePack_land`, and with a mask of all-ones or zero lanes `lanePack_land_mask`);
* floor division of every lane by `2^q`: a shift by `q` bits and a mask
  (`lanePack_shiftRight_land`);
* masks built by one multiplication, `Nat.rep x p c` (`rep_eq`), and lanes of lanes
  (`lanePack_regroup`);
* a lanewise comparison by one subtraction and one mask (`le_of_lanes_check`).

Unlike `Nat.ofLanes` (`MathlibExt.Data.Nat.Lanes`), the lanes are a function, so strided
reindexing (`MathlibExt.Data.Nat.LaneStrided`) is arithmetic on indices.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Nat

/-- The number with lane `i < L` equal to `f i`, lanes of `w` bits: `Σ_{i<L} f i · 2^(w i)`. -/
def lanePack (w L : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range L, f i * 2 ^ (w * i)

/-- Lane `i` of `x`, lanes of `w` bits. -/
def lane (w x i : ℕ) : ℕ := (x >>> (w * i)) % 2 ^ w

/-- Every lane below `L` is below `2 ^ b`. -/
def LanesLt (b L : ℕ) (f : ℕ → ℕ) : Prop := ∀ i < L, f i < 2 ^ b

theorem lanePack_zero (w : ℕ) (f : ℕ → ℕ) : lanePack w 0 f = 0 := by simp [lanePack]

theorem lanePack_succ (w L : ℕ) (f : ℕ → ℕ) :
    lanePack w (L + 1) f = 2 ^ (w * L) * f L + lanePack w L f := by
  simp [lanePack, sum_range_succ]; ring

theorem lanePack_congr {w L : ℕ} {f g : ℕ → ℕ} (h : ∀ i < L, f i = g i) :
    lanePack w L f = lanePack w L g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem lanePack_lt {w L : ℕ} {f : ℕ → ℕ} (h : LanesLt w L f) : lanePack w L f < 2 ^ (w * L) := by
  induction L with
  | zero => simp [lanePack]
  | succ L ih =>
    rw [lanePack_succ]
    have h1 := ih fun i hi => h i (by omega)
    have h2 : f L + 1 ≤ 2 ^ w := h L (by omega)
    calc 2 ^ (w * L) * f L + lanePack w L f < 2 ^ (w * L) * f L + 2 ^ (w * L) := by omega
      _ = 2 ^ (w * L) * (f L + 1) := by ring
      _ ≤ 2 ^ (w * L) * 2 ^ w := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (w * (L + 1)) := by rw [← Nat.pow_add]; ring_nf

theorem lanePack_add (w L : ℕ) (f g : ℕ → ℕ) :
    lanePack w L f + lanePack w L g = lanePack w L (fun i => f i + g i) := by
  simp [lanePack, ← sum_add_distrib, add_mul]

theorem lanePack_mul (w L c : ℕ) (f : ℕ → ℕ) :
    c * lanePack w L f = lanePack w L (fun i => c * f i) := by
  simp [lanePack, mul_sum, mul_assoc]

theorem lanePack_sub {w L : ℕ} {f g : ℕ → ℕ} (h : ∀ i < L, g i ≤ f i) :
    lanePack w L f - lanePack w L g = lanePack w L (fun i => f i - g i) := by
  have : lanePack w L f = lanePack w L (fun i => f i - g i) + lanePack w L g := by
    rw [lanePack_add]; exact lanePack_congr fun i hi => by have := h i hi; omega
  omega

/-- Bit `r < w` of lane `i`. -/
theorem testBit_lanePack {w L : ℕ} {f : ℕ → ℕ} (h : LanesLt w L f) (i : ℕ) {r : ℕ} (hr : r < w) :
    (lanePack w L f).testBit (w * i + r) = (decide (i < L) && (f i).testBit r) := by
  induction L with
  | zero => simp [lanePack]
  | succ L ih =>
    rw [lanePack_succ, testBit_two_pow_mul_add _ (lanePack_lt fun j hj => h j (by omega))]
    rcases lt_trichotomy i L with hi | rfl | hi
    · have : w * i + r < w * L := by
        calc w * i + r < w * i + w := by omega
          _ = w * (i + 1) := by ring
          _ ≤ w * L := Nat.mul_le_mul_left _ hi
      simp only [this, ↓reduceIte, ih fun j hj => h j (by omega)]
      simp [hi, show i < L + 1 by omega]
    · simp
    · have h1 : ¬ w * i + r < w * L := by
        have := Nat.mul_le_mul_left w hi.le; omega
      simp only [h1, ↓reduceIte]
      have h2 : w ≤ w * i + r - w * L := by
        have := Nat.mul_le_mul_left w (show L + 1 ≤ i by omega); rw [mul_add] at this; omega
      rw [testBit_lt_two_pow (lt_of_lt_of_le (h L (by omega)) (Nat.pow_le_pow_right (by omega) h2))]
      simp [show ¬ i < L + 1 by omega]

theorem testBit_lane (w x i : ℕ) {r : ℕ} (hr : r < w) :
    (lane w x i).testBit r = x.testBit (w * i + r) := by
  simp [lane, testBit_mod_two_pow, hr, testBit_shiftRight, Nat.add_comm]

theorem testBit_lane_ge (w x i : ℕ) {r : ℕ} (hr : w ≤ r) : (lane w x i).testBit r = false := by
  simp [lane, testBit_mod_two_pow, show ¬ r < w by omega]

/-- Lane `i` of a packed number. -/
theorem lane_lanePack {w L : ℕ} {f : ℕ → ℕ} (h : LanesLt w L f) (i : ℕ) :
    lane w (lanePack w L f) i = if i < L then f i else 0 := by
  apply eq_of_testBit_eq
  intro r
  by_cases hr : r < w
  · rw [testBit_lane _ _ _ hr, testBit_lanePack h i hr]
    split_ifs with hi <;> simp [hi]
  · rw [testBit_lane_ge _ _ _ (by omega)]
    split_ifs with hi
    · exact (testBit_lt_two_pow (lt_of_lt_of_le (h i hi)
        (Nat.pow_le_pow_right (by omega) (by omega)))).symm
    · simp

/-- Bits of a packed number, in terms of lanes (`w > 0`). -/
theorem testBit_lanePack' {w L : ℕ} (hw : 0 < w) {f : ℕ → ℕ} (h : LanesLt w L f) (k : ℕ) :
    (lanePack w L f).testBit k = (decide (k / w < L) && (f (k / w)).testBit (k % w)) := by
  conv_lhs => rw [← Nat.div_add_mod k w]
  exact testBit_lanePack h _ (Nat.mod_lt _ hw)

/-- Bitwise and acts lane by lane. -/
theorem lanePack_land {w L : ℕ} (hw : 0 < w) {f g : ℕ → ℕ} (hf : LanesLt w L f)
    (hg : LanesLt w L g) :
    lanePack w L f &&& lanePack w L g = lanePack w L (fun i => f i &&& g i) := by
  have hfg : LanesLt w L (fun i => f i &&& g i) := fun i hi =>
    lt_of_le_of_lt Nat.and_le_left (hf i hi)
  apply eq_of_testBit_eq
  intro k
  rw [testBit_and, testBit_lanePack' hw hf, testBit_lanePack' hw hg, testBit_lanePack' hw hfg,
    testBit_and]
  cases decide (k / w < L) <;> simp

/-- A left shift by `s` lanes. -/
theorem lanePack_shiftLeft (w L s : ℕ) (f : ℕ → ℕ) :
    lanePack w L f <<< (w * s) = lanePack w (s + L) (fun i => if s ≤ i then f (i - s) else 0) := by
  rw [shiftLeft_eq, lanePack, lanePack, sum_range_add, sum_mul]
  have h0 : ∑ x ∈ range s, (if s ≤ x then f (x - s) else 0) * 2 ^ (w * x) = 0 :=
    sum_eq_zero fun x hx => by simp [show ¬ s ≤ x by have := mem_range.mp hx; omega]
  rw [h0, zero_add]
  refine sum_congr rfl fun i _ => ?_
  simp only [show s ≤ s + i by omega, ↓reduceIte, show s + i - s = i by omega]
  rw [mul_assoc, ← Nat.pow_add]; ring_nf

/-- Lanes from `L` on that vanish can be dropped. -/
theorem lanePack_of_zero {w L M : ℕ} {f : ℕ → ℕ} (hLM : L ≤ M) (h : ∀ i, L ≤ i → i < M → f i = 0) :
    lanePack w M f = lanePack w L f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hLM
  rw [lanePack, lanePack, sum_range_add]
  have : ∑ x ∈ range d, f (L + x) * 2 ^ (w * (L + x)) = 0 :=
    sum_eq_zero fun x hx => by rw [h (L + x) (by omega) (by have := mem_range.mp hx; omega)]; simp
  rw [this, add_zero]

/-- A right shift by `s ≤ L` lanes. -/
theorem lanePack_shiftRight {w L s : ℕ} {f : ℕ → ℕ} (h : LanesLt w L f) (hs : s ≤ L) :
    lanePack w L f >>> (w * s) = lanePack w (L - s) (fun i => f (s + i)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  have hsplit : lanePack w (s + d) f =
      lanePack w s f + 2 ^ (w * s) * lanePack w d (fun i => f (s + i)) := by
    rw [lanePack, lanePack, lanePack, sum_range_add, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [mul_add, Nat.pow_add]; ring
  have hlow : lanePack w s f < 2 ^ (w * s) := lanePack_lt fun i hi => h i (by omega)
  rw [hsplit, shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hlow, zero_add, Nat.add_sub_cancel_left]

/-- Lanewise floor division by `2 ^ q`: a right shift by `q` bits, then a mask of the low `w − q`
bits of every lane. -/
theorem lanePack_shiftRight_land {w L q : ℕ} (hq : q ≤ w) (hw : 0 < w) {f : ℕ → ℕ}
    (h : LanesLt w L f) :
    (lanePack w L f >>> q) &&& lanePack w L (fun _ => 2 ^ (w - q) - 1) =
      lanePack w L (fun i => f i / 2 ^ q) := by
  have hm : LanesLt w L (fun _ => 2 ^ (w - q) - 1) := fun i _ => by
    change 2 ^ (w - q) - 1 < 2 ^ w
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.sub_le w q)
    have := Nat.two_pow_pos (w - q); omega
  have hd : LanesLt w L (fun i => f i / 2 ^ q) := fun i hi =>
    lt_of_le_of_lt (Nat.div_le_self _ _) (h i hi)
  apply eq_of_testBit_eq
  intro k
  rw [testBit_and, testBit_shiftRight, testBit_lanePack' hw hm, testBit_lanePack' hw hd]
  set i := k / w
  set r := k % w
  have hk : k = w * i + r := (Nat.div_add_mod k w).symm
  have hr : r < w := Nat.mod_lt _ hw
  rw [testBit_div_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases hrq : r < w - q
  · have : q + k = w * i + (r + q) := by omega
    rw [this, testBit_lanePack h i (by omega)]
    by_cases hi : i < L <;> simp [hi, hrq, Nat.add_comm r q]
  · by_cases hi : i < L
    · have hz : (f i).testBit (r + q) = false := by
        rw [← testBit_div_two_pow]
        apply testBit_lt_two_pow
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q), ← Nat.pow_add]
        exact lt_of_lt_of_le (h i hi) (Nat.pow_le_pow_right (by norm_num) (by omega))
      simp [hrq, hz, hi]
    · simp [hi]

/-- Lane counts add: the first `L` lanes, then `M` more shifted up by `L` lanes. -/
theorem lanePack_add_len (w L M : ℕ) (f : ℕ → ℕ) :
    lanePack w (L + M) f = lanePack w L f + 2 ^ (w * L) * lanePack w M (fun i => f (L + i)) := by
  rw [lanePack, lanePack, lanePack, sum_range_add, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_add, Nat.pow_add]; ring

/-- Lanes of width `w * m`, each packed from `m` lanes of width `w`, are lanes of width `w`. -/
theorem lanePack_regroup (w m : ℕ) (hm : 0 < m) (g : ℕ → ℕ → ℕ) :
    ∀ c, lanePack (w * m) c (fun k => lanePack w m (g k)) =
      lanePack w (m * c) (fun i => g (i / m) (i % m))
  | 0 => by simp [lanePack]
  | c + 1 => by
    rw [lanePack_succ, lanePack_regroup w m hm g c, Nat.mul_succ, lanePack_add_len, Nat.add_comm]
    congr 1
    rw [show w * m * c = w * (m * c) by ring]
    congr 1
    refine lanePack_congr fun i hi => ?_
    rw [show m * c + i = i + m * c by ring, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hi,
      zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

/-- `x · (2^(p c) − 1)/(2^p − 1)`: `c` copies of `x`, every `p` bits. -/
def rep (x p c : ℕ) : ℕ := x * ((2 ^ (p * c) - 1) / (2 ^ p - 1))

theorem rep_eq (x : ℕ) {p : ℕ} (hp : 0 < p) (c : ℕ) : rep x p c = lanePack p c (fun _ => x) := by
  have h2 : 2 ≤ 2 ^ p := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  rw [rep, Nat.pow_mul, ← Nat.geomSum_eq h2 c, lanePack, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.pow_mul]

/-- A bitwise and with a lane mask that is all ones or zero, lane by lane. -/
theorem lanePack_land_mask {w L : ℕ} (hw : 0 < w) {f : ℕ → ℕ} (hf : LanesLt w L f) (P : ℕ → Prop)
    [DecidablePred P] :
    lanePack w L f &&& lanePack w L (fun i => if P i then 2 ^ w - 1 else 0) =
      lanePack w L (fun i => if P i then f i else 0) := by
  rw [lanePack_land hw hf (fun i _ => by split_ifs <;> simp)]
  refine lanePack_congr fun i hi => ?_
  split_ifs
  · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hf i hi)]
  · simp

/-- **Lanewise comparison.** If every lane of `f` is below `2^(w−1)` and of `g` at most `2^(w−1)`,
and bit `w − 1` of every lane of `F + H − G` is set (`H` = `2^(w−1)` in every lane), then
`g ≤ f` lane by lane. -/
theorem le_of_lanes_check {w L : ℕ} (hw : 0 < w) {f g : ℕ → ℕ}
    (hf : LanesLt (w - 1) L f) (hg : ∀ i < L, g i ≤ 2 ^ (w - 1))
    (h : (lanePack w L f + lanePack w L (fun _ => 2 ^ (w - 1)) - lanePack w L g) &&&
      lanePack w L (fun _ => 2 ^ (w - 1)) = lanePack w L (fun _ => 2 ^ (w - 1))) :
    ∀ i < L, g i ≤ f i := by
  have hpow : 2 ^ (w - 1) + 2 ^ (w - 1) = 2 ^ w := by
    rw [← Nat.two_mul, ← Nat.pow_succ']; congr 1; omega
  have hH : LanesLt w L (fun _ => 2 ^ (w - 1)) := fun i _ => by
    change 2 ^ (w - 1) < 2 ^ w; have := Nat.two_pow_pos (w - 1); omega
  rw [lanePack_add, lanePack_sub (fun i hi => by have := hg i hi; simp; omega)] at h
  have hv : LanesLt w L (fun i => f i + 2 ^ (w - 1) - g i) := fun i hi => by
    have := hf i hi; change f i + 2 ^ (w - 1) - g i < 2 ^ w; omega
  rw [lanePack_land hw hv hH] at h
  intro i hi
  have hl := congrArg (fun x => lane w x i) h
  simp only [lane_lanePack (fun j hj => lt_of_le_of_lt Nat.and_le_right (hH j hj)),
    lane_lanePack hH, hi, ↓reduceIte] at hl
  have hb : (f i + 2 ^ (w - 1) - g i).testBit (w - 1) = true := by
    have := congrArg (fun x => x.testBit (w - 1)) hl
    simpa [testBit_and, Nat.testBit_two_pow_self] using this
  have hP0 : 2 ^ (w - 1) ≤ f i + 2 ^ (w - 1) - g i := Nat.ge_two_pow_of_testBit hb
  have hgi := hg i hi
  have hP := Nat.two_pow_pos (w - 1)
  clear hl hb h hv hH hpow hg
  generalize 2 ^ (w - 1) = P at *
  omega

/-- Lane `ℓ < m` of lane `x` of width `w m` is lane `ℓ + m x` of width `w`. -/
theorem lane_lane {w m : ℕ} (y x ℓ : ℕ) (hℓ : ℓ < m) :
    lane w (lane (w * m) y x) ℓ = lane w y (ℓ + m * x) := by
  apply eq_of_testBit_eq
  intro r
  by_cases hr : r < w
  · have h1 : w * ℓ + r < w * m :=
      calc w * ℓ + r < w * ℓ + w := by omega
        _ = w * (ℓ + 1) := by ring
        _ ≤ w * m := Nat.mul_le_mul_left _ hℓ
    rw [testBit_lane _ _ _ hr, testBit_lane _ _ _ hr, testBit_lane _ _ _ h1]
    congr 1
    ring
  · rw [testBit_lane_ge _ _ _ (by omega), testBit_lane_ge _ _ _ (by omega)]

end Nat
