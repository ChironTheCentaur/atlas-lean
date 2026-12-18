/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.MvPolynomial.PackedBernsteinSound
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.Bitwise

/-!
# The decode contract of the packed Bernstein engine

`PackedBernsteinSound` proves `PackedBernstein.check` sound given `Spec c Ok`, the contract that
the packed operations decode to rounded de Casteljau steps and to the leaf inequalities. This
module proves that contract, `Cfg.Good.spec : Spec c c.Ok`, for every layout meeting the decidable
condition `Cfg.Good` (offset `O = 2 ^ B`, nonempty axes, `B + nᵢ + 2 ≤ W`), with the invariant
`Cfg.Ok` (the number has `N` fields, each at most `2 ^ (B + 1)`), and combines both into
`check_sound_of_good`.

The proof reads a natural number through its fields `fld w x i` of width `w`. Sums of packed
numbers whose fields do not overflow add field by field (`fld_add`, `fld_sum`); shifts move fields
(`fld_shiftRight`, `fld_shiftLeft`); a shift by `k < w` followed by the mask keeps
`⌊field / 2 ^ k⌋` (`fld_shiftRight_small`); the `j`-th packed pairwise sum holds the integer de
Casteljau sums `dcs` (`fld_step_iterate`), and `dcs` is `2 ^ j` times `deCasteljau (1 / 2)`
(`dcs_cast`). The leaf tests read the guard bit of each field (`land_two_pow`).
`Cfg.okB` decides `Cfg.Ok` for given root data.
-/

@[expose] public section

namespace PackedBernstein

open Finset

/-! ### Fields of a natural number -/

/-- Field `i` of width `w` of `x`. -/
def fld (w x i : ℕ) : ℕ := x / 2 ^ (w * i) % 2 ^ w

/-- The number whose fields of width `w` are `f 0, …, f (n - 1)`. -/
def pk (w : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, f i * 2 ^ (w * i)

theorem testBit_fld (w x i r : ℕ) :
    (fld w x i).testBit r = (decide (r < w) && x.testBit (w * i + r)) := by
  simp [fld, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm r]

theorem fld_lt {w : ℕ} (x i : ℕ) : fld w x i < 2 ^ w := Nat.mod_lt _ (by positivity)

theorem eq_of_fld {w x y : ℕ} (hw : 0 < w) (h : ∀ i, fld w x i = fld w y i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro b
  have := congrArg (fun v => Nat.testBit v (b % w)) (h (b / w))
  simp only [testBit_fld, Nat.mod_lt _ hw, decide_true, Bool.true_and] at this
  rwa [Nat.div_add_mod] at this

theorem fld_shiftRight (w x s i : ℕ) : fld w (x >>> (w * s)) i = fld w x (i + s) := by
  simp only [fld, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
  rw [show w * s + w * i = w * (i + s) by ring]

theorem fld_land (w x y i : ℕ) : fld w (x &&& y) i = fld w x i &&& fld w y i := by
  apply Nat.eq_of_testBit_eq
  intro r
  simp only [testBit_fld, Nat.testBit_land]
  cases decide (r < w) <;> simp

theorem fld_shiftRight_small {w k : ℕ} (hk : k ≤ w) (x i : ℕ) :
    fld w (x >>> k) i &&& (2 ^ (w - k) - 1) = fld w x i / 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro r
  simp only [Nat.testBit_land, testBit_fld, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases h : r + k < w
  · simp [show r < w by omega, show r < w - k by omega, h,
      show k + (w * i + r) = w * i + (r + k) by ring]
  · simp [show ¬ r < w - k by omega, h]

theorem fld_add_pow {w a : ℕ} (ha : a < 2 ^ w) (P i : ℕ) :
    fld w (a + 2 ^ w * P) (i + 1) = fld w P i := by
  have : (a + 2 ^ w * P) / 2 ^ w = P := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha, zero_add]
  simp only [fld, show w * (i + 1) = w + w * i by ring, pow_add, ← Nat.div_div_eq_div_mul, this]

theorem fld_add_pow_zero {w a : ℕ} (ha : a < 2 ^ w) (P : ℕ) : fld w (a + 2 ^ w * P) 0 = a := by
  simp [fld, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem pk_succ' (w : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    pk w f (n + 1) = f 0 + 2 ^ w * pk w (fun i => f (i + 1)) n := by
  simp only [pk, sum_range_succ', mul_sum, mul_zero, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem pk_lt {w : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 2 ^ w) : pk w f n < 2 ^ (w * n) := by
  induction n generalizing f with
  | zero => simp [pk]
  | succ n ih =>
    rw [pk_succ']
    have h1 := ih (f := fun i => f (i + 1)) fun i hi => hf (i + 1) (by omega)
    have h2 : f 0 + 1 ≤ 2 ^ w := hf 0 (by omega)
    calc f 0 + 2 ^ w * pk w (fun i => f (i + 1)) n
        < 2 ^ w + 2 ^ w * pk w (fun i => f (i + 1)) n := by omega
      _ = 2 ^ w * (pk w (fun i => f (i + 1)) n + 1) := by ring
      _ ≤ 2 ^ w * 2 ^ (w * n) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (w * (n + 1)) := by ring

theorem fld_pk {w : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 2 ^ w) (i : ℕ) :
    fld w (pk w f n) i = if i < n then f i else 0 := by
  induction n generalizing f i with
  | zero => simp [pk, fld]
  | succ n ih =>
    rw [pk_succ']
    rcases i with _ | i
    · simp [fld_add_pow_zero (hf 0 (by omega))]
    · rw [fld_add_pow (hf 0 (by omega)), ih fun j hj => hf (j + 1) (by omega)]
      simp

theorem fld_eq_zero {w x n : ℕ} (hx : x < 2 ^ (w * n)) {i : ℕ} (hi : n ≤ i) : fld w x i = 0 := by
  have : x / 2 ^ (w * i) = 0 :=
    Nat.div_eq_of_lt (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hi)))
  simp [fld, this]

theorem eq_pk {w x n : ℕ} (hw : 0 < w) (hx : x < 2 ^ (w * n)) : x = pk w (fld w x) n := by
  refine eq_of_fld hw fun i => ?_
  rw [fld_pk (fun i _ => fld_lt x i)]
  split_ifs with h
  · rfl
  · exact fld_eq_zero hx (by omega)

theorem lt_of_fld {w x n : ℕ} (hw : 0 < w) (h : ∀ i, n ≤ i → fld w x i = 0) :
    x < 2 ^ (w * n) := by
  apply Nat.lt_pow_two_of_testBit
  intro b hb
  have := congrArg (fun v => Nat.testBit v (b % w)) (h (b / w) ((Nat.le_div_iff_mul_le hw).2
    (by rw [mul_comm]; exact hb)))
  simp only [testBit_fld, Nat.mod_lt _ hw, decide_true, Bool.true_and, Nat.div_add_mod,
    Nat.zero_testBit] at this
  exact this

theorem pk_add (w : ℕ) (f g : ℕ → ℕ) (n : ℕ) :
    pk w f n + pk w g n = pk w (fun i => f i + g i) n := by
  simp only [pk, ← sum_add_distrib, add_mul]

theorem mul_pk (w v : ℕ) (f : ℕ → ℕ) (n : ℕ) : v * pk w f n = pk w (fun i => v * f i) n := by
  simp only [pk, mul_sum, mul_assoc]

theorem rep_eq_pk {w : ℕ} (hw : 0 < w) (n : ℕ) : rep n w = pk w (fun _ => 1) n := by
  have h2 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  simp only [rep, pk, one_mul, pow_mul, Nat.geomSum_eq h2]

/-- Adding two packed numbers without carries between fields. -/
theorem fld_add {w x y n : ℕ} (hw : 0 < w) (hx : x < 2 ^ (w * n)) (hy : y < 2 ^ (w * n))
    (h : ∀ i < n, fld w x i + fld w y i < 2 ^ w) :
    (∀ i, fld w (x + y) i = fld w x i + fld w y i) ∧ x + y < 2 ^ (w * n) := by
  have e : x + y = pk w (fun i => fld w x i + fld w y i) n := by
    rw [← pk_add, ← eq_pk hw hx, ← eq_pk hw hy]
  refine ⟨fun i => ?_, by rw [e]; exact pk_lt h⟩
  rw [e, fld_pk h]
  split_ifs with hi
  · rfl
  · rw [fld_eq_zero hx (by omega), fld_eq_zero hy (by omega)]

theorem fld_shiftLeft (w x s i : ℕ) :
    fld w (x <<< (w * s)) i = if s ≤ i then fld w x (i - s) else 0 := by
  apply Nat.eq_of_testBit_eq
  intro r
  simp only [testBit_fld, Nat.testBit_shiftLeft]
  split_ifs with h
  · simp only [testBit_fld]
    by_cases hr : r < w
    · simp only [hr, decide_true, Bool.true_and]
      have hi : w * i = w * (i - s) + w * s := by rw [← mul_add, Nat.sub_add_cancel h]
      rw [show w * i + r - w * s = w * (i - s) + r by omega]
      simp [show w * s ≤ w * i + r from (Nat.mul_le_mul_left _ h).trans (Nat.le_add_right _ _)]
    · simp [hr]
  · simp only [Nat.zero_testBit]
    by_cases hr : r < w
    · have : w * i + r < w * s := by
        calc w * i + r < w * (i + 1) := by rw [mul_add, mul_one]; omega
          _ ≤ w * s := Nat.mul_le_mul_left _ (by omega)
      simp [hr, show ¬ w * i + r ≥ w * s by omega]
    · simp [hr]

/-- Fields of width `w` read through fields of width `w * L`. -/
theorem fld_coarse {w L : ℕ} (hL : 0 < L) (x i : ℕ) :
    fld w x i = fld w (fld (w * L) x (i / L)) (i % L) := by
  apply Nat.eq_of_testBit_eq
  intro r
  simp only [testBit_fld]
  by_cases hr : r < w
  · have h1 : w * (i % L) + r < w * L := by
      calc w * (i % L) + r < w * (i % L + 1) := by rw [mul_add, mul_one]; omega
        _ ≤ w * L := Nat.mul_le_mul_left _ (Nat.mod_lt _ hL)
    have h2 : w * L * (i / L) + (w * (i % L) + r) = w * i + r := by
      conv_rhs => rw [← Nat.div_add_mod i L]
      ring
    simp [hr, h1, h2]
  · simp [hr]

theorem shiftRight_lt {w x n : ℕ} (hx : x < 2 ^ (w * n)) (s : ℕ) : x >>> s < 2 ^ (w * n) :=
  lt_of_le_of_lt (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _) hx

/-! ### Sums of shifted copies -/

/-- The integer de Casteljau sums: `dcs g j = 2 ^ j` times the depth-`j` value at `1 / 2`. -/
def dcs (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => g 0
  | j + 1 => dcs g j + dcs (fun m => g (m + 1)) j

theorem dcs_add (g h : ℕ → ℕ) (j : ℕ) :
    dcs (fun m => g m + h m) j = dcs g j + dcs h j := by
  induction j generalizing g h with
  | zero => rfl
  | succ j ih => simp only [dcs, ih]; ring

theorem dcs_le {g : ℕ → ℕ} {M : ℕ} (hg : ∀ m, g m ≤ M) (j : ℕ) : dcs g j ≤ 2 ^ j * M := by
  induction j generalizing g with
  | zero => simpa [dcs] using hg 0
  | succ j ih =>
    simp only [dcs, pow_succ]
    have := ih hg
    have := ih (g := fun m => g (m + 1)) fun m => hg _
    nlinarith

theorem dcs_cast (g : ℕ → ℕ) (j : ℕ) :
    (dcs g j : ℝ) = 2 ^ j * bernsteinPolynomial.deCasteljau (1 / 2) (fun m => (g m : ℝ)) j := by
  induction j generalizing g with
  | zero => simp [dcs, bernsteinPolynomial.deCasteljau]
  | succ j ih =>
    simp only [dcs, bernsteinPolynomial.deCasteljau, Nat.cast_add, ih, pow_succ]
    ring

theorem dcs_congr : ∀ (g g' : ℕ → ℕ) (n : ℕ), (∀ l ≤ n, g l = g' l) → dcs g n = dcs g' n := by
  intro g g' n
  induction n generalizing g g' with
  | zero => intro hg; exact hg 0 le_rfl
  | succ n ih =>
    intro hg
    simp only [dcs]
    rw [ih g g' fun l hl => hg l (by omega), ih _ _ fun l hl => hg (l + 1) (by omega)]

/-- One packed pairwise-sum step. -/
def step (s x : ℕ) : ℕ := x + (x >>> s)

theorem fld_step_iterate {w n st : ℕ} (hw : 0 < w) :
    ∀ (j x M : ℕ), x < 2 ^ (w * n) → (∀ i, fld w x i ≤ M) → 2 ^ j * M < 2 ^ w →
      (step (w * st))^[j] x < 2 ^ (w * n) ∧
      ∀ i, fld w ((step (w * st))^[j] x) i = dcs (fun m => fld w x (i + st * m)) j
  | 0, x, M, hx, _, _ => ⟨hx, fun i => by simp [dcs]⟩
  | j + 1, x, M, hx, hM, hj => by
    have hM2 : 2 * M < 2 ^ w := by
      have : 2 * M ≤ 2 ^ (j + 1) * M := Nat.mul_le_mul_right _ (by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    obtain ⟨hf, hlt⟩ := fld_add (n := n) hw hx (shiftRight_lt hx _) fun i _ => by
      rw [fld_shiftRight]; linarith [hM i, hM (i + st)]
    have hf' : ∀ i, fld w (step (w * st) x) i = fld w x i + fld w x (i + st) := fun i => by
      rw [step, hf, fld_shiftRight]
    obtain ⟨h1, h2⟩ := fld_step_iterate hw j (step (w * st) x) (2 * M) hlt
      (fun i => by rw [hf']; linarith [hM i, hM (i + st)])
      (by rw [pow_succ] at hj; linarith)
    refine ⟨by rw [Function.iterate_succ_apply]; exact h1, fun i => ?_⟩
    rw [Function.iterate_succ_apply, h2]
    simp only [hf']
    rw [dcs_add]
    simp only [dcs]
    congr 2
    funext m
    rw [show i + st * m + st = i + st * (m + 1) by ring]

theorem getD_sums (s : ℕ) : ∀ (d x j : ℕ), j ≤ d → (sums s x d).getD j 0 = (step s)^[j] x
  | 0, x, j, hj => by obtain rfl : j = 0 := by omega
                      rfl
  | d + 1, x, 0, _ => rfl
  | d + 1, x, j + 1, hj => by
    rw [sums, List.getD_cons_succ, getD_sums s d _ j (by omega), Function.iterate_succ_apply]
    rfl

theorem foldl_range_add (g : ℕ → ℕ) (n : ℕ) :
    (List.range n).foldl (fun acc j => acc + g j) 0 = ∑ j ∈ range n, g j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, sum_range_succ]; rfl

/-- Fields of a finite sum without carries. -/
theorem fld_sum {w n : ℕ} (hw : 0 < w) (g : ℕ → ℕ) :
    ∀ (m : ℕ), (∀ j < m, g j < 2 ^ (w * n)) →
      (∀ i < n, ∑ j ∈ range m, fld w (g j) i < 2 ^ w) →
      (∀ i, fld w (∑ j ∈ range m, g j) i = ∑ j ∈ range m, fld w (g j) i) ∧
        ∑ j ∈ range m, g j < 2 ^ (w * n)
  | 0, _, _ => ⟨fun i => by simp [fld], by simp⟩
  | m + 1, hg, hs => by
    obtain ⟨h1, h2⟩ := fld_sum hw g m (fun j hj => hg j (by omega)) fun i hi =>
      lt_of_le_of_lt (by rw [sum_range_succ]; omega) (hs i hi)
    obtain ⟨h3, h4⟩ := fld_add hw h2 (hg m (by omega)) fun i hi => by
      rw [h1]; simpa [sum_range_succ] using hs i hi
    exact ⟨fun i => by rw [sum_range_succ, h3, h1, sum_range_succ],
      by rw [sum_range_succ]; exact h4⟩

/-! ### Positions along an axis -/

theorem decomp (n st i : ℕ) : i = st * (n * (i / st / n) + i / st % n) + i % st := by
  conv_lhs => rw [← Nat.div_add_mod i st, ← Nat.div_add_mod (i / st) n]

theorem div_mod_of_eq {n st v p t : ℕ} (hst : 0 < st) (hp : p < n) (ht : t < st) :
    (st * (n * v + p) + t) / st % n = p ∧ (st * (n * v + p) + t) / st / n = v := by
  have hn : 0 < n := by omega
  rw [Nat.mul_add_div hst, Nat.div_eq_of_lt ht, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hp,
    Nat.mul_add_div hn, Nat.div_eq_of_lt hp, add_zero]
  exact ⟨rfl, rfl⟩

/-- A field at position `0`, moved up by `j` positions, lands at position `j`. -/
theorem shift_pos {n st o i j : ℕ} (hst : 0 < st) (hj : j < n) (hji : st * j ≤ i)
    (hi : i - st * j < o * (n * st)) (h0 : (i - st * j) / st % n = 0) :
    i < o * (n * st) ∧ i / st % n = j := by
  have e := decomp n st (i - st * j)
  rw [h0] at e
  set v := (i - st * j) / st / n
  set t := (i - st * j) % st
  have ht : t < st := Nat.mod_lt _ hst
  have hie : i = st * (n * v + j) + t := by
    have : i = (i - st * j) + st * j := by omega
    rw [this, e]; ring
  refine ⟨?_, by rw [hie]; exact (div_mod_of_eq hst hj ht).1⟩
  have hv : v < o := by
    by_contra hv
    have : st * (n * o) ≤ st * (n * v) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    have : st * (n * v + 0) + t < o * (n * st) := by rw [← e]; exact hi
    nlinarith
  calc i = st * (n * v + j) + t := hie
    _ < st * (n * v + j) + st := by omega
    _ = st * (n * v + j + 1) := by ring
    _ ≤ st * (n * v + n) := Nat.mul_le_mul_left _ (by omega)
    _ = st * (n * (v + 1)) := by ring
    _ ≤ st * (n * o) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv)
    _ = o * (n * st) := by ring

/-- A field at position `p`, moved down by `p` positions, lands at position `0`. -/
theorem unshift_pos {n st o i : ℕ} (hst : 0 < st) (hn : 0 < n) (hi : i < o * (n * st)) :
    st * (i / st % n) ≤ i ∧ i - st * (i / st % n) < o * (n * st) ∧
      (i - st * (i / st % n)) / st % n = 0 := by
  have e := decomp n st i
  set v := i / st / n
  set p := i / st % n
  set t := i % st
  have ht : t < st := Nat.mod_lt _ hst
  have he : i - st * p = st * (n * v + 0) + t := by
    have : i = st * (n * v + 0) + t + st * p := by rw [e]; ring
    omega
  refine ⟨?_, by omega, by rw [he]; exact (div_mod_of_eq hst hn ht).1⟩
  have : st * p ≤ st * (n * v + p) := Nat.mul_le_mul_left _ (by omega)
  omega

/-! ### The layout -/

namespace Cfg

variable (c : Cfg)

/-- The position along axis `a` of field `i`. -/
def pos (a i : ℕ) : ℕ := i / c.stride a % c.size a

/-- The layout conditions under which the engine is sound. -/
def Good : Prop :=
  0 < c.n0 ∧ 0 < c.n1 ∧ 0 < c.n2 ∧ c.O = 2 ^ c.B ∧
    c.B + c.n0 + 2 ≤ c.W ∧ c.B + c.n1 + 2 ≤ c.W ∧ c.B + c.n2 + 2 ≤ c.W

instance : Decidable c.Good := by unfold Good; infer_instance

/-- The invariant of packed numbers: `N` fields, each at most `2 ^ (B + 1)`. -/
def Ok (x : ℕ) : Prop := x < 2 ^ (c.W * c.N) ∧ ∀ i, fld c.W x i ≤ 2 ^ (c.B + 1)

variable {c}

theorem Good.size_pos (h : c.Good) (a : ℕ) : 0 < c.size a := by
  obtain ⟨h0, h1, h2, -⟩ := h
  unfold size; split_ifs <;> assumption

theorem Good.stride_pos (h : c.Good) (a : ℕ) : 0 < c.stride a := by
  obtain ⟨h0, h1, h2, -⟩ := h
  unfold stride; split_ifs <;> positivity

theorem Good.W_size (h : c.Good) (a : ℕ) : c.B + c.size a + 2 ≤ c.W := by
  obtain ⟨-, -, -, -, h0, h1, h2⟩ := h
  unfold size; split_ifs <;> assumption

theorem Good.W_pos (h : c.Good) : 0 < c.W := by have := h.W_size 0; omega

theorem N_eq (a : ℕ) : c.N = c.N / (c.size a * c.stride a) * (c.size a * c.stride a) := by
  refine (Nat.div_mul_cancel ?_).symm
  unfold N size stride
  split_ifs
  · exact ⟨1, by ring⟩
  · exact ⟨c.n0, by ring⟩
  · exact ⟨c.n0 * c.n1, by ring⟩

theorem size_ax (a : ℕ) : c.size a = c.deg (ax a) + 1 ∨ c.size a = 0 := by
  unfold size deg ax
  split_ifs <;> simp <;> omega

theorem Good.size_ax (h : c.Good) (a : ℕ) : c.size a = c.deg (ax a) + 1 := by
  have := h.size_pos a
  rcases Cfg.size_ax (c := c) a with h' | h' <;> omega

theorem Good.idx_lt (h : c.Good) {k : Fin 3 → ℕ} (hk : c.Valid k) : c.idx k < c.N := by
  obtain ⟨h0, h1, h2, -⟩ := h
  have k0 : k 0 + 1 ≤ c.n0 := by have := hk 0; simp [deg] at this; omega
  have k1 : k 1 + 1 ≤ c.n1 := by have := hk 1; simp [deg] at this; omega
  have k2 : k 2 + 1 ≤ c.n2 := by have := hk 2; simp [deg] at this; omega
  unfold idx N
  calc (k 0 * c.n1 + k 1) * c.n2 + k 2 < (k 0 * c.n1 + k 1) * c.n2 + c.n2 := by omega
    _ = (k 0 * c.n1 + (k 1 + 1)) * c.n2 := by ring
    _ ≤ (k 0 * c.n1 + c.n1) * c.n2 := Nat.mul_le_mul_right _ (by omega)
    _ = (k 0 + 1) * c.n1 * c.n2 := by ring
    _ ≤ c.n0 * c.n1 * c.n2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ k0)

theorem Good.pos_idx (h : c.Good) {k : Fin 3 → ℕ} (hk : c.Valid k) (a : ℕ) :
    c.pos a (c.idx k) = k (ax a) := by
  have k0 : k 0 < c.n0 := by have := hk 0; have := h.1; simp [deg] at *; omega
  have k1 : k 1 < c.n1 := by have := hk 1; have := h.2.1; simp [deg] at *; omega
  have k2 : k 2 < c.n2 := by have := hk 2; have := h.2.2.1; simp [deg] at *; omega
  have hn1 : 0 < c.n1 := h.2.1
  have hn2 : 0 < c.n2 := h.2.2.1
  unfold pos idx stride size ax
  split_ifs with ha hb
  · have : (k 0 * c.n1 + k 1) * c.n2 + k 2 = c.n1 * c.n2 * (k 0) + (k 1 * c.n2 + k 2) := by ring
    have hr : k 1 * c.n2 + k 2 < c.n1 * c.n2 := by
      calc k 1 * c.n2 + k 2 < k 1 * c.n2 + c.n2 := by omega
        _ = (k 1 + 1) * c.n2 := by ring
        _ ≤ c.n1 * c.n2 := Nat.mul_le_mul_right _ k1
    rw [this, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr, add_zero, Nat.mod_eq_of_lt k0]
  · rw [show (k 0 * c.n1 + k 1) * c.n2 + k 2 = c.n2 * (c.n1 * k 0 + k 1) + k 2 by ring,
      Nat.mul_add_div hn2, Nat.div_eq_of_lt k2, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt k1]
  · rw [Nat.div_one, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k2]

theorem idx_update (k : Fin 3 → ℕ) (a m : ℕ) :
    c.idx (Function.update k (ax a) m) + c.stride a * k (ax a) = c.idx k + c.stride a * m := by
  unfold idx stride ax
  split_ifs <;> simp [Function.update] <;> ring

theorem div_eq_iff_mul {t st j : ℕ} (hst : 0 < st) : t / st = j ↔ st * j ≤ t ∧ t < st * j + st := by
  constructor
  · rintro rfl
    have e1 := Nat.div_add_mod t st
    have e2 := Nat.mod_lt t hst
    omega
  · rintro ⟨h1, h2⟩
    exact Nat.div_eq_of_lt_le (by rw [mul_comm]; exact h1)
      (by rw [add_mul, one_mul, mul_comm]; exact h2)

theorem Good.fld_mask (h : c.Good) {a j k : ℕ} (hj : j < c.size a) (i : ℕ) :
    fld c.W (c.mask a j k) i = if i < c.N ∧ c.pos a i = j then 2 ^ (c.W - k) - 1 else 0 := by
  have hn := h.size_pos a
  have hst := h.stride_pos a
  have hw := h.W_pos
  have hN := N_eq (c := c) a
  set n := c.size a
  set st := c.stride a
  set o := c.N / (n * st)
  set v := 2 ^ (c.W - k) - 1
  have hv : v < 2 ^ c.W := lt_of_lt_of_le (Nat.sub_lt (by positivity) one_pos)
    (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  set Y := (rep st c.W * v) <<< (c.W * st * j)
  have hY0 : rep st c.W * v = pk c.W (fun _ => v) st := by
    rw [rep_eq_pk hw, mul_comm, mul_pk, mul_one]
  have hYf : ∀ t, fld c.W Y t = if st * j ≤ t ∧ t < st * j + st then v else 0 := by
    intro t
    simp only [Y]
    rw [show c.W * st * j = c.W * (st * j) by ring, hY0, fld_shiftLeft, fld_pk (fun _ _ => hv)]
    split_ifs <;> first | rfl | (exfalso; omega)
  have hjn : st * j + st ≤ n * st := by nlinarith
  have hYlt : Y < 2 ^ (c.W * (n * st)) := lt_of_fld hw fun t ht => by
    rw [hYf]; split_ifs with h'
    · exfalso; omega
    · rfl
  have hm : c.mask a j k = pk (c.W * (n * st)) (fun _ => Y) o := by
    change rep o (c.W * n * st) * Y = _
    rw [mul_assoc c.W, rep_eq_pk (by positivity), mul_comm, mul_pk, mul_one]
  have hL : 0 < n * st := by positivity
  rw [fld_coarse hL, hm, fld_pk (fun _ _ => hYlt)]
  have hc1 : i / (n * st) < o ↔ i < c.N := by
    rw [Nat.div_lt_iff_lt_mul hL]; conv_rhs => rw [hN]
  have hc2 : (st * j ≤ i % (n * st) ∧ i % (n * st) < st * j + st) ↔ c.pos a i = j := by
    rw [← div_eq_iff_mul hst, mul_comm n st, Nat.mod_mul_right_div_self]; rfl
  by_cases h1 : i < c.N
  · have h1' : i / (n * st) < o := hc1.2 h1
    simp only [h1', ↓reduceIte]
    rw [hYf]
    by_cases h2 : c.pos a i = j
    · simp [h1, h2, hc2.2 h2]
    · have : ¬ (st * j ≤ i % (n * st) ∧ i % (n * st) < st * j + st) := fun h' => h2 (hc2.1 h')
      simp [this, h2]
  · have h1' : ¬ i / (n * st) < o := fun h' => h1 (hc1.1 h')
    simp [h1', h1, fld]

theorem Good.fld_R_mul (h : c.Good) {v : ℕ} (hv : v < 2 ^ c.W) :
    (∀ i, fld c.W (c.R * v) i = if i < c.N then v else 0) ∧ c.R * v < 2 ^ (c.W * c.N) := by
  have e : c.R * v = pk c.W (fun _ => v) c.N := by
    rw [R, rep_eq_pk h.W_pos, mul_comm, mul_pk, mul_one]
  rw [e]
  exact ⟨fld_pk fun _ _ => hv, pk_lt fun _ _ => hv⟩

theorem Good.fld_part (h : c.Good) {a j k : ℕ} (hj : j < c.size a) (hk : k ≤ c.W) (up : Bool)
    {q : ℕ} (hq : q < 2 ^ (c.W * c.N)) (hqb : ∀ i, fld c.W q i + (2 ^ k - 1) < 2 ^ c.W) :
    (∀ i, fld c.W (part c a j k up q) i =
      if i < c.N ∧ c.pos a i = j then (fld c.W q i + (if up then 2 ^ k - 1 else 0)) / 2 ^ k
      else 0) ∧ part c a j k up q < 2 ^ (c.W * c.N) := by
  have hw := h.W_pos
  have hkv : 2 ^ k - 1 < 2 ^ c.W := lt_of_le_of_lt (Nat.le_add_left _ _) (hqb 0)
  obtain ⟨hR, hRlt⟩ := h.fld_R_mul hkv
  set q' := if up then q + c.R * (2 ^ k - 1) else q with hq'
  have hq'f : ∀ i < c.N, fld c.W q' i = fld c.W q i + (if up then 2 ^ k - 1 else 0) := by
    intro i hi
    cases up
    · simp [q']
    · obtain ⟨h1, -⟩ := fld_add hw hq hRlt fun i hi => by
        simpa only [hR, hi, ↓reduceIte] using hqb i
      simp [q', h1, hR, hi]
  have hf : ∀ i, fld c.W (part c a j k up q) i =
      if i < c.N ∧ c.pos a i = j then (fld c.W q i + (if up then 2 ^ k - 1 else 0)) / 2 ^ k
      else 0 := by
    intro i
    simp only [part, ← hq', fld_land, h.fld_mask hj]
    by_cases hc : i < c.N ∧ c.pos a i = j
    · simp only [hc, and_self, ↓reduceIte]
      rw [fld_shiftRight_small hk, hq'f i hc.1]
    · simp only [hc, ↓reduceIte, Nat.and_zero]
  refine ⟨hf, lt_of_fld hw fun i hi => ?_⟩
  rw [hf]
  simp only [ite_eq_right_iff]
  intro h'
  omega

theorem div_le_of_le {D r m M : ℕ} (hD : D ≤ 2 ^ m * M) (hr : r ≤ 2 ^ m - 1) :
    (D + r) / 2 ^ m ≤ M := by
  have h1 := Nat.one_le_two_pow (n := m)
  have e : (M + 1) * 2 ^ m = 2 ^ m * M + 2 ^ m := by ring
  have : D + r < (M + 1) * 2 ^ m := by omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).2 this)

/-- One rounded part of a halving: the fields at position `p` of the `m`-th pairwise sum,
divided by `2 ^ m`. -/
theorem Good.fld_T (h : c.Good) {x : ℕ} (hx : c.Ok x) {a p m : ℕ} (up : Bool)
    (hp : p < c.size a) (hm : m < c.size a) :
    (∀ i, fld c.W (part c a p m up ((step (c.W * c.stride a))^[m] x)) i =
      if i < c.N ∧ c.pos a i = p then
        (dcs (fun l => fld c.W x (i + c.stride a * l)) m + (if up then 2 ^ m - 1 else 0)) / 2 ^ m
      else 0) ∧
    part c a p m up ((step (c.W * c.stride a))^[m] x) < 2 ^ (c.W * c.N) ∧
    ∀ i, fld c.W (part c a p m up ((step (c.W * c.stride a))^[m] x)) i ≤ 2 ^ (c.B + 1) := by
  have hw := h.W_pos
  have hWs := h.W_size a
  have hM : 2 ^ m * 2 ^ (c.B + 1) + 2 ^ m ≤ 2 ^ c.W := by
    have e1 : 2 ^ m ≤ 2 ^ (m + c.B + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e2 : 2 ^ (m + c.B + 1) * 2 ≤ 2 ^ c.W := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have e3 : 2 ^ m * 2 ^ (c.B + 1) = 2 ^ (m + c.B + 1) := by rw [← pow_add]; ring_nf
    omega
  have hpos : 0 < 2 ^ m := by positivity
  obtain ⟨hQ, hQf⟩ := fld_step_iterate (n := c.N) (st := c.stride a) hw m x (2 ^ (c.B + 1))
    hx.1 hx.2 (by omega)
  have hD : ∀ i, dcs (fun l => fld c.W x (i + c.stride a * l)) m ≤ 2 ^ m * 2 ^ (c.B + 1) :=
    fun i => dcs_le (fun l => hx.2 _) m
  obtain ⟨hTf, hTlt⟩ := h.fld_part hp (k := m) (by omega) up hQ fun i => by
    rw [hQf]; have := hD i; omega
  refine ⟨fun i => by rw [hTf, hQf], hTlt, fun i => ?_⟩
  rw [hTf, hQf]
  by_cases hc : i < c.N ∧ c.pos a i = p
  · simp only [hc, and_self, ↓reduceIte]
    exact div_le_of_le (hD i) (by cases up <;> simp)
  · simp only [hc, ↓reduceIte, Nat.zero_le]

/-- A sum of packed numbers of which, at each field, at most the term `P i` is nonzero. -/
theorem fld_sum_single {w N n K : ℕ} (hw : 0 < w) (hK : K < 2 ^ w) (g V P : ℕ → ℕ)
    (hP : ∀ i, P i < n) (hV : ∀ i < N, V i ≤ K)
    (hg : ∀ j < n, ∀ i, fld w (g j) i = if j = P i ∧ i < N then V i else 0) :
    (∀ i, fld w (∑ j ∈ range n, g j) i = if i < N then V i else 0) ∧
      ∑ j ∈ range n, g j < 2 ^ (w * N) := by
  have hs : ∀ i, ∑ j ∈ range n, fld w (g j) i = if i < N then V i else 0 := fun i => by
    rw [sum_congr rfl fun j hj => hg j (mem_range.1 hj) i]
    simp only [ite_and]
    rw [sum_ite_eq' (range n) (P i)]
    simp only [mem_range, hP i, ↓reduceIte]
  have hglt : ∀ j < n, g j < 2 ^ (w * N) := fun j hj => lt_of_fld hw fun i hi => by
    rw [hg j hj]; simp only [ite_eq_right_iff, and_imp]; intro _ h'; omega
  obtain ⟨h1, h2⟩ := fld_sum (n := N) hw g n hglt fun i hi => by
    rw [hs]; simp only [hi, ↓reduceIte]; exact lt_of_le_of_lt (hV i hi) hK
  exact ⟨fun i => by rw [h1, hs], h2⟩

theorem Good.B_lt (h : c.Good) : 2 ^ (c.B + 1) < 2 ^ c.W :=
  Nat.pow_lt_pow_right (by norm_num) (by have := h.W_size 0; omega)

/-- The left half along axis `a`: field `i`, at position `p`, is the rounded `p`-th de Casteljau
sum of the fields at positions `0, …, p` of its row. -/
theorem Good.fld_halve_left (h : c.Good) {x : ℕ} (hx : c.Ok x) (a : ℕ) (up : Bool) :
    (∀ i, fld c.W (halve c a 0 up x) i =
      if i < c.N then
        (dcs (fun l => fld c.W x (i - c.stride a * c.pos a i + c.stride a * l)) (c.pos a i) +
          (if up then 2 ^ c.pos a i - 1 else 0)) / 2 ^ c.pos a i
      else 0) ∧ c.Ok (halve c a 0 up x) := by
  have hw := h.W_pos
  have hn := h.size_pos a
  have hst := h.stride_pos a
  have hN := N_eq (c := c) a
  set n := c.size a with hn_def
  set st := c.stride a with hst_def
  set o := c.N / (n * st)
  set V : ℕ → ℕ := fun i =>
    (dcs (fun l => fld c.W x (i - st * c.pos a i + st * l)) (c.pos a i) +
      (if up then 2 ^ c.pos a i - 1 else 0)) / 2 ^ c.pos a i with hV_def
  set g : ℕ → ℕ := fun j => part c a 0 j up ((step (c.W * st))^[j] x) <<< (c.W * st * j)
  have hhalve : halve c a 0 up x = ∑ j ∈ range n, g j := by
    simp only [halve, ↓reduceIte]
    rw [foldl_range_add, Nat.sub_add_cancel hn]
    exact sum_congr rfl fun j hj => by
      rw [getD_sums _ _ _ _ (by have := mem_range.1 hj; omega)]
  have hpos : ∀ i, c.pos a i < n := fun i => Nat.mod_lt _ hn
  have hclaim : ∀ j < n, ∀ i, fld c.W (g j) i = if j = c.pos a i ∧ i < c.N then V i else 0 := by
    intro j hj i
    obtain ⟨hT, -, -⟩ := h.fld_T hx (a := a) (p := 0) (m := j) up hn hj
    simp only [g]
    rw [show c.W * st * j = c.W * (st * j) by ring, fld_shiftLeft, hT]
    by_cases hc : st * j ≤ i ∧ i - st * j < c.N ∧ c.pos a (i - st * j) = 0
    · obtain ⟨h1, h2⟩ := shift_pos (o := o) hst hj hc.1 (hN ▸ hc.2.1) hc.2.2
      rw [← hN] at h1
      have hpi : c.pos a i = j := h2
      simp only [hc, and_self, ↓reduceIte, hpi, h1, V]
      rfl
    · have : ¬ (j = c.pos a i ∧ i < c.N) := by
        rintro ⟨rfl, hi⟩
        obtain ⟨h1, h2, h3⟩ := unshift_pos (o := o) hst hn (hN ▸ hi)
        exact hc ⟨h1, hN ▸ h2, h3⟩
      simp only [this, ↓reduceIte]
      split_ifs with h1 h2 <;> first | rfl | exact absurd ⟨h1, h2⟩ hc
  have hVle : ∀ i < c.N, V i ≤ 2 ^ (c.B + 1) := fun i _ =>
    div_le_of_le (dcs_le (fun l => hx.2 _) _) (by cases up <;> simp)
  obtain ⟨h1, h2⟩ := fld_sum_single hw h.B_lt g V (c.pos a) hpos hVle hclaim
  refine ⟨fun i => by rw [hhalve, h1], ?_⟩
  refine ⟨by rw [hhalve]; exact h2, fun i => ?_⟩
  rw [hhalve, h1]
  split_ifs with hi
  · exact hVle i hi
  · exact Nat.zero_le _

/-- The right half along axis `a` (any `side ≠ 0`): field `i`, at position `p`, is the rounded
`(d - p)`-th de Casteljau sum of the fields at positions `p, …, d` of its row. -/
theorem Good.fld_halve_right (h : c.Good) {x : ℕ} (hx : c.Ok x) (a : ℕ) {s : ℕ} (hs : s ≠ 0)
    (up : Bool) :
    (∀ i, fld c.W (halve c a s up x) i =
      if i < c.N then
        (dcs (fun l => fld c.W x (i + c.stride a * l)) (c.size a - 1 - c.pos a i) +
          (if up then 2 ^ (c.size a - 1 - c.pos a i) - 1 else 0)) / 2 ^ (c.size a - 1 - c.pos a i)
      else 0) ∧ c.Ok (halve c a s up x) := by
  have hw := h.W_pos
  have hn := h.size_pos a
  set n := c.size a with hn_def
  set st := c.stride a with hst_def
  set d := n - 1
  set V : ℕ → ℕ := fun i =>
    (dcs (fun l => fld c.W x (i + st * l)) (d - c.pos a i) +
      (if up then 2 ^ (d - c.pos a i) - 1 else 0)) / 2 ^ (d - c.pos a i) with hV_def
  set g : ℕ → ℕ := fun j => part c a j (d - j) up ((step (c.W * st))^[d - j] x)
  have hhalve : halve c a s up x = ∑ j ∈ range n, g j := by
    simp only [halve, hs, ↓reduceIte]
    rw [foldl_range_add, Nat.sub_add_cancel hn]
    exact sum_congr rfl fun j hj => by
      rw [getD_sums _ _ _ _ (by omega)]
  have hpos : ∀ i, c.pos a i < n := fun i => Nat.mod_lt _ hn
  have hclaim : ∀ j < n, ∀ i, fld c.W (g j) i = if j = c.pos a i ∧ i < c.N then V i else 0 := by
    intro j hj i
    obtain ⟨hT, -, -⟩ := h.fld_T hx (a := a) (p := j) (m := d - j) up hj (by omega)
    simp only [g]
    rw [hT]
    by_cases hc : j = c.pos a i ∧ i < c.N
    · obtain ⟨rfl, hi⟩ := hc
      simp only [hi, and_self, ↓reduceIte, V]
      rfl
    · have : ¬ (i < c.N ∧ c.pos a i = j) := fun h' => hc ⟨h'.2.symm, h'.1⟩
      simp only [this, hc, ↓reduceIte]
  have hVle : ∀ i < c.N, V i ≤ 2 ^ (c.B + 1) := fun i _ =>
    div_le_of_le (dcs_le (fun l => hx.2 _) _) (by cases up <;> simp)
  obtain ⟨h1, h2⟩ := fld_sum_single hw h.B_lt g V (c.pos a) hpos hVle hclaim
  refine ⟨fun i => by rw [hhalve, h1], ?_⟩
  refine ⟨by rw [hhalve]; exact h2, fun i => ?_⟩
  rw [hhalve, h1]
  split_ifs with hi
  · exact hVle i hi
  · exact Nat.zero_le _

theorem Good.halve_ok (h : c.Good) {x : ℕ} (hx : c.Ok x) (a s : ℕ) (up : Bool) :
    c.Ok (halve c a s up x) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact (h.fld_halve_left hx a up).2
  · exact (h.fld_halve_right hx a (by omega) up).2

/-! ### Decoding -/

theorem field_eq (x i : ℕ) : c.field x i = fld c.W x i := rfl

theorem deCasteljau_const (t b : ℝ) (n : ℕ) :
    bernsteinPolynomial.deCasteljau t (fun _ => b) n = b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bernsteinPolynomial.deCasteljau] at ih ⊢
    rw [ih]; ring

theorem deCasteljau_sub_const (t b : ℝ) (g : ℕ → ℝ) (n : ℕ) :
    bernsteinPolynomial.deCasteljau t (fun j => g j - b) n =
      bernsteinPolynomial.deCasteljau t g n - b := by
  have := bernsteinPolynomial.deCasteljau_add t g (fun _ => -b) n
  rw [deCasteljau_const] at this
  simp only [← sub_eq_add_neg] at this
  rw [this]

theorem floor_le_real (D p : ℕ) : ((D / 2 ^ p : ℕ) : ℝ) ≤ (D : ℝ) / 2 ^ p := by
  rw [le_div_iff₀ (by positivity)]
  have : (D / 2 ^ p) * 2 ^ p ≤ D := Nat.div_mul_le_self _ _
  exact_mod_cast this

theorem real_le_ceil (D p : ℕ) : (D : ℝ) / 2 ^ p ≤ (((D + (2 ^ p - 1)) / 2 ^ p : ℕ) : ℝ) := by
  have hp : 0 < 2 ^ p := by positivity
  have e1 := Nat.div_add_mod (D + (2 ^ p - 1)) (2 ^ p)
  have e2 := Nat.mod_lt (D + (2 ^ p - 1)) hp
  have hD : D ≤ 2 ^ p * ((D + (2 ^ p - 1)) / 2 ^ p) := by omega
  rw [div_le_iff₀ (by positivity)]
  have : (D : ℝ) ≤ ((2 ^ p * ((D + (2 ^ p - 1)) / 2 ^ p) : ℕ) : ℝ) := by exact_mod_cast hD
  push_cast at this
  linarith

/-- The decoded left half at a valid index is the rounded de Casteljau step. -/
theorem Good.decode_left (h : c.Good) {x : ℕ} (hx : c.Ok x) (a : ℕ) (up : Bool)
    {k : Fin 3 → ℕ} (hk : c.Valid k) :
    (c.decode (halve c a 0 up x) k : ℝ) =
      (((dcs (fun l => fld c.W x (c.idx (Function.update k (ax a) l))) (k (ax a)) +
        (if up then 2 ^ k (ax a) - 1 else 0)) / 2 ^ k (ax a) : ℕ) : ℝ) - c.O := by
  have hl := (h.fld_halve_left hx a up).1 (c.idx k)
  simp only [h.idx_lt hk, ↓reduceIte, h.pos_idx hk a] at hl
  have hfun : ∀ l ≤ k (ax a), c.idx k - c.stride a * k (ax a) + c.stride a * l =
      c.idx (Function.update k (ax a) l) := fun l _ => by
    have e1 := idx_update (c := c) k a l
    have e2 := idx_update (c := c) k a 0
    omega
  have hd : dcs (fun l => fld c.W x (c.idx k - c.stride a * k (ax a) + c.stride a * l))
      (k (ax a)) = dcs (fun l => fld c.W x (c.idx (Function.update k (ax a) l))) (k (ax a)) := by
    exact dcs_congr _ _ _ fun l hl => by rw [hfun l hl]
  simp only [decode, field_eq, hl, hd, Int.cast_sub, Int.cast_natCast]

/-- The decoded right half at a valid index is the rounded de Casteljau step. -/
theorem Good.decode_right (h : c.Good) {x : ℕ} (hx : c.Ok x) (a : ℕ) {s : ℕ} (hs : s ≠ 0)
    (up : Bool) {k : Fin 3 → ℕ} (hk : c.Valid k) :
    (c.decode (halve c a s up x) k : ℝ) =
      (((dcs (fun l => fld c.W x (c.idx (Function.update k (ax a) (k (ax a) + l))))
          (c.deg (ax a) - k (ax a)) + (if up then 2 ^ (c.deg (ax a) - k (ax a)) - 1 else 0)) /
        2 ^ (c.deg (ax a) - k (ax a)) : ℕ) : ℝ) - c.O := by
  have hl := (h.fld_halve_right hx a hs up).1 (c.idx k)
  simp only [h.idx_lt hk, ↓reduceIte, h.pos_idx hk a, h.size_ax a, Nat.add_sub_cancel] at hl
  have hd : dcs (fun l => fld c.W x (c.idx k + c.stride a * l)) (c.deg (ax a) - k (ax a)) =
      dcs (fun l => fld c.W x (c.idx (Function.update k (ax a) (k (ax a) + l))))
        (c.deg (ax a) - k (ax a)) :=
    dcs_congr _ _ _ fun l _ => by
      have e1 := idx_update (c := c) k a (k (ax a) + l)
      rw [mul_add] at e1
      rw [show c.idx k + c.stride a * l = c.idx (Function.update k (ax a) (k (ax a) + l)) by omega]
  simp only [decode, field_eq, hl, hd, Int.cast_sub, Int.cast_natCast]

theorem deCasteljau_decode (x : ℕ) (f : ℕ → Fin 3 → ℕ) (p : ℕ) :
    bernsteinPolynomial.deCasteljau (1 / 2) (fun j => (c.decode x (f j) : ℝ)) p =
      (dcs (fun l => fld c.W x (c.idx (f l))) p : ℝ) / 2 ^ p - c.O := by
  simp only [decode, field_eq, Int.cast_sub, Int.cast_natCast]
  rw [deCasteljau_sub_const (1 / 2) (c.O : ℝ) (fun j => (fld c.W x (c.idx (f j)) : ℝ)), dcs_cast,
    mul_div_cancel_left₀ _ (by positivity)]

theorem land_two_pow {v m : ℕ} (hv : v < 2 ^ (m + 1)) :
    v &&& 2 ^ m = if 2 ^ m ≤ v then 2 ^ m else 0 := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.testBit_land, Nat.testBit_two_pow]
  split_ifs with h
  · rw [Nat.testBit_two_pow]
    by_cases hr : m = r
    · subst hr; simp [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h hv]
    · simp [hr]
  · by_cases hr : m = r
    · subst hr; simp [Nat.testBit_lt_two_pow (show v < 2 ^ m by omega)]
    · simp [hr]

theorem Good.W1 (h : c.Good) : c.W - 1 + 1 = c.W ∧ c.B + 1 ≤ c.W - 1 := by
  have := h.W_size 0; have := h.size_pos 0; omega

theorem Good.fld_guard (h : c.Good) (i : ℕ) :
    fld c.W c.guard i = if i < c.N then 2 ^ (c.W - 1) else 0 := by
  rw [guard, Nat.shiftLeft_eq]
  exact (h.fld_R_mul (Nat.pow_lt_pow_right (by norm_num) (by have := h.W_pos; omega))).1 i

/-- The common first step of `leafP` and `leafG`. -/
theorem Good.fld_lift (h : c.Good) {x : ℕ} (hx : c.Ok x) {i : ℕ} (hi : i < c.N) :
    fld c.W (x + c.R * (2 ^ (c.W - 1) - c.O)) i = fld c.W x i + (2 ^ (c.W - 1) - c.O) ∧
      fld c.W x i + (2 ^ (c.W - 1) - c.O) < 2 ^ (c.W - 1 + 1) ∧ c.O ≤ 2 ^ (c.W - 1) := by
  obtain ⟨hW1, hB⟩ := h.W1
  have hO : c.O = 2 ^ c.B := h.2.2.2.1
  have hB1 : 2 ^ (c.B + 1) ≤ 2 ^ (c.W - 1) := Nat.pow_le_pow_right (by norm_num) hB
  have hB0 : 2 ^ c.B < 2 ^ (c.B + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpw : 2 ^ (c.W - 1 + 1) = 2 * 2 ^ (c.W - 1) := by rw [pow_succ]; ring
  have hW2 : 2 ^ c.W = 2 * 2 ^ (c.W - 1) := by rw [← hpw, hW1]
  have hv : 2 ^ (c.W - 1) - c.O < 2 ^ c.W := by omega
  obtain ⟨hR, hRlt⟩ := h.fld_R_mul hv
  have hb : ∀ i, fld c.W x i + (2 ^ (c.W - 1) - c.O) < 2 ^ (c.W - 1 + 1) := fun i => by
    have := hx.2 i; rw [hpw]; omega
  obtain ⟨h1, -⟩ := fld_add h.W_pos hx.1 hRlt fun i hi => by
    simpa only [hR, hi, ↓reduceIte, hW1] using hb i
  refine ⟨by rw [h1, hR]; simp [hi], hb i, by omega⟩

theorem Good.leafP (h : c.Good) (x : ℕ) (hx : c.Ok x) (hP : leafP c x = true) (k : Fin 3 → ℕ)
    (hk : c.Valid k) : 0 ≤ c.decode x k := by
  have hi := h.idx_lt hk
  obtain ⟨e, hlt, hO⟩ := h.fld_lift hx hi
  simp only [PackedBernstein.leafP, beq_iff_eq] at hP
  have := congrArg (fun z => fld c.W z (c.idx k)) hP
  simp only [fld_land, h.fld_guard, hi, ↓reduceIte, e, land_two_pow hlt] at this
  split_ifs at this with hge
  · simp only [decode, field_eq]; omega
  · exact absurd this.symm (pow_ne_zero _ two_ne_zero)

theorem Good.leafG (h : c.Good) (y : ℕ) (hy : c.Ok y) (hG : leafG c y = true) (k : Fin 3 → ℕ)
    (hk : c.Valid k) : c.decode y k < 0 := by
  have hi := h.idx_lt hk
  obtain ⟨e, hlt, hO⟩ := h.fld_lift hy hi
  simp only [PackedBernstein.leafG, beq_iff_eq] at hG
  have := congrArg (fun z => fld c.W z (c.idx k)) hG
  simp only [fld_land, h.fld_guard, hi, ↓reduceIte, e, land_two_pow hlt] at this
  split_ifs at this with hge
  · have h0 : fld c.W 0 (c.idx k) = 0 := by simp [fld]
    rw [h0] at this
    exact absurd this (pow_ne_zero _ two_ne_zero)
  · simp only [decode, field_eq]
    have : fld c.W 0 (c.idx k) = 0 := by simp [fld]
    omega

theorem Good.leafM (h : c.Good) (x y num den : ℕ) (hx : c.Ok x) (hy : c.Ok y)
    (hM : leafM c x y num den = true) :
    0 < den ∧ ∀ k, c.Valid k → (num : ℤ) * c.decode y k ≤ den * c.decode x k := by
  simp only [PackedBernstein.leafM, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hM
  obtain ⟨⟨hden, hT⟩, hg⟩ := hM
  refine ⟨hden, fun k hk => ?_⟩
  have hi := h.idx_lt hk
  have hw := h.W_pos
  obtain ⟨hW1, hB⟩ := h.W1
  have hO : c.O = 2 ^ c.B := h.2.2.2.1
  set P := 2 ^ c.B with hP
  set K := 2 ^ (c.B + 2) with hK_def
  have hK : K = 4 * P := by rw [hK_def, hP, pow_add]; ring
  have hP2 : 2 ^ (c.B + 1) = 2 * P := by rw [hP, pow_succ]; ring
  set T := den * c.O + num * (K - c.O) with hT_def
  set v := 2 ^ (c.W - 1) - T with hv_def
  have hpw : 2 ^ c.W = 2 * 2 ^ (c.W - 1) := by
    rw [← pow_succ', hW1]
  set F : ℕ → ℕ := fun i => den * fld c.W x i + num * (K - fld c.W y i) + v with hF
  have hyK : ∀ i, fld c.W y i ≤ K := fun i => by have := hy.2 i; omega
  have hOK : c.O ≤ K := by omega
  have hFlt : ∀ i, F i < 2 ^ c.W := fun i => by
    have h1 : den * fld c.W x i ≤ 2 * (den * P) := by
      calc den * fld c.W x i ≤ den * (2 * P) := Nat.mul_le_mul_left _ (hP2 ▸ hx.2 i)
        _ = 2 * (den * P) := by ring
    have h2 : num * (K - fld c.W y i) ≤ 4 * (num * P) := by
      calc num * (K - fld c.W y i) ≤ num * K := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = 4 * (num * P) := by rw [hK]; ring
    have h3 : T = den * P + 3 * (num * P) := by
      rw [hT_def, hO, hK, show 4 * P - P = 3 * P by omega]; ring
    simp only [F, v]
    omega
  have eR : ∀ u, c.R * u = pk c.W (fun _ => u) c.N := fun u => by
    rw [R, rep_eq_pk hw, mul_comm, mul_pk, mul_one]
  have ex := eq_pk hw hx.1
  have ey := eq_pk hw hy.1
  have eRK : c.R * K - y = pk c.W (fun i => K - fld c.W y i) c.N := by
    have : y + pk c.W (fun i => K - fld c.W y i) c.N = c.R * K := by
      calc y + pk c.W (fun i => K - fld c.W y i) c.N
          = pk c.W (fld c.W y) c.N + pk c.W (fun i => K - fld c.W y i) c.N := by rw [← ey]
        _ = pk c.W (fun i => fld c.W y i + (K - fld c.W y i)) c.N := pk_add _ _ _ _
        _ = pk c.W (fun _ => K) c.N := by
          congr 1; funext i; exact Nat.add_sub_cancel' (hyK i)
        _ = c.R * K := (eR K).symm
    omega
  have hX : den * x + num * (c.R * K - y) + c.R * v = pk c.W F c.N := by
    rw [eRK, eR v]
    conv_lhs => rw [ex]
    rw [mul_pk, mul_pk, pk_add, pk_add]
  have := congrArg (fun z => fld c.W z (c.idx k)) hg
  simp only [fld_land, h.fld_guard, hi, ↓reduceIte, hX, fld_pk (fun i _ => hFlt i)] at this
  rw [land_two_pow (by rw [hW1]; exact hFlt _)] at this
  split_ifs at this with hge
  · have hle : den * c.O + num * (K - c.O) ≤
        den * fld c.W x (c.idx k) + num * (K - fld c.W y (c.idx k)) := by
      simp only [F, v] at hge; omega
    zify [hOK, hyK (c.idx k)] at hle
    simp only [decode, field_eq]
    nlinarith [hle]
  · exact absurd this.symm (pow_ne_zero _ two_ne_zero)

/-- **The decode contract holds** for every layout satisfying the decidable condition
`Cfg.Good`, with the invariant `Cfg.Ok`. -/
theorem Good.spec (h : c.Good) : Spec c c.Ok where
  halve_ok x a s up hx := h.halve_ok hx a s up
  left_lo x a k hx hk := by
    rw [h.decode_left hx a false hk, deCasteljau_decode]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    linarith [floor_le_real
      (dcs (fun l => fld c.W x (c.idx (Function.update k (ax a) l))) (k (ax a)))
      (k (ax a))]
  right_lo x a k hx hk := by
    rw [h.decode_right hx a one_ne_zero false hk, deCasteljau_decode]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    linarith [floor_le_real (dcs (fun l => fld c.W x (c.idx (Function.update k (ax a)
      (k (ax a) + l)))) (c.deg (ax a) - k (ax a))) (c.deg (ax a) - k (ax a))]
  left_up x a k hx hk := by
    rw [h.decode_left hx a true hk, deCasteljau_decode]
    simp only [↓reduceIte]
    linarith [real_le_ceil
      (dcs (fun l => fld c.W x (c.idx (Function.update k (ax a) l))) (k (ax a)))
      (k (ax a))]
  right_up x a k hx hk := by
    rw [h.decode_right hx a one_ne_zero true hk, deCasteljau_decode]
    simp only [↓reduceIte]
    linarith [real_le_ceil (dcs (fun l => fld c.W x (c.idx (Function.update k (ax a)
      (k (ax a) + l)))) (c.deg (ax a) - k (ax a))) (c.deg (ax a) - k (ax a))]
  leafP x hx hP k hk := h.leafP x hx hP k hk
  leafG y hy hG k hk := h.leafG y hy hG k hk
  leafM x y num den hx hy hM := h.leafM x y num den hx hy hM

/-- A decidable test of `Cfg.Ok`: the number fits in `N` fields, each at most `2 ^ (B + 1)`. -/
def okB (x : ℕ) : Bool :=
  decide (x < 2 ^ (c.W * c.N)) && (List.range c.N).all fun i => decide (fld c.W x i ≤ 2 ^ (c.B + 1))

theorem okB_spec {x : ℕ} (h : c.okB x = true) : c.Ok x := by
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun i => ?_⟩
  by_cases hi : i < c.N
  · exact h.2 i hi
  · rw [fld_eq_zero h.1 (by omega)]; exact Nat.zero_le _

end Cfg

/-- **Soundness of the packed engine.** For a layout satisfying `Cfg.Good` and root data
satisfying `Cfg.Ok`: if `check c t x y = true`, the decoded fields of `x` are lower bounds of the
real control coefficients `cp` and those of `y` upper bounds of `cg`, then on the closed unit cube
the Bernstein expansion of `cp` is `≥ 0` wherever that of `cg` is `≥ 0`. -/
theorem check_sound_of_good {c : Cfg} (h : c.Good) (t : Tree) {x y : ℕ} (hx : c.Ok x)
    (hy : c.Ok y) (cp cg : (Fin 3 → ℕ) → ℝ)
    (hp : ∀ k, c.Valid k → (c.decode x k : ℝ) ≤ cp k)
    (hg : ∀ k, c.Valid k → cg k ≤ (c.decode y k : ℝ)) (hc : check c t x y = true)
    (z : Fin 3 → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1)
    (hz0 : 0 ≤ MvPolynomial.eval z (MvPolynomial.bernsteinExpansion c.deg cg)) :
    0 ≤ MvPolynomial.eval z (MvPolynomial.bernsteinExpansion c.deg cp) :=
  check_sound h.spec t x y cp cg hx hy hp hg hc z hz hz0

end PackedBernstein
