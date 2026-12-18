/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.Nat.LanePack
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Operations along one axis of a packed tensor

A tensor packed by `Nat.lanePack w L f` has an axis of stride `s` and length `n + 1` when
`L = s * (n + 1) * Q`: the index of lane `ℓ` along the axis is `axIdx s n ℓ = ℓ / s % (n + 1)`,
and the lanes `ℓ₀ + s * j`, `j ≤ n`, of one fiber are its entries. This file proves, lane by lane,
what four packed operations along such an axis compute:

* `lvlP`: one floor de Casteljau level, `⌊(a xℓ + b xℓ₊ₛ)/2^q⌋` with `a + b = 2^q`
  (`lvlP_lanePack`); iterated along a fiber it is the rounded recurrence `dcN`
  (`iterate_lvlF`);
* `halfLP` / `halfRP`: the left / right part of the rounded de Casteljau subdivision of every fiber
  (`halfLP_lanePack`, `halfRP_lanePack`; at `a = b = 1`, `q = 1` the halving, at
  `a = 2^q − p`, `b = p` the cut at `p / 2^q`);
* `hornerP`: the change from monomial to unnormalized Bernstein coefficients of every fiber,
  `dᵢ = Σ_{l ≤ i} C(n − l, i − l) cₗ` (`hornerP_lanePack`, `HF_succ`);
* `unAxP`: every lane multiplied by a coefficient depending on its index (`unAxP_lanePack`);

and `spread`, which re-packs lanes of width `w` into lanes of width `W` by halving
(`spread_eq`). Each is a fixed number of big-number operations, which the kernel performs with
GMP.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Nat

/-! ## Indices along an axis -/

/-- The index of lane `ℓ` along an axis of stride `s` and length `n + 1`. -/
def axIdx (s n ℓ : ℕ) : ℕ := ℓ / s % (n + 1)

theorem axIdx_le (s n ℓ : ℕ) : axIdx s n ℓ ≤ n := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))

theorem mul_axIdx_le (s n ℓ : ℕ) : s * axIdx s n ℓ ≤ ℓ :=
  calc s * axIdx s n ℓ ≤ s * (ℓ / s) := Nat.mul_le_mul_left _ (Nat.mod_le _ _)
    _ ≤ ℓ := Nat.mul_div_le ℓ s

theorem mod_add_of_lt' {u N m : ℕ} (h : u % N + m < N) : (u + m) % N = u % N + m := by
  have e : u + m = (u % N + m) + N * (u / N) := by have := Nat.mod_add_div u N; omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

theorem mod_sub_of_le' {u N m : ℕ} (h : m ≤ u % N) : (u - m) % N = u % N - m := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hlt := Nat.mod_lt u hN
  have e : u - m = (u % N - m) + N * (u / N) := by have := Nat.mod_add_div u N; omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem mod_pred_of_zero {u n : ℕ} (hu : 1 ≤ u) (h : u % (n + 1) = 0) : (u - 1) % (n + 1) = n := by
  have := Nat.mod_add_div u (n + 1)
  obtain ⟨k, hk⟩ : ∃ k, u / (n + 1) = k + 1 := ⟨u / (n + 1) - 1, by
    rcases Nat.eq_zero_or_pos (u / (n + 1)) with h0 | h0
    · rw [h0] at this; omega
    · omega⟩
  have e : u - 1 = n + (n + 1) * k := by rw [hk, mul_add] at this; omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem div_add_mul' {s : ℕ} (hs : 0 < s) (ℓ m : ℕ) : (ℓ + s * m) / s = ℓ / s + m :=
  Nat.add_mul_div_left ℓ m hs

theorem div_sub_mul' {s ℓ m : ℕ} (_hs : 0 < s) (_h : s * m ≤ ℓ) : (ℓ - s * m) / s = ℓ / s - m :=
  Nat.sub_mul_div ℓ s m

theorem le_of_le_axIdx {s n ℓ m : ℕ} (h : m ≤ axIdx s n ℓ) : s * m ≤ ℓ :=
  le_trans (Nat.mul_le_mul_left s h) (mul_axIdx_le s n ℓ)

/-- Moving up `m` strides inside a fiber. -/
theorem axIdx_add_mul {s n ℓ m : ℕ} (hs : 0 < s) (h : axIdx s n ℓ + m ≤ n) :
    axIdx s n (ℓ + s * m) = axIdx s n ℓ + m := by
  unfold axIdx at *
  rw [div_add_mul' hs, mod_add_of_lt' (by omega)]

/-- Moving down `m` strides inside a fiber. -/
theorem axIdx_sub_mul {s n ℓ m : ℕ} (hs : 0 < s) (h : m ≤ axIdx s n ℓ) :
    axIdx s n (ℓ - s * m) = axIdx s n ℓ - m := by
  have hle := le_of_le_axIdx h
  unfold axIdx at *
  rw [div_sub_mul' hs hle, mod_sub_of_le' h]

/-- A lane `m` strides above a lane of a fiber of `s * (n + 1) * Q` lanes is still a lane. -/
theorem add_mul_lt_of_axIdx {s n Q ℓ m : ℕ} (hs : 0 < s) (hℓ : ℓ < s * (n + 1) * Q)
    (h : axIdx s n ℓ + m ≤ n) : ℓ + s * m < s * (n + 1) * Q := by
  have e : s * (n + 1) * Q = (n + 1) * Q * s := by ring
  rw [e] at hℓ ⊢
  rw [← Nat.div_lt_iff_lt_mul hs] at hℓ ⊢
  rw [div_add_mul' hs]
  unfold axIdx at h
  set u := ℓ / s
  have hk : u / (n + 1) < Q := by rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith
  have hu := Nat.mod_add_div u (n + 1)
  have : (n + 1) * (u / (n + 1) + 1) ≤ (n + 1) * Q := Nat.mul_le_mul_left _ hk
  rw [mul_add, mul_one] at this
  generalize (n + 1) * (u / (n + 1)) = A at *
  generalize (n + 1) * Q = B at *
  omega

/-- The lanes past the end, shifted back by one stride, are at the top of the last fiber. -/
theorem axIdx_tail {s n Q ℓ : ℕ} (hs : 0 < s) (hQ : 0 < Q) (h1 : s * (n + 1) * Q ≤ ℓ)
    (h2 : ℓ < s * (n + 1) * Q + s) : axIdx s n (ℓ - s) = n := by
  have e : s * (n + 1) * Q = s * ((n + 1) * Q) := by ring
  rw [e] at h1 h2
  have hc : s * ((n + 1) * Q) = (n + 1) * Q * s := by ring
  have hu1 : (n + 1) * Q ≤ ℓ / s := (Nat.le_div_iff_mul_le hs).mpr (by linarith)
  have hu2 : ℓ / s < (n + 1) * Q + 1 := by
    rw [Nat.div_lt_iff_lt_mul hs]; linarith
  have hv : ℓ / s = (n + 1) * Q := by omega
  obtain ⟨Q', rfl⟩ : ∃ Q', Q = Q' + 1 := by
    exact ⟨Q - 1, by omega⟩
  have hle : s * 1 ≤ ℓ := by
    have h1 : 1 ≤ ℓ / s := by rw [hv]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    simpa using (Nat.le_div_iff_mul_le hs).mp h1
  unfold axIdx
  rw [show ℓ - s = ℓ - s * 1 by rw [mul_one], div_sub_mul' hs hle, hv,
    show (n + 1) * (Q' + 1) - 1 = n + (n + 1) * Q' by ring_nf; omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem axIdx_sub_of_zero' {s n ℓ : ℕ} (hs : 0 < s) (h : axIdx s n ℓ = 0) (hle : s ≤ ℓ) :
    axIdx s n (ℓ - s) = n := by
  unfold axIdx at *
  have h1 : 1 ≤ ℓ / s := (Nat.le_div_iff_mul_le hs).mpr (by simpa using hle)
  rw [show ℓ - s = ℓ - s * 1 by rw [mul_one], div_sub_mul' hs (by simpa using hle)]
  exact mod_pred_of_zero h1 h

/-- Index `0` shifted up by `m ≤ n` strides is index `m`; past the end it is not index `0`. -/
theorem axIdx_shift_iff {s n ℓ m : ℕ} (hs : 0 < s) (hm : m ≤ n) :
    (s * m ≤ ℓ ∧ axIdx s n (ℓ - s * m) = 0) ↔ axIdx s n ℓ = m := by
  constructor
  · rintro ⟨hle, h0⟩
    have := axIdx_add_mul (n := n) (ℓ := ℓ - s * m) hs (m := m) (by omega)
    rwa [Nat.sub_add_cancel hle, h0, zero_add] at this
  · intro h
    exact ⟨le_of_le_axIdx h.ge, by rw [axIdx_sub_mul hs h.ge, h, Nat.sub_self]⟩

theorem axIdx_shift_tail {s n Q ℓ m : ℕ} (hs : 0 < s) (hm : m ≤ n) (h1 : s * (n + 1) * Q ≤ ℓ)
    (h2 : ℓ < s * (n + 1) * Q + s * m) : axIdx s n ℓ ≠ m := by
  intro h
  have e : s * (n + 1) * Q = s * ((n + 1) * Q) := by ring
  rw [e] at h1 h2
  have hc : s * ((n + 1) * Q) = (n + 1) * Q * s := by ring
  have hu1 : (n + 1) * Q ≤ ℓ / s := (Nat.le_div_iff_mul_le hs).mpr (by linarith)
  have hu2 : ℓ / s < (n + 1) * Q + m := by
    rw [Nat.div_lt_iff_lt_mul hs]; nlinarith
  unfold axIdx at h
  rw [show ℓ / s = (ℓ / s - (n + 1) * Q) + (n + 1) * Q by omega, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega)] at h
  omega

/-! ## Masks along an axis -/

/-- The mask of the lanes of index `m` along the axis: `2^w − 1` there, `0` elsewhere. -/
theorem lanePack_shift_mask {w s n Q m : ℕ} (hs : 0 < s) (hm : m ≤ n) :
    lanePack w (s * (n + 1) * Q) (fun ℓ => if axIdx s n ℓ = 0 then 2 ^ w - 1 else 0) <<<
        (w * (s * m)) =
      lanePack w (s * (n + 1) * Q) (fun ℓ => if axIdx s n ℓ = m then 2 ^ w - 1 else 0) := by
  rw [lanePack_shiftLeft]
  rw [lanePack_of_zero (L := s * (n + 1) * Q) (by omega)]
  · refine lanePack_congr fun ℓ _ => ?_
    by_cases h : axIdx s n ℓ = m
    · have := (axIdx_shift_iff (ℓ := ℓ) hs hm).mpr h
      simp [this.1, this.2, h]
    · have : ¬ (s * m ≤ ℓ ∧ axIdx s n (ℓ - s * m) = 0) := fun h' =>
        h ((axIdx_shift_iff hs hm).mp h')
      simp only [h, ↓reduceIte]
      split_ifs with h1 h2 <;> simp_all
  · intro ℓ h1 h2
    have hne := axIdx_shift_tail (Q := Q) hs hm h1 (by omega)
    split_ifs with h3 h4
    · exact absurd ((axIdx_shift_iff hs hm).mp ⟨h3, h4⟩) hne
    · rfl
    · rfl

/-! ## One rounded de Casteljau level -/

/-- One packed level along an axis of stride `s`: `⌊(a xℓ + b xℓ₊ₛ) / 2^q⌋` in every lane, with
`low` the mask of the low `w − q` bits of every lane. -/
def lvlP (w s a b q low c : ℕ) : ℕ := ((a * c + b * (c >>> (w * s))) >>> q) &&& low

/-- The lanes of `lvlP`: lane `ℓ + s` is `0` past the end. -/
def lvlF (L s a b q : ℕ) (f : ℕ → ℕ) (ℓ : ℕ) : ℕ :=
  (a * f ℓ + b * (if ℓ + s < L then f (ℓ + s) else 0)) / 2 ^ q

theorem lvlF_lt {L s a b q B : ℕ} (hab : a + b = 2 ^ q) {f : ℕ → ℕ} (hf : LanesLt B L f) :
    LanesLt B L (lvlF L s a b q f) := by
  intro ℓ hℓ
  have h1 : f ℓ ≤ 2 ^ B - 1 := by have := hf ℓ hℓ; omega
  have h2 : (if ℓ + s < L then f (ℓ + s) else 0) ≤ 2 ^ B - 1 := by
    split_ifs with h
    · have := hf _ h; omega
    · omega
  unfold lvlF
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q)]
  have hB := Nat.two_pow_pos B
  calc a * f ℓ + b * (if ℓ + s < L then f (ℓ + s) else 0)
      ≤ a * (2 ^ B - 1) + b * (2 ^ B - 1) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = 2 ^ q * (2 ^ B - 1) := by rw [← hab]; ring
    _ < 2 ^ B * 2 ^ q := by
        rw [Nat.mul_sub_one, mul_comm]; have := Nat.two_pow_pos q
        have : 2 ^ q ≤ 2 ^ B * 2 ^ q := Nat.le_mul_of_pos_left _ hB
        omega

theorem LanesLt.mono {B C L : ℕ} {f : ℕ → ℕ} (h : LanesLt B L f) (hBC : B ≤ C) : LanesLt C L f :=
  fun i hi => lt_of_lt_of_le (h i hi) (Nat.pow_le_pow_right (by norm_num) hBC)

/-- **One packed level, lane by lane.** -/
theorem lvlP_lanePack {w L s a b q low : ℕ} (hw : 0 < w) (hq : q ≤ w) (hab : a + b = 2 ^ q)
    (hs : s ≤ L) {f : ℕ → ℕ} (hf : LanesLt (w - q) L f)
    (hlow : low = lanePack w L (fun _ => 2 ^ (w - q) - 1)) :
    lvlP w s a b q low (lanePack w L f) = lanePack w L (lvlF L s a b q f) := by
  have hfw : LanesLt w L f := hf.mono (Nat.sub_le w q)
  have hsh : lanePack w L f >>> (w * s) =
      lanePack w L (fun ℓ => if ℓ + s < L then f (ℓ + s) else 0) := by
    rw [lanePack_shiftRight hfw hs,
      lanePack_of_zero (f := fun ℓ => if ℓ + s < L then f (ℓ + s) else 0) (L := L - s) (M := L)
        (by omega) (fun i h1 _ => by simp only [show ¬ i + s < L by omega, ↓reduceIte])]
    exact lanePack_congr fun i hi => by simp [show i + s < L by omega, Nat.add_comm s i]
  have hsum : LanesLt w L (fun ℓ => a * f ℓ + b * (if ℓ + s < L then f (ℓ + s) else 0)) := by
    intro ℓ hℓ
    have := lvlF_lt (s := s) hab hf ℓ hℓ
    unfold lvlF at this
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q), ← Nat.pow_add, Nat.sub_add_cancel hq] at this
    exact this
  rw [lvlP, hsh, lanePack_mul, lanePack_mul, lanePack_add, hlow,
    lanePack_shiftRight_land hq hw hsum]
  rfl

/-- The rounded de Casteljau recurrence with weights `a`, `b` and divisor `2^q`, on natural
numbers. -/
def dcN (a b q : ℕ) (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => c 0
  | k + 1 => (a * dcN a b q c k + b * dcN a b q (fun j => c (j + 1)) k) / 2 ^ q

/-- **Iterated levels along a fiber are the rounded recurrence.** -/
theorem iterate_lvlF {s n Q a b q : ℕ} (hs : 0 < s) (f : ℕ → ℕ) :
    ∀ (k ℓ : ℕ), ℓ < s * (n + 1) * Q → axIdx s n ℓ + k ≤ n →
      (lvlF (s * (n + 1) * Q) s a b q)^[k] f ℓ = dcN a b q (fun j => f (ℓ + s * j)) k
  | 0, ℓ, _, _ => by simp [dcN]
  | k + 1, ℓ, hℓ, hk => by
    rw [Function.iterate_succ_apply']
    have hlt : ℓ + s < s * (n + 1) * Q := by
      simpa using add_mul_lt_of_axIdx (m := 1) hs hℓ (by omega)
    have h1 := iterate_lvlF (a := a) (b := b) (q := q) hs f k ℓ hℓ (by omega)
    have h2 := iterate_lvlF (a := a) (b := b) (q := q) hs f k (ℓ + s) hlt (by
      have := axIdx_add_mul (n := n) (ℓ := ℓ) (m := 1) hs (by omega)
      rw [mul_one] at this; omega)
    simp only [lvlF, hlt, ↓reduceIte, h1, h2, dcN]
    congr 3
    have : (fun j => f (ℓ + s + s * j)) = (fun j => f (ℓ + s * (j + 1))) :=
      funext fun j => by rw [Nat.mul_add_one, Nat.add_assoc, Nat.add_comm s]
    rw [this]

/-! ## The two halves of a subdivision -/

/-- The left part of the rounded subdivision of every fiber, `k + 1` entries: entry `m` is level
`m` at index `0`. `z` is the mask of index `0`. -/
def halfLP (w s a b q low z : ℕ) : ℕ → ℕ → ℕ
  | 0, c => c &&& z
  | k + 1, c => (c &&& z) + (halfLP w s a b q low z k (lvlP w s a b q low c) <<< (w * s))

/-- The right part: entry `i` is level `k − i` at index `i`. -/
def halfRP (w s a b q low z : ℕ) : ℕ → ℕ → ℕ
  | 0, c => c &&& z
  | k + 1, c =>
    (c &&& (z <<< (w * (s * (k + 1))))) + halfRP w s a b q low z k (lvlP w s a b q low c)

section halves

variable {w s n Q a b q low z : ℕ}

theorem land_mask_eq (hw : 0 < w) (hs : 0 < s) {f : ℕ → ℕ} (hf : LanesLt w (s * (n + 1) * Q) f)
    (hz : z = lanePack w (s * (n + 1) * Q) (fun ℓ => if axIdx s n ℓ = 0 then 2 ^ w - 1 else 0))
    {m : ℕ} (hm : m ≤ n) :
    lanePack w (s * (n + 1) * Q) f &&& (z <<< (w * (s * m))) =
      lanePack w (s * (n + 1) * Q) (fun ℓ => if axIdx s n ℓ = m then f ℓ else 0) := by
  rw [hz, lanePack_shift_mask hs hm, lanePack_land_mask hw hf]

/-- **The left half, lane by lane.** Entry `i ≤ k` of every fiber is level `i` of its de Casteljau
recurrence at index `0`. -/
theorem halfLP_lanePack (hw : 0 < w) (hq : q ≤ w) (hab : a + b = 2 ^ q) (hs : 0 < s)
    (hQ : 0 < Q)
    (hlow : low = lanePack w (s * (n + 1) * Q) (fun _ => 2 ^ (w - q) - 1))
    (hz : z = lanePack w (s * (n + 1) * Q) (fun ℓ => if axIdx s n ℓ = 0 then 2 ^ w - 1 else 0)) :
    ∀ (k : ℕ) (f : ℕ → ℕ), k ≤ n → LanesLt (w - q) (s * (n + 1) * Q) f →
      halfLP w s a b q low z k (lanePack w (s * (n + 1) * Q) f) =
        lanePack w (s * (n + 1) * Q) (fun ℓ => if axIdx s n ℓ ≤ k then
          (lvlF (s * (n + 1) * Q) s a b q)^[axIdx s n ℓ] f (ℓ - s * axIdx s n ℓ) else 0)
  | 0, f, _, hf => by
    have := land_mask_eq (m := 0) hw hs (hf.mono (Nat.sub_le w q)) hz (Nat.zero_le n)
    simp only [mul_zero, Nat.shiftLeft_zero] at this
    rw [halfLP, this]
    refine lanePack_congr fun ℓ _ => ?_
    split_ifs with h1 h2 h2 <;> simp_all
  | k + 1, f, hk, hf => by
    set L := s * (n + 1) * Q
    have hsL : s ≤ L := by
      have : s * 1 ≤ s * ((n + 1) * Q) := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr
        (by positivity))
      simp only [L]; linarith [show s * (n + 1) * Q = s * ((n + 1) * Q) by ring]
    have ih := halfLP_lanePack hw hq hab hs hQ hlow hz k (lvlF L s a b q f) (by omega)
      (lvlF_lt hab hf)
    have h0 := land_mask_eq (m := 0) hw hs (hf.mono (Nat.sub_le w q)) hz (Nat.zero_le n)
    simp only [mul_zero, Nat.shiftLeft_zero] at h0
    rw [halfLP, lvlP_lanePack hw hq hab hsL hf hlow, ih, h0, lanePack_shiftLeft]
    rw [lanePack_of_zero (M := s + L) (L := L) (by omega) (fun ℓ h1 h2 => by
      have hsl : s ≤ ℓ := le_trans hsL h1
      have := axIdx_tail hs hQ h1 (by omega)
      simp only [hsl, ↓reduceIte, this, show ¬ n ≤ k by omega]), lanePack_add]
    refine lanePack_congr fun ℓ hℓ => ?_
    by_cases h0' : axIdx s n ℓ = 0
    · have : ¬ (s ≤ ℓ ∧ axIdx s n (ℓ - s) ≤ k) := by
        rintro ⟨h1, h2⟩
        rw [axIdx_sub_of_zero' hs h0' h1] at h2; omega
      simp only [h0', ↓reduceIte, Nat.zero_le, mul_zero, Nat.sub_zero,
        Function.iterate_zero, id]
      split_ifs with h1 h2 <;> simp_all
    · have hpos : 0 < axIdx s n ℓ := Nat.pos_of_ne_zero h0'
      have hle : s ≤ ℓ := by simpa using le_of_le_axIdx (m := 1) (s := s) hpos
      have hsub : axIdx s n (ℓ - s) = axIdx s n ℓ - 1 := by
        simpa using axIdx_sub_mul (m := 1) hs hpos
      simp only [h0', ↓reduceIte, hle, hsub, zero_add]
      by_cases hik : axIdx s n ℓ ≤ k + 1
      · simp only [show axIdx s n ℓ - 1 ≤ k by omega, ↓reduceIte, hik]
        rw [← Function.iterate_succ_apply, show (axIdx s n ℓ - 1).succ = axIdx s n ℓ by omega]
        have : s + s * (axIdx s n ℓ - 1) = s * axIdx s n ℓ := by
          rw [Nat.add_comm, ← Nat.mul_add_one, show axIdx s n ℓ - 1 + 1 = axIdx s n ℓ by omega]
        rw [Nat.sub_sub, this]
      · simp only [show ¬ axIdx s n ℓ - 1 ≤ k by omega, ↓reduceIte, hik]

/-- **The right half, lane by lane.** Entry `i ≤ k` of every fiber is level `k − i` of its de
Casteljau recurrence at index `i`. -/
theorem halfRP_lanePack (hw : 0 < w) (hq : q ≤ w) (hab : a + b = 2 ^ q) (hs : 0 < s)
    (hQ : 0 < Q)
    (hlow : low = lanePack w (s * (n + 1) * Q) (fun _ => 2 ^ (w - q) - 1))
    (hz : z = lanePack w (s * (n + 1) * Q) (fun ℓ => if axIdx s n ℓ = 0 then 2 ^ w - 1 else 0)) :
    ∀ (k : ℕ) (f : ℕ → ℕ), k ≤ n → LanesLt (w - q) (s * (n + 1) * Q) f →
      halfRP w s a b q low z k (lanePack w (s * (n + 1) * Q) f) =
        lanePack w (s * (n + 1) * Q) (fun ℓ => if axIdx s n ℓ ≤ k then
          (lvlF (s * (n + 1) * Q) s a b q)^[k - axIdx s n ℓ] f ℓ else 0)
  | 0, f, _, hf => by
    have := land_mask_eq (m := 0) hw hs (hf.mono (Nat.sub_le w q)) hz (Nat.zero_le n)
    simp only [mul_zero, Nat.shiftLeft_zero] at this
    rw [halfRP, this]
    refine lanePack_congr fun ℓ _ => ?_
    split_ifs with h1 h2 h2 <;> simp_all
  | k + 1, f, hk, hf => by
    set L := s * (n + 1) * Q
    have hsL : s ≤ L := by
      have : s * 1 ≤ s * ((n + 1) * Q) := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr
        (by positivity))
      simp only [L]; linarith [show s * (n + 1) * Q = s * ((n + 1) * Q) by ring]
    have ih := halfRP_lanePack hw hq hab hs hQ hlow hz k (lvlF L s a b q f) (by omega)
      (lvlF_lt hab hf)
    rw [halfRP, land_mask_eq hw hs (hf.mono (Nat.sub_le w q)) hz hk,
      lvlP_lanePack hw hq hab hsL hf hlow, ih, lanePack_add]
    refine lanePack_congr fun ℓ _ => ?_
    by_cases h : axIdx s n ℓ = k + 1
    · simp [h]
    · simp only [h, ↓reduceIte, zero_add]
      by_cases hk' : axIdx s n ℓ ≤ k
      · simp only [hk', ↓reduceIte, show axIdx s n ℓ ≤ k + 1 by omega]
        rw [← Function.iterate_succ_apply, show (k - axIdx s n ℓ).succ = k + 1 - axIdx s n ℓ by
          omega]
      · simp only [hk', ↓reduceIte, show ¬ axIdx s n ℓ ≤ k + 1 by omega]

end halves

/-! ## Monomial to Bernstein coefficients along an axis -/

/-- Horner's scheme for `Σ_l c_l t^l (1 − t + t)^(j − l)`, all fibers at once: after step `j`,
entry `i ≤ j` of a fiber is `Σ_{l ≤ i} C(j − l, i − l) c_l` (`hornerP_lanePack`). `z` is the mask of
index `0`. -/
def hornerP (w s z T : ℕ) : ℕ → ℕ
  | 0 => T &&& z
  | j + 1 =>
    let Q := hornerP w s z T j
    Q + (Q <<< (w * s)) + (T &&& (z <<< (w * (s * (j + 1)))))

/-- The lanes of `hornerP` after step `j`. -/
def HF (s n j : ℕ) (T : ℕ → ℕ) (ℓ : ℕ) : ℕ :=
  if axIdx s n ℓ ≤ j then
    ∑ l ∈ range (axIdx s n ℓ + 1),
      (j - l).choose (axIdx s n ℓ - l) * T (ℓ - s * axIdx s n ℓ + s * l)
  else 0

/-- Pascal's rule for one Horner step, on the lanes of a fiber. -/
theorem HF_succ {s n j ℓ : ℕ} (hs : 0 < s) (T : ℕ → ℕ) :
    HF s n (j + 1) T ℓ =
      HF s n j T ℓ + (if 0 < axIdx s n ℓ then HF s n j T (ℓ - s) else 0) +
        (if axIdx s n ℓ = j + 1 then T ℓ else 0) := by
  by_cases h0 : 0 < axIdx s n ℓ
  · have hsub : axIdx s n (ℓ - s) = axIdx s n ℓ - 1 := by
      simpa using axIdx_sub_mul (m := 1) hs h0
    have hle : s * axIdx s n ℓ ≤ ℓ := mul_axIdx_le s n ℓ
    have hbase : ℓ - s - s * (axIdx s n ℓ - 1) = ℓ - s * axIdx s n ℓ := by
      rw [Nat.sub_sub, show s + s * (axIdx s n ℓ - 1) = s * axIdx s n ℓ by
        rw [Nat.add_comm, ← Nat.mul_add_one, show axIdx s n ℓ - 1 + 1 = axIdx s n ℓ by omega]]
    simp only [HF, hsub, hbase, h0, ↓reduceIte]
    generalize axIdx s n ℓ = i at *
    rcases lt_trichotomy i (j + 1) with hlt | heq | hgt
    · simp only [show i ≤ j + 1 by omega, show i ≤ j by omega, show i - 1 ≤ j by omega,
        ↓reduceIte, show i ≠ j + 1 by omega, add_zero]
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [sum_range_succ, sum_range_succ (fun l => (j - l).choose (i' + 1 - l) * _)]
      simp only [Nat.sub_self, Nat.choose_zero_right, one_mul]
      have : ∀ l ∈ range (i' + 1), (j + 1 - l).choose (i' + 1 - l) * T (ℓ - s * (i' + 1) + s * l)
          = (j - l).choose (i' + 1 - l) * T (ℓ - s * (i' + 1) + s * l) +
            (j - l).choose (i' - l) * T (ℓ - s * (i' + 1) + s * l) := by
        intro l hl
        have hl := mem_range.mp hl
        rw [show j + 1 - l = (j - l) + 1 by omega, show i' + 1 - l = (i' - l) + 1 by omega,
          Nat.choose_succ_succ', add_mul, Nat.add_comm]
      rw [sum_congr rfl this, sum_add_distrib]
      ring
    · subst heq
      simp only [le_refl, ↓reduceIte, show ¬ j + 1 ≤ j by omega, Nat.add_sub_cancel, zero_add]
      rw [sum_range_succ]
      simp only [Nat.sub_self, Nat.choose_zero_right, one_mul, Nat.sub_add_cancel hle]
      congr 1
      refine sum_congr rfl fun l hl => ?_
      have hl := mem_range.mp hl
      rw [show j + 1 - l = j - l + 1 by omega, Nat.choose_self, Nat.choose_self]
    · simp [show ¬ i ≤ j + 1 by omega, show ¬ i ≤ j by omega, show ¬ i - 1 ≤ j by omega,
        show i ≠ j + 1 by omega]
  · have hi0 : axIdx s n ℓ = 0 := by omega
    simp [HF, hi0]

/-- **Horner along an axis, lane by lane.** -/
theorem hornerP_lanePack {w s n Q z : ℕ} (hw : 0 < w) (hs : 0 < s) (hQ : 0 < Q)
    (hz : z = lanePack w (s * (n + 1) * Q) (fun ℓ => if axIdx s n ℓ = 0 then 2 ^ w - 1 else 0))
    {T : ℕ → ℕ} {B : ℕ} (hT : LanesLt B (s * (n + 1) * Q) T) (hB : B + n + 1 ≤ w) :
    ∀ j, j ≤ n → hornerP w s z (lanePack w (s * (n + 1) * Q) T) j =
      lanePack w (s * (n + 1) * Q) (HF s n j T) ∧
      ∀ ℓ < s * (n + 1) * Q, HF s n j T ℓ ≤ (2 ^ (j + 1) - 1) * (2 ^ B - 1)
  | 0, _ => by
    have hTw : LanesLt w (s * (n + 1) * Q) T := hT.mono (by omega)
    have := land_mask_eq (m := 0) hw hs hTw hz (Nat.zero_le n)
    simp only [mul_zero, Nat.shiftLeft_zero] at this
    refine ⟨?_, fun ℓ hℓ => ?_⟩
    · rw [hornerP, this]
      refine lanePack_congr fun ℓ _ => ?_
      by_cases h : axIdx s n ℓ = 0 <;> simp [HF, h]
    · have := hT ℓ hℓ
      by_cases h : axIdx s n ℓ = 0
      · simp [HF, h]; omega
      · simp [HF, h]
  | j + 1, hj => by
    set L := s * (n + 1) * Q
    have hTw : LanesLt w L T := hT.mono (by omega)
    obtain ⟨ih1, ih2⟩ := hornerP_lanePack hw hs hQ hz hT hB j (by omega)
    have hsL : s ≤ L := by
      have : s * 1 ≤ s * ((n + 1) * Q) := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr
        (by positivity))
      simp only [L]; linarith [show s * (n + 1) * Q = s * ((n + 1) * Q) by ring]
    refine ⟨?_, fun ℓ hℓ => ?_⟩
    · dsimp only [hornerP]
      rw [ih1, land_mask_eq hw hs hTw hz hj, lanePack_shiftLeft,
        lanePack_of_zero (M := s + L) (L := L) (by omega) (fun ℓ h1 h2 => by
          have hsl : s ≤ ℓ := le_trans hsL h1
          have := axIdx_tail hs hQ h1 (by omega)
          simp only [hsl, ↓reduceIte, HF, this, show ¬ n ≤ j by omega]),
        lanePack_add, lanePack_add]
      refine lanePack_congr fun ℓ _ => ?_
      rw [HF_succ hs]
      congr 2
      by_cases h0 : 0 < axIdx s n ℓ
      · simp [h0, le_of_le_axIdx (m := 1) (s := s) h0 |> fun h => by simpa using h]
      · have h0' : axIdx s n ℓ = 0 := by omega
        simp only [h0, ↓reduceIte]
        split_ifs with hsl
        · simp [HF, axIdx_sub_of_zero' hs h0' hsl, show ¬ n ≤ j by omega]
        · rfl
    · rw [HF_succ hs]
      have h1 := ih2 ℓ hℓ
      have h2 : (if 0 < axIdx s n ℓ then HF s n j T (ℓ - s) else 0) ≤
          (2 ^ (j + 1) - 1) * (2 ^ B - 1) := by
        split_ifs with h0
        · exact ih2 _ (lt_of_le_of_lt (Nat.sub_le ℓ s) hℓ)
        · exact Nat.zero_le _
      have h3 : (if axIdx s n ℓ = j + 1 then T ℓ else 0) ≤ 2 ^ B - 1 := by
        split_ifs
        · have := hT ℓ hℓ; omega
        · exact Nat.zero_le _
      have e : (2 ^ (j + 1 + 1) - 1) * (2 ^ B - 1) =
          (2 ^ (j + 1) - 1) * (2 ^ B - 1) + (2 ^ (j + 1) - 1) * (2 ^ B - 1) + (2 ^ B - 1) := by
        have := Nat.two_pow_pos (j + 1)
        rw [show 2 ^ (j + 1 + 1) - 1 = (2 ^ (j + 1) - 1) + (2 ^ (j + 1) - 1) + 1 by
          rw [Nat.pow_succ]; omega]
        ring
      rw [e]
      omega

/-! ## Scaling by the index, and re-packing -/

/-- `Σ_{i < m} cs[i] · (T &&& mask of index i)`: every lane of index `i < m` multiplied by
`cs[i]`. -/
def unAxP (w s z : ℕ) (cs : List ℕ) (T : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => unAxP w s z cs T i + cs.getD i 0 * (T &&& (z <<< (w * (s * i))))

theorem unAxP_lanePack {w s n Q z : ℕ} (hw : 0 < w) (hs : 0 < s)
    (hz : z = lanePack w (s * (n + 1) * Q) (fun ℓ => if axIdx s n ℓ = 0 then 2 ^ w - 1 else 0))
    (cs : List ℕ) {T : ℕ → ℕ} (hT : LanesLt w (s * (n + 1) * Q) T) :
    ∀ m, m ≤ n + 1 → unAxP w s z cs (lanePack w (s * (n + 1) * Q) T) m =
      lanePack w (s * (n + 1) * Q)
        (fun ℓ => if axIdx s n ℓ < m then cs.getD (axIdx s n ℓ) 0 * T ℓ else 0)
  | 0, _ => by simp [unAxP, lanePack]
  | m + 1, hm => by
    rw [unAxP, unAxP_lanePack hw hs hz cs hT m (by omega), land_mask_eq hw hs hT hz (by omega),
      lanePack_mul, lanePack_add]
    refine lanePack_congr fun ℓ _ => ?_
    by_cases h : axIdx s n ℓ = m
    · simp [h]
    · by_cases h' : axIdx s n ℓ < m
      · simp [h, h', show axIdx s n ℓ < m + 1 by omega]
      · simp [h, h', show ¬ axIdx s n ℓ < m + 1 by omega]

/-- Lane `i` of `x`, `w` bits, is unchanged by cutting `x` to its first `h > i` lanes. -/
theorem lane_mod {w h i : ℕ} (x : ℕ) (hi : i < h) : lane w (x % 2 ^ (w * h)) i = lane w x i := by
  unfold lane
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hj : j < w
  · have : w * i + j < w * h := by
      calc w * i + j < w * i + w := by omega
        _ = w * (i + 1) := by ring
        _ ≤ w * h := Nat.mul_le_mul_left _ hi
    simp [hj, this]
  · simp [hj]

theorem lane_shiftRight (w h i x : ℕ) : lane w (x >>> (w * h)) i = lane w x (h + i) := by
  unfold lane
  rw [← Nat.shiftRight_add, mul_add]

/-- The first `k` lanes of `P`, `w` bits each, re-packed in lanes of `W` bits one by one. -/
def spreadSlow (w W P : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 ^ (W * k) * lane w P k + spreadSlow w W P k

theorem spreadSlow_eq (w W P : ℕ) : ∀ k, spreadSlow w W P k = lanePack W k (fun i => lane w P i)
  | 0 => by simp [spreadSlow, lanePack]
  | k + 1 => by rw [spreadSlow, lanePack_succ, spreadSlow_eq w W P k]

/-- The first `k` lanes of `P` (`w` bits each), re-packed in lanes of `W` bits, by halving
(`fuel` bounds the depth; past it, lane by lane). -/
def spread (w W : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, k, P => spreadSlow w W P k
  | f + 1, k, P =>
    if k ≤ 1 then P % 2 ^ (w * k) else
      spread w W f (k / 2) (P % 2 ^ (w * (k / 2))) +
        2 ^ (W * (k / 2)) * spread w W f (k - k / 2) (P >>> (w * (k / 2)))

theorem spread_eq (w W : ℕ) :
    ∀ (fuel k P : ℕ), spread w W fuel k P = lanePack W k (fun i => lane w P i)
  | 0, k, P => spreadSlow_eq w W P k
  | f + 1, k, P => by
    unfold spread
    split_ifs with hk
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · simp [lanePack, Nat.mod_one]
      · simp [lanePack, lane]
    · rw [spread_eq w W f, spread_eq w W f]
      have hk' : k = k / 2 + (k - k / 2) := by omega
      conv_rhs => rw [hk', lanePack_add_len]
      congr 1
      · exact lanePack_congr fun i hi => lane_mod P hi
      · congr 1
        exact lanePack_congr fun i _ => lane_shiftRight w (k / 2) i P

end Nat
