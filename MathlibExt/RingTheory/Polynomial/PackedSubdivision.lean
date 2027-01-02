/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.Nat.LaneStrided
public import MathlibExt.RingTheory.Polynomial.DeCasteljauFloor

/-!
# Packed subdivisions keep lower bounds

A tensor of integer lower bounds stored as natural numbers in the lanes of `Nat.lanePack w L f`
(value `f ℓ − β`, bias `β`) is subdivided along an axis of stride `s` and degree `n`
(`L = s (n + 1) Q`) by the packed operations `Nat.halfLP` / `Nat.halfRP` of
`MathlibExt.Data.Nat.LaneStrided`. This file shows that the subdivided lanes are again lower
bounds, now for the real de Casteljau subdivision of the real tensor:

* `dcN_eq_deCasteljauFloor`: the natural-number recurrence `Nat.dcN (2^q − p) p q` is the integer
  recurrence `deCasteljauFloor p q`;
* `lanes_halfLP` / `lanes_halfRP`: if `f ℓ − β ≤ S · D ℓ` in every lane, then the lanes `g` of
  the packed left / right part satisfy `g ℓ − β ≤ S · subL D ℓ` / `S · subR D ℓ`, where `subL` /
  `subR` are the real de Casteljau parts at `t = p / 2^q`, indexed by lanes (`subL`, `subR`); the
  new lanes stay below the same power of two.
-/

@[expose] public section

set_option autoImplicit false

open bernsteinPolynomial

namespace Nat

/-- **The natural-number recurrence is the integer one.** With weights `2^q − p` and `p`,
`dcN` cast to `ℤ` is `deCasteljauFloor p q`. -/
theorem dcN_eq_deCasteljauFloor {p q : ℕ} (hp : p ≤ 2 ^ q) :
    ∀ (k : ℕ) (c : ℕ → ℕ),
      (dcN (2 ^ q - p) p q c k : ℤ) = deCasteljauFloor p q (fun j => (c j : ℤ)) k
  | 0, c => rfl
  | k + 1, c => by
    simp only [dcN, deCasteljauFloor]
    rw [← dcN_eq_deCasteljauFloor hp k c, ← dcN_eq_deCasteljauFloor hp k (fun j => c (j + 1))]
    push_cast [Nat.cast_sub hp]
    rfl

/-- Iterated levels keep every lane below `2 ^ B`. -/
theorem lvlF_iterate_lt {L s a b q B : ℕ} (hab : a + b = 2 ^ q) {f : ℕ → ℕ} (hf : LanesLt B L f) :
    ∀ k, LanesLt B L ((lvlF L s a b q)^[k] f)
  | 0 => hf
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact lvlF_lt hab (lvlF_iterate_lt hab hf k)

/-- The left part along a fiber, real coefficients indexed by lanes: lane `ℓ` of index `m` is
level `m` of the de Casteljau recurrence at `t` of its fiber. -/
noncomputable def subL (s n : ℕ) (t : ℝ) (D : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  deCasteljau t (fun j => D (ℓ - s * axIdx s n ℓ + s * j)) (axIdx s n ℓ)

/-- The right part along a fiber: lane `ℓ` of index `m` is level `n − m` at index `m`. -/
noncomputable def subR (s n : ℕ) (t : ℝ) (D : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  deCasteljau t (fun j => D (ℓ + s * j)) (n - axIdx s n ℓ)

section lanes

variable {w s n Q p q low z B : ℕ}

/-- One fiber of rounded levels, with a bias, below `S` times the real levels. -/
theorem dcN_sub_le {hp : p ≤ 2 ^ q} {β : ℤ} {S : ℝ} (hS : 0 ≤ S) (k : ℕ) {c : ℕ → ℕ}
    {d : ℕ → ℝ} (h : ∀ j ≤ k, (((c j : ℤ) - β : ℤ) : ℝ) ≤ S * d j) :
    (((dcN (2 ^ q - p) p q c k : ℤ) - β : ℤ) : ℝ) ≤
      S * deCasteljau ((p : ℝ) / 2 ^ q) d k := by
  rw [dcN_eq_deCasteljauFloor hp]
  have e := deCasteljauFloor_add_const hp β k (fun j => (c j : ℤ) - β)
  simp only [sub_add_cancel] at e
  rw [e, add_sub_cancel_right]
  exact deCasteljauFloor_le hp hS k h

/-- **The packed left part keeps lower bounds.** -/
theorem lanes_halfLP (hw : 0 < w) (hq : q ≤ w) (hp : p ≤ 2 ^ q) (hs : 0 < s) (hQ : 0 < Q)
    (hB : B ≤ w - q)
    (hlow : low = lanePack w (s * (n + 1) * Q) (fun _ => 2 ^ (w - q) - 1))
    (hz : z = lanePack w (s * (n + 1) * Q) (fun ℓ => if axIdx s n ℓ = 0 then 2 ^ w - 1 else 0))
    {f : ℕ → ℕ} (hf : LanesLt B (s * (n + 1) * Q) f) {β : ℤ} {S : ℝ} (hS : 0 ≤ S) {D : ℕ → ℝ}
    (hD : ∀ ℓ < s * (n + 1) * Q, (((f ℓ : ℤ) - β : ℤ) : ℝ) ≤ S * D ℓ) :
    ∃ g : ℕ → ℕ, halfLP w s (2 ^ q - p) p q low z n (lanePack w (s * (n + 1) * Q) f) =
      lanePack w (s * (n + 1) * Q) g ∧ LanesLt B (s * (n + 1) * Q) g ∧
      ∀ ℓ < s * (n + 1) * Q,
        (((g ℓ : ℤ) - β : ℤ) : ℝ) ≤ S * subL s n ((p : ℝ) / 2 ^ q) D ℓ := by
  have hab : 2 ^ q - p + p = 2 ^ q := Nat.sub_add_cancel hp
  refine ⟨_, halfLP_lanePack hw hq hab hs hQ hlow hz n f le_rfl
    (hf.mono hB), fun ℓ hℓ => ?_, fun ℓ hℓ => ?_⟩
  · simp only [axIdx_le, ↓reduceIte]
    exact lvlF_iterate_lt hab hf _ _ (lt_of_le_of_lt (Nat.sub_le _ _) hℓ)
  · simp only [axIdx_le, ↓reduceIte]
    set m := axIdx s n ℓ
    have h0 : axIdx s n (ℓ - s * m) = 0 := by
      rw [axIdx_sub_mul hs le_rfl, Nat.sub_self]
    have hlt : ℓ - s * m < s * (n + 1) * Q := lt_of_le_of_lt (Nat.sub_le _ _) hℓ
    rw [iterate_lvlF hs f m _ hlt (by rw [h0, zero_add]; exact axIdx_le s n ℓ)]
    refine dcN_sub_le (hp := hp) hS m (fun j hj => hD _ ?_)
    exact add_mul_lt_of_axIdx hs hlt (by rw [h0, zero_add]; exact hj.trans (axIdx_le s n ℓ))

/-- **The packed right part keeps lower bounds.** -/
theorem lanes_halfRP (hw : 0 < w) (hq : q ≤ w) (hp : p ≤ 2 ^ q) (hs : 0 < s) (hQ : 0 < Q)
    (hB : B ≤ w - q)
    (hlow : low = lanePack w (s * (n + 1) * Q) (fun _ => 2 ^ (w - q) - 1))
    (hz : z = lanePack w (s * (n + 1) * Q) (fun ℓ => if axIdx s n ℓ = 0 then 2 ^ w - 1 else 0))
    {f : ℕ → ℕ} (hf : LanesLt B (s * (n + 1) * Q) f) {β : ℤ} {S : ℝ} (hS : 0 ≤ S) {D : ℕ → ℝ}
    (hD : ∀ ℓ < s * (n + 1) * Q, (((f ℓ : ℤ) - β : ℤ) : ℝ) ≤ S * D ℓ) :
    ∃ g : ℕ → ℕ, halfRP w s (2 ^ q - p) p q low z n (lanePack w (s * (n + 1) * Q) f) =
      lanePack w (s * (n + 1) * Q) g ∧ LanesLt B (s * (n + 1) * Q) g ∧
      ∀ ℓ < s * (n + 1) * Q,
        (((g ℓ : ℤ) - β : ℤ) : ℝ) ≤ S * subR s n ((p : ℝ) / 2 ^ q) D ℓ := by
  have hab : 2 ^ q - p + p = 2 ^ q := Nat.sub_add_cancel hp
  refine ⟨_, halfRP_lanePack hw hq hab hs hQ hlow hz n f le_rfl
    (hf.mono hB), fun ℓ hℓ => ?_, fun ℓ hℓ => ?_⟩
  · simp only [axIdx_le, ↓reduceIte]
    exact lvlF_iterate_lt hab hf _ _ hℓ
  · simp only [axIdx_le, ↓reduceIte]
    rw [iterate_lvlF hs f (n - axIdx s n ℓ) ℓ hℓ (by have := axIdx_le s n ℓ; omega)]
    refine dcN_sub_le (hp := hp) hS _ (fun j hj => hD _ ?_)
    exact add_mul_lt_of_axIdx hs hℓ (by have := axIdx_le s n ℓ; omega)

end lanes

end Nat
