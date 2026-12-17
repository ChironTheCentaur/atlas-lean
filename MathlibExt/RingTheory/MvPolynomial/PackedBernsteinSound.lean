/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.MvPolynomial.PackedBernstein
public import MathlibExt.RingTheory.MvPolynomial.BernsteinSubdivision

/-!
# Soundness of the packed Bernstein engine, given its decode contract

`PackedBernstein.check` runs on packed natural numbers. This module proves that it is sound at the
level of real Bernstein nets, assuming the arithmetic contract `PackedBernstein.Spec` of the packed
operations: halving decodes to a rounded-down (or rounded-up) de Casteljau step at `1 / 2`, and the
three leaf tests decode to the coefficient inequalities they are meant to test. `Spec` is a
hypothesis here; `PackedBernsteinSpec` proves it for every layout meeting `Cfg.Good`.

Main result, `PackedBernstein.check_sound`: if `check c t x y = true`, the decoded fields of `x` are
lower bounds of real control coefficients `cp` and those of `y` upper bounds of `cg` (degrees
`Cfg.deg c` in three coordinates), then on the closed unit cube, wherever the expansion of `cg` is
`≥ 0`, the expansion of `cp` is `≥ 0`.
-/

@[expose] public section

namespace PackedBernstein

open MvPolynomial Finset bernsteinPolynomial

namespace Cfg

variable (c : Cfg)

/-- The coordinate degrees `nᵢ - 1`. -/
def deg : Fin 3 → ℕ := ![c.n0 - 1, c.n1 - 1, c.n2 - 1]

/-- The field index of a multi-index (last coordinate fastest). -/
def idx (k : Fin 3 → ℕ) : ℕ := (k 0 * c.n1 + k 1) * c.n2 + k 2

/-- Field `i` of a packed number. -/
def field (x i : ℕ) : ℕ := x / 2 ^ (c.W * i) % 2 ^ c.W

/-- The integer a field stands for: the field minus the offset. -/
def decode (x : ℕ) (k : Fin 3 → ℕ) : ℤ := (c.field x (c.idx k) : ℤ) - c.O

/-- A multi-index of the degree box. -/
def Valid (k : Fin 3 → ℕ) : Prop := ∀ i, k i ≤ c.deg i

end Cfg

/-- The coordinate an axis number stands for: `0`, `1`, and `2` for every other number, as in
`Cfg.size` and `Cfg.stride`. -/
def ax (a : ℕ) : Fin 3 := if a = 0 then 0 else if a = 1 then 1 else 2

/-- The arithmetic contract of the packed operations for a layout `c`, relative to an invariant
`Ok` of packed numbers (for example, field bounds). -/
structure Spec (c : Cfg) (Ok : ℕ → Prop) : Prop where
  /-- Halving keeps the invariant. -/
  halve_ok : ∀ x a s up, Ok x → Ok (halve c a s up x)
  /-- The rounded-down left half is below the exact de Casteljau step. -/
  left_lo : ∀ x a k, Ok x → c.Valid k →
    (c.decode (halve c a 0 false x) k : ℝ) ≤
      deCasteljau (1 / 2) (fun j => (c.decode x (Function.update k (ax a) j) : ℝ)) (k (ax a))
  /-- The rounded-down right half is below the exact de Casteljau step. -/
  right_lo : ∀ x a k, Ok x → c.Valid k →
    (c.decode (halve c a 1 false x) k : ℝ) ≤
      deCasteljau (1 / 2) (fun j => (c.decode x (Function.update k (ax a) (k (ax a) + j)) : ℝ))
        (c.deg (ax a) - k (ax a))
  /-- The rounded-up left half is above the exact de Casteljau step. -/
  left_up : ∀ x a k, Ok x → c.Valid k →
    deCasteljau (1 / 2) (fun j => (c.decode x (Function.update k (ax a) j) : ℝ)) (k (ax a)) ≤
      (c.decode (halve c a 0 true x) k : ℝ)
  /-- The rounded-up right half is above the exact de Casteljau step. -/
  right_up : ∀ x a k, Ok x → c.Valid k →
    deCasteljau (1 / 2) (fun j => (c.decode x (Function.update k (ax a) (k (ax a) + j)) : ℝ))
        (c.deg (ax a) - k (ax a)) ≤ (c.decode (halve c a 1 true x) k : ℝ)
  /-- `leafP` tests that every field is `≥ 0`. -/
  leafP : ∀ x, Ok x → leafP c x = true → ∀ k, c.Valid k → 0 ≤ c.decode x k
  /-- `leafG` tests that every field is `< 0`. -/
  leafG : ∀ y, Ok y → leafG c y = true → ∀ k, c.Valid k → c.decode y k < 0
  /-- `leafM` tests `num · g ≤ den · p` fieldwise, with `den > 0`. -/
  leafM : ∀ x y num den, Ok x → Ok y → leafM c x y num den = true →
    0 < den ∧ ∀ k, c.Valid k → (num : ℤ) * c.decode y k ≤ den * c.decode x k

/-! ### Real Bernstein nets -/

section Nets

variable {n : Fin 3 → ℕ}

theorem deCasteljau_mono {t : ℝ} (ht : t ∈ Set.Icc 0 1) {f g : ℕ → ℝ} {m : ℕ}
    (h : ∀ j ≤ m, f j ≤ g j) : deCasteljau t f m ≤ deCasteljau t g m := by
  have hd : 0 ≤ deCasteljau t (fun j => g j + -1 * f j) m :=
    (deCasteljau_mem_Icc (L := 0) (U := ∑ i ∈ range (m + 1), (g i - f i)) ht
      (fun j hj => ⟨by linarith [h j hj], by
        have : (g j + -1 * f j) = g j - f j := by ring
        rw [this]
        exact single_le_sum (f := fun i => g i - f i)
          (fun i hi => by linarith [h i (Nat.le_of_lt_succ (mem_range.1 hi))])
          (mem_range.2 (Nat.lt_succ_of_le hj))⟩)).1
  rw [deCasteljau_add, deCasteljau_mul] at hd
  linarith

theorem eval_bernsteinExpansion_nonneg {c : (Fin 3 → ℕ) → ℝ} {x : Fin 3 → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) (hc : ∀ k, (∀ i, k i ≤ n i) → 0 ≤ c k) :
    0 ≤ eval x (bernsteinExpansion n c) := by
  simp only [bernsteinExpansion, map_sum, map_mul, eval_C]
  exact sum_nonneg fun k _ => mul_nonneg (hc _ fun i => Nat.le_of_lt_succ (k i).isLt)
    (eval_bernstein_nonneg _ _ hx)

theorem eval_bernsteinExpansion_neg {c : (Fin 3 → ℕ) → ℝ} {x : Fin 3 → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) (hc : ∀ k, (∀ i, k i ≤ n i) → c k < 0) :
    eval x (bernsteinExpansion n c) < 0 := by
  classical
  set U : ℝ := univ.sup' univ_nonempty
    (fun k : (i : Fin 3) → Fin (n i + 1) => c fun i => k i)
  have hU : U < 0 := by
    obtain ⟨k, -, hk⟩ := exists_mem_eq_sup' univ_nonempty
      (fun k : (i : Fin 3) → Fin (n i + 1) => c fun i => k i)
    rw [show U = _ from hk]
    exact hc _ fun i => Nat.le_of_lt_succ (k i).isLt
  have := (eval_bernsteinExpansion_mem_Icc (L := c 0 - 1 + U + (univ.inf' univ_nonempty
    (fun k : (i : Fin 3) → Fin (n i + 1) => c fun i => k i) - c 0 - U + 1) - 1) (U := U) hx
    (fun k hk => ⟨by
      have := inf'_le (s := univ) (fun k : (i : Fin 3) → Fin (n i + 1) => c fun i => k i)
        (mem_univ (fun i => (⟨k i, Nat.lt_succ_of_le (hk i)⟩ : Fin (n i + 1))))
      simp only at this
      linarith, by
      have := le_sup' (s := univ) (fun k : (i : Fin 3) → Fin (n i + 1) => c fun i => k i)
        (mem_univ (fun i => (⟨k i, Nat.lt_succ_of_le (hk i)⟩ : Fin (n i + 1))))
      simpa using this⟩)).2
  linarith

theorem eval_bernsteinExpansion_sub_smul (c d : (Fin 3 → ℕ) → ℝ) (m : ℝ) (x : Fin 3 → ℝ) :
    eval x (bernsteinExpansion n fun k => c k - m * d k) =
      eval x (bernsteinExpansion n c) - m * eval x (bernsteinExpansion n d) := by
  simp only [bernsteinExpansion, map_sum, map_mul, eval_C, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

end Nets

/-! ### Soundness -/

section Sound

variable {c : Cfg} {Ok : ℕ → Prop}

theorem Cfg.valid_update {k : Fin 3 → ℕ} (hk : c.Valid k) (r : Fin 3) {j : ℕ}
    (hj : j ≤ c.deg r) : c.Valid (Function.update k r j) := by
  intro i
  by_cases hi : i = r
  · subst hi; simpa using hj
  · simpa [Function.update_of_ne hi] using hk i

/-- The left child of a lower net is a lower net of the subdivided coefficients. -/
theorem lower_left (hS : Spec c Ok) {x : ℕ} (hx : Ok x) (a : ℕ) {cp : (Fin 3 → ℕ) → ℝ}
    (hp : ∀ k, c.Valid k → (c.decode x k : ℝ) ≤ cp k) :
    ∀ k, c.Valid k → (c.decode (halve c a 0 false x) k : ℝ) ≤
      bernsteinSubdivideLeft (ax a) (1 / 2) cp k := fun k hk =>
  (hS.left_lo x a k hx hk).trans (deCasteljau_mono ⟨by norm_num, by norm_num⟩ fun j hj =>
    hp _ (c.valid_update hk _ (hj.trans (hk _))))

/-- The right child of a lower net is a lower net of the subdivided coefficients. -/
theorem lower_right (hS : Spec c Ok) {x : ℕ} (hx : Ok x) (a : ℕ) {cp : (Fin 3 → ℕ) → ℝ}
    (hp : ∀ k, c.Valid k → (c.decode x k : ℝ) ≤ cp k) :
    ∀ k, c.Valid k → (c.decode (halve c a 1 false x) k : ℝ) ≤
      bernsteinSubdivideRight c.deg (ax a) (1 / 2) cp k := fun k hk =>
  (hS.right_lo x a k hx hk).trans (deCasteljau_mono ⟨by norm_num, by norm_num⟩ fun j hj =>
    hp _ (c.valid_update hk _ (by have := hk (ax a); omega)))

/-- The left child of an upper net is an upper net of the subdivided coefficients. -/
theorem upper_left (hS : Spec c Ok) {y : ℕ} (hy : Ok y) (a : ℕ) {cg : (Fin 3 → ℕ) → ℝ}
    (hg : ∀ k, c.Valid k → cg k ≤ (c.decode y k : ℝ)) :
    ∀ k, c.Valid k → bernsteinSubdivideLeft (ax a) (1 / 2) cg k ≤
      (c.decode (halve c a 0 true y) k : ℝ) := fun k hk =>
  (deCasteljau_mono ⟨by norm_num, by norm_num⟩ fun j hj =>
    hg _ (c.valid_update hk _ (hj.trans (hk _)))).trans (hS.left_up y a k hy hk)

/-- The right child of an upper net is an upper net of the subdivided coefficients. -/
theorem upper_right (hS : Spec c Ok) {y : ℕ} (hy : Ok y) (a : ℕ) {cg : (Fin 3 → ℕ) → ℝ}
    (hg : ∀ k, c.Valid k → cg k ≤ (c.decode y k : ℝ)) :
    ∀ k, c.Valid k → bernsteinSubdivideRight c.deg (ax a) (1 / 2) cg k ≤
      (c.decode (halve c a 1 true y) k : ℝ) := fun k hk =>
  (deCasteljau_mono ⟨by norm_num, by norm_num⟩ fun j hj =>
    hg _ (c.valid_update hk _ (by have := hk (ax a); omega))).trans (hS.right_up y a k hy hk)

/-- **Soundness of `check`, given the decode contract.** If the decoded fields of `x` are below
the control coefficients `cp`, those of `y` above `cg`, and `check c t x y = true`, then on the
closed unit cube the expansion of `cp` is `≥ 0` wherever that of `cg` is `≥ 0`. -/
theorem check_sound (hS : Spec c Ok) :
    ∀ (t : Tree) (x y : ℕ) (cp cg : (Fin 3 → ℕ) → ℝ), Ok x → Ok y →
      (∀ k, c.Valid k → (c.decode x k : ℝ) ≤ cp k) →
      (∀ k, c.Valid k → cg k ≤ (c.decode y k : ℝ)) →
      check c t x y = true →
      ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
        0 ≤ eval z (bernsteinExpansion c.deg cg) → 0 ≤ eval z (bernsteinExpansion c.deg cp)
  | .P, x, y, cp, cg, hx, _, hp, _, h, z, hz, _ =>
      eval_bernsteinExpansion_nonneg hz fun k hk =>
        (show (0:ℝ) ≤ c.decode x k by exact_mod_cast hS.leafP x hx h k hk).trans (hp k hk)
  | .G, x, y, cp, cg, _, hy, _, hg, h, z, hz, hz0 => by
      have := eval_bernsteinExpansion_neg (c := cg) hz fun k hk =>
        (hg k hk).trans_lt (Int.cast_lt_zero.mpr (hS.leafG y hy h k hk))
      linarith
  | .M num den, x, y, cp, cg, hx, hy, hp, hg, h, z, hz, hz0 => by
      obtain ⟨hden, hk⟩ := hS.leafM x y num den hx hy h
      set m : ℝ := (num : ℝ) / den
      have hm : 0 ≤ m := by positivity
      have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
      have hmain := eval_bernsteinExpansion_nonneg (n := c.deg) (c := fun k => cp k - m * cg k)
        hz fun k hkv => by
          have h1 : (num : ℝ) * c.decode y k ≤ den * c.decode x k := by exact_mod_cast hk k hkv
          have h2 : m * c.decode y k ≤ c.decode x k := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hdenR]; linarith
          have h3 : m * cg k ≤ m * c.decode y k := mul_le_mul_of_nonneg_left (hg k hkv) hm
          linarith [hp k hkv]
      rw [eval_bernsteinExpansion_sub_smul] at hmain
      nlinarith
  | .node a l r, x, y, cp, cg, hx, hy, hp, hg, h, z, hz, hz0 => by
      simp only [check, Bool.and_eq_true] at h
      rcases le_total (z (ax a)) (1 / 2) with hle | hge
      · -- the left half: `z = update z' a (z' a / 2)` with `z' a = 2 z a`
        set z' := Function.update z (ax a) (2 * z (ax a))
        have hz' : ∀ i, z' i ∈ Set.Icc 0 1 := fun i => by
          by_cases hi : i = ax a
          · subst hi; simp only [z', Function.update_self]
            exact ⟨by linarith [(hz (ax a)).1], by linarith⟩
          · simpa [z', Function.update_of_ne hi] using hz i
        have hback : Function.update z' (ax a) (1 / 2 * z' (ax a)) = z := by
          ext i; by_cases hi : i = ax a
          · subst hi; simp [z']
          · simp [z', Function.update_of_ne hi]
        have ih := check_sound hS l _ _ (bernsteinSubdivideLeft (ax a) (1 / 2) cp)
          (bernsteinSubdivideLeft (ax a) (1 / 2) cg) (hS.halve_ok x a 0 false hx)
          (hS.halve_ok y a 0 true hy) (lower_left hS hx a hp) (upper_left hS hy a hg) h.1 z' hz'
        rw [eval_bernsteinExpansion_subdivideLeft, eval_bernsteinExpansion_subdivideLeft,
          hback] at ih
        exact ih hz0
      · -- the right half: `z = update z' a (1/2 + z' a / 2)` with `z' a = 2 z a - 1`
        set z' := Function.update z (ax a) (2 * z (ax a) - 1)
        have hz' : ∀ i, z' i ∈ Set.Icc 0 1 := fun i => by
          by_cases hi : i = ax a
          · subst hi; simp only [z', Function.update_self]
            exact ⟨by linarith, by linarith [(hz (ax a)).2]⟩
          · simpa [z', Function.update_of_ne hi] using hz i
        have hback : Function.update z' (ax a) (1 / 2 + (1 - 1 / 2) * z' (ax a)) = z := by
          ext i; by_cases hi : i = ax a
          · subst hi; simp [z']; ring
          · simp [z', Function.update_of_ne hi]
        have ih := check_sound hS r _ _ (bernsteinSubdivideRight c.deg (ax a) (1 / 2) cp)
          (bernsteinSubdivideRight c.deg (ax a) (1 / 2) cg) (hS.halve_ok x a 1 false hx)
          (hS.halve_ok y a 1 true hy) (lower_right hS hx a hp) (upper_right hS hy a hg) h.2 z' hz'
        rw [eval_bernsteinExpansion_subdivideRight, eval_bernsteinExpansion_subdivideRight,
          hback] at ih
        exact ih hz0

end Sound

end PackedBernstein
