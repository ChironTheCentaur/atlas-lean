/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.MvPolynomial.PackedBernsteinRoot

/-!
# Rational coefficient lists

`QPoly.ev` evaluates a list of rationals (constant coefficient first) at a real point, with sums,
scalar multiples, products, powers and finite sums over `range n` (`sumR`), all computable so the
kernel can evaluate them. `QPoly.toZ p q` scales by `q` to an integer list (`ev_toZ`) when every
`q pᵢ` is an integer (`QPoly.IsZ q p`, decidable).
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.Ordinary.QPoly

open Finset PackedBernstein

/-- Horner evaluation of a rational coefficient list, constant coefficient first. -/
def ev : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a :: p, s => a + s * ev p s

/-- The sum of two coefficient lists. -/
def add : List ℚ → List ℚ → List ℚ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: add p q

/-- A coefficient list times a rational. -/
def smul (c : ℚ) (p : List ℚ) : List ℚ := p.map (c * ·)

/-- The product of two coefficient lists. -/
def mul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | [a], q => smul a q
  | a :: b :: p, q => add (smul a q) (0 :: mul (b :: p) q)

/-- Powers of a coefficient list. -/
def pow (p : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | n + 1 => mul p (pow p n)

/-- `Σ_{i < n} f i`. -/
def sumR (f : ℕ → List ℚ) : ℕ → List ℚ
  | 0 => []
  | n + 1 => add (sumR f n) (f n)

/-- The monomial `c sᵗ`. -/
def mono (c : ℚ) (t : ℕ) : List ℚ := List.replicate t 0 ++ [c]

/-- An integer coefficient list as a rational one. -/
def ofZ : List ℤ → List ℚ
  | [] => []
  | a :: p => (Int.cast a : ℚ) :: ofZ p

/-- `q p` as an integer list (exact when every `q pᵢ` is an integer). -/
def toZ (p : List ℚ) (q : ℕ) : List ℤ := p.map fun c => (c * (q : ℚ)).num

/-- Every `q pᵢ` is an integer. -/
def IsZ (q : ℕ) (p : List ℚ) : Prop := ∀ c ∈ p, (c * (q : ℚ)).den = 1

instance (q : ℕ) (p : List ℚ) : Decidable (IsZ q p) := by unfold IsZ; infer_instance

@[simp] theorem ev_nil (s : ℝ) : ev [] s = 0 := rfl

@[simp] theorem ev_cons (a : ℚ) (p : List ℚ) (s : ℝ) : ev (a :: p) s = a + s * ev p s := rfl

theorem ev_add (p q : List ℚ) (s : ℝ) : ev (add p q) s = ev p s + ev q s := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q => simp only [add, ev_cons, ih, Rat.cast_add]; ring

theorem ev_smul (c : ℚ) (p : List ℚ) (s : ℝ) : ev (smul c p) s = c * ev p s := by
  induction p with
  | nil => simp [smul]
  | cons a p ih =>
    simp only [smul, List.map_cons, ev_cons, Rat.cast_mul] at ih ⊢
    rw [ih]; ring

theorem ev_mul (s : ℝ) : ∀ p q : List ℚ, ev (mul p q) s = ev p s * ev q s
  | [], _ => by simp [mul]
  | [a], q => by simp [mul, ev_smul]
  | a :: b :: p, q => by
    simp only [mul, ev_add, ev_smul, ev_cons, ev_mul s (b :: p) q, Rat.cast_zero]; ring

theorem ev_pow (p : List ℚ) (n : ℕ) (s : ℝ) : ev (pow p n) s = ev p s ^ n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => simp only [pow, ev_mul s, ih]; ring

theorem ev_sumR (f : ℕ → List ℚ) (n : ℕ) (s : ℝ) :
    ev (sumR f n) s = ∑ i ∈ range n, ev (f i) s := by
  induction n with
  | zero => simp [sumR]
  | succ n ih => rw [sumR, ev_add, ih, sum_range_succ]

theorem ev_mono (c : ℚ) (t : ℕ) (s : ℝ) : ev (mono c t) s = c * s ^ t := by
  induction t with
  | zero => simp [mono]
  | succ t ih =>
    simp only [mono, List.replicate_succ, List.cons_append, ev_cons, Rat.cast_zero,
      zero_add] at ih ⊢
    rw [ih]; ring

theorem ev_ofZ (p : List ℤ) (s : ℝ) : ev (ofZ p) s = IPoly.ev p s := by
  induction p with
  | nil => simp [ofZ]
  | cons a p ih =>
    simp only [ofZ, ev_cons, IPoly.ev_cons, Rat.cast_intCast, ih]

theorem ev_toZ {q : ℕ} {p : List ℚ} (h : IsZ q p) (s : ℝ) :
    IPoly.ev (toZ p q) s = q * ev p s := by
  induction p with
  | nil => simp [toZ]
  | cons a p ih =>
    have ha : ((a * (q : ℚ)).num : ℝ) = a * q := by
      have e := Rat.num_div_den (a * (q : ℚ))
      rw [h a List.mem_cons_self] at e
      have : ((a * (q : ℚ) : ℚ) : ℝ) = (((a * (q : ℚ)).num : ℚ) : ℝ) := by
        rw [← e]; simp
      rw [Rat.cast_intCast] at this
      rw [← this]; push_cast; ring
    have hp : IsZ q p := fun c hc => h c (List.mem_cons_of_mem a hc)
    simp only [toZ, List.map_cons, IPoly.ev_cons, ev_cons] at ih ⊢
    rw [ih hp, ha]; ring

theorem length_toZ (p : List ℚ) (q : ℕ) : (toZ p q).length = p.length := by
  simp [toZ]

end D4Packing.CasePairs.Ordinary.QPoly
