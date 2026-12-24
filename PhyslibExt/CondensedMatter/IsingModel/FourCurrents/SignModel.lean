/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

/-!
# Eight signs per vertex: the single-site positivity behind the four-colour inequality

Two families `s, t` of four signs, indexed by `Colour = 𝔽₂²`, are combined into the sixteen numbers
`phi (h, i) (s, t) = ∑ p, (-1)^(i₁ i₂ + i·p) s p · t (p + h)`. Every product of these numbers has a
nonnegative sum over the 256 values of `(s, t)` (`sum_prod_phi_nonneg`), and
`∑ a, phi a ω · phi a ω' = 4 (∑ s s') (∑ t t')` (`sum_phi_mul_phi`).

The device is due to T. C. Huang, *A one-bubble inequality and non-Gaussian limits of the critical
three-dimensional Ising model* (Hexagon preprint 2612.01421v1, not refereed), proof of
Proposition 3.1. The proof here is our own write-up of that argument.
-/

@[expose] public section

namespace StatMech.Ising.FourCurrents

open Finset

/-- The four colours, as `𝔽₂²`. -/
abbrev Colour := Bool × Bool

/-- The sign of a bit. -/
def sg (b : Bool) : ℤ := if b then -1 else 1

lemma sg_xor (a b : Bool) : sg (a ^^ b) = sg a * sg b := by
  cases a <;> cases b <;> decide

lemma sg_mul_self (a : Bool) : sg a * sg a = 1 := by cases a <;> decide

/-- The quadratic form `i₁ i₂`. -/
def quad (i : Colour) : Bool := i.1 && i.2

/-- The scalar product on `𝔽₂²`. -/
def dot (i p : Colour) : Bool := (i.1 && p.1) ^^ (i.2 && p.2)

/-- Addition on `𝔽₂²`. -/
def add (p h : Colour) : Colour := (p.1 ^^ h.1, p.2 ^^ h.2)

/-- The signed Walsh matrix. -/
def walsh (i p : Colour) : ℤ := sg (quad i ^^ dot i p)

/-- Eight signs: two families indexed by the colours. -/
abbrev Site := (Colour → Bool) × (Colour → Bool)

/-- The sixteen combinations of the eight signs. -/
def phi (a : Colour × Colour) (ω : Site) : ℤ :=
  ∑ p : Colour, walsh a.2 p * (sg (ω.1 p) * sg (ω.2 (add p a.1)))

/-- A product of signs `±1` that are linear in the bits `w` has a nonnegative sum. -/
lemma sum_prod_char_nonneg {n : ℕ} {ι : Type*} (J : Finset ι) (M : ι → Fin n → Bool) :
    0 ≤ ∑ w : Fin n → Bool, ∏ j ∈ J, ∏ k, sg (M j k && w k) := by
  have h : ∀ w : Fin n → Bool, ∏ j ∈ J, ∏ k, sg (M j k && w k)
      = ∏ k, ∏ j ∈ J, sg (M j k && w k) := fun w => Finset.prod_comm
  simp_rw [h]
  rw [← Fintype.prod_sum (fun (k : Fin n) (b : Bool) => ∏ j ∈ J, sg (M j k && b))]
  refine Finset.prod_nonneg fun k _ => ?_
  have h0 : ∏ j ∈ J, sg (M j k && false) = 1 := by simp [sg]
  have h1 : (∏ j ∈ J, sg (M j k && true)) * (∏ j ∈ J, sg (M j k && true)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => sg_mul_self _
  rw [Fintype.sum_bool, h0]
  nlinarith [sq_nonneg (∏ j ∈ J, sg (M j k && true) + 1)]

/-- The two sign vectors with quadratic coefficients `a, b`. -/
def signs (a b : Bool) (l : Colour) (n0 n1 g d : Bool) : Site :=
  let v : Colour := (n0 ^^ (b && l.1), n1 ^^ (b && l.2))
  (fun p => (a && quad p) ^^ dot (add l v) p ^^ (g ^^ d ^^ quad l), fun p =>
    (b && quad p) ^^ dot v p ^^ d)

/-- The sign vectors with different quadratic coefficients. -/
def mixedSigns (w : Fin 7 → Bool) : Site :=
  signs (!(w 5)) (w 5) (w 1, w 0) (w 2) (w 3) (w 4) (w 6)

/-- The sign vectors with equal quadratic coefficients. -/
def equalSigns (c : Bool × Colour) (w : Fin 4 → Bool) : Site :=
  signs c.1 c.1 c.2 (w 0) (w 1) (w 2) (w 3)

/-- Linear coefficients of `phi` on `mixedSigns`. -/
def mixedCoef (a : Colour × Colour) : Fin 7 → Bool :=
  ![a.2.1, a.2.2, a.1.1, a.1.2, true, dot a.2 a.1, false]

/-- Linear coefficients of `phi` on `equalSigns`. -/
def equalCoef (a : Colour × Colour) : Fin 4 → Bool := ![a.1.1, a.1.2, true, false]

/-- The entries of `phi` that do not vanish on `equalSigns`. -/
def equalSupport (c : Bool × Colour) (a : Colour × Colour) : Bool :=
  a.2 == add c.2 (c.1 && a.1.2, c.1 && a.1.1)

lemma phi_mixedSigns (a : Colour × Colour) (w : Fin 7 → Bool) :
    phi a (mixedSigns w) = 2 * ∏ k, sg (mixedCoef a k && w k) := by
  revert a w; decide +kernel

lemma phi_equalSigns (c : Bool × Colour) (a : Colour × Colour) (w : Fin 4 → Bool) :
    phi a (equalSigns c w)
      = (if equalSupport c a then 4 else 0) * ∏ k, sg (equalCoef a k && w k) := by
  revert c a w; decide +kernel

/-- All sign vectors, sorted by their quadratic coefficients. -/
def allSigns : (Fin 7 → Bool) ⊕ (Bool × Colour) × (Fin 4 → Bool) → Site :=
  Sum.elim mixedSigns fun c => equalSigns c.1 c.2

lemma allSigns_bijective : Function.Bijective allSigns := by
  rw [Fintype.bijective_iff_surjective_and_card]
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- **Single-site positivity.** Every product of the numbers `phi` has a nonnegative sum. -/
theorem sum_prod_phi_nonneg {ι : Type*} (J : Finset ι) (a : ι → Colour × Colour) :
    0 ≤ ∑ ω : Site, ∏ j ∈ J, phi (a j) ω := by
  rw [← allSigns_bijective.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine add_nonneg ?_ (Finset.sum_nonneg fun c _ => ?_)
  · simp only [allSigns, Sum.elim_inl, phi_mixedSigns, Finset.prod_mul_distrib]
    rw [← Finset.mul_sum]
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => by norm_num) (sum_prod_char_nonneg J _)
  · simp only [allSigns, Sum.elim_inr, phi_equalSigns, Finset.prod_mul_distrib]
    rw [← Finset.mul_sum]
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num)
      (sum_prod_char_nonneg J _)

lemma sum_walsh_mul_walsh (p p' : Colour) :
    ∑ i, walsh i p * walsh i p' = if p = p' then 4 else 0 := by
  revert p p'; decide

lemma sum_add_right (p : Colour) (f : Colour → ℤ) : ∑ h, f (add p h) = ∑ q, f q := by
  refine Fintype.sum_bijective (add p) ?_ _ _ fun _ => rfl
  revert p; decide

/-- The sixteen numbers diagonalize the product of the two scalar products of signs. -/
theorem sum_phi_mul_phi (ω ω' : Site) :
    ∑ a, phi a ω * phi a ω' = 4 * ((∑ p, sg (ω.1 p) * sg (ω'.1 p))
      * ∑ p, sg (ω.2 p) * sg (ω'.2 p)) := by
  have key : ∀ h : Colour, ∑ i, phi (h, i) ω * phi (h, i) ω'
      = ∑ p, 4 * ((sg (ω.1 p) * sg (ω'.1 p)) *
        (sg (ω.2 (add p h)) * sg (ω'.2 (add p h)))) := by
    intro h
    simp only [phi, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    have : ∀ p' : Colour, ∑ i, walsh i p * (sg (ω.1 p) * sg (ω.2 (add p h)))
        * (walsh i p' * (sg (ω'.1 p') * sg (ω'.2 (add p' h))))
        = (if p = p' then 4 else 0) * ((sg (ω.1 p) * sg (ω.2 (add p h)))
          * (sg (ω'.1 p') * sg (ω'.2 (add p' h)))) := by
      intro p'
      rw [← sum_walsh_mul_walsh, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [this, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    ring
  rw [Fintype.sum_prod_type]
  simp_rw [key]
  rw [Finset.sum_comm, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    sum_add_right p (fun q => sg (ω.2 q) * sg (ω'.2 q))]

end StatMech.Ising.FourCurrents
