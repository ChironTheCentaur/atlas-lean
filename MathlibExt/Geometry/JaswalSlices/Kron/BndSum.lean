/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.JaswalSlices.Kron.L1

/-!
# Bounds of sums, powers and constants

`Bnd.add` is associative and commutative with unit `⟨0, 1, 0⟩`, so bounds form a commutative
additive monoid and a finite sum of polynomials is bounded by the sum of their bounds
(`Good.sum`). Also: the bounds of `0`, `1`, a natural number, an image of `algebraMap ℚ`, and a
power (`Good.pow`), and weakening (`Good.mono`).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Geometry.JaswalSlices.Kron

open MvPolynomial D4Packing.Capture.Files

lemma Bnd.ext' {a b : Bnd} (h1 : a.deg = b.deg) (h2 : a.den = b.den) (h3 : a.mag = b.mag) :
    a = b := by
  cases a; cases b; simp_all

instance : Add Bnd := ⟨Bnd.add⟩
instance : Zero Bnd := ⟨⟨0, 1, 0⟩⟩

instance : AddCommMonoid Bnd where
  add_assoc _ _ _ := Bnd.ext' (max_assoc _ _ _) (Nat.lcm_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := Bnd.ext' (Nat.zero_max _) (Nat.lcm_one_left _) (zero_add _)
  add_zero _ := Bnd.ext' (Nat.max_zero _) (Nat.lcm_one_right _) (add_zero _)
  add_comm _ _ := Bnd.ext' (max_comm _ _) (Nat.lcm_comm _ _) (add_comm _ _)
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

lemma Bnd.add_def (a b : Bnd) : a + b = a.add b := rfl
lemma Bnd.zero_def : (0 : Bnd) = ⟨0, 1, 0⟩ := rfl

/-- The bounds of a power. -/
def Bnd.pow (b : Bnd) (e : ℕ) : Bnd := ⟨b.deg * e, b.den ^ e, b.mag ^ e⟩

/-- The bounds of a natural number. -/
def Bnd.nat (n : ℕ) : Bnd := ⟨0, 1, n⟩

variable {σ : Type}

lemma Good.of_eq {a b : Bnd} {P : MvPolynomial σ ℚ} (h : Good a P) (e : a = b) : Good b P :=
  e ▸ h

lemma Good.mono {a b : Bnd} {P : MvPolynomial σ ℚ} (h : Good a P) (h1 : a.deg ≤ b.deg)
    (h2 : a.den ∣ b.den) (h3 : a.mag ≤ b.mag) : Good b P :=
  ⟨h.1.trans h1, h.2.1.dvd h2, h.2.2.trans h3⟩

lemma Good.zero : Good (0 : Bnd) (0 : MvPolynomial σ ℚ) := by
  have h := Good.C (σ := σ) (0 : ℚ)
  rw [map_zero] at h
  exact h.of_eq
    (Bnd.ext' rfl (by simp [Bnd.ofRat, Bnd.zero_def]) (by simp [Bnd.ofRat, Bnd.zero_def]))

lemma Good.natCast (n : ℕ) : Good (Bnd.nat n) (n : MvPolynomial σ ℚ) := by
  have h := Good.C (σ := σ) (n : ℚ)
  rw [← map_natCast (MvPolynomial.C (σ := σ) (R := ℚ)) n]
  refine h.mono le_rfl ?_ ?_ <;> simp [Bnd.ofRat, Bnd.nat]

lemma Good.ofNat (n : ℕ) [n.AtLeastTwo] :
    Good (Bnd.nat n) (OfNat.ofNat n : MvPolynomial σ ℚ) :=
  Good.natCast (σ := σ) n

lemma Good.one : Good (Bnd.nat 1) (1 : MvPolynomial σ ℚ) := by
  simpa using Good.natCast (σ := σ) 1

lemma Good.algebraMap (q : ℚ) :
    Good (Bnd.ofRat q) (algebraMap ℚ (MvPolynomial σ ℚ) q) := by
  rw [MvPolynomial.algebraMap_eq]; exact Good.C q

lemma Good.pow {b : Bnd} {P : MvPolynomial σ ℚ} (h : Good b P) :
    ∀ e : ℕ, Good (b.pow e) (P ^ e)
  | 0 => by
    simpa [Bnd.pow, Bnd.nat] using (Good.one (σ := σ))
  | e + 1 => by
    rw [pow_succ]
    refine ((Good.pow h e).mul h).of_eq (Bnd.ext' ?_ ?_ ?_) <;>
      simp [Bnd.pow, Bnd.mul, pow_succ, Nat.mul_succ]

lemma Good.sum {ι : Type*} (s : Finset ι) (b : ι → Bnd) (P : ι → MvPolynomial σ ℚ)
    (h : ∀ i ∈ s, Good (b i) (P i)) : Good (∑ i ∈ s, b i) (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Good.zero (σ := σ))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Bnd.add_def]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A sum of polynomials taken with any additive monoid structure whose `+` is the usual one
is the usual sum. A polynomial written over a general commutative ring (as Jaswal's `ruleKG`)
carries the structure that a commutative ring gives, which the elaborator does not identify with
the usual one. -/
lemma sum_inst_eq {ι : Type*} {inst : AddCommMonoid (MvPolynomial σ ℚ)} (s : Finset ι)
    (P : ι → MvPolynomial σ ℚ)
    (hadd : ∀ x y : MvPolynomial σ ℚ, @HAdd.hAdd _ _ _ (@instHAdd _ inst.toAdd) x y = x + y) :
    @Finset.sum ι _ inst s P = ∑ i ∈ s, P i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]
  | insert a s ha ih => rw [Finset.sum_insert ha, hadd, ih]

/-- Rewrites the outermost sum of the goal, taken with a commutative-ring structure, to the usual
sum (`sum_inst_eq`). -/
macro "norm_sum" : tactic =>
  `(tactic| (rw [sum_inst_eq]; rotate_left; (intros; rfl)))

lemma Good.listMap {α : Type*} (L : List α) (b : α → Bnd) (P : α → MvPolynomial σ ℚ)
    (h : ∀ x ∈ L, Good (b x) (P x)) : Good (L.map b).sum (L.map P).sum := by
  induction L with
  | nil => simpa using (Good.zero (σ := σ))
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, Bnd.add_def]
    exact (h x List.mem_cons_self).add (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

end MathlibExt.Geometry.JaswalSlices.Kron
