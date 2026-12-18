/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.Residuals

/-!
# Bounds on a rational polynomial: total degree, denominator, sum of absolute coefficients

For a polynomial `P` with rational coefficients, `Good b P` says that its total degree is at most
`b.deg`, that `b.den • P` has integer coefficients, and that the sum `l1 P` of the absolute values
of its coefficients (Jaswal's `l1`) is at most `b.mag`. The bounds of a sum, difference and
product are computed from those of the factors (`Bnd.add`, `Bnd.mul`), so a bound of a polynomial
written with `+`, `−`, `×` and rational constants is computed by the same formula on bounds.

Main results: `l1_add_le`, `l1_mul_le` (`l1` is a submultiplicative norm), `IsIntD.add`,
`IsIntD.mul`, and `Good.add`, `Good.sub`, `Good.mul`, `Good.C`, `Good.X`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Geometry.JaswalSlices.Kron

open MvPolynomial D4Packing.Capture.Files

variable {σ : Type}

/-! ### `l1` -/

lemma l1_nonneg (P : MvPolynomial σ ℚ) : 0 ≤ l1 P :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma l1_eq_sum_of_subset (P : MvPolynomial σ ℚ) {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    l1 P = ∑ d ∈ s, |P.coeff d| :=
  Finset.sum_subset h fun d _ hd => by rw [notMem_support_iff.mp hd, abs_zero]

lemma l1_zero : l1 (0 : MvPolynomial σ ℚ) = 0 := by simp [l1]

lemma l1_add_le (P Q : MvPolynomial σ ℚ) : l1 (P + Q) ≤ l1 P + l1 Q := by
  classical
  have hs : (P + Q).support ⊆ P.support ∪ Q.support := support_add
  rw [l1_eq_sum_of_subset _ hs, l1_eq_sum_of_subset P Finset.subset_union_left,
    l1_eq_sum_of_subset Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun d _ => by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact abs_add_le _ _

lemma l1_neg (P : MvPolynomial σ ℚ) : l1 (-P) = l1 P := by
  simp [l1, support_neg, abs_neg]

lemma l1_sub_le (P Q : MvPolynomial σ ℚ) : l1 (P - Q) ≤ l1 P + l1 Q := by
  rw [sub_eq_add_neg, ← l1_neg Q]; exact l1_add_le _ _

lemma l1_C (q : ℚ) : l1 (C q : MvPolynomial σ ℚ) = |q| := by
  classical
  rw [l1_eq_sum_of_subset _ (s := {0}) (by
    intro d hd; rw [Finset.mem_singleton]; by_contra h; exact (mem_support_iff.mp hd)
      (by rw [coeff_C]; simp [Ne.symm h]))]
  simp

lemma l1_X (i : σ) : l1 (X i : MvPolynomial σ ℚ) = 1 := by
  classical
  simp [l1, support_X, coeff_X]

lemma l1_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℚ) :
    l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (l1_add_le _ _).trans (by linarith)

lemma l1_monomial_mul (a : σ →₀ ℕ) (c : ℚ) (Q : MvPolynomial σ ℚ) :
    l1 (monomial a c * Q) ≤ |c| * l1 Q := by
  classical
  have hs : (monomial a c * Q).support ⊆ Q.support.map (addLeftEmbedding a) := by
    intro d hd
    rw [Finset.mem_map]
    have h := mem_support_iff.mp hd
    rw [coeff_monomial_mul'] at h
    split_ifs at h with had
    · exact ⟨d - a, mem_support_iff.mpr (right_ne_zero_of_mul h),
        by simp [add_tsub_cancel_of_le had]⟩
    · exact absurd rfl h
  rw [l1_eq_sum_of_subset _ hs, Finset.sum_map, l1, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  simp [coeff_monomial_mul', abs_mul]

lemma l1_mul_le (P Q : MvPolynomial σ ℚ) : l1 (P * Q) ≤ l1 P * l1 Q := by
  classical
  conv_lhs => rw [P.as_sum, Finset.sum_mul]
  refine (l1_sum_le _ _).trans ?_
  rw [l1, Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => l1_monomial_mul _ _ _

lemma l1_pow_le (P : MvPolynomial σ ℚ) : ∀ k : ℕ, l1 (P ^ k) ≤ l1 P ^ k
  | 0 => by rw [pow_zero, pow_zero, ← C_1, l1_C, abs_one]
  | k + 1 => by
      rw [pow_succ, pow_succ]
      exact (l1_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (l1_pow_le P k) (l1_nonneg _))

/-! ### Integer coefficients after scaling -/

/-- `d • P` has integer coefficients. -/
def IsIntD (d : ℕ) (P : MvPolynomial σ ℚ) : Prop := ∀ m, ∃ z : ℤ, (d : ℚ) * P.coeff m = z

lemma IsIntD.dvd {d e : ℕ} {P : MvPolynomial σ ℚ} (h : IsIntD d P) (hde : d ∣ e) : IsIntD e P := by
  obtain ⟨k, rfl⟩ := hde
  intro m; obtain ⟨z, hz⟩ := h m
  exact ⟨k * z, by push_cast; rw [← hz]; ring⟩

lemma IsIntD.add {d e : ℕ} {P Q : MvPolynomial σ ℚ} (hP : IsIntD d P) (hQ : IsIntD e Q) :
    IsIntD (Nat.lcm d e) (P + Q) := by
  intro m
  obtain ⟨z1, h1⟩ := hP.dvd (Nat.dvd_lcm_left d e) m
  obtain ⟨z2, h2⟩ := hQ.dvd (Nat.dvd_lcm_right d e) m
  exact ⟨z1 + z2, by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, h1, h2]; push_cast; ring⟩

lemma IsIntD.neg {d : ℕ} {P : MvPolynomial σ ℚ} (hP : IsIntD d P) : IsIntD d (-P) := by
  intro m; obtain ⟨z, hz⟩ := hP m
  exact ⟨-z, by rw [coeff_neg, mul_neg, hz]; push_cast; ring⟩

lemma IsIntD.sub {d e : ℕ} {P Q : MvPolynomial σ ℚ} (hP : IsIntD d P) (hQ : IsIntD e Q) :
    IsIntD (Nat.lcm d e) (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.neg

lemma IsIntD.mul {d e : ℕ} {P Q : MvPolynomial σ ℚ} (hP : IsIntD d P) (hQ : IsIntD e Q) :
    IsIntD (d * e) (P * Q) := by
  classical
  intro m
  choose zP hzP using hP
  choose zQ hzQ using hQ
  refine ⟨∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, zP x.1 * zQ x.2, ?_⟩
  rw [coeff_mul, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← hzP, ← hzQ]; ring

lemma IsIntD.C (q : ℚ) : IsIntD q.den (C q : MvPolynomial σ ℚ) := by
  classical
  intro m
  rw [coeff_C]
  split_ifs
  · exact ⟨q.num, by rw [mul_comm]; exact Rat.mul_den_eq_num q⟩
  · exact ⟨0, by simp⟩

lemma IsIntD.X (i : σ) : IsIntD 1 (X i : MvPolynomial σ ℚ) := by
  classical
  intro m
  rw [coeff_X]
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

/-! ### Bounds -/

/-- Bounds of a polynomial: total degree, a denominator, and a bound on `l1`. -/
structure Bnd where
  /-- A bound on the total degree. -/
  deg : ℕ
  /-- A common denominator of the coefficients. -/
  den : ℕ
  /-- A bound on the sum of the absolute values of the coefficients. -/
  mag : ℚ

/-- The bounds of a sum or difference. -/
def Bnd.add (a b : Bnd) : Bnd := ⟨max a.deg b.deg, Nat.lcm a.den b.den, a.mag + b.mag⟩
/-- The bounds of a product. -/
def Bnd.mul (a b : Bnd) : Bnd := ⟨a.deg + b.deg, a.den * b.den, a.mag * b.mag⟩
/-- The bounds of a constant. -/
def Bnd.ofRat (q : ℚ) : Bnd := ⟨0, q.den, |q|⟩

/-- `P` satisfies the bounds `b`. -/
def Good (b : Bnd) (P : MvPolynomial σ ℚ) : Prop :=
  P.totalDegree ≤ b.deg ∧ IsIntD b.den P ∧ l1 P ≤ b.mag

lemma Good.add {a b : Bnd} {P Q : MvPolynomial σ ℚ} (hP : Good a P) (hQ : Good b Q) :
    Good (a.add b) (P + Q) :=
  ⟨(totalDegree_add P Q).trans (max_le_max hP.1 hQ.1), hP.2.1.add hQ.2.1,
    (l1_add_le P Q).trans (add_le_add hP.2.2 hQ.2.2)⟩

lemma Good.sub {a b : Bnd} {P Q : MvPolynomial σ ℚ} (hP : Good a P) (hQ : Good b Q) :
    Good (a.add b) (P - Q) :=
  ⟨(totalDegree_sub P Q).trans (max_le_max hP.1 hQ.1), hP.2.1.sub hQ.2.1,
    (l1_sub_le P Q).trans (add_le_add hP.2.2 hQ.2.2)⟩

lemma Good.mul {a b : Bnd} {P Q : MvPolynomial σ ℚ} (hP : Good a P) (hQ : Good b Q) :
    Good (a.mul b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1), hP.2.1.mul hQ.2.1,
    (l1_mul_le P Q).trans (mul_le_mul hP.2.2 hQ.2.2 (l1_nonneg _) ((l1_nonneg _).trans hP.2.2))⟩

lemma Good.C (q : ℚ) : Good (Bnd.ofRat q) (C q : MvPolynomial σ ℚ) :=
  ⟨by rw [totalDegree_C]; exact le_rfl, IsIntD.C q, by rw [l1_C]; exact le_rfl⟩

lemma Good.X (i : σ) : Good ⟨1, 1, 1⟩ (X i : MvPolynomial σ ℚ) :=
  ⟨by rw [totalDegree_X], IsIntD.X i, by rw [l1_X]⟩

end MathlibExt.Geometry.JaswalSlices.Kron
