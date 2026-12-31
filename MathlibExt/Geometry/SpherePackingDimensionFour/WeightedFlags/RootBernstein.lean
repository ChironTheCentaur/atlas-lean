/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.RootCheck
public import MathlibExt.RingTheory.MvPolynomial.Bernstein
import Mathlib.Tactic.FieldSimp

/-!
# `bernE` is the Bernstein coefficient of `E`

The polynomial of the scalar test, `E(r, ξ, B) = Σ_{(m,x,p)} S_m(r) ξˣ p(B)` with
`S_m(r) = 1 + r + ⋯ + rᵐ`, as a real polynomial in three variables (`Fin 3`: `0 ↦ r`, `1 ↦ ξ`,
`2 ↦ B`) is `Edep ts` (`eval_Edep`). Its tensor Bernstein coefficients in degrees
`nDeg = (42, 44, 86)`, in the sense of the `MvPolynomial` Bernstein library
(`MvPolynomial.bernsteinCoeff`), are the explicit integers `bernE` of `RootCheck` divided by the
binomials (`bernsteinCoeff_Edep`), when the terms fit (`termsOK`).
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.Scalar.Dep.Root

open MvPolynomial Finset

/-- The coordinate degrees of the root tensor: `42` in `r`, `44` in `ξ`, `86` in `B`. -/
def nDeg : Fin 3 → ℕ := ![42, 44, 86]

/-- The exponent `rˡ ξˣ Bᵇ`. -/
noncomputable def mono3 (l x b : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 l + Finsupp.single 1 x + Finsupp.single 2 b

@[simp] theorem mono3_apply (l x b : ℕ) (j : Fin 3) :
    mono3 l x b j = ![l, x, b] j := by
  fin_cases j <;> simp [mono3]

/-- One term `S_m(r) ξˣ p(B)`, as a sum of monomials. -/
noncomputable def termPoly (t : Term) : MvPolynomial (Fin 3) ℝ :=
  ∑ l ∈ range (t.1 + 1), ∑ b ∈ range t.2.2.length,
    monomial (mono3 l t.2.1 b) (coef t.2.2 b : ℝ)

/-- `E = Σ_{(m,x,p)} S_m(r) ξˣ p(B)`. -/
noncomputable def Edep (ts : List Term) : MvPolynomial (Fin 3) ℝ := (ts.map termPoly).sum

theorem eval_termPoly (t : Term) (y : Fin 3 → ℝ) :
    eval y (termPoly t) = (∑ l ∈ range (t.1 + 1), y 0 ^ l) * y 1 ^ t.2.1 *
      ∑ b ∈ range t.2.2.length, (coef t.2.2 b : ℝ) * y 2 ^ b := by
  simp only [termPoly, map_sum, eval_monomial, Finsupp.prod_pow, Fin.prod_univ_three,
    mono3_apply]
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp
  ring

/-- **`E` evaluated**: `E(y) = Σ_{(m,x,p)} (Σ_{l ≤ m} y₀ˡ) y₁ˣ Σ_b p_b y₂ᵇ`. -/
theorem eval_Edep (ts : List Term) (y : Fin 3 → ℝ) :
    eval y (Edep ts) = (ts.map fun t => (∑ l ∈ range (t.1 + 1), y 0 ^ l) * y 1 ^ t.2.1 *
      ∑ b ∈ range t.2.2.length, (coef t.2.2 b : ℝ) * y 2 ^ b).sum := by
  induction ts with
  | nil => simp [Edep]
  | cons t ts ih =>
    simp only [Edep, List.map_cons, List.sum_cons, map_add] at ih ⊢
    rw [ih, eval_termPoly]

/-- `C(i, l) / C(n, l)`, the Bernstein weight of `tˡ` at index `i` in degree `n`. -/
noncomputable def rw' (n i l : ℕ) : ℝ := (i.choose l : ℝ) / n.choose l

theorem bernsteinCoeff_sum {ι : Type*} [Fintype ι] (n k : ι → ℕ) {α : Type*} (s : Finset α)
    (f : α → MvPolynomial ι ℝ) :
    bernsteinCoeff n (∑ a ∈ s, f a) k = ∑ a ∈ s, bernsteinCoeff n (f a) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, bernsteinCoeff_add, ih]

/-- `C(n−l, i−l) / C(n, i) = C(i, l) / C(n, l)` for `l ≤ i ≤ n`. -/
theorem choose_ratio {n i l : ℕ} (hli : l ≤ i) (hin : i ≤ n) :
    ((n - l).choose (i - l) : ℝ) / n.choose i = rw' n i l := by
  unfold rw'
  have h := Nat.choose_mul (n := n) hli
  have h1 : (0 : ℝ) < n.choose i := by exact_mod_cast Nat.choose_pos hin
  have h2 : (0 : ℝ) < n.choose l := by exact_mod_cast Nat.choose_pos (hli.trans hin)
  rw [div_eq_div_iff h1.ne' h2.ne']
  have : ((n.choose i * i.choose l : ℕ) : ℝ) = ((n.choose l * (n - l).choose (i - l) : ℕ) : ℝ) := by
    rw [h]
  push_cast at this
  linarith

theorem rw'_eq_zero {n i l : ℕ} (h : i < l) : rw' n i l = 0 := by
  simp [rw', Nat.choose_eq_zero_of_lt h]

/-- The common form of both sides for one term. -/
noncomputable def termB (t : Term) (i x' b : ℕ) : ℝ :=
  ∑ l ∈ range 43, ∑ l' ∈ range 87,
    if l ≤ t.1 then (coef t.2.2 l' : ℝ) * (rw' 42 i l * rw' 44 x' t.2.1 * rw' 86 b l') else 0

theorem coef_eq_zero {p : List ℤ} {b : ℕ} (h : p.length ≤ b) : coef p b = 0 := by
  simp [coef, List.getElem?_eq_none h]

theorem bernsteinCoeff_termPoly {t : Term} (hm : t.1 ≤ 42) (hp : t.2.2.length ≤ 87)
    (i x' b : ℕ) :
    bernsteinCoeff nDeg (termPoly t) ![i, x', b] = termB t i x' b := by
  rw [termPoly, bernsteinCoeff_sum]
  simp_rw [bernsteinCoeff_sum, bernsteinCoeff_monomial, Fin.prod_univ_three, mono3_apply]
  unfold termB
  rw [← sum_subset (range_subset_range.mpr (by omega : t.1 + 1 ≤ 43))]
  · refine sum_congr rfl fun l hl => ?_
    have hl' : l ≤ t.1 := Nat.lt_succ_iff.mp (mem_range.mp hl)
    rw [← sum_subset (range_subset_range.mpr hp)]
    · refine sum_congr rfl fun l' _ => ?_
      simp [hl', nDeg, rw']
    · intro l' _ hl''
      simp [coef_eq_zero (not_lt.mp (fun h => hl'' (mem_range.mpr h)))]
  · intro l _ hl
    have : ¬ l ≤ t.1 := fun h => hl (mem_range.mpr (by omega))
    simp [this]

theorem termB_eq (t : Term) {i x' b : ℕ}
    (hi : i ≤ 42) (hx : x' ≤ 44) (hb : b ≤ 86) :
    ((∑ l ∈ range (i + 1), ∑ l' ∈ range (b + 1),
      ((42 - l).choose (i - l) : ℝ) * ((86 - l').choose (b - l') : ℝ) *
        (if t.2.1 ≤ x' ∧ l ≤ t.1 then ((44 - t.2.1).choose (x' - t.2.1) : ℝ) *
          (coef t.2.2 l' : ℝ) else 0)) /
      (((42 : ℕ).choose i * (44 : ℕ).choose x' * (86 : ℕ).choose b : ℕ) : ℝ)) =
      termB t i x' b := by
  have hC : (0 : ℝ) < (((42 : ℕ).choose i * (44 : ℕ).choose x' * (86 : ℕ).choose b : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.choose_pos hi) (Nat.choose_pos hx))
      (Nat.choose_pos hb)
  rw [sum_div]
  unfold termB
  rw [← sum_subset (range_subset_range.mpr (by omega : i + 1 ≤ 43))]
  · refine sum_congr rfl fun l hl => ?_
    have hli : l ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hl)
    rw [sum_div, ← sum_subset (range_subset_range.mpr (by omega : b + 1 ≤ 87))]
    · refine sum_congr rfl fun l' hl' => ?_
      have hlb : l' ≤ b := Nat.lt_succ_iff.mp (mem_range.mp hl')
      by_cases hml : l ≤ t.1
      · simp only [hml, and_true, ↓reduceIte]
        by_cases hx' : t.2.1 ≤ x'
        · simp only [hx', ↓reduceIte]
          rw [← choose_ratio hli hi, ← choose_ratio hlb hb, ← choose_ratio hx' hx]
          push_cast
          field_simp
        · simp only [hx', ↓reduceIte, rw'_eq_zero (not_le.mp hx')]
          simp
      · simp [hml]
    · intro l' _ hl'
      have : b < l' := by by_contra h; exact hl' (mem_range.mpr (by omega))
      simp [rw'_eq_zero this]
  · intro l _ hl
    have : i < l := by by_contra h; exact hl (mem_range.mpr (by omega))
    simp [rw'_eq_zero this]

/-- **The bridge.** If the terms fit, the Bernstein coefficient of `E` of index `(i, x', b)` in
degrees `(42, 44, 86)` is `bernE ts x' i b / (C(42,i) C(44,x') C(86,b))`. -/
theorem bernsteinCoeff_Edep {ts : List Term} (hts : termsOK ts = true) {i x' b : ℕ}
    (hi : i ≤ 42) (hx : x' ≤ 44) (hb : b ≤ 86) :
    bernsteinCoeff nDeg (Edep ts) ![i, x', b] =
      (bernE ts x' i b : ℝ) /
        (((42 : ℕ).choose i * (44 : ℕ).choose x' * (86 : ℕ).choose b : ℕ) : ℝ) := by
  have hall := (termsOK_spec hts).2
  -- both sides are sums over the terms
  have hE : bernsteinCoeff nDeg (Edep ts) ![i, x', b] = (ts.map fun t => termB t i x' b).sum := by
    clear hts
    induction ts with
    | nil => simp [Edep]
    | cons t ts ih =>
      simp only [Edep, List.map_cons, List.sum_cons, bernsteinCoeff_add] at ih ⊢
      have ht := hall t List.mem_cons_self
      rw [bernsteinCoeff_termPoly ht.1 ht.2.2.1, ih fun t' h => hall t' (List.mem_cons_of_mem _ h)]
  have hB : (bernE ts x' i b : ℝ) =
      (ts.map fun t => ∑ l ∈ range (i + 1), ∑ l' ∈ range (b + 1),
        ((42 - l).choose (i - l) : ℝ) * ((86 - l').choose (b - l') : ℝ) *
          (if t.2.1 ≤ x' ∧ l ≤ t.1 then ((44 - t.2.1).choose (x' - t.2.1) : ℝ) *
            (coef t.2.2 l' : ℝ) else 0)).sum := by
    unfold bernE monoE
    clear hall hts hE
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      rw [← ih]
      push_cast
      simp only [mul_add, sum_add_distrib]
  rw [hE, hB]
  clear hE hB hts
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, add_div]
    have ht := hall t List.mem_cons_self
    rw [termB_eq t hi hx hb, ih fun t' h => hall t' (List.mem_cons_of_mem _ h)]

end D4Packing.Scalar.Dep.Root
