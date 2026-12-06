/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Catalan generating function via compositional inversion

We prove that the compositional inverse `substInv (X - X²)` in `ℚ⟦X⟧` has `(n + 1)`-st
coefficient equal to the `n`-th Catalan number `Nat.choose (2 * n) n / (n + 1)`.

Let `C(X) = X · catalanSeries(X) ∈ ℚ⟦X⟧`. From `catalanSeries² · X + 1 = catalanSeries`, we get
`C(X) - C(X)² = X`, so `(X - X²).subst C = X`. Composing on the left with `substInv (X - X²)`
identifies `substInv (X - X²) = C`, and `succ_mul_catalan_eq_centralBinom` gives the closed form.
-/

namespace MathlibExt.Combinatorics.CatalanSubstInv

open PowerSeries

@[expose] public section

/-- The `(n + 1)`-st coefficient of the compositional inverse of `X - X²` in `ℚ⟦X⟧` is the
`n`-th Catalan number `(2n choose n) / (n + 1)`. -/
public theorem substInv_X_sub_X_sq_eq_catalan (n : ℕ) :
    haveI : Invertible (coeff 1 ((X : ℚ⟦X⟧) - X ^ 2)) := by
      simp only [map_sub, coeff_one_X, coeff_X_pow, OfNat.one_ne_ofNat, ↓reduceIte, sub_zero]
      exact invertibleOne
    coeff (n + 1) (substInv ((X : ℚ⟦X⟧) - X ^ 2)) =
      (Nat.choose (2 * n) n : ℚ) / (↑n + 1) := by
  let _ : Invertible (coeff 1 ((X : ℚ⟦X⟧) - X ^ 2)) := by
    simp only [map_sub, coeff_one_X, coeff_X_pow, OfNat.one_ne_ofNat, ↓reduceIte, sub_zero]
    exact invertibleOne
  let P : ℚ⟦X⟧ := X - X ^ 2
  let C : ℚ⟦X⟧ := X * catalanSeries.map (Nat.castRingHom ℚ)
  have hP0 : P.constantCoeff = 0 := by simp [P]
  have hC0 : C.constantCoeff = 0 := by simp [C]
  have hPhas : HasSubst P := HasSubst.of_constantCoeff_zero hP0
  have hChas : HasSubst C := HasSubst.of_constantCoeff_zero hC0
  have hPC : PowerSeries.subst C P = X := by
    rw [← coe_substAlgHom hChas, map_sub, map_pow, substAlgHom_X]
    have hcat := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
    simp only [map_add, map_mul, map_pow, map_one, map_X] at hcat
    have hmul := congrArg (X * ·) hcat
    dsimp only [C]
    linear_combination -hmul
  have hinv_eq : substInv P = C := by
    calc
      substInv P = PowerSeries.subst X (substInv P) := by
        rw [← map_algebraMap_eq_subst_X (R := ℚ) (S := ℚ)]
        simp
      _ = PowerSeries.subst (PowerSeries.subst C P) (substInv P) := by rw [hPC]
      _ = PowerSeries.subst C (PowerSeries.subst P (substInv P)) := by
        rw [subst_comp_subst_apply hPhas hChas]
      _ = PowerSeries.subst C X := by rw [subst_substInv_left P hP0]
      _ = C := subst_X hChas
  change coeff (n + 1) (substInv P) = (Nat.choose (2 * n) n : ℚ) / (↑n + 1)
  rw [hinv_eq]
  simp only [C, coeff_succ_X_mul, coeff_map, catalanSeries_coeff, eq_natCast]
  have hcat : ((n : ℚ) + 1) * (catalan n : ℚ) = (Nat.choose (2 * n) n : ℚ) := by
    have hnat := succ_mul_catalan_eq_centralBinom n
    rw [Nat.centralBinom_eq_two_mul_choose] at hnat
    exact_mod_cast hnat
  have hne : (n : ℚ) + 1 ≠ 0 := by positivity
  rw [eq_div_iff hne, mul_comm, hcat]

end

end MathlibExt.Combinatorics.CatalanSubstInv
