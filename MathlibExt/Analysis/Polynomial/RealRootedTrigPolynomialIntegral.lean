/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Analysis.Fourier.Fejer

/-!
# `L¹` norm of real-rooted trigonometric polynomials (Erdős Problem 225)

This file proves the theorem of Saff and Sheil-Small (1974), resolving Erdős Problem #225:
if `f(θ) = ∑_{k=0}^n c_k e^{ikθ}` is a trigonometric polynomial with complex coefficients all of
whose complex roots are real (and at least one root exists) with `|f(θ)| ≤ 1` on `[0, 2π]`, then
`∫_0^{2π} |f(θ)| dθ ≤ 4`.

## Proof strategy

1. **Algebraic factorization on the unit circle:** Writing `f(θ) = P(e^{iθ})` and factoring out
   zeros at `0`, we obtain `P(z) = z^m Q(z)` where `Q` has degree `d ≥ 1`, all `d` roots of `Q`
   lie on `|z| = 1`, and `|Q(e^{iθ})| = |f(θ)| ≤ 1` for all `θ ∈ ℝ`.
2. **Self-inversivity and real representation:** Because all roots of `Q` lie on `|z| = 1`, `Q` is
   self-inversive: `z^d star(Q(1 / star z)) = λ Q(z)` for a unimodular constant `λ`. Choosing
   `u` with `u² = λ`, the function `h(t) = u e^{-idt} Q(e^{2it})` is real-valued with `|h(t)| ≤ 1`.
3. **Szegő's inequality (via perturbation and IVT):** Splitting `2 Q = A + B` with
   `A(z) = (2/d) z Q'(z)` and `B = 2 Q - A`, we have `|A(e^{2it})|² = |B(e^{2it})|² = h(t)² +
   (h'(t)/d)²`. We prove `h(t)² + (h'(t)/d)² ≤ 1` by comparing `h` against a slightly perturbed
   cosine wave `M₁ cos(dt - α₁)` (`1 < M₁ < M`), which yields `2d + 2` distinct zeros of a nonzero
   polynomial of degree at most `2d` on the unit circle.
4. **Finite Blaschke product and Fejér/Cauchy evaluation:** Direct logarithmic-derivative
   estimation shows `B` has no zeros in `|z| < 1`, while self-inversivity implies every unit-circle
   zero of `B` divides `A` with at least the same multiplicity. Canceling unit-circle zeros yields
   a rational function `w = A_red / B_red` holomorphic on the closed unit disk with `w(0) = 0`,
   `|w(e^{iθ})| = 1`, and `|Q(e^{iθ})| ≤ |(1 + w(e^{iθ})) / 2|`. Applying Fejér's uniform
   convergence theorem to `φ ↦ |(1 + e^{iφ})/2|` and Cauchy's integral formula to `w^k` (`k ≠ 0`)
   gives `∫_0^{2π} |(1 + w(e^{iθ})) / 2| dθ ≤ 4`.

## References

* E. B. Saff and T. Sheil-Small, *Coefficient and integral mean estimates for algebraic and
  trigonometric polynomials with restricted zeros*, J. London Math. Soc. (2) 9 (1974), 16–22.
-/

@[expose] public section

namespace MathlibExt.Analysis.Polynomial.RealRootedTrigPolynomialIntegral

open Complex Filter MeasureTheory _root_.Polynomial Set Topology
open MathlibExt.Analysis.FourierConvergenceWanted.Analysis

section Helpers

private lemma norm_exp_I_mul_real (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma star_exp_I_mul_real (t : ℝ) :
    star (Complex.exp (Complex.I * (t : ℂ))) = Complex.exp (-(Complex.I * (t : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp [Complex.conj_I, Complex.conj_ofReal]

private lemma exp_I_mul_real_inv (t : ℝ) :
    (Complex.exp (Complex.I * (t : ℂ)))⁻¹ = Complex.exp (-(Complex.I * (t : ℂ))) :=
  (Complex.exp_neg _).symm

private lemma exp_I_mul_injOn {a : ℝ} :
    Set.InjOn (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))) (Set.Ico a (a + 2 * Real.pi)) := by
  intro x hx y hy hxy
  rw [Complex.exp_eq_exp_iff_exists_int] at hxy
  obtain ⟨k, hk⟩ := hxy
  have hre : (x : ℝ) = (y : ℝ) + (k : ℝ) * (2 * Real.pi) := by
    have hmul : Complex.I * (x : ℂ) = Complex.I * ((y : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ))) := by
      calc Complex.I * (x : ℂ)
          = Complex.I * (y : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
        _ = Complex.I * ((y : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ))) := by ring
    have heq := mul_left_cancel₀ Complex.I_ne_zero hmul
    exact_mod_cast heq
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      nlinarith [hx.1, hy.2, Real.pi_pos]
    · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      nlinarith [hx.2, hy.1, Real.pi_pos]
  subst hk0
  simp only [Int.cast_zero, zero_mul, add_zero] at hre
  exact hre

private lemma prod_multiset_eval (s : Multiset ℂ) (z : ℂ) :
    (s.map (fun ζ => Polynomial.X - Polynomial.C ζ)).prod.eval z =
      (s.map (fun ζ => z - ζ)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma prod_multiset_natDegree (s : Multiset ℂ) :
    (s.map (fun ζ => Polynomial.X - Polynomial.C ζ)).prod.natDegree = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have h1 : Polynomial.X - Polynomial.C a ≠ 0 := Polynomial.X_sub_C_ne_zero a
    have h2 : (s.map (fun ζ => Polynomial.X - Polynomial.C ζ)).prod ≠ 0 := by
      intro h0
      rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨ζ, _, hζ0⟩
      exact Polynomial.X_sub_C_ne_zero ζ hζ0
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    rw [Polynomial.natDegree_mul h1 h2, Polynomial.natDegree_X_sub_C, ih, add_comm]

private lemma prod_multiset_monic (s : Multiset ℂ) :
    (s.map (fun ζ => Polynomial.X - Polynomial.C ζ)).prod.Monic := by
  induction s using Multiset.induction_on with
  | empty => simp [Polynomial.monic_one]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (Polynomial.monic_X_sub_C a).mul ih

private lemma prod_multiset_ne_zero (s : Multiset ℂ) :
    (s.map (fun ζ => Polynomial.X - Polynomial.C ζ)).prod ≠ 0 :=
  (prod_multiset_monic s).ne_zero

private lemma prod_multiset_deriv_div_eval (s : Multiset ℂ) (z : ℂ) (hz : ∀ ζ ∈ s, z ≠ ζ) :
    (s.map (fun ζ => Polynomial.X - Polynomial.C ζ)).prod.derivative.eval z /
      (s.map (fun ζ => Polynomial.X - Polynomial.C ζ)).prod.eval z =
      (s.map (fun ζ => (z - ζ)⁻¹)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : z - a ≠ 0 := sub_ne_zero.mpr (hz a (Multiset.mem_cons_self a s))
    have hs : ∀ ζ ∈ s, z ≠ ζ := fun ζ hζ => hz ζ (Multiset.mem_cons_of_mem hζ)
    have hpe : (s.map (fun ζ => Polynomial.X - Polynomial.C ζ)).prod.eval z ≠ 0 := by
      rw [prod_multiset_eval]
      intro h0
      rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨ζ, hζ, hζ0⟩
      exact hs ζ hζ (sub_eq_zero.mp hζ0)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
      Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have h1 : (s.map (fun ζ => Polynomial.X - Polynomial.C ζ)).prod.eval z /
        ((z - a) * (s.map (fun ζ => Polynomial.X - Polynomial.C ζ)).prod.eval z) = (z - a)⁻¹ := by
      field_simp [ha, hpe]
    rw [add_div, h1, mul_div_mul_left _ _ ha, ih hs]

private lemma prod_multiset_self_inversive (s : Multiset ℂ) (hs : ∀ ζ ∈ s, ‖ζ‖ = 1)
    {z : ℂ} (hz : z ≠ 0) :
    z ^ s.card * star ((s.map (fun ζ => Polynomial.X - Polynomial.C ζ)).prod.eval (star z)⁻¹) =
      (s.map (fun ζ => -star ζ)).prod *
        (s.map (fun ζ => Polynomial.X - Polynomial.C ζ)).prod.eval z := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha1 : ‖a‖ = 1 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ ζ ∈ s, ‖ζ‖ = 1 := fun ζ hζ => hs ζ (Multiset.mem_cons_of_mem hζ)
    have ha_mul : star a * a = 1 := by
      rw [Complex.star_def, Complex.conj_mul', ha1]
      norm_num
    have hfac : z * star ((star z)⁻¹ - a) = (-star a) * (z - a) := by
      rw [star_sub, star_inv₀, star_star]
      calc z * (z⁻¹ - star a)
          = z * z⁻¹ - z * star a := by ring
        _ = 1 - z * star a := by rw [mul_inv_cancel₀ hz]
        _ = star a * a - z * star a := by rw [ha_mul]
        _ = (-star a) * (z - a) := by ring
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      star_mul']
    calc z ^ (s.card + 1) *
          (star ((star z)⁻¹ - a) *
            star ((s.map (fun ζ => Polynomial.X - Polynomial.C ζ)).prod.eval (star z)⁻¹))
        = (z * star ((star z)⁻¹ - a)) *
          (z ^ s.card *
            star ((s.map (fun ζ => Polynomial.X - Polynomial.C ζ)).prod.eval (star z)⁻¹)) := by
            rw [pow_succ]; ring
      _ = ((-star a) * (z - a)) *
          ((s.map (fun ζ => -star ζ)).prod *
            (s.map (fun ζ => Polynomial.X - Polynomial.C ζ)).prod.eval z) := by
            rw [hfac, ih hs']
      _ = (-star a * (s.map (fun ζ => -star ζ)).prod) *
          ((z - a) * (s.map (fun ζ => Polynomial.X - Polynomial.C ζ)).prod.eval z) := by ring

/-- Reverse conjugate polynomial `p^*(z) = ∑_{k=0}^d star(p.coeff (d - k)) z^k`. -/
private noncomputable def revPoly (d : ℕ) (p : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (d + 1), Polynomial.C (star (p.coeff (d - k))) * Polynomial.X ^ k

private lemma revPoly_coeff (d : ℕ) (p : ℂ[X]) {k : ℕ} (hk : k ≤ d) :
    (revPoly d p).coeff k = star (p.coeff (d - k)) := by
  unfold revPoly
  rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single k]
  · simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro j _ hjk
    simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hjk]
  · intro hk'
    exact (hk' (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim

private lemma revPoly_natDegree_le (d : ℕ) (p : ℂ[X]) : (revPoly d p).natDegree ≤ d := by
  unfold revPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le d, fun k hk => ?_⟩
  have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_X_pow_le k).trans hk_le)

private lemma revPoly_eval (d : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ d) {z : ℂ} (hz : z ≠ 0) :
    (revPoly d p).eval z = z ^ d * star (p.eval (star z)⁻¹) := by
  unfold revPoly
  rw [← Polynomial.coe_evalRingHom, map_sum]
  have hp_eq : p.eval (star z)⁻¹ =
      ∑ j ∈ Finset.range (d + 1), p.coeff j * ((star z)⁻¹) ^ j := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  rw [hp_eq, star_sum, Finset.mul_sum]
  have hreidx : ∑ k ∈ Finset.range (d + 1),
      (Polynomial.evalRingHom z) (Polynomial.C (star (p.coeff (d - k))) * Polynomial.X ^ k) =
      ∑ j ∈ Finset.range (d + 1),
        star (p.coeff j) * z ^ (d - j) := by
    rw [← Finset.sum_range_reflect (fun j => star (p.coeff j) * z ^ (d - j)) (d + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub1 : d + 1 - 1 - k = d - k := by omega
    have hsub2 : d - (d - k) = k := by omega
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, hsub1, hsub2]
  rw [hreidx]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [star_mul', star_pow, star_inv₀, star_star, inv_pow]
  have hpow : z ^ d * (z ^ j)⁻¹ = z ^ (d - j) := by
    have h1 : z ^ (d - j + j) * (z ^ j)⁻¹ = z ^ (d - j) := by
      rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero j hz), mul_one]
    rwa [Nat.sub_add_cancel hj_le] at h1
  calc star (p.coeff j) * z ^ (d - j)
      = star (p.coeff j) * (z ^ d * (z ^ j)⁻¹) := by rw [hpow]
    _ = z ^ d * (star (p.coeff j) * (z ^ j)⁻¹) := by ring

private lemma poly_eq_of_eval_ne_zero {p q : ℂ[X]} (h : ∀ z : ℂ, z ≠ 0 → p.eval z = q.eval z) :
    p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  let N := (p - q).natDegree + 1
  have hroots : ∀ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℂ) ∈ (p - q).roots := by
    intro k _
    rw [Polynomial.mem_roots hsub, Polynomial.IsRoot, Polynomial.eval_sub,
      h ((k + 1 : ℕ) : ℂ) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)), sub_self]
  have hcard : N + 1 ≤ (p - q).roots.card := by
    have hinj : Set.InjOn (fun k : ℕ => ((k + 1 : ℕ) : ℂ)) (Finset.range (N + 1)) := by
      intro a _ b _ hab
      have hab' : a + 1 = b + 1 := Nat.cast_injective hab
      omega
    have hsub_fin : (Finset.range (N + 1)).image (fun k : ℕ => ((k + 1 : ℕ) : ℂ)) ⊆
        (p - q).roots.toFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
      exact Multiset.mem_toFinset.mpr (hroots k hk)
    calc N + 1 = (Finset.range (N + 1)).card := (Finset.card_range _).symm
      _ = ((Finset.range (N + 1)).image (fun k : ℕ => ((k + 1 : ℕ) : ℂ))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (p - q).roots.toFinset.card := Finset.card_le_card hsub_fin
      _ ≤ (p - q).roots.card := Multiset.toFinset_card_le _
  have hdeg := Polynomial.card_roots' (p - q)
  omega

private lemma revPoly_X_sub_C_pow_mul {d m : ℕ} {ζ : ℂ} (hζ : ‖ζ‖ = 1) {H : ℂ[X]}
    (hH : H.natDegree ≤ d - m) (hm : m ≤ d) :
    revPoly d ((Polynomial.X - Polynomial.C ζ) ^ m * H) =
      Polynomial.C ((-star ζ) ^ m) * (Polynomial.X - Polynomial.C ζ) ^ m *
        revPoly (d - m) H := by
  have hdeg_prod : ((Polynomial.X - Polynomial.C ζ) ^ m * H).natDegree ≤ d := by
    calc ((Polynomial.X - Polynomial.C ζ) ^ m * H).natDegree
        ≤ ((Polynomial.X - Polynomial.C ζ) ^ m).natDegree + H.natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ m * (Polynomial.X - Polynomial.C ζ).natDegree + (d - m) := by
          gcongr; exact Polynomial.natDegree_pow_le
      _ = m + (d - m) := by simp
      _ = d := by omega
  have hζ_mul : star ζ * ζ = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hζ]; norm_num
  refine poly_eq_of_eval_ne_zero fun z hz => ?_
  rw [revPoly_eval d _ hdeg_prod hz]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, revPoly_eval (d - m) H hH hz, star_mul', star_pow]
  have hfac : z * star ((star z)⁻¹ - ζ) = (-star ζ) * (z - ζ) := by
    rw [star_sub, star_inv₀, star_star]
    calc z * (z⁻¹ - star ζ)
        = 1 - z * star ζ := by rw [mul_sub, mul_inv_cancel₀ hz]
      _ = star ζ * ζ - z * star ζ := by rw [hζ_mul]
      _ = (-star ζ) * (z - ζ) := by ring
  have hpow_split : z ^ d = z ^ m * z ^ (d - m) := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  calc z ^ d * (star ((star z)⁻¹ - ζ) ^ m * star (H.eval (star z)⁻¹))
      = (z * star ((star z)⁻¹ - ζ)) ^ m * (z ^ (d - m) * star (H.eval (star z)⁻¹)) := by
          rw [hpow_split, mul_pow]; ring
    _ = ((-star ζ) * (z - ζ)) ^ m * (z ^ (d - m) * star (H.eval (star z)⁻¹)) := by rw [hfac]
    _ = (-star ζ) ^ m * (z - ζ) ^ m * (z ^ (d - m) * star (H.eval (star z)⁻¹)) := by
          rw [mul_pow]

end Helpers

section SzegoAndBlaschke

/-- Szegő's inequality for a real-valued trigonometric polynomial `h(t) = u e^{-idt} Q(e^{2it})`
arising from a degree-`d` self-inversive polynomial `Q` with `|Q(e^{iθ})| ≤ 1`:
`h(t)² + (h'(t) / d)² ≤ 1` for all `t ∈ ℝ`. -/
private lemma szego_self_inversive {Q : ℂ[X]} {d : ℕ} (hd : 1 ≤ d) (hQdeg : Q.natDegree ≤ d)
    {u : ℂ}
    {h h' : ℝ → ℝ}
    (hv : ∀ t : ℝ, (h t : ℂ) =
      u * Complex.exp (-(Complex.I * (d : ℂ) * (t : ℂ))) *
        Q.eval (Complex.exp (2 * Complex.I * (t : ℂ))))
    (hderiv : ∀ t : ℝ, HasDerivAt h (h' t) t)
    (hbound : ∀ t : ℝ, |h t| ≤ 1) :
    ∀ t : ℝ, h t ^ 2 + (h' t / (d : ℝ)) ^ 2 ≤ 1 := by
  intro t₀
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  by_contra hgt
  push Not at hgt
  set M := Real.sqrt (h t₀ ^ 2 + (h' t₀ / (d : ℝ)) ^ 2)
  have hM_gt1 : 1 < M := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) hgt
  have hM_sq : M ^ 2 = h t₀ ^ 2 + (h' t₀ / (d : ℝ)) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hht₀_le1 : |h t₀| ≤ 1 := hbound t₀
  have hht₀_sq_le1 : h t₀ ^ 2 ≤ 1 := by
    nlinarith [abs_le.mp hht₀_le1]
  have hh'_ne : h' t₀ ≠ 0 := by
    intro h0
    rw [h0, zero_div, zero_pow (by norm_num), add_zero] at hgt
    linarith
  let M₁ := (1 + M) / 2
  have hM₁_gt1 : 1 < M₁ := by dsimp only [M₁]; linarith
  have hM₁_ltM : M₁ < M := by dsimp only [M₁]; linarith
  have hM₁_pos : 0 < M₁ := by linarith
  have hratio_lt1 : |h t₀ / M₁| < 1 := by
    rw [abs_div, abs_of_pos hM₁_pos, div_lt_one hM₁_pos]
    exact lt_of_le_of_lt hht₀_le1 hM₁_gt1
  have hratio_mem : h t₀ / M₁ ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hratio_lt1
  set φ₁ := Real.arccos (h t₀ / M₁)
  have hφ₁_pos : 0 < φ₁ := Real.arccos_pos.mpr hratio_mem.2
  have hφ₁_lt_pi : φ₁ < Real.pi := Real.arccos_lt_pi.mpr hratio_mem.1
  have hcos_φ₁ : Real.cos φ₁ = h t₀ / M₁ := Real.cos_arccos hratio_mem.1.le hratio_mem.2.le
  have hsin_φ₁ : Real.sin φ₁ = Real.sqrt (1 - (h t₀ / M₁) ^ 2) := Real.sin_arccos _
  have hsin_φ₁_pos : 0 < Real.sin φ₁ := Real.sin_pos_of_pos_of_lt_pi hφ₁_pos hφ₁_lt_pi
  have hM₁_sin : M₁ * Real.sin φ₁ = Real.sqrt (M₁ ^ 2 - h t₀ ^ 2) := by
    calc M₁ * Real.sin φ₁
        = Real.sqrt (M₁ ^ 2) * Real.sqrt (1 - (h t₀ / M₁) ^ 2) := by
          rw [hsin_φ₁, Real.sqrt_sq hM₁_pos.le]
      _ = Real.sqrt (M₁ ^ 2 * (1 - (h t₀ / M₁) ^ 2)) :=
          (Real.sqrt_mul (sq_nonneg M₁) _).symm
      _ = Real.sqrt (M₁ ^ 2 - h t₀ ^ 2) := by
          congr 1; field_simp [hM₁_pos.ne']
  have hM₁_sin_lt : M₁ * Real.sin φ₁ < |h' t₀| / (d : ℝ) := by
    rw [hM₁_sin]
    have hsq_lt : M₁ ^ 2 - h t₀ ^ 2 < (|h' t₀| / (d : ℝ)) ^ 2 := by
      rw [div_pow (|h' t₀|) (d : ℝ), sq_abs]
      rw [div_pow] at hM_sq
      have : M₁ ^ 2 < M ^ 2 := pow_lt_pow_left₀ hM₁_ltM hM₁_pos.le (by norm_num)
      linarith [hM_sq]
    have hrhs_nn : 0 ≤ |h' t₀| / (d : ℝ) := by positivity
    rw [← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_lt_sqrt (by nlinarith) hsq_lt
  set s : ℝ := if 0 < h' t₀ then -1 else 1
  set α₁ := (d : ℝ) * t₀ - s * φ₁
  let C₁ : ℝ → ℝ := fun t => M₁ * Real.cos ((d : ℝ) * t - α₁)
  let D₁ : ℝ → ℝ := fun t => C₁ t - h t
  have hD₁_deriv : ∀ t : ℝ,
      HasDerivAt D₁ (-M₁ * (d : ℝ) * Real.sin ((d : ℝ) * t - α₁) - h' t) t := by
    intro t
    have hlin : HasDerivAt (fun x : ℝ => (d : ℝ) * x - α₁) (d : ℝ) t := by
      simpa using ((hasDerivAt_id t).const_mul (d : ℝ)).sub_const α₁
    have hcos : HasDerivAt (fun x : ℝ => Real.cos ((d : ℝ) * x - α₁))
        (-Real.sin ((d : ℝ) * t - α₁) * (d : ℝ)) t := by
      change HasDerivAt (Real.cos ∘ fun x => (d : ℝ) * x - α₁) _ t
      exact (Real.hasDerivAt_cos _).comp t hlin
    have hC₁ : HasDerivAt C₁ (-M₁ * (d : ℝ) * Real.sin ((d : ℝ) * t - α₁)) t := by
      convert hcos.const_mul M₁ using 1
      ring
    exact hC₁.fun_sub (hderiv t)
  have hD₁_cont : Continuous D₁ :=
    continuous_iff_continuousAt.mpr fun t => (hD₁_deriv t).continuousAt
  have hD₁_t₀ : D₁ t₀ = 0 := by
    dsimp only [D₁, C₁]
    have harg : (d : ℝ) * t₀ - α₁ = s * φ₁ := by simp only [α₁]; ring
    rw [harg]
    have hcos_s : Real.cos (s * φ₁) = Real.cos φ₁ := by
      simp only [s]; split_ifs <;> simp
    rw [hcos_s, hcos_φ₁]
    field_simp [hM₁_pos.ne']
    ring
  let x : ℤ → ℝ := fun k => (α₁ + (k : ℝ) * Real.pi) / (d : ℝ)
  have hx_mono : ∀ a b : ℤ, a ≤ b → x a ≤ x b := fun a b hab => by
    dsimp only [x]
    rw [div_le_div_iff_of_pos_right hd_pos]
    have hcast : (a : ℝ) ≤ (b : ℝ) := Int.cast_le.mpr hab
    linarith [mul_le_mul_of_nonneg_right hcast Real.pi_pos.le]
  have hx_step : ∀ k : ℤ, x k < x (k + 1) := by
    intro k
    dsimp only [x]
    rw [div_lt_div_iff_of_pos_right hd_pos]
    push_cast
    linarith [Real.pi_pos]
  have hD₁_sign_even : ∀ k : ℤ, Even k → 0 < D₁ (x k) := by
    intro k hk
    dsimp only [D₁, C₁, x]
    have harg : (d : ℝ) * ((α₁ + (k : ℝ) * Real.pi) / (d : ℝ)) - α₁ = (k : ℝ) * Real.pi := by
      field_simp [hd_pos.ne']; ring
    rw [harg]
    obtain ⟨m, rfl⟩ := hk
    have hcos1 : Real.cos (((m + m : ℤ) : ℝ) * Real.pi) = 1 := by
      have : ((m + m : ℤ) : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [this, Real.cos_int_mul_two_pi]
    rw [hcos1, mul_one]
    have := (abs_le.mp (hbound ((α₁ + ((m + m : ℤ) : ℝ) * Real.pi) / (d : ℝ)))).2
    linarith
  have hD₁_sign_odd : ∀ k : ℤ, Odd k → D₁ (x k) < 0 := by
    intro k hk
    dsimp only [D₁, C₁, x]
    have harg : (d : ℝ) * ((α₁ + (k : ℝ) * Real.pi) / (d : ℝ)) - α₁ = (k : ℝ) * Real.pi := by
      field_simp [hd_pos.ne']; ring
    rw [harg]
    obtain ⟨m, rfl⟩ := hk
    have hcos1 : Real.cos (((2 * m + 1 : ℤ) : ℝ) * Real.pi) = -1 := by
      have : ((2 * m + 1 : ℤ) : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) + Real.pi := by
        push_cast; ring
      rw [this, Real.cos_add_pi, Real.cos_int_mul_two_pi]
    rw [hcos1, mul_neg_one]
    have := (abs_le.mp (hbound ((α₁ + ((2 * m + 1 : ℤ) : ℝ) * Real.pi) / (d : ℝ)))).1
    linarith
  -- Construct 3 distinct roots in `(x k₀, x (k₀ + 1))`
  let k₀ : ℤ := if 0 < h' t₀ then -1 else 0
  have h3roots : ∃ r₁ r₂ : ℝ,
      x k₀ < r₁ ∧ r₁ < t₀ ∧ t₀ < r₂ ∧ r₂ < x (k₀ + 1) ∧ D₁ r₁ = 0 ∧ D₁ r₂ = 0 := by
    by_cases hpos : 0 < h' t₀
    · have hs_eq : s = -1 := by simp only [s, hpos, ↓reduceIte]
      have hk₀_eq : k₀ = -1 := by simp only [k₀, hpos, ↓reduceIte]
      have ht₀_mem : t₀ ∈ Ioo (x k₀) (x (k₀ + 1)) := by
        rw [hk₀_eq]
        dsimp only [x]
        constructor
        · rw [div_lt_iff₀ hd_pos]
          simp only [α₁, hs_eq]; push_cast; linarith
        · rw [lt_div_iff₀ hd_pos]
          simp only [α₁, hs_eq]; push_cast; linarith
      have hd_neg : -M₁ * (d : ℝ) * Real.sin ((d : ℝ) * t₀ - α₁) - h' t₀ < 0 := by
        have harg : (d : ℝ) * t₀ - α₁ = -φ₁ := by simp only [α₁, hs_eq]; ring
        rw [harg, Real.sin_neg]
        have habs : |h' t₀| = h' t₀ := abs_of_pos hpos
        rw [habs, lt_div_iff₀ hd_pos] at hM₁_sin_lt
        linarith
      have hhas := hD₁_deriv t₀
      have htend := (hasDerivAt_iff_tendsto_slope.mp hhas).eventually
        (gt_mem_nhds hd_neg)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at htend
      obtain ⟨δ, hδ_pos, hδ⟩ := htend
      set δ' := min (δ / 2) (min ((t₀ - x k₀) / 2) ((x (k₀ + 1) - t₀) / 2))
      have hδ'_pos : 0 < δ' := lt_min (by linarith) (lt_min (by linarith [ht₀_mem.1])
        (by linarith [ht₀_mem.2]))
      have hδ'_lt : δ' < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hleft_mem : x k₀ < t₀ - δ' := by
        have : δ' ≤ (t₀ - x k₀) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        linarith [ht₀_mem.1]
      have hright_mem : t₀ + δ' < x (k₀ + 1) := by
        have : δ' ≤ (x (k₀ + 1) - t₀) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        linarith [ht₀_mem.2]
      have hD_left : 0 < D₁ (t₀ - δ') := by
        have hslope := hδ (show dist (t₀ - δ') t₀ < δ by
          rw [Real.dist_eq]; simpa [abs_of_pos hδ'_pos] using hδ'_lt)
          (show t₀ - δ' ≠ t₀ by linarith)
        rw [slope_def_field, hD₁_t₀, sub_zero, show t₀ - δ' - t₀ = -δ' by ring,
          div_neg_iff] at hslope
        rcases hslope with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · linarith
      have hD_right : D₁ (t₀ + δ') < 0 := by
        have hslope := hδ (show dist (t₀ + δ') t₀ < δ by
          rw [Real.dist_eq]; simpa [abs_of_pos hδ'_pos] using hδ'_lt)
          (show t₀ + δ' ≠ t₀ by linarith)
        rw [slope_def_field, hD₁_t₀, sub_zero, show t₀ + δ' - t₀ = δ' by ring,
          div_neg_iff] at hslope
        rcases hslope with ⟨_, h2⟩ | ⟨h1, _⟩
        · linarith
        · exact h1
      have hDx₀ : D₁ (x k₀) < 0 := hD₁_sign_odd k₀ (by rw [hk₀_eq]; exact ⟨-1, by norm_num⟩)
      have hDx₁ : 0 < D₁ (x (k₀ + 1)) :=
        hD₁_sign_even (k₀ + 1) (by rw [hk₀_eq]; exact ⟨0, by norm_num⟩)
      have h0L : (0 : ℝ) ∈ Icc (D₁ (x k₀)) (D₁ (t₀ - δ')) := ⟨hDx₀.le, hD_left.le⟩
      obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc hleft_mem.le hD₁_cont.continuousOn h0L
      have h0R : (0 : ℝ) ∈ Icc (D₁ (t₀ + δ')) (D₁ (x (k₀ + 1))) := ⟨hD_right.le, hDx₁.le⟩
      obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := intermediate_value_Icc hright_mem.le hD₁_cont.continuousOn h0R
      refine ⟨r₁, r₂, ?_, ?_, ?_, ?_, hr₁_eq, hr₂_eq⟩
      · exact lt_of_le_of_ne hr₁_mem.1 fun heq => by linarith [heq ▸ hr₁_eq]
      · exact lt_of_le_of_lt hr₁_mem.2 (by linarith)
      · exact lt_of_lt_of_le (by linarith) hr₂_mem.1
      · exact lt_of_le_of_ne hr₂_mem.2 fun heq => by linarith [heq ▸ hr₂_eq]
    · have hneg : h' t₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hh'_ne
      have hs_eq : s = 1 := by simp only [s, hpos, ↓reduceIte]
      have hk₀_eq : k₀ = 0 := by simp only [k₀, hpos, ↓reduceIte]
      have ht₀_mem : t₀ ∈ Ioo (x k₀) (x (k₀ + 1)) := by
        rw [hk₀_eq]
        dsimp only [x]
        constructor
        · rw [div_lt_iff₀ hd_pos]
          simp only [α₁, hs_eq]; push_cast; linarith
        · rw [lt_div_iff₀ hd_pos]
          simp only [α₁, hs_eq]; push_cast; linarith
      have hd_pos' : 0 < -M₁ * (d : ℝ) * Real.sin ((d : ℝ) * t₀ - α₁) - h' t₀ := by
        have harg : (d : ℝ) * t₀ - α₁ = φ₁ := by simp only [α₁, hs_eq]; ring
        rw [harg]
        have habs : |h' t₀| = -h' t₀ := abs_of_neg hneg
        rw [habs, lt_div_iff₀ hd_pos] at hM₁_sin_lt
        linarith
      have hhas := hD₁_deriv t₀
      have htend := (hasDerivAt_iff_tendsto_slope.mp hhas).eventually
        (lt_mem_nhds hd_pos')
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at htend
      obtain ⟨δ, hδ_pos, hδ⟩ := htend
      set δ' := min (δ / 2) (min ((t₀ - x k₀) / 2) ((x (k₀ + 1) - t₀) / 2))
      have hδ'_pos : 0 < δ' := lt_min (by linarith) (lt_min (by linarith [ht₀_mem.1])
        (by linarith [ht₀_mem.2]))
      have hδ'_lt : δ' < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hleft_mem : x k₀ < t₀ - δ' := by
        have : δ' ≤ (t₀ - x k₀) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        linarith [ht₀_mem.1]
      have hright_mem : t₀ + δ' < x (k₀ + 1) := by
        have : δ' ≤ (x (k₀ + 1) - t₀) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        linarith [ht₀_mem.2]
      have hD_left : D₁ (t₀ - δ') < 0 := by
        have hslope := hδ (show dist (t₀ - δ') t₀ < δ by
          rw [Real.dist_eq]; simpa [abs_of_pos hδ'_pos] using hδ'_lt)
          (show t₀ - δ' ≠ t₀ by linarith)
        rw [slope_def_field, hD₁_t₀, sub_zero, show t₀ - δ' - t₀ = -δ' by ring,
          div_pos_iff] at hslope
        rcases hslope with ⟨_, h2⟩ | ⟨h1, _⟩
        · linarith
        · exact h1
      have hD_right : 0 < D₁ (t₀ + δ') := by
        have hslope := hδ (show dist (t₀ + δ') t₀ < δ by
          rw [Real.dist_eq]; simpa [abs_of_pos hδ'_pos] using hδ'_lt)
          (show t₀ + δ' ≠ t₀ by linarith)
        rw [slope_def_field, hD₁_t₀, sub_zero, show t₀ + δ' - t₀ = δ' by ring,
          div_pos_iff] at hslope
        rcases hslope with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · linarith
      have hDx₀ : 0 < D₁ (x k₀) := hD₁_sign_even k₀ (by rw [hk₀_eq]; exact ⟨0, by norm_num⟩)
      have hDx₁ : D₁ (x (k₀ + 1)) < 0 :=
        hD₁_sign_odd (k₀ + 1) (by rw [hk₀_eq]; exact ⟨0, by norm_num⟩)
      have h0L : (0 : ℝ) ∈ Icc (D₁ (t₀ - δ')) (D₁ (x k₀)) := ⟨hD_left.le, hDx₀.le⟩
      obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc' hleft_mem.le hD₁_cont.continuousOn h0L
      have h0R : (0 : ℝ) ∈ Icc (D₁ (x (k₀ + 1))) (D₁ (t₀ + δ')) := ⟨hDx₁.le, hD_right.le⟩
      obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ :=
        intermediate_value_Icc' hright_mem.le hD₁_cont.continuousOn h0R
      refine ⟨r₁, r₂, ?_, ?_, ?_, ?_, hr₁_eq, hr₂_eq⟩
      · exact lt_of_le_of_ne hr₁_mem.1 fun heq => by linarith [heq ▸ hr₁_eq]
      · exact lt_of_le_of_lt hr₁_mem.2 (by linarith)
      · exact lt_of_lt_of_le (by linarith) hr₂_mem.1
      · exact lt_of_le_of_ne hr₂_mem.2 fun heq => by linarith [heq ▸ hr₂_eq]
  -- Construct 1 root in each remaining open interval `(x (k₀ + j), x (k₀ + j + 1))`.
  have hother : ∀ j : ℕ, 1 ≤ j → j < 2 * d →
      ∃ r : ℝ, r ∈ Ioo (x (k₀ + j)) (x (k₀ + j + 1)) ∧ D₁ r = 0 := by
    intro j _ _
    have hlt := hx_step (k₀ + (j : ℤ))
    rcases Int.even_or_odd (k₀ + (j : ℤ)) with hev | hodd
    · have hodd' : Odd (k₀ + (j : ℤ) + 1) := hev.add_one
      have h1 := hD₁_sign_even _ hev
      have h2 := hD₁_sign_odd _ hodd'
      obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc' hlt.le hD₁_cont.continuousOn ⟨h2.le, h1.le⟩
      exact ⟨r, ⟨lt_of_le_of_ne hr.1 fun e => by linarith [e ▸ hreq],
        lt_of_le_of_ne hr.2 fun e => by linarith [e ▸ hreq]⟩, hreq⟩
    · have hev' : Even (k₀ + (j : ℤ) + 1) := hodd.add_one
      have h1 := hD₁_sign_odd _ hodd
      have h2 := hD₁_sign_even _ hev'
      obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc hlt.le hD₁_cont.continuousOn ⟨h1.le, h2.le⟩
      exact ⟨r, ⟨lt_of_le_of_ne hr.1 fun e => by linarith [e ▸ hreq],
        lt_of_le_of_ne hr.2 fun e => by linarith [e ▸ hreq]⟩, hreq⟩
  obtain ⟨r₁, r₂, hr₁_lo, hr₁_hi, hr₂_lo, hr₂_hi, hD_r₁, hD_r₂⟩ := h3roots
  -- Assemble the `2 * d + 2` distinct real roots inside `[x k₀, x k₀ + 2π)`
  let otherRoots : Finset ℝ := (Finset.Ico 1 (2 * d)).attach.image fun j =>
    (hother j.1 (Finset.mem_Ico.mp j.2).1 (Finset.mem_Ico.mp j.2).2).choose
  have hother_card : otherRoots.card = 2 * d - 1 := by
    have hinj : Set.InjOn (fun j : {j // j ∈ Finset.Ico 1 (2 * d)} =>
        (hother j.1 (Finset.mem_Ico.mp j.2).1 (Finset.mem_Ico.mp j.2).2).choose)
        (Finset.Ico 1 (2 * d)).attach := by
      intro a _ b _ hab
      dsimp only at hab
      have ha := (hother a.1 (Finset.mem_Ico.mp a.2).1 (Finset.mem_Ico.mp a.2).2).choose_spec.1
      have hb := (hother b.1 (Finset.mem_Ico.mp b.2).1 (Finset.mem_Ico.mp b.2).2).choose_spec.1
      rw [hab] at ha
      apply Subtype.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : x (k₀ + (a.1 : ℤ) + 1) ≤ x (k₀ + (b.1 : ℤ)) := hx_mono _ _ (by omega)
        linarith [ha.2, hb.1]
      · have hle : x (k₀ + (b.1 : ℤ) + 1) ≤ x (k₀ + (a.1 : ℤ)) := hx_mono _ _ (by omega)
        linarith [hb.2, ha.1]
    rw [Finset.card_image_of_injOn hinj, Finset.card_attach, Nat.card_Ico]
  have hother_gt : ∀ r ∈ otherRoots, x (k₀ + 1) < r := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
    have hj1 : 1 ≤ j.1 := (Finset.mem_Ico.mp j.2).1
    have hmem := (hother j.1 hj1 (Finset.mem_Ico.mp j.2).2).choose_spec.1
    have hle : x (k₀ + 1) ≤ x (k₀ + (j.1 : ℤ)) := hx_mono _ _ (by omega)
    exact lt_of_le_of_lt hle hmem.1
  let allRoots : Finset ℝ := insert r₁ (insert t₀ (insert r₂ otherRoots))
  have hall_card : allRoots.card = 2 * d + 2 := by
    have hr₂_not : r₂ ∉ otherRoots := fun h => by linarith [hother_gt r₂ h]
    have ht₀_not : t₀ ∉ insert r₂ otherRoots := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨by linarith, fun h => by linarith [hother_gt t₀ h]⟩
    have hr₁_not : r₁ ∉ insert t₀ (insert r₂ otherRoots) := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨by linarith, by linarith, fun h => by linarith [hother_gt r₁ h]⟩
    rw [Finset.card_insert_of_notMem hr₁_not, Finset.card_insert_of_notMem ht₀_not,
      Finset.card_insert_of_notMem hr₂_not, hother_card]
    omega
  have hall_mem_Ico : ∀ r ∈ allRoots, r ∈ Set.Ico (x k₀) (x k₀ + 2 * Real.pi) := by
    have hx_end : x (k₀ + (2 * d : ℕ)) = x k₀ + 2 * Real.pi := by
      dsimp only [x]; push_cast; field_simp [hd_pos.ne']; ring
    have hx1_le : x (k₀ + 1) ≤ x (k₀ + (2 * d : ℕ)) := hx_mono _ _ (by omega)
    intro r hr
    simp only [allRoots, Finset.mem_insert] at hr
    rcases hr with rfl | rfl | rfl | hr'
    · exact ⟨hr₁_lo.le, lt_of_lt_of_le (lt_trans hr₁_hi (lt_trans hr₂_lo hr₂_hi))
        (hx_end ▸ hx1_le)⟩
    · exact ⟨(lt_trans hr₁_lo hr₁_hi).le, lt_of_lt_of_le (lt_trans hr₂_lo hr₂_hi)
        (hx_end ▸ hx1_le)⟩
    · exact ⟨(lt_trans hr₁_lo (lt_trans hr₁_hi hr₂_lo)).le, lt_of_lt_of_le hr₂_hi
        (hx_end ▸ hx1_le)⟩
    · rcases Finset.mem_image.mp hr' with ⟨j, _, rfl⟩
      have hj := Finset.mem_Ico.mp j.2
      have hmem := (hother j.1 hj.1 hj.2).choose_spec.1
      have hlo : x k₀ ≤ x (k₀ + (j.1 : ℤ)) := hx_mono _ _ (by omega)
      have hhi : x (k₀ + (j.1 : ℤ) + 1) ≤ x k₀ + 2 * Real.pi := by
        rw [← hx_end]; exact hx_mono _ _ (by omega)
      exact ⟨le_trans hlo hmem.1.le, lt_of_lt_of_le hmem.2 hhi⟩
  have hall_zero : ∀ r ∈ allRoots, D₁ r = 0 := by
    intro r hr
    simp only [allRoots, Finset.mem_insert] at hr
    rcases hr with rfl | rfl | rfl | hr'
    · exact hD_r₁
    · exact hD₁_t₀
    · exact hD_r₂
    · rcases Finset.mem_image.mp hr' with ⟨j, _, rfl⟩
      exact (hother j.1 (Finset.mem_Ico.mp j.2).1 (Finset.mem_Ico.mp j.2).2).choose_spec.2
  -- Realize `e^{idt} D₁(t)` as a polynomial `R₁(e^{it})` of degree `≤ 2 * d`
  let R₁ : ℂ[X] :=
    Polynomial.C (((M₁ / 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (α₁ : ℂ)))) *
        Polynomial.X ^ (2 * d) +
      Polynomial.C (((M₁ / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (α₁ : ℂ))) -
      Polynomial.C u * Q.comp (Polynomial.X ^ 2)
  have hR₁_eval : ∀ t : ℝ,
      R₁.eval (Complex.exp (Complex.I * (t : ℂ))) =
        Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) * (D₁ t : ℂ) := by
    intro t
    have hQcomp : (Q.comp (Polynomial.X ^ 2)).eval (Complex.exp (Complex.I * (t : ℂ))) =
        Q.eval (Complex.exp (2 * Complex.I * (t : ℂ))) := by
      rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, ← Complex.exp_nat_mul]
      congr 2; push_cast; ring
    have hpow2d : Complex.exp (Complex.I * (t : ℂ)) ^ (2 * d) =
        Complex.exp (2 * Complex.I * (d : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hcos_eq : (C₁ t : ℂ) =
        ((M₁ / 2 : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((d : ℂ) * (t : ℂ) - (α₁ : ℂ))) +
            Complex.exp (-(Complex.I * ((d : ℂ) * (t : ℂ) - (α₁ : ℂ))))) := by
      dsimp only [C₁]
      rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
      push_cast
      have he1 : ((d : ℂ) * (t : ℂ) - (α₁ : ℂ)) * Complex.I =
          Complex.I * ((d : ℂ) * (t : ℂ) - (α₁ : ℂ)) := by ring
      have he2 : -((d : ℂ) * (t : ℂ) - (α₁ : ℂ)) * Complex.I =
          -(Complex.I * ((d : ℂ) * (t : ℂ) - (α₁ : ℂ))) := by ring
      rw [he1, he2]; ring
    have huQ : u * Q.eval (Complex.exp (2 * Complex.I * (t : ℂ))) =
        Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) * (h t : ℂ) := by
      rw [hv t]
      have hcancel : Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) *
          Complex.exp (-(Complex.I * (d : ℂ) * (t : ℂ))) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      calc u * Q.eval (Complex.exp (2 * Complex.I * (t : ℂ)))
          = 1 * (u * Q.eval (Complex.exp (2 * Complex.I * (t : ℂ)))) := (one_mul _).symm
        _ = (Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) *
            Complex.exp (-(Complex.I * (d : ℂ) * (t : ℂ)))) *
            (u * Q.eval (Complex.exp (2 * Complex.I * (t : ℂ)))) := by rw [hcancel]
        _ = Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) *
            (u * Complex.exp (-(Complex.I * (d : ℂ) * (t : ℂ))) *
              Q.eval (Complex.exp (2 * Complex.I * (t : ℂ)))) := by ring
    dsimp only [R₁]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, hQcomp, hpow2d, huQ]
    rw [show (D₁ t : ℂ) = (C₁ t : ℂ) - (h t : ℂ) by simp [D₁], hcos_eq, mul_sub]
    congr 1
    rw [mul_add, mul_add]
    have hterm1 : ((M₁ / 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (α₁ : ℂ))) *
        Complex.exp (2 * Complex.I * (d : ℂ) * (t : ℂ)) =
        Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) *
          (((M₁ / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((d : ℂ) * (t : ℂ) - (α₁ : ℂ)))) := by
      rw [mul_assoc, ← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
      congr 2; ring
    have hterm2 : ((M₁ / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (α₁ : ℂ)) =
        Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) *
          (((M₁ / 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * ((d : ℂ) * (t : ℂ) - (α₁ : ℂ))))) := by
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2; ring
    rw [hterm1, hterm2]
  have hR₁_ne : R₁ ≠ 0 := by
    intro h0
    have hval := hR₁_eval (x 0)
    rw [h0, Polynomial.eval_zero] at hval
    have hDx0 : D₁ (x 0) ≠ 0 := (hD₁_sign_even 0 ⟨0, by norm_num⟩).ne'
    have hne : Complex.exp (Complex.I * (d : ℂ) * (x 0 : ℂ)) * (D₁ (x 0) : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hDx0)
    exact hne hval.symm
  have hR₁_deg : R₁.natDegree ≤ 2 * d := by
    dsimp only [R₁]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
      · exact (Polynomial.natDegree_C _).le.trans (Nat.zero_le _)
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
      exact (Nat.mul_le_mul_right 2 hQdeg).trans (by rw [mul_comm])
  have hroot_card : 2 * d + 2 ≤ R₁.roots.card := by
    let img := allRoots.image (fun r : ℝ => Complex.exp (Complex.I * (r : ℂ)))
    have hinj : Set.InjOn (fun r : ℝ => Complex.exp (Complex.I * (r : ℂ))) allRoots :=
      exp_I_mul_injOn.mono fun r hr => hall_mem_Ico r hr
    have hsub : img ⊆ R₁.roots.toFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨r, hr, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hR₁_ne, Polynomial.IsRoot, hR₁_eval,
        hall_zero r hr, Complex.ofReal_zero, mul_zero]
    calc 2 * d + 2 = allRoots.card := hall_card.symm
      _ = img.card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ R₁.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ R₁.roots.card := Multiset.toFinset_card_le _
  have hle := Polynomial.card_roots' R₁
  omega

/-- The circle integral of `|(1 + e^{iφ})/2|` over `[0, 2π]` equals `4`. -/
private lemma integral_norm_one_add_exp_div_two :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖(1 + Complex.exp (Complex.I * (φ : ℂ))) / 2‖ = 4 := by
  have hnorm_eq : ∀ φ : ℝ,
      ‖(1 + Complex.exp (Complex.I * (φ : ℂ))) / 2‖ = |Real.cos (φ / 2)| := by
    intro φ
    have h1 : (1 + Complex.exp (Complex.I * (φ : ℂ))) / 2 =
        Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) * (Real.cos (φ / 2) : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos]
      push_cast
      have hmul1 : Complex.exp (Complex.I * ((φ : ℂ) / 2)) *
          Complex.exp (((φ : ℂ) / 2) * Complex.I) = Complex.exp (Complex.I * (φ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      have hmul2 : Complex.exp (Complex.I * ((φ : ℂ) / 2)) *
          Complex.exp (-((φ : ℂ) / 2) * Complex.I) = 1 := by
        rw [← Complex.exp_add, show Complex.I * ((φ : ℂ) / 2) + -((φ : ℂ) / 2) * Complex.I = 0
          by ring, Complex.exp_zero]
      rw [mul_div_assoc', mul_add, hmul1, hmul2]
      ring
    rw [h1, norm_mul, norm_exp_I_mul_real, one_mul, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [hnorm_eq]
  have hcont : Continuous (fun φ : ℝ => |Real.cos (φ / 2)|) :=
    continuous_abs.comp (Real.continuous_cos.comp (continuous_id.div_const 2))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (b := Real.pi) (hcont.intervalIntegrable 0 Real.pi)
    (hcont.intervalIntegrable Real.pi (2 * Real.pi))]
  have hI1 : ∫ φ in (0 : ℝ)..Real.pi, |Real.cos (φ / 2)| = 2 := by
    have hcongr : ∀ φ ∈ Set.uIcc (0 : ℝ) Real.pi, |Real.cos (φ / 2)| = Real.cos (φ / 2) := by
      intro φ hφ
      rw [Set.uIcc_of_le Real.pi_pos.le] at hφ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩)
    rw [intervalIntegral.integral_congr hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun φ : ℝ => 2 * Real.sin (φ / 2))
      (f' := fun φ : ℝ => Real.cos (φ / 2))
      (a := 0) (b := Real.pi)
      (fun φ _ => by
        have hlin : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) φ := by
          simpa using (hasDerivAt_id φ).div_const (2 : ℝ)
        have hsin : HasDerivAt (fun x : ℝ => Real.sin (x / 2)) (Real.cos (φ / 2) * (1 / 2)) φ := by
          change HasDerivAt (Real.sin ∘ fun x => x / 2) _ φ
          exact (Real.hasDerivAt_sin (φ / 2)).comp φ hlin
        convert hsin.const_mul 2 using 1
        ring)
      ((Real.continuous_cos.comp (continuous_id.div_const 2)).intervalIntegrable _ _)
    rw [hftc]
    simp [Real.sin_pi_div_two]
  have hI2 : ∫ φ in Real.pi..(2 * Real.pi), |Real.cos (φ / 2)| = 2 := by
    have hcongr : ∀ φ ∈ Set.uIcc Real.pi (2 * Real.pi),
        |Real.cos (φ / 2)| = -Real.cos (φ / 2) := by
      intro φ hφ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hφ
      have hnonpos : Real.cos (φ / 2) ≤ 0 := by
        have hshift : Real.cos (φ / 2) = -Real.cos (φ / 2 - Real.pi) := by
          rw [Real.cos_sub_pi, neg_neg]
        rw [hshift]
        have hnn : 0 ≤ Real.cos (φ / 2 - Real.pi) :=
          Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩
        linarith
      exact abs_of_nonpos hnonpos
    rw [intervalIntegral.integral_congr hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun φ : ℝ => -(2 * Real.sin (φ / 2)))
      (f' := fun φ : ℝ => -Real.cos (φ / 2))
      (a := Real.pi) (b := 2 * Real.pi)
      (fun φ _ => by
        have hlin : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) φ := by
          simpa using (hasDerivAt_id φ).div_const (2 : ℝ)
        have hsin : HasDerivAt (fun x : ℝ => Real.sin (x / 2)) (Real.cos (φ / 2) * (1 / 2)) φ := by
          change HasDerivAt (Real.sin ∘ fun x => x / 2) _ φ
          exact (Real.hasDerivAt_sin (φ / 2)).comp φ hlin
        convert (hsin.const_mul 2).neg using 1
        ring)
      ((Real.continuous_cos.comp (continuous_id.div_const 2)).neg.intervalIntegrable _ _)
    rw [hftc, show 2 * Real.pi / 2 = Real.pi by ring]
    simp [Real.sin_pi_div_two]
  linarith

/-- For a holomorphic function `w` on the closed unit disk with `w 0 = 0` and `|w(e^{iθ})| = 1`,
every nonzero integer power `w(e^{iθ})^k` has zero integral over `[0, 2π]`. -/
private lemma integral_inner_zpow_eq_zero {w : ℂ → ℂ}
    (hw_diff : DiffContOnCl ℂ w (Metric.ball 0 1))
    (hw0 : w 0 = 0)
    (hw_unit : ∀ θ : ℝ, ‖w (Complex.exp (Complex.I * (θ : ℂ)))‖ = 1)
    {k : ℤ} (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (w (Complex.exp (Complex.I * (θ : ℂ)))) ^ k = 0 := by
  have hpos_pow : ∀ m : ℕ, 1 ≤ m →
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (w (Complex.exp (Complex.I * (θ : ℂ)))) ^ m = 0 := by
    intro m hm
    have hdiff_m : DiffContOnCl ℂ (fun z => w z ^ m) (Metric.ball 0 1) :=
      ⟨hw_diff.differentiableOn.pow m, hw_diff.continuousOn.pow m⟩
    have hcauchy := hdiff_m.circleIntegral_sub_inv_smul (w := 0) (by simp)
    rw [hw0, zero_pow (by omega), smul_zero] at hcauchy
    -- Unfold `circleIntegral` on `C(0, 1)`
    rw [circleIntegral] at hcauchy
    have hintegrand : ∀ θ : ℝ,
        deriv (circleMap 0 1) θ • ((circleMap 0 1 θ - 0)⁻¹ • w (circleMap 0 1 θ) ^ m) =
          Complex.I * (w (Complex.exp (Complex.I * (θ : ℂ))) ^ m) := by
      intro θ
      rw [deriv_circleMap, circleMap, zero_add, Complex.ofReal_one, one_mul, sub_zero,
        smul_eq_mul, smul_eq_mul, mul_comm (θ : ℂ) Complex.I]
      have hne : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
      calc Complex.exp (Complex.I * (θ : ℂ)) * Complex.I *
            ((Complex.exp (Complex.I * (θ : ℂ)))⁻¹ * w (Complex.exp (Complex.I * (θ : ℂ))) ^ m)
          = Complex.I * ((Complex.exp (Complex.I * (θ : ℂ)) *
              (Complex.exp (Complex.I * (θ : ℂ)))⁻¹) *
              w (Complex.exp (Complex.I * (θ : ℂ))) ^ m) := by ring
        _ = Complex.I * (w (Complex.exp (Complex.I * (θ : ℂ))) ^ m) := by
            rw [mul_inv_cancel₀ hne, one_mul]
    simp_rw [hintegrand] at hcauchy
    rw [intervalIntegral.integral_const_mul] at hcauchy
    exact (mul_eq_zero.mp hcauchy).resolve_left Complex.I_ne_zero
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat (le_of_lt hneg)
    have hm1 : 1 ≤ m := by omega
    have hconj : ∀ θ : ℝ,
        (w (Complex.exp (Complex.I * (θ : ℂ)))) ^ k =
          star ((w (Complex.exp (Complex.I * (θ : ℂ)))) ^ m) := by
      intro θ
      rw [hm, zpow_neg, zpow_natCast]
      have hnorm : ‖w (Complex.exp (Complex.I * (θ : ℂ))) ^ m‖ = 1 := by
        rw [norm_pow, hw_unit θ, one_pow]
      have hmul : star (w (Complex.exp (Complex.I * (θ : ℂ))) ^ m) *
          w (Complex.exp (Complex.I * (θ : ℂ))) ^ m = 1 := by
        rw [Complex.star_def, Complex.conj_mul', hnorm]; norm_num
      have hne : w (Complex.exp (Complex.I * (θ : ℂ))) ^ m ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
      exact (eq_inv_of_mul_eq_one_left hmul).symm
    simp_rw [hconj]
    have hw_cont : Continuous (fun θ : ℝ => w (Complex.exp (Complex.I * (θ : ℂ)))) := by
      refine hw_diff.continuousOn.comp_continuous
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)) fun θ => ?_
      rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right,
        norm_exp_I_mul_real]
    have hstar : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          star ((w (Complex.exp (Complex.I * (θ : ℂ)))) ^ m) =
        star (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (w (Complex.exp (Complex.I * (θ : ℂ)))) ^ m) := by
      simpa [Complex.star_def] using
        Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
          ((hw_cont.pow m).intervalIntegrable (0 : ℝ) (2 * Real.pi))
    rw [hstar, hpos_pow m hm1, star_zero]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hpos.le
    have hm1 : 1 ≤ m := by omega
    simpa only [zpow_natCast] using hpos_pow m hm1

/-- If `w` is holomorphic on the closed unit disk with `w 0 = 0` and `|w(e^{iθ})| = 1`, then
`∫_0^{2π} |(1 + w(e^{iθ})) / 2| dθ ≤ 4`. -/
private lemma integral_norm_one_add_inner_div_two_le_four {w : ℂ → ℂ}
    (hw_diff : DiffContOnCl ℂ w (Metric.ball 0 1))
    (hw0 : w 0 = 0)
    (hw_unit : ∀ θ : ℝ, ‖w (Complex.exp (Complex.I * (θ : ℂ)))‖ = 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖(1 + w (Complex.exp (Complex.I * (θ : ℂ)))) / 2‖ ≤ 4 := by
  let F : ℝ → ℂ := fun φ => ((‖(1 + Complex.exp (Complex.I * (φ : ℂ))) / 2‖ : ℝ) : ℂ)
  have hF_per : Function.Periodic F (2 * Real.pi) := by
    intro φ
    dsimp only [F]
    have hexp : Complex.exp (Complex.I * ((φ + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (φ : ℂ)) := by
      rw [Complex.ofReal_add, mul_add, Complex.exp_add]
      have h2pi : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
        rw [mul_comm]; push_cast; exact Complex.exp_two_pi_mul_I
      rw [h2pi, mul_one]
    rw [hexp]
  have hF_cont : Continuous F := by
    refine Complex.continuous_ofReal.comp ?_
    refine continuous_norm.comp ?_
    exact (continuous_const.add (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).div_const 2
  have hF_coeff0 : fourierCoeffOn Real.two_pi_pos F 0 = ((2 / Real.pi : ℝ) : ℂ) := by
    rw [fourierCoeffOn_eq_integral]
    simp only [neg_zero, fourier_zero, one_smul, sub_zero, real_smul]
    have hint : ∫ x in (0 : ℝ)..(2 * Real.pi), F x = (4 : ℂ) := by
      dsimp only [F]
      rw [intervalIntegral.integral_ofReal, integral_norm_one_add_exp_div_two]
      norm_num
    rw [hint]
    push_cast
    field_simp [Real.pi_ne_zero]
    ring
  have hfejer := fejer hF_per hF_cont
  have hw_cont : Continuous (fun θ : ℝ => w (Complex.exp (Complex.I * (θ : ℂ)))) := by
    refine hw_diff.continuousOn.comp_continuous
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)) fun θ => ?_
    rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right,
      norm_exp_I_mul_real]
  have hw_ne : ∀ θ : ℝ, w (Complex.exp (Complex.I * (θ : ℂ))) ≠ 0 := by
    intro θ h0
    have := hw_unit θ
    rw [h0, norm_zero] at this
    norm_num at this
  -- For any `ε > 0`, bound the integral by `4 + 2π ε` using Fejér uniform convergence
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / (2 * Real.pi) := div_pos hε Real.two_pi_pos
  have hev := (Metric.tendstoUniformly_iff.mp hfejer) (ε / (2 * Real.pi)) hε'
  obtain ⟨N, hN⟩ := hev.exists
  -- Replace `exp(I * n * arg(w(e^{iθ})))` by `w(e^{iθ})^n` in the Cesàro mean
  let gN : ℝ → ℂ := fun θ =>
    (∑ k ∈ Finset.range (N + 1),
      ∑ n ∈ Finset.Icc (-(k : ℤ)) k,
        fourierCoeffOn Real.two_pi_pos F n *
          (w (Complex.exp (Complex.I * (θ : ℂ)))) ^ n) / (N + 1 : ℂ)
  have hgN_eq : ∀ θ : ℝ,
      gN θ = fourierCesaroMean F N (Complex.arg (w (Complex.exp (Complex.I * (θ : ℂ))))) := by
    intro θ
    dsimp only [gN, fourierCesaroMean, fourierPartialSum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
    congr 1
    have harg : Complex.exp (Complex.I * (Complex.arg (w (Complex.exp (Complex.I * (θ : ℂ)))) : ℂ))
        = w (Complex.exp (Complex.I * (θ : ℂ))) := by
      have h := Complex.norm_mul_exp_arg_mul_I (w (Complex.exp (Complex.I * (θ : ℂ))))
      rw [hw_unit θ, Complex.ofReal_one, one_mul] at h
      rwa [mul_comm Complex.I (Complex.arg _ : ℂ)]
    rw [show Complex.I * (n : ℂ) * (Complex.arg (w (Complex.exp (Complex.I * (θ : ℂ)))) : ℂ) =
        (n : ℂ) * (Complex.I * (Complex.arg (w (Complex.exp (Complex.I * (θ : ℂ)))) : ℂ)) by ring,
      Complex.exp_int_mul, harg]
  have hgN_cont : Continuous gN := by
    refine Continuous.div_const ?_ _
    refine continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun n _ => ?_
    exact continuous_const.mul (hw_cont.zpow₀ n fun θ => Or.inl (hw_ne θ))
  have hgN_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), gN θ = (4 : ℂ) := by
    dsimp only [gN]
    rw [intervalIntegral.integral_div]
    have hsum_k : ∀ k ∈ Finset.range (N + 1),
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (∑ n ∈ Finset.Icc (-(k : ℤ)) k,
            fourierCoeffOn Real.two_pi_pos F n *
              (w (Complex.exp (Complex.I * (θ : ℂ)))) ^ n) = (4 : ℂ) := by
      intro k _
      rw [intervalIntegral.integral_finsetSum
        (f := fun n θ => fourierCoeffOn Real.two_pi_pos F n *
          (w (Complex.exp (Complex.I * (θ : ℂ)))) ^ n)
        (fun n _ => (continuous_const.mul
          (hw_cont.zpow₀ n fun θ => Or.inl (hw_ne θ))).intervalIntegrable _ _)]
      rw [Finset.sum_eq_single (0 : ℤ)]
      · simp only [zpow_zero, mul_one, intervalIntegral.integral_const, sub_zero, real_smul,
          hF_coeff0]
        push_cast
        field_simp [Real.pi_ne_zero]
        ring
      · intro n _ hn0
        rw [intervalIntegral.integral_const_mul,
          integral_inner_zpow_eq_zero hw_diff hw0 hw_unit hn0, mul_zero]
      · intro h0
        exact (h0 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim
    rw [intervalIntegral.integral_finsetSum
      (f := fun (k : ℕ) (θ : ℝ) => ∑ n ∈ Finset.Icc (-(k : ℤ)) k,
        fourierCoeffOn Real.two_pi_pos F n * (w (Complex.exp (Complex.I * (θ : ℂ)))) ^ n)
      (fun k _ => (continuous_finsetSum _ fun n _ =>
        continuous_const.mul (hw_cont.zpow₀ n fun θ => Or.inl (hw_ne θ))).intervalIntegrable _ _)]
    rw [Finset.sum_congr rfl hsum_k, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hN1 : (N + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    push_cast
    field_simp [hN1]
  have hpointwise : ∀ θ : ℝ,
      ‖(1 + w (Complex.exp (Complex.I * (θ : ℂ)))) / 2‖ ≤
        (gN θ).re + ε / (2 * Real.pi) := by
    intro θ
    set φ := Complex.arg (w (Complex.exp (Complex.I * (θ : ℂ))))
    have harg : Complex.exp (Complex.I * (φ : ℂ)) = w (Complex.exp (Complex.I * (θ : ℂ))) := by
      have h := Complex.norm_mul_exp_arg_mul_I (w (Complex.exp (Complex.I * (θ : ℂ))))
      rw [hw_unit θ, Complex.ofReal_one, one_mul] at h
      rwa [mul_comm Complex.I (φ : ℂ)]
    have hdist : ‖F φ - fourierCesaroMean F N φ‖ < ε / (2 * Real.pi) := by
      simpa only [dist_eq_norm] using hN φ
    have hre : (F φ).re - (fourierCesaroMean F N φ).re ≤ ‖F φ - fourierCesaroMean F N φ‖ := by
      have := Complex.re_le_norm (F φ - fourierCesaroMean F N φ)
      simpa only [Complex.sub_re] using this
    have hF_re : (F φ).re = ‖(1 + w (Complex.exp (Complex.I * (θ : ℂ)))) / 2‖ := by
      dsimp only [F]
      rw [Complex.ofReal_re, harg]
    rw [hgN_eq θ]
    linarith
  have hLHS_cont : Continuous (fun θ : ℝ => ‖(1 + w (Complex.exp (Complex.I * (θ : ℂ)))) / 2‖) :=
    continuous_norm.comp ((continuous_const.add hw_cont).div_const 2)
  have hRHS_cont : Continuous (fun θ : ℝ => (gN θ).re + ε / (2 * Real.pi)) :=
    (Complex.continuous_re.comp hgN_cont).add continuous_const
  have hRHS_val : ∫ θ in (0 : ℝ)..(2 * Real.pi), ((gN θ).re + ε / (2 * Real.pi)) = 4 + ε := by
    rw [intervalIntegral.integral_add
      (f := fun θ => (gN θ).re) (g := fun _ => ε / (2 * Real.pi))
      ((Complex.continuous_re.comp hgN_cont).intervalIntegrable _ _)
      intervalIntegrable_const]
    have hre_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), (gN θ).re = 4 := by
      have h := Complex.reCLM.intervalIntegral_comp_comm
        (hgN_cont.intervalIntegrable (μ := volume) (0 : ℝ) (2 * Real.pi))
      have hre_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi), (gN θ).re) =
          (∫ θ in (0 : ℝ)..(2 * Real.pi), gN θ).re := by
        simpa [Complex.reCLM_apply] using h
      rw [hre_eq, hgN_int]
      norm_num
    rw [hre_int, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
  calc ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖(1 + w (Complex.exp (Complex.I * (θ : ℂ)))) / 2‖
      ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ((gN θ).re + ε / (2 * Real.pi)) :=
        intervalIntegral.integral_mono_on Real.two_pi_pos.le
          (hLHS_cont.intervalIntegrable _ _) (hRHS_cont.intervalIntegrable _ _)
          fun θ _ => hpointwise θ
    _ = 4 + ε := hRHS_val

end SzegoAndBlaschke

section MainTheorem

/-- The trigonometric polynomial `f(θ) = ∑_{k=0}^n c_k e^{ikθ}` as a function of `θ : ℂ`. -/
noncomputable def trigPoly (n : ℕ) (c : ℕ → ℂ) (θ : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), c k * Complex.exp (Complex.I * k * θ)

/-- **Saff–Sheil-Small theorem (Erdős Problem #225):**
if `f(θ) = ∑_{k=0}^n c_k e^{ikθ}` has at least one complex root, all of its complex roots are real,
and `|f(θ)| ≤ 1` for all `θ ∈ [0, 2π]`, then `∫_0^{2π} |f(θ)| dθ ≤ 4`. -/
public theorem realRootedTrigPolynomialIntegralLeFour
    (n : ℕ) (c : ℕ → ℂ)
    (hroot : ∃ θ : ℂ, trigPoly n c θ = 0)
    (hreal : ∀ θ : ℂ, trigPoly n c θ = 0 → θ.im = 0)
    (hbound : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖trigPoly n c θ‖ ≤ 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖trigPoly n c θ‖ ≤ 4 := by
  let P : ℂ[X] := ∑ k ∈ Finset.range (n + 1), Polynomial.C (c k) * Polynomial.X ^ k
  have hP_eval : ∀ θ : ℂ, P.eval (Complex.exp (Complex.I * θ)) = trigPoly n c θ := by
    intro θ
    dsimp only [P, trigPoly]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, ← Complex.exp_nat_mul]
    congr 2; ring
  have hP_ne : P ≠ 0 := by
    intro h0
    have hI : trigPoly n c Complex.I = 0 := by
      rw [← hP_eval, h0, Polynomial.eval_zero]
    have him := hreal Complex.I hI
    simp at him
  -- Split `P` over `ℂ` and separate zeros at `0` from nonzero zeros
  obtain ⟨s, hs⟩ := Polynomial.splits_iff_exists_multiset.mp (IsAlgClosed.splits P)
  set a := P.leadingCoeff
  have ha_ne : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  let s0 := s.filter (· = 0)
  let r := s.filter (· ≠ 0)
  have hs_split : s = s0 + r := (Multiset.filter_add_not (· = 0) s).symm
  let Q : ℂ[X] := Polynomial.C a * (r.map (fun ζ => Polynomial.X - Polynomial.C ζ)).prod
  have hP_fac : P = Polynomial.X ^ s0.card * Q := by
    have hs0_prod : (s0.map (fun ζ => Polynomial.X - Polynomial.C ζ)).prod =
        Polynomial.X ^ s0.card := by
      have hmap : s0.map (fun ζ => Polynomial.X - Polynomial.C ζ) =
          Multiset.replicate s0.card Polynomial.X := by
        rw [Multiset.eq_replicate]
        refine ⟨by simp, fun p hp => ?_⟩
        rcases Multiset.mem_map.mp hp with ⟨ζ, hζ, rfl⟩
        have hζ0 : ζ = 0 := (Multiset.mem_filter.mp hζ).2
        simp [hζ0]
      rw [hmap, Multiset.prod_replicate]
    rw [hs, hs_split, Multiset.map_add, Multiset.prod_add, hs0_prod]
    dsimp only [Q]; ring
  -- Every root in `r` has unit modulus
  have hr_unit : ∀ ζ ∈ r, ‖ζ‖ = 1 := by
    intro ζ hζ
    have hζ_s : ζ ∈ s := (Multiset.mem_filter.mp hζ).1
    have hζ_ne : ζ ≠ 0 := (Multiset.mem_filter.mp hζ).2
    let θ := -Complex.I * Complex.log ζ
    have hexp : Complex.exp (Complex.I * θ) = ζ := by
      have harg : Complex.I * θ = Complex.log ζ := by
        dsimp only [θ]; rw [← mul_assoc]; simp
      rw [harg, Complex.exp_log hζ_ne]
    have hzero : trigPoly n c θ = 0 := by
      rw [← hP_eval, hexp, hs, Polynomial.eval_mul, Polynomial.eval_C, prod_multiset_eval]
      have hmem : (0 : ℂ) ∈ s.map (fun w => ζ - w) :=
        Multiset.mem_map.mpr ⟨ζ, hζ_s, sub_self ζ⟩
      rw [Multiset.prod_eq_zero hmem, mul_zero]
    have him0 : θ.im = 0 := hreal θ hzero
    have hlog0 : Real.log ‖ζ‖ = 0 := by
      have hre : (Complex.log ζ).re = Real.log ‖ζ‖ := Complex.log_re ζ
      have him_eq : θ.im = -(Complex.log ζ).re := by
        dsimp only [θ]; simp
      linarith
    have hpos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ_ne
    exact (Real.log_eq_zero.mp hlog0).resolve_left hpos.ne' |>.resolve_right (by linarith)
  set d := r.card
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hr_empty : r = 0 := Multiset.card_eq_zero.mp (by omega)
    obtain ⟨θ₀, hθ₀⟩ := hroot
    rw [← hP_eval, hP_fac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hθ₀
    have hQ0 : Q.eval (Complex.exp (Complex.I * θ₀)) = 0 :=
      (mul_eq_zero.mp hθ₀).resolve_left (pow_ne_zero _ (Complex.exp_ne_zero _))
    simp only [Q, hr_empty, Multiset.map_zero, Multiset.prod_zero, mul_one,
      Polynomial.eval_C] at hQ0
    exact ha_ne hQ0
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hQ_deg : Q.natDegree = d := by
    dsimp only [Q]
    rw [Polynomial.natDegree_C_mul ha_ne, prod_multiset_natDegree]
  have hQ_ne : Q ≠ 0 := by
    dsimp only [Q]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr ha_ne) (prod_multiset_ne_zero r)
  -- Norm bound `‖Q(e^{iθ})‖ = ‖trigPoly n c θ‖ ≤ 1` for all `θ : ℝ`
  have hQ_norm_eq : ∀ θ : ℝ,
      ‖Q.eval (Complex.exp (Complex.I * (θ : ℂ)))‖ = ‖trigPoly n c (θ : ℂ)‖ := by
    intro θ
    calc ‖Q.eval (Complex.exp (Complex.I * (θ : ℂ)))‖
        = ‖(Complex.exp (Complex.I * (θ : ℂ))) ^ s0.card *
            Q.eval (Complex.exp (Complex.I * (θ : ℂ)))‖ := by
          rw [norm_mul, norm_pow, norm_exp_I_mul_real, one_pow, one_mul]
      _ = ‖P.eval (Complex.exp (Complex.I * (θ : ℂ)))‖ := by
          rw [hP_fac, Polynomial.eval_mul (p := Polynomial.X ^ s0.card) (q := Q),
            Polynomial.eval_pow, Polynomial.eval_X]
      _ = ‖trigPoly n c (θ : ℂ)‖ := by rw [hP_eval]
  have hQ_bound : ∀ θ : ℝ, ‖Q.eval (Complex.exp (Complex.I * (θ : ℂ)))‖ ≤ 1 := by
    intro θ
    rw [hQ_norm_eq θ]
    let k := Int.floor (θ / (2 * Real.pi))
    let θ' := θ - (k : ℝ) * (2 * Real.pi)
    have hθ'_mem : θ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have hfl := Int.floor_le (θ / (2 * Real.pi))
      have hlt := Int.lt_floor_add_one (θ / (2 * Real.pi))
      rw [le_div_iff₀ Real.two_pi_pos] at hfl
      rw [div_lt_iff₀ Real.two_pi_pos] at hlt
      exact ⟨by dsimp only [θ']; linarith, by dsimp only [θ']; linarith⟩
    have hper : trigPoly n c (θ : ℂ) = trigPoly n c (θ' : ℂ) := by
      dsimp only [trigPoly]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have hdiff : Complex.I * (j : ℂ) * (θ : ℂ) =
          Complex.I * (j : ℂ) * (θ' : ℂ) + ((j * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [θ']; push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper]
    exact hbound θ' hθ'_mem
  -- Self-inversivity of `Q`: `revPoly d Q = C lam * Q`
  let lam : ℂ := (star a / a) * (r.map (fun ζ => -star ζ)).prod
  have hlam_norm : ‖lam‖ = 1 := by
    dsimp only [lam]
    rw [norm_mul, norm_div, Complex.star_def, Complex.norm_conj,
      div_self (norm_ne_zero_iff.mpr ha_ne), one_mul]
    have hprod1 : ∀ s' : Multiset ℂ, (∀ ζ ∈ s', ‖ζ‖ = 1) →
        ‖(s'.map (fun ζ => -star ζ)).prod‖ = 1 := by
      intro s' hs'
      induction s' using Multiset.induction_on with
      | empty => simp
      | cons b s' ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
        have hb : ‖-star b‖ = 1 := by
          rw [norm_neg, Complex.star_def, Complex.norm_conj]
          exact hs' b (Multiset.mem_cons_self _ _)
        rw [hb, one_mul, ih fun ζ hζ => hs' ζ (Multiset.mem_cons_of_mem hζ)]
    exact hprod1 r hr_unit
  have hlam_ne : lam ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hlam_norm; norm_num at hlam_norm
  have hQ_selfinv_eval : ∀ z : ℂ, z ≠ 0 →
      z ^ d * star (Q.eval (star z)⁻¹) = lam * Q.eval z := by
    intro z hz
    dsimp only [Q, lam]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, star_mul']
    have hprod := prod_multiset_self_inversive r hr_unit hz
    calc z ^ d * (star a *
            star ((r.map (fun ζ => Polynomial.X - Polynomial.C ζ)).prod.eval (star z)⁻¹))
        = star a * (z ^ d *
            star ((r.map (fun ζ => Polynomial.X - Polynomial.C ζ)).prod.eval (star z)⁻¹)) := by
            ring
      _ = star a * ((r.map (fun ζ => -star ζ)).prod *
            (r.map (fun ζ => Polynomial.X - Polynomial.C ζ)).prod.eval z) := by rw [hprod]
      _ = star a / a * (r.map (fun ζ => -star ζ)).prod *
            (a * (r.map (fun ζ => Polynomial.X - Polynomial.C ζ)).prod.eval z) := by
            field_simp [ha_ne]
  have hrevQ : revPoly d Q = Polynomial.C lam * Q := by
    refine poly_eq_of_eval_ne_zero fun z hz => ?_
    calc (revPoly d Q).eval z = z ^ d * star (Q.eval (star z)⁻¹) := revPoly_eval d Q hQ_deg.le hz
      _ = lam * Q.eval z := hQ_selfinv_eval z hz
      _ = (Polynomial.C lam * Q).eval z := by
          rw [Polynomial.eval_mul (p := Polynomial.C lam) (q := Q), Polynomial.eval_C]
  -- Real trigonometric function `h(t)` and its derivative `h'(t)`
  let u : ℂ := Complex.exp (Complex.I * ((Complex.arg lam / 2 : ℝ) : ℂ))
  have hu_norm : ‖u‖ = 1 := norm_exp_I_mul_real _
  have hu_sq : u ^ 2 = lam := by
    dsimp only [u]
    rw [sq, ← Complex.exp_add]
    have harg : Complex.I * ((Complex.arg lam / 2 : ℝ) : ℂ) +
        Complex.I * ((Complex.arg lam / 2 : ℝ) : ℂ) = (Complex.arg lam : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg]
    have h := Complex.norm_mul_exp_arg_mul_I lam
    rw [hlam_norm, Complex.ofReal_one, one_mul] at h
    exact h
  have hu_star : star u = u⁻¹ := by
    dsimp only [u]; rw [star_exp_I_mul_real, exp_I_mul_real_inv]
  let A : ℂ[X] := Polynomial.C (2 / (d : ℂ)) * (Polynomial.X * Q.derivative)
  let B : ℂ[X] := Polynomial.C 2 * Q - A
  have hAB_sum : A + B = Polynomial.C 2 * Q := by dsimp only [B]; ring
  let v : ℝ → ℂ := fun t =>
    u * Complex.exp (-(Complex.I * (d : ℂ) * (t : ℂ))) *
      Q.eval (Complex.exp (2 * Complex.I * (t : ℂ)))
  have hv_real : ∀ t : ℝ, star (v t) = v t := by
    intro t
    dsimp only [v]
    have hexp2_ne : Complex.exp (2 * Complex.I * (t : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hstar2 : (star (Complex.exp (2 * Complex.I * (t : ℂ))))⁻¹ =
        Complex.exp (2 * Complex.I * (t : ℂ)) := by
      have h1 : 2 * Complex.I * (t : ℂ) = Complex.I * ((2 * t : ℝ) : ℂ) := by push_cast; ring
      rw [h1, star_exp_I_mul_real, ← Complex.exp_neg, neg_neg]
    have hsi := hQ_selfinv_eval (Complex.exp (2 * Complex.I * (t : ℂ))) hexp2_ne
    rw [hstar2, ← Complex.exp_nat_mul] at hsi
    have hstar_d : star (Complex.exp (-(Complex.I * (d : ℂ) * (t : ℂ)))) =
        Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) := by
      have h1 : -(Complex.I * (d : ℂ) * (t : ℂ)) = Complex.I * ((-(d * t) : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1, star_exp_I_mul_real]; congr 1; push_cast; ring
    have hu_cancel : u⁻¹ * lam = u := by
      rw [← hu_sq, sq, ← mul_assoc, inv_mul_cancel₀ (by
        intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm), one_mul]
    rw [star_mul', star_mul', hu_star, hstar_d]
    have hpow_d : Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) =
        Complex.exp (-(Complex.I * (d : ℂ) * (t : ℂ))) *
          Complex.exp ((d : ℕ) * (2 * Complex.I * (t : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc u⁻¹ * Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) *
          star (Q.eval (Complex.exp (2 * Complex.I * (t : ℂ))))
        = u⁻¹ * Complex.exp (-(Complex.I * (d : ℂ) * (t : ℂ))) *
          (Complex.exp ((d : ℕ) * (2 * Complex.I * (t : ℂ))) *
            star (Q.eval (Complex.exp (2 * Complex.I * (t : ℂ))))) := by
          rw [hpow_d]; ring
      _ = u⁻¹ * Complex.exp (-(Complex.I * (d : ℂ) * (t : ℂ))) *
          (lam * Q.eval (Complex.exp (2 * Complex.I * (t : ℂ)))) := by rw [hsi]
      _ = (u⁻¹ * lam) * Complex.exp (-(Complex.I * (d : ℂ) * (t : ℂ))) *
          Q.eval (Complex.exp (2 * Complex.I * (t : ℂ))) := by ring
      _ = u * Complex.exp (-(Complex.I * (d : ℂ) * (t : ℂ))) *
          Q.eval (Complex.exp (2 * Complex.I * (t : ℂ))) := by rw [hu_cancel]
  let h : ℝ → ℝ := fun t => (v t).re
  have hv_eq_h : ∀ t : ℝ, (h t : ℂ) = v t := by
    intro t
    have him : (v t).im = 0 := by
      have hconj := hv_real t
      rw [Complex.star_def, Complex.ext_iff] at hconj
      simp only [Complex.conj_im] at hconj
      linarith [hconj.2]
    exact Complex.ext (by simp [h]) (by simp [him])
  have hh_bound : ∀ t : ℝ, |h t| ≤ 1 := by
    intro t
    have hnorm : |h t| = ‖v t‖ := by
      rw [← hv_eq_h t, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    dsimp only [v]
    have h1 : ‖Complex.exp (-(Complex.I * (d : ℂ) * (t : ℂ)))‖ = 1 := by
      rw [show -(Complex.I * (d : ℂ) * (t : ℂ)) = Complex.I * ((-(d * t) : ℝ) : ℂ) by
        push_cast; ring]
      exact norm_exp_I_mul_real _
    have h2 : 2 * Complex.I * (t : ℂ) = Complex.I * ((2 * t : ℝ) : ℂ) := by push_cast; ring
    rw [norm_mul, norm_mul, hu_norm, h1, one_mul, one_mul, h2]
    exact hQ_bound (2 * t)
  let v' : ℝ → ℂ := fun t =>
    Complex.I * (d : ℂ) * u * Complex.exp (-(Complex.I * (d : ℂ) * (t : ℂ))) *
      (A.eval (Complex.exp (2 * Complex.I * (t : ℂ))) -
        Q.eval (Complex.exp (2 * Complex.I * (t : ℂ))))
  have hv_deriv : ∀ t : ℝ, HasDerivAt v (v' t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => u * Complex.exp (-(Complex.I * (d : ℂ) * (x : ℂ))))
        (u * (Complex.exp (-(Complex.I * (d : ℂ) * (t : ℂ))) * (-(Complex.I * (d : ℂ))))) t := by
      have hlin : HasDerivAt (fun x : ℝ => -(Complex.I * (d : ℂ) * (x : ℂ)))
          (-(Complex.I * (d : ℂ))) t := by
        have hcoe : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        simpa using (hcoe.const_mul (Complex.I * (d : ℂ))).fun_neg
      have hexp : HasDerivAt (fun x : ℝ => Complex.exp (-(Complex.I * (d : ℂ) * (x : ℂ))))
          (Complex.exp (-(Complex.I * (d : ℂ) * (t : ℂ))) * (-(Complex.I * (d : ℂ)))) t :=
        hlin.cexp
      exact hexp.const_mul u
    have h2 : HasDerivAt (fun x : ℝ => Q.eval (Complex.exp (2 * Complex.I * (x : ℂ))))
        (Q.derivative.eval (Complex.exp (2 * Complex.I * (t : ℂ))) *
          (Complex.exp (2 * Complex.I * (t : ℂ)) * (2 * Complex.I))) t := by
      have hlin : HasDerivAt (fun x : ℝ => 2 * Complex.I * (x : ℂ)) (2 * Complex.I) t := by
        have hcoe : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        simpa using hcoe.const_mul (2 * Complex.I)
      have hexp : HasDerivAt (fun x : ℝ => Complex.exp (2 * Complex.I * (x : ℂ)))
          (Complex.exp (2 * Complex.I * (t : ℂ)) * (2 * Complex.I)) t := hlin.cexp
      change HasDerivAt (Q.eval ∘ fun x : ℝ => Complex.exp (2 * Complex.I * (x : ℂ))) _ t
      exact (Q.hasDerivAt _).comp t hexp
    convert h1.fun_mul h2 using 1
    dsimp only [v', A]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    field_simp [hd_ne]
    ring
  let h' : ℝ → ℝ := fun t => (v' t).re
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hv_deriv t)
  have hv'_real : ∀ t : ℝ, (h' t : ℂ) = v' t := by
    intro t
    have him0 : (v' t).im = 0 := by
      have h1 : HasDerivAt (fun x : ℝ => (v x).im) (v' t).im t :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hv_deriv t)
      have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
      have hfun : (fun x : ℝ => (v x).im) = fun _ : ℝ => (0 : ℝ) := by
        funext x; rw [← hv_eq_h x]; simp
      rw [hfun] at h1
      exact h1.unique h0
    exact Complex.ext (by simp [h']) (by simp [him0])
  -- Apply Szegő's inequality to deduce `‖B(e^{iθ})‖ ≤ 1` and `‖A(e^{iθ})‖ = ‖B(e^{iθ})‖`
  have hszego := szego_self_inversive hd_pos hQ_deg.le hv_eq_h hh_deriv hh_bound
  have hAB_circle : ∀ θ : ℝ,
      ‖A.eval (Complex.exp (Complex.I * (θ : ℂ)))‖ =
        ‖B.eval (Complex.exp (Complex.I * (θ : ℂ)))‖ ∧
      ‖B.eval (Complex.exp (Complex.I * (θ : ℂ)))‖ ≤ 1 := by
    intro θ
    set t := θ / 2
    have h2t : 2 * Complex.I * (t : ℂ) = Complex.I * (θ : ℂ) := by
      dsimp only [t]; push_cast; ring
    have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
    have hexp_d_ne : Complex.exp (-(Complex.I * (d : ℂ) * (t : ℂ))) ≠ 0 := Complex.exp_ne_zero _
    have hQ_expr : Q.eval (Complex.exp (Complex.I * (θ : ℂ))) =
        u⁻¹ * Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) * (h t : ℂ) := by
      have hvt := hv_eq_h t
      dsimp only [v] at hvt
      rw [h2t] at hvt
      have h1 : u⁻¹ * Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) *
          (u * Complex.exp (-(Complex.I * (d : ℂ) * (t : ℂ)))) = 1 := by
        have hcancel : Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) *
            Complex.exp (-(Complex.I * (d : ℂ) * (t : ℂ))) = 1 := by
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        calc u⁻¹ * Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) *
              (u * Complex.exp (-(Complex.I * (d : ℂ) * (t : ℂ))))
            = (u⁻¹ * u) * (Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) *
              Complex.exp (-(Complex.I * (d : ℂ) * (t : ℂ)))) := by ring
          _ = 1 := by rw [inv_mul_cancel₀ hu_ne, hcancel, mul_one]
      calc Q.eval (Complex.exp (Complex.I * (θ : ℂ)))
          = 1 * Q.eval (Complex.exp (Complex.I * (θ : ℂ))) := (one_mul _).symm
        _ = (u⁻¹ * Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) *
            (u * Complex.exp (-(Complex.I * (d : ℂ) * (t : ℂ))))) *
            Q.eval (Complex.exp (Complex.I * (θ : ℂ))) := by rw [h1]
        _ = u⁻¹ * Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) * (h t : ℂ) := by
            rw [mul_assoc, ← hvt]
    have hdiff_expr : A.eval (Complex.exp (Complex.I * (θ : ℂ))) -
        Q.eval (Complex.exp (Complex.I * (θ : ℂ))) =
        u⁻¹ * Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) *
          (-(Complex.I * ((h' t / (d : ℝ) : ℝ) : ℂ))) := by
      have hv't := hv'_real t
      dsimp only [v'] at hv't
      rw [h2t] at hv't
      have hfac_ne : Complex.I * (d : ℂ) * u * Complex.exp (-(Complex.I * (d : ℂ) * (t : ℂ))) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hd_ne) hu_ne) hexp_d_ne
      apply mul_left_cancel₀ hfac_ne
      rw [← hv't]
      have hcancel : Complex.exp (-(Complex.I * (d : ℂ) * (t : ℂ))) *
          Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      push_cast
      calc (h' t : ℂ)
          = (-(Complex.I * Complex.I)) * (u * u⁻¹) *
            (Complex.exp (-(Complex.I * (d : ℂ) * (t : ℂ))) *
              Complex.exp (Complex.I * (d : ℂ) * (t : ℂ))) *
            ((d : ℂ) * ((h' t : ℂ) / (d : ℂ))) := by
            rw [Complex.I_mul_I, neg_neg, mul_inv_cancel₀ hu_ne, hcancel,
              mul_div_cancel₀ _ hd_ne]; ring
        _ = Complex.I * (d : ℂ) * u * Complex.exp (-(Complex.I * (d : ℂ) * (t : ℂ))) *
            (u⁻¹ * Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) *
              -(Complex.I * ((h' t : ℂ) / (d : ℂ)))) := by ring
    have hA_expr : A.eval (Complex.exp (Complex.I * (θ : ℂ))) =
        u⁻¹ * Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) *
          ((h t : ℂ) - Complex.I * ((h' t / (d : ℝ) : ℝ) : ℂ)) := by
      calc A.eval (Complex.exp (Complex.I * (θ : ℂ)))
          = Q.eval (Complex.exp (Complex.I * (θ : ℂ))) +
            (A.eval (Complex.exp (Complex.I * (θ : ℂ))) -
              Q.eval (Complex.exp (Complex.I * (θ : ℂ)))) := by ring
        _ = u⁻¹ * Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) *
            ((h t : ℂ) - Complex.I * ((h' t / (d : ℝ) : ℝ) : ℂ)) := by
            rw [hdiff_expr, hQ_expr]; ring
    have hB_expr : B.eval (Complex.exp (Complex.I * (θ : ℂ))) =
        u⁻¹ * Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) *
          ((h t : ℂ) + Complex.I * ((h' t / (d : ℝ) : ℝ) : ℂ)) := by
      have hBeval : B.eval (Complex.exp (Complex.I * (θ : ℂ))) =
          2 * Q.eval (Complex.exp (Complex.I * (θ : ℂ))) -
            A.eval (Complex.exp (Complex.I * (θ : ℂ))) := by
        dsimp only [B]; simp
      rw [hBeval, hQ_expr, hA_expr]; ring
    have hpref : ‖u⁻¹ * Complex.exp (Complex.I * (d : ℂ) * (t : ℂ))‖ = 1 := by
      rw [norm_mul, norm_inv, hu_norm, inv_one, one_mul,
        show Complex.I * (d : ℂ) * (t : ℂ) = Complex.I * (((d : ℝ) * t : ℝ) : ℂ) by
          push_cast; ring, norm_exp_I_mul_real]
    have hnormA : ‖A.eval (Complex.exp (Complex.I * (θ : ℂ)))‖ =
        Real.sqrt (h t ^ 2 + (h' t / (d : ℝ)) ^ 2) := by
      rw [hA_expr, norm_mul, hpref, one_mul, Complex.norm_def, Complex.normSq_apply]
      simp [sq]
    have hnormB : ‖B.eval (Complex.exp (Complex.I * (θ : ℂ)))‖ =
        Real.sqrt (h t ^ 2 + (h' t / (d : ℝ)) ^ 2) := by
      rw [hB_expr, norm_mul, hpref, one_mul, Complex.norm_def, Complex.normSq_apply]
      simp [sq]
    exact ⟨by rw [hnormA, hnormB],
      by rw [hnormB]; exact (Real.sqrt_le_sqrt (hszego t)).trans (by simp)⟩
  -- `B` has no zeros in the open unit disk `‖z‖ < 1`
  have hB_ne_disk : ∀ z : ℂ, ‖z‖ < 1 → B.eval z ≠ 0 := by
    intro z hz hBz
    have hz_ne_r : ∀ ζ ∈ r, z ≠ ζ := fun ζ hζ heq => by
      subst heq; linarith [hr_unit z hζ]
    have hQz : Q.eval z ≠ 0 := by
      dsimp only [Q]
      rw [Polynomial.eval_mul, Polynomial.eval_C, prod_multiset_eval]
      refine mul_ne_zero ha_ne fun h0 => ?_
      rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨ζ, hζ, hζ0⟩
      exact hz_ne_r ζ hζ (sub_eq_zero.mp hζ0)
    have hlogderiv : Q.derivative.eval z / Q.eval z = (r.map (fun ζ => (z - ζ)⁻¹)).sum := by
      dsimp only [Q]
      rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_C, mul_div_mul_left _ _ ha_ne]
      exact prod_multiset_deriv_div_eval r z hz_ne_r
    have hBQ : B.eval z / Q.eval z =
        (2 / (d : ℂ)) * (r.map (fun ζ => (-ζ) / (z - ζ))).sum := by
      have hBeval : B.eval z = 2 * Q.eval z - (2 / (d : ℂ)) * (z * Q.derivative.eval z) := by
        dsimp only [B, A]; simp
      rw [hBeval, sub_div, mul_div_cancel_right₀ _ hQz, mul_div_assoc, mul_div_assoc, hlogderiv]
      have hsum_one : (d : ℂ) = (r.map (fun _ : ℂ => (1 : ℂ))).sum := by
        simp [d]
      have hcomb_aux : ∀ s' : Multiset ℂ, (∀ ζ ∈ s', z ≠ ζ) →
          (s'.map (fun _ : ℂ => (1 : ℂ))).sum - (s'.map (fun ζ => z * (z - ζ)⁻¹)).sum =
            (s'.map (fun ζ => (-ζ) / (z - ζ))).sum := by
        intro s'
        induction s' using Multiset.induction_on with
        | empty => intro _; simp
        | cons ζ s' ih =>
          intro hs'
          have hne : z - ζ ≠ 0 := sub_ne_zero.mpr (hs' ζ (Multiset.mem_cons_self _ _))
          have hterm : (1 : ℂ) - z * (z - ζ)⁻¹ = (-ζ) / (z - ζ) := by
            field_simp [hne]; ring
          simp only [Multiset.map_cons, Multiset.sum_cons]
          have ih' := ih fun w hw => hs' w (Multiset.mem_cons_of_mem hw)
          rw [← hterm]; linear_combination ih'
      have hcomb : (d : ℂ) - z * (r.map (fun ζ => (z - ζ)⁻¹)).sum =
          (r.map (fun ζ => (-ζ) / (z - ζ))).sum := by
        rw [hsum_one, ← Multiset.sum_map_mul_left]
        exact hcomb_aux r hz_ne_r
      rw [← hcomb]
      field_simp [hd_ne]
    have hre_pos : 0 < (r.map (fun ζ => (-ζ) / (z - ζ))).sum.re := by
      have hre_term : ∀ ζ ∈ r, 0 < ((-ζ) / (z - ζ)).re := by
        intro ζ hζ
        have hζ1 : ‖ζ‖ = 1 := hr_unit ζ hζ
        have hne : z - ζ ≠ 0 := sub_ne_zero.mpr (hz_ne_r ζ hζ)
        rw [Complex.div_re]
        have hnum : (-ζ).re * (z - ζ).re + (-ζ).im * (z - ζ).im = 1 - (z * star ζ).re := by
          have hζsq : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
            have := Complex.normSq_apply ζ
            rw [Complex.normSq_eq_norm_sq, hζ1] at this
            linarith
          simp
          linarith
        have hnorm_prod : (z * star ζ).re ≤ ‖z‖ := by
          calc (z * star ζ).re ≤ ‖z * star ζ‖ := Complex.re_le_norm _
            _ = ‖z‖ * ‖star ζ‖ := norm_mul z (star ζ)
            _ = ‖z‖ := by rw [Complex.star_def, Complex.norm_conj, hζ1, mul_one]
        have hden : 0 < Complex.normSq (z - ζ) := Complex.normSq_pos.mpr hne
        have hnum_pos : 0 < (-ζ).re * (z - ζ).re + (-ζ).im * (z - ζ).im := by linarith
        have hdiv : (-ζ).re * (z - ζ).re / Complex.normSq (z - ζ) +
            (-ζ).im * (z - ζ).im / Complex.normSq (z - ζ) =
            ((-ζ).re * (z - ζ).re + (-ζ).im * (z - ζ).im) / Complex.normSq (z - ζ) := by ring
        rw [hdiv]
        exact div_pos hnum_pos hden
      have hsum_re : ∀ s' : Multiset ℂ, s' ≠ 0 → (∀ w ∈ s', 0 < w.re) → 0 < s'.sum.re := by
        intro s'
        induction s' using Multiset.induction_on with
        | empty => intro h; exact (h rfl).elim
        | cons w s' ih =>
          intro _ hall
          simp only [Multiset.sum_cons, Complex.add_re]
          have hw := hall w (Multiset.mem_cons_self _ _)
          by_cases hs' : s' = 0
          · subst hs'; simpa using hw
          · linarith [ih hs' fun x hx => hall x (Multiset.mem_cons_of_mem hx)]
      refine hsum_re _ (by
        intro h0
        have := congrArg Multiset.card h0
        simp only [Multiset.card_map, Multiset.card_zero] at this
        omega) ?_
      intro w hw
      rcases Multiset.mem_map.mp hw with ⟨ζ, hζ, rfl⟩
      exact hre_term ζ hζ
    rw [hBz, zero_div] at hBQ
    have hsum0 : (r.map (fun ζ => (-ζ) / (z - ζ))).sum = 0 := by
      have h2d : (2 / (d : ℂ)) ≠ 0 := div_ne_zero (by norm_num) hd_ne
      exact (mul_eq_zero.mp hBQ.symm).resolve_left h2d
    rw [hsum0, Complex.zero_re] at hre_pos
    linarith
  -- Polynomial self-inversivity of `A` and `B`: `revPoly d B = C lam * A`
  have hrevA : revPoly d A = Polynomial.C lam * B := by
    have hA_deg : A.natDegree ≤ d := by
      dsimp only [A]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_X]
      have := Polynomial.natDegree_derivative_le Q
      omega
    have hB_deg : B.natDegree ≤ d := by
      dsimp only [B]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hA_deg)
      exact (Polynomial.natDegree_C_mul_le _ _).trans hQ_deg.le
    ext k
    by_cases hk : k ≤ d
    · rw [revPoly_coeff d A hk,
        show (Polynomial.C lam * B).coeff k = lam * B.coeff k from Polynomial.coeff_C_mul B]
      have hcoeffA : ∀ j : ℕ, A.coeff j = (2 * (j : ℂ) / (d : ℂ)) * Q.coeff j := by
        intro j
        dsimp only [A]
        rw [Polynomial.coeff_C_mul]
        have hXd : (Polynomial.X * Q.derivative).coeff j = (j : ℂ) * Q.coeff j := by
          cases j with
          | zero => simp
          | succ j =>
            rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
            push_cast; ring
        rw [hXd]
        ring
      have hcoeffB : B.coeff k = (2 * ((d - k : ℕ) : ℂ) / (d : ℂ)) * Q.coeff k := by
        dsimp only [B]
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hcoeffA k, Nat.cast_sub hk]
        field_simp [hd_ne]
      have hQrev_k : star (Q.coeff (d - k)) = lam * Q.coeff k := by
        have h := congrArg (fun p : ℂ[X] => p.coeff k) hrevQ
        rw [revPoly_coeff d Q hk,
          show (Polynomial.C lam * Q).coeff k = lam * Q.coeff k from Polynomial.coeff_C_mul Q] at h
        exact h
      rw [hcoeffA (d - k), hcoeffB, star_mul', hQrev_k]
      have hstar_real : star (2 * ((d - k : ℕ) : ℂ) / (d : ℂ)) =
          2 * ((d - k : ℕ) : ℂ) / (d : ℂ) := by
        rw [Complex.star_def, map_div₀, map_mul, map_ofNat, Complex.conj_natCast,
          Complex.conj_natCast]
      rw [hstar_real]; ring
    · push Not at hk
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (revPoly_natDegree_le d A) hk),
        show (Polynomial.C lam * B).coeff k = lam * B.coeff k from Polynomial.coeff_C_mul B,
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hB_deg hk), mul_zero]
  have hrevB : revPoly d B = Polynomial.C lam * A := by
    have hA_deg : A.natDegree ≤ d := by
      dsimp only [A]
      refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
      rw [Polynomial.natDegree_X]; have := Polynomial.natDegree_derivative_le Q; omega
    have hB_deg : B.natDegree ≤ d := by
      dsimp only [B]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hA_deg)
      exact (Polynomial.natDegree_C_mul_le _ _).trans hQ_deg.le
    ext k
    by_cases hk : k ≤ d
    · rw [revPoly_coeff d B hk,
        show (Polynomial.C lam * A).coeff k = lam * A.coeff k from Polynomial.coeff_C_mul A]
      have h := congrArg (fun p : ℂ[X] => star (p.coeff (d - k))) hrevA
      rw [revPoly_coeff d A (Nat.sub_le d k), Nat.sub_sub_self hk, star_star,
        show (Polynomial.C lam * B).coeff (d - k) = lam * B.coeff (d - k) from
          Polynomial.coeff_C_mul B, star_mul'] at h
      have hlam_star : star lam = lam⁻¹ := by
        have hmul : star lam * lam = 1 := by
          rw [Complex.star_def, Complex.conj_mul', hlam_norm]; norm_num
        exact eq_inv_of_mul_eq_one_left hmul
      rw [h, hlam_star]
      have : lam * (lam⁻¹ * star (B.coeff (d - k))) = star (B.coeff (d - k)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hlam_ne, one_mul]
      exact this.symm
    · push Not at hk
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (revPoly_natDegree_le d B) hk),
        Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA_deg hk), mul_zero]
  -- Cancel unit-circle zeros of `B` from both `A` and `B`
  have hB_ne : B ≠ 0 := by
    intro h0
    have := hB_ne_disk 0 (by simp)
    rw [h0, Polynomial.eval_zero] at this
    exact this rfl
  have hB_deg : B.natDegree ≤ d := by
    dsimp only [B, A]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_le _ _).trans hQ_deg.le)
      ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)))
    rw [Polynomial.natDegree_X]; have := Polynomial.natDegree_derivative_le Q; omega
  obtain ⟨sB, hsB⟩ := Polynomial.splits_iff_exists_multiset.mp (IsAlgClosed.splits B)
  set b₀ := B.leadingCoeff
  have hb₀_ne : b₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hB_ne
  let s_unit := sB.filter (fun ζ => ‖ζ‖ = 1)
  let s_out := sB.filter (fun ζ => ‖ζ‖ ≠ 1)
  have hsB_split : sB = s_unit + s_out := (Multiset.filter_add_not (fun ζ => ‖ζ‖ = 1) sB).symm
  let G : ℂ[X] := (s_unit.map (fun ζ => Polynomial.X - Polynomial.C ζ)).prod
  let B_red : ℂ[X] := Polynomial.C b₀ * (s_out.map (fun ζ => Polynomial.X - Polynomial.C ζ)).prod
  have hB_fac : B = G * B_red := by
    rw [hsB, hsB_split, Multiset.map_add, Multiset.prod_add]
    dsimp only [G, B_red]; ring
  have hBred_ne_closedBall : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, B_red.eval z ≠ 0 := by
    intro z hz h0
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    dsimp only [B_red] at h0
    rw [Polynomial.eval_mul, Polynomial.eval_C, prod_multiset_eval] at h0
    have hprod0 := (mul_eq_zero.mp h0).resolve_left hb₀_ne
    rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0) with ⟨ζ, hζ, hsub⟩
    have hzeq : z = ζ := sub_eq_zero.mp hsub
    subst hzeq
    have hζ_sB : z ∈ sB := (Multiset.mem_filter.mp hζ).1
    have hζ_ne1 : ‖z‖ ≠ 1 := (Multiset.mem_filter.mp hζ).2
    have hζ_lt1 : ‖z‖ < 1 := lt_of_le_of_ne hz hζ_ne1
    have hBζ : B.eval z = 0 := by
      rw [hsB, Polynomial.eval_mul, Polynomial.eval_C, prod_multiset_eval]
      exact mul_eq_zero_of_right _ (Multiset.prod_eq_zero
        (Multiset.mem_map.mpr ⟨z, hζ_sB, sub_self z⟩))
    exact hB_ne_disk z hζ_lt1 hBζ
  -- Show `G ∣ A` by comparing root multiplicities at every `ζ` with `‖ζ‖ = 1`
  have hG_dvd_A : G ∣ A := by
    have hA_ne : A ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hrevB
      have hB0 : B = 0 := by
        have h := poly_eq_of_eval_ne_zero (p := B) (q := 0) fun z hz => by
          have hev := congrArg (fun p : ℂ[X] => p.eval (star z)⁻¹) hrevB
          rw [revPoly_eval d B hB_deg (inv_ne_zero (star_ne_zero.mpr hz)),
            Polynomial.eval_zero, star_inv₀, star_star, inv_inv] at hev
          have hstar0 := (mul_eq_zero.mp hev).resolve_left
            (pow_ne_zero d (inv_ne_zero (star_ne_zero.mpr hz)))
          rw [Polynomial.eval_zero]
          exact star_eq_zero.mp hstar0
        exact h
      exact hB_ne hB0
    have hcount_le : ∀ ζ : ℂ, s_unit.count ζ ≤ A.roots.count ζ := by
      intro ζ
      by_cases hζ_mem : ζ ∈ s_unit
      · have hζ1 : ‖ζ‖ = 1 := (Multiset.mem_filter.mp hζ_mem).2
        set m := s_unit.count ζ
        have hpow_dvd_G : (Polynomial.X - Polynomial.C ζ) ^ m ∣ G := by
          have hrep : Multiset.replicate m ζ ≤ s_unit :=
            Multiset.le_count_iff_replicate_le.mp le_rfl
          obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hrep
          refine ⟨(t.map (fun w => Polynomial.X - Polynomial.C w)).prod, ?_⟩
          dsimp only [G]
          rw [ht, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
            Multiset.prod_replicate]
        have hpow_dvd_B : (Polynomial.X - Polynomial.C ζ) ^ m ∣ B :=
          hpow_dvd_G.trans ⟨B_red, hB_fac⟩
        obtain ⟨H, hH_eq⟩ := hpow_dvd_B
        have hH_ne : H ≠ 0 := fun h0 => hB_ne (by rw [hH_eq, h0, mul_zero])
        have hpow_ne : (Polynomial.X - Polynomial.C ζ) ^ m ≠ 0 :=
          pow_ne_zero m (Polynomial.X_sub_C_ne_zero ζ)
        have hm_add_H : m + H.natDegree ≤ d := by
          have hdeg_eq : B.natDegree = m + H.natDegree := by
            rw [hH_eq, Polynomial.natDegree_mul hpow_ne hH_ne,
              (Polynomial.monic_X_sub_C ζ).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
          omega
        have hpow_dvd_revB : (Polynomial.X - Polynomial.C ζ) ^ m ∣ revPoly d B := by
          rw [hH_eq, revPoly_X_sub_C_pow_mul hζ1 (by omega) (by omega)]
          exact ⟨Polynomial.C ((-star ζ) ^ m) * revPoly (d - m) H, by ring⟩
        have hpow_dvd_A : (Polynomial.X - Polynomial.C ζ) ^ m ∣ A := by
          rw [hrevB] at hpow_dvd_revB
          obtain ⟨K, hK⟩ := hpow_dvd_revB
          refine ⟨Polynomial.C lam⁻¹ * K, ?_⟩
          calc A = Polynomial.C lam⁻¹ * (Polynomial.C lam * A) := by
                rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hlam_ne, map_one, one_mul]
            _ = Polynomial.C lam⁻¹ * ((Polynomial.X - Polynomial.C ζ) ^ m * K) := by rw [hK]
            _ = (Polynomial.X - Polynomial.C ζ) ^ m * (Polynomial.C lam⁻¹ * K) := by ring
        have hmult := (Polynomial.le_rootMultiplicity_iff hA_ne).mpr hpow_dvd_A
        rwa [Polynomial.count_roots]
      · simp [Multiset.count_eq_zero.mpr hζ_mem]
    have hle_roots : s_unit ≤ A.roots := Multiset.le_iff_count.mpr hcount_le
    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle_roots
    have hdvd_roots : G ∣ (A.roots.map (fun ζ => Polynomial.X - Polynomial.C ζ)).prod := by
      refine ⟨(t.map (fun ζ => Polynomial.X - Polynomial.C ζ)).prod, ?_⟩
      dsimp only [G]
      rw [ht, Multiset.map_add, Multiset.prod_add]
    exact hdvd_roots.trans (Polynomial.prod_multiset_X_sub_C_dvd A)
  obtain ⟨A_red, hA_fac⟩ := hG_dvd_A
  -- Define the holomorphic inner function `w = A_red / B_red`
  let w : ℂ → ℂ := fun z => A_red.eval z / B_red.eval z
  have hw_diff : DiffContOnCl ℂ w (Metric.ball 0 1) := by
    have hopen : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, DifferentiableAt ℂ w z := fun z hz =>
      (A_red.differentiableAt).div (B_red.differentiableAt) (hBred_ne_closedBall z hz)
    refine ⟨fun z hz => (hopen z (Metric.ball_subset_closedBall hz)).differentiableWithinAt,
      fun z hz => ?_⟩
    rw [closure_ball (0 : ℂ) one_ne_zero] at hz
    exact (hopen z hz).continuousAt.continuousWithinAt
  have hw0 : w 0 = 0 := by
    have hA0 : A.eval 0 = 0 := by dsimp only [A]; simp
    have hG0 : G.eval 0 ≠ 0 := by
      dsimp only [G]
      rw [prod_multiset_eval]
      intro h0
      rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨ζ, hζ, hζ0⟩
      have hζ1 : ‖ζ‖ = 1 := (Multiset.mem_filter.mp hζ).2
      have : ζ = 0 := by linear_combination -hζ0
      rw [this, norm_zero] at hζ1; norm_num at hζ1
    rw [hA_fac, Polynomial.eval_mul] at hA0
    have hAred0 : A_red.eval 0 = 0 := (mul_eq_zero.mp hA0).resolve_left hG0
    dsimp only [w]
    rw [hAred0, zero_div]
  have hw_cont : Continuous (fun θ : ℝ => w (Complex.exp (Complex.I * (θ : ℂ)))) := by
    refine hw_diff.continuousOn.comp_continuous
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)) fun θ => ?_
    rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right,
      norm_exp_I_mul_real]
  have hw_unit : ∀ θ : ℝ, ‖w (Complex.exp (Complex.I * (θ : ℂ)))‖ = 1 := by
    have hG_ne_zero : G ≠ 0 := prod_multiset_ne_zero s_unit
    have hne_pt : ∀ θ : ℝ, G.eval (Complex.exp (Complex.I * (θ : ℂ))) ≠ 0 →
        ‖w (Complex.exp (Complex.I * (θ : ℂ)))‖ = 1 := by
      intro θ hGθ
      set z := Complex.exp (Complex.I * (θ : ℂ))
      have hBred_ne : B_red.eval z ≠ 0 := hBred_ne_closedBall z (by
        rw [Metric.mem_closedBall, dist_zero_right]; exact (norm_exp_I_mul_real θ).le)
      have hAz : A.eval z = G.eval z * A_red.eval z := by rw [hA_fac, Polynomial.eval_mul]
      have hBz : B.eval z = G.eval z * B_red.eval z := by rw [hB_fac, Polynomial.eval_mul]
      have hAB := (hAB_circle θ).1
      rw [hAz, hBz, norm_mul, norm_mul] at hAB
      have heq := mul_left_cancel₀ (norm_ne_zero_iff.mpr hGθ) hAB
      dsimp only [w]
      rw [norm_div, heq, div_self (norm_ne_zero_iff.mpr hBred_ne)]
    -- Extend from `{θ | G(e^{iθ}) ≠ 0}` to all `θ : ℝ` by continuity
    intro θ
    by_cases hGθ : G.eval (Complex.exp (Complex.I * (θ : ℂ))) ≠ 0
    · exact hne_pt θ hGθ
    · have hdense : ∀ ε > 0, ∃ θ' : ℝ, |θ' - θ| < ε ∧
          G.eval (Complex.exp (Complex.I * (θ' : ℂ))) ≠ 0 := by
        intro ε hε
        let m := G.roots.card + 1
        let δ := min (ε / 2) Real.pi / (m : ℝ)
        have hδ_pos : 0 < δ := div_pos (lt_min (by linarith) Real.pi_pos) (by positivity)
        by_contra hall
        push Not at hall
        let pts := (Finset.range m).image fun j : ℕ => θ + ((j + 1 : ℕ) : ℝ) * δ
        have hmem_Ico : ∀ t ∈ pts, t ∈ Set.Ico θ (θ + 2 * Real.pi) := by
          intro t ht
          rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
          have hj_lt : j < m := Finset.mem_range.mp hj
          have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ m)
          have hmul_le : ((j + 1 : ℕ) : ℝ) * δ ≤ min (ε / 2) Real.pi := by
            dsimp only [δ]
            calc ((j + 1 : ℕ) : ℝ) * (min (ε / 2) Real.pi / (m : ℝ))
                ≤ (m : ℝ) * (min (ε / 2) Real.pi / (m : ℝ)) :=
                  mul_le_mul_of_nonneg_right hj1_le (by positivity)
              _ = min (ε / 2) Real.pi := mul_div_cancel₀ _ (by positivity)
          exact ⟨by linarith [mul_pos (show (0 : ℝ) < ((j + 1 : ℕ) : ℝ) by positivity) hδ_pos],
            by linarith [min_le_right (ε / 2) Real.pi, Real.pi_pos]⟩
        have hpts_card : pts.card = m := by
          have hinj : Set.InjOn (fun j : ℕ => θ + ((j + 1 : ℕ) : ℝ) * δ) (Finset.range m) := by
            intro a _ b _ hab
            have h1 : ((a + 1 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) :=
              mul_right_cancel₀ hδ_pos.ne' (add_left_cancel hab)
            have h2 : a + 1 = b + 1 := Nat.cast_injective h1
            omega
          rw [Finset.card_image_of_injOn hinj, Finset.card_range]
        let zpts := pts.image fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))
        have hzpts_card : zpts.card = m := by
          rw [Finset.card_image_of_injOn (exp_I_mul_injOn.mono fun t ht => hmem_Ico t ht),
            hpts_card]
        have hsub : zpts ⊆ G.roots.toFinset := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
          rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
          have hj_lt : j < m := Finset.mem_range.mp hj
          have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ m)
          have hdist : |θ + ((j + 1 : ℕ) : ℝ) * δ - θ| < ε := by
            rw [add_sub_cancel_left, abs_of_pos (mul_pos (by positivity) hδ_pos)]
            calc ((j + 1 : ℕ) : ℝ) * δ
                ≤ (m : ℝ) * (min (ε / 2) Real.pi / (m : ℝ)) :=
                  mul_le_mul_of_nonneg_right hj1_le (by positivity)
              _ = min (ε / 2) Real.pi := mul_div_cancel₀ _ (by positivity)
              _ ≤ ε / 2 := min_le_left _ _
              _ < ε := by linarith
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hG_ne_zero, Polynomial.IsRoot]
          exact hall _ hdist
        have hcard_le : m ≤ G.roots.card := by
          calc m = zpts.card := hzpts_card.symm
            _ ≤ G.roots.toFinset.card := Finset.card_le_card hsub
            _ ≤ G.roots.card := Multiset.toFinset_card_le _
        omega
      by_contra hne1
      have hpos : 0 < |‖w (Complex.exp (Complex.I * (θ : ℂ)))‖ - 1| :=
        abs_pos.mpr (sub_ne_zero.mpr hne1)
      have hcont_norm := (continuous_norm.comp hw_cont).continuousAt (x := θ)
      rw [Metric.continuousAt_iff] at hcont_norm
      obtain ⟨δ, hδ_pos, hδ⟩ := hcont_norm _ hpos
      obtain ⟨θ', hθ'_dist, hGθ'⟩ := hdense δ hδ_pos
      have hlt := hδ (show dist θ' θ < δ by rwa [Real.dist_eq])
      dsimp only [Function.comp_apply] at hlt
      rw [hne_pt θ' hGθ', Real.dist_eq, abs_sub_comm] at hlt
      exact lt_irrefl _ hlt
  -- Pointwise domination `‖trigPoly n c θ‖ ≤ ‖(1 + w(e^{iθ})) / 2‖`
  have hdom : ∀ θ : ℝ,
      ‖trigPoly n c (θ : ℂ)‖ ≤ ‖(1 + w (Complex.exp (Complex.I * (θ : ℂ)))) / 2‖ := by
    intro θ
    set z := Complex.exp (Complex.I * (θ : ℂ))
    have hBred_ne : B_red.eval z ≠ 0 := hBred_ne_closedBall z (by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (norm_exp_I_mul_real θ).le)
    have hQ_eq : Q.eval z = B.eval z * ((1 + w z) / 2) := by
      have hsum_eval : A.eval z + B.eval z = 2 * Q.eval z := by
        have := congrArg (fun p : ℂ[X] => p.eval z) hAB_sum
        simpa using this
      have hAB_red : G.eval z * (A_red.eval z + B_red.eval z) = 2 * Q.eval z := by
        rw [mul_add, ← Polynomial.eval_mul, ← hA_fac, ← Polynomial.eval_mul, ← hB_fac]
        exact hsum_eval
      dsimp only [w]
      calc Q.eval z = (G.eval z * (A_red.eval z + B_red.eval z)) / 2 := by
            rw [hAB_red]; ring
        _ = G.eval z * B_red.eval z * ((1 + A_red.eval z / B_red.eval z) / 2) := by
            field_simp [hBred_ne]; ring
        _ = B.eval z * ((1 + A_red.eval z / B_red.eval z) / 2) := by
            rw [hB_fac, Polynomial.eval_mul (p := G) (q := B_red)]
    rw [← hQ_norm_eq θ, hQ_eq, norm_mul]
    calc ‖B.eval z‖ * ‖(1 + w z) / 2‖
        ≤ 1 * ‖(1 + w z) / 2‖ :=
          mul_le_mul_of_nonneg_right (hAB_circle θ).2 (norm_nonneg _)
      _ = ‖(1 + w z) / 2‖ := one_mul _
  -- Integrate over `[0, 2π]`
  have hLHS_cont : Continuous (fun θ : ℝ => ‖trigPoly n c (θ : ℂ)‖) := by
    refine continuous_norm.comp ?_
    dsimp only [trigPoly]
    refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
    exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hRHS_cont : Continuous (fun θ : ℝ => ‖(1 + w (Complex.exp (Complex.I * (θ : ℂ)))) / 2‖) :=
    continuous_norm.comp ((continuous_const.add hw_cont).div_const 2)
  calc ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖trigPoly n c (θ : ℂ)‖
      ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖(1 + w (Complex.exp (Complex.I * (θ : ℂ)))) / 2‖ :=
        intervalIntegral.integral_mono_on Real.two_pi_pos.le
          (hLHS_cont.intervalIntegrable _ _) (hRHS_cont.intervalIntegrable _ _)
          fun θ _ => hdom θ
    _ ≤ 4 := integral_norm_one_add_inner_div_two_le_four hw_diff hw0 hw_unit

end MainTheorem

end MathlibExt.Analysis.Polynomial.RealRootedTrigPolynomialIntegral
