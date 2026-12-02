/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.BootstrapDualCertificate

/-!
# Genuine 3D (`d = 3`, `SO(4, 1)`) Conformal Bootstrap Rational Dual Certificates

This module upgrades the 1D `SL(2, ℝ)` diagonal bootstrap bounds of `BootstrapDualCertificate`
(`Δ_ε < 2.52`, `ν < 2.083`) to **genuine 3D (`d = 3`) scalar and spinning (`ℓ = 0, 2, 4, ...`)
conformal blocks** via the `SO(4, 1)` quadratic Casimir partial differential equation, obtaining
exact, zero-grid, all-spins, all-dimensions rational dual certificates pushing the 3D Ising scalar
gap well below `2`:

1. **Exact 3rd-order radial basis calculus at `z = 1/2` (`Section A`):**
   for the Hogervorst–Rychkov radial power `r_p(x) = ρ(1/2 + x)^p`, proves from `HasDerivAt`
   the exact 1st, 2nd, and 3rd derivatives at `x = 0`:
   `r_p'(0) / r_p(0) = 2 √2 p`, `r_p''(0) / r_p(0) = 8 p² - 2 √2 p`, and
   `r_p'''(0) / r_p(0) = 16 √2 p³ - 24 p² + 14 √2 p`, together with exact
   `ρ(1/2) = 3 - 2 √2`, `ρ(1/2)² = 17 - 12 √2`, and the certified rational bound
   `14142135 / 10000000 < √2`.
2. **Exact `d = 3` `SO(4, 1)` quadratic Casimir PDE & 3D crossing derivatives (`Section B`):**
   for a `y`-even 3D conformal block `g(x, y)` solving the diagonal `SO(4, 1)` Casimir PDE
   `(1/2) z² (1 - z) g_{xx} + z² (1 - z) g_{yy} - (3/2) z² g_x = (1/2) C_2 g` (`z = 1/2 + x`,
   `C_2 = Δ(Δ - 3) + ℓ(ℓ + 1)`), derives the exact transverse derivatives at `(0, 0)`:
   `g_{0,2} = 4 C_2 g_{0,0} + 3 g_{1,0} - (1/2) g_{2,0}` and
   `g_{1,2} = (4 C_2 + 6) g_{1,0} + 3 g_{2,0} - 8 C_2 g_{0,0} - (1/2) g_{3,0}`,
   and the exact 3D crossing derivatives `(F_{1,0}, F_{3,0}, F_{1,2})` of
   `F_{a, g}(x, y) = ((1/2 - x)² - y²)^a g(x, y) - ((1/2 + x)² - y²)^a g(-x, y)` (`a = Δ_σ`),
   including the exact identity-block vector `(-4 a, -32 a(a - 1)(2a - 1), 32 a(a - 1))`.
3. **Exact 2-term `d = 3` Casimir recursion & closed-form `b_2(Δ, ℓ)` (`Section C`):**
   proves that the first-order diagonal sum `S_1(Δ, ℓ) = Δ / 2` cancels the `ρ^1` term identically
   for all spins `ℓ : ℕ`, and proves the exact universal closed form
   `b_2(Δ, ℓ) = 1 + (Δ - ℓ - 1)(Δ - 1)(Δ + ℓ) / ((Δ + ℓ + 1)(2 Δ - 1)(Δ - ℓ))`
   for all `ℓ : ℕ`, yielding `b_2(ℓ + 1, ℓ) = 1` at the 3D spinning unitarity bound, `b_2(Δ, ℓ) ≥ 1`
   throughout the unitary region, and `b_2(Δ, 0) ≥ 107 / 100` for all scalars `Δ ≥ 42 / 25`.
4. **Continuous, all-spins, zero-grid 3D rational dual certificates (`Sections D–E`):**
   * **3D Ising (`Δ_σ = 51815 / 100000`):** with `α = (3423 / 500, 1, -87 / 50)`, proves
     strict positivity on the identity block and nonnegativity on **every** unitary spinning block
     (`ℓ ≥ 2` even, `Δ ≥ ℓ + 1`) and **every** scalar block (`ℓ = 0`, `Δ ≥ 42 / 25`), forcing
     **`Δ_ε < 42 / 25` (`1.68`)** and **`ν = 1 / (3 - Δ_ε) < 25 / 33` (`≈ 0.7576`)**
     (`bootstrap3d_ising_all_spins_gap_and_nu_bound`).
   * **Uniform 3D strip (`Δ_σ ∈ [1/2, 55/100]`, i.e., `η ∈ [0, 1/10]`):** with
     `α = (53 / 10, 1, -7 / 5)` and an exact affine-endpoint convexity reduction between `a = 1/2`
     and `a = 11 / 20`, proves uniformly across the entire strip that every unitary 3D crossing
     solution contains a relevant scalar primary with **`Δ_ε < 2`** and **`ν < 1`**
     (`bootstrap3d_uniform_strip_relevant_gap_and_nu_lt_one`).

## Scope note

All exclusion theorems in this module are exact, zero-axiom theorems explicitly conditional on the
unitary 3D `SO(4, 1)` radial-block crossing-equation hypotheses stated in their signatures. They do
not claim to derive conformal invariance or the scaling limit of the lattice `ℤ³` Ising model.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

/-! ## A. Exact 3rd-Order Radial Basis Calculus at `x = 0` (`z = 1/2`) -/

section RadialBasisCalculus

/-- Shifted Hogervorst–Rychkov radial coordinate power `r_p(x) = ρ(1/2 + x)^p`. -/
noncomputable def radialPow (p x : ℝ) : ℝ := (rhoCoord (1 / 2 + x)) ^ p

/-- Radial log-derivative factor `L(x) = 1 / ((1/2 + x) √(1/2 - x))` on `(-1/2, 1/2)`. -/
noncomputable def radialLogFactor (x : ℝ) : ℝ :=
  ((1 / 2 + x) * Real.sqrt (1 / 2 - x))⁻¹

/-- First derivative of `L(x)` on `(-1/2, 1/2)`. -/
noncomputable def radialLogFactorDeriv (x : ℝ) : ℝ :=
  ((3 / 2 : ℝ) * x - 1 / 4) * (1 / 2 + x) ^ (-2 : ℝ) * (1 / 2 - x) ^ (-(3 / 2 : ℝ))

/-- Exact algebraic value `ρ(1/2) = 3 - 2 √2`. -/
theorem rhoCoord_half_eq : rhoCoord (1 / 2) = 3 - 2 * Real.sqrt 2 := by
  unfold rhoCoord
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_half : Real.sqrt (1 - (1 / 2 : ℝ)) = Real.sqrt 2 / 2 := by
    have h1 : (1 : ℝ) - 1 / 2 = 2 / 4 := by norm_num
    rw [h1, Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hs_half]
  have hden : (1 + Real.sqrt 2 / 2) ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  nlinarith [hs2]

/-- Exact algebraic value `ρ(1/2)² = 17 - 12 √2`. -/
theorem rhoCoord_half_sq_eq : rhoCoord (1 / 2) ^ 2 = 17 - 12 * Real.sqrt 2 := by
  rw [rhoCoord_half_eq]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [hs2]

/-- Exact positivity `0 < 17 - 12 √2`. -/
theorem seventeen_sub_twelve_sqrt_two_pos : (0 : ℝ) < 17 - 12 * Real.sqrt 2 := by
  rw [← rhoCoord_half_sq_eq]
  exact pow_pos (rhoCoord_pos (by norm_num)) 2

/-- Certified rational lower bound `14142135 / 10000000 < √2`. -/
theorem sqrt_two_gt_14142135 : (14142135 : ℝ) / 10000000 < Real.sqrt 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq : ((14142135 : ℝ) / 10000000) ^ 2 < Real.sqrt 2 ^ 2 := by
    rw [hs2]; norm_num
  nlinarith

/-- Exact value `L(0) = 2 √2`. -/
theorem radialLogFactor_zero : radialLogFactor 0 = 2 * Real.sqrt 2 := by
  unfold radialLogFactor
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_half : Real.sqrt (1 / 2 - (0 : ℝ)) = Real.sqrt 2 / 2 := by
    have h1 : (1 / 2 : ℝ) - 0 = 2 / 4 := by norm_num
    rw [h1, Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hs_half]
  have hne : (1 / 2 + (0 : ℝ)) * (Real.sqrt 2 / 2) ≠ 0 := by positivity
  field_simp [hne]
  nlinarith [hs2]

/-- Exact value `L'(0) = -2 √2`. -/
theorem radialLogFactorDeriv_zero : radialLogFactorDeriv 0 = -(2 * Real.sqrt 2) := by
  unfold radialLogFactorDeriv
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp1 : ((1 / 2 : ℝ) + 0) ^ (-2 : ℝ) = 4 := by
    rw [add_zero, Real.rpow_neg (by norm_num),
      show ((1 / 2 : ℝ)) ^ (2 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_cast]
    norm_num
  have hp2 : ((1 / 2 : ℝ) - 0) ^ (-(3 / 2 : ℝ)) = 2 * Real.sqrt 2 := by
    rw [sub_zero, Real.rpow_neg (by norm_num),
      show (3 / 2 : ℝ) = (1 : ℝ) + 1 / 2 by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hs_half : Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
      have h1 : (1 / 2 : ℝ) = 2 / 4 := by norm_num
      rw [h1, Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hs_half]
    have hne : (1 / 2 : ℝ) * (Real.sqrt 2 / 2) ≠ 0 := by positivity
    field_simp [hne]
    nlinarith [hs2]
  rw [hp1, hp2]
  ring

/-- Derivative of `L(x)` on `(-1/2, 1/2)`. -/
theorem hasDerivAt_radialLogFactor {x : ℝ} (hx0 : -(1 / 2 : ℝ) < x) (hx1 : x < 1 / 2) :
    HasDerivAt radialLogFactor (radialLogFactorDeriv x) x := by
  have h1 : 0 < 1 / 2 + x := by linarith
  have h2 : 0 < 1 / 2 - x := by linarith
  have heq : radialLogFactor =ᶠ[𝓝 x]
      fun t => (1 / 2 + t) ^ (-1 : ℝ) * (1 / 2 - t) ^ (-(1 / 2 : ℝ)) := by
    have hmem : Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ∈ 𝓝 x := Ioo_mem_nhds hx0 hx1
    filter_upwards [hmem] with t ht
    have ht1 : 0 < 1 / 2 + t := by linarith [ht.1]
    have ht2 : 0 < 1 / 2 - t := by linarith [ht.2]
    unfold radialLogFactor
    rw [Real.sqrt_eq_rpow, mul_inv, Real.rpow_neg ht1.le, Real.rpow_one,
      Real.rpow_neg ht2.le]
  have hd1 : HasDerivAt (fun t : ℝ => (1 / 2 + t) ^ (-1 : ℝ))
      ((-1 : ℝ) * (1 / 2 + x) ^ (-2 : ℝ)) x := by
    have hlin : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) + t) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 / 2 : ℝ)
    convert hlin.rpow_const (p := (-1 : ℝ)) (Or.inl h1.ne') using 1
    norm_num
  have hd2 : HasDerivAt (fun t : ℝ => (1 / 2 - t) ^ (-(1 / 2 : ℝ)))
      ((1 / 2 : ℝ) * (1 / 2 - x) ^ (-(3 / 2 : ℝ))) x := by
    have hlin : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) - t) (-1) x := by
      simpa using (hasDerivAt_const x (1 / 2 : ℝ)).fun_sub (hasDerivAt_id x)
    convert hlin.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl h2.ne') using 1
    norm_num
  have hprod := hd1.fun_mul hd2
  refine (hprod.congr_of_eventuallyEq heq).congr_deriv ?_
  unfold radialLogFactorDeriv
  have ha1 : (1 / 2 + x) ^ (-1 : ℝ) = (1 / 2 + x) ^ (-2 : ℝ) * (1 / 2 + x) := by
    rw [← Real.rpow_add_one h1.ne']; norm_num
  have ha2 : (1 / 2 - x) ^ (-(1 / 2 : ℝ)) = (1 / 2 - x) ^ (-(3 / 2 : ℝ)) * (1 / 2 - x) := by
    rw [← Real.rpow_add_one h2.ne']; norm_num
  rw [ha1, ha2]
  ring

/-- Second derivative of `L(x)` at `x = 0` equals `14 √2`. -/
theorem hasDerivAt_radialLogFactorDeriv_zero :
    HasDerivAt radialLogFactorDeriv (14 * Real.sqrt 2) 0 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd_lin : HasDerivAt (fun t : ℝ => (3 / 2 : ℝ) * t - 1 / 4) (3 / 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (3 / 2 : ℝ)).sub_const (1 / 4 : ℝ)
  have hd_p1 : HasDerivAt (fun t : ℝ => (1 / 2 + t) ^ (-2 : ℝ))
      ((-2 : ℝ) * (1 / 2 + (0 : ℝ)) ^ (-3 : ℝ)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 / 2 : ℝ)
    convert hlin.rpow_const (p := (-2 : ℝ)) (Or.inl (by norm_num)) using 1
    norm_num
  have hd_p2 : HasDerivAt (fun t : ℝ => (1 / 2 - t) ^ (-(3 / 2 : ℝ)))
      ((3 / 2 : ℝ) * (1 / 2 - (0 : ℝ)) ^ (-(5 / 2 : ℝ))) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) - t) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).fun_sub (hasDerivAt_id 0)
    convert hlin.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl (by norm_num)) using 1
    norm_num
  have hprod := (hd_lin.fun_mul hd_p1).fun_mul hd_p2
  refine hprod.congr_deriv ?_
  have hhalf_sq : ((1 / 2 : ℝ) + 0) ^ (-2 : ℝ) = 4 := by
    rw [add_zero, Real.rpow_neg (by norm_num),
      show ((1 / 2 : ℝ)) ^ (2 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_cast]
    norm_num
  have hhalf_cu : ((1 / 2 : ℝ) + 0) ^ (-3 : ℝ) = 8 := by
    rw [add_zero, Real.rpow_neg (by norm_num),
      show ((1 / 2 : ℝ)) ^ (3 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℕ) by norm_cast]
    norm_num
  have hhalf_32 : ((1 / 2 : ℝ) - 0) ^ (-(3 / 2 : ℝ)) = 2 * Real.sqrt 2 := by
    have h := radialLogFactorDeriv_zero
    unfold radialLogFactorDeriv at h
    rw [hhalf_sq] at h
    linarith
  have hhalf_52 : ((1 / 2 : ℝ) - 0) ^ (-(5 / 2 : ℝ)) = 4 * Real.sqrt 2 := by
    rw [show (-(5 / 2 : ℝ)) = -(3 / 2 : ℝ) + (-1 : ℝ) by norm_num,
      Real.rpow_add (by norm_num), hhalf_32, Real.rpow_neg (by norm_num), Real.rpow_one]
    ring
  rw [hhalf_sq, hhalf_cu, hhalf_32, hhalf_52]
  ring

/-- First derivative of `r_p(x) = ρ(1/2 + x)^p` on `(-1/2, 1/2)`. -/
theorem hasDerivAt_radialPow {p x : ℝ} (hx0 : -(1 / 2 : ℝ) < x) (hx1 : x < 1 / 2) :
    HasDerivAt (radialPow p) (p * radialLogFactor x * radialPow p x) x := by
  have hz0 : 0 < 1 / 2 + x := by linarith
  have hz1 : 1 / 2 + x < 1 := by linarith
  have hrho_pos : 0 < rhoCoord (1 / 2 + x) := rhoCoord_pos hz0
  have hd_shift : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) + t) 1 x := by
    simpa using (hasDerivAt_id x).const_add (1 / 2 : ℝ)
  have hd_rho : HasDerivAt (fun t : ℝ => rhoCoord (1 / 2 + t))
      (rhoCoord (1 / 2 + x) * radialLogFactor x) x := by
    have hcomp := (hasDerivAt_rhoCoord hz0 hz1).comp x hd_shift
    refine hcomp.congr_deriv ?_
    unfold radialLogFactor
    rw [show (1 : ℝ) - (1 / 2 + x) = 1 / 2 - x by ring]
    ring
  have hd_pow := hd_rho.rpow_const (p := p) (Or.inl hrho_pos.ne')
  refine hd_pow.congr_deriv ?_
  unfold radialPow
  have hrp : rhoCoord (1 / 2 + x) ^ (p - 1) * rhoCoord (1 / 2 + x) =
      rhoCoord (1 / 2 + x) ^ p := by
    rw [← Real.rpow_add_one hrho_pos.ne']; ring_nf
  rw [← hrp]
  ring

/-- **Exact 1st, 2nd, and 3rd derivatives of `r_p(x) = ρ(1/2 + x)^p` at `x = 0`:**
* `r_p'(0) = 2 √2 p · r_p(0)`
* `r_p''(0) = (8 p² - 2 √2 p) · r_p(0)`
* `r_p'''(0) = (16 √2 p³ - 24 p² + 14 √2 p) · r_p(0)`. -/
theorem radialPow_derivs_at_zero (p : ℝ) :
    HasDerivAt (radialPow p) (2 * Real.sqrt 2 * p * radialPow p 0) 0 ∧
    HasDerivAt (deriv (radialPow p))
      ((8 * p ^ 2 - 2 * Real.sqrt 2 * p) * radialPow p 0) 0 ∧
    HasDerivAt (deriv (deriv (radialPow p)))
      ((16 * Real.sqrt 2 * p ^ 3 - 24 * p ^ 2 + 14 * Real.sqrt 2 * p) * radialPow p 0) 0 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1_nhds : deriv (radialPow p) =ᶠ[𝓝 (0 : ℝ)]
      fun t => p * radialLogFactor t * radialPow p t := by
    filter_upwards [Ioo_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2)]
      with t ht
    exact (hasDerivAt_radialPow ht.1 ht.2).deriv
  have hd1_0 : HasDerivAt (radialPow p) (2 * Real.sqrt 2 * p * radialPow p 0) 0 := by
    have h := hasDerivAt_radialPow (p := p) (x := 0) (by norm_num) (by norm_num)
    refine h.congr_deriv ?_
    rw [radialLogFactor_zero]; ring
  have hd_f1 : ∀ {x : ℝ}, -(1 / 2 : ℝ) < x → x < 1 / 2 →
      HasDerivAt (fun t => p * radialLogFactor t * radialPow p t)
        ((p ^ 2 * radialLogFactor x ^ 2 + p * radialLogFactorDeriv x) * radialPow p x) x := by
    intro x hx0 hx1
    have hA : HasDerivAt (fun t => p * radialLogFactor t) (p * radialLogFactorDeriv x) x :=
      (hasDerivAt_radialLogFactor hx0 hx1).const_mul p
    have hB := hasDerivAt_radialPow (p := p) hx0 hx1
    refine (hA.fun_mul hB).congr_deriv ?_
    ring
  have hd2_0 : HasDerivAt (deriv (radialPow p))
      ((8 * p ^ 2 - 2 * Real.sqrt 2 * p) * radialPow p 0) 0 := by
    have h := (hd_f1 (by norm_num) (by norm_num)).congr_of_eventuallyEq h1_nhds
    refine h.congr_deriv ?_
    rw [radialLogFactor_zero, radialLogFactorDeriv_zero]
    linear_combination 4 * p ^ 2 * radialPow p 0 * hs2
  have h2_nhds : deriv (deriv (radialPow p)) =ᶠ[𝓝 (0 : ℝ)]
      fun t => (p ^ 2 * radialLogFactor t ^ 2 + p * radialLogFactorDeriv t) * radialPow p t := by
    filter_upwards [Ioo_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2)]
      with t ht
    have h1_t : deriv (radialPow p) =ᶠ[𝓝 t] fun u => p * radialLogFactor u * radialPow p u := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      exact (hasDerivAt_radialPow hu.1 hu.2).deriv
    exact ((hd_f1 ht.1 ht.2).congr_of_eventuallyEq h1_t).deriv
  have hd3_0 : HasDerivAt (deriv (deriv (radialPow p)))
      ((16 * Real.sqrt 2 * p ^ 3 - 24 * p ^ 2 + 14 * Real.sqrt 2 * p) * radialPow p 0) 0 := by
    have hL0 := hasDerivAt_radialLogFactor (x := 0) (by norm_num) (by norm_num)
    have hLsq : HasDerivAt (fun t => p ^ 2 * radialLogFactor t ^ 2)
        (p ^ 2 * (2 * radialLogFactor 0 * radialLogFactorDeriv 0)) 0 := by
      convert (hL0.fun_pow 2).const_mul (p ^ 2) using 1; ring
    have hLp := hasDerivAt_radialLogFactorDeriv_zero.const_mul p
    have hC := hLsq.add hLp
    have hD := hasDerivAt_radialPow (p := p) (x := 0) (by norm_num) (by norm_num)
    have hprod := (hC.fun_mul hD).congr_of_eventuallyEq h2_nhds
    refine hprod.congr_deriv ?_
    dsimp only [Pi.add_apply]
    rw [radialLogFactor_zero, radialLogFactorDeriv_zero]
    linear_combination
      (8 * Real.sqrt 2 * p ^ 3 - 12 * p ^ 2) * radialPow p 0 * hs2
  exact ⟨hd1_0, hd2_0, hd3_0⟩

end RadialBasisCalculus

/-! ## B. Exact `d = 3` `SO(4, 1)` Casimir PDE & 3D Crossing Derivatives at `(0, 0)` -/

section Casimir3DPDE

/-- Exact `d = 3` `SO(4, 1)` quadratic Casimir eigenvalue `C_2(Δ, ℓ) = Δ(Δ - 3) + ℓ(ℓ + 1)`. -/
def casimir3d (Δ : ℝ) (ℓ : ℕ) : ℝ := Δ * (Δ - 3) + (ℓ : ℝ) * ((ℓ : ℝ) + 1)

/-- Exact normalized 3D crossing derivative vector `(F_{1,0}, F_{3,0}, F_{1,2}) / (2 · 4^{-a})`
expressed in terms of diagonal derivatives `(g0, g1, g2, g3)` and Casimir eigenvalue `C2`. -/
noncomputable def crossing3dVec (a C2 g0 g1 g2 g3 : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => g1 - 4 * a * g0
  | ⟨1, _⟩ => g3 - 12 * a * g2 + 24 * a * (2 * a - 1) * g1 - 32 * a * (a - 1) * (2 * a - 1) * g0
  | ⟨2, _⟩ => -(1 / 2) * g3 + (3 + 2 * a) * g2 + (4 * C2 + 6 - 20 * a) * g1 +
      (-8 * (2 * a + 1) * C2 + 32 * a * (a - 1)) * g0

/-- Exact normalized 3D identity-block crossing vector (`g ≡ 1`, `C_2 = 0`). -/
noncomputable def identity3dCrossingVec (a : ℝ) : Fin 3 → ℝ := crossing3dVec a 0 1 0 0 0

@[simp] theorem identity3dCrossingVec_0 (a : ℝ) :
    identity3dCrossingVec a 0 = -4 * a := by
  simp [identity3dCrossingVec, crossing3dVec]

@[simp] theorem identity3dCrossingVec_1 (a : ℝ) :
    identity3dCrossingVec a 1 = -32 * a * (a - 1) * (2 * a - 1) := by
  simp [identity3dCrossingVec, crossing3dVec]

@[simp] theorem identity3dCrossingVec_2 (a : ℝ) :
    identity3dCrossingVec a 2 = 32 * a * (a - 1) := by
  simp [identity3dCrossingVec, crossing3dVec]

/-- **Exact `d = 3` `SO(4, 1)` Casimir PDE derivative reduction at `(x, y) = (0, 0)`:**
from the diagonal `SO(4, 1)` quadratic Casimir PDE
`(1/2)(1/2 + x)²(1/2 - x) g_{xx}(x) + (1/2 + x)²(1/2 - x) g_{yy}(x) - (3/2)(1/2 + x)² g_x(x) =
(1/2) C_2 g(x, 0)` in a neighborhood of `x = 0`, deduces the exact transverse derivatives:
* `g_{0,2} = 4 C_2 g_{0,0} + 3 g_{1,0} - (1/2) g_{2,0}`
* `g_{1,2} = (4 C_2 + 6) g_{1,0} + 3 g_{2,0} - 8 C_2 g_{0,0} - (1/2) g_{3,0}`. -/
theorem casimir3d_pde_derivs_at_zero {C2 g3 g12 : ℝ}
    {g_diag g_x g_xx g_yy : ℝ → ℝ}
    (hpde : ∀ᶠ x in 𝓝 (0 : ℝ),
      (1 / 2 : ℝ) * (1 / 2 + x) ^ 2 * (1 / 2 - x) * g_xx x +
      (1 / 2 + x) ^ 2 * (1 / 2 - x) * g_yy x -
      (3 / 2 : ℝ) * (1 / 2 + x) ^ 2 * g_x x =
      (1 / 2 : ℝ) * C2 * g_diag x)
    (hd0 : HasDerivAt g_diag (g_x 0) 0)
    (hd1 : HasDerivAt g_x (g_xx 0) 0)
    (hd2 : HasDerivAt g_xx g3 0)
    (hdy : HasDerivAt g_yy g12 0) :
    g_yy 0 = 4 * C2 * g_diag 0 + 3 * g_x 0 - (1 / 2 : ℝ) * g_xx 0 ∧
    g12 = (4 * C2 + 6) * g_x 0 + 3 * g_xx 0 - 8 * C2 * g_diag 0 - (1 / 2 : ℝ) * g3 := by
  have h0 := hpde.self_of_nhds
  have hg02 : g_yy 0 = 4 * C2 * g_diag 0 + 3 * g_x 0 - (1 / 2 : ℝ) * g_xx 0 := by linarith
  have hlin1 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) + x) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 / 2 : ℝ)
  have hlin2 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) - x) (-1) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).fun_sub (hasDerivAt_id 0)
  have hsq : HasDerivAt (fun x : ℝ => ((1 / 2 : ℝ) + x) ^ 2) 1 0 := by
    convert hlin1.fun_pow 2 using 1; norm_num
  have hcub : HasDerivAt (fun x : ℝ => ((1 / 2 : ℝ) + x) ^ 2 * ((1 / 2 : ℝ) - x)) (1 / 4) 0 := by
    convert hsq.fun_mul hlin2 using 1; norm_num
  have hT1 : HasDerivAt
      (fun x => (1 / 2 : ℝ) * (1 / 2 + x) ^ 2 * (1 / 2 - x) * g_xx x)
      ((1 / 8 : ℝ) * g_xx 0 + (1 / 16 : ℝ) * g3) 0 := by
    have hpre : HasDerivAt (fun x => (1 / 2 : ℝ) * ((1 / 2 + x) ^ 2 * (1 / 2 - x))) (1 / 8) 0 := by
      convert hcub.const_mul (1 / 2 : ℝ) using 1; norm_num
    have hfun : (fun x => (1 / 2 : ℝ) * (1 / 2 + x) ^ 2 * (1 / 2 - x) * g_xx x) =
        fun x => ((1 / 2 : ℝ) * ((1 / 2 + x) ^ 2 * (1 / 2 - x))) * g_xx x := by
      ext x; ring
    rw [hfun]
    convert hpre.fun_mul hd2 using 1; norm_num
  have hT2 : HasDerivAt
      (fun x => (1 / 2 + x) ^ 2 * (1 / 2 - x) * g_yy x)
      ((1 / 4 : ℝ) * g_yy 0 + (1 / 8 : ℝ) * g12) 0 := by
    convert hcub.fun_mul hdy using 1; norm_num
  have hT3 : HasDerivAt
      (fun x => (3 / 2 : ℝ) * (1 / 2 + x) ^ 2 * g_x x)
      ((3 / 2 : ℝ) * g_x 0 + (3 / 8 : ℝ) * g_xx 0) 0 := by
    have hpre : HasDerivAt (fun x => (3 / 2 : ℝ) * (1 / 2 + x) ^ 2) (3 / 2) 0 := by
      convert hsq.const_mul (3 / 2 : ℝ) using 1; norm_num
    convert hpre.fun_mul hd1 using 1; norm_num
  have hLHS := (hT1.add hT2).sub hT3
  have hRHS : HasDerivAt (fun x => (1 / 2 : ℝ) * C2 * g_diag x)
      ((1 / 2 : ℝ) * C2 * g_x 0) 0 := hd0.const_mul ((1 / 2 : ℝ) * C2)
  have hderiv_eq : (1 / 8 : ℝ) * g_xx 0 + (1 / 16 : ℝ) * g3 +
      ((1 / 4 : ℝ) * g_yy 0 + (1 / 8 : ℝ) * g12) -
      ((3 / 2 : ℝ) * g_x 0 + (3 / 8 : ℝ) * g_xx 0) =
      (1 / 2 : ℝ) * C2 * g_x 0 :=
    hLHS.unique (hRHS.congr_of_eventuallyEq hpde)
  exact ⟨hg02, by linarith⟩

/-- **Exact 3D transverse crossing derivative `F_{1,2}` at `(0, 0)`:**
given the second `y`-derivative along `y = 0` of
`F(x, y) = ((1/2 - x)² - y²)^a g(x, y) - ((1/2 + x)² - y²)^a g(-x, y)`, namely
`F_yy(x) = h(x) - h(-x)` with
`h(x) = (1/2 - x)^(2a) g_yy(x) - 2 a (1/2 - x)^(2a - 2) g_diag(x)`,
proves `F_yy'(0) = 2 * 4^(-a) * (g12 - 4 a g02 - 8 a g10 + 32 a(a - 1) g00)`. -/
theorem crossing3d_F12_deriv_at_zero {a g10 g12 : ℝ} {g_diag g_yy : ℝ → ℝ}
    (hd0 : HasDerivAt g_diag g10 0) (hdy : HasDerivAt g_yy g12 0) :
    HasDerivAt
      (fun x =>
        ((1 / 2 - x) ^ (2 * a) * g_yy x - 2 * a * (1 / 2 - x) ^ (2 * a - 2) * g_diag x) -
        ((1 / 2 + x) ^ (2 * a) * g_yy (-x) - 2 * a * (1 / 2 + x) ^ (2 * a - 2) * g_diag (-x)))
      (2 * (4 : ℝ) ^ (-a) *
        (g12 - 4 * a * g_yy 0 - 8 * a * g10 + 32 * a * (a - 1) * g_diag 0)) 0 := by
  have h4a : ((1 / 2 : ℝ) - 0) ^ (2 * a) = (4 : ℝ) ^ (-a) := by
    rw [sub_zero, show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have h12_m1 : ((1 / 2 : ℝ) - 0) ^ (-1 : ℝ) = 2 := by
    rw [sub_zero, Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
  have h12_m2 : ((1 / 2 : ℝ) - 0) ^ (-2 : ℝ) = 4 := by
    rw [sub_zero, Real.rpow_neg (by norm_num),
      show ((1 / 2 : ℝ)) ^ (2 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_cast]; norm_num
  have h12_m3 : ((1 / 2 : ℝ) - 0) ^ (-3 : ℝ) = 8 := by
    rw [sub_zero, Real.rpow_neg (by norm_num),
      show ((1 / 2 : ℝ)) ^ (3 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℕ) by norm_cast]; norm_num
  have h_m1 : ((1 / 2 : ℝ) - 0) ^ (2 * a - 1) = 2 * (4 : ℝ) ^ (-a) := by
    rw [show (2 * a - 1 : ℝ) = 2 * a + (-1 : ℝ) by ring,
      Real.rpow_add (by norm_num), h4a, h12_m1]; ring
  have h_m2 : ((1 / 2 : ℝ) - 0) ^ (2 * a - 2) = 4 * (4 : ℝ) ^ (-a) := by
    rw [show (2 * a - 2 : ℝ) = 2 * a + (-2 : ℝ) by ring,
      Real.rpow_add (by norm_num), h4a, h12_m2]; ring
  have h_m3 : ((1 / 2 : ℝ) - 0) ^ (2 * a - 3) = 8 * (4 : ℝ) ^ (-a) := by
    rw [show (2 * a - 3 : ℝ) = 2 * a + (-3 : ℝ) by ring,
      Real.rpow_add (by norm_num), h4a, h12_m3]; ring
  have hlin : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) - x) (-1) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).fun_sub (hasDerivAt_id 0)
  have hp1 : HasDerivAt (fun x : ℝ => (1 / 2 - x) ^ (2 * a))
      (-4 * a * (4 : ℝ) ^ (-a)) 0 := by
    refine (hlin.rpow_const (p := 2 * a) (Or.inl (by norm_num))).congr_deriv ?_
    rw [h_m1]; ring
  have hp2 : HasDerivAt (fun x : ℝ => 2 * a * (1 / 2 - x) ^ (2 * a - 2))
      (-16 * a * (2 * a - 2) * (4 : ℝ) ^ (-a)) 0 := by
    have h := (hlin.rpow_const (p := 2 * a - 2) (Or.inl (by norm_num))).const_mul (2 * a)
    refine h.congr_deriv ?_
    rw [show (2 * a - 2 - 1 : ℝ) = 2 * a - 3 by ring, h_m3]; ring
  have hh : HasDerivAt
      (fun x => (1 / 2 - x) ^ (2 * a) * g_yy x - 2 * a * (1 / 2 - x) ^ (2 * a - 2) * g_diag x)
      ((4 : ℝ) ^ (-a) * (g12 - 4 * a * g_yy 0 - 8 * a * g10 + 32 * a * (a - 1) * g_diag 0)) 0 := by
    refine ((hp1.fun_mul hdy).sub (hp2.fun_mul hd0)).congr_deriv ?_
    rw [h4a, h_m2]; ring
  have hh_neg : HasDerivAt
      (fun x => (1 / 2 + x) ^ (2 * a) * g_yy (-x) - 2 * a * (1 / 2 + x) ^ (2 * a - 2) * g_diag (-x))
      (-((4 : ℝ) ^ (-a) *
        (g12 - 4 * a * g_yy 0 - 8 * a * g10 + 32 * a * (a - 1) * g_diag 0))) 0 := by
    have hh0 : HasDerivAt
        (fun x => (1 / 2 - x) ^ (2 * a) * g_yy x - 2 * a * (1 / 2 - x) ^ (2 * a - 2) * g_diag x)
        ((4 : ℝ) ^ (-a) * (g12 - 4 * a * g_yy 0 - 8 * a * g10 + 32 * a * (a - 1) * g_diag 0))
        (-(0 : ℝ)) := by simpa only [neg_zero] using hh
    have hcomp := hh0.comp 0 (hasDerivAt_neg (0 : ℝ))
    have hfun : (fun x =>
        (1 / 2 - -x) ^ (2 * a) * g_yy (-x) - 2 * a * (1 / 2 - -x) ^ (2 * a - 2) * g_diag (-x)) =
        fun x => (1 / 2 + x) ^ (2 * a) * g_yy (-x) -
          2 * a * (1 / 2 + x) ^ (2 * a - 2) * g_diag (-x) := by
      ext x; rw [sub_neg_eq_add]
    have hcomp' : HasDerivAt
        (fun x => (1 / 2 + x) ^ (2 * a) * g_yy (-x) -
          2 * a * (1 / 2 + x) ^ (2 * a - 2) * g_diag (-x))
        (((4 : ℝ) ^ (-a) *
          (g12 - 4 * a * g_yy 0 - 8 * a * g10 + 32 * a * (a - 1) * g_diag 0)) * -1) 0 := by
      simpa only [Function.comp_def, hfun] using hcomp
    refine hcomp'.congr_deriv ?_; ring
  refine (hh.sub hh_neg).congr_deriv ?_; ring

/-- Exact substitution of the Casimir PDE transverse derivatives `(g_{0,2}, g_{1,2})` into the
3D crossing derivative `F_{1,2} / (2 · 4^{-a})`. -/
theorem crossing3d_F12_casimir_subst (a C2 g0 g1 g2 g3 : ℝ) :
    ((4 * C2 + 6) * g1 + 3 * g2 - 8 * C2 * g0 - (1 / 2 : ℝ) * g3) -
      4 * a * (4 * C2 * g0 + 3 * g1 - (1 / 2 : ℝ) * g2) -
      8 * a * g1 + 32 * a * (a - 1) * g0 =
    crossing3dVec a C2 g0 g1 g2 g3 2 := by
  simp only [crossing3dVec]
  ring

end Casimir3DPDE

/-! ## C. Exact 2-Term `d = 3` Casimir Recursion & Closed-Form `b_2(Δ, ℓ)` -/

section Casimir3DRecursion

/-- First-order `d = 3` Casimir recursion coefficient `c_{1, ℓ + 1}(Δ, ℓ)`. -/
noncomputable def casimir3d_c1p (Δ : ℝ) (ℓ : ℕ) : ℝ :=
  (((ℓ : ℝ) + 1) / (2 * (2 * (ℓ : ℝ) + 1))) * (Δ + (ℓ : ℝ))

/-- First-order `d = 3` Casimir recursion coefficient `c_{1, ℓ - 1}(Δ, ℓ)`. -/
noncomputable def casimir3d_c1m (Δ : ℝ) (ℓ : ℕ) : ℝ :=
  ((ℓ : ℝ) / (2 * (2 * (ℓ : ℝ) + 1))) * (Δ - (ℓ : ℝ) - 1)

/-- Second-order `d = 3` Casimir recursion coefficient `c_{2, ℓ + 2}(Δ, ℓ)`. -/
noncomputable def casimir3d_c2pp (Δ : ℝ) (ℓ : ℕ) : ℝ :=
  (((ℓ : ℝ) + 2) / (2 * (ℓ : ℝ) + 3)) * (Δ + (ℓ : ℝ) + 2) ^ 2 *
    casimir3d_c1p Δ ℓ / (4 * (Δ + (ℓ : ℝ) + 1))

/-- Second-order `d = 3` Casimir recursion coefficient `c_{2, ℓ - 2}(Δ, ℓ)`
(vanishes for `ℓ ≤ 1`). -/
noncomputable def casimir3d_c2mm (Δ : ℝ) (ℓ : ℕ) : ℝ :=
  (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ) - 1)) * (Δ - (ℓ : ℝ) + 1) ^ 2 *
    casimir3d_c1m Δ ℓ / (4 * (Δ - (ℓ : ℝ)))

/-- Second-order `d = 3` Casimir recursion coefficient `c_{2, ℓ}(Δ, ℓ)`. -/
noncomputable def casimir3d_c20 (Δ : ℝ) (ℓ : ℕ) : ℝ :=
  (((ℓ : ℝ) / (2 * (ℓ : ℝ) - 1)) * (Δ + (ℓ : ℝ)) ^ 2 * casimir3d_c1m Δ ℓ +
    (((ℓ : ℝ) + 1) / (2 * (ℓ : ℝ) + 3)) * (Δ - (ℓ : ℝ) - 1) ^ 2 * casimir3d_c1p Δ ℓ) /
    (2 * (2 * Δ - 1))

/-- Exact radial `ρ²` coefficient `b_2(Δ, ℓ) = 16 S_2(Δ, ℓ) - 2 Δ² - 3 Δ` of a 3D conformal block
along the diagonal `z = z̄`, derived from the 2-term `d = 3` Casimir recursion. -/
noncomputable def casimir3d_b2 (Δ : ℝ) (ℓ : ℕ) : ℝ :=
  16 * (casimir3d_c2pp Δ ℓ + casimir3d_c20 Δ ℓ + casimir3d_c2mm Δ ℓ) - 2 * Δ ^ 2 - 3 * Δ

/-- **Exact `ρ¹` cancellation for all spins `ℓ : ℕ`:**
the first-order Legendre sum `S_1(Δ, ℓ) = c_{1, ℓ+1} + c_{1, ℓ-1}` equals `Δ / 2` identically,
matching `(4 ρ(z))^Δ = z^Δ (1 + (Δ / 2) z + ...)` so that the `ρ¹` radial term vanishes. -/
theorem casimir3d_S1_eq_half_Delta (Δ : ℝ) (ℓ : ℕ) :
    casimir3d_c1p Δ ℓ + casimir3d_c1m Δ ℓ = Δ / 2 := by
  unfold casimir3d_c1p casimir3d_c1m
  have hden : (2 * (ℓ : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- **Universal exact closed form for `b_2(Δ, ℓ)` in `d = 3`:**
for every spin `ℓ : ℕ` and scaling dimension `Δ` away from poles,
`b_2(Δ, ℓ) = 1 + (Δ - ℓ - 1)(Δ - 1)(Δ + ℓ) / ((Δ + ℓ + 1)(2 Δ - 1)(Δ - ℓ))`. -/
theorem casimir3d_b2_closed_form (Δ : ℝ) (ℓ : ℕ)
    (h1 : 2 * Δ - 1 ≠ 0) (h2 : Δ + (ℓ : ℝ) + 1 ≠ 0) (h3 : Δ - (ℓ : ℝ) ≠ 0) :
    casimir3d_b2 Δ ℓ =
      1 + (Δ - (ℓ : ℝ) - 1) * (Δ - 1) * (Δ + (ℓ : ℝ)) /
        ((Δ + (ℓ : ℝ) + 1) * (2 * Δ - 1) * (Δ - (ℓ : ℝ))) := by
  have hl1 : (2 * (ℓ : ℝ) + 1) ≠ 0 := by positivity
  have hl3 : (2 * (ℓ : ℝ) + 3) ≠ 0 := by positivity
  have hlm : (2 * (ℓ : ℝ) - 1) ≠ 0 := by
    rcases ℓ with _ | k
    · norm_num
    · push_cast; linarith
  have hc2pp : casimir3d_c2pp Δ ℓ *
      (8 * (2 * (ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) + 3) * (Δ + (ℓ : ℝ) + 1)) =
      ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2) * (Δ + (ℓ : ℝ)) * (Δ + (ℓ : ℝ) + 2) ^ 2 := by
    unfold casimir3d_c2pp casimir3d_c1p
    field_simp
    ring
  have hc2mm : casimir3d_c2mm Δ ℓ *
      (8 * (2 * (ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) - 1) * (Δ - (ℓ : ℝ))) =
      (ℓ : ℝ) * ((ℓ : ℝ) - 1) * (Δ - (ℓ : ℝ) - 1) * (Δ - (ℓ : ℝ) + 1) ^ 2 := by
    unfold casimir3d_c2mm casimir3d_c1m
    calc (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ) - 1)) * (Δ - (ℓ : ℝ) + 1) ^ 2 *
          (((ℓ : ℝ) / (2 * (2 * (ℓ : ℝ) + 1))) * (Δ - (ℓ : ℝ) - 1)) / (4 * (Δ - (ℓ : ℝ))) *
          (8 * (2 * (ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) - 1) * (Δ - (ℓ : ℝ)))
        = (((ℓ : ℝ) - 1) * ((2 * (ℓ : ℝ) - 1)⁻¹ * (2 * (ℓ : ℝ) - 1))) *
          ((ℓ : ℝ) * ((2 * (ℓ : ℝ) + 1)⁻¹ * (2 * (ℓ : ℝ) + 1))) *
          (((Δ - (ℓ : ℝ))⁻¹ * (Δ - (ℓ : ℝ)))) *
          ((Δ - (ℓ : ℝ) - 1) * (Δ - (ℓ : ℝ) + 1) ^ 2) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
      _ = (ℓ : ℝ) * ((ℓ : ℝ) - 1) * (Δ - (ℓ : ℝ) - 1) * (Δ - (ℓ : ℝ) + 1) ^ 2 := by
          rw [inv_mul_cancel₀ hlm, inv_mul_cancel₀ hl1, inv_mul_cancel₀ h3]; ring
  have hc20 : casimir3d_c20 Δ ℓ *
      (4 * (2 * (ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 3) * (2 * Δ - 1)) =
      (ℓ : ℝ) ^ 2 * (2 * (ℓ : ℝ) + 3) * (Δ + (ℓ : ℝ)) ^ 2 * (Δ - (ℓ : ℝ) - 1) +
      ((ℓ : ℝ) + 1) ^ 2 * (2 * (ℓ : ℝ) - 1) * (Δ - (ℓ : ℝ) - 1) ^ 2 * (Δ + (ℓ : ℝ)) := by
    unfold casimir3d_c20 casimir3d_c1p casimir3d_c1m
    calc (((ℓ : ℝ) / (2 * (ℓ : ℝ) - 1)) * (Δ + (ℓ : ℝ)) ^ 2 *
            (((ℓ : ℝ) / (2 * (2 * (ℓ : ℝ) + 1))) * (Δ - (ℓ : ℝ) - 1)) +
          (((ℓ : ℝ) + 1) / (2 * (ℓ : ℝ) + 3)) * (Δ - (ℓ : ℝ) - 1) ^ 2 *
            ((((ℓ : ℝ) + 1) / (2 * (2 * (ℓ : ℝ) + 1))) * (Δ + (ℓ : ℝ)))) /
          (2 * (2 * Δ - 1)) *
          (4 * (2 * (ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 3) * (2 * Δ - 1))
        = (ℓ : ℝ) ^ 2 * (2 * (ℓ : ℝ) + 3) * (Δ + (ℓ : ℝ)) ^ 2 * (Δ - (ℓ : ℝ) - 1) *
            ((2 * (ℓ : ℝ) - 1)⁻¹ * (2 * (ℓ : ℝ) - 1)) *
            ((2 * (ℓ : ℝ) + 1)⁻¹ * (2 * (ℓ : ℝ) + 1)) *
            ((2 * Δ - 1)⁻¹ * (2 * Δ - 1)) +
          ((ℓ : ℝ) + 1) ^ 2 * (2 * (ℓ : ℝ) - 1) * (Δ - (ℓ : ℝ) - 1) ^ 2 * (Δ + (ℓ : ℝ)) *
            ((2 * (ℓ : ℝ) + 3)⁻¹ * (2 * (ℓ : ℝ) + 3)) *
            ((2 * (ℓ : ℝ) + 1)⁻¹ * (2 * (ℓ : ℝ) + 1)) *
            ((2 * Δ - 1)⁻¹ * (2 * Δ - 1)) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
      _ = _ := by
          rw [inv_mul_cancel₀ hlm, inv_mul_cancel₀ hl1, inv_mul_cancel₀ hl3,
            inv_mul_cancel₀ h1]; ring
  set D : ℝ := (2 * (ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 3) *
      (Δ + (ℓ : ℝ) + 1) * (2 * Δ - 1) * (Δ - (ℓ : ℝ))
  have hD : D ≠ 0 := by
    dsimp only [D]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hl1 hlm) hl3) h2) h1) h3
  apply mul_right_cancel₀ hD
  have hrhs : ((Δ - (ℓ : ℝ) - 1) * (Δ - 1) * (Δ + (ℓ : ℝ)) /
      ((Δ + (ℓ : ℝ) + 1) * (2 * Δ - 1) * (Δ - (ℓ : ℝ)))) * D =
      (Δ - (ℓ : ℝ) - 1) * (Δ - 1) * (Δ + (ℓ : ℝ)) *
        ((2 * (ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 3)) := by
    dsimp only [D]
    have hden3 : (Δ + (ℓ : ℝ) + 1) * (2 * Δ - 1) * (Δ - (ℓ : ℝ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h2 h1) h3
    calc ((Δ - (ℓ : ℝ) - 1) * (Δ - 1) * (Δ + (ℓ : ℝ)) /
            ((Δ + (ℓ : ℝ) + 1) * (2 * Δ - 1) * (Δ - (ℓ : ℝ)))) *
            ((2 * (ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 3) *
              (Δ + (ℓ : ℝ) + 1) * (2 * Δ - 1) * (Δ - (ℓ : ℝ)))
        = (Δ - (ℓ : ℝ) - 1) * (Δ - 1) * (Δ + (ℓ : ℝ)) *
            ((2 * (ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 3)) *
            (((Δ + (ℓ : ℝ) + 1) * (2 * Δ - 1) * (Δ - (ℓ : ℝ)))⁻¹ *
             ((Δ + (ℓ : ℝ) + 1) * (2 * Δ - 1) * (Δ - (ℓ : ℝ)))) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hden3, mul_one]
  unfold casimir3d_b2
  rw [add_mul, one_mul, hrhs]
  dsimp only [D]
  linear_combination
    2 * (2 * (ℓ : ℝ) - 1) * (2 * Δ - 1) * (Δ - (ℓ : ℝ)) * hc2pp +
    4 * (Δ + (ℓ : ℝ) + 1) * (Δ - (ℓ : ℝ)) * hc20 +
    2 * (2 * (ℓ : ℝ) + 3) * (Δ + (ℓ : ℝ) + 1) * (2 * Δ - 1) * hc2mm

/-- Exact scalar formula `b_2(Δ, 0) = 1 + (Δ - 1)² / ((Δ + 1)(2 Δ - 1))` for all `Δ > 1/2`. -/
theorem casimir3d_b2_scalar_exact {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    casimir3d_b2 Δ 0 = 1 + (Δ - 1) ^ 2 / ((Δ + 1) * (2 * Δ - 1)) := by
  rw [casimir3d_b2_closed_form Δ 0 (by linarith) (by norm_cast; linarith) (by norm_cast; linarith)]
  push_cast
  have hΔ0 : Δ ≠ 0 := by linarith
  have h1 : 2 * Δ - 1 ≠ 0 := by linarith
  have h2 : Δ + 1 ≠ 0 := by linarith
  field_simp [hΔ0, h1, h2]
  ring

/-- Exact identity `b_2(ℓ + 1, ℓ) = 1` at the 3D unitarity bound `Δ = ℓ + 1` for every spin `ℓ`. -/
theorem casimir3d_b2_unitarity_eq_one (ℓ : ℕ) :
    casimir3d_b2 ((ℓ : ℝ) + 1) ℓ = 1 := by
  have hl0 : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
  rw [casimir3d_b2_closed_form ((ℓ : ℝ) + 1) ℓ
    (by linarith) (by linarith) (by linarith)]
  ring

/-- Universal lower bound `b_2(Δ, ℓ) ≥ 1` across the entire 3D unitary region. -/
theorem casimir3d_b2_ge_one {Δ : ℝ} {ℓ : ℕ}
    (hunit : (ℓ = 0 ∧ 1 / 2 < Δ) ∨ (1 ≤ ℓ ∧ (ℓ : ℝ) + 1 ≤ Δ)) :
    1 ≤ casimir3d_b2 Δ ℓ := by
  rcases hunit with ⟨rfl, hΔ⟩ | ⟨hl, hΔ⟩
  · rw [casimir3d_b2_scalar_exact hΔ]
    have hpos : 0 ≤ (Δ - 1) ^ 2 / ((Δ + 1) * (2 * Δ - 1)) := by
      have h1 : 0 < Δ + 1 := by linarith
      have h2 : 0 < 2 * Δ - 1 := by linarith
      positivity
    linarith
  · have hl_r : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hl
    rw [casimir3d_b2_closed_form Δ ℓ (by linarith) (by linarith) (by linarith)]
    have hnum : 0 ≤ (Δ - (ℓ : ℝ) - 1) * (Δ - 1) * (Δ + (ℓ : ℝ)) := by
      have h1 : 0 ≤ Δ - (ℓ : ℝ) - 1 := by linarith
      have h2 : 0 ≤ Δ - 1 := by linarith
      have h3 : 0 ≤ Δ + (ℓ : ℝ) := by linarith
      positivity
    have hden : 0 < (Δ + (ℓ : ℝ) + 1) * (2 * Δ - 1) * (Δ - (ℓ : ℝ)) := by
      have h1 : 0 < Δ + (ℓ : ℝ) + 1 := by linarith
      have h2 : 0 < 2 * Δ - 1 := by linarith
      have h3 : 0 < Δ - (ℓ : ℝ) := by linarith
      positivity
    have hq : 0 ≤ (Δ - (ℓ : ℝ) - 1) * (Δ - 1) * (Δ + (ℓ : ℝ)) /
        ((Δ + (ℓ : ℝ) + 1) * (2 * Δ - 1) * (Δ - (ℓ : ℝ))) := div_nonneg hnum hden.le
    linarith

/-- Sharp scalar lower bound `b_2(Δ, 0) ≥ 107 / 100` for every scalar `Δ ≥ 42 / 25`. -/
theorem casimir3d_b2_scalar_ge_107_div_100 {Δ : ℝ} (hΔ : (42 : ℝ) / 25 ≤ Δ) :
    (107 : ℝ) / 100 ≤ casimir3d_b2 Δ 0 := by
  rw [casimir3d_b2_scalar_exact (by linarith)]
  have hden : 0 < (Δ + 1) * (2 * Δ - 1) := by nlinarith
  rw [show (107 : ℝ) / 100 = 1 + 7 / 100 by norm_num]
  have hq : (7 : ℝ) / 100 ≤ (Δ - 1) ^ 2 / ((Δ + 1) * (2 * Δ - 1)) := by
    rw [div_le_div_iff₀ (by norm_num) hden]
    set s : ℝ := Δ - 42 / 25 with hs_def
    have hs : 0 ≤ s := by linarith
    have hΔs : Δ = 42 / 25 + s := by linarith
    rw [hΔs]
    nlinarith [sq_nonneg s]
  linarith

end Casimir3DRecursion

/-! ## D. Radial-Basis Dual Functional & Unitary 3D Block Representation -/

section Unitary3DBlock

/-- Normalized 3D crossing vector of the pure radial basis function `r_p(x) = ρ(1/2 + x)^p`,
divided by `r_p(0) = ρ(1/2)^p > 0`. -/
noncomputable def radialBasisVec3D (a C2 p : ℝ) : Fin 3 → ℝ :=
  crossing3dVec a C2 1
    (2 * Real.sqrt 2 * p)
    (8 * p ^ 2 - 2 * Real.sqrt 2 * p)
    (16 * Real.sqrt 2 * p ^ 3 - 24 * p ^ 2 + 14 * Real.sqrt 2 * p)

/-- Exact scaling identity: evaluating `crossing3dVec a C2` on the exact derivatives of
`r_p(x) = ρ(1/2 + x)^p` at `x = 0` equals `r_p(0) * radialBasisVec3D a C2 p`. -/
theorem crossing3dVec_radialPow_eq (a C2 p : ℝ) (j : Fin 3) :
    crossing3dVec a C2
      (radialPow p 0)
      (deriv (radialPow p) 0)
      (deriv (deriv (radialPow p)) 0)
      (deriv (deriv (deriv (radialPow p))) 0) j =
    radialPow p 0 * radialBasisVec3D a C2 p j := by
  obtain ⟨hd1, hd2, hd3⟩ := radialPow_derivs_at_zero p
  rw [hd1.deriv, hd2.deriv, hd3.deriv]
  fin_cases j <;> simp only [radialBasisVec3D, crossing3dVec] <;> ring

/-- Exact rational part `A(α, a, C2, p)` of `α · radialBasisVec3D a C2 p = A + B √2`. -/
def radialPhiA (α : Fin 3 → ℝ) (a C2 p : ℝ) : ℝ :=
  α 0 * (-4 * a) +
  α 1 * ((-24 - 96 * a) * p ^ 2 - 32 * a * (a - 1) * (2 * a - 1)) +
  α 2 * ((36 + 16 * a) * p ^ 2 - 8 * (2 * a + 1) * C2 + 32 * a * (a - 1))

/-- Exact `√2`-coefficient `B(α, a, C2, p)` of `α · radialBasisVec3D a C2 p = A + B √2`. -/
def radialPhiB (α : Fin 3 → ℝ) (a C2 p : ℝ) : ℝ :=
  α 0 * (2 * p) +
  α 1 * (16 * p ^ 3 + (14 + 24 * a + 48 * a * (2 * a - 1)) * p) +
  α 2 * (-8 * p ^ 3 + (-1 - 44 * a) * p + 8 * C2 * p)

/-- Exact `ℚ(√2)` decomposition of the 3D dual functional on the radial basis `r_p`. -/
theorem radialBasis_dot_eq_A_add_B_sqrt2 (α : Fin 3 → ℝ) (a C2 p : ℝ) :
    (∑ j : Fin 3, α j * radialBasisVec3D a C2 p j) =
      radialPhiA α a C2 p + radialPhiB α a C2 p * Real.sqrt 2 := by
  rw [Fin.sum_univ_three]
  simp only [radialBasisVec3D, crossing3dVec, radialPhiA, radialPhiB]
  ring

/-- Exact `ℚ(√2)` decomposition of the paired leading radial combination
`Φ(Δ) + b2_lo · ρ(1/2)² · Φ(Δ + 2)` using `ρ(1/2)² = 17 - 12 √2`. -/
theorem radialBasis_pair_eq_A01_add_B01_sqrt2 (α : Fin 3 → ℝ) (a C2 Δ b2_lo : ℝ) :
    (∑ j : Fin 3, α j * radialBasisVec3D a C2 Δ j) +
      b2_lo * rhoCoord (1 / 2) ^ 2 * (∑ j : Fin 3, α j * radialBasisVec3D a C2 (Δ + 2) j) =
    (radialPhiA α a C2 Δ +
      b2_lo * (17 * radialPhiA α a C2 (Δ + 2) - 24 * radialPhiB α a C2 (Δ + 2))) +
    (radialPhiB α a C2 Δ +
      b2_lo * (17 * radialPhiB α a C2 (Δ + 2) - 12 * radialPhiA α a C2 (Δ + 2))) *
      Real.sqrt 2 := by
  rw [radialBasis_dot_eq_A_add_B_sqrt2, radialBasis_dot_eq_A_add_B_sqrt2, rhoCoord_half_sq_eq]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination -12 * b2_lo * radialPhiB α a C2 (Δ + 2) * hs2

/-- A unitary 3D (`SO(4, 1)`) conformal block of scaling dimension `Δ` and even spin `ℓ`
for external scalar dimension `a = Δ_σ`, given by its convergent positive radial expansion
`g(x, 0) = ∑_{k=0}^∞ c_k ρ(1/2 + x)^{Δ + 2k}` with `c_0 > 0`, `c_1 = b_2(Δ, ℓ) c_0`,
`c_k ≥ 0` (`k ≥ 2`), and diagonal Casimir crossing vector `crossing3dVec`. -/
structure Unitary3DBlockData (a Δ : ℝ) (ℓ : ℕ) where
  /-- Positive radial expansion coefficients `c_k` in `g(x, 0) = ∑' k, c_k ρ(1/2 + x)^{Δ + 2k}`. -/
  c : ℕ → ℝ
  /-- 3D unitarity bound (`Δ > 1/2` for scalars `ℓ = 0`; `Δ ≥ ℓ + 1` for even spins `ℓ ≥ 2`). -/
  hunit : (ℓ = 0 ∧ 1 / 2 < Δ) ∨ (2 ≤ ℓ ∧ Even ℓ ∧ (ℓ : ℝ) + 1 ≤ Δ)
  /-- Strictly positive leading normalization `c_0 > 0`. -/
  hc0_pos : 0 < c 0
  /-- Exact 3D Casimir recursion ratio `c_1 = b_2(Δ, ℓ) · c_0`. -/
  hc1_eq : c 1 = casimir3d_b2 Δ ℓ * c 0
  /-- Reflection positivity of higher radial descendants `c_k ≥ 0` for all `k ≥ 2`. -/
  hck_nonneg : ∀ k : ℕ, 2 ≤ k → 0 ≤ c k
  /-- Summability of the 0th through 3rd radial-derivative series at `x = 0`. -/
  hsumm0 : Summable (fun k : ℕ => c k * radialPow (Δ + 2 * (k : ℝ)) 0)
  hsumm1 : Summable (fun k : ℕ => c k * deriv (radialPow (Δ + 2 * (k : ℝ))) 0)
  hsumm2 : Summable (fun k : ℕ => c k * deriv (deriv (radialPow (Δ + 2 * (k : ℝ)))) 0)
  hsumm3 : Summable (fun k : ℕ => c k * deriv (deriv (deriv (radialPow (Δ + 2 * (k : ℝ))))) 0)

/-- The 3D crossing derivative vector `(F_{1,0}, F_{3,0}, F_{1,2}) / (2 · 4^{-a})` of a unitary
3D conformal block. -/
noncomputable def Unitary3DBlockData.crossingVec {a Δ : ℝ} {ℓ : ℕ}
    (B : Unitary3DBlockData a Δ ℓ) : Fin 3 → ℝ :=
  crossing3dVec a (casimir3d Δ ℓ)
    (∑' k : ℕ, B.c k * radialPow (Δ + 2 * (k : ℝ)) 0)
    (∑' k : ℕ, B.c k * deriv (radialPow (Δ + 2 * (k : ℝ))) 0)
    (∑' k : ℕ, B.c k * deriv (deriv (radialPow (Δ + 2 * (k : ℝ)))) 0)
    (∑' k : ℕ, B.c k * deriv (deriv (deriv (radialPow (Δ + 2 * (k : ℝ))))) 0)

/-- Componentwise radial-series expansion of `B.crossingVec`. -/
theorem Unitary3DBlockData.crossingVec_eq_tsum {a Δ : ℝ} {ℓ : ℕ}
    (B : Unitary3DBlockData a Δ ℓ) (j : Fin 3) :
    Summable (fun k : ℕ =>
      B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
        radialBasisVec3D a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j) ∧
    B.crossingVec j =
      ∑' k : ℕ, B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
        radialBasisVec3D a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j := by
  have hterm : ∀ k : ℕ,
      B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
        radialBasisVec3D a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j =
      crossing3dVec a (casimir3d Δ ℓ)
        (B.c k * radialPow (Δ + 2 * (k : ℝ)) 0)
        (B.c k * deriv (radialPow (Δ + 2 * (k : ℝ))) 0)
        (B.c k * deriv (deriv (radialPow (Δ + 2 * (k : ℝ)))) 0)
        (B.c k * deriv (deriv (deriv (radialPow (Δ + 2 * (k : ℝ))))) 0) j := by
    intro k
    have hsc := crossing3dVec_radialPow_eq a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j
    rw [mul_assoc, ← hsc]
    fin_cases j <;> simp only [crossing3dVec] <;> ring
  simp_rw [hterm]
  fin_cases j
  · simp only [Unitary3DBlockData.crossingVec, crossing3dVec]
    have hS : Summable (fun k : ℕ =>
        B.c k * deriv (radialPow (Δ + 2 * (k : ℝ))) 0 -
        4 * a * (B.c k * radialPow (Δ + 2 * (k : ℝ)) 0)) :=
      B.hsumm1.sub (B.hsumm0.mul_left (4 * a))
    refine ⟨hS, ?_⟩
    rw [B.hsumm1.tsum_sub (B.hsumm0.mul_left (4 * a)), tsum_mul_left]
  · simp only [Unitary3DBlockData.crossingVec, crossing3dVec]
    have h1 := B.hsumm3.sub (B.hsumm2.mul_left (12 * a))
    have h2 := h1.add (B.hsumm1.mul_left (24 * a * (2 * a - 1)))
    have h3 := h2.sub (B.hsumm0.mul_left (32 * a * (a - 1) * (2 * a - 1)))
    refine ⟨h3, ?_⟩
    rw [h2.tsum_sub (B.hsumm0.mul_left _), h1.tsum_add (B.hsumm1.mul_left _),
      B.hsumm3.tsum_sub (B.hsumm2.mul_left _)]
    simp_rw [tsum_mul_left]
  · simp only [Unitary3DBlockData.crossingVec, crossing3dVec]
    have h1 := (B.hsumm3.mul_left (-(1 / 2 : ℝ))).add (B.hsumm2.mul_left (3 + 2 * a))
    have h2 := h1.add (B.hsumm1.mul_left (4 * casimir3d Δ ℓ + 6 - 20 * a))
    have h3 := h2.add (B.hsumm0.mul_left (-8 * (2 * a + 1) * casimir3d Δ ℓ + 32 * a * (a - 1)))
    refine ⟨h3, ?_⟩
    rw [h2.tsum_add (B.hsumm0.mul_left _), h1.tsum_add (B.hsumm1.mul_left _),
      (B.hsumm3.mul_left _).tsum_add (B.hsumm2.mul_left _)]
    simp_rw [tsum_mul_left]

/-- **Paired-leading + tail nonnegativity criterion for a unitary 3D conformal block:**
if `b2_lo ≤ b_2(Δ, ℓ)`, the paired `(k = 0, 1)` term
`Φ(Δ) + b2_lo · ρ(1/2)² · Φ(Δ + 2) ≥ 0`, and every shifted radial term `Φ(Δ + 2 + t) ≥ 0`
for `t ≥ 0`, then `α · B.crossingVec ≥ 0` for the entire infinite radial series! -/
theorem Unitary3DBlockData.functional_nonneg_of_pair_and_tail {a Δ b2_lo : ℝ} {ℓ : ℕ}
    (B : Unitary3DBlockData a Δ ℓ) (α : Fin 3 → ℝ)
    (hb2 : b2_lo ≤ casimir3d_b2 Δ ℓ)
    (hpair : 0 ≤ (∑ j : Fin 3, α j * radialBasisVec3D a (casimir3d Δ ℓ) Δ j) +
      b2_lo * rhoCoord (1 / 2) ^ 2 *
        (∑ j : Fin 3, α j * radialBasisVec3D a (casimir3d Δ ℓ) (Δ + 2) j))
    (htail : ∀ t : ℝ, 0 ≤ t →
      0 ≤ ∑ j : Fin 3, α j * radialBasisVec3D a (casimir3d Δ ℓ) (Δ + 2 + t) j) :
    0 ≤ ∑ j : Fin 3, α j * B.crossingVec j := by
  let f : ℕ → ℝ := fun k =>
    B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
      (∑ j : Fin 3, α j * radialBasisVec3D a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j)
  have hsumm_j : ∀ j : Fin 3, Summable (fun k : ℕ =>
      α j * (B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
        radialBasisVec3D a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j)) :=
    fun j => (B.crossingVec_eq_tsum j).1.mul_left (α j)
  have hdot_eq : (∑ j : Fin 3, α j * B.crossingVec j) = ∑' k : ℕ, f k := by
    calc (∑ j : Fin 3, α j * B.crossingVec j)
        = ∑ j : Fin 3, ∑' k : ℕ, α j * (B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
            radialBasisVec3D a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(B.crossingVec_eq_tsum j).2, tsum_mul_left]
      _ = ∑' k : ℕ, ∑ j : Fin 3, α j * (B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
            radialBasisVec3D a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j) :=
          (Summable.tsum_finsetSum fun j _ => hsumm_j j).symm
      _ = ∑' k : ℕ, f k := by
          congr 1; ext k; simp only [f, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_; ring
  have hsumm_f : Summable f := by
    have hsum := summable_sum (s := (Finset.univ : Finset (Fin 3))) fun j _ => hsumm_j j
    refine hsum.congr fun k => ?_
    simp only [f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [hdot_eq]
  have hsplit : ∑' k : ℕ, f k = f 0 + f 1 + ∑' k : ℕ, f (k + 2) := by
    have h1 := hsumm_f.sum_add_tsum_nat_add 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
    linarith
  rw [hsplit]
  have hrho_pos : 0 < rhoCoord (1 / 2) := rhoCoord_pos (by norm_num)
  have hr0_pos : 0 < radialPow Δ 0 := by
    unfold radialPow; rw [add_zero]; exact Real.rpow_pos_of_pos hrho_pos Δ
  have hr2_eq : radialPow (Δ + 2) 0 = radialPow Δ 0 * rhoCoord (1 / 2) ^ 2 := by
    unfold radialPow
    rw [add_zero, Real.rpow_add hrho_pos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hf01_nn : 0 ≤ f 0 + f 1 := by
    simp only [f, Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one, B.hc1_eq, hr2_eq]
    have hphi2_nn : 0 ≤ ∑ j : Fin 3, α j * radialBasisVec3D a (casimir3d Δ ℓ) (Δ + 2) j := by
      simpa using htail 0 le_rfl
    have hterm1 : 0 ≤ B.c 0 * radialPow Δ 0 *
        ((∑ j : Fin 3, α j * radialBasisVec3D a (casimir3d Δ ℓ) Δ j) +
          b2_lo * rhoCoord (1 / 2) ^ 2 *
            (∑ j : Fin 3, α j * radialBasisVec3D a (casimir3d Δ ℓ) (Δ + 2) j)) :=
      mul_nonneg (mul_nonneg B.hc0_pos.le hr0_pos.le) hpair
    have hterm2 : 0 ≤ (casimir3d_b2 Δ ℓ - b2_lo) * B.c 0 *
        (radialPow Δ 0 * rhoCoord (1 / 2) ^ 2) *
        (∑ j : Fin 3, α j * radialBasisVec3D a (casimir3d Δ ℓ) (Δ + 2) j) := by
      have hdiff : 0 ≤ casimir3d_b2 Δ ℓ - b2_lo := sub_nonneg.mpr hb2
      exact mul_nonneg (mul_nonneg (mul_nonneg hdiff B.hc0_pos.le)
        (mul_nonneg hr0_pos.le (sq_nonneg _))) hphi2_nn
    linarith
  have htail_nn : 0 ≤ ∑' k : ℕ, f (k + 2) := by
    refine tsum_nonneg fun k => ?_
    simp only [f]
    have hck : 0 ≤ B.c (k + 2) := B.hck_nonneg (k + 2) (by omega)
    have hrk : 0 ≤ radialPow (Δ + 2 * ((k + 2 : ℕ) : ℝ)) 0 := by
      unfold radialPow; rw [add_zero]; exact (Real.rpow_pos_of_pos hrho_pos _).le
    have hphik : 0 ≤ ∑ j : Fin 3, α j *
        radialBasisVec3D a (casimir3d Δ ℓ) (Δ + 2 * ((k + 2 : ℕ) : ℝ)) j := by
      have hrew : Δ + 2 * ((k + 2 : ℕ) : ℝ) = Δ + 2 + (2 * (k : ℝ) + 2) := by push_cast; ring
      rw [hrew]
      exact htail (2 * (k : ℝ) + 2) (by positivity)
    exact mul_nonneg (mul_nonneg hck hrk) hphik
  linarith

/-- Specialization of `functional_nonneg_of_pair_and_tail` when `ℓ = 0` via an equality proof. -/
theorem Unitary3DBlockData.functional_nonneg_of_scalar_pair_and_tail {a Δ b2_lo : ℝ} {ℓ : ℕ}
    (B : Unitary3DBlockData a Δ ℓ) (hℓ0 : ℓ = 0) (α : Fin 3 → ℝ)
    (hb2 : b2_lo ≤ casimir3d_b2 Δ 0)
    (hpair : 0 ≤ (∑ j : Fin 3, α j * radialBasisVec3D a (casimir3d Δ 0) Δ j) +
      b2_lo * rhoCoord (1 / 2) ^ 2 *
        (∑ j : Fin 3, α j * radialBasisVec3D a (casimir3d Δ 0) (Δ + 2) j))
    (htail : ∀ t : ℝ, 0 ≤ t →
      0 ≤ ∑ j : Fin 3, α j * radialBasisVec3D a (casimir3d Δ 0) (Δ + 2 + t) j) :
    0 ≤ ∑ j : Fin 3, α j * B.crossingVec j := by
  subst hℓ0
  exact B.functional_nonneg_of_pair_and_tail α hb2 hpair htail

/-- A unitary 3D (`SO(4, 1)`) conformal bootstrap crossing solution at external scalar dimension
`a = Δ_σ`, consisting of an arbitrary (possibly infinite) unitary spectrum of scalar and
even-spin primary operators satisfying the 3-component `(F_{1,0}, F_{3,0}, F_{1,2})` crossing
sum rule `V_id + ∑'_i p_i V_i = 0` with `p_i ≥ 0`. -/
structure Unitary3DCrossingSolution (a : ℝ) where
  /-- Index set of primary operators in the `σ × σ` OPE. -/
  ι : Type*
  /-- Squared OPE coefficients `p_i = λ_{σσO_i}² ≥ 0`. -/
  p : ι → ℝ
  /-- Scaling dimensions `Δ_i`. -/
  Δ : ι → ℝ
  /-- Even spins `ℓ_i ∈ {0, 2, 4, ...}`. -/
  ℓ : ι → ℕ
  /-- Unitary 3D conformal block data for each primary. -/
  block : ∀ i, Unitary3DBlockData a (Δ i) (ℓ i)
  /-- Unitarity (`p_i ≥ 0`). -/
  hp : ∀ i, 0 ≤ p i
  /-- Summability of each of the 3 crossing-derivative components. -/
  hsumm : ∀ j : Fin 3, Summable (fun i => p i * (block i).crossingVec j)
  /-- Exact 3D crossing equations `(F_{1,0}, F_{3,0}, F_{1,2}) = 0`. -/
  hcross : ∀ j : Fin 3, identity3dCrossingVec a j + ∑' i, p i * (block i).crossingVec j = 0

end Unitary3DBlock

/-! ## E. Certified 3D Rational Dual Certificates & Exclusion Theorems -/

section Certificates3D

/-- Exact rational dual functional for the 3D Ising external dimension `Δ_σ = 51815 / 100000`:
`α = (3423 / 500, 1, -87 / 50)`. -/
noncomputable def ising3dDualAlpha : Fin 3 → ℝ
  | ⟨0, _⟩ => 3423 / 500
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -(87 / 50)

/-- Exact identity-block strict positivity for `ising3dDualAlpha` at `Δ_σ = 51815 / 100000`. -/
theorem ising3dDualAlpha_identity_pos :
    0 < ∑ j : Fin 3, ising3dDualAlpha j * identity3dCrossingVec (51815 / 100000) j := by
  rw [Fin.sum_univ_three]
  simp only [ising3dDualAlpha, identity3dCrossingVec_0, identity3dCrossingVec_1,
    identity3dCrossingVec_2]
  norm_num

/-- **3D Ising scalar paired-leading positivity** (`ℓ = 0`, all real `Δ ≥ 42 / 25`,
using exact `b_2(Δ, 0) ≥ 107 / 100`). -/
theorem ising3dDualAlpha_scalar_pair_nonneg {Δ : ℝ} (hΔ : (42 : ℝ) / 25 ≤ Δ) :
    0 ≤ (∑ j : Fin 3, ising3dDualAlpha j *
          radialBasisVec3D (51815 / 100000) (casimir3d Δ 0) Δ j) +
      (107 / 100 : ℝ) * rhoCoord (1 / 2) ^ 2 *
        (∑ j : Fin 3, ising3dDualAlpha j *
          radialBasisVec3D (51815 / 100000) (casimir3d Δ 0) (Δ + 2) j) := by
  rw [radialBasis_pair_eq_A01_add_B01_sqrt2]
  set s : ℝ := Δ - 42 / 25 with hs_def
  have hs : 0 ≤ s := sub_nonneg.mpr hΔ
  have hΔs : Δ = 42 / 25 + s := by linarith
  have hB : 0 ≤ radialPhiB ising3dDualAlpha (51815 / 100000) (casimir3d Δ 0) Δ +
      (107 / 100 : ℝ) *
        (17 * radialPhiB ising3dDualAlpha (51815 / 100000) (casimir3d Δ 0) (Δ + 2) -
         12 * radialPhiA ising3dDualAlpha (51815 / 100000) (casimir3d Δ 0) (Δ + 2)) := by
    have hpoly : radialPhiB ising3dDualAlpha (51815 / 100000) (casimir3d Δ 0) Δ +
        (107 / 100 : ℝ) *
          (17 * radialPhiB ising3dDualAlpha (51815 / 100000) (casimir3d Δ 0) (Δ + 2) -
           12 * radialPhiA ising3dDualAlpha (51815 / 100000) (casimir3d Δ 0) (Δ + 2)) =
        (193969437663645387 : ℝ) / 3125000000000 +
        (47894602098383 : ℝ) / 1250000000 * s +
        (104380194 : ℝ) / 15625 * s ^ 2 +
        (7676 : ℝ) / 25 * s ^ 3 := by
      rw [hΔs]; simp only [radialPhiA, radialPhiB, ising3dDualAlpha, casimir3d]; push_cast; ring
    rw [hpoly]; positivity
  have hL : 0 ≤ (radialPhiA ising3dDualAlpha (51815 / 100000) (casimir3d Δ 0) Δ +
      (107 / 100 : ℝ) *
        (17 * radialPhiA ising3dDualAlpha (51815 / 100000) (casimir3d Δ 0) (Δ + 2) -
         24 * radialPhiB ising3dDualAlpha (51815 / 100000) (casimir3d Δ 0) (Δ + 2))) +
      ((14142135 : ℝ) / 10000000) *
      (radialPhiB ising3dDualAlpha (51815 / 100000) (casimir3d Δ 0) Δ +
        (107 / 100 : ℝ) *
          (17 * radialPhiB ising3dDualAlpha (51815 / 100000) (casimir3d Δ 0) (Δ + 2) -
           12 * radialPhiA ising3dDualAlpha (51815 / 100000) (casimir3d Δ 0) (Δ + 2))) := by
    have hpoly : (radialPhiA ising3dDualAlpha (51815 / 100000) (casimir3d Δ 0) Δ +
        (107 / 100 : ℝ) *
          (17 * radialPhiA ising3dDualAlpha (51815 / 100000) (casimir3d Δ 0) (Δ + 2) -
           24 * radialPhiB ising3dDualAlpha (51815 / 100000) (casimir3d Δ 0) (Δ + 2))) +
        ((14142135 : ℝ) / 10000000) *
        (radialPhiB ising3dDualAlpha (51815 / 100000) (casimir3d Δ 0) Δ +
          (107 / 100 : ℝ) *
            (17 * radialPhiB ising3dDualAlpha (51815 / 100000) (casimir3d Δ 0) (Δ + 2) -
             12 * radialPhiA ising3dDualAlpha (51815 / 100000) (casimir3d Δ 0) (Δ + 2))) =
        (184886907384516249 : ℝ) / 6250000000000000000 +
        (84583684171133541 : ℝ) / 2500000000000000 * s +
        (921694237419 : ℝ) / 15625000000 * s ^ 2 +
        (291751413 : ℝ) / 12500000 * s ^ 3 := by
      rw [hΔs]; simp only [radialPhiA, radialPhiB, ising3dDualAlpha, casimir3d]; push_cast; ring
    rw [hpoly]; positivity
  nlinarith [sqrt_two_gt_14142135]

/-- **3D Ising scalar radial-tail positivity** (`ℓ = 0`, all `Δ ≥ 42 / 25`, all `t ≥ 0`). -/
theorem ising3dDualAlpha_scalar_tail_nonneg {Δ t : ℝ} (hΔ : (42 : ℝ) / 25 ≤ Δ) (ht : 0 ≤ t) :
    0 ≤ ∑ j : Fin 3, ising3dDualAlpha j *
      radialBasisVec3D (51815 / 100000) (casimir3d Δ 0) (Δ + 2 + t) j := by
  rw [radialBasis_dot_eq_A_add_B_sqrt2]
  set s : ℝ := Δ - 42 / 25 with hs_def
  have hs : 0 ≤ s := sub_nonneg.mpr hΔ
  have hΔs : Δ = 42 / 25 + s := by linarith
  have hB : 0 ≤ radialPhiB ising3dDualAlpha (51815 / 100000) (casimir3d Δ 0) (Δ + 2 + t) := by
    have hpoly : radialPhiB ising3dDualAlpha (51815 / 100000) (casimir3d Δ 0) (Δ + 2 + t) =
        (149068056711 : ℝ) / 78125000 +
        (16610935057 : ℝ) / 12500000 * t +
        (206448 : ℝ) / 625 * t ^ 2 +
        (748 : ℝ) / 25 * t ^ 3 +
        (16380419857 : ℝ) / 12500000 * s +
        (409764 : ℝ) / 625 * s * t +
        (2244 : ℝ) / 25 * s * t ^ 2 +
        (6852 : ℝ) / 25 * s ^ 2 +
        (1896 : ℝ) / 25 * s ^ 2 * t +
        (16 : ℝ) * s ^ 3 := by
      rw [hΔs]; simp only [radialPhiB, ising3dDualAlpha, casimir3d]; push_cast; ring
    rw [hpoly]; positivity
  have hL : 0 ≤ radialPhiA ising3dDualAlpha (51815 / 100000) (casimir3d Δ 0) (Δ + 2 + t) +
      ((14142135 : ℝ) / 10000000) *
      radialPhiB ising3dDualAlpha (51815 / 100000) (casimir3d Δ 0) (Δ + 2 + t) := by
    have hpoly : radialPhiA ising3dDualAlpha (51815 / 100000) (casimir3d Δ 0) (Δ + 2 + t) +
        ((14142135 : ℝ) / 10000000) *
        radialPhiB ising3dDualAlpha (51815 / 100000) (casimir3d Δ 0) (Δ + 2 + t) =
        (92697801560489847 : ℝ) / 156250000000000 +
        (19234201146465339 : ℝ) / 25000000000000 * t +
        (24713342331 : ℝ) / 78125000 * t ^ 2 +
        (528915849 : ℝ) / 12500000 * t ^ 3 +
        (18837313394874939 : ℝ) / 25000000000000 * s +
        (195492080307 : ℝ) / 312500000 * s * t +
        (1586747547 : ℝ) / 12500000 * s * t ^ 2 +
        (3314315451 : ℝ) / 12500000 * s ^ 2 +
        (670337199 : ℝ) / 6250000 * s ^ 2 * t +
        (2828427 : ℝ) / 125000 * s ^ 3 := by
      rw [hΔs]; simp only [radialPhiA, radialPhiB, ising3dDualAlpha, casimir3d]; push_cast; ring
    rw [hpoly]; positivity
  nlinarith [sqrt_two_gt_14142135]

/-- **3D Ising all-spins paired-leading positivity** (all spins `ℓ ≥ 2`, all real `Δ ≥ ℓ + 1`,
using universal `b_2(Δ, ℓ) ≥ 1`). -/
theorem ising3dDualAlpha_spin_pair_nonneg {Δ : ℝ} {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 ≤ Δ) :
    0 ≤ (∑ j : Fin 3, ising3dDualAlpha j *
          radialBasisVec3D (51815 / 100000) (casimir3d Δ ℓ) Δ j) +
      (1 : ℝ) * rhoCoord (1 / 2) ^ 2 *
        (∑ j : Fin 3, ising3dDualAlpha j *
          radialBasisVec3D (51815 / 100000) (casimir3d Δ ℓ) (Δ + 2) j) := by
  rw [radialBasis_pair_eq_A01_add_B01_sqrt2]
  set m : ℝ := (ℓ : ℝ) - 2
  set s : ℝ := Δ - ((ℓ : ℝ) + 1)
  have hm : 0 ≤ m := by
    have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hs : 0 ≤ s := sub_nonneg.mpr hΔ
  have hℓm : (ℓ : ℝ) = 2 + m := by linarith
  have hΔms : Δ = 3 + m + s := by linarith
  have hB : 0 ≤ radialPhiB ising3dDualAlpha (51815 / 100000) (casimir3d Δ ℓ) Δ +
      (1 : ℝ) *
        (17 * radialPhiB ising3dDualAlpha (51815 / 100000) (casimir3d Δ ℓ) (Δ + 2) -
         12 * radialPhiA ising3dDualAlpha (51815 / 100000) (casimir3d Δ ℓ) (Δ + 2)) := by
    have hpoly : radialPhiB ising3dDualAlpha (51815 / 100000) (casimir3d Δ ℓ) Δ +
        (1 : ℝ) *
          (17 * radialPhiB ising3dDualAlpha (51815 / 100000) (casimir3d Δ ℓ) (Δ + 2) -
           12 * radialPhiA ising3dDualAlpha (51815 / 100000) (casimir3d Δ ℓ) (Δ + 2)) =
        (3359194206728241 : ℝ) / 31250000000 +
        (327112579113 : ℝ) / 6250000 * s +
        (4619868 : ℝ) / 625 * s ^ 2 +
        (288 : ℝ) * s ^ 3 +
        (278203093113 : ℝ) / 6250000 * m +
        (8456736 : ℝ) / 625 * m * s +
        (864 : ℝ) * m * s ^ 2 +
        (71466957 : ℝ) / 15625 * m ^ 2 +
        (15336 : ℝ) / 25 * m ^ 2 * s +
        (936 : ℝ) / 25 * m ^ 3 := by
      simp only [radialPhiA, radialPhiB, ising3dDualAlpha, casimir3d]
      rw [hΔms, hℓm]; ring
    rw [hpoly]; positivity
  have hL : 0 ≤ (radialPhiA ising3dDualAlpha (51815 / 100000) (casimir3d Δ ℓ) Δ +
      (1 : ℝ) *
        (17 * radialPhiA ising3dDualAlpha (51815 / 100000) (casimir3d Δ ℓ) (Δ + 2) -
         24 * radialPhiB ising3dDualAlpha (51815 / 100000) (casimir3d Δ ℓ) (Δ + 2))) +
      ((14142135 : ℝ) / 10000000) *
      (radialPhiB ising3dDualAlpha (51815 / 100000) (casimir3d Δ ℓ) Δ +
        (1 : ℝ) *
          (17 * radialPhiB ising3dDualAlpha (51815 / 100000) (casimir3d Δ ℓ) (Δ + 2) -
           12 * radialPhiA ising3dDualAlpha (51815 / 100000) (casimir3d Δ ℓ) (Δ + 2))) := by
    have hpoly : (radialPhiA ising3dDualAlpha (51815 / 100000) (casimir3d Δ ℓ) Δ +
        (1 : ℝ) *
          (17 * radialPhiA ising3dDualAlpha (51815 / 100000) (casimir3d Δ ℓ) (Δ + 2) -
           24 * radialPhiB ising3dDualAlpha (51815 / 100000) (casimir3d Δ ℓ) (Δ + 2))) +
        ((14142135 : ℝ) / 10000000) *
        (radialPhiB ising3dDualAlpha (51815 / 100000) (casimir3d Δ ℓ) Δ +
          (1 : ℝ) *
            (17 * radialPhiB ising3dDualAlpha (51815 / 100000) (casimir3d Δ ℓ) (Δ + 2) -
             12 * radialPhiA ising3dDualAlpha (51815 / 100000) (casimir3d Δ ℓ) (Δ + 2))) =
        (10659789015506907 : ℝ) / 62500000000000000 +
        (2334197834845251 : ℝ) / 12500000000000 * s +
        (47088846909 : ℝ) / 312500000 * s ^ 2 +
        (1455843 : ℝ) / 62500 * s ^ 3 +
        (285745076323251 : ℝ) / 12500000000000 * m +
        (7814138571 : ℝ) / 39062500 * m * s +
        (4367529 : ℝ) / 62500 * m * s ^ 2 +
        (518199786639 : ℝ) / 31250000000 * m ^ 2 +
        (310094559 : ℝ) / 6250000 * m ^ 2 * s +
        (18925959 : ℝ) / 6250000 * m ^ 3 := by
      simp only [radialPhiA, radialPhiB, ising3dDualAlpha, casimir3d]
      rw [hΔms, hℓm]; ring
    rw [hpoly]; positivity
  nlinarith [sqrt_two_gt_14142135]

/-- **3D Ising all-spins radial-tail positivity** (all spins `ℓ ≥ 2`, all `Δ ≥ ℓ + 1`, `t ≥ 0`). -/
theorem ising3dDualAlpha_spin_tail_nonneg {Δ t : ℝ} {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 ≤ Δ) (ht : 0 ≤ t) :
    0 ≤ ∑ j : Fin 3, ising3dDualAlpha j *
      radialBasisVec3D (51815 / 100000) (casimir3d Δ ℓ) (Δ + 2 + t) j := by
  rw [radialBasis_dot_eq_A_add_B_sqrt2]
  set m : ℝ := (ℓ : ℝ) - 2
  set s : ℝ := Δ - ((ℓ : ℝ) + 1)
  have hm : 0 ≤ m := by
    have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hs : 0 ≤ s := sub_nonneg.mpr hΔ
  have hℓm : (ℓ : ℝ) = 2 + m := by linarith
  have hΔms : Δ = 3 + m + s := by linarith
  have hB : 0 ≤ radialPhiB ising3dDualAlpha (51815 / 100000) (casimir3d Δ ℓ) (Δ + 2 + t) := by
    have hpoly : radialPhiB ising3dDualAlpha (51815 / 100000) (casimir3d Δ ℓ) (Δ + 2 + t) =
        (9336499857 : ℝ) / 2500000 +
        (28036499857 : ℝ) / 12500000 * t +
        (2244 : ℝ) / 5 * t ^ 2 +
        (748 : ℝ) / 25 * t ^ 3 +
        (25426499857 : ℝ) / 12500000 * s +
        (21396 : ℝ) / 25 * s * t +
        (2244 : ℝ) / 25 * s * t ^ 2 +
        (8436 : ℝ) / 25 * s ^ 2 +
        (1896 : ℝ) / 25 * s ^ 2 * t +
        (16 : ℝ) * s ^ 3 +
        (21076499857 : ℝ) / 12500000 * m +
        (19656 : ℝ) / 25 * m * t +
        (2244 : ℝ) / 25 * m * t ^ 2 +
        (15132 : ℝ) / 25 * m * s +
        (3792 : ℝ) / 25 * m * s * t +
        (48 : ℝ) * m * s ^ 2 +
        (4956 : ℝ) / 25 * m ^ 2 +
        (1548 : ℝ) / 25 * m ^ 2 * t +
        (852 : ℝ) / 25 * m ^ 2 * s +
        (52 : ℝ) / 25 * m ^ 3 := by
      simp only [radialPhiB, ising3dDualAlpha, casimir3d]
      rw [hΔms, hℓm]; ring
    rw [hpoly]; positivity
  have hL : 0 ≤ radialPhiA ising3dDualAlpha (51815 / 100000) (casimir3d Δ ℓ) (Δ + 2 + t) +
      ((14142135 : ℝ) / 10000000) *
      radialPhiB ising3dDualAlpha (51815 / 100000) (casimir3d Δ ℓ) (Δ + 2 + t) := by
    have hpoly : radialPhiA ising3dDualAlpha (51815 / 100000) (casimir3d Δ ℓ) (Δ + 2 + t) +
        ((14142135 : ℝ) / 10000000) *
        radialPhiB ising3dDualAlpha (51815 / 100000) (casimir3d Δ ℓ) (Δ + 2 + t) =
        (8407018438525059 : ℝ) / 5000000000000 +
        (41597269181034939 : ℝ) / 25000000000000 * t +
        (1209728307 : ℝ) / 2500000 * t ^ 2 +
        (528915849 : ℝ) / 12500000 * t ^ 3 +
        (36340971911034939 : ℝ) / 25000000000000 * s +
        (11359063623 : ℝ) / 12500000 * s * t +
        (1586747547 : ℝ) / 12500000 * s * t ^ 2 +
        (4434372543 : ℝ) / 12500000 * s ^ 2 +
        (670337199 : ℝ) / 6250000 * s ^ 2 * t +
        (2828427 : ℝ) / 125000 * s ^ 3 +
        (27580476461034939 : ℝ) / 25000000000000 * m +
        (5064348939 : ℝ) / 6250000 * m * t +
        (1586747547 : ℝ) / 12500000 * m * t ^ 2 +
        (7638379341 : ℝ) / 12500000 * m * s +
        (670337199 : ℝ) / 3125000 * m * s * t +
        (8485281 : ℝ) / 125000 * m * s ^ 2 +
        (2327957253 : ℝ) / 12500000 * m ^ 2 +
        (1094601249 : ℝ) / 12500000 * m ^ 2 * t +
        (602454951 : ℝ) / 12500000 * m ^ 2 * s +
        (36769551 : ℝ) / 12500000 * m ^ 3 := by
      simp only [radialPhiA, radialPhiB, ising3dDualAlpha, casimir3d]
      rw [hΔms, hℓm]; ring
    rw [hpoly]; positivity
  nlinarith [sqrt_two_gt_14142135]

/-- **Headline genuine 3D (`SO(4, 1)`) conformal bootstrap exclusion theorem at
`Δ_σ = 51815 / 100000`:**
every unitary 3D crossing-symmetric spectrum (with arbitrary scalar and even-spin operators
`ℓ = 0, 2, 4, ...`, zero finite-grid truncation) at `Δ_σ = 51815 / 100000` MUST contain a scalar
(`ℓ = 0`) primary operator `ε` satisfying:
* **`Δ_ε < 42 / 25` (`= 1.68`)**
* **`ν = 1 / (3 - Δ_ε) < 25 / 33` (`≈ 0.7576`)**. -/
theorem bootstrap3d_ising_all_spins_gap_and_nu_bound
    (S : Unitary3DCrossingSolution (51815 / 100000)) :
    ∃ i : S.ι, S.ℓ i = 0 ∧ S.Δ i < (42 : ℝ) / 25 ∧
      1 / (3 - S.Δ i) < (25 : ℝ) / 33 := by
  by_contra hno
  push Not at hno
  have hpos : ∀ i : S.ι, 0 ≤ ∑ j : Fin 3, ising3dDualAlpha j * (S.block i).crossingVec j := by
    intro i
    rcases (S.block i).hunit with ⟨hℓ0, _⟩ | ⟨hℓ2, _, hΔ_u⟩
    · have hΔ_ge : (42 : ℝ) / 25 ≤ S.Δ i := by
        by_contra hlt
        push Not at hlt
        have hnu : 1 / (3 - S.Δ i) < (25 : ℝ) / 33 := by
          rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
        exact not_lt_of_ge (hno i hℓ0 hlt) hnu
      exact (S.block i).functional_nonneg_of_scalar_pair_and_tail hℓ0 ising3dDualAlpha
        (casimir3d_b2_scalar_ge_107_div_100 hΔ_ge)
        (ising3dDualAlpha_scalar_pair_nonneg hΔ_ge)
        (fun t ht => ising3dDualAlpha_scalar_tail_nonneg hΔ_ge ht)
    · exact (S.block i).functional_nonneg_of_pair_and_tail ising3dDualAlpha
        (casimir3d_b2_ge_one (Or.inr ⟨by omega, hΔ_u⟩))
        (ising3dDualAlpha_spin_pair_nonneg hℓ2 hΔ_u)
        (fun t ht => ising3dDualAlpha_spin_tail_nonneg hℓ2 hΔ_u ht)
  exact bootstrap_exclusion_tsum S.p (fun i => (S.block i).crossingVec)
    (identity3dCrossingVec (51815 / 100000)) ising3dDualAlpha
    S.hp S.hsumm S.hcross ising3dDualAlpha_identity_pos hpos

/-! ### Uniform 3D Bootstrap Strip Certificate (`Δ_σ ∈ [1/2, 55/100]`, `Δ_ε < 2`, `ν < 1`) -/

/-- Uniform rational dual functional `α = (53 / 10, 1, -7 / 5)` for the entire 3D unitary strip
`Δ_σ ∈ [1/2, 55/100]` (`η ∈ [0, 1/10]`). -/
noncomputable def uniform3dDualAlpha : Fin 3 → ℝ
  | ⟨0, _⟩ => 53 / 10
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -(7 / 5)

/-- Affine-in-`a` rational part `A_aff(a, C2, p)` bounding `radialPhiA uniform3dDualAlpha` from
below across `a ∈ [1/2, 11/20]`. -/
noncomputable def uniformAffA (a C2 p : ℝ) : ℝ :=
  22 / 100 + (-24 - 96 * a + (-(7 / 5)) * (36 + 16 * a)) * p ^ 2 +
    (-(7 / 5)) * (-8 * (2 * a + 1)) * C2

/-- Affine-in-`a` `√2`-part `B_aff(a, C2, p)` bounding `radialPhiB uniform3dDualAlpha` from
below across `a ∈ [1/2, 11/20]` (via `a² ≥ a - 1/4`). -/
noncomputable def uniformAffB (a C2 p : ℝ) : ℝ :=
  (16 - 8 * (-(7 / 5))) * p ^ 3 + (8 * (-(7 / 5))) * C2 * p +
    (2 * (53 / 10) + 14 - 24 * a + 96 * (a - 1 / 4) + (-(7 / 5)) * (-1 - 44 * a)) * p

/-- Exact identity-block strict lower bound `22 / 100 ≤ α · V_id(a)` for all `a ∈ [1/2, 11/20]`. -/
theorem uniform3dDualAlpha_identity_ge {a : ℝ} (ha0 : (1 / 2 : ℝ) ≤ a) (ha1 : a ≤ 11 / 20) :
    (22 : ℝ) / 100 ≤ ∑ j : Fin 3, uniform3dDualAlpha j * identity3dCrossingVec a j := by
  rw [Fin.sum_univ_three]
  simp only [uniform3dDualAlpha, identity3dCrossingVec_0, identity3dCrossingVec_1,
    identity3dCrossingVec_2]
  set u : ℝ := a - 1 / 2 with hu_def
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u ≤ 1 / 20 := by linarith
  have hau : a = 1 / 2 + u := by linarith
  rw [hau]
  have hpoly : (53 / 10 : ℝ) * (-4 * (1 / 2 + u)) +
      1 * (-32 * (1 / 2 + u) * (1 / 2 + u - 1) * (2 * (1 / 2 + u) - 1)) +
      -(7 / 5) * (32 * (1 / 2 + u) * (1 / 2 + u - 1)) - 22 / 100 =
      (1 / 20 - u) * (38 / 5 + 48 * u + 64 * u ^ 2) := by ring
  have hnn : 0 ≤ (1 / 20 - u) * (38 / 5 + 48 * u + 64 * u ^ 2) := by
    have h1 : 0 ≤ 1 / 20 - u := by linarith
    have h2 : 0 ≤ 38 / 5 + 48 * u + 64 * u ^ 2 := by positivity
    exact mul_nonneg h1 h2
  linarith

/-- Pointwise affine-in-`a` lower bound on `uniform3dDualAlpha · radialBasisVec3D` for `p ≥ 0`. -/
theorem uniform3d_basis_ge_aff {a C2 p : ℝ} (ha0 : (1 / 2 : ℝ) ≤ a) (ha1 : a ≤ 11 / 20)
    (hp : 0 ≤ p) :
    uniformAffA a C2 p + uniformAffB a C2 p * Real.sqrt 2 ≤
      ∑ j : Fin 3, uniform3dDualAlpha j * radialBasisVec3D a C2 p j := by
  rw [radialBasis_dot_eq_A_add_B_sqrt2]
  have hid := uniform3dDualAlpha_identity_ge ha0 ha1
  rw [Fin.sum_univ_three] at hid
  simp only [uniform3dDualAlpha, identity3dCrossingVec_0, identity3dCrossingVec_1,
    identity3dCrossingVec_2] at hid
  have hA : uniformAffA a C2 p ≤ radialPhiA uniform3dDualAlpha a C2 p := by
    simp only [uniformAffA, radialPhiA, uniform3dDualAlpha]
    linarith
  have hB : uniformAffB a C2 p ≤ radialPhiB uniform3dDualAlpha a C2 p := by
    simp only [uniformAffB, radialPhiB, uniform3dDualAlpha]
    have hsq : 0 ≤ (a - 1 / 2) ^ 2 := sq_nonneg _
    nlinarith
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- Exact affine endpoint interpolation for `uniformAffA + uniformAffB * √2` on `[1/2, 11/20]`. -/
theorem uniformAff_convex_eq (a C2 p : ℝ) :
    uniformAffA a C2 p + uniformAffB a C2 p * Real.sqrt 2 =
      (20 * (11 / 20 - a)) *
        (uniformAffA (1 / 2) C2 p + uniformAffB (1 / 2) C2 p * Real.sqrt 2) +
      (20 * (a - 1 / 2)) *
        (uniformAffA (11 / 20) C2 p + uniformAffB (11 / 20) C2 p * Real.sqrt 2) := by
  simp only [uniformAffA, uniformAffB]; ring

/-- Endpoint scalar pair nonnegativity for `uniformAff` (`Δ ≥ 2`) at `a = 1/2` and `a = 11/20`. -/
private theorem uniformAff_scalar_pair_endpoints {Δ : ℝ} (hΔ : 2 ≤ Δ) :
    (0 ≤ (uniformAffA (1 / 2) (casimir3d Δ 0) Δ +
          uniformAffB (1 / 2) (casimir3d Δ 0) Δ * Real.sqrt 2) +
        rhoCoord (1 / 2) ^ 2 *
          (uniformAffA (1 / 2) (casimir3d Δ 0) (Δ + 2) +
           uniformAffB (1 / 2) (casimir3d Δ 0) (Δ + 2) * Real.sqrt 2)) ∧
    (0 ≤ (uniformAffA (11 / 20) (casimir3d Δ 0) Δ +
          uniformAffB (11 / 20) (casimir3d Δ 0) Δ * Real.sqrt 2) +
        rhoCoord (1 / 2) ^ 2 *
          (uniformAffA (11 / 20) (casimir3d Δ 0) (Δ + 2) +
           uniformAffB (11 / 20) (casimir3d Δ 0) (Δ + 2) * Real.sqrt 2)) := by
  set s : ℝ := Δ - 2 with hs_def
  have hs : 0 ≤ s := sub_nonneg.mpr hΔ
  have hΔs : Δ = 2 + s := by linarith
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · rw [rhoCoord_half_sq_eq]
    set A0 := uniformAffA (1 / 2) (casimir3d Δ 0) Δ
    set B0 := uniformAffB (1 / 2) (casimir3d Δ 0) Δ
    set A1 := uniformAffA (1 / 2) (casimir3d Δ 0) (Δ + 2)
    set B1 := uniformAffB (1 / 2) (casimir3d Δ 0) (Δ + 2)
    have hrew : (A0 + B0 * Real.sqrt 2) + (17 - 12 * Real.sqrt 2) * (A1 + B1 * Real.sqrt 2) =
        (A0 + 17 * A1 - 24 * B1) + (B0 + 17 * B1 - 12 * A1) * Real.sqrt 2 := by
      linear_combination -12 * B1 * hs2
    rw [hrew]
    have hB : 0 ≤ B0 + 17 * B1 - 12 * A1 := by
      have hp : B0 + 17 * B1 - 12 * A1 =
          (1559534 : ℝ) / 25 + 35936 * s + (30304 : ℝ) / 5 * s ^ 2 + 288 * s ^ 3 := by
        simp only [B0, A1, B1, uniformAffA, uniformAffB, casimir3d]
        rw [hΔs]; push_cast; ring
      rw [hp]; positivity
    have hL : 0 ≤ (A0 + 17 * A1 - 24 * B1) +
        ((14142135 : ℝ) / 10000000) * (B0 + 17 * B1 - 12 * A1) := by
      have hp : (A0 + 17 * A1 - 24 * B1) +
          ((14142135 : ℝ) / 10000000) * (B0 + 17 * B1 - 12 * A1) =
          (253036509 : ℝ) / 25000000 + (4523521 : ℝ) / 62500 * s +
          (25020369 : ℝ) / 312500 * s ^ 2 + (1455843 : ℝ) / 62500 * s ^ 3 := by
        simp only [A0, B0, A1, B1, uniformAffA, uniformAffB, casimir3d]
        rw [hΔs]; push_cast; ring
      rw [hp]; positivity
    nlinarith [sqrt_two_gt_14142135]
  · rw [rhoCoord_half_sq_eq]
    set A0 := uniformAffA (11 / 20) (casimir3d Δ 0) Δ
    set B0 := uniformAffB (11 / 20) (casimir3d Δ 0) Δ
    set A1 := uniformAffA (11 / 20) (casimir3d Δ 0) (Δ + 2)
    set B1 := uniformAffB (11 / 20) (casimir3d Δ 0) (Δ + 2)
    have hrew : (A0 + B0 * Real.sqrt 2) + (17 - 12 * Real.sqrt 2) * (A1 + B1 * Real.sqrt 2) =
        (A0 + 17 * A1 - 24 * B1) + (B0 + 17 * B1 - 12 * A1) * Real.sqrt 2 := by
      linear_combination -12 * B1 * hs2
    rw [hrew]
    have hB : 0 ≤ B0 + 17 * B1 - 12 * A1 := by
      have hp : B0 + 17 * B1 - 12 * A1 =
          (1600312 : ℝ) / 25 + (915278 : ℝ) / 25 * s +
          (30592 : ℝ) / 5 * s ^ 2 + 288 * s ^ 3 := by
        simp only [B0, A1, B1, uniformAffA, uniformAffB, casimir3d]
        rw [hΔs]; push_cast; ring
      rw [hp]; positivity
    have hL : 0 ≤ (A0 + 17 * A1 - 24 * B1) +
        ((14142135 : ℝ) / 10000000) * (B0 + 17 * B1 - 12 * A1) := by
      have hp : (A0 + 17 * A1 - 24 * B1) +
          ((14142135 : ℝ) / 10000000) * (B0 + 17 * B1 - 12 * A1) =
          (8458653 : ℝ) / 6250000 + (1454503853 : ℝ) / 25000000 * s +
          (5869053 : ℝ) / 78125 * s ^ 2 + (1455843 : ℝ) / 62500 * s ^ 3 := by
        simp only [A0, B0, A1, B1, uniformAffA, uniformAffB, casimir3d]
        rw [hΔs]; push_cast; ring
      rw [hp]; positivity
    nlinarith [sqrt_two_gt_14142135]

/-- Endpoint scalar tail nonnegativity for `uniformAff` (`Δ ≥ 2`, `t ≥ 0`). -/
private theorem uniformAff_scalar_tail_endpoints {Δ t : ℝ} (hΔ : 2 ≤ Δ) (ht : 0 ≤ t) :
    (0 ≤ uniformAffA (1 / 2) (casimir3d Δ 0) (Δ + 2 + t) +
        uniformAffB (1 / 2) (casimir3d Δ 0) (Δ + 2 + t) * Real.sqrt 2) ∧
    (0 ≤ uniformAffA (11 / 20) (casimir3d Δ 0) (Δ + 2 + t) +
        uniformAffB (11 / 20) (casimir3d Δ 0) (Δ + 2 + t) * Real.sqrt 2) := by
  set s : ℝ := Δ - 2 with hs_def
  have hs : 0 ≤ s := sub_nonneg.mpr hΔ
  have hΔs : Δ = 2 + s := by linarith
  constructor
  · have hB : 0 ≤ uniformAffB (1 / 2) (casimir3d Δ 0) (Δ + 2 + t) := by
      have hp : uniformAffB (1 / 2) (casimir3d Δ 0) (Δ + 2 + t) =
          (10528 : ℝ) / 5 + (6984 : ℝ) / 5 * t + (1632 : ℝ) / 5 * t ^ 2 +
          (136 : ℝ) / 5 * t ^ 3 + 1352 * s + (3208 : ℝ) / 5 * s * t +
          (408 : ℝ) / 5 * s * t ^ 2 + (1352 : ℝ) / 5 * s ^ 2 +
          (352 : ℝ) / 5 * s ^ 2 * t + 16 * s ^ 3 := by
        simp only [uniformAffB, casimir3d]; rw [hΔs]; push_cast; ring
      rw [hp]; positivity
    have hL : 0 ≤ uniformAffA (1 / 2) (casimir3d Δ 0) (Δ + 2 + t) +
        ((14142135 : ℝ) / 10000000) * uniformAffB (1 / 2) (casimir3d Δ 0) (Δ + 2 + t) := by
      have hp : uniformAffA (1 / 2) (casimir3d Δ 0) (Δ + 2 + t) +
          ((14142135 : ℝ) / 10000000) * uniformAffB (1 / 2) (casimir3d Δ 0) (Δ + 2 + t) =
          (248621233 : ℝ) / 312500 + (1133216771 : ℝ) / 1250000 * t +
          (102499777 : ℝ) / 312500 * t ^ 2 + (48083259 : ℝ) / 1250000 * t ^ 3 +
          (216404163 : ℝ) / 250000 * s + (800199227 : ℝ) / 1250000 * s * t +
          (144249777 : ℝ) / 1250000 * s * t ^ 2 + (339004163 : ℝ) / 1250000 * s ^ 2 +
          (31112697 : ℝ) / 312500 * s ^ 2 * t + (2828427 : ℝ) / 125000 * s ^ 3 := by
        simp only [uniformAffA, uniformAffB, casimir3d]; rw [hΔs]; push_cast; ring
      rw [hp]; positivity
    nlinarith [sqrt_two_gt_14142135]
  · have hB : 0 ≤ uniformAffB (11 / 20) (casimir3d Δ 0) (Δ + 2 + t) := by
      have hp : uniformAffB (11 / 20) (casimir3d Δ 0) (Δ + 2 + t) =
          (53308 : ℝ) / 25 + (35087 : ℝ) / 25 * t + (1632 : ℝ) / 5 * t ^ 2 +
          (136 : ℝ) / 5 * t ^ 3 + (33967 : ℝ) / 25 * s + (3208 : ℝ) / 5 * s * t +
          (408 : ℝ) / 5 * s * t ^ 2 + (1352 : ℝ) / 5 * s ^ 2 +
          (352 : ℝ) / 5 * s ^ 2 * t + 16 * s ^ 3 := by
        simp only [uniformAffB, casimir3d]; rw [hΔs]; push_cast; ring
      rw [hp]; positivity
    have hL : 0 ≤ uniformAffA (11 / 20) (casimir3d Δ 0) (Δ + 2 + t) +
        ((14142135 : ℝ) / 10000000) * uniformAffB (11 / 20) (casimir3d Δ 0) (Δ + 2 + t) := by
      have hp : uniformAffA (11 / 20) (casimir3d Δ 0) (Δ + 2 + t) +
          ((14142135 : ℝ) / 10000000) * uniformAffB (11 / 20) (casimir3d Δ 0) (Δ + 2 + t) =
          (9205196629 : ℝ) / 12500000 + (43433018149 : ℝ) / 50000000 * t +
          (100649777 : ℝ) / 312500 * t ^ 2 + (48083259 : ℝ) / 1250000 * t ^ 3 +
          (41441179909 : ℝ) / 50000000 * s + (785399227 : ℝ) / 1250000 * s * t +
          (144249777 : ℝ) / 1250000 * s * t ^ 2 + (333004163 : ℝ) / 1250000 * s ^ 2 +
          (31112697 : ℝ) / 312500 * s ^ 2 * t + (2828427 : ℝ) / 125000 * s ^ 3 := by
        simp only [uniformAffA, uniformAffB, casimir3d]; rw [hΔs]; push_cast; ring
      rw [hp]; positivity
    nlinarith [sqrt_two_gt_14142135]

/-- Endpoint all-spins pair nonnegativity for `uniformAff` (`ℓ ≥ 2`, `Δ ≥ ℓ + 1`). -/
private theorem uniformAff_spin_pair_endpoints {Δ : ℝ} {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 ≤ Δ) :
    (0 ≤ (uniformAffA (1 / 2) (casimir3d Δ ℓ) Δ +
          uniformAffB (1 / 2) (casimir3d Δ ℓ) Δ * Real.sqrt 2) +
        rhoCoord (1 / 2) ^ 2 *
          (uniformAffA (1 / 2) (casimir3d Δ ℓ) (Δ + 2) +
           uniformAffB (1 / 2) (casimir3d Δ ℓ) (Δ + 2) * Real.sqrt 2)) ∧
    (0 ≤ (uniformAffA (11 / 20) (casimir3d Δ ℓ) Δ +
          uniformAffB (11 / 20) (casimir3d Δ ℓ) Δ * Real.sqrt 2) +
        rhoCoord (1 / 2) ^ 2 *
          (uniformAffA (11 / 20) (casimir3d Δ ℓ) (Δ + 2) +
           uniformAffB (11 / 20) (casimir3d Δ ℓ) (Δ + 2) * Real.sqrt 2)) := by
  set m : ℝ := (ℓ : ℝ) - 2 with hm_def
  set s : ℝ := Δ - ((ℓ : ℝ) + 1) with hs_def
  have hm : 0 ≤ m := by
    have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hs : 0 ≤ s := sub_nonneg.mpr hΔ
  have hℓm : (ℓ : ℝ) = 2 + m := by linarith
  have hΔms : Δ = 3 + m + s := by linarith
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · rw [rhoCoord_half_sq_eq]
    set A0 := uniformAffA (1 / 2) (casimir3d Δ ℓ) Δ
    set B0 := uniformAffB (1 / 2) (casimir3d Δ ℓ) Δ
    set A1 := uniformAffA (1 / 2) (casimir3d Δ ℓ) (Δ + 2)
    set B1 := uniformAffB (1 / 2) (casimir3d Δ ℓ) (Δ + 2)
    have hrew : (A0 + B0 * Real.sqrt 2) + (17 - 12 * Real.sqrt 2) * (A1 + B1 * Real.sqrt 2) =
        (A0 + 17 * A1 - 24 * B1) + (B0 + 17 * B1 - 12 * A1) * Real.sqrt 2 := by
      linear_combination -12 * B1 * hs2
    rw [hrew]
    have hB : 0 ≤ B0 + 17 * B1 - 12 * A1 := by
      have hp : B0 + 17 * B1 - 12 * A1 =
          (2428494 : ℝ) / 25 + 47712 * s + (34624 : ℝ) / 5 * s ^ 2 + 288 * s ^ 3 +
          41440 * m + (64208 : ℝ) / 5 * m * s + 864 * m * s ^ 2 +
          (23312 : ℝ) / 5 * m ^ 2 + (3312 : ℝ) / 5 * m ^ 2 * s +
          (432 : ℝ) / 5 * m ^ 3 := by
        simp only [B0, A1, B1, uniformAffA, uniformAffB, casimir3d]
        rw [hΔms, hℓm]; ring
      rw [hp]; positivity
    have hL : 0 ≤ (A0 + 17 * A1 - 24 * B1) +
        ((14142135 : ℝ) / 10000000) * (B0 + 17 * B1 - 12 * A1) := by
      have hp : (A0 + 17 * A1 - 24 * B1) +
          ((14142135 : ℝ) / 10000000) * (B0 + 17 * B1 - 12 * A1) =
          (627999469 : ℝ) / 25000000 + (12784657 : ℝ) / 62500 * s +
          (23429007 : ℝ) / 156250 * s ^ 2 + (1455843 : ℝ) / 62500 * s ^ 3 +
          (882593 : ℝ) / 12500 * m + (136477551 : ℝ) / 625000 * m * s +
          (4367529 : ℝ) / 62500 * m * s ^ 2 + (26018139 : ℝ) / 625000 * m ^ 2 +
          (33484389 : ℝ) / 625000 * m ^ 2 * s + (4367529 : ℝ) / 625000 * m ^ 3 := by
        simp only [A0, B0, A1, B1, uniformAffA, uniformAffB, casimir3d]
        rw [hΔms, hℓm]; ring
      rw [hp]; positivity
    nlinarith [sqrt_two_gt_14142135]
  · rw [rhoCoord_half_sq_eq]
    set A0 := uniformAffA (11 / 20) (casimir3d Δ ℓ) Δ
    set B0 := uniformAffB (11 / 20) (casimir3d Δ ℓ) Δ
    set A1 := uniformAffA (11 / 20) (casimir3d Δ ℓ) (Δ + 2)
    set B1 := uniformAffB (11 / 20) (casimir3d Δ ℓ) (Δ + 2)
    have hrew : (A0 + B0 * Real.sqrt 2) + (17 - 12 * Real.sqrt 2) * (A1 + B1 * Real.sqrt 2) =
        (A0 + 17 * A1 - 24 * B1) + (B0 + 17 * B1 - 12 * A1) * Real.sqrt 2 := by
      linear_combination -12 * B1 * hs2
    rw [hrew]
    have hB : 0 ≤ B0 + 17 * B1 - 12 * A1 := by
      have hp : B0 + 17 * B1 - 12 * A1 =
          (2485574 : ℝ) / 25 + (1212558 : ℝ) / 25 * s + (34912 : ℝ) / 5 * s ^ 2 +
          288 * s ^ 3 + (1054078 : ℝ) / 25 * m + (64784 : ℝ) / 5 * m * s +
          864 * m * s ^ 2 + (117664 : ℝ) / 25 * m ^ 2 + (3312 : ℝ) / 5 * m ^ 2 * s +
          (432 : ℝ) / 5 * m ^ 3 := by
        simp only [B0, A1, B1, uniformAffA, uniformAffB, casimir3d]
        rw [hΔms, hℓm]; ring
      rw [hp]; positivity
    have hL : 0 ≤ (A0 + 17 * A1 - 24 * B1) +
        ((14142135 : ℝ) / 10000000) * (B0 + 17 * B1 - 12 * A1) := by
      have hp : (A0 + 17 * A1 - 24 * B1) +
          ((14142135 : ℝ) / 10000000) * (B0 + 17 * B1 - 12 * A1) =
          (103306049 : ℝ) / 25000000 + (4511893133 : ℝ) / 25000000 * s +
          (45313857 : ℝ) / 312500 * s ^ 2 + (1455843 : ℝ) / 62500 * s ^ 3 +
          (1307337653 : ℝ) / 25000000 * m + (130300923 : ℝ) / 625000 * m * s +
          (4367529 : ℝ) / 62500 * m * s ^ 2 + (59126079 : ℝ) / 1562500 * m ^ 2 +
          (33484389 : ℝ) / 625000 * m ^ 2 * s + (4367529 : ℝ) / 625000 * m ^ 3 := by
        simp only [A0, B0, A1, B1, uniformAffA, uniformAffB, casimir3d]
        rw [hΔms, hℓm]; ring
      rw [hp]; positivity
    nlinarith [sqrt_two_gt_14142135]

/-- Endpoint all-spins tail nonnegativity for `uniformAff` (`ℓ ≥ 2`, `Δ ≥ ℓ + 1`, `t ≥ 0`). -/
private theorem uniformAff_spin_tail_endpoints {Δ t : ℝ} {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 ≤ Δ) (ht : 0 ≤ t) :
    (0 ≤ uniformAffA (1 / 2) (casimir3d Δ ℓ) (Δ + 2 + t) +
        uniformAffB (1 / 2) (casimir3d Δ ℓ) (Δ + 2 + t) * Real.sqrt 2) ∧
    (0 ≤ uniformAffA (11 / 20) (casimir3d Δ ℓ) (Δ + 2 + t) +
        uniformAffB (11 / 20) (casimir3d Δ ℓ) (Δ + 2 + t) * Real.sqrt 2) := by
  set m : ℝ := (ℓ : ℝ) - 2 with hm_def
  set s : ℝ := Δ - ((ℓ : ℝ) + 1) with hs_def
  have hm : 0 ≤ m := by
    have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hs : 0 ≤ s := sub_nonneg.mpr hΔ
  have hℓm : (ℓ : ℝ) = 2 + m := by linarith
  have hΔms : Δ = 3 + m + s := by linarith
  constructor
  · have hB : 0 ≤ uniformAffB (1 / 2) (casimir3d Δ ℓ) (Δ + 2 + t) := by
      have hp : uniformAffB (1 / 2) (casimir3d Δ ℓ) (Δ + 2 + t) =
          3408 + (10208 : ℝ) / 5 * t + 408 * t ^ 2 + (136 : ℝ) / 5 * t ^ 3 +
          (9368 : ℝ) / 5 * s + (3912 : ℝ) / 5 * s * t + (408 : ℝ) / 5 * s * t ^ 2 +
          (1592 : ℝ) / 5 * s ^ 2 + (352 : ℝ) / 5 * s ^ 2 * t + 16 * s ^ 3 +
          (7968 : ℝ) / 5 * m + (3632 : ℝ) / 5 * m * t + (408 : ℝ) / 5 * m * t ^ 2 +
          (2904 : ℝ) / 5 * m * s + (704 : ℝ) / 5 * m * s * t + 48 * m * s ^ 2 +
          (1032 : ℝ) / 5 * m ^ 2 + (296 : ℝ) / 5 * m ^ 2 * t +
          (184 : ℝ) / 5 * m ^ 2 * s + (24 : ℝ) / 5 * m ^ 3 := by
        simp only [uniformAffB, casimir3d]; rw [hΔms, hℓm]; ring
      rw [hp]; positivity
    have hL : 0 ≤ uniformAffA (1 / 2) (casimir3d Δ ℓ) (Δ + 2 + t) +
        ((14142135 : ℝ) / 10000000) * uniformAffB (1 / 2) (casimir3d Δ ℓ) (Δ + 2 + t) := by
      have hp : uniformAffA (1 / 2) (casimir3d Δ ℓ) (Δ + 2 + t) +
          ((14142135 : ℝ) / 10000000) * uniformAffB (1 / 2) (casimir3d Δ ℓ) (Δ + 2 + t) =
          (201782451 : ℝ) / 125000 + (484768213 : ℝ) / 312500 * t +
          (110849777 : ℝ) / 250000 * t ^ 2 + (48083259 : ℝ) / 1250000 * t ^ 3 +
          (1726088017 : ℝ) / 1250000 * s + (1049100803 : ℝ) / 1250000 * s * t +
          (144249777 : ℝ) / 1250000 * s * t ^ 2 + (423856973 : ℝ) / 1250000 * s ^ 2 +
          (31112697 : ℝ) / 312500 * s ^ 2 * t + (2828427 : ℝ) / 125000 * s ^ 3 +
          (342778323 : ℝ) / 312500 * m + (475052929 : ℝ) / 625000 * m * t +
          (144249777 : ℝ) / 1250000 * m * t ^ 2 + (748719001 : ℝ) / 1250000 * m * s +
          (31112697 : ℝ) / 156250 * m * s * t + (8485281 : ℝ) / 125000 * m * s ^ 2 +
          (253867083 : ℝ) / 1250000 * m ^ 2 + (104651799 : ℝ) / 1250000 * m ^ 2 * t +
          (65053821 : ℝ) / 1250000 * m ^ 2 * s + (8485281 : ℝ) / 1250000 * m ^ 3 := by
        simp only [uniformAffA, uniformAffB, casimir3d]; rw [hΔms, hℓm]; ring
      rw [hp]; positivity
    nlinarith [sqrt_two_gt_14142135]
  · have hB : 0 ≤ uniformAffB (11 / 20) (casimir3d Δ ℓ) (Δ + 2 + t) := by
      have hp : uniformAffB (11 / 20) (casimir3d Δ ℓ) (Δ + 2 + t) =
          (17207 : ℝ) / 5 + (51207 : ℝ) / 25 * t + 408 * t ^ 2 + (136 : ℝ) / 5 * t ^ 3 +
          (47007 : ℝ) / 25 * s + (3912 : ℝ) / 5 * s * t + (408 : ℝ) / 5 * s * t ^ 2 +
          (1592 : ℝ) / 5 * s ^ 2 + (352 : ℝ) / 5 * s ^ 2 * t + 16 * s ^ 3 +
          (40007 : ℝ) / 25 * m + (3632 : ℝ) / 5 * m * t + (408 : ℝ) / 5 * m * t ^ 2 +
          (2904 : ℝ) / 5 * m * s + (704 : ℝ) / 5 * m * s * t + 48 * m * s ^ 2 +
          (1032 : ℝ) / 5 * m ^ 2 + (296 : ℝ) / 5 * m ^ 2 * t +
          (184 : ℝ) / 5 * m ^ 2 * s + (24 : ℝ) / 5 * m ^ 3 := by
        simp only [uniformAffB, casimir3d]; rw [hΔms, hℓm]; ring
      rw [hp]; positivity
    have hL : 0 ≤ uniformAffA (11 / 20) (casimir3d Δ ℓ) (Δ + 2 + t) +
        ((14142135 : ℝ) / 10000000) * uniformAffB (11 / 20) (casimir3d Δ ℓ) (Δ + 2 + t) := by
      have hp : uniformAffA (11 / 20) (casimir3d Δ ℓ) (Δ + 2 + t) +
          ((14142135 : ℝ) / 10000000) * uniformAffB (11 / 20) (casimir3d Δ ℓ) (Δ + 2 + t) =
          (15202143389 : ℝ) / 10000000 + (75075261389 : ℝ) / 50000000 * t +
          (109369777 : ℝ) / 250000 * t ^ 2 + (48083259 : ℝ) / 1250000 * t ^ 3 +
          (66723867989 : ℝ) / 50000000 * s + (1034300803 : ℝ) / 1250000 * s * t +
          (144249777 : ℝ) / 1250000 * s * t ^ 2 + (417856973 : ℝ) / 1250000 * s ^ 2 +
          (31112697 : ℝ) / 312500 * s ^ 2 * t + (2828427 : ℝ) / 125000 * s ^ 3 +
          (52804878989 : ℝ) / 50000000 * m + (467652929 : ℝ) / 625000 * m * t +
          (144249777 : ℝ) / 1250000 * m * t ^ 2 + (736719001 : ℝ) / 1250000 * m * s +
          (31112697 : ℝ) / 156250 * m * s * t + (8485281 : ℝ) / 125000 * m * s ^ 2 +
          (249267083 : ℝ) / 1250000 * m ^ 2 + (104651799 : ℝ) / 1250000 * m ^ 2 * t +
          (65053821 : ℝ) / 1250000 * m ^ 2 * s + (8485281 : ℝ) / 1250000 * m ^ 3 := by
        simp only [uniformAffA, uniformAffB, casimir3d]; rw [hΔms, hℓm]; ring
      rw [hp]; positivity
    nlinarith [sqrt_two_gt_14142135]

/-- **Headline uniform 3D (`SO(4, 1)`) conformal bootstrap relevant-scalar theorem:**
uniformly across the entire unitary 3D strip `Δ_σ ∈ [1/2, 55/100]` (`η ∈ [0, 1/10]`, including
the free-field boundary `Δ_σ = 1/2`), every unitary 3D crossing-symmetric spectrum (all even
spins `ℓ = 0, 2, 4, ...`, zero finite-grid truncation) MUST contain a relevant scalar primary `ε`
satisfying:
* **`Δ_ε < 2`**
* **`ν = 1 / (3 - Δ_ε) < 1`**. -/
theorem bootstrap3d_uniform_strip_relevant_gap_and_nu_lt_one {a : ℝ}
    (ha0 : (1 / 2 : ℝ) ≤ a) (ha1 : a ≤ 11 / 20)
    (S : Unitary3DCrossingSolution a) :
    ∃ i : S.ι, S.ℓ i = 0 ∧ S.Δ i < 2 ∧ 1 / (3 - S.Δ i) < 1 := by
  by_contra hno
  push Not at hno
  have hw0 : 0 ≤ 20 * (11 / 20 - a) := by linarith
  have hw1 : 0 ≤ 20 * (a - 1 / 2) := by linarith
  have hr2_nn : 0 ≤ rhoCoord (1 / 2) ^ 2 := sq_nonneg _
  have hid_pos : 0 < ∑ j : Fin 3, uniform3dDualAlpha j * identity3dCrossingVec a j :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 22 / 100) (uniform3dDualAlpha_identity_ge ha0 ha1)
  have hpos : ∀ i : S.ι, 0 ≤ ∑ j : Fin 3, uniform3dDualAlpha j * (S.block i).crossingVec j := by
    intro i
    rcases (S.block i).hunit with ⟨hℓ0, hΔ_half⟩ | ⟨hℓ2, _, hΔ_u⟩
    · have hΔ_ge : 2 ≤ S.Δ i := by
        by_contra hlt
        push Not at hlt
        have hnu : 1 / (3 - S.Δ i) < 1 := by
          rw [div_lt_one (by linarith)]; linarith
        exact not_lt_of_ge (hno i hℓ0 hlt) hnu
      refine (S.block i).functional_nonneg_of_scalar_pair_and_tail hℓ0 uniform3dDualAlpha
        (casimir3d_b2_ge_one (Or.inl ⟨rfl, hΔ_half⟩)) ?_ ?_
      · have h0 := uniform3d_basis_ge_aff (C2 := casimir3d (S.Δ i) 0) (p := S.Δ i)
          ha0 ha1 (by linarith)
        have h1 := uniform3d_basis_ge_aff (C2 := casimir3d (S.Δ i) 0) (p := S.Δ i + 2)
          ha0 ha1 (by linarith)
        obtain ⟨he0, he1⟩ := uniformAff_scalar_pair_endpoints hΔ_ge
        have hconv : (uniformAffA a (casimir3d (S.Δ i) 0) (S.Δ i) +
            uniformAffB a (casimir3d (S.Δ i) 0) (S.Δ i) * Real.sqrt 2) +
            rhoCoord (1 / 2) ^ 2 *
              (uniformAffA a (casimir3d (S.Δ i) 0) (S.Δ i + 2) +
               uniformAffB a (casimir3d (S.Δ i) 0) (S.Δ i + 2) * Real.sqrt 2) =
            (20 * (11 / 20 - a)) *
              ((uniformAffA (1 / 2) (casimir3d (S.Δ i) 0) (S.Δ i) +
                uniformAffB (1 / 2) (casimir3d (S.Δ i) 0) (S.Δ i) * Real.sqrt 2) +
               rhoCoord (1 / 2) ^ 2 *
                 (uniformAffA (1 / 2) (casimir3d (S.Δ i) 0) (S.Δ i + 2) +
                  uniformAffB (1 / 2) (casimir3d (S.Δ i) 0) (S.Δ i + 2) * Real.sqrt 2)) +
            (20 * (a - 1 / 2)) *
              ((uniformAffA (11 / 20) (casimir3d (S.Δ i) 0) (S.Δ i) +
                uniformAffB (11 / 20) (casimir3d (S.Δ i) 0) (S.Δ i) * Real.sqrt 2) +
               rhoCoord (1 / 2) ^ 2 *
                 (uniformAffA (11 / 20) (casimir3d (S.Δ i) 0) (S.Δ i + 2) +
                  uniformAffB (11 / 20) (casimir3d (S.Δ i) 0) (S.Δ i + 2) * Real.sqrt 2)) := by
          rw [uniformAff_convex_eq a (casimir3d (S.Δ i) 0) (S.Δ i),
            uniformAff_convex_eq a (casimir3d (S.Δ i) 0) (S.Δ i + 2)]
          ring
        have hcomb : 0 ≤ (uniformAffA a (casimir3d (S.Δ i) 0) (S.Δ i) +
            uniformAffB a (casimir3d (S.Δ i) 0) (S.Δ i) * Real.sqrt 2) +
            rhoCoord (1 / 2) ^ 2 *
              (uniformAffA a (casimir3d (S.Δ i) 0) (S.Δ i + 2) +
               uniformAffB a (casimir3d (S.Δ i) 0) (S.Δ i + 2) * Real.sqrt 2) := by
          rw [hconv]; positivity
        nlinarith
      · intro t ht
        have hbase := uniform3d_basis_ge_aff (C2 := casimir3d (S.Δ i) 0) (p := S.Δ i + 2 + t)
          ha0 ha1 (by linarith)
        obtain ⟨he0, he1⟩ := uniformAff_scalar_tail_endpoints hΔ_ge ht
        rw [uniformAff_convex_eq] at hbase
        have hcomb : 0 ≤ 20 * (11 / 20 - a) *
            (uniformAffA (1 / 2) (casimir3d (S.Δ i) 0) (S.Δ i + 2 + t) +
             uniformAffB (1 / 2) (casimir3d (S.Δ i) 0) (S.Δ i + 2 + t) * Real.sqrt 2) +
            20 * (a - 1 / 2) *
            (uniformAffA (11 / 20) (casimir3d (S.Δ i) 0) (S.Δ i + 2 + t) +
             uniformAffB (11 / 20) (casimir3d (S.Δ i) 0) (S.Δ i + 2 + t) * Real.sqrt 2) := by
          positivity
        linarith
    · refine (S.block i).functional_nonneg_of_pair_and_tail uniform3dDualAlpha
        (casimir3d_b2_ge_one (Or.inr ⟨by omega, hΔ_u⟩)) ?_ ?_
      · set C2 := casimir3d (S.Δ i) (S.ℓ i)
        have h0 := uniform3d_basis_ge_aff (C2 := C2) (p := S.Δ i) ha0 ha1 (by linarith)
        have h1 := uniform3d_basis_ge_aff (C2 := C2) (p := S.Δ i + 2) ha0 ha1 (by linarith)
        obtain ⟨he0, he1⟩ := uniformAff_spin_pair_endpoints hℓ2 hΔ_u
        have hconv : (uniformAffA a C2 (S.Δ i) +
            uniformAffB a C2 (S.Δ i) * Real.sqrt 2) +
            rhoCoord (1 / 2) ^ 2 *
              (uniformAffA a C2 (S.Δ i + 2) + uniformAffB a C2 (S.Δ i + 2) * Real.sqrt 2) =
            (20 * (11 / 20 - a)) *
              ((uniformAffA (1 / 2) C2 (S.Δ i) +
                uniformAffB (1 / 2) C2 (S.Δ i) * Real.sqrt 2) +
               rhoCoord (1 / 2) ^ 2 *
                 (uniformAffA (1 / 2) C2 (S.Δ i + 2) +
                  uniformAffB (1 / 2) C2 (S.Δ i + 2) * Real.sqrt 2)) +
            (20 * (a - 1 / 2)) *
              ((uniformAffA (11 / 20) C2 (S.Δ i) +
                uniformAffB (11 / 20) C2 (S.Δ i) * Real.sqrt 2) +
               rhoCoord (1 / 2) ^ 2 *
                 (uniformAffA (11 / 20) C2 (S.Δ i + 2) +
                  uniformAffB (11 / 20) C2 (S.Δ i + 2) * Real.sqrt 2)) := by
          rw [uniformAff_convex_eq a C2 (S.Δ i), uniformAff_convex_eq a C2 (S.Δ i + 2)]
          ring
        have hcomb : 0 ≤ (uniformAffA a C2 (S.Δ i) +
            uniformAffB a C2 (S.Δ i) * Real.sqrt 2) +
            rhoCoord (1 / 2) ^ 2 *
              (uniformAffA a C2 (S.Δ i + 2) + uniformAffB a C2 (S.Δ i + 2) * Real.sqrt 2) := by
          rw [hconv]; positivity
        nlinarith
      · intro t ht
        set C2 := casimir3d (S.Δ i) (S.ℓ i)
        have hbase := uniform3d_basis_ge_aff (C2 := C2) (p := S.Δ i + 2 + t)
          ha0 ha1 (by linarith)
        obtain ⟨he0, he1⟩ := uniformAff_spin_tail_endpoints hℓ2 hΔ_u ht
        rw [uniformAff_convex_eq] at hbase
        have hcomb : 0 ≤ 20 * (11 / 20 - a) *
            (uniformAffA (1 / 2) C2 (S.Δ i + 2 + t) +
             uniformAffB (1 / 2) C2 (S.Δ i + 2 + t) * Real.sqrt 2) +
            20 * (a - 1 / 2) *
            (uniformAffA (11 / 20) C2 (S.Δ i + 2 + t) +
             uniformAffB (11 / 20) C2 (S.Δ i + 2 + t) * Real.sqrt 2) := by
          positivity
        linarith
  exact bootstrap_exclusion_tsum S.p (fun i => (S.block i).crossingVec)
    (identity3dCrossingVec a) uniform3dDualAlpha S.hp S.hsumm S.hcross hid_pos hpos

end Certificates3D

end Bootstrap3D
end Criticality
end Ising
end StatMech
