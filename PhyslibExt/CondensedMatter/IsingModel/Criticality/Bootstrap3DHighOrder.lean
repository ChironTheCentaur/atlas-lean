/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DCertificate

/-!
# High-Order (`Λ = 7`) Genuine 3D (`SO(4, 1)`) Conformal Bootstrap Dual Certificate

This module upgrades the `Λ = 3` (3-component) 3D conformal bootstrap certificate of
`Bootstrap3DCertificate` (`Δ_ε < 42 / 25 = 1.68`, `ν < 25 / 33 ≈ 0.7576`) to the full
**`Λ = 7` (10-component) genuine 3D (`d = 3`, `SO(4, 1)`) conformal bootstrap** across all
even spins `ℓ = 0, 2, 4, ...` and all real scaling dimensions `Δ`, with zero finite-grid
truncation, tightening the certified 3D Ising scalar gap and correlation-length exponent to:

* **`Δ_ε < 38 / 25` (`1.52`)**
* **`ν = 1 / (3 - Δ_ε) < 25 / 37` (`≈ 0.6757`)**

## Architecture

1. **Section A (`RadialBasisCalculus7`):**
   proves smoothness (`ContDiffAt ℝ ⊤`) of `radialLogFactor` and `radialPow p` at `x = 0`,
   derives the exact rational ODE `(1 - 4 x²) L'(x) = (6 x - 1) L(x)` on `(-1/2, 1/2)` and its
   exact recurrence `L^{(n+2)}(0) = -L^{(n+1)}(0) + (4(n+1)² + 2(n+1)) L^{(n)}(0)`, and computes
   all exact derivatives `r_p^{(k)}(0) / r_p(0)` for `k = 0, ..., 7` via the Leibniz rule on
   `r_p'(x) = p L(x) r_p(x)`. Also certifies the companion upper bound
   `√2 < 14142136 / 10000000`.
2. **Section B (`Casimir3DPDE7`):**
   proves directly from the 2D `SO(4, 1)` quadratic Casimir PDE
   `2 y (D_z g + D_{z̄} g - (C_2 / 2) g) + z z̄ ((1 - z) g_z - (1 - z̄) g_{z̄}) = 0`
   the exact `y¹`, `y³`, `y⁵` transverse 1D differential equations relating the even `y`-Taylor
   slices `G_0(x), G_2(x), G_4(x), G_6(x)`, deduces all 12 transverse derivatives
   `G_2^{(0..5)}(0), G_4^{(0..3)}(0), G_6^{(0..1)}(0)` as explicit linear forms in
   `G_0^{(0..7)}(0)` with polynomial coefficients in `C_2`, and constructs the exact 10-component
   normalized `Λ = 7` crossing vector `crossing3dVec7` for the odd-`x`, even-`y` indices
   `(1,0), (3,0), (5,0), (7,0), (1,2), (3,2), (5,2), (1,4), (3,4), (1,6)`.
3. **Section C (`CubicBernstein` & `Unitary3DBlock7`):**
   proves the exact 1D cubic Bernstein positivity reduction `cubic_bernstein_nonneg` reducing any
   degree-3 polynomial in `C_2 ∈ [L, U]` to 4 nonnegative Bernstein coefficients, defines
   `Unitary3DBlockData7` and `Unitary3DCrossingSolution7` (all even spins, infinite radial
   series, zero grid truncation), and proves
   `Unitary3DBlockData7.functional_nonneg_of_pair_and_tail`.
4. **Section D (`Ising3DLambda7Certificate`):**
   proves `b_2(Δ, 0) ≥ 21 / 20` for all scalars `Δ ≥ 3 / 2`, exhibits an explicit 3-digit rational
   10-component dual functional `ising3dDualAlpha7`, proves strict positivity on the identity block
   and nonnegativity across all 13 continuous univariate degree-7 Bernstein polynomials via
   explicit low-denominator real/complex root factorizations plus nonnegative remainders, and
   concludes `bootstrap3d_ising_lambda7_gap_and_nu_bound`.

## Scope note

All exclusion theorems in this module are exact, zero-axiom theorems explicitly conditional on
the unitary 3D `SO(4, 1)` radial-block crossing-equation hypotheses stated in
`Unitary3DCrossingSolution7`. They do not claim to derive conformal invariance or the scaling
limit of the lattice `ℤ³` Ising model.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

noncomputable section

/-! ## A. Exact 7th-Order Radial Basis Calculus at `x = 0` (`z = 1/2`) -/

section RadialBasisCalculus7

/-- Certified rational upper bound `√2 < 14142136 / 10000000`. -/
theorem sqrt_two_lt_14142136 : Real.sqrt 2 < (14142136 : ℝ) / 10000000 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq : Real.sqrt 2 ^ 2 < ((14142136 : ℝ) / 10000000) ^ 2 := by
    rw [hs2]; norm_num
  nlinarith

/-- Smoothness (`C^∞`) of the radial log-derivative factor `L(x)` at `x = 0`. -/
theorem radialLogFactor_contDiffAt_zero : ContDiffAt ℝ ⊤ radialLogFactor 0 := by
  have heq : radialLogFactor =ᶠ[𝓝 (0 : ℝ)]
      fun t => (1 / 2 + t) ^ (-1 : ℝ) * (1 / 2 - t) ^ (-(1 / 2 : ℝ)) := by
    have hmem : Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hmem] with t ht
    have ht1 : 0 < 1 / 2 + t := by linarith [ht.1]
    have ht2 : 0 < 1 / 2 - t := by linarith [ht.2]
    unfold radialLogFactor
    rw [Real.sqrt_eq_rpow, mul_inv, Real.rpow_neg ht1.le, Real.rpow_one,
      Real.rpow_neg ht2.le]
  have h1 : ContDiffAt ℝ ⊤ (fun t : ℝ => (1 / 2 + t) ^ (-1 : ℝ)) 0 :=
    (contDiffAt_const.add contDiffAt_id).rpow_const_of_ne (by norm_num)
  have h2 : ContDiffAt ℝ ⊤ (fun t : ℝ => (1 / 2 - t) ^ (-(1 / 2 : ℝ))) 0 :=
    (contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne (by norm_num)
  exact (h1.mul h2).congr_of_eventuallyEq heq

/-- Smoothness (`C^∞`) of `r_p(x) = ρ(1/2 + x)^p` at `x = 0` for every real exponent `p`. -/
theorem radialPow_contDiffAt_zero (p : ℝ) : ContDiffAt ℝ ⊤ (radialPow p) 0 := by
  have heq_rho : (fun t : ℝ => rhoCoord (1 / 2 + t)) =ᶠ[𝓝 (0 : ℝ)]
      fun t => (1 / 2 + t) * ((1 + (1 / 2 - t) ^ (1 / 2 : ℝ)) ^ 2)⁻¹ := by
    have hmem : Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hmem] with t ht
    unfold rhoCoord
    rw [show (1 : ℝ) - (1 / 2 + t) = 1 / 2 - t by ring, Real.sqrt_eq_rpow, div_eq_mul_inv]
  have hsqrt : ContDiffAt ℝ ⊤ (fun t : ℝ => (1 / 2 - t) ^ (1 / 2 : ℝ)) 0 :=
    (contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne (by norm_num)
  have hden_ne : (1 + ((1 / 2 : ℝ) - 0) ^ (1 / 2 : ℝ)) ^ 2 ≠ 0 := by
    have hpos : (0 : ℝ) < (1 / 2 - 0) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  have hrho : ContDiffAt ℝ ⊤ (fun t : ℝ => rhoCoord (1 / 2 + t)) 0 := by
    have hmul : ContDiffAt ℝ ⊤
        (fun t : ℝ => (1 / 2 + t) * ((1 + (1 / 2 - t) ^ (1 / 2 : ℝ)) ^ 2)⁻¹) 0 :=
      (contDiffAt_const.add contDiffAt_id).mul
        (((contDiffAt_const.add hsqrt).pow 2).inv hden_ne)
    exact hmul.congr_of_eventuallyEq heq_rho
  have hrho_ne : rhoCoord ((1 / 2 : ℝ) + 0) ≠ 0 := (rhoCoord_pos (by norm_num)).ne'
  exact hrho.rpow_const_of_ne hrho_ne

/-- Exact `n`-th derivative of `x^m * f x` at `x = 0` for `C^∞` `f`:
equals `n.descFactorial m * f^{(n - m)}(0)` if `m ≤ n`, and `0` otherwise. -/
theorem iteratedDeriv_pow_mul_zero (m n : ℕ) {f : ℝ → ℝ} (hf : ContDiffAt ℝ ⊤ f 0) :
    iteratedDeriv n (fun x => x ^ m * f x) 0 =
      if m ≤ n then (n.descFactorial m : ℝ) * iteratedDeriv (n - m) f 0 else 0 := by
  have hpow : ContDiffAt ℝ n (fun x : ℝ => x ^ m) 0 := (contDiffAt_id.pow m).of_le le_top
  have hfn : ContDiffAt ℝ n f 0 := hf.of_le le_top
  rw [iteratedDeriv_fun_mul hpow hfn]
  have hterm : ∀ i : ℕ,
      (n.choose i : ℝ) * iteratedDeriv i (fun x : ℝ => x ^ m) 0 * iteratedDeriv (n - i) f 0 =
        if i = m then (n.choose m : ℝ) * (m.factorial : ℝ) * iteratedDeriv (n - m) f 0 else 0 := by
    intro i
    rw [iteratedDeriv_fun_pow_zero]
    split_ifs with h
    · subst h; rfl
    · ring
  simp_rw [hterm]
  split_ifs with hmn
  · rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte]
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      push_cast; ring
    · intro i _ him; simp [him]
    · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)) hm
  · refine Finset.sum_eq_zero fun i hi => ?_
    have him : i ≠ m := by
      have := Finset.mem_range.mp hi
      omega
    simp [him]

/-- Exact `n`-th derivative of `(c0 + c1 x + c2 x² + c3 x³) * f x` at `x = 0` for `C^∞` `f`. -/
theorem iteratedDeriv_cubic_mul_zero (c0 c1 c2 c3 : ℝ) (n : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ ⊤ f 0) :
    iteratedDeriv n (fun x => (c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) * f x) 0 =
      c0 * iteratedDeriv n f 0 +
      (if 1 ≤ n then c1 * (n.descFactorial 1 : ℝ) * iteratedDeriv (n - 1) f 0 else 0) +
      (if 2 ≤ n then c2 * (n.descFactorial 2 : ℝ) * iteratedDeriv (n - 2) f 0 else 0) +
      (if 3 ≤ n then c3 * (n.descFactorial 3 : ℝ) * iteratedDeriv (n - 3) f 0 else 0) := by
  have hrew : (fun x => (c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) * f x) =
      fun x => ((c0 * f x + c1 * (x ^ 1 * f x)) + c2 * (x ^ 2 * f x)) +
        c3 * (x ^ 3 * f x) := by
    ext x; ring
  rw [hrew]
  have h0 : ContDiffAt ℝ n (fun x => c0 * f x) 0 :=
    (contDiffAt_const.mul hf).of_le le_top
  have h1 : ContDiffAt ℝ n (fun x => c1 * (x ^ 1 * f x)) 0 :=
    (contDiffAt_const.mul ((contDiffAt_id.pow 1).mul hf)).of_le le_top
  have h2 : ContDiffAt ℝ n (fun x => c2 * (x ^ 2 * f x)) 0 :=
    (contDiffAt_const.mul ((contDiffAt_id.pow 2).mul hf)).of_le le_top
  have h3 : ContDiffAt ℝ n (fun x => c3 * (x ^ 3 * f x)) 0 :=
    (contDiffAt_const.mul ((contDiffAt_id.pow 3).mul hf)).of_le le_top
  rw [iteratedDeriv_fun_add ((h0.add h1).add h2) h3, iteratedDeriv_fun_add (h0.add h1) h2,
    iteratedDeriv_fun_add h0 h1]
  simp only [iteratedDeriv_const_mul_field]
  rw [iteratedDeriv_pow_mul_zero 1 n hf, iteratedDeriv_pow_mul_zero 2 n hf,
    iteratedDeriv_pow_mul_zero 3 n hf]
  split_ifs <;> ring

/-- Exact rational local ODE satisfied by `L(x) = radialLogFactor x` near `x = 0`:
`(1 - 4 x²) L'(x) = (6 x - 1) L(x)`. -/
theorem radialLogFactor_ode :
    (fun x : ℝ => (1 - 4 * x ^ 2) * deriv radialLogFactor x) =ᶠ[𝓝 (0 : ℝ)]
      fun x : ℝ => (6 * x - 1) * radialLogFactor x := by
  have hmem : Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [hmem] with x hx
  rw [(hasDerivAt_radialLogFactor hx.1 hx.2).deriv]
  have h1 : 0 < 1 / 2 + x := by linarith [hx.1]
  have h2 : 0 < 1 / 2 - x := by linarith [hx.2]
  have ha1 : (1 / 2 + x) ^ (-2 : ℝ) * (1 / 2 + x) = (1 / 2 + x) ^ (-1 : ℝ) := by
    rw [← Real.rpow_add_one h1.ne']; norm_num
  have ha2 : (1 / 2 - x) ^ (-(3 / 2 : ℝ)) * (1 / 2 - x) = (1 / 2 - x) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add_one h2.ne']; norm_num
  have hL : radialLogFactor x = (1 / 2 + x) ^ (-1 : ℝ) * (1 / 2 - x) ^ (-(1 / 2 : ℝ)) := by
    unfold radialLogFactor
    rw [Real.sqrt_eq_rpow, mul_inv, Real.rpow_neg h1.le, Real.rpow_one, Real.rpow_neg h2.le]
  unfold radialLogFactorDeriv
  rw [hL]
  calc (1 - 4 * x ^ 2) *
        (((3 / 2 : ℝ) * x - 1 / 4) * (1 / 2 + x) ^ (-2 : ℝ) * (1 / 2 - x) ^ (-(3 / 2 : ℝ)))
      = (6 * x - 1) *
          (((1 / 2 + x) ^ (-2 : ℝ) * (1 / 2 + x)) *
           ((1 / 2 - x) ^ (-(3 / 2 : ℝ)) * (1 / 2 - x))) := by ring
    _ = (6 * x - 1) * ((1 / 2 + x) ^ (-1 : ℝ) * (1 / 2 - x) ^ (-(1 / 2 : ℝ))) := by
        rw [ha1, ha2]

/-- Exact linear recurrence for all derivatives of `radialLogFactor` at `x = 0`:
`L^{(n+2)}(0) = -L^{(n+1)}(0) + (4 (n + 1)² + 2 (n + 1)) L^{(n)}(0)`. -/
theorem iteratedDeriv_radialLogFactor_rec (n : ℕ) :
    iteratedDeriv (n + 2) radialLogFactor 0 =
      -iteratedDeriv (n + 1) radialLogFactor 0 +
      (4 * ((n + 1 : ℕ) : ℝ) ^ 2 + 2 * ((n + 1 : ℕ) : ℝ)) *
        iteratedDeriv n radialLogFactor 0 := by
  have hL : ContDiffAt ℝ ⊤ radialLogFactor 0 := radialLogFactor_contDiffAt_zero
  have hLd : ContDiffAt ℝ ⊤ (deriv radialLogFactor) 0 := hL.derivWithin (by simp)
  have heq := radialLogFactor_ode.iteratedDeriv_eq (n + 1)
  have hLHS :
      iteratedDeriv (n + 1) (fun x : ℝ => (1 - 4 * x ^ 2) * deriv radialLogFactor x) 0 =
      iteratedDeriv (n + 1) (fun x : ℝ => (1 + 0 * x + (-4) * x ^ 2 + 0 * x ^ 3) *
        deriv radialLogFactor x) 0 := by
    congr 1; ext x; ring
  have hRHS :
      iteratedDeriv (n + 1) (fun x : ℝ => (6 * x - 1) * radialLogFactor x) 0 =
      iteratedDeriv (n + 1) (fun x : ℝ => (-1 + 6 * x + 0 * x ^ 2 + 0 * x ^ 3) *
        radialLogFactor x) 0 := by
    congr 1; ext x; ring
  rw [hLHS, hRHS, iteratedDeriv_cubic_mul_zero _ _ _ _ (n + 1) hLd,
    iteratedDeriv_cubic_mul_zero _ _ _ _ (n + 1) hL] at heq
  have hsucc : iteratedDeriv (n + 1) (deriv radialLogFactor) 0 =
      iteratedDeriv (n + 2) radialLogFactor 0 :=
    (congrFun (iteratedDeriv_succ' (n := n + 1)) 0).symm
  rw [hsucc] at heq
  cases n with
  | zero =>
    simp only [Nat.descFactorial_one, Nat.cast_one, Nat.reduceSub, Nat.reduceLeDiff,
      ↓reduceIte, le_refl, zero_add] at heq
    norm_num at heq ⊢
    linarith
  | succ m =>
    have hge1 : 1 ≤ m + 1 + 1 := by omega
    have hge2 : 2 ≤ m + 1 + 1 := by omega
    have hsub1 : m + 1 + 1 - 1 = m + 1 := by omega
    have hsub2 : m + 1 + 1 - 2 = m := by omega
    have hsucc_m : iteratedDeriv m (deriv radialLogFactor) 0 =
        iteratedDeriv (m + 1) radialLogFactor 0 :=
      (congrFun (iteratedDeriv_succ' (n := m)) 0).symm
    have hdesc2 : ((m + 1 + 1).descFactorial 2 : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_one]
      push_cast; ring
    have hdesc1 : ((m + 1 + 1).descFactorial 1 : ℝ) = ((m + 2 : ℕ) : ℝ) := by
      rw [Nat.descFactorial_one]
    simp only [hge1, hge2, ↓reduceIte, hsub1, hsub2, hsucc_m, hdesc2, hdesc1, zero_mul, add_zero]
      at heq
    push_cast at heq ⊢
    linarith

/-- Exact values of `L^{(k)}(0)` for `k = 0, ..., 6`. -/
theorem iteratedDeriv_radialLogFactor_zero_eq :
    iteratedDeriv 0 radialLogFactor 0 = 2 * Real.sqrt 2 ∧
    iteratedDeriv 1 radialLogFactor 0 = -(2 * Real.sqrt 2) ∧
    iteratedDeriv 2 radialLogFactor 0 = 14 * Real.sqrt 2 ∧
    iteratedDeriv 3 radialLogFactor 0 = -(54 * Real.sqrt 2) ∧
    iteratedDeriv 4 radialLogFactor 0 = 642 * Real.sqrt 2 ∧
    iteratedDeriv 5 radialLogFactor 0 = -(4530 * Real.sqrt 2) ∧
    iteratedDeriv 6 radialLogFactor 0 = 75150 * Real.sqrt 2 := by
  have h0 : iteratedDeriv 0 radialLogFactor 0 = 2 * Real.sqrt 2 := by
    rw [iteratedDeriv_zero, radialLogFactor_zero]
  have h1 : iteratedDeriv 1 radialLogFactor 0 = -(2 * Real.sqrt 2) := by
    rw [iteratedDeriv_one, (hasDerivAt_radialLogFactor (by norm_num) (by norm_num)).deriv,
      radialLogFactorDeriv_zero]
  have h2 : iteratedDeriv 2 radialLogFactor 0 = 14 * Real.sqrt 2 := by
    rw [iteratedDeriv_radialLogFactor_rec 0, h1, h0]; norm_num; ring
  have h3 : iteratedDeriv 3 radialLogFactor 0 = -(54 * Real.sqrt 2) := by
    rw [iteratedDeriv_radialLogFactor_rec 1, h2, h1]; norm_num; ring
  have h4 : iteratedDeriv 4 radialLogFactor 0 = 642 * Real.sqrt 2 := by
    rw [iteratedDeriv_radialLogFactor_rec 2, h3, h2]; norm_num; ring
  have h5 : iteratedDeriv 5 radialLogFactor 0 = -(4530 * Real.sqrt 2) := by
    rw [iteratedDeriv_radialLogFactor_rec 3, h4, h3]; norm_num; ring
  have h6 : iteratedDeriv 6 radialLogFactor 0 = 75150 * Real.sqrt 2 := by
    rw [iteratedDeriv_radialLogFactor_rec 4, h5, h4]; norm_num; ring
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

/-- Exact local ODE `r_p'(x) = p · L(x) · r_p(x)` near `x = 0`. -/
theorem radialPow_ode (p : ℝ) :
    deriv (radialPow p) =ᶠ[𝓝 (0 : ℝ)] fun x => p * (radialLogFactor x * radialPow p x) := by
  have hmem : Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [hmem] with x hx
  rw [(hasDerivAt_radialPow hx.1 hx.2).deriv]
  ring

/-- Leibniz recurrence for all derivatives of `r_p(x) = ρ(1/2 + x)^p` at `x = 0`. -/
theorem iteratedDeriv_radialPow_succ (p : ℝ) (n : ℕ) :
    iteratedDeriv (n + 1) (radialPow p) 0 =
      p * ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * iteratedDeriv j radialLogFactor 0 *
          iteratedDeriv (n - j) (radialPow p) 0 := by
  rw [congrFun (iteratedDeriv_succ' (n := n)) 0, (radialPow_ode p).iteratedDeriv_eq n,
    iteratedDeriv_const_mul_field]
  congr 1
  exact iteratedDeriv_fun_mul (radialLogFactor_contDiffAt_zero.of_le le_top)
    ((radialPow_contDiffAt_zero p).of_le le_top)

/-- Exact normalized derivative coefficients `r_p^{(k)}(0) / r_p(0)` for `k = 0, ..., 7`. -/
def radialPowDerivCoeff (k : Fin 8) (p : ℝ) : ℝ :=
  match k with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2 * Real.sqrt 2 * p
  | ⟨2, _⟩ => 8 * p ^ 2 - 2 * Real.sqrt 2 * p
  | ⟨3, _⟩ => 16 * Real.sqrt 2 * p ^ 3 - 24 * p ^ 2 + 14 * Real.sqrt 2 * p
  | ⟨4, _⟩ => 64 * p ^ 4 - 96 * Real.sqrt 2 * p ^ 3 + 248 * p ^ 2 - 54 * Real.sqrt 2 * p
  | ⟨5, _⟩ => 128 * Real.sqrt 2 * p ^ 5 - 640 * p ^ 4 + 1360 * Real.sqrt 2 * p ^ 3 -
      1640 * p ^ 2 + 642 * Real.sqrt 2 * p
  | ⟨6, _⟩ => 512 * p ^ 6 - 1920 * Real.sqrt 2 * p ^ 5 + 11840 * p ^ 4 -
      13440 * Real.sqrt 2 * p ^ 3 + 22568 * p ^ 2 - 4530 * Real.sqrt 2 * p
  | ⟨7, _⟩ => 1024 * Real.sqrt 2 * p ^ 7 - 10752 * p ^ 6 + 44800 * Real.sqrt 2 * p ^ 5 -
      161280 * p ^ 4 + 219856 * Real.sqrt 2 * p ^ 3 - 233688 * p ^ 2 + 75150 * Real.sqrt 2 * p

/-- **Exact 0th through 7th derivatives of `r_p(x) = ρ(1/2 + x)^p` at `x = 0`:**
for every `p : ℝ` and `k : Fin 8`,
`iteratedDeriv k (radialPow p) 0 = radialPowDerivCoeff k p * radialPow p 0`. -/
theorem iteratedDeriv_radialPow_zero (p : ℝ) (k : Fin 8) :
    iteratedDeriv k (radialPow p) 0 = radialPowDerivCoeff k p * radialPow p 0 := by
  obtain ⟨hL0, hL1, hL2, hL3, hL4, hL5, hL6⟩ := iteratedDeriv_radialLogFactor_zero_eq
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr0 : iteratedDeriv 0 (radialPow p) 0 = radialPowDerivCoeff 0 p * radialPow p 0 := by
    simp [radialPowDerivCoeff]
  have hr1 : iteratedDeriv 1 (radialPow p) 0 = radialPowDerivCoeff 1 p * radialPow p 0 := by
    rw [iteratedDeriv_radialPow_succ p 0, Finset.sum_range_one]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, hL0, hr0, radialPowDerivCoeff]
    ring
  have hr2 : iteratedDeriv 2 (radialPow p) 0 = radialPowDerivCoeff 2 p * radialPow p 0 := by
    rw [iteratedDeriv_radialPow_succ p 1, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
      Nat.sub_self, hL0, hL1, hr0, hr1, radialPowDerivCoeff]
    linear_combination 4 * p ^ 2 * radialPow p 0 * hs2
  have hr3 : iteratedDeriv 3 (radialPow p) 0 = radialPowDerivCoeff 3 p * radialPow p 0 := by
    rw [iteratedDeriv_radialPow_succ p 2, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.reduceSub, hL0, hL1, hL2, hr0, hr1, hr2, radialPowDerivCoeff]
    norm_num [Nat.choose]
    linear_combination -12 * p ^ 2 * radialPow p 0 * hs2
  have hr4 : iteratedDeriv 4 (radialPow p) 0 = radialPowDerivCoeff 4 p * radialPow p 0 := by
    rw [iteratedDeriv_radialPow_succ p 3, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceSub, hL0, hL1, hL2, hL3, hr0, hr1, hr2, hr3, radialPowDerivCoeff]
    norm_num [Nat.choose]
    linear_combination (32 * p ^ 4 + 124 * p ^ 2) * radialPow p 0 * hs2
  have hr5 : iteratedDeriv 5 (radialPow p) 0 = radialPowDerivCoeff 5 p * radialPow p 0 := by
    rw [iteratedDeriv_radialPow_succ p 4, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceSub, hL0, hL1, hL2, hL3, hL4, hr0, hr1, hr2, hr3, hr4,
      radialPowDerivCoeff]
    norm_num [Nat.choose]
    linear_combination (-320 * p ^ 4 - 820 * p ^ 2) * radialPow p 0 * hs2
  have hr6 : iteratedDeriv 6 (radialPow p) 0 = radialPowDerivCoeff 6 p * radialPow p 0 := by
    rw [iteratedDeriv_radialPow_succ p 5, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceSub, hL0, hL1, hL2, hL3, hL4, hL5, hr0, hr1, hr2, hr3, hr4, hr5,
      radialPowDerivCoeff]
    norm_num [Nat.choose]
    linear_combination (256 * p ^ 6 + 5920 * p ^ 4 + 11284 * p ^ 2) * radialPow p 0 * hs2
  have hr7 : iteratedDeriv 7 (radialPow p) 0 = radialPowDerivCoeff 7 p * radialPow p 0 := by
    rw [iteratedDeriv_radialPow_succ p 6, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.reduceSub, hL0, hL1, hL2, hL3, hL4, hL5, hL6, hr0, hr1, hr2, hr3, hr4, hr5, hr6,
      radialPowDerivCoeff]
    norm_num [Nat.choose]
    linear_combination (-5376 * p ^ 6 - 80640 * p ^ 4 - 116844 * p ^ 2) * radialPow p 0 * hs2
  fin_cases k
  · exact hr0
  · exact hr1
  · exact hr2
  · exact hr3
  · exact hr4
  · exact hr5
  · exact hr6
  · exact hr7

end RadialBasisCalculus7

/-! ## B. Exact `Λ = 7` `d = 3` `SO(4, 1)` Casimir PDE & 10-Component Crossing Vector -/

section Casimir3DPDE7

/-- Exact `y¹`-slice of the 3D `SO(4, 1)` quadratic Casimir PDE along `y = 0`. -/
def casimir3d_eq1 (C2 x g0 g0' g0'' g2 : ℝ) : ℝ :=
  ((1 / 2 : ℝ) + x - 2 * x ^ 2 - 4 * x ^ 3) * g2 +
  ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x - (1 / 2 : ℝ) * x ^ 2 - x ^ 3) * g0'' +
  (-(3 / 4 : ℝ) - 3 * x - 3 * x ^ 2) * g0' - C2 * g0

/-- Exact `y³`-slice of the 3D `SO(4, 1)` quadratic Casimir PDE along `y = 0`. -/
def casimir3d_eq3 (C2 x g0' g0'' g2 g2' g2'' g4 : ℝ) : ℝ :=
  (2 + 4 * x - 8 * x ^ 2 - 16 * x ^ 3) * g4 +
  ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x - (1 / 2 : ℝ) * x ^ 2 - x ^ 3) * g2'' +
  ((1 / 4 : ℝ) - 7 * x - 15 * x ^ 2) * g2' +
  (-6 - C2 - 12 * x) * g2 +
  (-(1 / 2 : ℝ) - 3 * x) * g0'' - g0'

/-- Exact `y⁵`-slice of the 3D `SO(4, 1)` quadratic Casimir PDE along `y = 0`. -/
def casimir3d_eq5 (C2 x g2' g2'' g4 g4' g4'' g6 : ℝ) : ℝ :=
  ((9 / 2 : ℝ) + 9 * x - 18 * x ^ 2 - 36 * x ^ 3) * g6 +
  ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x - (1 / 2 : ℝ) * x ^ 2 - x ^ 3) * g4'' +
  ((5 / 4 : ℝ) - 11 * x - 27 * x ^ 2) * g4' +
  (-16 - C2 - 48 * x) * g4 +
  (-(1 / 2 : ℝ) - 3 * x) * g2'' - 5 * g2'

/-- **Exact 2D `SO(4, 1)` Casimir operator projection onto `y¹`, `y³`, `y⁵`:**
for any `y`-even 3D conformal block `g(x, y) = G₀(x) + G₂(x) y² + G₄(x) y⁴ + G₆(x) y⁶`
in Dolan–Osborn coordinates `z = 1/2 + x + y`, `z̄ = 1/2 + x - y`,
`∂_z = (∂_x + ∂_y)/2`, `∂_{z̄} = (∂_x - ∂_y)/2`, the cleared-denominator 3D Casimir operator
`2 y (D_z g + D_{z̄} g - (C_2 / 2) g) + z z̄ ((1 - z) g_z - (1 - z̄) g_{z̄})` expands identically as
`y · eq1 + y³ · eq3 + y⁵ · eq5 + y⁷ · rem7 + y⁹ · rem9`. -/
theorem casimir3d_2d_pde_y_coeffs (C2 x y g0 g0' g0'' g2 g2' g2'' g4 g4' g4'' g6 g6' g6'' : ℝ) :
    let z := (1 / 2 : ℝ) + x + y
    let zb := (1 / 2 : ℝ) + x - y
    let g := g0 + g2 * y ^ 2 + g4 * y ^ 4 + g6 * y ^ 6
    let gx := g0' + g2' * y ^ 2 + g4' * y ^ 4 + g6' * y ^ 6
    let gy := 2 * g2 * y + 4 * g4 * y ^ 3 + 6 * g6 * y ^ 5
    let gxx := g0'' + g2'' * y ^ 2 + g4'' * y ^ 4 + g6'' * y ^ 6
    let gxy := 2 * g2' * y + 4 * g4' * y ^ 3 + 6 * g6' * y ^ 5
    let gyy := 2 * g2 + 12 * g4 * y ^ 2 + 30 * g6 * y ^ 4
    let gz := (gx + gy) / 2
    let gzb := (gx - gy) / 2
    let gzz := (gxx + 2 * gxy + gyy) / 4
    let gzbzb := (gxx - 2 * gxy + gyy) / 4
    let Dz := z ^ 2 * (1 - z) * gzz - z ^ 2 * gz
    let Dzb := zb ^ 2 * (1 - zb) * gzbzb - zb ^ 2 * gzb
    let cas := 2 * y * (Dz + Dzb - (C2 / 2) * g) + z * zb * ((1 - z) * gz - (1 - zb) * gzb)
    ∃ rem7 rem9 : ℝ,
      cas = y * casimir3d_eq1 C2 x g0 g0' g0'' g2 +
        y ^ 3 * casimir3d_eq3 C2 x g0' g0'' g2 g2' g2'' g4 +
        y ^ 5 * casimir3d_eq5 C2 x g2' g2'' g4 g4' g4'' g6 +
        y ^ 7 * rem7 + y ^ 9 * rem9 := by
  refine ⟨
    ((1 / 8 : ℝ) + (1 / 4 : ℝ) * x - (1 / 2 : ℝ) * x ^ 2 - x ^ 3) * g6'' +
      ((9 / 4 : ℝ) - 15 * x - 39 * x ^ 2) * g6' + (-30 - C2 - 108 * x) * g6 +
      (-(1 / 2 : ℝ) - 3 * x) * g4'' - 9 * g4',
    (-(1 / 2 : ℝ) - 3 * x) * g6'' - 13 * g6', ?_⟩
  simp only [casimir3d_eq1, casimir3d_eq3, casimir3d_eq5]
  ring

/-- Exact non-recursive transverse derivatives `G₂^{(0..5)}(0)` solved from `casimir3d_eq1 = 0`. -/
def casimir3d_G2_0 (C2 : ℝ) (g : Fin 8 → ℝ) : ℝ :=
  2 * C2 * g 0 + (3 / 2 : ℝ) * g 1 - (1 / 4 : ℝ) * g 2

def casimir3d_G2_1 (C2 : ℝ) (g : Fin 8 → ℝ) : ℝ :=
  -2 * (casimir3d_G2_0 C2 g + (1 / 8 : ℝ) * g 3 + (1 / 4 : ℝ) * g 2 -
    (3 / 4 : ℝ) * g 2 - 3 * g 1 - C2 * g 1)

def casimir3d_G2_2 (C2 : ℝ) (g : Fin 8 → ℝ) : ℝ :=
  -2 * (2 * casimir3d_G2_1 C2 g - 4 * casimir3d_G2_0 C2 g + (1 / 8 : ℝ) * g 4 +
    (1 / 2 : ℝ) * g 3 - g 2 - (3 / 4 : ℝ) * g 3 - 6 * g 2 - 6 * g 1 - C2 * g 2)

def casimir3d_G2_3 (C2 : ℝ) (g : Fin 8 → ℝ) : ℝ :=
  -2 * (3 * casimir3d_G2_2 C2 g - 12 * casimir3d_G2_1 C2 g - 24 * casimir3d_G2_0 C2 g +
    (1 / 8 : ℝ) * g 5 + (3 / 4 : ℝ) * g 4 - 3 * g 3 - 6 * g 2 - (3 / 4 : ℝ) * g 4 -
    9 * g 3 - 18 * g 2 - C2 * g 3)

def casimir3d_G2_4 (C2 : ℝ) (g : Fin 8 → ℝ) : ℝ :=
  -2 * (4 * casimir3d_G2_3 C2 g - 24 * casimir3d_G2_2 C2 g - 96 * casimir3d_G2_1 C2 g +
    (1 / 8 : ℝ) * g 6 + g 5 - 6 * g 4 - 24 * g 3 - (3 / 4 : ℝ) * g 5 - 12 * g 4 -
    36 * g 3 - C2 * g 4)

def casimir3d_G2_5 (C2 : ℝ) (g : Fin 8 → ℝ) : ℝ :=
  -2 * (5 * casimir3d_G2_4 C2 g - 40 * casimir3d_G2_3 C2 g - 240 * casimir3d_G2_2 C2 g +
    (1 / 8 : ℝ) * g 7 + (5 / 4 : ℝ) * g 6 - 10 * g 5 - 60 * g 4 - (3 / 4 : ℝ) * g 6 -
    15 * g 5 - 60 * g 4 - C2 * g 5)

/-- Exact transverse derivatives `G₂^{(0..5)}(0)` packaged as `Fin 6 → ℝ`. -/
def casimir3d_G2 (C2 : ℝ) (g : Fin 8 → ℝ) : Fin 6 → ℝ
  | ⟨0, _⟩ => casimir3d_G2_0 C2 g
  | ⟨1, _⟩ => casimir3d_G2_1 C2 g
  | ⟨2, _⟩ => casimir3d_G2_2 C2 g
  | ⟨3, _⟩ => casimir3d_G2_3 C2 g
  | ⟨4, _⟩ => casimir3d_G2_4 C2 g
  | ⟨5, _⟩ => casimir3d_G2_5 C2 g

/-- Exact non-recursive transverse derivatives `G₄^{(0..3)}(0)` solved from `casimir3d_eq3 = 0`. -/
def casimir3d_G4_0 (C2 : ℝ) (g : Fin 8 → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ((1 / 8 : ℝ) * casimir3d_G2_2 C2 g + (1 / 4 : ℝ) * casimir3d_G2_1 C2 g +
    (-6 - C2) * casimir3d_G2_0 C2 g - (1 / 2 : ℝ) * g 2 - g 1)

def casimir3d_G4_1 (C2 : ℝ) (g : Fin 8 → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (4 * casimir3d_G4_0 C2 g + (1 / 8 : ℝ) * casimir3d_G2_3 C2 g +
    (1 / 4 : ℝ) * casimir3d_G2_2 C2 g + (1 / 4 : ℝ) * casimir3d_G2_2 C2 g -
    7 * casimir3d_G2_1 C2 g + (-6 - C2) * casimir3d_G2_1 C2 g - 12 * casimir3d_G2_0 C2 g -
    (1 / 2 : ℝ) * g 3 - 3 * g 2 - g 2)

def casimir3d_G4_2 (C2 : ℝ) (g : Fin 8 → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (8 * casimir3d_G4_1 C2 g - 16 * casimir3d_G4_0 C2 g +
    (1 / 8 : ℝ) * casimir3d_G2_4 C2 g + (1 / 2 : ℝ) * casimir3d_G2_3 C2 g -
    casimir3d_G2_2 C2 g + (1 / 4 : ℝ) * casimir3d_G2_3 C2 g - 14 * casimir3d_G2_2 C2 g -
    30 * casimir3d_G2_1 C2 g + (-6 - C2) * casimir3d_G2_2 C2 g - 24 * casimir3d_G2_1 C2 g -
    (1 / 2 : ℝ) * g 4 - 6 * g 3 - g 3)

def casimir3d_G4_3 (C2 : ℝ) (g : Fin 8 → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (12 * casimir3d_G4_2 C2 g - 48 * casimir3d_G4_1 C2 g -
    96 * casimir3d_G4_0 C2 g + (1 / 8 : ℝ) * casimir3d_G2_5 C2 g +
    (3 / 4 : ℝ) * casimir3d_G2_4 C2 g - 3 * casimir3d_G2_3 C2 g - 6 * casimir3d_G2_2 C2 g +
    (1 / 4 : ℝ) * casimir3d_G2_4 C2 g - 21 * casimir3d_G2_3 C2 g - 90 * casimir3d_G2_2 C2 g +
    (-6 - C2) * casimir3d_G2_3 C2 g - 36 * casimir3d_G2_2 C2 g - (1 / 2 : ℝ) * g 5 -
    9 * g 4 - g 4)

/-- Exact transverse derivatives `G₄^{(0..3)}(0)` packaged as `Fin 4 → ℝ`. -/
def casimir3d_G4 (C2 : ℝ) (g : Fin 8 → ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => casimir3d_G4_0 C2 g
  | ⟨1, _⟩ => casimir3d_G4_1 C2 g
  | ⟨2, _⟩ => casimir3d_G4_2 C2 g
  | ⟨3, _⟩ => casimir3d_G4_3 C2 g

/-- Exact non-recursive transverse derivatives `G₆^{(0..1)}(0)` solved from `casimir3d_eq5 = 0`. -/
def casimir3d_G6_0 (C2 : ℝ) (g : Fin 8 → ℝ) : ℝ :=
  -(2 / 9 : ℝ) * ((1 / 8 : ℝ) * casimir3d_G4_2 C2 g + (5 / 4 : ℝ) * casimir3d_G4_1 C2 g +
    (-16 - C2) * casimir3d_G4_0 C2 g - (1 / 2 : ℝ) * casimir3d_G2_2 C2 g -
    5 * casimir3d_G2_1 C2 g)

def casimir3d_G6_1 (C2 : ℝ) (g : Fin 8 → ℝ) : ℝ :=
  -(2 / 9 : ℝ) * (9 * casimir3d_G6_0 C2 g + (1 / 8 : ℝ) * casimir3d_G4_3 C2 g +
    (1 / 4 : ℝ) * casimir3d_G4_2 C2 g + (5 / 4 : ℝ) * casimir3d_G4_2 C2 g -
    11 * casimir3d_G4_1 C2 g + (-16 - C2) * casimir3d_G4_1 C2 g - 48 * casimir3d_G4_0 C2 g -
    (1 / 2 : ℝ) * casimir3d_G2_3 C2 g - 3 * casimir3d_G2_2 C2 g - 5 * casimir3d_G2_2 C2 g)

/-- Exact transverse derivatives `G₆^{(0..1)}(0)` packaged as `Fin 2 → ℝ`. -/
def casimir3d_G6 (C2 : ℝ) (g : Fin 8 → ℝ) : Fin 2 → ℝ
  | ⟨0, _⟩ => casimir3d_G6_0 C2 g
  | ⟨1, _⟩ => casimir3d_G6_1 C2 g

/-- Helper: `n`-th derivative of `casimir3d_eq1` evaluated at `x = 0` for smooth `G0, G2`. -/
private lemma casimir3d_eq1_iteratedDeriv_zero {C2 : ℝ} {G0 G2 : ℝ → ℝ}
    (hG0 : ContDiffAt ℝ ⊤ G0 0) (hG2 : ContDiffAt ℝ ⊤ G2 0)
    (heq1 : (fun x => casimir3d_eq1 C2 x (G0 x) (deriv G0 x) (deriv (deriv G0) x) (G2 x)) =ᶠ[𝓝 0]
      fun _ => (0 : ℝ)) (n : ℕ) :
    ((1 / 2 : ℝ) * iteratedDeriv n G2 0 +
      (if 1 ≤ n then (n.descFactorial 1 : ℝ) * iteratedDeriv (n - 1) G2 0 else 0) +
      (if 2 ≤ n then (-2 : ℝ) * (n.descFactorial 2 : ℝ) * iteratedDeriv (n - 2) G2 0 else 0) +
      (if 3 ≤ n then (-4 : ℝ) * (n.descFactorial 3 : ℝ) * iteratedDeriv (n - 3) G2 0 else 0)) +
    ((1 / 8 : ℝ) * iteratedDeriv (n + 2) G0 0 +
      (if 1 ≤ n then (1 / 4 : ℝ) * (n.descFactorial 1 : ℝ) * iteratedDeriv (n + 1) G0 0 else 0) +
      (if 2 ≤ n then (-(1 / 2 : ℝ)) * (n.descFactorial 2 : ℝ) * iteratedDeriv n G0 0 else 0) +
      (if 3 ≤ n then (-1 : ℝ) * (n.descFactorial 3 : ℝ) * iteratedDeriv (n - 1) G0 0 else 0)) +
    ((-(3 / 4 : ℝ)) * iteratedDeriv (n + 1) G0 0 +
      (if 1 ≤ n then (-3 : ℝ) * (n.descFactorial 1 : ℝ) * iteratedDeriv n G0 0 else 0) +
      (if 2 ≤ n then (-3 : ℝ) * (n.descFactorial 2 : ℝ) * iteratedDeriv (n - 1) G0 0 else 0)) -
    C2 * iteratedDeriv n G0 0 = 0 := by
  have hG0' : ContDiffAt ℝ ⊤ (deriv G0) 0 := hG0.derivWithin (by simp)
  have hG0'' : ContDiffAt ℝ ⊤ (deriv (deriv G0)) 0 := hG0'.derivWithin (by simp)
  have hzero := heq1.iteratedDeriv_eq n
  have hz0 : iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) 0 = 0 := iteratedDeriv_const_zero
  rw [hz0] at hzero
  have hcub : ∀ (a0 a1 a2 a3 : ℝ) {f : ℝ → ℝ}, ContDiffAt ℝ ⊤ f 0 →
      ContDiffAt ℝ n (fun x => (a0 + a1 * x + a2 * x ^ 2 + a3 * x ^ 3) * f x) 0 :=
    fun a0 a1 a2 a3 f hf =>
      (((((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).add
        (contDiffAt_const.mul (contDiffAt_id.pow 2))).add
        (contDiffAt_const.mul (contDiffAt_id.pow 3))).mul hf).of_le le_top)
  have hT1 := hcub (1 / 2) 1 (-2) (-4) hG2
  have hT2 := hcub (1 / 8) (1 / 4) (-(1 / 2)) (-1) hG0''
  have hT3 := hcub (-(3 / 4)) (-3) (-3) 0 hG0'
  have hT4 : ContDiffAt ℝ n (fun x => C2 * G0 x) 0 := (contDiffAt_const.mul hG0).of_le le_top
  have hrew : (fun x => casimir3d_eq1 C2 x (G0 x) (deriv G0 x) (deriv (deriv G0) x) (G2 x)) =
      fun x => (((((1 / 2 : ℝ) + 1 * x + (-2) * x ^ 2 + (-4) * x ^ 3) * G2 x) +
        (((1 / 8 : ℝ) + (1 / 4 : ℝ) * x + (-(1 / 2 : ℝ)) * x ^ 2 + (-1) * x ^ 3) *
          deriv (deriv G0) x)) +
        ((-(3 / 4 : ℝ) + (-3) * x + (-3) * x ^ 2 + 0 * x ^ 3) * deriv G0 x)) - C2 * G0 x := by
    ext x; unfold casimir3d_eq1; ring
  rw [hrew, iteratedDeriv_fun_sub ((hT1.add hT2).add hT3) hT4,
    iteratedDeriv_fun_add (hT1.add hT2) hT3,
    iteratedDeriv_fun_add hT1 hT2, iteratedDeriv_const_mul_field,
    iteratedDeriv_cubic_mul_zero _ _ _ _ n hG2, iteratedDeriv_cubic_mul_zero _ _ _ _ n hG0'',
    iteratedDeriv_cubic_mul_zero _ _ _ _ n hG0'] at hzero
  have hd1 : ∀ k : ℕ, iteratedDeriv k (deriv G0) 0 = iteratedDeriv (k + 1) G0 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hd2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv G0)) 0 = iteratedDeriv (k + 2) G0 0 :=
    fun k => by
    rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
      ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  simp only [hd1, hd2, one_mul, zero_mul, ite_self, add_zero] at hzero
  by_cases h1 : 1 ≤ n <;> by_cases h2 : 2 ≤ n <;> by_cases h3 : 3 ≤ n <;>
    simp only [h1, h2, h3, ↓reduceIte] at hzero ⊢
  · rw [show n - 1 + 2 = n + 1 by omega, show n - 2 + 2 = n by omega,
      show n - 3 + 2 = n - 1 by omega, show n - 1 + 1 = n by omega,
      show n - 2 + 1 = n - 1 by omega] at hzero; linarith
  · rw [show n - 1 + 2 = n + 1 by omega, show n - 2 + 2 = n by omega,
      show n - 1 + 1 = n by omega, show n - 2 + 1 = n - 1 by omega] at hzero; linarith
  · omega
  · rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at hzero; linarith
  · omega
  · omega
  · omega
  · linarith

/-- Helper: `n`-th derivative of `casimir3d_eq3` evaluated at `x = 0` for smooth `G0, G2, G4`. -/
private lemma casimir3d_eq3_iteratedDeriv_zero {C2 : ℝ} {G0 G2 G4 : ℝ → ℝ}
    (hG0 : ContDiffAt ℝ ⊤ G0 0) (hG2 : ContDiffAt ℝ ⊤ G2 0) (hG4 : ContDiffAt ℝ ⊤ G4 0)
    (heq3 : (fun x => casimir3d_eq3 C2 x (deriv G0 x) (deriv (deriv G0) x)
      (G2 x) (deriv G2 x) (deriv (deriv G2) x) (G4 x)) =ᶠ[𝓝 0] fun _ => (0 : ℝ)) (n : ℕ) :
    (2 * iteratedDeriv n G4 0 +
      (if 1 ≤ n then 4 * (n.descFactorial 1 : ℝ) * iteratedDeriv (n - 1) G4 0 else 0) +
      (if 2 ≤ n then (-8 : ℝ) * (n.descFactorial 2 : ℝ) * iteratedDeriv (n - 2) G4 0 else 0) +
      (if 3 ≤ n then (-16 : ℝ) * (n.descFactorial 3 : ℝ) * iteratedDeriv (n - 3) G4 0 else 0)) +
    ((1 / 8 : ℝ) * iteratedDeriv (n + 2) G2 0 +
      (if 1 ≤ n then (1 / 4 : ℝ) * (n.descFactorial 1 : ℝ) * iteratedDeriv (n + 1) G2 0 else 0) +
      (if 2 ≤ n then (-(1 / 2 : ℝ)) * (n.descFactorial 2 : ℝ) * iteratedDeriv n G2 0 else 0) +
      (if 3 ≤ n then (-1 : ℝ) * (n.descFactorial 3 : ℝ) * iteratedDeriv (n - 1) G2 0 else 0)) +
    ((1 / 4 : ℝ) * iteratedDeriv (n + 1) G2 0 +
      (if 1 ≤ n then (-7 : ℝ) * (n.descFactorial 1 : ℝ) * iteratedDeriv n G2 0 else 0) +
      (if 2 ≤ n then (-15 : ℝ) * (n.descFactorial 2 : ℝ) * iteratedDeriv (n - 1) G2 0 else 0)) +
    ((-6 - C2) * iteratedDeriv n G2 0 +
      (if 1 ≤ n then (-12 : ℝ) * (n.descFactorial 1 : ℝ) * iteratedDeriv (n - 1) G2 0 else 0)) +
    ((-(1 / 2 : ℝ)) * iteratedDeriv (n + 2) G0 0 +
      (if 1 ≤ n then (-3 : ℝ) * (n.descFactorial 1 : ℝ) * iteratedDeriv (n + 1) G0 0 else 0)) -
    iteratedDeriv (n + 1) G0 0 = 0 := by
  have hG0' : ContDiffAt ℝ ⊤ (deriv G0) 0 := hG0.derivWithin (by simp)
  have hG0'' : ContDiffAt ℝ ⊤ (deriv (deriv G0)) 0 := hG0'.derivWithin (by simp)
  have hG2' : ContDiffAt ℝ ⊤ (deriv G2) 0 := hG2.derivWithin (by simp)
  have hG2'' : ContDiffAt ℝ ⊤ (deriv (deriv G2)) 0 := hG2'.derivWithin (by simp)
  have hzero := heq3.iteratedDeriv_eq n
  have hz0 : iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) 0 = 0 := iteratedDeriv_const_zero
  rw [hz0] at hzero
  have hcub : ∀ (a0 a1 a2 a3 : ℝ) {f : ℝ → ℝ}, ContDiffAt ℝ ⊤ f 0 →
      ContDiffAt ℝ n (fun x => (a0 + a1 * x + a2 * x ^ 2 + a3 * x ^ 3) * f x) 0 :=
    fun a0 a1 a2 a3 f hf =>
      (((((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).add
        (contDiffAt_const.mul (contDiffAt_id.pow 2))).add
        (contDiffAt_const.mul (contDiffAt_id.pow 3))).mul hf).of_le le_top)
  have hT1 := hcub 2 4 (-8) (-16) hG4
  have hT2 := hcub (1 / 8) (1 / 4) (-(1 / 2)) (-1) hG2''
  have hT3 := hcub (1 / 4) (-7) (-15) 0 hG2'
  have hT4 := hcub (-6 - C2) (-12) 0 0 hG2
  have hT5 := hcub (-(1 / 2)) (-3) 0 0 hG0''
  have hT6 : ContDiffAt ℝ n (deriv G0) 0 := hG0'.of_le le_top
  have hrew : (fun x => casimir3d_eq3 C2 x (deriv G0 x) (deriv (deriv G0) x)
        (G2 x) (deriv G2 x) (deriv (deriv G2) x) (G4 x)) =
      fun x => ((((((2 + 4 * x + (-8) * x ^ 2 + (-16) * x ^ 3) * G4 x) +
        (((1 / 8 : ℝ) + (1 / 4 : ℝ) * x + (-(1 / 2 : ℝ)) * x ^ 2 + (-1) * x ^ 3) *
          deriv (deriv G2) x)) +
        (((1 / 4 : ℝ) + (-7) * x + (-15) * x ^ 2 + 0 * x ^ 3) * deriv G2 x)) +
        (((-6 - C2) + (-12) * x + 0 * x ^ 2 + 0 * x ^ 3) * G2 x)) +
        (((-(1 / 2 : ℝ)) + (-3) * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv (deriv G0) x)) -
        deriv G0 x := by
    ext x; unfold casimir3d_eq3; ring
  rw [hrew, iteratedDeriv_fun_sub ((((hT1.add hT2).add hT3).add hT4).add hT5) hT6,
    iteratedDeriv_fun_add (((hT1.add hT2).add hT3).add hT4) hT5,
    iteratedDeriv_fun_add ((hT1.add hT2).add hT3) hT4,
    iteratedDeriv_fun_add (hT1.add hT2) hT3, iteratedDeriv_fun_add hT1 hT2,
    iteratedDeriv_cubic_mul_zero _ _ _ _ n hG4, iteratedDeriv_cubic_mul_zero _ _ _ _ n hG2'',
    iteratedDeriv_cubic_mul_zero _ _ _ _ n hG2', iteratedDeriv_cubic_mul_zero _ _ _ _ n hG2,
    iteratedDeriv_cubic_mul_zero _ _ _ _ n hG0''] at hzero
  have hd01 : ∀ k : ℕ, iteratedDeriv k (deriv G0) 0 = iteratedDeriv (k + 1) G0 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hd02 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv G0)) 0 = iteratedDeriv (k + 2) G0 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have hd21 : ∀ k : ℕ, iteratedDeriv k (deriv G2) 0 = iteratedDeriv (k + 1) G2 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hd22 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv G2)) 0 = iteratedDeriv (k + 2) G2 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  simp only [hd01, hd02, hd21, hd22, zero_mul, ite_self, add_zero] at hzero
  by_cases h1 : 1 ≤ n <;> by_cases h2 : 2 ≤ n <;> by_cases h3 : 3 ≤ n <;>
    simp only [h1, h2, h3, ↓reduceIte] at hzero ⊢
  · rw [show n - 1 + 2 = n + 1 by omega, show n - 2 + 2 = n by omega,
      show n - 3 + 2 = n - 1 by omega, show n - 1 + 1 = n by omega,
      show n - 2 + 1 = n - 1 by omega] at hzero; linarith
  · rw [show n - 1 + 2 = n + 1 by omega, show n - 2 + 2 = n by omega,
      show n - 1 + 1 = n by omega, show n - 2 + 1 = n - 1 by omega] at hzero; linarith
  · omega
  · rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at hzero; linarith
  · omega
  · omega
  · omega
  · linarith

/-- Helper: `n`-th derivative of `casimir3d_eq5` evaluated at `x = 0` for `n ∈ {0, 1}`. -/
private lemma casimir3d_eq5_iteratedDeriv_zero {C2 : ℝ} {G2 G4 G6 : ℝ → ℝ}
    (hG2 : ContDiffAt ℝ ⊤ G2 0) (hG4 : ContDiffAt ℝ ⊤ G4 0) (hG6 : ContDiffAt ℝ ⊤ G6 0)
    (heq5 : (fun x => casimir3d_eq5 C2 x (deriv G2 x) (deriv (deriv G2) x)
      (G4 x) (deriv G4 x) (deriv (deriv G4) x) (G6 x)) =ᶠ[𝓝 0] fun _ => (0 : ℝ)) (n : ℕ)
    (hn : n ≤ 1) :
    ((9 / 2 : ℝ) * iteratedDeriv n G6 0 +
      (if 1 ≤ n then 9 * (n.descFactorial 1 : ℝ) * iteratedDeriv (n - 1) G6 0 else 0)) +
    ((1 / 8 : ℝ) * iteratedDeriv (n + 2) G4 0 +
      (if 1 ≤ n then (1 / 4 : ℝ) * (n.descFactorial 1 : ℝ) * iteratedDeriv (n + 1) G4 0 else 0)) +
    ((5 / 4 : ℝ) * iteratedDeriv (n + 1) G4 0 +
      (if 1 ≤ n then (-11 : ℝ) * (n.descFactorial 1 : ℝ) * iteratedDeriv n G4 0 else 0)) +
    ((-16 - C2) * iteratedDeriv n G4 0 +
      (if 1 ≤ n then (-48 : ℝ) * (n.descFactorial 1 : ℝ) * iteratedDeriv (n - 1) G4 0 else 0)) +
    ((-(1 / 2 : ℝ)) * iteratedDeriv (n + 2) G2 0 +
      (if 1 ≤ n then (-3 : ℝ) * (n.descFactorial 1 : ℝ) * iteratedDeriv (n + 1) G2 0 else 0)) -
    5 * iteratedDeriv (n + 1) G2 0 = 0 := by
  have hG2' : ContDiffAt ℝ ⊤ (deriv G2) 0 := hG2.derivWithin (by simp)
  have hG2'' : ContDiffAt ℝ ⊤ (deriv (deriv G2)) 0 := hG2'.derivWithin (by simp)
  have hG4' : ContDiffAt ℝ ⊤ (deriv G4) 0 := hG4.derivWithin (by simp)
  have hG4'' : ContDiffAt ℝ ⊤ (deriv (deriv G4)) 0 := hG4'.derivWithin (by simp)
  have hzero := heq5.iteratedDeriv_eq n
  have hz0 : iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) 0 = 0 := iteratedDeriv_const_zero
  rw [hz0] at hzero
  have hcub : ∀ (a0 a1 a2 a3 : ℝ) {f : ℝ → ℝ}, ContDiffAt ℝ ⊤ f 0 →
      ContDiffAt ℝ n (fun x => (a0 + a1 * x + a2 * x ^ 2 + a3 * x ^ 3) * f x) 0 :=
    fun a0 a1 a2 a3 f hf =>
      (((((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).add
        (contDiffAt_const.mul (contDiffAt_id.pow 2))).add
        (contDiffAt_const.mul (contDiffAt_id.pow 3))).mul hf).of_le le_top)
  have hT1 := hcub (9 / 2) 9 (-18) (-36) hG6
  have hT2 := hcub (1 / 8) (1 / 4) (-(1 / 2)) (-1) hG4''
  have hT3 := hcub (5 / 4) (-11) (-27) 0 hG4'
  have hT4 := hcub (-16 - C2) (-48) 0 0 hG4
  have hT5 := hcub (-(1 / 2)) (-3) 0 0 hG2''
  have hT6 : ContDiffAt ℝ n (fun x => 5 * deriv G2 x) 0 := (contDiffAt_const.mul hG2').of_le le_top
  have hrew : (fun x => casimir3d_eq5 C2 x (deriv G2 x) (deriv (deriv G2) x)
        (G4 x) (deriv G4 x) (deriv (deriv G4) x) (G6 x)) =
      fun x => (((((((9 / 2 : ℝ) + 9 * x + (-18) * x ^ 2 + (-36) * x ^ 3) * G6 x) +
        (((1 / 8 : ℝ) + (1 / 4 : ℝ) * x + (-(1 / 2 : ℝ)) * x ^ 2 + (-1) * x ^ 3) *
          deriv (deriv G4) x)) +
        (((5 / 4 : ℝ) + (-11) * x + (-27) * x ^ 2 + 0 * x ^ 3) * deriv G4 x)) +
        (((-16 - C2) + (-48) * x + 0 * x ^ 2 + 0 * x ^ 3) * G4 x)) +
        (((-(1 / 2 : ℝ)) + (-3) * x + 0 * x ^ 2 + 0 * x ^ 3) * deriv (deriv G2) x)) -
        5 * deriv G2 x := by
    ext x; unfold casimir3d_eq5; ring
  rw [hrew, iteratedDeriv_fun_sub ((((hT1.add hT2).add hT3).add hT4).add hT5) hT6,
    iteratedDeriv_fun_add (((hT1.add hT2).add hT3).add hT4) hT5,
    iteratedDeriv_fun_add ((hT1.add hT2).add hT3) hT4,
    iteratedDeriv_fun_add (hT1.add hT2) hT3, iteratedDeriv_fun_add hT1 hT2,
    iteratedDeriv_const_mul_field,
    iteratedDeriv_cubic_mul_zero _ _ _ _ n hG6, iteratedDeriv_cubic_mul_zero _ _ _ _ n hG4'',
    iteratedDeriv_cubic_mul_zero _ _ _ _ n hG4', iteratedDeriv_cubic_mul_zero _ _ _ _ n hG4,
    iteratedDeriv_cubic_mul_zero _ _ _ _ n hG2''] at hzero
  have hd21 : ∀ k : ℕ, iteratedDeriv k (deriv G2) 0 = iteratedDeriv (k + 1) G2 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hd22 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv G2)) 0 = iteratedDeriv (k + 2) G2 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have hd41 : ∀ k : ℕ, iteratedDeriv k (deriv G4) 0 = iteratedDeriv (k + 1) G4 0 :=
    fun k => (congrFun (iteratedDeriv_succ' (n := k)) 0).symm
  have hd42 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv G4)) 0 = iteratedDeriv (k + 2) G4 0 :=
    fun k => by
      rw [← congrFun (iteratedDeriv_succ' (n := k)) 0,
        ← congrFun (iteratedDeriv_succ' (n := k + 1)) 0]
  have hlt2 : ¬ 2 ≤ n := by omega
  have hlt3 : ¬ 3 ≤ n := by omega
  simp only [hd21, hd22, hd41, hd42, hlt2, hlt3, ↓reduceIte, add_zero] at hzero
  by_cases h1 : 1 ≤ n <;> simp only [h1, ↓reduceIte] at hzero ⊢
  · rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at hzero; linarith
  · linarith

/-- **Exact `Λ = 7` transverse derivative determination from the 3D `SO(4, 1)` Casimir PDE:**
for any smooth `y`-even 3D conformal block slices `G0, G2, G4, G6` solving the `y¹`, `y³`, `y⁵`
Casimir PDE projections near `x = 0`, all 12 transverse derivatives `G2^{(0..5)}(0)`,
`G4^{(0..3)}(0)`, `G6^{(0..1)}(0)` are uniquely determined by `G0^{(0..7)}(0)` via
`casimir3d_G2`, `casimir3d_G4`, `casimir3d_G6`. -/
theorem casimir3d_pde7_derivs_at_zero {C2 : ℝ} {G0 G2 G4 G6 : ℝ → ℝ}
    (hG0 : ContDiffAt ℝ ⊤ G0 0) (hG2 : ContDiffAt ℝ ⊤ G2 0)
    (hG4 : ContDiffAt ℝ ⊤ G4 0) (hG6 : ContDiffAt ℝ ⊤ G6 0)
    (heq1 : (fun x => casimir3d_eq1 C2 x (G0 x) (deriv G0 x) (deriv (deriv G0) x) (G2 x)) =ᶠ[𝓝 0]
      fun _ => (0 : ℝ))
    (heq3 : (fun x => casimir3d_eq3 C2 x (deriv G0 x) (deriv (deriv G0) x)
      (G2 x) (deriv G2 x) (deriv (deriv G2) x) (G4 x)) =ᶠ[𝓝 0] fun _ => (0 : ℝ))
    (heq5 : (fun x => casimir3d_eq5 C2 x (deriv G2 x) (deriv (deriv G2) x)
      (G4 x) (deriv G4 x) (deriv (deriv G4) x) (G6 x)) =ᶠ[𝓝 0] fun _ => (0 : ℝ)) :
    (∀ m : Fin 6, iteratedDeriv m G2 0 = casimir3d_G2 C2 (fun r => iteratedDeriv r G0 0) m) ∧
    (∀ m : Fin 4, iteratedDeriv m G4 0 = casimir3d_G4 C2 (fun r => iteratedDeriv r G0 0) m) ∧
    (∀ m : Fin 2, iteratedDeriv m G6 0 = casimir3d_G6 C2 (fun r => iteratedDeriv r G0 0) m) := by
  let g : Fin 8 → ℝ := fun r => iteratedDeriv r G0 0
  have hg0 : g 0 = iteratedDeriv 0 G0 0 := rfl
  have hg1 : g 1 = iteratedDeriv 1 G0 0 := rfl
  have hg2 : g 2 = iteratedDeriv 2 G0 0 := rfl
  have hg3 : g 3 = iteratedDeriv 3 G0 0 := rfl
  have hg4 : g 4 = iteratedDeriv 4 G0 0 := rfl
  have hg5 : g 5 = iteratedDeriv 5 G0 0 := rfl
  have hg6 : g 6 = iteratedDeriv 6 G0 0 := rfl
  have hg7 : g 7 = iteratedDeriv 7 G0 0 := rfl
  have h20 : iteratedDeriv 0 G2 0 = casimir3d_G2_0 C2 g := by
    have h := casimir3d_eq1_iteratedDeriv_zero hG0 hG2 heq1 0
    simp only [Nat.reduceLeDiff, ↓reduceIte, zero_add, add_zero] at h
    unfold casimir3d_G2_0; rw [hg0, hg1, hg2]; linarith
  have h21 : iteratedDeriv 1 G2 0 = casimir3d_G2_1 C2 g := by
    have h := casimir3d_eq1_iteratedDeriv_zero hG0 hG2 heq1 1
    simp only [Nat.descFactorial, le_refl, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub,
      Nat.reduceAdd, Nat.reduceMul, Nat.cast_one, add_zero] at h
    rw [h20] at h; unfold casimir3d_G2_1; rw [hg1, hg2, hg3]; linarith
  have h22 : iteratedDeriv 2 G2 0 = casimir3d_G2_2 C2 g := by
    have h := casimir3d_eq1_iteratedDeriv_zero hG0 hG2 heq1 2
    simp only [Nat.descFactorial, le_refl, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub,
      Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat, add_zero] at h
    rw [h20, h21] at h; unfold casimir3d_G2_2; rw [hg1, hg2, hg3, hg4]; linarith
  have h23 : iteratedDeriv 3 G2 0 = casimir3d_G2_3 C2 g := by
    have h := casimir3d_eq1_iteratedDeriv_zero hG0 hG2 heq1 3
    simp only [Nat.descFactorial, le_refl, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub,
      Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat] at h
    rw [h20, h21, h22] at h; unfold casimir3d_G2_3; rw [hg2, hg3, hg4, hg5]; linarith
  have h24 : iteratedDeriv 4 G2 0 = casimir3d_G2_4 C2 g := by
    have h := casimir3d_eq1_iteratedDeriv_zero hG0 hG2 heq1 4
    simp only [Nat.descFactorial, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub,
      Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat] at h
    rw [h21, h22, h23] at h; unfold casimir3d_G2_4; rw [hg3, hg4, hg5, hg6]; linarith
  have h25 : iteratedDeriv 5 G2 0 = casimir3d_G2_5 C2 g := by
    have h := casimir3d_eq1_iteratedDeriv_zero hG0 hG2 heq1 5
    simp only [Nat.descFactorial, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub,
      Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat] at h
    rw [h22, h23, h24] at h; unfold casimir3d_G2_5; rw [hg4, hg5, hg6, hg7]; linarith
  have h40 : iteratedDeriv 0 G4 0 = casimir3d_G4_0 C2 g := by
    have h := casimir3d_eq3_iteratedDeriv_zero hG0 hG2 hG4 heq3 0
    simp only [Nat.reduceLeDiff, ↓reduceIte, zero_add, add_zero] at h
    rw [h20, h21, h22] at h; unfold casimir3d_G4_0; rw [hg1, hg2]; linarith
  have h41 : iteratedDeriv 1 G4 0 = casimir3d_G4_1 C2 g := by
    have h := casimir3d_eq3_iteratedDeriv_zero hG0 hG2 hG4 heq3 1
    simp only [Nat.descFactorial, le_refl, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub,
      Nat.reduceAdd, Nat.reduceMul, Nat.cast_one, add_zero] at h
    rw [h20, h21, h22, h23, h40] at h; unfold casimir3d_G4_1; rw [hg2, hg3]; linarith
  have h42 : iteratedDeriv 2 G4 0 = casimir3d_G4_2 C2 g := by
    have h := casimir3d_eq3_iteratedDeriv_zero hG0 hG2 hG4 heq3 2
    simp only [Nat.descFactorial, le_refl, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub,
      Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat, add_zero] at h
    rw [h21, h22, h23, h24, h40, h41] at h; unfold casimir3d_G4_2; rw [hg3, hg4]; linarith
  have h43 : iteratedDeriv 3 G4 0 = casimir3d_G4_3 C2 g := by
    have h := casimir3d_eq3_iteratedDeriv_zero hG0 hG2 hG4 heq3 3
    simp only [Nat.descFactorial, le_refl, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub,
      Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat] at h
    rw [h22, h23, h24, h25, h40, h41, h42] at h; unfold casimir3d_G4_3; rw [hg4, hg5]; linarith
  have h60 : iteratedDeriv 0 G6 0 = casimir3d_G6_0 C2 g := by
    have h := casimir3d_eq5_iteratedDeriv_zero hG2 hG4 hG6 heq5 0 (by omega)
    simp only [Nat.reduceLeDiff, ↓reduceIte, zero_add, add_zero] at h
    rw [h21, h22, h40, h41, h42] at h; unfold casimir3d_G6_0; linarith
  have h61 : iteratedDeriv 1 G6 0 = casimir3d_G6_1 C2 g := by
    have h := casimir3d_eq5_iteratedDeriv_zero hG2 hG4 hG6 heq5 1 (by omega)
    simp only [Nat.descFactorial, le_refl, ↓reduceIte, Nat.reduceSub, Nat.reduceAdd] at h
    rw [h22, h23, h40, h41, h42, h43, h60] at h; unfold casimir3d_G6_1; linarith
  refine ⟨fun m => ?_, fun m => ?_, fun m => ?_⟩
  · fin_cases m
    · exact h20
    · exact h21
    · exact h22
    · exact h23
    · exact h24
    · exact h25
  · fin_cases m
    · exact h40
    · exact h41
    · exact h42
    · exact h43
  · fin_cases m
    · exact h60
    · exact h61

/-- Exact `k`-th derivative of `(1 - 2 x)^β` at `x = 0` for any real exponent `β`. -/
theorem iteratedDeriv_one_sub_two_x_rpow (β : ℝ) (k : ℕ) :
    iteratedDeriv k (fun x : ℝ => (1 - 2 * x) ^ β) 0 =
      (-2 : ℝ) ^ k * ∏ j ∈ Finset.range k, (β - (j : ℝ)) := by
  induction k generalizing β with
  | zero => simp
  | succ k ih =>
    have hode : deriv (fun x : ℝ => (1 - 2 * x) ^ β) =ᶠ[𝓝 (0 : ℝ)]
        fun x : ℝ => (-2 * β) * (1 - 2 * x) ^ (β - 1) := by
      have hmem : Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) ∈ 𝓝 (0 : ℝ) :=
        Ioo_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [hmem] with x hx
      have hpos : 0 < 1 - 2 * x := by linarith [hx.2]
      have hlin : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id x).const_mul (2 : ℝ))
      have hd := hlin.rpow_const (p := β) (Or.inl hpos.ne')
      exact hd.deriv.trans (by ring)
    rw [congrFun (iteratedDeriv_succ' (n := k)) 0, hode.iteratedDeriv_eq k,
      iteratedDeriv_const_mul_field, ih (β - 1), Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, Nat.cast_succ]
    have hprod : (∏ j ∈ Finset.range k, (β - 1 - (j : ℝ))) =
        ∏ j ∈ Finset.range k, (β - ((j : ℝ) + 1)) := by
      refine Finset.prod_congr rfl fun j _ => by ring
    rw [hprod]
    ring

/-- Normalized Taylor coefficient `[x^m] (1 - 2 x)^β = (-2)^m / m! * ∏_{j<m} (β - j)`. -/
def binomPowCoeff (β : ℝ) (m : ℕ) : ℝ :=
  ((-2 : ℝ) ^ m / (m.factorial : ℝ)) * ∏ j ∈ Finset.range m, (β - (j : ℝ))

/-- Normalized Taylor coefficient `[x^m] W_{2r}(x)` of the `y^{2r}`-slice of
`4^a ((1/2 - x)² - y²)^a = ((1 - 2 x)² - 4 y²)^a` (`r ∈ {0, 1, 2, 3}`). -/
def crossingW (a : ℝ) (r m : ℕ) : ℝ :=
  match r with
  | 0 => binomPowCoeff (2 * a) m
  | 1 => (-4 * a) * binomPowCoeff (2 * a - 2) m
  | 2 => (8 * a * (a - 1)) * binomPowCoeff (2 * a - 4) m
  | _ => (-(32 / 3 : ℝ) * a * (a - 1) * (a - 2)) * binomPowCoeff (2 * a - 6) m

/-- Normalized Cauchy product `∑_{j=0}^m crossingW a r (m - j) * (G_j / j!)`. -/
def crossingSliceTerm (a : ℝ) (r m : ℕ) (G : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), crossingW a r (m - j) * (G j / (j.factorial : ℝ))

/-- **Exact 10-component `Λ = 7` 3D crossing vector `crossing3dVec7 a C2 g`:**
normalized Taylor coefficients `[x^m y^{2k}] (4^a ((1/2 - x)² - y²)^a g(x, y))` at `(x, y) = (0, 0)`
ordered as:
* `0`: `(1, 0)`, `1`: `(3, 0)`, `2`: `(5, 0)`, `3`: `(7, 0)`
* `4`: `(1, 2)`, `5`: `(3, 2)`, `6`: `(5, 2)`
* `7`: `(1, 4)`, `8`: `(3, 4)`
* `9`: `(1, 6)`. -/
def crossing3dVec7 (a C2 : ℝ) (g : Fin 8 → ℝ) : Fin 10 → ℝ :=
  let G0 : ℕ → ℝ := fun n => if h : n < 8 then g ⟨n, h⟩ else 0
  let G2 : ℕ → ℝ := fun n => if h : n < 6 then casimir3d_G2 C2 g ⟨n, h⟩ else 0
  let G4 : ℕ → ℝ := fun n => if h : n < 4 then casimir3d_G4 C2 g ⟨n, h⟩ else 0
  let G6 : ℕ → ℝ := fun n => if h : n < 2 then casimir3d_G6 C2 g ⟨n, h⟩ else 0
  fun j => match j with
  | ⟨0, _⟩ => crossingSliceTerm a 0 1 G0
  | ⟨1, _⟩ => crossingSliceTerm a 0 3 G0
  | ⟨2, _⟩ => crossingSliceTerm a 0 5 G0
  | ⟨3, _⟩ => crossingSliceTerm a 0 7 G0
  | ⟨4, _⟩ => crossingSliceTerm a 0 1 G2 + crossingSliceTerm a 1 1 G0
  | ⟨5, _⟩ => crossingSliceTerm a 0 3 G2 + crossingSliceTerm a 1 3 G0
  | ⟨6, _⟩ => crossingSliceTerm a 0 5 G2 + crossingSliceTerm a 1 5 G0
  | ⟨7, _⟩ => crossingSliceTerm a 0 1 G4 + crossingSliceTerm a 1 1 G2 +
      crossingSliceTerm a 2 1 G0
  | ⟨8, _⟩ => crossingSliceTerm a 0 3 G4 + crossingSliceTerm a 1 3 G2 +
      crossingSliceTerm a 2 3 G0
  | ⟨9, _⟩ => crossingSliceTerm a 0 1 G6 + crossingSliceTerm a 1 1 G4 +
      crossingSliceTerm a 2 1 G2 + crossingSliceTerm a 3 1 G0

/-- Exact `m`-th normalized Taylor coefficient of `(1 - 2 x)^β * G x` at `x = 0` for `C^∞` `G`. -/
theorem iteratedDeriv_binomPow_mul_zero (β : ℝ) (m : ℕ) {G : ℝ → ℝ} (hG : ContDiffAt ℝ ⊤ G 0) :
    iteratedDeriv m (fun x => (1 - 2 * x) ^ β * G x) 0 / (m.factorial : ℝ) =
      ∑ j ∈ Finset.range (m + 1),
        binomPowCoeff β (m - j) * (iteratedDeriv j G 0 / (j.factorial : ℝ)) := by
  have hW : ContDiffAt ℝ m (fun x : ℝ => (1 - 2 * x) ^ β) 0 :=
    ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).rpow_const_of_ne
      (by norm_num)).of_le le_top
  rw [iteratedDeriv_fun_mul hW (hG.of_le le_top), div_eq_mul_inv, Finset.sum_mul]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← div_eq_mul_inv]
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : m + 1 - 1 - j = m - j := by omega
  have hsub2 : m - (m - j) = j := by omega
  rw [hsub, hsub2, iteratedDeriv_one_sub_two_x_rpow, binomPowCoeff]
  have hchoose : (m.choose (m - j) : ℝ) * ((m - j).factorial : ℝ) * (j.factorial : ℝ) =
      (m.factorial : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le m j)
    rw [hsub2] at this
    exact_mod_cast this
  have hfm : (m.factorial : ℝ) ≠ 0 := by positivity
  have hfj : (j.factorial : ℝ) ≠ 0 := by positivity
  have hfmj : ((m - j).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hfm, hfj, hfmj]
  rw [← hchoose]; ring

/-- Odd-derivative identity: for odd `m`,
`iteratedDeriv m (fun x => H x - H (-x)) 0 = 2 H^{(m)}(0)`. -/
theorem iteratedDeriv_odd_antisym_zero {m : ℕ} (hm : Odd m) {H : ℝ → ℝ}
    (hH : ContDiffAt ℝ ⊤ H 0) :
    iteratedDeriv m (fun x => H x - H (-x)) 0 = 2 * iteratedDeriv m H 0 := by
  have hHn : ContDiffAt ℝ m H 0 := hH.of_le le_top
  have hHn0 : ContDiffAt ℝ m H (-0) := by simpa only [neg_zero] using hHn
  have hHneg : ContDiffAt ℝ m (fun x => H (-x)) 0 := hHn0.comp 0 contDiffAt_id.neg
  rw [iteratedDeriv_fun_sub hHn hHneg, iteratedDeriv_comp_neg, neg_zero, smul_eq_mul,
    hm.neg_one_pow]
  ring

/-- Identity-block 10-component `Λ = 7` crossing vector (`Δ = 0, ℓ = 0, C_2 = 0, g = 1`). -/
def identity3dCrossingVec7 (a : ℝ) : Fin 10 → ℝ :=
  crossing3dVec7 a 0 (fun r => if r.val = 0 then 1 else 0)

/-- Normalized 10-component `Λ = 7` crossing vector of the pure radial basis function `r_p(x)`,
divided by `r_p(0) = ρ(1/2)^p > 0`. -/
def radialBasisVec3D7 (a C2 p : ℝ) : Fin 10 → ℝ :=
  crossing3dVec7 a C2 (fun r => radialPowDerivCoeff r p)

/-- Linearity of `casimir3d_G2` in `g`: addition and scaling. -/
private lemma casimir3d_G2_add (C2 : ℝ) (g h : Fin 8 → ℝ) (m : Fin 6) :
    casimir3d_G2 C2 (g + h) m = casimir3d_G2 C2 g m + casimir3d_G2 C2 h m := by
  have h0 : casimir3d_G2_0 C2 (g + h) = casimir3d_G2_0 C2 g + casimir3d_G2_0 C2 h := by
    unfold casimir3d_G2_0; simp only [Pi.add_apply]; ring
  have h1 : casimir3d_G2_1 C2 (g + h) = casimir3d_G2_1 C2 g + casimir3d_G2_1 C2 h := by
    unfold casimir3d_G2_1; rw [h0]; simp only [Pi.add_apply]; ring
  have h2 : casimir3d_G2_2 C2 (g + h) = casimir3d_G2_2 C2 g + casimir3d_G2_2 C2 h := by
    unfold casimir3d_G2_2; rw [h0, h1]; simp only [Pi.add_apply]; ring
  have h3 : casimir3d_G2_3 C2 (g + h) = casimir3d_G2_3 C2 g + casimir3d_G2_3 C2 h := by
    unfold casimir3d_G2_3; rw [h0, h1, h2]; simp only [Pi.add_apply]; ring
  have h4 : casimir3d_G2_4 C2 (g + h) = casimir3d_G2_4 C2 g + casimir3d_G2_4 C2 h := by
    unfold casimir3d_G2_4; rw [h1, h2, h3]; simp only [Pi.add_apply]; ring
  have h5 : casimir3d_G2_5 C2 (g + h) = casimir3d_G2_5 C2 g + casimir3d_G2_5 C2 h := by
    unfold casimir3d_G2_5; rw [h2, h3, h4]; simp only [Pi.add_apply]; ring
  fin_cases m
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

private lemma casimir3d_G2_smul (C2 s : ℝ) (g : Fin 8 → ℝ) (m : Fin 6) :
    casimir3d_G2 C2 (s • g) m = s * casimir3d_G2 C2 g m := by
  have h0 : casimir3d_G2_0 C2 (s • g) = s * casimir3d_G2_0 C2 g := by
    unfold casimir3d_G2_0; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have h1 : casimir3d_G2_1 C2 (s • g) = s * casimir3d_G2_1 C2 g := by
    unfold casimir3d_G2_1; rw [h0]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have h2 : casimir3d_G2_2 C2 (s • g) = s * casimir3d_G2_2 C2 g := by
    unfold casimir3d_G2_2; rw [h0, h1]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have h3 : casimir3d_G2_3 C2 (s • g) = s * casimir3d_G2_3 C2 g := by
    unfold casimir3d_G2_3; rw [h0, h1, h2]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have h4 : casimir3d_G2_4 C2 (s • g) = s * casimir3d_G2_4 C2 g := by
    unfold casimir3d_G2_4; rw [h1, h2, h3]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have h5 : casimir3d_G2_5 C2 (s • g) = s * casimir3d_G2_5 C2 g := by
    unfold casimir3d_G2_5; rw [h2, h3, h4]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  fin_cases m
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

private lemma casimir3d_G4_add (C2 : ℝ) (g h : Fin 8 → ℝ) (m : Fin 4) :
    casimir3d_G4 C2 (g + h) m = casimir3d_G4 C2 g m + casimir3d_G4 C2 h m := by
  have g20 : casimir3d_G2_0 C2 (g + h) = casimir3d_G2_0 C2 g + casimir3d_G2_0 C2 h :=
    casimir3d_G2_add C2 g h 0
  have g21 : casimir3d_G2_1 C2 (g + h) = casimir3d_G2_1 C2 g + casimir3d_G2_1 C2 h :=
    casimir3d_G2_add C2 g h 1
  have g22 : casimir3d_G2_2 C2 (g + h) = casimir3d_G2_2 C2 g + casimir3d_G2_2 C2 h :=
    casimir3d_G2_add C2 g h 2
  have g23 : casimir3d_G2_3 C2 (g + h) = casimir3d_G2_3 C2 g + casimir3d_G2_3 C2 h :=
    casimir3d_G2_add C2 g h 3
  have g24 : casimir3d_G2_4 C2 (g + h) = casimir3d_G2_4 C2 g + casimir3d_G2_4 C2 h :=
    casimir3d_G2_add C2 g h 4
  have g25 : casimir3d_G2_5 C2 (g + h) = casimir3d_G2_5 C2 g + casimir3d_G2_5 C2 h :=
    casimir3d_G2_add C2 g h 5
  have h0 : casimir3d_G4_0 C2 (g + h) = casimir3d_G4_0 C2 g + casimir3d_G4_0 C2 h := by
    unfold casimir3d_G4_0; rw [g20, g21, g22]; simp only [Pi.add_apply]; ring
  have h1 : casimir3d_G4_1 C2 (g + h) = casimir3d_G4_1 C2 g + casimir3d_G4_1 C2 h := by
    unfold casimir3d_G4_1; rw [h0, g20, g21, g22, g23]; simp only [Pi.add_apply]; ring
  have h2 : casimir3d_G4_2 C2 (g + h) = casimir3d_G4_2 C2 g + casimir3d_G4_2 C2 h := by
    unfold casimir3d_G4_2; rw [h0, h1, g21, g22, g23, g24]; simp only [Pi.add_apply]; ring
  have h3 : casimir3d_G4_3 C2 (g + h) = casimir3d_G4_3 C2 g + casimir3d_G4_3 C2 h := by
    unfold casimir3d_G4_3; rw [h0, h1, h2, g22, g23, g24, g25]; simp only [Pi.add_apply]; ring
  fin_cases m
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma casimir3d_G4_smul (C2 s : ℝ) (g : Fin 8 → ℝ) (m : Fin 4) :
    casimir3d_G4 C2 (s • g) m = s * casimir3d_G4 C2 g m := by
  have g20 : casimir3d_G2_0 C2 (s • g) = s * casimir3d_G2_0 C2 g := casimir3d_G2_smul C2 s g 0
  have g21 : casimir3d_G2_1 C2 (s • g) = s * casimir3d_G2_1 C2 g := casimir3d_G2_smul C2 s g 1
  have g22 : casimir3d_G2_2 C2 (s • g) = s * casimir3d_G2_2 C2 g := casimir3d_G2_smul C2 s g 2
  have g23 : casimir3d_G2_3 C2 (s • g) = s * casimir3d_G2_3 C2 g := casimir3d_G2_smul C2 s g 3
  have g24 : casimir3d_G2_4 C2 (s • g) = s * casimir3d_G2_4 C2 g := casimir3d_G2_smul C2 s g 4
  have g25 : casimir3d_G2_5 C2 (s • g) = s * casimir3d_G2_5 C2 g := casimir3d_G2_smul C2 s g 5
  have h0 : casimir3d_G4_0 C2 (s • g) = s * casimir3d_G4_0 C2 g := by
    unfold casimir3d_G4_0; rw [g20, g21, g22]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have h1 : casimir3d_G4_1 C2 (s • g) = s * casimir3d_G4_1 C2 g := by
    unfold casimir3d_G4_1; rw [h0, g20, g21, g22, g23]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have h2 : casimir3d_G4_2 C2 (s • g) = s * casimir3d_G4_2 C2 g := by
    unfold casimir3d_G4_2; rw [h0, h1, g21, g22, g23, g24]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have h3 : casimir3d_G4_3 C2 (s • g) = s * casimir3d_G4_3 C2 g := by
    unfold casimir3d_G4_3; rw [h0, h1, h2, g22, g23, g24, g25]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  fin_cases m
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma casimir3d_G6_add (C2 : ℝ) (g h : Fin 8 → ℝ) (m : Fin 2) :
    casimir3d_G6 C2 (g + h) m = casimir3d_G6 C2 g m + casimir3d_G6 C2 h m := by
  have g21 : casimir3d_G2_1 C2 (g + h) = casimir3d_G2_1 C2 g + casimir3d_G2_1 C2 h :=
    casimir3d_G2_add C2 g h 1
  have g22 : casimir3d_G2_2 C2 (g + h) = casimir3d_G2_2 C2 g + casimir3d_G2_2 C2 h :=
    casimir3d_G2_add C2 g h 2
  have g23 : casimir3d_G2_3 C2 (g + h) = casimir3d_G2_3 C2 g + casimir3d_G2_3 C2 h :=
    casimir3d_G2_add C2 g h 3
  have g40 : casimir3d_G4_0 C2 (g + h) = casimir3d_G4_0 C2 g + casimir3d_G4_0 C2 h :=
    casimir3d_G4_add C2 g h 0
  have g41 : casimir3d_G4_1 C2 (g + h) = casimir3d_G4_1 C2 g + casimir3d_G4_1 C2 h :=
    casimir3d_G4_add C2 g h 1
  have g42 : casimir3d_G4_2 C2 (g + h) = casimir3d_G4_2 C2 g + casimir3d_G4_2 C2 h :=
    casimir3d_G4_add C2 g h 2
  have g43 : casimir3d_G4_3 C2 (g + h) = casimir3d_G4_3 C2 g + casimir3d_G4_3 C2 h :=
    casimir3d_G4_add C2 g h 3
  have h0 : casimir3d_G6_0 C2 (g + h) = casimir3d_G6_0 C2 g + casimir3d_G6_0 C2 h := by
    unfold casimir3d_G6_0; rw [g21, g22, g40, g41, g42]; ring
  have h1 : casimir3d_G6_1 C2 (g + h) = casimir3d_G6_1 C2 g + casimir3d_G6_1 C2 h := by
    unfold casimir3d_G6_1; rw [h0, g22, g23, g40, g41, g42, g43]; ring
  fin_cases m
  · exact h0
  · exact h1

private lemma casimir3d_G6_smul (C2 s : ℝ) (g : Fin 8 → ℝ) (m : Fin 2) :
    casimir3d_G6 C2 (s • g) m = s * casimir3d_G6 C2 g m := by
  have g21 : casimir3d_G2_1 C2 (s • g) = s * casimir3d_G2_1 C2 g := casimir3d_G2_smul C2 s g 1
  have g22 : casimir3d_G2_2 C2 (s • g) = s * casimir3d_G2_2 C2 g := casimir3d_G2_smul C2 s g 2
  have g23 : casimir3d_G2_3 C2 (s • g) = s * casimir3d_G2_3 C2 g := casimir3d_G2_smul C2 s g 3
  have g40 : casimir3d_G4_0 C2 (s • g) = s * casimir3d_G4_0 C2 g := casimir3d_G4_smul C2 s g 0
  have g41 : casimir3d_G4_1 C2 (s • g) = s * casimir3d_G4_1 C2 g := casimir3d_G4_smul C2 s g 1
  have g42 : casimir3d_G4_2 C2 (s • g) = s * casimir3d_G4_2 C2 g := casimir3d_G4_smul C2 s g 2
  have g43 : casimir3d_G4_3 C2 (s • g) = s * casimir3d_G4_3 C2 g := casimir3d_G4_smul C2 s g 3
  have h0 : casimir3d_G6_0 C2 (s • g) = s * casimir3d_G6_0 C2 g := by
    unfold casimir3d_G6_0; rw [g21, g22, g40, g41, g42]; ring
  have h1 : casimir3d_G6_1 C2 (s • g) = s * casimir3d_G6_1 C2 g := by
    unfold casimir3d_G6_1; rw [h0, g22, g23, g40, g41, g42, g43]; ring
  fin_cases m
  · exact h0
  · exact h1

private lemma crossingSliceTerm_add (a : ℝ) (r m : ℕ) (G H : ℕ → ℝ) :
    crossingSliceTerm a r m (fun n => G n + H n) =
      crossingSliceTerm a r m G + crossingSliceTerm a r m H := by
  unfold crossingSliceTerm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma crossingSliceTerm_smul (a s : ℝ) (r m : ℕ) (G : ℕ → ℝ) :
    crossingSliceTerm a r m (fun n => s * G n) = s * crossingSliceTerm a r m G := by
  unfold crossingSliceTerm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Exact `ℝ`-linear map realizing the `j`-th component of `crossing3dVec7 a C2`. -/
def crossing3dLinearMap7 (a C2 : ℝ) (j : Fin 10) : (Fin 8 → ℝ) →ₗ[ℝ] ℝ where
  toFun g := crossing3dVec7 a C2 g j
  map_add' g h := by
    have h0 : (fun n => if hn : n < 8 then (g + h) ⟨n, hn⟩ else 0) =
        fun n => (if hn : n < 8 then g ⟨n, hn⟩ else 0) +
          (if hn : n < 8 then h ⟨n, hn⟩ else 0) := by
      ext n; split_ifs <;> simp
    have h2 : (fun n => if hn : n < 6 then casimir3d_G2 C2 (g + h) ⟨n, hn⟩ else 0) =
        fun n => (if hn : n < 6 then casimir3d_G2 C2 g ⟨n, hn⟩ else 0) +
          (if hn : n < 6 then casimir3d_G2 C2 h ⟨n, hn⟩ else 0) := by
      ext n; split_ifs with hn
      · exact casimir3d_G2_add C2 g h ⟨n, hn⟩
      · ring
    have h4 : (fun n => if hn : n < 4 then casimir3d_G4 C2 (g + h) ⟨n, hn⟩ else 0) =
        fun n => (if hn : n < 4 then casimir3d_G4 C2 g ⟨n, hn⟩ else 0) +
          (if hn : n < 4 then casimir3d_G4 C2 h ⟨n, hn⟩ else 0) := by
      ext n; split_ifs with hn
      · exact casimir3d_G4_add C2 g h ⟨n, hn⟩
      · ring
    have h6 : (fun n => if hn : n < 2 then casimir3d_G6 C2 (g + h) ⟨n, hn⟩ else 0) =
        fun n => (if hn : n < 2 then casimir3d_G6 C2 g ⟨n, hn⟩ else 0) +
          (if hn : n < 2 then casimir3d_G6 C2 h ⟨n, hn⟩ else 0) := by
      ext n; split_ifs with hn
      · exact casimir3d_G6_add C2 g h ⟨n, hn⟩
      · ring
    fin_cases j <;>
      simp only [crossing3dVec7, h0, h2, h4, h6, crossingSliceTerm_add] <;> ring
  map_smul' s g := by
    have h0 : (fun n => if hn : n < 8 then (s • g) ⟨n, hn⟩ else 0) =
        fun n => s * (if hn : n < 8 then g ⟨n, hn⟩ else 0) := by
      ext n; split_ifs <;> simp
    have h2 : (fun n => if hn : n < 6 then casimir3d_G2 C2 (s • g) ⟨n, hn⟩ else 0) =
        fun n => s * (if hn : n < 6 then casimir3d_G2 C2 g ⟨n, hn⟩ else 0) := by
      ext n; split_ifs with hn
      · exact casimir3d_G2_smul C2 s g ⟨n, hn⟩
      · ring
    have h4 : (fun n => if hn : n < 4 then casimir3d_G4 C2 (s • g) ⟨n, hn⟩ else 0) =
        fun n => s * (if hn : n < 4 then casimir3d_G4 C2 g ⟨n, hn⟩ else 0) := by
      ext n; split_ifs with hn
      · exact casimir3d_G4_smul C2 s g ⟨n, hn⟩
      · ring
    have h6 : (fun n => if hn : n < 2 then casimir3d_G6 C2 (s • g) ⟨n, hn⟩ else 0) =
        fun n => s * (if hn : n < 2 then casimir3d_G6 C2 g ⟨n, hn⟩ else 0) := by
      ext n; split_ifs with hn
      · exact casimir3d_G6_smul C2 s g ⟨n, hn⟩
      · ring
    fin_cases j <;>
      simp only [crossing3dVec7, h0, h2, h4, h6, crossingSliceTerm_smul, RingHom.id_apply,
        smul_eq_mul] <;> ring

/-- Exact finite-basis expansion of `crossing3dVec7 a C2 g j` over `r : Fin 8`. -/
theorem crossing3dVec7_eq_sum_basis (a C2 : ℝ) (g : Fin 8 → ℝ) (j : Fin 10) :
    crossing3dVec7 a C2 g j =
      ∑ r : Fin 8, crossing3dVec7 a C2 (Pi.single r 1) j * g r := by
  have hg : g = ∑ r : Fin 8, g r • Pi.single r (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc crossing3dVec7 a C2 g j
      = crossing3dLinearMap7 a C2 j (∑ r : Fin 8, g r • Pi.single r (1 : ℝ)) := by
        conv_lhs => rw [hg]
        rfl
    _ = ∑ r : Fin 8, g r * crossing3dLinearMap7 a C2 j (Pi.single r 1) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ => by rw [map_smul, smul_eq_mul]
    _ = ∑ r : Fin 8, crossing3dVec7 a C2 (Pi.single r 1) j * g r := by
        refine Finset.sum_congr rfl fun r _ => by simp [crossing3dLinearMap7, mul_comm]

/-- Exact scaling identity: evaluating `crossing3dVec7 a C2` on the exact derivatives
`iteratedDeriv r (radialPow p) 0` equals `radialPow p 0 * radialBasisVec3D7 a C2 p`. -/
theorem crossing3dVec7_radialPow_eq (a C2 p : ℝ) (j : Fin 10) :
    crossing3dVec7 a C2 (fun r => iteratedDeriv r (radialPow p) 0) j =
      radialPow p 0 * radialBasisVec3D7 a C2 p j := by
  have hfun : (fun r : Fin 8 => iteratedDeriv r (radialPow p) 0) =
      radialPow p 0 • (fun r => radialPowDerivCoeff r p) := by
    ext r; simp only [Pi.smul_apply, smul_eq_mul, iteratedDeriv_radialPow_zero, mul_comm]
  rw [hfun]
  unfold radialBasisVec3D7
  have h := (crossing3dLinearMap7 a C2 j).map_smul (radialPow p 0)
    (fun r => radialPowDerivCoeff r p)
  simpa only [crossing3dLinearMap7, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] using h

end Casimir3DPDE7

/-! ## C. 1D Cubic Bernstein Positivity Reduction & `Λ = 7` Unitary 3D Blocks -/

section Unitary3DBlock7

/-- **Exact 1D Cubic Bernstein Positivity Reduction:**
if `L ≤ C2 ≤ U` and the four cubic Bernstein coefficients `B0, B1, B2, B3` of
`f(y) = c0 + c1 y + c2 y² + c3 y³` on `[L, U]` are all nonnegative, then `0 ≤ f(C2)`. -/
theorem cubic_bernstein_nonneg {c0 c1 c2 c3 L U C2 : ℝ}
    (hL : L ≤ C2) (hU : C2 ≤ U)
    (hB0 : 0 ≤ c0 + c1 * L + c2 * L ^ 2 + c3 * L ^ 3)
    (hB1 : 0 ≤ 3 * (c0 + c1 * L + c2 * L ^ 2 + c3 * L ^ 3) +
      (c1 + 2 * c2 * L + 3 * c3 * L ^ 2) * (U - L))
    (hB2 : 0 ≤ 3 * (c0 + c1 * L + c2 * L ^ 2 + c3 * L ^ 3) +
      2 * (c1 + 2 * c2 * L + 3 * c3 * L ^ 2) * (U - L) +
      (c2 + 3 * c3 * L) * (U - L) ^ 2)
    (hB3 : 0 ≤ (c0 + c1 * L + c2 * L ^ 2 + c3 * L ^ 3) +
      (c1 + 2 * c2 * L + 3 * c3 * L ^ 2) * (U - L) +
      (c2 + 3 * c3 * L) * (U - L) ^ 2 + c3 * (U - L) ^ 3) :
    0 ≤ c0 + c1 * C2 + c2 * C2 ^ 2 + c3 * C2 ^ 3 := by
  by_cases hW : U - L = 0
  · have hC : C2 = L := by linarith
    rw [hC]; exact hB0
  · have hWpos : 0 < U - L := lt_of_le_of_ne (by linarith) (Ne.symm hW)
    set y1 : ℝ := C2 - L
    set y2 : ℝ := U - C2
    have hy1 : 0 ≤ y1 := by linarith
    have hy2 : 0 ≤ y2 := by linarith
    have hid : (U - L) ^ 3 * (c0 + c1 * C2 + c2 * C2 ^ 2 + c3 * C2 ^ 3) =
        (c0 + c1 * L + c2 * L ^ 2 + c3 * L ^ 3) * y2 ^ 3 +
        (3 * (c0 + c1 * L + c2 * L ^ 2 + c3 * L ^ 3) +
          (c1 + 2 * c2 * L + 3 * c3 * L ^ 2) * (U - L)) * y1 * y2 ^ 2 +
        (3 * (c0 + c1 * L + c2 * L ^ 2 + c3 * L ^ 3) +
          2 * (c1 + 2 * c2 * L + 3 * c3 * L ^ 2) * (U - L) +
          (c2 + 3 * c3 * L) * (U - L) ^ 2) * y1 ^ 2 * y2 +
        ((c0 + c1 * L + c2 * L ^ 2 + c3 * L ^ 3) +
          (c1 + 2 * c2 * L + 3 * c3 * L ^ 2) * (U - L) +
          (c2 + 3 * c3 * L) * (U - L) ^ 2 + c3 * (U - L) ^ 3) * y1 ^ 3 := by
      dsimp only [y1, y2]; ring
    have hprod_nn : 0 ≤ (U - L) ^ 3 * (c0 + c1 * C2 + c2 * C2 ^ 2 + c3 * C2 ^ 3) := by
      rw [hid]; positivity
    exact nonneg_of_mul_nonneg_right hprod_nn (pow_pos hWpos 3)

/-- A unitary 3D (`SO(4, 1)`) conformal block at derivative order `Λ = 7` for external scalar
dimension `a = Δ_σ`, scaling dimension `Δ`, and even spin `ℓ`, with infinite convergent positive
radial expansion `g(x, 0) = ∑_{k=0}^∞ c_k ρ(1/2 + x)^{Δ + 2k}` (`c_0 > 0`,
`c_1 = b_2(Δ, ℓ) · c_0`, `c_k ≥ 0` for all `k ≥ 2`) and exact 10-component `Λ = 7` crossing
vector `crossing3dVec7`. -/
structure Unitary3DBlockData7 (a Δ : ℝ) (ℓ : ℕ) where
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
  /-- Summability of the 0th through 7th radial-derivative series at `x = 0`. -/
  hsumm : ∀ r : Fin 8, Summable (fun k : ℕ => c k * iteratedDeriv r (radialPow (Δ + 2 * (k : ℝ))) 0)

/-- The 10-component `Λ = 7` 3D crossing vector of a unitary 3D conformal block. -/
def Unitary3DBlockData7.crossingVec {a Δ : ℝ} {ℓ : ℕ}
    (B : Unitary3DBlockData7 a Δ ℓ) : Fin 10 → ℝ :=
  crossing3dVec7 a (casimir3d Δ ℓ)
    (fun r => ∑' k : ℕ, B.c k * iteratedDeriv r (radialPow (Δ + 2 * (k : ℝ))) 0)

/-- Componentwise radial-series expansion of `B.crossingVec`. -/
theorem Unitary3DBlockData7.crossingVec_eq_tsum {a Δ : ℝ} {ℓ : ℕ}
    (B : Unitary3DBlockData7 a Δ ℓ) (j : Fin 10) :
    Summable (fun k : ℕ =>
      B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
        radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j) ∧
    B.crossingVec j =
      ∑' k : ℕ, B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
        radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j := by
  let F : ℕ → Fin 8 → ℝ :=
    fun k r => B.c k * iteratedDeriv r (radialPow (Δ + 2 * (k : ℝ))) 0
  let w : Fin 8 → ℝ := fun r => crossing3dVec7 a (casimir3d Δ ℓ) (Pi.single r 1) j
  have hterm : ∀ k : ℕ,
      B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
        radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j =
      ∑ r : Fin 8, w r * F k r := by
    intro k
    have h1 := crossing3dVec7_radialPow_eq a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j
    have h2 := (crossing3dLinearMap7 a (casimir3d Δ ℓ) j).map_smul (B.c k)
      (fun r => iteratedDeriv r (radialPow (Δ + 2 * (k : ℝ))) 0)
    have h3 : B.c k • (fun r : Fin 8 => iteratedDeriv r (radialPow (Δ + 2 * (k : ℝ))) 0) = F k :=
      rfl
    rw [mul_assoc, ← h1]
    have h4 : B.c k * crossing3dVec7 a (casimir3d Δ ℓ)
        (fun r => iteratedDeriv r (radialPow (Δ + 2 * (k : ℝ))) 0) j =
        crossing3dVec7 a (casimir3d Δ ℓ) (F k) j := by
      simpa only [crossing3dLinearMap7, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, h3] using
        h2.symm
    rw [h4, crossing3dVec7_eq_sum_basis]
  have hs_r : ∀ r : Fin 8, Summable (fun k => w r * F k r) := fun r => (B.hsumm r).mul_left (w r)
  have hS : Summable (fun k => ∑ r : Fin 8, w r * F k r) :=
    summable_sum fun r _ => hs_r r
  simp_rw [hterm]
  refine ⟨hS, ?_⟩
  unfold Unitary3DBlockData7.crossingVec
  rw [crossing3dVec7_eq_sum_basis]
  calc ∑ r : Fin 8, w r * ∑' k, F k r
      = ∑ r : Fin 8, ∑' k, w r * F k r := by
        refine Finset.sum_congr rfl fun r _ => (tsum_mul_left).symm
    _ = ∑' k, ∑ r : Fin 8, w r * F k r := (Summable.tsum_finsetSum fun r _ => hs_r r).symm

/-- **Paired-leading + tail nonnegativity criterion for a `Λ = 7` unitary 3D conformal block:**
if `b2_lo ≤ b_2(Δ, ℓ)`, the paired `(k = 0, 1)` term
`Φ(Δ) + b2_lo · ρ(1/2)² · Φ(Δ + 2) ≥ 0`, and every shifted radial term `Φ(Δ + 2 + t) ≥ 0`
for `t ≥ 0`, then `α · B.crossingVec ≥ 0` for the entire infinite radial series. -/
theorem Unitary3DBlockData7.functional_nonneg_of_pair_and_tail {a Δ b2_lo : ℝ} {ℓ : ℕ}
    (B : Unitary3DBlockData7 a Δ ℓ) (α : Fin 10 → ℝ)
    (hb2 : b2_lo ≤ casimir3d_b2 Δ ℓ)
    (hpair : 0 ≤ (∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) Δ j) +
      b2_lo * rhoCoord (1 / 2) ^ 2 *
        (∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 2) j))
    (htail : ∀ t : ℝ, 0 ≤ t →
      0 ≤ ∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 2 + t) j) :
    0 ≤ ∑ j : Fin 10, α j * B.crossingVec j := by
  let f : ℕ → ℝ := fun k =>
    B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
      (∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j)
  have hsumm_j : ∀ j : Fin 10, Summable (fun k : ℕ =>
      α j * (B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
        radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j)) :=
    fun j => (B.crossingVec_eq_tsum j).1.mul_left (α j)
  have hdot_eq : (∑ j : Fin 10, α j * B.crossingVec j) = ∑' k : ℕ, f k := by
    calc (∑ j : Fin 10, α j * B.crossingVec j)
        = ∑ j : Fin 10, ∑' k : ℕ, α j * (B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
            radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(B.crossingVec_eq_tsum j).2, tsum_mul_left]
      _ = ∑' k : ℕ, ∑ j : Fin 10, α j * (B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
            radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j) :=
          (Summable.tsum_finsetSum fun j _ => hsumm_j j).symm
      _ = ∑' k : ℕ, f k := by
          congr 1; ext k; simp only [f, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_; ring
  have hsumm_f : Summable f := by
    have hsum := summable_sum (s := (Finset.univ : Finset (Fin 10))) fun j _ => hsumm_j j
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
    have hphi2_nn : 0 ≤ ∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 2) j := by
      simpa using htail 0 le_rfl
    have hterm1 : 0 ≤ B.c 0 * radialPow Δ 0 *
        ((∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) Δ j) +
          b2_lo * rhoCoord (1 / 2) ^ 2 *
            (∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 2) j)) :=
      mul_nonneg (mul_nonneg B.hc0_pos.le hr0_pos.le) hpair
    have hterm2 : 0 ≤ (casimir3d_b2 Δ ℓ - b2_lo) * B.c 0 *
        (radialPow Δ 0 * rhoCoord (1 / 2) ^ 2) *
        (∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 2) j) := by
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
    have hphik : 0 ≤ ∑ j : Fin 10, α j *
        radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 2 * ((k + 2 : ℕ) : ℝ)) j := by
      have hrew : Δ + 2 * ((k + 2 : ℕ) : ℝ) = Δ + 2 + (2 * (k : ℝ) + 2) := by push_cast; ring
      rw [hrew]
      exact htail (2 * (k : ℝ) + 2) (by positivity)
    exact mul_nonneg (mul_nonneg hck hrk) hphik
  linarith

/-- A unitary 3D `SO(4, 1)` crossing-equation solution at derivative order `Λ = 7` for an
identical-scalar four-point function `⟨σ σ σ σ⟩` with external dimension `a = Δ_σ`, across all
even spins `ℓ = 0, 2, 4, ...` and arbitrary positive OPE-squared weights `p_i ≥ 0`. -/
structure Unitary3DCrossingSolution7 (a : ℝ) where
  /-- Index type of non-identity primary operators in the `σ × σ` OPE. -/
  ι : Type*
  /-- Scaling dimensions `Δ_i` of the non-identity primaries. -/
  dim : ι → ℝ
  /-- Even spins `ℓ_i ∈ {0, 2, 4, ...}` of the non-identity primaries. -/
  spin : ι → ℕ
  /-- Squared OPE coefficients `λ_{σσ O_i}² ≥ 0`. -/
  weight : ι → ℝ
  /-- Unitarity (reflection positivity) of squared OPE coefficients. -/
  hweight_nonneg : ∀ i, 0 ≤ weight i
  /-- Exact unitary 3D conformal block data at order `Λ = 7` for each primary `i`. -/
  block : ∀ i, Unitary3DBlockData7 a (dim i) (spin i)
  /-- Summability of the weighted `Λ = 7` crossing sum for each of the 10 components. -/
  hsumm : ∀ j : Fin 10, Summable (fun i => weight i * (block i).crossingVec j)
  /-- Exact 10-component `Λ = 7` 3D crossing equation:
  `identity3dCrossingVec7 a + ∑' i, weight i * (block i).crossingVec = 0`. -/
  hcrossing : ∀ j : Fin 10,
    identity3dCrossingVec7 a j + ∑' i, weight i * (block i).crossingVec j = 0

/-- **Generic `Λ = 7` 3D bootstrap exclusion principle:**
if a 10-component dual functional `α` is strictly positive on the identity block, nonnegative on
all unitary spinning blocks (`ℓ ≥ 2` even, `Δ ≥ ℓ + 1`), and nonnegative on all scalar blocks
above `Δ_gap`, then every `S : Unitary3DCrossingSolution7 a` must contain a scalar primary
with `Δ < Δ_gap`. -/
theorem Unitary3DCrossingSolution7.exists_scalar_lt {a Δ_gap : ℝ}
    (S : Unitary3DCrossingSolution7 a) (α : Fin 10 → ℝ)
    (hid : 0 < ∑ j : Fin 10, α j * identity3dCrossingVec7 a j)
    (hscalar : ∀ (Δ : ℝ) (B : Unitary3DBlockData7 a Δ 0), Δ_gap ≤ Δ →
      0 ≤ ∑ j : Fin 10, α j * B.crossingVec j)
    (hspin : ∀ (Δ : ℝ) (ℓ : ℕ) (B : Unitary3DBlockData7 a Δ ℓ), 2 ≤ ℓ → Even ℓ →
      (ℓ : ℝ) + 1 ≤ Δ → 0 ≤ ∑ j : Fin 10, α j * B.crossingVec j) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < Δ_gap := by
  by_contra hnone
  push Not at hnone
  have hblock_nn : ∀ i : S.ι, 0 ≤ ∑ j : Fin 10, α j * (S.block i).crossingVec j := by
    intro i
    suffices ∀ (ℓ : ℕ) (B : Unitary3DBlockData7 a (S.dim i) ℓ),
        (ℓ = 0 → Δ_gap ≤ S.dim i) → 0 ≤ ∑ j : Fin 10, α j * B.crossingVec j from
      this (S.spin i) (S.block i) (hnone i)
    intro ℓ B hni
    rcases B.hunit with ⟨rfl, _⟩ | ⟨hl2, hev, hΔ⟩
    · exact hscalar (S.dim i) B (hni rfl)
    · exact hspin (S.dim i) ℓ B hl2 hev hΔ
  have hterm_nn : ∀ i : S.ι,
      0 ≤ S.weight i * ∑ j : Fin 10, α j * (S.block i).crossingVec j :=
    fun i => mul_nonneg (S.hweight_nonneg i) (hblock_nn i)
  have hsum_zero :
      (∑ j : Fin 10, α j * identity3dCrossingVec7 a j) +
      ∑' i : S.ι, S.weight i * (∑ j : Fin 10, α j * (S.block i).crossingVec j) = 0 := by
    have h1 : ∀ j : Fin 10, α j * identity3dCrossingVec7 a j +
        ∑' i : S.ι, α j * (S.weight i * (S.block i).crossingVec j) = 0 := by
      intro j
      rw [tsum_mul_left, ← mul_add, S.hcrossing j, mul_zero]
    have h2 : ∑ j : Fin 10, (α j * identity3dCrossingVec7 a j +
        ∑' i : S.ι, α j * (S.weight i * (S.block i).crossingVec j)) = 0 := by
      simp [h1]
    rw [Finset.sum_add_distrib] at h2
    have hswap : (∑ j : Fin 10, ∑' i : S.ι, α j * (S.weight i * (S.block i).crossingVec j)) =
        ∑' i : S.ι, S.weight i * (∑ j : Fin 10, α j * (S.block i).crossingVec j) := by
      rw [← Summable.tsum_finsetSum (fun j _ => (S.hsumm j).mul_left (α j))]
      congr 1; ext i; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hswap] at h2
    exact h2
  have htsum_nn : 0 ≤ ∑' i : S.ι, S.weight i * (∑ j : Fin 10, α j * (S.block i).crossingVec j) :=
    tsum_nonneg hterm_nn
  linarith

end Unitary3DBlock7


/-! ## D. Exact `Λ = 7` Rational Dual Certificate for 3D Ising (`Δ_ε < 38 / 25`, `ν < 25 / 37`) -/

section Ising3DLambda7Certificate

/-- Benchmark 3D Ising external scalar scaling dimension `Δ_σ = 51815 / 100000`. -/
def ising3dDeltaSigma : ℝ := (51815 : ℝ) / 100000

/-- Sharp scalar lower bound `b_2(Δ, 0) ≥ 21 / 20` for every scalar `Δ ≥ 3 / 2`. -/
theorem casimir3d_b2_scalar_ge_21_div_20 {Δ : ℝ} (hΔ : (3 : ℝ) / 2 ≤ Δ) :
    (21 : ℝ) / 20 ≤ casimir3d_b2 Δ 0 := by
  rw [casimir3d_b2_scalar_exact (by linarith)]
  have hden : 0 < (Δ + 1) * (2 * Δ - 1) := by nlinarith
  rw [show (21 : ℝ) / 20 = 1 + 1 / 20 by norm_num]
  have hq : (1 : ℝ) / 20 ≤ (Δ - 1) ^ 2 / ((Δ + 1) * (2 * Δ - 1)) := by
    rw [div_le_div_iff₀ (by norm_num) hden]
    set s : ℝ := Δ - 3 / 2 with hs_def
    have hs : 0 ≤ s := by linarith
    have hΔs : Δ = 3 / 2 + s := by linarith
    rw [hΔs]
    nlinarith [sq_nonneg s]
  linarith

/-- Certified 3-significant-digit rational 10-component `Λ = 7` dual functional for 3D Ising
at `Δ_σ = 51815 / 100000`. -/
def ising3dDualAlpha7 : Fin 10 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => (297 : ℝ) / 500
  | ⟨2, _⟩ => (-781 : ℝ) / 10000
  | ⟨3, _⟩ => (991 : ℝ) / 100000
  | ⟨4, _⟩ => (-249 : ℝ) / 500
  | ⟨5, _⟩ => (37 : ℝ) / 1250
  | ⟨6, _⟩ => (-21 : ℝ) / 12500
  | ⟨7, _⟩ => (-433 : ℝ) / 10000
  | ⟨8, _⟩ => (119 : ℝ) / 100000
  | ⟨9, _⟩ => (-229 : ℝ) / 100000

private def g2Rad_0 (C2 p : ℝ) : ℝ :=
  (7 : ℝ) / 2 * Real.sqrt 2 * p
   - (2 : ℝ) * p ^ 2
   + (2 : ℝ) * C2

private def g2Rad_1 (C2 p : ℝ) : ℝ :=
  (-1 : ℝ) / 2 * Real.sqrt 2 * p
   + (18 : ℝ) * p ^ 2
   - (4 : ℝ) * Real.sqrt 2 * p ^ 3
   - (4 : ℝ) * C2
   + (4 : ℝ) * Real.sqrt 2 * C2 * p

private def g2Rad_2 (C2 p : ℝ) : ℝ :=
  (93 : ℝ) / 2 * Real.sqrt 2 * p
   - (50 : ℝ) * p ^ 2
   + (48 : ℝ) * Real.sqrt 2 * p ^ 3
   - (16 : ℝ) * p ^ 4
   + (32 : ℝ) * C2
   - (20 : ℝ) * Real.sqrt 2 * C2 * p
   + (16 : ℝ) * C2 * p ^ 2

private def g2Rad_3 (C2 p : ℝ) : ℝ :=
  (-87 : ℝ) / 2 * Real.sqrt 2 * p
   + (854 : ℝ) * p ^ 2
   - (340 : ℝ) * Real.sqrt 2 * p ^ 3
   + (256 : ℝ) * p ^ 4
   - (32 : ℝ) * Real.sqrt 2 * p ^ 5
   - (192 : ℝ) * C2
   + (244 : ℝ) * Real.sqrt 2 * C2 * p
   - (144 : ℝ) * C2 * p ^ 2
   + (32 : ℝ) * Real.sqrt 2 * C2 * p ^ 3

private def g2Rad_4 (C2 p : ℝ) : ℝ :=
  (6063 : ℝ) / 2 * Real.sqrt 2 * p
   - (4550 : ℝ) * p ^ 2
   + (5400 : ℝ) * Real.sqrt 2 * p ^ 3
   - (3152 : ℝ) * p ^ 4
   + (672 : ℝ) * Real.sqrt 2 * p ^ 5
   - (128 : ℝ) * p ^ 6
   + (2304 : ℝ) * C2
   - (2252 : ℝ) * Real.sqrt 2 * C2 * p
   + (2416 : ℝ) * C2 * p ^ 2
   - (448 : ℝ) * Real.sqrt 2 * C2 * p ^ 3
   + (128 : ℝ) * C2 * p ^ 4

private def g2Rad_5 (C2 p : ℝ) : ℝ :=
  (-13185 : ℝ) / 2 * Real.sqrt 2 * p
   + (103194 : ℝ) * p ^ 2
   - (54724 : ℝ) * Real.sqrt 2 * p ^ 3
   + (56160 : ℝ) * p ^ 4
   - (12160 : ℝ) * Real.sqrt 2 * p ^ 5
   + (3456 : ℝ) * p ^ 6
   - (256 : ℝ) * Real.sqrt 2 * p ^ 7
   - (23040 : ℝ) * C2
   + (33724 : ℝ) * Real.sqrt 2 * C2 * p
   - (31280 : ℝ) * C2 * p ^ 2
   + (9760 : ℝ) * Real.sqrt 2 * C2 * p ^ 3
   - (2560 : ℝ) * C2 * p ^ 4
   + (256 : ℝ) * Real.sqrt 2 * C2 * p ^ 5

private lemma casimir3d_G2_radial (C2 p : ℝ) :
    casimir3d_G2_0 C2 (fun r => radialPowDerivCoeff r p) = g2Rad_0 C2 p ∧
    casimir3d_G2_1 C2 (fun r => radialPowDerivCoeff r p) = g2Rad_1 C2 p ∧
    casimir3d_G2_2 C2 (fun r => radialPowDerivCoeff r p) = g2Rad_2 C2 p ∧
    casimir3d_G2_3 C2 (fun r => radialPowDerivCoeff r p) = g2Rad_3 C2 p ∧
    casimir3d_G2_4 C2 (fun r => radialPowDerivCoeff r p) = g2Rad_4 C2 p ∧
    casimir3d_G2_5 C2 (fun r => radialPowDerivCoeff r p) = g2Rad_5 C2 p := by
  have h0 : casimir3d_G2_0 C2 (fun r => radialPowDerivCoeff r p) = g2Rad_0 C2 p := by
    unfold casimir3d_G2_0 radialPowDerivCoeff g2Rad_0; ring
  have h1 : casimir3d_G2_1 C2 (fun r => radialPowDerivCoeff r p) = g2Rad_1 C2 p := by
    unfold casimir3d_G2_1; rw [h0]; unfold radialPowDerivCoeff g2Rad_0 g2Rad_1; ring
  have h2 : casimir3d_G2_2 C2 (fun r => radialPowDerivCoeff r p) = g2Rad_2 C2 p := by
    unfold casimir3d_G2_2; rw [h0, h1]; unfold radialPowDerivCoeff g2Rad_0 g2Rad_1 g2Rad_2; ring
  have h3 : casimir3d_G2_3 C2 (fun r => radialPowDerivCoeff r p) = g2Rad_3 C2 p := by
    unfold casimir3d_G2_3; rw [h0, h1, h2]
    unfold radialPowDerivCoeff g2Rad_0 g2Rad_1 g2Rad_2 g2Rad_3; ring
  have h4 : casimir3d_G2_4 C2 (fun r => radialPowDerivCoeff r p) = g2Rad_4 C2 p := by
    unfold casimir3d_G2_4; rw [h1, h2, h3]
    unfold radialPowDerivCoeff g2Rad_1 g2Rad_2 g2Rad_3 g2Rad_4; ring
  have h5 : casimir3d_G2_5 C2 (fun r => radialPowDerivCoeff r p) = g2Rad_5 C2 p := by
    unfold casimir3d_G2_5; rw [h2, h3, h4]
    unfold radialPowDerivCoeff g2Rad_2 g2Rad_3 g2Rad_4 g2Rad_5; ring
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private def g4Rad_0 (C2 p : ℝ) : ℝ :=
  (261 : ℝ) / 32 * Real.sqrt 2 * p
   - (25 : ℝ) / 8 * p ^ 2
   - (5 : ℝ) / 2 * Real.sqrt 2 * p ^ 3
   + (1 : ℝ) * p ^ 4
   + (9 : ℝ) / 2 * C2
   + (5 : ℝ) / 2 * Real.sqrt 2 * C2 * p
   - (2 : ℝ) * C2 * p ^ 2
   + (1 : ℝ) * C2 ^ 2

private def g4Rad_1 (C2 p : ℝ) : ℝ :=
  (-255 : ℝ) / 32 * Real.sqrt 2 * p
   + (643 : ℝ) / 8 * p ^ 2
   - (31 : ℝ) / 4 * Real.sqrt 2 * p ^ 3
   - (14 : ℝ) * p ^ 4
   + (2 : ℝ) * Real.sqrt 2 * p ^ 5
   - (19 : ℝ) * C2
   + (21 : ℝ) / 2 * Real.sqrt 2 * C2 * p
   + (18 : ℝ) * C2 * p ^ 2
   - (4 : ℝ) * Real.sqrt 2 * C2 * p ^ 3
   - (4 : ℝ) * C2 ^ 2
   + (2 : ℝ) * Real.sqrt 2 * C2 ^ 2 * p

private def g4Rad_2 (C2 p : ℝ) : ℝ :=
  (13895 : ℝ) / 32 * Real.sqrt 2 * p
   - (3547 : ℝ) / 8 * p ^ 2
   + (229 : ℝ) * Real.sqrt 2 * p ^ 3
   + (13 : ℝ) * p ^ 4
   - (38 : ℝ) * Real.sqrt 2 * p ^ 5
   + (8 : ℝ) * p ^ 6
   + (268 : ℝ) * C2
   - (103 : ℝ) / 2 * Real.sqrt 2 * C2 * p
   - (42 : ℝ) * C2 * p ^ 2
   + (56 : ℝ) * Real.sqrt 2 * C2 * p ^ 3
   - (16 : ℝ) * C2 * p ^ 4
   + (40 : ℝ) * C2 ^ 2
   - (18 : ℝ) * Real.sqrt 2 * C2 ^ 2 * p
   + (8 : ℝ) * C2 ^ 2 * p ^ 2

private def g4Rad_3 (C2 p : ℝ) : ℝ :=
  (-38457 : ℝ) / 32 * Real.sqrt 2 * p
   + (84837 : ℝ) / 8 * p ^ 2
   - (12127 : ℝ) / 4 * Real.sqrt 2 * p ^ 3
   + (644 : ℝ) * p ^ 4
   + (252 : ℝ) * Real.sqrt 2 * p ^ 5
   - (200 : ℝ) * p ^ 6
   + (16 : ℝ) * Real.sqrt 2 * p ^ 7
   - (2328 : ℝ) * C2
   + (4035 : ℝ) / 2 * Real.sqrt 2 * C2 * p
   + (658 : ℝ) * C2 * p ^ 2
   - (508 : ℝ) * Real.sqrt 2 * C2 * p ^ 3
   + (320 : ℝ) * C2 * p ^ 4
   - (32 : ℝ) * Real.sqrt 2 * C2 * p ^ 5
   - (384 : ℝ) * C2 ^ 2
   + (278 : ℝ) * Real.sqrt 2 * C2 ^ 2 * p
   - (120 : ℝ) * C2 ^ 2 * p ^ 2
   + (16 : ℝ) * Real.sqrt 2 * C2 ^ 2 * p ^ 3

private lemma casimir3d_G4_radial (C2 p : ℝ) :
    casimir3d_G4_0 C2 (fun r => radialPowDerivCoeff r p) = g4Rad_0 C2 p ∧
    casimir3d_G4_1 C2 (fun r => radialPowDerivCoeff r p) = g4Rad_1 C2 p ∧
    casimir3d_G4_2 C2 (fun r => radialPowDerivCoeff r p) = g4Rad_2 C2 p ∧
    casimir3d_G4_3 C2 (fun r => radialPowDerivCoeff r p) = g4Rad_3 C2 p := by
  obtain ⟨g20, g21, g22, g23, g24, g25⟩ := casimir3d_G2_radial C2 p
  have h0 : casimir3d_G4_0 C2 (fun r => radialPowDerivCoeff r p) = g4Rad_0 C2 p := by
    unfold casimir3d_G4_0; rw [g20, g21, g22]
    unfold radialPowDerivCoeff g2Rad_0 g2Rad_1 g2Rad_2 g4Rad_0; ring
  have h1 : casimir3d_G4_1 C2 (fun r => radialPowDerivCoeff r p) = g4Rad_1 C2 p := by
    unfold casimir3d_G4_1; rw [h0, g20, g21, g22, g23]
    unfold radialPowDerivCoeff g2Rad_0 g2Rad_1 g2Rad_2 g2Rad_3 g4Rad_0 g4Rad_1; ring
  have h2 : casimir3d_G4_2 C2 (fun r => radialPowDerivCoeff r p) = g4Rad_2 C2 p := by
    unfold casimir3d_G4_2; rw [h0, h1, g21, g22, g23, g24]
    unfold radialPowDerivCoeff g2Rad_1 g2Rad_2 g2Rad_3 g2Rad_4 g4Rad_0 g4Rad_1 g4Rad_2; ring
  have h3 : casimir3d_G4_3 C2 (fun r => radialPowDerivCoeff r p) = g4Rad_3 C2 p := by
    unfold casimir3d_G4_3; rw [h0, h1, h2, g22, g23, g24, g25]
    unfold radialPowDerivCoeff g2Rad_2 g2Rad_3 g2Rad_4 g2Rad_5 g4Rad_0 g4Rad_1 g4Rad_2 g4Rad_3
    ring
  exact ⟨h0, h1, h2, h3⟩

private def g6Rad_0 (C2 p : ℝ) : ℝ :=
  (9125 : ℝ) / 384 * Real.sqrt 2 * p
   - (641 : ℝ) / 96 * p ^ 2
   - (293 : ℝ) / 24 * Real.sqrt 2 * p ^ 3
   + (191 : ℝ) / 36 * p ^ 4
   + (1 : ℝ) / 2 * Real.sqrt 2 * p ^ 5
   - (2 : ℝ) / 9 * p ^ 6
   + (233 : ℝ) / 18 * C2
   + (183 : ℝ) / 16 * Real.sqrt 2 * C2 * p
   - (355 : ℝ) / 36 * C2 * p ^ 2
   - (1 : ℝ) * Real.sqrt 2 * C2 * p ^ 3
   + (2 : ℝ) / 3 * C2 * p ^ 4
   + (41 : ℝ) / 9 * C2 ^ 2
   + (1 : ℝ) / 2 * Real.sqrt 2 * C2 ^ 2 * p
   - (2 : ℝ) / 3 * C2 ^ 2 * p ^ 2
   + (2 : ℝ) / 9 * C2 ^ 3

private def g6Rad_1 (C2 p : ℝ) : ℝ :=
  (-16075 : ℝ) / 384 * Real.sqrt 2 * p
   + (30863 : ℝ) / 96 * p ^ 2
   + (107 : ℝ) / 16 * Real.sqrt 2 * p ^ 3
   - (637 : ℝ) / 6 * p ^ 4
   + (118 : ℝ) / 9 * Real.sqrt 2 * p ^ 5
   + (10 : ℝ) / 3 * p ^ 6
   - (4 : ℝ) / 9 * Real.sqrt 2 * p ^ 7
   - (81 : ℝ) * C2
   + (2549 : ℝ) / 144 * Real.sqrt 2 * C2 * p
   + (1589 : ℝ) / 12 * C2 * p ^ 2
   - (445 : ℝ) / 18 * Real.sqrt 2 * C2 * p ^ 3
   - (8 : ℝ) * C2 * p ^ 4
   + (4 : ℝ) / 3 * Real.sqrt 2 * C2 * p ^ 5
   - (88 : ℝ) / 3 * C2 ^ 2
   + (209 : ℝ) / 18 * Real.sqrt 2 * C2 ^ 2 * p
   + (6 : ℝ) * C2 ^ 2 * p ^ 2
   - (4 : ℝ) / 3 * Real.sqrt 2 * C2 ^ 2 * p ^ 3
   - (4 : ℝ) / 3 * C2 ^ 3
   + (4 : ℝ) / 9 * Real.sqrt 2 * C2 ^ 3 * p

private lemma casimir3d_G6_radial (C2 p : ℝ) :
    casimir3d_G6_0 C2 (fun r => radialPowDerivCoeff r p) = g6Rad_0 C2 p ∧
    casimir3d_G6_1 C2 (fun r => radialPowDerivCoeff r p) = g6Rad_1 C2 p := by
  obtain ⟨_, g21, g22, g23, _, _⟩ := casimir3d_G2_radial C2 p
  obtain ⟨g40, g41, g42, g43⟩ := casimir3d_G4_radial C2 p
  have h0 : casimir3d_G6_0 C2 (fun r => radialPowDerivCoeff r p) = g6Rad_0 C2 p := by
    unfold casimir3d_G6_0; rw [g21, g22, g40, g41, g42]
    unfold g2Rad_1 g2Rad_2 g4Rad_0 g4Rad_1 g4Rad_2 g6Rad_0; ring
  have h1 : casimir3d_G6_1 C2 (fun r => radialPowDerivCoeff r p) = g6Rad_1 C2 p := by
    unfold casimir3d_G6_1; rw [h0, g22, g23, g40, g41, g42, g43]
    unfold g2Rad_2 g2Rad_3 g4Rad_0 g4Rad_1 g4Rad_2 g4Rad_3 g6Rad_0 g6Rad_1; ring
  exact ⟨h0, h1⟩

private def basis7A_0 (_C2 _p : ℝ) : ℝ :=
  (-10363 : ℝ) / 5000
private def basis7B_0 (_C2 p : ℝ) : ℝ :=
  (2 : ℝ) * p

private def basis7A_1 (_C2 p : ℝ) : ℝ :=
  (12084055951 : ℝ) / 250000000000
   - (15363 : ℝ) / 1250 * p ^ 2
private def basis7B_1 (_C2 p : ℝ) : ℝ :=
  (341730307 : ℝ) / 75000000 * p
   + (8 : ℝ) / 3 * p ^ 3

private def basis7A_2 (_C2 p : ℝ) : ℝ :=
  (7032700259057957319 : ℝ) / 125000000000000000000
   - (6598336867147 : ℝ) / 187500000000 * p ^ 2
   - (20363 : ℝ) / 1875 * p ^ 4
private def basis7B_2 (_C2 p : ℝ) : ℝ :=
  (25588702097199787 : ℝ) / 2500000000000000 * p
   + (371706769 : ℝ) / 18750000 * p ^ 3
   + (16 : ℝ) / 15 * p ^ 5

private def basis7A_3 (_C2 p : ℝ) : ℝ :=
  (658884232977758427636487491 : ℝ) / 6250000000000000000000000000
   - (31450695200622805459129 : ℝ) / 281250000000000000000 * p ^ 2
   - (18662375902147 : ℝ) / 281250000000 * p ^ 4
   - (101452 : ℝ) / 28125 * p ^ 6
private def basis7B_3 (_C2 p : ℝ) : ℝ :=
  (373376334025237446636277421 : ℝ) / 13125000000000000000000000 * p
   + (467418574259539361 : ℝ) / 5625000000000000 * p ^ 3
   + (2038510307 : ℝ) / 140625000 * p ^ 5
   + (64 : ℝ) / 315 * p ^ 7

private def basis7A_4 (C2 p : ℝ) : ℝ :=
  (-99868231 : ℝ) / 25000000
   + (55363 : ℝ) / 2500 * p ^ 2
   - (20363 : ℝ) / 2500 * C2
private def basis7B_4 (C2 p : ℝ) : ℝ :=
  (-118993 : ℝ) / 10000 * p
   - (4 : ℝ) * p ^ 3
   + (4 : ℝ) * C2 * p

private def basis7A_5 (C2 p : ℝ) : ℝ :=
  (-19373829914760213 : ℝ) / 1250000000000000
   + (70394017787147 : ℝ) / 375000000000 * p ^ 2
   + (111089 : ℝ) / 1875 * p ^ 4
   - (8170733634049 : ℝ) / 125000000000 * C2
   - (25363 : ℝ) / 625 * C2 * p ^ 2
private def basis7B_5 (C2 p : ℝ) : ℝ :=
  (-107754941925793 : ℝ) / 1500000000000 * p
   - (1402961769 : ℝ) / 12500000 * p ^ 3
   - (16 : ℝ) / 3 * p ^ 5
   + (2313510307 : ℝ) / 37500000 * C2 * p
   + (16 : ℝ) / 3 * C2 * p ^ 3

private def basis7A_6 (C2 p : ℝ) : ℝ :=
  (-38117269676399247879796797 : ℝ) / 625000000000000000000000
   + (228665711043505554553043 : ℝ) / 187500000000000000000 * p ^ 2
   + (69696194542147 : ℝ) / 93750000000 * p ^ 4
   + (74726 : ℝ) / 1875 * p ^ 6
   - (24542566566272431392681 : ℝ) / 62500000000000000000 * C2
   - (14710229979049 : ℝ) / 31250000000 * C2 * p ^ 2
   - (20242 : ℝ) / 625 * C2 * p ^ 4
private def basis7B_6 (C2 p : ℝ) : ℝ :=
  (-286739851394784672882161 : ℝ) / 750000000000000000000 * p
   - (3577839451413649361 : ℝ) / 3750000000000000 * p ^ 3
   - (1518545269 : ℝ) / 9375000 * p ^ 5
   - (32 : ℝ) / 15 * p ^ 7
   + (597847931959159787 : ℝ) / 1250000000000000 * C2 * p
   + (1128966769 : ℝ) / 9375000 * C2 * p ^ 3
   + (32 : ℝ) / 15 * C2 * p ^ 5

private def basis7A_7 (C2 p : ℝ) : ℝ :=
  (-2959794762147 : ℝ) / 250000000000
   + (1438363337 : ℝ) / 25000000 * p ^ 2
   - (80363 : ℝ) / 5000 * p ^ 4
   - (350321981 : ℝ) / 12500000 * C2
   + (55363 : ℝ) / 2500 * C2 * p ^ 2
   - (30363 : ℝ) / 5000 * C2 ^ 2
private def basis7B_7 (C2 p : ℝ) : ℝ :=
  (-4181337533 : ℝ) / 100000000 * p
   + (57219 : ℝ) / 10000 * p ^ 3
   + (2 : ℝ) * p ^ 5
   - (29719 : ℝ) / 10000 * C2 * p
   - (4 : ℝ) * C2 * p ^ 3
   + (2 : ℝ) * C2 ^ 2 * p

private def basis7A_8 (C2 p : ℝ) : ℝ :=
  (-1941094346203556952681 : ℝ) / 12500000000000000000
   + (7080382287735473153 : ℝ) / 3750000000000000 * p ^ 2
   + (9095843705951 : ℝ) / 250000000000 * p ^ 4
   - (156089 : ℝ) / 3750 * p ^ 6
   - (415095722301341463 : ℝ) / 625000000000000 * C2
   + (64587523927147 : ℝ) / 375000000000 * C2 * p ^ 2
   + (131089 : ℝ) / 1875 * C2 * p ^ 4
   - (26426151324049 : ℝ) / 250000000000 * C2 ^ 2
   - (35363 : ℝ) / 1250 * C2 ^ 2 * p ^ 2
private def basis7B_8 (C2 p : ℝ) : ℝ :=
  (-12980008579632950989 : ℝ) / 15000000000000000 * p
   - (1043524434400237 : ℝ) / 1500000000000 * p ^ 3
   + (6943780307 : ℝ) / 75000000 * p ^ 5
   + (8 : ℝ) / 3 * p ^ 7
   + (472221032822737 : ℝ) / 1500000000000 * C2 * p
   - (5777035307 : ℝ) / 37500000 * C2 * p ^ 3
   - (16 : ℝ) / 3 * C2 * p ^ 5
   + (4885290307 : ℝ) / 75000000 * C2 ^ 2 * p
   + (8 : ℝ) / 3 * C2 ^ 2 * p ^ 3

private def basis7A_9 (C2 p : ℝ) : ℝ :=
  (-48971777536230213 : ℝ) / 1250000000000000
   + (5279768908193 : ℝ) / 31250000000 * p ^ 2
   - (20731790329 : ℝ) / 225000000 * p ^ 4
   + (85363 : ℝ) / 22500 * p ^ 6
   - (114878741346823 : ℝ) / 1125000000000 * C2
   + (434311397 : ℝ) / 3515625 * C2 * p ^ 2
   - (70363 : ℝ) / 7500 * C2 * p ^ 4
   - (7757889079 : ℝ) / 225000000 * C2 ^ 2
   + (55363 : ℝ) / 7500 * C2 ^ 2 * p ^ 2
   - (40363 : ℝ) / 22500 * C2 ^ 3
private def basis7B_9 (C2 p : ℝ) : ℝ :=
  (-4665312769561 : ℝ) / 30000000000 * p
   + (9904413487 : ℝ) / 150000000 * p ^ 3
   + (142733 : ℝ) / 18000 * p ^ 5
   - (4 : ℝ) / 9 * p ^ 7
   - (5146037459 : ℝ) / 112500000 * C2 * p
   - (129233 : ℝ) / 9000 * C2 * p ^ 3
   + (4 : ℝ) / 3 * C2 * p ^ 5
   + (115733 : ℝ) / 18000 * C2 ^ 2 * p
   - (4 : ℝ) / 3 * C2 ^ 2 * p ^ 3
   + (4 : ℝ) / 9 * C2 ^ 3 * p

private lemma radialBasisVec3D7_eq_0 (C2 p : ℝ) :
    radialBasisVec3D7 ising3dDeltaSigma C2 p 0 =
      basis7A_0 C2 p + basis7B_0 C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, ising3dDeltaSigma, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial]
  simp only [radialPowDerivCoeff,
    basis7A_0,
    basis7B_0]
  ring

private lemma radialBasisVec3D7_eq_1 (C2 p : ℝ) :
    radialBasisVec3D7 ising3dDeltaSigma C2 p 1 =
      basis7A_1 C2 p + basis7B_1 C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, ising3dDeltaSigma, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial]
  simp only [radialPowDerivCoeff,
    basis7A_1,
    basis7B_1]
  ring

private lemma radialBasisVec3D7_eq_2 (C2 p : ℝ) :
    radialBasisVec3D7 ising3dDeltaSigma C2 p 2 =
      basis7A_2 C2 p + basis7B_2 C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, ising3dDeltaSigma, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial]
  simp only [radialPowDerivCoeff,
    basis7A_2,
    basis7B_2]
  ring

private lemma radialBasisVec3D7_eq_3 (C2 p : ℝ) :
    radialBasisVec3D7 ising3dDeltaSigma C2 p 3 =
      basis7A_3 C2 p + basis7B_3 C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, ising3dDeltaSigma, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial]
  simp only [radialPowDerivCoeff,
    basis7A_3,
    basis7B_3]
  ring

private lemma radialBasisVec3D7_eq_4 (C2 p : ℝ) :
    radialBasisVec3D7 ising3dDeltaSigma C2 p 4 =
      basis7A_4 C2 p + basis7B_4 C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, _, _, _, _⟩ := casimir3d_G2_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, ising3dDeltaSigma, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2]
  rw [g20, g21]
  unfold radialPowDerivCoeff basis7A_4 basis7B_4 g2Rad_0 g2Rad_1
  ring

private lemma radialBasisVec3D7_eq_5 (C2 p : ℝ) :
    radialBasisVec3D7 ising3dDeltaSigma C2 p 5 =
      basis7A_5 C2 p + basis7B_5 C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, g22, g23, _, _⟩ := casimir3d_G2_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, ising3dDeltaSigma, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2]
  rw [g20, g21, g22, g23]
  unfold radialPowDerivCoeff basis7A_5 basis7B_5 g2Rad_0 g2Rad_1 g2Rad_2 g2Rad_3
  ring

private lemma radialBasisVec3D7_eq_6 (C2 p : ℝ) :
    radialBasisVec3D7 ising3dDeltaSigma C2 p 6 =
      basis7A_6 C2 p + basis7B_6 C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, g22, g23, g24, g25⟩ := casimir3d_G2_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, ising3dDeltaSigma, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2]
  rw [g20, g21, g22, g23, g24, g25]
  unfold radialPowDerivCoeff basis7A_6 basis7B_6 g2Rad_0 g2Rad_1 g2Rad_2 g2Rad_3 g2Rad_4 g2Rad_5
  ring

private lemma radialBasisVec3D7_eq_7 (C2 p : ℝ) :
    radialBasisVec3D7 ising3dDeltaSigma C2 p 7 =
      basis7A_7 C2 p + basis7B_7 C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, _, _, _, _⟩ := casimir3d_G2_radial C2 p
  obtain ⟨g40, g41, _, _⟩ := casimir3d_G4_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, ising3dDeltaSigma, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2, casimir3d_G4]
  rw [g20, g21, g40, g41]
  unfold radialPowDerivCoeff basis7A_7 basis7B_7 g2Rad_0 g2Rad_1 g4Rad_0 g4Rad_1
  ring

private lemma radialBasisVec3D7_eq_8 (C2 p : ℝ) :
    radialBasisVec3D7 ising3dDeltaSigma C2 p 8 =
      basis7A_8 C2 p + basis7B_8 C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, g22, g23, _, _⟩ := casimir3d_G2_radial C2 p
  obtain ⟨g40, g41, g42, g43⟩ := casimir3d_G4_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, ising3dDeltaSigma, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2, casimir3d_G4]
  rw [g20, g21, g22, g23, g40, g41, g42, g43]
  unfold radialPowDerivCoeff basis7A_8 basis7B_8 g2Rad_0 g2Rad_1 g2Rad_2 g2Rad_3
    g4Rad_0 g4Rad_1 g4Rad_2 g4Rad_3
  ring

private lemma radialBasisVec3D7_eq_9 (C2 p : ℝ) :
    radialBasisVec3D7 ising3dDeltaSigma C2 p 9 =
      basis7A_9 C2 p + basis7B_9 C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, _, _, _, _⟩ := casimir3d_G2_radial C2 p
  obtain ⟨g40, g41, _, _⟩ := casimir3d_G4_radial C2 p
  obtain ⟨g60, g61⟩ := casimir3d_G6_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, ising3dDeltaSigma, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2, casimir3d_G4, casimir3d_G6]
  rw [g20, g21, g40, g41, g60, g61]
  unfold radialPowDerivCoeff basis7A_9 basis7B_9 g2Rad_0 g2Rad_1 g4Rad_0 g4Rad_1 g6Rad_0 g6Rad_1
  ring

/-- Exact `C_2^0` coefficient of `phi7A` at `Δ_σ = 51815 / 100000`. -/
def phi7A_c0 (p : ℝ) : ℝ :=
  (2115668861138115507257378063581 : ℝ) / 625000000000000000000000000000000
   - (15538813223841853202673547 : ℝ) / 1125000000000000000000000 * p ^ 2
   + (370264545416325401 : ℝ) / 225000000000000000 * p ^ 4
   - (603457391 : ℝ) / 3750000000 * p ^ 6

/-- Exact `C_2^1` coefficient of `phi7A` at `Δ_σ = 51815 / 100000`. -/
def phi7A_c1 (p : ℝ) : ℝ :=
  (24174838208282349884804209 : ℝ) / 7031250000000000000000000
   - (162809991716880169 : ℝ) / 112500000000000000 * p ^ 2
   + (39773121 : ℝ) / 250000000 * p ^ 4

/-- Exact `C_2^2` coefficient of `phi7A` at `Δ_σ = 51815 / 100000`. -/
def phi7A_c2 (p : ℝ) : ℝ :=
  (48625463422853521 : ℝ) / 225000000000000000
   - (37927309 : ℝ) / 750000000 * p ^ 2

/-- Exact `C_2^3` coefficient of `phi7A` at `Δ_σ = 51815 / 100000`. -/
def phi7A_c3 (_p : ℝ) : ℝ :=
  (9243127 : ℝ) / 2250000000

/-- Exact `C_2^0` coefficient of `phi7B` at `Δ_σ = 51815 / 100000`. -/
def phi7B_c0 (p : ℝ) : ℝ :=
  (12820112876735378447192979264211 : ℝ) / 1312500000000000000000000000000 * p
   - (53417643773275115527 : ℝ) / 562500000000000000000 * p ^ 3
   + (20252464122431 : ℝ) / 112500000000000 * p ^ 5
   + (1713 : ℝ) / 175000 * p ^ 7

/-- Exact `C_2^1` coefficient of `phi7B` at `Δ_σ = 51815 / 100000`. -/
def phi7B_c1 (p : ℝ) : ℝ :=
  (-101619678037714206361 : ℝ) / 281250000000000000000 * p
   - (243969148403 : ℝ) / 11250000000000 * p ^ 3
   - (1623 : ℝ) / 125000 * p ^ 5

/-- Exact `C_2^2` coefficient of `phi7B` at `Δ_σ = 51815 / 100000`. -/
def phi7B_c2 (p : ℝ) : ℝ :=
  (-535737072901 : ℝ) / 22500000000000 * p
   + (467 : ℝ) / 75000 * p ^ 3

/-- Exact `C_2^3` coefficient of `phi7B` at `Δ_σ = 51815 / 100000`. -/
def phi7B_c3 (p : ℝ) : ℝ :=
  (-229 : ℝ) / 225000 * p

/-- Rational part `A(C_2, p)` of `ising3dDualAlpha7 · radialBasisVec3D7 = A + B √2`. -/
def phi7A (C2 p : ℝ) : ℝ :=
  phi7A_c0 p + phi7A_c1 p * C2 + phi7A_c2 p * C2 ^ 2 + phi7A_c3 p * C2 ^ 3

/-- `√2`-coefficient `B(C_2, p)` of `ising3dDualAlpha7 · radialBasisVec3D7 = A + B √2`. -/
def phi7B (C2 p : ℝ) : ℝ :=
  phi7B_c0 p + phi7B_c1 p * C2 + phi7B_c2 p * C2 ^ 2 + phi7B_c3 p * C2 ^ 3

/-- Exact `ℚ(√2)` decomposition of `ising3dDualAlpha7 · radialBasisVec3D7`. -/
private lemma sum_fin10 (f : Fin 10 → ℝ) :
    (∑ j : Fin 10, f j) =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) := by
  rw [Fin.sum_univ_def]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rfl

theorem radialBasisVec3D7_dot_eq (C2 p : ℝ) :
    (∑ j : Fin 10, ising3dDualAlpha7 j * radialBasisVec3D7 ising3dDeltaSigma C2 p j) =
      phi7A C2 p + phi7B C2 p * Real.sqrt 2 := by
  rw [sum_fin10]
  rw [radialBasisVec3D7_eq_0, radialBasisVec3D7_eq_1, radialBasisVec3D7_eq_2,
    radialBasisVec3D7_eq_3, radialBasisVec3D7_eq_4, radialBasisVec3D7_eq_5,
    radialBasisVec3D7_eq_6, radialBasisVec3D7_eq_7, radialBasisVec3D7_eq_8,
    radialBasisVec3D7_eq_9]
  simp only [ising3dDualAlpha7, phi7A, phi7B,
    phi7A_c0, phi7A_c1, phi7A_c2, phi7A_c3, phi7B_c0, phi7B_c1, phi7B_c2, phi7B_c3,
    basis7A_0, basis7A_1, basis7A_2, basis7A_3, basis7A_4,
    basis7A_5, basis7A_6, basis7A_7, basis7A_8, basis7A_9,
    basis7B_0, basis7B_1, basis7B_2, basis7B_3, basis7B_4,
    basis7B_5, basis7B_6, basis7B_7, basis7B_8, basis7B_9]
  ring

/-- Paired `C_2^k` coefficient (`k = 0..3`) of
`Φ(C_2, D) + b2_lo · ρ(1/2)² · Φ(C_2, D + 2)` in `ℚ(√2)`. -/
def pair7_c0 (D b2_lo : ℝ) : ℝ :=
  (phi7A_c0 D + b2_lo * (17 * phi7A_c0 (D + 2) - 24 * phi7B_c0 (D + 2))) +
  (phi7B_c0 D + b2_lo * (17 * phi7B_c0 (D + 2) - 12 * phi7A_c0 (D + 2))) * Real.sqrt 2

def pair7_c1 (D b2_lo : ℝ) : ℝ :=
  (phi7A_c1 D + b2_lo * (17 * phi7A_c1 (D + 2) - 24 * phi7B_c1 (D + 2))) +
  (phi7B_c1 D + b2_lo * (17 * phi7B_c1 (D + 2) - 12 * phi7A_c1 (D + 2))) * Real.sqrt 2

def pair7_c2 (D b2_lo : ℝ) : ℝ :=
  (phi7A_c2 D + b2_lo * (17 * phi7A_c2 (D + 2) - 24 * phi7B_c2 (D + 2))) +
  (phi7B_c2 D + b2_lo * (17 * phi7B_c2 (D + 2) - 12 * phi7A_c2 (D + 2))) * Real.sqrt 2

def pair7_c3 (D b2_lo : ℝ) : ℝ :=
  (phi7A_c3 D + b2_lo * (17 * phi7A_c3 (D + 2) - 24 * phi7B_c3 (D + 2))) +
  (phi7B_c3 D + b2_lo * (17 * phi7B_c3 (D + 2) - 12 * phi7A_c3 (D + 2))) * Real.sqrt 2

/-- Exact cubic-in-`C_2` decomposition of the paired leading radial functional. -/
theorem radialBasisVec3D7_pair_eq (C2 D b2_lo : ℝ) :
    (∑ j : Fin 10, ising3dDualAlpha7 j * radialBasisVec3D7 ising3dDeltaSigma C2 D j) +
      b2_lo * rhoCoord (1 / 2) ^ 2 *
        (∑ j : Fin 10, ising3dDualAlpha7 j * radialBasisVec3D7 ising3dDeltaSigma C2 (D + 2) j) =
    pair7_c0 D b2_lo + pair7_c1 D b2_lo * C2 +
      pair7_c2 D b2_lo * C2 ^ 2 + pair7_c3 D b2_lo * C2 ^ 3 := by
  rw [radialBasisVec3D7_dot_eq, radialBasisVec3D7_dot_eq, rhoCoord_half_sq_eq]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold phi7A phi7B pair7_c0 pair7_c1 pair7_c2 pair7_c3
  linear_combination
    -12 * b2_lo * (phi7B_c0 (D + 2) + phi7B_c1 (D + 2) * C2 +
      phi7B_c2 (D + 2) * C2 ^ 2 + phi7B_c3 (D + 2) * C2 ^ 3) * hs2

/-- Exact cubic-in-`C_2` decomposition of a single tail term. -/
def tail7_c0 (p : ℝ) : ℝ := phi7A_c0 p + phi7B_c0 p * Real.sqrt 2
def tail7_c1 (p : ℝ) : ℝ := phi7A_c1 p + phi7B_c1 p * Real.sqrt 2
def tail7_c2 (p : ℝ) : ℝ := phi7A_c2 p + phi7B_c2 p * Real.sqrt 2
def tail7_c3 (p : ℝ) : ℝ := phi7A_c3 p + phi7B_c3 p * Real.sqrt 2

theorem radialBasisVec3D7_tail_eq (C2 p : ℝ) :
    (∑ j : Fin 10, ising3dDualAlpha7 j * radialBasisVec3D7 ising3dDeltaSigma C2 p j) =
      tail7_c0 p + tail7_c1 p * C2 + tail7_c2 p * C2 ^ 2 + tail7_c3 p * C2 ^ 3 := by
  rw [radialBasisVec3D7_dot_eq]
  unfold phi7A phi7B tail7_c0 tail7_c1 tail7_c2 tail7_c3
  ring

/-- **Strict identity positivity at `Λ = 7`, `Δ_σ = 51815 / 100000`:**
`ising3dDualAlpha7 · identity3dCrossingVec7 = 2115668861138115507257378063581 / 625·10³⁰ > 0`. -/
theorem ising3dDualAlpha7_identity_pos :
    0 < ∑ j : Fin 10, ising3dDualAlpha7 j * identity3dCrossingVec7 ising3dDeltaSigma j := by
  have hid_eq : identity3dCrossingVec7 ising3dDeltaSigma =
      radialBasisVec3D7 ising3dDeltaSigma 0 0 := by
    ext j
    unfold identity3dCrossingVec7 radialBasisVec3D7
    congr 1
    ext r
    fin_cases r <;> simp [radialPowDerivCoeff]
  rw [hid_eq, radialBasisVec3D7_dot_eq]
  unfold phi7A phi7B phi7A_c0 phi7B_c0
  norm_num

/-- Helper evaluating the 4 cubic Bernstein coefficients of `(c0, c1, c2, c3)` on `[L, U]`. -/
def bernB0 (c0 c1 c2 c3 L : ℝ) : ℝ :=
  c0 + c1 * L + c2 * L ^ 2 + c3 * L ^ 3

def bernB1 (c0 c1 c2 c3 L U : ℝ) : ℝ :=
  3 * (c0 + c1 * L + c2 * L ^ 2 + c3 * L ^ 3) +
    (c1 + 2 * c2 * L + 3 * c3 * L ^ 2) * (U - L)

def bernB2 (c0 c1 c2 c3 L U : ℝ) : ℝ :=
  3 * (c0 + c1 * L + c2 * L ^ 2 + c3 * L ^ 3) +
    2 * (c1 + 2 * c2 * L + 3 * c3 * L ^ 2) * (U - L) +
    (c2 + 3 * c3 * L) * (U - L) ^ 2

def bernB3 (c0 c1 c2 c3 L U : ℝ) : ℝ :=
  (c0 + c1 * L + c2 * L ^ 2 + c3 * L ^ 3) +
    (c1 + 2 * c2 * L + 3 * c3 * L ^ 2) * (U - L) +
    (c2 + 3 * c3 * L) * (U - L) ^ 2 + c3 * (U - L) ^ 3


private def scPairVal (s : ℝ) : ℝ :=
  let D := (38 : ℝ) / 25 + s
  let C2 := D * (D - 3)
  pair7_c0 D ((21 : ℝ) / 20) + pair7_c1 D ((21 : ℝ) / 20) * C2 +
    pair7_c2 D ((21 : ℝ) / 20) * C2 ^ 2 + pair7_c3 D ((21 : ℝ) / 20) * C2 ^ 3

private def scTailB (k : Fin 4) (q : ℝ) : ℝ :=
  let p := (88 : ℝ) / 25 + q
  let L := ((38 : ℝ) / 25) * ((38 : ℝ) / 25 - 3)
  let U := ((38 : ℝ) / 25 + q) * ((38 : ℝ) / 25 + q - 3)
  match k with
  | ⟨0, _⟩ => bernB0 (tail7_c0 p) (tail7_c1 p) (tail7_c2 p) (tail7_c3 p) L
  | ⟨1, _⟩ => bernB1 (tail7_c0 p) (tail7_c1 p) (tail7_c2 p) (tail7_c3 p) L U
  | ⟨2, _⟩ => bernB2 (tail7_c0 p) (tail7_c1 p) (tail7_c2 p) (tail7_c3 p) L U
  | ⟨3, _⟩ => bernB3 (tail7_c0 p) (tail7_c1 p) (tail7_c2 p) (tail7_c3 p) L U

private def spPairB (k : Fin 4) (x : ℝ) : ℝ :=
  let D := 3 + x
  let L := 6 + 3 * x + x ^ 2
  let U := 6 + 8 * x + 2 * x ^ 2
  match k with
  | ⟨0, _⟩ => bernB0 (pair7_c0 D 1) (pair7_c1 D 1) (pair7_c2 D 1) (pair7_c3 D 1) L
  | ⟨1, _⟩ => bernB1 (pair7_c0 D 1) (pair7_c1 D 1) (pair7_c2 D 1) (pair7_c3 D 1) L U
  | ⟨2, _⟩ => bernB2 (pair7_c0 D 1) (pair7_c1 D 1) (pair7_c2 D 1) (pair7_c3 D 1) L U
  | ⟨3, _⟩ => bernB3 (pair7_c0 D 1) (pair7_c1 D 1) (pair7_c2 D 1) (pair7_c3 D 1) L U

private def spTailB (k : Fin 4) (q : ℝ) : ℝ :=
  let p := 5 + q
  let L := (6 : ℝ)
  let U := 6 + 8 * q + 2 * q ^ 2
  match k with
  | ⟨0, _⟩ => bernB0 (tail7_c0 p) (tail7_c1 p) (tail7_c2 p) (tail7_c3 p) L
  | ⟨1, _⟩ => bernB1 (tail7_c0 p) (tail7_c1 p) (tail7_c2 p) (tail7_c3 p) L U
  | ⟨2, _⟩ => bernB2 (tail7_c0 p) (tail7_c1 p) (tail7_c2 p) (tail7_c3 p) L U
  | ⟨3, _⟩ => bernB3 (tail7_c0 p) (tail7_c1 p) (tail7_c2 p) (tail7_c3 p) L U

private theorem cert7_sc_pair {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ scPairVal s := by
  let F : ℝ :=
    (7 : ℝ) / 2500
      * (s + (31 : ℝ) / 50)
      * (s + (23 : ℝ) / 5000)
      * (s + (3 : ℝ) / 2)
      * ((s - (59 : ℝ) / 10) ^ 2 + ((11 : ℝ) / 10) ^ 2)
      * ((s + (23 : ℝ) / 5) ^ 2 + ((13 : ℝ) / 5) ^ 2)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hdiff :
      scPairVal s - F =
      ((-1112215459567752673935787526201313584867 : ℝ)
          / 112500000000000000000000000000000000
        + (196613792806276346033278332561521643973 : ℝ)
          / 28125000000000000000000000000000000 * Real.sqrt 2)
      + ((-20040295724834236778577505192376497 : ℝ) / 1406250000000000000000000000000
        + (264520112502793147839336335207273147 : ℝ) / 26250000000000000000000000000000
          * Real.sqrt 2) * s
      + ((-1821143288332233612235520315101 : ℝ) / 187500000000000000000000000
        + (965829621709979255919442814857 : ℝ) / 140625000000000000000000000
          * Real.sqrt 2) * s ^ 2
      + ((-548207737272380691288457 : ℝ) / 156250000000000000000
        + (3101230955294576014868503 : ℝ) / 1250000000000000000000 * Real.sqrt 2) * s ^ 3
      + ((-364903377939657538829 : ℝ) / 562500000000000000
        + (64507044429213344851 : ℝ) / 140625000000000000 * Real.sqrt 2) * s ^ 4
      + ((-708515479435577 : ℝ) / 11718750000000
        + (12024788293100749 : ℝ) / 281250000000000 * Real.sqrt 2) * s ^ 5
      + ((-19626954133 : ℝ) / 7031250000 + (6939959779 : ℝ) / 3515625000 * Real.sqrt 2) * s ^ 6
      + ((-16731 : ℝ) / 312500 + (373607 : ℝ) / 9843750 * Real.sqrt 2) * s ^ 7 := by
    dsimp only [F]
    unfold scPairVal pair7_c0 pair7_c1 pair7_c2 pair7_c3 phi7A_c0 phi7A_c1 phi7A_c2 phi7A_c3
      phi7B_c0 phi7B_c1 phi7B_c2 phi7B_c3
    ring
  have hc0 : 0 ≤
      (-1112215459567752673935787526201313584867 : ℝ)
        / 112500000000000000000000000000000000
      + (196613792806276346033278332561521643973 : ℝ)
        / 28125000000000000000000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc1 : 0 ≤
      (-20040295724834236778577505192376497 : ℝ) / 1406250000000000000000000000000
      + (264520112502793147839336335207273147 : ℝ) / 26250000000000000000000000000000
        * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc2 : 0 ≤
      (-1821143288332233612235520315101 : ℝ) / 187500000000000000000000000
      + (965829621709979255919442814857 : ℝ) / 140625000000000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc3 : 0 ≤
      (-548207737272380691288457 : ℝ) / 156250000000000000000
      + (3101230955294576014868503 : ℝ) / 1250000000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc4 : 0 ≤
      (-364903377939657538829 : ℝ) / 562500000000000000
      + (64507044429213344851 : ℝ) / 140625000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc5 : 0 ≤
      (-708515479435577 : ℝ) / 11718750000000
      + (12024788293100749 : ℝ) / 281250000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc6 : 0 ≤
      (-19626954133 : ℝ) / 7031250000
      + (6939959779 : ℝ) / 3515625000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc7 : 0 ≤ (-16731 : ℝ) / 312500 + (373607 : ℝ) / 9843750 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hrem : 0 ≤
      ((-1112215459567752673935787526201313584867 : ℝ)
          / 112500000000000000000000000000000000
        + (196613792806276346033278332561521643973 : ℝ)
          / 28125000000000000000000000000000000 * Real.sqrt 2)
      + ((-20040295724834236778577505192376497 : ℝ) / 1406250000000000000000000000000
        + (264520112502793147839336335207273147 : ℝ) / 26250000000000000000000000000000
          * Real.sqrt 2) * s
      + ((-1821143288332233612235520315101 : ℝ) / 187500000000000000000000000
        + (965829621709979255919442814857 : ℝ) / 140625000000000000000000000
          * Real.sqrt 2) * s ^ 2
      + ((-548207737272380691288457 : ℝ) / 156250000000000000000
        + (3101230955294576014868503 : ℝ) / 1250000000000000000000 * Real.sqrt 2) * s ^ 3
      + ((-364903377939657538829 : ℝ) / 562500000000000000
        + (64507044429213344851 : ℝ) / 140625000000000000 * Real.sqrt 2) * s ^ 4
      + ((-708515479435577 : ℝ) / 11718750000000
        + (12024788293100749 : ℝ) / 281250000000000 * Real.sqrt 2) * s ^ 5
      + ((-19626954133 : ℝ) / 7031250000 + (6939959779 : ℝ) / 3515625000 * Real.sqrt 2) * s ^ 6
      + ((-16731 : ℝ) / 312500 + (373607 : ℝ) / 9843750 * Real.sqrt 2) * s ^ 7 := by
    positivity
  linarith

private theorem cert7_sc_tail_B0 {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ scTailB 0 q := by
  let F : ℝ :=
    (6893 : ℝ) / 500000
      * (q + (4151 : ℝ) / 2500)
      * ((q + (3443 : ℝ) / 1250) ^ 2 + ((1221 : ℝ) / 5000) ^ 2)
      * ((q - (14543 : ℝ) / 5000) ^ 2 + ((15031 : ℝ) / 100000) ^ 2)
      * ((q + (58317 : ℝ) / 10000) ^ 2 + ((1647 : ℝ) / 1000) ^ 2)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hdiff :
      scTailB 0 q - F =
      ((-3415354563150380860979173834292330861 : ℝ)
          / 11250000000000000000000000000000000
        + (377630507339692680264639219502709 : ℝ) / 1757812500000000000000000000000 * Real.sqrt 2)
      + ((-5316002061218434386683776699236761 : ℝ) / 12500000000000000000000000000000
        + (1184686072055966285868790259392633 : ℝ) / 3937500000000000000000000000000
          * Real.sqrt 2) * q
      + ((-3216700460374628839785621263873 : ℝ) / 11250000000000000000000000000
        + (355400730630679097027609 : ℝ) / 1757812500000000000000 * Real.sqrt 2) * q ^ 2
      + ((-499406300119436844505721933 : ℝ) / 4500000000000000000000000
        + (44159903420716347444473 : ℝ) / 562500000000000000000 * Real.sqrt 2) * q ^ 3
      + ((-5924258734390807139191 : ℝ) / 225000000000000000000
        + (1309548385666741 : ℝ) / 70312500000000 * Real.sqrt 2) * q ^ 4
      + ((-19479064989919073 : ℝ) / 5000000000000000
        + (310072650042431 : ℝ) / 112500000000000 * Real.sqrt 2) * q ^ 5
      + ((-510528413 : ℝ) / 1500000000 + (18843 : ℝ) / 78125 * Real.sqrt 2) * q ^ 6
      + ((-6893 : ℝ) / 500000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * q ^ 7 := by
    dsimp only [F]
    unfold scTailB bernB0 bernB1 bernB2 bernB3 tail7_c0 tail7_c1 tail7_c2 tail7_c3 phi7A_c0
      phi7A_c1 phi7A_c2 phi7A_c3 phi7B_c0 phi7B_c1 phi7B_c2 phi7B_c3
    ring
  have hc0 : 0 ≤
      (-3415354563150380860979173834292330861 : ℝ) / 11250000000000000000000000000000000
      + (377630507339692680264639219502709 : ℝ) / 1757812500000000000000000000000
        * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc1 : 0 ≤
      (-5316002061218434386683776699236761 : ℝ) / 12500000000000000000000000000000
      + (1184686072055966285868790259392633 : ℝ) / 3937500000000000000000000000000
        * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc2 : 0 ≤
      (-3216700460374628839785621263873 : ℝ) / 11250000000000000000000000000
      + (355400730630679097027609 : ℝ) / 1757812500000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc3 : 0 ≤
      (-499406300119436844505721933 : ℝ) / 4500000000000000000000000
      + (44159903420716347444473 : ℝ) / 562500000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc4 : 0 ≤
      (-5924258734390807139191 : ℝ) / 225000000000000000000
      + (1309548385666741 : ℝ) / 70312500000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc5 : 0 ≤
      (-19479064989919073 : ℝ) / 5000000000000000
      + (310072650042431 : ℝ) / 112500000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc6 : 0 ≤ (-510528413 : ℝ) / 1500000000 + (18843 : ℝ) / 78125 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc7 : 0 ≤ (-6893 : ℝ) / 500000 + (1713 : ℝ) / 175000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hrem : 0 ≤
      ((-3415354563150380860979173834292330861 : ℝ)
          / 11250000000000000000000000000000000
        + (377630507339692680264639219502709 : ℝ) / 1757812500000000000000000000000 * Real.sqrt 2)
      + ((-5316002061218434386683776699236761 : ℝ) / 12500000000000000000000000000000
        + (1184686072055966285868790259392633 : ℝ) / 3937500000000000000000000000000
          * Real.sqrt 2) * q
      + ((-3216700460374628839785621263873 : ℝ) / 11250000000000000000000000000
        + (355400730630679097027609 : ℝ) / 1757812500000000000000 * Real.sqrt 2) * q ^ 2
      + ((-499406300119436844505721933 : ℝ) / 4500000000000000000000000
        + (44159903420716347444473 : ℝ) / 562500000000000000000 * Real.sqrt 2) * q ^ 3
      + ((-5924258734390807139191 : ℝ) / 225000000000000000000
        + (1309548385666741 : ℝ) / 70312500000000 * Real.sqrt 2) * q ^ 4
      + ((-19479064989919073 : ℝ) / 5000000000000000
        + (310072650042431 : ℝ) / 112500000000000 * Real.sqrt 2) * q ^ 5
      + ((-510528413 : ℝ) / 1500000000 + (18843 : ℝ) / 78125 * Real.sqrt 2) * q ^ 6
      + ((-6893 : ℝ) / 500000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * q ^ 7 := by
    positivity
  linarith

private theorem cert7_sc_tail_B1 {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ scTailB 1 q := by
  let F : ℝ :=
    (461 : ℝ) / 20000
      * (q + (791 : ℝ) / 200)
      * (q + (381 : ℝ) / 250)
      * (q + (2307 : ℝ) / 1000)
      * ((q - (3047 : ℝ) / 1000) ^ 2 + ((889 : ℝ) / 5000) ^ 2)
      * ((q + (7263 : ℝ) / 1000) ^ 2 + ((701 : ℝ) / 500) ^ 2)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hdiff :
      scTailB 1 q - F =
      ((-1707338739767574951941066844144547771 : ℝ)
          / 1875000000000000000000000000000000
        + (377630507339692680264639219502709 : ℝ) / 585937500000000000000000000000 * Real.sqrt 2)
      + ((-1793069772317636247671695927753 : ℝ) / 1406250000000000000000000000
        + (3552462217668425056544743974977899 : ℝ) / 3937500000000000000000000000000
          * Real.sqrt 2) * q
      + ((-23702142760927238020551086689 : ℝ) / 28125000000000000000000000
        + (465573364772633622316131 : ℝ) / 781250000000000000000 * Real.sqrt 2) * q ^ 2
      + ((-473221796161081004383 : ℝ) / 1500000000000000000
        + (125543383513601767360697 : ℝ) / 562500000000000000000 * Real.sqrt 2) * q ^ 3
      + ((-3156819101731623307 : ℝ) / 45000000000000000
        + (13955628531354097 : ℝ) / 281250000000000 * Real.sqrt 2) * q ^ 4
      + ((-1166089469671 : ℝ) / 125000000000
        + (742611663443263 : ℝ) / 112500000000000 * Real.sqrt 2) * q ^ 5
      + ((-871872911 : ℝ) / 1250000000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) * q ^ 6
      + ((-461 : ℝ) / 20000 + (7167 : ℝ) / 437500 * Real.sqrt 2) * q ^ 7 := by
    dsimp only [F]
    unfold scTailB bernB0 bernB1 bernB2 bernB3 tail7_c0 tail7_c1 tail7_c2 tail7_c3 phi7A_c0
      phi7A_c1 phi7A_c2 phi7A_c3 phi7B_c0 phi7B_c1 phi7B_c2 phi7B_c3
    ring
  have hc0 : 0 ≤
      (-1707338739767574951941066844144547771 : ℝ) / 1875000000000000000000000000000000
      + (377630507339692680264639219502709 : ℝ) / 585937500000000000000000000000
        * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc1 : 0 ≤
      (-1793069772317636247671695927753 : ℝ) / 1406250000000000000000000000
      + (3552462217668425056544743974977899 : ℝ) / 3937500000000000000000000000000
        * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc2 : 0 ≤
      (-23702142760927238020551086689 : ℝ) / 28125000000000000000000000
      + (465573364772633622316131 : ℝ) / 781250000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc3 : 0 ≤
      (-473221796161081004383 : ℝ) / 1500000000000000000
      + (125543383513601767360697 : ℝ) / 562500000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc4 : 0 ≤
      (-3156819101731623307 : ℝ) / 45000000000000000
      + (13955628531354097 : ℝ) / 281250000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc5 : 0 ≤
      (-1166089469671 : ℝ) / 125000000000
      + (742611663443263 : ℝ) / 112500000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc6 : 0 ≤ (-871872911 : ℝ) / 1250000000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc7 : 0 ≤ (-461 : ℝ) / 20000 + (7167 : ℝ) / 437500 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hrem : 0 ≤
      ((-1707338739767574951941066844144547771 : ℝ)
          / 1875000000000000000000000000000000
        + (377630507339692680264639219502709 : ℝ) / 585937500000000000000000000000 * Real.sqrt 2)
      + ((-1793069772317636247671695927753 : ℝ) / 1406250000000000000000000000
        + (3552462217668425056544743974977899 : ℝ) / 3937500000000000000000000000000
          * Real.sqrt 2) * q
      + ((-23702142760927238020551086689 : ℝ) / 28125000000000000000000000
        + (465573364772633622316131 : ℝ) / 781250000000000000000 * Real.sqrt 2) * q ^ 2
      + ((-473221796161081004383 : ℝ) / 1500000000000000000
        + (125543383513601767360697 : ℝ) / 562500000000000000000 * Real.sqrt 2) * q ^ 3
      + ((-3156819101731623307 : ℝ) / 45000000000000000
        + (13955628531354097 : ℝ) / 281250000000000 * Real.sqrt 2) * q ^ 4
      + ((-1166089469671 : ℝ) / 125000000000
        + (742611663443263 : ℝ) / 112500000000000 * Real.sqrt 2) * q ^ 5
      + ((-871872911 : ℝ) / 1250000000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) * q ^ 6
      + ((-461 : ℝ) / 20000 + (7167 : ℝ) / 437500 * Real.sqrt 2) * q ^ 7 := by
    positivity
  linarith

private theorem cert7_sc_tail_B2 {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ scTailB 2 q := by
  let F : ℝ :=
    (27 : ℝ) / 2000
      * (q + (503 : ℝ) / 100)
      * (q + (143 : ℝ) / 100)
      * (q + (107 : ℝ) / 50)
      * ((q - (159 : ℝ) / 50) ^ 2 + ((253 : ℝ) / 1000) ^ 2)
      * ((q + (821 : ℝ) / 100) ^ 2 + ((61 : ℝ) / 20) ^ 2)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hdiff :
      scTailB 2 q - F =
      ((-1705150971152455550690057770194547771 : ℝ)
          / 1875000000000000000000000000000000
        + (377630507339692680264639219502709 : ℝ) / 585937500000000000000000000000 * Real.sqrt 2)
      + ((-111937244721563837349856079591 : ℝ) / 87890625000000000000000000
        + (3550866219168951255483117171777899 : ℝ) / 3937500000000000000000000000000
          * Real.sqrt 2) * q
      + ((-7759930583157481599415827451 : ℝ) / 9375000000000000000000000
        + (82310283652418266631981 : ℝ) / 140625000000000000000 * Real.sqrt 2) * q ^ 2
      + ((-419028285032861393851 : ℝ) / 1406250000000000000
        + (4744671478060254132319 : ℝ) / 22500000000000000000 * Real.sqrt 2) * q ^ 3
      + ((-192589459776180291 : ℝ) / 3125000000000000
        + (12261139560826757 : ℝ) / 281250000000000 * Real.sqrt 2) * q ^ 4
      + ((-5458574916337 : ℝ) / 750000000000
        + (24155448241447 : ℝ) / 4687500000000 * Real.sqrt 2) * q ^ 5
      + ((-437869397 : ℝ) / 937500000 + (777533 : ℝ) / 2343750 * Real.sqrt 2) * q ^ 6
      + ((-27 : ℝ) / 2000 + (3158 : ℝ) / 328125 * Real.sqrt 2) * q ^ 7 := by
    dsimp only [F]
    unfold scTailB bernB0 bernB1 bernB2 bernB3 tail7_c0 tail7_c1 tail7_c2 tail7_c3 phi7A_c0
      phi7A_c1 phi7A_c2 phi7A_c3 phi7B_c0 phi7B_c1 phi7B_c2 phi7B_c3
    ring
  have hc0 : 0 ≤
      (-1705150971152455550690057770194547771 : ℝ) / 1875000000000000000000000000000000
      + (377630507339692680264639219502709 : ℝ) / 585937500000000000000000000000
        * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc1 : 0 ≤
      (-111937244721563837349856079591 : ℝ) / 87890625000000000000000000
      + (3550866219168951255483117171777899 : ℝ) / 3937500000000000000000000000000
        * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc2 : 0 ≤
      (-7759930583157481599415827451 : ℝ) / 9375000000000000000000000
      + (82310283652418266631981 : ℝ) / 140625000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc3 : 0 ≤
      (-419028285032861393851 : ℝ) / 1406250000000000000
      + (4744671478060254132319 : ℝ) / 22500000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc4 : 0 ≤
      (-192589459776180291 : ℝ) / 3125000000000000
      + (12261139560826757 : ℝ) / 281250000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc5 : 0 ≤
      (-5458574916337 : ℝ) / 750000000000
      + (24155448241447 : ℝ) / 4687500000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc6 : 0 ≤ (-437869397 : ℝ) / 937500000 + (777533 : ℝ) / 2343750 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc7 : 0 ≤ (-27 : ℝ) / 2000 + (3158 : ℝ) / 328125 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hrem : 0 ≤
      ((-1705150971152455550690057770194547771 : ℝ)
          / 1875000000000000000000000000000000
        + (377630507339692680264639219502709 : ℝ) / 585937500000000000000000000000 * Real.sqrt 2)
      + ((-111937244721563837349856079591 : ℝ) / 87890625000000000000000000
        + (3550866219168951255483117171777899 : ℝ) / 3937500000000000000000000000000
          * Real.sqrt 2) * q
      + ((-7759930583157481599415827451 : ℝ) / 9375000000000000000000000
        + (82310283652418266631981 : ℝ) / 140625000000000000000 * Real.sqrt 2) * q ^ 2
      + ((-419028285032861393851 : ℝ) / 1406250000000000000
        + (4744671478060254132319 : ℝ) / 22500000000000000000 * Real.sqrt 2) * q ^ 3
      + ((-192589459776180291 : ℝ) / 3125000000000000
        + (12261139560826757 : ℝ) / 281250000000000 * Real.sqrt 2) * q ^ 4
      + ((-5458574916337 : ℝ) / 750000000000
        + (24155448241447 : ℝ) / 4687500000000 * Real.sqrt 2) * q ^ 5
      + ((-437869397 : ℝ) / 937500000 + (777533 : ℝ) / 2343750 * Real.sqrt 2) * q ^ 6
      + ((-27 : ℝ) / 2000 + (3158 : ℝ) / 328125 * Real.sqrt 2) * q ^ 7 := by
    positivity
  linarith

private theorem cert7_sc_tail_B3 {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ scTailB 3 q := by
  let F : ℝ :=
    (2801 : ℝ) / 1000000
      * (q + (341 : ℝ) / 250)
      * (q + (1011 : ℝ) / 500)
      * (q + (1513 : ℝ) / 200)
      * ((q + (988 : ℝ) / 125) ^ 2 + ((4551 : ℝ) / 1000) ^ 2)
      * ((q - (3309 : ℝ) / 1000) ^ 2 + ((1791 : ℝ) / 5000) ^ 2)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hdiff :
      scTailB 3 q - F =
      ((-1703932825184374660009150723728547771 : ℝ)
          / 5625000000000000000000000000000000
        + (377630507339692680264639219502709 : ℝ) / 1757812500000000000000000000000 * Real.sqrt 2)
      + ((-596336259573617624499853499953 : ℝ) / 1406250000000000000000000000
        + (1183090073556492484807163456192633 : ℝ) / 3937500000000000000000000000000
          * Real.sqrt 2) * q
      + ((-7618400007687483646001726089 : ℝ) / 28125000000000000000000000
        + (448985607396642372954769 : ℝ) / 2343750000000000000000 * Real.sqrt 2) * q ^ 2
      + ((-10514469578674213340261 : ℝ) / 112500000000000000000
        + (12411102243216044463917 : ℝ) / 187500000000000000000 * Real.sqrt 2) * q ^ 3
      + ((-4007197157613550727 : ℝ) / 225000000000000000
        + (49218051629717 : ℝ) / 3906250000000 * Real.sqrt 2) * q ^ 4
      + ((-46105274198831 : ℝ) / 25000000000000
        + (18392853749237 : ℝ) / 14062500000000 * Real.sqrt 2) * q ^ 5
      + ((-4711775257 : ℝ) / 45000000000 + (262616 : ℝ) / 3515625 * Real.sqrt 2) * q ^ 6
      + ((-2801 : ℝ) / 1000000 + (1982 : ℝ) / 984375 * Real.sqrt 2) * q ^ 7 := by
    dsimp only [F]
    unfold scTailB bernB0 bernB1 bernB2 bernB3 tail7_c0 tail7_c1 tail7_c2 tail7_c3 phi7A_c0
      phi7A_c1 phi7A_c2 phi7A_c3 phi7B_c0 phi7B_c1 phi7B_c2 phi7B_c3
    ring
  have hc0 : 0 ≤
      (-1703932825184374660009150723728547771 : ℝ) / 5625000000000000000000000000000000
      + (377630507339692680264639219502709 : ℝ) / 1757812500000000000000000000000
        * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc1 : 0 ≤
      (-596336259573617624499853499953 : ℝ) / 1406250000000000000000000000
      + (1183090073556492484807163456192633 : ℝ) / 3937500000000000000000000000000
        * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc2 : 0 ≤
      (-7618400007687483646001726089 : ℝ) / 28125000000000000000000000
      + (448985607396642372954769 : ℝ) / 2343750000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc3 : 0 ≤
      (-10514469578674213340261 : ℝ) / 112500000000000000000
      + (12411102243216044463917 : ℝ) / 187500000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc4 : 0 ≤
      (-4007197157613550727 : ℝ) / 225000000000000000
      + (49218051629717 : ℝ) / 3906250000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc5 : 0 ≤
      (-46105274198831 : ℝ) / 25000000000000
      + (18392853749237 : ℝ) / 14062500000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc6 : 0 ≤ (-4711775257 : ℝ) / 45000000000 + (262616 : ℝ) / 3515625 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc7 : 0 ≤ (-2801 : ℝ) / 1000000 + (1982 : ℝ) / 984375 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hrem : 0 ≤
      ((-1703932825184374660009150723728547771 : ℝ)
          / 5625000000000000000000000000000000
        + (377630507339692680264639219502709 : ℝ) / 1757812500000000000000000000000 * Real.sqrt 2)
      + ((-596336259573617624499853499953 : ℝ) / 1406250000000000000000000000
        + (1183090073556492484807163456192633 : ℝ) / 3937500000000000000000000000000
          * Real.sqrt 2) * q
      + ((-7618400007687483646001726089 : ℝ) / 28125000000000000000000000
        + (448985607396642372954769 : ℝ) / 2343750000000000000000 * Real.sqrt 2) * q ^ 2
      + ((-10514469578674213340261 : ℝ) / 112500000000000000000
        + (12411102243216044463917 : ℝ) / 187500000000000000000 * Real.sqrt 2) * q ^ 3
      + ((-4007197157613550727 : ℝ) / 225000000000000000
        + (49218051629717 : ℝ) / 3906250000000 * Real.sqrt 2) * q ^ 4
      + ((-46105274198831 : ℝ) / 25000000000000
        + (18392853749237 : ℝ) / 14062500000000 * Real.sqrt 2) * q ^ 5
      + ((-4711775257 : ℝ) / 45000000000 + (262616 : ℝ) / 3515625 * Real.sqrt 2) * q ^ 6
      + ((-2801 : ℝ) / 1000000 + (1982 : ℝ) / 984375 * Real.sqrt 2) * q ^ 7 := by
    positivity
  linarith

private theorem cert7_sp_pair_B0 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ spPairB 0 x := by
  let F : ℝ :=
    (27 : ℝ) / 10000
      * (x + (18 : ℝ) / 5)
      * (x + (11 : ℝ) / 10000)
      * (x + (8 : ℝ) / 5)
      * ((x - (47 : ℝ) / 10) ^ 2 + ((6 : ℝ) / 5) ^ 2)
      * ((x + (71 : ℝ) / 10) ^ 2 + ((18 : ℝ) / 5) ^ 2)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hdiff :
      spPairB 0 x - F =
      ((-16200901894535820299722081657232027771 : ℝ)
          / 312500000000000000000000000000000
        + (17183652355623461078243961489415487771 : ℝ) / 468750000000000000000000000000000
          * Real.sqrt 2)
      + ((-30247928382299219669074363022357899 : ℝ) / 492187500000000000000000000000
        + (85556307539176924163246245883413697 : ℝ) / 1968750000000000000000000000000
          * Real.sqrt 2) * x
      + ((-432172226710067505673814996551 : ℝ) / 14062500000000000000000000
        + (152804281124986636175387215517 : ℝ) / 7031250000000000000000000 * Real.sqrt 2) * x ^ 2
      + ((-559909482115066538265253 : ℝ) / 70312500000000000000
        + (1583687936021677871965759 : ℝ) / 281250000000000000000 * Real.sqrt 2) * x ^ 3
      + ((-1734848939878570177 : ℝ) / 1562500000000000
        + (5520826401054538031 : ℝ) / 7031250000000000 * Real.sqrt 2) * x ^ 4
      + ((-64879618487941 : ℝ) / 781250000000
        + (45878317909237 : ℝ) / 781250000000 * Real.sqrt 2) * x ^ 5
      + ((-23922471011 : ℝ) / 7500000000 + (396744199 : ℝ) / 175781250 * Real.sqrt 2) * x ^ 6
      + ((-267871 : ℝ) / 5250000 + (3964 : ℝ) / 109375 * Real.sqrt 2) * x ^ 7 := by
    dsimp only [F]
    unfold spPairB bernB0 bernB1 bernB2 bernB3 pair7_c0 pair7_c1 pair7_c2 pair7_c3 phi7A_c0
      phi7A_c1 phi7A_c2 phi7A_c3 phi7B_c0 phi7B_c1 phi7B_c2 phi7B_c3
    ring
  have hc0 : 0 ≤
      (-16200901894535820299722081657232027771 : ℝ) / 312500000000000000000000000000000
      + (17183652355623461078243961489415487771 : ℝ) / 468750000000000000000000000000000
        * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc1 : 0 ≤
      (-30247928382299219669074363022357899 : ℝ) / 492187500000000000000000000000
      + (85556307539176924163246245883413697 : ℝ) / 1968750000000000000000000000000
        * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc2 : 0 ≤
      (-432172226710067505673814996551 : ℝ) / 14062500000000000000000000
      + (152804281124986636175387215517 : ℝ) / 7031250000000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc3 : 0 ≤
      (-559909482115066538265253 : ℝ) / 70312500000000000000
      + (1583687936021677871965759 : ℝ) / 281250000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc4 : 0 ≤
      (-1734848939878570177 : ℝ) / 1562500000000000
      + (5520826401054538031 : ℝ) / 7031250000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc5 : 0 ≤
      (-64879618487941 : ℝ) / 781250000000
      + (45878317909237 : ℝ) / 781250000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc6 : 0 ≤ (-23922471011 : ℝ) / 7500000000 + (396744199 : ℝ) / 175781250 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc7 : 0 ≤ (-267871 : ℝ) / 5250000 + (3964 : ℝ) / 109375 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hrem : 0 ≤
      ((-16200901894535820299722081657232027771 : ℝ)
          / 312500000000000000000000000000000
        + (17183652355623461078243961489415487771 : ℝ) / 468750000000000000000000000000000
          * Real.sqrt 2)
      + ((-30247928382299219669074363022357899 : ℝ) / 492187500000000000000000000000
        + (85556307539176924163246245883413697 : ℝ) / 1968750000000000000000000000000
          * Real.sqrt 2) * x
      + ((-432172226710067505673814996551 : ℝ) / 14062500000000000000000000
        + (152804281124986636175387215517 : ℝ) / 7031250000000000000000000 * Real.sqrt 2) * x ^ 2
      + ((-559909482115066538265253 : ℝ) / 70312500000000000000
        + (1583687936021677871965759 : ℝ) / 281250000000000000000 * Real.sqrt 2) * x ^ 3
      + ((-1734848939878570177 : ℝ) / 1562500000000000
        + (5520826401054538031 : ℝ) / 7031250000000000 * Real.sqrt 2) * x ^ 4
      + ((-64879618487941 : ℝ) / 781250000000
        + (45878317909237 : ℝ) / 781250000000 * Real.sqrt 2) * x ^ 5
      + ((-23922471011 : ℝ) / 7500000000 + (396744199 : ℝ) / 175781250 * Real.sqrt 2) * x ^ 6
      + ((-267871 : ℝ) / 5250000 + (3964 : ℝ) / 109375 * Real.sqrt 2) * x ^ 7 := by
    positivity
  linarith

private theorem cert7_sp_pair_B1 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ spPairB 1 x := by
  let F : ℝ :=
    (3 : ℝ) / 1000
      * (x + (18 : ℝ) / 5)
      * (x + (3 : ℝ) / 2000)
      * (x + (17 : ℝ) / 10)
      * ((x - (29 : ℝ) / 5) ^ 2 + ((21 : ℝ) / 10) ^ 2)
      * ((x + (34 : ℝ) / 5) ^ 2 + ((39 : ℝ) / 10) ^ 2)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hdiff :
      spPairB 1 x - F =
      ((-48602701892305287224166244971696083313 : ℝ)
          / 312500000000000000000000000000000
        + (17183652355623461078243961489415487771 : ℝ) / 156250000000000000000000000000000
          * Real.sqrt 2)
      + ((-86217606827891450017663522550373697 : ℝ) / 492187500000000000000000000000
        + (27096785776778220612225794104337899 : ℝ) / 218750000000000000000000000000
          * Real.sqrt 2) * x
      + ((-383128377009912614759253346043 : ℝ) / 4687500000000000000000000
        + (135467516776907758303245848681 : ℝ) / 2343750000000000000000000 * Real.sqrt 2) * x ^ 2
      + ((-1355790455369656503263843 : ℝ) / 70312500000000000000
        + (3834904663595177291192779 : ℝ) / 281250000000000000000 * Real.sqrt 2) * x ^ 3
      + ((-11048308396775859079 : ℝ) / 4687500000000000
        + (11719467671841825329 : ℝ) / 7031250000000000 * Real.sqrt 2) * x ^ 4
      + ((-689147461073023 : ℝ) / 4687500000000
        + (243670074803243 : ℝ) / 2343750000000 * Real.sqrt 2) * x ^ 5
      + ((-5747718833 : ℝ) / 1250000000 + (190661819 : ℝ) / 58593750 * Real.sqrt 2) * x ^ 6
      + ((-54209 : ℝ) / 875000 + (4836 : ℝ) / 109375 * Real.sqrt 2) * x ^ 7 := by
    dsimp only [F]
    unfold spPairB bernB0 bernB1 bernB2 bernB3 pair7_c0 pair7_c1 pair7_c2 pair7_c3 phi7A_c0
      phi7A_c1 phi7A_c2 phi7A_c3 phi7B_c0 phi7B_c1 phi7B_c2 phi7B_c3
    ring
  have hc0 : 0 ≤
      (-48602701892305287224166244971696083313 : ℝ) / 312500000000000000000000000000000
      + (17183652355623461078243961489415487771 : ℝ) / 156250000000000000000000000000000
        * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc1 : 0 ≤
      (-86217606827891450017663522550373697 : ℝ) / 492187500000000000000000000000
      + (27096785776778220612225794104337899 : ℝ) / 218750000000000000000000000000
        * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc2 : 0 ≤
      (-383128377009912614759253346043 : ℝ) / 4687500000000000000000000
      + (135467516776907758303245848681 : ℝ) / 2343750000000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc3 : 0 ≤
      (-1355790455369656503263843 : ℝ) / 70312500000000000000
      + (3834904663595177291192779 : ℝ) / 281250000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc4 : 0 ≤
      (-11048308396775859079 : ℝ) / 4687500000000000
      + (11719467671841825329 : ℝ) / 7031250000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc5 : 0 ≤
      (-689147461073023 : ℝ) / 4687500000000
      + (243670074803243 : ℝ) / 2343750000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc6 : 0 ≤ (-5747718833 : ℝ) / 1250000000 + (190661819 : ℝ) / 58593750 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc7 : 0 ≤ (-54209 : ℝ) / 875000 + (4836 : ℝ) / 109375 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hrem : 0 ≤
      ((-48602701892305287224166244971696083313 : ℝ)
          / 312500000000000000000000000000000
        + (17183652355623461078243961489415487771 : ℝ) / 156250000000000000000000000000000
          * Real.sqrt 2)
      + ((-86217606827891450017663522550373697 : ℝ) / 492187500000000000000000000000
        + (27096785776778220612225794104337899 : ℝ) / 218750000000000000000000000000
          * Real.sqrt 2) * x
      + ((-383128377009912614759253346043 : ℝ) / 4687500000000000000000000
        + (135467516776907758303245848681 : ℝ) / 2343750000000000000000000 * Real.sqrt 2) * x ^ 2
      + ((-1355790455369656503263843 : ℝ) / 70312500000000000000
        + (3834904663595177291192779 : ℝ) / 281250000000000000000 * Real.sqrt 2) * x ^ 3
      + ((-11048308396775859079 : ℝ) / 4687500000000000
        + (11719467671841825329 : ℝ) / 7031250000000000 * Real.sqrt 2) * x ^ 4
      + ((-689147461073023 : ℝ) / 4687500000000
        + (243670074803243 : ℝ) / 2343750000000 * Real.sqrt 2) * x ^ 5
      + ((-5747718833 : ℝ) / 1250000000 + (190661819 : ℝ) / 58593750 * Real.sqrt 2) * x ^ 6
      + ((-54209 : ℝ) / 875000 + (4836 : ℝ) / 109375 * Real.sqrt 2) * x ^ 7 := by
    positivity
  linarith

private theorem cert7_sp_pair_B2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ spPairB 2 x := by
  have hdiff :
      spPairB 2 x =
      ((-48602681769408209099166244971696083313 : ℝ)
          / 312500000000000000000000000000000
        + (17183652355623461078243961489415487771 : ℝ) / 156250000000000000000000000000000
          * Real.sqrt 2)
      + ((-81683389008078129434353956033673697 : ℝ) / 492187500000000000000000000000
        + (77024407121492399510108518742613697 : ℝ) / 656250000000000000000000000000
          * Real.sqrt 2) * x
      + ((-67512694711975905979563339107 : ℝ) / 937500000000000000000000
        + (71630180845043090406787689107 : ℝ) / 1406250000000000000000000 * Real.sqrt 2) * x ^ 2
      + ((-1083182477054519131175677 : ℝ) / 70312500000000000000
        + (1021478609624137937779427 : ℝ) / 93750000000000000000 * Real.sqrt 2) * x ^ 3
      + ((-20554991480391677319 : ℝ) / 12500000000000000
        + (65405904437748061957 : ℝ) / 56250000000000000 * Real.sqrt 2) * x ^ 4
      + ((-411063531098603 : ℝ) / 4687500000000
        + (1163373409993309 : ℝ) / 18750000000000 * Real.sqrt 2) * x ^ 5
      + ((-865606877 : ℝ) / 312500000 + (926829377 : ℝ) / 468750000 * Real.sqrt 2) * x ^ 6
      + ((-1074 : ℝ) / 21875 + (1611 : ℝ) / 43750 * Real.sqrt 2) * x ^ 7 := by
    unfold spPairB bernB0 bernB1 bernB2 bernB3 pair7_c0 pair7_c1 pair7_c2 pair7_c3 phi7A_c0
      phi7A_c1 phi7A_c2 phi7A_c3 phi7B_c0 phi7B_c1 phi7B_c2 phi7B_c3
    ring
  have hc0 : 0 ≤
      (-48602681769408209099166244971696083313 : ℝ) / 312500000000000000000000000000000
      + (17183652355623461078243961489415487771 : ℝ) / 156250000000000000000000000000000
        * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc1 : 0 ≤
      (-81683389008078129434353956033673697 : ℝ) / 492187500000000000000000000000
      + (77024407121492399510108518742613697 : ℝ) / 656250000000000000000000000000
        * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc2 : 0 ≤
      (-67512694711975905979563339107 : ℝ) / 937500000000000000000000
      + (71630180845043090406787689107 : ℝ) / 1406250000000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc3 : 0 ≤
      (-1083182477054519131175677 : ℝ) / 70312500000000000000
      + (1021478609624137937779427 : ℝ) / 93750000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc4 : 0 ≤
      (-20554991480391677319 : ℝ) / 12500000000000000
      + (65405904437748061957 : ℝ) / 56250000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc5 : 0 ≤
      (-411063531098603 : ℝ) / 4687500000000
      + (1163373409993309 : ℝ) / 18750000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc6 : 0 ≤ (-865606877 : ℝ) / 312500000 + (926829377 : ℝ) / 468750000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc7 : 0 ≤ (-1074 : ℝ) / 21875 + (1611 : ℝ) / 43750 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hrem : 0 ≤
      ((-48602681769408209099166244971696083313 : ℝ)
          / 312500000000000000000000000000000
        + (17183652355623461078243961489415487771 : ℝ) / 156250000000000000000000000000000
          * Real.sqrt 2)
      + ((-81683389008078129434353956033673697 : ℝ) / 492187500000000000000000000000
        + (77024407121492399510108518742613697 : ℝ) / 656250000000000000000000000000
          * Real.sqrt 2) * x
      + ((-67512694711975905979563339107 : ℝ) / 937500000000000000000000
        + (71630180845043090406787689107 : ℝ) / 1406250000000000000000000 * Real.sqrt 2) * x ^ 2
      + ((-1083182477054519131175677 : ℝ) / 70312500000000000000
        + (1021478609624137937779427 : ℝ) / 93750000000000000000 * Real.sqrt 2) * x ^ 3
      + ((-20554991480391677319 : ℝ) / 12500000000000000
        + (65405904437748061957 : ℝ) / 56250000000000000 * Real.sqrt 2) * x ^ 4
      + ((-411063531098603 : ℝ) / 4687500000000
        + (1163373409993309 : ℝ) / 18750000000000 * Real.sqrt 2) * x ^ 5
      + ((-865606877 : ℝ) / 312500000 + (926829377 : ℝ) / 468750000 * Real.sqrt 2) * x ^ 6
      + ((-1074 : ℝ) / 21875 + (1611 : ℝ) / 43750 * Real.sqrt 2) * x ^ 7 := by
    positivity
  linarith

private theorem cert7_sp_pair_B3 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ spPairB 3 x := by
  let F : ℝ :=
    (39 : ℝ) / 50000
      * (x + (23 : ℝ) / 1000)
      * ((x + (12 : ℝ) / 5) ^ 2 + ((19 : ℝ) / 50) ^ 2)
      * ((x - (27 : ℝ) / 10) ^ 2 + ((7 : ℝ) / 10) ^ 2)
      * ((x + (47 : ℝ) / 10) ^ 2 + ((14 : ℝ) / 5) ^ 2)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hdiff :
      spPairB 3 x - F =
      ((-16200901631008989154222081657232027771 : ℝ)
          / 312500000000000000000000000000000
        + (17183652355623461078243961489415487771 : ℝ) / 468750000000000000000000000000000
          * Real.sqrt 2)
      + ((-25723974753959062862952296505657899 : ℝ) / 492187500000000000000000000000
        + (72758456912650137183539655172213697 : ℝ) / 1968750000000000000000000000000
          * Real.sqrt 2) * x
      + ((-295719212554555100777005045027 : ℝ) / 14062500000000000000000000
        + (34850878339826271099862705003 : ℝ) / 2343750000000000000000000 * Real.sqrt 2) * x ^ 2
      + ((-95262955585356847059029 : ℝ) / 23437500000000000000
        + (808337264986414394111261 : ℝ) / 281250000000000000000 * Real.sqrt 2) * x ^ 3
      + ((-14238055469983943573 : ℝ) / 37500000000000000
        + (15102141413949763573 : ℝ) / 56250000000000000 * Real.sqrt 2) * x ^ 4
      + ((-88480922581351 : ℝ) / 4687500000000
        + (250275250889053 : ℝ) / 18750000000000 * Real.sqrt 2) * x ^ 5
      + ((-3002755733 : ℝ) / 3750000000 + (1593694229 : ℝ) / 2812500000 * Real.sqrt 2) * x ^ 6
      + ((-77807 : ℝ) / 5250000 + (4607 : ℝ) / 437500 * Real.sqrt 2) * x ^ 7 := by
    dsimp only [F]
    unfold spPairB bernB0 bernB1 bernB2 bernB3 pair7_c0 pair7_c1 pair7_c2 pair7_c3 phi7A_c0
      phi7A_c1 phi7A_c2 phi7A_c3 phi7B_c0 phi7B_c1 phi7B_c2 phi7B_c3
    ring
  have hc0 : 0 ≤
      (-16200901631008989154222081657232027771 : ℝ) / 312500000000000000000000000000000
      + (17183652355623461078243961489415487771 : ℝ) / 468750000000000000000000000000000
        * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc1 : 0 ≤
      (-25723974753959062862952296505657899 : ℝ) / 492187500000000000000000000000
      + (72758456912650137183539655172213697 : ℝ) / 1968750000000000000000000000000
        * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc2 : 0 ≤
      (-295719212554555100777005045027 : ℝ) / 14062500000000000000000000
      + (34850878339826271099862705003 : ℝ) / 2343750000000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc3 : 0 ≤
      (-95262955585356847059029 : ℝ) / 23437500000000000000
      + (808337264986414394111261 : ℝ) / 281250000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc4 : 0 ≤
      (-14238055469983943573 : ℝ) / 37500000000000000
      + (15102141413949763573 : ℝ) / 56250000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc5 : 0 ≤
      (-88480922581351 : ℝ) / 4687500000000
      + (250275250889053 : ℝ) / 18750000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc6 : 0 ≤
      (-3002755733 : ℝ) / 3750000000
      + (1593694229 : ℝ) / 2812500000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc7 : 0 ≤ (-77807 : ℝ) / 5250000 + (4607 : ℝ) / 437500 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hrem : 0 ≤
      ((-16200901631008989154222081657232027771 : ℝ)
          / 312500000000000000000000000000000
        + (17183652355623461078243961489415487771 : ℝ) / 468750000000000000000000000000000
          * Real.sqrt 2)
      + ((-25723974753959062862952296505657899 : ℝ) / 492187500000000000000000000000
        + (72758456912650137183539655172213697 : ℝ) / 1968750000000000000000000000000
          * Real.sqrt 2) * x
      + ((-295719212554555100777005045027 : ℝ) / 14062500000000000000000000
        + (34850878339826271099862705003 : ℝ) / 2343750000000000000000000 * Real.sqrt 2) * x ^ 2
      + ((-95262955585356847059029 : ℝ) / 23437500000000000000
        + (808337264986414394111261 : ℝ) / 281250000000000000000 * Real.sqrt 2) * x ^ 3
      + ((-14238055469983943573 : ℝ) / 37500000000000000
        + (15102141413949763573 : ℝ) / 56250000000000000 * Real.sqrt 2) * x ^ 4
      + ((-88480922581351 : ℝ) / 4687500000000
        + (250275250889053 : ℝ) / 18750000000000 * Real.sqrt 2) * x ^ 5
      + ((-3002755733 : ℝ) / 3750000000 + (1593694229 : ℝ) / 2812500000 * Real.sqrt 2) * x ^ 6
      + ((-77807 : ℝ) / 5250000 + (4607 : ℝ) / 437500 * Real.sqrt 2) * x ^ 7 := by
    positivity
  linarith

private theorem cert7_sp_tail_B0 {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ spTailB 0 q := by
  let F : ℝ :=
    (27 : ℝ) / 2000
      * (q + (173 : ℝ) / 25)
      * (q + (181 : ℝ) / 100)
      * (q + (37 : ℝ) / 10)
      * ((q - (177 : ℝ) / 100) ^ 2 + ((243 : ℝ) / 1000) ^ 2)
      * ((q + (181 : ℝ) / 25) ^ 2 + ((121 : ℝ) / 100) ^ 2)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hdiff :
      spTailB 0 q - F =
      ((-2954057530778295565248772618465809257 : ℝ)
          / 1875000000000000000000000000000000
        + (41863102111545681990001425609173 : ℝ) / 37500000000000000000000000000 * Real.sqrt 2)
      + ((-222077310063521465181298547 : ℝ) / 112500000000000000000000
        + (5497526194152210531355579937792633 : ℝ) / 3937500000000000000000000000000
          * Real.sqrt 2) * q
      + ((-1223970076917637076905173547 : ℝ) / 1125000000000000000000000
        + (86625962488156224653419 : ℝ) / 112500000000000000000 * Real.sqrt 2) * q ^ 2
      + ((-7621534051160874323 : ℝ) / 22500000000000000
        + (44935041421581524961491 : ℝ) / 187500000000000000000 * Real.sqrt 2) * q ^ 3
      + ((-14403651429175799599 : ℝ) / 225000000000000000
        + (204200764122431 : ℝ) / 4500000000000 * Real.sqrt 2) * q ^ 4
      + ((-14694189179 : ℝ) / 2000000000
        + (589625764122431 : ℝ) / 112500000000000 * Real.sqrt 2) * q ^ 5
      + ((-1786563641 : ℝ) / 3750000000 + (1713 : ℝ) / 5000 * Real.sqrt 2) * q ^ 6
      + ((-27 : ℝ) / 2000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * q ^ 7 := by
    dsimp only [F]
    unfold spTailB bernB0 bernB1 bernB2 bernB3 tail7_c0 tail7_c1 tail7_c2 tail7_c3 phi7A_c0
      phi7A_c1 phi7A_c2 phi7A_c3 phi7B_c0 phi7B_c1 phi7B_c2 phi7B_c3
    ring
  have hc0 : 0 ≤
      (-2954057530778295565248772618465809257 : ℝ) / 1875000000000000000000000000000000
      + (41863102111545681990001425609173 : ℝ) / 37500000000000000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc1 : 0 ≤
      (-222077310063521465181298547 : ℝ) / 112500000000000000000000
      + (5497526194152210531355579937792633 : ℝ) / 3937500000000000000000000000000
        * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc2 : 0 ≤
      (-1223970076917637076905173547 : ℝ) / 1125000000000000000000000
      + (86625962488156224653419 : ℝ) / 112500000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc3 : 0 ≤
      (-7621534051160874323 : ℝ) / 22500000000000000
      + (44935041421581524961491 : ℝ) / 187500000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc4 : 0 ≤
      (-14403651429175799599 : ℝ) / 225000000000000000
      + (204200764122431 : ℝ) / 4500000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc5 : 0 ≤
      (-14694189179 : ℝ) / 2000000000
      + (589625764122431 : ℝ) / 112500000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc6 : 0 ≤ (-1786563641 : ℝ) / 3750000000 + (1713 : ℝ) / 5000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc7 : 0 ≤ (-27 : ℝ) / 2000 + (1713 : ℝ) / 175000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hrem : 0 ≤
      ((-2954057530778295565248772618465809257 : ℝ)
          / 1875000000000000000000000000000000
        + (41863102111545681990001425609173 : ℝ) / 37500000000000000000000000000 * Real.sqrt 2)
      + ((-222077310063521465181298547 : ℝ) / 112500000000000000000000
        + (5497526194152210531355579937792633 : ℝ) / 3937500000000000000000000000000
          * Real.sqrt 2) * q
      + ((-1223970076917637076905173547 : ℝ) / 1125000000000000000000000
        + (86625962488156224653419 : ℝ) / 112500000000000000000 * Real.sqrt 2) * q ^ 2
      + ((-7621534051160874323 : ℝ) / 22500000000000000
        + (44935041421581524961491 : ℝ) / 187500000000000000000 * Real.sqrt 2) * q ^ 3
      + ((-14403651429175799599 : ℝ) / 225000000000000000
        + (204200764122431 : ℝ) / 4500000000000 * Real.sqrt 2) * q ^ 4
      + ((-14694189179 : ℝ) / 2000000000
        + (589625764122431 : ℝ) / 112500000000000 * Real.sqrt 2) * q ^ 5
      + ((-1786563641 : ℝ) / 3750000000 + (1713 : ℝ) / 5000 * Real.sqrt 2) * q ^ 6
      + ((-27 : ℝ) / 2000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * q ^ 7 := by
    positivity
  linarith

private theorem cert7_sp_tail_B1 {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ spTailB 1 q := by
  let F : ℝ :=
    (237 : ℝ) / 50000
      * (q + (81 : ℝ) / 10)
      * (q + (91 : ℝ) / 25)
      * (q + (217 : ℝ) / 100)
      * (q + (7 : ℝ))
      * (q + (151 : ℝ) / 5)
      * ((q - (9 : ℝ) / 4) ^ 2 + ((1 : ℝ) / 4) ^ 2)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hdiff :
      spTailB 1 q - F =
      ((-2957659236297845778607522618465809257 : ℝ) / 625000000000000000000000000000000
        + (41863102111545681990001425609173 : ℝ) / 12500000000000000000000000000 * Real.sqrt 2)
      + ((-25763361444860879720198570927 : ℝ) / 4687500000000000000000000
        + (5101355182230259212834859937792633 : ℝ) / 1312500000000000000000000000000
          * Real.sqrt 2) * q
      + ((-76944761609506769574872082353 : ℝ) / 28125000000000000000000000
        + (1088847644912192758372289 : ℝ) / 562500000000000000000 * Real.sqrt 2) * q ^ 2
      + ((-41406265084406816351 : ℝ) / 56250000000000000
        + (11717457333396070713119 : ℝ) / 22500000000000000000 * Real.sqrt 2) * q ^ 3
      + ((-25338970342303544473 : ℝ) / 225000000000000000
        + (1793725406557837 : ℝ) / 22500000000000 * Real.sqrt 2) * q ^ 4
      + ((-2373980571 : ℝ) / 250000000
        + (758319909399233 : ℝ) / 112500000000000 * Real.sqrt 2) * q ^ 5
      + ((-481890431 : ℝ) / 1250000000 + (34341 : ℝ) / 125000 * Real.sqrt 2) * q ^ 6
      + ((-237 : ℝ) / 50000 + (2973 : ℝ) / 875000 * Real.sqrt 2) * q ^ 7 := by
    dsimp only [F]
    unfold spTailB bernB0 bernB1 bernB2 bernB3 tail7_c0 tail7_c1 tail7_c2 tail7_c3 phi7A_c0
      phi7A_c1 phi7A_c2 phi7A_c3 phi7B_c0 phi7B_c1 phi7B_c2 phi7B_c3
    ring
  have hc0 : 0 ≤
      (-2957659236297845778607522618465809257 : ℝ) / 625000000000000000000000000000000
      + (41863102111545681990001425609173 : ℝ) / 12500000000000000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc1 : 0 ≤
      (-25763361444860879720198570927 : ℝ) / 4687500000000000000000000
      + (5101355182230259212834859937792633 : ℝ) / 1312500000000000000000000000000
        * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc2 : 0 ≤
      (-76944761609506769574872082353 : ℝ) / 28125000000000000000000000
      + (1088847644912192758372289 : ℝ) / 562500000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc3 : 0 ≤
      (-41406265084406816351 : ℝ) / 56250000000000000
      + (11717457333396070713119 : ℝ) / 22500000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc4 : 0 ≤
      (-25338970342303544473 : ℝ) / 225000000000000000
      + (1793725406557837 : ℝ) / 22500000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc5 : 0 ≤
      (-2373980571 : ℝ) / 250000000
      + (758319909399233 : ℝ) / 112500000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc6 : 0 ≤ (-481890431 : ℝ) / 1250000000 + (34341 : ℝ) / 125000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc7 : 0 ≤ (-237 : ℝ) / 50000 + (2973 : ℝ) / 875000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hrem : 0 ≤
      ((-2957659236297845778607522618465809257 : ℝ) / 625000000000000000000000000000000
        + (41863102111545681990001425609173 : ℝ) / 12500000000000000000000000000 * Real.sqrt 2)
      + ((-25763361444860879720198570927 : ℝ) / 4687500000000000000000000
        + (5101355182230259212834859937792633 : ℝ) / 1312500000000000000000000000000
          * Real.sqrt 2) * q
      + ((-76944761609506769574872082353 : ℝ) / 28125000000000000000000000
        + (1088847644912192758372289 : ℝ) / 562500000000000000000 * Real.sqrt 2) * q ^ 2
      + ((-41406265084406816351 : ℝ) / 56250000000000000
        + (11717457333396070713119 : ℝ) / 22500000000000000000 * Real.sqrt 2) * q ^ 3
      + ((-25338970342303544473 : ℝ) / 225000000000000000
        + (1793725406557837 : ℝ) / 22500000000000 * Real.sqrt 2) * q ^ 4
      + ((-2373980571 : ℝ) / 250000000
        + (758319909399233 : ℝ) / 112500000000000 * Real.sqrt 2) * q ^ 5
      + ((-481890431 : ℝ) / 1250000000 + (34341 : ℝ) / 125000 * Real.sqrt 2) * q ^ 6
      + ((-237 : ℝ) / 50000 + (2973 : ℝ) / 875000 * Real.sqrt 2) * q ^ 7 := by
    positivity
  linarith

private theorem cert7_sp_tail_B2 {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ spTailB 2 q := by
  let F : ℝ :=
    (3 : ℝ) / 1000
      * (q + (22 : ℝ) / 5)
      * (q + (21 : ℝ) / 10)
      * (q + (15 : ℝ) / 2)
      * ((q + (42 : ℝ) / 5) ^ 2 + ((12 : ℝ)) ^ 2)
      * ((q - (5 : ℝ) / 2) ^ 2 + ((73 : ℝ) / 100) ^ 2)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hdiff :
      spTailB 2 q - F =
      ((-2941408264959058278607522618465809257 : ℝ) / 625000000000000000000000000000000
        + (41863102111545681990001425609173 : ℝ) / 12500000000000000000000000000 * Real.sqrt 2)
      + ((-7909383002338219267937649493 : ℝ) / 1562500000000000000000000
        + (4705184170308307894314139937792633 : ℝ) / 1312500000000000000000000000000
          * Real.sqrt 2) * q
      + ((-63328844007189290037293648681 : ℝ) / 28125000000000000000000000
        + (898742355918834146943293 : ℝ) / 562500000000000000000 * Real.sqrt 2) * q ^ 2
      + ((-29244553746651185549 : ℝ) / 56250000000000000
        + (206971046267324211002531 : ℝ) / 562500000000000000000 * Real.sqrt 2) * q ^ 3
      + ((-2860014786218930213 : ℝ) / 45000000000000000
        + (1015932623488357 : ℝ) / 22500000000000 * Real.sqrt 2) * q ^ 4
      + ((-983179821 : ℝ) / 250000000
        + (320025784973153 : ℝ) / 112500000000000 * Real.sqrt 2) * q ^ 5
      + ((-472781093 : ℝ) / 3750000000 + (35441 : ℝ) / 375000 * Real.sqrt 2) * q ^ 6
      + ((-3 : ℝ) / 1000 + (6133 : ℝ) / 2625000 * Real.sqrt 2) * q ^ 7 := by
    dsimp only [F]
    unfold spTailB bernB0 bernB1 bernB2 bernB3 tail7_c0 tail7_c1 tail7_c2 tail7_c3 phi7A_c0
      phi7A_c1 phi7A_c2 phi7A_c3 phi7B_c0 phi7B_c1 phi7B_c2 phi7B_c3
    ring
  have hc0 : 0 ≤
      (-2941408264959058278607522618465809257 : ℝ) / 625000000000000000000000000000000
      + (41863102111545681990001425609173 : ℝ) / 12500000000000000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc1 : 0 ≤
      (-7909383002338219267937649493 : ℝ) / 1562500000000000000000000
      + (4705184170308307894314139937792633 : ℝ) / 1312500000000000000000000000000
        * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc2 : 0 ≤
      (-63328844007189290037293648681 : ℝ) / 28125000000000000000000000
      + (898742355918834146943293 : ℝ) / 562500000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc3 : 0 ≤
      (-29244553746651185549 : ℝ) / 56250000000000000
      + (206971046267324211002531 : ℝ) / 562500000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc4 : 0 ≤
      (-2860014786218930213 : ℝ) / 45000000000000000
      + (1015932623488357 : ℝ) / 22500000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc5 : 0 ≤
      (-983179821 : ℝ) / 250000000
      + (320025784973153 : ℝ) / 112500000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc6 : 0 ≤ (-472781093 : ℝ) / 3750000000 + (35441 : ℝ) / 375000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc7 : 0 ≤ (-3 : ℝ) / 1000 + (6133 : ℝ) / 2625000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hrem : 0 ≤
      ((-2941408264959058278607522618465809257 : ℝ) / 625000000000000000000000000000000
        + (41863102111545681990001425609173 : ℝ) / 12500000000000000000000000000 * Real.sqrt 2)
      + ((-7909383002338219267937649493 : ℝ) / 1562500000000000000000000
        + (4705184170308307894314139937792633 : ℝ) / 1312500000000000000000000000000
          * Real.sqrt 2) * q
      + ((-63328844007189290037293648681 : ℝ) / 28125000000000000000000000
        + (898742355918834146943293 : ℝ) / 562500000000000000000 * Real.sqrt 2) * q ^ 2
      + ((-29244553746651185549 : ℝ) / 56250000000000000
        + (206971046267324211002531 : ℝ) / 562500000000000000000 * Real.sqrt 2) * q ^ 3
      + ((-2860014786218930213 : ℝ) / 45000000000000000
        + (1015932623488357 : ℝ) / 22500000000000 * Real.sqrt 2) * q ^ 4
      + ((-983179821 : ℝ) / 250000000
        + (320025784973153 : ℝ) / 112500000000000 * Real.sqrt 2) * q ^ 5
      + ((-472781093 : ℝ) / 3750000000 + (35441 : ℝ) / 375000 * Real.sqrt 2) * q ^ 6
      + ((-3 : ℝ) / 1000 + (6133 : ℝ) / 2625000 * Real.sqrt 2) * q ^ 7 := by
    positivity
  linarith

private theorem cert7_sp_tail_B3 {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ spTailB 3 q := by
  let F : ℝ :=
    (39 : ℝ) / 62500
      * (q + (279 : ℝ) / 50)
      * (q + (193 : ℝ) / 100)
      * (q + (78 : ℝ) / 5)
      * ((q + (41 : ℝ) / 10) ^ 2 + ((909 : ℝ) / 100) ^ 2)
      * ((q - (63 : ℝ) / 25) ^ 2 + ((129 : ℝ) / 100) ^ 2)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hdiff :
      spTailB 3 q - F =
      ((-2908955446142450366167522618465809257 : ℝ)
          / 1875000000000000000000000000000000
        + (41863102111545681990001425609173 : ℝ) / 37500000000000000000000000000 * Real.sqrt 2)
      + ((-21682537457870269496677326031 : ℝ) / 14062500000000000000000000
        + (4309013158386356575793419937792633 : ℝ) / 3937500000000000000000000000000
          * Real.sqrt 2) * q
      + ((-17093939290860702222238405003 : ℝ) / 28125000000000000000000000
        + (243024523447422511838099 : ℝ) / 562500000000000000000 * Real.sqrt 2) * q ^ 2
      + ((-744211119353113577 : ℝ) / 6250000000000000
        + (47374137197167018059029 : ℝ) / 562500000000000000000 * Real.sqrt 2) * q ^ 3
      + ((-2575810413214181191 : ℝ) / 225000000000000000
        + (7500729501707 : ℝ) / 900000000000 * Real.sqrt 2) * q ^ 4
      + ((-1133483557 : ℝ) / 1875000000
        + (52403639696351 : ℝ) / 112500000000000 * Real.sqrt 2) * q ^ 5
      + ((-321120143 : ℝ) / 11250000000 + (26959 : ℝ) / 1125000 * Real.sqrt 2) * q ^ 6
      + ((-39 : ℝ) / 62500 + (4607 : ℝ) / 7875000 * Real.sqrt 2) * q ^ 7 := by
    dsimp only [F]
    unfold spTailB bernB0 bernB1 bernB2 bernB3 tail7_c0 tail7_c1 tail7_c2 tail7_c3 phi7A_c0
      phi7A_c1 phi7A_c2 phi7A_c3 phi7B_c0 phi7B_c1 phi7B_c2 phi7B_c3
    ring
  have hc0 : 0 ≤
      (-2908955446142450366167522618465809257 : ℝ) / 1875000000000000000000000000000000
      + (41863102111545681990001425609173 : ℝ) / 37500000000000000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc1 : 0 ≤
      (-21682537457870269496677326031 : ℝ) / 14062500000000000000000000
      + (4309013158386356575793419937792633 : ℝ) / 3937500000000000000000000000000
        * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc2 : 0 ≤
      (-17093939290860702222238405003 : ℝ) / 28125000000000000000000000
      + (243024523447422511838099 : ℝ) / 562500000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc3 : 0 ≤
      (-744211119353113577 : ℝ) / 6250000000000000
      + (47374137197167018059029 : ℝ) / 562500000000000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc4 : 0 ≤
      (-2575810413214181191 : ℝ) / 225000000000000000
      + (7500729501707 : ℝ) / 900000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc5 : 0 ≤
      (-1133483557 : ℝ) / 1875000000
      + (52403639696351 : ℝ) / 112500000000000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc6 : 0 ≤ (-321120143 : ℝ) / 11250000000 + (26959 : ℝ) / 1125000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hc7 : 0 ≤ (-39 : ℝ) / 62500 + (4607 : ℝ) / 7875000 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_14142135]
  have hrem : 0 ≤
      ((-2908955446142450366167522618465809257 : ℝ)
          / 1875000000000000000000000000000000
        + (41863102111545681990001425609173 : ℝ) / 37500000000000000000000000000 * Real.sqrt 2)
      + ((-21682537457870269496677326031 : ℝ) / 14062500000000000000000000
        + (4309013158386356575793419937792633 : ℝ) / 3937500000000000000000000000000
          * Real.sqrt 2) * q
      + ((-17093939290860702222238405003 : ℝ) / 28125000000000000000000000
        + (243024523447422511838099 : ℝ) / 562500000000000000000 * Real.sqrt 2) * q ^ 2
      + ((-744211119353113577 : ℝ) / 6250000000000000
        + (47374137197167018059029 : ℝ) / 562500000000000000000 * Real.sqrt 2) * q ^ 3
      + ((-2575810413214181191 : ℝ) / 225000000000000000
        + (7500729501707 : ℝ) / 900000000000 * Real.sqrt 2) * q ^ 4
      + ((-1133483557 : ℝ) / 1875000000
        + (52403639696351 : ℝ) / 112500000000000 * Real.sqrt 2) * q ^ 5
      + ((-321120143 : ℝ) / 11250000000 + (26959 : ℝ) / 1125000 * Real.sqrt 2) * q ^ 6
      + ((-39 : ℝ) / 62500 + (4607 : ℝ) / 7875000 * Real.sqrt 2) * q ^ 7 := by
    positivity
  linarith

/-- Every unitary scalar block (`ℓ = 0`, `Δ ≥ 38 / 25`) has nonnegative `Λ = 7` pairing. -/
theorem ising3dDualAlpha7_scalar_nonneg {Δ : ℝ} (hΔ : (38 : ℝ) / 25 ≤ Δ)
    (B : Unitary3DBlockData7 ising3dDeltaSigma Δ 0) :
    0 ≤ ∑ j : Fin 10, ising3dDualAlpha7 j * B.crossingVec j := by
  apply B.functional_nonneg_of_pair_and_tail ising3dDualAlpha7
    (b2_lo := (21 : ℝ) / 20)
  · exact casimir3d_b2_scalar_ge_21_div_20 (by linarith)
  · rw [radialBasisVec3D7_pair_eq]
    set s : ℝ := Δ - (38 : ℝ) / 25 with hs_def
    have hs : 0 ≤ s := by linarith
    have hDs : Δ = (38 : ℝ) / 25 + s := by linarith
    have hC2 : casimir3d Δ 0 = ((38 : ℝ) / 25 + s) * ((38 : ℝ) / 25 + s - 3) := by
      unfold casimir3d; rw [hDs]; norm_num
    rw [hC2, hDs]
    exact cert7_sc_pair hs
  · intro t ht
    rw [radialBasisVec3D7_tail_eq]
    set s : ℝ := Δ - (38 : ℝ) / 25 with hs_def
    set q : ℝ := s + t with hq_def
    have hs : 0 ≤ s := by linarith
    have hq : 0 ≤ q := by linarith
    have hp : Δ + 2 + t = (88 : ℝ) / 25 + q := by linarith
    have hC2 : casimir3d Δ 0 = ((38 : ℝ) / 25 + s) * ((38 : ℝ) / 25 + s - 3) := by
      unfold casimir3d; have hDs : Δ = (38 : ℝ) / 25 + s := by linarith
      rw [hDs]; norm_num
    rw [hC2, hp]
    refine cubic_bernstein_nonneg
      (L := ((38 : ℝ) / 25) * ((38 : ℝ) / 25 - 3))
      (U := ((38 : ℝ) / 25 + q) * ((38 : ℝ) / 25 + q - 3))
      (by nlinarith) (by nlinarith) ?_ ?_ ?_ ?_
    · exact cert7_sc_tail_B0 hq
    · exact cert7_sc_tail_B1 hq
    · exact cert7_sc_tail_B2 hq
    · exact cert7_sc_tail_B3 hq

/-- Every unitary spinning block (`ℓ ≥ 2` even, `Δ ≥ ℓ + 1`) has nonnegative `Λ = 7` pairing. -/
theorem ising3dDualAlpha7_spinning_nonneg {Δ : ℝ} {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (_hev : Even ℓ) (hΔ : (ℓ : ℝ) + 1 ≤ Δ)
    (B : Unitary3DBlockData7 ising3dDeltaSigma Δ ℓ) :
    0 ≤ ∑ j : Fin 10, ising3dDualAlpha7 j * B.crossingVec j := by
  have hℓr : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  apply B.functional_nonneg_of_pair_and_tail ising3dDualAlpha7 (b2_lo := 1)
  · exact casimir3d_b2_ge_one (Or.inr ⟨by omega, hΔ⟩)
  · rw [radialBasisVec3D7_pair_eq]
    set m : ℝ := (ℓ : ℝ) - 2 with hm_def
    set s : ℝ := Δ - ((ℓ : ℝ) + 1) with hs_def
    set x : ℝ := m + s with hx_def
    have hm : 0 ≤ m := by linarith
    have hs : 0 ≤ s := by linarith
    have hx : 0 ≤ x := by linarith
    have hDx : Δ = 3 + x := by linarith
    have hC2_lo : 6 + 3 * x + x ^ 2 ≤ casimir3d (3 + x) ℓ := by
      unfold casimir3d
      have hℓm : (ℓ : ℝ) = 2 + m := by linarith
      rw [hℓm, hx_def]
      have hdiff : ((3 + (m + s)) * (3 + (m + s) - 3) + (2 + m) * (2 + m + 1)) -
          (6 + 3 * (m + s) + (m + s) ^ 2) = 5 * m + m ^ 2 := by ring
      have hnn : 0 ≤ 5 * m + m ^ 2 := by positivity
      linarith
    have hC2_hi : casimir3d (3 + x) ℓ ≤ 6 + 8 * x + 2 * x ^ 2 := by
      unfold casimir3d
      have hℓm : (ℓ : ℝ) = 2 + m := by linarith
      rw [hℓm, hx_def]
      have hdiff : (6 + 8 * (m + s) + 2 * (m + s) ^ 2) -
          ((3 + (m + s)) * (3 + (m + s) - 3) + (2 + m) * (2 + m + 1)) =
          5 * s + 2 * m * s + s ^ 2 := by ring
      have hnn : 0 ≤ 5 * s + 2 * m * s + s ^ 2 := by positivity
      linarith
    rw [hDx]
    refine cubic_bernstein_nonneg (L := 6 + 3 * x + x ^ 2) (U := 6 + 8 * x + 2 * x ^ 2)
      hC2_lo hC2_hi ?_ ?_ ?_ ?_
    · exact cert7_sp_pair_B0 hx
    · exact cert7_sp_pair_B1 hx
    · exact cert7_sp_pair_B2 hx
    · exact cert7_sp_pair_B3 hx
  · intro t ht
    rw [radialBasisVec3D7_tail_eq]
    set m : ℝ := (ℓ : ℝ) - 2 with hm_def
    set s : ℝ := Δ - ((ℓ : ℝ) + 1) with hs_def
    set q : ℝ := m + s + t with hq_def
    have hm : 0 ≤ m := by linarith
    have hs : 0 ≤ s := by linarith
    have hq : 0 ≤ q := by linarith
    have hp : Δ + 2 + t = 5 + q := by linarith
    have hC2_lo : (6 : ℝ) ≤ casimir3d Δ ℓ := by
      unfold casimir3d
      have hℓm : (ℓ : ℝ) = 2 + m := by linarith
      have hΔms : Δ = 3 + m + s := by linarith
      rw [hℓm, hΔms]
      have hdiff : ((3 + m + s) * (3 + m + s - 3) + (2 + m) * (2 + m + 1)) - 6 =
          8 * m + 3 * s + 2 * m ^ 2 + 2 * m * s + s ^ 2 := by ring
      have hnn : 0 ≤ 8 * m + 3 * s + 2 * m ^ 2 + 2 * m * s + s ^ 2 := by positivity
      linarith
    have hC2_hi : casimir3d Δ ℓ ≤ 6 + 8 * q + 2 * q ^ 2 := by
      unfold casimir3d
      have hℓm : (ℓ : ℝ) = 2 + m := by linarith
      have hΔms : Δ = 3 + m + s := by linarith
      rw [hℓm, hΔms, hq_def]
      have hdiff : (6 + 8 * (m + s + t) + 2 * (m + s + t) ^ 2) -
          ((3 + m + s) * (3 + m + s - 3) + (2 + m) * (2 + m + 1)) =
          5 * s + 8 * t + 2 * m * s + s ^ 2 + 4 * m * t + 4 * s * t + 2 * t ^ 2 := by ring
      have hnn : 0 ≤ 5 * s + 8 * t + 2 * m * s + s ^ 2 +
          4 * m * t + 4 * s * t + 2 * t ^ 2 := by positivity
      linarith
    rw [hp]
    refine cubic_bernstein_nonneg (L := (6 : ℝ)) (U := 6 + 8 * q + 2 * q ^ 2)
      hC2_lo hC2_hi ?_ ?_ ?_ ?_
    · exact cert7_sp_tail_B0 hq
    · exact cert7_sp_tail_B1 hq
    · exact cert7_sp_tail_B2 hq
    · exact cert7_sp_tail_B3 hq

/-- **Headline `Λ = 7` 3D Ising Conformal Bootstrap Theorem (`Δ_ε < 1.52`, `ν < 0.6757`):**
every unitary 3D `SO(4, 1)` crossing-equation solution at `Δ_σ = 51815 / 100000` across all even
spins `ℓ = 0, 2, 4, ...` and infinite radial expansions contains a scalar primary `ε` with:
* `Δ_ε < 38 / 25` (`1.52`)
* `ν = 1 / (3 - Δ_ε) < 25 / 37` (`≈ 0.67568`).

This strictly improves the `Λ = 3` bound `Δ_ε < 42 / 25 = 1.68`, `ν < 25 / 33 ≈ 0.7576` of
`bootstrap3d_ising_all_spins_gap_and_nu_bound`. -/
theorem bootstrap3d_ising_lambda7_gap_and_nu_bound
    (S : Unitary3DCrossingSolution7 ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (38 : ℝ) / 25 ∧
      1 / (3 - S.dim i) < (25 : ℝ) / 37 := by
  obtain ⟨i, hspin, hdim⟩ := S.exists_scalar_lt ising3dDualAlpha7
    ising3dDualAlpha7_identity_pos
    (fun Δ B hΔ => ising3dDualAlpha7_scalar_nonneg hΔ B)
    (fun Δ ℓ B hℓ hev hΔ => ising3dDualAlpha7_spinning_nonneg hℓ hev hΔ B)
  refine ⟨i, hspin, hdim, ?_⟩
  have hpos : 0 < 3 - S.dim i := by linarith
  rw [div_lt_div_iff₀ hpos (by norm_num)]
  linarith

end Ising3DLambda7Certificate

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
