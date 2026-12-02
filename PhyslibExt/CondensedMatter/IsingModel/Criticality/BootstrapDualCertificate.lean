/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Conformal Bootstrap Rational Dual-Functional Certificates and Casimir-ODE Exclusion Bounds

This module proves self-contained, zero-axiom conformal bootstrap dual-functional exclusion theorems
and exact algebraic Casimir-ODE crossing-derivative reductions, together with continuous universal
positivity certificates (covering all real scaling dimensions `Δ ≥ Δ_*`, with zero finite-grid
truncation):

1. **Abstract conformal bootstrap dual-functional exclusion (`Section A`):** proves that for any
   finite (`bootstrap_exclusion_finset`) or countable/summable (`bootstrap_exclusion_tsum`)
   nonnegative-weight spectrum `p_i ≥ 0` satisfying the linear crossing sum rule
   `Vid + ∑ p_i V_i = 0`, the existence of a dual linear functional `α` with `α(Vid) > 0` and
   `α(V_i) ≥ 0` for all `i` is contradictory.
2. **Exact radial coordinate `ρ(z) = z / (1 + √(1 - z))²` log-derivative identity (`Section B`):**
   proves `ρ'(z) / ρ(z) = 1 / (z √(1 - z))` for `z ∈ (0, 1)`, hence `ρ'(1/2) / ρ(1/2) = 2 √2`,
   and deduces the universal lower bound `k'(1/2) ≥ 2 √2 Δ k(1/2)` for every positive radial
   conformal block `k(z) = (4 ρ(z))^Δ h(z)` with `h(1/2) > 0` and `h'(1/2) ≥ 0`.
3. **Exact `SL(2, ℝ)` Casimir-ODE crossing-derivative reduction at `z = 1/2` (`Section C`):**
   from the second-order conformal Casimir differential equation
   `z² (1 - z) k''(z) - z² k'(z) = Δ (Δ - 1) k(z)` near `z = 1/2`, derives exact algebraic
   formulas for `k''(1/2)`, `k'''(1/2)` and the exact odd crossing derivatives `F'(1/2)` and
   `F'''(1/2)` of `F(z) = (1 - z)^a k(z) - z^a k(1 - z)` (`a = 2 Δ_σ`), plus the exact higher
   Casimir recurrence (`k⁽⁴⁾, k⁽⁵⁾`) and the exact identity-block derivatives
   `F₁^{id} = 2^(1-a) (-2 a)` and `F₃^{id} = 2^(1-a) · 8 a (a - 1)(2 - a) > 0` for `1 < a < 2`.
4. **Continuous universal positivity and certified rational dual-functional exclusion bounds
   (`Section D`):**
   * At the 3D Ising external dimension `Δ_σ = 51815 / 100000` (`η = 363 / 10000`), the explicit
     rational dual functional `(α₁, α₃) = (139 / 1000, 1)` is strictly positive on the identity
     block and strictly positive for **all** real `Δ ≥ 252 / 100`, excluding every unitary
     Casimir-block crossing solution with gap `Δ_ε ≥ 252 / 100`, hence forcing `Δ_ε < 252 / 100`
     and the 3D scaling-relation upper bound `ν = 1 / (3 - Δ_ε) < 25 / 12`.
   * Uniformly across the entire interval `Δ_σ ∈ (1/2, 55/100]` (`η ∈ (0, 1/10]`), the pure `F₃`
     functional `(0, 1)` excludes every unitary spectrum with gap `Δ_ε ≥ 264 / 100`, forcing
     `Δ_ε < 264 / 100` and `ν = 1 / (3 - Δ_ε) < 25 / 9`.
   * Uniformly across the entire positive-anomalous-dimension range `Δ_σ ∈ (1/2, 1)` (`η ∈ (0, 1)`),
     the pure `F₃` functional excludes every unitary spectrum with gap `Δ_ε ≥ 5 Δ_σ`.
5. **Exact 3D CFT-to-critical-exponent dictionary (`Section E`):** verifies the exact 3D scaling
   relations from `(Δ_σ, Δ_ε)` to `(η, ν, α, β, γ, δ)` and checks the 3D Ising conformal bootstrap
   island `(Δ_σ = 0.5181489, Δ_ε = 1.412625)` against the unconditional lattice mean-field bound
   `β ≤ 1/2`.

## Scope note

All exclusion theorems in this module are exact theorems with zero hidden axioms, explicitly
conditional on the unitary `SL(2, ℝ)` radial Casimir crossing-equation hypotheses stated in their
signatures. They do not claim to derive the 3D cubic lattice `ℤ³` Ising scaling limit or conformal
invariance of the lattice model.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap

/-! ## A. Abstract Conformal Bootstrap Dual-Functional Exclusion Theorems -/

section AbstractExclusion

/-- **Abstract finite-spectrum conformal bootstrap exclusion theorem:**
if `Vid + ∑_{i ∈ S} p_i V_i = 0` with `p_i ≥ 0`, then no dual linear functional `α` can satisfy
`α · Vid > 0` and `α · V_i ≥ 0` for all `i ∈ S`. -/
theorem bootstrap_exclusion_finset {ι : Type*} {m : ℕ} (S : Finset ι)
    (p : ι → ℝ) (V : ι → Fin m → ℝ) (Vid α : Fin m → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i)
    (hcross : ∀ k : Fin m, Vid k + ∑ i ∈ S, p i * V i k = 0)
    (hid : 0 < ∑ k : Fin m, α k * Vid k)
    (hpos : ∀ i ∈ S, 0 ≤ ∑ k : Fin m, α k * V i k) : False := by
  have hzero : (∑ k : Fin m, α k * Vid k) +
      ∑ i ∈ S, p i * (∑ k : Fin m, α k * V i k) = 0 := by
    have h1 : ∑ k : Fin m, α k * (Vid k + ∑ i ∈ S, p i * V i k) = 0 := by
      simp [hcross]
    have h2 : ∑ k : Fin m, α k * (Vid k + ∑ i ∈ S, p i * V i k) =
        (∑ k : Fin m, α k * Vid k) + ∑ i ∈ S, p i * (∑ k : Fin m, α k * V i k) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    linarith
  have hsum_nn : 0 ≤ ∑ i ∈ S, p i * (∑ k : Fin m, α k * V i k) :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hp i hi) (hpos i hi)
  linarith

/-- **Abstract infinite-spectrum conformal bootstrap exclusion theorem:**
if `Vid + ∑' i, p_i V_i = 0` with `p_i ≥ 0` and each component series summable, then no dual linear
functional `α` can satisfy `α · Vid > 0` and `α · V_i ≥ 0` for all `i`. -/
theorem bootstrap_exclusion_tsum {ι : Type*} {m : ℕ}
    (p : ι → ℝ) (V : ι → Fin m → ℝ) (Vid α : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (hsumm : ∀ k : Fin m, Summable (fun i => p i * V i k))
    (hcross : ∀ k : Fin m, Vid k + ∑' i, p i * V i k = 0)
    (hid : 0 < ∑ k : Fin m, α k * Vid k)
    (hpos : ∀ i, 0 ≤ ∑ k : Fin m, α k * V i k) : False := by
  have hsumm_term : ∀ k : Fin m, Summable (fun i => α k * (p i * V i k)) :=
    fun k => (hsumm k).mul_left (α k)
  have hswap : (∑ k : Fin m, ∑' i, α k * (p i * V i k)) =
      ∑' i, ∑ k : Fin m, α k * (p i * V i k) :=
    (Summable.tsum_finsetSum fun k _ => hsumm_term k).symm
  have hzero : (∑ k : Fin m, α k * Vid k) +
      ∑' i, p i * (∑ k : Fin m, α k * V i k) = 0 := by
    have h1 : ∑ k : Fin m, α k * (Vid k + ∑' i, p i * V i k) = 0 := by
      simp [hcross]
    have h2 : ∑ k : Fin m, α k * (Vid k + ∑' i, p i * V i k) =
        (∑ k : Fin m, α k * Vid k) + ∑ k : Fin m, ∑' i, α k * (p i * V i k) := by
      simp_rw [mul_add, Finset.sum_add_distrib, tsum_mul_left]
    have h3 : (∑' i, ∑ k : Fin m, α k * (p i * V i k)) =
        ∑' i, p i * (∑ k : Fin m, α k * V i k) := by
      congr 1
      ext i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    linarith
  have hsum_nn : 0 ≤ ∑' i, p i * (∑ k : Fin m, α k * V i k) :=
    tsum_nonneg fun i => mul_nonneg (hp i) (hpos i)
  linarith

end AbstractExclusion

/-! ## B. Exact Radial Coordinate `ρ(z)` Log-Derivative Identity -/

section RadialCoordinate

/-- Hogervorst–Rychkov radial conformal coordinate `ρ(z) = z / (1 + √(1 - z))²` on `(0, 1)`. -/
noncomputable def rhoCoord (z : ℝ) : ℝ := z / (1 + Real.sqrt (1 - z)) ^ 2

theorem rhoCoord_pos {z : ℝ} (hz0 : 0 < z) : 0 < rhoCoord z := by
  unfold rhoCoord
  have hden : 0 < 1 + Real.sqrt (1 - z) := by linarith [Real.sqrt_nonneg (1 - z)]
  positivity

/-- Exact derivative of the radial coordinate on `(0, 1)`:
`ρ'(z) = ρ(z) / (z √(1 - z))`. -/
theorem hasDerivAt_rhoCoord {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt rhoCoord (rhoCoord z / (z * Real.sqrt (1 - z))) z := by
  have h1z_pos : 0 < 1 - z := sub_pos.mpr hz1
  have hsq_pos : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.mpr h1z_pos
  have hsq_sq : Real.sqrt (1 - z) ^ 2 = 1 - z := Real.sq_sqrt h1z_pos.le
  have hden_pos : 0 < 1 + Real.sqrt (1 - z) := by linarith
  have hd_1z : HasDerivAt (fun t : ℝ => 1 - t) (-1) z := by
    simpa using (hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id z)
  have hd_sqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t)) (-1 / (2 * Real.sqrt (1 - z))) z := by
    have hfun : (fun t : ℝ => Real.sqrt (1 - t)) = fun t : ℝ => (1 - t) ^ ((1 : ℝ) / 2) := by
      ext t; exact Real.sqrt_eq_rpow (1 - t)
    rw [hfun]
    have h1 := hd_1z.rpow_const (p := (1 / 2 : ℝ)) (Or.inl h1z_pos.ne')
    convert h1 using 1
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg h1z_pos.le,
      ← Real.sqrt_eq_rpow]
    ring
  have hd_den1 : HasDerivAt (fun t : ℝ => 1 + Real.sqrt (1 - t))
      (-1 / (2 * Real.sqrt (1 - z))) z := by
    simpa using hd_sqrt.const_add (1 : ℝ)
  have hd_den2 : HasDerivAt (fun t : ℝ => (1 + Real.sqrt (1 - t)) ^ 2)
      (2 * (1 + Real.sqrt (1 - z)) * (-1 / (2 * Real.sqrt (1 - z)))) z := by
    convert hd_den1.fun_pow 2 using 1; ring
  have hid : HasDerivAt (fun t : ℝ => t) 1 z := hasDerivAt_id z
  have hq := hid.fun_div hd_den2 (pow_ne_zero 2 hden_pos.ne')
  have hval : (1 * (1 + Real.sqrt (1 - z)) ^ 2 -
      z * (2 * (1 + Real.sqrt (1 - z)) * (-1 / (2 * Real.sqrt (1 - z))))) /
      ((1 + Real.sqrt (1 - z)) ^ 2) ^ 2 =
      rhoCoord z / (z * Real.sqrt (1 - z)) := by
    unfold rhoCoord
    have hkey : (1 + Real.sqrt (1 - z)) * Real.sqrt (1 - z) + z =
        1 + Real.sqrt (1 - z) := by nlinarith [hsq_sq]
    field_simp [hz0.ne', hsq_pos.ne', hden_pos.ne']
    nlinarith [hsq_sq, hkey]
  rwa [hval] at hq

/-- At the crossing-symmetric point `z = 1/2`, the radial log-derivative equals `2 √2`. -/
theorem rhoCoord_logDeriv_at_half :
    deriv rhoCoord (1 / 2) / rhoCoord (1 / 2) = 2 * Real.sqrt 2 := by
  have hd := hasDerivAt_rhoCoord (z := 1 / 2) (by norm_num) (by norm_num)
  have hpos : 0 < rhoCoord (1 / 2) := rhoCoord_pos (by norm_num)
  rw [hd.deriv]
  have hsq : Real.sqrt (1 - (1 / 2 : ℝ)) * Real.sqrt 2 = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have hs12_pos : 0 < Real.sqrt (1 - (1 / 2 : ℝ)) := Real.sqrt_pos.mpr (by norm_num)
  field_simp [hpos.ne', hs12_pos.ne']
  nlinarith [hsq]

/-- **Universal radial-block log-derivative lower bound:**
every radial conformal block `k(z) = (4 ρ(z))^Δ h(z)` with `Δ ≥ 0`, `h(1/2) > 0`, and
`h'(1/2) ≥ 0` satisfies `k(1/2) > 0` and `k'(1/2) ≥ 2 √2 Δ k(1/2)`. -/
theorem radialBlock_logDeriv_ge {Δ h' : ℝ} {h k : ℝ → ℝ}
    (hk_eq : ∀ z, k z = (4 * rhoCoord z) ^ Δ * h z)
    (hh_pos : 0 < h (1 / 2)) (hh_deriv : HasDerivAt h h' (1 / 2)) (hh'_nn : 0 ≤ h') :
    0 < k (1 / 2) ∧
    HasDerivAt k
      (2 * Real.sqrt 2 * Δ * k (1 / 2) + (4 * rhoCoord (1 / 2)) ^ Δ * h') (1 / 2) ∧
    2 * Real.sqrt 2 * Δ * k (1 / 2) ≤ deriv k (1 / 2) := by
  have hrho_pos : 0 < rhoCoord (1 / 2) := rhoCoord_pos (by norm_num)
  have h4rho_pos : 0 < 4 * rhoCoord (1 / 2) := by positivity
  have hpow_pos : 0 < (4 * rhoCoord (1 / 2)) ^ Δ := Real.rpow_pos_of_pos h4rho_pos Δ
  have hk_pos : 0 < k (1 / 2) := by rw [hk_eq]; positivity
  have hdrho : HasDerivAt rhoCoord (2 * Real.sqrt 2 * rhoCoord (1 / 2)) (1 / 2) := by
    have hd := hasDerivAt_rhoCoord (z := 1 / 2) (by norm_num) (by norm_num)
    have hlog := rhoCoord_logDeriv_at_half
    rw [hd.deriv, div_eq_iff hrho_pos.ne'] at hlog
    rwa [hlog] at hd
  have hd4rho : HasDerivAt (fun z => 4 * rhoCoord z)
      (2 * Real.sqrt 2 * (4 * rhoCoord (1 / 2))) (1 / 2) := by
    convert hdrho.const_mul (4 : ℝ) using 1; ring
  have hd_rpow : HasDerivAt (fun z => (4 * rhoCoord z) ^ Δ)
      (2 * Real.sqrt 2 * Δ * (4 * rhoCoord (1 / 2)) ^ Δ) (1 / 2) := by
    have h1 := hd4rho.rpow_const (p := Δ) (Or.inl h4rho_pos.ne')
    convert h1 using 1
    have hrp : (4 * rhoCoord (1 / 2)) ^ (Δ - 1) * (4 * rhoCoord (1 / 2)) =
        (4 * rhoCoord (1 / 2)) ^ Δ := by
      rw [← Real.rpow_add_one h4rho_pos.ne']; ring_nf
    rw [← hrp]; ring
  have hd_k : HasDerivAt k
      (2 * Real.sqrt 2 * Δ * k (1 / 2) + (4 * rhoCoord (1 / 2)) ^ Δ * h') (1 / 2) := by
    have hfun : k = fun z => (4 * rhoCoord z) ^ Δ * h z := funext hk_eq
    rw [hfun]
    have hprod := hd_rpow.fun_mul hh_deriv
    convert hprod using 1
    dsimp only; ring
  refine ⟨hk_pos, hd_k, ?_⟩
  rw [hd_k.deriv]
  have hterm : 0 ≤ (4 * rhoCoord (1 / 2)) ^ Δ * h' := mul_nonneg hpow_pos.le hh'_nn
  linarith

/-- Certified rational lower bound `2828 / 1000 < 2 √2`. -/
theorem two_mul_sqrt_two_gt : (2828 : ℝ) / 1000 < 2 * Real.sqrt 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq : ((2828 : ℝ) / 1000) ^ 2 < (2 * Real.sqrt 2) ^ 2 := by
    nlinarith [hs]
  nlinarith

end RadialCoordinate

/-! ## C. Exact `SL(2, ℝ)` Casimir-ODE Crossing-Derivative Reduction at `z = 1/2` -/

section CasimirCrossing

/-- Crossing-antisymmetrized conformal block function
`F_{a, k}(z) = (1 - z)^a k(z) - z^a k(1 - z)` (with `a = 2 Δ_σ`). -/
noncomputable def crossingFn (a : ℝ) (k : ℝ → ℝ) (z : ℝ) : ℝ :=
  (1 - z) ^ a * k z - z ^ a * k (1 - z)

/-- Smooth (`C³`) solution of the exact `SL(2, ℝ)` conformal Casimir ODE
`z² (1 - z) k''(z) - z² k'(z) = Δ (Δ - 1) k(z)` on a neighborhood of `z = 1/2`. -/
structure CasimirBlockNearHalf (Δ : ℝ) (k : ℝ → ℝ) where
  k₁ : ℝ → ℝ
  k₂ : ℝ → ℝ
  k₃ : ℝ
  hd₁ : ∀ᶠ z in 𝓝 (1 / 2 : ℝ), HasDerivAt k (k₁ z) z
  hd₂ : ∀ᶠ z in 𝓝 (1 / 2 : ℝ), HasDerivAt k₁ (k₂ z) z
  hd₃ : HasDerivAt k₂ k₃ (1 / 2)
  ode : ∀ᶠ z in 𝓝 (1 / 2 : ℝ),
    z ^ 2 * (1 - z) * k₂ z - z ^ 2 * k₁ z = Δ * (Δ - 1) * k z

/-- **Exact Casimir-ODE 2nd and 3rd derivative identities at `z = 1/2`:**
for any `C³` solution of `z² (1 - z) k'' - z² k' = c k` (`c = Δ (Δ - 1)`),
* `k''(1/2) = 2 k'(1/2) + 8 c k(1/2)`,
* `k'''(1/2) = 8 (c + 1) k'(1/2)`. -/
theorem casimir_ode_derivs_at_half {Δ : ℝ} {k : ℝ → ℝ} (B : CasimirBlockNearHalf Δ k) :
    B.k₂ (1 / 2) = 2 * B.k₁ (1 / 2) + 8 * (Δ * (Δ - 1)) * k (1 / 2) ∧
    B.k₃ = 8 * (Δ * (Δ - 1) + 1) * B.k₁ (1 / 2) := by
  have h_ode_half : (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2) * B.k₂ (1 / 2) -
      (1 / 2) ^ 2 * B.k₁ (1 / 2) = Δ * (Δ - 1) * k (1 / 2) := B.ode.self_of_nhds
  have hk2 : B.k₂ (1 / 2) = 2 * B.k₁ (1 / 2) + 8 * (Δ * (Δ - 1)) * k (1 / 2) := by
    linarith
  have hd_lhs : HasDerivAt (fun z : ℝ => z ^ 2 * (1 - z) * B.k₂ z - z ^ 2 * B.k₁ z)
      ((1 / 8 : ℝ) * B.k₃ - B.k₁ (1 / 2)) (1 / 2) := by
    have hp : HasDerivAt (fun z : ℝ => z ^ 2 * (1 - z)) (1 / 4 : ℝ) (1 / 2) := by
      have h1 : HasDerivAt (fun z : ℝ => 1 - z) (-1) (1 / 2) := by
        simpa using (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (1 / 2 : ℝ))
      have h2 := (hasDerivAt_pow 2 (1 / 2 : ℝ)).fun_mul h1
      convert h2 using 1; norm_num
    have hq : HasDerivAt (fun z : ℝ => z ^ 2) 1 (1 / 2) := by
      convert hasDerivAt_pow 2 (1 / 2 : ℝ) using 1; norm_num
    have hterm1 := hp.fun_mul B.hd₃
    have hterm2 := hq.fun_mul B.hd₂.self_of_nhds
    have htot := hterm1.fun_sub hterm2
    convert htot using 1; ring
  have hd_rhs : HasDerivAt (fun z : ℝ => Δ * (Δ - 1) * k z)
      (Δ * (Δ - 1) * B.k₁ (1 / 2)) (1 / 2) :=
    B.hd₁.self_of_nhds.const_mul (Δ * (Δ - 1))
  have hd_eq := hd_lhs.unique (hd_rhs.congr_of_eventuallyEq B.ode)
  have hk3 : B.k₃ = 8 * (Δ * (Δ - 1) + 1) * B.k₁ (1 / 2) := by linarith
  exact ⟨hk2, hk3⟩

/-- Exact higher Casimir-ODE recurrence for the 4th and 5th derivatives at `z = 1/2`
(`c = Δ (Δ - 1)`), together with the exact algebraic polynomials `A₅(a, c)` and `B₅(a, c)` in
`F⁽⁵⁾(1/2) / 2^(1 - a) = A₅(a, c) k'(1/2) + B₅(a, c) k(1/2)`. -/
theorem casimir_F5_algebraic_identity (a c k0 k1 : ℝ) :
    let k2 := 2 * k1 + 8 * c * k0
    let k3 := 8 * (c + 1) * k1
    let k4 := -2 * k3 + 8 * (c + 3) * k2 + 16 * k1
    let k5 := -4 * k4 + 8 * (c + 6) * k3 + 96 * k2
    k5 - 10 * a * k4 + 40 * a * (a - 1) * k3 - 80 * a * (a - 1) * (a - 2) * k2 +
        80 * a * (a - 1) * (a - 2) * (a - 3) * k1 -
        32 * a * (a - 1) * (a - 2) * (a - 3) * (a - 4) * k0 =
      (64 * c ^ 2 + 320 * a ^ 2 * c - 320 * a * c + 448 * c +
          80 * a ^ 4 - 640 * a ^ 3 + 1680 * a ^ 2 - 1600 * a + 384) * k1 +
        (-640 * a * c ^ 2 - 256 * c ^ 2 - 640 * a ^ 3 * c + 1920 * a ^ 2 * c - 3200 * a * c -
          32 * a ^ 5 + 320 * a ^ 4 - 1120 * a ^ 3 + 1600 * a ^ 2 - 768 * a) * k0 := by
  dsimp only
  ring

private lemma hasDerivAt_one_sub_rpow (a z : ℝ) (hz : z < 1) :
    HasDerivAt (fun t : ℝ => (1 - t) ^ a) (-a * (1 - z) ^ (a - 1)) z := by
  have hpos : 0 < 1 - z := sub_pos.mpr hz
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) z := by
    simpa using (hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id z)
  have h2 := h1.rpow_const (p := a) (Or.inl hpos.ne')
  convert h2 using 1; ring

private lemma rpow_half_shift (a : ℝ) (n : ℕ) :
    ((1 / 2 : ℝ)) ^ (a - n) = 2 ^ (n : ℝ) * (1 / 2 : ℝ) ^ a := by
  have h12 : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
  rw [h12, Real.inv_rpow (by norm_num), Real.inv_rpow (by norm_num),
    Real.rpow_sub (by norm_num), div_eq_mul_inv, mul_inv, inv_inv, mul_comm]

private lemma two_mul_rpow_half (a : ℝ) :
    2 * (1 / 2 : ℝ) ^ a = 2 ^ (1 - a) := by
  have h12 : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
  rw [h12, Real.inv_rpow (by norm_num), Real.rpow_sub (by norm_num), Real.rpow_one]
  ring

/-- **Exact Casimir-ODE Crossing-Derivative Theorem (`F₁` and `F₃` at `z = 1/2`):**
for any `a : ℝ` and any `C³` solution `B` of the `SL(2, ℝ)` Casimir ODE near `z = 1/2`,
* `F'(1/2) = 2^(1 - a) * (k'(1/2) - 2 a k(1/2))`,
* `F''(1/2) = 0`,
* `F'''(1/2) = 2^(1 - a) * ((8 c + 12 a² - 24 a + 8) k'(1/2)`
  `- (48 a c + 8 a (a - 1)(a - 2)) k(1/2))` where `c = Δ (Δ - 1)`. -/
theorem casimir_crossing_F1_F3_exact {a Δ : ℝ} {k : ℝ → ℝ} (B : CasimirBlockNearHalf Δ k) :
    let F := crossingFn a k
    deriv F (1 / 2) = 2 ^ (1 - a) * (B.k₁ (1 / 2) - 2 * a * k (1 / 2)) ∧
    deriv (deriv F) (1 / 2) = 0 ∧
    deriv (deriv (deriv F)) (1 / 2) =
      2 ^ (1 - a) *
        ((8 * (Δ * (Δ - 1)) + 12 * a ^ 2 - 24 * a + 8) * B.k₁ (1 / 2) -
          (48 * a * (Δ * (Δ - 1)) + 8 * a * (a - 1) * (a - 2)) * k (1 / 2)) := by
  intro F
  let g : ℝ → ℝ := fun z => (1 - z) ^ a * k z
  let g₁ : ℝ → ℝ := fun z =>
    (1 - z) ^ a * B.k₁ z - a * (1 - z) ^ (a - 1) * k z
  let g₂ : ℝ → ℝ := fun z =>
    (1 - z) ^ a * B.k₂ z - 2 * a * (1 - z) ^ (a - 1) * B.k₁ z +
      a * (a - 1) * (1 - z) ^ (a - 2) * k z
  let g₃_half : ℝ :=
    (1 / 2 : ℝ) ^ a * B.k₃ - 3 * a * (1 / 2 : ℝ) ^ (a - 1) * B.k₂ (1 / 2) +
      3 * a * (a - 1) * (1 / 2 : ℝ) ^ (a - 2) * B.k₁ (1 / 2) -
      a * (a - 1) * (a - 2) * (1 / 2 : ℝ) ^ (a - 3) * k (1 / 2)
  have hlt1 : ∀ᶠ z in 𝓝 (1 / 2 : ℝ), z < 1 :=
    (isOpen_Iio.mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hg1 : ∀ᶠ z in 𝓝 (1 / 2 : ℝ), HasDerivAt g (g₁ z) z := by
    filter_upwards [B.hd₁, hlt1] with z hdk hz1
    have hpow := hasDerivAt_one_sub_rpow a z hz1
    have hprod := hpow.fun_mul hdk
    dsimp only [g, g₁]
    convert hprod using 1; ring
  have hg2 : ∀ᶠ z in 𝓝 (1 / 2 : ℝ), HasDerivAt g₁ (g₂ z) z := by
    filter_upwards [B.hd₁, B.hd₂, hlt1] with z hdk1 hdk2 hz1
    have hp0 := hasDerivAt_one_sub_rpow a z hz1
    have hp1 := hasDerivAt_one_sub_rpow (a - 1) z hz1
    have ht1 := hp0.fun_mul hdk2
    have ht2 := (hp1.const_mul a).fun_mul hdk1
    have hsub := ht1.fun_sub ht2
    dsimp only [g₁, g₂]
    convert hsub using 1
    have h2 : a - 1 - 1 = a - 2 := by ring
    rw [h2]; ring
  have hg3 : HasDerivAt g₂ g₃_half (1 / 2) := by
    have hz1 : (1 / 2 : ℝ) < 1 := by norm_num
    have hp0 := hasDerivAt_one_sub_rpow a (1 / 2) hz1
    have hp1 := hasDerivAt_one_sub_rpow (a - 1) (1 / 2) hz1
    have hp2 := hasDerivAt_one_sub_rpow (a - 2) (1 / 2) hz1
    have ht1 := hp0.fun_mul B.hd₃
    have ht2 := (hp1.const_mul (2 * a)).fun_mul B.hd₂.self_of_nhds
    have ht3 := (hp2.const_mul (a * (a - 1))).fun_mul B.hd₁.self_of_nhds
    have htot := (ht1.fun_sub ht2).fun_add ht3
    dsimp only [g₂, g₃_half]
    convert htot using 1
    have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    have h2 : a - 1 - 1 = a - 2 := by ring
    have h3 : a - 2 - 1 = a - 3 := by ring
    rw [h12, h2, h3]; ring
  -- Chain rule for the reflection `z ↦ 1 - z` near `z = 1/2`.
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hrefl_nhds : Tendsto (fun z : ℝ => 1 - z) (𝓝 (1 / 2 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
    have hc : ContinuousAt (fun z : ℝ => 1 - z) (1 / 2 : ℝ) :=
      (continuous_const.sub continuous_id).continuousAt
    rw [ContinuousAt, h12] at hc
    exact hc
  have hd_refl : ∀ z : ℝ, HasDerivAt (fun t : ℝ => 1 - t) (-1) z := fun z => by
    simpa using (hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id z)
  have hF_eq : F = fun z => g z - g (1 - z) := by
    ext z; simp only [F, crossingFn, g, sub_sub_cancel]
  have hF1 : ∀ᶠ z in 𝓝 (1 / 2 : ℝ), HasDerivAt F (g₁ z + g₁ (1 - z)) z := by
    filter_upwards [hg1, hrefl_nhds.eventually hg1] with z hgz hgz'
    rw [hF_eq]
    have hcomp : HasDerivAt (fun t => g (1 - t)) (g₁ (1 - z) * -1) z :=
      hgz'.comp z (hd_refl z)
    convert hgz.fun_sub hcomp using 1; ring
  have hF2 : ∀ᶠ z in 𝓝 (1 / 2 : ℝ), HasDerivAt (deriv F) (g₂ z - g₂ (1 - z)) z := by
    have hderiv_eq : deriv F =ᶠ[𝓝 (1 / 2 : ℝ)] fun z => g₁ z + g₁ (1 - z) :=
      hF1.mono fun z hz => hz.deriv
    filter_upwards [hg2, hrefl_nhds.eventually hg2, hderiv_eq.eventually_nhds] with z hgz hgz' heq
    have hcomp : HasDerivAt (fun t => g₁ (1 - t)) (g₂ (1 - z) * -1) z :=
      hgz'.comp z (hd_refl z)
    have hsum : HasDerivAt (fun t => g₁ t + g₁ (1 - t)) (g₂ z - g₂ (1 - z)) z := by
      convert hgz.fun_add hcomp using 1; ring
    exact hsum.congr_of_eventuallyEq heq
  have hF3 : HasDerivAt (deriv (deriv F)) (2 * g₃_half) (1 / 2) := by
    have hderiv2_eq : deriv (deriv F) =ᶠ[𝓝 (1 / 2 : ℝ)] fun z => g₂ z - g₂ (1 - z) :=
      hF2.mono fun z hz => hz.deriv
    have hg3' : HasDerivAt g₂ g₃_half (1 - 1 / 2) := by rw [h12]; exact hg3
    have hcomp : HasDerivAt (fun t => g₂ (1 - t)) (-g₃_half) (1 / 2) := by
      have hc : HasDerivAt (fun t => g₂ (1 - t)) (g₃_half * -1) (1 / 2) :=
        hg3'.comp (1 / 2) (hd_refl (1 / 2))
      convert hc using 1; ring
    have hdiff : HasDerivAt (fun t => g₂ t - g₂ (1 - t)) (2 * g₃_half) (1 / 2) := by
      convert hg3.fun_sub hcomp using 1; ring
    exact hdiff.congr_of_eventuallyEq hderiv2_eq
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hr1 : (1 / 2 : ℝ) ^ (a - 1) = 2 * (1 / 2 : ℝ) ^ a := by
    simpa using rpow_half_shift a 1
  have hr2 : (1 / 2 : ℝ) ^ (a - 2) = 4 * (1 / 2 : ℝ) ^ a := by
    have := rpow_half_shift a 2; norm_num at this; exact this
  have hr3 : (1 / 2 : ℝ) ^ (a - 3) = 8 * (1 / 2 : ℝ) ^ a := by
    have := rpow_half_shift a 3; norm_num at this; exact this
  obtain ⟨hk2, hk3⟩ := casimir_ode_derivs_at_half B
  refine ⟨?_, ?_, ?_⟩
  · rw [hF1.self_of_nhds.deriv, h12]
    dsimp only [g₁]
    rw [h12, hr1, ← two_mul_rpow_half a]; ring
  · rw [hF2.self_of_nhds.deriv, h12]; ring
  · rw [hF3.deriv]
    dsimp only [g₃_half]
    rw [hk2, hk3, hr1, hr2, hr3, ← two_mul_rpow_half a]; ring

/-- The identity block `k_id(z) = 1` satisfies `CasimirBlockNearHalf 0 (fun _ => 1)`. -/
def identityCasimirBlock : CasimirBlockNearHalf 0 (fun _ => 1) where
  k₁ := fun _ => 0
  k₂ := fun _ => 0
  k₃ := 0
  hd₁ := Eventually.of_forall fun z => hasDerivAt_const z (1 : ℝ)
  hd₂ := Eventually.of_forall fun z => hasDerivAt_const z (0 : ℝ)
  hd₃ := hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ)
  ode := Eventually.of_forall fun _ => by ring

/-- Exact identity-block crossing derivatives at `z = 1/2`:
`F₁^{id} = 2^(1-a) (-2 a)` and `F₃^{id} = 2^(1-a) · 8 a (a - 1) (2 - a)`. -/
theorem identity_crossing_F1_F3 (a : ℝ) :
    deriv (crossingFn a (fun _ => 1)) (1 / 2) = 2 ^ (1 - a) * (-2 * a) ∧
    deriv (deriv (deriv (crossingFn a (fun _ => 1)))) (1 / 2) =
      2 ^ (1 - a) * (8 * a * (a - 1) * (2 - a)) := by
  have h := casimir_crossing_F1_F3_exact (a := a) identityCasimirBlock
  dsimp only [identityCasimirBlock] at h
  exact ⟨by convert h.1 using 1; ring, by convert h.2.2 using 1; ring⟩

end CasimirCrossing

/-! ## D. Continuous Universal Positivity & Certified Rational Dual-Functional Exclusion Bounds -/

section DualCertificates

/-- Normalized action `2^(a - 1) (α₁ F'(1/2) + α₃ F'''(1/2))` of a two-derivative bootstrap
functional `(α₁, α₃)` on a Casimir block of dimension `Δ` with `k0 = k(1/2)`, `k1 = k'(1/2)`. -/
def casimirDualVal (α₁ α₃ a Δ k0 k1 : ℝ) : ℝ :=
  α₁ * (k1 - 2 * a * k0) +
    α₃ * ((8 * (Δ * (Δ - 1)) + 12 * a ^ 2 - 24 * a + 8) * k1 -
      (48 * a * (Δ * (Δ - 1)) + 8 * a * (a - 1) * (a - 2)) * k0)

/-- Exact correspondence between `casimirDualVal` and the actual derivative functional
`α₁ F'(1/2) + α₃ F'''(1/2)` of a `CasimirBlockNearHalf`. -/
theorem casimirDualVal_eq_deriv_functional {α₁ α₃ a Δ : ℝ} {k : ℝ → ℝ}
    (B : CasimirBlockNearHalf Δ k) :
    α₁ * deriv (crossingFn a k) (1 / 2) +
        α₃ * deriv (deriv (deriv (crossingFn a k))) (1 / 2) =
      2 ^ (1 - a) * casimirDualVal α₁ α₃ a Δ (k (1 / 2)) (B.k₁ (1 / 2)) := by
  have h := casimir_crossing_F1_F3_exact (a := a) B
  rw [h.1, h.2.2]
  unfold casimirDualVal; ring

/-- **Certified continuous positivity at the 3D Ising external dimension `Δ_σ = 51815 / 100000`:**
with the exact rational dual functional `(α₁, α₃) = (139 / 1000, 1)`,
1. the identity block (`Δ = 0, k0 = 1, k1 = 0`) evaluates strictly positively, and
2. **every** real dimension `Δ ≥ 252 / 100` with `k0 > 0` and `k1 ≥ 2 √2 Δ k0` evaluates strictly
   positively (`> 0`). -/
theorem ising3d_dual_continuous_positivity :
    let a : ℝ := 10363 / 10000
    0 < casimirDualVal (139 / 1000) 1 a 0 1 0 ∧
    ∀ {Δ k0 k1 : ℝ}, (252 : ℝ) / 100 ≤ Δ → 0 < k0 →
      2 * Real.sqrt 2 * Δ * k0 ≤ k1 →
      0 < casimirDualVal (139 / 1000) 1 a Δ k0 k1 := by
  intro a
  constructor
  · unfold casimirDualVal; dsimp only [a]; norm_num
  · intro Δ k0 k1 hΔ hk0 hk1
    set s : ℝ := Δ - 252 / 100
    have hs : 0 ≤ s := sub_nonneg.mpr hΔ
    have hΔ_eq : Δ = 252 / 100 + s := by ring
    have hrc : (2828 : ℝ) / 1000 * Δ * k0 ≤ k1 := by
      have h1 : (2828 : ℝ) / 1000 * Δ ≤ 2 * Real.sqrt 2 * Δ :=
        mul_le_mul_of_nonneg_right two_mul_sqrt_two_gt.le (by linarith)
      exact (mul_le_mul_of_nonneg_right h1 hk0.le).trans hk1
    have hA_pos : 0 < (139 / 1000 : ℝ) +
        (8 * (Δ * (Δ - 1)) + 12 * a ^ 2 - 24 * a + 8) := by
      rw [hΔ_eq]; dsimp only [a]
      have : (139 / 1000 : ℝ) +
          (8 * ((252 / 100 + s) * (252 / 100 + s - 1)) +
            12 * (10363 / 10000) ^ 2 - 24 * (10363 / 10000) + 8) =
          669950307 / 25000000 + 808 / 25 * s + 8 * s ^ 2 := by ring
      rw [this]; positivity
    have hlin : ((139 / 1000 : ℝ) + (8 * (Δ * (Δ - 1)) + 12 * a ^ 2 - 24 * a + 8)) *
        ((2828 / 1000) * Δ * k0) ≤
        ((139 / 1000 : ℝ) + (8 * (Δ * (Δ - 1)) + 12 * a ^ 2 - 24 * a + 8)) * k1 :=
      mul_le_mul_of_nonneg_left hrc hA_pos.le
    have hP_pos : 0 < (((139 / 1000 : ℝ) + (8 * (Δ * (Δ - 1)) + 12 * a ^ 2 - 24 * a + 8)) *
          ((2828 / 1000) * Δ) -
          ((139 / 1000) * (2 * a) +
            (48 * a * (Δ * (Δ - 1)) + 8 * a * (a - 1) * (a - 2)))) := by
      rw [hΔ_eq]; dsimp only [a]
      have : (((139 / 1000 : ℝ) +
            (8 * ((252 / 100 + s) * (252 / 100 + s - 1)) +
              12 * (10363 / 10000) ^ 2 - 24 * (10363 / 10000) + 8)) *
            ((2828 / 1000) * (252 / 100 + s)) -
            ((139 / 1000) * (2 * (10363 / 10000)) +
              (48 * (10363 / 10000) * ((252 / 100 + s) * (252 / 100 + s - 1)) +
                8 * (10363 / 10000) * (10363 / 10000 - 1) * (10363 / 10000 - 2)))) =
          278924610613 / 625000000000 + 657224387049 / 6250000000 * s +
            308347 / 3125 * s ^ 2 + 2828 / 125 * s ^ 3 := by ring
      rw [this]; positivity
    have hrewrite : casimirDualVal (139 / 1000) 1 a Δ k0 k1 =
        ((139 / 1000 : ℝ) + (8 * (Δ * (Δ - 1)) + 12 * a ^ 2 - 24 * a + 8)) * k1 -
        ((139 / 1000) * (2 * a) +
          (48 * a * (Δ * (Δ - 1)) + 8 * a * (a - 1) * (a - 2))) * k0 := by
      unfold casimirDualVal; ring
    rw [hrewrite]
    have hmul := mul_pos hP_pos hk0
    linarith

/-- **Certified uniform continuous positivity on `Δ_σ ∈ (1/2, 55/100]` (`η ∈ (0, 1/10]`):**
for every `a ∈ (1, 11/10]`, the pure `F₃` dual functional `(α₁, α₃) = (0, 1)` is strictly
positive on the identity block and strictly positive for **all** real `Δ ≥ 264 / 100`. -/
theorem uniform_F3_dual_continuous_positivity {a : ℝ} (ha1 : 1 < a) (ha2 : a ≤ 11 / 10) :
    0 < casimirDualVal 0 1 a 0 1 0 ∧
    ∀ {Δ k0 k1 : ℝ}, (264 : ℝ) / 100 ≤ Δ → 0 < k0 →
      2 * Real.sqrt 2 * Δ * k0 ≤ k1 →
      0 < casimirDualVal 0 1 a Δ k0 k1 := by
  constructor
  · unfold casimirDualVal
    have : (0 : ℝ) * (0 - 2 * a * 1) +
        1 * ((8 * (0 * (0 - 1)) + 12 * a ^ 2 - 24 * a + 8) * 0 -
          (48 * a * (0 * (0 - 1)) + 8 * a * (a - 1) * (a - 2)) * 1) =
        8 * a * (a - 1) * (2 - a) := by ring
    rw [this]
    have h1 : 0 < a := by linarith
    have h2 : 0 < a - 1 := by linarith
    have h3 : 0 < 2 - a := by linarith
    positivity
  · intro Δ k0 k1 hΔ hk0 hk1
    set s : ℝ := Δ - 264 / 100
    have hs : 0 ≤ s := sub_nonneg.mpr hΔ
    have hΔ_eq : Δ = 264 / 100 + s := by ring
    have hrc : (2828 : ℝ) / 1000 * Δ * k0 ≤ k1 := by
      have h1 : (2828 : ℝ) / 1000 * Δ ≤ 2 * Real.sqrt 2 * Δ :=
        mul_le_mul_of_nonneg_right two_mul_sqrt_two_gt.le (by linarith)
      exact (mul_le_mul_of_nonneg_right h1 hk0.le).trans hk1
    have hA_ge : 8 * (Δ * (Δ - 1)) - 4 ≤ 8 * (Δ * (Δ - 1)) + 12 * a ^ 2 - 24 * a + 8 := by
      have : (8 * (Δ * (Δ - 1)) + 12 * a ^ 2 - 24 * a + 8) - (8 * (Δ * (Δ - 1)) - 4) =
          12 * (a - 1) ^ 2 := by ring
      nlinarith [sq_nonneg (a - 1)]
    have hA_pos : 0 < 8 * (Δ * (Δ - 1)) + 12 * a ^ 2 - 24 * a + 8 := by
      have hlow : 0 < 8 * (Δ * (Δ - 1)) - 4 := by nlinarith
      linarith
    have hlin : (8 * (Δ * (Δ - 1)) + 12 * a ^ 2 - 24 * a + 8) * ((2828 / 1000) * Δ * k0) ≤
        (8 * (Δ * (Δ - 1)) + 12 * a ^ 2 - 24 * a + 8) * k1 :=
      mul_le_mul_of_nonneg_left hrc hA_pos.le
    have hQ_pos : 0 < (8 * (Δ * (Δ - 1)) - 4) * ((2828 / 1000) * Δ) -
        48 * (11 / 10 : ℝ) * (Δ * (Δ - 1)) := by
      rw [hΔ_eq]
      have : (8 * ((264 / 100 + s) * (264 / 100 + s - 1)) - 4) *
            ((2828 / 1000) * (264 / 100 + s)) -
            48 * (11 / 10 : ℝ) * ((264 / 100 + s) * (264 / 100 + s - 1)) =
          251988 / 1953125 + 9085154 / 78125 * s + 324244 / 3125 * s ^ 2 + 2828 / 125 * s ^ 3 := by
        ring
      rw [this]; positivity
    have hP_ge : (8 * (Δ * (Δ - 1)) - 4) * ((2828 / 1000) * Δ) -
          48 * (11 / 10 : ℝ) * (Δ * (Δ - 1)) ≤
        (8 * (Δ * (Δ - 1)) + 12 * a ^ 2 - 24 * a + 8) * ((2828 / 1000) * Δ) -
          (48 * a * (Δ * (Δ - 1)) + 8 * a * (a - 1) * (a - 2)) := by
      have hpos1 : 0 ≤ 12 * (a - 1) ^ 2 * ((2828 / 1000) * Δ) := by positivity
      have hpos2 : 0 ≤ 8 * a * (a - 1) * (2 - a) := by
        have : 0 < a := by linarith
        have : 0 < a - 1 := by linarith
        have : 0 < 2 - a := by linarith
        positivity
      have hpos3 : 0 ≤ 48 * (11 / 10 - a) * (Δ * (Δ - 1)) := by
        have : 0 ≤ 11 / 10 - a := by linarith
        have : 0 ≤ Δ * (Δ - 1) := by nlinarith
        positivity
      nlinarith
    have hP_pos : 0 < (8 * (Δ * (Δ - 1)) + 12 * a ^ 2 - 24 * a + 8) * ((2828 / 1000) * Δ) -
        (48 * a * (Δ * (Δ - 1)) + 8 * a * (a - 1) * (a - 2)) := lt_of_lt_of_le hQ_pos hP_ge
    have hmul := mul_pos hP_pos hk0
    unfold casimirDualVal
    linarith

/-- **General parametric `F₃` positivity across all `Δ_σ ∈ (1/2, 1)` (`a ∈ (1, 2)`):**
for every `a ∈ (1, 2)` and every real `Δ ≥ (5 / 2) * a` (i.e. `Δ ≥ 5 Δ_σ`), the pure `F₃`
functional is strictly positive on both the identity block and the block at `Δ`. -/
theorem general_F3_dual_continuous_positivity {a : ℝ} (ha1 : 1 < a) (ha2 : a < 2) :
    0 < casimirDualVal 0 1 a 0 1 0 ∧
    ∀ {Δ k0 k1 : ℝ}, (5 / 2 : ℝ) * a ≤ Δ → 0 < k0 →
      2 * Real.sqrt 2 * Δ * k0 ≤ k1 →
      0 < casimirDualVal 0 1 a Δ k0 k1 := by
  constructor
  · unfold casimirDualVal
    have : (0 : ℝ) * (0 - 2 * a * 1) +
        1 * ((8 * (0 * (0 - 1)) + 12 * a ^ 2 - 24 * a + 8) * 0 -
          (48 * a * (0 * (0 - 1)) + 8 * a * (a - 1) * (a - 2)) * 1) =
        8 * a * (a - 1) * (2 - a) := by ring
    rw [this]
    have h1 : 0 < a := by linarith
    have h2 : 0 < a - 1 := by linarith
    have h3 : 0 < 2 - a := by linarith
    positivity
  · intro Δ k0 k1 hΔ hk0 hk1
    have hΔ_ge : (5 / 2 : ℝ) < Δ := by linarith
    have hrc : (2828 : ℝ) / 1000 * Δ * k0 ≤ k1 := by
      have h1 : (2828 : ℝ) / 1000 * Δ ≤ 2 * Real.sqrt 2 * Δ :=
        mul_le_mul_of_nonneg_right two_mul_sqrt_two_gt.le (by linarith)
      exact (mul_le_mul_of_nonneg_right h1 hk0.le).trans hk1
    have hA_pos : 0 < 8 * (Δ * (Δ - 1)) + 12 * a ^ 2 - 24 * a + 8 := by
      nlinarith [sq_nonneg (a - 1)]
    have hlin : (8 * (Δ * (Δ - 1)) + 12 * a ^ 2 - 24 * a + 8) * ((2828 / 1000) * Δ * k0) ≤
        (8 * (Δ * (Δ - 1)) + 12 * a ^ 2 - 24 * a + 8) * k1 :=
      mul_le_mul_of_nonneg_left hrc hA_pos.le
    have hQ_pos : 0 < (8 * (Δ * (Δ - 1)) - 4) * ((2828 / 1000) * Δ) -
        48 * a * (Δ * (Δ - 1)) := by
      have hfac : (8 * (Δ * (Δ - 1)) - 4) * ((2828 / 1000) * Δ) - 48 * a * (Δ * (Δ - 1)) =
          Δ * ((Δ - 1) * ((22624 / 1000) * Δ - 48 * a) - 11312 / 1000) := by ring
      rw [hfac]
      have h1 : (856 / 100 : ℝ) < (22624 / 1000) * Δ - 48 * a := by linarith
      have h2 : (3 / 2 : ℝ) < Δ - 1 := by linarith
      have h3 : 0 < (Δ - 1) * ((22624 / 1000) * Δ - 48 * a) - 11312 / 1000 := by nlinarith
      exact mul_pos (by linarith) h3
    have hP_ge : (8 * (Δ * (Δ - 1)) - 4) * ((2828 / 1000) * Δ) - 48 * a * (Δ * (Δ - 1)) ≤
        (8 * (Δ * (Δ - 1)) + 12 * a ^ 2 - 24 * a + 8) * ((2828 / 1000) * Δ) -
          (48 * a * (Δ * (Δ - 1)) + 8 * a * (a - 1) * (a - 2)) := by
      have hpos1 : 0 ≤ 12 * (a - 1) ^ 2 * ((2828 / 1000) * Δ) := by positivity
      have hpos2 : 0 ≤ 8 * a * (a - 1) * (2 - a) := by
        have : 0 < a := by linarith
        have : 0 < a - 1 := by linarith
        have : 0 < 2 - a := by linarith
        positivity
      nlinarith
    have hP_pos : 0 < (8 * (Δ * (Δ - 1)) + 12 * a ^ 2 - 24 * a + 8) * ((2828 / 1000) * Δ) -
        (48 * a * (Δ * (Δ - 1)) + 8 * a * (a - 1) * (a - 2)) := lt_of_lt_of_le hQ_pos hP_ge
    have hmul := mul_pos hP_pos hk0
    unfold casimirDualVal
    linarith

/-- A unitary crossing-symmetric spectrum of `SL(2, ℝ)` radial Casimir blocks at external
dimension `Δ_σ` (`a = 2 Δ_σ`), satisfying the exact crossing sum rule for `F'(1/2)` and
`F'''(1/2)`. -/
structure UnitaryCasimirCrossingSpectrum (Δσ : ℝ) (ι : Type*) where
  p : ι → ℝ
  Δ : ι → ℝ
  k : ι → ℝ → ℝ
  block : ∀ i, CasimirBlockNearHalf (Δ i) (k i)
  hp : ∀ i, 0 ≤ p i
  hk_pos : ∀ i, 0 < k i (1 / 2)
  hrad : ∀ i, 2 * Real.sqrt 2 * Δ i * k i (1 / 2) ≤ (block i).k₁ (1 / 2)
  hsumm₁ : Summable (fun i => p i * deriv (crossingFn (2 * Δσ) (k i)) (1 / 2))
  hsumm₃ : Summable (fun i =>
    p i * deriv (deriv (deriv (crossingFn (2 * Δσ) (k i)))) (1 / 2))
  hcross₁ : deriv (crossingFn (2 * Δσ) (fun _ => 1)) (1 / 2) +
    ∑' i, p i * deriv (crossingFn (2 * Δσ) (k i)) (1 / 2) = 0
  hcross₃ : deriv (deriv (deriv (crossingFn (2 * Δσ) (fun _ => 1)))) (1 / 2) +
    ∑' i, p i * deriv (deriv (deriv (crossingFn (2 * Δσ) (k i)))) (1 / 2) = 0

private lemma exclusion_from_dual_positivity {ι : Type*} {Δσ α₁ α₃ : ℝ}
    (S : UnitaryCasimirCrossingSpectrum Δσ ι)
    (hid : 0 < casimirDualVal α₁ α₃ (2 * Δσ) 0 1 0)
    (hspec : ∀ i,
      0 ≤ casimirDualVal α₁ α₃ (2 * Δσ) (S.Δ i) (S.k i (1 / 2)) ((S.block i).k₁ (1 / 2))) :
    False := by
  let V : ι → Fin 2 → ℝ := fun i m =>
    if m = 0 then deriv (crossingFn (2 * Δσ) (S.k i)) (1 / 2)
    else deriv (deriv (deriv (crossingFn (2 * Δσ) (S.k i)))) (1 / 2)
  let Vid : Fin 2 → ℝ := fun m =>
    if m = 0 then deriv (crossingFn (2 * Δσ) (fun _ => 1)) (1 / 2)
    else deriv (deriv (deriv (crossingFn (2 * Δσ) (fun _ => 1)))) (1 / 2)
  let α : Fin 2 → ℝ := fun m => if m = 0 then α₁ else α₃
  have h2pow : 0 < (2 : ℝ) ^ (1 - 2 * Δσ) := Real.rpow_pos_of_pos (by norm_num) _
  refine bootstrap_exclusion_tsum S.p V Vid α S.hp ?_ ?_ ?_ ?_
  · intro m
    fin_cases m
    · simpa [V] using S.hsumm₁
    · simpa [V] using S.hsumm₃
  · intro m
    fin_cases m
    · simpa [V, Vid] using S.hcross₁
    · simpa [V, Vid] using S.hcross₃
  · have hsum : (∑ m : Fin 2, α m * Vid m) =
        2 ^ (1 - 2 * Δσ) * casimirDualVal α₁ α₃ (2 * Δσ) 0 1 0 := by
      rw [Fin.sum_univ_two]
      simpa [α, Vid, identityCasimirBlock] using casimirDualVal_eq_deriv_functional
        (α₁ := α₁) (α₃ := α₃) (a := 2 * Δσ) identityCasimirBlock
    rw [hsum]
    exact mul_pos h2pow hid
  · intro i
    have hsum : (∑ m : Fin 2, α m * V i m) =
        2 ^ (1 - 2 * Δσ) *
          casimirDualVal α₁ α₃ (2 * Δσ) (S.Δ i) (S.k i (1 / 2)) ((S.block i).k₁ (1 / 2)) := by
      rw [Fin.sum_univ_two]
      simpa [α, V] using casimirDualVal_eq_deriv_functional
        (α₁ := α₁) (α₃ := α₃) (a := 2 * Δσ) (S.block i)
    rw [hsum]
    exact mul_nonneg h2pow.le (hspec i)

/-- **Certified 3D Ising Conformal Bootstrap Gap & Correlation-Length Exponent Bound:**
in any unitary radial Casimir crossing spectrum at `Δ_σ = 51815 / 100000` (`η = 363 / 10000`),
there exists a non-identity primary operator `i` with scaling dimension `Δ_i < 252 / 100 < 3`,
whence the 3D scaling-relation exponent `ν = 1 / (3 - Δ_i)` satisfies `ν < 25 / 12`. -/
theorem bootstrap_3d_ising_gap_and_nu_bound {ι : Type*}
    (S : UnitaryCasimirCrossingSpectrum (51815 / 100000) ι) :
    ∃ i : ι, S.Δ i < 252 / 100 ∧ (1 : ℝ) / (3 - S.Δ i) < 25 / 12 := by
  have hcert := ising3d_dual_continuous_positivity
  have ha : (2 : ℝ) * (51815 / 100000) = 10363 / 10000 := by norm_num
  have hex : ∃ i : ι, S.Δ i < 252 / 100 := by
    by_contra hall
    push Not at hall
    exact exclusion_from_dual_positivity S (α₁ := 139 / 1000) (α₃ := 1)
      (by simpa only [ha] using hcert.1)
      (fun i => by
        rw [ha]
        exact (hcert.2 (hall i) (S.hk_pos i) (S.hrad i)).le)
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, ?_⟩
  have hden : (48 : ℝ) / 100 < 3 - S.Δ i := by linarith
  have hden_pos : 0 < 3 - S.Δ i := by linarith
  rw [div_lt_iff₀ hden_pos]
  linarith

/-- **Uniform Parametric Conformal Bootstrap Bound across `Δ_σ ∈ (1/2, 55/100]` (`η ∈ (0, 1/10]`):**
for every `Δ_σ ∈ (1/2, 55/100]` and every unitary radial Casimir crossing spectrum at `Δ_σ`,
there exists a primary operator `i` with `Δ_i < 264 / 100 < 3` and
`ν = 1 / (3 - Δ_i) < 25 / 9`. -/
theorem bootstrap_uniform_gap_and_nu_bound {ι : Type*} {Δσ : ℝ}
    (hlo : 1 / 2 < Δσ) (hhi : Δσ ≤ 55 / 100)
    (S : UnitaryCasimirCrossingSpectrum Δσ ι) :
    ∃ i : ι, S.Δ i < 264 / 100 ∧ (1 : ℝ) / (3 - S.Δ i) < 25 / 9 := by
  have hcert := uniform_F3_dual_continuous_positivity (a := 2 * Δσ) (by linarith) (by linarith)
  have hex : ∃ i : ι, S.Δ i < 264 / 100 := by
    by_contra hall
    push Not at hall
    exact exclusion_from_dual_positivity S (α₁ := 0) (α₃ := 1) hcert.1
      (fun i => (hcert.2 (hall i) (S.hk_pos i) (S.hrad i)).le)
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, ?_⟩
  have hden : (36 : ℝ) / 100 < 3 - S.Δ i := by linarith
  have hden_pos : 0 < 3 - S.Δ i := by linarith
  rw [div_lt_iff₀ hden_pos]
  linarith

/-- **General Conformal Bootstrap Gap Bound across all `Δ_σ ∈ (1/2, 1)` (`η ∈ (0, 1)`):**
for every `Δ_σ ∈ (1/2, 1)` and every unitary radial Casimir crossing spectrum at `Δ_σ`,
there exists a primary operator `i` with `Δ_i < 5 * Δ_σ`. -/
theorem bootstrap_general_gap_bound {ι : Type*} {Δσ : ℝ}
    (hlo : 1 / 2 < Δσ) (hhi : Δσ < 1)
    (S : UnitaryCasimirCrossingSpectrum Δσ ι) :
    ∃ i : ι, S.Δ i < 5 * Δσ := by
  have hcert := general_F3_dual_continuous_positivity (a := 2 * Δσ) (by linarith) (by linarith)
  by_contra hall
  push Not at hall
  refine exclusion_from_dual_positivity S (α₁ := 0) (α₃ := 1) hcert.1 (fun i => ?_)
  have hi : (5 / 2 : ℝ) * (2 * Δσ) ≤ S.Δ i := by linarith [hall i]
  exact (hcert.2 hi (S.hk_pos i) (S.hrad i)).le

end DualCertificates

/-! ## E. Exact 3D CFT Scaling-Dimension Dictionary and 3D Ising Island Verification -/

section CFTDictionary

/-- Exact 3D CFT-to-critical-exponent dictionary from `(Δ_σ, Δ_ε)` (`Δ_σ > 0`, `Δ_ε < 3`):
`η = 2 Δ_σ - 1`, `ν = 1 / (3 - Δ_ε)`, `α = 2 - 3 ν`, `β = Δ_σ ν`, `γ = (3 - 2 Δ_σ) ν`,
`δ = (3 - Δ_σ) / Δ_σ`, satisfying all four 3D hyperscaling identities identically. -/
theorem cft_3d_scaling_dictionary (Δσ Δε : ℝ) (hσ : Δσ ≠ 0) (hε : Δε < 3) :
    let η := 2 * Δσ - 1
    let ν := 1 / (3 - Δε)
    let α := 2 - 3 * ν
    let β := Δσ * ν
    let γ := (3 - 2 * Δσ) * ν
    let δ := (3 - Δσ) / Δσ
    0 < ν ∧
    β = (1 + η) * ν / 2 ∧
    γ = (2 - η) * ν ∧
    δ = (5 - η) / (1 + η) ∧
    α + 2 * β + γ = 2 ∧
    γ = β * (δ - 1) ∧
    2 - α = 3 * ν := by
  intro η ν α β γ δ
  have h3 : 0 < 3 - Δε := sub_pos.mpr hε
  have h1η : 1 + η = 2 * Δσ := by dsimp only [η]; ring
  refine ⟨by dsimp only [ν]; positivity,
    by dsimp only [β, η]; ring,
    by dsimp only [γ, η]; ring,
    ?_,
    by dsimp only [α, β, γ]; ring,
    ?_,
    by dsimp only [α]; ring⟩
  · dsimp only [δ, η]
    have h2σ : 2 * Δσ ≠ 0 := mul_ne_zero two_ne_zero hσ
    field_simp [hσ, h2σ]; ring
  · dsimp only [γ, β, δ]
    field_simp [hσ]; ring

/-- Certified rational verification of the 3D Ising conformal bootstrap island exponents
(Kos–Poland–Simmons-Duffin–Vichi 2016) at `(Δ_σ, Δ_ε) = (5181489 / 10^7, 1412625 / 10^6)`,
together with consistency `β < 1 / 2` with the unconditional 3D lattice mean-field bound. -/
theorem ising3d_cft_island_exponents_certified :
    let Δσ : ℚ := 5181489 / 10000000
    let Δε : ℚ := 1412625 / 1000000
    let η := 2 * Δσ - 1
    let ν := 1 / (3 - Δε)
    let α := 2 - 3 * ν
    let β := Δσ * ν
    let γ := (3 - 2 * Δσ) * ν
    let δ := (3 - Δσ) / Δσ
    (362978 : ℚ) / 10000000 = η ∧
    ((62997 : ℚ) / 100000 < ν ∧ ν < 62998 / 100000) ∧
    ((11008 : ℚ) / 100000 < α ∧ α < 11009 / 100000) ∧
    ((32641 : ℚ) / 100000 < β ∧ β < 32642 / 100000 ∧ β < 1 / 2) ∧
    ((123707 : ℚ) / 100000 < γ ∧ γ < 123708 / 100000) ∧
    ((47898 : ℚ) / 10000 < δ ∧ δ < 47899 / 10000) := by
  norm_num

end CFTDictionary

end Bootstrap
end Criticality
end Ising
end StatMech
