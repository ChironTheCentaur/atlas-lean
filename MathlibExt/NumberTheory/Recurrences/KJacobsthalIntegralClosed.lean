/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.NumberTheory.Recurrences.KJacobsthal
import MathlibExt.NumberTheory.Recurrences.KJacobsthalIntegralCompanionKJacobsthalMulEqIntegral
import MathlibExt.NumberTheory.Recurrences.LucasBinetFormula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integral representations of k-Jacobsthal and k-Jacobsthal-Lucas numbers

We prove the Binet-type identities, addition formulas, and integral representations for the
`k`-Jacobsthal numbers `J_{k,n} = lucasU (kJacobsthalParams k) n` and `k`-Jacobsthal-Lucas numbers
`j_{k,n} = lucasV (kJacobsthalParams k) n`, together with their `k = 1` Jacobsthal specializations,
from Nilsrakoo and Nilsrakoo, *INTEGERS* 25 (2025), Article A74.

All integral formulas are obtained by specializing `companionKJacobsthal_mul_eq_integral` to
appropriate initial values `(a, b)`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- `J[k, n]` is the real cast of `J_{k,n} = lucasU (kJacobsthalParams k) n`. -/
local notation "J[" k ", " n "]" => (lucasU (kJacobsthalParams k) n : ℝ)
/-- `jL[k, n]` is the real cast of `j_{k,n} = lucasV (kJacobsthalParams k) n`. -/
local notation "jL[" k ", " n "]" => (lucasV (kJacobsthalParams k) n : ℝ)
/-- `Δ[k] = √(k² + 8)`. -/
local notation "Δ[" k "]" => Real.sqrt ((k : ℝ) ^ 2 + 8)

private theorem kJacobsthal_binet_setup (k : ℕ) :
    let α := ((k : ℝ) + Δ[k]) / 2
    let β := ((k : ℝ) - Δ[k]) / 2
    (∀ m : ℕ, J[k, m] = (α ^ m - β ^ m) / (α - β) ∧ jL[k, m] = α ^ m + β ^ m) ∧
      α - β = Δ[k] ∧ α * β = -2 ∧ 0 < α ∧ 0 < Δ[k] := by
  dsimp only
  set α := ((k : ℝ) + Δ[k]) / 2
  set β := ((k : ℝ) - Δ[k]) / 2
  have hΔ : 0 < Δ[k] := Real.sqrt_pos.2 (by positivity)
  have hα : 0 < α := by dsimp [α]; positivity
  have hβα : β < α := by dsimp [α, β]; linarith
  have hsub : α - β = Δ[k] := by dsimp [α, β]; ring
  have hsum : α + β = ((kJacobsthalParams k).p : ℝ) := by
    simp [α, β, kJacobsthalParams]
    ring
  have hprod_val : α * β = -2 := by
    dsimp [α, β]
    nlinarith [Real.sq_sqrt (show 0 ≤ (k : ℝ) ^ 2 + 8 by positivity)]
  have hprod : α * β = ((kJacobsthalParams k).q : ℝ) := by
    simpa [kJacobsthalParams] using hprod_val
  have hbinet := (lucas_binet_formulas_of_field (kJacobsthalParams k) α β hsum hprod).1 hβα.ne'
  exact ⟨hbinet, hsub, hprod_val, hα, hΔ⟩

private theorem delta_one : Real.sqrt (((1 : ℕ) : ℝ) ^ 2 + 8) = 3 := by
  rw [show ((1 : ℕ) : ℝ) ^ 2 + 8 = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem companionKJacobsthal_lucasU_shift (k r m : ℕ) :
    companionKJacobsthal k
        (lucasU (kJacobsthalParams k) r) (lucasU (kJacobsthalParams k) (r + 1)) m =
      lucasU (kJacobsthalParams k) (m + r) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [companionKJacobsthal]
  | one => simp [companionKJacobsthal, Nat.add_comm]
  | more m ih1 ih2 =>
    rw [companionKJacobsthal_add_two, ih1, ih2]
    have h1 : m + 2 + r = (m + r) + 2 := by omega
    have h2 : m + 1 + r = (m + r) + 1 := by omega
    rw [h1, h2, lucasU_add_two]
    simp [kJacobsthalParams]

private theorem companionKJacobsthal_lucasV_shift (k r m : ℕ) :
    companionKJacobsthal k
        (lucasV (kJacobsthalParams k) r) (lucasV (kJacobsthalParams k) (r + 1)) m =
      lucasV (kJacobsthalParams k) (m + r) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [companionKJacobsthal]
  | one => simp [companionKJacobsthal, Nat.add_comm]
  | more m ih1 ih2 =>
    rw [companionKJacobsthal_add_two, ih1, ih2]
    have h1 : m + 2 + r = (m + r) + 2 := by omega
    have h2 : m + 1 + r = (m + r) + 1 := by omega
    rw [h1, h2]
    have hV : lucasV (kJacobsthalParams k) ((m + r) + 2) =
        (kJacobsthalParams k).p * lucasV (kJacobsthalParams k) ((m + r) + 1) -
          (kJacobsthalParams k).q * lucasV (kJacobsthalParams k) (m + r) := rfl
    rw [hV]
    simp [kJacobsthalParams]

/-- **Binet-type identities for k-Jacobsthal numbers.** Let $k$ and $n$ be natural numbers, let
$J_{k,n} = U_n(k, -2)$ and $j_{k,n} = V_n(k, -2)$ be the $k$-Jacobsthal and
$k$-Jacobsthal–Lucas numbers, and let $\Delta_k = \sqrt{k^2 + 8}$ and $\sigma_k = (k + \Delta_k)/2$.
Then, in $\mathbb{R}$, $j_{k,n} + \Delta_k J_{k,n} = 2\sigma_k^n$ and
$j_{k,n} - \Delta_k J_{k,n} = 2(-2)^n / \sigma_k^n$, and, in $\mathbb{Z}$,
$j_{k,n}^2 - (k^2 + 8) J_{k,n}^2 = (-2)^{n+2}$.

Source: Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
k-Jacobsthal-Lucas Numbers*, INTEGERS 25 (2025), Article A74,
Lemma 1 (`integers-2025-A74-lem-1`). -/
public theorem kJacobsthal_binet_identities (k n : ℕ) :
    jL[k, n] + Δ[k] * J[k, n] = 2 * ((k + Δ[k]) / 2) ^ n ∧
      jL[k, n] - Δ[k] * J[k, n] = 2 * (-2) ^ n / ((k + Δ[k]) / 2) ^ n ∧
      lucasV (kJacobsthalParams k) n ^ 2 - ((k : ℤ) ^ 2 + 8) * lucasU (kJacobsthalParams k) n ^ 2 =
        (-2) ^ (n + 2) := by
  obtain ⟨hbinet, hsub, hprod, hα, hΔ⟩ := kJacobsthal_binet_setup k
  set α := ((k : ℝ) + Δ[k]) / 2
  set β := ((k : ℝ) - Δ[k]) / 2
  have hΔ_ne : Δ[k] ≠ 0 := hΔ.ne'
  have hα_ne : α ≠ 0 := hα.ne'
  have h1 : jL[k, n] + Δ[k] * J[k, n] = 2 * α ^ n := by
    rw [(hbinet n).1, (hbinet n).2, hsub]
    field_simp
    ring
  have hβ_eq : β = -2 / α := by
    rw [eq_div_iff hα_ne]
    linarith
  have h2 : jL[k, n] - Δ[k] * J[k, n] = 2 * (-2) ^ n / α ^ n := by
    have hm : jL[k, n] - Δ[k] * J[k, n] = 2 * β ^ n := by
      rw [(hbinet n).1, (hbinet n).2, hsub]
      field_simp
      ring
    rw [hm, hβ_eq, div_pow, mul_div_assoc]
  refine ⟨h1, h2, ?_⟩
  apply Int.cast_injective (α := ℝ)
  have hsq : Δ[k] ^ 2 = (k : ℝ) ^ 2 + 8 := Real.sq_sqrt (by positivity)
  have hmul : (jL[k, n] + Δ[k] * J[k, n]) * (jL[k, n] - Δ[k] * J[k, n]) =
      (2 * α ^ n) * (2 * (-2) ^ n / α ^ n) := by rw [h1, h2]
  have hαn : α ^ n ≠ 0 := pow_ne_zero n hα_ne
  push_cast
  rw [← hsq, pow_add]
  have hrhs : (2 * α ^ n) * (2 * (-2 : ℝ) ^ n / α ^ n) = (-2 : ℝ) ^ n * (-2) ^ 2 := by
    field_simp
  linarith [hmul, hrhs]

/-- **Addition formulas for k-Jacobsthal numbers.** Let $k$, $m$ and $n$ be natural numbers and
let $J_{k,n} = U_n(k, -2)$ and $j_{k,n} = V_n(k, -2)$ be the $k$-Jacobsthal and
$k$-Jacobsthal–Lucas numbers. Then $2J_{k,m+n} = J_{k,m} j_{k,n} + J_{k,n} j_{k,m}$ and
$2j_{k,m+n} = j_{k,m} j_{k,n} + (k^2 + 8) J_{k,m} J_{k,n}$.

Source: Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
k-Jacobsthal-Lucas Numbers*, INTEGERS 25 (2025), Article A74,
Lemma 2 (`integers-2025-A74-lem-2`). -/
public theorem kJacobsthal_add_formulas (k m n : ℕ) :
    2 * lucasU (kJacobsthalParams k) (m + n) =
        lucasU (kJacobsthalParams k) m * lucasV (kJacobsthalParams k) n +
          lucasU (kJacobsthalParams k) n * lucasV (kJacobsthalParams k) m ∧
      2 * lucasV (kJacobsthalParams k) (m + n) =
        lucasV (kJacobsthalParams k) m * lucasV (kJacobsthalParams k) n +
          ((k : ℤ) ^ 2 + 8) * lucasU (kJacobsthalParams k) m * lucasU (kJacobsthalParams k) n := by
  obtain ⟨hbinet, hsub, _, _, hΔ⟩ := kJacobsthal_binet_setup k
  have hΔ_ne : Δ[k] ≠ 0 := hΔ.ne'
  have hsq : Δ[k] ^ 2 = (k : ℝ) ^ 2 + 8 := Real.sq_sqrt (by positivity)
  constructor
  · apply Int.cast_injective (α := ℝ)
    push_cast
    rw [(hbinet (m + n)).1, (hbinet m).1, (hbinet n).2, (hbinet n).1, (hbinet m).2, hsub,
      pow_add, pow_add]
    field_simp
    ring
  · apply Int.cast_injective (α := ℝ)
    push_cast
    rw [(hbinet (m + n)).2, (hbinet m).2, (hbinet n).2, (hbinet m).1, (hbinet n).1, hsub,
      pow_add, pow_add]
    field_simp
    rw [hsq]
    ring

/-- **Integral representation of k-Jacobsthal numbers at multiples.** Let $k$, $\ell$ and $n$ be
natural numbers, let $J_{k,n} = U_n(k, -2)$ and $j_{k,n} = V_n(k, -2)$ be the $k$-Jacobsthal and
$k$-Jacobsthal–Lucas numbers, and let $\Delta_k = \sqrt{k^2 + 8}$. Then
$$J_{k,\ell n} = \frac{n J_{k,\ell}}{2^n} \int_{-1}^{1}
(j_{k,\ell} + \Delta_k J_{k,\ell} x)^{n-1} \, dx.$$
Here $n - 1$ is an integer exponent, so for $n = 0$ the power is a reciprocal.

Source: Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
k-Jacobsthal-Lucas Numbers*, INTEGERS 25 (2025), Article A74,
Theorem 1 (`integers-2025-A74-thm-1`). -/
public theorem lucasU_kJacobsthal_mul_eq_integral (k ℓ n : ℕ) :
    (lucasU (kJacobsthalParams k) (ℓ * n) : ℝ) =
      n * J[k, ℓ] / 2 ^ n *
        ∫ x in (-1 : ℝ)..1, (jL[k, ℓ] + Δ[k] * J[k, ℓ] * x) ^ ((n : ℤ) - 1) := by
  have h := companionKJacobsthal_mul_eq_integral k ℓ n 0 1
  rw [companionKJacobsthal_zero_one] at h
  rw [h]
  have hcongr :
      (∫ x in (-1 : ℝ)..1,
          (((0 : ℤ) : ℝ) * jL[k, ℓ] + (2 * ((1 : ℤ) : ℝ) - ((0 : ℤ) : ℝ) * (k : ℝ)) * (n : ℝ) *
              J[k, ℓ] +
            ((0 : ℤ) : ℝ) * ((n : ℝ) + 1) * Δ[k] * J[k, ℓ] * x) *
            (jL[k, ℓ] + Δ[k] * J[k, ℓ] * x) ^ ((n : ℤ) - 1)) =
        ∫ x in (-1 : ℝ)..1,
          (2 * (n : ℝ) * J[k, ℓ]) * (jL[k, ℓ] + Δ[k] * J[k, ℓ] * x) ^ ((n : ℤ) - 1) := by
    apply intervalIntegral.integral_congr
    intro x _
    push_cast
    ring
  rw [hcongr, intervalIntegral.integral_const_mul, pow_succ]
  ring

/-- **Integral representation of even- and odd-indexed k-Jacobsthal numbers.** Let $k$ and $n$
be natural numbers, let $J_{k,n} = U_n(k, -2)$ be the $k$-Jacobsthal numbers and let
$\Delta_k = \sqrt{k^2 + 8}$. Then
$$J_{k,2n} = \frac{kn}{2^n} \int_{-1}^{1} (k^2 + 4 + k \Delta_k x)^{n-1} \, dx$$
and
$$J_{k,2n+1} = \frac{1}{2^{n+1}} \int_{-1}^{1} (nk^2 + k^2 + 4 + k(n+1) \Delta_k x)
(k^2 + 4 + k \Delta_k x)^{n-1} \, dx.$$
Here $n - 1$ is an integer exponent, so for $n = 0$ the power is a reciprocal.

Source: Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
k-Jacobsthal-Lucas Numbers*, INTEGERS 25 (2025), Article A74,
Theorem 2 (`integers-2025-A74-thm-2`). -/
public theorem lucasU_kJacobsthal_even_odd_eq_integral (k n : ℕ) :
    (lucasU (kJacobsthalParams k) (2 * n) : ℝ) =
        k * n / 2 ^ n * ∫ x in (-1 : ℝ)..1, ((k : ℝ) ^ 2 + 4 + k * Δ[k] * x) ^ ((n : ℤ) - 1) ∧
      (lucasU (kJacobsthalParams k) (2 * n + 1) : ℝ) =
        1 / 2 ^ (n + 1) * ∫ x in (-1 : ℝ)..1,
          (n * (k : ℝ) ^ 2 + k ^ 2 + 4 + k * (n + 1) * Δ[k] * x) *
            ((k : ℝ) ^ 2 + 4 + k * Δ[k] * x) ^ ((n : ℤ) - 1) := by
  have hU2 : J[k, 2] = (k : ℝ) := by exact_mod_cast lucasU_kJacobsthalParams_two k
  have hV2 : jL[k, 2] = (k : ℝ) ^ 2 + 4 := by exact_mod_cast lucasV_kJacobsthalParams_two k
  constructor
  · have h := lucasU_kJacobsthal_mul_eq_integral k 2 n
    rw [h, hU2, hV2]
    congr 1
    · ring
    · apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      congr 1
      ring
  · have hshift : companionKJacobsthal k 1 k (2 * n) =
        lucasU (kJacobsthalParams k) (2 * n + 1) := by
      have h1 : lucasU (kJacobsthalParams k) 1 = 1 := rfl
      have h2 : lucasU (kJacobsthalParams k) 2 = k := lucasU_kJacobsthalParams_two k
      rw [← h1, ← h2]
      exact companionKJacobsthal_lucasU_shift k 1 (2 * n)
    have h := companionKJacobsthal_mul_eq_integral k 2 n 1 k
    rw [hshift] at h
    rw [h, hU2, hV2]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    push_cast
    have hbase : (k : ℝ) ^ 2 + 4 + Δ[k] * (k : ℝ) * x = (k : ℝ) ^ 2 + 4 + (k : ℝ) * Δ[k] * x := by
      ring
    rw [hbase]
    ring

/-- **Integral representation of k-Jacobsthal–Lucas numbers at multiples.** Let $k$, $\ell$ and
$n$ be natural numbers, let $J_{k,n} = U_n(k, -2)$ and $j_{k,n} = V_n(k, -2)$ be the
$k$-Jacobsthal and $k$-Jacobsthal–Lucas numbers, and let $\Delta_k = \sqrt{k^2 + 8}$. Then
$$j_{k,\ell n} = \frac{1}{2^n} \int_{-1}^{1} (j_{k,\ell} + (n+1) \Delta_k J_{k,\ell} x)
(j_{k,\ell} + \Delta_k J_{k,\ell} x)^{n-1} \, dx.$$
Here $n - 1$ is an integer exponent, so for $n = 0$ the power is a reciprocal.

Source: Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
k-Jacobsthal-Lucas Numbers*, INTEGERS 25 (2025), Article A74,
Theorem 3 (`integers-2025-A74-thm-3`). -/
public theorem lucasV_kJacobsthal_mul_eq_integral (k ℓ n : ℕ) :
    (lucasV (kJacobsthalParams k) (ℓ * n) : ℝ) =
      1 / 2 ^ n * ∫ x in (-1 : ℝ)..1,
        (jL[k, ℓ] + (n + 1) * Δ[k] * J[k, ℓ] * x) * (jL[k, ℓ] + Δ[k] * J[k, ℓ] * x) ^ ((n : ℤ) - 1)
    := by
  have hshift : companionKJacobsthal k 2 k (ℓ * n) = lucasV (kJacobsthalParams k) (ℓ * n) := by
    have h0 : lucasV (kJacobsthalParams k) 0 = 2 := rfl
    have h1 : lucasV (kJacobsthalParams k) 1 = k := rfl
    rw [← h0, ← h1]
    simpa using companionKJacobsthal_lucasV_shift k 0 (ℓ * n)
  have h := companionKJacobsthal_mul_eq_integral k ℓ n 2 k
  rw [hshift] at h
  rw [h]
  have hcongr :
      (∫ x in (-1 : ℝ)..1,
          (((2 : ℤ) : ℝ) * jL[k, ℓ] +
              (2 * ((k : ℤ) : ℝ) - ((2 : ℤ) : ℝ) * (k : ℝ)) * (n : ℝ) * J[k, ℓ] +
            ((2 : ℤ) : ℝ) * ((n : ℝ) + 1) * Δ[k] * J[k, ℓ] * x) *
            (jL[k, ℓ] + Δ[k] * J[k, ℓ] * x) ^ ((n : ℤ) - 1)) =
        ∫ x in (-1 : ℝ)..1,
          (2 : ℝ) * ((jL[k, ℓ] + ((n : ℝ) + 1) * Δ[k] * J[k, ℓ] * x) *
            (jL[k, ℓ] + Δ[k] * J[k, ℓ] * x) ^ ((n : ℤ) - 1)) := by
    apply intervalIntegral.integral_congr
    intro x _
    push_cast
    ring
  rw [hcongr, intervalIntegral.integral_const_mul, pow_succ]
  ring

/-- **Integral representation of even- and odd-indexed k-Jacobsthal–Lucas numbers.** Let $k$ and
$n$ be natural numbers, let $j_{k,n} = V_n(k, -2)$ be the $k$-Jacobsthal–Lucas numbers and let
$\Delta_k = \sqrt{k^2 + 8}$. Then
$$j_{k,2n} = \frac{1}{2^n} \int_{-1}^{1} (k^2 + 4 + k(n+1) \Delta_k x)
(k^2 + 4 + k \Delta_k x)^{n-1} \, dx$$
and
$$j_{k,2n+1} = \frac{k}{2^{n+1}} \int_{-1}^{1} (n(k^2 + 8) + k^2 + 4 + k(n+1) \Delta_k x)
(k^2 + 4 + k \Delta_k x)^{n-1} \, dx.$$
Here $n - 1$ is an integer exponent, so for $n = 0$ the power is a reciprocal.

Source: Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
k-Jacobsthal-Lucas Numbers*, INTEGERS 25 (2025), Article A74,
Theorem 6 (`integers-2025-A74-thm-6`). -/
public theorem lucasV_kJacobsthal_even_odd_eq_integral (k n : ℕ) :
    (lucasV (kJacobsthalParams k) (2 * n) : ℝ) =
        1 / 2 ^ n * ∫ x in (-1 : ℝ)..1,
          ((k : ℝ) ^ 2 + 4 + k * (n + 1) * Δ[k] * x) *
            ((k : ℝ) ^ 2 + 4 + k * Δ[k] * x) ^ ((n : ℤ) - 1) ∧
      (lucasV (kJacobsthalParams k) (2 * n + 1) : ℝ) =
        k / 2 ^ (n + 1) * ∫ x in (-1 : ℝ)..1,
          (n * ((k : ℝ) ^ 2 + 8) + k ^ 2 + 4 + k * (n + 1) * Δ[k] * x) *
            ((k : ℝ) ^ 2 + 4 + k * Δ[k] * x) ^ ((n : ℤ) - 1) := by
  have hU2 : J[k, 2] = (k : ℝ) := by exact_mod_cast lucasU_kJacobsthalParams_two k
  have hV2 : jL[k, 2] = (k : ℝ) ^ 2 + 4 := by exact_mod_cast lucasV_kJacobsthalParams_two k
  constructor
  · have h := lucasV_kJacobsthal_mul_eq_integral k 2 n
    rw [h, hU2, hV2]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    have hbase : (k : ℝ) ^ 2 + 4 + Δ[k] * (k : ℝ) * x = (k : ℝ) ^ 2 + 4 + (k : ℝ) * Δ[k] * x := by
      ring
    rw [hbase]
    ring
  · have hshift : companionKJacobsthal k k ((k : ℤ) ^ 2 + 4) (2 * n) =
        lucasV (kJacobsthalParams k) (2 * n + 1) := by
      have h1 : lucasV (kJacobsthalParams k) 1 = k := rfl
      have h2 : lucasV (kJacobsthalParams k) 2 = (k : ℤ) ^ 2 + 4 := lucasV_kJacobsthalParams_two k
      rw [← h2, ← h1]
      exact companionKJacobsthal_lucasV_shift k 1 (2 * n)
    have h := companionKJacobsthal_mul_eq_integral k 2 n k ((k : ℤ) ^ 2 + 4)
    rw [hshift] at h
    rw [h, hU2, hV2]
    have hcongr :
        (∫ x in (-1 : ℝ)..1,
            (((k : ℤ) : ℝ) * ((k : ℝ) ^ 2 + 4) +
                (2 * (((k : ℤ) ^ 2 + 4 : ℤ) : ℝ) - ((k : ℤ) : ℝ) * (k : ℝ)) * (n : ℝ) * (k : ℝ) +
              ((k : ℤ) : ℝ) * ((n : ℝ) + 1) * Δ[k] * (k : ℝ) * x) *
              ((k : ℝ) ^ 2 + 4 + Δ[k] * (k : ℝ) * x) ^ ((n : ℤ) - 1)) =
          ∫ x in (-1 : ℝ)..1,
            (k : ℝ) * (((n : ℝ) * ((k : ℝ) ^ 2 + 8) + (k : ℝ) ^ 2 + 4 +
                (k : ℝ) * ((n : ℝ) + 1) * Δ[k] * x) *
              ((k : ℝ) ^ 2 + 4 + (k : ℝ) * Δ[k] * x) ^ ((n : ℤ) - 1)) := by
      apply intervalIntegral.integral_congr
      intro x _
      push_cast
      have hbase : (k : ℝ) ^ 2 + 4 + Δ[k] * (k : ℝ) * x =
          (k : ℝ) ^ 2 + 4 + (k : ℝ) * Δ[k] * x := by ring
      rw [hbase]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    ring

/-- **Integral representation of Jacobsthal numbers at multiples.** Let $\ell$ and $n$ be natural
numbers and let $J_n = U_n(1, -2)$ and $j_n = V_n(1, -2)$ be the Jacobsthal and
Jacobsthal–Lucas numbers (the case $k = 1$). Then
$$J_{\ell n} = \frac{n J_\ell}{2^n} \int_{-1}^{1} (j_\ell + 3 J_\ell x)^{n-1} \, dx.$$
Here $n - 1$ is an integer exponent, so for $n = 0$ the power is a reciprocal.

Source: Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
k-Jacobsthal-Lucas Numbers*, INTEGERS 25 (2025), Article A74,
Corollary 1 (`integers-2025-A74-cor-1`). -/
public theorem jacobsthal_mul_eq_integral (ℓ n : ℕ) :
    (lucasU (kJacobsthalParams 1) (ℓ * n) : ℝ) =
      n * J[1, ℓ] / 2 ^ n * ∫ x in (-1 : ℝ)..1, (jL[1, ℓ] + 3 * J[1, ℓ] * x) ^ ((n : ℤ) - 1) := by
  simpa only [delta_one] using lucasU_kJacobsthal_mul_eq_integral 1 ℓ n

/-- **Integral formulas for even- and odd-indexed Jacobsthal numbers.** Let $J_n = U_n(1, -2)$ be
the Jacobsthal numbers ($J_0 = 0$, $J_1 = 1$, $J_{n+2} = J_{n+1} + 2J_n$). For every natural
number $n$, in $\mathbb{R}$,
$$
J_{2n} = \frac{n}{2^n} \int_{-1}^{1} (5 + 3x)^{n-1}\,dx \quad\text{and}\quad
J_{2n+1} = \frac{1}{2^{n+1}} \int_{-1}^{1} \bigl(n + 5 + 3(n+1)x\bigr)(5 + 3x)^{n-1}\,dx,
$$
where $(5 + 3x)^{n-1}$ is an integer power (for $n = 0$ it is $(5 + 3x)^{-1}$).

Source: Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
k-Jacobsthal-Lucas Numbers*, INTEGERS 25 (2025), Article A74,
Corollary 2 (`integers-2025-A74-cor-2`). -/
public theorem jacobsthal_even_odd_eq_integral (n : ℕ) :
    (lucasU (kJacobsthalParams 1) (2 * n) : ℝ) =
        n / 2 ^ n * ∫ x in (-1 : ℝ)..1, (5 + 3 * x) ^ ((n : ℤ) - 1) ∧
      (lucasU (kJacobsthalParams 1) (2 * n + 1) : ℝ) =
        1 / 2 ^ (n + 1) * ∫ x in (-1 : ℝ)..1,
          (n + 5 + 3 * (n + 1) * x) * (5 + 3 * x) ^ ((n : ℤ) - 1) := by
  obtain ⟨h1, h2⟩ := lucasU_kJacobsthal_even_odd_eq_integral 1 n
  rw [delta_one] at h1 h2
  constructor
  · rw [h1]
    congr 1
    · simp only [Nat.cast_one, one_mul]
    · apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      congr 1
      norm_num
  · rw [h2]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    simp only [Nat.cast_one, one_pow, mul_one, one_mul]
    have hbase : (1 : ℝ) + 4 + 3 * x = 5 + 3 * x := by ring
    rw [hbase]
    ring

/-- **Integral representation of the Jacobsthal-Lucas numbers at multiples of an index.** Let
$J_m = U_m(1, -2)$ be the Jacobsthal numbers and $j_m = V_m(1, -2)$ the Jacobsthal-Lucas numbers
($j_0 = 2$, $j_1 = 1$, $j_{m+2} = j_{m+1} + 2j_m$). For all natural numbers $\ell$ and $n$, in
$\mathbb{R}$,
$$
j_{\ell n} = \frac{1}{2^n} \int_{-1}^{1}
\bigl(j_\ell + 3(n+1) J_\ell\,x\bigr)(j_\ell + 3J_\ell x)^{n-1}\,dx,
$$
where $(j_\ell + 3J_\ell x)^{n-1}$ is an integer power (for $n = 0$ it is the reciprocal).

Source: Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
k-Jacobsthal-Lucas Numbers*, INTEGERS 25 (2025), Article A74,
Corollary 3 (`integers-2025-A74-cor-3`). -/
public theorem jacobsthalLucas_mul_eq_integral (ℓ n : ℕ) :
    (lucasV (kJacobsthalParams 1) (ℓ * n) : ℝ) =
      1 / 2 ^ n * ∫ x in (-1 : ℝ)..1,
        (jL[1, ℓ] + 3 * (n + 1) * J[1, ℓ] * x) * (jL[1, ℓ] + 3 * J[1, ℓ] * x) ^ ((n : ℤ) - 1)
    := by
  have h := lucasV_kJacobsthal_mul_eq_integral 1 ℓ n
  rw [delta_one] at h
  rw [h]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  ring

/-- **Integral representation of the Jacobsthal-Lucas numbers along arithmetic progressions.**
Let $J_m = U_m(1, -2)$ be the Jacobsthal numbers and $j_m = V_m(1, -2)$ the Jacobsthal-Lucas
numbers ($j_0 = 2$, $j_1 = 1$, $j_{m+2} = j_{m+1} + 2j_m$). For all natural numbers $\ell$, $n$
and $r$, in $\mathbb{R}$,
$$
j_{\ell n + r} = \frac{1}{2^{n+1}} \int_{-1}^{1}
\bigl(9n J_\ell J_r + j_\ell j_r + 3(n+1) J_\ell j_r\,x\bigr)(j_\ell + 3J_\ell x)^{n-1}\,dx,
$$
where $(j_\ell + 3J_\ell x)^{n-1}$ is an integer power (for $n = 0$ it is the reciprocal).

Source: Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
k-Jacobsthal-Lucas Numbers*, INTEGERS 25 (2025), Article A74,
Corollary 5 (`integers-2025-A74-cor-5`). -/
public theorem jacobsthalLucas_mul_add_eq_integral (ℓ n r : ℕ) :
    (lucasV (kJacobsthalParams 1) (ℓ * n + r) : ℝ) =
      1 / 2 ^ (n + 1) * ∫ x in (-1 : ℝ)..1,
        (9 * n * J[1, ℓ] * J[1, r] + jL[1, ℓ] * jL[1, r] +
            3 * (n + 1) * J[1, ℓ] * jL[1, r] * x) * (jL[1, ℓ] + 3 * J[1, ℓ] * x) ^ ((n : ℤ) - 1)
    := by
  have hshift := companionKJacobsthal_lucasV_shift 1 r (ℓ * n)
  have h := companionKJacobsthal_mul_eq_integral 1 ℓ n
    (lucasV (kJacobsthalParams 1) r) (lucasV (kJacobsthalParams 1) (r + 1))
  rw [hshift, delta_one] at h
  have hadd := (kJacobsthal_add_formulas 1 r 1).2
  have hV1 : lucasV (kJacobsthalParams 1) 1 = 1 := rfl
  have hU1 : lucasU (kJacobsthalParams 1) 1 = 1 := rfl
  rw [hV1, hU1] at hadd
  have hcoeff : 2 * jL[1, r + 1] - jL[1, r] * ((1 : ℕ) : ℝ) = 9 * J[1, r] := by
    have hcoeffZ : 2 * lucasV (kJacobsthalParams 1) (r + 1) - lucasV (kJacobsthalParams 1) r * 1 =
        9 * lucasU (kJacobsthalParams 1) r := by
      norm_num at hadd
      linarith
    exact_mod_cast hcoeffZ
  rw [h]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [hcoeff]
  ring

end

end MetaMathlibExt
