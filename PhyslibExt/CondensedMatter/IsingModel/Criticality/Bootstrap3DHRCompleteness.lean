/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DVermaGramPositive

/-!
# Pinning the Hogervorst–Rychkov external state (P39-C3, scalar exchange)

#101 (`Bootstrap3DHRGramAlgebra`) writes the remaining radial-positivity input as
`HRVermaCompleteness ℓ`: a formal Casimir block whose level-`n` Legendre coefficients are
`B_{n,j} = vᵀ G⁻¹ v`, with `G` the Verma Gram matrix and `v = Eᵀ ω` the overlaps with an
**external state `ω` that is a free field** of the data. This module computes `ω` (scalar
exchange) from the three-point function and reduces the scalar completeness Prop to a Prop in
which nothing is free.

## C3a: the external state from the three-point Ward identity (proved)

For the pair `φ(x) φ(-x) |0⟩`, `K_μ` acts on both fields by the special conformal differential
operator; at `x₁ = x`, `x₂ = -x` the relative derivatives cancel and
`K_μ φ(x) φ(-x) |0⟩ = (2 x_μ (x·P) - x² P_μ) φ(x) φ(-x) |0⟩` (the sign is the
  convention of the
`K` action; the other sign gives `(-1)^N ψ_{2N}` and the same norms). Projected on the scalar
Verma module of #102's polynomial model (`P_μ ↦ y_μ`, `K_μ ↦ kOp`), level by level:

* `wardKet x Δ n`: explicit `ψ_n = ∑_{a+b=N} wc a b |x|^{2b} (x·y)^{2a} (y²)^b` for `n = 2N`,
  `0` for odd `n`, with
  `wc a b = (-1)^b (1/2)_a (Δ/2)_b / (4^b (2a)! b! (Δ-1/2)_b ((Δ+1)/2)_{a+b})`.
* `kOp_wardKet`: **the Ward identity** `K_μ ψ_{n+2} = (2 x_μ (x·y) - |x|² y_μ) ψ_n`,
  every level
  (`kOp_tm`: `K_μ` on `s^i Y^j`; `wc_rec_one`, `wc_rec_two`: the two coefficient recurrences).
* `wardKet_unique`: for `Δ > 1/2` any graded solution with `ψ_0 = 1` **is** `wardKet`
  (`eq_zero_of_kOp`: no null descendants). So `ω` is determined by the three-point function.
* `wardFun_cons`: the same identity in #101's word algebra: the overlaps
  `ω_n(P_w) = ⟨P_w Δ | ψ_n⟩` satisfy
  `ω_{n+2}(P_μ P_w) = 2 x_μ ∑_ν x_ν kDual ν ω_n w - |x|² kDual μ ω_n w`,
  with `kDual` #101's
  action of `K` from `[K_μ, P_ν] = 2 (δ_{μν} D - M_{μν})`.
* Sectors: `IsSector n j P` (`P ∈ y^{n-j} H_j`, harmonic `H_j`), `qf_sector_ortho`; one-column
  families `secBasis` from sorted words (`exists_isRedRep`), and `hrB_secBasis`: **#101's
  `vᵀ G⁻¹ v` of a sector is the squared norm of the sector component of `ψ_n`**.

## C3b: the Casimir Ward identity (named Prop, certified through level 2)

* `HRWardBlock Δ`: a formal Casimir solution with `levelSum 0 > 0` whose level-`n` row is
  `∑_j qf(P_j, P_j) legCoeff j m` for the spin-`j` components `P_j` of `ψ_n(e₃)`.
  `HRWardCompleteness0`: it holds at every non-resonant `Δ > 1/2`. **Not proved here.**
* `exists_vermaGramData_of_wardBlock`: the pinned block is #101's `VermaGramData` with
  `ext = wardExt` (the Ward overlaps), so `hrVermaCompleteness_zero_of_ward`,
  `radialGegenbauerPositivity_zero_of_ward` (with #102's `vermaGramPositive_scalar`) and the
  headline `bootstrap3d_ising_lambda7_ward_gap_and_nu_bound` (scalar inputs replaced by
  `HRWardCompleteness0`; spins `ℓ ≥ 2` unchanged).
* Certificates: `casEqn_wardRowTwo`: the pinned rows of levels `0, 1, 2` satisfy every Casimir
  equation involving only those levels (`N ≤ 3`); `wardBlock_rows_le_two`: any formal block with
  `a 0 0 = 1` has exactly these rows at levels `≤ 2`. The sector norms are
  `B_{2,0} = Δ / (3(2Δ - 1))`, `B_{2,2} = 4Δ / (3(Δ + 1))`, summing to the
  level-2 radial coefficient `b₂ = Δ (3Δ - 1) / ((Δ + 1)(2Δ - 1))`
  `Δ (3Δ - 1) / ((Δ + 1)(2Δ - 1))`.

## Not proved

The Casimir Ward identity at all levels (`HRWardCompleteness0`, P39-C3b) and the spinning
exchange `ℓ ≥ 2` (needs the vector-valued model of P39-C2b; the Ward identity and its
derivation are spin independent, the level-0 state becomes the traceless part of `x^{⊗ℓ}`).
-/

@[expose] public section

open Set Filter Topology BigOperators Matrix

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

noncomputable section

namespace VermaPoly

open MvPolynomial

variable (x : Fin 3 → ℝ)

/-- `x·y` as a polynomial in `y` (the point `x` is a parameter). -/
def sx : V := ∑ ν : Fin 3, C (x ν) * X ν

/-- `|x|²`. -/
def xx : ℝ := ∑ ν : Fin 3, x ν ^ 2

theorem pderiv_sx (μ : Fin 3) : pderiv μ (sx x) = C (x μ) := by
  simp only [sx, map_sum, pderiv_C_mul, pderiv_X, Pi.single_apply]
  simp [Finset.sum_ite_eq, eq_comm]

theorem pderiv_x2 (μ : Fin 3) : pderiv μ x2 = C 2 * X μ := by
  simp only [x2, map_sum, pderiv_mul, pderiv_X, Pi.single_apply]
  rw [Fin.sum_univ_three]
  rw [show (C 2 : V) = 2 from map_ofNat C 2]
  fin_cases μ <;> simp <;> ring

theorem isHomogeneous_sx : (sx x).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun ν _ => by simpa using (isHomogeneous_X ℝ ν).C_mul (x ν)

theorem sum_C_mul_X : ∑ ν : Fin 3, C (x ν) * X ν = sx x := rfl

/-- `∂_μ (s^i Y^j) = i x_μ s^{i-1} Y^j + 2 j y_μ s^i Y^{j-1}` with `s = x·y`, `Y = y²`. -/
theorem pderiv_sxx (μ : Fin 3) (i j : ℕ) :
    pderiv μ (sx x ^ i * x2 ^ j) =
      C ((i : ℝ) * x μ) * (sx x ^ (i - 1) * x2 ^ j) +
        C (2 * (j : ℝ)) * X μ * (sx x ^ i * x2 ^ (j - 1)) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow, pderiv_sx, pderiv_x2]
  simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
  ring

/-- `s^i Y^j`. -/
def tm (i j : ℕ) : V := sx x ^ i * x2 ^ j

theorem isHomogeneous_tm (i j : ℕ) : (tm x i j).IsHomogeneous (i + 2 * j) :=
  by simpa [tm, one_mul] using ((isHomogeneous_sx x).pow i).mul (isHomogeneous_x2.pow j)

theorem sx_mul_tm (i j : ℕ) : (i : ℝ) • (sx x * tm x (i - 1) j) = (i : ℝ) • tm x i j := by
  rcases i with _ | i
  · simp
  · simp [tm, pow_succ]; ring_nf

theorem x2_mul_tm (i j : ℕ) :
    ((j : ℝ) * (j - 1)) • (x2 * tm x i (j - 2)) = ((j : ℝ) * (j - 1)) • tm x i (j - 1) := by
  rcases j with _ | _ | j
  · simp
  · simp
  · simp [tm, pow_succ]; ring_nf

theorem pderiv_tm (μ : Fin 3) (i j : ℕ) :
    pderiv μ (tm x i j) = C ((i : ℝ) * x μ) * tm x (i - 1) j +
      C (2 * (j : ℝ)) * (X μ * tm x i (j - 1)) := by
  simp only [tm]; rw [pderiv_sxx x μ i j]; ring

theorem sum_quad (A B E F : V) :
    ∑ ν : Fin 3, (A * (C (x ν) * C (x ν)) + B * (C (x ν) * X ν) + E + F * (X ν * X ν)) =
      A * C (xx x) + B * sx x + 3 * E + F * x2 := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sx, x2, xx, map_sum, ← map_mul, sq]
  simp

/-- `∇² (s^i Y^j) = i (i - 1) |x|² s^{i-2} Y^j + 2 j (2 i + 2 j + 1) s^i Y^{j-1}`. -/
theorem lap_tm (i j : ℕ) :
    lap (tm x i j) = C ((i : ℝ) * (i - 1) * xx x) * tm x (i - 2) j +
      C (2 * (j : ℝ) * (2 * i + 2 * j + 1)) * tm x i (j - 1) := by
  have hs := sx_mul_tm x i (j - 1)
  have hY := x2_mul_tm x i j
  simp only [smul_eq_C_mul] at hs hY
  have e : ∀ ν : Fin 3, pderiv ν (pderiv ν (tm x i j)) =
      (C ((i : ℝ) * (i - 1)) * tm x (i - 2) j) * (C (x ν) * C (x ν)) +
      (C (4 * (i : ℝ) * j) * tm x (i - 1) (j - 1)) * (C (x ν) * X ν) +
      C (2 * (j : ℝ)) * tm x i (j - 1) +
      (C (4 * (j : ℝ) * (j - 1)) * tm x i (j - 2)) * (X ν * X ν) := by
    intro ν
    rw [pderiv_tm, map_add, pderiv_C_mul, pderiv_C_mul, Derivation.leibniz, pderiv_tm, pderiv_tm,
      pderiv_X]
    simp only [Nat.sub_sub, Pi.single_apply, ite_true, smul_eq_mul, map_mul, map_natCast,
      map_sub, map_one, map_ofNat]
    simp only [show 1 + 1 = 2 from rfl]
    rcases i with _ | i <;> rcases j with _ | j <;> simp <;> ring
  rw [lap_apply, Finset.sum_congr rfl fun ν _ => e ν, sum_quad]
  simp only [map_mul, map_natCast, map_sub, map_one, map_ofNat, map_add] at hs hY ⊢
  linear_combination (4 * (j : V)) * hs + 4 * hY

theorem eul_tm (i j : ℕ) : eul (tm x i j) = C ((i : ℝ) + 2 * j) * tm x i j := by
  rw [eul_of_isHomogeneous (isHomogeneous_tm x i j)]; push_cast; rfl

/-- **`K_μ` on `s^i Y^j`:**
`K_μ (s^i Y^j) = i (2Δ + 2i + 4j - 2) x_μ s^{i-1} Y^j
  + y_μ (2 j (2Δ + 2j - 3) s^i Y^{j-1} - i (i - 1) |x|² s^{i-2} Y^j)`. -/
theorem kOp_tm (Δ : ℝ) (μ : Fin 3) (i j : ℕ) :
    kOp Δ μ (tm x i j) =
      C (x μ) * (C ((i : ℝ) * (2 * Δ + 2 * i + 4 * j - 2)) * tm x (i - 1) j) +
        X μ * (C (2 * (j : ℝ) * (2 * Δ + 2 * j - 3)) * tm x i (j - 1) -
          C ((i : ℝ) * (i - 1) * xx x) * tm x (i - 2) j) := by
  rw [kOp_apply, pderiv_tm, lap_tm, map_add, eul_C_mul, eul_C_mul, eul_X_mul, eul_tm, eul_tm]
  rcases i with _ | i <;> rcases j with _ | j <;>
    simp only [map_mul, map_add, map_sub, map_natCast, map_ofNat, map_one, Nat.cast_add,
      Nat.cast_one, Nat.add_sub_cancel, Nat.zero_sub, zero_mul, mul_zero,
      CharP.cast_eq_zero, zero_add, add_zero, map_zero] <;> ring

/-! ### The coefficients of the Ward ket -/

/-- Rising factorial `(z)_k`. -/
def poch (z : ℝ) (k : ℕ) : ℝ := ∏ i ∈ Finset.range k, (z + i)

theorem poch_succ (z : ℝ) (k : ℕ) : poch z (k + 1) = poch z k * (z + k) :=
  Finset.prod_range_succ _ _

theorem poch_pos {z : ℝ} (hz : 0 < z) (k : ℕ) : 0 < poch z k :=
  Finset.prod_pos fun i _ => by positivity

/-- Coefficient of `|x|^{2b} s^{2a} Y^b` in the level-`2(a+b)` Ward ket:
`(-1)^b (1/2)_a (Δ/2)_b / (4^b (2a)! b! (Δ - 1/2)_b ((Δ + 1)/2)_{a+b})`. -/
def wc (Δ : ℝ) (a b : ℕ) : ℝ :=
  (-1) ^ b * poch (1 / 2) a * poch (Δ / 2) b /
    (4 ^ b * ((2 * a).factorial : ℝ) * (b.factorial : ℝ) * poch (Δ - 1 / 2) b *
      poch ((Δ + 1) / 2) (a + b))

theorem wc_zero (Δ : ℝ) : wc Δ 0 0 = 1 := by simp [wc, poch]

theorem fact_two_succ (a : ℕ) :
    (((2 * (a + 1)).factorial : ℕ) : ℝ) =
      (2 * a + 2) * (2 * a + 1) * ((2 * a).factorial : ℝ) := by
  rw [show 2 * (a + 1) = 2 * a + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
  push_cast; ring

/-- First recurrence (`x_μ` part of the Ward identity). -/
theorem wc_rec_one {Δ : ℝ} (hΔ : 1 / 2 < Δ) (a b : ℕ) :
    wc Δ (a + 1) b * (2 * ((a : ℝ) + 1) * (2 * Δ + 4 * ((a : ℝ) + b + 1) - 2)) =
      2 * wc Δ a b := by
  have h1 := poch_pos (show 0 < Δ - 1 / 2 by linarith) b
  have h2 := poch_pos (show 0 < (Δ + 1) / 2 by linarith) (a + b)
  have h3 : (0 : ℝ) < ((2 * a).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h4 : (0 : ℝ) < (b.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h5 : 0 < (Δ + 1) / 2 + ((a + b : ℕ) : ℝ) := by positivity
  unfold wc
  rw [fact_two_succ, show a + 1 + b = a + b + 1 by ring, poch_succ, poch_succ]
  push_cast at h5 ⊢
  field_simp
  ring

theorem wc_succ_left {Δ : ℝ} (hΔ : 1 / 2 < Δ) (a b : ℕ) :
    wc Δ (a + 1) b = wc Δ a b * ((1 / 2 + a) /
      ((2 * a + 2) * (2 * a + 1) * ((Δ + 1) / 2 + (a + b)))) := by
  have h1 := poch_pos (show 0 < Δ - 1 / 2 by linarith) b
  have h2 := poch_pos (show 0 < (Δ + 1) / 2 by linarith) (a + b)
  have h3 : (0 : ℝ) < ((2 * a).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h4 : (0 : ℝ) < (b.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h5 : 0 < (Δ + 1) / 2 + ((a : ℝ) + b) := by positivity
  unfold wc
  rw [fact_two_succ, show a + 1 + b = a + b + 1 by ring, poch_succ, poch_succ]
  push_cast
  field_simp

theorem wc_succ_right {Δ : ℝ} (hΔ : 1 / 2 < Δ) (a b : ℕ) :
    wc Δ a (b + 1) = wc Δ a b * (-(Δ / 2 + b) /
      (4 * (b + 1) * (Δ - 1 / 2 + b) * ((Δ + 1) / 2 + (a + b)))) := by
  have h1 := poch_pos (show 0 < Δ - 1 / 2 by linarith) b
  have h2 := poch_pos (show 0 < (Δ + 1) / 2 by linarith) (a + b)
  have h3 : (0 : ℝ) < ((2 * a).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h4 : (0 : ℝ) < (b.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h5 : 0 < (Δ + 1) / 2 + ((a : ℝ) + b) := by positivity
  have h6 : 0 < Δ - 1 / 2 + (b : ℝ) := by
    have : (0 : ℝ) ≤ b := b.cast_nonneg
    linarith
  unfold wc
  rw [show a + (b + 1) = a + b + 1 by ring, poch_succ, poch_succ, poch_succ, Nat.factorial_succ,
    pow_succ, pow_succ]
  push_cast
  field_simp

/-- Second recurrence (`y_μ` part of the Ward identity). -/
theorem wc_rec_two {Δ : ℝ} (hΔ : 1 / 2 < Δ) (a b : ℕ) :
    2 * ((b : ℝ) + 1) * (2 * Δ + 2 * b - 1) * wc Δ a (b + 1) -
      (2 * (a : ℝ) + 2) * (2 * a + 1) * wc Δ (a + 1) b = -wc Δ a b := by
  have h5 : 0 < (Δ + 1) / 2 + ((a : ℝ) + b) := by positivity
  have h6 : 0 < Δ - 1 / 2 + (b : ℝ) := by
    have : (0 : ℝ) ≤ b := b.cast_nonneg
    linarith
  have h7 : (b : ℝ) + 1 ≠ 0 := by positivity
  have h8 : (2 * (a : ℝ) + 2) ≠ 0 := by positivity
  have h9 : (2 * (a : ℝ) + 1) ≠ 0 := by positivity
  rw [wc_succ_left hΔ, wc_succ_right hΔ]
  rw [mul_div_assoc', mul_div_assoc', mul_div_assoc', mul_div_assoc', div_sub_div _ _
    (by positivity) (by positivity), div_eq_iff (by positivity)]
  ring

/-! ### The Ward ket and the three-point Ward identity -/

/-- Level-`2N` component of the Ward ket `φ(x) φ(-x) |0⟩` projected on the scalar module:
`∑_{a + b = N} wc a b |x|^{2b} s^{2a} Y^b`. -/
def wk2 (Δ : ℝ) (N : ℕ) : V :=
  ∑ p ∈ Finset.antidiagonal N, C (wc Δ p.1 p.2 * xx x ^ p.2) * tm x (2 * p.1) p.2

theorem wk2_zero (Δ : ℝ) : wk2 x Δ 0 = 1 := by
  simp [wk2, wc_zero, tm]

theorem kOp_C_mul (Δ : ℝ) (μ : Fin 3) (c : ℝ) (f : V) :
    kOp Δ μ (C c * f) = C c * kOp Δ μ f := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

theorem kOp_wk2_zero (Δ : ℝ) (μ : Fin 3) : kOp Δ μ (wk2 x Δ 0) = 0 := by
  rw [wk2_zero, kOp_one]

/-- **The three-point Ward identity** `K_μ |ψ⟩ = (2 x_μ (x·P) - x² P_μ) |ψ⟩`
level by level:
`K_μ ψ_{2N+2} = (2 x_μ s - |x|² y_μ) ψ_{2N}`. -/
theorem kOp_wk2 {Δ : ℝ} (hΔ : 1 / 2 < Δ) (μ : Fin 3) (N : ℕ) :
    kOp Δ μ (wk2 x Δ (N + 1)) = (C (2 * x μ) * sx x - C (xx x) * X μ) * wk2 x Δ N := by
  -- left side as `C x_μ * Sx + X_μ * (Sy₁ - Sy₂)`
  have hL : kOp Δ μ (wk2 x Δ (N + 1)) =
      C (x μ) * ∑ p ∈ Finset.antidiagonal (N + 1),
          C (wc Δ p.1 p.2 * xx x ^ p.2 * ((2 * p.1 : ℕ) * (2 * Δ + 2 * (2 * p.1 : ℕ) +
            4 * p.2 - 2))) * tm x (2 * p.1 - 1) p.2 +
        X μ * (∑ p ∈ Finset.antidiagonal (N + 1),
          C (wc Δ p.1 p.2 * xx x ^ p.2 * (2 * (p.2 : ℝ) * (2 * Δ + 2 * p.2 - 3))) *
            tm x (2 * p.1) (p.2 - 1) -
          ∑ p ∈ Finset.antidiagonal (N + 1),
          C (wc Δ p.1 p.2 * xx x ^ p.2 * ((2 * p.1 : ℕ) * ((2 * p.1 : ℕ) - 1 : ℝ) * xx x)) *
            tm x (2 * p.1 - 2) p.2) := by
    rw [wk2, map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [kOp_C_mul, kOp_tm]
    simp only [map_mul]
    ring
  have hR : (C (2 * x μ) * sx x - C (xx x) * X μ) * wk2 x Δ N =
      C (x μ) * ∑ q ∈ Finset.antidiagonal N, C (2 * wc Δ q.1 q.2 * xx x ^ q.2) *
          tm x (2 * q.1 + 1) q.2 +
        X μ * -∑ q ∈ Finset.antidiagonal N, C (wc Δ q.1 q.2 * xx x ^ (q.2 + 1)) *
          tm x (2 * q.1) q.2 := by
    rw [wk2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [tm, map_mul, map_pow, map_ofNat]
    ring
  rw [hL, hR, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ',
    Finset.Nat.sum_antidiagonal_succ]
  simp only [mul_zero, zero_mul, map_zero, zero_add, CharP.cast_eq_zero]
  rw [← Finset.sum_sub_distrib]
  congr 2
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [show 2 * (q.1 + 1) - 1 = 2 * q.1 + 1 by omega]
    congr 2
    have := wc_rec_one hΔ q.1 q.2
    push_cast
    linear_combination xx x ^ q.2 * this
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [show 2 * (q.1 + 1) - 2 = 2 * q.1 by omega, Nat.add_sub_cancel, ← sub_mul, ← map_sub,
      ← neg_mul, ← map_neg]
    congr 2
    have := wc_rec_two hΔ q.1 q.2
    push_cast
    linear_combination xx x ^ (q.2 + 1) * this

theorem isHomogeneous_wk2 (Δ : ℝ) (N : ℕ) : (wk2 x Δ N).IsHomogeneous (2 * N) := by
  refine IsHomogeneous.sum _ _ _ fun p hp => ?_
  have h := ((isHomogeneous_tm x (2 * p.1) p.2).C_mul (wc Δ p.1 p.2 * xx x ^ p.2))
  rw [Finset.mem_antidiagonal] at hp
  rwa [show 2 * p.1 + 2 * p.2 = 2 * N by omega] at h

/-- The Ward ket at level `n` (odd levels vanish: the pair `φ(x) φ(-x)` is even
under `x ↦ -x`). -/
def wardKet (Δ : ℝ) (n : ℕ) : V := if Even n then wk2 x Δ (n / 2) else 0

/-- The right side of the Ward identity: `2 x_μ (x·y) - |x|² y_μ`. -/
def wardR (μ : Fin 3) : V := C (2 * x μ) * sx x - C (xx x) * X μ

theorem wardKet_zero (Δ : ℝ) : wardKet x Δ 0 = 1 := by
  simp [wardKet, wk2_zero]

theorem wardKet_one (Δ : ℝ) : wardKet x Δ 1 = 0 := by
  simp [wardKet]

theorem isHomogeneous_wardKet (Δ : ℝ) (n : ℕ) : (wardKet x Δ n).IsHomogeneous n := by
  unfold wardKet
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [show (k + k) / 2 = k by omega, show k + k = 2 * k by ring]
    exact isHomogeneous_wk2 x Δ k
  · exact isHomogeneous_zero _ _ _

/-- **The three-point Ward identity for the scalar exchange**, every level:
`K_μ ψ_{n+2} = (2 x_μ (x·P) - |x|² P_μ) ψ_n`, and `K_μ ψ_1 = 0`. -/
theorem kOp_wardKet {Δ : ℝ} (hΔ : 1 / 2 < Δ) (μ : Fin 3) (n : ℕ) :
    kOp Δ μ (wardKet x Δ (n + 2)) = wardR x μ * wardKet x Δ n := by
  unfold wardKet wardR
  by_cases h : Even n
  · have h2 : Even (n + 2) := h.add even_two
    rw [ite_eq_left h, ite_eq_left h2, show (n + 2) / 2 = n / 2 + 1 by omega, kOp_wk2 x hΔ]
  · have h2 : ¬ Even (n + 2) := fun h' => h ((Nat.even_add.mp h').mpr even_two)
    rw [ite_eq_right h, ite_eq_right h2, map_zero, mul_zero]

theorem kOp_wardKet_one (Δ : ℝ) (μ : Fin 3) : kOp Δ μ (wardKet x Δ 1) = 0 := by
  rw [wardKet_one, map_zero]

/-- For `Δ > 1/2` a homogeneous state of level `≥ 1` killed by every `K_μ` is zero (no null
descendants): `n qf(p, p) = qf(x·∂ p, p) = ∑ qf(∂_μ p, K_μ p) = 0`. -/
theorem eq_zero_of_kOp {Δ : ℝ} (hΔ : 1 / 2 < Δ) {p : V} {n : ℕ} (hp : p.IsHomogeneous n)
    (hn : 1 ≤ n) (hK : ∀ μ, kOp Δ μ p = 0) : p = 0 := by
  by_contra h0
  have hpos := qf_self_pos hΔ hp h0
  have e : qf Δ (eul p) p = 0 := by
    rw [eul_apply, map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun μ _ => by rw [qf_X_mul, hK, map_zero]
  rw [eul_of_isHomogeneous hp, qf_C_mul_left] at e
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact hpos.ne' ((mul_eq_zero.mp e).resolve_left this)

/-- **Uniqueness: the Ward identity pins the external state.** For `Δ > 1/2`, any graded family
`χ_n` (homogeneous of degree `n`) with `χ_0 = 1`, `K_μ χ_1 = 0` and
`K_μ χ_{n+2} = (2 x_μ (x·P) - |x|² P_μ) χ_n` is the Ward ket. -/
theorem wardKet_unique {Δ : ℝ} (hΔ : 1 / 2 < Δ) (χ : ℕ → V)
    (hχ : ∀ n, (χ n).IsHomogeneous n) (h0 : χ 0 = 1) (h1 : ∀ μ, kOp Δ μ (χ 1) = 0)
    (hrec : ∀ μ n, kOp Δ μ (χ (n + 2)) = wardR x μ * χ n) (n : ℕ) :
    χ n = wardKet x Δ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rw [h0, wardKet_zero]
    | 1 =>
      rw [wardKet_one]
      exact eq_zero_of_kOp hΔ (hχ 1) le_rfl h1
    | m + 2 =>
      have hd := (hχ (m + 2)).sub (isHomogeneous_wardKet x Δ (m + 2))
      refine sub_eq_zero.mp (eq_zero_of_kOp hΔ hd (by omega) fun μ => ?_)
      rw [map_sub, hrec, kOp_wardKet x hΔ, ih m (by omega), sub_self]

theorem isHomogeneous_kOp (Δ : ℝ) (μ : Fin 3) {p : V} {n : ℕ} (hp : p.IsHomogeneous n) :
    (kOp Δ μ p).IsHomogeneous (n - 1) := by
  have hd : (pderiv μ p).IsHomogeneous (n - 1) := hp.pderiv
  rw [kOp_apply, eul_of_isHomogeneous hd]
  refine ((hd.C_mul _).add ((hd.C_mul _).C_mul _)).sub ?_
  by_cases hn : n < 2
  · rw [lap_eq_zero_of_lt_two hp hn, mul_zero]; exact isHomogeneous_zero _ _ _
  · have := (isHomogeneous_X ℝ μ).mul (isHomogeneous_lap hp)
    rwa [show 1 + (n - 2) = n - 1 by omega] at this

end VermaPoly

/-! ## Pinning `ω` in the word algebra of #101 -/

section WordPin

open MvPolynomial VermaPoly

/-- The external state at level `n` on word states: `ω_n(P_w |Δ⟩) = ⟨P_w Δ | ψ_n⟩`. -/
def wardFun (Δ : ℝ) (x : Fin 3 → ℝ) (n : ℕ) : List (Fin 3) → (Fin 0 → Fin 3) → ℝ :=
  fun u _ => qf Δ (wp u) (wardKet x Δ n)

/-- The same as a vector on #101's level-`n` word states (`VermaGramData.ext`). -/
def wardExt (Δ : ℝ) (x : Fin 3 → ℝ) (n : ℕ) : VState (Fin 0 → Fin 3) n → ℝ :=
  fun p => wardFun Δ x n (List.ofFn p.1) p.2

theorem wardFun_nil (Δ : ℝ) (x : Fin 3 → ℝ) (b : Fin 0 → Fin 3) :
    wardFun Δ x 0 [] b = 1 := by
  simp only [wardFun, wardKet_zero, wp_nil]
  rw [← map_one C, qf_C]
  simp

theorem wardFun_one (Δ : ℝ) (x : Fin 3 → ℝ) (w : List (Fin 3)) (b : Fin 0 → Fin 3) :
    wardFun Δ x 1 w b = 0 := by
  simp [wardFun, wardKet_one]

/-- **The three-point Ward identity in #101's algebra.** With `kDual` the action of `K_ν` on
functionals of #101 (built from `[K_μ, P_ν] = 2 (δ_{μν} D - M_{μν})` alone), the
overlaps of the
pinned external state obey
`ω_{n+2}(P_μ P_w) = 2 x_μ ∑_ν x_ν ω_n(K_ν P_w) - |x|² ω_n(K_μ P_w)`
on every word `w` of length `n + 1`. With `ω_0 = 1` and `ω_1 = 0` this recursion generates `ω`
from the identity `K_μ φ(x) φ(-x) |0⟩ = (2 x_μ (x·P) - x² P_μ) φ(x) φ(-x) |0⟩`. -/
theorem wardFun_cons {Δ : ℝ} (hΔ : 1 / 2 < Δ) (x : Fin 3 → ℝ) (n : ℕ) (μ : Fin 3)
    (w : List (Fin 3)) (hw : w.length = n + 1) (b : Fin 0 → Fin 3) :
    wardFun Δ x (n + 2) (μ :: w) b =
      2 * x μ * ∑ ν : Fin 3, x ν * kDual Δ (tensorS 0) ν (wardFun Δ x n) w b -
        xx x * kDual Δ (tensorS 0) μ (wardFun Δ x n) w b := by
  have hk : ∀ ν, kDual Δ (tensorS 0) ν (wardFun Δ x n) w b =
      qf Δ (wp w) (X ν * wardKet x Δ n) := by
    intro ν
    have e : wardFun Δ x n = fun u _ => ((qf Δ).flip (wardKet x Δ n)) (wp u) := rfl
    rw [e, kDual_poly, LinearMap.flip_apply]
    have h1 := isHomogeneous_wp w
    have h2 := isHomogeneous_wardKet x Δ n
    have h3 : (X ν * wardKet x Δ n).IsHomogeneous (n + 1) := by
      simpa [add_comm] using (isHomogeneous_X ℝ ν).mul h2
    have h4 := isHomogeneous_kOp Δ ν h1
    rw [hw] at h1 h4
    rw [qf_symm Δ h4 h2, ← qf_X_mul, qf_symm Δ h3 h1]
  simp only [hk]
  change qf Δ (wp (μ :: w)) (wardKet x Δ (n + 2)) = _
  have e : wardR x μ * wardKet x Δ n =
      C (2 * x μ) * ∑ ν : Fin 3, C (x ν) * (X ν * wardKet x Δ n) -
      C (xx x) * (X μ * wardKet x Δ n) := by
    simp only [wardR, sx, sub_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [wp_cons, qf_X_mul, kOp_wardKet x hΔ, e, map_sub, qf_C_mul_right, qf_C_mul_right, map_sum]
  simp only [qf_C_mul_right, Finset.mul_sum]

/-! ## Polynomials as reduced word vectors -/

/-- A reduced (sorted-word) coefficient vector representing `p`. -/
def IsRedRep {n : ℕ} (p : V) (c : VState (Fin 0 → Fin 3) n → ℝ) : Prop :=
  (∀ q : VState (Fin 0 → Fin 3) n, ¬ Monotone q.1 → c q = 0) ∧ vecPoly c = p

theorem exists_sorted_word (s : Fin 3 →₀ ℕ) {n : ℕ} (hs : (s.sum fun _ => id) = n) :
    ∃ w : Fin n → Fin 3, Monotone w ∧
      Multiset.toFinsupp (List.ofFn w : Multiset (Fin 3)) = s := by
  set L := (Finsupp.toMultiset s).sort with hLdef
  have hL : L.length = n := by rw [Multiset.length_sort, Finsupp.card_toMultiset, hs]
  subst hL
  refine ⟨L.get, (Multiset.pairwise_sort _ _).sortedLE.monotone_get, ?_⟩
  rw [List.ofFn_get, hLdef, Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]

theorem exists_isRedRep {n : ℕ} {p : V} (hp : p.IsHomogeneous n) :
    ∃ c : VState (Fin 0 → Fin 3) n → ℝ, IsRedRep p c := by
  rw [← support_sum_monomial_coeff p]
  refine Finset.sum_induction _ (fun q => ∃ c : VState (Fin 0 → Fin 3) n → ℝ, IsRedRep q c)
    ?_ ?_ ?_
  · rintro a b ⟨c, hc1, hc2⟩ ⟨c', hc1', hc2'⟩
    refine ⟨c + c', fun q hq => by simp [hc1 q hq, hc1' q hq], ?_⟩
    rw [← hc2, ← hc2']
    simp only [vecPoly, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  · exact ⟨0, fun _ _ => rfl, by simp [vecPoly]⟩
  · intro s hs
    have hdeg : (s.sum fun _ => id) = n := by
      have := hp (mem_support_iff.mp hs)
      simpa [Finsupp.weight_apply, Finsupp.sum] using this
    obtain ⟨w, hw, hws⟩ := exists_sorted_word s hdeg
    refine ⟨fun q => if q = (w, default) then p.coeff s else 0, fun q hq => ?_, ?_⟩
    · change (if q = (w, default) then p.coeff s else 0) = 0
      rw [ite_eq_right]; rintro rfl; exact hq hw
    · rw [vecPoly, Finset.sum_eq_single (w, default)]
      · rw [ite_eq_left rfl, wp_eq_monomial, hws, C_mul_monomial, mul_one]
      · intro q _ hq; rw [ite_eq_right hq, map_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Spin-`j` sectors of a level and the Hogervorst–Rychkov coefficients -/

/-- `P` lies in the level-`n`, spin-`j` sector `x^{n-j} H_j` (harmonic `h` of degree `j`), or is
zero. -/
def IsSector (n j : ℕ) (P : V) : Prop :=
  P = 0 ∨ (j ≤ n ∧ Even (n - j) ∧
    ∃ h : V, h.IsHomogeneous j ∧ lap h = 0 ∧ P = x2 ^ ((n - j) / 2) * h)

theorem IsSector.isHomogeneous {n j : ℕ} {P : V} (hP : IsSector n j P) : P.IsHomogeneous n := by
  rcases hP with rfl | ⟨hj, ⟨k, hk⟩, h, hh, -, rfl⟩
  · exact isHomogeneous_zero _ _ _
  · have := isHomogeneous_x2pow_mul hh ((n - j) / 2)
    rwa [show 2 * ((n - j) / 2) + j = n by omega] at this

/-- Distinct sectors of a level are orthogonal for the Verma pairing. -/
theorem qf_sector_ortho (Δ : ℝ) {n j j' : ℕ} {P Q : V} (hP : IsSector n j P)
    (hQ : IsSector n j' Q) (hne : j ≠ j') : qf Δ P Q = 0 := by
  rcases hP with rfl | ⟨hj, ⟨k, hk⟩, h, hh, hL, rfl⟩
  · simp
  rcases hQ with rfl | ⟨hj', ⟨k', hk'⟩, h', hh', hL', rfl⟩
  · simp
  exact qf_ortho Δ hh hL hh' hL' _ _ (by omega)

/-! ## One-column families for a sector and `vᵀ G⁻¹ v` -/

theorem quad_unique {ι : Type*} [Fintype ι] [Unique ι] [DecidableEq ι] (G : Matrix ι ι ℝ)
    (v : ι → ℝ) (hG : G default default ≠ 0) :
    v ⬝ᵥ (G⁻¹ *ᵥ v) = v default ^ 2 / G default default := by
  have hinv : G⁻¹ = Matrix.of fun _ _ => (G default default)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    ext i k
    rw [Unique.eq_default i, Unique.eq_default k]
    simp [Matrix.mul_apply, hG]
  rw [hinv]
  simp only [dotProduct, mulVec, Fintype.sum_unique, of_apply]
  field_simp

/-- `0` columns for the zero sector, else one. -/
def secDim (P : V) : ℕ := by classical exact if P = 0 then 0 else 1

/-- The one-column family of a sector component `P` (coefficients `c` on sorted words). -/
def secBasis {n : ℕ} (P : V) (c : VState (Fin 0 → Fin 3) n → ℝ) :
    Matrix (VState (Fin 0 → Fin 3) n) (Fin (secDim P)) ℝ :=
  Matrix.of fun q _ => c q

theorem secBasis_reduced {n : ℕ} {P : V} {c : VState (Fin 0 → Fin 3) n → ℝ}
    (hc : IsRedRep P c) : IsReducedFamily (secBasis P c) := by
  refine ⟨fun w a i hw => hc.1 (w, a) hw,
    fun w i => ⟨fun σ a => ?_, fun i _ _ _ => i.elim0⟩⟩
  rw [Subsingleton.elim (a ∘ σ) a]

theorem secBasis_indep {n : ℕ} {P : V} {c : VState (Fin 0 → Fin 3) n → ℝ}
    (hc : IsRedRep P c) : LinearIndependent ℝ (secBasis P c)ᵀ := by
  classical
  by_cases h : P = 0
  · have : IsEmpty (Fin (secDim P)) := by
      rw [show secDim P = 0 by simp [secDim, h]]; infer_instance
    exact linearIndependent_empty_type
  · have : Unique (Fin (secDim P)) := by
      rw [show secDim P = 1 by simp [secDim, h]]; infer_instance
    refine linearIndependent_unique_iff.mpr fun h0 => h ?_
    rw [← hc.2]
    have : c = 0 := by
      funext q; have := congrFun h0 q; simpa [secBasis, transpose_apply] using this
    simp [this, vecPoly]

/-- Overlaps of a reduced vector with the state `ψ` are `qf (vecPoly c) ψ`. -/
theorem dotProduct_wp_qf (Δ : ℝ) {n : ℕ} (c : VState (Fin 0 → Fin 3) n → ℝ) (ψ : V) :
    c ⬝ᵥ (fun q => qf Δ (wp (List.ofFn q.1)) ψ) = qf Δ (vecPoly c) ψ := by
  simp only [dotProduct, vecPoly, map_sum, LinearMap.sum_apply, qf_C_mul_left]

/-- **`B_{n,j} = vᵀ G⁻¹ v` of a sector is the squared norm of the sector component**, when the
sector component `P` of `ψ` is `qf`-orthogonal to the rest of `ψ`. -/
theorem hrB_secBasis {Δ : ℝ} (hΔ : 1 / 2 < Δ) {n : ℕ} {P ψ : V}
    {c : VState (Fin 0 → Fin 3) n → ℝ} (hc : IsRedRep P c) (hP : P.IsHomogeneous n)
    (horth : qf Δ P ψ = qf Δ P P) :
    hrB Δ (tensorS 0) (secBasis P c) (fun q => qf Δ (wp (List.ofFn q.1)) ψ) = qf Δ P P := by
  classical
  by_cases h : P = 0
  · have : IsEmpty (Fin (secDim P)) := by
      rw [show secDim P = 0 by simp [secDim, h]]; infer_instance
    simp [hrB, dotProduct, h]
  · have : Unique (Fin (secDim P)) := by
      rw [show secDim P = 1 by simp [secDim, h]]; infer_instance
    have hv : (secBasis P c)ᵀ *ᵥ (fun q => qf Δ (wp (List.ofFn q.1)) ψ) =
        fun _ => qf Δ P ψ := by
      funext i
      conv_rhs => rw [← hc.2, ← dotProduct_wp_qf]
      rfl
    have hG : gramMatrix Δ (tensorS 0) (secBasis P c) default default = qf Δ P P := by
      have hcol : secBasis P c *ᵥ Pi.single default 1 = c := by
        funext q; simp [secBasis, mulVec, dotProduct]
      have key : gramMatrix Δ (tensorS 0) (secBasis P c) default default =
          Pi.single default 1 ⬝ᵥ (gramMatrix Δ (tensorS 0) (secBasis P c) *ᵥ
            Pi.single default 1) := by
        simp [mulVec, dotProduct]
      rw [key, gramMatrix, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_transpose,
        dotProduct_fullGram_mulVec, hcol, hc.2]
    have hpos := qf_self_pos hΔ hP h
    rw [hrB, hv, quad_unique _ _ (by rw [hG]; exact hpos.ne'), hG, horth]
    field_simp

/-! ## The pinned completeness Prop (P39-C3b) and the bridge to #101 -/

/-- The unit vector `e₃`: the external pair sits at `±e₃` (radius `1`; the radius enters the
block only through `r^{Δ + n}`). -/
def e3 : Fin 3 → ℝ := ![0, 0, 1]

/-- **The Hogervorst–Rychkov block with the external state pinned (scalar exchange).** A formal
Casimir solution `F` with `levelSum 0 > 0` whose level-`n` Legendre coefficients are the
squared norms of the spin-`j` components of the Ward ket `ψ_n(e₃)`:
`ψ_n = ∑_j P_j`, `P_j ∈ x^{n-j} H_j`, and `a n m = ∑_j qf(P_j, P_j) legCoeff j m`.
Nothing in it
is free: `ψ` is the unique solution of the three-point Ward identity (`wardKet_unique`) and the
sector components of `ψ_n` are unique (`qf_sector_ortho`). -/
def HRWardBlock (Δ : ℝ) : Prop :=
  ∃ F : CasimirFormalBlock Δ 0, 0 < F.levelSum 0 ∧ ∀ n : ℕ, ∃ P : ℕ → V,
    (∀ j, IsSector n j (P j)) ∧ wardKet e3 Δ n = ∑ j ∈ Finset.range (n + 1), P j ∧
      ∀ m : ℤ, F.a n m = ∑ j ∈ Finset.range (n + 1), qf Δ (P j) (P j) * legCoeff j m

/-- **Named Prop (P39-C3b, the conformal Casimir Ward identity, scalar exchange).** At every
non-resonant unitary scalar point the pinned Hogervorst–Rychkov series is a formal Casimir
solution. Not proved here; `wardBlock_rows_le_two` proves its rows for levels `n ≤ 2`. -/
def HRWardCompleteness0 : Prop :=
  ∀ Δ : ℝ, 1 / 2 < Δ → ¬ casimirResonant Δ 0 → HRWardBlock Δ

/-- The sector components of the Ward ket are its `qf`-orthogonal projections:
`qf(P_j, ψ_n) = qf(P_j, P_j)`. -/
theorem qf_sector_ward (Δ : ℝ) {n j : ℕ} {P : ℕ → V} (hP : ∀ j, IsSector n j (P j))
    (hsum : wardKet e3 Δ n = ∑ j ∈ Finset.range (n + 1), P j)
    (hj : j ∈ Finset.range (n + 1)) :
    qf Δ (P j) (wardKet e3 Δ n) = qf Δ (P j) (P j) := by
  rw [hsum, map_sum, Finset.sum_eq_single j (fun j' _ hne => qf_sector_ortho Δ (hP j) (hP j')
    (Ne.symm hne)) (fun h => absurd hj h)]

/-- **Bridge:** the pinned block gives #101's `VermaGramData` with the external state equal to
the three-point Ward overlaps (`ext = wardExt`), not a free field. -/
theorem exists_vermaGramData_of_wardBlock {Δ : ℝ} (hΔ : 1 / 2 < Δ) (h : HRWardBlock Δ) :
    ∃ D : VermaGramData Δ 0, ∀ n, D.ext n = wardExt Δ e3 n := by
  obtain ⟨F, hF0, hP⟩ := h
  choose P hPs hPsum hrow using hP
  have hc : ∀ n j, ∃ c : VState (Fin 0 → Fin 3) n → ℝ, IsRedRep (P n j) c :=
    fun n j => exists_isRedRep (hPs n j).isHomogeneous
  choose c hc using hc
  refine ⟨⟨F, hF0, fun n j => secDim (P n j), fun n j => secBasis (P n j) (c n j),
    fun n j => secBasis_reduced (hc n j), fun n j => secBasis_indep (hc n j), wardExt Δ e3, ?_⟩,
    fun n => rfl⟩
  intro n m
  rw [hrow n m, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  change _ = hrB Δ (tensorS 0) (secBasis (P n j) (c n j))
    (fun q => qf Δ (wp (List.ofFn q.1)) (wardKet e3 Δ n)) * _
  rw [hrB_secBasis hΔ (hc n j) (hPs n j).isHomogeneous (qf_sector_ward Δ (hPs n) (hPsum n) hj)]

/-- The pinned Prop gives #101's completeness Prop for the scalar. -/
theorem hrVermaCompleteness_zero_of_ward (hW : HRWardCompleteness0) : HRVermaCompleteness 0 := by
  rintro Δ (⟨-, hΔ⟩ | ⟨h2, -⟩) hres
  · obtain ⟨D, -⟩ := exists_vermaGramData_of_wardBlock hΔ (hW Δ hΔ hres)
    exact ⟨D⟩
  · omega

/-- With the scalar Verma unitarity of #102, the pinned Prop gives
`RadialGegenbauerPositivity 0`. -/
theorem radialGegenbauerPositivity_zero_of_ward (hW : HRWardCompleteness0) :
    RadialGegenbauerPositivity 0 :=
  radialGegenbauerPositivity_of_verma (hrVermaCompleteness_zero_of_ward hW) fun Δ hu _ => by
    rcases hu with ⟨-, hΔ⟩ | ⟨h2, -⟩
    · exact vermaGramPositive_scalar hΔ
    · omega

/-- `HRVermaCompleteness 1` holds vacuously (no unitary point in its hypothesis). -/
theorem hrVermaCompleteness_one : HRVermaCompleteness 1 := by
  rintro Δ (⟨h, -⟩ | ⟨h, -⟩) <;> omega

/-- **Headline (`Δ_ε < 73/50`, `ν < 50/77`)** with the scalar inputs reduced to the pinned
Casimir Ward identity `HRWardCompleteness0`: the remaining inputs are spins `ℓ ≥ 2`. -/
theorem bootstrap3d_ising_lambda7_ward_gap_and_nu_bound
    (hP : ∀ ℓ : ℕ, 6 ≤ ℓ → Even ℓ → CasimirFormalB2Exact ℓ)
    (hW : HRWardCompleteness0)
    (hC : ∀ ℓ : ℕ, 2 ≤ ℓ → HRVermaCompleteness ℓ)
    (hU : ∀ (ℓ : ℕ) (Δ : ℝ), 2 ≤ ℓ → Even ℓ → (ℓ : ℝ) + 1 ≤ Δ →
      ¬ casimirResonant Δ ℓ → VermaGramPositive Δ ℓ)
    (S : Unitary3DCrossingSolution7RP ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (73 : ℝ) / 50 ∧
      1 / (3 - S.dim i) < (50 : ℝ) / 77 := by
  refine bootstrap3d_ising_lambda7_verma_gap_and_nu_bound_spinning hP (fun ℓ => ?_) hU S
  rcases ℓ with _ | _ | ℓ
  · exact hrVermaCompleteness_zero_of_ward hW
  · exact hrVermaCompleteness_one
  · exact hC _ (by omega)

/-! ## The C3b Prop holds through level 2 (certificate) -/

section LevelTwo

theorem sx_e3 : sx e3 = X 2 := by simp [sx, e3, Fin.sum_univ_three]

theorem xx_e3 : xx e3 = 1 := by simp [xx, e3, Fin.sum_univ_three]

theorem wc_one_zero {Δ : ℝ} (hΔ : 1 / 2 < Δ) : wc Δ 1 0 = 1 / (2 * (Δ + 1)) := by
  have : Δ + 1 ≠ 0 := by linarith
  simp [wc, poch]
  field_simp

theorem wc_zero_one {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    wc Δ 0 1 = -Δ / (2 * (Δ + 1) * (2 * Δ - 1)) := by
  have h1 : Δ + 1 ≠ 0 := by linarith
  have h2 : 2 * Δ - 1 ≠ 0 := by linarith
  have h3 : Δ - 1 / 2 ≠ 0 := by linarith
  simp [wc, poch]
  field_simp
  ring

/-- The harmonic quadratic `y₃² - y²/3` (spin `2`). -/
def zTwo : V := X 2 * X 2 - C (1 / 3) * x2

theorem wardKet_e3_two (Δ : ℝ) :
    wardKet e3 Δ 2 = C (wc Δ 0 1) * x2 + C (wc Δ 1 0) * (X 2 * X 2) := by
  have hA : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [show wardKet e3 Δ 2 = wk2 e3 Δ 1 by simp [wardKet], wk2, hA,
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [tm, sx_e3, xx_e3, mul_one, pow_zero, one_mul, mul_zero, pow_one]
  ring

theorem lap_X_mul_X (a : Fin 3) : lap (X a * X a : V) = 2 := by
  rw [lap_X_mul, lap_eq_zero_of_lt_two (isHomogeneous_X ℝ a) (by norm_num), pderiv_X]
  simp

theorem lap_x2_eq_six : lap x2 = 6 := by
  have := lap_x2_mul 1
  rw [mul_one] at this
  rw [this]
  simp [lap_apply, eul_apply, map_ofNat]

theorem lap_zTwo : lap zTwo = 0 := by
  rw [zTwo, map_sub, lap_X_mul_X, lap_C_mul, lap_x2_eq_six]
  rw [← map_ofNat C 2, ← map_ofNat C 6, ← map_mul, ← map_sub]
  norm_num

theorem isHomogeneous_zTwo : zTwo.IsHomogeneous 2 :=
  ((isHomogeneous_X ℝ 2).mul (isHomogeneous_X ℝ 2)).sub (isHomogeneous_x2.C_mul _)

/-- The level-two Verma pairing on monomials, from #101's `gram_level_two_scalar`. -/
theorem qf_two (Δ : ℝ) (a b c d : Fin 3) :
    qf Δ (X a * X b) (X c * X d) =
      4 * Δ * ((Δ + 1) * ((if a = c then 1 else 0) * (if b = d then 1 else 0) +
        (if a = d then 1 else 0) * (if b = c then 1 else 0)) -
        (if a = b then 1 else 0) * (if c = d then 1 else 0)) := by
  have h := vermaGram_scalar Δ [a, b] default [c, d] default
  simp only [wp_cons, wp_nil, mul_one] at h
  rw [← h, gram_level_two_scalar Δ isScalarRep_tensorS_zero]
  simp

theorem qf_zTwo (Δ : ℝ) : qf Δ zTwo zTwo = 16 / 3 * Δ * (Δ + 1) := by
  simp only [zTwo, x2, Fin.sum_univ_three, map_sub, LinearMap.sub_apply, qf_C_mul_left,
    qf_C_mul_right, map_add, LinearMap.add_apply, qf_two]
  norm_num
  ring

theorem qf_x2_x2 (Δ : ℝ) : qf Δ x2 x2 = 24 * Δ * (Δ - 1 / 2) := by
  simp only [x2, Fin.sum_univ_three, map_add, LinearMap.add_apply, qf_two]
  norm_num
  ring

/-- Spin-`0` component of the level-2 Ward ket at `e₃`: `γ y²`, `γ = wc₁₀/3 + wc₀₁`. -/
def wardP20 (Δ : ℝ) : V := x2 * C (wc Δ 1 0 / 3 + wc Δ 0 1)

/-- Spin-`2` component of the level-2 Ward ket at `e₃`: `wc₁₀ (y₃² - y²/3)`. -/
def wardP22 (Δ : ℝ) : V := C (wc Δ 1 0) * zTwo

theorem wardKet_e3_two_split (Δ : ℝ) : wardKet e3 Δ 2 = wardP20 Δ + wardP22 Δ := by
  rw [wardKet_e3_two, wardP20, wardP22, zTwo]
  have hC : (C (wc Δ 1 0 / 3 + wc Δ 0 1) : V) = C (wc Δ 1 0) * C (1 / 3) + C (wc Δ 0 1) := by
    rw [← map_mul, ← map_add]; congr 1; ring
  rw [hC]; ring

/-- `B_{2,0} = Δ / (3 (2Δ - 1))`. -/
theorem qf_wardP20 {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    qf Δ (wardP20 Δ) (wardP20 Δ) = Δ / (3 * (2 * Δ - 1)) := by
  rw [wardP20, mul_comm x2, qf_C_mul_left, qf_C_mul_right, qf_x2_x2, wc_one_zero hΔ,
    wc_zero_one hΔ]
  have h1 : Δ + 1 ≠ 0 := by linarith
  have h2 : 2 * Δ - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- `B_{2,2} = 4Δ / (3 (Δ + 1))`. -/
theorem qf_wardP22 {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    qf Δ (wardP22 Δ) (wardP22 Δ) = 4 * Δ / (3 * (Δ + 1)) := by
  rw [wardP22, qf_C_mul_left, qf_C_mul_right, qf_zTwo, wc_one_zero hΔ]
  have h1 : Δ + 1 ≠ 0 := by linarith
  field_simp
  ring

theorem legCoeff_zero_zero : legCoeff 0 0 = 1 := by norm_num [legCoeff, legAlpha]

theorem legCoeff_two_two : legCoeff 2 2 = 3 / 8 := by
  norm_num [legCoeff, legAlpha, Nat.choose, Int.even_iff]

theorem legCoeff_two_neg_two : legCoeff 2 (-2) = 3 / 8 := by
  norm_num [legCoeff, legAlpha, Nat.choose, Int.even_iff]

theorem legCoeff_two_zero : legCoeff 2 0 = 1 / 4 := by
  norm_num [legCoeff, legAlpha, Nat.choose, Int.even_iff]

theorem legCoeff_eq_zero_of {j : ℕ} {m : ℤ}
    (h : ¬ (-(j : ℤ) ≤ m ∧ m ≤ j ∧ (j + m) % 2 = 0)) :
    legCoeff j m = 0 := by
  unfold legCoeff
  rw [ite_eq_right_iff]
  rintro ⟨h1, h2⟩
  rw [abs_le] at h1
  exact absurd ⟨h1.1, h1.2, Int.even_iff.mp h2⟩ h

theorem qf_one_one (Δ : ℝ) : qf Δ 1 1 = 1 := by
  rw [← map_one C, qf_C]; simp

/-- **Certificate for P39-C3b at levels `n ≤ 2`:** for every formal scalar Casimir solution
normalised by `a 0 0 = 1` (`Δ > 1/2`), the level-`n` Legendre coefficients are the squared norms
of the spin-`j` components of the pinned Ward ket, `n = 0, 1, 2`. At level 2 the components are
`ψ₂ = γ y² + wc₁₀ (y₃² - y²/3)` with norms
`Δ / (3 (2Δ - 1))` (spin 0) and `4Δ / (3 (Δ + 1))`
(spin 2), and the rows they give are the Casimir rows (`b₂` of #22 is their sum). -/
theorem wardBlock_rows_le_two {Δ : ℝ} (hΔ : 1 / 2 < Δ) (F : CasimirFormalBlock Δ 0)
    (h00 : F.a 0 0 = 1) (n : ℕ) (hn : n ≤ 2) :
    ∃ P : ℕ → V, (∀ j, IsSector n j (P j)) ∧
      wardKet e3 Δ n = ∑ j ∈ Finset.range (n + 1), P j ∧
      ∀ m : ℤ, F.a n m = ∑ j ∈ Finset.range (n + 1), qf Δ (P j) (P j) * legCoeff j m := by
  have hD : 0 < Δ := by linarith
  interval_cases n
  · refine ⟨fun j => if j = 0 then 1 else 0, fun j => ?_, ?_, fun m => ?_⟩
    · by_cases hj : j = 0
      · subst hj
        exact Or.inr ⟨le_rfl, ⟨0, rfl⟩, 1, isHomogeneous_one _ _,
          lap_eq_zero_of_lt_two (isHomogeneous_one _ _) (by norm_num), by simp⟩
      · exact Or.inl (by simp [hj])
    · simp [wardKet_zero]
    · simp only [zero_add, Finset.sum_range_one, ↓reduceIte, qf_one_one, one_mul, Nat.cast_zero]
      by_cases hm : m = 0
      · subst hm; rw [h00, legCoeff_zero_zero]
      · rw [F.a_eq_zero (by omega), legCoeff_eq_zero_of (by omega)]
  · refine ⟨fun _ => 0, fun j => Or.inl rfl, by simp [wardKet_one], fun m => ?_⟩
    simp only [map_zero, zero_mul, Finset.sum_const_zero, Nat.cast_one]
    rcases (show m = 1 ∨ m = -1 ∨ (m ≠ 1 ∧ m ≠ -1) by omega) with rfl | rfl | ⟨h1, h2⟩
    · have := F.row_spin0_2_2
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    · have := F.row_spin0_2_m2
      exact (mul_eq_zero.mp this).resolve_left (by linarith)
    · exact F.a_eq_zero (by omega)
  · refine ⟨fun j => if j = 0 then wardP20 Δ else if j = 2 then wardP22 Δ else 0,
      fun j => ?_, ?_, fun m => ?_⟩
    · by_cases h0 : j = 0
      · subst h0
        refine Or.inr ⟨by norm_num, even_two, C (wc Δ 1 0 / 3 + wc Δ 0 1), isHomogeneous_C _ _,
          lap_eq_zero_of_lt_two (isHomogeneous_C _ _) (by norm_num), by simp [wardP20]⟩
      · by_cases h2 : j = 2
        · subst h2
          refine Or.inr ⟨le_rfl, by simp, wardP22 Δ, isHomogeneous_zTwo.C_mul _,
            by rw [wardP22, lap_C_mul, lap_zTwo, mul_zero], by simp⟩
        · exact Or.inl (by simp [h0, h2])
    · rw [wardKet_e3_two_split]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by norm_num, show (1 : ℕ) ≠ 2 by norm_num,
        show (2 : ℕ) ≠ 0 by norm_num,
        add_zero]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by norm_num, show (1 : ℕ) ≠ 2 by norm_num,
        show (2 : ℕ) ≠ 0 by norm_num,
        map_zero, zero_mul, add_zero, qf_wardP20 hΔ, qf_wardP22 hΔ, Nat.cast_ofNat]
      have e1 := F.row_spin0_3_3
      have e2 := F.row_spin0_3_m3
      have e3' := F.row_spin0_3_1
      rw [h00] at e1 e2
      have h1 : Δ + 1 ≠ 0 := by linarith
      have h2 : 2 * Δ - 1 ≠ 0 := by linarith
      have ha22' : F.a 2 2 * (2 * (Δ + 1)) = Δ := by linear_combination e1 / 4
      have ha22 : F.a 2 2 = Δ / (2 * (Δ + 1)) := by rw [eq_div_iff (by positivity), ha22']
      have ha2m : F.a 2 (-2) = Δ / (2 * (Δ + 1)) := by
        rw [eq_div_iff (by positivity)]; linear_combination -e2 / 4
      have ha20 : F.a 2 0 = Δ ^ 2 / ((Δ + 1) * (2 * Δ - 1)) := by
        rw [eq_div_iff (mul_ne_zero h1 h2)]
        linear_combination (Δ + 1) / 4 * e3' + Δ * ha22'
      rcases (show m = 2 ∨ m = -2 ∨ m = 0 ∨ (m ≠ 2 ∧ m ≠ -2 ∧ m ≠ 0) by omega) with
        rfl | rfl | rfl | ⟨m1, m2, m3⟩
      · rw [legCoeff_eq_zero_of (by omega), legCoeff_two_two, ha22]
        field_simp
        ring
      · rw [legCoeff_eq_zero_of (by omega), legCoeff_two_neg_two, ha2m]
        field_simp
        ring
      · rw [legCoeff_zero_zero, legCoeff_two_zero, ha20, div_mul_eq_mul_div, mul_one,
          div_mul_eq_mul_div, div_add_div _ _ (mul_ne_zero three_ne_zero h2)
          (by positivity), div_eq_div_iff (mul_ne_zero h1 h2)
          (mul_ne_zero (mul_ne_zero three_ne_zero h2) (by positivity))]
        ring
      · rw [F.a_eq_zero (by omega), legCoeff_eq_zero_of (by omega),
          legCoeff_eq_zero_of (by omega)]
        ring

/-- The pinned Hogervorst–Rychkov rows through level 2 (zero above): level 0 is
`B_{0,0} legCoeff 0 m` with `B_{0,0} = qf(1, 1) = 1`, level 1 is empty (`ψ₁ = 0`), level 2 is
`B_{2,2} legCoeff 2 m + B_{2,0} legCoeff 0 m` (see `wardRowTwo_two`). -/
def wardRowTwo (Δ : ℝ) (n m : ℤ) : ℝ :=
  if n = 0 ∧ m = 0 then 1
  else if n = 2 ∧ (m = 2 ∨ m = -2) then 3 / 8 * qf Δ (wardP22 Δ) (wardP22 Δ)
  else if n = 2 ∧ m = 0 then
    1 / 4 * qf Δ (wardP22 Δ) (wardP22 Δ) + qf Δ (wardP20 Δ) (wardP20 Δ)
  else 0

theorem wardRowTwo_eq_zero (Δ : ℝ) {n m : ℤ}
    (h : ¬ ((n = 0 ∧ m = 0) ∨ (n = 2 ∧ (m = 2 ∨ m = -2 ∨ m = 0)))) :
    wardRowTwo Δ n m = 0 := by
  unfold wardRowTwo
  rw [ite_eq_right (by tauto), ite_eq_right (by tauto), ite_eq_right (by tauto)]

/-- `wardRowTwo` is the Legendre form with the sector norms of the Ward ket. -/
theorem wardRowTwo_zero (Δ : ℝ) (m : ℤ) :
    wardRowTwo Δ 0 m = qf Δ 1 1 * legCoeff 0 m := by
  rw [qf_one_one, one_mul]
  by_cases hm : m = 0
  · subst hm; simp [wardRowTwo, legCoeff_zero_zero]
  · rw [wardRowTwo_eq_zero Δ (by omega), legCoeff_eq_zero_of (by omega)]

theorem wardRowTwo_two (Δ : ℝ) (m : ℤ) :
    wardRowTwo Δ 2 m = qf Δ (wardP22 Δ) (wardP22 Δ) * legCoeff 2 m +
      qf Δ (wardP20 Δ) (wardP20 Δ) * legCoeff 0 m := by
  rcases (show m = 2 ∨ m = -2 ∨ m = 0 ∨ (m ≠ 2 ∧ m ≠ -2 ∧ m ≠ 0) by omega) with
    rfl | rfl | rfl | ⟨m1, m2, m3⟩
  · simp [wardRowTwo, legCoeff_two_two, legCoeff_eq_zero_of (j := 0) (m := 2) (by omega)]; ring
  · simp [wardRowTwo, legCoeff_two_neg_two, legCoeff_eq_zero_of (j := 0) (m := -2) (by omega)]
    ring
  · simp [wardRowTwo, legCoeff_two_zero, legCoeff_zero_zero]; ring
  · rw [wardRowTwo_eq_zero Δ (by omega), legCoeff_eq_zero_of (by omega),
      legCoeff_eq_zero_of (by omega)]
    ring

/-- **Certificate, non-vacuous form:** the pinned rows `wardRowTwo` (sector norms of the Ward
ket, levels `0, 1, 2`) satisfy **every** `d = 3` Casimir equation that involves only levels
`≤ 2`, i.e. `casEqn N m = 0` for all `N ≤ 3` and all `m`. -/
theorem casEqn_wardRowTwo {Δ : ℝ} (hΔ : 1 / 2 < Δ) (N m : ℤ) (hN : N ≤ 3) :
    casEqn Δ 0 (wardRowTwo Δ) N m = 0 := by
  by_cases hs : 1 ≤ N ∧ -6 ≤ m ∧ m ≤ 6
  · obtain ⟨h1, h2, h3⟩ := hs
    have h1' : Δ + 1 ≠ 0 := by linarith
    have h2' : 2 * Δ - 1 ≠ 0 := by linarith
    interval_cases N <;> interval_cases m <;>
      simp [casEqn, casTerm, wardRowTwo, casimir3d, qf_wardP20 hΔ, qf_wardP22 hΔ] <;>
      field_simp <;> ring
  · unfold casEqn casTerm
    rw [wardRowTwo_eq_zero Δ (n := N - 1) (m := m + 1) (by omega),
      wardRowTwo_eq_zero Δ (n := N - 1) (m := m - 1) (by omega),
      wardRowTwo_eq_zero Δ (n := N - 3) (m := m + 3) (by omega),
      wardRowTwo_eq_zero Δ (n := N - 3) (m := m - 3) (by omega),
      wardRowTwo_eq_zero Δ (n := N - 5) (m := m + 3) (by omega),
      wardRowTwo_eq_zero Δ (n := N - 5) (m := m - 3) (by omega),
      wardRowTwo_eq_zero Δ (n := N - 7) (m := m + 1) (by omega),
      wardRowTwo_eq_zero Δ (n := N - 7) (m := m - 1) (by omega)]
    ring

end LevelTwo

end WordPin
end
end Bootstrap3D
end Criticality
end Ising
end StatMech
