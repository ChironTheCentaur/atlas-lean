/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHRCompleteness

/-!
# The radial Casimir Ward recursion (P39-C3b, rung 1)

#106 (`Bootstrap3DHRCompleteness`) pinned the Hogervorst–Rychkov external state to the Ward ket
`ψ_n(x)` (`K_μ ψ_{n+2} = (2 x_μ (x·P) - |x|² P_μ) ψ_n`) and left one named Prop,
`HRWardCompleteness0`: the pinned rows `∑_j qf(P_j, P_j) legCoeff j m` (sector norms of
`ψ_n(e₃)`) solve the `d = 3` Casimir recursion `casEqn` at every level. This module proves the
structural core of that statement at every level: the radial block
`W_k(x) = ⟨ψ_k(e₃) | ψ_k(x)⟩` satisfies a four-level Casimir recursion, derived from the module
alone (no Casimir differential operator is assumed).

## Derivation (all proved, no hypothesis beyond `Δ > 1/2`)

* `sum_X_mul_kOp`: in #102's polynomial model `∑_μ P_μ K_μ f = 2n(Δ + n - 1) f - y²∇² f` for `f`
  of degree `n`, i.e. the quadratic Casimir `D(D - 3) + L² - P·K` is `Δ(Δ - 3)`.
* **(A) ket side** `wL_eq`: with the Ward identity on `ψ_k(x)`,
  `⟨ψ_k(e₃)| y²∇² ψ_k(x)⟩ = 2k(Δ + k - 1) W_k - ∑_{μα} T(x)_{μα} Q_k(x)_{μα}`, where
  `T(x)_{μα} = 2 x_μ x_α - |x|² δ_{μα}` and `Q_k(x)_{μα} = ⟨ψ_k(e₃)| P_μ P_α ψ_{k-2}(x)⟩`.
* **(B) bra side** `wQ_add_two`: on the bra, `P_μ = ∑_β T(e₃)_{μβ} K_β` (the Ward identity at
  `e₃`; these are the generators `P₁ + K₁`, `P₂ + K₂`, `P₃ - K₃` that fix `±e₃`), and `K_β` moves
  through `P_α` by `[K_β, P_α] = 2(δ_{αβ} D - M_{βα})` (`kOp_X_mul`). So
  `Q_{m+2} = A(x) Q_m + S_m`, `A(x) = T(e₃) T(x)`, `S_m = 2 T(e₃)[(Δ + m) W_m - M W_m]` with
  `M W_m = ⟨ψ_m(e₃)| M_{αβ} ψ_m(x)⟩` (`qM_add_two`; `Q_0 = Q_1 = 0`).
* **Elimination** `elim_rec`, `aM_cayleyHamilton`: `A³ - e₁A² + e₂A - e₃ = 0` with
  `e₁ = 4x₃² - |x|²`, `e₂ = |x|² e₁`, `e₃ = |x|⁶` (eigenvalues `ρ², ρ̄², ρρ̄` on the plane of `e₃`
  and `x`, `ρ = |x| e^{iθ}`), so `Q` drops out.
* **Headline** `wardCasimir_recursion`: for every `x ∈ ℝ³` and `k ∈ ℤ`,
  `c_k - e₁ c_{k-2} + e₂ c_{k-4} - e₃ c_{k-6} = ⟨T(x), S_{k-2} + (A - e₁) S_{k-4} +
  (A² - e₁A + e₂) S_{k-6}⟩`, `c_k = 2k(Δ + k - 1) W_k - ⟨ψ_k(e₃)|y²∇²ψ_k(x)⟩`.

The four levels `k, k-2, k-4, k-6` are those of `casEqn N m` (levels `N-1, …, N-7`), and
`det(1 - A) = (1 - ρ²)(1 - ρ̄²)(1 - ρρ̄)`. In `ρ` coordinates the cleared Dolan–Osborn operator of
`casEqn` is `2(ρ - ρ̄) det(1 - A)` times the Casimir minus its eigenvalue (from
`z - z̄ = 4(ρ - ρ̄)(1 - ρρ̄)/((1 + ρ)²(1 + ρ̄)²)`), which is what the recursion above encodes.

## Not proved here (P39-C3b-2, open)

The translation of `wardCasimir_recursion` into `casEqn` on the pinned Legendre rows, i.e.
`HRWardCompleteness0` itself. It needs, for `x = (sin θ, 0, cos θ)`: the addition theorem
`W_k(x) = ∑_j B_{k,j} P_j(cos θ)` (rotation covariance of `ψ` and `qf`), `⟨ψ_k(e₃)|y²∇²ψ_k(x)⟩ =
∑_j (k(k+1) - j(j+1)) B_{k,j} P_j(cos θ)`, `M W` = the `θ`-derivative in the plane (other
components `0`), then multiplication by `sin θ` and extraction of `e^{imθ}` coefficients.
`HRWardCompleteness0` stays the named Prop; it was checked numerically in exact rationals at
`Δ = 7/5` through level 8, and the system (A), (B) and the eliminated recursion through level 8 at
a generic point `x`.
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

/-! ## The Ward matrix `T(x)` and the ket-level Casimir identity -/

/-- `T(x)_{μα} = 2 x_μ x_α - |x|² δ_{μα}`: the Ward identity reads `K_μ ψ = ∑_α T_{μα} P_α ψ`. -/
def tW (x : Fin 3 → ℝ) (μ α : Fin 3) : ℝ := 2 * x μ * x α - if μ = α then xx x else 0

theorem wardR_eq_sum (x : Fin 3 → ℝ) (μ : Fin 3) :
    wardR x μ = ∑ α : Fin 3, C (tW x μ α) * X α := by
  fin_cases μ <;> simp [wardR, sx, tW, Fin.sum_univ_three, xx] <;> ring

/-- **Quadratic Casimir in the polynomial model.** For `f` of degree `n`,
`∑_μ P_μ K_μ f = 2n(Δ + n - 1) f - y² ∇² f` (the Casimir `D(D-3) + L² - P·K` is `Δ(Δ - 3)`). -/
theorem sum_X_mul_kOp (Δ : ℝ) {f : V} {n : ℕ} (hf : f.IsHomogeneous n) :
    ∑ μ : Fin 3, X μ * kOp Δ μ f = C (2 * n * (Δ + n - 1)) * f - x2 * lap f := by
  have he : ∀ μ, eul (pderiv μ f) = C ((n : ℝ) - 1) * pderiv μ f := fun μ => by
    have h := pderiv_eul μ f
    rw [eul_of_isHomogeneous hf, pderiv_C_mul] at h
    rw [map_sub, map_one]
    linear_combination -h
  have hs : ∑ μ : Fin 3, X μ * pderiv μ f = C (n : ℝ) * f :=
    (eul_apply f).symm.trans (eul_of_isHomogeneous hf)
  simp only [kOp_apply, he, x2]
  rw [Fin.sum_univ_three] at hs
  simp only [Fin.sum_univ_three, map_mul, map_add, map_sub, map_one, map_ofNat] at hs ⊢
  linear_combination (2 * C Δ + 2 * (C (n : ℝ) - 1)) * hs

/-! ## The bra/ket objects -/

/-- The level below in the Ward recursion: `ψ_{m-2}` for `m ≥ 2`, else `0`. -/
def wPrev (x : Fin 3 → ℝ) (Δ : ℝ) (m : ℕ) : V := if 2 ≤ m then wardKet x Δ (m - 2) else 0

theorem kOp_wardKet_prev {Δ : ℝ} (hΔ : 1 / 2 < Δ) (x : Fin 3 → ℝ) (μ : Fin 3) (m : ℕ) :
    kOp Δ μ (wardKet x Δ m) = wardR x μ * wPrev x Δ m := by
  unfold wPrev
  rcases m with _ | _ | m
  · simp [wardKet_zero, kOp_one]
  · simp [wardKet_one]
  · rw [kOp_wardKet x hΔ, ite_eq_left (by omega)]
    rfl

theorem isHomogeneous_wPrev (x : Fin 3 → ℝ) (Δ : ℝ) (m : ℕ) :
    (wPrev x Δ m).IsHomogeneous (m - 2) := by
  unfold wPrev
  split_ifs
  · exact isHomogeneous_wardKet x Δ _
  · exact isHomogeneous_zero _ _ _

variable (Δ : ℝ) (x : Fin 3 → ℝ)

/-- `W_m(x) = ⟨ψ_m(e₃) | ψ_m(x)⟩`: the level-`m` radial block, as a function of `x`. -/
def wW (m : ℕ) : ℝ := qf Δ (wardKet e3 Δ m) (wardKet x Δ m)

/-- `⟨ψ_m(e₃) | y² ∇² ψ_m(x)⟩` (the angular part: `L² = E(E+1) - y²∇²`). -/
def wL (m : ℕ) : ℝ := qf Δ (wardKet e3 Δ m) (x2 * lap (wardKet x Δ m))

/-- `Q_m(x)_{μα} = ⟨ψ_m(e₃) | P_μ P_α ψ_{m-2}(x)⟩` (`0` for `m < 2`). -/
def wQ (m : ℕ) (μ α : Fin 3) : ℝ := qf Δ (wardKet e3 Δ m) (X μ * X α * wPrev x Δ m)

/-- `⟨ψ_m(e₃) | M_{αβ} ψ_m(x)⟩` with `M_{αβ} = y_α ∂_β - y_β ∂_α`. -/
def wM (m : ℕ) (α β : Fin 3) : ℝ :=
  qf Δ (wardKet e3 Δ m) (X α * pderiv β (wardKet x Δ m) - X β * pderiv α (wardKet x Δ m))

theorem wQ_symm (m : ℕ) (μ α : Fin 3) : wQ Δ x m μ α = wQ Δ x m α μ := by
  simp only [wQ, mul_comm (X μ) (X α)]

theorem wQ_zero (μ α : Fin 3) : wQ Δ x 0 μ α = 0 := by simp [wQ, wPrev]

theorem wQ_one (μ α : Fin 3) : wQ Δ x 1 μ α = 0 := by simp [wQ, wPrev]

/-- **(A) The Casimir Ward identity on the ket, paired with the bra `ψ_m(e₃)`:**
`⟨ψ_m(e₃)| y²∇² ψ_m(x)⟩ = 2m(Δ + m - 1) W_m - ∑ T(x)_{μα} Q_m(x)_{μα}`. -/
theorem wL_eq {Δ : ℝ} (hΔ : 1 / 2 < Δ) (x : Fin 3 → ℝ) (m : ℕ) :
    wL Δ x m =
      2 * m * (Δ + m - 1) * wW Δ x m - ∑ μ : Fin 3, ∑ α : Fin 3, tW x μ α * wQ Δ x m μ α := by
  have h := sum_X_mul_kOp Δ (isHomogeneous_wardKet x Δ m)
  simp only [kOp_wardKet_prev hΔ, wardR_eq_sum, Finset.sum_mul, Finset.mul_sum] at h
  have h' : x2 * lap (wardKet x Δ m) = C (2 * m * (Δ + m - 1)) * wardKet x Δ m -
      ∑ μ : Fin 3, ∑ α : Fin 3, C (tW x μ α) * (X μ * X α * wPrev x Δ m) := by
    simp only [show ∀ μ α, X μ * (C (tW x μ α) * X α * wPrev x Δ m) =
      C (tW x μ α) * (X μ * X α * wPrev x Δ m) from fun _ _ => by ring] at h
    linear_combination h
  unfold wL
  rw [h', map_sub, qf_C_mul_right, map_sum]
  simp only [map_sum, qf_C_mul_right]
  rfl

theorem wPrev_add_two (x : Fin 3 → ℝ) (Δ : ℝ) (m : ℕ) : wPrev x Δ (m + 2) = wardKet x Δ m := by
  simp [wPrev]

/-- `K_β (P_α ψ_m(x))` expanded: the commutator `[K_β, P_α] = 2(δ D - M)` plus the Ward ket
identity on `ψ_m(x)`. -/
theorem kOp_X_mul_wardKet {Δ : ℝ} (hΔ : 1 / 2 < Δ) (x : Fin 3 → ℝ) (m : ℕ) (α β : Fin 3) :
    kOp Δ β (X α * wardKet x Δ m) =
      (if α = β then C (2 * (Δ + m)) * wardKet x Δ m else 0) +
      C 2 * (X α * pderiv β (wardKet x Δ m) - X β * pderiv α (wardKet x Δ m)) +
      ∑ γ : Fin 3, C (tW x β γ) * (X α * X γ * wPrev x Δ m) := by
  rw [kOp_X_mul, eul_of_isHomogeneous (isHomogeneous_wardKet x Δ m), kOp_wardKet_prev hΔ,
    wardR_eq_sum, Finset.sum_mul, Finset.mul_sum]
  have hs : ∀ γ, X α * (C (tW x β γ) * X γ * wPrev x Δ m) =
      C (tW x β γ) * (X α * X γ * wPrev x Δ m) := fun γ => by ring
  simp only [hs]
  by_cases h : α = β
  · subst h
    simp only [ite_true, map_mul, map_add, map_natCast, map_ofNat]
    ring
  · simp only [h, Ne.symm h, ite_false]
    ring

/-- One bra–ket step: `⟨P_β ψ_m(e₃) | P_α ψ_m(x)⟩`. -/
theorem qf_X_wardKet {Δ : ℝ} (hΔ : 1 / 2 < Δ) (x : Fin 3 → ℝ) (m : ℕ) (α β : Fin 3) :
    qf Δ (X β * wardKet e3 Δ m) (X α * wardKet x Δ m) =
      ∑ γ : Fin 3, tW x β γ * wQ Δ x m α γ + (if α = β then 2 * (Δ + m) * wW Δ x m else 0) +
        2 * wM Δ x m α β := by
  rw [qf_X_mul, kOp_X_mul_wardKet hΔ, map_add, map_add, map_sum]
  simp only [qf_C_mul_right, wQ, wW, wM]
  by_cases h : α = β
  · simp only [h, ite_true, qf_C_mul_right]
    ring
  · simp only [h, ite_false, map_zero]
    ring

/-- **(B) The bra stabilizer step.** `Q_{m+2}(x) = T(e₃) [T(x) Q_m(x) + 2(Δ + m) W_m + 2 M W_m]`:
`P_μ` on the bra `ψ_{m+2}(e₃)` is `∑ T(e₃)_{μβ} K_β` (the Ward identity at `e₃`), and `K_β`
moves through `P_α` by `[K_β, P_α] = 2(δ_{αβ} D - M_{βα})`. -/
theorem wQ_add_two {Δ : ℝ} (hΔ : 1 / 2 < Δ) (x : Fin 3 → ℝ) (m : ℕ) (μ α : Fin 3) :
    wQ Δ x (m + 2) μ α = ∑ β : Fin 3, tW e3 μ β *
      (∑ γ : Fin 3, tW x β γ * wQ Δ x m α γ + (if α = β then 2 * (Δ + m) * wW Δ x m else 0) +
        2 * wM Δ x m α β) := by
  have h1 : (X μ * (X α * wardKet x Δ m)).IsHomogeneous (m + 2) := by
    have := (isHomogeneous_X ℝ μ).mul ((isHomogeneous_X ℝ α).mul (isHomogeneous_wardKet x Δ m))
    rwa [show 1 + (1 + m) = m + 2 by omega] at this
  have h2 : ∀ β, (X β * wardKet e3 Δ m).IsHomogeneous (m + 1) := fun β => by
    have := (isHomogeneous_X ℝ β).mul (isHomogeneous_wardKet e3 Δ m)
    rwa [add_comm] at this
  have h3 : (X α * wardKet x Δ m).IsHomogeneous (m + 1) := by
    have := (isHomogeneous_X ℝ α).mul (isHomogeneous_wardKet x Δ m)
    rwa [add_comm] at this
  unfold wQ
  rw [wPrev_add_two, mul_assoc, qf_symm Δ (isHomogeneous_wardKet e3 Δ (m + 2)) h1, qf_X_mul,
    kOp_wardKet e3 hΔ, wardR_eq_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [mul_assoc, qf_C_mul_right, qf_symm Δ h3 (h2 β), qf_X_wardKet hΔ]
  rfl

/-! ## Matrix form and the Cayley–Hamilton elimination -/

/-- The Ward matrix `T(x)`. -/
def tM (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (tW x)

/-- `A(x) = T(e₃) T(x)`: on the plane of `e₃` and `x` it is `|x|²` times the rotation by twice
the angle, so its eigenvalues are `ρ², ρ̄², ρρ̄`. -/
def aM (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := tM e3 * tM x

/-- `e₁ = tr A(x) = 4 x₃² - |x|²` (`= |x|²(1 + 2 cos 2θ)`). -/
def cE1 (x : Fin 3 → ℝ) : ℝ := 4 * x 2 ^ 2 - xx x

/-- `e₂ = |x|² e₁`. -/
def cE2 (x : Fin 3 → ℝ) : ℝ := xx x * cE1 x

/-- `e₃ = det A(x) = |x|⁶`. -/
def cE3 (x : Fin 3 → ℝ) : ℝ := xx x ^ 3

/-- **Cayley–Hamilton for `A(x)`**: `A³ - e₁ A² + e₂ A - e₃ = 0`. -/
theorem aM_cayleyHamilton (x : Fin 3 → ℝ) :
    aM x ^ 3 - cE1 x • aM x ^ 2 + cE2 x • aM x - cE3 x • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [aM, tM, tW, e3, cE1, cE2, cE3, xx, pow_succ, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring

/-- **Elimination of a three-dimensional linear recursion** (any ring): if
`q (k + 2) = A q k + s k` and `A³ - E₁A² + E₂A - E₃ = 0`, then
`q k - E₁ q (k-2) + E₂ q (k-4) - E₃ q (k-6) =
s (k-2) + (A - E₁) s (k-4) + (A² - E₁A + E₂) s (k-6)`. -/
theorem elim_rec {R : Type*} [Ring R] (A E1 E2 E3 : R) (q s : ℤ → R)
    (hCH : A ^ 3 - E1 * A ^ 2 + E2 * A - E3 = 0) (hrec : ∀ k, q (k + 2) = A * q k + s k)
    (k : ℤ) :
    q k - E1 * q (k - 2) + E2 * q (k - 4) - E3 * q (k - 6) =
      s (k - 2) + (A - E1) * s (k - 4) + (A ^ 2 - E1 * A + E2) * s (k - 6) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by ring⟩
  have e6 : j + 6 = (j + 4) + 2 := by ring
  have e4 : j + 4 = (j + 2) + 2 := by ring
  simp only [show j + 6 - 2 = j + 4 by ring, show j + 6 - 4 = j + 2 by ring,
    show j + 6 - 6 = j by ring]
  rw [e6, hrec, e4, hrec, hrec]
  have hq : (A ^ 3 - E1 * A ^ 2 + E2 * A - E3) * q j = 0 := by rw [hCH, zero_mul]
  rw [← sub_eq_zero, ← hq]
  noncomm_ring

variable (Δ : ℝ) (x : Fin 3 → ℝ)

/-- `Q_m(x)` as a matrix. -/
def qM (m : ℕ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (wQ Δ x m)

/-- The source of the bra step: `S_m = 2 T(e₃) [(Δ + m) W_m - M W_m]` (entrywise as in
`wQ_add_two`). -/
def sM (m : ℕ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun μ α =>
  ∑ β : Fin 3, tW e3 μ β * ((if α = β then 2 * (Δ + m) * wW Δ x m else 0) + 2 * wM Δ x m α β)

/-- The bra step in matrix form: `Q_{m+2} = A(x) Q_m + S_m`. -/
theorem qM_add_two {Δ : ℝ} (hΔ : 1 / 2 < Δ) (x : Fin 3 → ℝ) (m : ℕ) :
    qM Δ x (m + 2) = aM x * qM Δ x m + sM Δ x m := by
  ext μ α
  have hsym : ∀ γ, wQ Δ x m γ α = wQ Δ x m α γ := fun γ => wQ_symm Δ x m γ α
  simp only [qM, sM, aM, tM, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
    wQ_add_two hΔ, Fin.sum_univ_three, hsym]
  ring

/-- Padding to `ℤ` by zero below level `0`. -/
def padZ {M : Type*} [Zero M] (f : ℕ → M) (k : ℤ) : M := if 0 ≤ k then f k.toNat else 0

/-- The bra step holds on the padded sequences at every `k ∈ ℤ` (`Q_0 = Q_1 = 0`). -/
theorem qZ_add_two {Δ : ℝ} (hΔ : 1 / 2 < Δ) (x : Fin 3 → ℝ) (k : ℤ) :
    padZ (qM Δ x) (k + 2) = aM x * padZ (qM Δ x) k + padZ (sM Δ x) k := by
  unfold padZ
  by_cases hk : 0 ≤ k
  · rw [ite_eq_left (by omega), ite_eq_left hk, ite_eq_left hk,
      show (k + 2).toNat = k.toNat + 2 by omega,
      qM_add_two hΔ]
  · rw [ite_eq_right hk, ite_eq_right hk, mul_zero, add_zero]
    split_ifs with h2
    · ext μ α
      have : (k + 2).toNat = 0 ∨ (k + 2).toNat = 1 := by omega
      rcases this with h | h <;> simp [h, qM, wQ_zero, wQ_one]
    · rfl

/-- The contraction `∑_{μα} T(x)_{μα} M_{μα}`. -/
def cf (x : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ μ : Fin 3, ∑ α : Fin 3, tW x μ α * M μ α

theorem cf_add (M N : Matrix (Fin 3) (Fin 3) ℝ) : cf x (M + N) = cf x M + cf x N := by
  simp only [cf, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem cf_sub (M N : Matrix (Fin 3) (Fin 3) ℝ) : cf x (M - N) = cf x M - cf x N := by
  simp only [cf, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem cf_smul_one_mul (c : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    cf x ((c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * M) = c * cf x M := by
  simp only [cf, smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The left side of (A), padded: `2k(Δ + k - 1) W_k - ⟨ψ_k(e₃)| y²∇² ψ_k(x)⟩` for `k ≥ 0`. -/
def cQ (k : ℤ) : ℝ :=
  if 0 ≤ k then 2 * k * (Δ + k - 1) * wW Δ x k.toNat - wL Δ x k.toNat else 0

theorem cf_qZ {Δ : ℝ} (hΔ : 1 / 2 < Δ) (x : Fin 3 → ℝ) (k : ℤ) :
    cf x (padZ (qM Δ x) k) = cQ Δ x k := by
  unfold padZ cQ
  split_ifs with hk
  · rw [wL_eq hΔ]
    have : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk
    simp only [cf, qM, Matrix.of_apply, this]
    ring
  · simp [cf]

/-- **The radial Casimir Ward recursion (scalar exchange, every level).** For `Δ > 1/2` and every
point `x`, the level functions `W_k(x) = ⟨ψ_k(e₃)|ψ_k(x)⟩` satisfy the four-level recursion
`c_k - e₁ c_{k-2} + e₂ c_{k-4} - e₃ c_{k-6} = ⟨T(x), S_{k-2} + (A - e₁) S_{k-4} +
(A² - e₁A + e₂) S_{k-6}⟩` with `c_k = 2k(Δ + k - 1) W_k - ⟨ψ_k(e₃)|y²∇²ψ_k(x)⟩` and sources
`S_m = 2 T(e₃)[(Δ + m) W_m - M W_m]` (zero below level `0`). No hypothesis beyond `Δ > 1/2`:
this is the conformal Casimir `C = Δ(Δ - 3)` on `ψ(x)` with `P·K` eliminated through the bra
Ward identity at `e₃`. -/
theorem wardCasimir_recursion {Δ : ℝ} (hΔ : 1 / 2 < Δ) (x : Fin 3 → ℝ) (k : ℤ) :
    cQ Δ x k - cE1 x * cQ Δ x (k - 2) + cE2 x * cQ Δ x (k - 4) - cE3 x * cQ Δ x (k - 6) =
      cf x (padZ (sM Δ x) (k - 2)) +
      cf x ((aM x - cE1 x • 1) * padZ (sM Δ x) (k - 4)) +
      cf x ((aM x ^ 2 - cE1 x • aM x + cE2 x • 1) * padZ (sM Δ x) (k - 6)) := by
  have hCH : aM x ^ 3 - (cE1 x • 1) * aM x ^ 2 + (cE2 x • 1) * aM x - cE3 x • 1 = 0 := by
    simpa only [smul_mul_assoc, one_mul] using aM_cayleyHamilton x
  have h := elim_rec (aM x) (cE1 x • 1) (cE2 x • 1) (cE3 x • 1) (padZ (qM Δ x)) (padZ (sM Δ x))
    hCH (qZ_add_two hΔ x) k
  have h' := congrArg (cf x) h
  simp only [cf_add, cf_sub, cf_smul_one_mul, cf_qZ hΔ] at h'
  rw [h']
  simp only [smul_mul_assoc, one_mul]

end VermaPoly

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
