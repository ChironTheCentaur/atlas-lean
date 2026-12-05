/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHRSpinningWardCasimir
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Lagrange

/-!
# The spinning addition theorem (P39-C4c)

#118 (`Bootstrap3DHRSpinningWardCasimir`) reduced the spinning Hogervorst–Rychkov input
`HRWardCompletenessSpin ℓ` to one named Prop, `SpinWardAddition ℓ`: the level-`n` spinning Ward
ket `ψ_n(e₃)` splits into total-spin sectors `P_j` (`j ≤ ℓ + n`), and on the unit circle of the
plane `x₁ = 0`
`⟨P_j|ψ_n(x)⟩ = ⟨P_j|P_j⟩ P_j(x₂)`,
`⟨P_j|M_{αβ} ψ_n(x)⟩ = ⟨P_j|P_j⟩ (e₃_α x_β - e₃_β x_α) P_j'(x₂)`.
This module **proves** it, for every spin `ℓ` and every `Δ > ℓ + 1` (`spinWardAddition`). No
finite rotations are built; everything is infinitesimal and polynomial.

## I. The Ward family as a polynomial in `x`, and rotation covariance

* `evx`, `phT`, `DT`: on `ℝ[x] ⊗ M`, evaluation at `x`, pairing with a functional, and the
  rotation generator `L_{αβ}` on the `x` slot. `evx_DT_mem`: a derivative of a family lying
  pointwise in a subspace stays in it (a dual functional argument with `MvPolynomial.funext`).
* `Ψ0`: the level-zero state `ward0 x` as an element of `ℝ[x] ⊗ W ℓ` (`ZT`, the zonal harmonic
  with `x` promoted to a variable, in the algebra `ℝ[x] ⊗ ℝ[z]`); `Ψf`: the recursion
  `Ψ_{n+2} = Λ_n(t R_μ Ψ_n)` with `Λ_n` a fixed linear left inverse of `χ ↦ (K_μ χ)_μ` on level
  `n + 2`. `evx_Ψf`: `Ψ_n(x) = ψ_n(x)` (via `spinWardKet_unique`).
* `evx_DT_Ψf`: **infinitesimal covariance** `L^x_{αβ} ψ_n(x) = -M_{αβ} ψ_n(x)`, by induction:
  the defect is symmetric traceless and killed by every `K_σ` (`wRW_cov`, the finite identity
  `[M_{αβ}, R_σ] + [L^x_{αβ}, R_σ] = δ_{βσ} R_α - δ_{ασ} R_β`), so it vanishes.
* `Gw`: the overlap polynomial `x ↦ B(w, ψ_n(x))`, homogeneous of degree `ℓ + n`
  (`spinWardKet_smul`, `isHomogeneous_of_eval_smul`), with `L_{αβ} Gw w = Gw (M_{αβ} w)`.

## II–III. The Casimir annihilator and the sectors

* `omg_homog`, `aeval_nodal_omg`: `∏_{d ≤ N} (Ω + 2d(d+1))` kills homogeneous polynomials of
  degree `N` (`Ω = ∑ L_{αβ}² = 2y²∇² - 2E(E+1)` commutes with `y²`).
* `aeval_nodal_casW`: hence `∏_{d ≤ ℓ+n} (casW + 2d(d+1)) ψ_n(e₃) = 0` (positivity of `B`).
* `secP`: the Lagrange projectors `P_j = L_j(casW) ψ_n(e₃)`; `secP_sector`, `sum_secP`.

## IV. The zonal Legendre lemma

* `zonal_legendre`: a homogeneous `G` with `L₀₁ G = 0` and `Ω G = -2j(j+1) G` satisfies, for
  `a² + b² = 1`, `G(a, 0, b) = G(e₃) P_j(b)` and `(L₂₀ G)(a, 0, b) = -G(e₃) a P_j'(b)`; route:
  the plane identity, dehomogenisation `h(a) = G(a, 0, 1)`, parity, Legendre's equation for
  `H(cos θ) = G(sin θ, 0, cos θ)` (`HasDerivAt` uniqueness and roots on `(-1, 1)`), and Taylor
  uniqueness at `1`. `lRot12_plane`: `L₁₂ G = 0` on the plane.

## Results

* `spinWardAddition`: **`SpinWardAddition ℓ` for every `ℓ`** (standard axioms).
* `hrWardCompletenessSpin` (even `ℓ`), `hrVermaCompleteness_spin`, `radialGegenbauerPositivity_spin`
  (`ℓ ≥ 1`), `radialGegenbauerPositivity_all` (every `ℓ`, with #113's scalar case).
* `bootstrap3d_ising_lambda7_ward_gap_and_nu_bound_spin_proved`: the `Λ = 7` headline resting on
  `CasimirFormalB2Exact` (`ℓ ≥ 6`) only.
-/

@[expose] public section

open Set Filter Topology BigOperators TensorProduct

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

noncomputable section

namespace VermaSpin

open MvPolynomial VermaPoly

/-- The orbital Casimir `Ω = ∑ L_{αβ}²` on polynomials. -/
def omg (G : V) : V := ∑ α : Fin 3, ∑ β : Fin 3, lRot α β (lRot α β G)

theorem lRot_self (α : Fin 3) (f : V) : lRot α α f = 0 := by simp [lRot]

theorem lRot_swap (α β : Fin 3) (f : V) : lRot β α f = -lRot α β f := by
  simp [lRot]

theorem lRot_add (α β : Fin 3) (f g : V) : lRot α β (f + g) = lRot α β f + lRot α β g := by
  simp only [lRot, map_add]; ring

theorem lRot_neg (α β : Fin 3) (f : V) : lRot α β (-f) = -lRot α β f := by
  simp only [lRot, map_neg]; ring

theorem omg_eq (G : V) : omg G = C 2 * (lRot 0 1 (lRot 0 1 G) + lRot 2 0 (lRot 2 0 G) +
    lRot 1 2 (lRot 1 2 G)) := by
  simp only [omg, Fin.sum_univ_three, lRot_self, lRot_swap 1 0, lRot_swap 2 1, lRot_swap 0 2,
    lRot_neg, neg_neg, map_ofNat]
  simp [lRot]; ring

/-- The point `(sin θ, 0, cos θ)`. -/
def xθ (θ : ℝ) : Fin 3 → ℝ := ![Real.sin θ, 0, Real.cos θ]

/-- **The plane identity.** If `L₀₁ G = 0` and `Ω G = λ G`, then on the plane `x₁ = 0`,
`x₀ (L₂₀² G) + x₂ (L₂₀ G) = (λ/2) x₀ G`. -/
theorem plane_identity {G : V} {lam : ℝ} (h01 : lRot 0 1 G = 0) (hΩ : omg G = C lam * G)
    (x : Fin 3 → ℝ) (hx : x 1 = 0) :
    x 0 * eval x (lRot 2 0 (lRot 2 0 G)) + x 2 * eval x (lRot 2 0 G) =
      lam / 2 * x 0 * eval x G := by
  have e1 := congrArg (eval x) hΩ
  have e2 := congrArg (eval x) (congrArg (pderiv 1) h01)
  have e3 := congrArg (eval x) h01
  rw [omg_eq, h01] at e1
  simp only [lRot, map_sub, map_mul, map_zero, Derivation.leibniz, pderiv_X, smul_eq_mul,
    eval_X, eval_C, map_add, Pi.single_apply, hx] at e1 e2 e3 ⊢
  simp (config := { decide := true }) only [ite_true, ite_false, pderiv_comm (1 : Fin 3) 0,
    pderiv_comm (2 : Fin 3) 0, pderiv_comm (2 : Fin 3) 1, map_one, map_zero,
    ] at e1 e2 e3 ⊢
  linear_combination (x 0 / 2) * e1 - x 2 ^ 2 * e2

/-- `d/dθ G(sin θ, 0, cos θ) = (L₂₀ G)(sin θ, 0, cos θ)`. -/
theorem hasDerivAt_eval_xθ (G : V) (θ : ℝ) :
    HasDerivAt (fun θ => eval (xθ θ) G) (eval (xθ θ) (lRot 2 0 G)) θ := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C, lRot, pderiv_C, mul_zero, sub_zero, map_zero]
    exact hasDerivAt_const θ a
  | add p q hp hq =>
    simp only [map_add, lRot_add]
    exact hp.add hq
  | mul_X p i hp =>
    have hi : HasDerivAt (fun θ => xθ θ i) (eval (xθ θ) (lRot 2 0 (X i))) θ := by
      fin_cases i
      · simpa [xθ, lRot] using Real.hasDerivAt_sin θ
      · simpa [xθ, lRot] using hasDerivAt_const θ (0 : ℝ)
      · simpa [xθ, lRot] using Real.hasDerivAt_cos θ
    have e : lRot 2 0 (p * X i) = lRot 2 0 p * X i + p * lRot 2 0 (X i) := by
      simp only [lRot, Derivation.leibniz, smul_eq_mul]; ring
    simp only [map_mul, eval_X, e, map_add]
    exact hp.mul hi

/-- Dehomogenisation `G ↦ G(a, 0, 1)` as a polynomial in `a`. -/
def dh (G : V) : Polynomial ℝ := MvPolynomial.aeval (![Polynomial.X, 0, 1] : Fin 3 → Polynomial ℝ) G

theorem dh_eval (G : V) (a : ℝ) : (dh G).eval a = eval ![a, 0, 1] G := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [dh]
  | add p q hp hq => simp only [dh, map_add, Polynomial.eval_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [dh, map_mul, Polynomial.eval_mul, aeval_X, eval_X] at hp ⊢
    rw [hp]; congr 1; fin_cases i <;> simp

theorem dh_pderiv0 (G : V) : Polynomial.derivative (dh G) = dh (pderiv 0 G) := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [dh]
  | add p q hp hq => simp only [dh, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [dh, map_mul, aeval_X, Polynomial.derivative_mul, Derivation.leibniz, pderiv_X,
      smul_eq_mul, map_add] at hp ⊢
    rw [hp]
    fin_cases i <;> simp
    ring

/-- For homogeneous `G` of degree `N`: `dh (L₂₀ G) = (1 + a²) h' - N a h`. -/
theorem dh_lRot20 {G : V} {N : ℕ} (hG : G.IsHomogeneous N) :
    dh (lRot 2 0 G) = (1 + Polynomial.X ^ 2) * Polynomial.derivative (dh G) -
      Polynomial.C (N : ℝ) * Polynomial.X * dh G := by
  have eu := congrArg dh hG.sum_X_mul_pderiv
  simp only [dh, Fin.sum_univ_three, map_add, map_mul, aeval_X, map_nsmul] at eu
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, zero_mul, add_zero, one_mul] at eu
  rw [dh_pderiv0]
  simp only [lRot, dh, map_sub, map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, one_mul]
  rw [nsmul_eq_mul] at eu
  have : (N : Polynomial ℝ) = Polynomial.C (N : ℝ) := by simp
  rw [this] at eu
  linear_combination (-Polynomial.X) * eu

theorem eval_monomial3 (m : Fin 3 →₀ ℕ) (c : ℝ) (y : Fin 3 → ℝ) :
    eval y (monomial m c) = c * (y 0 ^ m 0 * y 1 ^ m 1 * y 2 ^ m 2) := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]

theorem dh_monomial (m : Fin 3 →₀ ℕ) (c : ℝ) :
    dh (monomial m c) = Polynomial.C (c * 0 ^ m 1) * Polynomial.X ^ m 0 := by
  rw [dh, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one, Polynomial.algebraMap_eq, map_mul, map_pow]
  rw [← Polynomial.C_0, ← Polynomial.C_pow]; ring

/-- **Bridge.** A homogeneous `G` of degree `N` on the plane `x₁ = 0` is read off its
dehomogenisation: `G(a, 0, b) = ∑_i h_i a^i b^{N-i}`. -/
theorem eval_plane_eq {G : V} {N : ℕ} (hG : G.IsHomogeneous N) (a b : ℝ) :
    eval ![a, 0, b] G = ∑ i ∈ Finset.range (N + 1), (dh G).coeff i * a ^ i * b ^ (N - i) := by
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  simp only [dh, map_sum, Polynomial.finsetSum_coeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : m 0 + m 1 + m 2 = N := by
    have := hG (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
  rw [eval_monomial3, ← dh, dh_monomial]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (m 0)]
  · simp only [ite_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rcases Nat.eq_zero_or_pos (m 1) with h1 | h1
    · rw [h1] at hdeg ⊢
      rw [show m 2 = N - m 0 by omega]; ring
    · rw [zero_pow h1.ne']; ring
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

theorem dh_coeff_eq_zero {G : V} {N : ℕ} (hG : G.IsHomogeneous N) {i : ℕ} (hi : N < i) :
    (dh G).coeff i = 0 := by
  rw [G.as_sum, dh, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hdeg : m 0 + m 1 + m 2 = N := by
    have := hG (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
  rw [← dh, dh_monomial, Polynomial.coeff_C_mul_X_pow]
  simp only [show i ≠ m 0 by omega, ite_false]

section OneVar

open Polynomial

local notation "𝕏" => (Polynomial.X : Polynomial ℝ)

/-- `δ g = (1 + a²) g' - N a g`: `L₂₀` after dehomogenisation. -/
def dl (N : ℕ) (g : Polynomial ℝ) : Polynomial ℝ :=
  (1 + 𝕏 ^ 2) * derivative g - Polynomial.C (N : ℝ) * 𝕏 * g

/-- The dehomogenised plane operator `a δ² + δ + κ a`. -/
def eOp (N : ℕ) (κ : ℝ) (g : Polynomial ℝ) : Polynomial ℝ :=
  𝕏 * dl N (dl N g) + dl N g + Polynomial.C κ * 𝕏 * g

theorem X_mul_derivative_X_pow_mul (k : ℕ) (A : Polynomial ℝ) :
    𝕏 * derivative (𝕏 ^ k * A) = 𝕏 ^ k * (Polynomial.C (k : ℝ) * A + 𝕏 * derivative A) := by
  rw [derivative_mul, derivative_X_pow]
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
    ring

/-- **Trailing-coefficient lemma.** A solution of `a δ² g + δ g + κ a g = 0` with `g(0) = 0`
vanishes (the indicial exponent at `a = 0` is double zero). -/
theorem eOp_eq_zero_of_eval_zero {N : ℕ} {κ : ℝ} {g : Polynomial ℝ} (he : eOp N κ g = 0)
    (h0 : g.eval 0 = 0) : g = 0 := by
  by_contra hg
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd g hg 0
  have hm : 0 < rootMultiplicity 0 g := (rootMultiplicity_pos hg).mpr (by simpa using h0)
  obtain ⟨m, hm'⟩ : ∃ m, rootMultiplicity 0 g = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hm).symm⟩
  rw [hm', map_zero, sub_zero] at hq
  have hq0 : q.eval 0 ≠ 0 := by
    intro h; apply hnd; rw [map_zero, sub_zero, X_dvd_iff, coeff_zero_eq_eval_zero]; exact h
  set A : Polynomial ℝ := (1 + 𝕏 ^ 2) * (Polynomial.C ((m : ℝ) + 1) * q) +
    (1 + 𝕏 ^ 2) * 𝕏 * derivative q - Polynomial.C (N : ℝ) * 𝕏 ^ 2 * q with hA
  have h1 : dl N g = 𝕏 ^ m * A := by
    rw [hq, dl, derivative_mul, derivative_X_pow]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one, hA]
    rw [map_natCast]; ring
  have h2 : 𝕏 * dl N (𝕏 ^ m * A) = 𝕏 ^ m * ((1 + 𝕏 ^ 2) * (Polynomial.C (m : ℝ) * A +
      𝕏 * derivative A) - Polynomial.C (N : ℝ) * 𝕏 ^ 2 * A) := by
    rw [dl, mul_sub, ← mul_assoc, mul_comm 𝕏 (1 + 𝕏 ^ 2), mul_assoc, X_mul_derivative_X_pow_mul]
    ring
  have h3 : eOp N κ g = 𝕏 ^ m * ((1 + 𝕏 ^ 2) * (Polynomial.C (m : ℝ) * A + 𝕏 * derivative A) -
      Polynomial.C (N : ℝ) * 𝕏 ^ 2 * A + A + Polynomial.C κ * 𝕏 ^ 2 * q) := by
    rw [eOp, h1, h2]; rw [hq]; ring
  rw [h3] at he
  have hb := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ X_ne_zero)
  have := congrArg (eval 0) hb
  simp only [hA, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_zero] at this
  have hm1 : ((m : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  apply hq0
  have : ((m : ℝ) + 1) ^ 2 * q.eval 0 = 0 := by linear_combination this
  exact (mul_eq_zero.mp this).resolve_left hm1

theorem dl_sub (N : ℕ) (u v : Polynomial ℝ) : dl N (u - v) = dl N u - dl N v := by
  simp only [dl, derivative_sub]; ring

theorem dl_neg (N : ℕ) (u : Polynomial ℝ) : dl N (-u) = -dl N u := by
  simp only [dl, derivative_neg]; ring

theorem eOp_sub (N : ℕ) (κ : ℝ) (u v : Polynomial ℝ) :
    eOp N κ (u - v) = eOp N κ u - eOp N κ v := by
  simp only [eOp, dl_sub]; ring

theorem dl_comp_neg (N : ℕ) (g : Polynomial ℝ) : dl N (g.comp (-𝕏)) = -(dl N g).comp (-𝕏) := by
  simp only [dl, derivative_comp, derivative_neg, derivative_X, sub_comp, mul_comp, add_comp,
    pow_comp, X_comp, one_comp, C_comp]
  ring

theorem eOp_comp_neg (N : ℕ) (κ : ℝ) (g : Polynomial ℝ) :
    eOp N κ (g.comp (-𝕏)) = -(eOp N κ g).comp (-𝕏) := by
  simp only [eOp, dl_comp_neg, dl_neg, add_comp, mul_comp, X_comp, C_comp]
  ring

theorem coeff_comp_neg_X (g : Polynomial ℝ) (i : ℕ) :
    (g.comp (-𝕏)).coeff i = (-1) ^ i * g.coeff i := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, mul_add]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, neg_pow,
      ← mul_assoc, show ((-1 : Polynomial ℝ)) ^ n = Polynomial.C ((-1) ^ n) by simp,
      ← Polynomial.C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

/-- **Parity.** A solution of the plane equation is even. -/
theorem eOp_even {N : ℕ} {κ : ℝ} {g : Polynomial ℝ} (he : eOp N κ g = 0) {i : ℕ} (hi : Odd i) :
    g.coeff i = 0 := by
  have hd : eOp N κ (g - g.comp (-𝕏)) = 0 := by
    rw [eOp_sub, eOp_comp_neg, he]; simp
  have h0 : (g - g.comp (-𝕏)).eval 0 = 0 := by simp [Polynomial.eval_comp]
  have := congrArg (fun p => p.coeff i) (eOp_eq_zero_of_eval_zero hd h0)
  simp only [Polynomial.coeff_sub, coeff_comp_neg_X, hi.neg_one_pow, Polynomial.coeff_zero] at this
  linarith

end OneVar

section Legendre

open Polynomial

local notation "𝕏" => (Polynomial.X : Polynomial ℝ)

/-- The plane equation after dehomogenisation. -/
theorem eOp_dh {G : V} {N : ℕ} (hG : G.IsHomogeneous N) {lam : ℝ} (h01 : lRot 0 1 G = 0)
    (hΩ : omg G = MvPolynomial.C lam * G) : eOp N (-(lam / 2)) (dh G) = 0 := by
  have h2 : dh (lRot 2 0 (lRot 2 0 G)) = dl N (dl N (dh G)) := by
    rw [dh_lRot20 (isHomogeneous_lRot hG 2 0), dh_lRot20 hG]; rfl
  apply Polynomial.funext
  intro a
  have hp := plane_identity h01 hΩ ![a, 0, 1] rfl
  have e1 := dh_eval (lRot 2 0 (lRot 2 0 G)) a
  have e2 := dh_eval (lRot 2 0 G) a
  have e3 := dh_eval G a
  rw [h2] at e1
  rw [dh_lRot20 hG] at e2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    at hp
  simp only [eOp, dl, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_zero] at e1 e2 ⊢
  rw [← e3] at hp
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one] at e1 e2 ⊢
  linear_combination a * e1 + e2 + hp

/-- The polynomial `H(c)` with `G(sin θ, 0, cos θ) = H(cos θ)` (uses evenness of `h`). -/
def hpol (N : ℕ) (h : Polynomial ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (N + 1), Polynomial.C (h.coeff i) * (1 - 𝕏 ^ 2) ^ (i / 2) * 𝕏 ^ (N - i)

theorem eval_xθ_eq_hpol {G : V} {N : ℕ} (hG : G.IsHomogeneous N)
    (hev : ∀ i, Odd i → (dh G).coeff i = 0) (θ : ℝ) :
    eval (xθ θ) G = (hpol N (dh G)).eval (Real.cos θ) := by
  rw [xθ, eval_plane_eq hG, hpol, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X]
  rcases Nat.even_or_odd i with ⟨k, hk⟩ | ho
  · rw [show i / 2 = k by omega, ← Real.sin_sq, ← pow_mul, show 2 * k = i by omega]
  · rw [hev i ho]; ring

theorem hpol_eval_one {N : ℕ} {h : Polynomial ℝ} (hev : ∀ i, Odd i → h.coeff i = 0) :
    (hpol N h).eval 1 = h.eval 0 := by
  rw [hpol, Polynomial.eval_finsetSum, Finset.sum_eq_single 0]
  · simp [coeff_zero_eq_eval_zero]
  · intro i _ hi
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, one_pow, sub_self, mul_one]
    rcases Nat.even_or_odd i with ⟨k, hk⟩ | ho
    · rw [zero_pow (by omega), mul_zero]
    · rw [hev i ho, zero_mul]
  · simp

/-- Legendre's operator `(1 - c²) H'' - 2 c H' + κ H`. -/
def legOp (κ : ℝ) (H : Polynomial ℝ) : Polynomial ℝ :=
  (1 - 𝕏 ^ 2) * derivative (derivative H) - 2 * 𝕏 * derivative H + Polynomial.C κ * H

theorem legOp_legP (j : ℕ) : legOp ((j : ℝ) * (j + 1)) (legP j) = 0 := by
  have h := legP_ode j
  simp only [derivative_mul, derivative_sub, derivative_one, derivative_X_pow, zero_sub] at h
  rw [legOp]
  simp only [Nat.cast_ofNat, map_ofNat] at h
  linear_combination h

/-- **Uniqueness at `c = 1`.** A polynomial solution of Legendre's equation vanishing at `1`
is zero (Taylor coefficients at `1`: `2(k+1)² q_{k+1} = (κ - k(k+1)) q_k`). -/
theorem legOp_eq_zero_of_eval_one {κ : ℝ} {Q : Polynomial ℝ} (hL : legOp κ Q = 0)
    (h1 : Q.eval 1 = 0) : Q = 0 := by
  set Q1 := Q.comp (𝕏 + 1) with hQ1
  have hd : ∀ P : Polynomial ℝ, derivative (P.comp (𝕏 + 1)) = (derivative P).comp (𝕏 + 1) := by
    intro P; rw [derivative_comp]; simp
  have hL1 : (-(2 * 𝕏) - 𝕏 ^ 2) * derivative (derivative Q1) - 2 * (𝕏 + 1) * derivative Q1 +
      Polynomial.C κ * Q1 = 0 := by
    have := congrArg (fun p => p.comp (𝕏 + 1)) hL
    simp only [legOp, sub_comp, add_comp, mul_comp, pow_comp, X_comp, one_comp, C_comp,
      zero_comp, ofNat_comp] at this
    rw [hQ1, hd, hd]
    linear_combination this
  have hL2 : Polynomial.C (-2) * (𝕏 ^ 1 * derivative (derivative Q1)) +
      Polynomial.C (-1) * (𝕏 ^ 2 * derivative (derivative Q1)) +
      Polynomial.C (-2) * (𝕏 ^ 1 * derivative Q1) + Polynomial.C (-2) * derivative Q1 +
      Polynomial.C κ * Q1 = 0 := by
    simp only [map_neg, map_ofNat, map_one, pow_one]
    linear_combination hL1
  have hrec : ∀ k : ℕ, 2 * ((k : ℝ) + 1) ^ 2 * Q1.coeff (k + 1) =
      (κ - k * (k + 1)) * Q1.coeff k := by
    intro k
    have := congrArg (fun p => p.coeff k) hL2
    simp only [coeff_add, Polynomial.coeff_C_mul, coeff_X_pow_mul', coeff_derivative,
      coeff_zero] at this
    rcases k with _ | _ | k
    · simp at this; linear_combination -this
    · simp only [zero_add, Std.le_refl, ↓reduceIte, tsub_self, Nat.reduceAdd, Nat.cast_one,
        CharP.cast_eq_zero, mul_one, neg_mul, Nat.not_ofNat_le_one, mul_zero, add_zero] at this
      push_cast at this ⊢; linear_combination -this
    · simp only [show 1 ≤ k + 1 + 1 from by omega, show 2 ≤ k + 1 + 1 from by omega, ite_true,
        show k + 1 + 1 - 1 = k + 1 from rfl, show k + 1 + 1 - 2 = k from by omega] at this
      push_cast at this ⊢; linear_combination -this
  have hall : ∀ k, Q1.coeff k = 0 := by
    intro k
    induction k with
    | zero => rw [coeff_zero_eq_eval_zero, hQ1, eval_comp]; simpa using h1
    | succ k ih =>
      have := hrec k
      rw [ih, mul_zero] at this
      have hk : 2 * ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      exact (mul_eq_zero.mp this).resolve_left hk
  have hQ10 : Q1 = 0 := by ext k; rw [hall k, coeff_zero]
  have : Q = Q1.comp (𝕏 - 1) := by rw [hQ1, comp_assoc]; simp
  rw [this, hQ10, zero_comp]


theorem legOp_sub_C_mul (κ a : ℝ) (H P : Polynomial ℝ) :
    legOp κ (H - Polynomial.C a * P) = legOp κ H - Polynomial.C a * legOp κ P := by
  simp only [legOp, derivative_sub, derivative_C_mul]; ring

theorem exists_xθ {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) : ∃ θ, xθ θ = ![a, 0, b] := by
  have hb1 : -1 ≤ b := by nlinarith
  have hb2 : b ≤ 1 := by nlinarith
  have hs : Real.sin (Real.arccos b) = |a| := by
    rw [Real.sin_arccos, show 1 - b ^ 2 = a ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 a with ha | ha
  · refine ⟨Real.arccos b, ?_⟩
    rw [xθ, hs, abs_of_nonneg ha, Real.cos_arccos hb1 hb2]
  · refine ⟨-Real.arccos b, ?_⟩
    rw [xθ, Real.sin_neg, hs, abs_of_neg ha, neg_neg, Real.cos_neg, Real.cos_arccos hb1 hb2]

/-- **The zonal Legendre lemma.** A homogeneous polynomial `G` with `L₀₁ G = 0` and
`Ω G = -2j(j+1) G` restricts on the unit circle of the plane `x₁ = 0` to
`G(e₃) P_j(x₂)`, and `L₂₀ G` restricts to `-G(e₃) x₀ P_j'(x₂)`. -/
theorem zonal_legendre {G : V} {N j : ℕ} (hG : G.IsHomogeneous N) (h01 : lRot 0 1 G = 0)
    (hΩ : omg G = MvPolynomial.C (-(2 * ((j : ℝ) * (j + 1)))) * G) {a b : ℝ}
    (hab : a ^ 2 + b ^ 2 = 1) :
    eval ![a, 0, b] G = eval e3 G * (legP j).eval b ∧
    eval ![a, 0, b] (lRot 2 0 G) = -(eval e3 G * a * (derivative (legP j)).eval b) := by
  have hev : ∀ i, Odd i → (dh G).coeff i = 0 := fun i hi => eOp_even (eOp_dh hG h01 hΩ) hi
  set H := hpol N (dh G) with hH
  have hf : ∀ θ, eval (xθ θ) G = H.eval (Real.cos θ) := eval_xθ_eq_hpol hG hev
  have hd1 : ∀ θ, eval (xθ θ) (lRot 2 0 G) =
      -(Real.sin θ * (derivative H).eval (Real.cos θ)) := by
    intro θ
    have h1 := hasDerivAt_eval_xθ G θ
    have h2 : HasDerivAt (fun θ => H.eval (Real.cos θ))
        ((derivative H).eval (Real.cos θ) * -Real.sin θ) θ :=
      (Polynomial.hasDerivAt H (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
    rw [show (fun θ => eval (xθ θ) G) = fun θ => H.eval (Real.cos θ) from funext hf] at h1
    rw [h1.unique h2]; ring
  have hd2 : ∀ θ, eval (xθ θ) (lRot 2 0 (lRot 2 0 G)) =
      Real.sin θ ^ 2 * (derivative (derivative H)).eval (Real.cos θ) -
        Real.cos θ * (derivative H).eval (Real.cos θ) := by
    intro θ
    have h1 := hasDerivAt_eval_xθ (lRot 2 0 G) θ
    rw [show (fun θ => eval (xθ θ) (lRot 2 0 G)) =
      fun θ => -(Real.sin θ * (derivative H).eval (Real.cos θ)) from funext hd1] at h1
    have h2 := (((Real.hasDerivAt_sin θ).mul
      ((Polynomial.hasDerivAt (derivative H) (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)))).neg
    rw [h1.unique h2]; simp only [Function.comp_apply]; ring
  have hLeg : legOp ((j : ℝ) * (j + 1)) H = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := Set.Ioo (-1 : ℝ) 1) ?_ (Set.Ioo_infinite (by norm_num))
    intro c hc
    have hcos : Real.cos (Real.arccos c) = c := Real.cos_arccos hc.1.le hc.2.le
    have hsin : 0 < Real.sin (Real.arccos c) :=
      Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.2 hc.2) (Real.arccos_lt_pi.2 hc.1)
    have hs2 : Real.sin (Real.arccos c) ^ 2 = 1 - c ^ 2 := by rw [Real.sin_sq, hcos]
    have hp := plane_identity h01 hΩ (xθ (Real.arccos c)) (by simp [xθ])
    rw [hd1, hd2, hf] at hp
    simp only [xθ, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, hcos] at hp
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, legOp, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat]
    apply mul_left_cancel₀ hsin.ne'
    rw [hs2] at hp
    linear_combination hp
  have hHe : H = Polynomial.C (H.eval 1) * legP j := by
    have := legOp_eq_zero_of_eval_one (κ := (j : ℝ) * (j + 1))
      (Q := H - Polynomial.C (H.eval 1) * legP j)
      (by rw [legOp_sub_C_mul, hLeg, legOp_legP, mul_zero, sub_zero])
      (by simp [legP_eval_one])
    exact sub_eq_zero.mp this
  have h1 : H.eval 1 = eval e3 G := by
    rw [hH, hpol_eval_one hev, dh_eval]; rfl
  obtain ⟨θ, hθ⟩ := exists_xθ hab
  have ha : Real.sin θ = a := by simpa [xθ] using congrFun hθ 0
  have hb : Real.cos θ = b := by simpa [xθ] using congrFun hθ 2
  refine ⟨?_, ?_⟩
  · rw [← hθ, hf, hHe, hb, h1]; simp
  · rw [← hθ, hd1, hHe, ha, hb, h1]; simp; ring

theorem eval_aeval_plane (F : V) (a b : ℝ) :
    Polynomial.eval a (MvPolynomial.aeval
      (![Polynomial.X, 0, Polynomial.C b] : Fin 3 → Polynomial ℝ) F) = eval ![a, 0, b] F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]
    congr 1; fin_cases i <;> simp

/-- On the plane `x₁ = 0`, `L₁₂ G` vanishes when `L₀₁ G = 0`. -/
theorem lRot12_plane {G : V} (h01 : lRot 0 1 G = 0) (a b : ℝ) :
    eval ![a, 0, b] (lRot 1 2 G) = 0 := by
  have key : MvPolynomial.aeval (![Polynomial.X, 0, Polynomial.C b] : Fin 3 → Polynomial ℝ)
      (pderiv 1 G) = 0 := by
    have := congrArg (MvPolynomial.aeval
      (![Polynomial.X, 0, Polynomial.C b] : Fin 3 → Polynomial ℝ)) h01
    simp only [lRot, map_sub, map_mul, MvPolynomial.aeval_X, map_zero] at this
    simpa [Polynomial.X_ne_zero] using this
  have h2 := congrArg (Polynomial.eval a) key
  rw [Polynomial.eval_zero, eval_aeval_plane] at h2
  simp only [lRot, map_sub, map_mul, MvPolynomial.eval_X, h2]
  simp

end Legendre


variable {ℓ : ℕ}

section Tens

variable {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]

/-- Evaluation of the `x`-polynomial slot: `p ⊗ m ↦ p(x) m`. -/
def evx (x : Fin 3 → ℝ) : V ⊗[ℝ] M →ₗ[ℝ] M :=
  TensorProduct.lift (LinearMap.lsmul ℝ M ∘ₗ (MvPolynomial.aeval x).toLinearMap)

@[simp] theorem evx_tmul (x : Fin 3 → ℝ) (p : V) (m : M) : evx x (p ⊗ₜ m) = eval x p • m := by
  simp [evx]

/-- Pairing the state slot with a functional: `p ⊗ m ↦ φ(m) p`. -/
def phT (φ : M →ₗ[ℝ] ℝ) : V ⊗[ℝ] M →ₗ[ℝ] V := TensorProduct.rid ℝ V ∘ₗ φ.lTensor V

@[simp] theorem phT_tmul (φ : M →ₗ[ℝ] ℝ) (p : V) (m : M) : phT φ (p ⊗ₜ m) = φ m • p := by
  simp [phT]

theorem eval_phT (φ : M →ₗ[ℝ] ℝ) (x : Fin 3 → ℝ) (Ψ : V ⊗[ℝ] M) :
    eval x (phT φ Ψ) = φ (evx x Ψ) := by
  induction Ψ using TensorProduct.inductionOn with
  | tmul p m => simp [smul_eq_mul, mul_comm]
  | add a b ha hb => simp [ha, hb]

/-- The rotation generator `L_{αβ}` on the `x`-slot. -/
def DT (α β : Fin 3) : V ⊗[ℝ] M →ₗ[ℝ] V ⊗[ℝ] M := (lRotL α β).rTensor M

@[simp] theorem DT_tmul (α β : Fin 3) (p : V) (m : M) :
    DT α β (p ⊗ₜ m) = lRot α β p ⊗ₜ[ℝ] m := by simp [DT, lRotL_apply]

theorem phT_DT (φ : M →ₗ[ℝ] ℝ) (α β : Fin 3) (Ψ : V ⊗[ℝ] M) :
    phT φ (DT α β Ψ) = lRot α β (phT φ Ψ) := by
  induction Ψ using TensorProduct.inductionOn with
  | tmul p m =>
    simp only [DT_tmul, phT_tmul, ← lRotL_apply, map_smul]
  | add a b ha hb => simp only [map_add, ha, hb, ← lRotL_apply]

theorem evx_lTensor (f : M →ₗ[ℝ] N) (x : Fin 3 → ℝ) (Ψ : V ⊗[ℝ] M) :
    evx x (f.lTensor V Ψ) = f (evx x Ψ) := by
  induction Ψ using TensorProduct.inductionOn with
  | tmul p m => simp
  | add a b ha hb => simp [ha, hb]

theorem DT_lTensor (f : M →ₗ[ℝ] N) (α β : Fin 3) (Ψ : V ⊗[ℝ] M) :
    DT α β (f.lTensor V Ψ) = f.lTensor V (DT α β Ψ) := by
  induction Ψ using TensorProduct.inductionOn with
  | tmul p m => simp
  | add a b ha hb => simp only [map_add, ha, hb]

/-- **Derivatives respect pointwise subspaces.** If `Ψ(x) ∈ U` for every `x`, then also
`(L_{αβ} Ψ)(x) ∈ U` (the `U`-quotient of `Ψ` is the zero polynomial). -/
theorem evx_DT_mem {U : Submodule ℝ M} {Ψ : V ⊗[ℝ] M} (h : ∀ x, evx x Ψ ∈ U) (α β : Fin 3)
    (x : Fin 3 → ℝ) : evx x (DT α β Ψ) ∈ U := by
  by_contra hv
  obtain ⟨f, hf, hU⟩ := U.exists_dual_map_eq_bot_of_notMem hv inferInstance
  have h0 : phT f Ψ = 0 := MvPolynomial.funext fun y => by
    rw [eval_phT, map_zero]
    have : f (evx y Ψ) ∈ U.map f := ⟨_, h y, rfl⟩
    rw [hU] at this
    simpa using this
  apply hf
  rw [← eval_phT, phT_DT, h0]
  simp [lRot]

theorem evx_DT_congr {Ψ Ψ' : V ⊗[ℝ] M} (h : ∀ x, evx x Ψ = evx x Ψ') (α β : Fin 3)
    (x : Fin 3 → ℝ) : evx x (DT α β Ψ) = evx x (DT α β Ψ') := by
  have := evx_DT_mem (U := ⊥) (Ψ := Ψ - Ψ') (fun y => by simp [h y]) α β x
  simpa [sub_eq_zero] using this

end Tens

section WardT

theorem eval_x2 (x : Fin 3 → ℝ) : eval x x2 = xx x := by
  simp [x2, xx, Fin.sum_univ_three, sq]

theorem lRot_mul (α β : Fin 3) (f g : V) :
    lRot α β (f * g) = lRot α β f * g + f * lRot α β g := by
  simp only [lRot, Derivation.leibniz, smul_eq_mul]; ring

theorem lRot_x2 (α β : Fin 3) : lRot α β x2 = 0 := by
  simp only [lRot, pderiv_x2]; ring

/-- `R_μ` with `x` promoted to the polynomial slot. -/
def wRWT (μ : Fin 3) : Module.End ℝ (V ⊗[ℝ] W ℓ) :=
  ∑ ρ, (LinearMap.mulLeft ℝ (C 2 * X μ * X ρ)).rTensor (W ℓ) ∘ₗ (xW ρ).lTensor V -
    (LinearMap.mulLeft ℝ x2).rTensor (W ℓ) ∘ₗ (xW μ).lTensor V

theorem evx_wRWT (x : Fin 3 → ℝ) (μ : Fin 3) (Ψ : V ⊗[ℝ] W ℓ) :
    evx x (wRWT μ Ψ) = wRW x μ (evx x Ψ) := by
  induction Ψ using TensorProduct.inductionOn with
  | tmul p m =>
    simp only [wRWT, wRW, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, map_sub, map_sum,
      evx_tmul, LinearMap.smul_apply, map_smul, map_mul, eval_C, eval_X, eval_x2, smul_sub,
      Finset.smul_sum, smul_smul]
    congr 1
    · refine Finset.sum_congr rfl fun ρ _ => ?_
      congr 1; ring
    · congr 1; ring
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The commutator of `L_{αβ}` (on `x`) with `R_μ`, evaluated. -/
def corr (x : Fin 3 → ℝ) (α β μ : Fin 3) : Module.End ℝ (W ℓ) :=
  ∑ ρ, eval x (lRot α β (C 2 * X μ * X ρ)) • xW ρ

theorem evx_DT_wRWT (x : Fin 3 → ℝ) (α β μ : Fin 3) (Ψ : V ⊗[ℝ] W ℓ) :
    evx x (DT α β (wRWT μ Ψ)) = wRW x μ (evx x (DT α β Ψ)) + corr x α β μ (evx x Ψ) := by
  rw [← evx_wRWT]
  induction Ψ using TensorProduct.inductionOn with
  | tmul p m =>
    simp only [wRWT, corr, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, map_sub, map_sum,
      evx_tmul, DT_tmul, map_smul, lRot_mul, lRot_x2, map_add,
      zero_mul, zero_add, add_smul, Finset.sum_add_distrib]
    simp only [map_mul, map_add, Fin.sum_univ_three, LinearMap.add_apply, LinearMap.smul_apply,
      smul_add]
    module
  | add a b ha hb => simp only [map_add, ha, hb]; abel

/-- **Covariance of `R_σ`:** the finite identity behind the covariance step. -/
theorem wRW_cov (x : Fin 3 → ℝ) (α β σ : Fin 3) (ψ : W ℓ) :
    -wRW x σ (mW α β ψ) + corr x α β σ ψ + mW α β (wRW x σ ψ) +
      (if α = σ then wRW x β ψ else 0) - (if β = σ then wRW x α ψ else 0) = 0 := by
  simp only [wRW, corr, LinearMap.sub_apply, LinearMap.smul_apply,
    map_sub, map_smul, mW_xW, Fin.sum_univ_three, xx]
  fin_cases α <;> fin_cases β <;> fin_cases σ <;>
    simp [lRot, mW_xW] <;> module

end WardT

section Base

/-- `x·z` in `ℝ[x] ⊗ ℝ[z]`. -/
def sxT : V ⊗[ℝ] V := ∑ ν, X ν ⊗ₜ[ℝ] X ν

/-- The zonal harmonic `zh ℓ x` (in `z`) with `x` promoted to the polynomial slot. -/
def ZT (ℓ : ℕ) : V ⊗[ℝ] V :=
  ∑ k ∈ Finset.range (ℓ / 2 + 1), zc ℓ k • (((x2 ^ k) ⊗ₜ[ℝ] (1 : V)) * sxT ^ (ℓ - 2 * k) *
    ((1 : V) ⊗ₜ[ℝ] (x2 ^ k)))

theorem evx_mul (x : Fin 3 → ℝ) (a b : V ⊗[ℝ] V) : evx x (a * b) = evx x a * evx x b := by
  induction a using TensorProduct.inductionOn with
  | tmul p q =>
    induction b using TensorProduct.inductionOn with
    | tmul p' q' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, evx_tmul, map_mul, smul_mul_smul_comm]
    | add b b' hb hb' => simp only [mul_add, map_add, hb, hb']
  | add a a' ha ha' => simp only [add_mul, map_add, ha, ha']

theorem evx_one (x : Fin 3 → ℝ) : evx x (1 : V ⊗[ℝ] V) = 1 := by
  simp [Algebra.TensorProduct.one_def]

theorem evx_pow (x : Fin 3 → ℝ) (a : V ⊗[ℝ] V) (n : ℕ) : evx x (a ^ n) = evx x a ^ n := by
  induction n with
  | zero => simp [evx_one]
  | succ n ih => rw [pow_succ, evx_mul, ih, pow_succ]

theorem lRot_one (α β : Fin 3) : lRot α β (1 : V) = 0 := by simp [lRot]

theorem DT_mul (α β : Fin 3) (a b : V ⊗[ℝ] V) :
    DT α β (a * b) = DT α β a * b + a * DT α β b := by
  induction a using TensorProduct.inductionOn with
  | tmul p q =>
    induction b using TensorProduct.inductionOn with
    | tmul p' q' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, DT_tmul, lRot_mul, TensorProduct.add_tmul]
    | add b b' hb hb' => simp only [mul_add, map_add, hb, hb']; abel
  | add a a' ha ha' => simp only [add_mul, map_add, ha, ha']; abel

theorem DT_one (α β : Fin 3) : DT α β (1 : V ⊗[ℝ] V) = 0 := by
  simp [Algebra.TensorProduct.one_def, lRot_one]

theorem DT_pow (α β : Fin 3) (a : V ⊗[ℝ] V) (n : ℕ) :
    DT α β (a ^ n) = (n : ℝ) • (a ^ (n - 1) * DT α β a) := by
  induction n with
  | zero => simp [DT_one]
  | succ n ih =>
    rw [pow_succ, DT_mul, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
      push_cast
      ring

theorem lRot_x2_pow (α β : Fin 3) (k : ℕ) : lRot α β (x2 ^ k) = 0 := by
  induction k with
  | zero => simp [lRot_one]
  | succ k ih => rw [pow_succ, lRot_mul, ih, lRot_x2]; ring

theorem evx_sxT (x : Fin 3 → ℝ) : evx x sxT = sx x := by
  simp [sxT, sx, smul_eq_C_mul]

theorem evx_DT_sxT (x : Fin 3 → ℝ) (α β : Fin 3) :
    evx x (DT α β sxT) = C (x α) * X β - C (x β) * X α := by
  simp only [sxT, map_sum, DT_tmul, evx_tmul, lRot, map_sub, map_mul, pderiv_X, eval_X,
    Pi.single_apply, smul_eq_C_mul]
  simp only [apply_ite (eval x), apply_ite C, map_one, map_zero, mul_one, mul_zero, sub_mul,
    Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, mul_ite]

theorem evx_ZT (x : Fin 3 → ℝ) : evx x (ZT ℓ) = zh ℓ x := by
  simp only [ZT, zh, map_sum, map_smul, evx_mul, evx_pow, evx_sxT, evx_tmul, map_one, one_smul,
    map_pow, eval_x2, tm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [smul_eq_C_mul, map_mul, map_pow]; ring

theorem evx_DT_ZT (x : Fin 3 → ℝ) (α β : Fin 3) :
    evx x (DT α β (ZT ℓ)) = -lRot α β (zh ℓ x) := by
  rw [← lRotL_apply, zh, map_sum, ← Finset.sum_neg_distrib, ZT, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_smul, DT_mul, DT_pow, DT_tmul, lRot_x2_pow, lRot_one,
    TensorProduct.zero_tmul, zero_mul, mul_zero, zero_add, add_zero,
    evx_mul, evx_pow, evx_sxT, evx_DT_sxT, evx_tmul, map_one, one_smul, map_pow,
    eval_x2, lRotL_apply, lRot_mul, lRot_tm, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  simp only [lRot, smul_eq_C_mul, map_mul, map_pow, map_natCast,
    tm]
  simp only [← map_pow, ← map_mul, pderiv_C, mul_zero, sub_zero]
  simp only [map_mul, map_pow]
  ring

/-- The constant-tensor map `h ↦ (b ↦ tens h b)` (level `0`). -/
def w0map : V →ₗ[ℝ] W ℓ where
  toFun h := fun b => C (tens h b)
  map_add' h h' := funext fun b => by simp [tens_add]
  map_smul' c h := funext fun b => by simp [smul_eq_C_mul, tens_C_mul]

theorem mW_w0map (α β : Fin 3) (h : V) :
    mW α β (w0map (ℓ := ℓ) h) = w0map (lRot α β h) := by
  change mW α β (fun b => C (tens h b)) = _
  rw [mW_const]
  funext b
  rw [sAct_tens]; rfl

/-- The level-zero family, polynomial in `x`. -/
def Ψ0 : V ⊗[ℝ] W ℓ := (w0map (ℓ := ℓ)).lTensor V (ZT ℓ)

theorem evx_Ψ0 (x : Fin 3 → ℝ) : evx x (Ψ0 (ℓ := ℓ)) = ward0 x := by
  rw [Ψ0, evx_lTensor, evx_ZT]; rfl

theorem evx_DT_Ψ0 (x : Fin 3 → ℝ) (α β : Fin 3) :
    evx x (DT α β (Ψ0 (ℓ := ℓ))) = -mW α β (ward0 x) := by
  rw [Ψ0, DT_lTensor, evx_lTensor, evx_DT_ZT, map_neg,
    show ward0 (ℓ := ℓ) x = w0map (zh ℓ x) from rfl, mW_w0map]

end Base

section Family

variable {Δ : ℝ}

/-- `χ ↦ (K_μ χ)_μ` on level `n + 2`. -/
def kVec (t : ℝ) (n : ℕ) : lvl ℓ (n + 2) →ₗ[ℝ] (Fin 3 → W ℓ) :=
  LinearMap.pi fun μ => kW t μ ∘ₗ (lvl ℓ (n + 2)).subtype

theorem kVec_ker (hΔ : (ℓ : ℝ) + 1 < Δ) (n : ℕ) :
    LinearMap.ker (kVec (ℓ := ℓ) (1 / (2 * Δ)) n) = ⊥ := by
  obtain ⟨ht0, ht⟩ := t_bounds hΔ
  rw [LinearMap.ker_eq_bot']
  intro χ hχ
  apply Subtype.ext
  exact eq_zero_of_kW_eq_zero ht0 ht (by omega) χ.2.1 χ.2.2 fun μ => by
    simpa [kVec] using congrFun hχ μ

/-- A linear left inverse of `χ ↦ (K_μ χ)_μ` on level `n + 2`, valued in level `n + 2`. -/
def lft (hΔ : (ℓ : ℝ) + 1 < Δ) (n : ℕ) : (Fin 3 → W ℓ) →ₗ[ℝ] W ℓ :=
  (lvl ℓ (n + 2)).subtype ∘ₗ
    Classical.choose ((kVec (1 / (2 * Δ)) n).exists_leftInverse_of_injective (kVec_ker hΔ n))

theorem lft_kW (hΔ : (ℓ : ℝ) + 1 < Δ) (n : ℕ) {χ : W ℓ} (hχ : χ ∈ lvl ℓ (n + 2)) :
    lft hΔ n (fun μ => kW (1 / (2 * Δ)) μ χ) = χ := by
  have h := Classical.choose_spec
    ((kVec (ℓ := ℓ) (1 / (2 * Δ)) n).exists_leftInverse_of_injective (kVec_ker hΔ n))
  have h2 := LinearMap.congr_fun h ⟨χ, hχ⟩
  rw [LinearMap.comp_apply, LinearMap.id_apply] at h2
  unfold lft
  rw [LinearMap.comp_apply]
  exact congrArg Subtype.val h2

/-- **The Ward family, polynomial in `x`**: `Ψ_n ∈ ℝ[x] ⊗ W ℓ` with `Ψ_n(x) = ψ_n(x)`. -/
def Ψf (hΔ : (ℓ : ℝ) + 1 < Δ) : ℕ → V ⊗[ℝ] W ℓ
  | 0 => Ψ0
  | 1 => 0
  | n + 2 => (lft hΔ n).lTensor V (∑ μ, (LinearMap.single ℝ (fun _ : Fin 3 => W ℓ) μ).lTensor V
      ((1 / (2 * Δ)) • wRWT μ (Ψf hΔ n)))

theorem evx_sum_single (x : Fin 3 → ℝ) (A : Fin 3 → V ⊗[ℝ] W ℓ) :
    evx x (∑ μ, (LinearMap.single ℝ (fun _ : Fin 3 => W ℓ) μ).lTensor V (A μ)) =
      fun μ => evx x (A μ) := by
  simp only [map_sum, evx_lTensor, LinearMap.coe_single]
  exact Finset.univ_sum_single _

theorem spinWardKet_succ_succ (hΔ : (ℓ : ℝ) + 1 < Δ) (x : Fin 3 → ℝ) (n : ℕ) (μ : Fin 3) :
    kW (1 / (2 * Δ)) μ (spinWardKet (ℓ := ℓ) Δ x (n + 2)) =
      (1 / (2 * Δ)) • wRW x μ (spinWardKet Δ x n) :=
  (isSpinWardKet_spinWardKet hΔ x).2.2.2 n μ

theorem spinWardKet_one (hΔ : (ℓ : ℝ) + 1 < Δ) (x : Fin 3 → ℝ) :
    spinWardKet (ℓ := ℓ) Δ x 1 = 0 := spinWardKet_odd hΔ x 0

theorem evx_Ψf (hΔ : (ℓ : ℝ) + 1 < Δ) (x : Fin 3 → ℝ) :
    ∀ n, evx x (Ψf hΔ n) = spinWardKet (ℓ := ℓ) Δ x n
  | 0 => by rw [Ψf, evx_Ψ0, (isSpinWardKet_spinWardKet hΔ x).2.1]
  | 1 => by rw [Ψf, map_zero, spinWardKet_one hΔ x]
  | n + 2 => by
    rw [Ψf, evx_lTensor, evx_sum_single]
    simp only [map_smul, evx_wRWT, evx_Ψf hΔ x n, ← spinWardKet_succ_succ hΔ x n]
    exact lft_kW hΔ n (spinWardKet_mem hΔ x (n + 2))

/-- **Infinitesimal rotation covariance** of the spinning Ward ket:
`L^x_{αβ} ψ_n(x) = -M_{αβ} ψ_n(x)`. -/
theorem evx_DT_Ψf (hΔ : (ℓ : ℝ) + 1 < Δ) (α β : Fin 3) :
    ∀ n x, evx x (DT α β (Ψf hΔ n)) = -mW α β (spinWardKet (ℓ := ℓ) Δ x n)
  | 0, x => by rw [Ψf, evx_DT_Ψ0, (isSpinWardKet_spinWardKet hΔ x).2.1]
  | 1, x => by rw [Ψf, map_zero, map_zero, spinWardKet_one hΔ x, map_zero, neg_zero]
  | n + 2, x => by
    obtain ⟨ht0, ht⟩ := t_bounds hΔ
    set t := 1 / (2 * Δ) with ht_def
    have hmem : ∀ y, evx y (Ψf hΔ (n + 2)) ∈ lvl ℓ (n + 2) := fun y => by
      rw [evx_Ψf]; exact spinWardKet_mem hΔ y _
    have hvm : evx x (DT α β (Ψf hΔ (n + 2))) + mW α β (spinWardKet Δ x (n + 2)) ∈
        lvl ℓ (n + 2) :=
      add_mem (evx_DT_mem hmem α β x) (mW_mem (spinWardKet_mem hΔ x _) α β)
    have hv : evx x (DT α β (Ψf hΔ (n + 2))) + mW α β (spinWardKet Δ x (n + 2)) = 0 := by
      refine eq_zero_of_kW_eq_zero ht0 ht (by omega) hvm.1 hvm.2 fun σ => ?_
      have hc : ∀ y, evx y ((kW t σ).lTensor V (Ψf hΔ (n + 2))) =
          evx y (t • wRWT σ (Ψf hΔ n)) := fun y => by
        rw [evx_lTensor, evx_Ψf, spinWardKet_succ_succ hΔ, map_smul, evx_wRWT, evx_Ψf]
      rw [map_add, ← evx_lTensor, ← DT_lTensor, evx_DT_congr hc, map_smul, map_smul,
        evx_DT_wRWT, evx_DT_Ψf hΔ α β n x, evx_Ψf, kW_mW, spinWardKet_succ_succ hΔ,
        spinWardKet_succ_succ hΔ, spinWardKet_succ_succ hΔ]
      have key := wRW_cov x α β σ (spinWardKet (ℓ := ℓ) Δ x n)
      simp only [map_neg, map_smul] at key ⊢
      split_ifs at key ⊢ <;>
        linear_combination (norm := module) t • key
    exact eq_neg_of_add_eq_zero_left hv

end Family

section Gamma

variable {Δ : ℝ}

theorem isHomogeneous_of_eval_smul {G : V} {N : ℕ}
    (h : ∀ (c : ℝ) (x : Fin 3 → ℝ), eval (c • x) G = c ^ N * eval x G) : G.IsHomogeneous N := by
  have hd : ∀ d, d ≠ N → homogeneousComponent d G = 0 := by
    intro d hd
    rcases lt_or_ge G.totalDegree d with hlt | hle
    · exact homogeneousComponent_eq_zero d G hlt
    apply MvPolynomial.funext
    intro x
    set P : Polynomial ℝ := ∑ i ∈ Finset.range (G.totalDegree + 1),
      Polynomial.C (eval x (homogeneousComponent i G)) * Polynomial.X ^ i -
        Polynomial.C (eval x G) * Polynomial.X ^ N with hP
    have hP0 : P = 0 := Polynomial.funext fun c => by
      simp only [hP, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
      rw [mul_comm (eval x G), ← h c x]
      rw [sub_eq_zero]
      conv_rhs => rw [← sum_homogeneousComponent G]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(homogeneousComponent_isHomogeneous i G).eval_smul]; ring
    have hc := congrArg (fun p : Polynomial ℝ => p.coeff d) hP0
    simp only [hP, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range] at hc
    simpa [show d < G.totalDegree + 1 by omega, hd] using hc
  rw [← sum_homogeneousComponent G]
  rcases lt_or_ge G.totalDegree N with hlt | hle
  · rw [Finset.sum_eq_zero fun i hi => hd i (by simp at hi; omega)]
    exact isHomogeneous_zero _ _ _
  · rw [Finset.sum_eq_single N (fun i _ hi => hd i hi) (fun h => by simp at h; omega)]
    exact homogeneousComponent_isHomogeneous N G

theorem sx_smul (c : ℝ) (x : Fin 3 → ℝ) : sx (c • x) = C c * sx x := by
  simp [sx, Finset.mul_sum, mul_assoc]

theorem xx_smul (c : ℝ) (x : Fin 3 → ℝ) : xx (c • x) = c ^ 2 * xx x := by
  simp [xx, Finset.mul_sum, mul_pow]

theorem zh_smul (c : ℝ) (x : Fin 3 → ℝ) : zh ℓ (c • x) = C (c ^ ℓ) * zh ℓ x := by
  rw [zh, zh, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : 2 * k ≤ ℓ := by have := Finset.mem_range.mp hk; omega
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = 2 * k + m := ⟨ℓ - 2 * k, by omega⟩
  simp only [tm, sx_smul, xx_smul, mul_pow, map_mul, map_pow, Nat.add_sub_cancel_left]
  ring

theorem ward0_smul (c : ℝ) (x : Fin 3 → ℝ) : ward0 (ℓ := ℓ) (c • x) = c ^ ℓ • ward0 x := by
  rw [show ward0 (ℓ := ℓ) (c • x) = w0map (zh ℓ (c • x)) from rfl, zh_smul, ← smul_eq_C_mul,
    map_smul]; rfl

theorem wRW_smul (c : ℝ) (x : Fin 3 → ℝ) (μ : Fin 3) (u : W ℓ) :
    wRW (c • x) μ u = c ^ 2 • wRW x μ u := by
  funext a
  simp only [wRW_apply', xx_smul, Pi.smul_apply, smul_eq_C_mul, smul_eq_mul, map_mul, map_pow,
    Fin.sum_univ_three]
  ring

theorem spinWardKet_smul (hΔ : (ℓ : ℝ) + 1 < Δ) (c : ℝ) (x : Fin 3 → ℝ) (n : ℕ) :
    spinWardKet (ℓ := ℓ) Δ (c • x) n = c ^ (ℓ + n) • spinWardKet Δ x n := by
  have hu := spinWardKet_unique (ℓ := ℓ) hΔ (c • x)
    (ψ := fun n => c ^ (ℓ + n) • spinWardKet Δ x n) ?_
  · exact (congrFun hu n).symm
  obtain ⟨hm, h0, h1, h2⟩ := isSpinWardKet_spinWardKet (ℓ := ℓ) hΔ x
  refine ⟨fun n => (lvl ℓ n).smul_mem _ (hm n), ?_, fun μ => ?_, fun n μ => ?_⟩
  · simp only [add_zero, h0, ward0_smul]
  · rw [map_smul, h1, smul_zero]
  · rw [map_smul, h2, map_smul, wRW_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    ring

/-- The overlap polynomial `x ↦ B(w, ψ_n(x))`. -/
def Gw (hΔ : (ℓ : ℝ) + 1 < Δ) (n : ℕ) (w : W ℓ) : V := phT (bt (1 / (2 * Δ)) w) (Ψf hΔ n)

theorem eval_Gw (hΔ : (ℓ : ℝ) + 1 < Δ) (n : ℕ) (w : W ℓ) (x : Fin 3 → ℝ) :
    eval x (Gw hΔ n w) = bt (1 / (2 * Δ)) w (spinWardKet Δ x n) := by
  rw [Gw, eval_phT, evx_Ψf]

theorem lRot_Gw (hΔ : (ℓ : ℝ) + 1 < Δ) (n : ℕ) (w : W ℓ) (α β : Fin 3) :
    lRot α β (Gw hΔ n w) = Gw hΔ n (mW α β w) := by
  apply MvPolynomial.funext; intro x
  rw [Gw, ← phT_DT, eval_phT, evx_DT_Ψf, eval_Gw, map_neg, bt_mW]

theorem Gw_add (hΔ : (ℓ : ℝ) + 1 < Δ) (n : ℕ) (w w' : W ℓ) :
    Gw hΔ n (w + w') = Gw hΔ n w + Gw hΔ n w' := by
  apply MvPolynomial.funext; intro x
  simp only [eval_Gw, map_add, LinearMap.add_apply]

theorem Gw_smul (hΔ : (ℓ : ℝ) + 1 < Δ) (n : ℕ) (c : ℝ) (w : W ℓ) :
    Gw hΔ n (c • w) = C c * Gw hΔ n w := by
  apply MvPolynomial.funext; intro x
  simp only [eval_Gw, map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, eval_C]

/-- `w ↦ B(w, ψ_n(x))` as a linear map into polynomials in `x`. -/
def GwL (hΔ : (ℓ : ℝ) + 1 < Δ) (n : ℕ) : W ℓ →ₗ[ℝ] V where
  toFun := Gw hΔ n
  map_add' := Gw_add hΔ n
  map_smul' c w := by rw [Gw_smul, smul_eq_C_mul]; rfl

theorem isHomogeneous_Gw (hΔ : (ℓ : ℝ) + 1 < Δ) (n : ℕ) (w : W ℓ) :
    (Gw hΔ n w).IsHomogeneous (ℓ + n) :=
  isHomogeneous_of_eval_smul fun c x => by
    rw [eval_Gw, eval_Gw, spinWardKet_smul hΔ, map_smul, smul_eq_mul]

end Gamma


section Sectors

/-- The orbital Casimir as a linear map. -/
def omgL : Module.End ℝ V := ∑ α : Fin 3, ∑ β : Fin 3, lRotL α β ∘ₗ lRotL α β

theorem omgL_apply (G : V) : omgL G = omg G := by
  simp [omgL, omg, LinearMap.sum_apply, lRotL_apply]

theorem aeval_intertwine {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] (f : M →ₗ[ℝ] N) (A : Module.End ℝ M) (B : Module.End ℝ N)
    (h : ∀ m, f (A m) = B (f m)) (p : Polynomial ℝ) (m : M) :
    f (Polynomial.aeval A p m) = Polynomial.aeval B p (f m) := by
  have hpow : ∀ k (m : M), f ((A ^ k) m) = (B ^ k) (f m) := by
    intro k
    induction k with
    | zero => intro m; rfl
    | succ k ih =>
      intro m
      rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih, h]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply,
      map_smul, hpow]

theorem aeval_mem {M : Type*} [AddCommGroup M] [Module ℝ M] (U : Submodule ℝ M)
    (A : Module.End ℝ M) (hA : ∀ m ∈ U, A m ∈ U) (p : Polynomial ℝ) {m : M} (hm : m ∈ U) :
    Polynomial.aeval A p m ∈ U := by
  have hpow : ∀ k (m : M), m ∈ U → (A ^ k) m ∈ U := by
    intro k
    induction k with
    | zero => intro m hm; exact hm
    | succ k ih => intro m hm; rw [pow_succ, mul_apply_eq_comp]; exact ih _ (hA m hm)
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply]; exact U.add_mem hp hq
  | monomial k a =>
    rw [Polynomial.aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply]
    exact U.smul_mem a (hpow k m hm)

theorem lRot_C (α β : Fin 3) (c : ℝ) : lRot α β (C c) = 0 := by simp [lRot]

theorem lRot_mul_of_inv {h : V} (hh : ∀ α β, lRot α β h = 0) (α β : Fin 3) (g : V) :
    lRot α β (h * g) = h * lRot α β g := by
  rw [lRot_mul, hh, zero_mul, zero_add]

theorem omg_mul_of_inv {h : V} (hh : ∀ α β, lRot α β h = 0) (g : V) :
    omg (h * g) = h * omg g := by
  simp only [omg, lRot_mul_of_inv hh, Finset.mul_sum]

theorem omg_lRot (α β : Fin 3) (f : V) : omg (lRot α β f) = lRot α β (omg f) := by
  rw [omg, sum_lRot_lRot, omg, sum_lRot_lRot]
  simp only [← lRotL_apply, map_sub]
  simp only [lRotL_apply, lRot_mul, lRot_C, lRot_x2, lap_lRot, eul_lRot]
  ring

/-- `(Ω + 2N(N+1)) G = 2 y² ∇² G` on homogeneous `G` of degree `N`. -/
theorem omg_homog {G : V} {N : ℕ} (hG : G.IsHomogeneous N) :
    omg G = C 2 * x2 * lap G - C (2 * ((N : ℝ) * (N + 1))) * G := by
  rw [omg, sum_lRot_lRot, eul_of_isHomogeneous hG, eul_C_mul, eul_of_isHomogeneous hG]
  simp only [map_mul, map_add, map_natCast, map_one, map_ofNat]
  ring

/-- The eigenvalue `-2d(d+1)`. -/
def rEig (d : ℕ) : ℝ := -(2 * ((d : ℝ) * (d + 1)))

theorem rEig_injOn (s : Finset ℕ) : Set.InjOn rEig s := by
  intro a _ b _ h
  simp only [rEig, neg_inj] at h
  have h2 : ((a : ℝ) - b) * (a + b + 1) = 0 := by linear_combination h / 2
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact_mod_cast sub_eq_zero.mp h3
  · have : (0 : ℝ) < a + b + 1 := by positivity
    linarith

/-- **The Casimir annihilator:** `∏_{d ≤ N} (Ω + 2d(d+1))` kills homogeneous polynomials of
degree `N`. -/
theorem aeval_nodal_omg : ∀ (N : ℕ) {G : V}, G.IsHomogeneous N →
    Polynomial.aeval omgL (Lagrange.nodal (Finset.range (N + 1)) rEig) G = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro G hG
    have hx : ∀ γ δ, lRot γ δ (C 2 * x2) = 0 := fun γ δ => by
      rw [lRot_mul, lRot_C, lRot_x2]; ring
    have hcomm : ∀ g, LinearMap.mulLeft ℝ (C 2 * x2) (omgL g) =
        omgL (LinearMap.mulLeft ℝ (C 2 * x2) g) := fun g => by
      simp only [LinearMap.mulLeft_apply, omgL_apply, omg_mul_of_inv hx]
    have hsplit : ∀ M, Lagrange.nodal (Finset.range (M + 1)) rEig =
        Lagrange.nodal (Finset.range M) rEig * (Polynomial.X - Polynomial.C (rEig M)) := by
      intro M; simp only [Lagrange.nodal, Finset.prod_range_succ]
    rw [hsplit, map_mul, mul_apply_eq_comp]
    have h1 : Polynomial.aeval omgL (Polynomial.X - Polynomial.C (rEig N)) G =
        C 2 * x2 * lap G := by
      simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply,
        Module.algebraMap_end_apply, omgL_apply, omg_homog hG, rEig, smul_eq_C_mul]
      simp only [map_neg]; ring
    rw [h1, ← LinearMap.mulLeft_apply (R := ℝ), ← aeval_intertwine _ omgL omgL
      hcomm]
    rcases lt_or_ge N 2 with hN | hN
    · rw [lap_eq_zero_of_lt_two hG hN, map_zero, map_zero]
    · obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
      have hg : (lap G).IsHomogeneous M := by simpa using isHomogeneous_lap hG
      rw [show M + 2 = (M + 1) + 1 from rfl, hsplit (M + 1),
        mul_comm (Lagrange.nodal (Finset.range (M + 1)) rEig), map_mul, mul_apply_eq_comp,
        ih M (by omega) hg, map_zero, map_zero]

end Sectors

section Addition

variable {Δ : ℝ}

theorem casW_mem {n : ℕ} {u : W ℓ} (hu : u ∈ lvl ℓ n) : casW u ∈ lvl ℓ n := by
  simp only [casW, LinearMap.sum_apply, LinearMap.comp_apply]
  exact Submodule.sum_mem _ fun α _ => Submodule.sum_mem _ fun β _ => mW_mem (mW_mem hu α β) α β

theorem Gw_casW (hΔ : (ℓ : ℝ) + 1 < Δ) (n : ℕ) (w : W ℓ) :
    Gw hΔ n (casW w) = omgL (Gw hΔ n w) := by
  have hc : casW w = ∑ α, ∑ β, mW α β (mW α β w) := by
    simp [casW, LinearMap.sum_apply]
  rw [hc, omgL_apply, omg]
  change GwL hΔ n _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  change Gw hΔ n (mW α β (mW α β w)) = _
  rw [← lRot_Gw, ← lRot_Gw]

theorem Gw_aeval (hΔ : (ℓ : ℝ) + 1 < Δ) (n : ℕ) (p : Polynomial ℝ) (w : W ℓ) :
    Gw hΔ n (Polynomial.aeval casW p w) = Polynomial.aeval omgL p (Gw hΔ n w) :=
  aeval_intertwine (GwL hΔ n) casW omgL (fun w => Gw_casW hΔ n w) p w

theorem bt_aeval_casW (t : ℝ) (p : Polynomial ℝ) (w u : W ℓ) :
    bt t (Polynomial.aeval casW p w) u = bt t w (Polynomial.aeval casW p u) := by
  have hpow : ∀ k (w u : W ℓ), bt t ((casW ^ k) w) u = bt t w ((casW ^ k) u) := by
    intro k
    induction k with
    | zero => intro w u; rfl
    | succ k ih =>
      intro w u
      rw [pow_succ, mul_apply_eq_comp, ih, bt_casW, ← mul_apply_eq_comp, ← pow_succ',
        pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply,
      map_smul, LinearMap.smul_apply, hpow]

theorem Gw_zero (hΔ : (ℓ : ℝ) + 1 < Δ) (n : ℕ) : Gw hΔ n (0 : W ℓ) = 0 :=
  (GwL hΔ n).map_zero

/-- **The spin content of `ψ_n(e₃)` is at most `ℓ + n`:** `∏_{d ≤ ℓ+n} (casW + 2d(d+1))`
kills it. -/
theorem aeval_nodal_casW (hΔ : (ℓ : ℝ) + 1 < Δ) (n : ℕ) :
    Polynomial.aeval casW (Lagrange.nodal (Finset.range (ℓ + n + 1)) rEig)
      (spinWardKet (ℓ := ℓ) Δ e3 n) = 0 := by
  set p := Lagrange.nodal (Finset.range (ℓ + n + 1)) rEig
  set v := Polynomial.aeval casW p (spinWardKet (ℓ := ℓ) Δ e3 n) with hv_def
  have hv : v ∈ lvl ℓ n :=
    aeval_mem _ casW (fun _ hm => casW_mem hm) p (spinWardKet_mem hΔ e3 n)
  by_contra h0
  have hpos := bt_lvl_pos hΔ hv h0
  have hz : bt (1 / (2 * Δ)) v v = 0 := by
    conv_lhs => rw [hv_def]
    rw [← bt_aeval_casW, ← eval_Gw hΔ, Gw_aeval,
      aeval_nodal_omg (ℓ + n) (isHomogeneous_Gw hΔ n _), map_zero]
  linarith

/-- The sector components `P_j = L_j(casW) ψ_n(e₃)` (Lagrange projectors). -/
def secP (Δ : ℝ) (n j : ℕ) : W ℓ :=
  if j ∈ Finset.range (ℓ + n + 1) then
    Polynomial.aeval casW (Lagrange.basis (Finset.range (ℓ + n + 1)) rEig j)
      (spinWardKet (ℓ := ℓ) Δ e3 n)
  else 0

theorem secP_sector (hΔ : (ℓ : ℝ) + 1 < Δ) (n j : ℕ) : IsSpinSector n j (secP (ℓ := ℓ) Δ n j) := by
  by_cases hj : j ∈ Finset.range (ℓ + n + 1)
  · simp only [secP, hj, ↓reduceIte]
    refine ⟨aeval_mem _ casW (fun _ hm => casW_mem hm) _ (spinWardKet_mem hΔ e3 n), ?_⟩
    have key : (Polynomial.X - Polynomial.C (rEig j)) *
        Lagrange.basis (Finset.range (ℓ + n + 1)) rEig j =
        Polynomial.C (Lagrange.nodalWeight (Finset.range (ℓ + n + 1)) rEig j) *
          Lagrange.nodal (Finset.range (ℓ + n + 1)) rEig := by
      rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hj, ← Lagrange.nodal_erase_eq_nodal_div hj,
        Lagrange.nodal_eq_mul_nodal_erase hj]
      ring
    have h := congrArg (fun q => Polynomial.aeval casW q (spinWardKet (ℓ := ℓ) Δ e3 n)) key
    simp only [map_mul, mul_apply_eq_comp, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      LinearMap.sub_apply, Module.algebraMap_end_apply] at h
    rw [aeval_nodal_casW hΔ n, smul_zero, sub_eq_zero] at h
    rw [h, rEig]
  · simp only [secP, hj, ↓reduceIte]
    exact ⟨(lvl ℓ n).zero_mem, by rw [map_zero, smul_zero]⟩

theorem sum_secP (Δ : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (ℓ + n + 1), secP (ℓ := ℓ) Δ n j = spinWardKet (ℓ := ℓ) Δ e3 n := by
  have h : ∀ j ∈ Finset.range (ℓ + n + 1), secP (ℓ := ℓ) Δ n j =
      Polynomial.aeval casW (Lagrange.basis (Finset.range (ℓ + n + 1)) rEig j)
        (spinWardKet (ℓ := ℓ) Δ e3 n) := fun j hj => by simp only [secP, hj, ↓reduceIte]
  rw [Finset.sum_congr rfl h, ← LinearMap.sum_apply, ← map_sum,
    Lagrange.sum_basis (rEig_injOn _) ⟨0, by simp⟩, map_one]
  rfl

theorem mW01_spinWardKet_e3 (hΔ : (ℓ : ℝ) + 1 < Δ) (n : ℕ) :
    mW 0 1 (spinWardKet (ℓ := ℓ) Δ e3 n) = 0 := by
  have h := jW_spinWardKet (ℓ := ℓ) hΔ e3 n 0 1
  simp only [jW, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, xx_e3,
    one_smul] at h
  simpa [e3] using h

theorem lRot01_Gw_secP (hΔ : (ℓ : ℝ) + 1 < Δ) (n j : ℕ) :
    lRot 0 1 (Gw hΔ n (secP (ℓ := ℓ) Δ n j)) = 0 := by
  by_cases hj : j ∈ Finset.range (ℓ + n + 1)
  · simp only [secP, hj, ↓reduceIte]
    rw [Gw_aeval, ← lRotL_apply,
      aeval_intertwine (lRotL 0 1) omgL omgL (fun g => by
        rw [omgL_apply, omgL_apply, lRotL_apply, lRotL_apply, omg_lRot]),
      lRotL_apply, lRot_Gw, mW01_spinWardKet_e3 hΔ n, Gw_zero, map_zero]
  · simp only [secP, hj, ↓reduceIte, Gw_zero, lRot, map_zero, mul_zero, sub_zero]

theorem omg_Gw_secP (hΔ : (ℓ : ℝ) + 1 < Δ) (n j : ℕ) :
    omg (Gw hΔ n (secP (ℓ := ℓ) Δ n j)) =
      C (-(2 * ((j : ℝ) * (j + 1)))) * Gw hΔ n (secP (ℓ := ℓ) Δ n j) := by
  rw [← omgL_apply, ← Gw_casW, (secP_sector hΔ n j).2, Gw_smul]

/-- **P39-C4c: the spinning addition theorem** (#118's named Prop), for every spin `ℓ`. -/
theorem spinWardAddition (ℓ : ℕ) : SpinWardAddition ℓ := by
  intro Δ hΔ n
  refine ⟨secP (ℓ := ℓ) Δ n, secP_sector hΔ n, (sum_secP (ℓ := ℓ) Δ n).symm,
    fun j hj x hx hx1 => ?_⟩
  set G := Gw hΔ n (secP (ℓ := ℓ) Δ n j) with hG_def
  have hG := isHomogeneous_Gw hΔ n (secP (ℓ := ℓ) Δ n j)
  have h01 := lRot01_Gw_secP hΔ n j
  have hxeq : x = ![x 0, 0, x 2] := by
    funext i; fin_cases i <;> simp [hx1]
  have hab : x 0 ^ 2 + x 2 ^ 2 = 1 := by
    simpa [xx, Fin.sum_univ_three, hx1] using hx
  obtain ⟨hv, hd⟩ := zonal_legendre hG h01 (omg_Gw_secP hΔ n j) hab
  rw [← hxeq] at hv hd
  have h12 : eval x (lRot 1 2 G) = 0 := by
    rw [hxeq]; exact lRot12_plane h01 (x 0) (x 2)
  have he3 : eval e3 G = bt (1 / (2 * Δ)) (secP (ℓ := ℓ) Δ n j) (secP (ℓ := ℓ) Δ n j) := by
    rw [hG_def, eval_Gw, ← sum_secP (ℓ := ℓ) Δ n, bt_sector_sum _ (secP_sector hΔ n) hj]
  have hM : ∀ α β, qfS Δ n (secP (ℓ := ℓ) Δ n j) (mW α β (spinWardKet Δ x n)) =
      -((2 * Δ) ^ n * eval x (lRot α β G)) := by
    intro α β
    rw [qfS, hG_def, lRot_Gw, eval_Gw, bt_mW]
    ring
  rw [← hG_def] at hv hd h01
  have hL : ∀ α β, eval x (lRot α β G) = -(eval e3 G * ((e3 α * x β - e3 β * x α) *
      (Polynomial.derivative (legP j)).eval (x 2))) := by
    intro α β
    fin_cases α <;> fin_cases β <;>
      simp [lRot_self, lRot_swap 0 1 G, lRot_swap 2 0 G, lRot_swap 1 2 G, h01, hd, h12, e3,
        hx1] <;> ring
  refine ⟨?_, fun α β => ?_⟩
  · rw [qfS, qfS, ← eval_Gw hΔ, ← hG_def, hv, he3]; ring
  · rw [hM, hL, qfS, ← he3]; ring

end Addition

/-! ## Corollaries: the spinning P39 inputs, unconditionally -/

section Corollaries

/-- #116's named Prop `HRWardCompletenessSpin ℓ`, proved for every even `ℓ`. -/
theorem hrWardCompletenessSpin {ℓ : ℕ} (hℓ : Even ℓ) : HRWardCompletenessSpin ℓ :=
  hrWardCompletenessSpin_of_addition hℓ (spinWardAddition ℓ)

/-- #101's completeness Prop `HRVermaCompleteness ℓ`, proved for every `ℓ ≥ 1`. -/
theorem hrVermaCompleteness_spin {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : HRVermaCompleteness ℓ :=
  hrVermaCompleteness_of_addition hℓ (spinWardAddition ℓ)

/-- `RadialGegenbauerPositivity ℓ`, proved for every `ℓ ≥ 1`. -/
theorem radialGegenbauerPositivity_spin {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : RadialGegenbauerPositivity ℓ :=
  radialGegenbauerPositivity_of_addition hℓ (spinWardAddition ℓ)

/-- **`RadialGegenbauerPositivity ℓ` for every spin `ℓ`** (scalar case from #113). -/
theorem radialGegenbauerPositivity_all (ℓ : ℕ) : RadialGegenbauerPositivity ℓ := by
  rcases ℓ with _ | ℓ
  · exact radialGegenbauerPositivity_zero
  · exact radialGegenbauerPositivity_spin (by omega)

/-- **Headline (`Δ_ε < 73/50`, `ν < 50/77`)** with every Ward, Casimir-sector and addition-theorem
input proved: only the Casimir recursion `CasimirFormalB2Exact` (`ℓ ≥ 6`) remains. -/
theorem bootstrap3d_ising_lambda7_ward_gap_and_nu_bound_spin_proved
    (hP : ∀ ℓ : ℕ, 6 ≤ ℓ → Even ℓ → CasimirFormalB2Exact ℓ)
    (S : Unitary3DCrossingSolution7RP ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (73 : ℝ) / 50 ∧
      1 / (3 - S.dim i) < (50 : ℝ) / 77 :=
  bootstrap3d_ising_lambda7_ward_gap_and_nu_bound_spin_addition hP
    (fun ℓ _ _ => spinWardAddition ℓ) S

end Corollaries

end VermaSpin

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
