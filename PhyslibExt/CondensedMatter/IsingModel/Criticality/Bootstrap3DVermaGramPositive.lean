/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHRGramAlgebra
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.List.Sort

/-!
# Unitarity of the scalar `d = 3` Verma module (P39-C2, scalar sector)

`Bootstrap3DHRGramAlgebra` (#101) names `VermaGramPositive Δ ℓ`: every linearly independent
reduced family of level-`n` descendants of a spin-`ℓ` primary has a positive definite Gram
matrix. This module proves it for the **scalar** (`ℓ = 0`) at **every level** when `Δ > 1/2`,
the sharp bound (`not_vermaGramPositive_scalar` of #101 shows it fails for `0 < Δ < 1/2`).

## Route

* `VermaPoly`: the polynomial model. Descendants `P_{w₁} ⋯ P_{wₙ} |Δ⟩` are polynomials in
  `ℝ[x₀, x₁, x₂]`, and `K_μ` acts as
  `kOp Δ μ = 2Δ ∂_μ + 2 (x·∂) ∂_μ - x_μ ∇²` (`kOp_comm`: the `K`s commute). The pairing
  `qf Δ p q = (p(K) q)(0)` (`leftF`, built from any commuting triple of operators) satisfies
  `qf (x_μ p) q = qf p (K_μ q)`; the Fischer pairing `ff = (p(∂) q)(0)` is the `Δ → ∞` model,
  symmetric (`ff_symm`) and positive (`ff_self_pos`).
* `qf_harmonic`: for harmonic `h` of degree `n`, `qf h = c_n · ff h` with
  `c_n = 2ⁿ (Δ)_n` (`cn`).
* `lam = ∑ K_ν K_ν` is the adjoint of multiplication by `x²` (`qf_x2_mul`), with the closed form
  `lam_apply`, and acts on `x^{2k+2} h_j` by the eigenvalue
  `mu Δ k j = e_{k+1} ((2Δ - 1)(2Δ + 2(2k + j)) + e_k)`, `e_k = 2k(2k + 2j + 1)`
  (`lam_x2pow`); `mu > 0` iff the factor `2Δ - 1 > 0` (`mu_pos`).
* `harmonic_decomp`: every homogeneous `p` of degree `n` is `∑_k x^{2k} h_k` with `h_k`
  harmonic of degree `n - 2k` (constructive, by induction on `n` through `∇²`).
* `qf_ortho` / `qf_diag` / `qf_expand`: the sectors are `qf`-orthogonal and
  `qf (x^{2k} h)(x^{2k} h') = (∏_{i<k} mu_i) c_j ff h h'`. Hence `qf_self_pos` (`Δ > 1/2`)
  and `qf_symm`.
* Bridge: `vermaGram_scalar`: #101's `vermaGram Δ (tensorS 0) x a w b = qf Δ (wp x) (wp w)`
  with `wp w = ∏ x_{w_i}`, proved from the `kDual` / `mDual` recursions (`kDual_poly`,
  `mDual_poly`). Reduced families (sorted words) give distinct monomials, so a nonzero
  combination is a nonzero polynomial (`vecPoly_ne_zero`).

## Main results

* `vermaGramPositive_scalar : 1 / 2 < Δ → VermaGramPositive Δ 0` (P39-C2 for `ℓ = 0`).
* `bootstrap3d_ising_lambda7_verma_gap_and_nu_bound_spinning`: #101's `Λ = 7` headline with the
  unitarity hypothesis needed only for spins `ℓ ≥ 2`.

## Not proved here

`VermaGramPositive Δ ℓ` for `ℓ ≥ 2` (tensor primaries) stays a hypothesis, and
`HRVermaCompleteness` (with the external state a free field, as in #101) is unchanged.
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

/-- Polynomials in `x₀, x₁, x₂`: the descendant states of a scalar primary. -/
abbrev V := MvPolynomial (Fin 3) ℝ

/-- The Euler operator `x·∂`. -/
noncomputable def eul : V →ₗ[ℝ] V :=
  ∑ ν : Fin 3, LinearMap.mulLeft ℝ (X ν) ∘ₗ (pderiv ν).toLinearMap
/-- The Laplacian `∇²`. -/
noncomputable def lap : V →ₗ[ℝ] V :=
  ∑ ν : Fin 3, (pderiv ν).toLinearMap ∘ₗ (pderiv ν).toLinearMap

theorem eul_apply (f : V) : eul f = ∑ ν : Fin 3, X ν * pderiv ν f := by
  simp [eul, LinearMap.sum_apply]
theorem lap_apply (f : V) : lap f = ∑ ν : Fin 3, pderiv ν (pderiv ν f) := by
  simp [lap, LinearMap.sum_apply]

theorem pderiv_X_mul (a b : Fin 3) (h : V) :
    pderiv a (X b * h) = (if a = b then h else 0) + X b * pderiv a h := by
  rw [pderiv_mul, pderiv_X]; by_cases hab : a = b <;> simp [hab, eq_comm]

theorem eul_C_mul (c : ℝ) (h : V) : eul (C c * h) = C c * eul h := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]
theorem lap_C_mul (c : ℝ) (h : V) : lap (C c * h) = C c * lap h := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

theorem pderiv_eul (a : Fin 3) (h : V) : pderiv a (eul h) = pderiv a h + eul (pderiv a h) := by
  simp only [eul_apply, map_sum, pderiv_X_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, pderiv_comm a]

theorem pderiv_lap (a : Fin 3) (h : V) : pderiv a (lap h) = lap (pderiv a h) := by
  simp only [lap_apply, map_sum, pderiv_comm a]

theorem eul_X_mul (b : Fin 3) (h : V) : eul (X b * h) = X b * h + X b * eul h := by
  simp only [eul_apply, pderiv_X_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · simp [mul_ite]
  · exact Finset.sum_congr rfl fun _ _ => by ring

theorem lap_X_mul (b : Fin 3) (h : V) : lap (X b * h) = X b * lap h + 2 * pderiv b h := by
  simp only [lap_apply, pderiv_X_mul, map_add, apply_ite (pderiv _), map_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  ring

theorem lap_eul (h : V) : lap (eul h) = 2 * lap h + eul (lap h) := by
  conv_lhs => rw [eul_apply]
  simp only [map_sum, lap_X_mul, Finset.sum_add_distrib]
  rw [eul_apply]
  simp only [pderiv_lap]
  rw [lap_apply h, Finset.mul_sum]
  ring

/-- `K_μ` on the scalar Verma module: `2Δ ∂_μ + 2 (x·∂) ∂_μ - x_μ ∇²`. -/
noncomputable def kOp (Δ : ℝ) (μ : Fin 3) : V →ₗ[ℝ] V :=
  (2 * Δ) • (pderiv μ).toLinearMap + (2 : ℝ) • (eul ∘ₗ (pderiv μ).toLinearMap) -
    LinearMap.mulLeft ℝ (X μ) ∘ₗ lap

theorem kOp_apply (Δ : ℝ) (μ : Fin 3) (f : V) :
    kOp Δ μ f = C (2 * Δ) * pderiv μ f + C 2 * eul (pderiv μ f) - X μ * lap f := by
  simp [kOp, smul_eq_C_mul]

theorem pderiv_kOp (Δ : ℝ) (μ ν : Fin 3) (f : V) :
    pderiv μ (kOp Δ ν f) = C (2 * Δ + 2) * pderiv μ (pderiv ν f) +
      C 2 * eul (pderiv μ (pderiv ν f)) - (if μ = ν then lap f else 0) -
      X ν * lap (pderiv μ f) := by
  rw [kOp_apply, map_sub, map_add, pderiv_C_mul, pderiv_C_mul, pderiv_eul, pderiv_X_mul,
    pderiv_lap, map_add]
  ring

theorem lap_kOp (Δ : ℝ) (ν : Fin 3) (f : V) :
    lap (kOp Δ ν f) = C (2 * Δ + 2) * pderiv ν (lap f) + C 2 * eul (pderiv ν (lap f)) -
      X ν * lap (lap f) := by
  rw [kOp_apply, map_sub, map_add, lap_C_mul, lap_C_mul, lap_eul, lap_X_mul, pderiv_lap,
    C_add]
  simp only [map_ofNat]; ring

/-- **The special conformal generators commute.** -/
theorem kOp_comm (Δ : ℝ) (μ ν : Fin 3) (f : V) :
    kOp Δ μ (kOp Δ ν f) = kOp Δ ν (kOp Δ μ f) := by
  rw [kOp_apply, kOp_apply Δ ν (kOp Δ μ f), pderiv_kOp, pderiv_kOp, lap_kOp, lap_kOp]
  simp only [map_add, map_sub, eul_C_mul, eul_X_mul, pderiv_comm ν μ, apply_ite eul, map_zero,
    ← pderiv_lap]
  by_cases h : μ = ν
  · subst h; rfl
  · simp only [h, Ne.symm h, ite_false]; ring


/-! ## Left functionals from commuting operators -/

/-- The constant coefficient as a linear functional. -/
noncomputable def cst : V →ₗ[ℝ] ℝ := lcoeff ℝ 0

theorem cst_apply (p : V) : cst p = constantCoeff p := by
  rfl

/-- `A₀^{s₀} A₁^{s₁} A₂^{s₂}`. -/
noncomputable def opMono (A : Fin 3 → Module.End ℝ V) (s : Fin 3 →₀ ℕ) : Module.End ℝ V :=
  A 0 ^ s 0 * A 1 ^ s 1 * A 2 ^ s 2

/-- The left functional `p ↦ cst ∘ p(A)`. -/
noncomputable def leftF (A : Fin 3 → Module.End ℝ V) : V →ₗ[ℝ] (V →ₗ[ℝ] ℝ) :=
  Finsupp.lsum ℝ (fun s : Fin 3 →₀ ℕ => LinearMap.smulRight LinearMap.id (cst ∘ₗ opMono A s))
    ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

theorem leftF_monomial (A : Fin 3 → Module.End ℝ V) (s : Fin 3 →₀ ℕ) (r : ℝ) :
    leftF A (monomial s r) = r • (cst ∘ₗ opMono A s) :=
  sum_monomial_eq <| by simp

theorem leftF_C (A : Fin 3 → Module.End ℝ V) (r : ℝ) (q : V) :
    leftF A (C r) q = r * constantCoeff q := by
  rw [C_apply, leftF_monomial]
  simp [opMono, cst_apply]

theorem opMono_add_single (A : Fin 3 → Module.End ℝ V) (hA : ∀ i j, Commute (A i) (A j))
    (s : Fin 3 →₀ ℕ) (μ : Fin 3) :
    opMono A (s + Finsupp.single μ 1) = opMono A s * A μ := by
  have c : ∀ i (t : Fin 3 →₀ ℕ), Commute (A i) (opMono A t) := fun i t =>
    (((hA i 0).pow_right _).mul_right ((hA i 1).pow_right _)).mul_right ((hA i 2).pow_right _)
  rw [← (c μ s).eq]
  unfold opMono
  fin_cases μ <;> simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] <;>
    norm_num <;> simp only [pow_succ', mul_assoc]
  · calc A 0 ^ s 0 * (A 1 * A 1 ^ s 1 * A 2 ^ s 2)
          = (A 0 ^ s 0 * A 1) * (A 1 ^ s 1 * A 2 ^ s 2) := by simp only [mul_assoc]
        _ = (A 1 * A 0 ^ s 0) * (A 1 ^ s 1 * A 2 ^ s 2) := by
          rw [((hA 1 0).pow_right (s 0)).eq]
        _ = _ := by simp only [mul_assoc]
  · calc A 0 ^ s 0 * (A 1 ^ s 1 * A 2) * A 2 ^ s 2
          = (A 0 ^ s 0 * A 1 ^ s 1) * A 2 * A 2 ^ s 2 := by simp only [mul_assoc]
        _ = A 2 * (A 0 ^ s 0 * A 1 ^ s 1) * A 2 ^ s 2 := by
          rw [((hA 2 0).pow_right (s 0) |>.mul_right ((hA 2 1).pow_right (s 1))).eq]
        _ = _ := by simp only [mul_assoc]

theorem leftF_X_mul (A : Fin 3 → Module.End ℝ V) (hA : ∀ i j, Commute (A i) (A j))
    (μ : Fin 3) (p q : V) : leftF A (X μ * p) q = leftF A p (A μ q) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s r =>
    rw [X, monomial_mul_monomial, one_mul, add_comm, leftF_monomial, leftF_monomial,
      opMono_add_single A hA]
    rfl
  | add p p' hp hp' => simp only [mul_add, map_add, LinearMap.add_apply, hp, hp']


/-! ## The Fischer pairing and the scalar Verma pairing -/

/-- `∂_μ` as an endomorphism. -/
noncomputable def dOp (μ : Fin 3) : Module.End ℝ V := (pderiv μ).toLinearMap

theorem dOp_comm (i j : Fin 3) : Commute (dOp i) (dOp j) :=
  LinearMap.ext fun p => pderiv_comm i j p

theorem kOp_commute (Δ : ℝ) (i j : Fin 3) : Commute (kOp Δ i) (kOp Δ j) :=
  LinearMap.ext fun p => kOp_comm Δ i j p

/-- The Fischer pairing `⟨p, q⟩_F = (p(∂) q)(0)`. -/
noncomputable def ff : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := leftF dOp

/-- The scalar Verma pairing `⟨p(P) Δ | q(P) Δ⟩ = (p(K) q)(0)`. -/
noncomputable def qf (Δ : ℝ) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := leftF (kOp Δ)

theorem ff_X_mul (μ : Fin 3) (p q : V) : ff (X μ * p) q = ff p (pderiv μ q) :=
  leftF_X_mul dOp dOp_comm μ p q

theorem qf_X_mul (Δ : ℝ) (μ : Fin 3) (p q : V) : qf Δ (X μ * p) q = qf Δ p (kOp Δ μ q) :=
  leftF_X_mul (kOp Δ) (kOp_commute Δ) μ p q

theorem ff_C (r : ℝ) (q : V) : ff (C r) q = r * constantCoeff q := leftF_C _ r q

theorem qf_C (Δ r : ℝ) (q : V) : qf Δ (C r) q = r * constantCoeff q := leftF_C _ r q

/-- Right recursion of the Fischer pairing: `⟨p, x_μ q⟩_F = ⟨∂_μ p, q⟩_F`. -/
theorem ff_mul_X (μ : Fin 3) (p q : V) : ff p (X μ * q) = ff (pderiv μ p) q := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C r => simp [ff_C]
  | add p p' hp hp' => simp only [map_add, LinearMap.add_apply, hp, hp']
  | mul_X p ρ ih =>
    rw [mul_comm, ff_X_mul, pderiv_X_mul, map_add, ih, pderiv_mul, pderiv_X, mul_comm,
      ← ff_X_mul, map_add, LinearMap.add_apply]
    by_cases h : μ = ρ
    · subst h; simp
    · simp [Ne.symm h]

/-- The Fischer pairing is symmetric. -/
theorem ff_symm (p q : V) : ff p q = ff q p := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C r =>
    induction q using MvPolynomial.induction_on with
    | C r' => simp [ff_C, mul_comm]
    | add q q' hq hq' => simp only [map_add, LinearMap.add_apply, hq, hq']
    | mul_X q ρ _ => rw [mul_comm, ff_X_mul, ff_C]; simp
  | add p p' hp hp' => simp only [map_add, LinearMap.add_apply, hp, hp']
  | mul_X p ρ ih => rw [mul_comm, ff_X_mul, ih, ff_mul_X]

/-- Euler's identity for a homogeneous polynomial, as `eul`. -/
theorem eul_of_isHomogeneous {p : V} {n : ℕ} (hp : p.IsHomogeneous n) :
    eul p = C (n : ℝ) * p := by
  rw [eul_apply, hp.sum_X_mul_pderiv, nsmul_eq_mul, map_natCast]

/-- The Fischer pairing is positive definite on homogeneous polynomials. -/
theorem ff_self_pos {p : V} {n : ℕ} (hp : p.IsHomogeneous n) (h0 : p ≠ 0) : 0 < ff p p := by
  induction n generalizing p with
  | zero =>
    obtain ⟨c, rfl⟩ : ∃ c, p = C c :=
      ⟨_, totalDegree_eq_zero_iff_eq_C.mp
        ((totalDegree_zero_iff_isHomogeneous (σ := Fin 3)).mpr hp)⟩
    have hc : c ≠ 0 := fun h => h0 (by simp [h])
    rw [ff_C, constantCoeff_C]; exact mul_self_pos.mpr hc
  | succ n ih =>
    have hd : ∀ i, (pderiv i p).IsHomogeneous n := fun i => by
      simpa using hp.pderiv (i := i)
    have hnn : ∀ i, 0 ≤ ff (pderiv i p) (pderiv i p) := fun i => by
      by_cases hz : pderiv i p = 0
      · simp [hz]
      · exact (ih (hd i) hz).le
    have key : ((n : ℝ) + 1) * ff p p = ∑ i, ff (pderiv i p) (pderiv i p) := by
      have e := eul_of_isHomogeneous hp
      rw [eul_apply] at e
      have : ff (C ((n : ℝ) + 1) * p) p = ff (∑ i, X i * pderiv i p) p := by
        rw [e]; push_cast; rfl
      rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, smul_eq_mul] at this
      rw [this, map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [ff_X_mul]
    obtain ⟨i, hi⟩ : ∃ i, pderiv i p ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have e := eul_of_isHomogeneous hp
      simp only [eul_apply, hcon, mul_zero, Finset.sum_const_zero] at e
      apply h0
      have : (C ((n + 1 : ℕ) : ℝ) : V) ≠ 0 := by rw [Ne, C_eq_zero]; positivity
      exact (mul_eq_zero.mp e.symm).resolve_left this
    have hpos : 0 < ∑ i, ff (pderiv i p) (pderiv i p) :=
      Finset.sum_pos' (fun i _ => hnn i) ⟨i, Finset.mem_univ _, ih (hd i) hi⟩
    rw [← key] at hpos
    exact pos_of_mul_pos_right hpos (by positivity)


/-! ## `x²`, the harmonic bra, and the lowering operator -/

/-- `x² = ∑ x_ν²`. -/
noncomputable def x2 : V := ∑ ν : Fin 3, X ν * X ν

theorem isHomogeneous_x2 : x2.IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun ν _ => (isHomogeneous_X ℝ ν).mul (isHomogeneous_X ℝ ν)

theorem lap_x2_mul (f : V) : lap (x2 * f) = x2 * lap f + C 4 * eul f + C 6 * f := by
  simp only [x2, Finset.sum_mul, map_sum, mul_assoc, lap_X_mul, pderiv_X_mul, ite_true]
  rw [eul_apply]
  simp only [Fin.sum_univ_three, map_ofNat]
  ring

/-- `Λ = ∑_ν K_ν K_ν`, the adjoint of multiplication by `x²` for the Verma pairing. -/
noncomputable def lam (Δ : ℝ) (g : V) : V := ∑ ν : Fin 3, kOp Δ ν (kOp Δ ν g)

theorem qf_x2_mul (Δ : ℝ) (p q : V) : qf Δ (x2 * p) q = qf Δ p (lam Δ q) := by
  simp only [x2, lam, Finset.sum_mul, map_sum, LinearMap.sum_apply, mul_assoc, qf_X_mul]

theorem sum_X_mul_eul_pderiv (u : V) :
    ∑ μ : Fin 3, X μ * eul (pderiv μ u) = eul (eul u) - eul u := by
  conv_rhs => rw [eul_apply u]
  simp only [map_sum, eul_X_mul, Finset.sum_add_distrib]
  ring

theorem lam_apply (Δ : ℝ) (g : V) :
    lam Δ g = C (2 * Δ - 1) * (C (2 * Δ) * lap g + C 2 * eul (lap g)) + x2 * lap (lap g) := by
  have e1 : eul (lap g) = ∑ μ : Fin 3, X μ * lap (pderiv μ g) := by
    rw [eul_apply]; simp only [pderiv_lap]
  have e2 : eul (lap g) = ∑ μ : Fin 3, eul (pderiv μ (pderiv μ g)) := by rw [lap_apply, map_sum]
  have e3 : lap g = ∑ μ : Fin 3, pderiv μ (pderiv μ g) := lap_apply g
  have f1 : eul (lap g) = ∑ μ : Fin 3, X μ * pderiv μ (lap g) := eul_apply _
  have f2 := sum_X_mul_eul_pderiv (lap g)
  have f3 : x2 = ∑ μ : Fin 3, X μ * X μ := rfl
  have hS1 : ∑ μ : Fin 3, pderiv μ (kOp Δ μ g) =
      C (2 * Δ + 2) * lap g + C 2 * eul (lap g) - C 3 * lap g - eul (lap g) := by
    simp only [pderiv_kOp, ite_true]
    rw [Fin.sum_univ_three] at e1 e2 e3 ⊢
    linear_combination (norm := skip) (-C (2 * Δ + 2)) * e3 - C 2 * e2 + e1
    simp only [map_ofNat]; ring
  have hS2 : ∑ μ : Fin 3, X μ * lap (kOp Δ μ g) =
      C (2 * Δ + 2) * eul (lap g) + C 2 * (eul (eul (lap g)) - eul (lap g)) -
        x2 * lap (lap g) := by
    simp only [lap_kOp]
    rw [Fin.sum_univ_three] at f1 f2 f3 ⊢
    linear_combination (-C (2 * Δ + 2)) * f1 + C 2 * f2 + lap (lap g) * f3
  have : lam Δ g = C (2 * Δ) * ∑ μ : Fin 3, pderiv μ (kOp Δ μ g) +
      C 2 * eul (∑ μ : Fin 3, pderiv μ (kOp Δ μ g)) - ∑ μ : Fin 3, X μ * lap (kOp Δ μ g) := by
    simp only [lam, kOp_apply Δ _ (kOp Δ _ g), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.mul_sum, map_sum]
  rw [this, hS1, hS2]
  simp only [LinearMap.map_sub, LinearMap.map_add, eul_C_mul]
  simp only [map_mul, map_add, map_sub, map_ofNat, map_one]
  ring


theorem ff_C_mul_left (c : ℝ) (a b : V) : ff (C c * a) b = c * ff a b := by
  rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, smul_eq_mul]
theorem ff_C_mul_right (c : ℝ) (a b : V) : ff a (C c * b) = c * ff a b := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
theorem qf_C_mul_left (Δ c : ℝ) (a b : V) : qf Δ (C c * a) b = c * qf Δ a b := by
  rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, smul_eq_mul]
theorem qf_C_mul_right (Δ c : ℝ) (a b : V) : qf Δ a (C c * b) = c * qf Δ a b := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

theorem ff_eul_right (a b : V) : ff a (eul b) = ff (eul a) b := by
  rw [eul_apply, eul_apply, map_sum, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun ν _ => by rw [ff_mul_X, ff_X_mul]

theorem ff_x2_mul_right (a b : V) : ff a (x2 * b) = ff (lap a) b := by
  rw [x2, lap_apply, Finset.sum_mul, map_sum, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun ν _ => by rw [mul_assoc, ff_mul_X, ff_mul_X]

/-- `c_n = 2ⁿ (Δ)_n`. -/
noncomputable def cn (Δ : ℝ) (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, (2 * (Δ + i))

theorem eq_C_of_isHomogeneous_zero {p : V} (hp : p.IsHomogeneous 0) : p = C (p.coeff 0) :=
  totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous (σ := Fin 3)).mpr hp)

/-- **Harmonic bra:** for harmonic `h` of degree `n`, `⟨h(P) Δ| = c_n ⟨h|_F`. -/
theorem qf_harmonic (Δ : ℝ) {n : ℕ} {h : V} (hh : h.IsHomogeneous n) (hL : lap h = 0)
    (g : V) : qf Δ h g = cn Δ n * ff h g := by
  induction n generalizing h g with
  | zero =>
    rw [eq_C_of_isHomogeneous_zero hh, qf_C, ff_C]; simp [cn]
  | succ n ih =>
    have hd : ∀ i, (pderiv i h).IsHomogeneous n := fun i => by simpa using hh.pderiv (i := i)
    have hLd : ∀ i, lap (pderiv i h) = 0 := fun i => by rw [← pderiv_lap, hL, map_zero]
    have he := eul_of_isHomogeneous hh
    have hed : ∀ i, eul (pderiv i h) = C (n : ℝ) * pderiv i h := fun i =>
      eul_of_isHomogeneous (hd i)
    -- `(n + 1) ⟨h| = ∑ ⟨∂_i h| K_i`
    have k1 : ((n : ℝ) + 1) * qf Δ h g = ∑ i, qf Δ (pderiv i h) (kOp Δ i g) := by
      rw [← qf_C_mul_left]
      have : C (((n + 1 : ℕ) : ℝ)) * h = ∑ i, X i * pderiv i h := by rw [← he, eul_apply]
      push_cast at this
      rw [this, map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => qf_X_mul _ _ _ _
    have k2 : ∀ i, ff (pderiv i h) (kOp Δ i g) =
        (2 * Δ + 2 * n) * ff (pderiv i h) (pderiv i g) - ff (pderiv i (pderiv i h)) (lap g) := by
      intro i
      rw [kOp_apply, map_sub, map_add, ff_C_mul_right, ff_C_mul_right, ff_eul_right, hed,
        ff_C_mul_left, ff_mul_X]
      ring
    have k3 : ∑ i, ff (pderiv i (pderiv i h)) (lap g) = 0 := by
      rw [← LinearMap.sum_apply, ← map_sum, ← lap_apply, hL, map_zero, LinearMap.zero_apply]
    have k4 : ∑ i, ff (pderiv i h) (pderiv i g) = ((n : ℝ) + 1) * ff h g := by
      have : C (((n + 1 : ℕ) : ℝ)) * h = ∑ i, X i * pderiv i h := by rw [← he, eul_apply]
      push_cast at this
      rw [← ff_C_mul_left, this, map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => (ff_X_mul _ _ _).symm
    have k5 : ((n : ℝ) + 1) * qf Δ h g = ((n : ℝ) + 1) * (cn Δ (n + 1) * ff h g) := by
      rw [k1]
      simp only [ih (hd _) (hLd _), k2, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, k3,
        mul_zero, sub_zero]
      rw [k4, show cn Δ (n + 1) = cn Δ n * (2 * (Δ + n)) from Finset.prod_range_succ _ _]
      ring
    exact mul_left_cancel₀ (by positivity) k5

/-- `e_k = 2k(2k + 2j + 1)`: `Δ(r^{2k} h_j) = e_k r^{2k-2} h_j`. -/
noncomputable def ee (k j : ℕ) : ℝ := 2 * k * (2 * k + 2 * j + 1)

theorem isHomogeneous_x2pow_mul {h : V} {j : ℕ} (hh : h.IsHomogeneous j) (k : ℕ) :
    (x2 ^ k * h).IsHomogeneous (2 * k + j) :=
  (isHomogeneous_x2.pow k).mul hh

theorem lap_x2pow {h : V} {j : ℕ} (hh : h.IsHomogeneous j) (hL : lap h = 0) (k : ℕ) :
    lap (x2 ^ (k + 1) * h) = C (ee (k + 1) j) * (x2 ^ k * h) := by
  induction k with
  | zero =>
    rw [zero_add, pow_one, pow_zero, one_mul, lap_x2_mul, hL, eul_of_isHomogeneous hh, ee]
    simp only [map_mul, map_add, map_ofNat, map_natCast, map_one]; push_cast; ring
  | succ k ih =>
    rw [pow_succ', mul_assoc, lap_x2_mul, ih,
      eul_of_isHomogeneous (isHomogeneous_x2pow_mul hh (k + 1)), ee, ee]
    simp only [map_mul, map_add, map_ofNat, map_natCast, map_one]; push_cast; ring

theorem x2_mul_lap_x2pow {h : V} {j : ℕ} (hh : h.IsHomogeneous j) (hL : lap h = 0) (k : ℕ) :
    x2 * lap (x2 ^ k * h) = C (ee k j) * (x2 ^ k * h) := by
  cases k with
  | zero => simp [hL, ee]
  | succ k => rw [lap_x2pow hh hL, pow_succ']; ring

/-- The lowering eigenvalue `Λ(r^{2k+2} h_j) = μ_k r^{2k} h_j`. -/
noncomputable def mu (Δ : ℝ) (k j : ℕ) : ℝ :=
  ee (k + 1) j * ((2 * Δ - 1) * (2 * Δ + 2 * (2 * k + j)) + ee k j)

theorem lam_x2pow (Δ : ℝ) {h : V} {j : ℕ} (hh : h.IsHomogeneous j) (hL : lap h = 0) (k : ℕ) :
    lam Δ (x2 ^ (k + 1) * h) = C (mu Δ k j) * (x2 ^ k * h) := by
  rw [lam_apply, lap_x2pow hh hL, lap_C_mul, eul_C_mul,
    eul_of_isHomogeneous (isHomogeneous_x2pow_mul hh k), ← mul_assoc x2, mul_comm x2,
    mul_assoc, x2_mul_lap_x2pow hh hL, mu]
  simp only [map_mul, map_add, map_sub, map_ofNat, map_natCast, map_one]; push_cast; ring

theorem lam_harmonic (Δ : ℝ) {h : V} (hL : lap h = 0) : lam Δ h = 0 := by
  simp [lam_apply, hL]


/-! ## Orthogonality of the `x^{2k}`-sectors and their norms -/

theorem qf_ortho (Δ : ℝ) {h h' : V} {j j' : ℕ} (hh : h.IsHomogeneous j) (hL : lap h = 0)
    (hh' : h'.IsHomogeneous j') (hL' : lap h' = 0) :
    ∀ k k' : ℕ, k ≠ k' → qf Δ (x2 ^ k * h) (x2 ^ k' * h') = 0 := by
  intro k
  induction k with
  | zero =>
    intro k' hk
    obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
    rw [pow_zero, one_mul, qf_harmonic Δ hh hL, pow_succ', mul_assoc, ff_x2_mul_right, hL,
      map_zero, LinearMap.zero_apply, mul_zero]
  | succ k ih =>
    intro k' hk
    rw [pow_succ', mul_assoc, qf_x2_mul]
    cases k' with
    | zero => rw [pow_zero, one_mul, lam_harmonic Δ hL', map_zero]
    | succ k'' => rw [lam_x2pow Δ hh' hL', qf_C_mul_right, ih k'' (by omega), mul_zero]

theorem qf_diag (Δ : ℝ) {h h' : V} {j j' : ℕ} (hh : h.IsHomogeneous j) (hL : lap h = 0)
    (hh' : h'.IsHomogeneous j') (hL' : lap h' = 0) (k : ℕ) :
    qf Δ (x2 ^ k * h) (x2 ^ k * h') =
      (∏ i ∈ Finset.range k, mu Δ i j') * cn Δ j * ff h h' := by
  induction k with
  | zero => simp [qf_harmonic Δ hh hL]
  | succ k ih =>
    rw [show x2 ^ (k + 1) * h = x2 * (x2 ^ k * h) by ring, qf_x2_mul, lam_x2pow Δ hh' hL',
      qf_C_mul_right, ih, Finset.prod_range_succ]
    ring

theorem mu_pos {Δ : ℝ} (hΔ : 1 / 2 < Δ) (k j : ℕ) : 0 < mu Δ k j := by
  unfold mu ee
  have h1 : 0 < 2 * Δ - 1 := by linarith
  have h2 : 0 < 2 * Δ + 2 * (2 * (k : ℝ) + j) := by positivity
  push_cast
  apply mul_pos (by positivity)
  exact add_pos_of_pos_of_nonneg (mul_pos h1 h2) (by positivity)

theorem cn_pos {Δ : ℝ} (hΔ : 0 < Δ) (n : ℕ) : 0 < cn Δ n :=
  Finset.prod_pos fun i _ => by positivity

/-! ## The harmonic decomposition `V_n = ⊕_k x^{2k} H_{n-2k}` -/

theorem isHomogeneous_lap {p : V} {n : ℕ} (hp : p.IsHomogeneous n) :
    (lap p).IsHomogeneous (n - 2) := by
  rw [lap_apply]
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  have := (hp.pderiv (i := i)).pderiv (i := i)
  rwa [Nat.sub_sub] at this

theorem lap_eq_zero_of_lt_two {p : V} {n : ℕ} (hp : p.IsHomogeneous n) (hn : n < 2) :
    lap p = 0 := by
  rw [lap_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : (pderiv i p).IsHomogeneous 0 := by
    have := hp.pderiv (i := i); rwa [show n - 1 = 0 by omega] at this
  rw [eq_C_of_isHomogeneous_zero h0, pderiv_C]

theorem harmonic_decomp : ∀ (n : ℕ) (p : V), p.IsHomogeneous n →
    ∃ h : ℕ → V, (∀ k, (h k).IsHomogeneous (n - 2 * k)) ∧ (∀ k, lap (h k) = 0) ∧
      p = ∑ k ∈ Finset.range (n / 2 + 1), x2 ^ k * h k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hp
  by_cases hn : n < 2
  · refine ⟨fun k => if k = 0 then p else 0, fun k => ?_, fun k => ?_, ?_⟩
    · dsimp only
      split_ifs with hk
      · simpa [hk] using hp
      · exact isHomogeneous_zero _ _ _
    · dsimp only
      split_ifs
      · exact lap_eq_zero_of_lt_two hp hn
      · exact map_zero _
    · rw [show n / 2 = 0 by omega]; simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    obtain ⟨s, hs, hsL, hsum⟩ := ih m (by omega) (lap p) (by simpa using isHomogeneous_lap hp)
    set t : ℕ → V := fun k => C (1 / (ee k (m - 2 * k) + 4 * m + 6)) * s k with ht
    have htH : ∀ k, (t k).IsHomogeneous (m - 2 * k) := fun k => (hs k).C_mul _
    have htL : ∀ k, lap (t k) = 0 := fun k => by rw [ht, lap_C_mul, hsL, mul_zero]
    set q : V := ∑ k ∈ Finset.range (m / 2 + 1), x2 ^ k * t k with hq
    have hqH : q.IsHomogeneous m := by
      refine IsHomogeneous.sum _ _ _ fun k hk => ?_
      have := isHomogeneous_x2pow_mul (htH k) k
      rwa [show 2 * k + (m - 2 * k) = m by
        have := Finset.mem_range.mp hk; omega] at this
    have hlap : lap (x2 * q) = lap p := by
      rw [hsum, hq, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : 2 * k ≤ m := by have := Finset.mem_range.mp hk; omega
      have hH := isHomogeneous_x2pow_mul (htH k) k
      rw [lap_x2_mul, x2_mul_lap_x2pow (htH k) (htL k), eul_of_isHomogeneous hH, ht]
      have hpos : ee k (m - 2 * k) + 4 * m + 6 ≠ 0 := by unfold ee; positivity
      rw [show (2 * k + (m - 2 * k) : ℕ) = m by omega]
      have hsc : ee k (m - 2 * k) * (1 / (ee k (m - 2 * k) + 4 * m + 6)) +
          4 * m * (1 / (ee k (m - 2 * k) + 4 * m + 6)) +
          6 * (1 / (ee k (m - 2 * k) + 4 * m + 6)) = 1 := by
        field_simp
      calc _ = C (ee k (m - 2 * k) * (1 / (ee k (m - 2 * k) + 4 * m + 6)) +
            4 * m * (1 / (ee k (m - 2 * k) + 4 * m + 6)) +
            6 * (1 / (ee k (m - 2 * k) + 4 * m + 6))) * (x2 ^ k * s k) := by
            simp only [map_add, map_mul, map_ofNat, map_natCast]; ring
        _ = _ := by rw [hsc, map_one, one_mul]
    refine ⟨fun k => if k = 0 then p - x2 * q else t (k - 1), fun k => ?_, fun k => ?_, ?_⟩
    · dsimp only
      split_ifs with hk
      · subst hk
        have h2 := isHomogeneous_x2.mul hqH
        rw [add_comm] at h2
        simpa using hp.sub h2
      · have := htH (k - 1); rwa [show m - 2 * (k - 1) = m + 2 - 2 * k by omega] at this
    · dsimp only
      split_ifs
      · rw [map_sub, hlap, sub_self]
      · exact htL _
    · rw [show (m + 2) / 2 + 1 = m / 2 + 1 + 1 by omega, Finset.sum_range_succ']
      simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false, ite_true, pow_zero, one_mul]
      rw [hq, Finset.mul_sum]
      simp only [pow_succ', mul_assoc]
      ring


/-! ## Positivity and symmetry of the scalar Verma pairing -/

theorem qf_expand (Δ : ℝ) (n : ℕ) {h h' : ℕ → V}
    (hH : ∀ k, (h k).IsHomogeneous (n - 2 * k)) (hL : ∀ k, lap (h k) = 0)
    (hH' : ∀ k, (h' k).IsHomogeneous (n - 2 * k)) (hL' : ∀ k, lap (h' k) = 0) :
    qf Δ (∑ k ∈ Finset.range (n / 2 + 1), x2 ^ k * h k)
        (∑ k ∈ Finset.range (n / 2 + 1), x2 ^ k * h' k) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (∏ i ∈ Finset.range k, mu Δ i (n - 2 * k)) * cn Δ (n - 2 * k) * ff (h k) (h' k) := by
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_eq_single k
    (fun k' _ hk' => qf_ortho Δ (hH k') (hL k') (hH' k) (hL' k) k' k hk')
    (fun h => absurd hk h), qf_diag Δ (hH k) (hL k) (hH' k) (hL' k)]

theorem ff_self_nonneg {p : V} {n : ℕ} (hp : p.IsHomogeneous n) : 0 ≤ ff p p := by
  by_cases h0 : p = 0
  · simp [h0]
  · exact (ff_self_pos hp h0).le

/-- **Scalar Verma unitarity, polynomial form:** for `Δ > 1/2` the pairing is positive on every
nonzero homogeneous polynomial. -/
theorem qf_self_pos {Δ : ℝ} (hΔ : 1 / 2 < Δ) {p : V} {n : ℕ} (hp : p.IsHomogeneous n)
    (h0 : p ≠ 0) : 0 < qf Δ p p := by
  obtain ⟨h, hH, hL, rfl⟩ := harmonic_decomp n p hp
  rw [qf_expand Δ n hH hL hH hL]
  have hterm : ∀ k, 0 ≤ (∏ i ∈ Finset.range k, mu Δ i (n - 2 * k)) * cn Δ (n - 2 * k) *
      ff (h k) (h k) := fun k =>
    mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => (mu_pos hΔ _ _).le)
      (cn_pos (by linarith) _).le) (ff_self_nonneg (hH k))
  obtain ⟨k, hk, hne⟩ : ∃ k ∈ Finset.range (n / 2 + 1), h k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h0 (Finset.sum_eq_zero fun k hk => by rw [hcon k hk, mul_zero])
  refine Finset.sum_pos' (fun k _ => hterm k) ⟨k, hk, ?_⟩
  exact mul_pos (mul_pos (Finset.prod_pos fun i _ => mu_pos hΔ _ _) (cn_pos (by linarith) _))
    (ff_self_pos (hH k) hne)

/-- The scalar Verma pairing is symmetric on homogeneous polynomials of equal degree. -/
theorem qf_symm (Δ : ℝ) {p q : V} {n : ℕ} (hp : p.IsHomogeneous n) (hq : q.IsHomogeneous n) :
    qf Δ p q = qf Δ q p := by
  obtain ⟨h, hH, hL, rfl⟩ := harmonic_decomp n p hp
  obtain ⟨h', hH', hL', rfl⟩ := harmonic_decomp n q hq
  rw [qf_expand Δ n hH hL hH' hL', qf_expand Δ n hH' hL' hH hL]
  exact Finset.sum_congr rfl fun k _ => by rw [ff_symm]

end VermaPoly

/-! ## Bridge to the Verma Gram form of #101 -/

section Bridge

open MvPolynomial VermaPoly

/-- The monomial `x_{w₁} ⋯ x_{wₙ}` of a word. -/
def wp (w : List (Fin 3)) : V := (w.map X).prod

theorem wp_nil : wp [] = 1 := rfl

theorem wp_cons (a : Fin 3) (w : List (Fin 3)) : wp (a :: w) = X a * wp w := by
  simp [wp]

theorem isHomogeneous_wp (w : List (Fin 3)) : (wp w).IsHomogeneous w.length := by
  induction w with
  | nil => exact isHomogeneous_one _ _
  | cons a w ih =>
    rw [wp_cons, List.length_cons, add_comm]
    exact (isHomogeneous_X ℝ a).mul ih

theorem constantCoeff_wp (w : List (Fin 3)) :
    constantCoeff (wp w) = if w = [] then 1 else 0 := by
  cases w with
  | nil => simp [wp_nil]
  | cons a w => simp [wp_cons]

theorem eul_wp (w : List (Fin 3)) : eul (wp w) = C (w.length : ℝ) * wp w := by
  rw [eul_of_isHomogeneous (isHomogeneous_wp w)]

theorem kOp_one (Δ : ℝ) (μ : Fin 3) : kOp Δ μ 1 = 0 := by
  simp [kOp_apply, lap_apply, eul_apply]

/-- `K_μ (x_ρ m) = 2 δ_{μρ} (Δ + x·∂) m - 2 M_{μρ} m + x_ρ K_μ m`, with
`M_{μρ} = x_μ ∂_ρ - x_ρ ∂_μ`: the polynomial form of the `kDual` recursion. -/
theorem kOp_X_mul (Δ : ℝ) (μ ρ : Fin 3) (m : V) :
    kOp Δ μ (X ρ * m) = (if μ = ρ then C (2 * Δ) * m + C 2 * eul m else 0) -
      C 2 * (X μ * pderiv ρ m - X ρ * pderiv μ m) + X ρ * kOp Δ μ m := by
  rw [kOp_apply, kOp_apply, pderiv_X_mul, lap_X_mul, LinearMap.map_add, eul_X_mul]
  by_cases h : μ = ρ
  · subst h; simp only [ite_true, map_ofNat]; ring
  · simp only [h, ite_false, map_zero, map_ofNat]; ring

variable (Δ : ℝ)

/-- `mDual` with the scalar primary is `M_{μν} = x_μ ∂_ν - x_ν ∂_μ` on polynomials. -/
theorem mDual_poly (μ ν : Fin 3) (w : List (Fin 3)) :
    ∀ (Φ : V →ₗ[ℝ] ℝ) (b : Fin 0 → Fin 3),
      mDual (tensorS 0) μ ν (fun u _ => Φ (wp u)) w b =
        Φ (X μ * pderiv ν (wp w) - X ν * pderiv μ (wp w)) := by
  induction w with
  | nil => intro Φ b; simp [mDual, tensorS, wp_nil]
  | cons ρ w ih =>
    intro Φ b
    have e : (fun (u : List (Fin 3)) (_ : Fin 0 → Fin 3) => Φ (wp (ρ :: u))) =
        fun u _ => (Φ ∘ₗ LinearMap.mulLeft ℝ (X ρ)) (wp u) := by
      funext u d; simp [wp_cons]
    simp only [mDual]
    rw [e, ih]
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, wp_cons, pderiv_X_mul]
    by_cases h1 : ν = ρ <;> by_cases h2 : μ = ρ <;>
      simp only [h1, h2, ite_true, ite_false, ← Φ.map_add, ← Φ.map_sub, ← Φ.map_neg,
        zero_add, sub_zero, zero_sub] <;>
      congr 1 <;> ring

/-- `kDual` with the scalar primary is `kOp` on polynomials. -/
theorem kDual_poly (μ : Fin 3) (w : List (Fin 3)) :
    ∀ (Φ : V →ₗ[ℝ] ℝ) (b : Fin 0 → Fin 3),
      kDual Δ (tensorS 0) μ (fun u _ => Φ (wp u)) w b = Φ (kOp Δ μ (wp w)) := by
  induction w with
  | nil => intro Φ b; simp [kDual, wp_nil, kOp_one]
  | cons ρ w ih =>
    intro Φ b
    have e : (fun (u : List (Fin 3)) (_ : Fin 0 → Fin 3) => Φ (wp (ρ :: u))) =
        fun u _ => (Φ ∘ₗ LinearMap.mulLeft ℝ (X ρ)) (wp u) := by
      funext u d; simp [wp_cons]
    simp only [kDual]
    rw [e, ih, mDual_poly]
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, wp_cons, kOp_X_mul, eul_wp]
    have hC : ∀ (c : ℝ) (p : V), Φ (C c * p) = c * Φ p := fun c p => by
      rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
    by_cases h : μ = ρ
    · subst h
      simp only [ite_true, map_add, map_sub, hC]
      ring
    · simp only [h, ite_false, map_add, map_sub, map_zero, hC]

/-- **The scalar Verma Gram form is the polynomial pairing:**
`⟨P_x Δ | P_w Δ⟩ = qf Δ (x_{x₁} ⋯) (x_{w₁} ⋯)`. -/
theorem vermaGram_scalar (x : List (Fin 3)) :
    ∀ (a : Fin 0 → Fin 3) (w : List (Fin 3)) (b : Fin 0 → Fin 3),
      vermaGram Δ (tensorS 0) x a w b = qf Δ (wp x) (wp w) := by
  induction x with
  | nil =>
    intro a w b
    have hab : a = b := Subsingleton.elim _ _
    rw [wp_nil, ← map_one C, qf_C, constantCoeff_wp]
    simp [vermaGram, hab]
  | cons μ x ih =>
    intro a w b
    have e : vermaGram Δ (tensorS 0) x a = fun u _ => qf Δ (wp x) (wp u) := by
      funext u d; exact ih a u d
    simp only [vermaGram]
    rw [e, kDual_poly, wp_cons, qf_X_mul]

/-- The polynomial of a vector of level-`n` word coefficients. -/
def vecPoly {n : ℕ} (c : VState (Fin 0 → Fin 3) n → ℝ) : V :=
  ∑ p, C (c p) * wp (List.ofFn p.1)

theorem isHomogeneous_vecPoly {n : ℕ} (c : VState (Fin 0 → Fin 3) n → ℝ) :
    (vecPoly c).IsHomogeneous n :=
  IsHomogeneous.sum _ _ _ fun p _ => by
    simpa using (isHomogeneous_wp (List.ofFn p.1)).C_mul (c p)

/-- `c ⬝ᵥ G c' = qf (vecPoly c) (vecPoly c')`. -/
theorem dotProduct_fullGram_mulVec {n : ℕ} (c c' : VState (Fin 0 → Fin 3) n → ℝ) :
    c ⬝ᵥ (fullGram Δ (tensorS 0) n *ᵥ c') = qf Δ (vecPoly c) (vecPoly c') := by
  simp only [vecPoly, map_sum, LinearMap.sum_apply, qf_C_mul_left, qf_C_mul_right,
    dotProduct, mulVec, fullGram, of_apply, vermaGram_scalar, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

theorem wp_eq_monomial (l : List (Fin 3)) :
    wp l = monomial (Multiset.toFinsupp (l : Multiset (Fin 3))) 1 := by
  induction l with
  | nil => simp [wp_nil]
  | cons a l ih =>
    rw [wp_cons, ih, X, monomial_mul_monomial, one_mul, ← Multiset.cons_coe,
      ← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]

/-- Sorted words are determined by their monomial. -/
theorem eq_of_wp_eq {n : ℕ} {w w' : Fin n → Fin 3} (hw : Monotone w) (hw' : Monotone w')
    (h : Multiset.toFinsupp (List.ofFn w : Multiset (Fin 3)) =
      Multiset.toFinsupp (List.ofFn w' : Multiset (Fin 3))) : w = w' := by
  have hm := Multiset.toFinsupp.injective h
  rw [Multiset.coe_eq_coe] at hm
  exact List.ofFn_injective (hm.eq_of_sortedLE (List.sortedLE_ofFn_iff.mpr hw)
    (List.sortedLE_ofFn_iff.mpr hw'))

/-- A nonzero coefficient vector supported on sorted words gives a nonzero polynomial. -/
theorem vecPoly_ne_zero {n : ℕ} (c : VState (Fin 0 → Fin 3) n → ℝ)
    (hc : ∀ p : VState (Fin 0 → Fin 3) n, ¬ Monotone p.1 → c p = 0) (h0 : c ≠ 0) :
    vecPoly c ≠ 0 := by
  obtain ⟨p₀, hp₀⟩ : ∃ p, c p ≠ 0 := by
    by_contra h; push Not at h; exact h0 (funext h)
  have hm₀ : Monotone p₀.1 := by by_contra hm; exact hp₀ (hc p₀ hm)
  intro hv
  have hco := congrArg
    (fun q : V => q.coeff (Multiset.toFinsupp (List.ofFn p₀.1 : Multiset (Fin 3)))) hv
  simp only [AddMonoidAlgebra.coeff_zero, vecPoly, coeff_sum] at hco
  rw [Finset.sum_eq_single p₀] at hco
  · simp only [coeff_C_mul, wp_eq_monomial, coeff_monomial, ite_true, mul_one] at hco
    exact hp₀ hco
  · intro p _ hp
    rw [coeff_C_mul, wp_eq_monomial, coeff_monomial]
    split_ifs with he
    · by_cases hcp : c p = 0
      · rw [hcp, zero_mul]
      · exact absurd (Prod.ext (eq_of_wp_eq (by by_contra hm; exact hcp (hc p hm)) hm₀ he)
          (Subsingleton.elim _ _)) hp
    · rw [mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **P39-C2, scalar sector: the scalar Verma module is unitary above `Δ = 1/2`.** Every
linearly independent reduced family of level-`n` descendants has positive definite Gram
matrix, at every level `n`. Sharp: `not_vermaGramPositive_scalar` (#101). -/
theorem vermaGramPositive_scalar {Δ : ℝ} (hΔ : 1 / 2 < Δ) : VermaGramPositive Δ 0 := by
  intro n k E hE hind
  have hG : ∀ x y : Fin k → ℝ, x ⬝ᵥ (gramMatrix Δ (tensorS 0) E *ᵥ y) =
      qf Δ (vecPoly (E *ᵥ x)) (vecPoly (E *ᵥ y)) := by
    intro x y
    rw [gramMatrix, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      dotProduct_fullGram_mulVec]
  have hsupp : ∀ x : Fin k → ℝ, ∀ p : VState (Fin 0 → Fin 3) n, ¬ Monotone p.1 →
      (E *ᵥ x) p = 0 := by
    intro x p hp
    simp only [mulVec, dotProduct]
    exact Finset.sum_eq_zero fun i _ => by rw [hE.1 p.1 p.2 i hp, zero_mul]
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · refine IsHermitian.ext fun i j => ?_
    have key : ∀ a b : Fin k, gramMatrix Δ (tensorS 0) E a b =
        Pi.single a 1 ⬝ᵥ (gramMatrix Δ (tensorS 0) E *ᵥ Pi.single b 1) := by
      intro a b; simp [mulVec, dotProduct, Pi.single_apply]
    rw [star_trivial, key, key, hG, hG,
      qf_symm Δ (isHomogeneous_vecPoly _) (isHomogeneous_vecPoly _)]
  · rw [star_trivial, hG]
    refine qf_self_pos hΔ (isHomogeneous_vecPoly _) (vecPoly_ne_zero _ (hsupp x) ?_)
    intro h0
    apply hx
    have := Fintype.linearIndependent_iff.mp hind x
    funext i
    refine this ?_ i
    funext p
    have hp := congrFun h0 p
    simp only [mulVec, dotProduct, Pi.zero_apply] at hp
    simp only [Finset.sum_apply, Pi.smul_apply, transpose_apply, smul_eq_mul, Pi.zero_apply]
    rw [← hp]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Headline (`Δ_ε < 1.46`, `ν < 0.6494`) with the scalar unitarity input discharged:**
#101's `bootstrap3d_ising_lambda7_verma_gap_and_nu_bound` needs `VermaGramPositive` only for
spins `ℓ ≥ 2`. -/
theorem bootstrap3d_ising_lambda7_verma_gap_and_nu_bound_spinning
    (hP : ∀ ℓ : ℕ, 6 ≤ ℓ → Even ℓ → CasimirFormalB2Exact ℓ) (hC : ∀ ℓ : ℕ, HRVermaCompleteness ℓ)
    (hU : ∀ (ℓ : ℕ) (Δ : ℝ), 2 ≤ ℓ → Even ℓ → (ℓ : ℝ) + 1 ≤ Δ →
      ¬ casimirResonant Δ ℓ → VermaGramPositive Δ ℓ)
    (S : Unitary3DCrossingSolution7RP ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (73 : ℝ) / 50 ∧
      1 / (3 - S.dim i) < (50 : ℝ) / 77 := by
  refine bootstrap3d_ising_lambda7_verma_gap_and_nu_bound hP hC ?_ S
  rintro ℓ Δ (⟨rfl, hΔ⟩ | ⟨h2, he, hΔ⟩) hres
  · exact vermaGramPositive_scalar hΔ
  · exact hU ℓ Δ h2 he hΔ hres

end Bridge

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
