/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Factorization method for 3D inverse obstacle / point-scatterer scattering

Track P, rung P1 (`InverseObstacleFactorizationMethod3D`). The far-field operator of a scatterer
factorizes as `F = G T G*`; the factorization method decides `z ∈ D` by testing whether the
point-source far field `φ_z(ω) = e^{-i k ⟨ω, z⟩}` lies in `Range G`, which it reads off `F`
through `Range F♯^{1/2} = Range G` (or `(F* F)^{1/4}`) and the Picard series.

## Main results

1. **Abstract range theory (Kirsch / Lechleiter), any complex Hilbert spaces `X → H`**
   (`mem_range_iff_inner_le`, `mem_range_iff_inner_sq_le`, `range_subset_of_adjoint_sq_le`):
   `φ ∈ Range B ↔ ∃ C, ∀ ψ, |⟪ψ, φ⟫| ≤ C ‖B* ψ‖` (Hahn–Banach + Riesz), and the Douglas-type
   comparison `‖A* ψ‖² ≤ C ‖B* ψ‖² ⇒ Range A ⊆ Range B`.
2. **Inf-criterion (`mem_range_iff_inf_criterion`)**: for `F = B T B*` with bounded `T` and
   `c ‖x‖² ≤ |⟪x, T x⟫|` (`c > 0`): `φ ∈ Range B ↔ inf {|⟪ψ, F ψ⟫| : ⟪ψ, φ⟫ = 1} > 0`.
3. **Range identities (`range_eq_of_sqrt_factorization`, `range_sqrt_eq_of_factorization`,
   `range_fourthRoot_eq_of_factorization`)**: a self-adjoint square root `S` of `B T B*` has
   `Range S = Range B`; for `F = B T B* ≥ 0`, `Range F^{1/2} = Range (F* F)^{1/4} = Range B`
   (square roots from the continuous functional calculus).
4. **`F♯` (`reOp`, `imOp`, `fSharp`, `inner_fSharp`, `fSharp_factorization`, `fSharp_coercive`,
   `fSharp_nonneg`, `range_sqrt_fSharp_eq`)**: `F♯ = Re F + Im F` satisfies
   `⟪x, F♯ x⟫ = Re ⟪x, F x⟫ + Im ⟪x, F x⟫` and `(B T B*)♯ = B T♯ B*`; if `Re T ≥ 0`,
   `Im T ≥ 0` and `T` is coercive then `T♯` is coercive, `F♯ ≥ 0` and `Range F♯^{1/2} = Range B`.
5. **Picard criterion (`picard_criterion`, `apply_eq_sqrt_smul_of_mul_self_eq`,
   `picard_factorization`, `factorization_method_criterion`)**: for a Hilbert eigenbasis
   `(b i, ν i)`, `ν i > 0`, of `F♯` (or of a positive `F = B T B*`):
   `φ ∈ Range B ↔ ∑ |⟪b i, φ⟫|² / ν i < ∞`.
6. **Point scatterers in `ℝ³` (`bornPointFarFieldMatrix_eq`, `bornPointFarFieldOp_factorization`,
   `diagonal_form_props`, `pointSourceVec_mem_range`)**: the Born far-field matrix of `m` point
   scatterers on `N` directions is `F = G diag(τ) G*` with `G_{ij} = e^{-i k ⟨ω_i, y_j⟩}`;
   `Re τⱼ ≥ 0`, `Im τⱼ ≥ c > 0` gives the sign and coercivity hypotheses of 2–5.
7. **Exact full-aperture range test (`pointFarField_coeff_eq_zero`, `pointScatterer_range_test`)**:
   for `k > 0`, point-source far fields of distinct points are linearly independent on `S²`, so
   `φ_z ∈ span {φ_{y_j}}` on `S²` iff `z ∈ {y_j}`. Proof: continue along the complexified great
   circle `τ ↦ cos τ • u + sin τ • v` (identity theorem), with `v` exposing the norm-maximal
   point; at `τ = i s` its term dominates by `e^{k sinh s (β₀ - β)}`.
8. **Capstone and witness (`pointScatterer_factorization_method`, `pointScatterer_witness`)**.

## Scope (what is not claimed)

* The far-field operator of a genuine sound-soft / penetrable **obstacle** (boundary integral
  operators, `F = -G S* G*` with `S` the single-layer operator, its coercivity on `H^{-1/2}`)
  is not formalized; the obstacle enters only through an abstract factorization `F = B T B*`.
* `Range (F* F)^{1/4} = Range G` is proved for **positive** `F`; Kirsch's theorem for general
  normal `F` with eigenvalues on a circle needs the spectral argument for compact normal
  operators and is not attacked. Likewise `F♯ = |Re F| + |Im F|` is used only where
  `Re T, Im T ≥ 0` (so `|Re F| = Re F`, `|Im F| = Im F`); the Kirsch–Grinberg compact
  perturbation version (`Re T = C + K`) is not attacked.
* Picard: the eigenbasis of `F♯` is a hypothesis (spectral theorem for compact self-adjoint
  operators is not invoked).
* Point scatterers are the **Born** (single-scattering) model; Foldy–Lax multiple scattering is
  not treated. The finite-aperture converse (`z ∉ {y_j}` fails the `N`-direction test for
  enough directions) is not attacked; the exact converse is proved for full `S²` aperture.
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D

open ContinuousLinearMap
open scoped Matrix

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- **Range characterization.** `φ ∈ Range B` iff the functional `ψ ↦ ⟪ψ, φ⟫` is bounded by a
multiple of `‖B* ψ‖`. -/
theorem mem_range_iff_inner_le (B : X →L[ℂ] H) (φ : H) :
    φ ∈ Set.range B ↔ ∃ C : ℝ, ∀ ψ : H, ‖⟪ψ, φ⟫‖ ≤ C * ‖adjoint B ψ‖ := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨‖x‖, fun ψ => ?_⟩
    rw [← adjoint_inner_left, mul_comm]
    exact norm_inner_le_norm _ _
  · rintro ⟨C, hC⟩
    let A : H →ₗ[ℂ] X := (adjoint B).toLinearMap
    have hA : ∀ ψ, A ψ = adjoint B ψ := fun _ => rfl
    -- the functional `ψ ↦ ⟪φ, ψ⟫` vanishes on `ker A`
    let L : H →ₗ[ℂ] ℂ := innerₛₗ ℂ φ
    have hL : ∀ ψ, L ψ = ⟪φ, ψ⟫ := fun _ => rfl
    have hker : LinearMap.ker A ≤ LinearMap.ker L := by
      intro ψ hψ
      rw [LinearMap.mem_ker, hA] at hψ
      rw [LinearMap.mem_ker, hL]
      have := hC ψ
      rw [hψ, norm_zero, mul_zero] at this
      rw [← inner_conj_symm, norm_le_zero_iff.mp this, map_zero]
    let e := A.quotKerEquivRange
    let ℓ₀ : LinearMap.range A →ₗ[ℂ] ℂ := ((LinearMap.ker A).liftQ L hker).comp e.symm.toLinearMap
    have hℓ₀ : ∀ (ψ : H) (h : A ψ ∈ LinearMap.range A), ℓ₀ ⟨A ψ, h⟩ = ⟪φ, ψ⟫ := by
      intro ψ h
      have : e.symm ⟨A ψ, h⟩ = Submodule.Quotient.mk ψ := by
        rw [LinearEquiv.symm_apply_eq]; rfl
      change (LinearMap.ker A).liftQ L hker (e.symm ⟨A ψ, h⟩) = _
      rw [this, Submodule.liftQ_apply, hL]
    have hbd : ∀ v, ‖ℓ₀ v‖ ≤ C * ‖v‖ := by
      intro v
      obtain ⟨ψ, hψ⟩ := LinearMap.mem_range.mp v.2
      have hv : v = ⟨A ψ, LinearMap.mem_range_self A ψ⟩ := Subtype.ext hψ.symm
      rw [hv, hℓ₀, ← inner_conj_symm, RCLike.norm_conj]
      exact hC ψ
    let ℓ := ℓ₀.mkContinuous C hbd
    obtain ⟨g, hg, -⟩ := exists_extension_norm_eq _ ℓ
    refine ⟨(InnerProductSpace.toDual ℂ X).symm g, ?_⟩
    apply ext_inner_right ℂ
    intro ψ
    rw [← adjoint_inner_right, InnerProductSpace.toDual_symm_apply]
    have := hg ⟨A ψ, LinearMap.mem_range_self _ ψ⟩
    simp only [ℓ, LinearMap.mkContinuous_apply] at this
    exact this.trans (hℓ₀ ψ _)

/-- Squared form of `mem_range_iff_inner_le`, with a nonnegative constant. -/
theorem mem_range_iff_inner_sq_le (B : X →L[ℂ] H) (φ : H) :
    φ ∈ Set.range B ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : H, ‖⟪ψ, φ⟫‖ ^ 2 ≤ C * ‖adjoint B ψ‖ ^ 2 := by
  rw [mem_range_iff_inner_le]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C ^ 2, sq_nonneg _, fun ψ => ?_⟩
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC ψ) 2
  · rintro ⟨C, hC0, hC⟩
    refine ⟨Real.sqrt C, fun ψ => ?_⟩
    have h := Real.sqrt_le_sqrt (hC ψ)
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hC0, Real.sqrt_sq (norm_nonneg _)] at h

/-- **Douglas-type comparison.** If `‖A* ψ‖² ≤ C ‖B* ψ‖²` for all `ψ` then `Range A ⊆ Range B`. -/
theorem range_subset_of_adjoint_sq_le {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [CompleteSpace Y] (A : Y →L[ℂ] H) (B : X →L[ℂ] H) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ψ, ‖adjoint A ψ‖ ^ 2 ≤ C * ‖adjoint B ψ‖ ^ 2) : Set.range A ⊆ Set.range B := by
  intro φ hφ
  obtain ⟨D, hD0, hD⟩ := (mem_range_iff_inner_sq_le A φ).1 hφ
  refine (mem_range_iff_inner_sq_le B φ).2 ⟨D * C, mul_nonneg hD0 hC, fun ψ => ?_⟩
  calc ‖⟪ψ, φ⟫‖ ^ 2 ≤ D * ‖adjoint A ψ‖ ^ 2 := hD ψ
    _ ≤ D * (C * ‖adjoint B ψ‖ ^ 2) := mul_le_mul_of_nonneg_left (h ψ) hD0
    _ = D * C * ‖adjoint B ψ‖ ^ 2 := by ring

/-- The quadratic form of a factorized operator `F = B T B*`. -/
theorem inner_factorization (B : X →L[ℂ] H) (T : X →L[ℂ] X) (ψ : H) :
    ⟪ψ, (B ∘L T ∘L adjoint B) ψ⟫ = ⟪adjoint B ψ, T (adjoint B ψ)⟫ := by
  simp only [comp_apply]
  rw [adjoint_inner_left]

omit [CompleteSpace X] in
/-- Upper bound `|⟪x, T x⟫| ≤ ‖T‖ ‖x‖²`. -/
theorem norm_inner_self_apply_le (T : X →L[ℂ] X) (x : X) : ‖⟪x, T x⟫‖ ≤ ‖T‖ * ‖x‖ ^ 2 := by
  calc ‖⟪x, T x⟫‖ ≤ ‖x‖ * ‖T x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖T‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg _)
    _ = ‖T‖ * ‖x‖ ^ 2 := by ring

/-- Two-sided bound for the quadratic form of `F = B T B*` with coercive middle factor. -/
theorem factorization_form_bounds (B : X →L[ℂ] H) (T : X →L[ℂ] X) {c : ℝ}
    (hT : ∀ x, c * ‖x‖ ^ 2 ≤ ‖⟪x, T x⟫‖) (ψ : H) :
    c * ‖adjoint B ψ‖ ^ 2 ≤ ‖⟪ψ, (B ∘L T ∘L adjoint B) ψ⟫‖ ∧
      ‖⟪ψ, (B ∘L T ∘L adjoint B) ψ⟫‖ ≤ ‖T‖ * ‖adjoint B ψ‖ ^ 2 := by
  rw [inner_factorization]
  exact ⟨hT _, norm_inner_self_apply_le T _⟩

/-- **Kirsch's inf-criterion.** For `F = B T B*` with bounded coercive `T`
(`c ‖x‖² ≤ |⟪x, T x⟫|`, `c > 0`), `φ ∈ Range B` iff
`inf { |⟪ψ, F ψ⟫| : ⟪ψ, φ⟫ = 1 } > 0`. -/
theorem mem_range_iff_inf_criterion (B : X →L[ℂ] H) (T : X →L[ℂ] X) {c : ℝ} (hc : 0 < c)
    (hT : ∀ x, c * ‖x‖ ^ 2 ≤ ‖⟪x, T x⟫‖) (φ : H) :
    φ ∈ Set.range B ↔
      ∃ δ > 0, ∀ ψ : H, ⟪ψ, φ⟫ = 1 → δ ≤ ‖⟪ψ, (B ∘L T ∘L adjoint B) ψ⟫‖ := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨c / (‖x‖ ^ 2 + 1), by positivity, fun ψ hψ => ?_⟩
    have h1 : 1 ≤ ‖adjoint B ψ‖ * ‖x‖ := by
      have := norm_inner_le_norm (𝕜 := ℂ) (adjoint B ψ) x
      rwa [adjoint_inner_left, hψ, norm_one] at this
    have h2 : 1 ≤ ‖adjoint B ψ‖ ^ 2 * (‖x‖ ^ 2 + 1) := by
      have := pow_le_pow_left₀ zero_le_one h1 2
      rw [one_pow, mul_pow] at this
      nlinarith [sq_nonneg ‖adjoint B ψ‖]
    rw [div_le_iff₀ (by positivity)]
    calc c ≤ c * (‖adjoint B ψ‖ ^ 2 * (‖x‖ ^ 2 + 1)) := le_mul_of_one_le_right hc.le h2
      _ = c * ‖adjoint B ψ‖ ^ 2 * (‖x‖ ^ 2 + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (factorization_form_bounds B T hT ψ).1 (by positivity)
  · rintro ⟨δ, hδ, h⟩
    refine (mem_range_iff_inner_sq_le B φ).2 ⟨‖T‖ / δ, by positivity, fun ψ => ?_⟩
    by_cases ha : ⟪ψ, φ⟫ = 0
    · rw [ha, norm_zero]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]; positivity
    set a := ⟪ψ, φ⟫
    have hψ' : ⟪((starRingEnd ℂ) a)⁻¹ • ψ, φ⟫ = 1 := by
      rw [inner_smul_left, map_inv₀, Complex.conj_conj, inv_mul_cancel₀ ha]
    have hF := h _ hψ'
    rw [map_smul, inner_smul_left, inner_smul_right, norm_mul, norm_mul, map_inv₀,
      Complex.conj_conj, norm_inv, norm_inv, RCLike.norm_conj] at hF
    have hb := (factorization_form_bounds B T hT ψ).2
    have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    have : δ * ‖a‖ ^ 2 ≤ ‖⟪ψ, (B ∘L T ∘L adjoint B) ψ⟫‖ := by
      calc δ * ‖a‖ ^ 2 ≤ ‖a‖⁻¹ * (‖a‖⁻¹ * ‖⟪ψ, (B ∘L T ∘L adjoint B) ψ⟫‖) * ‖a‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hF (by positivity)
        _ = _ := by field_simp
    nlinarith

omit [CompleteSpace H] in
/-- `‖S ψ‖² = |⟪ψ, S S ψ⟫|` for self-adjoint `S`. -/
theorem norm_sq_apply_eq_of_isSelfAdjoint [CompleteSpace H] {S : H →L[ℂ] H}
    (hS : IsSelfAdjoint S) (ψ : H) : ‖S ψ‖ ^ 2 = ‖⟪ψ, (S ∘L S) ψ⟫‖ := by
  rw [comp_apply, ← adjoint_inner_left, hS.adjoint_eq, inner_self_eq_norm_sq_to_K]
  simp

/-- **Abstract range identity (Kirsch).** If `S` is a self-adjoint square root of a factorized
operator, `S S = B T B*` with bounded coercive `T`, then `Range S = Range B`. -/
theorem range_eq_of_sqrt_factorization (B : X →L[ℂ] H) (T : X →L[ℂ] X) {c : ℝ} (hc : 0 < c)
    (hT : ∀ x, c * ‖x‖ ^ 2 ≤ ‖⟪x, T x⟫‖) {S : H →L[ℂ] H} (hS : IsSelfAdjoint S)
    (hSS : S ∘L S = B ∘L T ∘L adjoint B) : Set.range S = Set.range B := by
  have key : ∀ ψ, ‖adjoint S ψ‖ ^ 2 = ‖⟪ψ, (B ∘L T ∘L adjoint B) ψ⟫‖ := fun ψ => by
    rw [hS.adjoint_eq, norm_sq_apply_eq_of_isSelfAdjoint hS, hSS]
  apply Set.Subset.antisymm
  · refine range_subset_of_adjoint_sq_le S B (norm_nonneg T) fun ψ => ?_
    rw [key]; exact (factorization_form_bounds B T hT ψ).2
  · refine range_subset_of_adjoint_sq_le B S (inv_nonneg.2 hc.le) fun ψ => ?_
    rw [key, inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact (factorization_form_bounds B T hT ψ).1

/-- **Range identity `Range F^{1/2} = Range B`** for a positive factorized operator
`F = B T B*` with coercive `T`; the square root is the continuous functional calculus one. -/
theorem range_sqrt_eq_of_factorization (B : X →L[ℂ] H) (T : X →L[ℂ] X) {c : ℝ} (hc : 0 < c)
    (hT : ∀ x, c * ‖x‖ ^ 2 ≤ ‖⟪x, T x⟫‖) {F : H →L[ℂ] H} (hF : 0 ≤ F)
    (hfac : F = B ∘L T ∘L adjoint B) : Set.range (CFC.sqrt F : H →L[ℂ] H) = Set.range B := by
  refine range_eq_of_sqrt_factorization B T hc hT (CFC.sqrt_nonneg F).isSelfAdjoint ?_
  rw [← hfac, ← mul_def, CFC.sqrt_mul_sqrt_self F hF]

/-- **`(F* F)^{1/4}` range identity, positive case.** For `F = B T B* ≥ 0` with coercive `T`,
`Range (F* F)^{1/4} = Range B`, where `(F* F)^{1/4} = √(√(F* F))`. -/
theorem range_fourthRoot_eq_of_factorization (B : X →L[ℂ] H) (T : X →L[ℂ] X) {c : ℝ}
    (hc : 0 < c) (hT : ∀ x, c * ‖x‖ ^ 2 ≤ ‖⟪x, T x⟫‖) {F : H →L[ℂ] H} (hF : 0 ≤ F)
    (hfac : F = B ∘L T ∘L adjoint B) :
    Set.range (CFC.sqrt (CFC.sqrt (adjoint F * F)) : H →L[ℂ] H) = Set.range B := by
  have hsa : adjoint F = F := hF.isSelfAdjoint.adjoint_eq
  rw [hsa, CFC.sqrt_mul_self F hF]
  exact range_sqrt_eq_of_factorization B T hc hT hF hfac

/-- Real part `Re F = (F + F*) / 2` of an operator. -/
noncomputable def reOp (F : H →L[ℂ] H) : H →L[ℂ] H := (1 / 2 : ℂ) • (F + adjoint F)

/-- Imaginary part `Im F = (F - F*) / (2 i)` of an operator. -/
noncomputable def imOp (F : H →L[ℂ] H) : H →L[ℂ] H := (1 / (2 * Complex.I)) • (F - adjoint F)

/-- Kirsch's `F♯ = Re F + Im F` (equal to `|Re F| + |Im F|` when both parts are `≥ 0`). -/
noncomputable def fSharp (F : H →L[ℂ] H) : H →L[ℂ] H := reOp F + imOp F

/-- `⟪x, F♯ x⟫ = Re ⟪x, F x⟫ + Im ⟪x, F x⟫`. -/
theorem inner_fSharp (F : H →L[ℂ] H) (x : H) :
    ⟪x, fSharp F x⟫ = ((⟪x, F x⟫.re + ⟪x, F x⟫.im : ℝ) : ℂ) := by
  have hadj : ⟪x, adjoint F x⟫ = (starRingEnd ℂ) ⟪x, F x⟫ := by
    rw [adjoint_inner_right, inner_conj_symm]
  simp only [fSharp, reOp, imOp, add_apply, smul_apply, sub_apply, inner_add_right,
    inner_smul_right, inner_sub_right]
  rw [hadj]
  generalize ⟪x, F x⟫ = z
  apply Complex.ext <;> simp; ring

/-- `F♯` of a factorization is the factorization with middle factor `T♯`. -/
theorem fSharp_factorization (B : X →L[ℂ] H) (T : X →L[ℂ] X) :
    fSharp (B ∘L T ∘L adjoint B) = B ∘L fSharp T ∘L adjoint B := by
  ext x
  simp [fSharp, reOp, imOp, adjoint_comp]

/-- **Coercivity of `T♯`.** If `Re ⟪x, T x⟫ ≥ 0`, `Im ⟪x, T x⟫ ≥ 0` and `T` is coercive, then
so is `T♯ = Re T + Im T`. -/
theorem fSharp_coercive (T : X →L[ℂ] X) {c : ℝ} (hre : ∀ x, 0 ≤ ⟪x, T x⟫.re)
    (him : ∀ x, 0 ≤ ⟪x, T x⟫.im) (hT : ∀ x, c * ‖x‖ ^ 2 ≤ ‖⟪x, T x⟫‖) (x : X) :
    c * ‖x‖ ^ 2 ≤ ‖⟪x, fSharp T x⟫‖ := by
  rw [inner_fSharp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (hre x) (him x))]
  have h := Complex.norm_le_abs_re_add_abs_im ⟪x, T x⟫
  rw [abs_of_nonneg (hre x), abs_of_nonneg (him x)] at h
  linarith [hT x]

/-- `F♯ ≥ 0` (Loewner order) as soon as `Re ⟪x, F x⟫ + Im ⟪x, F x⟫ ≥ 0` for all `x`. -/
theorem fSharp_nonneg (F : H →L[ℂ] H) (h : ∀ x, 0 ≤ ⟪x, F x⟫.re + ⟪x, F x⟫.im) :
    0 ≤ fSharp F := by
  rw [nonneg_iff_isPositive, isPositive_iff_complex]
  intro x
  rw [← inner_conj_symm, inner_fSharp, Complex.conj_ofReal]
  exact ⟨by simp, by simpa using h x⟩

/-- **Range identity for `F♯` (Kirsch).** For `F = B T B*` with `Re T ≥ 0`, `Im T ≥ 0` and `T`
coercive: `F♯ ≥ 0` and `Range F♯^{1/2} = Range B`. -/
theorem range_sqrt_fSharp_eq (B : X →L[ℂ] H) (T : X →L[ℂ] X) {c : ℝ} (hc : 0 < c)
    (hre : ∀ x, 0 ≤ ⟪x, T x⟫.re) (him : ∀ x, 0 ≤ ⟪x, T x⟫.im)
    (hT : ∀ x, c * ‖x‖ ^ 2 ≤ ‖⟪x, T x⟫‖) :
    0 ≤ fSharp (B ∘L T ∘L adjoint B) ∧
      Set.range (CFC.sqrt (fSharp (B ∘L T ∘L adjoint B)) : H →L[ℂ] H) = Set.range B := by
  have hnn : 0 ≤ fSharp (B ∘L T ∘L adjoint B) := by
    refine fSharp_nonneg _ fun ψ => ?_
    rw [inner_factorization]
    exact add_nonneg (hre _) (him _)
  exact ⟨hnn, range_sqrt_eq_of_factorization B (fSharp T) hc (fSharp_coercive T hre him hT) hnn
    (fSharp_factorization B T)⟩

/-- Coefficients of `A ψ` in an eigenbasis of a self-adjoint `A`. -/
theorem inner_basis_apply_of_eigen {ι : Type*} (b : HilbertBasis ι ℂ H) {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) {μ : ι → ℝ} (hAb : ∀ i, A (b i) = (μ i : ℂ) • b i) (i : ι) (ψ : H) :
    ⟪b i, A ψ⟫ = μ i * ⟪b i, ψ⟫ := by
  rw [← adjoint_inner_left, hA.adjoint_eq, hAb, inner_smul_left, Complex.conj_ofReal]

/-- **Picard criterion.** For a self-adjoint `A` diagonal in a Hilbert basis `b` with nonzero real
eigenvalues `μ i`: `φ ∈ Range A ↔ ∑ |⟪b i, φ⟫|² / μ i² < ∞`. -/
theorem picard_criterion {ι : Type*} (b : HilbertBasis ι ℂ H) {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) {μ : ι → ℝ} (hμ : ∀ i, μ i ≠ 0)
    (hAb : ∀ i, A (b i) = (μ i : ℂ) • b i) (φ : H) :
    φ ∈ Set.range A ↔ Summable (fun i => ‖⟪b i, φ⟫‖ ^ 2 / μ i ^ 2) := by
  constructor
  · rintro ⟨ψ, rfl⟩
    refine (b.orthonormal.inner_products_summable ψ).congr fun i => ?_
    rw [inner_basis_apply_of_eigen b hA hAb, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
    field_simp [hμ i]
  · intro hs
    let c : ι → ℂ := fun i => ⟪b i, φ⟫ / μ i
    have hc : Memℓp c 2 := by
      rw [memℓp_gen_iff (by norm_num)]
      refine hs.congr fun i => ?_
      simp only [c, norm_div, Complex.norm_real, Real.norm_eq_abs, ENNReal.toReal_ofNat]
      rw [Real.rpow_two, div_pow, sq_abs]
    refine ⟨b.repr.symm ⟨c, hc⟩, ?_⟩
    apply b.repr.injective
    apply lp.ext
    funext i
    rw [b.repr_apply_apply, b.repr_apply_apply, inner_basis_apply_of_eigen b hA hAb,
      ← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    change (μ i : ℂ) * (⟪b i, φ⟫ / μ i) = _
    field_simp [Complex.ofReal_ne_zero.2 (hμ i)]

omit [CompleteSpace H] in
/-- A positive square root acts on an eigenvector of its square (eigenvalue `ν > 0`) by `√ν`. -/
theorem apply_eq_sqrt_smul_of_mul_self_eq {S F : H →L[ℂ] H} (hS : 0 ≤ S) (hSS : S * S = F)
    {v : H} {ν : ℝ} (hν : 0 < ν) (hv : F v = (ν : ℂ) • v) : S v = (Real.sqrt ν : ℂ) • v := by
  set r : ℂ := (Real.sqrt ν : ℂ) with hr_def
  set w := S v - r • v with hw_def
  have h1 : S (S v) = (ν : ℂ) • v := by
    change (S * S) v = _
    rw [hSS, hv]
  have hr : r * r = ν := by
    rw [hr_def, ← Complex.ofReal_mul, Real.mul_self_sqrt hν.le]
  have hw : S w = -(r • w) := by
    rw [hw_def, map_sub, map_smul, h1, smul_sub, smul_smul, hr]
    abel
  have hpos := (nonneg_iff_isPositive.1 hS).re_inner_nonneg_left w
  rw [hw, inner_neg_left, inner_smul_left, inner_self_eq_norm_sq_to_K, hr_def,
    Complex.conj_ofReal] at hpos
  have hs : 0 < Real.sqrt ν := Real.sqrt_pos.2 hν
  have hw0 : ‖w‖ ^ 2 ≤ 0 := by
    have : (-((Real.sqrt ν : ℂ) * (‖w‖ : ℂ) ^ 2)).re = -(Real.sqrt ν * ‖w‖ ^ 2) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_re]
    change 0 ≤ (-((Real.sqrt ν : ℂ) * (‖w‖ : ℂ) ^ 2)).re at hpos
    rw [this] at hpos
    nlinarith [sq_nonneg ‖w‖]
  have : w = 0 := by
    have := le_antisymm hw0 (sq_nonneg _)
    simpa using this
  exact sub_eq_zero.1 this

/-- **Picard criterion for the factorization method.** For `F = B T B* ≥ 0` with coercive `T`
and a Hilbert basis `b` of eigenvectors of `F` with eigenvalues `ν i > 0`:
`φ ∈ Range B ↔ ∑ |⟪b i, φ⟫|² / ν i < ∞`. -/
theorem picard_factorization (B : X →L[ℂ] H) (T : X →L[ℂ] X) {c : ℝ} (hc : 0 < c)
    (hT : ∀ x, c * ‖x‖ ^ 2 ≤ ‖⟪x, T x⟫‖) {F : H →L[ℂ] H} (hF : 0 ≤ F)
    (hfac : F = B ∘L T ∘L adjoint B) {ι : Type*} (b : HilbertBasis ι ℂ H) {ν : ι → ℝ}
    (hν : ∀ i, 0 < ν i) (hb : ∀ i, F (b i) = (ν i : ℂ) • b i) (φ : H) :
    φ ∈ Set.range B ↔ Summable (fun i => ‖⟪b i, φ⟫‖ ^ 2 / ν i) := by
  rw [← range_sqrt_eq_of_factorization B T hc hT hF hfac,
    picard_criterion b (CFC.sqrt_nonneg F).isSelfAdjoint (μ := fun i => Real.sqrt (ν i))
      (fun i => (Real.sqrt_pos.2 (hν i)).ne')
      (fun i => apply_eq_sqrt_smul_of_mul_self_eq (CFC.sqrt_nonneg F)
        (CFC.sqrt_mul_sqrt_self F hF) (hν i) (hb i))]
  simp_rw [Real.sq_sqrt (hν _).le]

/-- **Factorization method, `F♯` form.** For `F = B T B*` with `Re T ≥ 0`, `Im T ≥ 0`, `T`
coercive, and a Hilbert eigenbasis `(b i, ν i)` of `F♯` with `ν i > 0`:
`φ ∈ Range B ↔ ∑ |⟪b i, φ⟫|² / ν i < ∞`. -/
theorem factorization_method_criterion (B : X →L[ℂ] H) (T : X →L[ℂ] X) {c : ℝ} (hc : 0 < c)
    (hre : ∀ x, 0 ≤ ⟪x, T x⟫.re) (him : ∀ x, 0 ≤ ⟪x, T x⟫.im)
    (hT : ∀ x, c * ‖x‖ ^ 2 ≤ ‖⟪x, T x⟫‖) {ι : Type*} (b : HilbertBasis ι ℂ H) {ν : ι → ℝ}
    (hν : ∀ i, 0 < ν i) (hb : ∀ i, fSharp (B ∘L T ∘L adjoint B) (b i) = (ν i : ℂ) • b i)
    (φ : H) : φ ∈ Set.range B ↔ Summable (fun i => ‖⟪b i, φ⟫‖ ^ 2 / ν i) :=
  picard_factorization B (fSharp T) hc (fSharp_coercive T hre him hT)
    (range_sqrt_fSharp_eq B T hc hre him hT).1 (fSharp_factorization B T) b hν hb φ

/-! ## Point scatterers in `ℝ³` -/

/-- The operator of a matrix between Euclidean spaces. -/
noncomputable def matOp {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) :
    EuclideanSpace ℂ (Fin q) →L[ℂ] EuclideanSpace ℂ (Fin p) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)

theorem matOp_apply {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) (x : EuclideanSpace ℂ (Fin q))
    (i : Fin p) : matOp A x i = ∑ j, A i j * x j := by
  simp [matOp, Matrix.mulVec, dotProduct]

theorem adjoint_matOp {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) :
    adjoint (matOp A) = matOp Aᴴ := by
  rw [matOp, matOp, ← LinearMap.adjoint_toContinuousLinearMap,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

theorem matOp_mul {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) (B : Matrix (Fin q) (Fin r) ℂ) :
    matOp (A * B) = matOp A ∘L matOp B := by
  ext x i
  simp only [comp_apply, matOp_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Far field `φ_p(ω) = e^{-i k ⟨ω, p⟩}` of a point source at `p` in direction `ω`. -/
noncomputable def pointFarField (k : ℝ) (ω p : R3) : ℂ :=
  Complex.exp (-((k * inner ℝ ω p : ℝ) : ℂ) * Complex.I)

theorem star_pointFarField (k : ℝ) (ω p : R3) :
    star (pointFarField k ω p) = Complex.exp (((k * inner ℝ ω p : ℝ) : ℂ) * Complex.I) := by
  rw [pointFarField, Complex.star_def, ← Complex.exp_conj]
  simp

/-- Data matrix `G_{ij} = e^{-i k ⟨ω_i, y_j⟩}` (`N` directions, `m` scatterers). -/
noncomputable def dataMatrix {N m : ℕ} (k : ℝ) (ω : Fin N → R3) (y : Fin m → R3) :
    Matrix (Fin N) (Fin m) ℂ :=
  Matrix.of fun i j => pointFarField k (ω i) (y j)

/-- Born far-field matrix of point scatterers at `y j` with strengths `τ j`, observation
direction `ω i`, incident direction `ω l`: `F_{il} = ∑ⱼ τⱼ e^{-i k ⟨ω_i - ω_l, y_j⟩}`. -/
noncomputable def bornPointFarFieldMatrix {N m : ℕ} (k : ℝ) (ω : Fin N → R3) (y : Fin m → R3)
    (τ : Fin m → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i l =>
    ∑ j, τ j * Complex.exp (-((k * inner ℝ (ω i - ω l) (y j) : ℝ) : ℂ) * Complex.I)

/-- **Matrix factorization** `F = G diag(τ) G*`. -/
theorem bornPointFarFieldMatrix_eq {N m : ℕ} (k : ℝ) (ω : Fin N → R3) (y : Fin m → R3)
    (τ : Fin m → ℂ) :
    bornPointFarFieldMatrix k ω y τ =
      dataMatrix k ω y * Matrix.diagonal τ * (dataMatrix k ω y)ᴴ := by
  ext i l
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, dataMatrix, Matrix.of_apply,
    bornPointFarFieldMatrix, star_pointFarField]
  simp only [pointFarField]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (Complex.exp _) (τ j), mul_assoc, ← Complex.exp_add, inner_sub_left]
  congr 2
  push_cast
  ring

/-- **Operator factorization** `F = G T G*` with `T = diag(τ)`. -/
theorem bornPointFarFieldOp_factorization {N m : ℕ} (k : ℝ) (ω : Fin N → R3) (y : Fin m → R3)
    (τ : Fin m → ℂ) :
    matOp (bornPointFarFieldMatrix k ω y τ) =
      matOp (dataMatrix k ω y) ∘L matOp (Matrix.diagonal τ) ∘L
        adjoint (matOp (dataMatrix k ω y)) := by
  rw [adjoint_matOp, ← matOp_mul, ← matOp_mul, bornPointFarFieldMatrix_eq, Matrix.mul_assoc]

theorem inner_matOp_diagonal {m : ℕ} (τ : Fin m → ℂ) (x : EuclideanSpace ℂ (Fin m)) :
    ⟪x, matOp (Matrix.diagonal τ) x⟫ = ∑ j, τ j * ((‖x j‖ ^ 2 : ℝ) : ℂ) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [matOp_apply]
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, RCLike.inner_apply]
  rw [Complex.ofReal_pow, ← Complex.conj_mul']
  ring

/-- **Coercivity of the point-scatterer middle factor**: `Im τⱼ ≥ c` gives
`c ‖x‖² ≤ |⟪x, diag(τ) x⟫|`; with `Re τⱼ ≥ 0` the real and imaginary parts are `≥ 0`. -/
theorem diagonal_form_props {m : ℕ} (τ : Fin m → ℂ) {c : ℝ} (hre : ∀ j, 0 ≤ (τ j).re)
    (him : ∀ j, c ≤ (τ j).im) (hc : 0 ≤ c) (x : EuclideanSpace ℂ (Fin m)) :
    0 ≤ ⟪x, matOp (Matrix.diagonal τ) x⟫.re ∧ 0 ≤ ⟪x, matOp (Matrix.diagonal τ) x⟫.im ∧
      c * ‖x‖ ^ 2 ≤ ‖⟪x, matOp (Matrix.diagonal τ) x⟫‖ := by
  rw [inner_matOp_diagonal]
  have hre' : (∑ j, τ j * ((‖x j‖ ^ 2 : ℝ) : ℂ)).re = ∑ j, (τ j).re * ‖x j‖ ^ 2 := by
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
  have him' : (∑ j, τ j * ((‖x j‖ ^ 2 : ℝ) : ℂ)).im = ∑ j, (τ j).im * ‖x j‖ ^ 2 := by
    simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      zero_add]
  have hnorm : ‖x‖ ^ 2 = ∑ j, ‖x j‖ ^ 2 := EuclideanSpace.norm_sq_eq x
  refine ⟨?_, ?_, ?_⟩
  · rw [hre']; exact Finset.sum_nonneg fun j _ => mul_nonneg (hre j) (sq_nonneg _)
  · rw [him']
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hc.trans (him j)) (sq_nonneg _)
  · refine le_trans ?_ (Complex.im_le_norm _)
    rw [him', hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (him j) (sq_nonneg _)

/-- A unit vector exposing `p`: `⟪v, p⟫ = ‖p‖`. -/
theorem exists_unit_inner_eq_norm (p : R3) : ∃ v : R3, ‖v‖ = 1 ∧ inner ℝ v p = ‖p‖ := by
  by_cases hp : p = 0
  · refine ⟨EuclideanSpace.single 0 1, by simp, by simp [hp]⟩
  · have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
    refine ⟨‖p‖⁻¹ • p, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn], ?_⟩
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp

/-- The exposing direction of a norm-maximal point separates it strictly from the others. -/
theorem inner_lt_of_norm_le {v p q : R3} (hv : ‖v‖ = 1) (hp : inner ℝ v p = ‖p‖)
    (hq : ‖q‖ ≤ ‖p‖) (hne : q ≠ p) : inner ℝ v q < ‖p‖ := by
  have h1 : inner ℝ v q ≤ ‖q‖ := by
    simpa [hv] using real_inner_le_norm v q
  refine lt_of_le_of_ne (h1.trans hq) fun heq => hne ?_
  have hqn : ‖q‖ = ‖p‖ := le_antisymm hq (heq ▸ h1)
  have eq_q : ‖q‖ • v = q := by
    have := (inner_eq_norm_mul_iff_real (x := v) (y := q)).1 (by rw [hv, one_mul, heq, hqn])
    rwa [hv, one_smul] at this
  have eq_p : ‖p‖ • v = p := by
    have := (inner_eq_norm_mul_iff_real (x := v) (y := p)).1 (by rw [hv, one_mul, hp])
    rwa [hv, one_smul] at this
  rw [← eq_q, ← eq_p, hqn]

/-- A unit vector orthogonal to a given vector of `ℝ³`. -/
theorem exists_unit_orthogonal (v : R3) : ∃ u : R3, ‖u‖ = 1 ∧ inner ℝ u v = 0 := by
  have hK : (ℝ ∙ v) ≠ ⊤ := by
    intro h
    have h1 := finrank_span_le_card (R := ℝ) ({v} : Set R3)
    rw [h, finrank_top, finrank_euclideanSpace_fin] at h1
    simp at h1
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := (ℝ ∙ v)ᗮ)
    (by rwa [Ne, Submodule.orthogonal_eq_bot_iff])
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
  · rw [real_inner_smul_left, real_inner_comm,
      Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self v) hw, mul_zero]

/-- Points of the great circle through orthonormal `u, v` are unit vectors. -/
theorem norm_cos_smul_add_sin_smul {u v : R3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) (t : ℝ) : ‖Real.cos t • u + Real.sin t • v‖ = 1 := by
  have h : ‖Real.cos t • u + Real.sin t • v‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, huv,
      hu, hv, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [Real.cos_sq_add_sin_sq t, sq_abs (Real.cos t), sq_abs (Real.sin t)]
  have h0 := norm_nonneg (Real.cos t • u + Real.sin t • v)
  nlinarith

/-- `|exp(-i k (cos(i s) α + sin(i s) β))| = e^{k sinh(s) β}`. -/
theorem norm_exp_circle_mul_I (k α β s : ℝ) :
    ‖Complex.exp (-(k : ℂ) * (Complex.cos (s * Complex.I) * α + Complex.sin (s * Complex.I) * β)
        * Complex.I)‖ = Real.exp (k * Real.sinh s * β) := by
  rw [Complex.norm_exp, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- **Linear independence of point-source far fields on `S²`.** If
`∑_{p ∈ P} c p e^{-i k ⟨ω, p⟩} = 0` for every unit `ω` (`k > 0`), then every `c p = 0`. -/
theorem pointFarField_coeff_eq_zero {k : ℝ} (hk : 0 < k) (P : Finset R3) (c : R3 → ℂ)
    (h : ∀ ω : R3, ‖ω‖ = 1 → ∑ p ∈ P, c p * pointFarField k ω p = 0) :
    ∀ p ∈ P, c p = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨p₁, hp₁, hc₁⟩ := hne
  set Q := P.filter (fun p => c p ≠ 0)
  have hQ : Q.Nonempty := ⟨p₁, Finset.mem_filter.2 ⟨hp₁, hc₁⟩⟩
  obtain ⟨p₀, hp₀Q, hmax⟩ := Q.exists_max_image (fun p => ‖p‖) hQ
  obtain ⟨hp₀, hc₀⟩ := Finset.mem_filter.1 hp₀Q
  obtain ⟨v, hv, hvp⟩ := exists_unit_inner_eq_norm p₀
  obtain ⟨u, hu, huv⟩ := exists_unit_orthogonal v
  -- the analytic continuation along the complexified great circle
  set f : ℂ → ℂ := fun τ => ∑ p ∈ P, c p * Complex.exp (-(k : ℂ) *
    (Complex.cos τ * (inner ℝ u p : ℝ) + Complex.sin τ * (inner ℝ v p : ℝ)) * Complex.I)
    with hf_def
  have hf_real : ∀ t : ℝ, f t = 0 := by
    intro t
    rw [← h _ (norm_cos_smul_add_sin_smul hu hv huv t)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [pointFarField, inner_add_left, real_inner_smul_left]
    congr 2
    push_cast
    ring
  have hdiff : Differentiable ℂ f := by
    rw [hf_def]; fun_prop
  have hzero : ∀ τ, f τ = 0 := by
    have hfreq : ∃ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, f z = 0 := by
      have ht : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin 0 {0}ᶜ)
          (nhdsWithin 0 {0}ᶜ) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · exact (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          simpa using ht
      exact ht.frequently (Filter.Eventually.frequently (Filter.Eventually.of_forall hf_real))
    intro τ
    exact (AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (fun z _ => hdiff.analyticAt z) isPreconnected_univ (Set.mem_univ 0) hfreq)
      (Set.mem_univ τ)
  -- dominant-term estimate at `τ = i s`
  set β : R3 → ℝ := fun p => inner ℝ v p
  have hβ : ∀ p ∈ P, p ≠ p₀ → c p ≠ 0 → β p < β p₀ := by
    intro p hp hpp hcp
    have := inner_lt_of_norm_le hv hvp (hmax p (Finset.mem_filter.2 ⟨hp, hcp⟩)) hpp
    simpa [β, hvp] using this
  have hbound : ∀ s : ℝ, ‖c p₀‖ ≤
      ∑ p ∈ P.erase p₀, ‖c p‖ * Real.exp (k * (β p - β p₀) * Real.sinh s) := by
    intro s
    have h0 := hzero (s * Complex.I)
    simp only [hf_def] at h0
    rw [← Finset.add_sum_erase _ _ hp₀, add_eq_zero_iff_eq_neg] at h0
    have hn := congrArg norm h0
    rw [norm_neg, norm_mul, norm_exp_circle_mul_I] at hn
    have hle := hn.le.trans (norm_sum_le _ _)
    simp only [norm_mul, norm_exp_circle_mul_I] at hle
    have hE : 0 < Real.exp (k * Real.sinh s * inner ℝ v p₀) := Real.exp_pos _
    rw [← le_div_iff₀ hE, Finset.sum_div] at hle
    refine hle.trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
    rw [mul_div_assoc, ← Real.exp_sub]
    congr 2
    simp only [β]
    ring
  have hlim : Filter.Tendsto
      (fun s => ∑ p ∈ P.erase p₀, ‖c p‖ * Real.exp (k * (β p - β p₀) * Real.sinh s))
      Filter.atTop (nhds 0) := by
    have hsinh : Filter.Tendsto Real.sinh Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono' Filter.atTop
        ((Filter.eventually_ge_atTop 0).mono fun s hs => Real.self_le_sinh_iff.2 hs)
        Filter.tendsto_id
    rw [show (0 : ℝ) = ∑ p ∈ P.erase p₀, (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun p hp => ?_
    obtain ⟨hpp, hpP⟩ := Finset.mem_erase.1 hp
    by_cases hcp : c p = 0
    · simp [hcp]
    · have hneg : k * (β p - β p₀) < 0 :=
        mul_neg_of_pos_of_neg hk (sub_neg.2 (hβ p hpP hpp hcp))
      have := Real.tendsto_exp_atBot.comp (hsinh.const_mul_atTop_of_neg hneg)
      simpa using this.const_mul ‖c p‖
  have : ‖c p₀‖ ≤ 0 := ge_of_tendsto' hlim hbound
  exact hc₀ (norm_le_zero_iff.1 this)

/-- **Full-aperture range test for point scatterers.** For `k > 0`, the point-source far field
`φ_z` lies in the span of the scatterers' far fields on `S²` iff `z` is one of the scatterers. -/
theorem pointScatterer_range_test {k : ℝ} (hk : 0 < k) {m : ℕ} (y : Fin m → R3) (z : R3) :
    (∃ x : Fin m → ℂ, ∀ ω : R3, ‖ω‖ = 1 →
      ∑ j, x j * pointFarField k ω (y j) = pointFarField k ω z) ↔ z ∈ Set.range y := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    by_contra hz
    set P := insert z (Finset.univ.image y)
    set c : R3 → ℂ := fun q =>
      (∑ j ∈ Finset.univ.filter (fun j => y j = q), x j) - if q = z then 1 else 0
    have hsum : ∀ ω : R3, ‖ω‖ = 1 → ∑ q ∈ P, c q * pointFarField k ω q = 0 := by
      intro ω hω
      have h1 : ∑ q ∈ P, (∑ j ∈ Finset.univ.filter (fun j => y j = q), x j) *
          pointFarField k ω q = ∑ j, x j * pointFarField k ω (y j) := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := P) (g := y)
          (fun j _ => Finset.mem_insert_of_mem (Finset.mem_image_of_mem y (Finset.mem_univ j)))]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [(Finset.mem_filter.1 hj).2]
      have h2 : ∑ q ∈ P, (if q = z then (1 : ℂ) else 0) * pointFarField k ω q =
          pointFarField k ω z := by
        simp [P]
      simp only [c, sub_mul, Finset.sum_sub_distrib, h1, h2, hx ω hω, sub_self]
    have hz0 := pointFarField_coeff_eq_zero hk P c hsum z (Finset.mem_insert_self _ _)
    have hempty : Finset.univ.filter (fun j => y j = z) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h => hz ⟨j, h⟩
    simp [c, hempty] at hz0
  · rintro ⟨j₀, rfl⟩
    refine ⟨Pi.single j₀ 1, fun ω _ => ?_⟩
    simp [Pi.single_apply]

/-- The test vector `(φ_z(ω_i))_i` of `N` measured directions. -/
noncomputable def pointSourceVec {N : ℕ} (k : ℝ) (ω : Fin N → R3) (z : R3) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun i => pointFarField k (ω i) z

/-- A scatterer position always passes the finite-aperture range test. -/
theorem pointSourceVec_mem_range {N m : ℕ} (k : ℝ) (ω : Fin N → R3) (y : Fin m → R3) {z : R3}
    (hz : z ∈ Set.range y) : pointSourceVec k ω z ∈ Set.range (matOp (dataMatrix k ω y)) := by
  obtain ⟨j₀, rfl⟩ := hz
  refine ⟨EuclideanSpace.single j₀ 1, ?_⟩
  ext i
  simp [matOp_apply, dataMatrix, pointSourceVec]

/-- **Factorization method for `m` absorbing point scatterers in `ℝ³`** (`N` directions, Born
model, `Re τⱼ ≥ 0`, `Im τⱼ ≥ c > 0`): the far-field matrix factorizes `F = G diag(τ) G*`,
`F♯ ≥ 0`, `Range F♯^{1/2} = Range G`, every scatterer position passes the test, Kirsch's
inf-criterion characterizes `Range G`, and with full aperture `S²` the range test is exact:
`φ_z` is a combination of the scatterers' far fields iff `z` is a scatterer. -/
theorem pointScatterer_factorization_method {k : ℝ} (hk : 0 < k) {N m : ℕ} (ω : Fin N → R3)
    (y : Fin m → R3) (τ : Fin m → ℂ) {c : ℝ} (hc : 0 < c) (hre : ∀ j, 0 ≤ (τ j).re)
    (him : ∀ j, c ≤ (τ j).im) :
    matOp (bornPointFarFieldMatrix k ω y τ) =
        matOp (dataMatrix k ω y) ∘L matOp (Matrix.diagonal τ) ∘L
          adjoint (matOp (dataMatrix k ω y)) ∧
      0 ≤ fSharp (matOp (bornPointFarFieldMatrix k ω y τ)) ∧
      Set.range (CFC.sqrt (fSharp (matOp (bornPointFarFieldMatrix k ω y τ))) :
          EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) =
        Set.range (matOp (dataMatrix k ω y)) ∧
      (∀ z ∈ Set.range y, pointSourceVec k ω z ∈
        Set.range (CFC.sqrt (fSharp (matOp (bornPointFarFieldMatrix k ω y τ))) :
          EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))) ∧
      (∀ φ, φ ∈ Set.range (matOp (dataMatrix k ω y)) ↔ ∃ δ > 0, ∀ ψ, ⟪ψ, φ⟫ = 1 →
        δ ≤ ‖⟪ψ, matOp (bornPointFarFieldMatrix k ω y τ) ψ⟫‖) ∧
      (∀ z : R3, (∃ x : Fin m → ℂ, ∀ θ : R3, ‖θ‖ = 1 →
        ∑ j, x j * pointFarField k θ (y j) = pointFarField k θ z) ↔ z ∈ Set.range y) := by
  have hfac := bornPointFarFieldOp_factorization k ω y τ
  have hprops := diagonal_form_props τ hre him hc.le
  have hsh := range_sqrt_fSharp_eq (matOp (dataMatrix k ω y)) (matOp (Matrix.diagonal τ)) hc
    (fun x => (hprops x).1) (fun x => (hprops x).2.1) (fun x => (hprops x).2.2)
  rw [← hfac] at hsh
  refine ⟨hfac, hsh.1, hsh.2, fun z hz => ?_, fun φ => ?_, pointScatterer_range_test hk y⟩
  · rw [hsh.2]; exact pointSourceVec_mem_range k ω y hz
  · rw [hfac]
    exact mem_range_iff_inf_criterion _ _ hc (fun x => (hprops x).2.2) φ

/-- **Witness.** One absorbing point scatterer at the origin, `k = 1`, `τ = i`, three directions:
the hypotheses of `pointScatterer_factorization_method` hold, the origin passes the full-aperture
range test, and `e₀` fails it. -/
theorem pointScatterer_witness :
    (∃ x : Fin 1 → ℂ, ∀ θ : R3, ‖θ‖ = 1 →
        ∑ j, x j * pointFarField 1 θ (![0] j) = pointFarField 1 θ 0) ∧
      ¬ (∃ x : Fin 1 → ℂ, ∀ θ : R3, ‖θ‖ = 1 →
        ∑ j, x j * pointFarField 1 θ (![0] j) = pointFarField 1 θ (EuclideanSpace.single 0 1)) ∧
      0 ≤ fSharp (matOp (bornPointFarFieldMatrix 1 (fun i : Fin 3 => EuclideanSpace.single i 1)
        ![0] ![Complex.I])) := by
  refine ⟨(pointScatterer_range_test one_pos ![0] 0).2 ⟨0, rfl⟩, fun h => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := (pointScatterer_range_test one_pos ![0] _).1 h
    have := congrArg (fun v : R3 => v 0) hj
    simp [Fin.fin_one_eq_zero j] at this
  · exact (pointScatterer_factorization_method one_pos _ ![0] ![Complex.I] one_pos
      (fun j => by fin_cases j; simp) (fun j => by fin_cases j; simp)).2.1

end MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D
