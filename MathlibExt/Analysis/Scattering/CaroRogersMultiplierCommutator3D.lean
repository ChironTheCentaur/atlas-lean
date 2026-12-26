/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CaroRogersFourierMultiplier3D
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Commutators of Caro–Rogers multipliers with `x₂` (AH74, multiplier rung 2)

Second rung of the continuous-Fourier tool for Caro–Rogers (arXiv:1411.8001v2, Section 4): the
commutators with `x₂` that the convex weight `φ = τ x₂ + M x₂²/2` of Theorem 2 produces, on top of
`CaroRogersFourierMultiplier3D` (`m(D)^s`, `Y^s`).

## Main results

* `hasTemperateGrowth_fderiv_apply`: directional derivatives of temperate functions are temperate.
* `lineDerivOp_smulLeftCLM` (Leibniz rule on `𝓢`), `mulX2` (multiplication by `x₂`) and
  `fourier_mulX2`: `𝓕 (x₂ u) = (i / 2π) ∂_{ξ₂} 𝓕u`.
* `mulX2_comm_fourierMultiplierCLM`: for every temperate symbol `g`,
  `x₂ g(D) u - g(D)(x₂ u) = (i / 2π) (∂_{ξ₂} g)(D) u`; `mulX2_comm_crMD` for `g = m^s`.
* `fourierMultiplierCLM_comm`, `lineDerivOp_fourierMultiplierCLM`: multipliers commute with each
  other and with `∂_v`.
* `crPPhi τ M`: `e^{φ}(-Δ)(e^{-φ}u)` expanded, `P_τ u + 2M x₂∂₂u + M u - 2τM x₂u - M² x₂²u`, and
  `crPPhi_comm_crMD`:
  `[P_φ, m(D)^s] = 2M [x₂, m^s]∂₂ - 2τM [x₂, m^s] - M²(x₂[x₂, m^s] + [x₂, m^s]x₂)`.
* `crSymD_eq`: `∂_{ξ₂} m(2πξ)^s = (s/2) m(2πξ)^{s-2} · 2π qD(2πξ)` with
  `qD k = 4M⁻¹(‖k‖² - τ²)k₂ + 2M⁻¹τ²k₂`; `abs_qD_le`: `|qD| ≤ (2/τ + 2/M) m²`;
  `norm_crSymD_le`: `|∂_{ξ₂} m^s| ≤ 2π|s|(1/τ + 1/M) m^s`.
* `crY_crComm_le` (**commutator estimate**):
  `‖[x₂, m(D)^s] u‖_{Y^t} ≤ |s| (1/τ + 1/M) ‖u‖_{Y^{s+t}}` for all real `s, t`.

## Scope (what is NOT proved here)

* `crPPhi` is the expanded form of `e^{φ}(-Δ)e^{-φ}`; the pointwise identity with the conjugated
  Laplacian (a product-rule computation for `Δ(e^{-φ} u)`) is not stated.
* Only the first `ξ₂`-derivative of `m^s` is computed; the higher derivatives `∂^d_{ξ₂} m^{-1/2}`
  (`d ≥ 7`) and the pseudo-locality of `m(D)^{-1/2}` away from `{|x₂| ≤ R}` (Lemmas 4.2–4.6), and
  Theorem 2 itself, are later rungs.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CaroRogersMultiplierCommutator3D

open MeasureTheory Real SchwartzMap FourierTransform LineDeriv
open scoped SchwartzMap ContDiff
open MathlibExt.Analysis.Scattering.CaroRogersFourierMultiplier3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: directional derivatives of temperate functions -/

section Deriv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A directional derivative `x ↦ Dg(x) v` of a temperate function has temperate growth. -/
theorem hasTemperateGrowth_fderiv_apply {g : E → F} (hg : g.HasTemperateGrowth) (v : E) :
    (fun x ↦ fderiv ℝ g x v).HasTemperateGrowth := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.1.fderiv_right (m := ∞) le_rfl
  refine ⟨?_, fun n ↦ ?_⟩
  · exact hfd.clm_apply contDiff_const
  obtain ⟨k, C, hC⟩ := hg.2 (n + 1)
  refine ⟨k, ‖v‖ * C, fun x ↦ ?_⟩
  calc ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ g y v) x‖
      ≤ ‖v‖ * ‖iteratedFDeriv ℝ n (fderiv ℝ g) x‖ :=
        norm_iteratedFDeriv_clm_apply_const hfd.contDiffAt (by exact_mod_cast le_top)
    _ = ‖v‖ * ‖iteratedFDeriv ℝ (n + 1) g x‖ := by rw [norm_iteratedFDeriv_fderiv]
    _ ≤ ‖v‖ * (C * (1 + ‖x‖) ^ k) := mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
    _ = ‖v‖ * C * (1 + ‖x‖) ^ k := by ring

end Deriv

/-! ## Section 2: Leibniz rule and multiplication by `x₂` -/

section Leibniz

/-- **Leibniz rule** for `smulLeftCLM`: `∂_v (g F) = (∂_v g) F + g ∂_v F`. -/
theorem lineDerivOp_smulLeftCLM {g : R3 → ℂ} (hg : g.HasTemperateGrowth) (v : R3)
    (F : 𝓢(R3, ℂ)) :
    ∂_{v} (smulLeftCLM ℂ g F) =
      smulLeftCLM ℂ (fun ξ ↦ fderiv ℝ g ξ v) F + smulLeftCLM ℂ g (∂_{v} F) := by
  ext ξ
  have hg' := hasTemperateGrowth_fderiv_apply hg v
  have hgd : DifferentiableAt ℝ g ξ := (hg.1.differentiable (by simp)).differentiableAt
  have hFd : DifferentiableAt ℝ (F : R3 → ℂ) ξ := F.differentiableAt
  have heq : (smulLeftCLM ℂ g F : R3 → ℂ) = fun x ↦ g x • F x := by
    funext x; exact smulLeftCLM_apply_apply hg F x
  rw [add_apply, lineDerivOp_apply_eq_fderiv, heq, smulLeftCLM_apply_apply hg',
    smulLeftCLM_apply_apply hg, lineDerivOp_apply_eq_fderiv, fderiv_fun_smul hgd hFd]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- Multiplication by the coordinate `x₂` on `𝓢(ℝ³, ℂ)`. -/
def mulX2 : 𝓢(R3, ℂ) →L[ℂ] 𝓢(R3, ℂ) := smulLeftCLM ℂ (fun x : R3 ↦ ((x 2 : ℝ) : ℂ))

theorem hasTemperateGrowth_x2C : (fun x : R3 ↦ ((x 2 : ℝ) : ℂ)).HasTemperateGrowth := by
  have := hasTemperateGrowth_coord 2; fun_prop

theorem mulX2_apply (u : 𝓢(R3, ℂ)) (x : R3) : mulX2 u x = ((x 2 : ℝ) : ℂ) * u x := by
  rw [mulX2, smulLeftCLM_apply_apply hasTemperateGrowth_x2C, smul_eq_mul]

/-- `𝓕 (x₂ u) = (i / 2π) ∂_{ξ₂} 𝓕 u`. -/
theorem fourier_mulX2 (u : 𝓢(R3, ℂ)) :
    𝓕 (mulX2 u) = (Complex.I / (2 * π)) • ∂_{e2} (𝓕 u) := by
  rw [lineDerivOp_fourier_eq]
  ext ξ
  have hin : (fun x : R3 ↦ inner ℝ x e2).HasTemperateGrowth :=
    Function.hasTemperateGrowth_inner_left e2
  have hpt : smulLeftCLM ℂ (fun x : R3 ↦ inner ℝ x e2) u = mulX2 u := by
    ext x
    rw [smulLeftCLM_apply_apply hin, mulX2_apply, Complex.real_smul]
    simp [e2, EuclideanSpace.inner_single_right]
  rw [smul_apply, FourierTransform.fourier_smul, smul_apply, hpt, smul_smul]
  have hπ : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  have : Complex.I / (2 * π) * -(2 * π * Complex.I) = 1 := by
    field_simp; simp [Complex.I_sq]
  rw [this, one_smul]

end Leibniz

/-! ## Section 3: the commutator `[x₂, g(D)] = (i / 2π) (∂_{ξ₂} g)(D)` -/

section Commutator

/-- **Commutator with `x₂`**: for every temperate symbol `g`,
`x₂ g(D) u - g(D)(x₂ u) = (i / 2π) (∂_{ξ₂} g)(D) u`. -/
theorem mulX2_comm_fourierMultiplierCLM {g : R3 → ℂ} (hg : g.HasTemperateGrowth)
    (u : 𝓢(R3, ℂ)) :
    mulX2 (fourierMultiplierCLM ℂ g u) - fourierMultiplierCLM ℂ g (mulX2 u) =
      (Complex.I / (2 * π)) • fourierMultiplierCLM ℂ (fun ξ ↦ fderiv ℝ g ξ e2) u := by
  have hg' := hasTemperateGrowth_fderiv_apply hg e2
  have h : 𝓕 (mulX2 (fourierMultiplierCLM ℂ g u) - fourierMultiplierCLM ℂ g (mulX2 u)) =
      𝓕 ((Complex.I / (2 * π)) • fourierMultiplierCLM ℂ (fun ξ ↦ fderiv ℝ g ξ e2) u) := by
    rw [FourierTransform.fourier_sub, FourierTransform.fourier_smul, fourier_mulX2,
      fourier_fourierMultiplierCLM, fourier_fourierMultiplierCLM, fourier_mulX2,
      fourier_fourierMultiplierCLM, lineDerivOp_smulLeftCLM hg, map_smul, ← smul_sub]
    congr 1
    abel
  have := congrArg (fun f : 𝓢(R3, ℂ) ↦ 𝓕⁻ f) h
  simpa only [FourierTransform.fourierInv_fourier_eq] using this

variable {M τ : ℝ}

/-- The `ξ₂`-derivative of the Caro–Rogers symbol power, `∂_{ξ₂} m(2πξ)^s`. -/
def crSymD (M τ s : ℝ) (ξ : R3) : ℂ := fderiv ℝ (crSymC M τ s) ξ e2

theorem hasTemperateGrowth_crSymD (hM : 0 < M) (hτ : 0 < τ) (s : ℝ) :
    (crSymD M τ s).HasTemperateGrowth :=
  hasTemperateGrowth_fderiv_apply (hasTemperateGrowth_crSymC hM hτ s) e2

/-- `[x₂, m(D)^s] = (i / 2π) (∂_{ξ₂} m^s)(D)`. -/
theorem mulX2_comm_crMD (hM : 0 < M) (hτ : 0 < τ) (s : ℝ) (u : 𝓢(R3, ℂ)) :
    mulX2 (crMD M τ s u) - crMD M τ s (mulX2 u) =
      (Complex.I / (2 * π)) • fourierMultiplierCLM ℂ (crSymD M τ s) u :=
  mulX2_comm_fourierMultiplierCLM (hasTemperateGrowth_crSymC hM hτ s) u

end Commutator

/-! ## Section 4: the quadratic convex weight `φ = τ x₂ + M x₂² / 2` -/

section Convex

open Laplacian

variable {M τ : ℝ}

/-- Fourier multipliers commute with each other. -/
theorem fourierMultiplierCLM_comm {g h : R3 → ℂ} (hg : g.HasTemperateGrowth)
    (hh : h.HasTemperateGrowth) (u : 𝓢(R3, ℂ)) :
    fourierMultiplierCLM ℂ g (fourierMultiplierCLM ℂ h u) =
      fourierMultiplierCLM ℂ h (fourierMultiplierCLM ℂ g u) := by
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply hg hh,
    fourierMultiplierCLM_fourierMultiplierCLM_apply hh hg, mul_comm]

/-- Fourier multipliers commute with directional derivatives. -/
theorem lineDerivOp_fourierMultiplierCLM {g : R3 → ℂ} (hg : g.HasTemperateGrowth) (v : R3)
    (u : 𝓢(R3, ℂ)) :
    ∂_{v} (fourierMultiplierCLM ℂ g u) = fourierMultiplierCLM ℂ g (∂_{v} u) := by
  have hin : (fun x : R3 ↦ inner ℝ x v).HasTemperateGrowth :=
    Function.hasTemperateGrowth_inner_left v
  have h : 𝓕 (∂_{v} (fourierMultiplierCLM ℂ g u)) = 𝓕 (fourierMultiplierCLM ℂ g (∂_{v} u)) := by
    rw [fourier_lineDerivOp_eq, fourier_fourierMultiplierCLM, fourier_fourierMultiplierCLM,
      fourier_lineDerivOp_eq]
    ext ξ
    simp only [smul_apply, smulLeftCLM_apply_apply hin, smulLeftCLM_apply_apply hg]
    rw [smul_comm (inner ℝ ξ v) (g ξ), smul_comm (2 * π * Complex.I) (g ξ)]
  have := congrArg (fun f : 𝓢(R3, ℂ) ↦ 𝓕⁻ f) h
  simpa only [FourierTransform.fourierInv_fourier_eq] using this

/-- `e^{φ}(-Δ)(e^{-φ} u)` for `φ = τ x₂ + M x₂²/2`, expanded:
`P_τ u + 2M x₂ ∂₂u + M u - 2τM x₂ u - M² x₂² u` (with `P_τ = -Δ + 2τ∂₂ - τ²`). -/
def crPPhi (τ M : ℝ) (u : 𝓢(R3, ℂ)) : 𝓢(R3, ℂ) :=
  crPTau τ u + ((2 * M : ℝ) : ℂ) • mulX2 (∂_{e2} u) + ((M : ℝ) : ℂ) • u
    - ((2 * τ * M : ℝ) : ℂ) • mulX2 u - ((M ^ 2 : ℝ) : ℂ) • mulX2 (mulX2 u)

/-- The commutator `[x₂, m(D)^s] u = x₂ m(D)^s u - m(D)^s (x₂ u)`. -/
def crComm (M τ s : ℝ) (u : 𝓢(R3, ℂ)) : 𝓢(R3, ℂ) :=
  mulX2 (crMD M τ s u) - crMD M τ s (mulX2 u)

theorem crComm_eq (hM : 0 < M) (hτ : 0 < τ) (s : ℝ) (u : 𝓢(R3, ℂ)) :
    crComm M τ s u = (Complex.I / (2 * π)) • fourierMultiplierCLM ℂ (crSymD M τ s) u :=
  mulX2_comm_crMD hM hτ s u

/-- **Commutator of the convex-weight operator with `m(D)^s`** (the object of Caro–Rogers
Lemmas 4.2–4.6): only the `x₂`-dependent part of `P_φ` survives,
`[P_φ, m(D)^s] = 2M [x₂, m^s] ∂₂ - 2τM [x₂, m^s] - M² (x₂ [x₂, m^s] + [x₂, m^s] x₂)`. -/
theorem crPPhi_comm_crMD (hM : 0 < M) (hτ : 0 < τ) (s : ℝ) (u : 𝓢(R3, ℂ)) :
    crPPhi τ M (crMD M τ s u) - crMD M τ s (crPPhi τ M u) =
      ((2 * M : ℝ) : ℂ) • crComm M τ s (∂_{e2} u) - ((2 * τ * M : ℝ) : ℂ) • crComm M τ s u
        - ((M ^ 2 : ℝ) : ℂ) • (mulX2 (crComm M τ s u) + crComm M τ s (mulX2 u)) := by
  have hm := hasTemperateGrowth_crSymC hM hτ s
  have hP : crPTau τ (crMD M τ s u) = crMD M τ s (crPTau τ u) := by
    rw [crPTau_eq_fourierMultiplierCLM, crPTau_eq_fourierMultiplierCLM, crMD,
      fourierMultiplierCLM_comm (hasTemperateGrowth_pTau τ) hm]
  have hD : ∂_{e2} (crMD M τ s u) = crMD M τ s (∂_{e2} u) := by
    rw [crMD, lineDerivOp_fourierMultiplierCLM hm]
  simp only [crPPhi, crComm, hP, hD, map_add, map_sub, map_smul]
  module

end Convex

/-! ## Section 5: the explicit derivative `∂_{ξ₂} m^s` and the commutator bound -/

section Bounds


/-- `∂_{k₂}` of `crSymSq M τ k`: `4 M⁻¹ (‖k‖² - τ²) k₂ + 2 M⁻¹ τ² k₂`. -/
def qD (M τ : ℝ) (k : R3) : ℝ := 4 * M⁻¹ * (‖k‖ ^ 2 - τ ^ 2) * k 2 + 2 * M⁻¹ * τ ^ 2 * k 2

/-- `‖ξ + t e₂‖² = ‖ξ‖² + 2 t ξ₂ + t²`. -/
theorem norm_add_e2_sq (ξ : R3) (t : ℝ) : ‖ξ + t • e2‖ ^ 2 = ‖ξ‖ ^ 2 + 2 * t * ξ 2 + t ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, norm_smul]
  simp [e2, EuclideanSpace.inner_single_right]
  ring

/-- The symbol along the line `ξ + t e₂`, as an explicit polynomial in `t`. -/
theorem crSymSq_line (M τ : ℝ) (ξ : R3) (t : ℝ) :
    crSymSq M τ (freq (ξ + t • e2)) =
      M⁻¹ * ((2 * π) ^ 2 * (‖ξ‖ ^ 2 + 2 * t * ξ 2 + t ^ 2) - τ ^ 2) ^ 2
        + M⁻¹ * τ ^ 2 * ((2 * π) * (ξ 2 + t)) ^ 2 + M * τ ^ 2 := by
  have hc : ((2 * π) • (ξ + t • e2)) 2 = 2 * π * (ξ 2 + t) := by simp [e2]; ring
  rw [crSymSq, freq, norm_smul, mul_pow, norm_add_e2_sq, hc,
    Real.norm_of_nonneg (by positivity)]

/-- `d/dt crSymSq (2π(ξ + t e₂)) = 2π qD (2πξ)` at `t = 0`. -/
theorem hasDerivAt_crSymSq_line (M τ : ℝ) (ξ : R3) :
    HasDerivAt (fun t : ℝ ↦ crSymSq M τ (freq (ξ + t • e2))) ((2 * π) * qD M τ (freq ξ)) 0 := by
  simp_rw [crSymSq_line]
  have h1 : HasDerivAt (fun t : ℝ ↦ ‖ξ‖ ^ 2 + 2 * t * ξ 2 + t ^ 2) (2 * ξ 2) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).const_mul (2 * ξ 2)).const_add (‖ξ‖ ^ 2) |>.add
      ((hasDerivAt_id (0:ℝ)).pow 2)
    convert this using 1
    · funext t; simp; ring
    · simp
  have h2 := (((h1.const_mul ((2 * π) ^ 2)).sub_const (τ ^ 2)).pow 2).const_mul M⁻¹
  have h3 := ((((hasDerivAt_id (0:ℝ)).const_add (ξ 2)).const_mul (2 * π)).pow 2).const_mul
    (M⁻¹ * τ ^ 2)
  have := (h2.add h3).add_const (M * τ ^ 2)
  convert this using 1
  · funext t; simp only [Pi.add_apply, Pi.pow_apply, id]
  have hn : ‖freq ξ‖ ^ 2 = (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by
    simp [freq, norm_smul, mul_pow, abs_of_pos pi_pos]
  have hk : freq ξ 2 = 2 * π * ξ 2 := by simp [freq]
  simp only [qD, hn, hk, id]
  push_cast
  ring

/-- **Explicit first derivative**:
`∂_{ξ₂} m(2πξ)^s = (s/2) m(2πξ)^{s-2} · 2π qD(2πξ)`. -/
theorem crSymD_eq {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) (s : ℝ) (ξ : R3) :
    crSymD M τ s ξ = (((s / 2) * crSym M τ (s - 2) ξ * ((2 * π) * qD M τ (freq ξ)) : ℝ) : ℂ) := by
  have hd : DifferentiableAt ℝ (crSymC M τ s) ξ :=
    ((hasTemperateGrowth_crSymC hM hτ s).1.differentiable (by simp)).differentiableAt
  rw [crSymD, ← hd.lineDeriv_eq_fderiv]
  have hQ := hasDerivAt_crSymSq_line M τ ξ
  have hpos : crSymSq M τ (freq (ξ + (0 : ℝ) • e2)) ≠ 0 := (crSymSq_pos hM hτ _).ne'
  have hR := (hQ.rpow_const (p := s / 2) (Or.inl hpos)).ofReal_comp
  have : lineDeriv ℝ (crSymC M τ s) ξ e2 = deriv (fun t : ℝ ↦ crSymC M τ s (ξ + t • e2)) 0 := rfl
  rw [this]
  have hfun : (fun t : ℝ ↦ crSymC M τ s (ξ + t • e2)) =
      (fun t ↦ ((crSymSq M τ (freq (ξ + t • e2)) ^ (s / 2) : ℝ) : ℂ)) := by
    funext t; rfl
  rw [hfun, hR.deriv]
  simp only [zero_smul, add_zero, crSym]
  congr 1
  rw [show (s - 2) / 2 = s / 2 - 1 by ring]
  ring

/-- `|qD M τ k| ≤ (2/τ + 2/M) crSymSq M τ k` (two AM–GM steps). -/
theorem abs_qD_le {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) (k : R3) :
    |qD M τ k| ≤ (2 / τ + 2 / M) * crSymSq M τ k := by
  set A := ‖k‖ ^ 2 - τ ^ 2
  set b := k 2
  have hMi : 0 < M⁻¹ := inv_pos.mpr hM
  have hq : crSymSq M τ k = M⁻¹ * A ^ 2 + M⁻¹ * τ ^ 2 * b ^ 2 + M * τ ^ 2 := rfl
  have hqD : qD M τ k = 4 * M⁻¹ * A * b + 2 * M⁻¹ * τ ^ 2 * b := rfl
  -- `4 M⁻¹ |A b| ≤ (2/τ) M⁻¹ (A² + τ² b²)`
  have h1 : 4 * M⁻¹ * |A * b| ≤ 2 / τ * (M⁻¹ * A ^ 2 + M⁻¹ * τ ^ 2 * b ^ 2) := by
    have hab : 2 * τ * |A * b| ≤ A ^ 2 + τ ^ 2 * b ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|A| - τ * |b|), sq_abs A, sq_abs b, abs_nonneg A, abs_nonneg b]
    rw [div_mul_eq_mul_div, le_div_iff₀ hτ]
    nlinarith [mul_le_mul_of_nonneg_left hab (by positivity : (0 : ℝ) ≤ 2 * M⁻¹)]
  -- `2 M⁻¹ τ² |b| ≤ (2/M) (M⁻¹ τ² b² + M τ²)`
  have h2 : 2 * M⁻¹ * τ ^ 2 * |b| ≤ 2 / M * (M⁻¹ * τ ^ 2 * b ^ 2 + M * τ ^ 2) := by
    have hb : 2 * |b| ≤ M⁻¹ * b ^ 2 + M := by
      have : 0 ≤ (|b| - M) ^ 2 := sq_nonneg _
      have hMM : M * M⁻¹ = 1 := mul_inv_cancel₀ hM.ne'
      nlinarith [sq_abs b, mul_le_mul_of_nonneg_left this hMi.le]
    have : 2 / M * (M⁻¹ * τ ^ 2 * b ^ 2 + M * τ ^ 2) = M⁻¹ * τ ^ 2 * (2 * (M⁻¹ * b ^ 2 + M)) := by
      field_simp
    rw [this]
    have hc : (0 : ℝ) ≤ M⁻¹ * τ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hb hc, mul_nonneg hc (abs_nonneg b)]
  have hA2 : 0 ≤ 2 / τ * (M * τ ^ 2) + 2 / M * (M⁻¹ * A ^ 2) := by positivity
  rw [hqD, hq]
  calc |4 * M⁻¹ * A * b + 2 * M⁻¹ * τ ^ 2 * b|
      ≤ 4 * M⁻¹ * |A * b| + 2 * M⁻¹ * τ ^ 2 * |b| := by
        refine (abs_add_le _ _).trans ?_
        rw [show 4 * M⁻¹ * A * b = 4 * M⁻¹ * (A * b) by ring, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 4 * M⁻¹), abs_mul (2 * M⁻¹ * τ ^ 2) b,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * M⁻¹ * τ ^ 2)]
    _ ≤ _ := by nlinarith

/-- **Symbol bound for the commutator**: `|∂_{ξ₂} m^s| ≤ 2π |s| (1/τ + 1/M) m^s`. -/
theorem norm_crSymD_le {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) (s : ℝ) (ξ : R3) :
    ‖crSymD M τ s ξ‖ ≤ 2 * π * |s| * (1 / τ + 1 / M) * crSym M τ s ξ := by
  rw [crSymD_eq hM hτ, Complex.norm_real, Real.norm_eq_abs]
  have hq := crSymSq_pos hM hτ (freq ξ)
  have hs2 : crSym M τ s ξ = crSym M τ (s - 2) ξ * crSymSq M τ (freq ξ) := by
    rw [← crSym_two, ← crSym_add hM hτ]; ring_nf
  have hpos := crSym_pos hM hτ (s - 2) ξ
  have hQ := abs_qD_le hM hτ (freq ξ)
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hpos, abs_div, abs_two,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * π), hs2]
  have : |qD M τ (freq ξ)| ≤ 2 * (1 / τ + 1 / M) * crSymSq M τ (freq ξ) := by
    convert hQ using 2; ring
  have h0 : 0 ≤ |s| / 2 * crSym M τ (s - 2) ξ * (2 * π) := by positivity
  calc |s| / 2 * crSym M τ (s - 2) ξ * (2 * π * |qD M τ (freq ξ)|)
      = (|s| / 2 * crSym M τ (s - 2) ξ * (2 * π)) * |qD M τ (freq ξ)| := by ring
    _ ≤ (|s| / 2 * crSym M τ (s - 2) ξ * (2 * π)) *
          (2 * (1 / τ + 1 / M) * crSymSq M τ (freq ξ)) := mul_le_mul_of_nonneg_left this h0
    _ = _ := by ring

/-- **Commutator estimate**: `‖[x₂, m(D)^s] u‖_{Y^t} ≤ |s| (1/τ + 1/M) ‖u‖_{Y^{s+t}}`. -/
theorem crY_crComm_le {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) (s t : ℝ) (u : 𝓢(R3, ℂ)) :
    crY M τ t (crComm M τ s u) ≤ |s| * (1 / τ + 1 / M) * crY M τ (s + t) u := by
  set g : R3 → ℂ := crSymC M τ (-s) * crSymD M τ s with hg_def
  have hg : g.HasTemperateGrowth :=
    (hasTemperateGrowth_crSymC hM hτ (-s)).mul (hasTemperateGrowth_crSymD hM hτ s)
  have hbound : ∀ ξ, ‖g ξ‖ ≤ 2 * π * |s| * (1 / τ + 1 / M) := fun ξ ↦ by
    rw [hg_def, Pi.mul_apply, norm_mul, crSymC, Complex.norm_real,
      Real.norm_of_nonneg (crSym_pos hM hτ _ ξ).le]
    have h1 := norm_crSymD_le hM hτ s ξ
    have h2 : crSym M τ (-s) ξ * crSym M τ s ξ = 1 := by
      rw [← crSym_add hM hτ]; simp
    have h3 := (crSym_pos hM hτ (-s) ξ).le
    calc crSym M τ (-s) ξ * ‖crSymD M τ s ξ‖
        ≤ crSym M τ (-s) ξ * (2 * π * |s| * (1 / τ + 1 / M) * crSym M τ s ξ) :=
          mul_le_mul_of_nonneg_left h1 h3
      _ = 2 * π * |s| * (1 / τ + 1 / M) * (crSym M τ (-s) ξ * crSym M τ s ξ) := by ring
      _ = _ := by rw [h2, mul_one]
  have h := norm_fourierMultiplierCLM_toL2_le hg hbound (crMD M τ (s + t) u)
  have heq : crMD M τ t (crComm M τ s u) =
      (Complex.I / (2 * π)) • fourierMultiplierCLM ℂ g (crMD M τ (s + t) u) := by
    rw [crComm_eq hM hτ, map_smul, crMD, crMD,
      fourierMultiplierCLM_fourierMultiplierCLM_apply (hasTemperateGrowth_crSymC hM hτ _)
        (hasTemperateGrowth_crSymD hM hτ s),
      fourierMultiplierCLM_fourierMultiplierCLM_apply hg (hasTemperateGrowth_crSymC hM hτ _)]
    congr 3
    funext ξ
    simp only [hg_def, Pi.mul_apply, crSymC]
    rw [show t = -s + (s + t) by ring, crSym_add hM hτ (-s) (s + t)]
    · push_cast; ring_nf
  have hsm : ((Complex.I / (2 * π)) • fourierMultiplierCLM ℂ g (crMD M τ (s + t) u)).toLp 2 =
      (Complex.I / (2 * π)) • (fourierMultiplierCLM ℂ g (crMD M τ (s + t) u)).toLp 2 := by
    rw [← toLpCLM_apply (𝕜 := ℂ), map_smul, toLpCLM_apply]
  have hn : ‖Complex.I / (2 * π)‖ = 1 / (2 * π) := by
    rw [norm_div, Complex.norm_I]
    norm_cast
    rw [Real.norm_of_nonneg (by positivity)]
  rw [crY, heq, hsm, norm_smul, hn, crY]
  have hπ : (2 * π) ≠ 0 := by positivity
  generalize ‖(fourierMultiplierCLM ℂ g (crMD M τ (s + t) u)).toLp 2‖ = X at h ⊢
  generalize ‖(crMD M τ (s + t) u).toLp 2‖ = Y at h ⊢
  generalize (1 / τ + 1 / M) = c at h ⊢
  have h' : X ≤ 2 * π * (|s| * c * Y) := by linarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith

end Bounds

end MathlibExt.Analysis.Scattering.CaroRogersMultiplierCommutator3D
