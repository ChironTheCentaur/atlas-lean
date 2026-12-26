/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeKernel3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D MeasureTheory Real
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open scoped ENNReal SchwartzMap FourierTransform LineDeriv

/-! Statement freeze for MS8a-G0b(3) (gauge kernels and their Fourier symbols). -/

example (ξ : R3) : lpPhi ξ = lpBumpC ξ - lpBumpC ((2 : ℝ) • ξ) := rfl

example (l : Fin 3) (ξ : R3) :
    lpSymF l ξ = (2 * π * Complex.I)⁻¹ * ((ξ l / ‖ξ‖ ^ 2 * lpPhi ξ : ℝ) : ℂ) := rfl

example (l : Fin 3) : lpEll l = 𝓕⁻ (lpSym l) := rfl

example (j l : Fin 3) : lpK j l = ∂_{eb j} (lpEll l) := rfl

example (j l : Fin 3) : ∫ z, lpK j l z = 0 := integral_lpK j l

example {ξ : R3} (hξ : ‖ξ‖ ≤ 1 / 2) : lpPhi ξ = 0 := lpPhi_eq_zero hξ

example (κ : R3 → ℂ) {N : ℝ} (hN : 0 < N) (ξ : R3) : 𝓕 (dil N κ) ξ = 𝓕 κ (N⁻¹ • ξ) :=
  fourier_dil κ hN ξ

example (n : ℤ) (m : ℕ) (ξ : R3) :
    ∑ j ∈ Finset.range m, lpPhi (((2 : ℝ) ^ (-((j : ℤ) - n))) • ξ) =
      lpBumpC (((2 : ℝ) ^ (-((m : ℤ) - 1 - n))) • ξ) - lpBumpC (((2 : ℝ) ^ (n + 1)) • ξ) :=
  sum_lpPhi_range n m ξ

example (j l : Fin 3) (S : Finset ℤ) {f : R3 → ℂ} (hf : Integrable f) (ξ : R3) :
    𝓕 (rzT (lpK j l) S f) ξ = ((ξ j * ξ l / ‖ξ‖ ^ 2 : ℝ) : ℂ) *
      (∑ k ∈ S, (lpPhi (((2 : ℝ) ^ k)⁻¹ • ξ) : ℂ)) * 𝓕 f ξ :=
  fourier_rzT_lpK j l S hf ξ
