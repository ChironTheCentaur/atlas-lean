/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeL2_3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D MeasureTheory Real Filter Topology
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open scoped ENNReal SchwartzMap FourierTransform LineDeriv ContDiff

/-! Statement freeze for MS8a-G1b (the `L²` side of the finite gauge). -/

example (S : Finset ℤ) (H : Fin 3 → R3 → ℂ) (j : Fin 3) (x : R3) :
    habGsub S H j x = H j x - ∑ l, rzT (lpK j l) S (H l) x := rfl

example (S : Finset ℤ) (ξ : R3) : habPhiS S ξ = ∑ k ∈ S, lpPhi (((2 : ℝ) ^ k)⁻¹ • ξ) := rfl

example (ξ : R3) (j l : Fin 3) : habP ξ j l = ξ j * ξ l / ‖ξ‖ ^ 2 := rfl

example (a : Fin 3 → ℂ) (ξ : R3) :
    habPerpSq a ξ = ∑ j, ‖a j - ∑ l, ((habP ξ j l : ℝ) : ℂ) * a l‖ ^ 2 := rfl

example (n : ℕ) : habS n = (Finset.range (2 * n + 1)).image fun j : ℕ => (j : ℤ) - n := rfl

example (S : Finset ℤ) {H : Fin 3 → R3 → ℂ} (hH : ∀ l, Integrable (H l)) (j : Fin 3) (x : R3) :
    habGsub S H j x = H j x - pd j (habPsiC S H) x := habGsub_eq S hH j x

example (S : Finset ℤ) {H : Fin 3 → R3 → ℂ} (hH : ∀ l, Integrable (H l)) (j : Fin 3) (ξ : R3) :
    𝓕 (habGsub S H j) ξ =
      𝓕 (H j) ξ - ∑ l, ((habP ξ j l : ℝ) : ℂ) * (habPhiS S ξ : ℂ) * 𝓕 (H l) ξ :=
  fourier_habGsub S hH j ξ

example (S : Finset ℤ) {H : Fin 3 → R3 → ℂ} (hH : ∀ l, Integrable (H l))
    (hH2 : ∀ l, MemLp (H l) 2) :
    ∫⁻ x, ∑ j, ‖habGsub S H j x‖ₑ ^ 2 ≤
      2 * (∫⁻ ξ, ENNReal.ofReal (habPerpSq (fun l => 𝓕 (H l) ξ) ξ)) +
        2 * ∫⁻ ξ, ENNReal.ofReal ((1 - habPhiS S ξ) ^ 2 * ∑ l, ‖𝓕 (H l) ξ‖ ^ 2) :=
  lintegral_habGsub_le S hH hH2

example {H : Fin 3 → R3 → ℂ} (hH : ∀ l, Integrable (H l)) (hH2 : ∀ l, MemLp (H l) 2) :
    Tendsto (fun n : ℕ =>
      ∫⁻ ξ, ENNReal.ofReal ((1 - habPhiS (habS n) ξ) ^ 2 * ∑ l, ‖𝓕 (H l) ξ‖ ^ 2))
      atTop (𝓝 0) := tendsto_habTail hH hH2

example {H : Fin 3 → R3 → ℂ} (hH : ∀ l, Integrable (H l)) (hH2 : ∀ l, MemLp (H l) 2)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ n : ℕ, ∫⁻ x, ∑ j, ‖habGsub (habS n) H j x‖ₑ ^ 2 ≤
      2 * (∫⁻ ξ, ENNReal.ofReal (habPerpSq (fun l => 𝓕 (H l) ξ) ξ)) + η :=
  exists_habS_le hH hH2 hη
