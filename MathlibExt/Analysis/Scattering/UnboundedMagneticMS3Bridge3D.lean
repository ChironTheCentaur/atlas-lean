/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseFrame3D
public import MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D

/-!
# Unbounded magnetic stability, MS3 bridge (a): the phase kernel is `𝓕⁻ lpBump`

MS3's phase `habPhase κ χ N U A` is generic in a Schwartz kernel `κ`, through
`convK (dil N κ)`. With `κ = 𝓕⁻ lpBump` this is the low-pass `lpLow N` of the dyadic theory
(`HabermanDyadicSlob3D`), so MS3's bounds apply to the phase built from `A_{≤N}`:

* `dil_eq_lpKer`: `dil N (𝓕⁻ lpBump) = lpKer N`;
* `convK_lpKer_eq_lpLow`: `convK (dil N (𝓕⁻ lpBump)) A = lpLow N A` for `A ∈ L¹`, `N > 0`;
* `habSrc_lpBump`: `habSrc (𝓕⁻ lpBump) χ N U A = χ · ∑ⱼ (Ue)ⱼ · lpLow N Aⱼ`.
-/

@[expose] public noncomputable section

open MeasureTheory FourierTransform
open scoped SchwartzMap

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticMS3Bridge3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The phase kernel used by the dyadic theory: `𝓕⁻ lpBump` as a Schwartz map. -/
def lpKappa : 𝓢(R3, ℂ) := 𝓕⁻ lpBump

theorem lpKappa_apply (z : R3) : lpKappa z = 𝓕⁻ (lpBump : R3 → ℂ) z := by
  rw [lpKappa, SchwartzMap.fourierInv_coe]

theorem dil_eq_lpKer (N : ℝ) : dil N (lpKappa : R3 → ℂ) = lpKer N := by
  funext z
  rw [dil, lpKer, kerDil, lpKappa_apply, Complex.real_smul]

theorem convK_lpKer_eq_lpLow {N : ℝ} (hN : 0 < N) {A : R3 → ℂ} (hA : Integrable A) :
    convK (dil N (lpKappa : R3 → ℂ)) A = lpLow N A := by
  funext x
  rw [dil_eq_lpKer, convK, lpLow_eq_conv hN hA]

theorem habSrc_lpBump (χ : R3 → ℂ) {N : ℝ} (hN : 0 < N) (U : R3 ≃ₗᵢ[ℝ] R3)
    {A : Fin 3 → R3 → ℂ} (hA : ∀ j, Integrable (A j)) (x : R3) :
    habSrc lpKappa χ N U A x = χ x * ∑ j, frameZ U j * lpLow N (A j) x := by
  rw [habSrc]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [convK_lpKer_eq_lpLow hN (hA j)]

theorem habPhase_lpBump (χ : R3 → ℂ) {N : ℝ} (hN : 0 < N) (U : R3 ≃ₗᵢ[ℝ] R3)
    {A : Fin 3 → R3 → ℂ} (hA : ∀ j, Integrable (A j)) :
    habPhase lpKappa χ N U A =
      cauchyPhase (frameZ U) (fun x => χ x * ∑ j, frameZ U j * lpLow N (A j) x) := by
  rw [habPhase]
  congr 1
  funext x
  exact habSrc_lpBump χ hN U hA x

end MathlibExt.Analysis.Scattering.UnboundedMagneticMS3Bridge3D
