/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcQGood3D

/-!
# Conjugate amplitudes (Theorem A, q step, split Step 0)

The q cross terms of the split Step 0 remainder are q source functionals at the conjugate CGO
amplitude `conj a`. Lemma aq's amplitude class `HabAqAmp` and its norm `ampNorm` only see pointwise
norms of `b` and its derivatives, so both are invariant under `b ↦ conj ∘ b`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticAmpConj3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `conj ∘ b` written through the real isometry `conjLIE`. -/
theorem conj_comp_eq (b : R3 → ℂ) : (fun x => conj (b x)) = (Complex.conjLIE : ℂ → ℂ) ∘ b := rfl

theorem norm_iteratedFDeriv_conj (b : R3 → ℂ) (i : ℕ) (x : R3) :
    ‖iteratedFDeriv ℝ i (fun y => conj (b y)) x‖ = ‖iteratedFDeriv ℝ i b x‖ := by
  rw [conj_comp_eq]; exact Complex.conjLIE.norm_iteratedFDeriv_comp_left b x i

theorem norm_fderiv_conj (b : R3 → ℂ) (x : R3) :
    ‖fderiv ℝ (fun y => conj (b y)) x‖ = ‖fderiv ℝ b x‖ := by
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), ← norm_iteratedFDeriv_one (𝕜 := ℝ) b,
    norm_iteratedFDeriv_conj]

theorem conj_comp_eq' (b : R3 → ℂ) : (fun x => conj (b x)) = (Complex.conjCLE : ℂ → ℂ) ∘ b := by
  funext x; simp

theorem iteratedFDeriv_conj (b : R3 → ℂ) (i : ℕ) (x : R3) :
    iteratedFDeriv ℝ i (fun y => conj (b y)) x =
      ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin i => R3) ℂ ℂ
        (Complex.conjCLE : ℂ →L[ℝ] ℂ) (iteratedFDeriv ℝ i b x) := by
  rw [conj_comp_eq', Complex.conjCLE.iteratedFDeriv_comp_left]
  rfl

theorem fderiv_conj (b : R3 → ℂ) (x : R3) :
    fderiv ℝ (fun y => conj (b y)) x =
      ContinuousLinearMap.compL ℝ R3 ℂ ℂ (Complex.conjCLE : ℂ →L[ℝ] ℂ) (fderiv ℝ b x) := by
  rw [conj_comp_eq', Complex.conjCLE.comp_fderiv]
  rfl

theorem conj_conj_fun (b : R3 → ℂ) : (fun y => conj ((fun x => conj (b x)) y)) = b := by
  funext y; simp

/-- Measurability of a derivative-type function is invariant under `conj`, given a continuous map
`K` with `D(conj b) = K ∘ D b` for every `b`. -/
theorem aesm_conj_iff {X : Type*} [TopologicalSpace X] (D : (R3 → ℂ) → R3 → X) (K : X → X)
    (hK : Continuous K) (hD : ∀ b x, D (fun y => conj (b y)) x = K (D b x)) (b : R3 → ℂ) :
    AEStronglyMeasurable (D (fun y => conj (b y))) volume ↔ AEStronglyMeasurable (D b) volume := by
  constructor
  · intro h
    have e : D b = fun x => K (D (fun y => conj (b y)) x) := by
      funext x; rw [← hD, conj_conj_fun]
    rw [e]; exact hK.comp_aestronglyMeasurable h
  · intro h
    have e : D (fun y => conj (b y)) = fun x => K (D b x) := funext (hD b)
    rw [e]; exact hK.comp_aestronglyMeasurable h

theorem eLpNorm_conj_eq {X : Type*} [NormedAddCommGroup X] (D : (R3 → ℂ) → R3 → X) (K : X → X)
    (hK : Continuous K) (hD : ∀ b x, D (fun y => conj (b y)) x = K (D b x))
    (hn : ∀ b x, ‖D (fun y => conj (b y)) x‖ = ‖D b x‖) (b : R3 → ℂ) (p : ℝ≥0∞) :
    eLpNorm (D (fun y => conj (b y))) p volume = eLpNorm (D b) p volume := by
  by_cases h : AEStronglyMeasurable (D b) volume
  · exact eLpNorm_congr_norm_ae ((aesm_conj_iff D K hK hD b).2 h) h
      (Filter.Eventually.of_forall fun x => hn b x)
  · have h' := mt (aesm_conj_iff D K hK hD b).1 h
    simp [eLpNorm, h, h']

theorem eLpNorm_conj_iter (b : R3 → ℂ) (i : ℕ) (p : ℝ≥0∞) :
    eLpNorm (iteratedFDeriv ℝ i (fun y => conj (b y))) p volume =
      eLpNorm (iteratedFDeriv ℝ i b) p volume :=
  eLpNorm_conj_eq (fun b => iteratedFDeriv ℝ i b) _ (ContinuousLinearMap.continuous _)
    (fun b x => iteratedFDeriv_conj b i x) (fun b x => norm_iteratedFDeriv_conj b i x) b p

theorem eLpNorm_conj_fderiv (b : R3 → ℂ) (p : ℝ≥0∞) :
    eLpNorm (fderiv ℝ (fun y => conj (b y))) p volume = eLpNorm (fderiv ℝ b) p volume :=
  eLpNorm_conj_eq (fun b => fderiv ℝ b) _ (ContinuousLinearMap.continuous _)
    (fun b x => fderiv_conj b x) (fun b x => norm_fderiv_conj b x) b p

theorem eLpNorm_conj_val (b : R3 → ℂ) (p : ℝ≥0∞) :
    eLpNorm (fun y => conj (b y)) p volume = eLpNorm b p volume :=
  eLpNorm_conj_eq (fun b => b) (fun z => conj z) Complex.continuous_conj (fun _ _ => rfl)
    (fun b x => by simp) b p

/-- **`ampNorm` is conj-invariant.** -/
theorem ampNorm_conj (τ : ℝ) (b : R3 → ℂ) : ampNorm τ (fun y => conj (b y)) = ampNorm τ b := by
  simp only [ampNorm, eLpNorm_conj_val, eLpNorm_conj_fderiv, eLpNorm_conj_iter]

/-- **`HabAqAmp` is conj-invariant.** -/
theorem habAqAmp_conj {ρ : ℝ} {b : R3 → ℂ} (hb : HabAqAmp ρ b) : HabAqAmp ρ (fun y => conj (b y)) := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨B, hB⟩, ⟨B', hB'⟩⟩ := hb
  have hm := (aesm_conj_iff (fun b => fderiv ℝ b) _ (ContinuousLinearMap.continuous _)
    (fun b x => fderiv_conj b x) b).2 h3.aestronglyMeasurable
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨B, fun x => by simpa using hB x⟩,
    ⟨B', fun x => (norm_fderiv_conj b x).le.trans (hB' x)⟩⟩
  · rw [conj_comp_eq']; exact Complex.conjCLE.toContinuousLinearMap.integrable_comp h1
  · rw [conj_comp_eq']; exact Complex.conjCLE.differentiable.comp h2
  · exact h3.mono hm (Filter.Eventually.of_forall fun x => (norm_fderiv_conj b x).le)
  · exact h4.of_le hm (Filter.Eventually.of_forall fun x => (norm_fderiv_conj b x).le)
  · intro x hx; exact h5 (by simpa using hx)

end MathlibExt.Analysis.Scattering.UnboundedMagneticAmpConj3D
