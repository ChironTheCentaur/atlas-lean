/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.RadialSchwartzInterpPrelim

@[expose] public section

open scoped FourierTransform SchwartzMap

namespace MathlibExtTest.Analysis.Fourier.RadialSchwartzInterpPrelim

open MathlibExt.Analysis.Fourier.RadialSchwartzInterpPrelim

/-! The forward map in the two CKMRV cases, `(n, k₀) = (8, 1)` and `(24, 2)`. -/

noncomputable example : RadialSchwartz 8 → RapidSampleData 1 := forwardMap 8 1
noncomputable example : RadialSchwartz 24 → RapidSampleData 2 := forwardMap 24 2

example (f : RadialSchwartz 8) : (forwardMap 8 1 f).1 = coeffs 8 1 f.1 := by simp

/-- The CKMRV statement in dimension 8 is bijectivity of the forward map. -/
example : CKMRV 8 1 ↔ Function.Bijective (forwardMap 8 1) := ckmrv_iff_bijective_forwardMap

example : CKMRV 24 2 ↔ Function.Bijective (forwardMap 24 2) := ckmrv_iff_bijective_forwardMap

/-! Rapid decrease holds for every Schwartz function, radial or not. -/

example (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) : RapidlyDecreasingSamples (coeffs 3 0 f) :=
  coeffs_rapidlyDecreasing f

/-! The Fourier transform of a radial Schwartz function is radial. -/

example (f : RadialSchwartz 8) :
    Radial (FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin 8), ℂ)) f.1) :=
  f.2.fourier

/-- The image of the forward map consists of the sample sequences of a radial function and of
its (radial) Fourier transform. -/
noncomputable example (f : RadialSchwartz 24) :
    RadialSchwartz 24 :=
  ⟨FourierTransform.fourierCLM ℂ _ f.1, f.2.fourier⟩

/-! The radial profile is even, and the axis embedding has the expected norm. -/

example (f : RadialSchwartz 8) (r : ℝ) :
    (f.1 ∘ realIncl) (-r) = (f.1 ∘ realIncl) r :=
  f.2.comp_realIncl_even r

example : ‖(realIncl (-3) : EuclideanSpace ℝ (Fin 2))‖ = 3 := by
  rw [norm_realIncl]
  norm_num

example : ‖(realIncl (Real.sqrt (2 * (5 : ℕ))) : EuclideanSpace ℝ (Fin 8))‖ ^ 2 = 10 := by
  have h := norm_realIncl_sqrt_pow (n := 8) 5 1
  norm_num at h ⊢
  exact h

/-! A concrete rapidly decreasing sequence via `rapidlyDecreasing_of_bound`: the zero
sequence. -/

example : RapidlyDecreasing (k₀ := 0) fun _ ↦ (0 : ℂ) :=
  rapidlyDecreasing_of_bound fun _ ↦ ⟨0, fun _ ↦ by simp⟩

end MathlibExtTest.Analysis.Fourier.RadialSchwartzInterpPrelim

#print axioms MathlibExt.Analysis.Fourier.RadialSchwartzInterpPrelim.forwardMap
#print axioms MathlibExt.Analysis.Fourier.RadialSchwartzInterpPrelim.coeffs_rapidlyDecreasing
#print axioms MathlibExt.Analysis.Fourier.RadialSchwartzInterpPrelim.Radial.fourier
#print axioms MathlibExt.Analysis.Fourier.RadialSchwartzInterpPrelim.Radial.comp_realIncl_even
#print axioms MathlibExt.Analysis.Fourier.RadialSchwartzInterpPrelim.ckmrv_iff_bijective_forwardMap
#print axioms MathlibExt.Analysis.Fourier.RadialSchwartzInterpPrelim.injective_forwardMap_iff
