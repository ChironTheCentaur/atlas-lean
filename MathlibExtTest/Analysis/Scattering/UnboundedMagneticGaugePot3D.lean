/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugePot3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D MeasureTheory Real
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D ComplexConjugate
open scoped ENNReal SchwartzMap FourierTransform LineDeriv ContDiff

/-! Statement freeze for MS8a-G1a (the finite gauge potential `ψ_S`). -/

example (S : Finset ℤ) (H : Fin 3 → R3 → ℂ) (x : R3) :
    habPsiC S H x =
      ∑ k ∈ S, ∑ l, ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * convK (dil ((2 : ℝ) ^ k) (lpEll l)) (H l) x :=
  rfl

example (j : Fin 3) (φ : R3 → ℂ) (x : R3) : pd j φ x = fderiv ℝ φ x (EuclideanSpace.single j 1) :=
  rfl

example (S : Finset ℤ) {H : Fin 3 → R3 → ℂ} (hH : ∀ l, Integrable (H l)) :
    ContDiff ℝ ∞ (habPsiC S H) := contDiff_habPsiC S hH

example (S : Finset ℤ) {H : Fin 3 → R3 → ℂ} (hH : ∀ l, Integrable (H l)) (j : Fin 3) (x : R3) :
    pd j (habPsiC S H) x = ∑ l, rzT (lpK j l) S (H l) x := pd_habPsiC S hH j x

example (S : Finset ℤ) {H : Fin 3 → R3 → ℂ} (hH : ∀ l z, conj (H l z) = H l z) (x : R3) :
    conj (habPsiC S H x) = habPsiC S H x := conj_habPsiC S hH x

example (l : Fin 3) (x : R3) : conj (lpEll l x) = lpEll l x := conj_lpEll l x
