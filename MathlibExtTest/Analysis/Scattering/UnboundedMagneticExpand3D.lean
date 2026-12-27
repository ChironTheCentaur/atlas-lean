/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D

/-! Statement freeze and axiom audit for MS6b (Step 0 on a CGO pair). -/

/-- Sign sub-test: the exponentials cancel and the main term is `−2iτ U(e₁+ie₂)·H f₁f₂`. -/
example (P₁ P₂ : MagPot) (τ : ℝ) (U : Rot) (f₁ : R3 → ℂ) (Df₁ : Fin 3 → R3 → ℂ) (f₂ : R3 → ℂ)
    (Df₂ : Fin 3 → R3 → ℂ) (x : R3) :
    stepZeroIntegrand P₁ P₂ (cgoU τ (rotHabFrame U) f₁) (cgoG τ (rotHabFrame U) f₁ Df₁)
        (cgoU τ (rotHabFrame U).neg f₂) (cgoG τ (rotHabFrame U).neg f₂ Df₂) x =
      -2 * Complex.I * τ * (∑ j, rotFrameZ U j * ((P₁.A j x : ℂ) - P₂.A j x)) * (f₁ x * f₂ x) +
        stepZeroIntegrand P₁ P₂ f₁ Df₁ f₂ Df₂ x :=
  stepZero_cgo_rot P₁ P₂ τ U f₁ Df₁ f₂ Df₂ x

/-- The frame is Haberman's `ζ(τ, U) = τ U(e₁ + i e₂)`. -/
example (τ : ℝ) (U : Rot) (j : Fin 3) : habZeta τ (rotHabFrame U) j = τ * rotFrameZ U j :=
  habZeta_rotHabFrame τ U j

/-- With equal potentials only the `f`-level integrand is left (no main term). -/
example (P : MagPot) (τ : ℝ) (F : HabFrame) (f₁ : R3 → ℂ) (Df₁ : Fin 3 → R3 → ℂ)
    (f₂ : R3 → ℂ) (Df₂ : Fin 3 → R3 → ℂ) (x : R3) :
    stepZeroIntegrand P P (cgoU τ F f₁) (cgoG τ F f₁ Df₁) (cgoU τ F.neg f₂)
        (cgoG τ F.neg f₂ Df₂) x = 0 := by
  rw [stepZero_cgo]; simp [stepZeroIntegrand]

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D.stepZero_cgo_rot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stepZero_cgo_rot
