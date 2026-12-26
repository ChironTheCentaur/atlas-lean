/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D`
-/

open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D.magnetic_integral_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magnetic_integral_identity

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D.magForm_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magForm_swap

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D.weakGrad_ae_zero_of_ae_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weakGrad_ae_zero_of_ae_zero

open MeasureTheory in
/-- Frozen form: `magForm A q u G φ ∇φ = 0` is exactly the equation in `IsMagSol`. -/
example (A : Fin 3 → R3 → ℂ) (q u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (ψ : R3 → ℂ)
    (K : Fin 3 → R3 → ℂ) : magForm A q u G ψ K =
    (∑ j, ∫ x, (-Complex.I * G j x + A j x * u x) * (Complex.I * K j x + A j x * ψ x)) +
      ∫ x, q x * u x * ψ x := rfl

open MeasureTheory Metric in
/-- Frozen statement of the integral identity. -/
example {R R' : ℝ} (hR : 0 < R) (hRR' : R < R')
    {A₁ A₂ : Fin 3 → R3 → ℂ} {q₁ q₂ : R3 → ℂ}
    (hA₁ : ∀ j, IsBddMagPot R (A₁ j)) (hA₂ : ∀ j, IsBddMagPot R (A₂ j))
    (hq₁ : IsBddMagPot R q₁) (hq₂ : IsBddMagPot R q₂)
    (hdata : ExteriorMagDataSubset R R' A₁ q₁ A₂ q₂)
    {u₁ : R3 → ℂ} {G₁ : Fin 3 → R3 → ℂ} (hu₁ : HasWeakGradIn R' u₁ G₁)
    (he₁ : ∀ φ, IsTestIn R' φ →
      (∑ j, ∫ x, (-Complex.I * G₁ j x + A₁ j x * u₁ x) *
        (Complex.I * pd j φ x + A₁ j x * φ x)) + ∫ x, q₁ x * u₁ x * φ x = 0)
    {v : R3 → ℂ} {H : Fin 3 → R3 → ℂ} (hv : HasWeakGradIn R' v H)
    (hev : ∀ φ, IsTestIn R' φ →
      (∑ j, ∫ x, (-Complex.I * H j x + -A₂ j x * v x) *
        (Complex.I * pd j φ x + -A₂ j x * φ x)) + ∫ x, q₂ x * v x * φ x = 0) :
    (∑ j, ∫ x, ((A₁ j x - A₂ j x) * (Complex.I * G₁ j x * v x - Complex.I * u₁ x * H j x) +
        (A₂ j x ^ 2 - A₁ j x ^ 2) * u₁ x * v x)) + ∫ x, (q₂ x - q₁ x) * u₁ x * v x = 0 :=
  magnetic_integral_identity hR hRR' hA₁ hA₂ hq₁ hq₂ hdata hu₁ he₁ hv hev
