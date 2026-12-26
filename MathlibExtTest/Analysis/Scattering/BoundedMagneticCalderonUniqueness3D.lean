/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonUniqueness3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.BoundedMagneticCalderonUniqueness3D`

Axiom audits, and the headline against the frozen M0 statement, both by name and with its body
(cut programmatically from `BoundedMagneticCalderonStatement3D`) restated.
-/

open MeasureTheory Metric Set
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonUniqueness3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonUniqueness3D.exists_rep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_rep

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonUniqueness3D.isMagSol_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isMagSol_congr

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonUniqueness3D.exteriorMagDataSubset_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exteriorMagDataSubset_congr

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonUniqueness3D.curlEqDistr_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curlEqDistr_congr

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonUniqueness3D.isBddMagPot_of_rep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isBddMagPot_of_rep

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonUniqueness3D.krupchykUhlmannUniqueness3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms krupchykUhlmannUniqueness3D

/-- Frozen headline, by name: the M0 statement. -/
example : KrupchykUhlmannUniqueness3D := krupchykUhlmannUniqueness3D

/-- Frozen headline, body restated (copied from the M0 statement file by a script). -/
example :
  ∀ R R' : ℝ, 0 < R → R < R' →
  ∀ (A₁ A₂ : Fin 3 → R3 → ℂ) (q₁ q₂ : R3 → ℂ),
    (∀ j, IsBddMagPot R (A₁ j)) → (∀ j, IsBddMagPot R (A₂ j)) →
    IsBddMagPot R q₁ → IsBddMagPot R q₂ →
    ExteriorMagDataSubset R R' A₁ q₁ A₂ q₂ →
    CurlEqDistr A₁ A₂ ∧ q₁ =ᵐ[volume] q₂ :=
  krupchykUhlmannUniqueness3D
