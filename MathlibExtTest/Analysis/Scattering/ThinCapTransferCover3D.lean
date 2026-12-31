/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapTransferCover3D

/-!
# Tests for `ThinCapTransferCover3D`
-/

open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.ThinCapTransferCover3D

public section

namespace ThinCapTransferCover3DTest

/-- The headline has exactly the planned shape: `A5` and `A6` in, `A7` out. -/
theorem a7_shape : A5ChartStatement → A5GeodesicStatement → A6Statement → A7Statement := a7

/-- The first step is the planned statement. -/
theorem a7_measurable_shape : A7MeasurableStatement := a7_measurable

/-- **Control**: the pulled-back integrand of the zero function, valued in `E3` (a vector
integrand), is zero. -/
theorem capF_zero (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    (r ρ η : ℝ) (x₁ : EuclideanSpace ℝ (Fin 3)) :
    capF e r (fun _ => (0 : EuclideanSpace ℝ (Fin 3))) x₁ ρ η = 0 := by
  funext y
  simp [capF]

end ThinCapTransferCover3DTest

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapTransferCover3D.a7' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms a7

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapTransferCover3D.a7_measurable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms a7_measurable

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapTransferCover3D.chord_transfer_cases' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chord_transfer_cases

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapTransferCover3D.chord_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chord_transfer

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapTransferCover3D.exists_collar_extend' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_collar_extend

/-- info: 'ThinCapTransferCover3DTest.capF_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ThinCapTransferCover3DTest.capF_zero

end
