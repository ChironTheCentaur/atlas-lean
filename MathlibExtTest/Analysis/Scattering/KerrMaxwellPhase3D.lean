/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.KerrMaxwellPhase3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.KerrMaxwellPhase3D`

Axiom guards for the 64-phase average (rung R3 of the Kerr-Maxwell line), and `rfl` twins of the
phases, the weights and the cubic kernel.
-/

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.phase_avg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phase_avg

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.phase_avg_IK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phase_avg_IK

example (m : Fin 4) : phI m = Complex.I ^ (m : ℕ) := rfl

example (θ : Fin 4 × Fin 4 × Fin 4) : wTh θ = star (phI θ.1) * phI θ.2.1 * star (phI θ.2.2) := rfl

example (v E0 : Fin 3 → ℂ) : cubK v E0 = (nsq v : ℂ) * ∑ i, v i * E0 i := rfl
