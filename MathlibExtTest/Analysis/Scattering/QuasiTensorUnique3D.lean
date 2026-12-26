/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.QuasiTensorUnique3D

/-!
# Tests for uniqueness and Lemma G′ of the quasilinear tensor line (rung R2)

Axiom guards for the main results of `QuasiTensorUnique3D`, and the corollary in the frozen
statement's terms.
-/

open Real
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorForward3D

/--
info: 'MathlibExt.Analysis.Scattering.QuasiTensorForward3D.alg_fluxT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alg_fluxT

/--
info: 'MathlibExt.Analysis.Scattering.QuasiTensorForward3D.isSmallSolT_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isSmallSolT_unique

/--
info: 'MathlibExt.Analysis.Scattering.QuasiTensorForward3D.existsUnique_smallSolT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existsUnique_smallSolT

/--
info: 'MathlibExt.Analysis.Scattering.QuasiTensorForward3D.tDataClose_of_neumannClose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tDataClose_of_neumannClose

/--
info: 'MathlibExt.Analysis.Scattering.QuasiTensorForward3D.lemmaGT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lemmaGT

/-- The explicit threshold is independent of `N` and positive. -/
example (M : ℝ) : 0 < uniqRadT M := uniqRadT_pos M

/-- Below the threshold, δ-close Neumann maps (the frozen hypothesis) control every pair of small
solutions, for every `N`. -/
example {a M : ℝ} (ha : 0 < a) {N : ℕ} {P P' : TCoeff N} (hP : TClass a M N P)
    (hP' : TClass a M N P') {ρ₀ r₀ δ : ℝ} (hρ : ρ₀ ≤ uniqRadT M) (hr : r₀ ≤ uniqRadT M)
    (hN : TNeumannClose ρ₀ r₀ δ P P') : TDataClose ρ₀ r₀ δ P P' :=
  tDataClose_of_neumannClose ha hP hP' (small_of_le_uniqRadT hρ hr).1
    (small_of_le_uniqRadT hρ hr).2 hN
