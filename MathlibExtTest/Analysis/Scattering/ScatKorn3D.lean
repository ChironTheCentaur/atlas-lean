/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ScatKorn3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ScatKorn3D`
-/

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D MathlibExt.Analysis.Scattering.ScatKorn3D

/-- The symbol bound at a real pair. -/
example : nsq ![1, 1, 0] * nsq ![0, 1, 1] / 2 ≤ frob (symProd ![1, 1, 0] ![0, 1, 1]) :=
  symbol_bound _ _

/-- Equality in the symbol bound for orthogonal `ζ, v`. -/
example : frob (symProd ![1, 0, 0] ![0, 1, 0]) = 1 / 2 := by
  rw [symbol_bound_sharp]; simp [nsq, Fin.sum_univ_three]

/-- The model chart meets the frame hypotheses with `ε = 0`, `Θ = 1`. -/
example (a₁ a₂ b : ℝ) (z : E3) (i : Fin 3) :
    ‖(modelChart a₁ a₂ b).frame z i - EuclideanSpace.single i 1‖ ≤ 0 :=
  (modelChart_frame_hyps a₁ a₂ b).2.2.1 z i

/--
info: 'MathlibExt.Analysis.Scattering.ScatKorn3D.scat_korn'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scat_korn

/--
info: 'MathlibExt.Analysis.Scattering.ScatKorn3D.frozen_korn'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frozen_korn

/--
info: 'MathlibExt.Analysis.Scattering.ScatKorn3D.traceSymb_no_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms traceSymb_no_bound

/--
info: 'MathlibExt.Analysis.Scattering.ScatKorn3D.scat_korn_rel'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scat_korn_rel
