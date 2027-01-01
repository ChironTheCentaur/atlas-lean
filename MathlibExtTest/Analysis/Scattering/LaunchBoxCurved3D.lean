/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchBoxCurved3D
import MathlibExt.Analysis.Scattering.LaunchWeightConj3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchBoxCurved3D`

The last example feeds the curved box into `rel_weightConj`: the bend pair from `box_bend_cmp`,
the slope and radius pairs from `box_coord_cmps` (slope passed as both `λ` and `μ`, second review
W1), floor `m = 2`; every hypothesis is discharged.
-/

namespace MathlibExtTest.LaunchBoxCurved3D

open MathlibExt.Analysis.Scattering.LaunchBoxCurved3D
open MathlibExt.Analysis.Scattering.LaunchBoxFeed3D (box_coord_cmps box_bend_cmp)
open MathlibExt.Analysis.Scattering.LaunchWeightConj3D (rel_weightConj)

/-- info:
'MathlibExt.Analysis.Scattering.LaunchBoxCurved3D.curved_boxHyp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms curved_boxHyp

/-- info:
'MathlibExt.Analysis.Scattering.LaunchBoxCurved3D.bil_curv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bil_curv

/-- info:
'MathlibExt.Analysis.Scattering.LaunchBoxCurved3D.ownA₁_curv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ownA₁_curv

/-- info:
'MathlibExt.Analysis.Scattering.LaunchBoxCurved3D.ownB_curv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ownB_curv

/-- info:
'MathlibExt.Analysis.Scattering.LaunchBoxCurved3D.curved_instance'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms curved_instance

/-- The curved model at `k = 1`: `ψ(0, (0, 1, 0)) = (−1, 1, 0)`, i.e. `e₁ − e₀`. -/
example : curvPsi 1 (0, EuclideanSpace.single 1 1) =
    EuclideanSpace.single 1 1 - EuclideanSpace.single 0 1 := by
  rw [curvPsi_eq]
  simp [MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D.e0]

/-- **Non-vacuity of `rel_weightConj` at a curved box.** -/
example : True := by
  obtain ⟨hB, hΔ, hsmall, hA1, hA2, hBz, hbend, hη⟩ := curved_instance
  have hκ := box_bend_cmp hB hΔ hsmall
  obtain ⟨hl, hr, -⟩ := box_coord_cmps hB hΔ hsmall
  have := rel_weightConj (F := 1) (S := 1) (χ₀ := 1) (χ := fun _ => 1) (m := 2) (by norm_num)
    (by norm_num) continuous_const (fun _ _ => by norm_num) hκ hl hl hr (by norm_num)
    (by simp only [hA1, hA2, hBz, hbend]; norm_num)
    (by simp only [hA1, hA2, hBz]; exact hη)
  trivial

end MathlibExtTest.LaunchBoxCurved3D
