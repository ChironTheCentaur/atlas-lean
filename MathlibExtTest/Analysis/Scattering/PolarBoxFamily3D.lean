/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.PolarBoxFamily3D

namespace MathlibExtTest.Analysis.Scattering.PolarBoxFamily3D

open MathlibExt.Analysis.Scattering.PolarBoxFamily3D
open MathlibExt.Analysis.Scattering.LocalInjectivity3D (ChartClass ChartAt)

/-- Non-vacuity of `exists_family`: under the class's `D` ceiling its height hypothesis
`c.η ≤ famEta K` has room, since `famEta K > 0` is a class constant (F-free). -/
example (K : ChartClass)
    (hK : MathlibExt.Analysis.Scattering.BendPositivity3D.DCeiling K.toChartClass) :
    0 < famEta K := famEta_pos hK

/-- The family's box unit is the pinned class constant `famUnit λ_w l₂` (H2). -/
example (K : ChartClass) :
    famL K = MathlibExt.Analysis.Scattering.PolarBoxOne3D.famUnit K.lw K.l₂ := rfl

/-- The target: every chart below the threshold has a family with all the facts. -/
example (K : ChartClass) (c : ChartAt K) (hη : c.η ≤ famEta K) (F : ℝ) (hF : 1 ≤ F) (δ : ℝ)
    (hδ : 0 < δ) :
    ∃ P : MathlibExt.Analysis.Scattering.BoxChainPolar3D.PolarBoxFamily c F, FamilyFacts P δ :=
  exists_family c hη F hF δ hδ

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxFamily3D.exists_family' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_family

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxFamily3D.famEta_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms famEta_pos

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxFamily3D.chr_pt_class' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chr_pt_class

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxFamily3D.Ψ_refSet_subset_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ψ_refSet_subset_ball

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxFamily3D.famEta_facts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms famEta_facts

/-- Non-vacuity of the bend floor: `famM K > 0` under the `D` ceiling. -/
example (K : ChartClass)
    (hK : MathlibExt.Analysis.Scattering.BendPositivity3D.DCeiling K.toChartClass) :
    0 < famM K := famM_pos hK

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxFamily3D.exists_family_bend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_family_bend

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxFamily3D.bend_floor_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bend_floor_at

end MathlibExtTest.Analysis.Scattering.PolarBoxFamily3D
