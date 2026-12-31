/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CollarDecayDsF3D

/-! Axiom guards for `CollarDecayDsF3D`, and interface checks: the conclusion is 5d's
`CTInstanceDsF` itself, and the hypothesis is exactly `OuterPoincareDsF`. -/

namespace MathlibExtTest.Analysis.Scattering.CollarDecayDsF3D

open MathlibExt.Analysis.Scattering.LocalInjectivity3D
open MathlibExt.Analysis.Scattering.CollarDecayDsF3D

/--
info: 'MathlibExt.Analysis.Scattering.CollarDecayDsF3D.ctInstanceDsF_of_outerPoincare' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ctInstanceDsF_of_outerPoincare

/--
info: 'MathlibExt.Analysis.Scattering.CollarDecayDsF3D.lintegral_cut_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_cut_eq

/--
info: 'MathlibExt.Analysis.Scattering.CollarDecayDsF3D.slab_absorb' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms slab_absorb

/-- The conclusion is 5d's named hypothesis, unchanged. -/
example (K : ChartClass) (h : OuterPoincareDsF K) : CTInstanceDsF K :=
  ctInstanceDsF_of_outerPoincare h

/-- The IMS identity at one point, at concrete numbers: `χ = 1/2`, `p = 0`. -/
example (β : MathlibExt.Analysis.Scattering.ScatTensorDefs3D.Sym6) :
    ‖((1 / 2 : ℝ) : ℂ) • (0 : MathlibExt.Analysis.Scattering.ScatTensorDefs3D.Sym6) + β‖ ^ 2 =
      ‖β‖ ^ 2 := by
  have := norm_cut_sq (1 / 2) 0 β
  simp

end MathlibExtTest.Analysis.Scattering.CollarDecayDsF3D
