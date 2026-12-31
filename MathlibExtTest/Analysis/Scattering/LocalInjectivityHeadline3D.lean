/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LocalInjectivityHeadline3D

/-! Axiom guards and controls for `LocalInjectivityHeadline3D`. -/

namespace MathlibExtTest.Analysis.Scattering.LocalInjectivityHeadline3D

open MathlibExt.Analysis.Scattering.LocalInjectivity3D
open MathlibExt.Analysis.Scattering.LocalInjectivityStep4_3D
open MathlibExt.Analysis.Scattering.LocalInjectivityHeadline3D

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivityHeadline3D.step5_chart' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms step5_chart

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivityHeadline3D.localInjectivity_le' depends on
  axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms localInjectivity_le

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivityHeadline3D.local_injectivity' depends on
  axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms local_injectivity

/-- The headline is `LocalInjectivity` itself, from exactly the eight named hypotheses. -/
example (K : ChartClass) (Nt : NormalOps K) (Bx : BoxSystem K) :
    NormalKernelCoV K Nt → ClosedRangePot K → StarSolBound K Bx Nt → NormalUpperBound K Bx Nt →
      HZero K Bx → CTInstanceDsF K → LateralSectorCollar K → PsiCutoffFacts K →
      LocalInjectivity K Nt :=
  local_injectivity

/-- The profile is a `SlabProfile`, positive exactly below `1` and `1` exactly at `s ≤ 0`. -/
example : SlabProfile prof ∧ 0 < prof (1 / 2) ∧ prof 1 = 0 ∧ prof (1 / 2) < 1 ∧ prof 0 = 1 :=
  ⟨slabProfile_prof, prof_pos (by norm_num), slabProfile_prof.2.2.1 1 le_rfl,
    prof_lt_one (by norm_num), slabProfile_prof.2.1 0 le_rfl⟩

end MathlibExtTest.Analysis.Scattering.LocalInjectivityHeadline3D
