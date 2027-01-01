/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LocalInjectivityWired3D

/-! Axiom guards for `LocalInjectivityWired3D`. -/

namespace MathlibExtTest.Analysis.Scattering.LocalInjectivityWired3D

open MathlibExt.Analysis.Scattering.LocalInjectivity3D
open MathlibExt.Analysis.Scattering.LocalInjectivityWired3D

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivityWired3D.psiCutoffFacts' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms psiCutoffFacts

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivityWired3D.localInjectivity_wired' depends on
  axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms localInjectivity_wired

/--
info: 'MathlibExt.Analysis.Scattering.LocalInjectivityWired3D.localInjectivity_five' depends on
  axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms localInjectivity_five

/-- Five named inputs remain, the end theorem's. -/
example (K : ChartClass) (Nt : NormalOps K) (Bx : BoxSystem K) :
    NormalKernelCoV K Nt → ClosedRangePot K → StarSolBound K Bx Nt → NormalUpperBound K Bx Nt →
      HZero K Bx → LocalInjectivity K Nt :=
  localInjectivity_five

/-- Six named inputs remain. -/
example (K : ChartClass) (Nt : NormalOps K) (Bx : BoxSystem K) :
    NormalKernelCoV K Nt → ClosedRangePot K → StarSolBound K Bx Nt → NormalUpperBound K Bx Nt →
      HZero K Bx → CTInstanceDsF K → LocalInjectivity K Nt :=
  localInjectivity_wired

end MathlibExtTest.Analysis.Scattering.LocalInjectivityWired3D
