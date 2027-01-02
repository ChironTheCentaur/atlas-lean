/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.GraphLimitLocalZero3D

/-! Axiom guards for `GraphLimitLocalZero3D`. -/

namespace MathlibExtTest.Analysis.Scattering.GraphLimitLocalZero3D

open MathlibExt.Analysis.Scattering.GraphLimitLocalZero3D

/--
info: 'MathlibExt.Analysis.Scattering.GraphLimitLocalZero3D.ae_eq_zero_of_graph_limit' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ae_eq_zero_of_graph_limit

/--
info: 'MathlibExt.Analysis.Scattering.GraphLimitLocalZero3D.ae_eq_zero_of_graph_limit_vol' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ae_eq_zero_of_graph_limit_vol

/--
info: 'MathlibExt.Analysis.Scattering.GraphLimitLocalZero3D.tendsto_integral_inner' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_integral_inner

end MathlibExtTest.Analysis.Scattering.GraphLimitLocalZero3D
