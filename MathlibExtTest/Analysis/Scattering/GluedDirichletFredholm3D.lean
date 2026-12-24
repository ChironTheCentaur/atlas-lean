/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GluedDirichletFredholm3D

/-!
# Axiom Verification for `GluedDirichletFredholm3D` (`AH94-WP`)
-/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Scattering.GluedDirichletFredholm3D

open MathlibExt.Analysis.Scattering.GluedDirichletFredholm3D

/-- info: 'MathlibExt.Analysis.Scattering.GluedDirichletFredholm3D.domFredholmReduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms domFredholmReduction

/-- info: 'MathlibExt.Analysis.Scattering.GluedDirichletFredholm3D.gluedSchrodWP_iff'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gluedSchrodWP_iff'

/-- info: 'MathlibExt.Analysis.Scattering.GluedDirichletFredholm3D.gluedCalderon_of_noZeroDirichletEigen'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gluedCalderon_of_noZeroDirichletEigen'

end MathlibExtTest.Analysis.Scattering.GluedDirichletFredholm3D
