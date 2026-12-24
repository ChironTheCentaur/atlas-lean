/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DomainFredholm3D

/-!
# Axiom Verification for `DomainFredholm3D` (`AH94-WP`)
-/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Scattering.DomainFredholm3D

open MathlibExt.Analysis.Scattering.DomainFredholm3D

/-- info: 'MathlibExt.Analysis.Scattering.DomainFredholm3D.existsUnique_iff_injective_of_compact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms existsUnique_iff_injective_of_compact

/-- info: 'MathlibExt.Analysis.Scattering.DomainFredholm3D.isDomWellPosedForm_iff_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isDomWellPosedForm_iff_injective

/-- info: 'MathlibExt.Analysis.Scattering.DomainFredholm3D.schrodFormDom_garding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms schrodFormDom_garding

/-- info: 'MathlibExt.Analysis.Scattering.DomainFredholm3D.schrodWellPosedDom_iff_noDirichletEigenvalueZero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms schrodWellPosedDom_iff_noDirichletEigenvalueZero

/-- info: 'MathlibExt.Analysis.Scattering.DomainFredholm3D.SchrodNoDirichletEigenvalueZero.wellPosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SchrodNoDirichletEigenvalueZero.wellPosed

/-- info: 'MathlibExt.Analysis.Scattering.DomainFredholm3D.SchrodCoerciveDom.noDirichletEigenvalueZero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SchrodCoerciveDom.noDirichletEigenvalueZero

/-- info: 'MathlibExt.Analysis.Scattering.DomainFredholm3D.schrodWellPosedDom_of_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms schrodWellPosedDom_of_injective

/-- info: 'MathlibExt.Analysis.Scattering.DomainFredholm3D.schrodWellPosedDom_iff_noDirichletEigenvalueZero'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms schrodWellPosedDom_iff_noDirichletEigenvalueZero'

end MathlibExtTest.Analysis.Scattering.DomainFredholm3D
