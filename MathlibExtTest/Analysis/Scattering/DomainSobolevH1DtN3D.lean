/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D

/-!
# Axiom Verification for `DomainSobolevH1DtN3D` (`AH94`)
-/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Scattering.DomainSobolevH1DtN3D

open MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D

/-- info: 'MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.h10Dom_poincare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms h10Dom_poincare

/-- info: 'MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.IsDomCoerciveForm.wellPosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms IsDomCoerciveForm.wellPosed

/-- info: 'MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.exists_unique_weakDirichletLiftDom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_unique_weakDirichletLiftDom

/-- info: 'MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.weakDirichletLiftDom_congr_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms weakDirichletLiftDom_congr_trace

/-- info: 'MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.weakDtNPairingDom_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms weakDtNPairingDom_symm

/-- info: 'MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.weakDtNPairingDom_congr_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms weakDtNPairingDom_congr_trace

/-- info: 'MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.weakDtNPairingDom_eq_zero_of_mem_H10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms weakDtNPairingDom_eq_zero_of_mem_H10

/-- info: 'MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.weakDtNPairingDom_alessandrini' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms weakDtNPairingDom_alessandrini

/-- info: 'MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.alessandrini_solutions_of_hasEqualWeakH1DtNDom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms alessandrini_solutions_of_hasEqualWeakH1DtNDom

/-- info: 'MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.isDomCoerciveForm_aniso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isDomCoerciveForm_aniso

/-- info: 'MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.isDomCoerciveForm_schrod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isDomCoerciveForm_schrod

/-- info: 'MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.SchrodCoerciveDom.wellPosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SchrodCoerciveDom.wellPosed

/-- info: 'MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.notchedCube_dirichlet_solvable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms notchedCube_dirichlet_solvable

/-- info: 'MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.zeroExtH10_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms zeroExtH10_coeFn

/-- info: 'MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.norm_zeroExtH10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_zeroExtH10

/-- info: 'MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.zeroExtH10_embH1Dom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms zeroExtH10_embH1Dom

/-- info: 'MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.h1AnisoBilin_zeroExtH10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms h1AnisoBilin_zeroExtH10

/-- info: 'MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H10Dom_le_H10DomOff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms H10Dom_le_H10DomOff

end MathlibExtTest.Analysis.Scattering.DomainSobolevH1DtN3D
