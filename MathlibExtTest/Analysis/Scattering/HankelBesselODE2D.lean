/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.HankelBesselODE2D

/-!
# Bessel's equation for `H₀⁽¹⁾`: API checks

Verifies the headline theorems of `MathlibExt.Analysis.Scattering.HankelBesselODE2D` and confirms
they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.HankelBesselODE2D

/--
info: 'MathlibExt.Analysis.Scattering.HankelBesselODE2D.norm_lapE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelBesselODE2D.norm_lapE

/--
info: 'MathlibExt.Analysis.Scattering.HankelBesselODE2D.norm_lapW_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelBesselODE2D.norm_lapW_le

/--
info: 'MathlibExt.Analysis.Scattering.HankelBesselODE2D.integrableOn_lapBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelBesselODE2D.integrableOn_lapBound

/--
info: 'MathlibExt.Analysis.Scattering.HankelBesselODE2D.integrableOn_lapQ_integrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelBesselODE2D.integrableOn_lapQ_integrand

/--
info: 'MathlibExt.Analysis.Scattering.HankelBesselODE2D.hasDerivAt_lapQ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelBesselODE2D.hasDerivAt_lapQ

/--
info: 'MathlibExt.Analysis.Scattering.HankelBesselODE2D.hasDerivAt_lapH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelBesselODE2D.hasDerivAt_lapH

/--
info: 'MathlibExt.Analysis.Scattering.HankelBesselODE2D.tendsto_lapH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelBesselODE2D.tendsto_lapH

/--
info: 'MathlibExt.Analysis.Scattering.HankelBesselODE2D.lapQ_ode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelBesselODE2D.lapQ_ode

/--
info: 'MathlibExt.Analysis.Scattering.HankelBesselODE2D.hankelInt_eq_lapQ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelBesselODE2D.hankelInt_eq_lapQ

/--
info: 'MathlibExt.Analysis.Scattering.HankelBesselODE2D.hankel0_eq_lapQ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelBesselODE2D.hankel0_eq_lapQ

/--
info: 'MathlibExt.Analysis.Scattering.HankelBesselODE2D.hasDerivAt_hankel0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelBesselODE2D.hasDerivAt_hankel0

/--
info: 'MathlibExt.Analysis.Scattering.HankelBesselODE2D.hasDerivAt_hankel0Deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelBesselODE2D.hasDerivAt_hankel0Deriv

/--
info: 'MathlibExt.Analysis.Scattering.HankelBesselODE2D.hankel0_bessel_ode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelBesselODE2D.hankel0_bessel_ode

/--
info: 'MathlibExt.Analysis.Scattering.HankelBesselODE2D.green2D_radial_ode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelBesselODE2D.green2D_radial_ode

end MathlibExtTest.Analysis.Scattering.HankelBesselODE2D
