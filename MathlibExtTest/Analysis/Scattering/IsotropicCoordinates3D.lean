/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicCoordinates3D

/-!
# Axiom Verification for `IsotropicCoordinates3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCoordinates3D.isWeakGrad_ext_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCoordinates3D.isWeakGrad_ext_real

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCoordinates3D.exists_small_rep_of_hat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCoordinates3D.exists_small_rep_of_hat

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCoordinates3D.contDiff_logGrad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCoordinates3D.contDiff_logGrad

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCoordinates3D.weak_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCoordinates3D.weak_shift

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCoordinates3D.weak_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCoordinates3D.weak_complex

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCoordinates3D.nice_of_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCoordinates3D.nice_of_small

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCoordinates3D.sum_integral_ext0_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCoordinates3D.sum_integral_ext0_le

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCoordinates3D.mulGrad_emb_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCoordinates3D.mulGrad_emb_le

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCoordinates3D.flux_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCoordinates3D.flux_identity

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCoordinates3D.corrector_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCoordinates3D.corrector_equation

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCoordinates3D.exists_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCoordinates3D.exists_coefficients

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicCoordinates3D.exists_small_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicCoordinates3D.exists_small_coord
