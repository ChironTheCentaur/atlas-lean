/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D

/-!
# Axiom Verification for `IsotropicBoundaryData3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D.integrable_flux0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D.integrable_flux0

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D.bilin_emb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D.bilin_emb

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D.harmonic_of_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D.harmonic_of_weak

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D.exists_real_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D.exists_real_solution

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D.gradVec_reC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D.gradVec_reC

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D.gradVec_imC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D.gradVec_imC

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D.sum_isoMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D.sum_isoMat

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D.integrable_background' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D.integrable_background

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D.isRealSol_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D.isRealSol_parts

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D.isWeakGrad_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D.isWeakGrad_ext

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D.hasCorrectors_of_equal_dtn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicBoundaryData3D.hasCorrectors_of_equal_dtn
