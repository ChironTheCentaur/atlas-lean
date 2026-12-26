/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearHelmholtzIncreasingStability3D

open MathlibExt.Analysis.Scattering.NonlinearHelmholtzIncreasingStability3D

/-- info: 'MathlibExt.Analysis.Scattering.NonlinearHelmholtzIncreasingStability3D.isHelmholtzSpectralGap_halfIntWavenumber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isHelmholtzSpectralGap_halfIntWavenumber

/-- info: 'MathlibExt.Analysis.Scattering.NonlinearHelmholtzIncreasingStability3D.exists_unique_helmPoly_fixedPoint_CB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_unique_helmPoly_fixedPoint_CB

/-- info: 'MathlibExt.Analysis.Scattering.NonlinearHelmholtzIncreasingStability3D.weakHelmPolySolH1_unique_of_weak_pde' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms weakHelmPolySolH1_unique_of_weak_pde

/-- info: 'MathlibExt.Analysis.Scattering.NonlinearHelmholtzIncreasingStability3D.exists_sphere_sum_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_sphere_sum_eq

/-- info: 'MathlibExt.Analysis.Scattering.NonlinearHelmholtzIncreasingStability3D.nonlinear_helmholtz_increasing_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonlinear_helmholtz_increasing_stability_3D

/-- info: 'MathlibExt.Analysis.Scattering.NonlinearHelmholtzIncreasingStability3D.nonlinear_helmholtz_simultaneous_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonlinear_helmholtz_simultaneous_uniqueness_3D

/-- info: 'MathlibExt.Analysis.Scattering.NonlinearHelmholtzIncreasingStability3D.concrete_nonlinear_helmholtz_kerr_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms concrete_nonlinear_helmholtz_kerr_witness_3D
