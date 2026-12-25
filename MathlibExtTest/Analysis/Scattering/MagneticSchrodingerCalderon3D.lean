/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D

open MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D

/-- info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.exists_unique_weakMagSchrodLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_unique_weakMagSchrodLift

/-- info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.weakMagSchrod_alessandrini_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms weakMagSchrod_alessandrini_H1

/-- info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.weakMagSchrodDtN_gauge_invariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms weakMagSchrodDtN_gauge_invariance

/-- info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.corner_trace_magSchrod_solvable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms corner_trace_magSchrod_solvable

/-- info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.weakMagSchrodDtN_explicit_gauge_nonuniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms weakMagSchrodDtN_explicit_gauge_nonuniqueness_3D

/-- info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.weakMagSchrodDtN_first_order_expansion_at_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms weakMagSchrodDtN_first_order_expansion_at_zero

/-- info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.linearized_magSchrod_simultaneous_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms linearized_magSchrod_simultaneous_uniqueness_3D

/-- info: 'MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.linearized_magSchrod_simultaneous_log_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms linearized_magSchrod_simultaneous_log_stability_3D
