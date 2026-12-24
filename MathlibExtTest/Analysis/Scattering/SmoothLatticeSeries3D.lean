/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SmoothLatticeSeries3D

/-!
# Axiom Verification for `SmoothLatticeSeries3D` (AH79B rung 6)
-/

/-- info: 'MathlibExt.Analysis.Scattering.SmoothLatticeSeries3D.wn_schwartz_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothLatticeSeries3D.wn_schwartz_ne_top

/-- info: 'MathlibExt.Analysis.Scattering.SmoothLatticeSeries3D.exists_cell_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothLatticeSeries3D.exists_cell_cutoff

/-- info: 'MathlibExt.Analysis.Scattering.SmoothLatticeSeries3D.exists_smooth_series' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothLatticeSeries3D.exists_smooth_series
