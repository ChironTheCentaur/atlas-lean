/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PolarCapScatChart3D

/-! Axiom guards for `PolarCapScatChart3D`. -/

open MathlibExt.Analysis.Scattering.PolarCapScatChart3D

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapScatChart3D.xc_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms xc_eq

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapScatChart3D.Φ_Ψ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Φ_Ψ

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapScatChart3D.Ψ_mem_lensCap_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ψ_mem_lensCap_iff

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapScatChart3D.capDepth_Ψ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capDepth_Ψ

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapScatChart3D.exists_basis_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_basis_frame

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapScatChart3D.bracket_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bracket_frame

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapScatChart3D.cov_sub_cov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cov_sub_cov

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapScatChart3D.dg_eq_sum_chr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dg_eq_sum_chr

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapScatChart3D.cov_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cov_frame

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapScatChart3D.Γp_sub_Γp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Γp_sub_Γp

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapScatChart3D.fderiv_Ψ_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_Ψ_injective

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapScatChart3D.pullMetric_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pullMetric_pos

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapScatChart3D.contDiff_Γp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_Γp

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapScatChart3D.polarCapChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polarCapChart

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapScatChart3D.polarCapChart_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polarCapChart_basis

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapScatChart3D.polarCapChart_cov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polarCapChart_cov

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapScatChart3D.polarCapChart_torsion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polarCapChart_torsion

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapScatChart3D.polarCapChart_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polarCapChart_bracket

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapScatChart3D.polarCapChart_metric_compat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polarCapChart_metric_compat

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapScatChart3D.witness_mem_region' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witness_mem_region
