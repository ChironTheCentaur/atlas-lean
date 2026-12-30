/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.MetricDerivLipschitz3D

/-!
# Tests for `MetricDerivLipschitz3D`
-/

open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
open MathlibExt.Analysis.Scattering.MetricDerivLipschitz3D

public section

namespace MetricDerivLipschitz3DTest

/-- **Non-vacuous control**: the Euclidean metric `x ↦ ⟪·, ·⟫` is `C³`, so the lemma applies. -/
theorem euclid_derivLipschitz (r : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ DerivLipschitz (metricDeriv (fun _ : E3 => innerSL ℝ)) r K :=
  exists_derivLipschitz_metricDeriv_of_contDiff_three contDiff_const r

end MetricDerivLipschitz3DTest

/-- info: 'MathlibExt.Analysis.Scattering.MetricDerivLipschitz3D.exists_derivLipschitz_metricDeriv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_derivLipschitz_metricDeriv

/-- info: 'MathlibExt.Analysis.Scattering.MetricDerivLipschitz3D.exists_derivLipschitz_metricDeriv_of_contDiff_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_derivLipschitz_metricDeriv_of_contDiff_three

/-- info: 'MetricDerivLipschitz3DTest.euclid_derivLipschitz' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MetricDerivLipschitz3DTest.euclid_derivLipschitz

end
