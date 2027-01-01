/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/

module

import MathlibExt.Analysis.Scattering.NonlinearGaugeField3D
import Mathlib

/-! Axiom guards for `NonlinearGaugeField3D` (the skeleton field `gauge`). -/

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearGaugeField3D.gauge_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NonlinearGaugeField3D.gauge_field

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearGaugeField3D.exists_layerDiffeo_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NonlinearGaugeField3D.exists_layerDiffeo_eq

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearGaugeField3D.lipschitzWith_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NonlinearGaugeField3D.lipschitzWith_cutoff

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearGaugeField3D.exists_deriv_smoothTransition_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NonlinearGaugeField3D.exists_deriv_smoothTransition_le

