/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.QuadGradForward3DLink

/-!
# Tests for the forward problem (rung R1): axiom guards and the statement of Prop. F
-/

open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.exists_isSmallSol_of_rep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isSmallSol_of_rep

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.exists_fixedPoint_Phi_oddReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_fixedPoint_Phi_oddReal

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.ufun_solves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ufun_solves

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.sineCoeff_wfun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sineCoeff_wfun

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.xNormLe_wfun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms xNormLe_wfun

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.lap_wfun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lap_wfun

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.wfun_eq_zero_of_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wfun_eq_zero_of_boundary

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.tsum_norm_conv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tsum_norm_conv_le

/-- The conclusion of Prop. F is the frozen `IsSmallSol`. -/
example {aK : ℝ} (haK : 0 < aK) {P : QGCoeff} {v χ : R3 → ℝ} {d : FwdData}
    (hr : FourierRep aK P v χ d) (hd : d.IsReal) (hv : ContDiff ℝ 3 v)
    (hharm : ∀ x, lap v x = 0) {cχ m r₀ : ℝ} (hχ : ‖d.chi‖ ≤ cχ) (hV : ∀ n, ‖d.V n‖ ≤ m)
    (hsmall : 64 * LamOf d * cχ * m ≤ 1) (hr₀ : 32 * LamOf d * m ^ 2 ≤ r₀) :
    ∃ u, IsSmallSol P r₀ v u :=
  exists_isSmallSol_of_rep haK hr hd hv hharm hχ hV hsmall hr₀
