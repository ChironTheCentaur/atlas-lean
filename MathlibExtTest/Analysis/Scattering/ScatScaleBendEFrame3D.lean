/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.NormalCutFlowKernel3D
import MathlibExt.Analysis.Scattering.ScatScaleBendEFrame3D

/-!
# Tests for Tier 3 Piece 3C (`PR #1814`): axiom guards and non-vacuity checks

Confirms in one consolidated traversal that the headline exports across all seven Piece 3C
modules (`PolarBoxRadius3D`, `NormalOpPsiCut3D`, `NormalCutFlowKernel3D`, `ScatBendCylDeriv3D`,
`ScatBendEFrame3D`, `ScatScaleBendDeriv3D`, and `ScatScaleBendEFrame3D`) depend only on the
standard Lean axioms `[propext, Classical.choice, Quot.sound]`, and verifies basic non-vacuity.
-/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Scattering.ScatScaleBendEFrame3D

open MathlibExt.Analysis.Scattering.PolarBoxRadius3D
open MathlibExt.Analysis.Scattering.NormalOpPsiCut3D
open MathlibExt.Analysis.Scattering.NormalCutFlowKernel3D
open MathlibExt.Analysis.Scattering.ScatBendCylDeriv3D
open MathlibExt.Analysis.Scattering.ScatBendEFrame3D
open MathlibExt.Analysis.Scattering.ScatScaleBendDeriv3D
open MathlibExt.Analysis.Scattering.ScatScaleBendEFrame3D

private theorem touch {P : Prop} (_ : P) : True := trivial

/-- Non-vacuity: `chi4` equals `1` at the origin for any positive radius. -/
example : chi4 1 0 = 1 :=
  chi4_eq_one one_pos fun _ => by simp

/-- Consolidated axiom guard covering the headline exports of all seven Piece 3C modules. -/
theorem all_exports_axiom_guard :
    True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True :=
  ⟨touch @Good.norm_polarBox_le,
    touch @normalKernelCoVAE_ntPsi_body,
    touch @launchOp_eq_global_kernel,
    touch @scatCutMatSym_eq_cyl_integral,
    touch @weak_deriv_mul_le,
    touch @fourier_scaleCutKernel,
    touch @norm_iteratedFDeriv_scaleCutSymCLM_le,
    touch @scaleBend_symbol_fourier_expansion,
    touch @varScaleCutOp_sub_cutNormalOp_boxH1_le⟩

/--
info: 'MathlibExtTest.Analysis.Scattering.ScatScaleBendEFrame3D.all_exports_axiom_guard'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms all_exports_axiom_guard

end MathlibExtTest.Analysis.Scattering.ScatScaleBendEFrame3D
