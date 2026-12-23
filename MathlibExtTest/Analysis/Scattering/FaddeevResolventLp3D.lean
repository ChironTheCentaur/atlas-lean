/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FaddeevResolventLp3D

open MeasureTheory
open scoped ENNReal NNReal Convolution
open MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D
open MathlibExt.Analysis.Scattering.FaddeevKernelFundamental3D
open MathlibExt.Analysis.Scattering.FaddeevResolventLp3D

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevResolventLp3D.eLpNorm_six_le_liminf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_six_le_liminf

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevResolventLp3D.exists_sq_approx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_sq_approx

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevResolventLp3D.lintegral_newton_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_newton_eq

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevResolventLp3D.eLpNorm_newtonMajorant_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_newtonMajorant_le

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevResolventLp3D.faddeevKernel_le_newton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faddeevKernel_le_newton

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevResolventLp3D.eLpNorm_faddeevConv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_faddeevConv_le

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevResolventLp3D.ae_convolutionExistsAt_faddeev' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_convolutionExistsAt_faddeev

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevResolventLp3D.norm_faddeevResolventLin_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_faddeevResolventLin_le

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevResolventLp3D.faddeevResolventOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faddeevResolventOp

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevResolventLp3D.norm_faddeevResolventOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_faddeevResolventOp_le

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevResolventLp3D.existsUnique_cgo_faddeev' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existsUnique_cgo_faddeev

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevResolventLp3D.faddeevResolventOp_solves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faddeevResolventOp_solves

/-- S4: the Newton bound on all of `L^{6/5}`. -/
example {E : Type*} [NormedAddCommGroup E] {f : R3 → E} (hf : MemLp f (6 / 5) volume) :
    eLpNorm (fun x => ∫⁻ t, ENNReal.ofReal (newtonKernel3D t) * ‖f (x - t)‖ₑ) 6 volume ≤
      ((gnsConst ^ 2 : ℝ≥0) : ℝ≥0∞) * eLpNorm f (6 / 5) volume :=
  eLpNorm_newtonMajorant_le hf

/-- Rung 4: the uniform operator bound. -/
example {τ : ℝ} (hτ : 0 ≤ τ) : ‖faddeevResolventOp hτ‖ ≤ 32 * (gnsConst : ℝ) ^ 2 :=
  norm_faddeevResolventOp_le hτ

/-- Rung 4: the operator is the convolution with the explicit kernel. -/
example {τ : ℝ} (hτ : 0 ≤ τ) (u : L65) :
    faddeevResolventOp hτ u =ᵐ[volume]
      faddeevKernel3D τ ⋆[ContinuousLinearMap.lsmul ℝ ℂ, volume] u :=
  faddeevResolventOp_ae hτ u

/-- Rungs 1 + 4: CGO solutions with the Faddeev resolvent, uniformly in `τ ≥ 0`. -/
example {τ : ℝ} (hτ : 0 ≤ τ) (q : L32) (hq : 32 * (gnsConst : ℝ) ^ 2 * ‖q‖ < 1) (f : L6) :
    ∃! u : L6, u = f + faddeevResolventOp hτ (mulPot q u) ∧
      ‖u‖ ≤ ‖f‖ / (1 - 32 * (gnsConst : ℝ) ^ 2 * ‖q‖) :=
  existsUnique_cgo_faddeev hτ q hq f
