/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BoxDataTransport3D

/-!
# Tests for `BoxDataTransport3D` (the transported box data of 5d's `StarSolBound`, 4f)
-/

namespace MathlibExtTest.Analysis.Scattering.BoxDataTransport3D

open MathlibExt.Analysis.Scattering.BoxDataTransport3D
open MathlibExt.Analysis.Scattering.LocalInjectivity3D (ChartClass ChartAt BoxData)

/-- The box divergence of the transported box data is `Dop_j ∘ T_j` (the agreed form). -/
example {K : ChartClass} {c : ChartAt K} {F : ℝ} (Y : BoxFamily c F) (u : c.ch.L2F K.r)
    (j : Y.ι) :
    Y.toBoxData.div u j = (Y.B j).Dop Y.hF (Y.a₁ j) (Y.a₂ j) (Y.b j) (tr c.ch K.r (Y.X j).B u) :=
  rfl

/-- `compat` of the transported box data is the duality theorem. -/
example {K : ChartClass} {c : ChartAt K} {F : ℝ} (Y : BoxFamily c F) (u : c.ch.L2F K.r)
    (h : c.ch.L2F1 K.r) (hd : MathlibExt.Analysis.Scattering.LocalInjectivity3D.divF c F u =
      MathlibExt.Analysis.Scattering.LocalInjectivity3D.embOne c h) :
    Y.toBoxData.div u = Y.toBoxData.one h :=
  Y.toBoxData.compat u h hd

/--
info: 'MathlibExt.Analysis.Scattering.BoxDataTransport3D.eq_zero_of_inner_tst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eq_zero_of_inner_tst

/--
info: 'MathlibExt.Analysis.Scattering.BoxDataTransport3D.inner_emb_fourier_tst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_emb_fourier_tst

/--
info: 'MathlibExt.Analysis.Scattering.BoxDataTransport3D.tr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tr

/--
info: 'MathlibExt.Analysis.Scattering.BoxDataTransport3D.inner_oneMap_tst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_oneMap_tst

/--
info: 'MathlibExt.Analysis.Scattering.BoxDataTransport3D.isTestField_testOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isTestField_testOf

/--
info: 'MathlibExt.Analysis.Scattering.BoxDataTransport3D.inner_toHm1_tst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_toHm1_tst

/--
info: 'MathlibExt.Analysis.Scattering.BoxDataTransport3D.integral_errOp_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_errOp_pair

/--
info: 'MathlibExt.Analysis.Scattering.BoxDataTransport3D.inner_Dop_tst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_Dop_tst

/--
info: 'MathlibExt.Analysis.Scattering.BoxDataTransport3D.inner_Dop_tr_tst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_Dop_tr_tst

/--
info: 'MathlibExt.Analysis.Scattering.BoxDataTransport3D.DualBox.compat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DualBox.compat

/--
info: 'MathlibExt.Analysis.Scattering.BoxDataTransport3D.DualBox.toBoxData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DualBox.toBoxData

/--
info: 'MathlibExt.Analysis.Scattering.BoxDataTransport3D.BoxFamily.toDualBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BoxFamily.toDualBox

/--
info: 'MathlibExt.Analysis.Scattering.BoxDataTransport3D.BoxFamily.toBoxData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BoxFamily.toBoxData

/--
info: 'MathlibExt.Analysis.Scattering.BoxDataTransport3D.BoxFamily.toBoxData_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BoxFamily.toBoxData_div

/--
info: 'MathlibExt.Analysis.Scattering.BoxDataTransport3D.errAdj_alpha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms errAdj_alpha

/--
info: 'MathlibExt.Analysis.Scattering.BoxDataTransport3D.chain_of_alpha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chain_of_alpha

/--
info: 'MathlibExt.Analysis.Scattering.BoxDataTransport3D.cFr_eq_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cFr_eq_model

/--
info: 'MathlibExt.Analysis.Scattering.BoxDataTransport3D.dFr_eq_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dFr_eq_model

end MathlibExtTest.Analysis.Scattering.BoxDataTransport3D
