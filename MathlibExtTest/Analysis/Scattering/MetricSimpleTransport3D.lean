/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricSimpleTransport3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.MetricSimpleTransport3D

/--
info: 'MathlibExt.Analysis.Scattering.MetricSimpleTransport3D.liftL_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms liftL_apply

/--
info: 'MathlibExt.Analysis.Scattering.MetricSimpleTransport3D.injective_liftL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms injective_liftL

/--
info: 'MathlibExt.Analysis.Scattering.MetricSimpleTransport3D.surjective_liftL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms surjective_liftL

/--
info: 'MathlibExt.Analysis.Scattering.MetricSimpleTransport3D.map_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms map_exp

/--
info: 'MathlibExt.Analysis.Scattering.MetricSimpleTransport3D.nonTrapping_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nonTrapping_transport

/--
info: 'MathlibExt.Analysis.Scattering.MetricSimpleTransport3D.map_exp_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms map_exp_smul

/--
info: 'MathlibExt.Analysis.Scattering.MetricSimpleTransport3D.polarConvex_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polarConvex_transport

/--
info: 'MathlibExt.Analysis.Scattering.MetricSimpleTransport3D.noConjugatePoints_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms noConjugatePoints_transport
