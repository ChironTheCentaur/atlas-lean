/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PiecewiseConstChainRunge3D

open MathlibExt.Analysis.Scattering.PiecewiseConstChainRunge3D

/--
info: 'MathlibExt.Analysis.Scattering.PiecewiseConstChainRunge3D.ae_zext_zero_spread' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_zext_zero_spread

/--
info: 'MathlibExt.Analysis.Scattering.PiecewiseConstChainRunge3D.runge_orthogonality_chain_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms runge_orthogonality_chain_3D_H1

/--
info: 'MathlibExt.Analysis.Scattering.PiecewiseConstChainRunge3D.runge_density_chain_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms runge_density_chain_3D_H1

/--
info: 'MathlibExt.Analysis.Scattering.PiecewiseConstChainRunge3D.PcChainReach.chainReach' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms PcChainReach.chainReach

/--
info: 'MathlibExt.Analysis.Scattering.PiecewiseConstChainRunge3D.exists_pos_pcLinForm_of_inner_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_pos_pcLinForm_of_inner_chain

/--
info: 'MathlibExt.Analysis.Scattering.PiecewiseConstChainRunge3D.harrachDefiniteOn_of_chainShell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms harrachDefiniteOn_of_chainShell

/--
info: 'MathlibExt.Analysis.Scattering.PiecewiseConstChainRunge3D.coreHalves_reach' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coreHalves_reach

/--
info: 'MathlibExt.Analysis.Scattering.PiecewiseConstChainRunge3D.coreHalves_lipschitz_stability_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coreHalves_lipschitz_stability_3D_H1
