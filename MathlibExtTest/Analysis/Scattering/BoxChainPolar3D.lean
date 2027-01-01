/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BoxChainPolar3D

/-!
# Tests for `BoxChainPolar3D` (tensor rigidity 4f, `BoxFamily.chain` for polar boxes)
-/

namespace MathlibExtTest.Analysis.Scattering.BoxChainPolar3D

open MathlibExt.Analysis.Scattering.BoxChainPolar3D

/-- At a degenerate box (`t = L = q = 0`) only the connection part of the cut size is left. -/
example (p X0 X1 : ℝ) :
    cutA p 0 0 0 X0 X1 =
      √2 * MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.gammaδ p 0 0 X0 X1 := by
  simp [cutA]

/--
info: 'MathlibExt.Analysis.Scattering.BoxChainPolar3D.polarAff_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polarAff_map

/--
info: 'MathlibExt.Analysis.Scattering.BoxChainPolar3D.sT_eq_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sT_eq_rpow

/--
info: 'MathlibExt.Analysis.Scattering.BoxChainPolar3D.s_eq_of_place' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms s_eq_of_place

/--
info: 'MathlibExt.Analysis.Scattering.BoxChainPolar3D.polarChartBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polarChartBox

/--
info: 'MathlibExt.Analysis.Scattering.BoxChainPolar3D.polarCut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polarCut

/--
info: 'MathlibExt.Analysis.Scattering.BoxChainPolar3D.polar_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polar_chain

/--
info: 'MathlibExt.Analysis.Scattering.BoxChainPolar3D.mulCut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mulCut

/--
info: 'MathlibExt.Analysis.Scattering.BoxChainPolar3D.PolarBoxFamily.toBoxFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PolarBoxFamily.toBoxFamily

/--
info: 'MathlibExt.Analysis.Scattering.BoxChainPolar3D.PolarBoxFamily.cut_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PolarBoxFamily.cut_ae

/--
info: 'MathlibExt.Analysis.Scattering.BoxChainPolar3D.PolarBoxFamily.h1_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PolarBoxFamily.h1_eq

/--
info: 'MathlibExt.Analysis.Scattering.BoxChainPolar3D.PolarBoxFamily.box_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PolarBoxFamily.box_map

end MathlibExtTest.Analysis.Scattering.BoxChainPolar3D
