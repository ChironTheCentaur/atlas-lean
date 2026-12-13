/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuChiralGauge

namespace MathlibExtTest.Analysis.InnerProductSpace.AlmostMathieuChiralGauge

open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.chiralGauge2D_intertwines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chiralGauge2D_intertwines

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.spectrum_magneticAMOCLM_eq_magneticChiralCLM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectrum_magneticAMOCLM_eq_magneticChiralCLM

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.union_spectrum_critical_eq_union_chiral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms union_spectrum_critical_eq_union_chiral

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.spectrum_critical_eq_union_chiral_of_irrational' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectrum_critical_eq_union_chiral_of_irrational

end MathlibExtTest.Analysis.InnerProductSpace.AlmostMathieuChiralGauge
