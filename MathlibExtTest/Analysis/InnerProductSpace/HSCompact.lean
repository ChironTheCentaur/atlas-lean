/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.InnerProductSpace.HSCompact

open MathlibExt.Analysis.InnerProductSpace.HSCompact

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HSCompact.sum_le_of_besselBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_le_of_besselBound

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HSCompact.norm_sub_partial_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_partial_le

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HSCompact.isCompactOperator_truncHS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCompactOperator_truncHS

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HSCompact.isCompactOperator_of_besselBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCompactOperator_of_besselBound

