/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LeonardoPTilingsClosed

open MetaMathlibExt

/--
info: 'MetaMathlibExt.leonardoPK_self_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms leonardoPK_self_homogeneous

/--
info: 'MetaMathlibExt.leonardoPK_eq_incomplete_add_hyper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms leonardoPK_eq_incomplete_add_hyper

/--
info: 'MetaMathlibExt.card_lucasLeonardoBracelets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms card_lucasLeonardoBracelets

/--
info: 'MetaMathlibExt.incompleteLucasLeonardoP_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms incompleteLucasLeonardoP_succ

/--
info: 'MetaMathlibExt.sum_choose_mul_incompleteLucasLeonardoP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sum_choose_mul_incompleteLucasLeonardoP

/--
info: 'MetaMathlibExt.hyperLucasLeonardoP_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hyperLucasLeonardoP_eq
