/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.RelativePositionBinaryWordsClosed

open MetaMathlibExt

/--
info: 'MetaMathlibExt.reflection_image_and_relativePosition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms reflection_image_and_relativePosition

/--
info: 'MetaMathlibExt.letter_frequency_tfae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms letter_frequency_tfae

/--
info: 'MetaMathlibExt.fibonacciWord_letterPosition_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms fibonacciWord_letterPosition_diff

/--
info: 'MetaMathlibExt.relativePosition_deletion_fibonacciWord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms relativePosition_deletion_fibonacciWord

/--
info: 'MetaMathlibExt.relativePosition_deletion_iterate_fibonacciWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms relativePosition_deletion_iterate_fibonacciWord

/--
info: 'MetaMathlibExt.iccanobiF_fixed_points' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms iccanobiF_fixed_points

/--
info: 'MetaMathlibExt.relativePosition_prepend_equilibrious_fibonacci' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms relativePosition_prepend_equilibrious_fibonacci

/--
info: 'MetaMathlibExt.relativePosition_self_coding_iff_thueMorse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms relativePosition_self_coding_iff_thueMorse

/--
info: 'MetaMathlibExt.relativePosition_isomorphic_iff_thueMorse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms relativePosition_isomorphic_iff_thueMorse

/--
info: 'MetaMathlibExt.relativePosition_self_coding_iff_clone_thueMorse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms relativePosition_self_coding_iff_clone_thueMorse

/--
info: 'MetaMathlibExt.isEquilibriousWord_iff_deletion_iterate_prepend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isEquilibriousWord_iff_deletion_iterate_prepend

/--
info: 'MetaMathlibExt.fibonacci_switch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms fibonacci_switch

/--
info: 'MetaMathlibExt.limsup_liminf_letterCount_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms limsup_liminf_letterCount_div

/--
info: 'MetaMathlibExt.periodic_iff_letterPosition_diff_periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms periodic_iff_letterPosition_diff_periodic

/--
info: 'MetaMathlibExt.letterPosition_diff_periodic_iff_deleteFirst_periodic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms letterPosition_diff_periodic_iff_deleteFirst_periodic

/--
info: 'MetaMathlibExt.pisa_letterPosition_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms pisa_letterPosition_identity

/--
info: 'MetaMathlibExt.linear_relativePosition_examples' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms linear_relativePosition_examples

/--
info: 'MetaMathlibExt.relativePosition_eventually_eq_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms relativePosition_eventually_eq_linear

/--
info: 'MetaMathlibExt.frequency_substitution_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms frequency_substitution_image

/--
info: 'MetaMathlibExt.letterPosition_diff_codings_iff_fibonacci' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms letterPosition_diff_codings_iff_fibonacci

/--
info: 'MetaMathlibExt.letterPosition_diff_codings_iff_fibonacci_reflect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms letterPosition_diff_codings_iff_fibonacci_reflect

/--
info: 'MetaMathlibExt.letterPosition_diff_isomorphic_iff_fibonacci' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms letterPosition_diff_isomorphic_iff_fibonacci

/--
info: 'MetaMathlibExt.frequency_of_tendsto_relativePosition_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms frequency_of_tendsto_relativePosition_div

/--
info: 'MetaMathlibExt.relativePosition_letterPosition_mean_values' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms relativePosition_letterPosition_mean_values

/--
info: 'MetaMathlibExt.primitive_fixed_point_mean_values' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms primitive_fixed_point_mean_values

/--
info: 'MetaMathlibExt.primitive_relativePosition_div_tendsto_one_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms primitive_relativePosition_div_tendsto_one_iff

/--
info: 'MetaMathlibExt.pisa_frequency_tfae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms pisa_frequency_tfae

/--
info: 'MetaMathlibExt.primitive_asymptotically_linear_classification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms primitive_asymptotically_linear_classification
