/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Calculus.CompDifference

set_option autoImplicit false

open MathlibExt.Analysis.Calculus.CompDifference

/--
info: 'MathlibExt.Analysis.Calculus.CompDifference.compDiffBound_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms compDiffBound_zero

/--
info: 'MathlibExt.Analysis.Calculus.CompDifference.compDiffBound_succ' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms compDiffBound_succ

/--
info: 'MathlibExt.Analysis.Calculus.CompDifference.compDiffBound' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms compDiffBound

/--
info: 'MathlibExt.Analysis.Calculus.CompDifference.norm_iteratedFDeriv_succ_sub' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_iteratedFDeriv_succ_sub

/--
info: 'MathlibExt.Analysis.Calculus.CompDifference.norm_iteratedFDeriv_zero_sub' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_iteratedFDeriv_zero_sub

/--
info: 'MathlibExt.Analysis.Calculus.CompDifference.norm_iteratedFDeriv_slice_snd_sub_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_iteratedFDeriv_slice_snd_sub_le

/--
info: 'MathlibExt.Analysis.Calculus.CompDifference.norm_iteratedFDeriv_comp_fst_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_iteratedFDeriv_comp_fst_le

/--
info: 'MathlibExt.Analysis.Calculus.CompDifference.norm_iteratedFDeriv_comp_snd_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_iteratedFDeriv_comp_snd_le

/--
info: 'MathlibExt.Analysis.Calculus.CompDifference.contDiff_tlift' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_tlift

/--
info: 'MathlibExt.Analysis.Calculus.CompDifference.tlift_sub' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tlift_sub

/--
info: 'MathlibExt.Analysis.Calculus.CompDifference.norm_iteratedFDeriv_tlift_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_iteratedFDeriv_tlift_le
