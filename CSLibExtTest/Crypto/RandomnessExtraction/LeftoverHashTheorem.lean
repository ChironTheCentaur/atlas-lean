/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.RandomnessExtraction.LeftoverHashTheorem

/-!
# Tests for the leftover hash lemma
-/

open Cslib.Crypto.LeftoverHash

/--
info: 'Cslib.Crypto.LeftoverHash.leftoverHash' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms leftoverHash
