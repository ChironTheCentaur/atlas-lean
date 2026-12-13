/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.OjaRule

/-!
# Tests for Oja's rule convergence and exponential stability
-/

open WantedExt.Biology.Neuroscience.OjaRuleWanted

/-- info: 'WantedExt.Biology.Neuroscience.OjaRuleWanted.tendsto_oja' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_oja

/--
info: 'WantedExt.Biology.Neuroscience.OjaRuleWanted.exponentially_stable_oja' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exponentially_stable_oja
