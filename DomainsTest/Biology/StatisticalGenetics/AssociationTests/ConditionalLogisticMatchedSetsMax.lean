/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.AssociationTests.ConditionalLogisticMatchedSetsMax

/-!
# Tests for conditional MLE of 1:1 matched case-control sets
-/

open WantedExt.Biology.StatisticalGenetics.ConditionalLogisticMatchedSetsWanted

/--
info: 'WantedExt.Biology.StatisticalGenetics.ConditionalLogisticMatchedSetsWanted.pairedConditionalLogLik_max' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pairedConditionalLogLik_max
