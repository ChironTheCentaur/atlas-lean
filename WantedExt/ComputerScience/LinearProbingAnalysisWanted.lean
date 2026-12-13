/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.LinearProbingSuccessfulSearchCost
public import CSLibExt.ComputerScience.LinearProbingAnalysisTendstoInsertionCost
public import CSLibExt.ComputerScience.LinearProbingAnalysisTendstoSuccessfulSearchCost

/-!
# Analysis of hashing with linear probing (proved)

Re-exports `tendsto_insertionCost` and `tendsto_successfulSearchCost`, now proved in
`CSLibExt.ComputerScience.LinearProbingAnalysisTendstoInsertionCost` and
`CSLibExt.ComputerScience.LinearProbingAnalysisTendstoSuccessfulSearchCost`.
-/
