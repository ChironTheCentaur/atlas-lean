/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.EvolutionaryFolkTheorem
public import Domains.Biology.Ecology.EvolutionaryFolkTheoremLyapunovStable
public import WantedExt.Biology.Ecology.BoundaryESSStabilityWanted

/-!
# The folk theorem of evolutionary game dynamics (proved)

Re-exports `IsStrictNash`, `IsNash.replicatorField_eq_zero`, `IsStrictNash.asymptoticallyStable`,
and `isNash_of_tendsto`, now proved in `Domains.Biology.Ecology.EvolutionaryFolkTheorem`, alongside
`IsNash`, `IsLyapunovStable`, and `isNash_of_isLyapunovStable`.
-/
