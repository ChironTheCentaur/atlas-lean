/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.KeyTheorems.UNSATCoNPComplete

namespace MetaMathlibExt.Complexity.KeyTheorems.UNSATCoNPCompleteTest

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.UNSATCoNPComplete

example : unsatDec ∈ coNP ∧ ∀ L : DecisionProblem, L ∈ coNP →
    Cslib.CookLevin.PolyManyOneRed L unsatDec :=
  unsat_conp_complete

end MetaMathlibExt.Complexity.KeyTheorems.UNSATCoNPCompleteTest
