/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.KeyTheorems.SipserGacs

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.SipserGacs

example : BPP ⊆ SigmaK 2 ∧ BPP ⊆ PiK 2 :=
  sipser_gacs_lautemann

example (L : DecisionProblem) (hL : L ∈ BPP) : L ∈ SigmaK 2 :=
  sipser_gacs_lautemann.1 hL

example (L : DecisionProblem) (hL : L ∈ BPP) : L ∈ PiK 2 :=
  sipser_gacs_lautemann.2 hL

example (L : DecisionProblem) (hL : L ∈ BPP) : L ∈ PH :=
  Set.mem_iUnion.mpr ⟨2, sipser_gacs_lautemann.1 hL⟩
