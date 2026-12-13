/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.KeyTheorems.PHCollapse

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse

example :
    MetaMathlibExt.ComplexityTheory.P = MetaMathlibExt.ComplexityTheory.NP →
      PH = MetaMathlibExt.ComplexityTheory.P :=
  ph_collapses

example (h : MetaMathlibExt.ComplexityTheory.P = MetaMathlibExt.ComplexityTheory.NP)
    (k : ℕ) (L : DecisionProblem) (hL : L ∈ SigmaK k) :
    L ∈ MetaMathlibExt.ComplexityTheory.P := by
  have hPH : L ∈ PH := Set.mem_iUnion.mpr ⟨k, hL⟩
  rwa [ph_collapses h] at hPH

example (h : MetaMathlibExt.ComplexityTheory.P = MetaMathlibExt.ComplexityTheory.NP)
    (L : DecisionProblem) (hL : L ∈ MetaMathlibExt.ComplexityTheory.P) :
    L ∈ PH := by
  rwa [ph_collapses h]
