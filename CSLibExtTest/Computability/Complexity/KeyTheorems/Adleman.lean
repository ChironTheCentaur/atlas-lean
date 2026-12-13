/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.KeyTheorems.Adleman
import CSLibExt.Computability.Complexity.RPSubsetBPP
import CSLibExt.Computability.Complexity.BoolClosure

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.Adleman
open MetaMathlibExt.Complexity.KeyTheorems.RPSubsetBPP

-- Exact statement of Adleman's theorem.
example : BPP ⊆ PPoly := adleman

-- Combining RP ⊆ BPP and Adleman gives RP ⊆ P/poly.
example : RP ⊆ PPoly := rp_subset_bpp.trans adleman

-- Every BPP language admits polynomial-length advice with a poly-time verifier.
example {L : DecisionProblem} (hL : L ∈ BPP) :
    ∃ p : Polynomial ℕ, ∃ advice : ℕ → List Bool,
      (∀ n, (advice n).length ≤ p.eval n) ∧
      ∃ R : List Bool × List Bool → Bool, IsPolyTime R ∧
      ∀ x, L x ↔ R (x, advice x.length) = true :=
  adleman hL
