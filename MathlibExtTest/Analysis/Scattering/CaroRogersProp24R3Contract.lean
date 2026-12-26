/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract

open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract

/-- The CGO condition is satisfiable: `ζ = s (e₁ + i e₂)` has size `s`, so the contract
quantifies over a nonempty family of `ζ` for every `s > 0`. -/
example (s : ℝ) (hs : 0 < s) : IsCRZeta ![(s : ℂ), (s : ℂ) * Complex.I, 0] s := by
  refine ⟨hs, ?_, ?_, ?_⟩ <;> simp [Fin.sum_univ_three]

/-- The contract fixes `C ≥ 0`. -/
example (R A C S : ℝ) (h : HasCaroRogersR3Est R A C S) : 0 ≤ C := h.1
