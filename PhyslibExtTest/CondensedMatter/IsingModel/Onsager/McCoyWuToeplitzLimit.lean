/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.McCoyWuToeplitzLimit
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Onsager.McCoyWuToeplitzLimit`

* Polynomial square roots: uniqueness and the limit theorem on a concrete sequence.
* The row path has `N` edges on the `5 × 5` torus.
* The sector polynomial squares to the determinant ratio, with no hypothesis.
* The two named `Prop`s hold at `N = 0` (non-vacuity) and give the McCoy–Wu identity.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Onsager.McCoyWuToeplitzLimit

open StatMech.Onsager StatMech.Ising Filter Topology Polynomial

instance : Fact (2 < 5) := ⟨by norm_num⟩

-- `X + 1` and `-(X + 1)` have the same square; normalising at `0` separates them.
example (p : ℂ[X]) (hsq : ∀ s : ℝ, p.eval (s : ℂ) ^ 2 = ((s : ℂ) + 1) ^ 2)
    (h0 : p.eval 0 = 1) : p = X + 1 :=
  mwt_poly_eq_of_sq_eval_eq (z₀ := 0) (by simpa using hsq) (by simpa using h0) (by simp [h0])

-- The limit theorem on `P_L = (1 + 1/(L+1)) X + 1`, normalised at `0`.
example : ∃ p : ℂ[X], p.natDegree ≤ 1 ∧ p.eval 0 = 1 ∧
    (∀ s : ℝ, p.eval (s : ℂ) ^ 2 = ((s : ℂ) + 1) ^ 2) ∧
      ∀ z : ℂ, Tendsto (fun L : ℕ => (C (1 + 1 / ((L : ℂ) + 1)) * X + 1).eval z) atTop
        (𝓝 (p.eval z)) := by
  have hlim : Tendsto (fun L : ℕ => (1 : ℂ) + 1 / ((L : ℂ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).const_add (1 : ℂ)
  refine mwt_tendsto_eval_of_sq_tendsto (N := 1) _ (fun L => ?_) one_ne_zero (fun L => by simp)
    (fun s => ((s : ℂ) + 1) ^ 2) (fun s => ?_)
  · compute_degree
  · simpa using ((hlim.mul_const (s : ℂ)).add_const 1).pow 2

-- The row path on the `5 × 5` torus has `N` edges for `N ≤ 5`.
example : (torusRowPath 5 4).card = 4 := card_torusRowPath 5 (by norm_num)

-- The sector polynomial squares to the twisted Kac–Ward determinant ratio, at any `β`, `s`.
example (β s : ℝ) (N : ℕ) (a b : Fin 2) :
    (torusSectorRatioPoly 5 β N a b).eval (s : ℂ) ^ 2 = torusSectorDetRatio β N a b s 5 :=
  sq_eval_torusSectorRatioPoly 5 β s N a b

-- Off `β_c` the torus Pfaffians at the uniform weight are nonzero.
example (β : ℝ) (hβ : 0 ≤ β) (hc : β ≠ ons_betaC) (a b : Fin 2) :
    ons_weightedSpinCharacterSum 5 (fun _ => (Real.tanh β : ℂ)) a b ≠ 0 :=
  torusSector_const_ne_zero 5 hβ hc a b

-- Non-vacuity at `N = 0`.
example (β : ℝ) (hβ : 0 ≤ β) (hc : β ≠ ons_betaC) :
    TorusSectorSquareLimit β 0 (fun _ => 1) ∧ McCoyWuSquareRootValue β 0 (fun _ => 1) :=
  ⟨torusSectorSquareLimit_zero hβ hc, mcCoyWuSquareRootValue_zero⟩

-- The McCoy–Wu identity and Yang's magnetization from the narrower `Prop`s.
example (β : ℝ) (hβ : 0 < β) (hc : β ≠ ons_betaC) (h1 : TorusRowThermodynamicLimit β)
    (h : ∀ N, ∃ q, TorusSectorSquareLimit β N q ∧ McCoyWuSquareRootValue β N q) :
    McCoyWuToeplitzIdentity β :=
  mcCoyWuToeplitzIdentity_of_sectorSquare hβ hc h1 h

example (β : ℝ) (hβ : ons_betaC < β) (h1 : TorusRowThermodynamicLimit β)
    (h : ∀ N, ∃ q, TorusSectorSquareLimit β N q ∧ McCoyWuSquareRootValue β N q) :
    magnetization 2 β = yangMagnetization β :=
  ising2D_magnetization_eq_yang_of_sectorSquare hβ h1 h

end PhyslibExtTest.CondensedMatter.IsingModel.Onsager.McCoyWuToeplitzLimit
