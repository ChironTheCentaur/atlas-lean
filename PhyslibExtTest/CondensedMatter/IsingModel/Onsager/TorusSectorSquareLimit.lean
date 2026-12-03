/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.TorusSectorSquareLimit
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Onsager.TorusSectorSquareLimit`

* The defect darts of `γ_N` are indexed by `Fin N × Fin 2` on the `5 × 5` torus.
* The sector determinant ratio is a `2N × 2N` defect determinant.
* Character orthogonality and the block-circulant inverse.
* The headline: `TorusSectorSquareLimit β N q_N` for every `0 < β ≠ β_c`, at the critical-free
  points `β = β_c / 2` and `β = 2 β_c`, and the reduced McCoy–Wu identity.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Onsager.TorusSectorSquareLimit

open StatMech.Onsager StatMech.Ising Filter Topology

instance : Fact (2 < 5) := ⟨by norm_num⟩

-- The east dart at `(1, 0)` and the west dart at `(2, 0)` both lie on `γ_3`.
example : tssDefectDart 5 ((1, 0) : Fin 3 × Fin 2) = (((1 : ZMod 5), 0), 0) := by
  simp [tssDefectDart, tssDefectPos, tssDefectDir]

example : tssDefectDart 5 ((1, 1) : Fin 3 × Fin 2) = (((2 : ZMod 5), 0), 2) := by
  simp [tssDefectDart, tssDefectPos, tssDefectDir]

-- `γ_3` on the `5 × 5` torus has exactly six defect darts.
example : Fintype.card {d : ons_Dart 5 // torusDefectDart 5 3 d} = 6 := by
  rw [← Fintype.card_congr (tssDefectEquiv 5 (N := 3) (by norm_num))]
  simp

-- The sector determinant ratio is the defect determinant `det (s - (s - x) R|_{defect})`.
example (β s : ℝ) (hβ : 0 < β) (hc : β ≠ ons_betaC) (a b : Fin 2) :
    torusSectorDetRatio β 2 a b s 5 =
      ((s : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
        ((s - Real.tanh β : ℝ) : ℂ) • Matrix.of (fun i j =>
          (1 - torusKW 5 (fun _ => (Real.tanh β : ℂ)) a b)⁻¹
            (tssDefectDart 5 i) (tssDefectDart 5 j))).det :=
  tss_detRatio_eq 5 β s hβ hc 2 (by norm_num) a b

-- Character orthogonality on `ℤ_5²`.
example : (∑ j : ZMod 5 × ZMod 5, ons_spaceRoot 5 ^ tssChiExp 5 j ((1 : ZMod 5), 0)) = 0 := by
  rw [tss_sum_chi (ons_spaceRoot_primitive 5 (by norm_num))]
  simp [show ((1 : ZMod 5), (0 : ZMod 5)) ≠ 0 by decide]

example : (∑ j : ZMod 5 × ZMod 5, ons_spaceRoot 5 ^ tssChiExp 5 j 0) = 25 := by
  rw [tss_sum_chi (ons_spaceRoot_primitive 5 (by norm_num))]
  norm_num

-- The symbol determinant is the Onsager dispersion.
example (β θ₁ θ₂ : ℝ) : (tssSymbol β θ₁ θ₂).det = (ons_symbolDispersion β θ₁ θ₂ : ℂ) :=
  tss_det_symbol β θ₁ θ₂

-- At `s = x` the limit is `x^{2N}`: the defect identity is consistent with `P(x) = x^N`.
example (β : ℝ) (N : ℕ) :
    tssSquareLimitValue β N (Real.tanh β) = (Real.tanh β : ℂ) ^ (2 * N) := by
  simp [tssSquareLimitValue, mul_comm]

-- The headline at `β = β_c / 2` (high temperature) and `β = 2 β_c` (low temperature).
example (N : ℕ) :
    TorusSectorSquareLimit (ons_betaC / 2) N (tssSquareLimitValue (ons_betaC / 2) N) :=
  torusSectorSquareLimit_tss (by linarith [ons_betaC_pos]) (by linarith [ons_betaC_pos]) N

example (N : ℕ) :
    TorusSectorSquareLimit (2 * ons_betaC) N (tssSquareLimitValue (2 * ons_betaC) N) :=
  torusSectorSquareLimit_tss (by linarith [ons_betaC_pos]) (by linarith [ons_betaC_pos]) N

-- The McCoy–Wu identity now needs only C2d and C2c.
example (β : ℝ) (hβ : ons_betaC < β) (h1 : TorusRowThermodynamicLimit β)
    (h2 : ∀ N, McCoyWuSquareRootValue β N (tssSquareLimitValue β N)) :
    StatMech.Ising.magnetization 2 β = yangMagnetization β :=
  ising2D_magnetization_eq_yang_of_tss hβ h1 h2

-- The `N = 0` limit agrees with PR #74's non-vacuity witness `q ≡ 1`.
example (β s : ℝ) : tssSquareLimitValue β 0 s = 1 := by
  simp [tssSquareLimitValue]

end PhyslibExtTest.CondensedMatter.IsingModel.Onsager.TorusSectorSquareLimit
