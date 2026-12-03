/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.McCoyWuToeplitzLimit
public import PhyslibExt.CondensedMatter.IsingModel.Onsager.SymbolDet
public import PhyslibExt.CondensedMatter.IsingModel.Onsager.KWDetLimit

/-!

# The Montroll–Potts–Ward value of the McCoy–Wu square root

PARTIAL: definitions only (shared with P42-C2b). Proofs to follow.

-/

@[expose] public section

namespace StatMech.Onsager

open Finset Filter Topology Polynomial Complex

/-! ## A. The infinite-volume defect determinant -/

/-- The `4 × 4` Kac–Ward symbol `M(θ₁, θ₂)` of `1 - Λ` at `x = tanh β`, `z_j = e^{i θ_j}`. -/
noncomputable def mwSymbol (β θ₁ θ₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ons_KWsymbolMat (Real.tanh β) ons_turnRoot (Complex.exp (θ₁ * I)) (Complex.exp (θ₂ * I))

/-- The row symbol `H_{μν}(θ₁) = (2π)⁻¹ ∫₀^{2π} M(θ₁, θ₂)⁻¹_{μν} dθ₂`: its Fourier coefficients
are the entries of the infinite-volume resolvent `(1 - Λ)⁻¹` between darts on one row,
`R_∞((n, 0, μ), (0, 0, ν)) = (2π)⁻¹ ∫₀^{2π} e^{-i n θ₁} H_{μν}(θ₁) dθ₁`. -/
noncomputable def mwRowSymbol (β : ℝ) (μ ν : Fin 4) (θ₁ : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ θ₂ in (0 : ℝ)..2 * Real.pi, (mwSymbol β θ₁ θ₂)⁻¹ μ ν

/-- The direction of a defect dart: `0` (east) for `e = 0`, `2` (west) for `e = 1`. -/
def mwDefectDir (e : Fin 2) : Fin 4 := if e = 0 then 0 else 2

/-- The row site of a defect dart: `(k, 0)` starts at site `k` going east, `(k, 1)` starts at
site `k + 1` going west; both lie on the edge `{k, k + 1}` of the row path `γ_N`. -/
def mwDefectSite {N : ℕ} (i : Fin N × Fin 2) : ℤ := (i.1 : ℤ) + (i.2 : ℤ)

/-- The infinite-volume resolvent `R_∞ = (1 - Λ)⁻¹` restricted to the `2N` defect darts. -/
noncomputable def mwDefectResolvent (β : ℝ) (N : ℕ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ :=
  fun i j => circleFourierCoeff (mwRowSymbol β (mwDefectDir i.2) (mwDefectDir j.2))
    (mwDefectSite i - mwDefectSite j)

/-- The infinite-volume defect determinant `q(s) = det (s - (s - x) R_∞|_{defect})`, the expected
limit of `x^{2N} det ((1 - R Δ_s)|_{defect})` (`TorusSectorSquareLimit`). -/
noncomputable def mwDefectDet (β : ℝ) (N : ℕ) (s : ℝ) : ℂ :=
  ((s : ℂ) • (1 : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ) -
    ((s - Real.tanh β : ℝ) : ℂ) • mwDefectResolvent β N).det

end StatMech.Onsager
