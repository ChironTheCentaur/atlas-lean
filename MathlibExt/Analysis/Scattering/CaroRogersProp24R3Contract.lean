/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CaroRogersFourierMultiplier3D

/-!
# The continuous-`ℝ³` Caro–Rogers Proposition 2.4 contract (AH78 interface)

Statement-only module fixing the exact form of the `ℝ³` adjoint a priori estimate that the
Caro–Rogers chain (Theorem 2, Lemmas 2.1/2.3, Proposition 2.4) proves and that the lattice
transfer to `HasCaroRogersAdjointAPrioriEst` (AH76, PR #983) consumes.

## Conventions

* Mathlib's Fourier transform `𝓕 u (ξ) = ∫ e^{-2πi⟨x,ξ⟩} u(x) dx`, so `∂ⱼ` has symbol `i kⱼ`,
  `k = 2πξ`.
* `ζ = Re ζ + i Im ζ ∈ ℂ³` with `|Re ζ| = |Im ζ| = s`, `Re ζ ⊥ Im ζ` (`IsCRZeta ζ s`).
* `L_ζ u = -Δu + 2 ζ·∇u` has symbol `p_ζ(k) = |k|² + 2i ζ·k`.
* The Bourgain-type weight is `X_ζ(ξ) = (|p_ζ(2πξ)|² + s²)^{1/2}`, comparable (absolute constants)
  to Caro–Rogers' `(||ξ|² - 2 Im ζ·ξ|² + |Re ζ·ξ|² + |ζ|²)^{1/2}` and to `|p_ζ| + s`; it is smooth,
  so `X_ζ^b` is a Fourier multiplier on `𝓢`. `‖u‖_{X^b_ζ} = ‖X_ζ(D)^b u‖_{L²}`.
* The first-order potential is given by a bounded continuous vector field `a` (for a conductivity,
  `a = ∇γ / (2γ)`, i.e. AH76's `b3GradLog`, `|aⱼ| ≤ K / (2 c_min)`), acting weakly:
  `⟨q u, v⟩ = ∫ |a|² u v̄ - ∫ a · ∇(u v̄)` (Caro–Rogers' `q` with `∇ log γ = 2a`).
* `X^{-1/2}` of `L_ζ u + q u` is expressed by duality (`q u` is a distribution, not a function):
  any `N` with `|⟨L_ζ u + q u, v⟩| ≤ N ‖v‖_{X^{1/2}}` for all `v ∈ 𝓢` bounds it.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract

open MeasureTheory Real SchwartzMap FourierTransform LineDeriv Laplacian ComplexConjugate
open scoped SchwartzMap

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `ζ ∈ ℂ³` is a Caro–Rogers CGO vector of size `s`: `|Re ζ| = |Im ζ| = s`, `Re ζ ⊥ Im ζ`. -/
def IsCRZeta (ζ : Fin 3 → ℂ) (s : ℝ) : Prop :=
  0 < s ∧ ∑ j, (ζ j).re ^ 2 = s ^ 2 ∧ ∑ j, (ζ j).im ^ 2 = s ^ 2 ∧ ∑ j, (ζ j).re * (ζ j).im = 0

/-- The coordinate unit vector `eⱼ`. -/
def ej (j : Fin 3) : R3 := EuclideanSpace.single j 1

/-- `L_ζ u = -Δu + 2 ζ·∇u`. -/
def crZetaOp (ζ : Fin 3 → ℂ) (u : 𝓢(R3, ℂ)) : 𝓢(R3, ℂ) :=
  -(Δ u) + ∑ j, (2 * ζ j) • ∂_{ej j} u

/-- The symbol `p_ζ(k) = |k|² + 2i ζ·k` of `L_ζ`, at `k = 2πξ`. -/
def crZetaSym (ζ : Fin 3 → ℂ) (ξ : R3) : ℂ :=
  ((‖(2 * π) • ξ‖ ^ 2 : ℝ) : ℂ) + 2 * Complex.I * ∑ j, ζ j * (((2 * π) * ξ j : ℝ) : ℂ)

/-- The weight `X_ζ(ξ) = (|p_ζ(2πξ)|² + s²)^{1/2}`. -/
def crXWeight (ζ : Fin 3 → ℂ) (s : ℝ) (ξ : R3) : ℝ :=
  Real.sqrt (Complex.normSq (crZetaSym ζ ξ) + s ^ 2)

/-- `‖u‖_{X^b_ζ} = ‖X_ζ(D)^b u‖_{L²}`. -/
def crX (ζ : Fin 3 → ℂ) (s b : ℝ) (u : 𝓢(R3, ℂ)) : ℝ :=
  ‖(fourierMultiplierCLM ℂ (fun ξ ↦ ((crXWeight ζ s ξ ^ b : ℝ) : ℂ)) u).toLp 2‖

/-- The weak first-order potential pairing
`⟨q u, v⟩ = ∫ |a|² u v̄ - Σⱼ ∫ aⱼ (∂ⱼu v̄ + u ∂ⱼv̄)`. -/
def crQForm (a : R3 → Fin 3 → ℝ) (u v : 𝓢(R3, ℂ)) : ℂ :=
  (∫ x, ((∑ j, a x j ^ 2 : ℝ) : ℂ) * u x * conj (v x)) -
    ∑ j, ∫ x, ((a x j : ℝ) : ℂ) * (∂_{ej j} u x * conj (v x) + u x * conj (∂_{ej j} v x))

/-- The `L²` pairing `⟨f, v⟩ = ∫ f v̄` (linear in `f`). -/
def crPair (f v : 𝓢(R3, ℂ)) : ℂ := ∫ x, f x * conj (v x)

/-- **The `ℝ³` Caro–Rogers Proposition 2.4 contract** with support radius `R`, potential bound `A`,
constant `C` and frequency threshold `S`: for every continuous vector field `a` with `|aⱼ| ≤ A`,
every CGO vector `ζ` of size `s ≥ S`, every `u ∈ 𝓢(ℝ³)` supported in `{‖x‖ ≤ R}` and every `N`
bounding `|⟨L_ζ u + q u, v⟩| ≤ N ‖v‖_{X^{1/2}_ζ}` for all `v ∈ 𝓢`,
`‖u‖_{X^{1/2}_ζ} ≤ C N`. -/
def HasCaroRogersR3Est (R A C S : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (a : R3 → Fin 3 → ℝ), Continuous a → (∀ x j, |a x j| ≤ A) →
    ∀ (ζ : Fin 3 → ℂ) (s : ℝ), S ≤ s → IsCRZeta ζ s →
    ∀ u : 𝓢(R3, ℂ), (∀ x : R3, R < ‖x‖ → u x = 0) →
    ∀ N : ℝ, (∀ v : 𝓢(R3, ℂ), ‖crPair (crZetaOp ζ u) v + crQForm a u v‖ ≤ N * crX ζ s (1 / 2) v) →
      crX ζ s (1 / 2) u ≤ C * N

/-- The target of the `ℝ³` chain (Caro–Rogers Proposition 2.4, `n = 3`): constants depending only
on `R` and `A`. Not proved in this module. -/
def CaroRogersR3Target : Prop :=
  ∀ R A : ℝ, 0 < R → 0 ≤ A → ∃ C S : ℝ, HasCaroRogersR3Est R A C S

end MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract
