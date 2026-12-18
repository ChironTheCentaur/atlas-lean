/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal

Ported to ATLAS from `D4Packing/Reduction/Checks.lean` of the package
`sphere-packing-dimension-4-lean` (doi:10.5281/zenodo.25255650, Apache-2.0), release `v1` of
the deposit (`Downloads.zip` sha256 `48ee4eb0…9580`). Modifications: the file is made a
`module` with its imports renamed to their ATLAS paths, `maxHeartbeats` options are removed and
long lines are wrapped; any other change is listed in the PR's `patches/`.
-/

module

public import Mathlib
public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.Defs

@[expose] public section

set_option autoImplicit false

/-!
# The checks of Section 3

Each check is a statement about certificate data, in the terms of the paper: the Bernstein bound in
the proof of Lemma 3.3 (`ContractBernsteinCheck`); the hypotheses of Lemma 3.4 for given data
(`RadialCapTests`) and the certificates of Proposition 3.5 (`NearCheck`); the one-point, pair and
triple tests of the proof of Proposition 3.7 (`MixedTests`) and its certificates for parts (a) and
(b) (`MixedACheck`, `MixedBCheck`); and the certificate of Proposition 3.8 (`ThirtyThreeCheck`).
`ContractBernsteinCheck` is proved in `D4Packing.Reduction.Bern`. The other four are hypotheses
that suitable data exist, which the certificates of Section 8 witness.

Points have norms `h ∈ [1, R]`, `a = h² − 1` and `d = k² − 1`; `g(h) = G(2h)`, and a point is inner
if `h ≤ r_w` and outer otherwise, as in Section 3.
-/

namespace D4Packing.Reduction

open Real Finset D4Packing.PackingBounds

/-! ## Lemma 3.3 -/

/-- The polynomial `(1 − 2γr₀)²(1 − t²) − (1 + τ − 2tr₀)²(1 − γ²)`, `t = γ + D(τ)`, of the proof of
Lemma 3.3. -/
noncomputable def contractPoly (τ γ : ℝ) : ℝ :=
  (1 - 2 * γ * r0) ^ 2 * (1 - (γ + D τ) ^ 2) - (1 + τ - 2 * (γ + D τ) * r0) ^ 2 * (1 - γ ^ 2)

/-- For `0 ≤ τ ≤ 0.206` and `0 ≤ η ≤ 1`, with `γ = r₀ + η((1 + τ)/(2r₀) − D(τ) − r₀)`, the
polynomial `contractPoly τ γ` is nonnegative, as the proof of Lemma 3.3 shows from its Bernstein
coefficients in `(τ/0.206, η)` after division by `τ`. -/
def ContractBernsteinCheck : Prop :=
  ∀ τ η : ℝ, 0 ≤ τ → τ ≤ 0.206 → 0 ≤ η → η ≤ 1 →
    0 ≤ contractPoly τ (r0 + η * ((1 + τ) / (2 * r0) - D τ - r0))

/-! ## Lemma 3.4: its hypotheses for given data -/

/-! ## Proposition 3.5 -/

/-! ## Proposition 3.7: the three tests, for given data -/

/-! ## Proposition 3.8 -/

end D4Packing.Reduction
