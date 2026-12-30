/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapDefs3D

/-!
# `A4`: the curved minus flat cap kernel is a small rate kernel (`BR-13`, piece `A4`)

STATUS: PARTIAL. `A4Statement` (`ThinCapDefs3D`) is NOT yet proved here. This header is the plan;
pieces are filled in below as they are proved. Not yet done: everything after `P1`.

## Notation

`p = z + d x₁`, `Δ = y - z`, `τ = |Δ| / √h`, `s = ⟪p, Δ⟫ / (√h |Δ|)` (flat slope),
`s' = slope z (ψ(z, y))` (curved slope), `G = gaussCut χ`, `q = O p`, `ζ = chart h c q`,
`c = (1 + d) ρ - η`.

## Paper proof (checked 12-30 against the statement; the hypotheses suffice)

1. Phase. `(capDepth z - capDepth y)/h = -(ζ_y 2 - ζ_z 2) = -(s τ + τ²/2)` exactly.
   With `h |Δ|⁻² = τ⁻²` the flat term is `a τ⁻² e^{-(s + τ/2)² - τ²/4} χ(s)`.
2. Slope error. `SmallInvExp` with `ε` gives `|ψ - Δ| ≤ ε |Δ|²`, hence
   `|ψ/|ψ| - Δ/|Δ|| ≤ 2 ε |Δ|` and `|s' - s| ≤ 2 |p| ε τ`; `|Δ|² / |ψ|² = 1 + O(ε |Δ|)`.
3. Size. With `|J - a| ≤ CJ √h τ` and `G` Lipschitz, the bracket is `≤ C (ε + √h) τ` on the union
   of the two supports, where `|s| ≤ S + 2|p| ε τ`. So `|k| ≤ C (ε + √h) τ⁻¹ e^{-(sτ + τ²/2)}`.
4. Chart distance. `ρ₀` small makes the normal at `z` close to `O⁻¹ e₂`; on the supports the
   tangential chart displacement is `≥ τ/2`, so `τ/2 ≤ |Δζ| ≤ (1 + S + 1) τ + τ²/2`, and for
   `ε ≤ 1/(16 |p|)` the exponent `-(sτ + τ²/2) ≤ -|Δζ|/4 + C_S` (rate `c = 1/4`).
5. Gradient. `k(ζ, ζ') = e^{-(ζ'₂ - ζ₂)} Ψ(Z ζ, Z ζ')` with `Z = O⁻¹ ∘ unchart - d x₁`,
   `‖DZ‖ ≤ C √h` near the cap (Lipschitz bound, `norm_fderiv_le_of_lip'`), and
   `‖DΨ(z, y)‖ ≤ C (ε + √h) (1 + τ) / (√h τ²)` (needs `χ ∈ C²` and the derivative clause of
   `SmallInvExp`). The phase is exactly linear in `ζ`, so it costs nothing.
6. Globalisation. `Ψ` carries `θ(z) θ(y)`, `θ` a fixed bump `= 1` on `ball x₁ ρ₀`, `0` off
   `ball x₁ (2ρ₀)`; `k = 0` where `unchart` is not used. `ρ₀` is chosen with `2 ρ₀` below the radii
   of `SmallInvExp` at `ε` and of `AmpBounds`; `h₀` depends on `CJ, S, ρ, d, A` only, not on `J`.

## Pieces (checkpointed, one commit each)

* `P1` chart identities: phase, `unchart ∘ chart`, `Z` and its Lipschitz bound.
* `P2` slope and unit-vector errors from `SmallInvExp` (value and derivative).
* `P3` the size bound of the bracket and the exponential bookkeeping (rate `1/4`).
* `P4` the derivative of `Ψ` and its bound.
* `P5` assembly: `theorem a4 : A4Statement`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Real
open scoped ContDiff
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D
open MathlibExt.Analysis.Scattering.GlobalCapDuality3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.CurvedNoReturnChords3D
open MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D

open MathlibExt.Analysis.Scattering.ThinCapDefs3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D

/-! ## `P1`: chart identities -/

/-- The chart's depth coordinate is the cap depth over `h`. -/
theorem chart_two_capDepth (O : E3 ≃ₗᵢ[ℝ] E3) (x₁ : E3) (d ρ η h : ℝ) (z : E3) :
    chart h ((1 + d) * ρ - η) (O (z + d • x₁)) 2 = capDepth x₁ d ρ η z / h := by
  rw [chart_two, LinearIsometryEquiv.norm_map, capDepth]; ring

/-- **The phase is exact in the chart**: `(D(z) - D(y))/h = ζ_z 2 - ζ_y 2`. -/
theorem capDepth_sub_div (O : E3 ≃ₗᵢ[ℝ] E3) (x₁ : E3) (d ρ η h : ℝ) (z y : E3) :
    (capDepth x₁ d ρ η z - capDepth x₁ d ρ η y) / h =
      chart h ((1 + d) * ρ - η) (O (z + d • x₁)) 2 -
        chart h ((1 + d) * ρ - η) (O (y + d • x₁)) 2 := by
  rw [chart_two_capDepth, chart_two_capDepth, sub_div]

/-- **The depth difference in flat terms**: `ζ_y 2 - ζ_z 2 = s τ + τ²/2`, i.e.
`(‖p + Δ‖² - ‖p‖²) / (2h) = ⟪p, Δ⟫/h + ‖Δ‖²/(2h)`. -/
theorem chart_two_sub (O : E3 ≃ₗᵢ[ℝ] E3) (x₁ : E3) (d ρ η h : ℝ) (z y : E3) :
    chart h ((1 + d) * ρ - η) (O (y + d • x₁)) 2 - chart h ((1 + d) * ρ - η) (O (z + d • x₁)) 2 =
      inner ℝ (z + d • x₁) (y - z) / h + ‖y - z‖ ^ 2 / (2 * h) := by
  rw [chart_two_capDepth, chart_two_capDepth, capDepth, capDepth]
  have e : y + d • x₁ = (z + d • x₁) + (y - z) := by abel
  rw [e, norm_add_sq_real]
  ring

/-- The point of the cap at a chart point. -/
def unZ (O : E3 ≃ₗᵢ[ℝ] E3) (x₁ : E3) (d h c : ℝ) (ζ : E3) : E3 :=
  O.symm (unchart h c ζ) - d • x₁

theorem unZ_chart (O : E3 ≃ₗᵢ[ℝ] E3) (x₁ : E3) {d h c : ℝ} (hh : 0 < h) {z : E3}
    (hz : 0 < O (z + d • x₁) 2) : unZ O x₁ d h c (chart h c (O (z + d • x₁))) = z := by
  rw [unZ, unchart_chart hh hz, LinearIsometryEquiv.symm_apply_apply, add_sub_cancel_right]

end MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D
