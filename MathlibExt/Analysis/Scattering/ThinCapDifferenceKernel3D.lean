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
pieces are filled in below as they are proved. Done: `P1` (phase identities, `unZ_chart`), `P2`
(`slope_err`), the scalar Gaussian bound of `P3` (`poly_mul_gauss_le`), the chart distance
(`norm_chart_sub_sq`, `_le`, `_ge`, `frame_two`), the bracket size (`inv_norm_sq_err`,
`abs_sheetKer_sub_le`). `P4` so far: `hasFDerivAt_dir`, `norm_dirD_le`,
`norm_dirD_sub_le`, `hasFDerivAt_slope`, `norm_slopeD_le`, `norm_slopeD_sub_le`. Not yet done: the
sheet derivative and its difference bound, the `Z` Lipschitz bound, `P5`.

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

## Notes for `P3`-`P5` (handoff)

* Chart distance: `O Δ = q_y - q_z`; `(O Δ) 2 = ⟪Δ, x₁⟫/ρ` (as `O x₁ = ρ e₂`), and
  `(1 + d)⟪Δ, x₁⟫ = s √h ‖Δ‖ - ⟪z - x₁, Δ⟫`. With `|s| ≤ S + τ/8` and `‖Δ‖ ≤ 4ρ₀`,
  `|(O Δ) 2| ≤ (S √h + 2 ρ₀) ‖Δ‖ / ρ`, so the tangential part is `≥ ‖Δ‖/2` once
  `S √h + 2 ρ₀ ≤ ρ/2`. Lower bound `τ/2 ≤ ‖Δζ‖` is needed only where some term is nonzero.
* `χ` is `0` on `|l| ≥ S` (closed), so `χ' = 0` there too: every term of `Ψ` and of `DΨ` carries
  `G`, `G'` at `s` or `s'`, hence `|s| < S + |s' - s|` wherever a term is nonzero.
* Gradient: do NOT bound `D(k)` by `‖DΨ‖ ‖DZ‖` with the phase inside `Ψ`: `∂_z Δζ₂ = -q_z/h` has
  tangential part `q_t/h` and only cancels against `∂q₂/∂ζ_t = -√h q_t/q₂`. Split
  `k = e^{-(ζ'₂ - ζ₂)} Ψ(Z ζ, Z ζ')` exactly.
* `DΨ`: `(G'(s')rJ - G'(s)a) Ds' + G'(s) a (Ds' - Ds) + G(s') J Dr + G(s') r DJ`, with
  `D dir(u) = ‖u‖⁻¹ (id - û ⊗ û)`, `‖D dir u - D dir v‖ ≤ C ‖u - v‖/‖v‖²` for `‖u - v‖ ≤ ‖v‖/2`,
  and `SmallInvExp`'s derivative clause for `Dψ - (snd - fst)`.
* Definition of `k` for `P5`: `θ` a `ContDiffBump` at `x₁` with radii `ρ₀, 2ρ₀`;
  `k(ζ, ζ') = θ(Zζ) θ(Zζ') h e^{ζ₂ - ζ'₂} (sheet(ψ(Zζ, Zζ'), J(Zζ, Zζ')) - sheet(Zζ' - Zζ, a))`,
  `Z = unZ O x₁ d h c` (continuous everywhere). Choose `2ρ₀ < ρ_ε` (radius of `SmallInvExp` at
  `ε`) and `2ρ₀ < ρJ` strictly, so `ψ`, `J` are smooth near `closedBall x₁ (2ρ₀)`. Where the
  `unchart` root argument is `≤ 0`, `Zζ` has normal coordinate `-d x₁`-offset `0`, far from the
  ball, so `θ ∘ Z = 0` near such `ζ` (continuity) and `k` is locally `0`; elsewhere all factors
  are `C¹`. Off the diagonal `Zζ ≠ Zζ'` where `θ ≠ 0` (`chart_unchart`).
* Next lemma (`P4`, sheet derivative): for `G` with `HasDerivAt G (G' l) l`,
  `f q = G(slope q.1 (V q)) (‖V q‖²)⁻¹ j q` has derivative
  `(G'(s) i j₀) • slopeD + (G(s) j₀) • (-2 i²) • (innerSL u ∘ V') + (G(s) i) • J'`
  (`i = ‖u‖⁻²`, `u = V p`). Difference against the flat sheet
  (`V = snd - fst`, `j = a`, `J' = 0`): write
  `G'(s')i'J - G'(s)ia = [G'(s')-G'(s)]i'J + G'(s)(i'-i)J + G'(s)i(J-a)`
  and use `norm_slopeD_le`, `norm_slopeD_sub_le` with `‖Dψ‖ ≤ 2 + ε‖Δ‖`,
  `‖dir ψ - dir Δ‖ ≤ 2ε‖Δ‖` (`norm_dir_sub_le`), `‖dirD ψ - dirD Δ‖ ≤ 16 ε` (`norm_dirD_sub_le`),
  `‖innerSL ψ ∘ Dψ - innerSL Δ ∘ (snd - fst)‖ ≤ 4 ε ‖Δ‖²`, `|i' - i| ≤ 10 ε ‖Δ‖ i`
  (`inv_norm_sq_err`). Needs bounds `|G|, |G'| ≤ M`, `G'` Lipschitz: from `SlopeCut` (`χ ∈ C²`
  with compact support).
* `‖DZ‖ ≤ C √h`: Lipschitz bound of `unchart` near the image of the ball (`√` is
  `1/(2√a)`-Lipschitz on `[a, ∞)`), then `norm_fderiv_le_of_lip'`.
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


/-! ## `P2`: slope errors -/

/-- The direction `w / ‖w‖` (`0` at `0`). -/
def dir (w : E3) : E3 := ‖w‖⁻¹ • w

theorem norm_dir_le (w : E3) : ‖dir w‖ ≤ 1 := by
  rw [dir, norm_smul, norm_inv, norm_norm]
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]

/-- `‖w/‖w‖ - x/‖x‖‖ ≤ 2 ‖w - x‖ / ‖w‖`. -/
theorem norm_dir_sub_le {w : E3} (hw : w ≠ 0) (x : E3) :
    ‖dir w - dir x‖ ≤ 2 * ‖w - x‖ / ‖w‖ := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have e : dir w - dir x = ‖w‖⁻¹ • (w - x) + (‖w‖⁻¹ - ‖x‖⁻¹) • x := by
    simp only [dir, smul_sub, sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖‖w‖⁻¹ • (w - x)‖ = ‖w - x‖ / ‖w‖ := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  have h2 : ‖(‖w‖⁻¹ - ‖x‖⁻¹) • x‖ ≤ ‖w - x‖ / ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    by_cases hx : x = 0
    · rw [hx, norm_zero, mul_zero]; positivity
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have : (‖w‖⁻¹ - ‖x‖⁻¹) * ‖x‖ = (‖x‖ - ‖w‖) / ‖w‖ := by field_simp
    rw [← abs_of_pos hxn, ← abs_mul, abs_of_pos hxn, this, abs_div, abs_of_pos hn]
    gcongr
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le w x
  rw [h1]
  have : 2 * ‖w - x‖ / ‖w‖ = ‖w - x‖ / ‖w‖ + ‖w - x‖ / ‖w‖ := by ring
  linarith

theorem slope_eq (x₁ : E3) (d h : ℝ) (z V : E3) :
    slope x₁ d h z V = inner ℝ (z + d • x₁) (dir V) / √h := by
  unfold ThinCapDefs3D.slope dir
  rw [inner_smul_right]
  rcases eq_or_ne ‖V‖ 0 with h0 | h0
  · simp [h0]
  · field_simp

/-- **Slope error**: `|s(V) - s(W)| ≤ ‖z + d x₁‖ · 2‖V - W‖/‖W‖ / √h`. -/
theorem abs_slope_sub_le (x₁ : E3) (d h : ℝ) (z : E3) {W : E3} (hW : W ≠ 0) (V : E3) :
    |slope x₁ d h z V - slope x₁ d h z W| ≤ ‖z + d • x₁‖ * (2 * ‖V - W‖ / ‖W‖) / √h := by
  rw [slope_eq, slope_eq, ← sub_div, ← inner_sub_right, abs_div, abs_of_nonneg (Real.sqrt_nonneg h)]
  gcongr
  refine (abs_real_inner_le_norm _ _).trans ?_
  gcongr
  rw [norm_sub_rev]; exact (norm_dir_sub_le hW V).trans_eq (by rw [norm_sub_rev])

/-- `‖V‖ ≥ ‖W‖ - ‖V - W‖`, the form used for `‖ψ‖ ≥ ‖Δ‖ (1 - ε ‖Δ‖)`. -/
theorem norm_ge_sub (V W : E3) : ‖W‖ - ‖V - W‖ ≤ ‖V‖ := by
  have := norm_sub_norm_le W (W - V); rw [sub_sub_cancel, norm_sub_rev] at this; linarith


/-- **What `SmallInvExp` gives at a pair**: `ψ ≠ 0`, `‖ψ‖ ≥ ‖Δ‖/2` and the slope error
`|s' - s| ≤ 4 ‖z + d x₁‖ ε ‖Δ‖ / √h`, when `ε ‖Δ‖ ≤ 1/2`. -/
theorem slope_err {x₁ : E3} {d h ε : ℝ} {z y V : E3} (hzy : z ≠ y)
    (hV : ‖V - (y - z)‖ ≤ ε * ‖y - z‖ ^ 2) (hε : ε * ‖y - z‖ ≤ 1 / 2) :
    V ≠ 0 ∧ ‖y - z‖ / 2 ≤ ‖V‖ ∧
      |slope x₁ d h z V - slope x₁ d h z (y - z)| ≤
        ‖z + d • x₁‖ * (2 * ε * ‖y - z‖) / √h := by
  have hΔ : y - z ≠ 0 := sub_ne_zero.2 hzy.symm
  have hn : 0 < ‖y - z‖ := norm_pos_iff.2 hΔ
  have h1 : ‖V - (y - z)‖ ≤ ‖y - z‖ / 2 := by
    calc ‖V - (y - z)‖ ≤ ε * ‖y - z‖ ^ 2 := hV
      _ = (ε * ‖y - z‖) * ‖y - z‖ := by ring
      _ ≤ 1 / 2 * ‖y - z‖ := by gcongr
      _ = ‖y - z‖ / 2 := by ring
  have h2 : ‖y - z‖ / 2 ≤ ‖V‖ := by have := norm_ge_sub V (y - z); linarith
  refine ⟨fun h0 => by rw [h0, norm_zero] at h2; linarith, h2, ?_⟩
  refine (abs_slope_sub_le x₁ d h z hΔ V).trans ?_
  gcongr
  rw [div_le_iff₀ hn]
  calc 2 * ‖V - (y - z)‖ ≤ 2 * (ε * ‖y - z‖ ^ 2) := by gcongr
    _ = 2 * ε * ‖y - z‖ * ‖y - z‖ := by ring

/-! ## `P3`: exponential bookkeeping -/

/-- **A polynomial against the Gaussian**: `(1 + τ)ⁿ e^{bτ - τ²/4} ≤ e^{(b + n)²}` for `τ ≥ 0`. -/
theorem poly_mul_gauss_le (b : ℝ) (n : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (1 + τ) ^ n * rexp (b * τ - τ ^ 2 / 4) ≤ rexp ((b + n) ^ 2) := by
  have h1 : (1 + τ) ^ n ≤ rexp (n * τ) := by
    calc (1 + τ) ^ n ≤ (rexp τ) ^ n := by
          gcongr; linarith [Real.add_one_le_exp τ]
      _ = rexp (n * τ) := by rw [← Real.exp_nat_mul]
  calc (1 + τ) ^ n * rexp (b * τ - τ ^ 2 / 4)
      ≤ rexp (n * τ) * rexp (b * τ - τ ^ 2 / 4) := by gcongr
    _ = rexp ((b + n) * τ - τ ^ 2 / 4) := by rw [← Real.exp_add]; ring_nf
    _ ≤ rexp ((b + n) ^ 2) := by
        gcongr; nlinarith [sq_nonneg (τ / 2 - (b + n))]


/-! ## `P3`: the chart distance -/

/-- The depth coordinate difference for any `c`. -/
theorem chart_two_sub' (O : E3 ≃ₗᵢ[ℝ] E3) (x₁ : E3) (d h c : ℝ) (z y : E3) :
    chart h c (O (y + d • x₁)) 2 - chart h c (O (z + d • x₁)) 2 =
      inner ℝ (z + d • x₁) (y - z) / h + ‖y - z‖ ^ 2 / (2 * h) := by
  rw [chart_two, chart_two, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  have e : y + d • x₁ = (z + d • x₁) + (y - z) := by abel
  rw [e, norm_add_sq_real]
  ring

/-- **The chart distance**: tangential part `(‖Δ‖² - (OΔ)₂²)/h`, depth part `sτ + τ²/2`. -/
theorem norm_chart_sub_sq {h : ℝ} (hh : 0 < h) (O : E3 ≃ₗᵢ[ℝ] E3) (x₁ : E3) (d c : ℝ) (z y : E3) :
    ‖chart h c (O (y + d • x₁)) - chart h c (O (z + d • x₁))‖ ^ 2 =
      (‖y - z‖ ^ 2 - (O (y - z) 2) ^ 2) / h +
        (inner ℝ (z + d • x₁) (y - z) / h + ‖y - z‖ ^ 2 / (2 * h)) ^ 2 := by
  rw [norm_sq_eq_tanSq, ← chart_two_sub' O x₁ d h c z y]
  have hO : ‖O (y - z)‖ ^ 2 = ‖y - z‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
  rw [← hO, norm_sq_eq_tanSq]
  have eO : O (y - z) = O (y + d • x₁) - O (z + d • x₁) := by
    rw [← map_sub]; congr 1; abel
  rw [eO]
  have hs : (√h) ^ 2 = h := Real.sq_sqrt hh.le
  have hs0 : √h ≠ 0 := (Real.sqrt_pos.2 hh).ne'
  simp only [tanSq, PiLp.sub_apply, chart_zero, chart_one]
  field_simp
  rw [hs]
  ring

/-- `(OΔ)₂ = ⟪Δ, x₁⟫ / ρ` when `O x₁ = ρ e₂`. -/
theorem frame_two {O : E3 ≃ₗᵢ[ℝ] E3} {x₁ : E3} {ρ : ℝ} (hρ : 0 < ρ)
    (hO : O x₁ = ρ • EuclideanSpace.single 2 1) (v : E3) :
    O v 2 = inner ℝ v x₁ / ρ := by
  have h1 : inner ℝ (O v) (O x₁) = inner ℝ v x₁ := LinearIsometryEquiv.inner_map_map O v x₁
  rw [hO, inner_smul_right, EuclideanSpace.inner_single_right] at h1
  simp at h1
  field_simp
  linarith


theorem norm_chart_sub_le {h : ℝ} (hh : 0 < h) (O : E3 ≃ₗᵢ[ℝ] E3) (x₁ : E3) (d c : ℝ) (z y : E3) :
    ‖chart h c (O (y + d • x₁)) - chart h c (O (z + d • x₁))‖ ≤
      ‖y - z‖ / √h + |inner ℝ (z + d • x₁) (y - z) / h + ‖y - z‖ ^ 2 / (2 * h)| := by
  have e := norm_chart_sub_sq hh O x₁ d c z y
  set B := inner ℝ (z + d • x₁) (y - z) / h + ‖y - z‖ ^ 2 / (2 * h)
  have hs : (√h) ^ 2 = h := Real.sq_sqrt hh.le
  have hsp : 0 < √h := Real.sqrt_pos.2 hh
  have ht : (‖y - z‖ ^ 2 - (O (y - z) 2) ^ 2) / h ≤ (‖y - z‖ / √h) ^ 2 := by
    rw [div_pow, hs]; gcongr; nlinarith [sq_nonneg (O (y - z) 2)]
  have h0 : 0 ≤ ‖y - z‖ / √h + |B| := by positivity
  refine (sq_le_sq₀ (norm_nonneg _) h0).1 ?_
  rw [e]
  nlinarith [sq_abs B, abs_nonneg B, div_nonneg (norm_nonneg (y - z)) hsp.le]

theorem norm_chart_sub_ge {h : ℝ} (hh : 0 < h) (O : E3 ≃ₗᵢ[ℝ] E3) (x₁ : E3) (d c : ℝ) (z y : E3) :
    (‖y - z‖ ^ 2 - (O (y - z) 2) ^ 2) / h ≤
      ‖chart h c (O (y + d • x₁)) - chart h c (O (z + d • x₁))‖ ^ 2 := by
  rw [norm_chart_sub_sq hh]; nlinarith [sq_nonneg (inner ℝ (z + d • x₁) (y - z) / h +
    ‖y - z‖ ^ 2 / (2 * h))]


/-! ## `P3`: the size of the bracket -/

/-- `|‖V‖⁻² - ‖Δ‖⁻²| ≤ 10 ε ‖Δ‖ · ‖Δ‖⁻²` and `‖V‖⁻² ≤ 4 ‖Δ‖⁻²` when `‖V - Δ‖ ≤ ε‖Δ‖²`,
`ε ‖Δ‖ ≤ 1/2`. -/
theorem inv_norm_sq_err {V W : E3} {ε : ℝ} (hW : W ≠ 0) (hV : ‖V - W‖ ≤ ε * ‖W‖ ^ 2)
    (hε : ε * ‖W‖ ≤ 1 / 2) :
    (‖V‖ ^ 2)⁻¹ ≤ 4 * (‖W‖ ^ 2)⁻¹ ∧
      |(‖V‖ ^ 2)⁻¹ - (‖W‖ ^ 2)⁻¹| ≤ 10 * ε * ‖W‖ * (‖W‖ ^ 2)⁻¹ := by
  have hn : 0 < ‖W‖ := norm_pos_iff.2 hW
  have h1 : ‖V - W‖ ≤ ‖W‖ / 2 := by
    calc ‖V - W‖ ≤ ε * ‖W‖ ^ 2 := hV
      _ = (ε * ‖W‖) * ‖W‖ := by ring
      _ ≤ 1 / 2 * ‖W‖ := by gcongr
      _ = ‖W‖ / 2 := by ring
  have hlo : ‖W‖ / 2 ≤ ‖V‖ := by have := norm_ge_sub V W; linarith
  have hhi : ‖V‖ ≤ 3 / 2 * ‖W‖ := by have := norm_le_insert' V W; linarith
  have hVp : 0 < ‖V‖ := by linarith
  have hd : |‖W‖ - ‖V‖| ≤ ε * ‖W‖ ^ 2 := by
    rw [abs_sub_comm]; exact (abs_norm_sub_norm_le V W).trans hV
  refine ⟨?_, ?_⟩
  · rw [inv_le_comm₀ (by positivity) (by positivity), mul_inv, inv_inv]
    nlinarith
  · have e : (‖V‖ ^ 2)⁻¹ - (‖W‖ ^ 2)⁻¹ =
        (‖W‖ - ‖V‖) * (‖W‖ + ‖V‖) / (‖V‖ ^ 2 * ‖W‖ ^ 2) := by field_simp; ring
    rw [e, abs_div, abs_mul, abs_of_pos (by positivity : 0 < ‖W‖ + ‖V‖),
      abs_of_pos (by positivity : 0 < ‖V‖ ^ 2 * ‖W‖ ^ 2), div_le_iff₀ (by positivity)]
    have hε0 : 0 ≤ ε :=
      (mul_nonneg_iff_of_pos_right (by positivity)).1 ((norm_nonneg _).trans hV)
    have key : |‖W‖ - ‖V‖| * (‖W‖ + ‖V‖) ≤ ε * ‖W‖ ^ 2 * (5 / 2 * ‖W‖) :=
      mul_le_mul hd (by linarith) (by positivity) (by positivity)
    have hV2 : ‖W‖ ^ 2 / 4 ≤ ‖V‖ ^ 2 := by nlinarith
    calc |‖W‖ - ‖V‖| * (‖W‖ + ‖V‖) ≤ ε * ‖W‖ ^ 2 * (5 / 2 * ‖W‖) := key
      _ = 10 * ε * ‖W‖ * (‖W‖ ^ 2)⁻¹ * (‖W‖ ^ 2 / 4 * ‖W‖ ^ 2) := by field_simp; ring
      _ ≤ 10 * ε * ‖W‖ * (‖W‖ ^ 2)⁻¹ * (‖V‖ ^ 2 * ‖W‖ ^ 2) := by gcongr


/-- **The bracket, size**: with `G = gaussCut χ` bounded by `1` and `LG`-Lipschitz,
`|sheet(V, J) - sheet(Δ, a)|` is at most
`‖Δ‖⁻² (4 LG |s' - s| (|a| + CJ‖Δ‖) + 10 ε‖Δ‖ (|a| + CJ‖Δ‖) + CJ‖Δ‖)`. -/
theorem abs_sheetKer_sub_le {χ : ℝ → ℝ} {x₁ : E3} {d h ε LG CJ a J : ℝ} {z y V : E3}
    (hzy : z ≠ y) (hV : ‖V - (y - z)‖ ≤ ε * ‖y - z‖ ^ 2) (hε : ε * ‖y - z‖ ≤ 1 / 2)
    (hJ : |J - a| ≤ CJ * ‖y - z‖) (hG1 : ∀ l, |gaussCut χ l| ≤ 1)
    (hGL : ∀ l l', |gaussCut χ l - gaussCut χ l'| ≤ LG * |l - l'|) :
    |sheetKer χ x₁ d h z V J - sheetKer χ x₁ d h z (y - z) a| ≤
      (‖y - z‖ ^ 2)⁻¹ * (4 * LG * |slope x₁ d h z V - slope x₁ d h z (y - z)| *
        (|a| + CJ * ‖y - z‖) + 10 * ε * ‖y - z‖ * (|a| + CJ * ‖y - z‖) + CJ * ‖y - z‖) := by
  have hΔ : y - z ≠ 0 := sub_ne_zero.2 hzy.symm
  obtain ⟨hinv, herr⟩ := inv_norm_sq_err hΔ hV hε
  set s' := slope x₁ d h z V
  set s := slope x₁ d h z (y - z)
  set iV := (‖V‖ ^ 2)⁻¹
  set iW := (‖y - z‖ ^ 2)⁻¹
  have hiV : 0 ≤ iV := by positivity
  have hiW : 0 ≤ iW := by positivity
  have hJa : |J| ≤ |a| + CJ * ‖y - z‖ := by
    have := abs_sub_abs_le_abs_sub J a; linarith
  have hLG : 0 ≤ LG := by
    have h := hGL 1 0; norm_num at h; linarith [abs_nonneg (gaussCut χ 1 - gaussCut χ 0)]
  have e : sheetKer χ x₁ d h z V J - sheetKer χ x₁ d h z (y - z) a =
      (gaussCut χ s' - gaussCut χ s) * iV * J + gaussCut χ s * (iV - iW) * J +
        gaussCut χ s * iW * (J - a) := by
    simp only [sheetKer, s', s, iV, iW]; ring
  rw [e]
  have t1 : |(gaussCut χ s' - gaussCut χ s) * iV * J| ≤
      iW * (4 * LG * |s' - s| * (|a| + CJ * ‖y - z‖)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hiV]
    calc |gaussCut χ s' - gaussCut χ s| * iV * |J|
        ≤ (LG * |s' - s|) * (4 * iW) * (|a| + CJ * ‖y - z‖) :=
          mul_le_mul (mul_le_mul (hGL _ _) hinv hiV (by positivity)) hJa (abs_nonneg _)
            (by positivity)
      _ = iW * (4 * LG * |s' - s| * (|a| + CJ * ‖y - z‖)) := by ring
  have t2 : |gaussCut χ s * (iV - iW) * J| ≤ iW * (10 * ε * ‖y - z‖ * (|a| + CJ * ‖y - z‖)) := by
    rw [abs_mul, abs_mul]
    have h0 : 0 ≤ 10 * ε * ‖y - z‖ * iW := (abs_nonneg _).trans herr
    calc |gaussCut χ s| * |iV - iW| * |J| ≤ 1 * (10 * ε * ‖y - z‖ * iW) * (|a| + CJ * ‖y - z‖) :=
          mul_le_mul (mul_le_mul (hG1 _) herr (abs_nonneg _) zero_le_one) hJa (abs_nonneg _)
            (by positivity)
      _ = iW * (10 * ε * ‖y - z‖ * (|a| + CJ * ‖y - z‖)) := by ring
  have t3 : |gaussCut χ s * iW * (J - a)| ≤ iW * (CJ * ‖y - z‖) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hiW]
    calc |gaussCut χ s| * iW * |J - a| ≤ 1 * iW * (CJ * ‖y - z‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hG1 _) hiW) hJ (abs_nonneg _) (by positivity)
      _ = iW * (CJ * ‖y - z‖) := by ring
  calc _ ≤ |(gaussCut χ s' - gaussCut χ s) * iV * J| + |gaussCut χ s * (iV - iW) * J| +
        |gaussCut χ s * iW * (J - a)| := abs_add_three _ _ _
    _ ≤ _ := by linarith


/-! ## `P4`: the derivative of the direction map -/

/-- The derivative of `dir`: `‖u‖⁻¹ (id - û ⊗ û)`. -/
def dirD (u : E3) : E3 →L[ℝ] E3 :=
  ‖u‖⁻¹ • ContinuousLinearMap.id ℝ E3 - (‖u‖ ^ 3)⁻¹ • (innerSL ℝ u).smulRight u

theorem hasFDerivAt_dir {u : E3} (hu : u ≠ 0) :
    HasFDerivAt dir (dirD u) u := by
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  have h1 : HasFDerivAt (fun w : E3 => ‖w‖ ^ 2) (2 • innerSL ℝ u) u := by
    simpa using (hasFDerivAt_id u).norm_sq
  have h2 : HasFDerivAt (fun w : E3 => √(‖w‖ ^ 2))
      ((1 / (2 * √(‖u‖ ^ 2))) • 2 • innerSL ℝ u) u :=
    (Real.hasDerivAt_sqrt (by positivity)).comp_hasFDerivAt u h1
  have hr : √(‖u‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h3 := (hasDerivAt_inv hr).comp_hasFDerivAt u h2
  have h4 := h3.smul (hasFDerivAt_id u)
  have e : (fun w : E3 => ‖w‖⁻¹ • w) = fun w => (√(‖w‖ ^ 2))⁻¹ • id w := by
    funext w; simp [Real.sqrt_sq (norm_nonneg w)]
  refine HasFDerivAt.congr_fderiv (f := dir) (by unfold dir; rw [e]; exact h4) ?_
  ext v i
  simp [dirD, Real.sqrt_sq hn.le]
  field_simp
  ring

theorem norm_smulRight_inner_le (a b : E3) : ‖(innerSL ℝ a).smulRight b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [ContinuousLinearMap.norm_smulRight_apply]
  exact mul_le_mul_of_nonneg_right (innerSL_apply_norm ℝ a).le (norm_nonneg _)

theorem norm_dirD_le (u : E3) : ‖dirD u‖ ≤ 2 * ‖u‖⁻¹ := by
  rcases eq_or_ne u 0 with rfl | hu
  · have : dirD 0 = 0 := by ext v i; simp [dirD]
    rw [this]; simp
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_inv, norm_inv, norm_norm, norm_pow, norm_norm]
  have h1 : ‖ContinuousLinearMap.id ℝ E3‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h2 := norm_smulRight_inner_le u u
  have e : (‖u‖ ^ 3)⁻¹ * (‖u‖ * ‖u‖) = ‖u‖⁻¹ := by field_simp
  calc ‖u‖⁻¹ * ‖ContinuousLinearMap.id ℝ E3‖ + (‖u‖ ^ 3)⁻¹ * ‖(innerSL ℝ u).smulRight u‖
      ≤ ‖u‖⁻¹ * 1 + (‖u‖ ^ 3)⁻¹ * (‖u‖ * ‖u‖) := by gcongr
    _ = 2 * ‖u‖⁻¹ := by rw [e]; ring

theorem smulRight_inner_sub (u w : E3) :
    (innerSL ℝ u).smulRight u - (innerSL ℝ w).smulRight w =
      (innerSL ℝ (u - w)).smulRight u + (innerSL ℝ w).smulRight (u - w) := by
  ext v i
  simp; ring

theorem real_inv_sub_le {a b δ : ℝ} (hb : 0 < b) (ha : b / 2 ≤ a) (hd : |a - b| ≤ δ) :
    |a⁻¹ - b⁻¹| ≤ 2 * δ * (b ^ 2)⁻¹ := by
  have ha0 : 0 < a := by linarith
  have e : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by field_simp
  rw [e, abs_div, abs_of_pos (by positivity : 0 < a * b), div_le_iff₀ (by positivity), abs_sub_comm]
  have : 2 * δ * (b ^ 2)⁻¹ * (a * b) = δ * (2 * a / b) := by field_simp
  rw [this]
  have h2 : 1 ≤ 2 * a / b := by rw [le_div_iff₀ hb]; linarith
  nlinarith [abs_nonneg (a - b)]

theorem real_inv_cube_sub_le {a b δ : ℝ} (hb : 0 < b) (ha : b / 2 ≤ a) (ha' : a ≤ 3 / 2 * b)
    (hd : |a - b| ≤ δ) : |(a ^ 3)⁻¹ - (b ^ 3)⁻¹| * a ^ 2 ≤ 10 * δ * (b ^ 2)⁻¹ := by
  have ha0 : 0 < a := by linarith
  have e : |(a ^ 3)⁻¹ - (b ^ 3)⁻¹| * a ^ 2 = |b - a| * (a ^ 2 + a * b + b ^ 2) / (a * b ^ 3) := by
    have : (a ^ 3)⁻¹ - (b ^ 3)⁻¹ = (b - a) * (a ^ 2 + a * b + b ^ 2) / (a ^ 3 * b ^ 3) := by
      field_simp; ring
    rw [this, abs_div, abs_mul, abs_of_pos (by positivity : 0 < a ^ 2 + a * b + b ^ 2),
      abs_of_pos (by positivity : 0 < a ^ 3 * b ^ 3)]
    field_simp
  rw [e, div_le_iff₀ (by positivity), abs_sub_comm]
  have hq : a ^ 2 + a * b + b ^ 2 ≤ 5 * (a * b) := by nlinarith
  have : 10 * δ * (b ^ 2)⁻¹ * (a * b ^ 3) = δ * (10 * (a * b)) := by field_simp
  rw [this]
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hd
  calc |a - b| * (a ^ 2 + a * b + b ^ 2) ≤ δ * (5 * (a * b)) :=
        mul_le_mul hd hq (by positivity) hδ
    _ ≤ δ * (10 * (a * b)) := by gcongr; nlinarith [mul_pos ha0 hb]

theorem norm_dirD_sub_le {u w : E3} (hw : w ≠ 0) (huw : ‖u - w‖ ≤ ‖w‖ / 2) :
    ‖dirD u - dirD w‖ ≤ 16 * ‖u - w‖ * (‖w‖ ^ 2)⁻¹ := by
  have hb : 0 < ‖w‖ := norm_pos_iff.2 hw
  have ha : ‖w‖ / 2 ≤ ‖u‖ := by have := norm_le_insert' w u; rw [norm_sub_rev] at huw; linarith
  have ha' : ‖u‖ ≤ 3 / 2 * ‖w‖ := by have := norm_le_insert' u w; linarith
  have ha0 : 0 < ‖u‖ := by linarith
  have hd : |‖u‖ - ‖w‖| ≤ ‖u - w‖ := abs_norm_sub_norm_le u w
  have e : dirD u - dirD w = (‖u‖⁻¹ - ‖w‖⁻¹) • ContinuousLinearMap.id ℝ E3 -
      ((‖u‖ ^ 3)⁻¹ - (‖w‖ ^ 3)⁻¹) • (innerSL ℝ u).smulRight u -
      (‖w‖ ^ 3)⁻¹ • ((innerSL ℝ (u - w)).smulRight u + (innerSL ℝ w).smulRight (u - w)) := by
    rw [← smulRight_inner_sub]; simp only [dirD]; module
  rw [e]
  have h1 := real_inv_sub_le hb ha hd
  have h2 := real_inv_cube_sub_le hb ha ha' hd
  have hT := norm_smulRight_inner_le u u
  have hT1 := norm_smulRight_inner_le (u - w) u
  have hT2 := norm_smulRight_inner_le w (u - w)
  have hid : ‖ContinuousLinearMap.id ℝ E3‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  set δ := ‖u - w‖
  have hδ : 0 ≤ δ := norm_nonneg _
  have t1 : ‖(‖u‖⁻¹ - ‖w‖⁻¹) • ContinuousLinearMap.id ℝ E3‖ ≤ 2 * δ * (‖w‖ ^ 2)⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ (2 * δ * (‖w‖ ^ 2)⁻¹) * 1 := mul_le_mul h1 hid (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  have t2 : ‖((‖u‖ ^ 3)⁻¹ - (‖w‖ ^ 3)⁻¹) • (innerSL ℝ u).smulRight u‖ ≤ 10 * δ * (‖w‖ ^ 2)⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ |(‖u‖ ^ 3)⁻¹ - (‖w‖ ^ 3)⁻¹| * (‖u‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left hT (abs_nonneg _)
      _ = |(‖u‖ ^ 3)⁻¹ - (‖w‖ ^ 3)⁻¹| * ‖u‖ ^ 2 := by ring
      _ ≤ _ := h2
  have t3 : ‖(‖w‖ ^ 3)⁻¹ • ((innerSL ℝ (u - w)).smulRight u + (innerSL ℝ w).smulRight (u - w))‖ ≤
      4 * δ * (‖w‖ ^ 2)⁻¹ := by
    rw [norm_smul, norm_inv, norm_pow, norm_norm]
    have hs := (norm_add_le _ _).trans (add_le_add hT1 hT2)
    calc _ ≤ (‖w‖ ^ 3)⁻¹ * (δ * ‖u‖ + ‖w‖ * δ) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ (‖w‖ ^ 3)⁻¹ * (δ * (3 / 2 * ‖w‖) + ‖w‖ * δ) := by gcongr
      _ = 5 / 2 * δ * (‖w‖ ^ 2)⁻¹ := by field_simp; ring
      _ ≤ 4 * δ * (‖w‖ ^ 2)⁻¹ := by gcongr; norm_num
  have hsub : ∀ P Q R : E3 →L[ℝ] E3, ‖P - Q - R‖ ≤ ‖P‖ + ‖Q‖ + ‖R‖ := fun P Q R =>
    (norm_sub_le _ _).trans (by linarith [norm_sub_le P Q])
  refine (hsub _ _ _).trans ?_
  linarith


/-! ## `P4`: the derivative of the slope -/

/-- The derivative of `p ↦ slope (p.1) (V p)`, at a point where `V = u`, `DV = V'`,
`p.1 + d x₁ = P`. -/
def slopeD (h : ℝ) (P u : E3) (V' : E3 × E3 →L[ℝ] E3) : E3 × E3 →L[ℝ] ℝ :=
  (√h)⁻¹ • ((innerSL ℝ (dir u)).comp (ContinuousLinearMap.fst ℝ E3 E3) +
    (innerSL ℝ P).comp ((dirD u).comp V'))

theorem hasFDerivAt_slope (x₁ : E3) (d h : ℝ) {V : E3 × E3 → E3} {V' : E3 × E3 →L[ℝ] E3}
    {p : E3 × E3} (hV : HasFDerivAt V V' p) (h0 : V p ≠ 0) :
    HasFDerivAt (fun q : E3 × E3 => slope x₁ d h q.1 (V q))
      (slopeD h (p.1 + d • x₁) (V p) V') p := by
  have hP : HasFDerivAt (fun q : E3 × E3 => q.1 + d • x₁) (ContinuousLinearMap.fst ℝ E3 E3) p :=
    hasFDerivAt_fst.add_const _
  have hD : HasFDerivAt (fun q => dir (V q)) ((dirD (V p)).comp V') p :=
    (hasFDerivAt_dir h0).comp p hV
  have hI := (hP.inner ℝ hD).mul_const (√h)⁻¹
  have e : (fun q : E3 × E3 => slope x₁ d h q.1 (V q)) =
      fun q => inner ℝ (q.1 + d • x₁) (dir (V q)) * (√h)⁻¹ := by
    funext q; rw [slope_eq, div_eq_mul_inv]
  rw [e]
  refine hI.congr_fderiv ?_
  ext v <;>
  · simp [slopeD, fderivInnerCLM_apply, real_inner_comm (dir (V p)), inner_add_left,
      real_inner_smul_left]
    ring

/-- `‖fst‖ ≤ 1`, `‖snd - fst‖ ≤ 2` on `E3 × E3`. -/
theorem norm_snd_sub_fst_le :
    ‖ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  linarith [ContinuousLinearMap.norm_snd_le ℝ E3 E3, ContinuousLinearMap.norm_fst_le ℝ E3 E3]

/-- **The slope derivative, size**: `‖D s‖ ≤ (1 + 2 ‖P‖ · 2/‖u‖ · ‖V'‖)/√h`. -/
theorem norm_slopeD_le (h : ℝ) (P u : E3) (V' : E3 × E3 →L[ℝ] E3) :
    ‖slopeD h P u V'‖ ≤ (√h)⁻¹ * (1 + ‖P‖ * (2 * ‖u‖⁻¹) * ‖V'‖) := by
  rw [slopeD, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg h)]
  gcongr
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc _ ≤ 1 * 1 := mul_le_mul ((innerSL_apply_norm ℝ _).le.trans (norm_dir_le u))
          (ContinuousLinearMap.norm_fst_le ℝ E3 E3) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg P)
    exact (ContinuousLinearMap.opNorm_comp_le (dirD u) V').trans
      (mul_le_mul_of_nonneg_right (norm_dirD_le u) (norm_nonneg V'))


/-- **The slope derivative, difference**. -/
theorem norm_slopeD_sub_le (h : ℝ) (P u w : E3) (V' W' : E3 × E3 →L[ℝ] E3) :
    ‖slopeD h P u V' - slopeD h P w W'‖ ≤ (√h)⁻¹ * (‖dir u - dir w‖ +
      ‖P‖ * (‖dirD u - dirD w‖ * ‖V'‖ + ‖dirD w‖ * ‖V' - W'‖)) := by
  have e : slopeD h P u V' - slopeD h P w W' = (√h)⁻¹ •
      ((innerSL ℝ (dir u - dir w)).comp (ContinuousLinearMap.fst ℝ E3 E3) +
        (innerSL ℝ P).comp ((dirD u - dirD w).comp V' + (dirD w).comp (V' - W'))) := by
    ext v <;> simp [slopeD] <;> ring
  rw [e, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg h)]
  gcongr
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm]
    exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_fst_le ℝ E3 E3)
      (norm_nonneg _)).trans_eq (mul_one _)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg P)
    · exact ContinuousLinearMap.opNorm_comp_le _ _
    · exact ContinuousLinearMap.opNorm_comp_le _ _


/-! ## `P4`: the derivative of a sheet -/

/-- The derivative of `q ↦ G(slope q.1 (V q)) (‖V q‖²)⁻¹ j q`, from the values `u = V p`,
`P = p.1 + d x₁`, `Gs = G(s)`, `G's = G'(s)`, `j₀ = j p` and the derivatives `V'`, `J'`. -/
def sheetD (h : ℝ) (P u : E3) (V' : E3 × E3 →L[ℝ] E3) (Gs G's j₀ : ℝ)
    (J' : E3 × E3 →L[ℝ] ℝ) : E3 × E3 →L[ℝ] ℝ :=
  (Gs * (‖u‖ ^ 2)⁻¹) • J' + j₀ • (Gs • (-((‖u‖ ^ 2) ^ 2)⁻¹ • (2 • (innerSL ℝ u).comp V')) +
    (‖u‖ ^ 2)⁻¹ • (G's • slopeD h P u V'))

theorem hasFDerivAt_sheet (x₁ : E3) (d h : ℝ) {G G' : ℝ → ℝ} (hG : ∀ l, HasDerivAt G (G' l) l)
    {V : E3 × E3 → E3} {V' : E3 × E3 →L[ℝ] E3} {j : E3 × E3 → ℝ} {J' : E3 × E3 →L[ℝ] ℝ}
    {p : E3 × E3} (hV : HasFDerivAt V V' p) (h0 : V p ≠ 0) (hj : HasFDerivAt j J' p) :
    HasFDerivAt (fun q : E3 × E3 => G (slope x₁ d h q.1 (V q)) * (‖V q‖ ^ 2)⁻¹ * j q)
      (sheetD h (p.1 + d • x₁) (V p) V' (G (slope x₁ d h p.1 (V p)))
        (G' (slope x₁ d h p.1 (V p))) (j p) J') p := by
  have h1 := (hG _).comp_hasFDerivAt p (hasFDerivAt_slope x₁ d h hV h0)
  have hn : ‖V p‖ ^ 2 ≠ 0 := by positivity
  have h2 := (hasDerivAt_inv hn).comp_hasFDerivAt p hV.norm_sq
  have h3 := (h1.mul h2).mul hj
  refine h3.congr_fderiv ?_
  ext v <;> simp [sheetD]

end MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D
