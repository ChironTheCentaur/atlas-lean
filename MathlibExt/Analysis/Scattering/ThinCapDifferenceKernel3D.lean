/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapDefs3D
public import MathlibExt.Analysis.Scattering.ThinCapUnchartLip3D

/-!
# `A4`: the curved minus flat cap kernel is a small rate kernel (`BR-13`, piece `A4`)

STATUS: DONE. `theorem a4 : A4Statement` (statement in `ThinCapDefs3D`, unchanged) is proved here,
with rate `c = 1/8`, on the standard axioms.

## Notation

`p = z + d x₁`, `Δ = y - z`, `τ = |Δ| / √h`, `s = ⟪p, Δ⟫ / (√h |Δ|)` (flat slope),
`s' = slope z (ψ(z, y))` (curved slope), `G = gaussCut χ`, `ζ = chart h c (O p)`,
`c = (1 + d) ρ - η`, `Z = capZ O x₁ d h c = O⁻¹ ∘ unchart h c - d x₁` (`ThinCapUnchartLip3D`).

## Route

1. Phase (`P1`). `(capDepth z - capDepth y)/h = ζ_z 2 - ζ_y 2 = -(s τ + τ²/2)` exactly
   (`capDepth_sub_div`, `chart_two_sub'`), and `Z (chart (O p)) = z` (`unZ_chart`).
2. Slope error (`P2`). `SmallInvExp` at `ε` gives `|ψ - Δ| ≤ ε |Δ|²`, hence
   `|s' - s| ≤ 2 |p| ε τ` (`slope_err`).
3. Size (`P3`, `pair_size_le`). `h |Ψ| ≤ 19 Q³ (ε + √h)(1 + τ)/τ` for the bracket
   `Ψ = sheet(ψ, J) - sheet(Δ, a)`.
4. Gradient (`P4`, `pair_grad_le`). The kernel is
   `k(ζ, ζ') = θ(Zζ) θ(Zζ') h e^{ζ₂ - ζ'₂} Ψ(Zζ, Zζ')`
   (`capK`); the phase is linear in `ζ`. The naive bound `‖DΨ‖ ‖DZ‖` is too weak (it loses
   `ε/√h`). Instead the exact identity `⟪Zζ + d x₁, DZ v⟫ = h v₂` (`capZ_deriv`) bounds the
   slope derivative in chart directions, `|⟪p, (snd - fst)(L v)⟫| ≤ (2h + |Δ| C √h) ‖v‖`
   (`capZ_pair`, `norm_flat_slopeD_comp_le`), giving
   `h ‖DΨ ∘ L‖ ≤ 1200 Q⁴ (ε + √h)(1 + τ)²(1 + |s|)/τ²`.
5. Bookkeeping (`exp_bookkeeping`, `combine_size`, `combine_grad`). With
   `D = |ζ - ζ'| ≤ τ(1 + |s|) + τ²/2` (`norm_chart_sub_le`) and `|s| ≤ S + τ/8`,
   `e^{-(sτ + τ²/2)} (1 + τ)^m / τ^j ≤ C_S e^{-D/8} / D^j`. If `|s| > S + τ/8` then
   `|s'| > S` too (as `16 Q ε ≤ 1`), so `G` and `G'` vanish at both slopes and so do `Ψ`, `DΨ`.
6. Globalisation (`capK_near`, `capK_eventually_zero`, `a4`). `θ` is a bump, `1` on
   `closedBall x₁ ρ₀`, `0` off `ball x₁ (2ρ₀)` (`exists_capBump`). Where both `Zζ`, `Zζ'` lie in
   `closedBall x₁ (2ρ₀)` the bounds above apply; elsewhere `k` vanishes near the point. Constants:
   `Q = max(1, M, CJ, |a|, 3ρ, 7 + 2/ρ)`, `K = a4Const Q S`, `ε = min(1/(16Q), A/(2K))`,
   `ρ₀ = min(ρ/8, 1, ρ_ε/3, ρJ/3)`, `h₀ = min(1, (A/(2K))², (2 Mθ Q + 1)⁻²)`, so `K(ε + √h) ≤ A`.
   `h₀` depends on `J` only through `ρJ, CJ`.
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
open MathlibExt.Analysis.Scattering.ThinCapUnchartLip3D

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


/-! ## `P4`: the sheet difference in chart directions -/

/-- `sheetD` as a sum of three scaled maps. -/
theorem sheetD_eq (h : ℝ) (P u : E3) (V' : E3 × E3 →L[ℝ] E3) (Gs G's j₀ : ℝ)
    (J' : E3 × E3 →L[ℝ] ℝ) :
    sheetD h P u V' Gs G's j₀ J' = (Gs * (‖u‖ ^ 2)⁻¹) • J' +
      (-(2 * j₀ * Gs * ((‖u‖ ^ 2)⁻¹) ^ 2)) • (innerSL ℝ u).comp V' +
      (j₀ * (‖u‖ ^ 2)⁻¹ * G's) • slopeD h P u V' := by
  ext v <;> simp [sheetD] <;> ring

/-- **The flat slope derivative in chart directions**, using the structure
`|⟪P, (snd - fst)(L v)⟫| ≤ β ‖v‖` (for the chart, `β = h(2 + ...)`). -/
theorem norm_flat_slopeD_comp_le (h : ℝ) (P : E3) {w : E3} (hw : w ≠ 0)
    (L : E3 × E3 →L[ℝ] E3 × E3) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ∀ v, |inner ℝ P ((ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3)
      (L v))| ≤ β * ‖v‖) :
    ‖(slopeD h P w (ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3)).comp L‖ ≤
      (√h)⁻¹ * (‖L‖ + (β + 2 * |inner ℝ P (dir w)| * ‖L‖) / ‖w‖) := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  set x := (ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3) (L v)
  have hx : ‖x‖ ≤ 2 * (‖L‖ * ‖v‖) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul norm_snd_sub_fst_le (L.le_opNorm v) (norm_nonneg _) zero_le_two
  have e : (slopeD h P w (ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3)).comp
      L v = (√h)⁻¹ * (inner ℝ (dir w) (L v).1 +
        ‖w‖⁻¹ * (inner ℝ P x - inner ℝ (dir w) x * inner ℝ P (dir w))) := by
    simp only [ContinuousLinearMap.comp_apply, slopeD, dirD, x, dir]
    simp [inner_sub_right, inner_smul_right, inner_smul_left]
    field_simp
    ring
  rw [e, norm_mul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg h), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : |inner ℝ (dir w) (L v).1| ≤ ‖L‖ * ‖v‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖dir w‖ * ‖(L v).1‖ ≤ 1 * ‖L v‖ :=
          mul_le_mul (norm_dir_le w) (norm_fst_le _) (norm_nonneg _) zero_le_one
      _ ≤ ‖L‖ * ‖v‖ := by rw [one_mul]; exact L.le_opNorm v
  have h2 : |inner ℝ (dir w) x| ≤ 2 * (‖L‖ * ‖v‖) :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (norm_dir_le w) hx (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have h3 : |‖w‖⁻¹ * (inner ℝ P x - inner ℝ (dir w) x * inner ℝ P (dir w))| ≤
      (β + 2 * |inner ℝ P (dir w)| * ‖L‖) / ‖w‖ * ‖v‖ := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hn), inv_mul_eq_div, div_mul_eq_mul_div]
    gcongr
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    nlinarith [hβ v, abs_nonneg (inner ℝ P (dir w)), norm_nonneg v, norm_nonneg L]
  calc |inner ℝ (dir w) (L v).1 + ‖w‖⁻¹ * (inner ℝ P x - inner ℝ (dir w) x * inner ℝ P (dir w))|
      ≤ ‖L‖ * ‖v‖ + (β + 2 * |inner ℝ P (dir w)| * ‖L‖) / ‖w‖ * ‖v‖ :=
        (abs_add_le _ _).trans (add_le_add h1 h3)
    _ = (‖L‖ + (β + 2 * |inner ℝ P (dir w)| * ‖L‖) / ‖w‖) * ‖v‖ := by ring


local notation "W'" => (ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3)

/-- **The curved minus flat sheet derivative in chart directions `L`**, raw form. -/
theorem norm_sheetD_sub_comp_le {h ε CJ M σ lam β a j₀ Gs Gs' G's G's' : ℝ} {P u w : E3}
    {V' : E3 × E3 →L[ℝ] E3} {J' : E3 × E3 →L[ℝ] ℝ} (L : E3 × E3 →L[ℝ] E3 × E3)
    (hw : w ≠ 0) (hu : ‖u - w‖ ≤ ε * ‖w‖ ^ 2) (hε : ε * ‖w‖ ≤ 1 / 2)
    (hV : ‖V' - W'‖ ≤ ε * ‖w‖) (hJ : |j₀ - a| ≤ CJ * ‖w‖) (hJ' : ‖J'‖ ≤ CJ)
    (hG1' : |Gs'| ≤ 1) (hG1 : |Gs| ≤ 1) (hM' : |G's'| ≤ M) (hσ : 0 ≤ σ)
    (hGd : |Gs' - Gs| ≤ M * σ) (hGd' : |G's' - G's| ≤ M * σ) (hL : ‖L‖ ≤ lam) (hβ0 : 0 ≤ β)
    (hβ : ∀ v, |inner ℝ P (W' (L v))| ≤ β * ‖v‖) :
    ‖(sheetD h P u V' Gs' G's' j₀ J' - sheetD h P w W' Gs G's a 0).comp L‖ ≤
      4 * (‖w‖ ^ 2)⁻¹ * CJ * lam +
      2 * ((‖w‖ ^ 2)⁻¹) ^ 2 * (16 * CJ * ‖w‖ + 16 * |a| * M * σ + 50 * |a| * ε * ‖w‖) *
        (9 / 2 * ‖w‖ * lam) +
      2 * |a| * ((‖w‖ ^ 2)⁻¹) ^ 2 * (4 * ε * ‖w‖ ^ 2 * lam) +
      (‖w‖ ^ 2)⁻¹ * (4 * M * CJ * ‖w‖ + 10 * M * |a| * ε * ‖w‖ + M * |a| * σ) *
        ((√h)⁻¹ * (lam + (β + 2 * |inner ℝ P (dir w)| * lam) / ‖w‖)) +
      4 * (‖w‖ ^ 2)⁻¹ * M * (|a| + CJ * ‖w‖) *
        ((√h)⁻¹ * (2 * ε * ‖w‖ + 50 * ‖P‖ * ε) * lam) := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  obtain ⟨hi4, hierr⟩ := inv_norm_sq_err hw hu hε
  set n := ‖w‖ with hn_def
  set i := (n ^ 2)⁻¹ with hi_def
  set i' := (‖u‖ ^ 2)⁻¹ with hi'_def
  have hi : 0 < i := by positivity
  have hi' : 0 ≤ i' := by positivity
  have hCJ : 0 ≤ CJ := (norm_nonneg _).trans hJ'
  have hM : 0 ≤ M := (abs_nonneg _).trans hM'
  have hε0 : 0 ≤ ε := by
    have := (norm_nonneg _).trans hu
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have hlam : 0 ≤ lam := (norm_nonneg _).trans hL
  have huw : ‖u - w‖ ≤ n / 2 := by
    calc ‖u - w‖ ≤ ε * n ^ 2 := hu
      _ = (ε * n) * n := by ring
      _ ≤ 1 / 2 * n := by gcongr
      _ = n / 2 := by ring
  have hun : ‖u‖ ≤ 3 / 2 * n := by have := norm_le_insert' u w; linarith
  have hV3 : ‖V'‖ ≤ 3 := by
    have := norm_le_insert' V' W'
    have := norm_snd_sub_fst_le
    linarith
  have hj₀ : |j₀| ≤ |a| + CJ * n := by have := abs_sub_abs_le_abs_sub j₀ a; linarith
  -- the decomposition
  set X' := (innerSL ℝ u).comp V'
  set X := (innerSL ℝ w).comp W'
  set Y' := slopeD h P u V'
  set Y := slopeD h P w W'
  set c' := 2 * j₀ * Gs' * i' ^ 2
  set c := 2 * a * Gs * i ^ 2
  set k := j₀ * i' * G's' - a * i * G's
  have e : sheetD h P u V' Gs' G's' j₀ J' - sheetD h P w W' Gs G's a 0 =
      (Gs' * i') • J' + (c - c') • X' + c • (X - X') + k • Y + (j₀ * i' * G's') • (Y' - Y) := by
    rw [sheetD_eq, sheetD_eq]
    simp only [X', X, Y', Y, c', c, k, i', i, hn_def]
    ext v <;> simp <;> ring
  rw [e]
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp]
  -- the five pieces
  have b1 : ‖(Gs' * i') • J'.comp L‖ ≤ 4 * i * CJ * lam := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hi']
    have := (J'.opNorm_comp_le L).trans (mul_le_mul hJ' hL (norm_nonneg _) hCJ)
    calc |Gs'| * i' * ‖J'.comp L‖ ≤ 1 * (4 * i) * (CJ * lam) := by gcongr
      _ = _ := by ring
  have hX' : ‖X'‖ ≤ 9 / 2 * n := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm]
    calc ‖u‖ * ‖V'‖ ≤ 3 / 2 * n * 3 := by gcongr
      _ = 9 / 2 * n := by ring
  have hXX : ‖X - X'‖ ≤ 4 * ε * n ^ 2 := by
    have e2 : X' - X = (innerSL ℝ (u - w)).comp V' + (innerSL ℝ w).comp (V' - W') := by
      simp only [X', X]; ext v <;> simp
    rw [norm_sub_rev, e2]
    refine (norm_add_le _ _).trans ?_
    have t1 := ContinuousLinearMap.opNorm_comp_le (innerSL ℝ (u - w)) V'
    have t2 := ContinuousLinearMap.opNorm_comp_le (innerSL ℝ w) (V' - W')
    rw [innerSL_apply_norm] at t1 t2
    calc _ ≤ ‖u - w‖ * ‖V'‖ + ‖w‖ * ‖V' - W'‖ := add_le_add t1 t2
      _ ≤ ε * n ^ 2 * 3 + n * (ε * n) := by gcongr
      _ = 4 * ε * n ^ 2 := by ring
  have hii : |i' ^ 2 - i ^ 2| ≤ 50 * ε * n * i ^ 2 := by
    have : i' ^ 2 - i ^ 2 = (i' - i) * (i' + i) := by ring
    rw [this, abs_mul, abs_of_nonneg (by positivity : 0 ≤ i' + i)]
    calc |i' - i| * (i' + i) ≤ (10 * ε * n * i) * (5 * i) :=
          mul_le_mul hierr (by linarith) (by positivity) ((abs_nonneg _).trans hierr)
      _ = 50 * ε * n * i ^ 2 := by ring
  have hi'2 : i' ^ 2 ≤ 16 * i ^ 2 := by nlinarith
  have hcc : |c - c'| ≤ 2 * i ^ 2 * (16 * CJ * n + 16 * |a| * M * σ + 50 * |a| * ε * n) := by
    have e3 : c - c' = -2 * ((j₀ - a) * Gs' * i' ^ 2 + a * (Gs' - Gs) * i' ^ 2 +
        a * Gs * (i' ^ 2 - i ^ 2)) := by simp only [c, c']; ring
    rw [e3, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    have q1 : |(j₀ - a) * Gs' * i' ^ 2| ≤ CJ * n * 1 * (16 * i ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ i' ^ 2)]; gcongr
    have q2 : |a * (Gs' - Gs) * i' ^ 2| ≤ |a| * (M * σ) * (16 * i ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ i' ^ 2)]; gcongr
    have q3 : |a * Gs * (i' ^ 2 - i ^ 2)| ≤ |a| * 1 * (50 * ε * n * i ^ 2) := by
      rw [abs_mul, abs_mul]; gcongr
    have := abs_add_three ((j₀ - a) * Gs' * i' ^ 2) (a * (Gs' - Gs) * i' ^ 2)
      (a * Gs * (i' ^ 2 - i ^ 2))
    have : 2 * |(j₀ - a) * Gs' * i' ^ 2 + a * (Gs' - Gs) * i' ^ 2 + a * Gs * (i' ^ 2 - i ^ 2)| ≤
        2 * (CJ * n * 1 * (16 * i ^ 2) + |a| * (M * σ) * (16 * i ^ 2) +
          |a| * 1 * (50 * ε * n * i ^ 2)) := by linarith
    refine this.trans (le_of_eq ?_); ring
  have b2 : ‖(c - c') • X'.comp L‖ ≤
      2 * i ^ 2 * (16 * CJ * n + 16 * |a| * M * σ + 50 * |a| * ε * n) * (9 / 2 * n * lam) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hcc ((X'.opNorm_comp_le L).trans (mul_le_mul hX' hL (norm_nonneg _)
      (by positivity))) (norm_nonneg _) (by positivity)
  have b3 : ‖c • (X - X').comp L‖ ≤ 2 * |a| * i ^ 2 * (4 * ε * n ^ 2 * lam) := by
    rw [norm_smul, Real.norm_eq_abs]
    have hc : |c| ≤ 2 * |a| * i ^ 2 := by
      simp only [c]; rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ i ^ 2)]
      calc |(2 : ℝ)| * |a| * |Gs| * i ^ 2 = 2 * |a| * |Gs| * i ^ 2 := by norm_num
        _ ≤ 2 * |a| * 1 * i ^ 2 := by gcongr
        _ = _ := by ring
    exact mul_le_mul hc (((X - X').opNorm_comp_le L).trans (mul_le_mul hXX hL (norm_nonneg _)
      (by positivity))) (norm_nonneg _) (by positivity)
  have hk : |k| ≤ i * (4 * M * CJ * n + 10 * M * |a| * ε * n + M * |a| * σ) := by
    have e4 : k = (j₀ - a) * i' * G's' + a * (i' - i) * G's' + a * i * (G's' - G's) := by
      simp only [k]; ring
    rw [e4]
    have q1 : |(j₀ - a) * i' * G's'| ≤ CJ * n * (4 * i) * M := by
      rw [abs_mul, abs_mul, abs_of_nonneg hi']; gcongr
    have q2 : |a * (i' - i) * G's'| ≤ |a| * (10 * ε * n * i) * M := by
      rw [abs_mul, abs_mul]; gcongr
    have q3 : |a * i * (G's' - G's)| ≤ |a| * i * (M * σ) := by
      rw [abs_mul, abs_mul, abs_of_pos hi]; gcongr
    have := abs_add_three ((j₀ - a) * i' * G's') (a * (i' - i) * G's') (a * i * (G's' - G's))
    have : |(j₀ - a) * i' * G's' + a * (i' - i) * G's' + a * i * (G's' - G's)| ≤
        CJ * n * (4 * i) * M + |a| * (10 * ε * n * i) * M + |a| * i * (M * σ) := by linarith
    refine this.trans (le_of_eq ?_); ring
  have b4 : ‖k • Y.comp L‖ ≤ i * (4 * M * CJ * n + 10 * M * |a| * ε * n + M * |a| * σ) *
      ((√h)⁻¹ * (lam + (β + 2 * |inner ℝ P (dir w)| * lam) / n)) := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul hk ((norm_flat_slopeD_comp_le h P hw L hβ0 hβ).trans ?_) (norm_nonneg _)
      (by positivity)
    gcongr
  have hYY : ‖Y' - Y‖ ≤ (√h)⁻¹ * (2 * ε * n + 50 * ‖P‖ * ε) := by
    refine (norm_slopeD_sub_le h P u w V' W').trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have d1 : ‖dir u - dir w‖ ≤ 2 * ε * n := by
      rw [norm_sub_rev]
      refine (norm_dir_sub_le hw u).trans ?_
      rw [div_le_iff₀ hn, norm_sub_rev]
      calc 2 * ‖u - w‖ ≤ 2 * (ε * n ^ 2) := by gcongr
        _ = 2 * ε * n * n := by ring
    have d2 : ‖dirD u - dirD w‖ ≤ 16 * ε := by
      refine (norm_dirD_sub_le hw huw).trans ?_
      calc 16 * ‖u - w‖ * i ≤ 16 * (ε * n ^ 2) * i := by gcongr
        _ = 16 * ε * (n ^ 2 * i) := by ring
        _ = 16 * ε := by rw [hi_def, mul_inv_cancel₀ (by positivity), mul_one]
    have d3 : ‖dirD w‖ * ‖V' - W'‖ ≤ 2 * ε := by
      calc ‖dirD w‖ * ‖V' - W'‖ ≤ 2 * n⁻¹ * (ε * n) :=
            mul_le_mul (norm_dirD_le w) hV (norm_nonneg _) (by positivity)
        _ = 2 * ε * (n * n⁻¹) := by ring
        _ = 2 * ε := by rw [mul_inv_cancel₀ hn.ne', mul_one]
    have : ‖dirD u - dirD w‖ * ‖V'‖ ≤ 16 * ε * 3 :=
      mul_le_mul d2 hV3 (norm_nonneg _) (by positivity)
    have hP := norm_nonneg P
    calc ‖dir u - dir w‖ + ‖P‖ * (‖dirD u - dirD w‖ * ‖V'‖ + ‖dirD w‖ * ‖V' - W'‖)
        ≤ 2 * ε * n + ‖P‖ * (16 * ε * 3 + 2 * ε) := by gcongr
      _ = 2 * ε * n + 50 * ‖P‖ * ε := by ring
  have b5 : ‖(j₀ * i' * G's') • (Y' - Y).comp L‖ ≤
      4 * i * M * (|a| + CJ * n) * ((√h)⁻¹ * (2 * ε * n + 50 * ‖P‖ * ε) * lam) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hi']
    have := ((Y' - Y).opNorm_comp_le L).trans (mul_le_mul hYY hL (norm_nonneg _)
      (by positivity))
    calc |j₀| * i' * |G's'| * ‖(Y' - Y).comp L‖ ≤ (|a| + CJ * n) * (4 * i) * M *
          ((√h)⁻¹ * (2 * ε * n + 50 * ‖P‖ * ε) * lam) := by gcongr
      _ = _ := by ring
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) b3)) b4))
    b5) |>.trans (le_of_eq ?_)
  simp only [hi_def, hn_def]


/-! ## The slope cut-off `G = gaussCut χ` -/

theorem contDiff_gaussCut {χ : ℝ → ℝ} {S : ℝ} (hχ : SlopeCut χ S) : ContDiff ℝ 2 (gaussCut χ) := by
  unfold gaussCut
  exact (Real.contDiff_exp.comp (contDiff_id.pow 2).neg).mul hχ.smooth

theorem gaussCut_eq_zero {χ : ℝ → ℝ} {S : ℝ} (hχ : SlopeCut χ S) {l : ℝ} (hl : S ≤ |l|) :
    gaussCut χ l = 0 := by
  simp [gaussCut, hχ.zero l hl]

theorem hasCompactSupport_gaussCut {χ : ℝ → ℝ} {S : ℝ} (hχ : SlopeCut χ S) :
    HasCompactSupport (gaussCut χ) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -S) (b := S)) fun l hl => ?_
  refine gaussCut_eq_zero hχ ?_
  simp only [mem_Icc, not_and_or, not_le] at hl
  rcases hl with hl | hl
  · rw [abs_of_neg (by linarith [hχ.pos])]; linarith
  · rw [abs_of_pos (by linarith [hχ.pos])]; linarith

/-- **Bounds on the slope cut-off**: `|G| ≤ 1`, and `G`, `G'` bounded by `M` and `M`-Lipschitz;
`G = G' = 0` for `|l| > S`. -/
theorem gaussCut_bounds {χ : ℝ → ℝ} {S : ℝ} (hχ : SlopeCut χ S) :
    ∃ M, 1 ≤ M ∧ (∀ l, HasDerivAt (gaussCut χ) (deriv (gaussCut χ) l) l) ∧
      (∀ l, |gaussCut χ l| ≤ 1) ∧ (∀ l, |deriv (gaussCut χ) l| ≤ M) ∧
      (∀ l l', |gaussCut χ l - gaussCut χ l'| ≤ M * |l - l'|) ∧
      (∀ l l', |deriv (gaussCut χ) l - deriv (gaussCut χ) l'| ≤ M * |l - l'|) ∧
      (∀ l, S < |l| → gaussCut χ l = 0 ∧ deriv (gaussCut χ) l = 0) := by
  have hG := contDiff_gaussCut hχ
  have hc := hasCompactSupport_gaussCut hχ
  have hd : Differentiable ℝ (gaussCut χ) := hG.differentiable (by norm_num)
  have hG1 : ContDiff ℝ 1 (deriv (gaussCut χ)) := by
    have := hG.iterate_deriv' 1 1; simpa using this
  have hd' : Differentiable ℝ (deriv (gaussCut χ)) := hG1.differentiable (by norm_num)
  obtain ⟨M1, hM1⟩ := hG1.continuous.bounded_above_of_compact_support hc.deriv
  obtain ⟨M2, hM2⟩ := (hG1.continuous_deriv (by norm_num)).bounded_above_of_compact_support
    hc.deriv.deriv
  refine ⟨max 1 (max M1 M2), le_max_left _ _, fun l => (hd l).hasDerivAt, fun l => ?_,
    fun l => ?_, fun l l' => ?_, fun l l' => ?_, fun l hl => ?_⟩
  · simpa [Real.norm_eq_abs] using abs_gaussCut_le (fun l => (hχ.mem l).1) (fun l => (hχ.mem l).2) l
  · exact (hM1 l).trans (le_max_of_le_right (le_max_left _ _))
  · have := Convex.norm_image_sub_le_of_norm_deriv_le (f := gaussCut χ) (s := univ)
      (C := max 1 (max M1 M2))
      (fun x _ => hd x) (fun x _ => (hM1 x).trans (le_max_of_le_right (le_max_left M1 M2)))
      convex_univ (mem_univ l') (mem_univ l)
    simpa [Real.norm_eq_abs] using this
  · have := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv (gaussCut χ)) (s := univ)
      (C := max 1 (max M1 M2))
      (fun x _ => hd' x) (fun x _ => (hM2 x).trans (le_max_of_le_right (le_max_right M1 M2)))
      convex_univ (mem_univ l') (mem_univ l)
    simpa [Real.norm_eq_abs] using this
  · have hev : gaussCut χ =ᶠ[𝓝 l] fun _ => 0 := by
      have ho : IsOpen {l' : ℝ | S < |l'|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [ho.mem_nhds hl] with l' hl' using gaussCut_eq_zero hχ hl'.le
    exact ⟨gaussCut_eq_zero hχ hl.le, by rw [hev.deriv_eq]; simp⟩


/-! ## `P3`: the exponent, rate `1/8` -/

/-- **Exponential bookkeeping**: with `|s| ≤ S + τ/8` and `D ≤ τ(1 + |s|) + τ²/2`,
`e^{-(sτ + τ²/2)} (1 + τ)^m / τ^j ≤ (1 + S)^j e^{(2S + 1 + m + j)²} e^{-D/8} / D^j`. -/
theorem exp_bookkeeping {τ S s D : ℝ} (hτ : 0 < τ) (hS : 0 ≤ S) (hs : |s| ≤ S + τ / 8)
    (hD0 : 0 < D) (hD : D ≤ τ * (1 + |s|) + τ ^ 2 / 2) (m j : ℕ) :
    rexp (-(s * τ + τ ^ 2 / 2)) * (1 + τ) ^ m / τ ^ j ≤
      (1 + S) ^ j * rexp ((2 * S + 1 + m + j) ^ 2) * (rexp (-(D / 8)) / D ^ j) := by
  have hDτ : D ≤ τ * ((1 + S) * (1 + τ)) := by
    calc D ≤ τ * (1 + |s|) + τ ^ 2 / 2 := hD
      _ ≤ τ * (1 + (S + τ / 8)) + τ ^ 2 / 2 := by gcongr
      _ ≤ τ * ((1 + S) * (1 + τ)) := by nlinarith [mul_nonneg hS hτ.le]
  have hinv : (τ ^ j)⁻¹ ≤ ((1 + S) * (1 + τ)) ^ j / D ^ j := by
    have h1 : τ⁻¹ ≤ (1 + S) * (1 + τ) / D := by
      rw [le_div_iff₀ hD0]
      calc τ⁻¹ * D ≤ τ⁻¹ * (τ * ((1 + S) * (1 + τ))) := by gcongr
        _ = (1 + S) * (1 + τ) := by field_simp
    rw [← div_pow, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) h1 j
  have hexp : -(s * τ + τ ^ 2 / 2) + D / 8 ≤ (2 * S + 1 + 0) * τ - τ ^ 2 / 4 := by
    have h1 : -(s * τ) ≤ (S + τ / 8) * τ := by
      have := neg_abs_le s
      have : -s ≤ S + τ / 8 := by linarith
      nlinarith
    have h2 : D ≤ τ * (1 + (S + τ / 8)) + τ ^ 2 / 2 := hD.trans (by gcongr)
    nlinarith [mul_nonneg hS hτ.le]
  have hg := poly_mul_gauss_le (2 * S + 1 + 0) (m + j) hτ.le
  push_cast at hg
  have key : rexp (-(s * τ + τ ^ 2 / 2)) * rexp (D / 8) ≤
      rexp ((2 * S + 1 + 0) * τ - τ ^ 2 / 4) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 hexp
  have hED : rexp (-(D / 8)) * rexp (D / 8) = 1 := by rw [← Real.exp_add]; simp
  rw [div_eq_mul_inv]
  calc rexp (-(s * τ + τ ^ 2 / 2)) * (1 + τ) ^ m * (τ ^ j)⁻¹
      ≤ rexp (-(s * τ + τ ^ 2 / 2)) * (1 + τ) ^ m * (((1 + S) * (1 + τ)) ^ j / D ^ j) := by
        gcongr
    _ = (1 + S) ^ j * ((1 + τ) ^ (m + j) * (rexp (-(s * τ + τ ^ 2 / 2)) * rexp (D / 8))) *
          (rexp (-(D / 8)) / D ^ j) := by
        rw [mul_pow, pow_add]
        field_simp
        rw [mul_comm, hED]
    _ ≤ (1 + S) ^ j * ((1 + τ) ^ (m + j) * rexp ((2 * S + 1 + 0) * τ - τ ^ 2 / 4)) *
          (rexp (-(D / 8)) / D ^ j) := by gcongr
    _ ≤ (1 + S) ^ j * rexp ((2 * S + 1 + 0 + (m + j)) ^ 2) * (rexp (-(D / 8)) / D ^ j) := by
        gcongr
    _ = _ := by ring_nf


theorem raw_grad_f1 {r τ ε CJ a CZ Q s : ℝ} (hr : 0 < r) (hτ : 0 < τ) (hε : 0 ≤ ε) (hQ : 1 ≤ Q)
    (hCJ : 0 ≤ CJ) (hCJQ : CJ ≤ Q) (hCZ : 0 ≤ CZ) (hCZQ : CZ ≤ Q) :
    4 * CJ * CZ * r ≤ 4 * Q ^ 4 * ((ε + r) * (1 + τ) ^ 2 * (1 + |s|)) := by
  have ha : 0 ≤ |a| := abs_nonneg a
  have hs : 0 ≤ |s| := abs_nonneg s
  have hQ0 : 0 ≤ Q := by linarith
  have hτ1 : 1 ≤ (1 + τ) ^ 2 := by nlinarith
  have hs1 : 1 ≤ 1 + |s| := by linarith
  have hQ2 : Q ^ 2 ≤ Q ^ 4 := pow_le_pow_right₀ hQ (by norm_num)
  set E := (ε + r) * (1 + τ) ^ 2 * (1 + |s|) with hE
  have hE1 : ε + r ≤ E := by
    rw [hE]; nlinarith [mul_le_mul hτ1 hs1 zero_le_one (by positivity), add_nonneg hε hr.le]
  have hE0 : 0 ≤ ε + r := by linarith
  have hEr : r ≤ E := by linarith
  have hEε : ε ≤ E := by linarith
  have hQQ : ∀ x y : ℝ, 0 ≤ x → x ≤ Q → 0 ≤ y → y ≤ Q → x * y ≤ Q ^ 2 := fun x y hx hxQ hy hyQ => by
    calc x * y ≤ Q * Q := mul_le_mul hxQ hyQ hy hQ0
      _ = Q ^ 2 := by ring
  have hQQQ : ∀ x y z : ℝ, 0 ≤ x → x ≤ Q → 0 ≤ y → y ≤ Q → 0 ≤ z → z ≤ Q → x * y * z ≤ Q ^ 3 :=
    fun x y z hx hxQ hy hyQ hz hzQ => by
      calc x * y * z ≤ Q * Q * Q := mul_le_mul (mul_le_mul hxQ hyQ hy hQ0) hzQ hz (by positivity)
        _ = Q ^ 3 := by ring
  have h1 := hQQ CJ CZ hCJ hCJQ hCZ hCZQ
  calc 4 * CJ * CZ * r = 4 * ((CJ * CZ) * r) := by ring
    _ ≤ 4 * (Q ^ 4 * E) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact mul_le_mul (h1.trans hQ2) hEr hr.le (by positivity)
    _ = 4 * Q ^ 4 * E := by ring

theorem raw_grad_f2 {r τ ε CJ M a p CZ Q s : ℝ} (hr : 0 < r) (hτ : 0 < τ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hQ : 1 ≤ Q) (hCJ : 0 ≤ CJ) (hCJQ : CJ ≤ Q) (hM : 0 ≤ M) (hMQ : M ≤ Q) (haQ : |a| ≤ Q)
    (hp : 0 ≤ p) (hpQ : p ≤ Q) (hCZQ : CZ ≤ Q) :
    9 * CZ * (16 * CJ * r + 32 * |a| * M * p * ε + 50 * |a| * ε * r) ≤
      882 * Q ^ 4 * ((ε + r) * (1 + τ) ^ 2 * (1 + |s|)) := by
  have ha : 0 ≤ |a| := abs_nonneg a
  have hs : 0 ≤ |s| := abs_nonneg s
  have hQ0 : 0 ≤ Q := by linarith
  have hτ1 : 1 ≤ (1 + τ) ^ 2 := by nlinarith
  have hs1 : 1 ≤ 1 + |s| := by linarith
  have hQ2 : Q ^ 2 ≤ Q ^ 4 := pow_le_pow_right₀ hQ (by norm_num)
  set E := (ε + r) * (1 + τ) ^ 2 * (1 + |s|) with hE
  have hE1 : ε + r ≤ E := by
    rw [hE]; nlinarith [mul_le_mul hτ1 hs1 zero_le_one (by positivity), add_nonneg hε hr.le]
  have hE0 : 0 ≤ ε + r := by linarith
  have hEr : r ≤ E := by linarith
  have hEε : ε ≤ E := by linarith
  have hQQ : ∀ x y : ℝ, 0 ≤ x → x ≤ Q → 0 ≤ y → y ≤ Q → x * y ≤ Q ^ 2 := fun x y hx hxQ hy hyQ => by
    calc x * y ≤ Q * Q := mul_le_mul hxQ hyQ hy hQ0
      _ = Q ^ 2 := by ring
  have hQQQ : ∀ x y z : ℝ, 0 ≤ x → x ≤ Q → 0 ≤ y → y ≤ Q → 0 ≤ z → z ≤ Q → x * y * z ≤ Q ^ 3 :=
    fun x y z hx hxQ hy hyQ hz hzQ => by
      calc x * y * z ≤ Q * Q * Q := mul_le_mul (mul_le_mul hxQ hyQ hy hQ0) hzQ hz (by positivity)
        _ = Q ^ 3 := by ring
  have g1 : CJ * r ≤ Q * E := mul_le_mul hCJQ hEr hr.le hQ0
  have g2 : |a| * M * p * ε ≤ Q ^ 3 * E :=
    mul_le_mul (hQQQ _ _ _ ha haQ hM hMQ hp hpQ) hEε hε (by positivity)
  have g3 : |a| * ε * r ≤ Q * E := by
    calc |a| * ε * r ≤ Q * 1 * E := mul_le_mul (mul_le_mul haQ hε1 hε hQ0) hEr hr.le
          (by positivity)
      _ = Q * E := by ring
  have hQ13 : Q ≤ Q ^ 3 := by
    have := pow_le_pow_right₀ hQ (show 1 ≤ 3 by norm_num); rwa [pow_one] at this
  have hE0' : 0 ≤ E := hE0.trans hE1
  have hQE : Q * E ≤ Q ^ 3 * E := mul_le_mul_of_nonneg_right hQ13 hE0'
  have : 16 * CJ * r + 32 * |a| * M * p * ε + 50 * |a| * ε * r ≤ 98 * (Q ^ 3 * E) := by
    linarith
  calc 9 * CZ * (16 * CJ * r + 32 * |a| * M * p * ε + 50 * |a| * ε * r)
      ≤ 9 * Q * (98 * (Q ^ 3 * E)) :=
        mul_le_mul (by linarith) this (by positivity) (by positivity)
    _ = 882 * Q ^ 4 * E := by ring

theorem raw_grad_f3 {r τ ε a CZ Q s : ℝ} (hr : 0 < r) (hτ : 0 < τ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hQ : 1 ≤ Q) (haQ : |a| ≤ Q) (hCZ : 0 ≤ CZ) (hCZQ : CZ ≤ Q) :
    8 * |a| * ε * CZ * r ≤ 8 * Q ^ 4 * ((ε + r) * (1 + τ) ^ 2 * (1 + |s|)) := by
  have ha : 0 ≤ |a| := abs_nonneg a
  have hs : 0 ≤ |s| := abs_nonneg s
  have hQ0 : 0 ≤ Q := by linarith
  have hτ1 : 1 ≤ (1 + τ) ^ 2 := by nlinarith
  have hs1 : 1 ≤ 1 + |s| := by linarith
  have hQ2 : Q ^ 2 ≤ Q ^ 4 := pow_le_pow_right₀ hQ (by norm_num)
  set E := (ε + r) * (1 + τ) ^ 2 * (1 + |s|) with hE
  have hE1 : ε + r ≤ E := by
    rw [hE]; nlinarith [mul_le_mul hτ1 hs1 zero_le_one (by positivity), add_nonneg hε hr.le]
  have hE0 : 0 ≤ ε + r := by linarith
  have hEr : r ≤ E := by linarith
  have hEε : ε ≤ E := by linarith
  have hQQ : ∀ x y : ℝ, 0 ≤ x → x ≤ Q → 0 ≤ y → y ≤ Q → x * y ≤ Q ^ 2 := fun x y hx hxQ hy hyQ => by
    calc x * y ≤ Q * Q := mul_le_mul hxQ hyQ hy hQ0
      _ = Q ^ 2 := by ring
  have hQQQ : ∀ x y z : ℝ, 0 ≤ x → x ≤ Q → 0 ≤ y → y ≤ Q → 0 ≤ z → z ≤ Q → x * y * z ≤ Q ^ 3 :=
    fun x y z hx hxQ hy hyQ hz hzQ => by
      calc x * y * z ≤ Q * Q * Q := mul_le_mul (mul_le_mul hxQ hyQ hy hQ0) hzQ hz (by positivity)
        _ = Q ^ 3 := by ring
  have h1 := hQQ _ _ ha haQ hCZ hCZQ
  have h2 : ε * r ≤ E := (mul_le_of_le_one_left hr.le hε1).trans hEr
  calc 8 * |a| * ε * CZ * r = 8 * ((|a| * CZ) * (ε * r)) := by ring
    _ ≤ 8 * (Q ^ 4 * E) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact mul_le_mul (h1.trans hQ2) h2 (by positivity) (by positivity)
    _ = 8 * Q ^ 4 * E := by ring

theorem raw_grad_f4 {r τ ε CJ M a p CZ Q s : ℝ} (hr : 0 < r) (hτ : 0 < τ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hQ : 1 ≤ Q) (hCJ : 0 ≤ CJ) (hCJQ : CJ ≤ Q) (hM : 0 ≤ M) (hMQ : M ≤ Q) (haQ : |a| ≤ Q)
    (hp : 0 ≤ p) (hpQ : p ≤ Q) (hCZ : 0 ≤ CZ) (hCZQ : CZ ≤ Q) :
    (4 * M * CJ * r + 10 * M * |a| * ε * r + 2 * M * |a| * p * ε) *
      (2 * CZ * τ + 2 + 2 * |s| * CZ) ≤ 32 * Q ^ 4 * ((ε + r) * (1 + τ) ^ 2 * (1 + |s|)) := by
  have ha : 0 ≤ |a| := abs_nonneg a
  have hs : 0 ≤ |s| := abs_nonneg s
  have hQ0 : 0 ≤ Q := by linarith
  have hτ1 : 1 ≤ (1 + τ) ^ 2 := by nlinarith
  have hs1 : 1 ≤ 1 + |s| := by linarith
  have hQ2 : Q ^ 2 ≤ Q ^ 4 := pow_le_pow_right₀ hQ (by norm_num)
  set E := (ε + r) * (1 + τ) ^ 2 * (1 + |s|) with hE
  have hE1 : ε + r ≤ E := by
    rw [hE]; nlinarith [mul_le_mul hτ1 hs1 zero_le_one (by positivity), add_nonneg hε hr.le]
  have hE0 : 0 ≤ ε + r := by linarith
  have hEr : r ≤ E := by linarith
  have hEε : ε ≤ E := by linarith
  have hQQ : ∀ x y : ℝ, 0 ≤ x → x ≤ Q → 0 ≤ y → y ≤ Q → x * y ≤ Q ^ 2 := fun x y hx hxQ hy hyQ => by
    calc x * y ≤ Q * Q := mul_le_mul hxQ hyQ hy hQ0
      _ = Q ^ 2 := by ring
  have hQQQ : ∀ x y z : ℝ, 0 ≤ x → x ≤ Q → 0 ≤ y → y ≤ Q → 0 ≤ z → z ≤ Q → x * y * z ≤ Q ^ 3 :=
    fun x y z hx hxQ hy hyQ hz hzQ => by
      calc x * y * z ≤ Q * Q * Q := mul_le_mul (mul_le_mul hxQ hyQ hy hQ0) hzQ hz (by positivity)
        _ = Q ^ 3 := by ring
  have g1 : 4 * M * CJ * r + 10 * M * |a| * ε * r + 2 * M * |a| * p * ε ≤
      16 * Q ^ 3 * (ε + r) := by
    have hQ23 : Q ^ 2 ≤ Q ^ 3 := pow_le_pow_right₀ hQ (by norm_num)
    have a1 : M * CJ * r ≤ Q ^ 3 * (ε + r) :=
      mul_le_mul ((hQQ _ _ hM hMQ hCJ hCJQ).trans hQ23) (by linarith) hr.le (by positivity)
    have a2 : M * |a| * ε * r ≤ Q ^ 3 * (ε + r) := by
      have : ε * r ≤ ε + r := by
        have := mul_le_of_le_one_left hr.le hε1; linarith
      calc M * |a| * ε * r = (M * |a|) * (ε * r) := by ring
        _ ≤ Q ^ 3 * (ε + r) := mul_le_mul ((hQQ _ _ hM hMQ ha haQ).trans hQ23) this
            (by positivity) (by positivity)
    have a3 : M * |a| * p * ε ≤ Q ^ 3 * (ε + r) :=
      mul_le_mul (hQQQ _ _ _ hM hMQ ha haQ hp hpQ) (by linarith) hε (by positivity)
    linarith
  have g2 : 2 * CZ * τ + 2 + 2 * |s| * CZ ≤ 2 * Q * ((1 + τ) ^ 2 * (1 + |s|)) := by
    have h1 : CZ * τ ≤ Q * τ := mul_le_mul_of_nonneg_right hCZQ hτ.le
    have h2 : |s| * CZ ≤ |s| * Q := mul_le_mul_of_nonneg_left hCZQ hs
    have h3 : 1 + τ + |s| ≤ (1 + τ) ^ 2 * (1 + |s|) := by
      nlinarith [mul_nonneg hτ.le hs, mul_nonneg (mul_nonneg hτ.le hτ.le) hs, sq_nonneg τ]
    have h4 : 1 ≤ Q := hQ
    nlinarith [mul_le_mul_of_nonneg_left h3 hQ0]
  calc _ ≤ (16 * Q ^ 3 * (ε + r)) * (2 * Q * ((1 + τ) ^ 2 * (1 + |s|))) :=
        mul_le_mul g1 g2 (by positivity) (by positivity)
    _ = 32 * Q ^ 4 * E := by rw [hE]; ring

theorem raw_grad_f5 {r τ ε CJ M a p CZ Q s : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hτ : 0 < τ) (hε : 0 ≤ ε)
    (hQ : 1 ≤ Q) (hCJ : 0 ≤ CJ) (hCJQ : CJ ≤ Q) (hMQ : M ≤ Q) (haQ : |a| ≤ Q) (hp : 0 ≤ p)
    (hpQ : p ≤ Q) (hCZ : 0 ≤ CZ) (hCZQ : CZ ≤ Q) :
    4 * M * (|a| + CJ * (r * τ)) * (2 * ε * (r * τ) + 50 * p * ε) * CZ ≤
      208 * Q ^ 4 * ((ε + r) * (1 + τ) ^ 2 * (1 + |s|)) := by
  have ha : 0 ≤ |a| := abs_nonneg a
  have hs : 0 ≤ |s| := abs_nonneg s
  have hQ0 : 0 ≤ Q := by linarith
  have hτ1 : 1 ≤ (1 + τ) ^ 2 := by nlinarith
  have hs1 : 1 ≤ 1 + |s| := by linarith
  have hQ2 : Q ^ 2 ≤ Q ^ 4 := pow_le_pow_right₀ hQ (by norm_num)
  set E := (ε + r) * (1 + τ) ^ 2 * (1 + |s|) with hE
  have hE1 : ε + r ≤ E := by
    rw [hE]; nlinarith [mul_le_mul hτ1 hs1 zero_le_one (by positivity), add_nonneg hε hr.le]
  have hE0 : 0 ≤ ε + r := by linarith
  have hEr : r ≤ E := by linarith
  have hEε : ε ≤ E := by linarith
  have hQQ : ∀ x y : ℝ, 0 ≤ x → x ≤ Q → 0 ≤ y → y ≤ Q → x * y ≤ Q ^ 2 := fun x y hx hxQ hy hyQ => by
    calc x * y ≤ Q * Q := mul_le_mul hxQ hyQ hy hQ0
      _ = Q ^ 2 := by ring
  have hQQQ : ∀ x y z : ℝ, 0 ≤ x → x ≤ Q → 0 ≤ y → y ≤ Q → 0 ≤ z → z ≤ Q → x * y * z ≤ Q ^ 3 :=
    fun x y z hx hxQ hy hyQ hz hzQ => by
      calc x * y * z ≤ Q * Q * Q := mul_le_mul (mul_le_mul hxQ hyQ hy hQ0) hzQ hz (by positivity)
        _ = Q ^ 3 := by ring
  have g1 : |a| + CJ * (r * τ) ≤ Q * (1 + τ) := by
    have : CJ * (r * τ) ≤ Q * τ := by
      calc CJ * (r * τ) ≤ Q * (1 * τ) := by gcongr
        _ = Q * τ := by ring
    linarith
  have g2 : 2 * ε * (r * τ) + 50 * p * ε ≤ 52 * Q * ε * (1 + τ) := by
    have h1 : ε * (r * τ) ≤ ε * τ := by gcongr; nlinarith
    have h2 : p * ε ≤ Q * ε := mul_le_mul_of_nonneg_right hpQ hε
    nlinarith [mul_nonneg hε hτ.le, mul_nonneg (mul_nonneg hQ0 hε) hτ.le]
  have g3 : ε * (1 + τ) ^ 2 ≤ E := by
    rw [hE]
    have : ε ≤ (ε + r) * (1 + |s|) := by nlinarith
    nlinarith [sq_nonneg (1 + τ)]
  calc 4 * M * (|a| + CJ * (r * τ)) * (2 * ε * (r * τ) + 50 * p * ε) * CZ
      ≤ 4 * Q * (Q * (1 + τ)) * (52 * Q * ε * (1 + τ)) * Q := by gcongr
    _ = 208 * Q ^ 4 * (ε * (1 + τ) ^ 2) := by ring
    _ ≤ 208 * Q ^ 4 * E := by gcongr

theorem raw_grad_e1 {r τ CJ CZ : ℝ} (hr : 0 < r) (hτ : 0 < τ) :
    r ^ 2 * (4 * ((r * τ) ^ 2)⁻¹ * CJ * (CZ * r)) = 4 * CJ * CZ * r / τ ^ 2 := by
  field_simp

theorem raw_grad_e2 {r τ ε CJ M a p CZ : ℝ} (hr : 0 < r) (hτ : 0 < τ) :
    r ^ 2 * (2 * (((r * τ) ^ 2)⁻¹) ^ 2 * (16 * CJ * (r * τ) +
        16 * |a| * M * (2 * p * ε * τ) + 50 * |a| * ε * (r * τ)) * (9 / 2 * (r * τ) * (CZ * r))) =
      9 * CZ * (16 * CJ * r + 32 * |a| * M * p * ε + 50 * |a| * ε * r) / τ ^ 2 := by
  field_simp; ring

theorem raw_grad_e3 {r τ ε a CZ : ℝ} (hr : 0 < r) (hτ : 0 < τ) :
    r ^ 2 * (2 * |a| * (((r * τ) ^ 2)⁻¹) ^ 2 * (4 * ε * (r * τ) ^ 2 * (CZ * r))) =
      8 * |a| * ε * CZ * r / τ ^ 2 := by
  field_simp; ring

theorem raw_grad_e4 {r τ ε CJ M a p CZ s : ℝ} (hr : 0 < r) (hτ : 0 < τ) :
    r ^ 2 * (((r * τ) ^ 2)⁻¹ * (4 * M * CJ * (r * τ) + 10 * M * |a| * ε * (r * τ) +
        M * |a| * (2 * p * ε * τ)) *
        (r⁻¹ * (CZ * r + (r ^ 2 * (2 + CZ * τ) + 2 * (r * |s|) * (CZ * r)) / (r * τ)))) =
      (4 * M * CJ * r + 10 * M * |a| * ε * r + 2 * M * |a| * p * ε) *
        (2 * CZ * τ + 2 + 2 * |s| * CZ) / τ ^ 2 := by
  field_simp; ring

theorem raw_grad_e5 {r τ ε CJ M a p CZ : ℝ} (hr : 0 < r) (hτ : 0 < τ) :
    r ^ 2 * (4 * ((r * τ) ^ 2)⁻¹ * M * (|a| + CJ * (r * τ)) *
        (r⁻¹ * (2 * ε * (r * τ) + 50 * p * ε) * (CZ * r))) =
      4 * M * (|a| + CJ * (r * τ)) * (2 * ε * (r * τ) + 50 * p * ε) * CZ / τ ^ 2 := by
  field_simp

/-- **The raw gradient bound in `τ` form**: with `n = rτ`, `h = r²`, `‖L‖ ≤ CZ r`,
`σ = 2 p ε τ`, `β = r² (2 + CZ τ)`, `|⟪P, dir w⟫| = r |s|` and all constants below `Q`, the bound of
`norm_sheetD_sub_comp_le`, times `h`, is at most `1200 Q⁴ (ε + r) (1 + τ)² (1 + |s|) / τ²`. -/
theorem raw_grad_le {r τ ε CJ M a p CZ Q s : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hτ : 0 < τ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hQ : 1 ≤ Q) (hCJ : 0 ≤ CJ) (hCJQ : CJ ≤ Q) (hM : 0 ≤ M)
    (hMQ : M ≤ Q) (haQ : |a| ≤ Q) (hp : 0 ≤ p) (hpQ : p ≤ Q) (hCZ : 0 ≤ CZ) (hCZQ : CZ ≤ Q) :
    r ^ 2 * (4 * ((r * τ) ^ 2)⁻¹ * CJ * (CZ * r) +
      2 * (((r * τ) ^ 2)⁻¹) ^ 2 * (16 * CJ * (r * τ) + 16 * |a| * M * (2 * p * ε * τ) +
        50 * |a| * ε * (r * τ)) * (9 / 2 * (r * τ) * (CZ * r)) +
      2 * |a| * (((r * τ) ^ 2)⁻¹) ^ 2 * (4 * ε * (r * τ) ^ 2 * (CZ * r)) +
      ((r * τ) ^ 2)⁻¹ * (4 * M * CJ * (r * τ) + 10 * M * |a| * ε * (r * τ) +
        M * |a| * (2 * p * ε * τ)) *
        (r⁻¹ * (CZ * r + (r ^ 2 * (2 + CZ * τ) + 2 * (r * |s|) * (CZ * r)) / (r * τ))) +
      4 * ((r * τ) ^ 2)⁻¹ * M * (|a| + CJ * (r * τ)) *
        (r⁻¹ * (2 * ε * (r * τ) + 50 * p * ε) * (CZ * r))) ≤
      1200 * Q ^ 4 * (ε + r) * (1 + τ) ^ 2 * (1 + |s|) / τ ^ 2 := by
  have hQ0 : 0 ≤ Q := by linarith
  rw [mul_add, mul_add, mul_add, mul_add]
  rw [raw_grad_e1 (r := r) (τ := τ) (CJ := CJ) (CZ := CZ) (hr := hr) (hτ := hτ)]
  rw [raw_grad_e2 (r := r) (τ := τ) (ε := ε) (CJ := CJ) (M := M) (a := a) (p := p) (CZ := CZ) hr hτ]
  rw [raw_grad_e3 (r := r) (τ := τ) (ε := ε) (a := a) (CZ := CZ) (hr := hr) (hτ := hτ)]
  rw [raw_grad_e4 (r := r) (τ := τ) (ε := ε) (CJ := CJ) (M := M) (a := a) (p := p) (CZ := CZ)
    (s := s) hr hτ]
  rw [raw_grad_e5 (r := r) (τ := τ) (ε := ε) (CJ := CJ) (M := M) (a := a) (p := p) (CZ := CZ) hr hτ]
  rw [← add_div, ← add_div, ← add_div, ← add_div]
  gcongr ?_ / _
  have f1 := raw_grad_f1 (r := r) (τ := τ) (ε := ε) (CJ := CJ) (a := a) (CZ := CZ)
    (Q := Q) (s := s) hr hτ hε hQ hCJ hCJQ hCZ hCZQ
  have f2 := raw_grad_f2 (r := r) (τ := τ) (ε := ε) (CJ := CJ) (M := M) (a := a) (p := p) (CZ := CZ)
    (Q := Q) (s := s) hr hτ hε hε1 hQ hCJ hCJQ hM hMQ haQ hp hpQ hCZQ
  have f3 := raw_grad_f3 (r := r) (τ := τ) (ε := ε) (a := a) (CZ := CZ)
    (Q := Q) (s := s) hr hτ hε hε1 hQ haQ hCZ hCZQ
  have f4 := raw_grad_f4 (r := r) (τ := τ) (ε := ε) (CJ := CJ) (M := M) (a := a) (p := p) (CZ := CZ)
    (Q := Q) (s := s) hr hτ hε hε1 hQ hCJ hCJQ hM hMQ haQ hp hpQ hCZ hCZQ
  have f5 := raw_grad_f5 (r := r) (τ := τ) (ε := ε) (CJ := CJ) (M := M) (a := a) (p := p) (CZ := CZ)
    (Q := Q) (s := s) hr hr1 hτ hε hQ hCJ hCJQ hMQ haQ hp hpQ hCZ hCZQ
  have : 0 ≤ Q ^ 4 * ((ε + r) * (1 + τ) ^ 2 * (1 + |s|)) := by
    have : 0 ≤ ε + r := by linarith
    have : 0 ≤ 1 + |s| := by have := abs_nonneg s; linarith
    positivity
  linarith


/-! ## `P5`: the bracket and its gradient at a pair, scaled -/

/-- **The bracket at a pair, scaled**: `h |sheet(ψ, J) - sheet(Δ, a)| ≤ 19 Q³ (ε + √h)(1 + τ)/τ`. -/
theorem pair_size_le {χ : ℝ → ℝ} {x₁ : E3} {d h ε CJ M a Q J : ℝ} {z y V : E3}
    (hh : 0 < h) (hh1 : h ≤ 1) (hzy : z ≠ y) (hV : ‖V - (y - z)‖ ≤ ε * ‖y - z‖ ^ 2)
    (hε : ε * ‖y - z‖ ≤ 1 / 2) (hε0 : 0 ≤ ε) (hJ : |J - a| ≤ CJ * ‖y - z‖)
    (hCJ : 0 ≤ CJ) (hG1 : ∀ l, |gaussCut χ l| ≤ 1)
    (hGL : ∀ l l', |gaussCut χ l - gaussCut χ l'| ≤ M * |l - l'|)
    (hQ : 1 ≤ Q) (hCJQ : CJ ≤ Q) (hMQ : M ≤ Q) (haQ : |a| ≤ Q) (hPQ : ‖z + d • x₁‖ ≤ Q) :
    h * |sheetKer χ x₁ d h z V J - sheetKer χ x₁ d h z (y - z) a| ≤
      19 * Q ^ 3 * (ε + √h) * (1 + ‖y - z‖ / √h) / (‖y - z‖ / √h) := by
  have hn : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hzy.symm)
  obtain ⟨-, -, hs⟩ := slope_err (x₁ := x₁) (d := d) (h := h) hzy hV hε
  have hb := abs_sheetKer_sub_le (x₁ := x₁) (d := d) (h := h) hzy hV hε hJ hG1 hGL
  set r := √h with hr_def
  have hr : 0 < r := Real.sqrt_pos.2 hh
  have hr1 : r ≤ 1 := Real.sqrt_le_one.2 hh1
  have hrr : r ^ 2 = h := Real.sq_sqrt hh.le
  set τ := ‖y - z‖ / r with hτ_def
  have hτ : 0 < τ := by positivity
  have hn' : ‖y - z‖ = r * τ := by rw [hτ_def]; field_simp
  set p := ‖z + d • x₁‖
  have hp : 0 ≤ p := norm_nonneg _
  have hs' : |slope x₁ d h z V - slope x₁ d h z (y - z)| ≤ 2 * p * ε * τ := by
    refine hs.trans (le_of_eq ?_); rw [hn']; field_simp
  have hQ0 : 0 ≤ Q := by linarith
  have ha : 0 ≤ |a| := abs_nonneg a
  have hB : |a| + CJ * ‖y - z‖ ≤ Q * (1 + τ) := by
    rw [hn']
    have : CJ * (r * τ) ≤ Q * τ := by
      calc CJ * (r * τ) ≤ Q * (1 * τ) := by gcongr
        _ = Q * τ := by ring
    linarith
  refine (mul_le_mul_of_nonneg_left hb hh.le).trans ?_
  set sd := |slope x₁ d h z V - slope x₁ d h z (y - z)| with hsd
  rw [← hrr, hn']
  have e : r ^ 2 * (((r * τ) ^ 2)⁻¹ * (4 * M * sd *
      (|a| + CJ * (r * τ)) + 10 * ε * (r * τ) * (|a| + CJ * (r * τ)) + CJ * (r * τ))) =
      (4 * M * sd * (|a| + CJ * (r * τ)) +
        10 * ε * (r * τ) * (|a| + CJ * (r * τ)) + CJ * (r * τ)) / τ ^ 2 := by
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  rw [hn'] at hB
  have t1 : 4 * M * sd * (|a| + CJ * (r * τ)) ≤
      8 * Q ^ 3 * ε * τ * (1 + τ) := by
    calc _ ≤ 4 * Q * (2 * Q * ε * τ) * (Q * (1 + τ)) := by
          gcongr
          exact hs'.trans (by gcongr)
      _ = 8 * Q ^ 3 * ε * τ * (1 + τ) := by ring
  have t2 : 10 * ε * (r * τ) * (|a| + CJ * (r * τ)) ≤ 10 * Q ^ 3 * ε * τ * (1 + τ) := by
    have hQ3 : Q ≤ Q ^ 3 := by
      have := pow_le_pow_right₀ hQ (show 1 ≤ 3 by norm_num); rwa [pow_one] at this
    calc _ ≤ 10 * ε * (1 * τ) * (Q * (1 + τ)) := by gcongr
      _ ≤ 10 * ε * (1 * τ) * (Q ^ 3 * (1 + τ)) := by gcongr
      _ = 10 * Q ^ 3 * ε * τ * (1 + τ) := by ring
  have t3 : CJ * (r * τ) ≤ Q ^ 3 * r * τ * (1 + τ) := by
    have hQ3 : Q ≤ Q ^ 3 := by
      have := pow_le_pow_right₀ hQ (show 1 ≤ 3 by norm_num); rwa [pow_one] at this
    calc CJ * (r * τ) ≤ Q ^ 3 * (r * τ) * 1 := by rw [mul_one]; gcongr; exact hCJQ.trans hQ3
      _ ≤ Q ^ 3 * (r * τ) * (1 + τ) := by gcongr; linarith
      _ = _ := by ring
  have : 19 * Q ^ 3 * (ε + r) * (1 + τ) / τ * τ ^ 2 = 19 * Q ^ 3 * (ε + r) * τ * (1 + τ) := by
    field_simp
  rw [this]
  nlinarith [mul_nonneg (mul_nonneg (pow_nonneg hQ0 3) hε0) (mul_nonneg hτ.le (by linarith :
    (0:ℝ) ≤ 1 + τ)), mul_nonneg (mul_nonneg (pow_nonneg hQ0 3) hr.le) (mul_nonneg hτ.le
    (by linarith : (0:ℝ) ≤ 1 + τ))]

/-- **The gradient at a pair, scaled**: `h ‖(curved - flat sheet derivative) ∘ L‖` is at most
`1200 Q⁴ (ε + √h) (1 + τ)² (1 + |s|) / τ²`. -/
theorem pair_grad_le {G G' : ℝ → ℝ} {x₁ : E3} {d h ε CJ M a Q CZ j₀ : ℝ} {z y u : E3}
    {V' : E3 × E3 →L[ℝ] E3} {J' : E3 × E3 →L[ℝ] ℝ} (L : E3 × E3 →L[ℝ] E3 × E3)
    (hh : 0 < h) (hh1 : h ≤ 1) (hzy : z ≠ y) (hu : ‖u - (y - z)‖ ≤ ε * ‖y - z‖ ^ 2)
    (hε : ε * ‖y - z‖ ≤ 1 / 2) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hV : ‖V' - W'‖ ≤ ε * ‖y - z‖)
    (hJ : |j₀ - a| ≤ CJ * ‖y - z‖) (hJ' : ‖J'‖ ≤ CJ) (hG1 : ∀ l, |G l| ≤ 1)
    (hG' : ∀ l, |G' l| ≤ M) (hGL : ∀ l l', |G l - G l'| ≤ M * |l - l'|)
    (hGL' : ∀ l l', |G' l - G' l'| ≤ M * |l - l'|)
    (hQ : 1 ≤ Q) (hCJQ : CJ ≤ Q) (hMQ : M ≤ Q) (haQ : |a| ≤ Q) (hPQ : ‖z + d • x₁‖ ≤ Q)
    (hCZ : 0 ≤ CZ) (hCZQ : CZ ≤ Q) (hL : ‖L‖ ≤ CZ * √h)
    (hβ : ∀ v, |inner ℝ (z + d • x₁) (W' (L v))| ≤ (2 * h + ‖y - z‖ * (CZ * √h)) * ‖v‖) :
    h * ‖(sheetD h (z + d • x₁) u V' (G (slope x₁ d h z u)) (G' (slope x₁ d h z u)) j₀ J' -
        sheetD h (z + d • x₁) (y - z) W' (G (slope x₁ d h z (y - z)))
          (G' (slope x₁ d h z (y - z))) a 0).comp L‖ ≤
      1200 * Q ^ 4 * (ε + √h) * (1 + ‖y - z‖ / √h) ^ 2 * (1 + |slope x₁ d h z (y - z)|) /
        (‖y - z‖ / √h) ^ 2 := by
  have hw : y - z ≠ 0 := sub_ne_zero.2 hzy.symm
  have hn : 0 < ‖y - z‖ := norm_pos_iff.2 hw
  obtain ⟨-, -, hs⟩ := slope_err (x₁ := x₁) (d := d) (h := h) hzy hu hε
  set r := √h with hr_def
  have hr : 0 < r := Real.sqrt_pos.2 hh
  have hr1 : r ≤ 1 := Real.sqrt_le_one.2 hh1
  have hrr : r ^ 2 = h := Real.sq_sqrt hh.le
  set τ := ‖y - z‖ / r with hτ_def
  have hτ : 0 < τ := by positivity
  have hn' : ‖y - z‖ = r * τ := by rw [hτ_def]; field_simp
  set p := ‖z + d • x₁‖ with hp_def
  have hp : 0 ≤ p := norm_nonneg _
  have hM : 0 ≤ M := (abs_nonneg _).trans (hG' 0)
  have hCJ : 0 ≤ CJ := (norm_nonneg _).trans hJ'
  set s' := slope x₁ d h z u
  set s := slope x₁ d h z (y - z)
  have hs' : |s' - s| ≤ 2 * p * ε * τ := by
    refine hs.trans (le_of_eq ?_); rw [hn']; field_simp
  have hσ : 0 ≤ 2 * p * ε * τ := by positivity
  have hraw := norm_sheetD_sub_comp_le (h := h) (P := z + d • x₁) (Gs' := G s') (Gs := G s)
    (G's' := G' s') (G's := G' s) (σ := 2 * p * ε * τ) L hw hu hε hV hJ hJ' (hG1 _) (hG1 _)
    (hG' _) hσ ((hGL _ _).trans (by gcongr)) ((hGL' _ _).trans (by gcongr)) hL
    (by positivity) hβ
  have hdir : |inner ℝ (z + d • x₁) (dir (y - z))| = r * |s| := by
    have : s = inner ℝ (z + d • x₁) (dir (y - z)) / r := slope_eq x₁ d h z (y - z)
    rw [this, abs_div, abs_of_pos hr]; field_simp
  have key := raw_grad_le (a := a) (s := s) hr hr1 hτ hε0 hε1 hQ hCJ hCJQ hM hMQ haQ hp
    (hPQ) hCZ hCZQ
  refine (mul_le_mul_of_nonneg_left hraw hh.le).trans (le_of_eq_of_le ?_ key)
  have hsr : √(r ^ 2) = r := Real.sqrt_sq hr.le
  rw [hdir, hn', ← hrr, hsr, ← hp_def]
  ring


/-! ## `P5`: the cut-off and smoothness -/

/-- A smooth cut-off: `1` on `closedBall x₁ ρ₀`, `0` off `ball x₁ (2ρ₀)`, with bounded gradient. -/
theorem exists_capBump (x₁ : E3) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ θ : E3 → ℝ, ContDiff ℝ 1 θ ∧ (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧
      (∀ x ∈ closedBall x₁ ρ₀, θ x = 1) ∧ (∀ x, x ∉ ball x₁ (2 * ρ₀) → θ x = 0) ∧
      ∃ Mθ, 0 ≤ Mθ ∧ ∀ x, ‖fderiv ℝ θ x‖ ≤ Mθ := by
  let b : ContDiffBump x₁ := ⟨ρ₀, 2 * ρ₀, hρ₀, by linarith⟩
  have hc : ContDiff ℝ 1 b := b.contDiff
  have hcs : HasCompactSupport (fderiv ℝ b) := b.hasCompactSupport.fderiv (𝕜 := ℝ)
  obtain ⟨M, hM⟩ := (hc.continuous_fderiv (by norm_num)).bounded_above_of_compact_support hcs
  refine ⟨b, hc, fun x => ⟨b.nonneg, b.le_one⟩, fun x hx => b.one_of_mem_closedBall hx,
    fun x hx => ?_, max M 0, le_max_right _ _, fun x => (hM x).trans (le_max_left _ _)⟩
  have : x ∉ Function.support b := by rw [b.support_eq]; exact hx
  simpa using this

/-- **A sheet is `C¹`** where its displacement is nonzero. -/
theorem contDiffAt_sheet {χ : ℝ → ℝ} {S : ℝ} (hχ : SlopeCut χ S) (x₁ : E3) (d : ℝ) {h : ℝ}
    (hh : 0 < h)
    {V : E3 × E3 → E3} {j : E3 × E3 → ℝ} {p : E3 × E3} (hV : ContDiffAt ℝ 1 V p) (h0 : V p ≠ 0)
    (hj : ContDiffAt ℝ 1 j p) :
    ContDiffAt ℝ 1 (fun q : E3 × E3 => sheetKer χ x₁ d h q.1 (V q) (j q)) p := by
  have hG : ContDiff ℝ 1 (gaussCut χ) := (contDiff_gaussCut hχ).of_le (by norm_num)
  have hn : ContDiffAt ℝ 1 (fun q => ‖V q‖) p := (contDiffAt_norm ℝ h0).comp p hV
  have hn0 : ‖V p‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hs : ContDiffAt ℝ 1 (fun q : E3 × E3 => slope x₁ d h q.1 (V q)) p := by
    unfold ThinCapDefs3D.slope
    exact ContDiffAt.div ((contDiffAt_fst.add contDiffAt_const).inner ℝ hV)
      (hn.mul contDiffAt_const) (mul_ne_zero hn0 (Real.sqrt_pos.2 hh).ne')
  unfold sheetKer
  exact ((hG.contDiffAt.comp p hs).mul ((hn.pow 2).inv (by positivity))).mul hj


/-! ## `P5`: the kernel and its derivative -/

theorem capZ_eq_unZ (O : E3 ≃ₗᵢ[ℝ] E3) (x₁ : E3) (d h c : ℝ) :
    capZ O x₁ d h c = unZ O x₁ d h c := rfl

/-- The bracket `sheet(ψ, J) - sheet(Δ, a)` at a pair `p = (z, y)`. -/
def capPsi (χ : ℝ → ℝ) (x₁ : E3) (d h a : ℝ) (ψ : E3 × E3 → E3) (J : E3 × E3 → ℝ)
    (p : E3 × E3) : ℝ :=
  sheetKer χ x₁ d h p.1 (ψ p) (J p) - sheetKer χ x₁ d h p.1 (p.2 - p.1) a

/-- **The kernel of `A4`**: `θ(Zζ) θ(Zζ') h e^{ζ₂ - ζ'₂} Ψ(Zζ, Zζ')`. -/
def capK (θ : E3 → ℝ) (χ : ℝ → ℝ) (O : E3 ≃ₗᵢ[ℝ] E3) (x₁ : E3) (d h c a : ℝ)
    (ψ : E3 × E3 → E3) (J : E3 × E3 → ℝ) (q : E3 × E3) : ℝ :=
  θ (capZ O x₁ d h c q.1) * θ (capZ O x₁ d h c q.2) * (h * rexp (q.1 2 - q.2 2)) *
    capPsi χ x₁ d h a ψ J (capZ O x₁ d h c q.1, capZ O x₁ d h c q.2)

theorem hasFDerivAt_capPsi {χ : ℝ → ℝ} {S : ℝ} (hχ : SlopeCut χ S) (x₁ : E3) (d h a : ℝ)
    {ψ : E3 × E3 → E3} {J : E3 × E3 → ℝ} {p : E3 × E3} {ψ' : E3 × E3 →L[ℝ] E3}
    {J' : E3 × E3 →L[ℝ] ℝ} (hψ : HasFDerivAt ψ ψ' p) (hψ0 : ψ p ≠ 0) (hJ : HasFDerivAt J J' p)
    (hp : p.1 ≠ p.2) :
    HasFDerivAt (capPsi χ x₁ d h a ψ J)
      (sheetD h (p.1 + d • x₁) (ψ p) ψ' (gaussCut χ (slope x₁ d h p.1 (ψ p)))
          (deriv (gaussCut χ) (slope x₁ d h p.1 (ψ p))) (J p) J' -
        sheetD h (p.1 + d • x₁) (p.2 - p.1) W' (gaussCut χ (slope x₁ d h p.1 (p.2 - p.1)))
          (deriv (gaussCut χ) (slope x₁ d h p.1 (p.2 - p.1))) a 0) p := by
  obtain ⟨M, -, hGd, -⟩ := gaussCut_bounds hχ
  have h1 := hasFDerivAt_sheet x₁ d h hGd hψ hψ0 hJ
  have h2 := hasFDerivAt_sheet x₁ d h hGd (V := fun q : E3 × E3 => q.2 - q.1) (V' := W')
    (j := fun _ => a) (J' := 0) (hasFDerivAt_snd.sub hasFDerivAt_fst) (sub_ne_zero.2 hp.symm)
    (hasFDerivAt_const a p)
  exact h1.sub h2

theorem contDiffAt_capPsi {χ : ℝ → ℝ} {S : ℝ} (hχ : SlopeCut χ S) (x₁ : E3) (d a : ℝ) {h : ℝ}
    (hh : 0 < h) {ψ : E3 × E3 → E3} {J : E3 × E3 → ℝ} {p : E3 × E3}
    (hψ : ContDiffAt ℝ 1 ψ p) (hψ0 : ψ p ≠ 0) (hJ : ContDiffAt ℝ 1 J p) (hp : p.1 ≠ p.2) :
    ContDiffAt ℝ 1 (capPsi χ x₁ d h a ψ J) p :=
  (contDiffAt_sheet hχ x₁ d hh hψ hψ0 hJ).sub (contDiffAt_sheet hχ x₁ d hh
    (V := fun q : E3 × E3 => q.2 - q.1) (contDiffAt_snd.sub contDiffAt_fst)
    (sub_ne_zero.2 hp.symm) contDiffAt_const)


/-- The coordinate difference `q ↦ q.1 2 - q.2 2` as a linear map. -/
def depthDiff : E3 × E3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (2 : Fin 3)).comp (ContinuousLinearMap.fst ℝ E3 E3) -
    (EuclideanSpace.proj (2 : Fin 3)).comp (ContinuousLinearMap.snd ℝ E3 E3)

theorem norm_depthDiff_le : ‖depthDiff‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun v => ?_
  simp only [depthDiff, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Real.norm_eq_abs]
  have h1 : |v.1 2| ≤ ‖v‖ := by
    have := PiLp.norm_apply_le v.1 2
    rw [Real.norm_eq_abs] at this
    exact this.trans (norm_fst_le v)
  have h2 : |v.2 2| ≤ ‖v‖ := by
    have := PiLp.norm_apply_le v.2 2
    rw [Real.norm_eq_abs] at this
    exact this.trans (norm_snd_le v)
  change |v.1 2 - v.2 2| ≤ 2 * ‖v‖
  exact (abs_sub _ _).trans (by linarith)

/-- **The derivative of the kernel, bounded**: at a pair where `Z` and the bracket are
differentiable, `‖Dk‖ ≤ e^{ζ₂ - ζ'₂} (h ‖DΨ ∘ L‖ + 3 h |Ψ|)` once `2 Mθ λ ≤ 1`. -/
theorem capK_hasFDerivAt_le {θ : E3 → ℝ} {χ : ℝ → ℝ} {O : E3 ≃ₗᵢ[ℝ] E3} {x₁ : E3}
    {d h c a Mθ lam : ℝ} {ψ : E3 × E3 → E3} {J : E3 × E3 → ℝ} {q : E3 × E3}
    {DZ1 DZ2 : E3 →L[ℝ] E3} {Ψ' : E3 × E3 →L[ℝ] ℝ} (hh : 0 ≤ h)
    (hZ1 : HasFDerivAt (capZ O x₁ d h c) DZ1 q.1) (hZ2 : HasFDerivAt (capZ O x₁ d h c) DZ2 q.2)
    (hθ : ContDiff ℝ 1 θ) (hθ01 : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1) (hMθ : ∀ x, ‖fderiv ℝ θ x‖ ≤ Mθ)
    (hΨ : HasFDerivAt (capPsi χ x₁ d h a ψ J) Ψ' (capZ O x₁ d h c q.1, capZ O x₁ d h c q.2))
    (hl1 : ‖DZ1‖ ≤ lam) (hl2 : ‖DZ2‖ ≤ lam) (hMl : 2 * Mθ * lam ≤ 1) :
    ∃ D : E3 × E3 →L[ℝ] ℝ, HasFDerivAt (capK θ χ O x₁ d h c a ψ J) D q ∧
      ‖D‖ ≤ rexp (q.1 2 - q.2 2) * (h * ‖Ψ'.comp (DZ1.prodMap DZ2)‖ +
        3 * (h * |capPsi χ x₁ d h a ψ J (capZ O x₁ d h c q.1, capZ O x₁ d h c q.2)|)) := by
  set Z := capZ O x₁ d h c
  have hθd : ∀ x, HasFDerivAt θ (fderiv ℝ θ x) x :=
    fun x => ((hθ.differentiable (by norm_num)) x).hasFDerivAt
  have hT1 : HasFDerivAt (fun q : E3 × E3 => θ (Z q.1))
      ((fderiv ℝ θ (Z q.1)).comp (DZ1.comp (ContinuousLinearMap.fst ℝ E3 E3))) q :=
    ((hθd _).comp q.1 hZ1).comp q hasFDerivAt_fst
  have hT2 : HasFDerivAt (fun q : E3 × E3 => θ (Z q.2))
      ((fderiv ℝ θ (Z q.2)).comp (DZ2.comp (ContinuousLinearMap.snd ℝ E3 E3))) q :=
    ((hθd _).comp q.2 hZ2).comp q hasFDerivAt_snd
  have hdd : HasFDerivAt (fun q : E3 × E3 => q.1 2 - q.2 2) depthDiff q := by
    have e : (fun q : E3 × E3 => q.1 2 - q.2 2) = depthDiff := by funext v; simp [depthDiff]
    rw [e]; exact depthDiff.hasFDerivAt
  have hE : HasFDerivAt (fun q : E3 × E3 => h * rexp (q.1 2 - q.2 2))
      (h • (rexp (q.1 2 - q.2 2) • depthDiff)) q := hdd.exp.const_mul h
  have hP : HasFDerivAt (fun q : E3 × E3 => capPsi χ x₁ d h a ψ J (Z q.1, Z q.2))
      (Ψ'.comp (DZ1.prodMap DZ2)) q := by
    have := hΨ.comp q (HasFDerivAt.prodMap q hZ1 hZ2); exact this
  have hk := ((hT1.mul hT2).mul hE).mul hP
  refine ⟨_, hk, ?_⟩
  set e := rexp (q.1 2 - q.2 2)
  have he : 0 < e := Real.exp_pos _
  set P := capPsi χ x₁ d h a ψ J (Z q.1, Z q.2)
  obtain ⟨a1, b1⟩ := hθ01 (Z q.1)
  obtain ⟨a2, b2⟩ := hθ01 (Z q.2)
  have hD1 : ‖(fderiv ℝ θ (Z q.1)).comp (DZ1.comp (ContinuousLinearMap.fst ℝ E3 E3))‖ ≤ Mθ * lam :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hMθ _)
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul hl1
        (ContinuousLinearMap.norm_fst_le ℝ E3 E3) (norm_nonneg _)
        ((norm_nonneg _).trans hl1)).trans_eq (mul_one _))) (norm_nonneg _)
      ((norm_nonneg _).trans (hMθ 0)))
  have hD2 : ‖(fderiv ℝ θ (Z q.2)).comp (DZ2.comp (ContinuousLinearMap.snd ℝ E3 E3))‖ ≤ Mθ * lam :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hMθ _)
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul hl2
        (ContinuousLinearMap.norm_snd_le ℝ E3 E3) (norm_nonneg _)
        ((norm_nonneg _).trans hl2)).trans_eq (mul_one _))) (norm_nonneg _)
      ((norm_nonneg _).trans (hMθ 0)))
  have hDE : ‖h • (e • depthDiff)‖ ≤ 2 * (h * e) := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hh,
      abs_of_pos he]
    nlinarith [norm_depthDiff_le, mul_nonneg hh he.le]
  have hT12 : 0 ≤ θ (Z q.1) * θ (Z q.2) := mul_nonneg a1 a2
  have hT12' : θ (Z q.1) * θ (Z q.2) ≤ 1 := by nlinarith
  have hhe : 0 ≤ h * e := mul_nonneg hh he.le
  have hMlam : 0 ≤ Mθ * lam := by
    have := (norm_nonneg _).trans hD1; exact this
  -- assemble
  beta_reduce
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have t1 : |θ (Z q.1) * θ (Z q.2) * (h * e)| ≤ h * e := by
    rw [abs_of_nonneg (mul_nonneg hT12 hhe)]
    nlinarith
  have t2 : ‖(θ (Z q.1) * θ (Z q.2)) • (h • (e • depthDiff)) + (h * e) •
      (θ (Z q.1) • (fderiv ℝ θ (Z q.2)).comp (DZ2.comp (ContinuousLinearMap.snd ℝ E3 E3)) +
        θ (Z q.2) • (fderiv ℝ θ (Z q.1)).comp (DZ1.comp (ContinuousLinearMap.fst ℝ E3 E3)))‖ ≤
      3 * (h * e) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul (θ (Z q.1) * θ (Z q.2)), norm_smul (h * e), Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hT12, abs_of_nonneg hhe]
    have u1 : θ (Z q.1) * θ (Z q.2) * ‖h • (e • depthDiff)‖ ≤ 2 * (h * e) := by
      calc _ ≤ 1 * (2 * (h * e)) := mul_le_mul hT12' hDE (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have u2 : ‖θ (Z q.1) • (fderiv ℝ θ (Z q.2)).comp (DZ2.comp (ContinuousLinearMap.snd ℝ E3 E3)) +
        θ (Z q.2) • (fderiv ℝ θ (Z q.1)).comp (DZ1.comp (ContinuousLinearMap.fst ℝ E3 E3))‖ ≤
          1 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul (θ (Z q.1)), norm_smul (θ (Z q.2)), Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg a1, abs_of_nonneg a2]
      nlinarith [mul_le_mul b1 hD2 (norm_nonneg _) zero_le_one,
        mul_le_mul b2 hD1 (norm_nonneg _) zero_le_one]
    nlinarith [mul_le_mul_of_nonneg_left u2 hhe]
  refine (add_le_add (mul_le_mul_of_nonneg_right t1 (norm_nonneg _))
    (mul_le_mul_of_nonneg_left t2 (abs_nonneg _))).trans (le_of_eq ?_)
  ring


/-- The constant of `A4` before the smallness factor `ε + √h`. -/
def a4Const (Q S : ℝ) : ℝ := 1300 * Q ^ 4 * (1 + S) ^ 3 * rexp ((2 * S + 6) ^ 2)

theorem combine_size {τ S s D Q σ Y : ℝ} (hτ : 0 < τ) (hS : 0 ≤ S) (hs : |s| ≤ S + τ / 8)
    (hD0 : 0 < D) (hD : D ≤ τ * (1 + |s|) + τ ^ 2 / 2) (hQ : 1 ≤ Q) (hσ : 0 ≤ σ)
    (hY : Y ≤ 19 * Q ^ 3 * σ * (1 + τ) / τ) :
    rexp (-(s * τ + τ ^ 2 / 2)) * Y ≤ a4Const Q S * σ * (rexp (-(D / 8)) / D) := by
  have hb := exp_bookkeeping hτ hS hs hD0 hD 1 1
  simp only [pow_one, Nat.cast_one] at hb
  have he := Real.exp_pos (-(s * τ + τ ^ 2 / 2))
  have hQ0 : 0 < Q := by linarith
  calc rexp (-(s * τ + τ ^ 2 / 2)) * Y
      ≤ rexp (-(s * τ + τ ^ 2 / 2)) * (19 * Q ^ 3 * σ * (1 + τ) / τ) := by gcongr
    _ = 19 * Q ^ 3 * σ * (rexp (-(s * τ + τ ^ 2 / 2)) * (1 + τ) / τ) := by ring
    _ ≤ 19 * Q ^ 3 * σ * ((1 + S) * rexp ((2 * S + 1 + 1 + 1) ^ 2) * (rexp (-(D / 8)) / D)) := by
        gcongr
    _ ≤ a4Const Q S * σ * (rexp (-(D / 8)) / D) := by
        unfold a4Const
        have h1 : rexp ((2 * S + 1 + 1 + 1) ^ 2) ≤ rexp ((2 * S + 6) ^ 2) :=
          Real.exp_le_exp.2 (pow_le_pow_left₀ (by linarith) (by linarith) 2)
        have h2 : (1 + S) ≤ (1 + S) ^ 3 := by
          have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + S) (show 1 ≤ 3 by norm_num)
          rwa [pow_one] at this
        have h3 : Q ^ 3 ≤ Q ^ 4 := pow_le_pow_right₀ hQ (by norm_num)
        have hX : 0 ≤ σ * (rexp (-(D / 8)) / D) := by positivity
        calc 19 * Q ^ 3 * σ * ((1 + S) * rexp ((2 * S + 1 + 1 + 1) ^ 2) * (rexp (-(D / 8)) / D))
            = 19 * (Q ^ 3 * (1 + S) * rexp ((2 * S + 1 + 1 + 1) ^ 2)) *
                (σ * (rexp (-(D / 8)) / D)) := by ring
          _ ≤ 1300 * (Q ^ 4 * (1 + S) ^ 3 * rexp ((2 * S + 6) ^ 2)) *
                (σ * (rexp (-(D / 8)) / D)) := by
              gcongr
              · norm_num
          _ = _ := by ring

theorem combine_grad {τ S s D Q σ X Y : ℝ} (hτ : 0 < τ) (hS : 0 ≤ S) (hs : |s| ≤ S + τ / 8)
    (hD0 : 0 < D) (hD : D ≤ τ * (1 + |s|) + τ ^ 2 / 2) (hQ : 1 ≤ Q) (hσ : 0 ≤ σ)
    (hX : X ≤ 1200 * Q ^ 4 * σ * (1 + τ) ^ 2 * (1 + |s|) / τ ^ 2)
    (hY : Y ≤ 19 * Q ^ 3 * σ * (1 + τ) / τ) :
    rexp (-(s * τ + τ ^ 2 / 2)) * (X + 3 * Y) ≤ a4Const Q S * σ * (rexp (-(D / 8)) / D ^ 2) := by
  have hb := exp_bookkeeping hτ hS hs hD0 hD 3 2
  have he := Real.exp_pos (-(s * τ + τ ^ 2 / 2))
  have hQ0 : 0 < Q := by linarith
  have hs1 : 1 + |s| ≤ (1 + S) * (1 + τ) := by nlinarith [mul_nonneg hS hτ.le]
  have hQ3 : Q ^ 3 ≤ Q ^ 4 := pow_le_pow_right₀ hQ (by norm_num)
  have hXY : X + 3 * Y ≤ 1257 * Q ^ 4 * σ * (1 + S) * ((1 + τ) ^ 3 / τ ^ 2) := by
    have e1 : 1200 * Q ^ 4 * σ * (1 + τ) ^ 2 * (1 + |s|) / τ ^ 2 ≤
        1200 * Q ^ 4 * σ * (1 + S) * ((1 + τ) ^ 3 / τ ^ 2) := by
      rw [div_le_iff₀ (by positivity)]
      have : 1200 * Q ^ 4 * σ * (1 + S) * ((1 + τ) ^ 3 / τ ^ 2) * τ ^ 2 =
          1200 * Q ^ 4 * σ * (1 + τ) ^ 2 * ((1 + S) * (1 + τ)) := by field_simp
      rw [this]; gcongr
    have e2 : 19 * Q ^ 3 * σ * (1 + τ) / τ ≤ 19 * Q ^ 4 * σ * (1 + S) * ((1 + τ) ^ 3 / τ ^ 2) := by
      rw [div_le_iff₀ hτ]
      have : 19 * Q ^ 4 * σ * (1 + S) * ((1 + τ) ^ 3 / τ ^ 2) * τ =
          19 * Q ^ 4 * σ * (1 + S) * ((1 + τ) ^ 3 / τ) := by field_simp
      rw [this]
      have h1 : (1 + τ) ≤ (1 + τ) ^ 3 / τ := by
        rw [le_div_iff₀ hτ]; nlinarith [sq_nonneg τ, mul_pos hτ hτ]
      have h2 : Q ^ 3 * 1 ≤ Q ^ 4 * (1 + S) := mul_le_mul hQ3 (by linarith) zero_le_one
        (by positivity)
      calc 19 * Q ^ 3 * σ * (1 + τ) = 19 * (Q ^ 3 * 1) * σ * (1 + τ) := by ring
        _ ≤ 19 * (Q ^ 4 * (1 + S)) * σ * ((1 + τ) ^ 3 / τ) := by gcongr
        _ = _ := by ring
    linarith
  calc rexp (-(s * τ + τ ^ 2 / 2)) * (X + 3 * Y)
      ≤ rexp (-(s * τ + τ ^ 2 / 2)) * (1257 * Q ^ 4 * σ * (1 + S) * ((1 + τ) ^ 3 / τ ^ 2)) := by
        gcongr
    _ = 1257 * Q ^ 4 * σ * (1 + S) * (rexp (-(s * τ + τ ^ 2 / 2)) * (1 + τ) ^ 3 / τ ^ 2) := by
        ring
    _ ≤ 1257 * Q ^ 4 * σ * (1 + S) * ((1 + S) ^ 2 * rexp ((2 * S + 1 + 3 + 2) ^ 2) *
          (rexp (-(D / 8)) / D ^ 2)) := by
        gcongr
        exact_mod_cast hb
    _ ≤ a4Const Q S * σ * (rexp (-(D / 8)) / D ^ 2) := by
        unfold a4Const
        have hX0 : 0 ≤ σ * (rexp (-(D / 8)) / D ^ 2) := by positivity
        have e : (2 * S + 1 + 3 + 2) = 2 * S + 6 := by ring
        rw [e]
        calc 1257 * Q ^ 4 * σ * (1 + S) * ((1 + S) ^ 2 * rexp ((2 * S + 6) ^ 2) *
              (rexp (-(D / 8)) / D ^ 2))
            = 1257 * (Q ^ 4 * (1 + S) ^ 3 * rexp ((2 * S + 6) ^ 2)) *
                (σ * (rexp (-(D / 8)) / D ^ 2)) := by ring
          _ ≤ 1300 * (Q ^ 4 * (1 + S) ^ 3 * rexp ((2 * S + 6) ^ 2)) *
                (σ * (rexp (-(D / 8)) / D ^ 2)) := by gcongr; norm_num
          _ = _ := by ring


/-! ## `P5`: assembly -/

/-- **The chart geometry of a pair**: the phase is `-(sτ + τ²/2)` and the chart distance is at most
`τ (1 + |s|) + τ²/2`, for `τ = ‖y - z‖/√h` and the flat slope `s`. -/
theorem chart_pair_geom {O : E3 ≃ₗᵢ[ℝ] E3} {x₁ z y : E3} {d h c : ℝ} {q : E3 × E3} (hh : 0 < h)
    (hq1 : chart h c (O (z + d • x₁)) = q.1) (hq2 : chart h c (O (y + d • x₁)) = q.2) :
    q.1 2 - q.2 2 = -(slope x₁ d h z (y - z) * (‖y - z‖ / √h) + (‖y - z‖ / √h) ^ 2 / 2) ∧
      ‖q.1 - q.2‖ ≤ ‖y - z‖ / √h * (1 + |slope x₁ d h z (y - z)|) + (‖y - z‖ / √h) ^ 2 / 2 := by
  set r := √h with hr_def
  have hr : 0 < r := Real.sqrt_pos.2 hh
  have hrr : r ^ 2 = h := Real.sq_sqrt hh.le
  set τ := ‖y - z‖ / r with hτ_def
  have hτ : 0 ≤ τ := by positivity
  set sl := slope x₁ d h z (y - z) with hsl_def
  have hsτ : sl * τ = inner ℝ (z + d • x₁) (y - z) / h := by
    rw [hsl_def, ThinCapDefs3D.slope, hτ_def, ← hrr]
    rcases eq_or_ne ‖y - z‖ 0 with h0 | h0
    · simp [norm_eq_zero.1 h0]
    · field_simp; rw [Real.sqrt_sq hr.le]
  have hB : inner ℝ (z + d • x₁) (y - z) / h + ‖y - z‖ ^ 2 / (2 * h) = sl * τ + τ ^ 2 / 2 := by
    rw [hsτ, hτ_def, div_pow, hrr]; ring
  constructor
  · have e := chart_two_sub' O x₁ d h c z y
    rw [hq1, hq2, hB] at e
    linarith
  · have e := norm_chart_sub_le hh O x₁ d c z y
    rw [hq1, hq2, norm_sub_rev, hB] at e
    have h2 : |sl * τ + τ ^ 2 / 2| ≤ |sl| * τ + τ ^ 2 / 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hτ, abs_of_nonneg (by positivity : (0:ℝ) ≤ τ ^ 2 / 2)]
    nlinarith

/-- `|k| ≤ e^{ζ₂ - ζ'₂} h |Ψ|`, as `0 ≤ θ ≤ 1`. -/
theorem abs_capK_le {θ : E3 → ℝ} {χ : ℝ → ℝ} {O : E3 ≃ₗᵢ[ℝ] E3} {x₁ : E3} {d h c a : ℝ}
    {ψ : E3 × E3 → E3} {J : E3 × E3 → ℝ} (hh : 0 ≤ h) (hθ01 : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1)
    (q : E3 × E3) :
    |capK θ χ O x₁ d h c a ψ J q| ≤ rexp (q.1 2 - q.2 2) *
      (h * |capPsi χ x₁ d h a ψ J (capZ O x₁ d h c q.1, capZ O x₁ d h c q.2)|) := by
  have hz := hθ01 (capZ O x₁ d h c q.1)
  have hy := hθ01 (capZ O x₁ d h c q.2)
  rw [capK, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hz.1, abs_of_nonneg hy.1,
    abs_of_nonneg hh, abs_of_pos (Real.exp_pos _)]
  have h01 : θ (capZ O x₁ d h c q.1) * θ (capZ O x₁ d h c q.2) ≤ 1 := by nlinarith
  have : 0 ≤ h * rexp (q.1 2 - q.2 2) *
      |capPsi χ x₁ d h a ψ J (capZ O x₁ d h c q.1, capZ O x₁ d h c q.2)| := by positivity
  nlinarith [mul_nonneg hz.1 hy.1]

/-- The kernel is `C¹` where `Z` is `C¹` at both points and the bracket is `C¹` at their images. -/
theorem contDiffAt_capK {θ : E3 → ℝ} {χ : ℝ → ℝ} {O : E3 ≃ₗᵢ[ℝ] E3} {x₁ : E3} {d h c a : ℝ}
    {ψ : E3 × E3 → E3} {J : E3 × E3 → ℝ} {q : E3 × E3} (hθ : ContDiff ℝ 1 θ)
    (hZ1 : ContDiffAt ℝ 1 (capZ O x₁ d h c) q.1) (hZ2 : ContDiffAt ℝ 1 (capZ O x₁ d h c) q.2)
    (hP : ContDiffAt ℝ 1 (capPsi χ x₁ d h a ψ J) (capZ O x₁ d h c q.1, capZ O x₁ d h c q.2)) :
    ContDiffAt ℝ 1 (capK θ χ O x₁ d h c a ψ J) q := by
  set Z := capZ O x₁ d h c
  have hP' : ContDiffAt ℝ 1 ((capPsi χ x₁ d h a ψ J) ∘ Prod.map Z Z) q :=
    ContDiffAt.comp q hP (ContDiffAt.prodMap' hZ1 hZ2)
  have hT1 : ContDiffAt ℝ 1 (fun q : E3 × E3 => θ (Z q.1)) q :=
    hθ.contDiffAt.comp q (hZ1.comp q contDiffAt_fst)
  have hT2 : ContDiffAt ℝ 1 (fun q : E3 × E3 => θ (Z q.2)) q :=
    hθ.contDiffAt.comp q (hZ2.comp q contDiffAt_snd)
  have hdd : ContDiffAt ℝ 1 (fun q : E3 × E3 => q.1 2 - q.2 2) q := by
    have e : (fun q : E3 × E3 => q.1 2 - q.2 2) = depthDiff := by funext v; simp [depthDiff]
    rw [e]; exact depthDiff.contDiff.contDiffAt
  have e : capK θ χ O x₁ d h c a ψ J = fun q : E3 × E3 => θ (Z q.1) * θ (Z q.2) *
      (h * rexp (q.1 2 - q.2 2)) * ((capPsi χ x₁ d h a ψ J) ∘ Prod.map Z Z) q := rfl
  rw [e]
  exact ((hT1.mul hT2).mul (contDiffAt_const.mul hdd.exp)).mul hP'

/-- **Far slopes**: if the flat slope exceeds `S + τ/8` and the curved one is within `τ/8` of it,
both cut-offs and their derivatives vanish, so the bracket and its derivative are `0`. -/
theorem capPsi_far {χ : ℝ → ℝ} {x₁ : E3} {d h a S τ : ℝ} {z y u : E3}
    {V' : E3 × E3 →L[ℝ] E3} {j₀ : ℝ} {J' : E3 × E3 →L[ℝ] ℝ} {ψ : E3 × E3 → E3}
    {J : E3 × E3 → ℝ}
    (hGz : ∀ l, S < |l| → gaussCut χ l = 0 ∧ deriv (gaussCut χ) l = 0)
    (hs : S + τ / 8 < |slope x₁ d h z (y - z)|)
    (hss : |slope x₁ d h z u - slope x₁ d h z (y - z)| ≤ τ / 8) (hτ : 0 ≤ τ)
    (hu : ψ (z, y) = u) :
    capPsi χ x₁ d h a ψ J (z, y) = 0 ∧
      sheetD h (z + d • x₁) u V' (gaussCut χ (slope x₁ d h z u))
          (deriv (gaussCut χ) (slope x₁ d h z u)) j₀ J' -
        sheetD h (z + d • x₁) (y - z) W' (gaussCut χ (slope x₁ d h z (y - z)))
          (deriv (gaussCut χ) (slope x₁ d h z (y - z))) a 0 = 0 := by
  have hs' : S < |slope x₁ d h z u| := by
    have h2 := abs_sub_abs_le_abs_sub (slope x₁ d h z (y - z)) (slope x₁ d h z u)
    rw [abs_sub_comm] at h2
    linarith
  obtain ⟨g1, g1'⟩ := hGz _ hs'
  obtain ⟨g0, g0'⟩ := hGz _ (lt_of_le_of_lt (by linarith) hs)
  refine ⟨?_, ?_⟩
  · rw [capPsi, sheetKer, sheetKer]; simp only
    rw [hu, g1, g0]; ring
  · rw [g1, g1', g0, g0']; simp [sheetD]

/-- **The kernel near the cap**: at chart points whose `Z`-images lie within `2ρ₀` of `x₁`, the
kernel is `C¹` with the size and gradient bounds of a rate-`1/8` kernel. -/
theorem capK_near {ρ d S a ρJ CJ ρε ρ₀ ε h c M Mθ Q : ℝ} {x₁ : E3} {O : E3 ≃ₗᵢ[ℝ] E3}
    {χ : ℝ → ℝ} {ψ : E3 × E3 → E3} {J : E3 × E3 → ℝ} {θ : E3 → ℝ}
    (hρ : 0 < ρ) (hx : ‖x₁‖ = ρ) (hd : 0 < d) (hd1 : d ≤ 1)
    (hO : O x₁ = ρ • EuclideanSpace.single 2 1) (hχ : SlopeCut χ S)
    (hG1 : ∀ l, |gaussCut χ l| ≤ 1) (hG' : ∀ l, |deriv (gaussCut χ) l| ≤ M)
    (hGL : ∀ l l', |gaussCut χ l - gaussCut χ l'| ≤ M * |l - l'|)
    (hGL' : ∀ l l', |deriv (gaussCut χ) l - deriv (gaussCut χ) l'| ≤ M * |l - l'|)
    (hGz : ∀ l, S < |l| → gaussCut χ l = 0 ∧ deriv (gaussCut χ) l = 0)
    (hQ : 1 ≤ Q) (hMQ : M ≤ Q) (hCJQ : CJ ≤ Q) (haQ : |a| ≤ Q) (hρQ : 3 * ρ ≤ Q)
    (hZQ : 7 + 2 / ρ ≤ Q) (hCJ : 0 ≤ CJ)
    (hε : 0 < ε) (hεQ : 16 * Q * ε ≤ 1)
    (hψ : ∀ p : E3 × E3, p.1 ∈ ball x₁ ρε → p.2 ∈ ball x₁ ρε →
      ContDiffAt ℝ 1 ψ p ∧ ‖ψ p - (p.2 - p.1)‖ ≤ ε * ‖p.2 - p.1‖ ^ 2 ∧
      ‖fderiv ℝ ψ p - W'‖ ≤ ε * ‖p.2 - p.1‖)
    (hJ : AmpBounds x₁ ρJ CJ a J)
    (hρ₀ : 0 < ρ₀) (hρ₀ρ : 2 * ρ₀ ≤ ρ / 4) (hρ₀1 : ρ₀ ≤ 1) (hρ₀ε : 2 * ρ₀ < ρε)
    (hρ₀J : 2 * ρ₀ < ρJ)
    (hθ : ContDiff ℝ 1 θ) (hθ01 : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1) (hMθ : ∀ x, ‖fderiv ℝ θ x‖ ≤ Mθ)
    (hh : 0 < h) (hh1 : h ≤ 1) (hMθh : 2 * Mθ * (√h * (7 + 2 / ρ)) ≤ 1)
    {q : E3 × E3} (hq : q.1 ≠ q.2) (hz : ‖capZ O x₁ d h c q.1 - x₁‖ ≤ 2 * ρ₀)
    (hy : ‖capZ O x₁ d h c q.2 - x₁‖ ≤ 2 * ρ₀) :
    ContDiffAt ℝ 1 (capK θ χ O x₁ d h c a ψ J) q ∧
      |capK θ χ O x₁ d h c a ψ J q| ≤
        a4Const Q S * (ε + √h) * (rexp (-(‖q.1 - q.2‖ / 8)) / ‖q.1 - q.2‖) ∧
      ‖fderiv ℝ (capK θ χ O x₁ d h c a ψ J) q‖ ≤
        a4Const Q S * (ε + √h) * (rexp (-(‖q.1 - q.2‖ / 8)) / ‖q.1 - q.2‖ ^ 2) := by
  set Z := capZ O x₁ d h c with hZ_def
  set z := Z q.1 with hz_def
  set y := Z q.2 with hy_def
  have hS : 0 ≤ S := hχ.pos.le
  have hQ0 : 0 < Q := by linarith
  have hε16 : ε ≤ 1 / 16 := by
    have : 16 * 1 * ε ≤ 16 * Q * ε := by gcongr
    linarith
  have hε1 : ε ≤ 1 := by linarith
  have hz4 : ‖z - x₁‖ ≤ ρ / 4 := hz.trans hρ₀ρ
  have hy4 : ‖y - x₁‖ ≤ ρ / 4 := hy.trans hρ₀ρ
  obtain ⟨-, -, -, -, hcz⟩ := capZ_good (c := c) hh hρ hx hO hd hd1 hz4
  obtain ⟨-, -, -, -, hcy⟩ := capZ_good (c := c) hh hρ hx hO hd hd1 hy4
  have hzy : z ≠ y := by
    intro e; apply hq; rw [← hcz, ← hcy, show capZ O x₁ d h c q.1 = capZ O x₁ d h c q.2 from e]
  have hmem : ∀ {r : ℝ}, 2 * ρ₀ < r → z ∈ ball x₁ r ∧ y ∈ ball x₁ r := fun hr =>
    ⟨by rw [mem_ball, dist_eq_norm]; linarith, by rw [mem_ball, dist_eq_norm]; linarith⟩
  obtain ⟨hψC, hψv, hψd⟩ := hψ (z, y) (hmem hρ₀ε).1 (hmem hρ₀ε).2
  simp only at hψv hψd
  have hJC := hJ.smooth (z, y) (hmem hρ₀J).1 (hmem hρ₀J).2 hzy
  have hJv := hJ.sub_le (z, y) (hmem hρ₀J).1 (hmem hρ₀J).2
  have hJd := hJ.deriv_le (z, y) (hmem hρ₀J).1 (hmem hρ₀J).2 hzy
  simp only at hJv
  have hΔ : ‖y - z‖ ≤ 4 * ρ₀ := by
    have := norm_sub_le (y - x₁) (z - x₁)
    rw [sub_sub_sub_cancel_right] at this; linarith
  have hεΔ : ε * ‖y - z‖ ≤ 1 / 2 := by
    calc ε * ‖y - z‖ ≤ 1 / 16 * (4 * 1) := by
          gcongr; linarith
      _ ≤ 1 / 2 := by norm_num
  obtain ⟨hψ0, -, hss⟩ := slope_err (x₁ := x₁) (d := d) (h := h) hzy hψv hεΔ
  have hPQ : ‖z + d • x₁‖ ≤ Q := by
    have := (cap_upper hρ hx hO hd hd1 hz4).2
    rw [O.norm_map] at this; linarith
  obtain ⟨hZ1, hZC1, -, -⟩ := capZ_deriv (c := c) hh hh1 hρ hx hO hd hd1 hz4
  obtain ⟨hZ2, hZC2, -, -⟩ := capZ_deriv (c := c) hh hh1 hρ hx hO hd hd1 hy4
  obtain ⟨hL, hβ⟩ := capZ_pair (c := c) hh hh1 hρ hx hO hd hd1 hz4 hy4
  set L := (capZD O h c q.1).prodMap (capZD O h c q.2)
  have hl1 : ‖capZD O h c q.1‖ ≤ √h * (7 + 2 / ρ) :=
    (capZ_deriv (c := c) hh hh1 hρ hx hO hd hd1 hz4).2.2.1
  have hl2 : ‖capZD O h c q.2‖ ≤ √h * (7 + 2 / ρ) :=
    (capZ_deriv (c := c) hh hh1 hρ hx hO hd hd1 hy4).2.2.1
  have hψF : HasFDerivAt ψ (fderiv ℝ ψ (z, y)) (z, y) :=
    (hψC.differentiableAt (by norm_num)).hasFDerivAt
  have hJF : HasFDerivAt J (fderiv ℝ J (z, y)) (z, y) :=
    (hJC.differentiableAt (by norm_num)).hasFDerivAt
  have hΨ := hasFDerivAt_capPsi hχ x₁ d h a hψF hψ0 hJF hzy
  obtain ⟨Dk, hDk, hDkle⟩ := capK_hasFDerivAt_le (θ := θ) (χ := χ) (O := O) (x₁ := x₁) (d := d)
    (c := c) (a := a) (ψ := ψ) (J := J) (q := q) hh.le hZ1 hZ2 hθ hθ01 hMθ hΨ hl1 hl2 hMθh
  have hsmooth : ContDiffAt ℝ 1 (capK θ χ O x₁ d h c a ψ J) q :=
    contDiffAt_capK hθ hZC1 hZC2 (contDiffAt_capPsi hχ x₁ d a hh hψC hψ0 hJC hzy)
  -- the chart geometry of the pair
  have hn : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hzy.symm)
  set r := √h with hr_def
  have hr : 0 < r := Real.sqrt_pos.2 hh
  set τ := ‖y - z‖ / r with hτ_def
  have hτ : 0 < τ := by positivity
  set sl := slope x₁ d h z (y - z) with hsl_def
  obtain ⟨hph, hDle⟩ := chart_pair_geom (q := q) hh hcz hcy
  set D := ‖q.1 - q.2‖ with hD_def
  have hD0 : 0 < D := norm_pos_iff.2 (sub_ne_zero.2 hq)
  set Ψv := capPsi χ x₁ d h a ψ J (z, y) with hΨv
  have hksz : |capK θ χ O x₁ d h c a ψ J q| ≤ rexp (-(sl * τ + τ ^ 2 / 2)) * (h * |Ψv|) := by
    have := abs_capK_le (χ := χ) (O := O) (x₁ := x₁) (d := d) (c := c) (a := a) (ψ := ψ)
      (J := J) hh.le hθ01 q
    rwa [hph] at this
  rw [hDk.fderiv]
  rw [hph] at hDkle
  have hσ : 0 ≤ ε + √h := by positivity
  have hA0 : 0 ≤ a4Const Q S := by
    unfold a4Const; have : 0 ≤ 1 + S := by linarith
    positivity
  have hY : h * |Ψv| ≤ 19 * Q ^ 3 * (ε + √h) * (1 + τ) / τ :=
    pair_size_le (χ := χ) (x₁ := x₁) (d := d) hh hh1 hzy hψv hεΔ hε.le hJv hCJ hG1 hGL hQ hCJQ
      hMQ haQ hPQ
  refine ⟨hsmooth, ?_⟩
  by_cases hs : |sl| ≤ S + τ / 8
  · have hX := pair_grad_le (G := gaussCut χ) (G' := deriv (gaussCut χ)) L hh hh1 hzy hψv hεΔ
      hε.le hε1 hψd hJv hJd hG1 hG' hGL hGL' hQ hCJQ hMQ haQ hPQ (by positivity) hZQ
      (by rw [mul_comm]; exact hL) (fun v => by rw [mul_comm (7 + 2 / ρ)]; exact hβ v)
    refine ⟨hksz.trans (combine_size hτ hS hs hD0 hDle hQ hσ hY), hDkle.trans ?_⟩
    exact combine_grad hτ hS hs hD0 hDle hQ hσ hX hY
  · replace hs := not_le.1 hs
    have h1 : ‖z + d • x₁‖ * (2 * ε * ‖y - z‖) / r ≤ τ / 8 := by
      have e : ‖z + d • x₁‖ * (2 * ε * ‖y - z‖) / r = 2 * (‖z + d • x₁‖ * ε) * τ := by
        rw [hτ_def]; ring
      rw [e]
      have k1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPQ hε.le) hτ.le
      have k2 := mul_le_mul_of_nonneg_right hεQ hτ.le
      linarith only [k1, k2]
    obtain ⟨hΨ0, hΨ'0⟩ := capPsi_far (a := a) (V' := fderiv ℝ ψ (z, y)) (J' := fderiv ℝ J (z, y))
      (j₀ := J (z, y)) (J := J) hGz hs (hss.trans h1) hτ.le rfl
    rw [← hΨv] at hΨ0
    constructor
    · refine hksz.trans ?_
      rw [hΨ0, abs_zero, mul_zero, mul_zero]; positivity
    · refine hDkle.trans ?_
      rw [hΨ0]
      erw [hΨ'0]
      simp only [ContinuousLinearMap.zero_comp, norm_zero, mul_zero, abs_zero, add_zero]
      positivity

/-- **Away from the cap the kernel vanishes near the point**: if `Z` sends either chart point
more than `2ρ₀` from `x₁`, the bump kills the kernel on a neighbourhood. -/
theorem capK_eventually_zero {θ : E3 → ℝ} {χ : ℝ → ℝ} {O : E3 ≃ₗᵢ[ℝ] E3} {x₁ : E3}
    {d h c a ρ₀ : ℝ} {ψ : E3 × E3 → E3} {J : E3 × E3 → ℝ}
    (hθ0 : ∀ x, x ∉ ball x₁ (2 * ρ₀) → θ x = 0) {q : E3 × E3}
    (hq : 2 * ρ₀ < ‖capZ O x₁ d h c q.1 - x₁‖ ∨ 2 * ρ₀ < ‖capZ O x₁ d h c q.2 - x₁‖) :
    capK θ χ O x₁ d h c a ψ J =ᶠ[𝓝 q] fun _ => 0 := by
  have hZ := continuous_capZ O x₁ d h c
  have hc1 : Continuous fun q : E3 × E3 => ‖capZ O x₁ d h c q.1 - x₁‖ :=
    ((hZ.comp continuous_fst).sub continuous_const).norm
  have hc2 : Continuous fun q : E3 × E3 => ‖capZ O x₁ d h c q.2 - x₁‖ :=
    ((hZ.comp continuous_snd).sub continuous_const).norm
  have hoff : ∀ x, 2 * ρ₀ < ‖x - x₁‖ → θ x = 0 := fun x hx =>
    hθ0 x (by rw [mem_ball, dist_eq_norm, not_lt]; exact hx.le)
  rcases hq with hq | hq
  · filter_upwards [(isOpen_lt continuous_const hc1).mem_nhds hq] with q' hq'
    rw [capK, hoff _ hq']; ring
  · filter_upwards [(isOpen_lt continuous_const hc2).mem_nhds hq] with q' hq'
    rw [capK, hoff _ hq']; ring

/-- **`A4`, proved**: the curved minus flat bracket on a thin cap, written in the chart, is a
kernel of rate `1/8` with any prescribed constant `A`, once the cap is small and `h` is small. -/
theorem a4 : A4Statement := by
  refine ⟨1 / 8, by norm_num, ?_⟩
  intro ρ d S a ρJ CJ x₁ O χ ψ hρ hx hd hd1 hO hχ hψ hρJ hCJ A hA
  obtain ⟨M, hM1, -, hG1, hG', hGL, hGL', hGz⟩ := gaussCut_bounds hχ
  have hS : 0 ≤ S := hχ.pos.le
  set Q := max (max (max 1 M) (max CJ |a|)) (max (3 * ρ) (7 + 2 / ρ)) with hQ_def
  have hQ : 1 ≤ Q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hMQ : M ≤ Q := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hCJQ : CJ ≤ Q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have haQ : |a| ≤ Q := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have hρQ : 3 * ρ ≤ Q := le_trans (le_max_left _ _) (le_max_right _ _)
  have hZQ : 7 + 2 / ρ ≤ Q := le_trans (le_max_right _ _) (le_max_right _ _)
  have hQ0 : 0 < Q := by linarith
  set K := a4Const Q S with hK_def
  have hK : 0 < K := by
    rw [hK_def]; unfold a4Const; have : 0 < 1 + S := by linarith
    positivity
  set e := A / (2 * K) with he_def
  have he : 0 < e := by positivity
  set ε := min (1 / (16 * Q)) e with hε_def
  have hε : 0 < ε := lt_min (by positivity) he
  have hεQ : 16 * Q * ε ≤ 1 := by
    have : ε ≤ 1 / (16 * Q) := min_le_left _ _
    calc 16 * Q * ε ≤ 16 * Q * (1 / (16 * Q)) := by gcongr
      _ = 1 := by field_simp
  have hεe : ε ≤ e := min_le_right _ _
  obtain ⟨ρε, hρε, hψε⟩ := hψ ε hε
  set ρ₀ := min (min (ρ / 8) 1) (min (ρε / 3) (ρJ / 3)) with hρ₀_def
  have hρ₀ : 0 < ρ₀ :=
    lt_min (lt_min (by positivity) one_pos) (lt_min (by positivity) (by positivity))
  have hρ₀8 : ρ₀ ≤ ρ / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ₀1 : ρ₀ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ₀ε : ρ₀ ≤ ρε / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ₀J : ρ₀ ≤ ρJ / 3 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro η hη hcap
  obtain ⟨θ, hθ, hθ01, hθ1, hθ0, Mθ, hMθ0, hMθ⟩ := exists_capBump x₁ hρ₀
  set h₀ := min 1 (min (e ^ 2) ((1 / (2 * Mθ * Q + 1)) ^ 2)) with hh₀_def
  have hh₀ : 0 < h₀ := lt_min one_pos (lt_min (by positivity) (by positivity))
  refine ⟨h₀, hh₀, ?_⟩
  rintro h ⟨hh, hhh₀⟩ J hJ
  have hh1 : h ≤ 1 := (hhh₀.trans_le (min_le_left _ _)).le
  have hsq : ∀ t : ℝ, 0 < t → h ≤ t ^ 2 → √h ≤ t := by
    intro t ht hle
    rw [show t = √(t ^ 2) from (Real.sqrt_sq ht.le).symm]; exact Real.sqrt_le_sqrt hle
  have hre : √h ≤ e :=
    hsq e he (hhh₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hrθ : √h ≤ 1 / (2 * Mθ * Q + 1) :=
    hsq _ (by positivity) (hhh₀.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have hMθh : 2 * Mθ * (√h * (7 + 2 / ρ)) ≤ 1 := by
    have h1 : 2 * Mθ * (√h * (7 + 2 / ρ)) ≤ 2 * Mθ * Q * √h := by
      have : √h * (7 + 2 / ρ) ≤ √h * Q := mul_le_mul_of_nonneg_left hZQ (Real.sqrt_nonneg _)
      nlinarith
    have h2 : 2 * Mθ * Q * √h ≤ 2 * Mθ * Q * (1 / (2 * Mθ * Q + 1)) :=
      mul_le_mul_of_nonneg_left hrθ (by positivity)
    have h3 : 2 * Mθ * Q * (1 / (2 * Mθ * Q + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    linarith
  have hKA : K * (ε + √h) ≤ A := by
    have : K * (ε + √h) ≤ K * (e + e) := by gcongr
    calc K * (ε + √h) ≤ K * (e + e) := this
      _ = A := by rw [he_def]; field_simp; ring
  set c := (1 + d) * ρ - η
  -- the pointwise bounds
  have hpt : ∀ q : E3 × E3, q.1 ≠ q.2 →
      ContDiffAt ℝ 1 (capK θ χ O x₁ d h c a ψ J) q ∧
      |capK θ χ O x₁ d h c a ψ J q| ≤ K * (ε + √h) * (rexp (-(‖q.1 - q.2‖ / 8)) / ‖q.1 - q.2‖) ∧
      ‖fderiv ℝ (capK θ χ O x₁ d h c a ψ J) q‖ ≤
        K * (ε + √h) * (rexp (-(‖q.1 - q.2‖ / 8)) / ‖q.1 - q.2‖ ^ 2) := by
    intro q hq
    by_cases hgood : ‖capZ O x₁ d h c q.1 - x₁‖ ≤ 2 * ρ₀ ∧ ‖capZ O x₁ d h c q.2 - x₁‖ ≤ 2 * ρ₀
    · exact capK_near hρ hx hd hd1 hO hχ hG1 hG' hGL hGL' hGz hQ hMQ hCJQ haQ hρQ hZQ hCJ hε hεQ
        hψε hJ hρ₀ (by linarith) hρ₀1 (by linarith) (by linarith) hθ hθ01 hMθ hh hh1 hMθh hq
        hgood.1 hgood.2
    · have hev := capK_eventually_zero (χ := χ) (a := a) (ψ := ψ) (J := J) hθ0
        (show 2 * ρ₀ < ‖capZ O x₁ d h c q.1 - x₁‖ ∨ 2 * ρ₀ < ‖capZ O x₁ d h c q.2 - x₁‖ by
          by_contra hc; push Not at hc; exact hgood ⟨hc.1, hc.2⟩)
      have hσ : 0 ≤ K * (ε + √h) := by positivity
      refine ⟨contDiffAt_const.congr_of_eventuallyEq hev, ?_, ?_⟩
      · rw [hev.eq_of_nhds, abs_zero]; positivity
      · rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; positivity
  refine ⟨capK θ χ O x₁ d h c a ψ J,
    ⟨hA.le, fun q hq => (hpt q hq).1, fun q hq => ?_, fun q hq => ?_⟩, ?_⟩
  · have hD : 0 < ‖q.1 - q.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hq)
    refine (hpt q hq).2.1.trans ?_
    rw [div_eq_mul_inv, ← mul_assoc, show ‖q.1 - q.2‖ / 8 = 1 / 8 * ‖q.1 - q.2‖ by ring]
    gcongr
  · have hD : 0 < ‖q.1 - q.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hq)
    refine (hpt q hq).2.2.trans ?_
    rw [div_eq_mul_inv, ← mul_assoc, show ‖q.1 - q.2‖ / 8 = 1 / 8 * ‖q.1 - q.2‖ by ring]
    gcongr
  -- the identity on the cap
  intro z hz y hy hzy
  have hin : ∀ w ∈ lensCap x₁ d ρ η, ‖w - x₁‖ < ρ₀ := fun w hw => by
    have := hcap hw; rwa [mem_ball, dist_eq_norm] at this
  have hzr := hin z hz
  have hyr := hin y hy
  have hz2 := (cap_upper hρ hx hO hd hd1 (z := z) (by linarith)).1
  have hy2 := (cap_upper hρ hx hO hd hd1 (z := y) (by linarith)).1
  have hZz : capZ O x₁ d h c (chart h c (O (z + d • x₁))) = z := by
    rw [capZ_eq_unZ]; exact unZ_chart O x₁ hh (by linarith)
  have hZy : capZ O x₁ d h c (chart h c (O (y + d • x₁))) = y := by
    rw [capZ_eq_unZ]; exact unZ_chart O x₁ hh (by linarith)
  have hθz : θ z = 1 := hθ1 z (by rw [mem_closedBall, dist_eq_norm]; exact hzr.le)
  have hθy : θ y = 1 := hθ1 y (by rw [mem_closedBall, dist_eq_norm]; exact hyr.le)
  rw [capK, hZz, hZy, hθz, hθy, capDepth_sub_div, capPsi]
  ring

end MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D
