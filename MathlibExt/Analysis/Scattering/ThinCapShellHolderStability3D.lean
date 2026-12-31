/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapShellInjectivity3D
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Quantitative Hölder stability for the curved 3D shell geodesic X-ray transform

This file upgrades the unconditional curved 3D scalar X-ray injectivity of
`ThinCapShellInjectivity3D` (`#1624`) to quantitative stability estimates by black-box reuse of
`a5_chart`, `a5_geodesic`, `a6_proved`, `chord_transfer_cases`, `sobolev_damped_le`, and
`shell_injective`, with zero modification of `A1`–`A7`.

## Main results

* `abs_capForm_le_of_bound`: quantitative generalization of `abs_capForm_le` when cone-chord
  integrals are bounded by `E ≥ 0` instead of vanishing identically.
* `sq_le_rpow_of_exp_family`: exact Carleman parameter balancing (`h = 2 D_max / log(1/E)`) turning
  the `h`-dependent coercivity inequality into an explicit `E ^ (3 / 8)` squared bound (`E ^ (3/16)`
  linear) with zero polylog overhead (absorbing `h^{-(k+2)}` via `Real.pow_div_factorial_le_exp`).
* `local_holder_stability_at_boundary_point`: **unconditional** local quantitative Hölder stability
  at any point `p ∈ S_R` of a `C³` metric `G` with strictly convex spheres (`3/(2c₀) M R < 1`),
  with explicit exponent `3 / 56`, for all Lipschitz functions `f` (no `f|_{S_R} = 0` needed).
* `outer_collar_holder_stability`: **unconditional** quantitative Hölder stability with explicit
  exponent `3 / 56` on an open outer collar `outerShell3D (R - σ) R` (`σ > 0` depending on
  `G, r₀, R, c₀, C, M`), obtained by finite compact subcover of `S_R`.
* `shell_peeling_step_holder_stability`: **unconditional** single-layer Hölder peeling step from
  `outerShell3D r R` to `outerShell3D (max r₀ (r - σ_r)) R` for any `r ∈ (r₀, R]`.
* `global_holder_stability_of_uniform_step`: iterates the peeling step across finitely many layers
  to yield global Hölder stability with exponent `(3 / 56) ^ N` on all of `outerShell3D r₀ R` under
  a uniform lower step radius `σ_min > 0`.
* `global_uniform_stability_of_lipschitz`: **unconditional** uniform global stability across all of
  `outerShell3D r₀ R` for uniformly bounded `L`-Lipschitz functions, via Arzelà–Ascoli compactness
  and `ThinCapShellInjectivity3D.shell_injective`.

## Honest scope and rate comparison

Explicit Hölder stability (`E ^ (3 / 56)`) is proved unconditionally on local boundary
neighborhoods and on a full outer collar `outerShell3D (R - σ) R`, and qualitative uniform
stability is proved unconditionally on the entire shell `outerShell3D r₀ R`. Extending the
explicit Hölder exponent globally down to `r₀` requires a uniform lower bound `σ_min > 0` on the
per-layer cap depth (`global_holder_stability_of_uniform_step`), because `#1624`'s `A6Statement`
provides a point-dependent `η₀ > 0`.

Honest rate comparison against the literature:

* **Stefanov–Uhlmann (2004)** (simple manifolds, global normal `ΨDO`): Lipschitz Sobolev stability
  `‖f‖_{L²} ≲ ‖N f‖_{H¹}`.
* **Uhlmann–Vasy (2016)** (local convex cap / strictly convex foliation, scattering `ΨDO` calculus):
  Lipschitz weighted-Sobolev stability `‖f‖_{L²} ≲ ‖I f‖_{H^{1/2}}`.
* **This module (local / outer collar)**: explicit Hölder stability
  `‖f‖_∞ ≲ (1 + M_f + L) E^{3/56}` from `sup |I f| ≤ E` on `B(p, δ) ∩ Ω` and `R - σ < ‖x‖ ≤ R`
  via elementary `H^{-1/2}` Carleman balancing + shifted mollification.
* **This module (global shell `outerShell3D r₀ R`)**: qualitative uniform stability `‖f‖_∞ < ε`
  from `sup |I f| ≤ δ(ε)` via Arzelà–Ascoli compactness + `#1624` injectivity.

The `E^{3/56}` rate is **not** sharp (microlocal scattering `ΨDO` inversion achieves Lipschitz
Sobolev stability); it is the elementary rate obtained by black-box reuse of `#1624`'s `H^{-1/2}`
Carleman coercivity without building a scattering `ΨDO` calculus.

## References

* P. Stefanov and G. Uhlmann, *Stability estimates for the X-ray transform of tensor fields and
  boundary rigidity*, Duke Math. J. 123 (2004), 445–467.
* G. Uhlmann and A. Vasy, *The inverse problem for the local geodesic ray transform*,
  Invent. Math. 205 (2016), 83–120.
* P. Stefanov, G. Uhlmann, and A. Vasy, *Local and global boundary rigidity and the geodesic X-ray
  transform in the normal gauge*, Ann. of Math. 194 (2021), 1–95 (strictly convex foliation
  layer-stripping framework).
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Real
open scoped ContDiff BoundedContinuousFunction
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.ThinCapChart3D
open MathlibExt.Analysis.Scattering.ThinCapTransferCover3D
open MathlibExt.Analysis.Scattering.ThinCapShellInjectivity3D
open MathlibExt.Analysis.Scattering.MetricDerivLipschitz3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ThinCapShellHolderStability3D

/-! ## Section 1: X-ray data bound and quantitative `capForm` estimate -/

/-- The geodesic X-ray integrals of `f` over all chords of `G` in `outerShell3D r₀ R` with both
endpoints on `S_R` are bounded in absolute value by `E`. -/
def ShellXRayBound (G : Form3D) (DG : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R : ℝ)
    (f : E3 → ℝ) (E : ℝ) : Prop :=
  ∀ (γ γ' γ'' : ℝ → E3) (a b : ℝ), a < b → ShellGeodesicOn G DG γ γ' γ'' r₀ R a b →
    ‖γ a‖ = R → ‖γ b‖ = R → |∫ t in a..b, f (γ t)| ≤ E

theorem shellXRayBound_zero_iff (G : Form3D) (DG : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R : ℝ)
    (f : E3 → ℝ) :
    ShellXRayBound G DG r₀ R f 0 ↔ ShellXRayVanishes G DG r₀ R f := by
  constructor
  · intro h γ γ' γ'' a b hab hγ hγa hγb
    exact abs_nonpos_iff.1 (h γ γ' γ'' a b hab hγ hγa hγb)
  · intro h γ γ' γ'' a b hab hγ hγa hγb
    rw [h γ γ' γ'' a b hab hγ hγa hγb, abs_zero]

/-- Maximum value of `capDepth x₀ d r η` on `lensCap x₀ d r η`, attained at `x₀`. -/
def capDepthMax (d r η : ℝ) : ℝ := (((1 + d) * r) ^ 2 - ((1 + d) * r - η) ^ 2) / 2

theorem capDepthMax_pos {d r η : ℝ} (hd : 0 ≤ d) (hr : 0 < r) (hη0 : 0 < η)
    (hη : η ≤ (1 + d) * r) : 0 < capDepthMax d r η := by
  unfold capDepthMax
  have h1 : 0 < (1 + d) * r := by positivity
  nlinarith

theorem capDepth_self_eq_max {x₀ : E3} {d r η : ℝ} (hd : 0 ≤ d) (hx : ‖x₀‖ = r) :
    capDepth x₀ d r η x₀ = capDepthMax d r η := by
  unfold capDepth capDepthMax
  have h1 : x₀ + d • x₀ = (1 + d) • x₀ := by rw [add_smul, one_smul]
  rw [h1, norm_smul, Real.norm_of_nonneg (by linarith), hx]

theorem capDepth_le_capDepthMax {x₀ z : E3} {d r η : ℝ} (hd : 0 ≤ d) (hx : ‖x₀‖ = r)
    (hz : z ∈ lensCap x₀ d r η) : capDepth x₀ d r η z ≤ capDepthMax d r η := by
  unfold capDepth capDepthMax
  have h1 : ‖z + d • x₀‖ ≤ (1 + d) * r := by
    calc ‖z + d • x₀‖ ≤ ‖z‖ + ‖d • x₀‖ := norm_add_le _ _
      _ = ‖z‖ + d * r := by rw [norm_smul, Real.norm_of_nonneg hd, hx]
      _ ≤ r + d * r := by linarith [hz.1]
      _ = (1 + d) * r := by ring
  have h2 : 0 ≤ ‖z + d • x₀‖ := norm_nonneg _
  nlinarith

/-- Inside the cap cone, `|chordIntegral|` is bounded by `E` whenever cone-chord integrals are. -/
lemma abs_chordIntegral_le_of_cone_bound {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ R d r η κ E : ℝ} {x₀ z v : E3} {f : E3 → ℝ}
    (hz : z ∈ lensCap x₀ d r η) (hcone : inner ℝ (z + d • x₀) v ^ 2 < 2 * κ * capDepth x₀ d r η z)
    (hE : 0 ≤ E)
    (hI : ∀ (γ γ' γ'' : ℝ → E3) (a b s : ℝ), a < b → ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b →
      ‖γ a‖ = R → ‖γ b‖ = R → s ∈ Icc a b → γ s ∈ lensCap x₀ d r η →
      InCapCone x₀ d r η κ (γ s) (γ' s) →
      |∫ t in a..b, (lensCap x₀ d r η).indicator f (γ t)| ≤ E) :
    |chordIntegral g Dg r₀ R ((lensCap x₀ d r η).indicator f) z v| ≤ E := by
  unfold chordIntegral
  split_ifs with h
  · obtain ⟨γ, γ', γ'', a, b, ha, hb, hγ, hz0, hv0, hγa, hγb, hIeq⟩ := h.choose_spec
    rw [hIeq]
    refine hI γ γ' γ'' a b 0 (ha.trans hb) hγ hγa hγb ⟨ha.le, hb.le⟩ (by rwa [hz0]) ?_
    change inner ℝ (γ 0 + d • x₀) (γ' 0) ^ 2 < 2 * κ * capDepth x₀ d r η (γ 0)
    rwa [hz0, hv0]
  · simpa using hE

/-- Quantitative `capForm` bound when cone-chord integrals are bounded by `E ≥ 0`.
Above the `O(h)` bottom layer, the error enters as `e^{2 D_max / h} * m * E`; inside the bottom
layer, the Carleman weight stays `≤ e^{S² / κ}` as in `abs_capForm_le`. -/
theorem abs_capForm_le_of_bound {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ R r c₀ C M d η S B h m E : ℝ} {x₀ : E3} {W : ℝ → E3 → Dir → ℝ} {f : E3 → ℝ}
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hd : 0 ≤ d) (hx : ‖x₀‖ = r)
    (hrR : r ≤ R) (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hh : 0 < h) (hE : 0 ≤ E)
    (hW : ∀ h z w, |W h z w| ≤ B)
    (hWs : ∀ z ∈ lensCap x₀ d r η, ∀ w, W h z w ≠ 0 →
      inner ℝ (z + d • x₀) (launch g z w) ^ 2 ≤ S ^ 2 * h)
    (hm : ∀ z, |(lensCap x₀ d r η).indicator f z| ≤ m)
    (hI : ∀ (γ γ' γ'' : ℝ → E3) (a b s : ℝ), a < b → ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b →
      ‖γ a‖ = R → ‖γ b‖ = R → s ∈ Icc a b → γ s ∈ lensCap x₀ d r η →
      InCapCone x₀ d r η (convexConst c₀ C M ((1 + d) * R)) (γ s) (γ' s) →
      |∫ t in a..b, (lensCap x₀ d r η).indicator f (γ t)| ≤ E) :
    |capForm g Dg r₀ R x₀ d r η W h ((lensCap x₀ d r η).indicator f)| ≤
      (volume : Measure E3).real (Metric.closedBall (0 : E3) r) *
        (Real.exp (S ^ 2 / convexConst c₀ C M ((1 + d) * R)) * m *
            (B * (m * (2 * ((1 + d) * R / √(convexConst c₀ C M ((1 + d) * R))))) *
              ((volume : Measure E3).toSphere.real univ)) +
          Real.exp (2 * capDepthMax d r η / h) * m *
            (B * E * ((volume : Measure E3).toSphere.real univ))) := by
  set κ := convexConst c₀ C M ((1 + d) * R) with hκdef
  have hκ : 0 < κ := div_pos (by linarith) hC
  have hR : 0 ≤ R := (norm_nonneg x₀).trans (hx.le.trans hrR)
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0)
  have hB : 0 ≤ B := (abs_nonneg _).trans
    (hW 0 0 ⟨EuclideanSpace.single 0 1, by simp⟩)
  set K_tail : ℝ := Real.exp (S ^ 2 / κ) * m *
    (B * (m * (2 * ((1 + d) * R / √κ))) * (volume : Measure E3).toSphere.real univ)
  set K_cone : ℝ := Real.exp (2 * capDepthMax d r η / h) * m *
    (B * E * (volume : Measure E3).toSphere.real univ)
  have hKt : 0 ≤ K_tail := by positivity
  have hKc : 0 ≤ K_cone := by positivity
  have hint_const : ∫ z, (Metric.closedBall (0 : E3) r).indicator (fun _ => K_tail + K_cone) z =
      (volume : Measure E3).real (Metric.closedBall (0 : E3) r) * (K_tail + K_cone) := by
    rw [integral_indicator_const _ Metric.isClosed_closedBall.measurableSet, smul_eq_mul]
  rw [← hint_const, capForm, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)) (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ lensCap x₀ d r η
  swap
  · rw [indicator_of_notMem hz, mul_zero, zero_mul, norm_zero]
    exact indicator_nonneg (fun _ _ => by positivity) _
  rw [indicator_of_mem (show z ∈ Metric.closedBall (0 : E3) r by simpa using hz.1)]
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases lt_or_ge (S ^ 2 * h) (2 * κ * capDepth x₀ d r η z) with h1 | h1
  · -- above the bottom layer, cone chords are bounded by `E`
    have hD : 2 * capDepth x₀ d r η z / h ≤ 2 * capDepthMax d r η / h := by
      gcongr
      exact capDepth_le_capDepthMax hd hx hz
    have h3 : ‖∫ w : Dir, W h z w * chordIntegral g Dg r₀ R ((lensCap x₀ d r η).indicator f) z
        (launch g z w) ∂(volume : Measure E3).toSphere‖ ≤
        B * E * (volume : Measure E3).toSphere.real univ := by
      refine norm_integral_le_of_norm_le_const (ae_of_all _ fun w => ?_)
      rw [norm_mul]
      by_cases hw : W h z w = 0
      · rw [hw, norm_zero, zero_mul]; positivity
      · exact mul_le_mul (hW h z w)
          (abs_chordIntegral_le_of_cone_bound hz (lt_of_le_of_lt (hWs z hz w hw) h1) hE hI)
          (norm_nonneg _) hB
    have hle : Real.exp (2 * capDepth x₀ d r η z / h) * |(lensCap x₀ d r η).indicator f z| *
        ‖∫ w : Dir, W h z w * chordIntegral g Dg r₀ R ((lensCap x₀ d r η).indicator f) z
          (launch g z w) ∂(volume : Measure E3).toSphere‖ ≤ K_cone :=
      mul_le_mul (mul_le_mul (Real.exp_le_exp.2 hD) (hm z) (abs_nonneg _)
        (Real.exp_pos _).le) h3 (norm_nonneg _) (by positivity)
    linarith
  · -- inside the bottom layer, the Carleman weight is bounded uniformly in `h`
    have h2 : 2 * capDepth x₀ d r η z / h ≤ S ^ 2 / κ := by
      rw [div_le_div_iff₀ hh hκ]; linarith
    have h3 : ‖∫ w : Dir, W h z w * chordIntegral g Dg r₀ R ((lensCap x₀ d r η).indicator f) z
        (launch g z w) ∂(volume : Measure E3).toSphere‖ ≤
        B * (m * (2 * ((1 + d) * R / √κ))) * (volume : Measure E3).toSphere.real univ := by
      refine norm_integral_le_of_norm_le_const (ae_of_all _ fun w => ?_)
      rw [norm_mul]
      exact mul_le_mul (hW h z w)
        (abs_chordIntegral_le hc₀ hC hM hd hx hrR hconv hg hm) (norm_nonneg _) hB
    have hle : Real.exp (2 * capDepth x₀ d r η z / h) * |(lensCap x₀ d r η).indicator f z| *
        ‖∫ w : Dir, W h z w * chordIntegral g Dg r₀ R ((lensCap x₀ d r η).indicator f) z
          (launch g z w) ∂(volume : Measure E3).toSphere‖ ≤ K_tail :=
      mul_le_mul (mul_le_mul (Real.exp_le_exp.2 h2) (hm z) (abs_nonneg _)
        (Real.exp_pos _).le) h3 (norm_nonneg _) (by positivity)
    linarith

/-! ## Section 2: Scaled shifted smooth mollifier on `ℝ³` -/

/-- Fixed smooth unit bump on `ℝ³` supported in `closedBall 0 1`. -/
def unitBump : ContDiffBump (0 : E3) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- Fixed `L¹`-normalized smooth mollifier kernel on `ℝ³`. -/
def unitMoll (x : E3) : ℝ := unitBump.normed volume x

/-- Shifted and rescaled mollifier centered at `c` with radius `ε`. -/
def shiftedMoll (c : E3) (ε : ℝ) (y : E3) : ℝ := (ε ^ 3)⁻¹ * unitMoll (ε⁻¹ • (y - c))

lemma unitMoll_nonneg (x : E3) : 0 ≤ unitMoll x := unitBump.nonneg_normed x

lemma contDiff_unitMoll : ContDiff ℝ ∞ unitMoll := unitBump.contDiff_normed

lemma hasCompactSupport_unitMoll : HasCompactSupport unitMoll :=
  unitBump.hasCompactSupport_normed

lemma integral_unitMoll : ∫ x, unitMoll x = 1 := unitBump.integral_normed

lemma unitMoll_eq_zero_of_ge {x : E3} (hx : 1 ≤ ‖x‖) : unitMoll x = 0 := by
  have h : x ∉ Function.support (unitBump.normed volume) := by
    rw [unitBump.support_normed_eq]
    change ¬ dist x 0 < 1
    rw [dist_zero_right]
    linarith
  exact Function.notMem_support.1 h

lemma shiftedMoll_nonneg {c : E3} {ε : ℝ} (hε : 0 < ε) (y : E3) :
    0 ≤ shiftedMoll c ε y :=
  mul_nonneg (inv_nonneg.2 (pow_nonneg hε.le 3)) (unitMoll_nonneg _)

lemma contDiff_shiftedMoll (c : E3) (ε : ℝ) : ContDiff ℝ ∞ (shiftedMoll c ε) := by
  unfold shiftedMoll
  exact contDiff_const.mul
    (contDiff_unitMoll.comp ((contDiff_id.sub contDiff_const).const_smul ε⁻¹))

lemma shiftedMoll_eq_zero_of_notMem {c : E3} {ε : ℝ} (hε : 0 < ε) {y : E3}
    (hy : y ∉ closedBall c ε) : shiftedMoll c ε y = 0 := by
  rw [mem_closedBall, dist_eq_norm, not_le] at hy
  have h1 : 1 ≤ ‖ε⁻¹ • (y - c)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le), inv_mul_eq_div,
      one_le_div hε]
    exact hy.le
  simp [shiftedMoll, unitMoll_eq_zero_of_ge h1]

lemma tsupport_shiftedMoll_subset {c : E3} {ε : ℝ} (hε : 0 < ε) :
    tsupport (shiftedMoll c ε) ⊆ closedBall c ε :=
  closure_minimal (fun _ hy => by_contra fun hnot => hy (shiftedMoll_eq_zero_of_notMem hε hnot))
    isClosed_closedBall

lemma hasCompactSupport_shiftedMoll {c : E3} {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (shiftedMoll c ε) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c ε)
    (subset_closure.trans (tsupport_shiftedMoll_subset hε))

lemma integral_shiftedMoll {c : E3} {ε : ℝ} (hε : 0 < ε) :
    ∫ y, shiftedMoll c ε y = 1 := by
  unfold shiftedMoll
  rw [integral_const_mul, integral_sub_right_eq_self (fun y => unitMoll (ε⁻¹ • y)) c,
    Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E3) unitMoll hε.le,
    finrank_euclideanSpace_fin, smul_eq_mul, integral_unitMoll, mul_one,
    inv_mul_cancel₀ (pow_pos hε 3).ne']

lemma integral_shiftedMoll_sq {c : E3} {ε : ℝ} (hε : 0 < ε) :
    ∫ y, (shiftedMoll c ε y) ^ 2 = (ε ^ 3)⁻¹ * ∫ x, (unitMoll x) ^ 2 := by
  have hfun : (fun y => (shiftedMoll c ε y) ^ 2) =
      fun y => ((ε ^ 3)⁻¹ ^ 2) * (unitMoll (ε⁻¹ • (y - c))) ^ 2 := by
    funext y; simp [shiftedMoll, mul_pow]
  rw [hfun, integral_const_mul,
    integral_sub_right_eq_self (fun y => (unitMoll (ε⁻¹ • y)) ^ 2) c,
    Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E3)
      (fun x => (unitMoll x) ^ 2) hε.le,
    finrank_euclideanSpace_fin, smul_eq_mul]
  have hne : ε ^ 3 ≠ 0 := (pow_pos hε 3).ne'
  field_simp

lemma fderiv_shiftedMoll_norm {c : E3} {ε : ℝ} (hε : 0 < ε) (y : E3) :
    ‖fderiv ℝ (shiftedMoll c ε) y‖ = (ε ^ 4)⁻¹ * ‖fderiv ℝ unitMoll (ε⁻¹ • (y - c))‖ := by
  have h1 : HasFDerivAt (fun w : E3 => ε⁻¹ • (w - c))
      (ε⁻¹ • ContinuousLinearMap.id ℝ E3) y :=
    ((hasFDerivAt_id y).sub_const c).const_smul ε⁻¹
  have h2 : HasFDerivAt unitMoll (fderiv ℝ unitMoll (ε⁻¹ • (y - c))) (ε⁻¹ • (y - c)) :=
    (contDiff_unitMoll.differentiable (by simp) _).hasFDerivAt
  have h3 : HasFDerivAt (shiftedMoll c ε)
      ((ε ^ 3)⁻¹ • ((fderiv ℝ unitMoll (ε⁻¹ • (y - c))).comp
        (ε⁻¹ • ContinuousLinearMap.id ℝ E3))) y :=
    (h2.comp y h1).const_mul (ε ^ 3)⁻¹
  rw [h3.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul,
    norm_smul, Real.norm_of_nonneg (by positivity)]
  have hne : ε ≠ 0 := hε.ne'
  congr 1
  field_simp

lemma integral_fderiv_shiftedMoll_sq {c : E3} {ε : ℝ} (hε : 0 < ε) :
    ∫ y, ‖fderiv ℝ (shiftedMoll c ε) y‖ ^ 2 =
      (ε ^ 5)⁻¹ * ∫ x, ‖fderiv ℝ unitMoll x‖ ^ 2 := by
  have hfun : (fun y => ‖fderiv ℝ (shiftedMoll c ε) y‖ ^ 2) =
      fun y => ((ε ^ 4)⁻¹ ^ 2) * ‖fderiv ℝ unitMoll (ε⁻¹ • (y - c))‖ ^ 2 := by
    funext y; rw [fderiv_shiftedMoll_norm hε y, mul_pow]
  rw [hfun, integral_const_mul,
    integral_sub_right_eq_self (fun y => ‖fderiv ℝ unitMoll (ε⁻¹ • y)‖ ^ 2) c,
    Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E3)
      (fun x => ‖fderiv ℝ unitMoll x‖ ^ 2) hε.le,
    finrank_euclideanSpace_fin, smul_eq_mul]
  have hne : ε ≠ 0 := hε.ne'
  field_simp

lemma integral_shiftedMoll_weighted_sq_le {c x₀ : E3} {d r ε : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1)
    (hc : closedBall c ε ⊆ closedBall (0 : E3) (r + 1)) (hd : 0 ≤ d) (hx : ‖x₀‖ = r) :
    ∫ y, (shiftedMoll c ε y * ‖y + d • x₀‖) ^ 2 ≤
      ((1 + d) * r + 1) ^ 2 * (ε ^ 3)⁻¹ * ∫ x, (unitMoll x) ^ 2 := by
  have hR0 : 0 ≤ (1 + d) * r + 1 := by
    have : 0 ≤ r := hx ▸ norm_nonneg x₀
    positivity
  have hint : Integrable (fun y => (shiftedMoll c ε y) ^ 2) :=
    ((continuous_pow 2).comp (contDiff_shiftedMoll c ε).continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_shiftedMoll hε).comp_left (g := fun t : ℝ => t ^ 2) (by simp))
  have hint2 : Integrable (fun y => (shiftedMoll c ε y * ‖y + d • x₀‖) ^ 2) := by
    refine (((contDiff_shiftedMoll c ε).continuous.mul
      (continuous_id.add continuous_const).norm).pow 2).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c ε) fun y hy => ?_
    by_contra hnot
    exact hy (by simp [shiftedMoll_eq_zero_of_notMem hε hnot])
  calc ∫ y, (shiftedMoll c ε y * ‖y + d • x₀‖) ^ 2
      ≤ ∫ y, ((1 + d) * r + 1) ^ 2 * (shiftedMoll c ε y) ^ 2 := by
        refine integral_mono hint2 (hint.const_mul _) fun y => ?_
        by_cases hy : y ∈ closedBall c ε
        · have hyr : ‖y‖ ≤ r + 1 := mem_closedBall_zero_iff.1 (hc hy)
          have hyn : ‖y + d • x₀‖ ≤ (1 + d) * r + 1 := by
            calc ‖y + d • x₀‖ ≤ ‖y‖ + ‖d • x₀‖ := norm_add_le _ _
              _ = ‖y‖ + d * r := by rw [norm_smul, Real.norm_of_nonneg hd, hx]
              _ ≤ (r + 1) + d * r := by linarith
              _ = (1 + d) * r + 1 := by ring
          rw [mul_pow, mul_comm (((1 + d) * r + 1) ^ 2)]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hyn 2) (sq_nonneg _)
        · rw [shiftedMoll_eq_zero_of_notMem hε hy]; simp
    _ = ((1 + d) * r + 1) ^ 2 * ((ε ^ 3)⁻¹ * ∫ x, (unitMoll x) ^ 2) := by
        rw [integral_const_mul, integral_shiftedMoll_sq hε]
    _ = ((1 + d) * r + 1) ^ 2 * (ε ^ 3)⁻¹ * ∫ x, (unitMoll x) ^ 2 := by ring

/-! ## Section 3: Exact Carleman parameter balancing (`E ^ (3 / 16)`) -/

/-- Exact exponential balancing without polylog loss: if for every `h ∈ (0, min h₀ 1)`,
`c * h ^ k * X ^ 2 ≤ exp (-Dmax / h) * A * h⁻¹ ^ 2 * (B₀ + B₁ * exp (2 * Dmax / h) * E)`,
then for `0 < E ≤ min (1/2) (exp (-4 * Dmax / min h₀ 1))`,
`X ^ 2 ≤ C_bal * A * (B₀ + B₁) * E ^ (3 / 8)`. -/
theorem sq_le_rpow_of_exp_family {c h₀ Dmax X A B₀ B₁ E : ℝ} {k : ℕ}
    (hc : 0 < c) (hh₀ : 0 < h₀) (hD : 0 < Dmax) (hA : 0 ≤ A) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hE0 : 0 < E) (hE : E ≤ min (1 / 2) (Real.exp (-4 * Dmax / min h₀ 1)))
    (hmain : ∀ h ∈ Ioo 0 (min h₀ 1),
      c * h ^ k * X ^ 2 ≤
        Real.exp (-Dmax / h) * (A * (1 / h) ^ 2) * (B₀ + B₁ * Real.exp (2 * Dmax / h) * E)) :
    X ^ 2 ≤ (c⁻¹ * (((k + 2).factorial : ℝ) * (4 / Dmax) ^ (k + 2))) *
      A * (B₀ + B₁) * E ^ (3 / 8 : ℝ) := by
  set h₁ := min h₀ 1
  have hh₁ : 0 < h₁ := lt_min hh₀ one_pos
  have hEhalf : E ≤ 1 / 2 := hE.trans (min_le_left _ _)
  have hEexp : E ≤ Real.exp (-4 * Dmax / h₁) := hE.trans (min_le_right _ _)
  have hlog : 0 < Real.log (1 / E) := Real.log_pos (by rw [one_lt_div hE0]; linarith)
  set h := 2 * Dmax / Real.log (1 / E)
  have hhpos : 0 < h := div_pos (by linarith) hlog
  have hlog_ge : 4 * Dmax / h₁ ≤ Real.log (1 / E) := by
    have h1 : Real.exp (4 * Dmax / h₁) ≤ 1 / E := by
      rw [le_div_iff₀ hE0]
      calc Real.exp (4 * Dmax / h₁) * E
          ≤ Real.exp (4 * Dmax / h₁) * Real.exp (-4 * Dmax / h₁) :=
            mul_le_mul_of_nonneg_left hEexp (Real.exp_pos _).le
        _ = Real.exp (4 * Dmax / h₁ + -4 * Dmax / h₁) := (Real.exp_add _ _).symm
        _ = 1 := by
            have h0 : 4 * Dmax / h₁ + -4 * Dmax / h₁ = 0 := by ring
            rw [h0, Real.exp_zero]
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hhlt : h < h₁ := by
    rw [div_lt_iff₀ hlog]
    have h3 : 4 * Dmax ≤ h₁ * Real.log (1 / E) := by
      have := mul_le_mul_of_nonneg_left hlog_ge hh₁.le
      rwa [mul_div_cancel₀ _ hh₁.ne'] at this
    linarith
  have hm := hmain h ⟨hhpos, hhlt⟩
  have hfact : (1 / h) ^ (k + 2) ≤
      (((k + 2).factorial : ℝ) * (4 / Dmax) ^ (k + 2)) * Real.exp (Dmax / (4 * h)) := by
    have hx : 0 ≤ Dmax / (4 * h) := by positivity
    have hpf := Real.pow_div_factorial_le_exp (Dmax / (4 * h)) hx (k + 2)
    have hfacp : (0 : ℝ) < ((k + 2).factorial : ℝ) := by positivity
    have h1 : (Dmax / (4 * h)) ^ (k + 2) ≤ ((k + 2).factorial : ℝ) * Real.exp (Dmax / (4 * h)) := by
      rw [mul_comm ((k + 2).factorial : ℝ)]; exact (div_le_iff₀ hfacp).1 hpf
    have h2 : (1 / h) ^ (k + 2) = (4 / Dmax) ^ (k + 2) * (Dmax / (4 * h)) ^ (k + 2) := by
      rw [← mul_pow]; congr 1; field_simp
    rw [h2]
    calc (4 / Dmax) ^ (k + 2) * (Dmax / (4 * h)) ^ (k + 2)
        ≤ (4 / Dmax) ^ (k + 2) * (((k + 2).factorial : ℝ) * Real.exp (Dmax / (4 * h))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (((k + 2).factorial : ℝ) * (4 / Dmax) ^ (k + 2)) * Real.exp (Dmax / (4 * h)) := by ring
  have hDh : Dmax / h = -(1 / 2) * Real.log E := by
    have hne : Dmax ≠ 0 := hD.ne'
    have h1 : Real.log (1 / E) = -Real.log E := by rw [one_div, Real.log_inv]
    simp only [h]
    rw [h1]; field_simp
  have hexp1 : Real.exp (-(3 / 4) * Dmax / h) = E ^ (3 / 8 : ℝ) := by
    rw [show -(3 / 4) * Dmax / h = -(3 / 4) * (Dmax / h) by ring, hDh,
      Real.rpow_def_of_pos hE0]
    congr 1; ring
  have hexp2 : Real.exp ((5 / 4) * Dmax / h) * E = E ^ (3 / 8 : ℝ) := by
    rw [show (5 / 4) * Dmax / h = (5 / 4) * (Dmax / h) by ring, hDh,
      Real.rpow_def_of_pos hE0]
    nth_rw 2 [← Real.exp_log hE0]
    rw [← Real.exp_add]
    congr 1; ring
  have hcomb : Real.exp (-Dmax / h) * (1 / h) ^ (k + 2) *
      (B₀ + B₁ * Real.exp (2 * Dmax / h) * E) ≤
      (((k + 2).factorial : ℝ) * (4 / Dmax) ^ (k + 2)) * (B₀ + B₁) * E ^ (3 / 8 : ℝ) := by
    have hposB : 0 ≤ B₀ + B₁ * Real.exp (2 * Dmax / h) * E := by positivity
    calc Real.exp (-Dmax / h) * (1 / h) ^ (k + 2) * (B₀ + B₁ * Real.exp (2 * Dmax / h) * E)
        ≤ Real.exp (-Dmax / h) *
            ((((k + 2).factorial : ℝ) * (4 / Dmax) ^ (k + 2)) * Real.exp (Dmax / (4 * h))) *
            (B₀ + B₁ * Real.exp (2 * Dmax / h) * E) := by
          gcongr
      _ = (((k + 2).factorial : ℝ) * (4 / Dmax) ^ (k + 2)) *
            (B₀ * (Real.exp (-Dmax / h) * Real.exp (Dmax / (4 * h))) +
              B₁ * ((Real.exp (-Dmax / h) * Real.exp (Dmax / (4 * h)) *
                Real.exp (2 * Dmax / h)) * E)) := by ring
      _ = (((k + 2).factorial : ℝ) * (4 / Dmax) ^ (k + 2)) *
            (B₀ * Real.exp (-(3 / 4) * Dmax / h) +
              B₁ * (Real.exp ((5 / 4) * Dmax / h) * E)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 2 <;> congr 1 <;> [skip; congr 1] <;> congr 1 <;> ring
      _ = (((k + 2).factorial : ℝ) * (4 / Dmax) ^ (k + 2)) * (B₀ + B₁) * E ^ (3 / 8 : ℝ) := by
          rw [hexp1, hexp2]; ring
  have hchk : 0 < c * h ^ k := by positivity
  have hdiv : X ^ 2 ≤ c⁻¹ * (Real.exp (-Dmax / h) * (1 / h) ^ (k + 2) *
      (B₀ + B₁ * Real.exp (2 * Dmax / h) * E)) * A := by
    have hpow : (1 / h) ^ (k + 2) = (h ^ k)⁻¹ * (1 / h) ^ 2 := by
      rw [pow_add, one_div, inv_pow]
    rw [hpow]
    have h1 := mul_le_mul_of_nonneg_left hm (inv_nonneg.2 hchk.le)
    have h2 : (c * h ^ k)⁻¹ * (c * h ^ k * X ^ 2) = X ^ 2 := by field_simp
    rw [h2] at h1
    refine h1.trans_eq ?_
    field_simp
  calc X ^ 2
      ≤ c⁻¹ * (Real.exp (-Dmax / h) * (1 / h) ^ (k + 2) *
          (B₀ + B₁ * Real.exp (2 * Dmax / h) * E)) * A := hdiv
    _ ≤ c⁻¹ * ((((k + 2).factorial : ℝ) * (4 / Dmax) ^ (k + 2)) *
          (B₀ + B₁) * E ^ (3 / 8 : ℝ)) * A := by gcongr
    _ = (c⁻¹ * (((k + 2).factorial : ℝ) * (4 / Dmax) ^ (k + 2))) *
          A * (B₀ + B₁) * E ^ (3 / 8 : ℝ) := by ring

/-! ## Section 4: Shifted inward mollifier geometry and single-cap Hölder stability -/

/-- The inward radial pushforward `u = D e(p)(-r⁻¹ • p)` gives a strictly negative directional
derivative of `y ↦ ‖e.symm y‖²` at `e p`, hence on a ball around `e p`. -/
lemma exists_inward_mollifier_nbhd {G g : Form3D} {r₀ R' r ρ η : ℝ} {p : E3}
    {e : OpenPartialHomeomorph E3 E3}
    (hch : CapChart G r p e g ρ) (hgm_ρ : 0 < ρ) (hgm_x : ‖e p‖ = ρ)
    (hr : 0 < r) (hp : ‖p‖ = r) (hη0 : 0 < η) (hη : η ≤ ρ / 2)
    (hcapW : ∀ y ∈ lensCap (e p) 1 ρ η, y ∈ e.target ∧ r₀ < ‖e.symm y‖ ∧ ‖e.symm y‖ < R') :
    ∃ (u : E3) (r_nbhd ε_max L_symm K_sh : ℝ),
      0 < r_nbhd ∧ 0 < ε_max ∧ ε_max ≤ 1 ∧ 0 ≤ L_symm ∧ 0 < K_sh ∧
      closedBall (e p) r_nbhd ⊆ e.target ∧
      (∀ y ∈ closedBall (e p) r_nbhd, capDepthMax 1 ρ η / 2 ≤ capDepth (e p) 1 ρ η y) ∧
      (∀ y ∈ closedBall (e p) r_nbhd, y ∈ closedBall (0 : E3) (ρ + 1)) ∧
      (∀ y ∈ closedBall (e p) r_nbhd, r₀ < ‖e.symm y‖ ∧ ‖e.symm y‖ < R') ∧
      (∀ y₁ ∈ closedBall (e p) r_nbhd, ∀ y₂ ∈ closedBall (e p) r_nbhd,
        ‖e.symm y₁ - e.symm y₂‖ ≤ L_symm * ‖y₁ - y₂‖) ∧
      (∀ y₀ ∈ ball (e p) (r_nbhd / 2), ‖e.symm y₀‖ ≤ r →
        ∀ ε ∈ Ioc 0 ε_max,
          let c := y₀ + (K_sh * ε) • u
          closedBall c ε ⊆ closedBall (e p) r_nbhd ∧
          (∀ y ∈ closedBall c ε, ‖e.symm y‖ < r) ∧
          (∀ y ∈ closedBall c ε, ‖y - y₀‖ ≤ (K_sh * ‖u‖ + 1) * ε)) := by
  set x₁ := e p
  have hx₁ : x₁ ∈ e.target := e.map_source hch.mem
  have hDpos : 0 < capDepthMax 1 ρ η := capDepthMax_pos zero_le_one hgm_ρ hη0 (by linarith)
  -- `e` and `e.symm` are `C¹` at `p` and `x₁`
  have hde : HasFDerivAt e (fderiv ℝ e p) p :=
    (hch.smooth.contDiffAt (e.open_source.mem_nhds hch.mem)).differentiableAt (by simp)
      |>.hasFDerivAt
  have hdes : HasFDerivAt e.symm (fderiv ℝ e.symm x₁) x₁ :=
    (hch.smooth_symm.contDiffAt (e.open_target.mem_nhds hx₁)).differentiableAt (by simp)
      |>.hasFDerivAt
  have hcomp : (fderiv ℝ e.symm x₁).comp (fderiv ℝ e p) = ContinuousLinearMap.id ℝ E3 := by
    have h1 : HasFDerivAt (e.symm ∘ e) ((fderiv ℝ e.symm x₁).comp (fderiv ℝ e p)) p :=
      hdes.comp p hde
    have h2 : (e.symm ∘ e) =ᶠ[𝓝 p] id := by
      filter_upwards [e.open_source.mem_nhds hch.mem] with z hz using e.left_inv hz
    exact (h1.congr_of_eventuallyEq h2.symm).unique (hasFDerivAt_id p)
  set v₀ : E3 := -(r⁻¹ • p)
  set u : E3 := fderiv ℝ e p v₀
  have hdu : fderiv ℝ e.symm x₁ u = v₀ := by
    have := congrArg (fun L : E3 →L[ℝ] E3 => L v₀) hcomp
    simpa [u] using this
  -- `φ(y) = ‖e.symm y‖²` is smooth on `e.target`, with `Dφ(x₁) u = -2 r`
  set φ : E3 → ℝ := fun y => ‖e.symm y‖ ^ 2
  have hφ_cd : ContDiffOn ℝ ∞ φ e.target := hch.smooth_symm.norm_sq (𝕜 := ℝ)
  have hφ_at : HasFDerivAt φ ((2 : ℕ) • ((innerSL ℝ p).comp (fderiv ℝ e.symm x₁))) x₁ := by
    have h1 := hdes.norm_sq
    rw [e.left_inv hch.mem] at h1
    exact h1
  have hφ_u : fderiv ℝ φ x₁ u = -2 * r := by
    rw [hφ_at.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, hdu, v₀, nsmul_eq_mul, Nat.cast_ofNat,
      innerSL_apply_apply, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, hp]
    field_simp
  -- Continuity of `fderiv ℝ φ` and `fderiv ℝ e.symm` on `e.target`
  have hφ_fd_cont : ContinuousAt (fderiv ℝ φ) x₁ :=
    (hφ_cd.continuousOn_fderiv_of_isOpen e.open_target (by simp)).continuousAt
      (e.open_target.mem_nhds hx₁)
  have hes_fd_cont : ContinuousAt (fderiv ℝ e.symm) x₁ :=
    (hch.smooth_symm.continuousOn_fderiv_of_isOpen e.open_target (by simp)).continuousAt
      (e.open_target.mem_nhds hx₁)
  have hcap_x₁ : x₁ ∈ lensCap x₁ 1 ρ η := by
    refine ⟨by simpa [x₁] using hgm_x.le, ?_⟩
    have h1 : x₁ + (1 : ℝ) • x₁ = (2 : ℝ) • x₁ := by rw [one_smul, ← two_smul ℝ x₁]
    rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num), hgm_x]
    linarith
  have hW_x₁ := hcapW x₁ hcap_x₁
  have h_ev_t : ∀ᶠ y in 𝓝 x₁, y ∈ e.target := e.open_target.mem_nhds hx₁
  have h_ev_D : ∀ᶠ y in 𝓝 x₁, capDepthMax 1 ρ η / 2 < capDepth x₁ 1 ρ η y := by
    refine (contDiff_capDepth.continuous.continuousAt).eventually (lt_mem_nhds ?_)
    rw [capDepth_self_eq_max zero_le_one hgm_x]; linarith
  have h_ev_b : ∀ᶠ y in 𝓝 x₁, ‖y‖ < ρ + 1 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by linarith [hgm_x]))
  have h_ev_sh : ∀ᶠ y in 𝓝 x₁, r₀ < ‖e.symm y‖ ∧ ‖e.symm y‖ < R' := by
    have hcn : ContinuousAt (fun y => ‖e.symm y‖) x₁ :=
      continuous_norm.continuousAt.comp hdes.continuousAt
    exact (hcn.eventually (lt_mem_nhds hW_x₁.2.1)).and (hcn.eventually (gt_mem_nhds hW_x₁.2.2))
  have h_ev_φu : ∀ᶠ y in 𝓝 x₁, fderiv ℝ φ y u < -r := by
    have hc : ContinuousAt (fun y => fderiv ℝ φ y u) x₁ :=
      (ContinuousLinearMap.apply ℝ ℝ u).continuous.continuousAt.comp hφ_fd_cont
    exact hc.eventually (gt_mem_nhds (by linarith [hφ_u]))
  set C_nrm : ℝ := ‖fderiv ℝ φ x₁‖ + 1
  set L_symm : ℝ := ‖fderiv ℝ e.symm x₁‖ + 1
  have h_ev_φn : ∀ᶠ y in 𝓝 x₁, ‖fderiv ℝ φ y‖ < C_nrm :=
    (continuous_norm.continuousAt.comp hφ_fd_cont).eventually
      (gt_mem_nhds (lt_add_one ‖fderiv ℝ φ x₁‖))
  have h_ev_esn : ∀ᶠ y in 𝓝 x₁, ‖fderiv ℝ e.symm y‖ < L_symm :=
    (continuous_norm.continuousAt.comp hes_fd_cont).eventually
      (gt_mem_nhds (lt_add_one ‖fderiv ℝ e.symm x₁‖))
  have h_all :=
    h_ev_t.and (h_ev_D.and (h_ev_b.and (h_ev_sh.and (h_ev_φu.and (h_ev_φn.and h_ev_esn)))))
  obtain ⟨r_ball, hr_ball, hball⟩ := Metric.eventually_nhds_iff_ball.1 h_all
  set r_nbhd : ℝ := r_ball / 2
  have hr_nbhd : 0 < r_nbhd := by positivity
  have hcb_sub : closedBall x₁ r_nbhd ⊆ ball x₁ r_ball :=
    closedBall_subset_ball (by dsimp only [r_nbhd]; linarith)
  set K_sh : ℝ := (2 * C_nrm) / r + 1
  have hCnrm_pos : 0 < C_nrm := by positivity
  have hKsh_pos : 0 < K_sh := by positivity
  set ε_max : ℝ := min 1 (r_nbhd / (2 * (K_sh * ‖u‖ + 1)))
  have hεmax_pos : 0 < ε_max := lt_min one_pos (div_pos hr_nbhd (by positivity))
  have h_lips_es : ∀ y₁ ∈ closedBall x₁ r_nbhd, ∀ y₂ ∈ closedBall x₁ r_nbhd,
      ‖e.symm y₁ - e.symm y₂‖ ≤ L_symm * ‖y₁ - y₂‖ := by
    intro y₁ hy₁ y₂ hy₂
    refine (convex_closedBall x₁ r_nbhd).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => (hch.smooth_symm.contDiffAt (e.open_target.mem_nhds
        (hball y (hcb_sub hy)).1)).differentiableAt (by simp))
      (fun y hy => (hball y (hcb_sub hy)).2.2.2.2.2.2.le) hy₂ hy₁
  have h_lips_φ : ∀ y₁ ∈ closedBall x₁ r_nbhd, ∀ y₂ ∈ closedBall x₁ r_nbhd,
      |φ y₁ - φ y₂| ≤ C_nrm * ‖y₁ - y₂‖ := by
    intro y₁ hy₁ y₂ hy₂
    simpa only [Real.norm_eq_abs] using
      (convex_closedBall x₁ r_nbhd).norm_image_sub_le_of_norm_fderiv_le
        (fun y hy => (hφ_cd.contDiffAt (e.open_target.mem_nhds
          (hball y (hcb_sub hy)).1)).differentiableAt (by simp))
        (fun y hy => (hball y (hcb_sub hy)).2.2.2.2.2.1.le) hy₂ hy₁
  refine ⟨u, r_nbhd, ε_max, L_symm, K_sh, hr_nbhd, hεmax_pos, min_le_left _ _, by positivity,
    hKsh_pos, fun y hy => (hball y (hcb_sub hy)).1,
    fun y hy => (hball y (hcb_sub hy)).2.1.le,
    fun y hy => mem_closedBall_zero_iff.2 (hball y (hcb_sub hy)).2.2.1.le,
    fun y hy => (hball y (hcb_sub hy)).2.2.2.1, h_lips_es, ?_⟩
  intro y₀ hy₀ hy₀r ε hε
  set c : E3 := y₀ + (K_sh * ε) • u
  have hstep_le : (K_sh * ‖u‖ + 1) * ε ≤ r_nbhd / 2 := by
    have h1 : ε ≤ r_nbhd / (2 * (K_sh * ‖u‖ + 1)) := hε.2.trans (min_le_right _ _)
    have h2 : 0 < K_sh * ‖u‖ + 1 := by positivity
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hc_sub : closedBall c ε ⊆ closedBall x₁ r_nbhd := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy ⊢
    rw [mem_ball, dist_eq_norm] at hy₀
    have htri : ‖y - x₁‖ ≤ ‖y - c‖ + ‖c - y₀‖ + ‖y₀ - x₁‖ := by
      calc ‖y - x₁‖ = ‖(y - c) + (c - y₀) + (y₀ - x₁)‖ := by abel_nf
        _ ≤ ‖(y - c) + (c - y₀)‖ + ‖y₀ - x₁‖ := norm_add_le _ _
        _ ≤ ‖y - c‖ + ‖c - y₀‖ + ‖y₀ - x₁‖ := by gcongr; exact norm_add_le _ _
    have hcy : ‖c - y₀‖ = K_sh * ε * ‖u‖ := by
      simp [c, norm_smul, Real.norm_of_nonneg (mul_nonneg hKsh_pos.le hε.1.le)]
    nlinarith
  have h_dist_y₀ : ∀ y ∈ closedBall c ε, ‖y - y₀‖ ≤ (K_sh * ‖u‖ + 1) * ε := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    have hcy : ‖c - y₀‖ = K_sh * ε * ‖u‖ := by
      simp [c, norm_smul, Real.norm_of_nonneg (mul_nonneg hKsh_pos.le hε.1.le)]
    calc ‖y - y₀‖ = ‖(y - c) + (c - y₀)‖ := by abel_nf
      _ ≤ ‖y - c‖ + ‖c - y₀‖ := norm_add_le _ _
      _ ≤ ε + K_sh * ε * ‖u‖ := by linarith
      _ = (K_sh * ‖u‖ + 1) * ε := by ring
  have hφ_c : φ c ≤ φ y₀ - r * (K_sh * ε) := by
    set T : ℝ := K_sh * ε
    have hT : 0 < T := mul_pos hKsh_pos hε.1
    set g1 : ℝ → ℝ := fun t => φ (y₀ + t • u)
    have hseg : ∀ t ∈ Icc (0 : ℝ) T, y₀ + t • u ∈ closedBall x₁ r_nbhd := by
      intro t ht
      rw [mem_closedBall, dist_eq_norm]
      rw [mem_ball, dist_eq_norm] at hy₀
      calc ‖(y₀ + t • u) - x₁‖ = ‖(y₀ - x₁) + t • u‖ := by abel_nf
        _ ≤ ‖y₀ - x₁‖ + ‖t • u‖ := norm_add_le _ _
        _ = ‖y₀ - x₁‖ + t * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
        _ ≤ ‖y₀ - x₁‖ + T * ‖u‖ := by gcongr; exact ht.2
        _ ≤ r_nbhd / 2 + (K_sh * ‖u‖ + 1) * ε := by nlinarith [hε.1]
        _ ≤ r_nbhd := by linarith
    have hderiv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt g1 (fderiv ℝ φ (y₀ + t • u) u) t := by
      intro t ht
      have hfd := (hφ_cd.contDiffAt (e.open_target.mem_nhds
        (hball _ (hcb_sub (hseg t ht))).1)).differentiableAt (by simp) |>.hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => y₀ + s • u) u t := by
        simpa using (hasDerivAt_id t).smul_const u |>.const_add y₀
      exact hfd.comp_hasDerivAt t hline
    have hcont : ContinuousOn g1 (Icc 0 T) :=
      fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g1 hT hcont
      (fun t ht => (hderiv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
    have hderξ : deriv g1 ξ = fderiv ℝ φ (y₀ + ξ • u) u :=
      (hderiv ξ (Ioo_subset_Icc_self hξ)).deriv
    have hneg : fderiv ℝ φ (y₀ + ξ • u) u < -r :=
      (hball _ (hcb_sub (hseg ξ (Ioo_subset_Icc_self hξ)))).2.2.2.2.1
    rw [sub_zero] at hslope
    have hdiff : (g1 T - g1 0) / T < -r := by
      rw [← hslope, hderξ]; exact hneg
    have hmul : g1 T - g1 0 < -r * T := by rwa [div_lt_iff₀ hT] at hdiff
    have hg0 : g1 0 = φ y₀ := by simp [g1]
    have hgT : g1 T = φ c := by simp [g1, c, T]
    linarith
  refine ⟨hc_sub, ?_, h_dist_y₀⟩
  intro y hy
  have hc_mem : c ∈ closedBall x₁ r_nbhd := hc_sub (mem_closedBall_self hε.1.le)
  have hφ_y : φ y ≤ φ c + C_nrm * ε := by
    have h1 := h_lips_φ y (hc_sub hy) c hc_mem
    have h2 : ‖y - c‖ ≤ ε := by simpa [mem_closedBall, dist_eq_norm] using hy
    have h3 : φ y - φ c ≤ |φ y - φ c| := le_abs_self _
    nlinarith
  have hφ_y₀ : φ y₀ ≤ r ^ 2 := by
    dsimp only [φ]
    exact pow_le_pow_left₀ (norm_nonneg _) hy₀r 2
  have hlt_sq : ‖e.symm y‖ ^ 2 < r ^ 2 := by
    have hK_eq : r * (K_sh * ε) = (2 * C_nrm + r) * ε := by
      dsimp only [K_sh]; field_simp
    have hpos : 0 < (C_nrm + r) * ε := mul_pos (by linarith) hε.1
    change φ y < r ^ 2
    linarith
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero).1 hlt_sq

/-! ## Section 5: `f_cut` reuse of `chord_transfer_cases` for nonzero shell data -/

/-- Quantitative version of `chord_transfer`: applying `chord_transfer_cases` to
`f_cut := {z | ‖z‖ < r}.indicator f` bounds every cone-chord integral of `capF e r f` by
`E_data + L_max * E_outer`. -/
theorem cap_cone_bound_of_shell_bound (h5g : A5GeodesicStatement) {G g : Form3D}
    {r₀ R R' r c₀ C M K c₀' C' M' K' ρ η cg Cg Mg Kg E_data E_outer : ℝ} {p : E3}
    {e : OpenPartialHomeomorph E3 E3} {f : E3 → ℝ}
    (hG : SmoothMetric G) (hgm : GoodMetric g ρ (e p) cg Cg Mg Kg) (hch : CapChart G r p e g ρ)
    (hr₀ : 0 < r₀) (hr₀r : r₀ < r) (hrR : r ≤ R) (hRR' : R ≤ R')
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hg : CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hK0 : 0 ≤ K) (hK : DerivLipschitz (metricDeriv G) R K)
    (hc₀' : 0 < c₀') (hC' : 0 < C') (hM' : 0 ≤ M')
    (hg' : CollarMetricBounds G (metricDeriv G) r₀ R' c₀' C' M')
    (hconv' : 3 / (2 * c₀') * M' * R' < 1) (hK0' : 0 ≤ K')
    (hK' : DerivLipschitz (metricDeriv G) R' K')
    (hη : η ≤ ρ / 2)
    (hcapW : ∀ y ∈ lensCap (e p) 1 ρ η, y ∈ e.target ∧ r₀ < ‖e.symm y‖ ∧ ‖e.symm y‖ < R')
    (hfc : ContinuousOn f (outerShell3D r₀ R))
    (hEd : 0 ≤ E_data) (hEo : 0 ≤ E_outer)
    (hI : ShellXRayBound G (metricDeriv G) r₀ R f E_data)
    (houter : ∀ z ∈ outerShell3D r₀ R, r ≤ ‖z‖ → |f z| ≤ E_outer)
    (γ γ' γ'' : ℝ → E3) (a b s : ℝ) (hab : a < b)
    (hγ : ShellGeodesicOn g (metricDeriv g) γ γ' γ'' (ρ / 2) (2 * ρ) a b)
    (hγa : ‖γ a‖ = 2 * ρ) (hγb : ‖γ b‖ = 2 * ρ) (hs : s ∈ Icc a b)
    (hcone : InCapCone (e p) 1 ρ η (convexConst cg Cg Mg ((1 + 1) * (2 * ρ))) (γ s) (γ' s)) :
    |∫ t in a..b, capF e r f (e p) ρ η (γ t)| ≤
      E_data + (2 * (R / √(convexConst c₀ C M R))) * E_outer := by
  set f_cut : E3 → ℝ := {z : E3 | ‖z‖ < r}.indicator f
  have hcap_eq : capF e r f (e p) ρ η = capF e r f_cut (e p) ρ η := by
    funext y
    simp only [capF, f_cut]
    by_cases hy : y ∈ lensCap (e p) 1 ρ η
    · rw [indicator_of_mem hy, indicator_of_mem hy]
      split_ifs with hr'
      · rw [indicator_of_mem hr']
      · rfl
    · rw [indicator_of_notMem hy, indicator_of_notMem hy]
  have hf_cut0 : ∀ z ∈ outerShell3D r₀ R, r < ‖z‖ → f_cut z = 0 := fun z _ hz =>
    indicator_of_notMem (not_lt.2 hz.le) _
  have hκG : 0 < convexConst c₀ C M R := div_pos (by linarith) hC
  have hRpos : 0 < R := hr₀.trans (hr₀r.trans_le hrR)
  have hLnonneg : 0 ≤ 2 * (R / √(convexConst c₀ C M R)) := by positivity
  rw [hcap_eq]
  rcases chord_transfer_cases h5g hG hgm hch hr₀ hr₀r hrR hRR' hc₀ hC hM hg hconv hK0 hK hc₀' hC'
    hM' hg' hconv' hK0' hK' hη hcapW hf_cut0 γ γ' γ'' a b s hab hγ hγa hγb hs hcone with
    h0 | ⟨ξ, ξ', ξ'', a', b', -, hab', hξ, hξa, hξb, -, hint⟩
  · rw [h0, abs_zero]; positivity
  · rw [hint]
    have hξc : ContinuousOn ξ (Icc a' b') := fun t ht => (hξ.hasDeriv_γ t ht).continuousWithinAt
    have hfξ_c : ContinuousOn (fun u => f (ξ u)) (Icc a' b') :=
      hfc.comp hξc (fun u hu => hξ.in_shell u hu)
    have hfξ_int : IntervalIntegrable (fun u => f (ξ u)) volume a' b' :=
      hfξ_c.intervalIntegrable_of_Icc hab'.le
    set f_out : E3 → ℝ := {z : E3 | r ≤ ‖z‖}.indicator f
    have hsplit : ∀ u, f_cut (ξ u) = f (ξ u) - f_out (ξ u) := fun u => by
      simp only [f_cut, f_out]
      by_cases hlt : ‖ξ u‖ < r
      · rw [indicator_of_mem hlt, indicator_of_notMem (not_le.2 hlt), sub_zero]
      · rw [indicator_of_notMem hlt, indicator_of_mem (not_lt.1 hlt), sub_self]
    set S_out : Set ℝ := Icc a' b' ∩ (fun u => ‖ξ u‖) ⁻¹' Ici r
    have hfout_meas : MeasurableSet S_out := by
      have hc' : ContinuousOn (fun u => ‖ξ u‖) (Icc a' b') :=
        continuous_norm.comp_continuousOn hξc
      exact (hc'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).measurableSet
    have hfout_int : IntervalIntegrable (fun u => f_out (ξ u)) volume a' b' := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab'.le]
      have h_eq : EqOn (fun u => f_out (ξ u))
          (S_out.indicator (fun u => f (ξ u))) (Icc a' b') := by
        intro u hu
        simp only [f_out]
        by_cases hr' : r ≤ ‖ξ u‖
        · have hmem : u ∈ S_out := ⟨hu, hr'⟩
          rw [indicator_of_mem hr', indicator_of_mem hmem]
        · have hnmem : u ∉ S_out := fun h => hr' h.2
          rw [indicator_of_notMem hr', indicator_of_notMem hnmem]
      exact (hfξ_c.integrableOn_Icc.indicator hfout_meas).congr_fun h_eq.symm measurableSet_Icc
    have hsub_int : ∫ u in a'..b', f_cut (ξ u) =
        (∫ u in a'..b', f (ξ u)) - ∫ u in a'..b', f_out (ξ u) := by
      simp_rw [hsplit]
      exact intervalIntegral.integral_sub hfξ_int hfout_int
    rw [hsub_int]
    have htri : |(∫ u in a'..b', f (ξ u)) - ∫ u in a'..b', f_out (ξ u)| ≤
        |∫ u in a'..b', f (ξ u)| + |∫ u in a'..b', f_out (ξ u)| := abs_sub _ _
    have hmain_bd : |∫ u in a'..b', f (ξ u)| ≤ E_data := hI ξ ξ' ξ'' a' b' hab' hξ hξa hξb
    have hout_bd : |∫ u in a'..b', f_out (ξ u)| ≤ E_outer * (b' - a') := by
      have h1 : ‖∫ u in a'..b', f_out (ξ u)‖ ≤ E_outer * |b' - a'| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
        have huI : u ∈ Icc a' b' := by
          rw [Set.uIoc_of_le hab'.le] at hu; exact ⟨hu.1.le, hu.2⟩
        rw [Real.norm_eq_abs]
        simp only [f_out]
        by_cases hr' : r ≤ ‖ξ u‖
        · rw [indicator_of_mem hr']
          exact houter (ξ u) (hξ.in_shell u huI) hr'
        · rw [indicator_of_notMem hr', abs_zero]; exact hEo
      rwa [Real.norm_eq_abs, abs_of_pos (sub_pos.2 hab')] at h1
    have hlen : b' - a' ≤ 2 * (R / √(convexConst c₀ C M R)) := by
      have hcl := chord_length_le (d := 0) (x₀ := R • EuclideanSpace.single 0 1) hc₀ hC hM le_rfl
        (by rw [norm_smul, Real.norm_of_nonneg hRpos.le, PiLp.norm_single, norm_one, mul_one])
        le_rfl (by simpa using hconv) hg hξ hab'.le
      simpa using hcl
    calc |(∫ u in a'..b', f (ξ u)) - ∫ u in a'..b', f_out (ξ u)|
        ≤ |∫ u in a'..b', f (ξ u)| + |∫ u in a'..b', f_out (ξ u)| := htri
      _ ≤ E_data + E_outer * (b' - a') := add_le_add hmain_bd hout_bd
      _ ≤ E_data + (2 * (R / √(convexConst c₀ C M R))) * E_outer := by
          rw [mul_comm E_outer]; gcongr

/-- At the outer boundary `r = R`, no exterior contribution enters: cone-chord integrals of
`capF e R f` are bounded directly by `E_data`. -/
theorem cap_cone_bound_at_outer_sphere (h5g : A5GeodesicStatement) {G g : Form3D}
    {r₀ R R' c₀ C M K c₀' C' M' K' ρ η cg Cg Mg Kg E_data : ℝ} {p : E3}
    {e : OpenPartialHomeomorph E3 E3} {f : E3 → ℝ}
    (hG : SmoothMetric G) (hgm : GoodMetric g ρ (e p) cg Cg Mg Kg) (hch : CapChart G R p e g ρ)
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hRR' : R ≤ R')
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hg : CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hK0 : 0 ≤ K) (hK : DerivLipschitz (metricDeriv G) R K)
    (hc₀' : 0 < c₀') (hC' : 0 < C') (hM' : 0 ≤ M')
    (hg' : CollarMetricBounds G (metricDeriv G) r₀ R' c₀' C' M')
    (hconv' : 3 / (2 * c₀') * M' * R' < 1) (hK0' : 0 ≤ K')
    (hK' : DerivLipschitz (metricDeriv G) R' K')
    (hη : η ≤ ρ / 2)
    (hcapW : ∀ y ∈ lensCap (e p) 1 ρ η, y ∈ e.target ∧ r₀ < ‖e.symm y‖ ∧ ‖e.symm y‖ < R')
    (hEd : 0 ≤ E_data) (hI : ShellXRayBound G (metricDeriv G) r₀ R f E_data)
    (γ γ' γ'' : ℝ → E3) (a b s : ℝ) (hab : a < b)
    (hγ : ShellGeodesicOn g (metricDeriv g) γ γ' γ'' (ρ / 2) (2 * ρ) a b)
    (hγa : ‖γ a‖ = 2 * ρ) (hγb : ‖γ b‖ = 2 * ρ) (hs : s ∈ Icc a b)
    (hcone : InCapCone (e p) 1 ρ η (convexConst cg Cg Mg ((1 + 1) * (2 * ρ))) (γ s) (γ' s)) :
    |∫ t in a..b, capF e R f (e p) ρ η (γ t)| ≤ E_data := by
  have hf0 : ∀ z ∈ outerShell3D r₀ R, R < ‖z‖ → f z = 0 := fun z hz hlt =>
    absurd hlt (not_lt.2 hz.2)
  rcases chord_transfer_cases h5g hG hgm hch hr₀ hr₀R le_rfl hRR' hc₀ hC hM hg hconv hK0 hK
    hc₀' hC' hM' hg' hconv' hK0' hK' hη hcapW hf0 γ γ' γ'' a b s hab hγ hγa hγb hs hcone with
    h0 | ⟨ξ, ξ', ξ'', a', b', -, hab', hξ, hξa, hξb, -, hint⟩
  · rw [h0, abs_zero]; exact hEd
  · rw [hint]; exact hI ξ ξ' ξ'' a' b' hab' hξ hξa hξb

/-! ## Section 6: Single-cap quantitative Hölder stability (`E ^ (3 / 56)`) -/

/-- **Single-cap Hölder stability** from cone-chord bounds and `LensCapCoercivity`.
No boundary vanishing `f|_{S_r} = 0` is required: for `z ∈ ball p δ ∩ outerShell3D r₀ R` with
`‖z‖ ≤ r`, shifting the smooth mollifier inward along `u = De(p)(-r⁻¹ p)` keeps its support
strictly inside `{‖e.symm y‖ < r} ∩ {capDepth ≥ D_max / 2}` and balances `ε = E ^ (3 / 56)`
against the exact Carleman exponent `E ^ (3 / 16)`. -/
theorem single_cap_holder_of_cone_bound {G g : Form3D}
    {r₀ R R' r ρ η cg Cg Mg Kg : ℝ} {p : E3} {e : OpenPartialHomeomorph E3 E3}
    (hgm : GoodMetric g ρ (e p) cg Cg Mg Kg) (hch : CapChart G r p e g ρ)
    (hr₀ : 0 < r₀) (hr₀r : r₀ < r) (hrR : r ≤ R) (hp : ‖p‖ = r)
    (hη0 : 0 < η) (hη : η ≤ ρ / 2)
    (hcoer : LensCapCoercivity g (metricDeriv g) (ρ / 2) (2 * ρ) (e p) 1 ρ η)
    (hcapW : ∀ y ∈ lensCap (e p) 1 ρ η, y ∈ e.target ∧ r₀ < ‖e.symm y‖ ∧ ‖e.symm y‖ < R') :
    ∃ (δ C_stab : ℝ), 0 < δ ∧ 0 < C_stab ∧
      ∀ {f : E3 → ℝ} {M_f L E : ℝ},
        0 ≤ M_f → 0 ≤ L → 0 ≤ E →
        ContinuousOn f (outerShell3D r₀ R) →
        (∀ z ∈ outerShell3D r₀ R, |f z| ≤ M_f) →
        (∀ z₁ ∈ outerShell3D r₀ R, ∀ z₂ ∈ outerShell3D r₀ R,
          |f z₁ - f z₂| ≤ L * ‖z₁ - z₂‖) →
        (∀ (γ γ' γ'' : ℝ → E3) (a b s : ℝ), a < b →
          ShellGeodesicOn g (metricDeriv g) γ γ' γ'' (ρ / 2) (2 * ρ) a b →
          ‖γ a‖ = 2 * ρ → ‖γ b‖ = 2 * ρ → s ∈ Icc a b →
          γ s ∈ lensCap (e p) 1 ρ η →
          InCapCone (e p) 1 ρ η (convexConst cg Cg Mg ((1 + 1) * (2 * ρ))) (γ s) (γ' s) →
          |∫ t in a..b, capF e r f (e p) ρ η (γ t)| ≤ E) →
        ∀ z ∈ ball p δ ∩ outerShell3D r₀ R, ‖z‖ ≤ r →
          |f z| ≤ C_stab * (1 + M_f + L) * E ^ (3 / 56 : ℝ) := by
  classical
  have hrpos : 0 < r := hr₀.trans hr₀r
  have hρ : 0 < ρ := hgm.ρ_pos
  have hx₁ : ‖e p‖ = ρ := hgm.norm_x₁
  have hDmax : 0 < capDepthMax 1 ρ η := capDepthMax_pos zero_le_one hρ hη0 (by linarith)
  obtain ⟨S, B, h₀, c, k, W, hh₀, hc, hW, hWs, hco⟩ := hcoer
  obtain ⟨u, r_nbhd, ε_max, L_symm, K_sh, hr_nbhd, hεmax_pos, hεmax1, hLsymm0, hKsh_pos,
    hnb_tgt, hnb_D, hnb_ball, hnb_sh, hnb_lips, hshift⟩ :=
    exists_inward_mollifier_nbhd hch hρ hx₁ hrpos hp hη0 hη hcapW
  -- Choose `δ > 0` so `ball p δ ⊆ e.source` and `e '' ball p δ ⊆ ball (e p) (r_nbhd / 2)`.
  have hev : ∀ᶠ z in 𝓝 p, z ∈ e.source ∧ e z ∈ ball (e p) (r_nbhd / 2) :=
    (e.open_source.eventually_mem hch.mem).and
      ((e.continuousAt hch.mem).eventually (isOpen_ball.mem_nhds (mem_ball_self (by positivity))))
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff_ball.1 hev
  -- Geometry-only constants for the `H¹` norm, Carleman tail, and balancing threshold.
  set κ := convexConst cg Cg Mg ((1 + 1) * (2 * ρ))
  have hconv_g : 3 / (2 * cg) * Mg * ((1 + 1) * (2 * ρ)) < 1 := by
    have := hgm.convex; linarith
  have hκ : 0 < κ := div_pos (by linarith [hgm.c₀_pos]) hgm.C_pos
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hW 0 0 ⟨EuclideanSpace.single 0 1, by simp⟩)
  set I₀ : ℝ := ∫ x, (unitMoll x) ^ 2
  set I₁ : ℝ := ∫ x, ‖fderiv ℝ unitMoll x‖ ^ 2
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun _ => sq_nonneg _
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun _ => sq_nonneg _
  set C_moll : ℝ := I₀ + 2 * I₁ + 2 * ((1 + 1) * ρ + 1) ^ 2 * I₀
  have hCmoll0 : 0 ≤ C_moll := by positivity
  set V_b : ℝ := (volume : Measure E3).real (Metric.closedBall (0 : E3) ρ)
  set V_s : ℝ := (volume : Measure E3).toSphere.real univ
  have hVb0 : 0 ≤ V_b := ENNReal.toReal_nonneg
  have hVs0 : 0 ≤ V_s := ENNReal.toReal_nonneg
  set C_tail : ℝ := V_b * (Real.exp (S ^ 2 / κ) *
    (B * (2 * ((1 + 1) * (2 * ρ) / √κ)) * V_s))
  set C_cone : ℝ := V_b * (B * V_s)
  have hCtail0 : 0 ≤ C_tail := by positivity
  have hCcone0 : 0 ≤ C_cone := by positivity
  set Dmax : ℝ := capDepthMax 1 ρ η
  set C_bal : ℝ := c⁻¹ * (((k + 2).factorial : ℝ) * (4 / Dmax) ^ (k + 2))
  have hCbal0 : 0 ≤ C_bal := by positivity
  set C_sq : ℝ := C_bal * C_moll * (C_tail + C_cone)
  have hCsq0 : 0 ≤ C_sq := by positivity
  set C_lip : ℝ := L_symm * (K_sh * ‖u‖ + 1)
  have hClip0 : 0 ≤ C_lip := by positivity
  set h₁ : ℝ := min h₀ 1
  have hh₁ : 0 < h₁ := lt_min hh₀ one_pos
  set E_thresh : ℝ := min (min (1 / 2) (Real.exp (-4 * Dmax / h₁))) (ε_max ^ (56 / 3 : ℝ))
  have hEth_pos : 0 < E_thresh :=
    lt_min (lt_min (by norm_num) (Real.exp_pos _)) (Real.rpow_pos_of_pos hεmax_pos _)
  set C_small : ℝ := C_lip + √C_sq + 1
  have hCsmall_pos : 0 < C_small := by positivity
  set C_large : ℝ := (E_thresh ^ (3 / 56 : ℝ))⁻¹
  have hClarge_pos : 0 < C_large := inv_pos.2 (Real.rpow_pos_of_pos hEth_pos _)
  set C_stab : ℝ := max C_small C_large
  have hCstab_pos : 0 < C_stab := lt_of_lt_of_le hCsmall_pos (le_max_left _ _)
  refine ⟨δ, C_stab, hδ, hCstab_pos, ?_⟩
  -- Prove the bound first for strictly positive `E > 0`, then pass `E → 0⁺` for `E = 0`.
  have hpos_case : ∀ {f : E3 → ℝ} {M_f L E : ℝ},
      0 ≤ M_f → 0 ≤ L → 0 < E →
      ContinuousOn f (outerShell3D r₀ R) →
      (∀ z ∈ outerShell3D r₀ R, |f z| ≤ M_f) →
      (∀ z₁ ∈ outerShell3D r₀ R, ∀ z₂ ∈ outerShell3D r₀ R,
        |f z₁ - f z₂| ≤ L * ‖z₁ - z₂‖) →
      (∀ (γ γ' γ'' : ℝ → E3) (a b s : ℝ), a < b →
        ShellGeodesicOn g (metricDeriv g) γ γ' γ'' (ρ / 2) (2 * ρ) a b →
        ‖γ a‖ = 2 * ρ → ‖γ b‖ = 2 * ρ → s ∈ Icc a b →
        γ s ∈ lensCap (e p) 1 ρ η →
        InCapCone (e p) 1 ρ η κ (γ s) (γ' s) →
        |∫ t in a..b, capF e r f (e p) ρ η (γ t)| ≤ E) →
      ∀ z ∈ ball p δ ∩ outerShell3D r₀ R, ‖z‖ ≤ r →
        |f z| ≤ C_stab * (1 + M_f + L) * E ^ (3 / 56 : ℝ) := by
    intro f M_f L E hMf hL hEpos hfc hfb hfl hI z hz hzr
    by_cases hEle : E ≤ E_thresh
    · -- Small-data regime: Carleman balancing + inward mollifier at `ε = E ^ (3 / 56)`.
      set ε : ℝ := E ^ (3 / 56 : ℝ)
      have hεpos : 0 < ε := Real.rpow_pos_of_pos hEpos _
      have hεle_max : ε ≤ ε_max := by
        have h1 : E ≤ ε_max ^ (56 / 3 : ℝ) := hEle.trans (min_le_right _ _)
        calc ε = E ^ (3 / 56 : ℝ) := rfl
          _ ≤ (ε_max ^ (56 / 3 : ℝ)) ^ (3 / 56 : ℝ) :=
              Real.rpow_le_rpow hEpos.le h1 (by norm_num)
          _ = ε_max ^ ((56 / 3 : ℝ) * (3 / 56 : ℝ)) :=
              (Real.rpow_mul hεmax_pos.le _ _).symm
          _ = ε_max := by norm_num
      have hεle1 : ε ≤ 1 := hεle_max.trans hεmax1
      obtain ⟨hzs, hez⟩ := hδ_prop z hz.1
      set y₀ : E3 := e z
      have hy₀r : ‖e.symm y₀‖ ≤ r := by rwa [e.left_inv hzs]
      obtain ⟨hc_sub, hc_lt, hc_dist⟩ := hshift y₀ hez hy₀r ε ⟨hεpos, hεle_max⟩
      set c_pt : E3 := y₀ + (K_sh * ε) • u
      set ψ : E3 → ℝ := shiftedMoll c_pt ε
      -- Properties of `F = capF e r f (e p) ρ η`
      set V : Set E3 := e.target ∩ e.symm ⁻¹' ball 0 r
      have hVo : IsOpen V := e.isOpen_inter_preimage_symm isOpen_ball
      set S_cap : Set E3 := lensCap (e p) 1 ρ η ∩ V
      set F : E3 → ℝ := capF e r f (e p) ρ η
      have hFeq : F = S_cap.indicator (fun y => f (e.symm y)) := by
        funext y
        simp only [F, capF]
        by_cases hy : y ∈ lensCap (e p) 1 ρ η
        · rw [indicator_of_mem hy]
          by_cases hr' : ‖e.symm y‖ < r
          · have hyS : y ∈ S_cap := ⟨hy, (hcapW y hy).1, mem_ball_zero_iff.2 hr'⟩
            simp only [hr', ↓reduceIte, indicator_of_mem hyS]
          · have hyS : y ∉ S_cap := fun (h : y ∈ S_cap) => hr' (mem_ball_zero_iff.1 h.2.2)
            simp only [hr', ↓reduceIte, indicator_of_notMem hyS]
        · rw [indicator_of_notMem hy, indicator_of_notMem fun (h : y ∈ S_cap) => hy h.1]
      have hsh_S : ∀ y ∈ S_cap, e.symm y ∈ outerShell3D r₀ R := fun y hy =>
        ⟨(hcapW y hy.1).2.1.le, (mem_ball_zero_iff.1 hy.2.2).le.trans hrR⟩
      have hFc_S : ContinuousOn (fun y => f (e.symm y)) S_cap :=
        hfc.comp (e.continuousOn_symm.mono fun y hy => hy.2.1) hsh_S
      have hFmeas : Measurable F := by
        rw [hFeq, ← piecewise_eq_indicator]
        exact hFc_S.measurable_piecewise continuousOn_const
          (measurableSet_lensCap.inter hVo.measurableSet)
      have hFbd : ∀ y, |F y| ≤ M_f := fun y => by
        rw [hFeq]
        by_cases hy : y ∈ S_cap
        · rw [indicator_of_mem hy]; exact hfb _ (hsh_S y hy)
        · rw [indicator_of_notMem hy, abs_zero]; exact hMf
      have hFzero : ∀ y ∉ lensCap (e p) 1 ρ η, F y = 0 := fun y hy =>
        indicator_of_notMem hy _
      have hFind : (lensCap (e p) 1 ρ η).indicator F = F := by
        funext y
        by_cases hy : y ∈ lensCap (e p) 1 ρ η
        · rw [indicator_of_mem hy]
        · rw [indicator_of_notMem hy, hFzero y hy]
      -- On `closedBall c_pt ε`, `F y = f (e.symm y)` and `e.symm y ∈ outerShell3D r₀ R`.
      have hF_on_cb : ∀ y ∈ closedBall c_pt ε,
          F y = f (e.symm y) ∧ e.symm y ∈ outerShell3D r₀ R := by
        intro y hy
        have hynb : y ∈ closedBall (e p) r_nbhd := hc_sub hy
        have hyt : y ∈ e.target := hnb_tgt hynb
        have hylt : ‖e.symm y‖ < r := hc_lt y hy
        have hy_sh : e.symm y ∈ outerShell3D r₀ R :=
          ⟨(hnb_sh y hynb).1.le, hylt.le.trans hrR⟩
        have hy_norm : ‖y‖ ≤ ρ := by
          have hw := e.map_target hyt
          simpa [e.right_inv hyt] using hch.inside (e.symm y) hw hylt.le
        have hy_depth : 0 < capDepth (e p) 1 ρ η y :=
          lt_of_lt_of_le (by positivity : 0 < Dmax / 2) (hnb_D y hynb)
        have hy_cap : y ∈ lensCap (e p) 1 ρ η := by
          refine ⟨hy_norm, ?_⟩
          refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
          simp only [capDepth] at hy_depth
          linarith only [hy_depth]
        refine ⟨?_, hy_sh⟩
        simp only [F, capF, indicator_of_mem hy_cap, hylt, ↓reduceIte]
      -- Step A: Apply `sq_le_rpow_of_exp_family` to `X = ∫ y, ψ y * F y`.
      have htsupp_D : ∀ y ∈ tsupport ψ, Dmax / 2 ≤ capDepth (e p) 1 ρ η y :=
        fun y hy => hnb_D y (hc_sub (tsupport_shiftedMoll_subset hεpos hy))
      have hX_sq : (∫ y, ψ y * F y) ^ 2 ≤
          C_sq * (1 + M_f) ^ 2 * (ε ^ 5)⁻¹ * E ^ (3 / 8 : ℝ) := by
        have hA_nonneg : 0 ≤ C_moll * (ε ^ 5)⁻¹ := by positivity
        have hB₀_nonneg : 0 ≤ C_tail * M_f ^ 2 := by positivity
        have hB₁_nonneg : 0 ≤ C_cone * M_f := by positivity
        have hsq := sq_le_rpow_of_exp_family (c := c) (h₀ := h₀) (Dmax := Dmax)
          (X := ∫ y, ψ y * F y) (A := C_moll * (ε ^ 5)⁻¹)
          (B₀ := C_tail * M_f ^ 2) (B₁ := C_cone * M_f) (E := E) (k := k)
          hc hh₀ hDmax hA_nonneg hB₀_nonneg hB₁_nonneg hEpos
          (hEle.trans (min_le_left _ _)) fun h hh => ?_
        · have hBsum : C_tail * M_f ^ 2 + C_cone * M_f ≤
              (C_tail + C_cone) * (1 + M_f) ^ 2 := by
            nlinarith only [hCtail0, hCcone0, hMf, sq_nonneg M_f]
          calc (∫ y, ψ y * F y) ^ 2
              ≤ C_bal * (C_moll * (ε ^ 5)⁻¹) *
                  (C_tail * M_f ^ 2 + C_cone * M_f) * E ^ (3 / 8 : ℝ) := hsq
            _ ≤ C_bal * (C_moll * (ε ^ 5)⁻¹) *
                  ((C_tail + C_cone) * (1 + M_f) ^ 2) * E ^ (3 / 8 : ℝ) := by
                gcongr
            _ = C_sq * (1 + M_f) ^ 2 * (ε ^ 5)⁻¹ * E ^ (3 / 8 : ℝ) := by
                dsimp only [C_sq]; ring
        · -- Prove the Carleman inequality at parameter `h ∈ (0, min h₀ 1)`.
          have hh_h₀ : h ∈ Ioo 0 h₀ := ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
          have hh1 : h < 1 := hh.2.trans_le (min_le_right _ _)
          have h1_le_inv_h2 : 1 ≤ (1 / h) ^ 2 := by
            have h1 : 1 ≤ 1 / h := (one_le_div hh.1).2 hh1.le
            nlinarith only [h1]
          have hε3_le_ε5 : (ε ^ 3)⁻¹ ≤ (ε ^ 5)⁻¹ := by
            have hpow : ε ^ 5 ≤ ε ^ 3 :=
              pow_le_pow_of_le_one hεpos.le hεle1 (by decide)
            exact (inv_le_inv₀ (pow_pos hεpos 3) (pow_pos hεpos 5)).2 hpow
          have hco_h := hco h hh_h₀ F hFmeas ⟨M_f, hFbd⟩ hFzero
            (fun y => Real.exp (-capDepth (e p) 1 ρ η y / h) * ψ y)
            ((contDiff_capDepth.neg.div_const h).exp.mul (contDiff_shiftedMoll c_pt ε))
            ((hasCompactSupport_shiftedMoll hεpos).mul_left)
          have hsimp_int : (fun y => Real.exp (capDepth (e p) 1 ρ η y / h) * F y *
              (Real.exp (-capDepth (e p) 1 ρ η y / h) * ψ y)) = fun y => ψ y * F y := by
            funext y
            have hexp : Real.exp (capDepth (e p) 1 ρ η y / h) *
                Real.exp (-capDepth (e p) 1 ρ η y / h) = 1 := by
              rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
            linear_combination (F y * ψ y) * hexp
          rw [hsimp_int] at hco_h
          have hsob := sobolev_damped_le (x₀ := e p) (d := 1) (r := ρ) (η := η)
            (contDiff_shiftedMoll c_pt ε) (hasCompactSupport_shiftedMoll hεpos) hh.1 htsupp_D
          have hsob_bound : Real.exp (-(Dmax / 2) / h) ^ 2 *
              ((∫ y, ψ y ^ 2) + 2 * (∫ y, ‖fderiv ℝ ψ y‖ ^ 2) +
                2 * (∫ y, (ψ y * ‖y + (1 : ℝ) • e p‖) ^ 2) * (1 / h) ^ 2) ≤
              Real.exp (-Dmax / h) * (C_moll * (ε ^ 5)⁻¹ * (1 / h) ^ 2) := by
            have hexp_eq : Real.exp (-(Dmax / 2) / h) ^ 2 = Real.exp (-Dmax / h) := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
            rw [hexp_eq]
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            have hm1 : ∫ y, ψ y ^ 2 ≤ I₀ * (ε ^ 5)⁻¹ * (1 / h) ^ 2 := by
              rw [integral_shiftedMoll_sq hεpos]
              have h1 : (ε ^ 3)⁻¹ * I₀ ≤ (ε ^ 5)⁻¹ * I₀ :=
                mul_le_mul_of_nonneg_right hε3_le_ε5 hI₀
              calc (ε ^ 3)⁻¹ * I₀ ≤ (ε ^ 5)⁻¹ * I₀ := h1
                _ = I₀ * (ε ^ 5)⁻¹ * 1 := by ring
                _ ≤ I₀ * (ε ^ 5)⁻¹ * (1 / h) ^ 2 := by gcongr
            have hm2 : ∫ y, ‖fderiv ℝ ψ y‖ ^ 2 ≤ I₁ * (ε ^ 5)⁻¹ * (1 / h) ^ 2 := by
              rw [integral_fderiv_shiftedMoll_sq hεpos]
              calc (ε ^ 5)⁻¹ * I₁ = I₁ * (ε ^ 5)⁻¹ * 1 := by ring
                _ ≤ I₁ * (ε ^ 5)⁻¹ * (1 / h) ^ 2 := by gcongr
            have hm3 : ∫ y, (ψ y * ‖y + (1 : ℝ) • e p‖) ^ 2 ≤
                ((1 + 1) * ρ + 1) ^ 2 * I₀ * (ε ^ 5)⁻¹ := by
              have hwt := integral_shiftedMoll_weighted_sq_le hεpos hεle1
                (hc_sub.trans hnb_ball) zero_le_one hx₁
              calc ∫ y, (ψ y * ‖y + (1 : ℝ) • e p‖) ^ 2
                  ≤ ((1 + 1) * ρ + 1) ^ 2 * (ε ^ 3)⁻¹ * I₀ := hwt
                _ ≤ ((1 + 1) * ρ + 1) ^ 2 * (ε ^ 5)⁻¹ * I₀ := by gcongr
                _ = ((1 + 1) * ρ + 1) ^ 2 * I₀ * (ε ^ 5)⁻¹ := by ring
            have hm3' : 2 * (∫ y, (ψ y * ‖y + (1 : ℝ) • e p‖) ^ 2) * (1 / h) ^ 2 ≤
                2 * ((1 + 1) * ρ + 1) ^ 2 * I₀ * (ε ^ 5)⁻¹ * (1 / h) ^ 2 := by
              have hmul := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hm3 (by norm_num : (0 : ℝ) ≤ 2))
                (sq_nonneg (1 / h))
              linarith only [hmul]
            dsimp only [C_moll]
            linarith only [hm1, hm2, hm3']
          have hform_bd : capForm g (metricDeriv g) (ρ / 2) (2 * ρ) (e p) 1 ρ η W h F ≤
              C_tail * M_f ^ 2 + C_cone * M_f * Real.exp (2 * Dmax / h) * E := by
            have hcf := abs_capForm_le_of_bound (f := F) hgm.c₀_pos hgm.C_pos hgm.M_nonneg
              zero_le_one hx₁ (by linarith only [hρ]) hconv_g hgm.bounds hh.1 hEpos.le hW
              (hWs h hh_h₀) (by simpa [hFind] using hFbd) (by simpa [hFind] using hI)
            rw [hFind] at hcf
            refine (le_abs_self _).trans (hcf.trans_eq ?_)
            dsimp only [C_tail, C_cone, V_b, V_s, κ, Dmax]
            ring
          have hsob_nn : 0 ≤ (∫ y, (Real.exp (-capDepth (e p) 1 ρ η y / h) * ψ y) ^ 2) +
              ∫ y, ‖fderiv ℝ (fun y => Real.exp (-capDepth (e p) 1 ρ η y / h) * ψ y) y‖ ^ 2 :=
            add_nonneg (integral_nonneg fun _ => sq_nonneg _)
              (integral_nonneg fun _ => sq_nonneg _)
          have hrhs_nn : 0 ≤ C_tail * M_f ^ 2 + C_cone * M_f * Real.exp (2 * Dmax / h) * E := by
            positivity
          exact hco_h.trans
            ((mul_le_mul_of_nonneg_left hform_bd hsob_nn).trans
              (mul_le_mul_of_nonneg_right (hsob.trans hsob_bound) hrhs_nn))
      -- Step B: Convert `(ε ^ 5)⁻¹ * E ^ (3 / 8) = ε ^ 2` and take square root.
      have hpow_eq : (ε ^ 5)⁻¹ * E ^ (3 / 8 : ℝ) = ε ^ 2 := by
        have hε5 : ε ^ 5 = E ^ (15 / 56 : ℝ) := by
          rw [show ε ^ 5 = ε ^ (5 : ℝ) from (Real.rpow_natCast ε 5).symm]
          dsimp only [ε]
          rw [← Real.rpow_mul hEpos.le]
          norm_num
        have hε2 : ε ^ 2 = E ^ (6 / 56 : ℝ) := by
          rw [show ε ^ 2 = ε ^ (2 : ℝ) from (Real.rpow_natCast ε 2).symm]
          dsimp only [ε]
          rw [← Real.rpow_mul hEpos.le]
          norm_num
        rw [hε5, hε2, ← div_eq_inv_mul, ← Real.rpow_sub hEpos]
        norm_num
      rw [mul_assoc (C_sq * (1 + M_f) ^ 2), hpow_eq] at hX_sq
      have hX_abs : |∫ y, ψ y * F y| ≤ √C_sq * (1 + M_f) * ε := by
        have hsq' : (∫ y, ψ y * F y) ^ 2 ≤ (√C_sq * (1 + M_f) * ε) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hCsq0]
          linarith only [hX_sq]
        exact abs_le_of_sq_le_sq hsq' (by positivity)
      -- Step C: Lipschitz approximation `|f z - ∫ ψ * F| ≤ C_lip * L * ε`.
      have hψ_int : Integrable ψ :=
        (contDiff_shiftedMoll c_pt ε).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_shiftedMoll hεpos)
      have hψF_int : Integrable (fun y => ψ y * F y) :=
        (hψ_int.norm.mul_const M_f).mono'
          (((contDiff_shiftedMoll c_pt ε).continuous.measurable.mul hFmeas).aestronglyMeasurable)
          (ae_of_all _ fun y => by
            rw [norm_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hFbd y) (abs_nonneg _))
      have hfz_eq : f z = ∫ y, ψ y * f z := by
        rw [integral_mul_const, integral_shiftedMoll hεpos, one_mul]
      have happrox : |f z - ∫ y, ψ y * F y| ≤ C_lip * L * ε := by
        rw [hfz_eq, ← integral_sub (hψ_int.mul_const (f z)) hψF_int, ← Real.norm_eq_abs]
        have hmono : ‖∫ y, (ψ y * f z - ψ y * F y)‖ ≤
            ∫ y, ψ y * (C_lip * L * ε) := by
          refine norm_integral_le_of_norm_le (hψ_int.mul_const _) (ae_of_all _ fun y => ?_)
          rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (shiftedMoll_nonneg hεpos y)]
          by_cases hy : y ∈ closedBall c_pt ε
          · obtain ⟨hFy, hy_sh⟩ := hF_on_cb y hy
            rw [hFy]
            refine mul_le_mul_of_nonneg_left ?_ (shiftedMoll_nonneg hεpos y)
            have h1 : |f z - f (e.symm y)| ≤ L * ‖z - e.symm y‖ := hfl z hz.2 (e.symm y) hy_sh
            have h2 : ‖z - e.symm y‖ ≤ L_symm * ‖y₀ - y‖ := by
              have hy₀_cb : y₀ ∈ closedBall (e p) r_nbhd :=
                mem_closedBall.2 ((mem_ball.1 hez).le.trans (by linarith only [hr_nbhd]))
              simpa [y₀, e.left_inv hzs] using hnb_lips y₀ hy₀_cb y (hc_sub hy)
            have h3 : ‖y₀ - y‖ ≤ (K_sh * ‖u‖ + 1) * ε := by
              rw [norm_sub_rev]; exact hc_dist y hy
            calc |f z - f (e.symm y)| ≤ L * ‖z - e.symm y‖ := h1
              _ ≤ L * (L_symm * ‖y₀ - y‖) := mul_le_mul_of_nonneg_left h2 hL
              _ ≤ L * (L_symm * ((K_sh * ‖u‖ + 1) * ε)) := by gcongr
              _ = C_lip * L * ε := by dsimp only [C_lip]; ring
          · simp [ψ, shiftedMoll_eq_zero_of_notMem hεpos hy]
        exact hmono.trans_eq (by rw [integral_mul_const, integral_shiftedMoll hεpos, one_mul])
      have hcomb : |f z| ≤ C_small * (1 + M_f + L) * ε := by
        have htri : |f z| ≤ |f z - ∫ y, ψ y * F y| + |∫ y, ψ y * F y| := by
          have := abs_add_le (f z - ∫ y, ψ y * F y) (∫ y, ψ y * F y)
          simpa using this
        have h1 : C_lip * L + √C_sq * (1 + M_f) ≤ C_small * (1 + M_f + L) := by
          dsimp only [C_small]
          nlinarith only [hClip0, Real.sqrt_nonneg C_sq, hMf, hL]
        calc |f z| ≤ C_lip * L * ε + √C_sq * (1 + M_f) * ε := by
              linarith only [htri, happrox, hX_abs]
          _ = (C_lip * L + √C_sq * (1 + M_f)) * ε := by ring
          _ ≤ C_small * (1 + M_f + L) * ε := mul_le_mul_of_nonneg_right h1 hεpos.le
      exact hcomb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith only [hMf, hL])) hεpos.le)
    · -- Large-data regime `E > E_thresh`: trivial from `|f z| ≤ M_f`.
      rw [not_le] at hEle
      have h1 : E_thresh ^ (3 / 56 : ℝ) ≤ E ^ (3 / 56 : ℝ) :=
        Real.rpow_le_rpow hEth_pos.le hEle.le (by norm_num)
      have h2 : 1 ≤ C_large * E ^ (3 / 56 : ℝ) := by
        dsimp only [C_large]
        rw [inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hEth_pos _)]
        exact h1
      have h3 : M_f ≤ (1 + M_f + L) * (C_large * E ^ (3 / 56 : ℝ)) := by
        nlinarith only [hMf, hL, h2]
      calc |f z| ≤ M_f := hfb z hz.2
        _ ≤ C_large * (1 + M_f + L) * E ^ (3 / 56 : ℝ) := by linarith only [h3]
        _ ≤ C_stab * (1 + M_f + L) * E ^ (3 / 56 : ℝ) := by
            gcongr; exact le_max_right _ _
  -- Combine `E > 0` and `E = 0` (by passing `E' → 0⁺`).
  intro f M_f L E hMf hL hE hfc hfb hfl hI z hz hzr
  rcases hE.lt_or_eq with hEpos | rfl
  · exact hpos_case hMf hL hEpos hfc hfb hfl hI z hz hzr
  · rw [Real.zero_rpow (by norm_num), mul_zero]
    have htend : Tendsto (fun t : ℝ => C_stab * (1 + M_f + L) * t ^ (3 / 56 : ℝ))
        (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ => t ^ (3 / 56 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
        have hc0 := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 56)).continuousAt
          (x := 0)
        rw [ContinuousAt, Real.zero_rpow (by norm_num)] at hc0
        exact hc0.mono_left nhdsWithin_le_nhds
      simpa using h0.const_mul (C_stab * (1 + M_f + L))
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine hpos_case hMf hL ht hfc hfb hfl (fun γ γ' γ'' a b s hab hγ hγa hγb hs hcap hcone =>
      (hI γ γ' γ'' a b s hab hγ hγa hγb hs hcap hcone).trans ht.le) z hz hzr

/-! ## Section 7: Local, outer-collar, peeling-step, and global stability theorems -/

/-- Internal helper extracting the cap chart, coercivity, and extended-shell cap inclusion at any
point `p ∈ S_r` for `r ∈ (r₀, R]`. -/
private lemma exists_cap_setup_at_point {G : Form3D} {r₀ R R' r c₀ C M c₀' C' M' : ℝ} {p : E3}
    (hG : SmoothMetric G) (hr₀ : 0 < r₀) (hr₀r : r₀ < r) (hrR : r ≤ R) (hRR' : R < R')
    (hp : ‖p‖ = r) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hg : CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R < 1)
    (_hc₀' : 0 < c₀') (_hC' : 0 < C') (_hM' : 0 ≤ M')
    (_hg' : CollarMetricBounds G (metricDeriv G) r₀ R' c₀' C' M')
    (_hconv' : 3 / (2 * c₀') * M' * R' < 1) :
    ∃ (e : OpenPartialHomeomorph E3 E3) (g : Form3D) (ρ η cg Cg Mg Kg : ℝ),
      CapChart G r p e g ρ ∧ GoodMetric g ρ (e p) cg Cg Mg Kg ∧
      0 < η ∧ η ≤ ρ / 2 ∧
      LensCapCoercivity g (metricDeriv g) (ρ / 2) (2 * ρ) (e p) 1 ρ η ∧
      (∀ y ∈ lensCap (e p) 1 ρ η, y ∈ e.target ∧ r₀ < ‖e.symm y‖ ∧ ‖e.symm y‖ < R') := by
  obtain ⟨e, g, ρ, cg, Cg, Mg, Kg, hch, hgm⟩ :=
    a5_chart G r₀ R r c₀ C M p hG hr₀ hr₀r hrR hp hc₀ hC hM hg hconv
  obtain ⟨η₀, hη₀, hcoer⟩ := a6_proved g ρ (e p) cg Cg Mg Kg 1 hgm one_pos le_rfl
  have hρ := hgm.ρ_pos
  have hx₁ : ‖e p‖ = ρ := hgm.norm_x₁
  set W : Set E3 := e.target ∩ e.symm ⁻¹' {z | r₀ < ‖z‖ ∧ ‖z‖ < R'}
  have hWo : IsOpen W := e.isOpen_inter_preimage_symm
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  have hxW : e p ∈ W := ⟨e.map_source hch.mem, by
    simp only [mem_preimage, mem_ofPred_eq, e.left_inv hch.mem, hp]
    exact ⟨hr₀r, hrR.trans_lt hRR'⟩⟩
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hWo _ hxW
  set η : ℝ := min (min (η₀ / 2) (ρ / 2)) (ε ^ 2 / (4 * ρ))
  have hη0 : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (by positivity)
  have hηη₀ : η < η₀ := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hηρ : η ≤ ρ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hηε : 4 * ρ * η ≤ ε ^ 2 := by
    have h1 : η ≤ ε ^ 2 / (4 * ρ) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hcapW : ∀ y ∈ lensCap (e p) 1 ρ η, y ∈ e.target ∧ r₀ < ‖e.symm y‖ ∧ ‖e.symm y‖ < R' := by
    intro y hy
    have h1 := lensCap_subset_ball one_pos hx₁ (by linarith) hy
    have h2 : ‖y - e p‖ < ε := by
      have : ‖y - e p‖ ^ 2 < ε ^ 2 := by linarith
      exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 this
    have hmem := hεW (show y ∈ ball (e p) ε by rwa [mem_ball, dist_eq_norm])
    exact ⟨hmem.1, hmem.2.1, hmem.2.2⟩
  exact ⟨e, g, ρ, η, cg, Cg, Mg, Kg, hch, hgm, hη0, hηρ, hcoer η ⟨hη0, hηη₀⟩, hcapW⟩

/-- **Unconditional local quantitative Hölder stability** at any outer-boundary point `p ∈ S_R`
of a curved 3D shell `outerShell3D r₀ R`, with explicit exponent `3 / 56`. -/
theorem local_holder_stability_at_boundary_point
    {G : Form3D} {r₀ R c₀ C M : ℝ} {p : E3}
    (hG : SmoothMetric G) (hr₀ : 0 < r₀) (hr₀R : r₀ < R)
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hg : CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hp : ‖p‖ = R) :
    ∃ (δ C_stab : ℝ), 0 < δ ∧ 0 < C_stab ∧
      ∀ {f : E3 → ℝ} {M_f L E : ℝ},
        0 ≤ M_f → 0 ≤ L → 0 ≤ E →
        ContinuousOn f (outerShell3D r₀ R) →
        (∀ z ∈ outerShell3D r₀ R, |f z| ≤ M_f) →
        (∀ z₁ ∈ outerShell3D r₀ R, ∀ z₂ ∈ outerShell3D r₀ R,
          |f z₁ - f z₂| ≤ L * ‖z₁ - z₂‖) →
        ShellXRayBound G (metricDeriv G) r₀ R f E →
        ∀ z ∈ ball p δ ∩ outerShell3D r₀ R,
          |f z| ≤ C_stab * (1 + M_f + L) * E ^ (3 / 56 : ℝ) := by
  obtain ⟨R', c₀', C', M', hRR', hc₀', hC', hM', hg', hconv'⟩ :=
    exists_collar_extend hG hr₀ hr₀R hc₀ hC hM hg hconv
  obtain ⟨K, hK0, hK⟩ := exists_derivLipschitz_metricDeriv (hG.smooth.of_le (by norm_num)) R
  obtain ⟨K', hK0', hK'⟩ := exists_derivLipschitz_metricDeriv (hG.smooth.of_le (by norm_num)) R'
  obtain ⟨e, g, ρ, η, cg, Cg, Mg, Kg, hch, hgm, hη0, hηρ, hcoer, hcapW⟩ :=
    exists_cap_setup_at_point hG hr₀ hr₀R le_rfl hRR' hp hc₀ hC hM hg hconv
      hc₀' hC' hM' hg' hconv'
  obtain ⟨δ, C_stab, hδ, hCs, hbound⟩ :=
    single_cap_holder_of_cone_bound hgm hch hr₀ hr₀R le_rfl hp hη0 hηρ hcoer hcapW
  refine ⟨δ, C_stab, hδ, hCs, ?_⟩
  intro f M_f L E hMf hL hE hfc hfb hfl hI z hz
  refine hbound hMf hL hE hfc hfb hfl ?_ z hz hz.2.2
  intro γ γ' γ'' a b s hab hγ hγa hγb hs _ hcone
  exact cap_cone_bound_at_outer_sphere a5_geodesic hG hgm hch hr₀ hr₀R hRR'.le
    hc₀ hC hM hg hconv hK0 hK hc₀' hC' hM' hg' hconv' hK0' hK' hηρ hcapW hE hI
    γ γ' γ'' a b s hab hγ hγa hγb hs hcone

/-- **Unconditional outer-collar quantitative Hölder stability** on a full spherical collar
`outerShell3D (R - σ) R` (`σ > 0` depending on `G, r₀, R, c₀, C, M`), with explicit exponent
`3 / 56`. Obtained by taking a finite compact subcover of `S_R`. -/
theorem outer_collar_holder_stability
    {G : Form3D} {r₀ R c₀ C M : ℝ}
    (hG : SmoothMetric G) (hr₀ : 0 < r₀) (hr₀R : r₀ < R)
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hg : CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R < 1) :
    ∃ (σ C_stab : ℝ), 0 < σ ∧ r₀ < R - σ ∧ 0 < C_stab ∧
      ∀ {f : E3 → ℝ} {M_f L E : ℝ},
        0 ≤ M_f → 0 ≤ L → 0 ≤ E →
        ContinuousOn f (outerShell3D r₀ R) →
        (∀ z ∈ outerShell3D r₀ R, |f z| ≤ M_f) →
        (∀ z₁ ∈ outerShell3D r₀ R, ∀ z₂ ∈ outerShell3D r₀ R,
          |f z₁ - f z₂| ≤ L * ‖z₁ - z₂‖) →
        ShellXRayBound G (metricDeriv G) r₀ R f E →
        ∀ z ∈ outerShell3D (R - σ) R,
          |f z| ≤ C_stab * (1 + M_f + L) * E ^ (3 / 56 : ℝ) := by
  classical
  have hloc : ∀ p ∈ sphere (0 : E3) R,
      ∃ (δ C_stab : ℝ), 0 < δ ∧ 0 < C_stab ∧
        ∀ {f : E3 → ℝ} {M_f L E : ℝ},
          0 ≤ M_f → 0 ≤ L → 0 ≤ E →
          ContinuousOn f (outerShell3D r₀ R) →
          (∀ z ∈ outerShell3D r₀ R, |f z| ≤ M_f) →
          (∀ z₁ ∈ outerShell3D r₀ R, ∀ z₂ ∈ outerShell3D r₀ R,
            |f z₁ - f z₂| ≤ L * ‖z₁ - z₂‖) →
          ShellXRayBound G (metricDeriv G) r₀ R f E →
          ∀ z ∈ ball p δ ∩ outerShell3D r₀ R,
            |f z| ≤ C_stab * (1 + M_f + L) * E ^ (3 / 56 : ℝ) :=
    fun p hp => local_holder_stability_at_boundary_point hG hr₀ hr₀R hc₀ hC hM hg hconv
      (mem_sphere_zero_iff_norm.1 hp)
  choose δ_f C_f hδ_f hC_f hbd_f using fun p : sphere (0 : E3) R => hloc p.1 p.2
  have hcov : sphere (0 : E3) R ⊆ ⋃ p : sphere (0 : E3) R, ball p.1 (δ_f p) :=
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hδ_f ⟨x, hx⟩)⟩
  obtain ⟨s, hs⟩ := (isCompact_sphere (0 : E3) R).elim_finite_subcover
    (fun p : sphere (0 : E3) R => ball p.1 (δ_f p)) (fun _ => isOpen_ball) hcov
  set U : Set E3 := ⋃ p ∈ s, ball p.1 (δ_f p)
  have hUo : IsOpen U := isOpen_biUnion fun _ _ => isOpen_ball
  obtain ⟨σ₀, hσ₀, hthick⟩ :=
    (isCompact_sphere (0 : E3) R).exists_thickening_subset_open hUo hs
  set σ : ℝ := min (σ₀ / 2) ((R - r₀) / 2)
  have hσ_pos : 0 < σ := lt_min (by linarith) (by linarith)
  have hr₀_lt : r₀ < R - σ := by linarith [min_le_right (σ₀ / 2) ((R - r₀) / 2)]
  set C_stab : ℝ := 1 + ∑ p ∈ s, C_f p
  have hC_pos : 0 < C_stab := by
    have hsum : 0 ≤ ∑ p ∈ s, C_f p := Finset.sum_nonneg fun p _ => (hC_f p).le
    linarith
  refine ⟨σ, C_stab, hσ_pos, hr₀_lt, hC_pos, ?_⟩
  intro f M_f L E hMf hL hE hfc hfb hfl hI z hz
  have hz_sh : z ∈ outerShell3D r₀ R := ⟨by linarith [hz.1], hz.2⟩
  have hz0 : z ≠ 0 := fun h0 => by
    have h1 := hz.1; rw [h0, norm_zero] at h1; linarith
  have hR_pos : 0 < R := hr₀.trans hr₀R
  set q : E3 := (R / ‖z‖) • z
  have hq_sph : q ∈ sphere (0 : E3) R := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_pos_iff.2 hz0).ne']
  have hdist : dist z q < σ₀ := by
    have h1 : z - q = (1 - R / ‖z‖) • z := by
      simp only [q, sub_smul, one_smul]
    rw [dist_eq_norm, h1, norm_smul, Real.norm_eq_abs]
    have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have h2 : |1 - R / ‖z‖| * ‖z‖ = R - ‖z‖ := by
      rw [show 1 - R / ‖z‖ = -(R - ‖z‖) / ‖z‖ by field_simp; ring, abs_div, abs_neg,
        abs_of_nonneg (sub_nonneg.2 hz.2), abs_of_pos hzn, div_mul_cancel₀ _ hzn.ne']
    rw [h2]
    linarith [hz.1, min_le_left (σ₀ / 2) ((R - r₀) / 2)]
  have hzU : z ∈ U := hthick (Metric.mem_thickening_iff.2 ⟨q, hq_sph, hdist⟩)
  obtain ⟨p, hps, hzp⟩ := mem_iUnion₂.1 hzU
  have h1 := hbd_f p hMf hL hE hfc hfb hfl hI z ⟨hzp, hz_sh⟩
  have hCp_le : C_f p ≤ C_stab := by
    have hle : C_f p ≤ ∑ q ∈ s, C_f q :=
      Finset.single_le_sum (fun q _ => (hC_f q).le) hps
    dsimp only [C_stab]; linarith
  have hfac_nn : 0 ≤ (1 + M_f + L) * E ^ (3 / 56 : ℝ) := by positivity
  calc |f z| ≤ C_f p * (1 + M_f + L) * E ^ (3 / 56 : ℝ) := h1
    _ = C_f p * ((1 + M_f + L) * E ^ (3 / 56 : ℝ)) := by ring
    _ ≤ C_stab * ((1 + M_f + L) * E ^ (3 / 56 : ℝ)) := mul_le_mul_of_nonneg_right hCp_le hfac_nn
    _ = C_stab * (1 + M_f + L) * E ^ (3 / 56 : ℝ) := by ring

/-- **Unconditional single-layer Hölder peeling step** at any intermediate radius `r ∈ (r₀, R]`.
Given shell X-ray data bounded by `E_data` and exterior values on `‖z‖ ≥ r` bounded by `E_outer`,
`f` satisfies an explicit `E ^ (3 / 56)` bound on the deepened collar
`outerShell3D (max r₀ (r - σ)) R`. -/
theorem shell_peeling_step_holder_stability
    {G : Form3D} {r₀ R r c₀ C M : ℝ}
    (hG : SmoothMetric G) (hr₀ : 0 < r₀) (hr₀r : r₀ < r) (hrR : r ≤ R)
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hg : CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R < 1) :
    ∃ (σ C_layer : ℝ), 0 < σ ∧ 0 < C_layer ∧
      ∀ {f : E3 → ℝ} {M_f L E_data E_outer : ℝ},
        0 ≤ M_f → 0 ≤ L → 0 ≤ E_data → 0 ≤ E_outer →
        ContinuousOn f (outerShell3D r₀ R) →
        (∀ z ∈ outerShell3D r₀ R, |f z| ≤ M_f) →
        (∀ z₁ ∈ outerShell3D r₀ R, ∀ z₂ ∈ outerShell3D r₀ R,
          |f z₁ - f z₂| ≤ L * ‖z₁ - z₂‖) →
        ShellXRayBound G (metricDeriv G) r₀ R f E_data →
        (∀ z ∈ outerShell3D r₀ R, r ≤ ‖z‖ → |f z| ≤ E_outer) →
        ∀ z ∈ outerShell3D (max r₀ (r - σ)) R,
          |f z| ≤ E_outer + C_layer * (1 + M_f + L) *
            (E_data + (2 * (R / √(convexConst c₀ C M R))) * E_outer) ^ (3 / 56 : ℝ) := by
  classical
  have hr₀R : r₀ < R := hr₀r.trans_le hrR
  obtain ⟨R', c₀', C', M', hRR', hc₀', hC', hM', hg', hconv'⟩ :=
    exists_collar_extend hG hr₀ hr₀R hc₀ hC hM hg hconv
  obtain ⟨K, hK0, hK⟩ := exists_derivLipschitz_metricDeriv (hG.smooth.of_le (by norm_num)) R
  obtain ⟨K', hK0', hK'⟩ := exists_derivLipschitz_metricDeriv (hG.smooth.of_le (by norm_num)) R'
  have hloc : ∀ p ∈ sphere (0 : E3) r,
      ∃ (δ C_p : ℝ), 0 < δ ∧ 0 < C_p ∧
        ∀ {f : E3 → ℝ} {M_f L E_data E_outer : ℝ},
          0 ≤ M_f → 0 ≤ L → 0 ≤ E_data → 0 ≤ E_outer →
          ContinuousOn f (outerShell3D r₀ R) →
          (∀ z ∈ outerShell3D r₀ R, |f z| ≤ M_f) →
          (∀ z₁ ∈ outerShell3D r₀ R, ∀ z₂ ∈ outerShell3D r₀ R,
            |f z₁ - f z₂| ≤ L * ‖z₁ - z₂‖) →
          ShellXRayBound G (metricDeriv G) r₀ R f E_data →
          (∀ z ∈ outerShell3D r₀ R, r ≤ ‖z‖ → |f z| ≤ E_outer) →
          ∀ z ∈ ball p δ ∩ outerShell3D r₀ R, ‖z‖ ≤ r →
            |f z| ≤ C_p * (1 + M_f + L) *
              (E_data + (2 * (R / √(convexConst c₀ C M R))) * E_outer) ^ (3 / 56 : ℝ) := by
    intro p hp
    have hpn : ‖p‖ = r := mem_sphere_zero_iff_norm.1 hp
    obtain ⟨e, g, ρ, η, cg, Cg, Mg, Kg, hch, hgm, hη0, hηρ, hcoer, hcapW⟩ :=
      exists_cap_setup_at_point hG hr₀ hr₀r hrR hRR' hpn hc₀ hC hM hg hconv
        hc₀' hC' hM' hg' hconv'
    obtain ⟨δ, C_p, hδ, hCp, hbound⟩ :=
      single_cap_holder_of_cone_bound hgm hch hr₀ hr₀r hrR hpn hη0 hηρ hcoer hcapW
    refine ⟨δ, C_p, hδ, hCp, ?_⟩
    intro f M_f L E_data E_outer hMf hL hEd hEo hfc hfb hfl hI houter z hz hzr
    have hκG : 0 < convexConst c₀ C M R := div_pos (by linarith) hC
    have hRpos : 0 < R := hr₀.trans hr₀R
    have hEcomb : 0 ≤ E_data + (2 * (R / √(convexConst c₀ C M R))) * E_outer := by positivity
    refine hbound hMf hL hEcomb hfc hfb hfl ?_ z hz hzr
    intro γ γ' γ'' a b s hab hγ hγa hγb hs _ hcone
    exact cap_cone_bound_of_shell_bound a5_geodesic hG hgm hch hr₀ hr₀r hrR hRR'.le
      hc₀ hC hM hg hconv hK0 hK hc₀' hC' hM' hg' hconv' hK0' hK' hηρ hcapW hfc hEd hEo
      hI houter γ γ' γ'' a b s hab hγ hγa hγb hs hcone
  choose δ_f C_f hδ_f hC_f hbd_f using fun p : sphere (0 : E3) r => hloc p.1 p.2
  have hcov : sphere (0 : E3) r ⊆ ⋃ p : sphere (0 : E3) r, ball p.1 (δ_f p) :=
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hδ_f ⟨x, hx⟩)⟩
  obtain ⟨s, hs⟩ := (isCompact_sphere (0 : E3) r).elim_finite_subcover
    (fun p : sphere (0 : E3) r => ball p.1 (δ_f p)) (fun _ => isOpen_ball) hcov
  set U : Set E3 := ⋃ p ∈ s, ball p.1 (δ_f p)
  have hUo : IsOpen U := isOpen_biUnion fun _ _ => isOpen_ball
  obtain ⟨σ₀, hσ₀, hthick⟩ :=
    (isCompact_sphere (0 : E3) r).exists_thickening_subset_open hUo hs
  set σ : ℝ := σ₀ / 2
  have hσ_pos : 0 < σ := by positivity
  set C_layer : ℝ := 1 + ∑ p ∈ s, C_f p
  have hCl_pos : 0 < C_layer := by
    have hsum : 0 ≤ ∑ p ∈ s, C_f p := Finset.sum_nonneg fun p _ => (hC_f p).le
    linarith
  refine ⟨σ, C_layer, hσ_pos, hCl_pos, ?_⟩
  intro f M_f L E_data E_outer hMf hL hEd hEo hfc hfb hfl hI houter z hz
  have hz_sh : z ∈ outerShell3D r₀ R := ⟨(le_max_left _ _).trans hz.1, hz.2⟩
  have hκG : 0 < convexConst c₀ C M R := div_pos (by linarith) hC
  have hRpos : 0 < R := hr₀.trans hr₀R
  have hterm_nn : 0 ≤ C_layer * (1 + M_f + L) *
      (E_data + (2 * (R / √(convexConst c₀ C M R))) * E_outer) ^ (3 / 56 : ℝ) := by positivity
  by_cases hzr : r ≤ ‖z‖
  · exact (houter z hz_sh hzr).trans (by linarith)
  · rw [not_le] at hzr
    have hz0 : z ≠ 0 := fun h0 => by
      have := hz_sh.1; rw [h0, norm_zero] at this; linarith
    have hr_pos : 0 < r := hr₀.trans hr₀r
    set q : E3 := (r / ‖z‖) • z
    have hq_sph : q ∈ sphere (0 : E3) r := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_pos_iff.2 hz0).ne']
    have hdist : dist z q < σ₀ := by
      have h1 : z - q = (1 - r / ‖z‖) • z := by simp only [q, sub_smul, one_smul]
      rw [dist_eq_norm, h1, norm_smul, Real.norm_eq_abs]
      have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have h2 : |1 - r / ‖z‖| * ‖z‖ = r - ‖z‖ := by
        rw [show 1 - r / ‖z‖ = -(r - ‖z‖) / ‖z‖ by field_simp; ring, abs_div, abs_neg,
          abs_of_nonneg (sub_nonneg.2 hzr.le), abs_of_pos hzn, div_mul_cancel₀ _ hzn.ne']
      rw [h2]
      have h3 : r - σ ≤ ‖z‖ := (le_max_right _ _).trans hz.1
      dsimp only [σ] at h3
      linarith
    have hzU : z ∈ U := hthick (Metric.mem_thickening_iff.2 ⟨q, hq_sph, hdist⟩)
    obtain ⟨p, hps, hzp⟩ := mem_iUnion₂.1 hzU
    have h1 := hbd_f p hMf hL hEd hEo hfc hfb hfl hI houter z ⟨hzp, hz_sh⟩ hzr.le
    have hCp_le : C_f p ≤ C_layer := by
      have hle : C_f p ≤ ∑ q ∈ s, C_f q :=
        Finset.single_le_sum (fun q _ => (hC_f q).le) hps
      dsimp only [C_layer]; linarith
    have hfac_nn : 0 ≤ (1 + M_f + L) *
        (E_data + (2 * (R / √(convexConst c₀ C M R))) * E_outer) ^ (3 / 56 : ℝ) := by positivity
    calc |f z|
        ≤ C_f p * ((1 + M_f + L) *
            (E_data + (2 * (R / √(convexConst c₀ C M R))) * E_outer) ^ (3 / 56 : ℝ)) := by
            linarith
      _ ≤ C_layer * ((1 + M_f + L) *
            (E_data + (2 * (R / √(convexConst c₀ C M R))) * E_outer) ^ (3 / 56 : ℝ)) :=
            mul_le_mul_of_nonneg_right hCp_le hfac_nn
      _ ≤ E_outer + C_layer * (1 + M_f + L) *
            (E_data + (2 * (R / √(convexConst c₀ C M R))) * E_outer) ^ (3 / 56 : ℝ) := by
            linarith

/-- **Global quantitative Hölder stability on the full shell `outerShell3D r₀ R`** given a uniform
lower step `σ_min > 0` and uniform peeling constant `C_step > 0` across radii `r ∈ (r₀, R]`.
The explicit Hölder exponent is `(3 / 56) ^ N` where `N = max 1 ⌈(R - r₀) / σ_min⌉₊`. -/
theorem global_holder_stability_of_uniform_step
    {G : Form3D} {r₀ R c₀ C M σ_min C_step M_f L : ℝ}
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (_hc₀ : 0 < c₀) (hC : 0 < C) (_hM : 0 ≤ M)
    (hconv : 3 / (2 * c₀) * M * R < 1)
    (hσ : 0 < σ_min) (hCs : 0 < C_step) (hMf : 0 ≤ M_f) (hL : 0 ≤ L)
    (hbase : ∀ {f : E3 → ℝ} {E_data : ℝ}, 0 ≤ E_data →
      ContinuousOn f (outerShell3D r₀ R) →
      (∀ z ∈ outerShell3D r₀ R, |f z| ≤ M_f) →
      (∀ z₁ ∈ outerShell3D r₀ R, ∀ z₂ ∈ outerShell3D r₀ R,
        |f z₁ - f z₂| ≤ L * ‖z₁ - z₂‖) →
      ShellXRayBound G (metricDeriv G) r₀ R f E_data →
      ∀ z ∈ outerShell3D (max r₀ (R - σ_min)) R,
        |f z| ≤ C_step * (1 + M_f + L) * E_data ^ (3 / 56 : ℝ))
    (hstep : ∀ r ∈ Ioc r₀ R, ∀ {f : E3 → ℝ} {E_data E_outer : ℝ},
      0 ≤ E_data → 0 ≤ E_outer →
      ContinuousOn f (outerShell3D r₀ R) →
      (∀ z ∈ outerShell3D r₀ R, |f z| ≤ M_f) →
      (∀ z₁ ∈ outerShell3D r₀ R, ∀ z₂ ∈ outerShell3D r₀ R,
        |f z₁ - f z₂| ≤ L * ‖z₁ - z₂‖) →
      ShellXRayBound G (metricDeriv G) r₀ R f E_data →
      (∀ z ∈ outerShell3D r₀ R, r ≤ ‖z‖ → |f z| ≤ E_outer) →
      ∀ z ∈ outerShell3D (max r₀ (r - σ_min)) R,
        |f z| ≤ E_outer + C_step * (1 + M_f + L) *
          (E_data + (2 * (R / √(convexConst c₀ C M R))) * E_outer) ^ (3 / 56 : ℝ)) :
    ∃ (C_glob : ℝ), 0 < C_glob ∧
      ∀ {f : E3 → ℝ} {E : ℝ}, 0 ≤ E →
        ContinuousOn f (outerShell3D r₀ R) →
        (∀ z ∈ outerShell3D r₀ R, |f z| ≤ M_f) →
        (∀ z₁ ∈ outerShell3D r₀ R, ∀ z₂ ∈ outerShell3D r₀ R,
          |f z₁ - f z₂| ≤ L * ‖z₁ - z₂‖) →
        ShellXRayBound G (metricDeriv G) r₀ R f E →
        ∀ z ∈ outerShell3D r₀ R,
          |f z| ≤ C_glob * E ^ ((3 / 56 : ℝ) ^ (max 1 ⌈(R - r₀) / σ_min⌉₊)) := by
  set α : ℝ := 3 / 56
  have hα0 : 0 < α := by norm_num
  have hα1 : α ≤ 1 := by norm_num
  set B : ℝ := 1 + M_f + L
  have hB1 : 1 ≤ B := by dsimp only [B]; linarith
  have hB0 : 0 < B := by linarith
  set L_G : ℝ := 2 * (R / √(convexConst c₀ C M R))
  have hκG : 0 < convexConst c₀ C M R := div_pos (by linarith) hC
  have hRpos : 0 < R := hr₀.trans hr₀R
  have hLG0 : 0 ≤ L_G := by positivity
  -- Recursive constant sequence `K n` for `n`-layer peeling on `0 ≤ E ≤ 1`.
  let K : ℕ → ℝ := Nat.rec (C_step * B) fun _ kn =>
    kn + C_step * B * (1 + L_G * kn) ^ α
  have hK_pos : ∀ n, 0 < K n := by
    intro n; induction n with
    | zero => exact mul_pos hCs hB0
    | succ n ih =>
        change 0 < K n + C_step * B * (1 + L_G * K n) ^ α
        have : 0 < C_step * B * (1 + L_G * K n) ^ α := by positivity
        linarith
  have hind : ∀ n : ℕ, ∀ {f : E3 → ℝ} {E : ℝ}, 0 ≤ E → E ≤ 1 →
      ContinuousOn f (outerShell3D r₀ R) →
      (∀ z ∈ outerShell3D r₀ R, |f z| ≤ M_f) →
      (∀ z₁ ∈ outerShell3D r₀ R, ∀ z₂ ∈ outerShell3D r₀ R, |f z₁ - f z₂| ≤ L * ‖z₁ - z₂‖) →
      ShellXRayBound G (metricDeriv G) r₀ R f E →
      ∀ z ∈ outerShell3D (max r₀ (R - (n + 1 : ℝ) * σ_min)) R,
        |f z| ≤ K n * E ^ (α ^ (n + 1)) := by
    intro n
    induction n with
    | zero =>
        intro f E hE _ hfc hfb hfl hI z hz
        simp only [Nat.cast_zero, zero_add, one_mul, pow_one] at hz ⊢
        exact hbase hE hfc hfb hfl hI z hz
    | succ n ih =>
        intro f E hE hE1 hfc hfb hfl hI z hz
        set r_n : ℝ := R - (n + 1 : ℝ) * σ_min
        have hpow_le : α ^ (n + 2) ≤ α ^ (n + 1) :=
          pow_le_pow_of_le_one hα0.le hα1 (Nat.le_succ _)
        have hpow_le1 : α ^ (n + 1) ≤ 1 := pow_le_one₀ hα0.le hα1
        have hE_mon : E ^ (α ^ (n + 1)) ≤ E ^ (α ^ (n + 2)) := by
          rcases hE.lt_or_eq with hEp | rfl
          · exact Real.rpow_le_rpow_of_exponent_ge hEp hE1 hpow_le
          · rw [Real.zero_rpow (pow_pos hα0 _).ne', Real.zero_rpow (pow_pos hα0 _).ne']
        have hE_le_pow : E ≤ E ^ (α ^ (n + 1)) := by
          rcases hE.lt_or_eq with hEp | rfl
          · simpa using Real.rpow_le_rpow_of_exponent_ge hEp hE1 hpow_le1
          · rw [Real.zero_rpow (pow_pos hα0 _).ne']
        by_cases hrn : r_n ≤ r₀
        · have hmax : max r₀ (R - ((n + 1 : ℕ) + 1 : ℝ) * σ_min) = r₀ := by
            rw [max_eq_left]; push_cast; linarith
          have hmax' : max r₀ r_n = r₀ := max_eq_left hrn
          have hz' : z ∈ outerShell3D (max r₀ r_n) R := by rwa [hmax, ← hmax'] at hz
          have h1 := ih hE hE1 hfc hfb hfl hI z hz'
          have hKn_le : K n ≤ K (n + 1) := by
            change K n ≤ K n + C_step * B * (1 + L_G * K n) ^ α
            have : 0 ≤ C_step * B * (1 + L_G * K n) ^ α := by
              have := hK_pos n; positivity
            linarith
          calc |f z| ≤ K n * E ^ (α ^ (n + 1)) := h1
            _ ≤ K (n + 1) * E ^ (α ^ (n + 2)) :=
                mul_le_mul hKn_le hE_mon (Real.rpow_nonneg hE _) (hK_pos (n + 1)).le
        · rw [not_le] at hrn
          have hrn_mem : r_n ∈ Ioc r₀ R := ⟨hrn, by dsimp only [r_n]; nlinarith⟩
          have houter : ∀ w ∈ outerShell3D r₀ R, r_n ≤ ‖w‖ →
              |f w| ≤ K n * E ^ (α ^ (n + 1)) := fun w hw hwr =>
            ih hE hE1 hfc hfb hfl hI w ⟨max_le hw.1 hwr, hw.2⟩
          have hsub : r_n - σ_min = R - ((n + 1 : ℕ) + 1 : ℝ) * σ_min := by
            dsimp only [r_n]; push_cast; ring
          have hz' : z ∈ outerShell3D (max r₀ (r_n - σ_min)) R := by rwa [hsub]
          have hKn_nn : 0 ≤ K n := (hK_pos n).le
          have hEo_nn : 0 ≤ K n * E ^ (α ^ (n + 1)) :=
            mul_nonneg hKn_nn (Real.rpow_nonneg hE _)
          have hst := hstep r_n hrn_mem hE hEo_nn hfc hfb hfl hI houter z hz'
          have hcomb : E + L_G * (K n * E ^ (α ^ (n + 1))) ≤
              (1 + L_G * K n) * E ^ (α ^ (n + 1)) := by nlinarith
          have hrpow : (E + L_G * (K n * E ^ (α ^ (n + 1)))) ^ α ≤
              (1 + L_G * K n) ^ α * E ^ (α ^ (n + 2)) := by
            have h1 := Real.rpow_le_rpow (by positivity) hcomb hα0.le
            have h2 : ((1 + L_G * K n) * E ^ (α ^ (n + 1))) ^ α =
                (1 + L_G * K n) ^ α * E ^ (α ^ (n + 2)) := by
              rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hE _),
                ← Real.rpow_mul hE, ← pow_succ]
            exact h1.trans_eq h2
          calc |f z|
              ≤ K n * E ^ (α ^ (n + 1)) +
                  C_step * B * (E + L_G * (K n * E ^ (α ^ (n + 1)))) ^ α := hst
            _ ≤ K n * E ^ (α ^ (n + 2)) +
                  C_step * B * ((1 + L_G * K n) ^ α * E ^ (α ^ (n + 2))) := by
                gcongr
            _ = K (n + 1) * E ^ (α ^ (n + 2)) := by
                change _ = (K n + C_step * B * (1 + L_G * K n) ^ α) * E ^ (α ^ (n + 2))
                ring
  set N : ℕ := max 1 ⌈(R - r₀) / σ_min⌉₊
  have hN1 : 1 ≤ N := le_max_left _ _
  set C_glob : ℝ := max (K (N - 1)) (M_f + 1)
  have hCg_pos : 0 < C_glob := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C_glob, hCg_pos, ?_⟩
  intro f E hE hfc hfb hfl hI z hz
  by_cases hE1 : E ≤ 1
  · have hN_cov : R - ((N - 1 : ℕ) + 1 : ℝ) * σ_min ≤ r₀ := by
      have hcast : ((N - 1 : ℕ) + 1 : ℝ) = (N : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hN1
      rw [hcast]
      have hceil : (R - r₀) / σ_min ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right 1 _))
      have hmul := (div_le_iff₀ hσ).1 hceil
      linarith
    have hmax : max r₀ (R - ((N - 1 : ℕ) + 1 : ℝ) * σ_min) = r₀ := max_eq_left hN_cov
    have hz' : z ∈ outerShell3D (max r₀ (R - ((N - 1 : ℕ) + 1 : ℝ) * σ_min)) R := by
      rwa [hmax]
    have h1 := hind (N - 1) hE hE1 hfc hfb hfl hI z hz'
    rw [Nat.sub_add_cancel hN1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hE _))
  · rw [not_le] at hE1
    have h1 : (1 : ℝ) ≤ E ^ (α ^ N) := Real.one_le_rpow hE1.le (pow_nonneg hα0.le N)
    have h2 : M_f ≤ C_glob := (by linarith : M_f ≤ M_f + 1).trans (le_max_right _ _)
    calc |f z| ≤ M_f := hfb z hz
      _ ≤ C_glob * 1 := by linarith
      _ ≤ C_glob * E ^ (α ^ N) := mul_le_mul_of_nonneg_left h1 hCg_pos.le

/-- **Unconditional global uniform stability on the entire shell `outerShell3D r₀ R`** for
uniformly bounded `L`-Lipschitz functions, combining Arzelà–Ascoli compactness with
`ThinCapShellInjectivity3D.shell_injective`. -/
theorem global_uniform_stability_of_lipschitz
    {G : Form3D} {r₀ R c₀ C M M_f L : ℝ}
    (hG : SmoothMetric G) (hr₀ : 0 < r₀) (hr₀R : r₀ < R)
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hg : CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R < 1)
    (hL : 0 ≤ L) :
    ∀ ε > 0, ∃ δ > 0, ∀ {f : E3 → ℝ},
      ContinuousOn f (outerShell3D r₀ R) →
      (∀ z ∈ outerShell3D r₀ R, |f z| ≤ M_f) →
      (∀ z₁ ∈ outerShell3D r₀ R, ∀ z₂ ∈ outerShell3D r₀ R,
        |f z₁ - f z₂| ≤ L * ‖z₁ - z₂‖) →
      ShellXRayBound G (metricDeriv G) r₀ R f δ →
      ∀ z ∈ outerShell3D r₀ R, |f z| < ε := by
  classical
  intro ε hε
  by_contra hnot
  push Not at hnot
  -- Extract a sequence `f_n` with X-ray bound `1 / (n + 1)` and max norm `≥ ε`.
  have hex : ∀ n : ℕ, ∃ (f : E3 → ℝ) (z : E3),
      ContinuousOn f (outerShell3D r₀ R) ∧
      (∀ w ∈ outerShell3D r₀ R, |f w| ≤ M_f) ∧
      (∀ w₁ ∈ outerShell3D r₀ R, ∀ w₂ ∈ outerShell3D r₀ R, |f w₁ - f w₂| ≤ L * ‖w₁ - w₂‖) ∧
      ShellXRayBound G (metricDeriv G) r₀ R f (1 / (n + 1 : ℝ)) ∧
      z ∈ outerShell3D r₀ R ∧ ε ≤ |f z| := by
    intro n
    obtain ⟨f, hfc, hfb, hfl, hI, z, hz, hfz⟩ := hnot (1 / (n + 1 : ℝ)) (by positivity)
    exact ⟨f, z, hfc, hfb, hfl, hI, hz, hfz⟩
  choose f_seq z_seq hfc_seq hfb_seq hfl_seq hI_seq hz_seq hfz_seq using hex
  set S : Set E3 := outerShell3D r₀ R
  have hS_comp : IsCompact S := (isCompact_closedBall (0 : E3) R).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun z hz => mem_closedBall_zero_iff.2 hz.2
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS_comp
  -- Lift `f_seq n` to `S →ᵇ ℝ` inside the compact Arzelà–Ascoli set `A`.
  let u_seq : ℕ → (S →ᵇ ℝ) := fun n =>
    BoundedContinuousFunction.mkOfBound
      ⟨fun x : S => f_seq n x.1, (hfc_seq n).domRestrict⟩ (2 * M_f)
      fun x y => by
        rw [Real.dist_eq]
        calc |f_seq n x.1 - f_seq n y.1|
            ≤ |f_seq n x.1| + |f_seq n y.1| := abs_sub _ _
          _ ≤ M_f + M_f := add_le_add (hfb_seq n x.1 x.2) (hfb_seq n y.1 y.2)
          _ = 2 * M_f := by ring
  have hu_apply : ∀ n (x : S), u_seq n x = f_seq n x.1 := fun _ _ => rfl
  set A : Set (S →ᵇ ℝ) :=
    {u | (∀ x : S, |u x| ≤ M_f) ∧ (∀ x y : S, |u x - u y| ≤ L * dist x y)}
  have hu_mem : ∀ n, u_seq n ∈ A := fun n =>
    ⟨fun x => hfb_seq n x.1 x.2, fun x y => by
      simpa [hu_apply, Subtype.dist_eq, dist_eq_norm] using
        hfl_seq n x.1 x.2 y.1 y.2⟩
  have hA_closed : IsClosed A := by
    have h1 : IsClosed {u : S →ᵇ ℝ | ∀ x : S, |u x| ≤ M_f} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun x =>
        isClosed_le
          (continuous_abs.comp (BoundedContinuousFunction.lipschitz_eval_const x).continuous)
          continuous_const
    have h2 : IsClosed {u : S →ᵇ ℝ | ∀ x y : S, |u x - u y| ≤ L * dist x y} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_le
          (continuous_abs.comp ((BoundedContinuousFunction.lipschitz_eval_const x).continuous.sub
            (BoundedContinuousFunction.lipschitz_eval_const y).continuous))
          continuous_const
    exact h1.inter h2
  have hA_eq : Equicontinuous ((↑) : A → S → ℝ) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff_pair]
    intro η hη
    refine ⟨ball x₀ (η / (2 * (L + 1))), ball_mem_nhds x₀ (by positivity), fun x₁ h1 x₂ h2 u => ?_⟩
    rw [mem_ball] at h1 h2
    rw [Real.dist_eq]
    have hL1 : 0 < L + 1 := by linarith
    have hd : dist x₁ x₂ < η / (L + 1) := by
      calc dist x₁ x₂ ≤ dist x₁ x₀ + dist x₂ x₀ := dist_triangle_right x₁ x₂ x₀
        _ < η / (2 * (L + 1)) + η / (2 * (L + 1)) := add_lt_add h1 h2
        _ = η / (L + 1) := by field_simp [hL1.ne']; ring
    have hmul : L * dist x₁ x₂ ≤ L * (η / (L + 1)) :=
      mul_le_mul_of_nonneg_left hd.le hL
    have hlt : L * (η / (L + 1)) < η := by
      rw [mul_div_assoc', div_lt_iff₀ hL1]; nlinarith
    exact (u.2.2 x₁ x₂).trans_lt (hmul.trans_lt hlt)
  have hA_comp : IsCompact A :=
    BoundedContinuousFunction.arzela_ascoli₂ (Icc (-M_f) M_f) isCompact_Icc A hA_closed
      (fun u x hu => abs_le.1 (hu.1 x)) hA_eq
  obtain ⟨u_lim, hu_lim, φ, hφ_mono, hφ_tend⟩ := hA_comp.isSeqCompact hu_mem
  let f_lim : E3 → ℝ := fun z => if hz : z ∈ S then u_lim ⟨z, hz⟩ else 0
  have hflim_cont : ContinuousOn f_lim S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : S.domRestrict f_lim = u_lim := by
      funext ⟨z, hz⟩; simp [Set.domRestrict, f_lim, hz]
    rw [hEq]
    exact u_lim.continuous
  -- Show `ShellXRayVanishes G (metricDeriv G) r₀ R f_lim`.
  have hvan : ShellXRayVanishes G (metricDeriv G) r₀ R f_lim := by
    intro γ γ' γ'' a b hab hγ hγa hγb
    have hγc : ContinuousOn γ (Icc a b) := fun t ht => (hγ.hasDeriv_γ t ht).continuousWithinAt
    have hint_lim : IntervalIntegrable (fun t => f_lim (γ t)) volume a b :=
      (hflim_cont.comp hγc (fun t ht => hγ.in_shell t ht)).intervalIntegrable_of_Icc hab.le
    have h_abs_le : ∀ k : ℕ,
        |∫ t in a..b, f_lim (γ t)| ≤
          dist u_lim (u_seq (φ k)) * (b - a) + 1 / (φ k + 1 : ℝ) := by
      intro k
      have hint_k : IntervalIntegrable (fun t => f_seq (φ k) (γ t)) volume a b :=
        ((hfc_seq (φ k)).comp hγc (fun t ht => hγ.in_shell t ht)).intervalIntegrable_of_Icc hab.le
      have hdiff : |∫ t in a..b, (f_lim (γ t) - f_seq (φ k) (γ t))| ≤
          dist u_lim (u_seq (φ k)) * (b - a) := by
        have h1 : ‖∫ t in a..b, (f_lim (γ t) - f_seq (φ k) (γ t))‖ ≤
            dist u_lim (u_seq (φ k)) * |b - a| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
          have htI : t ∈ Icc a b := by
            rw [Set.uIoc_of_le hab.le] at ht; exact ⟨ht.1.le, ht.2⟩
          have hγt : γ t ∈ S := hγ.in_shell t htI
          rw [Real.norm_eq_abs]
          simpa [f_lim, hγt, hu_apply, Real.dist_eq] using
            BoundedContinuousFunction.dist_coe_le_dist (f := u_lim) (g := u_seq (φ k)) ⟨γ t, hγt⟩
        rwa [Real.norm_eq_abs, abs_of_pos (sub_pos.2 hab)] at h1
      have hsplit : (∫ t in a..b, f_lim (γ t)) =
          (∫ t in a..b, (f_lim (γ t) - f_seq (φ k) (γ t))) +
            ∫ t in a..b, f_seq (φ k) (γ t) := by
        rw [intervalIntegral.integral_sub hint_lim hint_k]; ring
      rw [hsplit]
      exact (abs_add_le _ _).trans
        (add_le_add hdiff (hI_seq (φ k) γ γ' γ'' a b hab hγ hγa hγb))
    have htend_dist : Tendsto (fun k => dist u_lim (u_seq (φ k))) atTop (𝓝 0) := by
      simpa [dist_comm] using tendsto_iff_dist_tendsto_zero.1 hφ_tend
    have htend_inv : Tendsto (fun k : ℕ => (1 : ℝ) / (φ k + 1 : ℝ)) atTop (𝓝 0) := by
      have hnat : Tendsto (fun k : ℕ => (φ k : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hnat
    have htend_rhs : Tendsto
        (fun k => dist u_lim (u_seq (φ k)) * (b - a) + 1 / (φ k + 1 : ℝ)) atTop (𝓝 0) := by
      simpa using (htend_dist.mul_const (b - a)).add htend_inv
    have hnonpos : |∫ t in a..b, f_lim (γ t)| ≤ 0 :=
      ge_of_tendsto htend_rhs (Eventually.of_forall h_abs_le)
    exact abs_nonpos_iff.1 hnonpos
  -- By `#1624`'s `shell_injective`, `f_lim = 0` on `S`, so `u_lim = 0`.
  have hzero : Set.EqOn f_lim (fun _ => (0 : ℝ)) S :=
    shell_injective hG hr₀ hr₀R hc₀ hC hM hg hconv hflim_cont continuousOn_const
      (by simpa [sub_zero] using hvan)
  have hulim0 : ∀ x : S, u_lim x = 0 := fun x => by
    have := hzero x.2
    simpa [f_lim, x.2] using this
  -- Contradiction: `ε ≤ dist (u_seq (φ k)) u_lim → 0`.
  have hε_le : ∀ k : ℕ, ε ≤ dist (u_seq (φ k)) u_lim := fun k => by
    set x : S := ⟨z_seq (φ k), hz_seq (φ k)⟩
    calc ε ≤ |f_seq (φ k) (z_seq (φ k))| := hfz_seq (φ k)
      _ = dist (u_seq (φ k) x) (u_lim x) := by
          simp [hu_apply, x, hulim0 x]
      _ ≤ dist (u_seq (φ k)) u_lim := BoundedContinuousFunction.dist_coe_le_dist x
  have hcontr : ε ≤ 0 :=
    ge_of_tendsto (tendsto_iff_dist_tendsto_zero.1 hφ_tend) (Eventually.of_forall hε_le)
  linarith

end MathlibExt.Analysis.Scattering.ThinCapShellHolderStability3D
