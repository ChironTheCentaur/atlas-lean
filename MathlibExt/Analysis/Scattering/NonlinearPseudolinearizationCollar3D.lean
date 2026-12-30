/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NonRadialCarlemanLayerStripping3D

/-!
# Nonlinear pseudolinearization in a boundary collar (NC-15)

Two metrics `g₁, g₂` on `outerShell3D r₀ r_c` that agree for `‖z‖ ≥ r_c` and have the same travel
times on short rays satisfy `∫ (g₂ - g₁)(γ₁)(γ₁', γ₁') = O(‖γ₂ - γ₁‖²_{C¹})`, where `γ₁` and
`γ₂` are the two geodesics with common endpoints. In a collar of depth `δ` the quadratic remainder
is `O(δ τ ‖g₂ - g₁‖_∞)`, which a coercivity estimate for the linearised problem absorbs without any
smallness assumption on `g₂ - g₁`.

## Main results

* `collar_taylor_smallness_3D`: a `C²` field that vanishes for `‖z‖ ≥ r_c` is at most
  `M₂ δ² / 2` in the collar, and its derivative is at most `M₂ δ`.
* `collar_landau_interpolation`: `‖Dh‖_∞ ≤ 2 √(M₂ ‖h‖_∞)` on the collar.
* `geodesic_energy_pseudolinearization_3D`: the quadratic bound in `‖γ₂ - γ₁‖_{C¹}`, and the bound
  in `‖g₂ - g₁‖_{C¹}` obtained from `geodesic_endpoint_stability_3D`.
* `collar_ray_duration`: a collar ray of depth `δ` satisfies `τ² ≤ C δ`.
* `collar_ray_remainder_sup`: the remainder is at most `C_nl δ τ ‖g₂ - g₁‖_{L^∞(collar)}`.
* `nonlinear_collar_absorption_into_normal_coercivity_3D`: `g₂ = g₁` in the collar for `δ ≤ δ₀`,
  given coercivity of the linearised problem; `nonlinear_collar_absorption_holder_3D` is the same
  with Hölder stability of exponent `α` and an interpolation exponent `θ`, when `2 α θ ≥ 1`.
* `bump_pseudolinearization_witness_3D`: two different metrics on `outerShell3D (1/2) 1` that
  satisfy the hypotheses of the remainder bound.

## What is assumed

The stability of the linearised problem is a hypothesis on the given difference `g₂ - g₁`, not a
theorem of this file. It cannot hold with one constant for all smooth tensors: the ray transform is
smoothing, and it vanishes on the potential tensors that come from diffeomorphisms fixing the
boundary. It stands for the linear stability estimate in a fixed gauge, with a constant that does
not depend on `δ` and is uniform over all frequencies. That estimate is the main step of the
Uhlmann–Vasy and Stefanov–Uhlmann–Vasy theorems. No module of this library proves it, and
finite-mode injectivity results do not supply it, so every use of the absorption theorems stays
conditional on it.

No pair `g₂ ≠ g₁` that satisfies `LinearCollarStability` is exhibited here:
`flat_absorption_hypotheses` takes `g₂ = g₁`, and `bump_pseudolinearization_witness_3D` checks the
remainder bound only. Heuristically, a constant independent of `δ` is impossible for differences
with only normal components, since collar rays meet the spheres at angles of order `√δ`, and for
profiles that vanish to infinite order at `‖z‖ = r_c`, such as the bump of the witness.

The existence of a `g₂`-geodesic in the shell with the endpoints and duration of each `g₁`-ray is
the hypothesis `SameCollarTravelTimes`. This is lens-type data.

## References

No mathematical novelty is claimed. The pseudolinearization identity is due to Stefanov and Uhlmann.

* P. Stefanov, G. Uhlmann, *Rigidity for metrics with the same lengths of geodesics*,
  Math. Res. Lett. 5 (1998), 83–96.
* P. Stefanov, G. Uhlmann, A. Vasy, *Boundary rigidity with partial data*,
  J. Amer. Math. Soc. 29 (2016), 299–332.
* P. Stefanov, G. Uhlmann, A. Vasy, *Local and global boundary rigidity and the geodesic X-ray
  transform in the normal gauge*, Ann. of Math. 194 (2021), 1–95.
* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*,
  Invent. Math. 205 (2016), 83–120.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Fields of bilinear forms on `ℝ³`. -/
abbrev Form3D := E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ

/-! ## Taylor bounds in the collar -/

section Taylor

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The operator norm `‖Dh(z)‖`. -/
def norm₁ (h : E → F) (z : E) : ℝ := ‖fderiv ℝ h z‖

/-- The operator norm `‖D²h(z)‖`. -/
def norm₂ (h : E → F) (z : E) : ℝ := ‖fderiv ℝ (fderiv ℝ h) z‖

lemma norm_fderiv_apply_le (h : E → F) (z d : E) : ‖fderiv ℝ h z d‖ ≤ norm₁ h z * ‖d‖ :=
  ContinuousLinearMap.le_opNorm _ _

lemma norm₁_eq_zero {h : E → F} (hh : ∀ z, h z = 0) (z : E) : norm₁ h z = 0 := by
  have h1 : h = fun _ => 0 := funext hh
  have h2 : fderiv ℝ h z = 0 := by simp [h1]
  rw [norm₁, h2]
  exact ContinuousLinearMap.opNorm_zero

lemma norm₂_eq_zero {h : E → F} (hh : ∀ z, h z = 0) (z : E) : norm₂ h z = 0 := by
  have h1 : h = fun _ => 0 := funext hh
  have h2 : fderiv ℝ (fderiv ℝ h) z = 0 := by simp [h1]
  rw [norm₂, h2]
  exact ContinuousLinearMap.opNorm_zero

lemma contDiff_of_eq_zero {h : E → F} (hh : ∀ z, h z = 0) : ContDiff ℝ 2 h := by
  rw [funext hh]; exact contDiff_const

lemma continuous_norm_of_contDiff {h : E → F} (hh : ContDiff ℝ 2 h) :
    Continuous fun z => ‖h z‖ := hh.continuous.norm

lemma form_norm_sub_le_of_eq {T S : E3 →L[ℝ] E3 →L[ℝ] ℝ} {H : ℝ} (h : T = S) (hH : 0 ≤ H) :
    ‖T - S‖ ≤ H := by
  subst h
  refine ContinuousLinearMap.opNorm_le_bound₂ _ hH fun u v => ?_
  have h0 : (T - T) u v = 0 := sub_self (T u v)
  rw [h0, norm_zero]
  positivity

lemma contDiff_add_smul_sub {χ : E → ℝ} (hχ : ContDiff ℝ 2 χ) (S T : F) :
    ContDiff ℝ 2 fun z => S + χ z • T - S := by
  have h : (fun z => S + χ z • T - S) = fun z => χ z • T := by funext z; abel
  rw [h]
  exact hχ.fun_smul contDiff_const

omit [NormedSpace ℝ E] in
lemma continuous_add_smul {χ : E → ℝ} (hχ : Continuous χ) (S T : F) :
    Continuous fun z => S + χ z • T := continuous_const.add (hχ.smul continuous_const)

/-- First-order Taylor bounds along a segment on which `‖D²h‖ ≤ M₂`. -/
theorem taylor_segment_bounds {h : E → F} (hh : ContDiff ℝ 2 h) {M₂ : ℝ} {x v : E}
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ h) (x + s • v)‖ ≤ M₂) :
    ‖fderiv ℝ h (x + v) - fderiv ℝ h x‖ ≤ M₂ * ‖v‖ ∧
      ‖h (x + v) - h x - fderiv ℝ h x v‖ ≤ M₂ / 2 * ‖v‖ ^ 2 := by
  have hM0 : 0 ≤ M₂ := le_trans (by positivity) (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hd1 : ContDiff ℝ 1 (fderiv ℝ h) := hh.fderiv_right (m := 1) (by norm_num)
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  have hD : ∀ s : ℝ, HasDerivAt (fun s : ℝ => fderiv ℝ h (x + s • v))
      (fderiv ℝ (fderiv ℝ h) (x + s • v) v) s := fun s =>
    ((hd1.differentiable (by norm_num) (x + s • v)).hasFDerivAt).comp_hasDerivAt s (hline s)
  have hDb : ∀ s ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ h (x + s • v) - fderiv ℝ h x‖ ≤ M₂ * ‖v‖ * s := by
    intro s hs
    have h1 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s : ℝ => fderiv ℝ h (x + s • v)) (C := M₂ * ‖v‖)
      (fun t _ => (hD t).hasDerivWithinAt)
      (fun t ht => (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hM t ht))
      ⟨le_rfl, zero_le_one⟩ hs
    simpa [abs_of_nonneg hs.1] using h1
  refine ⟨by simpa using hDb 1 ⟨zero_le_one, le_rfl⟩, ?_⟩
  have hf : ∀ s : ℝ, HasDerivAt (fun s : ℝ => h (x + s • v) - h x - s • fderiv ℝ h x v)
      (fderiv ℝ h (x + s • v) v - fderiv ℝ h x v) s := by
    intro s
    have h1 := ((hh.differentiable (by norm_num) (x + s • v)).hasFDerivAt).comp_hasDerivAt s
      (hline s)
    simpa using (h1.sub_const (h x)).fun_sub ((hasDerivAt_id s).smul_const (fderiv ℝ h x v))
  have hB : ∀ s : ℝ, HasDerivAt (fun s : ℝ => M₂ / 2 * ‖v‖ ^ 2 * s ^ 2) (M₂ * ‖v‖ ^ 2 * s) s := by
    intro s
    have h1 := ((hasDerivAt_id s).pow 2).const_mul (M₂ / 2 * ‖v‖ ^ 2)
    refine h1.congr_deriv ?_
    simp only [id, Nat.cast_ofNat]; ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := (0 : ℝ)) (b := 1)
    (f := fun s : ℝ => h (x + s • v) - h x - s • fderiv ℝ h x v)
    (fun s _ => (hf s).continuousAt.continuousWithinAt) (fun s _ => (hf s).hasDerivWithinAt)
    (B := fun s : ℝ => M₂ / 2 * ‖v‖ ^ 2 * s ^ 2) (by simp) (fun s => hB s) (fun s hs => by
      rw [← _root_.sub_apply]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      calc _ ≤ M₂ * ‖v‖ * s * ‖v‖ := by gcongr; exact hDb s ⟨hs.1, hs.2.le⟩
        _ = _ := by ring) (x := 1) ⟨zero_le_one, le_rfl⟩
  simpa using key

/-- A `C¹` field vanishing for `‖z‖ ≥ r_c > 0` has vanishing derivative there. -/
lemma fderiv_eq_zero_of_vanishing {h : E → F} (hh : ContDiff ℝ 2 h) {r_c : ℝ} (hr : 0 < r_c)
    (hvan : ∀ z, r_c ≤ ‖z‖ → h z = 0) {z : E} (hz : r_c ≤ ‖z‖) : fderiv ℝ h z = 0 := by
  have hext : ∀ y : E, r_c < ‖y‖ → fderiv ℝ h y = 0 := by
    intro y hy
    have hev : h =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hy)] with w hw
      exact hvan w hw.le
    rw [hev.fderiv_eq]; simp
  have hcont : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by norm_num)
  have hlim : Tendsto (fun s : ℝ => fderiv ℝ h ((1 + s) • z)) (𝓝[>] 0) (𝓝 (fderiv ℝ h z)) := by
    have h1 : Continuous fun s : ℝ => fderiv ℝ h ((1 + s) • z) := by fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h2
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (0 : ℝ) < s := hs
  refine (hext _ ?_).symm
  rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  nlinarith

/-- **Collar smallness.** If `h ∈ C²` vanishes for `‖z‖ ≥ r_c` and `‖D²h‖ ≤ M₂` for
`‖z‖ ≥ r_c - δ`, then on the collar `r_c - δ ≤ ‖z‖ ≤ r_c` one has `‖h z‖ ≤ (M₂ / 2) δ²` and
`‖Dh z‖ ≤ M₂ δ`. -/
theorem collar_taylor_smallness_3D {h : E → F} (hh : ContDiff ℝ 2 h) {r_c δ M₂ : ℝ}
    (hδr : δ < r_c) (hvan : ∀ z, r_c ≤ ‖z‖ → h z = 0)
    (hM : ∀ z, r_c - δ ≤ ‖z‖ → norm₂ h z ≤ M₂) {z : E}
    (hz : r_c - δ ≤ ‖z‖) (hz' : ‖z‖ ≤ r_c) :
    ‖h z‖ ≤ M₂ / 2 * δ ^ 2 ∧ norm₁ h z ≤ M₂ * δ := by
  have hz0 : 0 < ‖z‖ := by linarith
  have hr : 0 < r_c := by linarith
  have hM0 : 0 ≤ M₂ := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ h) z)) (hM z hz)
  set c := r_c / ‖z‖ with hc
  have hc1 : 1 ≤ c := (one_le_div hz0).2 hz'
  set x := c • z with hx
  have hxn : ‖x‖ = r_c := by
    rw [hx, norm_smul, Real.norm_of_nonneg (by linarith), hc, div_mul_cancel₀ _ hz0.ne']
  set v := z - x with hv
  have hvn : ‖v‖ ≤ δ := by
    have h1 : v = -((c - 1) • z) := by rw [hv, hx, sub_smul, one_smul]; abel
    rw [h1, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith), sub_mul, one_mul, hc,
      div_mul_cancel₀ _ hz0.ne']
    linarith
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ h) (x + s • v)‖ ≤ M₂ := by
    intro s hs
    apply hM
    have h1 : x + s • v = (c - s * (c - 1)) • z := by
      rw [hv, hx]; module
    have h2 : 1 ≤ c - s * (c - 1) := by nlinarith [hs.1, hs.2]
    rw [h1, norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith
  obtain ⟨h1, h2⟩ := taylor_segment_bounds hh hseg
  have hxv : x + v = z := by rw [hv]; abel
  rw [hxv, fderiv_eq_zero_of_vanishing hh hr hvan hxn.ge] at h1 h2
  rw [hvan x hxn.ge] at h2
  simp only [sub_zero, zero_apply] at h1 h2
  have hv0 := norm_nonneg v
  exact ⟨h2.trans (by gcongr), h1.trans (by gcongr)⟩

end Taylor

/-- **One-sided Landau interpolation in the collar.** If moreover `‖h‖ ≤ H` for
`‖z‖ ≥ r_c - δ`, then `‖Dh z‖² ≤ 4 M₂ H`: for each direction `e`, one of `± e` does not decrease the
norm, so that a half-line from `z` stays in the region where `h` and `D²h` are controlled. -/
theorem collar_landau_interpolation {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h : E → F} (hh : ContDiff ℝ 2 h) {ρ M₂ H : ℝ}
    (hM₂ : 0 < M₂) (hM : ∀ z, ρ ≤ ‖z‖ → norm₂ h z ≤ M₂)
    (hH : ∀ z, ρ ≤ ‖z‖ → ‖h z‖ ≤ H) {z : E} (hz : ρ ≤ ‖z‖) :
    norm₁ h z ≤ 2 * √(M₂ * H) := by
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH z hz)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  wlog he : 0 ≤ inner ℝ z e generalizing e
  · have := this (-e) (by rw [inner_neg_right]; linarith)
    simpa using this
  have hout : ∀ s : ℝ, 0 ≤ s → ‖z‖ ≤ ‖z + s • e‖ := by
    intro s hs
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_add_sq_real, inner_smul_right]
    nlinarith [mul_nonneg hs he, sq_nonneg ‖s • e‖]
  set D := ‖fderiv ℝ h z e‖ with hD
  have key : ∀ s : ℝ, 0 ≤ s → s * D ≤ 2 * H + M₂ / 2 * (s ^ 2 * ‖e‖ ^ 2) := by
    intro s hs
    have h1 := (taylor_segment_bounds hh (x := z) (v := s • e) (M₂ := M₂) fun t ht => hM _ (by
      rw [smul_smul]; exact hz.trans (hout _ (mul_nonneg ht.1 hs)))).2
    have h2 : ‖fderiv ℝ h z (s • e)‖ = s * D := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg hs]
    have h3 := hH _ (hz.trans (hout s hs))
    have h4 := hH z hz
    have h5 : ‖fderiv ℝ h z (s • e)‖ ≤ ‖h (z + s • e)‖ + ‖h z‖
        + ‖h (z + s • e) - h z - fderiv ℝ h z (s • e)‖ := by
      calc _ = ‖h (z + s • e) - h z - (h (z + s • e) - h z - fderiv ℝ h z (s • e))‖ := by
            congr 1; abel
        _ ≤ ‖h (z + s • e) - h z‖ + _ := norm_sub_le _ _
        _ ≤ _ := by gcongr; exact norm_sub_le _ _
    rw [norm_smul, Real.norm_of_nonneg hs, mul_pow] at h1
    linarith
  by_cases he0 : e = 0
  · simp [hD, he0]
  have hen : 0 < ‖e‖ := norm_pos_iff.2 he0
  have hD0 : 0 ≤ D := norm_nonneg _
  have h1 := key (D / (M₂ * ‖e‖ ^ 2)) (by positivity)
  have h2 : D ^ 2 ≤ 4 * (M₂ * H) * ‖e‖ ^ 2 := by
    have h3 : D / (M₂ * ‖e‖ ^ 2) * D = D ^ 2 / (M₂ * ‖e‖ ^ 2) := by ring
    have h4 : M₂ / 2 * ((D / (M₂ * ‖e‖ ^ 2)) ^ 2 * ‖e‖ ^ 2) = D ^ 2 / (M₂ * ‖e‖ ^ 2) / 2 := by
      field_simp
    rw [h3, h4] at h1
    have h5 : D ^ 2 / (M₂ * ‖e‖ ^ 2) ≤ 4 * H := by linarith
    rw [div_le_iff₀ (by positivity)] at h5
    linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  linarith

/-! ## Metric bounds and geodesics in the collar -/

/-- Bounds for a non-radial metric `g` with derivative `Dg` (`Dg x a b d = ∂_d (g_x(a, b))`) on the
closed ball of radius `r_c`. Symmetry and differentiability are asked on the ball, the ellipticity
constants `c₀, C` and the bound `M` for `Dg` only on the shell `r₀ ≤ ‖x‖ ≤ r_c`. -/
structure CollarMetricBounds (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (r₀ r_c c₀ C M : ℝ) : Prop where
  symm : ∀ x ∈ Metric.closedBall (0 : E3) r_c, ∀ u w : E3, g x u w = g x w u
  cont : ContinuousOn g (Metric.closedBall 0 r_c)
  deriv : ∀ x ∈ Metric.closedBall (0 : E3) r_c, ∀ a b : E3,
    HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (Metric.closedBall 0 r_c) x
  lower : ∀ x ∈ outerShell3D r₀ r_c, ∀ w : E3, c₀ * ‖w‖ ^ 2 ≤ g x w w
  upper : ∀ x ∈ outerShell3D r₀ r_c, ∀ w : E3, g x w w ≤ C * ‖w‖ ^ 2
  deriv_bd : ∀ x ∈ outerShell3D r₀ r_c, ∀ u v w : E3, |Dg x u v w| ≤ M * ‖u‖ * ‖v‖ * ‖w‖

/-- `Dg` is `K`-Lipschitz in the base point on the closed ball (a `C^{1,1}` bound on `g`). -/
def DerivLipschitz (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r_c K : ℝ) : Prop :=
  ∀ x ∈ Metric.closedBall (0 : E3) r_c, ∀ y ∈ Metric.closedBall (0 : E3) r_c, ∀ a b d : E3,
    |Dg y a b d - Dg x a b d| ≤ K * ‖y - x‖ * ‖a‖ * ‖b‖ * ‖d‖

/-- A unit-speed `g`-geodesic on `[-τ, τ]` staying in the shell `r₀ ≤ ‖x‖ ≤ r_c`. -/
structure IsUnitShellGeodesic3D (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (γ γ' γ'' : ℝ → E3) (r₀ r_c τ : ℝ) : Prop where
  hτ : 0 < τ
  in_shell : ∀ t ∈ Icc (-τ) τ, γ t ∈ outerShell3D r₀ r_c
  hasDeriv_γ : ∀ t ∈ Icc (-τ) τ, HasDerivWithinAt γ (γ' t) (Icc (-τ) τ) t
  hasDeriv_γ' : ∀ t ∈ Icc (-τ) τ, HasDerivWithinAt γ' (γ'' t) (Icc (-τ) τ) t
  ode : ∀ t ∈ Icc (-τ) τ, ∀ w : E3,
    g (γ t) (γ'' t) w + koszulForm Dg (γ t) (γ' t) w = 0
  unit : ∀ t ∈ Icc (-τ) τ, g (γ t) (γ' t) (γ' t) = 1

lemma shell_subset_ball {r₀ r_c : ℝ} {x : E3} (hx : x ∈ outerShell3D r₀ r_c) :
    x ∈ Metric.closedBall (0 : E3) r_c := by
  simpa [Metric.mem_closedBall, dist_zero_right] using hx.2

section MetricLemmas

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ r_c c₀ C M K : ℝ}

lemma uniqueDiff_ball (hr : 0 < r_c) {x : E3} (hx : x ∈ Metric.closedBall (0 : E3) r_c) :
    UniqueDiffWithinAt ℝ (Metric.closedBall (0 : E3) r_c) x :=
  uniqueDiffOn_convex (convex_closedBall _ _)
    ⟨0, by rw [interior_closedBall _ hr.ne']; exact Metric.mem_ball_self hr⟩ x hx

lemma CollarMetricBounds.deriv_add_left (hg : CollarMetricBounds g Dg r₀ r_c c₀ C M)
    (hr : 0 < r_c) {x : E3} (hx : x ∈ Metric.closedBall (0 : E3) r_c) (a a' b : E3) :
    Dg x (a + a') b = Dg x a b + Dg x a' b := by
  refine (uniqueDiff_ball hr hx).eq (hg.deriv x hx _ _) ?_
  simpa using (hg.deriv x hx a b).fun_add (hg.deriv x hx a' b)

lemma CollarMetricBounds.deriv_add_right (hg : CollarMetricBounds g Dg r₀ r_c c₀ C M)
    (hr : 0 < r_c) {x : E3} (hx : x ∈ Metric.closedBall (0 : E3) r_c) (a b b' : E3) :
    Dg x a (b + b') = Dg x a b + Dg x a b' := by
  refine (uniqueDiff_ball hr hx).eq (hg.deriv x hx _ _) ?_
  simpa using (hg.deriv x hx a b).fun_add (hg.deriv x hx a b')

/-- Second-order Taylor bound for the metric coefficients. -/
lemma metric_taylor (hg : CollarMetricBounds g Dg r₀ r_c c₀ C M) (hK : DerivLipschitz Dg r_c K)
    (hK0 : 0 ≤ K) {x y : E3} (hx : x ∈ Metric.closedBall (0 : E3) r_c)
    (hy : y ∈ Metric.closedBall (0 : E3) r_c) (a b : E3) :
    |g y a b - g x a b - Dg x a b (y - x)| ≤ K * ‖y - x‖ ^ 2 * ‖a‖ * ‖b‖ := by
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const (y - x)).const_add x
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, x + s • (y - x) ∈ Metric.closedBall (0 : E3) r_c :=
    fun s hs => (convex_closedBall (0 : E3) r_c).add_smul_sub_mem hx hy hs
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun s : ℝ => g (x + s • (y - x)) a b - s * Dg x a b (y - x))
      (Dg (x + s • (y - x)) a b (y - x) - Dg x a b (y - x)) (Icc 0 1) s := by
    intro s hs
    have h1 := (hg.deriv _ (hmem s hs) a b).comp_hasDerivWithinAt s (hline s).hasDerivWithinAt hmem
    simpa using h1.fun_sub ((hasDerivWithinAt_id s _).mul_const (Dg x a b (y - x)))
  have h1 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := K * ‖y - x‖ ^ 2 * ‖a‖ * ‖b‖) hd (fun s hs => by
      refine (hK x hx _ (hmem s hs) a b (y - x)).trans ?_
      have h2 : ‖x + s • (y - x) - x‖ ≤ ‖y - x‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hs.2
      calc _ ≤ K * ‖y - x‖ * ‖a‖ * ‖b‖ * ‖y - x‖ := by gcongr
        _ = _ := by ring) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simp only [one_smul, add_sub_cancel, one_mul, zero_smul, add_zero, zero_mul, sub_zero,
    Real.norm_eq_abs, abs_one, mul_one] at h1
  rwa [show g y a b - g x a b - Dg x a b (y - x) = g y a b - Dg x a b (y - x) - g x a b by ring]

/-- Lipschitz bound for the metric coefficients from a shell point. -/
lemma metric_lipschitz (hg : CollarMetricBounds g Dg r₀ r_c c₀ C M) (hK : DerivLipschitz Dg r_c K)
    (hK0 : 0 ≤ K) {x y : E3} (hx : x ∈ outerShell3D r₀ r_c)
    (hy : y ∈ Metric.closedBall (0 : E3) r_c) (a b : E3) :
    |g y a b - g x a b| ≤ (M + 2 * r_c * K) * ‖y - x‖ * ‖a‖ * ‖b‖ := by
  have h1 := metric_taylor hg hK hK0 (shell_subset_ball hx) hy a b
  have h2 := hg.deriv_bd x hx a b (y - x)
  have h3 : ‖y - x‖ ≤ 2 * r_c := by
    have h4 := norm_sub_le y x
    have h5 : ‖y‖ ≤ r_c := by simpa using hy
    linarith [hx.2]
  have h6 : |g y a b - g x a b| ≤ |g y a b - g x a b - Dg x a b (y - x)| + |Dg x a b (y - x)| := by
    simpa using abs_add_le (g y a b - g x a b - Dg x a b (y - x)) (Dg x a b (y - x))
  have h7 : K * ‖y - x‖ ^ 2 * ‖a‖ * ‖b‖ ≤ K * (2 * r_c * ‖y - x‖) * ‖a‖ * ‖b‖ := by
    rw [sq]; gcongr
  calc _ ≤ _ := h6
    _ ≤ K * (2 * r_c * ‖y - x‖) * ‖a‖ * ‖b‖ + M * ‖a‖ * ‖b‖ * ‖y - x‖ :=
        add_le_add (h1.trans h7) h2
    _ = _ := by ring

lemma koszul_bound {x : E3} (h : ∀ u v w : E3, |Dg x u v w| ≤ M * ‖u‖ * ‖v‖ * ‖w‖) (v u : E3) :
    |koszulForm Dg x v u| ≤ 3 / 2 * M * ‖v‖ ^ 2 * ‖u‖ := by
  have h1 := abs_le.1 (h v u v)
  have h2 := abs_le.1 (h v v u)
  unfold koszulForm
  rw [abs_le]
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

lemma IsUnitShellGeodesic3D.speed_le {γ γ' γ'' : ℝ → E3} {τ : ℝ}
    (hg : CollarMetricBounds g Dg r₀ r_c c₀ C M) (hc₀ : 0 < c₀)
    (hγ : IsUnitShellGeodesic3D g Dg γ γ' γ'' r₀ r_c τ) {t : ℝ} (ht : t ∈ Icc (-τ) τ) :
    ‖γ' t‖ ≤ 1 / √c₀ := by
  have h1 := hg.lower _ (hγ.in_shell t ht) (γ' t)
  rw [hγ.unit t ht] at h1
  rw [le_div_iff₀ (Real.sqrt_pos.2 hc₀)]
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [mul_pow, Real.sq_sqrt hc₀.le]; linarith

lemma IsUnitShellGeodesic3D.accel_le {γ γ' γ'' : ℝ → E3} {τ : ℝ}
    (hg : CollarMetricBounds g Dg r₀ r_c c₀ C M) (hc₀ : 0 < c₀) (hM : 0 ≤ M)
    (hγ : IsUnitShellGeodesic3D g Dg γ γ' γ'' r₀ r_c τ) {t : ℝ} (ht : t ∈ Icc (-τ) τ) :
    ‖γ'' t‖ ≤ 3 / (2 * c₀ ^ 2) * M := by
  have h1 := hg.lower _ (hγ.in_shell t ht) (γ'' t)
  have h2 := hγ.ode t ht (γ'' t)
  have h3 := koszul_bound (hg.deriv_bd _ (hγ.in_shell t ht)) (γ' t) (γ'' t)
  have h4 := hγ.speed_le hg hc₀ ht
  have h5 : ‖γ' t‖ ^ 2 ≤ 1 / c₀ := by
    have := pow_le_pow_left₀ (norm_nonneg _) h4 2
    rwa [div_pow, one_pow, Real.sq_sqrt hc₀.le] at this
  have h6 : c₀ * ‖γ'' t‖ ^ 2 ≤ 3 / 2 * M * (1 / c₀) * ‖γ'' t‖ := by
    have h7 := (abs_le.1 h3).1
    calc _ ≤ 3 / 2 * M * ‖γ' t‖ ^ 2 * ‖γ'' t‖ := by linarith
      _ ≤ _ := by gcongr
  have h8 : 3 / (2 * c₀ ^ 2) * M = 3 / 2 * M * (1 / c₀) / c₀ := by field_simp
  rw [h8, le_div_iff₀ hc₀]
  rcases (norm_nonneg (γ'' t)).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; positivity
  · nlinarith

end MetricLemmas

/-! ## The energy is stationary to second order -/

/-- Pointwise second-order expansion of the energy density. -/
lemma energy_density_expansion {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ r_c c₀ C M K V W : ℝ} (hg : CollarMetricBounds g Dg r₀ r_c c₀ C M)
    (hK : DerivLipschitz Dg r_c K) (hK0 : 0 ≤ K) (hM0 : 0 ≤ M) (hC0 : 0 ≤ C) (hc₀ : 0 < c₀)
    {x₁ x₂ v₁ v₂ : E3} (hx₁ : x₁ ∈ outerShell3D r₀ r_c) (hx₂ : x₂ ∈ outerShell3D r₀ r_c)
    (hv : ‖v₂‖ ≤ V) (hw : ‖x₁ - x₂‖ ≤ W) (hw' : ‖v₁ - v₂‖ ≤ W) :
    |g x₁ v₁ v₁ - g x₂ v₂ v₂ - (Dg x₂ v₂ v₂ (x₁ - x₂) + 2 * g x₂ v₂ (v₁ - v₂))|
      ≤ (K * V ^ 2 + 2 * (M + 2 * r_c * K) * V + C) * W ^ 2 := by
  set u := v₁ - v₂ with hu
  have hV0 : 0 ≤ V := (norm_nonneg _).trans hv
  have hW0 : 0 ≤ W := (norm_nonneg _).trans hw
  have hr : 0 ≤ r_c := (norm_nonneg _).trans hx₂.2
  have hv₁ : v₁ = v₂ + u := by rw [hu]; abel
  have h1 := metric_taylor hg hK hK0 (shell_subset_ball hx₂) (shell_subset_ball hx₁) v₂ v₂
  have h2 := metric_lipschitz hg hK hK0 hx₂ (shell_subset_ball hx₁) v₂ u
  have h3 := hg.upper x₁ hx₁ u
  have h4 := hg.lower x₁ hx₁ u
  have h5 := hg.symm x₁ (shell_subset_ball hx₁) u v₂
  have h1' : |g x₁ v₂ v₂ - g x₂ v₂ v₂ - Dg x₂ v₂ v₂ (x₁ - x₂)| ≤ K * V ^ 2 * W ^ 2 :=
    h1.trans (by
      calc _ ≤ K * W ^ 2 * V * V := by gcongr
        _ = _ := by ring)
  have h2' : |g x₁ v₂ u - g x₂ v₂ u| ≤ (M + 2 * r_c * K) * V * W ^ 2 :=
    h2.trans (by
      calc _ ≤ (M + 2 * r_c * K) * W * V * W := by gcongr
        _ = _ := by ring)
  have h3' : |g x₁ u u| ≤ C * W ^ 2 := by
    have h6 : C * ‖u‖ ^ 2 ≤ C * W ^ 2 := by gcongr
    have h8 : 0 ≤ c₀ * ‖u‖ ^ 2 := by positivity
    rw [abs_le]; constructor <;> linarith
  have h7 : g x₁ v₁ v₁ = g x₁ v₂ v₂ + 2 * g x₁ v₂ u + g x₁ u u := by
    rw [hv₁]; simp only [map_add, _root_.add_apply]; rw [h5]; ring
  rw [h7, show g x₁ v₂ v₂ + 2 * g x₁ v₂ u + g x₁ u u - g x₂ v₂ v₂
      - (Dg x₂ v₂ v₂ (x₁ - x₂) + 2 * g x₂ v₂ u)
      = (g x₁ v₂ v₂ - g x₂ v₂ v₂ - Dg x₂ v₂ v₂ (x₁ - x₂)) + 2 * (g x₁ v₂ u - g x₂ v₂ u)
        + g x₁ u u by ring]
  rw [abs_le] at h1' h2' h3' ⊢
  constructor <;> nlinarith [h1'.1, h1'.2, h2'.1, h2'.2, h3'.1, h3'.2]

/-- **Second-order energy comparison.** If `γ₂` is a `g`-geodesic and `γ₁` is any `C¹` curve in the
shell with the same endpoints and `‖γ₁ - γ₂‖_{C¹} ≤ W`, the `g`-energies differ by at most
`2 τ C_Q W²`: the first variation vanishes. -/
theorem energy_sub_le_quadratic {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ r_c c₀ C M K V W τ : ℝ} (hg : CollarMetricBounds g Dg r₀ r_c c₀ C M)
    (hK : DerivLipschitz Dg r_c K) (hK0 : 0 ≤ K) (hM0 : 0 ≤ M) (hC0 : 0 ≤ C) (hc₀ : 0 < c₀)
    {γ₁ γ₁' γ₂ γ₂' γ₂'' : ℝ → E3}
    (hγ₂ : IsUnitShellGeodesic3D g Dg γ₂ γ₂' γ₂'' r₀ r_c τ)
    (h₁s : ∀ t ∈ Icc (-τ) τ, γ₁ t ∈ outerShell3D r₀ r_c)
    (h₁d : ∀ t ∈ Icc (-τ) τ, HasDerivWithinAt γ₁ (γ₁' t) (Icc (-τ) τ) t)
    (h₁c : ContinuousOn γ₁' (Icc (-τ) τ))
    (hl : γ₁ (-τ) = γ₂ (-τ)) (hrr : γ₁ τ = γ₂ τ)
    (hV : ∀ t ∈ Icc (-τ) τ, ‖γ₂' t‖ ≤ V)
    (hW : ∀ t ∈ Icc (-τ) τ, ‖γ₁ t - γ₂ t‖ ≤ W ∧ ‖γ₁' t - γ₂' t‖ ≤ W) :
    |∫ t in (-τ)..τ, (g (γ₁ t) (γ₁' t) (γ₁' t) - g (γ₂ t) (γ₂' t) (γ₂' t))|
      ≤ 2 * τ * ((K * V ^ 2 + 2 * (M + 2 * r_c * K) * V + C) * W ^ 2) := by
  have hττ : -τ ≤ τ := by linarith [hγ₂.hτ]
  set e : ℝ → ℝ := fun t => g (γ₁ t) (γ₁' t) (γ₁' t) - g (γ₂ t) (γ₂' t) (γ₂' t) with he
  have hcomp : ∀ {γ γ' : ℝ → E3}, (∀ t ∈ Icc (-τ) τ, γ t ∈ outerShell3D r₀ r_c) →
      ContinuousOn γ (Icc (-τ) τ) → ContinuousOn γ' (Icc (-τ) τ) →
      ContinuousOn (fun t => g (γ t) (γ' t) (γ' t)) (Icc (-τ) τ) := fun hs hc hc' =>
    ((hg.cont.comp hc fun t ht => shell_subset_ball (hs t ht)).clm_apply hc').clm_apply hc'
  have hec : ContinuousOn e (Icc (-τ) τ) :=
    (hcomp h₁s (fun t ht => (h₁d t ht).continuousWithinAt) h₁c).sub
      (hcomp hγ₂.in_shell (fun t ht => (hγ₂.hasDeriv_γ t ht).continuousWithinAt)
        fun t ht => (hγ₂.hasDeriv_γ' t ht).continuousWithinAt)
  set ee : ℝ → ℝ := IccExtend hττ ((Icc (-τ) τ).domRestrict e) with hee
  have heec : Continuous ee := hec.domRestrict.Icc_extend'
  have heq : ∀ t ∈ Icc (-τ) τ, ee t = e t := fun t ht => by
    rw [hee, IccExtend_of_mem _ _ ht]; rfl
  set F : ℝ → ℝ := fun t => g (γ₂ t) (γ₂' t) (γ₁ t - γ₂ t) with hF
  have hFd : ∀ t ∈ Icc (-τ) τ, HasDerivWithinAt F
      (1 / 2 * Dg (γ₂ t) (γ₂' t) (γ₂' t) (γ₁ t - γ₂ t)
        + g (γ₂ t) (γ₂' t) (γ₁' t - γ₂' t)) (Icc (-τ) τ) t := by
    intro t ht
    have h1 := hasDerivWithinAt_metric_eval_set (w := fun t => γ₁ t - γ₂ t)
      (w' := fun t => γ₁' t - γ₂' t) ht hg.cont hg.deriv
      (fun s hs => (hγ₂.in_shell s hs).2) (hγ₂.hasDeriv_γ t ht) (hγ₂.hasDeriv_γ' t ht)
      ((h₁d t ht).fun_sub (hγ₂.hasDeriv_γ t ht))
    have h2 := hγ₂.ode t ht (γ₁ t - γ₂ t)
    unfold koszulForm at h2
    refine h1.congr_deriv ?_
    linarith
  have hG : ∀ t ∈ Icc (-τ) τ, HasDerivWithinAt (fun t => (∫ s in (-τ)..t, ee s) - 2 * F t)
      (ee t - 2 * (1 / 2 * Dg (γ₂ t) (γ₂' t) (γ₂' t) (γ₁ t - γ₂ t)
        + g (γ₂ t) (γ₂' t) (γ₁' t - γ₂' t))) (Icc (-τ) τ) t := fun t ht =>
    ((heec.integral_hasStrictDerivAt (-τ) t).hasDerivAt.hasDerivWithinAt).sub
      ((hFd t ht).const_mul 2)
  have key := (convex_Icc (-τ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := (K * V ^ 2 + 2 * (M + 2 * r_c * K) * V + C) * W ^ 2) hG (fun t ht => by
      rw [heq t ht, Real.norm_eq_abs]
      have h1 := energy_density_expansion hg hK hK0 hM0 hC0 hc₀ (h₁s t ht) (hγ₂.in_shell t ht)
        (hV t ht) (hW t ht).1 (hW t ht).2
      convert h1 using 2
      ring) (left_mem_Icc.2 hττ) (right_mem_Icc.2 hττ)
  have hF1 : F τ = 0 := by simp [hF, hrr]
  have hF2 : F (-τ) = 0 := by simp [hF, hl]
  simp only [hF1, hF2, mul_zero, sub_zero, intervalIntegral.integral_same] at key
  have hint : ∫ t in (-τ)..τ, e t = ∫ t in (-τ)..τ, ee t :=
    intervalIntegral.integral_congr fun t ht => (heq t (by rwa [uIcc_of_le hττ] at ht)).symm
  rw [hint, ← Real.norm_eq_abs]
  refine key.trans (le_of_eq ?_)
  rw [Real.norm_of_nonneg (by linarith [hγ₂.hτ])]
  ring

/-! ## The two-point boundary value problem on a short interval -/

/-- A `C²` curve vanishing at both ends of `[-τ, τ]` with `‖w''‖ ≤ a ‖w‖ + b ‖w'‖ + c` satisfies
`‖w‖_{C¹} ≤ 4 τ c` once `τ` is small in terms of `a` and `b`. -/
theorem two_point_bvp_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w w' w'' : ℝ → E} {τ a b c : ℝ} (hτ : 0 < τ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : ∀ t ∈ Icc (-τ) τ, HasDerivWithinAt w (w' t) (Icc (-τ) τ) t)
    (hd' : ∀ t ∈ Icc (-τ) τ, HasDerivWithinAt w' (w'' t) (Icc (-τ) τ) t)
    (hl : w (-τ) = 0) (hr : w τ = 0)
    (hw'' : ∀ t ∈ Icc (-τ) τ, ‖w'' t‖ ≤ a * ‖w t‖ + b * ‖w' t‖ + c)
    (hs : 2 * τ ≤ 1) (hs' : 2 * τ * (a + b) ≤ 1 / 2) :
    ∀ t ∈ Icc (-τ) τ, ‖w t‖ ≤ 4 * τ * c ∧ ‖w' t‖ ≤ 4 * τ * c := by
  have hττ : -τ ≤ τ := by linarith
  have hmemL : -τ ∈ Icc (-τ) τ := left_mem_Icc.2 hττ
  have hmemR : τ ∈ Icc (-τ) τ := right_mem_Icc.2 hττ
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨_, hmemL⟩
    (ContinuousOn.norm fun t ht => (hd' t ht).continuousWithinAt)
  set W := ‖w' t₀‖ with hW
  have hW0 : 0 ≤ W := norm_nonneg _
  have hw'W : ∀ t ∈ Icc (-τ) τ, ‖w' t‖ ≤ W := fun t ht => hmax ht
  have hdist : ∀ s ∈ Icc (-τ) τ, ∀ t ∈ Icc (-τ) τ, ‖s - t‖ ≤ 2 * τ := fun s hs t ht => by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hwW : ∀ t ∈ Icc (-τ) τ, ‖w t‖ ≤ W := fun t ht => by
    have h1 := (convex_Icc (-τ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le hd hw'W hmemL ht
    rw [hl, sub_zero] at h1
    exact h1.trans (by nlinarith [hdist t ht _ hmemL])
  set S := (a + b) * W + c with hS
  have hSb : ∀ t ∈ Icc (-τ) τ, ‖w'' t‖ ≤ S := fun t ht => (hw'' t ht).trans (by
    have h1 := mul_le_mul_of_nonneg_left (hwW t ht) ha
    have h2 := mul_le_mul_of_nonneg_left (hw'W t ht) hb
    rw [hS]; linarith)
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hSb _ hmemL)
  have h1 : W ≤ 2 * τ * S := by
    have h2 := (convex_Icc (-τ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => w s - s • w' t₀) (f' := fun s => w' s - w' t₀) (C := S * (2 * τ))
      (fun s hs => by simpa using (hd s hs).fun_sub ((hasDerivWithinAt_id s _).smul_const (w' t₀)))
      (fun s hs => by
        have h3 := (convex_Icc (-τ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le hd' hSb ht₀ hs
        exact h3.trans (mul_le_mul_of_nonneg_left (hdist s hs t₀ ht₀) hS0)) hmemL hmemR
    have h3 : (w τ - τ • w' t₀) - (w (-τ) - (-τ) • w' t₀) = -((2 * τ) • w' t₀) := by
      rw [hl, hr]; module
    simp only [h3] at h2
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith),
      ← hW] at h2
    have h4 : 0 < 2 * τ := by linarith
    refine le_of_mul_le_mul_left ?_ h4
    calc _ ≤ _ := h2
      _ = _ := by ring
  have h2 : W ≤ 4 * τ * c := by
    have h3 : 2 * τ * S = 2 * τ * (a + b) * W + 2 * τ * c := by rw [hS]; ring
    have h4 := mul_le_mul_of_nonneg_right hs' hW0
    linarith
  exact fun t ht => ⟨(hwW t ht).trans h2, (hw'W t ht).trans h2⟩

/-! ## Pseudolinearization of the geodesic energy -/

/-- The constant `C_Q` of the second-order energy comparison. -/
def quadConst (c₀ C M K r_c : ℝ) : ℝ :=
  K * (1 / √c₀) ^ 2 + 2 * (M + 2 * r_c * K) * (1 / √c₀) + C

/-- Lipschitz constant (in position and velocity) of the geodesic equation of `g₂`. -/
def lipConst (c₀ M₁ M K r_c : ℝ) : ℝ :=
  c₀⁻¹ * ((M + 2 * r_c * K) * (3 / (2 * c₀ ^ 2) * M₁) + 3 / 2 * K * (1 / √c₀) ^ 2)
    + c₀⁻¹ * (3 * M * (1 / √c₀))

/-- Size of the forcing produced by `g₂ - g₁` in the difference of the geodesic equations. -/
def srcConst (c₀ M₁ : ℝ) : ℝ := c₀⁻¹ * (3 / (2 * c₀ ^ 2) * M₁ + 3 / 2 * (1 / √c₀) ^ 2)

section Pseudolinearization

variable {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
  {r₀ r_c c₀ C M₁ M K τ H₀ H₁ : ℝ} {γ₁ γ₁' γ₁'' γ₂ γ₂' γ₂'' : ℝ → E3}

/-- The difference of the accelerations of a `g₁`-geodesic and a `g₂`-geodesic. -/
lemma accel_sub_le (hr : 0 < r_c) (hc₀ : 0 < c₀) (hM₁ : 0 ≤ M₁) (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ r_c c₀ C M₁) (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ r_c c₀ C M)
    (hK : DerivLipschitz Dg₂ r_c K) (hγ₁ : IsUnitShellGeodesic3D g₁ Dg₁ γ₁ γ₁' γ₁'' r₀ r_c τ)
    (hγ₂ : IsUnitShellGeodesic3D g₂ Dg₂ γ₂ γ₂' γ₂'' r₀ r_c τ) (hH₀ : 0 ≤ H₀) (hH₁ : 0 ≤ H₁)
    {t : ℝ} (ht : t ∈ Icc (-τ) τ)
    (hh₀ : ∀ u v : E3, |g₂ (γ₁ t) u v - g₁ (γ₁ t) u v| ≤ H₀ * ‖u‖ * ‖v‖)
    (hh₁ : ∀ a b d : E3, |Dg₂ (γ₁ t) a b d - Dg₁ (γ₁ t) a b d| ≤ H₁ * ‖a‖ * ‖b‖ * ‖d‖) :
    ‖γ₁'' t - γ₂'' t‖ ≤
      c₀⁻¹ * ((M + 2 * r_c * K) * (3 / (2 * c₀ ^ 2) * M₁) + 3 / 2 * K * (1 / √c₀) ^ 2)
          * ‖γ₁ t - γ₂ t‖
        + c₀⁻¹ * (3 * M * (1 / √c₀)) * ‖γ₁' t - γ₂' t‖ + srcConst c₀ M₁ * (H₀ + H₁) := by
  have hs₁ := hγ₁.in_shell t ht
  have hs₂ := hγ₂.in_shell t ht
  have hb₁ := shell_subset_ball hs₁
  have hb₂ := shell_subset_ball hs₂
  have hv₁ := hγ₁.speed_le hg₁ hc₀ ht
  have hv₂ := hγ₂.speed_le hg₂ hc₀ ht
  have ha₁ := hγ₁.accel_le hg₁ hc₀ hM₁ ht
  set V := 1 / √c₀ with hV
  set A := 3 / (2 * c₀ ^ 2) * M₁ with hA
  have hV0 : 0 ≤ V := by positivity
  have hA0 : 0 ≤ A := by positivity
  set L := M + 2 * r_c * K with hL
  have hL0 : 0 ≤ L := by positivity
  set x₁ := γ₁ t
  set x₂ := γ₂ t
  set v₁ := γ₁' t
  set v₂ := γ₂' t
  set u := γ₁'' t - γ₂'' t with hu
  have hode₁ := hγ₁.ode t ht u
  have hode₂ := hγ₂.ode t ht u
  -- the four error terms
  have e1 : |g₂ x₂ (γ₁'' t) u - g₂ x₁ (γ₁'' t) u| ≤ L * A * ‖x₁ - x₂‖ * ‖u‖ := by
    have h1 := metric_lipschitz hg₂ hK hK0 hs₂ hb₁ (γ₁'' t) u
    rw [abs_sub_comm]
    calc _ ≤ _ := h1
      _ ≤ L * ‖x₁ - x₂‖ * A * ‖u‖ := by gcongr
      _ = _ := by ring
  have e2 : |g₂ x₁ (γ₁'' t) u - g₁ x₁ (γ₁'' t) u| ≤ A * H₀ * ‖u‖ := by
    calc _ ≤ _ := hh₀ _ _
      _ ≤ H₀ * A * ‖u‖ := by gcongr
      _ = _ := by ring
  have hvv : ∀ X : ℝ, 0 ≤ X → X * ‖v₁‖ * ‖v₁‖ ≤ X * V ^ 2 := fun X hX => by
    rw [sq, mul_assoc]; gcongr
  have e3 : |koszulForm Dg₂ x₁ v₁ u - koszulForm Dg₁ x₁ v₁ u| ≤ 3 / 2 * V ^ 2 * H₁ * ‖u‖ := by
    have h1 := abs_le.1 (hh₁ v₁ u v₁)
    have h2 := abs_le.1 (hh₁ v₁ v₁ u)
    have h3 := mul_le_mul_of_nonneg_right (hvv H₁ hH₁) (norm_nonneg u)
    unfold koszulForm
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have e4 : |koszulForm Dg₂ x₁ v₁ u - koszulForm Dg₂ x₂ v₁ u|
      ≤ 3 / 2 * K * V ^ 2 * ‖x₁ - x₂‖ * ‖u‖ := by
    have h1 := abs_le.1 (hK x₂ hb₂ x₁ hb₁ v₁ u v₁)
    have h2 := abs_le.1 (hK x₂ hb₂ x₁ hb₁ v₁ v₁ u)
    have h3 := mul_le_mul_of_nonneg_right (hvv (K * ‖x₁ - x₂‖) (by positivity)) (norm_nonneg u)
    unfold koszulForm
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have e5 : |koszulForm Dg₂ x₂ v₁ u - koszulForm Dg₂ x₂ v₂ u|
      ≤ 3 * M * V * ‖v₁ - v₂‖ * ‖u‖ := by
    set p := v₁ - v₂ with hp
    have hv : v₁ = v₂ + p := by rw [hp]; abel
    have h1 := hg₂.deriv_bd x₂ hs₂ p u v₁
    have h2 := hg₂.deriv_bd x₂ hs₂ v₂ u p
    have h3 := hg₂.deriv_bd x₂ hs₂ p v₁ u
    have h4 := hg₂.deriv_bd x₂ hs₂ v₂ p u
    have hid : koszulForm Dg₂ x₂ v₁ u - koszulForm Dg₂ x₂ v₂ u
        = Dg₂ x₂ p u v₁ + Dg₂ x₂ v₂ u p - 1 / 2 * (Dg₂ x₂ p v₁ u + Dg₂ x₂ v₂ p u) := by
      have j1 : Dg₂ x₂ v₁ u v₁ = Dg₂ x₂ v₂ u v₁ + Dg₂ x₂ p u v₁ := by
        conv_lhs => rw [show Dg₂ x₂ v₁ u = Dg₂ x₂ (v₂ + p) u by rw [← hv]]
        rw [hg₂.deriv_add_left hr hb₂]; rfl
      have j2 : Dg₂ x₂ v₂ u v₁ = Dg₂ x₂ v₂ u v₂ + Dg₂ x₂ v₂ u p := by
        conv_lhs => rw [hv]
        rw [map_add]
      have j3 : Dg₂ x₂ v₁ v₁ u = Dg₂ x₂ v₂ v₁ u + Dg₂ x₂ p v₁ u := by
        conv_lhs => rw [show Dg₂ x₂ v₁ v₁ = Dg₂ x₂ (v₂ + p) v₁ by rw [← hv]]
        rw [hg₂.deriv_add_left hr hb₂]; rfl
      have j4 : Dg₂ x₂ v₂ v₁ u = Dg₂ x₂ v₂ v₂ u + Dg₂ x₂ v₂ p u := by
        conv_lhs => rw [hv]
        rw [hg₂.deriv_add_right hr hb₂]; rfl
      unfold koszulForm
      rw [j1, j2, j3, j4]; ring
    have k1 : M * ‖p‖ * ‖u‖ * ‖v₁‖ ≤ M * V * ‖p‖ * ‖u‖ := by
      calc _ ≤ M * ‖p‖ * ‖u‖ * V := by gcongr
        _ = _ := by ring
    have k2 : M * ‖v₂‖ * ‖u‖ * ‖p‖ ≤ M * V * ‖p‖ * ‖u‖ := by
      calc _ ≤ M * V * ‖u‖ * ‖p‖ := by gcongr
        _ = _ := by ring
    have k3 : M * ‖p‖ * ‖v₁‖ * ‖u‖ ≤ M * V * ‖p‖ * ‖u‖ := by linarith
    have k4 : M * ‖v₂‖ * ‖p‖ * ‖u‖ ≤ M * V * ‖p‖ * ‖u‖ := by linarith
    rw [hid]
    rw [abs_le] at h1 h2 h3 h4 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  have hid : g₂ x₂ u u = (g₂ x₂ (γ₁'' t) u - g₂ x₁ (γ₁'' t) u)
      + (g₂ x₁ (γ₁'' t) u - g₁ x₁ (γ₁'' t) u)
      + (koszulForm Dg₂ x₁ v₁ u - koszulForm Dg₁ x₁ v₁ u)
      - (koszulForm Dg₂ x₁ v₁ u - koszulForm Dg₂ x₂ v₁ u)
      - (koszulForm Dg₂ x₂ v₁ u - koszulForm Dg₂ x₂ v₂ u) := by
    have h1 : g₂ x₂ u u = g₂ x₂ (γ₁'' t) u - g₂ x₂ (γ₂'' t) u := by
      conv_lhs => rw [show g₂ x₂ u = g₂ x₂ (γ₁'' t) - g₂ x₂ (γ₂'' t) by rw [hu, map_sub]]
      rfl
    rw [h1]; linarith
  have hlow := hg₂.lower x₂ hs₂ u
  set R := (L * A + 3 / 2 * K * V ^ 2) * ‖x₁ - x₂‖ + 3 * M * V * ‖v₁ - v₂‖
    + (A * H₀ + 3 / 2 * V ^ 2 * H₁) with hR
  have hR0 : 0 ≤ R := by positivity
  have h1 : c₀ * ‖u‖ ^ 2 ≤ R * ‖u‖ := by
    rw [hid] at hlow
    have f1 := (abs_le.1 e1).2
    have f2 := (abs_le.1 e2).2
    have f3 := (abs_le.1 e3).2
    have f4 := (abs_le.1 e4).1
    have f5 := (abs_le.1 e5).1
    rw [hR]; linarith
  have h2 : c₀ * ‖u‖ ≤ R := by
    rcases (norm_nonneg u).eq_or_lt with h0 | h0
    · rw [← h0]; simpa using hR0
    · nlinarith
  have h3 : ‖u‖ ≤ c₀⁻¹ * R := by rw [inv_mul_eq_div, le_div_iff₀ hc₀]; linarith
  refine h3.trans ?_
  have h4 : A * H₀ + 3 / 2 * V ^ 2 * H₁ ≤ (A + 3 / 2 * V ^ 2) * (H₀ + H₁) := by
    have h5 : 0 ≤ A * H₁ := by positivity
    have h6 : 0 ≤ 3 / 2 * V ^ 2 * H₀ := by positivity
    linarith
  have hi : 0 ≤ c₀⁻¹ := by positivity
  have h5 := mul_le_mul_of_nonneg_left h4 hi
  rw [srcConst, ← hA, ← hV, hR]
  linarith

/-- **Stability of the endpoint problem.** A `g₁`-geodesic and a `g₂`-geodesic on a short interval
`[-τ, τ]` with the same endpoints satisfy
`‖γ₁ - γ₂‖_{C¹} ≤ 4 τ · srcConst · (H₀ + H₁)`, where `H₀, H₁` bound `g₂ - g₁` and its first
derivative along `γ₁`. No relation between the initial velocities is assumed. -/
theorem geodesic_endpoint_stability_3D (hr : 0 < r_c) (hc₀ : 0 < c₀) (hM₁ : 0 ≤ M₁) (hM : 0 ≤ M)
    (hK0 : 0 ≤ K) (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ r_c c₀ C M₁)
    (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ r_c c₀ C M) (hK : DerivLipschitz Dg₂ r_c K)
    (hγ₁ : IsUnitShellGeodesic3D g₁ Dg₁ γ₁ γ₁' γ₁'' r₀ r_c τ)
    (hγ₂ : IsUnitShellGeodesic3D g₂ Dg₂ γ₂ γ₂' γ₂'' r₀ r_c τ)
    (hl : γ₁ (-τ) = γ₂ (-τ)) (hrr : γ₁ τ = γ₂ τ) (hH₀ : 0 ≤ H₀) (hH₁ : 0 ≤ H₁)
    (hh₀ : ∀ t ∈ Icc (-τ) τ, ∀ u v : E3, |g₂ (γ₁ t) u v - g₁ (γ₁ t) u v| ≤ H₀ * ‖u‖ * ‖v‖)
    (hh₁ : ∀ t ∈ Icc (-τ) τ, ∀ a b d : E3,
      |Dg₂ (γ₁ t) a b d - Dg₁ (γ₁ t) a b d| ≤ H₁ * ‖a‖ * ‖b‖ * ‖d‖)
    (hs : 2 * τ ≤ 1) (hs' : 2 * τ * lipConst c₀ M₁ M K r_c ≤ 1 / 2) :
    ∀ t ∈ Icc (-τ) τ, ‖γ₁ t - γ₂ t‖ ≤ 4 * τ * (srcConst c₀ M₁ * (H₀ + H₁)) ∧
      ‖γ₁' t - γ₂' t‖ ≤ 4 * τ * (srcConst c₀ M₁ * (H₀ + H₁)) :=
  two_point_bvp_bound (w := fun t => γ₁ t - γ₂ t) (w' := fun t => γ₁' t - γ₂' t)
    (w'' := fun t => γ₁'' t - γ₂'' t) hγ₁.hτ (by positivity) (by positivity)
    (fun t ht => (hγ₁.hasDeriv_γ t ht).fun_sub (hγ₂.hasDeriv_γ t ht))
    (fun t ht => (hγ₁.hasDeriv_γ' t ht).fun_sub (hγ₂.hasDeriv_γ' t ht))
    (by simp [hl]) (by simp [hrr])
    (fun t ht => accel_sub_le hr hc₀ hM₁ hM hK0 hg₁ hg₂ hK hγ₁ hγ₂ hH₀ hH₁ ht (hh₀ t ht) (hh₁ t ht))
    hs hs'

/-- **Pseudolinearization of the geodesic energy.** Let `γ₁` be a unit-speed `g₁`-geodesic and
`γ₂` a unit-speed `g₂`-geodesic on `[-τ, τ]` with the same endpoints, that is, with equal travel
times `2 τ`. Then the linearised data `∫ (g₂ - g₁)(γ₁)(γ₁', γ₁')` are quadratically small:

* `|∫ (g₂ - g₁)(γ₁', γ₁')| ≤ 2 τ C_Q W²` for every `W ≥ ‖γ₁ - γ₂‖_{C¹}`;
* for short intervals `‖γ₁ - γ₂‖_{C¹} ≤ C_G τ ‖g₂ - g₁‖_{C¹}`, so that
  `|∫ (g₂ - g₁)(γ₁', γ₁')| ≤ 2 C_Q C_G² τ³ ‖g₂ - g₁‖²_{C¹}`, with `C_G = 4 srcConst`. -/
theorem geodesic_energy_pseudolinearization_3D (hr : 0 < r_c) (hc₀ : 0 < c₀) (hC : 0 ≤ C)
    (hM₁ : 0 ≤ M₁) (hM : 0 ≤ M) (hK0 : 0 ≤ K) (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ r_c c₀ C M₁)
    (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ r_c c₀ C M) (hK : DerivLipschitz Dg₂ r_c K)
    (hγ₁ : IsUnitShellGeodesic3D g₁ Dg₁ γ₁ γ₁' γ₁'' r₀ r_c τ)
    (hγ₂ : IsUnitShellGeodesic3D g₂ Dg₂ γ₂ γ₂' γ₂'' r₀ r_c τ)
    (hl : γ₁ (-τ) = γ₂ (-τ)) (hrr : γ₁ τ = γ₂ τ) :
    (∀ W, (∀ t ∈ Icc (-τ) τ, ‖γ₁ t - γ₂ t‖ ≤ W ∧ ‖γ₁' t - γ₂' t‖ ≤ W) →
      |∫ t in (-τ)..τ, (g₂ (γ₁ t) (γ₁' t) (γ₁' t) - g₁ (γ₁ t) (γ₁' t) (γ₁' t))|
        ≤ 2 * τ * (quadConst c₀ C M K r_c * W ^ 2)) ∧
    (∀ H₀ H₁ : ℝ, 0 ≤ H₀ → 0 ≤ H₁ →
      (∀ t ∈ Icc (-τ) τ, ∀ u v : E3, |g₂ (γ₁ t) u v - g₁ (γ₁ t) u v| ≤ H₀ * ‖u‖ * ‖v‖) →
      (∀ t ∈ Icc (-τ) τ, ∀ a b d : E3,
        |Dg₂ (γ₁ t) a b d - Dg₁ (γ₁ t) a b d| ≤ H₁ * ‖a‖ * ‖b‖ * ‖d‖) →
      2 * τ ≤ 1 → 2 * τ * lipConst c₀ M₁ M K r_c ≤ 1 / 2 →
      |∫ t in (-τ)..τ, (g₂ (γ₁ t) (γ₁' t) (γ₁' t) - g₁ (γ₁ t) (γ₁' t) (γ₁' t))|
        ≤ 2 * quadConst c₀ C M K r_c * (4 * srcConst c₀ M₁) ^ 2 * τ ^ 3 * (H₀ + H₁) ^ 2) := by
  have hττ : -τ ≤ τ := by linarith [hγ₁.hτ]
  have hfirst : ∀ W, (∀ t ∈ Icc (-τ) τ, ‖γ₁ t - γ₂ t‖ ≤ W ∧ ‖γ₁' t - γ₂' t‖ ≤ W) →
      |∫ t in (-τ)..τ, (g₂ (γ₁ t) (γ₁' t) (γ₁' t) - g₁ (γ₁ t) (γ₁' t) (γ₁' t))|
        ≤ 2 * τ * (quadConst c₀ C M K r_c * W ^ 2) := by
    intro W hW
    have h1 := energy_sub_le_quadratic hg₂ hK hK0 hM hC hc₀ hγ₂ hγ₁.in_shell hγ₁.hasDeriv_γ
      (fun t ht => (hγ₁.hasDeriv_γ' t ht).continuousWithinAt) hl hrr
      (fun t ht => hγ₂.speed_le hg₂ hc₀ ht) hW
    rwa [intervalIntegral.integral_congr (g := fun t =>
      g₂ (γ₁ t) (γ₁' t) (γ₁' t) - g₁ (γ₁ t) (γ₁' t) (γ₁' t)) fun t ht => by
        rw [uIcc_of_le hττ] at ht
        simp only [hγ₂.unit t ht, hγ₁.unit t ht]] at h1
  refine ⟨hfirst, fun H₀ H₁ hH₀ hH₁ hh₀ hh₁ hs hs' => ?_⟩
  refine (hfirst _ (geodesic_endpoint_stability_3D hr hc₀ hM₁ hM hK0 hg₁ hg₂ hK hγ₁ hγ₂ hl hrr hH₀
    hH₁ hh₀ hh₁ hs hs')).trans (le_of_eq ?_)
  ring

end Pseudolinearization

/-! ## Rays of the collar -/

/-- A unit-speed `g`-geodesic on `[-τ, τ]` inside the collar `r_c - δ ≤ ‖x‖ ≤ r_c` with both
endpoints on the sphere of radius `r_c`. The point where it touches its innermost sphere need not be
`γ 0`: for a non-radial metric the two exit times from that point differ in general. -/
structure IsCollarRay3D (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (γ γ' γ'' : ℝ → E3) (r₀ r_c δ τ : ℝ) : Prop
    extends IsUnitShellGeodesic3D g Dg γ γ' γ'' r₀ r_c τ where
  in_collar : ∀ t ∈ Icc (-τ) τ, r_c - δ ≤ ‖γ t‖
  bdry_pos : ‖γ τ‖ = r_c
  bdry_neg : ‖γ (-τ)‖ = r_c

/-- Lower bound for the second derivative of `‖γ‖² / 2` along unit-speed geodesics. -/
def convexConst (c₀ C M₁ r_c : ℝ) : ℝ := (1 - 3 / (2 * c₀) * M₁ * r_c) / C

/-- `‖γ‖² / 2` is uniformly convex along unit-speed geodesics of the shell. -/
lemma IsUnitShellGeodesic3D.second_deriv_ge {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ r_c c₀ C M₁ τ : ℝ} {γ γ' γ'' : ℝ → E3} (hc₀ : 0 < c₀) (hC : 0 < C) (hM₁ : 0 ≤ M₁)
    (hconv : 3 / (2 * c₀) * M₁ * r_c < 1) (hg : CollarMetricBounds g Dg r₀ r_c c₀ C M₁)
    (hγ : IsUnitShellGeodesic3D g Dg γ γ' γ'' r₀ r_c τ) {t : ℝ} (ht : t ∈ Icc (-τ) τ) :
    convexConst c₀ C M₁ r_c ≤ ‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t) := by
  have h1 := hg.lower _ (hγ.in_shell t ht) (γ'' t)
  have h2 := hγ.ode t ht (γ'' t)
  have h3 := koszul_bound (hg.deriv_bd _ (hγ.in_shell t ht)) (γ' t) (γ'' t)
  have h4 : ‖γ'' t‖ ≤ 3 / (2 * c₀) * M₁ * ‖γ' t‖ ^ 2 := by
    have h5 : c₀ * ‖γ'' t‖ ^ 2 ≤ 3 / 2 * M₁ * ‖γ' t‖ ^ 2 * ‖γ'' t‖ := by
      linarith [(abs_le.1 h3).1]
    have h6 : 3 / (2 * c₀) * M₁ * ‖γ' t‖ ^ 2 = 3 / 2 * M₁ * ‖γ' t‖ ^ 2 / c₀ := by field_simp
    rw [h6, le_div_iff₀ hc₀]
    rcases (norm_nonneg (γ'' t)).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; positivity
    · nlinarith
  have h5 : 1 / C ≤ ‖γ' t‖ ^ 2 := by
    have h6 := hg.upper _ (hγ.in_shell t ht) (γ' t)
    rw [hγ.unit t ht] at h6
    rw [div_le_iff₀ hC]; linarith
  have h6 : ‖γ t‖ ≤ r_c := (hγ.in_shell t ht).2
  have h7 : -(r_c * (3 / (2 * c₀) * M₁ * ‖γ' t‖ ^ 2)) ≤ inner ℝ (γ t) (γ'' t) := by
    refine (neg_le_neg ?_).trans (neg_le_of_abs_le (abs_real_inner_le_norm (γ t) (γ'' t)))
    exact mul_le_mul h6 h4 (norm_nonneg _) ((norm_nonneg _).trans h6)
  calc convexConst c₀ C M₁ r_c = (1 - 3 / (2 * c₀) * M₁ * r_c) * (1 / C) := by
        rw [convexConst]; ring
    _ ≤ (1 - 3 / (2 * c₀) * M₁ * r_c) * ‖γ' t‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h5 (by linarith)
    _ ≤ _ := by linarith

/-- A function with `φ'' ≥ κ` on `[-τ, τ]` lies `κ τ² / 2` below its endpoint average at `0`. -/
lemma add_le_of_second_deriv_ge {φ φ' φ'' : ℝ → ℝ} {κ τ : ℝ} (hτ : 0 < τ)
    (h1 : ∀ t ∈ Icc (-τ) τ, HasDerivWithinAt φ (φ' t) (Icc (-τ) τ) t)
    (h2 : ∀ t ∈ Icc (-τ) τ, HasDerivWithinAt φ' (φ'' t) (Icc (-τ) τ) t)
    (h3 : ∀ t ∈ Icc (-τ) τ, κ ≤ φ'' t) : φ 0 + κ / 2 * τ ^ 2 ≤ (φ (-τ) + φ τ) / 2 := by
  have hsub : interior (Icc (-τ) τ) ⊆ Icc (-τ) τ := interior_subset
  have hc : ConvexOn ℝ (Icc (-τ) τ) fun t => φ t - κ / 2 * t ^ 2 := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun t => φ' t - κ * t)
      (f'' := fun t => φ'' t - κ) (convex_Icc _ _) ?_ (fun t ht => ?_) (fun t ht => ?_)
      fun t ht => sub_nonneg.2 (h3 t (hsub ht))
    · exact (HasDerivWithinAt.continuousOn h1).sub (by fun_prop)
    · refine ((h1 t (hsub ht)).mono hsub).fun_sub ?_
      have h4 := ((hasDerivAt_pow 2 t).const_mul (κ / 2)).hasDerivWithinAt
        (s := interior (Icc (-τ) τ))
      convert h4 using 1
      push_cast; ring
    · refine ((h2 t (hsub ht)).mono hsub).fun_sub ?_
      simpa using ((hasDerivAt_id t).const_mul κ).hasDerivWithinAt
        (s := interior (Icc (-τ) τ))
  have hl : -τ ∈ Icc (-τ) τ := ⟨le_rfl, by linarith⟩
  have hr : τ ∈ Icc (-τ) τ := ⟨by linarith, le_rfl⟩
  have ha : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h4 := hc.2 hl hr ha ha (by norm_num)
  simp only [smul_eq_mul] at h4
  rw [show 1 / 2 * -τ + 1 / 2 * τ = 0 by ring] at h4
  linarith

/-- Rays of the collar are short: `τ² ≤ 2 r_c δ / κ`. No tangency is assumed, so the bound also
covers rays that touch their innermost sphere away from the midpoint of the time interval. -/
theorem collar_ray_duration {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ r_c c₀ C M₁ δ τ : ℝ} {γ γ' γ'' : ℝ → E3} (hc₀ : 0 < c₀) (hC : 0 < C) (hM₁ : 0 ≤ M₁)
    (hconv : 3 / (2 * c₀) * M₁ * r_c < 1) (hδr : δ < r_c)
    (hg : CollarMetricBounds g Dg r₀ r_c c₀ C M₁) (hγ : IsCollarRay3D g Dg γ γ' γ'' r₀ r_c δ τ) :
    τ ^ 2 ≤ 2 * r_c / convexConst c₀ C M₁ r_c * δ := by
  have h0 : (0 : ℝ) ∈ Icc (-τ) τ := ⟨by linarith [hγ.hτ], hγ.hτ.le⟩
  have hκ : 0 < convexConst c₀ C M₁ r_c := div_pos (by linarith) hC
  have h1 := add_le_of_second_deriv_ge (φ := fun t => 1 / 2 * ‖γ t‖ ^ 2)
    (φ' := fun t => inner ℝ (γ t) (γ' t)) (φ'' := fun t => ‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t)) hγ.hτ
    (fun t ht => by
      have h2 := ((hγ.hasDeriv_γ t ht).norm_sq).const_mul (1 / 2)
      convert h2 using 1; ring)
    (fun t ht => by
      have h2 := (hγ.hasDeriv_γ t ht).inner ℝ (hγ.hasDeriv_γ' t ht)
      convert h2 using 1
      rw [real_inner_self_eq_norm_sq]; ring)
    (fun t ht => hγ.toIsUnitShellGeodesic3D.second_deriv_ge hc₀ hC hM₁ hconv hg ht)
  simp only [hγ.bdry_pos, hγ.bdry_neg] at h1
  have h2 := hγ.in_collar 0 h0
  have h3 : τ ^ 2 * convexConst c₀ C M₁ r_c ≤ 2 * r_c * δ := by
    nlinarith [norm_nonneg (γ 0), pow_le_pow_left₀ (by linarith) h2 2, sq_nonneg δ]
  rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
  exact h3

/-- The derivative of `g₂ - g₁` as a map into bilinear forms, expressed by `Dg₂ - Dg₁`. -/
lemma fderiv_sub_apply {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ r_c c₀ C M₁ M : ℝ} (hr : 0 < r_c) (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ r_c c₀ C M₁)
    (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ r_c c₀ C M) (hh : ContDiff ℝ 2 fun z => g₂ z - g₁ z)
    {x : E3} (hx : x ∈ Metric.closedBall (0 : E3) r_c) (a b d : E3) :
    Dg₂ x a b d - Dg₁ x a b d = fderiv ℝ (fun z => g₂ z - g₁ z) x d a b := by
  have h1 := (hg₂.deriv x hx a b).fun_sub (hg₁.deriv x hx a b)
  have h2 := ((hh.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt
    (s := Metric.closedBall (0 : E3) r_c))
  have h3 := (h2.clm_apply (hasFDerivWithinAt_const a x _)).clm_apply
    (hasFDerivWithinAt_const b x _)
  have h4 := (uniqueDiff_ball hr hx).eq h1 h3
  simpa using congrArg (fun L : E3 →L[ℝ] ℝ => L d) h4

lemma apply_le_of_norm {T : E3 →L[ℝ] E3 →L[ℝ] ℝ} {H : ℝ} (hT : ‖T‖ ≤ H) (u v : E3) :
    |T u v| ≤ H * ‖u‖ * ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact (T.le_opNorm₂ u v).trans (by gcongr)

section Collar

variable {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
  {r₀ r_c c₀ C M₁ M K δ τ : ℝ} {γ₁ γ₁' γ₁'' γ₂ γ₂' γ₂'' : ℝ → E3}

/-- The pseudolinearization bound on a collar ray in terms of norms of `g₂ - g₁`:
`|I| ≤ Q δ τ (H₀ + H₁)²` with an explicit `Q`. -/
theorem collar_ray_remainder (hr : 0 < r_c) (hδr : δ < r_c) (hc₀ : 0 < c₀) (hC : 0 < C)
    (hM₁ : 0 ≤ M₁) (hM : 0 ≤ M) (hK0 : 0 ≤ K) (hconv : 3 / (2 * c₀) * M₁ * r_c < 1)
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ r_c c₀ C M₁) (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ r_c c₀ C M)
    (hK : DerivLipschitz Dg₂ r_c K) (hh : ContDiff ℝ 2 fun z => g₂ z - g₁ z)
    (hγ₁ : IsCollarRay3D g₁ Dg₁ γ₁ γ₁' γ₁'' r₀ r_c δ τ)
    (hγ₂ : IsUnitShellGeodesic3D g₂ Dg₂ γ₂ γ₂' γ₂'' r₀ r_c τ)
    (hl : γ₁ (-τ) = γ₂ (-τ)) (hrr : γ₁ τ = γ₂ τ) {H₀ H₁ : ℝ} (hH₀ : 0 ≤ H₀) (hH₁ : 0 ≤ H₁)
    (hh₀ : ∀ z, r_c - δ ≤ ‖z‖ → ‖g₂ z - g₁ z‖ ≤ H₀)
    (hh₁ : ∀ z, r_c - δ ≤ ‖z‖ → norm₁ (fun z => g₂ z - g₁ z) z ≤ H₁)
    (hs : 2 * τ ≤ 1) (hs' : 2 * τ * lipConst c₀ M₁ M K r_c ≤ 1 / 2) :
    |∫ t in (-τ)..τ, (g₂ (γ₁ t) (γ₁' t) (γ₁' t) - g₁ (γ₁ t) (γ₁' t) (γ₁' t))|
      ≤ 2 * quadConst c₀ C M K r_c * (4 * srcConst c₀ M₁) ^ 2
          * (2 * r_c / convexConst c₀ C M₁ r_c) * δ * τ * (H₀ + H₁) ^ 2 := by
  have h1 := (geodesic_energy_pseudolinearization_3D hr hc₀ hC.le hM₁ hM hK0 hg₁ hg₂ hK
    hγ₁.toIsUnitShellGeodesic3D hγ₂ hl hrr).2 H₀ H₁ hH₀ hH₁
    (fun t ht u v => apply_le_of_norm (hh₀ _ (hγ₁.in_collar t ht)) u v)
    (fun t ht a b d => by
      rw [fderiv_sub_apply hr hg₁ hg₂ hh (shell_subset_ball (hγ₁.in_shell t ht))]
      have h2 : ‖fderiv ℝ (fun z => g₂ z - g₁ z) (γ₁ t) d‖ ≤ H₁ * ‖d‖ :=
        (norm_fderiv_apply_le _ _ _).trans
          (mul_le_mul_of_nonneg_right (hh₁ _ (hγ₁.in_collar t ht)) (norm_nonneg d))
      calc _ ≤ _ := apply_le_of_norm h2 a b
        _ = _ := by ring) hs hs'
  refine h1.trans ?_
  have hq : 0 ≤ quadConst c₀ C M K r_c := by unfold quadConst; positivity
  have h2 := collar_ray_duration hc₀ hC hM₁ hconv hδr hg₁ hγ₁
  have hτ := hγ₁.hτ
  calc _ = 2 * quadConst c₀ C M K r_c * (4 * srcConst c₀ M₁) ^ 2 * (H₀ + H₁) ^ 2 * τ * τ ^ 2 := by
        ring
    _ ≤ 2 * quadConst c₀ C M K r_c * (4 * srcConst c₀ M₁) ^ 2 * (H₀ + H₁) ^ 2 * τ
          * (2 * r_c / convexConst c₀ C M₁ r_c * δ) := by gcongr
    _ = _ := by ring

/-- **The nonlinear remainder on collar rays is `O(δ τ ‖g₂ - g₁‖_∞)`.** When `g₂ = g₁` for
`‖z‖ ≥ r_c` and `‖D²(g₂ - g₁)‖ ≤ M₂` on the collar, the `C¹` norm squared is itself controlled by
the sup norm (Landau interpolation), which gives
`|∫ (g₂ - g₁)(γ₁', γ₁')| ≤ C_nl δ τ ‖g₂ - g₁‖_{L^∞(collar)}`. -/
theorem collar_ray_remainder_sup (hr : 0 < r_c) (hδ : 0 < δ) (hδr : δ < r_c) (hc₀ : 0 < c₀)
    (hC : 0 < C) (hM₁ : 0 ≤ M₁) (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₀) * M₁ * r_c < 1)
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ r_c c₀ C M₁) (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ r_c c₀ C M)
    (hK : DerivLipschitz Dg₂ r_c K) (hh : ContDiff ℝ 2 fun z => g₂ z - g₁ z)
    (hvan : ∀ z, r_c ≤ ‖z‖ → g₂ z = g₁ z) {M₂ : ℝ} (hM₂0 : 0 < M₂)
    (hM₂ : ∀ z, r_c - δ ≤ ‖z‖ → norm₂ (fun z => g₂ z - g₁ z) z ≤ M₂)
    (hγ₁ : IsCollarRay3D g₁ Dg₁ γ₁ γ₁' γ₁'' r₀ r_c δ τ)
    (hγ₂ : IsUnitShellGeodesic3D g₂ Dg₂ γ₂ γ₂' γ₂'' r₀ r_c τ)
    (hl : γ₁ (-τ) = γ₂ (-τ)) (hrr : γ₁ τ = γ₂ τ) {H : ℝ}
    (hH : ∀ z, r_c - δ ≤ ‖z‖ → ‖z‖ ≤ r_c → ‖g₂ z - g₁ z‖ ≤ H)
    (hs : 2 * τ ≤ 1) (hs' : 2 * τ * lipConst c₀ M₁ M K r_c ≤ 1 / 2) :
    |∫ t in (-τ)..τ, (g₂ (γ₁ t) (γ₁' t) (γ₁' t) - g₁ (γ₁ t) (γ₁' t) (γ₁' t))|
      ≤ 2 * quadConst c₀ C M K r_c * (4 * srcConst c₀ M₁) ^ 2
          * (2 * r_c / convexConst c₀ C M₁ r_c) * (M₂ * (r_c ^ 2 + 8)) * δ * τ * H := by
  have hτ := hγ₁.hτ
  have h0 : (0 : ℝ) ∈ Icc (-τ) τ := ⟨by linarith, hτ.le⟩
  have hH0 : 0 ≤ H :=
    (norm_nonneg (g₂ (γ₁ 0) - g₁ (γ₁ 0))).trans
      (hH _ (hγ₁.in_collar 0 h0) (hγ₁.in_shell 0 h0).2)
  have hvan' : ∀ z, r_c ≤ ‖z‖ → g₂ z - g₁ z = 0 := fun z hz => sub_eq_zero.2 (hvan z hz)
  set H' := min H (M₂ / 2 * δ ^ 2) with hH'
  have hH'0 : 0 ≤ H' := le_min hH0 (by positivity)
  have hb : ∀ z, r_c - δ ≤ ‖z‖ → ‖g₂ z - g₁ z‖ ≤ H' := by
    intro z hz
    rcases le_or_gt ‖z‖ r_c with h1 | h1
    · exact le_min (hH z hz h1)
        (collar_taylor_smallness_3D (h := fun z => g₂ z - g₁ z) hh hδr hvan' hM₂ hz h1).1
    · exact form_norm_sub_le_of_eq (hvan z h1.le) hH'0
  have hb₁ : ∀ z, r_c - δ ≤ ‖z‖ → norm₁ (fun z => g₂ z - g₁ z) z ≤ 2 * √(M₂ * H') :=
    fun z hz => collar_landau_interpolation (h := fun z => g₂ z - g₁ z) hh hM₂0 hM₂ hb hz
  have h1 := collar_ray_remainder hr hδr hc₀ hC hM₁ hM hK0 hconv hg₁ hg₂ hK hh hγ₁ hγ₂ hl hrr hH'0
    (by positivity) hb hb₁ hs hs'
  refine h1.trans ?_
  have h2 : (H' + 2 * √(M₂ * H')) ^ 2 ≤ M₂ * (r_c ^ 2 + 8) * H := by
    have h3 : √(M₂ * H') ^ 2 = M₂ * H' := Real.sq_sqrt (by positivity)
    have h4 : H' * H' ≤ M₂ / 2 * r_c ^ 2 * H' := by
      gcongr
      exact (min_le_right _ _).trans (by gcongr)
    have h5 : M₂ * (r_c ^ 2 + 8) * H' ≤ M₂ * (r_c ^ 2 + 8) * H := by
      gcongr; exact min_le_left _ _
    nlinarith [sq_nonneg (H' - 2 * √(M₂ * H'))]
  have hq : 0 ≤ quadConst c₀ C M K r_c := by unfold quadConst; positivity
  have hκ : 0 < convexConst c₀ C M₁ r_c := div_pos (by linarith) hC
  calc _ ≤ 2 * quadConst c₀ C M K r_c * (4 * srcConst c₀ M₁) ^ 2
          * (2 * r_c / convexConst c₀ C M₁ r_c) * δ * τ * (M₂ * (r_c ^ 2 + 8) * H) := by gcongr
    _ = _ := by ring

end Collar

/-! ## Absorption of the remainder -/

/-- `g₁` and `g₂` have the same travel times on collar rays: for each `g₁`-ray of the
collar there is a unit-speed `g₂`-geodesic with the same endpoints and the same duration. This is
lens-type data. It follows from equal boundary distances when these geodesics are the minimisers
between their endpoints for both metrics and the `g₂`-minimiser stays in the shell. -/
def SameCollarTravelTimes (g₁ g₂ : Form3D) (Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (r₀ r_c δ : ℝ) : Prop :=
  ∀ (γ γ' γ'' : ℝ → E3) (τ : ℝ), IsCollarRay3D g₁ Dg₁ γ γ' γ'' r₀ r_c δ τ →
    ∃ η η' η'' : ℝ → E3, IsUnitShellGeodesic3D g₂ Dg₂ η η' η'' r₀ r_c τ ∧
      γ (-τ) = η (-τ) ∧ γ τ = η τ

/-- Hölder stability of the linearised problem **for the given difference** `g₂ - g₁`: if the
`g₁`-ray transform of `g₂ - g₁` over collar rays is at most `B τ`, then
`‖g₂ - g₁‖_{L^∞(collar)} ≤ K₀ B ^ α`. For `α = 1` this is the coercivity
`c ‖g₂ - g₁‖_∞ ≤ sup |I(g₂ - g₁)| / τ` with `K₀ = 1 / c`.

This is an assumption about the linearised problem in a fixed gauge, not a result of this library;
see the module docstring for the classes of differences where it is expected to fail and for the
absence of an example with `g₂ ≠ g₁`. -/
def LinearCollarStability (g₁ g₂ : Form3D) (Dg₁ : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (r₀ r_c δ K₀ α : ℝ) : Prop :=
  ∀ B : ℝ, 0 ≤ B →
    (∀ (γ γ' γ'' : ℝ → E3) (τ : ℝ), IsCollarRay3D g₁ Dg₁ γ γ' γ'' r₀ r_c δ τ →
      |∫ t in (-τ)..τ, (g₂ (γ t) (γ' t) (γ' t) - g₁ (γ t) (γ' t) (γ' t))| ≤ B * τ) →
    ∀ z, r_c - δ ≤ ‖z‖ → ‖z‖ ≤ r_c → ‖g₂ z - g₁ z‖ ≤ K₀ * B ^ α

/-- **Absorption of the nonlinear remainder, Hölder form.** Assume `g₂ = g₁` for `‖z‖ ≥ r_c`,
equal travel times on collar rays, stability of the linearised problem for `g₂ - g₁` with
exponent `α`, and the interpolation inequality `‖D(g₂ - g₁)‖_∞ ≤ A ‖g₂ - g₁‖_∞ ^ θ` with
`2 α θ ≥ 1`. There is `δ₀ > 0`, depending only on the constants, such that `g₂ = g₁` on
`‖z‖ ≥ r_c - δ` for all `δ ≤ δ₀`. No smallness of `g₂ - g₁` is assumed. -/
theorem nonlinear_collar_absorption_holder_3D {r₀ r_c c₀ C M₁ M K M₂ A θ α K₀ : ℝ}
    (hr₀ : r₀ < r_c) (hr : 0 < r_c) (hc₀ : 0 < c₀) (hC : 0 < C) (hM₁ : 0 ≤ M₁) (hM : 0 ≤ M)
    (hK0 : 0 ≤ K) (hconv : 3 / (2 * c₀) * M₁ * r_c < 1) (hA : 0 ≤ A) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hα : 0 < α) (hαθ : 1 ≤ 2 * θ * α) (hK₀ : 0 ≤ K₀) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < r_c ∧ ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∀ (g₁ g₂ : Form3D) (Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ),
        CollarMetricBounds g₁ Dg₁ r₀ r_c c₀ C M₁ → CollarMetricBounds g₂ Dg₂ r₀ r_c c₀ C M →
        DerivLipschitz Dg₂ r_c K → (ContDiff ℝ 2 fun z => g₂ z - g₁ z) →
        (∀ z, r_c ≤ ‖z‖ → g₂ z = g₁ z) →
        (∀ z, r_c - δ ≤ ‖z‖ → norm₂ (fun z => g₂ z - g₁ z) z ≤ M₂) →
        SameCollarTravelTimes g₁ g₂ Dg₁ Dg₂ r₀ r_c δ →
        (∀ H, (∀ z, r_c - δ ≤ ‖z‖ → ‖g₂ z - g₁ z‖ ≤ H) →
          ∀ z, r_c - δ ≤ ‖z‖ → norm₁ (fun z => g₂ z - g₁ z) z ≤ A * H ^ θ) →
        LinearCollarStability g₁ g₂ Dg₁ r₀ r_c δ K₀ α →
        ∀ z, r_c - δ ≤ ‖z‖ → g₂ z = g₁ z := by
  have hκ : 0 < convexConst c₀ C M₁ r_c := div_pos (by linarith) hC
  have hq : 0 ≤ quadConst c₀ C M K r_c := by unfold quadConst; positivity
  have hL : 0 ≤ lipConst c₀ M₁ M K r_c := by unfold lipConst; positivity
  set P := 2 * r_c / convexConst c₀ C M₁ r_c with hP
  have hP0 : 0 < P := by positivity
  set Q := 2 * quadConst c₀ C M K r_c * (4 * srcConst c₀ M₁) ^ 2 * P * (1 + A) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set τ₀ := 1 / (4 * (lipConst c₀ M₁ M K r_c + 1)) with hτ₀
  have hτ₀0 : 0 < τ₀ := by positivity
  -- the conditions on `δ` hold for all small `δ > 0`
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), P * δ < τ₀ ^ 2 ∧ M₂ / 2 * δ ^ 2 < 1 ∧ δ < r_c ∧
      δ < r_c - r₀ ∧ K₀ * (Q * δ) ^ α < 1 / 2 := by
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    refine Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_)))
    · exact ContinuousAt.eventually_lt (f := fun δ => P * δ) (by fun_prop) continuousAt_const
        (by simp only [mul_zero]; positivity)
    · exact ContinuousAt.eventually_lt (f := fun δ => M₂ / 2 * δ ^ 2) (by fun_prop)
        continuousAt_const (by simp)
    · exact gt_mem_nhds hr
    · exact gt_mem_nhds (by linarith)
    · have hc : Continuous fun δ : ℝ => K₀ * (Q * δ) ^ α :=
        continuous_const.mul ((continuous_const.mul continuous_id).rpow_const fun _ => Or.inr hα.le)
      exact ContinuousAt.eventually_lt (f := fun δ => K₀ * (Q * δ) ^ α) hc.continuousAt
        continuousAt_const (by simp [Real.zero_rpow hα.ne'])
  obtain ⟨ε, hε, hεs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hsmall
  have hε0 : (0 : ℝ) < ε := hε
  refine ⟨min (ε / 2) (r_c / 2), by positivity, (min_le_right _ _).trans_lt (by linarith), ?_⟩
  intro δ hδ hδ₀ g₁ g₂ Dg₁ Dg₂ hg₁ hg₂ hK hh hvan hM₂ htt hint hstab
  obtain ⟨hc1, hc2, hδr, hδr₀, hc3⟩ := hεs ⟨hδ, by linarith [hδ₀.trans (min_le_left _ _)]⟩
  have hvan' : ∀ z, r_c ≤ ‖z‖ → g₂ z - g₁ z = 0 := fun z hz => sub_eq_zero.2 (hvan z hz)
  -- the sup of `g₂ - g₁` over the collar is attained
  have hcpt : IsCompact (Metric.closedBall (0 : E3) r_c ∩ {z | r_c - δ ≤ ‖z‖}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hne : (Metric.closedBall (0 : E3) r_c ∩ {z | r_c - δ ≤ ‖z‖}).Nonempty := by
    refine ⟨EuclideanSpace.single 0 r_c, ?_, ?_⟩
    · simp [abs_of_pos hr]
    · simp [abs_of_pos hr, hδ.le]
  obtain ⟨z₀, hz₀, hmax⟩ := hcpt.exists_isMaxOn hne
    (continuous_norm_of_contDiff hh).continuousOn
  set H := ‖g₂ z₀ - g₁ z₀‖ with hHdef
  have hH0 : 0 ≤ H := norm_nonneg (g₂ z₀ - g₁ z₀)
  have hz₀' : ‖z₀‖ ≤ r_c := by simpa using hz₀.1
  have hb : ∀ z, r_c - δ ≤ ‖z‖ → ‖g₂ z - g₁ z‖ ≤ H := by
    intro z hz
    rcases le_or_gt ‖z‖ r_c with h1 | h1
    · exact hmax ⟨by simpa using h1, hz⟩
    · exact form_norm_sub_le_of_eq (hvan z h1.le) hH0
  have hH1 : H ≤ 1 := ((collar_taylor_smallness_3D (h := fun z => g₂ z - g₁ z) hh hδr hvan' hM₂
    hz₀.2 hz₀').1).trans hc2.le
  have hHθ : H ≤ H ^ θ := by
    rcases hH0.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow hθ.ne']
    · simpa using Real.rpow_le_rpow_of_exponent_ge h0 hH1 hθ1
  have hHθ0 : 0 ≤ H ^ θ := Real.rpow_nonneg hH0 _
  -- data bound on every collar ray
  have hdata : ∀ (γ γ' γ'' : ℝ → E3) (τ : ℝ), IsCollarRay3D g₁ Dg₁ γ γ' γ'' r₀ r_c δ τ →
      |∫ t in (-τ)..τ, (g₂ (γ t) (γ' t) (γ' t) - g₁ (γ t) (γ' t) (γ' t))|
        ≤ Q * δ * (H ^ θ) ^ 2 * τ := by
    intro γ γ' γ'' τ hγ
    obtain ⟨η, η', η'', hη, hl, hrr⟩ := htt γ γ' γ'' τ hγ
    have hτ := hγ.hτ
    have h1 : τ < τ₀ := lt_of_pow_lt_pow_left₀ 2 hτ₀0.le
      ((collar_ray_duration hc₀ hC hM₁ hconv hδr hg₁ hγ).trans_lt hc1)
    have h2 : τ * (4 * (lipConst c₀ M₁ M K r_c + 1)) < 1 := by
      rwa [hτ₀, lt_div_iff₀ (by positivity)] at h1
    have h3 : 0 ≤ τ * lipConst c₀ M₁ M K r_c := by positivity
    have h4 := collar_ray_remainder hr hδr hc₀ hC hM₁ hM hK0 hconv hg₁ hg₂ hK hh hγ hη hl hrr hH0
      (by positivity : 0 ≤ A * H ^ θ) hb (hint H hb) (by linarith) (by linarith)
    refine h4.trans ?_
    calc _ ≤ 2 * quadConst c₀ C M K r_c * (4 * srcConst c₀ M₁) ^ 2 * P * δ * τ
          * ((1 + A) * H ^ θ) ^ 2 := by gcongr; linarith
      _ = _ := by rw [hQ]; ring
  have h1 := hstab _ (by positivity) hdata z₀ hz₀.2 hz₀'
  have h2 : (Q * δ * (H ^ θ) ^ 2) ^ α ≤ (Q * δ) ^ α * H := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    gcongr
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH0, ← Real.rpow_mul hH0]
    rcases hH0.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by positivity)]
    · have h3 := Real.rpow_le_rpow_of_exponent_ge h0 hH1
        (show (1 : ℝ) ≤ θ * (2 : ℕ) * α by push_cast; linarith)
      simpa using h3
  have hHzero : H = 0 := by
    have h3 : H ≤ K₀ * (Q * δ) ^ α * H := by
      calc H ≤ _ := h1
        _ ≤ K₀ * ((Q * δ) ^ α * H) := by gcongr
        _ = _ := by ring
    have h4 := mul_le_mul_of_nonneg_right hc3.le hH0
    linarith
  intro z hz
  have h3 := hb z hz
  rw [hHzero] at h3
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)

/-- **Absorption of the nonlinear remainder into linear coercivity.** The coercivity assumed is the
`L^∞` stability `c ‖g₂ - g₁‖_∞ ≤ sup |I(g₂ - g₁)| / τ` of the ray transform on the given difference,
not an `L²` bound for its normal operator. With it and `‖D²(g₂ - g₁)‖ ≤ M₂`, the
remainder `C_nl δ ‖g₂ - g₁‖_∞` is absorbed into half of the coercivity constant once `δ ≤ δ₀`,
and `g₂ = g₁` for `‖z‖ ≥ r_c - δ`. No smallness of `g₂ - g₁` is assumed. -/
theorem nonlinear_collar_absorption_into_normal_coercivity_3D {r₀ r_c c₀ C M₁ M K M₂ c : ℝ}
    (hr₀ : r₀ < r_c) (hr : 0 < r_c) (hc₀ : 0 < c₀) (hC : 0 < C) (hM₁ : 0 ≤ M₁) (hM : 0 ≤ M)
    (hK0 : 0 ≤ K) (hconv : 3 / (2 * c₀) * M₁ * r_c < 1) (hM₂0 : 0 < M₂) (hc : 0 < c) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < r_c ∧ ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∀ (g₁ g₂ : Form3D) (Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ),
        CollarMetricBounds g₁ Dg₁ r₀ r_c c₀ C M₁ → CollarMetricBounds g₂ Dg₂ r₀ r_c c₀ C M →
        DerivLipschitz Dg₂ r_c K → (ContDiff ℝ 2 fun z => g₂ z - g₁ z) →
        (∀ z, r_c ≤ ‖z‖ → g₂ z = g₁ z) →
        (∀ z, r_c - δ ≤ ‖z‖ → norm₂ (fun z => g₂ z - g₁ z) z ≤ M₂) →
        SameCollarTravelTimes g₁ g₂ Dg₁ Dg₂ r₀ r_c δ →
        (∀ B : ℝ, 0 ≤ B →
          (∀ (γ γ' γ'' : ℝ → E3) (τ : ℝ), IsCollarRay3D g₁ Dg₁ γ γ' γ'' r₀ r_c δ τ →
            |∫ t in (-τ)..τ, (g₂ (γ t) (γ' t) (γ' t) - g₁ (γ t) (γ' t) (γ' t))| ≤ B * τ) →
          ∀ z, r_c - δ ≤ ‖z‖ → ‖z‖ ≤ r_c → c * ‖g₂ z - g₁ z‖ ≤ B) →
        ∀ z, r_c - δ ≤ ‖z‖ → g₂ z = g₁ z := by
  obtain ⟨δ₀, h0, h1, h2⟩ := nonlinear_collar_absorption_holder_3D (M₂ := M₂) (A := 2 * √M₂)
    (θ := 1 / 2) (α := 1) (K₀ := 1 / c) hr₀ hr hc₀ hC hM₁ hM hK0 hconv (by positivity)
    (by norm_num) (by norm_num) one_pos (by norm_num) (by positivity)
  refine ⟨δ₀, h0, h1, fun δ hδ hδ₀ g₁ g₂ Dg₁ Dg₂ hg₁ hg₂ hK hh hvan hM₂ htt hstab =>
    h2 δ hδ hδ₀ g₁ g₂ Dg₁ Dg₂ hg₁ hg₂ hK hh hvan hM₂ htt (fun H hH z hz => ?_)
      fun B hB hray z hz hz' => ?_⟩
  · have h3 := collar_landau_interpolation (h := fun z => g₂ z - g₁ z) hh hM₂0 hM₂ hH hz
    rwa [Real.sqrt_mul hM₂0.le, ← mul_assoc, Real.sqrt_eq_rpow H] at h3
  · have h3 := hstab B hB hray z hz hz'
    rw [Real.rpow_one, one_div_mul_eq_div, le_div_iff₀ hc]
    linarith

/-! ## A concrete pair of metrics on `outerShell3D (1/2) 1` -/

/-- The rank-one form `(u, v) ↦ u_i v_i`. -/
def coordForm (i : Fin 3) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).smulRight (EuclideanSpace.proj i : E3 →L[ℝ] ℝ)

lemma coordForm_apply (i : Fin 3) (u v : E3) : coordForm i u v = u i * v i := by
  simp [coordForm]

/-- The Euclidean metric as a constant field of forms. -/
def flatForm3D : Form3D := fun _ => ∑ i, coordForm i

lemma flatForm3D_apply (x u v : E3) : flatForm3D x u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [flatForm3D, Fin.sum_univ_three, coordForm_apply]

lemma norm_sq_E3 (u : E3) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]

/-- A smooth cutoff, positive inside the unit ball and zero outside. -/
def ballCutoff (z : E3) : ℝ := Real.smoothTransition (1 - ‖z‖ ^ 2)

lemma ballCutoff_contDiff : ContDiff ℝ 2 ballCutoff :=
  (Real.smoothTransition.contDiff (n := 2)).comp (contDiff_const.sub (contDiff_norm_sq ℝ))

lemma ballCutoff_eq_zero {z : E3} (hz : 1 ≤ ‖z‖) : ballCutoff z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

/-- The metric `|dz|² + χ(z) dz₂²`, which differs from the Euclidean one in the whole open unit
ball and agrees with it for `‖z‖ ≥ 1`. -/
def bumpForm3D : Form3D := fun z => flatForm3D z + ballCutoff z • coordForm 2

/-- The derivative of `bumpForm3D`. -/
def bumpDeriv3D : E3 → E3 → E3 → E3 →L[ℝ] ℝ := fun x a b => (a 2 * b 2) • fderiv ℝ ballCutoff x

lemma bumpForm3D_apply (x u v : E3) : bumpForm3D x u v
    = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + ballCutoff x * (u 2 * v 2) := by
  simp [bumpForm3D, flatForm3D_apply, coordForm_apply]

lemma bumpForm3D_sub_contDiff : ContDiff ℝ 2 fun z => bumpForm3D z - flatForm3D z :=
  contDiff_add_smul_sub ballCutoff_contDiff (∑ i, coordForm i) (coordForm 2)

lemma abs_coord_le (u : E3) (i : Fin 3) : |u i| ≤ ‖u‖ := by
  simpa using PiLp.norm_apply_le u i

lemma flatForm3D_bounds : CollarMetricBounds flatForm3D (fun _ _ _ => 0) (1 / 2) 1 1 2 0 where
  symm x _ u w := by simp only [flatForm3D_apply]; ring
  cont := continuousOn_const
  deriv x _ a b := hasFDerivWithinAt_const _ _ _
  lower x _ w := by rw [flatForm3D_apply, norm_sq_E3]; linarith
  upper x _ w := by
    rw [flatForm3D_apply, norm_sq_E3]; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  deriv_bd x _ u v w := by simp

lemma exists_bumpForm3D_bounds : ∃ M K : ℝ, 0 ≤ M ∧ 0 ≤ K ∧
    CollarMetricBounds bumpForm3D bumpDeriv3D (1 / 2) 1 1 2 M ∧ DerivLipschitz bumpDeriv3D 1 K := by
  have hc1 : ContDiff ℝ 1 (fderiv ℝ ballCutoff) :=
    ballCutoff_contDiff.fderiv_right (m := 1) (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E3) 1).exists_bound_of_continuousOn
    hc1.continuous.continuousOn
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : E3) 1).exists_bound_of_continuousOn
    (hc1.continuous_fderiv (by norm_num)).continuousOn
  have h0 : (0 : E3) ∈ Metric.closedBall (0 : E3) 1 := Metric.mem_closedBall_self zero_le_one
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 h0)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 h0)
  have hab : ∀ a b : E3, |a 2 * b 2| ≤ ‖a‖ * ‖b‖ := fun a b => by
    rw [abs_mul]; gcongr <;> exact abs_coord_le _ _
  have hχ0 : ∀ x, 0 ≤ ballCutoff x := fun x => Real.smoothTransition.nonneg _
  have hχ1 : ∀ x, ballCutoff x ≤ 1 := fun x => Real.smoothTransition.le_one _
  refine ⟨M, K, hM0, hK0, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x _ u w; simp only [bumpForm3D_apply]; ring
  · exact (continuous_add_smul ballCutoff_contDiff.continuous (∑ i, coordForm i)
      (coordForm 2)).continuousOn
  · intro x _ a b
    have h1 : HasFDerivAt ballCutoff (fderiv ℝ ballCutoff x) x :=
      (ballCutoff_contDiff.differentiable (by norm_num) x).hasFDerivAt
    have h2 := (h1.mul_const (a 2 * b 2)).const_add (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)
    simp only [bumpForm3D_apply]
    exact h2.hasFDerivWithinAt
  · intro x _ w
    rw [bumpForm3D_apply, norm_sq_E3]
    nlinarith [mul_nonneg (hχ0 x) (sq_nonneg (w 2))]
  · intro x _ w
    rw [bumpForm3D_apply, norm_sq_E3]
    nlinarith [mul_le_mul_of_nonneg_right (hχ1 x) (sq_nonneg (w 2)), sq_nonneg (w 0),
      sq_nonneg (w 1)]
  · intro x hx u v w
    have h1 := (fderiv ℝ ballCutoff x).le_opNorm w
    have h2 := hM x (shell_subset_ball hx)
    rw [bumpDeriv3D, _root_.smul_apply, smul_eq_mul, abs_mul]
    calc _ ≤ (‖u‖ * ‖v‖) * (M * ‖w‖) := by
          gcongr
          · exact hab u v
          · exact h1.trans (by gcongr)
      _ = _ := by ring
  · intro x hx y hy a b d
    have h1 := (convex_closedBall (0 : E3) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hc1.differentiable (by norm_num) z) hK hx hy
    have h2 := (fderiv ℝ ballCutoff y - fderiv ℝ ballCutoff x).le_opNorm d
    have h3 : bumpDeriv3D y a b d - bumpDeriv3D x a b d
        = (a 2 * b 2) * (fderiv ℝ ballCutoff y - fderiv ℝ ballCutoff x) d := by
      simp [bumpDeriv3D]; ring
    rw [h3, abs_mul]
    calc _ ≤ (‖a‖ * ‖b‖) * (K * ‖y - x‖ * ‖d‖) := by
          gcongr
          · exact hab a b
          · exact h2.trans (by gcongr)
      _ = _ := by ring

/-- The chord `t ↦ (√3/2, t, 0)` of the unit ball. -/
def chord (t : ℝ) : E3 := !₂[√3 / 2, t, 0]

/-- The velocity of `chord`. -/
def chordVel (_ : ℝ) : E3 := !₂[0, 1, 0]

lemma chord_hasDerivAt (t : ℝ) : HasDerivAt chord (chordVel t) t := by
  have h : chord = fun s => !₂[√3 / 2, 0, 0] + s • !₂[0, 1, 0] := by
    funext s; ext i; fin_cases i <;> simp [chord]
  rw [h]
  simpa [chordVel] using ((hasDerivAt_id t).smul_const !₂[(0 : ℝ), 1, 0]).const_add
    !₂[√3 / 2, 0, 0]

lemma norm_sq_chord (t : ℝ) : ‖chord t‖ ^ 2 = 3 / 4 + t ^ 2 := by
  rw [norm_sq_E3]
  simp [chord, div_pow]
  norm_num

lemma chord_mem {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    3 / 4 ≤ ‖chord t‖ ∧ ‖chord t‖ ≤ 1 := by
  have h := norm_sq_chord t
  have h0 := norm_nonneg (chord t)
  constructor <;> nlinarith [ht.1, ht.2, sq_nonneg t]

lemma chord_bumpGeodesic :
    IsUnitShellGeodesic3D bumpForm3D bumpDeriv3D chord chordVel (fun _ => 0) (1 / 2) 1 (1 / 2) where
  hτ := by norm_num
  in_shell t ht := ⟨by linarith [(chord_mem ht).1], (chord_mem ht).2⟩
  hasDeriv_γ t _ := (chord_hasDerivAt t).hasDerivWithinAt
  hasDeriv_γ' t _ := hasDerivWithinAt_const _ _ _
  ode t _ w := by simp [koszulForm, bumpDeriv3D, chordVel]
  unit t _ := by simp [bumpForm3D_apply, chordVel]

lemma chord_flatRay :
    IsCollarRay3D flatForm3D (fun _ _ _ => 0) chord chordVel (fun _ => 0) (1 / 2) 1 (1 / 4)
      (1 / 2) where
  hτ := by norm_num
  in_shell t ht := ⟨by linarith [(chord_mem ht).1], (chord_mem ht).2⟩
  hasDeriv_γ t _ := (chord_hasDerivAt t).hasDerivWithinAt
  hasDeriv_γ' t _ := hasDerivWithinAt_const _ _ _
  ode t _ w := by simp [koszulForm]
  unit t _ := by simp [flatForm3D_apply, chordVel]
  in_collar t ht := by linarith [(chord_mem ht).1]
  bdry_pos := by
    have h := norm_sq_chord (1 / 2)
    have h0 := norm_nonneg (chord (1 / 2))
    nlinarith
  bdry_neg := by
    have h := norm_sq_chord (-(1 / 2))
    have h0 := norm_nonneg (chord (-(1 / 2)))
    nlinarith

/-- **The hypotheses of the pseudolinearization theorem hold for two different metrics.** On
`outerShell3D (1/2) 1` the Euclidean metric and `bumpForm3D` satisfy all the metric bounds, agree
for `‖z‖ ≥ 1`, differ in the collar `3/4 ≤ ‖z‖ ≤ 1`, and share the ray `chord` with the same
endpoints and the same travel time. -/
theorem bump_pseudolinearization_witness_3D : ∃ M K : ℝ, 0 ≤ M ∧ 0 ≤ K ∧
    CollarMetricBounds flatForm3D (fun _ _ _ => 0) (1 / 2) 1 1 2 0 ∧
    CollarMetricBounds bumpForm3D bumpDeriv3D (1 / 2) 1 1 2 M ∧ DerivLipschitz bumpDeriv3D 1 K ∧
    (ContDiff ℝ 2 fun z => bumpForm3D z - flatForm3D z) ∧
    (∀ z, 1 ≤ ‖z‖ → bumpForm3D z = flatForm3D z) ∧
    IsCollarRay3D flatForm3D (fun _ _ _ => 0) chord chordVel (fun _ => 0) (1 / 2) 1 (1 / 4)
      (1 / 2) ∧
    IsUnitShellGeodesic3D bumpForm3D bumpDeriv3D chord chordVel (fun _ => 0) (1 / 2) 1 (1 / 2) ∧
    ∃ z, 3 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 ∧ bumpForm3D z ≠ flatForm3D z := by
  obtain ⟨M, K, hM, hK, hg, hL⟩ := exists_bumpForm3D_bounds
  refine ⟨M, K, hM, hK, flatForm3D_bounds, hg, hL, bumpForm3D_sub_contDiff,
    fun z hz => by
      ext u v; rw [bumpForm3D_apply, flatForm3D_apply, ballCutoff_eq_zero hz]; ring,
    chord_flatRay, chord_bumpGeodesic, chord 0, ?_, ?_, fun h => ?_⟩
  · exact (chord_mem ⟨by norm_num, by norm_num⟩).1
  · exact (chord_mem ⟨by norm_num, by norm_num⟩).2
  · have h1 := congrArg (fun T : E3 →L[ℝ] E3 →L[ℝ] ℝ => T !₂[0, 0, 1] !₂[0, 0, 1]) h
    simp only [bumpForm3D_apply, flatForm3D_apply] at h1
    have h2 : 0 < ballCutoff (chord 0) :=
      Real.smoothTransition.pos_of_pos (by rw [norm_sq_chord]; norm_num)
    simp at h1
    linarith

/-- The hypotheses of the absorption theorem are jointly satisfiable (for equal metrics, as its
conclusion requires), over a collar whose set of rays is not empty. -/
theorem flat_absorption_hypotheses (δ : ℝ) :
    SameCollarTravelTimes flatForm3D flatForm3D (fun _ _ _ => 0) (fun _ _ _ => 0) (1 / 2) 1 δ ∧
    LinearCollarStability flatForm3D flatForm3D (fun _ _ _ => 0) (1 / 2) 1 δ 1 1 :=
  ⟨fun γ γ' γ'' _ h => ⟨γ, γ', γ'', h.toIsUnitShellGeodesic3D, rfl, rfl⟩,
    fun B hB _ z _ _ => form_norm_sub_le_of_eq rfl (by simpa using hB)⟩

end MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
