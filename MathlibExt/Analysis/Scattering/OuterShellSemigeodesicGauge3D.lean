/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.BoundaryNormalSolenoidalGauge3D

/-!
# Exact Nonlinear Outer-Shell Semigeodesic Radial-Gauge Diffeomorphisms in 3D (`NC-2b`)

This module upgrades `BoundaryNormalSolenoidalGauge3D` (`NC-2`)'s `O(ε²)` one-step Newton
radial-gauge bound to **EXACT ZERO-RESIDUAL nonlinear radial gauge**
`(ψ* g₁ - conformalMetric n)(z)(z, w) = 0` identically on the entire outer shell
`outerShell3D r₀ R = {z ∈ ℝ³ | r₀ ≤ ‖z‖ ≤ R}`, with **zero Nash–Moser iteration** and **zero
assumptions on any trapping core `‖z‖ < r₀`**, while fixing both `S²_R` and `closedBall 0 (r₀ / 2)`
pointwise and preserving `riemBdryDist` identically.

## Main Results

1. **Coordinate-Free Nonlinear Semigeodesic Gauss Lemma**
   (`IsNonRadialGeodesicOn.speed_const`, `general_metric_semigeodesic_gauss_lemma_3D`):
   for any `C¹` symmetric 6-component metric `g` on `Metric.closedBall 0 R` in a Hilbert space `V`
   and any `C¹` 1-parameter family of unit-speed `g`-geodesics `(s, t) ↦ Φ s t` launched
   `g`-orthogonally to the initial variation `η 0`, orthogonality `g(Φ 0 t)(Φ_t 0 t, η t) = 0`
   holds identically for all `t ∈ [0, T]`.
2. **Closed-Form `C¹` Inward Unit `g`-Normal Field** (`inwardUnitMetricNormal3D`,
   `inwardUnitMetricNormal3D_unit`, `inwardUnitMetricNormal3D_orth`,
   `inwardUnitMetricNormal3D_inward`, `inwardUnitMetricNormal3D_c1`):
   `ν_g(x) = -(√⟨x, G(x)⁻¹ x⟩)⁻¹ • G(x)⁻¹ x` is unit `g`-length, `g`-orthogonal to `T_x S²_{‖x‖}`,
   strictly inward pointing, and `C¹` on every shell `outerShell3D r₀ R`.
3. **Exact Zero-Residual Outer-Shell Semigeodesic Diffeomorphism**
   (`IsBoundaryNormalExpMap3D`, `boundaryNormalExpMap_gauss_orth_3D`,
   `semigeodesic_exact_radial_gauge_3D`, `exists_exact_outer_shell_semigeodesic_diffeo_3D`,
   `outer_shell_semigeodesic_exact_gauge_fusion_3D`):
   composing a `C¹` boundary-normal `g₁`-exponential map `Φ` with spherical projection
   `R • ‖z‖⁻¹ • z` and exact curved Herglotz radial travel time `τ₀(r) = ∫_r^R n(s) ds`, then
   gluing smoothly to `id` on `‖z‖ ≤ r₀ / 2` via `smoothRadialStepCutoff (r₀ / 2) r₀` and
   `closedBall_banach_diffeo_3D`, produces a global `C¹` boundary- and core-fixing diffeomorphism
   `(ψ, ψInv, Dψ)` preserving `riemBdryDist` identically and satisfying
   `pullbackMetric ψ Dψ g₁ z z w = conformalMetric n z z w` **EXACTLY** for every
   `z ∈ outerShell3D r₀ R` and every `w ∈ ℝ³`.
4. **Unconditional Non-Conformal 3D Witness on Curved `quadIndex 1 10`**
   (`quadIndex_exact_semigeodesic_gauge_witness_3D`):
   explicit exact nonlinear semigeodesic diffeomorphism placing the non-diagonal 6-component metric
   `g_ε(z) = (1 + 10 ‖z‖²)² I + ε (z·dx) ⊗ (z·dx)` (`|ε| ≤ 1 / 4`) into exact zero-residual radial
   gauge on `outerShell3D (1 / 2) 1` while fixing `S²_1` and `closedBall 0 (1 / 4)` pointwise and
   preserving `riemBdryDist` identically.
-/

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
open MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.BoundaryNormalSolenoidalGauge3D

namespace MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D

@[expose] public section

/-! ## Section 1: Coordinate-Free Nonlinear Semigeodesic Gauss Lemma -/

section GaussLemma

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A `C²` curve `(γ, γ', γ'')` on `[0, T]` in `Metric.closedBall 0 R` solving the general
non-radial Riemannian geodesic Euler–Lagrange equation
`g(γ t)(γ'' t, w) + koszulForm Dg (γ t) (γ' t) w = 0`. -/
structure IsNonRadialGeodesicOn
    (g : V → V →L[ℝ] V →L[ℝ] ℝ) (Dg : V → V → V → V →L[ℝ] ℝ)
    (γ γ' γ'' : ℝ → V) (R T : ℝ) : Prop where
  in_ball : ∀ t ∈ Icc (0 : ℝ) T, ‖γ t‖ ≤ R
  hasDeriv_γ : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt γ (γ' t) (Icc 0 T) t
  hasDeriv_γ' : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt γ' (γ'' t) (Icc 0 T) t
  cont_γ' : ContinuousOn γ' (Icc 0 T)
  cont_γ'' : ContinuousOn γ'' (Icc 0 T)
  ode : ∀ t ∈ Icc (0 : ℝ) T, ∀ w : V,
    g (γ t) (γ'' t) w + koszulForm Dg (γ t) (γ' t) w = 0

/-- Product-chain rule for the bilinear pairing `t ↦ g(γ t)(u t, w t)` within an arbitrary
parameter set `S ⊆ ℝ`. -/
theorem hasDerivWithinAt_metric_eval_set {R : ℝ} {S : Set ℝ}
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} {Dg : V → V → V → V →L[ℝ] ℝ}
    {γ γ' u u' w w' : ℝ → V} {t : ℝ}
    (ht : t ∈ S)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hg_d : ∀ x ∈ Metric.closedBall (0 : V) R, ∀ a b : V,
      HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (Metric.closedBall 0 R) x)
    (hγ_ball : ∀ s ∈ S, ‖γ s‖ ≤ R)
    (hγ_d : HasDerivWithinAt γ (γ' t) S t)
    (hu_d : HasDerivWithinAt u (u' t) S t)
    (hw_d : HasDerivWithinAt w (w' t) S t) :
    HasDerivWithinAt (fun s => g (γ s) (u s) (w s))
      (Dg (γ t) (u t) (w t) (γ' t) + g (γ t) (u' t) (w t) + g (γ t) (u t) (w' t)) S t := by
  have hmaps : MapsTo γ S (Metric.closedBall 0 R) :=
    fun s hs => by simpa [Metric.mem_closedBall, dist_zero_right] using hγ_ball s hs
  have h1 : HasDerivWithinAt (fun s => g (γ s) (u t) (w t))
      (Dg (γ t) (u t) (w t) (γ' t)) S t :=
    (hg_d (γ t) (hmaps ht) (u t) (w t)).comp_hasDerivWithinAt t hγ_d hmaps
  have hγ_cont : ContinuousWithinAt γ S t := hγ_d.continuousWithinAt
  have hg_cont : ContinuousWithinAt (fun s => g (γ s)) S t :=
    (hg_c (γ t) (hmaps ht)).comp hγ_cont hmaps
  have hu_cont : ContinuousWithinAt u S t := hu_d.continuousWithinAt
  have hsub_nhds : 𝓝[S \ {t}] t ≤ 𝓝[S] t := nhdsWithin_mono t Set.sdiff_subset
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have h2 : Tendsto (fun s => (s - t)⁻¹ * g (γ s) (u s - u t) (w t))
      (𝓝[S \ {t}] t) (𝓝 (g (γ t) (u' t) (w t))) := by
    have hgu : Tendsto (fun s => g (γ s) (slope u t s) (w t))
        (𝓝[S \ {t}] t) (𝓝 (g (γ t) (u' t) (w t))) := by
      have hg_t : Tendsto (fun s => g (γ s)) (𝓝[S \ {t}] t) (𝓝 (g (γ t))) :=
        hg_cont.tendsto.mono_left hsub_nhds
      have hsl := hasDerivWithinAt_iff_tendsto_slope.1 hu_d
      have h1_t : Tendsto (fun s => g (γ s) (slope u t s))
          (𝓝[S \ {t}] t) (𝓝 (g (γ t) (u' t))) :=
        ((isBoundedBilinearMap_apply (𝕜 := ℝ) (F := V →L[ℝ] ℝ)).continuous.tendsto _).comp
          (hg_t.prodMk_nhds hsl)
      exact ((isBoundedBilinearMap_apply (𝕜 := ℝ) (F := ℝ)).continuous.tendsto _).comp
        (h1_t.prodMk_nhds tendsto_const_nhds)
    refine hgu.congr fun s => ?_
    simp [slope_def_module, map_smul, smul_eq_mul]
  have h3 : Tendsto (fun s => (s - t)⁻¹ * g (γ s) (u s) (w s - w t))
      (𝓝[S \ {t}] t) (𝓝 (g (γ t) (u t) (w' t))) := by
    have hgw : Tendsto (fun s => g (γ s) (u s) (slope w t s))
        (𝓝[S \ {t}] t) (𝓝 (g (γ t) (u t) (w' t))) := by
      have hg_t : Tendsto (fun s => g (γ s)) (𝓝[S \ {t}] t) (𝓝 (g (γ t))) :=
        hg_cont.tendsto.mono_left hsub_nhds
      have hu_t : Tendsto u (𝓝[S \ {t}] t) (𝓝 (u t)) := hu_cont.tendsto.mono_left hsub_nhds
      have hsl := hasDerivWithinAt_iff_tendsto_slope.1 hw_d
      have h1_t : Tendsto (fun s => g (γ s) (u s))
          (𝓝[S \ {t}] t) (𝓝 (g (γ t) (u t))) :=
        ((isBoundedBilinearMap_apply (𝕜 := ℝ) (F := V →L[ℝ] ℝ)).continuous.tendsto _).comp
          (hg_t.prodMk_nhds hu_t)
      exact ((isBoundedBilinearMap_apply (𝕜 := ℝ) (F := ℝ)).continuous.tendsto _).comp
        (h1_t.prodMk_nhds hsl)
    refine hgw.congr fun s => ?_
    simp [slope_def_module, map_smul, smul_eq_mul]
  have h1' := hasDerivWithinAt_iff_tendsto_slope.1 h1
  refine ((h1'.add h2).add h3).congr fun s => ?_
  simp only [slope_def_field, map_sub, sub_apply]
  ring

/-- **Exact Conservation of Riemannian Speed on `[0, T]`:**
for any non-radial `g`-geodesic `(γ, γ', γ'')` on `[0, T]` (`0 ≤ T`), `g(γ t)(γ' t, γ' t)` is
identically constant. -/
theorem IsNonRadialGeodesicOn.speed_const {R T : ℝ}
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} {Dg : V → V → V → V →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → V}
    (hT : 0 ≤ T)
    (hg_symm : ∀ x ∈ Metric.closedBall (0 : V) R, ∀ u w : V, g x u w = g x w u)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hg_d : ∀ x ∈ Metric.closedBall (0 : V) R, ∀ a b : V,
      HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (Metric.closedBall 0 R) x)
    (hgeo : IsNonRadialGeodesicOn g Dg γ γ' γ'' R T) :
    ∀ t ∈ Icc (0 : ℝ) T, g (γ t) (γ' t) (γ' t) = g (γ 0) (γ' 0) (γ' 0) := by
  intro t ht
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · have ht0 : t = 0 := le_antisymm ht.2 ht.1
    rw [ht0]
  · have hderiv0 : ∀ s ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt (fun τ => g (γ τ) (γ' τ) (γ' τ)) 0 (Icc 0 T) s := by
      intro s hs
      have hd := hasDerivWithinAt_metric_eval_set hs hg_c hg_d hgeo.in_ball
        (hgeo.hasDeriv_γ s hs) (hgeo.hasDeriv_γ' s hs) (hgeo.hasDeriv_γ' s hs)
      have hzs : γ s ∈ Metric.closedBall (0 : V) R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hgeo.in_ball s hs
      have hode := hgeo.ode s hs (γ' s)
      have hzero : Dg (γ s) (γ' s) (γ' s) (γ' s) + g (γ s) (γ'' s) (γ' s) +
          g (γ s) (γ' s) (γ'' s) = 0 := by
        rw [hg_symm _ hzs (γ' s) (γ'' s)]
        simp only [koszulForm] at hode
        linarith
      rwa [hzero] at hd
    exact (convex_Icc (0 : ℝ) T).is_const_of_fderivWithin_eq_zero
      (fun s hs => (hderiv0 s hs).differentiableWithinAt)
      (fun s hs => by
        have := (hderiv0 s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hTpos s hs)
        simp [this])
      ht ⟨le_rfl, hT⟩

/-- **Coordinate-Free Nonlinear Semigeodesic Gauss Lemma:**
for any `C¹` 1-parameter family of unit-speed `g`-geodesics `(s, t) ↦ Φ s t` on `[0, T]` with
variation field `η t = ∂_s Φ(0, t)` and Schwarz symmetry `∂_s Φ_t(0, t) = η' t`, initial
`g`-orthogonality `g(Φ 0 0)(Φ_t 0 0, η 0) = 0` propagates identically to
`g(Φ 0 t)(Φ_t 0 t, η t) = 0` for all `t ∈ [0, T]`. -/
theorem general_metric_semigeodesic_gauss_lemma_3D {R T δ : ℝ}
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} {Dg : V → V → V → V →L[ℝ] ℝ}
    {Φ Φ_t Φ_tt : ℝ → ℝ → V} {η η' : ℝ → V}
    (hT : 0 ≤ T) (hδ : 0 < δ)
    (hg_symm : ∀ x ∈ Metric.closedBall (0 : V) R, ∀ u w : V, g x u w = g x w u)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hg_d : ∀ x ∈ Metric.closedBall (0 : V) R, ∀ a b : V,
      HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (Metric.closedBall 0 R) x)
    (hgeo : ∀ s ∈ Ioo (-δ) δ, IsNonRadialGeodesicOn g Dg (Φ s) (Φ_t s) (Φ_tt s) R T)
    (hunit : ∀ s ∈ Ioo (-δ) δ, g (Φ s 0) (Φ_t s 0) (Φ_t s 0) = 1)
    (hη_d : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt η (η' t) (Icc 0 T) t)
    (hΦ_s : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt (fun s => Φ s t) (η t) 0)
    (hΦ_ts : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt (fun s => Φ_t s t) (η' t) 0)
    (horth0 : g (Φ 0 0) (Φ_t 0 0) (η 0) = 0) :
    ∀ t ∈ Icc (0 : ℝ) T, g (Φ 0 t) (Φ_t 0 t) (η t) = 0 := by
  intro t ht
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · have ht0 : t = 0 := le_antisymm ht.2 ht.1
    simpa [ht0] using horth0
  · have h0_mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
    have hspeed1 : ∀ s ∈ Ioo (-δ) δ, ∀ τ ∈ Icc (0 : ℝ) T,
        g (Φ s τ) (Φ_t s τ) (Φ_t s τ) = 1 := fun s hs τ hτ => by
      rw [(hgeo s hs).speed_const hT hg_symm hg_c hg_d τ hτ, hunit s hs]
    -- Differentiating constant unit speed in `s` at `s = 0` yields the first-variation identity
    have hvar0 : ∀ τ ∈ Icc (0 : ℝ) T,
        g (Φ 0 τ) (Φ_t 0 τ) (η' τ) + (1 / 2) * Dg (Φ 0 τ) (Φ_t 0 τ) (Φ_t 0 τ) (η τ) = 0 := by
      intro τ hτ
      have hd_within := hasDerivWithinAt_metric_eval_set (S := Ioo (-δ) δ)
        (γ' := fun _ => η τ) (u' := fun _ => η' τ) (w' := fun _ => η' τ)
        h0_mem hg_c hg_d (fun s hs => (hgeo s hs).in_ball τ hτ)
        (hΦ_s τ hτ).hasDerivWithinAt (hΦ_ts τ hτ).hasDerivWithinAt (hΦ_ts τ hτ).hasDerivWithinAt
      have hd_at := hd_within.hasDerivAt (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ)
      have hd_const : HasDerivAt (fun s => g (Φ s τ) (Φ_t s τ) (Φ_t s τ)) 0 0 :=
        (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ) fun s hs =>
            hspeed1 s hs τ hτ)
      have heq0 := hd_at.unique hd_const
      have hz0 : Φ 0 τ ∈ Metric.closedBall (0 : V) R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using (hgeo 0 h0_mem).in_ball τ hτ
      rw [hg_symm _ hz0 (η' τ) (Φ_t 0 τ)] at heq0
      linarith
    -- Differentiating `τ ↦ g(Φ 0 τ)(Φ_t 0 τ, η τ)` on `[0, T]` gives identically `0`
    have hderiv0 : ∀ τ ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt (fun u => g (Φ 0 u) (Φ_t 0 u) (η u)) 0 (Icc 0 T) τ := by
      intro τ hτ
      have hd := hasDerivWithinAt_metric_eval_set hτ hg_c hg_d (hgeo 0 h0_mem).in_ball
        ((hgeo 0 h0_mem).hasDeriv_γ τ hτ) ((hgeo 0 h0_mem).hasDeriv_γ' τ hτ) (hη_d τ hτ)
      have hode := (hgeo 0 h0_mem).ode τ hτ (η τ)
      simp only [koszulForm] at hode
      have hv := hvar0 τ hτ
      have hzero : Dg (Φ 0 τ) (Φ_t 0 τ) (η τ) (Φ_t 0 τ) + g (Φ 0 τ) (Φ_tt 0 τ) (η τ) +
          g (Φ 0 τ) (Φ_t 0 τ) (η' τ) = 0 := by linarith
      rwa [hzero] at hd
    have hconst := (convex_Icc (0 : ℝ) T).is_const_of_fderivWithin_eq_zero
      (fun τ hτ => (hderiv0 τ hτ).differentiableWithinAt)
      (fun τ hτ => by
        have := (hderiv0 τ hτ).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hTpos τ hτ)
        simp [this])
      ht ⟨le_rfl, hT⟩
    rwa [horth0] at hconst

end GaussLemma

/-! ## Section 2: Closed-Form `C¹` Inward Unit `g`-Normal Field & Spherical Projection -/

private lemma clm_continuousOn_add {W E F : Type*} [TopologicalSpace W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set W} {f g : W → E →L[ℝ] F} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun z => f z + g z) s :=
  hf.add hg

private lemma clm_continuousOn_smul {W E F : Type*} [TopologicalSpace W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set W} {c : W → ℝ} {f : W → E →L[ℝ] F}
    (hc : ContinuousOn c s) (hf : ContinuousOn f s) :
    ContinuousOn (fun z => c z • f z) s :=
  hc.smul hf

private lemma clm_continuousOn_smulRight {W E F : Type*} [TopologicalSpace W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set W} {f : W → E →L[ℝ] ℝ} {g : W → F}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun z => (f z).smulRight (g z)) s :=
  ((ContinuousLinearMap.smulRightL ℝ E F).continuous.comp_continuousOn hf).clm_apply hg

private lemma clm_continuousOn_flip_apply {W E F G : Type*} [TopologicalSpace W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s : Set W} {A : W → E →L[ℝ] (F →L[ℝ] G)} {v : W → F}
    (hA : ContinuousOn A s) (hv : ContinuousOn v s) :
    ContinuousOn (fun z => (A z).flip (v z)) s :=
  ((ContinuousLinearMap.flipₗᵢ ℝ E F G).continuous.comp_continuousOn hA).clm_apply hv

/-- Closed-form inward unit `g`-normal vector field on `ℝ³ \ {0}`:
`ν_g(x) = -(√⟨x, G(x)⁻¹ x⟩)⁻¹ • G(x)⁻¹ x`, where `G(x) = metricOp3D g x`. -/
noncomputable def inwardUnitMetricNormal3D
    (g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  -(√(inner ℝ x (metricOp3DInv g x x)))⁻¹ • metricOp3DInv g x x

theorem inwardUnitMetricNormal3D_unit
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsymm : ∀ a b : EuclideanSpace ℝ (Fin 3), g x a b = g x b a)
    (hlo : ∀ v : EuclideanSpace ℝ (Fin 3), c₀ * ‖v‖ ^ 2 ≤ g x v v)
    (hx : x ≠ 0) :
    g x (inwardUnitMetricNormal3D g x) (inwardUnitMetricNormal3D g x) = 1 := by
  have hα_pos : 0 < inner ℝ x (metricOp3DInv g x x) :=
    inner_metricOp3DInv_pos hc₀ hsymm hlo hx
  have hga : g x (metricOp3DInv g x x) (metricOp3DInv g x x) =
      inner ℝ x (metricOp3DInv g x x) :=
    metric_apply_inv_eq_inner hc₀ hsymm hlo x (metricOp3DInv g x x)
  simp only [inwardUnitMetricNormal3D, map_smul, smul_apply, smul_eq_mul,
    hga]
  have hsq : √(inner ℝ x (metricOp3DInv g x x)) * √(inner ℝ x (metricOp3DInv g x x)) =
      inner ℝ x (metricOp3DInv g x x) := mul_self_sqrt hα_pos.le
  have hrt_ne : √(inner ℝ x (metricOp3DInv g x x)) ≠ 0 := (sqrt_pos.2 hα_pos).ne'
  field_simp [hrt_ne]
  rw [sq, hsq]

theorem inwardUnitMetricNormal3D_orth
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {x u : EuclideanSpace ℝ (Fin 3)} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsymm : ∀ a b : EuclideanSpace ℝ (Fin 3), g x a b = g x b a)
    (hlo : ∀ v : EuclideanSpace ℝ (Fin 3), c₀ * ‖v‖ ^ 2 ≤ g x v v)
    (hu : inner ℝ u x = 0) :
    g x (inwardUnitMetricNormal3D g x) u = 0 := by
  simp only [inwardUnitMetricNormal3D, map_smul, smul_apply, smul_eq_mul]
  rw [metric_apply_inv_eq_inner hc₀ hsymm hlo x u, ← real_inner_comm x u, hu, mul_zero]

theorem inwardUnitMetricNormal3D_inward
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsymm : ∀ a b : EuclideanSpace ℝ (Fin 3), g x a b = g x b a)
    (hlo : ∀ v : EuclideanSpace ℝ (Fin 3), c₀ * ‖v‖ ^ 2 ≤ g x v v)
    (hx : x ≠ 0) :
    inner ℝ (inwardUnitMetricNormal3D g x) x < 0 := by
  have hα_pos : 0 < inner ℝ x (metricOp3DInv g x x) :=
    inner_metricOp3DInv_pos hc₀ hsymm hlo hx
  simp only [inwardUnitMetricNormal3D, inner_smul_left, conj_trivial]
  have hcomm : inner ℝ (metricOp3DInv g x x) x = inner ℝ x (metricOp3DInv g x x) :=
    real_inner_comm _ _
  have hpos : 0 < (√(inner ℝ x (metricOp3DInv g x x)))⁻¹ * inner ℝ x (metricOp3DInv g x x) :=
    mul_pos (inv_pos.2 (sqrt_pos.2 hα_pos)) hα_pos
  have hneg : -(√(inner ℝ x (metricOp3DInv g x x)))⁻¹ * inner ℝ (metricOp3DInv g x x) x =
      -((√(inner ℝ x (metricOp3DInv g x x)))⁻¹ * inner ℝ x (metricOp3DInv g x x)) := by
    rw [hcomm]; ring
  linarith

/-- Full `C¹` regularity of the inward unit `g`-normal field `inwardUnitMetricNormal3D g` on any
outer shell `outerShell3D r₀ R`. -/
theorem inwardUnitMetricNormal3D_c1 {r₀ R c₀ : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hr₀ : 0 < r₀) (hc₀ : 0 < c₀)
    (hg_symm : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g z a b = g z b a)
    (hg_lo : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ v : EuclideanSpace ℝ (Fin 3), c₀ * ‖v‖ ^ 2 ≤ g z v v)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hg_d : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun p => g p a b) (Dg z a b) (Metric.closedBall 0 R) z)
    (hDg_c : ∀ i j : Fin 3, ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin 3) =>
        Dg z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (Metric.closedBall 0 R)) :
    ∃ Dν : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      ContinuousOn Dν (outerShell3D r₀ R) ∧
      ∀ z ∈ outerShell3D r₀ R,
        HasFDerivWithinAt (inwardUnitMetricNormal3D g) (Dν z) (outerShell3D r₀ R) z := by
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R
  let Ω := outerShell3D r₀ R
  have hΩ_sub : Ω ⊆ B := fun z hz => by
    simpa [B, Metric.mem_closedBall, dist_zero_right] using hz.2
  let a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun z => metricOp3DInv g z z
  let Da : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun z =>
    (metricOp3DInvDeriv g Dg z).flip z + metricOp3DInv g z
  let α : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => inner ℝ z (a z)
  let Dα : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun z => innerSL ℝ (a z) + (innerSL ℝ z).comp (Da z)
  let s : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => -(√(α z))⁻¹
  let Ds : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun z => (2 * (√(α z)) ^ 3)⁻¹ • Dα z
  let Dν : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun z => s z • Da z + (Ds z).smulRight (a z)
  have hInv_c : ContinuousOn (metricOp3DInv g) Ω :=
    (metricOp3DInv_continuousOn hc₀ hg_symm hg_lo hg_c).mono hΩ_sub
  have hInvD_c : ContinuousOn (metricOp3DInvDeriv g Dg) Ω :=
    (metricOp3DInvDeriv_continuousOn hc₀ hg_symm hg_lo hg_c hDg_c).mono hΩ_sub
  have ha_c : ContinuousOn a Ω := hInv_c.clm_apply continuousOn_id
  have hDa_c : ContinuousOn Da Ω :=
    (clm_continuousOn_flip_apply hInvD_c continuousOn_id).add hInv_c
  have hα_pos : ∀ z ∈ Ω, 0 < α z := fun z hz =>
    inner_metricOp3DInv_pos hc₀ (hg_symm z (hΩ_sub hz)) (hg_lo z (hΩ_sub hz))
      (norm_pos_iff.1 (lt_of_lt_of_le hr₀ hz.1))
  have hα_c : ContinuousOn α Ω := continuousOn_id.inner ha_c
  have hDα_c : ContinuousOn Dα Ω :=
    ((innerSL ℝ).continuous.comp_continuousOn ha_c).add
      (((innerSL ℝ).continuous.comp_continuousOn continuousOn_id).clm_comp hDa_c)
  have hs_c : ContinuousOn s Ω :=
    ((hα_c.sqrt).inv₀ fun z hz => (sqrt_pos.2 (hα_pos z hz)).ne').neg
  have hDs_c : ContinuousOn Ds Ω := by
    refine clm_continuousOn_smul ?_ hDα_c
    exact (continuousOn_const.mul ((hα_c.sqrt).pow 3)).inv₀ fun z hz =>
      (mul_pos two_pos (pow_pos (sqrt_pos.2 (hα_pos z hz)) 3)).ne'
  have hDν_c : ContinuousOn Dν Ω :=
    (clm_continuousOn_smul hs_c hDa_c).add (clm_continuousOn_smulRight hDs_c ha_c)
  refine ⟨Dν, hDν_c, fun z hz => ?_⟩
  have ha_d : HasFDerivWithinAt a (Da z) Ω z := by
    have h1 := ((metricOp3DInv_hasFDerivWithinAt hc₀ hg_symm hg_lo hg_d
      (hΩ_sub hz)).mono hΩ_sub).clm_apply (hasFDerivWithinAt_id z Ω)
    have hder : (metricOp3DInv g z).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) +
        (metricOp3DInvDeriv g Dg z).flip (id z) = Da z := by
      ext v; simp [Da, add_comm]
    rw [hder] at h1
    exact h1
  have hα_d : HasFDerivWithinAt α (Dα z) Ω z := by
    have h1 := HasFDerivWithinAt.inner ℝ (hasFDerivWithinAt_id z Ω) ha_d
    have hder : (fderivInnerCLM ℝ (id z, a z)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prod (Da z)) = Dα z := by
      ext v; simp [Dα, fderivInnerCLM_apply, real_inner_comm, add_comm]
    rw [hder] at h1
    exact h1
  have hs_d : HasFDerivWithinAt s (Ds z) Ω z := by
    have hpos := hα_pos z hz
    have hrt_pos : 0 < √(α z) := sqrt_pos.2 hpos
    have hd_sqrt : HasDerivAt (fun u : ℝ => -(√u)⁻¹) ((2 * (√(α z)) ^ 3)⁻¹) (α z) := by
      have h1 := ((Real.hasDerivAt_sqrt hpos.ne').inv hrt_pos.ne').neg
      convert h1 using 1
      field_simp [hrt_pos.ne']
    exact hd_sqrt.comp_hasFDerivWithinAt z hα_d
  have hsm := hs_d.smul ha_d
  have hfun : (s • a) = inwardUnitMetricNormal3D g := rfl
  have hder : s z • Da z + (Ds z).smulRight (a z) = Dν z := rfl
  rw [hfun, hder] at hsm
  exact hsm

/-- Spherical radial projection onto `Metric.sphere 0 R`: `z ↦ R • ‖z‖⁻¹ • z`. -/
noncomputable def sphereProj3D (R : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  R • ‖z‖⁻¹ • z

/-- Exact Fréchet derivative of `sphereProj3D R` at `z ≠ 0`:
`v ↦ (R * ‖z‖⁻¹) • v - (R * ‖z‖⁻¹ ^ 3) * ⟨z, v⟩ • z`. -/
noncomputable def sphereProj3DDeriv (R : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (R * ‖z‖⁻¹) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
    ((R * ‖z‖⁻¹ ^ 3) • innerSL ℝ z).smulRight z

theorem sphereProj3D_mem_sphere {R : ℝ} {z : EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hz : z ≠ 0) :
    sphereProj3D R z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  simp only [Metric.mem_sphere, dist_zero_right, sphereProj3D, norm_smul, Real.norm_eq_abs,
    abs_of_pos hR, abs_of_pos (inv_pos.2 hn), inv_mul_cancel₀ hn.ne', mul_one]

theorem sphereProj3D_of_sphere {R : ℝ} {z : EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hz : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R) :
    sphereProj3D R z = z := by
  have hn : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  simp only [sphereProj3D, hn, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

theorem sphereProj3D_hasFDerivAt {R : ℝ} {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) :
    HasFDerivAt (sphereProj3D R) (sphereProj3DDeriv R z) z := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hinv_d : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => R * ‖p‖⁻¹)
      (-(R * ‖z‖⁻¹ ^ 3) • innerSL ℝ z) z := by
    have h1 := ((hasDerivAt_inv hn.ne').const_mul R).comp_hasFDerivAt z
      (hasFDerivAt_norm_unit hz)
    have hder : (R * -(‖z‖ ^ 2)⁻¹) • innerSL ℝ (‖z‖⁻¹ • z) = -(R * ‖z‖⁻¹ ^ 3) • innerSL ℝ z := by
      ext v
      simp only [neg_smul, neg_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
        inner_smul_left, conj_trivial]
      field_simp [hn.ne']
    rw [hder] at h1
    exact h1
  have h2 := hinv_d.smul (hasFDerivAt_id z)
  have hfun : ((fun p : EuclideanSpace ℝ (Fin 3) => R * ‖p‖⁻¹) • id) = sphereProj3D R := by
    funext p
    change (R * ‖p‖⁻¹) • p = R • ‖p‖⁻¹ • p
    rw [smul_smul]
  have hder2 : (R * ‖z‖⁻¹) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
      (-(R * ‖z‖⁻¹ ^ 3) • innerSL ℝ z).smulRight (id z) = sphereProj3DDeriv R z := by
    ext v
    simp only [sphereProj3DDeriv, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, id_eq, neg_smul, neg_apply, sub_eq_add_neg]
  rw [hfun, hder2] at h2
  exact h2

theorem sphereProj3DDeriv_apply_self {R : ℝ} {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) :
    sphereProj3DDeriv R z z = 0 := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  simp only [sphereProj3DDeriv, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, smul_eq_mul]
  rw [← sub_smul]
  have hzero : R * ‖z‖⁻¹ - R * ‖z‖⁻¹ ^ 3 * ‖z‖ ^ 2 = 0 := by
    field_simp [hn.ne']; ring
  rw [hzero, zero_smul]

theorem sphereProj3DDeriv_apply_orth {R : ℝ} {z u : EuclideanSpace ℝ (Fin 3)}
    (hu : inner ℝ u z = 0) :
    sphereProj3DDeriv R z u = (R * ‖z‖⁻¹) • u := by
  simp only [sphereProj3DDeriv, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_eq_mul]
  rw [← real_inner_comm z u, hu, mul_zero, zero_smul, sub_zero]

theorem sphereProj3DDeriv_continuousOn {r₀ R : ℝ} (hr₀ : 0 < r₀) :
    ContinuousOn (sphereProj3DDeriv R) (outerShell3D r₀ R) := by
  have hn_ne : ∀ z ∈ outerShell3D r₀ R, ‖z‖ ≠ 0 := fun z hz =>
    (lt_of_lt_of_le hr₀ hz.1).ne'
  have h1 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 3) => R * ‖z‖⁻¹) (outerShell3D r₀ R) :=
    continuousOn_const.mul (continuous_norm.continuousOn.inv₀ hn_ne)
  have h2 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 3) => R * ‖z‖⁻¹ ^ 3)
      (outerShell3D r₀ R) :=
    continuousOn_const.mul ((continuous_norm.continuousOn.inv₀ hn_ne).pow 3)
  have hA : ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin 3) =>
        (R * ‖z‖⁻¹) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
      (outerShell3D r₀ R) :=
    clm_continuousOn_smul h1 continuousOn_const
  have hB : ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin 3) => ((R * ‖z‖⁻¹ ^ 3) • innerSL ℝ z).smulRight z)
      (outerShell3D r₀ R) :=
    clm_continuousOn_smulRight
      (clm_continuousOn_smul h2 (innerSL ℝ).continuous.continuousOn) continuousOn_id
  exact hA.sub hB

/-- Curved Herglotz radial optical travel time from radius `r` to the boundary sphere `S²_R`:
`τ₀(r) = ∫_r^R n(s) ds`. -/
noncomputable def radialTravelTime (n : ℝ → ℝ) (R r : ℝ) : ℝ :=
  ∫ s in r..R, n s

theorem radialTravelTime_at_R (n : ℝ → ℝ) (R : ℝ) : radialTravelTime n R R = 0 := by
  simp [radialTravelTime]

theorem radialTravelTime_hasDerivWithinAt {n : ℝ → ℝ} {a R r : ℝ}
    (haR : a ≤ R) (hn_c : ContinuousOn n (Icc a R)) (hr : r ∈ Icc a R) :
    HasDerivWithinAt (radialTravelTime n R) (-n r) (Icc a R) r := by
  let nc : ℝ → ℝ := fun s => n (max a (min R s))
  have hnc_c : Continuous nc :=
    hn_c.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun s =>
      ⟨le_max_left _ _, max_le haR (min_le_left _ _)⟩
  have hnc_eq : ∀ s ∈ Icc a R, nc s = n s := fun s hs => by
    dsimp only [nc]; rw [min_eq_right hs.2, max_eq_right hs.1]
  have hF : HasDerivAt (fun x => -(∫ s in R..x, nc s)) (-nc r) r :=
    (intervalIntegral.integral_hasDerivAt_right (hnc_c.intervalIntegrable _ _)
      (hnc_c.stronglyMeasurableAtFilter _ _) hnc_c.continuousAt).neg
  rw [hnc_eq r hr] at hF
  refine hF.hasDerivWithinAt.congr (fun x hx => ?_) ?_
  · dsimp only [radialTravelTime]
    rw [intervalIntegral.integral_symm R x]
    congr 1
    exact intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_comm, uIcc_of_le hx.2] at hs
      exact (hnc_eq s ⟨hx.1.trans hs.1, hs.2⟩).symm
  · dsimp only [radialTravelTime]
    rw [intervalIntegral.integral_symm R r]
    congr 1
    exact intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_comm, uIcc_of_le hr.2] at hs
      exact (hnc_eq s ⟨hr.1.trans hs.1, hs.2⟩).symm

theorem radialTravelTime_mem_Icc {n : ℝ → ℝ} {a R r : ℝ}
    (hn_c : ContinuousOn n (Icc a R)) (hn_nn : ∀ s ∈ Icc a R, 0 ≤ n s) (hr : r ∈ Icc a R) :
    radialTravelTime n R r ∈ Icc (0 : ℝ) (radialTravelTime n R a) := by
  dsimp only [radialTravelTime]
  refine ⟨intervalIntegral.integral_nonneg hr.2 fun s hs =>
      hn_nn s ⟨hr.1.trans hs.1, hs.2⟩, ?_⟩
  have hi1 := (hn_c.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc (μ := volume) hr.1
  have hi2 := (hn_c.mono (Icc_subset_Icc_left hr.1)).intervalIntegrable_of_Icc (μ := volume) hr.2
  have hsp := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hnn1 : 0 ≤ ∫ s in a..r, n s :=
    intervalIntegral.integral_nonneg hr.1 fun s hs => hn_nn s ⟨hs.1, hs.2.trans hr.2⟩
  linarith

/-! ## Section 3: Exact Nonlinear Outer-Shell Semigeodesic Diffeomorphism -/

/-- A `C¹` boundary-normal `g₁`-geodesic exponential map `(Φ, DΦ, Φ_t, Φ_tt, DΦ_t)` on
`Metric.sphere 0 R ×ˢ Icc 0 T₀`, launching unit-speed inward `g₁`-normal geodesics from `S²_R`
with Schwarz mixed-partial symmetry along spherical tangent directions. -/
structure IsBoundaryNormalExpMap3D
    (g₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (Dg₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (R T₀ : ℝ)
    (Φ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (DΦ : EuclideanSpace ℝ (Fin 3) × ℝ →
      (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (Φ_t Φ_tt : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (DΦ_t : EuclideanSpace ℝ (Fin 3) × ℝ →
      (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) : Prop where
  hasFDeriv_Φ : ∀ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R ×ˢ Icc (0 : ℝ) T₀,
    HasFDerivWithinAt Φ (DΦ p) (Metric.sphere 0 R ×ˢ Icc 0 T₀) p
  cont_DΦ : ContinuousOn DΦ (Metric.sphere 0 R ×ˢ Icc 0 T₀)
  at_zero : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, Φ (x, 0) = x
  vel_eq : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, ∀ t ∈ Icc (0 : ℝ) T₀,
    Φ_t x t = DΦ (x, t) (0, 1)
  geo : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
    IsNonRadialGeodesicOn g₁ Dg₁ (fun t => Φ (x, t)) (Φ_t x) (Φ_tt x) R T₀
  init_normal : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
    Φ_t x 0 = inwardUnitMetricNormal3D g₁ x
  hasFDeriv_Φ_t : ∀ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R ×ˢ Icc (0 : ℝ) T₀,
    HasFDerivWithinAt (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => Φ_t q.1 q.2) (DΦ_t p)
      (Metric.sphere 0 R ×ˢ Icc 0 T₀) p
  schwarz : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
    ∀ v : EuclideanSpace ℝ (Fin 3), inner ℝ v x = 0 → ∀ t ∈ Icc (0 : ℝ) T₀,
      HasDerivWithinAt (fun τ => DΦ (x, τ) (v, 0)) (DΦ_t (x, t) (v, 0)) (Icc 0 T₀) t

/-- **3D Spherical Tangential Gauss Lemma:**
for every `x ∈ S²_R`, every tangent vector `v ⊥ x`, and every `t ∈ [0, T₀]`, the geodesic ray
velocity `Φ_t x t` is identically `g₁`-orthogonal to the Jacobi differential `DΦ (x, t) (v, 0)`. -/
theorem boundaryNormalExpMap_gauss_orth_3D {R T₀ c₀ : ℝ}
    {g₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Φ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {DΦ : EuclideanSpace ℝ (Fin 3) × ℝ →
      (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {Φ_t Φ_tt : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {DΦ_t : EuclideanSpace ℝ (Fin 3) × ℝ →
      (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hT₀ : 0 ≤ T₀) (hc₀ : 0 < c₀)
    (hg₁_symm : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g₁ z a b = g₁ z b a)
    (hg₁_lo : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g₁ z w w)
    (hg₁_c : ContinuousOn g₁ (Metric.closedBall 0 R))
    (hg₁_d : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun p => g₁ p a b) (Dg₁ z a b) (Metric.closedBall 0 R) z)
    (hExp : IsBoundaryNormalExpMap3D g₁ Dg₁ R T₀ Φ DΦ Φ_t Φ_tt DΦ_t)
    {x v : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R)
    (hv : inner ℝ v x = 0) :
    ∀ t ∈ Icc (0 : ℝ) T₀, g₁ (Φ (x, t)) (Φ_t x t) (DΦ (x, t) (v, 0)) = 0 := by
  have hx_norm : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hx_ne : x ≠ 0 := norm_pos_iff.1 (by linarith)
  have hx_B : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R :=
    Metric.sphere_subset_closedBall hx
  let δ : ℝ := R / (2 * (‖v‖ + 1))
  have hδ : 0 < δ := div_pos hR (by positivity)
  let c : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => sphereProj3D R (x + s • v)
  have hc_ne : ∀ s ∈ Ioo (-δ) δ, x + s • v ≠ 0 := fun s hs => by
    have hs_abs : |s| < δ := abs_lt.2 hs
    have hsv : ‖s • v‖ < R / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |s| * ‖v‖ ≤ |s| * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < (R / (2 * (‖v‖ + 1))) * (‖v‖ + 1) :=
            mul_lt_mul_of_pos_right hs_abs (by positivity)
        _ = R / 2 := by field_simp [(by positivity : ‖v‖ + 1 ≠ 0)]
    have hlo : ‖x‖ - ‖s • v‖ ≤ ‖x + s • v‖ := by
      have htri := norm_add_le (x + s • v) (-(s • v))
      simp only [add_neg_cancel_right, norm_neg] at htri
      linarith
    exact norm_pos_iff.1 (by linarith)
  have hc_sph : ∀ s ∈ Ioo (-δ) δ, c s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R :=
    fun s hs => sphereProj3D_mem_sphere hR (hc_ne s hs)
  have hc0 : c 0 = x := by
    simp only [c, zero_smul, add_zero, sphereProj3D_of_sphere hR hx]
  have hc_d : HasDerivAt c v 0 := by
    have hlin : HasDerivAt (fun s : ℝ => x + s • v) v (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hsp : HasFDerivAt (sphereProj3D R) (sphereProj3DDeriv R x) (x + (0 : ℝ) • v) := by
      simpa [zero_smul, add_zero] using sphereProj3D_hasFDerivAt (R := R) hx_ne
    have hcomp := hsp.comp_hasDerivAt (0 : ℝ) hlin
    have hval : sphereProj3DDeriv R x v = v := by
      rw [sphereProj3DDeriv_apply_orth hv, hx_norm, mul_inv_cancel₀ hR.ne', one_smul]
    simpa [c, Function.comp_def, hval] using hcomp
  have hunit : ∀ s ∈ Ioo (-δ) δ,
      g₁ (Φ (c s, 0)) (Φ_t (c s) 0) (Φ_t (c s) 0) = 1 := fun s hs => by
    have hcs := hc_sph s hs
    have hcs_B : c s ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R :=
      Metric.sphere_subset_closedBall hcs
    have hcs_ne : c s ≠ 0 := norm_pos_iff.1 (by
      simpa [Metric.mem_sphere, dist_zero_right] using hcs |> fun h => hR.trans_eq h.symm)
    rw [hExp.at_zero (c s) hcs, hExp.init_normal (c s) hcs]
    exact inwardUnitMetricNormal3D_unit hc₀ (hg₁_symm _ hcs_B) (hg₁_lo _ hcs_B) hcs_ne
  have hΦ_s : ∀ t ∈ Icc (0 : ℝ) T₀,
      HasDerivAt (fun s => Φ (c s, t)) (DΦ (x, t) (v, 0)) 0 := fun t ht => by
    have hpair : HasDerivWithinAt (fun s : ℝ => (c s, t)) (v, (0 : ℝ)) (Ioo (-δ) δ) 0 :=
      (hc_d.hasDerivWithinAt).prodMk (hasDerivWithinAt_const 0 _ t)
    have hmaps : MapsTo (fun s : ℝ => (c s, t)) (Ioo (-δ) δ) (Metric.sphere 0 R ×ˢ Icc 0 T₀) :=
      fun s hs => ⟨hc_sph s hs, ht⟩
    have hfd : HasFDerivWithinAt Φ (DΦ (x, t)) (Metric.sphere 0 R ×ˢ Icc 0 T₀) (c 0, t) := by
      simpa [hc0] using hExp.hasFDeriv_Φ (x, t) ⟨hx, ht⟩
    have hcomp : HasDerivWithinAt (fun s => Φ (c s, t)) (DΦ (x, t) (v, 0)) (Ioo (-δ) δ) 0 := by
      simpa [Function.comp_def] using hfd.comp_hasDerivWithinAt (0 : ℝ) hpair hmaps
    exact hcomp.hasDerivAt (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ)
  have hΦ_ts : ∀ t ∈ Icc (0 : ℝ) T₀,
      HasDerivAt (fun s => Φ_t (c s) t) (DΦ_t (x, t) (v, 0)) 0 := fun t ht => by
    have hpair : HasDerivWithinAt (fun s : ℝ => (c s, t)) (v, (0 : ℝ)) (Ioo (-δ) δ) 0 :=
      (hc_d.hasDerivWithinAt).prodMk (hasDerivWithinAt_const 0 _ t)
    have hmaps : MapsTo (fun s : ℝ => (c s, t)) (Ioo (-δ) δ) (Metric.sphere 0 R ×ˢ Icc 0 T₀) :=
      fun s hs => ⟨hc_sph s hs, ht⟩
    have hfd : HasFDerivWithinAt (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => Φ_t q.1 q.2)
        (DΦ_t (x, t)) (Metric.sphere 0 R ×ˢ Icc 0 T₀) (c 0, t) := by
      simpa [hc0] using hExp.hasFDeriv_Φ_t (x, t) ⟨hx, ht⟩
    have hcomp : HasDerivWithinAt (fun s => Φ_t (c s) t) (DΦ_t (x, t) (v, 0)) (Ioo (-δ) δ) 0 := by
      simpa [Function.comp_def] using hfd.comp_hasDerivWithinAt (0 : ℝ) hpair hmaps
    exact hcomp.hasDerivAt (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ)
  have hDΦ0 : DΦ (x, 0) (v, 0) = v := by
    have h1 := hΦ_s 0 ⟨le_rfl, hT₀⟩
    have h2 : HasDerivAt (fun s => Φ (c s, 0)) v 0 :=
      hc_d.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ) fun s hs =>
          hExp.at_zero (c s) (hc_sph s hs))
    exact h1.unique h2
  have horth0 : g₁ (Φ (c 0, 0)) (Φ_t (c 0) 0) (DΦ (x, 0) (v, 0)) = 0 := by
    rw [hc0, hExp.at_zero x hx, hExp.init_normal x hx, hDΦ0]
    exact inwardUnitMetricNormal3D_orth hc₀ (hg₁_symm x hx_B) (hg₁_lo x hx_B) hv
  have hgauss := general_metric_semigeodesic_gauss_lemma_3D
    (Φ := fun s t => Φ (c s, t)) (Φ_t := fun s t => Φ_t (c s) t)
    (Φ_tt := fun s t => Φ_tt (c s) t)
    (η := fun t => DΦ (x, t) (v, 0)) (η' := fun t => DΦ_t (x, t) (v, 0))
    hT₀ hδ hg₁_symm hg₁_c hg₁_d (fun s hs => hExp.geo (c s) (hc_sph s hs))
    hunit (hExp.schwarz x hx v hv) hΦ_s hΦ_ts horth0
  intro t ht
  simpa [hc0] using hgauss t ht

/-- Outer-shell semigeodesic map `ψ_semi(z) = Φ(R • ‖z‖⁻¹ • z, ∫_{‖z‖}^R n(s) ds)`. -/
noncomputable def semigeodesicMap3D (n : ℝ → ℝ) (R : ℝ)
    (Φ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  Φ (sphereProj3D R z, radialTravelTime n R ‖z‖)

/-- Exact Fréchet derivative of `semigeodesicMap3D n R Φ` on `outerShell3D a R`. -/
noncomputable def semigeodesicMapDeriv3D (n : ℝ → ℝ) (R : ℝ)
    (DΦ : EuclideanSpace ℝ (Fin 3) × ℝ →
      (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (DΦ (sphereProj3D R z, radialTravelTime n R ‖z‖)).comp
    ((sphereProj3DDeriv R z).prod ((-n ‖z‖) • innerSL ℝ (‖z‖⁻¹ • z)))

/-- **Exact Zero-Residual Nonlinear Semigeodesic Radial Gauge on `outerShell3D a R`:**
`semigeodesicMap3D n R Φ` is `C¹` on `outerShell3D a R`, fixes `S²_R` pointwise, and pulls `g₁`
into exact zero-residual radial gauge `pullbackMetric ψ_semi Dψ_semi g₁ z z w =`
`conformalMetric n z z w`
for every `z ∈ outerShell3D a R` and every `w ∈ ℝ³`. -/
theorem semigeodesic_exact_radial_gauge_3D {n : ℝ → ℝ} {a R c₀ : ℝ}
    {g₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Φ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {DΦ : EuclideanSpace ℝ (Fin 3) × ℝ →
      (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {Φ_t Φ_tt : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {DΦ_t : EuclideanSpace ℝ (Fin 3) × ℝ →
      (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (ha : 0 < a) (haR : a < R) (hc₀ : 0 < c₀)
    (hn_c : ContinuousOn n (Icc a R))
    (hn_pos : ∀ r ∈ Icc a R, 0 < n r)
    (hg₁_symm : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g₁ z u w = g₁ z w u)
    (hg₁_lo : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g₁ z w w)
    (hg₁_c : ContinuousOn g₁ (Metric.closedBall 0 R))
    (hg₁_d : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun p => g₁ p u w) (Dg₁ z u w) (Metric.closedBall 0 R) z)
    (hExp : IsBoundaryNormalExpMap3D g₁ Dg₁ R (radialTravelTime n R a) Φ DΦ Φ_t Φ_tt DΦ_t) :
    (∀ z ∈ outerShell3D a R,
      HasFDerivWithinAt (semigeodesicMap3D n R Φ) (semigeodesicMapDeriv3D n R DΦ z)
        (outerShell3D a R) z) ∧
    ContinuousOn (semigeodesicMapDeriv3D n R DΦ) (outerShell3D a R) ∧
    (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, semigeodesicMap3D n R Φ x = x) ∧
    (∀ z ∈ outerShell3D a R, ∀ w : EuclideanSpace ℝ (Fin 3),
      pullbackMetric (semigeodesicMap3D n R Φ) (semigeodesicMapDeriv3D n R DΦ) g₁ z z w =
        conformalMetric n z z w) := by
  have hR : 0 < R := ha.trans haR
  set T₀ := radialTravelTime n R a
  have hT₀ : 0 ≤ T₀ :=
    (radialTravelTime_mem_Icc hn_c (fun r hr => (hn_pos r hr).le) ⟨le_rfl, haR.le⟩).1
  have hmaps : MapsTo (fun z : EuclideanSpace ℝ (Fin 3) =>
      (sphereProj3D R z, radialTravelTime n R ‖z‖))
      (outerShell3D a R) (Metric.sphere 0 R ×ˢ Icc 0 T₀) := fun z hz =>
    ⟨sphereProj3D_mem_sphere hR (norm_pos_iff.1 (lt_of_lt_of_le ha hz.1)),
      radialTravelTime_mem_Icc hn_c (fun r hr => (hn_pos r hr).le) hz⟩
  have hτ_d : ∀ z ∈ outerShell3D a R,
      HasFDerivWithinAt (fun p : EuclideanSpace ℝ (Fin 3) => radialTravelTime n R ‖p‖)
        ((-n ‖z‖) • innerSL ℝ (‖z‖⁻¹ • z)) (outerShell3D a R) z := fun z hz => by
    have hz_ne : z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le ha hz.1)
    exact (radialTravelTime_hasDerivWithinAt haR.le hn_c hz).comp_hasFDerivWithinAt z
      (hasFDerivAt_norm_unit hz_ne).hasFDerivWithinAt (fun p hp => hp)
  have hψ_d : ∀ z ∈ outerShell3D a R,
      HasFDerivWithinAt (semigeodesicMap3D n R Φ) (semigeodesicMapDeriv3D n R DΦ z)
        (outerShell3D a R) z := fun z hz => by
    have hz_ne : z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le ha hz.1)
    have hpair := (sphereProj3D_hasFDerivAt (R := R) hz_ne).hasFDerivWithinAt.prodMk (hτ_d z hz)
    exact (hExp.hasFDeriv_Φ _ (hmaps hz)).comp z hpair hmaps
  have hDψ_c : ContinuousOn (semigeodesicMapDeriv3D n R DΦ) (outerShell3D a R) := by
    have hproj_c : ContinuousOn (sphereProj3D R) (outerShell3D a R) := by
      have hn_ne : ∀ z ∈ outerShell3D a R, ‖z‖ ≠ 0 := fun z hz =>
        (lt_of_lt_of_le ha hz.1).ne'
      exact (continuousOn_const (c := R)).smul
        ((continuous_norm.continuousOn.inv₀ hn_ne).smul continuousOn_id)
    have hτ_c : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 3) => radialTravelTime n R ‖z‖)
        (outerShell3D a R) := fun z hz => (hτ_d z hz).continuousWithinAt
    have hDΦ_c : ContinuousOn
        (fun z : EuclideanSpace ℝ (Fin 3) =>
          DΦ (sphereProj3D R z, radialTravelTime n R ‖z‖))
        (outerShell3D a R) :=
      hExp.cont_DΦ.comp (hproj_c.prodMk hτ_c) hmaps
    have hDτ_c : ContinuousOn
        (fun z : EuclideanSpace ℝ (Fin 3) => (-n ‖z‖) • innerSL ℝ (‖z‖⁻¹ • z))
        (outerShell3D a R) := by
      have hn_ne : ∀ z ∈ outerShell3D a R, ‖z‖ ≠ 0 := fun z hz =>
        (lt_of_lt_of_le ha hz.1).ne'
      have hnc : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 3) => -n ‖z‖) (outerShell3D a R) :=
        (hn_c.comp continuous_norm.continuousOn fun z hz => hz).neg
      have hunit_c : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 3) => ‖z‖⁻¹ • z)
          (outerShell3D a R) :=
        (continuous_norm.continuousOn.inv₀ hn_ne).smul continuousOn_id
      exact clm_continuousOn_smul hnc ((innerSL ℝ).continuous.comp_continuousOn hunit_c)
    have hprod_eq : ∀ z : EuclideanSpace ℝ (Fin 3),
        (sphereProj3DDeriv R z).prod ((-n ‖z‖) • innerSL ℝ (‖z‖⁻¹ • z)) =
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).comp (sphereProj3DDeriv R z) +
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).comp
            ((-n ‖z‖) • innerSL ℝ (‖z‖⁻¹ • z)) := fun z => by
      ext v <;> simp
    have hprod_c' : ContinuousOn
        (fun z : EuclideanSpace ℝ (Fin 3) =>
          (sphereProj3DDeriv R z).prod ((-n ‖z‖) • innerSL ℝ (‖z‖⁻¹ • z)))
        (outerShell3D a R) := by
      have hA : ContinuousOn
          (fun z : EuclideanSpace ℝ (Fin 3) =>
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).comp
              (sphereProj3DDeriv R z))
          (outerShell3D a R) :=
        continuousOn_const.clm_comp (sphereProj3DDeriv_continuousOn ha)
      have hB : ContinuousOn
          (fun z : EuclideanSpace ℝ (Fin 3) =>
            (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).comp
              ((-n ‖z‖) • innerSL ℝ (‖z‖⁻¹ • z)))
          (outerShell3D a R) :=
        continuousOn_const.clm_comp hDτ_c
      exact (hA.add hB).congr fun z _ => hprod_eq z
    exact hDΦ_c.clm_comp hprod_c'
  have hbdry : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      semigeodesicMap3D n R Φ x = x := fun x hx => by
    have hn : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    simp only [semigeodesicMap3D, sphereProj3D_of_sphere hR hx, hn, radialTravelTime_at_R,
      hExp.at_zero x hx]
  refine ⟨hψ_d, hDψ_c, hbdry, fun z hz w => ?_⟩
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le ha hz.1
  have hz_ne : z ≠ 0 := norm_pos_iff.1 hz_pos
  set x := sphereProj3D R z
  set t := radialTravelTime n R ‖z‖
  have hx_sph : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := (hmaps hz).1
  have ht_Icc : t ∈ Icc (0 : ℝ) T₀ := (hmaps hz).2
  have hDz_z : semigeodesicMapDeriv3D n R DΦ z z = (-n ‖z‖ * ‖z‖) • Φ_t x t := by
    simp only [semigeodesicMapDeriv3D, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, sphereProj3DDeriv_apply_self hz_ne,
      smul_apply, innerSL_apply_apply, inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq, smul_eq_mul]
    have hval : -n ‖z‖ * (‖z‖⁻¹ * ‖z‖ ^ 2) = -n ‖z‖ * ‖z‖ := by
      field_simp [hz_pos.ne']
    rw [hval, hExp.vel_eq x hx_sph t ht_Icc, ← map_smul]
    congr 1
    ext <;> simp
  -- Decompose `w = c • z + u` with `⟨u, z⟩ = 0`
  let c : ℝ := ‖z‖⁻¹ ^ 2 * inner ℝ z w
  let u : EuclideanSpace ℝ (Fin 3) := w - c • z
  have hu_orth_z : inner ℝ u z = 0 := by
    dsimp only [u, c]
    rw [inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
      real_inner_comm w z]
    field_simp [hz_pos.ne']; ring
  have hu_orth_x : inner ℝ ((R * ‖z‖⁻¹) • u) x = 0 := by
    simp only [x, sphereProj3D, inner_smul_left, inner_smul_right, conj_trivial, hu_orth_z,
      mul_zero]
  have hDz_u : semigeodesicMapDeriv3D n R DΦ z u = DΦ (x, t) ((R * ‖z‖⁻¹) • u, 0) := by
    simp only [semigeodesicMapDeriv3D, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, sphereProj3DDeriv_apply_orth hu_orth_z,
      smul_apply, innerSL_apply_apply, inner_smul_left, conj_trivial, smul_eq_mul, x, t]
    rw [← real_inner_comm z u, hu_orth_z, mul_zero, mul_zero]
  have hw_decomp : w = c • z + u := by simp [u]
  have hspeed1 : g₁ (Φ (x, t)) (Φ_t x t) (Φ_t x t) = 1 := by
    rw [(hExp.geo x hx_sph).speed_const hT₀ hg₁_symm hg₁_c hg₁_d t ht_Icc,
      hExp.at_zero x hx_sph, hExp.init_normal x hx_sph]
    have hx_B : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R :=
      Metric.sphere_subset_closedBall hx_sph
    have hx_ne : x ≠ 0 := norm_pos_iff.1 (by
      simpa [Metric.mem_sphere, dist_zero_right] using hx_sph |> fun h => hR.trans_eq h.symm)
    exact inwardUnitMetricNormal3D_unit hc₀ (hg₁_symm x hx_B) (hg₁_lo x hx_B) hx_ne
  have horth_u : g₁ (Φ (x, t)) (Φ_t x t) (DΦ (x, t) ((R * ‖z‖⁻¹) • u, 0)) = 0 :=
    boundaryNormalExpMap_gauss_orth_3D hR hT₀ hc₀ hg₁_symm hg₁_lo hg₁_c hg₁_d hExp
      hx_sph hu_orth_x t ht_Icc
  rw [pullbackMetric_apply, hw_decomp, map_add, map_smul, map_add, map_smul, hDz_z, hDz_u]
  simp only [semigeodesicMap3D, x, t, map_smul, smul_apply, smul_eq_mul,
    hspeed1, horth_u, mul_one, mul_zero, add_zero, conformalMetric_apply]
  rw [← hw_decomp]
  dsimp only [c]
  field_simp [hz_pos.ne']

/-- **Global `C¹` Outer-Shell Exact Semigeodesic Gauge Map (`NC-2b` Main Theorem):**
gluing `semigeodesicMap3D n R Φ` smoothly to `id` on `closedBall 0 (r₀ / 2)` via
`smoothRadialStepCutoff (r₀ / 2) r₀` and `closedBall_banach_diffeo_3D` produces maps
`(ψ, ψInv, Dψ)` on `Metric.closedBall 0 R` such that:
1. fixes the boundary sphere `S²_R` pointwise;
2. fixes the inner core `closedBall 0 (r₀ / 2)` pointwise (zero assumptions on any trapping core);
3. preserves `riemBdryDist` identically; and
4. puts `g₁` into **EXACT ZERO-RESIDUAL nonlinear radial gauge**
   `(pullbackMetric ψ Dψ g₁ z - conformalMetric n z) z w = 0` on ALL of `outerShell3D r₀ R`.

Despite the name, the conclusion does not say that `ψ` is a diffeomorphism: it never asks that
`ψ` be injective or that `ψ ∘ ψInv = id`, and it constrains `ψInv` only to fix `S²_R` and the core
ball (`ψInv := id` meets those clauses). The boundary-normal exponential map is assumed
(`hExp : IsBoundaryNormalExpMap3D …`), not built, and so is the near-identity bound `hDF_shell`. -/
theorem exists_exact_outer_shell_semigeodesic_diffeo_3D {n : ℝ → ℝ} {r₀ R c₀ θ : ℝ}
    {g₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Φ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {DΦ : EuclideanSpace ℝ (Fin 3) × ℝ →
      (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {Φ_t Φ_tt : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {DΦ_t : EuclideanSpace ℝ (Fin 3) × ℝ →
      (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hc₀ : 0 < c₀)
    (hθ_nn : 0 ≤ θ) (hθ_lt : θ < 1)
    (hn_c : ContinuousOn n (Icc (r₀ / 2) R))
    (hn_pos : ∀ r ∈ Icc (r₀ / 2) R, 0 < n r)
    (hg₁_symm : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g₁ z u w = g₁ z w u)
    (hg₁_lo : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g₁ z w w)
    (hg₁_c : ContinuousOn g₁ (Metric.closedBall 0 R))
    (hg₁_d : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun p => g₁ p u w) (Dg₁ z u w) (Metric.closedBall 0 R) z)
    (hExp : IsBoundaryNormalExpMap3D g₁ Dg₁ R (radialTravelTime n R (r₀ / 2))
      Φ DΦ Φ_t Φ_tt DΦ_t)
    (hDF_shell : ∀ z ∈ outerShell3D (r₀ / 2) R,
      ‖smoothRadialStepCutoff (r₀ / 2) r₀ ‖z‖ •
          (semigeodesicMapDeriv3D n R DΦ z -
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) +
        (smoothRadialStepCutoffDeriv (r₀ / 2) r₀ ‖z‖ •
          innerSL ℝ (‖z‖⁻¹ • z)).smulRight (semigeodesicMap3D n R Φ z - z)‖ ≤ θ) :
    ∃ (ψ ψInv : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Dψ : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        ψ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ∧
        HasFDerivWithinAt ψ (Dψ z) (Metric.closedBall 0 R) z) ∧
      ContinuousOn Dψ (Metric.closedBall 0 R) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, ψ x = x ∧ ψInv x = x) ∧
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / 2),
        ψ z = z ∧ ψInv z = z) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
          riemBdryDist (pullbackMetric ψ Dψ g₁) R x y = riemBdryDist g₁ R x y) ∧
      (∀ z ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3),
        (pullbackMetric ψ Dψ g₁ z - conformalMetric n z) z w = 0) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let B := Metric.closedBall (0 : E3) R
  let Ω := outerShell3D (r₀ / 2) R
  have hhalf_pos : 0 < r₀ / 2 := half_pos hr₀
  have hhalf_lt : r₀ / 2 < r₀ := half_lt_self hr₀
  have hhalf_R : r₀ / 2 < R := hhalf_lt.trans hr₀R
  have hR : 0 < R := hr₀.trans hr₀R
  obtain ⟨hsemi_d, hDsemi_c, hsemi_bdry, hsemi_gauge⟩ :=
    semigeodesic_exact_radial_gauge_3D hhalf_pos hhalf_R hc₀ hn_c hn_pos
      hg₁_symm hg₁_lo hg₁_c hg₁_d hExp
  let η : ℝ → ℝ := smoothRadialStepCutoff (r₀ / 2) r₀
  let η' : ℝ → ℝ := smoothRadialStepCutoffDeriv (r₀ / 2) r₀
  let u : E3 → E3 := fun z => semigeodesicMap3D n R Φ z - z
  let Du : E3 → E3 →L[ℝ] E3 := fun z =>
    semigeodesicMapDeriv3D n R DΦ z - ContinuousLinearMap.id ℝ E3
  let F : E3 → E3 := fun z => η ‖z‖ • u z
  let DF : E3 → E3 →L[ℝ] E3 := fun z =>
    if ‖z‖ ≤ r₀ / 2 then 0 else
      η ‖z‖ • Du z + (η' ‖z‖ • innerSL ℝ (‖z‖⁻¹ • z)).smulRight (u z)
  have hu_d_Ω : ∀ z ∈ Ω, HasFDerivWithinAt u (Du z) Ω z := fun z hz =>
    (hsemi_d z hz).sub (hasFDerivWithinAt_id z Ω)
  have hu_c_Ω : ContinuousOn u Ω := fun z hz => (hu_d_Ω z hz).continuousWithinAt
  have hDu_c_Ω : ContinuousOn Du Ω := hDsemi_c.sub continuousOn_const
  have hF_zero_core : ∀ z : E3, ‖z‖ ≤ r₀ / 2 → F z = 0 := fun z hz => by
    simp only [F, η, smoothRadialStepCutoff_of_le hz, zero_smul]
  have hF_bdry : ∀ x ∈ Metric.sphere (0 : E3) R, F x = 0 := fun x hx => by
    simp only [F, u, hsemi_bdry x hx, sub_self, smul_zero]
  have hF_d : ∀ z ∈ B, HasFDerivWithinAt F (DF z) B z := by
    intro z hz
    have hzR : ‖z‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hz
    rcases lt_trichotomy ‖z‖ (r₀ / 2) with hlt | heq | hgt
    · rw [show DF z = 0 by simp [DF, hlt.le]]
      have hopen : {p : E3 | ‖p‖ < r₀ / 2} ∈ 𝓝 z :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds hlt
      exact (hasFDerivWithinAt_const (0 : E3) z B).congr_of_eventuallyEq
        (Filter.eventually_of_mem (nhdsWithin_le_nhds hopen) fun p hp =>
          hF_zero_core p (le_of_lt hp))
        (hF_zero_core z hlt.le)
    · rw [show DF z = 0 by simp [DF, heq.le]]
      have hz_Ω : z ∈ Ω := ⟨heq.ge, hzR⟩
      have hz_ne : z ≠ 0 := norm_pos_iff.1 (by linarith)
      have hη_d : HasFDerivWithinAt (fun p : E3 => η ‖p‖) (0 : E3 →L[ℝ] ℝ) Ω z := by
        have h1 := (smoothRadialStepCutoff_hasDerivAt hhalf_lt ‖z‖).comp_hasFDerivAt z
          (hasFDerivAt_norm_unit hz_ne)
        rw [smoothRadialStepCutoffDeriv_of_le heq.le, zero_smul] at h1
        exact h1.hasFDerivWithinAt
      have hF_Ω : HasFDerivWithinAt F (0 : E3 →L[ℝ] E3) Ω z := by
        have hsm := hη_d.smul (hu_d_Ω z hz_Ω)
        dsimp only [η] at hsm
        rw [smoothRadialStepCutoff_of_le heq.le, zero_smul, ContinuousLinearMap.zero_smulRight,
          add_zero] at hsm
        exact hsm
      have hF_in : HasFDerivWithinAt F (0 : E3 →L[ℝ] E3) (Metric.closedBall 0 (r₀ / 2)) z :=
        (hasFDerivWithinAt_const (0 : E3) z _).congr
          (fun p hp => hF_zero_core p (by simpa [Metric.mem_closedBall, dist_zero_right] using hp))
          (hF_zero_core z heq.le)
      have hunion := hF_in.union hF_Ω
      have hcov : B ⊆ Metric.closedBall (0 : E3) (r₀ / 2) ∪ Ω := fun p hp => by
        have hpR : ‖p‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hp
        by_cases hle : ‖p‖ ≤ r₀ / 2
        · exact Or.inl (by simpa [Metric.mem_closedBall, dist_zero_right] using hle)
        · exact Or.inr ⟨le_of_not_ge hle, hpR⟩
      exact hunion.mono hcov
    · rw [show DF z = η ‖z‖ • Du z + (η' ‖z‖ • innerSL ℝ (‖z‖⁻¹ • z)).smulRight (u z) by
        simp [DF, not_le.2 hgt]]
      have hz_Ω : z ∈ Ω := ⟨hgt.le, hzR⟩
      have hz_ne : z ≠ 0 := norm_pos_iff.1 (by linarith)
      have hη_d : HasFDerivWithinAt (fun p : E3 => η ‖p‖)
          (η' ‖z‖ • innerSL ℝ (‖z‖⁻¹ • z)) Ω z :=
        ((smoothRadialStepCutoff_hasDerivAt hhalf_lt ‖z‖).comp_hasFDerivAt z
          (hasFDerivAt_norm_unit hz_ne)).hasFDerivWithinAt
      have hF_Ω := hη_d.smul (hu_d_Ω z hz_Ω)
      have hnhds : Ω ∈ 𝓝[B] z := by
        refine mem_nhdsWithin.2 ⟨{p : E3 | r₀ / 2 < ‖p‖},
          isOpen_lt continuous_const continuous_norm, hgt, fun p hp => ?_⟩
        exact ⟨le_of_lt hp.1, by simpa [B, Metric.mem_closedBall, dist_zero_right] using hp.2⟩
      exact hF_Ω.mono_of_mem_nhdsWithin hnhds
  have hDF_c : ContinuousOn DF B := by
    let DF_expr : E3 → E3 →L[ℝ] E3 := fun z =>
      η ‖z‖ • Du z + (η' ‖z‖ • innerSL ℝ (‖z‖⁻¹ • z)).smulRight (u z)
    have hη_c : Continuous (fun z : E3 => η ‖z‖) :=
      (continuous_iff_continuousAt.2 fun r =>
        (smoothRadialStepCutoff_hasDerivAt hhalf_lt r).continuousAt).comp continuous_norm
    have hη'_c : Continuous (fun z : E3 => η' ‖z‖) :=
      (smoothRadialStepCutoffDeriv_continuous hhalf_lt).comp continuous_norm
    have hunit_c : ContinuousOn (fun z : E3 => ‖z‖⁻¹ • z) Ω :=
      ((continuous_norm.continuousOn (s := Ω)).inv₀ fun z hz =>
        (lt_of_lt_of_le hhalf_pos hz.1).ne').smul continuousOn_id
    have hDF_expr_c : ContinuousOn DF_expr Ω :=
      (clm_continuousOn_smul hη_c.continuousOn hDu_c_Ω).add
        (clm_continuousOn_smulRight
          (clm_continuousOn_smul hη'_c.continuousOn
            ((innerSL ℝ).continuous.comp_continuousOn hunit_c))
          hu_c_Ω)
    have hDF_on_Ω : ∀ z ∈ Ω, DF z = DF_expr z := fun z hz => by
      by_cases hle : ‖z‖ ≤ r₀ / 2
      · have heq : ‖z‖ = r₀ / 2 := le_antisymm hle hz.1
        dsimp only [DF, DF_expr]
        rw [ite_eq_left hle, heq]
        simp only [η, η', smoothRadialStepCutoff_of_le le_rfl,
          smoothRadialStepCutoffDeriv_of_le le_rfl, zero_smul,
          ContinuousLinearMap.zero_smulRight, add_zero]
        exact (zero_smul ℝ (Du z)).symm
      · simp only [DF, DF_expr, hle, ↓reduceIte]
    have hDF_c_Ω : ContinuousOn DF Ω := hDF_expr_c.congr hDF_on_Ω
    intro z hz
    have hzR : ‖z‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hz
    rcases lt_trichotomy ‖z‖ (r₀ / 2) with hlt | heq | hgt
    · have hopen : {p : E3 | ‖p‖ < r₀ / 2} ∈ 𝓝 z :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds hlt
      exact (continuousWithinAt_const (b := (0 : E3 →L[ℝ] E3))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (nhdsWithin_le_nhds hopen) fun p hp => by
          have hp_lt : ‖p‖ < r₀ / 2 := hp
          simp [DF, hp_lt.le])
        (by simp [DF, hlt.le])
    · have h1 : ContinuousWithinAt DF (Metric.closedBall 0 (r₀ / 2)) z :=
        (continuousWithinAt_const (b := (0 : E3 →L[ℝ] E3))).congr
          (fun p hp => by
            have : ‖p‖ ≤ r₀ / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
            simp [DF, this])
          (by simp [DF, heq.le])
      have h2 : ContinuousWithinAt DF Ω z := hDF_c_Ω z ⟨heq.ge, hzR⟩
      have hcov : B ⊆ Metric.closedBall (0 : E3) (r₀ / 2) ∪ Ω := fun p hp => by
        have hpR : ‖p‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hp
        by_cases hle : ‖p‖ ≤ r₀ / 2
        · exact Or.inl (by simpa [Metric.mem_closedBall, dist_zero_right] using hle)
        · exact Or.inr ⟨le_of_not_ge hle, hpR⟩
      exact (h1.union h2).mono hcov
    · have hnhds : Ω ∈ 𝓝[B] z := by
        refine mem_nhdsWithin.2 ⟨{p : E3 | r₀ / 2 < ‖p‖},
          isOpen_lt continuous_const continuous_norm, hgt, fun p hp => ?_⟩
        exact ⟨le_of_lt hp.1, by simpa [B, Metric.mem_closedBall, dist_zero_right] using hp.2⟩
      exact (hDF_c_Ω z ⟨hgt.le, hzR⟩).mono_of_mem_nhdsWithin hnhds
  have hDF_bd : ∀ z ∈ B, ‖DF z‖ ≤ θ := fun z hz => by
    by_cases hle : ‖z‖ ≤ r₀ / 2
    · rw [show DF z = 0 by simp [DF, hle], norm_zero]; exact hθ_nn
    · rw [show DF z = η ‖z‖ • Du z + (η' ‖z‖ • innerSL ℝ (‖z‖⁻¹ • z)).smulRight (u z) by
        simp [DF, hle]]
      exact hDF_shell z ⟨le_of_not_ge hle,
        by simpa [B, Metric.mem_closedBall, dist_zero_right] using hz⟩
  obtain ⟨ψInv, DψInv, hmaps, hmapsInv, hψ_d, hψInv_d, hDψ_c, hDψInv_c, hcomp, _, hDcomp,
    hbdry, hbdryInv, hcore⟩ :=
    closedBall_banach_diffeo_3D hR hθ_nn hθ_lt hF_d hDF_c hDF_bd hF_bdry
  refine ⟨fun z => z + F z, ψInv, fun z => ContinuousLinearMap.id ℝ E3 + DF z,
    fun z hz => ⟨hmaps z hz, hψ_d z hz⟩, hDψ_c,
    fun x hx => ⟨hbdry x hx, hbdryInv x hx⟩,
    fun z hz => by
      have hz_le : ‖z‖ ≤ r₀ / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      exact hcore z (by simp only [Metric.mem_closedBall, dist_zero_right]; linarith)
        (hF_zero_core z hz_le),
    fun x hx y hy =>
      riemBdryDist_diffeo_invariant (fun z => z + F z) ψInv
        (fun z => ContinuousLinearMap.id ℝ E3 + DF z) DψInv g₁
        hmaps hmapsInv hψ_d hψInv_d hDψ_c hDψInv_c hcomp
        (fun z hz v => by simpa using congrArg (fun L => L v) (hDcomp z hz))
        hbdry hbdryInv hx hy, ?_⟩
  intro z hz w
  have hz_gt : ¬ (‖z‖ ≤ r₀ / 2) := by linarith [hz.1]
  have hη1 : η ‖z‖ = 1 := smoothRadialStepCutoff_of_ge hhalf_lt hz.1
  have hη'0 : η' ‖z‖ = 0 := smoothRadialStepCutoffDeriv_of_ge hhalf_lt hz.1
  have hψz : z + F z = semigeodesicMap3D n R Φ z := by
    simp only [F, u, hη1, one_smul, add_sub_cancel]
  have hDψz : ContinuousLinearMap.id ℝ E3 + DF z = semigeodesicMapDeriv3D n R DΦ z := by
    simp only [DF, Du, hz_gt, ↓reduceIte, hη1, hη'0, one_smul, zero_smul,
      ContinuousLinearMap.zero_smulRight, add_zero, add_sub_cancel]
  have hz_Ω : z ∈ outerShell3D (r₀ / 2) R := ⟨by linarith [hz.1], hz.2⟩
  simp only [sub_apply, pullbackMetric_apply, hψz, hDψz]
  have hmatch := hsemi_gauge z hz_Ω w
  rw [pullbackMetric_apply] at hmatch
  rw [hmatch, sub_self]

/-- **Fusion with `NC-1` (`outer_shell_semigeodesic_exact_gauge_fusion_3D`):**
if `g₁` has the same boundary distance function as `conformalMetric n` on `S²_R` and admits a
boundary-normal exponential map satisfying the shell contraction bound, then the pushed-forward
metric `g̃₁ = pullbackMetric ψ Dψ g₁` preserves `riemBdryDist`, matches `conformalMetric n`
identically on ALL 6 components at every boundary point `x ∈ S²_R`, and has **EXACT ZERO radial
component** `(g̃₁ z - conformalMetric n z) z w = 0` on ALL of `outerShell3D r₀ R`! -/
theorem outer_shell_semigeodesic_exact_gauge_fusion_3D {n : ℝ → ℝ} {r₀ R c₀ θ : ℝ}
    {g₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Φ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {DΦ : EuclideanSpace ℝ (Fin 3) × ℝ →
      (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {Φ_t Φ_tt : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {DΦ_t : EuclideanSpace ℝ (Fin 3) × ℝ →
      (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hc₀ : 0 < c₀)
    (hθ_nn : 0 ≤ θ) (hθ_lt : θ < 1)
    (hn_c : ContinuousOn n (Icc 0 R))
    (hn_pos : ∀ r ∈ Icc 0 R, 0 < n r)
    (hg₁_symm : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g₁ z u w = g₁ z w u)
    (hg₁_lo : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g₁ z w w)
    (hg₁_c : ContinuousOn g₁ (Metric.closedBall 0 R))
    (hg₁_d : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun p => g₁ p u w) (Dg₁ z u w) (Metric.closedBall 0 R) z)
    (hExp : IsBoundaryNormalExpMap3D g₁ Dg₁ R (radialTravelTime n R (r₀ / 2))
      Φ DΦ Φ_t Φ_tt DΦ_t)
    (hDF_shell : ∀ z ∈ outerShell3D (r₀ / 2) R,
      ‖smoothRadialStepCutoff (r₀ / 2) r₀ ‖z‖ •
          (semigeodesicMapDeriv3D n R DΦ z -
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) +
        (smoothRadialStepCutoffDeriv (r₀ / 2) r₀ ‖z‖ •
          innerSL ℝ (‖z‖⁻¹ • z)).smulRight (semigeodesicMap3D n R Φ z - z)‖ ≤ θ)
    (heq_dist : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        riemBdryDist g₁ R x y = riemBdryDist (conformalMetric n) R x y) :
    ∃ (ψ ψInv : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Dψ : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, ψ x = x ∧ ψInv x = x) ∧
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / 2),
        ψ z = z ∧ ψInv z = z) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
          riemBdryDist (pullbackMetric ψ Dψ g₁) R x y =
            riemBdryDist (conformalMetric n) R x y) ∧
      (∀ z ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3),
        (pullbackMetric ψ Dψ g₁ z - conformalMetric n z) z w = 0) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ u w : EuclideanSpace ℝ (Fin 3),
          pullbackMetric ψ Dψ g₁ x u w = conformalMetric n x u w) := by
  have hR : 0 < R := hr₀.trans hr₀R
  have hhalf_nn : 0 ≤ r₀ / 2 := (half_pos hr₀).le
  obtain ⟨ψ, ψInv, Dψ, hψ_inB, -, hbdry, hcore, hdist_inv, hrad_zero⟩ :=
    exists_exact_outer_shell_semigeodesic_diffeo_3D hr₀ hr₀R hc₀ hθ_nn hθ_lt
      (hn_c.mono (Icc_subset_Icc_left hhalf_nn))
      (fun r hr => hn_pos r ⟨hhalf_nn.trans hr.1, hr.2⟩)
      hg₁_symm hg₁_lo hg₁_c hg₁_d hExp hDF_shell
  refine ⟨ψ, ψInv, Dψ, hbdry, hcore,
    fun x hx y hy => by rw [hdist_inv x hx y hy, heq_dist x hx y hy],
    hrad_zero, ?_⟩
  -- On `S²_R`, radial-normal + radial-tangential match by `hrad_zero`, and tangential-tangential
  -- matches by `NC-1`'s `michel_nonconformal_boundary_tangential_determination_3D`!
  obtain ⟨r_min, hr_min, hcn_lo⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hR.le) hn_c
  set c_n := n r_min
  have hc_n_pos : 0 < c_n := hn_pos r_min hr_min
  -- Since `ψ|_{S²_R} = id`, `Dψ x v = v` for every spherical tangent vector `v ⊥ x`.
  have hDψ_tan : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ v : EuclideanSpace ℝ (Fin 3), inner ℝ v x = 0 → Dψ x v = v := by
    intro x hx v hv
    have hx_norm : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    have hx_ne : x ≠ 0 := norm_pos_iff.1 (by linarith)
    let δ : ℝ := R / (2 * (‖v‖ + 1))
    have hδ : 0 < δ := div_pos hR (by positivity)
    let c : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => sphereProj3D R (x + s • v)
    have hc_sph : ∀ s ∈ Ioo (-δ) δ, c s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R :=
      fun s hs => by
        refine sphereProj3D_mem_sphere hR (norm_pos_iff.1 ?_)
        have hs_abs : |s| < δ := abs_lt.2 hs
        have hsv : ‖s • v‖ < R / 2 := by
          rw [norm_smul, Real.norm_eq_abs]
          calc |s| * ‖v‖ ≤ |s| * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
            _ < (R / (2 * (‖v‖ + 1))) * (‖v‖ + 1) := mul_lt_mul_of_pos_right hs_abs (by positivity)
            _ = R / 2 := by field_simp [(by positivity : ‖v‖ + 1 ≠ 0)]
        have hlo : ‖x‖ - ‖s • v‖ ≤ ‖x + s • v‖ := by
          have htri := norm_add_le (x + s • v) (-(s • v))
          simp only [add_neg_cancel_right, norm_neg] at htri
          linarith
        linarith
    have hc0 : c 0 = x := by simp only [c, zero_smul, add_zero, sphereProj3D_of_sphere hR hx]
    have hc_d : HasDerivAt c v 0 := by
      have hlin : HasDerivAt (fun s : ℝ => x + s • v) v (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hsp : HasFDerivAt (sphereProj3D R) (sphereProj3DDeriv R x) (x + (0 : ℝ) • v) := by
        simpa [zero_smul, add_zero] using sphereProj3D_hasFDerivAt (R := R) hx_ne
      have hcomp := hsp.comp_hasDerivAt (0 : ℝ) hlin
      have hval : sphereProj3DDeriv R x v = v := by
        rw [sphereProj3DDeriv_apply_orth hv, hx_norm, mul_inv_cancel₀ hR.ne', one_smul]
      simpa [c, Function.comp_def, hval] using hcomp
    have hcomp1 : HasDerivAt (fun s => ψ (c s)) (Dψ x v) 0 := by
      have hfd : HasFDerivWithinAt ψ (Dψ x)
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) (c 0) := by
        simpa [hc0] using (hψ_inB x (Metric.sphere_subset_closedBall hx)).2
      have h1 : HasDerivWithinAt (fun s => ψ (c s)) (Dψ x v) (Ioo (-δ) δ) 0 := by
        simpa [Function.comp_def] using hfd.comp_hasDerivWithinAt (0 : ℝ)
          (hc_d.hasDerivWithinAt (s := Ioo (-δ) δ))
          (fun s hs => Metric.sphere_subset_closedBall (hc_sph s hs))
      exact h1.hasDerivAt (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ)
    have hcomp2 : HasDerivAt (fun s => ψ (c s)) v 0 :=
      hc_d.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ) fun s hs =>
          (hbdry (c s) (hc_sph s hs)).1)
    exact hcomp1.unique hcomp2
  have hg₀_symm : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), conformalMetric n z u w = conformalMetric n z w u :=
    fun z _ u w => by simp [conformalMetric_apply, real_inner_comm]
  set c_min := min c₀ (c_n ^ 2)
  have hc_min_pos : 0 < c_min := lt_min hc₀ (sq_pos_of_pos hc_n_pos)
  have hg₁_lo' : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ w : EuclideanSpace ℝ (Fin 3), c_min * ‖w‖ ^ 2 ≤ g₁ z w w := fun z hz w =>
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hg₁_lo z hz w)
  have hg₀_lo' : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ w : EuclideanSpace ℝ (Fin 3), c_min * ‖w‖ ^ 2 ≤ conformalMetric n z w w :=
    fun z hz w => by
      have hzI : ‖z‖ ∈ Icc 0 R := ⟨norm_nonneg z,
        by simpa [Metric.mem_closedBall, dist_zero_right] using hz⟩
      rw [conformalMetric_apply, real_inner_self_eq_norm_sq]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc_n_pos.le (hcn_lo hzI) 2) (sq_nonneg _))
  have hg₀_c : ContinuousOn (conformalMetric n)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) := by
    change ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin 3) =>
        ((n ‖z‖) ^ 2) • innerSL ℝ (E := EuclideanSpace ℝ (Fin 3)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)
    refine clm_continuousOn_smul ?_ continuousOn_const
    exact (hn_c.comp continuous_norm.continuousOn fun z hz =>
      ⟨norm_nonneg z, by simpa [Metric.mem_closedBall, dist_zero_right] using hz⟩).pow 2
  have htan_eq : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), inner ℝ u x = 0 → inner ℝ w x = 0 →
        g₁ x u w = conformalMetric n x u w := fun x hx =>
    michel_nonconformal_boundary_tangential_determination_3D hR hc_min_pos
      (by simpa [Metric.mem_sphere, dist_zero_right] using hx)
      hg₁_symm hg₀_symm hg₁_lo' hg₀_lo' hg₁_c hg₀_c
      ⟨1, one_pos, fun y hy _ => heq_dist x hx y hy⟩
  intro x hx u w
  have hx_norm : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hx_shell : x ∈ outerShell3D r₀ R := ⟨by linarith, hx_norm.le⟩
  have hpb_symm : ∀ a b : EuclideanSpace ℝ (Fin 3),
      pullbackMetric ψ Dψ g₁ x a b = pullbackMetric ψ Dψ g₁ x b a := fun a b => by
    simp only [pullbackMetric_apply, (hbdry x hx).1]
    exact hg₁_symm x (Metric.sphere_subset_closedBall hx) (Dψ x a) (Dψ x b)
  have hrad : ∀ v : EuclideanSpace ℝ (Fin 3),
      pullbackMetric ψ Dψ g₁ x x v = conformalMetric n x x v := fun v => by
    have h0 := hrad_zero x hx_shell v
    simp only [sub_apply] at h0
    linarith
  let cu : ℝ := R⁻¹ ^ 2 * inner ℝ u x
  let cw : ℝ := R⁻¹ ^ 2 * inner ℝ w x
  let u_t : EuclideanSpace ℝ (Fin 3) := u - cu • x
  let w_t : EuclideanSpace ℝ (Fin 3) := w - cw • x
  have hut : inner ℝ u_t x = 0 := by
    dsimp only [u_t, cu]
    rw [inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hx_norm]
    field_simp [hR.ne']; ring
  have hwt : inner ℝ w_t x = 0 := by
    dsimp only [w_t, cw]
    rw [inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hx_norm]
    field_simp [hR.ne']; ring
  have htan_pb : pullbackMetric ψ Dψ g₁ x u_t w_t = conformalMetric n x u_t w_t := by
    rw [pullbackMetric_apply, (hbdry x hx).1, hDψ_tan x hx u_t hut, hDψ_tan x hx w_t hwt]
    exact htan_eq x hx u_t w_t hut hwt
  have hu_eq : u = cu • x + u_t := by simp [u_t]
  have hw_eq : w = cw • x + w_t := by simp [w_t]
  rw [hu_eq, hw_eq]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, hrad, htan_pb]
  have hsym_ut : pullbackMetric ψ Dψ g₁ x u_t x = conformalMetric n x u_t x := by
    rw [hpb_symm u_t x, hrad u_t, hg₀_symm x (Metric.sphere_subset_closedBall hx)]
  rw [hsym_ut]

/-! ## Section 4: Unconditional Non-Conformal `quadIndex 1 10` Witness -/

/-- Radial speed factor `a_ε(r) = √((1 + 10 r²)² + ε r²)` of the non-conformal 6-component metric
`g_ε(z) = (1 + 10 ‖z‖²)² I + ε (z·dx) ⊗ (z·dx)`. -/
noncomputable def quadRadSpeed (ε r : ℝ) : ℝ :=
  √((quadIndex 1 10 r) ^ 2 + ε * r ^ 2)

/-- Exact radial optical distance `S_ε(r) = ∫_r^1 a_ε(s) ds` from radius `r` to `S²_1`. -/
noncomputable def quadRadOpticalDist (ε r : ℝ) : ℝ :=
  ∫ s in r..(1 : ℝ), quadRadSpeed ε s

private lemma quadRadOpticalDist_inv_c2 {ε : ℝ} (hε : |ε| ≤ 1 / 4) :
    let n := quadIndex 1 10
    let T₀ := radialTravelTime n 1 (1 / 4)
    let a' : ℝ → ℝ := fun r => (20 * r * n r + ε * r) / quadRadSpeed ε r
    ∃ ρ_ext : ℝ → ℝ,
      let ρ' : ℝ → ℝ := fun t => -(quadRadSpeed ε (ρ_ext t))⁻¹
      let ρ'' : ℝ → ℝ := fun t => -(a' (ρ_ext t)) / (quadRadSpeed ε (ρ_ext t)) ^ 3
      (∀ r : ℝ, |quadRadSpeed ε r - n r| ≤ |ε| / 15) ∧
      (∀ r : ℝ, 59 / 60 ≤ quadRadSpeed ε r) ∧
      (∀ r : ℝ, 0 < (n r) ^ 2 + ε * r ^ 2) ∧
      (∀ r ∈ Icc (0 : ℝ) 1,
        |quadRadOpticalDist ε r - radialTravelTime n 1 r| ≤ (1 - r) * (|ε| / 15)) ∧
      (∀ u v : ℝ,
        (59 / 60) * |u - v| ≤ |quadRadOpticalDist ε u - quadRadOpticalDist ε v|) ∧
      (∀ t ∈ Icc (0 : ℝ) T₀, ρ_ext t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) T₀, quadRadOpticalDist ε (ρ_ext t) = t) ∧
      ρ_ext 0 = 1 ∧
      ContinuousOn ρ_ext (Icc 0 T₀) ∧
      (∀ t ∈ Icc (0 : ℝ) T₀, HasDerivWithinAt ρ_ext (ρ' t) (Icc 0 T₀) t) ∧
      (∀ t ∈ Icc (0 : ℝ) T₀, HasDerivWithinAt ρ' (ρ'' t) (Icc 0 T₀) t) ∧
      ContinuousOn ρ' (Icc 0 T₀) ∧
      ContinuousOn ρ'' (Icc 0 T₀) := by
  dsimp only
  set n := quadIndex 1 10
  set T₀ := radialTravelTime n 1 (1 / 4)
  have hε_abs : -1 / 4 ≤ ε ∧ ε ≤ 1 / 4 := by
    have h := abs_le.1 hε; exact ⟨by linarith, by linarith⟩
  have hn_def : ∀ r : ℝ, n r = 1 + 10 * r ^ 2 := fun r => by simp [n, quadIndex]
  have hn_ge1 : ∀ r : ℝ, 1 ≤ n r := fun r => by rw [hn_def]; nlinarith [sq_nonneg r]
  have hn_c_all : Continuous n := by
    have : n = fun r => 1 + 10 * r ^ 2 := funext hn_def
    rw [this]; fun_prop
  have ha_sq_pos : ∀ r : ℝ, 0 < (n r) ^ 2 + ε * r ^ 2 := fun r => by
    rw [hn_def]; nlinarith [sq_nonneg r, sq_nonneg (r ^ 2)]
  have ha_diff : ∀ r : ℝ, |quadRadSpeed ε r - n r| ≤ |ε| / 15 := fun r => by
    have hlo : (n r - |ε| / 15) ^ 2 ≤ (n r) ^ 2 + ε * r ^ 2 := by
      have h1 : n r = 1 + 10 * r ^ 2 := hn_def r
      have h2 : -|ε| ≤ ε := neg_abs_le ε
      have h3 : |ε| ^ 2 ≤ (1 / 4) * |ε| := by nlinarith [abs_nonneg ε]
      nlinarith [sq_nonneg r, abs_nonneg ε]
    have hhi : (n r) ^ 2 + ε * r ^ 2 ≤ (n r + |ε| / 15) ^ 2 := by
      have h1 : n r = 1 + 10 * r ^ 2 := hn_def r
      have h2 : ε ≤ |ε| := le_abs_self ε
      nlinarith [sq_nonneg r, abs_nonneg ε]
    have hlo' : n r - |ε| / 15 ≤ quadRadSpeed ε r := by
      have hnn : 0 ≤ n r - |ε| / 15 := by linarith [hn_ge1 r]
      rw [← sqrt_sq hnn]; exact sqrt_le_sqrt hlo
    have hhi' : quadRadSpeed ε r ≤ n r + |ε| / 15 := by
      have hnn : 0 ≤ n r + |ε| / 15 := by linarith [hn_ge1 r, abs_nonneg ε]
      rw [← sqrt_sq hnn]; exact sqrt_le_sqrt hhi
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have ha_ge : ∀ r : ℝ, 59 / 60 ≤ quadRadSpeed ε r := fun r => by
    have h := (abs_le.1 (ha_diff r)).1; linarith [hn_ge1 r]
  have ha_pos : ∀ r : ℝ, 0 < quadRadSpeed ε r := fun r => by linarith [ha_ge r]
  have ha_cont : Continuous (quadRadSpeed ε) := by
    unfold quadRadSpeed
    exact ((hn_c_all.pow 2).add (continuous_const.mul (continuous_id.pow 2))).sqrt
  let a' : ℝ → ℝ := fun r => (20 * r * n r + ε * r) / quadRadSpeed ε r
  have ha_d : ∀ r : ℝ, HasDerivAt (quadRadSpeed ε) (a' r) r := fun r => by
    have hn_d : HasDerivAt n (20 * r) r := by
      have : n = fun s => 1 + 10 * s ^ 2 := funext hn_def
      rw [this]
      have h := (((hasDerivAt_pow 2 r).const_mul 10).const_add 1)
      convert h using 1; ring
    have hsq_d : HasDerivAt (fun s => (n s) ^ 2 + ε * s ^ 2)
        (2 * n r * (20 * r) + ε * (2 * r)) r :=
      ((hn_d.pow 2).congr_deriv (by ring)).add
        (((hasDerivAt_pow 2 r).const_mul ε).congr_deriv (by ring))
    exact (hsq_d.sqrt (ha_sq_pos r).ne').congr_deriv
      (show (2 * n r * (20 * r) + ε * (2 * r)) / (2 * √(n r ^ 2 + ε * r ^ 2)) = a' r by
        simp only [a', quadRadSpeed]; ring)
  have ha'_cont : Continuous a' :=
    (((continuous_const.mul continuous_id).mul hn_c_all).add
      (continuous_const.mul continuous_id)).div ha_cont (fun r => (ha_pos r).ne')
  have hS_d : ∀ r : ℝ, HasDerivAt (quadRadOpticalDist ε) (-quadRadSpeed ε r) r := fun r => by
    have h0 : HasDerivAt (fun x : ℝ => ∫ s in (1 : ℝ)..x, quadRadSpeed ε s)
        (quadRadSpeed ε r) r :=
      intervalIntegral.integral_hasDerivAt_right (ha_cont.intervalIntegrable (1 : ℝ) r)
        (ha_cont.stronglyMeasurableAtFilter volume (𝓝 r)) ha_cont.continuousAt
    have h1 := h0.neg
    have hfun : (-(fun x : ℝ => ∫ s in (1 : ℝ)..x, quadRadSpeed ε s)) = quadRadOpticalDist ε := by
      funext x
      simp only [Pi.neg_apply, quadRadOpticalDist]
      rw [intervalIntegral.integral_symm, neg_neg]
    rwa [hfun] at h1
  have hS_anti : StrictAnti (quadRadOpticalDist ε) :=
    strictAnti_of_deriv_neg fun r => by rw [(hS_d r).deriv]; exact neg_lt_zero.2 (ha_pos r)
  have hS_cont : Continuous (quadRadOpticalDist ε) :=
    continuous_iff_continuousAt.2 fun r => (hS_d r).continuousAt
  have hS_at1 : quadRadOpticalDist ε 1 = 0 := by simp [quadRadOpticalDist]
  have hS_sub_T0 : ∀ r ∈ Icc (0 : ℝ) 1,
      |quadRadOpticalDist ε r - radialTravelTime n 1 r| ≤ (1 - r) * (|ε| / 15) := fun r hr => by
    dsimp only [quadRadOpticalDist, radialTravelTime]
    rw [← intervalIntegral.integral_sub (ha_cont.intervalIntegrable _ _)
      (hn_c_all.intervalIntegrable _ _)]
    refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) hr.2).trans ?_
    have hm := intervalIntegral.integral_mono_on hr.2
      ((ha_cont.sub hn_c_all).abs.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume) (c := |ε| / 15))
      (fun s _ => ha_diff s)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    exact hm
  have hS_lb : ∀ u v : ℝ,
      (59 / 60) * |u - v| ≤ |quadRadOpticalDist ε u - quadRadOpticalDist ε v| := by
    intro u v
    wlog huv : u ≤ v generalizing u v
    · have h := this v u (le_of_not_ge huv)
      rw [abs_sub_comm v u, abs_sub_comm (quadRadOpticalDist ε v)] at h
      exact h
    have hdiff : quadRadOpticalDist ε u - quadRadOpticalDist ε v =
        ∫ s in u..v, quadRadSpeed ε s := by
      dsimp only [quadRadOpticalDist]
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (ha_cont.intervalIntegrable (μ := volume) u v)
        (ha_cont.intervalIntegrable (μ := volume) v 1)
      linarith
    rw [hdiff, abs_sub_comm u v, abs_of_nonneg (sub_nonneg.2 huv),
      abs_of_nonneg (intervalIntegral.integral_nonneg huv fun s _ => (ha_pos s).le)]
    have hm := intervalIntegral.integral_mono_on huv
      (intervalIntegrable_const (μ := volume) (c := (59 / 60 : ℝ)))
      (ha_cont.intervalIntegrable u v) (fun s _ => ha_ge s)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hm
    exact hm
  have hT0_lt_S0 : T₀ < quadRadOpticalDist ε 0 := by
    have h1 : radialTravelTime n 1 0 - radialTravelTime n 1 (1 / 4) =
        ∫ s in (0 : ℝ)..(1 / 4), n s := by
      dsimp only [radialTravelTime]
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hn_c_all.intervalIntegrable (μ := volume) (0 : ℝ) (1 / 4))
        (hn_c_all.intervalIntegrable (μ := volume) (1 / 4) 1)
      linarith
    have h2 : (1 / 4 : ℝ) ≤ ∫ s in (0 : ℝ)..(1 / 4), n s := by
      have hm := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
        (hn_c_all.intervalIntegrable _ _) (fun s _ => hn_ge1 s)
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hm
    have h3 := (abs_le.1 (hS_sub_T0 0 ⟨le_rfl, zero_le_one⟩)).1
    linarith
  have hT0_pos : 0 ≤ T₀ :=
    (radialTravelTime_mem_Icc hn_c_all.continuousOn
      (fun r _ => by linarith [hn_ge1 r]) ⟨le_rfl, by norm_num⟩).1
  have hsurj : ∀ t ∈ Icc (0 : ℝ) T₀, ∃ r ∈ Icc (0 : ℝ) 1, quadRadOpticalDist ε r = t := by
    intro t ht
    have hmem : t ∈ Icc (quadRadOpticalDist ε 1) (quadRadOpticalDist ε 0) :=
      ⟨by linarith [hS_at1, ht.1], by linarith [hT0_lt_S0, ht.2]⟩
    exact intermediate_value_Icc' zero_le_one hS_cont.continuousOn hmem
  choose ρ hρ_mem hρ_eq using fun t (ht : t ∈ Icc (0 : ℝ) T₀) => hsurj t ht
  let ρ_ext : ℝ → ℝ := fun t => if h : t ∈ Icc (0 : ℝ) T₀ then ρ t h else 1
  have hρ_in : ∀ t ∈ Icc (0 : ℝ) T₀, ρ_ext t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    simp only [ρ_ext, ht, ↓reduceDIte]; exact hρ_mem t ht
  have hS_ρ : ∀ t ∈ Icc (0 : ℝ) T₀, quadRadOpticalDist ε (ρ_ext t) = t := fun t ht => by
    simp only [ρ_ext, ht, ↓reduceDIte]; exact hρ_eq t ht
  have hρ_at0 : ρ_ext 0 = 1 := by
    have h1 : quadRadOpticalDist ε (ρ_ext 0) = quadRadOpticalDist ε 1 := by
      rw [hS_ρ 0 ⟨le_rfl, hT0_pos⟩, hS_at1]
    exact hS_anti.injective h1
  have hρ_lip : ∀ t₁ ∈ Icc (0 : ℝ) T₀, ∀ t₂ ∈ Icc (0 : ℝ) T₀,
      |ρ_ext t₁ - ρ_ext t₂| ≤ (60 / 59) * |t₁ - t₂| := fun t₁ ht₁ t₂ ht₂ => by
    have h1 := hS_lb (ρ_ext t₁) (ρ_ext t₂)
    rw [hS_ρ t₁ ht₁, hS_ρ t₂ ht₂] at h1
    linarith
  have hρ_cont : ContinuousOn ρ_ext (Icc 0 T₀) := by
    refine Metric.continuousOn_iff.2 fun t ht η hη =>
      ⟨η / 2, half_pos hη, fun t' ht' htt' => ?_⟩
    rw [Real.dist_eq] at htt' ⊢
    calc |ρ_ext t' - ρ_ext t| ≤ (60 / 59) * |t' - t| := hρ_lip t' ht' t ht
      _ < (60 / 59) * (η / 2) := mul_lt_mul_of_pos_left htt' (by norm_num)
      _ < η := by linarith
  let ρ' : ℝ → ℝ := fun t => -(quadRadSpeed ε (ρ_ext t))⁻¹
  let ρ'' : ℝ → ℝ := fun t => -(a' (ρ_ext t)) / (quadRadSpeed ε (ρ_ext t)) ^ 3
  -- Direct inverse-slope proof of `HasDerivWithinAt ρ_ext (ρ' t) (Icc 0 T₀) t`!
  have hρ_d : ∀ t ∈ Icc (0 : ℝ) T₀, HasDerivWithinAt ρ_ext (ρ' t) (Icc 0 T₀) t := fun t ht => by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hSd_sl : Tendsto (slope (quadRadOpticalDist ε) (ρ_ext t))
        (𝓝[≠] (ρ_ext t)) (𝓝 (-quadRadSpeed ε (ρ_ext t))) :=
      hasDerivAt_iff_tendsto_slope.1 (hS_d (ρ_ext t))
    have hρ_tend : Tendsto ρ_ext (𝓝[Icc 0 T₀ \ {t}] t) (𝓝[≠] (ρ_ext t)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hρ_cont t ht).tendsto.mono_left (nhdsWithin_mono t Set.sdiff_subset)) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      intro heq
      have hts : s = t := by
        have h1 := hS_ρ s hs.1
        have h2 := hS_ρ t ht
        rw [heq] at h1
        linarith
      exact hs.2 hts
    have hcomp := (hSd_sl.comp hρ_tend).inv₀ (neg_ne_zero.2 (ha_pos _).ne')
    have hinv_eq : (-quadRadSpeed ε (ρ_ext t))⁻¹ = ρ' t := by simp [ρ', inv_neg]
    rw [hinv_eq] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s - t ≠ 0 := sub_ne_zero.2 hs.2
    have hρne : ρ_ext s - ρ_ext t ≠ 0 := by
      intro h0
      have h1 := hS_ρ s hs.1
      have h2 := hS_ρ t ht
      rw [sub_eq_zero.1 h0] at h1
      exact hs.2 (h1.symm.trans h2)
    simp only [Function.comp_apply, slope_def_field, hS_ρ s hs.1, hS_ρ t ht]
    field_simp [hne, hρne]
  have hρ'_d : ∀ t ∈ Icc (0 : ℝ) T₀, HasDerivWithinAt ρ' (ρ'' t) (Icc 0 T₀) t := fun t ht => by
    have h1 := (((ha_d (ρ_ext t)).inv (ha_pos _).ne').neg).comp_hasDerivWithinAt t (hρ_d t ht)
    have hval : -(-a' (ρ_ext t) / quadRadSpeed ε (ρ_ext t) ^ 2) * ρ' t = ρ'' t := by
      simp only [ρ', ρ'']; field_simp [(ha_pos (ρ_ext t)).ne']
    have hfun : (fun s => -(quadRadSpeed ε (ρ_ext s))⁻¹) = ρ' := rfl
    rw [hval] at h1
    exact h1
  have hρ'_c : ContinuousOn ρ' (Icc 0 T₀) :=
    ((ha_cont.comp_continuousOn hρ_cont).inv₀ fun t _ => (ha_pos _).ne').neg
  have hρ''_c : ContinuousOn ρ'' (Icc 0 T₀) :=
    ((ha'_cont.comp_continuousOn hρ_cont).neg).div
      ((ha_cont.comp_continuousOn hρ_cont).pow 3) fun t _ => (pow_pos (ha_pos _) 3).ne'
  exact ⟨ρ_ext, ha_diff, ha_ge, ha_sq_pos, hS_sub_T0, hS_lb, hρ_in, hS_ρ, hρ_at0,
    hρ_cont, hρ_d, hρ'_d, hρ'_c, hρ''_c⟩

private lemma quadIndex_radNormal_metric_c1 {ε : ℝ} (hε : |ε| ≤ 1 / 4) :
    let n := quadIndex 1 10
    let g₁ : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      fun z => conformalMetric n z + radialNormalPerturb3D ε z
    let Dg₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      fun z u w =>
        (40 * n ‖z‖ * inner ℝ u w) • innerSL ℝ z +
          (ε * inner ℝ z w) • innerSL ℝ u + (ε * inner ℝ z u) • innerSL ℝ w
    (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g₁ z u w = g₁ z w u) ∧
    (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ w : EuclideanSpace ℝ (Fin 3), (1 / 2) * ‖w‖ ^ 2 ≤ g₁ z w w) ∧
    ContinuousOn g₁ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ u w : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun p => g₁ p u w) (Dg₁ z u w) (Metric.closedBall 0 1) z) := by
  dsimp only
  set n := quadIndex 1 10
  let g₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun z => conformalMetric n z + radialNormalPerturb3D ε z
  let Dg₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun z u w =>
      (40 * n ‖z‖ * inner ℝ u w) • innerSL ℝ z +
        (ε * inner ℝ z w) • innerSL ℝ u + (ε * inner ℝ z u) • innerSL ℝ w
  have hε_abs : -1 / 4 ≤ ε ∧ ε ≤ 1 / 4 := by
    have h := abs_le.1 hε; exact ⟨by linarith, by linarith⟩
  have hn_def : ∀ r : ℝ, n r = 1 + 10 * r ^ 2 := fun r => by simp [n, quadIndex]
  have hn_ge1 : ∀ r : ℝ, 1 ≤ n r := fun r => by rw [hn_def]; nlinarith [sq_nonneg r]
  have hn_c_all : Continuous n := by
    have : n = fun r => 1 + 10 * r ^ 2 := funext hn_def
    rw [this]; fun_prop
  have hg₁_symm : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g₁ z u w = g₁ z w u := fun z _ u w => by
    simp only [g₁, add_apply, conformalMetric_apply, radialNormalPerturb3D_apply,
      real_inner_comm u w, mul_comm (inner ℝ z u)]
  have hg₁_lo : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ w : EuclideanSpace ℝ (Fin 3), (1 / 2) * ‖w‖ ^ 2 ≤ g₁ z w w := fun z hz w => by
    have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    simp only [g₁, add_apply, conformalMetric_apply, radialNormalPerturb3D_apply,
      real_inner_self_eq_norm_sq]
    have hcs : (inner ℝ z w) ^ 2 ≤ ‖z‖ ^ 2 * ‖w‖ ^ 2 := by
      have h := abs_real_inner_le_norm z w
      have hsq : |inner ℝ z w| ^ 2 ≤ (‖z‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa [sq_abs, mul_pow] using hsq
    have h1 : 1 ≤ n ‖z‖ ^ 2 := by nlinarith [hn_ge1 ‖z‖]
    have h2 : inner ℝ z w * inner ℝ z w = (inner ℝ z w) ^ 2 := (sq _).symm
    have hsq1 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [hz1, norm_nonneg z]
    have h3 : ‖z‖ ^ 2 * ‖w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      nlinarith [hsq1, sq_nonneg ‖w‖]
    have h4 : -(1 / 4) * ‖w‖ ^ 2 ≤ ε * (inner ℝ z w) ^ 2 := by
      nlinarith [hε_abs.1, hε_abs.2, hcs, h3, sq_nonneg (inner ℝ z w), sq_nonneg ‖w‖]
    rw [h2]; nlinarith [sq_nonneg ‖w‖]
  have hg₁_c : ContinuousOn g₁ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    have h1 : ContinuousOn (conformalMetric n)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
      change ContinuousOn
        (fun z : EuclideanSpace ℝ (Fin 3) =>
          ((n ‖z‖) ^ 2) • innerSL ℝ (E := EuclideanSpace ℝ (Fin 3)))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
      exact clm_continuousOn_smul ((hn_c_all.comp continuous_norm).pow 2).continuousOn
        continuousOn_const
    have h2 : ContinuousOn (radialNormalPerturb3D ε)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
      refine ((Metric.continuous_iff (α := EuclideanSpace ℝ (Fin 3))
        (β := EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).2
        fun z η hη => ?_).continuousOn
      refine ⟨min 1 (η / ((|ε| + 1) * (2 * ‖z‖ + 2))),
        lt_min one_pos (div_pos hη (by positivity)), fun w hw => ?_⟩
      have hdw1 : ‖w - z‖ < 1 := by simpa [dist_eq_norm] using hw.trans_le (min_le_left _ _)
      have hdw2 : ‖w - z‖ < η / ((|ε| + 1) * (2 * ‖z‖ + 2)) := by
        simpa [dist_eq_norm] using hw.trans_le (min_le_right _ _)
      have hw_le : ‖w‖ ≤ ‖z‖ + 1 := by have := norm_sub_norm_le w z; linarith
      rw [dist_eq_norm (E := EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)]
      have hop : ‖radialNormalPerturb3D ε w - radialNormalPerturb3D ε z‖ ≤
          |ε| * (‖w‖ + ‖z‖) * ‖w - z‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        simp only [sub_apply, radialNormalPerturb3D_apply, Real.norm_eq_abs]
        have hdecomp : ε * (inner ℝ w u * inner ℝ w v) - ε * (inner ℝ z u * inner ℝ z v) =
            ε * (inner ℝ (w - z) u * inner ℝ w v + inner ℝ z u * inner ℝ (w - z) v) := by
          rw [inner_sub_left, inner_sub_left]; ring
        rw [hdecomp, abs_mul]
        have hA : |inner ℝ (w - z) u * inner ℝ w v| ≤ ‖w - z‖ * ‖u‖ * (‖w‖ * ‖v‖) := by
          rw [abs_mul]; exact mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
            (abs_nonneg _) (by positivity)
        have hB : |inner ℝ z u * inner ℝ (w - z) v| ≤ ‖z‖ * ‖u‖ * (‖w - z‖ * ‖v‖) := by
          rw [abs_mul]; exact mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
            (abs_nonneg _) (by positivity)
        have hsum := (abs_add_le _ _).trans (add_le_add hA hB)
        have hmul := mul_le_mul_of_nonneg_left hsum (abs_nonneg ε)
        linarith [show |ε| * (‖w - z‖ * ‖u‖ * (‖w‖ * ‖v‖) + ‖z‖ * ‖u‖ * (‖w - z‖ * ‖v‖)) =
          |ε| * (‖w‖ + ‖z‖) * ‖w - z‖ * ‖u‖ * ‖v‖ by ring]
      calc ‖radialNormalPerturb3D ε w - radialNormalPerturb3D ε z‖
          ≤ |ε| * (‖w‖ + ‖z‖) * ‖w - z‖ := hop
        _ ≤ (|ε| + 1) * (2 * ‖z‖ + 2) * ‖w - z‖ := by
            have : |ε| * (‖w‖ + ‖z‖) ≤ (|ε| + 1) * (2 * ‖z‖ + 2) := by
              nlinarith [abs_nonneg ε, norm_nonneg z, norm_nonneg w]
            exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ < (|ε| + 1) * (2 * ‖z‖ + 2) * (η / ((|ε| + 1) * (2 * ‖z‖ + 2))) :=
            mul_lt_mul_of_pos_left hdw2 (by positivity)
        _ = η := mul_div_cancel₀ η (by positivity)
    exact clm_continuousOn_add h1 h2
  have hg₁_d : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ u w : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun p => g₁ p u w) (Dg₁ z u w) (Metric.closedBall 0 1) z := by
    intro z _ u w
    have hsq_d : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => ‖p‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ z) z := by
      have h := HasFDerivAt.inner ℝ (hasFDerivAt_id z) (hasFDerivAt_id z)
      have hfun : (fun p : EuclideanSpace ℝ (Fin 3) => inner ℝ (id p) (id p)) =
          fun p => ‖p‖ ^ 2 := by
        funext p; exact real_inner_self_eq_norm_sq p
      have hder : (fderivInnerCLM ℝ (id z, id z)).comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prod
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) =
          (2 : ℝ) • innerSL ℝ z := by
        ext v; simp [fderivInnerCLM_apply, real_inner_comm]; ring
      rw [hfun, hder] at h
      exact h
    have hn_d : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => (n ‖p‖) ^ 2 * inner ℝ u w)
        ((40 * n ‖z‖ * inner ℝ u w) • innerSL ℝ z) z := by
      have h1 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => 1 + 10 * ‖p‖ ^ 2)
          ((20 : ℝ) • innerSL ℝ z) z := by
        have h := (hsq_d.const_mul 10).const_add 1
        convert h using 1; ext v; simp; ring
      have h2 := ((h1.pow 2).mul_const (inner ℝ u w))
      have hfun : (fun p : EuclideanSpace ℝ (Fin 3) => (1 + 10 * ‖p‖ ^ 2) ^ 2 * inner ℝ u w) =
          fun p => (n ‖p‖) ^ 2 * inner ℝ u w := by
        funext p; simp [hn_def]
      rw [hfun] at h2
      convert h2 using 1
      ext v; simp [hn_def]; ring
    have hrad_d : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) =>
        ε * (inner ℝ p u * inner ℝ p w))
        ((ε * inner ℝ z w) • innerSL ℝ u + (ε * inner ℝ z u) • innerSL ℝ w) z := by
      have h1 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => inner ℝ p u) (innerSL ℝ u) z := by
        simpa [real_inner_comm] using (innerSL ℝ u).hasFDerivAt (x := z)
      have h2 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => inner ℝ p w) (innerSL ℝ w) z := by
        simpa [real_inner_comm] using (innerSL ℝ w).hasFDerivAt (x := z)
      have h3 := (h1.mul h2).const_mul ε
      convert h3 using 1
      ext v; simp; ring
    have htot := (hn_d.add hrad_d).hasFDerivWithinAt (s := Metric.closedBall 0 1)
    have hfun : ((fun p : EuclideanSpace ℝ (Fin 3) => (n ‖p‖) ^ 2 * inner ℝ u w) +
        fun p : EuclideanSpace ℝ (Fin 3) => ε * (inner ℝ p u * inner ℝ p w)) =
        fun p => g₁ p u w := by
      funext p; simp [g₁, conformalMetric_apply, radialNormalPerturb3D_apply]
    have hder : (40 * n ‖z‖ * inner ℝ u w) • innerSL ℝ z +
        ((ε * inner ℝ z w) • innerSL ℝ u + (ε * inner ℝ z u) • innerSL ℝ w) = Dg₁ z u w := by
      dsimp only [Dg₁]; abel
    rw [hfun, hder] at htot
    exact htot
  exact ⟨hg₁_symm, hg₁_lo, hg₁_c, hg₁_d⟩

private lemma quadIndex_semigeodesic_shell_contraction {ε : ℝ} (hε : |ε| ≤ 1 / 4)
    {ρ_ext : ℝ → ℝ}
    (ha_diff : ∀ r : ℝ, |quadRadSpeed ε r - quadIndex 1 10 r| ≤ |ε| / 15)
    (ha_ge : ∀ r : ℝ, 59 / 60 ≤ quadRadSpeed ε r)
    (hS_sub_T0 : ∀ r ∈ Icc (0 : ℝ) 1,
      |quadRadOpticalDist ε r - radialTravelTime (quadIndex 1 10) 1 r| ≤ (1 - r) * (|ε| / 15))
    (hS_lb : ∀ u v : ℝ,
      (59 / 60) * |u - v| ≤ |quadRadOpticalDist ε u - quadRadOpticalDist ε v|)
    (hρ_in : ∀ t ∈ Icc (0 : ℝ) (radialTravelTime (quadIndex 1 10) 1 (1 / 4)),
      ρ_ext t ∈ Icc (0 : ℝ) 1)
    (hS_ρ : ∀ t ∈ Icc (0 : ℝ) (radialTravelTime (quadIndex 1 10) 1 (1 / 4)),
      quadRadOpticalDist ε (ρ_ext t) = t) :
    let n := quadIndex 1 10
    let ρ' : ℝ → ℝ := fun t => -(quadRadSpeed ε (ρ_ext t))⁻¹
    let Φ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => ρ_ext p.2 • p.1
    let DΦ : EuclideanSpace ℝ (Fin 3) × ℝ →
        (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      fun p => ρ_ext p.2 • ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ +
        (ρ' p.2 • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).smulRight p.1
    ∀ z ∈ outerShell3D (1 / 4) 1,
      ‖smoothRadialStepCutoff (1 / 4) (1 / 2) ‖z‖ •
          (semigeodesicMapDeriv3D n 1 DΦ z -
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) +
        (smoothRadialStepCutoffDeriv (1 / 4) (1 / 2) ‖z‖ •
          innerSL ℝ (‖z‖⁻¹ • z)).smulRight (semigeodesicMap3D n 1 Φ z - z)‖ ≤ 3 / 4 := by
  dsimp only
  set n := quadIndex 1 10
  set T₀ := radialTravelTime n 1 (1 / 4)
  have hn_def : ∀ r : ℝ, n r = 1 + 10 * r ^ 2 := fun r => by simp [n, quadIndex]
  have hn_ge1 : ∀ r : ℝ, 1 ≤ n r := fun r => by rw [hn_def]; nlinarith [sq_nonneg r]
  have hn_c_all : Continuous n := by
    have : n = fun r => 1 + 10 * r ^ 2 := funext hn_def
    rw [this]; fun_prop
  have ha_pos : ∀ r : ℝ, 0 < quadRadSpeed ε r := fun r => by linarith [ha_ge r]
  let ρ' : ℝ → ℝ := fun t => -(quadRadSpeed ε (ρ_ext t))⁻¹
  let Φ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => ρ_ext p.2 • p.1
  let DΦ : EuclideanSpace ℝ (Fin 3) × ℝ →
      (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun p => ρ_ext p.2 • ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ +
      (ρ' p.2 • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).smulRight p.1
  intro z hz
  have hz_pos : 0 < ‖z‖ := by linarith [hz.1]
  set r := ‖z‖
  set t := radialTravelTime n 1 r
  have ht_Icc : t ∈ Icc (0 : ℝ) T₀ :=
    radialTravelTime_mem_Icc hn_c_all.continuousOn
      (fun s _ => by linarith [hn_ge1 s]) hz
  set fr := ρ_ext t
  have hfr_Icc : fr ∈ Icc (0 : ℝ) 1 := hρ_in t ht_Icc
  have hfr_diff : |fr - r| ≤ |ε| / 19 := by
    have hS_eq : quadRadOpticalDist ε fr = radialTravelTime n 1 r := hS_ρ t ht_Icc
    have hS_diff : |quadRadOpticalDist ε fr - quadRadOpticalDist ε r| ≤ (1 - r) * (|ε| / 15) := by
      rw [hS_eq, abs_sub_comm]; exact hS_sub_T0 r ⟨hz_pos.le, hz.2⟩
    have hlb := hS_lb fr r
    nlinarith [hz.1, hz.2, abs_nonneg ε]
  set fr' := n r / quadRadSpeed ε fr
  have hfr'_diff : |fr' - 1| ≤ (6 / 5) * |ε| := by
    have ha_fr_pos : 0 < quadRadSpeed ε fr := ha_pos fr
    have hnum : |n r - quadRadSpeed ε fr| ≤ (20 / 19 + 1 / 15) * |ε| := by
      have h1 : |n r - n fr| ≤ 20 * |fr - r| := by
        rw [hn_def r, hn_def fr]
        have heq : 1 + 10 * r ^ 2 - (1 + 10 * fr ^ 2) = 10 * (r + fr) * (r - fr) := by ring
        rw [heq, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10),
          abs_of_nonneg (by linarith [hz_pos, hfr_Icc.1]), abs_sub_comm r fr]
        nlinarith [hz.2, hfr_Icc.2, abs_nonneg (fr - r)]
      have h2 := ha_diff fr
      have htri : |n r - quadRadSpeed ε fr| ≤ |n r - n fr| + |n fr - quadRadSpeed ε fr| := by
        have := abs_add_le (n r - n fr) (n fr - quadRadSpeed ε fr)
        simpa using this
      rw [abs_sub_comm (n fr)] at htri
      nlinarith
    have hdiv : |fr' - 1| = |n r - quadRadSpeed ε fr| / quadRadSpeed ε fr := by
      dsimp only [fr']
      rw [show n r / quadRadSpeed ε fr - 1 = (n r - quadRadSpeed ε fr) / quadRadSpeed ε fr by
        field_simp [ha_fr_pos.ne'], abs_div, abs_of_pos ha_fr_pos]
    rw [hdiv, div_le_iff₀ ha_fr_pos]
    nlinarith [ha_ge fr, abs_nonneg ε]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  set ηv := smoothRadialStepCutoff (1 / 4) (1 / 2) r
  set η'v := smoothRadialStepCutoffDeriv (1 / 4) (1 / 2) r
  have hη_bd : 0 ≤ ηv ∧ ηv ≤ 1 :=
    smoothRadialStepCutoff_bounds (by norm_num : (1 / 4 : ℝ) < 1 / 2) r
  have hη'_bd : |η'v| ≤ 6 := by
    dsimp only [η'v, smoothRadialStepCutoffDeriv]
    split_ifs with h1 h2
    · norm_num
    · norm_num
    · push Not at h1 h2
      set u := (r - 1 / 4) / (1 / 2 - 1 / 4)
      have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
      have hu1 : u ≤ 1 := (div_le_one (by norm_num)).2 (by linarith)
      have hpos : 0 ≤ 6 * u * (1 - u) / (1 / 2 - 1 / 4) := by positivity
      rw [abs_of_nonneg hpos]
      have hrew : 6 * u * (1 - u) / (1 / 2 - 1 / 4) = 24 * u * (1 - u) := by ring
      rw [hrew]
      nlinarith [sq_nonneg (u - 1 / 2)]
  have hdisp : semigeodesicMap3D n 1 Φ z - z = (fr / r - 1) • z := by
    simp only [semigeodesicMap3D, Φ, sphereProj3D, one_smul, r, t, fr]
    rw [smul_smul, sub_smul, one_smul, div_eq_mul_inv]
  have hderiv_v : (semigeodesicMapDeriv3D n 1 DΦ z -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) v =
      (fr / r - 1) • v + ((fr' - fr / r) * r⁻¹ * inner ℝ (r⁻¹ • z) v) • z := by
    simp only [semigeodesicMapDeriv3D, DΦ, sub_apply, ContinuousLinearMap.comp_apply, add_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, sphereProj3DDeriv, sphereProj3D, one_smul, one_mul,
      innerSL_apply_apply, inner_smul_left, conj_trivial, smul_eq_mul]
    change fr • (r⁻¹ • v - (r⁻¹ ^ 3 * inner ℝ z v) • z) +
        (ρ' t * (-n r * (r⁻¹ * inner ℝ z v))) • (r⁻¹ • z) - v =
      (fr / r - 1) • v + ((fr' - fr / r) * r⁻¹ * (r⁻¹ * inner ℝ z v)) • z
    rw [smul_sub, smul_smul, smul_smul, smul_smul]
    have h1 : (fr / r - 1) • v = (fr * r⁻¹) • v - v := by
      rw [div_eq_mul_inv, sub_smul, one_smul]
    have h3 : (ρ' t * (-n r * (r⁻¹ * inner ℝ z v)) * r⁻¹) • z -
        (fr * (r⁻¹ ^ 3 * inner ℝ z v)) • z =
        ((fr' - fr / r) * r⁻¹ * (r⁻¹ * inner ℝ z v)) • z := by
      rw [← sub_smul]
      congr 1
      dsimp only [fr', ρ', fr]
      field_simp [hz_pos.ne', (ha_pos (ρ_ext t)).ne']
    have h4 : (fr * r⁻¹) • v - (fr * (r⁻¹ ^ 3 * inner ℝ z v)) • z +
        (ρ' t * (-n r * (r⁻¹ * inner ℝ z v)) * r⁻¹) • z - v =
        ((fr * r⁻¹) • v - v) +
        ((ρ' t * (-n r * (r⁻¹ * inner ℝ z v)) * r⁻¹) • z -
          (fr * (r⁻¹ ^ 3 * inner ℝ z v)) • z) := by abel
    rw [h4, ← h1, h3]
  change ‖ηv • ((semigeodesicMapDeriv3D n 1 DΦ z -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) v) +
      (η'v * inner ℝ (r⁻¹ • z) v) • (semigeodesicMap3D n 1 Φ z - z)‖ ≤ 3 / 4 * ‖v‖
  rw [hdisp, hderiv_v]
  have hcs : |inner ℝ (r⁻¹ • z) v| ≤ ‖v‖ := by
    calc |inner ℝ (r⁻¹ • z) v| ≤ ‖r⁻¹ • z‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ = ‖v‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hz_pos).le,
            inv_mul_cancel₀ hz_pos.ne', one_mul]
  have hg_bd : |fr / r - 1| ≤ (4 / 19) * |ε| := by
    have heq : fr / r - 1 = (fr - r) / r := by field_simp [hz_pos.ne']
    rw [heq, abs_div, abs_of_pos hz_pos, div_le_iff₀ hz_pos]
    nlinarith [hz.1, hfr_diff, abs_nonneg ε]
  have hstep1 : ‖ηv • ((fr / r - 1) • v +
      ((fr' - fr / r) * r⁻¹ * inner ℝ (r⁻¹ • z) v) • z) +
      (η'v * inner ℝ (r⁻¹ • z) v) • ((fr / r - 1) • z)‖ ≤
      (|ηv| * |fr / r - 1| + |ηv| * |fr' - fr / r| + |η'v| * |fr / r - 1| * r) * ‖v‖ := by
    rw [smul_add, smul_smul, smul_smul, smul_smul]
    have htri := norm_add_le
      ((ηv * (fr / r - 1)) • v + (ηv * ((fr' - fr / r) * r⁻¹ * inner ℝ (r⁻¹ • z) v)) • z)
      ((η'v * inner ℝ (r⁻¹ • z) v * (fr / r - 1)) • z)
    have htri1 := norm_add_le ((ηv * (fr / r - 1)) • v)
      ((ηv * ((fr' - fr / r) * r⁻¹ * inner ℝ (r⁻¹ • z) v)) • z)
    have hn1 : ‖(ηv * (fr / r - 1)) • v‖ = |ηv| * |fr / r - 1| * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have hn2 : ‖(ηv * ((fr' - fr / r) * r⁻¹ * inner ℝ (r⁻¹ • z) v)) • z‖ ≤
        |ηv| * |fr' - fr / r| * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_pos (inv_pos.2 hz_pos)]
      have hr_cancel : |ηv| * (|fr' - fr / r| * r⁻¹ * |inner ℝ (r⁻¹ • z) v|) * r =
          |ηv| * |fr' - fr / r| * |inner ℝ (r⁻¹ • z) v| := by
        field_simp [hz_pos.ne']
      rw [show ‖z‖ = r from rfl, hr_cancel]
      exact mul_le_mul_of_nonneg_left hcs (by positivity)
    have hn3 : ‖(η'v * inner ℝ (r⁻¹ • z) v * (fr / r - 1)) • z‖ ≤
        |η'v| * |fr / r - 1| * r * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, show ‖z‖ = r from rfl]
      have hmul := mul_le_mul_of_nonneg_left hcs (abs_nonneg η'v)
      have hmul2 := mul_le_mul_of_nonneg_right hmul
        (mul_nonneg (abs_nonneg (fr / r - 1)) hz_pos.le)
      linarith [show |η'v| * |inner ℝ (r⁻¹ • z) v| * |fr / r - 1| * r =
        (|η'v| * |inner ℝ (r⁻¹ • z) v|) * (|fr / r - 1| * r) by ring,
        show |η'v| * |fr / r - 1| * r * ‖v‖ =
          (|η'v| * ‖v‖) * (|fr / r - 1| * r) by ring]
    linarith
  have hη_abs : |ηv| ≤ 1 := by rw [abs_of_nonneg hη_bd.1]; exact hη_bd.2
  have hdiff2 : |fr' - fr / r| ≤ (6 / 5 + 4 / 19) * |ε| := by
    have htri := abs_add_le (fr' - 1) (1 - fr / r)
    have hsub : fr' - 1 + (1 - fr / r) = fr' - fr / r := by ring
    rw [hsub, abs_sub_comm 1 (fr / r)] at htri
    linarith
  have hη'r : |η'v| * |fr / r - 1| * r ≤ 3 * ((4 / 19) * |ε|) := by
    by_cases hr_half : 1 / 2 ≤ r
    · have h0 : η'v = 0 :=
        smoothRadialStepCutoffDeriv_of_ge (by norm_num : (1 / 4 : ℝ) < 1 / 2) hr_half
      rw [h0, abs_zero, zero_mul, zero_mul]
      positivity
    · push Not at hr_half
      have h1 : |η'v| * r ≤ 3 := by nlinarith [hη'_bd, hz_pos]
      nlinarith [hg_bd, abs_nonneg (fr / r - 1), abs_nonneg η'v, hz_pos]
  have hcoef_le : |ηv| * |fr / r - 1| + |ηv| * |fr' - fr / r| + |η'v| * |fr / r - 1| * r ≤
      3 / 4 := by
    have h1 : |ηv| * |fr / r - 1| ≤ (4 / 19) * |ε| := by
      nlinarith [hη_abs, hg_bd, abs_nonneg ηv, abs_nonneg (fr / r - 1)]
    have h2 : |ηv| * |fr' - fr / r| ≤ (6 / 5 + 4 / 19) * |ε| := by
      nlinarith [hη_abs, hdiff2, abs_nonneg ηv, abs_nonneg (fr' - fr / r)]
    nlinarith [hε, abs_nonneg ε]
  exact hstep1.trans (mul_le_mul_of_nonneg_right hcoef_le (norm_nonneg v))

/-- **Unconditional Exact Semigeodesic Gauge Witness on Curved `quadIndex 1 10`:**
for every `ε` with `|ε| ≤ 1 / 4`, the spatially varying, non-diagonal 6-component metric
`g_ε(z) = conformalMetric (quadIndex 1 10) z + radialNormalPerturb3D ε z` on `Metric.closedBall 0 1`
admits an explicit global `C¹` diffeomorphism `(ψ, ψInv, Dψ)` fixing both `S²_1` and
`Metric.closedBall 0 (1 / 4)` pointwise, preserving `riemBdryDist` identically, and placing `g_ε`
into **EXACT ZERO-RESIDUAL nonlinear radial gauge**
`(pullbackMetric ψ Dψ g_ε z - conformalMetric (quadIndex 1 10) z) z w = 0` on ALL of
`outerShell3D (1 / 2) 1`! -/
theorem quadIndex_exact_semigeodesic_gauge_witness_3D {ε : ℝ} (hε : |ε| ≤ 1 / 4) :
    let n := quadIndex 1 10
    let g₁ : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      fun z => conformalMetric n z + radialNormalPerturb3D ε z
    ∃ (ψ ψInv : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Dψ : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ψ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
        HasFDerivWithinAt ψ (Dψ z) (Metric.closedBall 0 1) z) ∧
      ContinuousOn Dψ (Metric.closedBall 0 1) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ψ x = x ∧ ψInv x = x) ∧
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 4),
        ψ z = z ∧ ψInv z = z) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          riemBdryDist (pullbackMetric ψ Dψ g₁) 1 x y = riemBdryDist g₁ 1 x y) ∧
      (∀ z ∈ outerShell3D (1 / 2) 1, ∀ w : EuclideanSpace ℝ (Fin 3),
        (pullbackMetric ψ Dψ g₁ z - conformalMetric n z) z w = 0) := by
  dsimp only
  set n := quadIndex 1 10
  set T₀ := radialTravelTime n 1 (1 / 4)
  let g₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun z => conformalMetric n z + radialNormalPerturb3D ε z
  let Dg₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun z u w =>
      (40 * n ‖z‖ * inner ℝ u w) • innerSL ℝ z +
        (ε * inner ℝ z w) • innerSL ℝ u + (ε * inner ℝ z u) • innerSL ℝ w
  let a' : ℝ → ℝ := fun r => (20 * r * n r + ε * r) / quadRadSpeed ε r
  have hn_def : ∀ r : ℝ, n r = 1 + 10 * r ^ 2 := fun r => by simp [n, quadIndex]
  have hn_ge1 : ∀ r : ℝ, 1 ≤ n r := fun r => by rw [hn_def]; nlinarith [sq_nonneg r]
  have hn_c_all : Continuous n := by
    have : n = fun r => 1 + 10 * r ^ 2 := funext hn_def
    rw [this]; fun_prop
  obtain ⟨ρ_ext, ha_diff, ha_ge, ha_sq_pos, hS_sub_T0, hS_lb, hρ_in, hS_ρ, hρ_at0,
    hρ_cont, hρ_d, hρ'_d, hρ'_c, hρ''_c⟩ := quadRadOpticalDist_inv_c2 hε
  obtain ⟨hg₁_symm, hg₁_lo, hg₁_c, hg₁_d⟩ := quadIndex_radNormal_metric_c1 hε
  have ha_pos : ∀ r : ℝ, 0 < quadRadSpeed ε r := fun r => by linarith [ha_ge r]
  let ρ' : ℝ → ℝ := fun t => -(quadRadSpeed ε (ρ_ext t))⁻¹
  let ρ'' : ℝ → ℝ := fun t => -(a' (ρ_ext t)) / (quadRadSpeed ε (ρ_ext t)) ^ 3
  let Φ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => ρ_ext p.2 • p.1
  let DΦ : EuclideanSpace ℝ (Fin 3) × ℝ →
      (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun p => ρ_ext p.2 • ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ +
      (ρ' p.2 • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).smulRight p.1
  let Φ_t : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) := fun x t => ρ' t • x
  let Φ_tt : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) := fun x t => ρ'' t • x
  let DΦ_t : EuclideanSpace ℝ (Fin 3) × ℝ →
      (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun p => ρ' p.2 • ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ +
      (ρ'' p.2 • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).smulRight p.1
  have hExp : IsBoundaryNormalExpMap3D g₁ Dg₁ 1 T₀ Φ DΦ Φ_t Φ_tt DΦ_t := by
    refine
      { hasFDeriv_Φ := fun p hp => by
          have h1 : HasFDerivWithinAt (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => ρ_ext q.2)
              (ρ' p.2 • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)
              (Metric.sphere 0 1 ×ˢ Icc 0 T₀) p :=
            (hρ_d p.2 hp.2).comp_hasFDerivWithinAt p
              (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivWithinAt
              (fun q hq => hq.2)
          have h2 : HasFDerivWithinAt (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => q.1)
              (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)
              (Metric.sphere 0 1 ×ˢ Icc 0 T₀) p :=
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivWithinAt
          exact h1.smul h2
        cont_DΦ := by
          have h1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => ρ_ext p.2)
              (Metric.sphere 0 1 ×ˢ Icc 0 T₀) :=
            hρ_cont.comp continuousOn_snd fun _ hq => hq.2
          have h2 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => ρ' p.2)
              (Metric.sphere 0 1 ×ˢ Icc 0 T₀) :=
            hρ'_c.comp continuousOn_snd fun _ hq => hq.2
          exact (clm_continuousOn_smul h1 continuousOn_const).add
            (clm_continuousOn_smulRight (clm_continuousOn_smul h2 continuousOn_const)
              continuousOn_fst)
        at_zero := fun x _ => by simp [Φ, hρ_at0]
        vel_eq := fun x _ t _ => by simp [Φ_t, DΦ]
        geo := fun x hx => by
          have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
          refine
            { in_ball := fun t ht => by
                rw [show Φ (x, t) = ρ_ext t • x from rfl, norm_smul, hx1, mul_one,
                  Real.norm_of_nonneg (hρ_in t ht).1]
                exact (hρ_in t ht).2
              hasDeriv_γ := fun t ht => (hρ_d t ht).smul_const x
              hasDeriv_γ' := fun t ht => (hρ'_d t ht).smul_const x
              cont_γ' := hρ'_c.smul continuousOn_const
              cont_γ'' := hρ''_c.smul continuousOn_const
              ode := fun t ht w => by
                have hρ_nn : 0 ≤ ρ_ext t := (hρ_in t ht).1
                have hnorm : ‖ρ_ext t • x‖ = ρ_ext t := by
                  rw [norm_smul, Real.norm_of_nonneg hρ_nn, hx1, mul_one]
                have hxx : inner ℝ x x = 1 := by rw [real_inner_self_eq_norm_sq, hx1]; norm_num
                simp only [Φ, Φ_t, Φ_tt, g₁, Dg₁, koszulForm, add_apply,
                  conformalMetric_apply, radialNormalPerturb3D_apply,
                  smul_apply, innerSL_apply_apply, inner_smul_left,
                  inner_smul_right, conj_trivial, hnorm, hxx, smul_eq_mul, real_inner_comm w x]
                have hcoef : ((n (ρ_ext t)) ^ 2 + ε * (ρ_ext t) ^ 2) * ρ'' t +
                    (20 * ρ_ext t * n (ρ_ext t) + ε * ρ_ext t) * (ρ' t) ^ 2 = 0 := by
                  have hsq : (n (ρ_ext t)) ^ 2 + ε * (ρ_ext t) ^ 2 =
                      (quadRadSpeed ε (ρ_ext t)) ^ 2 :=
                    (sq_sqrt (ha_sq_pos (ρ_ext t)).le).symm
                  rw [hsq]
                  dsimp only [ρ', ρ'', a']
                  field_simp [(ha_pos (ρ_ext t)).ne']
                  ring
                calc _ = (((n (ρ_ext t)) ^ 2 + ε * (ρ_ext t) ^ 2) * ρ'' t +
                      (20 * ρ_ext t * n (ρ_ext t) + ε * ρ_ext t) * (ρ' t) ^ 2) * inner ℝ w x := by
                      ring
                  _ = 0 := by rw [hcoef, zero_mul]
 }
        init_normal := fun x hx => by
          have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
          have hx_B : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
            Metric.sphere_subset_closedBall hx
          have hGx : metricOp3D g₁ x x = (quadRadSpeed ε 1 ^ 2) • x := by
            apply ext_inner_right ℝ
            intro w
            rw [inner_metricOp3D_eq (hg₁_symm x hx_B), inner_smul_left, conj_trivial]
            simp only [g₁, add_apply, conformalMetric_apply,
              radialNormalPerturb3D_apply, hx1, real_inner_self_eq_norm_sq]
            have hsq : quadRadSpeed ε 1 ^ 2 = (n 1) ^ 2 + ε * 1 ^ 2 :=
              sq_sqrt (ha_sq_pos 1).le
            rw [hsq]; ring
          have hInvx : metricOp3DInv g₁ x x = ((quadRadSpeed ε 1 ^ 2)⁻¹) • x := by
            have h1 := congrArg (metricOp3DInv g₁ x) hGx
            rw [metricOp3D_inv_mul_apply (by norm_num : (0 : ℝ) < 1 / 2)
              (hg₁_symm x hx_B) (hg₁_lo x hx_B), map_smul] at h1
            have h2 := congrArg (fun v => (quadRadSpeed ε 1 ^ 2)⁻¹ • v) h1.symm
            simpa [smul_smul, inv_mul_cancel₀ (pow_pos (ha_pos 1) 2).ne'] using h2
          simp only [Φ_t, ρ', hρ_at0, inwardUnitMetricNormal3D, hInvx, inner_smul_right,
            real_inner_self_eq_norm_sq, hx1, one_pow, mul_one, smul_smul]
          congr 1
          rw [sqrt_inv, sqrt_sq (ha_pos 1).le, inv_inv]
          field_simp [(ha_pos 1).ne']
        hasFDeriv_Φ_t := fun p hp => by
          have h1 : HasFDerivWithinAt (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => ρ' q.2)
              (ρ'' p.2 • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)
              (Metric.sphere 0 1 ×ˢ Icc 0 T₀) p :=
            (hρ'_d p.2 hp.2).comp_hasFDerivWithinAt p
              (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivWithinAt
              (fun q hq => hq.2)
          have h2 : HasFDerivWithinAt (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => q.1)
              (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)
              (Metric.sphere 0 1 ×ˢ Icc 0 T₀) p :=
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivWithinAt
          exact h1.smul h2
        schwarz := fun x _ v _ t ht => by
          simpa [DΦ, DΦ_t, ρ', T₀, neg_smul] using (hρ_d t ht).smul_const v }
  have hDF_shell := quadIndex_semigeodesic_shell_contraction hε ha_diff ha_ge hS_sub_T0 hS_lb
    hρ_in hS_ρ
  have hret := exists_exact_outer_shell_semigeodesic_diffeo_3D
    (n := n) (r₀ := 1 / 2) (R := 1) (c₀ := 1 / 2) (θ := 3 / 4)
    (g₁ := g₁) (Dg₁ := Dg₁) (Φ := Φ) (DΦ := DΦ) (Φ_t := Φ_t) (Φ_tt := Φ_tt) (DΦ_t := DΦ_t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn_c_all.continuousOn (fun r _ => by linarith [hn_ge1 r])
    hg₁_symm hg₁_lo hg₁_c hg₁_d
    (by simpa only [show ((1 / 2 : ℝ) / 2) = 1 / 4 by norm_num] using hExp)
    (by simpa only [show ((1 / 2 : ℝ) / 2) = 1 / 4 by norm_num] using hDF_shell)
  simpa only [show ((1 / 2 : ℝ) / 2) = 1 / 4 by norm_num] using hret

end

end MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D
