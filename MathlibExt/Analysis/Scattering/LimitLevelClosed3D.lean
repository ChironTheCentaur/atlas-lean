/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.LimitLevelSmooth3D

/-!
# The limit level map at a closed level (`BR-NL`, `L-B3c` wiring for `closed_limit`)

A coherent family of level maps `Φ σ` at every level `σ ∈ (τ, R]` defines one map `limMap` on the
open shell `τ < ‖z‖ < R`. Given its analytic data there (bounded jets, isometry carrying geodesics,
the jet equation: the outputs of `L-B1`), this file builds a level map at `τ` itself.

* `norm_shellExt_ne`: the extended map `Ψ̄` sends the inner sphere `S_τ` OFF the outer sphere
  `S_R`. A `g₁`-geodesic tangent to the strictly convex `S_τ` enters the shell; its image is a
  `g₂`-geodesic tangent to `S_R` at `Ψ̄ p`, which leaves the ball (strict convexity of `S_R` for
  `g₂`), against `‖Ψ‖ ≤ R`.
* `exists_closed_level_map`: the level map at `τ`. It is `F` (the smooth extension of `Ψ̄` across
  `S_τ`, `LimitLevelSmooth3D`) inside `S_R` glued to `Φ σ₀` (one level map of the family) on
  `σ₀ < ‖z‖`, where the two agree; injective with injective derivative on the compact shell
  `[τ, R]` (`L-B3b` on `[τ, R)`, the sphere `S_R` by `norm_shellExt_ne` and `norm_lt`), hence on an
  open neighbourhood (`exists_open_injOn`), cut down so that it maps its ball side into the ball.
  `IsLevelMap`: on `S_R` it is `Φ σ₀`; `Ψ^* g₂ = g₁` on `(τ, R]` from the family and on `S_τ` by
  continuity; the carried metric is `Φ σ₀`'s near `S_R`.
* `closed_limit_of_jetData`: the skeleton's `closed_limit` field from `PairHyp`, `0 < τ`
  (RULING 29) and `LimitJetData`, the analytic data `L-B1` gives for the common map.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped ContDiff NNReal

@[expose] public section

noncomputable section

set_option maxSynthPendingDepth 3

namespace MathlibExt.Analysis.Scattering.LimitLevelClosed3D

open MathlibExt.Analysis.Scattering.ShortBoundaryChords3D
open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D (geoField)
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D (Form3D)
open MathlibExt.Analysis.Scattering.LimitLevelInjectivity3D
open MathlibExt.Analysis.Scattering.LimitLevelSmooth3D
open MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D (pull)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D (outerShell3D)

/-- Euclidean three-space. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

local instance : CompleteSpace (𝔼 →L[ℝ] 𝔼) := FiniteDimensional.completeSpace ℝ _

section Sphere

variable {Ψ : 𝔼 → 𝔼} {Ψ' : 𝔼 → 𝔼 →L[ℝ] 𝔼} {Ψ'' : 𝔼 → 𝔼 →L[ℝ] 𝔼 →L[ℝ] 𝔼} {τ ρ A B : ℝ}
  {g₁ g₂ : Form3D} {Dg₁ Dg₂ : DForm3D}

/-- `Ψ̄` maps the band into the closed ball when `Ψ` maps the open shell there. -/
theorem norm_shellExt_le (J : ShellJets Ψ Ψ' Ψ'' τ ρ A B) {R : ℝ}
    (himg : ∀ z ∈ openShell τ ρ, ‖Ψ z‖ ≤ R) {p : 𝔼} (hp : p ∈ band τ ρ) :
    ‖shellExt τ ρ Ψ p‖ ≤ R := by
  have : (𝓝[openShell τ ρ] p).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (band_subset_closure J.hτ J.hτρ hp)
  have h := (isClosed_closedBall (x := (0 : 𝔼)) (ε := R)).mem_of_tendsto
    (tendsto_shellExt J.hτ J.hτρ J.d1 J.b1 hp)
    (eventually_nhdsWithin_of_forall fun z hz => mem_closedBall_zero_iff.2 (himg z hz))
  exact mem_closedBall_zero_iff.1 h

/-- **`S_τ` does not reach `S_R`** (coercive form). -/
theorem norm_shellExt_ne_of_coercive (J : ShellJets Ψ Ψ' Ψ'' τ ρ A B)
    (I : ShellIsometry g₁ g₂ Dg₁ Dg₂ Ψ Ψ' Ψ'' τ ρ) (hg₁ : ContDiff ℝ 2 g₁)
    (hg₂ : ContDiff ℝ 2 g₂) (hco₁ : PointwiseCoercive g₁) (hco₂ : PointwiseCoercive g₂)
    (hD₁ : IsDerivField g₁ Dg₁) (hD₂ : IsDerivField g₂ Dg₂)
    (hconv : BoundaryStrictlyConvex g₁ Dg₁ τ) {R : ℝ} (hR : 0 < R)
    (hconv₂ : BoundaryStrictlyConvex g₂ Dg₂ R) (himg : ∀ z ∈ openShell τ ρ, ‖Ψ z‖ ≤ R)
    {p : 𝔼} (hp : ‖p‖ = τ) : ‖shellExt τ ρ Ψ p‖ ≠ R := by
  intro hyR
  have hg₁d : Differentiable ℝ g₁ := hg₁.differentiable (by norm_num)
  have hg₂d : Differentiable ℝ g₂ := hg₂.differentiable (by norm_num)
  have hpb : p ∈ band τ ρ := ⟨hp.ge, hp ▸ J.hτρ⟩
  have hp0 : p ≠ 0 := fun h => by rw [h, norm_zero] at hp; linarith [J.hτ]
  set y := shellExt τ ρ Ψ p with hydef
  have hy0 : y ≠ 0 := fun h => by rw [h, norm_zero] at hyR; linarith
  have iP := injective_shellExt J I hg₁.continuous hg₂.continuous hco₁ hpb
  obtain ⟨u₀, u₀', hpu, hyu, hu0, hLu⟩ := exists_common_image iP
    (L₂ := ContinuousLinearMap.id ℝ 𝔼) (fun _ _ h => h) hp0 hy0
  obtain ⟨-, hunit⟩ := exists_unit_scale hco₁ p hu0
  set c := (Real.sqrt (g₁ p u₀ u₀))⁻¹
  set u := c • u₀
  obtain ⟨γ, γ', ε, h₁, hin⟩ := exists_geod_into J.hτρ hg₁ hco₁ hD₁ hconv hpb (v := u)
    (fun _ => ⟨by rw [inner_smul_right, hpu, mul_zero], hunit⟩)
  set S := imgCurve τ ρ Ψ Ψ' γ γ'
  set w := (shellExt τ ρ Ψ' p : 𝔼 →L[ℝ] 𝔼) u
  have hd := hasDerivWithinAt_imgCurve J I hco₁ hco₂ hg₁d hg₂ hD₁ hD₂ h₁ hpb hin
  have hdA := fun {t : ℝ} (ht : t ∈ Ioo 0 ε) =>
    hasDerivAt_imgCurve J I hco₁ hco₂ hg₁d hg₂d hD₁ hD₂ h₁ hin ht
  have hε2 : 0 < ε / 2 := half_pos h₁.pos
  have hderiv : ∀ t ∈ Icc 0 (ε / 2),
      HasDerivWithinAt S (geoField (gamma g₂) (S t)) (Icc 0 (ε / 2)) t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0]
      exact (hd 0 ⟨le_rfl, h₁.pos⟩).mono Icc_subset_Ici_self
    · exact (hdA ⟨h0, by linarith [ht.2, h₁.pos]⟩).hasDerivWithinAt
  have hG : IsGeodFrom g₂ (fun t => (S t).1) (fun t => (S t).2) y w (ε / 2) :=
    { pos := hε2
      zero := by simp only [S, imgCurve, h₁.zero, y]
      zero' := by simp only [S, imgCurve, h₁.zero, h₁.zero', w]
      deriv := fun t ht => (hasDerivWithinAt_parts (hderiv t ht)).1
      deriv' := fun t ht => (hasDerivWithinAt_parts (hderiv t ht)).2 }
  have hyw : inner ℝ y w = 0 := by
    simp only [w, u, map_smul, hLu, ContinuousLinearMap.id_apply, inner_smul_right, hyu,
      mul_zero]
  have hw : g₂ y w w = 1 := by
    rw [hydef, iso_shellExt J I hg₁.continuous hg₂.continuous hpb u u]; exact hunit
  obtain ⟨ε', hε', hleave⟩ := exists_leaves hg₂ hco₂ hD₂ hconv₂ hG hyR hyw hw
  have hlt := hleave ε' ⟨hε'.1, le_rfl⟩
  have hO := hin ε' ⟨hε'.1, hε'.2.trans (by linarith [h₁.pos])⟩
  have e : (S ε').1 = Ψ (γ ε') := by
    simp only [S, imgCurve]; exact shellExt_eq J.d1 hO
  rw [e] at hlt
  linarith [himg _ hO]

/-- **Metrics positive only on the closed ball**: the coercive blends of `exists_coercive_blend`
carry the isometry and both strict convexities (`S_τ` for `g₁`, `S_R` for `g₂`). -/
theorem exists_blend_data {R : ℝ} (hR : 0 < R) (hρR : ρ ≤ R) (J : ShellJets Ψ Ψ' Ψ'' τ ρ A B)
    (I : ShellIsometry g₁ g₂ Dg₁ Dg₂ Ψ Ψ' Ψ'' τ ρ) (hg₁ : ContDiff ℝ 2 g₁)
    (hg₂ : ContDiff ℝ 2 g₂) (hm₁ : IsMetricOnBall g₁ R) (hm₂ : IsMetricOnBall g₂ R)
    (hD₁ : IsDerivField g₁ Dg₁) (hD₂ : IsDerivField g₂ Dg₂)
    (himg : ∀ z ∈ openShell τ ρ, ‖Ψ z‖ ≤ R) (hconv : BoundaryStrictlyConvex g₁ Dg₁ τ)
    (hconv₂ : BoundaryStrictlyConvex g₂ Dg₂ R) :
    ∃ (G₁ G₂ : Form3D) (DG₁ DG₂ : DForm3D), ContDiff ℝ 2 G₁ ∧ ContDiff ℝ 2 G₂ ∧
      PointwiseCoercive G₁ ∧ PointwiseCoercive G₂ ∧ IsDerivField G₁ DG₁ ∧ IsDerivField G₂ DG₂ ∧
      ShellIsometry G₁ G₂ DG₁ DG₂ Ψ Ψ' Ψ'' τ ρ ∧ BoundaryStrictlyConvex G₁ DG₁ τ ∧
      BoundaryStrictlyConvex G₂ DG₂ R := by
  obtain ⟨G₁, DG₁, hG₁, hco₁, hGD₁, he₁⟩ := exists_coercive_blend hR hg₁ hm₁ hD₁
  obtain ⟨G₂, DG₂, hG₂, hco₂, hGD₂, he₂⟩ := exists_coercive_blend hR hg₂ hm₂ hD₂
  have hzR : ∀ z ∈ (openShell τ ρ : Set 𝔼), ‖z‖ ≤ R := fun z hz => (hz.2.trans_le hρR).le
  have I' : ShellIsometry G₁ G₂ DG₁ DG₂ Ψ Ψ' Ψ'' τ ρ := by
    refine ⟨fun z hz a b => ?_, fun z hz u a ha w => ?_⟩
    · rw [(he₁ z (hzR z hz)).1, (he₂ _ (himg z hz)).1]; exact I.iso z hz a b
    · have ha' : ∀ w, g₁ z a w + koszulForm Dg₁ z u w = 0 := fun w => by
        have := ha w
        rwa [(he₁ z (hzR z hz)).1, koszulForm, (he₁ z (hzR z hz)).2] at this
      have := I.geod z hz u a ha' w
      rwa [← (he₂ _ (himg z hz)).1, koszulForm, ← (he₂ _ (himg z hz)).2] at this
  have hconv' : BoundaryStrictlyConvex G₁ DG₁ τ := by
    intro z v a hz hzv hv ha
    have hzτ : ‖z‖ ≤ R := by rw [hz]; linarith [J.hτρ]
    rw [(he₁ z hzτ).1] at hv ha
    simp only [koszulForm, (he₁ z hzτ).2] at ha
    exact hconv z v a hz hzv hv (fun w => by simpa only [koszulForm] using ha w)
  have hconv₂' : BoundaryStrictlyConvex G₂ DG₂ R := by
    intro z v a hz hzv hv ha
    have hzτ : ‖z‖ ≤ R := hz.le
    rw [(he₂ z hzτ).1] at hv ha
    simp only [koszulForm, (he₂ z hzτ).2] at ha
    exact hconv₂ z v a hz hzv hv (fun w => by simpa only [koszulForm] using ha w)
  exact ⟨G₁, G₂, DG₁, DG₂, hG₁, hG₂, hco₁, hco₂, hGD₁, hGD₂, I', hconv', hconv₂'⟩

/-- **`S_τ` does not reach `S_R`**, for metrics positive on the closed ball only. -/
theorem norm_shellExt_ne {R : ℝ} (hR : 0 < R) (hρR : ρ ≤ R) (J : ShellJets Ψ Ψ' Ψ'' τ ρ A B)
    (I : ShellIsometry g₁ g₂ Dg₁ Dg₂ Ψ Ψ' Ψ'' τ ρ) (hg₁ : ContDiff ℝ 2 g₁)
    (hg₂ : ContDiff ℝ 2 g₂) (hm₁ : IsMetricOnBall g₁ R) (hm₂ : IsMetricOnBall g₂ R)
    (hD₁ : IsDerivField g₁ Dg₁) (hD₂ : IsDerivField g₂ Dg₂)
    (himg : ∀ z ∈ openShell τ ρ, ‖Ψ z‖ ≤ R) (hconv : BoundaryStrictlyConvex g₁ Dg₁ τ)
    (hconv₂ : BoundaryStrictlyConvex g₂ Dg₂ R) {p : 𝔼} (hp : ‖p‖ = τ) :
    ‖shellExt τ ρ Ψ p‖ ≠ R := by
  obtain ⟨G₁, G₂, DG₁, DG₂, hG₁, hG₂, hco₁, hco₂, hGD₁, hGD₂, I', hc₁, hc₂⟩ :=
    exists_blend_data hR hρR J I hg₁ hg₂ hm₁ hm₂ hD₁ hD₂ himg hconv hconv₂
  exact norm_shellExt_ne_of_coercive J I' hG₁ hG₂ hco₁ hco₂ hGD₁ hGD₂ hc₁ hR hc₂ himg hp

/-- `D̄` is injective on the band, for metrics positive on the closed ball only. -/
theorem injective_shellExt_ball {R : ℝ} (hR : 0 < R) (hρR : ρ ≤ R)
    (J : ShellJets Ψ Ψ' Ψ'' τ ρ A B) (I : ShellIsometry g₁ g₂ Dg₁ Dg₂ Ψ Ψ' Ψ'' τ ρ)
    (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂) (hm₁ : IsMetricOnBall g₁ R)
    (hm₂ : IsMetricOnBall g₂ R) (hD₁ : IsDerivField g₁ Dg₁) (hD₂ : IsDerivField g₂ Dg₂)
    (himg : ∀ z ∈ openShell τ ρ, ‖Ψ z‖ ≤ R) (hconv : BoundaryStrictlyConvex g₁ Dg₁ τ)
    (hconv₂ : BoundaryStrictlyConvex g₂ Dg₂ R) {p : 𝔼} (hp : p ∈ band τ ρ) :
    Function.Injective ⇑(shellExt τ ρ Ψ' p : 𝔼 →L[ℝ] 𝔼) := by
  obtain ⟨G₁, G₂, DG₁, DG₂, hG₁, hG₂, hco₁, -, -, -, I', -, -⟩ :=
    exists_blend_data hR hρR J I hg₁ hg₂ hm₁ hm₂ hD₁ hD₂ himg hconv hconv₂
  exact injective_shellExt J I' hG₁.continuous hG₂.continuous hco₁ hp

end Sphere

section Closed

variable {g₁ g₂ : Form3D} {Dg₁ Dg₂ : DForm3D} {R τ : ℝ}

/-- The map of a family of level maps on the open shell `τ < ‖z‖`: at `z`, the level map at the
level `(τ + ‖z‖) / 2`, below `‖z‖`. -/
def limMap (τ : ℝ) (Φ : (σ : ℝ) → ShellEmbedding σ R) (z : 𝔼) : 𝔼 :=
  (Φ ((τ + ‖z‖) / 2)).toFun z

/-- A pullback only sees the germ of the map. -/
theorem pull_congr {f h : 𝔼 → 𝔼} {G : Form3D} {z : 𝔼} (e : f =ᶠ[𝓝 z] h) :
    pull f G z = pull h G z := by
  simp only [pull, e.eq_of_nhds, e.fderiv_eq]

/-- Coherence, symmetric form: two levels below `‖w‖ ≤ R` give the same value at `w`. -/
theorem coh_eq {Φ : (σ : ℝ) → ShellEmbedding σ R}
    (hcoh : ∀ σ ∈ Ioc τ R, ∀ σ' ∈ Ioc τ R, σ ≤ σ' → ∀ z ∈ outerShell3D σ' R,
      (Φ σ).toFun z = (Φ σ').toFun z ∧ fderiv ℝ (Φ σ).toFun z = fderiv ℝ (Φ σ').toFun z)
    {σ σ' : ℝ} (hσ : σ ∈ Ioc τ R) (hσ' : σ' ∈ Ioc τ R) {w : 𝔼} (h1 : σ ≤ ‖w‖) (h2 : σ' ≤ ‖w‖)
    (hw : ‖w‖ ≤ R) : (Φ σ).toFun w = (Φ σ').toFun w := by
  rcases le_total σ σ' with h | h
  · exact (hcoh σ hσ σ' hσ' h w ⟨h2, hw⟩).1
  · exact ((hcoh σ' hσ' σ hσ h w ⟨h1, hw⟩).1).symm

theorem mid_mem {z : 𝔼} (hz : z ∈ (openShell τ R : Set 𝔼)) : (τ + ‖z‖) / 2 ∈ Ioc τ R :=
  ⟨by linarith [hz.1], by linarith [hz.1, hz.2]⟩

/-- Near a point of the open shell, `limMap` is ONE level map of the family. -/
theorem limMap_eventuallyEq {Φ : (σ : ℝ) → ShellEmbedding σ R}
    (hcoh : ∀ σ ∈ Ioc τ R, ∀ σ' ∈ Ioc τ R, σ ≤ σ' → ∀ z ∈ outerShell3D σ' R,
      (Φ σ).toFun z = (Φ σ').toFun z ∧ fderiv ℝ (Φ σ).toFun z = fderiv ℝ (Φ σ').toFun z)
    {z : 𝔼} (hz : z ∈ (openShell τ R : Set 𝔼)) :
    limMap τ Φ =ᶠ[𝓝 z] (Φ ((τ + ‖z‖) / 2)).toFun := by
  have hU : IsOpen {w : 𝔼 | (τ + ‖z‖) / 2 < ‖w‖ ∧ ‖w‖ < R} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  filter_upwards [hU.mem_nhds ⟨by linarith [hz.1], hz.2⟩] with w hw
  have hwO : w ∈ (openShell τ R : Set 𝔼) := ⟨by linarith [hz.1, hw.1], hw.2⟩
  exact coh_eq hcoh (mid_mem hwO) (mid_mem hz) (by linarith [hwO.1]) hw.1.le hw.2.le

/-- **`L-B3c` wiring: the limit level map at a closed level.** A coherent family of level maps at
every level of `(τ, R]` (the hypotheses of the skeleton's `closed_limit`), whose common map
`limMap` on the open shell `τ < ‖z‖ < R` has the analytic data of `L-B1` (bounded jets,
isometry carrying geodesics, the jet equation with `C^∞` coefficients near the closed band and its
image), and a strictly convex `S_τ` for `g₁` and `S_R` for `g₂`, gives a level map AT `τ`. -/
theorem exists_closed_level_map (ψ₀ : ShellEmbedding R R)
    (hψ₀ : ∀ z : 𝔼, ‖z‖ = R → ψ₀.toFun z = z) (hτ : 0 < τ) (hτR : τ < R)
    (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂) (hm₁ : IsMetricOnBall g₁ R)
    (hm₂ : IsMetricOnBall g₂ R) (hD₁ : IsDerivField g₁ Dg₁) (hD₂ : IsDerivField g₂ Dg₂)
    (hconv : BoundaryStrictlyConvex g₁ Dg₁ τ) (hconv₂ : BoundaryStrictlyConvex g₂ Dg₂ R)
    (Φ : (σ : ℝ) → ShellEmbedding σ R) (hΦ : ∀ σ ∈ Ioc τ R, IsLevelMap g₁ g₂ ψ₀ σ (Φ σ))
    (hcoh : ∀ σ ∈ Ioc τ R, ∀ σ' ∈ Ioc τ R, σ ≤ σ' → ∀ z ∈ outerShell3D σ' R,
      (Φ σ).toFun z = (Φ σ').toFun z ∧ fderiv ℝ (Φ σ).toFun z = fderiv ℝ (Φ σ').toFun z)
    {A B : ℝ}
    (J : ShellJets (limMap τ Φ) (fderiv ℝ (limMap τ Φ)) (fderiv ℝ (fderiv ℝ (limMap τ Φ))) τ R A B)
    (I : ShellIsometry g₁ g₂ Dg₁ Dg₂ (limMap τ Φ) (fderiv ℝ (limMap τ Φ))
      (fderiv ℝ (fderiv ℝ (limMap τ Φ))) τ R)
    {Γ₁ Γ₂ : 𝔼 → 𝔼 →L[ℝ] 𝔼 →L[ℝ] 𝔼}
    (hjet : ∀ z ∈ openShell τ R, ∀ u w, fderiv ℝ (fderiv ℝ (limMap τ Φ)) z u w =
      Γ₂ (limMap τ Φ z) (fderiv ℝ (limMap τ Φ) z u) (fderiv ℝ (limMap τ Φ) z w) -
        fderiv ℝ (limMap τ Φ) z (Γ₁ z u w))
    {U₁ U₂ : Set 𝔼} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hΓ₁ : ContDiffOn ℝ ∞ Γ₁ U₁) (hΓ₂ : ContDiffOn ℝ ∞ Γ₂ U₂)
    {s₀ : ℝ} (hs₀ : 0 < s₀) (hs₀R : τ + s₀ < R)
    (h₁ : ∀ z : 𝔼, τ ≤ ‖z‖ → ‖z‖ ≤ τ + s₀ → z ∈ U₁)
    (h₂ : ∀ z : 𝔼, τ ≤ ‖z‖ → ‖z‖ ≤ τ + s₀ → shellExt τ R (limMap τ Φ) z ∈ U₂) :
    ∃ Ψ : ShellEmbedding τ R, IsLevelMap g₁ g₂ ψ₀ τ Ψ := by
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hR : 0 < R := hτ.trans hτR
  set Ψ := limMap τ Φ with hΨdef
  -- local facts about `Ψ` on the open shell
  have hloc := fun {z : 𝔼} (hz : z ∈ (openShell τ R : Set 𝔼)) => limMap_eventuallyEq hcoh hz
  have hΨs : ContDiffOn ℝ ∞ Ψ (openShell τ R) := fun z hz => by
    have hm := mid_mem hz
    have hzs : z ∈ (Φ ((τ + ‖z‖) / 2)).source :=
      (Φ _).shell_subset ⟨by linarith [hz.1], hz.2.le⟩
    exact (((Φ _).contDiffOn.contDiffAt ((Φ _).isOpen_source.mem_nhds hzs)).congr_of_eventuallyEq
      (hloc hz)).contDiffWithinAt
  have hval : ∀ z ∈ (openShell τ R : Set 𝔼), Ψ z = (Φ ((τ + ‖z‖) / 2)).toFun z :=
    fun z hz => (hloc hz).eq_of_nhds
  have hzsrc : ∀ z ∈ (openShell τ R : Set 𝔼), z ∈ (Φ ((τ + ‖z‖) / 2)).source :=
    fun z hz => (Φ _).shell_subset ⟨by linarith [hz.1], hz.2.le⟩
  have himg : ∀ z ∈ openShell τ R, ‖Ψ z‖ ≤ R := fun z hz => by
    rw [hval z hz]; exact (Φ _).mapsTo_ball z (hzsrc z hz) hz.2.le
  have hinj : InjOn Ψ (openShell τ R) := by
    intro x hx y hy hxy
    set σ := (τ + min ‖x‖ ‖y‖) / 2 with hσd
    have hmin : τ < min ‖x‖ ‖y‖ := lt_min hx.1 hy.1
    have hσ : σ ∈ Ioc τ R :=
      ⟨by rw [hσd]; linarith, by rw [hσd]; linarith [min_le_left ‖x‖ ‖y‖, hx.2]⟩
    have hσx : σ ≤ ‖x‖ := by rw [hσd]; linarith [min_le_left ‖x‖ ‖y‖]
    have hσy : σ ≤ ‖y‖ := by rw [hσd]; linarith [min_le_right ‖x‖ ‖y‖]
    have ex : Ψ x = (Φ σ).toFun x := by
      rw [hval x hx]; exact coh_eq hcoh (mid_mem hx) hσ (by linarith [hx.1]) hσx hx.2.le
    have ey : Ψ y = (Φ σ).toFun y := by
      rw [hval y hy]; exact coh_eq hcoh (mid_mem hy) hσ (by linarith [hy.1]) hσy hy.2.le
    rw [ex, ey] at hxy
    exact (Φ σ).injOn ((Φ σ).shell_subset ⟨hσx, hx.2.le⟩) ((Φ σ).shell_subset ⟨hσy, hy.2.le⟩) hxy
  have hg₁2 : ContDiff ℝ 2 g₁ := hg₁.of_le h2
  have hg₂2 : ContDiff ℝ 2 g₂ := hg₂.of_le h2
  have hbinj : InjOn (shellExt τ R Ψ) (band τ R) :=
    injOn_shellExt_ball hR le_rfl J I hg₁2 hg₂2 hm₁ hm₂ hD₁ hD₂ himg hconv hinj
  have hbD : ∀ z ∈ band τ R, Function.Injective ⇑(shellExt τ R (fderiv ℝ Ψ) z : 𝔼 →L[ℝ] 𝔼) :=
    fun z hz => injective_shellExt_ball hR le_rfl J I hg₁2 hg₂2 hm₁ hm₂ hD₁ hD₂ himg hconv
      hconv₂ hz
  have hSτ : ∀ p : 𝔼, ‖p‖ = τ → ‖shellExt τ R Ψ p‖ < R := fun p hp =>
    lt_of_le_of_ne (norm_shellExt_le J himg ⟨hp.ge, hp ▸ hτR⟩)
      (norm_shellExt_ne hR le_rfl J I hg₁2 hg₂2 hm₁ hm₂ hD₁ hD₂ himg hconv hconv₂ hp)
  -- the smooth embedding near the closed band `[τ, ρ']`
  set σ₀ := (τ + R) / 2 with hσ₀def
  set ρ' := (σ₀ + R) / 2 with hρ'def
  have hσ₀ : σ₀ ∈ Ioc τ R := ⟨by linarith, by linarith⟩
  have hσ₀ρ' : σ₀ < ρ' := by linarith
  have hρ'R : ρ' < R := by linarith
  obtain ⟨F, W, hWo, hCW, hWsub, hFW, hFinj, hFD, hFb⟩ := exists_embedding_extension J hΨs hjet
    hU₁ hU₂ hΓ₁ hΓ₂ hs₀ hs₀R h₁ h₂ hbinj hbD hρ'R
  set Φ₀ := Φ σ₀
  -- `F` is `Φ₀` on `σ₀ ≤ ‖z‖ < R`
  have hFΦ : ∀ z : 𝔼, σ₀ ≤ ‖z‖ → ‖z‖ < R → F z = Φ₀.toFun z := by
    intro z h1 h2'
    have hzO : z ∈ (openShell τ R : Set 𝔼) := ⟨by linarith, h2'⟩
    rw [(hFb z (openShell_subset_band _ _ hzO)).1, shellExt_eq J.d1 hzO, hval z hzO]
    exact coh_eq hcoh (mid_mem hzO) hσ₀ (by linarith [hzO.1]) h1 h2'.le
  classical
  set G : 𝔼 → 𝔼 := fun z => if ‖z‖ < R then F z else Φ₀.toFun z with hGdef
  have hGF : ∀ z : 𝔼, ‖z‖ < R → G =ᶠ[𝓝 z] F := fun z hz => by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
    simp only [G, show ‖w‖ < R from hw, ↓reduceIte]
  have hGΦ : ∀ z : 𝔼, σ₀ < ‖z‖ → G =ᶠ[𝓝 z] Φ₀.toFun := fun z hz => by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
    by_cases hwR : ‖w‖ < R
    · simp only [G, hwR, ↓reduceIte]; exact hFΦ w (le_of_lt hw) hwR
    · simp only [G, hwR, ↓reduceIte]
  have hGeq : ∀ z ∈ band τ R, G z = shellExt τ R Ψ z := fun z hz => by
    simp only [G, hz.2, ↓reduceIte]; exact (hFb z hz).1
  set O : Set 𝔼 := (W ∩ ball 0 R) ∪ (Φ₀.source ∩ {z | σ₀ < ‖z‖})
  have hOo : IsOpen O := (hWo.inter isOpen_ball).union
    (Φ₀.isOpen_source.inter (isOpen_lt continuous_const continuous_norm))
  set C : Set 𝔼 := outerShell3D τ R
  have hCO : C ⊆ O := by
    intro z hz
    by_cases hzρ : ‖z‖ ≤ ρ'
    · exact Or.inl ⟨hCW ⟨hz.1, hzρ⟩, by rw [mem_ball_zero_iff]; linarith⟩
    · push Not at hzρ
      exact Or.inr ⟨Φ₀.shell_subset ⟨by linarith, hz.2⟩, by change σ₀ < ‖z‖; linarith⟩
  have hGat : ∀ z ∈ O, ContDiffAt ℝ ∞ G z := by
    rintro z (⟨hzW, hzB⟩ | ⟨hzS, hzσ⟩)
    · rw [mem_ball_zero_iff] at hzB
      exact (hFW.contDiffAt (hWo.mem_nhds hzW)).congr_of_eventuallyEq (hGF z hzB)
    · exact (Φ₀.contDiffOn.contDiffAt (Φ₀.isOpen_source.mem_nhds hzS)).congr_of_eventuallyEq
        (hGΦ z hzσ)
  have hGO : ContDiffOn ℝ ∞ G O := fun z hz => (hGat z hz).contDiffWithinAt
  have hCc : IsCompact C := (isCompact_closedBall (0 : 𝔼) R).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    (fun z hz => mem_closedBall_zero_iff.2 hz.2)
  have hGR : ∀ z : 𝔼, ‖z‖ = R → G z = z := fun z hz => by
    rw [(hGΦ z (by rw [hz]; linarith)).eq_of_nhds, ((hΦ σ₀ hσ₀).1 z hz).1, hψ₀ z hz]
  -- strictly inside the ball off `S_R`
  have hGlt : ∀ z ∈ C, ‖z‖ < R → ‖G z‖ < R := by
    intro z hz hzR
    rw [hGeq z ⟨hz.1, hzR⟩]
    rcases eq_or_lt_of_le hz.1 with h | h
    · exact hSτ z h.symm
    · have hzO : z ∈ (openShell τ R : Set 𝔼) := ⟨h, hzR⟩
      rw [shellExt_eq J.d1 hzO, hval z hzO]
      exact (hΦ _ (mid_mem hzO)).norm_lt hψ₀ (mid_mem hzO).2 (hzsrc z hzO) hzR
  have hinjC : InjOn G C := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hx.2 with hxR | hxR <;> rcases eq_or_lt_of_le hy.2 with hyR | hyR
    · rw [hGR x hxR, hGR y hyR] at hxy; exact hxy
    · have := hGlt y hy hyR; rw [← hxy, hGR x hxR, hxR] at this; exact absurd this (lt_irrefl _)
    · have := hGlt x hx hxR; rw [hxy, hGR y hyR, hyR] at this; exact absurd this (lt_irrefl _)
    · rw [hGeq x ⟨hx.1, hxR⟩, hGeq y ⟨hy.1, hyR⟩] at hxy
      exact hbinj ⟨hx.1, hxR⟩ ⟨hy.1, hyR⟩ hxy
  have hDC : ∀ z ∈ C, Function.Injective (fderiv ℝ G z) := by
    intro z hz
    by_cases hzρ : ‖z‖ ≤ ρ'
    · rw [(hGF z (by linarith)).fderiv_eq]; exact hFD z (hCW ⟨hz.1, hzρ⟩)
    · push Not at hzρ
      rw [(hGΦ z (by linarith)).fderiv_eq]
      exact Φ₀.fderiv_injective z (Φ₀.shell_subset ⟨by linarith, hz.2⟩)
  obtain ⟨W₂, hW₂o, hCW₂, hW₂O, hW₂inj, hW₂D⟩ :=
    exists_open_injOn hOo hCc hCO (hGO.of_le (by exact_mod_cast le_top)) hinjC hDC
  have hGc : ContinuousOn G W₂ := (hGO.mono hW₂O).continuousOn
  set S : Set 𝔼 := (W₂ ∩ G ⁻¹' ball 0 R) ∪ (W₂ ∩ {z | τ < ‖z‖})
  have hSo : IsOpen S := (hGc.isOpen_inter_preimage hW₂o isOpen_ball).union
    (hW₂o.inter (isOpen_lt continuous_const continuous_norm))
  have hCS : C ⊆ S := by
    intro z hz
    rcases eq_or_lt_of_le hz.1 with h | h
    · refine Or.inl ⟨hCW₂ hz, ?_⟩
      rw [mem_preimage, mem_ball_zero_iff]
      exact hGlt z hz (by rw [← h]; exact hτR)
    · exact Or.inr ⟨hCW₂ hz, h⟩
  have hSW₂ : S ⊆ W₂ := union_subset inter_subset_left inter_subset_left
  let Ψf : ShellEmbedding τ R :=
    { toFun := G
      source := S
      isOpen_source := hSo
      shell_subset := hCS
      contDiffOn := hGO.mono (hSW₂.trans hW₂O)
      injOn := hW₂inj.mono hSW₂
      fderiv_injective := fun z hz => hW₂D z (hSW₂ hz)
      mapsTo_ball := by
        rintro z (⟨-, hzB⟩ | ⟨hzW, hzτ⟩) hzR
        · rw [mem_preimage, mem_ball_zero_iff] at hzB; exact hzB.le
        · rcases eq_or_lt_of_le hzR with h | h
          · rw [hGR z h, h]
          · exact (hGlt z ⟨hzτ.le, hzR⟩ h).le }
  refine ⟨Ψf, ⟨fun z hz => ?_, fun z hz => ?_, ?_⟩⟩
  · -- clause 1: on `S_R` the map is `Φ₀`
    have e := hGΦ z (by rw [hz]; linarith)
    change G z = ψ₀.toFun z ∧ fderiv ℝ G z = fderiv ℝ ψ₀.toFun z
    rw [e.eq_of_nhds, e.fderiv_eq]
    exact (hΦ σ₀ hσ₀).1 z hz
  · -- clause 2: `Ψ^* g₂ = g₁` on `[τ, R]`
    change pull G g₂ z = g₁ z
    have inner : ∀ w ∈ (openShell τ R : Set 𝔼), pull G g₂ w = g₁ w := by
      intro w hw
      have e : G =ᶠ[𝓝 w] (Φ ((τ + ‖w‖) / 2)).toFun := by
        have eF := hGF w hw.2
        have eB : F =ᶠ[𝓝 w] Ψ := by
          filter_upwards [(isOpen_openShell τ R).mem_nhds hw] with v hv
          rw [(hFb v (openShell_subset_band _ _ hv)).1, shellExt_eq J.d1 hv]
        exact eF.trans (eB.trans (hloc hw))
      rw [pull_congr e]
      exact (hΦ _ (mid_mem hw)).2.1 w ⟨by linarith [hw.1], hw.2.le⟩
    rcases eq_or_lt_of_le hz.2 with hzR | hzR
    · rw [pull_congr (hGΦ z (by rw [hzR]; linarith))]
      exact (hΦ σ₀ hσ₀).2.1 z ⟨by rw [hzR]; linarith, hz.2⟩
    rcases eq_or_lt_of_le hz.1 with hzτ | hzτ
    · -- on `S_τ` by continuity
      have hbW : band τ R ⊆ W₂ := fun v hv => hCW₂ ⟨hv.1, hv.2.le⟩
      have hGd : ContinuousOn (fderiv ℝ G) W₂ :=
        (hGO.mono hW₂O).continuousOn_fderiv_of_isOpen hW₂o (by simp)
      ext u w
      have hc1 : ContinuousOn (fun v => pull G g₂ v u w) (band τ R) := by
        have : ContinuousOn (fun v => g₂ (G v) (fderiv ℝ G v u) (fderiv ℝ G v w)) W₂ :=
          ((hg₂.continuous.comp_continuousOn hGc).clm_apply
            (hGd.clm_apply continuousOn_const)).clm_apply (hGd.clm_apply continuousOn_const)
        exact this.mono hbW
      have hc2 : ContinuousOn (fun v => g₁ v u w) (band τ R) :=
        ((hg₁.continuous.clm_apply continuous_const).clm_apply continuous_const).continuousOn
      have heq : EqOn (fun v => pull G g₂ v u w) (fun v => g₁ v u w) (openShell τ R) :=
        fun v hv => by simp only [inner v hv]
      exact heq.of_subset_closure hc1 hc2 (openShell_subset_band _ _)
        (band_subset_closure hτ hτR) ⟨hz.1, hzR⟩
    · exact inner z ⟨hzτ, hzR⟩
  · -- clause 3: the carried metric is smooth near `S_R`
    obtain ⟨V₀, hV₀o, hV₀, hV₀c⟩ := (hΦ σ₀ hσ₀).2.2
    refine ⟨V₀ ∩ S ∩ Φ₀.source ∩ {z | σ₀ < ‖z‖}, ((hV₀o.inter hSo).inter
      Φ₀.isOpen_source).inter (isOpen_lt continuous_const continuous_norm), fun z hz => ?_, ?_⟩
    · have hzR : ‖z‖ = R := by simpa using hz
      exact ⟨⟨⟨hV₀ hz, hCS ⟨by rw [hzR]; exact hτR.le, hzR.le⟩⟩,
        Φ₀.shell_subset ⟨by rw [hzR]; exact hσ₀.2, hzR.le⟩⟩, by change σ₀ < ‖z‖; linarith⟩
    · refine (hV₀c.mono fun z (hz : z ∈ V₀ ∩ S ∩ Φ₀.source ∩ {z | σ₀ < ‖z‖}) =>
        hz.1.1.1).congr fun z hz => ?_
      have hzS : z ∈ Ψf.source := hz.1.1.2
      have hzΦ : z ∈ Φ₀.source := hz.1.2
      by_cases hzR : ‖z‖ ≤ R
      · rw [carried_eq_pull Ψf hzS hzR, carried_eq_pull Φ₀ hzΦ hzR]
        exact pull_congr (hGΦ z hz.2)
      · push Not at hzR
        rw [carried_eq_of_lt _ hzR, carried_eq_of_lt _ hzR]

/-- `L-B1`'s output for the common map of a family on the open shell `τ < ‖z‖ < R`, in the form
`exists_closed_level_map` uses: bounded jets, isometry carrying geodesics, and the jet equation
with coefficients `C^∞` near the closed gluing band `[τ, τ + s₀]` and its image. -/
def LimitJetData (g₁ g₂ : Form3D) (Dg₁ Dg₂ : DForm3D) (τ R : ℝ)
    (Φ : (σ : ℝ) → ShellEmbedding σ R) : Prop :=
  ∃ A B : ℝ, ShellJets (limMap τ Φ) (fderiv ℝ (limMap τ Φ)) (fderiv ℝ (fderiv ℝ (limMap τ Φ)))
      τ R A B ∧
    ShellIsometry g₁ g₂ Dg₁ Dg₂ (limMap τ Φ) (fderiv ℝ (limMap τ Φ))
      (fderiv ℝ (fderiv ℝ (limMap τ Φ))) τ R ∧
    ∃ (Γ₁ Γ₂ : 𝔼 → 𝔼 →L[ℝ] 𝔼 →L[ℝ] 𝔼) (U₁ U₂ : Set 𝔼) (s₀ : ℝ),
      (∀ z ∈ openShell τ R, ∀ u w, fderiv ℝ (fderiv ℝ (limMap τ Φ)) z u w =
        Γ₂ (limMap τ Φ z) (fderiv ℝ (limMap τ Φ) z u) (fderiv ℝ (limMap τ Φ) z w) -
          fderiv ℝ (limMap τ Φ) z (Γ₁ z u w)) ∧
      IsOpen U₁ ∧ IsOpen U₂ ∧ ContDiffOn ℝ ∞ Γ₁ U₁ ∧ ContDiffOn ℝ ∞ Γ₂ U₂ ∧ 0 < s₀ ∧
      τ + s₀ < R ∧ (∀ z : 𝔼, τ ≤ ‖z‖ → ‖z‖ ≤ τ + s₀ → z ∈ U₁) ∧
      ∀ z : 𝔼, τ ≤ ‖z‖ → ‖z‖ ≤ τ + s₀ → shellExt τ R (limMap τ Φ) z ∈ U₂

/-- **The skeleton's `closed_limit`, from `L-B1`'s data.** The field's statement, with `0 < τ`
(RULING 29) and `LimitJetData` (the jets and Christoffel coefficients of the common map) as the
only extra inputs. -/
theorem closed_limit_of_jetData {r₀ : ℝ} (H : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R)
    (ψ₀ : ShellEmbedding R R) (hψ₀ : GoodFirstGauge g₁ g₂ ψ₀) (τ : ℝ) (hτI : τ ∈ Ico r₀ R)
    (hτ : 0 < τ)
    (Φ : (σ : ℝ) → ShellEmbedding σ R) (hΦ : ∀ σ ∈ Ioc τ R, IsLevelMap g₁ g₂ ψ₀ σ (Φ σ))
    (hcoh : ∀ σ ∈ Ioc τ R, ∀ σ' ∈ Ioc τ R, σ ≤ σ' → ∀ z ∈ outerShell3D σ' R,
      (Φ σ).toFun z = (Φ σ').toFun z ∧ fderiv ℝ (Φ σ).toFun z = fderiv ℝ (Φ σ').toFun z)
    (hJ : LimitJetData g₁ g₂ Dg₁ Dg₂ τ R Φ) :
    ∃ Ψ : ShellEmbedding τ R, IsLevelMap g₁ g₂ ψ₀ τ Ψ := by
  obtain ⟨A, B, J, I, Γ₁, Γ₂, U₁, U₂, s₀, hjet, hU₁, hU₂, hΓ₁, hΓ₂, hs₀, hs₀R, h₁, h₂⟩ := hJ
  obtain ⟨κ, hκ, hfol⟩ := H.foliation₁
  have hconv : BoundaryStrictlyConvex g₁ Dg₁ τ := fun z v a hz hzv hv ha =>
    hκ.trans_le (hfol τ ⟨hτI.1, hτI.2.le⟩ hτ z v a hz hzv hv ha)
  exact exists_closed_level_map ψ₀ hψ₀.1 hτ hτI.2 H.smooth₁ H.smooth₂ H.metric₁ H.metric₂ H.deriv₁
    H.deriv₂ hconv H.convex₂ Φ hΦ hcoh J I hjet hU₁ hU₂ hΓ₁ hΓ₂ hs₀ hs₀R h₁ h₂

end Closed

end MathlibExt.Analysis.Scattering.LimitLevelClosed3D
