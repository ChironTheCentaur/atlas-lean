/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricGlobalIsometry3D
public import MathlibExt.Analysis.Scattering.MetricFirstVariation3D

/-!
# The exponential domains match from boundary lens data (BR2-global, rung 4b)

Rung 3c-2 (`MetricGlobalIsometry3D`) extends a local isometry `Ψ` near `p` to
`Φ = exp^g_{Ψ p} ∘ λ ∘ (exp^ĝ_p)⁻¹` on the region where the `λ`-matched `g`-geodesics stay in
`g`'s simple set. Here the base point is a point `y` of the open bottom face `x₀ = -L/2` of the
cube `Q = Q_L`, both metrics are simple on open sets containing the closed cube, and `λ` is any
linear map `A` that matches the **lens data at `y`**: inward unit covectors go to inward unit
covectors with the same travel time through `Q`. (From equal boundary distances, the travel times
agree by `unitTravelTime_eq_of_boundaryDist_eq_tangential`.)

## Main results
* `inward_of_chord_mem_closure`: a unit geodesic from a bottom-face point that stays in the closed
  cube starts with velocity `x₀`-component `≥ 0`.
* `chord_mem_closure_of_lens`: for every `x` of the closed cube, the `g`-geodesic segment from `y`
  along `A ((exp^ĝ_y)⁻¹ x)` stays in the closed cube. Strictly inward directions: lens data.
  The rest (directions tangent to the face): density and closedness.

Known mathematics (Lassas–Sharafutdinov–Uhlmann 2003); formalization only.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology Metric Function
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.BoundaryLensMatch3D

open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
  MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

noncomputable section

local notation "E3" => Ed 3

/-! ## Inward start of a chord -/

section Inward

variable {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- The `x₀`-component of the position along the flow has derivative `(G y θ)₀` at time `0`. -/
lemma hasDerivAt_flow_coord0 {y θ : E3} (hyR : ‖y‖ ≤ R) (hθ : metricHam G (y, θ) = 1 / 2) :
    HasDerivAt (fun s => (metricFlow hG hR s (y, θ)).1 0) ((G y θ) 0) 0 := by
  have h := hamFlow_hasDerivAt_field (contDiff_metricHam hG.smooth) hR
    (isCoerciveOn_metricHam hG R) (q := (y, θ)) (by rw [hθ]; norm_num) (t := 0)
    (by rw [hamFlow_zero]; exact hyR)
  set P : (E3 × E3) →L[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 3)).comp
    (ContinuousLinearMap.fst ℝ E3 E3)
  have h2 := P.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  rw [hamFlow_zero] at h2
  convert h2 using 1
  · rfl
  · change ((G y θ) 0) = (hamField (metricHam G) (y, θ)).1 0
    rw [show (hamField (metricHam G) (y, θ)).1 = momGrad (metricHam G) (y, θ) from rfl,
      momGrad_metricHam hG]

/-- A unit geodesic from a point of the bottom face `x₀ = -L/2` that stays in the closed cube for
a positive time starts with `x₀`-velocity `(G y θ)₀ ≥ 0`. -/
lemma inward_of_chord_mem_closure {L : ℝ} {y θ : E3} (hy : y 0 = -(L / 2)) (hyR : ‖y‖ ≤ R)
    (hθ : metricHam G (y, θ) = 1 / 2) {T : ℝ} (hT : 0 < T)
    (hin : ∀ t ∈ Icc 0 T, (metricFlow hG hR t (y, θ)).1 ∈ closure (openCube 3 L)) :
    0 ≤ (G y θ) 0 := by
  by_contra hneg
  push Not at hneg
  have hd := hasDerivAt_flow_coord0 hG hR hyR hθ
  have hsl := hd.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • ((metricFlow hG hR (0 + t) (y, θ)).1 0 -
      (metricFlow hG hR 0 (y, θ)).1 0) < 0 := hsl (Iio_mem_nhds hneg)
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < T := nhdsWithin_le_nhds (Iio_mem_nhds hT)
  obtain ⟨t, ⟨ht, htT⟩, htpos⟩ := ((hev.and hev2).and self_mem_nhdsWithin).exists
  have htpos' : (0 : ℝ) < t := htpos
  rw [zero_add, metricFlow_zero, smul_eq_mul] at ht
  have hlt : (metricFlow hG hR t (y, θ)).1 0 < y 0 := by
    by_contra hge
    push Not at hge
    have : 0 ≤ t⁻¹ * ((metricFlow hG hR t (y, θ)).1 0 - y 0) :=
      mul_nonneg (inv_nonneg.2 htpos'.le) (by linarith)
    linarith
  have hmem := closure_openCube_subset L (hin t ⟨htpos'.le, htT.le⟩) 0
  have := neg_abs_le ((metricFlow hG hR t (y, θ)).1 0)
  linarith

end Inward

/-! ## The matched exponential domain -/

section Domain

variable {G Gh : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) (hGh : IsCometric Gh) {R : ℝ}
  (hR : 0 < R)

/-- Covectors at `y` whose `g`-geodesic segment `s ↦ exp_y(s ξ)`, `s ∈ [0, 1]`, stays in `K`. -/
def segIn (y : E3) (K : Set E3) : Set E3 :=
  {ξ | ∀ s ∈ Icc (0 : ℝ) 1, metricExp hG hR y (s • ξ) ∈ K}

lemma isClosed_segIn {y : E3} (hyR : ‖y‖ < R) {K : Set E3} (hK : IsClosed K) :
    IsClosed (segIn hG hR y K) := by
  have : segIn hG hR y K = ⋂ s ∈ Icc (0 : ℝ) 1, (fun ξ => metricExp hG hR y (s • ξ)) ⁻¹' K := by
    ext; simp [segIn]
  rw [this]
  exact isClosed_biInter fun s _ =>
    hK.preimage ((continuous_metricExp hG hR hyR).comp (continuous_const_smul s))

lemma faceSign_false : faceSign false = -1 := by simp [faceSign]

include hG hGh in
/-- **The matched domain contains the cube.** Let `ĝ` be simple on an open `Û ⊇ Q̄` and
cube-convex, both metrics band non-trapping, `y` a point of the bottom face, and `A` a linear map
sending `ĝ`-unit covectors at `y` to `g`-unit ones, scaling the inward velocity component by
`a > 0`, and preserving travel times of inward unit data (the lens data at `y`). Then for every
`x ∈ Q̄` the `g`-geodesic segment from `y` along `A ((exp^ĝ_y)⁻¹ x)` stays in `Q̄`. -/
theorem chord_mem_closure_of_lens {L : ℝ} (hL : 0 < L) (hRL : Real.sqrt 3 * L / 2 ≤ R)
    {Uh : Set E3} {Th : ℝ} (hUho : IsOpen Uh) (hUhb : Uh ⊆ closedBall 0 R)
    (hUhs : IsSimplyConnected Uh) (hconjh : MetricNoConjugatePointsOn hGh hR Uh)
    (hconvh : IsMetricPolarConvexOn hGh hR Uh) (hNTh : IsMetricNonTrappingOn hGh hR Uh Th)
    (hQUh : closure (openCube 3 L) ⊆ Uh) (hcubeh : IsMetricCubeConvex hGh hR L)
    (hNTbh : IsNonTrappingBandMetric hGh hR L (1 / 2) (1 / 2))
    (hNTb : IsNonTrappingBandMetric hG hR L (1 / 2) (1 / 2))
    {y : E3} (hy : y ∈ openFace L 0 false) (hyR : ‖y‖ < R)
    (A : E3 →L[ℝ] E3) (hA1 : ∀ θ, metricHam G (y, A θ) = metricHam Gh (y, θ))
    {a : ℝ} (ha : 0 < a) (hA3 : ∀ θ, (G y (A θ)) 0 = a * (Gh y θ) 0)
    (hlens : ∀ θ, (y, θ) ∈ unitInflow (G := Gh) L →
      metricTravelTime hGh hR L (y, θ) = metricTravelTime hG hR L (y, A θ)) :
    ∀ x ∈ closure (openCube 3 L),
      A (invFunOn (metricExp hGh hR y) (metricExpDomain hGh hR y Uh) x) ∈
        segIn hG hR y (closure (openCube 3 L)) := by
  set Q := closure (openCube 3 L) with hQ
  set inv := invFunOn (metricExp hGh hR y) (metricExpDomain hGh hR y Uh) with hinv
  have hyQ : y ∈ Q := frontier_subset_closure (openFace_subset_frontier hL 0 false hy)
  have hyUh := hQUh hyQ
  have hB := bijOn_metricExp_expDomain hGh hR hUho hUhb hUhs hconjh hconvh hNTh hyUh
  have hinvc : ContinuousOn inv Uh :=
    (contDiffOn_metricExp_symm hGh hR hUho hUhb hUhs hconjh hconvh hNTh hyUh le_rfl).continuousOn
  have hDo : IsOpen (metricExpDomain hGh hR y Uh) := isOpen_metricExpDomain hGh hR hUho hyUh hyR
  have hy0 : y 0 = -(L / 2) := by
    have h := hy.1; rw [faceSign_false] at h; linarith
  have hyO : y ∉ openCube 3 L := not_mem_openCube_of_mem_openFace hy
  have hdom : ∀ x ∈ Uh, inv x ∈ metricExpDomain hGh hR y Uh ∧ metricExp hGh hR y (inv x) = x :=
    fun x hx => ⟨hB.surjOn.mapsTo_invFunOn hx, hB.surjOn.rightInvOn_invFunOn hx⟩
  have hne0 : ∀ x ∈ Uh, x ≠ y → inv x ≠ 0 := fun x hx hxy h => by
    have := (hdom x hx).2; rw [h, metricExp_zero] at this; exact hxy this.symm
  have hpol : ∀ x ∈ Uh, x ≠ y → inv x ∈ metricPolarDomain hGh hR y Uh := fun x hx hxy =>
    (hdom x hx).1.resolve_left (hne0 x hx hxy)
  -- the `ĝ`-geodesic from `y` towards `x` stays in the ball
  have hball : ∀ x ∈ Uh, x ≠ y → ∀ t ∈ Icc 0 (metricNorm Gh y (inv x)),
      ‖(metricFlow hGh hR t (y, metricDir Gh y (inv x))).1‖ ≤ R := by
    intro x hx hxy t ht
    have hN := metricNorm_pos hGh (p := y) (hne0 x hx hxy)
    rcases ht.1.eq_or_lt with h0 | hpos
    · rw [← h0, metricFlow_zero]; exact hyR.le
    · have hs : t / metricNorm Gh y (inv x) ∈ Ioc (0 : ℝ) 1 :=
        ⟨div_pos hpos hN, (div_le_one hN).2 ht.2⟩
      have h := (hpol x hx hxy).2 _ hs
      rw [metricExp_smul hGh hR _ _ hs.1, div_mul_cancel₀ _ hN.ne'] at h
      exact mem_closedBall_zero_iff.1 (hUhb h)
  -- the `ĝ`-chord from `y` to `x ∈ Q̄` stays in `Q̄`
  have hchordh : ∀ x ∈ Q, x ≠ y → ∀ t ∈ Icc 0 (metricNorm Gh y (inv x)),
      (metricFlow hGh hR t (y, metricDir Gh y (inv x))).1 ∈ Q := by
    intro x hx hxy t ht
    have hN := metricNorm_pos hGh (p := y) (hne0 x (hQUh hx) hxy)
    have hθ := metricHam_metricDir hGh (p := y) (hne0 x (hQUh hx) hxy)
    have hend : (metricFlow hGh hR (metricNorm Gh y (inv x)) (y, metricDir Gh y (inv x))).1 ∈ Q := by
      have h : metricExp hGh hR y (inv x) =
          (metricFlow hGh hR (metricNorm Gh y (inv x)) (y, metricDir Gh y (inv x))).1 := rfl
      rw [← h, (hdom x (hQUh hx)).2]; exact hx
    exact hcubeh.closed y _ hθ _ hN.le (hball x (hQUh hx) hxy) hyQ hend t ht
  -- no outward start
  have hnn : ∀ x ∈ Q, x ≠ y → 0 ≤ (Gh y (inv x)) 0 := by
    intro x hx hxy
    have hζ0 := hne0 x (hQUh hx) hxy
    have hN := metricNorm_pos hGh (p := y) hζ0
    have hθ := metricHam_metricDir hGh (p := y) hζ0
    have h := inward_of_chord_mem_closure hGh hR hy0 hyR.le hθ hN (hchordh x hx hxy)
    have hζ : inv x = metricNorm Gh y (inv x) • metricDir Gh y (inv x) :=
      (smul_metricDir hGh y (inv x)).symm
    rw [hζ, map_smul, PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg hN.le h
  -- strictly inward directions: the lens data
  have hgood : ∀ x ∈ openCube 3 L, 0 < (Gh y (inv x)) 0 → A (inv x) ∈ segIn hG hR y Q := by
    intro x hx hpos s hs
    have hxU := hQUh (subset_closure hx)
    have hxy : x ≠ y := fun h => hyO (h ▸ hx)
    have hζ0 := hne0 x hxU hxy
    set N := metricNorm Gh y (inv x) with hNdef
    set θ := metricDir Gh y (inv x) with hθdef
    have hN : 0 < N := metricNorm_pos hGh (p := y) hζ0
    have hθ : metricHam Gh (y, θ) = 1 / 2 := metricHam_metricDir hGh (p := y) hζ0
    have hζθ : inv x = N • θ := (smul_metricDir hGh y (inv x)).symm
    have hθpos : 0 < (Gh y θ) 0 := by
      have h : (Gh y (inv x)) 0 = N * (Gh y θ) 0 := by
        rw [hζθ, map_smul, PiLp.smul_apply, smul_eq_mul]
      rw [h] at hpos
      exact pos_of_mul_pos_right hpos hN.le
    have hq : (y, θ) ∈ unitInflow (G := Gh) L :=
      ⟨⟨0, false, hy, by rw [momGrad_metricHam hGh, faceSign_false]; linarith⟩,
        by rw [hθ]; exact ⟨le_rfl, le_rfl⟩⟩
    have hballN : ∀ t ∈ Icc 0 N, ‖(metricFlow hGh hR t (y, θ)).1‖ ≤ R := hball x hxU hxy
    have hendN : (metricFlow hGh hR N (y, θ)).1 = x := (hdom x hxU).2
    have hinh : ∀ t ∈ Ioo 0 N, (metricFlow hGh hR t (y, θ)).1 ∈ openCube 3 L :=
      hcubeh.inflow (y, θ) hq N hballN (by rw [hendN]; exact subset_closure hx)
    obtain ⟨-, -, -, -, hendh⟩ := inflowChordH_of_mem (contDiff_metricHam hGh.smooth) hR
      (isCoerciveOn_metricHam hGh R) hL hNTbh hq
    have hτpos : 0 < metricTravelTime hGh hR L (y, θ) :=
      travelTimeH_pos (contDiff_metricHam hGh.smooth) hR (isCoerciveOn_metricHam hGh R) hL hRL
        (by norm_num) (by norm_num) hNTbh hq
    have hendh' : (metricFlow hGh hR (metricTravelTime hGh hR L (y, θ)) (y, θ)).1 ∉
        openCube 3 L := by
      have h := hendh
      rw [(isOpen_openCube L).frontier_eq] at h
      exact h.2
    have hNτ : N < metricTravelTime hGh hR L (y, θ) := by
      by_contra hle
      push Not at hle
      rcases hle.lt_or_eq with hlt | heq
      · exact hendh' (hinh _ ⟨hτpos, hlt⟩)
      · rw [heq, hendN] at hendh'; exact hendh' hx
    -- the matched `g`-datum
    have hAθ : metricHam G (y, A θ) = 1 / 2 := by rw [hA1, hθ]
    have hq' : (y, A θ) ∈ unitInflow (G := G) L :=
      ⟨⟨0, false, hy, by
          rw [momGrad_metricHam hG, faceSign_false]
          change -1 * (G y (A θ)) 0 < 0
          rw [hA3]; nlinarith⟩,
        by rw [hAθ]; exact ⟨le_rfl, le_rfl⟩⟩
    have hτeq := hlens θ hq
    obtain ⟨-, -, -, hinside, -⟩ := inflowChordH_of_mem (contDiff_metricHam hG.smooth) hR
      (isCoerciveOn_metricHam hG R) hL hNTb hq'
    rcases hs.1.eq_or_lt with h0 | hspos
    · rw [← h0, zero_smul, metricExp_zero]; exact hyQ
    · have hsA : s • A (inv x) = (s * N) • A θ := by rw [hζθ, map_smul, smul_smul]
      rw [hsA, metricExp_smul hG hR _ _ (mul_pos hspos hN), metricNorm_eq_one hAθ,
        metricDir_eq_self hAθ, mul_one]
      have ht : s * N ∈ Ioo 0 (metricTravelTime hG hR L (y, A θ)) :=
        ⟨mul_pos hspos hN, by rw [← hτeq]; nlinarith [hs.2]⟩
      exact subset_closure (hinside _ ht)
  -- density of the strictly inward points
  set S := {x | x ∈ openCube 3 L ∧ 0 < (Gh y (inv x)) 0} with hS
  have hdense : openCube 3 L ⊆ closure S := by
    intro x hx
    have hxU := hQUh (subset_closure hx)
    have hxy : x ≠ y := fun h => hyO (h ▸ hx)
    rcases (hnn x (subset_closure hx) hxy).lt_or_eq with hpos | hzero
    · exact subset_closure ⟨hx, hpos⟩
    set ζ := inv x
    set e : E3 := EuclideanSpace.single 0 1 with he
    have he0 : e ≠ 0 := by simp [e]
    have hepos : 0 < (Gh y e) 0 := by
      have h := hGh.pos y e he0
      simpa [e, EuclideanSpace.inner_single_left] using h
    set f : ℝ → E3 := fun ε => metricExp hGh hR y (ζ + ε • e) with hf
    have hlin : Continuous fun ε : ℝ => ζ + ε • e := continuous_const.add
      (continuous_id.smul continuous_const)
    have hfc : Continuous f := (continuous_metricExp hGh hR hyR).comp hlin
    have hf0 : f 0 = x := by simp only [f, zero_smul, add_zero]; exact (hdom x hxU).2
    have hlim : Tendsto f (𝓝[>] 0) (𝓝 x) := by
      rw [← hf0]; exact hfc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hD : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ζ + ε • e ∈ metricExpDomain hGh hR y Uh := by
      have h := hlin.continuousAt (x := 0) |>.preimage_mem_nhds
        (hDo.mem_nhds (by simp only [zero_smul, add_zero]; exact (hdom x hxU).1))
      exact nhdsWithin_le_nhds h
    have hO : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε ∈ openCube 3 L :=
      hlim ((isOpen_openCube L).mem_nhds hx)
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [hD, hO, self_mem_nhdsWithin] with ε hεD hεO hεpos
    refine ⟨hεO, ?_⟩
    have hinvε : inv (f ε) = ζ + ε • e := hB.injOn.leftInvOn_invFunOn hεD
    rw [hinvε, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← hzero]
    have : (0 : ℝ) < ε := hεpos
    nlinarith
  -- closedness
  intro x hx
  have hxc : x ∈ closure S := by
    have h := closure_mono hdense hx
    rwa [closure_closure] at h
  have hxU := hQUh hx
  have hFc : ContinuousAt (fun z => A (inv z)) x :=
    A.continuous.continuousAt.comp ((hinvc x hxU).continuousAt (hUho.mem_nhds hxU))
  have hsub : (fun z => A (inv z)) '' S ⊆ segIn hG hR y Q := by
    rintro _ ⟨z, hz, rfl⟩; exact hgood z hz.1 hz.2
  exact (isClosed_segIn hG hR hyR isClosed_closure).closure_subset_iff.2 hsub
    (hFc.continuousWithinAt.mem_closure_image hxc)

end Domain

/-! ## The matched map is a bijection of the cube -/

section Bij

variable {G Gh : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) (hGh : IsCometric Gh) {R : ℝ}
  (hR : 0 < R)

/-- The matched map `Φ = exp^g_y ∘ A ∘ (exp^ĝ_y)⁻¹`, the inverse taken on `Û`. -/
def lensMap (y : E3) (Uh : Set E3) (A : E3 →L[ℝ] E3) (x : E3) : E3 :=
  metricExp hG hR y (A (invFunOn (metricExp hGh hR y) (metricExpDomain hGh hR y Uh) x))

/-- A segment that stays in `K ⊆ U` lies in the exponential domain of `U`. -/
lemma mem_metricExpDomain_of_segIn {y : E3} {K U : Set E3} (hKU : K ⊆ U) {ξ : E3}
    (hξ : ξ ∈ segIn hG hR y K) : ξ ∈ metricExpDomain hG hR y U := by
  by_cases h0 : ξ = 0
  · rw [h0]; exact mem_insert _ _
  · exact mem_insert_of_mem _ ⟨h0, fun s hs => hKU (hξ s ⟨hs.1.le, hs.2⟩)⟩

include hG hGh in
/-- **`(exp^g_y)⁻¹ ∘ Φ = A ∘ (exp^ĝ_y)⁻¹` on `K`.** If for every `x ∈ K` the segment along
`A ((exp^ĝ_y)⁻¹ x)` stays in `K ⊆ U`, and `exp^g_y` is injective on its domain in `U`. -/
lemma invFunOn_lensMap {U : Set E3} {T : ℝ} (hUo : IsOpen U) (hUb : U ⊆ closedBall 0 R)
    (hUs : IsSimplyConnected U) (hconj : MetricNoConjugatePointsOn hG hR U)
    (hconv : IsMetricPolarConvexOn hG hR U) (hNT : IsMetricNonTrappingOn hG hR U T)
    {y : E3} (hyU : y ∈ U) {Uh K : Set E3} (hKU : K ⊆ U) {A : E3 →L[ℝ] E3}
    (hseg : ∀ x ∈ K, A (invFunOn (metricExp hGh hR y) (metricExpDomain hGh hR y Uh) x) ∈
      segIn hG hR y K) {x : E3} (hx : x ∈ K) :
    invFunOn (metricExp hG hR y) (metricExpDomain hG hR y U) (lensMap hG hGh hR y Uh A x) =
      A (invFunOn (metricExp hGh hR y) (metricExpDomain hGh hR y Uh) x) :=
  (bijOn_metricExp_expDomain hG hR hUo hUb hUs hconj hconv hNT hyU).injOn.leftInvOn_invFunOn
    (mem_metricExpDomain_of_segIn hG hR hKU (hseg x hx))

include hG hGh in
/-- **The reversed map inverts `Φ` on `K`.** With `A' ∘ A = id`, `Φ' ∘ Φ = id` on `K`, where
`Φ' = exp^ĝ_y ∘ A' ∘ (exp^g_y)⁻¹`. -/
lemma lensMap_lensMap {U : Set E3} {T : ℝ} (hUo : IsOpen U) (hUb : U ⊆ closedBall 0 R)
    (hUs : IsSimplyConnected U) (hconj : MetricNoConjugatePointsOn hG hR U)
    (hconv : IsMetricPolarConvexOn hG hR U) (hNT : IsMetricNonTrappingOn hG hR U T)
    {Uh : Set E3} {Th : ℝ} (hUho : IsOpen Uh) (hUhb : Uh ⊆ closedBall 0 R)
    (hUhs : IsSimplyConnected Uh) (hconjh : MetricNoConjugatePointsOn hGh hR Uh)
    (hconvh : IsMetricPolarConvexOn hGh hR Uh) (hNTh : IsMetricNonTrappingOn hGh hR Uh Th)
    {y : E3} (hyU : y ∈ U) (hyUh : y ∈ Uh) {K : Set E3} (hKU : K ⊆ U) (hKUh : K ⊆ Uh)
    {A A' : E3 →L[ℝ] E3} (hAA : ∀ v, A' (A v) = v)
    (hseg : ∀ x ∈ K, A (invFunOn (metricExp hGh hR y) (metricExpDomain hGh hR y Uh) x) ∈
      segIn hG hR y K) {x : E3} (hx : x ∈ K) :
    lensMap hGh hG hR y U A' (lensMap hG hGh hR y Uh A x) = x := by
  rw [lensMap, invFunOn_lensMap hG hGh hR hUo hUb hUs hconj hconv hNT hyU hKU hseg hx, hAA]
  exact (bijOn_metricExp_expDomain hGh hR hUho hUhb hUhs hconjh hconvh hNTh hyUh).surjOn.rightInvOn_invFunOn
    (hKUh hx)

include hG hGh in
/-- **`Φ` is a bijection of `K`**, given the matched segments in both directions and
`A' ∘ A = id = A ∘ A'`. -/
theorem bijOn_lensMap {U : Set E3} {T : ℝ} (hUo : IsOpen U) (hUb : U ⊆ closedBall 0 R)
    (hUs : IsSimplyConnected U) (hconj : MetricNoConjugatePointsOn hG hR U)
    (hconv : IsMetricPolarConvexOn hG hR U) (hNT : IsMetricNonTrappingOn hG hR U T)
    {Uh : Set E3} {Th : ℝ} (hUho : IsOpen Uh) (hUhb : Uh ⊆ closedBall 0 R)
    (hUhs : IsSimplyConnected Uh) (hconjh : MetricNoConjugatePointsOn hGh hR Uh)
    (hconvh : IsMetricPolarConvexOn hGh hR Uh) (hNTh : IsMetricNonTrappingOn hGh hR Uh Th)
    {y : E3} (hyU : y ∈ U) (hyUh : y ∈ Uh) {K : Set E3} (hKU : K ⊆ U) (hKUh : K ⊆ Uh)
    {A A' : E3 →L[ℝ] E3} (hAA : ∀ v, A' (A v) = v) (hAA' : ∀ v, A (A' v) = v)
    (hseg : ∀ x ∈ K, A (invFunOn (metricExp hGh hR y) (metricExpDomain hGh hR y Uh) x) ∈
      segIn hG hR y K)
    (hseg' : ∀ w ∈ K, A' (invFunOn (metricExp hG hR y) (metricExpDomain hG hR y U) w) ∈
      segIn hGh hR y K) :
    BijOn (lensMap hG hGh hR y Uh A) K K := by
  have hmap : MapsTo (lensMap hG hGh hR y Uh A) K K := fun x hx =>
    by simpa [lensMap] using hseg x hx 1 ⟨zero_le_one, le_rfl⟩
  have hmap' : MapsTo (lensMap hGh hG hR y U A') K K := fun w hw =>
    by simpa [lensMap] using hseg' w hw 1 ⟨zero_le_one, le_rfl⟩
  refine InvOn.bijOn ⟨fun x hx => ?_, fun w hw => ?_⟩ hmap hmap'
  · exact lensMap_lensMap hG hGh hR hUo hUb hUs hconj hconv hNT hUho hUhb hUhs hconjh hconvh
      hNTh hyU hyUh hKU hKUh hAA hseg hx
  · exact lensMap_lensMap hGh hG hR hUho hUhb hUhs hconjh hconvh hNTh hUo hUb hUs hconj hconv
      hNT hyUh hyU hKUh hKU hAA' hseg' hw

end Bij

end

end MathlibExt.Analysis.Scattering.BoundaryLensMatch3D
