/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
public import MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D

/-!
# Transversal first exits of thin-cap chords (BR-12c-2, V1)

Fix `p` on the sphere `S_{r_c}` inside the shell `r₀ ≤ ‖x‖ ≤ R'`, an offset `d ≥ 0` and a depth
`δ > 0` with `r₀ ≤ r_c - δ`. A launch `(z, v)` with `z` near `p`, `g(z)(v, v) = 1` and small slope
against the cap normal, `⟪z + d p, v⟫² ≤ σ² ‖z + d p‖² ‖v‖²`, is a unit geodesic of the shell
that stays in `‖x‖ ≥ r_c - δ` and leaves through `S_{R'}` in both time directions, crossing
it transversally. The thresholds `σ₀`, `ρ₀` are explicit in `c₀, C, M, R', r_c, d, δ`.

These are the facts `V1Statement` (#1632's `VecThinCapDefs3D`) needs on the pairs
`admPairs p d σ ρJ`, and the transversality and first-exit hypotheses `htr`, `hin`, `hex` of
#1634's `exists_contDiffOn_exitT`, read along the geodesic.

## Main results

* `inCapCone_of_slope`: such a launch is in the admissible cone of the full collar
  (`InCapCone p 0 r_c δ κ`, `κ = convexConst c₀ C M R'`). This is where the choice of `σ₀` and
  `ρ₀` from the depth `δ` enters: the slope against `z + d p` controls the slope against `z`.
* `exists_transversal_chord`: the geodesic on `[a, b] ∋ 0` from #1618's
  `exists_shell_chord_of_cone`, with `‖γ t‖ < R'` on `(a, b)` and
  `⟪γ a, γ' a⟫ < 0 < ⟪γ b, γ' b⟫`. Both facts come from the convexity of `‖γ‖²`
  (`capDepth_ge` at offset `0`).
* `exists_transversal_unit_chord`: the same chord recentred on `[-T, T]`, in the form of
  `ChordMaps.IsChordOn`: an `IsUnitShellGeodesic3D` of the shell `r₀ .. R'` with `γ t₀ = z`,
  `γ' t₀ = v`, `t₀ ∈ (-T, T)`, exits `‖γ (± T)‖ = R'`, staying in `‖x‖ ≥ r_c - δ`.
* `exists_derivLipschitz_of_contDiff`: the `DerivLipschitz` input from `ContDiff ℝ 2 g`, for
  ANY `Dg` that `CollarMetricBounds` ties to `g` (`V1Statement` names `Dg₁` separately). The
  compactness argument is #1624's `exists_derivLipschitz_metricDeriv`, repeated here with
  uniqueness of derivatives on the closed ball.

## Scope

The geodesic here is the shell geodesic of `ShellGeodesicOn`. That it agrees with the orbit of
#1634's cut-off flow while it is in the shell, and that its exit time is therefore `exitT`, is
the V1 builder's glue and is not proved here.

## References

No mathematical novelty is claimed. The cone condition is Uhlmann–Vasy's (Invent. Math. 205
(2016), Section 1), as in `UVLensCapArtificialBoundary3D`.
-/

@[expose] public section

open Set Metric Filter Topology
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D

noncomputable section

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.ChordTransversalExit3D

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ r₁ R c₀ C M K : ℝ}

/-! ## Shells with a larger inner radius -/

/-- Bounds on a shell restrict to a shell with a larger inner radius. -/
lemma collarBounds_inner_mono (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (h : r₀ ≤ r₁) :
    CollarMetricBounds g Dg r₁ R c₀ C M := by
  have hs : outerShell3D r₁ R ⊆ outerShell3D r₀ R := fun x hx => ⟨h.trans hx.1, hx.2⟩
  exact ⟨hg.symm, hg.cont, hg.deriv, fun x hx => hg.lower x (hs hx),
    fun x hx => hg.upper x (hs hx), fun x hx => hg.deriv_bd x (hs hx)⟩

/-- A unit geodesic of a shell is one of every shell with a smaller inner radius. -/
lemma IsUnitShellGeodesic3D.inner_mono {γ γ' γ'' : ℝ → E3} {τ : ℝ}
    (hγ : IsUnitShellGeodesic3D g Dg γ γ' γ'' r₁ R τ) (h : r₀ ≤ r₁) :
    IsUnitShellGeodesic3D g Dg γ γ' γ'' r₀ R τ :=
  ⟨hγ.hτ, fun t ht => ⟨h.trans (hγ.in_shell t ht).1, (hγ.in_shell t ht).2⟩, hγ.hasDeriv_γ,
    hγ.hasDeriv_γ', hγ.ode, hγ.unit⟩

/-! ## The derivative bound from `C²` -/

/-- Instance search does not reach the norm on `E3 →L E3 →L E3 →L ℝ` on its own; these two local
instances (the standard ones) let it. -/
noncomputable local instance instNACGBil : NormedAddCommGroup (E3 →L[ℝ] E3 →L[ℝ] ℝ) :=
  inferInstance
noncomputable local instance instNSBil : NormedSpace ℝ (E3 →L[ℝ] E3 →L[ℝ] ℝ) := inferInstance

/-- On the closed ball the derivative `Dg` of `CollarMetricBounds` is `metricDeriv g`: the closed
ball is convex with nonempty interior, so derivatives within it are unique. -/
theorem Dg_eq_metricDeriv (hg2 : Differentiable ℝ g) (hR : 0 < R)
    (hd : ∀ x ∈ closedBall (0 : E3) R, ∀ a b : E3,
      HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (closedBall 0 R) x)
    {x : E3} (hx : x ∈ closedBall (0 : E3) R) (a b : E3) :
    Dg x a b = metricDeriv g x a b := by
  have hu : UniqueDiffOn ℝ (closedBall (0 : E3) R) :=
    uniqueDiffOn_convex (convex_closedBall 0 R)
      ⟨0, by rw [interior_closedBall _ hR.ne']; exact mem_ball_self hR⟩
  exact (hu x hx).eq (hd x hx a b) (hasFDerivAt_metric_apply (hg2 x) a b).hasFDerivWithinAt

/-- `metricDeriv` is evaluation of `fderiv g`, so its difference is bounded by the difference of
`fderiv g` (#1624's `abs_metricDeriv_sub_le`). -/
theorem abs_metricDeriv_sub_le (g : Form3D) (x y a b d : E3) :
    |metricDeriv g y a b d - metricDeriv g x a b d| ≤
      ‖fderiv ℝ g y - fderiv ℝ g x‖ * ‖a‖ * ‖b‖ * ‖d‖ := by
  rw [metricDeriv_apply, metricDeriv_apply, ← Real.norm_eq_abs]
  have e : fderiv ℝ g y d a b - fderiv ℝ g x d a b = (fderiv ℝ g y - fderiv ℝ g x) d a b := by
    simp
  rw [e]
  calc ‖(fderiv ℝ g y - fderiv ℝ g x) d a b‖
      ≤ ‖(fderiv ℝ g y - fderiv ℝ g x) d a‖ * ‖b‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖(fderiv ℝ g y - fderiv ℝ g x) d‖ * ‖a‖ * ‖b‖ := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℝ g y - fderiv ℝ g x‖ * ‖d‖ * ‖a‖ * ‖b‖ := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ = _ := by ring

/-- **The `DerivLipschitz` input from `C²`**, for any `Dg` tied to `g` by `CollarMetricBounds`.
The compactness step is #1624's `exists_derivLipschitz_metricDeriv`. -/
theorem exists_derivLipschitz_of_contDiff (hg2 : ContDiff ℝ 2 g) (hR : 0 < R)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) : ∃ K : ℝ, 0 ≤ K ∧ DerivLipschitz Dg R K := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ g) := hg2.fderiv_right (by norm_num)
  obtain ⟨K, hK⟩ := (h1.locallyLipschitz.locallyLipschitzOn (s := closedBall (0 : E3) R))
    |>.exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  have hdo : Differentiable ℝ g := hg2.differentiable (by norm_num)
  refine ⟨K, K.2, fun x hx y hy a b d => ?_⟩
  rw [Dg_eq_metricDeriv hdo hR hg.deriv hx, Dg_eq_metricDeriv hdo hR hg.deriv hy]
  refine (abs_metricDeriv_sub_le g x y a b d).trans ?_
  have := hK.norm_sub_le hy hx
  gcongr

/-! ## Small slope puts a launch in the cone -/

section Cone

variable {p z v : E3} {r_c d δ : ℝ}

/-- The slope threshold: `σ₀ = √q / ((1 + d) R')` with `q = κ c₀ δ² / 32`. -/
def slope₀ (c₀ C M R' d δ : ℝ) : ℝ :=
  √(convexConst c₀ C M R' * c₀ * δ ^ 2 / 32) / ((1 + d) * R')

/-- The radius threshold: `ρ₀ = min (δ / 2) (min ((R' - r_c) / 2) (√q / (1 + d)))`. -/
def radius₀ (c₀ C M R' r_c d δ : ℝ) : ℝ :=
  min (δ / 2) (min ((R' - r_c) / 2) (√(convexConst c₀ C M R' * c₀ * δ ^ 2 / 32) / (1 + d)))

lemma convexConst_pos (hC : 0 < C) (hconv : 3 / (2 * c₀) * M * R < 1) :
    0 < convexConst c₀ C M R := div_pos (by linarith) hC

theorem slope₀_pos (hc₀ : 0 < c₀) (hC : 0 < C) (hconv : 3 / (2 * c₀) * M * R < 1) (hR : 0 < R)
    (hd : 0 ≤ d) (hδ : 0 < δ) : 0 < slope₀ c₀ C M R d δ := by
  have hκ := convexConst_pos hC hconv
  unfold slope₀
  positivity

theorem radius₀_pos (hc₀ : 0 < c₀) (hC : 0 < C) (hconv : 3 / (2 * c₀) * M * R < 1)
    (hrc : r_c < R) (hd : 0 ≤ d) (hδ : 0 < δ) : 0 < radius₀ c₀ C M R r_c d δ := by
  have hκ := convexConst_pos hC hconv
  unfold radius₀
  refine lt_min (by linarith) (lt_min (by linarith) ?_)
  positivity

lemma sq_le_of_split {w A B d : ℝ} (hd : 0 ≤ d) (h : (1 + d) * w = A + B) :
    w ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by
  have h1 : ((1 + d) * w) ^ 2 = (A + B) ^ 2 := by rw [h]
  nlinarith [sq_nonneg (A - B), sq_nonneg w, mul_nonneg hd (sq_nonneg w),
    mul_nonneg (mul_nonneg hd hd) (sq_nonneg w)]

lemma inner_sq_le (a b : E3) : inner ℝ a b ^ 2 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm a b) 2

/-- **Small slope against the cap normal puts a launch in the cone of the collar.** For `z` within
`ρ₀` of `p ∈ S_{r_c}`, a `g`-unit `v` with `⟪z + d p, v⟫² ≤ σ₀² ‖z + d p‖² ‖v‖²` satisfies
`⟪z, v⟫² < 2 κ capDepth p 0 r_c δ z`, `κ = convexConst c₀ C M R'`. -/
theorem inCapCone_of_slope (hc₀ : 0 < c₀) (hC : 0 < C) (hconv : 3 / (2 * c₀) * M * R < 1)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hp : ‖p‖ = r_c) (hrc : r_c < R) (hd : 0 ≤ d)
    (hδ : 0 < δ) (hr₀ : 0 ≤ r₀) (hδr : r₀ ≤ r_c - δ) (hz : z ∈ ball p (radius₀ c₀ C M R r_c d δ))
    (hunit : g z v v = 1)
    (hslope : inner ℝ (z + d • p) v ^ 2 ≤ slope₀ c₀ C M R d δ ^ 2 * ‖z + d • p‖ ^ 2 * ‖v‖ ^ 2) :
    InCapCone p 0 r_c δ (convexConst c₀ C M ((1 + 0) * R)) z v := by
  rw [add_zero, one_mul]
  set κ := convexConst c₀ C M R with hκdef
  have hκ : 0 < κ := convexConst_pos hC hconv
  set q := κ * c₀ * δ ^ 2 / 32 with hqdef
  have hq : 0 < q := by positivity
  have hsq : √q ^ 2 = q := Real.sq_sqrt hq.le
  have hR : 0 < R := by linarith [norm_nonneg p]
  have hzp : ‖z - p‖ < radius₀ c₀ C M R r_c d δ := mem_ball_iff_norm.1 hz
  have hρ1 : radius₀ c₀ C M R r_c d δ ≤ δ / 2 := min_le_left _ _
  have hρ2 : radius₀ c₀ C M R r_c d δ ≤ (R - r_c) / 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : radius₀ c₀ C M R r_c d δ ≤ √q / (1 + d) :=
    (min_le_right _ _).trans (min_le_right _ _)
  set ρ := radius₀ c₀ C M R r_c d δ
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hzp.le
  -- where `z` is
  have hzlo : r_c - δ / 2 ≤ ‖z‖ := by
    have := norm_sub_norm_le p z
    rw [norm_sub_rev] at this
    linarith
  have hzhi : ‖z‖ ≤ r_c + ρ := by
    have := norm_sub_norm_le z p
    linarith
  have hzs : z ∈ outerShell3D r₀ R := ⟨by linarith, by linarith⟩
  -- the speed
  have hv : c₀ * ‖v‖ ^ 2 ≤ 1 := hunit ▸ hg.lower z hzs v
  have hv' : ‖v‖ ^ 2 ≤ 1 / c₀ := by rw [le_div_iff₀ hc₀]; linarith
  -- the depth
  have hdepth : δ ^ 2 / 4 ≤ ‖z‖ ^ 2 - (r_c - δ) ^ 2 := by nlinarith
  -- the slope against `z`
  have hnorm : ‖z + d • p‖ ≤ (1 + d) * R := by
    calc ‖z + d • p‖ ≤ ‖z‖ + ‖d • p‖ := norm_add_le _ _
      _ = ‖z‖ + d * r_c := by rw [norm_smul, Real.norm_of_nonneg hd, hp]
      _ ≤ (1 + d) * R := by nlinarith
  have hσ : slope₀ c₀ C M R d δ ^ 2 * ((1 + d) * R) ^ 2 = q := by
    unfold slope₀
    rw [div_pow, hsq, div_mul_cancel₀]
    positivity
  have hA : inner ℝ (z + d • p) v ^ 2 ≤ q * ‖v‖ ^ 2 := by
    refine hslope.trans ?_
    rw [← hσ]
    have := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have h0 : 0 ≤ slope₀ c₀ C M R d δ ^ 2 := sq_nonneg _
    have h1 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
    gcongr
  have hB : (d * inner ℝ (z - p) v) ^ 2 ≤ q * ‖v‖ ^ 2 := by
    have h1 := inner_sq_le (z - p) v
    have h2 : ((1 + d) * ρ) ^ 2 ≤ q := by
      rw [← hsq]
      have h3 : (1 + d) * ρ ≤ √q := by
        rw [le_div_iff₀ (by linarith)] at hρ3; linarith
      exact pow_le_pow_left₀ (by positivity) h3 2
    have h4 : ‖z - p‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzp.le 2
    have h5 : d ^ 2 * ρ ^ 2 ≤ ((1 + d) * ρ) ^ 2 := by nlinarith
    calc (d * inner ℝ (z - p) v) ^ 2 = d ^ 2 * inner ℝ (z - p) v ^ 2 := by ring
      _ ≤ d ^ 2 * (‖z - p‖ ^ 2 * ‖v‖ ^ 2) := by gcongr
      _ ≤ d ^ 2 * (ρ ^ 2 * ‖v‖ ^ 2) := by gcongr
      _ = d ^ 2 * ρ ^ 2 * ‖v‖ ^ 2 := by ring
      _ ≤ q * ‖v‖ ^ 2 := by gcongr; exact h5.trans h2
  have hsplit : (1 + d) * inner ℝ z v = inner ℝ (z + d • p) v + d * inner ℝ (z - p) v := by
    rw [inner_add_left, inner_sub_left, inner_smul_left]
    simp only [conj_trivial]
    ring
  have hzv : inner ℝ z v ^ 2 ≤ 4 * q * ‖v‖ ^ 2 := by
    have e := sq_le_of_split hd hsplit
    linarith
  simp only [InCapCone, capDepth, zero_smul, add_zero, one_mul]
  have hfin : 4 * q * ‖v‖ ^ 2 ≤ κ * δ ^ 2 / 8 := by
    calc 4 * q * ‖v‖ ^ 2 ≤ 4 * q * (1 / c₀) := by gcongr
      _ = κ * δ ^ 2 / 8 := by rw [hqdef]; field_simp; ring
  have h1 := mul_le_mul_of_nonneg_left hdepth hκ.le
  have h2 : 0 < κ * δ ^ 2 := by positivity
  have h3 : inner ℝ z v ^ 2 < κ * (‖z‖ ^ 2 - (r_c - δ) ^ 2) := by linarith
  have h4 : 2 * κ * ((‖z‖ ^ 2 - (r_c - δ) ^ 2) / 2) = κ * (‖z‖ ^ 2 - (r_c - δ) ^ 2) := by ring
  rw [h4]
  exact h3

end Cone

/-! ## The chord -/

section Chord

variable {p z v : E3} {r_c d δ : ℝ}

/-- Along a shell geodesic, `‖γ t‖² ≥ ‖γ s‖² + 2 ⟪γ s, γ' s⟫ (t - s) + κ (t - s)²`. -/
theorem normSq_ge {γ γ' γ'' : ℝ → E3} {a b : ℝ} (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) :
    ‖γ s‖ ^ 2 + 2 * inner ℝ (γ s) (γ' s) * (t - s) + convexConst c₀ C M R * (t - s) ^ 2 ≤
      ‖γ t‖ ^ 2 := by
  have h1 := capDepth_ge (x₀ := 0) (d := 0) (r := 0) (η := 0) hc₀ hC hM le_rfl norm_zero
    (by linarith [norm_nonneg (γ a), (h.in_shell a ⟨le_rfl, (hs.1.trans hs.2)⟩).2])
    (by rwa [add_zero, one_mul]) hg h hs ht
  simp only [capDepth, zero_smul, add_zero, add_zero, one_mul, mul_zero, sub_zero] at h1
  linarith

/-- **Transversal chords from small-slope launches.** For `z` within `ρ₀` of `p ∈ S_{r_c}` and a
`g`-unit `v` of slope at most `σ₀` against `z + d p`, there is a unit geodesic of the shell
`r_c - δ ≤ ‖x‖ ≤ R'` on `[a, b] ∋ 0` through `(z, v)` at time `0`, with both ends on `S_{R'}`,
strictly inside `S_{R'}` in between, and transversal there. -/
theorem exists_transversal_chord (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hK : DerivLipschitz Dg R K) (hp : ‖p‖ = r_c) (hrc : r_c < R) (hd : 0 ≤ d) (hδ : 0 < δ)
    (hr₀ : 0 ≤ r₀) (hδr : r₀ ≤ r_c - δ) (hz : z ∈ ball p (radius₀ c₀ C M R r_c d δ))
    (hunit : g z v v = 1)
    (hslope : inner ℝ (z + d • p) v ^ 2 ≤ slope₀ c₀ C M R d δ ^ 2 * ‖z + d • p‖ ^ 2 * ‖v‖ ^ 2) :
    ∃ (γ γ' γ'' : ℝ → E3) (a b : ℝ), a < 0 ∧ 0 < b ∧
      ShellGeodesicOn g Dg γ γ' γ'' (r_c - δ) R a b ∧ γ 0 = z ∧ γ' 0 = v ∧
      ‖γ a‖ = R ∧ ‖γ b‖ = R ∧ (∀ t ∈ Ioo a b, ‖γ t‖ < R) ∧
      inner ℝ (γ a) (γ' a) < 0 ∧ 0 < inner ℝ (γ b) (γ' b) := by
  have hR : 0 < R := by linarith [norm_nonneg p]
  have hg' := collarBounds_inner_mono hg hδr
  have hcone := inCapCone_of_slope hc₀ hC hconv hg hp hrc hd hδ hr₀ hδr hz hunit hslope
  have hzp : ‖z - p‖ < radius₀ c₀ C M R r_c d δ := mem_ball_iff_norm.1 hz
  have hρ2 : radius₀ c₀ C M R r_c d δ ≤ (R - r_c) / 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hzR : ‖z‖ < R := by
    have := norm_sub_norm_le z p
    linarith
  obtain ⟨γ, γ', γ'', a, b, ha, hb, hγ, h0, h0', haR, hbR⟩ :=
    exists_shell_chord_of_cone (x₀ := p) (d := 0) (r := r_c) (η := δ) hR hc₀ hC hM hK0 le_rfl
      hp hrc.le (by linarith) (by rwa [add_zero, one_mul]) hg' hK hzR hunit hcone
  set κ := convexConst c₀ C M R
  have hκ : 0 < κ := convexConst_pos hC hconv
  have haI : a ∈ Icc a b := ⟨le_rfl, by linarith⟩
  have hbI : b ∈ Icc a b := ⟨by linarith, le_rfl⟩
  have h0I : (0 : ℝ) ∈ Icc a b := ⟨ha.le, hb.le⟩
  have hn := fun {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) =>
    normSq_ge hc₀ hC hM hconv hg' hγ hs ht
  have hR2 : ‖z‖ ^ 2 < R ^ 2 := by
    have := norm_nonneg z
    nlinarith
  refine ⟨γ, γ', γ'', a, b, ha, hb, hγ, h0, h0', haR, hbR, fun t ht => ?_, ?_, ?_⟩
  · have htI : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have e1 := normSq_ge hc₀ hC hM hconv hg' hγ htI haI
    have e2 := normSq_ge hc₀ hC hM hconv hg' hγ htI hbI
    rw [haR] at e1
    rw [hbR] at e2
    have hta : 0 < t - a := by linarith [ht.1]
    have hbt : 0 < b - t := by linarith [ht.2]
    have e3 : ‖γ t‖ ^ 2 < R ^ 2 := by
      have f1 := mul_le_mul_of_nonneg_left e1 hbt.le
      have f2 := mul_le_mul_of_nonneg_left e2 hta.le
      have f3 : 0 < κ * ((b - t) * (a - t) ^ 2 + (t - a) * (b - t) ^ 2) := by positivity
      nlinarith
    have := norm_nonneg (γ t)
    nlinarith
  · have e := normSq_ge hc₀ hC hM hconv hg' hγ haI h0I
    rw [haR, h0] at e
    by_contra hP
    push Not at hP
    have h1 := mul_nonneg hP (neg_pos.2 ha).le
    have h2 : 0 ≤ κ * (0 - a) ^ 2 := by positivity
    nlinarith
  · have e := normSq_ge hc₀ hC hM hconv hg' hγ hbI h0I
    rw [hbR, h0] at e
    by_contra hP
    push Not at hP
    have h1 := mul_nonpos_of_nonpos_of_nonneg hP hb.le
    have h2 : 0 ≤ κ * (0 - b) ^ 2 := by positivity
    nlinarith

/-- **The chord in the form of `ChordMaps.IsChordOn`.** The geodesic of
`exists_transversal_chord`, recentred on `[-T, T]`: a unit geodesic of the shell `r₀ .. R'`
through `(z, v)` at a time `t₀ ∈ (-T, T)`, with exits on `S_{R'}` at `± T`, transversal there,
strictly inside in between, and staying in `‖x‖ ≥ r_c - δ`. The launch `(z, -v)` satisfies the
same hypotheses, so the backward direction is the same statement. -/
theorem exists_transversal_unit_chord (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hK : DerivLipschitz Dg R K) (hp : ‖p‖ = r_c) (hrc : r_c < R) (hd : 0 ≤ d) (hδ : 0 < δ)
    (hr₀ : 0 ≤ r₀) (hδr : r₀ ≤ r_c - δ) (hz : z ∈ ball p (radius₀ c₀ C M R r_c d δ))
    (hunit : g z v v = 1)
    (hslope : inner ℝ (z + d • p) v ^ 2 ≤ slope₀ c₀ C M R d δ ^ 2 * ‖z + d • p‖ ^ 2 * ‖v‖ ^ 2) :
    ∃ (γ γ' γ'' : ℝ → E3) (T t₀ : ℝ), IsUnitShellGeodesic3D g Dg γ γ' γ'' r₀ R T ∧
      ‖γ (-T)‖ = R ∧ ‖γ T‖ = R ∧ t₀ ∈ Ioo (-T) T ∧ γ t₀ = z ∧ γ' t₀ = v ∧
      (∀ t ∈ Icc (-T) T, r_c - δ ≤ ‖γ t‖) ∧ (∀ t ∈ Ioo (-T) T, ‖γ t‖ < R) ∧
      inner ℝ (γ (-T)) (γ' (-T)) < 0 ∧ 0 < inner ℝ (γ T) (γ' T) := by
  obtain ⟨γ, γ', γ'', a, b, ha, hb, hγ, h0, h0', haR, hbR, hin, hta, htb⟩ :=
    exists_transversal_chord hc₀ hC hM hK0 hconv hg hK hp hrc hd hδ hr₀ hδr hz hunit hslope
  set s := (a + b) / 2
  set T := (b - a) / 2
  have hT : 0 < T := by simp only [T]; linarith
  have hsh := hγ.shift s (a' := -T) (b' := T) (by simp only [s, T]; ring)
    (by simp only [s, T]; ring)
  have hu := (hsh.toUnit hT)
  have e1 : -T + s = a := by simp only [s, T]; ring
  have e2 : T + s = b := by simp only [s, T]; ring
  have e3 : -s + s = 0 := by ring
  refine ⟨fun t => γ (t + s), fun t => γ' (t + s), fun t => γ'' (t + s), T, -s,
    IsUnitShellGeodesic3D.inner_mono hu hδr, by simp only [e1, haR], by simp only [e2, hbR],
    ⟨by simp only [s, T]; linarith, by simp only [s, T]; linarith⟩, by simp only [e3, h0],
    by simp only [e3, h0'], fun t ht => (hu.in_shell t ht).1, fun t ht => ?_, by
      simp only [e1, hta], by simp only [e2, htb]⟩
  exact hin _ ⟨by linarith [ht.1], by linarith [ht.2]⟩

end Chord

end MathlibExt.Analysis.Scattering.ChordTransversalExit3D
