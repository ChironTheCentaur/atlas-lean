/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CapCoverCones3D

/-!
# Cap frames at every direction, and the pieces of one level (CAP_COVER_PLAN §5, item B/C)

The cap cover places one polar cap at each direction `u` of a finite net of the unit sphere. A cap
chart is built from an isometry `O` with the cap point at `O e₀`, so each direction needs an
isometry taking `e₀` to `u`. This file gives one (a reflection, `rotTo`), and restates the
cone-annulus facts of `CapCoverCones3D` in the frame `rotTo u`:

* `rotTo u`, `rotTo_e0`: the reflection in the hyperplane orthogonal to `e₀ − u` maps `e₀` to `u`
  for every unit `u` (the charts need an isometry, not a rotation: `ChartAt.O` is any
  `E3 ≃ₗᵢ[ℝ] E3`, and the class membership `Mem` is asked for every `O`);
* `coneP_subset_image_region_rotTo` (P1 at `u`): the cone-annulus around `u` of radii
  `(r − δ, r + h)` lies in the image of the cap region of the frame `rotTo u`;
* `exists_level_dirs` (P2 for one level): for `γ < 1` finitely many unit directions whose
  cone-annuli of radii `(a, b)` cover the annulus `a < ‖z‖ < b`, with `a ≥ 0`;
* `corner_rotTo`: the same with the explicit choices `δ = η/2`, `γ = 1 − (1 + d)η/(4 d r_hi)`.

No mathematical novelty is claimed.
-/

@[expose] public section

open Set Metric

noncomputable section

namespace MathlibExt.Analysis.Scattering.CapCoverRotations3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (Ψ s₀ e region)
open MathlibExt.Analysis.Scattering.CapCoverCones3D (cone coneP exists_finite_dirs
  coneP_subset_image_region corner_ok)

/-- **An isometry taking `e₀` to `u`**: the reflection in the hyperplane `(e₀ − u)ᗮ`. -/
def rotTo (u : E3) : E3 ≃ₗᵢ[ℝ] E3 := (Submodule.span ℝ {e 0 - u})ᗮ.reflection

theorem norm_e0 : ‖(e 0 : E3)‖ = 1 := by simp [e]

/-- `rotTo u e₀ = u` for every unit `u`. -/
theorem rotTo_e0 {u : E3} (hu : ‖u‖ = 1) : rotTo u (e 0) = u :=
  Submodule.reflection_sub (by rw [norm_e0, hu])

/-- **(P1) at the direction `u`**: the cone-annulus around `u` lies in the image of the cap region
of the frame `rotTo u`, under the hypotheses of `coneP_subset_image_region`. -/
theorem coneP_subset_image_region_rotTo {u : E3} (hu : ‖u‖ = 1) {r d η η₂ γ δ h : ℝ}
    (hs : 0 < s₀ r d η) (hγ : 0 ≤ γ) (hd : 0 ≤ d) (hr : 0 ≤ r) (hδ : 0 ≤ r - δ) (hh : h ≤ η₂)
    (hcorner : s₀ r d η ^ 2 ≤ (r - δ) ^ 2 + 2 * d * r * γ * (r - δ) + d ^ 2 * r ^ 2) :
    coneP u γ (r - δ) (r + h) ⊆ Ψ (rotTo u) r d η '' region (rotTo u) r d η η₂ := by
  have := coneP_subset_image_region (O := rotTo u) (η₂ := η₂) hs hγ hd hr hδ hh hcorner
  rwa [rotTo_e0 hu] at this

/-- **(P2) for one level**: for `γ < 1` and `0 ≤ a`, finitely many unit directions whose
cone-annuli of radii `(a, b)` cover the annulus `a < ‖z‖ < b`. -/
theorem exists_level_dirs {γ : ℝ} (hγ : γ < 1) {a b : ℝ} (ha : 0 ≤ a) :
    ∃ s : Finset E3, (∀ u ∈ s, ‖u‖ = 1) ∧
      {z : E3 | a < ‖z‖ ∧ ‖z‖ < b} ⊆ ⋃ u ∈ s, coneP u γ a b := by
  obtain ⟨s, hs1, hcov⟩ := exists_finite_dirs hγ
  refine ⟨s, hs1, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
    linarith [hz.1]
  obtain ⟨u, hu, hzu⟩ := hcov z hz0
  exact mem_biUnion hu ⟨hz, hzu⟩

/-- **(P1) at `u` with the explicit choices** `δ = η/2` and `γ = 1 − (1 + d) η/(4 d r_hi)`, for
`0 < d ≤ 1`, `0 < r ≤ r_hi`, `0 < η ≤ (1 + d) r / 2` and `γ ≥ 0`, `h ≤ η₂`. -/
theorem coneP_subset_region_explicit {u : E3} (hu : ‖u‖ = 1) {r d η η₂ rhi h : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hr : 0 < r) (hrr : r ≤ rhi) (hη : 0 < η)
    (hηr : η ≤ (1 + d) * r / 2) (hγ : 0 ≤ 1 - (1 + d) / (4 * d * rhi) * η) (hh : h ≤ η₂) :
    coneP u (1 - (1 + d) / (4 * d * rhi) * η) (r - η / 2) (r + h) ⊆
      Ψ (rotTo u) r d η '' region (rotTo u) r d η η₂ := by
  have hs : 0 < s₀ r d η := by
    simp only [s₀]; nlinarith
  refine coneP_subset_image_region_rotTo hu hs hγ hd.le hr.le ?_ hh
    (corner_ok hd hd1 hr hrr hη.le hηr)
  nlinarith

/-! ## A cutoff for a cone-annulus (item D, `CapGeom`'s `χ`) -/

section Cutoff

open Filter Topology

/-- The angle coordinate `⟪u, z⟫/‖z‖` is at most `1` for a unit `u`. -/
theorem angle_le_one {u : E3} (hu : ‖u‖ = 1) {z : E3} (hz : z ≠ 0) :
    inner ℝ u z / ‖z‖ ≤ 1 := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [div_le_one hn]
  have := real_inner_le_norm u z
  rwa [hu, one_mul] at this

/-- The closed cone-annulus `{a ≤ ‖z‖ ≤ b, c ‖z‖ ≤ ⟪u, z⟫}` is closed. -/
theorem isClosed_coneAnn (u : E3) (a b c : ℝ) :
    IsClosed {z : E3 | (a ≤ ‖z‖ ∧ ‖z‖ ≤ b) ∧ c * ‖z‖ ≤ inner ℝ u z} :=
  ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)).inter
    (isClosed_le (continuous_const.mul continuous_norm) (continuous_const.inner continuous_id))

/-- **A smooth cutoff of a cone-annulus.** For a unit `u`, `0 ≤ γ₂ < γ₁ ≤ 1`,
`0 ≤ a₂ < a₁ < b₁ < b₂`, there is a `C¹` function with compact support, equal to `1` near every
point of the inner cone-annulus `coneP u γ₁ a₁ b₁`, whose topological support lies in the outer
one `coneP u γ₂ a₂ b₂`: a radial bump in `‖z‖` times an angular bump in `⟪u, z⟫/‖z‖`. -/
theorem exists_cutoff_coneP {u : E3} (hu : ‖u‖ = 1) {γ₁ γ₂ a₁ a₂ b₁ b₂ : ℝ} (hγ₂ : 0 ≤ γ₂)
    (hγ : γ₂ < γ₁) (hγ1 : γ₁ ≤ 1) (ha₂ : 0 ≤ a₂) (ha : a₂ < a₁) (hab : a₁ < b₁) (hb : b₁ < b₂) :
    ∃ χ : E3 → ℝ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ coneP u γ₂ a₂ b₂ ∧
      ∀ z ∈ coneP u γ₁ a₁ b₁, χ =ᶠ[𝓝 z] fun _ => 1 := by
  -- margins
  set ε := min (a₁ - a₂) (b₂ - b₁) / 4 with hε
  have hm1 : min (a₁ - a₂) (b₂ - b₁) ≤ a₁ - a₂ := min_le_left _ _
  have hm2 : min (a₁ - a₂) (b₂ - b₁) ≤ b₂ - b₁ := min_le_right _ _
  have hm0 : 0 < min (a₁ - a₂) (b₂ - b₁) := lt_min (by linarith) (by linarith)
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hεa : 2 * ε < a₁ - a₂ := by rw [hε]; linarith
  have hεb : 2 * ε < b₂ - b₁ := by rw [hε]; linarith
  set ε' := (γ₁ - γ₂) / 4 with hε'
  have hε'0 : 0 < ε' := by rw [hε']; linarith
  -- the radial bump: `1` on `[a₁ − ε, b₁ + ε]`, support `(a₁ − 2ε, b₁ + 2ε)`
  let f : ContDiffBump ((a₁ + b₁) / 2 : ℝ) :=
    ⟨(b₁ - a₁) / 2 + ε, (b₁ - a₁) / 2 + 2 * ε, by linarith, by linarith⟩
  -- the angular bump: `1` on `|t − 1| ≤ 1 − γ₁ + ε'`, support `|t − 1| < 1 − γ₁ + 2 ε'`
  let g : ContDiffBump (1 : ℝ) := ⟨1 - γ₁ + ε', 1 - γ₁ + 2 * ε', by linarith, by linarith⟩
  set χ : E3 → ℝ := fun z => f ‖z‖ * g (inner ℝ u z / ‖z‖) with hχ
  -- `χ z ≠ 0` forces the radius and the angle into the supports
  have hnz : ∀ z, χ z ≠ 0 →
      (a₁ - 2 * ε < ‖z‖ ∧ ‖z‖ < b₁ + 2 * ε) ∧ γ₁ - 2 * ε' < inner ℝ u z / ‖z‖ := by
    intro z hz
    have hf : f ‖z‖ ≠ 0 := left_ne_zero_of_mul hz
    have hg : g (inner ℝ u z / ‖z‖) ≠ 0 := right_ne_zero_of_mul hz
    have hf' : ‖z‖ ∈ Metric.ball ((a₁ + b₁) / 2) ((b₁ - a₁) / 2 + 2 * ε) := by
      rw [← f.support_eq]; exact hf
    have hg' : inner ℝ u z / ‖z‖ ∈ Metric.ball (1 : ℝ) (1 - γ₁ + 2 * ε') := by
      rw [← g.support_eq]; exact hg
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hf' hg'
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have hpos : ∀ z, χ z ≠ 0 → 0 < ‖z‖ := fun z hz => by linarith [(hnz z hz).1.1]
  -- the closed set that contains the support
  set K := {z : E3 | (a₁ - 2 * ε ≤ ‖z‖ ∧ ‖z‖ ≤ b₁ + 2 * ε) ∧
    (γ₁ - 2 * ε') * ‖z‖ ≤ inner ℝ u z} with hK
  have hsuppK : tsupport χ ⊆ K := by
    refine closure_minimal (fun z hz => ?_) (isClosed_coneAnn u _ _ _)
    obtain ⟨⟨h1, h2⟩, h3⟩ := hnz z hz
    have hn := hpos z hz
    refine ⟨⟨h1.le, h2.le⟩, ?_⟩
    rw [lt_div_iff₀ hn] at h3
    linarith
  have hKsub : K ⊆ coneP u γ₂ a₂ b₂ := by
    rintro z ⟨⟨h1, h2⟩, h3⟩
    have hn : 0 < ‖z‖ := by linarith
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    simp only [cone, mem_ofPred_eq]
    have : γ₂ * ‖z‖ < (γ₁ - 2 * ε') * ‖z‖ :=
      mul_lt_mul_of_pos_right (by rw [hε']; linarith) hn
    linarith
  refine ⟨χ, ?_, ?_, hsuppK.trans hKsub, ?_⟩
  · -- smooth away from `0`; identically `0` near `0`
    rw [contDiff_iff_contDiffAt]
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · have hev : χ =ᶠ[𝓝 0] fun _ => 0 := by
        have hball : Metric.ball (0 : E3) (a₁ - 2 * ε) ∈ 𝓝 (0 : E3) :=
          Metric.ball_mem_nhds _ (by linarith)
        filter_upwards [hball] with y hy
        by_contra hne
        have := (hnz y hne).1.1
        rw [Metric.mem_ball, dist_zero_right] at hy
        linarith
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
      have h1 : ContDiffAt ℝ 1 (fun y : E3 => ‖y‖) z := contDiffAt_norm ℝ hz
      have h2 : ContDiffAt ℝ 1 (fun y : E3 => inner ℝ u y) z :=
        (contDiff_const.inner ℝ contDiff_id).contDiffAt
      exact (f.contDiff.contDiffAt.comp z h1).mul
        (g.contDiff.contDiffAt.comp z (h2.div h1 hn))
  · refine (isCompact_closedBall (0 : E3) (b₁ + 2 * ε)).of_isClosed_subset (isClosed_tsupport _)
      (hsuppK.trans fun z hz => ?_)
    rw [Metric.mem_closedBall, dist_zero_right]; exact hz.1.2
  · rintro z ⟨⟨h1, h2⟩, h3⟩
    simp only [cone, mem_ofPred_eq] at h3
    set U := {y : E3 | (a₁ - ε < ‖y‖ ∧ ‖y‖ < b₁ + ε) ∧ (γ₁ - ε') * ‖y‖ < inner ℝ u y} with hU
    have hUo : IsOpen U :=
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).inter
        (isOpen_lt (continuous_const.mul continuous_norm) (continuous_const.inner continuous_id))
    have hzU : z ∈ U := by
      have hn : 0 < ‖z‖ := by linarith
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      have : (γ₁ - ε') * ‖z‖ < γ₁ * ‖z‖ := mul_lt_mul_of_pos_right (by linarith) hn
      linarith
    filter_upwards [hUo.mem_nhds hzU] with y hy
    obtain ⟨⟨hy1, hy2⟩, hy3⟩ := hy
    have hyn : 0 < ‖y‖ := by linarith
    have hf1 : f ‖y‖ = 1 := by
      refine f.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> simp only [f] <;> linarith
    have hg1 : g (inner ℝ u y / ‖y‖) = 1 := by
      refine g.one_of_mem_closedBall ?_
      have hle := angle_le_one hu (norm_pos_iff.1 hyn)
      have hlo : γ₁ - ε' < inner ℝ u y / ‖y‖ := by rw [lt_div_iff₀ hyn]; linarith
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> simp only [g] <;> linarith
    simp only [χ, hf1, hg1, mul_one]

end Cutoff

end MathlibExt.Analysis.Scattering.CapCoverRotations3D
