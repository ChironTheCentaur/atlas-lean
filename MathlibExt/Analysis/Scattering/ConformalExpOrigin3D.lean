/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalPolarExp3D
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The Exponential Map of a Conformal Metric at the Origin (AH66E, rung E2)

For `g = e^{2μ} I` and a base point `p` with `|p| ≤ R`, the polar exponential map
`expPolar p v = x(N(v))` (rung C3; `N(v) = e^{μ(p)} |v|`, `x` the unit-speed geodesic from `p` in
direction `v / N(v)`) satisfies `expPolar p 0 = p` and is **strictly differentiable at `0` with
derivative the identity**:

  `HasStrictFDerivAt (expPolar p) id 0`  (`hasStrictFDerivAt_expPolar_zero`).

This is `D exp_p(0) = id`, the fact that makes `exp_p` a local diffeomorphism at the origin. The
polar form is singular at `0` (`v / N(v)` has no limit), so the proof works with the flow
position `F(θ, t) = x_θ(t)` on the compact unit shell `|θ| = e^{-μ(p)}` and its first two
derivatives:

* `F(θ, 0) = p`, so `∂_θ F(θ, 0) = 0`;
* `∂_t F(θ, 0) = θ` on the open energy band, so `∂_θ ∂_t F(θ, 0) = id`;
* by symmetry of second derivatives `∂_t ∂_θ F(θ, 0) = id`, and by uniform continuity on the
  shell `‖∂_θ F(θ, t) - t id‖ ≤ ε t`, `‖∂_t F(θ, t) - θ‖ ≤ ε` for small `t`, uniformly in `θ`.

Since `v = N(v) θ(v)`, `D N · θ + N · D θ = id`, and so `‖D expPolar(v) - id‖ ≤ (2 + e^{μ(p)}) ε`
for small `v ≠ 0`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

open Real Metric Set Filter Topology Asymptotics
open scoped RealInnerProductSpace

section Origin

variable {d : ℕ} {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

local notation "φ" => conformalGeodesicFlow hμ hR

/-- Flow position `F(θ, t) = x(t)` of the geodesic from `(p, θ)`. -/
noncomputable def flowPos (p : Ed d) (z : Ed d × ℝ) : Ed d := (φ z.2 (p, z.1)).1

lemma contDiff_flowPos (p : Ed d) (n : ℕ) : ContDiff ℝ n (flowPos hμ hR p) :=
  contDiff_fst.comp ((conformalGeodesicFlow_contDiff hμ hR n).comp
    ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd))

lemma expPolar_eq_flowPos (p v : Ed d) :
    expPolar hμ hR p v = flowPos hμ hR p (polarDir μ p v, polarRadius μ p v) := rfl

lemma expPolar_zero (p : Ed d) : expPolar hμ hR p 0 = p := by
  simp [expPolar, polarRadius, conformalGeodesicFlow_zero]

lemma flowPos_zero (p θ : Ed d) : flowPos hμ hR p (θ, 0) = p := by
  simp [flowPos, conformalGeodesicFlow_zero]

lemma differentiable_flowPos (p : Ed d) : Differentiable ℝ (flowPos hμ hR p) :=
  (contDiff_flowPos hμ hR p 1).differentiable (by simp)

/-- The time derivative of `F` is the position component of the cut-off field. -/
lemma fderiv_flowPos_time (p θ : Ed d) (t : ℝ) :
    fderiv ℝ (flowPos hμ hR p) (θ, t) (0, 1) = (cutoffField μ hR (φ t (p, θ))).1 := by
  have h1 : HasDerivAt (fun s : ℝ => ((θ, s) : Ed d × ℝ)) ((0 : Ed d), (1 : ℝ)) t :=
    (hasDerivAt_const t θ).prodMk (hasDerivAt_id t)
  have h2 := ((differentiable_flowPos hμ hR p) (θ, t)).hasFDerivAt.comp_hasDerivAt t h1
  have h3 : HasDerivAt (fun s : ℝ => flowPos hμ hR p (θ, s))
      (cutoffField μ hR (φ t (p, θ))).1 t :=
    (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt t
      (conformalGeodesicFlow_hasDerivAt hμ hR (p, θ) t)
  exact h2.unique h3

/-- Open energy band at `p`. -/
def bandAt (μ : Ed d → ℝ) (p : Ed d) : Set (Ed d) :=
  {θ | conformalEnergy μ (p, θ) ∈ Ioo (3 / 4 : ℝ) (5 / 4)}

lemma isOpen_bandAt (p : Ed d) : IsOpen (bandAt μ p) :=
  isOpen_Ioo.preimage ((contDiff_conformalEnergy hμ).continuous.comp
    (continuous_const.prodMk continuous_id))

lemma fderiv_flowPos_time_zero {p θ : Ed d} (hp : ‖p‖ ≤ R) (hθ : θ ∈ bandAt μ p) :
    fderiv ℝ (flowPos hμ hR p) (θ, 0) (0, 1) = θ := by
  rw [fderiv_flowPos_time, conformalGeodesicFlow_zero, cutoffField_eq_factor_smul,
    cutoffFactor_eq_one hR hp (Ioo_subset_Icc_self hθ), one_smul]
  rfl

/-- `F(·, 0) = p` is constant, so its `θ`-derivative vanishes. -/
lemma fderiv_flowPos_space_zero (p θ b : Ed d) :
    fderiv ℝ (flowPos hμ hR p) (θ, 0) (b, 0) = 0 := by
  have h1 : HasFDerivAt (fun w : Ed d => ((w, 0) : Ed d × ℝ))
      (ContinuousLinearMap.inl ℝ (Ed d) ℝ) θ :=
    (ContinuousLinearMap.inl ℝ (Ed d) ℝ).hasFDerivAt
  have h2 := ((differentiable_flowPos hμ hR p) (θ, 0)).hasFDerivAt.comp θ h1
  have h3 : (flowPos hμ hR p ∘ fun w : Ed d => ((w, 0) : Ed d × ℝ)) = fun _ => p := by
    funext w; exact flowPos_zero hμ hR p w
  rw [h3] at h2
  have := congrArg (fun A : Ed d →L[ℝ] Ed d => A b) (h2.unique (hasFDerivAt_const p θ))
  simpa using this

/-- `∂_θ ∂_t F(θ, 0) = id` on the band. -/
lemma fderiv2_flowPos_space_time {p θ : Ed d} (hp : ‖p‖ ≤ R) (hθ : θ ∈ bandAt μ p) (b : Ed d) :
    fderiv ℝ (fderiv ℝ (flowPos hμ hR p)) (θ, 0) (b, 0) (0, 1) = b := by
  have hF2 : Differentiable ℝ (fderiv ℝ (flowPos hμ hR p)) :=
    ((contDiff_flowPos hμ hR p 2).fderiv_right (m := 1) (by norm_num)).differentiable
      (by simp)
  set ev : (Ed d × ℝ →L[ℝ] Ed d) →L[ℝ] Ed d :=
    ContinuousLinearMap.apply ℝ (Ed d) (((0 : Ed d), (1 : ℝ)) : Ed d × ℝ)
  have h1 : HasFDerivAt (fun w : Ed d => ((w, 0) : Ed d × ℝ))
      (ContinuousLinearMap.inl ℝ (Ed d) ℝ) θ :=
    (ContinuousLinearMap.inl ℝ (Ed d) ℝ).hasFDerivAt
  have h2 := (ev.hasFDerivAt.comp _ (hF2 (θ, 0)).hasFDerivAt).comp θ h1
  have heq : (ev ∘ fderiv ℝ (flowPos hμ hR p) ∘ fun w : Ed d => ((w, 0) : Ed d × ℝ)) =ᶠ[𝓝 θ]
      id := by
    filter_upwards [(isOpen_bandAt hμ p).mem_nhds hθ] with w hw
    exact fderiv_flowPos_time_zero hμ hR hp hw
  have h3 := h2.congr_of_eventuallyEq heq.symm
  have := congrArg (fun A : Ed d →L[ℝ] Ed d => A b) (h3.unique (hasFDerivAt_id θ))
  simpa [ev] using this

/-- `∂_t ∂_θ F(θ, 0) = id` on the band (symmetry of second derivatives). -/
lemma fderiv2_flowPos_time_space {p θ : Ed d} (hp : ‖p‖ ≤ R) (hθ : θ ∈ bandAt μ p) (b : Ed d) :
    fderiv ℝ (fderiv ℝ (flowPos hμ hR p)) (θ, 0) (0, 1) (b, 0) = b := by
  have hs := ((contDiff_flowPos hμ hR p 2).contDiffAt (x := (θ, 0))).isSymmSndFDerivAt
    (by simp [minSmoothness_of_isRCLikeNormedField])
  rw [hs]
  exact fderiv2_flowPos_space_time hμ hR hp hθ b

end Origin


section Uniform

variable {d : ℕ} {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

/-- The unit `g(p)`-shell `|θ| = e^{-μ(p)}`. -/
def shellAt (μ : Ed d → ℝ) (p : Ed d) : Set (Ed d) := sphere 0 (Real.exp (-μ p))

lemma isCompact_shellAt (p : Ed d) : IsCompact (shellAt μ p) := isCompact_sphere _ _

lemma conformalEnergy_of_mem_shellAt {p θ : Ed d} (hθ : θ ∈ shellAt μ p) :
    conformalEnergy μ (p, θ) = 1 := by
  have h : ‖θ‖ = Real.exp (-μ p) := by simpa [shellAt] using hθ
  simp only [conformalEnergy, h]
  rw [← Real.exp_nat_mul, ← Real.exp_add]; simp; ring_nf

lemma shellAt_subset_bandAt (p : Ed d) : shellAt μ p ⊆ bandAt μ p := fun θ hθ => by
  simp only [bandAt, mem_setOf_eq, conformalEnergy_of_mem_shellAt hθ]; norm_num

lemma polarDir_mem_shellAt {p v : Ed d} (hv : v ≠ 0) : polarDir μ p v ∈ shellAt μ p := by
  have h := norm_polarDir_sq (μ := μ) (p := p) hv
  have h2 : Real.exp (-(2 * μ p)) = Real.exp (-μ p) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [h2] at h
  have := (sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos _).le).1 h
  simpa [shellAt] using this

lemma norm_zero_one : ‖(((0 : Ed d), (1 : ℝ)) : Ed d × ℝ)‖ = 1 := by
  simp [Prod.norm_def]

lemma norm_inl (b : Ed d) : ‖((b, (0 : ℝ)) : Ed d × ℝ)‖ = ‖b‖ := by
  simp [Prod.norm_def]

/-- **Uniform first-order expansion of the flow position on the shell.** For every `ε > 0` there
is `δ > 0` such that, for `θ` on the unit shell and `0 ≤ t ≤ δ`,
`‖∂_t F(θ, t) - θ‖ ≤ ε`, `‖∂_θ F(θ, t) b - t b‖ ≤ ε t ‖b‖` and `‖F(θ, t) - p - t θ‖ ≤ ε t`. -/
theorem flowPos_uniform {p : Ed d} (hp : ‖p‖ ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ θ ∈ shellAt μ p, ∀ t ∈ Icc 0 δ,
      ‖fderiv ℝ (flowPos hμ hR p) (θ, t) (0, 1) - θ‖ ≤ ε ∧
      (∀ b : Ed d, ‖fderiv ℝ (flowPos hμ hR p) (θ, t) (b, 0) - t • b‖ ≤ ε * t * ‖b‖) ∧
      ‖flowPos hμ hR p (θ, t) - p - t • θ‖ ≤ ε * t := by
  set F := flowPos hμ hR p
  have hC2 := contDiff_flowPos hμ hR p 2
  have hF1 : Continuous (fderiv ℝ F) := hC2.continuous_fderiv (by norm_num)
  have hF2c : ContDiff ℝ 1 (fderiv ℝ F) := hC2.fderiv_right (m := 1) (by norm_num)
  have hF2 : Continuous (fderiv ℝ (fderiv ℝ F)) := hF2c.continuous_fderiv (by norm_num)
  have hF2d : Differentiable ℝ (fderiv ℝ F) := hF2c.differentiable (by simp)
  set K : Set (Ed d × ℝ) := shellAt μ p ×ˢ Icc 0 1
  have hK : IsCompact K := (isCompact_shellAt p).prod isCompact_Icc
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hF1.continuousOn) ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hF2.continuousOn) ε hε
  set δ := min (min δ₁ δ₂ / 2) 1
  have hδ : 0 < δ := lt_min (by positivity) one_pos
  refine ⟨δ, hδ, fun θ hθ t ht => ?_⟩
  have hθb := shellAt_subset_bandAt p hθ
  -- closeness of `(θ, s)` to `(θ, 0)` for `s ∈ [0, δ]`
  have hclose : ∀ s ∈ Icc 0 δ, (θ, s) ∈ K ∧ (θ, (0 : ℝ)) ∈ K ∧
      dist ((θ, s) : Ed d × ℝ) (θ, 0) < min δ₁ δ₂ := by
    intro s hs
    have hs1 : s ≤ 1 := hs.2.trans (min_le_right _ _)
    refine ⟨⟨hθ, hs.1, hs1⟩, ⟨hθ, le_rfl, zero_le_one⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hs.1,
      max_eq_right hs.1]
    have : s ≤ min δ₁ δ₂ / 2 := hs.2.trans (min_le_left _ _)
    linarith [lt_min hδ₁ hδ₂]
  have hB : ∀ s ∈ Icc 0 δ, ‖fderiv ℝ F (θ, s) (0, 1) - θ‖ ≤ ε := by
    intro s hs
    obtain ⟨hK1, hK2, hd⟩ := hclose s hs
    have hlt := h₁ _ hK1 _ hK2 (hd.trans_le (min_le_left _ _))
    rw [dist_eq_norm] at hlt
    have : fderiv ℝ F (θ, s) (0, 1) - θ = (fderiv ℝ F (θ, s) - fderiv ℝ F (θ, 0)) (0, 1) := by
      rw [ContinuousLinearMap.sub_apply, fderiv_flowPos_time_zero hμ hR hp hθb]
    rw [this]
    calc _ ≤ ‖fderiv ℝ F (θ, s) - fderiv ℝ F (θ, 0)‖ * ‖(((0 : Ed d), (1 : ℝ)) : Ed d × ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε := by rw [norm_zero_one, mul_one]; exact hlt.le
  -- time derivative of `s ↦ DF(θ, s)`
  have hpath : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ((θ, s) : Ed d × ℝ)) ((0 : Ed d), (1 : ℝ)) s :=
    fun s => (hasDerivAt_const s θ).prodMk (hasDerivAt_id s)
  refine ⟨hB t ht, fun b => ?_, ?_⟩
  · set G : ℝ → Ed d := fun s => fderiv ℝ F (θ, s) (b, 0) - s • b
    have hG : ∀ s, HasDerivAt G
        (fderiv ℝ (fderiv ℝ F) (θ, s) (0, 1) (b, 0) - b) s := by
      intro s
      have h1 := (hF2d (θ, s)).hasFDerivAt.comp_hasDerivAt s (hpath s)
      have h2 : HasDerivAt (fun s => fderiv ℝ F (θ, s) (b, 0))
          (fderiv ℝ (fderiv ℝ F) (θ, s) (0, 1) (b, 0)) s := by
        have := (ContinuousLinearMap.apply ℝ (Ed d) ((b, 0) : Ed d × ℝ)).hasFDerivAt.comp_hasDerivAt
          s h1
        simpa using this
      have h3 : HasDerivAt (fun s : ℝ => s • b) b s := by
        simpa using (hasDerivAt_id s).smul_const b
      exact h2.sub h3
    have hbound : ∀ s ∈ Ico 0 t,
        ‖fderiv ℝ (fderiv ℝ F) (θ, s) (0, 1) (b, 0) - b‖ ≤ ε * ‖b‖ := by
      intro s hs
      have hs' : s ∈ Icc 0 δ := ⟨hs.1, hs.2.le.trans ht.2⟩
      obtain ⟨hK1, hK2, hd⟩ := hclose s hs'
      have hlt := h₂ _ hK1 _ hK2 (hd.trans_le (min_le_right _ _))
      rw [dist_eq_norm] at hlt
      have : fderiv ℝ (fderiv ℝ F) (θ, s) (0, 1) (b, 0) - b =
          (fderiv ℝ (fderiv ℝ F) (θ, s) - fderiv ℝ (fderiv ℝ F) (θ, 0)) (0, 1) (b, 0) := by
        rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply,
          fderiv2_flowPos_time_space hμ hR hp hθb]
      rw [this]
      calc _ ≤ ‖(fderiv ℝ (fderiv ℝ F) (θ, s) - fderiv ℝ (fderiv ℝ F) (θ, 0)) (0, 1)‖ *
            ‖((b, (0 : ℝ)) : Ed d × ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖fderiv ℝ (fderiv ℝ F) (θ, s) - fderiv ℝ (fderiv ℝ F) (θ, 0)‖ *
            ‖(((0 : Ed d), (1 : ℝ)) : Ed d × ℝ)‖ * ‖b‖ := by
          rw [norm_inl]
          exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ε * ‖b‖ := by
          rw [norm_zero_one, mul_one]
          exact mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s _ => (hG s).hasDerivWithinAt) hbound t ⟨ht.1, le_rfl⟩
    have hG0 : G 0 = 0 := by simp [G, fderiv_flowPos_space_zero]
    rw [hG0, sub_zero, sub_zero] at hmv
    simpa [G, mul_comm, mul_left_comm, mul_assoc] using hmv
  · set H : ℝ → Ed d := fun s => F (θ, s) - s • θ
    have hH : ∀ s, HasDerivAt H (fderiv ℝ F (θ, s) (0, 1) - θ) s := by
      intro s
      have h1 := ((differentiable_flowPos hμ hR p) (θ, s)).hasFDerivAt.comp_hasDerivAt s
        (hpath s)
      have h3 : HasDerivAt (fun s : ℝ => s • θ) θ s := by
        simpa using (hasDerivAt_id s).smul_const θ
      exact h1.sub h3
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s _ => (hH s).hasDerivWithinAt)
      (fun s hs => hB s ⟨hs.1, hs.2.le.trans ht.2⟩) t ⟨ht.1, le_rfl⟩
    have hH0 : H 0 = p := by simp [H, F, flowPos_zero]
    rw [hH0, sub_zero] at hmv
    simpa [H, sub_right_comm] using hmv

end Uniform

end MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
