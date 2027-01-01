/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CapToEuclid3D

/-!
# The pieces of the cap cover: cone-annuli (REMAINING_INPUTS item 2, CAP_COVER_PLAN §5)

The cap cover of the shell's layer steps uses, around a unit direction `e`, the **cone-annulus**
`coneP e γ a b = {a < ‖z‖ < b, γ ‖z‖ < ⟪e, z⟫}`: the points at radii in `(a, b)` whose angle with
`e` is below `arccos γ`. This file proves the facts of the plan that do not involve a chart:

* `isOpen_coneP`;
* `exists_finite_dirs` (P2): for `γ < 1` finitely many unit directions whose cones cover every
  `z ≠ 0` (compactness of the sphere), so the pieces cover every annulus;
* `isPreconnected_coneP_inter` (P3): for `γ ≥ 0` the overlap of two cone-annuli with the same radii
  is preconnected (the image of a convex set times an interval under radial rescaling), which is
  what UC on the overlaps needs;
* `smul_mem_cone`: the cones are radial;
* `mem_image_region_of` and `coneP_subset_image_region` (P1): a cone-annulus around the cap point
  `O e₀` lies in the image of the polar cap region as soon as its lowest corner does (the
  inequality `hcorner`), read off the inverse pair `Ψ`, `Φ` (`isInvPair_cap`).

No mathematical novelty is claimed.
-/

@[expose] public section

open Set Metric

noncomputable section

namespace MathlibExt.Analysis.Scattering.CapCoverCones3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (Ψ Φ x₀ s₀ e region xc_eq)

/-- The cone around `e` of aperture `arccos γ` (open, without the apex for `γ ≥ 0`). -/
def cone (e : E3) (γ : ℝ) : Set E3 := {z | γ * ‖z‖ < inner ℝ e z}

/-- **The cone-annulus** `{a < ‖z‖ < b, γ ‖z‖ < ⟪e, z⟫}`. -/
def coneP (e : E3) (γ a b : ℝ) : Set E3 := {z | a < ‖z‖ ∧ ‖z‖ < b} ∩ cone e γ

theorem isOpen_cone (e : E3) (γ : ℝ) : IsOpen (cone e γ) :=
  isOpen_lt (continuous_const.mul continuous_norm) (continuous_const.inner continuous_id)

theorem isOpen_coneP (e : E3) (γ a b : ℝ) : IsOpen (coneP e γ a b) :=
  ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).inter (isOpen_cone e γ)

/-- For `γ ≥ 0` the apex is not in the cone. -/
theorem ne_zero_of_mem_cone {e : E3} {γ : ℝ} (hγ : 0 ≤ γ) {z : E3} (hz : z ∈ cone e γ) :
    z ≠ 0 := by
  rintro rfl
  simp [cone] at hz

/-- The cone is convex for `γ ≥ 0` (`γ ‖·‖ − ⟪e, ·⟫` is convex). -/
theorem convex_cone {e : E3} {γ : ℝ} (hγ : 0 ≤ γ) : Convex ℝ (cone e γ) := by
  intro x hx y hy a b ha hb hab
  simp only [cone, mem_ofPred_eq] at hx hy ⊢
  have hn : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_add] at hab
    subst hab
    simp only [zero_smul, zero_add, one_smul, zero_mul, one_mul]
    exact hy
  · calc γ * ‖a • x + b • y‖ ≤ γ * (a * ‖x‖ + b * ‖y‖) := mul_le_mul_of_nonneg_left hn hγ
      _ = a * (γ * ‖x‖) + b * (γ * ‖y‖) := by ring
      _ < a * inner ℝ e x + b * inner ℝ e y := by
        have h1 : a * (γ * ‖x‖) < a * inner ℝ e x := mul_lt_mul_of_pos_left hx ha'
        have h2 : b * (γ * ‖y‖) ≤ b * inner ℝ e y := mul_le_mul_of_nonneg_left hy.le hb
        linarith

/-- The cone is invariant under positive scaling. -/
theorem smul_mem_cone {e : E3} {γ : ℝ} {z : E3} (hz : z ∈ cone e γ) {t : ℝ} (ht : 0 < t) :
    t • z ∈ cone e γ := by
  simp only [cone, mem_ofPred_eq] at hz ⊢
  rw [norm_smul, Real.norm_of_nonneg ht.le, inner_smul_right]
  nlinarith

/-- **(P2) Finitely many directions cover.** For `γ < 1` there are finitely many unit vectors
whose cones contain every `z ≠ 0`. -/
theorem exists_finite_dirs {γ : ℝ} (hγ : γ < 1) :
    ∃ s : Finset E3, (∀ e ∈ s, ‖e‖ = 1) ∧ ∀ z : E3, z ≠ 0 → ∃ e ∈ s, z ∈ cone e γ := by
  classical
  have hK : IsCompact (sphere (0 : E3) 1) := isCompact_sphere 0 1
  have hself : ∀ u ∈ sphere (0 : E3) 1, u ∈ cone u γ := fun u hu => by
    have hu1 : ‖u‖ = 1 := by simpa using hu
    simp only [cone, mem_ofPred_eq, hu1, mul_one, real_inner_self_eq_norm_sq, one_pow]
    exact hγ
  obtain ⟨t, htS, htf, hcov⟩ := hK.elim_finite_subcover_image (b := sphere (0 : E3) 1)
    (c := fun e => cone e γ) (fun e _ => isOpen_cone e γ)
    (fun u hu => mem_biUnion hu (hself u hu))
  refine ⟨htf.toFinset, fun e he => by simpa using htS ((Finite.mem_toFinset htf).1 he), ?_⟩
  intro z hz
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hu : ‖z‖⁻¹ • z ∈ sphere (0 : E3) 1 := by
    simp [norm_smul, inv_mul_cancel₀ hn.ne']
  obtain ⟨e, het, hec⟩ := mem_iUnion₂.1 (hcov hu)
  refine ⟨e, (Finite.mem_toFinset htf).2 het, ?_⟩
  have := smul_mem_cone hec (t := ‖z‖) hn
  rwa [smul_smul, mul_inv_cancel₀ hn.ne', one_smul] at this

/-- **(P3) Overlaps are preconnected.** For `γ ≥ 0` and `0 ≤ a`, the overlap of two cone-annuli
with the same radii is the image of (convex cone) × `(a, b)` under `(z, t) ↦ (t/‖z‖) z`. -/
theorem isPreconnected_coneP_inter {e₁ e₂ : E3} {γ a b : ℝ} (hγ : 0 ≤ γ) (ha : 0 ≤ a) :
    IsPreconnected (coneP e₁ γ a b ∩ coneP e₂ γ a b) := by
  set C := cone e₁ γ ∩ cone e₂ γ
  have hC : Convex ℝ C := (convex_cone hγ).inter (convex_cone hγ)
  have hP : IsPreconnected (C ×ˢ Ioo a b) :=
    hC.isPreconnected.prod (convex_Ioo a b).isPreconnected
  set φ : E3 × ℝ → E3 := fun p => (p.2 / ‖p.1‖) • p.1
  have hφ : ContinuousOn φ (C ×ˢ Ioo a b) := by
    refine ContinuousOn.smul (ContinuousOn.div continuous_snd.continuousOn
      (continuous_norm.comp continuous_fst).continuousOn fun p hp => ?_) continuous_fst.continuousOn
    exact norm_ne_zero_iff.2 (ne_zero_of_mem_cone hγ hp.1.1)
  have himg : φ '' (C ×ˢ Ioo a b) = coneP e₁ γ a b ∩ coneP e₂ γ a b := by
    ext w
    constructor
    · rintro ⟨⟨z, t⟩, ⟨⟨h1, h2⟩, ht⟩, rfl⟩
      have hz := ne_zero_of_mem_cone hγ h1
      have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
      have hpos : 0 < t / ‖z‖ := div_pos (ha.trans_lt ht.1) hn
      have hnorm : ‖φ (z, t)‖ = t := by
        simp only [φ, norm_smul, Real.norm_of_nonneg hpos.le]
        field_simp
      exact ⟨⟨⟨by rw [hnorm]; exact ht.1, by rw [hnorm]; exact ht.2⟩, smul_mem_cone h1 hpos⟩,
        ⟨⟨by rw [hnorm]; exact ht.1, by rw [hnorm]; exact ht.2⟩, smul_mem_cone h2 hpos⟩⟩
    · rintro ⟨⟨hr, h1⟩, ⟨-, h2⟩⟩
      have hz := ne_zero_of_mem_cone hγ h1
      have hn : 0 < ‖w‖ := norm_pos_iff.2 hz
      refine ⟨(w, ‖w‖), ⟨⟨h1, h2⟩, hr⟩, ?_⟩
      simp only [φ, div_self hn.ne', one_smul]
  rw [← himg]
  exact hP.image φ hφ

/-! ## (P1) A cone-annulus lies in the cap region -/

section Chart

variable {O : E3 ≃ₗᵢ[ℝ] E3} {r d η η₂ : ℝ}

/-- The image of the polar cap region, in Euclidean terms: a point of the half-space
`⟪O e₀, z + d x₀⟫ > 0` outside the ball `‖z + d x₀‖ ≤ s₀` and inside `‖z‖ < r + η₂`. -/
theorem mem_image_region_of (hs : 0 < s₀ r d η) {z : E3}
    (hH : 0 < inner ℝ (O (e 0)) (z + d • x₀ O r)) (hlo : s₀ r d η < ‖z + d • x₀ O r‖)
    (hhi : ‖z‖ < r + η₂) : z ∈ Ψ O r d η '' region O r d η η₂ := by
  have hzH : z ∈ CapToEuclid3D.capH O r d := by
    change 0 < (O.symm (z + d • x₀ O r)) 0
    have : (O.symm (z + d • x₀ O r)) 0 = inner ℝ (O (e 0)) (z + d • x₀ O r) := by
      conv_rhs => rw [← O.apply_symm_apply (z + d • x₀ O r), O.inner_map_map]
      simp [PolarCapScatChart3D.e, EuclideanSpace.inner_single_left]
    rw [this]; exact hH
  have hΨ := CapToEuclid3D.Ψ_Φ (η := η) hs hzH
  refine ⟨Φ O r d η z, ⟨?_, ?_⟩, hΨ⟩
  · rw [PolarCapScatChart3D.xc_eq hs, hΨ]
    simp only [s₀] at hlo
    linarith
  · rw [hΨ]; exact hhi

/-- **(P1)** For `γ ≥ 0`, `0 < d`, `0 ≤ r`, `0 ≤ r − δ`, `h ≤ η₂` and the corner inequality
`s₀² ≤ (r − δ)² + 2 d r γ (r − δ) + d² r²`, the cone-annulus around `O e₀` of radii
`(r − δ, r + h)` lies in the image of the cap region. -/
theorem coneP_subset_image_region (hs : 0 < s₀ r d η) {γ δ h : ℝ} (hγ : 0 ≤ γ) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (hδ : 0 ≤ r - δ) (hh : h ≤ η₂)
    (hcorner : s₀ r d η ^ 2 ≤ (r - δ) ^ 2 + 2 * d * r * γ * (r - δ) + d ^ 2 * r ^ 2) :
    coneP (O (e 0)) γ (r - δ) (r + h) ⊆ Ψ O r d η '' region O r d η η₂ := by
  rintro z ⟨⟨hlo, hhi⟩, hc⟩
  simp only [cone, Set.mem_ofPred_eq] at hc
  have he1 : ‖O (e 0)‖ = 1 := by
    rw [O.norm_map]; simp [PolarCapScatChart3D.e]
  have hx₀ : x₀ O r = r • O (e 0) := rfl
  have hin : inner ℝ (O (e 0)) (z + d • x₀ O r) = inner ℝ (O (e 0)) z + d * r := by
    rw [inner_add_right, hx₀, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, he1]
    ring
  have hn0 : 0 ≤ ‖z‖ := norm_nonneg _
  have hez : 0 ≤ inner ℝ (O (e 0)) z := (mul_nonneg hγ hn0).trans hc.le
  refine mem_image_region_of hs ?_ ?_ (by linarith)
  · rw [hin]
    have : 0 < inner ℝ (O (e 0)) z := (mul_nonneg hγ hn0).trans_lt hc
    nlinarith [mul_nonneg hd hr]
  · have hsq : ‖z + d • x₀ O r‖ ^ 2 = ‖z‖ ^ 2 + 2 * d * r * inner ℝ (O (e 0)) z + d ^ 2 * r ^ 2 := by
      rw [@norm_add_sq_real, hx₀, smul_smul, inner_smul_right, norm_smul, he1,
        Real.norm_of_nonneg (mul_nonneg hd hr), real_inner_comm z]
      ring
    have hlo2 : (r - δ) ^ 2 + 2 * d * r * γ * (r - δ) + d ^ 2 * r ^ 2 <
        ‖z‖ ^ 2 + 2 * d * r * inner ℝ (O (e 0)) z + d ^ 2 * r ^ 2 := by
      have h1 : (r - δ) ^ 2 < ‖z‖ ^ 2 := by nlinarith
      have h2 : 2 * d * r * γ * (r - δ) ≤ 2 * d * r * inner ℝ (O (e 0)) z := by
        have : γ * (r - δ) ≤ inner ℝ (O (e 0)) z := by nlinarith
        have h2dr : 0 ≤ 2 * d * r := by positivity
        nlinarith
      linarith
    have hpos : 0 ≤ ‖z + d • x₀ O r‖ := norm_nonneg _
    nlinarith [hs.le]

/-- **The corner inequality with explicit choices** (CAP_COVER_PLAN §5): depth `δ = η/2` and cone
parameter `γ = 1 − a η` with `a = (1 + d)/(4 d r_hi)`, for every `0 < r ≤ r_hi` and
`η ≤ (1 + d) r / 2`, `d ≤ 1`. -/
theorem corner_ok {d r rhi η : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hr : 0 < r) (hrr : r ≤ rhi) (hη : 0 ≤ η)
    (hηr : η ≤ (1 + d) * r / 2) :
    s₀ r d η ^ 2 ≤ (r - η / 2) ^ 2 + 2 * d * r * (1 - (1 + d) / (4 * d * rhi) * η) * (r - η / 2) +
      d ^ 2 * r ^ 2 := by
  have hrhi : 0 < rhi := hr.trans_le hrr
  set a := (1 + d) / (4 * d * rhi) with ha
  have ha' : a * (4 * d * rhi) = 1 + d := by rw [ha]; field_simp
  have ha0 : 0 ≤ a := by positivity
  -- `2 d a r² ≤ (1 + d) r / 2`
  have hkey : 2 * d * a * r ^ 2 ≤ (1 + d) * r / 2 := by
    have : 2 * d * a * r ^ 2 = (1 + d) * r / 2 * (r / rhi) := by
      field_simp; nlinarith [ha']
    rw [this]
    have : r / rhi ≤ 1 := (div_le_one hrhi).2 hrr
    nlinarith [mul_pos (by linarith : (0:ℝ) < 1 + d) hr]
  have hrη : 0 ≤ r - η / 2 := by nlinarith [mul_le_mul_of_nonneg_right hd1 hr.le]
  have hA : 2 * d * r * (a * η) * (r - η / 2) ≤ 2 * d * a * r ^ 2 * η := by
    have : 0 ≤ 2 * d * r * (a * η) * (η / 2) := by positivity
    nlinarith
  simp only [s₀]
  nlinarith [mul_le_mul_of_nonneg_right hkey hη]

end Chart

end MathlibExt.Analysis.Scattering.CapCoverCones3D
