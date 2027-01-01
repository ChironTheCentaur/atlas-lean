/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.LocalInjectivity3D
public import MathlibExt.Analysis.Scattering.CollarCutConnected3D

/-!
# The tensor chart class is inhabited

Step 6 of rung 5d (non-vacuity, first part): an explicit chart class `K₁` and an explicit member
of it, so `ChartAt K₁` is nonempty and `LocalInjectivity K₁ Nt` is not a statement about an empty
family of charts.

The member is the flat case: `O = id`, `rr = 1`, `d = 1/5`, the Euclidean metric `G z = ⟪·,·⟫`,
the collar the shell `1/2 < ‖z‖ < 2` and the foliation `x̃ z = ‖z‖²` (Hessian `2 ⟪·,·⟫`, so
`κ_min = 1/2` works on the shell). Every cap with `η ≤ η̄ = 1/10` lies in the shell: on the
closed chart region `‖Ψ‖ ≥ ρ − d r ≥ s₀ − 1/5 ≥ 9/10` and `‖Ψ‖ ≤ 1 + l₂ η ≤ 7/5`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.TensorChartClassWitness3D

open Set
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D
open MathlibExt.Analysis.Scattering.TensorChartClass3D
open MathlibExt.Analysis.Scattering.LocalInjectivity3D

/-- The witness class. -/
noncomputable def K₁ : TensorChartClass3D.ChartClass where
  rlo := 1
  rhi := 1
  dlo := 1 / 5
  dhi := 1 / 5
  l₂ := 4
  lt := 1 / 2
  lw := 1 / 2
  lℓ := 1
  B := 2
  cG := 1 / 2
  xext := 1 / 4
  κmin := 1 / 2
  Bx := 4
  cx := 1
  m₁ := 1 / 5
  m₂ := 1
  m₃ := 1
  m₄ := 2 / 5
  ηbar := 1 / 10
  rlo_pos := by norm_num
  rlo_le := le_rfl
  dlo_pos := by norm_num
  dlo_le := le_rfl
  dhi_le_one := by norm_num
  lt_pos := by norm_num
  lw_pos := by norm_num
  lℓ_pos := by norm_num
  lateral_room := by norm_num
  B_nonneg := by norm_num
  cG_pos := by norm_num
  xext_pos := by norm_num
  κmin_pos := by norm_num
  cx_pos := by norm_num
  m₁_pos := by norm_num
  m₂_pos := by norm_num
  m₃_pos := by norm_num
  m₄_pos := by norm_num
  ηbar_pos := by norm_num
  d_ceiling := by norm_num

/-- The Euclidean inner product, as a real bilinear form. -/
noncomputable def B₁ : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ

@[simp] lemma B₁_apply (u w : E3) : B₁ u w = inner ℝ u w := rfl

lemma norm_B₁_le : ‖B₁‖ ≤ 1 := norm_innerSL_le ℝ

/-- The Euclidean metric. -/
noncomputable def G₁ : Form3D := fun _ => B₁

lemma fderiv_G₁ (z : E3) : fderiv ℝ G₁ z = 0 := by
  unfold G₁; exact fderiv_const_apply _

/-- The collar: the shell `1/2 < ‖z‖ < 2`. -/
def U₁ : Set E3 := {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2}

/-- The foliation `x̃ z = ‖z‖²`. -/
noncomputable def xt₁ (z : E3) : ℝ := ‖z‖ ^ 2

/-- The rotation. -/
noncomputable def O₁ : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.refl ℝ E3

lemma fderiv_xt₁ : fderiv ℝ xt₁ = fun z => ((2 : ℝ) • B₁) z := by
  funext z
  rw [show xt₁ = fun x : E3 => ‖x‖ ^ 2 from rfl, (hasStrictFDerivAt_norm_sq z).hasFDerivAt.fderiv]
  ext u
  simp [B₁]
  rfl

lemma norm_fderiv_xt₁ (z : E3) : ‖fderiv ℝ xt₁ z‖ = 2 * ‖z‖ := by
  rw [fderiv_xt₁]
  change ‖(2 : ℝ) • B₁ z‖ = 2 * ‖z‖
  rw [norm_smul, show ‖B₁ z‖ = ‖z‖ from innerSL_apply_norm _ _]
  norm_num

lemma fderiv_xt₁_apply (z u : E3) : fderiv ℝ xt₁ z u = 2 * inner ℝ z u := by
  rw [fderiv_xt₁]
  simp

lemma chr_G₁ (z : E3) (m a b : Fin 3) : chr G₁ z m a b = 0 := by
  have hd : ∀ k i j, dg G₁ z k i j = 0 := by
    intro k i j
    simp [dg, fderiv_G₁]
  simp [chr, chrL, hd]

lemma hessG_xt₁ (z u : E3) :
    TensorChartClass3D.ChartClass.hessG G₁ xt₁ z u u = 2 * inner ℝ u u := by
  have h : (fun y => fderiv ℝ xt₁ y u) = fun y =>
      (((2 : ℝ) • B₁).flip u) y := by
    funext y
    rw [fderiv_xt₁]
    rfl
  simp only [ChartClass.hessG, chr_G₁, zero_mul, Finset.sum_const_zero, zero_mul,
    Finset.sum_const_zero, sub_zero, h, ContinuousLinearMap.fderiv]
  simp

lemma norm_x₀ : ‖x₀ O₁ 1‖ = 1 := by
  simp [x₀, O₁, e]

lemma norm_uhat (w : E3) : ‖uhat w‖ = 1 := by
  have hq : 0 < √(1 + w 1 ^ 2 + w 2 ^ 2) := by positivity
  have hl : ‖lift w‖ = √(1 + w 1 ^ 2 + w 2 ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [lift, e, Fin.sum_univ_three]
  rw [uhat, norm_smul, hl, norm_inv, Real.norm_of_nonneg hq.le, inv_mul_cancel₀ hq.ne']

lemma cap_sub₁ (η : ℝ) (hη : η ∈ Ioc 0 K₁.ηbar) :
    Ψ O₁ 1 (1 / 5) η '' closure (region O₁ 1 (1 / 5) η (K₁.l₂ * η)) ⊆ U₁ := by
  obtain ⟨hη0, hη1⟩ := hη
  change η ≤ 1 / 10 at hη1
  have hcl : closure (region O₁ 1 (1 / 5) η (K₁.l₂ * η)) ⊆
      {w | 0 ≤ xc 1 (1 / 5) η w ∧ ‖Ψ O₁ 1 (1 / 5) η w‖ ≤ 1 + 4 * η} := by
    apply closure_minimal
    · intro w hw
      exact ⟨hw.1.le, hw.2.le⟩
    · have hx : Continuous (xc 1 (1 / 5) η) := (contDiff_xc (n := 0)).continuous
      have hΨ : Continuous fun w => ‖Ψ O₁ 1 (1 / 5) η w‖ := (contDiff_Ψ (n := 0)).continuous.norm
      exact (isClosed_le continuous_const hx).inter (isClosed_le hΨ continuous_const)
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨hx, hΨ⟩ := hcl hw
  have hs : s₀ 1 (1 / 5) η = 6 / 5 - η := by simp [s₀]; ring
  have hρ : ρc 1 (1 / 5) η w = s₀ 1 (1 / 5) η + xc 1 (1 / 5) η w := by
    simp only [ρc, xc]; ring
  have hlow : ρc 1 (1 / 5) η w - 1 / 5 ≤ ‖Ψ O₁ 1 (1 / 5) η w‖ := by
    have h := norm_sub_norm_le (ρc 1 (1 / 5) η w • O₁ (uhat w)) ((1 / 5 : ℝ) • x₀ O₁ 1)
    rw [norm_smul, norm_smul, LinearIsometryEquiv.norm_map, norm_uhat, norm_x₀] at h
    have hρ0 : 0 ≤ ρc 1 (1 / 5) η w := by rw [hρ, hs]; linarith
    rw [Real.norm_of_nonneg hρ0] at h
    have : Ψ O₁ 1 (1 / 5) η w = ρc 1 (1 / 5) η w • O₁ (uhat w) - (1 / 5 : ℝ) • x₀ O₁ 1 := by
      simp only [Ψ]; abel
    rw [this]; norm_num at h ⊢; linarith
  refine ⟨?_, ?_⟩ <;> [skip; skip]
  · rw [hρ, hs] at hlow; linarith
  · linarith

/-- **The witness**: the flat cap is a member of `K₁`. -/
theorem mem₁ : K₁.Mem O₁ 1 (1 / 5) G₁ U₁ xt₁ where
  rr_mem := ⟨le_rfl, le_rfl⟩
  collar_ball := by
    intro z hz
    rw [Metric.mem_ball] at hz
    change dist z (x₀ O₁ 1) < 1 / 4 at hz
    rw [dist_eq_norm] at hz
    have h1 := norm_sub_norm_le z (x₀ O₁ 1)
    have h2 := norm_sub_norm_le (x₀ O₁ 1) z
    rw [norm_x₀] at h1 h2
    rw [norm_sub_rev] at h2
    exact ⟨by linarith, by linarith⟩
  d_mem := ⟨le_rfl, le_rfl⟩
  smooth := contDiff_const
  metric :=
    { smooth := contDiff_const
      symm := fun _ u w => real_inner_comm w u
      coercive := fun _ => ⟨1, one_pos, fun u => by
        change 1 * ‖u‖ * ‖u‖ ≤ inner ℝ u u
        rw [real_inner_self_eq_norm_mul_norm, one_mul]⟩ }
  symm := fun _ u w => real_inner_comm w u
  c4 := by
    intro z _ m _
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [norm_iteratedFDeriv_zero]
      exact norm_B₁_le.trans (by norm_num [K₁])
    · rw [show G₁ = fun _ => B₁ from rfl, iteratedFDeriv_const_of_ne hm.ne']
      simp [K₁]
  coercive := by
    intro z _ u
    change (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ inner ℝ u u
    rw [real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖u‖]
  xt_smooth := (contDiff_norm_sq ℝ).contDiffOn
  xt_c2 := by
    intro z hz m hm
    obtain ⟨_, hz2⟩ := hz
    change _ ≤ (4 : ℝ)
    interval_cases m
    · rw [norm_iteratedFDeriv_zero]
      simp only [xt₁, norm_pow, norm_norm]
      nlinarith [norm_nonneg z]
    · rw [norm_iteratedFDeriv_one, norm_fderiv_xt₁]; linarith
    · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, fderiv_xt₁,
        ContinuousLinearMap.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
      change ‖(2 : ℝ) • B₁ x‖ ≤ 4 * ‖x‖
      rw [norm_smul, show ‖B₁ x‖ = ‖x‖ from innerSL_apply_norm _ _, Real.norm_two]
      nlinarith [norm_nonneg x]
  xt_grad := by
    intro z hz
    rw [norm_fderiv_xt₁]
    change (1 : ℝ) ≤ _
    linarith [hz.1]
  convex := by
    intro z hz u _
    rw [hessG_xt₁, norm_fderiv_xt₁]
    change (1 / 2 : ℝ) * (2 * ‖z‖) * inner ℝ u u ≤ _
    have hu : 0 ≤ inner ℝ u u := real_inner_self_nonneg
    nlinarith [hz.2]
  s₀_margin := by
    change (1 / 5 : ℝ) ≤ (1 + 1 / 5) * 1 - 1
    norm_num
  hc_margin := by
    change (2 / 5 : ℝ) ≤ ((1 + 1 / 5) * 1) ^ 2 + (1 / 5) ^ 2 * 1 ^ 2 - 1 ^ 2
    norm_num
  cap_sub := cap_sub₁

/-- The launch cutoff of the witness: `χ(λ) = max 0 (1/4 - λ²)`, supported in `[-1/2, 1/2]`
(REVIEW_FAMILY_PLAN_SECOND A2: the miss margin on `chart₁` then has a factor 4). -/
noncomputable def χ₁ (lam : ℝ) : ℝ := max 0 (1 / 4 - lam ^ 2)

theorem χ₁_ne_zero_iff (lam : ℝ) : χ₁ lam ≠ 0 ↔ |lam| < 1 / 2 := by
  have h : lam ^ 2 < 1 / 4 ↔ |lam| < 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sq_lt_sq,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [← h, χ₁]
  constructor
  · intro hne
    by_contra hle
    exact hne (max_eq_left (by linarith [not_lt.1 hle]))
  · intro hlt
    exact (lt_max_of_lt_right (by linarith : (0 : ℝ) < 1 / 4 - lam ^ 2)).ne'

/-- The 5d class over `K₁`: weight `r = 0`, launch cutoff `χ₁` (support `(-1/2, 1/2)`). -/
noncomputable def K₁' : LocalInjectivity3D.ChartClass where
  toChartClass := K₁
  r := 0
  χ := χ₁
  χ_ne_zero := ⟨1 / 2, by norm_num, fun lam hlam => (χ₁_ne_zero_iff lam).2 (abs_lt.2 hlam)⟩
  Λχ := 1 / 2
  χ_supp := fun lam h => ((χ₁_ne_zero_iff lam).1 h).le

/-- A chart of `K₁'` at every height `η ∈ (0, η̄]`. -/
noncomputable def chart₁ (η : ℝ) (hη : η ∈ Ioc 0 K₁.ηbar) : ChartAt K₁' where
  O := O₁
  rr := 1
  d := 1 / 5
  G := G₁
  Ucol := U₁
  xt := xt₁
  η := η
  mem := mem₁
  η_pos := hη.1
  s₀_pos := by
    have h : η ≤ 1 / 10 := hη.2
    simp only [s₀]; linarith

/-- The witness meets the bend d-ceiling `d / ((1 + d) r) < κ_min c_G` (REVIEW_1783_SECOND C2):
`1/6 < 1/4`. -/
theorem d_ceiling₁ : K₁.dhi / ((1 + K₁.dhi) * K₁.rlo) < K₁.κmin * K₁.cG := by
  change (1 / 5 : ℝ) / ((1 + 1 / 5) * 1) < 1 / 2 * (1 / 2)
  norm_num

/-- **Step 6 (i, class part)**: the 5d class `K₁'` has a chart at every height `η ∈ (0, η̄]`. -/
theorem chartAt_nonempty (η : ℝ) (hη : η ∈ Ioc 0 K₁.ηbar) :
    ∃ c : ChartAt K₁', c.η = η := ⟨chart₁ η hη, rfl⟩

end MathlibExt.Analysis.Scattering.TensorChartClassWitness3D
