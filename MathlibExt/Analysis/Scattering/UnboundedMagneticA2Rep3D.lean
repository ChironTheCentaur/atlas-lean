/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA2Div3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticA2Mult3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeSlob3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcHighData3D

/-!
# The A² representation (`a2Rep`)

For `f ∈ L^r(ℝ³)`, `3/2 < r < 3`, vanishing off `closedBall 0 (1/2)`, write
`f = div(χ ∇Φ*f) − ∇χ · (∇Φ*f)` with `K = ∇Φ = z/(4π|z|³)` and a fixed smooth cutoff `χ`
(`χ = 1` on `closedBall 0 (5/8)`, `χ = 0` off `ball 0 (3/4)`). As `q`-data (sign convention of
`qDist`: `⟨q, φ⟩ = ∫ g₀ φ − Σⱼ ∫ gⱼ ∂ⱼφ`):
`a2RepD0 f = −Σⱼ ∂ⱼχ (∇Φ*f)ⱼ`, `a2RepD j f = χ (∇Φ*f)ⱼ`, and every datum is in `W^{t,3}` with
`slobNorm t ≤ C ‖f‖_r` for `0 < t < 2 − 3/r`. Applied to `f = A²` this replaces the `W^{t,3}`
bound of `A²` itself (false for `s < 1/2`) by bounds that hold for every `s > 1/3`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA2Rep3D

open MeasureTheory Set Metric Filter Topology Real
open scoped ENNReal NNReal
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Kernel3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Newton3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Div3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Mult3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The bump behind the cutoff `χ`: `1` on `closedBall 0 (5/8)`, support `ball 0 (3/4)`. -/
def a2Bump : ContDiffBump (0 : R3) := ⟨5 / 8, 3 / 4, by norm_num, by norm_num⟩

/-- The cutoff `χ`. -/
def a2Chi (x : R3) : ℂ := ((a2Bump x : ℝ) : ℂ)

/-- `g₀`-datum of the representation: `−Σⱼ ∂ⱼχ (∇Φ*f)ⱼ`. -/
def a2RepD0 (f : R3 → ℂ) (x : R3) : ℂ := -∑ j, pd j a2Chi x * newtConv j f x

/-- `gⱼ`-datum of the representation: `χ (∇Φ*f)ⱼ`. -/
def a2RepD (j : Fin 3) (f : R3 → ℂ) (x : R3) : ℂ := a2Chi x * newtConv j f x

theorem contDiff_a2Chi : ContDiff ℝ 2 a2Chi :=
  Complex.ofRealCLM.contDiff.comp a2Bump.contDiff

theorem a2Chi_one {x : R3} (hx : ‖x‖ ≤ 5 / 8) : a2Chi x = 1 := by
  unfold a2Chi
  rw [a2Bump.one_of_mem_closedBall (by simpa [a2Bump] using hx)]
  simp

theorem a2Chi_far {x : R3} (hx : 3 / 4 < ‖x‖) : a2Chi x = 0 := by
  unfold a2Chi
  rw [a2Bump.zero_of_le_dist (by simpa [a2Bump] using hx.le)]
  simp

theorem norm_a2Chi_le (x : R3) : ‖a2Chi x‖ ≤ 1 := by
  unfold a2Chi
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (a2Bump.nonneg)]
  exact a2Bump.le_one

theorem contDiff_pd_a2Chi (j : Fin 3) : ContDiff ℝ 1 (pd j a2Chi) :=
  (contDiff_a2Chi.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem pd_a2Chi_far (j : Fin 3) {x : R3} (hx : 3 / 4 < ‖x‖) : pd j a2Chi x = 0 := by
  unfold pd
  rw [fderiv_eq_zero_of_far (fun y hy => a2Chi_far hy) hx]
  rfl

/-- A `C¹` function vanishing off a ball is bounded and Lipschitz. -/
theorem bdd_lip_of_far {h : R3 → ℂ} (hh : ContDiff ℝ 1 h) {R : ℝ}
    (hR : ∀ x, R < ‖x‖ → h x = 0) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ (∀ x, ‖h x‖ ≤ M) ∧ ∀ x y, ‖h x - h y‖ ≤ L * ‖x - y‖ := by
  have hc : HasCompactSupport h := hasCompactSupport_of_far hR
  obtain ⟨M, hM⟩ := hh.continuous.norm.bddAbove_range_of_hasCompactSupport hc.norm
  obtain ⟨D, hD⟩ := (hh.continuous_fderiv one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
    (hc.fderiv (𝕜 := ℝ)).norm
  refine ⟨max M 0, max D 0, le_max_right _ _, le_max_right _ _,
    fun x => (hM ⟨x, rfl⟩).trans (le_max_left _ _), fun x y => ?_⟩
  have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := h)
    (fun z _ => (hh.differentiable one_ne_zero).differentiableAt)
    (fun z _ => (hD ⟨z, rfl⟩).trans (le_max_left D 0)) (mem_univ y) (mem_univ x)
  exact this

theorem newtAlpha_eq {r : ℝ} (hr : 3 / 2 < r) : newtAlpha r = 2 - 3 / r := by
  unfold newtAlpha youngQ
  have h1 : r ≠ 0 := by linarith
  have h2 : 4 * r - 3 ≠ 0 := by linarith
  field_simp
  ring

theorem pd_chi_mul {φ : R3 → ℂ} (hφ : ContDiff ℝ 1 φ) (j : Fin 3) (x : R3) :
    pd j (fun y => a2Chi y * φ y) x = pd j a2Chi x * φ x + a2Chi x * pd j φ x := by
  unfold pd
  rw [fderiv_fun_mul ((contDiff_a2Chi.differentiable (by norm_num)).differentiableAt)
    ((hφ.differentiable one_ne_zero).differentiableAt)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem memLp_three_of_slob {t : ℝ} {h : R3 → ℂ} (hs : slobNorm t h ≠ ⊤) :
    MemLp h 3 volume :=
  lt_of_le_of_lt (show eLpNorm h 3 volume ≤ slobNorm t h from le_self_add) hs.lt_top

/-- **The A² representation.** See the module docstring. -/
theorem a2Rep {r t : ℝ} (hr : 3 / 2 < r) (hr3 : r < 3) (ht : 0 < t) (htr : t < 2 - 3 / r) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : R3 → ℂ, Measurable f → MemLp f (ENNReal.ofReal r) volume →
      (∀ x, x ∉ closedBall (0 : R3) (1 / 2) → f x = 0) →
      (∀ φ : R3 → ℂ, ContDiff ℝ 1 φ → (∃ B, ∀ x, ‖φ x‖ ≤ B) → (∃ B, ∀ j x, ‖pd j φ x‖ ≤ B) →
          ∫ x, f x * φ x = (∫ x, a2RepD0 f x * φ x) - ∑ j, ∫ x, a2RepD j f x * pd j φ x) ∧
      (Integrable (a2RepD0 f) ∧ MemLp (a2RepD0 f) 3 volume ∧
        ∀ j, Integrable (a2RepD j f) ∧ MemLp (a2RepD j f) 3 volume) ∧
      (∀ x, x ∉ closedBall (0 : R3) (3 / 4) → a2RepD0 f x = 0 ∧ ∀ j, a2RepD j f x = 0) ∧
      slobNorm t (a2RepD0 f) + ∑ j, slobNorm t (a2RepD j f) ≤
        C * eLpNorm f (ENNReal.ofReal r) volume := by
  have ht1 : t < 1 := by
    have : 1 < 3 / r := by rw [lt_div_iff₀ (by linarith)]; linarith
    linarith
  have htα : t < newtAlpha r := by rw [newtAlpha_eq hr]; exact htr
  choose CN hCN hN using fun j : Fin 3 =>
    slobNorm_newtConv_le j hr hr3 ht htα (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨M0, L0, hM0, hL0, hb0, hl0⟩ :=
    bdd_lip_of_far (contDiff_a2Chi.of_le (by norm_num)) (fun x hx => a2Chi_far hx)
  obtain ⟨Cχ, hCχ, hmχ⟩ := slobNorm_mul_le ht ht1 hM0 hL0
  choose Mj Lj hMj hLj hbj hlj using fun j =>
    bdd_lip_of_far (contDiff_pd_a2Chi j) (fun x hx => pd_a2Chi_far j hx)
  choose Cd hCd hmd using fun j => slobNorm_mul_le ht ht1 (hMj j) (hLj j)
  set c9 : ℝ≥0∞ := 1 + 9 ^ (1 / 3 : ℝ)
  have hc9 : c9 ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨by simp, ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp)⟩
  refine ⟨c9 * ∑ j, Cd j * CN j + ∑ j, Cχ * CN j, ?_, fun f hfm hfr hf0 => ?_⟩
  · refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hc9 ?_, ?_⟩
    · exact ENNReal.sum_ne_top.2 fun j _ => ENNReal.mul_ne_top (hCd j) (hCN j)
    · exact ENNReal.sum_ne_top.2 fun j _ => ENNReal.mul_ne_top hCχ (hCN j)
  set F := eLpNorm f (ENNReal.ofReal r) volume
  have hF : F ≠ ⊤ := hfr.eLpNorm_ne_top
  have hNm : ∀ j, Measurable (newtConv j f) := fun j =>
    (stronglyMeasurable_newtConv j hfm).measurable
  have hpdc : ∀ j, Continuous (pd j a2Chi) := fun j => (contDiff_pd_a2Chi j).continuous
  have hEm : ∀ j, Measurable fun x => pd j a2Chi x * newtConv j f x := fun j =>
    (hpdc j).measurable.mul (hNm j)
  have hDm : ∀ j, Measurable (a2RepD j f) := fun j =>
    contDiff_a2Chi.continuous.measurable.mul (hNm j)
  have hDs : ∀ j, slobNorm t (a2RepD j f) ≤ Cχ * CN j * F := fun j =>
    (hmχ hb0 hl0 (hNm j)).trans (by rw [mul_assoc]; exact mul_le_mul' le_rfl (hN j f hfm hf0))
  have hEs : ∀ j, slobNorm t (fun x => pd j a2Chi x * newtConv j f x) ≤ Cd j * CN j * F :=
    fun j => (hmd j (hbj j) (hlj j) (hNm j)).trans
      (by rw [mul_assoc]; exact mul_le_mul' le_rfl (hN j f hfm hf0))
  have hD0eq : a2RepD0 f = fun x => (-1 : ℂ) * ∑ j, pd j a2Chi x * newtConv j f x := by
    funext x; simp [a2RepD0]
  have hD0s : slobNorm t (a2RepD0 f) ≤ c9 * ∑ j, Cd j * CN j * F := by
    rw [hD0eq, slobNorm_const_mul]
    simp only [eNorm_neg, eNorm_one, one_mul]
    exact (slobNorm_sum3_le (g := fun j x => pd j a2Chi x * newtConv j f x) hEm t).trans
      (mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ => hEs j))
  have hD0m : Measurable (a2RepD0 f) := by
    rw [hD0eq]; exact measurable_const.mul (Finset.measurable_sum _ fun j _ => hEm j)
  have hfin : ∀ {a b : ℝ≥0∞}, a ≠ ⊤ → b ≠ ⊤ → ∀ {s : ℝ≥0∞}, s ≤ a * b * F → s ≠ ⊤ :=
    fun ha hb s hs => ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ha hb) hF) hs
  have hD3 : ∀ j, MemLp (a2RepD j f) 3 volume := fun j =>
    memLp_three_of_slob (hfin hCχ (hCN j) (hDs j))
  have hD03 : MemLp (a2RepD0 f) 3 volume := by
    refine memLp_three_of_slob (ne_top_of_le_ne_top ?_ hD0s)
    exact ENNReal.mul_ne_top hc9 (ENNReal.sum_ne_top.2 fun j _ =>
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (hCd j) (hCN j)) hF)
  have hE3 : ∀ j, MemLp (fun x => pd j a2Chi x * newtConv j f x) 3 volume := fun j =>
    memLp_three_of_slob (hfin (hCd j) (hCN j) (hEs j))
  have hvD : ∀ j x, 3 / 4 < ‖x‖ → a2RepD j f x = 0 := fun j x hx => by
    simp [a2RepD, a2Chi_far hx]
  have hvE : ∀ j x, 3 / 4 < ‖x‖ → pd j a2Chi x * newtConv j f x = 0 := fun j x hx => by
    simp [pd_a2Chi_far j hx]
  have hvD0 : ∀ x, 3 / 4 < ‖x‖ → a2RepD0 f x = 0 := fun x hx => by
    simp [a2RepD0, pd_a2Chi_far _ hx]
  have hint : ∀ {h : R3 → ℂ}, MemLp h 3 volume → (∀ x, 3 / 4 < ‖x‖ → h x = 0) → Integrable h :=
    fun h3 h0 => memLp_one_iff_integrable.1 (memLp_of_vanish h3 (by norm_num) h0)
  have hDi : ∀ j, Integrable (a2RepD j f) := fun j => hint (hD3 j) (hvD j)
  have hEi : ∀ j, Integrable (fun x => pd j a2Chi x * newtConv j f x) := fun j =>
    hint (hE3 j) (hvE j)
  refine ⟨fun φ hφ ⟨B, hB⟩ ⟨B', hB'⟩ => ?_, ⟨hint hD03 hvD0, hD03, fun j => ⟨hDi j, hD3 j⟩⟩,
    fun x hx => ?_, ?_⟩
  · set ψ : R3 → ℂ := fun x => a2Chi x * φ x
    have hψ : ContDiff ℝ 1 ψ := (contDiff_a2Chi.of_le (by norm_num)).mul hφ
    have hψR : ∀ x, 3 / 4 < ‖x‖ → ψ x = 0 := fun x hx => by simp [ψ, a2Chi_far hx]
    have hfi : Integrable f := memLp_one_iff_integrable.1 (memLp_of_vanish hfr
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
      (fun x hx => hf0 x (by simpa using hx)))
    have key := integral_mul_eq_neg_sum_newtConv hfm hfi hψ (by norm_num : (0 : ℝ) < 3 / 4) hψR
    have e1 : ∫ x, f x * φ x = ∫ x, f x * ψ x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : ‖x‖ ≤ 1 / 2
      · simp only [ψ, a2Chi_one (by linarith : ‖x‖ ≤ 5 / 8), one_mul]
      · simp [hf0 x (by simpa using hx)]
    have hpdφ : ∀ j, Continuous (pd j φ) := fun j =>
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have e2 : ∀ j, ∫ x, newtConv j f x * pd j ψ x =
        (∫ x, (pd j a2Chi x * newtConv j f x) * φ x) + ∫ x, a2RepD j f x * pd j φ x := by
      intro j
      rw [← integral_add ((hEi j).mul_bdd hφ.continuous.aestronglyMeasurable
          (Eventually.of_forall hB))
        ((hDi j).mul_bdd (hpdφ j).aestronglyMeasurable (Eventually.of_forall (hB' j)))]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [ψ, pd_chi_mul hφ j x, a2RepD]
      ring
    have e3 : ∫ x, a2RepD0 f x * φ x = -∑ j, ∫ x, (pd j a2Chi x * newtConv j f x) * φ x := by
      rw [← integral_finsetSum _ fun j _ => (hEi j).mul_bdd hφ.continuous.aestronglyMeasurable
        (Eventually.of_forall hB), ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [a2RepD0, Finset.sum_mul, neg_mul]
    rw [e1, key]
    simp_rw [e2]
    rw [Finset.sum_add_distrib, e3]
    ring
  · have hx' : 3 / 4 < ‖x‖ := by simpa using hx
    exact ⟨hvD0 x hx', fun j => hvD j x hx'⟩
  · calc slobNorm t (a2RepD0 f) + ∑ j, slobNorm t (a2RepD j f)
        ≤ c9 * ∑ j, Cd j * CN j * F + ∑ j, Cχ * CN j * F :=
          add_le_add hD0s (Finset.sum_le_sum fun j _ => hDs j)
      _ = (c9 * ∑ j, Cd j * CN j + ∑ j, Cχ * CN j) * F := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]; ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticA2Rep3D
