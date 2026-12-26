/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA2Rep3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticA2Div3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticA2Mult3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeSlob3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcHighData3D

/-!
# The A² representation at any support radius `R < 1` (`a2RepR`)

`a2Rep` of `UnboundedMagneticA2Rep3D` with `f` vanishing off `closedBall 0 R`, `0 < R < 1`, and the
cutoff `χ_R = 1` on `closedBall 0 ((R+1)/2)`, `χ_R = 0` off `ball 0 ((R+3)/4)`; the data vanish off
`closedBall 0 ((R+3)/4)`. The original (`R = 1/2`, cutoff `5/8, 3/4`) is unchanged. Used by the q step
(`R = 4/5`, gauged pair from `habGauge_spec`).
-/


set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepR3D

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
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Rep3D (bdd_lip_of_far newtAlpha_eq memLp_three_of_slob)

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The bump behind the cutoff `χ`: `1` on `closedBall 0 (5/8)`, support `ball 0 (3/4)`. -/
def a2BumpR {R : ℝ} (hR0 : 0 < R) (hR : R < 1) : ContDiffBump (0 : R3) :=
  ⟨(R + 1) / 2, (R + 3) / 4, by linarith, by linarith⟩

/-- The cutoff `χ`. -/
def a2ChiR {R : ℝ} (hR0 : 0 < R) (hR : R < 1) (x : R3) : ℂ := ((a2BumpR hR0 hR x : ℝ) : ℂ)

/-- `g₀`-datum of the representation: `−Σⱼ ∂ⱼχ (∇Φ*f)ⱼ`. -/
def a2RepD0R {R : ℝ} (hR0 : 0 < R) (hR : R < 1) (f : R3 → ℂ) (x : R3) : ℂ := -∑ j, pd j (a2ChiR hR0 hR) x * newtConv j f x

/-- `gⱼ`-datum of the representation: `χ (∇Φ*f)ⱼ`. -/
def a2RepDR {R : ℝ} (hR0 : 0 < R) (hR : R < 1) (j : Fin 3) (f : R3 → ℂ) (x : R3) : ℂ := (a2ChiR hR0 hR) x * newtConv j f x

theorem contDiff_a2ChiR {R : ℝ} (hR0 : 0 < R) (hR : R < 1) : ContDiff ℝ 2 (a2ChiR hR0 hR) :=
  Complex.ofRealCLM.contDiff.comp (a2BumpR hR0 hR).contDiff

theorem a2ChiR_one {R : ℝ} (hR0 : 0 < R) (hR : R < 1) {x : R3} (hx : ‖x‖ ≤ (R + 1) / 2) : (a2ChiR hR0 hR) x = 1 := by
  unfold a2ChiR
  rw [(a2BumpR hR0 hR).one_of_mem_closedBall (by simpa [a2BumpR] using hx)]
  simp

theorem a2ChiR_far {R : ℝ} (hR0 : 0 < R) (hR : R < 1) {x : R3} (hx : (R + 3) / 4 < ‖x‖) : (a2ChiR hR0 hR) x = 0 := by
  unfold a2ChiR
  rw [(a2BumpR hR0 hR).zero_of_le_dist (by simpa [a2BumpR] using hx.le)]
  simp

theorem norm_a2ChiR_le {R : ℝ} (hR0 : 0 < R) (hR : R < 1) (x : R3) : ‖(a2ChiR hR0 hR) x‖ ≤ 1 := by
  unfold a2ChiR
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((a2BumpR hR0 hR).nonneg)]
  exact (a2BumpR hR0 hR).le_one

theorem contDiff_pd_a2ChiR {R : ℝ} (hR0 : 0 < R) (hR : R < 1) (j : Fin 3) : ContDiff ℝ 1 (pd j (a2ChiR hR0 hR)) :=
  ((contDiff_a2ChiR hR0 hR).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem pd_a2ChiR_far {R : ℝ} (hR0 : 0 < R) (hR : R < 1) (j : Fin 3) {x : R3} (hx : (R + 3) / 4 < ‖x‖) : pd j (a2ChiR hR0 hR) x = 0 := by
  unfold pd
  rw [fderiv_eq_zero_of_far (fun y hy => a2ChiR_far hR0 hR hy) hx]
  rfl

theorem pd_chiR_mul {R : ℝ} (hR0 : 0 < R) (hR : R < 1) {φ : R3 → ℂ} (hφ : ContDiff ℝ 1 φ) (j : Fin 3) (x : R3) :
    pd j (fun y => (a2ChiR hR0 hR) y * φ y) x = pd j (a2ChiR hR0 hR) x * φ x + (a2ChiR hR0 hR) x * pd j φ x := by
  unfold pd
  rw [fderiv_fun_mul (((contDiff_a2ChiR hR0 hR).differentiable (by norm_num)).differentiableAt)
    ((hφ.differentiable one_ne_zero).differentiableAt)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- **The A² representation.** See the module docstring. -/
theorem a2RepR {R : ℝ} (hR0 : 0 < R) (hR : R < 1) {r t : ℝ} (hr : 3 / 2 < r) (hr3 : r < 3) (ht : 0 < t) (htr : t < 2 - 3 / r) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : R3 → ℂ, Measurable f → MemLp f (ENNReal.ofReal r) volume →
      (∀ x, x ∉ closedBall (0 : R3) (R) → f x = 0) →
      (∀ φ : R3 → ℂ, ContDiff ℝ 1 φ → (∃ B, ∀ x, ‖φ x‖ ≤ B) → (∃ B, ∀ j x, ‖pd j φ x‖ ≤ B) →
          ∫ x, f x * φ x = (∫ x, a2RepD0R hR0 hR f x * φ x) - ∑ j, ∫ x, a2RepDR hR0 hR j f x * pd j φ x) ∧
      (Integrable (a2RepD0R hR0 hR f) ∧ MemLp (a2RepD0R hR0 hR f) 3 volume ∧
        ∀ j, Integrable (a2RepDR hR0 hR j f) ∧ MemLp (a2RepDR hR0 hR j f) 3 volume) ∧
      (∀ x, x ∉ closedBall (0 : R3) ((R + 3) / 4) → a2RepD0R hR0 hR f x = 0 ∧ ∀ j, a2RepDR hR0 hR j f x = 0) ∧
      slobNorm t (a2RepD0R hR0 hR f) + ∑ j, slobNorm t (a2RepDR hR0 hR j f) ≤
        C * eLpNorm f (ENNReal.ofReal r) volume := by
  have ht1 : t < 1 := by
    have : 1 < 3 / r := by rw [lt_div_iff₀ (by linarith)]; linarith
    linarith
  have htα : t < newtAlpha r := by rw [newtAlpha_eq hr]; exact htr
  choose CN hCN hN using fun j : Fin 3 =>
    slobNorm_newtConv_le j hr hr3 ht htα hR0
  obtain ⟨M0, L0, hM0, hL0, hb0, hl0⟩ :=
    bdd_lip_of_far ((contDiff_a2ChiR hR0 hR).of_le (by norm_num)) (fun x hx => a2ChiR_far hR0 hR hx)
  obtain ⟨Cχ, hCχ, hmχ⟩ := slobNorm_mul_le ht ht1 hM0 hL0
  choose Mj Lj hMj hLj hbj hlj using fun j =>
    bdd_lip_of_far (contDiff_pd_a2ChiR hR0 hR j) (fun x hx => pd_a2ChiR_far hR0 hR j hx)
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
  have hpdc : ∀ j, Continuous (pd j (a2ChiR hR0 hR)) := fun j => (contDiff_pd_a2ChiR hR0 hR j).continuous
  have hEm : ∀ j, Measurable fun x => pd j (a2ChiR hR0 hR) x * newtConv j f x := fun j =>
    (hpdc j).measurable.mul (hNm j)
  have hDm : ∀ j, Measurable (a2RepDR hR0 hR j f) := fun j =>
    (contDiff_a2ChiR hR0 hR).continuous.measurable.mul (hNm j)
  have hDs : ∀ j, slobNorm t (a2RepDR hR0 hR j f) ≤ Cχ * CN j * F := fun j =>
    (hmχ hb0 hl0 (hNm j)).trans (by rw [mul_assoc]; exact mul_le_mul' le_rfl (hN j f hfm hf0))
  have hEs : ∀ j, slobNorm t (fun x => pd j (a2ChiR hR0 hR) x * newtConv j f x) ≤ Cd j * CN j * F :=
    fun j => (hmd j (hbj j) (hlj j) (hNm j)).trans
      (by rw [mul_assoc]; exact mul_le_mul' le_rfl (hN j f hfm hf0))
  have hD0eq : a2RepD0R hR0 hR f = fun x => (-1 : ℂ) * ∑ j, pd j (a2ChiR hR0 hR) x * newtConv j f x := by
    funext x; simp [a2RepD0R]
  have hD0s : slobNorm t (a2RepD0R hR0 hR f) ≤ c9 * ∑ j, Cd j * CN j * F := by
    rw [hD0eq, slobNorm_const_mul]
    simp only [eNorm_neg, eNorm_one, one_mul]
    exact (slobNorm_sum3_le (g := fun j x => pd j (a2ChiR hR0 hR) x * newtConv j f x) hEm t).trans
      (mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ => hEs j))
  have hD0m : Measurable (a2RepD0R hR0 hR f) := by
    rw [hD0eq]; exact measurable_const.mul (Finset.measurable_sum _ fun j _ => hEm j)
  have hfin : ∀ {a b : ℝ≥0∞}, a ≠ ⊤ → b ≠ ⊤ → ∀ {s : ℝ≥0∞}, s ≤ a * b * F → s ≠ ⊤ :=
    fun ha hb s hs => ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ha hb) hF) hs
  have hD3 : ∀ j, MemLp (a2RepDR hR0 hR j f) 3 volume := fun j =>
    memLp_three_of_slob (hfin hCχ (hCN j) (hDs j))
  have hD03 : MemLp (a2RepD0R hR0 hR f) 3 volume := by
    refine memLp_three_of_slob (ne_top_of_le_ne_top ?_ hD0s)
    exact ENNReal.mul_ne_top hc9 (ENNReal.sum_ne_top.2 fun j _ =>
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (hCd j) (hCN j)) hF)
  have hE3 : ∀ j, MemLp (fun x => pd j (a2ChiR hR0 hR) x * newtConv j f x) 3 volume := fun j =>
    memLp_three_of_slob (hfin (hCd j) (hCN j) (hEs j))
  have hvD : ∀ j x, (R + 3) / 4 < ‖x‖ → a2RepDR hR0 hR j f x = 0 := fun j x hx => by
    simp [a2RepDR, a2ChiR_far hR0 hR hx]
  have hvE : ∀ j x, (R + 3) / 4 < ‖x‖ → pd j (a2ChiR hR0 hR) x * newtConv j f x = 0 := fun j x hx => by
    simp [pd_a2ChiR_far hR0 hR j hx]
  have hvD0 : ∀ x, (R + 3) / 4 < ‖x‖ → a2RepD0R hR0 hR f x = 0 := fun x hx => by
    simp [a2RepD0R, pd_a2ChiR_far hR0 hR _ hx]
  have hint : ∀ {h : R3 → ℂ}, MemLp h 3 volume → (∀ x, (R + 3) / 4 < ‖x‖ → h x = 0) → Integrable h :=
    fun h3 h0 => memLp_one_iff_integrable.1 (memLp_of_vanish h3 (by norm_num) h0)
  have hDi : ∀ j, Integrable (a2RepDR hR0 hR j f) := fun j => hint (hD3 j) (hvD j)
  have hEi : ∀ j, Integrable (fun x => pd j (a2ChiR hR0 hR) x * newtConv j f x) := fun j =>
    hint (hE3 j) (hvE j)
  refine ⟨fun φ hφ ⟨B, hB⟩ ⟨B', hB'⟩ => ?_, ⟨hint hD03 hvD0, hD03, fun j => ⟨hDi j, hD3 j⟩⟩,
    fun x hx => ?_, ?_⟩
  · set ψ : R3 → ℂ := fun x => (a2ChiR hR0 hR) x * φ x
    have hψ : ContDiff ℝ 1 ψ := ((contDiff_a2ChiR hR0 hR).of_le (by norm_num)).mul hφ
    have hψR : ∀ x, (R + 3) / 4 < ‖x‖ → ψ x = 0 := fun x hx => by simp [ψ, a2ChiR_far hR0 hR hx]
    have hfi : Integrable f := memLp_one_iff_integrable.1 (memLp_of_vanish hfr
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
      (fun x hx => hf0 x (by simpa using hx)))
    have key := integral_mul_eq_neg_sum_newtConv hfm hfi hψ (by linarith : (0 : ℝ) < (R + 3) / 4) hψR
    have e1 : ∫ x, f x * φ x = ∫ x, f x * ψ x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : ‖x‖ ≤ R
      · simp only [ψ, a2ChiR_one hR0 hR (by linarith : ‖x‖ ≤ (R + 1) / 2), one_mul]
      · simp [hf0 x (by simpa using hx)]
    have hpdφ : ∀ j, Continuous (pd j φ) := fun j =>
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have e2 : ∀ j, ∫ x, newtConv j f x * pd j ψ x =
        (∫ x, (pd j (a2ChiR hR0 hR) x * newtConv j f x) * φ x) + ∫ x, a2RepDR hR0 hR j f x * pd j φ x := by
      intro j
      rw [← integral_add ((hEi j).mul_bdd hφ.continuous.aestronglyMeasurable
          (Eventually.of_forall hB))
        ((hDi j).mul_bdd (hpdφ j).aestronglyMeasurable (Eventually.of_forall (hB' j)))]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [ψ, pd_chiR_mul hR0 hR hφ j x, a2RepDR]
      ring
    have e3 : ∫ x, a2RepD0R hR0 hR f x * φ x = -∑ j, ∫ x, (pd j (a2ChiR hR0 hR) x * newtConv j f x) * φ x := by
      rw [← integral_finsetSum _ fun j _ => (hEi j).mul_bdd hφ.continuous.aestronglyMeasurable
        (Eventually.of_forall hB), ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [a2RepD0R, Finset.sum_mul, neg_mul]
    rw [e1, key]
    simp_rw [e2]
    rw [Finset.sum_add_distrib, e3]
    ring
  · have hx' : (R + 3) / 4 < ‖x‖ := by simpa using hx
    exact ⟨hvD0 x hx', fun j => hvD j x hx'⟩
  · calc slobNorm t (a2RepD0R hR0 hR f) + ∑ j, slobNorm t (a2RepDR hR0 hR j f)
        ≤ c9 * ∑ j, Cd j * CN j * F + ∑ j, Cχ * CN j * F :=
          add_le_add hD0s (Finset.sum_le_sum fun j _ => hDs j)
      _ = (c9 * ∑ j, Cd j * CN j + ∑ j, Cχ * CN j) * F := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]; ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepR3D
