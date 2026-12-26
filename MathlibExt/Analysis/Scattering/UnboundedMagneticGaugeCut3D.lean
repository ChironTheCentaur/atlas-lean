/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeSlob3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeShell3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeL2_3D

/-!
# MS8a-G3b: the cut-off gauge `ψ = χ̃ ψ_S`

`habChi` is a smooth bump, `= 1` on `closedBall 0 (3/5)`, `= 0` off `ball 0 (4/5)`, and
`habPsi S H := χ̃ · ψ_S`. For `H` vanishing off `closedBall 0 (1/2)` and `0 < σ < 1`:

* `habPsi_eq_zero`: `ψ = 0` off `ball 0 (4/5)`; `contDiff_habPsi`: `ψ` is smooth;
* `exists_slobNorm_pd_habPsi_le`: `slobNorm σ (∂_j ψ) ≤ C Σ_l slobNorm σ H_l`, `C` independent
  of `S` (the product rule, `slobD_mul_le` and G3a);
* `lintegral_sub_pd_habPsi_le`: `∫ Σ_j |H_j − ∂_j ψ|² ≤ C₂ ∫ Σ_j |H_j − ∂_j ψ_S|²`, from
  `H − ∇ψ = χ̃ (H − ∇ψ_S) − ψ_S ∇χ̃` and the shell bound G2 (on `|x| > 1/2`, `∇ψ_S = −(H − ∇ψ_S)`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MeasureTheory Set Filter Real Topology
open scoped ENNReal LineDeriv SchwartzMap FourierTransform ContDiff
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D

/-! ## 1. Multiplying by a smooth compactly supported function -/

theorem exists_bound_lipschitz {χ : R3 → ℂ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ (∀ a, ‖χ a‖ ≤ M) ∧ ∀ a b, ‖χ a - χ b‖ ≤ L * ‖a - b‖ := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hχ.continuous
  obtain ⟨L, hL⟩ := hχ.lipschitzWith_of_hasCompactSupport hc (by simp)
  refine ⟨max M 0, L, le_max_right _ _, L.2, fun a => (hM a).trans (le_max_left _ _),
    fun a b => ?_⟩
  have := hL.dist_le_mul a b
  rwa [dist_eq_norm, dist_eq_norm] at this

theorem exists_slobNorm_mul_le {χ : R3 → ℂ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ f : R3 → ℂ, Measurable f →
      slobNorm σ (fun a => χ a * f a) ≤ c * slobNorm σ f := by
  obtain ⟨M, L, hM0, hL0, hM, hL⟩ := exists_bound_lipschitz hχ hc
  set Kc := ∫⁻ h, cutKer M L σ h
  have hKc : Kc ≠ ⊤ := lintegral_cutKer_ne_top hσ0 hσ1
  refine ⟨ENNReal.ofReal M + (4 * (ENNReal.ofReal (M ^ 3) + Kc)) ^ (1 / 3 : ℝ),
    ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hKc⟩))⟩, ?_⟩
  intro f hf
  have hN := slobNorm_eq σ f
  have hL3 : eLpNorm f 3 volume ≤ slobNorm σ f := by rw [hN]; exact le_self_add
  have hD3 : slobD σ f ≤ slobNorm σ f ^ 3 := by
    have := slobD_le_slobNorm σ f
    rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast] at this
  have hI3 : ∫⁻ a, ‖f a‖ₑ ^ (3 : ℝ) ≤ slobNorm σ f ^ 3 := by
    rw [lintegral_rpow_three_eq hf.aestronglyMeasurable]; gcongr
  rw [slobNorm_eq, add_mul]
  gcongr ?_ + ?_
  · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (hχ.continuous.measurable.mul hf).aestronglyMeasurable
      (Eventually.of_forall fun a => ?_) 3).trans (by gcongr)
    show ‖χ a * f a‖ ≤ M * ‖f a‖
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM a) (norm_nonneg _)
  · have h1 := slobD_mul_le hχ.continuous.measurable hf hσ0 hM0 hL0 hM hL
    calc slobD σ (fun a => χ a * f a) ^ (1 / 3 : ℝ)
        ≤ (slobNorm σ f ^ 3 * (4 * (ENNReal.ofReal (M ^ 3) + Kc))) ^ (1 / 3 : ℝ) := by
          refine ENNReal.rpow_le_rpow (h1.trans ?_) (by norm_num)
          calc 4 * (ENNReal.ofReal (M ^ 3) * slobD σ f + Kc * ∫⁻ a, ‖f a‖ₑ ^ (3 : ℝ))
              ≤ 4 * (ENNReal.ofReal (M ^ 3) * slobNorm σ f ^ 3 + Kc * slobNorm σ f ^ 3) := by
                gcongr
            _ = _ := by ring
      _ = _ := by rw [cube_mul_rpow_third, mul_comm]

/-- Two summands, from the three-summand bound. -/
theorem slobNorm_add_le {f g : R3 → ℂ} (hf : Measurable f) (hg : Measurable g) (σ : ℝ) :
    slobNorm σ (fun a => f a + g a) ≤ (1 + 9 ^ (1 / 3 : ℝ)) * (slobNorm σ f + slobNorm σ g) := by
  have h := slobNorm_sum3_le (g := ![f, g, fun _ => 0])
    (fun l => by fin_cases l <;> simp [hf, hg, measurable_const]) σ
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h
  have hz : slobNorm σ (fun _ : R3 => (0 : ℂ)) = 0 := by
    simp [slobNorm_eq, slobD]
  rw [hz, add_zero] at h
  simpa only [add_zero] using h

/-! ## 2. The cut-off -/

/-- The bump: `1` on `closedBall 0 (3/5)`, `0` off `ball 0 (4/5)`. -/
def habChi : ContDiffBump (0 : R3) := ⟨3 / 5, 4 / 5, by norm_num, by norm_num⟩

/-- The complex-valued cut-off `χ̃`. -/
def habChiC (x : R3) : ℂ := ((habChi x : ℝ) : ℂ)

theorem contDiff_habChiC : ContDiff ℝ ∞ habChiC :=
  Complex.ofRealCLM.contDiff.comp habChi.contDiff

theorem hasCompactSupport_habChiC : HasCompactSupport habChiC :=
  habChi.hasCompactSupport.comp_left Complex.ofReal_zero

theorem habChiC_eq_one {x : R3} (hx : ‖x‖ ≤ 3 / 5) : habChiC x = 1 := by
  rw [habChiC, habChi.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, dist_zero_right])]
  simp

theorem habChiC_eq_zero {x : R3} (hx : 4 / 5 ≤ ‖x‖) : habChiC x = 0 := by
  rw [habChiC, habChi.zero_of_le_dist (by rwa [dist_zero_right])]
  simp

theorem contDiff_pd_habChiC (j : Fin 3) : ContDiff ℝ ∞ (pd j habChiC) :=
  (contDiff_habChiC.fderiv_right le_rfl).clm_apply contDiff_const

theorem hasCompactSupport_pd_habChiC (j : Fin 3) : HasCompactSupport (pd j habChiC) :=
  hasCompactSupport_habChiC.fderiv_apply (𝕜 := ℝ) _

theorem pd_habChiC_eq_zero_of_lt {x : R3} (hx : ‖x‖ < 3 / 5) (j : Fin 3) :
    pd j habChiC x = 0 := by
  have h : habChiC =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    exact habChiC_eq_one (le_of_lt hy)
  rw [pd, h.fderiv_eq]; simp

theorem pd_habChiC_eq_zero_of_gt {x : R3} (hx : 4 / 5 < ‖x‖) (j : Fin 3) :
    pd j habChiC x = 0 := by
  have h : habChiC =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact habChiC_eq_zero (le_of_lt hy)
  rw [pd, h.fderiv_eq]; simp

/-! ## 3. The cut-off gauge -/

/-- The gauge `ψ = χ̃ ψ_S`. -/
def habPsi (S : Finset ℤ) (H : Fin 3 → R3 → ℂ) (x : R3) : ℂ := habChiC x * habPsiC S H x

theorem contDiff_habPsi (S : Finset ℤ) {H : Fin 3 → R3 → ℂ} (hH : ∀ l, Integrable (H l)) :
    ContDiff ℝ ∞ (habPsi S H) :=
  contDiff_habChiC.mul (contDiff_habPsiC S hH)

theorem habPsi_eq_zero (S : Finset ℤ) (H : Fin 3 → R3 → ℂ) {x : R3} (hx : 4 / 5 ≤ ‖x‖) :
    habPsi S H x = 0 := by
  rw [habPsi, habChiC_eq_zero hx, zero_mul]

theorem pd_habPsi (S : Finset ℤ) {H : Fin 3 → R3 → ℂ} (hH : ∀ l, Integrable (H l)) (j : Fin 3)
    (x : R3) : pd j (habPsi S H) x =
      habChiC x * pd j (habPsiC S H) x + pd j habChiC x * habPsiC S H x := by
  have h1 := (contDiff_habChiC.differentiable (by simp)) x
  have h2 := ((contDiff_habPsiC S hH).differentiable (by simp)) x
  unfold pd habPsi
  rw [fderiv_fun_mul h1 h2]
  simp [smul_eq_mul]
  ring

/-- **G3b (ii)**: `slobNorm σ (∂_j ψ) ≤ C Σ_l slobNorm σ H_l`, uniformly in `S`. -/
theorem exists_slobNorm_pd_habPsi_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (S : Finset ℤ) (H : Fin 3 → R3 → ℂ), (∀ l, Integrable (H l)) →
      (∀ l, Measurable (H l)) → (∀ l x, R < ‖x‖ → H l x = 0) →
        ∀ j, slobNorm σ (pd j (habPsi S H)) ≤ C * ∑ l, slobNorm σ (H l) := by
  obtain ⟨C1, hC1, h1⟩ := exists_slobNorm_pd_habPsiC_le hσ0 hσ1 R
  obtain ⟨C0, hC0, h0⟩ := exists_slobNorm_habPsiC_le hσ0 hσ1 R
  obtain ⟨c, hc, hcm⟩ := exists_slobNorm_mul_le contDiff_habChiC hasCompactSupport_habChiC hσ0 hσ1
  have hd : ∀ j : Fin 3, ∃ c' : ℝ≥0∞, c' ≠ ⊤ ∧ ∀ f : R3 → ℂ, Measurable f →
      slobNorm σ (fun a => pd j habChiC a * f a) ≤ c' * slobNorm σ f := fun j =>
    exists_slobNorm_mul_le (contDiff_pd_habChiC j) (hasCompactSupport_pd_habChiC j) hσ0 hσ1
  choose c' hc' hcm' using hd
  set D := ∑ j : Fin 3, c' j
  have hD : D ≠ ⊤ := ENNReal.sum_ne_top.2 fun j _ => hc' j
  refine ⟨(1 + 9 ^ (1 / 3 : ℝ)) * (c * C1 + D * C0), ENNReal.mul_ne_top
    (ENNReal.add_ne_top.2 ⟨by norm_num, ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by norm_num)⟩)
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hc hC1, ENNReal.mul_ne_top hD hC0⟩), ?_⟩
  intro S H hH hHm hs j
  have he : pd j (habPsi S H) = fun a =>
      habChiC a * pd j (habPsiC S H) a + pd j habChiC a * habPsiC S H a := by
    funext a; exact pd_habPsi S hH j a
  rw [he]
  have hm1 : Measurable fun a => habChiC a * pd j (habPsiC S H) a :=
    contDiff_habChiC.continuous.measurable.mul (continuous_pd_habPsiC S hH j).measurable
  have hm2 : Measurable fun a => pd j habChiC a * habPsiC S H a :=
    (contDiff_pd_habChiC j).continuous.measurable.mul (contDiff_habPsiC S hH).continuous.measurable
  refine (slobNorm_add_le hm1 hm2 σ).trans ?_
  rw [mul_assoc]
  gcongr
  calc slobNorm σ (fun a => habChiC a * pd j (habPsiC S H) a) +
        slobNorm σ (fun a => pd j habChiC a * habPsiC S H a)
      ≤ c * (C1 * ∑ l, slobNorm σ (H l)) + c' j * (C0 * ∑ l, slobNorm σ (H l)) := by
        gcongr
        · exact (hcm _ (continuous_pd_habPsiC S hH j).measurable).trans
            (by gcongr; exact h1 S H hH hHm hs j)
        · exact (hcm' j _ (contDiff_habPsiC S hH).continuous.measurable).trans
            (by gcongr; exact h0 S H hH hHm hs)
    _ ≤ c * (C1 * ∑ l, slobNorm σ (H l)) + D * (C0 * ∑ l, slobNorm σ (H l)) := by
        gcongr
        exact Finset.single_le_sum (f := c') (fun _ _ => zero_le) (Finset.mem_univ j)
    _ = (c * C1 + D * C0) * ∑ l, slobNorm σ (H l) := by ring

/-! ## 4. The `L²` assembly -/

theorem enorm_sq_eq (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem sub_pd_habPsi_eq (S : Finset ℤ) {H : Fin 3 → R3 → ℂ} (hH : ∀ l, Integrable (H l))
    (hs : ∀ l x, 1 / 2 < ‖x‖ → H l x = 0) (j : Fin 3) (x : R3) :
    H j x - pd j (habPsi S H) x = habChiC x * habGsub S H j x - pd j habChiC x * habPsiC S H x := by
  rw [pd_habPsi S hH, habGsub]
  have h1 : (1 - habChiC x) * H j x = 0 := by
    rcases le_or_gt ‖x‖ (1 / 2) with h | h
    · rw [habChiC_eq_one (by linarith), sub_self, zero_mul]
    · rw [hs j x h, mul_zero]
  have h2 : pd j (habPsiC S H) x = ∑ l, rzT (lpK j l) S (H l) x := pd_habPsiC S hH j x
  rw [h2]
  linear_combination h1

theorem pd_habPsiC_eq_neg (S : Finset ℤ) {H : Fin 3 → R3 → ℂ} (hH : ∀ l, Integrable (H l))
    (hs : ∀ l x, 1 / 2 < ‖x‖ → H l x = 0) (j : Fin 3) {x : R3} (hx : 1 / 2 < ‖x‖) :
    pd j (habPsiC S H) x = -habGsub S H j x := by
  rw [habGsub, hs j x hx, pd_habPsiC S hH j x]; ring

/-- **G3b (iii)**: `‖H − ∇ψ‖₂² ≤ C ‖H − ∇ψ_S‖₂²`, uniformly in `S`. -/
theorem exists_lintegral_sub_pd_habPsi_le :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (S : Finset ℤ) (H : Fin 3 → R3 → ℂ), (∀ l, Integrable (H l)) →
      (∀ l, Measurable (H l)) → (∀ l x, 1 / 2 < ‖x‖ → H l x = 0) →
        ∫⁻ x, ∑ j, ‖H j x - pd j (habPsi S H) x‖ₑ ^ 2 ≤
          C * ∫⁻ x, ∑ j, ‖habGsub S H j x‖ₑ ^ 2 := by
  obtain ⟨M0, -, hM00, -, hM0, -⟩ := exists_bound_lipschitz contDiff_habChiC hasCompactSupport_habChiC
  have hb : ∀ j : Fin 3, ∃ M : ℝ, 0 ≤ M ∧ ∀ a, ‖pd j habChiC a‖ ≤ M := fun j => by
    obtain ⟨M, -, hM0, -, hM, -⟩ :=
      exists_bound_lipschitz (contDiff_pd_habChiC j) (hasCompactSupport_pd_habChiC j)
    exact ⟨M, hM0, hM⟩
  choose M hMnn hM using hb
  set A : ℝ≥0∞ := 2 * ENNReal.ofReal (M0 ^ 2)
  set B : ℝ≥0∞ := 2 * ∑ j, ENNReal.ofReal (M j ^ 2)
  refine ⟨A + B * ENNReal.ofReal (3 / 8), by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.sum_ne_top.2 fun _ _ =>
        ENNReal.ofReal_ne_top)) ENNReal.ofReal_ne_top⟩, ?_⟩
  intro S H hH hHm hs
  set sh : Set R3 := {x : R3 | 1 / 2 < ‖x‖ ∧ ‖x‖ < 1}
  have hsh : MeasurableSet sh := (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)
  have hGm : Measurable fun x => ∑ j, ‖habGsub S H j x‖ₑ ^ 2 :=
    Finset.measurable_fun_sum _ fun j _ => (((hHm j).sub (Finset.measurable_fun_sum _
      fun l _ => measurable_rzT _ S (hH l))).eNorm.pow_const 2)
  · -- pointwise bound
    have hpt : ∀ x, ∑ j, ‖H j x - pd j (habPsi S H) x‖ₑ ^ 2 ≤
        A * ∑ j, ‖habGsub S H j x‖ₑ ^ 2 + B * sh.indicator (fun x => ‖habPsiC S H x‖ₑ ^ 2) x := by
      intro x
      have hj : ∀ j, ‖H j x - pd j (habPsi S H) x‖ₑ ^ 2 ≤
          2 * ENNReal.ofReal (M0 ^ 2) * ‖habGsub S H j x‖ₑ ^ 2 +
            2 * ENNReal.ofReal (M j ^ 2) * sh.indicator (fun x => ‖habPsiC S H x‖ₑ ^ 2) x := by
        intro j
        rw [sub_pd_habPsi_eq S hH hs j x]
        have hz : pd j habChiC x * habPsiC S H x = sh.indicator (fun x =>
            pd j habChiC x * habPsiC S H x) x := by
          by_cases h : x ∈ sh
          · rw [indicator_of_mem h]
          · rw [indicator_of_notMem h]
            simp only [sh, Set.mem_ofPred_eq, not_and_or, not_lt] at h
            rcases h with h | h
            · rw [pd_habChiC_eq_zero_of_lt (by linarith), zero_mul]
            · rw [pd_habChiC_eq_zero_of_gt (by linarith), zero_mul]
        by_cases h : x ∈ sh
        · rw [indicator_of_mem h]
          simp only [enorm_sq_eq]
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
              (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 := hM0 x
          have e2 := hM j x
          have hn1 : ‖habChiC x * habGsub S H j x‖ ≤ M0 * ‖habGsub S H j x‖ := by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right e1 (norm_nonneg _)
          have hn2 : ‖pd j habChiC x * habPsiC S H x‖ ≤ M j * ‖habPsiC S H x‖ := by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right e2 (norm_nonneg _)
          have htri := norm_sub_le (habChiC x * habGsub S H j x) (pd j habChiC x * habPsiC S H x)
          nlinarith [norm_nonneg (habChiC x * habGsub S H j x),
            norm_nonneg (pd j habChiC x * habPsiC S H x),
            norm_nonneg (habChiC x * habGsub S H j x - pd j habChiC x * habPsiC S H x),
            mul_nonneg hM00 (norm_nonneg (habGsub S H j x)),
            mul_nonneg (hMnn j) (norm_nonneg (habPsiC S H x)),
            sq_nonneg (‖habChiC x * habGsub S H j x‖ - ‖pd j habChiC x * habPsiC S H x‖)]
        · rw [hz, indicator_of_notMem h, sub_zero, indicator_of_notMem h, mul_zero, add_zero,
            enorm_sq_eq, enorm_sq_eq, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 := hM0 x
          rw [norm_mul, mul_pow]
          have : ‖habChiC x‖ ^ 2 ≤ M0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e1 2
          nlinarith [sq_nonneg ‖habGsub S H j x‖]
      calc ∑ j, ‖H j x - pd j (habPsi S H) x‖ₑ ^ 2
          ≤ ∑ j, (2 * ENNReal.ofReal (M0 ^ 2) * ‖habGsub S H j x‖ₑ ^ 2 +
            2 * ENNReal.ofReal (M j ^ 2) * sh.indicator (fun x => ‖habPsiC S H x‖ₑ ^ 2) x) :=
            Finset.sum_le_sum fun j _ => hj j
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    -- the shell term
    have hψm : Measurable fun x => ‖habPsiC S H x‖ₑ ^ 2 :=
      ((contDiff_habPsiC S hH).continuous.measurable.eNorm).pow_const 2
    have hshell := lintegral_shell_habPsiC_le S hH (a := 1 / 2) (b := 1 / 2) (c := 1)
      (by norm_num) le_rfl (by norm_num)
    have hshell' : ∫⁻ x, sh.indicator (fun x => ‖habPsiC S H x‖ₑ ^ 2) x ≤
        ENNReal.ofReal (3 / 8) * ∫⁻ x, ∑ j, ‖habGsub S H j x‖ₑ ^ 2 := by
      rw [lintegral_indicator hsh]
      refine hshell.trans ?_
      rw [show ((1 : ℝ) ^ 2 - (1 / 2) ^ 2) / 2 = 3 / 8 by norm_num]
      gcongr ENNReal.ofReal (3 / 8) * ?_
      have hA : MeasurableSet {x : R3 | 1 / 2 < ‖x‖} :=
        measurableSet_lt measurable_const measurable_norm
      refine (setLIntegral_congr_fun hA
        fun x (hx : 1 / 2 < ‖x‖) => ?_).trans_le (setLIntegral_le_lintegral _ _)
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pd_habPsiC_eq_neg S hH hs j hx, eNorm_neg]
    calc ∫⁻ x, ∑ j, ‖H j x - pd j (habPsi S H) x‖ₑ ^ 2
        ≤ ∫⁻ x, (A * ∑ j, ‖habGsub S H j x‖ₑ ^ 2 +
            B * sh.indicator (fun x => ‖habPsiC S H x‖ₑ ^ 2) x) := lintegral_mono hpt
      _ = A * (∫⁻ x, ∑ j, ‖habGsub S H j x‖ₑ ^ 2) +
            B * ∫⁻ x, sh.indicator (fun x => ‖habPsiC S H x‖ₑ ^ 2) x := by
          rw [lintegral_add_left (hGm.const_mul _), lintegral_const_mul _ hGm,
            lintegral_const_mul _ (hψm.indicator hsh)]
      _ ≤ A * (∫⁻ x, ∑ j, ‖habGsub S H j x‖ₑ ^ 2) +
            B * (ENNReal.ofReal (3 / 8) * ∫⁻ x, ∑ j, ‖habGsub S H j x‖ₑ ^ 2) := by gcongr
      _ = _ := by ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
