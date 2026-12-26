/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseHolder3D

/-!
# MS9 Q3b, phase half: `χ(e^{-iΦ} − 1)` in `W^{1,3/2}` (row q3 of `HANDOFF_ASSEMBLY.md`)

With `Im Φ ≤ K` (`0 ≤ K`, from A2's phase bounds), `|e^{-iΦ} − 1| ≤ e^K |Φ|` and
`|e^{-iΦ}| ≤ e^K`, so `w = χ(e^{-iΦ} − 1)` and `∂ⱼw = ∂ⱼχ (e^{-iΦ} − 1) − iχ e^{-iΦ} ∂ⱼΦ` satisfy,
for `|χ| ≤ M`, `|∂ⱼχ| ≤ M'`,
* `‖w‖_{3/2} ≤ M e^K ‖Φ‖_{3/2}` (`eLpNorm_phaseW_le`),
* `‖∂ⱼw‖_{3/2} ≤ M' e^K ‖Φ‖_{3/2} + M e^K ‖∂ⱼΦ‖_{3/2}` (`eLpNorm_phaseDW_le`),
for any measure. These are the `w`, `Dw` norms that `enorm_integral_qPart_le` (Q3b, Hölder half)
takes.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseExp3D

open MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAWiring3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPlane3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseHolder3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQRate3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAClassFacts3D

/-- **`|e^z − 1| ≤ e^K |z|` for `Re z ≤ K`, `0 ≤ K`** (mean value on the half-plane). -/
theorem norm_exp_sub_one_le_of_re_le {z : ℂ} {K : ℝ} (hK : 0 ≤ K) (hz : z.re ≤ K) :
    ‖Complex.exp z - 1‖ ≤ Real.exp K * ‖z‖ := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := Complex.exp) (C := Real.exp K)
    (s := {c : ℂ | c.re ≤ K}) (x := 0) (y := z)
    (fun x _ => Complex.differentiableAt_exp)
    (fun x hx => by
      rw [Complex.deriv_exp, Complex.norm_exp]
      exact Real.exp_le_exp.2 hx)
    (convex_halfSpace_re_le K) (by simpa using hK) hz
  simpa using h

theorem re_neg_I_mul (z : ℂ) : (-(Complex.I * z)).re = z.im := by simp

theorem norm_exp_neg_I_mul_sub_one_le {z : ℂ} {K : ℝ} (hK : 0 ≤ K) (hz : z.im ≤ K) :
    ‖Complex.exp (-(Complex.I * z)) - 1‖ ≤ Real.exp K * ‖z‖ := by
  have h := norm_exp_sub_one_le_of_re_le hK (by rw [re_neg_I_mul]; exact hz)
  rwa [norm_neg, norm_mul, Complex.norm_I, one_mul] at h

theorem norm_exp_neg_I_mul_le_of_im_le {z : ℂ} {K : ℝ} (hz : z.im ≤ K) :
    ‖Complex.exp (-(Complex.I * z))‖ ≤ Real.exp K := by
  rw [Complex.norm_exp, re_neg_I_mul]; exact Real.exp_le_exp.2 hz

/-- The modulated amplitude `w = χ (e^{-iΦ} − 1)`. -/
def phaseW (χ Φ : R3 → ℂ) (x : R3) : ℂ := χ x * (Complex.exp (-(Complex.I * Φ x)) - 1)

/-- Its derivative, `∂ⱼw = ∂ⱼχ (e^{-iΦ} − 1) + χ (−i ∂ⱼΦ) e^{-iΦ}`. -/
def phaseDW (χ Φ : R3 → ℂ) (Dχ DΦ : Fin 3 → R3 → ℂ) (j : Fin 3) (x : R3) : ℂ :=
  Dχ j x * (Complex.exp (-(Complex.I * Φ x)) - 1) +
    χ x * (-(Complex.I * DΦ j x) * Complex.exp (-(Complex.I * Φ x)))

theorem norm_phaseW_le {χ Φ : R3 → ℂ} {M K : ℝ} (hK : 0 ≤ K) (hχ : ∀ x, ‖χ x‖ ≤ M)
    (hΦ : ∀ x, (Φ x).im ≤ K) (x : R3) : ‖phaseW χ Φ x‖ ≤ M * Real.exp K * ‖Φ x‖ := by
  rw [phaseW, norm_mul, mul_assoc]
  exact mul_le_mul (hχ x) (norm_exp_neg_I_mul_sub_one_le hK (hΦ x)) (norm_nonneg _)
    ((norm_nonneg _).trans (hχ x))

theorem norm_phaseDW_le {χ Φ : R3 → ℂ} {Dχ DΦ : Fin 3 → R3 → ℂ} {M M' K : ℝ} (hK : 0 ≤ K)
    (hχ : ∀ x, ‖χ x‖ ≤ M) (hDχ : ∀ j x, ‖Dχ j x‖ ≤ M') (hΦ : ∀ x, (Φ x).im ≤ K) (j : Fin 3)
    (x : R3) :
    ‖phaseDW χ Φ Dχ DΦ j x‖ ≤ M' * Real.exp K * ‖Φ x‖ + M * Real.exp K * ‖DΦ j x‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hχ x)
  have hM' : 0 ≤ M' := (norm_nonneg _).trans (hDχ j x)
  rw [phaseDW]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, mul_assoc]
    exact mul_le_mul (hDχ j x) (norm_exp_neg_I_mul_sub_one_le hK (hΦ x)) (norm_nonneg _) hM'
  · rw [norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul]
    calc ‖χ x‖ * (‖DΦ j x‖ * ‖Complex.exp (-(Complex.I * Φ x))‖)
        ≤ M * (‖DΦ j x‖ * Real.exp K) :=
          mul_le_mul (hχ x) (mul_le_mul_of_nonneg_left (norm_exp_neg_I_mul_le_of_im_le (hΦ x))
            (norm_nonneg _)) (by positivity) hM
      _ = _ := by ring

theorem measurable_phaseW {χ Φ : R3 → ℂ} (hχ : Measurable χ) (hΦ : Measurable Φ) :
    Measurable (phaseW χ Φ) := by
  unfold phaseW; fun_prop

theorem measurable_phaseDW {χ Φ : R3 → ℂ} {Dχ DΦ : Fin 3 → R3 → ℂ} (hχ : Measurable χ)
    (hΦ : Measurable Φ) (hDχ : ∀ j, Measurable (Dχ j)) (hDΦ : ∀ j, Measurable (DΦ j))
    (j : Fin 3) : Measurable (phaseDW χ Φ Dχ DΦ j) := by
  have h1 := hDχ j; have h2 := hDΦ j
  unfold phaseDW; fun_prop

/-- **`‖w‖_{3/2} ≤ M e^K ‖Φ‖_{3/2}`** (any measure). -/
theorem eLpNorm_phaseW_le (μ : Measure R3) {χ Φ : R3 → ℂ} {M K : ℝ} (hK : 0 ≤ K)
    (hχm : Measurable χ) (hΦm : Measurable Φ) (hχ : ∀ x, ‖χ x‖ ≤ M) (hΦ : ∀ x, (Φ x).im ≤ K) :
    eLpNorm (phaseW χ Φ) (3 / 2) μ ≤ ENNReal.ofReal (M * Real.exp K) * eLpNorm Φ (3 / 2) μ :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul (measurable_phaseW hχm hΦm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => norm_phaseW_le hK hχ hΦ x) _

/-- **`‖∂ⱼw‖_{3/2} ≤ M' e^K ‖Φ‖_{3/2} + M e^K ‖∂ⱼΦ‖_{3/2}`** (any measure). -/
theorem eLpNorm_phaseDW_le (μ : Measure R3) {χ Φ : R3 → ℂ} {Dχ DΦ : Fin 3 → R3 → ℂ}
    {M M' K : ℝ} (hK : 0 ≤ K) (hχm : Measurable χ) (hΦm : Measurable Φ)
    (hDχm : ∀ j, Measurable (Dχ j)) (hDΦm : ∀ j, Measurable (DΦ j)) (hχ : ∀ x, ‖χ x‖ ≤ M)
    (hDχ : ∀ j x, ‖Dχ j x‖ ≤ M') (hΦ : ∀ x, (Φ x).im ≤ K) (j : Fin 3) :
    eLpNorm (phaseDW χ Φ Dχ DΦ j) (3 / 2) μ ≤
      ENNReal.ofReal (M' * Real.exp K) * eLpNorm Φ (3 / 2) μ +
        ENNReal.ofReal (M * Real.exp K) * eLpNorm (DΦ j) (3 / 2) μ := by
  set A : R3 → ℂ := fun x => Dχ j x * (Complex.exp (-(Complex.I * Φ x)) - 1)
  set B : R3 → ℂ := fun x => χ x * (-(Complex.I * DΦ j x) * Complex.exp (-(Complex.I * Φ x)))
  have hAB : phaseDW χ Φ Dχ DΦ j = A + B := rfl
  have h1 := hDχm j; have h2 := hDΦm j
  have hAm : Measurable A := by simp only [A]; fun_prop
  have hBm : Measurable B := by simp only [B]; fun_prop
  have hM : 0 ≤ M := (norm_nonneg _).trans (hχ 0)
  have hM' : 0 ≤ M' := (norm_nonneg _).trans (hDχ j 0)
  rw [hAB]
  refine (eLpNorm_add_le (f := A) (g := B)
    (by rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num)).trans
    (add_le_add ?_ ?_)
  · refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hAm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_) _
    simp only [A]
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (hDχ j x) (norm_exp_neg_I_mul_sub_one_le hK (hΦ x)) (norm_nonneg _) hM'
  · refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hBm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_) _
    simp only [B]
    rw [norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul]
    calc ‖χ x‖ * (‖DΦ j x‖ * ‖Complex.exp (-(Complex.I * Φ x))‖)
        ≤ M * (‖DΦ j x‖ * Real.exp K) :=
          mul_le_mul (hχ x) (mul_le_mul_of_nonneg_left (norm_exp_neg_I_mul_le_of_im_le (hΦ x))
            (norm_nonneg _)) (by positivity) hM
      _ = _ := by ring

/-! ### The pairing minus `q̂(k)` -/

/-- The lintegral form of the Hölder half (for integrability). -/
theorem lintegral_enorm_qPart_le (P₁ P₂ : MagPot) (k : R3) {f₁ f₂ : R3 → ℂ}
    {Df₁ Df₂ : Fin 3 → R3 → ℂ} {w : R3 → ℂ} {Dw : Fin 3 → R3 → ℂ}
    (hf : ∀ x, f₁ x * f₂ x = planeW k x * w x)
    (hD : ∀ j x, Df₁ j x * f₂ x + f₁ x * Df₂ j x =
      planeW k x * (Dw j x - 2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) * w x))
    (hg0 : AEStronglyMeasurable (g0Diff P₁ P₂) μB)
    (hg : ∀ j, AEStronglyMeasurable (gDiff P₁ P₂ j) μB) (hw : AEStronglyMeasurable w μB)
    (hDw : ∀ j, AEStronglyMeasurable (Dw j) μB) :
    ∫⁻ x, ‖qPart P₁ P₂ f₁ Df₁ f₂ Df₂ x‖ₑ ∂μB ≤
      eLpNorm (g0Diff P₁ P₂) 3 μB * eLpNorm w (3 / 2) μB +
        ∑ j, (eLpNorm (gDiff P₁ P₂ j) 3 μB * eLpNorm (Dw j) (3 / 2) μB +
          ENNReal.ofReal (2 * Real.pi * ‖k j‖) *
            (eLpNorm (gDiff P₁ P₂ j) 3 μB * eLpNorm w (3 / 2) μB)) := by
  have hpt : ∀ x, ‖qPart P₁ P₂ f₁ Df₁ f₂ Df₂ x‖ₑ ≤ ‖g0Diff P₁ P₂ x‖ₑ * ‖w x‖ₑ +
      ∑ j, (‖gDiff P₁ P₂ j x‖ₑ * ‖Dw j x‖ₑ +
        ENNReal.ofReal (2 * Real.pi * ‖k j‖) * (‖gDiff P₁ P₂ j x‖ₑ * ‖w x‖ₑ)) := fun x => by
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (norm_qPart_le P₁ P₂ k hf hD x)).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun _ _ => by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ENNReal.ofReal_mul (norm_nonneg _),
      ofReal_norm, ofReal_norm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (norm_nonneg _)]
    simp only [ofReal_norm]
  have hm : ∀ {f g : R3 → ℂ}, AEStronglyMeasurable f μB → AEStronglyMeasurable g μB →
      AEMeasurable (fun x => ‖f x‖ₑ * ‖g x‖ₑ) μB := fun hf hg =>
    hf.eNorm.mul hg.eNorm
  calc ∫⁻ x, ‖qPart P₁ P₂ f₁ Df₁ f₂ Df₂ x‖ₑ ∂μB ≤ ∫⁻ x, (‖g0Diff P₁ P₂ x‖ₑ * ‖w x‖ₑ +
          ∑ j, (‖gDiff P₁ P₂ j x‖ₑ * ‖Dw j x‖ₑ +
            ENNReal.ofReal (2 * Real.pi * ‖k j‖) * (‖gDiff P₁ P₂ j x‖ₑ * ‖w x‖ₑ))) ∂μB :=
        lintegral_mono hpt
    _ = (∫⁻ x, ‖g0Diff P₁ P₂ x‖ₑ * ‖w x‖ₑ ∂μB) +
          ∑ j, ((∫⁻ x, ‖gDiff P₁ P₂ j x‖ₑ * ‖Dw j x‖ₑ ∂μB) +
            ENNReal.ofReal (2 * Real.pi * ‖k j‖) * ∫⁻ x, ‖gDiff P₁ P₂ j x‖ₑ * ‖w x‖ₑ ∂μB) := by
        rw [lintegral_add_left' (hm hg0 hw), lintegral_finsetSum' (f := fun j x =>
          ‖gDiff P₁ P₂ j x‖ₑ * ‖Dw j x‖ₑ +
            ENNReal.ofReal (2 * Real.pi * ‖k j‖) * (‖gDiff P₁ P₂ j x‖ₑ * ‖w x‖ₑ)) _ fun j _ =>
          (hm (hg j) (hDw j)).add ((hm (hg j) hw).const_mul _)]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_add_left' (hm (hg j) (hDw j)), lintegral_const_mul'' _ (hm (hg j) hw)]
    _ ≤ _ := by
        gcongr with j
        · exact lintegral_enorm_mul_le hg0 hw
        · exact lintegral_enorm_mul_le (hg j) (hDw j)
        · exact lintegral_enorm_mul_le (hg j) hw


theorem eLpNorm_g0Diff_ne_top {ε₀ s t M : ℝ} {P₁ P₂ : MagPot} (h₁ : HabMagClass ε₀ s t M P₁)
    (h₂ : HabMagClass ε₀ s t M P₂) : eLpNorm (g0Diff P₁ P₂) 3 μB ≠ ⊤ :=
  (lt_of_le_of_lt (eLpNorm_mono_measure _ Measure.restrict_le_self)
    (h₁.2.2.2.1.sub h₂.2.2.2.1 : MemLp (g0Diff P₁ P₂) 3 volume)).ne

theorem eLpNorm_gDiff_ne_top {ε₀ s t M : ℝ} {P₁ P₂ : MagPot} (h₁ : HabMagClass ε₀ s t M P₁)
    (h₂ : HabMagClass ε₀ s t M P₂) (j : Fin 3) : eLpNorm (gDiff P₁ P₂ j) 3 μB ≠ ⊤ :=
  (lt_of_le_of_lt (eLpNorm_mono_measure _ Measure.restrict_le_self)
    ((h₁.2.2.2.2.1 j).sub (h₂.2.2.2.2.1 j) : MemLp (gDiff P₁ P₂ j) 3 volume)).ne

/-- **Q3b assembled.** If the amplitude product on `B` is `e_k (1 + w)` with derivative
`e_k (∂w − 2πik(1 + w))`, the `q` pairing on `B` is `q̂(k)` up to the Hölder bound in `w`. -/
theorem enorm_integral_qPart_sub_qHat_le {ε₀ s t M : ℝ} {P₁ P₂ : MagPot}
    (h₁ : HabMagClass ε₀ s t M P₁) (h₂ : HabMagClass ε₀ s t M P₂) (k : R3) {f₁ f₂ : R3 → ℂ}
    {Df₁ Df₂ : Fin 3 → R3 → ℂ} {w : R3 → ℂ} {Dw : Fin 3 → R3 → ℂ}
    (hf : ∀ x, f₁ x * f₂ x = planeW k x * (1 + w x))
    (hD : ∀ j x, Df₁ j x * f₂ x + f₁ x * Df₂ j x =
      planeW k x * (Dw j x - 2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) * (1 + w x)))
    (hw : AEStronglyMeasurable w μB) (hDw : ∀ j, AEStronglyMeasurable (Dw j) μB)
    (hwf : eLpNorm w (3 / 2) μB ≠ ⊤) (hDwf : ∀ j, eLpNorm (Dw j) (3 / 2) μB ≠ ⊤) :
    ‖(∫ x, qPart P₁ P₂ f₁ Df₁ f₂ Df₂ x ∂μB) - qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k‖ₑ ≤
      eLpNorm (g0Diff P₁ P₂) 3 μB * eLpNorm w (3 / 2) μB +
        ∑ j, (eLpNorm (gDiff P₁ P₂ j) 3 μB * eLpNorm (Dw j) (3 / 2) μB +
          ENNReal.ofReal (2 * Real.pi * ‖k j‖) *
            (eLpNorm (gDiff P₁ P₂ j) 3 μB * eLpNorm w (3 / 2) μB)) := by
  set c : Fin 3 → ℂ := fun j => 2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) with hc
  set FA := qPart P₁ P₂ (planeW k) (fun j x => -(c j) * planeW k x) (fun _ => 1) (fun _ _ => 0)
  set FB := qPart P₁ P₂ (fun x => planeW k x * w x)
    (fun j x => planeW k x * (Dw j x - c j * w x)) (fun _ => 1) (fun _ _ => 0)
  have hsplit : ∀ x, qPart P₁ P₂ f₁ Df₁ f₂ Df₂ x = FA x + FB x := by
    intro x; simp only [FA, FB, qPart, hf x, hD _ x, Fin.sum_univ_three, c]; ring
  have hi0 : Integrable (g0Diff P₁ P₂) := (integrable_g0 h₁).sub (integrable_g0 h₂)
  have hij : ∀ j, Integrable (gDiff P₁ P₂ j) := fun j =>
    (integrable_g h₁ j).sub (integrable_g h₂ j)
  have hFA : Integrable FA μB := by
    have e : FA = fun x => g0Diff P₁ P₂ x * planeW k x +
        ∑ j, c j * (gDiff P₁ P₂ j x * planeW k x) := funext fun x => by
      simp only [FA, qPart, g0Diff, gDiff, Fin.sum_univ_three]; ring
    rw [e]
    exact ((integrable_mul_planeW hi0 k).add (integrable_finsetSum _ fun j _ =>
      (integrable_mul_planeW (hij j) k).const_mul _)).restrict
  have hA0 : ∫ x, FA x ∂μB = qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k :=
    integral_qPart_planeW h₁ h₂ k (fun x => mul_one _) (fun j x => by simp only [c]; ring)
  have hfB : ∀ x, planeW k x * w x * 1 = planeW k x * w x := fun x => mul_one _
  have hDB : ∀ j x, planeW k x * (Dw j x - c j * w x) * 1 + planeW k x * w x * 0 =
      planeW k x * (Dw j x - 2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) * w x) := fun j x => by
    simp only [c]; ring
  have hg0 : AEStronglyMeasurable (g0Diff P₁ P₂) μB := hi0.aestronglyMeasurable.restrict
  have hg : ∀ j, AEStronglyMeasurable (gDiff P₁ P₂ j) μB := fun j =>
    (hij j).aestronglyMeasurable.restrict
  have hFBm : AEStronglyMeasurable FB μB := by
    have hp : AEStronglyMeasurable (planeW k) μB := (continuous_planeW k).aestronglyMeasurable
    have hg0' : AEStronglyMeasurable (fun x => P₁.g0 x - P₂.g0 x) μB := hg0
    have hg' : ∀ j, AEStronglyMeasurable (fun x => P₁.g j x - P₂.g j x) μB := hg
    have e : FB = fun x => (P₁.g0 x - P₂.g0 x) * (planeW k x * w x * 1) -
        ∑ j, (P₁.g j x - P₂.g j x) * (planeW k x * (Dw j x - c j * w x) * 1 +
          planeW k x * w x * 0) := rfl
    rw [e]
    refine (hg0'.mul ((hp.mul hw).mul aestronglyMeasurable_const)).sub
      (Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hg' j).mul ?_)
    exact ((hp.mul ((hDw j).sub (aestronglyMeasurable_const.mul hw))).mul
      aestronglyMeasurable_const).add ((hp.mul hw).mul aestronglyMeasurable_const)
  have hFB : Integrable FB μB := by
    refine ⟨hFBm, lt_of_le_of_lt (lintegral_enorm_qPart_le P₁ P₂ k hfB hDB hg0 hg hw hDw) ?_⟩
    refine lt_top_iff_ne_top.2 (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top
      (eLpNorm_g0Diff_ne_top h₁ h₂) hwf, ENNReal.sum_ne_top.2 fun j _ => ENNReal.add_ne_top.2
        ⟨ENNReal.mul_ne_top (eLpNorm_gDiff_ne_top h₁ h₂ j) (hDwf j), ENNReal.mul_ne_top
          ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (eLpNorm_gDiff_ne_top h₁ h₂ j) hwf)⟩⟩)
  have hsum : ∫ x, qPart P₁ P₂ f₁ Df₁ f₂ Df₂ x ∂μB = (∫ x, FA x ∂μB) + ∫ x, FB x ∂μB := by
    rw [← integral_add hFA hFB]
    exact integral_congr_ae (Filter.Eventually.of_forall hsplit)
  rw [hsum, hA0, add_sub_cancel_left]
  exact enorm_integral_qPart_le P₁ P₂ k hfB hDB hg0 hg hw hDw

end MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseExp3D
