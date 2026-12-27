/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticQLeading3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticQSmall3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSlobLink3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseFrame3D

/-!
# Unbounded magnetic stability: the phase of the smoothed difference is bounded, uniformly (for A2)

A2's `norm_exp_habPhi_le` (A2_EXPORT_STATEMENT.md, addition (3)): for `1/3 < s < 1` one `C` with

`|Φ(x)| ≤ C ∑ⱼ (‖A₁ⱼ‖_{s,3} + ‖A₂ⱼ‖_{s,3})`,
`Φ = cauchyPhase ζ (ψ ∑ⱼ ζⱼ Re P_{≤N}A₁ⱼ − ψ ∑ⱼ ζⱼ Re P_{≤N}A₂ⱼ)`, `ζ = U(e₁+ie₂)`,

for every frame `U`, every `N ≥ 1`, every `x`, and every measurable `ψ` with `|ψ| ≤ 1`
vanishing off the unit ball (`norm_cauchyPhase_gs_le`); hence `|e^{−iΦ}| ≤ e^{C D}`
(`norm_exp_cauchyPhase_gs_le`).

Route (all pieces from MS3): the planar Cauchy kernel maps `L³` of a slice to `L^∞` on compact
support (`enorm_integral_inv_mul_le`, needs only measurability, so `ψ` may be rough); the slice
trace `W^{s,3}(ℝ³) → L³(plane)` for `s > 1/3`, uniform in the plane (`lintegral_plane_le_slobNorm`,
on the continuous `P_{≤N}A`); and `P_{≤N}` is bounded on `W^{s,3}` uniformly in `N`
(`eLpNorm_lpLow_le`, `slobD_lpLow_le`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseGs3D

open MeasureTheory Metric
open scoped ENNReal FourierTransform
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The `L¹` norm of the low-pass kernel (independent of `N`). -/
def lpK : ℝ≥0∞ := ∫⁻ z, ‖𝓕⁻ (lpBump : R3 → ℂ) z‖ₑ

theorem lpK_ne_top : lpK ≠ ⊤ := lintegral_fourierInv_lpBump_lt_top.ne

/-- `P_{≤N}` is bounded on `W^{s,3}`, uniformly in `N`. -/
theorem slobNorm_lpLow_le (s : ℝ) {N : ℝ} (hN : 0 < N) {H : R3 → ℂ} (hH : Integrable H)
    (hHm : Measurable H) : slobNorm s (lpLow N H) ≤ lpK * slobNorm s H := by
  rw [slobNorm_eq, slobNorm_eq, mul_add]
  refine add_le_add (eLpNorm_lpLow_le hN hH) ?_
  have h := UnboundedMagneticQSmall3D.slobD_lpLow_le s hN hH hHm
  calc UnboundedMagneticStability3D.slobD s (lpLow N H) ^ (1 / 3 : ℝ)
        ≤ (lpK ^ (3 : ℝ) * UnboundedMagneticStability3D.slobD s H) ^ (1 / 3 : ℝ) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ = lpK * UnboundedMagneticStability3D.slobD s H ^ (1 / 3 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]; norm_num

/-- The slice `L³` norm of `P_{≤N}H`, uniformly in `N`, the plane and the point. -/
theorem slice_lpLow_le {s : ℝ} (hs : 1 / 3 < s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (N : ℝ), 0 < N → ∀ H : R3 → ℂ, Integrable H → Measurable H →
      ∀ (P : ℂ →ₗᵢ[ℝ] R3) (x : R3),
        eLpNorm (fun w : ℂ => lpLow N H (x - P w)) 3 volume ≤ C * slobNorm s H := by
  obtain ⟨C, hC, hb⟩ := lintegral_plane_le_slobNorm hs
  refine ⟨C ^ (1 / 3 : ℝ) * lpK, ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC) lpK_ne_top, fun N hN H hH hHm P x => ?_⟩
  have hc := continuous_lpLow hN hH
  have hcm : AEStronglyMeasurable (fun w : ℂ => lpLow N H (x - P w)) volume :=
    (hc.comp (continuous_const.sub P.continuous)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hcm]
  simp only [ENNReal.toReal_ofNat]
  calc (∫⁻ w : ℂ, ‖lpLow N H (x - P w)‖ₑ ^ (3 : ℝ)) ^ (1 / 3 : ℝ)
      ≤ (C * slobNorm s (lpLow N H) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) :=
        ENNReal.rpow_le_rpow (hb _ hc P x) (by norm_num)
    _ = C ^ (1 / 3 : ℝ) * slobNorm s (lpLow N H) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]; norm_num
    _ ≤ C ^ (1 / 3 : ℝ) * (lpK * slobNorm s H) := by
        gcongr; exact slobNorm_lpLow_le s hN hH hHm
    _ = _ := by ring

/-- The smoothed frame datum `ψ ∑ⱼ (U(e₁+ie₂))ⱼ Re P_{≤N}Aⱼ`. -/
def gsOf (ψ : R3 → ℂ) (U : Rot) (N : ℝ) (P : MagPot) (x : R3) : ℂ :=
  ψ x * ∑ j, rotFrameZ U j * ((lpLow N (fun y => (P.A j y : ℂ)) x).re : ℂ)

theorem norm_gsOf_sub_le {ψ : R3 → ℂ} (hψ : ∀ x, ‖ψ x‖ ≤ 1) (U : Rot) (N : ℝ) (P₁ P₂ : MagPot)
    (x : R3) :
    ‖gsOf ψ U N P₁ x - gsOf ψ U N P₂ x‖ ≤
      ∑ j, (2 * ‖lpLow N (fun y => (P₁.A j y : ℂ)) x‖ +
        2 * ‖lpLow N (fun y => (P₂.A j y : ℂ)) x‖) := by
  have hS : ∀ P : MagPot, ‖gsOf ψ U N P x‖ ≤ ∑ j, 2 * ‖lpLow N (fun y => (P.A j y : ℂ)) x‖ := by
    intro P
    rw [gsOf, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hψ x)).trans ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (UnboundedMagneticQLeading3D.norm_rotFrameZ_le U j)
      (Complex.abs_re_le_norm _) (abs_nonneg _) (by norm_num)
  rw [Finset.sum_add_distrib]
  exact (norm_sub_le _ _).trans (add_le_add (hS P₁) (hS P₂))

/-- **A2's uniform phase bound** (the `exp` bound below follows). -/
theorem norm_cauchyPhase_gs_le {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : R3 → ℂ), Measurable ψ → (∀ x, ‖ψ x‖ ≤ 1) →
      (∀ x, 1 < ‖x‖ → ψ x = 0) → ∀ (U : Rot) (N : ℝ), 1 ≤ N → ∀ (P₁ P₂ : MagPot),
      (∀ j, Integrable (fun y => (P₁.A j y : ℂ))) → (∀ j, Integrable (fun y => (P₂.A j y : ℂ))) →
      (∀ j, Measurable (P₁.A j)) → (∀ j, Measurable (P₂.A j)) →
      (∀ j, slobNorm s (fun y => (P₁.A j y : ℂ)) ≠ ⊤) →
      (∀ j, slobNorm s (fun y => (P₂.A j y : ℂ)) ≠ ⊤) → ∀ x,
        ‖cauchyPhase (rotFrameZ U) (fun x => ψ x * ∑ j, rotFrameZ U j *
            ((lpLow N (fun y => (P₁.A j y : ℂ)) x).re : ℂ) -
          ψ x * ∑ j, rotFrameZ U j * ((lpLow N (fun y => (P₂.A j y : ℂ)) x).re : ℂ)) x‖ ≤
        C * ∑ j, ((slobNorm s (fun y => (P₁.A j y : ℂ))).toReal +
          (slobNorm s (fun y => (P₂.A j y : ℂ))).toReal) := by
  obtain ⟨C, hC, hb⟩ := slice_lpLow_le hs
  set Ce := phaseL3Const 1 * (2 * C)
  have hCe : Ce ≠ ⊤ := ENNReal.mul_ne_top (phaseL3Const_ne_top 1) (ENNReal.mul_ne_top (by simp) hC)
  refine ⟨Ce.toReal, ENNReal.toReal_nonneg, fun ψ hψm hψ hψ0 U N hN P₁ P₂ hi₁ hi₂ hm₁ hm₂ ht₁ ht₂
    x => ?_⟩
  have hN0 : 0 < N := by linarith
  set g : R3 → ℂ := fun x => gsOf ψ U N P₁ x - gsOf ψ U N P₂ x
  have hg : (fun x => ψ x * ∑ j, rotFrameZ U j *
      ((lpLow N (fun y => (P₁.A j y : ℂ)) x).re : ℂ) -
      ψ x * ∑ j, rotFrameZ U j * ((lpLow N (fun y => (P₂.A j y : ℂ)) x).re : ℂ)) = g := rfl
  rw [hg]
  have hmA : ∀ (P : MagPot), (∀ j, Measurable (P.A j)) → ∀ j,
      Measurable (fun y => (P.A j y : ℂ)) := fun P h j => Complex.measurable_ofReal.comp (h j)
  have hcont : ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) → ∀ j,
      Continuous (lpLow N (fun y => (P.A j y : ℂ))) := fun P h j => continuous_lpLow hN0 (h j)
  have hgm : Measurable g := by
    have hS : ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) →
        Measurable (gsOf ψ U N P) := fun P h => by
      unfold gsOf
      refine hψm.mul (Finset.measurable_sum _ fun j _ => measurable_const.mul ?_)
      exact Complex.measurable_ofReal.comp (Complex.measurable_re.comp (hcont P h j).measurable)
    exact (hS P₁ hi₁).sub (hS P₂ hi₂)
  have hgρ : ∀ z, 1 < ‖z‖ → g z = 0 := fun z hz => by
    simp only [g, gsOf, hψ0 z hz, zero_mul, sub_zero]
  set Pi := planeIso (isUnitCR_rotFrameZ U)
  -- the slice of `g`
  have hsl : eLpNorm (fun w : ℂ => g (x - Pi w)) 3 volume ≤
      2 * C * ∑ j, (slobNorm s (fun y => (P₁.A j y : ℂ)) +
        slobNorm s (fun y => (P₂.A j y : ℂ))) := by
    have hcP : Continuous fun w : ℂ => x - Pi w := continuous_const.sub Pi.continuous
    have hsm : ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) → ∀ j,
        AEStronglyMeasurable (fun w : ℂ => lpLow N (fun y => (P.A j y : ℂ)) (x - Pi w)) volume :=
      fun P h j => ((hcont P h j).comp hcP).aestronglyMeasurable
    have hnorm : ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) → ∀ j,
        eLpNorm (fun w : ℂ => 2 * ‖lpLow N (fun y => (P.A j y : ℂ)) (x - Pi w)‖) 3 volume =
          2 * eLpNorm (fun w : ℂ => lpLow N (fun y => (P.A j y : ℂ)) (x - Pi w)) 3 volume :=
      fun P h j => by
        rw [show (fun w : ℂ => 2 * ‖lpLow N (fun y => (P.A j y : ℂ)) (x - Pi w)‖) =
            (2 : ℝ) • fun w : ℂ => ‖lpLow N (fun y => (P.A j y : ℂ)) (x - Pi w)‖ from rfl,
          eLpNorm_const_smul, eLpNorm_congr_norm_ae (hsm P h j).norm (hsm P h j)
            (Filter.Eventually.of_forall fun _ => norm_norm _)]
        congr 1
        rw [← ofReal_norm]
        norm_num
    calc eLpNorm (fun w : ℂ => g (x - Pi w)) 3 volume
        ≤ eLpNorm (fun w : ℂ => ∑ j, (2 * ‖lpLow N (fun y => (P₁.A j y : ℂ)) (x - Pi w)‖ +
            2 * ‖lpLow N (fun y => (P₂.A j y : ℂ)) (x - Pi w)‖)) 3 volume :=
          eLpNorm_mono_real (hgm.comp hcP.measurable).aestronglyMeasurable
            fun w => norm_gsOf_sub_le hψ U N P₁ P₂ _
      _ = eLpNorm (∑ j, fun w : ℂ => (2 * ‖lpLow N (fun y => (P₁.A j y : ℂ)) (x - Pi w)‖ +
            2 * ‖lpLow N (fun y => (P₂.A j y : ℂ)) (x - Pi w)‖)) 3 volume := by
          congr 1
      _ ≤ ∑ j, eLpNorm (fun w : ℂ => (2 * ‖lpLow N (fun y => (P₁.A j y : ℂ)) (x - Pi w)‖ +
            2 * ‖lpLow N (fun y => (P₂.A j y : ℂ)) (x - Pi w)‖)) 3 volume :=
          eLpNorm_sum_le (by norm_num)
      _ ≤ ∑ j, (2 * (C * slobNorm s (fun y => (P₁.A j y : ℂ))) +
            2 * (C * slobNorm s (fun y => (P₂.A j y : ℂ)))) := by
          refine Finset.sum_le_sum fun j _ => (eLpNorm_add_le
            (f := fun w : ℂ => 2 * ‖lpLow N (fun y => (P₁.A j y : ℂ)) (x - Pi w)‖)
            (g := fun w : ℂ => 2 * ‖lpLow N (fun y => (P₂.A j y : ℂ)) (x - Pi w)‖)
            (by norm_num)).trans ?_
          rw [hnorm P₁ hi₁ j, hnorm P₂ hi₂ j]
          gcongr
          · exact hb N hN0 _ (hi₁ j) (hmA P₁ hm₁ j) Pi x
          · exact hb N hN0 _ (hi₂ j) (hmA P₂ hm₂ j) Pi x
      _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  -- the Cauchy kernel
  have he : ‖cauchyPhase (rotFrameZ U) g x‖ₑ ≤
      Ce * ∑ j, (slobNorm s (fun y => (P₁.A j y : ℂ)) +
        slobNorm s (fun y => (P₂.A j y : ℂ))) := by
    rw [cauchyPhase_eq, eNorm_mul]
    have h2 : ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ)‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ENNReal.ofReal_le_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
    have hk := enorm_integral_inv_mul_le Pi hgm hgρ x
    have hcm : AEStronglyMeasurable (fun w : ℂ => g (x - Pi w)) volume :=
      (hgm.comp (continuous_const.sub Pi.continuous).measurable).aestronglyMeasurable
    rw [← (by simp : (3 : ℝ≥0∞).toReal = 3), ← eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (by norm_num) (by norm_num) hcm] at hk
    calc _ ≤ 1 * ‖∫ w : ℂ, w⁻¹ * g (x - planeMap (rotFrameZ U) w)‖ₑ := mul_le_mul' h2 le_rfl
      _ = ‖∫ w : ℂ, w⁻¹ * g (x - Pi w)‖ₑ := by rw [one_mul]; rfl
      _ ≤ phaseL3Const 1 * eLpNorm (fun w : ℂ => g (x - Pi w)) 3 volume := by
          simpa using hk
      _ ≤ phaseL3Const 1 * (2 * C * ∑ j, (slobNorm s (fun y => (P₁.A j y : ℂ)) +
            slobNorm s (fun y => (P₂.A j y : ℂ)))) := by gcongr
      _ = _ := by simp only [Ce]; ring
  -- to real numbers
  have hfin : ∑ j, (slobNorm s (fun y => (P₁.A j y : ℂ)) + slobNorm s (fun y => (P₂.A j y : ℂ))) =
      ENNReal.ofReal (∑ j, ((slobNorm s (fun y => (P₁.A j y : ℂ))).toReal +
        (slobNorm s (fun y => (P₂.A j y : ℂ))).toReal)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ht₁ j), ENNReal.ofReal_toReal (ht₂ j)]
  rw [hfin, ← ENNReal.ofReal_toReal hCe, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ofReal_norm] at he
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 he

/-- **The `exp` corollary**: `|e^{−iΦ}| ≤ e^{|Φ|} ≤ e^{C D}`. -/
theorem norm_exp_neg_I_mul_le (z : ℂ) : ‖Complex.exp (-(Complex.I * z))‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
  rw [norm_neg, norm_mul, Complex.norm_I, one_mul]

theorem norm_exp_cauchyPhase_gs_le {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : R3 → ℂ), Measurable ψ → (∀ x, ‖ψ x‖ ≤ 1) →
      (∀ x, 1 < ‖x‖ → ψ x = 0) → ∀ (U : Rot) (N : ℝ), 1 ≤ N → ∀ (P₁ P₂ : MagPot),
      (∀ j, Integrable (fun y => (P₁.A j y : ℂ))) → (∀ j, Integrable (fun y => (P₂.A j y : ℂ))) →
      (∀ j, Measurable (P₁.A j)) → (∀ j, Measurable (P₂.A j)) →
      (∀ j, slobNorm s (fun y => (P₁.A j y : ℂ)) ≠ ⊤) →
      (∀ j, slobNorm s (fun y => (P₂.A j y : ℂ)) ≠ ⊤) → ∀ x,
        ‖Complex.exp (-(Complex.I * cauchyPhase (rotFrameZ U) (fun x => ψ x * ∑ j, rotFrameZ U j *
            ((lpLow N (fun y => (P₁.A j y : ℂ)) x).re : ℂ) -
          ψ x * ∑ j, rotFrameZ U j * ((lpLow N (fun y => (P₂.A j y : ℂ)) x).re : ℂ)) x))‖ ≤
        Real.exp (C * ∑ j, ((slobNorm s (fun y => (P₁.A j y : ℂ))).toReal +
          (slobNorm s (fun y => (P₂.A j y : ℂ))).toReal)) := by
  obtain ⟨C, hC, h⟩ := norm_cauchyPhase_gs_le hs hs1
  exact ⟨C, hC, fun ψ hψm hψ hψ0 U N hN P₁ P₂ hi₁ hi₂ hm₁ hm₂ ht₁ ht₂ x =>
    (norm_exp_neg_I_mul_le _).trans (Real.exp_le_exp.2
      (h ψ hψm hψ hψ0 U N hN P₁ P₂ hi₁ hi₂ hm₁ hm₂ ht₁ ht₂ x))⟩

end MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseGs3D
