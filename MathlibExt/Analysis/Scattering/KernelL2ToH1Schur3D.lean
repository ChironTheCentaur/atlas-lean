/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Exponentially decaying weakly singular kernels, `L² → H¹` (tensor rigidity rung 4c)

PARTIAL. Section 1: the radial profiles `e^{-c|z|} |z|^{-p}`.

* `decayProf c p z = e^{-c‖z‖} ‖z‖^{-p}`.
* `integrable_decayProf_iff`: for `c > 0`, it is integrable on `ℝ³` if and only if `p < 3` (the
  control: the `|Δ|⁻³` gradient profile is not integrable).
* `integral_decayProf`: `∫ e^{-c|z|} |z|^{-p} = 4π c^{p-3} Γ(3 - p)`; `integral_decayProf_one`
  (`4π / c²`) and `integral_decayProf_two` (`4π / c`).

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy (J. Anal.
Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016)).
-/

@[expose] public section

open Set MeasureTheory Real

noncomputable section

namespace MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D

open MathlibExt.Analysis.Scattering.DiagonalVanishingKernelL2ToH1_3D (E3)
open MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D (hole hole_near hole_far abs_hole_le
  contDiff_hole exists_hole_deriv_bound)
open Filter Topology

/-- The profile `e^{-c‖z‖} ‖z‖^{-p}`. -/
def decayProf (c p : ℝ) (z : E3) : ℝ := rexp (-c * ‖z‖) * ‖z‖ ^ (-p)

theorem decayProf_nonneg (c p : ℝ) (z : E3) : 0 ≤ decayProf c p z :=
  mul_nonneg (exp_pos _).le (rpow_nonneg (norm_nonneg _) _)

theorem finrank_E3 : Module.finrank ℝ E3 = 3 := by simp

/-- The radial integrand. -/
theorem radial_eq (c p : ℝ) :
    EqOn (fun y : ℝ => y ^ (Module.finrank ℝ E3 - 1) • (rexp (-c * y) * y ^ (-p)))
      (fun y => y ^ (2 - p) * rexp (-c * y ^ (1 : ℝ))) (Ioi 0) := by
  intro y hy
  have hy0 : 0 < y := hy
  simp only [finrank_E3, smul_eq_mul, rpow_one]
  rw [show (3 - 1 : ℕ) = 2 by norm_num, rpow_sub hy0, rpow_two, rpow_neg hy0.le]
  field_simp

theorem integrable_decayProf_iff {c p : ℝ} (hc : 0 < c) :
    Integrable (decayProf c p) ↔ p < 3 := by
  have hdef : decayProf c p = fun z : E3 => (fun y : ℝ => rexp (-c * y) * y ^ (-p)) ‖z‖ := rfl
  rw [hdef]
  refine (integrable_fun_norm_addHaar volume
    (f := fun y : ℝ => rexp (-c * y) * y ^ (-p))).trans ?_
  rw [integrableOn_congr_fun (radial_eq c p) measurableSet_Ioi]
  constructor
  · intro h
    have h1 : IntegrableOn (fun y : ℝ => y ^ (2 - p) * rexp (-c * y ^ (1 : ℝ))) (Ioo 0 1) :=
      h.mono_set Ioo_subset_Ioi_self
    have h2 : IntegrableOn (fun y : ℝ => y ^ (2 - p)) (Ioo 0 1) := by
      refine (h1.const_mul (rexp c)).mono' ?_ ?_
      · exact (measurable_id.pow_const _).aestronglyMeasurable
      · refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun y hy => ?_)
        have hy0 : 0 < y := hy.1
        rw [norm_of_nonneg (rpow_nonneg hy0.le _), rpow_one, ← mul_assoc, mul_comm (rexp c),
          mul_assoc, ← exp_add]
        have : 0 ≤ c + -c * y := by nlinarith [hy.2]
        calc y ^ (2 - p) = y ^ (2 - p) * 1 := (mul_one _).symm
          _ ≤ y ^ (2 - p) * rexp (c + -c * y) :=
            mul_le_mul_of_nonneg_left (one_le_exp this) (rpow_nonneg hy0.le _)
    have := (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).1 h2
    linarith
  · intro hp
    exact integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) one_pos hc

theorem integral_decayProf {c p : ℝ} (hc : 0 < c) (hp : p < 3) :
    ∫ z, decayProf c p z = 4 * π * (c ^ (p - 3) * Gamma (3 - p)) := by
  have hdef : decayProf c p = fun z : E3 => (fun y : ℝ => rexp (-c * y) * y ^ (-p)) ‖z‖ := rfl
  rw [hdef, integral_fun_norm_addHaar volume (fun y : ℝ => rexp (-c * y) * y ^ (-p)),
    setIntegral_congr_fun measurableSet_Ioi
    (radial_eq c p), integral_rpow_mul_exp_neg_mul_rpow one_pos (by linarith) hc, finrank_E3,
    Measure.real, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, div_one, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity), show -(2 - p + 1) = p - 3 by ring,
    show 2 - p + 1 = 3 - p by ring]
  ring

theorem integral_decayProf_one {c : ℝ} (hc : 0 < c) : ∫ z, decayProf c 1 z = 4 * π / c ^ 2 := by
  rw [integral_decayProf hc (by norm_num), show (1 : ℝ) - 3 = -2 by norm_num,
    show (3 : ℝ) - 1 = 2 by norm_num, Gamma_two, rpow_neg hc.le, rpow_two]
  field_simp

theorem integral_decayProf_two {c : ℝ} (hc : 0 < c) : ∫ z, decayProf c 2 z = 4 * π / c := by
  rw [integral_decayProf hc (by norm_num), show (2 : ℝ) - 3 = -1 by norm_num,
    show (3 : ℝ) - 2 = 1 by norm_num, Gamma_one, rpow_neg_one]
  field_simp

/-! ## Integration by parts through the singularity -/

/-- **Integration by parts through a point singularity**, with integrable profiles in place of a
compact support (#1624's `integral_deriv_mul_singular`, generalized): `|K| ≤ P₀(x - y)`,
`|K| ≤ A₀ |x - y| P(x - y)`, `|K'| ≤ A₁ P(x - y)`. -/
theorem integral_deriv_mul_singular_prof {K K' : E3 → ℝ} {y v : E3} {A₀ A₁ : ℝ} {P₀ P : E3 → ℝ}
    (hP₀ : Integrable P₀) (hP : Integrable P) (hP0 : ∀ z, 0 ≤ P z)
    (hA₀ : 0 ≤ A₀) (hKm : Measurable K) (hKm' : Measurable K')
    (hd : ∀ x, x ≠ y → HasLineDerivAt ℝ K (K' x) x v)
    (hK₀ : ∀ x, |K x| ≤ P₀ (x - y))
    (hK : ∀ x, |K x| ≤ A₀ * (‖x - y‖ * P (x - y))) (hK' : ∀ x, |K' x| ≤ A₁ * P (x - y))
    {φ φ' : E3 → ℂ} (hφ : ∀ x, HasLineDerivAt ℝ φ (φ' x) x v) (hφc : Continuous φ)
    (hφc' : Continuous φ') {B : ℝ} (hB : ∀ x, ‖φ x‖ ≤ B) (hB' : ∀ x, ‖φ' x‖ ≤ B) :
    ∫ x, (K x : ℂ) * φ' x = - ∫ x, (K' x : ℂ) * φ x := by
  obtain ⟨M, hM0, hM⟩ := exists_hole_deriv_bound
  have hpi : Integrable (fun x => P (x - y)) := hP.comp_sub_right y
  have hpi₀ : Integrable (fun x => P₀ (x - y)) := hP₀.comp_sub_right y
  have hKy : K y = 0 := by simpa using hK y
  set F : ℕ → E3 → ℝ := fun n x => K x * hole y n x with hF
  set F' : ℕ → E3 → ℝ := fun n x => K' x * hole y n x + K x * fderiv ℝ (hole y n) x v with hF'
  have hFb : ∀ n x, |F n x| ≤ P₀ (x - y) := fun n x => by
    rw [hF]; simp only; rw [abs_mul]
    calc _ ≤ |K x| * 1 := by gcongr; exact abs_hole_le _ _ _
      _ ≤ _ := by rw [mul_one]; exact hK₀ x
  have hFb' : ∀ n x, |F' n x| ≤ (A₁ + A₀ * M * ‖v‖) * P (x - y) := fun n x => by
    have h1 : |K' x * hole y n x| ≤ A₁ * P (x - y) := by
      rw [abs_mul]
      calc _ ≤ |K' x| * 1 := by gcongr; exact abs_hole_le _ _ _
        _ ≤ _ := by rw [mul_one]; exact hK' x
    have h2 : |K x * fderiv ℝ (hole y n) x v| ≤ A₀ * M * ‖v‖ * P (x - y) := by
      rw [abs_mul]
      have h3 : |fderiv ℝ (hole y n) x v| ≤ ‖fderiv ℝ (hole y n) x‖ * ‖v‖ :=
        (fderiv ℝ (hole y n) x).le_opNorm v
      calc _ ≤ A₀ * (‖x - y‖ * P (x - y)) * (‖fderiv ℝ (hole y n) x‖ * ‖v‖) :=
            mul_le_mul (hK x) h3 (abs_nonneg _) ((abs_nonneg _).trans (hK x))
        _ = A₀ * ‖v‖ * P (x - y) * (‖fderiv ℝ (hole y n) x‖ * ‖x - y‖) := by ring
        _ ≤ A₀ * ‖v‖ * P (x - y) * M :=
            mul_le_mul_of_nonneg_left (hM y n x).1
              (mul_nonneg (by positivity) (hP0 _))
        _ = _ := by ring
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ A₁ * P (x - y) + A₀ * M * ‖v‖ * P (x - y) := add_le_add h1 h2
      _ = _ := by ring
  have hhm : ∀ n, Measurable (hole y n) := fun n => (contDiff_hole y n).continuous.measurable
  have hhm' : ∀ n, Measurable fun x => fderiv ℝ (hole y n) x v := fun n =>
    (((contDiff_hole y n).continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable
  have hFm : ∀ n, Measurable (F n) := fun n => hKm.mul (hhm n)
  have hFm' : ∀ n, Measurable (F' n) := fun n => (hKm'.mul (hhm n)).add (hKm.mul (hhm' n))
  have hFd : ∀ n x, HasLineDerivAt ℝ (F n) (F' n x) x v := by
    intro n x
    by_cases hx : x = y
    · subst hx
      have h0 : F n =ᶠ[𝓝 x] fun _ => 0 := by
        have : ∀ᶠ z in 𝓝 x, ((n : ℝ) + 1) * ‖z - x‖ < 1 :=
          (by fun_prop : Continuous fun z : E3 => ((n : ℝ) + 1) * ‖z - x‖).continuousAt.eventually
            (gt_mem_nhds (by simp))
        filter_upwards [this] with z hz
        simp only [hF]; rw [hole_near hz.le, mul_zero]
      have e : F' n x = 0 := by
        simp [hF', hKy, hole_near (y := x) (x := x) (n := n) (by simp)]
      rw [e]
      exact (((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq h0).hasLineDerivAt v).congr_deriv
        (by simp)
    · have h1 := hd x hx
      have h2 := ((contDiff_hole y n).differentiable (by norm_num) x).hasFDerivAt.hasLineDerivAt v
      have h3 := HasDerivAt.mul h1 h2
      refine (h3.congr_deriv ?_ : HasLineDerivAt ℝ (F n) (F' n x) x v)
      simp [hF']
  have hbd : ∀ {f : E3 → ℝ} {g : E3 → ℂ} {Q : E3 → ℝ}, Integrable Q → Measurable f →
      Continuous g → (∀ x, |f x| ≤ Q x) → (∀ x, ‖g x‖ ≤ B) →
      Integrable (fun x => (f x : ℂ) * g x) ∧ ∀ x, ‖(f x : ℂ) * g x‖ ≤ Q x * B := by
    intro f g Q hQ hf hg h1 h2
    have h : ∀ x, ‖(f x : ℂ) * g x‖ ≤ Q x * B := fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (h1 x) (h2 x) (norm_nonneg _) ((abs_nonneg _).trans (h1 x))
    exact ⟨(hQ.mul_const B).mono'
      ((Complex.measurable_ofReal.comp hf).mul hg.measurable).aestronglyMeasurable
      (Eventually.of_forall h), h⟩
  have hpi' : Integrable (fun x => (A₁ + A₀ * M * ‖v‖) * P (x - y)) := hpi.const_mul _
  have hibp : ∀ n, ∫ x, (F n x : ℂ) * φ' x = - ∫ x, (F' n x : ℂ) * φ x := by
    intro n
    have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := (volume : Measure E3)) (B := ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)) (v := v)
      (f := F n) (f' := F' n) (g := φ) (g' := φ')
      (by simpa using (hbd hpi' (hFm' n) hφc (hFb' n) hB).1)
      (by simpa using (hbd hpi₀ (hFm n) hφc' (hFb n) hB').1)
      (by simpa using (hbd hpi₀ (hFm n) hφc (hFb n) hB).1) (fun x _ => hFd n x) (fun x _ => hφ x)
    simpa using h
  have hhl : ∀ x, x ≠ y → ∀ᶠ n : ℕ in atTop, 2 < ((n : ℝ) + 1) * ‖x - y‖ := fun x hx => by
    have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (2 / ‖x - y‖)]
      with n hn
    rw [div_lt_iff₀ hr] at hn; nlinarith
  have hne : ∀ᵐ x : E3, x ≠ y := by simp [ae_iff, measure_singleton]
  have l1 : Tendsto (fun n => ∫ x, (F n x : ℂ) * φ' x) atTop (𝓝 (∫ x, (K x : ℂ) * φ' x)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (hbd hpi₀ (hFm n) hφc' (hFb n) hB').1.aestronglyMeasurable)
      (hpi₀.mul_const B)
      (fun n => Eventually.of_forall (hbd hpi₀ (hFm n) hφc' (hFb n) hB').2) ?_
    filter_upwards [hne] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hhl x hx] with n hn
    simp only [hF]; rw [hole_far hn.le, mul_one]
  have l2 : Tendsto (fun n => ∫ x, (F' n x : ℂ) * φ x) atTop (𝓝 (∫ x, (K' x : ℂ) * φ x)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (hbd hpi' (hFm' n) hφc (hFb' n) hB).1.aestronglyMeasurable)
      (hpi'.mul_const B)
      (fun n => Eventually.of_forall (hbd hpi' (hFm' n) hφc (hFb' n) hB).2) ?_
    filter_upwards [hne] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hhl x hx] with n hn
    simp only [hF']; rw [hole_far hn.le, (hM y n x).2 hn]; simp
  refine tendsto_nhds_unique l1 ?_
  simp only [hibp]; exact l2.neg

end MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D
