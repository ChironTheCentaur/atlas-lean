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

A kernel `K(x, y)` on `ℝ³` with `|K| ≤ A e^{-c|x-y|} |x - y|⁻¹` and, off the diagonal, an
`x`-derivative bounded by `A e^{-c|x-y|} |x - y|⁻²` defines `(T u)(x) = ∫ K(x, y) u(y) dy` with
`T u ∈ H¹` and `‖T u‖_{H¹} ≤ C(c) A ‖u‖_{L²}`, `C(c)` explicit in `c` only.

* `decayProf c p z = e^{-c‖z‖} ‖z‖^{-p}`; `integrable_decayProf_iff`: integrable on `ℝ³`
  iff `p < 3` (the control: a `|Δ|⁻³` gradient profile is not integrable; the proof uses
  `p = 1, 2`); `integral_decayProf`: `4π c^{p-3} Γ(3 - p)`, so `4π / c²` at
  `p = 1` and `4π / c` at `p = 2`.
* `integral_deriv_mul_singular_prof`: integration by parts through the point singularity, with
  integrable profiles instead of the compact support of #1624's `integral_deriv_mul_singular`.
* `ExpKernel` (real kernels): `norm_op_le` (`‖T u‖ ≤ (4π / c²) A ‖u‖`), `op_ae` (kernel
  formula), `inner_op_lineDeriv` (`⟨T u, ∂ᵥ ψ⟩ = -⟨Dᵥ u, ψ⟩`), `weak_bound`
  (`|⟨∂ᵥ ψ, T u⟩| ≤ (4π / c) A ‖v‖ ‖u‖ ‖ψ‖`).
* `CExpKernel` (complex kernels, through real and imaginary parts): `norm_op_le`, `op_ae`,
  `weak_bound`, with an extra factor `2`; `matrix_bounds`: `6 × 6` kernels entry by entry.

`H¹` is in the weak form used on #1624's branch: an `L²` bound plus a bound on the pairing with
`∂ᵥ ψ` for Schwartz `ψ`; `WeakDerivToFourierH1_3D` turns it into the Fourier-side norm. The
derivative of the kernel is asked classically off the diagonal. Constants are not sharp.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy (J. Anal.
Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016)). The Schur
test and the integration by parts are classical (G. B. Folland, *Introduction to Partial
Differential Equations*, 2nd ed., 1995, Chapter 0).
-/

@[expose] public section

open Set MeasureTheory Real

noncomputable section

namespace MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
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


/-! ## Real kernels with exponential decay -/

section RealKernel

open MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D (SchurKernel formFun)
open SchwartzMap LineDeriv
open scoped ComplexInnerProductSpace ComplexConjugate

local notation "L2" => Lp (α := E3) ℂ 2

/-- **A real kernel with exponential decay**: `|K(x, y)| ≤ A e^{-c|x - y|} |x - y|⁻¹`, and off the
diagonal a derivative `K'` in `x` with `‖K'(x, y)‖ ≤ A e^{-c|x - y|} |x - y|⁻²`. -/
structure ExpKernel (K : E3 → E3 → ℝ) (K' : E3 → E3 → (E3 →L[ℝ] ℝ)) (A c : ℝ) : Prop where
  c_pos : 0 < c
  A_nonneg : 0 ≤ A
  meas : Measurable fun p : E3 × E3 => K p.1 p.2
  meas' : ∀ v, Measurable fun p : E3 × E3 => K' p.1 p.2 v
  deriv : ∀ x y, x ≠ y → HasFDerivAt (fun x => K x y) (K' x y) x
  le : ∀ x y, |K x y| ≤ A * decayProf c 1 (x - y)
  le' : ∀ x y, x ≠ y → ‖K' x y‖ ≤ A * decayProf c 2 (x - y)

theorem decayProf_zero (c p : ℝ) (hp : p ≠ 0) : decayProf c p 0 = 0 := by
  simp [decayProf, zero_rpow (neg_ne_zero.2 hp)]

theorem decayProf_one_eq (c : ℝ) (z : E3) : decayProf c 1 z = ‖z‖ * decayProf c 2 z := by
  by_cases hz : z = 0
  · subst hz; simp [decayProf_zero]
  · have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
    simp only [decayProf]
    rw [rpow_neg hr.le, rpow_neg hr.le, rpow_one, rpow_two]
    field_simp

/-- The derivative kernel, set to `0` on the diagonal. -/
def dK (K' : E3 → E3 → (E3 →L[ℝ] ℝ)) (v x y : E3) : ℝ := if x = y then 0 else K' x y v

namespace ExpKernel

variable {K : E3 → E3 → ℝ} {K' : E3 → E3 → (E3 →L[ℝ] ℝ)} {A c : ℝ}

theorem schur (h : ExpKernel K K' A c) : SchurKernel K (fun z => A * decayProf c 1 z) where
  meas := h.meas
  int := ((integrable_decayProf_iff h.c_pos).2 (by norm_num)).const_mul A
  le := h.le

theorem measurable_dK (h : ExpKernel K K' A c) (v : E3) :
    Measurable fun p : E3 × E3 => dK K' v p.1 p.2 := by
  unfold dK
  exact Measurable.ite (measurableSet_diagonal) measurable_const (h.meas' v)

theorem dK_le (h : ExpKernel K K' A c) (v x y : E3) :
    |dK K' v x y| ≤ A * ‖v‖ * decayProf c 2 (x - y) := by
  unfold dK
  split_ifs with hxy
  · simp only [abs_zero]; exact mul_nonneg (mul_nonneg h.A_nonneg (norm_nonneg _))
      (decayProf_nonneg _ _ _)
  · calc |K' x y v| ≤ ‖K' x y‖ * ‖v‖ := by
          rw [← Real.norm_eq_abs]; exact (K' x y).le_opNorm v
      _ ≤ A * decayProf c 2 (x - y) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (h.le' x y hxy) (norm_nonneg _)
      _ = _ := by ring

theorem schur_deriv (h : ExpKernel K K' A c) (v : E3) :
    SchurKernel (dK K' v) (fun z => A * ‖v‖ * decayProf c 2 z) where
  meas := h.measurable_dK v
  int := ((integrable_decayProf_iff h.c_pos).2 (by norm_num)).const_mul _
  le := h.dK_le v

/-- The operator `(T u)(x) = ∫ K(x, y) u(y) dy` on `L²(ℝ³; ℂ)`. -/
def op (h : ExpKernel K K' A c) : L2 →L[ℂ] L2 := h.schur.op

/-- The operator with kernel `∂ᵥ K` (off the diagonal). -/
def derivOp (h : ExpKernel K K' A c) (v : E3) : L2 →L[ℂ] L2 := (h.schur_deriv v).op

theorem op_ae (h : ExpKernel K K' A c) (u : L2) :
    h.op u =ᵐ[volume] fun x => ∫ y, (K x y : ℂ) * u y := h.schur.op_ae u

/-- **`L²` bound**: `‖T u‖ ≤ (4π / c²) A ‖u‖`. -/
theorem norm_op_le (h : ExpKernel K K' A c) (u : L2) :
    ‖h.op u‖ ≤ 4 * π / c ^ 2 * A * ‖u‖ := by
  refine (h.schur.norm_op_le u).trans_eq ?_
  rw [integral_const_mul, integral_decayProf_one h.c_pos]; ring

theorem norm_derivOp_le (h : ExpKernel K K' A c) (v : E3) (u : L2) :
    ‖h.derivOp v u‖ ≤ 4 * π / c * A * ‖v‖ * ‖u‖ := by
  refine ((h.schur_deriv v).norm_op_le u).trans_eq ?_
  rw [integral_const_mul, integral_decayProf_two h.c_pos]; ring

/-- **Weak derivative of `T u`**: against every Schwartz `ψ`, `⟨T u, ∂ᵥ ψ⟩ = -⟨Dᵥ u, ψ⟩`. -/
theorem inner_op_lineDeriv (h : ExpKernel K K' A c) (v : E3) (u : L2) (ψ : 𝓢(E3, ℂ)) :
    ⟪h.op u, (∂_{v} ψ).toLp 2⟫ = -⟪h.derivOp v u, ψ.toLp 2⟫ := by
  have aux : ∀ {G : E3 → E3 → ℝ} {k : E3 → ℝ} (hG : SchurKernel G k) (χ : 𝓢(E3, ℂ)),
      ⟪hG.op u, χ.toLp 2⟫ = ∫ y, conj (u y) * ∫ x, (G x y : ℂ) * χ x := by
    intro G k hG χ
    have e : formFun G u (χ.toLp 2) =ᵐ[volume.prod volume] formFun G u χ := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (χ.coeFn_toLp 2 volume)] with p hp
      simp only [formFun, hp]
    rw [hG.inner_op, integral_congr_ae e,
      integral_prod_symm _ ((hG.form_bound u (χ.toLp 2)).1.congr e)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [formFun]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring
  rw [op, derivOp, aux, aux, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hP := (integrable_decayProf_iff (p := 2) h.c_pos).2 (by norm_num)
  have hP₀ := (integrable_decayProf_iff (p := 1) h.c_pos).2 (by norm_num)
  have hI := integral_deriv_mul_singular_prof (K := fun x => K x y)
    (K' := fun x => dK K' v x y) (y := y) (v := v) (A₀ := 1) (A₁ := ‖v‖)
    (P₀ := fun z => A * decayProf c 1 z) (P := fun z => A * decayProf c 2 z)
    (hP₀.const_mul A) (hP.const_mul A)
    (fun z => mul_nonneg h.A_nonneg (decayProf_nonneg _ _ _)) zero_le_one
    (h.meas.comp (measurable_id.prodMk measurable_const))
    ((h.measurable_dK v).comp (measurable_id.prodMk measurable_const))
    (fun x hx => by
      have := ((h.deriv x y hx).hasLineDerivAt v)
      simpa [dK, hx] using this)
    (fun x => h.le x y)
    (fun x => (h.le x y).trans_eq (by rw [decayProf_one_eq]; ring))
    (fun x => (h.dK_le v x y).trans_eq (by ring))
    (φ := ψ) (φ' := (∂_{v} ψ : 𝓢(E3, ℂ)))
    (fun x => by
      rw [SchwartzMap.lineDerivOp_apply]
      exact (ψ.differentiable x).lineDifferentiableAt.hasLineDerivAt)
    ψ.continuous (∂_{v} ψ : 𝓢(E3, ℂ)).continuous
    (B := max ‖ψ.toBoundedContinuousFunction‖ ‖(∂_{v} ψ : 𝓢(E3, ℂ)).toBoundedContinuousFunction‖)
    (fun x => (ψ.toBoundedContinuousFunction.norm_coe_le_norm x).trans (le_max_left _ _))
    (fun x => ((∂_{v} ψ : 𝓢(E3, ℂ)).toBoundedContinuousFunction.norm_coe_le_norm x).trans
      (le_max_right _ _))
  simp only at hI ⊢
  rw [hI]; ring

/-- **Weak `H¹` bound**: `|⟨∂ᵥ ψ, T u⟩| ≤ (4π / c) A ‖v‖ ‖u‖ ‖ψ‖`. -/
theorem weak_bound (h : ExpKernel K K' A c) (v : E3) (u : L2) (ψ : 𝓢(E3, ℂ)) :
    ‖⟪(∂_{v} ψ).toLp 2, h.op u⟫‖ ≤ 4 * π / c * A * ‖v‖ * ‖u‖ * ‖ψ.toLp 2‖ := by
  rw [norm_inner_symm, h.inner_op_lineDeriv, norm_neg]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (h.norm_derivOp_le v u) (norm_nonneg _))

end ExpKernel

end RealKernel


/-! ## Complex and matrix kernels -/

section ComplexKernel

open SchwartzMap LineDeriv
open scoped ComplexInnerProductSpace ComplexConjugate

local notation "L2" => Lp (α := E3) ℂ 2

/-- **A complex kernel with exponential decay** (rung 4c's hypothesis):
`|K(x, y)| ≤ A e^{-c|x-y|} |x - y|⁻¹`, and off the diagonal an `x`-derivative `K'` with
`‖K'(x, y)‖ ≤ A e^{-c|x-y|} |x-y|⁻²`. -/
structure CExpKernel (K : E3 → E3 → ℂ) (K' : E3 → E3 → (E3 →L[ℝ] ℂ)) (A c : ℝ) : Prop where
  c_pos : 0 < c
  A_nonneg : 0 ≤ A
  meas : Measurable fun p : E3 × E3 => K p.1 p.2
  meas' : ∀ v, Measurable fun p : E3 × E3 => K' p.1 p.2 v
  deriv : ∀ x y, x ≠ y → HasFDerivAt (fun x => K x y) (K' x y) x
  le : ∀ x y, ‖K x y‖ ≤ A * decayProf c 1 (x - y)
  le' : ∀ x y, x ≠ y → ‖K' x y‖ ≤ A * decayProf c 2 (x - y)

namespace CExpKernel

variable {K : E3 → E3 → ℂ} {K' : E3 → E3 → (E3 →L[ℝ] ℂ)} {A c : ℝ}

/-- The real part. -/
theorem re (h : CExpKernel K K' A c) :
    ExpKernel (fun x y => (K x y).re) (fun x y => Complex.reCLM.comp (K' x y)) A c where
  c_pos := h.c_pos
  A_nonneg := h.A_nonneg
  meas := Complex.measurable_re.comp h.meas
  meas' v := Complex.measurable_re.comp (h.meas' v)
  deriv x y hxy := Complex.reCLM.hasFDerivAt.comp x (h.deriv x y hxy)
  le x y := (Complex.abs_re_le_norm _).trans (h.le x y)
  le' x y hxy := (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
    rw [Complex.reCLM_norm, one_mul]; exact h.le' x y hxy)

/-- The imaginary part. -/
theorem im (h : CExpKernel K K' A c) :
    ExpKernel (fun x y => (K x y).im) (fun x y => Complex.imCLM.comp (K' x y)) A c where
  c_pos := h.c_pos
  A_nonneg := h.A_nonneg
  meas := Complex.measurable_im.comp h.meas
  meas' v := Complex.measurable_im.comp (h.meas' v)
  deriv x y hxy := Complex.imCLM.hasFDerivAt.comp x (h.deriv x y hxy)
  le x y := (Complex.abs_im_le_norm _).trans (h.le x y)
  le' x y hxy := (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
    rw [Complex.imCLM_norm, one_mul]; exact h.le' x y hxy)

/-- The operator `(T u)(x) = ∫ K(x, y) u(y) dy`, as `T_re + i T_im`. -/
def op (h : CExpKernel K K' A c) : L2 →L[ℂ] L2 := h.re.op + Complex.I • h.im.op

/-- **Kernel formula**, for almost every `x`. -/
theorem op_ae (h : CExpKernel K K' A c) (u : L2) :
    h.op u =ᵐ[volume] fun x => (∫ y, ((K x y).re : ℂ) * u y) +
      Complex.I * ∫ y, ((K x y).im : ℂ) * u y := by
  filter_upwards [Lp.coeFn_add (h.re.op u) (Complex.I • h.im.op u),
    Lp.coeFn_smul Complex.I (h.im.op u), h.re.op_ae u, h.im.op_ae u] with x h1 h2 h3 h4
  simp only [op, add_apply, smul_apply] at h1 ⊢
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]

/-- **`L²` bound**: `‖T u‖ ≤ 2 (4π / c²) A ‖u‖`. -/
theorem norm_op_le (h : CExpKernel K K' A c) (u : L2) :
    ‖h.op u‖ ≤ 2 * (4 * π / c ^ 2) * A * ‖u‖ := by
  simp only [op, add_apply, smul_apply]
  calc _ ≤ ‖h.re.op u‖ + ‖Complex.I • h.im.op u‖ := norm_add_le _ _
    _ = ‖h.re.op u‖ + ‖h.im.op u‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    _ ≤ 4 * π / c ^ 2 * A * ‖u‖ + 4 * π / c ^ 2 * A * ‖u‖ :=
        add_le_add (h.re.norm_op_le u) (h.im.norm_op_le u)
    _ = _ := by ring

/-- **Weak `H¹` bound**: `|⟨∂ᵥ ψ, T u⟩| ≤ 2 (4π / c) A ‖v‖ ‖u‖ ‖ψ‖` for Schwartz `ψ`. With
`norm_op_le` this is `T u ∈ H¹` with `‖T u‖_{H¹} ≤ C(c) A ‖u‖`, `C(c)` explicit in `c`. -/
theorem weak_bound (h : CExpKernel K K' A c) (v : E3) (u : L2) (ψ : 𝓢(E3, ℂ)) :
    ‖⟪(∂_{v} ψ).toLp 2, h.op u⟫‖ ≤ 2 * (4 * π / c) * A * ‖v‖ * ‖u‖ * ‖ψ.toLp 2‖ := by
  simp only [op, add_apply, smul_apply, inner_add_right,
    inner_smul_right]
  calc _ ≤ ‖⟪(∂_{v} ψ).toLp 2, h.re.op u⟫‖ + ‖Complex.I * ⟪(∂_{v} ψ).toLp 2, h.im.op u⟫‖ :=
        norm_add_le _ _
    _ = ‖⟪(∂_{v} ψ).toLp 2, h.re.op u⟫‖ + ‖⟪(∂_{v} ψ).toLp 2, h.im.op u⟫‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ 4 * π / c * A * ‖v‖ * ‖u‖ * ‖ψ.toLp 2‖ + 4 * π / c * A * ‖v‖ * ‖u‖ * ‖ψ.toLp 2‖ :=
        add_le_add (h.re.weak_bound v u ψ) (h.im.weak_bound v u ψ)
    _ = 2 * (4 * π / c) * A * ‖v‖ * ‖u‖ * ‖ψ.toLp 2‖ := by ring

end CExpKernel

/-- **Matrix kernels, entry by entry**: for a `6 × 6` kernel whose entries all have the bounds,
every entry operator has the `L²` and weak `H¹` bounds with the same constants. -/
theorem matrix_bounds {K : E3 → E3 → Matrix (Fin 6) (Fin 6) ℂ}
    {K' : Fin 6 → Fin 6 → E3 → E3 → (E3 →L[ℝ] ℂ)} {A c : ℝ}
    (h : ∀ i j, CExpKernel (fun x y => K x y i j) (K' i j) A c) (i j : Fin 6) (u : L2) :
    ‖(h i j).op u‖ ≤ 2 * (4 * π / c ^ 2) * A * ‖u‖ ∧
      ∀ (v : E3) (ψ : 𝓢(E3, ℂ)), ‖⟪(∂_{v} ψ).toLp 2, (h i j).op u⟫‖ ≤
        2 * (4 * π / c) * A * ‖v‖ * ‖u‖ * ‖ψ.toLp 2‖ :=
  ⟨(h i j).norm_op_le u, fun v ψ => (h i j).weak_bound v u ψ⟩

end ComplexKernel

end MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D
