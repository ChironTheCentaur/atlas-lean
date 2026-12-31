/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
public import MathlibExt.Analysis.Scattering.SmoothKernelHalfSobolev3D

/-!
# Kernels `O(|x - y|⁻¹)` with exponential decay are small in `H^{-1/2}` (BR-13a-1)

Let `k(x, y)` be a real kernel on `ℝ³ × ℝ³`, `C¹` off the diagonal, with
`|k| ≤ A e^{-c|x-y|} |x - y|⁻¹` and `|Dk| ≤ A e^{-c|x-y|} |x - y|⁻²`, `c > 0`. Its form is bounded
by the `H^{-1/2}` norm, `|∬ k(x, y) u(x) v(y)| ≤ C A (N(u) + N(v))` with
`N(u) = ∫ |𝓕u|² / √(λ + π²|ξ|²)` and `C` depending on `λ` and `c` only. The kernel need not be
symmetric, have compact support or be translation invariant, so the bound holds on a region of any
size with one constant.

`OffDiagonalSchurL2Global3D` treats kernels with support in `|x - y| < D`, with a constant that
grows with `D`; `SmoothKernelHalfSobolev3D` treats kernels that are `C¹` on the diagonal. The proof
splits `k` with a smooth cut-off in `|x - y|` and uses the operator bounds of the two parts. A
kernel that is not symmetric is handled through `(T + Tᵗ)/2` and `i(T - Tᵗ)/2`, two functions by
polarization, and a rate `c` by the dilation `x ↦ c x`.

## Main results

* `RateKernel c k A`: the hypotheses; `DecayKernel k A` is the case `c = 1`.
* `norm_inner_le_of_transpose`: the `H^{-1/2}` form bound for an operator and its transpose.
* `exists_L2_bound`, `exists_L2_bilin_bound`: the bound for `c = 1` on `L²`, for one function and
  for two.
* `exists_real_form_bound`: the case `c = 1` for real `u, v ∈ L¹ ∩ L²`, with the Fourier integral.
* `exists_rate_form_bound`: the same for every rate `c > 0`.

## What is not proved

No kernel of a curved cap form is shown to satisfy `RateKernel` here. The constant is not explicit.

## References

* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., Princeton University
  Press 1995, Chapter 0 (Schur test).

No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
open MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D
open MathlibExt.Analysis.Scattering.SmoothKernelHalfSobolev3D
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D
open MathlibExt.Analysis.Scattering.DiagonalVanishingKernelL2ToH1_3D (kerE)
open MeasureTheory Real SchwartzMap Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate LineDeriv

local notation "L2" => Lp (α := E3) ℂ 2

local notation "𝓕₂" => Lp.fourierTransformₗᵢ E3 ℂ

/-- A kernel that is `C¹` off the diagonal, of size `|x - y|⁻¹` with derivative `|x - y|⁻²` there,
and decays exponentially in `|x - y|`. -/
structure DecayKernel (k : E3 × E3 → ℝ) (A : ℝ) : Prop where
  A_nonneg : 0 ≤ A
  smooth : ∀ p : E3 × E3, p.1 ≠ p.2 → ContDiffAt ℝ 1 k p
  le : ∀ p : E3 × E3, p.1 ≠ p.2 → |k p| ≤ A * rexp (-‖p.1 - p.2‖) * ‖p.1 - p.2‖⁻¹
  le' : ∀ p : E3 × E3, p.1 ≠ p.2 →
    ‖fderiv ℝ k p‖ ≤ A * rexp (-‖p.1 - p.2‖) * (‖p.1 - p.2‖ ^ 2)⁻¹

variable {k : E3 × E3 → ℝ} {A : ℝ}

theorem DecayKernel.swap (hk : DecayKernel k A) : DecayKernel (fun p => k p.swap) A where
  A_nonneg := hk.A_nonneg
  smooth p hp := (hk.smooth p.swap hp.symm).comp p (contDiff_snd.prodMk contDiff_fst).contDiffAt
  le p hp := by simpa [norm_sub_rev] using hk.le p.swap hp.symm
  le' p hp := by
    have hd := ((hk.smooth p.swap hp.symm).differentiableAt one_ne_zero).hasFDerivAt.comp p
      (ContinuousLinearEquiv.prodComm ℝ E3 E3).hasFDerivAt
    have e : fderiv ℝ (fun p => k p.swap) p = (fderiv ℝ k p.swap).comp
        (ContinuousLinearEquiv.prodComm ℝ E3 E3 : E3 × E3 →L[ℝ] E3 × E3) := hd.fderiv
    rw [e]
    refine le_trans (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_)
      (by simpa [norm_sub_rev] using hk.le' p.swap hp.symm)
    refine ((fderiv ℝ k p.swap).le_opNorm _).trans_eq ?_
    congr 1
    simp [Prod.norm_def, max_comm]

/-! ## The cut-off -/

/-- `1` for `t ≤ 1` and `0` for `t ≥ 2`. -/
def cut (t : ℝ) : ℝ := Real.smoothTransition (2 - t)

theorem contDiff_cut : ContDiff ℝ 1 cut :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem cut_eq_one {t : ℝ} (h : t ≤ 1) : cut t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cut_eq_zero {t : ℝ} (h : 2 ≤ t) : cut t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cut_mem (t : ℝ) : 0 ≤ cut t ∧ cut t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem deriv_cut_eq_zero {t : ℝ} (h : t < 1 ∨ 2 < t) : deriv cut t = 0 := by
  rcases h with h | h
  · have : cut =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [gt_mem_nhds h] with s hs using cut_eq_one (le_of_lt hs)
    rw [this.deriv_eq]; simp
  · have : cut =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [lt_mem_nhds h] with s hs using cut_eq_zero (le_of_lt hs)
    rw [this.deriv_eq]; simp

theorem exists_deriv_cut_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |deriv cut t| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (1:ℝ) 2)
    (contDiff_cut.continuous_deriv le_rfl).continuousOn
  refine ⟨M, (norm_nonneg _).trans (hM 1 (by norm_num)), fun t => ?_⟩
  by_cases h : t ∈ Set.Icc (1:ℝ) 2
  · exact hM t h
  · rw [deriv_cut_eq_zero (by rw [Set.mem_Icc, not_and_or, not_le, not_le] at h; exact h), abs_zero]
    exact (norm_nonneg _).trans (hM 1 (by norm_num))

/-- The distance `|x - y|` on `ℝ³ × ℝ³`. -/
def rad (p : E3 × E3) : ℝ := ‖p.1 - p.2‖

theorem rad_pos {p : E3 × E3} (h : p.1 ≠ p.2) : 0 < rad p := norm_pos_iff.2 (sub_ne_zero.2 h)

theorem contDiffAt_rad {p : E3 × E3} (h : p.1 ≠ p.2) : ContDiffAt ℝ 1 rad p :=
  (contDiffAt_fst.sub contDiffAt_snd).norm ℝ (sub_ne_zero.2 h)

theorem norm_fderiv_rad_le (p : E3 × E3) : ‖fderiv ℝ rad p‖ ≤ 2 := by
  have h : LipschitzWith 2 rad := LipschitzWith.of_dist_le_mul fun p q => by
    rw [Real.dist_eq, dist_eq_norm, Prod.norm_def]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have e : p.1 - p.2 - (q.1 - q.2) = (p.1 - q.1) - (p.2 - q.2) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h1 := le_max_left ‖(p - q).1‖ ‖(p - q).2‖
    have h2 := le_max_right ‖(p - q).1‖ ‖(p - q).2‖
    simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2 ⊢
    push_cast; linarith
  simpa using norm_fderiv_le_of_lipschitz ℝ h

/-- Product rule for a radial factor. -/
theorem radial_mul {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hk : DecayKernel k A) {p : E3 × E3}
    (hp : p.1 ≠ p.2) : ContDiffAt ℝ 1 (fun p => g (rad p) * k p) p ∧
      ‖fderiv ℝ (fun p => g (rad p) * k p) p‖ ≤
        A * rexp (-rad p) * ((rad p ^ 2)⁻¹ * |g (rad p)| + 2 * (rad p)⁻¹ * |deriv g (rad p)|) := by
  have c1 : ContDiffAt ℝ 1 (fun p => g (rad p)) p := hg.contDiffAt.comp p (contDiffAt_rad hp)
  refine ⟨c1.mul (hk.smooth p hp), ?_⟩
  have hr : HasFDerivAt (fun p => g (rad p)) (deriv g (rad p) • fderiv ℝ rad p) p :=
    (hg.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt p
      ((contDiffAt_rad hp).differentiableAt one_ne_zero).hasFDerivAt
  have hd := hr.mul ((hk.smooth p hp).differentiableAt one_ne_zero).hasFDerivAt
  rw [show fderiv ℝ (fun p => g (rad p) * k p) p = _ from hd.fderiv]
  have b0 : |k p| ≤ A * rexp (-rad p) * (rad p)⁻¹ := hk.le p hp
  have b1 : ‖fderiv ℝ k p‖ ≤ A * rexp (-rad p) * (rad p ^ 2)⁻¹ := hk.le' p hp
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  calc _ ≤ |g (rad p)| * (A * rexp (-rad p) * (rad p ^ 2)⁻¹) +
        A * rexp (-rad p) * (rad p)⁻¹ * (|deriv g (rad p)| * 2) := by
        have h0 : 0 ≤ A * rexp (-rad p) * (rad p)⁻¹ := (abs_nonneg _).trans b0
        gcongr
        exact norm_fderiv_rad_le p
    _ = _ := by ring

/-! ## The part near the diagonal -/

/-- The amplitude of the near part: `|x - y|² χ(|x - y|) k(x, y)`. -/
def nearAmp (k : E3 × E3 → ℝ) (p : E3 × E3) : ℝ := rad p ^ 2 * cut (rad p) * k p

theorem nearAmp_swap (k : E3 × E3 → ℝ) (x y : E3) :
    nearAmp (fun p => k p.swap) (x, y) = nearAmp k (y, x) := by
  simp [nearAmp, rad, norm_sub_rev]

theorem offDiag_nearAmp (hk : DecayKernel k A) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ t, |deriv cut t| ≤ M) :
    OffDiagAmplitude (fun x y => nearAmp k (x, y))
      (fun x y => (fderiv ℝ (nearAmp k) (x, y)).comp (ContinuousLinearMap.inl ℝ E3 E3))
      A (A * (5 + 4 * M)) 3 := by
  have hA := hk.A_nonneg
  have hg : ContDiff ℝ 1 fun t => t ^ 2 * cut t := (contDiff_id.pow 2).mul contDiff_cut
  have hc : ∀ p : E3 × E3, p.1 ≠ p.2 → ContDiffAt ℝ 1 (nearAmp k) p := fun p hp =>
    (radial_mul hg hk hp).1
  have h0 : ∀ p, |nearAmp k p| ≤ A * rad p := fun p => by
    by_cases hp : p.1 = p.2
    · simp [nearAmp, rad, hp]
    have hr := rad_pos hp
    have hb : |k p| ≤ A * rexp (-rad p) * (rad p)⁻¹ := hk.le p hp
    have he : rexp (-rad p) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [nearAmp, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (cut_mem _).1)]
    calc _ ≤ rad p ^ 2 * 1 * (A * 1 * (rad p)⁻¹) := by
          gcongr
          · exact (cut_mem _).2
          · exact hb.trans (by gcongr)
      _ = _ := by field_simp
  have hz : ∀ p : E3 × E3, 2 < rad p → nearAmp k p = 0 := fun p hp => by
    rw [nearAmp, cut_eq_zero hp.le]; ring
  refine ⟨by norm_num, hA, by positivity, ?_, fun v => ?_, fun x y hxy => ?_, fun x y => h0 (x, y),
    fun x y hxy => ?_, fun x y hr => ?_⟩
  · have hU : IsOpen {p : E3 × E3 | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
    classical
    have h2 := ContinuousOn.measurable_piecewise (f := nearAmp k) (g := fun _ => (0 : ℝ))
      (fun p hp => (hc p hp).continuousAt.continuousWithinAt) continuousOn_const hU.measurableSet
    have e : {p : E3 × E3 | p.1 ≠ p.2}.piecewise (nearAmp k) (fun _ => (0 : ℝ)) = nearAmp k := by
      funext p
      by_cases hp : p.1 = p.2
      · rw [Set.piecewise_eq_of_notMem _ _ _ (by simpa using hp)]
        simp [nearAmp, rad, hp]
      · exact Set.piecewise_eq_of_mem _ _ _ hp
    rwa [e] at h2
  · simp only [ContinuousLinearMap.comp_apply]
    exact measurable_fderiv_apply_const ℝ _ _
  · exact HasFDerivAt.comp (g := nearAmp k) (f := fun e : E3 => (e, y)) x
      ((hc (x, y) hxy).differentiableAt one_ne_zero).hasFDerivAt (hasFDerivAt_prodMk_left x y)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_inl_le_one ℝ E3 E3)).trans ?_
    refine (radial_mul hg hk (p := (x, y)) hxy).2.trans ?_
    have hr := rad_pos (p := (x, y)) hxy
    set r := rad (x, y)
    have hd : deriv (fun t : ℝ => t ^ 2 * cut t) r = 2 * r * cut r + r ^ 2 * deriv cut r := by
      have h := (hasDerivAt_pow 2 r).mul
        (contDiff_cut.differentiable one_ne_zero r).hasDerivAt
      have e : deriv (fun t : ℝ => t ^ 2 * cut t) r = _ := h.deriv
      rw [e]; norm_num
    have h2 : r * |deriv cut r| ≤ 2 * M := by
      by_cases h : r ≤ 2
      · exact mul_le_mul h (hM r) (abs_nonneg _) (by norm_num)
      · rw [deriv_cut_eq_zero (Or.inr (not_le.1 h)), abs_zero, mul_zero]; positivity
    have c0 := (cut_mem r).1
    have c1 := (cut_mem r).2
    have he : rexp (-r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hd' : |deriv (fun t : ℝ => t ^ 2 * cut t) r| ≤ r * (2 + 2 * M) := by
      rw [hd]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg (sq_nonneg r)]
      nlinarith [mul_le_mul_of_nonneg_left h2 hr.le, mul_le_mul_of_nonneg_left c1 hr.le]
    calc _ ≤ A * 1 * ((r ^ 2)⁻¹ * (r ^ 2 * 1) + 2 * r⁻¹ * (r * (2 + 2 * M))) := by
          gcongr
          rw [abs_of_nonneg (by positivity)]
          gcongr
      _ = _ := by field_simp; ring
  · have hr' : 2 < rad (x, y) := by
      have : (3:ℝ) ≤ rad (x, y) := hr
      linarith
    refine ⟨hz _ hr', ?_⟩
    have hev : nearAmp k =ᶠ[𝓝 (x, y)] fun _ => 0 := by
      have : ∀ᶠ p : E3 × E3 in 𝓝 (x, y), 2 < rad p :=
        (by unfold rad; fun_prop : Continuous rad).continuousAt.eventually (lt_mem_nhds hr')
      filter_upwards [this] with p hp using hz p hp
    rw [hev.fderiv_eq]; simp

/-! ## The part away from the diagonal -/

/-- The far part `(1 - χ(|x - y|)) k(x, y)`. -/
def farKer (k : E3 × E3 → ℝ) (p : E3 × E3) : ℝ := (1 - cut (rad p)) * k p

theorem farKer_swap (k : E3 × E3 → ℝ) (x y : E3) :
    farKer (fun p => k p.swap) (x, y) = farKer k (y, x) := by
  simp [farKer, rad, norm_sub_rev]

theorem farKer_eq_zero (k : E3 × E3 → ℝ) {p : E3 × E3} (hp : rad p ≤ 1) : farKer k p = 0 := by
  rw [farKer, cut_eq_one hp]; ring

theorem integrable_exp_neg_norm : Integrable fun z : E3 => rexp (-‖z‖) := by
  have h := (integrable_one_add_norm (E := E3) (μ := volume) (r := 4)
    (by rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num)).const_mul (24 * rexp 1)
  refine h.mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
  have hz := norm_nonneg z
  have e : (1 + ‖z‖) ^ (-4 : ℝ) = ((1 + ‖z‖) ^ 4)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]; norm_cast
  have h1 : (1 + ‖z‖) ^ 4 / 24 ≤ rexp (1 + ‖z‖) := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (1 + ‖z‖) (by positivity) 4
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), e, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  have h2 : rexp (-‖z‖) * rexp (1 + ‖z‖) = rexp 1 := by rw [← Real.exp_add]; ring_nf
  nlinarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-‖z‖)).le]

theorem smooth_farKer (hk : DecayKernel k A) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ t, |deriv cut t| ≤ M) :
    SmoothKernel (fun x y => farKer k (x, y))
      (fun x y => (fderiv ℝ (farKer k) (x, y)).comp (ContinuousLinearMap.inl ℝ E3 E3))
      (fun z => A * rexp (-‖z‖)) (fun z => A * (1 + 2 * M) * rexp (-‖z‖)) := by
  have hA := hk.A_nonneg
  have hcr : Continuous rad := by unfold rad; fun_prop
  have hg : ContDiff ℝ 1 fun t => 1 - cut t := contDiff_const.sub contDiff_cut
  have hnear : ∀ p : E3 × E3, rad p < 1 → farKer k =ᶠ[𝓝 p] fun _ => 0 := fun p hp => by
    filter_upwards [hcr.continuousAt.eventually (gt_mem_nhds hp)] with q hq
      using farKer_eq_zero k (le_of_lt hq)
  have hc : ContDiff ℝ 1 (farKer k) := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p.1 = p.2
    · exact contDiffAt_const.congr_of_eventuallyEq (hnear p (by simp [rad, hp]))
    · exact (radial_mul hg hk hp).1
  refine ⟨hc.continuous.measurable, fun v => ?_, fun x y => ?_, integrable_exp_neg_norm.const_mul _,
    integrable_exp_neg_norm.const_mul _, fun x y => ?_, fun x y => ?_⟩
  · simp only [ContinuousLinearMap.comp_apply]
    exact measurable_fderiv_apply_const ℝ _ _
  · exact HasFDerivAt.comp (g := farKer k) (f := fun e : E3 => (e, y)) x
      (hc.differentiable one_ne_zero (x, y)).hasFDerivAt (hasFDerivAt_prodMk_left x y)
  · change |farKer k (x, y)| ≤ A * rexp (-rad (x, y))
    by_cases h : rad (x, y) ≤ 1
    · rw [farKer_eq_zero k h, abs_zero]; positivity
    have hr : 1 < rad (x, y) := not_le.1 h
    have hp : x ≠ y := fun e => by simp [rad, e] at hr; linarith
    have hb : |k (x, y)| ≤ A * rexp (-rad (x, y)) * (rad (x, y))⁻¹ := hk.le (x, y) hp
    rw [farKer, abs_mul, abs_of_nonneg (sub_nonneg.2 (cut_mem _).2)]
    calc _ ≤ 1 * (A * rexp (-rad (x, y)) * 1) := by
          gcongr
          · linarith [(cut_mem (rad (x, y))).1]
          · exact hb.trans (by gcongr; exact inv_le_one_of_one_le₀ hr.le)
      _ = _ := by ring
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_inl_le_one ℝ E3 E3)).trans ?_
    change _ ≤ A * (1 + 2 * M) * rexp (-rad (x, y))
    rcases lt_or_ge (rad (x, y)) 1 with h | hr
    · rw [(hnear _ h).fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero]; positivity
    have hp : x ≠ y := fun e => by simp [rad, e] at hr; linarith
    refine (radial_mul hg hk (p := (x, y)) hp).2.trans ?_
    set r := rad (x, y)
    have hd : deriv (fun t => 1 - cut t) r = -deriv cut r := by simp
    rw [hd, abs_neg, abs_of_nonneg (sub_nonneg.2 (cut_mem _).2)]
    calc _ ≤ A * rexp (-r) * (1 * 1 + 2 * 1 * M) := by
          have a0 := sub_nonneg.2 (cut_mem r).2
          have a1 : 1 - cut r ≤ 1 := by linarith [(cut_mem r).1]
          have a2 := inv_le_one_of_one_le₀ hr
          have a3 := inv_le_one_of_one_le₀ (one_le_pow₀ (n := 2) hr)
          have a4 := hM r
          gcongr
      _ = _ := by ring

/-! ## The form bound -/

/-- The kernel is the sum of the two parts off the diagonal. -/
theorem split_eq (k : E3 × E3 → ℝ) {p : E3 × E3} (hp : p.1 ≠ p.2) :
    k p = kerE (fun x y => nearAmp k (x, y)) 0 p.1 p.2 + farKer k p := by
  have hr := (rad_pos hp).ne'
  rw [kerE, farKer, nearAmp, show ‖p.1 - p.2‖ = rad p from rfl]
  field_simp
  ring

theorem ae_ne : ∀ᵐ p : E3 × E3 ∂(volume.prod volume), p.1 ≠ p.2 := by
  have h : MeasurableSet {p : E3 × E3 | p.1 ≠ p.2} :=
    (isOpen_ne_fun continuous_fst continuous_snd).measurableSet
  rw [Measure.ae_prod_iff_ae_ae h]
  refine Eventually.of_forall fun x => ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) x)] with y hy
  exact fun e => hy (by simpa using e.symm)

/-- The form of the kernel on `L²`: integrability and the splitting into two operators. -/
theorem form_split (hk : DecayKernel k A) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ t, |deriv cut t| ≤ M)
    (u w : L2) :
    Integrable (formFun (fun x y => k (x, y)) u w) (volume.prod volume) ∧
      ∫ p, formFun (fun x y => k (x, y)) u w p ∂(volume.prod volume) =
        ⟪(offDiag_nearAmp hk hM0 hM).op u, w⟫ + ⟪(smooth_farKer hk hM0 hM).op u, w⟫ := by
  have i1 := ((offDiag_nearAmp hk hM0 hM).schur.form_bound u w).1
  have i2 := ((smooth_farKer hk hM0 hM).schur.form_bound u w).1
  have e : formFun (fun x y => k (x, y)) u w =ᵐ[volume.prod volume] fun p =>
      formFun (kerE (fun x y => nearAmp k (x, y)) 0) u w p +
        formFun (fun x y => farKer k (x, y)) u w p := by
    filter_upwards [ae_ne] with p hp
    simp only [formFun]
    rw [show k (p.1, p.2) = _ from split_eq k hp]
    push_cast; ring
  refine ⟨(i1.add i2).congr e.symm, ?_⟩
  rw [integral_congr_ae e, integral_add i1 i2, OffDiagAmplitude.op, SmoothKernel.op,
    SchurKernel.inner_op, SchurKernel.inner_op]

theorem norm_le_of_parts {x y : ℂ} {B : ℝ} (h1 : ‖conj (2⁻¹ : ℂ) * (x + y)‖ ≤ B)
    (h2 : ‖conj (Complex.I / 2 : ℂ) * (x - y)‖ ≤ B) : ‖x‖ ≤ 2 * B := by
  have a1 : ‖conj (2⁻¹ : ℂ)‖ = 2⁻¹ := by rw [Complex.norm_conj]; simp
  have a2 : ‖conj (Complex.I / 2 : ℂ)‖ = 2⁻¹ := by rw [Complex.norm_conj]; simp
  rw [norm_mul, a1] at h1
  rw [norm_mul, a2] at h2
  have : ‖(2 : ℂ) * x‖ ≤ ‖x + y‖ + ‖x - y‖ := by
    rw [show (2 : ℂ) * x = (x + y) + (x - y) by ring]; exact norm_add_le _ _
  rw [norm_mul, Complex.norm_ofNat] at this
  linarith

section Halves

variable {H : Type*} [NormedAddCommGroup H]

theorem norm_half_add_le [NormedSpace ℂ H] {x y : H} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    ‖(2⁻¹ : ℂ) • (x + y)‖ ≤ B := by
  rw [norm_smul, show ‖(2⁻¹ : ℂ)‖ = 2⁻¹ by simp]
  linarith [norm_add_le x y]

theorem norm_half_sub_le [NormedSpace ℂ H] {x y : H} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    ‖(Complex.I / 2 : ℂ) • (x - y)‖ ≤ B := by
  rw [norm_smul, show ‖(Complex.I / 2 : ℂ)‖ = 2⁻¹ by simp]
  linarith [norm_sub_le x y]

variable [InnerProductSpace ℂ H] (T T' : H →ₗ[ℂ] H) (hT : ∀ u v, ⟪T u, v⟫ = ⟪u, T' v⟫)
  (hT' : ∀ u v, ⟪T' u, v⟫ = ⟪u, T v⟫)
include hT hT'

theorem symm_half_add (u v : H) :
    ⟪((2⁻¹ : ℂ) • (T + T')) u, v⟫ = ⟪u, ((2⁻¹ : ℂ) • (T + T')) v⟫ := by
  simp only [LinearMap.smul_apply, LinearMap.add_apply, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, hT, hT', map_inv₀, Complex.conj_ofNat]
  ring

theorem symm_half_sub (u v : H) :
    ⟪((Complex.I / 2 : ℂ) • (T - T')) u, v⟫ = ⟪u, ((Complex.I / 2 : ℂ) • (T - T')) v⟫ := by
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_right, hT, hT', map_div₀, Complex.conj_I, Complex.conj_ofNat]
  ring

omit hT hT' in
/-- Polarization, with the factor `4` on the left. -/
theorem four_mul_inner_map (u w : H) : (4 : ℂ) * ⟪T u, w⟫ =
    ⟪T (w + (1 : ℂ) • u), w + (1 : ℂ) • u⟫ - ⟪T (w + (-1 : ℂ) • u), w + (-1 : ℂ) • u⟫ +
      Complex.I * ⟪T (w + Complex.I • u), w + Complex.I • u⟫ -
      Complex.I * ⟪T (w + (-Complex.I) • u), w + (-Complex.I) • u⟫ := by
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, map_neg, map_one, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

omit hT hT' in
/-- A form bounded on the diagonal by `K q`, with `q` a quadratic size, is bounded for two
vectors. -/
theorem norm_inner_map_le_of_quad {q : H → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hq : ∀ v, ‖⟪T v, v⟫‖ ≤ K * q v)
    (hadd : ∀ (w u : H) (a : ℂ), ‖a‖ = 1 → q (w + a • u) ≤ 2 * (q w + q u)) (u w : H) :
    ‖⟪T u, w⟫‖ ≤ 2 * K * (q u + q w) := by
  have hb : ∀ a : ℂ, ‖a‖ = 1 → ‖⟪T (w + a • u), w + a • u⟫‖ ≤ K * (2 * (q w + q u)) :=
    fun a ha => (hq _).trans (mul_le_mul_of_nonneg_left (hadd w u a ha) hK)
  have b1 := hb 1 (by simp)
  have b2 := hb (-1) (by simp)
  have b3 := hb Complex.I (by simp)
  have b4 := hb (-Complex.I) (by simp)
  have p := congrArg norm (four_mul_inner_map T u w)
  rw [norm_mul, Complex.norm_ofNat] at p
  generalize ⟪T (w + (1 : ℂ) • u), w + (1 : ℂ) • u⟫ = z1 at b1 p
  generalize ⟪T (w + (-1 : ℂ) • u), w + (-1 : ℂ) • u⟫ = z2 at b2 p
  generalize ⟪T (w + Complex.I • u), w + Complex.I • u⟫ = z3 at b3 p
  generalize ⟪T (w + (-Complex.I) • u), w + (-Complex.I) • u⟫ = z4 at b4 p
  have n1 := norm_sub_le (z1 - z2 + Complex.I * z3) (Complex.I * z4)
  have n2 := norm_add_le (z1 - z2) (Complex.I * z3)
  have n3 := norm_sub_le z1 z2
  rw [norm_mul, Complex.norm_I, one_mul] at n1 n2
  linarith

end Halves

/-- An operator and its transpose, both `L² → H¹` in the weak sense, have a form bounded by the
`H^{-1/2}` norm: the bound for symmetric operators, applied to `(T + Tᵗ)/2` and `i(T - Tᵗ)/2`. -/
theorem norm_inner_le_of_transpose {lam : ℝ} (hlam : 0 < lam) (T T' : L2 →ₗ[ℂ] L2)
    (hT : ∀ u v, ⟪T u, v⟫ = ⟪u, T' v⟫) {K₀ K₁ : ℝ} (hK₁ : 0 ≤ K₁)
    (h0 : ∀ u, ‖T u‖ ≤ K₀ * ‖u‖) (h0' : ∀ u, ‖T' u‖ ≤ K₀ * ‖u‖)
    (h1 : ∀ j (u : L2) (φ : 𝓢(E3, ℂ)),
      ‖⟪(∂_{ej j} φ).toLp 2, T u⟫‖ ≤ K₁ * ‖u‖ * ‖φ.toLp 2‖)
    (h1' : ∀ j (u : L2) (φ : 𝓢(E3, ℂ)),
      ‖⟪(∂_{ej j} φ).toLp 2, T' u⟫‖ ≤ K₁ * ‖u‖ * ‖φ.toLp 2‖) (f : 𝓢(E3, ℂ)) :
    ‖⟪T (f.toLp 2), f.toLp 2⟫‖ ≤ 2 * (√(lam * K₀ ^ 2 + 3 * K₁ ^ 2 / 4) *
      ∫ ξ, ‖FourierTransform.fourier (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ) := by
  have hT' : ∀ u v, ⟪T' u, v⟫ = ⟪u, T v⟫ := fun u v => by
    rw [← inner_conj_symm, ← hT, inner_conj_symm]
  have bS := norm_inner_le_halfSobolev_of_weak hlam ((2⁻¹ : ℂ) • (T + T'))
    (symm_half_add T T' hT hT') (C₀ := K₀) hK₁
    (fun u => by
      rw [LinearMap.smul_apply, LinearMap.add_apply]
      exact norm_half_add_le (h0 u) (h0' u))
    (fun j u φ => by
      rw [LinearMap.smul_apply, LinearMap.add_apply, inner_smul_right, inner_add_right]
      exact norm_half_add_le (h1 j u φ) (h1' j u φ)) f
  have bA := norm_inner_le_halfSobolev_of_weak hlam ((Complex.I / 2 : ℂ) • (T - T'))
    (symm_half_sub T T' hT hT') (C₀ := K₀) hK₁
    (fun u => by
      rw [LinearMap.smul_apply, LinearMap.sub_apply]
      exact norm_half_sub_le (h0 u) (h0' u))
    (fun j u φ => by
      rw [LinearMap.smul_apply, LinearMap.sub_apply, inner_smul_right, inner_sub_right]
      exact norm_half_sub_le (h1 j u φ) (h1' j u φ)) f
  generalize f.toLp 2 = v at bS bA ⊢
  rw [LinearMap.smul_apply, LinearMap.add_apply, inner_smul_left, inner_add_left] at bS
  rw [LinearMap.smul_apply, LinearMap.sub_apply, inner_smul_left, inner_sub_left] at bA
  exact norm_le_of_parts bS bA

/-- **The bound for Schwartz functions.** -/
theorem exists_schwartz_bound {lam : ℝ} (hlam : 0 < lam) : ∃ C : ℝ, 0 < C ∧
    ∀ (k : E3 × E3 → ℝ) (A : ℝ), DecayKernel k A → ∀ f : 𝓢(E3, ℂ),
      ‖∫ p, formFun (fun x y => k (x, y)) (f.toLp 2) (f.toLp 2) p ∂(volume.prod volume)‖ ≤
        C * A * ∫ ξ, ‖FourierTransform.fourier (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ := by
  obtain ⟨M, hM0, hM⟩ := exists_deriv_cut_bound
  set I := ∫ z : E3, rexp (-‖z‖) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => (Real.exp_pos _).le
  set K₀ := 4 * π * 3 ^ 2 + I
  set K₁ := 4 * π * 3 * (5 + 4 * M + 2) + (1 + 2 * M) * I
  have hK₁ : 0 < K₁ := by positivity
  refine ⟨2 * √(lam * K₀ ^ 2 + 3 * K₁ ^ 2 / 4), by positivity, fun k A hk f => ?_⟩
  have hA := hk.A_nonneg
  have h2 := offDiag_nearAmp hk.swap hM0 hM
  simp only [nearAmp_swap] at h2
  have s2 := smooth_farKer hk.swap hM0 hM
  simp only [farKer_swap] at s2
  have h1 := offDiag_nearAmp hk hM0 hM
  have s1 := smooth_farKer hk hM0 hM
  have i0 : ∫ z : E3, A * rexp (-‖z‖) = A * I := integral_const_mul _ _
  have i1 : ∫ z : E3, A * (1 + 2 * M) * rexp (-‖z‖) = A * (1 + 2 * M) * I := integral_const_mul _ _
  have key := norm_inner_le_of_transpose hlam (h1.op + s1.op).toLinearMap
    (h2.op + s2.op).toLinearMap (K₀ := A * K₀) (K₁ := A * K₁) (fun u v => by
      simp only [ContinuousLinearMap.coe_coe, add_apply, inner_add_left,
        inner_add_right]
      rw [h1.inner_op_transpose h2, s1.inner_op_transpose s2]) (by positivity)
    (fun u => (norm_add_le _ _).trans ((add_le_add (h1.norm_op_le u) (s1.norm_op_le u)).trans_eq
      (by rw [i0]; ring)))
    (fun u => (norm_add_le _ _).trans ((add_le_add (h2.norm_op_le u) (s2.norm_op_le u)).trans_eq
      (by rw [i0]; ring)))
    (fun j u φ => by
      simp only [ContinuousLinearMap.coe_coe, add_apply, inner_add_right]
      refine (norm_add_le _ _).trans ((add_le_add (h1.weak_bound (ej j) u φ)
        (s1.weak_bound (ej j) u φ)).trans_eq ?_)
      rw [i1, show ‖ej j‖ = 1 by simp [ej]]; ring)
    (fun j u φ => by
      simp only [ContinuousLinearMap.coe_coe, add_apply, inner_add_right]
      refine (norm_add_le _ _).trans ((add_le_add (h2.weak_bound (ej j) u φ)
        (s2.weak_bound (ej j) u φ)).trans_eq ?_)
      rw [i1, show ‖ej j‖ = 1 by simp [ej]]; ring) f
  have e1 : √(lam * (A * K₀) ^ 2 + 3 * (A * K₁) ^ 2 / 4) =
      A * √(lam * K₀ ^ 2 + 3 * K₁ ^ 2 / 4) := by
    rw [← Real.sqrt_sq hA, ← Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA]; congr 1; ring
  rw [e1] at key
  rw [(form_split hk hM0 hM _ _).2, ← inner_add_left]
  refine key.trans_eq ?_
  ring

theorem invHalf_bound {lam : ℝ} (hlam : 0 < lam) (ξ : E3) :
    |(√(halfWeight lam ξ))⁻¹| ≤ (√(√lam))⁻¹ := by
  rw [abs_of_nonneg (by positivity)]
  have := Real.sqrt_pos.2 (Real.sqrt_pos.2 hlam)
  gcongr
  exact sqrt_le_halfWeight ξ

theorem measurable_invHalf (lam : ℝ) : Measurable fun ξ : E3 => (√(halfWeight lam ξ))⁻¹ :=
  ((measurable_halfWeight lam).sqrt).inv

/-- The `H^{-1/2}` form is the squared norm of a bounded multiplier of the Fourier transform. -/
theorem halfForm_eq {lam : ℝ} (hlam : 0 < lam) (u : L2) :
    ∫ ξ, ‖(𝓕₂ u : L2) ξ‖ ^ 2 / halfWeight lam ξ =
      ‖mulOp (measurable_invHalf lam) (invHalf_bound hlam) (𝓕₂ u)‖ ^ 2 := by
  rw [norm_mulOp_sq]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have h0 : 0 ≤ halfWeight lam ξ := Real.sqrt_nonneg _
  simp only
  rw [inv_pow, Real.sq_sqrt h0]; ring

/-- The `H^{-1/2}` form is continuous on `L²`. -/
theorem continuous_halfForm {lam : ℝ} (hlam : 0 < lam) :
    Continuous fun u : L2 => ∫ ξ, ‖(𝓕₂ u : L2) ξ‖ ^ 2 / halfWeight lam ξ := by
  simp only [halfForm_eq hlam]
  have hc : Continuous (mulOp (measurable_invHalf lam) (invHalf_bound hlam)) := by
    refine (LinearMap.mkContinuous _ (√(√lam))⁻¹ fun f => ?_).continuous
    refine le_of_sq_le_sq ?_ (by positivity)
    change ‖mulOp (measurable_invHalf lam) (invHalf_bound hlam) f‖ ^ 2 ≤ _
    rw [norm_mulOp_sq, mul_pow, norm_sq_L2, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
      ((integrable_norm_sq_L2 f).const_mul _) (Eventually.of_forall fun ξ => ?_)
    have := invHalf_bound hlam ξ
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) ((le_abs_self _).trans this) 2) (by positivity)
  exact (hc.comp (𝓕₂).continuous).norm.pow 2

/-- **The bound on `L²`.** -/
theorem exists_L2_bound {lam : ℝ} (hlam : 0 < lam) : ∃ C : ℝ, 0 < C ∧
    ∀ (k : E3 × E3 → ℝ) (A : ℝ), DecayKernel k A → ∀ u : L2,
      ‖∫ p, formFun (fun x y => k (x, y)) u u p ∂(volume.prod volume)‖ ≤
        C * A * ∫ ξ, ‖(𝓕₂ u : L2) ξ‖ ^ 2 / halfWeight lam ξ := by
  obtain ⟨C, hC, hS⟩ := exists_schwartz_bound hlam
  obtain ⟨M, hM0, hM⟩ := exists_deriv_cut_bound
  refine ⟨C, hC, fun k A hk u => ?_⟩
  refine (SchwartzMap.denseRange_toLpCLM (E := E3) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top).induction_on (p := fun u : L2 =>
      ‖∫ p, formFun (fun x y => k (x, y)) u u p ∂(volume.prod volume)‖ ≤
        C * A * ∫ ξ, ‖(𝓕₂ u : L2) ξ‖ ^ 2 / halfWeight lam ξ) u ?_ fun f => ?_
  · refine isClosed_le ?_ (continuous_const.mul (continuous_halfForm hlam))
    simp only [(form_split hk hM0 hM _ _).2]
    exact (((ContinuousLinearMap.continuous _).inner continuous_id).add
      ((ContinuousLinearMap.continuous _).inner continuous_id)).norm
  · refine (hS k A hk f).trans_eq ?_
    congr 1
    have e : (𝓕₂ (f.toLp 2) : L2) = (FourierTransform.fourier f).toLp 2 :=
      SchwartzMap.toLp_fourier_eq f
    refine integral_congr_ae ?_
    filter_upwards [(FourierTransform.fourier f).coeFn_toLp 2 volume] with ξ hξ
    rw [SchwartzMap.toLpCLM_apply, e, hξ, SchwartzMap.fourier_coe]

/-- The parallelogram bound for the `H^{-1/2}` form. -/
theorem halfForm_add_le {lam : ℝ} (hlam : 0 < lam) (u w : Lp (α := E3) ℂ 2 volume) (a : ℂ)
    (ha : ‖a‖ = 1) {q : L2 → ℝ}
    (hq : q = fun v => ∫ ξ, ‖(𝓕₂ v : L2) ξ‖ ^ 2 / halfWeight lam ξ) :
    q (u + a • w) ≤ 2 * (q u + q w) := by
  have key : ∀ x y : Lp (α := E3) ℂ 2 volume, ‖x + a • y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
    fun x y => by
      have h := norm_add_le x (a • y)
      rw [norm_smul, ha, one_mul] at h
      nlinarith [norm_nonneg (x + a • y), sq_nonneg (‖x‖ - ‖y‖)]
  have e : ∀ v, q v = ‖mulOp (measurable_invHalf lam) (invHalf_bound hlam) (𝓕₂ v)‖ ^ 2 :=
    fun v => by rw [hq]; exact halfForm_eq hlam v
  rw [e, e, e, map_add, map_smul, map_add, map_smul]
  exact key _ _

/-- The form of a `DecayKernel` is the form of a linear operator on `L²`. -/
theorem exists_form_op (hk : DecayKernel k A) : ∃ T : L2 →ₗ[ℂ] L2, ∀ u w : L2,
    Integrable (formFun (fun x y => k (x, y)) u w) (volume.prod volume) ∧
      ∫ p, formFun (fun x y => k (x, y)) u w p ∂(volume.prod volume) = ⟪T u, w⟫ := by
  obtain ⟨M, hM0, hM⟩ := exists_deriv_cut_bound
  refine ⟨((offDiag_nearAmp hk hM0 hM).op + (smooth_farKer hk hM0 hM).op).toLinearMap,
    fun u w => ⟨(form_split hk hM0 hM u w).1, ?_⟩⟩
  rw [(form_split hk hM0 hM u w).2, ← inner_add_left]
  rfl

/-- **The bound on `L²` for two functions**, by polarization. -/
theorem exists_L2_bilin_bound {lam : ℝ} (hlam : 0 < lam) : ∃ C : ℝ, 0 < C ∧
    ∀ (k : E3 × E3 → ℝ) (A : ℝ), DecayKernel k A → ∀ u w : L2,
      Integrable (formFun (fun x y => k (x, y)) u w) (volume.prod volume) ∧
      ‖∫ p, formFun (fun x y => k (x, y)) u w p ∂(volume.prod volume)‖ ≤
        C * A * ((∫ ξ, ‖(𝓕₂ u : L2) ξ‖ ^ 2 / halfWeight lam ξ) +
          ∫ ξ, ‖(𝓕₂ w : L2) ξ‖ ^ 2 / halfWeight lam ξ) := by
  obtain ⟨C, hC, hS⟩ := exists_L2_bound hlam
  refine ⟨2 * C, by positivity, fun k A hk u w => ?_⟩
  have hA := hk.A_nonneg
  obtain ⟨T, hT⟩ := exists_form_op hk
  refine ⟨(hT u w).1, ?_⟩
  rw [(hT u w).2, mul_assoc 2 C A]
  have hq : ∀ v : L2, ‖⟪T v, v⟫‖ ≤ C * A * ∫ ξ, ‖(𝓕₂ v : L2) ξ‖ ^ 2 / halfWeight lam ξ :=
    fun v => by rw [← (hT v v).2]; exact hS k A hk v
  obtain ⟨q, hq'⟩ : ∃ q : L2 → ℝ, q = fun v => ∫ ξ, ‖(𝓕₂ v : L2) ξ‖ ^ 2 / halfWeight lam ξ :=
    ⟨_, rfl⟩
  have hv : ∀ v, ∫ ξ, ‖(𝓕₂ v : L2) ξ‖ ^ 2 / halfWeight lam ξ = q v := fun v => by rw [hq']
  simp only [hv] at hq ⊢
  exact norm_inner_map_le_of_quad T (by positivity) hq
    (fun u w a ha => halfForm_add_le hlam u w a ha hq') u w

/-- The squared `H^{-1/2}` norm of a real function. -/
noncomputable def halfNorm (lam : ℝ) (u : E3 → ℝ) : ℝ :=
  ∫ ξ, ‖FourierTransform.fourier (fun x => (u x : ℂ)) ξ‖ ^ 2 / √(lam + π ^ 2 * ‖ξ‖ ^ 2)

/-- **The bound for two real functions in `L¹ ∩ L²`.** -/
theorem exists_real_form_bound {lam : ℝ} (hlam : 0 < lam) : ∃ C : ℝ, 0 < C ∧
    ∀ (k : E3 × E3 → ℝ) (A : ℝ), DecayKernel k A → ∀ u v : E3 → ℝ, Integrable u → MemLp u 2 →
      Integrable v → MemLp v 2 →
      Integrable (fun p : E3 × E3 => k p * (u p.1 * v p.2)) ∧
      |∫ p : E3 × E3, k p * (u p.1 * v p.2)| ≤ C * A * (halfNorm lam u + halfNorm lam v) := by
  obtain ⟨C, hC, hS⟩ := exists_L2_bilin_bound hlam
  refine ⟨C, hC, fun k A hk u v h1 h2 g1 g2 => ?_⟩
  have h2' : MemLp (fun x => (u x : ℂ)) 2 := h2.ofReal
  have g2' : MemLp (fun x => (v x : ℂ)) 2 := g2.ofReal
  have e : formFun (fun x y => k (x, y)) (g2'.toLp _) (h2'.toLp _) =ᵐ[volume.prod volume]
      fun p : E3 × E3 => ((k p * (u p.1 * v p.2) : ℝ) : ℂ) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h2'.coeFn_toLp,
      Measure.quasiMeasurePreserving_snd.ae g2'.coeFn_toLp] with p hp hq
    simp only [formFun, hp, hq, Complex.conj_ofReal]
    push_cast; ring
  obtain ⟨i, b⟩ := hS k A hk (g2'.toLp _) (h2'.toLp _)
  have hN : ∀ {f : E3 → ℝ} (i1 : Integrable f) (i2 : MemLp (fun x => (f x : ℂ)) 2),
      ∫ ξ, ‖(𝓕₂ (i2.toLp _) : L2) ξ‖ ^ 2 / halfWeight lam ξ = halfNorm lam f := fun {f} i1 i2 => by
    refine integral_congr_ae ?_
    filter_upwards [fourier_toLp_ae_eq (f := fun x => (f x : ℂ)) i1.ofReal i2] with ξ hξ
    rw [halfWeight, ← hξ]
    rfl
  rw [integral_congr_ae e, integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs,
    hN h1, hN g1, add_comm (halfNorm lam v)] at b
  refine ⟨?_, by rwa [Measure.volume_eq_prod]⟩
  rw [Measure.volume_eq_prod]
  simpa using (i.congr e).re

/-! ## Any exponential rate -/

/-- `|k(x, y)| ≤ A e^{-c|x-y|} / |x-y|` and `|∇k(x, y)| ≤ A e^{-c|x-y|} / |x-y|²`. -/
structure RateKernel (c : ℝ) (k : E3 × E3 → ℝ) (A : ℝ) : Prop where
  A_nonneg : 0 ≤ A
  smooth : ∀ p, p.1 ≠ p.2 → ContDiffAt ℝ 1 k p
  le : ∀ p, p.1 ≠ p.2 → |k p| ≤ A * rexp (-(c * ‖p.1 - p.2‖)) * ‖p.1 - p.2‖⁻¹
  le' : ∀ p, p.1 ≠ p.2 → ‖fderiv ℝ k p‖ ≤ A * rexp (-(c * ‖p.1 - p.2‖)) * (‖p.1 - p.2‖ ^ 2)⁻¹

/-- Dilation by `c` brings a kernel of rate `c` to rate `1`. -/
theorem RateKernel.dilate {c : ℝ} (hc : 0 < c) (hk : RateKernel c k A) :
    DecayKernel (fun p => k (c⁻¹ • p)) (c * A) := by
  have hA := hk.A_nonneg
  have hne : ∀ p : E3 × E3, p.1 ≠ p.2 → (c⁻¹ • p).1 ≠ (c⁻¹ • p).2 := fun p hp h =>
    hp (smul_right_injective E3 (inv_ne_zero hc.ne') h)
  have hn : ∀ p : E3 × E3, ‖(c⁻¹ • p).1 - (c⁻¹ • p).2‖ = c⁻¹ * ‖p.1 - p.2‖ := fun p => by
    rw [Prod.smul_fst, Prod.smul_snd, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hcc : ∀ x : ℝ, c * (c⁻¹ * x) = x := fun x => by field_simp
  refine ⟨by positivity, fun p hp => (hk.smooth _ (hne p hp)).comp p
    (contDiff_const_smul c⁻¹).contDiffAt, fun p hp => ?_, fun p hp => ?_⟩
  · refine (hk.le _ (hne p hp)).trans_eq ?_
    rw [hn, hcc, mul_inv, inv_inv]; ring
  · have hd := ((hk.smooth _ (hne p hp)).differentiableAt one_ne_zero).hasFDerivAt.comp p
      ((hasFDerivAt_id p).const_smul c⁻¹)
    have hd' : fderiv ℝ (fun p => k (c⁻¹ • p)) p = _ := hd.fderiv
    rw [hd', ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (hk.le' _ (hne p hp)) (by positivity)).trans_eq ?_
    rw [hn, hcc]
    field_simp

theorem halfNorm_dilate {c : ℝ} (hc : 0 < c) (lam : ℝ) (u : E3 → ℝ) :
    halfNorm (lam / c ^ 2) (fun x => u (c⁻¹ • x)) = c ^ 4 * halfNorm lam u := by
  have hF : ∀ ξ : E3, FourierTransform.fourier (fun x : E3 => ((u (c⁻¹ • x) : ℝ) : ℂ)) ξ =
      ((c ^ 3 : ℝ) : ℂ) * FourierTransform.fourier (fun x => (u x : ℂ)) (c • ξ) := fun ξ => by
    rw [Real.fourier_eq, Real.fourier_eq]
    have := Measure.integral_comp_smul (volume : Measure E3)
      (fun v => Real.fourierChar (-inner ℝ v (c • ξ)) • (u v : ℂ)) c⁻¹
    have e : ∀ v : E3, inner ℝ (c⁻¹ • v) (c • ξ) = inner ℝ v ξ := fun v => by
      rw [inner_smul_left, inner_smul_right]; simp; field_simp
    simp only [e] at this
    rw [this, finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (by positivity),
      Complex.real_smul]
  have key := Measure.integral_comp_smul (volume : Measure E3) (fun η => ‖FourierTransform.fourier
    (fun x => (u x : ℂ)) η‖ ^ 2 / √(lam + π ^ 2 * ‖η‖ ^ 2)) c
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul] at key
  have e2 : c ^ 4 * halfNorm lam u = c ^ 7 * ((c ^ 3)⁻¹ * halfNorm lam u) := by
    field_simp
  rw [e2, halfNorm, halfNorm, ← key, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  have e3 : lam + π ^ 2 * ‖c • ξ‖ ^ 2 = c ^ 2 * (lam / c ^ 2 + π ^ 2 * ‖ξ‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]; field_simp
  rw [hF, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), e3,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le, mul_pow]
  field_simp

/-- **The bound at any exponential rate `c > 0`**, for two real functions in `L¹ ∩ L²`. The
constant depends on `λ` and `c` only. -/
theorem exists_rate_form_bound {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧
    ∀ (k : E3 × E3 → ℝ) (A : ℝ), RateKernel c k A → ∀ u v : E3 → ℝ, Integrable u → MemLp u 2 →
      Integrable v → MemLp v 2 →
      Integrable (fun p : E3 × E3 => k p * (u p.1 * v p.2)) ∧
      |∫ p : E3 × E3, k p * (u p.1 * v p.2)| ≤ C * A * (halfNorm lam u + halfNorm lam v) := by
  obtain ⟨C, hC, hS⟩ := exists_real_form_bound (lam := lam / c ^ 2) (by positivity)
  refine ⟨C * c⁻¹, by positivity, fun k A hk u v h1 h2 g1 g2 => ?_⟩
  have hc' : c⁻¹ ≠ 0 := inv_ne_zero hc.ne'
  have hL : ∀ {f : E3 → ℝ}, Integrable f → MemLp f 2 →
      Integrable (fun x => f (c⁻¹ • x)) ∧ MemLp (fun x => f (c⁻¹ • x)) 2 := fun i1 i2 => by
    have j1 := i1.comp_smul hc'
    refine ⟨j1, (memLp_two_iff_integrable_sq j1.aestronglyMeasurable).2 ?_⟩
    exact ((memLp_two_iff_integrable_sq i1.aestronglyMeasurable).1 i2).comp_smul hc'
  obtain ⟨i, b⟩ := hS _ _ (hk.dilate hc) _ _ (hL h1 h2).1 (hL h1 h2).2 (hL g1 g2).1 (hL g1 g2).2
  set G : E3 × E3 → ℝ := fun p => k p * (u p.1 * v p.2)
  have i' : Integrable fun p : E3 × E3 => G (c⁻¹ • p) := i
  have : (volume : Measure (E3 × E3)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  refine ⟨(integrable_comp_smul_iff volume G hc').1 i', ?_⟩
  have e := Measure.integral_comp_smul (volume : Measure (E3 × E3)) G c⁻¹
  have hd : Module.finrank ℝ (E3 × E3) = 6 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]
  rw [hd, inv_pow, inv_inv, abs_of_pos (by positivity), smul_eq_mul] at e
  have b' : |∫ p : E3 × E3, G (c⁻¹ • p)| ≤ _ := b
  rw [e, abs_mul, abs_of_pos (by positivity), halfNorm_dilate hc, halfNorm_dilate hc] at b'
  have hc6 : 0 < c ^ 6 := by positivity
  refine le_of_mul_le_mul_left (b'.trans_eq ?_) hc6
  field_simp

end MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D
