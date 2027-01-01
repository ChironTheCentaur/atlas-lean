/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatBendCylDeriv3D
public import MathlibExt.Analysis.Scattering.PolarCapScatChart3D

/-!
# Variable-Scale & Bend `C^6` Symbol Derivative Bounds (`P3-C2a`, Part 3)

Extends `ScatBendCylDeriv3D` from pure 3D bend freezing `α ∈ E3` to joint 4D bend + polar-scale
freezing `(α, t) ∈ E4`, where `q = x_j / ρ_j ∈ [0, 1]` and `t = x_j * Z 0 ∈ [-1/4, 1/4]` parametrize
the exact polar box ratios:
* `gamma1 q t = (1 + phiQ q t)⁻¹ = x_j / xc(z)`
* `sigma q t  = gamma1 q t * exp (q * t)`
* `gamma0 q t = gamma1 q t * sigma q t = (x_j / xc(z))² * (ρc(z) / ρ_j)`.

Using `phiQ q t = ∫ s in 0..1, t * exp (s * q * t)` removes the apparent `0/0` singularity at
`q = 0`, giving explicit `q`-uniform `C^8` bounds on `gamma1, sigma, gamma0`, exact `(c', r')`
cylindrical rescaling of `scatCutMatSym`, and uniform `O(1 / √(1 + ‖ν‖²))` bounds on all `k ≤ 6`
joint `(α, t)` derivatives of `scaleCutSymCLM`.

No mathematical novelty is claimed; this supports the frozen-coefficient parameter-freezing step
of Stefanov–Uhlmann–Vasy (J. Anal. Math. 136 (2018), arXiv:1410.5145).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ScatScaleBendDeriv3D

open Real Set MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal FourierTransform ContDiff

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D (kernelTensorVec chiMoment)
open MathlibExt.Analysis.Scattering.ScatCutKernelFourier3D (psiCut psiCut_eq_zero contDiff_psiCut
  chiScaleRadius chiScale cutNormalKernel scatCutMatSym fourier_cutNormalKernel
  integrable_cutNormalKernel)
open MathlibExt.Analysis.Scattering.ScatCutOpL23D (S6 cutSymCLM continuous_cutSymCLM)
open MathlibExt.Analysis.Scattering.ScatBendCylDeriv3D (cyl_radon_decay_le cylKernelH
  fourier_1d_ibp2_pos scatCutMatSym_eq_cyl_integral chiMoment_div_deriv_bound_N matUnitCLM
  opNorm_matUnitCLM_le cutSymCLM_eq_sum_matUnit bendLinCLM opNorm_bendLinCLM_le
  one_add_abs_pow_mul_exp_neg_sq_le)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (s₀ ρc xc)

/-- 4D Euclidean parameter space `(a₁, a₂, b, t) ∈ ℝ⁴`. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-! ## Section 1: Singularity-Free Polar Scale Ratios `phiQ`, `gamma1`, `sigma`, `gamma0` -/

section ScaleRatios

/-- Singularity-free divided exponential `phiQ q t = ∫ s in 0..1, t * exp (s * q * t)`
(`= (exp (q * t) - 1) / q` for `q ≠ 0`, `= t` for `q = 0`). -/
def phiQ (q t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, t * rexp (s * q * t)

/-- Transverse box scale ratio `gamma1 q t = (1 + phiQ q t)⁻¹` (`= x_j / xc(z)`). -/
def gamma1 (q t : ℝ) : ℝ :=
  (1 + phiQ q t)⁻¹

/-- Normal-to-transverse ratio `sigma q t = gamma1 q t * exp (q * t)` (`= γ₀ / γ₁`). -/
def sigma (q t : ℝ) : ℝ :=
  gamma1 q t * rexp (q * t)

/-- Normal box scale ratio `gamma0 q t = gamma1 q t * sigma q t`
(`= (x_j / xc(z))² * (ρc(z) / ρ_j)`). -/
def gamma0 (q t : ℝ) : ℝ :=
  gamma1 q t * sigma q t

lemma phiQ_zero (q : ℝ) : phiQ q 0 = 0 := by
  simp [phiQ]

lemma gamma1_zero (q : ℝ) : gamma1 q 0 = 1 := by
  simp [gamma1, phiQ_zero]

lemma sigma_zero (q : ℝ) : sigma q 0 = 1 := by
  simp [sigma, gamma1_zero]

lemma gamma0_zero (q : ℝ) : gamma0 q 0 = 1 := by
  simp [gamma0, gamma1_zero, sigma_zero]

/-- Exact algebraic identity `q * phiQ q t = exp (q * t) - 1` for all `q, t ∈ ℝ`. -/
lemma q_mul_phiQ (q t : ℝ) : q * phiQ q t = rexp (q * t) - 1 := by
  unfold phiQ
  rw [← intervalIntegral.integral_const_mul]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u => rexp (u * q * t)) (q * (t * rexp (s * q * t))) s := by
    intro s _
    have hlin : HasDerivAt (fun u => u * q * t) (q * t) s := by
      simpa [mul_assoc] using ((hasDerivAt_id s).mul_const q).mul_const t
    exact (hlin.exp).congr_deriv (by ring)
  have hcont : Continuous (fun s : ℝ => q * (t * rexp (s * q * t))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp

/-- Exact polar box ratio identities at `z = c + (x_j²/ρ_j * Z₀, x_j * Z₁, x_j * Z₂)`. -/
lemma polar_scale_ratios_eq {r d η : ℝ} {c z : E3} (hs₀ : 0 < s₀ r d η)
    (hxc : 0 < xc r d η c) (hz0 : z 0 = c 0 + xc r d η c ^ 2 / ρc r d η c * (z 0 - c 0) /
      (xc r d η c ^ 2 / ρc r d η c)) (Z0 : ℝ)
    (hz0' : z 0 = c 0 + xc r d η c ^ 2 / ρc r d η c * Z0) :
    let q := xc r d η c / ρc r d η c
    let t := xc r d η c * Z0
    ρc r d η z / ρc r d η c = rexp (q * t) ∧
    xc r d η z / xc r d η c = 1 + phiQ q t := by
  have _ := hz0
  intro q t
  have hρc_pos : 0 < ρc r d η c := by
    unfold ρc; exact mul_pos hs₀ (Real.exp_pos _)
  have hqt : q * t = xc r d η c ^ 2 / ρc r d η c * Z0 := by
    dsimp only [q, t]; field_simp [hρc_pos.ne']
  have hρ_ratio : ρc r d η z / ρc r d η c = rexp (q * t) := by
    unfold ρc
    rw [hz0', ← hqt, Real.exp_add]
    field_simp [hs₀.ne', (Real.exp_pos (c 0)).ne']
  refine ⟨hρ_ratio, ?_⟩
  have hq_ne : q ≠ 0 := div_ne_zero hxc.ne' hρc_pos.ne'
  have hxc_eq : ∀ w : E3, xc r d η w = ρc r d η w - s₀ r d η := fun w => by
    unfold xc ρc; ring
  have hρz : ρc r d η z = ρc r d η c * rexp (q * t) := by
    rw [← hρ_ratio]; field_simp [hρc_pos.ne']
  have hq_phi := q_mul_phiQ q t
  rw [hxc_eq z, hρz]
  have hs0_eq : s₀ r d η = ρc r d η c - xc r d η c := by linarith [hxc_eq c]
  rw [hs0_eq]
  have h1 : ρc r d η c * rexp (q * t) - (ρc r d η c - xc r d η c) =
      xc r d η c + ρc r d η c * (rexp (q * t) - 1) := by ring
  rw [h1, ← hq_phi]
  dsimp only [q]
  field_simp [hxc.ne', hρc_pos.ne']

/-- Explicit `k`-th derivative integrand of `phiQ q` for `k ≥ 1`. -/
private def phiQIntegrand (q : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, t, s => t * rexp (s * q * t)
  | k + 1, t, s => (t * (s * q) ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * (s * q) ^ k) * rexp (s * q * t)

private lemma hasDerivAt_phiQIntegrand (q : ℝ) (k : ℕ) (t s : ℝ) :
    HasDerivAt (fun u => phiQIntegrand q k u s) (phiQIntegrand q (k + 1) t s) t := by
  cases k with
  | zero =>
    unfold phiQIntegrand
    have he : HasDerivAt (fun u => rexp (s * q * u)) (s * q * rexp (s * q * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (s * q)).exp
    exact ((hasDerivAt_id t).mul he).congr_deriv (by simp; ring)
  | succ k =>
    unfold phiQIntegrand
    have h1 : HasDerivAt (fun u => u * (s * q) ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * (s * q) ^ k)
        ((s * q) ^ (k + 1)) t := by
      simpa using ((hasDerivAt_id t).mul_const ((s * q) ^ (k + 1))).add_const _
    have he : HasDerivAt (fun u => rexp (s * q * u)) (s * q * rexp (s * q * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (s * q)).exp
    exact (h1.mul he).congr_deriv (by push_cast; ring)

private lemma abs_phiQIntegrand_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ)
    {t s : ℝ} (ht : |t| ≤ 1 / 2) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |phiQIntegrand q k t s| ≤ 2 * (k + 1) := by
  have hsq0 : 0 ≤ s * q := mul_nonneg hs0 hq0
  have hsq1 : s * q ≤ 1 := mul_le_one₀ hs1 hq0 hq1
  have hexp : rexp (s * q * t) ≤ 2 := by
    have harg : s * q * t ≤ 1 / 2 := by
      have : t ≤ 1 / 2 := (abs_le.1 ht).2
      nlinarith
    have h2 : rexp (1 / 2) ≤ 2 := by
      have hsq : rexp (1 / 2) ^ 2 = rexp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have he1 : rexp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
      nlinarith [Real.exp_pos (1 / 2)]
    exact (Real.exp_le_exp.2 harg).trans h2
  cases k with
  | zero =>
    unfold phiQIntegrand
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have : |t| * rexp (s * q * t) ≤ (1 / 2) * 2 :=
      mul_le_mul ht hexp (Real.exp_pos _).le (by norm_num)
    linarith
  | succ k =>
    unfold phiQIntegrand
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hp1 : (s * q) ^ (k + 1) ≤ 1 := pow_le_one₀ hsq0 hsq1
    have hp0 : (s * q) ^ k ≤ 1 := pow_le_one₀ hsq0 hsq1
    have hcoef : |t * (s * q) ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * (s * q) ^ k| ≤
        (k : ℝ) + 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (pow_nonneg hsq0 _),
        abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg hsq0 _)]
      have h1 : |t| * (s * q) ^ (k + 1) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left hp1 (abs_nonneg _)).trans (by linarith)
      have h2 : ((k + 1 : ℕ) : ℝ) * (s * q) ^ k ≤ (k : ℝ) + 1 := by
        push_cast; nlinarith
      linarith
    have hprod : |t * (s * q) ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * (s * q) ^ k| * rexp (s * q * t) ≤
        ((k : ℝ) + 2) * 2 :=
      mul_le_mul hcoef hexp (Real.exp_pos _).le (by positivity)
    push_cast; linarith

/-- `phiQ q` is `C^∞` on `ℝ` with explicit `q`-uniform derivative bounds on `|t| ≤ 1/2`. -/
theorem contDiff_phiQ_and_bound {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ContDiff ℝ ∞ (phiQ q) ∧
    ∀ (k : ℕ) (t : ℝ), |t| ≤ 1 / 2 →
      iteratedDeriv k (phiQ q) t = ∫ s in (0 : ℝ)..1, phiQIntegrand q k t s ∧
      |iteratedDeriv k (phiQ q) t| ≤ 2 * (k + 1) := by
  have hall : ∀ k : ℕ, ∀ t : ℝ,
      iteratedDeriv k (phiQ q) t = ∫ s in (0 : ℝ)..1, phiQIntegrand q k t s ∧
      HasDerivAt (fun u => ∫ s in (0 : ℝ)..1, phiQIntegrand q k u s)
        (∫ s in (0 : ℝ)..1, phiQIntegrand q (k + 1) t s) t := by
    intro k
    induction k with
    | zero =>
      intro t
      refine ⟨by simp [phiQ, phiQIntegrand], ?_⟩
      have hball : Metric.ball t 1 ∈ 𝓝 t := Metric.ball_mem_nhds t one_pos
      set B : ℝ := (|t| + 2) * rexp (|q| * (|t| + 1)) + rexp (|q| * (|t| + 1))
      have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun u s => phiQIntegrand q 0 u s) (F' := fun u s => phiQIntegrand q 1 u s)
        (bound := fun _ => B) hball
        (Filter.Eventually.of_forall fun u =>
          (show Continuous (fun s => phiQIntegrand q 0 u s) by
            unfold phiQIntegrand; fun_prop).aestronglyMeasurable)
        ((show Continuous (fun s => phiQIntegrand q 0 t s) by
            unfold phiQIntegrand; fun_prop).intervalIntegrable 0 1)
        (show Continuous (fun s => phiQIntegrand q 1 t s) by
            unfold phiQIntegrand; fun_prop).aestronglyMeasurable
        (Filter.Eventually.of_forall fun s hs => fun u hu => by
          rw [uIoc_of_le zero_le_one] at hs
          have hs0 : 0 ≤ s := hs.1.le
          have hs1 : s ≤ 1 := hs.2
          have hu_le : |u| ≤ |t| + 1 := by
            have := Metric.mem_ball.1 hu
            rw [Real.dist_eq] at this
            linarith [abs_sub_abs_le_abs_sub u t]
          have hsq : |s * q| ≤ |q| := by
            rw [abs_mul, abs_of_nonneg hs0]
            exact mul_le_of_le_one_left (abs_nonneg q) hs1
          have hexp : rexp (s * q * u) ≤ rexp (|q| * (|t| + 1)) := by
            refine Real.exp_le_exp.2 ?_
            calc s * q * u ≤ |s * q * u| := le_abs_self _
              _ = |s * q| * |u| := abs_mul _ _
              _ ≤ |q| * (|t| + 1) := mul_le_mul hsq hu_le (abs_nonneg _) (abs_nonneg _)
          unfold phiQIntegrand
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have h1 : |u * (s * q) ^ 1 + ((1 : ℕ) : ℝ) * (s * q) ^ 0| ≤ |t| + 2 := by
            simp only [pow_one, pow_zero, Nat.cast_one, mul_one]
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_one]
            have hsq1 : |s * q| ≤ 1 := by
              rw [abs_of_nonneg (mul_nonneg hs0 hq0)]; exact mul_le_one₀ hs1 hq0 hq1
            nlinarith [abs_nonneg u]
          have h2 : |u * (s * q) ^ 1 + ((1 : ℕ) : ℝ) * (s * q) ^ 0| * rexp (s * q * u) ≤
              (|t| + 2) * rexp (|q| * (|t| + 1)) :=
            mul_le_mul h1 hexp (Real.exp_pos _).le (by positivity)
          dsimp only [B]; linarith [Real.exp_pos (|q| * (|t| + 1))])
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun s _ u _ => hasDerivAt_phiQIntegrand q 0 u s)
      exact hres.2
    | succ k ih =>
      intro t
      have heq : iteratedDeriv (k + 1) (phiQ q) t =
          ∫ s in (0 : ℝ)..1, phiQIntegrand q (k + 1) t s := by
        rw [iteratedDeriv_succ]
        have hfun : iteratedDeriv k (phiQ q) =
            fun u => ∫ s in (0 : ℝ)..1, phiQIntegrand q k u s := funext fun u => (ih u).1
        rw [hfun]
        exact (ih t).2.deriv
      refine ⟨heq, ?_⟩
      have hball : Metric.ball t 1 ∈ 𝓝 t := Metric.ball_mem_nhds t one_pos
      set B : ℝ := (|t| + (k : ℝ) + 4) * rexp (|q| * (|t| + 1))
      have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun u s => phiQIntegrand q (k + 1) u s)
        (F' := fun u s => phiQIntegrand q (k + 2) u s)
        (bound := fun _ => B) hball
        (Filter.Eventually.of_forall fun u =>
          (show Continuous (fun s => phiQIntegrand q (k + 1) u s) by
            unfold phiQIntegrand; fun_prop).aestronglyMeasurable)
        ((show Continuous (fun s => phiQIntegrand q (k + 1) t s) by
            unfold phiQIntegrand; fun_prop).intervalIntegrable 0 1)
        (show Continuous (fun s => phiQIntegrand q (k + 2) t s) by
            unfold phiQIntegrand; fun_prop).aestronglyMeasurable
        (Filter.Eventually.of_forall fun s hs => fun u hu => by
          rw [uIoc_of_le zero_le_one] at hs
          have hs0 : 0 ≤ s := hs.1.le
          have hs1 : s ≤ 1 := hs.2
          have hu_le : |u| ≤ |t| + 1 := by
            have := Metric.mem_ball.1 hu
            rw [Real.dist_eq] at this
            linarith [abs_sub_abs_le_abs_sub u t]
          have hsq0 : 0 ≤ s * q := mul_nonneg hs0 hq0
          have hsq1 : s * q ≤ 1 := mul_le_one₀ hs1 hq0 hq1
          have hexp : rexp (s * q * u) ≤ rexp (|q| * (|t| + 1)) := by
            refine Real.exp_le_exp.2 ?_
            calc s * q * u ≤ |s * q * u| := le_abs_self _
              _ = |s * q| * |u| := abs_mul _ _
              _ ≤ |q| * (|t| + 1) := by
                refine mul_le_mul ?_ hu_le (abs_nonneg _) (abs_nonneg _)
                rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_of_le_one_left (abs_nonneg q) hs1
          unfold phiQIntegrand
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hp2 : (s * q) ^ (k + 2) ≤ 1 := pow_le_one₀ hsq0 hsq1
          have hp1 : (s * q) ^ (k + 1) ≤ 1 := pow_le_one₀ hsq0 hsq1
          have hcoef : |u * (s * q) ^ (k + 2) + ((k + 2 : ℕ) : ℝ) * (s * q) ^ (k + 1)| ≤
              |t| + (k : ℝ) + 4 := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_of_nonneg (pow_nonneg hsq0 _),
              abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg hsq0 _)]
            push_cast
            nlinarith [abs_nonneg u]
          exact mul_le_mul hcoef hexp (Real.exp_pos _).le (by positivity))
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun s _ u _ => hasDerivAt_phiQIntegrand q (k + 1) u s)
      exact hres.2
  have hcd : ContDiff ℝ ∞ (phiQ q) := by
    rw [contDiff_infty]
    intro n
    rw [contDiff_iff_continuous_differentiable]
    refine ⟨fun m _ => ?_, fun m _ => ?_⟩
    · have hcont_it : Continuous (iteratedDeriv m (phiQ q)) := by
        have hfun : iteratedDeriv m (phiQ q) =
            fun u => ∫ s in (0 : ℝ)..1, phiQIntegrand q m u s := funext fun u => (hall m u).1
        rw [hfun]
        exact continuous_iff_continuousAt.2 fun t => (hall m t).2.continuousAt
      have heq : iteratedFDeriv ℝ m (phiQ q) =
          fun u => (ContinuousMultilinearMap.mkPiRing ℝ (Fin m) (iteratedDeriv m (phiQ q) u)) := by
        ext u v
        rw [iteratedFDeriv_eq_equiv_comp]
        simp [iteratedDeriv, ContinuousMultilinearMap.mkPiRing_apply]
      rw [heq]
      exact (ContinuousMultilinearMap.mkPiRingCLM ℝ (Fin m) ℝ).continuous.comp hcont_it
    · intro t
      have hdiff_it : DifferentiableAt ℝ (iteratedDeriv m (phiQ q)) t := by
        have hfun : iteratedDeriv m (phiQ q) =
            fun u => ∫ s in (0 : ℝ)..1, phiQIntegrand q m u s := funext fun u => (hall m u).1
        rw [hfun]
        exact (hall m t).2.differentiableAt
      have heq : iteratedFDeriv ℝ m (phiQ q) =
          fun u => (ContinuousMultilinearMap.mkPiRing ℝ (Fin m) (iteratedDeriv m (phiQ q) u)) := by
        ext u v
        rw [iteratedFDeriv_eq_equiv_comp]
        simp [iteratedDeriv, ContinuousMultilinearMap.mkPiRing_apply]
      rw [heq]
      exact (ContinuousMultilinearMap.mkPiRingCLM ℝ (Fin m) ℝ).differentiableAt.comp t hdiff_it
  refine ⟨hcd, fun k t ht => ⟨(hall k t).1, ?_⟩⟩
  rw [(hall k t).1]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * ((k : ℝ) + 1))
    (a := (0 : ℝ)) (b := 1) fun s hs => by
      rw [uIoc_of_le zero_le_one] at hs
      rw [Real.norm_eq_abs]
      exact abs_phiQIntegrand_le hq0 hq1 k ht hs.1.le hs.2
  rw [Real.norm_eq_abs] at hle
  simpa using hle

/-- Pointwise bounds on `phiQ`, `gamma1`, `sigma`, `gamma0` for `q ∈ [0, 1]` and `|t| ≤ 1/4`. -/
lemma scale_ratios_bounds {q t : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ht : |t| ≤ 1 / 4) :
    |phiQ q t| ≤ 1 / 2 ∧
    1 / 2 ≤ 1 + phiQ q t ∧ 1 + phiQ q t ≤ 3 / 2 ∧
    2 / 3 ≤ gamma1 q t ∧ gamma1 q t ≤ 2 ∧
    1 / 2 ≤ sigma q t ∧ sigma q t ≤ 3 ∧
    1 / 3 ≤ gamma0 q t ∧ gamma0 q t ≤ 6 := by
  have hphi : |phiQ q t| ≤ 1 / 2 := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 / 2 : ℝ))
      (a := (0 : ℝ)) (b := 1) fun s hs => by
        rw [uIoc_of_le zero_le_one] at hs
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : rexp (s * q * t) ≤ 2 := by
          have harg : s * q * t ≤ 1 / 4 := by
            have : s * q ≤ 1 := mul_le_one₀ hs.2 hq0 hq1
            have : t ≤ 1 / 4 := (abs_le.1 ht).2
            nlinarith [mul_nonneg hs.1.le hq0]
          have h2 : rexp (1 / 4) ≤ 2 := by
            have h1 : rexp (1 / 4) ≤ rexp (1 / 2) := Real.exp_le_exp.2 (by norm_num)
            have hsq : rexp (1 / 2) ^ 2 = rexp 1 := by rw [← Real.exp_nat_mul]; norm_num
            have he1 : rexp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
            nlinarith [Real.exp_pos (1 / 2)]
          exact (Real.exp_le_exp.2 harg).trans h2
        have := mul_le_mul ht hexp (Real.exp_pos _).le (by norm_num)
        linarith
    rw [Real.norm_eq_abs] at hle
    simpa [phiQ] using hle
  have h1lo : 1 / 2 ≤ 1 + phiQ q t := by linarith [(abs_le.1 hphi).1]
  have h1hi : 1 + phiQ q t ≤ 3 / 2 := by linarith [(abs_le.1 hphi).2]
  have hg1lo : 2 / 3 ≤ gamma1 q t := by
    unfold gamma1; rw [show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num]
    exact inv_anti₀ (by linarith) h1hi
  have hg1hi : gamma1 q t ≤ 2 := by
    unfold gamma1; rw [show (2 : ℝ) = (1 / 2)⁻¹ by norm_num]
    exact inv_anti₀ (by linarith) h1lo
  have hqt_abs : |q * t| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_nonneg hq0]
    exact (mul_le_mul_of_nonneg_left ht hq0).trans (by linarith)
  have hexp_lo : 3 / 4 ≤ rexp (q * t) := by
    have : -1 / 4 ≤ q * t := by linarith [(abs_le.1 hqt_abs).1]
    have h1 := Real.add_one_le_exp (q * t)
    linarith
  have hexp_hi : rexp (q * t) ≤ 3 / 2 := by
    have h1 : q * t ≤ 1 / 4 := (abs_le.1 hqt_abs).2
    have h2 : rexp (1 / 4) ≤ 3 / 2 := by
      have h4 : rexp (1 / 4) ^ 4 = rexp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have he1 : rexp 1 < (3 / 2 : ℝ) ^ 4 := Real.exp_one_lt_d9.trans (by norm_num)
      have hpos : 0 < rexp (1 / 4) := Real.exp_pos _
      by_contra hgt; push Not at hgt
      have : (3 / 2 : ℝ) ^ 4 < rexp (1 / 4) ^ 4 :=
        pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      linarith
    exact (Real.exp_le_exp.2 h1).trans h2
  have hslo : 1 / 2 ≤ sigma q t := by
    unfold sigma; nlinarith
  have hshi : sigma q t ≤ 3 := by
    unfold sigma; nlinarith
  have hg0lo : 1 / 3 ≤ gamma0 q t := by
    unfold gamma0; nlinarith
  have hg0hi : gamma0 q t ≤ 6 := by
    unfold gamma0; nlinarith
  exact ⟨hphi, h1lo, h1hi, hg1lo, hg1hi, hslo, hshi, hg0lo, hg0hi⟩

/-- Uniform `q ∈ [0, 1]` `C^8` smoothness and derivative bounds for `gamma1`, `sigma`, `gamma0`
on `|t| ≤ 1/4`. -/
theorem contDiffOn_scale_ratios_bounds :
    ∃ M_g : ℝ, 0 < M_g ∧ ∀ {q : ℝ}, 0 ≤ q → q ≤ 1 →
      ContDiffOn ℝ 8 (gamma1 q) (Ioo (-1 / 3) (1 / 3)) ∧
      ContDiffOn ℝ 8 (sigma q) (Ioo (-1 / 3) (1 / 3)) ∧
      ContDiffOn ℝ 8 (gamma0 q) (Ioo (-1 / 3) (1 / 3)) ∧
      ∀ k ≤ 8, ∀ t, |t| ≤ 1 / 4 →
        |iteratedDeriv k (gamma1 q) t| ≤ M_g ∧
        |iteratedDeriv k (sigma q) t| ≤ M_g ∧
        |iteratedDeriv k (gamma0 q) t| ≤ M_g := by
  -- Use explicit factorial bounds via `norm_iteratedFDerivWithin_comp_le` and `..._mul_le`.
  set D1 : ℝ := 18
  set Cinv : ℝ := (8 : ℕ).factorial * 4 ^ 9
  set Mg1 : ℝ := (8 : ℕ).factorial * Cinv * D1 ^ 8
  set M_exp : ℝ := 2
  set Msig : ℝ := (2 ^ 8 : ℝ) * Mg1 * M_exp
  set Mg0 : ℝ := (2 ^ 8 : ℝ) * Mg1 * Msig
  set M_g : ℝ := max (max Mg1 Msig) Mg0
  refine ⟨M_g, by positivity, fun {q} hq0 hq1 => ?_⟩
  obtain ⟨hcd_phi, hbd_phi⟩ := contDiff_phiQ_and_bound hq0 hq1
  have hphi_pos : ∀ t ∈ Ioo (-1 / 3 : ℝ) (1 / 3), 1 / 4 < 1 + phiQ q t := by
    intro t ht
    have ht' : |t| ≤ 1 / 3 := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := (2 / 3 : ℝ))
      (a := (0 : ℝ)) (b := 1) fun s hs => by
        rw [uIoc_of_le zero_le_one] at hs
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : rexp (s * q * t) ≤ 2 := by
          have harg : s * q * t ≤ 1 / 2 := by
            have : s * q ≤ 1 := mul_le_one₀ hs.2 hq0 hq1
            nlinarith [ht.2, mul_nonneg hs.1.le hq0]
          have hsq : rexp (1 / 2) ^ 2 = rexp 1 := by rw [← Real.exp_nat_mul]; norm_num
          have he1 : rexp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
          exact (Real.exp_le_exp.2 harg).trans (by nlinarith [Real.exp_pos (1 / 2)])
        have := mul_le_mul ht' hexp (Real.exp_pos _).le (by norm_num)
        linarith
    rw [Real.norm_eq_abs] at hle
    have hab : |phiQ q t| ≤ 2 / 3 := by simpa [phiQ] using hle
    linarith [(abs_le.1 hab).1]
  have hcd_g1 : ContDiffOn ℝ 8 (gamma1 q) (Ioo (-1 / 3) (1 / 3)) := by
    unfold gamma1
    exact ((contDiff_const.add hcd_phi).contDiffOn.of_le (by simp)).inv fun t ht =>
      (by linarith [hphi_pos t ht] : 1 + phiQ q t ≠ 0)
  have hcd_eqt : ContDiff ℝ ∞ (fun t => rexp (q * t)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hcd_sig : ContDiffOn ℝ 8 (sigma q) (Ioo (-1 / 3) (1 / 3)) :=
    hcd_g1.mul (hcd_eqt.contDiffOn.of_le (by simp))
  have hcd_g0 : ContDiffOn ℝ 8 (gamma0 q) (Ioo (-1 / 3) (1 / 3)) :=
    hcd_g1.mul hcd_sig
  refine ⟨hcd_g1, hcd_sig, hcd_g0, fun k hk t ht => ?_⟩
  have ht_mem : t ∈ Ioo (-1 / 3 : ℝ) (1 / 3) := by
    constructor <;> linarith [(abs_le.1 ht).1, (abs_le.1 ht).2]
  have ht_half : |t| ≤ 1 / 2 := ht.trans (by norm_num)
  have hinv_it : ∀ i : ℕ, ∀ x : ℝ, 0 < x →
      |iteratedDeriv i (fun y : ℝ => y⁻¹) x| = (i.factorial : ℝ) / x ^ (i + 1) := by
    intro i
    induction i with
    | zero =>
      intro x hx; simp [abs_of_pos hx]
    | succ i ih =>
      intro x hx
      have hderiv : ∀ y ∈ Ioi (0 : ℝ),
          iteratedDeriv i (fun z : ℝ => z⁻¹) y =
            (-1 : ℝ) ^ i * (i.factorial : ℝ) * y ^ (-(i + 1 : ℤ)) := by
        clear x hx
        induction i with
        | zero => intro y _; simp [zpow_neg_one]
        | succ m ihm =>
          intro y hy
          rw [iteratedDeriv_succ]
          have hev : iteratedDeriv m (fun z : ℝ => z⁻¹) =ᶠ[𝓝 y]
              fun z => (-1 : ℝ) ^ m * (m.factorial : ℝ) * z ^ (-(m + 1 : ℤ)) := by
            filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz; exact ihm z hz
          rw [hev.deriv_eq]
          have hd : HasDerivAt (fun z : ℝ => z ^ (-(m + 1 : ℤ)))
              ((-(m + 1 : ℤ) : ℝ) * y ^ (-(m + 1 : ℤ) - 1)) y :=
            hasDerivAt_zpow (-(m + 1 : ℤ)) y (Or.inl hy.ne')
          rw [(hd.const_mul ((-1 : ℝ) ^ m * (m.factorial : ℝ))).deriv]
          have hexp : (-(m + 1 : ℤ) - 1 : ℤ) = -((m + 1 : ℕ) + 1 : ℤ) := by omega
          rw [hexp, Nat.factorial_succ]
          push_cast; ring
      have hev : iteratedDeriv i (fun z : ℝ => z⁻¹) =ᶠ[𝓝 x]
          fun z => (-1 : ℝ) ^ i * (i.factorial : ℝ) * z ^ (-(i + 1 : ℤ)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with z hz; exact hderiv z hz
      rw [iteratedDeriv_succ, hev.deriv_eq]
      have hd : HasDerivAt (fun z : ℝ => z ^ (-(i + 1 : ℤ)))
          ((-(i + 1 : ℤ) : ℝ) * x ^ (-(i + 1 : ℤ) - 1)) x :=
        hasDerivAt_zpow (-(i + 1 : ℤ)) x (Or.inl hx.ne')
      rw [(hd.const_mul ((-1 : ℝ) ^ i * (i.factorial : ℝ))).deriv]
      have hexp : (-(i + 1 : ℤ) - 1 : ℤ) = -((i + 1 : ℕ) + 1 : ℤ) := by omega
      rw [hexp, zpow_neg, zpow_natCast, Nat.factorial_succ]
      rw [show (-1 : ℝ) ^ i * (i.factorial : ℝ) * ((-(i + 1 : ℤ) : ℝ) * (x ^ (i + 1 + 1))⁻¹) =
          (-1 : ℝ) ^ (i + 1) * (((i + 1 : ℕ) * i.factorial : ℕ) : ℝ) / x ^ (i + 1 + 1) by
        push_cast; ring]
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (pow_pos hx _)]
  have hg1_bd : ∀ m ≤ 8, |iteratedDeriv m (gamma1 q) t| ≤ Mg1 := by
    intro m hm
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    rw [← iteratedFDerivWithin_of_isOpen isOpen_Ioo ht_mem]
    have hcomp : gamma1 q = (fun y : ℝ => y⁻¹) ∘ (fun u => 1 + phiQ q u) := rfl
    rw [hcomp]
    have hle := norm_iteratedFDerivWithin_comp_le
      (g := fun y : ℝ => y⁻¹) (f := fun u => 1 + phiQ q u) (n := m)
      (s := Ioo (-1 / 3) (1 / 3)) (t := Ioi (1 / 4))
      (contDiffOn_inv.mono fun y hy => (by linarith [hy] : y ≠ 0) |>.of_le (by simp))
      ((contDiff_const.add hcd_phi).contDiffOn.of_le (by simp))
      (by exact_mod_cast hm) isOpen_Ioi.uniqueDiffOn isOpen_Ioo.uniqueDiffOn
      (fun u hu => hphi_pos u hu) ht_mem (C := Cinv) (D := D1)
      (fun i hi => by
        rw [iteratedFDerivWithin_of_isOpen isOpen_Ioi (hphi_pos t ht_mem),
          norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
          hinv_it i (1 + phiQ q t) (by linarith [hphi_pos t ht_mem])]
        have hfac : (i.factorial : ℝ) ≤ (8 : ℕ).factorial :=
          Nat.cast_le.2 (Nat.factorial_le (hi.trans hm))
        have hpow : (1 / 4 : ℝ) ^ (i + 1) ≤ (1 + phiQ q t) ^ (i + 1) :=
          pow_le_pow_left₀ (by norm_num) (hphi_pos t ht_mem).le _
        have hdiv : (i.factorial : ℝ) / (1 + phiQ q t) ^ (i + 1) ≤
            (8 : ℕ).factorial * 4 ^ (i + 1) := by
          rw [div_le_iff₀ (pow_pos (by linarith [hphi_pos t ht_mem]) _)]
          calc (i.factorial : ℝ) ≤ (8 : ℕ).factorial * 1 := by linarith
            _ = (8 : ℕ).factorial * (4 ^ (i + 1) * (1 / 4 : ℝ) ^ (i + 1)) := by
              rw [← mul_pow]; norm_num
            _ ≤ (8 : ℕ).factorial * (4 ^ (i + 1) * (1 + phiQ q t) ^ (i + 1)) := by gcongr
            _ = _ := by ring
        have h4 : (4 : ℝ) ^ (i + 1) ≤ 4 ^ 9 :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        exact hdiv.trans (by dsimp only [Cinv]; gcongr))
      (fun i hi1 him => by
        rw [iteratedFDerivWithin_of_isOpen isOpen_Ioo ht_mem,
          norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
        have h1 : iteratedDeriv i (fun u => 1 + phiQ q u) t = iteratedDeriv i (phiQ q) t := by
          cases i with
          | zero => omega
          | succ r =>
            rw [iteratedDeriv_succ', iteratedDeriv_succ']
            have : deriv (fun u => 1 + phiQ q u) = deriv (phiQ q) := by
              ext u; simp [deriv_const_add]
            rw [this]
        rw [h1]
        have hb := (hbd_phi i t ht_half).2
        have hle1 : 2 * ((i : ℝ) + 1) ≤ D1 := by
          have : (i : ℝ) ≤ 8 := Nat.cast_le.2 (him.trans hm)
          dsimp only [D1]; linarith
        have hle2 : D1 ≤ D1 ^ i := by
          calc D1 = D1 ^ 1 := (pow_one D1).symm
            _ ≤ D1 ^ i := pow_le_pow_right₀ (by dsimp only [D1]; norm_num) hi1
        exact hb.trans (hle1.trans hle2))
    have hfac : (m.factorial : ℝ) ≤ (8 : ℕ).factorial := Nat.cast_le.2 (Nat.factorial_le hm)
    have hD : D1 ^ m ≤ D1 ^ 8 := pow_le_pow_right₀ (by dsimp only [D1]; norm_num) hm
    exact hle.trans (by dsimp only [Mg1]; gcongr)
  have hexp_bd : ∀ m ≤ 8, |iteratedDeriv m (fun u => rexp (q * u)) t| ≤ M_exp := by
    intro m _
    have hit : ∀ n : ℕ, ∀ u : ℝ,
        iteratedDeriv n (fun v => rexp (q * v)) u = q ^ n * rexp (q * u) := by
      intro n
      induction n with
      | zero => intro u; simp
      | succ n ihn =>
        intro u
        rw [iteratedDeriv_succ, show iteratedDeriv n (fun v => rexp (q * v)) =
            fun v => q ^ n * rexp (q * v) from funext ihn]
        have hd : HasDerivAt (fun v => q ^ n * rexp (q * v))
            (q ^ n * (q * rexp (q * u))) u :=
          (((hasDerivAt_id u).const_mul q).exp.congr_deriv (by ring)).const_mul (q ^ n)
        rw [hd.deriv]; ring
    rw [hit m t, abs_mul, abs_of_nonneg (pow_nonneg hq0 _), abs_of_pos (Real.exp_pos _)]
    have hqpow : q ^ m ≤ 1 := pow_le_one₀ hq0 hq1
    have hqt_le : rexp (q * t) ≤ 2 := by
      have harg : q * t ≤ 1 / 4 := by
        have := (abs_le.1 ht).2; nlinarith
      have hsq : rexp (1 / 2) ^ 2 = rexp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have he1 : rexp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
      exact (Real.exp_le_exp.2 (by linarith)).trans (by nlinarith [Real.exp_pos (1 / 2)])
    exact (mul_le_mul hqpow hqt_le (Real.exp_pos _).le zero_le_one).trans (by dsimp only [M_exp]; linarith)
  have hmul_bd : ∀ {f g : ℝ → ℝ} {Mf Mg : ℝ}, 0 ≤ Mf → 0 ≤ Mg →
      ContDiffOn ℝ 8 f (Ioo (-1 / 3) (1 / 3)) → ContDiffOn ℝ 8 g (Ioo (-1 / 3) (1 / 3)) →
      (∀ m ≤ 8, |iteratedDeriv m f t| ≤ Mf) → (∀ m ≤ 8, |iteratedDeriv m g t| ≤ Mg) →
      ∀ m ≤ 8, |iteratedDeriv m (fun u => f u * g u) t| ≤ (2 ^ 8 : ℝ) * Mf * Mg := by
    intro f g Mf Mg hMf hMg hf hg hfb hgb m hm
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      ← iteratedFDerivWithin_of_isOpen isOpen_Ioo ht_mem]
    have hle := norm_iteratedFDerivWithin_mul_le hf hg isOpen_Ioo.uniqueDiffOn ht_mem
      (by exact_mod_cast hm)
    refine hle.trans ?_
    calc ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f (Ioo (-1 / 3) (1 / 3)) t‖ *
            ‖iteratedFDerivWithin ℝ (m - i) g (Ioo (-1 / 3) (1 / 3)) t‖
        ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * Mf * Mg := by
          refine Finset.sum_le_sum fun i hi => ?_
          have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          rw [iteratedFDerivWithin_of_isOpen isOpen_Ioo ht_mem,
            iteratedFDerivWithin_of_isOpen isOpen_Ioo ht_mem,
            norm_iteratedFDeriv_eq_norm_iteratedDeriv,
            norm_iteratedFDeriv_eq_norm_iteratedDeriv,
            Real.norm_eq_abs, Real.norm_eq_abs]
          have h1 := hfb i (him.trans hm)
          have h2 := hgb (m - i) (Nat.sub_le m i |>.trans hm)
          gcongr
      _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * Mf * Mg := by
          rw [Finset.sum_mul, Finset.sum_mul]
      _ = (2 : ℝ) ^ m * Mf * Mg := by
          rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
      _ ≤ (2 : ℝ) ^ 8 * Mf * Mg := by
          gcongr; exact pow_le_pow_right₀ (by norm_num) hm
  have hsig_bd : ∀ m ≤ 8, |iteratedDeriv m (sigma q) t| ≤ Msig :=
    hmul_bd (by positivity) (by positivity) hcd_g1 (hcd_eqt.contDiffOn.of_le (by simp))
      hg1_bd hexp_bd
  have hg0_bd : ∀ m ≤ 8, |iteratedDeriv m (gamma0 q) t| ≤ Mg0 :=
    hmul_bd (by positivity) (by positivity) hcd_g1 hcd_sig hg1_bd hsig_bd
  exact ⟨(hg1_bd k hk).trans ((le_max_left _ _).trans (le_max_left _ _)),
    (hsig_bd k hk).trans ((le_max_right _ _).trans (le_max_left _ _)),
    (hg0_bd k hk).trans (le_max_right _ _)⟩

end ScaleRatios

/-! ## Section 2: Scaled Physical Kernel, Fourier Symbol & Cylindrical Rescaling -/

section ScaledSymbol

/-- Diagonal scaling `scaleDiag γ₀ γ₁ Δ = (γ₀ Δ₀, γ₁ Δ₁, γ₁ Δ₂)`. -/
def scaleDiag (γ₀ γ₁ : ℝ) (Δ : E3) : E3 :=
  WithLp.toLp 2 ![γ₀ * Δ 0, γ₁ * Δ 1, γ₁ * Δ 2]

/-- Continuous linear map form of `scaleDiag γ₀ γ₁`. -/
def scaleDiagCLM (γ₀ γ₁ : ℝ) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := scaleDiag γ₀ γ₁
      map_add' := fun x y => by ext i; fin_cases i <;> simp [scaleDiag, mul_add]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [scaleDiag]; ring }

/-- Scaled physical cut kernel at bend `(a₁, a₂, b)` and polar-scale parameter `(q, t)`. -/
def scaleCutKernel (F q a₁ a₂ b t ε : ℝ) (i j : Fin 6) (Δ : E3) : ℝ :=
  gamma0 q t * gamma1 q t ^ 2 *
    cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
      (fun μ => psiCut ε μ ^ 2) i j (scaleDiag (gamma0 q t) (gamma1 q t) Δ)

/-- Scaled `6 × 6` Fourier multiplier `cutSymCLM(α; ν₀/γ₀, ν₁/γ₁, ν₂/γ₁)`. -/
def scaleCutSymCLM (F q a₁ a₂ b t ε : ℝ) (ν : E3) : S6 →L[ℂ] S6 :=
  cutSymCLM F a₁ a₂ b ε (WithLp.toLp 2 ![ν 0 / gamma0 q t, ν 1 / gamma1 q t, ν 2 / gamma1 q t])

lemma scaleCutSymCLM_zero_t (F q a₁ a₂ b ε : ℝ) (ν : E3) :
    scaleCutSymCLM F q a₁ a₂ b 0 ε ν = cutSymCLM F a₁ a₂ b ε ν := by
  unfold scaleCutSymCLM
  rw [gamma0_zero, gamma1_zero]
  congr 1; ext i; fin_cases i <;> simp

lemma scaleCutKernel_zero_t (F q a₁ a₂ b ε : ℝ) (i j : Fin 6) (Δ : E3) :
    scaleCutKernel F q a₁ a₂ b 0 ε i j Δ =
      cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
        (fun μ => psiCut ε μ ^ 2) i j Δ := by
  unfold scaleCutKernel
  rw [gamma0_zero, gamma1_zero, one_pow, mul_one, one_mul]
  congr 1; ext m; fin_cases m <;> simp [scaleDiag]

/-- Exact linear change of variables: the `+2π i ⟨Δ, ν⟩` Fourier transform of `scaleCutKernel`
equals `scatCutMatSym` at `(2π ν₀ / γ₀, 2π ν₁ / γ₁, 2π ν₂ / γ₁)`. -/
theorem fourier_scaleCutKernel {F κ_min κ_max q a₁ a₂ b t ε : ℝ} (hF : 1 ≤ F)
    (hκmin : 0 < κ_min) (hε : 0 < ε) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ht : |t| ≤ 1 / 4)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (i j : Fin 6) (ν : E3) :
    ∫ Δ : E3,
      ((scaleCutKernel F q a₁ a₂ b t ε i j Δ : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ Δ ν) : ℂ) =
      scatCutMatSym F a₁ a₂ b (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
        (2 * π * (ν 0 / gamma0 q t)) (2 * π * (ν 1 / gamma1 q t))
        (2 * π * (ν 2 / gamma1 q t)) i j := by
  have hb := scale_ratios_bounds hq0 hq1 ht
  set γ₀ := gamma0 q t
  set γ₁ := gamma1 q t
  have hγ₀ : 0 < γ₀ := by linarith [hb.2.2.2.2.2.2.2.1]
  have hγ₁ : 0 < γ₁ := by linarith [hb.2.2.2.1]
  set ν' : E3 := WithLp.toLp 2 ![ν 0 / γ₀, ν 1 / γ₁, ν 2 / γ₁]
  have hinn : ∀ Δ : E3, inner ℝ Δ ν = inner ℝ (scaleDiag γ₀ γ₁ Δ) ν' := fun Δ => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_three, star_trivial, scaleDiag, ν',
      WithLp.equiv_symm_pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    field_simp [hγ₀.ne', hγ₁.ne']
    ring
  have hdet : |(LinearMap.toMatrix' (scaleDiagCLM γ₀ γ₁).toLinearMap).det| = γ₀ * γ₁ ^ 2 := by
    have hmat : LinearMap.toMatrix' (scaleDiagCLM γ₀ γ₁).toLinearMap =
        Matrix.diagonal ![γ₀, γ₁, γ₁] := by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [scaleDiagCLM, scaleDiag, Matrix.toMatrix'_apply, Matrix.diagonal]
    rw [hmat, Matrix.det_diagonal, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    rw [abs_of_pos (by positivity)]; ring
  -- Change variable `Δ' = scaleDiag γ₀ γ₁ Δ` via `integral_image_eq_integral_abs_det_fderiv_smul`
  -- using `e3ToProd` (or directly `Measure.integral_comp_linearMap`).
  have hcov : ∫ Δ : E3,
      ((γ₀ * γ₁ ^ 2 * cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
          (fun μ => psiCut ε μ ^ 2) i j (scaleDiag γ₀ γ₁ Δ) : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ (scaleDiag γ₀ γ₁ Δ) ν') : ℂ) =
      ∫ Δ' : E3,
        ((cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
            (fun μ => psiCut ε μ ^ 2) i j Δ' : ℝ) : ℂ) *
          (Real.fourierChar (inner ℝ Δ' ν') : ℂ) := by
    let e := EuclideanSpace.equiv (Fin 3) ℝ
    let T : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
      LinearEquiv.ofLinear
        (Matrix.toLin' (Matrix.diagonal ![γ₀, γ₁, γ₁]))
        (Matrix.toLin' (Matrix.diagonal ![γ₀⁻¹, γ₁⁻¹, γ₁⁻¹]))
        (by ext v m; fin_cases m <;> simp [Matrix.mulVec, dotProduct, hγ₀.ne', hγ₁.ne'])
        (by ext v m; fin_cases m <;> simp [Matrix.mulVec, dotProduct, hγ₀.ne', hγ₁.ne'])
    have hmp := (EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)).symm
    have hcov1 : ∀ g : E3 → ℂ, ∫ Δ : E3, g Δ = ∫ x : Fin 3 → ℝ, g (e.symm x) := fun g =>
      (hmp.integral_comp' g).symm
    rw [hcov1, hcov1]
    have hdetT : |(T.toLinearMap).det| = γ₀ * γ₁ ^ 2 := by
      have hm : LinearMap.det T.toLinearMap = (Matrix.diagonal ![γ₀, γ₁, γ₁]).det := by
        simpa [T] using LinearMap.det_toLin' (Matrix.diagonal ![γ₀, γ₁, γ₁])
      rw [hm, Matrix.det_diagonal, Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      rw [abs_of_pos (by positivity)]; ring
    have hlin := MeasureTheory.integral_comp_abs_det_smul_of_linearEquiv T
      (fun y : Fin 3 → ℝ =>
        ((cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
            (fun μ => psiCut ε μ ^ 2) i j (e.symm y) : ℝ) : ℂ) *
          (Real.fourierChar (inner ℝ (e.symm y) ν') : ℂ))
    rw [hdetT] at hlin
    convert hlin using 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hTx : e.symm (T x) = scaleDiag γ₀ γ₁ (e.symm x) := by
      ext m; fin_cases m <;> simp [T, e, scaleDiag, Matrix.mulVec, dotProduct]
    rw [hTx]; simp [Complex.real_smul, mul_assoc]
  have hF0 : 0 < F := one_pos.trans_le hF
  have hchi_cont : Continuous (chiScale F) := by
    unfold chiScale; exact (contDiff_psiCut (by positivity)).continuous
  have hpsi_cont : Continuous (fun μ => psiCut ε μ ^ 2) := (contDiff_psiCut hε).continuous.pow 2
  have hpsi_even : ∀ μ, psiCut ε (-μ) ^ 2 = psiCut ε μ ^ 2 := fun μ => by
    rw [ScatCutKernelFourier3D.psiCut_even]
  have hpsi_bd : ∀ μ, |psiCut ε μ ^ 2| ≤ 1 := fun μ => by
    rw [abs_of_nonneg (sq_nonneg _)]
    have h1 := ScatCutKernelFourier3D.psiCut_nonneg ε μ
    have h2 := ScatCutKernelFourier3D.psiCut_le_one ε μ
    nlinarith
  calc ∫ Δ : E3, ((scaleCutKernel F q a₁ a₂ b t ε i j Δ : ℝ) : ℂ) *
          (Real.fourierChar (inner ℝ Δ ν) : ℂ)
      = ∫ Δ : E3,
          ((γ₀ * γ₁ ^ 2 * cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
              (fun μ => psiCut ε μ ^ 2) i j (scaleDiag γ₀ γ₁ Δ) : ℝ) : ℂ) *
            (Real.fourierChar (inner ℝ (scaleDiag γ₀ γ₁ Δ) ν') : ℂ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun Δ => ?_)
        rw [hinn Δ]; rfl
    _ = ∫ Δ' : E3,
          ((cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
              (fun μ => psiCut ε μ ^ 2) i j Δ' : ℝ) : ℂ) *
            (Real.fourierChar (inner ℝ Δ' ν') : ℂ) := hcov
    _ = scatCutMatSym F a₁ a₂ b (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
          (2 * π * ν' 0) (2 * π * ν' 1) (2 * π * ν' 2) i j :=
        fourier_cutNormalKernel hF0 hκmin (by unfold chiScaleRadius; positivity) hbend
          hchi_cont hpsi_cont hpsi_even zero_le_one hpsi_bd i j ν'
    _ = _ := by
        simp [ν', γ₀, γ₁]

/-- Scaled cylindrical density `H_sc(q, c', θ; κ, t, r') = γ₀(q,t) · cylKernelH(κ, σ(q,t) c', θ, γ₁(q,t) r')`. -/
def cylKernelHSc (F ε q : ℝ) (i j : Fin 6) (c' θ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  gamma0 q p.2.1 * cylKernelH F ε i j p.1 (sigma q p.2.1 * c') θ (gamma1 q p.2.1 * p.2.2)

/-- Exact `(c', r')` rescaling of `ScatBendCylDeriv3D.scatCutMatSym_eq_cyl_integral`:
keeps the literal frequency phase `2π i r' (c' ν₀ + ν₁ cos θ + ν₂ sin θ)` with zero `ν` in `cylKernelHSc`. -/
theorem scaleCutMatSym_eq_cyl_integral {F κ_min κ_max q a₁ a₂ b t ε : ℝ} (hF : 1 ≤ F)
    (hκmin : 0 < κ_min) (hε : 0 < ε) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ht : |t| ≤ 1 / 4)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (i j : Fin 6) (ν : E3) :
    scatCutMatSym F a₁ a₂ b (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
        (2 * π * (ν 0 / gamma0 q t)) (2 * π * (ν 1 / gamma1 q t))
        (2 * π * (ν 2 / gamma1 q t)) i j =
      (1 / 2 : ℂ) * ∫ θ in Ioc (0 : ℝ) (2 * π), ∫ c' : ℝ, ∫ r' : ℝ,
        ((cylKernelHSc F ε q i j c' θ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ), t, r') : ℝ) : ℂ) *
          Complex.exp ((2 * π * r' *
            (c' * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) * Complex.I) := by
  have hb := scale_ratios_bounds hq0 hq1 ht
  set γ₀ := gamma0 q t
  set γ₁ := gamma1 q t
  set σ := sigma q t
  have hγ₀ : 0 < γ₀ := by linarith [hb.2.2.2.2.2.2.2.1]
  have hγ₁ : 0 < γ₁ := by linarith [hb.2.2.2.1]
  have hσ : 0 < σ := by linarith [hb.2.2.2.2.2.1]
  have hγ₀_eq : γ₀ = γ₁ * σ := rfl
  set ν' : E3 := WithLp.toLp 2 ![ν 0 / γ₀, ν 1 / γ₁, ν 2 / γ₁]
  have hbase := scatCutMatSym_eq_cyl_integral hF hκmin hε hbend i j ν'
  have hν' : ν' 0 = ν 0 / γ₀ ∧ ν' 1 = ν 1 / γ₁ ∧ ν' 2 = ν 2 / γ₁ := by
    refine ⟨by simp [ν'], by simp [ν'], by simp [ν']⟩
  rw [hν'.1, hν'.2.1, hν'.2.2] at hbase
  rw [hbase]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
  -- Change variable `c = σ * c'` (`dc = σ dc'`) and `r = γ₁ * r'` (`dr = γ₁ dr'`), `σ * γ₁ = γ₀`!
  have hc_cov := MeasureTheory.integral_comp_mul_left
    (f := fun c : ℝ => ∫ r : ℝ,
      ((cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) c θ r : ℝ) : ℂ) *
        Complex.exp ((2 * π * r *
          (c * (ν 0 / γ₀) + (ν 1 / γ₁) * Real.cos θ + (ν 2 / γ₁) * Real.sin θ) : ℝ) * Complex.I))
    σ
  have hσ_pos_inv : |σ|⁻¹ = σ⁻¹ := by rw [abs_of_pos hσ]
  rw [hσ_pos_inv] at hc_cov
  have h1 : ∫ c : ℝ, ∫ r : ℝ,
        ((cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) c θ r : ℝ) : ℂ) *
          Complex.exp ((2 * π * r *
            (c * (ν 0 / γ₀) + (ν 1 / γ₁) * Real.cos θ + (ν 2 / γ₁) * Real.sin θ) : ℝ) * Complex.I) =
      ∫ c' : ℝ, (σ : ℂ) * ∫ r : ℝ,
        ((cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) (σ * c') θ r : ℝ) : ℂ) *
          Complex.exp ((2 * π * r *
            ((σ * c') * (ν 0 / γ₀) + (ν 1 / γ₁) * Real.cos θ +
              (ν 2 / γ₁) * Real.sin θ) : ℝ) * Complex.I) := by
    rw [integral_const_mul]
    have hmul : (σ : ℂ) * (σ⁻¹ • ∫ c : ℝ, _) = ∫ c : ℝ, _ := by
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hσ.ne',
        Complex.ofReal_one, one_mul]
    rw [← hc_cov] at hmul
    exact hmul.symm
  rw [h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c' => ?_)
  have hr_cov := MeasureTheory.integral_comp_mul_left
    (f := fun r : ℝ =>
      ((cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) (σ * c') θ r : ℝ) : ℂ) *
        Complex.exp ((2 * π * r *
          ((σ * c') * (ν 0 / γ₀) + (ν 1 / γ₁) * Real.cos θ +
            (ν 2 / γ₁) * Real.sin θ) : ℝ) * Complex.I))
    γ₁
  rw [abs_of_pos hγ₁] at hr_cov
  have h2 : ∫ r : ℝ,
        ((cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) (σ * c') θ r : ℝ) : ℂ) *
          Complex.exp ((2 * π * r *
            ((σ * c') * (ν 0 / γ₀) + (ν 1 / γ₁) * Real.cos θ +
              (ν 2 / γ₁) * Real.sin θ) : ℝ) * Complex.I) =
      (γ₁ : ℂ) * ∫ r' : ℝ,
        ((cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) (σ * c') θ (γ₁ * r') : ℝ) : ℂ) *
          Complex.exp ((2 * π * (γ₁ * r') *
            ((σ * c') * (ν 0 / γ₀) + (ν 1 / γ₁) * Real.cos θ +
              (ν 2 / γ₁) * Real.sin θ) : ℝ) * Complex.I) := by
    have hmul : (γ₁ : ℂ) * (γ₁⁻¹ • ∫ r : ℝ, _) = ∫ r : ℝ, _ := by
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hγ₁.ne',
        Complex.ofReal_one, one_mul]
    rw [← hr_cov] at hmul
    exact hmul.symm
  rw [h2, ← mul_assoc, ← Complex.ofReal_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r' => ?_)
  have hphase : 2 * π * (γ₁ * r') *
      ((σ * c') * (ν 0 / γ₀) + (ν 1 / γ₁) * Real.cos θ + (ν 2 / γ₁) * Real.sin θ) =
      2 * π * r' * (c' * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) := by
    rw [hγ₀_eq]; field_simp [hγ₁.ne', hσ.ne']; ring
  rw [hphase]; unfold cylKernelHSc
  have hγ : σ * γ₁ = γ₀ := by rw [hγ₀_eq]; ring
  simp only [γ₀, γ₁, σ] at hγ ⊢
  rw [← mul_assoc, ← Complex.ofReal_mul, hγ]

end ScaledSymbol

/-! ## Section 3: Uniform `n ≤ 8` Derivative Bounds on `cylKernelHSc` & `k ≤ 6` `E4` Symbol Bound -/

section ScaleBendDerivs

/-- Uniform `n ≤ 8` derivative bound on `cylKernelHSc F ε q i j c' θ` in `(κ, t, r') ∈ ℝ × ℝ × ℝ`,
with explicit Gaussian decay in `(c', r')`, uniform over `q ∈ [0, 1]`, `κ ∈ [κ_min/2, 2 κ_max]`,
`|t| ≤ 1/4`, and all `c', θ, r' ∈ ℝ`. -/
theorem norm_iteratedFDeriv_cylKernelHSc_le {F κ_min κ_max ε : ℝ} (hF : 1 ≤ F)
    (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hε : 0 < ε) :
    ∃ (M a' b' : ℝ), 0 < M ∧ 0 < a' ∧ 0 < b' ∧
      ∀ {q : ℝ}, 0 ≤ q → q ≤ 1 → ∀ (i j : Fin 6) (c' θ : ℝ),
        let U : Set (ℝ × ℝ × ℝ) := Ioo (κ_min / 3) (3 * κ_max) ×ˢ (Ioo (-1 / 3) (1 / 3) ×ˢ univ)
        ContDiffOn ℝ 8 (cylKernelHSc F ε q i j c' θ) U ∧
        ∀ n ≤ 8, ∀ κ ∈ Icc (κ_min / 2) (2 * κ_max), ∀ t, |t| ≤ 1 / 4 → ∀ r' : ℝ,
          ‖iteratedFDeriv ℝ n (cylKernelHSc F ε q i j c' θ) (κ, t, r')‖ ≤
            M * rexp (-a' * c' ^ 2 - b' * r' ^ 2) := by
  have hF0 : 0 < F := one_pos.trans_le hF
  obtain ⟨M_g, hMg, hScale⟩ := contDiffOn_scale_ratios_bounds
  obtain ⟨hcd_χ, Cχ, hCχ, hbd_χ⟩ := chiMoment_div_deriv_bound_N 8 hF0 hκmin hκle
  -- Compactly supported `C^∞` `gψ(v) = psiCut ε v ^ 2` has global `n ≤ 8` derivative bound `Mψ`
  have hcd_ψ2 : ContDiff ℝ ∞ (fun v => psiCut ε v ^ 2) := (contDiff_psiCut hε).pow 2
  have hex_ψ : ∃ Mψ : ℝ, 0 < Mψ ∧ ∀ m ≤ 8, ∀ v : ℝ,
      ‖iteratedFDeriv ℝ m (fun y => psiCut ε y ^ 2) v‖ ≤ Mψ := by
    have hbd_each : ∀ m : Fin 9, ∃ B : ℝ, ∀ v : ℝ,
        ‖iteratedFDeriv ℝ m.1 (fun y => psiCut ε y ^ 2) v‖ ≤ B := fun m => by
      have hcont : Continuous (fun v => ‖iteratedFDeriv ℝ m.1 (fun y => psiCut ε y ^ 2) v‖) :=
        (hcd_ψ2.continuous_iteratedFDeriv (by simp)).norm
      obtain ⟨B, hB⟩ := isCompact_Icc (a := -ε) (b := ε) |>.exists_bound_of_continuousOn
        hcont.continuousOn
      refine ⟨max B 0, fun v => ?_⟩
      by_cases hv : |v| ≤ ε
      · exact ((Real.norm_of_nonneg (norm_nonneg _)) ▸ hB v ⟨by linarith [(abs_le.1 hv).1],
          by linarith [(abs_le.1 hv).2]⟩).trans (le_max_left _ _)
      · push Not at hv
        have hev : (fun y => psiCut ε y ^ 2) =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
          have hopen : IsOpen {y : ℝ | ε / 2 < |y|} := isOpen_lt continuous_const continuous_abs
          filter_upwards [hopen.mem_nhds (by linarith : ε / 2 < |v|)] with y hy
          rw [psiCut_eq_zero hε hy.le]; ring
        rw [hev.iteratedFDeriv_eq, iteratedFDeriv_const_zero_apply_zero_or_pos]
        · exact le_max_right _ _
        all_goals simp
    choose B hB using hbd_each
    refine ⟨(∑ m : Fin 9, max (B m) 0) + 1, by positivity, fun m hm v => ?_⟩
    have hm9 : m < 9 := by omega
    have h1 := hB ⟨m, hm9⟩ v
    have h2 : max (B ⟨m, hm9⟩) 0 ≤ ∑ r : Fin 9, max (B r) 0 :=
      Finset.single_le_sum (fun r _ => le_max_right _ _) (Finset.mem_univ ⟨m, hm9⟩)
    linarith [le_max_left (B ⟨m, hm9⟩) 0]
  obtain ⟨Mψ, hMψ, hbd_ψ⟩ := hex_ψ
  -- Set uniform decay exponents `a' = F / (64 * κ_max)`, `b' = F * κ_min / 36`
  set a₀ : ℝ := F / (32 * κ_max)
  set b₀ : ℝ := F * κ_min / 18
  set a' : ℝ := a₀ / 2
  set b' : ℝ := b₀ / 2
  have hκmax : 0 < κ_max := hκmin.trans_le hκle
  have ha₀ : 0 < a₀ := by positivity
  have hb₀ : 0 < b₀ := by positivity
  have ha' : 0 < a' := by positivity
  have hb' : 0 < b' := by positivity
  -- Helper: bound `iteratedFDerivWithin` of a product of two functions on open `U`
  have hprod_bd : ∀ {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) {p : ℝ × ℝ × ℝ} (hp : p ∈ U)
      {f g : ℝ × ℝ × ℝ → ℝ} {Mf Mg : ℝ}, 0 ≤ Mf → 0 ≤ Mg →
      ContDiffOn ℝ 8 f U → ContDiffOn ℝ 8 g U →
      (∀ m ≤ 8, ‖iteratedFDeriv ℝ m f p‖ ≤ Mf) →
      (∀ m ≤ 8, ‖iteratedFDeriv ℝ m g p‖ ≤ Mg) →
      ∀ n ≤ 8, ‖iteratedFDeriv ℝ n (fun x => f x * g x) p‖ ≤ (2 ^ 8 : ℝ) * Mf * Mg := by
    intro U hU p hp f g Mf Mg hMf hMg hf hg hfb hgb n hn
    rw [← iteratedFDerivWithin_of_isOpen hU hp]
    refine (norm_iteratedFDerivWithin_mul_le hf hg hU.uniqueDiffOn hp (by exact_mod_cast hn)).trans ?_
    calc ∑ r ∈ Finset.range (n + 1),
          (n.choose r : ℝ) * ‖iteratedFDerivWithin ℝ r f U p‖ *
            ‖iteratedFDerivWithin ℝ (n - r) g U p‖
        ≤ ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * Mf * Mg := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrn : r ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
          rw [iteratedFDerivWithin_of_isOpen hU hp, iteratedFDerivWithin_of_isOpen hU hp]
          have h1 := hfb r (hrn.trans hn)
          have h2 := hgb (n - r) ((Nat.sub_le n r).trans hn)
          gcongr
      _ = (2 : ℝ) ^ n * Mf * Mg := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
      _ ≤ (2 : ℝ) ^ 8 * Mf * Mg := by gcongr; exact pow_le_pow_right₀ (by norm_num) hn
  -- Helper: composing 1D `f : ℝ → ℝ` with a coordinate projection `L : ℝ × ℝ × ℝ →L[ℝ] ℝ` (`‖L‖ ≤ 1`)
  have hproj_bd : ∀ {U : Set (ℝ × ℝ × ℝ)} {V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
      {L : ℝ × ℝ × ℝ →L[ℝ] ℝ} (hL : ‖L‖ ≤ 1) {f : ℝ → ℝ} {p : ℝ × ℝ × ℝ}
      (hp : p ∈ U) (hLp : L p ∈ V) (hmap : MapsTo L U V)
      (hf : ContDiffOn ℝ 8 f V) {B : ℝ} (hB : 0 ≤ B)
      (hfb : ∀ m ≤ 8, |iteratedDeriv m f (L p)| ≤ B),
      ContDiffOn ℝ 8 (fun x => f (L x)) U ∧
      ∀ n ≤ 8, ‖iteratedFDeriv ℝ n (fun x => f (L x)) p‖ ≤ B := by
    intro U V hU hV L hL f p hp hLp hmap hf B hB hfb
    have hcd : ContDiffOn ℝ 8 (fun x => f (L x)) U := hf.comp L.contDiff.contDiffOn hmap
    refine ⟨hcd, fun n hn => ?_⟩
    have hcdAt : ContDiffAt ℝ n f (L p) := (hf.contDiffAt (hV.mem_nhds hLp)).of_le (by exact_mod_cast hn)
    rw [show (fun x => f (L x)) = f ∘ L from rfl, L.iteratedFDeriv_comp_right hcdAt]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    have hprod1 : ∏ _ : Fin n, ‖L‖ ≤ 1 :=
      (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => hL)).trans (by simp)
    exact (mul_le_mul (hfb n hn) hprod1 (by positivity) hB).trans (by rw [mul_one])
  -- Helper: uniform `n ≤ 8` bound on `κ ↦ (2 * κ)⁻¹` on `[κ_min/2, 2 κ_max]`
  set Kinv : ℝ := (8 : ℕ).factorial * max 1 (2 / κ_min) ^ 9
  have hKinv_pos : 0 < Kinv := by positivity
  -- Absorption constants for polynomial powers up to degree 44 in `|c'|` and `|r'|`
  obtain ⟨Pa, hPa, hPa_bd⟩ := one_add_abs_pow_mul_exp_neg_sq_le 44 ha'
  obtain ⟨Pb, hPb, hPb_bd⟩ := one_add_abs_pow_mul_exp_neg_sq_le 44 hb'
  -- Assemble explicit universal bound `M` (independent of `q, i, j, c', θ, κ, t, r'`)
  set M1 : ℝ := (2 ^ 8 : ℝ) * M_g * Cχ
  set Du1 : ℝ := (2 ^ 8 : ℝ) * ((2 ^ 8 : ℝ) * M_g * M_g) * Kinv
  set Du2 : ℝ := (2 ^ 8 : ℝ) * ((2 ^ 8 : ℝ) * max 1 (2 * κ_max) * ((2 ^ 8 : ℝ) * M_g * M_g)) * 3
  set Du : ℝ := max 1 (2 * F * (Du1 + Du2))
  set M2 : ℝ := (8 : ℕ).factorial * Du ^ 8
  set Dv : ℝ := max 1 (M_g + (2 ^ 8 : ℝ) * ((2 ^ 8 : ℝ) * max 1 (2 * κ_max) * M_g))
  set M3 : ℝ := (8 : ℕ).factorial * (16 * (4 + 4 * κ_max) ^ 2) * Dv ^ 8
  set M5 : ℝ := (8 : ℕ).factorial * Mψ * Dv ^ 8
  set M_poly : ℝ := (2 ^ 32 : ℝ) * M1 * M2 * M3 * M3 * M5
  set M : ℝ := M_poly * Pa * Pb
  have hM : 0 < M := by positivity
  refine ⟨M, a', b', hM, ha', hb', fun {q} hq0 hq1 i j c' θ => ?_⟩
  obtain ⟨hcd_g1, hcd_sig, hcd_g0, hbd_g⟩ := hScale hq0 hq1
  set U : Set (ℝ × ℝ × ℝ) := Ioo (κ_min / 3) (3 * κ_max) ×ˢ (Ioo (-1 / 3) (1 / 3) ×ˢ univ)
  have hU : IsOpen U := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ)
  set Lκ : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  set Lt : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  set Lr : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hLκ : ‖Lκ‖ ≤ 1 := ContinuousLinearMap.opNorm_fst_le _ _ _
  have hLt : ‖Lt‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ (ContinuousLinearMap.opNorm_fst_le _ _ _) (norm_nonneg _)
      (ContinuousLinearMap.opNorm_snd_le _ _ _))
  have hLr : ‖Lr‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ (ContinuousLinearMap.opNorm_snd_le _ _ _) (norm_nonneg _)
      (ContinuousLinearMap.opNorm_snd_le _ _ _))
  -- Define the 5 smooth factors on `U`
  let f1 : ℝ × ℝ × ℝ → ℝ := fun p =>
    gamma0 q p.2.1 * (chiMoment F (chiScaleRadius F) (chiScale F) p.1 / p.1)
  let uFn : ℝ × ℝ × ℝ → ℝ := fun p =>
    -F * ((sigma q p.2.1 ^ 2 * (2 * p.1)⁻¹) * c' ^ 2 +
      ((p.1 * gamma1 q p.2.1 ^ 2) * (1 / 2)) * p.2.2 ^ 2)
  let f2 : ℝ × ℝ × ℝ → ℝ := fun p => rexp (uFn p)
  let vMinus : ℝ × ℝ × ℝ → ℝ := fun p => sigma q p.2.1 * c' - p.1 * gamma1 q p.2.1 * p.2.2
  let vPlus : ℝ × ℝ × ℝ → ℝ := fun p => sigma q p.2.1 * c' + p.1 * gamma1 q p.2.1 * p.2.2
  let f3 : ℝ × ℝ × ℝ → ℝ := fun p => kernelTensorVec (vMinus p) (Real.cos θ) (Real.sin θ) i
  let f4 : ℝ × ℝ × ℝ → ℝ := fun p => kernelTensorVec (vPlus p) (Real.cos θ) (Real.sin θ) j
  let f5 : ℝ × ℝ × ℝ → ℝ := fun p => psiCut ε (vMinus p) ^ 2
  have hH_eq : cylKernelHSc F ε q i j c' θ = fun p => f1 p * f2 p * f3 p * f4 p * f5 p := by
    ext p; unfold cylKernelHSc cylKernelH
    dsimp only [f1, f2, f3, f4, f5, uFn, vMinus, vPlus]
    rw [div_eq_mul_inv]; ring
  have hcd_p1 : ContDiffOn ℝ 8 (fun p : ℝ × ℝ × ℝ => p.1) U := Lκ.contDiff.contDiffOn
  have hcd_p3 : ContDiffOn ℝ 8 (fun p : ℝ × ℝ × ℝ => p.2.2) U := Lr.contDiff.contDiffOn
  have hcd_g1U : ContDiffOn ℝ 8 (fun p : ℝ × ℝ × ℝ => gamma1 q p.2.1) U :=
    hcd_g1.comp Lt.contDiff.contDiffOn fun p hp => hp.2.1
  have hcd_sigU : ContDiffOn ℝ 8 (fun p : ℝ × ℝ × ℝ => sigma q p.2.1) U :=
    hcd_sig.comp Lt.contDiff.contDiffOn fun p hp => hp.2.1
  have hcd_g0U : ContDiffOn ℝ 8 (fun p : ℝ × ℝ × ℝ => gamma0 q p.2.1) U :=
    hcd_g0.comp Lt.contDiff.contDiffOn fun p hp => hp.2.1
  have hcd_χU : ContDiffOn ℝ 8
      (fun p : ℝ × ℝ × ℝ => chiMoment F (chiScaleRadius F) (chiScale F) p.1 / p.1) U :=
    hcd_χ.comp Lκ.contDiff.contDiffOn fun p hp => (by linarith [hp.1.1] : 0 < p.1)
  have hcd_inv2U : ContDiffOn ℝ 8 (fun p : ℝ × ℝ × ℝ => (2 * p.1)⁻¹) U :=
    (contDiffOn_const.mul hcd_p1).inv fun p hp => by linarith [hp.1.1]
  have hcd_f1 : ContDiffOn ℝ 8 f1 U := hcd_g0U.mul hcd_χU
  have hcd_u : ContDiffOn ℝ 8 uFn U :=
    contDiffOn_const.mul
      ((((hcd_sigU.mul hcd_sigU).mul hcd_inv2U).mul contDiffOn_const).add
        (((hcd_p1.mul (hcd_g1U.mul hcd_g1U)).mul contDiffOn_const).mul (hcd_p3.mul hcd_p3)))
  have hcd_f2 : ContDiffOn ℝ 8 f2 U := Real.contDiff_exp.contDiffOn.comp hcd_u (mapsTo_univ _ _)
  have hcd_vm : ContDiffOn ℝ 8 vMinus U :=
    (hcd_sigU.mul contDiffOn_const).sub ((hcd_p1.mul hcd_g1U).mul hcd_p3)
  have hcd_vp : ContDiffOn ℝ 8 vPlus U :=
    (hcd_sigU.mul contDiffOn_const).add ((hcd_p1.mul hcd_g1U).mul hcd_p3)
  have hcd_ktv : ∀ (idx : Fin 6),
      ContDiff ℝ ∞ (fun v : ℝ => kernelTensorVec v (Real.cos θ) (Real.sin θ) idx) := by
    intro idx; fin_cases idx <;> (unfold kernelTensorVec; fun_prop)
  have hcd_f3 : ContDiffOn ℝ 8 f3 U :=
    ((hcd_ktv i).contDiffOn.of_le (by simp)).comp hcd_vm (mapsTo_univ _ _)
  have hcd_f4 : ContDiffOn ℝ 8 f4 U :=
    ((hcd_ktv j).contDiffOn.of_le (by simp)).comp hcd_vp (mapsTo_univ _ _)
  have hcd_f5 : ContDiffOn ℝ 8 f5 U :=
    (hcd_ψ2.contDiffOn.of_le (by simp)).comp hcd_vm (mapsTo_univ _ _)
  have hcd_all : ContDiffOn ℝ 8 (cylKernelHSc F ε q i j c' θ) U := by
    rw [hH_eq]; exact (((hcd_f1.mul hcd_f2).mul hcd_f3).mul hcd_f4).mul hcd_f5
  refine ⟨hcd_all, fun n hn κ hκ t ht r' => ?_⟩
  set p : ℝ × ℝ × ℝ := (κ, t, r')
  have hpU : p ∈ U := by
    refine ⟨⟨by linarith [hκ.1], by linarith [hκ.2]⟩,
      ⟨⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩, trivial⟩⟩
  have hsc := scale_ratios_bounds hq0 hq1 ht
  have hc1 : 1 ≤ 1 + |c'| := by linarith [abs_nonneg c']
  have hr1 : 1 ≤ 1 + |r'| := by linarith [abs_nonneg r']
  have hcr1 : 1 ≤ (1 + |c'|) * (1 + |r'|) := one_le_mul_of_one_le_of_one_le hc1 hr1
  -- Bound each of `f1, f2, f3, f4, f5` up to order 8 at `p`
  have hbd_g1p : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m (fun x : ℝ × ℝ × ℝ => gamma1 q x.2.1) p‖ ≤ M_g :=
    (hproj_bd hU isOpen_Ioo hLt hpU hpU.2.1 (fun x hx => hx.2.1) hcd_g1 hMg.le
      (fun m hm => (hbd_g m hm t ht).1)).2
  have hbd_sigp : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m (fun x : ℝ × ℝ × ℝ => sigma q x.2.1) p‖ ≤ M_g :=
    (hproj_bd hU isOpen_Ioo hLt hpU hpU.2.1 (fun x hx => hx.2.1) hcd_sig hMg.le
      (fun m hm => (hbd_g m hm t ht).2.1)).2
  have hbd_g0p : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m (fun x : ℝ × ℝ × ℝ => gamma0 q x.2.1) p‖ ≤ M_g :=
    (hproj_bd hU isOpen_Ioo hLt hpU hpU.2.1 (fun x hx => hx.2.1) hcd_g0 hMg.le
      (fun m hm => (hbd_g m hm t ht).2.2)).2
  have hbd_χp : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m
      (fun x : ℝ × ℝ × ℝ => chiMoment F (chiScaleRadius F) (chiScale F) x.1 / x.1) p‖ ≤ Cχ :=
    (hproj_bd hU isOpen_Ioi hLκ hpU (by linarith [hκ.1]) (fun x hx => by linarith [hx.1.1])
      hcd_χ hCχ.le (fun m hm => hbd_χ m hm κ hκ.1 hκ.2)).2
  have hbd_f1 : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m f1 p‖ ≤ M1 :=
    hprod_bd hU hpU hMg.le hCχ.le hcd_g0U hcd_χU hbd_g0p hbd_χp
  have hbd_p1 : ∀ m ≤ 8,
      ‖iteratedFDeriv ℝ m (fun x : ℝ × ℝ × ℝ => x.1) p‖ ≤ max 1 (2 * κ_max) := by
    intro m _
    cases m with
    | zero =>
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (by linarith [hκ.1])]
      exact hκ.2.trans (le_max_right _ _)
    | succ m =>
      cases m with
      | zero =>
        rw [norm_iteratedFDeriv_one, show (fun x : ℝ × ℝ × ℝ => x.1) = Lκ from rfl, Lκ.fderiv]
        exact hLκ.trans (le_max_left _ _)
      | succ m =>
        rw [show (fun x : ℝ × ℝ × ℝ => x.1) = Lκ from rfl,
          Lκ.iteratedFDeriv_of_ge_two (by omega), norm_zero]
        positivity
  have hbd_p3 : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m (fun x : ℝ × ℝ × ℝ => x.2.2) p‖ ≤ 1 + |r'| := by
    intro m _
    cases m with
    | zero => rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; linarith
    | succ m =>
      cases m with
      | zero =>
        rw [norm_iteratedFDeriv_one, show (fun x : ℝ × ℝ × ℝ => x.2.2) = Lr from rfl, Lr.fderiv]
        linarith [hLr, abs_nonneg r']
      | succ m =>
        rw [show (fun x : ℝ × ℝ × ℝ => x.2.2) = Lr from rfl,
          Lr.iteratedFDeriv_of_ge_two (by omega), norm_zero]
        positivity
  have hbd_p3_sq : ∀ m ≤ 8,
      ‖iteratedFDeriv ℝ m (fun x : ℝ × ℝ × ℝ => x.2.2 * x.2.2) p‖ ≤ 3 * (1 + |r'|) ^ 2 := by
    intro m _
    cases m with
    | zero =>
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, ← sq, abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_abs r', abs_nonneg r']
    | succ m =>
      cases m with
      | zero =>
        rw [norm_iteratedFDeriv_one]
        have hd : HasFDerivAt (fun x : ℝ × ℝ × ℝ => Lr x * Lr x) ((2 * r') • Lr) p := by
          simpa [two_mul, add_smul] using (Lr.hasFDerivAt.mul Lr.hasFDerivAt)
        rw [show (fun x : ℝ × ℝ × ℝ => x.2.2 * x.2.2) = fun x => Lr x * Lr x from rfl,
          hd.fderiv, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        have : 2 * |r'| * ‖Lr‖ ≤ 2 * |r'| := mul_le_of_le_one_right (by positivity) hLr
        nlinarith [abs_nonneg r']
      | succ m =>
        have h1 : fderiv ℝ (fun x : ℝ × ℝ × ℝ => x.2.2 * x.2.2) =
            ((ContinuousLinearMap.smulRight (2 • Lr) Lr) :
              (ℝ × ℝ × ℝ) →L[ℝ] ((ℝ × ℝ × ℝ) →L[ℝ] ℝ)) := by
          ext x v
          have hd : HasFDerivAt (fun y : ℝ × ℝ × ℝ => Lr y * Lr y) ((2 * Lr x) • Lr) x := by
            simpa [two_mul, add_smul] using (Lr.hasFDerivAt.mul Lr.hasFDerivAt)
          rw [show (fun y : ℝ × ℝ × ℝ => y.2.2 * y.2.2) = fun y => Lr y * Lr y from rfl, hd.fderiv]
          simp [mul_assoc]
        cases m with
        | zero =>
          rw [iteratedFDeriv_succ_eq_comp_left, LinearIsometryEquiv.norm_map, h1,
            ContinuousLinearMap.fderiv]
          have hn : ‖ContinuousLinearMap.smulRight (2 • Lr) Lr‖ ≤ 2 := by
            refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
            simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
              norm_smul, Real.norm_eq_abs]
            calc |2 * Lr v| * ‖Lr‖ = 2 * |Lr v| * ‖Lr‖ := by rw [abs_mul, abs_of_pos two_pos]
              _ ≤ 2 * (‖Lr‖ * ‖v‖) * 1 := by gcongr; exact Lr.le_opNorm v
              _ ≤ 2 * (1 * ‖v‖) * 1 := by gcongr
              _ = 2 * ‖v‖ := by ring
          nlinarith [abs_nonneg r']
        | succ m =>
          rw [iteratedFDeriv_succ_eq_comp_left, LinearIsometryEquiv.norm_map, h1,
            ContinuousLinearMap.iteratedFDeriv_of_ge_two _ (by omega), norm_zero]
          positivity
  have hbd_invκ : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m (fun x : ℝ × ℝ × ℝ => (2 * x.1)⁻¹) p‖ ≤ Kinv := by
    have hcd_inv2 : ContDiffOn ℝ 8 (fun y : ℝ => (2 * y)⁻¹) (Ioi 0) :=
      (contDiffOn_const.mul contDiffOn_id).inv fun y hy => by linarith [hy]
    refine (hproj_bd hU isOpen_Ioi hLκ hpU (by linarith [hκ.1]) (fun x hx => by linarith [hx.1.1])
      hcd_inv2 hKinv_pos.le fun m hm => ?_).2
    have hinv_eq : (fun y : ℝ => (2 * y)⁻¹) = fun y => (1 / 2 : ℝ) * y⁻¹ := by ext y; field_simp
    rw [hinv_eq, iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hderiv : ∀ s : ℕ, ∀ z ∈ Ioi (0 : ℝ),
        iteratedDeriv s (fun w : ℝ => w⁻¹) z =
          (-1 : ℝ) ^ s * (s.factorial : ℝ) * z ^ (-(s + 1 : ℤ)) := by
      intro s
      induction s with
      | zero => intro z _; simp [zpow_neg_one]
      | succ s ihs =>
        intro z hz
        rw [iteratedDeriv_succ]
        have hev : iteratedDeriv s (fun w : ℝ => w⁻¹) =ᶠ[𝓝 z]
            fun w => (-1 : ℝ) ^ s * (s.factorial : ℝ) * w ^ (-(s + 1 : ℤ)) := by
          filter_upwards [isOpen_Ioi.mem_nhds hz] with w hw; exact ihs w hw
        rw [hev.deriv_eq]
        have hd := hasDerivAt_zpow (-(s + 1 : ℤ)) z (Or.inl hz.ne')
        rw [(hd.const_mul _).deriv,
          show (-(s + 1 : ℤ) - 1 : ℤ) = -((s + 1 : ℕ) + 1 : ℤ) by omega, Nat.factorial_succ]
        push_cast; ring
    rw [hderiv m κ (by linarith [hκ.1]), zpow_neg, zpow_natCast,
      show (-1 : ℝ) ^ m * (m.factorial : ℝ) * (κ ^ (m + 1))⁻¹ =
        (-1 : ℝ) ^ m * (m.factorial : ℝ) / κ ^ (m + 1) by ring,
      abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (pow_pos (by linarith [hκ.1]) _)]
    have hfac : (m.factorial : ℝ) ≤ (8 : ℕ).factorial := Nat.cast_le.2 (Nat.factorial_le hm)
    have hκp : (κ_min / 2) ^ (m + 1) ≤ κ ^ (m + 1) := pow_le_pow_left₀ (by positivity) hκ.1 _
    have h1 : (m.factorial : ℝ) / κ ^ (m + 1) ≤ (8 : ℕ).factorial * (2 / κ_min) ^ (m + 1) := by
      rw [div_le_iff₀ (pow_pos (by linarith [hκ.1]) _)]
      calc (m.factorial : ℝ) ≤ (8 : ℕ).factorial * 1 := by linarith
        _ = (8 : ℕ).factorial * ((2 / κ_min) ^ (m + 1) * (κ_min / 2) ^ (m + 1)) := by
          rw [← mul_pow, show (2 / κ_min) * (κ_min / 2) = 1 by field_simp [hκmin.ne'], one_pow]
        _ ≤ (8 : ℕ).factorial * ((2 / κ_min) ^ (m + 1) * κ ^ (m + 1)) := by gcongr
        _ = _ := by ring
    have h2 : (2 / κ_min) ^ (m + 1) ≤ max 1 (2 / κ_min) ^ 9 :=
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (by omega))
    calc (1 / 2 : ℝ) * ((m.factorial : ℝ) / κ ^ (m + 1))
        ≤ (m.factorial : ℝ) / κ ^ (m + 1) := by
          have : 0 ≤ (m.factorial : ℝ) / κ ^ (m + 1) := by
            have : 0 < κ := by linarith [hκ.1]; positivity
          linarith
      _ ≤ (8 : ℕ).factorial * (2 / κ_min) ^ (m + 1) := h1
      _ ≤ Kinv := by dsimp only [Kinv]; gcongr
  -- Bound `uFn` derivatives up to order 8
  have hbd_u : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m uFn p‖ ≤ Du * ((1 + |c'|) ^ 2 * (1 + |r'|) ^ 2) := by
    intro m hm
    have hsig2 := hprod_bd hU hpU hMg.le hMg.le hcd_sigU hcd_sigU hbd_sigp hbd_sigp
    have ht1_cd : ContDiffOn ℝ 8 (fun x : ℝ × ℝ × ℝ => sigma q x.2.1 * sigma q x.2.1 * (2 * x.1)⁻¹) U :=
      (hcd_sigU.mul hcd_sigU).mul hcd_inv2U
    have ht1_bd := hprod_bd hU hpU (by positivity) hKinv_pos.le (hcd_sigU.mul hcd_sigU) hcd_inv2U
      hsig2 hbd_invκ
    have hg12 := hprod_bd hU hpU hMg.le hMg.le hcd_g1U hcd_g1U hbd_g1p hbd_g1p
    have hkg12 := hprod_bd hU hpU (by positivity) (by positivity) hcd_p1 (hcd_g1U.mul hcd_g1U)
      hbd_p1 hg12
    have ht2_cd : ContDiffOn ℝ 8
        (fun x : ℝ × ℝ × ℝ => (x.1 * (gamma1 q x.2.1 * gamma1 q x.2.1)) * (x.2.2 * x.2.2)) U :=
      (hcd_p1.mul (hcd_g1U.mul hcd_g1U)).mul (hcd_p3.mul hcd_p3)
    have ht2_bd := hprod_bd hU hpU (by positivity) (by positivity)
      (hcd_p1.mul (hcd_g1U.mul hcd_g1U)) (hcd_p3.mul hcd_p3) hkg12 hbd_p3_sq
    have hu_eq : uFn = fun x =>
        (-F * c' ^ 2) • (sigma q x.2.1 * sigma q x.2.1 * (2 * x.1)⁻¹) +
        (-F / 2) • ((x.1 * (gamma1 q x.2.1 * gamma1 q x.2.1)) * (x.2.2 * x.2.2)) := by
      ext x; dsimp only [uFn]; simp [smul_eq_mul]; ring
    rw [hu_eq, iteratedFDeriv_add
      ((ht1_cd.contDiffAt (hU.mem_nhds hpU)).of_le (by exact_mod_cast hm) |>.const_smul _)
      ((ht2_cd.contDiffAt (hU.mem_nhds hpU)).of_le (by exact_mod_cast hm) |>.const_smul _)]
    refine (norm_add_le _ _).trans ?_
    rw [iteratedFDeriv_const_smul_apply ((ht1_cd.contDiffAt (hU.mem_nhds hpU)).of_le (by exact_mod_cast hm)),
      iteratedFDeriv_const_smul_apply ((ht2_cd.contDiffAt (hU.mem_nhds hpU)).of_le (by exact_mod_cast hm)),
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hca : |-F * c' ^ 2| = F * c' ^ 2 := by
      rw [abs_mul, abs_neg, abs_of_pos hF0, abs_of_nonneg (sq_nonneg _)]
    have hcb : |-F / 2| = F / 2 := by
      rw [abs_div, abs_neg, abs_of_pos hF0, abs_of_pos two_pos]
    rw [hca, hcb]
    have hc2 : c' ^ 2 ≤ (1 + |c'|) ^ 2 * (1 + |r'|) ^ 2 := by
      have : c' ^ 2 ≤ (1 + |c'|) ^ 2 := by nlinarith [sq_abs c', abs_nonneg c']
      nlinarith [one_le_pow₀ hr1 (n := 2)]
    have hr2 : (1 + |r'|) ^ 2 ≤ (1 + |c'|) ^ 2 * (1 + |r'|) ^ 2 := by
      nlinarith [one_le_pow₀ hc1 (n := 2), sq_nonneg (1 + |r'|)]
    have h1 := ht1_bd m hm
    have h2 := ht2_bd m hm
    have hDu : 2 * F * (Du1 + Du2) ≤ Du := le_max_right _ _
    have hsum : F * c' ^ 2 * Du1 + F / 2 * (Du2 * (1 + |r'|) ^ 2) ≤
        Du * ((1 + |c'|) ^ 2 * (1 + |r'|) ^ 2) := by
      have hDu1_nn : 0 ≤ Du1 := by positivity
      have hDu2_nn : 0 ≤ Du2 := by positivity
      nlinarith [hDu, hc2, hr2]
    have hb1 : F * c' ^ 2 * ‖iteratedFDeriv ℝ m _ p‖ ≤ F * c' ^ 2 * Du1 := by
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hb2 : F / 2 * ‖iteratedFDeriv ℝ m _ p‖ ≤ F / 2 * (Du2 * (1 + |r'|) ^ 2) := by
      refine mul_le_mul_of_nonneg_left (h2.trans (le_of_eq ?_)) (by positivity)
      dsimp only [Du2]; ring
    linarith
  -- Bound `f2 = rexp ∘ uFn` via `norm_iteratedFDerivWithin_comp_le`
  have hu_le_neg : uFn p ≤ -(a₀ * c' ^ 2 + b₀ * r' ^ 2) := by
    dsimp only [uFn, p, a₀, b₀]
    have hs_sq : (1 / 4 : ℝ) ≤ sigma q t ^ 2 := by nlinarith [hsc.2.2.2.2.2.1]
    have hg_sq : (4 / 9 : ℝ) ≤ gamma1 q t ^ 2 := by nlinarith [hsc.2.2.2.1]
    have h1 : 1 / (32 * κ_max) ≤ sigma q t ^ 2 * (2 * κ)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by linarith [hκ.1])]
      nlinarith [hκ.2]
    have h2 : κ_min / 18 ≤ κ * gamma1 q t ^ 2 * (1 / 2) := by
      nlinarith [hκ.1, hg_sq]
    have h3 : (1 / (32 * κ_max)) * c' ^ 2 + (κ_min / 18) * r' ^ 2 ≤
        sigma q t ^ 2 * (2 * κ)⁻¹ * c' ^ 2 + κ * gamma1 q t ^ 2 * (1 / 2) * r' ^ 2 := by
      nlinarith [sq_nonneg c', sq_nonneg r']
    nlinarith [hF0]
  have hbd_f2 : ∀ m ≤ 8,
      ‖iteratedFDeriv ℝ m f2 p‖ ≤
        M2 * ((1 + |c'|) ^ 16 * (1 + |r'|) ^ 16) * rexp (-(a₀ * c' ^ 2 + b₀ * r' ^ 2)) := by
    intro m hm
    rw [← iteratedFDerivWithin_of_isOpen hU hpU]
    set D_u := Du * ((1 + |c'|) ^ 2 * (1 + |r'|) ^ 2)
    have hDu_ge1 : 1 ≤ D_u := by
      have : 1 ≤ Du := le_max_left _ _
      have : 1 ≤ (1 + |c'|) ^ 2 * (1 + |r'|) ^ 2 := by nlinarith [one_le_pow₀ hc1 (n := 2), one_le_pow₀ hr1 (n := 2)]
      nlinarith
    have hle := norm_iteratedFDerivWithin_comp_le (g := rexp) (f := uFn) (n := m)
      (s := U) (t := univ) (Real.contDiff_exp.contDiffOn.of_le (by simp)) hcd_u
      (by exact_mod_cast hm) uniqueDiffOn_univ hU.uniqueDiffOn (mapsTo_univ _ _) hpU
      (C := rexp (uFn p)) (D := D_u)
      (fun r _ => by
        rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
          Real.iteratedDeriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
      (fun r hr1 hrm => by
        rw [iteratedFDerivWithin_of_isOpen hU hpU]
        exact (hbd_u r (hrm.trans hm)).trans
          (by calc D_u = D_u ^ 1 := (pow_one _).symm
                _ ≤ D_u ^ r := pow_le_pow_right₀ hDu_ge1 hr1))
    have hfac : (m.factorial : ℝ) ≤ (8 : ℕ).factorial := Nat.cast_le.2 (Nat.factorial_le hm)
    have hDpow : D_u ^ m ≤ D_u ^ 8 := pow_le_pow_right₀ hDu_ge1 hm
    have hexp : rexp (uFn p) ≤ rexp (-(a₀ * c' ^ 2 + b₀ * r' ^ 2)) := Real.exp_le_exp.2 hu_le_neg
    calc ‖iteratedFDerivWithin ℝ m (rexp ∘ uFn) U p‖
        ≤ (m.factorial : ℝ) * rexp (uFn p) * D_u ^ m := hle
      _ ≤ (8 : ℕ).factorial * rexp (-(a₀ * c' ^ 2 + b₀ * r' ^ 2)) * D_u ^ 8 := by gcongr
      _ = M2 * ((1 + |c'|) ^ 16 * (1 + |r'|) ^ 16) * rexp (-(a₀ * c' ^ 2 + b₀ * r' ^ 2)) := by
          dsimp only [M2, D_u]; ring
  -- Bound `vMinus`, `vPlus` derivatives up to order 8
  have hbd_vpm : ∀ (sgn : ℝ), |sgn| = 1 →
      ∀ m ≤ 8, ‖iteratedFDeriv ℝ m
        (fun x : ℝ × ℝ × ℝ => sigma q x.2.1 * c' + sgn * (x.1 * gamma1 q x.2.1 * x.2.2)) p‖ ≤
        Dv * ((1 + |c'|) * (1 + |r'|)) := by
    intro sgn hsgn m hm
    have hkg1 := hprod_bd hU hpU (by positivity) hMg.le hcd_p1 hcd_g1U hbd_p1 hbd_g1p
    have hkg1r_cd : ContDiffOn ℝ 8 (fun x : ℝ × ℝ × ℝ => x.1 * gamma1 q x.2.1 * x.2.2) U :=
      (hcd_p1.mul hcd_g1U).mul hcd_p3
    have hkg1r := hprod_bd hU hpU (by positivity) (by positivity) (hcd_p1.mul hcd_g1U) hcd_p3
      hkg1 hbd_p3
    have hlin : (fun x : ℝ × ℝ × ℝ => sigma q x.2.1 * c' + sgn * (x.1 * gamma1 q x.2.1 * x.2.2)) =
        fun x => c' • sigma q x.2.1 + sgn • (x.1 * gamma1 q x.2.1 * x.2.2) := by
      ext x; simp [smul_eq_mul, mul_comm]
    rw [hlin, iteratedFDeriv_add
      ((hcd_sigU.contDiffAt (hU.mem_nhds hpU)).of_le (by exact_mod_cast hm) |>.const_smul _)
      ((hkg1r_cd.contDiffAt (hU.mem_nhds hpU)).of_le (by exact_mod_cast hm) |>.const_smul _)]
    refine (norm_add_le _ _).trans ?_
    rw [iteratedFDeriv_const_smul_apply ((hcd_sigU.contDiffAt (hU.mem_nhds hpU)).of_le (by exact_mod_cast hm)),
      iteratedFDeriv_const_smul_apply ((hkg1r_cd.contDiffAt (hU.mem_nhds hpU)).of_le (by exact_mod_cast hm)),
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hsgn, one_mul]
    have h1 := hbd_sigp m hm
    have h2 := hkg1r m hm
    have hDv : M_g + (2 ^ 8 : ℝ) * ((2 ^ 8 : ℝ) * max 1 (2 * κ_max) * M_g) ≤ Dv := le_max_right _ _
    have hc_le : |c'| ≤ (1 + |c'|) * (1 + |r'|) := by nlinarith [abs_nonneg c', abs_nonneg r']
    have hr_le : 1 + |r'| ≤ (1 + |c'|) * (1 + |r'|) := by nlinarith [abs_nonneg c', abs_nonneg r']
    calc |c'| * ‖iteratedFDeriv ℝ m _ p‖ + ‖iteratedFDeriv ℝ m _ p‖
        ≤ |c'| * M_g + (2 ^ 8 : ℝ) * ((2 ^ 8 : ℝ) * max 1 (2 * κ_max) * M_g) * (1 + |r'|) := by gcongr
      _ ≤ (M_g + (2 ^ 8 : ℝ) * ((2 ^ 8 : ℝ) * max 1 (2 * κ_max) * M_g)) *
            ((1 + |c'|) * (1 + |r'|)) := by
          have : 0 ≤ (2 ^ 8 : ℝ) * ((2 ^ 8 : ℝ) * max 1 (2 * κ_max) * M_g) := by positivity
          nlinarith
      _ ≤ Dv * ((1 + |c'|) * (1 + |r'|)) := by gcongr
  have hbd_vm : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m vMinus p‖ ≤ Dv * ((1 + |c'|) * (1 + |r'|)) := by
    have heq : vMinus = fun x => sigma q x.2.1 * c' + (-1 : ℝ) * (x.1 * gamma1 q x.2.1 * x.2.2) := by
      ext x; dsimp only [vMinus]; ring
    rw [heq]; exact hbd_vpm (-1) (by norm_num)
  have hbd_vp : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m vPlus p‖ ≤ Dv * ((1 + |c'|) * (1 + |r'|)) := by
    have heq : vPlus = fun x => sigma q x.2.1 * c' + (1 : ℝ) * (x.1 * gamma1 q x.2.1 * x.2.2) := by
      ext x; dsimp only [vPlus]; ring
    rw [heq]; exact hbd_vpm 1 (by norm_num)
  -- Bound `kernelTensorVec` derivatives in `v`: for any `idx : Fin 6`, `≤ 4 * (1 + |v|)^2`
  have hktv_bd : ∀ (idx : Fin 6) (r : ℕ) (v : ℝ),
      ‖iteratedFDeriv ℝ r (fun y => kernelTensorVec y (Real.cos θ) (Real.sin θ) idx) v‖ ≤
        16 * (1 + |v|) ^ 2 := by
    intro idx r v
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    have hcs : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have hsn : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    have hsq2 : |√2| ≤ 2 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have hpoly : ∀ (a b c : ℝ), |a| ≤ 2 → |b| ≤ 2 → |c| ≤ 2 →
        |iteratedDeriv r (fun y : ℝ => a * y ^ 2 + b * y + c) v| ≤ 16 * (1 + |v|) ^ 2 := by
      intro a b c ha hb hc
      cases r with
      | zero =>
        simp only [iteratedDeriv_zero]
        refine (abs_add_le _ _).trans ?_
        have h1 := abs_add_le (a * v ^ 2) (b * v)
        rw [abs_mul, abs_pow, abs_mul] at h1
        have : |a| * |v| ^ 2 ≤ 2 * |v| ^ 2 := by gcongr
        have : |b| * |v| ≤ 2 * |v| := by gcongr
        nlinarith [abs_nonneg v]
      | succ r =>
        have hd1 : deriv (fun y : ℝ => a * y ^ 2 + b * y + c) = fun y => (2 * a) * y + b := by
          ext y
          have hd : HasDerivAt (fun y : ℝ => a * y ^ 2 + b * y + c) ((2 * a) * y + b) y := by
            have h1 := ((hasDerivAt_pow 2 y).const_mul a).add ((hasDerivAt_id y).const_mul b)
            exact (h1.add_const c).congr_deriv (by ring)
          exact hd.deriv
        cases r with
        | zero =>
          rw [iteratedDeriv_one, hd1]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos two_pos]
          nlinarith [abs_nonneg v]
        | succ r =>
          have hd2 : deriv (fun y : ℝ => (2 * a) * y + b) = fun _ => 2 * a := by
            ext y
            exact (((hasDerivAt_id y).const_mul (2 * a)).add_const b).congr_deriv (by ring) |>.deriv
          cases r with
          | zero =>
            rw [iteratedDeriv_succ', iteratedDeriv_one, hd1, hd2, abs_mul, abs_of_pos two_pos]
            nlinarith [abs_nonneg v]
          | succ r =>
            rw [iteratedDeriv_succ', iteratedDeriv_succ', hd1, hd2]
            have : deriv (fun _ : ℝ => 2 * a) = fun _ => (0 : ℝ) := by ext y; simp
            rw [iteratedDeriv_succ', this, iteratedDeriv_const_zero, abs_zero]
            positivity
    fin_cases idx
    · convert hpoly 1 0 0 (by norm_num) (by norm_num) (by norm_num) using 2
      ext y; simp [kernelTensorVec]
    · convert hpoly 0 0 (Real.cos θ ^ 2) (by norm_num) (by norm_num)
        (by rw [abs_pow]; nlinarith [abs_nonneg (Real.cos θ)]) using 2
      ext y; simp [kernelTensorVec]
    · convert hpoly 0 0 (Real.sin θ ^ 2) (by norm_num) (by norm_num)
        (by rw [abs_pow]; nlinarith [abs_nonneg (Real.sin θ)]) using 2
      ext y; simp [kernelTensorVec]
    · convert hpoly 0 (√2 * Real.cos θ) 0 (by norm_num)
        (by rw [abs_mul]; nlinarith [abs_nonneg (Real.cos θ), abs_nonneg (√2)]) (by norm_num) using 2
      ext y; simp [kernelTensorVec]; ring
    · convert hpoly 0 (√2 * Real.sin θ) 0 (by norm_num)
        (by rw [abs_mul]; nlinarith [abs_nonneg (Real.sin θ), abs_nonneg (√2)]) (by norm_num) using 2
      ext y; simp [kernelTensorVec]; ring
    · convert hpoly 0 0 (√2 * Real.cos θ * Real.sin θ) (by norm_num) (by norm_num)
        (by rw [abs_mul, abs_mul]
            have : |√2| * |Real.cos θ| ≤ 2 := by nlinarith [abs_nonneg (√2), abs_nonneg (Real.cos θ)]
            nlinarith [abs_nonneg (Real.sin θ)]) using 2
      ext y; simp [kernelTensorVec]; ring
  have hvm_abs : 1 + |vMinus p| ≤ (4 + 4 * κ_max) * ((1 + |c'|) * (1 + |r'|)) := by
    dsimp only [vMinus, p]
    have h1 : |sigma q t * c' - κ * gamma1 q t * r'| ≤ 3 * |c'| + 4 * κ_max * |r'| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith [hsc.2.2.2.2.2.1]),
        abs_of_pos (by linarith [hκ.1]), abs_of_pos (by linarith [hsc.2.2.2.1])]
      have hκg : κ * gamma1 q t ≤ 4 * κ_max := by nlinarith [hκ.2, hsc.2.2.2.2.1]
      nlinarith [hsc.2.2.2.2.2.2.1, abs_nonneg c', abs_nonneg r']
    nlinarith [abs_nonneg c', abs_nonneg r']
  have hvp_abs : 1 + |vPlus p| ≤ (4 + 4 * κ_max) * ((1 + |c'|) * (1 + |r'|)) := by
    dsimp only [vPlus, p]
    have h1 : |sigma q t * c' + κ * gamma1 q t * r'| ≤ 3 * |c'| + 4 * κ_max * |r'| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith [hsc.2.2.2.2.2.1]),
        abs_of_pos (by linarith [hκ.1]), abs_of_pos (by linarith [hsc.2.2.2.1])]
      have hκg : κ * gamma1 q t ≤ 4 * κ_max := by nlinarith [hκ.2, hsc.2.2.2.2.1]
      nlinarith [hsc.2.2.2.2.2.2.1, abs_nonneg c', abs_nonneg r']
    nlinarith [abs_nonneg c', abs_nonneg r']
  have hbd_f3 : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m f3 p‖ ≤ M3 * ((1 + |c'|) ^ 10 * (1 + |r'|) ^ 10) := by
    intro m hm
    rw [← iteratedFDerivWithin_of_isOpen hU hpU]
    set D_v := Dv * ((1 + |c'|) * (1 + |r'|))
    have hDv1 : 1 ≤ D_v := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hcr1
    have hle := norm_iteratedFDerivWithin_comp_le
      (g := fun v => kernelTensorVec v (Real.cos θ) (Real.sin θ) i) (f := vMinus) (n := m)
      (s := U) (t := univ) ((hcd_ktv i).contDiffOn.of_le (by simp)) hcd_vm (by exact_mod_cast hm)
      uniqueDiffOn_univ hU.uniqueDiffOn (mapsTo_univ _ _) hpU
      (C := 16 * (4 + 4 * κ_max) ^ 2 * ((1 + |c'|) * (1 + |r'|)) ^ 2) (D := D_v)
      (fun r _ => by
        rw [iteratedFDerivWithin_univ]
        refine (hktv_bd i r (vMinus p)).trans ?_
        have := pow_le_pow_left₀ (by positivity) hvm_abs 2
        nlinarith)
      (fun r hr1 hrm => by
        rw [iteratedFDerivWithin_of_isOpen hU hpU]
        exact (hbd_vm r (hrm.trans hm)).trans
          (by calc D_v = D_v ^ 1 := (pow_one _).symm
                _ ≤ D_v ^ r := pow_le_pow_right₀ hDv1 hr1))
    have hfac : (m.factorial : ℝ) ≤ (8 : ℕ).factorial := Nat.cast_le.2 (Nat.factorial_le hm)
    have hDpow : D_v ^ m ≤ D_v ^ 8 := pow_le_pow_right₀ hDv1 hm
    refine hle.trans ?_
    calc (m.factorial : ℝ) * (16 * (4 + 4 * κ_max) ^ 2 * ((1 + |c'|) * (1 + |r'|)) ^ 2) * D_v ^ m
        ≤ (8 : ℕ).factorial * (16 * (4 + 4 * κ_max) ^ 2 * ((1 + |c'|) * (1 + |r'|)) ^ 2) *
            D_v ^ 8 := by gcongr
      _ = M3 * ((1 + |c'|) ^ 10 * (1 + |r'|) ^ 10) := by dsimp only [M3, D_v]; ring
  have hbd_f4 : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m f4 p‖ ≤ M3 * ((1 + |c'|) ^ 10 * (1 + |r'|) ^ 10) := by
    intro m hm
    rw [← iteratedFDerivWithin_of_isOpen hU hpU]
    set D_v := Dv * ((1 + |c'|) * (1 + |r'|))
    have hDv1 : 1 ≤ D_v := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hcr1
    have hle := norm_iteratedFDerivWithin_comp_le
      (g := fun v => kernelTensorVec v (Real.cos θ) (Real.sin θ) j) (f := vPlus) (n := m)
      (s := U) (t := univ) ((hcd_ktv j).contDiffOn.of_le (by simp)) hcd_vp (by exact_mod_cast hm)
      uniqueDiffOn_univ hU.uniqueDiffOn (mapsTo_univ _ _) hpU
      (C := 16 * (4 + 4 * κ_max) ^ 2 * ((1 + |c'|) * (1 + |r'|)) ^ 2) (D := D_v)
      (fun r _ => by
        rw [iteratedFDerivWithin_univ]
        refine (hktv_bd j r (vPlus p)).trans ?_
        have := pow_le_pow_left₀ (by positivity) hvp_abs 2
        nlinarith)
      (fun r hr1 hrm => by
        rw [iteratedFDerivWithin_of_isOpen hU hpU]
        exact (hbd_vp r (hrm.trans hm)).trans
          (by calc D_v = D_v ^ 1 := (pow_one _).symm
                _ ≤ D_v ^ r := pow_le_pow_right₀ hDv1 hr1))
    have hfac : (m.factorial : ℝ) ≤ (8 : ℕ).factorial := Nat.cast_le.2 (Nat.factorial_le hm)
    have hDpow : D_v ^ m ≤ D_v ^ 8 := pow_le_pow_right₀ hDv1 hm
    refine hle.trans ?_
    calc (m.factorial : ℝ) * (16 * (4 + 4 * κ_max) ^ 2 * ((1 + |c'|) * (1 + |r'|)) ^ 2) * D_v ^ m
        ≤ (8 : ℕ).factorial * (16 * (4 + 4 * κ_max) ^ 2 * ((1 + |c'|) * (1 + |r'|)) ^ 2) *
            D_v ^ 8 := by gcongr
      _ = M3 * ((1 + |c'|) ^ 10 * (1 + |r'|) ^ 10) := by dsimp only [M3, D_v]; ring
  have hbd_f5 : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m f5 p‖ ≤ M5 * ((1 + |c'|) ^ 8 * (1 + |r'|) ^ 8) := by
    intro m hm
    rw [← iteratedFDerivWithin_of_isOpen hU hpU]
    set D_v := Dv * ((1 + |c'|) * (1 + |r'|))
    have hDv1 : 1 ≤ D_v := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hcr1
    have hle := norm_iteratedFDerivWithin_comp_le
      (g := fun v => psiCut ε v ^ 2) (f := vMinus) (n := m)
      (s := U) (t := univ) (hcd_ψ2.contDiffOn.of_le (by simp)) hcd_vm (by exact_mod_cast hm)
      uniqueDiffOn_univ hU.uniqueDiffOn (mapsTo_univ _ _) hpU (C := Mψ) (D := D_v)
      (fun r hr => by rw [iteratedFDerivWithin_univ]; exact hbd_ψ r (hr.trans hm) (vMinus p))
      (fun r hr1 hrm => by
        rw [iteratedFDerivWithin_of_isOpen hU hpU]
        exact (hbd_vm r (hrm.trans hm)).trans
          (by calc D_v = D_v ^ 1 := (pow_one _).symm
                _ ≤ D_v ^ r := pow_le_pow_right₀ hDv1 hr1))
    have hfac : (m.factorial : ℝ) ≤ (8 : ℕ).factorial := Nat.cast_le.2 (Nat.factorial_le hm)
    have hDpow : D_v ^ m ≤ D_v ^ 8 := pow_le_pow_right₀ hDv1 hm
    refine hle.trans ?_
    calc (m.factorial : ℝ) * Mψ * D_v ^ m ≤ (8 : ℕ).factorial * Mψ * D_v ^ 8 := by gcongr
      _ = M5 * ((1 + |c'|) ^ 8 * (1 + |r'|) ^ 8) := by dsimp only [M5, D_v]; ring
  -- Multiply all 5 factors via `hprod_bd` and absorb `(1 + |c'|)^44 (1 + |r'|)^44` into half Gaussian
  have h12 := hprod_bd hU hpU (by positivity) (by positivity) hcd_f1 hcd_f2 hbd_f1 hbd_f2
  have h123 := hprod_bd hU hpU (by positivity) (by positivity) (hcd_f1.mul hcd_f2) hcd_f3 h12 hbd_f3
  have h1234 := hprod_bd hU hpU (by positivity) (by positivity)
    ((hcd_f1.mul hcd_f2).mul hcd_f3) hcd_f4 h123 hbd_f4
  have h12345 := hprod_bd hU hpU (by positivity) (by positivity)
    (((hcd_f1.mul hcd_f2).mul hcd_f3).mul hcd_f4) hcd_f5 h1234 hbd_f5
  rw [hH_eq]
  refine (h12345 n hn).trans ?_
  have hexp_split : rexp (-(a₀ * c' ^ 2 + b₀ * r' ^ 2)) =
      rexp (-a' * c' ^ 2) * rexp (-b' * r' ^ 2) * rexp (-a' * c' ^ 2 - b' * r' ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [a', b']; ring
  have habs_c : (1 + |c'|) ^ 44 * rexp (-a' * c' ^ 2) ≤ Pa := hPa_bd c'
  have habs_r : (1 + |r'|) ^ 44 * rexp (-b' * r' ^ 2) ≤ Pb := hPb_bd r'
  calc (2 ^ 8 : ℝ) * ((2 ^ 8 : ℝ) * ((2 ^ 8 : ℝ) * ((2 ^ 8 : ℝ) * M1 *
          (M2 * ((1 + |c'|) ^ 16 * (1 + |r'|) ^ 16) * rexp (-(a₀ * c' ^ 2 + b₀ * r' ^ 2)))) *
          (M3 * ((1 + |c'|) ^ 10 * (1 + |r'|) ^ 10))) *
          (M3 * ((1 + |c'|) ^ 10 * (1 + |r'|) ^ 10))) *
          (M5 * ((1 + |c'|) ^ 8 * (1 + |r'|) ^ 8))
      = M_poly * ((1 + |c'|) ^ 44 * rexp (-a' * c' ^ 2)) *
          ((1 + |r'|) ^ 44 * rexp (-b' * r' ^ 2)) * rexp (-a' * c' ^ 2 - b' * r' ^ 2) := by
        rw [hexp_split]; dsimp only [M_poly]; ring
    _ ≤ M_poly * Pa * Pb * rexp (-a' * c' ^ 2 - b' * r' ^ 2) := by gcongr
    _ = M * rexp (-a' * c' ^ 2 - b' * r' ^ 2) := rfl

/-- Linear map `(a₁, a₂, b, t) ∈ E4 ↦ (bendForm a₁ a₂ b (cos θ) (sin θ), t) ∈ ℝ × ℝ`. -/
def bendScaleCLM (θ : ℝ) : E4 →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (bendForm (p 0) (p 1) (p 2) (Real.cos θ) (Real.sin θ), p 3)
      map_add' := fun x y => by
        ext <;> simp [bendForm] <;> ring
      map_smul' := fun c x => by
        ext <;> simp [bendForm] <;> ring }

lemma opNorm_bendScaleCLM_le (θ : ℝ) : ‖bendScaleCLM θ‖ ≤ 5 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun p => ?_
  rw [Prod.norm_def]
  have hp : ∀ m : Fin 4, |p m| ≤ ‖p‖ := fun m => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p m
  have h1 : ‖bendForm (p 0) (p 1) (p 2) (Real.cos θ) (Real.sin θ)‖ ≤ 5 * ‖p‖ := by
    rw [Real.norm_eq_abs]; unfold bendForm
    have hcs := Real.abs_cos_le_one θ
    have hsn := Real.abs_sin_le_one θ
    refine (abs_add_le _ _).trans ?_
    have h12 := abs_add_le (p 0 * Real.cos θ ^ 2) (2 * p 2 * Real.cos θ * Real.sin θ)
    rw [abs_mul, abs_pow, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos] at h12
    rw [abs_mul, abs_pow]
    have ha : |p 0| * |Real.cos θ| ^ 2 ≤ ‖p‖ := by
      have : |Real.cos θ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (Real.cos θ)]
      nlinarith [hp 0, abs_nonneg (p 0)]
    have hb : 2 * |p 2| * |Real.cos θ| * |Real.sin θ| ≤ 2 * ‖p‖ := by
      have : |Real.cos θ| * |Real.sin θ| ≤ 1 := by nlinarith [abs_nonneg (Real.cos θ), abs_nonneg (Real.sin θ)]
      nlinarith [hp 2, abs_nonneg (p 2)]
    have hc : |p 1| * |Real.sin θ| ^ 2 ≤ ‖p‖ := by
      have : |Real.sin θ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (Real.sin θ)]
      nlinarith [hp 1, abs_nonneg (p 1)]
    linarith [norm_nonneg p]
  have h2 : ‖p 3‖ ≤ 5 * ‖p‖ := by
    rw [Real.norm_eq_abs]; linarith [hp 3, norm_nonneg p]
  exact max_le h1 h2

/-- **Main `C^6` joint `(α, t) ∈ E4` derivative bound for `scaleCutSymCLM`**:
uniform over `q ∈ [0, 1]`, `α` in the open bend tube `κ_min/2 < bendForm α θ < 2 κ_max`,
`|t| < 1/4`, and all `ν ∈ E3`,
`‖iteratedFDeriv ℝ k (fun p : E4 => scaleCutSymCLM F q (p 0) (p 1) (p 2) (p 3) ε ν) p‖ ≤ C₆ / √(1 + ‖ν‖²)`
for every `k ≤ 6`. -/
theorem norm_iteratedFDeriv_scaleCutSymCLM_le {F κ_min κ_max ε : ℝ} (hF : 1 ≤ F)
    (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hε : 0 < ε) :
    ∃ C₆ : ℝ, 0 < C₆ ∧
      ∀ {q : ℝ}, 0 ≤ q → q ≤ 1 →
      ∀ (p : E4),
        (∀ θ : ℝ, κ_min / 2 < bendForm (p 0) (p 1) (p 2) (Real.cos θ) (Real.sin θ) ∧
          bendForm (p 0) (p 1) (p 2) (Real.cos θ) (Real.sin θ) < 2 * κ_max) →
        |p 3| < 1 / 4 →
        ∀ (ν : E3),
          ContDiffAt ℝ 6 (fun x : E4 => scaleCutSymCLM F q (x 0) (x 1) (x 2) (x 3) ε ν) p ∧
          ∀ k ≤ 6,
            ‖iteratedFDeriv ℝ k
              (fun x : E4 => scaleCutSymCLM F q (x 0) (x 1) (x 2) (x 3) ε ν) p‖ ≤
              C₆ / √(1 + ‖ν‖ ^ 2) := by
  obtain ⟨M, a, b, hM, ha, hb, hHbd⟩ := norm_iteratedFDeriv_cylKernelHSc_le hF hκmin hκle hε
  obtain ⟨Crad, hCrad, hrad⟩ := cyl_radon_decay_le ha
  set C_entry : ℝ := 5 ^ 6 * (M * √(π / b)) * Crad
  set C₆ : ℝ := 36 * C_entry
  have hC₆ : 0 < C₆ := by positivity
  refine ⟨C₆, hC₆, fun {q} hq0 hq1 p hp_bend hp_t ν => ?_⟩
  -- Pick a small open ball `Metric.ball p rp` landing strictly inside `Ioo (κ_min/2) (2 κ_max) × Ioo (-1/4) (1/4)`
  have hex_r : ∃ rp : ℝ, 0 < rp ∧
      ∀ x ∈ Metric.ball p rp,
        (∀ θ : ℝ, κ_min / 2 < bendForm (x 0) (x 1) (x 2) (Real.cos θ) (Real.sin θ) ∧
          bendForm (x 0) (x 1) (x 2) (Real.cos θ) (Real.sin θ) < 2 * κ_max) ∧
        |x 3| < 1 / 4 := by
    have hcont_b : Continuous (fun θ => bendForm (p 0) (p 1) (p 2) (Real.cos θ) (Real.sin θ)) := by
      unfold bendForm; fun_prop
    obtain ⟨θ₁, -, hθ₁_min⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 2 * π) |>.exists_isMinOn
      ⟨0, left_mem_Icc.2 (by positivity)⟩ hcont_b.continuousOn
    obtain ⟨θ₂, -, hθ₂_max⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 2 * π) |>.exists_isMaxOn
      ⟨0, left_mem_Icc.2 (by positivity)⟩ hcont_b.continuousOn
    set m₁ := bendForm (p 0) (p 1) (p 2) (Real.cos θ₁) (Real.sin θ₁)
    set m₂ := bendForm (p 0) (p 1) (p 2) (Real.cos θ₂) (Real.sin θ₂)
    have hper : ∀ θ : ℝ, m₁ ≤ bendForm (p 0) (p 1) (p 2) (Real.cos θ) (Real.sin θ) ∧
        bendForm (p 0) (p 1) (p 2) (Real.cos θ) (Real.sin θ) ≤ m₂ := by
      intro θ
      have h2pi : (0 : ℝ) < 2 * π := by positivity
      set k : ℤ := ⌊θ / (2 * π)⌋
      set θ' := θ - (k : ℝ) * (2 * π)
      have hθ'_mem : θ' ∈ Icc (0 : ℝ) (2 * π) := by
        have hlo := Int.floor_le (θ / (2 * π))
        have hhi := Int.lt_floor_add_one (θ / (2 * π))
        constructor
        · have := (mul_le_mul_of_nonneg_right hlo h2pi.le); field_simp [h2pi.ne'] at this; linarith
        · have := (mul_lt_mul_of_pos_right hhi h2pi); field_simp [h2pi.ne'] at this; linarith
      have hcos : Real.cos θ = Real.cos θ' := by
        rw [show θ = θ' + (k : ℝ) * (2 * π) by dsimp only [θ']; ring]
        exact Real.cos_add_int_mul_two_pi θ' k
      have hsin : Real.sin θ = Real.sin θ' := by
        rw [show θ = θ' + (k : ℝ) * (2 * π) by dsimp only [θ']; ring]
        exact Real.sin_add_int_mul_two_pi θ' k
      rw [hcos, hsin]
      exact ⟨hθ₁_min hθ'_mem, hθ₂_max hθ'_mem⟩
    have hm1 : κ_min / 2 < m₁ := (hp_bend θ₁).1
    have hm2 : m₂ < 2 * κ_max := (hp_bend θ₂).2
    set rp : ℝ := min (min ((m₁ - κ_min / 2) / 10) ((2 * κ_max - m₂) / 10)) ((1 / 4 - |p 3|) / 2)
    have hrp : 0 < rp := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    refine ⟨rp, hrp, fun x hx => ?_⟩
    have hdist : ‖x - p‖ < rp := by rwa [Metric.mem_ball, dist_eq_norm] at hx
    have h3 : |x 3| < 1 / 4 := by
      have hx3 : |x 3 - p 3| ≤ ‖x - p‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - p) 3
      have hle_t : rp ≤ (1 / 4 - |p 3|) / 2 := min_le_right _ _
      linarith [abs_sub_abs_le_abs_sub (x 3) (p 3)]
    refine ⟨fun θ => ?_, h3⟩
    have hdiff : |bendForm (x 0) (x 1) (x 2) (Real.cos θ) (Real.sin θ) -
        bendForm (p 0) (p 1) (p 2) (Real.cos θ) (Real.sin θ)| ≤ 5 * ‖x - p‖ := by
      have heq : bendForm (x 0) (x 1) (x 2) (Real.cos θ) (Real.sin θ) -
          bendForm (p 0) (p 1) (p 2) (Real.cos θ) (Real.sin θ) = (bendScaleCLM θ (x - p)).1 := by
        simp [bendScaleCLM, bendForm]; ring
      rw [heq, ← Real.norm_eq_abs]
      calc ‖(bendScaleCLM θ (x - p)).1‖ ≤ ‖bendScaleCLM θ (x - p)‖ := norm_fst_le _
        _ ≤ ‖bendScaleCLM θ‖ * ‖x - p‖ := (bendScaleCLM θ).le_opNorm _
        _ ≤ 5 * ‖x - p‖ := by gcongr; exact opNorm_bendScaleCLM_le θ
    have hrp1 : rp ≤ (m₁ - κ_min / 2) / 10 := (min_le_left _ _).trans (min_le_left _ _)
    have hrp2 : rp ≤ (2 * κ_max - m₂) / 10 := (min_le_left _ _).trans (min_le_right _ _)
    constructor
    · linarith [(hper θ).1, (abs_le.1 hdiff).1]
    · linarith [(hper θ).2, (abs_le.1 hdiff).2]
  obtain ⟨rp, hrp, hball_tube⟩ := hex_r
  -- For each matrix entry `(i, j : Fin 6)`, differentiate the `(θ, c', r')` integral 6 times on `ball p rp`
  have hentry : ∀ i j : Fin 6,
      ContDiffAt ℝ 6 (fun x : E4 =>
        scatCutMatSym F (x 0) (x 1) (x 2) (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
          (2 * π * (ν 0 / gamma0 q (x 3))) (2 * π * (ν 1 / gamma1 q (x 3)))
          (2 * π * (ν 2 / gamma1 q (x 3))) i j) p ∧
      ∀ k ≤ 6,
        ‖iteratedFDeriv ℝ k (fun x : E4 =>
          scatCutMatSym F (x 0) (x 1) (x 2) (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
            (2 * π * (ν 0 / gamma0 q (x 3))) (2 * π * (ν 1 / gamma1 q (x 3)))
            (2 * π * (ν 2 / gamma1 q (x 3))) i j) p‖ ≤
          C_entry / √(1 + ‖ν‖ ^ 2) := by
    intro i j
    set V : Set (ℝ × ℝ) := Ioo (κ_min / 2) (2 * κ_max) ×ˢ Ioo (-1 / 4) (1 / 4)
    have hV : IsOpen V := isOpen_Ioo.prod isOpen_Ioo
    let J : ℝ → ℝ → ℝ × ℝ → ℂ := fun c' θ y =>
      ∫ r' : ℝ, ((cylKernelHSc F ε q i j c' θ (y.1, y.2, r') : ℝ) : ℂ) *
        Complex.exp ((2 * π * r' * (c' * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) *
          Complex.I)
    have hJ_all : ∀ (c' θ : ℝ),
        ContDiffOn ℝ 6 (J c' θ) V ∧
        ∀ k ≤ 6, ∀ y ∈ V,
          ‖iteratedFDeriv ℝ k (J c' θ) y‖ ≤
            (2 * M * √(π / b)) * rexp (-a * c' ^ 2) /
              (1 + (2 * π * (c' * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2) := by
      intro c' θ
      obtain ⟨hcd_H, hbd_H⟩ := hHbd hq0 hq1 i j c' θ
      set σ_ν : ℝ := c' * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ
      let incL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ))
      have hincL_norm : ‖incL‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
        simp [incL, Prod.norm_def, le_refl]
      let H_slice : ℝ → (ℝ × ℝ) → ℝ := fun r' y => cylKernelHSc F ε q i j c' θ (y.1, y.2, r')
      have hUopen : IsOpen (Ioo (κ_min / 3) (3 * κ_max) ×ˢ (Ioo (-1 / 3) (1 / 3) ×ˢ univ)) :=
        isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ)
      have hV_sub_U : ∀ y ∈ V, ∀ r' : ℝ,
          (y.1, y.2, r') ∈ Ioo (κ_min / 3) (3 * κ_max) ×ˢ (Ioo (-1 / 3) (1 / 3) ×ˢ univ) :=
        fun y hy _ => ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩,
          ⟨⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩, trivial⟩⟩
      have hslice_iter : ∀ (k : ℕ) (hk : k ≤ 8) (r' : ℝ) (y : ℝ × ℝ), y ∈ V →
          iteratedFDeriv ℝ k (H_slice r') y =
            (iteratedFDeriv ℝ k (cylKernelHSc F ε q i j c' θ) (y.1, y.2, r')).compContinuousLinearMap
              (fun _ => incL) := by
        intro k hk r' y hy
        have hcdAt : ContDiffAt ℝ k (cylKernelHSc F ε q i j c' θ) (y.1, y.2, r') :=
          (hcd_H.contDiffAt (hUopen.mem_nhds (hV_sub_U y hy r'))).of_le (by exact_mod_cast hk)
        have hcomp : H_slice r' = (fun z => cylKernelHSc F ε q i j c' θ (z + (0, 0, r'))) ∘ incL := by
          ext w; simp [H_slice, incL]
        rw [hcomp, incL.iteratedFDeriv_comp_right (by
          simpa using hcdAt.comp (incL y) (contDiffAt_id.add contDiffAt_const))]
        congr 1
        simpa [incL] using iteratedFDeriv_comp_add_right (𝕜 := ℝ) (n := k)
          (f := cylKernelHSc F ε q i j c' θ) (0, 0, r') (incL y)
      let G_int : (k : ℕ) → (ℝ × ℝ) → ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℂ :=
        fun k y r' =>
          Complex.ofRealCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ k (H_slice r') y) •
            Complex.exp ((2 * π * r' * σ_ν : ℝ) * Complex.I)
      have hG_bd : ∀ k ≤ 8, ∀ y ∈ V, ∀ r' : ℝ,
          ‖G_int k y r'‖ ≤ (M * rexp (-a * c' ^ 2)) * rexp (-b * r' ^ 2) := by
        intro k hk y hy r'
        dsimp only [G_int]
        rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, hslice_iter k hk r' y hy]
        refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
        rw [show ‖Complex.ofRealCLM‖ = 1 by simp, one_mul]
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        have hpr : ∏ _ : Fin k, ‖incL‖ ≤ 1 :=
          (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => hincL_norm)).trans (by simp)
        refine (mul_le_of_le_one_right (norm_nonneg _) hpr).trans ?_
        have hb1 := hbd_H k hk y.1 ⟨hy.1.1.le, hy.1.2.le⟩ y.2
          (abs_le.2 ⟨hy.2.1.le, hy.2.2.le⟩) r'
        rw [sub_eq_add_neg, Real.exp_add] at hb1; linarith
      have hG_cont_r : ∀ k ≤ 8, ∀ y ∈ V, Continuous (G_int k y) := by
        intro k hk y hy
        have hco := hcd_H.continuousOn_iteratedFDerivWithin (by exact_mod_cast hk) hUopen.uniqueDiffOn
        have hc1 : Continuous (fun r' : ℝ =>
            iteratedFDeriv ℝ k (cylKernelHSc F ε q i j c' θ) (y.1, y.2, r')) :=
          continuous_iff_continuousOn_univ.2
            ((hco.comp (by fun_prop : Continuous fun r' : ℝ => (y.1, y.2, r')).continuousOn
              (fun r' _ => hV_sub_U y hy r')).congr fun r' _ =>
                iteratedFDerivWithin_of_isOpen hUopen (hV_sub_U y hy r'))
        let L : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ × ℝ) ℝ →L[ℝ]
            ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℂ :=
          ContinuousLinearMap.mk' ℝ
            (fun T => Complex.ofRealCLM.compContinuousMultilinearMap (T.compContinuousLinearMap (fun _ => incL)))
            (fun _ _ => by ext w; simp) (fun _ _ => by ext w; simp)
            ⟨1, fun T => by
              rw [one_mul]
              refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
              rw [show ‖Complex.ofRealCLM‖ = 1 by simp, one_mul]
              refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
              have hpr : ∏ _ : Fin k, ‖incL‖ ≤ 1 :=
                (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => hincL_norm)).trans (by simp)
              exact mul_le_of_le_one_right (norm_nonneg _) hpr⟩
        have heq : G_int k y = fun r' =>
            L (iteratedFDeriv ℝ k (cylKernelHSc F ε q i j c' θ) (y.1, y.2, r')) •
              Complex.exp ((2 * π * r' * σ_ν : ℝ) * Complex.I) := by
          ext r' v; simp [G_int, L, hslice_iter k hk r' y hy]
        rw [heq]; exact (L.continuous.comp hc1).smul (by fun_prop)
      have hG_int : ∀ k ≤ 8, ∀ y ∈ V, Integrable (G_int k y) := fun k hk y hy =>
        ((integrable_exp_neg_mul_sq hb).const_mul (M * rexp (-a * c' ^ 2))).mono'
          (hG_cont_r k hk y hy).aestronglyMeasurable (Filter.Eventually.of_forall (hG_bd k hk y hy))
      have hG_cont_y : ∀ k ≤ 8, ∀ r' : ℝ, ContinuousOn (fun y => G_int k y r') V := by
        intro k hk r'
        have hco := hcd_H.continuousOn_iteratedFDerivWithin (by exact_mod_cast hk) hUopen.uniqueDiffOn
        have hc1 : ContinuousOn (fun y : ℝ × ℝ =>
            iteratedFDeriv ℝ k (cylKernelHSc F ε q i j c' θ) (y.1, y.2, r')) V :=
          (hco.comp (by fun_prop : Continuous fun y : ℝ × ℝ => (y.1, y.2, r')).continuousOn
            (fun y hy => hV_sub_U y hy r')).congr fun y hy =>
              iteratedFDerivWithin_of_isOpen hUopen (hV_sub_U y hy r')
        let L : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ × ℝ) ℝ →L[ℝ]
            ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℂ :=
          ContinuousLinearMap.mk' ℝ
            (fun T => Complex.ofRealCLM.compContinuousMultilinearMap (T.compContinuousLinearMap (fun _ => incL)))
            (fun _ _ => by ext w; simp) (fun _ _ => by ext w; simp)
            ⟨1, fun T => by
              rw [one_mul]
              refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
              rw [show ‖Complex.ofRealCLM‖ = 1 by simp, one_mul]
              refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
              have hpr : ∏ _ : Fin k, ‖incL‖ ≤ 1 :=
                (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => hincL_norm)).trans (by simp)
              exact mul_le_of_le_one_right (norm_nonneg _) hpr⟩
        exact ((L.continuous.comp_continuousOn hc1).smul continuousOn_const).congr fun y hy => by
          ext v; simp [G_int, L, hslice_iter k hk r' y hy]
      have hslice_r_ibp : ∀ k ≤ 6, ∀ y ∈ V,
          ‖∫ r' : ℝ, G_int k y r'‖ ≤
            (2 * M * √(π / b)) * rexp (-a * c' ^ 2) / (1 + (2 * π * σ_ν) ^ 2) := by
        intro k hk y hy
        refine ContinuousMultilinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        let eval_v : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℂ →L[ℝ] ℂ :=
          ContinuousLinearMap.mk' ℝ (fun T => T v) (fun _ _ => rfl) (fun _ _ => rfl)
            ⟨∏ m, ‖v m‖, fun T => by simpa [mul_comm] using T.le_opNorm v⟩
        have heval : (∫ r' : ℝ, G_int k y r') v =
            ∫ r' : ℝ, ((iteratedFDeriv ℝ k (H_slice r') y v : ℝ) : ℂ) *
              Complex.exp ((2 * π * r' * σ_ν : ℝ) * Complex.I) := by
          change eval_v (∫ r' : ℝ, G_int k y r') = _
          rw [← eval_v.integral_comp_comm (hG_int k (by omega) y hy)]
          refine integral_congr_ae (Filter.Eventually.of_forall fun r' => ?_)
          simp [eval_v, G_int, smul_eq_mul, mul_comm]
        rw [heval]
        let er : ℝ × ℝ × ℝ := (0, 0, 1)
        have her : ‖er‖ = 1 := by simp [er, Prod.norm_def]
        let gv : Fin k → ℝ × ℝ × ℝ := fun m => incL (v m)
        let g0 : ℝ → ℝ := fun r' => iteratedFDeriv ℝ k (cylKernelHSc F ε q i j c' θ) (y.1, y.2, r') gv
        let g1 : ℝ → ℝ := fun r' =>
          iteratedFDeriv ℝ (k + 1) (cylKernelHSc F ε q i j c' θ) (y.1, y.2, r') (Fin.cons er gv)
        let g2 : ℝ → ℝ := fun r' =>
          iteratedFDeriv ℝ (k + 2) (cylKernelHSc F ε q i j c' θ) (y.1, y.2, r')
            (Fin.cons er (Fin.cons er gv))
        have hg0_eq : ∀ r' : ℝ, iteratedFDeriv ℝ k (H_slice r') y v = g0 r' := fun r' => by
          rw [hslice_iter k (by omega) r' y hy]; rfl
        have hderiv01 : ∀ r' : ℝ, HasDerivAt g0 (g1 r') r' := fun r' => by
          have hcdAt := (hcd_H.contDiffAt (hUopen.mem_nhds (hV_sub_U y hy r'))).of_le
            (by exact_mod_cast (show k + 1 ≤ 8 by omega))
          have hd_it : HasFDerivAt (iteratedFDeriv ℝ k (cylKernelHSc F ε q i j c' θ))
              (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ × ℝ × ℝ) ℝ
                (iteratedFDeriv ℝ (k + 1) (cylKernelHSc F ε q i j c' θ) (y.1, y.2, r')))
              (y.1, y.2, r') := by
            have hdiff := (hcdAt.differentiableAt_iteratedFDeriv
              (by exact_mod_cast (Nat.lt_succ_self k))).hasFDerivAt
            rwa [← iteratedFDeriv_succ_eq_comp_left, LinearIsometryEquiv.apply_symm_apply] at hdiff
          have hline : HasDerivAt (fun t : ℝ => (y.1, y.2, t)) er r' :=
            (hasDerivAt_const r' y.1).prodMk ((hasDerivAt_const r' y.2).prodMk (hasDerivAt_id r'))
          have hev_v : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ :=
            ContinuousLinearMap.mk' ℝ (fun T => T gv) (fun _ _ => rfl) (fun _ _ => rfl)
              ⟨∏ m, ‖gv m‖, fun T => by simpa [mul_comm] using T.le_opNorm gv⟩
          exact (hev_v.hasFDerivAt.comp_hasDerivAt r' (hd_it.comp_hasDerivAt r' hline)).congr_deriv
            (by simp [hev_v, g1, continuousMultilinearCurryLeftEquiv])
        have hderiv12 : ∀ r' : ℝ, HasDerivAt g1 (g2 r') r' := fun r' => by
          have hcdAt := (hcd_H.contDiffAt (hUopen.mem_nhds (hV_sub_U y hy r'))).of_le
            (by exact_mod_cast (show k + 2 ≤ 8 by omega))
          have hd_it : HasFDerivAt (iteratedFDeriv ℝ (k + 1) (cylKernelHSc F ε q i j c' θ))
              (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 2) => ℝ × ℝ × ℝ) ℝ
                (iteratedFDeriv ℝ (k + 2) (cylKernelHSc F ε q i j c' θ) (y.1, y.2, r')))
              (y.1, y.2, r') := by
            have hdiff := (hcdAt.differentiableAt_iteratedFDeriv
              (by exact_mod_cast (Nat.lt_succ_self (k + 1)))).hasFDerivAt
            rwa [← iteratedFDeriv_succ_eq_comp_left, LinearIsometryEquiv.apply_symm_apply] at hdiff
          have hline : HasDerivAt (fun t : ℝ => (y.1, y.2, t)) er r' :=
            (hasDerivAt_const r' y.1).prodMk ((hasDerivAt_const r' y.2).prodMk (hasDerivAt_id r'))
          let gv1 : Fin (k + 1) → ℝ × ℝ × ℝ := Fin.cons er gv
          have hev_v : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ :=
            ContinuousLinearMap.mk' ℝ (fun T => T gv1) (fun _ _ => rfl) (fun _ _ => rfl)
              ⟨∏ m, ‖gv1 m‖, fun T => by simpa [mul_comm] using T.le_opNorm gv1⟩
          exact (hev_v.hasFDerivAt.comp_hasDerivAt r' (hd_it.comp_hasDerivAt r' hline)).congr_deriv
            (by simp [hev_v, g2, gv1, continuousMultilinearCurryLeftEquiv])
        have hgv_prod : ∏ m, ‖gv m‖ ≤ ∏ m, ‖v m‖ :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun m _ =>
            (incL.le_opNorm (v m)).trans (mul_le_of_le_one_left (norm_nonneg _) hincL_norm)
        have hyt : |y.2| ≤ 1 / 4 := abs_le.2 ⟨hy.2.1.le, hy.2.2.le⟩
        have hg0_bd : ∀ r', |g0 r'| ≤ (M * rexp (-a * c' ^ 2) * ∏ m, ‖v m‖) * rexp (-b * r' ^ 2) := fun r' => by
          rw [← Real.norm_eq_abs]
          refine ((iteratedFDeriv ℝ k _ _).le_opNorm gv).trans ?_
          have hb1 := hbd_H k (by omega) y.1 ⟨hy.1.1.le, hy.1.2.le⟩ y.2 hyt r'
          rw [sub_eq_add_neg, Real.exp_add] at hb1
          calc ‖iteratedFDeriv ℝ k _ _‖ * ∏ m, ‖gv m‖
              ≤ (M * (rexp (-a * c' ^ 2) * rexp (-b * r' ^ 2))) * ∏ m, ‖v m‖ := by gcongr
            _ = _ := by ring
        have hg1_bd : ∀ r', |g1 r'| ≤ (M * rexp (-a * c' ^ 2) * ∏ m, ‖v m‖) * rexp (-b * r' ^ 2) := fun r' => by
          rw [← Real.norm_eq_abs]
          refine ((iteratedFDeriv ℝ (k + 1) _ _).le_opNorm (Fin.cons er gv)).trans ?_
          rw [Fin.prod_univ_succ, Fin.cons_zero, her, one_mul]
          have hb1 := hbd_H (k + 1) (by omega) y.1 ⟨hy.1.1.le, hy.1.2.le⟩ y.2 hyt r'
          rw [sub_eq_add_neg, Real.exp_add] at hb1
          calc ‖iteratedFDeriv ℝ (k + 1) _ _‖ * ∏ m, ‖gv m‖
              ≤ (M * (rexp (-a * c' ^ 2) * rexp (-b * r' ^ 2))) * ∏ m, ‖v m‖ := by gcongr
            _ = _ := by ring
        have hg2_bd : ∀ r', |g2 r'| ≤ (M * rexp (-a * c' ^ 2) * ∏ m, ‖v m‖) * rexp (-b * r' ^ 2) := fun r' => by
          rw [← Real.norm_eq_abs]
          refine ((iteratedFDeriv ℝ (k + 2) _ _).le_opNorm (Fin.cons er (Fin.cons er gv))).trans ?_
          rw [Fin.prod_univ_succ, Fin.cons_zero, her, one_mul,
            Fin.prod_univ_succ, Fin.cons_zero, her, one_mul]
          have hb1 := hbd_H (k + 2) (by omega) y.1 ⟨hy.1.1.le, hy.1.2.le⟩ y.2 hyt r'
          rw [sub_eq_add_neg, Real.exp_add] at hb1
          calc ‖iteratedFDeriv ℝ (k + 2) _ _‖ * ∏ m, ‖gv m‖
              ≤ (M * (rexp (-a * c' ^ 2) * rexp (-b * r' ^ 2))) * ∏ m, ‖v m‖ := by gcongr
            _ = _ := by ring
        have hi0 : Integrable g0 :=
          ((integrable_exp_neg_mul_sq hb).const_mul _).mono'
            (continuous_iff_continuousAt.2 fun r' => (hderiv01 r').continuousAt).aestronglyMeasurable
            (Filter.Eventually.of_forall fun r' => by rw [Real.norm_eq_abs]; exact hg0_bd r')
        have hi1 : Integrable g1 :=
          ((integrable_exp_neg_mul_sq hb).const_mul _).mono'
            (continuous_iff_continuousAt.2 fun r' => (hderiv12 r').continuousAt).aestronglyMeasurable
            (Filter.Eventually.of_forall fun r' => by rw [Real.norm_eq_abs]; exact hg1_bd r')
        have hi2 : Integrable g2 := by
          have hc2 : Continuous g2 := by
            have hco := hcd_H.continuousOn_iteratedFDerivWithin (by exact_mod_cast (show k + 2 ≤ 8 by omega))
              hUopen.uniqueDiffOn
            have hcT : Continuous (fun r' : ℝ =>
                iteratedFDeriv ℝ (k + 2) (cylKernelHSc F ε q i j c' θ) (y.1, y.2, r')) :=
              continuous_iff_continuousOn_univ.2
                ((hco.comp (by fun_prop : Continuous fun r' : ℝ => (y.1, y.2, r')).continuousOn
                  (fun r' _ => hV_sub_U y hy r')).congr fun r' _ =>
                    iteratedFDerivWithin_of_isOpen hUopen (hV_sub_U y hy r'))
            let gv2 : Fin (k + 2) → ℝ × ℝ × ℝ := Fin.cons er (Fin.cons er gv)
            exact (ContinuousLinearMap.mk' ℝ (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 2) => ℝ × ℝ × ℝ) ℝ =>
              T gv2) (fun _ _ => rfl) (fun _ _ => rfl)
              ⟨∏ m, ‖gv2 m‖, fun T => by simpa [mul_comm] using T.le_opNorm gv2⟩).continuous.comp hcT
          exact ((integrable_exp_neg_mul_sq hb).const_mul _).mono' hc2.aestronglyMeasurable
            (Filter.Eventually.of_forall fun r' => by rw [Real.norm_eq_abs]; exact hg2_bd r')
        simp_rw [hg0_eq]
        have hibp := fourier_1d_ibp2_pos hderiv01 hderiv12 hi0 hi1 hi2 σ_ν
        have hgi : ∀ {f : ℝ → ℝ}, Integrable f →
            (∀ r', |f r'| ≤ (M * rexp (-a * c' ^ 2) * ∏ m, ‖v m‖) * rexp (-b * r' ^ 2)) →
            ∫ r', |f r'| ≤ M * √(π / b) * rexp (-a * c' ^ 2) * ∏ m, ‖v m‖ := fun hf hfb => by
          calc ∫ r', |f r'| ≤ ∫ r', (M * rexp (-a * c' ^ 2) * ∏ m, ‖v m‖) * rexp (-b * r' ^ 2) :=
                integral_mono hf.abs ((integrable_exp_neg_mul_sq hb).const_mul _) hfb
            _ = (M * rexp (-a * c' ^ 2) * ∏ m, ‖v m‖) * ∫ r', rexp (-b * r' ^ 2) :=
                integral_const_mul _ _
            _ = M * √(π / b) * rexp (-a * c' ^ 2) * ∏ m, ‖v m‖ := by
                rw [integral_gaussian b]; ring
        refine hibp.trans ?_
        have h1 := hgi hi0 hg0_bd
        have h2 := hgi hi2 hg2_bd
        calc ((∫ r', |g0 r'|) + ∫ r', |g2 r'|) / (1 + (2 * π * σ_ν) ^ 2)
            ≤ (2 * M * √(π / b) * rexp (-a * c' ^ 2) * ∏ m, ‖v m‖) / (1 + (2 * π * σ_ν) ^ 2) := by
              gcongr; linarith
          _ = (2 * M * √(π / b)) * rexp (-a * c' ^ 2) / (1 + (2 * π * σ_ν) ^ 2) * ∏ m, ‖v m‖ := by ring
      -- Prove `ContDiffOn ℝ k (J c' θ) V` and `iteratedFDeriv ℝ k (J c' θ) y = ∫ r', G_int k y r'`
      have hJ_iter : ∀ k ≤ 6,
          ContDiffOn ℝ k (J c' θ) V ∧
          ∀ y ∈ V, iteratedFDeriv ℝ k (J c' θ) y = ∫ r' : ℝ, G_int k y r' := by
        intro k hk
        induction k with
        | zero =>
          refine ⟨?_, fun y hy => ?_⟩
          · rw [contDiffOn_zero]
            intro y hy
            refine (MeasureTheory.continuousAt_of_dominated
              (bound := fun r' => (M * rexp (-a * c' ^ 2)) * rexp (-b * r' ^ 2))
              (by filter_upwards [hV.mem_nhds hy] with y' hy'
                  exact ((hG_cont_r 0 (by omega) y' hy').continuousAt.continuous.aestronglyMeasurable |> fun _ => by
                    have hc0 : Continuous (fun r' =>
                        ((cylKernelHSc F ε q i j c' θ (y'.1, y'.2, r') : ℝ) : ℂ) *
                          Complex.exp ((2 * π * r' * σ_ν : ℝ) * Complex.I)) := by
                      have := (hG_cont_r 0 (by omega) y' hy')
                      have heq : (fun r' => ((cylKernelHSc F ε q i j c' θ (y'.1, y'.2, r') : ℝ) : ℂ) *
                          Complex.exp ((2 * π * r' * σ_ν : ℝ) * Complex.I)) =
                          fun r' => G_int 0 y' r' Fin.elim0 := by
                        ext r'; simp [G_int, H_slice, mul_comm]
                      rw [heq]
                      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ℂ Fin.elim0).continuous.comp this
                    exact hc0.aestronglyMeasurable))
              (by filter_upwards [hV.mem_nhds hy] with y' hy'
                  exact Filter.Eventually.of_forall fun r' => by
                    have hb1 := hbd_H 0 (by omega) y'.1 ⟨hy'.1.1.le, hy'.1.2.le⟩ y'.2
                      (abs_le.2 ⟨hy'.2.1.le, hy'.2.2.le⟩) r'
                    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sub_eq_add_neg, Real.exp_add] at hb1
                    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                      Complex.norm_exp_ofReal_mul_I, mul_one]; linarith)
              ((integrable_exp_neg_mul_sq hb).const_mul _)
              (Filter.Eventually.of_forall fun r' => by
                have hc := (hcd_H.continuousOn.continuousAt (hUopen.mem_nhds (hV_sub_U y hy r'))).comp
                  (by fun_prop : Continuous fun w : ℝ × ℝ => (w.1, w.2, r')).continuousAt
                exact (Complex.continuous_ofReal.continuousAt.comp hc).mul continuousAt_const)).continuousWithinAt
          · ext v
            rw [iteratedFDeriv_zero_apply]
            let ev0 : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => ℝ × ℝ) ℂ →L[ℝ] ℂ :=
              ContinuousLinearMap.mk' ℝ (fun T => T v) (fun _ _ => rfl) (fun _ _ => rfl)
                ⟨1, fun T => by simpa using T.le_opNorm v⟩
            change J c' θ y = ev0 (∫ r', G_int 0 y r')
            rw [← ev0.integral_comp_comm (hG_int 0 (by omega) y hy)]
            refine integral_congr_ae (Filter.Eventually.of_forall fun r' => ?_)
            simp [ev0, G_int, H_slice, mul_comm]
        | succ k ih =>
          obtain ⟨hcd_k, heq_k⟩ := ih (Nat.le_of_succ_le hk)
          let curry : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => ℝ × ℝ) ℂ →L[ℝ]
              ((ℝ × ℝ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℂ) :=
            (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ × ℝ) ℂ).toContinuousLinearMap
          have hcurry_diff : ∀ y ∈ V,
              HasFDerivAt (iteratedFDeriv ℝ k (J c' θ)) (curry (∫ r' : ℝ, G_int (k + 1) y r')) y := by
            intro y hy
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV y hy
            have hev : iteratedFDeriv ℝ k (J c' θ) =ᶠ[𝓝 y] fun w => ∫ r' : ℝ, G_int k w r' := by
              filter_upwards [hV.mem_nhds hy] with w hw; exact heq_k w hw
            refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
            have hd_int := hasFDerivAt_integral_of_dominated_of_fderiv_le
              (s := Metric.ball y δ) (Metric.ball_mem_nhds y hδ)
              (F := fun w r' => G_int k w r') (F' := fun w r' => curry (G_int (k + 1) w r'))
              (bound := fun r' => (M * rexp (-a * c' ^ 2)) * rexp (-b * r' ^ 2))
              (by filter_upwards [Metric.ball_mem_nhds y hδ] with w hw
                  exact (hG_cont_r k (by omega) w (hball hw)).aestronglyMeasurable)
              (hG_int k (by omega) y hy)
              (curry.continuous.comp (hG_cont_r (k + 1) (by omega) y hy)).aestronglyMeasurable
              (Filter.Eventually.of_forall fun r' w hw => by
                have hnorm : ‖curry (G_int (k + 1) w r')‖ = ‖G_int (k + 1) w r'‖ :=
                  LinearIsometryEquiv.norm_map _ _
                rw [hnorm]; exact hG_bd (k + 1) (by omega) w (hball hw) r')
              ((integrable_exp_neg_mul_sq hb).const_mul _)
              (Filter.Eventually.of_forall fun r' w hw => by
                have hwV := hball hw
                have hcdAt := (hcd_H.contDiffAt (hUopen.mem_nhds (hV_sub_U w hwV r'))).of_le
                  (by exact_mod_cast (show k + 1 ≤ 8 by omega))
                have hcd_slice : ContDiffAt ℝ (k + 1) (H_slice r') w := by
                  have hcomp : H_slice r' = (fun z => cylKernelHSc F ε q i j c' θ (z + (0, 0, r'))) ∘ incL := by
                    ext z; simp [H_slice, incL]
                  rw [hcomp]
                  exact (hcdAt.comp (incL w) (contDiffAt_id.add contDiffAt_const)).comp w incL.contDiff.contDiffAt
                have hd_it : HasFDerivAt (iteratedFDeriv ℝ k (H_slice r'))
                    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ × ℝ) ℝ
                      (iteratedFDeriv ℝ (k + 1) (H_slice r') w)) w := by
                  have hd := (hcd_slice.differentiableAt_iteratedFDeriv
                    (by exact_mod_cast (Nat.lt_succ_self k))).hasFDerivAt
                  rwa [← iteratedFDeriv_succ_eq_comp_left, LinearIsometryEquiv.apply_symm_apply] at hd
                let liftC : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℝ →L[ℝ]
                    ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℂ :=
                  ContinuousLinearMap.mk' ℝ
                    (fun T => Complex.ofRealCLM.compContinuousMultilinearMap T •
                      Complex.exp ((2 * π * r' * σ_ν : ℝ) * Complex.I))
                    (fun _ _ => by ext v; simp [add_smul])
                    (fun c T => by ext v; simp [smul_smul, mul_comm])
                    ⟨1, fun T => by
                      rw [one_mul, norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one]
                      refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
                      rw [show ‖Complex.ofRealCLM‖ = 1 by simp, one_mul]⟩
                exact (liftC.hasFDerivAt.comp w hd_it).congr_fderiv (by
                  ext u v; simp [liftC, curry, G_int, continuousMultilinearCurryLeftEquiv]))
            have hcomm : ∫ r' : ℝ, curry (G_int (k + 1) y r') =
                curry (∫ r' : ℝ, G_int (k + 1) y r') :=
              curry.integral_comp_comm (hG_int (k + 1) (by omega) y hy)
            rw [← hcomm]; exact hd_int.2
          have heq_succ : ∀ y ∈ V, iteratedFDeriv ℝ (k + 1) (J c' θ) y =
              ∫ r' : ℝ, G_int (k + 1) y r' := fun y hy => by
            rw [iteratedFDeriv_succ_eq_comp_left]
            change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ × ℝ) ℂ).symm
              (fderiv ℝ (iteratedFDeriv ℝ k (J c' θ)) y) = _
            rw [(hcurry_diff y hy).fderiv, LinearIsometryEquiv.symm_apply_apply]
          have hcont_succ : ContinuousOn (iteratedFDeriv ℝ (k + 1) (J c' θ)) V := by
            intro y hy
            refine ContinuousWithinAt.congr ?_ (fun w hw => (heq_succ w hw).symm) (heq_succ y hy).symm
            exact (MeasureTheory.continuousAt_of_dominated
              (bound := fun r' => (M * rexp (-a * c' ^ 2)) * rexp (-b * r' ^ 2))
              (by filter_upwards [hV.mem_nhds hy] with w hw
                  exact (hG_cont_r (k + 1) (by omega) w hw).aestronglyMeasurable)
              (by filter_upwards [hV.mem_nhds hy] with w hw
                  exact Filter.Eventually.of_forall (hG_bd (k + 1) (by omega) w hw))
              ((integrable_exp_neg_mul_sq hb).const_mul _)
              (Filter.Eventually.of_forall fun r' =>
                (hG_cont_y (k + 1) (by omega) r').continuousAt (hV.mem_nhds hy))).continuousWithinAt
          have hcd_succ : ContDiffOn ℝ (k + 1) (J c' θ) V := by
            rw [contDiffOn_iff_continuousOn_differentiableOn_deriv hV.uniqueDiffOn]
            refine ⟨fun n hn => ?_, fun n hn => ?_⟩
            · have hn' : n ≤ k + 1 := Nat.cast_le.1 hn
              by_cases hnk : n = k + 1
              · subst hnk
                exact hcont_succ.congr fun y hy => iteratedFDerivWithin_of_isOpen hV hy
              · exact hcd_k.continuousOn_iteratedFDerivWithin (Nat.cast_le.2 (by omega))
                  hV.uniqueDiffOn
            · have hnle : n ≤ k := Nat.lt_succ_iff.1 (Nat.cast_lt.1 hn)
              by_cases hnk : n = k
              · subst hnk
                intro y hy
                have hev : iteratedFDerivWithin ℝ k (J c' θ) V =ᶠ[𝓝 y] iteratedFDeriv ℝ k (J c' θ) := by
                  filter_upwards [hV.mem_nhds hy] with w hw
                  exact iteratedFDerivWithin_of_isOpen hV hw
                exact ((hcurry_diff y hy).differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt
              · exact hcd_k.differentiableOn_iteratedFDerivWithin (Nat.cast_lt.2 (by omega))
                  hV.uniqueDiffOn
          exact ⟨hcd_succ, heq_succ⟩
      exact ⟨(hJ_iter 6 le_rfl).1, fun k hk y hy => by
        rw [(hJ_iter k hk).2 y hy]; exact hslice_r_ibp k hk y hy⟩
    -- Step B: Integrate `J c' θ (bendScaleCLM θ x)` over `(θ, c') ∈ Ioc 0 (2π) × ℝ` on `ball p rp`
    let μθc : Measure (ℝ × ℝ) := (volume.restrict (Ioc (0 : ℝ) (2 * π))).prod volume
    let F_entry : E4 → ℂ := fun x =>
      (1 / 2 : ℂ) * ∫ q' : ℝ × ℝ, J q'.2 q'.1 (bendScaleCLM q'.1 x) ∂μθc
    let Mk : (k : ℕ) → E4 → ℝ × ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin k => E4) ℂ :=
      fun k x q' =>
        (iteratedFDeriv ℝ k (J q'.2 q'.1) (bendScaleCLM q'.1 x)).compContinuousLinearMap
          (fun _ => bendScaleCLM q'.1)
    have hball_V : ∀ x ∈ Metric.ball p rp, ∀ θ : ℝ, bendScaleCLM θ x ∈ V := fun x hx θ => by
      have ht := hball_tube x hx
      refine ⟨ht.1 θ, abs_lt.1 ht.2⟩
    have hMk_norm : ∀ k ≤ 6, ∀ x ∈ Metric.ball p rp, ∀ q' : ℝ × ℝ,
        ‖Mk k x q'‖ ≤ 5 ^ k * (2 * M * √(π / b)) * rexp (-a * q'.2 ^ 2) /
          (1 + (2 * π * (q'.2 * ν 0 + ν 1 * Real.cos q'.1 + ν 2 * Real.sin q'.1)) ^ 2) := by
      intro k hk x hx q'
      dsimp only [Mk]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hpr : ∏ _ : Fin k, ‖bendScaleCLM q'.1‖ ≤ 5 ^ k :=
        (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          (fun _ _ => opNorm_bendScaleCLM_le q'.1)).trans (by simp)
      have hJbd := (hJ_all q'.2 q'.1).2 k hk (bendScaleCLM q'.1 x) (hball_V x hx q'.1)
      calc ‖iteratedFDeriv ℝ k (J q'.2 q'.1) (bendScaleCLM q'.1 x)‖ * ∏ _ : Fin k, ‖bendScaleCLM q'.1‖
          ≤ ((2 * M * √(π / b)) * rexp (-a * q'.2 ^ 2) /
              (1 + (2 * π * (q'.2 * ν 0 + ν 1 * Real.cos q'.1 + ν 2 * Real.sin q'.1)) ^ 2)) *
              5 ^ k := by gcongr
        _ = _ := by ring
    have hF_eq_ball : ∀ x ∈ Metric.ball p rp,
        scatCutMatSym F (x 0) (x 1) (x 2) (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
          (2 * π * (ν 0 / gamma0 q (x 3))) (2 * π * (ν 1 / gamma1 q (x 3)))
          (2 * π * (ν 2 / gamma1 q (x 3))) i j = F_entry x := by
      intro x hx
      have ht := hball_tube x hx
      have hcyl := scaleCutMatSym_eq_cyl_integral hF (by positivity : 0 < κ_min / 2) hε hq0 hq1
        ht.2.le (fun θ => ⟨(ht.1 θ).1.le, (ht.1 θ).2.le⟩) i j ν
      rw [hcyl]; dsimp only [F_entry]; congr 1
      have hJ_int_prod : Integrable (fun q' : ℝ × ℝ => J q'.2 q'.1 (bendScaleCLM q'.1 x)) μθc := by
        have hdom : Integrable (fun q' : ℝ × ℝ => (2 * M * √(π / b)) * rexp (-a * q'.2 ^ 2)) μθc := by
          simpa [one_mul] using (integrableOn_const (by simp : volume (Ioc (0 : ℝ) (2 * π)) < ⊤)).mul_prod
            ((integrable_exp_neg_mul_sq ha).const_mul (2 * M * √(π / b)))
        refine hdom.mono' ?_ (Filter.Eventually.of_forall fun q' => ?_)
        · have hmeas_H : Measurable (fun w : (ℝ × ℝ) × ℝ =>
              ((cylKernelHSc F ε q i j w.1.2 w.1.1 ((bendScaleCLM w.1.1 x).1, x 3, w.2) : ℝ) : ℂ) *
                Complex.exp ((2 * π * w.2 *
                  (w.1.2 * ν 0 + ν 1 * Real.cos w.1.1 + ν 2 * Real.sin w.1.1) : ℝ) * Complex.I)) := by
            unfold cylKernelHSc cylKernelH bendScaleCLM bendForm
            have hm_ψ : Measurable (psiCut ε) := (contDiff_psiCut hε).continuous.measurable
            have hm_chi : Measurable (fun κ : ℝ => chiMoment F (chiScaleRadius F) (chiScale F) κ / κ) := by
              unfold chiMoment; exact (StronglyMeasurable.integral_prod_right
                (by unfold chiScale; exact (((contDiff_psiCut (by positivity)).continuous.pow 2).mul
                  (Real.continuous_exp.comp (by fun_prop))).measurable.stronglyMeasurable)).measurable.div measurable_id
            have hm_ktv : ∀ idx : Fin 6, Measurable (fun t : ℝ × ℝ => kernelTensorVec t.1 (Real.cos t.2) (Real.sin t.2) idx) := by
              intro idx; fin_cases idx <;> (unfold kernelTensorVec; fun_prop)
            -- Measurability of `(θ, c', r') ↦ ...` since `x 3` is constant!
            fun_prop
          exact hmeas_H.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
        · have h := hMk_norm 0 (by omega) x hx q'
          have h0 : ‖J q'.2 q'.1 (bendScaleCLM q'.1 x)‖ = ‖Mk 0 x q'‖ := by
            simp [Mk, norm_iteratedFDeriv_zero]
          rw [h0]; simp only [pow_zero, one_mul] at h
          have hden : (1 : ℝ) ≤ 1 + (2 * π * (q'.2 * ν 0 + ν 1 * Real.cos q'.1 +
              ν 2 * Real.sin q'.1)) ^ 2 := by positivity
          exact h.trans (div_le_self (by positivity) hden)
      exact (integral_prod _ hJ_int_prod).symm
    have hMk_aesm : ∀ k ≤ 6, ∀ x ∈ Metric.ball p rp, AEStronglyMeasurable (Mk k x) μθc := by
      intro k hk x hx
      -- Measurability of `q' ↦ Mk k x q'` via continuity in `q'`!
      -- Actually `q' ↦ iteratedFDeriv ℝ k (J q'.2 q'.1) (bendScaleCLM q'.1 x)` is continuous in `q'`
      -- by dominated convergence on `r'`; even simpler, prove `Measurable` by induction on `k` via
      -- `aestronglyMeasurable_of_tendsto_ae` (difference quotients of `J`!)
      induction k with
      | zero =>
        have hcont0 : Continuous (fun q' : ℝ × ℝ => J q'.2 q'.1 (bendScaleCLM q'.1 x)) := by
          refine MeasureTheory.continuous_of_dominated
            (bound := fun r' => M * rexp (-b * r' ^ 2))
            (fun q' => by
              have h := (hJ_all q'.2 q'.1).1
              have hUopen : IsOpen (Ioo (κ_min / 3) (3 * κ_max) ×ˢ (Ioo (-1 / 3) (1 / 3) ×ˢ univ)) :=
                isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ)
              have hc := (hHbd hq0 hq1 i j q'.2 q'.1).1.continuousOn
              have hcont_r : Continuous (fun r' => cylKernelHSc F ε q i j q'.2 q'.1
                  ((bendScaleCLM q'.1 x).1, (bendScaleCLM q'.1 x).2, r')) :=
                continuous_iff_continuousOn_univ.2 (hc.comp
                  (by fun_prop : Continuous fun r' : ℝ => ((bendScaleCLM q'.1 x).1, (bendScaleCLM q'.1 x).2, r')).continuousOn
                  fun r' _ => ⟨⟨by linarith [(hball_tube x hx).1 q'.1 |>.1], by linarith [(hball_tube x hx).1 q'.1 |>.2]⟩,
                    ⟨⟨by linarith [(abs_lt.1 (hball_tube x hx).2).1], by linarith [(abs_lt.1 (hball_tube x hx).2).2]⟩, trivial⟩⟩)
              exact ((Complex.continuous_ofReal.comp hcont_r).mul (by fun_prop)).aestronglyMeasurable)
            (fun q' => Filter.Eventually.of_forall fun r' => by
              have hb1 := (hHbd hq0 hq1 i j q'.2 q'.1).2 0 (by omega)
                (bendScaleCLM q'.1 x).1 ⟨((hball_tube x hx).1 q'.1).1.le, ((hball_tube x hx).1 q'.1).2.le⟩
                (bendScaleCLM q'.1 x).2 (hball_tube x hx).2.le r'
              rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sub_eq_add_neg, Real.exp_add] at hb1
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
              have hce : rexp (-a * q'.2 ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg q'.2])
              calc |cylKernelHSc F ε q i j q'.2 q'.1 ((bendScaleCLM q'.1 x).1, (bendScaleCLM q'.1 x).2, r')|
                  ≤ M * (rexp (-a * q'.2 ^ 2) * rexp (-b * r' ^ 2)) := hb1
                _ ≤ M * (1 * rexp (-b * r' ^ 2)) := by gcongr
                _ = M * rexp (-b * r' ^ 2) := by ring)
            ((integrable_exp_neg_mul_sq hb).const_mul M)
            (Filter.Eventually.of_forall fun r' => by
              -- Continuous in `(θ, c')` for fixed `r'` and `x ∈ ball p rp`
              unfold cylKernelHSc cylKernelH
              have hκ_pos : ∀ θ : ℝ, 0 < (bendScaleCLM θ x).1 := fun θ =>
                lt_trans (by positivity) ((hball_tube x hx).1 θ).1
              have hχ_cont : Continuous (fun θ : ℝ =>
                  chiMoment F (chiScaleRadius F) (chiScale F) (bendScaleCLM θ x).1 /
                    (bendScaleCLM θ x).1) :=
                ((chiMoment_div_deriv_bound_N 8 (one_pos.trans_le hF) hκmin hκle).1.continuousOn).comp_continuous
                  (by unfold bendScaleCLM bendForm; fun_prop) hκ_pos
              have hktv_c : ∀ idx : Fin 6, Continuous (fun v : ℝ × ℝ =>
                  kernelTensorVec v.1 (Real.cos v.2) (Real.sin v.2) idx) := by
                intro idx; fin_cases idx <;> (unfold kernelTensorVec; fun_prop)
              have hψ_c : Continuous (fun v => psiCut ε v ^ 2) := (contDiff_psiCut hε).continuous.pow 2
              have hlin_c : Continuous (fun q' : ℝ × ℝ => (bendScaleCLM q'.1 x).1) := by
                unfold bendScaleCLM bendForm; fun_prop
              have he1 : Continuous (fun q' : ℝ × ℝ =>
                  gamma0 q (bendScaleCLM q'.1 x).2 *
                    (chiMoment F (chiScaleRadius F) (chiScale F) (bendScaleCLM q'.1 x).1 /
                      (bendScaleCLM q'.1 x).1 *
                      rexp (-F * ((sigma q (bendScaleCLM q'.1 x).2 * q'.2) ^ 2 /
                          (2 * (bendScaleCLM q'.1 x).1) +
                        (bendScaleCLM q'.1 x).1 * (gamma1 q (bendScaleCLM q'.1 x).2 * r') ^ 2 / 2)) *
                      kernelTensorVec (sigma q (bendScaleCLM q'.1 x).2 * q'.2 -
                          (bendScaleCLM q'.1 x).1 * (gamma1 q (bendScaleCLM q'.1 x).2 * r'))
                        (Real.cos q'.1) (Real.sin q'.1) i *
                      kernelTensorVec (sigma q (bendScaleCLM q'.1 x).2 * q'.2 +
                          (bendScaleCLM q'.1 x).1 * (gamma1 q (bendScaleCLM q'.1 x).2 * r'))
                        (Real.cos q'.1) (Real.sin q'.1) j *
                      psiCut ε (sigma q (bendScaleCLM q'.1 x).2 * q'.2 -
                          (bendScaleCLM q'.1 x).1 * (gamma1 q (bendScaleCLM q'.1 x).2 * r')) ^ 2)) := by
                have hc_t : (fun q' : ℝ × ℝ => (bendScaleCLM q'.1 x).2) = fun _ => x 3 := rfl
                simp_rw [hc_t]
                refine continuous_const.mul ((((hχ_cont.comp continuous_fst).mul
                  (Real.continuous_exp.comp (continuous_const.mul
                    (((continuous_const.mul continuous_snd).pow 2 |>.div (continuous_const.mul hlin_c)
                      fun q' => by linarith [hκ_pos q'.1]).add
                      ((hlin_c.mul continuous_const).div_const 2))))).mul
                  ((hktv_c i).comp (((continuous_const.mul continuous_snd).sub
                    (hlin_c.mul continuous_const)).prodMk continuous_fst))).mul
                  ((hktv_c j).comp (((continuous_const.mul continuous_snd).add
                    (hlin_c.mul continuous_const)).prodMk continuous_fst)) |>.mul
                  (hψ_c.comp ((continuous_const.mul continuous_snd).sub (hlin_c.mul continuous_const))))
              exact (Complex.continuous_ofReal.comp he1).mul (by fun_prop))
        have heq0 : Mk 0 x = fun q' =>
            (ContinuousMultilinearMap.mkPiRing ℝ (Fin 0) (J q'.2 q'.1 (bendScaleCLM q'.1 x))) := by
          ext q' v; simp [Mk, iteratedFDeriv_zero_apply, ContinuousMultilinearMap.mkPiRing_apply]
        rw [heq0]
        exact ((ContinuousMultilinearMap.mkPiRingCLM ℝ (Fin 0) ℂ).continuous.comp hcont0).aestronglyMeasurable
      | succ k ih =>
        -- Obtain measurability of `Mk (k + 1) x` as pointwise limit of difference quotients of `Mk k`
        obtain ⟨δ, hδ, hball_x⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball x hx
        -- On finite-dimensional `E4`, a multilinear map is measurable iff evaluation at every basis
        -- vector `ej4 m` is measurable; and `Mk (k + 1) x q' (Fin.cons (ej4 m) v)` is the limit of
        -- `n • (Mk k (x + (δ/(2(n+1))) • ej4 m) q' v - Mk k x q' v)`!
        have hev_meas : ∀ (m : Fin 4) (v : Fin k → E4),
            AEStronglyMeasurable (fun q' : ℝ × ℝ => Mk (k + 1) x q' (Fin.cons (EuclideanSpace.single m 1) v)) μθc := by
          intro m v
          let u : E4 := EuclideanSpace.single m 1
          have hu_norm : ‖u‖ = 1 := by simp [u]
          let seq : ℕ → ℝ × ℝ → ℂ := fun n q' =>
            (((2 * ((n : ℝ) + 1) / δ : ℝ) : ℂ) *
              (Mk k (x + (δ / (2 * ((n : ℝ) + 1))) • u) q' v - Mk k x q' v))
          have hseq_meas : ∀ n : ℕ, AEStronglyMeasurable (seq n) μθc := fun n => by
            have hmem : x + (δ / (2 * ((n : ℝ) + 1))) • u ∈ Metric.ball p rp := by
              refine hball_x ?_
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
                hu_norm, mul_one, abs_of_pos (by positivity)]
              have h1 : (2 : ℝ) * ((n : ℝ) + 1) ≥ 2 := by positivity
              exact div_lt_self hδ (by linarith)
            let ev_v : ContinuousMultilinearMap ℝ (fun _ : Fin k => E4) ℂ →L[ℝ] ℂ :=
              ContinuousLinearMap.mk' ℝ (fun T => T v) (fun _ _ => rfl) (fun _ _ => rfl)
                ⟨∏ r, ‖v r‖, fun T => by simpa [mul_comm] using T.le_opNorm v⟩
            exact aestronglyMeasurable_const.mul
              ((ev_v.continuous.comp_aestronglyMeasurable (ih (Nat.le_of_succ_le hk) _ hmem)).sub
                (ev_v.continuous.comp_aestronglyMeasurable (ih (Nat.le_of_succ_le hk) x hx)))
          refine aestronglyMeasurable_of_tendsto_ae atTop hseq_meas (Filter.Eventually.of_forall fun q' => ?_)
          have hcd_comp : ContDiffAt ℝ (k + 1) (fun z : E4 => J q'.2 q'.1 (bendScaleCLM q'.1 z)) x :=
            (((hJ_all q'.2 q'.1).1.contDiffAt (hV.mem_nhds (hball_V x hx q'.1))).of_le
              (by exact_mod_cast hk)).comp x (bendScaleCLM q'.1).contDiff.contDiffAt
          have hMk_eq : ∀ z ∈ Metric.ball p rp,
              Mk k z q' = iteratedFDeriv ℝ k (fun w : E4 => J q'.2 q'.1 (bendScaleCLM q'.1 w)) z := fun z hz => by
            symm
            exact (bendScaleCLM q'.1).iteratedFDeriv_comp_right
              (((hJ_all q'.2 q'.1).1.contDiffAt (hV.mem_nhds (hball_V z hz q'.1))).of_le
                (by exact_mod_cast (Nat.le_of_succ_le hk)))
          have hMk1_eq : Mk (k + 1) x q' =
              iteratedFDeriv ℝ (k + 1) (fun w : E4 => J q'.2 q'.1 (bendScaleCLM q'.1 w)) x := by
            symm
            exact (bendScaleCLM q'.1).iteratedFDeriv_comp_right
              (((hJ_all q'.2 q'.1).1.contDiffAt (hV.mem_nhds (hball_V x hx q'.1))).of_le
                (by exact_mod_cast hk))
          have hline : HasDerivAt (fun t : ℝ =>
              iteratedFDeriv ℝ k (fun w : E4 => J q'.2 q'.1 (bendScaleCLM q'.1 w)) (x + t • u) v)
              (Mk (k + 1) x q' (Fin.cons u v)) 0 := by
            have hd_it : HasFDerivAt (iteratedFDeriv ℝ k (fun w : E4 => J q'.2 q'.1 (bendScaleCLM q'.1 w)))
                (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E4) ℂ (Mk (k + 1) x q')) x := by
              rw [hMk1_eq]
              have hd := (hcd_comp.differentiableAt_iteratedFDeriv
                (by exact_mod_cast (Nat.lt_succ_self k))).hasFDerivAt
              rwa [← iteratedFDeriv_succ_eq_comp_left, LinearIsometryEquiv.apply_symm_apply] at hd
            have hl : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
            let ev_v : ContinuousMultilinearMap ℝ (fun _ : Fin k => E4) ℂ →L[ℝ] ℂ :=
              ContinuousLinearMap.mk' ℝ (fun T => T v) (fun _ _ => rfl) (fun _ _ => rfl)
                ⟨∏ r, ‖v r‖, fun T => by simpa [mul_comm] using T.le_opNorm v⟩
            have hc := ev_v.hasFDerivAt.comp_hasDerivAt 0
              (by simpa using hd_it.comp_hasDerivAt 0 hl)
            exact hc.congr_deriv (by simp [ev_v, continuousMultilinearCurryLeftEquiv])
          have htend := hline.tendsto_slope_zero_right
          have ht_seq : Tendsto (fun n : ℕ => δ / (2 * ((n : ℝ) + 1))) atTop (𝓝[>] 0) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, Filter.Eventually.of_forall fun n => by positivity⟩
            simpa using (tendsto_const_nhds (x := δ / 2)).div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have hlim := htend.comp ht_seq
          refine hlim.congr fun n => ?_
          have hmem : x + (δ / (2 * ((n : ℝ) + 1))) • u ∈ Metric.ball p rp := by
            refine hball_x ?_
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              hu_norm, mul_one, abs_of_pos (by positivity)]
            exact div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) n])
          simp only [Function.comp_apply, slope_def_field, zero_smul, add_zero, seq,
            hMk_eq _ hmem, hMk_eq x hx]
          rw [div_eq_inv_mul, Complex.real_smul]
          congr 1; push_cast; field_simp [hδ.ne']
        -- Reconstruct `Mk (k + 1) x` as a finite sum over `Fin (k + 1) → Fin 4` of basis evaluations!
        let basisVec : (Fin (k + 1) → Fin 4) → (Fin (k + 1) → E4) :=
          fun idx r => EuclideanSpace.single (idx r) 1
        let basisDual : (Fin (k + 1) → Fin 4) → ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => E4) ℝ :=
          fun idx => ContinuousMultilinearMap.mkPiRing ℝ (Fin (k + 1)) (1 : ℝ) |>.compContinuousLinearMap
            (fun r => EuclideanSpace.proj (idx r))
        have hdecomp : ∀ T : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => E4) ℂ,
            T = ∑ idx : Fin (k + 1) → Fin 4,
              ContinuousMultilinearMap.smulRight (basisDual idx) (T (basisVec idx)) := by
          intro T
          ext w
          simp only [ContinuousMultilinearMap.sum_apply, ContinuousMultilinearMap.smulRight_apply,
            basisDual, ContinuousMultilinearMap.compContinuousLinearMap_apply,
            ContinuousMultilinearMap.mkPiRing_apply, one_smul, EuclideanSpace.proj_apply]
          have hw : w = fun r => ∑ m : Fin 4, w r m • EuclideanSpace.single m (1 : ℝ) := by
            ext r j
            simp [Finset.sum_apply, PiLp.smul_apply, PiLp.single_apply]
          conv_lhs => rw [hw]
          rw [T.map_sum_finset]
          refine Finset.sum_congr rfl fun idx _ => ?_
          rw [T.map_smul_univ]; rfl
        have hMk_sum : Mk (k + 1) x = fun q' =>
            ∑ idx : Fin (k + 1) → Fin 4,
              ContinuousMultilinearMap.smulRight (basisDual idx) (Mk (k + 1) x q' (basisVec idx)) :=
          funext fun q' => hdecomp (Mk (k + 1) x q')
        rw [hMk_sum]
        refine Finset.aestronglyMeasurable_sum _ fun idx _ => ?_
        let mkR : ℂ →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => E4) ℂ :=
          ContinuousLinearMap.mk' ℝ (fun c => ContinuousMultilinearMap.smulRight (basisDual idx) c)
            (fun _ _ => by ext w; simp [smul_add]) (fun r c => by ext w; simp [smul_comm])
            ⟨‖basisDual idx‖, fun c => by
              rw [mul_comm]; exact ContinuousMultilinearMap.norm_smulRight_le _ _⟩
        have hbv : basisVec idx = Fin.cons (EuclideanSpace.single (idx 0) 1) (fun r => basisVec idx r.succ) := by
          ext r; refine Fin.cases rfl (fun _ => rfl) r
        have hm_idx := hev_meas (idx 0) (fun r => basisVec idx r.succ)
        rw [← hbv] at hm_idx
        exact mkR.continuous.comp_aestronglyMeasurable hm_idx
    -- Differentiate `F_entry` under the `(θ, c')` integral up to order 6 on `ball p rp`
    have hF_iter : ∀ k ≤ 6,
        ContDiffOn ℝ k F_entry (Metric.ball p rp) ∧
        ∀ x ∈ Metric.ball p rp,
          iteratedFDeriv ℝ k F_entry x = (1 / 2 : ℂ) • ∫ q' : ℝ × ℝ, Mk k x q' ∂μθc := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨?_, fun x hx => ?_⟩
        · rw [contDiffOn_zero]
          intro x hx
          refine (continuousAt_const.mul (MeasureTheory.continuousAt_of_dominated
            (bound := fun q' : ℝ × ℝ => (2 * M * √(π / b)) * rexp (-a * q'.2 ^ 2))
            (by filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
                have hm0 := hMk_aesm 0 (by omega) y hy
                let ev0 : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E4) ℂ →L[ℝ] ℂ :=
                  ContinuousLinearMap.mk' ℝ (fun T => T Fin.elim0) (fun _ _ => rfl) (fun _ _ => rfl)
                    ⟨1, fun T => by simpa using T.le_opNorm Fin.elim0⟩
                exact (ev0.continuous.comp_aestronglyMeasurable hm0).congr (Filter.Eventually.of_forall
                  fun q' => by simp [ev0, Mk, iteratedFDeriv_zero_apply]))
            (by filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
                exact Filter.Eventually.of_forall fun q' => by
                  have h := hMk_norm 0 (by omega) y hy q'
                  have h0 : ‖J q'.2 q'.1 (bendScaleCLM q'.1 y)‖ = ‖Mk 0 y q'‖ := by
                    simp [Mk, norm_iteratedFDeriv_zero]
                  rw [h0]; simp only [pow_zero, one_mul] at h
                  have hden : (1 : ℝ) ≤ 1 + (2 * π * (q'.2 * ν 0 + ν 1 * Real.cos q'.1 +
                      ν 2 * Real.sin q'.1)) ^ 2 := by positivity
                  exact h.trans (div_le_self (by positivity) hden))
            (by simpa [one_mul] using (integrableOn_const (by simp : volume (Ioc (0 : ℝ) (2 * π)) < ⊤)).mul_prod
                  ((integrable_exp_neg_mul_sq ha).const_mul (2 * M * √(π / b))))
            (Filter.Eventually.of_forall fun q' =>
              ((hJ_all q'.2 q'.1).1.continuousOn.continuousAt (hV.mem_nhds (hball_V x hx q'.1))).comp
                (bendScaleCLM q'.1).continuous.continuousAt))).continuousWithinAt
        · ext v
          rw [iteratedFDeriv_zero_apply]
          have hI0 : Integrable (Mk 0 x) μθc :=
            ((integrableOn_const (by simp : volume (Ioc (0 : ℝ) (2 * π)) < ⊤)).mul_prod
              ((integrable_exp_neg_mul_sq ha).const_mul (2 * M * √(π / b)))).mono'
              (hMk_aesm 0 (by omega) x hx) (Filter.Eventually.of_forall fun q' => by
                have h := hMk_norm 0 (by omega) x hx q'; simp only [pow_zero, one_mul] at h
                have hden : (1 : ℝ) ≤ 1 + (2 * π * (q'.2 * ν 0 + ν 1 * Real.cos q'.1 +
                    ν 2 * Real.sin q'.1)) ^ 2 := by positivity
                simpa [one_mul] using h.trans (div_le_self (by positivity) hden))
          let ev0 : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E4) ℂ →L[ℝ] ℂ :=
            ContinuousLinearMap.mk' ℝ (fun T => T v) (fun _ _ => rfl) (fun _ _ => rfl)
              ⟨1, fun T => by simpa using T.le_opNorm v⟩
          simp only [F_entry, ContinuousMultilinearMap.smul_apply]
          change (1 / 2 : ℂ) * _ = (1 / 2 : ℂ) • ev0 (∫ q', Mk 0 x q' ∂μθc)
          rw [← ev0.integral_comp_comm hI0, smul_eq_mul]
          congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun q' => ?_)
          simp [ev0, Mk, iteratedFDeriv_zero_apply]
      | succ k ih =>
        obtain ⟨hcd_k, heq_k⟩ := ih (Nat.le_of_succ_le hk)
        let curry : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => E4) ℂ →L[ℝ]
            (E4 →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => E4) ℂ) :=
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E4) ℂ).toContinuousLinearMap
        have hcurry_diff : ∀ x ∈ Metric.ball p rp,
            HasFDerivAt (iteratedFDeriv ℝ k F_entry)
              ((1 / 2 : ℂ) • curry (∫ q' : ℝ × ℝ, Mk (k + 1) x q' ∂μθc)) x := by
          intro x hx
          obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball x hx
          have hev : iteratedFDeriv ℝ k F_entry =ᶠ[𝓝 x]
              fun y => (1 / 2 : ℂ) • ∫ q' : ℝ × ℝ, Mk k y q' ∂μθc := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy; exact heq_k y hy
          refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
          have hI_k : Integrable (Mk k x) μθc :=
            ((integrableOn_const (by simp : volume (Ioc (0 : ℝ) (2 * π)) < ⊤)).mul_prod
              ((integrable_exp_neg_mul_sq ha).const_mul (5 ^ k * (2 * M * √(π / b))))).mono'
              (hMk_aesm k (Nat.le_of_succ_le hk) x hx) (Filter.Eventually.of_forall fun q' => by
                have h := hMk_norm k (Nat.le_of_succ_le hk) x hx q'
                have hden : (1 : ℝ) ≤ 1 + (2 * π * (q'.2 * ν 0 + ν 1 * Real.cos q'.1 +
                    ν 2 * Real.sin q'.1)) ^ 2 := by positivity
                simpa [one_mul] using h.trans (div_le_self (by positivity) hden))
          have hI_k1 : Integrable (Mk (k + 1) x) μθc :=
            ((integrableOn_const (by simp : volume (Ioc (0 : ℝ) (2 * π)) < ⊤)).mul_prod
              ((integrable_exp_neg_mul_sq ha).const_mul (5 ^ (k + 1) * (2 * M * √(π / b))))).mono'
              (hMk_aesm (k + 1) hk x hx) (Filter.Eventually.of_forall fun q' => by
                have h := hMk_norm (k + 1) hk x hx q'
                have hden : (1 : ℝ) ≤ 1 + (2 * π * (q'.2 * ν 0 + ν 1 * Real.cos q'.1 +
                    ν 2 * Real.sin q'.1)) ^ 2 := by positivity
                simpa [one_mul] using h.trans (div_le_self (by positivity) hden))
          have hd_int := hasFDerivAt_integral_of_dominated_of_fderiv_le
            (s := Metric.ball x δ) (Metric.ball_mem_nhds x hδ)
            (F := fun y q' => Mk k y q') (F' := fun y q' => curry (Mk (k + 1) y q'))
            (bound := fun q' => 5 ^ (k + 1) * (2 * M * √(π / b)) * rexp (-a * q'.2 ^ 2))
            (by filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
                exact hMk_aesm k (Nat.le_of_succ_le hk) y (hball_sub hy))
            hI_k (curry.continuous.comp_aestronglyMeasurable (hMk_aesm (k + 1) hk x hx))
            (Filter.Eventually.of_forall fun q' y hy => by
              have hnorm : ‖curry (Mk (k + 1) y q')‖ = ‖Mk (k + 1) y q'‖ :=
                LinearIsometryEquiv.norm_map _ _
              rw [hnorm]
              have h := hMk_norm (k + 1) hk y (hball_sub hy) q'
              have hden : (1 : ℝ) ≤ 1 + (2 * π * (q'.2 * ν 0 + ν 1 * Real.cos q'.1 +
                  ν 2 * Real.sin q'.1)) ^ 2 := by positivity
              exact h.trans (div_le_self (by positivity) hden))
            (by simpa [one_mul] using (integrableOn_const (by simp : volume (Ioc (0 : ℝ) (2 * π)) < ⊤)).mul_prod
                  ((integrable_exp_neg_mul_sq ha).const_mul (5 ^ (k + 1) * (2 * M * √(π / b)))))
            (Filter.Eventually.of_forall fun q' y hy => by
              have hyb := hball_sub hy
              have hcdJ : ContDiffAt ℝ (k + 1) (J q'.2 q'.1) (bendScaleCLM q'.1 y) :=
                ((hJ_all q'.2 q'.1).1.contDiffAt (hV.mem_nhds (hball_V y hyb q'.1))).of_le
                  (by exact_mod_cast hk)
              have hdJ : HasFDerivAt (iteratedFDeriv ℝ k (J q'.2 q'.1))
                  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ × ℝ) ℂ
                    (iteratedFDeriv ℝ (k + 1) (J q'.2 q'.1) (bendScaleCLM q'.1 y)))
                  (bendScaleCLM q'.1 y) := by
                have hd := (hcdJ.differentiableAt_iteratedFDeriv
                  (by exact_mod_cast (Nat.lt_succ_self k))).hasFDerivAt
                rwa [← iteratedFDeriv_succ_eq_comp_left, LinearIsometryEquiv.apply_symm_apply] at hd
              let compL : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℂ →L[ℝ]
                  ContinuousMultilinearMap ℝ (fun _ : Fin k => E4) ℂ :=
                ContinuousLinearMap.mk' ℝ
                  (fun T => T.compContinuousLinearMap (fun _ => bendScaleCLM q'.1))
                  (fun _ _ => by ext v; simp) (fun _ _ => by ext v; simp)
                  ⟨5 ^ k, fun T => (ContinuousMultilinearMap.norm_compContinuousLinearMap_le T _).trans (by
                    have : ∏ _ : Fin k, ‖bendScaleCLM q'.1‖ ≤ 5 ^ k :=
                      (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
                        (fun _ _ => opNorm_bendScaleCLM_le q'.1)).trans (by simp)
                    simpa [mul_comm] using mul_le_mul_of_nonneg_left this (norm_nonneg T))⟩
              exact (compL.hasFDerivAt.comp y (hdJ.comp y (bendScaleCLM q'.1).hasFDerivAt)).congr_fderiv
                (by ext w v; simp [curry, Mk, compL, continuousMultilinearCurryLeftEquiv]))
          have hcomm : ∫ q' : ℝ × ℝ, curry (Mk (k + 1) x q') ∂μθc =
              curry (∫ q' : ℝ × ℝ, Mk (k + 1) x q' ∂μθc) :=
            curry.integral_comp_comm hI_k1
          have hsm := (hd_int.2).const_smul (1 / 2 : ℂ)
          rw [hcomm] at hsm
          simpa [map_smul] using hsm
        have heq_succ : ∀ x ∈ Metric.ball p rp,
            iteratedFDeriv ℝ (k + 1) F_entry x = (1 / 2 : ℂ) • ∫ q' : ℝ × ℝ, Mk (k + 1) x q' ∂μθc := by
          intro x hx
          rw [iteratedFDeriv_succ_eq_comp_left]
          change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E4) ℂ).symm
            (fderiv ℝ (iteratedFDeriv ℝ k F_entry) x) = _
          rw [(hcurry_diff x hx).fderiv, map_smul, LinearIsometryEquiv.symm_apply_apply]
        have hcont_succ : ContinuousOn (iteratedFDeriv ℝ (k + 1) F_entry) (Metric.ball p rp) := by
          intro x hx
          refine ContinuousWithinAt.congr ?_ (fun y hy => (heq_succ y hy).symm) (heq_succ x hx).symm
          refine (continuousAt_const.smul (MeasureTheory.continuousAt_of_dominated
            (bound := fun q' : ℝ × ℝ => 5 ^ (k + 1) * (2 * M * √(π / b)) * rexp (-a * q'.2 ^ 2))
            (by filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
                exact hMk_aesm (k + 1) hk y hy)
            (by filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
                exact Filter.Eventually.of_forall fun q' => by
                  have h := hMk_norm (k + 1) hk y hy q'
                  have hden : (1 : ℝ) ≤ 1 + (2 * π * (q'.2 * ν 0 + ν 1 * Real.cos q'.1 +
                      ν 2 * Real.sin q'.1)) ^ 2 := by positivity
                  exact h.trans (div_le_self (by positivity) hden))
            (by simpa [one_mul] using (integrableOn_const (by simp : volume (Ioc (0 : ℝ) (2 * π)) < ⊤)).mul_prod
                  ((integrable_exp_neg_mul_sq ha).const_mul (5 ^ (k + 1) * (2 * M * √(π / b)))))
            (Filter.Eventually.of_forall fun q' => by
              have hcJ : ContinuousAt (fun y => iteratedFDeriv ℝ (k + 1) (J q'.2 q'.1) (bendScaleCLM q'.1 y)) x :=
                (((hJ_all q'.2 q'.1).1.contDiffAt (hV.mem_nhds (hball_V x hx q'.1))).of_le
                  (by exact_mod_cast hk) |>.continuousAt_iteratedFDeriv le_rfl).comp
                  (bendScaleCLM q'.1).continuous.continuousAt
              let compL : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => ℝ × ℝ) ℂ →L[ℝ]
                  ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => E4) ℂ :=
                ContinuousLinearMap.mk' ℝ
                  (fun T => T.compContinuousLinearMap (fun _ => bendScaleCLM q'.1))
                  (fun _ _ => by ext v; simp) (fun _ _ => by ext v; simp)
                  ⟨5 ^ (k + 1), fun T => (ContinuousMultilinearMap.norm_compContinuousLinearMap_le T _).trans (by
                    have : ∏ _ : Fin (k + 1), ‖bendScaleCLM q'.1‖ ≤ 5 ^ (k + 1) :=
                      (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
                        (fun _ _ => opNorm_bendScaleCLM_le q'.1)).trans (by simp)
                    simpa [mul_comm] using mul_le_mul_of_nonneg_left this (norm_nonneg T))⟩
              exact compL.continuous.continuousAt.comp hcJ))).continuousWithinAt
        have hcd_succ : ContDiffOn ℝ (k + 1) F_entry (Metric.ball p rp) := by
          rw [contDiffOn_iff_continuousOn_differentiableOn_deriv Metric.isOpen_ball.uniqueDiffOn]
          refine ⟨fun n hn => ?_, fun n hn => ?_⟩
          · have hn' : n ≤ k + 1 := Nat.cast_le.1 hn
            by_cases hnk : n = k + 1
            · subst hnk
              exact hcont_succ.congr fun y hy => iteratedFDerivWithin_of_isOpen Metric.isOpen_ball hy
            · exact hcd_k.continuousOn_iteratedFDerivWithin (Nat.cast_le.2 (by omega))
                Metric.isOpen_ball.uniqueDiffOn
          · have hnle : n ≤ k := Nat.lt_succ_iff.1 (Nat.cast_lt.1 hn)
            by_cases hnk : n = k
            · subst hnk
              intro y hy
              have hev : iteratedFDerivWithin ℝ k F_entry (Metric.ball p rp) =ᶠ[𝓝 y]
                  iteratedFDeriv ℝ k F_entry := by
                filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
                exact iteratedFDerivWithin_of_isOpen Metric.isOpen_ball hz
              exact ((hcurry_diff y hy).differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt
            · exact hcd_k.differentiableOn_iteratedFDerivWithin (Nat.cast_lt.2 (by omega))
                Metric.isOpen_ball.uniqueDiffOn
        exact ⟨hcd_succ, heq_succ⟩
    have hev_entry : (fun x : E4 =>
        scatCutMatSym F (x 0) (x 1) (x 2) (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
          (2 * π * (ν 0 / gamma0 q (x 3))) (2 * π * (ν 1 / gamma1 q (x 3)))
          (2 * π * (ν 2 / gamma1 q (x 3))) i j) =ᶠ[𝓝 p] F_entry := by
      filter_upwards [Metric.ball_mem_nhds p hrp] with x hx; exact hF_eq_ball x hx
    refine ⟨((hF_iter 6 le_rfl).1.contDiffAt (Metric.ball_mem_nhds p hrp)).congr_of_eventuallyEq
      hev_entry, fun k hk => ?_⟩
    rw [hev_entry.iteratedFDeriv_eq, (hF_iter k hk).2 p (Metric.mem_ball_self hrp), norm_smul,
      show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have hI_k : Integrable (Mk k p) μθc :=
      ((integrableOn_const (by simp : volume (Ioc (0 : ℝ) (2 * π)) < ⊤)).mul_prod
        ((integrable_exp_neg_mul_sq ha).const_mul (5 ^ k * (2 * M * √(π / b))))).mono'
        (hMk_aesm k hk p (Metric.mem_ball_self hrp)) (Filter.Eventually.of_forall fun q' => by
          have h := hMk_norm k hk p (Metric.mem_ball_self hrp) q'
          have hden : (1 : ℝ) ≤ 1 + (2 * π * (q'.2 * ν 0 + ν 1 * Real.cos q'.1 +
              ν 2 * Real.sin q'.1)) ^ 2 := by positivity
          simpa [one_mul] using h.trans (div_le_self (by positivity) hden))
    have hdom_rad : Integrable (fun q' : ℝ × ℝ =>
        5 ^ k * (2 * M * √(π / b)) *
          (rexp (-a * q'.2 ^ 2) *
            (1 + (2 * π * (q'.2 * ν 0 + ν 1 * Real.cos q'.1 + ν 2 * Real.sin q'.1)) ^ 2)⁻¹)) μθc :=
      ((integrableOn_const (by simp : volume (Ioc (0 : ℝ) (2 * π)) < ⊤)).mul_prod
        ((integrable_exp_neg_mul_sq ha).const_mul (5 ^ k * (2 * M * √(π / b))))).mono'
        (by fun_prop) (Filter.Eventually.of_forall fun q' => by
          rw [Real.norm_of_nonneg (by positivity), one_mul]
          have h1 : (1 + (2 * π * (q'.2 * ν 0 + ν 1 * Real.cos q'.1 + ν 2 * Real.sin q'.1)) ^ 2)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by positivity)
          calc _ ≤ 5 ^ k * (2 * M * √(π / b)) * (rexp (-a * q'.2 ^ 2) * 1) := by gcongr
            _ = _ := by ring)
    have hnorm_le : ‖∫ q' : ℝ × ℝ, Mk k p q' ∂μθc‖ ≤
        5 ^ k * (2 * M * √(π / b)) *
          ∫ θ in Ioc (0 : ℝ) (2 * π), ∫ c' : ℝ,
            rexp (-a * c' ^ 2) *
              (1 + (2 * π * (c' * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ := by
      calc ‖∫ q' : ℝ × ℝ, Mk k p q' ∂μθc‖
          ≤ ∫ q' : ℝ × ℝ, ‖Mk k p q'‖ ∂μθc := MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ q' : ℝ × ℝ, 5 ^ k * (2 * M * √(π / b)) *
              (rexp (-a * q'.2 ^ 2) *
                (1 + (2 * π * (q'.2 * ν 0 + ν 1 * Real.cos q'.1 + ν 2 * Real.sin q'.1)) ^ 2)⁻¹) ∂μθc :=
            integral_mono hI_k.norm hdom_rad fun q' => by
              simpa [div_eq_mul_inv, mul_assoc] using hMk_norm k hk p (Metric.mem_ball_self hrp) q'
        _ = 5 ^ k * (2 * M * √(π / b)) * ∫ q' : ℝ × ℝ,
              rexp (-a * q'.2 ^ 2) *
                (1 + (2 * π * (q'.2 * ν 0 + ν 1 * Real.cos q'.1 + ν 2 * Real.sin q'.1)) ^ 2)⁻¹ ∂μθc :=
            integral_const_mul _ _
        _ = _ := by
            congr 1
            exact integral_prod _ (by
              simpa [one_mul] using ((integrableOn_const (by simp : volume (Ioc (0 : ℝ) (2 * π)) < ⊤)).mul_prod
                (integrable_exp_neg_mul_sq ha)).mono' (by fun_prop) (Filter.Eventually.of_forall fun q' => by
                  rw [Real.norm_of_nonneg (by positivity), one_mul]
                  exact mul_le_of_le_one_right (Real.exp_pos _).le (inv_le_one_of_one_le₀ (by positivity))))
    have h5pow : (5 : ℝ) ^ k ≤ 5 ^ 6 := pow_le_pow_right₀ (by norm_num) hk
    calc (1 / 2 : ℝ) * ‖∫ q' : ℝ × ℝ, Mk k p q' ∂μθc‖
        ≤ (1 / 2 : ℝ) * (5 ^ k * (2 * M * √(π / b)) * (Crad / √(1 + ‖ν‖ ^ 2))) := by
          gcongr; exact hnorm_le.trans (mul_le_mul_of_nonneg_left (hrad ν) (by positivity))
      _ = 5 ^ k * (M * √(π / b)) * Crad / √(1 + ‖ν‖ ^ 2) := by ring
      _ ≤ C_entry / √(1 + ‖ν‖ ^ 2) := by dsimp only [C_entry]; gcongr
  -- Lift from the 36 entries `(i, j : Fin 6)` to `scaleCutSymCLM` via `cutSymCLM_eq_sum_matUnit`
  have hfun_sum : (fun x : E4 => scaleCutSymCLM F q (x 0) (x 1) (x 2) (x 3) ε ν) =
      fun x => ∑ i : Fin 6, ∑ j : Fin 6,
        scatCutMatSym F (x 0) (x 1) (x 2) (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
          (2 * π * (ν 0 / gamma0 q (x 3))) (2 * π * (ν 1 / gamma1 q (x 3)))
          (2 * π * (ν 2 / gamma1 q (x 3))) i j • matUnitCLM i j := by
    ext x v k
    unfold scaleCutSymCLM
    rw [cutSymCLM_eq_sum_matUnit]
    simp
  rw [hfun_sum]
  refine ⟨ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (hentry i j).1.smul contDiffAt_const, fun k hk => ?_⟩
  have hiter_sum : ∀ {ι : Type*} (S : Finset ι) (g : ι → E4 → (S6 →L[ℂ] S6)),
      (∀ x ∈ S, ContDiffAt ℝ k (g x) p) →
      iteratedFDeriv ℝ k (fun y => ∑ x ∈ S, g x y) p = ∑ x ∈ S, iteratedFDeriv ℝ k (g x) p := by
    intro ι S g hg
    classical
    induction S using Finset.induction_on with
    | empty => simp [iteratedFDeriv_const_of_ne]
    | insert x s hx ih =>
        have h1 := hg x (Finset.mem_insert_self x s)
        have h2 : ContDiffAt ℝ k (fun y => ∑ z ∈ s, g z y) p :=
          ContDiffAt.sum fun z hz => hg z (Finset.mem_insert_of_mem hz)
        have heq : (fun y => ∑ z ∈ insert x s, g z y) = fun y => g x y + ∑ z ∈ s, g z y := by
          ext y; exact Finset.sum_insert hx
        rw [heq, iteratedFDeriv_add h1 h2, Finset.sum_insert hx,
          ih fun z hz => hg z (Finset.mem_insert_of_mem hz)]
  rw [hiter_sum _ _ (fun i _ => ContDiffAt.sum fun j _ =>
    ((hentry i j).1.of_le (Nat.cast_le.2 hk)).smul contDiffAt_const)]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i : Fin 6, ‖iteratedFDeriv ℝ k (fun y => ∑ j : Fin 6, _ • matUnitCLM i j) p‖
      ≤ ∑ _i : Fin 6, (6 * (C_entry / √(1 + ‖ν‖ ^ 2))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hiter_sum _ _ (fun j _ => ((hentry i j).1.of_le (Nat.cast_le.2 hk)).smul contDiffAt_const)]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j : Fin 6, ‖iteratedFDeriv ℝ k (fun y => _ • matUnitCLM i j) p‖
            ≤ ∑ _j : Fin 6, (C_entry / √(1 + ‖ν‖ ^ 2)) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hclm := (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
                (matUnitCLM i j)).restrictScalars ℝ
              have hcomp : (fun y : E4 =>
                  scatCutMatSym F (y 0) (y 1) (y 2) (chiScaleRadius F) (chiScale F)
                    (fun μ => psiCut ε μ ^ 2) (2 * π * (ν 0 / gamma0 q (y 3)))
                    (2 * π * (ν 1 / gamma1 q (y 3))) (2 * π * (ν 2 / gamma1 q (y 3))) i j •
                    matUnitCLM i j) =
                  hclm ∘ (fun y : E4 =>
                    scatCutMatSym F (y 0) (y 1) (y 2) (chiScaleRadius F) (chiScale F)
                      (fun μ => psiCut ε μ ^ 2) (2 * π * (ν 0 / gamma0 q (y 3)))
                      (2 * π * (ν 1 / gamma1 q (y 3))) (2 * π * (ν 2 / gamma1 q (y 3))) i j) := by
                ext y; simp [hclm]
              rw [hcomp, hclm.iteratedFDeriv_comp_left ((hentry i j).1.of_le (Nat.cast_le.2 hk))]
              have hnorm_clm : ‖hclm‖ ≤ 1 := by
                refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
                simp only [hclm, ContinuousLinearMap.restrictScalars_apply,
                  ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, norm_smul,
                  one_mul]
                exact mul_le_of_le_one_right (norm_nonneg z) (opNorm_matUnitCLM_le i j)
              exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le hclm _).trans
                ((mul_le_mul hnorm_clm ((hentry i j).2 k hk) (norm_nonneg _) zero_le_one).trans
                  (by rw [one_mul]))
          _ = 6 * (C_entry / √(1 + ‖ν‖ ^ 2)) := by simp
    _ = C₆ / √(1 + ‖ν‖ ^ 2) := by simp [C₆]; ring

end ScaleBendDerivs

end MathlibExt.Analysis.Scattering.ScatScaleBendDeriv3D
