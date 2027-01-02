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

open Real Set MeasureTheory Filter Topology
open scoped InnerProductSpace FourierTransform ContDiff

namespace MathlibExt.Analysis.Scattering.ScatScaleBendDeriv3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D (kernelTensorVec chiMoment)
open MathlibExt.Analysis.Scattering.ScatCutKernelFourier3D (psiCut psiCut_eq_zero contDiff_psiCut
  chiScaleRadius chiScale cutNormalKernel scatCutMatSym fourier_cutNormalKernel
  integrable_cutNormalKernel)
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (S6)
open MathlibExt.Analysis.Scattering.ScatCutOpL23D (cutSymCLM continuous_cutSymCLM)
open MathlibExt.Analysis.Scattering.ScatBendCylDeriv3D (cyl_radon_decay_le cylKernelH
  fourier_1d_ibp2_pos scatCutMatSym_eq_cyl_integral chiMoment_div_deriv_bound_N matUnitCLM
  opNorm_matUnitCLM_le cutSymCLM_eq_sum_matUnit bendLinCLM opNorm_bendLinCLM_le
  one_add_abs_pow_mul_exp_neg_sq_le)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (s₀ ρc xc)

/-- 4D Euclidean parameter space `(a₁, a₂, b, t) ∈ ℝ⁴`. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

private def mkCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : ℝ) x, f (c • x) = c • f x) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C * ‖x‖) :
    E →L[ℝ] F :=
  LinearMap.mkContinuous ⟨⟨f, hadd⟩, hsmul⟩ hb.choose hb.choose_spec

@[simp]
private lemma mkCLM_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : ℝ) x, f (c • x) = c • f x) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C * ‖x‖) (x : E) :
    mkCLM f hadd hsmul hb x = f x := rfl

private lemma norm_compCLM_zero {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) F) (L : Fin 0 → G →L[ℝ] E) :
    ‖T.compContinuousLinearMap L‖ = ‖T Fin.elim0‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
    have hv : v = Fin.elim0 := funext fun i => i.elim0
    subst hv
    simp [show (fun i : Fin 0 => L i (Fin.elim0 i)) = Fin.elim0 from funext fun i => i.elim0]
  · simpa [show (fun i : Fin 0 => L i (Fin.elim0 i)) = Fin.elim0 from funext fun i => i.elim0]
      using (T.compContinuousLinearMap L).le_opNorm Fin.elim0

private lemma clm_iteratedFDeriv_ge_two {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (m : ℕ) (x : E) :
    iteratedFDeriv ℝ (m + 2) L x = 0 := by
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
    show fderiv ℝ (L : E → F) = fun _ => L from funext fun _ => L.fderiv,
    iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
  exact LinearIsometryEquiv.map_zero _

private lemma norm_clm_iteratedFDeriv_ge_two {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (m : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ (m + 2) L x‖ = 0 := by
  rw [clm_iteratedFDeriv_ge_two, norm_zero]

private lemma iteratedFDeriv_comp_right_open {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n : WithTop ℕ∞} {i : ℕ}
    {f : E → F} {s : Set E} (g : G →L[ℝ] E) (hf : ContDiffOn ℝ n f s) (hs : IsOpen s)
    {x : G} (hx : g x ∈ s) (hi : (i : WithTop ℕ∞) ≤ n) :
    iteratedFDeriv ℝ i (f ∘ g) x =
      (iteratedFDeriv ℝ i f (g x)).compContinuousLinearMap fun _ => g := by
  have hpre : IsOpen (g ⁻¹' s) := hs.preimage g.continuous
  rw [← iteratedFDerivWithin_of_isOpen _ hpre (show x ∈ g ⁻¹' s from hx),
    g.iteratedFDerivWithin_comp_right hf hs.uniqueDiffOn hpre.uniqueDiffOn hx hi,
    iteratedFDerivWithin_of_isOpen _ hs hx]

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
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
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
def phiQIntegrand (q : ℝ) : ℕ → ℝ → ℝ → ℝ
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
      simpa using ((hasDerivAt_id t).mul_const ((s * q) ^ (k + 1))).add_const
        (((k + 1 : ℕ) : ℝ) * (s * q) ^ k)
    have he : HasDerivAt (fun u => rexp (s * q * u)) (s * q * rexp (s * q * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (s * q)).exp
    exact (h1.mul he).congr_deriv (by push_cast; ring)

private lemma abs_phiQIntegrand_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ)
    {t s : ℝ} (ht : |t| ≤ 1 / 2) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |phiQIntegrand q k t s| ≤ 2 * (k + 1) := by
  have hsq0 : 0 ≤ s * q := mul_nonneg hs0 hq0
  have hsq1 : s * q ≤ 1 := by nlinarith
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
        abs_mul, abs_of_nonneg (a := ((k + 1 : ℕ) : ℝ)) (Nat.cast_nonneg _),
        abs_of_nonneg (pow_nonneg hsq0 _)]
      have h1 : |t| * (s * q) ^ (k + 1) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left hp1 (abs_nonneg _)).trans (by linarith)
      have h2 : ((k + 1 : ℕ) : ℝ) * (s * q) ^ k ≤ (k : ℝ) + 1 := by
        push_cast; nlinarith
      linarith
    have hprod : |t * (s * q) ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * (s * q) ^ k| * rexp (s * q * t) ≤
        ((k : ℝ) + 2) * 2 :=
      mul_le_mul hcoef hexp (Real.exp_pos _).le (by positivity)
    push_cast at hprod ⊢; linarith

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
              rw [abs_of_nonneg (mul_nonneg hs0 hq0)]; nlinarith
            nlinarith [abs_nonneg u]
          have h2 : |u * (s * q) ^ 1 + ((1 : ℕ) : ℝ) * (s * q) ^ 0| * rexp (s * q * u) ≤
              (|t| + 2) * rexp (|q| * (|t| + 1)) :=
            mul_le_mul h1 hexp (Real.exp_pos _).le (by positivity)
          dsimp only [B]; linarith [Real.exp_pos (|q| * (|t| + 1))])
        (intervalIntegrable_const (μ := volume))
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
          have hsq1 : s * q ≤ 1 := by nlinarith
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
              abs_mul, abs_of_nonneg (a := ((k + 2 : ℕ) : ℝ)) (Nat.cast_nonneg _),
              abs_of_nonneg (pow_nonneg hsq0 _)]
            push_cast
            nlinarith [abs_nonneg u]
          exact mul_le_mul hcoef hexp (Real.exp_pos _).le (by positivity))
        (intervalIntegrable_const (μ := volume))
        (Filter.Eventually.of_forall fun s _ u _ => hasDerivAt_phiQIntegrand q (k + 1) u s)
      exact hres.2
  have hcd : ContDiff ℝ ∞ (phiQ q) := by
    rw [contDiff_iff_continuous_differentiable]
    refine ⟨fun m _ => ?_, fun m _ => ?_⟩
    · have hcont_it : Continuous (iteratedDeriv m (phiQ q)) := by
        have hfun : iteratedDeriv m (phiQ q) =
            fun u => ∫ s in (0 : ℝ)..1, phiQIntegrand q m u s := funext fun u => (hall m u).1
        rw [hfun]
        exact continuous_iff_continuousAt.2 fun t => (hall m t).2.continuousAt
      rw [iteratedFDeriv_eq_equiv_comp]
      exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) ℝ).continuous.comp hcont_it
    · intro t
      have hdiff_it : DifferentiableAt ℝ (iteratedDeriv m (phiQ q)) t := by
        have hfun : iteratedDeriv m (phiQ q) =
            fun u => ∫ s in (0 : ℝ)..1, phiQIntegrand q m u s := funext fun u => (hall m u).1
        rw [hfun]
        exact (hall m t).2.differentiableAt
      rw [iteratedFDeriv_eq_equiv_comp]
      exact (ContinuousMultilinearMap.piFieldEquiv ℝ
        (Fin m) ℝ).toContinuousLinearEquiv.differentiableAt.comp
        t hdiff_it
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
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s => t * rexp (s * q * t)) (C := (1 / 2 : ℝ))
      (a := (0 : ℝ)) (b := 1) fun s hs => by
        rw [uIoc_of_le zero_le_one] at hs
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (s * q * t))]
        have hexp : rexp (s * q * t) ≤ 2 := by
          have harg : s * q * t ≤ 1 / 4 := by
            have : s * q ≤ 1 := by nlinarith [hs.1, hs.2]
            have : t ≤ 1 / 4 := (abs_le.1 ht).2
            nlinarith [mul_nonneg hs.1.le hq0]
          have h2 : rexp (1 / 4) ≤ 2 := by
            have h1 : rexp (1 / 4) ≤ rexp (1 / 2) := Real.exp_le_exp.2 (by norm_num)
            have hsq : rexp (1 / 2) ^ 2 = rexp 1 := by rw [← Real.exp_nat_mul]; norm_num
            have he1 : rexp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
            nlinarith [Real.exp_pos (1 / 2)]
          exact (Real.exp_le_exp.2 harg).trans h2
        have := mul_le_mul ht hexp (Real.exp_pos (s * q * t)).le (by norm_num)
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
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s => t * rexp (s * q * t)) (C := (2 / 3 : ℝ))
      (a := (0 : ℝ)) (b := 1) fun s hs => by
        rw [uIoc_of_le zero_le_one] at hs
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (s * q * t))]
        have hexp : rexp (s * q * t) ≤ 2 := by
          have harg : s * q * t ≤ 1 / 2 := by
            have : s * q ≤ 1 := by nlinarith [hs.1, hs.2]
            nlinarith [ht.2, mul_nonneg hs.1.le hq0]
          have hsq : rexp (1 / 2) ^ 2 = rexp 1 := by rw [← Real.exp_nat_mul]; norm_num
          have he1 : rexp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
          exact (Real.exp_le_exp.2 harg).trans (by nlinarith [Real.exp_pos (1 / 2)])
        have := mul_le_mul ht' hexp (Real.exp_pos (s * q * t)).le (by norm_num)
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
        clear x hx ih
        induction i with
        | zero => intro y _; simp
        | succ m ihm =>
          intro y hy
          rw [iteratedDeriv_succ]
          have hev : iteratedDeriv m (fun z : ℝ => z⁻¹) =ᶠ[𝓝 y]
              fun z => (-1 : ℝ) ^ m * (m.factorial : ℝ) * z ^ (-(m + 1 : ℤ)) := by
            filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz; exact ihm z hz
          rw [hev.deriv_eq]
          have hd : HasDerivAt (fun z : ℝ => z ^ (-(m + 1 : ℤ)))
              ((-(m + 1 : ℤ) : ℝ) * y ^ (-(m + 1 : ℤ) - 1)) y :=
            (hasDerivAt_zpow (-(m + 1 : ℤ)) y (Or.inl hy.ne')).congr_deriv (by push_cast; ring)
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
        (hasDerivAt_zpow (-(i + 1 : ℤ)) x (Or.inl hx.ne')).congr_deriv (by push_cast; ring)
      rw [(hd.const_mul ((-1 : ℝ) ^ i * (i.factorial : ℝ))).deriv]
      have hexp : (-(i + 1 : ℤ) - 1 : ℤ) = -(((i + 1 + 1 : ℕ) : ℤ)) := by omega
      rw [hexp, zpow_neg, zpow_natCast, Nat.factorial_succ]
      rw [show (-1 : ℝ) ^ i * (i.factorial : ℝ) * ((-(i + 1 : ℤ) : ℝ) * (x ^ (i + 1 + 1))⁻¹) =
          (-1 : ℝ) ^ (i + 1) * (((i + 1 : ℕ) * i.factorial : ℕ) : ℝ) / x ^ (i + 1 + 1) by
        push_cast; ring]
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (pow_pos hx _)]
  have hg1_bd : ∀ m ≤ 8, |iteratedDeriv m (gamma1 q) t| ≤ Mg1 := by
    intro m hm
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    rw [← iteratedFDerivWithin_of_isOpen _ isOpen_Ioo ht_mem]
    have hcomp : gamma1 q = (fun y : ℝ => y⁻¹) ∘ (fun u => 1 + phiQ q u) := rfl
    rw [hcomp]
    have hle := norm_iteratedFDerivWithin_comp_le
      (g := fun y : ℝ => y⁻¹) (f := fun u => 1 + phiQ q u) (n := m)
      (s := Ioo (-1 / 3) (1 / 3)) (t := Ioi (1 / 4))
      ((contDiffOn_inv (𝕜 := ℝ) (n := (8 : WithTop ℕ∞))).mono fun y hy =>
        (by linarith [Set.mem_Ioi.1 hy] : y ≠ 0))
      ((contDiff_const.add hcd_phi).contDiffOn.of_le (by simp))
      (by exact_mod_cast hm) isOpen_Ioi.uniqueDiffOn isOpen_Ioo.uniqueDiffOn
      (fun u hu => hphi_pos u hu) ht_mem (C := Cinv) (D := D1)
      (fun i hi => by
        rw [iteratedFDerivWithin_of_isOpen _ isOpen_Ioi (hphi_pos t ht_mem),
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
        rw [iteratedFDerivWithin_of_isOpen _ isOpen_Ioo ht_mem,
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
          (((hasDerivAt_id u).const_mul q).exp.congr_deriv (by simp; ring)).const_mul (q ^ n)
        rw [hd.deriv]; ring
    rw [hit m t, abs_mul, abs_of_nonneg (pow_nonneg hq0 _), abs_of_pos (Real.exp_pos _)]
    have hqpow : q ^ m ≤ 1 := pow_le_one₀ hq0 hq1
    have hqt_le : rexp (q * t) ≤ 2 := by
      have harg : q * t ≤ 1 / 4 := by
        have := (abs_le.1 ht).2; nlinarith
      have hsq : rexp (1 / 2) ^ 2 = rexp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have he1 : rexp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
      exact (Real.exp_le_exp.2 (by linarith : q * t ≤ 1 / 2)).trans
        (by nlinarith [Real.exp_pos (1 / 2)])
    exact (mul_le_mul hqpow hqt_le (Real.exp_pos (q * t)).le zero_le_one).trans
      (by dsimp only [M_exp]; linarith)
  have hmul_bd : ∀ {f g : ℝ → ℝ} {Mf Mg : ℝ}, 0 ≤ Mf → 0 ≤ Mg →
      ContDiffOn ℝ 8 f (Ioo (-1 / 3) (1 / 3)) → ContDiffOn ℝ 8 g (Ioo (-1 / 3) (1 / 3)) →
      (∀ m ≤ 8, |iteratedDeriv m f t| ≤ Mf) → (∀ m ≤ 8, |iteratedDeriv m g t| ≤ Mg) →
      ∀ m ≤ 8, |iteratedDeriv m (fun u => f u * g u) t| ≤ (2 ^ 8 : ℝ) * Mf * Mg := by
    intro f g Mf Mg hMf hMg hf hg hfb hgb m hm
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      ← iteratedFDerivWithin_of_isOpen _ isOpen_Ioo ht_mem]
    have hle := norm_iteratedFDerivWithin_mul_le hf hg isOpen_Ioo.uniqueDiffOn ht_mem
      (by exact_mod_cast hm)
    refine hle.trans ?_
    calc ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f (Ioo (-1 / 3) (1 / 3)) t‖ *
            ‖iteratedFDerivWithin ℝ (m - i) g (Ioo (-1 / 3) (1 / 3)) t‖
        ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * Mf * Mg := by
          refine Finset.sum_le_sum fun i hi => ?_
          have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          rw [iteratedFDerivWithin_of_isOpen _ isOpen_Ioo ht_mem,
            iteratedFDerivWithin_of_isOpen _ isOpen_Ioo ht_mem,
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
      _ ≤ (2 : ℝ) ^ 8 * Mf * Mg :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm) hMf) hMg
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
      map_smul' := fun c x => by ext i; fin_cases i <;> (simp [scaleDiag]; ring) }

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
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp [hγ₀.ne', hγ₁.ne']
  have hdet : |(scaleDiagCLM γ₀ γ₁).det| = γ₀ * γ₁ ^ 2 := by
    have hmat : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (scaleDiagCLM γ₀ γ₁).toLinearMap =
        Matrix.diagonal ![γ₀, γ₁, γ₁] := by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [scaleDiagCLM, scaleDiag, LinearMap.toMatrix_apply, Matrix.diagonal]
    have hdet' : (scaleDiagCLM γ₀ γ₁).det = γ₀ * γ₁ ^ 2 := by
      change LinearMap.det (scaleDiagCLM γ₀ γ₁).toLinearMap = _
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, hmat,
        Matrix.det_diagonal, Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hdet', abs_of_pos (by positivity)]
  have hinj : Set.InjOn (scaleDiagCLM γ₀ γ₁) Set.univ := fun x _ y _ hxy => by
    ext m
    have hm := congrArg (fun v : E3 => v m) hxy
    fin_cases m <;> simp [scaleDiagCLM, scaleDiag] at hm
    · exact hm.resolve_right hγ₀.ne'
    · exact hm.resolve_right hγ₁.ne'
    · exact hm.resolve_right hγ₁.ne'
  have hsurj : (scaleDiagCLM γ₀ γ₁) '' Set.univ = Set.univ := by
    ext y; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    refine ⟨WithLp.toLp 2 ![y 0 / γ₀, y 1 / γ₁, y 2 / γ₁], ?_⟩
    ext m; fin_cases m <;> simp [scaleDiagCLM, scaleDiag, mul_div_cancel₀, hγ₀.ne', hγ₁.ne']
  have hcov : ∫ Δ : E3,
      ((γ₀ * γ₁ ^ 2 * cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
          (fun μ => psiCut ε μ ^ 2) i j (scaleDiag γ₀ γ₁ Δ) : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ (scaleDiag γ₀ γ₁ Δ) ν') : ℂ) =
      ∫ Δ' : E3,
        ((cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
            (fun μ => psiCut ε μ ^ 2) i j Δ' : ℝ) : ℂ) *
          (Real.fourierChar (inner ℝ Δ' ν') : ℂ) := by
    have h1 := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
      (fun x _ => (scaleDiagCLM γ₀ γ₁).hasFDerivAt.hasFDerivWithinAt) hinj
      (fun Δ' : E3 =>
        ((cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
            (fun μ => psiCut ε μ ^ 2) i j Δ' : ℝ) : ℂ) *
          (Real.fourierChar (inner ℝ Δ' ν') : ℂ))
    rw [hsurj, setIntegral_univ, setIntegral_univ] at h1
    rw [h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun Δ => ?_)
    have hdet_eq : |(scaleDiagCLM γ₀ γ₁).det| = γ₀ * γ₁ ^ 2 := hdet
    change _ = |(scaleDiagCLM γ₀ γ₁).det| • _
    rw [hdet_eq, Complex.real_smul]
    simp [scaleDiagCLM, mul_assoc]
  have hF0 : 0 < F := one_pos.trans_le hF
  have hchi_cont : Continuous (chiScale F) := ScatCutKernelFourier3D.continuous_chiScale F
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
        dsimp only; unfold scaleCutKernel
        rw [hinn Δ]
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

/-- Scaled cylindrical density `H_sc(q, c', θ; κ, t, r') = γ₀(q,t) · cylKernelH(κ, σ(q,t) c', θ,
γ₁(q,t) r')`. -/
def cylKernelHSc (F ε q : ℝ) (i j : Fin 6) (c' θ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  gamma0 q p.2.1 * cylKernelH F ε i j p.1 (sigma q p.2.1 * c') θ (gamma1 q p.2.1 * p.2.2)

/-- Exact `(c', r')` rescaling of `ScatBendCylDeriv3D.scatCutMatSym_eq_cyl_integral`:
keeps the literal frequency phase `2π i r' (c' ν₀ + ν₁ cos θ +
  ν₂ sin θ)` with zero `ν` in `cylKernelHSc`. -/
theorem scaleCutMatSym_eq_cyl_integral {F κ_min κ_max q a₁ a₂ b t ε : ℝ} (hF : 1 ≤ F)
    (hκmin : 0 < κ_min) (hε : 0 < ε) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ht : |t| ≤ 1 / 4)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (i j : Fin 6) (ν : E3) :
    scatCutMatSym F a₁ a₂ b (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
        (2 * π * (ν 0 / gamma0 q t)) (2 * π * (ν 1 / gamma1 q t))
        (2 * π * (ν 2 / gamma1 q t)) i j =
      (1 / 2 : ℂ) * ∫ θ in Ioc (0 : ℝ) (2 * π), ∫ c' : ℝ, ∫ r' : ℝ,
        ((cylKernelHSc F ε q i j c' θ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ), t,
          r') : ℝ) : ℂ) *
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
  have hκle : κ_min ≤ κ_max := (hbend 0).1.trans (hbend 0).2
  have hbase := scatCutMatSym_eq_cyl_integral hF hκmin hκle hε hbend i j ν'
  have hν' : ν' 0 = ν 0 / γ₀ ∧ ν' 1 = ν 1 / γ₁ ∧ ν' 2 = ν 2 / γ₁ := by
    refine ⟨by simp [ν'], by simp [ν'], by simp [ν']⟩
  rw [hν'.1, hν'.2.1, hν'.2.2] at hbase
  rw [hbase]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
  -- Change variable `c = σ * c'` (`dc = σ dc'`) and `r = γ₁ * r'` (`dr = γ₁ dr'`), `σ * γ₁ = γ₀`!
  have hc_cov := Measure.integral_comp_mul_left
    (g := fun c : ℝ => ∫ r : ℝ,
      ((cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) c θ r : ℝ) : ℂ) *
        Complex.exp ((2 * π * r *
          (c * (ν 0 / γ₀) + (ν 1 / γ₁) * Real.cos θ + (ν 2 / γ₁) * Real.sin θ) : ℝ) * Complex.I))
    σ
  rw [abs_inv, abs_of_pos hσ] at hc_cov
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
    have hmul : ∀ z : ℂ, (σ : ℂ) * (σ⁻¹ • z) = z := fun z => by
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hσ.ne',
        Complex.ofReal_one, one_mul]
    have hmul_c := hmul (∫ y : ℝ, ∫ r : ℝ,
      ((cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) y θ r : ℝ) : ℂ) *
        Complex.exp ((2 * π * r *
          (y * (ν 0 / γ₀) + (ν 1 / γ₁) * Real.cos θ + (ν 2 / γ₁) * Real.sin θ) : ℝ) * Complex.I))
    rw [← hc_cov] at hmul_c
    exact hmul_c.symm
  rw [h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c' => ?_)
  dsimp only
  have hr_cov := Measure.integral_comp_mul_left
    (g := fun r : ℝ =>
      ((cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) (σ * c') θ r : ℝ) : ℂ) *
        Complex.exp ((2 * π * r *
          ((σ * c') * (ν 0 / γ₀) + (ν 1 / γ₁) * Real.cos θ +
            (ν 2 / γ₁) * Real.sin θ) : ℝ) * Complex.I))
    γ₁
  rw [abs_inv, abs_of_pos hγ₁] at hr_cov
  have h2 : ∫ r : ℝ,
        ((cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) (σ * c') θ r : ℝ) : ℂ) *
          Complex.exp ((2 * π * r *
            ((σ * c') * (ν 0 / γ₀) + (ν 1 / γ₁) * Real.cos θ +
              (ν 2 / γ₁) * Real.sin θ) : ℝ) * Complex.I) =
      (γ₁ : ℂ) * ∫ r' : ℝ,
        ((cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) (σ * c') θ (γ₁ *
          r') : ℝ) : ℂ) *
          Complex.exp ((2 * π * (γ₁ * r') *
            ((σ * c') * (ν 0 / γ₀) + (ν 1 / γ₁) * Real.cos θ +
              (ν 2 / γ₁) * Real.sin θ) : ℝ) * Complex.I) := by
    have hmul : ∀ z : ℂ, (γ₁ : ℂ) * (γ₁⁻¹ • z) = z := fun z => by
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hγ₁.ne',
        Complex.ofReal_one, one_mul]
    have hmul_r := hmul (∫ y : ℝ,
      ((cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) (σ * c') θ y : ℝ) : ℂ) *
        Complex.exp ((2 * π * y *
          ((σ * c') * (ν 0 / γ₀) + (ν 1 / γ₁) * Real.cos θ +
            (ν 2 / γ₁) * Real.sin θ) : ℝ) * Complex.I))
    rw [← hr_cov] at hmul_r
    exact hmul_r.symm
  rw [h2, ← mul_assoc, ← Complex.ofReal_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r' => ?_)
  dsimp only
  have hphase : 2 * π * (γ₁ * r') *
      ((σ * c') * (ν 0 / γ₀) + (ν 1 / γ₁) * Real.cos θ + (ν 2 / γ₁) * Real.sin θ) =
      2 * π * r' * (c' * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) := by
    rw [hγ₀_eq]; field_simp [hγ₁.ne', hσ.ne']
  rw [hphase]; unfold cylKernelHSc
  have hγ : σ * γ₁ = γ₀ := by rw [hγ₀_eq]; ring
  simp only [γ₀, γ₁, σ] at hγ ⊢
  rw [← mul_assoc, ← Complex.ofReal_mul, hγ]

end ScaledSymbol

/-! ## Section 3: Uniform `n ≤ 8` Derivative Bounds on `cylKernelHSc` & `k ≤ 6` `E4` Symbol Bound -/

section ScaleBendDerivs

private lemma cylKernelHSc_psi_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ Mψ : ℝ, 0 < Mψ ∧ ∀ m ≤ 8, ∀ v : ℝ,
      ‖iteratedFDeriv ℝ m (fun y => psiCut ε y ^ 2) v‖ ≤ Mψ := by
  have hcd_ψ2 : ContDiff ℝ ∞ (fun v => psiCut ε v ^ 2) := (contDiff_psiCut hε).pow 2
  have hbd_each : ∀ m : Fin 9, ∃ B : ℝ, ∀ v : ℝ,
      ‖iteratedFDeriv ℝ m.1 (fun y => psiCut ε y ^ 2) v‖ ≤ B := fun m => by
    have hcont : Continuous (fun v => ‖iteratedFDeriv ℝ m.1 (fun y => psiCut ε y ^ 2) v‖) :=
      (hcd_ψ2.continuous_iteratedFDeriv (by simp)).norm
    obtain ⟨B, hB⟩ := isCompact_Icc (a := -ε) (b := ε) |>.exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max B 0, fun v => ?_⟩
    by_cases hv : |v| ≤ ε
    · exact ((Real.norm_of_nonneg (norm_nonneg (iteratedFDeriv ℝ m.1 (fun y =>
      psiCut ε y ^ 2) v))) ▸
        hB v ⟨by linarith [(abs_le.1 hv).1], by linarith [(abs_le.1 hv).2]⟩).trans (le_max_left _ _)
    · push Not at hv
      have hev : (fun y => psiCut ε y ^ 2) =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {y : ℝ | ε / 2 < |y|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds (by linarith : ε / 2 < |v|)] with y hy
        rw [psiCut_eq_zero hε hy.le]; ring
      rw [(hev.iteratedFDeriv ℝ m.1).eq_of_nhds]
      cases hm0 : m.1 with
      | zero => simp
      | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
  choose B hB using hbd_each
  refine ⟨(∑ m : Fin 9, max (B m) 0) + 1, by positivity, fun m hm v => ?_⟩
  have hm9 : m < 9 := by omega
  have h1 := hB ⟨m, hm9⟩ v
  have h2 : max (B ⟨m, hm9⟩) 0 ≤ ∑ r : Fin 9, max (B r) 0 :=
    Finset.single_le_sum (fun r _ => le_max_right _ _) (Finset.mem_univ (⟨m, hm9⟩ : Fin 9))
  linarith [le_max_left (B ⟨m, hm9⟩) 0]

private lemma cylKernelHSc_prod_bound {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ U) {f g : ℝ × ℝ × ℝ → ℝ} {Mf Mg : ℝ} (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg)
    (hf : ContDiffOn ℝ 8 f U) (hg : ContDiffOn ℝ 8 g U)
    (hfb : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m f p‖ ≤ Mf)
    (hgb : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m g p‖ ≤ Mg) :
    ∀ n ≤ 8, ‖iteratedFDeriv ℝ n (fun x => f x * g x) p‖ ≤ (2 ^ 8 : ℝ) * Mf * Mg := by
  intro n hn
  rw [← iteratedFDerivWithin_of_isOpen _ hU hp]
  refine (norm_iteratedFDerivWithin_mul_le hf hg hU.uniqueDiffOn hp (by exact_mod_cast hn)).trans ?_
  calc ∑ r ∈ Finset.range (n + 1),
        (n.choose r : ℝ) * ‖iteratedFDerivWithin ℝ r f U p‖ *
          ‖iteratedFDerivWithin ℝ (n - r) g U p‖
      ≤ ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * Mf * Mg := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hrn : r ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
        rw [iteratedFDerivWithin_of_isOpen _ hU hp, iteratedFDerivWithin_of_isOpen _ hU hp]
        have h1 := hfb r (hrn.trans hn)
        have h2 := hgb (n - r) ((Nat.sub_le n r).trans hn)
        gcongr
    _ = (2 : ℝ) ^ n * Mf * Mg := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast; ring
    _ ≤ (2 : ℝ) ^ 8 * Mf * Mg :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hMf) hMg

private lemma cylKernelHSc_proj_bound {U : Set (ℝ × ℝ × ℝ)} {V : Set ℝ} (_hU : IsOpen U)
    (hV : IsOpen V) {L : ℝ × ℝ × ℝ →L[ℝ] ℝ} (hL : ‖L‖ ≤ 1) {f : ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (_hp : p ∈ U) (hLp : L p ∈ V) (hmap : MapsTo L U V) (hf : ContDiffOn ℝ 8 f V) {B : ℝ}
    (hB : 0 ≤ B) (hfb : ∀ m ≤ 8, |iteratedDeriv m f (L p)| ≤ B) :
    ContDiffOn ℝ 8 (fun x => f (L x)) U ∧
    ∀ n ≤ 8, ‖iteratedFDeriv ℝ n (fun x => f (L x)) p‖ ≤ B := by
  have hcd : ContDiffOn ℝ 8 (fun x => f (L x)) U := hf.comp L.contDiff.contDiffOn hmap
  refine ⟨hcd, fun n hn => ?_⟩
  rw [show (fun x => f (L x)) = f ∘ L from rfl,
    iteratedFDeriv_comp_right_open L hf hV hLp (by exact_mod_cast hn)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  have hprod1 : ∏ _ : Fin n, ‖L‖ ≤ 1 := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hL
  exact (mul_le_mul (hfb n hn) hprod1 (by positivity) hB).trans (by rw [mul_one])

private lemma cylKernelHSc_p3_sq_bound (κ t r' : ℝ) :
    ∀ m ≤ 8, ‖iteratedFDeriv ℝ m (fun x : ℝ × ℝ × ℝ => x.2.2 * x.2.2) (κ, t, r')‖ ≤
      3 * (1 + |r'|) ^ 2 := by
  set Lr : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hLr : ‖Lr‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa [Lr] using (norm_snd_le v.2).trans (norm_snd_le v)
  intro m _
  cases m with
  | zero =>
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, ← sq, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs r', abs_nonneg r']
  | succ m =>
    cases m with
    | zero =>
      rw [norm_iteratedFDeriv_one]
      have hd : HasFDerivAt (fun x : ℝ × ℝ × ℝ => Lr x * Lr x) ((2 * r') • Lr) (κ, t, r') :=
        (Lr.hasFDerivAt (x := (κ, t, r')) |>.mul (Lr.hasFDerivAt (x := (κ, t, r')))).congr_fderiv
          (ContinuousLinearMap.ext fun v => by simp [Lr]; ring)
      rw [show (fun x : ℝ × ℝ × ℝ => x.2.2 * x.2.2) = fun x => Lr x * Lr x from rfl,
        hd.fderiv, norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
      have : 2 * |r'| * ‖Lr‖ ≤ 2 * |r'| := mul_le_of_le_one_right (by positivity) hLr
      nlinarith [abs_nonneg r']
    | succ m =>
      have h1 : fderiv ℝ (fun x : ℝ × ℝ × ℝ => x.2.2 * x.2.2) =
          ((ContinuousLinearMap.smulRight ((2 : ℝ) • Lr) Lr) :
            (ℝ × ℝ × ℝ) →L[ℝ] ((ℝ × ℝ × ℝ) →L[ℝ] ℝ)) := by
        funext x
        have hd : HasFDerivAt (fun y : ℝ × ℝ × ℝ => Lr y * Lr y) ((2 * Lr x) • Lr) x :=
          (Lr.hasFDerivAt (x := x) |>.mul (Lr.hasFDerivAt (x := x))).congr_fderiv
            (ContinuousLinearMap.ext fun v => by simp; ring)
        rw [show (fun y : ℝ × ℝ × ℝ => y.2.2 * y.2.2) = fun y => Lr y * Lr y from rfl, hd.fderiv]
        exact ContinuousLinearMap.ext fun v => by simp [smul_eq_mul, mul_assoc]
      cases m with
      | zero =>
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
          LinearIsometryEquiv.norm_map, norm_iteratedFDeriv_one, h1, ContinuousLinearMap.fderiv]
        have hn : ‖ContinuousLinearMap.smulRight ((2 : ℝ) • Lr) Lr‖ ≤ 2 := by
          refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
          simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
            norm_smul, Real.norm_eq_abs]
          calc |(2 : ℝ) * Lr v| * ‖Lr‖ = 2 * |Lr v| * ‖Lr‖ := by rw [abs_mul, abs_two]
            _ ≤ 2 * (‖Lr‖ * ‖v‖) * 1 := by gcongr; exact Lr.le_opNorm v
            _ ≤ 2 * (1 * ‖v‖) * 1 := by gcongr
            _ = 2 * ‖v‖ := by ring
        nlinarith [abs_nonneg r']
      | succ m =>
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
          LinearIsometryEquiv.norm_map, h1, norm_clm_iteratedFDeriv_ge_two]
        positivity

private lemma cylKernelHSc_inv2_bound {κ_min κ_max κ t r' : ℝ} (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) (hκ : κ ∈ Icc (κ_min / 2) (2 * κ_max)) (ht : |t| ≤ 1 / 4) :
    ∀ m ≤ 8, ‖iteratedFDeriv ℝ m (fun x : ℝ × ℝ × ℝ => (2 * x.1)⁻¹) (κ, t, r')‖ ≤
      (8 : ℕ).factorial * max 1 (2 / κ_min) ^ 9 := by
  set U : Set (ℝ × ℝ × ℝ) := Ioo (κ_min / 3) (3 * κ_max) ×ˢ (Ioo (-1 / 3) (1 / 3) ×ˢ univ)
  have hU : IsOpen U := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ)
  set Lκ : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  have hLκ : ‖Lκ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa [Lκ] using norm_fst_le v
  have hpU : (κ, t, r') ∈ U :=
    ⟨⟨by linarith [hκ.1], by linarith [hκ.2, hκmin, hκle]⟩,
      ⟨⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩, trivial⟩⟩
  have hcd_inv2 : ContDiffOn ℝ 8 (fun y : ℝ => (2 * y)⁻¹) (Ioi 0) :=
    (contDiffOn_const.mul contDiffOn_id).inv fun y hy => by
      dsimp only [id_eq]; linarith [Set.mem_Ioi.1 hy]
  refine (cylKernelHSc_proj_bound hU isOpen_Ioi hLκ hpU
    (Set.mem_Ioi.2 (by simp only [Lκ, ContinuousLinearMap.coe_fst']; linarith [hκ.1]))
    (fun x hx => Set.mem_Ioi.2 (by simp only [Lκ, ContinuousLinearMap.coe_fst']; linarith [hx.1.1]))
    hcd_inv2 (by positivity) fun m hm => ?_).2
  change |iteratedDeriv m (fun y : ℝ => (2 * y)⁻¹) κ| ≤ _
  have hinv_eq : (fun y : ℝ => (2 * y)⁻¹) = fun y => (1 / 2 : ℝ) * y⁻¹ := by ext y; field_simp
  rw [hinv_eq, iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hderiv : ∀ s : ℕ, ∀ z ∈ Ioi (0 : ℝ),
      iteratedDeriv s (fun w : ℝ => w⁻¹) z =
        (-1 : ℝ) ^ s * (s.factorial : ℝ) * z ^ (-(s + 1 : ℤ)) := by
    intro s
    induction s with
    | zero => intro z _; simp
    | succ s ihs =>
      intro z hz
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv s (fun w : ℝ => w⁻¹) =ᶠ[𝓝 z]
          fun w => (-1 : ℝ) ^ s * (s.factorial : ℝ) * w ^ (-(s + 1 : ℤ)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hz] with w hw; exact ihs w hw
      rw [hev.deriv_eq]
      have hd : HasDerivAt (fun w : ℝ => w ^ (-(s + 1 : ℤ)))
          ((-(s + 1 : ℤ) : ℝ) * z ^ (-(s + 1 : ℤ) - 1)) z :=
        (hasDerivAt_zpow (-(s + 1 : ℤ)) z (Or.inl hz.ne')).congr_deriv (by push_cast; ring)
      rw [(hd.const_mul _).deriv,
        show (-(s + 1 : ℤ) - 1 : ℤ) = -((s + 1 : ℕ) + 1 : ℤ) by omega, Nat.factorial_succ]
      push_cast; ring
  rw [hderiv m κ (Set.mem_Ioi.2 (by linarith [hκ.1])),
    show (-(m + 1 : ℤ)) = -(((m + 1 : ℕ) : ℤ)) by omega, zpow_neg, zpow_natCast,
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
          have : 0 < κ := by linarith [hκ.1]
          positivity
        linarith
    _ ≤ (8 : ℕ).factorial * (2 / κ_min) ^ (m + 1) := h1
    _ ≤ (8 : ℕ).factorial * max 1 (2 / κ_min) ^ 9 := by gcongr

private lemma cylKernelHSc_ktv_bound (θ : ℝ) (idx : Fin 6) (r : ℕ) (v : ℝ) :
    ‖iteratedFDeriv ℝ r (fun y => kernelTensorVec y (Real.cos θ) (Real.sin θ) idx) v‖ ≤
      16 * (1 + |v|) ^ 2 := by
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
        rw [abs_mul, abs_mul, abs_two]
        nlinarith [abs_nonneg v]
      | succ r =>
        have hd2 : deriv (fun y : ℝ => (2 * a) * y + b) = fun _ => 2 * a := by
          ext y
          exact (((hasDerivAt_id y).const_mul (2 * a)).add_const b).congr_deriv (by ring) |>.deriv
        cases r with
        | zero =>
          rw [iteratedDeriv_succ', iteratedDeriv_one, hd1, hd2, abs_mul, abs_two]
          nlinarith [abs_nonneg v]
        | succ r =>
          rw [iteratedDeriv_succ', iteratedDeriv_succ', hd1, hd2]
          have : deriv (fun _ : ℝ => 2 * a) = (0 : ℝ → ℝ) := by ext y; simp
          rw [iteratedDeriv_succ', this, iteratedDeriv_const_zero, abs_zero]
          positivity
  fin_cases idx
  · convert hpoly 1 0 0 (by norm_num) (by norm_num) (by norm_num) using 3
    ext y; simp [kernelTensorVec]
  · convert hpoly 0 0 (Real.cos θ ^ 2) (by norm_num) (by norm_num)
      (by rw [abs_pow]; nlinarith [abs_nonneg (Real.cos θ)]) using 3
    ext y; simp [kernelTensorVec]
  · convert hpoly 0 0 (Real.sin θ ^ 2) (by norm_num) (by norm_num)
      (by rw [abs_pow]; nlinarith [abs_nonneg (Real.sin θ)]) using 3
    ext y; simp [kernelTensorVec]
  · convert hpoly 0 (√2 * Real.cos θ) 0 (by norm_num)
      (by rw [abs_mul]; nlinarith [abs_nonneg (Real.cos θ), abs_nonneg (√2)]) (by norm_num) using 3
    ext y; simp [kernelTensorVec]; ring
  · convert hpoly 0 (√2 * Real.sin θ) 0 (by norm_num)
      (by rw [abs_mul]; nlinarith [abs_nonneg (Real.sin θ), abs_nonneg (√2)]) (by norm_num) using 3
    ext y; simp [kernelTensorVec]; ring
  · convert hpoly 0 0 (√2 * Real.cos θ * Real.sin θ) (by norm_num) (by norm_num)
      (by rw [abs_mul, abs_mul]
          have : |√2| * |Real.cos θ| ≤ 2 := by nlinarith [abs_nonneg (√2), abs_nonneg (Real.cos θ)]
          nlinarith [abs_nonneg (Real.sin θ)]) using 3
    ext y; simp [kernelTensorVec]; ring

private lemma cylKernelHSc_f2_bound {F κ_min κ_max M_g Kinv fac8 q c' κ t r' : ℝ}
    (hF0 : 0 < F) (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max)
    (hMg : 0 < M_g) (hKinv_pos : 0 < Kinv) (hfac8_eq : fac8 = ((8 : ℕ).factorial : ℝ))
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hκ : κ ∈ Icc (κ_min / 2) (2 * κ_max)) (ht : |t| ≤ 1 / 4)
    (hcd_g1 : ContDiffOn ℝ 8 (gamma1 q) (Ioo (-1 / 3 : ℝ) (1 / 3)))
    (hcd_sig : ContDiffOn ℝ 8 (sigma q) (Ioo (-1 / 3 : ℝ) (1 / 3)))
    (hbd_g1p : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m (fun x : ℝ × ℝ × ℝ => gamma1 q x.2.1) (κ, t, r')‖ ≤ M_g)
    (hbd_sigp : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m (fun x : ℝ × ℝ × ℝ => sigma q x.2.1) (κ, t, r')‖ ≤ M_g)
    (hbd_p1 : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m (fun x : ℝ × ℝ × ℝ => x.1) (κ, t, r')‖ ≤ max 1 (2 *
      κ_max))
    (hbd_p3_sq : ∀ m ≤ 8,
      ‖iteratedFDeriv ℝ m (fun x : ℝ × ℝ × ℝ => x.2.2 * x.2.2) (κ, t, r')‖ ≤ 3 * (1 + |r'|) ^ 2)
    (hbd_invκ : ∀ m ≤ 8,
      ‖iteratedFDeriv ℝ m (fun x : ℝ × ℝ × ℝ => (2 * x.1)⁻¹) (κ, t, r')‖ ≤ Kinv) :
    let U : Set (ℝ × ℝ × ℝ) := Ioo (κ_min / 3) (3 * κ_max) ×ˢ (Ioo (-1 / 3) (1 / 3) ×ˢ univ)
    let Du1 : ℝ := (2 ^ 8 : ℝ) * ((2 ^ 8 : ℝ) * M_g * M_g) * Kinv
    let Du2 : ℝ := (2 ^ 8 : ℝ) * ((2 ^ 8 : ℝ) * max 1 (2 * κ_max) * ((2 ^ 8 : ℝ) * M_g * M_g)) * 3
    let Du : ℝ := max 1 (2 * F * (Du1 + Du2))
    let M2 : ℝ := fac8 * Du ^ 8
    let a₀ : ℝ := F / (32 * κ_max)
    let b₀ : ℝ := F * κ_min / 18
    let f2 : ℝ × ℝ × ℝ → ℝ := fun p =>
      rexp (-F * ((sigma q p.2.1 ^ 2 * (2 * p.1)⁻¹) * c' ^ 2 +
        ((p.1 * gamma1 q p.2.1 ^ 2) * (1 / 2)) * p.2.2 ^ 2))
    ContDiffOn ℝ 8 f2 U ∧
    ∀ m ≤ 8, ‖iteratedFDeriv ℝ m f2 (κ, t, r')‖ ≤
      M2 * ((1 + |c'|) ^ 16 * (1 + |r'|) ^ 16) * rexp (-(a₀ * c' ^ 2 + b₀ * r' ^ 2)) := by
  set U : Set (ℝ × ℝ × ℝ) := Ioo (κ_min / 3) (3 * κ_max) ×ˢ (Ioo (-1 / 3) (1 / 3) ×ˢ univ)
  set Du1 : ℝ := (2 ^ 8 : ℝ) * ((2 ^ 8 : ℝ) * M_g * M_g) * Kinv
  set Du2 : ℝ := (2 ^ 8 : ℝ) * ((2 ^ 8 : ℝ) * max 1 (2 * κ_max) * ((2 ^ 8 : ℝ) * M_g * M_g)) * 3
  set Du : ℝ := max 1 (2 * F * (Du1 + Du2))
  set M2 : ℝ := fac8 * Du ^ 8
  set a₀ : ℝ := F / (32 * κ_max)
  set b₀ : ℝ := F * κ_min / 18
  have hκmax : 0 < κ_max := hκmin.trans_le hκle
  have hU : IsOpen U := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ)
  set p : ℝ × ℝ × ℝ := (κ, t, r')
  have hpU : p ∈ U :=
    ⟨⟨by linarith [hκ.1], by linarith [hκ.2]⟩,
      ⟨⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩, trivial⟩⟩
  set Lκ : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  set Lt : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  set Lr : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hcd_p1 : ContDiffOn ℝ 8 (fun x : ℝ × ℝ × ℝ => x.1) U := Lκ.contDiff.contDiffOn
  have hcd_p3 : ContDiffOn ℝ 8 (fun x : ℝ × ℝ × ℝ => x.2.2) U := Lr.contDiff.contDiffOn
  have hcd_g1U : ContDiffOn ℝ 8 (fun x : ℝ × ℝ × ℝ => gamma1 q x.2.1) U :=
    hcd_g1.comp Lt.contDiff.contDiffOn fun x hx => hx.2.1
  have hcd_sigU : ContDiffOn ℝ 8 (fun x : ℝ × ℝ × ℝ => sigma q x.2.1) U :=
    hcd_sig.comp Lt.contDiff.contDiffOn fun x hx => hx.2.1
  have hcd_inv2U : ContDiffOn ℝ 8 (fun x : ℝ × ℝ × ℝ => (2 * x.1)⁻¹) U :=
    (contDiffOn_const.mul hcd_p1).inv fun x hx => by linarith [hx.1.1]
  let uFn : ℝ × ℝ × ℝ → ℝ := fun x =>
    -F * ((sigma q x.2.1 ^ 2 * (2 * x.1)⁻¹) * c' ^ 2 +
      ((x.1 * gamma1 q x.2.1 ^ 2) * (1 / 2)) * x.2.2 ^ 2)
  have hcd_u : ContDiffOn ℝ 8 uFn U :=
    contDiffOn_const.mul
      ((((hcd_sigU.pow 2).mul hcd_inv2U).mul contDiffOn_const).add
        (((hcd_p1.mul (hcd_g1U.pow 2)).mul contDiffOn_const).mul (hcd_p3.pow 2)))
  have hcd_f2 : ContDiffOn ℝ 8 (fun x => rexp (uFn x)) U :=
    Real.contDiff_exp.contDiffOn.comp hcd_u (mapsTo_univ _ _)
  refine ⟨hcd_f2, fun m hm => ?_⟩
  have hsc := scale_ratios_bounds hq0 hq1 ht
  have hc1 : 1 ≤ 1 + |c'| := by linarith [abs_nonneg c']
  have hr1 : 1 ≤ 1 + |r'| := by linarith [abs_nonneg r']
  have hbd_u : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m uFn p‖ ≤ Du * ((1 + |c'|) ^ 2 * (1 + |r'|) ^ 2) := by
    intro m hm
    have hsig2 := cylKernelHSc_prod_bound hU hpU hMg.le hMg.le hcd_sigU hcd_sigU hbd_sigp hbd_sigp
    have ht1_cd : ContDiffOn ℝ 8 (fun x : ℝ × ℝ × ℝ => sigma q x.2.1 * sigma q x.2.1 * (2 *
      x.1)⁻¹) U :=
      (hcd_sigU.mul hcd_sigU).mul hcd_inv2U
    have ht1_bd := cylKernelHSc_prod_bound hU hpU (by positivity) hKinv_pos.le
      (hcd_sigU.mul hcd_sigU) hcd_inv2U hsig2 hbd_invκ
    have hg12 := cylKernelHSc_prod_bound hU hpU hMg.le hMg.le hcd_g1U hcd_g1U hbd_g1p hbd_g1p
    have hkg12 := cylKernelHSc_prod_bound hU hpU (by positivity) (by positivity)
      hcd_p1 (hcd_g1U.mul hcd_g1U) hbd_p1 hg12
    have ht2_cd : ContDiffOn ℝ 8
        (fun x : ℝ × ℝ × ℝ => (x.1 * (gamma1 q x.2.1 * gamma1 q x.2.1)) * (x.2.2 * x.2.2)) U :=
      (hcd_p1.mul (hcd_g1U.mul hcd_g1U)).mul (hcd_p3.mul hcd_p3)
    have ht2_bd := cylKernelHSc_prod_bound hU hpU (by positivity) (by positivity)
      (hcd_p1.mul (hcd_g1U.mul hcd_g1U)) (hcd_p3.mul hcd_p3) hkg12 hbd_p3_sq
    have hu_eq : uFn =
        (fun x : ℝ × ℝ × ℝ => (-F * c' ^ 2) • (sigma q x.2.1 * sigma q x.2.1 * (2 * x.1)⁻¹)) +
        (fun x : ℝ × ℝ × ℝ =>
          (-F / 2) • ((x.1 * (gamma1 q x.2.1 * gamma1 q x.2.1)) * (x.2.2 * x.2.2))) := by
      ext x; dsimp only [uFn, Pi.add_apply]; simp [smul_eq_mul]; ring
    rw [hu_eq, iteratedFDeriv_add_apply
      ((ht1_cd.contDiffAt (hU.mem_nhds hpU)).of_le (by exact_mod_cast hm) |>.const_smul _)
      ((ht2_cd.contDiffAt (hU.mem_nhds hpU)).of_le (by exact_mod_cast hm) |>.const_smul _)]
    refine (norm_add_le _ _).trans ?_
    change ‖iteratedFDeriv ℝ m
          ((-F * c' ^ 2) • fun x : ℝ × ℝ × ℝ => sigma q x.2.1 * sigma q x.2.1 * (2 * x.1)⁻¹) p‖ +
        ‖iteratedFDeriv ℝ m
          ((-F / 2) • fun x : ℝ × ℝ × ℝ =>
            (x.1 * (gamma1 q x.2.1 * gamma1 q x.2.1)) * (x.2.2 * x.2.2)) p‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply
        ((ht1_cd.contDiffAt (hU.mem_nhds hpU)).of_le (by exact_mod_cast hm)),
      iteratedFDeriv_const_smul_apply
        ((ht2_cd.contDiffAt (hU.mem_nhds hpU)).of_le (by exact_mod_cast hm)),
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hca : |-F * c' ^ 2| = F * c' ^ 2 := by
      rw [abs_mul, abs_neg, abs_of_pos hF0, abs_of_nonneg (sq_nonneg _)]
    have hcb : |-F / 2| = F / 2 := by
      rw [abs_div, abs_neg, abs_of_pos hF0, abs_of_pos two_pos]
    rw [hca, hcb]
    have hc2 : c' ^ 2 ≤ (1 + |c'|) ^ 2 * (1 + |r'|) ^ 2 := by
      have hc2' : c' ^ 2 ≤ (1 + |c'|) ^ 2 := by nlinarith only [sq_abs c', abs_nonneg c']
      nlinarith only [hc2', one_le_pow₀ hr1 (n := 2), sq_nonneg (1 + |c'|)]
    have hr2 : (1 + |r'|) ^ 2 ≤ (1 + |c'|) ^ 2 * (1 + |r'|) ^ 2 := by
      nlinarith only [one_le_pow₀ hc1 (n := 2), sq_nonneg (1 + |r'|)]
    have h1 := ht1_bd m hm
    have h2 := ht2_bd m hm
    have hDu : 2 * F * (Du1 + Du2) ≤ Du := le_max_right _ _
    have hsum : F * c' ^ 2 * Du1 + F / 2 * (Du2 * (1 + |r'|) ^ 2) ≤
        Du * ((1 + |c'|) ^ 2 * (1 + |r'|) ^ 2) := by
      have hDu1_nn : 0 ≤ Du1 := by positivity
      have hDu2_nn : 0 ≤ Du2 := by positivity
      have h1' : F * c' ^ 2 * Du1 ≤ F * Du1 * ((1 + |c'|) ^ 2 * (1 + |r'|) ^ 2) := by
        calc F * c' ^ 2 * Du1 = (F * Du1) * c' ^ 2 := by ring
          _ ≤ (F * Du1) * ((1 + |c'|) ^ 2 * (1 + |r'|) ^ 2) :=
            mul_le_mul_of_nonneg_left hc2 (by positivity)
      have h2' : F / 2 * (Du2 * (1 + |r'|) ^ 2) ≤ F * Du2 * ((1 + |c'|) ^ 2 * (1 + |r'|) ^ 2) := by
        calc F / 2 * (Du2 * (1 + |r'|) ^ 2) = (F / 2 * Du2) * (1 + |r'|) ^ 2 := by ring
          _ ≤ (F * Du2) * ((1 + |c'|) ^ 2 * (1 + |r'|) ^ 2) :=
            mul_le_mul (by nlinarith only [hF0, hDu2_nn]) hr2 (by positivity) (by positivity)
      calc F * c' ^ 2 * Du1 + F / 2 * (Du2 * (1 + |r'|) ^ 2)
          ≤ (F * (Du1 + Du2)) * ((1 + |c'|) ^ 2 * (1 + |r'|) ^ 2) := by linarith only [h1', h2']
        _ ≤ Du * ((1 + |c'|) ^ 2 * (1 + |r'|) ^ 2) := by
          gcongr; nlinarith only [hDu, hF0, hDu1_nn, hDu2_nn]
    have hb1 : F * c' ^ 2 *
        ‖iteratedFDeriv ℝ m (fun x : ℝ × ℝ × ℝ => sigma q x.2.1 * sigma q x.2.1 * (2 * x.1)⁻¹) p‖ ≤
        F * c' ^ 2 * Du1 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hb2 : F / 2 *
        ‖iteratedFDeriv ℝ m
          (fun x : ℝ × ℝ × ℝ => (x.1 * (gamma1 q x.2.1 * gamma1 q x.2.1)) * (x.2.2 * x.2.2)) p‖ ≤
        F / 2 * (Du2 * (1 + |r'|) ^ 2) := by
      refine mul_le_mul_of_nonneg_left (h2.trans (le_of_eq ?_)) (by positivity)
      dsimp only [Du2]; ring
    exact (add_le_add hb1 hb2).trans hsum
  have hu_le_neg : uFn p ≤ -(a₀ * c' ^ 2 + b₀ * r' ^ 2) := by
    dsimp only [uFn, p, a₀, b₀]
    have hs_sq : (1 / 4 : ℝ) ≤ sigma q t ^ 2 := by nlinarith only [hsc.2.2.2.2.2.1]
    have hg_sq : (4 / 9 : ℝ) ≤ gamma1 q t ^ 2 := by nlinarith only [hsc.2.2.2.1]
    have h1 : 1 / (32 * κ_max) ≤ sigma q t ^ 2 * (2 * κ)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by linarith only [hκmin, hκ.1])]
      nlinarith only [hκ.2, hs_sq, hκmax]
    have h2 : κ_min / 18 ≤ κ * gamma1 q t ^ 2 * (1 / 2) := by
      nlinarith only [hκmin, hκ.1, hg_sq]
    have h3 : (1 / (32 * κ_max)) * c' ^ 2 + (κ_min / 18) * r' ^ 2 ≤
        sigma q t ^ 2 * (2 * κ)⁻¹ * c' ^ 2 + κ * gamma1 q t ^ 2 * (1 / 2) * r' ^ 2 := by
      nlinarith only [h1, h2, sq_nonneg c', sq_nonneg r']
    have heq_rhs : -(F / (32 * κ_max) * c' ^ 2 + F * κ_min / 18 * r' ^ 2) =
        -F * ((1 / (32 * κ_max)) * c' ^ 2 + (κ_min / 18) * r' ^ 2) := by ring
    rw [heq_rhs]
    nlinarith only [hF0, h3]
  rw [← iteratedFDerivWithin_of_isOpen _ hU hpU]
  set D_u := Du * ((1 + |c'|) ^ 2 * (1 + |r'|) ^ 2)
  have hDu_ge1 : 1 ≤ D_u :=
    one_le_mul_of_one_le_of_one_le (le_max_left _ _)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc1) (one_le_pow₀ hr1))
  have hexp_it : ∀ r : ℕ, iteratedDeriv r rexp = rexp := fun r => by
    induction r with
    | zero => rfl
    | succ r ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]
  have hle := norm_iteratedFDerivWithin_comp_le (g := rexp) (f := uFn) (n := m)
    (s := U) (t := univ) (Real.contDiff_exp.contDiffOn.of_le le_top) hcd_u
    (by exact_mod_cast hm) uniqueDiffOn_univ hU.uniqueDiffOn (mapsTo_univ _ _) hpU
    (C := rexp (uFn p)) (D := D_u)
    (fun r _ => by
      rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        hexp_it, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
    (fun r hr1 hrm => by
      rw [iteratedFDerivWithin_of_isOpen _ hU hpU]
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
        dsimp only [M2, D_u]; rw [hfac8_eq]; ring

private lemma cylKernelHSc_v_factors_bound {κ_min κ_max ε M_g Mψ fac8 q c' θ κ t r' : ℝ}
    (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hε : 0 < ε) (hMg : 0 < M_g) (hMψ : 0 < Mψ)
    (hfac8_eq : fac8 = ((8 : ℕ).factorial : ℝ))
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hκ : κ ∈ Icc (κ_min / 2) (2 * κ_max)) (ht : |t| ≤ 1 / 4)
    (i j : Fin 6)
    (hcd_g1 : ContDiffOn ℝ 8 (gamma1 q) (Ioo (-1 / 3 : ℝ) (1 / 3)))
    (hcd_sig : ContDiffOn ℝ 8 (sigma q) (Ioo (-1 / 3 : ℝ) (1 / 3)))
    (hbd_g1p : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m (fun x : ℝ × ℝ × ℝ => gamma1 q x.2.1) (κ, t, r')‖ ≤ M_g)
    (hbd_sigp : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m (fun x : ℝ × ℝ × ℝ => sigma q x.2.1) (κ, t, r')‖ ≤ M_g)
    (hbd_p1 : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m (fun x : ℝ × ℝ × ℝ => x.1) (κ, t, r')‖ ≤ max 1 (2 *
      κ_max))
    (hbd_p3 : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m (fun x : ℝ × ℝ × ℝ => x.2.2) (κ, t, r')‖ ≤ 1 + |r'|)
    (hbd_ψ : ∀ m ≤ 8, ∀ v : ℝ, ‖iteratedFDeriv ℝ m (fun w => psiCut ε w ^ 2) v‖ ≤ Mψ) :
    let U : Set (ℝ × ℝ × ℝ) := Ioo (κ_min / 3) (3 * κ_max) ×ˢ (Ioo (-1 / 3) (1 / 3) ×ˢ univ)
    let Dv : ℝ := max 1 (M_g + (2 ^ 8 : ℝ) * ((2 ^ 8 : ℝ) * max 1 (2 * κ_max) * M_g))
    let M3 : ℝ := fac8 * (16 * (4 + 4 * κ_max) ^ 2) * Dv ^ 8
    let M5 : ℝ := fac8 * Mψ * Dv ^ 8
    let vMinus : ℝ × ℝ × ℝ → ℝ := fun p => sigma q p.2.1 * c' - p.1 * gamma1 q p.2.1 * p.2.2
    let vPlus : ℝ × ℝ × ℝ → ℝ := fun p => sigma q p.2.1 * c' + p.1 * gamma1 q p.2.1 * p.2.2
    let f3 : ℝ × ℝ × ℝ → ℝ := fun p => kernelTensorVec (vMinus p) (Real.cos θ) (Real.sin θ) i
    let f4 : ℝ × ℝ × ℝ → ℝ := fun p => kernelTensorVec (vPlus p) (Real.cos θ) (Real.sin θ) j
    let f5 : ℝ × ℝ × ℝ → ℝ := fun p => psiCut ε (vMinus p) ^ 2
    ContDiffOn ℝ 8 f3 U ∧ ContDiffOn ℝ 8 f4 U ∧ ContDiffOn ℝ 8 f5 U ∧
    (∀ m ≤ 8, ‖iteratedFDeriv ℝ m f3 (κ, t, r')‖ ≤ M3 * ((1 + |c'|) ^ 10 * (1 + |r'|) ^ 10)) ∧
    (∀ m ≤ 8, ‖iteratedFDeriv ℝ m f4 (κ, t, r')‖ ≤ M3 * ((1 + |c'|) ^ 10 * (1 + |r'|) ^ 10)) ∧
    (∀ m ≤ 8, ‖iteratedFDeriv ℝ m f5 (κ, t, r')‖ ≤ M5 * ((1 + |c'|) ^ 8 * (1 + |r'|) ^ 8)) := by
  set U : Set (ℝ × ℝ × ℝ) := Ioo (κ_min / 3) (3 * κ_max) ×ˢ (Ioo (-1 / 3) (1 / 3) ×ˢ univ)
  set Dv : ℝ := max 1 (M_g + (2 ^ 8 : ℝ) * ((2 ^ 8 : ℝ) * max 1 (2 * κ_max) * M_g))
  set M3 : ℝ := fac8 * (16 * (4 + 4 * κ_max) ^ 2) * Dv ^ 8
  set M5 : ℝ := fac8 * Mψ * Dv ^ 8
  have hκmax : 0 < κ_max := hκmin.trans_le hκle
  have hU : IsOpen U := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ)
  set p : ℝ × ℝ × ℝ := (κ, t, r')
  have hpU : p ∈ U :=
    ⟨⟨by linarith [hκ.1], by linarith [hκ.2]⟩,
      ⟨⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩, trivial⟩⟩
  set Lκ : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  set Lt : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  set Lr : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hcd_p1 : ContDiffOn ℝ 8 (fun x : ℝ × ℝ × ℝ => x.1) U := Lκ.contDiff.contDiffOn
  have hcd_p3 : ContDiffOn ℝ 8 (fun x : ℝ × ℝ × ℝ => x.2.2) U := Lr.contDiff.contDiffOn
  have hcd_g1U : ContDiffOn ℝ 8 (fun x : ℝ × ℝ × ℝ => gamma1 q x.2.1) U :=
    hcd_g1.comp Lt.contDiff.contDiffOn fun x hx => hx.2.1
  have hcd_sigU : ContDiffOn ℝ 8 (fun x : ℝ × ℝ × ℝ => sigma q x.2.1) U :=
    hcd_sig.comp Lt.contDiff.contDiffOn fun x hx => hx.2.1
  let vMinus : ℝ × ℝ × ℝ → ℝ := fun x => sigma q x.2.1 * c' - x.1 * gamma1 q x.2.1 * x.2.2
  let vPlus : ℝ × ℝ × ℝ → ℝ := fun x => sigma q x.2.1 * c' + x.1 * gamma1 q x.2.1 * x.2.2
  have hcd_vm : ContDiffOn ℝ 8 vMinus U :=
    (hcd_sigU.mul contDiffOn_const).sub ((hcd_p1.mul hcd_g1U).mul hcd_p3)
  have hcd_vp : ContDiffOn ℝ 8 vPlus U :=
    (hcd_sigU.mul contDiffOn_const).add ((hcd_p1.mul hcd_g1U).mul hcd_p3)
  have hcd_ktv : ∀ (idx : Fin 6),
      ContDiff ℝ ∞ (fun v : ℝ => kernelTensorVec v (Real.cos θ) (Real.sin θ) idx) := by
    intro idx
    fin_cases idx <;>
      (dsimp only [kernelTensorVec, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue];
        fun_prop)
  have hcd_ψ2 : ContDiff ℝ ∞ (fun v => psiCut ε v ^ 2) := (contDiff_psiCut hε).pow 2
  have hcd_f3 : ContDiffOn ℝ 8 (fun x =>
    kernelTensorVec (vMinus x) (Real.cos θ) (Real.sin θ) i) U :=
    ((hcd_ktv i).contDiffOn.of_le (by simp)).comp hcd_vm (mapsTo_univ _ _)
  have hcd_f4 : ContDiffOn ℝ 8 (fun x => kernelTensorVec (vPlus x) (Real.cos θ) (Real.sin θ) j) U :=
    ((hcd_ktv j).contDiffOn.of_le (by simp)).comp hcd_vp (mapsTo_univ _ _)
  have hcd_f5 : ContDiffOn ℝ 8 (fun x => psiCut ε (vMinus x) ^ 2) U :=
    (hcd_ψ2.contDiffOn.of_le (by simp)).comp hcd_vm (mapsTo_univ _ _)
  have hsc := scale_ratios_bounds hq0 hq1 ht
  have hc1 : 1 ≤ 1 + |c'| := by linarith [abs_nonneg c']
  have hr1 : 1 ≤ 1 + |r'| := by linarith [abs_nonneg r']
  have hcr1 : 1 ≤ (1 + |c'|) * (1 + |r'|) := one_le_mul_of_one_le_of_one_le hc1 hr1
  have hbd_vpm : ∀ (sgn : ℝ), |sgn| = 1 →
      ∀ m ≤ 8, ‖iteratedFDeriv ℝ m
        (fun x : ℝ × ℝ × ℝ => sigma q x.2.1 * c' + sgn * (x.1 * gamma1 q x.2.1 * x.2.2)) p‖ ≤
        Dv * ((1 + |c'|) * (1 + |r'|)) := by
    intro sgn hsgn m hm
    have hkg1 := cylKernelHSc_prod_bound hU hpU (by positivity) hMg.le hcd_p1 hcd_g1U hbd_p1 hbd_g1p
    have hkg1r_cd : ContDiffOn ℝ 8 (fun x : ℝ × ℝ × ℝ => x.1 * gamma1 q x.2.1 * x.2.2) U :=
      (hcd_p1.mul hcd_g1U).mul hcd_p3
    have hkg1r := cylKernelHSc_prod_bound hU hpU (by positivity) (by positivity)
      (hcd_p1.mul hcd_g1U) hcd_p3 hkg1 hbd_p3
    have hlin : (fun x : ℝ × ℝ × ℝ => sigma q x.2.1 * c' + sgn * (x.1 * gamma1 q x.2.1 * x.2.2)) =
        (fun x : ℝ × ℝ × ℝ => c' • sigma q x.2.1) +
        (fun x : ℝ × ℝ × ℝ => sgn • (x.1 * gamma1 q x.2.1 * x.2.2)) := by
      ext x; simp [Pi.add_apply, smul_eq_mul, mul_comm]
    rw [hlin, iteratedFDeriv_add_apply
      ((hcd_sigU.contDiffAt (hU.mem_nhds hpU)).of_le (by exact_mod_cast hm) |>.const_smul _)
      ((hkg1r_cd.contDiffAt (hU.mem_nhds hpU)).of_le (by exact_mod_cast hm) |>.const_smul _)]
    refine (norm_add_le _ _).trans ?_
    change ‖iteratedFDeriv ℝ m (c' • fun x : ℝ × ℝ × ℝ => sigma q x.2.1) p‖ +
        ‖iteratedFDeriv ℝ m (sgn • fun x : ℝ × ℝ × ℝ => x.1 * gamma1 q x.2.1 * x.2.2) p‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply
        ((hcd_sigU.contDiffAt (hU.mem_nhds hpU)).of_le (by exact_mod_cast hm)),
      iteratedFDeriv_const_smul_apply
        ((hkg1r_cd.contDiffAt (hU.mem_nhds hpU)).of_le (by exact_mod_cast hm)),
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hsgn, one_mul]
    have h1 := hbd_sigp m hm
    have h2 := hkg1r m hm
    have hDv : M_g + (2 ^ 8 : ℝ) * ((2 ^ 8 : ℝ) * max 1 (2 * κ_max) * M_g) ≤ Dv := le_max_right _ _
    have hc_le : |c'| ≤ (1 + |c'|) * (1 + |r'|) := by nlinarith only [abs_nonneg c', abs_nonneg r']
    have hr_le : 1 + |r'| ≤ (1 + |c'|) * (1 + |r'|) := by
      nlinarith only [abs_nonneg c', abs_nonneg r']
    calc |c'| * ‖iteratedFDeriv ℝ m (fun x : ℝ × ℝ × ℝ => sigma q x.2.1) p‖ +
          ‖iteratedFDeriv ℝ m (fun x : ℝ × ℝ × ℝ => x.1 * gamma1 q x.2.1 * x.2.2) p‖
        ≤ |c'| * M_g + (2 ^ 8 : ℝ) * ((2 ^ 8 : ℝ) * max 1 (2 * κ_max) * M_g) * (1 + |r'|) := by
          gcongr
      _ ≤ (M_g + (2 ^ 8 : ℝ) * ((2 ^ 8 : ℝ) * max 1 (2 * κ_max) * M_g)) *
            ((1 + |c'|) * (1 + |r'|)) := by
          have hnn : 0 ≤ (2 ^ 8 : ℝ) * ((2 ^ 8 : ℝ) * max 1 (2 * κ_max) * M_g) := by positivity
          nlinarith only [hMg, hnn, hc_le, hr_le]
      _ ≤ Dv * ((1 + |c'|) * (1 + |r'|)) := by gcongr
  have hbd_vm : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m vMinus p‖ ≤ Dv * ((1 + |c'|) * (1 + |r'|)) := by
    have heq : vMinus = fun x => sigma q x.2.1 * c' + (-1 : ℝ) * (x.1 * gamma1 q x.2.1 * x.2.2) :=
      by
      ext x; dsimp only [vMinus]; ring
    rw [heq]; exact hbd_vpm (-1) (by norm_num)
  have hbd_vp : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m vPlus p‖ ≤ Dv * ((1 + |c'|) * (1 + |r'|)) := by
    have heq : vPlus = fun x => sigma q x.2.1 * c' + (1 : ℝ) * (x.1 * gamma1 q x.2.1 * x.2.2) := by
      ext x; dsimp only [vPlus]; ring
    rw [heq]; exact hbd_vpm 1 (by norm_num)
  have hktv_bd := cylKernelHSc_ktv_bound θ
  have hcr_nn : 0 ≤ |c'| * |r'| := mul_nonneg (abs_nonneg c') (abs_nonneg r')
  have hvm_abs : 1 + |vMinus p| ≤ (4 + 4 * κ_max) * ((1 + |c'|) * (1 + |r'|)) := by
    dsimp only [vMinus, p]
    have h1 : |sigma q t * c' - κ * gamma1 q t * r'| ≤ 3 * |c'| + 4 * κ_max * |r'| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul,
        abs_of_pos (a := sigma q t) (by linarith only [hsc.2.2.2.2.2.1]),
        abs_of_pos (a := κ) (by linarith only [hκmin, hκ.1]),
        abs_of_pos (a := gamma1 q t) (by linarith only [hsc.2.2.2.1])]
      have hκg : κ * gamma1 q t ≤ 4 * κ_max := by
        nlinarith only [hκmin, hκ.1, hκ.2, hsc.2.2.2.2.1]
      nlinarith only [hsc.2.2.2.2.2.2.1, hκg, abs_nonneg c', abs_nonneg r']
    nlinarith only [h1, hκmax, abs_nonneg c', abs_nonneg r', hcr_nn]
  have hvp_abs : 1 + |vPlus p| ≤ (4 + 4 * κ_max) * ((1 + |c'|) * (1 + |r'|)) := by
    dsimp only [vPlus, p]
    have h1 : |sigma q t * c' + κ * gamma1 q t * r'| ≤ 3 * |c'| + 4 * κ_max * |r'| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul,
        abs_of_pos (a := sigma q t) (by linarith only [hsc.2.2.2.2.2.1]),
        abs_of_pos (a := κ) (by linarith only [hκmin, hκ.1]),
        abs_of_pos (a := gamma1 q t) (by linarith only [hsc.2.2.2.1])]
      have hκg : κ * gamma1 q t ≤ 4 * κ_max := by
        nlinarith only [hκmin, hκ.1, hκ.2, hsc.2.2.2.2.1]
      nlinarith only [hsc.2.2.2.2.2.2.1, hκg, abs_nonneg c', abs_nonneg r']
    nlinarith only [h1, hκmax, abs_nonneg c', abs_nonneg r', hcr_nn]
  refine ⟨hcd_f3, hcd_f4, hcd_f5, ?_, ?_, ?_⟩
  · intro m hm
    rw [← iteratedFDerivWithin_of_isOpen _ hU hpU]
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
        have hsq := pow_le_pow_left₀ (by positivity) hvm_abs 2
        exact (mul_le_mul_of_nonneg_left hsq (by norm_num)).trans (le_of_eq (by ring)))
      (fun r hr1 hrm => by
        rw [iteratedFDerivWithin_of_isOpen _ hU hpU]
        exact (hbd_vm r (hrm.trans hm)).trans
          (by calc D_v = D_v ^ 1 := (pow_one _).symm
                _ ≤ D_v ^ r := pow_le_pow_right₀ hDv1 hr1))
    have hfac : (m.factorial : ℝ) ≤ (8 : ℕ).factorial := Nat.cast_le.2 (Nat.factorial_le hm)
    have hDpow : D_v ^ m ≤ D_v ^ 8 := pow_le_pow_right₀ hDv1 hm
    refine hle.trans ?_
    calc (m.factorial : ℝ) * (16 * (4 + 4 * κ_max) ^ 2 * ((1 + |c'|) * (1 + |r'|)) ^ 2) * D_v ^ m
        ≤ (8 : ℕ).factorial * (16 * (4 + 4 * κ_max) ^ 2 * ((1 + |c'|) * (1 + |r'|)) ^ 2) *
            D_v ^ 8 := by gcongr
      _ = M3 * ((1 + |c'|) ^ 10 * (1 + |r'|) ^ 10) := by dsimp only [M3, D_v]; rw [hfac8_eq]; ring
  · intro m hm
    rw [← iteratedFDerivWithin_of_isOpen _ hU hpU]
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
        have hsq := pow_le_pow_left₀ (by positivity) hvp_abs 2
        exact (mul_le_mul_of_nonneg_left hsq (by norm_num)).trans (le_of_eq (by ring)))
      (fun r hr1 hrm => by
        rw [iteratedFDerivWithin_of_isOpen _ hU hpU]
        exact (hbd_vp r (hrm.trans hm)).trans
          (by calc D_v = D_v ^ 1 := (pow_one _).symm
                _ ≤ D_v ^ r := pow_le_pow_right₀ hDv1 hr1))
    have hfac : (m.factorial : ℝ) ≤ (8 : ℕ).factorial := Nat.cast_le.2 (Nat.factorial_le hm)
    have hDpow : D_v ^ m ≤ D_v ^ 8 := pow_le_pow_right₀ hDv1 hm
    refine hle.trans ?_
    calc (m.factorial : ℝ) * (16 * (4 + 4 * κ_max) ^ 2 * ((1 + |c'|) * (1 + |r'|)) ^ 2) * D_v ^ m
        ≤ (8 : ℕ).factorial * (16 * (4 + 4 * κ_max) ^ 2 * ((1 + |c'|) * (1 + |r'|)) ^ 2) *
            D_v ^ 8 := by gcongr
      _ = M3 * ((1 + |c'|) ^ 10 * (1 + |r'|) ^ 10) := by dsimp only [M3, D_v]; rw [hfac8_eq]; ring
  · intro m hm
    rw [← iteratedFDerivWithin_of_isOpen _ hU hpU]
    set D_v := Dv * ((1 + |c'|) * (1 + |r'|))
    have hDv1 : 1 ≤ D_v := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hcr1
    have hle := norm_iteratedFDerivWithin_comp_le
      (g := fun v => psiCut ε v ^ 2) (f := vMinus) (n := m)
      (s := U) (t := univ) (hcd_ψ2.contDiffOn.of_le (by simp)) hcd_vm (by exact_mod_cast hm)
      uniqueDiffOn_univ hU.uniqueDiffOn (mapsTo_univ _ _) hpU (C := Mψ) (D := D_v)
      (fun r hr => by rw [iteratedFDerivWithin_univ]; exact hbd_ψ r (hr.trans hm) (vMinus p))
      (fun r hr1 hrm => by
        rw [iteratedFDerivWithin_of_isOpen _ hU hpU]
        exact (hbd_vm r (hrm.trans hm)).trans
          (by calc D_v = D_v ^ 1 := (pow_one _).symm
                _ ≤ D_v ^ r := pow_le_pow_right₀ hDv1 hr1))
    have hfac : (m.factorial : ℝ) ≤ (8 : ℕ).factorial := Nat.cast_le.2 (Nat.factorial_le hm)
    have hDpow : D_v ^ m ≤ D_v ^ 8 := pow_le_pow_right₀ hDv1 hm
    refine hle.trans ?_
    calc (m.factorial : ℝ) * Mψ * D_v ^ m ≤ (8 : ℕ).factorial * Mψ * D_v ^ 8 := by gcongr
      _ = M5 * ((1 + |c'|) ^ 8 * (1 + |r'|) ^ 8) := by dsimp only [M5, D_v]; rw [hfac8_eq]; ring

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
  obtain ⟨Mψ, hMψ, hbd_ψ⟩ := cylKernelHSc_psi_bound hε
  set a₀ : ℝ := F / (32 * κ_max)
  set b₀ : ℝ := F * κ_min / 18
  set a' : ℝ := a₀ / 2
  set b' : ℝ := b₀ / 2
  have hκmax : 0 < κ_max := hκmin.trans_le hκle
  have ha₀ : 0 < a₀ := by positivity
  have hb₀ : 0 < b₀ := by positivity
  have ha' : 0 < a' := by positivity
  have hb' : 0 < b' := by positivity
  obtain ⟨Kinv, hKinv_eq, hKinv_pos⟩ :
      ∃ Kinv : ℝ, Kinv = (8 : ℕ).factorial * max 1 (2 / κ_min) ^ 9 ∧ 0 < Kinv :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨Pa, hPa, hPa_bd⟩ :
      ∃ Pa : ℝ, 0 < Pa ∧ ∀ x : ℝ, (1 + |x|) ^ 44 * rexp (-a' * x ^ 2) ≤ Pa :=
    ⟨(2 + a'⁻¹) ^ 44 * ((44 : ℕ).factorial : ℝ) * rexp 1, by positivity,
      one_add_abs_pow_mul_exp_neg_sq_le 44 ha'⟩
  obtain ⟨Pb, hPb, hPb_bd⟩ :
      ∃ Pb : ℝ, 0 < Pb ∧ ∀ x : ℝ, (1 + |x|) ^ 44 * rexp (-b' * x ^ 2) ≤ Pb :=
    ⟨(2 + b'⁻¹) ^ 44 * ((44 : ℕ).factorial : ℝ) * rexp 1, by positivity,
      one_add_abs_pow_mul_exp_neg_sq_le 44 hb'⟩
  obtain ⟨fac8, hfac8_eq, hfac8_pos⟩ : ∃ fac8 : ℝ, fac8 = ((8 : ℕ).factorial : ℝ) ∧ 0 < fac8 :=
    ⟨_, rfl, by positivity⟩
  set M1 : ℝ := (2 ^ 8 : ℝ) * M_g * Cχ
  set Du1 : ℝ := (2 ^ 8 : ℝ) * ((2 ^ 8 : ℝ) * M_g * M_g) * Kinv
  set Du2 : ℝ := (2 ^ 8 : ℝ) * ((2 ^ 8 : ℝ) * max 1 (2 * κ_max) * ((2 ^ 8 : ℝ) * M_g * M_g)) * 3
  set Du : ℝ := max 1 (2 * F * (Du1 + Du2))
  set M2 : ℝ := fac8 * Du ^ 8
  set Dv : ℝ := max 1 (M_g + (2 ^ 8 : ℝ) * ((2 ^ 8 : ℝ) * max 1 (2 * κ_max) * M_g))
  set M3 : ℝ := fac8 * (16 * (4 + 4 * κ_max) ^ 2) * Dv ^ 8
  set M5 : ℝ := fac8 * Mψ * Dv ^ 8
  set c28 : ℝ := 2 ^ 8
  set M_poly : ℝ := c28 * c28 * c28 * c28 * M1 * M2 * M3 * M3 * M5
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
  have hLκ : ‖Lκ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa [Lκ] using norm_fst_le v
  have hLt : ‖Lt‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa [Lt] using (norm_fst_le v.2).trans (norm_snd_le v)
  have hLr : ‖Lr‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa [Lr] using (norm_snd_le v.2).trans (norm_snd_le v)
  let f1 : ℝ × ℝ × ℝ → ℝ := fun p =>
    gamma0 q p.2.1 * (chiMoment F (chiScaleRadius F) (chiScale F) p.1 / p.1)
  let f2 : ℝ × ℝ × ℝ → ℝ := fun p =>
    rexp (-F * ((sigma q p.2.1 ^ 2 * (2 * p.1)⁻¹) * c' ^ 2 +
      ((p.1 * gamma1 q p.2.1 ^ 2) * (1 / 2)) * p.2.2 ^ 2))
  let vMinus : ℝ × ℝ × ℝ → ℝ := fun p => sigma q p.2.1 * c' - p.1 * gamma1 q p.2.1 * p.2.2
  let vPlus : ℝ × ℝ × ℝ → ℝ := fun p => sigma q p.2.1 * c' + p.1 * gamma1 q p.2.1 * p.2.2
  let f3 : ℝ × ℝ × ℝ → ℝ := fun p => kernelTensorVec (vMinus p) (Real.cos θ) (Real.sin θ) i
  let f4 : ℝ × ℝ × ℝ → ℝ := fun p => kernelTensorVec (vPlus p) (Real.cos θ) (Real.sin θ) j
  let f5 : ℝ × ℝ × ℝ → ℝ := fun p => psiCut ε (vMinus p) ^ 2
  have hH_eq : cylKernelHSc F ε q i j c' θ = fun p => f1 p * f2 p * f3 p * f4 p * f5 p := by
    ext p; unfold cylKernelHSc cylKernelH
    dsimp only [f1, f2, f3, f4, f5, vMinus, vPlus]
    rw [div_eq_mul_inv]; ring
  have hcd_g0U : ContDiffOn ℝ 8 (fun p : ℝ × ℝ × ℝ => gamma0 q p.2.1) U :=
    hcd_g0.comp Lt.contDiff.contDiffOn fun p hp => hp.2.1
  have hcd_χU : ContDiffOn ℝ 8
      (fun p : ℝ × ℝ × ℝ => chiMoment F (chiScaleRadius F) (chiScale F) p.1 / p.1) U :=
    hcd_χ.comp Lκ.contDiff.contDiffOn fun p hp => (by linarith [hp.1.1] : 0 < p.1)
  have hcd_f1 : ContDiffOn ℝ 8 f1 U := hcd_g0U.mul hcd_χU
  have hpt : ∀ κ ∈ Icc (κ_min / 2) (2 * κ_max), ∀ t, |t| ≤ 1 / 4 → ∀ r' : ℝ,
      ContDiffOn ℝ 8 f2 U ∧ ContDiffOn ℝ 8 f3 U ∧ ContDiffOn ℝ 8 f4 U ∧ ContDiffOn ℝ 8 f5 U ∧
      ∀ n ≤ 8, ‖iteratedFDeriv ℝ n (cylKernelHSc F ε q i j c' θ) (κ, t, r')‖ ≤
        M * rexp (-a' * c' ^ 2 - b' * r' ^ 2) := by
    intro κ hκ t ht r'
    set p : ℝ × ℝ × ℝ := (κ, t, r')
    have hpU : p ∈ U :=
      ⟨⟨by linarith [hκ.1], by linarith [hκ.2]⟩,
        ⟨⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩, trivial⟩⟩
    have hbd_g1p : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m (fun x : ℝ × ℝ × ℝ => gamma1 q x.2.1) p‖ ≤ M_g :=
      (cylKernelHSc_proj_bound hU isOpen_Ioo hLt hpU hpU.2.1 (fun x hx => hx.2.1) hcd_g1 hMg.le
        (fun m hm => (hbd_g m hm t ht).1)).2
    have hbd_sigp : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m (fun x : ℝ × ℝ × ℝ => sigma q x.2.1) p‖ ≤ M_g :=
      (cylKernelHSc_proj_bound hU isOpen_Ioo hLt hpU hpU.2.1 (fun x hx => hx.2.1) hcd_sig hMg.le
        (fun m hm => (hbd_g m hm t ht).2.1)).2
    have hbd_g0p : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m (fun x : ℝ × ℝ × ℝ => gamma0 q x.2.1) p‖ ≤ M_g :=
      (cylKernelHSc_proj_bound hU isOpen_Ioo hLt hpU hpU.2.1 (fun x hx => hx.2.1) hcd_g0 hMg.le
        (fun m hm => (hbd_g m hm t ht).2.2)).2
    have hbd_χp : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m
        (fun x : ℝ × ℝ × ℝ => chiMoment F (chiScaleRadius F) (chiScale F) x.1 / x.1) p‖ ≤ Cχ :=
      (cylKernelHSc_proj_bound hU isOpen_Ioi hLκ hpU
        (Set.mem_Ioi.2 (by simp only [Lκ, ContinuousLinearMap.coe_fst']; linarith [hκ.1]))
        (fun x hx => Set.mem_Ioi.2 (by
          simp only [Lκ, ContinuousLinearMap.coe_fst']; linarith [hx.1.1]))
        hcd_χ hCχ.le (fun m hm => hbd_χ m hm κ ⟨by linarith [hκ.1], by linarith [hκ.2]⟩)).2
    have hbd_f1 : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m f1 p‖ ≤ M1 :=
      cylKernelHSc_prod_bound hU hpU hMg.le hCχ.le hcd_g0U hcd_χU hbd_g0p hbd_χp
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
            clm_iteratedFDeriv_ge_two Lκ m p, norm_zero]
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
            clm_iteratedFDeriv_ge_two Lr m p, norm_zero]
          positivity
    have hbd_p3_sq : ∀ m ≤ 8,
        ‖iteratedFDeriv ℝ m (fun x : ℝ × ℝ × ℝ => x.2.2 * x.2.2) p‖ ≤ 3 * (1 + |r'|) ^ 2 :=
      cylKernelHSc_p3_sq_bound κ t r'
    have hbd_invκ : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m (fun x : ℝ × ℝ × ℝ => (2 * x.1)⁻¹) p‖ ≤ Kinv := by
      rw [hKinv_eq]; exact cylKernelHSc_inv2_bound hκmin hκle hκ ht
    obtain ⟨hcd_f2, hbd_f2⟩ := cylKernelHSc_f2_bound hF0 hκmin hκle hMg hKinv_pos hfac8_eq
      hq0 hq1 hκ ht hcd_g1 hcd_sig hbd_g1p hbd_sigp hbd_p1 hbd_p3_sq hbd_invκ
    obtain ⟨hcd_f3, hcd_f4, hcd_f5, hbd_f3, hbd_f4, hbd_f5⟩ :=
      cylKernelHSc_v_factors_bound hκmin hκle hε hMg hMψ hfac8_eq hq0 hq1 hκ ht i j
        hcd_g1 hcd_sig hbd_g1p hbd_sigp hbd_p1 hbd_p3 hbd_ψ
    refine ⟨hcd_f2, hcd_f3, hcd_f4, hcd_f5, fun n hn => ?_⟩
    have h12 := cylKernelHSc_prod_bound hU hpU (by positivity) (by
      positivity) hcd_f1 hcd_f2 hbd_f1 hbd_f2
    have h123 := cylKernelHSc_prod_bound hU hpU (by positivity) (by positivity)
      (hcd_f1.mul hcd_f2) hcd_f3 h12 hbd_f3
    have h1234 := cylKernelHSc_prod_bound hU hpU (by positivity) (by positivity)
      ((hcd_f1.mul hcd_f2).mul hcd_f3) hcd_f4 h123 hbd_f4
    have h12345 := cylKernelHSc_prod_bound hU hpU (by positivity) (by positivity)
      (((hcd_f1.mul hcd_f2).mul hcd_f3).mul hcd_f4) hcd_f5 h1234 hbd_f5
    rw [hH_eq]
    refine (h12345 n hn).trans ?_
    have hexp_split : rexp (-(a₀ * c' ^ 2 + b₀ * r' ^ 2)) =
        rexp (-a' * c' ^ 2) * rexp (-b' * r' ^ 2) * rexp (-a' * c' ^ 2 - b' * r' ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [a', b']; ring
    have habs_c : (1 + |c'|) ^ 44 * rexp (-a' * c' ^ 2) ≤ Pa := hPa_bd c'
    have habs_r : (1 + |r'|) ^ 44 * rexp (-b' * r' ^ 2) ≤ Pb := hPb_bd r'
    calc c28 * (c28 * (c28 * (c28 * M1 *
            (M2 * ((1 + |c'|) ^ 16 * (1 + |r'|) ^ 16) * rexp (-(a₀ * c' ^ 2 + b₀ * r' ^ 2)))) *
            (M3 * ((1 + |c'|) ^ 10 * (1 + |r'|) ^ 10))) *
            (M3 * ((1 + |c'|) ^ 10 * (1 + |r'|) ^ 10))) *
            (M5 * ((1 + |c'|) ^ 8 * (1 + |r'|) ^ 8))
        = M_poly * ((1 + |c'|) ^ 44 * rexp (-a' * c' ^ 2)) *
            ((1 + |r'|) ^ 44 * rexp (-b' * r' ^ 2)) * rexp (-a' * c' ^ 2 - b' * r' ^ 2) := by
          rw [hexp_split]; dsimp only [M_poly]
          generalize (1 + |c'|) = xc; generalize (1 + |r'|) = xr; ring
      _ ≤ M_poly * Pa * Pb * rexp (-a' * c' ^ 2 - b' * r' ^ 2) := by gcongr
      _ = M * rexp (-a' * c' ^ 2 - b' * r' ^ 2) := rfl
  obtain ⟨hcd_f2, hcd_f3, hcd_f4, hcd_f5, _⟩ :=
    hpt κ_min ⟨by linarith, by linarith⟩ 0 (by norm_num) 0
  have hcd_all : ContDiffOn ℝ 8 (cylKernelHSc F ε q i j c' θ) U := by
    rw [hH_eq]; exact (((hcd_f1.mul hcd_f2).mul hcd_f3).mul hcd_f4).mul hcd_f5
  exact ⟨hcd_all, fun n hn κ hκ t ht r' => (hpt κ hκ t ht r').2.2.2.2 n hn⟩

/-- Linear map `(a₁, a₂, b, t) ∈ E4 ↦ (bendForm a₁ a₂ b (cos θ) (sin θ), t) ∈ ℝ × ℝ`. -/
def bendScaleCLM (θ : ℝ) : E4 →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (bendForm (p 0) (p 1) (p 2) (Real.cos θ) (Real.sin θ), p 3)
      map_add' := fun x y => by
        ext
        · simp only [bendForm, PiLp.add_apply, Prod.fst_add]; ring
        · simp only [PiLp.add_apply, Prod.snd_add]
      map_smul' := fun c x => by
        ext
        · simp only [bendForm, PiLp.smul_apply, Prod.smul_fst, smul_eq_mul, RingHom.id_apply]; ring
        · simp only [PiLp.smul_apply, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] }

@[simp]
private lemma bendScaleCLM_apply (θ : ℝ) (p : E4) :
    bendScaleCLM θ p = (bendForm (p 0) (p 1) (p 2) (Real.cos θ) (Real.sin θ), p 3) := rfl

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
    rw [abs_mul, abs_pow, abs_mul, abs_mul, abs_mul, abs_two] at h12
    rw [abs_mul, abs_pow]
    have ha : |p 0| * |Real.cos θ| ^ 2 ≤ ‖p‖ := by
      have : |Real.cos θ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (Real.cos θ)]
      nlinarith [hp 0, abs_nonneg (p 0)]
    have hb : 2 * |p 2| * |Real.cos θ| * |Real.sin θ| ≤ 2 * ‖p‖ := by
      have : |Real.cos θ| * |Real.sin θ| ≤ 1 := by
        nlinarith [abs_nonneg (Real.cos θ), abs_nonneg (Real.sin θ)]
      nlinarith [hp 2, abs_nonneg (p 2)]
    have hc : |p 1| * |Real.sin θ| ^ 2 ≤ ‖p‖ := by
      have : |Real.sin θ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (Real.sin θ)]
      nlinarith [hp 1, abs_nonneg (p 1)]
    linarith [norm_nonneg p]
  have h2 : ‖p 3‖ ≤ 5 * ‖p‖ := by
    rw [Real.norm_eq_abs]; linarith [hp 3, norm_nonneg p]
  exact max_le h1 h2

/-- Parametric `r'`-integral `J(c', θ; κ, t)` appearing in `scaleCutMatSym_eq_cyl_integral`. -/
private def scaleCutJ (F ε q : ℝ) (i j : Fin 6) (ν : E3) (c' θ : ℝ) (y : ℝ × ℝ) : ℂ :=
  ∫ r' : ℝ, ((cylKernelHSc F ε q i j c' θ (y.1, y.2, r') : ℝ) : ℂ) *
    Complex.exp ((2 * π * r' * (c' * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) * Complex.I)

private lemma scaleCut_r_ibp_bound {F κ_min κ_max ε M a b q : ℝ}
    (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hb : 0 < b)
    (i j : Fin 6) (ν : E3) (c' θ : ℝ)
    (hcd_H : ContDiffOn ℝ 8 (cylKernelHSc F ε q i j c' θ)
      (Ioo (κ_min / 3) (3 * κ_max) ×ˢ (Ioo (-1 / 3 : ℝ) (1 / 3) ×ˢ univ)))
    (hbd_H : ∀ n ≤ 8, ∀ κ ∈ Icc (κ_min / 2) (2 * κ_max), ∀ t, |t| ≤ 1 / 4 → ∀ r' : ℝ,
      ‖iteratedFDeriv ℝ n (cylKernelHSc F ε q i j c' θ) (κ, t, r')‖ ≤
        M * rexp (-a * c' ^ 2 - b * r' ^ 2))
    {k : ℕ} (hk : k ≤ 6) {y : ℝ × ℝ}
    (hy : y ∈ Ioo (κ_min / 2) (2 * κ_max) ×ˢ Ioo (-1 / 4 : ℝ) (1 / 4)) :
    let σ_ν : ℝ := c' * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ
    let H_slice : ℝ → (ℝ × ℝ) → ℝ := fun r' w => cylKernelHSc F ε q i j c' θ (w.1, w.2, r')
    let G_int : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℂ := fun r' =>
      Complex.exp ((2 * π * r' * σ_ν : ℝ) * Complex.I) •
        Complex.ofRealCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ k (H_slice r') y)
    ‖∫ r' : ℝ, G_int r'‖ ≤
      (2 * M * √(π / b)) * rexp (-a * c' ^ 2) / (1 + (2 * π * σ_ν) ^ 2) := by
  set σ_ν : ℝ := c' * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ
  let incL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ))
  have hincL_norm : ‖incL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simp [incL, Prod.norm_def]
  let H_slice : ℝ → (ℝ × ℝ) → ℝ := fun r' w => cylKernelHSc F ε q i j c' θ (w.1, w.2, r')
  have hUopen : IsOpen (Ioo (κ_min / 3) (3 * κ_max) ×ˢ (Ioo (-1 / 3 : ℝ) (1 / 3) ×ˢ
    (univ : Set ℝ))) :=
    isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ)
  have hV_sub_U : ∀ r' : ℝ,
      (y.1, y.2, r') ∈ Ioo (κ_min / 3) (3 * κ_max) ×ˢ (Ioo (-1 / 3 : ℝ) (1 / 3) ×ˢ univ) :=
    fun _ => ⟨⟨by linarith [hy.1.1, hκmin], by linarith [hy.1.2, hκmin, hκle]⟩,
      ⟨⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩, trivial⟩⟩
  have hslice_iter : ∀ r' : ℝ,
      iteratedFDeriv ℝ k (H_slice r') y =
        (iteratedFDeriv ℝ k (cylKernelHSc F ε q i j c' θ) (y.1, y.2, r')).compContinuousLinearMap
          (fun _ => incL) := by
    intro r'
    have hcomp : H_slice r' = (fun z => cylKernelHSc F ε q i j c' θ (z + (0, 0, r'))) ∘ incL := by
      ext w; simp [H_slice, incL]
    let Sshift : Set (ℝ × ℝ × ℝ) := (fun z : ℝ × ℝ × ℝ => z + (0, 0, r')) ⁻¹'
      (Ioo (κ_min / 3) (3 * κ_max) ×ˢ (Ioo (-1 / 3 : ℝ) (1 / 3) ×ˢ univ))
    have hSshift : IsOpen Sshift :=
      hUopen.preimage (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => z + (0, 0, r'))
    have hcd_shift : ContDiffOn ℝ 8 (fun z => cylKernelHSc F ε q i j c' θ (z + (0, 0,
      r'))) Sshift :=
      hcd_H.comp (contDiff_id.add contDiff_const).contDiffOn (fun z hz => hz)
    have hy_shift : incL y ∈ Sshift := by
      change (y.1 + 0, y.2 + 0, 0 + r') ∈
        Ioo (κ_min / 3) (3 * κ_max) ×ˢ (Ioo (-1 / 3 : ℝ) (1 / 3) ×ˢ univ)
      simpa using hV_sub_U r'
    rw [hcomp, iteratedFDeriv_comp_right_open incL hcd_shift hSshift hy_shift
      (by exact_mod_cast (by omega : k ≤ 8))]
    congr 1
    simpa [incL] using iteratedFDeriv_comp_add_right (𝕜 := ℝ) (n := k)
      (f := cylKernelHSc F ε q i j c' θ) (0, 0, r') (incL y)
  let G_int : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℂ := fun r' =>
    Complex.exp ((2 * π * r' * σ_ν : ℝ) * Complex.I) •
      Complex.ofRealCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ k (H_slice r') y)
  have hyt : |y.2| ≤ 1 / 4 := abs_le.2 ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩
  have hM0 : 0 ≤ M := by
    have h0 := hbd_H 0 (by omega) y.1 ⟨hy.1.1.le, hy.1.2.le⟩ y.2 hyt 0
    have h1 : 0 ≤ M * rexp (-a * c' ^ 2 - b * 0 ^ 2) := (norm_nonneg _).trans h0
    exact nonneg_of_mul_nonneg_left h1 (Real.exp_pos _)
  have hG_int : Integrable G_int := by
    have hco := hcd_H.continuousOn_iteratedFDerivWithin (m := k)
      (by exact_mod_cast (by omega : k ≤ 8)) hUopen.uniqueDiffOn
    have hc1 : Continuous (fun r' : ℝ =>
        iteratedFDeriv ℝ k (cylKernelHSc F ε q i j c' θ) (y.1, y.2, r')) :=
      continuousOn_univ.1
        ((hco.comp (by fun_prop : Continuous fun r' : ℝ => (y.1, y.2, r')).continuousOn
          (fun r' _ => hV_sub_U r')).congr fun r' _ =>
            (iteratedFDerivWithin_of_isOpen _ hUopen (hV_sub_U r')).symm)
    let L : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ × ℝ) ℝ →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℂ :=
      mkCLM
        (fun T => Complex.ofRealCLM.compContinuousMultilinearMap (T.compContinuousLinearMap (fun _
          => incL)))
        (fun _ _ => by ext w; simp) (fun _ _ => by ext w; simp)
        ⟨1, fun T => by
          rw [one_mul]
          refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
          rw [show ‖Complex.ofRealCLM‖ = 1 by simp, one_mul]
          refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
          have hpr : ∏ _ : Fin k, ‖incL‖ ≤ 1 := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            exact pow_le_one₀ (norm_nonneg _) hincL_norm
          exact mul_le_of_le_one_right (norm_nonneg _) hpr⟩
    have hcG : Continuous G_int := by
      have heq : G_int = fun r' =>
          Complex.exp ((2 * π * r' * σ_ν : ℝ) * Complex.I) •
            L (iteratedFDeriv ℝ k (cylKernelHSc F ε q i j c' θ) (y.1, y.2, r')) := by
        ext r' v; simp [G_int, L, hslice_iter r']
      rw [heq]
      exact (by fun_prop : Continuous fun r' : ℝ =>
        Complex.exp ((2 * π * r' * σ_ν : ℝ) * Complex.I)).smul (L.continuous.comp hc1)
    refine ((integrable_exp_neg_mul_sq hb).const_mul (M * rexp (-a * c' ^ 2))).mono'
      hcG.aestronglyMeasurable (Filter.Eventually.of_forall fun r' => ?_)
    dsimp only [G_int]
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, hslice_iter r']
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    rw [show ‖Complex.ofRealCLM‖ = 1 by simp, one_mul]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hpr : ∏ _ : Fin k, ‖incL‖ ≤ 1 := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hincL_norm
    refine (mul_le_of_le_one_right (norm_nonneg _) hpr).trans ?_
    have hb1 := hbd_H k (by omega) y.1 ⟨hy.1.1.le, hy.1.2.le⟩ y.2 hyt r'
    rw [show -a * c' ^ 2 - b * r' ^ 2 = (-a * c' ^ 2) + (-b * r' ^ 2) by ring, Real.exp_add] at hb1
    linarith
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  let eval_v : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℂ →L[ℝ] ℂ :=
    mkCLM (fun T => T v) (fun _ _ => rfl) (fun _ _ => rfl)
      ⟨∏ m, ‖v m‖, fun T => by simpa [mul_comm] using T.le_opNorm v⟩
  have heval : (∫ r' : ℝ, G_int r') v =
      ∫ r' : ℝ, ((iteratedFDeriv ℝ k (H_slice r') y v : ℝ) : ℂ) *
        Complex.exp ((2 * π * r' * σ_ν : ℝ) * Complex.I) := by
    change eval_v (∫ r' : ℝ, G_int r') = _
    rw [← eval_v.integral_comp_comm hG_int]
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
    rw [hslice_iter r']; rfl
  have hderiv01 : ∀ r' : ℝ, HasDerivAt g0 (g1 r') r' := fun r' => by
    have hcdAt : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
        (cylKernelHSc F ε q i j c' θ) (y.1, y.2, r') :=
      (hcd_H.contDiffAt (hUopen.mem_nhds (hV_sub_U r'))).of_le
        (by exact_mod_cast (by omega : k + 1 ≤ 8))
    have hd_it : HasFDerivAt (iteratedFDeriv ℝ k (cylKernelHSc F ε q i j c' θ))
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ × ℝ × ℝ) ℝ
          (iteratedFDeriv ℝ (k + 1) (cylKernelHSc F ε q i j c' θ) (y.1, y.2, r')))
        (y.1, y.2, r') := by
      rw [iteratedFDeriv_succ_eq_comp_left (n := k), Function.comp_apply,
        LinearIsometryEquiv.apply_symm_apply]
      exact (hcdAt.differentiableAt_iteratedFDeriv
        (by exact_mod_cast (Nat.lt_succ_self k))).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => (y.1, y.2, t)) er r' :=
      (hasDerivAt_const r' y.1).prodMk ((hasDerivAt_const r' y.2).prodMk (hasDerivAt_id r'))
    let hev_v : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ :=
      mkCLM (fun T => T gv) (fun _ _ => rfl) (fun _ _ => rfl)
        ⟨∏ m, ‖gv m‖, fun T => by simpa [mul_comm] using T.le_opNorm gv⟩
    exact (hev_v.hasFDerivAt.comp_hasDerivAt r' (hd_it.comp_hasDerivAt r' hline)).congr_deriv
      (by simp only [hev_v, mkCLM_apply, continuousMultilinearCurryLeftEquiv_apply, g1])
  have hderiv12 : ∀ r' : ℝ, HasDerivAt g1 (g2 r') r' := fun r' => by
    have hcdAt : ContDiffAt ℝ ((k + 2 : ℕ) : WithTop ℕ∞)
        (cylKernelHSc F ε q i j c' θ) (y.1, y.2, r') :=
      (hcd_H.contDiffAt (hUopen.mem_nhds (hV_sub_U r'))).of_le
        (by exact_mod_cast (by omega : k + 2 ≤ 8))
    have hd_it : HasFDerivAt (iteratedFDeriv ℝ (k + 1) (cylKernelHSc F ε q i j c' θ))
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 2) => ℝ × ℝ × ℝ) ℝ
          (iteratedFDeriv ℝ (k + 2) (cylKernelHSc F ε q i j c' θ) (y.1, y.2, r')))
        (y.1, y.2, r') := by
      rw [iteratedFDeriv_succ_eq_comp_left (n := k + 1), Function.comp_apply,
        LinearIsometryEquiv.apply_symm_apply]
      exact (hcdAt.differentiableAt_iteratedFDeriv
        (by exact_mod_cast (Nat.lt_succ_self (k + 1)))).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => (y.1, y.2, t)) er r' :=
      (hasDerivAt_const r' y.1).prodMk ((hasDerivAt_const r' y.2).prodMk (hasDerivAt_id r'))
    let hev_v : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ :=
      mkCLM (fun T => T (Fin.cons er gv)) (fun _ _ => rfl) (fun _ _ => rfl)
        ⟨∏ m, ‖(Fin.cons er gv : Fin (k + 1) → ℝ × ℝ × ℝ) m‖,
          fun T => by rw [mul_comm]; exact T.le_opNorm (Fin.cons er gv)⟩
    exact (hev_v.hasFDerivAt.comp_hasDerivAt r' (hd_it.comp_hasDerivAt r' hline)).congr_deriv rfl
  have hgv_prod : ∏ m, ‖gv m‖ ≤ ∏ m, ‖v m‖ := by
    have hterm : ∀ m : Fin k, ‖gv m‖ ≤ ‖v m‖ := fun m =>
      (incL.le_opNorm (v m)).trans (mul_le_of_le_one_left (norm_nonneg _) hincL_norm)
    have hS : ∀ S : Finset (Fin k), ∏ m ∈ S, ‖gv m‖ ≤ ∏ m ∈ S, ‖v m‖ := by
      intro S; classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hterm a) ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
    exact hS Finset.univ
  have hg0_bd : ∀ r', |g0 r'| ≤ (M * rexp (-a * c' ^ 2) * ∏ m, ‖v m‖) * rexp (-b * r' ^ 2) :=
    fun r' => by
    rw [← Real.norm_eq_abs]
    refine ((iteratedFDeriv ℝ k (cylKernelHSc F ε q i j c' θ) (y.1, y.2, r')).le_opNorm gv).trans ?_
    have hb1 := hbd_H k (by omega) y.1 ⟨hy.1.1.le, hy.1.2.le⟩ y.2 hyt r'
    rw [show -a * c' ^ 2 - b * r' ^ 2 = (-a * c' ^ 2) + (-b * r' ^ 2) by ring, Real.exp_add] at hb1
    calc ‖iteratedFDeriv ℝ k (cylKernelHSc F ε q i j c' θ) (y.1, y.2, r')‖ * ∏ m, ‖gv m‖
        ≤ (M * (rexp (-a * c' ^ 2) * rexp (-b * r' ^ 2))) * ∏ m, ‖v m‖ := by gcongr
      _ = _ := by ring
  have hg1_bd : ∀ r', |g1 r'| ≤ (M * rexp (-a * c' ^ 2) * ∏ m, ‖v m‖) * rexp (-b * r' ^ 2) :=
    fun r' => by
    rw [← Real.norm_eq_abs]
    refine ((iteratedFDeriv ℝ (k + 1) (cylKernelHSc F ε q i j c' θ) (y.1, y.2, r')).le_opNorm
      (Fin.cons er gv)).trans ?_
    rw [Fin.prod_univ_succ, Fin.cons_zero, her, one_mul]
    have hb1 := hbd_H (k + 1) (by omega) y.1 ⟨hy.1.1.le, hy.1.2.le⟩ y.2 hyt r'
    rw [show -a * c' ^ 2 - b * r' ^ 2 = (-a * c' ^ 2) + (-b * r' ^ 2) by ring, Real.exp_add] at hb1
    calc ‖iteratedFDeriv ℝ (k + 1) (cylKernelHSc F ε q i j c' θ) (y.1, y.2, r')‖ * ∏ m, ‖gv m‖
        ≤ (M * (rexp (-a * c' ^ 2) * rexp (-b * r' ^ 2))) * ∏ m, ‖v m‖ := by gcongr
      _ = _ := by ring
  have hg2_bd : ∀ r', |g2 r'| ≤ (M * rexp (-a * c' ^ 2) * ∏ m, ‖v m‖) * rexp (-b * r' ^ 2) :=
    fun r' => by
    rw [← Real.norm_eq_abs]
    refine ((iteratedFDeriv ℝ (k + 2) (cylKernelHSc F ε q i j c' θ) (y.1, y.2, r')).le_opNorm
      (Fin.cons er (Fin.cons er gv))).trans ?_
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, her, one_mul]
    have hb1 := hbd_H (k + 2) (by omega) y.1 ⟨hy.1.1.le, hy.1.2.le⟩ y.2 hyt r'
    rw [show -a * c' ^ 2 - b * r' ^ 2 = (-a * c' ^ 2) + (-b * r' ^ 2) by ring, Real.exp_add] at hb1
    calc ‖iteratedFDeriv ℝ (k + 2) (cylKernelHSc F ε q i j c' θ) (y.1, y.2, r')‖ * ∏ m, ‖gv m‖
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
      have hco := hcd_H.continuousOn_iteratedFDerivWithin (m := k + 2)
        (by exact_mod_cast (by omega : k + 2 ≤ 8)) hUopen.uniqueDiffOn
      have hcT : Continuous (fun r' : ℝ =>
          iteratedFDeriv ℝ (k + 2) (cylKernelHSc F ε q i j c' θ) (y.1, y.2, r')) :=
        continuousOn_univ.1
          ((hco.comp (by fun_prop : Continuous fun r' : ℝ => (y.1, y.2, r')).continuousOn
            (fun r' _ => hV_sub_U r')).congr fun r' _ =>
              (iteratedFDerivWithin_of_isOpen _ hUopen (hV_sub_U r')).symm)
      let gv2 : Fin (k + 2) → ℝ × ℝ × ℝ := Fin.cons er (Fin.cons er gv)
      exact (mkCLM (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 2) => ℝ × ℝ × ℝ) ℝ =>
        T gv2) (fun _ _ => rfl) (fun _ _ => rfl)
        ⟨∏ m, ‖gv2 m‖, fun T => by simpa [mul_comm] using T.le_opNorm gv2⟩).continuous.comp hcT
    exact ((integrable_exp_neg_mul_sq hb).const_mul _).mono' hc2.aestronglyMeasurable
      (Filter.Eventually.of_forall fun r' => by rw [Real.norm_eq_abs]; exact hg2_bd r')
  simp_rw [hg0_eq]
  have hibp := fourier_1d_ibp2_pos hderiv01 hderiv12 hi0 hi1 hi2 σ_ν
  have hgi : ∀ {f : ℝ → ℝ}, Integrable f →
      (∀ r', |f r'| ≤ (M * rexp (-a * c' ^ 2) * ∏ m, ‖v m‖) * rexp (-b * r' ^ 2)) →
      ∫ r', |f r'| ≤ M * √(π / b) * rexp (-a * c' ^ 2) * ∏ m, ‖v m‖ := fun {f} hf hfb => by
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

/-- `C^6` regularity and 2-step `r'`-IBP decay for `scaleCutJ` on `V = (κ_min/2, 2 κ_max) × (-1/4,
1/4)`. -/
private lemma scaleCut_r_integral_derivs {F κ_min κ_max ε M a b q : ℝ}
    (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hb : 0 < b)
    (i j : Fin 6) (ν : E3) (c' θ : ℝ)
    (hcd_H : ContDiffOn ℝ 8 (cylKernelHSc F ε q i j c' θ)
      (Ioo (κ_min / 3) (3 * κ_max) ×ˢ (Ioo (-1 / 3 : ℝ) (1 / 3) ×ˢ univ)))
    (hbd_H : ∀ n ≤ 8, ∀ κ ∈ Icc (κ_min / 2) (2 * κ_max), ∀ t, |t| ≤ 1 / 4 → ∀ r' : ℝ,
      ‖iteratedFDeriv ℝ n (cylKernelHSc F ε q i j c' θ) (κ, t, r')‖ ≤
        M * rexp (-a * c' ^ 2 - b * r' ^ 2)) :
    let V : Set (ℝ × ℝ) := Ioo (κ_min / 2) (2 * κ_max) ×ˢ Ioo (-1 / 4) (1 / 4)
    ContDiffOn ℝ 6 (scaleCutJ F ε q i j ν c' θ) V ∧
    ∀ k ≤ 6, ∀ y ∈ V,
      ‖iteratedFDeriv ℝ k (scaleCutJ F ε q i j ν c' θ) y‖ ≤
        (2 * M * √(π / b)) * rexp (-a * c' ^ 2) /
          (1 + (2 * π * (c' * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2) := by
  set V : Set (ℝ × ℝ) := Ioo (κ_min / 2) (2 * κ_max) ×ˢ Ioo (-1 / 4 : ℝ) (1 / 4)
  have hV : IsOpen V := isOpen_Ioo.prod isOpen_Ioo
  set σ_ν : ℝ := c' * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ
  let incL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ))
  have hincL_norm : ‖incL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simp [incL, Prod.norm_def]
  let H_slice : ℝ → (ℝ × ℝ) → ℝ := fun r' y => cylKernelHSc F ε q i j c' θ (y.1, y.2, r')
  have hUopen : IsOpen (Ioo (κ_min / 3) (3 * κ_max) ×ˢ (Ioo (-1 / 3 : ℝ) (1 / 3) ×ˢ
    (univ : Set ℝ))) :=
    isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ)
  have hV_sub_U : ∀ y ∈ V, ∀ r' : ℝ,
      (y.1, y.2, r') ∈ Ioo (κ_min / 3) (3 * κ_max) ×ˢ (Ioo (-1 / 3 : ℝ) (1 / 3) ×ˢ univ) :=
    fun y hy _ => ⟨⟨by linarith [hy.1.1, hκmin], by linarith [hy.1.2, hκmin, hκle]⟩,
      ⟨⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩, trivial⟩⟩
  have hslice_iter : ∀ (k : ℕ) (hk : k ≤ 8) (r' : ℝ) (y : ℝ × ℝ), y ∈ V →
      iteratedFDeriv ℝ k (H_slice r') y =
        (iteratedFDeriv ℝ k (cylKernelHSc F ε q i j c' θ) (y.1, y.2, r')).compContinuousLinearMap
          (fun _ => incL) := by
    intro k hk r' y hy
    have hcomp : H_slice r' = (fun z => cylKernelHSc F ε q i j c' θ (z + (0, 0, r'))) ∘ incL := by
      ext w; simp [H_slice, incL]
    let Sshift : Set (ℝ × ℝ × ℝ) := (fun z : ℝ × ℝ × ℝ => z + (0, 0, r')) ⁻¹'
      (Ioo (κ_min / 3) (3 * κ_max) ×ˢ (Ioo (-1 / 3 : ℝ) (1 / 3) ×ˢ univ))
    have hSshift : IsOpen Sshift :=
      hUopen.preimage (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => z + (0, 0, r'))
    have hcd_shift : ContDiffOn ℝ 8 (fun z => cylKernelHSc F ε q i j c' θ (z + (0, 0,
      r'))) Sshift :=
      hcd_H.comp (contDiff_id.add contDiff_const).contDiffOn (fun z hz => hz)
    have hy_shift : incL y ∈ Sshift := by
      change (y.1 + 0, y.2 + 0, 0 + r') ∈
        Ioo (κ_min / 3) (3 * κ_max) ×ˢ (Ioo (-1 / 3 : ℝ) (1 / 3) ×ˢ univ)
      simpa using hV_sub_U y hy r'
    rw [hcomp, iteratedFDeriv_comp_right_open incL hcd_shift hSshift hy_shift (by
      exact_mod_cast hk)]
    congr 1
    simpa [incL] using iteratedFDeriv_comp_add_right (𝕜 := ℝ) (n := k)
      (f := cylKernelHSc F ε q i j c' θ) (0, 0, r') (incL y)
  let G_int : (k : ℕ) → (ℝ × ℝ) → ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℂ :=
    fun k y r' =>
      Complex.exp ((2 * π * r' * σ_ν : ℝ) * Complex.I) •
        Complex.ofRealCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ k (H_slice r') y)
  have hG_bd : ∀ k ≤ 8, ∀ y ∈ V, ∀ r' : ℝ,
      ‖G_int k y r'‖ ≤ (M * rexp (-a * c' ^ 2)) * rexp (-b * r' ^ 2) := by
    intro k hk y hy r'
    dsimp only [G_int]
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, hslice_iter k hk r' y hy]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    rw [show ‖Complex.ofRealCLM‖ = 1 by simp, one_mul]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hpr : ∏ _ : Fin k, ‖incL‖ ≤ 1 := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hincL_norm
    refine (mul_le_of_le_one_right (norm_nonneg _) hpr).trans ?_
    have hb1 := hbd_H k hk y.1 ⟨hy.1.1.le, hy.1.2.le⟩ y.2
      (abs_le.2 ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩) r'
    rw [show -a * c' ^ 2 - b * r' ^ 2 = (-a * c' ^ 2) + (-b * r' ^ 2) by ring,
      Real.exp_add] at hb1; linarith
  have hG_cont_r : ∀ k ≤ 8, ∀ y ∈ V, Continuous (G_int k y) := by
    intro k hk y hy
    have hco := hcd_H.continuousOn_iteratedFDerivWithin (by exact_mod_cast hk) hUopen.uniqueDiffOn
    have hc1 : Continuous (fun r' : ℝ =>
        iteratedFDeriv ℝ k (cylKernelHSc F ε q i j c' θ) (y.1, y.2, r')) :=
      continuousOn_univ.1
        ((hco.comp (by fun_prop : Continuous fun r' : ℝ => (y.1, y.2, r')).continuousOn
          (fun r' _ => hV_sub_U y hy r')).congr fun r' _ =>
            (iteratedFDerivWithin_of_isOpen _ hUopen (hV_sub_U y hy r')).symm)
    let L : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ × ℝ) ℝ →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℂ :=
      mkCLM
        (fun T => Complex.ofRealCLM.compContinuousMultilinearMap (T.compContinuousLinearMap (fun _
          => incL)))
        (fun _ _ => by ext w; simp) (fun _ _ => by ext w; simp)
        ⟨1, fun T => by
          rw [one_mul]
          refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
          rw [show ‖Complex.ofRealCLM‖ = 1 by simp, one_mul]
          refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
          have hpr : ∏ _ : Fin k, ‖incL‖ ≤ 1 := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            exact pow_le_one₀ (norm_nonneg _) hincL_norm
          exact mul_le_of_le_one_right (norm_nonneg _) hpr⟩
    have heq : G_int k y = fun r' =>
        Complex.exp ((2 * π * r' * σ_ν : ℝ) * Complex.I) •
          L (iteratedFDeriv ℝ k (cylKernelHSc F ε q i j c' θ) (y.1, y.2, r')) := by
      ext r' v; simp [G_int, L, hslice_iter k hk r' y hy]
    rw [heq]
    exact (by fun_prop : Continuous fun r' : ℝ =>
      Complex.exp ((2 * π * r' * σ_ν : ℝ) * Complex.I)).smul (L.continuous.comp hc1)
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
          (iteratedFDerivWithin_of_isOpen _ hUopen (hV_sub_U y hy r')).symm
    let L : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ × ℝ) ℝ →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℂ :=
      mkCLM
        (fun T => Complex.ofRealCLM.compContinuousMultilinearMap (T.compContinuousLinearMap (fun _
          => incL)))
        (fun _ _ => by ext w; simp) (fun _ _ => by ext w; simp)
        ⟨1, fun T => by
          rw [one_mul]
          refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
          rw [show ‖Complex.ofRealCLM‖ = 1 by simp, one_mul]
          refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
          have hpr : ∏ _ : Fin k, ‖incL‖ ≤ 1 := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            exact pow_le_one₀ (norm_nonneg _) hincL_norm
          exact mul_le_of_le_one_right (norm_nonneg _) hpr⟩
    exact ((continuousOn_const (c := Complex.exp ((2 * π * r' * σ_ν : ℝ) * Complex.I))).smul
      (L.continuous.comp_continuousOn hc1)).congr fun y hy => by
        ext v; simp [G_int, L, hslice_iter k hk r' y hy]
  have hJ_iter : ∀ (k : ℕ), k ≤ 6 →
      ContDiffOn ℝ k (scaleCutJ F ε q i j ν c' θ) V ∧
      ∀ y ∈ V, iteratedFDeriv ℝ k (scaleCutJ F ε q i j ν c' θ) y = ∫ r' : ℝ, G_int k y r' := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨?_, fun y hy => ?_⟩
      · rw [Nat.cast_zero, contDiffOn_zero]
        intro y hy
        refine (MeasureTheory.continuousAt_of_dominated
          (bound := fun r' => (M * rexp (-a * c' ^ 2)) * rexp (-b * r' ^ 2))
          (by filter_upwards [hV.mem_nhds hy] with y' hy'
              have hc0 : Continuous (fun r' =>
                  ((cylKernelHSc F ε q i j c' θ (y'.1, y'.2, r') : ℝ) : ℂ) *
                    Complex.exp ((2 * π * r' * σ_ν : ℝ) * Complex.I)) := by
                have hG0 := hG_cont_r 0 (by omega) y' hy'
                have heq : (fun r' => ((cylKernelHSc F ε q i j c' θ (y'.1, y'.2, r') : ℝ) : ℂ) *
                    Complex.exp ((2 * π * r' * σ_ν : ℝ) * Complex.I)) =
                    fun r' => G_int 0 y' r' Fin.elim0 := by
                  ext r'; simp [G_int, H_slice, mul_comm]
                rw [heq]
                exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ℂ
                  Fin.elim0).continuous.comp hG0
              exact hc0.aestronglyMeasurable)
          (by filter_upwards [hV.mem_nhds hy] with y' hy'
              exact Filter.Eventually.of_forall fun r' => by
                have hb1 := hbd_H 0 (by omega) y'.1 ⟨hy'.1.1.le, hy'.1.2.le⟩ y'.2
                  (abs_le.2 ⟨by linarith [hy'.2.1], by linarith [hy'.2.2]⟩) r'
                rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs,
                  show -a * c' ^ 2 - b * r' ^ 2 = (-a * c' ^ 2) + (-b * r' ^ 2) by ring,
                  Real.exp_add] at hb1
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  Complex.norm_exp_ofReal_mul_I, mul_one]; linarith)
          ((integrable_exp_neg_mul_sq hb).const_mul _)
          (Filter.Eventually.of_forall fun r' => by
            have hf : ContinuousAt (cylKernelHSc F ε q i j c' θ)
                ((fun w : ℝ × ℝ => (w.1, w.2, r')) y) :=
              hcd_H.continuousOn.continuousAt (hUopen.mem_nhds (hV_sub_U y hy r'))
            have hg : ContinuousAt (fun w : ℝ × ℝ => (w.1, w.2, r')) y :=
              (by fun_prop : Continuous fun w : ℝ × ℝ => (w.1, w.2, r')).continuousAt
            have hc : ContinuousAt (fun w : ℝ × ℝ => cylKernelHSc F ε q i j c' θ (w.1, w.2,
              r')) y :=
              ContinuousAt.comp (g := cylKernelHSc F ε q i j c' θ)
                (f := fun w : ℝ × ℝ => (w.1, w.2, r')) hf hg
            exact (Complex.continuous_ofReal.continuousAt.comp hc).mul
              continuousAt_const)).continuousWithinAt
      · ext v
        rw [iteratedFDeriv_zero_apply]
        let ev0 : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => ℝ × ℝ) ℂ →L[ℝ] ℂ :=
          mkCLM (fun T => T v) (fun _ _ => rfl) (fun _ _ => rfl)
            ⟨1, fun T => by simp⟩
        change scaleCutJ F ε q i j ν c' θ y = ev0 (∫ r', G_int 0 y r')
        rw [← ev0.integral_comp_comm (hG_int 0 (by omega) y hy)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun r' => ?_)
        simp [ev0, G_int, H_slice, σ_ν, smul_eq_mul, mul_comm]
    | succ k ih =>
      obtain ⟨hcd_k, heq_k⟩ := ih (Nat.le_of_succ_le hk)
      let curry := (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (k + 1) => ℝ × ℝ) ℂ).toContinuousLinearEquiv
      have hcurry_diff : ∀ y ∈ V,
          HasFDerivAt (iteratedFDeriv ℝ k (scaleCutJ F ε q i j ν c' θ))
            (curry (∫ r' : ℝ, G_int (k + 1) y r')) y := by
        intro y hy
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV y hy
        have hev : iteratedFDeriv ℝ k (scaleCutJ F ε q i j ν c' θ) =ᶠ[𝓝 y]
            fun w => ∫ r' : ℝ, G_int k w r' := by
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
            simp only [curry, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
              LinearIsometryEquiv.norm_map]
            exact hG_bd (k + 1) (by omega) w (hball hw) r')
          ((integrable_exp_neg_mul_sq hb).const_mul _)
          (Filter.Eventually.of_forall fun r' w hw => by
            have hwV := hball hw
            have hcdAt : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
                (cylKernelHSc F ε q i j c' θ) (w.1, w.2, r') :=
              (hcd_H.contDiffAt (hUopen.mem_nhds (hV_sub_U w hwV r'))).of_le
                (by exact_mod_cast (by omega : k + 1 ≤ 8))
            have hcd_slice : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (H_slice r') w := by
              have hcomp : H_slice r' = (fun z => cylKernelHSc F ε q i j c' θ (z + (0, 0,
                r'))) ∘ incL := by
                ext z; simp [H_slice, incL]
              rw [hcomp]
              have hw_eq : incL w + (0, 0, r') = (w.1, w.2, r') := by simp [incL]
              rw [← hw_eq] at hcdAt
              exact (hcdAt.comp (incL w)
                (contDiffAt_id.add contDiffAt_const)).comp w incL.contDiff.contDiffAt
            have hd_it : HasFDerivAt (iteratedFDeriv ℝ k (H_slice r'))
                (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ × ℝ) ℝ
                  (iteratedFDeriv ℝ (k + 1) (H_slice r') w)) w := by
              rw [iteratedFDeriv_succ_eq_comp_left (n := k), Function.comp_apply,
                LinearIsometryEquiv.apply_symm_apply]
              exact (hcd_slice.differentiableAt_iteratedFDeriv
                (by exact_mod_cast (Nat.lt_succ_self k))).hasFDerivAt
            let liftC : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℝ →L[ℝ]
                ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℂ :=
              mkCLM
                (fun T => Complex.exp ((2 * π * r' * σ_ν : ℝ) * Complex.I) •
                  Complex.ofRealCLM.compContinuousMultilinearMap T)
                (fun _ _ => ContinuousMultilinearMap.ext fun v => by simp; ring)
                (fun c T => ContinuousMultilinearMap.ext fun v => by
                  simp [smul_eq_mul, Complex.real_smul]; ring)
                ⟨1, fun T => by
                  rw [one_mul, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
                  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
                  rw [show ‖Complex.ofRealCLM‖ = 1 by simp, one_mul]⟩
            refine (liftC.hasFDerivAt.comp w hd_it).congr_fderiv ?_
            apply ContinuousLinearMap.ext; intro u
            apply ContinuousMultilinearMap.ext; intro v
            simp only [liftC, curry, G_int, ContinuousLinearMap.comp_apply, mkCLM_apply,
              LinearIsometryEquiv.coe_toContinuousLinearEquiv,
              continuousMultilinearCurryLeftEquiv_apply, smul_apply]
            rfl)
        rw [ContinuousLinearEquiv.integral_comp_comm] at hd_int
        exact hd_int
      have heq_succ : ∀ y ∈ V, iteratedFDeriv ℝ (k + 1) (scaleCutJ F ε q i j ν c' θ) y =
          ∫ r' : ℝ, G_int (k + 1) y r' := fun y hy => by
        rw [iteratedFDeriv_succ_eq_comp_left]
        change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ × ℝ) ℂ).symm
          (fderiv ℝ (iteratedFDeriv ℝ k (scaleCutJ F ε q i j ν c' θ)) y) = _
        rw [(hcurry_diff y hy).fderiv]
        exact LinearIsometryEquiv.symm_apply_apply _ _
      have hcont_succ : ContinuousOn (iteratedFDeriv ℝ (k + 1) (scaleCutJ F ε q i j ν c' θ)) V := by
        intro y hy
        refine ContinuousWithinAt.congr ?_ (fun w hw => heq_succ w hw) (heq_succ y hy)
        exact (MeasureTheory.continuousAt_of_dominated
          (bound := fun r' => (M * rexp (-a * c' ^ 2)) * rexp (-b * r' ^ 2))
          (by filter_upwards [hV.mem_nhds hy] with w hw
              exact (hG_cont_r (k + 1) (by omega) w hw).aestronglyMeasurable)
          (by filter_upwards [hV.mem_nhds hy] with w hw
              exact Filter.Eventually.of_forall (hG_bd (k + 1) (by omega) w hw))
          ((integrable_exp_neg_mul_sq hb).const_mul _)
          (Filter.Eventually.of_forall fun r' =>
            (hG_cont_y (k + 1) (by omega) r').continuousAt (hV.mem_nhds hy))).continuousWithinAt
      have hcd_succ : ContDiffOn ℝ (k + 1) (scaleCutJ F ε q i j ν c' θ) V := by
        rw [show ((k : WithTop ℕ∞) + 1) = (((k + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) by norm_cast,
          contDiffOn_iff_continuousOn_differentiableOn hV.uniqueDiffOn]
        refine ⟨fun n hn => ?_, fun n hn => ?_⟩
        · have hn' : n ≤ k + 1 := Nat.cast_le.1 hn
          by_cases hnk : n = k + 1
          · subst hnk
            exact hcont_succ.congr fun y hy => iteratedFDerivWithin_of_isOpen _ hV hy
          · exact hcd_k.continuousOn_iteratedFDerivWithin (Nat.cast_le.2 (by omega))
              hV.uniqueDiffOn
        · have hnle : n ≤ k := Nat.lt_succ_iff.1 (Nat.cast_lt.1 hn)
          by_cases hnk : n = k
          · subst hnk
            intro y hy
            have hev : iteratedFDerivWithin ℝ n (scaleCutJ F ε q i j ν c' θ) V =ᶠ[𝓝 y]
                iteratedFDeriv ℝ n (scaleCutJ F ε q i j ν c' θ) := by
              filter_upwards [hV.mem_nhds hy] with w hw
              exact iteratedFDerivWithin_of_isOpen _ hV hw
            exact ((hcurry_diff y hy).differentiableAt.congr_of_eventuallyEq
              hev).differentiableWithinAt
          · exact hcd_k.differentiableOn_iteratedFDerivWithin (Nat.cast_lt.2 (by omega))
              hV.uniqueDiffOn
      exact ⟨hcd_succ, heq_succ⟩
  exact ⟨(hJ_iter 6 le_rfl).1, fun k hk y hy => by
    rw [(hJ_iter k hk).2 y hy]
    exact scaleCut_r_ibp_bound hκmin hκle hb i j ν c' θ hcd_H hbd_H hk hy⟩

/-- Joint continuity of `(θ, c') ↦ scaleCutJ F ε q i j ν c' θ (bendScaleCLM θ x)` for `x` in the
tube. -/
private lemma scaleCut_J_continuous {F κ_min κ_max ε M a b q : ℝ} (hF : 1 ≤ F)
    (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hε : 0 < ε) (hM : 0 < M) (ha : 0 < a) (hb : 0 < b)
    (i j : Fin 6) (ν : E3) (x : E4)
    (hx_tube : (∀ θ : ℝ, κ_min / 2 < bendForm (x 0) (x 1) (x 2) (Real.cos θ) (Real.sin θ) ∧
        bendForm (x 0) (x 1) (x 2) (Real.cos θ) (Real.sin θ) < 2 * κ_max) ∧ |x 3| < 1 / 4)
    (hHbd : ∀ (c' θ : ℝ),
      ContDiffOn ℝ 8 (cylKernelHSc F ε q i j c' θ)
        (Ioo (κ_min / 3) (3 * κ_max) ×ˢ (Ioo (-1 / 3) (1 / 3) ×ˢ univ)) ∧
      ∀ n ≤ 8, ∀ κ ∈ Icc (κ_min / 2) (2 * κ_max), ∀ t, |t| ≤ 1 / 4 → ∀ r' : ℝ,
        ‖iteratedFDeriv ℝ n (cylKernelHSc F ε q i j c' θ) (κ, t, r')‖ ≤
          M * rexp (-a * c' ^ 2 - b * r' ^ 2)) :
    Continuous (fun q' : ℝ × ℝ => scaleCutJ F ε q i j ν q'.2 q'.1 (bendScaleCLM q'.1 x)) := by
  refine MeasureTheory.continuous_of_dominated
    (bound := fun r' => M * rexp (-b * r' ^ 2))
    (fun q' => by
      have hc := (hHbd q'.2 q'.1).1.continuousOn
      have hcont_r : Continuous (fun r' => cylKernelHSc F ε q i j q'.2 q'.1
          ((bendScaleCLM q'.1 x).1, (bendScaleCLM q'.1 x).2, r')) :=
        continuousOn_univ.1 (hc.comp
          (by fun_prop : Continuous fun r' : ℝ => ((bendScaleCLM q'.1 x).1,
            (bendScaleCLM q'.1 x).2, r')).continuousOn
          fun r' _ => by
            simp only [bendScaleCLM_apply]
            exact ⟨⟨by linarith [(hx_tube.1 q'.1).1], by linarith [(hx_tube.1 q'.1).2]⟩,
              ⟨⟨by linarith [(abs_lt.1 hx_tube.2).1], by linarith [(abs_lt.1 hx_tube.2).2]⟩,
                trivial⟩⟩)
      exact ((Complex.continuous_ofReal.comp hcont_r).mul (by fun_prop)).aestronglyMeasurable)
    (fun q' => Filter.Eventually.of_forall fun r' => by
      have hb1 := (hHbd q'.2 q'.1).2 0 (by omega)
        (bendScaleCLM q'.1 x).1 ⟨(hx_tube.1 q'.1).1.le, (hx_tube.1 q'.1).2.le⟩
        (bendScaleCLM q'.1 x).2 hx_tube.2.le r'
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs,
        show -a * q'.2 ^ 2 - b * r' ^ 2 = (-a * q'.2 ^ 2) + (-b * r' ^ 2) by ring,
          Real.exp_add] at hb1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hce : rexp (-a * q'.2 ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg q'.2])
      calc |cylKernelHSc F ε q i j q'.2 q'.1 ((bendScaleCLM q'.1 x).1, (bendScaleCLM q'.1 x).2, r')|
          ≤ M * (rexp (-a * q'.2 ^ 2) * rexp (-b * r' ^ 2)) := hb1
        _ ≤ M * (1 * rexp (-b * r' ^ 2)) := by gcongr
        _ = M * rexp (-b * r' ^ 2) := by ring)
    ((integrable_exp_neg_mul_sq hb).const_mul M)
    (Filter.Eventually.of_forall fun r' => by
      unfold cylKernelHSc cylKernelH
      simp only [bendScaleCLM_apply]
      have hκ_pos : ∀ θ : ℝ, 0 < bendForm (x 0) (x 1) (x 2) (Real.cos θ) (Real.sin θ) := fun θ =>
        lt_trans (by positivity) (hx_tube.1 θ).1
      have hbf_c : Continuous (fun θ : ℝ =>
        bendForm (x 0) (x 1) (x 2) (Real.cos θ) (Real.sin θ)) := by
        unfold bendForm; fun_prop
      have hχ_cont : Continuous (fun θ : ℝ =>
          chiMoment F (chiScaleRadius F) (chiScale F) (bendForm (x 0) (x 1) (x 2) (Real.cos θ)
            (Real.sin θ)) /
            bendForm (x 0) (x 1) (x 2) (Real.cos θ) (Real.sin θ)) :=
        ((chiMoment_div_deriv_bound_N 8
          (one_pos.trans_le hF) hκmin hκle).1.continuousOn).comp_continuous
          hbf_c hκ_pos
      have hktv_c : ∀ idx : Fin 6, Continuous (fun v : ℝ × ℝ =>
          kernelTensorVec v.1 (Real.cos v.2) (Real.sin v.2) idx) := by
        intro idx
        fin_cases idx <;>
          (dsimp only [kernelTensorVec, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue];
            fun_prop)
      have hψ_c : Continuous (fun v => psiCut ε v ^ 2) := (contDiff_psiCut hε).continuous.pow 2
      have hlin_c : Continuous (fun q' : ℝ × ℝ =>
          bendForm (x 0) (x 1) (x 2) (Real.cos q'.1) (Real.sin q'.1)) := hbf_c.comp continuous_fst
      have he1 : Continuous (fun q' : ℝ × ℝ =>
          gamma0 q (x 3) *
            (chiMoment F (chiScaleRadius F) (chiScale F)
                (bendForm (x 0) (x 1) (x 2) (Real.cos q'.1) (Real.sin q'.1)) /
              bendForm (x 0) (x 1) (x 2) (Real.cos q'.1) (Real.sin q'.1) *
              rexp (-F * ((sigma q (x 3) * q'.2) ^ 2 /
                  (2 * bendForm (x 0) (x 1) (x 2) (Real.cos q'.1) (Real.sin q'.1)) +
                bendForm (x 0) (x 1) (x 2) (Real.cos q'.1) (Real.sin q'.1) *
                  (gamma1 q (x 3) * r') ^ 2 / 2)) *
              kernelTensorVec (sigma q (x 3) * q'.2 -
                  bendForm (x 0) (x 1) (x 2) (Real.cos q'.1) (Real.sin q'.1) * (gamma1 q (x 3) *
                    r'))
                (Real.cos q'.1) (Real.sin q'.1) i *
              kernelTensorVec (sigma q (x 3) * q'.2 +
                  bendForm (x 0) (x 1) (x 2) (Real.cos q'.1) (Real.sin q'.1) * (gamma1 q (x 3) *
                    r'))
                (Real.cos q'.1) (Real.sin q'.1) j *
              psiCut ε (sigma q (x 3) * q'.2 -
                  bendForm (x 0) (x 1) (x 2) (Real.cos q'.1) (Real.sin q'.1) * (gamma1 q (x 3) *
                    r')) ^ 2)) :=
        continuous_const.mul ((((hχ_cont.comp continuous_fst).mul
          (Real.continuous_exp.comp (continuous_const.mul
            (((continuous_const.mul continuous_snd).pow 2 |>.div (continuous_const.mul hlin_c)
              fun q' => by dsimp only [Pi.mul_apply]; linarith [hκ_pos q'.1]).add
              ((hlin_c.mul continuous_const).div_const 2))))).mul
          ((hktv_c i).comp (((continuous_const.mul continuous_snd).sub
            (hlin_c.mul continuous_const)).prodMk continuous_fst))).mul
          ((hktv_c j).comp (((continuous_const.mul continuous_snd).add
            (hlin_c.mul continuous_const)).prodMk continuous_fst)) |>.mul
          (hψ_c.comp ((continuous_const.mul continuous_snd).sub (hlin_c.mul continuous_const))))
      exact (Complex.continuous_ofReal.comp he1).mul (by fun_prop))

/-- Measurability of the `k`-th `E4`-derivative integrand `Mk k x` over `(θ, c')` via difference
quotients. -/
private lemma scaleCut_Mk_aestronglyMeasurable {F κ_min κ_max ε q : ℝ} (i j : Fin 6) (ν : E3)
    {p : E4} {rp : ℝ}
    (hball_V : ∀ x ∈ Metric.ball p rp, ∀ θ : ℝ,
      bendScaleCLM θ x ∈ Ioo (κ_min / 2) (2 * κ_max) ×ˢ Ioo (-1 / 4) (1 / 4))
    (hJ_cd : ∀ c' θ : ℝ,
      ContDiffOn ℝ 6 (scaleCutJ F ε q i j ν c' θ)
        (Ioo (κ_min / 2) (2 * κ_max) ×ˢ Ioo (-1 / 4) (1 / 4)))
    (hcont0 : ∀ x ∈ Metric.ball p rp,
      Continuous (fun q' : ℝ × ℝ => scaleCutJ F ε q i j ν q'.2 q'.1 (bendScaleCLM q'.1 x))) :
    ∀ k ≤ 6, ∀ x ∈ Metric.ball p rp,
      AEStronglyMeasurable
        (fun q' : ℝ × ℝ =>
          (iteratedFDeriv ℝ k (scaleCutJ F ε q i j ν q'.2 q'.1)
            (bendScaleCLM q'.1 x)).compContinuousLinearMap
            (fun _ => bendScaleCLM q'.1))
        ((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod volume) := by
  set V : Set (ℝ × ℝ) := Ioo (κ_min / 2) (2 * κ_max) ×ˢ Ioo (-1 / 4) (1 / 4)
  have hV : IsOpen V := isOpen_Ioo.prod isOpen_Ioo
  set μθc : Measure (ℝ × ℝ) := (volume.restrict (Ioc (0 : ℝ) (2 * π))).prod volume
  let Mk : (k : ℕ) → E4 → ℝ × ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin k => E4) ℂ :=
    fun k x q' =>
      (iteratedFDeriv ℝ k (scaleCutJ F ε q i j ν q'.2 q'.1)
        (bendScaleCLM q'.1 x)).compContinuousLinearMap
        (fun _ => bendScaleCLM q'.1)
  intro k
  induction k with
  | zero =>
    intro _ x hx
    have heq0 : Mk 0 x = fun q' : ℝ × ℝ =>
        (continuousMultilinearCurryFin0 ℝ E4 ℂ).symm
          (scaleCutJ F ε q i j ν q'.2 q'.1 (bendScaleCLM q'.1 x)) := by
      ext q' v; simp [Mk, iteratedFDeriv_zero_apply]
    change AEStronglyMeasurable (Mk 0 x) μθc
    rw [heq0]
    exact ((continuousMultilinearCurryFin0 ℝ E4 ℂ).symm.continuous.comp
      (hcont0 x hx)).aestronglyMeasurable
  | succ k ih =>
    intro hk x hx
    obtain ⟨δ, hδ, hball_x⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball x hx
    have hev_meas : ∀ (m : Fin 4) (v : Fin k → E4),
        AEStronglyMeasurable (fun q' : ℝ × ℝ => Mk (k +
          1) x q' (Fin.cons (EuclideanSpace.single m 1) v)) μθc := by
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
          exact div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        let ev_v : ContinuousMultilinearMap ℝ (fun _ : Fin k => E4) ℂ →L[ℝ] ℂ :=
          mkCLM (fun T => T v) (fun _ _ => rfl) (fun _ _ => rfl)
            ⟨∏ r, ‖v r‖, fun T => by simpa [mul_comm] using T.le_opNorm v⟩
        exact aestronglyMeasurable_const.mul
          ((ev_v.continuous.comp_aestronglyMeasurable (ih (Nat.le_of_succ_le hk) _ hmem)).sub
            (ev_v.continuous.comp_aestronglyMeasurable (ih (Nat.le_of_succ_le hk) x hx)))
      refine aestronglyMeasurable_of_tendsto_ae atTop hseq_meas (Filter.Eventually.of_forall
        fun q' => ?_)
      have hcd_comp : ContDiffAt ℝ (k + 1) (fun z : E4 =>
        scaleCutJ F ε q i j ν q'.2 q'.1 (bendScaleCLM q'.1 z)) x :=
        (((hJ_cd q'.2 q'.1).contDiffAt (hV.mem_nhds (hball_V x hx q'.1))).of_le
          (by exact_mod_cast hk)).comp x (bendScaleCLM q'.1).contDiff.contDiffAt
      have hMk_eq : ∀ z ∈ Metric.ball p rp,
          Mk k z q' = iteratedFDeriv ℝ k (fun w : E4 =>
            scaleCutJ F ε q i j ν q'.2 q'.1 (bendScaleCLM q'.1 w)) z :=
        fun z hz => (iteratedFDeriv_comp_right_open (bendScaleCLM q'.1) (hJ_cd q'.2 q'.1) hV
          (hball_V z hz q'.1) (by exact_mod_cast (Nat.le_of_succ_le hk))).symm
      have hMk1_eq : Mk (k + 1) x q' =
          iteratedFDeriv ℝ (k + 1) (fun w : E4 =>
            scaleCutJ F ε q i j ν q'.2 q'.1 (bendScaleCLM q'.1 w)) x :=
        (iteratedFDeriv_comp_right_open (bendScaleCLM q'.1) (hJ_cd q'.2 q'.1) hV
          (hball_V x hx q'.1) (by exact_mod_cast hk)).symm
      have hline : HasDerivAt (fun t : ℝ =>
          iteratedFDeriv ℝ k (fun w : E4 =>
            scaleCutJ F ε q i j ν q'.2 q'.1 (bendScaleCLM q'.1 w)) (x + t • u) v)
          (Mk (k + 1) x q' (Fin.cons u v)) 0 := by
        have hd_it : HasFDerivAt (iteratedFDeriv ℝ k (fun w : E4 =>
          scaleCutJ F ε q i j ν q'.2 q'.1 (bendScaleCLM q'.1 w)))
            (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E4) ℂ (Mk (k +
              1) x q')) x := by
          rw [hMk1_eq, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
            LinearIsometryEquiv.apply_symm_apply]
          exact (hcd_comp.differentiableAt_iteratedFDeriv
            (by exact_mod_cast (Nat.lt_succ_self k))).hasFDerivAt
        have hl : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
        let ev_v : ContinuousMultilinearMap ℝ (fun _ : Fin k => E4) ℂ →L[ℝ] ℂ :=
          mkCLM (fun T => T v) (fun _ _ => rfl) (fun _ _ => rfl)
            ⟨∏ r, ‖v r‖, fun T => by simpa [mul_comm] using T.le_opNorm v⟩
        have hd_it' : HasFDerivAt (iteratedFDeriv ℝ k (fun w : E4 =>
          scaleCutJ F ε q i j ν q'.2 q'.1 (bendScaleCLM q'.1 w)))
            (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E4) ℂ (Mk (k + 1) x q'))
            (x + (0 : ℝ) • u) := by simpa using hd_it
        have hc := ev_v.hasFDerivAt.comp_hasDerivAt 0 (hd_it'.comp_hasDerivAt 0 hl)
        exact hc.congr_deriv (by
          simp only [ev_v, mkCLM_apply, continuousMultilinearCurryLeftEquiv_apply])
      have htend := hline.tendsto_slope_zero_right
      have ht_seq : Tendsto (fun n : ℕ => δ / (2 * ((n : ℝ) + 1))) atTop (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun n => Set.mem_Ioi.2 (by positivity)⟩
        simpa [div_div] using (tendsto_const_nhds (x := δ / 2)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      have hlim := htend.comp ht_seq
      refine hlim.congr fun n => ?_
      have hmem : x + (δ / (2 * ((n : ℝ) + 1))) • u ∈ Metric.ball p rp := by
        refine hball_x ?_
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          hu_norm, mul_one, abs_of_pos (by positivity)]
        exact div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      simp only [Function.comp_apply, seq, hMk_eq _ hmem, hMk_eq x hx]
      rw [div_eq_inv_mul, Complex.real_smul]
      congr 1
      · push_cast; field_simp [hδ.ne']
      · simp only [zero_add, zero_smul, add_zero]
    let basisVec : (Fin (k + 1) → Fin 4) → (Fin (k + 1) → E4) :=
      fun idx r => EuclideanSpace.single (idx r) 1
    let basisDual : (Fin (k + 1) → Fin 4) → ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) =>
      E4) ℝ :=
      fun idx => ContinuousMultilinearMap.mkPiRing ℝ (Fin (k +
        1)) (1 : ℝ) |>.compContinuousLinearMap
        (fun r => EuclideanSpace.proj (idx r))
    have hdecomp : ∀ T : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => E4) ℂ,
        T = ∑ idx : Fin (k + 1) → Fin 4,
          ContinuousMultilinearMap.smulRight (basisDual idx) (T (basisVec idx)) := by
      intro T
      ext w
      simp only [sum_apply, ContinuousMultilinearMap.smulRight_apply,
        basisDual, ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousMultilinearMap.mkPiRing_apply,
        EuclideanSpace.proj, PiLp.proj_apply]
      have hw : w = fun r => ∑ m : Fin 4, w r m • EuclideanSpace.single m (1 : ℝ) := by
        ext r j
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      conv_lhs => rw [hw]
      rw [T.map_sum_finset]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [T.map_smul_univ]; simp [basisVec, smul_eq_mul]
    have hMk_sum : Mk (k + 1) x = fun q' =>
        ∑ idx : Fin (k + 1) → Fin 4,
          ContinuousMultilinearMap.smulRight (basisDual idx) (Mk (k + 1) x q' (basisVec idx)) :=
      funext fun q' => hdecomp (Mk (k + 1) x q')
    change AEStronglyMeasurable (Mk (k + 1) x) μθc
    rw [hMk_sum]
    refine Finset.aestronglyMeasurable_fun_sum _ fun idx _ => ?_
    let mkR : ℂ →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => E4) ℂ :=
      mkCLM (fun c => ContinuousMultilinearMap.smulRight (basisDual idx) c)
        (fun _ _ => ContinuousMultilinearMap.ext fun w => by simp [smul_add])
        (fun r c => ContinuousMultilinearMap.ext fun w => by
          simp only [ContinuousMultilinearMap.smulRight_apply, smul_apply, Complex.real_smul]
          ring)
        ⟨‖basisDual idx‖, fun c => ContinuousMultilinearMap.opNorm_le_bound (by
          positivity) fun w => by
          simp only [ContinuousMultilinearMap.smulRight_apply, norm_smul]
          calc ‖basisDual idx w‖ * ‖c‖
              ≤ (‖basisDual idx‖ * ∏ i, ‖w i‖) * ‖c‖ := by gcongr; exact (basisDual idx).le_opNorm w
            _ = ‖basisDual idx‖ * ‖c‖ * ∏ i, ‖w i‖ := by ring⟩
    have hbv : basisVec idx = Fin.cons (EuclideanSpace.single (idx 0) 1) (fun r =>
      basisVec idx r.succ) := by
      ext r; refine Fin.cases rfl (fun _ => rfl) r
    have hm_idx := hev_meas (idx 0) (fun r => basisVec idx r.succ)
    rw [← hbv] at hm_idx
    exact mkR.continuous.comp_aestronglyMeasurable hm_idx

/-- Inductive differentiation step `k ↦ k + 1` for the `(θ, c')`-integral `F_entry`. -/
private lemma scaleCut_entry_iter_step {F κ_min κ_max ε M a b q : ℝ}
    (ha : 0 < a) (i j : Fin 6) (ν : E3)
    {p : E4} {rp : ℝ}
    (hball_V : ∀ x ∈ Metric.ball p rp, ∀ θ : ℝ,
      bendScaleCLM θ x ∈ Ioo (κ_min / 2) (2 * κ_max) ×ˢ Ioo (-1 / 4 : ℝ) (1 / 4))
    (hJ_cd : ∀ c' θ : ℝ, ContDiffOn ℝ 6 (scaleCutJ F ε q i j ν c' θ)
      (Ioo (κ_min / 2) (2 * κ_max) ×ˢ Ioo (-1 / 4 : ℝ) (1 / 4)))
    (hMk_norm : ∀ k ≤ 6, ∀ x ∈ Metric.ball p rp, ∀ q' : ℝ × ℝ,
      ‖(iteratedFDeriv ℝ k (scaleCutJ F ε q i j ν q'.2 q'.1)
          (bendScaleCLM q'.1 x)).compContinuousLinearMap (fun _ => bendScaleCLM q'.1)‖ ≤
        5 ^ k * (2 * M * √(π / b)) * rexp (-a * q'.2 ^ 2))
    (hMk_aesm : ∀ k ≤ 6, ∀ x ∈ Metric.ball p rp,
      AEStronglyMeasurable (fun q' : ℝ × ℝ =>
        (iteratedFDeriv ℝ k (scaleCutJ F ε q i j ν q'.2 q'.1)
          (bendScaleCLM q'.1 x)).compContinuousLinearMap (fun _ => bendScaleCLM q'.1))
        ((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod volume))
    {k : ℕ} (hk : k + 1 ≤ 6)
    (hcd_k : ContDiffOn ℝ k (fun x : E4 =>
      (1 / 2 : ℂ) * ∫ q' : ℝ × ℝ, scaleCutJ F ε q i j ν q'.2 q'.1 (bendScaleCLM q'.1 x)
        ∂((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod volume)) (Metric.ball p rp))
    (heq_k : ∀ x ∈ Metric.ball p rp,
      iteratedFDeriv ℝ k (fun x : E4 =>
        (1 / 2 : ℂ) * ∫ q' : ℝ × ℝ, scaleCutJ F ε q i j ν q'.2 q'.1 (bendScaleCLM q'.1 x)
          ∂((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod volume)) x =
        (1 / 2 : ℂ) • ∫ q' : ℝ × ℝ,
          (iteratedFDeriv ℝ k (scaleCutJ F ε q i j ν q'.2 q'.1)
            (bendScaleCLM q'.1 x)).compContinuousLinearMap (fun _ => bendScaleCLM q'.1)
          ∂((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod volume)) :
    let μθc : Measure (ℝ × ℝ) := (volume.restrict (Ioc (0 : ℝ) (2 * π))).prod volume
    let F_entry : E4 → ℂ := fun x =>
      (1 / 2 : ℂ) * ∫ q' : ℝ × ℝ, scaleCutJ F ε q i j ν q'.2 q'.1 (bendScaleCLM q'.1 x) ∂μθc
    let Mk : (n : ℕ) → E4 → ℝ × ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin n => E4) ℂ :=
      fun n x q' =>
        (iteratedFDeriv ℝ n (scaleCutJ F ε q i j ν q'.2 q'.1)
          (bendScaleCLM q'.1 x)).compContinuousLinearMap (fun _ => bendScaleCLM q'.1)
    ContDiffOn ℝ (k + 1) F_entry (Metric.ball p rp) ∧
    ∀ x ∈ Metric.ball p rp,
      iteratedFDeriv ℝ (k + 1) F_entry x = (1 / 2 : ℂ) • ∫ q' : ℝ × ℝ, Mk (k + 1) x q' ∂μθc := by
  set V : Set (ℝ × ℝ) := Ioo (κ_min / 2) (2 * κ_max) ×ˢ Ioo (-1 / 4 : ℝ) (1 / 4)
  have hV : IsOpen V := isOpen_Ioo.prod isOpen_Ioo
  set μθc : Measure (ℝ × ℝ) := (volume.restrict (Ioc (0 : ℝ) (2 * π))).prod volume
  let F_entry : E4 → ℂ := fun x =>
    (1 / 2 : ℂ) * ∫ q' : ℝ × ℝ, scaleCutJ F ε q i j ν q'.2 q'.1 (bendScaleCLM q'.1 x) ∂μθc
  let Mk : (n : ℕ) → E4 → ℝ × ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin n => E4) ℂ :=
    fun n x q' =>
      (iteratedFDeriv ℝ n (scaleCutJ F ε q i j ν q'.2 q'.1)
        (bendScaleCLM q'.1 x)).compContinuousLinearMap (fun _ => bendScaleCLM q'.1)
  have hMk_int : ∀ n ≤ 6, ∀ x ∈ Metric.ball p rp, Integrable (Mk n x) μθc := fun n hn x hx =>
    ((integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mul_prod
      ((integrable_exp_neg_mul_sq ha).const_mul (5 ^ n * (2 * M * √(π / b))))).mono'
      (hMk_aesm n hn x hx) (Filter.Eventually.of_forall fun q' => by
        rw [one_mul]; exact hMk_norm n hn x hx q')
  let curry := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) =>
    E4) ℂ).toContinuousLinearEquiv
  have hcurry_diff : ∀ x ∈ Metric.ball p rp,
      HasFDerivAt (iteratedFDeriv ℝ k F_entry)
        ((1 / 2 : ℝ) • curry (∫ q' : ℝ × ℝ, Mk (k + 1) x q' ∂μθc)) x := by
    intro x hx
    obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball x hx
    have hev : iteratedFDeriv ℝ k F_entry =ᶠ[𝓝 x]
        fun y => (1 / 2 : ℝ) • ∫ q' : ℝ × ℝ, Mk k y q' ∂μθc := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      rw [heq_k y hy]; ext v
      simp only [smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat]; rfl
    refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
    have hd_int := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := μθc) (s := Metric.ball x δ) (Metric.ball_mem_nhds x hδ)
      (F := fun y q' => Mk k y q') (F' := fun y q' => curry (Mk (k + 1) y q'))
      (bound := fun q' : ℝ × ℝ => 5 ^ (k + 1) * (2 * M * √(π / b)) * rexp (-a * q'.2 ^ 2))
      (by filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
          exact hMk_aesm k (Nat.le_of_succ_le hk) y (hball_sub hy))
      (hMk_int k (Nat.le_of_succ_le hk) x hx)
      (curry.continuous.comp_aestronglyMeasurable (hMk_aesm (k + 1) hk x hx))
      (Filter.Eventually.of_forall fun q' y hy => by
        simp only [curry, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          LinearIsometryEquiv.norm_map]
        exact hMk_norm (k + 1) hk y (hball_sub hy) q')
      (by simpa [one_mul] using (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mul_prod
            ((integrable_exp_neg_mul_sq ha).const_mul (5 ^ (k + 1) * (2 * M * √(π / b)))))
      (Filter.Eventually.of_forall fun q' y hy => by
        have hyb := hball_sub hy
        have hcdJ : ContDiffAt ℝ (k + 1) (scaleCutJ F ε q i j ν q'.2 q'.1) (bendScaleCLM q'.1 y) :=
          ((hJ_cd q'.2 q'.1).contDiffAt (hV.mem_nhds (hball_V y hyb q'.1))).of_le
            (by exact_mod_cast hk)
        have hdJ : HasFDerivAt (iteratedFDeriv ℝ k (scaleCutJ F ε q i j ν q'.2 q'.1))
            (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ × ℝ) ℂ
              (iteratedFDeriv ℝ (k + 1) (scaleCutJ F ε q i j ν q'.2 q'.1) (bendScaleCLM q'.1 y)))
            (bendScaleCLM q'.1 y) := by
          rw [iteratedFDeriv_succ_eq_comp_left (n := k), Function.comp_apply,
            LinearIsometryEquiv.apply_symm_apply]
          exact (hcdJ.differentiableAt_iteratedFDeriv
            (by exact_mod_cast (Nat.lt_succ_self k))).hasFDerivAt
        let compL : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℂ →L[ℝ]
            ContinuousMultilinearMap ℝ (fun _ : Fin k => E4) ℂ :=
          mkCLM
            (fun T => T.compContinuousLinearMap (fun _ => bendScaleCLM q'.1))
            (fun _ _ => by ext v; simp) (fun _ _ => by ext v; simp)
            ⟨5 ^ k, fun T => (ContinuousMultilinearMap.norm_compContinuousLinearMap_le T _).trans
              (by
              have : ∏ _ : Fin k, ‖bendScaleCLM q'.1‖ ≤ 5 ^ k := by
                simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                exact pow_le_pow_left₀ (norm_nonneg _) (opNorm_bendScaleCLM_le q'.1) _
              simpa [mul_comm] using mul_le_mul_of_nonneg_left this (norm_nonneg T))⟩
        refine (compL.hasFDerivAt.comp y (hdJ.comp y
          (bendScaleCLM q'.1).hasFDerivAt)).congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro w
        apply ContinuousMultilinearMap.ext; intro v
        dsimp only [curry, Mk, compL, ContinuousLinearMap.comp_apply, mkCLM_apply,
          ContinuousMultilinearMap.compContinuousLinearMap_apply,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          continuousMultilinearCurryLeftEquiv_apply]
        congr 1; funext m; cases m using Fin.cases <;> rfl)
    rw [ContinuousLinearEquiv.integral_comp_comm] at hd_int
    exact hd_int.const_smul (1 / 2 : ℝ)
  have heq_succ : ∀ x ∈ Metric.ball p rp,
      iteratedFDeriv ℝ (k + 1) F_entry x = (1 / 2 : ℂ) • ∫ q' : ℝ × ℝ, Mk (k + 1) x q' ∂μθc := by
    intro x hx
    rw [iteratedFDeriv_succ_eq_comp_left]
    change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E4) ℂ).symm
      (fderiv ℝ (iteratedFDeriv ℝ k F_entry) x) = _
    rw [(hcurry_diff x hx).fderiv, map_smul]
    have hs : (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E4) ℂ).symm
        (curry (∫ q' : ℝ × ℝ, Mk (k + 1) x q' ∂μθc)) = ∫ q' : ℝ × ℝ, Mk (k + 1) x q' ∂μθc :=
      LinearIsometryEquiv.symm_apply_apply _ _
    rw [hs]; ext v; simp [Complex.real_smul]
  have hcont_succ : ContinuousOn (iteratedFDeriv ℝ (k + 1) F_entry) (Metric.ball p rp) := by
    intro x hx
    refine ContinuousWithinAt.congr ?_ (fun y hy => heq_succ y hy) (heq_succ x hx)
    refine ((continuousAt_const (y := (1 / 2 : ℂ))).smul (MeasureTheory.continuousAt_of_dominated
      (bound := fun q' : ℝ × ℝ => 5 ^ (k + 1) * (2 * M * √(π / b)) * rexp (-a * q'.2 ^ 2))
      (by filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
          exact hMk_aesm (k + 1) hk y hy)
      (by filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
          exact Filter.Eventually.of_forall fun q' => hMk_norm (k + 1) hk y hy q')
      (by simpa [one_mul] using (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mul_prod
            ((integrable_exp_neg_mul_sq ha).const_mul (5 ^ (k + 1) * (2 * M * √(π / b)))))
      (Filter.Eventually.of_forall fun q' => by
        have hcJ : ContinuousAt (fun y =>
            iteratedFDeriv ℝ (k + 1) (scaleCutJ F ε q i j ν q'.2 q'.1) (bendScaleCLM q'.1 y)) x :=
          (((hJ_cd q'.2 q'.1).contDiffAt (hV.mem_nhds (hball_V x hx q'.1))).of_le
            (by exact_mod_cast hk) |>.continuousAt_iteratedFDeriv le_rfl).comp
            (bendScaleCLM q'.1).continuous.continuousAt
        let compL : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => ℝ × ℝ) ℂ →L[ℝ]
            ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => E4) ℂ :=
          mkCLM
            (fun T => T.compContinuousLinearMap (fun _ => bendScaleCLM q'.1))
            (fun _ _ => by ext v; simp) (fun _ _ => by ext v; simp)
            ⟨5 ^ (k + 1), fun T =>
              (ContinuousMultilinearMap.norm_compContinuousLinearMap_le T _).trans (by
              have : ∏ _ : Fin (k + 1), ‖bendScaleCLM q'.1‖ ≤ 5 ^ (k + 1) := by
                simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                exact pow_le_pow_left₀ (norm_nonneg _) (opNorm_bendScaleCLM_le q'.1) _
              simpa [mul_comm] using mul_le_mul_of_nonneg_left this (norm_nonneg T))⟩
        exact compL.continuous.continuousAt.comp hcJ))).continuousWithinAt
  have hcd_succ : ContDiffOn ℝ (k + 1) F_entry (Metric.ball p rp) := by
    rw [show ((k : WithTop ℕ∞) + 1) = (((k + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) by norm_cast,
      contDiffOn_iff_continuousOn_differentiableOn Metric.isOpen_ball.uniqueDiffOn]
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩
    · have hn' : n ≤ k + 1 := Nat.cast_le.1 hn
      by_cases hnk : n = k + 1
      · subst hnk
        exact hcont_succ.congr fun y hy => iteratedFDerivWithin_of_isOpen _ Metric.isOpen_ball hy
      · exact hcd_k.continuousOn_iteratedFDerivWithin (Nat.cast_le.2 (by omega))
          Metric.isOpen_ball.uniqueDiffOn
    · have hnle : n ≤ k := Nat.lt_succ_iff.1 (Nat.cast_lt.1 hn)
      by_cases hnk : n = k
      · subst hnk
        intro y hy
        have hev : iteratedFDerivWithin ℝ n F_entry (Metric.ball p rp) =ᶠ[𝓝 y]
            iteratedFDeriv ℝ n F_entry := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
          exact iteratedFDerivWithin_of_isOpen _ Metric.isOpen_ball hz
        exact ((hcurry_diff y hy).differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt
      · exact hcd_k.differentiableOn_iteratedFDerivWithin (Nat.cast_lt.2 (by omega))
          Metric.isOpen_ball.uniqueDiffOn
  exact ⟨hcd_succ, heq_succ⟩

/-- Per-entry `C^6` `E4`-derivative bound for `scatCutMatSym` at `(2π ν₀/γ₀, 2π ν₁/γ₁, 2π ν₂/γ₁)`.
-/
private lemma scaleCut_entry_derivs {F κ_min κ_max ε M a b Crad q : ℝ} (hF : 1 ≤ F)
    (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hε : 0 < ε) (hM : 0 < M) (ha : 0 < a) (hb : 0 < b)
    (hCrad : 0 < Crad) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hrad : ∀ ν : E3,
      ∫ θ in Ioc (0 : ℝ) (2 * π), ∫ c : ℝ,
        rexp (-a * c ^ 2) * (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ ≤
      Crad / √(1 + ‖ν‖ ^ 2))
    {p : E4} {rp : ℝ} (hrp : 0 < rp)
    (hball_tube : ∀ x ∈ Metric.ball p rp,
      (∀ θ : ℝ, κ_min / 2 < bendForm (x 0) (x 1) (x 2) (Real.cos θ) (Real.sin θ) ∧
        bendForm (x 0) (x 1) (x 2) (Real.cos θ) (Real.sin θ) < 2 * κ_max) ∧ |x 3| < 1 / 4)
    (i j : Fin 6) (ν : E3)
    (hHbd : ∀ (c' θ : ℝ),
      ContDiffOn ℝ 8 (cylKernelHSc F ε q i j c' θ)
        (Ioo (κ_min / 3) (3 * κ_max) ×ˢ (Ioo (-1 / 3 : ℝ) (1 / 3) ×ˢ univ)) ∧
      ∀ n ≤ 8, ∀ κ ∈ Icc (κ_min / 2) (2 * κ_max), ∀ t, |t| ≤ 1 / 4 → ∀ r' : ℝ,
        ‖iteratedFDeriv ℝ n (cylKernelHSc F ε q i j c' θ) (κ, t, r')‖ ≤
          M * rexp (-a * c' ^ 2 - b * r' ^ 2)) :
    ContDiffAt ℝ 6 (fun x : E4 =>
      scatCutMatSym F (x 0) (x 1) (x 2) (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
        (2 * π * (ν 0 / gamma0 q (x 3))) (2 * π * (ν 1 / gamma1 q (x 3)))
        (2 * π * (ν 2 / gamma1 q (x 3))) i j) p ∧
    ∀ k ≤ 6,
      ‖iteratedFDeriv ℝ k (fun x : E4 =>
        scatCutMatSym F (x 0) (x 1) (x 2) (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
          (2 * π * (ν 0 / gamma0 q (x 3))) (2 * π * (ν 1 / gamma1 q (x 3)))
          (2 * π * (ν 2 / gamma1 q (x 3))) i j) p‖ ≤
        (5 ^ 6 * (M * √(π / b)) * Crad) / √(1 + ‖ν‖ ^ 2) := by
  set V : Set (ℝ × ℝ) := Ioo (κ_min / 2) (2 * κ_max) ×ˢ Ioo (-1 / 4 : ℝ) (1 / 4)
  have hV : IsOpen V := isOpen_Ioo.prod isOpen_Ioo
  have hJ_all := fun c' θ =>
    scaleCut_r_integral_derivs hκmin hκle hb i j ν c' θ (hHbd c' θ).1 (hHbd c' θ).2
  set μθc : Measure (ℝ × ℝ) := (volume.restrict (Ioc (0 : ℝ) (2 * π))).prod volume
  let F_entry : E4 → ℂ := fun x =>
    (1 / 2 : ℂ) * ∫ q' : ℝ × ℝ, scaleCutJ F ε q i j ν q'.2 q'.1 (bendScaleCLM q'.1 x) ∂μθc
  let Mk : (k : ℕ) → E4 → ℝ × ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin k => E4) ℂ :=
    fun k x q' =>
      (iteratedFDeriv ℝ k (scaleCutJ F ε q i j ν q'.2 q'.1)
        (bendScaleCLM q'.1 x)).compContinuousLinearMap
        (fun _ => bendScaleCLM q'.1)
  have hball_V : ∀ x ∈ Metric.ball p rp, ∀ θ : ℝ, bendScaleCLM θ x ∈ V := fun x hx θ => by
    have ht := hball_tube x hx
    refine ⟨ht.1 θ, ?_⟩
    simpa [bendScaleCLM_apply, neg_div] using abs_lt.1 ht.2
  have hMk_norm : ∀ k ≤ 6, ∀ x ∈ Metric.ball p rp, ∀ q' : ℝ × ℝ,
      ‖Mk k x q'‖ ≤ 5 ^ k * (2 * M * √(π / b)) * rexp (-a * q'.2 ^ 2) /
        (1 + (2 * π * (q'.2 * ν 0 + ν 1 * Real.cos q'.1 + ν 2 * Real.sin q'.1)) ^ 2) := by
    intro k hk x hx q'
    dsimp only [Mk]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hpr : ∏ _ : Fin k, ‖bendScaleCLM q'.1‖ ≤ 5 ^ k := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg _) (opNorm_bendScaleCLM_le q'.1) _
    have hJbd := (hJ_all q'.2 q'.1).2 k hk (bendScaleCLM q'.1 x) (hball_V x hx q'.1)
    calc ‖iteratedFDeriv ℝ k (scaleCutJ F ε q i j ν q'.2 q'.1) (bendScaleCLM q'.1 x)‖ *
          ∏ _ : Fin k, ‖bendScaleCLM q'.1‖
        ≤ ((2 * M * √(π / b)) * rexp (-a * q'.2 ^ 2) /
            (1 + (2 * π * (q'.2 * ν 0 + ν 1 * Real.cos q'.1 + ν 2 * Real.sin q'.1)) ^ 2)) *
            5 ^ k := by gcongr
      _ = _ := by ring
  have hcont0 : ∀ x ∈ Metric.ball p rp,
      Continuous (fun q' : ℝ × ℝ => scaleCutJ F ε q i j ν q'.2 q'.1 (bendScaleCLM q'.1 x)) :=
    fun x hx => scaleCut_J_continuous hF hκmin hκle hε hM ha hb i j ν x (hball_tube x hx) hHbd
  have hMk_aesm : ∀ k ≤ 6, ∀ x ∈ Metric.ball p rp, AEStronglyMeasurable (Mk k x) μθc :=
    scaleCut_Mk_aestronglyMeasurable i j ν hball_V (fun c' θ => (hJ_all c' θ).1) hcont0
  have hden_ge : ∀ q' : ℝ × ℝ,
      (1 : ℝ) ≤ 1 + (2 * π * (q'.2 * ν 0 + ν 1 * Real.cos q'.1 + ν 2 * Real.sin q'.1)) ^ 2 :=
    fun q' => by linarith [sq_nonneg (2 * π * (q'.2 * ν 0 + ν 1 * Real.cos q'.1 + ν 2 *
      Real.sin q'.1))]
  have hMk_dom : ∀ k ≤ 6, ∀ x ∈ Metric.ball p rp, ∀ q' : ℝ × ℝ,
      ‖Mk k x q'‖ ≤ 5 ^ k * (2 * M * √(π / b)) * rexp (-a * q'.2 ^ 2) :=
    fun k hk x hx q' => (hMk_norm k hk x hx q').trans (div_le_self (by positivity) (hden_ge q'))
  have hF_eq_ball : ∀ x ∈ Metric.ball p rp,
      scatCutMatSym F (x 0) (x 1) (x 2) (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
        (2 * π * (ν 0 / gamma0 q (x 3))) (2 * π * (ν 1 / gamma1 q (x 3)))
        (2 * π * (ν 2 / gamma1 q (x 3))) i j = F_entry x := by
    intro x hx
    have ht := hball_tube x hx
    have hcyl := scaleCutMatSym_eq_cyl_integral hF (by positivity : 0 < κ_min / 2) hε hq0 hq1
      ht.2.le (fun θ => ⟨(ht.1 θ).1.le, (ht.1 θ).2.le⟩) i j ν
    rw [hcyl]; dsimp only [F_entry]; congr 1
    have hJ_int_prod : Integrable (fun q' : ℝ × ℝ =>
        scaleCutJ F ε q i j ν q'.2 q'.1 (bendScaleCLM q'.1 x)) μθc := by
      have hdom : Integrable (fun q' : ℝ × ℝ => (2 * M * √(π / b)) * rexp (-a * q'.2 ^ 2)) μθc := by
        simpa [one_mul] using (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mul_prod
          ((integrable_exp_neg_mul_sq ha).const_mul (2 * M * √(π / b)))
      refine hdom.mono' (hcont0 x hx).aestronglyMeasurable (Filter.Eventually.of_forall fun q' =>
        ?_)
      have h := hMk_dom 0 (by omega) x hx q'
      have h0 : ‖scaleCutJ F ε q i j ν q'.2 q'.1 (bendScaleCLM q'.1 x)‖ = ‖Mk 0 x q'‖ := by
        dsimp only [Mk]; rw [norm_compCLM_zero, iteratedFDeriv_zero_apply]
      rw [h0]; simpa [pow_zero] using h
    exact (integral_prod _ hJ_int_prod).symm
  have hMk_int : ∀ k ≤ 6, ∀ x ∈ Metric.ball p rp, Integrable (Mk k x) μθc := fun k hk x hx =>
    ((integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mul_prod
      ((integrable_exp_neg_mul_sq ha).const_mul (5 ^ k * (2 * M * √(π / b))))).mono'
      (hMk_aesm k hk x hx) (Filter.Eventually.of_forall fun q' => by
        simpa [one_mul] using hMk_dom k hk x hx q')
  have hF_iter : ∀ (k : ℕ), k ≤ 6 →
      ContDiffOn ℝ k F_entry (Metric.ball p rp) ∧
      ∀ x ∈ Metric.ball p rp,
        iteratedFDeriv ℝ k F_entry x = (1 / 2 : ℂ) • ∫ q' : ℝ × ℝ, Mk k x q' ∂μθc := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨?_, fun x hx => ?_⟩
      · rw [Nat.cast_zero, contDiffOn_zero]
        intro x hx
        refine (continuousAt_const.mul (MeasureTheory.continuousAt_of_dominated
          (bound := fun q' : ℝ × ℝ => (2 * M * √(π / b)) * rexp (-a * q'.2 ^ 2))
          (by filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
              exact (hcont0 y hy).aestronglyMeasurable)
          (by filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
              exact Filter.Eventually.of_forall fun q' => by
                have h := hMk_dom 0 (by omega) y hy q'
                have h0 : ‖scaleCutJ F ε q i j ν q'.2 q'.1 (bendScaleCLM q'.1 y)‖ = ‖Mk 0 y q'‖ :=
                  by
                  dsimp only [Mk]; rw [norm_compCLM_zero, iteratedFDeriv_zero_apply]
                change ‖scaleCutJ F ε q i j ν q'.2 q'.1 (bendScaleCLM q'.1 y)‖ ≤ _
                rw [h0]; simpa [pow_zero] using h)
          (by simpa [one_mul] using (integrableOn_const (C :=
            (1 : ℝ)) measure_Ioc_lt_top.ne).mul_prod
                ((integrable_exp_neg_mul_sq ha).const_mul (2 * M * √(π / b))))
          (Filter.Eventually.of_forall fun q' =>
            ((hJ_all q'.2 q'.1).1.continuousOn.continuousAt (hV.mem_nhds (hball_V x hx q'.1))).comp
              (bendScaleCLM q'.1).continuous.continuousAt))).continuousWithinAt
      · ext v
        rw [iteratedFDeriv_zero_apply]
        let ev0 : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E4) ℂ →L[ℝ] ℂ :=
          mkCLM (fun T => T v) (fun _ _ => rfl) (fun _ _ => rfl) ⟨1, fun T => by simp⟩
        change (1 / 2 : ℂ) * ∫ q' : ℝ × ℝ,
          scaleCutJ F ε q i j ν q'.2 q'.1 (bendScaleCLM q'.1 x) ∂μθc =
          (1 / 2 : ℂ) * ev0 (∫ q' : ℝ × ℝ, Mk 0 x q' ∂μθc)
        congr 1
        rw [← ev0.integral_comp_comm (hMk_int 0 (by omega) x hx)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun q' => ?_)
        simp [ev0, Mk, iteratedFDeriv_zero_apply]
    | succ k ih =>
      obtain ⟨hcd_k, heq_k⟩ := ih (Nat.le_of_succ_le hk)
      exact scaleCut_entry_iter_step ha i j ν hball_V (fun c' θ => (hJ_all c' θ).1)
        hMk_dom hMk_aesm hk hcd_k heq_k
  have hev_entry : (fun x : E4 =>
      scatCutMatSym F (x 0) (x 1) (x 2) (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
        (2 * π * (ν 0 / gamma0 q (x 3))) (2 * π * (ν 1 / gamma1 q (x 3)))
        (2 * π * (ν 2 / gamma1 q (x 3))) i j) =ᶠ[𝓝 p] F_entry := by
    filter_upwards [Metric.ball_mem_nhds p hrp] with x hx; exact hF_eq_ball x hx
  refine ⟨((hF_iter 6 le_rfl).1.contDiffAt (Metric.ball_mem_nhds p hrp)).congr_of_eventuallyEq
    hev_entry, fun k hk => ?_⟩
  rw [(hev_entry.iteratedFDeriv ℝ k).eq_of_nhds, (hF_iter k hk).2 p (Metric.mem_ball_self hrp),
    norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have hdom_rad : Integrable (fun q' : ℝ × ℝ =>
      5 ^ k * (2 * M * √(π / b)) *
        (rexp (-a * q'.2 ^ 2) *
          (1 + (2 * π * (q'.2 * ν 0 + ν 1 * Real.cos q'.1 + ν 2 * Real.sin q'.1)) ^ 2)⁻¹)) μθc :=
    ((integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mul_prod
      ((integrable_exp_neg_mul_sq ha).const_mul (5 ^ k * (2 * M * √(π / b))))).mono'
      (by fun_prop) (Filter.Eventually.of_forall fun q' => by
        rw [Real.norm_of_nonneg (by positivity), one_mul]
        have h1 : (1 + (2 * π * (q'.2 * ν 0 + ν 1 * Real.cos q'.1 + ν 2 * Real.sin q'.1)) ^ 2)⁻¹ ≤
          1 :=
          inv_le_one_of_one_le₀ (hden_ge q')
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
              (1 + (2 * π * (q'.2 * ν 0 + ν 1 * Real.cos q'.1 + ν 2 *
                Real.sin q'.1)) ^ 2)⁻¹) ∂μθc :=
          integral_mono (hMk_int k hk p (Metric.mem_ball_self hrp)).norm hdom_rad fun q' => by
            simpa [div_eq_mul_inv, mul_assoc] using hMk_norm k hk p (Metric.mem_ball_self hrp) q'
      _ = 5 ^ k * (2 * M * √(π / b)) * ∫ q' : ℝ × ℝ,
            rexp (-a * q'.2 ^ 2) *
              (1 + (2 * π * (q'.2 * ν 0 + ν 1 * Real.cos q'.1 + ν 2 * Real.sin q'.1)) ^ 2)⁻¹ ∂μθc :=
          integral_const_mul _ _
      _ = _ := by
          congr 1
          exact integral_prod _ (by
            simpa [one_mul] using ((integrableOn_const (C :=
              (1 : ℝ)) measure_Ioc_lt_top.ne).mul_prod
              (integrable_exp_neg_mul_sq ha)).mono' (by
                fun_prop) (Filter.Eventually.of_forall fun q' => by
                rw [Real.norm_of_nonneg (by positivity), one_mul, neg_mul]
                exact mul_le_of_le_one_right (Real.exp_pos _).le (inv_le_one_of_one_le₀
                  (hden_ge q'))))
  have h5pow : (5 : ℝ) ^ k ≤ 5 ^ 6 := pow_le_pow_right₀ (by norm_num) hk
  calc (1 / 2 : ℝ) * ‖∫ q' : ℝ × ℝ, Mk k p q' ∂μθc‖
      ≤ (1 / 2 : ℝ) * (5 ^ k * (2 * M * √(π / b)) * (Crad / √(1 + ‖ν‖ ^ 2))) := by
        gcongr; exact hnorm_le.trans (mul_le_mul_of_nonneg_left (hrad ν) (by positivity))
    _ = 5 ^ k * (M * √(π / b)) * Crad / √(1 + ‖ν‖ ^ 2) := by ring
    _ ≤ (5 ^ 6 * (M * √(π / b)) * Crad) / √(1 + ‖ν‖ ^ 2) := by gcongr

/-- **Main `C^6` joint `(α, t) ∈ E4` derivative bound for `scaleCutSymCLM`**:
uniform over `q ∈ [0, 1]`, `α` in the open bend tube `κ_min/2 < bendForm α θ < 2 κ_max`,
`|t| < 1/4`, and all `ν ∈ E3`,
`‖iteratedFDeriv ℝ k (fun p : E4 => scaleCutSymCLM F q (p 0) (p 1) (p 2) (p 3) ε ν) p‖ ≤ C₆ / √(1 +
  ‖ν‖²)`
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
        simp [bendScaleCLM_apply, bendForm]; ring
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
  have hentry : ∀ i j : Fin 6,
      ContDiffAt ℝ 6 (fun x : E4 =>
        scatCutMatSym F (x 0) (x 1) (x 2) (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
          (2 * π * (ν 0 / gamma0 q (x 3))) (2 * π * (ν 1 / gamma1 q (x 3)))
          (2 * π * (ν 2 / gamma1 q (x 3))) i j) p ∧
      ∀ k ≤ 6,
        ‖iteratedFDeriv ℝ k (fun x : E4 =>
          scatCutMatSym F (x 0) (x 1) (x 2) (chiScaleRadius F) (chiScale F) (fun μ =>
            psiCut ε μ ^ 2)
            (2 * π * (ν 0 / gamma0 q (x 3))) (2 * π * (ν 1 / gamma1 q (x 3)))
            (2 * π * (ν 2 / gamma1 q (x 3))) i j) p‖ ≤
          C_entry / √(1 + ‖ν‖ ^ 2) := fun i j =>
    scaleCut_entry_derivs hF hκmin hκle hε hM ha hb hCrad hq0 hq1 hrad hrp hball_tube i j ν
      (fun c' θ => hHbd hq0 hq1 i j c' θ)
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
  have hiter_sum : ∀ (S : Finset (Fin 6)) (g : Fin 6 → E4 → (S6 →L[ℂ] S6)),
      (∀ x ∈ S, ContDiffAt ℝ k (g x) p) →
      iteratedFDeriv ℝ k (fun y => ∑ x ∈ S, g x y) p = ∑ x ∈ S, iteratedFDeriv ℝ k (g x) p := by
    intro S g hg
    induction S using Finset.induction_on with
    | empty =>
        cases k with
        | zero => ext; simp
        | succ n => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
    | insert x s hx ih =>
        have h1 := hg x (Finset.mem_insert_self x s)
        have h2 : ContDiffAt ℝ k (fun y : E4 => ∑ z ∈ s, g z y) p :=
          ContDiffAt.sum fun z hz => hg z (Finset.mem_insert_of_mem hz)
        have heq : (fun y : E4 => ∑ z ∈ insert x s, g z y) =
            g x + (fun y : E4 => ∑ z ∈ s, g z y) :=
          funext fun y => Finset.sum_insert (f := fun z => g z y) hx
        rw [heq, iteratedFDeriv_add_apply h1 h2, Finset.sum_insert hx,
          ih fun z hz => hg z (Finset.mem_insert_of_mem hz)]
  let rowFn : Fin 6 → E4 → (S6 →L[ℂ] S6) := fun i y => ∑ j : Fin 6,
    scatCutMatSym F (y 0) (y 1) (y 2) (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
      (2 * π * (ν 0 / gamma0 q (y 3))) (2 * π * (ν 1 / gamma1 q (y 3)))
      (2 * π * (ν 2 / gamma1 q (y 3))) i j • matUnitCLM i j
  have hrow_cd : ∀ i : Fin 6, ContDiffAt ℝ k (rowFn i) p :=
    fun i => ContDiffAt.sum fun j _ =>
      ((hentry i j).1.of_le (Nat.cast_le.2 hk)).smul contDiffAt_const
  have houter : iteratedFDeriv ℝ k (fun y => ∑ i : Fin 6, rowFn i y) p =
      ∑ i : Fin 6, iteratedFDeriv ℝ k (rowFn i) p :=
    hiter_sum Finset.univ rowFn fun i _ => hrow_cd i
  rw [houter]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i : Fin 6, ‖iteratedFDeriv ℝ k (fun y : E4 => ∑ j : Fin 6,
        scatCutMatSym F (y 0) (y 1) (y 2) (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
          (2 * π * (ν 0 / gamma0 q (y 3))) (2 * π * (ν 1 / gamma1 q (y 3)))
          (2 * π * (ν 2 / gamma1 q (y 3))) i j • matUnitCLM i j) p‖
      ≤ ∑ _i : Fin 6, (6 * (C_entry / √(1 + ‖ν‖ ^ 2))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hinner := hiter_sum (Finset.univ : Finset (Fin 6))
          (fun (j : Fin 6) (y : E4) =>
            scatCutMatSym F (y 0) (y 1) (y 2) (chiScaleRadius F) (chiScale F) (fun μ =>
              psiCut ε μ ^ 2)
              (2 * π * (ν 0 / gamma0 q (y 3))) (2 * π * (ν 1 / gamma1 q (y 3)))
              (2 * π * (ν 2 / gamma1 q (y 3))) i j • matUnitCLM i j)
          (fun j _ => ((hentry i j).1.of_le (Nat.cast_le.2 hk)).smul contDiffAt_const)
        rw [hinner]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j : Fin 6, ‖iteratedFDeriv ℝ k (fun y => _ • matUnitCLM i j) p‖
            ≤ ∑ _j : Fin 6, (C_entry / √(1 + ‖ν‖ ^ 2)) := by
              refine Finset.sum_le_sum fun j _ => ?_
              let hclm : ℂ →L[ℝ] (S6 →L[ℂ] S6) :=
                (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (matUnitCLM i j)).restrictScalars ℝ
              have hcomp : (fun y : E4 =>
                  scatCutMatSym F (y 0) (y 1) (y 2) (chiScaleRadius F) (chiScale F)
                    (fun μ => psiCut ε μ ^ 2) (2 * π * (ν 0 / gamma0 q (y 3)))
                    (2 * π * (ν 1 / gamma1 q (y 3))) (2 * π * (ν 2 / gamma1 q (y 3))) i j •
                    matUnitCLM i j) =
                  hclm ∘ (fun y : E4 =>
                    scatCutMatSym F (y 0) (y 1) (y 2) (chiScaleRadius F) (chiScale F)
                      (fun μ => psiCut ε μ ^ 2) (2 * π * (ν 0 / gamma0 q (y 3)))
                      (2 * π * (ν 1 / gamma1 q (y 3))) (2 * π * (ν 2 / gamma1 q (y 3))) i j) := by
                ext y v m; rfl
              rw [hcomp, hclm.iteratedFDeriv_comp_left ((hentry i j).1.of_le (Nat.cast_le.2 hk))
                le_rfl]
              have hnorm_clm : ‖hclm‖ ≤ 1 := by
                refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
                change ‖z • matUnitCLM i j‖ ≤ 1 * ‖z‖
                rw [norm_smul, one_mul]
                exact mul_le_of_le_one_right (norm_nonneg z) (opNorm_matUnitCLM_le i j)
              exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le hclm _).trans
                ((mul_le_mul hnorm_clm ((hentry i j).2 k hk) (norm_nonneg _) zero_le_one).trans
                  (by rw [one_mul]))
          _ = 6 * (C_entry / √(1 + ‖ν‖ ^ 2)) := by simp
    _ = C₆ / √(1 + ‖ν‖ ^ 2) := by simp [C₆]; ring

end ScaleBendDerivs

end MathlibExt.Analysis.Scattering.ScatScaleBendDeriv3D
