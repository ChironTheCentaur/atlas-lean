/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellXRayRigidity3D

/-!
# Curved-Metric 3D Herglotz Joint Scalar + 1-Form Doppler & Moving-Medium X-Ray Rigidity

Proves **arbitrary-amplitude (non-near-flat) 3D curved-metric joint scalar + 1-form Doppler X-ray
rigidity** and **nonlinear moving-medium acoustic–Doppler travel-time rigidity**—both globally on
`(B_R, g₀ = n(‖x‖)² |dx|²) ⊂ ℝ³` and locally on any outer shell `Metric.closedBall 0 R \
Metric.ball 0 r₀` (`0 < r₀ < R`)—for every `C²` simple Herglotz radial refractive index `n`:

1. **Conformal slowness tensor & nonlinear moving-medium length** (`conformalSym2Tensor`,
   `movingMediumLen`, `dopplerXRay`, `sym2TensorXRayIntegral_conformal`,
   `movingMediumLen_eq_randersLen`, `geodesicXRayIntegral_reverse`, `dopplerXRay_reverse`):
   a scalar slowness perturbation `f` and drift 1-form `A` generate the nonlinear asymmetric
   moving-medium travel-time functional
   `L_ε(γ) = ∫₀¹ (√(n(‖γ‖)² ‖γ'‖² + 2 ε n(‖γ‖)² f(γ) ‖γ'‖²) + ε ⟨A(γ), γ'⟩) dt`
   (`= randersLen n (conformalSym2Tensor n f) A ε γ γ'`). Reversing an admissible `C¹` curve
   leaves `I₀ f` invariant (even) and negates `I₁ A` (odd).
2. **Unconditional exact first variation along any continuous-composition `C¹` curve**
   (`hasDerivAt_movingMediumLen_zero`): works in any real Hilbert space `V` with NO non-vanishing
   speed hypothesis (`γ' t ≠ 0`), NO origin-avoidance hypothesis, and requiring continuity of
   `f ∘ γ` and `A ∘ γ` ONLY along the curve (so it applies simultaneously to global and
   outer-shell fields unrestricted inside `Metric.ball 0 r₀`).
3. **Exact forward gauge kernel (sharpness converses)** (`doppler_gauge_kernel_zero`,
   `outerShell_doppler_gauge_kernel_zero`): every boundary-vanishing pure-potential drift
   `(0, ∇φ)` (`φ|_{S²_R} = 0`) produces identically zero Doppler integral AND stationary nonlinear
   moving-medium length `HasDerivAt (fun ε => movingMediumLen n 0 (∇φ) ε c.γ c.γ') 0 0` along
   every interior admissible curve (global or outer-shell).
4. **Global 3D curved-metric joint Doppler & moving-medium rigidity**
   (`curved_herglotz_joint_doppler_xray_rigidity_3D`,
   `curved_herglotz_nonlinear_movingMedium_rigidity_3D`,
   `curved_herglotz_joint_doppler_difference_rigidity_3D`): stationary moving-medium travel time
   (or `I₀ f + I₁ A = 0`) along all directed minimizing curves in `(B_R, g₀)` forces `f ≡ 0`
   uniquely on `Metric.closedBall 0 R` (zero scalar gauge!), `A = ∇φ` on `Metric.ball 0 R` with
   `φ|_{S²_R} = 0`, and `curl A = 0` on `Metric.closedBall 0 R`.
5. **Local outer-shell 3D curved-metric joint Doppler & moving-medium rigidity + interior cloaking
   converse** (`curved_herglotz_outerShell_joint_doppler_xray_rigidity_3D`,
   `curved_herglotz_outerShell_nonlinear_movingMedium_rigidity_3D`,
   `outerShell_movingMedium_cloaking_converse`): from outer-shell minimizing rays avoiding
   `Metric.closedBall 0 r₀` ONLY, `f` (continuous only on `Metric.closedBall 0 R \ Metric.ball 0
   r₀`, arbitrary inside `Metric.ball 0 r₀`) vanishes on `Metric.closedBall 0 R \ Metric.ball 0 r₀`
   and `A = ∇φ` on `Metric.ball 0 R \ Metric.closedBall 0 r₀` for the strictly causal radial-tail
   potential `φ|_{S²_R} = 0` (`curl A = 0` on the closed outer shell), while any `(f, A)` supported
   inside `Metric.ball 0 r₀` is identically invisible for every `ε ∈ ℝ`.
6. **Strongly curved arbitrary-amplitude witnesses**
   (`quadIndex_nonlinear_movingMedium_rigidity_3D_example`,
   `quadIndex_outerShell_nonlinear_movingMedium_rigidity_3D_example`): concrete instantiations on
   `n(r) = 1 + 10 r²` (`quadIndex 1 10`) on `B_1 ⊂ ℝ³` and `{1/2 ≤ ‖x‖ ≤ 1} ⊂ ℝ³`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CurvedHerglotzJointDopplerXRayRigidity3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzLinearizedRandersRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellXRayRigidity3D

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ## Section 1: Conformal Slowness Tensor, Doppler X-Ray & Moving-Medium Length -/

omit [CompleteSpace V] in
/-- Conformal symmetric 2-tensor `x ↦ (n(‖x‖)² f(x)) ⟨·, ·⟩` corresponding to a relative scalar
slowness perturbation `f` of the background metric `g₀ = n(‖x‖)² |dx|²`. -/
def conformalSym2Tensor (n : ℝ → ℝ) (f : V → ℝ) (x : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  (n ‖x‖ ^ 2 * f x) • innerSL ℝ

omit [CompleteSpace V] in
@[simp]
theorem conformalSym2Tensor_apply (n : ℝ → ℝ) (f : V → ℝ) (x u w : V) :
    conformalSym2Tensor n f x u w = n ‖x‖ ^ 2 * f x * inner ℝ u w := by
  simp only [conformalSym2Tensor, smul_apply, smul_eq_mul]
  rw [innerSL_apply_apply]

omit [CompleteSpace V] in
/-- **Evenness of the scalar geodesic X-ray integral:** `I₀ f(c_rev) = I₀ f(c)`. -/
theorem geodesicXRayIntegral_reverse {n : ℝ → ℝ} {R : ℝ} {x y : V}
    (f : V → ℝ) (c : AdmissibleRadialCurve R x y) :
    geodesicXRayIntegral n f (reverseCurve c).γ (reverseCurve c).γ' =
      geodesicXRayIntegral n f c.γ c.γ' := by
  dsimp only [geodesicXRayIntegral, reverseCurve]
  have hcongr : ∫ t in (0 : ℝ)..1,
        f (c.γ (1 - t)) * n ‖c.γ (1 - t)‖ * ‖-c.γ' (1 - t)‖ =
      ∫ t in (0 : ℝ)..1, (fun s => f (c.γ s) * n ‖c.γ s‖ * ‖c.γ' s‖) (1 - t) :=
    intervalIntegral.integral_congr fun t _ => by rw [norm_neg]
  rw [hcongr, intervalIntegral.integral_comp_sub_left
    (fun s => f (c.γ s) * n ‖c.γ s‖ * ‖c.γ' s‖) 1]
  simp only [sub_self, sub_zero]

omit [CompleteSpace V] in
/-- The symmetric 2-tensor X-ray integral of the conformal perturbation `conformalSym2Tensor n f`
equals the scalar geodesic X-ray integral `I₀ f` along every admissible `C¹` curve (without any
non-vanishing speed hypothesis). -/
theorem sym2TensorXRayIntegral_conformal {n : ℝ → ℝ} {R : ℝ} {x y : V}
    (f : V → ℝ) (hn_pos : ∀ r ∈ Icc 0 R, 0 < n r) (c : AdmissibleRadialCurve R x y) :
    sym2TensorXRayIntegral n (conformalSym2Tensor n f) c.γ c.γ' =
      geodesicXRayIntegral n f c.γ c.γ' := by
  dsimp only [sym2TensorXRayIntegral, geodesicXRayIntegral]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hn0 : n ‖c.γ t‖ ≠ 0 := (hn_pos ‖c.γ t‖ ⟨norm_nonneg _, c.in_ball t ht⟩).ne'
  rw [conformalSym2Tensor_apply, real_inner_self_eq_norm_sq]
  by_cases hv : ‖c.γ' t‖ = 0
  · simp [hv]
  · field_simp [hn0, hv]

omit [CompleteSpace V] in
/-- Joint scalar + 1-form Doppler geodesic X-ray transform
`I_D(f, A)(γ) = I₀ f(γ) + I₁ A(γ) = ∫₀¹ (f(γ t) n(‖γ t‖) ‖γ' t‖ + ⟨A(γ t), γ' t⟩) dt`. -/
def dopplerXRay (n : ℝ → ℝ) (f : V → ℝ) (A : V → V) (γ γ' : ℝ → V) : ℝ :=
  geodesicXRayIntegral n f γ γ' + oneFormXRayIntegral A γ γ'

omit [CompleteSpace V] in
/-- Under orientation reversal, the joint Doppler transform splits into even (`I₀`) minus odd
(`I₁`): `I_D(f, A)(c_rev) = I₀ f(c) - I₁ A(c)`. -/
theorem dopplerXRay_reverse {n : ℝ → ℝ} {R : ℝ} {x y : V}
    (f : V → ℝ) (A : V → V) (c : AdmissibleRadialCurve R x y) :
    dopplerXRay n f A (reverseCurve c).γ (reverseCurve c).γ' =
      geodesicXRayIntegral n f c.γ c.γ' - oneFormXRayIntegral A c.γ c.γ' := by
  dsimp only [dopplerXRay]
  rw [geodesicXRayIntegral_reverse, oneFormXRayIntegral_reverse, sub_eq_add_neg]

omit [CompleteSpace V] in
/-- The joint Doppler transform equals the linearized Randers–Finsler transform of the conformal
slowness tensor `(conformalSym2Tensor n f, A)`. -/
theorem dopplerXRay_eq_randersLinearizedXRay {n : ℝ → ℝ} {R : ℝ} {x y : V}
    (f : V → ℝ) (A : V → V) (hn_pos : ∀ r ∈ Icc 0 R, 0 < n r)
    (c : AdmissibleRadialCurve R x y) :
    dopplerXRay n f A c.γ c.γ' =
      randersLinearizedXRay n (conformalSym2Tensor n f) A c.γ c.γ' := by
  dsimp only [dopplerXRay, randersLinearizedXRay]
  rw [sym2TensorXRayIntegral_conformal f hn_pos c]

omit [CompleteSpace V] in
/-- Nonlinear asymmetric moving-medium acoustic–Doppler travel-time functional
`L_ε(γ) = ∫₀¹ (√(n(‖γ‖)² ‖γ'‖² + 2 ε n(‖γ‖)² f(γ) ‖γ'‖²) + ε ⟨A(γ), γ'⟩) dt`
for a 1-parameter slowness perturbation `n_ε = n √(1 + 2 ε f)` and ambient flow covector `ε A`. -/
def movingMediumLen (n : ℝ → ℝ) (f : V → ℝ) (A : V → V) (ε : ℝ)
    (γ γ' : ℝ → V) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    (√(n ‖γ t‖ ^ 2 * ‖γ' t‖ ^ 2 + 2 * ε * (n ‖γ t‖ ^ 2 * f (γ t)) * ‖γ' t‖ ^ 2) +
      ε * inner ℝ (A (γ t)) (γ' t))

omit [CompleteSpace V] in
/-- `movingMediumLen n f A ε` is identically the nonlinear Randers–Finsler length of the conformal
perturbation `(conformalSym2Tensor n f, A)`. -/
theorem movingMediumLen_eq_randersLen (n : ℝ → ℝ) (f : V → ℝ) (A : V → V) (ε : ℝ)
    (γ γ' : ℝ → V) :
    movingMediumLen n f A ε γ γ' =
      randersLen n (conformalSym2Tensor n f) A ε γ γ' := by
  dsimp only [movingMediumLen, randersLen]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [conformalSym2Tensor_apply, real_inner_self_eq_norm_sq]
  ring_nf

omit [CompleteSpace V] in
/-- At `ε = 0`, the moving-medium travel time reduces to the background Riemannian length. -/
theorem movingMediumLen_zero {n : ℝ → ℝ} {R : ℝ} {x y : V}
    (f : V → ℝ) (A : V → V) (hnn : ∀ r ∈ Icc 0 R, 0 ≤ n r)
    (c : AdmissibleRadialCurve R x y) :
    movingMediumLen n f A 0 c.γ c.γ' = radialLen n c.γ c.γ' := by
  rw [movingMediumLen_eq_randersLen]
  exact randersLen_zero (conformalSym2Tensor n f) A hnn c

omit [CompleteSpace V] in
/-- Reversing a curve negates the moving-medium flow drift `A ↦ -A` while preserving the slowness
perturbation `f`. -/
theorem movingMediumLen_reverse {n : ℝ → ℝ} {R : ℝ} {x y : V}
    (f : V → ℝ) (A : V → V) (ε : ℝ) (c : AdmissibleRadialCurve R x y) :
    movingMediumLen n f A ε (reverseCurve c).γ (reverseCurve c).γ' =
      movingMediumLen n f (fun z => -A z) ε c.γ c.γ' := by
  rw [movingMediumLen_eq_randersLen, movingMediumLen_eq_randersLen]
  exact randersLen_reverse (conformalSym2Tensor n f) A ε c

/-! ## Section 2: Unconditional Exact First Variation (Global & Outer-Shell) -/

omit [CompleteSpace V] in
/-- **Unconditional exact first variation of the nonlinear moving-medium travel time:**
in ANY real Hilbert space `V`, for any continuous nonnegative radial index `n` on `[0, R]`, any
admissible `C¹` curve `c`, and any `(f, A)` whose compositions `f ∘ c.γ` and `A ∘ c.γ` are
continuous on `[0, 1]` (so `f` and `A` need NOT even be continuous outside the image of `c`, and
NO non-vanishing speed `c.γ' t ≠ 0` or origin-avoidance hypothesis is required!),
`ε ↦ movingMediumLen n f A ε c.γ c.γ'` has exact derivative `dopplerXRay n f A c.γ c.γ'` at
`ε = 0`. -/
theorem hasDerivAt_movingMediumLen_zero {n : ℝ → ℝ} {R : ℝ} {x y : V}
    {f : V → ℝ} {A : V → V}
    (hn_c : ContinuousOn n (Icc 0 R)) (hn_nn : ∀ r ∈ Icc 0 R, 0 ≤ n r)
    (c : AdmissibleRadialCurve R x y)
    (hfγ : ContinuousOn (fun t => f (c.γ t)) (Icc 0 1))
    (hAγ : ContinuousOn (fun t => A (c.γ t)) (Icc 0 1)) :
    HasDerivAt (fun ε : ℝ => movingMediumLen n f A ε c.γ c.γ')
      (dopplerXRay n f A c.γ c.γ') 0 := by
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hnγ_c : ContinuousOn (fun t => n ‖c.γ t‖) (Icc 0 1) :=
    hn_c.comp hγ_c.norm fun t ht => ⟨norm_nonneg _, c.in_ball t ht⟩
  have hspd_c : ContinuousOn (fun t => n ‖c.γ t‖ * ‖c.γ' t‖) (Icc 0 1) :=
    hnγ_c.mul c.cont_deriv.norm
  have hA_in_c : ContinuousOn (fun t => inner ℝ (A (c.γ t)) (c.γ' t)) (Icc 0 1) :=
    ContinuousOn.inner (𝕜 := ℝ) hAγ c.cont_deriv
  obtain ⟨Mf0, hMf0⟩ := isCompact_Icc.exists_bound_of_continuousOn hfγ
  let Mf : ℝ := max Mf0 0 + 1
  have hMf_pos : 0 < Mf := by dsimp only [Mf]; linarith [le_max_right Mf0 0]
  have hf_bd : ∀ t ∈ Icc (0 : ℝ) 1, |f (c.γ t)| ≤ Mf := fun t ht => by
    have h1 := hMf0 t ht
    rw [Real.norm_eq_abs] at h1
    dsimp only [Mf]
    linarith [le_max_left Mf0 0, le_max_right Mf0 0]
  let δ : ℝ := 1 / (4 * Mf)
  have hδ_pos : 0 < δ := by positivity
  -- Factor `movingMediumLen` cleanly as `∫ n‖γ‖ ‖γ'‖ √(1 + 2ε f(γ)) + ε ⟨A(γ), γ'⟩`!
  let F : ℝ → ℝ → ℝ := fun ε t =>
    n ‖c.γ t‖ * ‖c.γ' t‖ * √(1 + 2 * ε * f (c.γ t)) + ε * inner ℝ (A (c.γ t)) (c.γ' t)
  let F' : ℝ → ℝ → ℝ := fun ε t =>
    n ‖c.γ t‖ * ‖c.γ' t‖ * (f (c.γ t) / √(1 + 2 * ε * f (c.γ t))) +
      inner ℝ (A (c.γ t)) (c.γ' t)
  have hrad_ge : ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 / 2 : ℝ) ≤ 1 + 2 * ε * f (c.γ t) := by
    intro ε hε t ht
    have hεa : |ε| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hε
    have hmul : |2 * ε * f (c.γ t)| ≤ 1 / 2 := by
      calc |2 * ε * f (c.γ t)| = 2 * |ε| * |f (c.γ t)| := by
            rw [abs_mul, abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * δ * Mf := mul_le_mul (mul_le_mul_of_nonneg_left hεa.le zero_le_two)
            (hf_bd t ht) (abs_nonneg _) (by positivity)
        _ = 1 / 2 := by dsimp only [δ]; field_simp [hMf_pos.ne']; ring
    linarith [(abs_le.1 hmul).1]
  have hL_eq : ∀ ε : ℝ, movingMediumLen n f A ε c.γ c.γ' = ∫ t in (0 : ℝ)..1, F ε t := by
    intro ε
    dsimp only [movingMediumLen, F]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hnn_t : 0 ≤ n ‖c.γ t‖ * ‖c.γ' t‖ :=
      mul_nonneg (hn_nn ‖c.γ t‖ ⟨norm_nonneg _, c.in_ball t ht⟩) (norm_nonneg _)
    have hfac : n ‖c.γ t‖ ^ 2 * ‖c.γ' t‖ ^ 2 +
        2 * ε * (n ‖c.γ t‖ ^ 2 * f (c.γ t)) * ‖c.γ' t‖ ^ 2 =
        (n ‖c.γ t‖ * ‖c.γ' t‖) ^ 2 * (1 + 2 * ε * f (c.γ t)) := by ring
    rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnn_t]
  -- Dominated differentiation under the interval integral sign at `ε = 0`!
  let bound : ℝ → ℝ := fun t =>
    2 * Mf * (n ‖c.γ t‖ * ‖c.γ' t‖) + |inner ℝ (A (c.γ t)) (c.γ' t)|
  have hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (F ε) (volume.restrict (uIoc 0 1)) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun ε _ => ?_
    have hc : ContinuousOn (F ε) (Icc 0 1) :=
      (hspd_c.mul ((continuousOn_const.add (continuousOn_const.mul hfγ)).sqrt)).add
        (continuousOn_const.mul hA_in_c)
    exact (hc.mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_Ioc
  have hF0_int : IntervalIntegrable (F 0) volume 0 1 := by
    have hc : ContinuousOn (F 0) (Icc 0 1) :=
      (hspd_c.mul ((continuousOn_const.add (continuousOn_const.mul hfγ)).sqrt)).add
        (continuousOn_const.mul hA_in_c)
    exact hc.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hF'_meas : AEStronglyMeasurable (F' 0) (volume.restrict (uIoc 0 1)) := by
    have hc : ContinuousOn (F' 0) (Icc 0 1) :=
      (hspd_c.mul (hfγ.div ((continuousOn_const.add (continuousOn_const.mul hfγ)).sqrt)
        fun t _ => by norm_num)).add hA_in_c
    exact (hc.mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_Ioc
  have hbd_int : IntervalIntegrable bound volume 0 1 := by
    have hc : ContinuousOn bound (Icc 0 1) :=
      (continuousOn_const.mul hspd_c).add hA_in_c.abs
    exact hc.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hbd_le : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
      ∀ ε ∈ Metric.ball (0 : ℝ) δ, ‖F' ε t‖ ≤ bound t := by
    refine Filter.Eventually.of_forall fun t ht ε hε => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have htI : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    have hnn_t : 0 ≤ n ‖c.γ t‖ * ‖c.γ' t‖ :=
      mul_nonneg (hn_nn ‖c.γ t‖ ⟨norm_nonneg _, c.in_ball t htI⟩) (norm_nonneg _)
    have hrad : (1 / 2 : ℝ) ≤ 1 + 2 * ε * f (c.γ t) := hrad_ge ε hε t htI
    have hrt_ge : (1 / 2 : ℝ) ≤ √(1 + 2 * ε * f (c.γ t)) := by
      have h1 : (1 / 4 : ℝ) ≤ 1 + 2 * ε * f (c.γ t) := by linarith
      calc (1 / 2 : ℝ) = √(1 / 4) := by norm_num
        _ ≤ √(1 + 2 * ε * f (c.γ t)) := Real.sqrt_le_sqrt h1
    have hrt_pos : 0 < √(1 + 2 * ε * f (c.γ t)) := by linarith
    have hquot : |f (c.γ t) / √(1 + 2 * ε * f (c.γ t))| ≤ 2 * Mf := by
      rw [abs_div, abs_of_pos hrt_pos, div_le_iff₀ hrt_pos]
      calc |f (c.γ t)| ≤ Mf := hf_bd t htI
        _ = 2 * Mf * (1 / 2) := by ring
        _ ≤ 2 * Mf * √(1 + 2 * ε * f (c.γ t)) :=
          mul_le_mul_of_nonneg_left hrt_ge (by positivity)
    rw [Real.norm_eq_abs]
    dsimp only [F', bound]
    calc |n ‖c.γ t‖ * ‖c.γ' t‖ * (f (c.γ t) / √(1 + 2 * ε * f (c.γ t))) +
            inner ℝ (A (c.γ t)) (c.γ' t)|
        ≤ |n ‖c.γ t‖ * ‖c.γ' t‖ * (f (c.γ t) / √(1 + 2 * ε * f (c.γ t)))| +
            |inner ℝ (A (c.γ t)) (c.γ' t)| := abs_add_le _ _
      _ = (n ‖c.γ t‖ * ‖c.γ' t‖) * |f (c.γ t) / √(1 + 2 * ε * f (c.γ t))| +
            |inner ℝ (A (c.γ t)) (c.γ' t)| := by
          rw [abs_mul, abs_of_nonneg hnn_t]
      _ ≤ (n ‖c.γ t‖ * ‖c.γ' t‖) * (2 * Mf) + |inner ℝ (A (c.γ t)) (c.γ' t)| := by
          gcongr
      _ = 2 * Mf * (n ‖c.γ t‖ * ‖c.γ' t‖) + |inner ℝ (A (c.γ t)) (c.γ' t)| := by ring
  have hdiff : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
      ∀ ε ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (fun x => F x t) (F' ε t) ε := by
    refine Filter.Eventually.of_forall fun t ht ε hε => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have htI : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    have hrad_pos : 0 < 1 + 2 * ε * f (c.γ t) := by linarith [hrad_ge ε hε t htI]
    have hlin : HasDerivAt (fun x : ℝ => 1 + 2 * x * f (c.γ t)) (2 * f (c.γ t)) ε := by
      have h1 : HasDerivAt (fun x : ℝ => (2 * f (c.γ t)) * x) (2 * f (c.γ t)) ε := by
        simpa using (hasDerivAt_id' ε).const_mul (2 * f (c.γ t))
      have h2 := h1.const_add (1 : ℝ)
      exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
    have hsq : HasDerivAt (fun x : ℝ => √(1 + 2 * x * f (c.γ t)))
        (f (c.γ t) / √(1 + 2 * ε * f (c.γ t))) ε := by
      have h1 := hlin.sqrt hrad_pos.ne'
      refine h1.congr_deriv ?_
      have hrt_ne : √(1 + 2 * ε * f (c.γ t)) ≠ 0 := (Real.sqrt_pos.2 hrad_pos).ne'
      field_simp [hrt_ne]
    have hterm1 := hsq.const_mul (n ‖c.γ t‖ * ‖c.γ' t‖)
    have hterm2 : HasDerivAt (fun x : ℝ => x * inner ℝ (A (c.γ t)) (c.γ' t))
        (inner ℝ (A (c.γ t)) (c.γ' t)) ε := by
      simpa using (hasDerivAt_id' ε).mul_const (inner ℝ (A (c.γ t)) (c.γ' t))
    exact hterm1.add hterm2
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 hδ_pos) hF_meas hF0_int hF'_meas hbd_le hbd_int hdiff).2
  have hval : ∫ t in (0 : ℝ)..1, F' 0 t = dopplerXRay n f A c.γ c.γ' := by
    have hi1 : IntervalIntegrable (fun t => f (c.γ t) * n ‖c.γ t‖ * ‖c.γ' t‖) volume 0 1 :=
      ((hfγ.mul hnγ_c).mul c.cont_deriv.norm).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hi2 : IntervalIntegrable (fun t => inner ℝ (A (c.γ t)) (c.γ' t)) volume 0 1 :=
      hA_in_c.intervalIntegrable_of_Icc (μ := volume) zero_le_one
    dsimp only [dopplerXRay, geodesicXRayIntegral, oneFormXRayIntegral]
    rw [← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [F']
    simp only [mul_zero, zero_mul, add_zero, Real.sqrt_one, div_one]
    ring
  rw [hval] at hmain
  exact hmain.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => hL_eq ε)

/-! ## Section 3: Exact Forward Gauge Kernel (Sharpness Converses) -/

/-- **Global forward gauge kernel (sharpness converse):** for any `C¹` scalar potential `φ`
continuous on `Metric.closedBall 0 R`, vanishing on `S²_R`, with `∇φ = A` on `Metric.ball 0 R`,
the pure-potential pair `(0, A)` gives identically zero Doppler integral `I_D(0, A)(c) = 0` AND
stationary nonlinear moving-medium travel time `HasDerivAt (movingMediumLen n 0 A · c) 0 0` along
every interior admissible `C¹` curve `c` in `B_R`. -/
theorem doppler_gauge_kernel_zero {n : ℝ → ℝ} {R : ℝ}
    {x y : EuclideanSpace ℝ (Fin 3)}
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R)
    (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R)
    (hφ_c : ContinuousOn φ (Metric.closedBall 0 R))
    (hφ_bdry : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, φ z = 0)
    (hφ_d : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
      HasFDerivAt φ (innerSL ℝ (A z)) z)
    (hA_c : ContinuousOn A (Metric.closedBall 0 R))
    (c : AdmissibleRadialCurve R x y)
    (hball : ∀ t ∈ Ioo (0 : ℝ) 1, c.γ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) :
    dopplerXRay n 0 A c.γ c.γ' = 0 ∧
      HasDerivAt (fun ε : ℝ => movingMediumLen n 0 A ε c.γ c.γ') 0 0 := by
  have hI0 : geodesicXRayIntegral n (0 : EuclideanSpace ℝ (Fin 3) → ℝ) c.γ c.γ' = 0 := by
    simp [geodesicXRayIntegral]
  have hI1 : oneFormXRayIntegral A c.γ c.γ' = 0 :=
    oneFormXRayIntegral_grad_eq_zero hx hy hφ_c hφ_bdry hφ_d hA_c c hball
  have hD0 : dopplerXRay n 0 A c.γ c.γ' = 0 := by
    dsimp only [dopplerXRay]; rw [hI0, hI1, add_zero]
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hγ_maps : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R) := fun t ht =>
    Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht)
  have hnn : ∀ r ∈ Icc 0 R, 0 ≤ n r :=
    index_nonneg_of_strictMono hR hH.simple.cont (hH.simple.strictMono hR)
  have hd := hasDerivAt_movingMediumLen_zero (f := (0 : EuclideanSpace ℝ (Fin 3) → ℝ))
    hH.simple.cont hnn c continuousOn_const (hA_c.comp hγ_c hγ_maps)
  rw [hD0] at hd
  exact ⟨hD0, hd⟩

/-- **Outer-shell forward gauge kernel (sharpness converse):** for any strictly causal outer-shell
potential `φ` continuous on `Metric.closedBall 0 R \ Metric.ball 0 r₀`, vanishing on `S²_R`, with
`∇φ = A` on `Metric.ball 0 R \ Metric.closedBall 0 r₀`, the pure-potential pair `(0, A)` gives
identically zero Doppler integral AND stationary nonlinear moving-medium length along every
outer-shell curve staying in `Metric.ball 0 R \ Metric.closedBall 0 r₀` for `t ∈ (0, 1)`. -/
theorem outerShell_doppler_gauge_kernel_zero {n : ℝ → ℝ} {R r₀ : ℝ}
    {x y : EuclideanSpace ℝ (Fin 3)}
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R)
    (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R)
    (hφ_c : ContinuousOn φ (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hφ_bdry : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, φ z = 0)
    (hφ_d : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.closedBall 0 r₀,
      HasFDerivAt φ (innerSL ℝ (A z)) z)
    (hA_c : ContinuousOn A (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (c : AdmissibleRadialCurve R x y)
    (hAvoid : ∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖)
    (hball : ∀ t ∈ Ioo (0 : ℝ) 1, c.γ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) :
    dopplerXRay n 0 A c.γ c.γ' = 0 ∧
      HasDerivAt (fun ε : ℝ => movingMediumLen n 0 A ε c.γ c.γ') 0 0 := by
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hγ_maps : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R \ Metric.ball 0 r₀) := fun t ht =>
    ⟨Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht),
      by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (hAvoid t ht).le⟩
  have hφγ_c : ContinuousOn (φ ∘ c.γ) (Icc 0 1) := hφ_c.comp hγ_c hγ_maps
  have hφγ_d : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (φ ∘ c.γ) (inner ℝ (A (c.γ t)) (c.γ' t)) t := fun t ht => by
    have hd1 : HasDerivAt c.γ (c.γ' t) t :=
      (c.hasDeriv t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hmem : c.γ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.closedBall 0 r₀ :=
      ⟨hball t ht, by
        rw [Metric.mem_closedBall, dist_zero_right, not_le]
        exact hAvoid t ⟨ht.1.le, ht.2.le⟩⟩
    simpa [innerSL_apply_apply] using (hφ_d (c.γ t) hmem).comp_hasDerivAt t hd1
  have hint : IntervalIntegrable (fun t => inner ℝ (A (c.γ t)) (c.γ' t)) volume 0 1 :=
    (ContinuousOn.inner (𝕜 := ℝ) (hA_c.comp hγ_c hγ_maps) c.cont_deriv).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
  have hI1 : oneFormXRayIntegral A c.γ c.γ' = 0 := by
    dsimp only [oneFormXRayIntegral]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hφγ_c hφγ_d hint]
    simp only [Function.comp_apply, c.start_eq, c.end_eq, hφ_bdry x hx, hφ_bdry y hy, sub_self]
  have hI0 : geodesicXRayIntegral n (0 : EuclideanSpace ℝ (Fin 3) → ℝ) c.γ c.γ' = 0 := by
    simp [geodesicXRayIntegral]
  have hD0 : dopplerXRay n 0 A c.γ c.γ' = 0 := by
    dsimp only [dopplerXRay]; rw [hI0, hI1, add_zero]
  have hnn : ∀ r ∈ Icc 0 R, 0 ≤ n r :=
    index_nonneg_of_strictMono hR hH.simple.cont (hH.simple.strictMono hR)
  have hd := hasDerivAt_movingMediumLen_zero (f := (0 : EuclideanSpace ℝ (Fin 3) → ℝ))
    hH.simple.cont hnn c continuousOn_const (hA_c.comp hγ_c hγ_maps)
  rw [hD0] at hd
  exact ⟨hD0, hd⟩

/-! ## Section 4: Global 3D Curved-Metric Joint Doppler & Moving-Medium Rigidity -/

/-- **Global 3D arbitrary-amplitude curved-metric joint scalar + 1-form Doppler X-ray rigidity:**
for any `C²` simple Herglotz radial index `n` on `[0, R]` (arbitrary amplitude, non-near-flat),
any continuous scalar slowness perturbation `f` on `Metric.closedBall 0 R`, and any `C¹` vector
field `A` on `Metric.closedBall 0 R`, if `I₀ f(c) + I₁ A(c) = 0` along every directed minimizing
`C¹` curve `c` in `(B_R, n(‖x‖)² |dx|²)`, then:
1. `f = 0` everywhere on `Metric.closedBall 0 R` (ZERO scalar gauge ambiguity!), AND
2. `A = ∇φ` on `Metric.ball 0 R` for a potential `φ` continuous on `Metric.closedBall 0 R` with
   `φ|_{S²_R} = 0`, AND
3. `DA` is symmetric (`curl A = 0`) everywhere on `Metric.closedBall 0 R`. -/
theorem curved_herglotz_joint_doppler_xray_rigidity_3D {n : ℝ → ℝ} {R : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hf : ContinuousOn f (Metric.closedBall 0 R))
    (hA : IsC1VectorFieldOnBall A DA R)
    (hdop : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        dopplerXRay n f A c.γ c.γ' = 0) :
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, f x = 0) ∧
      ((∃ φ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContinuousOn φ (Metric.closedBall 0 R) ∧
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, φ x = 0) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
          HasFDerivAt φ (innerSL ℝ (A x)) x)) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
          ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3), inner ℝ (DA x w₁) w₂ = inner ℝ (DA x w₂) w₁)) := by
  have hdecouple : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        geodesicXRayIntegral n f c.γ c.γ' = 0 ∧ oneFormXRayIntegral A c.γ c.γ' = 0 := by
    intro x hx y hy c hmin
    have hfwd : geodesicXRayIntegral n f c.γ c.γ' + oneFormXRayIntegral A c.γ c.γ' = 0 :=
      hdop x hx y hy c hmin
    have hrev : geodesicXRayIntegral n f c.γ c.γ' - oneFormXRayIntegral A c.γ c.γ' = 0 := by
      have h1 := hdop y hy x hx (reverseCurve c) (isMinimizing_reverse hmin)
      rwa [dopplerXRay_reverse] at h1
    exact ⟨by linarith, by linarith⟩
  exact ⟨curved_herglotz_xray_injectivity_3D hR hH hf
      fun x hx y hy c hmin => (hdecouple x hx y hy c hmin).1,
    curved_herglotz_oneForm_xray_rigidity_3D hR hH hA
      fun x hx y hy c hmin => (hdecouple x hx y hy c hmin).2⟩

/-- **Global 3D arbitrary-amplitude nonlinear moving-medium acoustic–Doppler travel-time rigidity:**
if the nonlinear moving-medium travel time `ε ↦ movingMediumLen n f A ε c.γ c.γ'` is stationary at
`ε = 0` (`HasDerivAt ... 0 0`) along every directed minimizing `C¹` curve `c` in `(B_R, g₀)`, then
`f ≡ 0` on `Metric.closedBall 0 R`, `A = ∇φ` on `Metric.ball 0 R` (`φ|_{S²_R} = 0`), and
`curl A = 0` on `Metric.closedBall 0 R`. -/
theorem curved_herglotz_nonlinear_movingMedium_rigidity_3D {n : ℝ → ℝ} {R : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hf : ContinuousOn f (Metric.closedBall 0 R))
    (hA : IsC1VectorFieldOnBall A DA R)
    (hstat : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        HasDerivAt (fun ε : ℝ => movingMediumLen n f A ε c.γ c.γ') 0 0) :
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, f x = 0) ∧
      ((∃ φ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContinuousOn φ (Metric.closedBall 0 R) ∧
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, φ x = 0) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
          HasFDerivAt φ (innerSL ℝ (A x)) x)) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
          ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3), inner ℝ (DA x w₁) w₂ = inner ℝ (DA x w₂) w₁)) := by
  have hnn : ∀ r ∈ Icc 0 R, 0 ≤ n r :=
    index_nonneg_of_strictMono hR hH.simple.cont (hH.simple.strictMono hR)
  refine curved_herglotz_joint_doppler_xray_rigidity_3D hR hH hf hA fun x hx y hy c hmin => ?_
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hγ_maps : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R) := fun t ht =>
    Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht)
  exact (hasDerivAt_movingMediumLen_zero hH.simple.cont hnn c (hf.comp hγ_c hγ_maps)
    (hA.cont_A.comp hγ_c hγ_maps)).unique (hstat x hx y hy c hmin)

/-- **Two-medium joint Doppler uniqueness corollary:** if two moving-medium perturbations
`(f₁, A₁)` and `(f₂, A₂)` produce equal joint Doppler X-ray integrals along all directed minimizing
`C¹` curves in `(B_R, g₀)`, then `f₁ = f₂` on `Metric.closedBall 0 R`, `A₁ - A₂ = ∇φ` on
`Metric.ball 0 R` (`φ|_{S²_R} = 0`), and `curl (A₁ - A₂) = 0` on `Metric.closedBall 0 R`. -/
theorem curved_herglotz_joint_doppler_difference_rigidity_3D {n : ℝ → ℝ} {R : ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {A₁ A₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA₁ DA₂ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hf₁ : ContinuousOn f₁ (Metric.closedBall 0 R))
    (hf₂ : ContinuousOn f₂ (Metric.closedBall 0 R))
    (hA₁ : IsC1VectorFieldOnBall A₁ DA₁ R) (hA₂ : IsC1VectorFieldOnBall A₂ DA₂ R)
    (heq : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        dopplerXRay n f₁ A₁ c.γ c.γ' = dopplerXRay n f₂ A₂ c.γ c.γ') :
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, f₁ x = f₂ x) ∧
      ((∃ φ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContinuousOn φ (Metric.closedBall 0 R) ∧
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, φ x = 0) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
          HasFDerivAt φ (innerSL ℝ (A₁ x - A₂ x)) x)) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
          ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3),
            inner ℝ ((DA₁ x - DA₂ x) w₁) w₂ = inner ℝ ((DA₁ x - DA₂ x) w₂) w₁)) := by
  have hAdiff : IsC1VectorFieldOnBall (fun x => A₁ x - A₂ x) (fun x => DA₁ x - DA₂ x) R :=
    { cont_A := hA₁.cont_A.sub hA₂.cont_A
      cont_DA := hA₁.cont_DA.sub hA₂.cont_DA
      hasFDeriv := fun x hx => (hA₁.hasFDeriv x hx).sub (hA₂.hasFDeriv x hx) }
  have hdop0 : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        dopplerXRay n (fun z => f₁ z - f₂ z) (fun z => A₁ z - A₂ z) c.γ c.γ' = 0 := by
    intro x hx y hy c hmin
    have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
    have hγ_maps : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R) := fun t ht =>
      Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht)
    have hnγ_c : ContinuousOn (fun t => n ‖c.γ t‖) (Icc 0 1) :=
      hH.simple.cont.comp hγ_c.norm fun t ht => ⟨norm_nonneg _, c.in_ball t ht⟩
    have hi_f1 : IntervalIntegrable (fun t => f₁ (c.γ t) * n ‖c.γ t‖ * ‖c.γ' t‖) volume 0 1 :=
      (((hf₁.comp hγ_c hγ_maps).mul hnγ_c).mul c.cont_deriv.norm).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one
    have hi_f2 : IntervalIntegrable (fun t => f₂ (c.γ t) * n ‖c.γ t‖ * ‖c.γ' t‖) volume 0 1 :=
      (((hf₂.comp hγ_c hγ_maps).mul hnγ_c).mul c.cont_deriv.norm).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one
    have hi_A1 : IntervalIntegrable (fun t => inner ℝ (A₁ (c.γ t)) (c.γ' t)) volume 0 1 :=
      (ContinuousOn.inner (𝕜 := ℝ) (hA₁.cont_A.comp hγ_c hγ_maps)
        c.cont_deriv).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hi_A2 : IntervalIntegrable (fun t => inner ℝ (A₂ (c.γ t)) (c.γ' t)) volume 0 1 :=
      (ContinuousOn.inner (𝕜 := ℝ) (hA₂.cont_A.comp hγ_c hγ_maps)
        c.cont_deriv).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hI0_sub : geodesicXRayIntegral n (fun z => f₁ z - f₂ z) c.γ c.γ' =
        geodesicXRayIntegral n f₁ c.γ c.γ' - geodesicXRayIntegral n f₂ c.γ c.γ' := by
      dsimp only [geodesicXRayIntegral]
      rw [← intervalIntegral.integral_sub hi_f1 hi_f2]
      exact intervalIntegral.integral_congr fun t _ => by ring
    have hI1_sub : oneFormXRayIntegral (fun z => A₁ z - A₂ z) c.γ c.γ' =
        oneFormXRayIntegral A₁ c.γ c.γ' - oneFormXRayIntegral A₂ c.γ c.γ' := by
      dsimp only [oneFormXRayIntegral]
      rw [← intervalIntegral.integral_sub hi_A1 hi_A2]
      exact intervalIntegral.integral_congr fun t _ => by rw [inner_sub_left]
    have hsub : dopplerXRay n (fun z => f₁ z - f₂ z) (fun z => A₁ z - A₂ z) c.γ c.γ' =
        dopplerXRay n f₁ A₁ c.γ c.γ' - dopplerXRay n f₂ A₂ c.γ c.γ' := by
      dsimp only [dopplerXRay]; linarith
    rw [hsub, heq x hx y hy c hmin, sub_self]
  obtain ⟨hf0, hA0⟩ := curved_herglotz_joint_doppler_xray_rigidity_3D hR hH (hf₁.sub hf₂)
    hAdiff hdop0
  exact ⟨fun x hx => sub_eq_zero.1 (hf0 x hx), hA0⟩

/-! ## Section 5: Local Outer-Shell 3D Joint Doppler & Moving-Medium Rigidity + Cloaking -/

/-- **Local outer-shell 3D arbitrary-amplitude curved-metric joint Doppler X-ray rigidity:**
for any `0 < r₀ < R`, any `C²` simple Herglotz radial index `n` on `[0, R]`, any scalar field `f`
continuous ONLY on the outer shell `Metric.closedBall 0 R \ Metric.ball 0 r₀` (completely
unrestricted inside `Metric.ball 0 r₀`!), and any `C¹` vector field `A` on `Metric.closedBall 0 R`,
if `I₀ f(c) + I₁ A(c) = 0` along every directed minimizing `C¹` curve `c` staying strictly outside
`Metric.closedBall 0 r₀`, then:
1. `f = 0` everywhere on `Metric.closedBall 0 R \ Metric.ball 0 r₀`, AND
2. `A = ∇φ` on `Metric.ball 0 R \ Metric.closedBall 0 r₀` for a strictly causal potential `φ`
   continuous on `Metric.closedBall 0 R \ Metric.ball 0 r₀` with `φ|_{S²_R} = 0`, AND
3. `DA` is symmetric (`curl A = 0`) everywhere on `Metric.closedBall 0 R \ Metric.ball 0 r₀`. -/
theorem curved_herglotz_outerShell_joint_doppler_xray_rigidity_3D {n : ℝ → ℝ} {R r₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R)
    (hH : IsC2SimpleHerglotzRadial n R)
    (hf : ContinuousOn f (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hA : IsC1VectorFieldOnBall A DA R)
    (hdop : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
        dopplerXRay n f A c.γ c.γ' = 0) :
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀, f x = 0) ∧
      ((∃ φ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContinuousOn φ (Metric.closedBall 0 R \ Metric.ball 0 r₀) ∧
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, φ x = 0) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.closedBall 0 r₀,
          HasFDerivAt φ (innerSL ℝ (A x)) x)) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
          ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3), inner ℝ (DA x w₁) w₂ = inner ℝ (DA x w₂) w₁)) := by
  have hdecouple : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
        geodesicXRayIntegral n f c.γ c.γ' = 0 ∧ oneFormXRayIntegral A c.γ c.γ' = 0 := by
    intro x hx y hy c hmin hAvoid
    have hfwd : geodesicXRayIntegral n f c.γ c.γ' + oneFormXRayIntegral A c.γ c.γ' = 0 :=
      hdop x hx y hy c hmin hAvoid
    have hrev : geodesicXRayIntegral n f c.γ c.γ' - oneFormXRayIntegral A c.γ c.γ' = 0 := by
      have h1 := hdop y hy x hx (reverseCurve c) (isMinimizing_reverse hmin)
        (reverseCurve_outerShell hAvoid)
      rwa [dopplerXRay_reverse] at h1
    exact ⟨by linarith, by linarith⟩
  exact ⟨curved_herglotz_outerShell_xray_injectivity_3D hR hr₀0 hr₀R hH hf
      fun x hx y hy c hmin hAvoid => (hdecouple x hx y hy c hmin hAvoid).1,
    curved_herglotz_outerShell_oneForm_xray_rigidity_3D hR hr₀0 hr₀R hH hA
      fun x hx y hy c hmin hAvoid => (hdecouple x hx y hy c hmin hAvoid).2⟩

/-- **Local outer-shell 3D nonlinear moving-medium acoustic–Doppler rigidity:**
if the nonlinear moving-medium travel time `ε ↦ movingMediumLen n f A ε c.γ c.γ'` is stationary at
`ε = 0` along every directed minimizing `C¹` outer-shell curve avoiding `Metric.closedBall 0 r₀`
(with `f` continuous ONLY on `Metric.closedBall 0 R \ Metric.ball 0 r₀`), then `f ≡ 0` on
`Metric.closedBall 0 R \ Metric.ball 0 r₀`, `A = ∇φ` on `Metric.ball 0 R \ Metric.closedBall 0 r₀`
(`φ|_{S²_R} = 0`), and `curl A = 0` on `Metric.closedBall 0 R \ Metric.ball 0 r₀`. -/
theorem curved_herglotz_outerShell_nonlinear_movingMedium_rigidity_3D {n : ℝ → ℝ} {R r₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R)
    (hH : IsC2SimpleHerglotzRadial n R)
    (hf : ContinuousOn f (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hA : IsC1VectorFieldOnBall A DA R)
    (hstat : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
        HasDerivAt (fun ε : ℝ => movingMediumLen n f A ε c.γ c.γ') 0 0) :
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀, f x = 0) ∧
      ((∃ φ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContinuousOn φ (Metric.closedBall 0 R \ Metric.ball 0 r₀) ∧
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, φ x = 0) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.closedBall 0 r₀,
          HasFDerivAt φ (innerSL ℝ (A x)) x)) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
          ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3), inner ℝ (DA x w₁) w₂ = inner ℝ (DA x w₂) w₁)) := by
  have hnn : ∀ r ∈ Icc 0 R, 0 ≤ n r :=
    index_nonneg_of_strictMono hR hH.simple.cont (hH.simple.strictMono hR)
  refine curved_herglotz_outerShell_joint_doppler_xray_rigidity_3D hR hr₀0 hr₀R hH hf hA
    fun x hx y hy c hmin hAvoid => ?_
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hγ_shell : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R \ Metric.ball 0 r₀) := fun t ht =>
    ⟨Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht),
      by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (hAvoid t ht).le⟩
  have hγ_ball : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R) := fun t ht =>
    Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht)
  exact (hasDerivAt_movingMediumLen_zero hH.simple.cont hnn c (hf.comp hγ_c hγ_shell)
    (hA.cont_A.comp hγ_c hγ_ball)).unique (hstat x hx y hy c hmin hAvoid)

omit [CompleteSpace V] in
/-- **Exact interior-cloaking converse for moving-medium Doppler tomography:** any `(f, A)`
vanishing on the outer shell `Metric.closedBall 0 R \ Metric.ball 0 r₀` (completely arbitrary
inside `Metric.ball 0 r₀`!) yields identically zero `dopplerXRay n f A` AND leaves the nonlinear
moving-medium travel time `movingMediumLen n f A ε` identically equal to `radialLen n` for EVERY
`ε ∈ ℝ` along every outer-shell curve avoiding `Metric.closedBall 0 r₀`. -/
theorem outerShell_movingMedium_cloaking_converse {n : ℝ → ℝ} {R r₀ : ℝ} {x y : V}
    {f : V → ℝ} {A : V → V}
    (hnn : ∀ r ∈ Icc 0 R, 0 ≤ n r)
    (hf_supp : ∀ z ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀, f z = 0)
    (hA_supp : ∀ z ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀, A z = 0)
    (c : AdmissibleRadialCurve R x y) (hAvoid : ∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) :
    dopplerXRay n f A c.γ c.γ' = 0 ∧
      (∀ ε : ℝ, movingMediumLen n f A ε c.γ c.γ' = radialLen n c.γ c.γ') := by
  have hh_supp : ∀ z ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀,
      conformalSym2Tensor n f z = 0 := fun z hz => by
    ext u w; simp [conformalSym2Tensor_apply, hf_supp z hz]
  obtain ⟨h0, h1, -, hR_eq⟩ :=
    outerShell_interior_cloaking_converse hnn hf_supp hh_supp hA_supp c hAvoid
  refine ⟨by dsimp only [dopplerXRay]; rw [h0, h1, add_zero], fun ε => ?_⟩
  rw [movingMediumLen_eq_randersLen]
  exact hR_eq ε

/-! ## Section 6: Strongly Curved Arbitrary-Amplitude 3D Witnesses (`quadIndex 1 10`) -/

/-- Concrete **global** strongly curved 3D moving-medium acoustic–Doppler rigidity witness on
`B_R ⊂ ℝ³` for `n(r) = 1 + 10 r²` (`quadIndex 1 10`, arbitrary amplitude). -/
theorem quadIndex_nonlinear_movingMedium_rigidity_3D_example {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hf : ContinuousOn f (Metric.closedBall 0 R)) (hA : IsC1VectorFieldOnBall A DA R)
    (hstat : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) R x y →
        HasDerivAt (fun ε : ℝ => movingMediumLen (quadIndex 1 10) f A ε c.γ c.γ') 0 0) :
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, f x = 0) ∧
      ((∃ φ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContinuousOn φ (Metric.closedBall 0 R) ∧
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, φ x = 0) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
          HasFDerivAt φ (innerSL ℝ (A x)) x)) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
          ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3), inner ℝ (DA x w₁) w₂ = inner ℝ (DA x w₂) w₁)) :=
  curved_herglotz_nonlinear_movingMedium_rigidity_3D hR
    (quadIndex_isC2SimpleHerglotzRadial hR one_pos (by norm_num)) hf hA hstat

/-- Concrete **outer-shell** strongly curved 3D moving-medium acoustic–Doppler rigidity witness on
`Metric.closedBall 0 R \ Metric.ball 0 r₀ ⊂ ℝ³` for `n(r) = 1 + 10 r²` (`quadIndex 1 10`). -/
theorem quadIndex_outerShell_nonlinear_movingMedium_rigidity_3D_example {R r₀ : ℝ}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hf : ContinuousOn f (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hA : IsC1VectorFieldOnBall A DA R)
    (hstat : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
        HasDerivAt (fun ε : ℝ => movingMediumLen (quadIndex 1 10) f A ε c.γ c.γ') 0 0) :
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀, f x = 0) ∧
      ((∃ φ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContinuousOn φ (Metric.closedBall 0 R \ Metric.ball 0 r₀) ∧
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, φ x = 0) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.closedBall 0 r₀,
          HasFDerivAt φ (innerSL ℝ (A x)) x)) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
          ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3), inner ℝ (DA x w₁) w₂ = inner ℝ (DA x w₂) w₁)) :=
  curved_herglotz_outerShell_nonlinear_movingMedium_rigidity_3D hR hr₀0 hr₀R
    (quadIndex_isC2SimpleHerglotzRadial hR one_pos (by norm_num)) hf hA hstat

end MathlibExt.Analysis.Scattering.CurvedHerglotzJointDopplerXRayRigidity3D
