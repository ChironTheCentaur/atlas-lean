/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KernelToBox3D
public import MathlibExt.Analysis.Scattering.LaunchSphereCoV3D

/-!
# The launch-form normal operator as an explicit kernel (tensor rigidity, K2B-2b)

The true normal operator `N` (`KernelToBox3D.normalFn`) integrates over launches `(θ, λ)` at the
base point `z` and, inside the transform, over the curve time `s`. Its curves are
`γ(s) = e(s · D (λ, cos θ, sin θ))`, with `e = exp_z` and `D = D(z) = diag(d₀, d₁, d₂)` the frame
at `z` (model velocity, END_THEOREM_PLAN 00:50Z). This file turns the launch integral into a kernel
integral by the direct cylindrical change of variables `w = s · D · lv(λ, θ)`
(`|∂w/∂(θ, λ, s)| = s² |d₀ d₁ d₂|`), then `y = e(w)`.

## Main results

* `cylInv v = (θ, λ, s)`: the launch coordinates of `v = s · lv(λ, θ)` (`s > 0`, `θ ∈ (-π, π)`),
  `cylInv_smul_lv`.
* `lintegral_eq_launchVol`: `∫ H = ∫_θ ∫_λ ∫_{s>0} s² H(s · lv(λ, θ))`.
* `map_launchCoord_eq` (measure form): the push-forward of
  `launchDens(y) dy` on `e(B_ρ)` by `y ↦ cylInv(D⁻¹ ψ(y))` is the launch measure `dθ dλ ds`
  restricted to the near domain `{s · D lv ∈ B_ρ}`, where
  `launchDens(y) = (s*(y)² · |d₀ d₁ d₂| · |det e′(ψ y)|)⁻¹` and `s* = cylS(D⁻¹ ψ y)`.
* `integral_launch_eq_kernel` (signed, any Banach target): for `G` a.e.-strongly measurable,
  `∫_{near} G(θ, λ, s) dθ dλ ds = ∫_{e(B_ρ)} launchDens(y) • G(launchCoord y) dy`.
* `integral_launch_neg_eq_kernel`: the `s < 0` sheet, with `cylInv(-D⁻¹ ψ y)`.
* `launchKernel` and `integral_twoSheet_eq_launchKernel` (headline): for an amplitude
  `A(θ, λ, s)` on the two-sided ray, `∫_θ ∫_λ ∫_{s≠0} A · u(γ(s)) = ∫ K_A(y) u(y) dy` with the
  explicit kernel `K_A(y) = launchDens(y) · (A(cylInv v) + A(flip(cylInv(-v))))`, `v = D⁻¹ψ(y)`.
  The `6 × 6` kernel of `N` is `launchKernel` of `A_ij = W′ · a · p_i · q_j` for each `(i, j)`
  (`integral_launch6_eq_kernel`).

## Scope

Near part only (`s · D lv ∈ B_ρ`, the radius of B1's `normalKernelCoV_C2`); the far part is
K2B-5. The map `e`, its left inverse `ψ` on `B_ρ` and its derivative are hypotheses here; for the
geodesic family they are B1's (`expMap`, `ψ`, `expJac = det ∂_w expMap`). The frozen model
(`e(w) = z + w + κ|w_⊥|² e₀`, `D = 1`) and the comparison with `frozenNormalKernel` are K2B-3.

No mathematical novelty is claimed: cylindrical coordinates and the change of variables formula.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.LaunchKernelCoV3D

open MeasureTheory Real Set Metric
open scoped ENNReal

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin diagLin_apply det_diagLin)
open MathlibExt.Analysis.Scattering.LaunchSphereCoV3D (lv lintegral_eq_launch_radial)

/-! ## Cylindrical launch coordinates -/

/-- The cylindrical radius `√(v₁² + v₂²)` (the curve time `s` of `v = s · lv(λ, θ)`). -/
def cylS (v : E3) : ℝ := √(v 1 ^ 2 + v 2 ^ 2)

/-- The azimuth `θ = arg(v₁ + i v₂)`. -/
def cylθ (v : E3) : ℝ := Complex.arg (⟨v 1, v 2⟩ : ℂ)

/-- The normal launch velocity `λ = v₀ / s`. -/
def cylL (v : E3) : ℝ := v 0 / cylS v

/-- The launch coordinates `(θ, λ, s)` of `v`. -/
def cylInv (v : E3) : ℝ × ℝ × ℝ := (cylθ v, cylL v, cylS v)

theorem lv_apply (l θ : ℝ) : lv l θ 0 = l ∧ lv l θ 1 = Real.cos θ ∧ lv l θ 2 = Real.sin θ := by
  simp [lv]

theorem cylS_smul_lv {s : ℝ} (hs : 0 ≤ s) (l θ : ℝ) : cylS (s • lv l θ) = s := by
  have h1 : (s • lv l θ) 1 = s * Real.cos θ := by simp [lv]
  have h2 : (s • lv l θ) 2 = s * Real.sin θ := by simp [lv]
  rw [cylS, h1, h2, show (s * Real.cos θ) ^ 2 + (s * Real.sin θ) ^ 2 = s ^ 2 by
    nlinarith [Real.cos_sq_add_sin_sq θ]]
  exact Real.sqrt_sq hs

/-- **The launch coordinates invert the launch map** on `s > 0`, `θ ∈ (-π, π)`. -/
theorem cylInv_smul_lv {s θ : ℝ} (hs : 0 < s) (hθ : θ ∈ Ioo (-π) π) (l : ℝ) :
    cylInv (s • lv l θ) = (θ, l, s) := by
  have hS := cylS_smul_lv hs.le l θ
  have h0 : (s • lv l θ) 0 = s * l := by simp [lv]
  have h1 : (s • lv l θ) 1 = s * Real.cos θ := by simp [lv]
  have h2 : (s • lv l θ) 2 = s * Real.sin θ := by simp [lv]
  have harg : cylθ (s • lv l θ) = θ := by
    have hc : (⟨(s • lv l θ) 1, (s • lv l θ) 2⟩ : ℂ) =
        (s : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) := by
      apply Complex.ext <;> simp [h1, h2, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [cylθ, hc, Complex.arg_real_mul _ hs, Complex.arg_cos_add_sin_mul_I ⟨hθ.1, hθ.2.le⟩]
  simp only [cylInv, cylL, hS, harg, h0]
  field_simp

theorem cylS_neg (v : E3) : cylS (-v) = cylS v := by
  simp [cylS]

theorem measurable_cylInv : Measurable cylInv := by
  have hc : Continuous fun v : E3 => (⟨v 1, v 2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((EuclideanSpace.proj (1 : Fin 3)).continuous.prodMk
        (EuclideanSpace.proj (2 : Fin 3)).continuous)
  have hS : Continuous cylS := by unfold cylS; fun_prop
  refine (Complex.measurable_arg.comp hc.measurable).prodMk
    (((EuclideanSpace.proj (0 : Fin 3)).continuous.measurable.div hS.measurable).prodMk
      hS.measurable)

/-! ## The launch measure and cylindrical coordinates -/

/-- The launch-coordinate Lebesgue measure `dθ dλ ds` on `(-π, π) × ℝ × (0, ∞)`. -/
def launchVol : Measure (ℝ × ℝ × ℝ) :=
  (volume.restrict (Ioo (-π) π)).prod ((volume : Measure ℝ).prod (volume.restrict (Ioi 0)))

instance : SFinite launchVol := by unfold launchVol; infer_instance

/-- The launch point `s · lv(λ, θ)` of launch coordinates `q = (θ, λ, s)`. -/
def launchPt (q : ℝ × ℝ × ℝ) : E3 := q.2.2 • lv q.2.1 q.1

theorem continuous_launchPt : Continuous launchPt :=
  continuous_snd.snd.smul
    (LaunchSphereCoV3D.continuous_lv.comp (continuous_snd.fst.prodMk continuous_fst))

/-- **Cylindrical coordinates in launch form**: `∫ H = ∫_θ ∫_λ ∫_{s>0} s² H(s · lv(λ, θ))`. -/
theorem lintegral_eq_launchVol {H : E3 → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ v, H v = ∫⁻ q, ENNReal.ofReal (q.2.2 ^ 2) * H (launchPt q) ∂launchVol := by
  set g : ℝ × ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (q.2.2 ^ 2) * H (launchPt q)
  have hg : Measurable g :=
    (by fun_prop : Measurable fun q : ℝ × ℝ × ℝ => ENNReal.ofReal (q.2.2 ^ 2)).mul
      (hH.comp continuous_launchPt.measurable)
  rw [lintegral_eq_launch_radial hH]
  have hΦ : Measurable fun p : ℝ × ℝ => ∫⁻ l : ℝ, g (p.2, l, p.1) :=
    Measurable.lintegral_prod_right'
      (f := fun x : (ℝ × ℝ) × ℝ => g (x.1.2, x.2, x.1.1)) (hg.comp (by fun_prop))
  have e1 : ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      ∫⁻ l : ℝ, ENNReal.ofReal (p.1 ^ 2) * H (p.1 • lv l p.2) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π, ∫⁻ l : ℝ, g (θ, l, s) := by
    change ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ∫⁻ l : ℝ, g (p.2, l, p.1) = _
    rw [Measure.volume_eq_prod, setLIntegral_prod _ hΦ.aemeasurable]
  have e2 : ∫⁻ q, g q ∂launchVol =
      ∫⁻ θ in Ioo (-π) π, ∫⁻ l : ℝ, ∫⁻ s in Ioi (0 : ℝ), g (θ, l, s) := by
    rw [launchVol, lintegral_prod _ hg.aemeasurable]
    refine lintegral_congr fun θ => ?_
    exact lintegral_prod _ (hg.comp (measurable_const.prodMk measurable_id)).aemeasurable
  rw [e1, e2, lintegral_lintegral_swap ?_]
  · refine lintegral_congr fun θ => ?_
    exact lintegral_lintegral_swap
      ((hg.comp (by fun_prop : Measurable fun x : ℝ × ℝ => (θ, x.2, x.1))).aemeasurable)
  · exact (Measurable.lintegral_prod_right'
      (f := fun x : (ℝ × ℝ) × ℝ => g (x.1.2, x.2, x.1.1)) (hg.comp (by fun_prop))).aemeasurable

theorem launchVol_eq :
    launchVol = (volume : Measure (ℝ × ℝ × ℝ)).restrict (Ioo (-π) π ×ˢ (univ ×ˢ Ioi 0)) := by
  rw [launchVol, ← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict,
    Measure.prod_restrict, Measure.restrict_univ]
  rfl

theorem ae_launchVol : ∀ᵐ q ∂launchVol, q.1 ∈ Ioo (-π) π ∧ 0 < q.2.2 := by
  rw [launchVol_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (MeasurableSet.univ.prod
    measurableSet_Ioi))] with q hq
  exact ⟨hq.1, hq.2.2⟩

/-! ## The frame `D = diag(d₀, d₁, d₂)` -/

/-- The inverse diagonal `dᵢ⁻¹`. -/
def dinv (d : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => (d i)⁻¹

theorem diagLin_dinv_diagLin {d : Fin 3 → ℝ} (hd : ∀ i, d i ≠ 0) (v : E3) :
    diagLin (dinv d) (diagLin d v) = v := by
  ext i; simp [diagLin_apply, dinv, ← mul_assoc, inv_mul_cancel₀ (hd i)]

theorem diagLin_diagLin_dinv {d : Fin 3 → ℝ} (hd : ∀ i, d i ≠ 0) (v : E3) :
    diagLin d (diagLin (dinv d) v) = v := by
  ext i; simp [diagLin_apply, dinv, ← mul_assoc, mul_inv_cancel₀ (hd i)]

/-- The frame as a linear equivalence. -/
def diagEquiv {d : Fin 3 → ℝ} (hd : ∀ i, d i ≠ 0) : E3 ≃L[ℝ] E3 :=
  LinearEquiv.toContinuousLinearEquiv
    { diagLin d with
      invFun := diagLin (dinv d)
      left_inv := diagLin_dinv_diagLin hd
      right_inv := diagLin_diagLin_dinv hd }

theorem diagEquiv_apply {d : Fin 3 → ℝ} (hd : ∀ i, d i ≠ 0) (v : E3) :
    diagEquiv hd v = diagLin d v := rfl

theorem det_diagEquiv {d : Fin 3 → ℝ} (hd : ∀ i, d i ≠ 0) :
    LinearMap.det ((diagEquiv hd : E3 ≃L[ℝ] E3) : E3 →ₗ[ℝ] E3) = d 0 * d 1 * d 2 :=
  det_diagLin d

theorem continuous_diagLin (d : Fin 3 → ℝ) : Continuous (diagLin d) :=
  LinearMap.continuous_of_finiteDimensional _

/-! ## The kernel side -/

/-- The launch coordinates of the point `y`: `cylInv(D⁻¹ ψ(y))`. -/
def launchCoord (d : Fin 3 → ℝ) (ψz : E3 → E3) (y : E3) : ℝ × ℝ × ℝ :=
  cylInv (diagLin (dinv d) (ψz y))

/-- **The launch density** `(s*² · |d₀ d₁ d₂| · |det e′(ψ y)|)⁻¹`, `s* = cylS(D⁻¹ ψ y)`: the
reciprocal of the Jacobian of `(θ, λ, s) ↦ e(s · D lv(λ, θ))`. -/
def launchDens (d : Fin 3 → ℝ) (e ψz : E3 → E3) (y : E3) : ℝ :=
  (cylS (diagLin (dinv d) (ψz y)) ^ 2 * |d 0 * d 1 * d 2| * |(fderiv ℝ e (ψz y)).det|)⁻¹

/-- The near launch domain `{(θ, λ, s) : s · D lv(λ, θ) ∈ B_ρ}`. -/
def nearDom (d : Fin 3 → ℝ) (ρ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | diagLin d (launchPt q) ∈ ball (0 : E3) ρ}

theorem measurableSet_nearDom (d : Fin 3 → ℝ) (ρ : ℝ) : MeasurableSet (nearDom d ρ) :=
  measurableSet_ball.preimage ((continuous_diagLin d).comp continuous_launchPt).measurable

theorem measurable_launchCoord (d : Fin 3 → ℝ) {ψz : E3 → E3} (hψ : Measurable ψz) :
    Measurable (launchCoord d ψz) :=
  measurable_cylInv.comp ((continuous_diagLin _).measurable.comp hψ)

theorem measurable_launchDens (d : Fin 3 → ℝ) (e : E3 → E3) {ψz : E3 → E3}
    (hψ : Measurable ψz) : Measurable (launchDens d e ψz) := by
  have hS : Continuous cylS := by unfold cylS; fun_prop
  have h1 : Measurable fun y => cylS (diagLin (dinv d) (ψz y)) :=
    (hS.comp (continuous_diagLin _)).measurable.comp hψ
  have h2 : Measurable fun y => (fderiv ℝ e (ψz y)).det :=
    (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ e)).comp hψ
  unfold launchDens
  exact ((h1.pow_const 2).mul_const _ |>.mul h2.abs).inv

/-- The curve point `e(s · D lv(λ, θ))` of launch coordinates `q`. -/
def curvePt (d : Fin 3 → ℝ) (e : E3 → E3) (q : ℝ × ℝ × ℝ) : E3 := e (diagLin d (launchPt q))

theorem isOpen_nearDom (d : Fin 3 → ℝ) (ρ : ℝ) : IsOpen (nearDom d ρ) :=
  isOpen_ball.preimage ((continuous_diagLin d).comp continuous_launchPt)

theorem aemeasurable_curvePt {d : Fin 3 → ℝ} {e : E3 → E3} {ρ : ℝ}
    (he : ∀ w ∈ ball (0 : E3) ρ, DifferentiableAt ℝ e w) :
    AEMeasurable (curvePt d e) (launchVol.restrict (nearDom d ρ)) := by
  refine ContinuousOn.aemeasurable (fun q hq => ?_) (measurableSet_nearDom d ρ)
  exact ContinuousAt.continuousWithinAt (ContinuousAt.comp (g := e)
    (f := fun q => diagLin d (launchPt q)) (he _ hq).continuousAt
    ((continuous_diagLin d).comp continuous_launchPt).continuousAt)

/-- **The launch integral is a kernel integral (measure form, jointly with the curve point).**
Let `e` be differentiable on `B_ρ` with nowhere-vanishing Jacobian and a measurable left inverse
`ψ`. Then `launchDens(y) dy` on `e(B_ρ)`, pushed forward by `y ↦ (cylInv(D⁻¹ ψ(y)), y)`, equals
the launch measure `dθ dλ ds` on the near domain pushed forward by `q ↦ (q, e(s · D lv))`. -/
theorem map_launchCoord_eq {d : Fin 3 → ℝ} (hd : ∀ i, d i ≠ 0) {e ψz : E3 → E3} {ρ : ℝ}
    (he : ∀ w ∈ ball (0 : E3) ρ, DifferentiableAt ℝ e w)
    (hJ : ∀ w ∈ ball (0 : E3) ρ, (fderiv ℝ e w).det ≠ 0)
    (hinv : ∀ w ∈ ball (0 : E3) ρ, ψz (e w) = w) (hψ : Measurable ψz) :
    Measure.map (fun y => (launchCoord d ψz y, y))
        ((volume.restrict (e '' ball (0 : E3) ρ)).withDensity
          fun y => ENNReal.ofReal (launchDens d e ψz y)) =
      Measure.map (fun q => (q, curvePt d e q)) (launchVol.restrict (nearDom d ρ)) := by
  classical
  have hT : Measurable fun y => (launchCoord d ψz y, y) :=
    (measurable_launchCoord d hψ).prodMk measurable_id
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  set A := diagEquiv hd
  set eM : E3 → E3 := (ball (0 : E3) ρ).piecewise e fun _ => 0
  have heM : Measurable eM :=
    ContinuousOn.measurable_piecewise (fun w hw => (he w hw).continuousAt.continuousWithinAt)
      continuous_const.continuousOn measurableSet_ball
  set Φ : E3 → ℝ≥0∞ := fun v =>
    ENNReal.ofReal ((cylS v ^ 2 * |d 0 * d 1 * d 2|)⁻¹) * f (cylInv v, eM (diagLin d v))
  have hΦ : Measurable Φ := by
    have hS : Continuous cylS := by unfold cylS; fun_prop
    exact (ENNReal.measurable_ofReal.comp
      (((hS.measurable.pow_const 2).mul_const _).inv)).mul
      (hf.comp (measurable_cylInv.prodMk (heM.comp (continuous_diagLin d).measurable)))
  -- step 1: unfold the push-forwards and the density
  rw [lintegral_map hf hT,
    lintegral_withDensity_eq_lintegral_mul _
      (show Measurable fun y => ENNReal.ofReal (launchDens d e ψz y) from
        ENNReal.measurable_ofReal.comp (measurable_launchDens d e hψ))
      (show Measurable fun y => f (launchCoord d ψz y, y) from hf.comp hT),
    lintegral_map' hf.aemeasurable (aemeasurable_id'.prodMk (aemeasurable_curvePt he))]
  -- step 2: `y = e(w)`
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_ball
    (fun w hw => (he w hw).hasFDerivAt.hasFDerivWithinAt)
    (fun w hw w' hw' h => by rw [← hinv w hw, ← hinv w' hw', h])]
  have s2 : ∫⁻ w in ball (0 : E3) ρ, ENNReal.ofReal |(fderiv ℝ e w).det| *
      ((fun y => ENNReal.ofReal (launchDens d e ψz y)) *
        fun y => f (launchCoord d ψz y, y)) (e w) =
      ∫⁻ w in ball (0 : E3) ρ, Φ (diagLin (dinv d) w) := by
    refine setLIntegral_congr_fun measurableSet_ball fun w hw => ?_
    have hJw : 0 < |(fderiv ℝ e w).det| := abs_pos.2 (hJ w hw)
    have heMw : eM (diagLin d (diagLin (dinv d) w)) = e w := by
      rw [diagLin_diagLin_dinv hd]; exact Set.piecewise_eq_of_mem _ _ _ hw
    simp only [Pi.mul_apply, launchDens, launchCoord, hinv w hw, Φ, heMw]
    rw [← mul_assoc, ← ENNReal.ofReal_mul hJw.le]
    congr 2
    rw [mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ hJw.ne', mul_one]
  rw [s2]
  -- step 3: `w = D v`
  have s3 : ∫⁻ w in ball (0 : E3) ρ, Φ (diagLin (dinv d) w) =
      ENNReal.ofReal |d 0 * d 1 * d 2| *
        ∫⁻ v, (ball (0 : E3) ρ).indicator 1 (diagLin d v) * Φ v := by
    have hdet : d 0 * d 1 * d 2 ≠ 0 := mul_ne_zero (mul_ne_zero (hd 0) (hd 1)) (hd 2)
    set H : E3 → ℝ≥0∞ := (ball (0 : E3) ρ).indicator fun w => Φ (diagLin (dinv d) w)
    have hc := LaunchSphereCoV3D.lintegral_comp_linearEquiv A H
    rw [det_diagEquiv] at hc
    have hHA : ∀ v, H (A v) = (ball (0 : E3) ρ).indicator 1 (diagLin d v) * Φ v := by
      intro v
      simp only [H, A, diagEquiv_apply]
      by_cases hv : diagLin d v ∈ ball (0 : E3) ρ
      · simp [indicator_of_mem hv, diagLin_dinv_diagLin hd]
      · simp [indicator_of_notMem hv]
    simp_rw [hHA] at hc
    rw [hc, ← lintegral_indicator measurableSet_ball, ← mul_assoc, ← ENNReal.ofReal_mul
      (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ hdet, abs_one, ENNReal.ofReal_one, one_mul]
  rw [s3]
  -- step 4: cylindrical coordinates
  have hdet : 0 < |d 0 * d 1 * d 2| :=
    abs_pos.2 (mul_ne_zero (mul_ne_zero (hd 0) (hd 1)) (hd 2))
  have hm : Measurable fun v => (ball (0 : E3) ρ).indicator 1 (diagLin d v) * Φ v :=
    ((measurable_one.indicator measurableSet_ball).comp
      (continuous_diagLin d).measurable).mul hΦ
  rw [lintegral_eq_launchVol hm, ← lintegral_const_mul _ (by
      have := hm.comp continuous_launchPt.measurable
      exact (by fun_prop : Measurable fun q : ℝ × ℝ × ℝ => ENNReal.ofReal (q.2.2 ^ 2)).mul this),
    ← lintegral_indicator (measurableSet_nearDom d ρ)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_launchVol] with q ⟨hθ, hs⟩
  have hq : cylInv (launchPt q) = q := by
    rw [launchPt, cylInv_smul_lv hs hθ]
  have hS : cylS (launchPt q) = q.2.2 := cylS_smul_lv hs.le _ _
  simp only [Φ, hq, hS]
  by_cases hmem : q ∈ nearDom d ρ
  · have hb : diagLin d (launchPt q) ∈ ball (0 : E3) ρ := hmem
    have heMq : eM (diagLin d (launchPt q)) = curvePt d e q := Set.piecewise_eq_of_mem _ _ _ hb
    rw [indicator_of_mem hb, indicator_of_mem hmem, Pi.one_apply, one_mul, ← mul_assoc,
      ← mul_assoc, ← ENNReal.ofReal_mul hdet.le, ← ENNReal.ofReal_mul (by positivity), heMq]
    have hs2 : 0 < q.2.2 ^ 2 := by positivity
    rw [show |d 0 * d 1 * d 2| * q.2.2 ^ 2 * (q.2.2 ^ 2 * |d 0 * d 1 * d 2|)⁻¹ = 1 by
      field_simp, ENNReal.ofReal_one, one_mul]
  · have hb : diagLin d (launchPt q) ∉ ball (0 : E3) ρ := hmem
    rw [indicator_of_notMem hb, indicator_of_notMem hmem]
    simp

/-! ## Signed form and the two sheets -/

theorem launchDens_nonneg (d : Fin 3 → ℝ) (e ψz : E3 → E3) (y : E3) :
    0 ≤ launchDens d e ψz y := by
  unfold launchDens; positivity

/-- **The launch integral is a kernel integral (signed form, one sheet).** For `Φ(q, y)` strongly
measurable with values in any real Banach space,
`∫_{near} Φ(q, e(s · D lv)) dθ dλ ds = ∫_{e(B_ρ)} launchDens(y) • Φ(cylInv(D⁻¹ ψ y), y) dy`. -/
theorem integral_launch_eq_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : Fin 3 → ℝ} (hd : ∀ i, d i ≠ 0) {e ψz : E3 → E3} {ρ : ℝ}
    (he : ∀ w ∈ ball (0 : E3) ρ, DifferentiableAt ℝ e w)
    (hJ : ∀ w ∈ ball (0 : E3) ρ, (fderiv ℝ e w).det ≠ 0)
    (hinv : ∀ w ∈ ball (0 : E3) ρ, ψz (e w) = w) (hψ : Measurable ψz)
    {Φ : (ℝ × ℝ × ℝ) × E3 → E} (hΦ : StronglyMeasurable Φ) :
    ∫ q in nearDom d ρ, Φ (q, curvePt d e q) ∂launchVol =
      ∫ y in e '' ball (0 : E3) ρ, launchDens d e ψz y • Φ (launchCoord d ψz y, y) := by
  have hmap := map_launchCoord_eq hd he hJ hinv hψ
  have hT : Measurable fun y => (launchCoord d ψz y, y) :=
    (measurable_launchCoord d hψ).prodMk measurable_id
  rw [← integral_map (aemeasurable_id'.prodMk (aemeasurable_curvePt he))
      hΦ.aestronglyMeasurable, ← hmap, integral_map hT.aemeasurable hΦ.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      (show Measurable fun y => ENNReal.ofReal (launchDens d e ψz y) from
        ENNReal.measurable_ofReal.comp (measurable_launchDens d e hψ))
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (launchDens_nonneg d e ψz _)]

/-- Integrability transfers from the launch side to the kernel side. -/
theorem integrable_kernel_of_launch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : Fin 3 → ℝ} (hd : ∀ i, d i ≠ 0) {e ψz : E3 → E3} {ρ : ℝ}
    (he : ∀ w ∈ ball (0 : E3) ρ, DifferentiableAt ℝ e w)
    (hJ : ∀ w ∈ ball (0 : E3) ρ, (fderiv ℝ e w).det ≠ 0)
    (hinv : ∀ w ∈ ball (0 : E3) ρ, ψz (e w) = w) (hψ : Measurable ψz)
    {Φ : (ℝ × ℝ × ℝ) × E3 → E} (hΦ : StronglyMeasurable Φ)
    (hint : Integrable (fun q => Φ (q, curvePt d e q)) (launchVol.restrict (nearDom d ρ))) :
    IntegrableOn (fun y => launchDens d e ψz y • Φ (launchCoord d ψz y, y))
      (e '' ball (0 : E3) ρ) := by
  have hmap := map_launchCoord_eq hd he hJ hinv hψ
  have hT : Measurable fun y => (launchCoord d ψz y, y) :=
    (measurable_launchCoord d hψ).prodMk measurable_id
  have h1 : Integrable Φ (Measure.map (fun q => (q, curvePt d e q))
      (launchVol.restrict (nearDom d ρ))) :=
    (integrable_map_measure hΦ.aestronglyMeasurable
      (aemeasurable_id'.prodMk (aemeasurable_curvePt he))).2 hint
  rw [← hmap, integrable_map_measure hΦ.aestronglyMeasurable hT.aemeasurable] at h1
  have h2 := (integrable_withDensity_iff_integrable_smul'
    (show Measurable fun y => ENNReal.ofReal (launchDens d e ψz y) from
      ENNReal.measurable_ofReal.comp (measurable_launchDens d e hψ))
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).1 h1
  refine h2.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [ENNReal.toReal_ofReal (launchDens_nonneg d e ψz _), Function.comp_apply]

theorem measurableSet_image_ball {e ψz : E3 → E3} {ρ : ℝ}
    (he : ∀ w ∈ ball (0 : E3) ρ, DifferentiableAt ℝ e w)
    (hinv : ∀ w ∈ ball (0 : E3) ρ, ψz (e w) = w) : MeasurableSet (e '' ball (0 : E3) ρ) :=
  measurable_image_of_fderivWithin measurableSet_ball
    (fun w hw => (he w hw).hasFDerivAt.hasFDerivWithinAt)
    (fun w hw w' hw' h => by rw [← hinv w hw, ← hinv w' hw', h])

theorem det_comp_neg (L : E3 →L[ℝ] E3) :
    (L.comp (-ContinuousLinearMap.id ℝ E3)).det = -L.det := by
  have h : ((-ContinuousLinearMap.id ℝ E3 : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) =
      (-1 : ℝ) • LinearMap.id := by ext v; simp
  change LinearMap.det ((L : E3 →ₗ[ℝ] E3).comp
    ((-ContinuousLinearMap.id ℝ E3 : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3)) = -LinearMap.det (L : E3 →ₗ[ℝ] E3)
  rw [LinearMap.det_comp, h, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
  ring

/-- The data of the reflected sheet `e(-·)`, `-ψ`: the hypotheses carry over, the image is the
same, and so is the density on it. -/
theorem negSheet_data {d : Fin 3 → ℝ} {e ψz : E3 → E3} {ρ : ℝ}
    (he : ∀ w ∈ ball (0 : E3) ρ, DifferentiableAt ℝ e w)
    (hJ : ∀ w ∈ ball (0 : E3) ρ, (fderiv ℝ e w).det ≠ 0)
    (hinv : ∀ w ∈ ball (0 : E3) ρ, ψz (e w) = w) :
    (∀ w ∈ ball (0 : E3) ρ, DifferentiableAt ℝ (fun x => e (-x)) w) ∧
    (∀ w ∈ ball (0 : E3) ρ, (fderiv ℝ (fun x => e (-x)) w).det ≠ 0) ∧
    (∀ w ∈ ball (0 : E3) ρ, -ψz (e (-w)) = w) ∧
    (fun x => e (-x)) '' ball (0 : E3) ρ = e '' ball (0 : E3) ρ ∧
    ∀ y ∈ e '' ball (0 : E3) ρ,
      launchDens d (fun x => e (-x)) (fun y => -ψz y) y = launchDens d e ψz y := by
  have hball : ∀ w, w ∈ ball (0 : E3) ρ → -w ∈ ball (0 : E3) ρ := fun w hw => by
    simpa using hw
  have hD : ∀ w ∈ ball (0 : E3) ρ, HasFDerivAt (fun x => e (-x))
      ((fderiv ℝ e (-w)).comp (-ContinuousLinearMap.id ℝ E3)) w := fun w hw =>
    (he (-w) (hball w hw)).hasFDerivAt.comp w (hasFDerivAt_id w).neg
  refine ⟨fun w hw => (hD w hw).differentiableAt, fun w hw => ?_, fun w hw => ?_, ?_, ?_⟩
  · rw [(hD w hw).fderiv, det_comp_neg, neg_ne_zero]; exact hJ _ (hball w hw)
  · rw [hinv _ (hball w hw), neg_neg]
  · ext y; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨-w, hball w hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨-w, hball w hw, by simp⟩
  · rintro y ⟨w, hw, rfl⟩
    have hfd : fderiv ℝ (fun x => e (-x)) (-w) =
        (fderiv ℝ e w).comp (-ContinuousLinearMap.id ℝ E3) := by
      have := (hD (-w) (hball w hw)).fderiv; rwa [neg_neg] at this
    simp only [launchDens, hfd, det_comp_neg, abs_neg, map_neg, cylS_neg, hinv w hw]

/-- **The `s < 0` sheet.** The launch `(θ, λ, s)`, `s > 0`, run backwards to time `-s`:
`∫_{near} Φ(q, e(-s · D lv)) = ∫_{e(B_ρ)} launchDens(y) • Φ(cylInv(D⁻¹(-ψ y)), y) dy`, with the SAME
density as the forward sheet. -/
theorem integral_launch_neg_eq_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : Fin 3 → ℝ} (hd : ∀ i, d i ≠ 0) {e ψz : E3 → E3} {ρ : ℝ}
    (he : ∀ w ∈ ball (0 : E3) ρ, DifferentiableAt ℝ e w)
    (hJ : ∀ w ∈ ball (0 : E3) ρ, (fderiv ℝ e w).det ≠ 0)
    (hinv : ∀ w ∈ ball (0 : E3) ρ, ψz (e w) = w) (hψ : Measurable ψz)
    {Φ : (ℝ × ℝ × ℝ) × E3 → E} (hΦ : StronglyMeasurable Φ) :
    ∫ q in nearDom d ρ, Φ (q, e (-diagLin d (launchPt q))) ∂launchVol =
      ∫ y in e '' ball (0 : E3) ρ,
        launchDens d e ψz y • Φ (launchCoord d (fun y => -ψz y) y, y) := by
  obtain ⟨he', hJ', hinv', himg, hdens⟩ := negSheet_data (d := d) he hJ hinv
  have h := integral_launch_eq_kernel hd he' hJ' hinv' hψ.neg hΦ
  change ∫ q in nearDom d ρ, Φ (q, curvePt d (fun x => e (-x)) q) ∂launchVol = _ at h
  refine h.trans ?_
  rw [himg]
  exact setIntegral_congr_fun (measurableSet_image_ball he hinv) fun y hy =>
    congrArg (· • Φ (launchCoord d (fun y => -ψz y) y, y)) (hdens y hy)

/-- Integrability transfer for the `s < 0` sheet. -/
theorem integrable_kernel_of_launch_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : Fin 3 → ℝ} (hd : ∀ i, d i ≠ 0) {e ψz : E3 → E3} {ρ : ℝ}
    (he : ∀ w ∈ ball (0 : E3) ρ, DifferentiableAt ℝ e w)
    (hJ : ∀ w ∈ ball (0 : E3) ρ, (fderiv ℝ e w).det ≠ 0)
    (hinv : ∀ w ∈ ball (0 : E3) ρ, ψz (e w) = w) (hψ : Measurable ψz)
    {Φ : (ℝ × ℝ × ℝ) × E3 → E} (hΦ : StronglyMeasurable Φ)
    (hint : Integrable (fun q => Φ (q, e (-diagLin d (launchPt q))))
      (launchVol.restrict (nearDom d ρ))) :
    IntegrableOn (fun y => launchDens d e ψz y • Φ (launchCoord d (fun y => -ψz y) y, y))
      (e '' ball (0 : E3) ρ) := by
  obtain ⟨he', hJ', hinv', himg, hdens⟩ := negSheet_data (d := d) he hJ hinv
  have h := integrable_kernel_of_launch hd he' hJ' hinv' hψ.neg hΦ hint
  rw [himg] at h
  refine h.congr_fun (fun y hy => ?_) (measurableSet_image_ball he hinv)
  exact congrArg (· • Φ (launchCoord d (fun y => -ψz y) y, y)) (hdens y hy)

/-! ## The explicit kernel -/

/-- Reverse the curve time: `(θ, λ, s) ↦ (θ, λ, -s)`. -/
def flipS (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (q.1, q.2.1, -q.2.2)

theorem measurable_flipS : Measurable flipS := by unfold flipS; fun_prop

/-- **The explicit kernel of a launch amplitude `A(θ, λ, s)`** on the two-sided ray (near part):
`K_A(y) = launchDens(y) · (A(cylInv v) + A(flipS (cylInv (-v))))`, `v = D⁻¹ ψ(y)`. Sheet `s > 0`
reads the launch off `v`, sheet `s < 0` off `-v`; both have the density
`(s*² |d₀ d₁ d₂| |det e′(ψ y)|)⁻¹`. -/
def launchKernel (d : Fin 3 → ℝ) (e ψz : E3 → E3) (A : ℝ × ℝ × ℝ → ℝ) (y : E3) : ℝ :=
  launchDens d e ψz y *
    (A (launchCoord d ψz y) + A (flipS (launchCoord d (fun y => -ψz y) y)))

/-- **Headline (K2B-2b).** The near part of a launch-form operator with amplitude `A` on the
two-sided ray is the kernel operator of `launchKernel A`:
`∫_θ ∫_λ ∫_{s>0} [A(θ,λ,s) u(e(s D lv)) + A(θ,λ,-s) u(e(-s D lv))] = ∫_{e(B_ρ)} K_A(y) u(y) dy`,
for any integrable amplitude (both sheets), with values in any real Banach space. -/
theorem integral_twoSheet_eq_launchKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : Fin 3 → ℝ} (hd : ∀ i, d i ≠ 0) {e ψz : E3 → E3} {ρ : ℝ}
    (he : ∀ w ∈ ball (0 : E3) ρ, DifferentiableAt ℝ e w)
    (hJ : ∀ w ∈ ball (0 : E3) ρ, (fderiv ℝ e w).det ≠ 0)
    (hinv : ∀ w ∈ ball (0 : E3) ρ, ψz (e w) = w) (hψ : Measurable ψz)
    {A : ℝ × ℝ × ℝ → ℝ} (hA : Measurable A) {u : E3 → E} (hu : StronglyMeasurable u)
    (hpos : Integrable (fun q => A q • u (curvePt d e q)) (launchVol.restrict (nearDom d ρ)))
    (hneg : Integrable (fun q => A (flipS q) • u (e (-diagLin d (launchPt q))))
      (launchVol.restrict (nearDom d ρ))) :
    (∫ q in nearDom d ρ, A q • u (curvePt d e q) ∂launchVol) +
        ∫ q in nearDom d ρ, A (flipS q) • u (e (-diagLin d (launchPt q))) ∂launchVol =
      ∫ y in e '' ball (0 : E3) ρ, launchKernel d e ψz A y • u y := by
  have hΦ1 : StronglyMeasurable fun p : (ℝ × ℝ × ℝ) × E3 => A p.1 • u p.2 :=
    (hA.comp measurable_fst).stronglyMeasurable.smul (hu.comp_measurable measurable_snd)
  have hΦ2 : StronglyMeasurable fun p : (ℝ × ℝ × ℝ) × E3 => A (flipS p.1) • u p.2 :=
    ((hA.comp measurable_flipS).comp measurable_fst).stronglyMeasurable.smul
      (hu.comp_measurable measurable_snd)
  have e1 := integral_launch_eq_kernel hd he hJ hinv hψ hΦ1
  have e2 := integral_launch_neg_eq_kernel hd he hJ hinv hψ hΦ2
  have i1 := integrable_kernel_of_launch hd he hJ hinv hψ hΦ1 hpos
  have i2 := integrable_kernel_of_launch_neg hd he hJ hinv hψ hΦ2 hneg
  simp only at e1 e2 i1 i2
  rw [e1, e2, ← integral_add i1 i2]
  refine setIntegral_congr_fun (measurableSet_image_ball he hinv) fun y _ => ?_
  simp only [launchKernel, smul_smul, ← add_smul, mul_add]

/-- **The `6 × 6` kernel.** For amplitudes `A i j` (for `N`: `W′ · a · p_i · q_j`, the launch
weight times the conjugation/region factor times the launch and arrival tensor components) and a
`6`-component field `u`, each component of the launch-form operator is
`∑_j ∫ launchKernel (A i j) (y) • u_j(y) dy`. -/
theorem integral_launch6_eq_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : Fin 3 → ℝ} (hd : ∀ i, d i ≠ 0) {e ψz : E3 → E3} {ρ : ℝ}
    (he : ∀ w ∈ ball (0 : E3) ρ, DifferentiableAt ℝ e w)
    (hJ : ∀ w ∈ ball (0 : E3) ρ, (fderiv ℝ e w).det ≠ 0)
    (hinv : ∀ w ∈ ball (0 : E3) ρ, ψz (e w) = w) (hψ : Measurable ψz)
    {A : Fin 6 → Fin 6 → ℝ × ℝ × ℝ → ℝ} (hA : ∀ i j, Measurable (A i j))
    {u : Fin 6 → E3 → E} (hu : ∀ j, StronglyMeasurable (u j))
    (hpos : ∀ i j, Integrable (fun q => A i j q • u j (curvePt d e q))
      (launchVol.restrict (nearDom d ρ)))
    (hneg : ∀ i j, Integrable (fun q => A i j (flipS q) • u j (e (-diagLin d (launchPt q))))
      (launchVol.restrict (nearDom d ρ))) (i : Fin 6) :
    ∑ j, ((∫ q in nearDom d ρ, A i j q • u j (curvePt d e q) ∂launchVol) +
        ∫ q in nearDom d ρ, A i j (flipS q) • u j (e (-diagLin d (launchPt q))) ∂launchVol) =
      ∑ j, ∫ y in e '' ball (0 : E3) ρ, launchKernel d e ψz (A i j) y • u j y :=
  Finset.sum_congr rfl fun j _ =>
    integral_twoSheet_eq_launchKernel hd he hJ hinv hψ (hA i j) (hu j) (hpos i j) (hneg i j)

end MathlibExt.Analysis.Scattering.LaunchKernelCoV3D
