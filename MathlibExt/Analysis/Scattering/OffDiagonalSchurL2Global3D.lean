/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D
public import MathlibExt.Analysis.Scattering.DiagonalVanishingKernelL2ToH1_3D

/-!
# Kernels `c(x, y) |x - y|⁻²` with `c` rough on the diagonal, as operators on `L²(ℝ³)` (BR-11b-5)

`DiagonalVanishingKernelL2ToH1_3D` (#1539) proves the `L² → H¹` bound for
`R u(x) = ∫ c(x, y) |x - y|⁻² u(y) dy` when `c` vanishes on the diagonal and is differentiable
**everywhere**. The remainder amplitude of the curved X-ray kernel (#1546) is not: for straight
lines and the weight `1 + t` it is `|x - y|`. Here `c` is only asked to be `C¹` **off the
diagonal**.

* `SchurKernel`, `SchurKernel.op`, `SchurKernel.norm_op_le`, `SchurKernel.op_ae`: a real measurable
  kernel with `|G(x, y)| ≤ k(x - y)`, `k` integrable, is a bounded operator on `L²(ℝ³; ℂ)` with norm
  at most `∫ k`, and `(T u)(x) = ∫ G(x, y) u(y) dy` for almost every `x`.
* `integral_deriv_mul_singular`: integration by parts against a kernel that is `O(|x - y|⁻¹)` with
  derivative `O(|x - y|⁻²)`, for bounded test functions on all of `ℝ³`. The kernel is multiplied by
  `1 - β((n + 1)(x - y))`, `β` a bump; the extra term is `O(|x - y|⁻²)` uniformly in `n` and
  disappears by dominated convergence.
* `OffDiagAmplitude c c' C₀ C₁ D`: `|c| ≤ C₀ |x - y|`, `x`-derivative `c'` with `|c'| ≤ C₁` for
  `x ≠ y`, both zero for `|x - y| ≥ D`. Then `norm_op_le`: `‖R u‖ ≤ 4πD² C₀ ‖u‖`;
  `inner_op_lineDeriv`, `weak_bound`: for every Schwartz `ψ`, `⟨R u, ∂ᵥψ⟩ = -⟨Dᵥ u, ψ⟩` and
  `|⟨∂ᵥψ, R u⟩| ≤ 4πD (C₁ + 2C₀) ‖v‖ ‖u‖ ‖ψ‖`.
* `OffDiagAmplitude.abs_re_inner_le`: if both `c(x, y)` and `c(y, x)` are such amplitudes, the
  symmetric part `(R + R*)/2` is the operator with amplitude `(c(x, y) + c(y, x))/2`, and
  `norm_inner_le_halfSobolev_of_weak` (#1548) gives
  `|Re⟨R f, f⟩| ≤ 4πD √(λ(D C₀)² + 3(C₁ + 2C₀)²/4) ∫ |𝓕f|² / √(λ + π²|ξ|²)` for Schwartz `f`.
* `offDiagAmplitude_cutAmp`, `exists_op_cutAmp_absorbed` (headline): an amplitude known only for
  `x ≠ y` in a ball `B(z₀, L)`, with `|a| ≤ C₀ |x - y|` and full derivative at most `C₁`, cut off by
  `χ(x) χ(y)` with `|Dχ| ≤ M/L`, satisfies all this with `C₁ + 4MC₀` in place of `C₁` and `D = 3L`.
  So the constant in front of the `H^{-1/2}` form is `O(L)` as `L → 0`.

## Scope

* Only the part of the kernel that vanishes on the diagonal. The part `b(x, ω) |x - y|⁻²` is a
  variable-coefficient operator of order `-1` that is not small in this way (#1542, BR-11b-6).
* `exists_op_cutAmp_absorbed` has the hypotheses that #1546 proves for its `c_diag` near one base
  point, but #1546 is on another branch and is **not** imported: the two are not composed here.
* The kernel is cut off in `x` and `y`. Nothing is said about the kernel away from the diagonal, the
  cap, or `LensCapCoercivity` (#1541). Constants are not sharp.

The mathematics is classical (Schur test, weakly singular kernels); no novelty is claimed.

## References

* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., Princeton University
  Press 1995, Chapter 0 (Schur test, generalized Young inequality).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D
open MathlibExt.Analysis.Scattering.DiagonalVanishingKernelL2ToH1_3D
  (kerE dkerE invSqProfile integral_invSq_ball abs_dkerE_le)
open MeasureTheory Real SchwartzMap LineDeriv Filter Topology Metric
open scoped ComplexInnerProductSpace ComplexConjugate

local notation "L2" => Lp (α := E3) ℂ 2

/-! ## Schur test in convolution form -/

/-- `k(x - y) h(y)` is integrable on `ℝ³ × ℝ³`, with integral `∫ k ∫ h`. -/
theorem integrable_shear {k h : E3 → ℝ} (hk : Integrable k) (hh : Integrable h) :
    Integrable (fun p : E3 × E3 => k (p.1 - p.2) * h p.2) (volume.prod volume) ∧
      ∫ p : E3 × E3, k (p.1 - p.2) * h p.2 ∂(volume.prod volume) = (∫ z, k z) * ∫ z, h z := by
  have h1 : Integrable (fun p : E3 × E3 => k (p.1 - p.2) * h p.2) (volume.prod volume) := by
    have := hh.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hk
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp [mul_comm]
  refine ⟨h1, ?_⟩
  rw [integral_prod_symm _ h1]
  simp only [integral_mul_const, integral_sub_right_eq_self k, integral_const_mul]

/-- `k(x - y) h(x)` is integrable on `ℝ³ × ℝ³`, with integral `∫ k ∫ h`. -/
theorem integrable_shear' {k h : E3 → ℝ} (hk : Integrable k) (hh : Integrable h) :
    Integrable (fun p : E3 × E3 => k (p.1 - p.2) * h p.1) (volume.prod volume) ∧
      ∫ p : E3 × E3, k (p.1 - p.2) * h p.1 ∂(volume.prod volume) = (∫ z, k z) * ∫ z, h z := by
  obtain ⟨h1, h2⟩ := integrable_shear (k := fun z => k (-z)) hk.comp_neg hh
  have h3 := h1.swap
  have e : ((fun p : E3 × E3 => k (-(p.1 - p.2)) * h p.2) ∘ Prod.swap) =
      fun p : E3 × E3 => k (p.1 - p.2) * h p.1 := by
    funext p; simp
  rw [e] at h3
  refine ⟨h3, ?_⟩
  rw [integral_neg_eq_self k] at h2
  rw [← h2, ← integral_prod_swap]
  simp

/-- Optimising `ab ≤ (t a² + t⁻¹ b²)/2` over `t`. -/
theorem le_mul_of_forall_scale {X K p q : ℝ} (hK : 0 ≤ K) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ∀ a : ℝ, 0 < a → X ≤ K * ((a * p ^ 2 + a⁻¹ * q ^ 2) / 2)) : X ≤ K * (p * q) := by
  have h1 : ∀ᶠ e : ℝ in 𝓝[>] 0, X ≤ K * ((p + e) * (q + e)) := by
    filter_upwards [self_mem_nhdsWithin] with e he
    have he : 0 < e := he
    refine (h ((q + e) / (p + e)) (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ hK)
    have e1 : (q + e) / (p + e) * p ^ 2 ≤ (p + e) * (q + e) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : p ^ 2 ≤ (p + e) ^ 2 := by gcongr; linarith
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ q + e)]
    have e2 : ((q + e) / (p + e))⁻¹ * q ^ 2 ≤ (p + e) * (q + e) := by
      rw [inv_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : q ^ 2 ≤ (q + e) ^ 2 := by gcongr; linarith
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ p + e)]
    linarith
  have h2 : Tendsto (fun e : ℝ => K * ((p + e) * (q + e))) (𝓝[>] 0) (𝓝 (K * (p * q))) :=
    ((by fun_prop : Continuous fun e : ℝ => K * ((p + e) * (q + e))).tendsto' 0 _
      (by simp)).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto h2 h1

/-- A real kernel dominated by an integrable convolution profile. -/
structure SchurKernel (G : E3 → E3 → ℝ) (k : E3 → ℝ) : Prop where
  meas : Measurable fun p : E3 × E3 => G p.1 p.2
  int : Integrable k
  le : ∀ x y, |G x y| ≤ k (x - y)

variable {G : E3 → E3 → ℝ} {k : E3 → ℝ}

theorem SchurKernel.nonneg (hG : SchurKernel G k) (z : E3) : 0 ≤ k z := by
  simpa using (abs_nonneg _).trans (hG.le z 0)

/-- The integrand of the form of the kernel `G`. -/
def formFun (G : E3 → E3 → ℝ) (u v : E3 → ℂ) (p : E3 × E3) : ℂ :=
  (G p.1 p.2 : ℂ) * (conj (u p.2) * v p.1)

theorem SchurKernel.form_bound (hG : SchurKernel G k) (u v : L2) :
    Integrable (formFun G u v) (volume.prod volume) ∧
      ‖∫ p, formFun G u v p ∂(volume.prod volume)‖ ≤ (∫ z, k z) * (‖u‖ * ‖v‖) := by
  have hu := integrable_norm_sq_L2 u
  have hv := integrable_norm_sq_L2 v
  have hm : AEStronglyMeasurable (formFun G u v) (volume.prod volume) := by
    unfold formFun
    refine (Complex.measurable_ofReal.comp hG.meas).aestronglyMeasurable.mul ?_
    exact ((Complex.continuous_conj.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u)).comp_snd).mul (Lp.aestronglyMeasurable v).comp_fst
  have hb : ∀ a : ℝ, 0 < a → ∀ p, ‖formFun G u v p‖ ≤
      a / 2 * (k (p.1 - p.2) * ‖u p.2‖ ^ 2) + a⁻¹ / 2 * (k (p.1 - p.2) * ‖v p.1‖ ^ 2) := by
    intro a ha p
    rw [formFun, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hG.le p.1 p.2
    have h2 : ‖u p.2‖ * ‖v p.1‖ ≤ a / 2 * ‖u p.2‖ ^ 2 + a⁻¹ / 2 * ‖v p.1‖ ^ 2 := by
      have : 0 ≤ a⁻¹ / 2 * (a * ‖u p.2‖ - ‖v p.1‖) ^ 2 := by positivity
      have e : a⁻¹ / 2 * (a * ‖u p.2‖ - ‖v p.1‖) ^ 2 =
          a / 2 * ‖u p.2‖ ^ 2 + a⁻¹ / 2 * ‖v p.1‖ ^ 2 - ‖u p.2‖ * ‖v p.1‖ := by
        field_simp; ring
      linarith
    calc _ ≤ k (p.1 - p.2) * (a / 2 * ‖u p.2‖ ^ 2 + a⁻¹ / 2 * ‖v p.1‖ ^ 2) :=
          mul_le_mul h1 h2 (by positivity) (hG.nonneg _)
      _ = _ := by ring
  obtain ⟨i1, e1⟩ := integrable_shear hG.int hu
  obtain ⟨i2, e2⟩ := integrable_shear' hG.int hv
  have hI : ∀ a : ℝ, Integrable (fun p : E3 × E3 => a / 2 * (k (p.1 - p.2) * ‖u p.2‖ ^ 2) +
      a⁻¹ / 2 * (k (p.1 - p.2) * ‖v p.1‖ ^ 2)) (volume.prod volume) := fun a =>
    (i1.const_mul _).add (i2.const_mul _)
  refine ⟨(hI 1).mono' hm (Eventually.of_forall (hb 1 one_pos)), ?_⟩
  refine le_mul_of_forall_scale (integral_nonneg hG.nonneg) (norm_nonneg _) (norm_nonneg _)
    fun a ha => ?_
  refine (norm_integral_le_of_norm_le (hI a) (Eventually.of_forall (hb a ha))).trans_eq ?_
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    e1, e2, ← norm_sq_L2, ← norm_sq_L2]
  ring

/-- The form of the kernel, conjugate linear in `u` and linear in `v`. -/
def SchurKernel.form (hG : SchurKernel G k) : L2 →L⋆[ℂ] L2 →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
      (fun u v : L2 => ∫ p, formFun G u v p ∂(volume.prod volume))
      (fun u u' v => by
        rw [← integral_add (hG.form_bound u v).1 (hG.form_bound u' v).1]
        refine integral_congr_ae ?_
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add u u')] with p hp
        simp only [formFun, hp, Pi.add_apply, map_add]; ring)
      (fun a u v => by
        rw [← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_smul a u)] with p hp
        simp only [formFun, hp, Pi.smul_apply, smul_eq_mul, map_mul]; ring)
      (fun u v v' => by
        rw [← integral_add (hG.form_bound u v).1 (hG.form_bound u v').1]
        refine integral_congr_ae ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add v v')] with p hp
        simp only [formFun, hp, Pi.add_apply]; ring)
      (fun a u v => by
        rw [← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul a v)] with p hp
        simp only [formFun, hp, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring))
    (∫ z, k z) (fun u v => by
      rw [mul_assoc]; exact (hG.form_bound u v).2)

/-- The bounded operator on `L²(ℝ³; ℂ)` with kernel `G`. -/
def SchurKernel.op (hG : SchurKernel G k) : L2 →L[ℂ] L2 :=
  InnerProductSpace.continuousLinearMapOfBilin hG.form

theorem SchurKernel.inner_op (hG : SchurKernel G k) (u v : L2) :
    ⟪hG.op u, v⟫ = ∫ p, formFun G u v p ∂(volume.prod volume) := by
  rw [SchurKernel.op, InnerProductSpace.continuousLinearMapOfBilin_apply]; rfl

theorem SchurKernel.norm_inner_op_le (hG : SchurKernel G k) (u v : L2) :
    ‖⟪hG.op u, v⟫‖ ≤ (∫ z, k z) * (‖u‖ * ‖v‖) := by
  rw [hG.inner_op]; exact (hG.form_bound u v).2

/-- **Schur bound**: the operator norm is at most the integral of the profile. -/
theorem SchurKernel.norm_op_le (hG : SchurKernel G k) (u : L2) :
    ‖hG.op u‖ ≤ (∫ z, k z) * ‖u‖ := by
  have h := hG.norm_inner_op_le u (hG.op u)
  rw [norm_inner_self_L2] at h
  by_cases h0 : ‖hG.op u‖ = 0
  · rw [h0]; exact mul_nonneg (integral_nonneg hG.nonneg) (norm_nonneg _)
  · have hp : 0 < ‖hG.op u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    refine le_of_mul_le_mul_right ?_ hp
    calc _ = ‖hG.op u‖ ^ 2 := by ring
      _ ≤ _ := h
      _ = _ := by ring

/-- **Kernel formula**: `(T u)(x) = ∫ G(x, y) u(y) dy` for almost every `x`. -/
theorem SchurKernel.op_ae (hG : SchurKernel G k) (u : L2) :
    hG.op u =ᵐ[volume] fun x => ∫ y, (G x y : ℂ) * u y := by
  have key : ∀ s : Set E3, MeasurableSet s → volume s < ⊤ →
      IntegrableOn (fun x => ∫ y, (G x y : ℂ) * u y) s ∧
        ∫ x in s, hG.op u x = ∫ x in s, ∫ y, (G x y : ℂ) * u y := by
    intro s hs hsf
    set w : L2 := indicatorConstLp 2 hs hsf.ne (1 : ℂ)
    have hw : (w : E3 → ℂ) =ᵐ[volume] s.indicator fun _ => 1 := indicatorConstLp_coeFn
    have e0 : (fun p : E3 × E3 => conj (formFun G u w p)) =ᵐ[volume.prod volume]
        fun p => s.indicator (fun _ => (1 : ℂ)) p.1 * ((G p.1 p.2 : ℂ) * u p.2) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hw] with p hp
      simp only [formFun, hp, map_mul, Complex.conj_ofReal, Complex.conj_conj]
      by_cases h : p.1 ∈ s <;> simp [h]
    have hi : Integrable (fun p : E3 × E3 =>
        s.indicator (fun _ => (1 : ℂ)) p.1 * ((G p.1 p.2 : ℂ) * u p.2)) (volume.prod volume) :=
      (((LinearIsometryEquiv.integrable_comp_iff
        (Complex.conjLIE)).2 (hG.form_bound u w).1)).congr e0
    have e1 : ∀ x, ∫ y, s.indicator (fun _ => (1 : ℂ)) x * ((G x y : ℂ) * u y) =
        s.indicator (fun x => ∫ y, (G x y : ℂ) * u y) x := fun x => by
      rw [integral_const_mul]; by_cases h : x ∈ s <;> simp [h]
    constructor
    · have := hi.integral_prod_left
      simp only [e1] at this
      exact (integrable_indicator_iff hs).1 this
    · rw [← L2.inner_indicatorConstLp_one hs hsf.ne (hG.op u), ← inner_conj_symm, hG.inner_op,
        ← integral_conj, integral_congr_ae e0, integral_prod _ hi]
      simp only [e1]
      rw [integral_indicator hs]
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun s hs hsf => ?_)
    (fun s hs hsf => (key s hs hsf).1) fun s hs hsf => (key s hs hsf).2
  have : Fact (volume s < ⊤) := ⟨hsf⟩
  exact ((Lp.memLp (hG.op u)).restrict s).integrable (by norm_num)
/-! ## Integration by parts against a kernel singular at one point -/

/-- The profile `|z|⁻²` on the ball of radius `D`. -/
def prof (D : ℝ) (z : E3) : ℝ := invSqProfile D ‖z‖

theorem prof_nonneg (D : ℝ) (z : E3) : 0 ≤ prof D z := by
  unfold prof invSqProfile
  exact Set.indicator_nonneg (fun _ _ => by positivity) _

theorem prof_eq {D : ℝ} {z : E3} (h : ‖z‖ < D) : prof D z = (‖z‖ ^ 2)⁻¹ := by
  simp [prof, invSqProfile, Set.indicator, h]

/-- The cut-off that removes the ball of radius `1 / (n + 1)` about `y`. -/
def hole (y : E3) (n : ℕ) (x : E3) : ℝ :=
  1 - (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : E3)) (((n : ℝ) + 1) • (x - y))

theorem hole_near {y x : E3} {n : ℕ} (h : ((n : ℝ) + 1) * ‖x - y‖ ≤ 1) : hole y n x = 0 := by
  rw [hole, ContDiffBump.one_of_mem_closedBall, sub_self]
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact h

theorem hole_far {y x : E3} {n : ℕ} (h : 2 ≤ ((n : ℝ) + 1) * ‖x - y‖) : hole y n x = 1 := by
  rw [hole, ContDiffBump.zero_of_le_dist, sub_zero]
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact h

theorem abs_hole_le (y : E3) (n : ℕ) (x : E3) : |hole y n x| ≤ 1 := by
  rw [hole, abs_le]
  constructor <;> linarith [ContDiffBump.nonneg (⟨1, 2, one_pos, one_lt_two⟩ :
    ContDiffBump (0 : E3)) (x := ((n : ℝ) + 1) • (x - y)), ContDiffBump.le_one (⟨1, 2, one_pos,
    one_lt_two⟩ : ContDiffBump (0 : E3)) (x := ((n : ℝ) + 1) • (x - y))]

theorem contDiff_hole (y : E3) (n : ℕ) : ContDiff ℝ 1 (hole y n) := by
  unfold hole
  exact contDiff_const.sub ((ContDiffBump.contDiff _).comp (by fun_prop))

/-- **The derivative of the cut-off is `O(1/|x - y|)`, uniformly in `n`**, and it vanishes near
`y` and at distance more than `2/(n + 1)`. -/
theorem exists_hole_deriv_bound : ∃ M, 0 ≤ M ∧ ∀ (y : E3) (n : ℕ) (x : E3),
    ‖fderiv ℝ (hole y n) x‖ * ‖x - y‖ ≤ M ∧
      (2 < ((n : ℝ) + 1) * ‖x - y‖ → fderiv ℝ (hole y n) x = 0) := by
  set β : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩ with hβ
  obtain ⟨M, hM⟩ := (β.contDiff (n := 1)).continuous_fderiv (by norm_num)
    |>.bounded_above_of_compact_support (β.hasCompactSupport.fderiv ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M * 2, by positivity, fun y n x => ?_⟩
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfar : 2 < ((n : ℝ) + 1) * ‖x - y‖ → fderiv ℝ (hole y n) x = 0 := by
    intro h
    have ho : ∀ᶠ z in 𝓝 x, 2 < ((n : ℝ) + 1) * ‖z - y‖ :=
      (by fun_prop : Continuous fun z : E3 => ((n : ℝ) + 1) * ‖z - y‖).continuousAt.eventually
        (lt_mem_nhds h)
    have : hole y n =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [ho] with z hz using hole_far hz.le
    rw [this.fderiv_eq]; simp
  refine ⟨?_, hfar⟩
  by_cases h : 2 < ((n : ℝ) + 1) * ‖x - y‖
  · rw [hfar h, norm_zero, zero_mul]; positivity
  · rw [not_lt] at h
    have h1 : HasFDerivAt (fun x : E3 => ((n : ℝ) + 1) • (x - y))
        (((n : ℝ) + 1) • ContinuousLinearMap.id ℝ E3) x :=
      ((hasFDerivAt_id x).sub_const y).fun_const_smul ((n : ℝ) + 1)
    have h2 := ((β.contDiff (n := 1)).differentiable (by norm_num)
      (((n : ℝ) + 1) • (x - y))).hasFDerivAt.comp x h1
    have h3 : HasFDerivAt (hole y n) _ x := h2.const_sub 1
    rw [h3.fderiv, norm_neg]
    have h4 : ‖(fderiv ℝ β (((n : ℝ) + 1) • (x - y))).comp
        (((n : ℝ) + 1) • ContinuousLinearMap.id ℝ E3)‖ ≤ M * ((n : ℝ) + 1) := by
      rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul,
        Real.norm_of_nonneg hn.le, mul_comm]
      gcongr; exact hM _
    calc _ ≤ M * ((n : ℝ) + 1) * ‖x - y‖ := by gcongr
      _ = M * (((n : ℝ) + 1) * ‖x - y‖) := by ring
      _ ≤ _ := by gcongr

/-- **Integration by parts through a point singularity.** `K` is `O(|x - y|⁻¹)` with derivative
`K'` along `v` off `y` that is `O(|x - y|⁻²)`, both zero at distance `≥ D`. Then no boundary term
appears at `y`. No regularity at `y` is asked for. -/
theorem integral_deriv_mul_singular {K K' : E3 → ℝ} {y v : E3} {A₀ A₁ D : ℝ} (hD : 0 < D)
    (hA₀ : 0 ≤ A₀) (hKm : Measurable K) (hKm' : Measurable K')
    (hd : ∀ x, x ≠ y → HasLineDerivAt ℝ K (K' x) x v)
    (hK : ∀ x, |K x| ≤ A₀ * (‖x - y‖ * prof D (x - y))) (hK' : ∀ x, |K' x| ≤ A₁ * prof D (x - y))
    {φ φ' : E3 → ℂ} (hφ : ∀ x, HasLineDerivAt ℝ φ (φ' x) x v) (hφc : Continuous φ)
    (hφc' : Continuous φ') {B : ℝ} (hB : ∀ x, ‖φ x‖ ≤ B) (hB' : ∀ x, ‖φ' x‖ ≤ B) :
    ∫ x, (K x : ℂ) * φ' x = - ∫ x, (K' x : ℂ) * φ x := by
  obtain ⟨M, hM0, hM⟩ := exists_hole_deriv_bound
  have hpi : Integrable (fun x => prof D (x - y)) := (integral_invSq_ball D hD).1.comp_sub_right y
  have hKy : K y = 0 := by simpa using hK y
  have hKy' : K' y = 0 := by simpa [prof, invSqProfile, Set.indicator, hD] using hK' y
  have hrp : ∀ x, ‖x - y‖ * prof D (x - y) ≤ D * prof D (x - y) := fun x => by
    by_cases h : ‖x - y‖ < D
    · exact mul_le_mul_of_nonneg_right h.le (prof_nonneg _ _)
    · simp [prof, invSqProfile, Set.indicator, h]
  set F : ℕ → E3 → ℝ := fun n x => K x * hole y n x with hF
  set F' : ℕ → E3 → ℝ := fun n x => K' x * hole y n x + K x * fderiv ℝ (hole y n) x v with hF'
  have hFb : ∀ n x, |F n x| ≤ A₀ * D * prof D (x - y) := fun n x => by
    rw [hF]; simp only; rw [abs_mul]
    calc _ ≤ |K x| * 1 := by gcongr; exact abs_hole_le _ _ _
      _ ≤ A₀ * (D * prof D (x - y)) := by
          rw [mul_one]; exact (hK x).trans (mul_le_mul_of_nonneg_left (hrp x) hA₀)
      _ = _ := by ring
  have hFb' : ∀ n x, |F' n x| ≤ (A₁ + A₀ * M * ‖v‖) * prof D (x - y) := fun n x => by
    have h1 : |K' x * hole y n x| ≤ A₁ * prof D (x - y) := by
      rw [abs_mul]
      calc _ ≤ |K' x| * 1 := by gcongr; exact abs_hole_le _ _ _
        _ ≤ _ := by rw [mul_one]; exact hK' x
    have h2 : |K x * fderiv ℝ (hole y n) x v| ≤ A₀ * M * ‖v‖ * prof D (x - y) := by
      rw [abs_mul]
      have h3 : |fderiv ℝ (hole y n) x v| ≤ ‖fderiv ℝ (hole y n) x‖ * ‖v‖ :=
        (fderiv ℝ (hole y n) x).le_opNorm v
      calc _ ≤ A₀ * (‖x - y‖ * prof D (x - y)) * (‖fderiv ℝ (hole y n) x‖ * ‖v‖) :=
            mul_le_mul (hK x) h3 (abs_nonneg _) ((abs_nonneg _).trans (hK x))
        _ = A₀ * ‖v‖ * prof D (x - y) * (‖fderiv ℝ (hole y n) x‖ * ‖x - y‖) := by ring
        _ ≤ A₀ * ‖v‖ * prof D (x - y) * M :=
            mul_le_mul_of_nonneg_left (hM y n x).1
              (mul_nonneg (by positivity) (prof_nonneg _ _))
        _ = _ := by ring
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ A₁ * prof D (x - y) + A₀ * M * ‖v‖ * prof D (x - y) := add_le_add h1 h2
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
      have e : F' n x = 0 := by simp [hF', hKy, hKy']
      rw [e]
      exact (((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq h0).hasLineDerivAt v).congr_deriv
        (by simp)
    · have h1 := hd x hx
      have h2 := ((contDiff_hole y n).differentiable (by norm_num) x).hasFDerivAt.hasLineDerivAt v
      have h3 := HasDerivAt.mul h1 h2
      refine (h3.congr_deriv ?_ : HasLineDerivAt ℝ (F n) (F' n x) x v)
      simp [hF']
  have hbd : ∀ {f : E3 → ℝ} {g : E3 → ℂ} {a : ℝ}, Measurable f → Continuous g →
      (∀ x, |f x| ≤ a * prof D (x - y)) → (∀ x, ‖g x‖ ≤ B) →
      Integrable (fun x => (f x : ℂ) * g x) ∧ ∀ x, ‖(f x : ℂ) * g x‖ ≤ a * prof D (x - y) * B := by
    intro f g a hf hg h1 h2
    have h : ∀ x, ‖(f x : ℂ) * g x‖ ≤ a * prof D (x - y) * B := fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (h1 x) (h2 x) (norm_nonneg _) ((abs_nonneg _).trans (h1 x))
    exact ⟨((hpi.const_mul a).mul_const B).mono'
      ((Complex.measurable_ofReal.comp hf).mul hg.measurable).aestronglyMeasurable
      (Eventually.of_forall h), h⟩
  have hibp : ∀ n, ∫ x, (F n x : ℂ) * φ' x = - ∫ x, (F' n x : ℂ) * φ x := by
    intro n
    have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := (volume : Measure E3)) (B := ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)) (v := v)
      (f := F n) (f' := F' n) (g := φ) (g' := φ')
      (by simpa using (hbd (hFm' n) hφc (hFb' n) hB).1)
      (by simpa using (hbd (hFm n) hφc' (hFb n) hB').1)
      (by simpa using (hbd (hFm n) hφc (hFb n) hB).1) (fun x _ => hFd n x) (fun x _ => hφ x)
    simpa using h
  have hhl : ∀ x, x ≠ y → ∀ᶠ n : ℕ in atTop, 2 < ((n : ℝ) + 1) * ‖x - y‖ := fun x hx => by
    have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (2 / ‖x - y‖)]
      with n hn
    rw [div_lt_iff₀ hr] at hn; nlinarith
  have hne : ∀ᵐ x : E3, x ≠ y := by simp [ae_iff, measure_singleton]
  have l1 : Tendsto (fun n => ∫ x, (F n x : ℂ) * φ' x) atTop (𝓝 (∫ x, (K x : ℂ) * φ' x)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (hbd (hFm n) hφc' (hFb n) hB').1.aestronglyMeasurable)
      ((hpi.const_mul (A₀ * D)).mul_const B)
      (fun n => Eventually.of_forall (hbd (hFm n) hφc' (hFb n) hB').2) ?_
    filter_upwards [hne] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hhl x hx] with n hn
    simp only [hF]; rw [hole_far hn.le, mul_one]
  have l2 : Tendsto (fun n => ∫ x, (F' n x : ℂ) * φ x) atTop (𝓝 (∫ x, (K' x : ℂ) * φ x)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (hbd (hFm' n) hφc (hFb' n) hB).1.aestronglyMeasurable)
      ((hpi.const_mul (A₁ + A₀ * M * ‖v‖)).mul_const B)
      (fun n => Eventually.of_forall (hbd (hFm' n) hφc (hFb' n) hB).2) ?_
    filter_upwards [hne] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hhl x hx] with n hn
    simp only [hF']; rw [hole_far hn.le, (hM y n x).2 hn]; simp
  refine tendsto_nhds_unique l1 ?_
  simp only [hibp]; exact l2.neg

/-! ## Amplitudes that vanish on the diagonal and are `C¹` off it -/

/-- `c` vanishes on the diagonal at linear rate `C₀`, is differentiable in `x` **off the diagonal
only**, with derivative `c'` bounded by `C₁`, and both vanish at distance `≥ D`. -/
structure OffDiagAmplitude (c : E3 → E3 → ℝ) (c' : E3 → E3 → (E3 →L[ℝ] ℝ)) (C₀ C₁ D : ℝ) :
    Prop where
  D_pos : 0 < D
  C₀_nonneg : 0 ≤ C₀
  C₁_nonneg : 0 ≤ C₁
  meas : Measurable fun p : E3 × E3 => c p.1 p.2
  meas' : ∀ v, Measurable fun p : E3 × E3 => c' p.1 p.2 v
  deriv : ∀ x y, x ≠ y → HasFDerivAt (fun x => c x y) (c' x y) x
  le : ∀ x y, |c x y| ≤ C₀ * ‖x - y‖
  le' : ∀ x y, x ≠ y → ‖c' x y‖ ≤ C₁
  supp : ∀ x y, D ≤ ‖x - y‖ → c x y = 0 ∧ c' x y = 0

theorem integral_prof {D : ℝ} (hD : 0 < D) :
    Integrable (prof D) ∧ ∫ z, prof D z = 4 * π * D := integral_invSq_ball D hD

namespace OffDiagAmplitude

variable {c : E3 → E3 → ℝ} {c' : E3 → E3 → (E3 →L[ℝ] ℝ)} {C₀ C₁ D : ℝ}

theorem kerE_le (h : OffDiagAmplitude c c' C₀ C₁ D) (x y : E3) :
    |kerE c 0 x y| ≤ C₀ * (‖x - y‖ * prof D (x - y)) := by
  by_cases hr : ‖x - y‖ < D
  · rw [kerE, prof_eq hr, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (‖x - y‖ ^ 2 + 0 ^ 2)⁻¹),
      zero_pow two_ne_zero, add_zero, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.le x y) (by positivity)
  · rw [kerE, (h.supp x y (not_lt.1 hr)).1, zero_mul, abs_zero]
    exact mul_nonneg h.C₀_nonneg (mul_nonneg (norm_nonneg _) (prof_nonneg _ _))

theorem dkerE_le (h : OffDiagAmplitude c c' C₀ C₁ D) (v x y : E3) :
    |dkerE c c' v 0 x y| ≤ (C₁ + 2 * C₀) * ‖v‖ * prof D (x - y) := by
  have hC₀ := h.C₀_nonneg
  have hC₁ := h.C₁_nonneg
  have hn : 0 ≤ (C₁ + 2 * C₀) * ‖v‖ * prof D (x - y) :=
    mul_nonneg (by positivity) (prof_nonneg _ _)
  by_cases hxy : x = y
  · subst hxy
    simpa [dkerE] using hn
  by_cases hr : ‖x - y‖ < D
  · rw [prof_eq hr]
    exact abs_dkerE_le v 0 hxy (h.le x y) (h.le' x y hxy)
  · rw [dkerE, (h.supp x y (not_lt.1 hr)).1, (h.supp x y (not_lt.1 hr)).2]
    simpa using hn

theorem measurable_kerE (h : OffDiagAmplitude c c' C₀ C₁ D) :
    Measurable fun p : E3 × E3 => kerE c 0 p.1 p.2 := by
  unfold kerE; exact h.meas.mul (by fun_prop)

theorem measurable_dkerE (h : OffDiagAmplitude c c' C₀ C₁ D) (v : E3) :
    Measurable fun p : E3 × E3 => dkerE c c' v 0 p.1 p.2 := by
  unfold dkerE; exact ((h.meas' v).mul (by fun_prop)).sub (h.meas.mul (by fun_prop))

/-- `c(x, y) |x - y|⁻²` as a Schur kernel. -/
theorem schur (h : OffDiagAmplitude c c' C₀ C₁ D) :
    SchurKernel (kerE c 0) (fun z => C₀ * D * prof D z) where
  meas := h.measurable_kerE
  int := (integral_prof h.D_pos).1.const_mul _
  le x y := by
    refine (h.kerE_le x y).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h.C₀_nonneg
    by_cases hr : ‖x - y‖ < D
    · exact mul_le_mul_of_nonneg_right hr.le (prof_nonneg _ _)
    · simp [prof, invSqProfile, Set.indicator, hr]

/-- The `x`-derivative of the kernel along `v` as a Schur kernel. -/
theorem schur_deriv (h : OffDiagAmplitude c c' C₀ C₁ D) (v : E3) :
    SchurKernel (dkerE c c' v 0) (fun z => (C₁ + 2 * C₀) * ‖v‖ * prof D z) where
  meas := h.measurable_dkerE v
  int := (integral_prof h.D_pos).1.const_mul _
  le := h.dkerE_le v

theorem hasLineDerivAt_kerE_off (h : OffDiagAmplitude c c' C₀ C₁ D) (v : E3) {x y : E3}
    (hxy : x ≠ y) : HasLineDerivAt ℝ (fun x => kerE c 0 x y) (dkerE c c' v 0 x y) x v := by
  have h2 : HasFDerivAt (fun x : E3 => ‖x - y‖ ^ 2 + (0:ℝ) ^ 2)
      (2 • (innerSL ℝ (x - y)).comp (ContinuousLinearMap.id ℝ E3)) x :=
    (((hasFDerivAt_id x).sub_const y).norm_sq).add_const _
  have hq : ‖x - y‖ ^ 2 + (0:ℝ) ^ 2 ≠ 0 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hxy); positivity
  have h5 := ((h.deriv x y hxy).mul ((hasDerivAt_inv hq).comp_hasFDerivAt x h2)).hasLineDerivAt v
  convert h5 using 1
  case e'_9 => rfl
  case e'_10 =>
    unfold dkerE
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
      smul_eq_mul, Function.comp_apply]
    ring

/-- The operator `(R u)(x) = ∫ c(x, y) |x - y|⁻² u(y) dy` on `L²(ℝ³; ℂ)`. -/
def op (h : OffDiagAmplitude c c' C₀ C₁ D) : L2 →L[ℂ] L2 := h.schur.op

/-- The operator with kernel `∂ᵥ (c / |x - y|²)` on `L²(ℝ³; ℂ)`. -/
def derivOp (h : OffDiagAmplitude c c' C₀ C₁ D) (v : E3) : L2 →L[ℂ] L2 := (h.schur_deriv v).op

theorem op_ae (h : OffDiagAmplitude c c' C₀ C₁ D) (u : L2) :
    h.op u =ᵐ[volume] fun x => ∫ y, ((c x y * (‖x - y‖ ^ 2)⁻¹ : ℝ) : ℂ) * u y := by
  refine (h.schur.op_ae u).trans (Eventually.of_forall fun x => ?_)
  simp only [kerE, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]

theorem norm_op_le (h : OffDiagAmplitude c c' C₀ C₁ D) (u : L2) :
    ‖h.op u‖ ≤ 4 * π * D ^ 2 * C₀ * ‖u‖ := by
  refine (h.schur.norm_op_le u).trans_eq ?_
  rw [integral_const_mul, (integral_prof h.D_pos).2]; ring

theorem norm_derivOp_le (h : OffDiagAmplitude c c' C₀ C₁ D) (v : E3) (u : L2) :
    ‖h.derivOp v u‖ ≤ 4 * π * D * (C₁ + 2 * C₀) * ‖v‖ * ‖u‖ := by
  refine ((h.schur_deriv v).norm_op_le u).trans_eq ?_
  rw [integral_const_mul, (integral_prof h.D_pos).2]; ring

/-- **Weak derivative of `R u` on all of `ℝ³`**: against every Schwartz `ψ`,
`⟨R u, ∂ᵥ ψ⟩ = -⟨Dᵥ u, ψ⟩`. -/
theorem inner_op_lineDeriv (h : OffDiagAmplitude c c' C₀ C₁ D) (v : E3) (u : L2)
    (ψ : 𝓢(E3, ℂ)) :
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
  have hI := integral_deriv_mul_singular (K := fun x => kerE c 0 x y)
    (K' := fun x => dkerE c c' v 0 x y) (y := y) (v := v) h.D_pos h.C₀_nonneg
    (h.measurable_kerE.comp (measurable_id.prodMk measurable_const))
    ((h.measurable_dkerE v).comp (measurable_id.prodMk measurable_const))
    (fun x hx => h.hasLineDerivAt_kerE_off v hx) (fun x => h.kerE_le x y)
    (fun x => h.dkerE_le v x y) (φ := ψ)
    (φ' := (∂_{v} ψ : 𝓢(E3, ℂ)))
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

/-- **Weak `H¹` bound**, in the form asked for by `norm_inner_le_halfSobolev_of_weak`. -/
theorem weak_bound (h : OffDiagAmplitude c c' C₀ C₁ D) (v : E3) (u : L2) (ψ : 𝓢(E3, ℂ)) :
    ‖⟪(∂_{v} ψ).toLp 2, h.op u⟫‖ ≤
      4 * π * D * (C₁ + 2 * C₀) * ‖v‖ * ‖u‖ * ‖ψ.toLp 2‖ := by
  rw [norm_inner_symm, h.inner_op_lineDeriv, norm_neg]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (h.norm_derivOp_le v u) (norm_nonneg _))

/-- The transposed kernel gives the adjoint. -/
theorem inner_op_transpose {c₂' : E3 → E3 → (E3 →L[ℝ] ℝ)} (h : OffDiagAmplitude c c' C₀ C₁ D)
    (h₂ : OffDiagAmplitude (fun x y => c y x) c₂' C₀ C₁ D) (u w : L2) :
    ⟪h.op u, w⟫ = ⟪u, h₂.op w⟫ := by
  rw [← inner_conj_symm u, op, op, SchurKernel.inner_op, SchurKernel.inner_op, ← integral_conj,
    ← integral_prod_swap]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [formFun, Prod.fst_swap, Prod.snd_swap, map_mul, Complex.conj_ofReal,
    Complex.conj_conj, kerE, norm_sub_rev p.2 p.1]
  ring

/-- The symmetric part of the amplitude. -/
theorem symm {c₂' : E3 → E3 → (E3 →L[ℝ] ℝ)} (h : OffDiagAmplitude c c' C₀ C₁ D)
    (h₂ : OffDiagAmplitude (fun x y => c y x) c₂' C₀ C₁ D) :
    OffDiagAmplitude (fun x y => (c x y + c y x) / 2)
      (fun x y => (2⁻¹ : ℝ) • (c' x y + c₂' x y)) C₀ C₁ D where
  D_pos := h.D_pos
  C₀_nonneg := h.C₀_nonneg
  C₁_nonneg := h.C₁_nonneg
  meas := (h.meas.add h₂.meas).div_const 2
  meas' v := ((h.meas' v).add (h₂.meas' v)).const_mul (2⁻¹ : ℝ)
  deriv x y hxy := by
    have := ((h.deriv x y hxy).add (h₂.deriv x y hxy)).const_smul (2⁻¹ : ℝ)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp [div_eq_inv_mul]
  le x y := by
    have h1 := h.le x y
    have h2 := h₂.le x y
    rw [abs_div, abs_two, div_le_iff₀ two_pos]
    calc _ ≤ |c x y| + |c y x| := abs_add_le _ _
      _ ≤ _ := by linarith
  le' x y hxy := by
    rw [norm_smul, norm_inv, Real.norm_ofNat]
    have := (norm_add_le (c' x y) (c₂' x y)).trans (add_le_add (h.le' x y hxy) (h₂.le' x y hxy))
    linarith
  supp x y hr := by
    obtain ⟨a1, a2⟩ := h.supp x y hr
    obtain ⟨b1, b2⟩ := h₂.supp x y hr
    simp [a1, a2, b1, b2]

/-- The real part of the form of `R` is the form of the operator with the symmetric part. -/
theorem inner_symm_op {c₂' : E3 → E3 → (E3 →L[ℝ] ℝ)} (h : OffDiagAmplitude c c' C₀ C₁ D)
    (h₂ : OffDiagAmplitude (fun x y => c y x) c₂' C₀ C₁ D) (u w : L2) :
    ⟪(h.symm h₂).op u, w⟫ = (⟪h.op u, w⟫ + ⟪h₂.op u, w⟫) / 2 := by
  rw [op, op, op, SchurKernel.inner_op, SchurKernel.inner_op, SchurKernel.inner_op,
    ← integral_add (h.schur.form_bound u w).1 (h₂.schur.form_bound u w).1, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [formFun, kerE]
  push_cast; ring

/-- The operator of the symmetric part is symmetric. -/
theorem symm_op_symmetric {c₂' : E3 → E3 → (E3 →L[ℝ] ℝ)} (h : OffDiagAmplitude c c' C₀ C₁ D)
    (h₂ : OffDiagAmplitude (fun x y => c y x) c₂' C₀ C₁ D) (u w : L2) :
    ⟪(h.symm h₂).op u, w⟫ = ⟪u, (h.symm h₂).op w⟫ := by
  have hc : ⟪h₂.op u, w⟫ = ⟪u, h.op w⟫ := by
    rw [← inner_conj_symm, ← h.inner_op_transpose h₂, inner_conj_symm]
  rw [h.inner_symm_op h₂, ← inner_conj_symm u, h.inner_symm_op h₂, h.inner_op_transpose h₂, hc,
    map_div₀, map_add, inner_conj_symm, inner_conj_symm, map_ofNat, add_comm]

/-- The form of the symmetric part is the real part of the form of `R`. -/
theorem inner_symm_op_self {c₂' : E3 → E3 → (E3 →L[ℝ] ℝ)} (h : OffDiagAmplitude c c' C₀ C₁ D)
    (h₂ : OffDiagAmplitude (fun x y => c y x) c₂' C₀ C₁ D) (u : L2) :
    ⟪(h.symm h₂).op u, u⟫ = ((⟪h.op u, u⟫).re : ℂ) := by
  have h1 : ⟪h₂.op u, u⟫ = conj ⟪h.op u, u⟫ := by
    rw [h.inner_op_transpose h₂, inner_conj_symm]
  rw [h.inner_symm_op h₂, h1, Complex.add_conj]
  push_cast; ring

/-- `norm_inner_le_halfSobolev_of_weak` applied to the operator of a symmetric amplitude. -/
theorem norm_inner_le (h : OffDiagAmplitude c c' C₀ C₁ D) {lam : ℝ} (hlam : 0 < lam)
    (hsym : ∀ u w, ⟪h.op u, w⟫ = ⟪u, h.op w⟫) (f : 𝓢(E3, ℂ)) :
    ‖⟪h.op (f.toLp 2), f.toLp 2⟫‖ ≤
      4 * π * D * √(lam * (D * C₀) ^ 2 + 3 * (C₁ + 2 * C₀) ^ 2 / 4) *
        ∫ ξ, ‖FourierTransform.fourier (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ := by
  have hD := h.D_pos
  have hC₀ := h.C₀_nonneg
  have hC₁ := h.C₁_nonneg
  have hπ := pi_pos
  have key := norm_inner_le_halfSobolev_of_weak hlam h.op.toLinearMap hsym
    (C₀ := 4 * π * D ^ 2 * C₀) (C₁ := 4 * π * D * (C₁ + 2 * C₀)) (by positivity) h.norm_op_le
    (fun j u ψ => by simpa [ej] using h.weak_bound (ej j) u ψ) f
  have e1 : √(lam * (4 * π * D ^ 2 * C₀) ^ 2 + 3 * (4 * π * D * (C₁ + 2 * C₀)) ^ 2 / 4) =
      4 * π * D * √(lam * (D * C₀) ^ 2 + 3 * (C₁ + 2 * C₀) ^ 2 / 4) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * π * D), ← Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
    congr 1; ring
  rw [e1] at key
  exact key

/-- **Absorption, wired into `norm_inner_le_halfSobolev_of_weak`.** For an amplitude that is only
`C¹` off the diagonal, in `x` and in `y`, and vanishes at linear rate on it, the real part of the
form of `R` is bounded by the `H^{-1/2}` form with a constant `O(D)`. -/
theorem abs_re_inner_le {c₂' : E3 → E3 → (E3 →L[ℝ] ℝ)} (h : OffDiagAmplitude c c' C₀ C₁ D)
    (h₂ : OffDiagAmplitude (fun x y => c y x) c₂' C₀ C₁ D) {lam : ℝ} (hlam : 0 < lam)
    (f : 𝓢(E3, ℂ)) :
    |(⟪h.op (f.toLp 2), f.toLp 2⟫).re| ≤
      4 * π * D * √(lam * (D * C₀) ^ 2 + 3 * (C₁ + 2 * C₀) ^ 2 / 4) *
        ∫ ξ, ‖FourierTransform.fourier (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ := by
  have key := (h.symm h₂).norm_inner_le hlam (h.symm_op_symmetric h₂) f
  rwa [h.inner_symm_op_self h₂, Complex.norm_real, Real.norm_eq_abs] at key

end OffDiagAmplitude

/-! ## Producing amplitudes -/

/-- An amplitude on `E3 × E3` that is `C¹` off the diagonal and supported in a ball gives an
`OffDiagAmplitude`, with `D` any number larger than the diameter of the ball. -/
theorem offDiagAmplitude_of_contDiffAt {a : E3 × E3 → ℝ} {z₀ : E3} {C₀ C₁ L D : ℝ} (hL : 0 < L)
    (hLD : 2 * L < D) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (ha : ∀ p : E3 × E3, p.1 ≠ p.2 → ContDiffAt ℝ 1 a p)
    (h0 : ∀ p, |a p| ≤ C₀ * ‖p.1 - p.2‖)
    (h1 : ∀ p : E3 × E3, p.1 ≠ p.2 → ‖fderiv ℝ a p‖ ≤ C₁)
    (hs : ∀ p : E3 × E3, p.1 ∉ ball z₀ L ∨ p.2 ∉ ball z₀ L → a p = 0) :
    OffDiagAmplitude (fun x y => a (x, y))
      (fun x y => (fderiv ℝ a (x, y)).comp (ContinuousLinearMap.inl ℝ E3 E3)) C₀ C₁ D where
  D_pos := by linarith
  C₀_nonneg := hC₀
  C₁_nonneg := hC₁
  meas := by
    have hU : IsOpen {p : E3 × E3 | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
    classical
    have h2 := ContinuousOn.measurable_piecewise (f := a) (g := fun _ => (0 : ℝ))
      (fun p hp => (ha p hp).continuousAt.continuousWithinAt) continuousOn_const hU.measurableSet
    have e : {p : E3 × E3 | p.1 ≠ p.2}.piecewise a (fun _ => (0 : ℝ)) = a := by
      funext p
      by_cases hp : p.1 = p.2
      · have : a p = 0 := by simpa [hp] using h0 p
        rw [Set.piecewise_eq_of_notMem _ _ _ (by simpa using hp), this]
      · exact Set.piecewise_eq_of_mem _ _ _ hp
    rwa [e] at h2
  meas' v := by
    simp only [ContinuousLinearMap.comp_apply]
    exact (measurable_fderiv_apply_const ℝ a _)
  deriv x y hxy :=
    (((ha (x, y) hxy).differentiableAt (by norm_num)).hasFDerivAt).comp x
      (hasFDerivAt_prodMk_left x y)
  le x y := h0 (x, y)
  le' x y hxy := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc _ ≤ C₁ * 1 := mul_le_mul (h1 (x, y) hxy) (ContinuousLinearMap.norm_inl_le_one ℝ E3 E3)
          (norm_nonneg _) hC₁
      _ = _ := mul_one _
  supp x y hr := by
    have far : ∀ p : E3 × E3, 2 * L < ‖p.1 - p.2‖ → a p = 0 := fun p hp => by
      refine hs p ?_
      by_contra hcon
      rw [not_or, not_not, not_not, mem_ball, mem_ball, dist_eq_norm, dist_eq_norm] at hcon
      have := norm_sub_le (p.1 - z₀) (p.2 - z₀)
      rw [sub_sub_sub_cancel_right] at this
      linarith [hcon.1, hcon.2]
    have hr' : 2 * L < ‖x - y‖ := lt_of_lt_of_le hLD hr
    refine ⟨far (x, y) hr', ?_⟩
    have hev : a =ᶠ[𝓝 (x, y)] fun _ => 0 := by
      have : ∀ᶠ p : E3 × E3 in 𝓝 (x, y), 2 * L < ‖p.1 - p.2‖ :=
        (by fun_prop : Continuous fun p : E3 × E3 => ‖p.1 - p.2‖).continuousAt.eventually
          (lt_mem_nhds hr')
      filter_upwards [this] with p hp using far p hp
    rw [hev.fderiv_eq]; simp

/-- The amplitude `a` cut off by `χ(x) χ(y)`. -/
def cutAmp (χ : E3 → ℝ) (a : E3 × E3 → ℝ) (p : E3 × E3) : ℝ :=
  {p : E3 × E3 | p.1 ≠ p.2}.indicator (fun p => χ p.1 * χ p.2 * a p) p

theorem cutAmp_of_ne {χ : E3 → ℝ} {a : E3 × E3 → ℝ} {p : E3 × E3} (h : p.1 ≠ p.2) :
    cutAmp χ a p = χ p.1 * χ p.2 * a p := Set.indicator_of_mem (s := {p : E3 × E3 | p.1 ≠ p.2}) h _

/-- Bounds for the cut-off amplitude at an off-diagonal point: the cut-off costs `4 M C₀` in the
derivative, whatever the radius `L`, if `|Dχ| ≤ M / L`. -/
theorem cutAmp_bounds {χ : E3 → ℝ} {a : E3 × E3 → ℝ} {z₀ : E3} {C₀ C₁ L M : ℝ} (hL : 0 < L)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM : 0 ≤ M) (hχ : ContDiff ℝ 1 χ) (hχ1 : ∀ x, |χ x| ≤ 1)
    (hχ' : ∀ x, ‖fderiv ℝ χ x‖ ≤ M / L) (hχs : tsupport χ ⊆ ball z₀ L)
    (ha : ∀ p : E3 × E3, p.1 ∈ ball z₀ L → p.2 ∈ ball z₀ L → p.1 ≠ p.2 →
      |a p| ≤ C₀ * ‖p.1 - p.2‖ ∧ ContDiffAt ℝ 1 a p ∧ ‖fderiv ℝ a p‖ ≤ C₁)
    {p : E3 × E3} (hp : p.1 ≠ p.2) :
    ContDiffAt ℝ 1 (cutAmp χ a) p ∧ |cutAmp χ a p| ≤ C₀ * ‖p.1 - p.2‖ ∧
      ‖fderiv ℝ (cutAmp χ a) p‖ ≤ C₁ + 4 * M * C₀ := by
  have hev : cutAmp χ a =ᶠ[𝓝 p] fun p => χ p.1 * χ p.2 * a p := by
    filter_upwards [(isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hp] with q hq
      using cutAmp_of_ne hq
  by_cases h : p.1 ∈ tsupport χ ∧ p.2 ∈ tsupport χ
  · obtain ⟨h0, hc, h1⟩ := ha p (hχs h.1) (hχs h.2) hp
    have hr : ‖p.1 - p.2‖ ≤ 2 * L := by
      have := norm_sub_le (p.1 - z₀) (p.2 - z₀)
      rw [sub_sub_sub_cancel_right] at this
      have h3 := mem_ball_iff_norm.1 (hχs h.1)
      have h4 := mem_ball_iff_norm.1 (hχs h.2)
      linarith
    have c1 : ContDiffAt ℝ 1 (fun p : E3 × E3 => χ p.1) p := (hχ.comp contDiff_fst).contDiffAt
    have c2 : ContDiffAt ℝ 1 (fun p : E3 × E3 => χ p.2) p := (hχ.comp contDiff_snd).contDiffAt
    refine ⟨((c1.mul c2).mul hc).congr_of_eventuallyEq hev, ?_, ?_⟩
    · rw [cutAmp_of_ne hp, abs_mul, abs_mul]
      calc _ ≤ 1 * 1 * |a p| := by gcongr <;> exact hχ1 _
        _ ≤ _ := by rw [one_mul, one_mul]; exact h0
    · have d1 : HasFDerivAt (fun p : E3 × E3 => χ p.1) _ p :=
        ((hχ.differentiable (by norm_num) p.1).hasFDerivAt).comp p hasFDerivAt_fst
      have d2 : HasFDerivAt (fun p : E3 × E3 => χ p.2) _ p :=
        ((hχ.differentiable (by norm_num) p.2).hasFDerivAt).comp p hasFDerivAt_snd
      have d3 := (hc.differentiableAt (by norm_num)).hasFDerivAt
      have n1 : ‖(fderiv ℝ χ p.1).comp (ContinuousLinearMap.fst ℝ E3 E3)‖ ≤ M / L :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul (hχ' _)
          (ContinuousLinearMap.norm_fst_le ℝ E3 E3) (norm_nonneg _) (by positivity)).trans_eq
          (mul_one _))
      have n2 : ‖(fderiv ℝ χ p.2).comp (ContinuousLinearMap.snd ℝ E3 E3)‖ ≤ M / L :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul (hχ' _)
          (ContinuousLinearMap.norm_snd_le ℝ E3 E3) (norm_nonneg _) (by positivity)).trans_eq
          (mul_one _))
      have d4 : HasFDerivAt (fun p : E3 × E3 => χ p.1 * χ p.2 * a p) _ p := (d1.mul d2).mul d3
      rw [hev.fderiv_eq, d4.fderiv]
      have hML : 0 ≤ M / L := by positivity
      have hr0 : |a p| ≤ C₀ * (2 * L) := h0.trans (by gcongr)
      have b1 : ‖(χ p.1 * χ p.2) • fderiv ℝ a p‖ ≤ C₁ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        calc _ ≤ 1 * 1 * C₁ := by gcongr <;> exact hχ1 _
          _ = _ := by ring
      have b2 : ‖χ p.1 • (fderiv ℝ χ p.2).comp (ContinuousLinearMap.snd ℝ E3 E3) +
          χ p.2 • (fderiv ℝ χ p.1).comp (ContinuousLinearMap.fst ℝ E3 E3)‖ ≤ 2 * (M / L) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        have t1 := mul_le_mul (hχ1 p.1) n2 (norm_nonneg _) zero_le_one
        have t2 := mul_le_mul (hχ1 p.2) n1 (norm_nonneg _) zero_le_one
        linarith
      refine (norm_add_le _ _).trans (add_le_add b1 ?_)
      rw [norm_smul, Real.norm_eq_abs]
      calc _ ≤ C₀ * (2 * L) * (2 * (M / L)) :=
            mul_le_mul hr0 b2 (norm_nonneg _) (by positivity)
        _ = _ := by field_simp; ring
  · have hz : cutAmp χ a =ᶠ[𝓝 p] fun _ => 0 := by
      have hz1 : ∀ x, x ∉ tsupport χ → ∀ᶠ z in 𝓝 x, χ z = 0 := fun x hx => by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      rw [not_and_or] at h
      rcases h with h | h
      · filter_upwards [hev, continuous_fst.continuousAt.eventually (hz1 _ h)] with q hq hq0
        rw [hq, hq0, zero_mul, zero_mul]
      · filter_upwards [hev, continuous_snd.continuousAt.eventually (hz1 _ h)] with q hq hq0
        rw [hq, hq0, mul_zero, zero_mul]
    refine ⟨contDiffAt_const.congr_of_eventuallyEq hz, ?_, ?_⟩
    · rw [hz.self_of_nhds, abs_zero]; positivity
    · rw [hz.fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero]; positivity

/-- **Localised amplitudes.** An amplitude known only for `x ≠ y` in a ball `B(z₀, L)`, with
`|a| ≤ C₀ |x - y|` and full derivative at most `C₁` (the shape of `c_diag` in the diagonal split
of the curved X-ray kernel), becomes after the cut-off `χ(x) χ(y)` an `OffDiagAmplitude` in both
orders of the variables, with constants that do not depend on `L`. -/
theorem offDiagAmplitude_cutAmp {χ : E3 → ℝ} {a : E3 × E3 → ℝ} {z₀ : E3} {C₀ C₁ L M : ℝ}
    (hL : 0 < L) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM : 0 ≤ M) (hχ : ContDiff ℝ 1 χ)
    (hχ1 : ∀ x, |χ x| ≤ 1) (hχ' : ∀ x, ‖fderiv ℝ χ x‖ ≤ M / L) (hχs : tsupport χ ⊆ ball z₀ L)
    (ha : ∀ p : E3 × E3, p.1 ∈ ball z₀ L → p.2 ∈ ball z₀ L → p.1 ≠ p.2 →
      |a p| ≤ C₀ * ‖p.1 - p.2‖ ∧ ContDiffAt ℝ 1 a p ∧ ‖fderiv ℝ a p‖ ≤ C₁) :
    (∃ c', OffDiagAmplitude (fun x y => cutAmp χ a (x, y)) c' C₀ (C₁ + 4 * M * C₀) (3 * L)) ∧
      ∃ c', OffDiagAmplitude (fun x y => cutAmp χ a (y, x)) c' C₀ (C₁ + 4 * M * C₀) (3 * L) := by
  have key := fun {p : E3 × E3} (hp : p.1 ≠ p.2) =>
    cutAmp_bounds hL hC₀ hC₁ hM hχ hχ1 hχ' hχs ha hp
  have hd : ∀ p : E3 × E3, p.1 = p.2 → cutAmp χ a p = 0 := fun p hp => by
    simp [cutAmp, hp]
  have h0 : ∀ p, |cutAmp χ a p| ≤ C₀ * ‖p.1 - p.2‖ := fun p => by
    by_cases hp : p.1 = p.2
    · rw [hd p hp, abs_zero]; positivity
    · exact (key hp).2.1
  have hχ0 : ∀ x, x ∉ ball z₀ L → χ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hχs h)
  have hs : ∀ p : E3 × E3, p.1 ∉ ball z₀ L ∨ p.2 ∉ ball z₀ L → cutAmp χ a p = 0 := by
    intro p h
    by_cases hp : p.1 = p.2
    · exact hd p hp
    · rw [cutAmp_of_ne hp]
      rcases h with h | h <;> simp [hχ0 _ h]
  have hLD : 2 * L < 3 * L := by linarith
  have hC : 0 ≤ C₁ + 4 * M * C₀ := by positivity
  refine ⟨⟨_, offDiagAmplitude_of_contDiffAt hL hLD hC₀ hC (fun p hp => (key hp).1) h0
    (fun p hp => (key hp).2.2) hs⟩, ⟨_, offDiagAmplitude_of_contDiffAt
      (a := fun p => cutAmp χ a p.swap) hL hLD hC₀ hC (fun p hp => ?_) (fun p => ?_)
      (fun p hp => ?_) fun p h => hs p.swap h.symm⟩⟩
  · exact ((key (p := p.swap) hp.symm).1).comp p
      (contDiff_snd.prodMk contDiff_fst).contDiffAt
  · rw [norm_sub_rev]; exact h0 p.swap
  · have h2 := (((key (p := p.swap) hp.symm).1).differentiableAt (by norm_num)).hasFDerivAt.comp p
      (ContinuousLinearEquiv.prodComm ℝ E3 E3).hasFDerivAt
    have h3 : HasFDerivAt (fun p : E3 × E3 => cutAmp χ a p.swap) _ p := h2
    rw [h3.fderiv]
    refine (ContinuousLinearMap.opNorm_le_bound _ hC fun q => ?_)
    refine (ContinuousLinearMap.le_of_opNorm_le _ (key (p := p.swap) hp.symm).2.2 _).trans ?_
    simp [Prod.norm_def, max_comm]

/-- **Absorption for a localised amplitude**: the constant is `O(L)` as `L → 0`, for fixed
`λ, C₀, C₁, M`. -/
theorem exists_op_cutAmp_absorbed {χ : E3 → ℝ} {a : E3 × E3 → ℝ} {z₀ : E3} {C₀ C₁ L M lam : ℝ}
    (hL : 0 < L) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM : 0 ≤ M) (hlam : 0 < lam)
    (hχ : ContDiff ℝ 1 χ) (hχ1 : ∀ x, |χ x| ≤ 1) (hχ' : ∀ x, ‖fderiv ℝ χ x‖ ≤ M / L)
    (hχs : tsupport χ ⊆ ball z₀ L)
    (ha : ∀ p : E3 × E3, p.1 ∈ ball z₀ L → p.2 ∈ ball z₀ L → p.1 ≠ p.2 →
      |a p| ≤ C₀ * ‖p.1 - p.2‖ ∧ ContDiffAt ℝ 1 a p ∧ ‖fderiv ℝ a p‖ ≤ C₁) :
    ∃ R : L2 →L[ℂ] L2,
      (∀ u : L2, R u =ᵐ[volume]
        fun x => ∫ y, ((χ x * χ y * a (x, y) * (‖x - y‖ ^ 2)⁻¹ : ℝ) : ℂ) * u y) ∧
      ∀ f : 𝓢(E3, ℂ), |(⟪R (f.toLp 2), f.toLp 2⟫).re| ≤
        12 * π * L * √(lam * (3 * L * C₀) ^ 2 + 3 * (C₁ + 4 * M * C₀ + 2 * C₀) ^ 2 / 4) *
          ∫ ξ, ‖FourierTransform.fourier (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ := by
  obtain ⟨⟨c', h⟩, ⟨c₂', h₂⟩⟩ := offDiagAmplitude_cutAmp hL hC₀ hC₁ hM hχ hχ1 hχ' hχs ha
  refine ⟨h.op, fun u => (h.op_ae u).trans (Eventually.of_forall fun x => ?_), fun f => ?_⟩
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [cutAmp_of_ne (p := (x, y)) hxy]
  · refine (h.abs_re_inner_le h₂ hlam f).trans_eq ?_
    ring_nf

end MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D
