/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12RotationRecover3D
public import MathlibExt.Analysis.Scattering.W12FreeKernelSymbol3D
public import MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
public import MathlibExt.Analysis.Scattering.HabermanBrownProduct3D
import Mathlib

/-!
# The kernel of the mollified response is the transform of `f_T = div G̃_T + W_T`
(RC1, PT4e part d)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, proof of `lem:uef-h1` (lines 984-998), eq.
`(eq:uef-h1-response)`: with `a_{j,T} = e^{2(h_j - H_{j,T})}` the chain rule gives
`G_{j,T} + ½ ∇r_{j,T} = a_{j,T} ∇h_j`, hence

  `f_T = div G̃_T + W_T`,   `G̃_T = a_{1,T} ∇h₁ - a_{2,T} ∇h₂`,   `W_T = V_{1,T} - V_{2,T}`.

In Lean the response kernel is `kerQT h₁ h₂ T τ F e3` (`W12RotationRecover3D`), the difference of
the two `freeKerQ`, and `freeKerQ_symbol` (`W12FreeKernelSymbol3D`) already writes each as
`-½‖ξ‖² r̂(ξ) - i Σₘ ξₘ Ĝₘ(ξ) + V̂(ξ)` at `ξ = κ(θ) + κ'(θ')`. This file supplies the weak chain
rule and the integration by parts that turn `-½‖ξ‖² r̂ - i Σ ξₘ Ĝₘ` into `-i Σ ξₘ (a ∂ₘh)^`:

* `pairFT_ofReal`: `ŝ = ∫ s cos + i ∫ s sin` for real integrable `s`.
* `pairFT_weakGrad` (**integration by parts**): for `f` with weak gradient `df`, both integrable
  and vanishing (a.e.) off a ball, `(∂ₘ f)^(ξ) = -i ξₘ f̂(ξ)` (tested against
  `ψ cos⟪ξ, ·⟫`, `ψ sin⟪ξ, ·⟫` with a bump `ψ = 1` near the ball).
* `hasWeakGrad_molR`: `r_T = e^{2(h - H_T)} - 1` has weak gradient `2 a_T (∇h - ∇H_T)`
  (weak chain rule `hasWeakGrad_comp_Icc` on `[-2B, 2B]`).
* `freeKerQ_mol_eq`: one medium, `K = -i Σₘ ξₘ (a_T ⟪∇h, eₘ⟫)^(ξ) + V̂_T(ξ)`.
* `kerQT_eq_fSym` (**part d**): `kerQT h₁ h₂ T τ F e3 θ' θ = fSym (gTil …) (wT …) ξ`,
  `fSym G W ξ = -i Σₘ ξₘ Ĝₘ(ξ) + Ŵ(ξ)`.

Status: DONE (PT4e part d). No new hypotheses beyond those of `W12RotationRecover3D`'s medium
(`MemLp h 2`, `|h| ≤ B`, `h = 0` off `B_R`, `HasWeakGrad h a`, `a ∈ L²`) and the frame conditions.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12FTKernel3D

open MeasureTheory Filter Set Metric Real Topology
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate ContDiff

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D (unitE)
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12FreeKernel3D
open MathlibExt.Analysis.Scattering.W12FreeKernelSymbol3D
open MathlibExt.Analysis.Scattering.W12MollifiedFamily3D
open MathlibExt.Analysis.Scattering.W12MollifiedGrad3D
open MathlibExt.Analysis.Scattering.W12MollifiedLimits3D
open MathlibExt.Analysis.Scattering.W12RotationRecover3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
open MathlibExt.Analysis.Scattering.HabermanBrownProduct3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: the transform of a real function, and integration by parts -/

theorem unitE_apply_inner (v : R3) (m : Fin 3) : inner ℝ v (unitE m) = v m := by
  simp [unitE, EuclideanSpace.inner_single_right]

theorem pairFT_ofReal {s : R3 → ℝ} (hs : Integrable s) (ξ : R3) :
    pairFT (fun x => (s x : ℂ)) ξ =
      ((∫ x, s x * Real.cos (inner ℝ ξ x) : ℝ) : ℂ) +
        Complex.I * ((∫ x, s x * Real.sin (inner ℝ ξ x) : ℝ) : ℂ) := by
  have hc : Integrable fun x => s x * Real.cos (inner ℝ ξ x) :=
    hs.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun x => by simpa using Real.abs_cos_le_one _)
  have hsn : Integrable fun x => s x * Real.sin (inner ℝ ξ x) :=
    hs.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun x => by simpa using Real.abs_sin_le_one _)
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul,
    ← integral_add hc.ofReal (hsn.ofReal.const_mul _)]
  unfold pairFT
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

/-- The bump `ψ` with `ψ = 1` on `closedBall 0 (|S| + 1)`. -/
def bigBump (S : ℝ) : ContDiffBump (0 : R3) where
  rIn := |S| + 1
  rOut := |S| + 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

theorem bigBump_eventually_one (S : ℝ) {x : R3} (hx : ‖x‖ < |S| + 1) :
    (bigBump S : R3 → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
  have ho : IsOpen (ball (0 : R3) (|S| + 1)) := isOpen_ball
  filter_upwards [ho.mem_nhds (by simpa using hx)] with y hy
  exact (bigBump S).one_of_mem_closedBall (ball_subset_closedBall hy)

/-- The derivative of `cos⟪ξ, ·⟫` and `sin⟪ξ, ·⟫` in direction `eₘ`. -/
theorem hasFDerivAt_cos_inner (ξ x : R3) :
    HasFDerivAt (fun y => Real.cos (inner ℝ ξ y))
      (-Real.sin (inner ℝ ξ x) • innerSL ℝ ξ) x :=
  (Real.hasDerivAt_cos _).comp_hasFDerivAt x ((innerSL ℝ ξ).hasFDerivAt)

theorem hasFDerivAt_sin_inner (ξ x : R3) :
    HasFDerivAt (fun y => Real.sin (inner ℝ ξ y))
      (Real.cos (inner ℝ ξ x) • innerSL ℝ ξ) x :=
  (Real.hasDerivAt_sin _).comp_hasFDerivAt x ((innerSL ℝ ξ).hasFDerivAt)

theorem fderiv_bump_cos {S : ℝ} (ξ : R3) {x : R3} (hx : ‖x‖ ≤ S) (m : Fin 3) :
    fderiv ℝ (fun y => (bigBump S : R3 → ℝ) y * Real.cos (inner ℝ ξ y)) x (unitE m) =
      -Real.sin (inner ℝ ξ x) * ξ m := by
  have hx' : ‖x‖ < |S| + 1 := by linarith [le_abs_self S]
  have he : (fun y => (bigBump S : R3 → ℝ) y * Real.cos (inner ℝ ξ y)) =ᶠ[𝓝 x]
      fun y => Real.cos (inner ℝ ξ y) := by
    filter_upwards [bigBump_eventually_one S hx'] with y hy
    rw [hy, one_mul]
  rw [he.fderiv_eq, (hasFDerivAt_cos_inner ξ x).fderiv]
  simp [unitE_apply_inner]

theorem fderiv_bump_sin {S : ℝ} (ξ : R3) {x : R3} (hx : ‖x‖ ≤ S) (m : Fin 3) :
    fderiv ℝ (fun y => (bigBump S : R3 → ℝ) y * Real.sin (inner ℝ ξ y)) x (unitE m) =
      Real.cos (inner ℝ ξ x) * ξ m := by
  have hx' : ‖x‖ < |S| + 1 := by linarith [le_abs_self S]
  have he : (fun y => (bigBump S : R3 → ℝ) y * Real.sin (inner ℝ ξ y)) =ᶠ[𝓝 x]
      fun y => Real.sin (inner ℝ ξ y) := by
    filter_upwards [bigBump_eventually_one S hx'] with y hy
    rw [hy, one_mul]
  rw [he.fderiv_eq, (hasFDerivAt_sin_inner ξ x).fderiv]
  simp [unitE_apply_inner]

theorem bigBump_one {S : ℝ} {x : R3} (hx : ‖x‖ ≤ S) : (bigBump S : R3 → ℝ) x = 1 :=
  (bigBump S).one_of_mem_closedBall (by
    rw [mem_closedBall, dist_zero_right]; show ‖x‖ ≤ |S| + 1; linarith [le_abs_self S])

/-- **Integration by parts in the transform.** If `f` has weak gradient `df`, `f` and `∂ₘ f`
are integrable, and both vanish a.e. off `closedBall 0 S`, then `(∂ₘ f)^(ξ) = -i ξₘ f̂(ξ)`. -/
theorem pairFT_weakGrad {f : R3 → ℝ} {df : R3 → R3} {S : ℝ} (m : Fin 3) (hfi : Integrable f)
    (hdfi : Integrable fun x => inner ℝ (df x) (unitE m)) (hw : HasWeakGrad f df)
    (hf0 : ∀ᵐ x ∂(volume : Measure R3), S < ‖x‖ → f x = 0)
    (hdf0 : ∀ᵐ x ∂(volume : Measure R3), S < ‖x‖ → inner ℝ (df x) (unitE m) = 0) (ξ : R3) :
    pairFT (fun x => ((inner ℝ (df x) (unitE m) : ℝ) : ℂ)) ξ =
      -(Complex.I * (ξ m : ℂ)) * pairFT (fun x => (f x : ℂ)) ξ := by
  set ψ := bigBump S
  set D : R3 → ℝ := fun x => inner ℝ (df x) (unitE m)
  have hψs : ContDiff ℝ ∞ (ψ : R3 → ℝ) := ψ.contDiff
  have hψc : HasCompactSupport (ψ : R3 → ℝ) := ψ.hasCompactSupport
  -- the cosine test
  have hc := hw (fun y => ψ y * Real.cos (inner ℝ ξ y))
    (hψs.mul (Real.contDiff_cos.comp (contDiff_const.inner ℝ contDiff_id))) hψc.mul_right
    (unitE m)
  have hs := hw (fun y => ψ y * Real.sin (inner ℝ ξ y))
    (hψs.mul (Real.contDiff_sin.comp (contDiff_const.inner ℝ contDiff_id))) hψc.mul_right
    (unitE m)
  have hc1 : ∫ x, f x * fderiv ℝ (fun y => ψ y * Real.cos (inner ℝ ξ y)) x (unitE m) =
      ∫ x, -(ξ m) * (f x * Real.sin (inner ℝ ξ x)) := by
    refine integral_congr_ae ?_
    filter_upwards [hf0] with x hx
    by_cases hxS : ‖x‖ ≤ S
    · rw [fderiv_bump_cos ξ hxS m]; ring
    · rw [hx (not_le.1 hxS)]; ring
  have hc2 : ∫ x, inner ℝ (df x) (unitE m) * (ψ x * Real.cos (inner ℝ ξ x)) =
      ∫ x, D x * Real.cos (inner ℝ ξ x) := by
    refine integral_congr_ae ?_
    filter_upwards [hdf0] with x hx
    by_cases hxS : ‖x‖ ≤ S
    · simp only [D, bigBump_one hxS, ψ, one_mul]
    · simp only [D, hx (not_le.1 hxS), zero_mul]
  have hs1 : ∫ x, f x * fderiv ℝ (fun y => ψ y * Real.sin (inner ℝ ξ y)) x (unitE m) =
      ∫ x, ξ m * (f x * Real.cos (inner ℝ ξ x)) := by
    refine integral_congr_ae ?_
    filter_upwards [hf0] with x hx
    by_cases hxS : ‖x‖ ≤ S
    · rw [fderiv_bump_sin ξ hxS m]; ring
    · rw [hx (not_le.1 hxS)]; ring
  have hs2 : ∫ x, inner ℝ (df x) (unitE m) * (ψ x * Real.sin (inner ℝ ξ x)) =
      ∫ x, D x * Real.sin (inner ℝ ξ x) := by
    refine integral_congr_ae ?_
    filter_upwards [hdf0] with x hx
    by_cases hxS : ‖x‖ ≤ S
    · simp only [D, bigBump_one hxS, ψ, one_mul]
    · simp only [D, hx (not_le.1 hxS), zero_mul]
  rw [hc1, hc2, integral_const_mul] at hc
  rw [hs1, hs2, integral_const_mul] at hs
  rw [pairFT_ofReal hdfi, pairFT_ofReal hfi]
  have e1 : ∫ x, D x * Real.cos (inner ℝ ξ x) = ξ m * ∫ x, f x * Real.sin (inner ℝ ξ x) := by
    linarith
  have e2 : ∫ x, D x * Real.sin (inner ℝ ξ x) = -(ξ m * ∫ x, f x * Real.cos (inner ℝ ξ x)) := by
    linarith
  change ((∫ x, D x * Real.cos (inner ℝ ξ x) : ℝ) : ℂ) +
      Complex.I * ((∫ x, D x * Real.sin (inner ℝ ξ x) : ℝ) : ℂ) = _
  rw [e1, e2]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ## Section 2: linearity of the transform -/

theorem pairFT_congr_ae {s s' : R3 → ℂ} (h : s =ᵐ[volume] s') (ξ : R3) :
    pairFT s ξ = pairFT s' ξ := by
  unfold pairFT
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

theorem integrable_pairFT_integrand {s : R3 → ℂ} (hs : Integrable s) (ξ : R3) :
    Integrable fun x => s x * Complex.exp (Complex.I * (inner ℝ ξ x : ℝ)) := by
  refine hs.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun x => ?_)
  rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

theorem pairFT_add {s s' : R3 → ℂ} (hs : Integrable s) (hs' : Integrable s') (ξ : R3) :
    pairFT (fun x => s x + s' x) ξ = pairFT s ξ + pairFT s' ξ := by
  unfold pairFT
  rw [← integral_add (integrable_pairFT_integrand hs ξ) (integrable_pairFT_integrand hs' ξ)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only; ring

theorem pairFT_sub {s s' : R3 → ℂ} (hs : Integrable s) (hs' : Integrable s') (ξ : R3) :
    pairFT (fun x => s x - s' x) ξ = pairFT s ξ - pairFT s' ξ := by
  unfold pairFT
  rw [← integral_sub (integrable_pairFT_integrand hs ξ) (integrable_pairFT_integrand hs' ξ)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only; ring

theorem pairFT_const_mul (c : ℂ) (s : R3 → ℂ) (ξ : R3) :
    pairFT (fun x => c * s x) ξ = c * pairFT s ξ := by
  unfold pairFT
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only; ring

/-! ## Section 3: one medium -/

section One

variable {h : R3 → ℝ} {a : R3 → R3} {B R : ℝ}

/-- `a_T = e^{2(h - H_T)}`. -/
def aT (T : ℝ) (h : R3 → ℝ) (x : R3) : ℝ := Real.exp (2 * (h x - molH T h x))

/-- `a_T ∂ₘ h` (complex). -/
def gA (T : ℝ) (h : R3 → ℝ) (a : R3 → R3) (m : Fin 3) (x : R3) : ℂ :=
  ((aT T h x * inner ℝ (a x) (unitE m) : ℝ) : ℂ)

/-- `r_T = e^{2(h - H_T)} - 1` (real). -/
def rReal (T : ℝ) (h : R3 → ℝ) (x : R3) : ℝ := Real.exp (2 * (h x - molH T h x)) - 1

/-- The exponential profile `S(t) = e^{2t} - 1`. -/
def expProf (t : ℝ) : ℝ := Real.exp (2 * t) - 1

theorem hasDerivAt_expProf (t : ℝ) : HasDerivAt expProf (2 * Real.exp (2 * t)) t := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  have h2 := h1.exp.sub_const 1
  have e : expProf = fun x => Real.exp (2 * x) - 1 := rfl
  rw [e]
  convert h2 using 1
  ring

theorem deriv_expProf (t : ℝ) : deriv expProf t = 2 * Real.exp (2 * t) :=
  (hasDerivAt_expProf t).deriv

theorem contDiff_expProf : ContDiff ℝ ∞ expProf := by
  unfold expProf; fun_prop

theorem gradient_molH_continuous (T : ℝ) (hh : LocallyIntegrable h) :
    Continuous (gradient (molH T h)) := by
  have hc : Continuous (fderiv ℝ (molH T h)) :=
    (contDiff_molH T hh (n := 1)).continuous_fderiv one_ne_zero
  exact (InnerProductSpace.toDual ℝ R3).symm.continuous.comp hc

theorem hasCompactSupport_gradient_molH (T : ℝ) (hR : ∀ y, R < ‖y‖ → h y = 0) :
    HasCompactSupport (gradient (molH T h)) := by
  have hf : HasCompactSupport (fderiv ℝ (molH T h)) := (hasCompactSupport_molH T hR).fderiv ℝ
  exact hf.comp_left (g := (InnerProductSpace.toDual ℝ R3).symm) (by simp)

theorem fderiv_molH_eq_inner_gradient (T : ℝ) (x : R3) (m : Fin 3) :
    fderiv ℝ (molH T h) x (unitE m) = inner ℝ (gradient (molH T h) x) (unitE m) := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]

variable (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B) (hR : ∀ y, R < ‖y‖ → h y = 0)
  (hw : HasWeakGrad h a) (ha : MemLp a 2 volume)

include hh in
theorem memLp_molH (T : ℝ) (hR : ∀ y, R < ‖y‖ → h y = 0) : MemLp (molH T h) 2 volume :=
  (continuous_molH' T hh).memLp_of_hasCompactSupport (hasCompactSupport_molH T hR)

include hh in
theorem memLp_gradient_molH (T : ℝ) (hR : ∀ y, R < ‖y‖ → h y = 0) :
    MemLp (gradient (molH T h)) 2 volume :=
  (gradient_molH_continuous T (hh.locallyIntegrable (by norm_num))).memLp_of_hasCompactSupport
    (hasCompactSupport_gradient_molH T hR)

include hh hB hR hw ha in
/-- **Weak chain rule for `r_T`**: `∇ r_T = 2 a_T (∇h - ∇H_T)` weakly. -/
theorem hasWeakGrad_rReal (T : ℝ) :
    HasWeakGrad (rReal T h)
      (fun x => (2 * aT T h x) • (a x - gradient (molH T h) x)) := by
  have hl : LocallyIntegrable h := hh.locallyIntegrable (by norm_num)
  have hH := memLp_molH hh T hR
  have hdH := memLp_gradient_molH hh T hR
  have hwH : HasWeakGrad (molH T h) (gradient (molH T h)) :=
    hasWeakGrad_of_C1 (contDiff_molH T hl) (hasCompactSupport_molH T hR)
  have hsub := HabermanLogRatioTest3D.HasWeakGrad.sub hh hH ha hdH hw hwH
  have hlo : ∀ x, -(2 * B) ≤ h x - molH T h x := fun x => by
    have h1 := abs_le.1 (hB x); have h2 := abs_le.1 (abs_molH_le T hB x); linarith
  have hhi : ∀ x, h x - molH T h x ≤ 2 * B := fun x => by
    have h1 := abs_le.1 (hB x); have h2 := abs_le.1 (abs_molH_le T hB x); linarith
  have key := hasWeakGrad_comp_Icc (S := expProf) isOpen_univ (subset_univ (Icc (-(2 * B)) (2 * B)))
    (contDiff_expProf.contDiffOn) (M := Real.exp (4 * B) + 1) (L := 2 * Real.exp (4 * B))
    (fun t ht => by
      have h1 : Real.exp (2 * t) ≤ Real.exp (4 * B) := Real.exp_le_exp.2 (by linarith [ht.2])
      have h2 := Real.exp_pos (2 * t)
      rw [expProf, abs_le]; constructor <;> linarith)
    (fun t ht => by
      have h1 : Real.exp (2 * t) ≤ Real.exp (4 * B) := Real.exp_le_exp.2 (by linarith [ht.2])
      rw [deriv_expProf, abs_of_pos (by positivity)]; linarith)
    (hh.sub hH) (ha.sub hdH) hsub hlo hhi
  refine HabermanLogRatioTest3D.HasWeakGrad.congr' key (fun x => rfl) (fun x => ?_)
  simp only [deriv_expProf, aT, Pi.sub_apply]

include hh in
theorem aesm_aT (T : ℝ) : AEStronglyMeasurable (aT T h) volume :=
  Real.continuous_exp.comp_aestronglyMeasurable
    ((hh.aestronglyMeasurable.sub (continuous_molH' T hh).aestronglyMeasurable).const_mul 2)

include hR in
theorem rReal_eq_zero_of_far (T : ℝ) {x : R3} (hx : R + 1 < ‖x‖) : rReal T h x = 0 := by
  rw [rReal, sub_molH_eq_zero_of_far hR T hx]; simp

include hh hB hR in
theorem ae_molR_eq (T : ℝ) :
    (fun x => (molR T (expW h) h x : ℂ)) =ᵐ[volume] fun x => (rReal T h x : ℂ) := by
  filter_upwards [molCoef_ae' T hh hB hR] with x hx
  rw [hx.1]
  exact coefR_exp T h x

include hh hB hR in
theorem ae_molG_eq (T : ℝ) (m : Fin 3) :
    (fun x => (molG T (expW h) h m x : ℂ)) =ᵐ[volume]
      fun x => ((aT T h x * fderiv ℝ (molH T h) x (unitE m) : ℝ) : ℂ) := by
  filter_upwards [molCoef_ae' T hh hB hR] with x hx
  rw [hx.2.2 m]
  exact coefG_exp T (hh.locallyIntegrable (by norm_num)) m x

include hh hB hR in
theorem integrable_rReal (T : ℝ) : Integrable (rReal T h) := by
  have hc : Integrable fun x => (rReal T h x : ℂ) :=
    (integrable_molR T hh hB hR).congr (ae_molR_eq hh hB hR T)
  simpa using hc.re

include hh hR hw ha in
theorem integrable_inner_a (m : Fin 3) : Integrable fun x => inner ℝ (a x) (unitE m) := by
  have := (integrable_limG hh hR hw ha m).re
  simpa [limG] using this

include hh hR in
theorem integrable_inner_gradient (T : ℝ) (m : Fin 3) :
    Integrable fun x => inner ℝ (gradient (molH T h) x) (unitE m) :=
  ((gradient_molH_continuous T (hh.locallyIntegrable (by norm_num))).inner
    continuous_const).integrable_of_hasCompactSupport
    ((hasCompactSupport_gradient_molH T hR).comp_left (g := fun v => inner ℝ v (unitE m))
      (by simp))

include hB in
theorem abs_two_aT_le (T : ℝ) (x : R3) : |2 * aT T h x| ≤ 2 * Real.exp (4 * B) := by
  rw [aT, abs_of_pos (by positivity)]
  linarith [exp_two_sub_le hB T x]

include hh hB hR hw ha in
theorem integrable_dr (T : ℝ) (m : Fin 3) :
    Integrable fun x => inner ℝ ((2 * aT T h x) • (a x - gradient (molH T h) x)) (unitE m) := by
  set u : R3 → ℝ := fun x => inner ℝ (a x) (unitE m) - inner ℝ (gradient (molH T h) x) (unitE m)
  have hu : Integrable u :=
    (integrable_inner_a hh hR hw ha m).sub (integrable_inner_gradient hh hR T m)
  have hi := hu.norm.const_mul (2 * Real.exp (4 * B))
  have hm : AEStronglyMeasurable (fun x => 2 * aT T h x) volume := (aesm_aT hh T).const_mul 2
  have e : (fun x => inner ℝ ((2 * aT T h x) • (a x - gradient (molH T h) x)) (unitE m)) =
      fun x => 2 * aT T h x * u x := by
    funext x; simp only [u, real_inner_smul_left, inner_sub_left]
  rw [e]
  refine hi.mono' (hm.mul hu.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_two_aT_le hB T x) (abs_nonneg _)

include hh hR hw ha in
theorem ae_dr_far (T : ℝ) (m : Fin 3) : ∀ᵐ x ∂(volume : Measure R3), R + 1 < ‖x‖ →
    inner ℝ ((2 * aT T h x) • (a x - gradient (molH T h) x)) (unitE m) = 0 := by
  filter_upwards [ae_inner_eq_zero_of_far hR (hh.locallyIntegrable (by norm_num)) hw ha (unitE m)]
    with x hx hxR
  rw [real_inner_smul_left, inner_sub_left, hx hxR, ← fderiv_molH_eq_inner_gradient,
    fderiv_molH_eq_zero_of_far hR T hxR]
  simp

include hh hB hR hw ha in
/-- **Integration by parts for `r_T`**: `(∂ₘ r_T)^ = -i ξₘ r̂_T`, with
`∂ₘ r_T = 2 a_T (∂ₘ h - ∂ₘ H_T)`. -/
theorem pairFT_dr (T : ℝ) (m : Fin 3) (ξ : R3) :
    pairFT (fun x => ((inner ℝ ((2 * aT T h x) • (a x - gradient (molH T h) x)) (unitE m) : ℝ)
      : ℂ)) ξ = -(Complex.I * (ξ m : ℂ)) * pairFT (fun x => (rReal T h x : ℂ)) ξ :=
  pairFT_weakGrad (S := R + 1) m (integrable_rReal hh hB hR T) (integrable_dr hh hB hR hw ha T m)
    (hasWeakGrad_rReal hh hB hR hw ha T)
    (Eventually.of_forall fun _ hx => rReal_eq_zero_of_far hR T hx)
    (ae_dr_far hh hR hw ha T m) ξ

include hh hB hR hw ha in
theorem integrable_gA (T : ℝ) (m : Fin 3) : Integrable (gA T h a m) := by
  have hi := (integrable_inner_a hh hR hw ha m).norm.const_mul (Real.exp (4 * B))
  have hr : Integrable fun x => aT T h x * inner ℝ (a x) (unitE m) := by
    refine hi.mono' (((aesm_aT hh T)).mul
      (integrable_inner_a hh hR hw ha m).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, aT, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (exp_two_sub_le hB T x) (abs_nonneg _)
  exact hr.ofReal

theorem norm_sq_eq_sum_coord (ξ : R3) : ‖ξ‖ ^ 2 = ∑ m : Fin 3, ξ m ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

include hh hB hR hw ha in
/-- **One medium**: `-½‖ξ‖² r̂_T - i Σₘ ξₘ Ĝ_{T,m} = -i Σₘ ξₘ (a_T ∂ₘh)^`
(the chain rule `G_T + ½∇r_T = a_T ∇h` in transformed form). -/
theorem symbol_mol_eq (T : ℝ) (ξ : R3) :
    -(1 / 2 : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) * pairFT (fun x => molR T (expW h) h x) ξ
        - Complex.I * ∑ m, ((ξ m : ℝ) : ℂ) * pairFT (fun x => molG T (expW h) h m x) ξ =
      -Complex.I * ∑ m, ((ξ m : ℝ) : ℂ) * pairFT (gA T h a m) ξ := by
  have hr := pairFT_congr_ae (ae_molR_eq hh hB hR T) ξ
  have hG : ∀ m, pairFT (fun x => molG T (expW h) h m x) ξ =
      pairFT (fun x => ((aT T h x * fderiv ℝ (molH T h) x (unitE m) : ℝ) : ℂ)) ξ :=
    fun m => pairFT_congr_ae (ae_molG_eq hh hB hR T m) ξ
  -- `a_T ∂ₘh = a_T ∂ₘH + ½ ∂ₘ r_T`
  have hsplit : ∀ m, pairFT (gA T h a m) ξ =
      pairFT (fun x => ((aT T h x * fderiv ℝ (molH T h) x (unitE m) : ℝ) : ℂ)) ξ +
        (1 / 2 : ℂ) * pairFT (fun x =>
          ((inner ℝ ((2 * aT T h x) • (a x - gradient (molH T h) x)) (unitE m) : ℝ) : ℂ)) ξ := by
    intro m
    have hG1 : Integrable fun x => ((aT T h x * fderiv ℝ (molH T h) x (unitE m) : ℝ) : ℂ) :=
      (integrable_molG T hh hB hR m).congr (ae_molG_eq hh hB hR T m)
    have hD : Integrable fun x =>
        ((inner ℝ ((2 * aT T h x) • (a x - gradient (molH T h) x)) (unitE m) : ℝ) : ℂ) :=
      (integrable_dr hh hB hR hw ha T m).ofReal
    rw [← pairFT_const_mul, ← pairFT_add hG1 (hD.const_mul _)]
    congr 1
    funext x
    simp only [gA, real_inner_smul_left, inner_sub_left, ← fderiv_molH_eq_inner_gradient]
    push_cast
    ring
  simp only [hsplit, pairFT_dr hh hB hR hw ha T _ ξ, hr, hG, norm_sq_eq_sum_coord]
  simp only [Fin.sum_univ_three]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

end One

/-! ## Section 4: part (d), the kernel of the mollified response -/

/-- The symbol of the response to `div G + W` (transform normalization of `planeFT`):
`fSym G W ξ = -i Σₘ ξₘ Ĝₘ(ξ) + Ŵ(ξ)`. -/
def fSym (G : Fin 3 → R3 → ℂ) (W : R3 → ℂ) (ξ : R3) : ℂ :=
  -Complex.I * ∑ m, ((ξ m : ℝ) : ℂ) * pairFT (G m) ξ + pairFT W ξ

/-- `G̃_T = a_{1,T} ∇h₁ - a_{2,T} ∇h₂`. -/
def gTil (T : ℝ) (h₁ : R3 → ℝ) (a₁ : R3 → R3) (h₂ : R3 → ℝ) (a₂ : R3 → R3) (m : Fin 3)
    (x : R3) : ℂ :=
  gA T h₁ a₁ m x - gA T h₂ a₂ m x

/-- `W_T = V_{1,T} - V_{2,T}`. -/
def wT (T : ℝ) (h₁ h₂ : R3 → ℝ) (x : R3) : ℂ :=
  molV T (expW h₁) h₁ x - molV T (expW h₂) h₂ x

variable {h₁ h₂ : R3 → ℝ} {a₁ a₂ : R3 → R3} {B R : ℝ}
  (hh₁ : MemLp h₁ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B) (hR₁ : ∀ y, R < ‖y‖ → h₁ y = 0)
  (hw₁ : HasWeakGrad h₁ a₁) (ha₁ : MemLp a₁ 2 volume)
  (hh₂ : MemLp h₂ 2 volume) (hB₂ : ∀ x, |h₂ x| ≤ B) (hR₂ : ∀ y, R < ‖y‖ → h₂ y = 0)
  (hw₂ : HasWeakGrad h₂ a₂) (ha₂ : MemLp a₂ 2 volume)
  {τ : ℝ} (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1)
  (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)

include hh₁ hB₁ hR₁ hw₁ ha₁ he3 h13 h23 in
/-- One medium's kernel: `freeKerQ = fSym (a_T ∇h) V_T` at `ξ = κ(θ) + κ'(θ')`. -/
theorem freeKerQ_mol_eq (T : ℝ) (θ' θ : ℝ) :
    freeKerQ τ F e3 (fun x => molR T (expW h₁) h₁ x) (fun x => molV T (expW h₁) h₁ x)
        (fun m x => molG T (expW h₁) h₁ m x) θ' θ =
      fSym (gA T h₁ a₁) (fun x => molV T (expW h₁) h₁ x)
        (circleFreq τ F e3 θ + circleFreq τ F.neg e3 θ') := by
  rw [freeKerQ_symbol F he3 h13 h23, symbol_mol_eq hh₁ hB₁ hR₁ hw₁ ha₁ T, fSym]

include hh₁ hB₁ hR₁ hw₁ ha₁ hh₂ hB₂ hR₂ hw₂ ha₂ he3 h13 h23 in
/-- **PT4e (d)**: the kernel of the mollified response `Q_T` is the transform of
`f_T = div G̃_T + W_T`, `kerQT = fSym G̃_T W_T` at `ξ = κ(θ) + κ'(θ')`. -/
theorem kerQT_eq_fSym (T : ℝ) (θ' θ : ℝ) :
    kerQT h₁ h₂ T τ F e3 θ' θ =
      fSym (gTil T h₁ a₁ h₂ a₂) (wT T h₁ h₂) (circleFreq τ F e3 θ + circleFreq τ F.neg e3 θ') := by
  rw [kerQT, freeKerQ_mol_eq hh₁ hB₁ hR₁ hw₁ ha₁ F he3 h13 h23,
    freeKerQ_mol_eq hh₂ hB₂ hR₂ hw₂ ha₂ F he3 h13 h23]
  set ξ := circleFreq τ F e3 θ + circleFreq τ F.neg e3 θ'
  have hG : ∀ m, pairFT (gTil T h₁ a₁ h₂ a₂ m) ξ =
      pairFT (gA T h₁ a₁ m) ξ - pairFT (gA T h₂ a₂ m) ξ := fun m =>
    pairFT_sub (integrable_gA hh₁ hB₁ hR₁ hw₁ ha₁ T m) (integrable_gA hh₂ hB₂ hR₂ hw₂ ha₂ T m) ξ
  have hW : pairFT (wT T h₁ h₂) ξ = pairFT (fun x => molV T (expW h₁) h₁ x) ξ -
      pairFT (fun x => molV T (expW h₂) h₂ x) ξ :=
    pairFT_sub (integrable_molV T hh₁ hB₁ hR₁) (integrable_molV T hh₂ hB₂ hR₂) ξ
  simp only [fSym, hG, hW, mul_sub, Finset.sum_sub_distrib]
  ring

end MathlibExt.Analysis.Scattering.W12FTKernel3D
