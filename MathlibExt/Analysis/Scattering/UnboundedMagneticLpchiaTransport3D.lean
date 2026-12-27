/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaProd3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticAmpProd3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D

/-!
# The transport equation of the amplitude (rung A2-3d-2c of Lemma lpchia)

Plan: `haberman-mag-stab-3d/a2/LPCHIA_PLAN.md`. Theorem A is **possibly new**; this file is one
step of Haberman's Lemma lpchia (arXiv 1512.01580), not the theorem.

`rotHabFrame U` has `e₂ = −U e₁`, so the Cauchy operator `∑ⱼ (U(e₀ + i e₁))ⱼ ∂ⱼ` of
`cauchyPhase (rotFrameZ U)` is the CONJUGATE `∂_e = ∑ⱼ (e₁ⱼ − i e₂ⱼ) ∂ⱼ` of `dbarE`. Its symbol has
the same modulus `ℓ`, so every box bound of `LpchiaSplit3D`/`LpchiaProd3D` holds for it
(`habXHat_lapE_le_three_c`). For `u = E · e^{-iΦ(g)}` (`E = jKer r U`): `∂_e u = −i g u`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open scoped ENNReal ContDiff FourierTransform ComplexConjugate

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `∂_e φ = ∑ⱼ (e₁ⱼ − i e₂ⱼ) ∂ⱼ φ`, the conjugate of `∂̄_e`. -/
def dbarEc (F : HabFrame) (φ : R3 → ℂ) (x : R3) : ℂ := ∑ j, conj (dbarC F j) * pd j φ x

theorem conj_dbarC (F : HabFrame) (j : Fin 3) :
    conj (dbarC F j) = (F.e1 j : ℂ) - Complex.I * (F.e2 j : ℂ) := by
  simp [dbarC, sub_eq_add_neg, mul_comm]

theorem contDiff_dbarEc (F : HabFrame) {φ : R3 → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (dbarEc F φ) :=
  ContDiff.sum fun j _ => contDiff_const.mul (contDiff_pd_inf hφ j)

theorem hasCompactSupport_dbarEc (F : HabFrame) {φ : R3 → ℂ} (hc : HasCompactSupport φ) :
    HasCompactSupport (dbarEc F φ) := by
  have : dbarEc F φ = ∑ j, fun x => conj (dbarC F j) * pd j φ x := by
    funext x; simp [dbarEc]
  rw [this]
  exact HasCompactSupport.finset_sum fun j _ =>
    (BoundedMagneticCalderonIdentity3D.hasCompactSupport_pd hc j).mul_left

/-- `𝓕(∂_e φ)(k) = 2πi (⟨e₁,k⟩ − i⟨e₂,k⟩) 𝓕φ(k)`. -/
theorem fourier_dbarEc (F : HabFrame) {φ : R3 → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (k : R3) : 𝓕 (dbarEc F φ) k = 2 * Real.pi * Complex.I *
      ((inner ℝ F.e1 k : ℂ) - Complex.I * (inner ℝ F.e2 k : ℂ)) * 𝓕 φ k := by
  rw [show dbarEc F φ = fun x => ∑ j, conj (dbarC F j) * pd j φ x from rfl,
    fourier_sum_const_mul (integrable_pd hφ hc)]
  simp_rw [fourier_pd hφ hc, conj_dbarC, inner_eq_sum]
  push_cast
  simp only [Fin.sum_univ_three]
  ring

theorem norm_fourier_pd_dbarEc (F : HabFrame) {φ : R3 → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (l : Fin 3) (ξ : R3) :
    ‖𝓕 (pd l (dbarEc F φ)) ξ‖ = ‖𝓕 (pd l (dbarE F φ)) ξ‖ := by
  rw [fourier_pd (contDiff_dbarEc F hφ) (hasCompactSupport_dbarEc F hc),
    fourier_pd (contDiff_dbarE F hφ) (hasCompactSupport_dbarE F hc), fourier_dbarEc F hφ hc,
    fourier_dbarE F hφ hc]
  have : ‖(inner ℝ F.e1 ξ : ℂ) - Complex.I * (inner ℝ F.e2 ξ : ℂ)‖ =
      ‖(inner ℝ F.e1 ξ : ℂ) + Complex.I * (inner ℝ F.e2 ξ : ℂ)‖ := by
    rw [← Complex.norm_conj]; congr 1; simp [sub_eq_add_neg, mul_comm]
  simp only [norm_mul, this]

/-- **A2-3d-2b for `∂_e`.** `habXHat_lapE_le_three` with `∂ₗ∂_e φ = T₁ₗ + T₂ₗ + T₃ₗ`. -/
theorem habXHat_lapE_le_three_c {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {φ : R3 → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {T₁ T₂ T₃ : Fin 3 → R3 → ℂ}
    (h₁ : ∀ l, Integrable (T₁ l)) (h₂ : ∀ l, Integrable (T₂ l)) (h₃ : ∀ l, Integrable (T₃ l))
    (hT : ∀ l x, pd l (dbarEc F φ) x = T₁ l x + T₂ l x + T₃ l x) :
    habXHat τ F (-(1 / 2)) (𝓕 (lapE φ)) ≤
      84 * (∫⁻ ξ, ENNReal.ofReal (‖freq ξ‖ ^ 2) * ‖𝓕 φ ξ‖ₑ ^ 2) +
        192 * (∑ l, ∫⁻ ξ, ‖𝓕 (T₁ l) ξ‖ₑ ^ 2) +
          48 * ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
            ∑ l, ((∫⁻ ξ in boxSet F q, ‖𝓕 (T₂ l) ξ‖ₑ ^ 2) +
              ∫⁻ ξ in boxSet F q, ‖𝓕 (T₃ l) ξ‖ₑ ^ 2) := by
  have he : ∀ l ξ, ‖𝓕 (pd l (dbarE F φ)) ξ‖ₑ = ‖𝓕 (pd l (dbarEc F φ)) ξ‖ₑ := fun l ξ => by
    rw [← ofReal_norm, ← ofReal_norm, norm_fourier_pd_dbarEc F hφ hc]
  have h0 := habXHat_lapE_le hτ F hφ hc
  simp_rw [he] at h0
  refine h0.trans ?_
  rw [add_assoc]
  gcongr
  have hF : ∀ l ξ, 𝓕 (pd l (dbarEc F φ)) ξ = 𝓕 (T₁ l) ξ + 𝓕 (T₂ l) ξ + 𝓕 (T₃ l) ξ := by
    intro l ξ
    rw [show pd l (dbarEc F φ) = fun x => T₁ l x + T₂ l x + T₃ l x from funext (hT l),
      fourier_add3 (h₁ l) (h₂ l) (h₃ l)]
  have hm : ∀ (T : R3 → ℂ), Integrable T → AEMeasurable fun ξ => ‖𝓕 T ξ‖ₑ ^ 2 := fun T hT =>
    ((continuous_fourier_int hT).measurable.aemeasurable.eNorm).pow_const 2
  have hbox : ∀ q l, ∫⁻ ξ in boxSet F q, ‖𝓕 (pd l (dbarEc F φ)) ξ‖ₑ ^ 2 ≤
      3 * ((∫⁻ ξ, ‖𝓕 (T₁ l) ξ‖ₑ ^ 2) + ((∫⁻ ξ in boxSet F q, ‖𝓕 (T₂ l) ξ‖ₑ ^ 2) +
        ∫⁻ ξ in boxSet F q, ‖𝓕 (T₃ l) ξ‖ₑ ^ 2)) := by
    intro q l
    calc ∫⁻ ξ in boxSet F q, ‖𝓕 (pd l (dbarEc F φ)) ξ‖ₑ ^ 2
        ≤ ∫⁻ ξ in boxSet F q, 3 * (‖𝓕 (T₁ l) ξ‖ₑ ^ 2 + ‖𝓕 (T₂ l) ξ‖ₑ ^ 2 +
            ‖𝓕 (T₃ l) ξ‖ₑ ^ 2) := by
          refine lintegral_mono fun ξ => ?_
          rw [hF]; exact enorm_add3_sq_le _ _ _
      _ = 3 * ((∫⁻ ξ in boxSet F q, ‖𝓕 (T₁ l) ξ‖ₑ ^ 2) + ((∫⁻ ξ in boxSet F q,
            ‖𝓕 (T₂ l) ξ‖ₑ ^ 2) + ∫⁻ ξ in boxSet F q, ‖𝓕 (T₃ l) ξ‖ₑ ^ 2)) := by
          have h12 : AEMeasurable (fun ξ => ‖𝓕 (T₁ l) ξ‖ₑ ^ 2 + ‖𝓕 (T₂ l) ξ‖ₑ ^ 2)
              (volume.restrict (boxSet F q)) := ((hm _ (h₁ l)).add (hm _ (h₂ l))).restrict
          rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left' h12,
            lintegral_add_left' (hm _ (h₁ l)).restrict, add_assoc]
      _ ≤ _ := by gcongr; exact Measure.restrict_le_self
  calc 16 * ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
          ∑ l, ∫⁻ ξ in boxSet F q, ‖𝓕 (pd l (dbarEc F φ)) ξ‖ₑ ^ 2
      ≤ 16 * ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ * ∑ l, 3 * ((∫⁻ ξ, ‖𝓕 (T₁ l) ξ‖ₑ ^ 2) +
          ((∫⁻ ξ in boxSet F q, ‖𝓕 (T₂ l) ξ‖ₑ ^ 2) + ∫⁻ ξ in boxSet F q, ‖𝓕 (T₃ l) ξ‖ₑ ^ 2)) := by
        gcongr with q l; exact hbox q l
    _ = 48 * ((∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹) * ∑ l, ∫⁻ ξ, ‖𝓕 (T₁ l) ξ‖ₑ ^ 2) +
          48 * ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
            ∑ l, ((∫⁻ ξ in boxSet F q, ‖𝓕 (T₂ l) ξ‖ₑ ^ 2) +
              ∫⁻ ξ in boxSet F q, ‖𝓕 (T₃ l) ξ‖ₑ ^ 2) := by
        have hq : ∀ q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ * ∑ l, 3 * ((∫⁻ ξ,
            ‖𝓕 (T₁ l) ξ‖ₑ ^ 2) + ((∫⁻ ξ in boxSet F q, ‖𝓕 (T₂ l) ξ‖ₑ ^ 2) +
              ∫⁻ ξ in boxSet F q, ‖𝓕 (T₃ l) ξ‖ₑ ^ 2)) =
            3 * (((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ * ∑ l, ∫⁻ ξ, ‖𝓕 (T₁ l) ξ‖ₑ ^ 2) +
              3 * (((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ * ∑ l, ((∫⁻ ξ in boxSet F q,
                ‖𝓕 (T₂ l) ξ‖ₑ ^ 2) + ∫⁻ ξ in boxSet F q, ‖𝓕 (T₃ l) ξ‖ₑ ^ 2)) := fun q => by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
        simp_rw [hq]
        rw [tsum_add, ENNReal.tsum_mul_left,
          ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        ring
    _ = _ := by rw [tsum_two_pow_inv]; ring

/-- Product rule for `∂_e`. -/
theorem dbarEc_mul (F : HabFrame) {χ u : R3 → ℂ} (hχ : Differentiable ℝ χ)
    (hu : Differentiable ℝ u) (x : R3) :
    dbarEc F (fun y => χ y * u y) x = dbarEc F χ x * u x + χ x * dbarEc F u x := by
  simp only [dbarEc, pd_mul hχ hu, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The split for `∂_e`.** If `∂_e u = −i g u`, then
`∂ₗ∂_e(χu) = ∂ₗ((∂_e χ) u) − i (∂ₗ g) χu − i g ∂ₗ(χu)`. -/
theorem pd_dbarEc_mul_transport (F : HabFrame) {χ u g : R3 → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hu : ContDiff ℝ ∞ u) (hg : Differentiable ℝ g)
    (ht : ∀ x, dbarEc F u x = -Complex.I * g x * u x) (l : Fin 3) (x : R3) :
    pd l (dbarEc F (fun y => χ y * u y)) x =
      pd l (fun y => dbarEc F χ y * u y) x - Complex.I * (pd l g x * (χ x * u x)) -
        Complex.I * (g x * pd l (fun y => χ y * u y) x) := by
  have hχd : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hud : Differentiable ℝ u := hu.differentiable (by simp)
  have hcu : Differentiable ℝ fun y => χ y * u y := hχd.mul hud
  have hdu : Differentiable ℝ fun y => dbarEc F χ y * u y :=
    ((contDiff_dbarEc F hχ).differentiable (by simp)).mul hud
  have hgc : Differentiable ℝ fun y => g y * (χ y * u y) := hg.mul hcu
  have e : dbarEc F (fun y => χ y * u y) =
      fun y => dbarEc F χ y * u y + (-Complex.I) * (g y * (χ y * u y)) := by
    funext y; rw [dbarEc_mul F hχd hud, ht]; ring
  rw [e, pd_add' hdu (hgc.const_mul (-Complex.I))]
  rw [show (fun y => -Complex.I * (g y * (χ y * u y))) =
    fun y => (-Complex.I) * (fun z => g z * (χ z * u z)) y from rfl]
  rw [pd_const_mul' hgc, pd_mul hg hcu]
  ring

theorem pd_cexp {h : R3 → ℂ} (hh : Differentiable ℝ h) (j : Fin 3) (x : R3) :
    pd j (fun y => Complex.exp (h y)) x = Complex.exp (h x) * pd j h x := by
  unfold pd
  rw [((hh x).hasFDerivAt.cexp).fderiv]
  simp

theorem dbarEc_cexp (F : HabFrame) {h : R3 → ℂ} (hh : Differentiable ℝ h) (x : R3) :
    dbarEc F (fun y => Complex.exp (h y)) x = Complex.exp (h x) * dbarEc F h x := by
  simp only [dbarEc, pd_cexp hh, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem dbarEc_add_const_mul (F : HabFrame) {f h : R3 → ℂ} (hf : Differentiable ℝ f)
    (hh : Differentiable ℝ h) (c : ℂ) (x : R3) :
    dbarEc F (fun y => f y + c * h y) x = dbarEc F f x + c * dbarEc F h x := by
  simp only [dbarEc]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pd_add' hf (hh.const_mul c)]
  rw [show (fun y => c * h y) = fun y => c * (fun z => h z) y from rfl, pd_const_mul' hh]
  ring

theorem conj_dbarC_rotHabFrame (U : Rot) (j : Fin 3) :
    conj (dbarC (rotHabFrame U) j) = rotFrameZ U j := by
  rw [conj_dbarC]
  simp [rotHabFrame, rotFrameZ]

/-- `∂_e Φ(g) = g` on the frame `rotHabFrame U`. -/
theorem dbarEc_cauchyPhase (U : Rot) {g : R3 → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g) (x : R3) :
    dbarEc (rotHabFrame U) (cauchyPhase (rotFrameZ U) g) x = g x := by
  simp_rw [dbarEc, conj_dbarC_rotHabFrame]
  exact dbar_cauchyPhase (isUnitCR_rotFrameZ U) hg hgc x

/-- The exponent of `jKer`: `jKer r U x = exp (jLin r U x)`. -/
def jLin (r : ℝ) (U : Rot) (x : R3) : ℂ :=
  (-2 * Real.pi * Complex.I) * ((innerSL ℝ (r • rotU U (bv 2)) x : ℝ) : ℂ)

theorem jKer_eq_exp (r : ℝ) (U : Rot) (x : R3) : jKer r U x = Complex.exp (jLin r U x) := by
  rw [jKer, jLin, innerSL_apply_apply, real_inner_comm]
  congr 1; push_cast; ring

theorem hasFDerivAt_jLin (r : ℝ) (U : Rot) (x : R3) :
    HasFDerivAt (jLin r U) ((-2 * Real.pi * Complex.I) •
      (Complex.ofRealCLM.comp (innerSL ℝ (r • rotU U (bv 2))))) x := by
  have h := ((Complex.ofRealCLM.comp (innerSL ℝ (r • rotU U (bv 2)))).hasFDerivAt
    (x := x)).const_mul (-2 * Real.pi * Complex.I)
  convert h using 1
  funext y; simp [jLin]

theorem differentiable_jLin (r : ℝ) (U : Rot) : Differentiable ℝ (jLin r U) :=
  fun x => (hasFDerivAt_jLin r U x).differentiableAt

/-- `∂_e jLin = 0`: the twist direction `U e₃` is orthogonal to the plane of `ζ`. -/
theorem dbarEc_jLin (r : ℝ) (U : Rot) (x : R3) : dbarEc (rotHabFrame U) (jLin r U) x = 0 := by
  simp only [dbarEc, conj_dbarC_rotHabFrame, pd, (hasFDerivAt_jLin r U x).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    Complex.ofRealCLM_apply, EuclideanSpace.inner_single_right, smul_eq_mul]
  have h0 := inner_rotU_bv U 0 2
  have h1 := inner_rotU_bv U 1 2
  simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ite_false] at h0 h1
  simp only [rotFrameZ, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three] at h0 h1 ⊢
  have e0 : ((rotU U (bv 0) 0 * rotU U (bv 2) 0 + rotU U (bv 0) 1 * rotU U (bv 2) 1 +
      rotU U (bv 0) 2 * rotU U (bv 2) 2 : ℝ) : ℂ) = 0 := by rw [h0]; simp
  have e1 : ((rotU U (bv 1) 0 * rotU U (bv 2) 0 + rotU U (bv 1) 1 * rotU U (bv 2) 1 +
      rotU U (bv 1) 2 * rotU U (bv 2) 2 : ℝ) : ℂ) = 0 := by rw [h1]; simp
  push_cast at e0 e1
  simp only [one_mul, starRingEnd_apply, star_trivial]
  push_cast
  linear_combination (-2 * Real.pi * Complex.I * r) * e0 +
    (-2 * Real.pi * Complex.I * r * Complex.I) * e1

/-- **Transport equation of the amplitude.** For `u = E · e^{-iΦ(g)}` (`E = jKer r U`),
`∂_e u = −i g u` on the frame `rotHabFrame U`. -/
theorem dbarEc_amp_transport (r : ℝ) (U : Rot) {g : R3 → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g) (x : R3) :
    dbarEc (rotHabFrame U)
        (fun y => jKer r U y * Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) g y)) x =
      -Complex.I * g x *
        (jKer r U x * Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) g x)) := by
  have hΦ : Differentiable ℝ (cauchyPhase (rotFrameZ U) g) :=
    (contDiff_cauchyPhase (isUnitCR_rotFrameZ U) hg hgc).differentiable (by simp)
  have e : (fun y => jKer r U y * Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) g y)) =
      fun y => Complex.exp (jLin r U y + (-Complex.I) * cauchyPhase (rotFrameZ U) g y) := by
    funext y; rw [jKer_eq_exp, ← Complex.exp_add]
  have hd : Differentiable ℝ fun y => jLin r U y + (-Complex.I) * cauchyPhase (rotFrameZ U) g y :=
    (differentiable_jLin r U).add (hΦ.const_mul _)
  rw [e, dbarEc_cexp _ hd,
    dbarEc_add_const_mul _ (differentiable_jLin r U) hΦ, dbarEc_jLin, dbarEc_cauchyPhase U hg hgc,
    jKer_eq_exp, ← Complex.exp_add]
  ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
