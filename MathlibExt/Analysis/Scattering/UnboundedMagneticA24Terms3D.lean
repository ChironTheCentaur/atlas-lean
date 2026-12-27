/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA24Lap3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcHighBound3D

/-!
# The transport and Hölder terms of the A-part source (rung A2-4c, part 1)

Plan: `haberman-mag-stab-3d/a2/d5c/D5C_A24_PLAN.md`. Theorem A is **possibly new**; this file is one
step of its A-part source bound, not the theorem.

* `transDefect_habAmp_eq_zero`, `integral_transDefect_habAmp_eq_zero`: for the CGO amplitude
  `a = habAmp χ ψ (100T) U P r` and `A^low = habAlow ψ T P` (`ψ` real), the transport defect
  `ζ·∇a + i(ζ·A^low)a` vanishes where `χ = 1`, so its term of `srcA_eq` against `θw` is `0`;
* `eLpNorm_sGrad_conj_le`: `‖∂ⱼ b̄‖₄ ≤ √τ ampNorm τ b` (`L⁴` between `L²` and `L^∞`);
* `enorm_A2_gradRest_le`: the `A²` term and the Hölder rest `2i Σ Aⱼ ∂ⱼā w` are
  `≤ (τ^{-1/2} Σ‖Aⱼ‖₄² + 2 Σ‖Aⱼ‖₄) ampNorm τ b X^{1/2}(w)^{1/2}` for any `b = a` on a ball
  outside which `A = 0` (so `b = ψ' a` with the Lemma aq cut `ψ'`, frame-uniform via `ampNorm`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Metric Set Real LineDeriv
open scoped ENNReal ContDiff ComplexConjugate FourierTransform SchwartzMap
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseGs3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D (lpLow)
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D (ampNorm)
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D (isUnitCR_rotFrameZ)

local notation "R3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D

/-- `ζ_m = τ · conj (dbarC F m)`. -/
theorem habZeta_eq (τ : ℝ) (F : HabFrame) (m : Fin 3) :
    habZeta τ F m = (τ : ℂ) * conj (dbarC F m) := by
  simp only [habZeta, dbarC, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

/-- `conj (dbarC (rotHabFrame U) m) = rotFrameZ U m`. -/
theorem conj_dbarC_rotHabFrame (U : Rot) (m : Fin 3) :
    conj (dbarC (rotHabFrame U) m) = rotFrameZ U m := by
  simp only [dbarC, rotHabFrame, rotFrameZ, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, PiLp.neg_apply]
  push_cast; ring

/-- Derivatives of `χ u` where `χ = 1` on an open ball are those of `u`. -/
theorem pd_mul_eq_of_one {χ u : R3 → ℂ} {R : ℝ} (hχ1 : ∀ x ∈ ball (0 : R3) R, χ x = 1)
    {x : R3} (hx : x ∈ ball (0 : R3) R) (j : Fin 3) :
    BoundedMagneticCalderonStatement3D.pd j (fun y => χ y * u y) x =
      BoundedMagneticCalderonStatement3D.pd j u x := by
  unfold BoundedMagneticCalderonStatement3D.pd
  have h : (fun y => χ y * u y) =ᶠ[nhds x] u := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [hχ1 y hy, one_mul]
  rw [h.fderiv_eq]

/-- **The transport defect vanishes where `χ = 1`**: for the CGO amplitude
`a = habAmp χ ψ (100T) U P r`
with `A^low = habAlow ψ T P` (`ψ` real), `ζ·∇a + i(ζ·A^low)a = 0` on the ball where `χ = 1`. -/
theorem transDefect_habAmp_eq_zero {χ ψ : 𝓢(R3, ℂ)} (hχc : HasCompactSupport (χ : R3 → ℂ))
    (hψc : HasCompactSupport (ψ : R3 → ℂ)) (hψr : ∀ x, conj (ψ x) = ψ x) {R : ℝ}
    (hχ1 : ∀ x ∈ ball (0 : R3) R, χ x = 1) (τ : ℝ) {T : ℝ} (hT : 0 < T) (U : Rot) {P : MagPot}
    (hA : ∀ j, Integrable (fun y => (P.A j y : ℂ))) (r : ℝ) {x : R3} (hx : x ∈ ball (0 : R3) R) :
    transDefect τ (rotHabFrame U) (habAlow ψ T P) (habAmp χ ψ (100 * T) U P r) x = 0 := by
  have hN : (0 : ℝ) < 100 * T := by positivity
  set g := gsOne ψ (100 * T) U P with hg_def
  set u : R3 → ℂ := fun y => jKer r U y *
    Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) g y) with hu_def
  have hgs : ContDiff ℝ ∞ g := contDiff_gsOne (ψ.smooth ⊤) hN U hA
  have hgsc : HasCompactSupport g := hasCompactSupport_gsOne hψc _ U P
  have ha : (⇑(habAmp χ ψ (100 * T) U P r)) = fun y => χ y * u y := by
    funext y; rw [habAmp_apply hχc hψc hN U hA r y]; simp only [u, g]; ring
  have hpd : ∀ m, ((∂_{HabermanCGOSobolev3D.unitE m} (habAmp χ ψ (100 * T) U P r) :
      𝓢(R3, ℂ)) x) = BoundedMagneticCalderonStatement3D.pd m u x := fun m => by
    rw [← UnboundedMagneticCGO3D.pd_schwartz, ha, pd_mul_eq_of_one hχ1 hx]
  have htr := dbarEc_amp_transport r U hgs hgsc x
  have hdb : ∑ m, habZeta τ (rotHabFrame U) m * BoundedMagneticCalderonStatement3D.pd m u x =
      (τ : ℂ) * (-Complex.I * g x * u x) := by
    rw [← htr, dbarEc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [habZeta_eq]; ring
  have hlow : ∑ m, habZeta τ (rotHabFrame U) m * ((habAlow ψ T P m x : ℝ) : ℂ) =
      (τ : ℂ) * g x := by
    rw [hg_def, gsOne_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [habZeta_eq, conj_dbarC_rotHabFrame, habAlow_cast hψr]
    have hre : ((lpLow (100 * T) (fun y => (P.A m y : ℂ)) x).re : ℂ) =
        lpLow (100 * T) (fun y => (P.A m y : ℂ)) x :=
      Complex.conj_eq_iff_re.1 (conj_lpLow _ (fun y => Complex.conj_ofReal _) x)
    rw [hre]; ring
  have hax : habAmp χ ψ (100 * T) U P r x = u x := by
    rw [ha]; simp only [hχ1 x hx, one_mul]
  simp only [transDefect, hpd, hdb, hlow, hax]
  ring

/-- The transport-defect term of `srcA_eq` against `θw` is zero when `θ = 0` off the ball where
`χ = 1`. -/
theorem integral_transDefect_habAmp_eq_zero {χ ψ : 𝓢(R3, ℂ)} (hχc : HasCompactSupport (χ : R3 → ℂ))
    (hψc : HasCompactSupport (ψ : R3 → ℂ)) (hψr : ∀ x, conj (ψ x) = ψ x) {R : ℝ}
    (hχ1 : ∀ x ∈ ball (0 : R3) R, χ x = 1) {θ : 𝓢(R3, ℂ)} (hθ : ∀ x, R ≤ ‖x‖ → θ x = 0)
    (τ : ℝ) {T : ℝ} (hT : 0 < T) (U : Rot) {P : MagPot}
    (hA : ∀ j, Integrable (fun y => (P.A j y : ℂ))) (r : ℝ) (w : 𝓢(R3, ℂ)) :
    ∫ x, conj (transDefect τ (rotHabFrame U) (habAlow ψ T P) (habAmp χ ψ (100 * T) U P r) x) *
      HabermanLocalizedSmall3D.schwartzMul θ w x = 0 := by
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ ball (0 : R3) R
  · simp [transDefect_habAmp_eq_zero hχc hψc hψr hχ1 τ hT U hA r hx]
  · rw [mem_ball, dist_zero_right, not_lt] at hx
    simp [HabermanLocalizedSmall3D.schwartzMul_apply, hθ x hx]

/-- `‖f‖₄ ≤ ‖f‖∞^{1/2} ‖f‖₂^{1/2}`. -/
theorem eLpNorm_four_le_sqrt {E : Type*} [NormedAddCommGroup E] {f : R3 → E}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 4 volume ≤ (eLpNorm f ⊤ volume * eLpNorm f 2 volume) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_exponent_top hf]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat]
  set S := eLpNormEssSup f volume
  have h4 : ∫⁻ x, ‖f x‖ₑ ^ (4 : ℝ) ≤ S ^ (2 : ℝ) * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) := by
    rw [← lintegral_const_mul'' _ (hf.eNorm.pow_const _)]
    refine lintegral_mono_ae ((ae_le_eLpNormEssSup (f := f)).mono fun x hx => ?_)
    rw [show (4 : ℝ) = 2 + 2 by norm_num,
      ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    gcongr
  calc (∫⁻ x, ‖f x‖ₑ ^ (4 : ℝ)) ^ (1 / 4 : ℝ)
      ≤ (S ^ (2 : ℝ) * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ)) ^ (1 / 4 : ℝ) :=
        ENNReal.rpow_le_rpow h4 (by norm_num)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      norm_num

open UnboundedMagneticCGO3D HabermanCGOEquation3D HabermanCGOSobolev3D UnboundedMagneticBilin3D in
/-- `‖∂ⱼ b̄‖₄ ≤ √τ · ampNorm τ b`: the `L⁴` interpolation of `‖∇b‖∞ ≤ τ ampNorm` and
`‖∇b‖₂ ≤ ampNorm`. -/
theorem eLpNorm_sGrad_conj_le {τ : ℝ} (hτ : 0 < τ) (b : 𝓢(R3, ℂ)) (j : Fin 3) :
    eLpNorm (sGrad (schwartzConj b) j) 4 volume ≤
      ENNReal.ofReal (Real.sqrt τ) * ampNorm τ b := by
  have hpt : ∀ x, ‖sGrad (schwartzConj b) j x‖ₑ ≤ ‖fderiv ℝ (⇑b) x‖ₑ := fun x => by
    rw [sGrad_schwartzConj, SchwartzMap.lineDerivOp_apply_eq_fderiv, ← ofReal_norm,
      ← ofReal_norm, Complex.norm_conj]
    refine ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    rw [show ‖unitE j‖ = 1 by simp [unitE], mul_one]
  have hfm : AEStronglyMeasurable (fderiv ℝ (⇑b)) volume :=
    (b.smooth ⊤).continuous_fderiv (by simp) |>.aestronglyMeasurable
  refine (eLpNorm_mono_eNorm
    (∂_{unitE j} (schwartzConj b) : 𝓢(R3, ℂ)).continuous.aestronglyMeasurable hpt).trans
    ((eLpNorm_four_le_sqrt hfm).trans ?_)
  have h1 : eLpNorm (fderiv ℝ (⇑b)) ⊤ volume ≤ ENNReal.ofReal τ * ampNorm τ b := by
    have : eLpNorm (fderiv ℝ (⇑b)) ⊤ volume =
        ENNReal.ofReal τ * (ENNReal.ofReal τ⁻¹ * eLpNorm (fderiv ℝ (⇑b)) ⊤ volume) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hτ.le, mul_inv_cancel₀ hτ.ne', ENNReal.ofReal_one,
        one_mul]
    rw [this]; gcongr
    unfold ampNorm
    exact le_add_right (le_add_right (le_add_self))
  have h2 : eLpNorm (fderiv ℝ (⇑b)) 2 volume ≤ ampNorm τ b := by
    unfold ampNorm; exact le_add_self
  calc (eLpNorm (fderiv ℝ (⇑b)) ⊤ volume * eLpNorm (fderiv ℝ (⇑b)) 2 volume) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal τ * ampNorm τ b * ampNorm τ b) ^ (1 / 2 : ℝ) := by
        gcongr
    _ = _ := by
        rw [mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← sq,
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Real.sqrt_eq_rpow,
          ← ENNReal.ofReal_rpow_of_nonneg hτ.le (by norm_num)]
        norm_num

open UnboundedMagneticBilin3D in
/-- Derivatives of two Schwartz functions agreeing on an open ball agree there. -/
theorem sGrad_eq_of_eqOn' {w w' : 𝓢(R3, ℂ)} {R' : ℝ} (hww : ∀ x ∈ ball (0 : R3) R', w' x = w x)
    (j : Fin 3) {x : R3} (hx : x ∈ ball (0 : R3) R') : sGrad w' j x = sGrad w j x := by
  simp only [sGrad, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hev : (⇑w' : R3 → ℂ) =ᶠ[nhds x] ⇑w :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => hww y hy
  rw [hev.fderiv_eq]

open UnboundedMagneticCGO3D HabermanCGOEquation3D HabermanCGOSobolev3D UnboundedMagneticBilin3D in
/-- **The `A²` and Hölder-rest terms of `srcA_eq`** for an amplitude `a` that agrees with `b` on a
ball outside which `A = 0`: both are
`≤ (τ^{-1/2} Σ‖Aⱼ‖₄² + 2 Σ‖Aⱼ‖₄) ampNorm τ b X^{1/2}(w)^{1/2}`. -/
theorem enorm_A2_gradRest_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {P : MagPot}
    (hP : MagIntCoeff P) {R' : ℝ} (hA0 : ∀ j x, R' ≤ ‖x‖ → P.A j x = 0) {a b : 𝓢(R3, ℂ)}
    (hab : ∀ x ∈ ball (0 : R3) R', b x = a x) (w : 𝓢(R3, ℂ)) :
    ‖∫ x, srcA2I P w (schwartzConj a) x‖ₑ +
        ‖∫ x, ∑ j, 2 * Complex.I * (P.A j x : ℂ) * sGrad (schwartzConj a) j x * w x‖ₑ ≤
      ((ENNReal.ofReal τ)⁻¹ ^ (1 / 2 : ℝ) *
          (∑ j, eLpNorm (fun x => (P.A j x : ℂ)) 4 volume ^ 2) +
        2 * ∑ j, eLpNorm (fun x => (P.A j x : ℂ)) 4 volume) *
        ampNorm τ b * habX τ F (1 / 2) w ^ (1 / 2 : ℝ) := by
  have hcb : ∀ x ∈ ball (0 : R3) R', schwartzConj b x = schwartzConj a x := fun x hx => by
    rw [schwartzConj_apply, schwartzConj_apply, hab x hx]
  have hfar : ∀ j x, x ∉ ball (0 : R3) R' → (P.A j x : ℂ) = 0 := fun j x hx => by
    rw [mem_ball, dist_zero_right, not_lt] at hx; simp [hA0 j x hx]
  have e1 : ∫ x, srcA2I P w (schwartzConj a) x = ∫ x, srcA2I P w (schwartzConj b) x := by
    congr 1; funext x; unfold srcA2I
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hx : x ∈ ball (0 : R3) R'
    · rw [hcb x hx]
    · simp [hfar j x hx]
  have e3 : (∫ x, ∑ j, 2 * Complex.I * (P.A j x : ℂ) * sGrad (schwartzConj a) j x * w x) =
      ∫ x, ∑ j, 2 * Complex.I * (P.A j x : ℂ) * sGrad (schwartzConj b) j x * w x := by
    congr 1; funext x
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hx : x ∈ ball (0 : R3) R'
    · rw [sGrad_eq_of_eqOn' hcb j hx]
    · simp [hfar j x hx]
  rw [e1, e3]
  have h1 := UnboundedMagneticSrcSplit3D.norm_integral_srcA2I_le hτ F hP (schwartzConj b) w
  have h3 := UnboundedMagneticSrcSplit3D.norm_integral_gradRest_le hτ F hP (schwartzConj b) w
  have hbinf : eLpNorm (⇑(schwartzConj b)) ⊤ volume ≤ ampNorm τ b := by
    have : eLpNorm (⇑(schwartzConj b)) ⊤ volume = eLpNorm (⇑b) ⊤ volume := by
      refine eLpNorm_congr_norm_ae (schwartzConj b).continuous.aestronglyMeasurable
        b.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      rw [schwartzConj_apply, Complex.norm_conj]
    rw [this]; unfold ampNorm
    exact le_add_right (le_add_right (le_add_right le_rfl))
  have hsq : ∀ j, eLpNorm (sGrad (schwartzConj b) j) 4 volume ≤
      ENNReal.ofReal (Real.sqrt τ) * ampNorm τ b :=
    eLpNorm_sGrad_conj_le hτ b
  have hX : ((ENNReal.ofReal τ)⁻¹ * habX τ F (1 / 2) w) ^ (1 / 2 : ℝ) =
      (ENNReal.ofReal τ)⁻¹ ^ (1 / 2 : ℝ) * habX τ F (1 / 2) w ^ (1 / 2 : ℝ) :=
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
  have hone : ENNReal.ofReal (Real.sqrt τ) * (ENNReal.ofReal τ)⁻¹ ^ (1 / 2 : ℝ) = 1 := by
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hτ.le (by norm_num),
      ENNReal.inv_rpow, ENNReal.mul_inv_cancel]
    · exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hτ) ENNReal.ofReal_ne_top).ne'
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  rw [hX] at h1 h3
  calc _ ≤ (∑ j, eLpNorm (fun x => (P.A j x : ℂ)) 4 volume ^ 2) *
          eLpNorm (⇑(schwartzConj b)) ⊤ volume *
            ((ENNReal.ofReal τ)⁻¹ ^ (1 / 2 : ℝ) * habX τ F (1 / 2) w ^ (1 / 2 : ℝ)) +
        2 * (∑ j, eLpNorm (fun x => (P.A j x : ℂ)) 4 volume *
          eLpNorm (sGrad (schwartzConj b) j) 4 volume) *
            ((ENNReal.ofReal τ)⁻¹ ^ (1 / 2 : ℝ) * habX τ F (1 / 2) w ^ (1 / 2 : ℝ)) :=
        add_le_add h1 h3
    _ ≤ (∑ j, eLpNorm (fun x => (P.A j x : ℂ)) 4 volume ^ 2) *
          ampNorm τ b *
            ((ENNReal.ofReal τ)⁻¹ ^ (1 / 2 : ℝ) * habX τ F (1 / 2) w ^ (1 / 2 : ℝ)) +
        2 * (∑ j, eLpNorm (fun x => (P.A j x : ℂ)) 4 volume *
          (ENNReal.ofReal (Real.sqrt τ) * ampNorm τ b)) *
            ((ENNReal.ofReal τ)⁻¹ ^ (1 / 2 : ℝ) * habX τ F (1 / 2) w ^ (1 / 2 : ℝ)) := by
        gcongr with j
        exact hsq j
    _ = _ := by
        rw [← Finset.sum_mul]
        have : ∀ y z u : ℝ≥0∞, 2 * (y * (ENNReal.ofReal (Real.sqrt τ) * z)) *
            ((ENNReal.ofReal τ)⁻¹ ^ (1 / 2 : ℝ) * u) =
            2 * y * z * u * (ENNReal.ofReal (Real.sqrt τ) * (ENNReal.ofReal τ)⁻¹ ^ (1 / 2 : ℝ)) :=
          fun y z u => by ring
        rw [this, hone]; ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D
