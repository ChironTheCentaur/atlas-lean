/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticConjForm3D

/-!
# The magnetic perturbation as a bounded bilinear form on `Ẋ^{1/2}` (Theorem A, MS5a)

B. Haberman, arXiv:1512.01580, proof of Theorem 1.1: the contraction for
`L_{A,q,ζ} ψ = f` needs `‖L_{A,q,ζ} + Δ_ζ‖_{Ẋ^{1/2}_ζ → Ẋ^{-1/2}_ζ} ≪ Z₁` (localization estimate
`(loc)` plus the `X^{1/2} → X^{-1/2}` bounds of Lemmas U1, U2, aq).

The CGO kit (AH93) solves `ψ = Δ_ζ⁻¹ℓ + Δ_ζ⁻¹ B(·, Jψ)` for a bounded bilinear
`B : Ẋ^{1/2}_ζ × Ẋ^{1/2}_{-ζ} → ℂ`, with the test in the first slot and `Jψ = conj ψ` in the
second. This file builds that `B` for the magnetic perturbation:

* `magBilinIntegrand`: the integrand `b(u, v)` with `conj b(conj χ, conj f) =
  magConjIntegrand f χ` (`conj_magConjIntegrand`), so the kit's identity
  `conj B(ι conj χ, J ψ)` is the conjugated form of `UnboundedMagneticConjForm3D`;
* `magBilin`: `b` as a bilinear map on Schwartz space (coefficients in `L¹`);
* `magBilin_local`: `b(u, v) = b(φu, φv)` when `φ = 1` on an open set off which the coefficients
  vanish;
* `exists_habBilin_dot_of_local`: Haberman's Lemma 6.2 for **any** localized bilinear form: an
  `X^{1/2}` bound gives an `Ẋ^{1/2}` bound and the extension;
* `exists_magBilin_dot`: the extension, from the per-frame named input `HabMagBilinSmall` (the
  squared `X^{1/2}_ζ × X^{1/2}_{-ζ}` bound, i.e. `Z₁² ≤ ε`).

`HabMagBilinSmall` is what Lemmas U1 (MS2) and U2/aq (MS4, averaged route) discharge frame by
frame; it is a hypothesis here, not an assumption about every frame.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D

open MeasureTheory Filter LineDeriv
open scoped SchwartzMap ENNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanLocalization3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticConjForm3D

/-! ## Section 1: Lemma 6.2 for any localized bilinear form -/

section Generic

/-- **Haberman's Lemma 6.2, any localized bilinear form.** If `b(u, v) = b(φu, φv)` and
`|b(u, v)|² ≤ ε² ‖u‖²_{X^{1/2}_ζ} ‖v‖²_{X^{1/2}_{-ζ}}`, then `b` extends to
`B : Ẋ^{1/2}_ζ × Ẋ^{1/2}_{-ζ} → ℂ` with `‖B‖ ≤ C ε`, `C` depending only on `φ`. -/
theorem exists_habBilin_dot_of_local (φ : 𝓢(R3, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (b : 𝓢(R3, ℂ) →ₗ[ℂ] 𝓢(R3, ℂ) →ₗ[ℂ] ℂ),
      (∀ u v, b u v = b (schwartzMul φ u) (schwartzMul φ v)) → ∀ ε : ℝ, 0 ≤ ε →
      (∀ u v, ‖b u v‖ₑ ^ 2 ≤
        ENNReal.ofReal (ε ^ 2) * habX τ F (1 / 2) u * habX τ F.neg (1 / 2) v) →
      ∃ B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ, ‖B‖ ≤ C * ε ∧
        ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) = b u v := by
  obtain ⟨C, hC0, hC⟩ := habermanLemma61 φ
  refine ⟨C, hC0, fun τ hτ F b hloc ε hε hX => ?_⟩
  have hb : ∀ u v, ‖b u v‖ ≤ C * ε * ‖habEmbedDot τ F u‖ * ‖habEmbedDot τ F.neg v‖ := by
    intro u v
    rw [mul_assoc]
    refine norm_le_of_enorm_sq_le (by positivity) ?_
    rw [hloc]
    refine (hX _ _).trans ?_
    have h1 := hC τ hτ F u _ (schwartzMul_apply φ u)
    have h2 := hC τ hτ F.neg v _ (schwartzMul_apply φ v)
    calc ENNReal.ofReal (ε ^ 2) * habX τ F (1 / 2) (schwartzMul φ u) *
          habX τ F.neg (1 / 2) (schwartzMul φ v)
        ≤ ENNReal.ofReal (ε ^ 2) * (ENNReal.ofReal C * habXdot τ F (1 / 2) u) *
          (ENNReal.ofReal C * habXdot τ F.neg (1 / 2) v) := by gcongr
      _ = ENNReal.ofReal ((C * ε * (‖habEmbedDot τ F u‖ * ‖habEmbedDot τ F.neg v‖)) ^ 2) := by
        rw [habXdot_half_eq, habXdot_half_eq, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  obtain ⟨B, hB, hBe⟩ := exists_habBilin_ext τ F F.neg b (by positivity) hb
  exact ⟨B, hB, hBe⟩

end Generic

/-! ## Section 2: the magnetic bilinear integrand and the conjugation bridge -/

section Integrand

/-- `b(u, v)`: the transpose-conjugate of `magConjIntegrand`, as the kit's `B` needs it
(test `u` in `Ẋ^{1/2}_ζ`, `v = conj ψ` in `Ẋ^{1/2}_{-ζ}`). -/
def magBilinIntegrand (τ : ℝ) (F : HabFrame) (P : MagPot) (u : R3 → ℂ) (Du : Fin 3 → R3 → ℂ)
    (v : R3 → ℂ) (Dv : Fin 3 → R3 → ℂ) (x : R3) : ℂ :=
  (∑ j, (Complex.I * (P.A j x : ℂ) * (u x * Dv j x) - Complex.I * (P.A j x : ℂ) * (Du j x * v x) +
      2 * Complex.I * conj (habZeta τ F j) * (P.A j x : ℂ) * (u x * v x) +
      (P.A j x : ℂ) ^ 2 * (u x * v x) - conj (P.g j x) * (u x * Dv j x) -
      conj (P.g j x) * (Du j x * v x))) +
    conj (P.g0 x) * (u x * v x)

/-- **Conjugation bridge.** `conj (magConjIntegrand f χ) = b(conj χ, conj f)`. -/
theorem conj_magConjIntegrand (τ : ℝ) (F : HabFrame) (P : MagPot) (f : R3 → ℂ)
    (Df : Fin 3 → R3 → ℂ) (χ : R3 → ℂ) (Dχ : Fin 3 → R3 → ℂ) (x : R3) :
    conj (magConjIntegrand τ F P f Df χ Dχ x) =
      magBilinIntegrand τ F P (fun y => conj (χ y)) (fun j y => conj (Dχ j y))
        (fun y => conj (f y)) (fun j y => conj (Df j y)) x := by
  simp only [magConjIntegrand, magBilinIntegrand, Fin.sum_univ_three, map_add, map_sub, map_mul,
    map_pow, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ring

end Integrand

/-! ## Section 3: `b` on Schwartz space -/

section Schwartz

/-- The coefficients of `b` are integrable (compactly supported `A ∈ L²`, `g₀, gⱼ ∈ L¹`). -/
structure MagIntCoeff (P : MagPot) : Prop where
  A : ∀ j, Integrable fun x => (P.A j x : ℂ)
  A2 : ∀ j, Integrable fun x => (P.A j x : ℂ) ^ 2
  g0 : Integrable P.g0
  g : ∀ j, Integrable (P.g j)

theorem integrable_conj {c : R3 → ℂ} (hc : Integrable c) : Integrable fun x => conj (c x) :=
  Complex.conjCLE.toContinuousLinearMap.integrable_comp hc

theorem integrable_coeff_mul {c : R3 → ℂ} (hc : Integrable c) (w : 𝓢(R3, ℂ)) :
    Integrable fun x => c x * w x :=
  hc.mul_bdd w.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => SchwartzMap.norm_le_seminorm ℝ w x)

theorem integrable_coeff_mul₂ {c : R3 → ℂ} (hc : Integrable c) (w w' : 𝓢(R3, ℂ)) :
    Integrable fun x => c x * (w x * w' x) :=
  (integrable_coeff_mul hc (schwartzMul w w')).congr
    (Eventually.of_forall fun x => by simp only [schwartzMul_apply])

/-- The Schwartz gradient, as `Du`. -/
abbrev sGrad (u : 𝓢(R3, ℂ)) : Fin 3 → R3 → ℂ := fun j x => (∂_{unitE j} u : 𝓢(R3, ℂ)) x

theorem integrable_magBilinIntegrand (τ : ℝ) (F : HabFrame) {P : MagPot} (hP : MagIntCoeff P)
    (u v : 𝓢(R3, ℂ)) :
    Integrable (magBilinIntegrand τ F P u (sGrad u) v (sGrad v)) := by
  unfold magBilinIntegrand
  refine (integrable_finsetSum _ fun j _ => ?_).add
    (integrable_coeff_mul₂ (integrable_conj hP.g0) u v)
  have hIA := (hP.A j).const_mul Complex.I
  have hζA := (hP.A j).const_mul (2 * Complex.I * conj (habZeta τ F j))
  refine (((((integrable_coeff_mul₂ hIA u (∂_{unitE j} v)).sub
    (integrable_coeff_mul₂ hIA (∂_{unitE j} u) v)).add
    (integrable_coeff_mul₂ hζA u v)).add (integrable_coeff_mul₂ (hP.A2 j) u v)).sub
    (integrable_coeff_mul₂ (integrable_conj (hP.g j)) u (∂_{unitE j} v))).sub
    (integrable_coeff_mul₂ (integrable_conj (hP.g j)) (∂_{unitE j} u) v) |>.congr ?_
  exact Eventually.of_forall fun x => by simp only [Pi.add_apply, Pi.sub_apply]

/-- `b` as a bilinear map on Schwartz space. -/
def magBilin (τ : ℝ) (F : HabFrame) {P : MagPot} (hP : MagIntCoeff P) :
    𝓢(R3, ℂ) →ₗ[ℂ] 𝓢(R3, ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun u v => ∫ x, magBilinIntegrand τ F P u (sGrad u) v (sGrad v) x)
    (fun u u' v => by
      rw [← integral_add (integrable_magBilinIntegrand τ F hP u v)
        (integrable_magBilinIntegrand τ F hP u' v)]
      congr 1; funext x
      simp only [magBilinIntegrand, sGrad, lineDerivOp_add, add_apply,
        Fin.sum_univ_three]
      ring)
    (fun c u v => by
      rw [smul_eq_mul, ← integral_const_mul]
      congr 1; funext x
      simp only [magBilinIntegrand, sGrad, lineDerivOp_smul, smul_apply, smul_eq_mul,
        Fin.sum_univ_three]
      ring)
    (fun u v v' => by
      rw [← integral_add (integrable_magBilinIntegrand τ F hP u v)
        (integrable_magBilinIntegrand τ F hP u v')]
      congr 1; funext x
      simp only [magBilinIntegrand, sGrad, lineDerivOp_add, add_apply,
        Fin.sum_univ_three]
      ring)
    (fun c u v => by
      rw [smul_eq_mul, ← integral_const_mul]
      congr 1; funext x
      simp only [magBilinIntegrand, sGrad, lineDerivOp_smul, smul_apply, smul_eq_mul,
        Fin.sum_univ_three]
      ring)

theorem magBilin_apply (τ : ℝ) (F : HabFrame) {P : MagPot} (hP : MagIntCoeff P)
    (u v : 𝓢(R3, ℂ)) :
    magBilin τ F hP u v = ∫ x, magBilinIntegrand τ F P u (sGrad u) v (sGrad v) x := rfl

/-- **Localization.** If the coefficients vanish off an open `U` on which `φ = 1`, then
`b(u, v) = b(φu, φv)`. -/
theorem magBilin_local (τ : ℝ) (F : HabFrame) {P : MagPot} (hP : MagIntCoeff P)
    {φ : 𝓢(R3, ℂ)} {U : Set R3} (hU : IsOpen U) (hφ : ∀ x ∈ U, φ x = 1)
    (hA : ∀ j, ∀ x ∉ U, P.A j x = 0) (hg0 : ∀ x ∉ U, P.g0 x = 0) (hg : ∀ j, ∀ x ∉ U, P.g j x = 0)
    (u v : 𝓢(R3, ℂ)) :
    magBilin τ F hP u v = magBilin τ F hP (schwartzMul φ u) (schwartzMul φ v) := by
  rw [magBilin_apply, magBilin_apply]
  congr 1; funext x
  by_cases hx : x ∈ U
  · have hev : ∀ w : 𝓢(R3, ℂ), (w : R3 → ℂ) =ᶠ[nhds x] schwartzMul φ w :=
      fun w => eventually_of_mem (hU.mem_nhds hx) fun y hy => by
        rw [schwartzMul_apply, hφ y hy, one_mul]
    have hd : ∀ (w : 𝓢(R3, ℂ)) j, (∂_{unitE j} w : 𝓢(R3, ℂ)) x =
        (∂_{unitE j} (schwartzMul φ w) : 𝓢(R3, ℂ)) x := fun w j => by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv,
        (hev w).fderiv_eq]
    have hv : ∀ w : 𝓢(R3, ℂ), w x = schwartzMul φ w x := fun w => (hev w).eq_of_nhds
    simp only [magBilinIntegrand, sGrad, ← hd, ← hv]
  · simp only [magBilinIntegrand, hA _ x hx, hg0 x hx, hg _ x hx, Complex.ofReal_zero, map_zero,
      zero_mul, mul_zero, sub_zero, add_zero, zero_pow two_ne_zero]

end Schwartz

/-! ## Section 4: the extension to `Ẋ^{1/2}_ζ × Ẋ^{1/2}_{-ζ}` -/

section Ext

/-- A Schwartz bump equal to `1` on `ball 0 (max R 0 + 1)`. -/
theorem exists_schwartz_one_on_ball (R : ℝ) :
    ∃ φ : 𝓢(R3, ℂ), ∀ x ∈ Metric.ball (0 : R3) (max R 0 + 1), φ x = 1 := by
  set R' := max R 0 + 1
  have hR'0 : 0 < R' := by positivity
  let b : ContDiffBump (0 : R3) := ⟨R', R' + 1, hR'0, by linarith⟩
  set f : R3 → ℂ := fun x => ((b x : ℝ) : ℂ) with hf
  have hfc : HasCompactSupport f := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hfd : ContDiff ℝ (↑(⊤ : ℕ∞)) f := Complex.ofRealCLM.contDiff.comp b.contDiff
  refine ⟨hfc.toSchwartzMap hfd, fun x hx => ?_⟩
  change f x = 1
  simp only [hf]
  rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), Complex.ofReal_one]

/-- **The per-frame named input** (`Z₁² ≤ ε`): `|b(u, v)|² ≤ ε ‖u‖²_{X^{1/2}_ζ} ‖v‖²_{X^{1/2}_{-ζ}}`
on Schwartz functions, at the one frame `F`. -/
def HabMagBilinSmall (τ : ℝ) (F : HabFrame) (P : MagPot) (ε : ℝ≥0∞) : Prop :=
  ∀ u v : 𝓢(R3, ℂ), ‖∫ x, magBilinIntegrand τ F P u (sGrad u) v (sGrad v) x‖ₑ ^ 2 ≤
    ε * habX τ F (1 / 2) u * habX τ F.neg (1 / 2) v

/-- **MS5a.** For coefficients supported in a fixed bounded set there is `C` such that, at every
`τ ≥ 1` and frame `F` where `HabMagBilinSmall τ F P ε²` holds, `b` extends to
`B : Ẋ^{1/2}_ζ × Ẋ^{1/2}_{-ζ} → ℂ` with `‖B‖ ≤ C ε`. -/
theorem exists_magBilin_dot {P : MagPot} (hP : MagIntCoeff P) {R : ℝ}
    (hA : ∀ j, ∀ x, R < ‖x‖ → P.A j x = 0) (hg0 : ∀ x, R < ‖x‖ → P.g0 x = 0)
    (hg : ∀ j, ∀ x, R < ‖x‖ → P.g j x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (ε : ℝ), 0 ≤ ε →
      HabMagBilinSmall τ F P (ENNReal.ofReal (ε ^ 2)) →
      ∃ B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ, ‖B‖ ≤ C * ε ∧
        ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
          ∫ x, magBilinIntegrand τ F P u (sGrad u) v (sGrad v) x := by
  obtain ⟨φ, hφ⟩ := exists_schwartz_one_on_ball R
  set U : Set R3 := Metric.ball (0 : R3) (max R 0 + 1)
  have hout : ∀ x ∉ U, R < ‖x‖ := fun x hx => by
    simp only [U, Metric.mem_ball, dist_zero_right, not_lt] at hx
    linarith [le_max_left R 0]
  obtain ⟨C, hC0, hC⟩ := exists_habBilin_dot_of_local φ
  refine ⟨C, hC0, fun τ hτ F ε hε hs => ?_⟩
  exact hC τ hτ F (magBilin τ F hP)
    (magBilin_local τ F hP Metric.isOpen_ball hφ (fun j x hx => hA j x (hout x hx))
      (fun x hx => hg0 x (hout x hx)) (fun j x hx => hg j x (hout x hx))) ε hε hs

end Ext

end MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
