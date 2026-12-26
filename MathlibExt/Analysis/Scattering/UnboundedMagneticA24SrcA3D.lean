/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D

/-!
# The A-part source per frame for the CGO amplitude (rung A2-4c, part 3)

Plan: `haberman-mag-stab-3d/a2/d5c/D5C_A24_PLAN.md`. Theorem A is **possibly new**; this file is one
step of its A-part source bound, not the theorem.

* `enorm_srcA_le_parts`: `srcA_eq` with the transport term `0` and the `τ(A − A^low)` term taken
  against any `b = a` on a ball outside which `A = A^low`;
* `enorm_srcA_habAmp_le`: for `a = habAmp χ ψ (100T) U P r` and the test `θw`, the `A²` and Hölder
  terms bounded by `(τ^{-1/2} Σ‖Aⱼ‖₄² + 2Σ‖Aⱼ‖₄) ampNorm(ψ'a) (Cθ X(w))^{1/2}`, the transport
  term `0`; the `q`-part of `(0, −iA)`, the high-frequency term against `ψ'a` and `conj(Δa)` are
  left for the good-frame lemmas (`habSrcQ_good`, `habSrcHigh_good`, `enorm_integral_lapS_amp_le`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Metric Set Real LineDeriv
open scoped ENNReal ContDiff ComplexConjugate FourierTransform SchwartzMap
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D (ampNorm)
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D (lpLow)

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA24SrcA3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open HabermanCGOEquation3D UnboundedMagneticBilin3D in
/-- **`srcA` split into its five live terms** (`srcA_eq`), with the transport term zero and the
`τ(A − A^low)` term taken against any `b = a` on a ball outside which `A = A^low`. -/
theorem enorm_srcA_le_parts (τ : ℝ) (F : HabFrame) {P : MagPot} (hP : MagIntCoeff P)
    {Alow : Fin 3 → E3 → ℝ} (hA : ∀ m, Integrable fun x => (Alow m x : ℂ)) {R' : ℝ}
    (hD : ∀ j (x : E3), R' ≤ ‖x‖ → P.A j x - Alow j x = 0) {a b w : 𝓢(E3, ℂ)}
    (hab : ∀ x ∈ ball (0 : E3) R', b x = a x)
    (htr : ∫ x, conj (transDefect τ F Alow a x) * w x = 0) :
    ‖srcA τ F P a w‖ₑ ≤ ‖∫ x, srcA2I P w (schwartzConj a) x‖ₑ +
      ‖∫ x, ∑ j, 2 * Complex.I * (P.A j x : ℂ) * sGrad (schwartzConj a) j x * w x‖ₑ +
      ‖srcQ (gradDatum P) a w‖ₑ + ‖∫ x, srcHighI τ F P Alow b w x‖ₑ +
      ‖∫ x, conj (lapS a x) * w x‖ₑ := by
  have hH : (∫ x, srcHighI τ F P Alow a w x) = ∫ x, srcHighI τ F P Alow b w x := by
    congr 1; funext x; unfold srcHighI
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hx : x ∈ ball (0 : E3) R'
    · rw [hab x hx]
    · rw [mem_ball, dist_zero_right, not_lt] at hx
      rw [hD j x hx]; simp
  rw [srcA_eq τ F hP hA a w, htr, mul_zero, sub_zero, hH]
  have e : srcQ (gradDatum P) a w = ∫ x, srcQI (gradDatum P) w (schwartzConj a) x := rfl
  rw [e]
  set A2 := ∫ x, srcA2I P w (schwartzConj a) x
  set Q := ∫ x, srcQI (gradDatum P) w (schwartzConj a) x
  set G := ∫ x, ∑ j, 2 * Complex.I * (P.A j x : ℂ) * sGrad (schwartzConj a) j x * w x
  set H := ∫ x, srcHighI τ F P Alow b w x
  set L := ∫ x, conj (lapS a x) * w x
  calc ‖A2 + (Q + G) + (H - L)‖ₑ ≤ ‖A2‖ₑ + (‖Q‖ₑ + ‖G‖ₑ) + (‖H‖ₑ + ‖L‖ₑ) :=
        (eNorm_add_le _ _).trans (add_le_add ((eNorm_add_le _ _).trans
          (add_le_add le_rfl (eNorm_add_le _ _))) eNorm_sub_le)
    _ = _ := by ring

open HabermanCGOEquation3D UnboundedMagneticBilin3D UnboundedMagneticA2AmpNorms3D
  UnboundedMagneticJIdentity3D UnboundedMagneticExpand3D in
/-- **Per-frame `srcA` bound for the CGO amplitude** `a = habAmp χ ψ (100T) U P r` against `θw`
(`θ = 0` off the ball where `χ = 1`; `A = 0` and `ψ = 0` off `ball 0 R'`; `b = ψ' a`, `ψ' = 1` on
`ball 0 R'`): the `A²` and Hölder terms are
`(τ^{-1/2} Σ‖Aⱼ‖₄² + 2Σ‖Aⱼ‖₄) ampNorm b (Cθ X(w))^{1/2}`,
the transport term is `0`, and the `q`-part of `(0, −iA)`, the `τ(A − A^low)` term against `b` and
the `conj(Δa)` term are left as they are. -/
theorem enorm_srcA_habAmp_le (θ : 𝓢(E3, ℂ)) :
    ∃ Cθ : ℝ, 0 ≤ Cθ ∧ ∀ {χ ψ ψ' : 𝓢(E3, ℂ)}, HasCompactSupport (χ : E3 → ℂ) →
      HasCompactSupport (ψ : E3 → ℂ) → (∀ x, conj (ψ x) = ψ x) → (∀ x, ‖ψ x‖ ≤ 1) →
      ∀ {Rθ R' : ℝ}, (∀ x, Rθ ≤ ‖x‖ → θ x = 0) → (∀ x ∈ ball (0 : E3) Rθ, χ x = 1) →
      (∀ x : E3, R' ≤ ‖x‖ → ψ x = 0) → (∀ x ∈ ball (0 : E3) R', ψ' x = 1) →
      ∀ {P : MagPot}, MagIntCoeff P → (∀ j (x : E3), R' ≤ ‖x‖ → P.A j x = 0) →
      ∀ {τ T : ℝ}, 1 ≤ τ → 0 < T → ∀ (U : Rot) (r : ℝ) (w : 𝓢(E3, ℂ)),
        ‖srcA τ (rotHabFrame U) P (habAmp χ ψ (100 * T) U P r)
            (HabermanLocalizedSmall3D.schwartzMul θ w)‖ₑ ≤
          ((ENNReal.ofReal τ)⁻¹ ^ (1 / 2 : ℝ) *
              (∑ j, eLpNorm (fun x => (P.A j x : ℂ)) 4 volume ^ 2) +
            2 * ∑ j, eLpNorm (fun x => (P.A j x : ℂ)) 4 volume) *
            ampNorm τ (fun x => ψ' x * habAmp χ ψ (100 * T) U P r x) *
            (ENNReal.ofReal Cθ * habX τ (rotHabFrame U) (1 / 2) w) ^ (1 / 2 : ℝ) +
          ‖srcQ (gradDatum P) (habAmp χ ψ (100 * T) U P r)
            (HabermanLocalizedSmall3D.schwartzMul θ w)‖ₑ +
          ‖∫ x, srcHighI τ (rotHabFrame U) P (habAlow ψ T P)
            (HabermanLocalizedSmall3D.schwartzMul ψ' (habAmp χ ψ (100 * T) U P r))
            (HabermanLocalizedSmall3D.schwartzMul θ w) x‖ₑ +
          ‖∫ x, conj (lapS (habAmp χ ψ (100 * T) U P r) x) *
            HabermanLocalizedSmall3D.schwartzMul θ w x‖ₑ := by
  obtain ⟨Cθ, hCθ, hX⟩ := UnboundedMagneticA24Dual3D.habX_schwartzMul_le θ
  refine ⟨Cθ, hCθ, ?_⟩
  intro χ ψ ψ' hχc hψc hψr hψb Rθ R' hθ0 hχ1 hψ0 hψ'1 P hP hA0 τ T hτ hT U r w
  have hτ0 : 0 < τ := lt_of_lt_of_le one_pos hτ
  have hN : (0 : ℝ) < 100 * T := by positivity
  set a := habAmp χ ψ (100 * T) U P r
  set b := HabermanLocalizedSmall3D.schwartzMul ψ' a
  set w' := HabermanLocalizedSmall3D.schwartzMul θ w
  set Alow := habAlow ψ T P
  have hcast : ∀ j x, ((Alow j x : ℝ) : ℂ) = ψ x * lpLow (100 * T) (fun y => (P.A j y : ℂ)) x :=
    fun j x => habAlow_cast hψr T P j x
  have hAl : ∀ m, Integrable fun x => (Alow m x : ℂ) := fun m => by
    simp only [hcast]
    exact integrable_psi_mul ψ.continuous.aestronglyMeasurable hψb
      (integrable_lpLow hN (hP.A m))
  have hD : ∀ j (x : E3), R' ≤ ‖x‖ → P.A j x - Alow j x = 0 := fun j x hx => by
    have h1 : ((Alow j x : ℝ) : ℂ) = 0 := by rw [hcast, hψ0 x hx, zero_mul]
    rw [hA0 j x hx, zero_sub, neg_eq_zero]; exact_mod_cast h1
  have hab : ∀ x ∈ ball (0 : E3) R', b x = a x := fun x hx => by
    simp only [b, HabermanLocalizedSmall3D.schwartzMul_apply, hψ'1 x hx, one_mul]
  have htr := UnboundedMagneticA24Terms3D.integral_transDefect_habAmp_eq_zero hχc hψc hψr hχ1 hθ0
    τ hT U hP.A r w
  have hsplit := enorm_srcA_le_parts τ (rotHabFrame U) hP hAl hD hab htr
  have hAG := UnboundedMagneticA24Terms3D.enorm_A2_gradRest_le hτ0 (rotHabFrame U) hP hA0 hab w'
  have hXw := hX τ hτ (rotHabFrame U) w
  have hb : ampNorm τ (⇑b) = ampNorm τ (fun x => ψ' x * habAmp χ ψ (100 * T) U P r x) := by
    congr 1; funext x; exact HabermanLocalizedSmall3D.schwartzMul_apply ψ' a x
  rw [hb] at hAG
  refine hsplit.trans ?_
  have hAG' : ‖∫ x, srcA2I P w' (schwartzConj a) x‖ₑ +
      ‖∫ x, ∑ j, 2 * Complex.I * (P.A j x : ℂ) * sGrad (schwartzConj a) j x * w' x‖ₑ ≤
      ((ENNReal.ofReal τ)⁻¹ ^ (1 / 2 : ℝ) *
          (∑ j, eLpNorm (fun x => (P.A j x : ℂ)) 4 volume ^ 2) +
        2 * ∑ j, eLpNorm (fun x => (P.A j x : ℂ)) 4 volume) *
        ampNorm τ (fun x => ψ' x * habAmp χ ψ (100 * T) U P r x) *
        (ENNReal.ofReal Cθ * habX τ (rotHabFrame U) (1 / 2) w) ^ (1 / 2 : ℝ) :=
    hAG.trans (by gcongr)
  calc _ ≤ (‖∫ x, srcA2I P w' (schwartzConj a) x‖ₑ +
      ‖∫ x, ∑ j, 2 * Complex.I * (P.A j x : ℂ) * sGrad (schwartzConj a) j x * w' x‖ₑ) +
      ‖srcQ (gradDatum P) a w'‖ₑ + ‖∫ x, srcHighI τ (rotHabFrame U) P Alow b w' x‖ₑ +
      ‖∫ x, conj (lapS a x) * w' x‖ₑ := le_rfl
    _ ≤ _ := by gcongr

end MathlibExt.Analysis.Scattering.UnboundedMagneticA24SrcA3D
