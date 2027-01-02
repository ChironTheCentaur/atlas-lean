/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D` (`BR-T3-SCAT-2`)

* Axiom guards (`[propext, Classical.choice, Quot.sound]`) on all public `SCAT-2` theorems.
* Concrete general-anisotropic (`a₁ = 2, a₂ = 3, b = 1/2`) non-vacuous witness instantiating
  `frozen_tensor_xray_half_sobolev_coercive` with an explicit compactly supported tent cutoff `χ`.
* Concrete physical-space semantic gauge-kernel witness: a nonzero Schwartz potential `v`
  (built from a smooth compactly supported bump on `ℝ³`) yields a nonzero tensor field
  `u = d_F^{curv} v` (`u 1 0 = 4 ≠ 0`) annihilated identically by `frozenTensorXRay` for every
  `(λ, θ, x)`, showing the `div_F^{curv}` solenoidal penalty cannot be dropped.
* Batched `fail_if_success` signature-mismatch controls confirming key hypotheses cannot be
  omitted.
-/

namespace MathlibExtTest.Analysis.Scattering.ScatteringTensorFrozenOp3D

open MeasureTheory Set Real Complex SchwartzMap
open scoped ContDiff
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D

/-! ## Axiom Guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D.norm_sq_parabolicGaussFactor'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_sq_parabolicGaussFactor

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D.integral_parabolicGauss_zero'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_parabolicGauss_zero

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D.integral_parabolicGauss_one'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_parabolicGauss_one

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D.integral_parabolicGauss_two'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_parabolicGauss_two

/--
info:
'MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D.frozenTensorXRay_dScatCurvedOp_eq_zero'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frozenTensorXRay_dScatCurvedOp_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D.fourier_frozenTensorXRay'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_frozenTensorXRay

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D.fourier_divScatCurvedOp'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_divScatCurvedOp

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D.frozenNormalForm_ge_scatNormalQuad'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frozenNormalForm_ge_scatNormalQuad

/--
info:
'MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D.frozen_tensor_xray_half_sobolev_coercive'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frozen_tensor_xray_half_sobolev_coercive

/--
info:
'MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D.frozen_tensor_xray_solenoidal_injective'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frozen_tensor_xray_solenoidal_injective

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D.frozen_normalGauge_injective'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frozen_normalGauge_injective

/-! ## Concrete General-Anisotropic (`b = 1/2`) Non-Vacuous Witnesses -/

private lemma aniso_bend_bounds (θ : ℝ) :
    (1 : ℝ) ≤ bendForm 2 3 (1 / 2) (Real.cos θ) (Real.sin θ) ∧
      bendForm 2 3 (1 / 2) (Real.cos θ) (Real.sin θ) ≤ 4 := by
  unfold bendForm
  have hcs := Real.cos_sq_add_sin_sq θ
  have hsq1 := sq_nonneg (Real.cos θ - Real.sin θ)
  have hsq2 := sq_nonneg (Real.cos θ + Real.sin θ)
  constructor <;> nlinarith

/-- Non-vacuous general-anisotropic (`a₁ = 2, a₂ = 3, b = 1/2`) instantiation of
`frozen_tensor_xray_half_sobolev_coercive` with concrete tent cutoff `χ(λ) = max (1 - |λ|) 0`. -/
example :
    ∃ c > 0, ∀ u : Fin 6 → 𝓢(E3, ℂ),
      c * halfSobolevNormSq6 1 (fun i => u i) ≤
        frozenNormalForm 1 2 3 (1 / 2) (fun lam => max (1 - |lam|) 0) (fun i => u i) +
          negThreeHalfSobolevNormSq3 1 (divScatCurvedOp 1 2 3 (1 / 2) (fun i => u i)) := by
  let χ : ℝ → ℝ := fun lam => max (1 - |lam|) 0
  have hχ_cont : Continuous χ := by fun_prop
  have hχ_supp : ∀ lam : ℝ, 1 < |lam| → χ lam = 0 := fun lam h => by
    simp [χ, max_eq_right (by linarith : 1 - |lam| ≤ 0)]
  have hχ_pos : 0 < ∫ lam : ℝ, χ lam ^ 2 := by
    have hcs : HasCompactSupport (fun lam : ℝ => χ lam ^ 2) := by
      refine HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) fun lam hlam => ?_
      have hgt : 1 < |lam| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hlam
        rcases hlam with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      simp [hχ_supp lam hgt]
    have hint : Integrable (fun lam : ℝ => χ lam ^ 2) :=
      (hχ_cont.pow 2).integrable_of_hasCompactSupport hcs
    exact integral_pos_of_integrable_nonneg_ne_zero (hχ_cont.pow 2) hint
      (fun _ => sq_nonneg _) (x := 0) (by simp [χ])
  obtain ⟨c, hc, hcoerc⟩ :=
    frozen_tensor_xray_half_sobolev_coercive (F := 1) (κ_min := 1) (κ_max := 4) (S := 1)
      zero_lt_one zero_lt_one (by norm_num) zero_lt_one hχ_cont hχ_supp hχ_pos
  exact ⟨c, hc, hcoerc 2 3 (1 / 2) aniso_bend_bounds⟩

/-- **Physical-space semantic gauge-kernel witness**: a smooth compactly supported bump potential
`v = (b, 0, 0)` produces a NONZERO symmetric 2-tensor field `u = d_F^{curv} v` (`u 1 0 = 4 ≠ 0`)
whose frozen parabolic X-ray transform vanishes identically at every `(λ, θ, x)`, proving the
`div_F^{curv}` solenoidal gauge penalty is mathematically necessary. -/
example :
    ∃ (v : Fin 3 → 𝓢(E3, ℂ)),
      dScatCurvedOp 1 2 3 (1 / 2) (fun j => v j) 1 0 ≠ 0 ∧
      ∀ (lam θ : ℝ) (x : E3),
        frozenTensorXRay 1 2 3 (1 / 2) lam θ
          (dScatCurvedOp 1 2 3 (1 / 2) (fun j => v j)) x = 0 := by
  let b : ContDiffBump (0 : E3) := ⟨1, 2, zero_lt_one, by norm_num⟩
  have hcs : HasCompactSupport (fun x : E3 => (b x : ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hcd : ContDiff ℝ ∞ (fun x : E3 => (b x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  let bS : 𝓢(E3, ℂ) := hcs.toSchwartzMap hcd
  let v : Fin 3 → 𝓢(E3, ℂ) := fun j => if j = 0 then bS else 0
  refine ⟨v, ?_, fun lam θ x => ?_⟩
  · have hb0 : bS 0 = 1 := by
      change (b 0 : ℂ) = 1
      have : b 0 = 1 := b.one_of_mem_closedBall (by simp [b.rIn_pos.le])
      simp [this]
    have hv1 : (v 1 : E3 → ℂ) = 0 := by funext y; simp [v]
    have hcd0 : coordDeriv 1 (v 1 : E3 → ℂ) 0 = 0 := by
      unfold coordDeriv
      rw [hv1]
      simp
    simp only [dScatCurvedOp, v, ↓reduceIte, hb0, hcd0, add_zero]
    norm_num
  · have hκ : 0 < bendForm 2 3 (1 / 2) (Real.cos θ) (Real.sin θ) :=
      lt_of_lt_of_le zero_lt_one (aniso_bend_bounds θ).1
    exact frozenTensorXRay_dScatCurvedOp_eq_zero zero_lt_one hκ v x

/-! ## Batched `fail_if_success` Signature-Mismatch Controls -/

example : True := by
  fail_if_success
    have : ∀ (F κ_min κ_max S : ℝ), 0 < κ_min → κ_min ≤ κ_max → 0 < S →
        ∀ (χ : ℝ → ℝ), Continuous χ → (∀ lam, S < |lam| → χ lam = 0) →
        (0 < ∫ lam, χ lam ^ 2) → ∃ c > 0, ∀ (a₁ a₂ b : ℝ),
          (∀ θ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
            bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
          ∀ u : Fin 6 → 𝓢(E3, ℂ),
            c * halfSobolevNormSq6 F (fun i => u i) ≤
              frozenNormalForm F a₁ a₂ b χ (fun i => u i) +
                negThreeHalfSobolevNormSq3 F (divScatCurvedOp F a₁ a₂ b (fun i => u i)) :=
      fun _ _ _ _ h1 h2 h3 _ h4 h5 h6 =>
        frozen_tensor_xray_half_sobolev_coercive h1 h2 h3 h4 h5 h6
  fail_if_success
    have : ∀ (F κ_min κ_max a₁ a₂ b ε : ℝ), 0 < F → 0 < κ_min → κ_min ≤ κ_max → 0 < ε →
        (∀ θ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
          bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
        ∀ u : Fin 6 → 𝓢(E3, ℂ),
          (∀ lam, |lam| ≤ ε → ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ x : E3,
            frozenTensorXRay F a₁ a₂ b lam θ (fun i => u i) x = 0) →
          ∀ i x, u i x = 0 :=
      fun _ _ _ _ _ _ _ hF hk1 hk2 he hb u hx =>
        frozen_tensor_xray_solenoidal_injective hF hk1 hk2 he hb u hx
  trivial

end MathlibExtTest.Analysis.Scattering.ScatteringTensorFrozenOp3D
