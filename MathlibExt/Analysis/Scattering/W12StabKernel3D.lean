/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12RotationLimit3D

/-!
# The tested kernel, uniformly in the frequency (SB3 slice 2, Q10: generic form)

CAL-STAB-ROUGH-W12-3D, rung SB3 (paper `PAPER_STABILITY.md` §4.4, step Q10). RC1's
`rotKernel_uniform_limit` gives, for each fixed `λ`, an eventual bound on
`|K_T(circMap (λ/τ) θ, θ) − symK 0 w g (λ b'(θ))|`. SB2's `lintegral_closedBall_sq_le_of_link`
needs one `ε` for all `0 < λ ≤ ρ` at once (its hypothesis `hK`). This file gives it with an
explicit `ε` in terms of the `L¹` errors of the coefficients.

* `norm_pairFT_sub_le_of_far`: `ŝ` is Lipschitz, `|ŝ(ξ) − ŝ(ξ')| ≤ S ‖ξ − ξ'‖ ‖s‖₁`, when `s`
  vanishes a.e. off the ball of radius `S`.
* `norm_symK_zero_sub_le`: the limit symbol `symK 0 w g` is Lipschitz on the ball of radius `ρ`,
  with constant `symLip S ρ Lg Lw = Lg + ρ S Lg + S Lw` (`Lg = ∑ ‖gₘ‖₁`, `Lw = ‖w‖₁`).
* `rotKernel_uniform_bound`: for `0 < ρ ≤ T`, all `λ ∈ (0, ρ]`, `τ ∈ [T, 2T]`, frames and `θ`,
  `|K_T(circMap (λ/τ) θ, θ) − symK 0 w g (λ b'(θ))| ≤ kerErr`, where
  `kerErr = ρ²/2 ‖r_T‖₁ + ρ ∑ ‖G_T − g‖₁ + ‖V_T − w‖₁ + (ρ²/T) symLip`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12StabKernel3D

open MeasureTheory Filter Set Real
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.W12FreeKernel3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12FreeKernelSymbol3D
open MathlibExt.Analysis.Scattering.W12RotationTest3D
open MathlibExt.Analysis.Scattering.W12RotationLimit3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: Lipschitz bounds for the symbol -/

theorem norm_exp_sub_exp_le (u v : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) - Complex.exp (Complex.I * (v : ℂ))‖ ≤ |u - v| := by
  have e : Complex.exp (Complex.I * (u : ℂ)) - Complex.exp (Complex.I * (v : ℂ)) =
      Complex.exp (Complex.I * (v : ℂ)) * (Complex.exp (Complex.I * ((u - v : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [e, norm_mul, norm_exp_I_inner_aux, one_mul]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := u - v)
where
  norm_exp_I_inner_aux : ‖Complex.exp (Complex.I * (v : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

/-- **`ŝ` is Lipschitz** for `s` vanishing a.e. off the ball of radius `S`. -/
theorem norm_pairFT_sub_le_of_far {s : R3 → ℂ} (hs : Integrable s) {S : ℝ}
    (hS : ∀ᵐ x ∂(volume : Measure R3), S < ‖x‖ → s x = 0) (ξ ξ' : R3) :
    ‖pairFT s ξ - pairFT s ξ'‖ ≤ S * ‖ξ - ξ'‖ * ∫ x, ‖s x‖ := by
  have e : pairFT s ξ - pairFT s ξ' = ∫ x, s x * (Complex.exp (Complex.I * (inner ℝ ξ x : ℝ)) -
      Complex.exp (Complex.I * (inner ℝ ξ' x : ℝ))) := by
    rw [pairFT, pairFT, ← integral_sub (integrable_pairFT_integrand hs ξ)
      (integrable_pairFT_integrand hs ξ')]
    simp only [mul_sub]
  rw [e, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ?_ ?_ ?_)
  · exact ((integrable_pairFT_integrand hs ξ).sub (integrable_pairFT_integrand hs ξ')).norm.congr
      (Eventually.of_forall fun x => by simp only [Pi.sub_apply, mul_sub])
  · exact hs.norm.const_mul _
  · filter_upwards [hS] with x hx
    rw [norm_mul]
    by_cases hxS : S < ‖x‖
    · simp [hx hxS]
    · push Not at hxS
      have h1 := norm_exp_sub_exp_le (inner ℝ ξ x) (inner ℝ ξ' x)
      have h2 : |inner ℝ ξ x - inner ℝ ξ' x| ≤ ‖ξ - ξ'‖ * ‖x‖ := by
        rw [← inner_sub_left]; exact abs_real_inner_le_norm _ _
      have h3 : ‖ξ - ξ'‖ * ‖x‖ ≤ S * ‖ξ - ξ'‖ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hxS (norm_nonneg _)
      calc ‖s x‖ * ‖Complex.exp (Complex.I * (inner ℝ ξ x : ℝ)) -
            Complex.exp (Complex.I * (inner ℝ ξ' x : ℝ))‖ ≤ ‖s x‖ * (S * ‖ξ - ξ'‖) :=
            mul_le_mul_of_nonneg_left (h1.trans (h2.trans h3)) (norm_nonneg _)
        _ = S * ‖ξ - ξ'‖ * ‖s x‖ := by ring

theorem pairFT_zero (ξ : R3) : pairFT (fun _ => (0 : ℂ)) ξ = 0 := by
  simp [pairFT]

/-- The Lipschitz constant of `symK 0 w g` on the ball of radius `ρ`. -/
def symLip (S ρ Lg Lw : ℝ) : ℝ := Lg + ρ * S * Lg + S * Lw

/-- **`symK 0 w g` is Lipschitz on the ball of radius `ρ`** (for `‖ξ'‖ ≤ ρ`). -/
theorem norm_symK_zero_sub_le {w : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hw : Integrable w)
    (hg : ∀ m, Integrable (g m)) {S ρ : ℝ}
    (hwS : ∀ᵐ x ∂(volume : Measure R3), S < ‖x‖ → w x = 0)
    (hgS : ∀ m, ∀ᵐ x ∂(volume : Measure R3), S < ‖x‖ → g m x = 0) (ξ ξ' : R3) (hξ' : ‖ξ'‖ ≤ ρ) :
    ‖symK (fun _ => 0) w g ξ - symK (fun _ => 0) w g ξ'‖ ≤
      ‖ξ - ξ'‖ * symLip S ρ (∑ m, ∫ x, ‖g m x‖) (∫ x, ‖w x‖) := by
  have e : symK (fun _ => 0) w g ξ - symK (fun _ => 0) w g ξ' =
      -(Complex.I * ∑ m, (((ξ m : ℝ) : ℂ) * pairFT (g m) ξ - ((ξ' m : ℝ) : ℂ) * pairFT (g m) ξ'))
        + (pairFT w ξ - pairFT w ξ') := by
    simp only [symK, pairFT_zero, mul_zero, Finset.sum_sub_distrib]
    ring
  rw [e]
  have hterm : ∀ m, ‖((ξ m : ℝ) : ℂ) * pairFT (g m) ξ - ((ξ' m : ℝ) : ℂ) * pairFT (g m) ξ'‖ ≤
      ‖ξ - ξ'‖ * (∫ x, ‖g m x‖) + ρ * (S * ‖ξ - ξ'‖ * ∫ x, ‖g m x‖) := by
    intro m
    have e2 : ((ξ m : ℝ) : ℂ) * pairFT (g m) ξ - ((ξ' m : ℝ) : ℂ) * pairFT (g m) ξ' =
        (((ξ - ξ') m : ℝ) : ℂ) * pairFT (g m) ξ + ((ξ' m : ℝ) : ℂ) * (pairFT (g m) ξ -
          pairFT (g m) ξ') := by
      simp only [PiLp.sub_apply]; push_cast; ring
    rw [e2]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (PiLp.norm_apply_le _ m) (norm_pairFT_le _ ξ) (norm_nonneg _)
        (norm_nonneg _)
    · rw [norm_mul, Complex.norm_real]
      exact mul_le_mul ((PiLp.norm_apply_le _ m).trans hξ')
        (norm_pairFT_sub_le_of_far (hg m) (hgS m) ξ ξ') (norm_nonneg _)
        ((norm_nonneg _).trans hξ')
  have hsum : ‖Complex.I * ∑ m, (((ξ m : ℝ) : ℂ) * pairFT (g m) ξ -
      ((ξ' m : ℝ) : ℂ) * pairFT (g m) ξ')‖ ≤
      ∑ m, (‖ξ - ξ'‖ * (∫ x, ‖g m x‖) + ρ * (S * ‖ξ - ξ'‖ * ∫ x, ‖g m x‖)) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => hterm m)
  have hw' := norm_pairFT_sub_le_of_far hw hwS ξ ξ'
  calc _ ≤ ‖Complex.I * ∑ m, (((ξ m : ℝ) : ℂ) * pairFT (g m) ξ -
        ((ξ' m : ℝ) : ℂ) * pairFT (g m) ξ')‖ + ‖pairFT w ξ - pairFT w ξ'‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_neg]
    _ ≤ ∑ m, (‖ξ - ξ'‖ * (∫ x, ‖g m x‖) + ρ * (S * ‖ξ - ξ'‖ * ∫ x, ‖g m x‖)) +
        S * ‖ξ - ξ'‖ * ∫ x, ‖w x‖ := add_le_add hsum hw'
    _ = _ := by
        simp only [symLip, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring

/-! ## Section 2: the uniform kernel bound -/

/-- The explicit kernel error `ε(T, ρ)`. -/
def kerErr (ρ T er eG eV S Lg Lw : ℝ) : ℝ :=
  ρ ^ 2 / 2 * er + ρ * eG + eV + ρ ^ 2 / T * symLip S ρ Lg Lw

/-- **The tested kernel, uniformly in `λ ≤ ρ`** (Q10 in SB2's form): for `0 < ρ ≤ T`, all
`λ ∈ (0, ρ]`, `τ ∈ [T, 2T]`, frames `(F, e₃)` and `θ`,
`|K_T(circMap (λ/τ) θ, θ) − symK 0 w g (λ b'(θ))| ≤
kerErr ρ T ‖r‖₁ (∑‖G − g‖₁) ‖V − w‖₁ S Lg Lw`. -/
theorem rotKernel_uniform_bound {r V w : R3 → ℂ} {G g : Fin 3 → R3 → ℂ} (hr : Integrable r)
    (hV : Integrable V) (hG : ∀ m, Integrable (G m)) (hw : Integrable w)
    (hg : ∀ m, Integrable (g m)) {S : ℝ} (hS0 : 0 ≤ S)
    (hwS : ∀ᵐ x ∂(volume : Measure R3), S < ‖x‖ → w x = 0)
    (hgS : ∀ m, ∀ᵐ x ∂(volume : Measure R3), S < ‖x‖ → g m x = 0) {ρ T : ℝ} (hρ : 0 < ρ)
    (hρT : ρ ≤ T) :
    ∀ lam ∈ Ioc 0 ρ, ∀ τ ∈ Icc T (2 * T), ∀ (F : HabFrame) (e3 : R3), ‖e3‖ = 1 →
      inner ℝ F.e1 e3 = 0 → inner ℝ F.e2 e3 = 0 → ∀ θ : ℝ,
        ‖freeKerQ τ F e3 r V G (circMap (lam / τ) θ) θ -
          symK (fun _ => 0) w g (lam • circB' F e3 θ)‖ ≤
          kerErr ρ T (∫ x, ‖r x‖) (∑ m, ∫ x, ‖G m x - g m x‖) (∫ x, ‖V x - w x‖) S
            (∑ m, ∫ x, ‖g m x‖) (∫ x, ‖w x‖) := by
  intro lam hlam τ hτ F e3 he3 h13 h23 θ
  have hT0 : 0 < T := hρ.trans_le hρT
  have hτ0 : 0 < τ := hT0.trans_le hτ.1
  set s := lam / τ with hsdef
  have hτs : τ * s = lam := by rw [hsdef]; field_simp
  have hlamτ : lam ≤ τ := hlam.2.trans (hρT.trans hτ.1)
  have habs : |s| ≤ 1 := by
    rw [hsdef, abs_div, abs_of_pos hlam.1, abs_of_pos hτ0, div_le_one hτ0]; exact hlamτ
  set ξ := circleFreq τ F e3 θ + circleFreq τ F.neg e3 (circMap s θ) with hξ
  have hξe : ξ = τ • (circB F e3 θ - circB F e3 (θ - s)) := circleFreq_add_circMap F τ s θ
  have hξn : ‖ξ‖ ≤ ρ := by
    rw [hξe]
    refine (norm_rotFreq_le F he3 h23 τ s θ).trans ?_
    rw [← abs_mul, hτs, abs_of_pos hlam.1]; exact hlam.2
  have hξd : ‖ξ - lam • circB' F e3 θ‖ ≤ ρ ^ 2 / T := by
    rw [hξe, ← hτs]
    refine (norm_rotFreq_sub_le F he3 h23 τ θ habs).trans ?_
    rw [abs_of_pos hτ0]
    have hsq : τ * s ^ 2 = lam ^ 2 / τ := by rw [← hτs]; field_simp
    rw [hsq]
    have h1 : lam ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hlam.1.le hlam.2 2
    calc lam ^ 2 / τ ≤ ρ ^ 2 / τ := by gcongr
      _ ≤ ρ ^ 2 / T := div_le_div_of_nonneg_left (sq_nonneg ρ) hT0 hτ.1
  have hb : ‖lam • circB' F e3 θ‖ ≤ ρ := by
    rw [norm_smul, norm_circB' F he3 h23, mul_one, Real.norm_eq_abs, abs_of_pos hlam.1]
    exact hlam.2
  rw [freeKerQ_eq_symK F he3 h13 h23, ← hξ]
  have hA := norm_symK_sub_le hr (integrable_zero R3 ℂ volume) hV hw hG hg ξ
  simp only [Pi.zero_apply, sub_zero] at hA
  have hA' : ‖symK r V G ξ - symK (fun _ => 0) w g ξ‖ ≤
      ρ ^ 2 / 2 * (∫ x, ‖r x‖) + ρ * (∑ m, ∫ x, ‖G m x - g m x‖) + ∫ x, ‖V x - w x‖ := by
    refine hA.trans ?_
    have hn0 : 0 ≤ ∫ x, ‖r x‖ := integral_nonneg fun _ => norm_nonneg _
    have hg0 : 0 ≤ ∑ m, ∫ x, ‖G m x - g m x‖ :=
      Finset.sum_nonneg fun m _ => integral_nonneg fun _ => norm_nonneg _
    have hsq : ‖ξ‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξn 2
    gcongr
  have hB := norm_symK_zero_sub_le hw hg hwS hgS ξ (lam • circB' F e3 θ) hb
  have hL0 : 0 ≤ symLip S ρ (∑ m, ∫ x, ‖g m x‖) (∫ x, ‖w x‖) := by
    have : 0 ≤ ∑ m, ∫ x, ‖g m x‖ := Finset.sum_nonneg fun m _ => integral_nonneg fun _ =>
      norm_nonneg _
    have : 0 ≤ ∫ x, ‖w x‖ := integral_nonneg fun _ => norm_nonneg _
    unfold symLip; positivity
  have hB' : ‖symK (fun _ => 0) w g ξ - symK (fun _ => 0) w g (lam • circB' F e3 θ)‖ ≤
      ρ ^ 2 / T * symLip S ρ (∑ m, ∫ x, ‖g m x‖) (∫ x, ‖w x‖) :=
    hB.trans (mul_le_mul_of_nonneg_right hξd hL0)
  calc _ ≤ ‖symK r V G ξ - symK (fun _ => 0) w g ξ‖ +
        ‖symK (fun _ => 0) w g ξ - symK (fun _ => 0) w g (lam • circB' F e3 θ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by unfold kerErr; linarith

end MathlibExt.Analysis.Scattering.W12StabKernel3D
