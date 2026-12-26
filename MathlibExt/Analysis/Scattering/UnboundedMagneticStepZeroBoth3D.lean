/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroIdent3D

/-!
# The Step 0 form on two realised remainders (Theorem A, MS6c-2a, step 2b)

For fixed `(f, Df)` with `f ∈ L⁶`, `Df ∈ L²`, `ψ ↦ ∫ s(Φψ, DΦψ, f, Df)` is continuous on
`Ẋ^{1/2}_ζ` (`pair_stepZero_right`): the kernels `(iHⱼ − dⱼ)Dfⱼ + (A₁ⱼ² − A₂ⱼ²) f + d₀ f` lie in
`L^{6/5}` and `−(iHⱼ + dⱼ) f` in `L²`, all with compact support. After cutting the second slot
off near the coefficients (`stepZeroIntegrand_cut_right`), the density step of
`stepZero_identity_left` runs once more, in the first slot: every bounded `B` extending the Step 0
form satisfies `B(ψ₁, ψ₂) = ∫ s(Φ₁ψ₁, DΦ₁ψ₁, Φ₂ψ₂, DΦ₂ψ₂)` (`stepZero_identity_both`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBoth3D

open MeasureTheory Filter
open scoped SchwartzMap ENNReal
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSolB3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroIdent3D

variable {P₁ P₂ : MagPot} {R₀ τ : ℝ}

/-- The coefficient of `v` in `s(v, Dv, f, Df)`. -/
def szK0 (P₁ P₂ : MagPot) (f : R3 → ℂ) (Df : Fin 3 → R3 → ℂ) (x : R3) : ℂ :=
  (∑ j, (Complex.I * ((P₁.A j x : ℂ) - P₂.A j x) - (P₁.g j x - P₂.g j x)) * Df j x) +
    (∑ j, ((P₁.A j x : ℂ) ^ 2 - (P₂.A j x : ℂ) ^ 2) * f x) + (P₁.g0 x - P₂.g0 x) * f x

/-- The coefficient of `Dⱼv` in `s(v, Dv, f, Df)`. -/
def szK1 (P₁ P₂ : MagPot) (f : R3 → ℂ) (j : Fin 3) (x : R3) : ℂ :=
  -((Complex.I * ((P₁.A j x : ℂ) - P₂.A j x) + (P₁.g j x - P₂.g j x)) * f x)

theorem stepZeroIntegrand_eq_kernels (P₁ P₂ : MagPot) (v : R3 → ℂ) (Dv : Fin 3 → R3 → ℂ)
    (f : R3 → ℂ) (Df : Fin 3 → R3 → ℂ) (x : R3) :
    stepZeroIntegrand P₁ P₂ v Dv f Df x =
      szK0 P₁ P₂ f Df x * v x + ∑ j, szK1 P₁ P₂ f j x * Dv j x := by
  simp only [stepZeroIntegrand, szK0, szK1, Fin.sum_univ_three]
  ring

/-- **Cutting off the second slot.** -/
theorem stepZeroIntegrand_cut_right (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀)
    {η : R3 → ℂ} (hη : ∀ x ∈ Metric.ball (0 : R3) (max R₀ 0 + 1), η x = 1) (v : R3 → ℂ)
    (Dv : Fin 3 → R3 → ℂ) (f : R3 → ℂ) (Df : Fin 3 → R3 → ℂ) (x : R3) :
    stepZeroIntegrand P₁ P₂ v Dv f Df x =
      stepZeroIntegrand P₁ P₂ v Dv (fun y => η y * f y) (fun j y => η y * Df j y) x := by
  by_cases hx : x ∈ Metric.ball (0 : R3) (max R₀ 0 + 1)
  · simp only [stepZeroIntegrand, hη x hx, one_mul]
  · have hout : R₀ < ‖x‖ := by
      simp only [Metric.mem_ball, dist_zero_right, not_lt] at hx
      linarith [le_max_left R₀ 0]
    simp only [stepZeroIntegrand, hP₁.A0 _ x hout, hP₁.g00 x hout, hP₁.gj0 _ x hout,
      hP₂.A0 _ x hout, hP₂.g00 x hout, hP₂.gj0 _ x hout, Complex.ofReal_zero, mul_zero,
      zero_mul, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero, sub_self]

theorem hasCompactSupport_of_vanish {k : R3 → ℂ} (h0 : ∀ x, R₀ < ‖x‖ → k x = 0) :
    HasCompactSupport k :=
  HasCompactSupport.intro (isCompact_closedBall 0 R₀) fun x hx => h0 x (by
    simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx)

theorem memLp_szK0 (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀) {f : R3 → ℂ}
    {Df : Fin 3 → R3 → ℂ} (hf : MemLp f 6 volume) (hDf : ∀ j, MemLp (Df j) 2 volume) :
    MemLp (szK0 P₁ P₂ f Df) (6 / 5) volume ∧ HasCompactSupport (szK0 P₁ P₂ f Df) := by
  have hc : ∀ j, MemLp (fun x => Complex.I * ((P₁.A j x : ℂ) - P₂.A j x) -
      (P₁.g j x - P₂.g j x)) 3 volume := fun j =>
    (((hP₁.A3 j).sub (hP₂.A3 j)).const_mul Complex.I).sub ((hP₁.g3 j).sub (hP₂.g3 j))
  have hA2 : ∀ j, MemLp (fun x => (P₁.A j x : ℂ) ^ 2 - (P₂.A j x : ℂ) ^ 2) (3 / 2) volume :=
    fun j => (hP₁.memLp_A2 le_rfl j).sub (hP₂.memLp_A2 le_rfl j)
  have hg0 : MemLp (fun x => P₁.g0 x - P₂.g0 x) (3 / 2) volume := hP₁.g0.sub hP₂.g0
  refine ⟨((memLp_finsetSum Finset.univ fun j _ => (hc j).fun_mul (hDf j)).add
    (memLp_finsetSum Finset.univ fun j _ => (hA2 j).fun_mul hf)).add (hg0.fun_mul hf), ?_⟩
  refine hasCompactSupport_of_vanish (R₀ := R₀) fun x hx => ?_
  simp only [szK0, hP₁.A0 _ x hx, hP₁.g00 x hx, hP₁.gj0 _ x hx, hP₂.A0 _ x hx, hP₂.g00 x hx,
    hP₂.gj0 _ x hx, Complex.ofReal_zero, mul_zero, zero_mul, zero_pow two_ne_zero,
    Finset.sum_const_zero, add_zero, sub_self]

theorem memLp_szK1 (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀) {f : R3 → ℂ}
    (hf : MemLp f 6 volume) (j : Fin 3) :
    MemLp (szK1 P₁ P₂ f j) 2 volume ∧ HasCompactSupport (szK1 P₁ P₂ f j) := by
  have hc : MemLp (fun x => Complex.I * ((P₁.A j x : ℂ) - P₂.A j x) +
      (P₁.g j x - P₂.g j x)) 3 volume :=
    (((hP₁.A3 j).sub (hP₂.A3 j)).const_mul Complex.I).add ((hP₁.g3 j).sub (hP₂.g3 j))
  refine ⟨(hc.fun_mul hf).neg, ?_⟩
  refine hasCompactSupport_of_vanish (R₀ := R₀) fun x hx => ?_
  simp only [szK1, hP₁.A0 _ x hx, hP₁.gj0 _ x hx, hP₂.A0 _ x hx, hP₂.gj0 _ x hx,
    Complex.ofReal_zero, mul_zero, zero_mul, add_zero, sub_self, neg_zero]

variable {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}

/-- **MS6c-2a, step 2b: pairing.** For `f ∈ L⁶`, `Df ∈ L²`, `ψ ↦ ∫ s(Φψ, DΦψ, f, Df)` is
continuous, with integrable integrands. -/
theorem pair_stepZero_right (hR : HabRealise6 τ F Φ DΦ) (hP₁ : MagCoeff P₁ R₀)
    (hP₂ : MagCoeff P₂ R₀) {f : R3 → ℂ} {Df : Fin 3 → R3 → ℂ} (hf : MemLp f 6 volume)
    (hDf : ∀ j, MemLp (Df j) 2 volume) :
    (Continuous fun ψ => ∫ x, stepZeroIntegrand P₁ P₂ (Φ ψ) (fun j => DΦ (unitE j) ψ) f Df x) ∧
    ∀ ψ, Integrable fun x => stepZeroIntegrand P₁ P₂ (Φ ψ) (fun j => DΦ (unitE j) ψ) f Df x := by
  have K0 := memLp_szK0 hP₁ hP₂ hf hDf
  have C0 := pair_65 hR K0.1 K0.2
  have C1 := fun j => pair_L2 (hR.2.2.2.1 (unitE j)) (memLp_szK1 hP₁ hP₂ hf j).1
    (memLp_szK1 hP₁ hP₂ hf j).2
  have hpt : ∀ ψ, (fun x => stepZeroIntegrand P₁ P₂ (Φ ψ) (fun j => DΦ (unitE j) ψ) f Df x) =
      fun x => szK0 P₁ P₂ f Df x * Φ ψ x + ∑ j, szK1 P₁ P₂ f j x * DΦ (unitE j) ψ x :=
    fun ψ => funext fun x => stepZeroIntegrand_eq_kernels P₁ P₂ _ _ f Df x
  have hI1 : ∀ ψ, Integrable fun x => ∑ j, szK1 P₁ P₂ f j x * DΦ (unitE j) ψ x := fun ψ =>
    integrable_finsetSum _ fun j _ => (C1 j).2 ψ
  refine ⟨?_, fun ψ => by rw [hpt ψ]; exact (C0.2 ψ).add (hI1 ψ)⟩
  have he : (fun ψ => ∫ x, stepZeroIntegrand P₁ P₂ (Φ ψ) (fun j => DΦ (unitE j) ψ) f Df x) =
      fun ψ => (∫ x, szK0 P₁ P₂ f Df x * Φ ψ x) +
        ∑ j, ∫ x, szK1 P₁ P₂ f j x * DΦ (unitE j) ψ x := by
    funext ψ
    rw [hpt ψ, integral_add (C0.2 ψ) (hI1 ψ), integral_finsetSum _ fun j _ => (C1 j).2 ψ]
  rw [he]
  exact C0.1.add (continuous_finsetSum _ fun j _ => (C1 j).1)

/-- **MS6c-2a, step 2b: identity.** Every bounded `B` extending the Step 0 form on Schwartz pairs
is the Step 0 integral of the two realised remainders. -/
theorem stepZero_identity_both {Φ₂ : HabXDotSp τ F.neg → R3 → ℂ}
    {DΦ₂ : R3 → HabXDotSp τ F.neg → R3 → ℂ} (hR₁ : HabRealise6 τ F Φ DΦ)
    (hR₂ : HabRealise6 τ F.neg Φ₂ DΦ₂) (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀)
    {B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
      ∫ x, stepZeroIntegrand P₁ P₂ u (sGrad u) v (sGrad v) x)
    (ψ₁ : HabXDotSp τ F) (ψ₂ : HabXDotSp τ F.neg) :
    B ψ₁ ψ₂ = ∫ x, stepZeroIntegrand P₁ P₂ (Φ ψ₁) (fun j => DΦ (unitE j) ψ₁) (Φ₂ ψ₂)
      (fun j => DΦ₂ (unitE j) ψ₂) x := by
  obtain ⟨φ, hφc, hφ⟩ := exists_schwartz_test_one R₀
  have hφ0 := φ.continuous
  obtain ⟨-, h6, h2⟩ := memLp_cut_Phi hR₂ ψ₂ φ hφ0 hφc
  have PC := pair_stepZero_right hR₁ hP₁ hP₂ h6 h2
  have hcut : ∀ ψ, (∫ x, stepZeroIntegrand P₁ P₂ (Φ ψ) (fun j => DΦ (unitE j) ψ) (Φ₂ ψ₂)
      (fun j => DΦ₂ (unitE j) ψ₂) x) = ∫ x, stepZeroIntegrand P₁ P₂ (Φ ψ)
      (fun j => DΦ (unitE j) ψ) (fun y => φ y * Φ₂ ψ₂ y)
      (fun j y => φ y * DΦ₂ (unitE j) ψ₂ y) x := fun ψ =>
    congrArg _ (funext fun x => stepZeroIntegrand_cut_right hP₁ hP₂ hφ _ _ _ _ x)
  have hG : Continuous fun ψ : HabXDotSp τ F => B ψ ψ₂ :=
    B.continuous.clm_apply continuous_const
  have := (denseRange_habEmbedDot τ F).equalizer hG PC.1 (funext fun u => ?_)
  · rw [hcut]; exact congrFun this ψ₁
  simp only [Function.comp_apply]
  rw [stepZero_identity_left hR₂ hP₁ hP₂ hB u ψ₂, ← hcut]
  refine integral_congr_ae ?_
  filter_upwards [hR₁.1 u, hR₁.2.1 (unitE 0) u, hR₁.2.1 (unitE 1) u, hR₁.2.1 (unitE 2) u]
    with x h0 h1 h2 h3
  simp only [stepZeroIntegrand, Fin.sum_univ_three, h0, h1, h2, h3, sGrad]

end MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBoth3D
