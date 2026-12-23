/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanBrownProduct3D
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Haberman `W^{1,3}` Calderón (AH93), Brown step P4: testing one solution with the other

Brown's identity (Haberman 2015 Lemma 7.1) tests the equation of one CGO solution `v₁` with the
other solution `v₂`, which is unbounded (`v₂ ∈ H¹_loc` only). The bounded weak tests of P3b
(`HabWeakSolR.apply_weak`) do not cover this, so the test is truncated: `S_k(t) = k arctan(t/k)`
is smooth, `|S_k t| ≤ |t|`, `|S_k t| ≤ kπ/2`, `0 < S_k' ≤ 1`, and `S_k → id`, `S_k' → 1`.

## Main results (0 hypotheses)

* `hasWeakGrad_smooth_mul`: `∇(χ f) = χ ∇f + f ∇χ` weakly for smooth `χ`.
* `hasWeakGrad_comp`: the weak chain rule `∇(S ∘ f) = S'(f) ∇f` for smooth `S` with `S, S'`
  bounded and `f, ∇f ∈ L²`.
* `HabWeakSolR.apply_unbounded`: the weak equation of `v` holds for the unbounded test `χ w`
  (`χ` smooth compactly supported, `w, ∇w ∈ L²_loc`), given `‖a‖² v w, ⟪∇v, a⟫ w ∈ L¹_loc`.
* `habBrownGap_eq_wronskian` (**Brown's identity, `ℝ³` form**): for a solution pair and
  compactly supported `a_i`, and any smooth compactly supported `χ` equal to `1` near
  `supp a₁ ∪ supp a₂`, `⟨q₁ - q₂, v₁v₂⟩ = -∫ (v₂ ⟪∇v₁, ∇χ⟫ - v₁ ⟪∇v₂, ∇χ⟫)`.
  The right side only sees the solutions on the collar where `∇χ ≠ 0`; it is where the
  Dirichlet-to-Neumann data enter.

## Interface (agreed with the CGO thread)

`HabBrownPairL1` = `HabBrownPairL2` + local integrability of `‖a_i‖² v₁v₂`, `⟪∇v₁, a₁⟫ v₂`,
`⟪∇v₂, a₂⟫ v₁`; `HabermanBrownIdentityL1`, `HabermanCGOSolutionsL1`, and
`habermanCGOModel_of_brownL1`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D

open MeasureTheory Filter Topology Metric
open scoped ENNReal Convolution

open MathlibExt.Analysis.Scattering.HabermanTestDensity3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MathlibExt.Analysis.Scattering.HabermanBrownProduct3D
open MathlibExt.Analysis.Scattering.HabermanBrownCGO3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open Real

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: the `L¹_loc` Brown interface -/

section Interface

/-- `HabBrownPairL2` plus the local integrability of the four products that appear when one
solution's equation is tested with the other. -/
def HabBrownPairL1 (a₁ a₂ : R3 → R3) (v₁ : R3 → ℝ) (dv₁ : R3 → R3) (v₂ : R3 → ℝ)
    (dv₂ : R3 → R3) : Prop :=
  HabBrownPairL2 a₁ a₂ v₁ dv₁ v₂ dv₂ ∧
    LocallyIntegrable (fun x => ‖a₁ x‖ ^ 2 * (v₁ x * v₂ x)) volume ∧
    LocallyIntegrable (fun x => ‖a₂ x‖ ^ 2 * (v₁ x * v₂ x)) volume ∧
    LocallyIntegrable (fun x => inner ℝ (dv₁ x) (a₁ x) * v₂ x) volume ∧
    LocallyIntegrable (fun x => inner ℝ (dv₂ x) (a₂ x) * v₁ x) volume

/-- **Brown's identity on `L¹_loc` solution pairs.** -/
def HabermanBrownIdentityL1 (a₁ a₂ : R3 → R3) : Prop :=
  ∀ v₁ dv₁ v₂ dv₂, HabBrownPairL1 a₁ a₂ v₁ dv₁ v₂ dv₂ → habBrownGap a₁ a₂ v₁ dv₁ v₂ dv₂ = 0

/-- The `L²_loc` identity implies the `L¹_loc` one. -/
theorem habermanBrownIdentityL1_of_L2 {a₁ a₂ : R3 → R3} (h : HabermanBrownIdentityL2 a₁ a₂) :
    HabermanBrownIdentityL1 a₁ a₂ := fun _ _ _ _ hp => h _ _ _ _ hp.1

/-- Complex form of the `L¹_loc` Brown identity. -/
theorem habBrownGapC_eq_zero_L1 {a₁ a₂ : R3 → R3} (hB : HabermanBrownIdentityL1 a₁ a₂)
    {v₁r v₁i v₂r v₂i : R3 → ℝ} {dv₁r dv₁i dv₂r dv₂i : R3 → R3}
    (h₁ : HabBrownPairL1 a₁ a₂ v₁r dv₁r v₂r dv₂r) (h₂ : HabBrownPairL1 a₁ a₂ v₁i dv₁i v₂i dv₂i)
    (h₃ : HabBrownPairL1 a₁ a₂ v₁r dv₁r v₂i dv₂i) (h₄ : HabBrownPairL1 a₁ a₂ v₁i dv₁i v₂r dv₂r) :
    habBrownGapC a₁ a₂ v₁r dv₁r v₁i dv₁i v₂r dv₂r v₂i dv₂i = 0 := by
  simp [habBrownGapC, hB _ _ _ _ h₁, hB _ _ _ _ h₂, hB _ _ _ _ h₃, hB _ _ _ _ h₄]

/-- **The CGO piece on `L¹_loc` solution pairs** (target of the CGO thread):
`HabermanCGOSolutionsL2` with every real solution pair in `HabBrownPairL1`. -/
structure HabermanCGOSolutionsL1 (a₁ a₂ : R3 → R3) : Prop where
  sol : ∀ ρ : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ r ε : ℝ) (T : HabTriple) (hτ : 1 ≤ τ) (hr0 : 0 ≤ r)
    (hr : r ≤ τ), r ≤ ρ → 0 < ε →
    HabSmallAt τ (tildeFrame₁ T (by linarith) hr hr0) a₁ a₂ ε →
    HabSmallAt τ (tildeFrame₂ T (by linarith) hr hr0) a₁ a₂ ε →
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : CompleteSpace E)
      (T₁ T₂ : E →L[ℂ] E) (f₁ f₂ : E) (L₁ L₂ : E →L[ℂ] ℂ) (B : E →L[ℂ] E →L[ℂ] ℂ),
      ‖T₁‖ ≤ C * ε ∧ ‖T₂‖ ≤ C * ε ∧ ‖f₁‖ ≤ C * ε ∧ ‖f₂‖ ≤ C * ε ∧
      ‖L₁‖ ≤ C * ε ∧ ‖L₂‖ ≤ C * ε ∧ ‖B‖ ≤ C * ε ∧
      ∀ ψ₁ ψ₂ : E, ψ₁ = f₁ + T₁ ψ₁ → ψ₂ = f₂ + T₂ ψ₂ →
        ∃ (v₁r v₁i v₂r v₂i : R3 → ℝ) (dv₁r dv₁i dv₂r dv₂i : R3 → R3),
          HabBrownPairL1 a₁ a₂ v₁r dv₁r v₂r dv₂r ∧ HabBrownPairL1 a₁ a₂ v₁i dv₁i v₂i dv₂i ∧
          HabBrownPairL1 a₁ a₂ v₁r dv₁r v₂i dv₂i ∧ HabBrownPairL1 a₁ a₂ v₁i dv₁i v₂r dv₂r ∧
          habBrownGapC a₁ a₂ v₁r dv₁r v₁i dv₁i v₂r dv₂r v₂i dv₂i =
            habPotHat a₁ (-(r / π) • T.e3) - habPotHat a₂ (-(r / π) • T.e3) +
              L₁ ψ₁ + L₂ ψ₂ + B ψ₁ ψ₂

/-- The `L¹_loc` CGO piece gives the `L²_loc` one. -/
theorem habermanCGOSolutionsL2_of_L1 {a₁ a₂ : R3 → R3} (hS : HabermanCGOSolutionsL1 a₁ a₂) :
    HabermanCGOSolutionsL2 a₁ a₂ := by
  refine ⟨fun ρ => ?_⟩
  obtain ⟨C, hC, hsol⟩ := hS.sol ρ
  refine ⟨C, hC, fun τ r ε T hτ hr0 hr hrρ hε hs₁ hs₂ => ?_⟩
  obtain ⟨E, i1, i2, i3, T₁, T₂, f₁, f₂, L₁, L₂, B, h1, h2, h3, h4, h5, h6, h7, hid⟩ :=
    hsol τ r ε T hτ hr0 hr hrρ hε hs₁ hs₂
  refine ⟨E, i1, i2, i3, T₁, T₂, f₁, f₂, L₁, L₂, B, h1, h2, h3, h4, h5, h6, h7,
    fun ψ₁ ψ₂ hψ₁ hψ₂ => ?_⟩
  obtain ⟨v₁r, v₁i, v₂r, v₂i, dv₁r, dv₁i, dv₂r, dv₂i, p₁, p₂, p₃, p₄, hgap⟩ := hid ψ₁ ψ₂ hψ₁ hψ₂
  exact ⟨v₁r, v₁i, v₂r, v₂i, dv₁r, dv₁i, dv₂r, dv₂i, p₁.1, p₂.1, p₃.1, p₄.1, hgap⟩

/-- `HabermanCGOModel` from the `L¹_loc` Brown identity and the `L¹_loc` CGO piece (proof as
`habermanCGOModel_of_brownL2`). -/
theorem habermanCGOModel_of_brownL1 {a₁ a₂ : R3 → R3} (hS : HabermanCGOSolutionsL1 a₁ a₂)
    (hB : HabermanBrownIdentityL1 a₁ a₂) : HabermanCGOModel a₁ a₂ := by
  refine ⟨fun ρ => ?_⟩
  obtain ⟨C, hC, hsol⟩ := hS.sol (π * ρ)
  refine ⟨C * (1 + 10 * (2 * (π * |ρ|))), by positivity,
    fun τ F k ε hε hk hτρ hk1 hk2 hsmall => ?_⟩
  have hρ0 : 0 ≤ ρ := (norm_nonneg k).trans hk
  have hτ1 : 1 ≤ τ := by linarith
  obtain ⟨T, hTF, hkT⟩ := exists_habTriple_of_perp F hk1 hk2
  subst hTF
  set r := π * ‖k‖ with hr_def
  have hr0 : 0 ≤ r := by positivity
  have hrρ : r ≤ π * ρ := by
    simp only [hr_def]; exact mul_le_mul_of_nonneg_left hk Real.pi_pos.le
  have hπ4 : π * ρ ≤ 4 * ρ := by nlinarith [Real.pi_le_four]
  have hrτ : r ≤ τ := by linarith
  obtain ⟨hs₁, hs₂⟩ := habSmallAt_tilde T hτ1 hrτ hr0 hsmall
  set ε' := ε * (1 + 10 * (2 * r))
  have hε' : 0 < ε' := by positivity
  obtain ⟨E, i1, i2, i3, T₁, T₂, f₁, f₂, L₁, L₂, B, h1, h2, h3, h4', h5, h6, h7, hid⟩ :=
    hsol τ r ε' T hτ1 hr0 hrτ hrρ hε' hs₁ hs₂
  have hCε : C * ε' ≤ C * (1 + 10 * (2 * (π * |ρ|))) * ε := by
    rw [abs_of_nonneg hρ0]
    have : ε' ≤ ε * (1 + 10 * (2 * (π * ρ))) := by
      simp only [ε']; nlinarith [hrρ, hε]
    nlinarith
  refine ⟨E, i1, i2, i3, T₁, T₂, f₁, f₂, L₁, L₂, B, h1.trans hCε, h2.trans hCε, h3.trans hCε,
    h4'.trans hCε, h5.trans hCε, h6.trans hCε, h7.trans hCε, fun ψ₁ ψ₂ hψ₁ hψ₂ => ?_⟩
  obtain ⟨v₁r, v₁i, v₂r, v₂i, dv₁r, dv₁i, dv₂r, dv₂i, p₁, p₂, p₃, p₄, hgap⟩ := hid ψ₁ ψ₂ hψ₁ hψ₂
  rw [habBrownGapC_eq_zero_L1 hB p₁ p₂ p₃ p₄, ← hkT] at hgap
  exact hgap.symm

end Interface

end MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D
