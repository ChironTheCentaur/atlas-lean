/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticJBound3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroGood3D

/-!
# The remainder–remainder `jDot` term as a Step 0 form (Theorem A, MS6d)

`∫ g w₁ w₂` with `g = U(e₁+ie₂)·(A₁ − A₂)` is the Step 0 integral of the pair
`jPot = (0, g, 0)`, `zeroPot = (0, 0, 0)` (`stepZeroIntegrand_jPot`). So the whole Step 0 machinery
applies to it: a named bound `HabStepZeroSmall τ F jPot zeroPot ε²` (dischargeable by
`habStepZeroSmall_of_lemmas`, whose datum is then `stepZeroD0 jPot zeroPot = g`) gives
`|∫_B g Φ₁ψ₁ Φ₂ψ₂| ≤ C ε ‖ψ₁‖ ‖ψ₂‖` with `C` independent of `U`, `τ`, `F` (`norm_integral_jDot_ww_le`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D

open MeasureTheory Filter
open scoped SchwartzMap ENNReal LineDeriv
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroPieces3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBoth3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJBound3D

variable {P₁ P₂ : MagPot} {R₀ : ℝ}

/-- The pair potential carrying `g = U(e₁+ie₂)·(A₁ − A₂)` as its `g₀`. -/
def jPot (U : Rot) (P₁ P₂ : MagPot) : MagPot :=
  ⟨fun _ _ => 0, jDot U (potDiff P₁ P₂), fun _ _ => 0⟩

/-- The zero potential. -/
def zeroPot : MagPot := ⟨fun _ _ => 0, fun _ => 0, fun _ _ => 0⟩

theorem stepZeroIntegrand_jPot (U : Rot) (P₁ P₂ : MagPot) (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ)
    (v : R3 → ℂ) (H : Fin 3 → R3 → ℂ) (x : R3) :
    stepZeroIntegrand (jPot U P₁ P₂) zeroPot u G v H x = jDot U (potDiff P₁ P₂) x * u x * v x := by
  simp [stepZeroIntegrand, jPot, zeroPot]

theorem stepZeroD0_jPot (U : Rot) (P₁ P₂ : MagPot) :
    stepZeroD0 (jPot U P₁ P₂) zeroPot = jDot U (potDiff P₁ P₂) := by
  funext x; simp [stepZeroD0, jPot, zeroPot]

theorem jDot_eq_zero_of_lt (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀) (U : Rot) {x : R3}
    (hx : R₀ < ‖x‖) : jDot U (potDiff P₁ P₂) x = 0 := by
  simp [jDot, potDiff, hP₁.A0 _ x hx, hP₂.A0 _ x hx]

theorem memLp_jDot (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀) (U : Rot) {p : ℝ≥0∞}
    (hp : p ≤ 3) : MemLp (jDot U (potDiff P₁ P₂)) p volume := by
  have : jDot U (potDiff P₁ P₂) = fun x => ∑ j, rotFrameZ U j * potDiff P₁ P₂ j x := rfl
  rw [this]
  exact memLp_finsetSum' Finset.univ fun j _ =>
    ((hP₁.memLp_A hp j).sub (hP₂.memLp_A hp j)).const_mul _

theorem magCoeff_zeroPot : MagCoeff zeroPot R₀ :=
  ⟨fun j => by simp [zeroPot],
    fun j => by simp [zeroPot],
    by simp [zeroPot],
    fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem magCoeff_jPot (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀) (U : Rot) :
    MagCoeff (jPot U P₁ P₂) R₀ :=
  ⟨fun j => by simp [jPot],
    fun j => by simp [jPot],
    memLp_jDot hP₁ hP₂ U (le_three_of_le_three_halves le_rfl),
    fun _ _ _ => rfl, fun x hx => jDot_eq_zero_of_lt hP₁ hP₂ U hx, fun _ _ _ => rfl⟩

/-- `exists_stepZeroBilin_dot` with `C` depending on the support radius only. -/
theorem exists_stepZeroBilin_dot_unif (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P₁ P₂ : MagPot} (_hP₁ : MagIntCoeff P₁) (_hP₂ : MagIntCoeff P₂),
      (∀ j, ∀ x, R < ‖x‖ → P₁.A j x = 0) → (∀ x, R < ‖x‖ → P₁.g0 x = 0) →
      (∀ j, ∀ x, R < ‖x‖ → P₁.g j x = 0) →
      (∀ j, ∀ x, R < ‖x‖ → P₂.A j x = 0) → (∀ x, R < ‖x‖ → P₂.g0 x = 0) →
      (∀ j, ∀ x, R < ‖x‖ → P₂.g j x = 0) →
      ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (ε : ℝ), 0 ≤ ε →
      HabStepZeroSmall τ F P₁ P₂ (ENNReal.ofReal (ε ^ 2)) →
      ∃ B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ, ‖B‖ ≤ C * ε ∧
        ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
          ∫ x, stepZeroIntegrand P₁ P₂ u (sGrad u) v (sGrad v) x := by
  obtain ⟨φ, hφ⟩ := exists_schwartz_one_on_ball R
  set U : Set R3 := Metric.ball (0 : R3) (max R 0 + 1)
  have hout : ∀ x ∉ U, R < ‖x‖ := fun x hx => by
    simp only [U, Metric.mem_ball, dist_zero_right, not_lt] at hx
    linarith [le_max_left R 0]
  obtain ⟨C, hC0, hC⟩ := exists_habBilin_dot_of_local φ
  refine ⟨C, hC0, fun {P₁ P₂} hP₁ hP₂ hA₁ hg0₁ hg₁ hA₂ hg0₂ hg₂ τ hτ F ε hε hs => ?_⟩
  exact hC τ hτ F (stepZeroBilin hP₁ hP₂)
    (stepZeroBilin_local hP₁ hP₂ Metric.isOpen_ball hφ (fun j x hx => hA₁ j x (hout x hx))
      (fun x hx => hg0₁ x (hout x hx)) (fun j x hx => hg₁ j x (hout x hx))
      (fun j x hx => hA₂ j x (hout x hx)) (fun x hx => hg0₂ x (hout x hx))
      (fun j x hx => hg₂ j x (hout x hx))) ε hε hs

/-- **The remainder–remainder `jDot` term.** With the named bound for the pair `(jPot, 0)`:
`|∫_B g Φ₁ψ₁ Φ₂ψ₂| ≤ C ε ‖ψ₁‖ ‖ψ₂‖`, `C` uniform in `U`, `τ` and the frame. -/
theorem norm_integral_jDot_ww_le (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀) (hR : R₀ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Rot) (τ : ℝ), 1 ≤ τ → ∀ (F : HabFrame) (ε : ℝ), 0 ≤ ε →
      HabStepZeroSmall τ F (jPot U P₁ P₂) zeroPot (ENNReal.ofReal (ε ^ 2)) →
      ∀ (Φ₁ : HabXDotSp τ F → R3 → ℂ) (DΦ₁ : R3 → HabXDotSp τ F → R3 → ℂ)
        (Φ₂ : HabXDotSp τ F.neg → R3 → ℂ) (DΦ₂ : R3 → HabXDotSp τ F.neg → R3 → ℂ),
        HabRealise6 τ F Φ₁ DΦ₁ → HabRealise6 τ F.neg Φ₂ DΦ₂ →
        ∀ (ψ₁ : HabXDotSp τ F) (ψ₂ : HabXDotSp τ F.neg),
          ‖∫ x, jDot U (potDiff P₁ P₂) x * Φ₁ ψ₁ x * Φ₂ ψ₂ x ∂μB‖ ≤ C * ε * ‖ψ₁‖ * ‖ψ₂‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_stepZeroBilin_dot_unif R₀
  refine ⟨C, hC0, fun U τ hτ F ε hε hs Φ₁ DΦ₁ Φ₂ DΦ₂ hR₁ hR₂ ψ₁ ψ₂ => ?_⟩
  have hJ := magCoeff_jPot hP₁ hP₂ U
  have hZ : MagCoeff zeroPot R₀ := magCoeff_zeroPot
  obtain ⟨B, hBn, hB⟩ := hC hJ.magIntCoeff hZ.magIntCoeff hJ.A0 hJ.g00 hJ.gj0 hZ.A0 hZ.g00 hZ.gj0
    τ hτ F ε hε hs
  have hid := stepZero_identity_both hR₁ hR₂ hJ hZ hB ψ₁ ψ₂
  have e : (∫ x, jDot U (potDiff P₁ P₂) x * Φ₁ ψ₁ x * Φ₂ ψ₂ x ∂μB) = B ψ₁ ψ₂ := by
    rw [hid, ← integral_μB_stepZero hJ hZ hR]
    simp only [stepZeroIntegrand_jPot]
  rw [e]
  refine (B.le_opNorm₂ ψ₁ ψ₂).trans ?_
  gcongr

end MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D
