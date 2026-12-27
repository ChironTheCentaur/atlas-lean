/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticTwist3D

open MeasureTheory Metric
open scoped SchwartzMap ComplexConjugate Laplacian
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticConjForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrc3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticTwist3D

/-! Statement freeze and axiom audit for MS6a (twisted CGO pairs). -/

/-- The pair theorem, restated: `P₁` at `F`, `P₂.negA` at `F.neg`, twisted amplitudes. -/
example {P₁ P₂ : MagPot} {R₀ : ℝ} (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (ε : ℝ), 0 ≤ ε → C * ε ≤ 1 / 2 →
      HabMagBilinSmall τ F P₁ (ENNReal.ofReal (ε ^ 2)) →
      HabMagBilinSmall τ F.neg P₂.negA (ENNReal.ofReal (ε ^ 2)) →
      ∃ (Φ₁ : HabXDotSp τ F → R3 → ℂ) (DΦ₁ : R3 → HabXDotSp τ F → R3 → ℂ)
        (Φ₂ : HabXDotSp τ F.neg → R3 → ℂ) (DΦ₂ : R3 → HabXDotSp τ F.neg → R3 → ℂ),
        HabRealise6 τ F Φ₁ DΦ₁ ∧ HabRealise6 τ F.neg Φ₂ DΦ₂ ∧
        ∀ (a₁ a₂ : 𝓢(R3, ℂ)), (∀ x, R₀ < ‖x‖ → a₁ x = 0) → (∀ x, R₀ < ‖x‖ → a₂ x = 0) →
        ∀ (v₁ v₂ : R3) (S₁ S₂ : ℝ), 0 ≤ S₁ → 0 ≤ S₂ →
          HabMagSrcSmall τ F hP₁.magIntCoeff (twist v₁ a₁) (ENNReal.ofReal (S₁ ^ 2)) →
          HabMagSrcSmall τ F.neg (magCoeff_negA hP₂).magIntCoeff (twist v₂ a₂)
            (ENNReal.ofReal (S₂ ^ 2)) →
          ∃ (ψ₁ : HabXDotSp τ F) (ψ₂ : HabXDotSp τ F.neg),
            ‖ψ₁‖ ≤ 2 * (C * S₁) ∧ ‖ψ₂‖ ≤ 2 * (C * S₂) ∧
            IsMagSolB P₁ (cgoU τ F (cgoF Φ₁ (twist v₁ a₁) ψ₁))
              (cgoG τ F (cgoF Φ₁ (twist v₁ a₁) ψ₁) (cgoDF DΦ₁ (twist v₁ a₁) ψ₁)) ∧
            IsMagSolB P₂.negA (cgoU τ F.neg (cgoF Φ₂ (twist v₂ a₂) ψ₂))
              (cgoG τ F.neg (cgoF Φ₂ (twist v₂ a₂) ψ₂) (cgoDF DΦ₂ (twist v₂ a₂) ψ₂)) ∧
            ∀ x, cgoU τ F (cgoF Φ₁ (twist v₁ a₁) ψ₁) x * cgoU τ F.neg (cgoF Φ₂ (twist v₂ a₂) ψ₂) x =
              (twist v₁ a₁ x + Φ₁ ψ₁ x) * (twist v₂ a₂ x + Φ₂ ψ₂ x) :=
  exists_magCGO_pair hP₁ hP₂

/-- The twist is multiplication by `e^{i⟨x,v⟩}`, and two twists combine to the Fourier kernel. -/
example (v : R3) (a : 𝓢(R3, ℂ)) (x : R3) :
    twist v a x = Complex.exp ((inner ℝ x v : ℝ) * Complex.I) * a x := twist_apply v a x

example (ξ : R3) (a b : 𝓢(R3, ℂ)) (x : R3) (v : R3) :
    twist v a x * twist (-(2 * Real.pi) • ξ - v) b x =
      Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) * Complex.I) * (a x * b x) := by
  rw [twist_mul_twist, add_sub_cancel, twistChar_fourier]

/-- The twist is unimodular, so it changes no `L²` norm and no support. -/
example (v x : R3) : ‖twistChar v x‖ = 1 := norm_twistChar v x

/-- Non-vacuity of the twisted source input: zero amplitude, `S = 0`, any twist. -/
example {P : MagPot} (τ : ℝ) (F : HabFrame) (hP : MagIntCoeff P) (v : R3) :
    HabMagSrcSmall τ F hP (twist v 0) 0 := by
  have ht : twist v 0 = 0 := by ext x; simp [twist_apply]
  have h0 : (Δ (0 : 𝓢(R3, ℂ)) : 𝓢(R3, ℂ)) = 0 := by
    rw [← SchwartzMap.laplacianCLM_eq']; exact map_zero _
  intro w
  rw [ht]
  simp [magSrc, magDeltaLin, habDeltaZeta, h0]

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticTwist3D.exists_magCGO_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_magCGO_pair

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticTwist3D.twist_mul_twist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twist_mul_twist
