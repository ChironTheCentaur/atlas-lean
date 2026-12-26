/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticSrc3D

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

/-! Statement freeze and axiom audit for MS5c (the source functional; MS5 per frame). -/

/-- **MS5 per frame**, restated. -/
example {P : MagPot} {R₀ : ℝ} (hP : MagCoeff P R₀) {a : 𝓢(R3, ℂ)}
    (ha : ∀ x, R₀ < ‖x‖ → a x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (ε S : ℝ), 0 ≤ ε → 0 ≤ S →
      C * ε ≤ 1 / 2 → HabMagBilinSmall τ F P (ENNReal.ofReal (ε ^ 2)) →
      HabMagSrcSmall τ F hP.magIntCoeff a (ENNReal.ofReal (S ^ 2)) →
      ∃ (Φ : HabXDotSp τ F → R3 → ℂ) (DΦ : R3 → HabXDotSp τ F → R3 → ℂ)
        (ψ : HabXDotSp τ F), HabRealise6 τ F Φ DΦ ∧ ‖ψ‖ ≤ 2 * (C * S) ∧
        IsMagSolB P (cgoU τ F (cgoF Φ a ψ)) (cgoG τ F (cgoF Φ a ψ) (cgoDF DΦ a ψ)) :=
  exists_magCGO_sol_src hP ha

/-- The named source input, unfolded. -/
example {P : MagPot} (τ : ℝ) (F : HabFrame) (hP : MagIntCoeff P) (a : 𝓢(R3, ℂ)) (S : ENNReal) :
    HabMagSrcSmall τ F hP a S ↔
      ∀ w : 𝓢(R3, ℂ), ‖(∫ x, magBilinIntegrand τ F P w (sGrad w) (schwartzConj a)
        (sGrad (schwartzConj a)) x) - ∫ x, conj (habDeltaZeta τ F a x) * w x‖ₑ ^ 2 ≤
          S * habX τ F (1 / 2) w := by
  simp only [HabMagSrcSmall, magSrc_apply]

/-- The source functional is `-L_{A,q,ζ} a` tested against `χ`. -/
example {P : MagPot} (τ : ℝ) (F : HabFrame) (hP : MagIntCoeff P) (a : 𝓢(R3, ℂ))
    {χ : R3 → ℂ} (hχ : IsTest χ) :
    conj (magSrc τ F hP a (conjTest hχ.1 hχ.2)) =
      (∫ x, magConjIntegrand τ F P a (fun j => pd j a) χ (fun j => pd j χ) x) -
        ∫ x, habDeltaZeta τ F a x * χ x :=
  conj_magSrc_conjTest τ F hP a hχ

/-- Non-vacuity of the source input: zero amplitude, `S = 0`. -/
example {P : MagPot} (τ : ℝ) (F : HabFrame) (hP : MagIntCoeff P) :
    HabMagSrcSmall τ F hP 0 (ENNReal.ofReal (0 ^ 2)) := by
  intro w
  have h0 : (Δ (0 : 𝓢(R3, ℂ)) : 𝓢(R3, ℂ)) = 0 := by
    rw [← SchwartzMap.laplacianCLM_eq']; exact map_zero _
  simp [magSrc, magDeltaLin, habDeltaZeta, h0]

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSrc3D.exists_magCGO_sol_src' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_magCGO_sol_src

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSrc3D.exists_magSrc_dot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_magSrc_dot

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSrc3D.exists_habDual_dot_of_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_habDual_dot_of_local

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSrc3D.magSrc_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magSrc_local

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSrc3D.conj_magSrc_conjTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conj_magSrc_conjTest
