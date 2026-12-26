/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcLoc3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open MeasureTheory Metric Filter LineDeriv
open scoped SchwartzMap ENNReal NNReal ComplexConjugate InnerProductSpace
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticConjForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothTests3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSolB3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrc3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcLoc3D

/-! Statement freeze and axiom audit for UnboundedMagneticSrcLoc3D. -/

variable {τ : ℝ} {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
variable {P : MagPot} {R₀ : ℝ}
/-- `magCGO_conj_eq_one`, as stated. -/
example (hR : HabRealise6 τ F Φ DΦ) (hP : MagCoeff P R₀)
    {B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
      ∫ x, magBilinIntegrand τ F P u (sGrad u) v (sGrad v) x)
    (a : 𝓢(R3, ℂ)) (ℓ : StrongDual ℂ (HabXDotSp τ F))
    (ψ : HabXDotSp τ F)
    (hψ : ψ = habCGOSrcDot τ F ℓ + habCGOOpDot τ F (habSesqOfBilinP τ F B) ψ)
    {χ : R3 → ℂ} (hχ : IsTest χ)
    (hℓ : conj (ℓ (habEmbedDot τ F (conjTest hχ.1 hχ.2))) =
      (∫ x, magConjIntegrand τ F P a (fun j => pd j a) χ (fun j => pd j χ) x) -
        ∫ x, habDeltaZeta τ F a x * χ x) :
    ∫ x, (magLeadIntegrand τ F (fun y => a y + Φ ψ y)
        (fun j y => pd j a y + DΦ (unitE j) ψ y) χ (fun j => pd j χ) x +
      magConjIntegrand τ F P (fun y => a y + Φ ψ y)
        (fun j y => pd j a y + DΦ (unitE j) ψ y) χ (fun j => pd j χ) x) = 0 := by
  apply magCGO_conj_eq_one <;> assumption

/-- `isMagSolB_cgo_loc`, as stated. -/
example (hR6 : HabRealise6 τ F Φ DΦ) (hP : MagCoeff P R₀)
    {B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
      ∫ x, magBilinIntegrand τ F P u (sGrad u) v (sGrad v) x)
    (a : 𝓢(R3, ℂ)) (ℓ : StrongDual ℂ (HabXDotSp τ F))
    (hℓ : ∀ (χ : R3 → ℂ) (hχ : IsTest χ), tsupport χ ⊆ ball (0 : R3) 2 →
      conj (ℓ (habEmbedDot τ F (conjTest hχ.1 hχ.2))) =
      (∫ x, magConjIntegrand τ F P a (fun j => pd j a) χ (fun j => pd j χ) x) -
        ∫ x, habDeltaZeta τ F a x * χ x)
    (ψ : HabXDotSp τ F)
    (hψ : ψ = habCGOSrcDot τ F ℓ + habCGOOpDot τ F (habSesqOfBilinP τ F B) ψ) :
    IsMagSolB P (cgoU τ F (cgoF Φ a ψ)) (cgoG τ F (cgoF Φ a ψ) (cgoDF DΦ a ψ)) := by
  apply isMagSolB_cgo_loc <;> assumption

/-- `exists_magCGO_sol_loc`, as stated. -/
example (hP : MagCoeff P R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (ε : ℝ), 0 ≤ ε → C * ε ≤ 1 / 2 →
      HabMagBilinSmall τ F P (ENNReal.ofReal (ε ^ 2)) →
      ∃ (Φ : HabXDotSp τ F → R3 → ℂ) (DΦ : R3 → HabXDotSp τ F → R3 → ℂ),
        HabRealise6 τ F Φ DΦ ∧
        ∀ (a : 𝓢(R3, ℂ)) (ℓ : StrongDual ℂ (HabXDotSp τ F)),
          (∀ (χ : R3 → ℂ) (hχ : IsTest χ), tsupport χ ⊆ ball (0 : R3) 2 →
            conj (ℓ (habEmbedDot τ F (conjTest hχ.1 hχ.2))) =
              (∫ x, magConjIntegrand τ F P a (fun j => pd j a) χ (fun j => pd j χ) x) -
                ∫ x, habDeltaZeta τ F a x * χ x) →
          ∃ ψ : HabXDotSp τ F, ‖ψ‖ ≤ 2 * ‖ℓ‖ ∧
            IsMagSolB P (cgoU τ F (cgoF Φ a ψ)) (cgoG τ F (cgoF Φ a ψ) (cgoDF DΦ a ψ)) := by
  apply exists_magCGO_sol_loc <;> assumption

/-- `schwartzMul_conjTest_eq`, as stated. -/
example {θ : 𝓢(R3, ℂ)} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    {χ : R3 → ℂ} (hχ : IsTest χ) (hts : tsupport χ ⊆ ball (0 : R3) 2) :
    schwartzMul θ (conjTest hχ.1 hχ.2) = conjTest hχ.1 hχ.2 := by
  apply schwartzMul_conjTest_eq <;> assumption

/-- `magSrcLoc_local`, as stated. -/
example (τ : ℝ) (F : HabFrame) (hP : MagIntCoeff P) (a : 𝓢(R3, ℂ))
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0) {φ : 𝓢(R3, ℂ)}
    (hφ : ∀ x ∈ ball (0 : R3) (max Rθ 0 + 1), φ x = 1) (w : 𝓢(R3, ℂ)) :
    magSrcLoc τ F hP a θ w = magSrcLoc τ F hP a θ (schwartzMul φ w) := by
  apply magSrcLoc_local <;> assumption

/-- `exists_magCGO_sol_src_loc_unif`, as stated. -/
example (hP : MagCoeff P R₀) {θ : 𝓢(R3, ℂ)} {Rθ : ℝ}
    (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1) (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (ε : ℝ), 0 ≤ ε → C * ε ≤ 1 / 2 →
      HabMagBilinSmall τ F P (ENNReal.ofReal (ε ^ 2)) →
      ∃ (Φ : HabXDotSp τ F → R3 → ℂ) (DΦ : R3 → HabXDotSp τ F → R3 → ℂ),
        HabRealise6 τ F Φ DΦ ∧
        ∀ a : 𝓢(R3, ℂ), ∀ S : ℝ, 0 ≤ S →
          HabMagSrcSmallLoc τ F hP.magIntCoeff a θ (ENNReal.ofReal (S ^ 2)) →
          ∃ ψ : HabXDotSp τ F, ‖ψ‖ ≤ 2 * (C * S) ∧
            IsMagSolB P (cgoU τ F (cgoF Φ a ψ)) (cgoG τ F (cgoF Φ a ψ) (cgoDF DΦ a ψ)) := by
  apply exists_magCGO_sol_src_loc_unif <;> assumption

/-- `exists_magCGO_sol_src_loc`, as stated. -/
example (hP : MagCoeff P R₀) {θ : 𝓢(R3, ℂ)} {Rθ : ℝ}
    (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1) (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (ε S : ℝ), 0 ≤ ε → 0 ≤ S →
      C * ε ≤ 1 / 2 → HabMagBilinSmall τ F P (ENNReal.ofReal (ε ^ 2)) →
      ∀ a : 𝓢(R3, ℂ), HabMagSrcSmallLoc τ F hP.magIntCoeff a θ (ENNReal.ofReal (S ^ 2)) →
      ∃ (Φ : HabXDotSp τ F → R3 → ℂ) (DΦ : R3 → HabXDotSp τ F → R3 → ℂ)
        (ψ : HabXDotSp τ F), HabRealise6 τ F Φ DΦ ∧ ‖ψ‖ ≤ 2 * (C * S) ∧
        IsMagSolB P (cgoU τ F (cgoF Φ a ψ)) (cgoG τ F (cgoF Φ a ψ) (cgoDF DΦ a ψ)) := by
  apply exists_magCGO_sol_src_loc <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSrcLoc3D.magCGO_conj_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magCGO_conj_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSrcLoc3D.isMagSolB_cgo_loc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isMagSolB_cgo_loc

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSrcLoc3D.exists_magCGO_sol_loc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_magCGO_sol_loc

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSrcLoc3D.schwartzMul_conjTest_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms schwartzMul_conjTest_eq

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSrcLoc3D.magSrcLoc_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magSrcLoc_local

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSrcLoc3D.exists_magCGO_sol_src_loc_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_magCGO_sol_src_loc_unif

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSrcLoc3D.exists_magCGO_sol_src_loc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_magCGO_sol_src_loc

