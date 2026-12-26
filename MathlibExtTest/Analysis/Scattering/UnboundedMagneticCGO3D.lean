/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D

open MeasureTheory Metric
open scoped SchwartzMap ComplexConjugate
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticConjForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D

/-! Statement freeze and axiom audit for MS5b-2 (magnetic CGO solutions at one frame). -/

/-- **MS5b headline**, restated. -/
example {P : MagPot} {R₀ : ℝ} (hP : MagCoeff P R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (ε : ℝ), 0 ≤ ε → C * ε ≤ 1 / 2 →
      HabMagBilinSmall τ F P (ENNReal.ofReal (ε ^ 2)) →
      ∃ (Φ : HabXDotSp τ F → R3 → ℂ) (DΦ : R3 → HabXDotSp τ F → R3 → ℂ),
        HabRealise6 τ F Φ DΦ ∧
        ∀ (a : 𝓢(R3, ℂ)) (ℓ : StrongDual ℂ (HabXDotSp τ F)),
          (∀ (χ : R3 → ℂ) (hχ : IsTest χ),
            conj (ℓ (habEmbedDot τ F (conjTest hχ.1 hχ.2))) =
              (∫ x, magConjIntegrand τ F P a (fun j => pd j a) χ (fun j => pd j χ) x) -
                ∫ x, habDeltaZeta τ F a x * χ x) →
          ∃ ψ : HabXDotSp τ F, ‖ψ‖ ≤ 2 * ‖ℓ‖ ∧
            IsMagSolB P (cgoU τ F (cgoF Φ a ψ)) (cgoG τ F (cgoF Φ a ψ) (cgoDF DΦ a ψ)) :=
  exists_magCGO_sol hP

/-- The solution has the CGO form `u = e^{x·ζ}(a + Φψ)`, gradient `e^{x·ζ}(∇a + DΦψ + ζ(a + Φψ))`. -/
example (τ : ℝ) (F : HabFrame) (Φ : HabXDotSp τ F → R3 → ℂ) (a : 𝓢(R3, ℂ)) (ψ : HabXDotSp τ F)
    (x : R3) : cgoU τ F (cgoF Φ a ψ) x = habCGOExp τ F x * (a x + Φ ψ x) := rfl

example (τ : ℝ) (F : HabFrame) (Φ : HabXDotSp τ F → R3 → ℂ) (DΦ : R3 → HabXDotSp τ F → R3 → ℂ)
    (a : 𝓢(R3, ℂ)) (ψ : HabXDotSp τ F) (j : Fin 3) (x : R3) :
    cgoG τ F (cgoF Φ a ψ) (cgoDF DΦ a ψ) j x = habCGOExp τ F x *
      ((pd j a x + DΦ (unitE j) ψ x) + habZeta τ F j * (a x + Φ ψ x)) := rfl

example (τ : ℝ) (F : HabFrame) (x : R3) :
    habCGOExp τ F x = Complex.exp (∑ j, habZeta τ F j * (x j : ℂ)) := rfl

/-- The coefficient class is Theorem A's: `A, g ∈ L³`, `g₀ ∈ L^{3/2}`, vanishing for `‖x‖ > R₀`. -/
example {P : MagPot} {R₀ : ℝ} (hA : ∀ j, MemLp (fun x => (P.A j x : ℂ)) 3 volume)
    (hg : ∀ j, MemLp (P.g j) 3 volume) (hg0 : MemLp P.g0 (3 / 2) volume)
    (hA0 : ∀ j x, R₀ < ‖x‖ → P.A j x = 0) (hg00 : ∀ x, R₀ < ‖x‖ → P.g0 x = 0)
    (hgj0 : ∀ j x, R₀ < ‖x‖ → P.g j x = 0) : MagCoeff P R₀ :=
  ⟨hA, hg, hg0, hA0, hg00, hgj0⟩

/-- Non-vacuity of the bilinear named input: it holds for the zero potential with `ε = 0`. -/
example (τ : ℝ) (F : HabFrame) :
    HabMagBilinSmall τ F ⟨fun _ _ => 0, fun _ => 0, fun _ _ => 0⟩ (ENNReal.ofReal (0 ^ 2)) := by
  intro u v
  simp [magBilinIntegrand]

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D.exists_magCGO_sol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_magCGO_sol

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D.isMagSolB_cgo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isMagSolB_cgo

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D.magCGO_conj_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magCGO_conj_eq

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D.magP_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magP_identity

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D.integral_magIntegrand_cgo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_magIntegrand_cgo

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D.weak_cgo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_cgo

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D.pair_magConj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pair_magConj
