/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticFHQ3D

/-! Twin of `UnboundedMagneticFHQ3D`: axiom guard, and the frozen `HQStmt`, `HQTheorem` of
`a2/d5c/f/F_HQ_FREEZE.lean` (sha 5f5dcee6) restated verbatim and checked against the module's by
`rfl`. -/

open MeasureTheory Metric Set
open scoped ENNReal ComplexConjugate SchwartzMap
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D (ampNorm)

noncomputable section

namespace MathlibExtTest.UnboundedMagneticFHQ3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)


/-- **(f)** On the block `[T, 2T]`, off one measurable bad set of product mass `≤ T · C T^{-c}`
(chosen before the amplitudes), for every amplitude `a` and every Lemma aq amplitude `b = a` on
`ball 0 (9/10)`: `‖srcQ (0, −iA) a (θw)‖ + ‖∫ τ(A − A^low) b θw‖ ≤ C ampNorm τ b X(w)^{1/2}` on the
frame `rotHabFrame U`. Uniform in the potential (`Σ‖Aⱼ‖_{s,3} ≤ ε₀`, `A = 0` off radius `4/5`). -/
def HQStmt (s ε₀ : ℝ) (θ ψ : 𝓢(E3, ℂ)) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
    ∀ P : MagPot, UnboundedMagneticBilin3D.MagIntCoeff P → (∀ j, Measurable (P.A j)) →
      (∀ j (x : E3), 4 / 5 < ‖x‖ → P.A j x = 0) →
      ∑ j, slobNorm s (fun x => (P.A j x : ℂ)) ≤ ENNReal.ofReal ε₀ →
      ∀ T : ℝ, T₀ ≤ T →
      ∃ Bad : Set (ℝ × Rot), MeasurableSet Bad ∧
        ((volume.restrict (Icc T (2 * T))).prod rotRho) Bad ≤
          ENNReal.ofReal T * (C * ENNReal.ofReal (T ^ (-c))) ∧
        ∀ τ ∈ Icc T (2 * T), ∀ U : Rot, (τ, U) ∉ Bad → ∀ a b : 𝓢(E3, ℂ),
          HabermanAvgAqGood3D.HabAqAmp 1 (⇑b) → (∀ x ∈ ball (0 : E3) (9 / 10), a x = b x) →
          ∀ w : 𝓢(E3, ℂ),
            ‖srcQ (UnboundedMagneticSrcSplit3D.gradDatum P) a
                (HabermanLocalizedSmall3D.schwartzMul θ w)‖ₑ +
              ‖∫ x, srcHighI τ (rotHabFrame U) P (habAlow ψ T P) b
                (HabermanLocalizedSmall3D.schwartzMul θ w) x‖ₑ ≤
              C * ampNorm τ b * habX τ (rotHabFrame U) (1 / 2) w ^ (1 / 2 : ℝ)

/-- **The frozen theorem (f).** -/
def HQTheorem : Prop :=
  ∀ {s ε₀ : ℝ}, 1 / 3 < s → s < 1 → 0 ≤ ε₀ → ∀ {θ ψ : 𝓢(E3, ℂ)},
    (∀ x ∈ ball (0 : E3) (9 / 10), θ x = 1) → HasCompactSupport (ψ : E3 → ℂ) →
    tsupport (ψ : E3 → ℂ) ⊆ closedBall 0 1 → (∀ x, ‖ψ x‖ ≤ 1) → (∀ x, conj (ψ x) = ψ x) →
    (∀ x ∈ closedBall (0 : E3) (4 / 5), ψ x = 1) → HQStmt s ε₀ θ ψ

theorem hqStmt_eq : HQStmt = MathlibExt.Analysis.Scattering.UnboundedMagneticFHQ3D.HQStmt := rfl

theorem hqTheorem_eq :
    HQTheorem = MathlibExt.Analysis.Scattering.UnboundedMagneticFHQ3D.HQTheorem := rfl

/-- The frozen statement, proved. -/
example : HQTheorem := MathlibExt.Analysis.Scattering.UnboundedMagneticFHQ3D.hq_holds

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticFHQ3D.hq_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticFHQ3D.hq_holds

end MathlibExtTest.UnboundedMagneticFHQ3D

end
