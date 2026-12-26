/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanRotationAverage3D

/-!
# Unbounded magnetic stability, Theorem A, rung MS7a: the fibre average over frames

PAPER_STEP (haberman-mag-stab-3d) Step 4a. For `H : ℝ³ → ℝ³` with transform `Ĥ`, Haberman's
quantity `J(r, U) = U(e₁ + i e₂)·Ĥ(r U e₃)` (arXiv 1512.01580, l.1211) controls the part of `Ĥ`
orthogonal to the ray: averaged over `O(3)`, `|J(r, ·)|` bounds the sphere mean of `|Ĥ_⊥(r ω)|`.
The two frames `U` and `U R`, `R` the reflection in the plane `e₂^⊥`, have the same `e₃` axis and
give `J = α + iβ` and `α - iβ`; `|α + iβ| + |α - iβ| ≥ √2 (|α|² + |β|²)^{1/2}`.

This section first gives the two invariances of the Haar probability `rotRho` on `O(3)` that the
average needs and that Mathlib provides only for left translations: right translations
(`rotRho_map_mul_right`) and inversion (`rotRho_inv`), both from uniqueness of Haar measure on
the compact group.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D

open MeasureTheory Set Real
open scoped ENNReal
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

section Haar

/-- A left-invariant probability measure on `O(3)` is `rotRho`. -/
theorem eq_rotRho_of_isMulLeftInvariant (μ : Measure Rot) [IsFiniteMeasure μ]
    [μ.IsMulLeftInvariant] (h1 : μ univ = 1) : μ = rotRho := by
  have h := Measure.haarMeasure_unique μ ⊤
  rw [TopologicalSpace.PositiveCompacts.coe_top, h1, one_smul] at h
  exact h

/-- **Right invariance** of the Haar probability on the compact group `O(3)`. -/
theorem rotRho_map_mul_right (g : Rot) : rotRho.map (· * g) = rotRho := by
  have hm : Measurable fun U : Rot => U * g := (continuous_id.mul continuous_const).measurable
  have : IsFiniteMeasure (rotRho.map (· * g)) := by
    constructor; rw [Measure.map_apply hm MeasurableSet.univ]; simp
  refine eq_rotRho_of_isMulLeftInvariant _ ?_
  rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, rotRho_univ]

instance : rotRho.IsMulRightInvariant := ⟨rotRho_map_mul_right⟩

/-- **Inversion invariance** of the Haar probability on `O(3)`. -/
theorem rotRho_inv : rotRho.inv = rotRho := by
  have : IsFiniteMeasure rotRho.inv := by
    constructor; rw [Measure.inv_apply, inv_univ]; simp
  refine eq_rotRho_of_isMulLeftInvariant _ ?_
  rw [Measure.inv_apply, inv_univ, rotRho_univ]

instance : rotRho.IsInvInvariant := ⟨rotRho_inv⟩

/-- The sphere mean as a Haar mean with `U` itself (not `U⁻¹`): `∫ G(U ξ) dρ = ⨍_{S²} G(‖ξ‖ ω)`. -/
theorem lintegral_rot_apply' (G : R3 → ℝ≥0∞) (hG : Measurable G) (ξ : R3) :
    ∫⁻ U, G (rotU U ξ) ∂rotRho = sphAvg G ‖ξ‖ := by
  rw [← lintegral_rot_apply G hG ξ, ← lintegral_inv_eq_self]
  congr 1

end Haar

end MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
