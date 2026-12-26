/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticQRate3D

/-!
# MS9 Q3g: Chebyshev over frames (row q3 of `HANDOFF_ASSEMBLY.md`)

The q identity gives, for almost every frame `U` and every `0 < r ≤ ρ`,
`|q̂(r U e₃)| ≤ η₀ + E(U)` with a frame-dependent error `E` whose frame average is `≤ A`.
Markov's inequality then gives `HabStep6Bound q̂ ρ (η₀ + λ) (A/λ)` for every `λ > 0`
(`habStep6Bound_of_avg`): the bad set is `{E > λ}` together with the null set where the
pointwise bound fails.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQCheb3D

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQRate3D

/-- **Q3g.** From an averaged frame error to the q step's output. -/
theorem habStep6Bound_of_avg {qh : R3 → ℂ} {ρ η₀ lam A : ℝ} {E : Rot → ℝ≥0∞}
    (hE : AEMeasurable E rotRho) (hη₀ : 0 ≤ η₀) (hlam : 0 < lam)
    (havg : ∫⁻ U, E U ∂rotRho ≤ ENNReal.ofReal A)
    (hpt : ∀ᵐ U ∂rotRho, ∀ r ∈ Ioc 0 ρ,
      ‖qh (r • rotU U (bv 2))‖ₑ ≤ ENNReal.ofReal η₀ + E U) :
    HabStep6Bound qh ρ (η₀ + lam) (A / lam) := by
  set G := {U : Rot | ∀ r ∈ Ioc 0 ρ, ‖qh (r • rotU U (bv 2))‖ₑ ≤ ENNReal.ofReal η₀ + E U}
  set N := toMeasurable rotRho Gᶜ
  have hN0 : rotRho N = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.1 hpt
  set Bad := toMeasurable rotRho {U | ENNReal.ofReal lam ≤ E U} ∪ N
  have hl0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.2 hlam).ne'
  refine ⟨Bad, (measurableSet_toMeasurable _ _).union (measurableSet_toMeasurable _ _), ?_, ?_⟩
  · have hM := mul_meas_ge_le_lintegral₀ hE (ENNReal.ofReal lam)
    calc rotRho Bad ≤ rotRho (toMeasurable rotRho {U | ENNReal.ofReal lam ≤ E U}) + rotRho N :=
          measure_union_le _ _
      _ = rotRho {U | ENNReal.ofReal lam ≤ E U} := by rw [hN0, add_zero, measure_toMeasurable]
      _ ≤ ENNReal.ofReal A / ENNReal.ofReal lam := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl hl0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
          exact hM.trans havg
      _ = ENNReal.ofReal (A / lam) := (ENNReal.ofReal_div_of_pos hlam).symm
  · intro r hr U hU
    have hUG : U ∈ G := by
      by_contra h
      exact hU (Or.inr (subset_toMeasurable _ _ h))
    have hUE : E U < ENNReal.ofReal lam := by
      by_contra h
      exact hU (Or.inl (subset_toMeasurable _ _ (not_lt.1 h)))
    have h1 : ‖qh (r • rotU U (bv 2))‖ₑ ≤ ENNReal.ofReal (η₀ + lam) := by
      rw [ENNReal.ofReal_add hη₀ hlam.le]
      exact (hUG r hr).trans (add_le_add le_rfl hUE.le)
    rw [← ofReal_norm] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h1

end MathlibExt.Analysis.Scattering.UnboundedMagneticQCheb3D
