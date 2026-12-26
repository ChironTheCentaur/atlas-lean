/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticQSmall3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticRieszLp3D

/-!
# Slobodeckij interpolation for the `q` step (SLOB_INTERP, frozen 12-26)

`slobD_le_interp`: the Gagliardo split at scale `ρ`,
`D_t(f) ≤ C (ρ^{3(s−t)} D_s(f) + ρ^{−3t} ‖f‖₃³)` for `0 < t < s ≤ 1`, with `C = C(t)` independent
of `f` and `ρ`. It is the scale-`ρ` split `UnboundedMagneticQSmall3D.slobD_le_interp` (near part
`‖x−y‖ < ρ`, far part by the radial kernel integral `4π ρ^{−3t}/(3t)`) with the constants collected.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticSlobInterp3D

open MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D

/-- Gagliardo split at scale ρ: near part ≤ ρ^{3(s−t)} slobD s, far part ≤ C ρ^{−3t} ‖f‖₃³. -/
theorem slobD_le_interp {s t : ℝ} (ht0 : 0 < t) (hts : t < s) (hs1 : s ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : R3 → ℂ, AEStronglyMeasurable f volume → ∀ ρ : ℝ, 0 < ρ →
      slobD t f ≤ C * (ENNReal.ofReal (ρ ^ (3 * (s - t))) * slobD s f +
        ENNReal.ofReal (ρ ^ (-(3 * t))) * eLpNorm f 3 volume ^ (3 : ℝ)) := by
  have _ := hs1
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0∞, k = 8 * ENNReal.ofReal (4 * Real.pi / (3 * t)) := ⟨_, rfl⟩
  refine ⟨1 + k, ENNReal.add_ne_top.2 ⟨by simp,
    hk ▸ ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top⟩, fun f hf ρ hρ => ?_⟩
  have h := UnboundedMagneticQSmall3D.slobD_le_interp ht0 hts.le hρ hf
  have hI : ∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ) = eLpNorm f 3 volume ^ (3 : ℝ) := by
    rw [UnboundedMagneticStability3D.eLpNorm_three_eq hf, ← ENNReal.rpow_mul]; norm_num
  have hsplit : ENNReal.ofReal (4 * Real.pi * (ρ ^ (-(3 * t)) / (3 * t))) =
      ENNReal.ofReal (4 * Real.pi / (3 * t)) * ENNReal.ofReal (ρ ^ (-(3 * t))) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hI, hsplit] at h
  refine h.trans ?_
  obtain ⟨X, hX⟩ : ∃ X, X = ENNReal.ofReal (ρ ^ (3 * (s - t))) * slobD s f := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ENNReal.ofReal (ρ ^ (-(3 * t))) * eLpNorm f 3 volume ^ (3 : ℝ) :=
    ⟨_, rfl⟩
  calc ENNReal.ofReal (ρ ^ (3 * (s - t))) * slobD s f +
        8 * (ENNReal.ofReal (4 * Real.pi / (3 * t)) * ENNReal.ofReal (ρ ^ (-(3 * t)))) *
          eLpNorm f 3 volume ^ (3 : ℝ) = X + k * Z := by
        rw [hX, hZ, hk]; ring
    _ ≤ (1 + k) * (X + Z) := by
        rw [add_mul, one_mul, mul_add]
        calc X + k * Z ≤ X + (Z + (k * X + k * Z)) := by gcongr; exact le_add_self.trans le_add_self
          _ = X + Z + (k * X + k * Z) := by ring
    _ = _ := by rw [hX, hZ]

end MathlibExt.Analysis.Scattering.UnboundedMagneticSlobInterp3D
