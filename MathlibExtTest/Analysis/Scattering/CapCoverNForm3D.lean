/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.CapCoverNForm3D

/-!
# Tests for `CapCoverNForm3D`: axiom guards and non-vacuity checks

Confirms `CapCoverNForm3D` depends only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]` and directly discharges `CapSplit.nForm` (jointly with
`CapSplit.ηfam`, `CapSplit.fam`, and `CapSplit.fam_true`) on both concrete witness charts and
every curved smooth `C⁴` convex shell metric `G`.
-/

namespace MathlibExtTest.Analysis.Scattering.CapCoverNForm3D

open MeasureTheory Set
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 Sym6)
open MathlibExt.Analysis.Scattering.TensorChartClassWitness3D (K₁' chart₁)
open MathlibExt.Analysis.Scattering.LocalInjectivity3D (conjDown)
open MathlibExt.Analysis.Scattering.CapFieldBdry3D (capRead)
open MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D (ShellReg)
open MathlibExt.Analysis.Scattering.CapCoverNForm3D

/-- **Non-vacuity check on `K₁'`**: for small `η` and any `F > 0`, `capRead` of the zero tensor
is a.e. strongly measurable and `conjDown` lies in `L²(c.ch.measureF K₁'.r)`. -/
theorem memLp_capRead_K₁'_nonvacuous :
    ∃ η₀ > 0, ∀ (η : ℝ) (hη : 0 < η) (hle : η ≤ min η₀ (1 / 10)),
      let c := chart₁ η ⟨hη, hle.trans (min_le_right _ _)⟩
      AEStronglyMeasurable (capRead c (0 : E3 → Sym6)) volume ∧
      MemLp (conjDown c.ch 1 (capRead c (0 : E3 → Sym6))) 2 (c.ch.measureF K₁'.r) := by
  set η₀ := min (K₁'.rlo / 2) (K₁'.dlo * K₁'.rlo / (4 + 2 * K₁'.l₂ + K₁'.l₂ ^ 2))
  have hη₀ : 0 < η₀ := lt_min (half_pos K₁'.rlo_pos)
    (div_pos (mul_pos K₁'.dlo_pos K₁'.rlo_pos) (by have := K₁'.l₂_pos; positivity))
  refine ⟨η₀, hη₀, fun η hη hle => ?_⟩
  let c := chart₁ η ⟨hη, hle.trans (min_le_right _ _)⟩
  have hreg : ShellReg (Metric.closedBall (0 : E3) 1) (0 : E3 → Sym6) :=
    ⟨aestronglyMeasurable_const, MemLp.zero⟩
  have h0 : ∀ᵐ z ∂volume, z ∉ Metric.closedBall (0 : E3) 1 → (0 : E3 → Sym6) z = 0 :=
    Filter.Eventually.of_forall fun _ _ => rfl
  have hρ := rho_sq_lt_cap_of_le c
    ((hle.trans (min_le_left _ _)).trans (min_le_left _ _))
    ((hle.trans (min_le_left _ _)).trans (min_le_right _ _))
  exact ⟨aestronglyMeasurable_capRead c hreg h0,
    memLp_conjDown_capRead c hρ hreg h0 one_pos⟩

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverNForm3D.ambientGeo_eq_unitMetric' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ambientGeo_eq_unitMetric

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverNForm3D.capFamAndNForm_of_curved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capFamAndNForm_of_curved

/--
info: 'MathlibExtTest.Analysis.Scattering.CapCoverNForm3D.memLp_capRead_K₁'_nonvacuous' depends on
axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms memLp_capRead_K₁'_nonvacuous

end MathlibExtTest.Analysis.Scattering.CapCoverNForm3D
