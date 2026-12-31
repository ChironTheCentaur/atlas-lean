/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/

module

import MathlibExt.Analysis.Scattering.LimitLevelInjectivity3D
import Mathlib

open Set
open MathlibExt.Analysis.Scattering.LimitLevelInjectivity3D
open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D (PointwiseCoercive)
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D (euclid3D)

/-! Axiom audits are run by the gate script (`herglotz-d1/br-nl/lb3/gate/gate_lb3.sh`),
which greps the printed axiom lists. -/

namespace MathlibExtTest.LimitLevelInjectivity3D

/-- Euclidean three-space. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## Non-vacuity: the identity of the Euclidean shell `1 < ‖z‖ < 2` -/

theorem euclid_contDiff : ContDiff ℝ 2 euclid3D := contDiff_const

theorem euclid_coercive : PointwiseCoercive euclid3D := fun _ =>
  ⟨1, one_pos, fun w => by
    change 1 * ‖w‖ ^ 2 ≤ inner ℝ w w
    rw [real_inner_self_eq_norm_sq, one_mul]⟩

theorem euclid_deriv : IsDerivField euclid3D (fun _ _ _ => 0) := fun _ _ _ =>
  hasFDerivAt_const _ _

theorem euclid_convex (R : ℝ) : BoundaryStrictlyConvex euclid3D (fun _ _ _ => 0) R := by
  intro z v a _ _ hv ha
  have ha0 : a = 0 := by
    have h := ha a
    simp only [euclid3D, koszulForm, zero_apply, mul_zero, sub_zero,
      add_zero] at h
    exact inner_self_eq_zero.mp h
  have hv' : inner ℝ v v = (1 : ℝ) := hv
  rw [ha0, inner_zero_right, add_zero, ← real_inner_self_eq_norm_sq, hv']
  exact one_pos

theorem id_jets : ShellJets (id : 𝔼 → 𝔼) (fun _ => ContinuousLinearMap.id ℝ 𝔼) (fun _ => 0)
    1 2 1 0 where
  hτ := one_pos
  hτρ := one_lt_two
  d1 _ _ := hasFDerivAt_id _
  d2 _ _ := hasFDerivAt_const _ _
  b1 _ _ := ContinuousLinearMap.norm_id_le
  b2 _ _ := le_of_eq ContinuousLinearMap.opNorm_zero

theorem id_isometry : ShellIsometry euclid3D euclid3D (fun _ _ _ => 0) (fun _ _ _ => 0)
    (id : 𝔼 → 𝔼) (fun _ => ContinuousLinearMap.id ℝ 𝔼) (fun _ => 0) 1 2 where
  iso _ _ _ _ := rfl
  geod _ _ _ _ h w := by simpa using h w

/-- **Control (non-vacuity).** Every hypothesis of `injOn_shellExt` holds for the identity. -/
theorem euclid_injOn : InjOn (shellExt 1 2 (id : 𝔼 → 𝔼)) (band 1 2) :=
  injOn_shellExt id_jets id_isometry euclid_contDiff euclid_contDiff euclid_coercive
    euclid_coercive euclid_deriv euclid_deriv (euclid_convex 1) (injOn_id _)

/-- **Control.** The extension is the identity on the band (limits from inside). -/
theorem euclid_shellExt {z : 𝔼} (hz : z ∈ band 1 2) : shellExt 1 2 (id : 𝔼 → 𝔼) z = z := by
  have h := tendsto_shellExt (F' := fun _ => ContinuousLinearMap.id ℝ 𝔼) (A := 1) one_pos
    one_lt_two (fun _ _ => hasFDerivAt_id _) (fun _ _ => ContinuousLinearMap.norm_id_le) hz
  have := mem_closure_iff_nhdsWithin_neBot.1 (band_subset_closure (V := 𝔼) one_pos one_lt_two hz)
  exact tendsto_nhds_unique h (Filter.tendsto_id.mono_left nhdsWithin_le_nhds)

/-- **Control.** The extension is differentiable at a point of the inner sphere. -/
theorem euclid_C1 :
    HasFDerivWithinAt (shellExt 1 2 (id : 𝔼 → 𝔼))
      (shellExt 1 2 (fun _ : 𝔼 => ContinuousLinearMap.id ℝ 𝔼) (EuclideanSpace.single 0 1))
      (band 1 2) (EuclideanSpace.single 0 1) :=
  hasFDerivWithinAt_ext id_jets ⟨by simp, by simp⟩

/-- **Control (non-vacuity), ball version.** The metrics need be positive only on `‖z‖ ≤ 2`. -/
theorem euclid_injOn_ball : InjOn (shellExt 1 2 (id : 𝔼 → 𝔼)) (band 1 2) :=
  injOn_shellExt_ball (R := 2) two_pos le_rfl id_jets id_isometry euclid_contDiff euclid_contDiff
    ⟨fun _ a b => real_inner_comm b a, fun _ _ _ hv => real_inner_self_pos.2 hv⟩
    ⟨fun _ a b => real_inner_comm b a, fun _ _ _ hv => real_inner_self_pos.2 hv⟩
    euclid_deriv euclid_deriv (fun _ hz => hz.2.le) (euclid_convex 1) (injOn_id _)

end MathlibExtTest.LimitLevelInjectivity3D
