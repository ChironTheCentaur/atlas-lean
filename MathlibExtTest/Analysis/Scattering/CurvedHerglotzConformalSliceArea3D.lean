/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CurvedHerglotzConformalSliceArea3D

set_option autoImplicit false

open Set Real MeasureTheory
  MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzConformalSliceArea3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "e₀" => (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : E3)
local notation "e₁" => (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : E3)

/-! Test twin of `CurvedHerglotzConformalSliceArea3D`: the headlines for `n = 1 + 100 r²` on
the ball of radius `2` in `ℝ³`, the constant-factor witness, and exact axiom checks. -/

/-- Slice area inequality, `n = 1 + 100 r²`, `R = 2`, in `ℝ³`, for the `(e₀, e₁)` slice. -/
example {c : E3 → ℝ} (hc : Continuous c) (hc0 : ∀ x, 0 ≤ c x)
    (hd : ∀ x ∈ Metric.sphere (0 : E3) 2, ∀ y ∈ Metric.sphere (0 : E3) 2,
      radialBdryDist (quadIndex 1 100) 2 x y ≤ confBdryDist (quadIndex 1 100) 2 c x y) :
    sliceArea (quadIndex 1 100) 2 (fun _ => 1) e₀ e₁ ≤
      sliceArea (quadIndex 1 100) 2 (fun x => c x ^ 2) e₀ e₁ :=
  conformal_slice_area_ge two_pos (quadIndex_isSimpleHerglotzRadial two_pos one_pos (by norm_num))
    hc hc0 hd (by simp) (by simp)
    (by simp [EuclideanSpace.inner_single_left])

/-- Whole-ball corollary in `ℝ³` under the equal slice-area hypothesis. -/
example {c : E3 → ℝ} (hc : Continuous c) (hc0 : ∀ x, 0 ≤ c x)
    (hd : ∀ x ∈ Metric.sphere (0 : E3) 2, ∀ y ∈ Metric.sphere (0 : E3) 2,
      radialBdryDist (quadIndex 1 100) 2 x y ≤ confBdryDist (quadIndex 1 100) 2 c x y)
    (harea : ∀ u₁ u₂ : E3, ‖u₁‖ = 1 → ‖u₂‖ = 1 → inner ℝ u₁ u₂ = 0 →
      sliceArea (quadIndex 1 100) 2 (fun x => c x ^ 2) u₁ u₂ ≤
        sliceArea (quadIndex 1 100) 2 (fun _ => 1) u₁ u₂) :
    ∀ x ∈ Metric.closedBall (0 : E3) 2, c x = 1 :=
  conformal_ball_eq_one_of_slice_area_le (by simp) two_pos
    (quadIndex_isSimpleHerglotzRadial two_pos one_pos (by norm_num)) hc hc0 hd harea

/-- The constant factor `2` meets `d_c ≥ d₀` but has four times the slice area. -/
example : sliceArea (quadIndex 1 100) 2 (fun _ => 1) e₀ e₁ <
    sliceArea (quadIndex 1 100) 2 (fun _ => (2 : ℝ) ^ 2) e₀ e₁ :=
  (area_hypothesis_needed two_pos (quadIndex_isSimpleHerglotzRadial two_pos one_pos
    (by norm_num)) _ _).2.2

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzConformalSliceArea3D.fan_santalo_weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms fan_santalo_weighted

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzConformalSliceArea3D.fan_santalo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms fan_santalo

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzConformalSliceArea3D.conformal_slice_mean_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms conformal_slice_mean_ge

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzConformalSliceArea3D.conformal_slice_area_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms conformal_slice_area_ge

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzConformalSliceArea3D.conformal_slice_eq_one_of_area_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms conformal_slice_eq_one_of_area_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzConformalSliceArea3D.conformal_ball_eq_one_of_slice_area_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms conformal_ball_eq_one_of_slice_area_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzConformalSliceArea3D.area_hypothesis_needed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms area_hypothesis_needed
