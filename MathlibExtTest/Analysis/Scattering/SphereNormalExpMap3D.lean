/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.SphereNormalExpMap3D

/-!
# Tests for `SphereNormalExpMap3D` (BR-NL-2 part 2)

A non-vacuity instance (the Euclidean metric meets `NormalExpSetting` on the unit sphere, so the
tube, the inverse and the Gauss lemma all fire), a negative control (coercivity is
load-bearing), and axiom guards on the main theorems.
-/

@[expose] public section

open Set Metric
open scoped ContDiff
open MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.SphereNormalExpMap3D

namespace MathlibExtTest.Analysis.Scattering.SphereNormalExpMap3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The Euclidean metric, as a constant metric field. -/
noncomputable def euclid : Metric3 := fun _ => innerSL ℝ

lemma euclid_apply (x u w : E3) : euclid x u w = inner ℝ u w := innerSL_apply_apply _ _ _

lemma euclid_lower (x v : E3) : 1 * ‖v‖ ^ 2 ≤ euclid x v v := by
  rw [euclid_apply, real_inner_self_eq_norm_sq, one_mul]

lemma euclid_symm (x u w : E3) : euclid x u w = euclid x w u := by
  rw [euclid_apply, euclid_apply, real_inner_comm]

/-- **Non-vacuity.** The Euclidean metric meets the setting on the unit sphere with `ρ = 1/4`,
`V = 1`: the speed bound comes from `g(ν, ν) = 1` and the lower bound `‖v‖² ≤ g(v, v)`. -/
theorem euclid_setting : NormalExpSetting euclid 1 (1 / 4) 1 where
  ρ_pos := by norm_num
  three_ρ_lt := by norm_num
  smooth := contDiff_const
  nhd := ⟨univ, isOpen_univ, subset_univ _, fun x _ =>
    ⟨isCoercive_of_lower one_pos (euclid_lower x), euclid_symm x⟩⟩
  speed := fun p hp => by
    have hp0 : p ≠ 0 := by rintro rfl; simp at hp
    have h1 := inwardUnitMetricNormal3D_unit one_pos (euclid_symm p) (euclid_lower p) hp0
    have h2 := euclid_lower p (inwardUnitMetricNormal3D euclid p)
    rw [h1] at h2
    nlinarith [norm_nonneg (inwardUnitMetricNormal3D euclid p)]

/-- The tube, the inverse and the Gauss lemma all fire on the Euclidean instance. -/
example : ∃ η, IsNormalTube euclid 1 (1 / 4) 1 η := exists_isNormalTube euclid_setting

example : ∃ η, IsNormalTube euclid 1 (1 / 4) 1 η ∧ ∃ e : OpenPartialHomeomorph E3 E3,
    e.source = annulus 1 η ∧ EqOn e (normalExp euclid 1 (1 / 4) 1) e.source ∧
    ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
    ∃ ε, 0 < ε ∧ annulus 1 ε ⊆ e.target :=
  exists_normalExp_inverse euclid_setting

example {η : ℝ} (ht : IsNormalTube euclid 1 (1 / 4) 1 η) {z : E3} (hz : z ∈ annulus 1 η) :
    euclid (normalExp euclid 1 (1 / 4) 1 z)
      (fderiv ℝ (normalExp euclid 1 (1 / 4) 1) z (‖z‖⁻¹ • z))
      (fderiv ℝ (normalExp euclid 1 (1 / 4) 1) z (‖z‖⁻¹ • z)) = 1 :=
  (normalExp_gauss euclid_setting ht hz).1

/-! ## Negative control -/

/-- **Coercivity is load-bearing.** The zero metric is smooth and symmetric but not coercive, so
it does not meet `NormalExpSetting`. -/
example : ¬ NormalExpSetting (fun _ => 0) 1 (1 / 4) 1 := by
  rintro ⟨-, -, -, ⟨W, -, hAW, hW⟩, -⟩
  have hx : (EuclideanSpace.single 0 1 : E3) ∈ W := hAW (by
    change |‖(EuclideanSpace.single 0 1 : E3)‖ - 1| ≤ 3 * (1 / 4)
    simp)
  obtain ⟨C, hC, h⟩ := (hW _ hx).1
  have := h (EuclideanSpace.single 0 1)
  simp at this
  linarith

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.SphereNormalExpMap3D.exists_isNormalTube' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_isNormalTube

/--
info: 'MathlibExt.Analysis.Scattering.SphereNormalExpMap3D.hasFDerivAt_normalExp_sphere' depends
 on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasFDerivAt_normalExp_sphere

/--
info: 'MathlibExt.Analysis.Scattering.SphereNormalExpMap3D.normalExp_eq_of_eqOn_outer' depends on
 axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms normalExp_eq_of_eqOn_outer

/--
info: 'MathlibExt.Analysis.Scattering.SphereNormalExpMap3D.fderiv_normalExp_eq_of_eqOn_outer'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_normalExp_eq_of_eqOn_outer

/--
info: 'MathlibExt.Analysis.Scattering.SphereNormalExpMap3D.exists_normalExp_inverse' depends on
 axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_normalExp_inverse

/--
info: 'MathlibExt.Analysis.Scattering.SphereNormalExpMap3D.normalExp_gauss' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms normalExp_gauss

/--
info: 'MathlibExtTest.Analysis.Scattering.SphereNormalExpMap3D.euclid_setting' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms euclid_setting

end MathlibExtTest.Analysis.Scattering.SphereNormalExpMap3D
