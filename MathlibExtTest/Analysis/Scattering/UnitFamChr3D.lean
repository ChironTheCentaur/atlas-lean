/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.UnitFamChr3D

/-!
# Tests for `UnitFamChr3D` (unitFam for `chr G`)

Axiom guards, and two instances of `UnitMetric`:
* flat space: `G = ⟪·,·⟫` (`R₀ = 0`, `c_G = 1`);
* a **curved conformal bump** `Gc z = (1 + ψ z) ⟪·,·⟫`, `ψ` a smooth bump at `0` (`1` on the unit
  ball, `0` beyond radius `2`): `R₀ = 2`, `c_G = 1`, and `Gc 0 = 2 ⟪·,·⟫ ≠ ⟪·,·⟫`. It is the
  compactly supported analogue of `ShellBumpWitness3D.Gb = (1 + ε sin z₀) ⟪·,·⟫` (#1794), which is
  not Euclidean at infinity and so does not meet the rest condition.
The unit launch `(3 e₀, e₀)` lies in the band of the bump metric (the family is non-empty there).
-/

namespace MathlibExtTest.UnitFamChr3D

open MeasureTheory Set Metric
open scoped InnerProductSpace
open MathlibExt.Analysis.Scattering.UnitFamChr3D
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)

/--
info: 'MathlibExt.Analysis.Scattering.UnitFamChr3D.koszul_chr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms koszul_chr

/--
info: 'MathlibExt.Analysis.Scattering.UnitFamChr3D.UnitMetric.of_isCoercive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitMetric.of_isCoercive

/--
info: 'MathlibExt.Analysis.Scattering.UnitFamChr3D.UnitMetric.density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitMetric.density

/--
info: 'MathlibExt.Analysis.Scattering.UnitFamChr3D.UnitMetric.geodesic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitMetric.geodesic

/--
info: 'MathlibExt.Analysis.Scattering.UnitFamChr3D.UnitMetric.measurable_γ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitMetric.measurable_γ

noncomputable instance instNAG : NormedAddCommGroup (E3 →L[ℝ] E3 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable instance instNS : NormedSpace ℝ (E3 →L[ℝ] E3 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- The Euclidean inner product, as a real bilinear form. -/
noncomputable def B₁ : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ

/-- Flat space is a unit metric. -/
theorem flat : UnitMetric (fun _ => B₁) 0 1 where
  smooth := contDiff_const
  symm _ u w := real_inner_comm w u
  cG_pos := one_pos
  cG_le_one := le_rfl
  coercive _ v := by
    change 1 * ‖v‖ ^ 2 ≤ ⟪v, v⟫_ℝ
    rw [one_mul, real_inner_self_eq_norm_sq]
  rest _ _ _ _ := rfl

/-- The bump: `1` on the unit ball, `0` beyond radius `2`. -/
noncomputable def ψ : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The conformal factor. -/
noncomputable def fac (z : E3) : ℝ := 1 + ψ z

/-- **The curved conformal bump metric.** -/
noncomputable def Gc : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ := fun z => fac z • B₁

lemma Gc_apply (z u w : E3) : Gc z u w = (1 + ψ z) * ⟪u, w⟫_ℝ := by
  simp only [Gc, B₁, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, fac]
  rfl

theorem bump : UnitMetric Gc 2 1 where
  smooth := by
    have h := ((contDiff_const (c := (1 : ℝ))).add ψ.contDiff (n := 2)).smul
      (contDiff_const (c := B₁))
    exact h
  symm z u w := by rw [Gc_apply, Gc_apply, real_inner_comm]
  cG_pos := one_pos
  cG_le_one := le_rfl
  coercive z v := by
    rw [Gc_apply, real_inner_self_eq_norm_sq]
    nlinarith [ψ.nonneg (x := z), sq_nonneg ‖v‖]
  rest z hz u w := by
    rw [Gc_apply, ψ.zero_of_le_dist (by simpa [ψ] using hz), add_zero, one_mul]

/-- The bump metric is not flat: at the origin it is `2 ⟪·,·⟫`. -/
theorem Gc_zero_ne : Gc 0 ≠ B₁ := by
  intro h
  have := congrArg (fun B : E3 →L[ℝ] E3 →L[ℝ] ℝ => B (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 0 1)) h
  simp only [Gc_apply, ψ.one_of_mem_closedBall (by simp [ψ] : (0 : E3) ∈ closedBall 0 ψ.rIn)] at this
  rw [show B₁ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
    ⟪(EuclideanSpace.single 0 1 : E3), EuclideanSpace.single 0 1⟫_ℝ from rfl,
    real_inner_self_eq_norm_sq] at this
  simp at this

noncomputable def e0 : E3 := EuclideanSpace.single 0 1

/-- The unit launch `(3 e₀, e₀)` is in the bump metric's band. -/
theorem launch_mem_band : ((3 : ℝ) • e0, e0) ∈ bump.sprayData.band := by
  change Gc ((3 : ℝ) • e0) e0 e0 ∈ Icc (1 / 4 : ℝ) 4
  rw [Gc_apply, ψ.zero_of_le_dist (by simp [ψ, e0, norm_smul]; norm_num), add_zero, one_mul,
    real_inner_self_eq_norm_sq]
  simp [e0]; norm_num

/-- Non-vacuity of the whole package on the curved metric. -/
example : ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ t, |t| ≤ 1 → bump.ν.map (fun m => bump.γ m t) ≤ C • volume :=
  bump.density 1

example (t : ℝ) := bump.geodesic launch_mem_band t

/-- E1 on the curved bump: the pointwise facts alone give some `UnitMetric Gc 2 c_G`. -/
example : ∃ cG, UnitMetric Gc 2 cG :=
  UnitMetric.of_extension bump.smooth bump.symm bump.pos bump.rest

end MathlibExtTest.UnitFamChr3D
