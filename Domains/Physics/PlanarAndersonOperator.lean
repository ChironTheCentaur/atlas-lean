/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The disorder law and operator formula are adapted from the `openai/math` comparator
`lean/ComparatorChallenges/PlanarAndersonSpectrum.lean` at revision
`3344da59991ed94f9ba711217b29c1d760badfa6`.
The companion bounded realization at the same revision is in
`lean/OAI/MathematicalPhysics/PlanarAnderson/Spectrum.lean`; no proof code was copied.

The source's `lean/LICENSE` at that revision provides the Apache License,
Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in lean/formalization.yaml).
Neither cited Lean file nor the applicable license names a copyright holder or
individual authors for these portions.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The square-lattice Anderson operator

Constructs the bounded self-adjoint planar Anderson Hamiltonian
`(H u)(i, j) = u(i+1, j) + u(i-1, j) + u(i, j+1) + u(i, j-1) + V(i, j) u(i, j)`
on `ℓ²(ℤ × ℤ, ℂ)` for almost every independent uniform disorder configuration `V : ℤ × ℤ → [-h, h]`.

## Main results

* `WantedExt.Physics.anderson_operator_exists_ae`: almost-sure existence of the bounded
  self-adjoint planar Anderson operator on `ℓ²(ℤ × ℤ, ℂ)`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Physics

open MeasureTheory
open scoped ENNReal lp ComplexInnerProductSpace

private lemma memℓp_shift (d : ℤ × ℤ) (u : ℓ²(ℤ × ℤ, ℂ)) :
    Memℓp (fun x : ℤ × ℤ => u (x + d)) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2]
  have hu : Summable (fun y : ℤ × ℤ => ‖u y‖ ^ (2 : ℝ≥0∞).toReal) :=
    (memℓp_gen_iff h2).mp u.2
  exact ((Equiv.addRight d).summable_iff).mpr hu

private noncomputable def shiftOp (d : ℤ × ℤ) : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun x => u (x + d), memℓp_shift d u⟩
      map_add' := fun u w => by ext x; rfl
      map_smul' := fun c u => by ext x; rfl }
    1
    (fun u => by
      rw [one_mul]
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
      have htsum : (∑' x : ℤ × ℤ, ‖u (x + d)‖ ^ (2 : ℝ≥0∞).toReal) =
          ∑' y : ℤ × ℤ, ‖u y‖ ^ (2 : ℝ≥0∞).toReal :=
        (Equiv.addRight d).tsum_eq (fun y => ‖u y‖ ^ (2 : ℝ≥0∞).toReal)
      exact le_of_eq (congrArg (fun r => r ^ (1 / (2 : ℝ≥0∞).toReal)) htsum))

private lemma shiftOp_apply (d : ℤ × ℤ) (u : ℓ²(ℤ × ℤ, ℂ)) (x : ℤ × ℤ) :
    (shiftOp d u) x = u (x + d) := rfl

private lemma inner_shiftOp (d : ℤ × ℤ) (u w : ℓ²(ℤ × ℤ, ℂ)) :
    ⟪shiftOp d u, w⟫ = ⟪u, shiftOp (-d) w⟫ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  simp_rw [shiftOp_apply]
  rw [← (Equiv.addRight d).tsum_eq (fun y : ℤ × ℤ => ⟪u y, w (y + -d)⟫)]
  refine tsum_congr fun x => ?_
  simp only [Equiv.coe_addRight, add_neg_cancel_right]

private lemma memℓp_diag {h : ℝ} (v : ℤ × ℤ → ℝ) (hv : ∀ x, |v x| ≤ h)
    (u : ℓ²(ℤ × ℤ, ℂ)) : Memℓp (fun x : ℤ × ℤ => (v x : ℂ) * u x) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2]
  have hu : Summable (fun x : ℤ × ℤ => ‖u x‖ ^ (2 : ℝ≥0∞).toReal) :=
    (memℓp_gen_iff h2).mp u.2
  refine Summable.of_nonneg_of_le (fun x => Real.rpow_nonneg (norm_nonneg _) _) (fun x => ?_)
    (hu.mul_left (h ^ (2 : ℝ≥0∞).toReal))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) (hv x) h2.le) (Real.rpow_nonneg (norm_nonneg _) _)

private noncomputable def diagOp {h : ℝ} (hh : 0 ≤ h) (v : ℤ × ℤ → ℝ) (hv : ∀ x, |v x| ≤ h) :
    ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun x => (v x : ℂ) * u x, memℓp_diag v hv u⟩
      map_add' := fun u w => by ext x; exact mul_add (v x : ℂ) (u x) (w x)
      map_smul' := fun c u => by ext x; change (v x : ℂ) * (c * u x) = c * ((v x : ℂ) * u x); ring }
    h
    (fun u => by
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have h2eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
      have hu : Summable (fun x : ℤ × ℤ => ‖u x‖ ^ (2 : ℝ≥0∞).toReal) :=
        (memℓp_gen_iff h2).mp u.2
      have hvu : Summable (fun x : ℤ × ℤ => ‖(v x : ℂ) * u x‖ ^ (2 : ℝ≥0∞).toReal) :=
        (memℓp_gen_iff h2).mp (memℓp_diag v hv u)
      have hsum_le : (∑' x : ℤ × ℤ, ‖(v x : ℂ) * u x‖ ^ (2 : ℝ≥0∞).toReal) ≤
          h ^ (2 : ℝ≥0∞).toReal * ∑' x : ℤ × ℤ, ‖u x‖ ^ (2 : ℝ≥0∞).toReal := by
        rw [← tsum_mul_left]
        refine hvu.tsum_le_tsum (fun x => ?_) (hu.mul_left _)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (abs_nonneg _) (hv x) h2.le) (Real.rpow_nonneg (norm_nonneg _) _)
      have hpow_le := Real.rpow_le_rpow
        (tsum_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) hsum_le
        (div_nonneg zero_le_one h2.le)
      refine hpow_le.trans_eq ?_
      rw [Real.mul_rpow (Real.rpow_nonneg hh _)
        (tsum_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul hh, mul_one_div_cancel h2.ne', Real.rpow_one])

private lemma diagOp_apply {h : ℝ} (hh : 0 ≤ h) (v : ℤ × ℤ → ℝ) (hv : ∀ x, |v x| ≤ h)
    (u : ℓ²(ℤ × ℤ, ℂ)) (x : ℤ × ℤ) : (diagOp hh v hv u) x = (v x : ℂ) * u x := rfl

private lemma inner_diagOp {h : ℝ} (hh : 0 ≤ h) (v : ℤ × ℤ → ℝ) (hv : ∀ x, |v x| ≤ h)
    (u w : ℓ²(ℤ × ℤ, ℂ)) : ⟪diagOp hh v hv u, w⟫ = ⟪u, diagOp hh v hv w⟫ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun x => ?_
  simp only [diagOp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- **Almost-sure existence of the planar Anderson operator.** Let $h>0$ and sample the
values $V_{i,j}$ independently and uniformly in $[-h,h]$. For almost every configuration $V$,
there is a bounded self-adjoint operator $H$ on $\ell^2(\mathbb Z^2;\mathbb C)$ with

$$
(Hu)_{i,j}=u_{i+1,j}+u_{i-1,j}+u_{i,j+1}+u_{i,j-1}+V_{i,j}u_{i,j}
$$

for every $u$ and every site $(i,j)$. This assertion specifies the operator, not its spectrum.

Source: OpenAI, [square-lattice Anderson model, bounded realization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/PlanarAnderson/Spectrum.lean#L179-L208),
the existence and self-adjointness part of the
[Comparator statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PlanarAndersonSpectrum.lean#L11-L28). -/
public theorem anderson_operator_exists_ae {h : ℝ} (hh : 0 < h) :
    ∀ᵐ v ∂Measure.infinitePi (fun _ : ℤ × ℤ =>
      ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-h) h)),
      ∃ H : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ), IsSelfAdjoint H ∧
        ∀ (u : ℓ²(ℤ × ℤ, ℂ)) (x : ℤ × ℤ),
          (H u) x = u (x.1 + 1, x.2) + u (x.1 - 1, x.2) +
            u (x.1, x.2 + 1) + u (x.1, x.2 - 1) + (v x : ℂ) * u x := by
  let μ₁ : Measure ℝ := ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-h) h)
  have hIcc_pos : (volume : Measure ℝ) (Set.Icc (-h) h) ≠ 0 := by
    rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hIcc_fin : (volume : Measure ℝ) (Set.Icc (-h) h) ≠ ∞ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have : IsProbabilityMeasure μ₁ :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hIcc_pos hIcc_fin
  have hae_coord : ∀ x : ℤ × ℤ,
      ∀ᵐ v ∂Measure.infinitePi (fun _ : ℤ × ℤ => μ₁), v x ∈ Set.Icc (-h) h := by
    intro x
    rw [ae_iff]
    have hset : {v : ℤ × ℤ → ℝ | v x ∉ Set.Icc (-h) h} =
        (({x} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).pi (fun _ => (Set.Icc (-h) h)ᶜ) := by
      ext v
      simp
    rw [hset, Measure.infinitePi_pi _ (fun _ _ => measurableSet_Icc.compl), Finset.prod_singleton]
    dsimp only [μ₁]
    rw [ProbabilityTheory.cond_apply measurableSet_Icc, Set.inter_compl_self, measure_empty,
      mul_zero]
  have hae_all : ∀ᵐ v ∂Measure.infinitePi (fun _ : ℤ × ℤ => μ₁),
      ∀ x : ℤ × ℤ, v x ∈ Set.Icc (-h) h := ae_all_iff.mpr hae_coord
  filter_upwards [hae_all] with v hv
  have hv_abs : ∀ x : ℤ × ℤ, |v x| ≤ h := fun x => abs_le.mpr (hv x)
  let H : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ) :=
    shiftOp (1, 0) + shiftOp (-1, 0) + shiftOp (0, 1) + shiftOp (0, -1) +
      diagOp hh.le v hv_abs
  refine ⟨H, ?_, ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u w
    change ⟪H u, w⟫ = ⟪u, H w⟫
    dsimp only [H]
    simp only [add_apply, inner_add_left, inner_add_right]
    have h1 := inner_shiftOp (1, 0) u w
    have h2 := inner_shiftOp (-1, 0) u w
    have h3 := inner_shiftOp (0, 1) u w
    have h4 := inner_shiftOp (0, -1) u w
    have h5 := inner_diagOp hh.le v hv_abs u w
    have hn1 : -((1 : ℤ), (0 : ℤ)) = (-1, 0) := by decide
    have hn2 : -((-1 : ℤ), (0 : ℤ)) = (1, 0) := by decide
    have hn3 : -((0 : ℤ), (1 : ℤ)) = (0, -1) := by decide
    have hn4 : -((0 : ℤ), (-1 : ℤ)) = (0, 1) := by decide
    rw [hn1] at h1
    rw [hn2] at h2
    rw [hn3] at h3
    rw [hn4] at h4
    rw [h1, h2, h3, h4, h5]
    ring
  · intro u x
    dsimp only [H]
    simp only [add_apply, lp.coeFn_add, Pi.add_apply, shiftOp_apply,
      diagOp_apply]
    have ha1 : x + (1, 0) = (x.1 + 1, x.2) := Prod.ext rfl (add_zero x.2)
    have ha2 : x + (-1, 0) = (x.1 - 1, x.2) := Prod.ext (sub_eq_add_neg x.1 1).symm (add_zero x.2)
    have ha3 : x + (0, 1) = (x.1, x.2 + 1) := Prod.ext (add_zero x.1) rfl
    have ha4 : x + (0, -1) = (x.1, x.2 - 1) := Prod.ext (add_zero x.1) (sub_eq_add_neg x.2 1).symm
    rw [ha1, ha2, ha3, ha4]

end WantedExt.Physics
