/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Lipschitz
public import MathlibExt.Analysis.ODE.FlowContDiffDependence

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting
import MathlibExt.Geometry.Manifold.HadamardGlobalInverse

/-!
# Isometric Spiral Foliations in 3D: SVF Non-Folding & Anisotropic Jacobian Stability

Formalizes continuous and discrete stationary-velocity-field (SVF) non-folding bounds and
anisotropic tangential-isometric Jacobian stability with unconstrained normal compression in
`ℝ³ = EuclideanSpace ℝ (Fin 3)`, motivated by foliated 3D scroll unwrapping.

## Main definitions

* `E3`: `EuclideanSpace ℝ (Fin 3)`.
* `IsSVFFlow v Φ`: `Φ : ℝ → E3 → E3` solves the autonomous ODE `∂_t Φ(t, x) = v(Φ(t, x))` on
  `[-1, 1]` with `Φ(0, x) = x`.
* `eulerStep v h`, `eulerSVF v N`, `scalingSquaringSVF v K`: explicit Euler and
  scaling-and-squaring SVF integrators.
* `tangentialGram b J`, `tangentialDistortionSq b J`, `normalStretch b J`,
  `tangentialNormalShear b J`: adapted-frame tangential metric distortion, transverse normal
  stretch, and tangential-normal shear of a Jacobian `J : E3 →L[ℝ] E3`.
* `normalCollapseCLM`: tangential isometry with zero normal stretch.

## Main results

* `svf_flow_left_inv`, `svf_flow_right_inv`, `svf_flow_biLipschitz`, `svf_flow_bijective`,
  `svf_sheet_separation`, `svf_flow_hasFDerivAt_and_deriv_bounds`: time-1 SVF flows are globally
  bi-Lipschitz (`e^{-L} ‖x - y‖ ≤ ‖Φ 1 x - Φ 1 y‖ ≤ e^L ‖x - y‖`), preserve inter-sheet
  separation, and have matching variational derivative bounds via `FlowContDiffDependence`.
* `eulerStep_biLipschitz`, `eulerStep_bijective`, `discrete_euler_svf_biLipschitz`,
  `euler_svf_error_le`, `euler_svf_folds_at_N_eq_L`: the `N > L` explicit-Euler non-folding
  criterion, `O(1 / N)` convergence bound, and matching sharpness witness at `N = L`.
* `tangential_biLipschitz_of_distortion`, `abs_det_eq_sqrt_det_tangentialGram_mul_normalStretch`,
  `det_tangentialGram_ge_of_distortion`, `abs_det_ge_of_anisotropic_bounds`,
  `anisotropic_foliation_jacobian_bounds`, `global_diffeo_of_anisotropic_bounds`,
  `global_injective_of_anisotropic_bounds`, `normal_collapse_zero_tangential_distortion`:
  exact Schur-complement determinant factorization `|det J| = √(det G_tan) * λ_n⊥`, uniform
  invertibility and inverse-Jacobian norm bounds independent of normal-compression penalties,
  global `C^∞` diffeomorphism certification via `HadamardGlobalInverse`, and necessity of the
  normal stretch floor.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff NNReal InnerProductSpace

namespace MathlibExt.Geometry.Manifold.IsometricSpiralFoliation3D

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Continuous Stationary-Velocity-Field (SVF) Flows -/

/-- A time-indexed map `Φ : ℝ → E3 → E3` is a stationary-velocity-field (SVF) flow for `v` on
`[-1, 1]` when `Φ 0 x = x` and `t ↦ Φ t x` solves `∂_t Φ(t, x) = v(Φ(t, x))` on `[-1, 1]`. -/
structure IsSVFFlow (v : E3 → E3) (Φ : ℝ → E3 → E3) : Prop where
  /-- Initial condition at `t = 0`. -/
  init : ∀ x : E3, Φ 0 x = x
  /-- Autonomous ODE satisfied on `[-1, 1]`. -/
  hasDerivAt : ∀ x : E3, ∀ t ∈ Icc (-1 : ℝ) 1,
    HasDerivAt (fun s => Φ s x) (v (Φ t x)) t

private lemma lipschitzWith_neg_field {v : E3 → E3} {L : ℝ≥0} (hv : LipschitzWith L v) :
    LipschitzWith L (fun x => -v x) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h := hv.dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm] at h ⊢
  have hsub : -v x - -v y = -(v x - v y) := by abel
  rw [hsub, norm_neg]
  exact h

private lemma isSVFFlow_rev_deriv {v : E3 → E3} {Φ : ℝ → E3 → E3}
    (hΦ : IsSVFFlow v Φ) (x : E3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s => Φ (1 - s) x) (-v (Φ (1 - t) x)) t := by
  have ht' : 1 - t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h1 := hΦ.hasDerivAt x (1 - t) ht'
  have h2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
  have h3 := h1.scomp t h2
  rw [neg_one_smul] at h3
  exact h3

private lemma isSVFFlow_neg_deriv {v : E3 → E3} {Φ : ℝ → E3 → E3}
    (hΦ : IsSVFFlow v Φ) (x : E3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s => Φ (-s) x) (-v (Φ (-t) x)) t := by
  have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h1 := hΦ.hasDerivAt x (-t) ht'
  have h2 : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
  have h3 := h1.scomp t h2
  rw [neg_one_smul] at h3
  exact h3

private lemma isSVFFlow_shift_deriv {v : E3 → E3} {Φ : ℝ → E3 → E3}
    (hΦ : IsSVFFlow v Φ) (x : E3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s => Φ (s - 1) x) (v (Φ (t - 1) x)) t := by
  have ht' : t - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h1 := hΦ.hasDerivAt x (t - 1) ht'
  have h2 : HasDerivAt (fun s : ℝ => s - 1) 1 t := (hasDerivAt_id t).sub_const 1
  have h3 := h1.scomp t h2
  rw [one_smul] at h3
  exact h3

/-- Backward time-1 flow is a global left inverse of the forward time-1 flow. -/
theorem svf_flow_left_inv {v : E3 → E3} {Φ : ℝ → E3 → E3} {L : ℝ≥0}
    (hv : LipschitzWith L v) (hΦ : IsSVFFlow v Φ) (x : E3) :
    Φ (-1) (Φ 1 x) = x := by
  have hneg := lipschitzWith_neg_field hv
  have hf : ContinuousOn (fun s => Φ (-s) (Φ 1 x)) (Icc 0 1) :=
    HasDerivAt.continuousOn fun t ht => isSVFFlow_neg_deriv hΦ (Φ 1 x) ht
  have hg : ContinuousOn (fun s => Φ (1 - s) x) (Icc 0 1) :=
    HasDerivAt.continuousOn fun t ht => isSVFFlow_rev_deriv hΦ x ht
  have ha : dist (Φ (-(0 : ℝ)) (Φ 1 x)) (Φ (1 - 0) x) ≤ 0 := by
    rw [neg_zero, sub_zero, hΦ.init, dist_self]
  have hG := dist_le_of_trajectories_ODE (v := fun _ z => -v z) (K := L)
    (a := (0 : ℝ)) (b := (1 : ℝ)) (δ := 0) (fun _ => hneg)
    hf (fun t ht => (isSVFFlow_neg_deriv hΦ (Φ 1 x) ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    hg (fun t ht => (isSVFFlow_rev_deriv hΦ x ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    ha 1 ⟨zero_le_one, le_rfl⟩
  rw [sub_self, hΦ.init, zero_mul] at hG
  exact dist_le_zero.mp hG

/-- Forward time-1 flow is a global left inverse of the backward time-1 flow. -/
theorem svf_flow_right_inv {v : E3 → E3} {Φ : ℝ → E3 → E3} {L : ℝ≥0}
    (hv : LipschitzWith L v) (hΦ : IsSVFFlow v Φ) (x : E3) :
    Φ 1 (Φ (-1) x) = x := by
  have hf : ContinuousOn (fun s => Φ s (Φ (-1) x)) (Icc 0 1) :=
    HasDerivAt.continuousOn fun t ht =>
      hΦ.hasDerivAt (Φ (-1) x) t ⟨by linarith [ht.1], ht.2⟩
  have hg : ContinuousOn (fun s => Φ (s - 1) x) (Icc 0 1) :=
    HasDerivAt.continuousOn fun t ht => isSVFFlow_shift_deriv hΦ x ht
  have ha : dist (Φ 0 (Φ (-1) x)) (Φ (0 - 1) x) ≤ 0 := by
    rw [hΦ.init, zero_sub, dist_self]
  have hG := dist_le_of_trajectories_ODE (v := fun _ => v) (K := L)
    (a := (0 : ℝ)) (b := (1 : ℝ)) (δ := 0) (fun _ => hv)
    hf (fun t ht => (hΦ.hasDerivAt (Φ (-1) x) t ⟨by linarith [ht.1], ht.2.le⟩).hasDerivWithinAt)
    hg (fun t ht => (isSVFFlow_shift_deriv hΦ x ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    ha 1 ⟨zero_le_one, le_rfl⟩
  rw [sub_self, hΦ.init, zero_mul] at hG
  exact dist_le_zero.mp hG

/-- Time-1 flow of a globally `L`-Lipschitz SVF is globally bijective (zero self-intersections). -/
theorem svf_flow_bijective {v : E3 → E3} {Φ : ℝ → E3 → E3} {L : ℝ≥0}
    (hv : LipschitzWith L v) (hΦ : IsSVFFlow v Φ) :
    Function.Bijective (Φ 1) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨Φ (-1), svf_flow_left_inv hv hΦ, svf_flow_right_inv hv hΦ⟩

/-- **Continuous SVF Bi-Lipschitz Estimate.** The time-1 flow of an `L`-Lipschitz stationary
velocity field satisfies `exp (-L) * ‖x - y‖ ≤ ‖Φ 1 x - Φ 1 y‖ ≤ exp L * ‖x - y‖`. -/
theorem svf_flow_biLipschitz {v : E3 → E3} {Φ : ℝ → E3 → E3} {L : ℝ≥0}
    (hv : LipschitzWith L v) (hΦ : IsSVFFlow v Φ) (x y : E3) :
    Real.exp (-(L : ℝ)) * ‖x - y‖ ≤ ‖Φ 1 x - Φ 1 y‖ ∧
      ‖Φ 1 x - Φ 1 y‖ ≤ Real.exp (L : ℝ) * ‖x - y‖ := by
  constructor
  · have hneg := lipschitzWith_neg_field hv
    have hf : ContinuousOn (fun s => Φ (1 - s) x) (Icc 0 1) :=
      HasDerivAt.continuousOn fun t ht => isSVFFlow_rev_deriv hΦ x ht
    have hg : ContinuousOn (fun s => Φ (1 - s) y) (Icc 0 1) :=
      HasDerivAt.continuousOn fun t ht => isSVFFlow_rev_deriv hΦ y ht
    have ha : dist (Φ (1 - 0) x) (Φ (1 - 0) y) ≤ ‖Φ 1 x - Φ 1 y‖ := by
      rw [sub_zero, dist_eq_norm]
    have hG := dist_le_of_trajectories_ODE (v := fun _ z => -v z) (K := L)
      (a := (0 : ℝ)) (b := (1 : ℝ)) (δ := ‖Φ 1 x - Φ 1 y‖) (fun _ => hneg)
      hf (fun t ht => (isSVFFlow_rev_deriv hΦ x ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
      hg (fun t ht => (isSVFFlow_rev_deriv hΦ y ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
      ha 1 ⟨zero_le_one, le_rfl⟩
    rw [sub_self, hΦ.init, hΦ.init, dist_eq_norm, sub_zero, mul_one] at hG
    have hmul := mul_le_mul_of_nonneg_left hG (Real.exp_pos (-(L : ℝ))).le
    have hexp : Real.exp (-(L : ℝ)) * (‖Φ 1 x - Φ 1 y‖ * Real.exp (L : ℝ)) = ‖Φ 1 x - Φ 1 y‖ := by
      calc Real.exp (-(L : ℝ)) * (‖Φ 1 x - Φ 1 y‖ * Real.exp (L : ℝ))
          = (Real.exp (-(L : ℝ)) * Real.exp (L : ℝ)) * ‖Φ 1 x - Φ 1 y‖ := by ring
        _ = ‖Φ 1 x - Φ 1 y‖ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rwa [hexp] at hmul
  · have hf : ContinuousOn (fun s => Φ s x) (Icc 0 1) :=
      HasDerivAt.continuousOn fun t ht => hΦ.hasDerivAt x t ⟨by linarith [ht.1], ht.2⟩
    have hg : ContinuousOn (fun s => Φ s y) (Icc 0 1) :=
      HasDerivAt.continuousOn fun t ht => hΦ.hasDerivAt y t ⟨by linarith [ht.1], ht.2⟩
    have ha : dist (Φ 0 x) (Φ 0 y) ≤ ‖x - y‖ := by
      rw [hΦ.init, hΦ.init, dist_eq_norm]
    have hG := dist_le_of_trajectories_ODE (v := fun _ => v) (K := L)
      (a := (0 : ℝ)) (b := (1 : ℝ)) (δ := ‖x - y‖) (fun _ => hv)
      hf (fun t ht => (hΦ.hasDerivAt x t ⟨by linarith [ht.1], ht.2.le⟩).hasDerivWithinAt)
      hg (fun t ht => (hΦ.hasDerivAt y t ⟨by linarith [ht.1], ht.2.le⟩).hasDerivWithinAt)
      ha 1 ⟨zero_le_one, le_rfl⟩
    rw [dist_eq_norm, sub_zero, mul_one, mul_comm] at hG
    exact hG

/-- **Inter-Sheet Separation under SVF Flow.** Distinct spiral wraps separated by `d₀` remain
separated by at least `exp (-L) * d₀` after the time-1 SVF deformation. -/
theorem svf_sheet_separation {v : E3 → E3} {Φ : ℝ → E3 → E3} {L : ℝ≥0}
    (hv : LipschitzWith L v) (hΦ : IsSVFFlow v Φ)
    {S₁ S₂ : Set E3} {d₀ : ℝ} (hsep : ∀ x ∈ S₁, ∀ y ∈ S₂, d₀ ≤ ‖x - y‖) :
    ∀ x ∈ S₁, ∀ y ∈ S₂, Real.exp (-(L : ℝ)) * d₀ ≤ ‖Φ 1 x - Φ 1 y‖ := by
  intro x hx y hy
  exact (mul_le_mul_of_nonneg_left (hsep x hx y hy) (Real.exp_pos _).le).trans
    (svf_flow_biLipschitz hv hΦ x y).1

private lemma biLipschitz_deriv_bounds {f : E3 → E3} {J : E3 →L[ℝ] E3} {x : E3} {c C : ℝ}
    (hJ : HasFDerivAt f J x)
    (hlo : ∀ y : E3, c * ‖y - x‖ ≤ ‖f y - f x‖)
    (hhi : ∀ y : E3, ‖f y - f x‖ ≤ C * ‖y - x‖) (w : E3) :
    c * ‖w‖ ≤ ‖J w‖ ∧ ‖J w‖ ≤ C * ‖w‖ := by
  let γ : ℝ → E3 := fun t => x + t • w
  have hγ : HasDerivAt γ w 0 := by
    have h0 : HasDerivAt γ ((1 : ℝ) • w) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
    rwa [one_smul] at h0
  have hcomp : HasDerivAt (f ∘ γ) (J w) 0 :=
    hJ.comp_hasDerivAt_of_eq 0 hγ (by simp only [γ, zero_smul, add_zero])
  have hnorm : Tendsto (fun t : ℝ => ‖t⁻¹ • ((f ∘ γ) (0 + t) - (f ∘ γ) 0)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖J w‖) :=
    continuous_norm.continuousAt.tendsto.comp hcomp.tendsto_slope_zero_right
  have hev_lo : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      c * ‖w‖ ≤ ‖t⁻¹ • ((f ∘ γ) (0 + t) - (f ∘ γ) 0)‖ := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hγt : (f ∘ γ) (0 + t) = f (x + t • w) := by
      simp only [Function.comp_apply, zero_add, γ]
    have hγ0 : (f ∘ γ) 0 = f x := by
      simp only [Function.comp_apply, zero_smul, add_zero, γ]
    rw [hγt, hγ0, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    have hbound := hlo (x + t • w)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hbound
    have hmul := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr ht.le)
    have hcancel : t⁻¹ * (c * (t * ‖w‖)) = c * ‖w‖ := by
      have htne : t ≠ 0 := ht.ne'
      field_simp
    rwa [hcancel] at hmul
  have hev_hi : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ‖t⁻¹ • ((f ∘ γ) (0 + t) - (f ∘ γ) 0)‖ ≤ C * ‖w‖ := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hγt : (f ∘ γ) (0 + t) = f (x + t • w) := by
      simp only [Function.comp_apply, zero_add, γ]
    have hγ0 : (f ∘ γ) 0 = f x := by
      simp only [Function.comp_apply, zero_smul, add_zero, γ]
    rw [hγt, hγ0, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    have hbound := hhi (x + t • w)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hbound
    have hmul := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr ht.le)
    have hcancel : t⁻¹ * (C * (t * ‖w‖)) = C * ‖w‖ := by
      have htne : t ≠ 0 := ht.ne'
      field_simp
    rwa [hcancel] at hmul
  exact ⟨ge_of_tendsto hnorm hev_lo, le_of_tendsto hnorm hev_hi⟩

/-- **Variational Derivative Bounds for a `C¹` SVF Flow.** Connects `IsSVFFlow` to
`FlowContDiffDependence.flow_hasFDerivAt_varSol` and derives sharp bi-Lipschitz derivative
bounds `exp (-L) * ‖w‖ ≤ ‖fderiv ℝ (Φ 1) x w‖ ≤ exp L * ‖w‖`. -/
theorem svf_flow_hasFDerivAt_and_deriv_bounds
    {v : E3 → E3} {Dv : E3 → E3 →L[ℝ] E3} {Φ : ℝ → E3 → E3} {L : ℝ≥0} {M : ℝ}
    (hF : MathlibExt.Analysis.ODE.FlowContDiffDependence.IsC1FieldOn v Dv univ L M)
    (hΦ : IsSVFFlow v Φ) (x : E3) :
    HasFDerivAt (Φ 1)
        (MathlibExt.Analysis.ODE.FlowContDiffDependence.varSol Dv (fun t => Φ t x) 0 1 1) x ∧
      ∀ w : E3,
        Real.exp (-(L : ℝ)) * ‖w‖ ≤ ‖fderiv ℝ (Φ 1) x w‖ ∧
          ‖fderiv ℝ (Φ 1) x w‖ ≤ Real.exp (L : ℝ) * ‖w‖ := by
  have hv : LipschitzWith L v :=
    LipschitzWith.of_dist_le_mul fun a b => hF.lip.dist_le_mul a (mem_univ a) b (mem_univ b)
  have hFlow : MathlibExt.Analysis.ODE.FlowContDiffDependence.IsFlowOn
      v (fun q t => Φ t q) univ univ 0 1 :=
    { le := zero_le_one
      init := fun q _ => hΦ.init q
      cont := fun q _ => HasDerivAt.continuousOn fun t ht =>
        hΦ.hasDerivAt q t ⟨by linarith [ht.1], ht.2⟩
      deriv := fun q _ t ht =>
        (hΦ.hasDerivAt q t ⟨by linarith [ht.1], ht.2.le⟩).hasDerivWithinAt
      mem := fun _ _ _ _ => mem_univ _ }
  have hderiv : HasFDerivAt (Φ 1)
      (MathlibExt.Analysis.ODE.FlowContDiffDependence.varSol Dv (fun t => Φ t x) 0 1 1) x :=
    (MathlibExt.Analysis.ODE.FlowContDiffDependence.flow_hasFDerivAt_varSol
      hF isOpen_univ hFlow 1 ⟨zero_le_one, le_rfl⟩).1 x (mem_univ x)
  refine ⟨hderiv, fun w => ?_⟩
  rw [hderiv.fderiv]
  exact biLipschitz_deriv_bounds hderiv
    (fun y => (svf_flow_biLipschitz hv hΦ y x).1)
    (fun y => (svf_flow_biLipschitz hv hΦ y x).2) w

/-! ### Section 2: Discrete Explicit-Euler & Scaling-and-Squaring Non-Folding Threshold -/

/-- Single explicit-Euler step `x ↦ x + h • v x`. -/
def eulerStep (v : E3 → E3) (h : ℝ) (x : E3) : E3 :=
  x + h • v x

/-- `N`-step explicit-Euler time-1 SVF integrator `(I + (1 / N) • v)^[N]`. -/
def eulerSVF (v : E3 → E3) (N : ℕ) : E3 → E3 :=
  (eulerStep v (1 / (N : ℝ)))^[N]

/-- Scaling-and-squaring SVF integrator with `2^K` steps. -/
def scalingSquaringSVF (v : E3 → E3) (K : ℕ) : E3 → E3 :=
  eulerSVF v (2 ^ K)

/-- Scaling-and-squaring doubles the iteration count by self-composition. -/
theorem scalingSquaringSVF_succ (v : E3 → E3) (K : ℕ) (x : E3) :
    scalingSquaringSVF v (K + 1) x =
      (eulerStep v (1 / ((2 ^ (K + 1) : ℕ) : ℝ)))^[2 ^ K]
        ((eulerStep v (1 / ((2 ^ (K + 1) : ℕ) : ℝ)))^[2 ^ K] x) := by
  unfold scalingSquaringSVF eulerSVF
  rw [pow_succ, mul_two, Function.iterate_add_apply]

/-- Single explicit-Euler step satisfies two-sided Lipschitz bounds `(1 ± h L)`. -/
theorem eulerStep_biLipschitz {v : E3 → E3} {L : ℝ≥0} {h : ℝ}
    (hv : LipschitzWith L v) (hh : 0 ≤ h) (x y : E3) :
    (1 - h * (L : ℝ)) * ‖x - y‖ ≤ ‖eulerStep v h x - eulerStep v h y‖ ∧
      ‖eulerStep v h x - eulerStep v h y‖ ≤ (1 + h * (L : ℝ)) * ‖x - y‖ := by
  have hdiff : eulerStep v h x - eulerStep v h y = (x - y) + h • (v x - v y) := by
    unfold eulerStep
    rw [smul_sub]
    abel
  have hvxy : ‖v x - v y‖ ≤ (L : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hv.dist_le_mul x y
  have hsmul : ‖h • (v x - v y)‖ ≤ h * (L : ℝ) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg hh, mul_assoc]
    exact mul_le_mul_of_nonneg_left hvxy hh
  constructor
  · have htri : ‖x - y‖ ≤ ‖eulerStep v h x - eulerStep v h y‖ + ‖h • (v x - v y)‖ := by
      have hre : x - y = (eulerStep v h x - eulerStep v h y) - h • (v x - v y) := by
        rw [hdiff]; abel
      calc ‖x - y‖ = ‖(eulerStep v h x - eulerStep v h y) - h • (v x - v y)‖ := by rw [hre]
        _ ≤ ‖eulerStep v h x - eulerStep v h y‖ + ‖h • (v x - v y)‖ := norm_sub_le _ _
    rw [sub_mul, one_mul]
    linarith
  · calc ‖eulerStep v h x - eulerStep v h y‖
        = ‖(x - y) + h • (v x - v y)‖ := by rw [hdiff]
      _ ≤ ‖x - y‖ + ‖h • (v x - v y)‖ := norm_add_le _ _
      _ ≤ ‖x - y‖ + h * (L : ℝ) * ‖x - y‖ := by linarith
      _ = (1 + h * (L : ℝ)) * ‖x - y‖ := by ring

/-- Single explicit-Euler step is globally bijective whenever `h * L < 1`, by Banach
contraction on `x ↦ y - h • v x`. -/
theorem eulerStep_bijective {v : E3 → E3} {L : ℝ≥0} {h : ℝ}
    (hv : LipschitzWith L v) (hh : 0 ≤ h) (hhL : h * (L : ℝ) < 1) :
    Function.Bijective (eulerStep v h) := by
  constructor
  · intro x y hxy
    have hlo := (eulerStep_biLipschitz hv hh x y).1
    rw [hxy, sub_self, norm_zero] at hlo
    have hpos : 0 < 1 - h * (L : ℝ) := by linarith
    have hnorm : ‖x - y‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · intro y
    let K : ℝ≥0 := ⟨h * (L : ℝ), mul_nonneg hh L.2⟩
    let T : E3 → E3 := fun x => y - h • v x
    have hKlt : K < 1 := show h * (L : ℝ) < 1 from hhL
    have hLip : LipschitzWith K T := by
      refine LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : T x₁ - T x₂ = -(h • (v x₁ - v x₂)) := by
        dsimp only [T]
        rw [smul_sub]
        abel
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hh]
      have hv12 : ‖v x₁ - v x₂‖ ≤ (L : ℝ) * ‖x₁ - x₂‖ := by
        simpa only [dist_eq_norm] using hv.dist_le_mul x₁ x₂
      calc h * ‖v x₁ - v x₂‖ ≤ h * ((L : ℝ) * ‖x₁ - x₂‖) :=
            mul_le_mul_of_nonneg_left hv12 hh
        _ = (K : ℝ) * ‖x₁ - x₂‖ := by
            change h * ((L : ℝ) * ‖x₁ - x₂‖) = (h * (L : ℝ)) * ‖x₁ - x₂‖
            ring
    have hT : ContractingWith K T := ⟨hKlt, hLip⟩
    refine ⟨ContractingWith.fixedPoint T hT, ?_⟩
    have hfix : T (ContractingWith.fixedPoint T hT) = ContractingWith.fixedPoint T hT :=
      ContractingWith.fixedPoint_isFixedPt hT
    unfold eulerStep
    have hfix' : y - h • v (ContractingWith.fixedPoint T hT) =
        ContractingWith.fixedPoint T hT := hfix
    exact eq_sub_iff_add_eq.mp hfix'.symm

private lemma eulerStep_iterate_biLipschitz {v : E3 → E3} {L : ℝ≥0} {h : ℝ}
    (hv : LipschitzWith L v) (hh : 0 ≤ h) (hhL : h * (L : ℝ) < 1) :
    ∀ k : ℕ, Function.Bijective ((eulerStep v h)^[k]) ∧
      ∀ x y : E3,
        (1 - h * (L : ℝ)) ^ k * ‖x - y‖ ≤
          ‖(eulerStep v h)^[k] x - (eulerStep v h)^[k] y‖ ∧
        ‖(eulerStep v h)^[k] x - (eulerStep v h)^[k] y‖ ≤
          (1 + h * (L : ℝ)) ^ k * ‖x - y‖ := by
  intro k
  induction k with
  | zero =>
    refine ⟨Function.bijective_id, fun x y => ?_⟩
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, le_refl, and_self]
  | succ k ih =>
    obtain ⟨hbij_k, hbounds_k⟩ := ih
    have hbij_1 := eulerStep_bijective hv hh hhL
    refine ⟨?_, fun x y => ?_⟩
    · rw [Function.iterate_succ]
      exact hbij_k.comp hbij_1
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      obtain ⟨hlo_1, hhi_1⟩ :=
        eulerStep_biLipschitz hv hh ((eulerStep v h)^[k] x) ((eulerStep v h)^[k] y)
      obtain ⟨hlo_k, hhi_k⟩ := hbounds_k x y
      have h1sub : 0 ≤ 1 - h * (L : ℝ) := by linarith
      have h1add : 0 ≤ 1 + h * (L : ℝ) := by positivity
      constructor
      · calc (1 - h * (L : ℝ)) ^ (k + 1) * ‖x - y‖
            = (1 - h * (L : ℝ)) * ((1 - h * (L : ℝ)) ^ k * ‖x - y‖) := by rw [pow_succ']; ring
          _ ≤ (1 - h * (L : ℝ)) * ‖(eulerStep v h)^[k] x - (eulerStep v h)^[k] y‖ :=
              mul_le_mul_of_nonneg_left hlo_k h1sub
          _ ≤ ‖eulerStep v h ((eulerStep v h)^[k] x) - eulerStep v h ((eulerStep v h)^[k] y)‖ :=
              hlo_1
      · calc ‖eulerStep v h ((eulerStep v h)^[k] x) - eulerStep v h ((eulerStep v h)^[k] y)‖
            ≤ (1 + h * (L : ℝ)) * ‖(eulerStep v h)^[k] x - (eulerStep v h)^[k] y‖ := hhi_1
          _ ≤ (1 + h * (L : ℝ)) * ((1 + h * (L : ℝ)) ^ k * ‖x - y‖) :=
              mul_le_mul_of_nonneg_left hhi_k h1add
          _ = (1 + h * (L : ℝ)) ^ (k + 1) * ‖x - y‖ := by rw [pow_succ']; ring

/-- **Discrete Explicit-Euler SVF Non-Folding Criterion.** Whenever the step count satisfies
`N > L`, the `N`-step explicit-Euler integrator `eulerSVF v N` is globally bijective and
bi-Lipschitz with constants `(1 - L / N)^N` and `(1 + L / N)^N`. -/
theorem discrete_euler_svf_biLipschitz {v : E3 → E3} {L : ℝ≥0} {N : ℕ}
    (hv : LipschitzWith L v) (hN : 0 < N) (hLN : (L : ℝ) < (N : ℝ)) :
    Function.Bijective (eulerSVF v N) ∧
      ∀ x y : E3,
        (1 - (L : ℝ) / (N : ℝ)) ^ N * ‖x - y‖ ≤ ‖eulerSVF v N x - eulerSVF v N y‖ ∧
          ‖eulerSVF v N x - eulerSVF v N y‖ ≤ (1 + (L : ℝ) / (N : ℝ)) ^ N * ‖x - y‖ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh : 0 ≤ 1 / (N : ℝ) := by positivity
  have hmul : 1 / (N : ℝ) * (L : ℝ) = (L : ℝ) / (N : ℝ) := one_div_mul_eq_div (N : ℝ) (L : ℝ)
  have hhL : 1 / (N : ℝ) * (L : ℝ) < 1 := by
    rw [hmul, div_lt_one hNpos]
    exact hLN
  have hres := eulerStep_iterate_biLipschitz hv hh hhL N
  rw [hmul] at hres
  exact hres

private lemma svf_euler_local_error {v : E3 → E3} {Φ : ℝ → E3 → E3} {L : ℝ≥0} {M : ℝ}
    (hv : LipschitzWith L v) (hM : ∀ z : E3, ‖v z‖ ≤ M) (hΦ : IsSVFFlow v Φ)
    (x : E3) {t h : ℝ} (ht0 : 0 ≤ t) (hh : 0 ≤ h) (hth : t + h ≤ 1) :
    ‖Φ (t + h) x - (Φ t x + h • v (Φ t x))‖ ≤ (L : ℝ) * M * h ^ 2 / 2 := by
  have hsub : Icc t (t + h) ⊆ Icc (-1 : ℝ) 1 := fun s hs =>
    ⟨by linarith [ht0, hs.1], by linarith [hs.2, hth]⟩
  have hΦ_deriv : ∀ s ∈ Icc t (t + h), HasDerivAt (fun u => Φ u x) (v (Φ s x)) s :=
    fun s hs => hΦ.hasDerivAt x s (hsub hs)
  have hΦ_lip : ∀ s ∈ Icc t (t + h), ‖Φ s x - Φ t x‖ ≤ M * (s - t) := by
    intro s hs
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hΦ_deriv u hu).hasDerivWithinAt)
      (fun u _ => hM (Φ u x)) (convex_Icc t (t + h))
      (left_mem_Icc.mpr (by linarith)) hs
    rwa [Real.norm_of_nonneg (sub_nonneg.mpr hs.1)] at hmvt
  let r : ℝ → E3 := fun s => Φ s x - (Φ t x + (s - t) • v (Φ t x))
  have hr_deriv : ∀ s ∈ uIcc t (t + h), HasDerivAt r (v (Φ s x) - v (Φ t x)) s := by
    intro s hs
    rw [uIcc_of_le (by linarith)] at hs
    have hlin : HasDerivAt (fun u : ℝ => Φ t x + (u - t) • v (Φ t x)) (v (Φ t x)) s := by
      have h0 : HasDerivAt (fun u : ℝ => Φ t x + (u - t) • v (Φ t x)) ((1 : ℝ) • v (Φ t x)) s :=
        (((hasDerivAt_id s).sub_const t).smul_const (v (Φ t x))).const_add (Φ t x)
      rwa [one_smul] at h0
    exact (hΦ_deriv s hs).sub hlin
  have hΦ_cont : ContinuousOn (fun s => Φ s x) (Icc t (t + h)) :=
    HasDerivAt.continuousOn hΦ_deriv
  have hint_f : IntervalIntegrable (fun s => v (Φ s x) - v (Φ t x)) MeasureTheory.volume t
      (t + h) :=
    ((hv.continuous.comp_continuousOn hΦ_cont).sub continuousOn_const).intervalIntegrable_of_Icc
      (by linarith)
  have hftc : ∫ s in t..(t + h), (v (Φ s x) - v (Φ t x)) =
      Φ (t + h) x - (Φ t x + h • v (Φ t x)) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hr_deriv hint_f
    rw [h]
    dsimp only [r]
    simp only [add_sub_cancel_left, sub_self, zero_smul, add_zero, sub_zero]
  have hint_g : IntervalIntegrable (fun s => (L : ℝ) * M * (s - t)) MeasureTheory.volume t
      (t + h) := by
    have hcont : Continuous fun s : ℝ => (L : ℝ) * M * (s - t) :=
      continuous_const.mul (continuous_id.sub continuous_const)
    exact hcont.continuousOn.intervalIntegrable_of_Icc (by linarith)
  have hbound : ‖∫ s in t..(t + h), (v (Φ s x) - v (Φ t x))‖ ≤
      ∫ s in t..(t + h), (L : ℝ) * M * (s - t) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Eventually.of_forall fun s hs => ?_) hint_g
    have hsIcc : s ∈ Icc t (t + h) := ⟨hs.1.le, hs.2⟩
    calc ‖v (Φ s x) - v (Φ t x)‖ ≤ (L : ℝ) * ‖Φ s x - Φ t x‖ := by
          simpa only [dist_eq_norm] using hv.dist_le_mul (Φ s x) (Φ t x)
      _ ≤ (L : ℝ) * (M * (s - t)) := mul_le_mul_of_nonneg_left (hΦ_lip s hsIcc) L.2
      _ = (L : ℝ) * M * (s - t) := by ring
  have hG_deriv : ∀ s ∈ uIcc t (t + h),
      HasDerivAt (fun u => (L : ℝ) * M * (((u - t) * (u - t)) / 2))
        ((L : ℝ) * M * (s - t)) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ => u - t) 1 s := (hasDerivAt_id s).sub_const t
    have h2 := ((h1.mul h1).div_const 2).const_mul ((L : ℝ) * M)
    have heq : (L : ℝ) * M * ((1 * (s - t) + (s - t) * 1) / 2) = (L : ℝ) * M * (s - t) := by ring
    rwa [heq] at h2
  have hval : ∫ s in t..(t + h), (L : ℝ) * M * (s - t) = (L : ℝ) * M * h ^ 2 / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint_g]
    ring
  rw [← hftc]
  exact hbound.trans_eq hval

/-- **Explicit-Euler Global Discretization Error.** For an `L`-Lipschitz SVF with `‖v‖ ≤ M`,
`N`-step explicit Euler approximates the continuous time-1 flow within `(L M / (2 N)) e^L`. -/
theorem euler_svf_error_le {v : E3 → E3} {Φ : ℝ → E3 → E3} {L : ℝ≥0} {M : ℝ} {N : ℕ}
    (hv : LipschitzWith L v) (hM : ∀ z : E3, ‖v z‖ ≤ M) (hΦ : IsSVFFlow v Φ)
    (hN : 0 < N) (x : E3) :
    ‖eulerSVF v N x - Φ 1 x‖ ≤ ((L : ℝ) * M / (2 * (N : ℝ))) * Real.exp (L : ℝ) := by
  have hM0 : 0 ≤ M := (norm_nonneg (v 0)).trans (hM 0)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let h : ℝ := 1 / (N : ℝ)
  have hh0 : 0 ≤ h := by positivity
  let err : ℕ → ℝ := fun k => ‖(eulerStep v h)^[k] x - Φ ((k : ℝ) * h) x‖
  let u : ℕ → ℝ := fun k => if k ≤ N then err k else 0
  let c : ℕ → ℝ := fun _ => (L : ℝ) * h
  let b : ℕ → ℝ := fun _ => (L : ℝ) * M * h ^ 2 / 2
  have hu_step : ∀ k ≥ 0, u (k + 1) ≤ (1 + c k) * u k + b k := by
    intro k _
    by_cases hk : k < N
    · have hkle : k ≤ N := hk.le
      have hk1le : k + 1 ≤ N := Nat.succ_le_iff.mpr hk
      dsimp only [u]
      rw [ite_eq_left hk1le, ite_eq_left hkle]
      dsimp only [c, b, err]
      have hth : (k : ℝ) * h + h ≤ 1 := by
        have hcast : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk1le
        have hmul : ((k + 1 : ℕ) : ℝ) * h ≤ (N : ℝ) * h :=
          mul_le_mul_of_nonneg_right hcast hh0
        have hNh : (N : ℝ) * h = 1 := mul_one_div_cancel hNpos.ne'
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hmul
        linarith
      have hloc : ‖Φ ((k : ℝ) * h + h) x - eulerStep v h (Φ ((k : ℝ) * h) x)‖ ≤
          (L : ℝ) * M * h ^ 2 / 2 :=
        svf_euler_local_error hv hM hΦ x (mul_nonneg (Nat.cast_nonneg k) hh0) hh0 hth
      have hlip := (eulerStep_biLipschitz hv hh0 ((eulerStep v h)^[k] x) (Φ ((k : ℝ) * h) x)).2
      rw [Function.iterate_succ_apply']
      have htime : ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      rw [htime]
      have hsplit : eulerStep v h ((eulerStep v h)^[k] x) - Φ ((k : ℝ) * h + h) x =
          (eulerStep v h ((eulerStep v h)^[k] x) - eulerStep v h (Φ ((k : ℝ) * h) x)) -
            (Φ ((k : ℝ) * h + h) x - eulerStep v h (Φ ((k : ℝ) * h) x)) := by abel
      calc ‖eulerStep v h ((eulerStep v h)^[k] x) - Φ ((k : ℝ) * h + h) x‖
          ≤ ‖eulerStep v h ((eulerStep v h)^[k] x) - eulerStep v h (Φ ((k : ℝ) * h) x)‖ +
              ‖Φ ((k : ℝ) * h + h) x - eulerStep v h (Φ ((k : ℝ) * h) x)‖ := by
            rw [hsplit]; exact norm_sub_le _ _
        _ ≤ (1 + h * (L : ℝ)) * ‖(eulerStep v h)^[k] x - Φ ((k : ℝ) * h) x‖ +
              (L : ℝ) * M * h ^ 2 / 2 := by linarith
        _ = (1 + (L : ℝ) * h) * ‖(eulerStep v h)^[k] x - Φ ((k : ℝ) * h) x‖ +
              (L : ℝ) * M * h ^ 2 / 2 := by ring
    · have hnot : ¬ k + 1 ≤ N := by omega
      have hu0 : 0 ≤ u k := by
        dsimp only [u]
        split_ifs
        · exact norm_nonneg _
        · exact le_rfl
      have hc0 : 0 ≤ 1 + c k := by dsimp only [c]; positivity
      have hb0 : 0 ≤ b k := by dsimp only [b]; positivity
      dsimp only [u]
      rw [ite_eq_right hnot]
      exact add_nonneg (mul_nonneg hc0 hu0) hb0
  have hu0 : u 0 = 0 := by
    dsimp only [u]
    rw [ite_eq_left (Nat.zero_le N)]
    dsimp only [err]
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, hΦ.init, sub_self, norm_zero]
  have hgr := discrete_gronwall (u := u) (c := c) (b := b) (n₀ := 0)
    (by rw [hu0]) hu_step (fun _ _ => by dsimp only [c]; positivity)
    (fun _ _ => by dsimp only [b]; positivity) (Nat.zero_le N)
  have huN : u N = ‖eulerSVF v N x - Φ 1 x‖ := by
    have hNh : (N : ℝ) * h = 1 := mul_one_div_cancel hNpos.ne'
    dsimp only [u]
    rw [ite_eq_left le_rfl]
    dsimp only [err]
    rw [hNh]
    rfl
  rw [huN, hu0, zero_add] at hgr
  simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul, b, c] at hgr
  have hfactor : (N : ℝ) * ((L : ℝ) * M * h ^ 2 / 2) = (L : ℝ) * M / (2 * (N : ℝ)) := by
    dsimp only [h]
    have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    field_simp
  have hexp : (N : ℝ) * ((L : ℝ) * h) = (L : ℝ) := by
    dsimp only [h]
    have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    field_simp
  rwa [hfactor, hexp] at hgr

/-- **Sharpness Witness at `N = L`.** For every integer `N ≥ 1`, the `N`-Lipschitz linear
contraction field `v(x) = -N • x` collapses all of `ℝ³` to `0` under `N`-step explicit Euler,
showing the non-folding threshold `N > L` is sharp. -/
theorem euler_svf_folds_at_N_eq_L {N : ℕ} (hN : 0 < N) :
    let v : E3 → E3 := fun x => -((N : ℝ) • x)
    LipschitzWith (N : ℝ≥0) v ∧
      (∀ x : E3, eulerSVF v N x = 0) ∧
      ¬ Function.Injective (eulerSVF v N) := by
  intro v
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hLip : LipschitzWith (N : ℝ≥0) v := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : v x - v y = -((N : ℝ) • (x - y)) := by
      dsimp only [v]
      rw [smul_sub]
      abel
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg N)]
    simp only [NNReal.coe_natCast, le_rfl]
  have hstep : ∀ x : E3, eulerStep v (1 / (N : ℝ)) x = 0 := by
    intro x
    unfold eulerStep
    dsimp only [v]
    rw [smul_neg, smul_smul, one_div_mul_cancel hNpos.ne', one_smul, add_neg_cancel]
  have hzero : ∀ x : E3, eulerSVF v N x = 0 := by
    intro x
    unfold eulerSVF
    cases N with
    | zero => omega
    | succ m =>
      rw [Function.iterate_succ_apply, hstep x]
      exact (Function.IsFixedPt.iterate (hstep 0) m).eq
  refine ⟨hLip, hzero, fun hinj => ?_⟩
  have hEq : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = 0 :=
    hinj ((hzero _).trans (hzero 0).symm)
  have h0 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = (0 : E3) 0 :=
    congrArg (fun z => z 0) hEq
  rw [PiLp.single_apply, ite_eq_left rfl, PiLp.zero_apply] at h0
  exact one_ne_zero h0

/-! ### Section 3: Anisotropic Tangential Metric Distortion & Free Normal Compression -/

/-- Pullback `2 × 2` tangential Gram matrix `G_tan(i, j) = ⟪J (b i), J (b j)⟫` for `i, j : Fin 2`
in an adapted orthonormal frame `b` (`b 0, b 1` tangential, `b 2` normal). -/
def tangentialGram (b : OrthonormalBasis (Fin 3) ℝ E3) (J : E3 →L[ℝ] E3) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => inner ℝ (J (b i.castSucc)) (J (b j.castSucc))

/-- Squared Frobenius tangential metric distortion `‖G_tan - I₂‖_F²`. -/
def tangentialDistortionSq (b : OrthonormalBasis (Fin 3) ℝ E3) (J : E3 →L[ℝ] E3) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    (tangentialGram b J i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) ^ 2

/-- Image of the sheet tangent plane `span {J (b 0), J (b 1)}`. -/
def tangentialImage (b : OrthonormalBasis (Fin 3) ℝ E3) (J : E3 →L[ℝ] E3) : Submodule ℝ E3 :=
  Submodule.span ℝ {J (b 0), J (b 1)}

/-- Transverse normal stretch `λ_n⊥ = dist(J (b 2), span {J (b 0), J (b 1)})`. -/
def normalStretch (b : OrthonormalBasis (Fin 3) ℝ E3) (J : E3 →L[ℝ] E3) : ℝ :=
  Metric.infDist (J (b 2)) (tangentialImage b J : Set E3)

/-- Tangential-normal shear norm `σ = √(⟪J (b 0), J (b 2)⟫² + ⟪J (b 1), J (b 2)⟫²)`. -/
def tangentialNormalShear (b : OrthonormalBasis (Fin 3) ℝ E3) (J : E3 →L[ℝ] E3) : ℝ :=
  Real.sqrt (inner ℝ (J (b 0)) (J (b 2)) ^ 2 + inner ℝ (J (b 1)) (J (b 2)) ^ 2)

private lemma tangentialDistortionSq_eq (b : OrthonormalBasis (Fin 3) ℝ E3) (J : E3 →L[ℝ] E3) :
    tangentialDistortionSq b J =
      (inner ℝ (J (b 0)) (J (b 0)) - 1) ^ 2 +
        2 * inner ℝ (J (b 0)) (J (b 1)) ^ 2 +
        (inner ℝ (J (b 1)) (J (b 1)) - 1) ^ 2 := by
  unfold tangentialDistortionSq tangentialGram
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have h0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
  have h1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Matrix.of_apply, Matrix.one_apply, h0, h1, ↓reduceIte, ite_eq_right h01,
    ite_eq_right h10, sub_zero]
  rw [real_inner_comm (J (b 1)) (J (b 0))]
  ring

private lemma tangentialDistortionSq_nonneg (b : OrthonormalBasis (Fin 3) ℝ E3)
    (J : E3 →L[ℝ] E3) : 0 ≤ tangentialDistortionSq b J := by
  rw [tangentialDistortionSq_eq]
  positivity

private lemma basis_expand_fin3 (b : OrthonormalBasis (Fin 3) ℝ E3) (v : E3) :
    v = inner ℝ (b 0) v • b 0 + inner ℝ (b 1) v • b 1 + inner ℝ (b 2) v • b 2 := by
  have h := (b.sum_repr' v).symm
  rw [Fin.sum_univ_three] at h
  exact h

private lemma norm_sq_tangential_comb (b : OrthonormalBasis (Fin 3) ℝ E3) (c₀ c₁ : ℝ) :
    ‖c₀ • b 0 + c₁ • b 1‖ ^ 2 = c₀ ^ 2 + c₁ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, b.orthonormal.1 0, b.orthonormal.1 1,
    real_inner_smul_left, real_inner_smul_right,
    b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)]
  ring

private lemma inner_b2_tangential_comb (b : OrthonormalBasis (Fin 3) ℝ E3) (c₀ c₁ : ℝ) :
    inner ℝ (b 2) (c₀ • b 0 + c₁ • b 1) = 0 := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0),
    b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 1)]
  ring

private lemma norm_sq_apply_tangential_comb (b : OrthonormalBasis (Fin 3) ℝ E3)
    (J : E3 →L[ℝ] E3) (c₀ c₁ : ℝ) :
    ‖J (c₀ • b 0 + c₁ • b 1)‖ ^ 2 =
      inner ℝ (J (b 0)) (J (b 0)) * c₀ ^ 2 +
        2 * inner ℝ (J (b 0)) (J (b 1)) * c₀ * c₁ +
        inner ℝ (J (b 1)) (J (b 1)) * c₁ ^ 2 := by
  rw [map_add, map_smul, map_smul, norm_add_sq_real, real_inner_smul_left,
    real_inner_smul_right, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  ring

/-- **Tangential Bi-Lipschitz Stability (Independent of Normal Compression).** If the tangential
metric distortion satisfies `‖G_tan - I₂‖_F ≤ ε` with `0 ≤ ε ≤ 1`, then every tangent vector `u`
(`⟪b 2, u⟫ = 0`) satisfies `√(1 - ε) ‖u‖ ≤ ‖J u‖ ≤ √(1 + ε) ‖u‖`. -/
theorem tangential_biLipschitz_of_distortion
    (b : OrthonormalBasis (Fin 3) ℝ E3) (J : E3 →L[ℝ] E3) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hdist : tangentialDistortionSq b J ≤ ε ^ 2)
    {u : E3} (hu : inner ℝ (b 2) u = 0) :
    Real.sqrt (1 - ε) * ‖u‖ ≤ ‖J u‖ ∧ ‖J u‖ ≤ Real.sqrt (1 + ε) * ‖u‖ := by
  set c₀ := inner ℝ (b 0) u
  set c₁ := inner ℝ (b 1) u
  have hu_eq : u = c₀ • b 0 + c₁ • b 1 := by
    have h := basis_expand_fin3 b u
    rw [hu, zero_smul, add_zero] at h
    exact h
  have hu_sq : ‖u‖ ^ 2 = c₀ ^ 2 + c₁ ^ 2 := by
    rw [hu_eq]
    exact norm_sq_tangential_comb b c₀ c₁
  set g₀₀ := inner ℝ (J (b 0)) (J (b 0))
  set g₀₁ := inner ℝ (J (b 0)) (J (b 1))
  set g₁₁ := inner ℝ (J (b 1)) (J (b 1))
  have hJu_sq : ‖J u‖ ^ 2 = g₀₀ * c₀ ^ 2 + 2 * g₀₁ * c₀ * c₁ + g₁₁ * c₁ ^ 2 := by
    rw [hu_eq]
    exact norm_sq_apply_tangential_comb b J c₀ c₁
  set d₀ := g₀₀ - 1
  set d₁ := g₁₁ - 1
  set d₂ := g₀₁
  have hd_le : d₀ ^ 2 + 2 * d₂ ^ 2 + d₁ ^ 2 ≤ ε ^ 2 := by
    rwa [tangentialDistortionSq_eq] at hdist
  have hcs : (‖J u‖ ^ 2 - ‖u‖ ^ 2) ^ 2 ≤ (ε * ‖u‖ ^ 2) ^ 2 := by
    have hpoly :
        (d₀ ^ 2 + 2 * d₂ ^ 2 + d₁ ^ 2) * (c₀ ^ 2 + c₁ ^ 2) ^ 2 -
          (d₀ * c₀ ^ 2 + 2 * d₂ * c₀ * c₁ + d₁ * c₁ ^ 2) ^ 2 =
        2 * (d₀ * c₀ * c₁ - d₂ * c₀ ^ 2) ^ 2 +
          (d₀ * c₁ ^ 2 - d₁ * c₀ ^ 2) ^ 2 +
          2 * (d₂ * c₁ ^ 2 - d₁ * c₀ * c₁) ^ 2 := by ring
    have hdiff : ‖J u‖ ^ 2 - ‖u‖ ^ 2 = d₀ * c₀ ^ 2 + 2 * d₂ * c₀ * c₁ + d₁ * c₁ ^ 2 := by
      rw [hJu_sq, hu_sq]; dsimp only [d₀, d₁, d₂]; ring
    rw [hdiff, hu_sq]
    nlinarith [sq_nonneg (d₀ * c₀ * c₁ - d₂ * c₀ ^ 2),
      sq_nonneg (d₀ * c₁ ^ 2 - d₁ * c₀ ^ 2),
      sq_nonneg (d₂ * c₁ ^ 2 - d₁ * c₀ * c₁),
      sq_nonneg (c₀ ^ 2 + c₁ ^ 2)]
  have habs : |‖J u‖ ^ 2 - ‖u‖ ^ 2| ≤ ε * ‖u‖ ^ 2 := by
    rw [← abs_of_nonneg (mul_nonneg hε0 (sq_nonneg ‖u‖))]
    exact sq_le_sq.mp hcs
  obtain ⟨hlo_sq, hhi_sq⟩ := abs_le.mp habs
  constructor
  · calc Real.sqrt (1 - ε) * ‖u‖
        = Real.sqrt (1 - ε) * Real.sqrt (‖u‖ ^ 2) := by rw [Real.sqrt_sq (norm_nonneg u)]
      _ = Real.sqrt ((1 - ε) * ‖u‖ ^ 2) := (Real.sqrt_mul (by linarith) _).symm
      _ ≤ Real.sqrt (‖J u‖ ^ 2) := Real.sqrt_le_sqrt (by rw [sub_mul, one_mul]; linarith)
      _ = ‖J u‖ := Real.sqrt_sq (norm_nonneg (J u))
  · calc ‖J u‖ = Real.sqrt (‖J u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg (J u))).symm
      _ ≤ Real.sqrt ((1 + ε) * ‖u‖ ^ 2) := Real.sqrt_le_sqrt (by rw [add_mul, one_mul]; linarith)
      _ = Real.sqrt (1 + ε) * Real.sqrt (‖u‖ ^ 2) := Real.sqrt_mul (by linarith) _
      _ = Real.sqrt (1 + ε) * ‖u‖ := by rw [Real.sqrt_sq (norm_nonneg u)]

/-- **Exact Schur-Complement Jacobian Determinant Factorization.** In any adapted orthonormal
frame `b`, the 3D Jacobian determinant satisfies `|det J| = √(det G_tan) * λ_n⊥`. -/
theorem abs_det_eq_sqrt_det_tangentialGram_mul_normalStretch
    (b : OrthonormalBasis (Fin 3) ℝ E3) (J : E3 →L[ℝ] E3) :
    |J.det| = Real.sqrt (tangentialGram b J).det * normalStretch b J := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix b.toBasis b.toBasis J.toLinearMap
  have hMdet : M.det = J.det := LinearMap.det_toMatrix b.toBasis J.toLinearMap
  let G : Matrix (Fin 3) (Fin 3) ℝ := M.transpose * M
  have hdet_sq : J.det ^ 2 = G.det := by
    rw [← hMdet, Matrix.det_mul, Matrix.det_transpose, sq]
  have hG_entry : ∀ i j : Fin 3, G i j = inner ℝ (J (b i)) (J (b j)) := by
    intro i j
    dsimp only [G]
    rw [Matrix.mul_apply]
    have hterm : ∀ k : Fin 3, M.transpose i k * M k j =
        inner ℝ (J (b i)) (b k) * inner ℝ (b k) (J (b j)) := by
      intro k
      dsimp only [M]
      rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
        b.coe_toBasis_repr_apply, b.coe_toBasis_repr_apply, b.coe_toBasis,
        ContinuousLinearMap.coe_coe, b.repr_apply_apply, b.repr_apply_apply,
        real_inner_comm (b k) (J (b i))]
    simp_rw [hterm]
    exact b.sum_inner_mul_inner (J (b i)) (J (b j))
  let W := tangentialImage b J
  let p := W.starProjection (J (b 2))
  let nPerp := J (b 2) - p
  obtain ⟨α, β, hp_eq⟩ := Submodule.mem_span_pair.mp (W.starProjection_apply_mem (J (b 2)))
  have hn_orth0 : inner ℝ nPerp (J (b 0)) = 0 :=
    W.starProjection_inner_eq_zero (J (b 2)) (J (b 0)) (Submodule.subset_span (Set.mem_insert _ _))
  have hn_orth1 : inner ℝ nPerp (J (b 1)) = 0 :=
    W.starProjection_inner_eq_zero (J (b 2)) (J (b 1))
      (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hn_norm : ‖nPerp‖ = normalStretch b J := by
    rw [normalStretch, ← W.dist_starProjection_eq_infDist (J (b 2)), dist_eq_norm]
  have hsplit : J (b 2) = p + nPerp := by dsimp only [nPerp]; abel
  set g₀₀ := inner ℝ (J (b 0)) (J (b 0))
  set g₀₁ := inner ℝ (J (b 0)) (J (b 1))
  set g₁₁ := inner ℝ (J (b 1)) (J (b 1))
  have hG00 : G 0 0 = g₀₀ := hG_entry 0 0
  have hG01 : G 0 1 = g₀₁ := hG_entry 0 1
  have hG10 : G 1 0 = g₀₁ := by rw [hG_entry 1 0, real_inner_comm]
  have hG11 : G 1 1 = g₁₁ := hG_entry 1 1
  have hG02 : G 0 2 = α * g₀₀ + β * g₀₁ := by
    rw [hG_entry 0 2, hsplit, inner_add_right, show p = α • J (b 0) + β • J (b 1) from hp_eq.symm,
      inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm nPerp (J (b 0)),
      hn_orth0, add_zero]
  have hG20 : G 2 0 = α * g₀₀ + β * g₀₁ := by
    rw [hG_entry 2 0, real_inner_comm, ← hG_entry 0 2, hG02]
  have hG12 : G 1 2 = α * g₀₁ + β * g₁₁ := by
    rw [hG_entry 1 2, hsplit, inner_add_right, show p = α • J (b 0) + β • J (b 1) from hp_eq.symm,
      inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm nPerp (J (b 1)),
      hn_orth1, add_zero, real_inner_comm (J (b 0)) (J (b 1))]
  have hG21 : G 2 1 = α * g₀₁ + β * g₁₁ := by
    rw [hG_entry 2 1, real_inner_comm, ← hG_entry 1 2, hG12]
  have hp_inner : inner ℝ p p = α * (α * g₀₀ + β * g₀₁) + β * (α * g₀₁ + β * g₁₁) := by
    rw [show p = α • J (b 0) + β • J (b 1) from hp_eq.symm, real_inner_add_add_self]
    simp only [real_inner_smul_left, real_inner_smul_right]
    dsimp only [g₀₀, g₀₁, g₁₁]
    ring
  have hG22 : G 2 2 = α * (α * g₀₀ + β * g₀₁) + β * (α * g₀₁ + β * g₁₁) + ‖nPerp‖ ^ 2 := by
    have horth_p : inner ℝ nPerp p = 0 :=
      W.starProjection_inner_eq_zero (J (b 2)) p (W.starProjection_apply_mem _)
    rw [hG_entry 2 2, hsplit, real_inner_add_add_self, real_inner_comm nPerp p, horth_p,
      hp_inner, real_inner_self_eq_norm_sq]
    ring
  have h0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
  have h1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
  have hGram_det : (tangentialGram b J).det = g₀₀ * g₁₁ - g₀₁ ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [tangentialGram, Matrix.of_apply, h0, h1]
    rw [real_inner_comm (J (b 0)) (J (b 1))]
    dsimp only [g₀₀, g₀₁, g₁₁]
    ring
  have hGdet : G.det = (tangentialGram b J).det * normalStretch b J ^ 2 := by
    rw [Matrix.det_fin_three, hGram_det, hG00, hG01, hG10, hG11, hG02, hG20, hG12, hG21, hG22,
      hn_norm]
    ring
  have hGram_nonneg : 0 ≤ (tangentialGram b J).det := by
    rw [hGram_det]
    have hcs := real_inner_mul_inner_self_le (J (b 0)) (J (b 1))
    rw [← sq] at hcs
    dsimp only [g₀₀, g₀₁, g₁₁]
    linarith
  calc |J.det| = Real.sqrt (J.det ^ 2) := (Real.sqrt_sq_eq_abs J.det).symm
    _ = Real.sqrt ((tangentialGram b J).det * normalStretch b J ^ 2) := by rw [hdet_sq, hGdet]
    _ = Real.sqrt (tangentialGram b J).det * Real.sqrt (normalStretch b J ^ 2) :=
        Real.sqrt_mul hGram_nonneg _
    _ = Real.sqrt (tangentialGram b J).det * normalStretch b J := by
        have hn0 : 0 ≤ normalStretch b J := Metric.infDist_nonneg
        rw [Real.sqrt_sq hn0]

/-- Lower bound on the `2 × 2` tangential Gram determinant from Frobenius distortion `≤ ε`. -/
theorem det_tangentialGram_ge_of_distortion
    (b : OrthonormalBasis (Fin 3) ℝ E3) (J : E3 →L[ℝ] E3) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hdist : tangentialDistortionSq b J ≤ ε ^ 2) :
    (1 - ε) ^ 2 ≤ (tangentialGram b J).det := by
  set g₀₀ := inner ℝ (J (b 0)) (J (b 0))
  set g₀₁ := inner ℝ (J (b 0)) (J (b 1))
  set g₁₁ := inner ℝ (J (b 1)) (J (b 1))
  have hquad : ∀ c₀ c₁ : ℝ,
      (1 - ε) * (c₀ ^ 2 + c₁ ^ 2) ≤ g₀₀ * c₀ ^ 2 + 2 * g₀₁ * c₀ * c₁ + g₁₁ * c₁ ^ 2 := by
    intro c₀ c₁
    let u := c₀ • b 0 + c₁ • b 1
    have hlo := (tangential_biLipschitz_of_distortion b J hε0 hε1 hdist
      (inner_b2_tangential_comb b c₀ c₁)).1
    have hsq : (Real.sqrt (1 - ε) * ‖u‖) ^ 2 ≤ ‖J u‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hlo 2
    dsimp only [u] at hsq
    rw [mul_pow, Real.sq_sqrt (by linarith), norm_sq_tangential_comb,
      norm_sq_apply_tangential_comb] at hsq
    exact hsq
  set a := g₀₀ - (1 - ε)
  set c := g₁₁ - (1 - ε)
  have ha : 0 ≤ a := by
    have h := hquad 1 0
    have hl : (1 - ε) * ((1 : ℝ) ^ 2 + 0 ^ 2) = 1 - ε := by ring
    have hr : g₀₀ * (1 : ℝ) ^ 2 + 2 * g₀₁ * 1 * 0 + g₁₁ * 0 ^ 2 = g₀₀ := by ring
    rw [hl, hr] at h
    dsimp only [a]; linarith
  have hc : 0 ≤ c := by
    have h := hquad 0 1
    have hl : (1 - ε) * ((0 : ℝ) ^ 2 + 1 ^ 2) = 1 - ε := by ring
    have hr : g₀₀ * (0 : ℝ) ^ 2 + 2 * g₀₁ * 0 * 1 + g₁₁ * 1 ^ 2 = g₁₁ := by ring
    rw [hl, hr] at h
    dsimp only [c]; linarith
  have hminor : 0 ≤ a * c - g₀₁ ^ 2 := by
    rcases ha.eq_or_lt with ha0 | hapos
    · have hg0 : g₀₀ - 1 = -ε := by dsimp only [a] at ha0; linarith
      rw [tangentialDistortionSq_eq] at hdist
      have hdist' : (g₀₀ - 1) ^ 2 + 2 * g₀₁ ^ 2 + (g₁₁ - 1) ^ 2 ≤ ε ^ 2 := hdist
      have hsq : (g₀₀ - 1) ^ 2 = ε ^ 2 := by rw [hg0]; ring
      have hg01_sq : g₀₁ ^ 2 = 0 := by nlinarith [sq_nonneg g₀₁, sq_nonneg (g₁₁ - 1)]
      rw [← ha0, hg01_sq]
      linarith
    · have h := hquad g₀₁ (-a)
      have hid : g₀₀ * g₀₁ ^ 2 + 2 * g₀₁ * g₀₁ * (-a) + g₁₁ * (-a) ^ 2 -
          (1 - ε) * (g₀₁ ^ 2 + (-a) ^ 2) = a * (a * c - g₀₁ ^ 2) := by
        dsimp only [a, c]; ring
      nlinarith
  have h0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
  have h1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
  rw [Matrix.det_fin_two]
  simp only [tangentialGram, Matrix.of_apply, h0, h1]
  rw [real_inner_comm (J (b 1)) (J (b 0))]
  have hdet_id : g₀₀ * g₁₁ - g₀₁ * g₀₁ =
      (a * c - g₀₁ ^ 2) + (1 - ε) * (a + c) + (1 - ε) ^ 2 := by
    dsimp only [a, c]; ring
  have hg01_comm : inner ℝ (J (b 1)) (J (b 0)) = g₀₁ := real_inner_comm _ _
  rw [hg01_comm]
  change (1 - ε) ^ 2 ≤ g₀₀ * g₁₁ - g₀₁ * g₀₁
  rw [hdet_id]
  have h1ε : 0 ≤ 1 - ε := by linarith
  nlinarith

/-- Uniform determinant lower bound and non-vanishing for any `ε < 1` and any positive normal
stretch floor `lamMin > 0`. -/
theorem abs_det_ge_of_anisotropic_bounds
    (b : OrthonormalBasis (Fin 3) ℝ E3) (J : E3 →L[ℝ] E3) {ε lamMin : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hdist : tangentialDistortionSq b J ≤ ε ^ 2)
    (hlamPos : 0 < lamMin) (hlam : lamMin ≤ normalStretch b J) :
    0 < (1 - ε) * lamMin ∧ (1 - ε) * lamMin ≤ |J.det| ∧ J.det ≠ 0 := by
  have hpos : 0 < (1 - ε) * lamMin := mul_pos (by linarith) hlamPos
  have hdetG := det_tangentialGram_ge_of_distortion b J hε0 hε1.le hdist
  have hsqrt : 1 - ε ≤ Real.sqrt (tangentialGram b J).det := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - ε)]
    exact Real.sqrt_le_sqrt hdetG
  have hle : (1 - ε) * lamMin ≤ |J.det| := by
    rw [abs_det_eq_sqrt_det_tangentialGram_mul_normalStretch b J]
    exact mul_le_mul hsqrt hlam hlamPos.le (Real.sqrt_nonneg _)
  have hne : J.det ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hle
    linarith
  exact ⟨hpos, hle, hne⟩

private lemma norm_inv_bound_of_proj_bound
    (b : OrthonormalBasis (Fin 3) ℝ E3) (J : E3 →L[ℝ] E3) {ε lamMin B : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hdist : tangentialDistortionSq b J ≤ ε ^ 2)
    (hlamPos : 0 < lamMin) (hlam : lamMin ≤ normalStretch b J)
    (hB0 : 0 ≤ B)
    (hproj : ‖(tangentialImage b J).starProjection (J (b 2))‖ ≤ B) (v : E3) :
    ‖v‖ ≤ (1 / Real.sqrt (1 - ε) + (1 + B / Real.sqrt (1 - ε)) / lamMin) * ‖J v‖ := by
  set c₀ := inner ℝ (b 0) v
  set c₁ := inner ℝ (b 1) v
  set t := inner ℝ (b 2) v
  let u := c₀ • b 0 + c₁ • b 1
  have hv_eq : v = u + t • b 2 := basis_expand_fin3 b v
  have hv_tri : ‖v‖ ≤ ‖u‖ + |t| := by
    calc ‖v‖ = ‖u + t • b 2‖ := by rw [hv_eq]
      _ ≤ ‖u‖ + ‖t • b 2‖ := norm_add_le _ _
      _ = ‖u‖ + |t| := by rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 2, mul_one]
  let W := tangentialImage b J
  let p := W.starProjection (J (b 2))
  let nPerp := J (b 2) - p
  have hJu_mem : J u ∈ W := by
    dsimp only [u, W, tangentialImage]
    rw [map_add, map_smul, map_smul]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have htan_mem : J u + t • p ∈ W :=
    Submodule.add_mem _ hJu_mem (Submodule.smul_mem _ _ (W.starProjection_apply_mem _))
  have horth : inner ℝ (J u + t • p) (t • nPerp) = 0 := by
    rw [real_inner_smul_right, real_inner_comm, W.starProjection_inner_eq_zero _ _ htan_mem,
      mul_zero]
  have hJv_split : J v = (J u + t • p) + t • nPerp := by
    rw [hv_eq, map_add, map_smul]
    dsimp only [nPerp]
    rw [smul_sub]
    abel
  have hpyth : ‖J v‖ ^ 2 = ‖J u + t • p‖ ^ 2 + (|t| * normalStretch b J) ^ 2 := by
    rw [hJv_split, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs]
    have hn : ‖nPerp‖ = normalStretch b J := by
      rw [normalStretch, ← W.dist_starProjection_eq_infDist (J (b 2)), dist_eq_norm]
    rw [hn]
  have ht_mul : |t| * normalStretch b J ≤ ‖J v‖ := by
    have hsq : (|t| * normalStretch b J) ^ 2 ≤ ‖J v‖ ^ 2 := by linarith [sq_nonneg ‖J u + t • p‖]
    have habs := sq_le_sq.mp hsq
    have hn0 : 0 ≤ normalStretch b J := Metric.infDist_nonneg
    rwa [abs_of_nonneg (mul_nonneg (abs_nonneg t) hn0),
      abs_of_nonneg (norm_nonneg _)] at habs
  have ht_le : |t| ≤ ‖J v‖ / lamMin := by
    rw [le_div_iff₀ hlamPos]
    exact (mul_le_mul_of_nonneg_left hlam (abs_nonneg t)).trans ht_mul
  have htan_le : ‖J u + t • p‖ ≤ ‖J v‖ := by
    have hsq : ‖J u + t • p‖ ^ 2 ≤ ‖J v‖ ^ 2 := by
      linarith [sq_nonneg (|t| * normalStretch b J)]
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
  have hJu_le : ‖J u‖ ≤ ‖J v‖ + |t| * B := by
    have hre : J u = (J u + t • p) - t • p := by abel
    calc ‖J u‖ = ‖(J u + t • p) - t • p‖ := congrArg norm hre
      _ ≤ ‖J u + t • p‖ + ‖t • p‖ := norm_sub_le _ _
      _ = ‖J u + t • p‖ + |t| * ‖p‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖J v‖ + |t| * B := add_le_add htan_le (mul_le_mul_of_nonneg_left hproj (abs_nonneg t))
  have hsq_pos : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr (by linarith)
  have hu_le : ‖u‖ ≤ (‖J v‖ + |t| * B) / Real.sqrt (1 - ε) := by
    rw [le_div_iff₀ hsq_pos, mul_comm]
    exact (tangential_biLipschitz_of_distortion b J hε0 hε1.le hdist
      (inner_b2_tangential_comb b c₀ c₁)).1.trans hJu_le
  have hcomb : ‖v‖ ≤ ‖J v‖ / Real.sqrt (1 - ε) + |t| * (1 + B / Real.sqrt (1 - ε)) := by
    have h1 : (‖J v‖ + |t| * B) / Real.sqrt (1 - ε) + |t| =
        ‖J v‖ / Real.sqrt (1 - ε) + |t| * (1 + B / Real.sqrt (1 - ε)) := by ring
    linarith
  have hcoeff_nonneg : 0 ≤ 1 + B / Real.sqrt (1 - ε) := by positivity
  have hterm : |t| * (1 + B / Real.sqrt (1 - ε)) ≤
      (‖J v‖ / lamMin) * (1 + B / Real.sqrt (1 - ε)) :=
    mul_le_mul_of_nonneg_right ht_le hcoeff_nonneg
  calc ‖v‖ ≤ ‖J v‖ / Real.sqrt (1 - ε) + (‖J v‖ / lamMin) * (1 + B / Real.sqrt (1 - ε)) := by
        linarith
    _ = (1 / Real.sqrt (1 - ε) + (1 + B / Real.sqrt (1 - ε)) / lamMin) * ‖J v‖ := by ring

private lemma norm_starProjection_normal_le_shear
    (b : OrthonormalBasis (Fin 3) ℝ E3) (J : E3 →L[ℝ] E3) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hdist : tangentialDistortionSq b J ≤ ε ^ 2) :
    ‖(tangentialImage b J).starProjection (J (b 2))‖ ≤
      tangentialNormalShear b J / Real.sqrt (1 - ε) := by
  let W := tangentialImage b J
  let p := W.starProjection (J (b 2))
  obtain ⟨α, β, hp_eq⟩ := Submodule.mem_span_pair.mp (W.starProjection_apply_mem (J (b 2)))
  let u := α • b 0 + β • b 1
  have hJu : J u = p := by
    dsimp only [u]
    rw [map_add, map_smul, map_smul, hp_eq]
  set s₀ := inner ℝ (J (b 0)) (J (b 2))
  set s₁ := inner ℝ (J (b 1)) (J (b 2))
  have hp_sq : ‖p‖ ^ 2 = α * s₀ + β * s₁ := by
    have horth : inner ℝ (J (b 2) - p) p = 0 :=
      W.starProjection_inner_eq_zero (J (b 2)) p (W.starProjection_apply_mem _)
    have hinner : inner ℝ p p = inner ℝ p (J (b 2)) := by
      rw [inner_sub_left, real_inner_comm p (J (b 2))] at horth
      linarith
    rw [← real_inner_self_eq_norm_sq, hinner, show p = α • J (b 0) + β • J (b 1) from hp_eq.symm,
      inner_add_left,
      real_inner_smul_left, real_inner_smul_left]
  have hcs_sq : (‖p‖ ^ 2) ^ 2 ≤ (‖u‖ * tangentialNormalShear b J) ^ 2 := by
    rw [hp_sq, mul_pow]
    dsimp only [u]
    rw [norm_sq_tangential_comb, tangentialNormalShear, Real.sq_sqrt (by positivity),
      show inner ℝ (J (b 0)) (J (b 2)) = s₀ from rfl,
      show inner ℝ (J (b 1)) (J (b 2)) = s₁ from rfl]
    nlinarith [sq_nonneg (α * s₁ - β * s₀)]
  have hcs : ‖p‖ ^ 2 ≤ ‖u‖ * tangentialNormalShear b J := by
    have habs := sq_le_sq.mp hcs_sq
    have hs0 : 0 ≤ tangentialNormalShear b J := Real.sqrt_nonneg _
    rwa [abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (mul_nonneg (norm_nonneg u) hs0)] at habs
  have hsq_pos : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr (by linarith)
  have hu_lo : Real.sqrt (1 - ε) * ‖u‖ ≤ ‖p‖ := by
    rw [← hJu]
    exact (tangential_biLipschitz_of_distortion b J hε0 hε1.le hdist
      (inner_b2_tangential_comb b α β)).1
  have hmul : Real.sqrt (1 - ε) * ‖p‖ ^ 2 ≤ ‖p‖ * tangentialNormalShear b J := by
    calc Real.sqrt (1 - ε) * ‖p‖ ^ 2
        ≤ Real.sqrt (1 - ε) * (‖u‖ * tangentialNormalShear b J) :=
          mul_le_mul_of_nonneg_left hcs hsq_pos.le
      _ = (Real.sqrt (1 - ε) * ‖u‖) * tangentialNormalShear b J := by ring
      _ ≤ ‖p‖ * tangentialNormalShear b J :=
          mul_le_mul_of_nonneg_right hu_lo (Real.sqrt_nonneg _)
  rcases (norm_nonneg p).eq_or_lt with hp0 | hppos
  · rw [← hp0]
    exact div_nonneg (Real.sqrt_nonneg _) hsq_pos.le
  · rw [le_div_iff₀ hsq_pos]
    have hle : ‖p‖ * (‖p‖ * Real.sqrt (1 - ε)) ≤ ‖p‖ * tangentialNormalShear b J := by
      have hre : ‖p‖ * (‖p‖ * Real.sqrt (1 - ε)) = Real.sqrt (1 - ε) * ‖p‖ ^ 2 := by ring
      rw [hre]
      exact hmul
    exact le_of_mul_le_mul_left hle hppos

/-- **Anisotropic Foliation Jacobian Stability Bounds.** If tangential metric distortion is
`‖G_tan - I₂‖_F ≤ ε < 1`, transverse normal stretch satisfies `0 < lamMin ≤ λ_n⊥`, and
`‖J (b 2)‖ ≤ lamMax`, then `J` is invertible (`e : E3 ≃L[ℝ] E3`) with explicit operator-norm
bounds on `J⁻¹` in terms of both shear `σ` and `lamMax`, with zero penalty on normal
compression (`lamMin` may be arbitrarily small). -/
theorem anisotropic_foliation_jacobian_bounds
    (b : OrthonormalBasis (Fin 3) ℝ E3) (J : E3 →L[ℝ] E3)
    {ε lamMin lamMax : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hdist : tangentialDistortionSq b J ≤ ε ^ 2)
    (hlamMinPos : 0 < lamMin) (hlamMin : lamMin ≤ normalStretch b J)
    (hlamMax : ‖J (b 2)‖ ≤ lamMax) :
    ∃ e : E3 ≃L[ℝ] E3,
      (e : E3 →L[ℝ] E3) = J ∧
      (1 - ε) * lamMin ≤ |J.det| ∧
      ‖(e.symm : E3 →L[ℝ] E3)‖ ≤
        1 / Real.sqrt (1 - ε) + (1 + tangentialNormalShear b J / (1 - ε)) / lamMin ∧
      ‖(e.symm : E3 →L[ℝ] E3)‖ ≤
        1 / Real.sqrt (1 - ε) + (1 + lamMax / Real.sqrt (1 - ε)) / lamMin := by
  obtain ⟨_, hdet_le, hdet_ne⟩ :=
    abs_det_ge_of_anisotropic_bounds b J hε0 hε1 hdist hlamMinPos hlamMin
  let e : E3 ≃L[ℝ] E3 := J.toContinuousLinearEquivOfDetNeZero hdet_ne
  have he_coe : (e : E3 →L[ℝ] E3) = J :=
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero J hdet_ne
  have hJe : ∀ w : E3, J (e.symm w) = w := by
    intro w
    calc J (e.symm w) = e (e.symm w) := by rw [← he_coe]; rfl
      _ = w := e.apply_symm_apply w
  have hsq_pos : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr (by linarith)
  refine ⟨e, he_coe, hdet_le, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by
      have : 0 ≤ tangentialNormalShear b J := Real.sqrt_nonneg _
      have : 0 < 1 - ε := by linarith
      positivity) fun w => ?_
    have hproj := norm_starProjection_normal_le_shear b J hε0 hε1 hdist
    have hbound := norm_inv_bound_of_proj_bound b J hε0 hε1 hdist hlamMinPos hlamMin
      (div_nonneg (Real.sqrt_nonneg _) hsq_pos.le) hproj (e.symm w)
    rw [hJe w] at hbound
    have hdiv : tangentialNormalShear b J / Real.sqrt (1 - ε) / Real.sqrt (1 - ε) =
        tangentialNormalShear b J / (1 - ε) := by
      rw [div_div, ← sq, Real.sq_sqrt (by linarith)]
    change ‖(e.symm w)‖ ≤
      (1 / Real.sqrt (1 - ε) + (1 + tangentialNormalShear b J / Real.sqrt (1 - ε) /
        Real.sqrt (1 - ε)) / lamMin) * ‖w‖ at hbound
    rwa [hdiv] at hbound
  · have hlamMax0 : 0 ≤ lamMax := (norm_nonneg _).trans hlamMax
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    have hproj : ‖(tangentialImage b J).starProjection (J (b 2))‖ ≤ lamMax :=
      ((tangentialImage b J).norm_starProjection_apply_le (J (b 2))).trans hlamMax
    have hbound := norm_inv_bound_of_proj_bound b J hε0 hε1 hdist hlamMinPos hlamMin
      hlamMax0 hproj (e.symm w)
    rwa [hJe w] at hbound

/-- **Global `C^∞` Diffeomorphism Certification via `HadamardGlobalInverse`.** A smooth proper
map `φ : ℝ³ → ℝ³` whose Jacobian has tangential metric distortion `< 1` and strictly positive
normal stretch in an adapted frame at every point is a global `C^∞` diffeomorphism. -/
theorem global_diffeo_of_anisotropic_bounds
    (φ : E3 → E3) (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_proper : IsProperMap φ)
    (haniso : ∀ x : E3, ∃ b : OrthonormalBasis (Fin 3) ℝ E3,
      tangentialDistortionSq b (fderiv ℝ φ x) < 1 ∧
      0 < normalStretch b (fderiv ℝ φ x)) :
    ∃ (Φ : E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3), ⇑Φ = φ := by
  have hinv : ∀ x : E3, ∃ e : E3 ≃L[ℝ] E3, (e : E3 →L[ℝ] E3) = fderiv ℝ φ x := by
    intro x
    obtain ⟨b, hdist_lt, hnorm_pos⟩ := haniso x
    set ε := Real.sqrt (tangentialDistortionSq b (fderiv ℝ φ x))
    have hsq_nonneg : 0 ≤ tangentialDistortionSq b (fderiv ℝ φ x) :=
      tangentialDistortionSq_nonneg b (fderiv ℝ φ x)
    have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
    have hε_sq : ε ^ 2 = tangentialDistortionSq b (fderiv ℝ φ x) := Real.sq_sqrt hsq_nonneg
    have hε1 : ε < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hsq_nonneg hdist_lt
    have hdet_ne : (fderiv ℝ φ x).det ≠ 0 :=
      (abs_det_ge_of_anisotropic_bounds b (fderiv ℝ φ x) hε0 hε1 hε_sq.symm.le
        hnorm_pos le_rfl).2.2
    exact ⟨(fderiv ℝ φ x).toContinuousLinearEquivOfDetNeZero hdet_ne,
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ hdet_ne⟩
  have hne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hlocal : IsLocalDiffeomorph (𝓘(ℝ, E3)) (𝓘(ℝ, E3)) (⊤ : ℕ∞) φ := by
    intro x
    obtain ⟨ex, hex⟩ := hinv x
    have hφx : ContDiffAt ℝ (⊤ : ℕ∞) φ x := hφ_smooth.contDiffAt
    have hderiv_x : HasFDerivAt φ (ex : E3 →L[ℝ] E3) x := by
      have hd := (hφx.differentiableAt hne).hasFDerivAt
      rwa [← hex] at hd
    let h := hφx.toOpenPartialHomeomorph φ hderiv_x hne
    have hcoe : ⇑h = φ := hφx.toOpenPartialHomeomorph_coe hderiv_x hne
    have hmem : x ∈ h.source := hφx.mem_toOpenPartialHomeomorph_source hderiv_x hne
    have hmd : ContMDiffOn (𝓘(ℝ, E3)) (𝓘(ℝ, E3)) (⊤ : ℕ∞) h h.source := by
      rw [contMDiffOn_iff_contDiffOn, hcoe]
      exact hφ_smooth.contDiffOn
    have hmds : ContMDiffOn (𝓘(ℝ, E3)) (𝓘(ℝ, E3)) (⊤ : ℕ∞) h.symm h.target := by
      rw [contMDiffOn_iff_contDiffOn]
      intro y hy
      obtain ⟨ey, hey⟩ := hinv (h.symm y)
      have hAt : ContDiffAt ℝ (⊤ : ℕ∞) ⇑h (h.symm y) := by
        rw [hcoe]
        exact hφ_smooth.contDiffAt
      have hHas : HasFDerivAt ⇑h (ey : E3 →L[ℝ] E3) (h.symm y) := by
        rw [hcoe]
        have hd := ((hφ_smooth.contDiffAt (x := h.symm y)).differentiableAt hne).hasFDerivAt
        rwa [← hey] at hd
      exact (OpenPartialHomeomorph.contDiffAt_symm h hy hHas hAt).contDiffWithinAt
    let Φ : PartialDiffeomorph (𝓘(ℝ, E3)) (𝓘(ℝ, E3)) E3 E3 (⊤ : ℕ∞) :=
      PartialDiffeomorph.mk h.toPartialEquiv h.open_source h.open_target hmd hmds
    have hΦ_coe : (Φ : E3 → E3) = φ := hcoe
    rw [← hΦ_coe]
    exact PartialDiffeomorph.isLocalDiffeomorphAt (𝓘(ℝ, E3)) (𝓘(ℝ, E3)) (⊤ : ℕ∞) Φ hmem
  exact MathlibExt.Geometry.Manifold.HadamardGlobalInverseWanted.hadamard_caccioppoli_global_inverse
    φ hφ_proper hlocal

/-- Global injectivity (zero self-intersections) corollary of
`global_diffeo_of_anisotropic_bounds`. -/
theorem global_injective_of_anisotropic_bounds
    (φ : E3 → E3) (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_proper : IsProperMap φ)
    (haniso : ∀ x : E3, ∃ b : OrthonormalBasis (Fin 3) ℝ E3,
      tangentialDistortionSq b (fderiv ℝ φ x) < 1 ∧
      0 < normalStretch b (fderiv ℝ φ x)) :
    Function.Injective φ := by
  obtain ⟨Φ, hΦ⟩ := global_diffeo_of_anisotropic_bounds φ hφ_smooth hφ_proper haniso
  rw [← hΦ, ← Φ.coe_toEquiv]
  exact Φ.toEquiv.injective

/-- Orthogonal projection `(x₀, x₁, x₂) ↦ (x₀, x₁, 0)` collapsing the normal direction while
preserving the tangent plane isometrically. -/
def normalCollapseCLM : E3 →L[ℝ] E3 :=
  (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 (1 : ℝ)) +
    (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 (1 : ℝ))

/-- **Necessity of the Normal Stretch Floor.** The normal-collapse map `(x₀, x₁, x₂) ↦ (x₀, x₁, 0)`
achieves exact zero tangential distortion everywhere yet has `λ_n⊥ = 0`, `det J = 0`, and fails
injectivity. -/
theorem normal_collapse_zero_tangential_distortion :
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    (∀ x : E3, tangentialDistortionSq b (fderiv ℝ normalCollapseCLM x) = 0) ∧
      (∀ x : E3, normalStretch b (fderiv ℝ normalCollapseCLM x) = 0) ∧
      (∀ x : E3, (fderiv ℝ normalCollapseCLM x).det = 0) ∧
      ¬ Function.Injective normalCollapseCLM := by
  intro b
  have hfderiv : ∀ x : E3, fderiv ℝ normalCollapseCLM x = normalCollapseCLM :=
    fun x => normalCollapseCLM.hasFDerivAt.fderiv
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hb0 : normalCollapseCLM (b 0) = b 0 := by
    dsimp only [b, normalCollapseCLM]
    simp [EuclideanSpace.basisFun_apply, h10]
  have hb1 : normalCollapseCLM (b 1) = b 1 := by
    dsimp only [b, normalCollapseCLM]
    simp [EuclideanSpace.basisFun_apply, h01]
  have hb2 : normalCollapseCLM (b 2) = 0 := by
    dsimp only [b, normalCollapseCLM]
    simp [EuclideanSpace.basisFun_apply, h20.symm, h21.symm]
  have hdist0 : tangentialDistortionSq b normalCollapseCLM = 0 := by
    rw [tangentialDistortionSq_eq, hb0, hb1, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, b.orthonormal.1 0, b.orthonormal.1 1,
      b.orthonormal.2 h01]
    ring
  have hnorm0 : normalStretch b normalCollapseCLM = 0 := by
    rw [normalStretch, hb2]
    exact Metric.infDist_zero_of_mem (Submodule.zero_mem _)
  have hdet0 : normalCollapseCLM.det = 0 := by
    have h := abs_det_eq_sqrt_det_tangentialGram_mul_normalStretch b normalCollapseCLM
    rw [hnorm0, mul_zero] at h
    exact abs_eq_zero.mp h
  refine ⟨fun x => by rw [hfderiv x, hdist0], fun x => by rw [hfderiv x, hnorm0],
    fun x => by rw [hfderiv x, hdet0], fun hinj => ?_⟩
  have hEq : b 2 = 0 := hinj (hb2.trans (map_zero normalCollapseCLM).symm)
  have h1 : ‖b 2‖ = 1 := b.orthonormal.1 2
  rw [hEq, norm_zero] at h1
  exact zero_ne_one h1

end MathlibExt.Geometry.Manifold.IsometricSpiralFoliation3D
