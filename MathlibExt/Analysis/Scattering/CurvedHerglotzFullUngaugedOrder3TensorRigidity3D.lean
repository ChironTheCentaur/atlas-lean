/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import MathlibExt.Analysis.Scattering.CurvedHerglotzOrder34TensorXRayRigidity3D

/-!
# Curved-Metric 3D Full Ungauged Order-3 Symmetric Tensor Geodesic X-Ray Rigidity

Eliminates the radial-gauge hypothesis `IsRadialGaugeMultilinear 3` completely from
`CurvedHerglotzOrder34TensorXRayRigidity3D` on any `C²` simple Herglotz radial ball
`(B_R, g₀ = n(‖x‖)² |dx|²) ⊂ ℝ³`, proving **full ungauged arbitrary-amplitude 3D curved-metric
order-3 solenoidal injectivity** (`I₃ T = 0 ⇒ T = d^s_{g₀} v` with `v|_{S²_R} = 0`), both locally
on any outer shell `Metric.closedBall 0 R \ Metric.ball 0 r₀` (`0 < r₀ < R`) and globally on
`Metric.closedBall 0 R \ {0}`:

1. **Full polarized symmetric conformal covariant derivative (`conformalChristoffelBilin`,
   `conformalSymCovDeriv3`):** Polarizes D18's diagonal conformal covariant derivative
   `conformalSymCovDerivDiag 1` into an unconditionally symmetric 3-tensor
   `d^s_{g₀} v : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ` via full `S₃`
   symmetrization, matching `conformalSymCovDerivDiag 1` identically on the diagonal `(u, u, u)`.
2. **Parametric shell-integral calculus (`HasParamDerivUpTo`, `shellInt_hasParamDerivUpTo`,
   `shellInt_diag_hasFDerivAt`):** Proves `C^k` differentiability in the angular variable `y ≠ 0`
   for fixed-endpoint integrals `∫ s in r..R, φ s • F y s` with **only continuous** radial weight
   `φ` (requiring **zero `n''`** — working under D18's exact `IsC2SimpleHerglotzRadial n R`!),
   plus joint `(y, r) ↦ G y ‖y‖` total differentiability via `hasStrictFDerivAt_uncurry_coprod`.
3. **Exact 3-stage closed-form triangular radial-ODE potential solver (`order3RadialGaugePot`,
   `order3RadialGaugePotDeriv`, `order3RadialGaugePot_spec`):** Solves the radial-gauge PDE
   `(d^s_{g₀} v)(x, \hat{r}, ·, ·) = T(x, \hat{r}, ·, ·)` with `v|_{S²_R} = 0` via three explicit
   decoupled integrating factors `n(r)⁻²`, `r⁻¹ n(r)⁻³`, `r⁻² n(r)⁻⁴` — independent of `r₀`,
   producing a single global `C¹` symmetric 2-tensor potential `(v, Dv)` on
   `Metric.closedBall 0 R \ {0}` for any `C³` symmetric 3-tensor `T`.
4. **Full ungauged 3D curved-metric order-3 solenoidal injectivity (outer-shell & global),
   exact gauge-kernel converse, interior-cloaking converse & `quadIndex 1 10` witness:**
   `curved_herglotz_outerShell_full_ungauged_order3_tensor_rigidity_3D`,
   `curved_herglotz_full_ungauged_order3_tensor_rigidity_3D`,
   `conformalSymCovDeriv3_clairaut_xray_eq_zero`,
   `outerShell_order3_cloaking_converse`, and
   `quadIndex_full_ungauged_order3_tensor_rigidity_3D_example`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CurvedHerglotzFullUngaugedOrder3TensorRigidity3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzLinearizedRandersRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzJointDopplerXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOrder34TensorXRayRigidity3D

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [ProperSpace V]

/-! ## Section 1: Multilinear Plumbing & Full Symmetric Conformal Covariant Derivative -/

omit [CompleteSpace V] [ProperSpace V] in
/-- True `ℝ`-bilinear inner product `innerBilin : V →L[ℝ] V →L[ℝ] ℝ` (avoids `→L⋆[ℝ]` friction). -/
def innerBilin : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    ({ toFun := fun a =>
        { toFun := fun b => inner ℝ a b
          map_add' := fun b₁ b₂ => inner_add_right a b₁ b₂
          map_smul' := fun c b => by simp [inner_smul_right] }
       map_add' := fun a₁ a₂ => by ext b; exact inner_add_left a₁ a₂ b
       map_smul' := fun c a => by ext b; simp [inner_smul_left] } : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    1
    (fun a b => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Real.norm_eq_abs]
      exact abs_real_inner_le_norm a b)

omit [CompleteSpace V] [ProperSpace V] in
@[simp]
lemma innerBilin_apply (a b : V) : innerBilin a b = inner ℝ a b := rfl

omit [CompleteSpace V] [ProperSpace V] in
lemma innerBilin_eq_innerSL (a : V) : innerBilin a = innerSL ℝ a := by
  ext b; simp

omit [CompleteSpace V] [ProperSpace V] in
/-- Continuous linear embedding of a continuous bilinear form `V →L[ℝ] V →L[ℝ] ℝ` as a
`ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ`. -/
def bilinToCMM2 :
    (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ :=
  let f : (V →L[ℝ] V →L[ℝ] ℝ) →ₗ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ :=
    { toFun := fun B =>
        MultilinearMap.mkContinuous
          ({ toFun := fun m => B (m 0) (m 1)
             map_update_add' := fun m i x y => by
               fin_cases i
               · simp only [Fin.zero_eta, Function.update_self,
                   Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (1 : Fin 2) ≠ 0),
                   map_add, add_apply]
               · simp only [Fin.mk_one, Function.update_self,
                   Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (0 : Fin 2) ≠ 1),
                   map_add]
             map_update_smul' := fun m i c x => by
               fin_cases i
               · simp only [Fin.zero_eta, Function.update_self,
                   Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (1 : Fin 2) ≠ 0),
                   map_smul, smul_apply, RingHom.id_apply]
               · simp only [Fin.mk_one, Function.update_self,
                   Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (0 : Fin 2) ≠ 1),
                   map_smul, RingHom.id_apply] } :
            MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 => V) ℝ)
          ‖B‖
          (fun m => by
            simp only [Fin.prod_univ_two, MultilinearMap.coe_mk]
            calc ‖B (m 0) (m 1)‖ ≤ ‖B (m 0)‖ * ‖m 1‖ := (B (m 0)).le_opNorm (m 1)
              _ ≤ (‖B‖ * ‖m 0‖) * ‖m 1‖ :=
                mul_le_mul_of_nonneg_right (B.le_opNorm (m 0)) (norm_nonneg _)
              _ = ‖B‖ * (‖m 0‖ * ‖m 1‖) := by ring)
      map_add' := fun B₁ B₂ => by ext m; simp
      map_smul' := fun c B => by ext m; simp }
  { toLinearMap := f
    cont := AddMonoidHomClass.continuous_of_bound f 1 (fun B => by
      rw [one_mul]
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg B) fun m => ?_
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, MultilinearMap.coe_mkContinuous,
        MultilinearMap.coe_mk, Fin.prod_univ_two]
      calc ‖B (m 0) (m 1)‖ ≤ ‖B (m 0)‖ * ‖m 1‖ := (B (m 0)).le_opNorm (m 1)
        _ ≤ (‖B‖ * ‖m 0‖) * ‖m 1‖ :=
          mul_le_mul_of_nonneg_right (B.le_opNorm (m 0)) (norm_nonneg _)
        _ = ‖B‖ * (‖m 0‖ * ‖m 1‖) := by ring) }

omit [CompleteSpace V] [ProperSpace V] in
@[simp]
lemma bilinToCMM2_apply (B : V →L[ℝ] V →L[ℝ] ℝ) (m : Fin 2 → V) :
    bilinToCMM2 B m = B (m 0) (m 1) := rfl

omit [CompleteSpace V] [ProperSpace V] in
/-- Continuous bilinear tensor product of two covectors `(α, β) ↦ (m ↦ α (m 0) * β (m 1))`
returning a `ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ` (avoids 3-deep `→L[ℝ]`!). -/
def tensorProdCMM2 :
    (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ :=
  let mk1 (α : V →L[ℝ] ℝ) :
      (V →L[ℝ] ℝ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ :=
    let g : (V →L[ℝ] ℝ) →ₗ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ :=
      { toFun := fun β =>
          MultilinearMap.mkContinuous
            ({ toFun := fun m => α (m 0) * β (m 1)
               map_update_add' := fun m i x y => by
                 fin_cases i
                 · simp only [Fin.zero_eta, Function.update_self,
                     Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (1 : Fin 2) ≠ 0),
                     map_add, add_mul]
                 · simp only [Fin.mk_one, Function.update_self,
                     Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (0 : Fin 2) ≠ 1),
                     map_add, mul_add]
               map_update_smul' := fun m i c x => by
                 fin_cases i
                 · simp only [Fin.zero_eta, Function.update_self,
                     Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (1 : Fin 2) ≠ 0),
                     map_smul, smul_eq_mul, RingHom.id_apply, mul_assoc]
                 · simp only [Fin.mk_one, Function.update_self,
                     Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (0 : Fin 2) ≠ 1),
                     map_smul, smul_eq_mul, RingHom.id_apply, mul_left_comm] } :
              MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 => V) ℝ)
            (‖α‖ * ‖β‖)
            (fun m => by
              simp only [Fin.prod_univ_two, MultilinearMap.coe_mk, norm_mul]
              calc ‖α (m 0)‖ * ‖β (m 1)‖
                  ≤ (‖α‖ * ‖m 0‖) * (‖β‖ * ‖m 1‖) :=
                    mul_le_mul (α.le_opNorm _) (β.le_opNorm _) (norm_nonneg _) (by positivity)
                _ = ‖α‖ * ‖β‖ * (‖m 0‖ * ‖m 1‖) := by ring)
        map_add' := fun β₁ β₂ => by ext m; simp [mul_add]
        map_smul' := fun c β => by ext m; simp [mul_left_comm] }
    { toLinearMap := g
      cont := AddMonoidHomClass.continuous_of_bound g ‖α‖ (fun β => by
        refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
        simp only [g, LinearMap.coe_mk, AddHom.coe_mk, MultilinearMap.coe_mkContinuous,
          MultilinearMap.coe_mk, Fin.prod_univ_two, norm_mul]
        calc ‖α (m 0)‖ * ‖β (m 1)‖
            ≤ (‖α‖ * ‖m 0‖) * (‖β‖ * ‖m 1‖) :=
              mul_le_mul (α.le_opNorm _) (β.le_opNorm _) (norm_nonneg _) (by positivity)
          _ = ‖α‖ * ‖β‖ * (‖m 0‖ * ‖m 1‖) := by ring) }
  let f : (V →L[ℝ] ℝ) →ₗ[ℝ]
      (V →L[ℝ] ℝ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ :=
    { toFun := mk1
      map_add' := fun α₁ α₂ => by ext β m; simp [mk1, add_mul]
      map_smul' := fun c α => by ext β m; simp [mk1, mul_assoc] }
  { toLinearMap := f
    cont := AddMonoidHomClass.continuous_of_bound f 1 (fun α => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg α) fun β => ?_
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
      simp only [f, mk1, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_mk',
        MultilinearMap.coe_mkContinuous, MultilinearMap.coe_mk, Fin.prod_univ_two, norm_mul]
      calc ‖α (m 0)‖ * ‖β (m 1)‖
          ≤ (‖α‖ * ‖m 0‖) * (‖β‖ * ‖m 1‖) :=
            mul_le_mul (α.le_opNorm _) (β.le_opNorm _) (norm_nonneg _) (by positivity)
        _ = ‖α‖ * ‖β‖ * (‖m 0‖ * ‖m 1‖) := by ring) }

omit [CompleteSpace V] [ProperSpace V] in
@[simp]
lemma tensorProdCMM2_apply (α β : V →L[ℝ] ℝ) (m : Fin 2 → V) :
    (tensorProdCMM2 (V := V)) α β m = α (m 0) * β (m 1) := rfl

omit [CompleteSpace V] [ProperSpace V] in
/-- Point evaluation of a 2-multilinear form at `![a, b]` as a continuous linear functional. -/
def cmm2EvalAt (a b : V) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ →L[ℝ] ℝ :=
  let f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun B => B ![a, b]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  { toLinearMap := f
    cont := AddMonoidHomClass.continuous_of_bound f (‖a‖ * ‖b‖) (fun B => by
      have h := B.le_opNorm ![a, b]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
      simpa [f, mul_comm] using h) }

omit [CompleteSpace V] [ProperSpace V] in
@[simp]
lemma cmm2EvalAt_apply (a b : V) (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ) :
    cmm2EvalAt a b B = B ![a, b] := rfl

omit [CompleteSpace V] [ProperSpace V] in
/-- Currying a 2-multilinear form `CMM₂` to a continuous bilinear operator `V →L[ℝ] V →L[ℝ] ℝ`. -/
def cmm2ToBilin :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ) :=
  let mkB (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
    let g1 : V →ₗ[ℝ] (V →L[ℝ] ℝ) :=
      { toFun := fun a =>
          let g2 : V →ₗ[ℝ] ℝ :=
            { toFun := fun b => B ![a, b]
              map_add' := fun b₁ b₂ => by
                have h := B.map_update_add ![a, b₁] 1 b₁ b₂
                have h0 : Function.update (![a, b₁] : Fin 2 → V) 1 (b₁ + b₂) = ![a, b₁ + b₂] := by
                  ext i; fin_cases i <;> rfl
                have h1 : Function.update (![a, b₁] : Fin 2 → V) 1 b₁ = ![a, b₁] := by
                  ext i; fin_cases i <;> rfl
                have h2 : Function.update (![a, b₁] : Fin 2 → V) 1 b₂ = ![a, b₂] := by
                  ext i; fin_cases i <;> rfl
                rwa [h0, h1, h2] at h
              map_smul' := fun r b => by
                have h := B.map_update_smul ![a, b] 1 r b
                have h0 : Function.update (![a, b] : Fin 2 → V) 1 (r • b) = ![a, r • b] := by
                  ext i; fin_cases i <;> rfl
                have h1 : Function.update (![a, b] : Fin 2 → V) 1 b = ![a, b] := by
                  ext i; fin_cases i <;> rfl
                simpa [h0, h1] using h }
          { toLinearMap := g2
            cont := AddMonoidHomClass.continuous_of_bound g2 (‖B‖ * ‖a‖) (fun b => by
              have h := B.le_opNorm ![a, b]
              simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
              simpa [g2, mul_assoc] using h) }
        map_add' := fun a₁ a₂ => by
          ext b
          have h := B.map_update_add ![a₁, b] 0 a₁ a₂
          have h0 : Function.update (![a₁, b] : Fin 2 → V) 0 (a₁ + a₂) = ![a₁ + a₂, b] := by
            ext i; fin_cases i <;> rfl
          have h1 : Function.update (![a₁, b] : Fin 2 → V) 0 a₁ = ![a₁, b] := by
            ext i; fin_cases i <;> rfl
          have h2 : Function.update (![a₁, b] : Fin 2 → V) 0 a₂ = ![a₂, b] := by
            ext i; fin_cases i <;> rfl
          rwa [h0, h1, h2] at h
        map_smul' := fun r a => by
          ext b
          have h := B.map_update_smul ![a, b] 0 r a
          have h0 : Function.update (![a, b] : Fin 2 → V) 0 (r • a) = ![r • a, b] := by
            ext i; fin_cases i <;> rfl
          have h1 : Function.update (![a, b] : Fin 2 → V) 0 a = ![a, b] := by
            ext i; fin_cases i <;> rfl
          simpa [h0, h1] using h }
    { toLinearMap := g1
      cont := AddMonoidHomClass.continuous_of_bound g1 ‖B‖ (fun a => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
        have h := B.le_opNorm ![a, b]
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
        simpa [g1, mul_assoc] using h) }
  let f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ →ₗ[ℝ] (V →L[ℝ] V →L[ℝ] ℝ) :=
    { toFun := mkB
      map_add' := fun _ _ => by ext a b; rfl
      map_smul' := fun _ _ => by ext a b; rfl }
  { toLinearMap := f
    cont := AddMonoidHomClass.continuous_of_bound f 1 (fun B => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun a => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
      have h := B.le_opNorm ![a, b]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
      simpa [f, mkB, mul_assoc] using h) }

omit [CompleteSpace V] [ProperSpace V] in
@[simp]
lemma cmm2ToBilin_apply (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ) (a b : V) :
    cmm2ToBilin B a b = B ![a, b] := rfl

omit [CompleteSpace V] [ProperSpace V] in
/-- Partial currying of a 3-multilinear form `CMM₃` in its first slot:
`cmm3Eval1 M a m = M ![a, m 0, m 1]` (`CMM₃ →L[ℝ] V →L[ℝ] CMM₂`, zero 3-deep `→L[ℝ]`!). -/
def cmm3Eval1 :
    ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ →L[ℝ]
      V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ :=
  let mk1 (M : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ) :
      V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ :=
    let g : V →ₗ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ :=
      { toFun := fun a =>
          MultilinearMap.mkContinuous
            ({ toFun := fun m => M ![a, m 0, m 1]
               map_update_add' := fun m i x y => by
                 fin_cases i
                 · have h := M.map_update_add ![a, x, m 1] 1 x y
                   have h0 : Function.update (![a, x, m 1] : Fin 3 → V) 1 (x + y) =
                       ![a, x + y, m 1] := by ext j; fin_cases j <;> rfl
                   have h1 : Function.update (![a, x, m 1] : Fin 3 → V) 1 x =
                       ![a, x, m 1] := by ext j; fin_cases j <;> rfl
                   have h2 : Function.update (![a, x, m 1] : Fin 3 → V) 1 y =
                       ![a, y, m 1] := by ext j; fin_cases j <;> rfl
                   simp only [Fin.zero_eta, Function.update_self,
                     Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (1 : Fin 2) ≠ 0)]
                   rwa [h0, h1, h2] at h
                 · have h := M.map_update_add ![a, m 0, x] 2 x y
                   have h0 : Function.update (![a, m 0, x] : Fin 3 → V) 2 (x + y) =
                       ![a, m 0, x + y] := by ext j; fin_cases j <;> rfl
                   have h1 : Function.update (![a, m 0, x] : Fin 3 → V) 2 x =
                       ![a, m 0, x] := by ext j; fin_cases j <;> rfl
                   have h2 : Function.update (![a, m 0, x] : Fin 3 → V) 2 y =
                       ![a, m 0, y] := by ext j; fin_cases j <;> rfl
                   simp only [Fin.mk_one, Function.update_self,
                     Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (0 : Fin 2) ≠ 1)]
                   rwa [h0, h1, h2] at h
               map_update_smul' := fun m i c x => by
                 fin_cases i
                 · have h := M.map_update_smul ![a, x, m 1] 1 c x
                   have h0 : Function.update (![a, x, m 1] : Fin 3 → V) 1 (c • x) =
                       ![a, c • x, m 1] := by ext j; fin_cases j <;> rfl
                   have h1 : Function.update (![a, x, m 1] : Fin 3 → V) 1 x =
                       ![a, x, m 1] := by ext j; fin_cases j <;> rfl
                   simp only [Fin.zero_eta, Function.update_self,
                     Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (1 : Fin 2) ≠ 0),
                     RingHom.id_apply]
                   rwa [h0, h1] at h
                 · have h := M.map_update_smul ![a, m 0, x] 2 c x
                   have h0 : Function.update (![a, m 0, x] : Fin 3 → V) 2 (c • x) =
                       ![a, m 0, c • x] := by ext j; fin_cases j <;> rfl
                   have h1 : Function.update (![a, m 0, x] : Fin 3 → V) 2 x =
                       ![a, m 0, x] := by ext j; fin_cases j <;> rfl
                   simp only [Fin.mk_one, Function.update_self,
                     Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (0 : Fin 2) ≠ 1),
                     RingHom.id_apply]
                   rwa [h0, h1] at h } :
              MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 => V) ℝ)
            (‖M‖ * ‖a‖)
            (fun m => by
              have h := M.le_opNorm ![a, m 0, m 1]
              simp only [Fin.prod_univ_three, Fin.prod_univ_two, MultilinearMap.coe_mk,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h ⊢
              simpa [mul_assoc] using h)
        map_add' := fun a₁ a₂ => by
          ext m
          have h := M.map_update_add ![a₁, m 0, m 1] 0 a₁ a₂
          have h0 : Function.update (![a₁, m 0, m 1] : Fin 3 → V) 0 (a₁ + a₂) =
              ![a₁ + a₂, m 0, m 1] := by ext j; fin_cases j <;> rfl
          have h1 : Function.update (![a₁, m 0, m 1] : Fin 3 → V) 0 a₁ =
              ![a₁, m 0, m 1] := by ext j; fin_cases j <;> rfl
          have h2 : Function.update (![a₁, m 0, m 1] : Fin 3 → V) 0 a₂ =
              ![a₂, m 0, m 1] := by ext j; fin_cases j <;> rfl
          rwa [h0, h1, h2] at h
        map_smul' := fun c a => by
          ext m
          have h := M.map_update_smul ![a, m 0, m 1] 0 c a
          have h0 : Function.update (![a, m 0, m 1] : Fin 3 → V) 0 (c • a) =
              ![c • a, m 0, m 1] := by ext j; fin_cases j <;> rfl
          have h1 : Function.update (![a, m 0, m 1] : Fin 3 → V) 0 a =
              ![a, m 0, m 1] := by ext j; fin_cases j <;> rfl
          simpa [h0, h1] using h }
    { toLinearMap := g
      cont := AddMonoidHomClass.continuous_of_bound g ‖M‖ (fun a => by
        refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
        have h := M.le_opNorm ![a, m 0, m 1]
        simp only [g, LinearMap.coe_mk, AddHom.coe_mk, MultilinearMap.coe_mkContinuous,
          MultilinearMap.coe_mk, Fin.prod_univ_three, Fin.prod_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h ⊢
        simpa [mul_assoc] using h) }
  let f : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ →ₗ[ℝ]
      V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ :=
    { toFun := mk1
      map_add' := fun _ _ => by ext a m; rfl
      map_smul' := fun _ _ => by ext a m; rfl }
  { toLinearMap := f
    cont := AddMonoidHomClass.continuous_of_bound f 1 (fun M => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun a => ?_
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
      have h := M.le_opNorm ![a, m 0, m 1]
      simp only [f, mk1, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_mk',
        MultilinearMap.coe_mkContinuous, MultilinearMap.coe_mk, Fin.prod_univ_three,
        Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two] at h ⊢
      simpa [mul_assoc] using h) }

omit [CompleteSpace V] [ProperSpace V] in
@[simp]
lemma cmm3Eval1_apply (M : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ) (a : V)
    (m : Fin 2 → V) : (cmm3Eval1 (V := V)) M a m = M ![a, m 0, m 1] := rfl

omit [CompleteSpace V] [ProperSpace V] in
/-- Precompose both arguments of a continuous bilinear map `B : V →L[ℝ] V →L[ℝ] ℝ` with a
continuous linear map `P : V →L[ℝ] V`: `(bilinPrecomp P B) u₁ u₂ = B (P u₁) (P u₂)`. -/
def bilinPrecomp (P : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  ((B.comp P).flip.comp P).flip

omit [CompleteSpace V] [ProperSpace V] in
@[simp]
lemma bilinPrecomp_apply (P : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] ℝ) (u₁ u₂ : V) :
    bilinPrecomp P B u₁ u₂ = B (P u₁) (P u₂) := rfl

omit [CompleteSpace V] [ProperSpace V] in
/-- Symmetrized double-precomposition `(bilinPrecompSym P B) u₁ u₂ =
B (P u₁) (P u₂) + B (P u₂) (P u₁)`. -/
def bilinPrecompSym (P : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  bilinPrecomp P B + (bilinPrecomp P B).flip

omit [CompleteSpace V] [ProperSpace V] in
@[simp]
lemma bilinPrecompSym_apply (P : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] ℝ) (u₁ u₂ : V) :
    bilinPrecompSym P B u₁ u₂ = B (P u₁) (P u₂) + B (P u₂) (P u₁) := rfl

omit [CompleteSpace V] [ProperSpace V] in
/-- Symmetric bilinear conformal Christoffel tensor
`Γ_x(a, b) = (n'(‖x‖) / n(‖x‖)) • (⟨ω, a⟩ b + ⟨ω, b⟩ a - ⟨a, b⟩ ω)` (`ω = ‖x‖⁻¹ • x`)
for the radial conformal metric `g₀ = n(‖x‖)² |dx|²`. -/
def conformalChristoffelBilin (n n' : ℝ → ℝ) (x : V) : V →L[ℝ] V →L[ℝ] V :=
  let ω : V := ‖x‖⁻¹ • x
  (n' ‖x‖ / n ‖x‖) •
    ((innerBilin ω).smulRight (ContinuousLinearMap.id ℝ V) +
      ((innerBilin ω).smulRight (ContinuousLinearMap.id ℝ V)).flip -
      ((ContinuousLinearMap.smulRightL ℝ V V).flip ω).comp innerBilin)

omit [CompleteSpace V] [ProperSpace V] in
lemma conformalChristoffelBilin_apply (n n' : ℝ → ℝ) (x a b : V) :
    conformalChristoffelBilin n n' x a b =
      (n' ‖x‖ / n ‖x‖) •
        (inner ℝ (‖x‖⁻¹ • x) a • b + inner ℝ (‖x‖⁻¹ • x) b • a - inner ℝ a b • (‖x‖⁻¹ • x)) := by
  simp only [conformalChristoffelBilin, smul_apply, add_apply, sub_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, innerBilin_apply]
  rfl

omit [CompleteSpace V] [ProperSpace V] in
lemma conformalChristoffelBilin_symm (n n' : ℝ → ℝ) (x a b : V) :
    conformalChristoffelBilin n n' x a b = conformalChristoffelBilin n n' x b a := by
  rw [conformalChristoffelBilin_apply, conformalChristoffelBilin_apply,
    real_inner_comm a b, add_comm (inner ℝ (‖x‖⁻¹ • x) a • b)]

omit [CompleteSpace V] [ProperSpace V] in
lemma conformalChristoffelBilin_diag (n n' : ℝ → ℝ) (x u : V) :
    conformalChristoffelBilin n n' x u u = conformalChristoffel n n' x u := by
  rw [conformalChristoffelBilin_apply, conformalChristoffel, real_inner_self_eq_norm_sq,
    ← add_smul, two_mul]

omit [CompleteSpace V] [ProperSpace V] in
/-- Continuous linear map turning `Dv x : V →L[ℝ] CMM₂` into a 3-multilinear map
`m ↦ Dv x (m 0) ![m 1, m 2]`. -/
def dvToCMM3 :
    (V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ :=
  let f : (V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ) →ₗ[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ :=
    { toFun := fun L =>
        MultilinearMap.mkContinuous
          ({ toFun := fun m => L (m 0) ![m 1, m 2]
             map_update_add' := fun m i x y => by
               fin_cases i
               · simp only [Fin.zero_eta, Function.update_self,
                   Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (1 : Fin 3) ≠ 0),
                   Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (2 : Fin 3) ≠ 0),
                   map_add, add_apply]
               · have h := (L (m 0)).map_update_add ![x, m 2] 0 x y
                 have h0 : Function.update (![x, m 2] : Fin 2 → V) 0 (x + y) =
                     ![x + y, m 2] := by ext j; fin_cases j <;> rfl
                 have h1 : Function.update (![x, m 2] : Fin 2 → V) 0 x =
                     ![x, m 2] := by ext j; fin_cases j <;> rfl
                 have h2 : Function.update (![x, m 2] : Fin 2 → V) 0 y =
                     ![y, m 2] := by ext j; fin_cases j <;> rfl
                 simp only [Fin.mk_one, Function.update_self,
                   Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (0 : Fin 3) ≠ 1),
                   Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (2 : Fin 3) ≠ 1)]
                 rwa [h0, h1, h2] at h
               · have h := (L (m 0)).map_update_add ![m 1, x] 1 x y
                 have h0 : Function.update (![m 1, x] : Fin 2 → V) 1 (x + y) =
                     ![m 1, x + y] := by ext j; fin_cases j <;> rfl
                 have h1 : Function.update (![m 1, x] : Fin 2 → V) 1 x =
                     ![m 1, x] := by ext j; fin_cases j <;> rfl
                 have h2 : Function.update (![m 1, x] : Fin 2 → V) 1 y =
                     ![m 1, y] := by ext j; fin_cases j <;> rfl
                 simp only [show (⟨2, by norm_num⟩ : Fin 3) = 2 from rfl, Function.update_self,
                   Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (0 : Fin 3) ≠ 2),
                   Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (1 : Fin 3) ≠ 2)]
                 rwa [h0, h1, h2] at h
             map_update_smul' := fun m i c x => by
               fin_cases i
               · simp only [Fin.zero_eta, Function.update_self,
                   Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (1 : Fin 3) ≠ 0),
                   Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (2 : Fin 3) ≠ 0),
                   map_smul, smul_apply, RingHom.id_apply]
               · have h := (L (m 0)).map_update_smul ![x, m 2] 0 c x
                 have h0 : Function.update (![x, m 2] : Fin 2 → V) 0 (c • x) =
                     ![c • x, m 2] := by ext j; fin_cases j <;> rfl
                 have h1 : Function.update (![x, m 2] : Fin 2 → V) 0 x =
                     ![x, m 2] := by ext j; fin_cases j <;> rfl
                 simp only [Fin.mk_one, Function.update_self,
                   Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (0 : Fin 3) ≠ 1),
                   Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (2 : Fin 3) ≠ 1),
                   RingHom.id_apply]
                 rwa [h0, h1] at h
               · have h := (L (m 0)).map_update_smul ![m 1, x] 1 c x
                 have h0 : Function.update (![m 1, x] : Fin 2 → V) 1 (c • x) =
                     ![m 1, c • x] := by ext j; fin_cases j <;> rfl
                 have h1 : Function.update (![m 1, x] : Fin 2 → V) 1 x =
                     ![m 1, x] := by ext j; fin_cases j <;> rfl
                 simp only [show (⟨2, by norm_num⟩ : Fin 3) = 2 from rfl, Function.update_self,
                   Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (0 : Fin 3) ≠ 2),
                   Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (1 : Fin 3) ≠ 2),
                   RingHom.id_apply]
                 rwa [h0, h1] at h } :
            MultilinearMap (RingHom.id ℝ) (fun _ : Fin 3 => V) ℝ)
          ‖L‖
          (fun m => by
            simp only [Fin.prod_univ_three, MultilinearMap.coe_mk]
            have h1 := (L (m 0)).le_opNorm ![m 1, m 2]
            simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
            calc ‖L (m 0) ![m 1, m 2]‖ ≤ ‖L (m 0)‖ * (‖m 1‖ * ‖m 2‖) := h1
              _ ≤ (‖L‖ * ‖m 0‖) * (‖m 1‖ * ‖m 2‖) :=
                mul_le_mul_of_nonneg_right (L.le_opNorm (m 0)) (by positivity)
              _ = ‖L‖ * (‖m 0‖ * ‖m 1‖ * ‖m 2‖) := by ring)
      map_add' := fun L₁ L₂ => by ext m; simp
      map_smul' := fun c L => by ext m; simp }
  { toLinearMap := f
    cont := AddMonoidHomClass.continuous_of_bound f 1 (fun L => by
      rw [one_mul]
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg L) fun m => ?_
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, MultilinearMap.coe_mkContinuous,
        MultilinearMap.coe_mk, Fin.prod_univ_three]
      have h1 := (L (m 0)).le_opNorm ![m 1, m 2]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      calc ‖L (m 0) ![m 1, m 2]‖ ≤ ‖L (m 0)‖ * (‖m 1‖ * ‖m 2‖) := h1
        _ ≤ (‖L‖ * ‖m 0‖) * (‖m 1‖ * ‖m 2‖) :=
          mul_le_mul_of_nonneg_right (L.le_opNorm (m 0)) (by positivity)
        _ = ‖L‖ * (‖m 0‖ * ‖m 1‖ * ‖m 2‖) := by ring) }

omit [CompleteSpace V] [ProperSpace V] in
@[simp]
lemma dvToCMM3_apply (L : V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ)
    (m : Fin 3 → V) : (dvToCMM3 (V := V)) L m = L (m 0) ![m 1, m 2] := rfl

omit [CompleteSpace V] [ProperSpace V] in
/-- Bilinear pairing `(v, Γ) ↦ (m ↦ v ![Γ (m 0) (m 1), m 2])` as a 3-multilinear map. -/
def compLeftCMM3 (v : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ)
    (Γ : V →L[ℝ] V →L[ℝ] V) : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ :=
  MultilinearMap.mkContinuous
    ({ toFun := fun m => v ![Γ (m 0) (m 1), m 2]
       map_update_add' := fun m i x y => by
         fin_cases i
         · have h := v.map_update_add ![Γ x (m 1), m 2] 0 (Γ x (m 1)) (Γ y (m 1))
           have h0 : Function.update (![Γ x (m 1), m 2] : Fin 2 → V) 0
               (Γ x (m 1) + Γ y (m 1)) = ![Γ (x + y) (m 1), m 2] := by
             ext j; fin_cases j <;> simp [Function.update, map_add]
           have h1 : Function.update (![Γ x (m 1), m 2] : Fin 2 → V) 0 (Γ x (m 1)) =
               ![Γ x (m 1), m 2] := by ext j; fin_cases j <;> rfl
           have h2 : Function.update (![Γ x (m 1), m 2] : Fin 2 → V) 0 (Γ y (m 1)) =
               ![Γ y (m 1), m 2] := by ext j; fin_cases j <;> rfl
           simp only [Fin.zero_eta, Function.update_self,
             Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (1 : Fin 3) ≠ 0),
             Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (2 : Fin 3) ≠ 0)]
           rwa [h0, h1, h2] at h
         · have h := v.map_update_add ![Γ (m 0) x, m 2] 0 (Γ (m 0) x) (Γ (m 0) y)
           have h0 : Function.update (![Γ (m 0) x, m 2] : Fin 2 → V) 0
               (Γ (m 0) x + Γ (m 0) y) = ![Γ (m 0) (x + y), m 2] := by
             ext j; fin_cases j <;> simp [Function.update, map_add]
           have h1 : Function.update (![Γ (m 0) x, m 2] : Fin 2 → V) 0 (Γ (m 0) x) =
               ![Γ (m 0) x, m 2] := by ext j; fin_cases j <;> rfl
           have h2 : Function.update (![Γ (m 0) x, m 2] : Fin 2 → V) 0 (Γ (m 0) y) =
               ![Γ (m 0) y, m 2] := by ext j; fin_cases j <;> rfl
           simp only [Fin.mk_one, Function.update_self,
             Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (0 : Fin 3) ≠ 1),
             Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (2 : Fin 3) ≠ 1)]
           rwa [h0, h1, h2] at h
         · have h := v.map_update_add ![Γ (m 0) (m 1), x] 1 x y
           have h0 : Function.update (![Γ (m 0) (m 1), x] : Fin 2 → V) 1 (x + y) =
               ![Γ (m 0) (m 1), x + y] := by ext j; fin_cases j <;> rfl
           have h1 : Function.update (![Γ (m 0) (m 1), x] : Fin 2 → V) 1 x =
               ![Γ (m 0) (m 1), x] := by ext j; fin_cases j <;> rfl
           have h2 : Function.update (![Γ (m 0) (m 1), x] : Fin 2 → V) 1 y =
               ![Γ (m 0) (m 1), y] := by ext j; fin_cases j <;> rfl
           simp only [show (⟨2, by norm_num⟩ : Fin 3) = 2 from rfl, Function.update_self,
             Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (0 : Fin 3) ≠ 2),
             Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (1 : Fin 3) ≠ 2)]
           rwa [h0, h1, h2] at h
       map_update_smul' := fun m i c x => by
         fin_cases i
         · have h := v.map_update_smul ![Γ x (m 1), m 2] 0 c (Γ x (m 1))
           have h0 : Function.update (![Γ x (m 1), m 2] : Fin 2 → V) 0
               (c • Γ x (m 1)) = ![Γ (c • x) (m 1), m 2] := by
             ext j; fin_cases j <;> simp [Function.update, map_smul]
           have h1 : Function.update (![Γ x (m 1), m 2] : Fin 2 → V) 0 (Γ x (m 1)) =
               ![Γ x (m 1), m 2] := by ext j; fin_cases j <;> rfl
           simp only [Fin.zero_eta, Function.update_self,
             Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (1 : Fin 3) ≠ 0),
             Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (2 : Fin 3) ≠ 0),
             RingHom.id_apply]
           rwa [h0, h1] at h
         · have h := v.map_update_smul ![Γ (m 0) x, m 2] 0 c (Γ (m 0) x)
           have h0 : Function.update (![Γ (m 0) x, m 2] : Fin 2 → V) 0
               (c • Γ (m 0) x) = ![Γ (m 0) (c • x), m 2] := by
             ext j; fin_cases j <;> simp [Function.update, map_smul]
           have h1 : Function.update (![Γ (m 0) x, m 2] : Fin 2 → V) 0 (Γ (m 0) x) =
               ![Γ (m 0) x, m 2] := by ext j; fin_cases j <;> rfl
           simp only [Fin.mk_one, Function.update_self,
             Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (0 : Fin 3) ≠ 1),
             Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (2 : Fin 3) ≠ 1),
             RingHom.id_apply]
           rwa [h0, h1] at h
         · have h := v.map_update_smul ![Γ (m 0) (m 1), x] 1 c x
           have h0 : Function.update (![Γ (m 0) (m 1), x] : Fin 2 → V) 1 (c • x) =
               ![Γ (m 0) (m 1), c • x] := by ext j; fin_cases j <;> rfl
           have h1 : Function.update (![Γ (m 0) (m 1), x] : Fin 2 → V) 1 x =
               ![Γ (m 0) (m 1), x] := by ext j; fin_cases j <;> rfl
           simp only [show (⟨2, by norm_num⟩ : Fin 3) = 2 from rfl, Function.update_self,
             Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (0 : Fin 3) ≠ 2),
             Function.update_of_ne (Fin.ne_of_val_ne (by norm_num) : (1 : Fin 3) ≠ 2),
             RingHom.id_apply]
           rwa [h0, h1] at h } :
      MultilinearMap (RingHom.id ℝ) (fun _ : Fin 3 => V) ℝ)
    (‖v‖ * ‖Γ‖)
    (fun m => by
      simp only [Fin.prod_univ_three, MultilinearMap.coe_mk]
      have h1 := v.le_opNorm ![Γ (m 0) (m 1), m 2]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      have h2 : ‖Γ (m 0) (m 1)‖ ≤ ‖Γ‖ * ‖m 0‖ * ‖m 1‖ :=
        ((Γ (m 0)).le_opNorm (m 1)).trans
          (mul_le_mul_of_nonneg_right (Γ.le_opNorm (m 0)) (norm_nonneg _))
      calc ‖v ![Γ (m 0) (m 1), m 2]‖ ≤ ‖v‖ * (‖Γ (m 0) (m 1)‖ * ‖m 2‖) := h1
        _ ≤ ‖v‖ * ((‖Γ‖ * ‖m 0‖ * ‖m 1‖) * ‖m 2‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (norm_nonneg _)
        _ = ‖v‖ * ‖Γ‖ * (‖m 0‖ * ‖m 1‖ * ‖m 2‖) := by ring)

omit [CompleteSpace V] [ProperSpace V] in
@[simp]
lemma compLeftCMM3_apply (v : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ)
    (Γ : V →L[ℝ] V →L[ℝ] V) (m : Fin 3 → V) :
    compLeftCMM3 v Γ m = v ![Γ (m 0) (m 1), m 2] := rfl

omit [CompleteSpace V] [ProperSpace V] in
lemma norm_compLeftCMM3_sub_le (v₁ v₂ : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ)
    (Γ₁ Γ₂ : V →L[ℝ] V →L[ℝ] V) :
    ‖compLeftCMM3 v₁ Γ₁ - compLeftCMM3 v₂ Γ₂‖ ≤
      ‖v₁ - v₂‖ * ‖Γ₁‖ + ‖v₂‖ * ‖Γ₁ - Γ₂‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  have hsub : (compLeftCMM3 v₁ Γ₁ - compLeftCMM3 v₂ Γ₂) m =
      (v₁ - v₂) ![Γ₁ (m 0) (m 1), m 2] + v₂ ![(Γ₁ - Γ₂) (m 0) (m 1), m 2] := by
    simp only [sub_apply, compLeftCMM3_apply]
    have hlin := v₂.map_update_sub ![Γ₁ (m 0) (m 1), m 2] 0 (Γ₁ (m 0) (m 1)) (Γ₂ (m 0) (m 1))
    have h0 : Function.update (![Γ₁ (m 0) (m 1), m 2] : Fin 2 → V) 0
        (Γ₁ (m 0) (m 1) - Γ₂ (m 0) (m 1)) = ![Γ₁ (m 0) (m 1) - Γ₂ (m 0) (m 1), m 2] := by
      ext j; fin_cases j <;> rfl
    have h1 : Function.update (![Γ₁ (m 0) (m 1), m 2] : Fin 2 → V) 0 (Γ₁ (m 0) (m 1)) =
        ![Γ₁ (m 0) (m 1), m 2] := by ext j; fin_cases j <;> rfl
    have h2 : Function.update (![Γ₁ (m 0) (m 1), m 2] : Fin 2 → V) 0 (Γ₂ (m 0) (m 1)) =
        ![Γ₂ (m 0) (m 1), m 2] := by ext j; fin_cases j <;> rfl
    rw [h0, h1, h2] at hlin
    linarith
  rw [hsub]
  have hb1 : ‖(v₁ - v₂) ![Γ₁ (m 0) (m 1), m 2]‖ ≤
      ‖v₁ - v₂‖ * ‖Γ₁‖ * ∏ i : Fin 3, ‖m i‖ := by
    have h := (compLeftCMM3 (v₁ - v₂) Γ₁).le_opNorm m
    have hn : ‖compLeftCMM3 (v₁ - v₂) Γ₁‖ ≤ ‖v₁ - v₂‖ * ‖Γ₁‖ :=
      MultilinearMap.mkContinuous_norm_le _ (by positivity) _
    exact h.trans (mul_le_mul_of_nonneg_right hn (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  have hb2 : ‖v₂ ![(Γ₁ - Γ₂) (m 0) (m 1), m 2]‖ ≤
      ‖v₂‖ * ‖Γ₁ - Γ₂‖ * ∏ i : Fin 3, ‖m i‖ := by
    have h := (compLeftCMM3 v₂ (Γ₁ - Γ₂)).le_opNorm m
    have hn : ‖compLeftCMM3 v₂ (Γ₁ - Γ₂)‖ ≤ ‖v₂‖ * ‖Γ₁ - Γ₂‖ :=
      MultilinearMap.mkContinuous_norm_le _ (by positivity) _
    exact h.trans (mul_le_mul_of_nonneg_right hn (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  exact (norm_add_le _ _).trans (by linarith)

omit [CompleteSpace V] [ProperSpace V] in
lemma continuousOn_compLeftCMM3 {s : Set V}
    {v : V → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ}
    {Γ : V → V →L[ℝ] V →L[ℝ] V}
    (hv : ContinuousOn v s)
    (hΓ : ∀ x ∈ s, ∀ ε > 0, ∃ δ > 0, ∀ y ∈ s, dist y x < δ → ‖Γ y - Γ x‖ < ε) :
    ContinuousOn (fun x => compLeftCMM3 (v x) (Γ x)) s := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have h1 := Metric.continuousWithinAt_iff.1 (hv x hx)
    (ε / (2 * (‖Γ x‖ + 1))) (div_pos hε (by positivity))
  have h2 := hΓ x hx
    (min 1 (ε / (2 * (‖v x‖ + 1)))) (lt_min one_pos (div_pos hε (by positivity)))
  obtain ⟨δ₁, hδ₁, hd₁⟩ := h1
  obtain ⟨δ₂, hδ₂, hd₂⟩ := h2
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hxy => ?_⟩
  have hdv : ‖v y - v x‖ < ε / (2 * (‖Γ x‖ + 1)) := by
    simpa [dist_eq_norm] using hd₁ hy (hxy.trans_le (min_le_left _ _))
  have hdΓ_min : ‖Γ y - Γ x‖ < min 1 (ε / (2 * (‖v x‖ + 1))) :=
    hd₂ y hy (hxy.trans_le (min_le_right _ _))
  have hdΓ1 : ‖Γ y - Γ x‖ < 1 := hdΓ_min.trans_le (min_le_left _ _)
  have hdΓ : ‖Γ y - Γ x‖ < ε / (2 * (‖v x‖ + 1)) := hdΓ_min.trans_le (min_le_right _ _)
  have hΓy : ‖Γ y‖ ≤ ‖Γ x‖ + 1 := by
    have htri := norm_add_le (Γ y - Γ x) (Γ x)
    rw [sub_add_cancel] at htri
    linarith
  rw [dist_eq_norm]
  have hbd := norm_compLeftCMM3_sub_le (v y) (v x) (Γ y) (Γ x)
  have ht1 : ‖v y - v x‖ * ‖Γ y‖ < ε / 2 := by
    calc ‖v y - v x‖ * ‖Γ y‖ ≤ ‖v y - v x‖ * (‖Γ x‖ + 1) :=
          mul_le_mul_of_nonneg_left hΓy (norm_nonneg _)
      _ < (ε / (2 * (‖Γ x‖ + 1))) * (‖Γ x‖ + 1) :=
          mul_lt_mul_of_pos_right hdv (by positivity)
      _ = ε / 2 := by field_simp [show ‖Γ x‖ + 1 ≠ 0 by positivity]
  have ht2 : ‖v x‖ * ‖Γ y - Γ x‖ < ε / 2 := by
    calc ‖v x‖ * ‖Γ y - Γ x‖ ≤ (‖v x‖ + 1) * ‖Γ y - Γ x‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (ContinuousLinearMap.opNorm_nonneg _)
      _ < (‖v x‖ + 1) * (ε / (2 * (‖v x‖ + 1))) :=
          mul_lt_mul_of_pos_left hdΓ (by positivity)
      _ = ε / 2 := by field_simp [show ‖v x‖ + 1 ≠ 0 by positivity]
  linarith

omit [CompleteSpace V] [ProperSpace V] in
/-- Swap the two arguments of a 2-multilinear form: `(swapCMM2 v) ![a, b] = v ![b, a]`. -/
def swapCMM2 :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun v => v.domDomCongr (Equiv.swap (0 : Fin 2) 1)
       map_add' := fun v₁ v₂ => by ext m; rfl
       map_smul' := fun c v => by ext m; rfl } :
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ →ₗ[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ)
    1
    (fun v => by
      rw [one_mul]
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg v) fun m => ?_
      have h := v.le_opNorm (fun i => m ((Equiv.swap (0 : Fin 2) 1).symm i))
      simpa [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMultilinearMap.domDomCongr_apply,
        Fin.prod_univ_two, mul_comm] using h)

omit [CompleteSpace V] [ProperSpace V] in
@[simp]
lemma swapCMM2_apply (v : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ) (m : Fin 2 → V) :
    swapCMM2 v m = v (m ∘ ⇑(Equiv.swap (0 : Fin 2) 1).symm) := rfl

omit [CompleteSpace V] [ProperSpace V] in
/-- Full `S₃` symmetrization operator on 3-multilinear forms:
`(sym3CMM M) m = (1 / 6) * ∑ σ : Equiv.Perm (Fin 3), M (m ∘ σ)`. -/
def sym3CMM :
    ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun M =>
        (1 / 6 : ℝ) • ∑ σ : Equiv.Perm (Fin 3), M.domDomCongr σ
       map_add' := fun M₁ M₂ => by
         ext m; simp [Finset.sum_add_distrib, mul_add]
       map_smul' := fun c M => by
         ext m; simp [Finset.mul_sum, mul_left_comm] } :
      ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ →ₗ[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ)
    1
    (fun M => by
      rw [one_mul]
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg M) fun m => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_apply, sum_apply,
        ContinuousMultilinearMap.domDomCongr_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
      have hsum : |∑ σ : Equiv.Perm (Fin 3), M (fun i => m (σ i))| ≤
          ∑ _σ : Equiv.Perm (Fin 3), ‖M‖ * ∏ i : Fin 3, ‖m i‖ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
        have h := M.le_opNorm (fun i => m (σ i))
        have hprod : (∏ i : Fin 3, ‖m (σ i)‖) = ∏ i : Fin 3, ‖m i‖ :=
          Equiv.prod_comp σ fun i => ‖m i‖
        simpa [Real.norm_eq_abs, hprod] using h
      calc (1 / 6 : ℝ) * |∑ σ : Equiv.Perm (Fin 3), M (fun i => m (σ i))|
          ≤ (1 / 6 : ℝ) * ∑ _σ : Equiv.Perm (Fin 3), (‖M‖ * ∏ i : Fin 3, ‖m i‖) :=
            mul_le_mul_of_nonneg_left hsum (by norm_num)
        _ = ‖M‖ * ∏ i : Fin 3, ‖m i‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul]
            ring)

omit [CompleteSpace V] [ProperSpace V] in
lemma sym3CMM_apply (M : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ) (m : Fin 3 → V) :
    sym3CMM M m = (1 / 6 : ℝ) * ∑ σ : Equiv.Perm (Fin 3), M (m ∘ ⇑σ) := by
  change ((1 / 6 : ℝ) • ∑ σ : Equiv.Perm (Fin 3), M.domDomCongr σ) m = _
  simp only [smul_apply, sum_apply, ContinuousMultilinearMap.domDomCongr_apply, smul_eq_mul,
    Function.comp_def]

omit [CompleteSpace V] [ProperSpace V] in
lemma sym3CMM_isSym (M : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ) :
    IsSymMultilinear 3 (sym3CMM M) := by
  intro σ m
  rw [sym3CMM_apply, sym3CMM_apply]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => M (m ∘ ⇑τ))

omit [CompleteSpace V] [ProperSpace V] in
lemma sym3CMM_diag (M : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ) (u : V) :
    sym3CMM M (fun _ => u) = M (fun _ => u) := by
  rw [sym3CMM_apply]
  have hcomp : ∀ σ : Equiv.Perm (Fin 3), ((fun _ : Fin 3 => u) ∘ ⇑σ) = fun _ : Fin 3 => u :=
    fun _ => rfl
  simp only [hcomp, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  ring

omit [CompleteSpace V] [ProperSpace V] in
/-- **Full polarized symmetric conformal covariant derivative** `d^s_{g₀} v` of a `C¹` symmetric
2-tensor potential `(v, Dv)` for the radial conformal metric `g₀ = n(‖x‖)² |dx|²`:
unconditionally symmetric (`IsSymMultilinear 3`) and agreeing identically with D18's
`conformalSymCovDerivDiag 1` on the diagonal `(u, u, u)`. -/
def conformalSymCovDeriv3 (n n' : ℝ → ℝ)
    (v : V → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ)
    (Dv : V → V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ) (x : V) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ :=
  sym3CMM ((dvToCMM3 (V := V)) (Dv x)
    - compLeftCMM3 (v x) (conformalChristoffelBilin n n' x)
    - compLeftCMM3 (swapCMM2 (v x)) (conformalChristoffelBilin n n' x))

omit [CompleteSpace V] [ProperSpace V] in
/-- `conformalSymCovDeriv3` is unconditionally totally symmetric (`IsSymMultilinear 3`). -/
theorem conformalSymCovDeriv3_isSym (n n' : ℝ → ℝ)
    (v : V → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ)
    (Dv : V → V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ) (x : V) :
    IsSymMultilinear 3 (conformalSymCovDeriv3 n n' v Dv x) :=
  sym3CMM_isSym _

omit [CompleteSpace V] [ProperSpace V] in
/-- On the diagonal `(u, u, u)`, `conformalSymCovDeriv3` equals D18's `conformalSymCovDerivDiag 1`
identically whenever `v x` is symmetric! -/
theorem conformalSymCovDeriv3_diag (n n' : ℝ → ℝ)
    {v : V → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ}
    {Dv : V → V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ} {x : V}
    (hv_sym : IsSymMultilinear 2 (v x)) (u : V) :
    conformalSymCovDeriv3 n n' v Dv x (fun _ => u) =
      conformalSymCovDerivDiag 1 n n' v Dv x u := by
  unfold conformalSymCovDeriv3
  rw [sym3CMM_diag]
  simp only [sub_apply, dvToCMM3_apply, compLeftCMM3_apply,
    conformalChristoffelBilin_diag, conformalSymCovDerivDiag]
  have hswap : swapCMM2 (v x) ![conformalChristoffel n n' x u, u] =
      v x ![conformalChristoffel n n' x u, u] := by
    rw [swapCMM2_apply]
    exact hv_sym (Equiv.swap (0 : Fin 2) 1).symm ![conformalChristoffel n n' x u, u]
  have hdiag : (![u, u] : Fin 2 → V) = fun _ : Fin 2 => u := by ext i; fin_cases i <;> rfl
  have hcons : (![conformalChristoffel n n' x u, u] : Fin 2 → V) =
      Fin.cons (conformalChristoffel n n' x u) (fun _ : Fin 1 => u) := by
    ext i; fin_cases i <;> rfl
  rw [hswap, hdiag, hcons]
  push_cast
  ring

omit [CompleteSpace V] [ProperSpace V] in
/-- Explicit evaluation of `conformalSymCovDeriv3` on `(a, b, c)` when `v x` and `Dv x` are
symmetric in their 2-tensor slots! -/
lemma conformalSymCovDeriv3_eval_sym (n n' : ℝ → ℝ)
    {v : V → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ}
    {Dv : V → V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ} {x : V}
    (hv_sym : IsSymMultilinear 2 (v x))
    (hDv_sym : ∀ h : V, IsSymMultilinear 2 (Dv x h)) (a b c : V) :
    let raw : V → V → V → ℝ := fun p q r =>
      Dv x p ![q, r]
        - v x ![conformalChristoffelBilin n n' x p q, r]
        - v x ![conformalChristoffelBilin n n' x p r, q]
    conformalSymCovDeriv3 n n' v Dv x ![a, b, c] =
      (1 / 3 : ℝ) * (raw a b c + raw b c a + raw c a b) := by
  intro raw
  let M := (dvToCMM3 (V := V)) (Dv x)
    - compLeftCMM3 (v x) (conformalChristoffelBilin n n' x)
    - compLeftCMM3 (swapCMM2 (v x)) (conformalChristoffelBilin n n' x)
  have hM_eq : ∀ p q r : V, M ![p, q, r] =
      Dv x p ![q, r] - 2 * v x ![conformalChristoffelBilin n n' x p q, r] := fun p q r => by
    simp only [M, sub_apply, dvToCMM3_apply, compLeftCMM3_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    have hs : swapCMM2 (v x) ![conformalChristoffelBilin n n' x p q, r] =
        v x ![conformalChristoffelBilin n n' x p q, r] := by
      rw [swapCMM2_apply]
      exact hv_sym (Equiv.swap (0 : Fin 2) 1).symm ![conformalChristoffelBilin n n' x p q, r]
    rw [hs]; ring
  have hraw_sum : ∀ p q r : V, M ![p, q, r] + M ![p, r, q] = 2 * raw p q r := fun p q r => by
    rw [hM_eq, hM_eq]
    have hD : Dv x p ![r, q] = Dv x p ![q, r] := by
      have h := hDv_sym p (Equiv.swap (0 : Fin 2) 1) ![q, r]
      have heq : (![q, r] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![r, q] := by
        ext i; fin_cases i <;> rfl
      rwa [heq] at h
    dsimp only [raw]; rw [hD]; ring
  change sym3CMM M ![a, b, c] = _
  rw [sym3CMM_apply]
  have hfin : (∑ σ : Equiv.Perm (Fin 3), M (![a, b, c] ∘ ⇑σ)) =
      (M ![a, b, c] + M ![a, c, b]) + (M ![b, c, a] + M ![b, a, c]) +
        (M ![c, a, b] + M ![c, b, a]) := by
    let s1 : Equiv.Perm (Fin 3) := 1
    let s2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let s3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let s4 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let s5 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
    let s6 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {s1, s2, s3, s4, s5, s6} := by
      decide
    rw [huniv]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      show s1 ≠ s2 by decide, show s1 ≠ s3 by decide, show s1 ≠ s4 by decide,
      show s1 ≠ s5 by decide, show s1 ≠ s6 by decide, show s2 ≠ s3 by decide,
      show s2 ≠ s4 by decide, show s2 ≠ s5 by decide, show s2 ≠ s6 by decide,
      show s3 ≠ s4 by decide, show s3 ≠ s5 by decide, show s3 ≠ s6 by decide,
      show s4 ≠ s5 by decide, show s4 ≠ s6 by decide, show s5 ≠ s6 by decide,
      or_self, not_false_eq_true]
    have e1 : (![a, b, c] ∘ ⇑s1) = ![a, b, c] := by ext i; fin_cases i <;> rfl
    have e2 : (![a, b, c] ∘ ⇑s2) = ![a, c, b] := by ext i; fin_cases i <;> rfl
    have e3 : (![a, b, c] ∘ ⇑s3) = ![b, c, a] := by ext i; fin_cases i <;> rfl
    have e4 : (![a, b, c] ∘ ⇑s4) = ![b, a, c] := by ext i; fin_cases i <;> rfl
    have e5 : (![a, b, c] ∘ ⇑s5) = ![c, a, b] := by ext i; fin_cases i <;> rfl
    have e6 : (![a, b, c] ∘ ⇑s6) = ![c, b, a] := by ext i; fin_cases i <;> rfl
    rw [e1, e2, e3, e4, e5, e6]; ring
  rw [hfin, hraw_sum a b c, hraw_sum b c a, hraw_sum c a b]; ring

omit [CompleteSpace V] [ProperSpace V] in
/-- Continuity of `conformalChristoffelBilin` on any annulus `closedBall 0 R \ ball 0 r₀` where
`n` is positive and `n, n'` are continuous. -/
lemma continuousOn_conformalChristoffelBilin {n n' : ℝ → ℝ} {R r₀ : ℝ} (hr₀0 : 0 < r₀)
    (hn : ContinuousOn n (Icc r₀ R)) (hn' : ContinuousOn n' (Icc r₀ R))
    (hn_pos : ∀ r ∈ Icc r₀ R, 0 < n r) :
    ContinuousOn (conformalChristoffelBilin (V := V) n n')
      (Metric.closedBall (0 : V) R \ Metric.ball 0 r₀) := by
  let A : Set V := Metric.closedBall (0 : V) R \ Metric.ball 0 r₀
  have hmaps : MapsTo (fun x : V => ‖x‖) A (Icc r₀ R) := fun x hx =>
    ⟨by have := hx.2; rwa [Metric.mem_ball, dist_zero_right, not_lt] at this,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1⟩
  have hnx_ne : ∀ x ∈ A, ‖x‖ ≠ 0 := fun x hx => (hr₀0.trans_le (hmaps hx).1).ne'
  have hω : ContinuousOn (fun x : V => ‖x‖⁻¹ • x) A :=
    (continuous_norm.continuousOn.inv₀ hnx_ne).smul continuousOn_id
  have hκ : ContinuousOn (fun x : V => n' ‖x‖ / n ‖x‖) A :=
    (hn'.comp continuous_norm.continuousOn hmaps).div
      (hn.comp continuous_norm.continuousOn hmaps) fun x hx => (hn_pos _ (hmaps hx)).ne'
  have h1 : ContinuousOn
      (fun x : V => (innerBilin (‖x‖⁻¹ • x)).smulRight (ContinuousLinearMap.id ℝ V)) A :=
    ((ContinuousLinearMap.smulRightL ℝ V (V →L[ℝ] V)).flip (ContinuousLinearMap.id ℝ V)
      |>.continuous.comp_continuousOn
      ((innerBilin (V := V)).continuous.comp_continuousOn hω))
  have h2 : ContinuousOn
      (fun x : V => ((innerBilin (‖x‖⁻¹ • x)).smulRight (ContinuousLinearMap.id ℝ V)).flip) A := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.flipₗᵢ ℝ V V V).continuous.comp_continuousOn h1
  have h3 : ContinuousOn
      (fun x : V =>
        ((ContinuousLinearMap.smulRightL ℝ V V).flip (‖x‖⁻¹ • x)).comp
          (innerBilin (V := V))) A := by
    have hlip : Continuous (fun L : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] V) =>
        L.comp (innerBilin (V := V))) :=
      AddMonoidHomClass.continuous_of_bound
        (AddMonoidHom.mk' (fun L : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] V) =>
          L.comp (innerBilin (V := V))) fun L₁ L₂ => ContinuousLinearMap.add_comp _ _ _)
        ‖innerBilin (V := V)‖ fun L => by
          rw [mul_comm]
          exact ContinuousLinearMap.opNorm_comp_le L (innerBilin (V := V))
    exact hlip.comp_continuousOn
      ((ContinuousLinearMap.smulRightL ℝ V V).flip.continuous.comp_continuousOn hω)
  exact hκ.smul ((h1.add h2).sub h3)

omit [CompleteSpace V] [ProperSpace V] in
/-- Continuity of `conformalSymCovDeriv3 n n' v Dv` on any outer shell. -/
lemma continuousOn_conformalSymCovDeriv3 {n n' : ℝ → ℝ} {R r₀ : ℝ} (hr₀0 : 0 < r₀)
    {v : V → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ}
    {Dv : V → V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ}
    (hn : ContinuousOn n (Icc r₀ R)) (hn' : ContinuousOn n' (Icc r₀ R))
    (hn_pos : ∀ r ∈ Icc r₀ R, 0 < n r)
    (hv_c : ContinuousOn v (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hDv_c : ContinuousOn Dv (Metric.closedBall 0 R \ Metric.ball 0 r₀)) :
    ContinuousOn (conformalSymCovDeriv3 n n' v Dv) (Metric.closedBall 0 R \ Metric.ball 0 r₀) := by
  let A : Set V := Metric.closedBall 0 R \ Metric.ball 0 r₀
  have hmaps : MapsTo (fun x : V => ‖x‖) A (Icc r₀ R) := fun x hx =>
    ⟨by have := hx.2; rwa [Metric.mem_ball, dist_zero_right, not_lt] at this,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1⟩
  have hκ_c : ContinuousOn (fun x : V => n' ‖x‖ / n ‖x‖) A :=
    (hn'.comp continuous_norm.continuousOn hmaps).div (hn.comp continuous_norm.continuousOn hmaps)
      fun x hx => (hn_pos _ (hmaps hx)).ne'
  have hω_c : ContinuousOn (fun x : V => ‖x‖⁻¹ • x) A :=
    (continuous_norm.continuousOn.inv₀ fun x hx =>
      (hr₀0.trans_le (hmaps hx).1).ne').smul continuousOn_id
  have hΓ_norm : ∀ x ∈ A, ∀ ε > 0, ∃ δ > 0, ∀ y ∈ A, dist y x < δ →
      ‖conformalChristoffelBilin n n' y - conformalChristoffelBilin n n' x‖ < ε := by
    intro x hx ε hε
    let κ : V → ℝ := fun z => n' ‖z‖ / n ‖z‖
    let ω : V → V := fun z => ‖z‖⁻¹ • z
    have h1 := Metric.continuousWithinAt_iff.1 (hκ_c x hx)
      (ε / (6 * (‖ω x‖ + 1))) (div_pos hε (by positivity))
    have h2 := Metric.continuousWithinAt_iff.1 (hω_c x hx)
      (min 1 (ε / (6 * (|κ x| + 1)))) (lt_min one_pos (div_pos hε (by positivity)))
    obtain ⟨δ₁, hδ₁, hd₁⟩ := h1
    obtain ⟨δ₂, hδ₂, hd₂⟩ := h2
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hxy => ?_⟩
    have hdκ : |κ y - κ x| < ε / (6 * (‖ω x‖ + 1)) := by
      simpa [Real.dist_eq] using hd₁ hy (hxy.trans_le (min_le_left _ _))
    have hdω_min : ‖ω y - ω x‖ < min 1 (ε / (6 * (|κ x| + 1))) := by
      simpa [dist_eq_norm] using hd₂ hy (hxy.trans_le (min_le_right _ _))
    have hdω1 : ‖ω y - ω x‖ < 1 := hdω_min.trans_le (min_le_left _ _)
    have hdω : ‖ω y - ω x‖ < ε / (6 * (|κ x| + 1)) := hdω_min.trans_le (min_le_right _ _)
    have hωy : ‖ω y‖ ≤ ‖ω x‖ + 1 := by
      have ht := norm_add_le (ω y - ω x) (ω x); rw [sub_add_cancel] at ht; linarith
    have htri3 : ∀ u a b : V,
        ‖inner ℝ u a • b + inner ℝ u b • a - inner ℝ a b • u‖ ≤ 3 * ‖u‖ * ‖a‖ * ‖b‖ := by
      intro u a b
      have hA : ‖inner ℝ u a • b‖ ≤ ‖u‖ * ‖a‖ * ‖b‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm u a) (norm_nonneg _)
      have hB : ‖inner ℝ u b • a‖ ≤ ‖u‖ * ‖a‖ * ‖b‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |inner ℝ u b| * ‖a‖ ≤ (‖u‖ * ‖b‖) * ‖a‖ :=
              mul_le_mul_of_nonneg_right (abs_real_inner_le_norm u b) (norm_nonneg _)
          _ = ‖u‖ * ‖a‖ * ‖b‖ := by ring
      have hC : ‖inner ℝ a b • u‖ ≤ ‖u‖ * ‖a‖ * ‖b‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |inner ℝ a b| * ‖u‖ ≤ (‖a‖ * ‖b‖) * ‖u‖ :=
              mul_le_mul_of_nonneg_right (abs_real_inner_le_norm a b) (norm_nonneg _)
          _ = ‖u‖ * ‖a‖ * ‖b‖ := by ring
      calc ‖inner ℝ u a • b + inner ℝ u b • a - inner ℝ a b • u‖
          ≤ ‖inner ℝ u a • b + inner ℝ u b • a‖ + ‖inner ℝ a b • u‖ := norm_sub_le _ _
        _ ≤ ‖inner ℝ u a • b‖ + ‖inner ℝ u b • a‖ + ‖inner ℝ a b • u‖ := by
            linarith [norm_add_le (inner ℝ u a • b) (inner ℝ u b • a)]
        _ ≤ 3 * ‖u‖ * ‖a‖ * ‖b‖ := by linarith
    have hbound : ‖conformalChristoffelBilin n n' y - conformalChristoffelBilin n n' x‖ ≤
        3 * |κ y - κ x| * ‖ω y‖ + 3 * |κ x| * ‖ω y - ω x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
      simp only [sub_apply, conformalChristoffelBilin_apply]
      have hdecomp :
          κ y • (inner ℝ (ω y) a • b + inner ℝ (ω y) b • a - inner ℝ a b • ω y) -
            κ x • (inner ℝ (ω x) a • b + inner ℝ (ω x) b • a - inner ℝ a b • ω x) =
          (κ y - κ x) • (inner ℝ (ω y) a • b + inner ℝ (ω y) b • a - inner ℝ a b • ω y) +
            κ x • (inner ℝ (ω y - ω x) a • b + inner ℝ (ω y - ω x) b • a -
              inner ℝ a b • (ω y - ω x)) := by
        simp only [inner_sub_left]; module
      change ‖κ y • (inner ℝ (ω y) a • b + inner ℝ (ω y) b • a - inner ℝ a b • ω y) -
        κ x • (inner ℝ (ω x) a • b + inner ℝ (ω x) b • a - inner ℝ a b • ω x)‖ ≤ _
      rw [hdecomp]
      have hI : ‖(κ y - κ x) •
          (inner ℝ (ω y) a • b + inner ℝ (ω y) b • a - inner ℝ a b • ω y)‖ ≤
          |κ y - κ x| * (3 * ‖ω y‖ * ‖a‖ * ‖b‖) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (htri3 (ω y) a b) (abs_nonneg _)
      have hII : ‖κ x •
          (inner ℝ (ω y - ω x) a • b + inner ℝ (ω y - ω x) b • a -
            inner ℝ a b • (ω y - ω x))‖ ≤
          |κ x| * (3 * ‖ω y - ω x‖ * ‖a‖ * ‖b‖) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (htri3 (ω y - ω x) a b) (abs_nonneg _)
      exact (norm_add_le _ _).trans (by linarith)
    have ht1 : 3 * |κ y - κ x| * ‖ω y‖ < ε / 2 := by
      calc 3 * |κ y - κ x| * ‖ω y‖ ≤ 3 * |κ y - κ x| * (‖ω x‖ + 1) :=
            mul_le_mul_of_nonneg_left hωy (by positivity)
        _ < 3 * (ε / (6 * (‖ω x‖ + 1))) * (‖ω x‖ + 1) := by
            have := mul_lt_mul_of_pos_left hdκ (show (0 : ℝ) < 3 by norm_num)
            exact mul_lt_mul_of_pos_right this (by positivity)
        _ = ε / 2 := by field_simp [show ‖ω x‖ + 1 ≠ 0 by positivity]; ring
    have ht2 : 3 * |κ x| * ‖ω y - ω x‖ < ε / 2 := by
      calc 3 * |κ x| * ‖ω y - ω x‖ ≤ 3 * (|κ x| + 1) * ‖ω y - ω x‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (ω y - ω x))
        _ < 3 * (|κ x| + 1) * (ε / (6 * (|κ x| + 1))) :=
            mul_lt_mul_of_pos_left hdω (by positivity)
        _ = ε / 2 := by field_simp [show |κ x| + 1 ≠ 0 by positivity]; ring
    linarith
  have h1 := (dvToCMM3 (V := V)).continuous.comp_continuousOn hDv_c
  have h2 := continuousOn_compLeftCMM3 hv_c hΓ_norm
  have h3 := continuousOn_compLeftCMM3
    ((swapCMM2 (V := V)).continuous.comp_continuousOn hv_c) hΓ_norm
  exact (sym3CMM (V := V)).continuous.comp_continuousOn ((h1.sub h2).sub h3)

/-! ## Section 2: Parametric Shell-Integral Calculus (Zero `n''`, Exact `C^k` in `y`) -/

omit [CompleteSpace V] [ProperSpace V] in
/-- Unit radial direction `hat y = ‖y‖⁻¹ • y`. -/
def radHat (y : V) : V := ‖y‖⁻¹ • y

omit [CompleteSpace V] [ProperSpace V] in
/-- Orthogonal projection `radProj y u = u - ⟨hat y, u⟩ • hat y` onto `(hat y)⊥`. -/
def radProj (y : V) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V - (innerBilin (radHat y)).smulRight (radHat y)

omit [CompleteSpace V] [ProperSpace V] in
lemma radHat_norm {y : V} (hy : y ≠ 0) : ‖radHat y‖ = 1 := by
  rw [radHat, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg y)),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]

omit [CompleteSpace V] [ProperSpace V] in
lemma radHat_smul_pos {y : V} {c : ℝ} (hc : 0 < c) : radHat (c • y) = radHat y := by
  simp only [radHat, norm_smul, Real.norm_of_nonneg hc.le, mul_inv_rev, smul_smul]
  rw [mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

omit [CompleteSpace V] [ProperSpace V] in
lemma radProj_apply (y u : V) : radProj y u = u - inner ℝ (radHat y) u • radHat y := by
  simp [radProj]

omit [CompleteSpace V] [ProperSpace V] in
lemma radProj_self {y : V} (hy : y ≠ 0) : radProj y (radHat y) = 0 := by
  rw [radProj_apply, real_inner_self_eq_norm_sq, radHat_norm hy, one_pow, one_smul, sub_self]

omit [CompleteSpace V] [ProperSpace V] in
lemma radProj_of_orth {y w : V} (hw : inner ℝ (radHat y) w = 0) : radProj y w = w := by
  rw [radProj_apply, hw, zero_smul, sub_zero]

omit [CompleteSpace V] [ProperSpace V] in
lemma radProj_smul_pos {y : V} {c : ℝ} (hc : 0 < c) : radProj (c • y) = radProj y := by
  simp only [radProj, radHat_smul_pos hc]

omit [CompleteSpace V] [ProperSpace V] in
lemma hasFDerivAt_norm_of_ne_zero {x : V} (hx : x ≠ 0) :
    HasFDerivAt (fun z : V => ‖z‖) (innerBilin (radHat x)) x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 := (Real.hasDerivAt_sqrt (sq_pos_of_pos hnx).ne').comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hfn : ((fun t : ℝ => √t) ∘ fun z : V => ‖z‖ ^ 2) = fun z : V => ‖z‖ := by
    funext z; exact Real.sqrt_sq (norm_nonneg z)
  have hdf : (1 / (2 * √(‖x‖ ^ 2))) • (2 : ℕ) • innerSL ℝ x = innerBilin (radHat x) := by
    rw [innerBilin_eq_innerSL, radHat, Real.sqrt_sq hnx.le, two_smul, smul_add, ← add_smul,
      map_smul]
    congr 1; field_simp [hnx.ne']; ring
  rwa [hfn, hdf] at h1

omit [CompleteSpace V] [ProperSpace V] in
lemma hasFDerivAt_radHat {x : V} (hx : x ≠ 0) :
    HasFDerivAt (radHat : V → V) (‖x‖⁻¹ • radProj x) x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hinv : HasFDerivAt (fun z : V => ‖z‖⁻¹) (-((‖x‖ ^ 2)⁻¹ • innerBilin (radHat x))) x := by
    have h := (hasDerivAt_inv hnx.ne').comp_hasFDerivAt x (hasFDerivAt_norm_of_ne_zero hx)
    simpa [Function.comp_def, neg_smul] using h
  have hsm := hinv.fun_smul (hasFDerivAt_id x)
  refine hsm.congr_fderiv ?_
  ext w
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, neg_apply, radProj_apply, innerBilin_apply, id_eq,
    smul_eq_mul]
  rw [radHat, smul_sub, smul_smul, sub_eq_add_neg, neg_smul]
  congr 2
  rw [inner_smul_left, RCLike.conj_to_real, smul_smul]
  congr 1
  field_simp [hnx.ne']

omit [CompleteSpace V] [ProperSpace V] in
lemma contDiffAt_radHat {x : V} (hx : x ≠ 0) : ContDiffAt ℝ ⊤ (radHat : V → V) x :=
  (contDiffAt_id.norm ℝ hx |>.inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_id

omit [CompleteSpace V] [ProperSpace V] in
lemma contDiffAt_radProj {x : V} (hx : x ≠ 0) : ContDiffAt ℝ ⊤ (radProj : V → V →L[ℝ] V) x := by
  have h1 : ContDiffAt ℝ ⊤ (fun z : V => innerBilin (radHat z)) x :=
    (innerBilin (V := V)).contDiff.contDiffAt.comp x (contDiffAt_radHat hx)
  have h2 : ContDiffAt ℝ ⊤ (fun z : V => (innerBilin (radHat z)).smulRight (radHat z)) x := by
    change ContDiffAt ℝ ⊤
      (fun z : V => ContinuousLinearMap.smulRightL ℝ V V (innerBilin (radHat z)) (radHat z)) x
    exact ((ContinuousLinearMap.smulRightL ℝ V V).contDiff.contDiffAt.comp x h1).clm_apply
      (contDiffAt_radHat hx)
  exact contDiffAt_const.sub h2

omit [CompleteSpace V] [ProperSpace V] in
/-- Recursive `C^k` differentiability in the spatial parameter `y ∈ {z : V | z ≠ 0}` uniformly
with joint continuity in `(y, r) ∈ {z : V | z ≠ 0} ×ˢ Icc r₀ R` (requiring **zero** `r`-derivatives
on the radial weights!). -/
def HasParamDerivUpTo {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (k : ℕ) → (V → ℝ → E) → ℝ → ℝ → Prop
  | 0, F, r₀, R => ContinuousOn F.uncurry ({y : V | y ≠ 0} ×ˢ Icc r₀ R)
  | k + 1, F, r₀, R =>
      ContinuousOn F.uncurry ({y : V | y ≠ 0} ×ˢ Icc r₀ R) ∧
      (∀ r ∈ Icc r₀ R, DifferentiableOn ℝ (fun y => F y r) {y : V | y ≠ 0}) ∧
      HasParamDerivUpTo k (fun y r => fderiv ℝ (fun z => F z r) y) r₀ R

omit [InnerProductSpace ℝ V] [CompleteSpace V] [ProperSpace V] in
private lemma isOpen_ne_zero : IsOpen ({y : V | y ≠ 0} : Set V) := isOpen_ne

omit [CompleteSpace V] [ProperSpace V] in
/-- Any function `F : V → ℝ → E` whose uncurried form is `ContDiffAt ℝ k` at every point of
`{y | y ≠ 0} ×ˢ Icc r₀ R` satisfies `HasParamDerivUpTo k F r₀ R`. -/
private lemma hasParamDerivUpTo_of_contDiffAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {F : V → ℝ → E} {r₀ R : ℝ}
    (hF : ∀ p ∈ ({y : V | y ≠ 0} : Set V) ×ˢ Icc r₀ R, ContDiffAt ℝ k F.uncurry p) :
    HasParamDerivUpTo k F r₀ R := by
  induction k generalizing E with
  | zero =>
    intro p hp; exact (hF p hp).continuousAt.continuousWithinAt
  | succ k ih =>
    refine ⟨fun p hp => (hF p hp).continuousAt.continuousWithinAt, ?_, ?_⟩
    · intro r hr y hy
      have hd := ((hF (y, r) ⟨hy, hr⟩).differentiableAt (by simp)).comp y
        ((differentiableAt_id : DifferentiableAt ℝ id y).prodMk (differentiableAt_const r))
      exact hd.differentiableWithinAt
    · apply ih
      intro p hp
      have hfd : ContDiffAt ℝ k (fderiv ℝ F.uncurry) p := (hF p hp).fderiv_right_succ
      have hcomp : ContDiffAt ℝ k
          (fun q : V × ℝ => (fderiv ℝ F.uncurry q).comp (ContinuousLinearMap.inl ℝ V ℝ)) p := by
        let L : ((V × ℝ) →L[ℝ] E) →L[ℝ] (V →L[ℝ] E) :=
          (ContinuousLinearMap.compL ℝ V (V × ℝ) E).flip (ContinuousLinearMap.inl ℝ V ℝ)
        change ContDiffAt ℝ k (fun q : V × ℝ => L (fderiv ℝ F.uncurry q)) p
        exact L.contDiff.contDiffAt.comp p hfd
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [(hF p hp).eventually (by simp)] with q hq
      have h1 : HasFDerivAt F.uncurry (fderiv ℝ F.uncurry q) q :=
        (hq.differentiableAt (by simp)).hasFDerivAt
      have h2 : HasFDerivAt (fun z : V => (z, q.2)) (ContinuousLinearMap.inl ℝ V ℝ) q.1 := by
        simpa [ContinuousLinearMap.inl] using
          (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
      exact (h1.comp q.1 h2).fderiv

omit [CompleteSpace V] [ProperSpace V] in
private lemma hasParamDerivUpTo_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {A B : V → ℝ → E} {r₀ R : ℝ}
    (hAB : ∀ y ∈ ({z : V | z ≠ 0} : Set V), ∀ r ∈ Icc r₀ R, A y r = B y r)
    (hB : HasParamDerivUpTo k B r₀ R) : HasParamDerivUpTo k A r₀ R := by
  induction k generalizing E with
  | zero => exact hB.congr fun p hp => hAB p.1 hp.1 p.2 hp.2
  | succ k ih =>
    obtain ⟨hBc, hBd, hB'⟩ := hB
    refine ⟨hBc.congr fun p hp => hAB p.1 hp.1 p.2 hp.2, ?_, ?_⟩
    · intro r hr y hy
      have h1 := (hBd r hr y hy).differentiableAt (isOpen_ne_zero.mem_nhds hy)
      refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [isOpen_ne_zero.mem_nhds hy] with z hz using hAB z hz r hr
    · refine ih (fun y hy r hr => Filter.EventuallyEq.fderiv_eq ?_) hB'
      filter_upwards [isOpen_ne_zero.mem_nhds hy] with z hz using hAB z hz r hr

omit [CompleteSpace V] [ProperSpace V] in
private lemma hasParamDerivUpTo_pred {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {F : V → ℝ → E} {r₀ R : ℝ}
    (hF : HasParamDerivUpTo (k + 1) F r₀ R) : HasParamDerivUpTo k F r₀ R := by
  induction k generalizing E with
  | zero => exact hF.1
  | succ k ih => exact ⟨hF.1, hF.2.1, ih hF.2.2⟩

omit [CompleteSpace V] [ProperSpace V] in
private lemma hasParamDerivUpTo_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {F : V → ℝ → E} {r₀ R : ℝ} (hF : HasParamDerivUpTo k F r₀ R) :
    ContinuousOn F.uncurry (({y : V | y ≠ 0} : Set V) ×ˢ Icc r₀ R) := by
  cases k with
  | zero => exact hF
  | succ _ => exact hF.1

omit [CompleteSpace V] [ProperSpace V] in
private lemma hasParamDerivUpTo_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {F G : V → ℝ → E} {r₀ R : ℝ}
    (hF : HasParamDerivUpTo k F r₀ R) (hG : HasParamDerivUpTo k G r₀ R) :
    HasParamDerivUpTo k (fun y r => F y r + G y r) r₀ R := by
  induction k generalizing E with
  | zero => exact hF.add hG
  | succ k ih =>
    obtain ⟨hFc, hFd, hF'⟩ := hF
    obtain ⟨hGc, hGd, hG'⟩ := hG
    refine ⟨hFc.add hGc, fun r hr => (hFd r hr).add (hGd r hr), ?_⟩
    refine hasParamDerivUpTo_congr k (fun y hy r hr => ?_) (ih hF' hG')
    exact (((hFd r hr y hy).differentiableAt (isOpen_ne_zero.mem_nhds hy)).hasFDerivAt.add
      ((hGd r hr y hy).differentiableAt (isOpen_ne_zero.mem_nhds hy)).hasFDerivAt).fderiv

omit [CompleteSpace V] [ProperSpace V] in
private lemma hasParamDerivUpTo_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {F G : V → ℝ → E} {r₀ R : ℝ}
    (hF : HasParamDerivUpTo k F r₀ R) (hG : HasParamDerivUpTo k G r₀ R) :
    HasParamDerivUpTo k (fun y r => F y r - G y r) r₀ R := by
  induction k generalizing E with
  | zero => exact hF.sub hG
  | succ k ih =>
    obtain ⟨hFc, hFd, hF'⟩ := hF
    obtain ⟨hGc, hGd, hG'⟩ := hG
    refine ⟨hFc.sub hGc, fun r hr => (hFd r hr).sub (hGd r hr), ?_⟩
    refine hasParamDerivUpTo_congr k (fun y hy r hr => ?_) (ih hF' hG')
    exact (((hFd r hr y hy).differentiableAt (isOpen_ne_zero.mem_nhds hy)).hasFDerivAt.sub
      ((hGd r hr y hy).differentiableAt (isOpen_ne_zero.mem_nhds hy)).hasFDerivAt).fderiv

omit [CompleteSpace V] [ProperSpace V] in
private lemma hasParamDerivUpTo_clm_comp {E₁ E₂ : Type} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (k : ℕ) (L : E₁ →L[ℝ] E₂) {F : V → ℝ → E₁} {r₀ R : ℝ}
    (hF : HasParamDerivUpTo k F r₀ R) :
    HasParamDerivUpTo k (fun y r => L (F y r)) r₀ R := by
  induction k generalizing E₁ E₂ with
  | zero => exact L.continuous.comp_continuousOn hF
  | succ k ih =>
    obtain ⟨hFc, hFd, hF'⟩ := hF
    refine ⟨L.continuous.comp_continuousOn hFc,
      fun r hr y hy => (L.differentiableAt.comp y
        ((hFd r hr y hy).differentiableAt (isOpen_ne_zero.mem_nhds hy))).differentiableWithinAt,
      ?_⟩
    refine hasParamDerivUpTo_congr k (fun y hy r hr => ?_)
      (ih ((ContinuousLinearMap.compL ℝ V E₁ E₂) L) hF')
    exact (L.hasFDerivAt.comp y
      ((hFd r hr y hy).differentiableAt (isOpen_ne_zero.mem_nhds hy)).hasFDerivAt).fderiv

omit [CompleteSpace V] [ProperSpace V] in
private lemma hasParamDerivUpTo_smul_rad {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {ψ : ℝ → ℝ} {F : V → ℝ → E} {r₀ R : ℝ}
    (hψ : ContinuousOn ψ (Icc r₀ R)) (hF : HasParamDerivUpTo k F r₀ R) :
    HasParamDerivUpTo k (fun y r => ψ r • F y r) r₀ R := by
  have hψ_s : ContinuousOn (fun p : V × ℝ => ψ p.2) (({y : V | y ≠ 0} : Set V) ×ˢ Icc r₀ R) :=
    hψ.comp continuousOn_snd fun _ hp => hp.2
  induction k generalizing E with
  | zero => exact hψ_s.smul hF
  | succ k ih =>
    obtain ⟨hFc, hFd, hF'⟩ := hF
    refine ⟨hψ_s.smul hFc, fun r hr => (hFd r hr).const_smul (ψ r), ?_⟩
    refine hasParamDerivUpTo_congr k (fun y hy r hr => ?_) (ih hF')
    exact ((hFd r hr y hy).differentiableAt (isOpen_ne_zero.mem_nhds hy)
      |>.hasFDerivAt.const_smul (ψ r)).fderiv

omit [CompleteSpace V] [ProperSpace V] in
private lemma hasParamDerivUpTo_bilin {E₁ E₂ E₃ : Type} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    (k : ℕ) (L : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {A : V → ℝ → E₁} {B : V → ℝ → E₂} {r₀ R : ℝ}
    (hA : HasParamDerivUpTo k A r₀ R) (hB : HasParamDerivUpTo k B r₀ R) :
    HasParamDerivUpTo k (fun y r => L (A y r) (B y r)) r₀ R := by
  induction k generalizing E₁ E₂ E₃ with
  | zero => exact (L.continuous.comp_continuousOn hA).clm_apply hB
  | succ k ih =>
    obtain ⟨hAc, hAd, hA'⟩ := hA
    obtain ⟨hBc, hBd, hB'⟩ := hB
    refine ⟨(L.continuous.comp_continuousOn hAc).clm_apply hBc, ?_, ?_⟩
    · intro r hr y hy
      have ha := (hAd r hr y hy).differentiableAt (isOpen_ne_zero.mem_nhds hy)
      have hb := (hBd r hr y hy).differentiableAt (isOpen_ne_zero.mem_nhds hy)
      exact ((L.differentiableAt.comp y ha).clm_apply hb).differentiableWithinAt
    · have hA_k := hasParamDerivUpTo_pred k ⟨hAc, hAd, hA'⟩
      have hB_k := hasParamDerivUpTo_pred k ⟨hBc, hBd, hB'⟩
      have hterm1 : HasParamDerivUpTo k
          (fun y r => (L.flip (B y r)).comp (fderiv ℝ (fun z => A z r) y)) r₀ R :=
        ih (ContinuousLinearMap.compL ℝ V E₁ E₃)
          (hasParamDerivUpTo_clm_comp k L.flip hB_k) hA'
      have hterm2 : HasParamDerivUpTo k
          (fun y r => (L (A y r)).comp (fderiv ℝ (fun z => B z r) y)) r₀ R :=
        ih (ContinuousLinearMap.compL ℝ V E₂ E₃)
          (hasParamDerivUpTo_clm_comp k L hA_k) hB'
      refine hasParamDerivUpTo_congr k (fun y hy r hr => ?_)
        (hasParamDerivUpTo_add k hterm1 hterm2)
      have ha := ((hAd r hr y hy).differentiableAt (isOpen_ne_zero.mem_nhds hy)).hasFDerivAt
      have hb := ((hBd r hr y hy).differentiableAt (isOpen_ne_zero.mem_nhds hy)).hasFDerivAt
      have hclm := (L.hasFDerivAt.comp y ha).clm_apply hb
      have hclm' : HasFDerivAt (fun z => L (A z r) (B z r))
          ((L.flip (B y r)).comp (fderiv ℝ (fun z => A z r) y) +
            (L (A y r)).comp (fderiv ℝ (fun z => B z r) y)) y := by
        refine hclm.congr_fderiv ?_
        ext w; simp [add_comm]
      exact hclm'.fderiv

omit [CompleteSpace V] [ProperSpace V] in
private lemma hasParamDerivUpTo_comp_spatial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {g : V → V} {F : V → ℝ → E} {r₀ R : ℝ}
    (hg_maps : MapsTo g {y : V | y ≠ 0} {y : V | y ≠ 0})
    (hg_cd : ∀ y : V, y ≠ 0 → ContDiffAt ℝ ⊤ g y)
    (hF : HasParamDerivUpTo k F r₀ R) :
    HasParamDerivUpTo k (fun y r => F (g y) r) r₀ R := by
  have hmap : ContinuousOn (fun p : V × ℝ => (g p.1, p.2))
      (({y : V | y ≠ 0} : Set V) ×ˢ Icc r₀ R) :=
    ContinuousOn.prodMk
      (fun p hp => ((hg_cd p.1 hp.1).continuousAt.comp continuousAt_fst).continuousWithinAt)
      continuousOn_snd
  induction k generalizing E with
  | zero => exact hF.comp hmap fun p hp => ⟨hg_maps hp.1, hp.2⟩
  | succ k ih =>
    obtain ⟨hFc, hFd, hF'⟩ := hF
    have hdiff : ∀ r ∈ Icc r₀ R, DifferentiableOn ℝ (fun y => F (g y) r) {y : V | y ≠ 0} :=
      fun r hr y hy =>
        (((hFd r hr (g y) (hg_maps hy)).differentiableAt
          (isOpen_ne_zero.mem_nhds (hg_maps hy))).comp
          y ((hg_cd y hy).differentiableAt (by simp))).differentiableWithinAt
    refine ⟨hFc.comp hmap fun p hp => ⟨hg_maps hp.1, hp.2⟩, hdiff, ?_⟩
    have hdg : HasParamDerivUpTo k (fun y (_ : ℝ) => fderiv ℝ g y) r₀ R :=
      hasParamDerivUpTo_of_contDiffAt k fun p hp =>
        (((hg_cd p.1 hp.1).fderiv_right (by simp)).of_le le_top).comp p contDiffAt_fst
    have hprod := hasParamDerivUpTo_bilin k (ContinuousLinearMap.compL ℝ V V E) (ih hF') hdg
    refine hasParamDerivUpTo_congr k (fun y hy r hr => ?_) hprod
    have h1 := ((hFd r hr (g y) (hg_maps hy)).differentiableAt
      (isOpen_ne_zero.mem_nhds (hg_maps hy))).hasFDerivAt
    have h2 := ((hg_cd y hy).differentiableAt (by simp)).hasFDerivAt
    exact (h1.comp y h2).fderiv

omit [CompleteSpace V] [InnerProductSpace ℝ V] in
/-- Joint continuity of `(y, r) ↦ ∫ s in r..R, φ s • F y s` on `{y | y ≠ 0} ×ˢ Icc r₀ R`. -/
private lemma continuousOn_shellInt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : ℝ → ℝ} {F : V → ℝ → E} {r₀ R : ℝ}
    (hφ : ContinuousOn φ (Icc r₀ R))
    (hF : ContinuousOn F.uncurry ({y : V | y ≠ 0} ×ˢ Icc r₀ R)) :
    ContinuousOn (fun p : V × ℝ => ∫ s in p.2..R, φ s • F p.1 s)
      (({y : V | y ≠ 0} : Set V) ×ˢ Icc r₀ R) := by
  intro ⟨y₀, r₁⟩ ⟨hy₀, hr₁⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hball_sub⟩ := Metric.isOpen_iff.1 isOpen_ne_zero y₀ hy₀
  let K : Set (V × ℝ) := Metric.closedBall y₀ (δ₀ / 2) ×ˢ Icc r₀ R
  have hK_sub : K ⊆ ({y : V | y ≠ 0} : Set V) ×ˢ Icc r₀ R := fun q hq =>
    ⟨hball_sub (Metric.closedBall_subset_ball (by linarith) hq.1), hq.2⟩
  have hK_comp : IsCompact K := (isCompact_closedBall y₀ (δ₀ / 2)).prod isCompact_Icc
  have hφ_K : ContinuousOn (fun q : V × ℝ => φ q.2) K :=
    hφ.comp continuousOn_snd fun _ hq => hq.2
  have hG_c : ContinuousOn (fun q : V × ℝ => φ q.2 • F q.1 q.2) K := hφ_K.smul (hF.mono hK_sub)
  obtain ⟨M, hM_pos, hM_bd⟩ : ∃ M > 0, ∀ q ∈ K, ‖φ q.2 • F q.1 q.2‖ ≤ M := by
    obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn hG_c
    exact ⟨max B 1, by positivity, fun q hq => (hB q hq).trans (le_max_left _ _)⟩
  have huc := hK_comp.uniformContinuousOn_of_continuous hG_c
  have hL_pos : 0 < (R - r₀) + 1 := by linarith [hr₁.1, hr₁.2]
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / (2 * ((R - r₀) + 1)))
    (div_pos hε (by positivity))
  refine ⟨min (min (δ₀ / 2) η) (ε / (2 * M)),
    lt_min (lt_min (half_pos hδ₀) hη_pos) (div_pos hε (by positivity)), fun ⟨y, r⟩ hmem hdist => ?_⟩
  have hdist' : max (dist y y₀) (dist r r₁) < min (min (δ₀ / 2) η) (ε / (2 * M)) := by
    rwa [Prod.dist_eq] at hdist
  have hdy : dist y y₀ < min (min (δ₀ / 2) η) (ε / (2 * M)) :=
    (le_max_left (dist y y₀) (dist r r₁)).trans_lt hdist'
  have hdr : dist r r₁ < min (min (δ₀ / 2) η) (ε / (2 * M)) :=
    (le_max_right (dist y y₀) (dist r r₁)).trans_lt hdist'
  have hy_cb : y ∈ Metric.closedBall y₀ (δ₀ / 2) :=
    (hdy.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  have hy₀_cb : y₀ ∈ Metric.closedBall y₀ (δ₀ / 2) := Metric.mem_closedBall_self (half_pos hδ₀).le
  have hint_y : ∀ a b, a ∈ Icc r₀ R → b ∈ Icc r₀ R →
      IntervalIntegrable (fun s => φ s • F y s) volume a b := fun a b ha hb =>
    (hG_c.comp (continuousOn_const.prodMk continuousOn_id) fun s hs =>
      ⟨hy_cb, uIcc_subset_Icc ha hb hs⟩).intervalIntegrable
  have hint_y₀ : ∀ a b, a ∈ Icc r₀ R → b ∈ Icc r₀ R →
      IntervalIntegrable (fun s => φ s • F y₀ s) volume a b := fun a b ha hb =>
    (hG_c.comp (continuousOn_const.prodMk continuousOn_id) fun s hs =>
      ⟨hy₀_cb, uIcc_subset_Icc ha hb hs⟩).intervalIntegrable
  have hR_mem : R ∈ Icc r₀ R := ⟨hr₁.1.trans hr₁.2, le_rfl⟩
  have hsplit : (∫ s in r..R, φ s • F y s) - (∫ s in r₁..R, φ s • F y₀ s) =
      (∫ s in r..r₁, φ s • F y s) +
        ∫ s in r₁..R, (φ s • F y s - φ s • F y₀ s) := by
    rw [intervalIntegral.integral_sub (hint_y r₁ R hr₁ hR_mem) (hint_y₀ r₁ R hr₁ hR_mem),
      ← add_sub_assoc, intervalIntegral.integral_add_adjacent_intervals
        (hint_y r r₁ hmem.2 hr₁) (hint_y r₁ R hr₁ hR_mem)]
  rw [dist_eq_norm, hsplit]
  have h1 : ‖∫ s in r..r₁, φ s • F y s‖ ≤ M * |r₁ - r| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs =>
      hM_bd (y, s) ⟨hy_cb, uIcc_subset_Icc hmem.2 hr₁ (Ioc_subset_Icc_self hs)⟩
  have h1_lt : ‖∫ s in r..r₁, φ s • F y s‖ < ε / 2 := by
    have hrr : |r₁ - r| < ε / (2 * M) := by
      rw [abs_sub_comm, ← Real.dist_eq]
      exact hdr.trans_le (min_le_right _ _)
    calc ‖∫ s in r..r₁, φ s • F y s‖ ≤ M * |r₁ - r| := h1
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hrr hM_pos
      _ = ε / 2 := by field_simp [hM_pos.ne']
  have h2 : ‖∫ s in r₁..R, (φ s • F y s - φ s • F y₀ s)‖ ≤
      (ε / (2 * ((R - r₀) + 1))) * |R - r₁| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
      have hsI : s ∈ Icc r₀ R := uIcc_subset_Icc hr₁ hR_mem (Ioc_subset_Icc_self hs)
      have hds : dist (y, s) (y₀, s) < η := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hdy.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hlt := hη (y, s) ⟨hy_cb, hsI⟩ (y₀, s) ⟨hy₀_cb, hsI⟩ hds
      rw [dist_eq_norm] at hlt
      exact hlt.le
  have h2_le : ‖∫ s in r₁..R, (φ s • F y s - φ s • F y₀ s)‖ ≤ ε / 2 := by
    have hRr : |R - r₁| ≤ (R - r₀) + 1 := by
      rw [abs_of_nonneg (sub_nonneg.2 hr₁.2)]; linarith [hr₁.1]
    calc ‖∫ s in r₁..R, (φ s • F y s - φ s • F y₀ s)‖
        ≤ (ε / (2 * ((R - r₀) + 1))) * |R - r₁| := h2
      _ ≤ (ε / (2 * ((R - r₀) + 1))) * ((R - r₀) + 1) :=
        mul_le_mul_of_nonneg_left hRr (by positivity)
      _ = ε / 2 := by field_simp [hL_pos.ne']
  calc ‖(∫ s in r..r₁, φ s • F y s) + ∫ s in r₁..R, (φ s • F y s - φ s • F y₀ s)‖
      ≤ ‖∫ s in r..r₁, φ s • F y s‖ + ‖∫ s in r₁..R, (φ s • F y s - φ s • F y₀ s)‖ :=
        norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le h1_lt h2_le
    _ = ε := add_halves ε

omit [CompleteSpace V] in
/-- Master parametric shell-integral differentiation theorem (ZERO differentiability on `φ`!). -/
private lemma hasParamDerivUpTo_shellInt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (k : ℕ) {φ : ℝ → ℝ} {F : V → ℝ → E} {r₀ R : ℝ}
    (hφ : ContinuousOn φ (Icc r₀ R)) (hF : HasParamDerivUpTo k F r₀ R) :
    HasParamDerivUpTo k (fun y r => ∫ s in r..R, φ s • F y s) r₀ R := by
  induction k generalizing E with
  | zero => exact continuousOn_shellInt hφ hF
  | succ k ih =>
    obtain ⟨hFc, hFd, hF'⟩ := hF
    have hGc := continuousOn_shellInt hφ hFc
    have hhas : ∀ y ∈ ({z : V | z ≠ 0} : Set V), ∀ r ∈ Icc r₀ R,
        HasFDerivAt (fun z => ∫ s in r..R, φ s • F z s)
          (∫ s in r..R, φ s • fderiv ℝ (fun z => F z s) y) y := fun y hy r hr => by
      have hsub : uIcc r R ⊆ Icc r₀ R := uIcc_subset_Icc hr ⟨hr.1.trans hr.2, le_rfl⟩
      have hφ_u : ContinuousOn (fun p : V × ℝ => φ p.2)
          (({z : V | z ≠ 0} : Set V) ×ˢ uIcc r R) :=
        hφ.comp continuousOn_snd fun _ hp => hsub hp.2
      have h1 : ContinuousOn (fun z s => φ s • F z s).uncurry
          (({z : V | z ≠ 0} : Set V) ×ˢ uIcc r R) :=
        hφ_u.smul (hFc.mono (Set.prod_mono Subset.rfl hsub))
      have h2 : ∀ s ∈ uIcc r R, DifferentiableOn ℝ (fun z => φ s • F z s) {z : V | z ≠ 0} :=
        fun s hs => (hFd s (hsub hs)).const_smul (φ s)
      have hfeq : ∀ z ∈ ({w : V | w ≠ 0} : Set V), ∀ s ∈ Icc r₀ R,
          fderiv ℝ (fun w => φ s • F w s) z = φ s • fderiv ℝ (fun w => F w s) z := fun z hz s hs =>
        ((hFd s hs z hz).differentiableAt (isOpen_ne_zero.mem_nhds hz)
          |>.hasFDerivAt.const_smul (φ s)).fderiv
      have h3 : ContinuousOn (fun p : V × ℝ => fderiv ℝ (fun z => φ p.2 • F z p.2) p.1)
          (({z : V | z ≠ 0} : Set V) ×ˢ uIcc r R) :=
        (hφ_u.smul ((hasParamDerivUpTo_cont hF').mono (Set.prod_mono Subset.rfl hsub))).congr
          fun p hp => hfeq p.1 hp.1 p.2 (hsub hp.2)
      have hd := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
        (μ := volume) (isOpen_ne_zero.mem_nhds hy) h1 h2 h3
      have hint_eq : (∫ s in r..R, fderiv ℝ (fun z => φ s • F z s) y) =
          ∫ s in r..R, φ s • fderiv ℝ (fun z => F z s) y :=
        intervalIntegral.integral_congr fun s hs => hfeq y hy s (hsub hs)
      rwa [hint_eq] at hd
    refine ⟨hGc, fun r hr y hy => (hhas y hy r hr).differentiableAt.differentiableWithinAt, ?_⟩
    exact hasParamDerivUpTo_congr k (fun y hy r hr => (hhas y hy r hr).fderiv) (ih hF')

omit [CompleteSpace V] in
/-- Total Fréchet derivative of a diagonalized shell integral
`x ↦ m(‖x‖) • ∫ s in ‖x‖..R, φ s • F x s` on `Metric.ball 0 R \ Metric.closedBall 0 r₀`. -/
private lemma shellInt_diag_hasFDerivAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m m' φ : ℝ → ℝ} {F : V → ℝ → E} {r₀ R : ℝ}
    (hr₀0 : 0 < r₀) (hm_c : ContinuousOn m (Icc r₀ R)) (hm'_c : ContinuousOn m' (Icc r₀ R))
    (hm_d : ∀ r ∈ Ioo r₀ R, HasDerivAt m (m' r) r)
    (hφ : ContinuousOn φ (Icc r₀ R)) (hF : HasParamDerivUpTo 1 F r₀ R) :
    let G : V → ℝ → E := fun y r => m r • ∫ s in r..R, φ s • F y s
    let DG₁ : V → ℝ → (V →L[ℝ] E) := fun y r => fderiv ℝ (fun z => G z r) y
    let DG₂ : V → ℝ → E := fun y r => m' r • (∫ s in r..R, φ s • F y s) - (m r * φ r) • F y r
    ContinuousOn (fun x => DG₁ x ‖x‖ + (innerBilin (radHat x)).smulRight (DG₂ x ‖x‖))
      (Metric.closedBall 0 R \ Metric.ball 0 r₀) ∧
    (∀ x ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r₀,
      HasFDerivAt (fun z => G z ‖z‖)
        (DG₁ x ‖x‖ + (innerBilin (radHat x)).smulRight (DG₂ x ‖x‖)) x) := by
  intro G DG₁ DG₂
  have hG1 : HasParamDerivUpTo 1 G r₀ R :=
    hasParamDerivUpTo_smul_rad 1 hm_c (hasParamDerivUpTo_shellInt 1 hφ hF)
  have hIc : ContinuousOn (fun p : V × ℝ => ∫ s in p.2..R, φ s • F p.1 s)
      (({y : V | y ≠ 0} : Set V) ×ˢ Icc r₀ R) :=
    continuousOn_shellInt hφ hF.1
  have hDG₁_c : ContinuousOn DG₁.uncurry (({y : V | y ≠ 0} : Set V) ×ˢ Icc r₀ R) := hG1.2.2
  have hm'_s : ContinuousOn (fun p : V × ℝ => m' p.2) (({y : V | y ≠ 0} : Set V) ×ˢ Icc r₀ R) :=
    hm'_c.comp continuousOn_snd fun _ hp => hp.2
  have hm_s : ContinuousOn (fun p : V × ℝ => m p.2) (({y : V | y ≠ 0} : Set V) ×ˢ Icc r₀ R) :=
    hm_c.comp continuousOn_snd fun _ hp => hp.2
  have hφ_s : ContinuousOn (fun p : V × ℝ => φ p.2) (({y : V | y ≠ 0} : Set V) ×ˢ Icc r₀ R) :=
    hφ.comp continuousOn_snd fun _ hp => hp.2
  have hDG₂_c : ContinuousOn DG₂.uncurry (({y : V | y ≠ 0} : Set V) ×ˢ Icc r₀ R) :=
    (hm'_s.smul hIc).sub ((hm_s.mul hφ_s).smul hF.1)
  have hA_maps : MapsTo (fun x : V => (x, ‖x‖))
      (Metric.closedBall 0 R \ Metric.ball 0 r₀) (({y : V | y ≠ 0} : Set V) ×ˢ Icc r₀ R) :=
    fun x hx => by
      have hge : r₀ ≤ ‖x‖ := by
        have := hx.2; rwa [Metric.mem_ball, dist_zero_right, not_lt] at this
      have hle : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
      exact ⟨norm_pos_iff.1 (hr₀0.trans_le hge), hge, hle⟩
  have hdiag_c : ContinuousOn (fun x : V => (x, ‖x‖))
      (Metric.closedBall 0 R \ Metric.ball 0 r₀) :=
    continuousOn_id.prodMk continuous_norm.continuousOn
  have hradHat_c : ContinuousOn (radHat : V → V)
      (Metric.closedBall 0 R \ Metric.ball 0 r₀) :=
    (continuous_norm.continuousOn.inv₀ fun x hx =>
      (hA_maps hx).1 |> norm_ne_zero_iff.2).smul continuousOn_id
  refine ⟨(hDG₁_c.comp hdiag_c hA_maps).add
    (((ContinuousLinearMap.smulRightL ℝ V E).continuous.comp_continuousOn
      ((innerBilin (V := V)).continuous.comp_continuousOn hradHat_c)).clm_apply
      (hDG₂_c.comp hdiag_c hA_maps)), ?_⟩
  intro x hx
  have hxr₀ : r₀ < ‖x‖ := by
    have := hx.2; rwa [Metric.mem_closedBall, dist_zero_right, not_le] at this
  have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
  have hx0 : x ≠ 0 := norm_pos_iff.1 (hr₀0.trans hxr₀)
  let U : Set (V × ℝ) := ({y : V | y ≠ 0} : Set V) ×ˢ Ioo r₀ R
  have hU_open : IsOpen U := isOpen_ne_zero.prod isOpen_Ioo
  have hU_mem : (x, ‖x‖) ∈ U := ⟨hx0, hxr₀, hxR⟩
  have hU_sub : U ⊆ ({y : V | y ≠ 0} : Set V) ×ˢ Icc r₀ R :=
    Set.prod_mono Subset.rfl Ioo_subset_Icc_self
  let f₂ : V → ℝ → (ℝ →L[ℝ] E) :=
    fun y r => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (DG₂ y r)
  have df₁ : ∀ᶠ p in 𝓝 (x, ‖x‖), HasFDerivAt (G · p.2) (↿DG₁ p) p.1 := by
    filter_upwards [hU_open.mem_nhds hU_mem] with p hp
    exact ((hG1.2.1 p.2 (Ioo_subset_Icc_self hp.2) p.1 hp.1).differentiableAt
      (isOpen_ne_zero.mem_nhds hp.1)).hasFDerivAt
  have df₂ : ∀ᶠ p in 𝓝 (x, ‖x‖), HasFDerivAt (G p.1 ·) (↿f₂ p) p.2 := by
    filter_upwards [hU_open.mem_nhds hU_mem] with p hp
    have hφF_c : ContinuousOn (fun s => φ s • F p.1 s) (Icc r₀ R) :=
      hφ.smul (hF.1.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨hp.1, hs⟩)
    have hI_d : HasDerivAt (fun r => ∫ s in r..R, φ s • F p.1 s) (-(φ p.2 • F p.1 p.2)) p.2 :=
      intervalIntegral.integral_hasDerivAt_left
        (hφF_c.mono (uIcc_subset_Icc (Ioo_subset_Icc_self hp.2)
          ⟨hp.2.1.le.trans hp.2.2.le, le_rfl⟩)).intervalIntegrable
        ((hφF_c.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo p.2 hp.2)
        (hφF_c.continuousAt (Icc_mem_nhds hp.2.1 hp.2.2))
    have hG_d : HasDerivAt (fun r => G p.1 r) (DG₂ p.1 p.2) p.2 := by
      have h := (hm_d p.2 hp.2).smul hI_d
      refine h.congr_deriv ?_
      dsimp only [DG₂]; rw [smul_neg, smul_smul, sub_eq_add_neg, add_comm]
    exact hG_d.hasFDerivAt
  have cf₁ : ContinuousAt ↿DG₁ (x, ‖x‖) :=
    (hDG₁_c.mono hU_sub).continuousAt (hU_open.mem_nhds hU_mem)
  have cf₂ : ContinuousAt ↿f₂ (x, ‖x‖) :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ E) (1 : ℝ →L[ℝ] ℝ)).continuous.continuousAt.comp
      ((hDG₂_c.mono hU_sub).continuousAt (hU_open.mem_nhds hU_mem))
  have htot := (hasStrictFDerivAt_uncurry_coprod (f := G) (f₁ := DG₁) (f₂ := f₂)
    df₁ df₂ cf₁ cf₂).hasFDerivAt
  have hcomp := htot.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_norm_of_ne_zero hx0))
  refine hcomp.congr_fderiv ?_
  ext w
  simp [f₂, ContinuousLinearMap.coprod_apply]
  rfl

omit [CompleteSpace V] [ProperSpace V] in
/-- For any 0-homogeneous function `G` (`G (c • y) = G y` for `c > 0`) differentiable at `x ≠ 0`:
1. Its directional derivative along `radHat x` is ZERO (`fderiv G x (radHat x) = 0`), AND
2. `‖x‖⁻¹ • fderiv G (radHat x) = fderiv G x`! -/
private lemma fderiv_zero_homog {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : V → E} {x : V} (hx : x ≠ 0)
    (hG_hom : ∀ (c : ℝ), 0 < c → ∀ y : V, y ≠ 0 → G (c • y) = G y)
    (hGd : DifferentiableAt ℝ G x) (hGd_hat : DifferentiableAt ℝ G (radHat x)) :
    fderiv ℝ G x (radHat x) = 0 ∧ ‖x‖⁻¹ • fderiv ℝ G (radHat x) = fderiv ℝ G x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  constructor
  · have hray : HasDerivAt (fun t : ℝ => G (t • x)) 0 (1 : ℝ) := by
      refine (hasDerivAt_const (1 : ℝ) (G x)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
      exact hG_hom t ht x hx
    have hcomp : HasDerivAt (fun t : ℝ => G (t • x)) (fderiv ℝ G x x) (1 : ℝ) := by
      have h1 : HasDerivAt (fun t : ℝ => t • x) x (1 : ℝ) := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
      have hGd' : HasFDerivAt G (fderiv ℝ G x) ((1 : ℝ) • x) := by
        simpa [one_smul] using hGd.hasFDerivAt
      exact hGd'.comp_hasDerivAt (1 : ℝ) h1
    have h0 : fderiv ℝ G x x = 0 := hcomp.unique hray
    rw [radHat, map_smul, h0, smul_zero]
  · have hscale : HasFDerivAt (fun z : V => G (‖x‖⁻¹ • z))
        ((fderiv ℝ G (radHat x)).comp (‖x‖⁻¹ • ContinuousLinearMap.id ℝ V)) x := by
      have h1 : HasFDerivAt (fun z : V => ‖x‖⁻¹ • z) (‖x‖⁻¹ • ContinuousLinearMap.id ℝ V) x :=
        (hasFDerivAt_id x).const_smul ‖x‖⁻¹
      have hGd' : HasFDerivAt G (fderiv ℝ G (radHat x)) (‖x‖⁻¹ • x) := hGd_hat.hasFDerivAt
      exact hGd'.comp x h1
    have heq : (fun z : V => G (‖x‖⁻¹ • z)) =ᶠ[𝓝 x] G := by
      filter_upwards [isOpen_ne_zero.mem_nhds hx] with z hz
      exact hG_hom ‖x‖⁻¹ (inv_pos.2 hnx) z hz
    have h2 : HasFDerivAt G ((fderiv ℝ G (radHat x)).comp (‖x‖⁻¹ • ContinuousLinearMap.id ℝ V)) x :=
      hscale.congr_of_eventuallyEq heq.symm
    have h3 := h2.fderiv
    rw [h3]; ext w; simp


/-! ## Section 3: Exact 3-Stage Closed-Form Triangular Radial-ODE Potential Solver -/

/-- Stage-1 radial integrand `F₁(y, s) = T(s • hat y)(hat y, hat y, hat y)`. -/
def stage1F
    (T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ) (y : V) (s : ℝ) : ℝ :=
  T (s • radHat y) (fun _ => radHat y)

/-- Stage-1 pure-radial potential component
`α(y, r) = -n(r)² ∫_r^R n(s)⁻² T(s • hat y)(hat y, hat y, hat y) ds`. -/
def stage1Alpha (n : ℝ → ℝ) (R : ℝ)
    (T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ) (y : V) (r : ℝ) : ℝ :=
  (-(n r ^ 2)) • ∫ s in r..R, (n s ^ 2)⁻¹ • stage1F T y s

/-- Spatial Fréchet derivative `D₁ α(y, r) : V →L[ℝ] ℝ` of `stage1Alpha`. -/
def stage1D1Alpha (n : ℝ → ℝ) (R : ℝ)
    (T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ) (y : V) (r : ℝ) : V →L[ℝ] ℝ :=
  fderiv ℝ (fun z => stage1Alpha n R T z r) y

/-- Stage-2 mixed radial-tangential integrand `F₂(y, s) : V →L[ℝ] ℝ`:
`F₂(y, s)(u) = 3 T(s • hat y)(hat y, hat y, proj y u) - s⁻¹ D₁α(hat y, s)(proj y u)`. -/
def stage2F (n : ℝ → ℝ) (R : ℝ)
    (T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ) (y : V) (s : ℝ) : V →L[ℝ] ℝ :=
  (3 : ℝ) •
      (((cmm2ToBilin (V := V)) ((cmm3Eval1 (V := V)) (T (s • radHat y)) (radHat y))
        (radHat y)).comp (radProj y)) -
    s⁻¹ • ((stage1D1Alpha n R T (radHat y) s).comp (radProj y))

/-- Stage-2 mixed radial-tangential potential component
`β(y, r) = -(1/2) r n(r)³ ∫_r^R s⁻¹ n(s)⁻³ F₂(y, s) ds : V →L[ℝ] ℝ`. -/
def stage2Beta (n : ℝ → ℝ) (R : ℝ)
    (T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ) (y : V) (r : ℝ) : V →L[ℝ] ℝ :=
  (-(1 / 2 : ℝ) * r * n r ^ 3) • ∫ s in r..R, (s * n s ^ 3)⁻¹ • stage2F n R T y s

/-- Spatial Fréchet derivative `D₁ β(y, r) : V →L[ℝ] (V →L[ℝ] ℝ)` of `stage2Beta`. -/
def stage2D1Beta (n : ℝ → ℝ) (R : ℝ)
    (T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ) (y : V) (r : ℝ) :
    V →L[ℝ] (V →L[ℝ] ℝ) :=
  fderiv ℝ (fun z => stage2Beta n R T z r) y

/-- Stage-3 pure-tangential symmetric bilinear integrand
`F₃(y, s) : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ`. -/
def stage3F (n ρ' : ℝ → ℝ) (R : ℝ)
    (T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ) (y : V) (s : ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ :=
  (bilinToCMM2 (V := V))
    ((3 : ℝ) •
        bilinPrecomp (radProj y)
          ((cmm2ToBilin (V := V)) ((cmm3Eval1 (V := V)) (T (s • radHat y)) (radHat y))) -
      s⁻¹ • bilinPrecompSym (radProj y) (stage2D1Beta n R T (radHat y) s) -
      (2 * (ρ' s / rho n s) * stage1Alpha n R T (radHat y) s) •
        bilinPrecomp (radProj y) (innerBilin (V := V)))

/-- Stage-3 pure-tangential potential component
`B(y, r) = -r² n(r)⁴ ∫_r^R s⁻² n(s)⁻⁴ F₃(y, s) ds : CMM₂`. -/
def stage3B (n ρ' : ℝ → ℝ) (R : ℝ)
    (T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ) (y : V) (r : ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ :=
  (-(r ^ 2 * n r ^ 4)) • ∫ s in r..R, (s ^ 2 * n s ^ 4)⁻¹ • stage3F n ρ' R T y s

/-- **Global explicit 3-stage closed-form symmetric 2-tensor radial-gauge potential**
`v : V → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ` solving
`(d^s_{g₀} v)(x, \hat{r}, ·, ·) = T(x, \hat{r}, ·, ·)` with `v|_{S²_R} = 0`! -/
def order3RadialGaugePot (n ρ' : ℝ → ℝ) (R : ℝ)
    (T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ) (x : V) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ :=
  stage1Alpha n R T x ‖x‖ •
      (tensorProdCMM2 (V := V)) (innerBilin (radHat x)) (innerBilin (radHat x)) +
    (tensorProdCMM2 (V := V)) (innerBilin (radHat x)) (stage2Beta n R T x ‖x‖) +
    (tensorProdCMM2 (V := V)) (stage2Beta n R T x ‖x‖) (innerBilin (radHat x)) +
    stage3B n ρ' R T x ‖x‖

/-- Explicit continuous total Fréchet derivative of `order3RadialGaugePot n ρ' R T`,
valid on ALL of `Metric.closedBall 0 R \ Metric.ball 0 r₀`! -/
def order3RadialGaugePotDeriv (n ρ' : ℝ → ℝ) (R : ℝ)
    (T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ) (x : V) :
    V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ :=
  let r : ℝ := ‖x‖
  let ω : V := radHat x
  let n' : ℝ → ℝ := fun s => (s * ρ' s - rho n s) / s ^ 2
  let κ : ℝ := n' r / n r
  let α : ℝ := stage1Alpha n R T x r
  let β : V →L[ℝ] ℝ := stage2Beta n R T x r
  let B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ := stage3B n ρ' R T x r
  let dα : V →L[ℝ] ℝ :=
    stage1D1Alpha n R T x r + (innerBilin ω).smulRight (2 * κ * α + stage1F T x r)
  let dβ : V →L[ℝ] (V →L[ℝ] ℝ) :=
    stage2D1Beta n R T x r +
      (innerBilin ω).smulRight ((r⁻¹ + 3 * κ) • β + (1 / 2 : ℝ) • stage2F n R T x r)
  let dB : V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ :=
    fderiv ℝ (fun z => stage3B n ρ' R T z r) x +
      (innerBilin ω).smulRight ((2 * r⁻¹ + 4 * κ) • B + stage3F n ρ' R T x r)
  let dω_sl : V →L[ℝ] (V →L[ℝ] ℝ) := (innerBilin (V := V)).comp (r⁻¹ • radProj x)
  let tp := tensorProdCMM2 (V := V)
  let d_ωω : V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ :=
    (tp.flip (innerBilin ω)).comp dω_sl + (tp (innerBilin ω)).comp dω_sl
  let d_t1 : V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ :=
    α • d_ωω + dα.smulRight (tp (innerBilin ω) (innerBilin ω))
  let d_t2 : V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ :=
    (tp.flip β).comp dω_sl + (tp (innerBilin ω)).comp dβ
  let d_t3 : V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ :=
    (tp.flip (innerBilin ω)).comp dβ + (tp β).comp dω_sl
  d_t1 + d_t2 + d_t3 + dB

/-! ### Homogeneity, orthogonality, symmetry, and regularity of the 3-stage solver -/

omit [CompleteSpace V] [ProperSpace V] in
private lemma stage1F_homog {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    {c : ℝ} (hc : 0 < c) {y : V} (s : ℝ) : stage1F T (c • y) s = stage1F T y s := by
  simp only [stage1F, radHat_smul_pos hc]

omit [CompleteSpace V] [ProperSpace V] in
private lemma stage1Alpha_homog {n : ℝ → ℝ} {R : ℝ}
    {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    {c : ℝ} (hc : 0 < c) {y : V} (r : ℝ) :
    stage1Alpha n R T (c • y) r = stage1Alpha n R T y r := by
  simp only [stage1Alpha, stage1F_homog hc]

omit [CompleteSpace V] [ProperSpace V] in
private lemma stage2F_homog {n : ℝ → ℝ} {R : ℝ}
    {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    {c : ℝ} (hc : 0 < c) {y : V} (s : ℝ) :
    stage2F n R T (c • y) s = stage2F n R T y s := by
  simp only [stage2F, radHat_smul_pos hc, radProj_smul_pos hc]

omit [CompleteSpace V] [ProperSpace V] in
private lemma stage2Beta_homog {n : ℝ → ℝ} {R : ℝ}
    {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    {c : ℝ} (hc : 0 < c) {y : V} (r : ℝ) :
    stage2Beta n R T (c • y) r = stage2Beta n R T y r := by
  simp only [stage2Beta, stage2F_homog hc]

omit [CompleteSpace V] [ProperSpace V] in
private lemma stage3F_homog {n ρ' : ℝ → ℝ} {R : ℝ}
    {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    {c : ℝ} (hc : 0 < c) {y : V} (s : ℝ) :
    stage3F n ρ' R T (c • y) s = stage3F n ρ' R T y s := by
  simp only [stage3F, radHat_smul_pos hc, radProj_smul_pos hc]

omit [CompleteSpace V] [ProperSpace V] in
private lemma stage3B_homog {n ρ' : ℝ → ℝ} {R : ℝ}
    {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    {c : ℝ} (hc : 0 < c) {y : V} (r : ℝ) :
    stage3B n ρ' R T (c • y) r = stage3B n ρ' R T y r := by
  simp only [stage3B, stage3F_homog hc]

omit [CompleteSpace V] [ProperSpace V] in
private lemma stage2F_rad_zero {n : ℝ → ℝ} {R : ℝ}
    {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ} {y : V} (hy : y ≠ 0) (s : ℝ) :
    stage2F n R T y s (radHat y) = 0 := by
  simp [stage2F, radProj_self hy, map_zero]

omit [CompleteSpace V] [ProperSpace V] in
private lemma stage3F_rad_left {n ρ' : ℝ → ℝ} {R : ℝ}
    {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    {y : V} (hy : y ≠ 0) (s : ℝ) (u : V) :
    stage3F n ρ' R T y s ![radHat y, u] = 0 := by
  simp [stage3F, bilinPrecomp_apply, bilinPrecompSym_apply, radProj_self hy, map_zero]

omit [CompleteSpace V] [ProperSpace V] in
private lemma stage3F_rad_right {n ρ' : ℝ → ℝ} {R : ℝ}
    {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    {y : V} (hy : y ≠ 0) (s : ℝ) (u : V) :
    stage3F n ρ' R T y s ![u, radHat y] = 0 := by
  simp [stage3F, bilinPrecomp_apply, bilinPrecompSym_apply, radProj_self hy, map_zero]

omit [CompleteSpace V] [ProperSpace V] in
private lemma stage3F_symm {n ρ' : ℝ → ℝ} {R : ℝ}
    {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    {y : V} {s : ℝ} (hT_sym : IsSymMultilinear 3 (T (s • radHat y))) (u₁ u₂ : V) :
    stage3F n ρ' R T y s ![u₁, u₂] = stage3F n ρ' R T y s ![u₂, u₁] := by
  simp only [stage3F, bilinToCMM2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_apply, smul_apply, bilinPrecomp_apply, bilinPrecompSym_apply, cmm2ToBilin_apply,
    cmm3Eval1_apply, innerBilin_apply, smul_eq_mul]
  have hTs : T (s • radHat y) ![radHat y, radProj y u₁, radProj y u₂] =
      T (s • radHat y) ![radHat y, radProj y u₂, radProj y u₁] := by
    have h := hT_sym (Equiv.swap (1 : Fin 3) 2) ![radHat y, radProj y u₁, radProj y u₂]
    have heq : (![radHat y, radProj y u₁, radProj y u₂] ∘ ⇑(Equiv.swap (1 : Fin 3) 2)) =
        ![radHat y, radProj y u₂, radProj y u₁] := by ext i; fin_cases i <;> rfl
    rw [heq] at h
    exact h.symm
  rw [hTs, real_inner_comm (radProj y u₁) (radProj y u₂),
    add_comm (stage2D1Beta n R T (radHat y) s _ _)]

/-- Helper: applying a continuous linear map `L : E →L[ℝ] F` to an interval integral commutes with
integration whenever the integrand is continuous on `uIcc r R`. -/
private lemma clm_apply_intervalIntegral {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {g : ℝ → E} {r R : ℝ} (hg : IntervalIntegrable g volume r R) :
    L (∫ s in r..R, g s) = ∫ s in r..R, L (g s) :=
  (L.intervalIntegral_comp_comm hg).symm

/-- Regularity & radial-derivative package for `n` on `[r₀, R]` from
`IsC2SimpleHerglotzRadial n R`. -/
private lemma herglotz_shell_n_props {n ρ' : ℝ → ℝ} {R r₀ : ℝ}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (_hr₀R : r₀ < R)
    (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R))
    (hm : StrictMonoOn (rho n) (Icc 0 R)) :
    let n' : ℝ → ℝ := fun s => (s * ρ' s - rho n s) / s ^ 2
    (∀ s ∈ Icc r₀ R, 0 < n s) ∧
    ContinuousOn n (Icc r₀ R) ∧
    ContinuousOn n' (Icc r₀ R) ∧
    (∀ s ∈ Ioo r₀ R, HasDerivAt n (n' s) s) := by
  intro n'
  have hsub : Icc r₀ R ⊆ Icc 0 R := Icc_subset_Icc_left hr₀0.le
  have hn_pos : ∀ s ∈ Icc r₀ R, 0 < n s := fun s hs => by
    have hs0 : 0 < s := hr₀0.trans_le hs.1
    have hρpos : 0 < rho n s := by
      have h := hm ⟨le_rfl, hR.le⟩ ⟨hs0.le, hs.2⟩ hs0
      rwa [rho_zero] at h
    exact (mul_pos_iff_of_pos_left hs0).1 hρpos
  have hn_c : ContinuousOn n (Icc r₀ R) := hn.mono hsub
  have hn'_c : ContinuousOn n' (Icc r₀ R) :=
    (((continuousOn_id.mul (hρ'c.mono hsub)).sub (continuousOn_id.mul hn_c)).div
      (continuousOn_id.pow 2) fun s hs => pow_ne_zero 2 (hr₀0.trans_le hs.1).ne')
  refine ⟨hn_pos, hn_c, hn'_c, fun s hs => ?_⟩
  have hs0 : 0 < s := hr₀0.trans hs.1
  have hρ_at : HasDerivAt (rho n) (ρ' s) s :=
    (hρd s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt (Icc_mem_nhds hs0 hs.2)
  have hdiv : HasDerivAt (fun t => rho n t / t) (n' s) s := by
    have h := hρ_at.div (hasDerivAt_id s) hs0.ne'
    refine h.congr_deriv ?_
    dsimp only [n']; simp only [id_eq]; field_simp [hs0.ne']
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs0] with t ht
  simp only [rho, mul_div_cancel_left₀ _ (ne_of_gt ht)]

omit [CompleteSpace V] [ProperSpace V] in
/-- Direct `k = 1` spatial composition into an arbitrary Banach space `E` via `clm_comp`
(avoids 4-deep `ContinuousLinearMap.compL` elaboration). -/
private lemma hasParamDerivUpTo_comp_spatial_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : V → V} {F : V → ℝ → E} {r₀ R : ℝ}
    (hg_maps : MapsTo g {y : V | y ≠ 0} {y : V | y ≠ 0})
    (hg_cd : ∀ y : V, y ≠ 0 → ContDiffAt ℝ ⊤ g y)
    (hF : HasParamDerivUpTo 1 F r₀ R) :
    HasParamDerivUpTo 1 (fun y r => F (g y) r) r₀ R := by
  have hmap : ContinuousOn (fun p : V × ℝ => (g p.1, p.2))
      (({y : V | y ≠ 0} : Set V) ×ˢ Icc r₀ R) :=
    ContinuousOn.prodMk
      (fun p hp => ((hg_cd p.1 hp.1).continuousAt.comp continuousAt_fst).continuousWithinAt)
      continuousOn_snd
  obtain ⟨hFc, hFd, hF'⟩ := hF
  have hdiff : ∀ r ∈ Icc r₀ R, DifferentiableOn ℝ (fun y => F (g y) r) {y : V | y ≠ 0} :=
    fun r hr y hy =>
      (((hFd r hr (g y) (hg_maps hy)).differentiableAt
        (isOpen_ne_zero.mem_nhds (hg_maps hy))).comp
        y ((hg_cd y hy).differentiableAt (by simp))).differentiableWithinAt
  refine ⟨hFc.comp hmap fun p hp => ⟨hg_maps hp.1, hp.2⟩, hdiff, ?_⟩
  have hF'_c : ContinuousOn (fun p : V × ℝ => fderiv ℝ (fun z => F z p.2) (g p.1))
      (({y : V | y ≠ 0} : Set V) ×ˢ Icc r₀ R) :=
    hF'.comp hmap fun p hp => ⟨hg_maps hp.1, hp.2⟩
  have hdg_c : ContinuousOn (fun p : V × ℝ => fderiv ℝ g p.1)
      (({y : V | y ≠ 0} : Set V) ×ˢ Icc r₀ R) := fun p hp =>
    (((hg_cd p.1 hp.1).fderiv_right (m := (0 : WithTop ℕ∞)) (by simp)).continuousAt.comp
      continuousAt_fst).continuousWithinAt
  refine (hF'_c.clm_comp hdg_c).congr fun p hp => ?_
  have h1 := ((hFd p.2 hp.2 (g p.1) (hg_maps hp.1)).differentiableAt
    (isOpen_ne_zero.mem_nhds (hg_maps hp.1))).hasFDerivAt
  have h2 := ((hg_cd p.1 hp.1).differentiableAt (by simp)).hasFDerivAt
  exact (h1.comp p.1 h2).fderiv

omit [CompleteSpace V] [ProperSpace V] in
/-- Direct `k = 1` scalar-times-vector parametric regularity via `ContinuousOn.clm_comp`. -/
private lemma hasParamDerivUpTo_smul_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V → ℝ → ℝ} {G : V → ℝ → E} {r₀ R : ℝ}
    (hf : HasParamDerivUpTo 1 f r₀ R) (hG : HasParamDerivUpTo 1 G r₀ R) :
    HasParamDerivUpTo 1 (fun y r => f y r • G y r) r₀ R := by
  obtain ⟨hfc, hfd, hf'⟩ := hf
  obtain ⟨hGc, hGd, hG'⟩ := hG
  refine ⟨hfc.smul hGc, fun r hr y hy => ?_, ?_⟩
  · have ha := (hfd r hr y hy).differentiableAt (isOpen_ne_zero.mem_nhds hy)
    have hb := (hGd r hr y hy).differentiableAt (isOpen_ne_zero.mem_nhds hy)
    exact (ha.smul hb).differentiableWithinAt
  · have : ContinuousAdd (V →L[ℝ] E) :=
      (inferInstance : IsTopologicalAddGroup (V →L[ℝ] E)).toContinuousAdd
    have h1 := hfc.smul hG'
    have hsm := ((ContinuousLinearMap.smulRightL ℝ ℝ E) 1).continuous.comp_continuousOn hGc
    have h2 : ContinuousOn
        (fun p : V × ℝ => (fderiv ℝ (fun z => f z p.2) p.1).smulRight (G p.1 p.2))
        (({y : V | y ≠ 0} : Set V) ×ˢ Icc r₀ R) :=
      (hsm.clm_comp hf').congr fun p _ => by ext w; simp [Function.uncurry]
    refine (h1.add h2).congr fun p hp => ?_
    have ha := ((hfd p.2 hp.2 p.1 hp.1).differentiableAt
      (isOpen_ne_zero.mem_nhds hp.1)).hasFDerivAt
    have hb := ((hGd p.2 hp.2 p.1 hp.1).differentiableAt
      (isOpen_ne_zero.mem_nhds hp.1)).hasFDerivAt
    exact (ha.fun_smul hb).fderiv

omit [CompleteSpace V] [ProperSpace V] in
private lemma cmm3Eval1_isBoundedLinearMap :
    IsBoundedLinearMap ℝ (fun M => (cmm3Eval1 (V := V)) M) :=
  { map_add := map_add _
    map_smul := map_smul _
    bound := ⟨1, zero_lt_one, fun M => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun u => ?_
      refine ContinuousMultilinearMap.opNorm_le_bound
        (mul_nonneg (norm_nonneg M) (norm_nonneg u)) fun m => ?_
      calc ‖(cmm3Eval1 (V := V)) M u m‖ = ‖M ![u, m 0, m 1]‖ := rfl
        _ ≤ ‖M‖ * ∏ i : Fin 3, ‖![u, m 0, m 1] i‖ := M.le_opNorm _
        _ = ‖M‖ * ‖u‖ * ∏ i : Fin 2, ‖m i‖ := by
          rw [Fin.prod_univ_three, Fin.prod_univ_two]
          change ‖M‖ * (‖u‖ * ‖m 0‖ * ‖m 1‖) = ‖M‖ * ‖u‖ * (‖m 0‖ * ‖m 1‖)
          ring⟩ }

omit [CompleteSpace V] [ProperSpace V] in
private lemma cmm2ToBilin_isBoundedLinearMap :
    IsBoundedLinearMap ℝ (fun B => (cmm2ToBilin (V := V)) B) :=
  { map_add := map_add _
    map_smul := map_smul _
    bound := ⟨1, zero_lt_one, fun B => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun a => ?_
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (norm_nonneg B) (norm_nonneg a)) fun b => ?_
      calc ‖(cmm2ToBilin (V := V)) B a b‖ = ‖B ![a, b]‖ := rfl
        _ ≤ ‖B‖ * ∏ i : Fin 2, ‖![a, b] i‖ := B.le_opNorm _
        _ = ‖B‖ * ‖a‖ * ‖b‖ := by
          rw [Fin.prod_univ_two]
          change ‖B‖ * (‖a‖ * ‖b‖) = ‖B‖ * ‖a‖ * ‖b‖
          ring⟩ }

omit [CompleteSpace V] [ProperSpace V] in
private lemma bilinToCMM2_isBoundedLinearMap :
    IsBoundedLinearMap ℝ (fun B => (bilinToCMM2 (V := V)) B) :=
  { map_add := map_add _
    map_smul := map_smul _
    bound := ⟨1, zero_lt_one, fun B => by
      rw [one_mul]
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg B) fun m => ?_
      calc ‖(bilinToCMM2 (V := V)) B m‖ = ‖B (m 0) (m 1)‖ := rfl
        _ ≤ ‖B (m 0)‖ * ‖m 1‖ := (B (m 0)).le_opNorm (m 1)
        _ ≤ ‖B‖ * ‖m 0‖ * ‖m 1‖ :=
          mul_le_mul_of_nonneg_right (B.le_opNorm (m 0)) (norm_nonneg _)
        _ = ‖B‖ * ∏ i : Fin 2, ‖m i‖ := by
          rw [Fin.prod_univ_two]; ring⟩ }

omit [CompleteSpace V] [ProperSpace V] in
private lemma flipBilin_isBoundedLinearMap :
    IsBoundedLinearMap ℝ (fun B : V →L[ℝ] V →L[ℝ] ℝ => B.flip) :=
  { map_add := fun _ _ => by ext a b; rfl
    map_smul := fun _ _ => by ext a b; rfl
    bound := ⟨1, zero_lt_one, fun B => by rw [one_mul, ContinuousLinearMap.opNorm_flip]⟩ }

omit [CompleteSpace V] [ProperSpace V] in
private lemma innerBilin_isBoundedLinearMap :
    IsBoundedLinearMap ℝ (fun a : V => innerBilin (V := V) a) :=
  { map_add := map_add _
    map_smul := map_smul _
    bound := ⟨1, zero_lt_one, fun a => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun b => ?_
      simpa [Real.norm_eq_abs] using abs_real_inner_le_norm a b⟩ }

omit [CompleteSpace V] [ProperSpace V] in
/-- Direct `k = 1` composition with any bounded linear map given by raw `(map_add, map_smul, bound)`
so `IsBoundedLinearMap` is synthesized strictly with `NormedAddCommGroup` (zero diamond!). -/
private lemma hasParamDerivUpTo_linear_bound_comp_one {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : E → F} (hadd : ∀ a b, L (a + b) = L a + L b) (hsmul : ∀ (c : ℝ) a, L (c • a) = c • L a)
    (hbound : ∃ C > 0, ∀ a, ‖L a‖ ≤ C * ‖a‖) {G : V → ℝ → E} {r₀ R : ℝ}
    (hG : HasParamDerivUpTo 1 G r₀ R) :
    HasParamDerivUpTo 1 (fun y r => L (G y r)) r₀ R := by
  have hL : IsBoundedLinearMap ℝ L :=
    { map_add := hadd, map_smul := hsmul, bound := hbound }
  obtain ⟨hGc, hGd, hG'⟩ := hG
  refine ⟨hL.continuous.comp_continuousOn hGc, fun r hr y hy => ?_, ?_⟩
  · have h1 := ((hGd r hr y hy).differentiableAt (isOpen_ne_zero.mem_nhds hy)).hasFDerivAt
    exact (hL.hasFDerivAt.comp y h1).differentiableAt.differentiableWithinAt
  · refine ((continuousOn_const (c := hL.toContinuousLinearMap)).clm_comp hG').congr fun p hp => ?_
    have h1 := ((hGd p.2 hp.2 p.1 hp.1).differentiableAt
      (isOpen_ne_zero.mem_nhds hp.1)).hasFDerivAt
    exact (hL.hasFDerivAt.comp p.1 h1).fderiv

omit [CompleteSpace V] [ProperSpace V] in
/-- Direct `k = 1` outer-product `(f y r).smulRight (g y r)` regularity via `tensorProdCMM2` +
`hasParamDerivUpTo_linear_bound_comp_one` (zero `TopologicalSpace`/`Seminormed` diamonds). -/
private lemma hasParamDerivUpTo_smulRight_one
    {f g : V → ℝ → (V →L[ℝ] ℝ)} {r₀ R : ℝ}
    (hf : HasParamDerivUpTo 1 f r₀ R) (hg : HasParamDerivUpTo 1 g r₀ R) :
    HasParamDerivUpTo 1 (fun y r => (f y r).smulRight (g y r)) r₀ R := by
  let tp := tensorProdCMM2 (V := V)
  obtain ⟨hfc, hfd, hf'⟩ := hf
  obtain ⟨hgc, hgd, hg'⟩ := hg
  have htp : HasParamDerivUpTo 1 (fun y r => tp (f y r) (g y r)) r₀ R := by
    refine ⟨(tp.continuous.comp_continuousOn hfc).clm_apply hgc, fun r hr y hy => ?_, ?_⟩
    · have ha := ((hfd r hr y hy).differentiableAt (isOpen_ne_zero.mem_nhds hy)).hasFDerivAt
      have hb := ((hgd r hr y hy).differentiableAt (isOpen_ne_zero.mem_nhds hy)).hasFDerivAt
      exact ((tp.hasFDerivAt.comp y ha).clm_apply hb).differentiableAt.differentiableWithinAt
    · have : ContinuousAdd (V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ) :=
        (inferInstance : IsTopologicalAddGroup
          (V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ)).toContinuousAdd
      have h1 := (tp.flip.continuous.comp_continuousOn hgc).clm_comp hf'
      have h2 := (tp.continuous.comp_continuousOn hfc).clm_comp hg'
      refine (h1.add h2).congr fun p hp => ?_
      have ha := ((hfd p.2 hp.2 p.1 hp.1).differentiableAt
        (isOpen_ne_zero.mem_nhds hp.1)).hasFDerivAt
      have hb := ((hgd p.2 hp.2 p.1 hp.1).differentiableAt
        (isOpen_ne_zero.mem_nhds hp.1)).hasFDerivAt
      have hclm := (tp.hasFDerivAt.comp p.1 ha).clm_apply hb
      refine (hclm.congr_fderiv ?_).fderiv
      ext w m; simp [tp, Function.uncurry, add_comm]
  have hbil := hasParamDerivUpTo_linear_bound_comp_one
    (L := fun B => (cmm2ToBilin (V := V)) B)
    (fun _ _ => by ext a b; rfl) (fun _ _ => by ext a b; rfl)
    (cmm2ToBilin_isBoundedLinearMap (V := V)).bound htp
  refine hasParamDerivUpTo_congr 1 (fun y _ s _ => ?_) hbil
  ext u w; rfl

omit [CompleteSpace V] [ProperSpace V] in
/-- Smooth `ContDiffAt ℝ 3` of the radial-projected bilinear form
`(y, s) ↦ cmm2ToBilin (cmm3Eval1 (T (s • radHat y)) (radHat y))`. -/
private lemma order3RadialGaugePot_Tbilin_cd {R r₀ : ℝ} {U : Set V}
    {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    (hr₀0 : 0 < r₀)
    (hU_open : IsOpen U) (hU_sub : Metric.closedBall (0 : V) R \ Metric.ball 0 r₀ ⊆ U)
    (hT_cd : ContDiffOn ℝ 3 T U) :
    ∀ p ∈ ({y : V | y ≠ 0} : Set V) ×ˢ Icc r₀ R,
      ContDiffAt ℝ 3
        (fun q : V × ℝ => (cmm2ToBilin (V := V))
          ((cmm3Eval1 (V := V)) (T (q.2 • radHat q.1)) (radHat q.1))) p := by
  intro p hp
  have hs_pos : 0 < p.2 := hr₀0.trans_le hp.2.1
  have hnrm : ‖p.2 • radHat p.1‖ = p.2 := by
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le, radHat_norm hp.1, mul_one]
  have hmem : p.2 • radHat p.1 ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀ :=
    ⟨by rw [Metric.mem_closedBall, dist_zero_right, hnrm]; exact hp.2.2,
      by rw [Metric.mem_ball, dist_zero_right, hnrm, not_lt]; exact hp.2.1⟩
  have hhat : ContDiffAt ℝ 3 (fun q : V × ℝ => radHat q.1) p :=
    ((contDiffAt_radHat hp.1).of_le (by simp)).comp p contDiffAt_fst
  have hray : ContDiffAt ℝ 3 (fun q : V × ℝ => q.2 • radHat q.1) p :=
    contDiffAt_snd.smul hhat
  have hT_ray : ContDiffAt ℝ 3 (fun q : V × ℝ => T (q.2 • radHat q.1)) p :=
    (hT_cd.contDiffAt (hU_open.mem_nhds (hU_sub hmem))).comp p hray
  have h1 : ContDiffAt ℝ 3
      (fun q : V × ℝ => (cmm3Eval1 (V := V)) (T (q.2 • radHat q.1))) p :=
    (cmm3Eval1_isBoundedLinearMap (V := V)).contDiff.contDiffAt.comp p hT_ray
  have h2 : ContDiffAt ℝ 3
      (fun q : V × ℝ => (cmm3Eval1 (V := V)) (T (q.2 • radHat q.1)) (radHat q.1)) p :=
    h1.clm_apply hhat
  exact (cmm2ToBilin_isBoundedLinearMap (V := V)).contDiff.contDiffAt.comp p h2

omit [CompleteSpace V] in
/-- Helper 1a for `order3RadialGaugePot_spec`: parametric `C^3` regularity of stage 1. -/
private lemma order3RadialGaugePot_stage1_reg {n ρ' : ℝ → ℝ} {R r₀ : ℝ} {U : Set V}
    {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R)
    (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R))
    (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hU_open : IsOpen U) (hU_sub : Metric.closedBall (0 : V) R \ Metric.ball 0 r₀ ⊆ U)
    (hT_cd : ContDiffOn ℝ 3 T U) :
    HasParamDerivUpTo 3 (stage1F T) r₀ R ∧
    HasParamDerivUpTo 3 (stage1Alpha n R T) r₀ R := by
  obtain ⟨hn_pos, hn_c, -, -⟩ := herglotz_shell_n_props hR hr₀0 hr₀R hn hρd hρ'c hm
  have hT_bilin := order3RadialGaugePot_Tbilin_cd hr₀0 hU_open hU_sub hT_cd
  have hF1_3 : HasParamDerivUpTo 3 (stage1F T) r₀ R := by
    have hcd : ∀ p ∈ ({y : V | y ≠ 0} : Set V) ×ˢ Icc r₀ R,
        ContDiffAt ℝ 3 (fun q : V × ℝ => stage1F T q.1 q.2) p := fun p hp => by
      have hhat : ContDiffAt ℝ 3 (fun q : V × ℝ => radHat q.1) p :=
        ((contDiffAt_radHat hp.1).of_le (by simp)).comp p contDiffAt_fst
      have h3 := ((hT_bilin p hp).clm_apply hhat).clm_apply hhat
      refine h3.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
      simp only [stage1F, cmm2ToBilin_apply, cmm3Eval1_apply]
      congr 1; ext i; fin_cases i <;> rfl
    exact hasParamDerivUpTo_of_contDiffAt 3 hcd
  have hw1_c : ContinuousOn (fun s => (n s ^ 2)⁻¹) (Icc r₀ R) :=
    (hn_c.pow 2).inv₀ fun s hs => pow_ne_zero 2 (hn_pos s hs).ne'
  have hm1_c : ContinuousOn (fun r => -(n r ^ 2)) (Icc r₀ R) := (hn_c.pow 2).neg
  have hα_3 : HasParamDerivUpTo 3 (stage1Alpha n R T) r₀ R :=
    hasParamDerivUpTo_smul_rad 3 hm1_c (hasParamDerivUpTo_shellInt 3 hw1_c hF1_3)
  exact ⟨hF1_3, hα_3⟩

omit [CompleteSpace V] in
/-- Helper 1b for `order3RadialGaugePot_spec`: parametric `C^2` regularity of stage 2. -/
private lemma order3RadialGaugePot_stage2_reg {n ρ' : ℝ → ℝ} {R r₀ : ℝ} {U : Set V}
    {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R)
    (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R))
    (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hU_open : IsOpen U) (hU_sub : Metric.closedBall (0 : V) R \ Metric.ball 0 r₀ ⊆ U)
    (hT_cd : ContDiffOn ℝ 3 T U)
    (hα_3 : HasParamDerivUpTo 3 (stage1Alpha n R T) r₀ R) :
    HasParamDerivUpTo 2 (stage2F n R T) r₀ R ∧
    HasParamDerivUpTo 2 (stage2Beta n R T) r₀ R := by
  obtain ⟨hn_pos, hn_c, -, -⟩ := herglotz_shell_n_props hR hr₀0 hr₀R hn hρd hρ'c hm
  have hs_pos : ∀ s ∈ Icc r₀ R, 0 < s := fun s hs => hr₀0.trans_le hs.1
  have hT_bilin := order3RadialGaugePot_Tbilin_cd hr₀0 hU_open hU_sub hT_cd
  have hD1α_2 : HasParamDerivUpTo 2 (stage1D1Alpha n R T) r₀ R := hα_3.2.2
  have hhat_maps : MapsTo (radHat : V → V) {y : V | y ≠ 0} {y : V | y ≠ 0} := fun y hy =>
    norm_pos_iff.1 (by rw [radHat_norm hy]; exact zero_lt_one)
  have hF2_2 : HasParamDerivUpTo 2 (stage2F n R T) r₀ R := by
    have ht1 : HasParamDerivUpTo 2
        (fun y s => ((cmm2ToBilin (V := V))
          ((cmm3Eval1 (V := V)) (T (s • radHat y)) (radHat y))
          (radHat y)).comp (radProj y)) r₀ R :=
      hasParamDerivUpTo_of_contDiffAt 2 fun p hp => by
        have hhat : ContDiffAt ℝ 2 (fun q : V × ℝ => radHat q.1) p :=
          ((contDiffAt_radHat hp.1).of_le (by simp)).comp p contDiffAt_fst
        have hproj : ContDiffAt ℝ 2 (fun q : V × ℝ => radProj q.1) p :=
          ((contDiffAt_radProj hp.1).of_le (by simp)).comp p contDiffAt_fst
        exact (((hT_bilin p hp).of_le (by norm_num)).clm_apply hhat).clm_comp hproj
    have ht2 : HasParamDerivUpTo 2
        (fun y s => (stage1D1Alpha n R T (radHat y) s).comp (radProj y)) r₀ R := by
      have hraw := hasParamDerivUpTo_comp_spatial 2 hhat_maps
        (fun _ hy => contDiffAt_radHat hy) hD1α_2
      refine hasParamDerivUpTo_congr 2 (fun y hy s hs => ?_) hraw
      have hω0 : radHat y ≠ 0 := hhat_maps hy
      have hω_hat : radHat (radHat y) = radHat y := by
        change ‖radHat y‖⁻¹ • radHat y = radHat y
        rw [radHat_norm hy, inv_one, one_smul]
      have hhom := fderiv_zero_homog hω0 (fun c hc z _ => stage1Alpha_homog hc s)
        ((hα_3.2.1 s hs (radHat y) hω0).differentiableAt (isOpen_ne_zero.mem_nhds hω0))
        ((hα_3.2.1 s hs (radHat (radHat y)) (by rw [hω_hat]; exact hω0)).differentiableAt
          (isOpen_ne_zero.mem_nhds (by rw [hω_hat]; exact hω0)))
      ext u
      simp only [ContinuousLinearMap.comp_apply, radProj_apply, map_sub, map_smul,
        smul_eq_mul]
      have hz : stage1D1Alpha n R T (radHat y) s (radHat y) = 0 := by
        have h1 := hhom.1; rwa [hω_hat] at h1
      rw [hz, mul_zero, sub_zero]
    exact hasParamDerivUpTo_sub 2
      (hasParamDerivUpTo_smul_rad 2 continuousOn_const ht1)
      (hasParamDerivUpTo_smul_rad 2 (continuousOn_id.inv₀ fun s hs => (hs_pos s hs).ne') ht2)
  have hw2_c : ContinuousOn (fun s => (s * n s ^ 3)⁻¹) (Icc r₀ R) :=
    (continuousOn_id.mul (hn_c.pow 3)).inv₀ fun s hs =>
      mul_ne_zero (hs_pos s hs).ne' (pow_ne_zero 3 (hn_pos s hs).ne')
  have hm2_c : ContinuousOn (fun r => -(1 / 2 : ℝ) * r * n r ^ 3) (Icc r₀ R) :=
    (continuousOn_const.mul continuousOn_id).mul (hn_c.pow 3)
  have hβ_2 : HasParamDerivUpTo 2 (stage2Beta n R T) r₀ R :=
    hasParamDerivUpTo_smul_rad 2 hm2_c (hasParamDerivUpTo_shellInt 2 hw2_c hF2_2)
  exact ⟨hF2_2, hβ_2⟩

omit [CompleteSpace V] [ProperSpace V] in
private lemma stage2Beta_rad_zero {n ρ' : ℝ → ℝ} {R r₀ : ℝ}
    {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R)
    (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R))
    (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hF2_2 : HasParamDerivUpTo 2 (stage2F n R T) r₀ R) :
    ∀ y : V, y ≠ 0 → ∀ r ∈ Icc r₀ R, stage2Beta n R T y r (radHat y) = 0 := by
  obtain ⟨hn_pos, hn_c, -, -⟩ := herglotz_shell_n_props hR hr₀0 hr₀R hn hρd hρ'c hm
  have hs_pos : ∀ s ∈ Icc r₀ R, 0 < s := fun s hs => hr₀0.trans_le hs.1
  have hw2_c : ContinuousOn (fun s => (s * n s ^ 3)⁻¹) (Icc r₀ R) :=
    (continuousOn_id.mul (hn_c.pow 3)).inv₀ fun s hs =>
      mul_ne_zero (hs_pos s hs).ne' (pow_ne_zero 3 (hn_pos s hs).ne')
  intro y hy r hr
  have hint : IntervalIntegrable
      (fun s => (s * n s ^ 3)⁻¹ • stage2F n R T y s) volume r R :=
    (hw2_c.smul (hF2_2.1.comp (continuousOn_const.prodMk continuousOn_id)
      fun s hs => ⟨hy, hs⟩)).mono (uIcc_subset_Icc hr ⟨hr.1.trans hr.2, le_rfl⟩)
      |>.intervalIntegrable
  dsimp only [stage2Beta]
  rw [smul_apply, smul_eq_mul]
  have hcomm := clm_apply_intervalIntegral (ContinuousLinearMap.apply ℝ ℝ (radHat y)) hint
  simp only [ContinuousLinearMap.apply_apply] at hcomm
  rw [hcomm]
  have h0 : ∫ s in r..R, ((s * n s ^ 3)⁻¹ • stage2F n R T y s) (radHat y) = 0 := by
    refine (intervalIntegral.integral_congr fun s _ => ?_).trans intervalIntegral.integral_zero
    simp [stage2F_rad_zero hy s]
  rw [h0, mul_zero]

omit [CompleteSpace V] [ProperSpace V] in
private lemma order3RadialGaugePot_stage3_ht2a_reg {n : ℝ → ℝ} {R r₀ : ℝ}
    {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    (hβ_2 : HasParamDerivUpTo 2 (stage2Beta n R T) r₀ R)
    (hβ_rad0 : ∀ y : V, y ≠ 0 → ∀ r ∈ Icc r₀ R, stage2Beta n R T y r (radHat y) = 0) :
    HasParamDerivUpTo 1
      (fun y s => bilinPrecomp (radProj y) (stage2D1Beta n R T (radHat y) s)) r₀ R := by
  have hhat_maps : MapsTo (radHat : V → V) {y : V | y ≠ 0} {y : V | y ≠ 0} := fun y hy =>
    norm_pos_iff.1 (by rw [radHat_norm hy]; exact zero_lt_one)
  have hD1β_hat : HasParamDerivUpTo 1 (fun y s => stage2D1Beta n R T (radHat y) s) r₀ R :=
    hasParamDerivUpTo_comp_spatial_one hhat_maps (fun _ hy => contDiffAt_radHat hy) hβ_2.2.2
  have hβ_hat : HasParamDerivUpTo 1 (fun y s => stage2Beta n R T (radHat y) s) r₀ R :=
    hasParamDerivUpTo_comp_spatial_one hhat_maps (fun _ hy => contDiffAt_radHat hy)
      (hasParamDerivUpTo_pred 1 hβ_2)
  have hω_sl : HasParamDerivUpTo 1 (fun y (_ : ℝ) => innerBilin (radHat y)) r₀ R :=
    hasParamDerivUpTo_of_contDiffAt 1 fun p hp =>
      (innerBilin_isBoundedLinearMap (V := V)).contDiff.contDiffAt.comp p
        (((contDiffAt_radHat hp.1).of_le (by simp)).comp p contDiffAt_fst)
  have hsum := hasParamDerivUpTo_add 1 hD1β_hat (hasParamDerivUpTo_smulRight_one hβ_hat hω_sl)
  refine hasParamDerivUpTo_congr 1 (fun y hy s hs => ?_) hsum
  have hω0 : radHat y ≠ 0 := hhat_maps hy
  have hω_norm : ‖radHat y‖ = 1 := radHat_norm hy
  have hω_hat : radHat (radHat y) = radHat y := by
    change ‖radHat y‖⁻¹ • radHat y = radHat y
    rw [hω_norm, inv_one, one_smul]
  have hhom := fderiv_zero_homog hω0 (fun c hc z _ => stage2Beta_homog hc s)
    ((hβ_2.2.1 s hs (radHat y) hω0).differentiableAt (isOpen_ne_zero.mem_nhds hω0))
    ((hβ_2.2.1 s hs (radHat (radHat y)) (by rw [hω_hat]; exact hω0)).differentiableAt
      (isOpen_ne_zero.mem_nhds (by rw [hω_hat]; exact hω0)))
  have hD1_rad0 : stage2D1Beta n R T (radHat y) s (radHat y) = 0 := by
    have h1 := hhom.1; rwa [hω_hat] at h1
  have hD1_right : ∀ u : V,
      stage2D1Beta n R T (radHat y) s u (radHat y) = -(stage2Beta n R T (radHat y) s u) := by
    intro u
    have hβd : HasFDerivAt (fun z => stage2Beta n R T z s)
        (stage2D1Beta n R T (radHat y) s) (radHat y) :=
      ((hβ_2.2.1 s hs (radHat y) hω0).differentiableAt
        (isOpen_ne_zero.mem_nhds hω0)).hasFDerivAt
    have hprod := hβd.clm_apply (hasFDerivAt_radHat hω0)
    have hzero : HasFDerivAt (fun z => stage2Beta n R T z s (radHat z))
        (0 : V →L[ℝ] ℝ) (radHat y) := by
      refine (hasFDerivAt_const (0 : ℝ) (radHat y)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne_zero.mem_nhds hω0] with z hz
      exact hβ_rad0 z hz s hs
    have heq := congr_fun (congr_arg DFunLike.coe (hprod.unique hzero)) u
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      zero_apply, hω_norm, inv_one, one_smul, radProj_apply, hω_hat,
      map_sub, map_smul, smul_eq_mul] at heq
    have hb0 : stage2Beta n R T (radHat y) s (radHat y) = 0 := by
      have h1 := hβ_rad0 (radHat y) hω0 s hs; rwa [hω_hat] at h1
    rw [hb0, mul_zero, sub_zero] at heq
    linarith
  ext u w
  simp only [bilinPrecomp_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    innerBilin_apply, radProj_apply, map_sub, map_smul, smul_apply,
    hD1_rad0, smul_zero, sub_zero, smul_eq_mul, hD1_right u]
  ring

omit [CompleteSpace V] [ProperSpace V] in
private lemma order3RadialGaugePot_stage3_ht1_reg {R r₀ : ℝ} {U : Set V}
    {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    (hr₀0 : 0 < r₀) (hU_open : IsOpen U)
    (hU_sub : Metric.closedBall (0 : V) R \ Metric.ball 0 r₀ ⊆ U)
    (hT_cd : ContDiffOn ℝ 3 T U) :
    HasParamDerivUpTo 1
      (fun y s => bilinPrecomp (radProj y)
        ((cmm2ToBilin (V := V)) ((cmm3Eval1 (V := V)) (T (s • radHat y)) (radHat y)))) r₀ R := by
  have hT_bilin := order3RadialGaugePot_Tbilin_cd hr₀0 hU_open hU_sub hT_cd
  have hflip_cd : ContDiff ℝ 1 (fun B : V →L[ℝ] V →L[ℝ] ℝ => B.flip) :=
    (flipBilin_isBoundedLinearMap (V := V)).contDiff
  exact hasParamDerivUpTo_of_contDiffAt 1 fun p hp => by
    have hproj : ContDiffAt ℝ 1 (fun q : V × ℝ => radProj q.1) p :=
      ((contDiffAt_radProj hp.1).of_le (by simp)).comp p contDiffAt_fst
    have hG : ContDiffAt ℝ 1 (fun q : V × ℝ => (cmm2ToBilin (V := V))
        ((cmm3Eval1 (V := V)) (T (q.2 • radHat q.1)) (radHat q.1))) p :=
      (hT_bilin p hp).of_le (by norm_num)
    have h1 := hflip_cd.contDiffAt.comp p (hG.clm_comp hproj)
    exact hflip_cd.contDiffAt.comp p (h1.clm_comp hproj)

omit [CompleteSpace V] [ProperSpace V] in
private lemma order3RadialGaugePot_stage3_hg_proj_reg {r₀ R : ℝ} :
    HasParamDerivUpTo 1
      (fun y (_ : ℝ) => bilinPrecomp (radProj y) (innerBilin (V := V))) r₀ R := by
  have hflip_cd : ContDiff ℝ 1 (fun B : V →L[ℝ] V →L[ℝ] ℝ => B.flip) :=
    (flipBilin_isBoundedLinearMap (V := V)).contDiff
  exact hasParamDerivUpTo_of_contDiffAt 1 fun p hp => by
    have hproj : ContDiffAt ℝ 1 (fun q : V × ℝ => radProj q.1) p :=
      ((contDiffAt_radProj hp.1).of_le (by simp)).comp p contDiffAt_fst
    have hG : ContDiffAt ℝ 1 (fun _ : V × ℝ => innerBilin (V := V)) p := contDiffAt_const
    have h1 := hflip_cd.contDiffAt.comp p (hG.clm_comp hproj)
    exact hflip_cd.contDiffAt.comp p (h1.clm_comp hproj)

omit [CompleteSpace V] [ProperSpace V] in
/-- Helper 1c for `order3RadialGaugePot_spec`: parametric `C^1` regularity of `stage3F`
(uses `IsBoundedLinearMap.toContinuousLinearMap` to eliminate `TopologicalSpace` diamonds). -/
private lemma order3RadialGaugePot_stage3F_reg {n ρ' : ℝ → ℝ} {R r₀ : ℝ} {U : Set V}
    {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R)
    (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R))
    (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hU_open : IsOpen U) (hU_sub : Metric.closedBall (0 : V) R \ Metric.ball 0 r₀ ⊆ U)
    (hT_cd : ContDiffOn ℝ 3 T U)
    (hα_3 : HasParamDerivUpTo 3 (stage1Alpha n R T) r₀ R)
    (hF2_2 : HasParamDerivUpTo 2 (stage2F n R T) r₀ R)
    (hβ_2 : HasParamDerivUpTo 2 (stage2Beta n R T) r₀ R) :
    HasParamDerivUpTo 1 (stage3F n ρ' R T) r₀ R := by
  obtain ⟨hn_pos, hn_c, -, -⟩ := herglotz_shell_n_props hR hr₀0 hr₀R hn hρd hρ'c hm
  have hsubI : Icc r₀ R ⊆ Icc 0 R := Icc_subset_Icc_left hr₀0.le
  have hs_pos : ∀ s ∈ Icc r₀ R, 0 < s := fun s hs => hr₀0.trans_le hs.1
  have hρ_pos : ∀ s ∈ Icc r₀ R, 0 < rho n s := fun s hs => mul_pos (hs_pos s hs) (hn_pos s hs)
  have hhat_maps : MapsTo (radHat : V → V) {y : V | y ≠ 0} {y : V | y ≠ 0} := fun y hy =>
    norm_pos_iff.1 (by rw [radHat_norm hy]; exact zero_lt_one)
  have hβ_rad0 := stage2Beta_rad_zero hR hr₀0 hr₀R hn hρd hρ'c hm hF2_2
  have ht1 := order3RadialGaugePot_stage3_ht1_reg hr₀0 hU_open hU_sub hT_cd
  have ht2_a := order3RadialGaugePot_stage3_ht2a_reg hβ_2 hβ_rad0
  have ht2 : HasParamDerivUpTo 1
      (fun y s => bilinPrecompSym (radProj y) (stage2D1Beta n R T (radHat y) s)) r₀ R :=
    hasParamDerivUpTo_add 1 ht2_a
      (hasParamDerivUpTo_linear_bound_comp_one
        (L := fun B : V →L[ℝ] V →L[ℝ] ℝ => B.flip)
        (fun _ _ => by ext a b; rfl) (fun _ _ => by ext a b; rfl)
        (flipBilin_isBoundedLinearMap (V := V)).bound ht2_a)
  have hα_hat_1 : HasParamDerivUpTo 1 (fun y s => stage1Alpha n R T (radHat y) s) r₀ R :=
    hasParamDerivUpTo_comp_spatial_one hhat_maps (fun _ hy => contDiffAt_radHat hy)
      (hasParamDerivUpTo_pred 1 (hasParamDerivUpTo_pred 2 hα_3))
  have hψ3_c : ContinuousOn (fun s => 2 * (ρ' s / rho n s)) (Icc r₀ R) :=
    continuousOn_const.mul ((hρ'c.mono hsubI).div (continuousOn_id.mul hn_c)
      fun s hs => (hρ_pos s hs).ne')
  have ht3 : HasParamDerivUpTo 1
      (fun y s => (2 * (ρ' s / rho n s) * stage1Alpha n R T (radHat y) s) •
        bilinPrecomp (radProj y) (innerBilin (V := V))) r₀ R :=
    hasParamDerivUpTo_smul_one (hasParamDerivUpTo_smul_rad 1 hψ3_c hα_hat_1)
      (order3RadialGaugePot_stage3_hg_proj_reg (V := V))
  have hcomb := hasParamDerivUpTo_linear_bound_comp_one
    (L := fun B => (bilinToCMM2 (V := V)) B)
    (fun _ _ => by ext m; rfl) (fun _ _ => by ext m; rfl)
    (bilinToCMM2_isBoundedLinearMap (V := V)).bound
    (hasParamDerivUpTo_sub 1
      (hasParamDerivUpTo_sub 1
        (hasParamDerivUpTo_smul_rad 1 (continuousOn_const (c := (3 : ℝ))) ht1)
        (hasParamDerivUpTo_smul_rad 1 (continuousOn_id.inv₀ fun s hs => (hs_pos s hs).ne') ht2))
      ht3)
  exact hasParamDerivUpTo_congr 1 (fun _ _ _ _ => rfl) hcomb

omit [CompleteSpace V] in
/-- Helper 1d for `order3RadialGaugePot_spec`: parametric `C^1` regularity of `stage3B`. -/
private lemma order3RadialGaugePot_stage3_reg {n ρ' : ℝ → ℝ} {R r₀ : ℝ} {U : Set V}
    {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R)
    (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R))
    (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hU_open : IsOpen U) (hU_sub : Metric.closedBall (0 : V) R \ Metric.ball 0 r₀ ⊆ U)
    (hT_cd : ContDiffOn ℝ 3 T U)
    (hα_3 : HasParamDerivUpTo 3 (stage1Alpha n R T) r₀ R)
    (hF2_2 : HasParamDerivUpTo 2 (stage2F n R T) r₀ R)
    (hβ_2 : HasParamDerivUpTo 2 (stage2Beta n R T) r₀ R) :
    HasParamDerivUpTo 1 (stage3F n ρ' R T) r₀ R ∧
    HasParamDerivUpTo 1 (stage3B n ρ' R T) r₀ R := by
  obtain ⟨hn_pos, hn_c, -, -⟩ := herglotz_shell_n_props hR hr₀0 hr₀R hn hρd hρ'c hm
  have hs_pos : ∀ s ∈ Icc r₀ R, 0 < s := fun s hs => hr₀0.trans_le hs.1
  have hF3_1 := order3RadialGaugePot_stage3F_reg hR hr₀0 hr₀R hn hρd hρ'c hm hU_open hU_sub hT_cd
    hα_3 hF2_2 hβ_2
  have hw3_c : ContinuousOn (fun s => (s ^ 2 * n s ^ 4)⁻¹) (Icc r₀ R) :=
    ((continuousOn_id.pow 2).mul (hn_c.pow 4)).inv₀ fun s hs =>
      mul_ne_zero (pow_ne_zero 2 (hs_pos s hs).ne') (pow_ne_zero 4 (hn_pos s hs).ne')
  have hm3_c : ContinuousOn (fun r => -(r ^ 2 * n r ^ 4)) (Icc r₀ R) :=
    ((continuousOn_id.pow 2).mul (hn_c.pow 4)).neg
  have hB_1 : HasParamDerivUpTo 1 (stage3B n ρ' R T) r₀ R :=
    hasParamDerivUpTo_smul_rad 1 hm3_c (hasParamDerivUpTo_shellInt 1 hw3_c hF3_1)
  exact ⟨hF3_1, hB_1⟩

omit [CompleteSpace V] in
/-- Helper 2a for `order3RadialGaugePot_spec`: continuous total Fréchet derivatives of the three
diagonalized stage fields `x ↦ stage1Alpha ... x ‖x‖`, `stage2Beta ... x ‖x‖`, `stage3B ...`. -/
private lemma order3RadialGaugePot_stages_diag_deriv {n ρ' : ℝ → ℝ} {R r₀ : ℝ}
    {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R)
    (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R))
    (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hF1_3 : HasParamDerivUpTo 3 (stage1F T) r₀ R)
    (hF2_2 : HasParamDerivUpTo 2 (stage2F n R T) r₀ R)
    (hF3_1 : HasParamDerivUpTo 1 (stage3F n ρ' R T) r₀ R) :
    let n' : ℝ → ℝ := fun s => (s * ρ' s - rho n s) / s ^ 2
    let A : Set V := Metric.closedBall 0 R \ Metric.ball 0 r₀
    let Dα : V → V →L[ℝ] ℝ := fun x =>
      stage1D1Alpha n R T x ‖x‖ +
        (2 * (n' ‖x‖ / n ‖x‖) * stage1Alpha n R T x ‖x‖ + stage1F T x ‖x‖) •
          innerBilin (radHat x)
    let Dβ : V → V →L[ℝ] (V →L[ℝ] ℝ) := fun x =>
      stage2D1Beta n R T x ‖x‖ +
        (innerBilin (radHat x)).smulRight
          ((‖x‖⁻¹ + 3 * (n' ‖x‖ / n ‖x‖)) • stage2Beta n R T x ‖x‖ +
            (1 / 2 : ℝ) • stage2F n R T x ‖x‖)
    let DB : V → V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ := fun x =>
      fderiv ℝ (fun z => stage3B n ρ' R T z ‖x‖) x +
        (innerBilin (radHat x)).smulRight
          ((2 * ‖x‖⁻¹ + 4 * (n' ‖x‖ / n ‖x‖)) • stage3B n ρ' R T x ‖x‖ +
            stage3F n ρ' R T x ‖x‖)
    ContinuousOn Dα A ∧ ContinuousOn Dβ A ∧ ContinuousOn DB A ∧
    (∀ x ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r₀,
      HasFDerivAt (fun z => stage1Alpha n R T z ‖z‖) (Dα x) x) ∧
    (∀ x ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r₀,
      HasFDerivAt (fun z => stage2Beta n R T z ‖z‖) (Dβ x) x) ∧
    (∀ x ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r₀,
      HasFDerivAt (fun z => stage3B n ρ' R T z ‖z‖) (DB x) x) := by
  intro n' A Dα Dβ DB
  obtain ⟨hn_pos, hn_c, hn'_c, hn_d⟩ := herglotz_shell_n_props hR hr₀0 hr₀R hn hρd hρ'c hm
  have hs_pos : ∀ s ∈ Icc r₀ R, 0 < s := fun s hs => hr₀0.trans_le hs.1
  have hw1_c : ContinuousOn (fun s => (n s ^ 2)⁻¹) (Icc r₀ R) :=
    (hn_c.pow 2).inv₀ fun s hs => pow_ne_zero 2 (hn_pos s hs).ne'
  have hm1_c : ContinuousOn (fun r => -(n r ^ 2)) (Icc r₀ R) := (hn_c.pow 2).neg
  have hw2_c : ContinuousOn (fun s => (s * n s ^ 3)⁻¹) (Icc r₀ R) :=
    (continuousOn_id.mul (hn_c.pow 3)).inv₀ fun s hs =>
      mul_ne_zero (hs_pos s hs).ne' (pow_ne_zero 3 (hn_pos s hs).ne')
  have hm2_c : ContinuousOn (fun r => -(1 / 2 : ℝ) * r * n r ^ 3) (Icc r₀ R) :=
    (continuousOn_const.mul continuousOn_id).mul (hn_c.pow 3)
  have hw3_c : ContinuousOn (fun s => (s ^ 2 * n s ^ 4)⁻¹) (Icc r₀ R) :=
    ((continuousOn_id.pow 2).mul (hn_c.pow 4)).inv₀ fun s hs =>
      mul_ne_zero (pow_ne_zero 2 (hs_pos s hs).ne') (pow_ne_zero 4 (hn_pos s hs).ne')
  have hm3_c : ContinuousOn (fun r => -(r ^ 2 * n r ^ 4)) (Icc r₀ R) :=
    ((continuousOn_id.pow 2).mul (hn_c.pow 4)).neg
  have hm1'_c : ContinuousOn (fun r => -(2 * n r * n' r)) (Icc r₀ R) :=
    ((continuousOn_const.mul hn_c).mul hn'_c).neg
  have hm1_d : ∀ r ∈ Ioo r₀ R, HasDerivAt (fun s => -(n s ^ 2)) (-(2 * n r * n' r)) r :=
    fun r hr => by
      have h := ((hn_d r hr).pow 2).neg
      refine h.congr_deriv ?_; dsimp only [n']; ring
  have hm2'_c : ContinuousOn
      (fun r => -(1 / 2 : ℝ) * (n r ^ 3 + 3 * r * n r ^ 2 * n' r)) (Icc r₀ R) :=
    continuousOn_const.mul ((hn_c.pow 3).add
      (((continuousOn_const.mul continuousOn_id).mul (hn_c.pow 2)).mul hn'_c))
  have hm2_d : ∀ r ∈ Ioo r₀ R, HasDerivAt (fun s => -(1 / 2 : ℝ) * s * n s ^ 3)
      (-(1 / 2 : ℝ) * (n r ^ 3 + 3 * r * n r ^ 2 * n' r)) r := fun r hr => by
    have h := ((hasDerivAt_id' r).const_mul (-(1 / 2 : ℝ))).fun_mul ((hn_d r hr).pow 3)
    refine h.congr_deriv ?_; dsimp only [n', Pi.pow_apply]; ring
  have hm3'_c : ContinuousOn
      (fun r => -(2 * r * n r ^ 4 + 4 * r ^ 2 * n r ^ 3 * n' r)) (Icc r₀ R) :=
    (((continuousOn_const.mul continuousOn_id).mul (hn_c.pow 4)).add
      (((continuousOn_const.mul (continuousOn_id.pow 2)).mul (hn_c.pow 3)).mul hn'_c)).neg
  have hm3_d : ∀ r ∈ Ioo r₀ R, HasDerivAt (fun s => -(s ^ 2 * n s ^ 4))
      (-(2 * r * n r ^ 4 + 4 * r ^ 2 * n r ^ 3 * n' r)) r := fun r hr => by
    have h := (((hasDerivAt_id' r).pow 2).fun_mul ((hn_d r hr).pow 4)).neg
    refine h.congr_deriv ?_; dsimp only [n', Pi.pow_apply]; ring
  obtain ⟨hDα_c_raw, hDα_d_raw⟩ := shellInt_diag_hasFDerivAt hr₀0 hm1_c hm1'_c hm1_d hw1_c
    (hasParamDerivUpTo_pred 1 (hasParamDerivUpTo_pred 2 hF1_3))
  obtain ⟨hDβ_c_raw, hDβ_d_raw⟩ := shellInt_diag_hasFDerivAt hr₀0 hm2_c hm2'_c hm2_d hw2_c
    (hasParamDerivUpTo_pred 1 hF2_2)
  obtain ⟨hDB_c_raw, hDB_d_raw⟩ := shellInt_diag_hasFDerivAt hr₀0 hm3_c hm3'_c hm3_d hw3_c hF3_1
  have hA_memI : ∀ x ∈ A, ‖x‖ ∈ Icc r₀ R := fun x hx =>
    ⟨by have := hx.2; rwa [Metric.mem_ball, dist_zero_right, not_lt] at this,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1⟩
  have hα_rad_eq : ∀ x ∈ A,
      (-(2 * n ‖x‖ * n' ‖x‖)) • (∫ s in ‖x‖..R, (n s ^ 2)⁻¹ • stage1F T x s) -
        ((-(n ‖x‖ ^ 2)) * (n ‖x‖ ^ 2)⁻¹) • stage1F T x ‖x‖ =
      2 * (n' ‖x‖ / n ‖x‖) * stage1Alpha n R T x ‖x‖ + stage1F T x ‖x‖ := fun x hx => by
    have hn0 : n ‖x‖ ≠ 0 := (hn_pos ‖x‖ (hA_memI x hx)).ne'
    simp only [stage1Alpha, smul_eq_mul]
    field_simp [hn0]; ring
  have hβ_rad_eq : ∀ x ∈ A,
      (-(1 / 2 : ℝ) * (n ‖x‖ ^ 3 + 3 * ‖x‖ * n ‖x‖ ^ 2 * n' ‖x‖)) •
          (∫ s in ‖x‖..R, (s * n s ^ 3)⁻¹ • stage2F n R T x s) -
        ((-(1 / 2 : ℝ) * ‖x‖ * n ‖x‖ ^ 3) * (‖x‖ * n ‖x‖ ^ 3)⁻¹) • stage2F n R T x ‖x‖ =
      (‖x‖⁻¹ + 3 * (n' ‖x‖ / n ‖x‖)) • stage2Beta n R T x ‖x‖ +
        (1 / 2 : ℝ) • stage2F n R T x ‖x‖ := fun x hx => by
    have hr0 : ‖x‖ ≠ 0 := (hs_pos ‖x‖ (hA_memI x hx)).ne'
    have hn0 : n ‖x‖ ≠ 0 := (hn_pos ‖x‖ (hA_memI x hx)).ne'
    have hc1 : -(1 / 2 : ℝ) * (n ‖x‖ ^ 3 + 3 * ‖x‖ * n ‖x‖ ^ 2 * n' ‖x‖) =
        (‖x‖⁻¹ + 3 * (n' ‖x‖ / n ‖x‖)) * (-(1 / 2 : ℝ) * ‖x‖ * n ‖x‖ ^ 3) := by
      field_simp [hr0, hn0]
    have hc2 : (-(1 / 2 : ℝ) * ‖x‖ * n ‖x‖ ^ 3) * (‖x‖ * n ‖x‖ ^ 3)⁻¹ = -(1 / 2 : ℝ) := by
      field_simp [hr0, hn0]
    ext w
    simp only [stage2Beta, sub_apply, add_apply, smul_apply, smul_eq_mul]
    rw [hc1, hc2]; ring
  have hB_rad_eq : ∀ x ∈ A,
      (-(2 * ‖x‖ * n ‖x‖ ^ 4 + 4 * ‖x‖ ^ 2 * n ‖x‖ ^ 3 * n' ‖x‖)) •
          (∫ s in ‖x‖..R, (s ^ 2 * n s ^ 4)⁻¹ • stage3F n ρ' R T x s) -
        ((-(‖x‖ ^ 2 * n ‖x‖ ^ 4)) * (‖x‖ ^ 2 * n ‖x‖ ^ 4)⁻¹) • stage3F n ρ' R T x ‖x‖ =
      (2 * ‖x‖⁻¹ + 4 * (n' ‖x‖ / n ‖x‖)) • stage3B n ρ' R T x ‖x‖ +
        stage3F n ρ' R T x ‖x‖ := fun x hx => by
    have hr0 : ‖x‖ ≠ 0 := (hs_pos ‖x‖ (hA_memI x hx)).ne'
    have hn0 : n ‖x‖ ≠ 0 := (hn_pos ‖x‖ (hA_memI x hx)).ne'
    have hc1 : -(2 * ‖x‖ * n ‖x‖ ^ 4 + 4 * ‖x‖ ^ 2 * n ‖x‖ ^ 3 * n' ‖x‖) =
        (2 * ‖x‖⁻¹ + 4 * (n' ‖x‖ / n ‖x‖)) * (-(‖x‖ ^ 2 * n ‖x‖ ^ 4)) := by
      field_simp [hr0, hn0]
    have hc2 : (-(‖x‖ ^ 2 * n ‖x‖ ^ 4)) * (‖x‖ ^ 2 * n ‖x‖ ^ 4)⁻¹ = -1 := by
      field_simp [hr0, hn0]
    ext m
    simp only [stage3B, sub_apply, add_apply, smul_apply, smul_eq_mul]
    rw [hc1, hc2]; ring
  have hDα_c : ContinuousOn Dα A :=
    hDα_c_raw.congr fun x hx => by
      dsimp only [Dα]
      rw [hα_rad_eq x hx]
      ext w; simp [stage1D1Alpha, stage1Alpha, mul_comm]
  have hDβ_c : ContinuousOn Dβ A :=
    hDβ_c_raw.congr fun x hx => by
      dsimp only [Dβ]; rw [hβ_rad_eq x hx]; rfl
  have hDB_c : ContinuousOn DB A :=
    hDB_c_raw.congr fun x hx => by
      dsimp only [DB]; rw [hB_rad_eq x hx]; rfl
  have hopen_sub : Metric.ball (0 : V) R \ Metric.closedBall 0 r₀ ⊆ A := fun x hx =>
    ⟨Metric.ball_subset_closedBall hx.1, fun hb => hx.2 (Metric.ball_subset_closedBall hb)⟩
  have hd_α : ∀ x ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r₀,
      HasFDerivAt (fun z => stage1Alpha n R T z ‖z‖) (Dα x) x := fun x hx => by
    have h := hDα_d_raw x hx
    dsimp only at h; rw [hα_rad_eq x (hopen_sub hx)] at h
    exact h.congr_fderiv (by ext w; simp [Dα, stage1D1Alpha, stage1Alpha, mul_comm])
  have hd_β : ∀ x ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r₀,
      HasFDerivAt (fun z => stage2Beta n R T z ‖z‖) (Dβ x) x := fun x hx => by
    have h := hDβ_d_raw x hx
    dsimp only at h; rwa [hβ_rad_eq x (hopen_sub hx)] at h
  have hd_B : ∀ x ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r₀,
      HasFDerivAt (fun z => stage3B n ρ' R T z ‖z‖) (DB x) x := fun x hx => by
    have h := hDB_d_raw x hx
    dsimp only at h; rwa [hB_rad_eq x (hopen_sub hx)] at h
  exact ⟨hDα_c, hDβ_c, hDB_c, hd_α, hd_β, hd_B⟩

omit [CompleteSpace V] [ProperSpace V] in
private lemma hasFDerivAt_tensorProdCMM2 {x : V} {f g : V → (V →L[ℝ] ℝ)}
    {f' g' : V →L[ℝ] (V →L[ℝ] ℝ)}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun z => tensorProdCMM2 (V := V) (f z) (g z))
      (((tensorProdCMM2 (V := V)).flip (g x)).comp f' +
        ((tensorProdCMM2 (V := V)) (f x)).comp g') x := by
  have h := ((tensorProdCMM2 (V := V)).hasFDerivAt.comp x hf).clm_apply hg
  refine h.congr_fderiv ?_
  ext w m; simp [add_comm]

omit [CompleteSpace V] [ProperSpace V] in
/-- Helper 2b for `order3RadialGaugePot_spec`: continuity of `v, Dv`, boundary vanishing,
and total Fréchet derivative `HasFDerivAt v (Dv x) x` on the open outer shell. -/
private lemma order3RadialGaugePot_cont_and_deriv {n ρ' : ℝ → ℝ} {R r₀ : ℝ}
    {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    (hr₀0 : 0 < r₀)
    (hα_3 : HasParamDerivUpTo 3 (stage1Alpha n R T) r₀ R)
    (hβ_2 : HasParamDerivUpTo 2 (stage2Beta n R T) r₀ R)
    (hB_1 : HasParamDerivUpTo 1 (stage3B n ρ' R T) r₀ R)
    (hDα_c : ContinuousOn (fun x => stage1D1Alpha n R T x ‖x‖ +
      (2 * (((‖x‖ * ρ' ‖x‖ - rho n ‖x‖) / ‖x‖ ^ 2) / n ‖x‖) * stage1Alpha n R T x ‖x‖ +
        stage1F T x ‖x‖) • innerBilin (radHat x))
      (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hDβ_c : ContinuousOn (fun x => stage2D1Beta n R T x ‖x‖ +
      (innerBilin (radHat x)).smulRight
        ((‖x‖⁻¹ + 3 * (((‖x‖ * ρ' ‖x‖ - rho n ‖x‖) / ‖x‖ ^ 2) / n ‖x‖)) •
            stage2Beta n R T x ‖x‖ +
          (1 / 2 : ℝ) • stage2F n R T x ‖x‖))
      (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hDB_c : ContinuousOn (fun x => fderiv ℝ (fun z => stage3B n ρ' R T z ‖x‖) x +
      (innerBilin (radHat x)).smulRight
        ((2 * ‖x‖⁻¹ + 4 * (((‖x‖ * ρ' ‖x‖ - rho n ‖x‖) / ‖x‖ ^ 2) / n ‖x‖)) •
            stage3B n ρ' R T x ‖x‖ +
          stage3F n ρ' R T x ‖x‖))
      (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hd_α : ∀ x ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r₀,
      HasFDerivAt (fun z => stage1Alpha n R T z ‖z‖)
        (stage1D1Alpha n R T x ‖x‖ +
          (2 * (((‖x‖ * ρ' ‖x‖ - rho n ‖x‖) / ‖x‖ ^ 2) / n ‖x‖) * stage1Alpha n R T x ‖x‖ +
            stage1F T x ‖x‖) • innerBilin (radHat x)) x)
    (hd_β : ∀ x ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r₀,
      HasFDerivAt (fun z => stage2Beta n R T z ‖z‖)
        (stage2D1Beta n R T x ‖x‖ +
          (innerBilin (radHat x)).smulRight
            ((‖x‖⁻¹ + 3 * (((‖x‖ * ρ' ‖x‖ - rho n ‖x‖) / ‖x‖ ^ 2) / n ‖x‖)) •
                stage2Beta n R T x ‖x‖ +
              (1 / 2 : ℝ) • stage2F n R T x ‖x‖)) x)
    (hd_B : ∀ x ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r₀,
      HasFDerivAt (fun z => stage3B n ρ' R T z ‖z‖)
        (fderiv ℝ (fun z => stage3B n ρ' R T z ‖x‖) x +
          (innerBilin (radHat x)).smulRight
            ((2 * ‖x‖⁻¹ + 4 * (((‖x‖ * ρ' ‖x‖ - rho n ‖x‖) / ‖x‖ ^ 2) / n ‖x‖)) •
                stage3B n ρ' R T x ‖x‖ +
              stage3F n ρ' R T x ‖x‖)) x) :
    let v := order3RadialGaugePot n ρ' R T
    let Dv := order3RadialGaugePotDeriv n ρ' R T
    ContinuousOn v (Metric.closedBall 0 R \ Metric.ball 0 r₀) ∧
    ContinuousOn Dv (Metric.closedBall 0 R \ Metric.ball 0 r₀) ∧
    (∀ x ∈ Metric.sphere (0 : V) R, v x = 0) ∧
    (∀ x ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r₀, HasFDerivAt v (Dv x) x) := by
  intro v Dv
  let A : Set V := Metric.closedBall 0 R \ Metric.ball 0 r₀
  have hA_memI : ∀ x ∈ A, ‖x‖ ∈ Icc r₀ R := fun x hx =>
    ⟨by have := hx.2; rwa [Metric.mem_ball, dist_zero_right, not_lt] at this,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1⟩
  have hA_ne0 : ∀ x ∈ A, x ≠ 0 := fun x hx => norm_pos_iff.1 (hr₀0.trans_le (hA_memI x hx).1)
  have hdiag_maps : MapsTo (fun x : V => (x, ‖x‖)) A (({y : V | y ≠ 0} : Set V) ×ˢ Icc r₀ R) :=
    fun x hx => ⟨hA_ne0 x hx, hA_memI x hx⟩
  have hdiag_c : ContinuousOn (fun x : V => (x, ‖x‖)) A :=
    continuousOn_id.prodMk continuous_norm.continuousOn
  have hα_c : ContinuousOn (fun x => stage1Alpha n R T x ‖x‖) A :=
    hα_3.1.comp hdiag_c hdiag_maps
  have hβ_c : ContinuousOn (fun x => stage2Beta n R T x ‖x‖) A :=
    hβ_2.1.comp hdiag_c hdiag_maps
  have hB_c : ContinuousOn (fun x => stage3B n ρ' R T x ‖x‖) A :=
    hB_1.1.comp hdiag_c hdiag_maps
  have hω_c : ContinuousOn (radHat : V → V) A :=
    (continuous_norm.continuousOn.inv₀
      fun x hx => norm_ne_zero_iff.2 (hA_ne0 x hx)).smul continuousOn_id
  have hω_sl_c : ContinuousOn (fun x : V => innerBilin (radHat x)) A :=
    (innerBilin (V := V)).continuous.comp_continuousOn hω_c
  have hproj_c : ContinuousOn (radProj : V → V →L[ℝ] V) A :=
    continuousOn_const.sub
      (((ContinuousLinearMap.smulRightL ℝ V V).continuous.comp_continuousOn hω_sl_c).clm_apply hω_c)
  have hdω_sl_c : ContinuousOn
      (fun x : V => ‖x‖⁻¹ • ((innerBilin (V := V)).comp (radProj x))) A :=
    (continuous_norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.2 (hA_ne0 x hx)).smul
      (((ContinuousLinearMap.compL ℝ V V (V →L[ℝ] ℝ))
        (innerBilin (V := V))).continuous.comp_continuousOn hproj_c)
  let tp := tensorProdCMM2 (V := V)
  have hv_c : ContinuousOn v A := by
    have h1 := hα_c.smul ((tp.continuous.comp_continuousOn hω_sl_c).clm_apply hω_sl_c)
    have h2 := (tp.continuous.comp_continuousOn hω_sl_c).clm_apply hβ_c
    have h3 := (tp.continuous.comp_continuousOn hβ_c).clm_apply hω_sl_c
    exact ((h1.add h2).add h3).add hB_c
  have hDv_c : ContinuousOn Dv A := by
    have : ContinuousAdd (V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ) :=
      (inferInstance : IsTopologicalAddGroup
        (V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ)).toContinuousAdd
    have hωω_c : ContinuousOn
        (fun x => tp (innerBilin (radHat x)) (innerBilin (radHat x))) A :=
      (tp.continuous.comp_continuousOn hω_sl_c).clm_apply hω_sl_c
    have hDα_smul : ContinuousOn
        (fun x => (stage1D1Alpha n R T x ‖x‖ +
          (2 * (((‖x‖ * ρ' ‖x‖ - rho n ‖x‖) / ‖x‖ ^ 2) / n ‖x‖) * stage1Alpha n R T x ‖x‖ +
            stage1F T x ‖x‖) • innerBilin (radHat x)).smulRight
          (tp (innerBilin (radHat x)) (innerBilin (radHat x)))) A := by
      have hsm := ((ContinuousLinearMap.smulRightL ℝ ℝ
        (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ)) 1).continuous.comp_continuousOn hωω_c
      exact (hsm.clm_comp hDα_c).congr fun x _ => by ext w m; simp; ring
    have ht1_c := (hDα_smul.add
      (hα_c.smul ((tp.flip.continuous.comp_continuousOn hω_sl_c).clm_comp hdω_sl_c))).add
      (hα_c.smul ((tp.continuous.comp_continuousOn hω_sl_c).clm_comp hdω_sl_c))
    have ht2_c := ((tp.flip.continuous.comp_continuousOn hβ_c).clm_comp hdω_sl_c).add
      ((tp.continuous.comp_continuousOn hω_sl_c).clm_comp hDβ_c)
    have ht3_c := ((tp.flip.continuous.comp_continuousOn hω_sl_c).clm_comp hDβ_c).add
      ((tp.continuous.comp_continuousOn hβ_c).clm_comp hdω_sl_c)
    exact (((ht1_c.add ht2_c).add ht3_c).add hDB_c).congr fun x _ => by
      ext w m
      simp only [Dv, order3RadialGaugePotDeriv, tp, Pi.add_apply, Pi.smul_apply',
        Function.comp_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.smulRight_apply,
        tensorProdCMM2_apply, innerBilin_apply, inner_smul_left, conj_trivial, smul_eq_mul]
      ring
  have hv_bdry : ∀ x ∈ Metric.sphere (0 : V) R, v x = 0 := fun x hx => by
    have hnx : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    simp [v, order3RadialGaugePot, stage1Alpha, stage2Beta, stage3B, hnx]
  have hv_d : ∀ x ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r₀, HasFDerivAt v (Dv x) x := by
    intro x hx
    have hxA : x ∈ A := ⟨Metric.ball_subset_closedBall hx.1,
      fun hb => hx.2 (Metric.ball_subset_closedBall hb)⟩
    have hx0 : x ≠ 0 := hA_ne0 x hxA
    have hd_ωsl : HasFDerivAt (fun z : V => innerBilin (radHat z))
        (‖x‖⁻¹ • ((innerBilin (V := V)).comp (radProj x))) x := by
      have h := (innerBilin (V := V)).hasFDerivAt.comp x (hasFDerivAt_radHat hx0)
      exact h.congr_fderiv (by ext w u; simp)
    have hd_ωω := hasFDerivAt_tensorProdCMM2 hd_ωsl hd_ωsl
    have hd_t1 := (hd_α x hx).fun_smul hd_ωω
    have hd_t2 := hasFDerivAt_tensorProdCMM2 hd_ωsl (hd_β x hx)
    have hd_t3 := hasFDerivAt_tensorProdCMM2 (hd_β x hx) hd_ωsl
    have hall := ((hd_t1.fun_add hd_t2).fun_add hd_t3).fun_add (hd_B x hx)
    refine hall.congr_fderiv ?_
    ext w m
    simp only [Dv, order3RadialGaugePotDeriv, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.smulRight_apply, tensorProdCMM2_apply, innerBilin_apply,
      inner_smul_left, conj_trivial, smul_eq_mul]
    ring
  exact ⟨hv_c, hDv_c, hv_bdry, hv_d⟩

omit [CompleteSpace V] [ProperSpace V] in
private lemma isSym2_of_swap {M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ}
    (h12 : ∀ a b : V, M ![a, b] = M ![b, a]) : IsSymMultilinear 2 M := by
  intro σ m
  have hm1 : (m ∘ ⇑σ) = ![m (σ 0), m (σ 1)] := by ext j; fin_cases j <;> rfl
  have hm2 : m = ![m 0, m 1] := by ext j; fin_cases j <;> rfl
  have hcases : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
    have hne : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
    generalize σ 0 = a at hne ⊢
    generalize σ 1 = b at hne ⊢
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hne | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
  conv_lhs => rw [hm1]
  conv_rhs => rw [hm2]
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]
  · rw [h0, h1]; exact h12 (m 1) (m 0)

omit [CompleteSpace V] [ProperSpace V] in
/-- Helper 3 for `order3RadialGaugePot_spec`: radial orthogonality & symmetry of `β, B, v`. -/
private lemma order3RadialGaugePot_ortho_symm {n ρ' : ℝ → ℝ} {R r₀ : ℝ}
    {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R)
    (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R))
    (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hT_sym : ∀ x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀, IsSymMultilinear 3 (T x))
    (hF2_2 : HasParamDerivUpTo 2 (stage2F n R T) r₀ R)
    (hF3_1 : HasParamDerivUpTo 1 (stage3F n ρ' R T) r₀ R) :
    (∀ y : V, y ≠ 0 → ∀ r ∈ Icc r₀ R, stage2Beta n R T y r (radHat y) = 0) ∧
    (∀ y : V, y ≠ 0 → ∀ r ∈ Icc r₀ R, ∀ u : V, stage3B n ρ' R T y r ![radHat y, u] = 0) ∧
    (∀ y : V, y ≠ 0 → ∀ r ∈ Icc r₀ R, ∀ u : V, stage3B n ρ' R T y r ![u, radHat y] = 0) ∧
    (∀ y : V, y ≠ 0 → ∀ r ∈ Icc r₀ R, ∀ u₁ u₂ : V,
      stage3B n ρ' R T y r ![u₁, u₂] = stage3B n ρ' R T y r ![u₂, u₁]) ∧
    (∀ x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀,
      IsSymMultilinear 2 (order3RadialGaugePot n ρ' R T x)) := by
  let A : Set V := Metric.closedBall 0 R \ Metric.ball 0 r₀
  let v := order3RadialGaugePot n ρ' R T
  obtain ⟨hn_pos, hn_c, -, -⟩ := herglotz_shell_n_props hR hr₀0 hr₀R hn hρd hρ'c hm
  have hs_pos : ∀ s ∈ Icc r₀ R, 0 < s := fun s hs => hr₀0.trans_le hs.1
  have hray_in_A : ∀ p ∈ ({y : V | y ≠ 0} : Set V) ×ˢ Icc r₀ R, p.2 • radHat p.1 ∈ A := by
    intro p hp
    have hnrm : ‖p.2 • radHat p.1‖ = p.2 := by
      rw [norm_smul, Real.norm_of_nonneg (hs_pos p.2 hp.2).le, radHat_norm hp.1, mul_one]
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right, hnrm]; exact hp.2.2,
      by rw [Metric.mem_ball, dist_zero_right, hnrm, not_lt]; exact hp.2.1⟩
  have hA_memI : ∀ x ∈ A, ‖x‖ ∈ Icc r₀ R := fun x hx =>
    ⟨by have := hx.2; rwa [Metric.mem_ball, dist_zero_right, not_lt] at this,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1⟩
  have hA_ne0 : ∀ x ∈ A, x ≠ 0 := fun x hx => norm_pos_iff.1 (hr₀0.trans_le (hA_memI x hx).1)
  have hw2_c : ContinuousOn (fun s => (s * n s ^ 3)⁻¹) (Icc r₀ R) :=
    (continuousOn_id.mul (hn_c.pow 3)).inv₀ fun s hs =>
      mul_ne_zero (hs_pos s hs).ne' (pow_ne_zero 3 (hn_pos s hs).ne')
  have hw3_c : ContinuousOn (fun s => (s ^ 2 * n s ^ 4)⁻¹) (Icc r₀ R) :=
    ((continuousOn_id.pow 2).mul (hn_c.pow 4)).inv₀ fun s hs =>
      mul_ne_zero (pow_ne_zero 2 (hs_pos s hs).ne') (pow_ne_zero 4 (hn_pos s hs).ne')
  have hβ_int : ∀ y : V, y ≠ 0 → ∀ r ∈ Icc r₀ R,
      IntervalIntegrable (fun s => (s * n s ^ 3)⁻¹ • stage2F n R T y s) volume r R :=
    fun y hy r hr =>
      (hw2_c.smul (hF2_2.1.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs => ⟨hy, hs⟩)).mono (uIcc_subset_Icc hr ⟨hr.1.trans hr.2, le_rfl⟩)
        |>.intervalIntegrable
  have hB_int : ∀ y : V, y ≠ 0 → ∀ r ∈ Icc r₀ R,
      IntervalIntegrable (fun s => (s ^ 2 * n s ^ 4)⁻¹ • stage3F n ρ' R T y s) volume r R :=
    fun y hy r hr =>
      (hw3_c.smul (hF3_1.1.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs => ⟨hy, hs⟩)).mono (uIcc_subset_Icc hr ⟨hr.1.trans hr.2, le_rfl⟩)
        |>.intervalIntegrable
  have hβ_rad0 : ∀ y : V, y ≠ 0 → ∀ r ∈ Icc r₀ R, stage2Beta n R T y r (radHat y) = 0 :=
    fun y hy r hr => by
      dsimp only [stage2Beta]
      rw [smul_apply, smul_eq_mul]
      have hcomm := clm_apply_intervalIntegral
        (ContinuousLinearMap.apply ℝ ℝ (radHat y)) (hβ_int y hy r hr)
      simp only [ContinuousLinearMap.apply_apply] at hcomm
      rw [hcomm]
      have h0 : ∫ s in r..R, ((s * n s ^ 3)⁻¹ • stage2F n R T y s) (radHat y) = 0 := by
        refine (intervalIntegral.integral_congr fun s _ => ?_).trans intervalIntegral.integral_zero
        simp [stage2F_rad_zero hy s]
      rw [h0, mul_zero]
  have hB_radL0 : ∀ y : V, y ≠ 0 → ∀ r ∈ Icc r₀ R, ∀ u : V,
      stage3B n ρ' R T y r ![radHat y, u] = 0 := fun y hy r hr u => by
    dsimp only [stage3B]
    rw [smul_apply, smul_eq_mul]
    have hcomm := clm_apply_intervalIntegral (cmm2EvalAt (radHat y) u) (hB_int y hy r hr)
    simp only [cmm2EvalAt_apply] at hcomm
    rw [hcomm]
    have h0 : ∫ s in r..R, ((s ^ 2 * n s ^ 4)⁻¹ • stage3F n ρ' R T y s) ![radHat y, u] = 0 := by
      refine (intervalIntegral.integral_congr fun s _ => ?_).trans intervalIntegral.integral_zero
      simp [stage3F_rad_left hy s u]
    rw [h0, mul_zero]
  have hB_radR0 : ∀ y : V, y ≠ 0 → ∀ r ∈ Icc r₀ R, ∀ u : V,
      stage3B n ρ' R T y r ![u, radHat y] = 0 := fun y hy r hr u => by
    dsimp only [stage3B]
    rw [smul_apply, smul_eq_mul]
    have hcomm := clm_apply_intervalIntegral (cmm2EvalAt u (radHat y)) (hB_int y hy r hr)
    simp only [cmm2EvalAt_apply] at hcomm
    rw [hcomm]
    have h0 : ∫ s in r..R, ((s ^ 2 * n s ^ 4)⁻¹ • stage3F n ρ' R T y s) ![u, radHat y] = 0 := by
      refine (intervalIntegral.integral_congr fun s _ => ?_).trans intervalIntegral.integral_zero
      simp [stage3F_rad_right hy s u]
    rw [h0, mul_zero]
  have hB_symm : ∀ y : V, y ≠ 0 → ∀ r ∈ Icc r₀ R, ∀ u₁ u₂ : V,
      stage3B n ρ' R T y r ![u₁, u₂] = stage3B n ρ' R T y r ![u₂, u₁] := fun y hy r hr u₁ u₂ => by
    dsimp only [stage3B]
    simp only [smul_apply, smul_eq_mul]; congr 1
    have h1 := clm_apply_intervalIntegral (cmm2EvalAt u₁ u₂) (hB_int y hy r hr)
    have h2 := clm_apply_intervalIntegral (cmm2EvalAt u₂ u₁) (hB_int y hy r hr)
    simp only [cmm2EvalAt_apply] at h1 h2
    rw [h1, h2]
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hsI : s ∈ Icc r₀ R := uIcc_subset_Icc hr ⟨hr.1.trans hr.2, le_rfl⟩ hs
    simp only [smul_apply, smul_eq_mul]
    congr 1
    exact stage3F_symm (hT_sym _ (hray_in_A (y, s) ⟨hy, hsI⟩)) u₁ u₂
  have hv_sym : ∀ x ∈ A, IsSymMultilinear 2 (v x) := fun x hx =>
    isSym2_of_swap fun a b => by
      simp only [v, order3RadialGaugePot, add_apply, smul_apply, tensorProdCMM2_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, innerBilin_apply, smul_eq_mul]
      rw [hB_symm x (hA_ne0 x hx) ‖x‖ (hA_memI x hx) a b]; ring
  exact ⟨hβ_rad0, hB_radL0, hB_radR0, hB_symm, hv_sym⟩

omit [CompleteSpace V] [ProperSpace V] in
/-- Helper 4a for `order3RadialGaugePot_spec`: exact 3-sector radial-gauge cancellation
at `x ∈ Metric.closedBall 0 R \ Metric.ball 0 r₀` for `(ω, ω, ω)`, `(ω, ω, w)`, `(ω, w, w)`. -/
private lemma order3RadialGaugePot_sectors {n ρ' : ℝ → ℝ} {R r₀ : ℝ}
    {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R)
    (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R))
    (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hT_sym : ∀ x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀, IsSymMultilinear 3 (T x))
    (hα_3 : HasParamDerivUpTo 3 (stage1Alpha n R T) r₀ R)
    (hβ_2 : HasParamDerivUpTo 2 (stage2Beta n R T) r₀ R)
    (hB_1 : HasParamDerivUpTo 1 (stage3B n ρ' R T) r₀ R)
    (hβ_rad0 : ∀ y : V, y ≠ 0 → ∀ r ∈ Icc r₀ R, stage2Beta n R T y r (radHat y) = 0)
    (hB_radL0 : ∀ y : V, y ≠ 0 → ∀ r ∈ Icc r₀ R, ∀ u : V, stage3B n ρ' R T y r ![radHat y, u] = 0)
    (hB_radR0 : ∀ y : V, y ≠ 0 → ∀ r ∈ Icc r₀ R, ∀ u : V, stage3B n ρ' R T y r ![u, radHat y] = 0)
    (hB_symm : ∀ y : V, y ≠ 0 → ∀ r ∈ Icc r₀ R, ∀ u₁ u₂ : V,
      stage3B n ρ' R T y r ![u₁, u₂] = stage3B n ρ' R T y r ![u₂, u₁])
    (hv_sym : ∀ x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀,
      IsSymMultilinear 2 (order3RadialGaugePot n ρ' R T x))
    {x : V} (hxA : x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀) :
    let n' : ℝ → ℝ := fun s => (s * ρ' s - rho n s) / s ^ 2
    let v := order3RadialGaugePot n ρ' R T
    let Dv := order3RadialGaugePotDeriv n ρ' R T
    conformalSymCovDeriv3 n n' v Dv x ![radHat x, radHat x, radHat x] =
        T x ![radHat x, radHat x, radHat x] ∧
    (∀ w : V, inner ℝ (radHat x) w = 0 →
      conformalSymCovDeriv3 n n' v Dv x ![radHat x, radHat x, w] =
        T x ![radHat x, radHat x, w]) ∧
    (∀ w : V, inner ℝ (radHat x) w = 0 →
      conformalSymCovDeriv3 n n' v Dv x ![radHat x, w, w] = T x ![radHat x, w, w]) := by
  intro n' v Dv
  obtain ⟨hn_pos, -, -, -⟩ := herglotz_shell_n_props hR hr₀0 hr₀R hn hρd hρ'c hm
  have hxI : ‖x‖ ∈ Icc r₀ R :=
    ⟨by have := hxA.2; rwa [Metric.mem_ball, dist_zero_right, not_lt] at this,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hxA.1⟩
  have hnx : 0 < ‖x‖ := hr₀0.trans_le hxI.1
  have hx0 : x ≠ 0 := norm_pos_iff.1 hnx
  have hω_norm : ‖radHat x‖ = 1 := radHat_norm hx0
  have hω_ne0 : radHat x ≠ 0 := norm_pos_iff.1 (by rw [hω_norm]; exact zero_lt_one)
  have hω_inner : inner ℝ (radHat x) (radHat x) = 1 := by
    rw [real_inner_self_eq_norm_sq, hω_norm, one_pow]
  have hrx : ‖x‖ • radHat x = x := by
    dsimp only [radHat]; rw [smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
  have hD1B_symm : ∀ h u₁ u₂ : V,
      fderiv ℝ (fun z => stage3B n ρ' R T z ‖x‖) x h ![u₁, u₂] =
        fderiv ℝ (fun z => stage3B n ρ' R T z ‖x‖) x h ![u₂, u₁] := fun h u₁ u₂ => by
    have hdiff : DifferentiableAt ℝ (fun z => stage3B n ρ' R T z ‖x‖) x :=
      (hB_1.2.1 ‖x‖ hxI x hx0).differentiableAt (isOpen_ne_zero.mem_nhds hx0)
    have h1 : HasFDerivAt (fun z => cmm2EvalAt u₁ u₂ (stage3B n ρ' R T z ‖x‖))
        ((cmm2EvalAt u₁ u₂).comp (fderiv ℝ (fun z => stage3B n ρ' R T z ‖x‖) x)) x :=
      (cmm2EvalAt u₁ u₂).hasFDerivAt.comp x hdiff.hasFDerivAt
    have h2 : HasFDerivAt (fun z => cmm2EvalAt u₂ u₁ (stage3B n ρ' R T z ‖x‖))
        ((cmm2EvalAt u₂ u₁).comp (fderiv ℝ (fun z => stage3B n ρ' R T z ‖x‖) x)) x :=
      (cmm2EvalAt u₂ u₁).hasFDerivAt.comp x hdiff.hasFDerivAt
    have hev : (fun z => cmm2EvalAt u₁ u₂ (stage3B n ρ' R T z ‖x‖)) =ᶠ[𝓝 x]
        (fun z => cmm2EvalAt u₂ u₁ (stage3B n ρ' R T z ‖x‖)) := by
      filter_upwards [isOpen_ne_zero.mem_nhds hx0] with z hz
      exact hB_symm z hz ‖x‖ hxI u₁ u₂
    have hfeq := (h1.congr_of_eventuallyEq hev.symm).unique h2
    exact congr_fun (congr_arg DFunLike.coe hfeq) h
  have hDv_sym : ∀ h : V, IsSymMultilinear 2 (Dv x h) := fun h =>
    isSym2_of_swap fun a b => by
      simp only [Dv, order3RadialGaugePotDeriv, add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.smulRight_apply, tensorProdCMM2_apply, innerBilin_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      rw [hD1B_symm h a b, hB_symm x hx0 ‖x‖ hxI a b,
        stage3F_symm (by rw [hrx]; exact hT_sym x hxA) a b]
      ring
  have hα_hom := fderiv_zero_homog hx0 (fun c hc y _ => stage1Alpha_homog hc ‖x‖)
    ((hα_3.2.1 ‖x‖ hxI x hx0).differentiableAt (isOpen_ne_zero.mem_nhds hx0))
    ((hα_3.2.1 ‖x‖ hxI (radHat x) hω_ne0).differentiableAt (isOpen_ne_zero.mem_nhds hω_ne0))
  have hβ_hom := fderiv_zero_homog hx0 (fun c hc y _ => stage2Beta_homog hc ‖x‖)
    ((hβ_2.2.1 ‖x‖ hxI x hx0).differentiableAt (isOpen_ne_zero.mem_nhds hx0))
    ((hβ_2.2.1 ‖x‖ hxI (radHat x) hω_ne0).differentiableAt (isOpen_ne_zero.mem_nhds hω_ne0))
  have hB_hom := fderiv_zero_homog hx0 (fun c hc y _ => stage3B_homog hc ‖x‖)
    ((hB_1.2.1 ‖x‖ hxI x hx0).differentiableAt (isOpen_ne_zero.mem_nhds hx0))
    ((hB_1.2.1 ‖x‖ hxI (radHat x) hω_ne0).differentiableAt (isOpen_ne_zero.mem_nhds hω_ne0))
  have hD1β_rad : ∀ w : V, inner ℝ (radHat x) w = 0 →
      stage2D1Beta n R T x ‖x‖ w (radHat x) = -(‖x‖⁻¹ * stage2Beta n R T x ‖x‖ w) :=
    fun w hw => by
      have hβd : HasFDerivAt (fun z => stage2Beta n R T z ‖x‖) (stage2D1Beta n R T x ‖x‖) x :=
        ((hβ_2.2.1 ‖x‖ hxI x hx0).differentiableAt (isOpen_ne_zero.mem_nhds hx0)).hasFDerivAt
      have hprod := hβd.clm_apply (hasFDerivAt_radHat hx0)
      have hzero : HasFDerivAt (fun z => stage2Beta n R T z ‖x‖ (radHat z)) (0 : V →L[ℝ] ℝ) x := by
        refine (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ne_zero.mem_nhds hx0] with z hz
        exact hβ_rad0 z hz ‖x‖ hxI
      have heq := hprod.unique hzero
      have hw_app := congr_fun (congr_arg DFunLike.coe heq) w
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        smul_apply, zero_apply, radProj_of_orth hw, map_smul, smul_eq_mul] at hw_app
      linarith
  have hD1B_rad : ∀ w u : V, inner ℝ (radHat x) w = 0 →
      fderiv ℝ (fun z => stage3B n ρ' R T z ‖x‖) x w ![radHat x, u] =
        -(‖x‖⁻¹ * stage3B n ρ' R T x ‖x‖ ![w, u]) :=
    fun w u hw => by
      have hBd : HasFDerivAt (fun z => stage3B n ρ' R T z ‖x‖)
          (fderiv ℝ (fun z => stage3B n ρ' R T z ‖x‖) x) x :=
        ((hB_1.2.1 ‖x‖ hxI x hx0).differentiableAt (isOpen_ne_zero.mem_nhds hx0)).hasFDerivAt
      have hprod := ((cmm2ToBilin (V := V)).hasFDerivAt.comp x hBd).clm_apply
        (hasFDerivAt_radHat hx0)
      have hzero : HasFDerivAt
          (fun z => (cmm2ToBilin (V := V)) (stage3B n ρ' R T z ‖x‖) (radHat z))
          (0 : V →L[ℝ] (V →L[ℝ] ℝ)) x := by
        refine (hasFDerivAt_const (0 : V →L[ℝ] ℝ) x).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ne_zero.mem_nhds hx0] with z hz
        ext z'; exact hB_radL0 z hz ‖x‖ hxI z'
      have heq := hprod.unique hzero
      have hw_app :=
        congr_fun (congr_arg DFunLike.coe (congr_fun (congr_arg DFunLike.coe heq) w)) u
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        Function.comp_apply, smul_apply, zero_apply, radProj_of_orth hw, map_smul] at hw_app
      simp only [cmm2ToBilin_apply, smul_eq_mul] at hw_app
      linarith
  have hv_ωω : v x ![radHat x, radHat x] = stage1Alpha n R T x ‖x‖ := by
    simp only [v, order3RadialGaugePot, add_apply, smul_apply, tensorProdCMM2_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, innerBilin_apply, smul_eq_mul,
      hω_inner, hβ_rad0 x hx0 ‖x‖ hxI, hB_radL0 x hx0 ‖x‖ hxI]
    ring
  have hv_ωw : ∀ w : V, inner ℝ (radHat x) w = 0 →
      v x ![radHat x, w] = stage2Beta n R T x ‖x‖ w := fun w hw => by
    simp only [v, order3RadialGaugePot, add_apply, smul_apply, tensorProdCMM2_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, innerBilin_apply, smul_eq_mul,
      hω_inner, hw, hβ_rad0 x hx0 ‖x‖ hxI, hB_radL0 x hx0 ‖x‖ hxI]
    ring
  have hv_ww : ∀ w : V, inner ℝ (radHat x) w = 0 →
      v x ![w, w] = stage3B n ρ' R T x ‖x‖ ![w, w] := fun w hw => by
    simp only [v, order3RadialGaugePot, add_apply, smul_apply, tensorProdCMM2_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, innerBilin_apply, smul_eq_mul, hw]
    ring
  have hΓ_ωω : conformalChristoffelBilin n n' x (radHat x) (radHat x) =
      (n' ‖x‖ / n ‖x‖) • radHat x := by
    rw [conformalChristoffelBilin_apply]
    change (n' ‖x‖ / n ‖x‖) • (inner ℝ (radHat x) (radHat x) • radHat x +
      inner ℝ (radHat x) (radHat x) • radHat x - inner ℝ (radHat x) (radHat x) • radHat x) = _
    rw [hω_inner, one_smul, add_sub_cancel_right]
  have hΓ_ωw : ∀ w : V, inner ℝ (radHat x) w = 0 →
      conformalChristoffelBilin n n' x (radHat x) w = (n' ‖x‖ / n ‖x‖) • w := fun w hw => by
    rw [conformalChristoffelBilin_apply]
    change (n' ‖x‖ / n ‖x‖) • (inner ℝ (radHat x) (radHat x) • w +
      inner ℝ (radHat x) w • radHat x - inner ℝ (radHat x) w • radHat x) = _
    rw [hω_inner, hw, one_smul, zero_smul, add_zero, sub_zero]
  have hΓ_ww : ∀ w : V, inner ℝ (radHat x) w = 0 →
      conformalChristoffelBilin n n' x w w = (-(n' ‖x‖ / n ‖x‖ * ‖w‖ ^ 2)) • radHat x :=
    fun w hw => by
      rw [conformalChristoffelBilin_apply]
      change (n' ‖x‖ / n ‖x‖) • (inner ℝ (radHat x) w • w +
        inner ℝ (radHat x) w • w - inner ℝ w w • radHat x) = _
      rw [hw, zero_smul, add_zero, zero_sub, real_inner_self_eq_norm_sq, smul_neg, smul_smul,
        neg_smul]
  have hsec1 : conformalSymCovDeriv3 n n' v Dv x ![radHat x, radHat x, radHat x] =
      T x ![radHat x, radHat x, radHat x] := by
    have hDv_ωωω : Dv x (radHat x) ![radHat x, radHat x] =
        2 * (n' ‖x‖ / n ‖x‖) * stage1Alpha n R T x ‖x‖ + T x ![radHat x, radHat x, radHat x] := by
      simp only [Dv, n', order3RadialGaugePotDeriv, Matrix.cons_val_zero, Matrix.cons_val_one,
        add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.smulRight_apply, tensorProdCMM2_apply, innerBilin_apply,
        smul_eq_mul, radProj_self hx0, smul_zero, inner_zero_left,
        show stage1D1Alpha n R T x ‖x‖ (radHat x) = 0 from hα_hom.1,
        show stage2D1Beta n R T x ‖x‖ (radHat x) = 0 from hβ_hom.1,
        show fderiv ℝ (fun z => stage3B n ρ' R T z ‖x‖) x (radHat x) = 0 from hB_hom.1,
        zero_apply, hω_inner, hβ_rad0 x hx0 ‖x‖ hxI, hB_radL0 x hx0 ‖x‖ hxI,
        stage2F_rad_zero hx0 ‖x‖, stage3F_rad_left hx0 ‖x‖, stage1F, hrx]
      have hdiag3 : (fun _ : Fin 3 => radHat x) = ![radHat x, radHat x, radHat x] := by
        ext i; fin_cases i <;> rfl
      rw [hdiag3]; ring
    rw [conformalSymCovDeriv3_eval_sym n n' (hv_sym x hxA) hDv_sym (radHat x) (radHat x) (radHat x)]
    dsimp only
    rw [hDv_ωωω, hΓ_ωω]
    have hsc : v x ![(n' ‖x‖ / n ‖x‖) • radHat x, radHat x] =
        (n' ‖x‖ / n ‖x‖) * stage1Alpha n R T x ‖x‖ := by
      have h := (v x).map_update_smul ![radHat x, radHat x] 0 (n' ‖x‖ / n ‖x‖) (radHat x)
      have h0 : Function.update (![radHat x, radHat x] : Fin 2 → V) 0
          ((n' ‖x‖ / n ‖x‖) • radHat x) = ![(n' ‖x‖ / n ‖x‖) • radHat x, radHat x] := by
        ext j; fin_cases j <;> rfl
      have h1 : Function.update (![radHat x, radHat x] : Fin 2 → V) 0 (radHat x) =
          ![radHat x, radHat x] := by ext j; fin_cases j <;> rfl
      rw [h0, h1, hv_ωω] at h; simpa using h
    rw [hsc]; ring
  have hsec2 : ∀ w : V, inner ℝ (radHat x) w = 0 →
      conformalSymCovDeriv3 n n' v Dv x ![radHat x, radHat x, w] =
        T x ![radHat x, radHat x, w] := fun w hw => by
    have hDv_ωωw : Dv x (radHat x) ![radHat x, w] =
        (‖x‖⁻¹ + 3 * (n' ‖x‖ / n ‖x‖)) * stage2Beta n R T x ‖x‖ w +
          (1 / 2 : ℝ) * (3 * T x ![radHat x, radHat x, w] - stage1D1Alpha n R T x ‖x‖ w) := by
      have hF2w : stage2F n R T x ‖x‖ w =
          3 * T x ![radHat x, radHat x, w] - stage1D1Alpha n R T x ‖x‖ w := by
        simp only [stage2F, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
          cmm2ToBilin_apply, cmm3Eval1_apply, radProj_of_orth hw, hrx, smul_eq_mul]
        congr 1
        have hhom := congr_fun (congr_arg DFunLike.coe hα_hom.2) w
        simpa [stage1D1Alpha, smul_apply, smul_eq_mul] using hhom
      simp only [Dv, n', order3RadialGaugePotDeriv, Matrix.cons_val_zero, Matrix.cons_val_one,
        add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.smulRight_apply, tensorProdCMM2_apply, innerBilin_apply,
        smul_eq_mul, radProj_self hx0, smul_zero, inner_zero_left,
        show stage1D1Alpha n R T x ‖x‖ (radHat x) = 0 from hα_hom.1,
        show stage2D1Beta n R T x ‖x‖ (radHat x) = 0 from hβ_hom.1,
        show fderiv ℝ (fun z => stage3B n ρ' R T z ‖x‖) x (radHat x) = 0 from hB_hom.1,
        zero_apply, hω_inner, hw, hβ_rad0 x hx0 ‖x‖ hxI, hB_radL0 x hx0 ‖x‖ hxI,
        stage2F_rad_zero hx0 ‖x‖, stage3F_rad_left hx0 ‖x‖, hF2w]
      ring
    have hDv_wωω : Dv x w ![radHat x, radHat x] =
        stage1D1Alpha n R T x ‖x‖ w - 2 * ‖x‖⁻¹ * stage2Beta n R T x ‖x‖ w := by
      simp only [Dv, order3RadialGaugePotDeriv, Matrix.cons_val_zero, Matrix.cons_val_one,
        add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.smulRight_apply, tensorProdCMM2_apply, innerBilin_apply,
        smul_eq_mul, radProj_of_orth hw, inner_smul_left, conj_trivial, hω_inner, hw,
        hβ_rad0 x hx0 ‖x‖ hxI, hB_radL0 x hx0 ‖x‖ hxI, hD1β_rad w hw,
        hD1B_rad w (radHat x) hw, hB_radR0 x hx0 ‖x‖ hxI]
      rw [real_inner_comm (radHat x) w, hw]; ring
    have hv_sc : ∀ c : ℝ, v x ![c • radHat x, w] = c * stage2Beta n R T x ‖x‖ w := fun c => by
      have h := (v x).map_update_smul ![radHat x, w] 0 c (radHat x)
      have h0 : Function.update (![radHat x, w] : Fin 2 → V) 0 (c • radHat x) =
          ![c • radHat x, w] := by ext j; fin_cases j <;> rfl
      have h1 : Function.update (![radHat x, w] : Fin 2 → V) 0 (radHat x) =
          ![radHat x, w] := by ext j; fin_cases j <;> rfl
      rw [h0, h1, hv_ωw w hw] at h; simpa using h
    have hv_sc' : ∀ c : ℝ, v x ![c • w, radHat x] = c * stage2Beta n R T x ‖x‖ w := fun c => by
      have hsym := hv_sym x hxA (Equiv.swap (0 : Fin 2) 1) ![radHat x, c • w]
      have heq : (![radHat x, c • w] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![c • w, radHat x] := by
        ext j; fin_cases j <;> rfl
      rw [heq] at hsym
      rw [hsym]
      have h := (v x).map_update_smul ![radHat x, w] 1 c w
      have h0 : Function.update (![radHat x, w] : Fin 2 → V) 1 (c • w) = ![radHat x, c • w] := by
        ext j; fin_cases j <;> rfl
      have h1 : Function.update (![radHat x, w] : Fin 2 → V) 1 w = ![radHat x, w] := by
        ext j; fin_cases j <;> rfl
      rw [h0, h1, hv_ωw w hw] at h; simpa using h
    have hDv_ωwω : Dv x (radHat x) ![w, radHat x] = Dv x (radHat x) ![radHat x, w] := by
      have h := hDv_sym (radHat x) (Equiv.swap (0 : Fin 2) 1) ![radHat x, w]
      have heq : (![radHat x, w] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![w, radHat x] := by
        ext j; fin_cases j <;> rfl
      rwa [heq] at h
    rw [conformalSymCovDeriv3_eval_sym n n' (hv_sym x hxA) hDv_sym (radHat x) (radHat x) w]
    dsimp only
    rw [hDv_ωwω, hDv_ωωw, hDv_wωω, hΓ_ωω, hΓ_ωw w hw,
      conformalChristoffelBilin_symm n n' x w (radHat x), hΓ_ωw w hw, hv_sc, hv_sc']
    ring
  have hsec3 : ∀ w : V, inner ℝ (radHat x) w = 0 →
      conformalSymCovDeriv3 n n' v Dv x ![radHat x, w, w] = T x ![radHat x, w, w] := fun w hw => by
    have hκ_rho : ρ' ‖x‖ / rho n ‖x‖ = ‖x‖⁻¹ + n' ‖x‖ / n ‖x‖ := by
      have hr0 : ‖x‖ ≠ 0 := hnx.ne'
      have hn0 : n ‖x‖ ≠ 0 := (hn_pos ‖x‖ hxI).ne'
      dsimp only [n', rho]
      field_simp [hr0, hn0]
      ring
    have hF3w : stage3F n ρ' R T x ‖x‖ ![w, w] =
        3 * T x ![radHat x, w, w] - 2 * stage2D1Beta n R T x ‖x‖ w w -
          2 * (‖x‖⁻¹ + n' ‖x‖ / n ‖x‖) * stage1Alpha n R T x ‖x‖ * ‖w‖ ^ 2 := by
      have hβhom : ‖x‖⁻¹ * stage2D1Beta n R T (radHat x) ‖x‖ w w =
          stage2D1Beta n R T x ‖x‖ w w := by
        have h1 := congr_fun (congr_arg DFunLike.coe
          (congr_fun (congr_arg DFunLike.coe hβ_hom.2) w)) w
        simpa [stage2D1Beta, smul_apply, smul_eq_mul] using h1
      have hαhat : stage1Alpha n R T (radHat x) ‖x‖ = stage1Alpha n R T x ‖x‖ := by
        dsimp only [radHat]; exact stage1Alpha_homog (inv_pos.2 hnx) ‖x‖
      simp only [stage3F, bilinToCMM2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_apply, smul_apply, bilinPrecomp_apply, bilinPrecompSym_apply, cmm2ToBilin_apply,
        cmm3Eval1_apply, innerBilin_apply, radProj_of_orth hw, hrx, smul_eq_mul,
        real_inner_self_eq_norm_sq, hκ_rho, hαhat]
      have h2 : ‖x‖⁻¹ * (stage2D1Beta n R T (radHat x) ‖x‖ w w +
          stage2D1Beta n R T (radHat x) ‖x‖ w w) = 2 * stage2D1Beta n R T x ‖x‖ w w := by
        rw [mul_add, hβhom]; ring
      rw [h2]
    have hDv_ωww : Dv x (radHat x) ![w, w] =
        (2 * ‖x‖⁻¹ + 4 * (n' ‖x‖ / n ‖x‖)) * stage3B n ρ' R T x ‖x‖ ![w, w] +
          stage3F n ρ' R T x ‖x‖ ![w, w] := by
      simp only [Dv, n', order3RadialGaugePotDeriv, Matrix.cons_val_zero, Matrix.cons_val_one,
        add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.smulRight_apply, tensorProdCMM2_apply, innerBilin_apply,
        smul_eq_mul, radProj_self hx0, smul_zero, inner_zero_left,
        show stage1D1Alpha n R T x ‖x‖ (radHat x) = 0 from hα_hom.1,
        show stage2D1Beta n R T x ‖x‖ (radHat x) = 0 from hβ_hom.1,
        show fderiv ℝ (fun z => stage3B n ρ' R T z ‖x‖) x (radHat x) = 0 from hB_hom.1,
        zero_apply, hω_inner, hw]
      ring
    have hDv_wωw : Dv x w ![radHat x, w] =
        stage2D1Beta n R T x ‖x‖ w w + ‖x‖⁻¹ * ‖w‖ ^ 2 * stage1Alpha n R T x ‖x‖ -
          ‖x‖⁻¹ * stage3B n ρ' R T x ‖x‖ ![w, w] := by
      simp only [Dv, order3RadialGaugePotDeriv, Matrix.cons_val_zero, Matrix.cons_val_one,
        add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.smulRight_apply, tensorProdCMM2_apply, innerBilin_apply,
        smul_eq_mul, radProj_of_orth hw, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
        hω_inner, hw, hβ_rad0 x hx0 ‖x‖ hxI, hD1B_rad w w hw]
      rw [real_inner_comm (radHat x) w, hw]; ring
    have hDv_wwω : Dv x w ![w, radHat x] = Dv x w ![radHat x, w] := by
      have h := hDv_sym w (Equiv.swap (0 : Fin 2) 1) ![radHat x, w]
      have heq : (![radHat x, w] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![w, radHat x] := by
        ext j; fin_cases j <;> rfl
      rwa [heq] at h
    have hv_sc_ww : ∀ c : ℝ, v x ![c • w, w] = c * stage3B n ρ' R T x ‖x‖ ![w, w] := fun c => by
      have h := (v x).map_update_smul ![w, w] 0 c w
      have h0 : Function.update (![w, w] : Fin 2 → V) 0 (c • w) = ![c • w, w] := by
        ext j; fin_cases j <;> rfl
      have h1 : Function.update (![w, w] : Fin 2 → V) 0 w = ![w, w] := by
        ext j; fin_cases j <;> rfl
      rw [h0, h1, hv_ww w hw] at h; simpa using h
    have hv_sc_ωω : ∀ c : ℝ, v x ![c • radHat x, radHat x] = c * stage1Alpha n R T x ‖x‖ :=
      fun c => by
        have h := (v x).map_update_smul ![radHat x, radHat x] 0 c (radHat x)
        have h0 : Function.update (![radHat x, radHat x] : Fin 2 → V) 0 (c • radHat x) =
            ![c • radHat x, radHat x] := by ext j; fin_cases j <;> rfl
        have h1 : Function.update (![radHat x, radHat x] : Fin 2 → V) 0 (radHat x) =
            ![radHat x, radHat x] := by ext j; fin_cases j <;> rfl
        rw [h0, h1, hv_ωω] at h; simpa using h
    rw [conformalSymCovDeriv3_eval_sym n n' (hv_sym x hxA) hDv_sym (radHat x) w w]
    dsimp only
    rw [hDv_wwω, hDv_ωww, hDv_wωw, hF3w, hΓ_ωw w hw,
      conformalChristoffelBilin_symm n n' x w (radHat x), hΓ_ωw w hw, hΓ_ww w hw,
      hv_sc_ww, hv_sc_ωω]
    ring
  exact ⟨hsec1, hsec2, hsec3⟩

omit [CompleteSpace V] [ProperSpace V] in
/-- Abstract 3-sector polarization: a symmetric 3-multilinear form `Δ` vanishing on
`(ω, ω, ω)`, `(ω, ω, w)`, and `(ω, w, w)` for every `w ⊥ ω` (`‖ω‖ = 1`) vanishes on every
`(ω, u₁, u₂)` and hence is radial-gauge at `c • ω`. -/
private lemma cmm3_radial_zero_of_sectors {ω : V}
    {Δ : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    (hω_inner : inner ℝ ω ω = 1) (hΔ_sym : IsSymMultilinear 3 Δ)
    (hΔ_1 : Δ ![ω, ω, ω] = 0)
    (hΔ_2 : ∀ w : V, inner ℝ ω w = 0 → Δ ![ω, ω, w] = 0)
    (hΔ_3_diag : ∀ w : V, inner ℝ ω w = 0 → Δ ![ω, w, w] = 0) :
    ∀ u₁ u₂ : V, Δ ![ω, u₁, u₂] = 0 := by
  have hΔ_3 : ∀ w₁ w₂ : V, inner ℝ ω w₁ = 0 → inner ℝ ω w₂ = 0 → Δ ![ω, w₁, w₂] = 0 :=
    fun w₁ w₂ hw₁ hw₂ => by
      have hw12 : inner ℝ ω (w₁ + w₂) = 0 := by rw [inner_add_right, hw₁, hw₂, add_zero]
      have h0 := hΔ_3_diag (w₁ + w₂) hw12
      have hadd1 := Δ.map_update_add ![ω, w₁, w₁ + w₂] 1 w₁ w₂
      have heq0 : Function.update (![ω, w₁, w₁ + w₂] : Fin 3 → V) 1 (w₁ + w₂) =
          ![ω, w₁ + w₂, w₁ + w₂] := by ext j; fin_cases j <;> rfl
      have heq1 : Function.update (![ω, w₁, w₁ + w₂] : Fin 3 → V) 1 w₁ =
          ![ω, w₁, w₁ + w₂] := by ext j; fin_cases j <;> rfl
      have heq2 : Function.update (![ω, w₁, w₁ + w₂] : Fin 3 → V) 1 w₂ =
          ![ω, w₂, w₁ + w₂] := by ext j; fin_cases j <;> rfl
      rw [heq0, heq1, heq2, h0] at hadd1
      have hadd2 : Δ ![ω, w₁, w₁ + w₂] = Δ ![ω, w₁, w₁] + Δ ![ω, w₁, w₂] := by
        have h := Δ.map_update_add ![ω, w₁, w₁] 2 w₁ w₂
        have a0 : Function.update (![ω, w₁, w₁] : Fin 3 → V) 2 (w₁ + w₂) = ![ω, w₁, w₁ + w₂] := by
          ext j; fin_cases j <;> rfl
        have a1 : Function.update (![ω, w₁, w₁] : Fin 3 → V) 2 w₁ = ![ω, w₁, w₁] := by
          ext j; fin_cases j <;> rfl
        have a2 : Function.update (![ω, w₁, w₁] : Fin 3 → V) 2 w₂ = ![ω, w₁, w₂] := by
          ext j; fin_cases j <;> rfl
        rwa [a0, a1, a2] at h
      have hadd3 : Δ ![ω, w₂, w₁ + w₂] = Δ ![ω, w₂, w₁] + Δ ![ω, w₂, w₂] := by
        have h := Δ.map_update_add ![ω, w₂, w₁] 2 w₁ w₂
        have a0 : Function.update (![ω, w₂, w₁] : Fin 3 → V) 2 (w₁ + w₂) = ![ω, w₂, w₁ + w₂] := by
          ext j; fin_cases j <;> rfl
        have a1 : Function.update (![ω, w₂, w₁] : Fin 3 → V) 2 w₁ = ![ω, w₂, w₁] := by
          ext j; fin_cases j <;> rfl
        have a2 : Function.update (![ω, w₂, w₁] : Fin 3 → V) 2 w₂ = ![ω, w₂, w₂] := by
          ext j; fin_cases j <;> rfl
        rwa [a0, a1, a2] at h
      have hswap : Δ ![ω, w₂, w₁] = Δ ![ω, w₁, w₂] := by
        have h := hΔ_sym (Equiv.swap (1 : Fin 3) 2) ![ω, w₁, w₂]
        have heq : (![ω, w₁, w₂] ∘ ⇑(Equiv.swap (1 : Fin 3) 2)) = ![ω, w₂, w₁] := by
          ext j; fin_cases j <;> rfl
        rwa [heq] at h
      rw [hadd2, hadd3, hswap, hΔ_3_diag w₁ hw₁, hΔ_3_diag w₂ hw₂] at hadd1
      linarith
  intro u₁ u₂
  let c₁ : ℝ := inner ℝ ω u₁
  let c₂ : ℝ := inner ℝ ω u₂
  let w₁ : V := u₁ - c₁ • ω
  let w₂ : V := u₂ - c₂ • ω
  have hw₁ : inner ℝ ω w₁ = 0 := by
    dsimp only [w₁, c₁]; rw [inner_sub_right, inner_smul_right, hω_inner, mul_one, sub_self]
  have hw₂ : inner ℝ ω w₂ = 0 := by
    dsimp only [w₂, c₂]; rw [inner_sub_right, inner_smul_right, hω_inner, mul_one, sub_self]
  have hu₁ : u₁ = c₁ • ω + w₁ := by dsimp only [w₁]; abel
  have hu₂ : u₂ = c₂ • ω + w₂ := by dsimp only [w₂]; abel
  let Bω : V →L[ℝ] V →L[ℝ] ℝ := (cmm2ToBilin (V := V)) ((cmm3Eval1 (V := V)) Δ ω)
  have hlin : ∀ a b : V, Δ ![ω, a, b] = Bω a b := fun a b => by
    simp only [Bω, cmm2ToBilin_apply, cmm3Eval1_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hB1 : Bω ω ω = 0 := (hlin ω ω).symm.trans hΔ_1
  have hB2 : Bω ω w₁ = 0 := (hlin ω w₁).symm.trans (hΔ_2 w₁ hw₁)
  have hB3 : Bω ω w₂ = 0 := (hlin ω w₂).symm.trans (hΔ_2 w₂ hw₂)
  have hB4 : Bω w₁ w₂ = 0 := (hlin w₁ w₂).symm.trans (hΔ_3 w₁ w₂ hw₁ hw₂)
  have hB5 : Bω w₁ ω = 0 := (hlin w₁ ω).symm.trans (by
    have h := hΔ_sym (Equiv.swap (1 : Fin 3) 2) ![ω, ω, w₁]
    have heq : (![ω, ω, w₁] ∘ ⇑(Equiv.swap (1 : Fin 3) 2)) = ![ω, w₁, ω] := by
      ext j; fin_cases j <;> rfl
    rw [heq] at h
    exact h.trans (hΔ_2 w₁ hw₁))
  rw [hlin, hu₁, hu₂]
  simp only [map_add, map_smul, add_apply, smul_apply, hB1, hB3, hB4, hB5,
    smul_zero, add_zero]

omit [CompleteSpace V] [ProperSpace V] in
/-- Helper 4b for `order3RadialGaugePot_spec`: polarize the 3 sector identities into full
`IsRadialGaugeMultilinear 3 x (T x - conformalSymCovDeriv3 n n' v Dv x)` on the outer shell. -/
private lemma order3RadialGaugePot_radial_gauge {n ρ' : ℝ → ℝ} {R r₀ : ℝ}
    {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R)
    (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R))
    (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hT_sym : ∀ x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀, IsSymMultilinear 3 (T x))
    (hα_3 : HasParamDerivUpTo 3 (stage1Alpha n R T) r₀ R)
    (hβ_2 : HasParamDerivUpTo 2 (stage2Beta n R T) r₀ R)
    (hB_1 : HasParamDerivUpTo 1 (stage3B n ρ' R T) r₀ R)
    (hβ_rad0 : ∀ y : V, y ≠ 0 → ∀ r ∈ Icc r₀ R, stage2Beta n R T y r (radHat y) = 0)
    (hB_radL0 : ∀ y : V, y ≠ 0 → ∀ r ∈ Icc r₀ R, ∀ u : V, stage3B n ρ' R T y r ![radHat y, u] = 0)
    (hB_radR0 : ∀ y : V, y ≠ 0 → ∀ r ∈ Icc r₀ R, ∀ u : V, stage3B n ρ' R T y r ![u, radHat y] = 0)
    (hB_symm : ∀ y : V, y ≠ 0 → ∀ r ∈ Icc r₀ R, ∀ u₁ u₂ : V,
      stage3B n ρ' R T y r ![u₁, u₂] = stage3B n ρ' R T y r ![u₂, u₁])
    (hv_sym : ∀ x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀,
      IsSymMultilinear 2 (order3RadialGaugePot n ρ' R T x)) :
    let n' : ℝ → ℝ := fun s => (s * ρ' s - rho n s) / s ^ 2
    let v := order3RadialGaugePot n ρ' R T
    let Dv := order3RadialGaugePotDeriv n ρ' R T
    ∀ x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀,
      IsRadialGaugeMultilinear 3 x (T x - conformalSymCovDeriv3 n n' v Dv x) := by
  intro n' v Dv x hxA
  obtain ⟨hsec1, hsec2, hsec3⟩ :=
    order3RadialGaugePot_sectors hR hr₀0 hr₀R hn hρd hρ'c hm hT_sym
      hα_3 hβ_2 hB_1 hβ_rad0 hB_radL0 hB_radR0 hB_symm hv_sym hxA
  have hxge : r₀ ≤ ‖x‖ := by
    have := hxA.2; rwa [Metric.mem_ball, dist_zero_right, not_lt] at this
  have hnx : 0 < ‖x‖ := hr₀0.trans_le hxge
  have hx0 : x ≠ 0 := norm_pos_iff.1 hnx
  have hω_inner : inner ℝ (radHat x) (radHat x) = 1 := by
    rw [real_inner_self_eq_norm_sq, radHat_norm hx0, one_pow]
  have hrx : ‖x‖ • radHat x = x := by
    dsimp only [radHat]; rw [smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
  have hΔ_sym : IsSymMultilinear 3 (T x - conformalSymCovDeriv3 n n' v Dv x) := fun σ m => by
    simp only [sub_apply, hT_sym x hxA σ m, conformalSymCovDeriv3_isSym n n' v Dv x σ m]
  have hΔ_1 : (T x - conformalSymCovDeriv3 n n' v Dv x) ![radHat x, radHat x, radHat x] = 0 := by
    change T x ![radHat x, radHat x, radHat x] -
      conformalSymCovDeriv3 n n' v Dv x ![radHat x, radHat x, radHat x] = 0
    rw [hsec1, sub_self]
  have hΔ_2 : ∀ w : V, inner ℝ (radHat x) w = 0 →
      (T x - conformalSymCovDeriv3 n n' v Dv x) ![radHat x, radHat x, w] = 0 := fun w hw => by
    change T x ![radHat x, radHat x, w] -
      conformalSymCovDeriv3 n n' v Dv x ![radHat x, radHat x, w] = 0
    rw [hsec2 w hw, sub_self]
  have hΔ_3_diag : ∀ w : V, inner ℝ (radHat x) w = 0 →
      (T x - conformalSymCovDeriv3 n n' v Dv x) ![radHat x, w, w] = 0 := fun w hw => by
    change T x ![radHat x, w, w] -
      conformalSymCovDeriv3 n n' v Dv x ![radHat x, w, w] = 0
    rw [hsec3 w hw, sub_self]
  have hΔ_all := cmm3_radial_zero_of_sectors hω_inner hΔ_sym hΔ_1 hΔ_2 hΔ_3_diag
  intro m ⟨i, hi⟩
  have hperm : ∃ σ : Equiv.Perm (Fin 3), σ 0 = i := ⟨Equiv.swap 0 i, Equiv.swap_apply_left 0 i⟩
  obtain ⟨σ, hσ0⟩ := hperm
  rw [← hΔ_sym σ m]
  have hm0 : (m ∘ ⇑σ) 0 = ‖x‖ • radHat x := by simp [hσ0, hi, hrx]
  have hvec : (m ∘ ⇑σ) = ![‖x‖ • radHat x, (m ∘ ⇑σ) 1, (m ∘ ⇑σ) 2] := by
    ext j; fin_cases j
    · exact hm0
    · rfl
    · rfl
  rw [hvec]
  have hsm : (T x - conformalSymCovDeriv3 n n' v Dv x)
        ![‖x‖ • radHat x, (m ∘ ⇑σ) 1, (m ∘ ⇑σ) 2] =
      ‖x‖ * (T x - conformalSymCovDeriv3 n n' v Dv x) ![radHat x, (m ∘ ⇑σ) 1, (m ∘ ⇑σ) 2] := by
    have h := (T x - conformalSymCovDeriv3 n n' v Dv x).map_update_smul
      ![radHat x, (m ∘ ⇑σ) 1, (m ∘ ⇑σ) 2] 0 ‖x‖ (radHat x)
    have h0 : Function.update (![radHat x, (m ∘ ⇑σ) 1, (m ∘ ⇑σ) 2] : Fin 3 → V) 0
        (‖x‖ • radHat x) = ![‖x‖ • radHat x, (m ∘ ⇑σ) 1, (m ∘ ⇑σ) 2] := by
      ext j; fin_cases j <;> rfl
    have h1 : Function.update (![radHat x, (m ∘ ⇑σ) 1, (m ∘ ⇑σ) 2] : Fin 3 → V) 0 (radHat x) =
        ![radHat x, (m ∘ ⇑σ) 1, (m ∘ ⇑σ) 2] := by ext j; fin_cases j <;> rfl
    rw [h0, h1] at h; simpa using h
  rw [hsm, hΔ_all, mul_zero]

omit [CompleteSpace V] in
/-- **Core 3-stage solver specification on any outer shell `closedBall 0 R \ ball 0 r₀`:**
Given `ContDiffOn ℝ 3 T U` on an open `U ⊇ closedBall 0 R \ ball 0 r₀` and `T` symmetric on the
shell, `(v, Dv) = (order3RadialGaugePot n ρ' R T, order3RadialGaugePotDeriv n ρ' R T)` satisfies:
1. `ContinuousOn v` and `ContinuousOn Dv` on `Metric.closedBall 0 R \ Metric.ball 0 r₀`,
2. `∀ x ∈ Metric.sphere 0 R, v x = 0`,
3. `∀ x ∈ Metric.closedBall 0 R \ Metric.ball 0 r₀, IsSymMultilinear 2 (v x)`,
4. `∀ x ∈ Metric.ball 0 R \ Metric.closedBall 0 r₀, HasFDerivAt v (Dv x) x`, AND
5. `∀ x ∈ Metric.closedBall 0 R \ Metric.ball 0 r₀,
   IsRadialGaugeMultilinear 3 x (T x - conformalSymCovDeriv3 n n' v Dv x)`! -/
theorem order3RadialGaugePot_spec {n ρ' : ℝ → ℝ} {R r₀ : ℝ} {U : Set V}
    {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R)
    (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R))
    (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hU_open : IsOpen U) (hU_sub : Metric.closedBall (0 : V) R \ Metric.ball 0 r₀ ⊆ U)
    (hT_cd : ContDiffOn ℝ 3 T U)
    (hT_sym : ∀ x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀, IsSymMultilinear 3 (T x)) :
    let n' : ℝ → ℝ := fun s => (s * ρ' s - rho n s) / s ^ 2
    let v := order3RadialGaugePot n ρ' R T
    let Dv := order3RadialGaugePotDeriv n ρ' R T
    ContinuousOn v (Metric.closedBall 0 R \ Metric.ball 0 r₀) ∧
    ContinuousOn Dv (Metric.closedBall 0 R \ Metric.ball 0 r₀) ∧
    (∀ x ∈ Metric.sphere (0 : V) R, v x = 0) ∧
    (∀ x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀, IsSymMultilinear 2 (v x)) ∧
    (∀ x ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r₀, HasFDerivAt v (Dv x) x) ∧
    (∀ x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀,
      IsRadialGaugeMultilinear 3 x (T x - conformalSymCovDeriv3 n n' v Dv x)) := by
  obtain ⟨hF1_3, hα_3⟩ :=
    order3RadialGaugePot_stage1_reg hR hr₀0 hr₀R hn hρd hρ'c hm hU_open hU_sub hT_cd
  obtain ⟨hF2_2, hβ_2⟩ :=
    order3RadialGaugePot_stage2_reg hR hr₀0 hr₀R hn hρd hρ'c hm hU_open hU_sub hT_cd hα_3
  obtain ⟨hF3_1, hB_1⟩ :=
    order3RadialGaugePot_stage3_reg hR hr₀0 hr₀R hn hρd hρ'c hm hU_open hU_sub hT_cd
      hα_3 hF2_2 hβ_2
  obtain ⟨hDα_c, hDβ_c, hDB_c, hd_α, hd_β, hd_B⟩ :=
    order3RadialGaugePot_stages_diag_deriv hR hr₀0 hr₀R hn hρd hρ'c hm hF1_3 hF2_2 hF3_1
  obtain ⟨hv_c, hDv_c, hv_bdry, hv_d⟩ :=
    order3RadialGaugePot_cont_and_deriv hr₀0 hα_3 hβ_2 hB_1 hDα_c hDβ_c hDB_c hd_α hd_β hd_B
  obtain ⟨hβ_rad0, hB_radL0, hB_radR0, hB_symm, hv_sym⟩ :=
    order3RadialGaugePot_ortho_symm hR hr₀0 hr₀R hn hρd hρ'c hm hT_sym hF2_2 hF3_1
  have hrad_gauge :=
    order3RadialGaugePot_radial_gauge hR hr₀0 hr₀R hn hρd hρ'c hm hT_sym
      hα_3 hβ_2 hB_1 hβ_rad0 hB_radL0 hB_radR0 hB_symm hv_sym
  exact ⟨hv_c, hDv_c, hv_bdry, hv_sym, hv_d, hrad_gauge⟩


/-! ## Section 4: Full Ungauged Order-3 Solenoidal Injectivity & Converses -/

omit [CompleteSpace V] [ProperSpace V] in
private lemma continuous_cmm_uncurry (m : ℕ) :
    Continuous (fun q : ContinuousMultilinearMap ℝ (fun _ : Fin m => V) ℝ × (Fin m → V) =>
      q.1 q.2) :=
  continuous_iff_continuousAt.2 fun q =>
    (ContinuousMultilinearMap.hasStrictFDerivAt_uncurry q).continuousAt

omit [CompleteSpace V] [ProperSpace V] in
private lemma orthonormal_rot_frame {v₁ v₂ : V} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (hv₁₂ : inner ℝ v₁ v₂ = 0) (φ : ℝ) :
    ‖Real.cos φ • v₁ + Real.sin φ • v₂‖ = 1 ∧
      ‖(-Real.sin φ) • v₁ + Real.cos φ • v₂‖ = 1 ∧
      inner ℝ (Real.cos φ • v₁ + Real.sin φ • v₂) ((-Real.sin φ) • v₁ + Real.cos φ • v₂) = 0 := by
  have hv₂₁ : inner ℝ v₂ v₁ = 0 := by rw [real_inner_comm, hv₁₂]
  refine ⟨?_, ?_, ?_⟩
  · have hsq : ‖Real.cos φ • v₁ + Real.sin φ • v₂‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hv₁, hv₂, hv₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq φ]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  · have hsq : ‖(-Real.sin φ) • v₁ + Real.cos φ • v₂‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hv₁, hv₂, hv₁₂, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq φ]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  · rw [inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv₁, hv₂, hv₁₂, hv₂₁]
    simp only [conj_trivial]; ring

/-- Canonical radial derivative identity: on `Ioc 0 R`, `derivWithin n (Icc 0 R) r` equals
`(r * ρ' r - rho n r) / r ^ 2` for any `HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r`. -/
private lemma derivWithin_n_eq_of_rho_deriv {n ρ' : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    {r : ℝ} (hr : r ∈ Ioc 0 R) :
    derivWithin n (Icc 0 R) r = (r * ρ' r - rho n r) / r ^ 2 := by
  have hr0 : 0 < r := hr.1
  have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2⟩
  have hdiv : HasDerivWithinAt (fun t => rho n t / t) ((r * ρ' r - rho n r) / r ^ 2)
      (Icc 0 R) r := by
    have h := (hρd r hrI).div (hasDerivWithinAt_id r (Icc 0 R)) hr0.ne'
    refine h.congr_deriv ?_; simp only [id_eq]; field_simp [hr0.ne']
  have hev : (fun t => rho n t / t) =ᶠ[𝓝[Icc 0 R] r] n := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hr0)] with t ht
    simp only [rho, mul_div_cancel_left₀ _ (ne_of_gt ht)]
  have hnd : HasDerivWithinAt n ((r * ρ' r - rho n r) / r ^ 2) (Icc 0 R) r :=
    hdiv.congr_of_eventuallyEq hev.symm (by simp only [rho, mul_div_cancel_left₀ _ hr0.ne'])
  exact hnd.derivWithin (uniqueDiffOn_Icc hR r hrI)

omit [CompleteSpace V] [ProperSpace V] in
/-- Interval integrability of `symTensorXRayIntegral 3` along any outer-shell admissible curve
(holds even without `c.γ' t ≠ 0`, since `‖F(γ)(γ'³) / (n ‖γ‖ ‖γ'‖)²‖ ≤ ‖F(γ)‖ ‖γ'‖ / n(‖γ‖)²`). -/
private lemma symTensorXRayIntegral3_integrable {n : ℝ → ℝ} {R r₀ : ℝ} {x y : V}
    {F : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    (_hr₀0 : 0 < r₀) (hn_c : ContinuousOn n (Icc r₀ R)) (hn_pos : ∀ r ∈ Icc r₀ R, 0 < n r)
    (hF_c : ContinuousOn F (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (c : AdmissibleRadialCurve R x y) (hAvoid : ∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) :
    IntervalIntegrable
      (fun t => F (c.γ t) (fun _ : Fin 3 => c.γ' t) / (n ‖c.γ t‖ * ‖c.γ' t‖) ^ 2)
      volume 0 1 := by
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hγ'_c : ContinuousOn c.γ' (Icc 0 1) := c.cont_deriv
  have hγ_shell : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R \ Metric.ball 0 r₀) := fun t ht =>
    ⟨Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht),
      by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact hAvoid t ht⟩
  have hγ_I : MapsTo (fun t => ‖c.γ t‖) (Icc 0 1) (Icc r₀ R) := fun t ht =>
    ⟨hAvoid t ht, c.in_ball t ht⟩
  have hnum_c : ContinuousOn (fun t => F (c.γ t) (fun _ : Fin 3 => c.γ' t)) (Icc 0 1) :=
    (continuous_cmm_uncurry 3).comp_continuousOn
      ((hF_c.comp hγ_c hγ_shell).prodMk (continuousOn_pi.2 fun _ => hγ'_c))
  have hnγ_c : ContinuousOn (fun t => n ‖c.γ t‖) (Icc 0 1) :=
    hn_c.comp hγ_c.norm hγ_I
  have hden_c : ContinuousOn (fun t => (n ‖c.γ t‖ * ‖c.γ' t‖) ^ 2) (Icc 0 1) :=
    (hnγ_c.mul hγ'_c.norm).pow 2
  have hinv_c : ContinuousOn (fun t => (n ‖c.γ t‖)⁻¹) (Icc 0 1) :=
    hnγ_c.inv₀ fun t ht => (hn_pos _ (hγ_I ht)).ne'
  obtain ⟨MF, hMF⟩ := isCompact_Icc.exists_bound_of_continuousOn (hF_c.comp hγ_c hγ_shell)
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ'_c
  obtain ⟨Minv, hMinv⟩ := isCompact_Icc.exists_bound_of_continuousOn hinv_c
  let C : ℝ := max MF 0 * max Mv 0 * max Minv 0 ^ 2
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
  · have h1 : AEMeasurable (fun t => F (c.γ t) (fun _ : Fin 3 => c.γ' t))
        (volume.restrict (Ioc 0 1)) :=
      (hnum_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc |>.aemeasurable
    have h2 : AEMeasurable (fun t => (n ‖c.γ t‖ * ‖c.γ' t‖) ^ 2) (volume.restrict (Ioc 0 1)) :=
      (hden_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc |>.aemeasurable
    exact (h1.div h2).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    by_cases hv : c.γ' t = 0
    · simp only [hv, norm_zero, mul_zero, sq, div_zero, norm_zero]; exact hC_nn
    · have hnv : 0 < ‖c.γ' t‖ := norm_pos_iff.2 hv
      have hn0 : 0 < n ‖c.γ t‖ := hn_pos _ (hγ_I htI)
      have hF_bd : ‖F (c.γ t)‖ ≤ max MF 0 := (hMF t htI).trans (le_max_left _ _)
      have hv_bd : ‖c.γ' t‖ ≤ max Mv 0 := (hMv t htI).trans (le_max_left _ _)
      have hinv_bd : (n ‖c.γ t‖)⁻¹ ≤ max Minv 0 := by
        have h := hMinv t htI
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn0)] at h
        exact h.trans (le_max_left _ _)
      have htop : ‖F (c.γ t) (fun _ : Fin 3 => c.γ' t)‖ ≤ ‖F (c.γ t)‖ * ‖c.γ' t‖ ^ 3 := by
        simpa [Fin.prod_univ_three, pow_three, mul_assoc] using
          (F (c.γ t)).le_opNorm (fun _ : Fin 3 => c.γ' t)
      have hden_pos : 0 < (n ‖c.γ t‖ * ‖c.γ' t‖) ^ 2 := by positivity
      rw [norm_div, Real.norm_of_nonneg hden_pos.le]
      calc ‖F (c.γ t) (fun _ : Fin 3 => c.γ' t)‖ / (n ‖c.γ t‖ * ‖c.γ' t‖) ^ 2
          ≤ (‖F (c.γ t)‖ * ‖c.γ' t‖ ^ 3) / (n ‖c.γ t‖ * ‖c.γ' t‖) ^ 2 :=
            div_le_div_of_nonneg_right htop hden_pos.le
        _ = ‖F (c.γ t)‖ * ‖c.γ' t‖ * (n ‖c.γ t‖)⁻¹ ^ 2 := by
            field_simp [hn0.ne', hnv.ne']
        _ ≤ max MF 0 * max Mv 0 * max Minv 0 ^ 2 := by
            have h1 : ‖F (c.γ t)‖ * ‖c.γ' t‖ ≤ max MF 0 * max Mv 0 :=
              mul_le_mul hF_bd hv_bd (norm_nonneg _) (le_max_right _ _)
            have h2 : (n ‖c.γ t‖)⁻¹ ^ 2 ≤ max Minv 0 ^ 2 :=
              pow_le_pow_left₀ (inv_nonneg.2 hn0.le) hinv_bd 2
            exact mul_le_mul h1 h2 (by positivity) (by positivity)

omit [CompleteSpace V] [ProperSpace V] in
/-- Linearity of `symTensorXRayIntegral 3` under subtraction along any outer-shell curve. -/
private lemma symTensorXRayIntegral3_sub {n : ℝ → ℝ} {R r₀ : ℝ} {x y : V}
    {F₁ F₂ : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    (hr₀0 : 0 < r₀) (hn_c : ContinuousOn n (Icc r₀ R)) (hn_pos : ∀ r ∈ Icc r₀ R, 0 < n r)
    (hF₁_c : ContinuousOn F₁ (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hF₂_c : ContinuousOn F₂ (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (c : AdmissibleRadialCurve R x y) (hAvoid : ∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) :
    symTensorXRayIntegral 3 n (fun z => F₁ z - F₂ z) c.γ c.γ' =
      symTensorXRayIntegral 3 n F₁ c.γ c.γ' - symTensorXRayIntegral 3 n F₂ c.γ c.γ' := by
  have hi1 := symTensorXRayIntegral3_integrable hr₀0 hn_c hn_pos hF₁_c c hAvoid
  have hi2 := symTensorXRayIntegral3_integrable hr₀0 hn_c hn_pos hF₂_c c hAvoid
  dsimp only [symTensorXRayIntegral]
  norm_num
  rw [← intervalIntegral.integral_sub hi1 hi2]
  exact intervalIntegral.integral_congr fun t _ => by
    simp only [sub_div]

omit [CompleteSpace V] [ProperSpace V] in
/-- Outer-shell planar order-3 radial-gauge Volterra-Abel inversion (specializing D18's planar
Fourier-Volterra-Abel inversion to `m = 3` so it can be driven directly by canonical Clairaut
geodesics after subtracting the polarized gauge potential `conformalSymCovDeriv3`). -/
private lemma outerShell_order3_radial_gauge_plane_eq_zero
    {n : ℝ → ℝ} {R r₀ : ℝ} {e₁ e₂ : V}
    {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R) (hH : IsC2SimpleHerglotzRadial n R)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (hT_cont : ContinuousOn T (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hpolar : ∀ p ∈ Ioo (rho n r₀) (rho n R), rayAngle n R p < π → ∀ φ₀ : ℝ,
      let r_p := turn n R p
      let u_e : ℝ → V := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
      let w_e : ℝ → V := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
      let f_ψ : ℝ → ℝ := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2))
      let ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, f_ψ s
      ∫ r in Ioo r_p R,
        r ^ 2 * (T (r • u_e (φ₀ + ψ r)) (fun _ => w_e (φ₀ + ψ r)) +
          T (r • u_e (φ₀ - ψ r)) (fun _ => w_e (φ₀ - ψ r))) /
          (rhoE n R r ^ 4 * √(rhoE n R r ^ 2 - p ^ 2)) = 0) :
    let u_e : ℝ → V := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
    let w_e : ℝ → V := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
    ∀ r ∈ Icc r₀ R, ∀ φ : ℝ, T (r • u_e φ) (fun _ => w_e φ) = 0 := by
  dsimp only
  obtain ⟨ρ', hρd, hρ'c, hρ'pos, Lρ', hLρ'_nn, hρ'_lip⟩ := hH.exists_rho_deriv_lip
  have hm := hH.simple.strictMono hR
  have hn_c := hH.simple.cont
  set P := rho n R
  set ε := rho n r₀
  have hP0 : 0 < P := hH.simple.rho_R_pos hR
  have hε0 : 0 < ε := by
    have := hm ⟨le_rfl, hR.le⟩ ⟨hr₀0.le, hr₀R.le⟩ hr₀0; rwa [rho_zero] at this
  have hεP : ε < P := hm ⟨hr₀0.le, hr₀R.le⟩ ⟨hR.le, le_rfl⟩ hr₀R
  obtain ⟨ρinv, Lq, hρinv_mem, hρinv_left, hρinv_mono, hρinv_cont, hLq_nn, hq_cont, hq_lip⟩ :=
    exists_rho_inv_q_lipschitz hR hn_c hρd hρ'c hρ'pos hLρ'_nn hρ'_lip
  let q : ℝ → ℝ := fun w => ρinv w * ρ' (ρinv w)
  let u_e : ℝ → V := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
  let w_e : ℝ → V := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
  let g_pol : ℝ → ℝ → ℝ := fun r φ => T (r • u_e φ) (fun _ : Fin 3 => w_e φ)
  have hu_norm : ∀ φ : ℝ, ‖u_e φ‖ = 1 := fun φ => (orthonormal_rot_frame he₁ he₂ he₁₂ φ).1
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hg_cont : ContinuousOn (fun z : ℝ × ℝ => g_pol z.1 z.2) (Icc r₀ R ×ˢ univ) := by
    have hray : ContinuousOn (fun z : ℝ × ℝ => z.1 • u_e z.2) (Icc r₀ R ×ˢ univ) :=
      continuousOn_fst.smul
        (((Real.continuous_cos.continuousOn.comp continuousOn_snd (mapsTo_univ _ _)).smul
          continuousOn_const).add
          ((Real.continuous_sin.continuousOn.comp continuousOn_snd (mapsTo_univ _ _)).smul
            continuousOn_const))
    have hw_c : ContinuousOn (fun z : ℝ × ℝ => w_e z.2) (Icc r₀ R ×ˢ univ) :=
      (((Real.continuous_sin.continuousOn.comp continuousOn_snd (mapsTo_univ _ _)).neg.smul
        continuousOn_const).add
        ((Real.continuous_cos.continuousOn.comp continuousOn_snd (mapsTo_univ _ _)).smul
          continuousOn_const))
    have hmaps : MapsTo (fun z : ℝ × ℝ => z.1 • u_e z.2) (Icc r₀ R ×ˢ univ)
        (Metric.closedBall 0 R \ Metric.ball 0 r₀) := fun z hz => by
      have hnrm : ‖z.1 • u_e z.2‖ = z.1 := by
        rw [norm_smul, Real.norm_of_nonneg (hr₀0.le.trans hz.1.1), hu_norm, mul_one]
      exact ⟨by rw [Metric.mem_closedBall, dist_zero_right, hnrm]; exact hz.1.2,
        by rw [Metric.mem_ball, dist_zero_right, hnrm, not_lt]; exact hz.1.1⟩
    exact (continuous_cmm_uncurry 3).comp_continuousOn
      ((hT_cont.comp hray hmaps).prodMk (continuousOn_pi.2 fun _ => hw_c))
  have hg_per : ∀ r, Function.Periodic (g_pol r) (2 * π) := fun r φ => by
    simp only [g_pol, u_e, w_e, Real.cos_add_two_pi, Real.sin_add_two_pi]
  obtain ⟨Mg0, hMg0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hg_cont.mono (Set.prod_mono Subset.rfl (subset_univ (Icc (0 : ℝ) (2 * π)))))
  let Mg : ℝ := max Mg0 0
  have hMg_nn : 0 ≤ Mg := le_max_right _ _
  have hMg : ∀ r ∈ Icc r₀ R, ∀ φ : ℝ, |g_pol r φ| ≤ Mg := fun r hr φ => by
    let k0 : ℤ := ⌊φ / (2 * π)⌋
    let φ' := φ - (k0 : ℝ) * (2 * π)
    have hφ' : φ' ∈ Icc 0 (2 * π) := by
      have hf1 := Int.floor_le (φ / (2 * π))
      have hf2 := Int.lt_floor_add_one (φ / (2 * π))
      exact ⟨by linarith only [(le_div_iff₀ h2pi).1 hf1],
        by linarith only [(div_lt_iff₀ h2pi).1 hf2]⟩
    have hper : g_pol r φ = g_pol r φ' := by
      simp only [g_pol, u_e, w_e, φ', Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
    rw [hper]
    have h1 := hMg0 (r, φ') ⟨hr, hφ'⟩
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  have hρinv_shell : ∀ u ∈ Icc ε P, ρinv u ∈ Icc r₀ R := fun u hu => by
    refine ⟨?_, (hρinv_mem u ⟨hε0.le.trans hu.1, hu.2⟩).1.2⟩
    have h0 : ρinv ε = r₀ := hρinv_left r₀ ⟨hr₀0.le, hr₀R.le⟩
    rw [← h0]; exact hρinv_mono.monotoneOn ⟨hε0.le, hεP.le⟩ ⟨hε0.le.trans hu.1, hu.2⟩ hu.1
  have hq_pos_ε : ∀ w ∈ Icc ε P, 0 < q w := fun w hw =>
    mul_pos (hr₀0.trans_le (hρinv_shell w hw).1)
      (hρ'pos _ (hρinv_mem w ⟨hε0.le.trans hw.1, hw.2⟩).1)
  have hn_pos_on : ∀ r ∈ Icc r₀ R, 0 < n r := fun r hr => by
    have hr0 : 0 < r := hr₀0.trans_le hr.1
    have hρpos : 0 < rho n r := by
      have := hm ⟨le_rfl, hR.le⟩ ⟨hr0.le, hr.2⟩ hr0; rwa [rho_zero] at this
    exact (mul_pos_iff_of_pos_left hr0).1 hρpos
  have hmode_zero : ∀ (k : ℕ) (isSin : Bool), ∀ r ∈ Icc r₀ R,
      ∫ φ in (0 : ℝ)..(2 * π),
        g_pol r φ * (if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)) = 0 := by
    intro k isSin
    let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
    have htrig_c : Continuous trig := by
      unfold trig; split_ifs
      · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
      · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have htrig_bd : ∀ φ : ℝ, |trig φ| ≤ 1 := fun φ => by
      dsimp only [trig]; split_ifs
      · exact Real.abs_sin_le_one _
      · exact Real.abs_cos_le_one _
    let mode : ℝ → ℝ := fun r => ∫ φ in (0 : ℝ)..(2 * π), g_pol r φ * trig φ
    let scaledMode : ℝ → ℝ := fun r => mode r / (r ^ 3 * n r ^ 6)
    let H : ℝ → ℝ := fun u => (n (ρinv u) ^ 2 * ρinv u / ρ' (ρinv u)) * scaledMode (ρinv u)
    have hmode_c : ContinuousOn mode (Icc r₀ R) := by
      refine continuousOn_iff_continuous_domRestrict.2 ?_
      have h1 : Continuous (fun z : Icc r₀ R × ℝ => g_pol z.1.1 z.2 * trig z.2) := by
        have hgc : Continuous (fun z : Icc r₀ R × ℝ => g_pol z.1.1 z.2) :=
          continuousOn_iff_continuous_domRestrict.1 hg_cont |>.comp
            (continuous_subtype_val.prodMap continuous_id |>.subtype_mk fun z => ⟨z.1.2, trivial⟩)
        exact hgc.mul (htrig_c.comp continuous_snd)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 0 (2 * π)
    have hscaled_c : ContinuousOn scaledMode (Icc r₀ R) :=
      hmode_c.div ((continuousOn_id.pow 3).mul ((hn_c.mono (Icc_subset_Icc_left hr₀0.le)).pow 6))
        fun r hr => mul_ne_zero (pow_ne_zero 3 (hr₀0.trans_le hr.1).ne')
          (pow_ne_zero 6 (hn_pos_on r hr).ne')
    have hH_cont : ContinuousOn H (Icc ε P) := by
      have hρinv_ε : ContinuousOn ρinv (Icc ε P) := hρinv_cont.mono (Icc_subset_Icc_left hε0.le)
      have h1 : ContinuousOn (fun u => n (ρinv u) ^ 2 * ρinv u / ρ' (ρinv u)) (Icc ε P) :=
        (((hn_c.comp hρinv_ε fun u hu => (hρinv_mem u ⟨hε0.le.trans hu.1, hu.2⟩).1).pow 2).mul
          hρinv_ε).div
          (hρ'c.comp hρinv_ε fun u hu => (hρinv_mem u ⟨hε0.le.trans hu.1, hu.2⟩).1)
          fun u hu => (hρ'pos _ (hρinv_mem u ⟨hε0.le.trans hu.1, hu.2⟩).1).ne'
      exact h1.mul (hscaled_c.comp hρinv_ε hρinv_shell)
    have hVolterra_open : ∀ p ∈ Ioo ε P,
        ∫ u in Ioo p P, (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u = 0 := by
      intro p hp
      have hpI : p ∈ Ioo 0 P := ⟨hε0.trans hp.1, hp.2⟩
      have hπ_p : rayAngle n R p < π := ((hH.simple.exists_angle_inv hR).1 p hpI).2
      obtain ⟨hrp, hρrp, hAi, hTi, -, -⟩ :=
        smooth_herglotz_integrability hR hn_c hρd hρ'c hρ'pos hpI
      set r_p := turn n R p
      have hr₀_lt_rp : r₀ < r_p := by
        have h1 : rho n r₀ < rho n r_p := hρrp.symm ▸ hp.1
        exact (hm.lt_iff_lt ⟨hr₀0.le, hr₀R.le⟩ ⟨hrp.1.le, hrp.2.le⟩).1 h1
      let f_ψ : ℝ → ℝ := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2))
      let ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, f_ψ s
      let w : ℝ → ℝ := fun r => r ^ 2 / (rhoE n R r ^ 4 * √(rhoE n R r ^ 2 - p ^ 2))
      let K2 : ℝ → ℝ → ℝ := fun r φ₀ => (g_pol r (φ₀ + ψ r) + g_pol r (φ₀ - ψ r)) * w r * trig φ₀
      have hψ_cont : ContinuousOn ψ (Icc r_p R) := by
        have h1 := intervalIntegral.continuousOn_primitive_interval
          (μ := volume) (a := r_p) (b := R) (f := f_ψ)
          (by rw [uIcc_of_le hrp.2.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hAi)
        rwa [uIcc_of_le hrp.2.le] at h1
      have hw_nn : ∀ r ∈ Ioo r_p R, 0 ≤ w r := fun r hr => by
        have hr0 : 0 < r := hrp.1.trans hr.1
        have hρpos : 0 < rhoE n R r := by
          rw [rhoE_eq ⟨hr0.le, hr.2.le⟩]; exact hpI.1.trans (by
            rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ ⟨hr0.le, hr.2.le⟩ hr.1)
        dsimp only [w]; positivity
      have hw_int : IntegrableOn w (Ioo r_p R) volume := by
        have hbound_int : IntegrableOn
            (fun r => (R ^ 3 / p ^ 6) *
              (2 * rhoE n R r ^ 2 / (r * √(rhoE n R r ^ 2 - p ^ 2)))) (Ioo r_p R) volume :=
          (hTi.mono_set Ioo_subset_Ioc_self).const_mul _
        refine hbound_int.mono' ?_ ?_
        · have hwc : ContinuousOn w (Ioo r_p R) := by
            have hcE := rhoE_continuous hR.le hn_c
            refine (continuousOn_id.pow 2).div
              (((hcE.continuousOn.pow 4).mul
                (((hcE.pow 2).sub continuous_const).sqrt.continuousOn))) fun r hr => ?_
            have hr0 : 0 < r := hrp.1.trans hr.1
            have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
            have hρgt : p < rho n r := by rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1
            rw [rhoE_eq hrI]
            exact mul_ne_zero (pow_ne_zero _ (hpI.1.trans hρgt).ne')
              (sqrt_pos.2 (by nlinarith [hpI.1])).ne'
          exact hwc.aestronglyMeasurable measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          have hr0 : 0 < r := hrp.1.trans hr.1
          have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
          have hρgt : p < rho n r := by rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1
          have hρpos : 0 < rho n r := hpI.1.trans hρgt
          have hrt : 0 < √(rho n r ^ 2 - p ^ 2) := sqrt_pos.2 (by nlinarith [hpI.1])
          rw [Real.norm_eq_abs, abs_of_nonneg (hw_nn r hr)]
          dsimp only [w]
          rw [rhoE_eq hrI]
          have hrm_le : r ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ hr0.le hr.2.le 3
          have hpm_le : p ^ 6 ≤ rho n r ^ 6 := pow_le_pow_left₀ hpI.1.le hρgt.le 6
          have hfrac : r ^ 3 / rho n r ^ 6 ≤ R ^ 3 / p ^ 6 :=
            div_le_div₀ (by positivity) hrm_le (pow_pos hpI.1 6) hpm_le
          have hstep1 : r ^ 2 / (rho n r ^ 4 * √(rho n r ^ 2 - p ^ 2)) =
              (r ^ 3 / rho n r ^ 6) * (rho n r ^ 2 / (r * √(rho n r ^ 2 - p ^ 2))) := by
            field_simp [hr0.ne', hρpos.ne', hrt.ne']
          rw [hstep1]
          have hfac_nn : 0 ≤ rho n r ^ 2 / (r * √(rho n r ^ 2 - p ^ 2)) := by positivity
          calc (r ^ 3 / rho n r ^ 6) * (rho n r ^ 2 / (r * √(rho n r ^ 2 - p ^ 2)))
              ≤ (R ^ 3 / p ^ 6) * (rho n r ^ 2 / (r * √(rho n r ^ 2 - p ^ 2))) :=
                mul_le_mul_of_nonneg_right hfrac hfac_nn
            _ ≤ (R ^ 3 / p ^ 6) * (2 * rho n r ^ 2 / (r * √(rho n r ^ 2 - p ^ 2))) := by
                have : rho n r ^ 2 / (r * √(rho n r ^ 2 - p ^ 2)) ≤
                    2 * rho n r ^ 2 / (r * √(rho n r ^ 2 - p ^ 2)) := by
                  rw [mul_div_assoc]; linarith
                exact mul_le_mul_of_nonneg_left this
                  (div_nonneg (pow_nonneg hR.le 3) (pow_nonneg hpI.1.le 6))
      have hK_int : Integrable (Function.uncurry K2)
          ((volume.restrict (Ioo r_p R)).prod (volume.restrict (Ioc 0 (2 * π)))) := by
        have hdom_r : Integrable (fun r => (2 * Mg) * w r) (volume.restrict (Ioo r_p R)) :=
          hw_int.const_mul (2 * Mg)
        have hdom_φ : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc 0 (2 * π))) :=
          integrableOn_const (hs := measure_Ioc_lt_top.ne)
        have hdom := hdom_r.mul_prod hdom_φ
        refine hdom.mono' ?_ ?_
        · have hψ_fst : ContinuousOn (fun z : ℝ × ℝ => ψ z.1) (Ioo r_p R ×ˢ Ioc 0 (2 * π)) :=
            hψ_cont.comp continuousOn_fst fun z hz => Ioo_subset_Icc_self hz.1
          have hg_p : ContinuousOn (fun z : ℝ × ℝ => g_pol z.1 (z.2 + ψ z.1))
              (Ioo r_p R ×ˢ Ioc 0 (2 * π)) :=
            hg_cont.comp (continuousOn_fst.prodMk (continuousOn_snd.add hψ_fst))
              fun z hz => ⟨⟨hr₀_lt_rp.le.trans hz.1.1.le, hz.1.2.le⟩, trivial⟩
          have hg_m : ContinuousOn (fun z : ℝ × ℝ => g_pol z.1 (z.2 - ψ z.1))
              (Ioo r_p R ×ˢ Ioc 0 (2 * π)) :=
            hg_cont.comp (continuousOn_fst.prodMk (continuousOn_snd.sub hψ_fst))
              fun z hz => ⟨⟨hr₀_lt_rp.le.trans hz.1.1.le, hz.1.2.le⟩, trivial⟩
          have hcE := rhoE_continuous hR.le hn_c
          have hw_c : ContinuousOn (fun z : ℝ × ℝ => w z.1) (Ioo r_p R ×ˢ Ioc 0 (2 * π)) := by
            have hw0 : ContinuousOn w (Ioo r_p R) :=
              (continuousOn_id.pow 2).div
                ((hcE.continuousOn.pow 4).mul
                  (((hcE.pow 2).sub continuous_const).sqrt.continuousOn)) fun r hr => by
                have hr0 : 0 < r := hrp.1.trans hr.1
                have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
                have hρgt : p < rho n r := by rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1
                rw [rhoE_eq hrI]
                exact mul_ne_zero (pow_ne_zero _ (hpI.1.trans hρgt).ne')
                  (sqrt_pos.2 (by nlinarith [hpI.1])).ne'
            exact hw0.comp continuousOn_fst fun _ hz => hz.1
          have hKc : ContinuousOn (Function.uncurry K2) (Ioo r_p R ×ˢ Ioc 0 (2 * π)) :=
            ((hg_p.add hg_m).mul hw_c).mul (htrig_c.continuousOn.comp continuousOn_snd
              (mapsTo_univ _ _))
          rw [Measure.prod_restrict]
          exact hKc.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioc)
        · rw [Measure.prod_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioc)] with z hz
          rw [Real.norm_eq_abs]
          dsimp only [Function.uncurry, K2]
          have hsum : |g_pol z.1 (z.2 + ψ z.1) + g_pol z.1 (z.2 - ψ z.1)| ≤ 2 * Mg := by
            have h1 := hMg z.1 ⟨hr₀_lt_rp.le.trans hz.1.1.le, hz.1.2.le⟩ (z.2 + ψ z.1)
            have h2 := hMg z.1 ⟨hr₀_lt_rp.le.trans hz.1.1.le, hz.1.2.le⟩ (z.2 - ψ z.1)
            exact (abs_add_le _ _).trans (by linarith)
          rw [abs_mul, abs_mul, abs_of_nonneg (hw_nn z.1 hz.1)]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hsum (hw_nn z.1 hz.1)) (htrig_bd z.2)
            (abs_nonneg _) (mul_nonneg (mul_nonneg zero_le_two hMg_nn) (hw_nn z.1 hz.1))
      have hswap := MeasureTheory.integral_integral_swap hK_int
      have houter_zero : ∫ φ₀ in Ioc 0 (2 * π), (∫ r in Ioo r_p R, K2 r φ₀) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun φ₀ _ => ?_
        have h1 : ∫ r in Ioo r_p R, K2 r φ₀ =
            (∫ r in Ioo r_p R,
              r ^ 2 * (g_pol r (φ₀ + ψ r) + g_pol r (φ₀ - ψ r)) /
                (rhoE n R r ^ 4 * √(rhoE n R r ^ 2 - p ^ 2))) * trig φ₀ := by
          rw [← MeasureTheory.integral_mul_const]
          refine setIntegral_congr_fun measurableSet_Ioo fun r _ => by
            dsimp only [K2, w]; ring
        rw [h1, hpolar p hp hπ_p φ₀, zero_mul]
      have hinner_eval : ∀ r ∈ Ioo r_p R,
          ∫ φ₀ in Ioc 0 (2 * π), K2 r φ₀ =
            2 * ((Real.cos ((k : ℝ) * ψ r) * (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))) *
              scaledMode r) := by
        intro r hr
        have hr0 : 0 < r := hrp.1.trans hr.1
        have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
        have hcongr : ∫ φ₀ in Ioc 0 (2 * π), K2 r φ₀ =
            w r * ∫ φ₀ in (0 : ℝ)..(2 * π),
              (g_pol r (φ₀ + ψ r) + g_pol r (φ₀ - ψ r)) * trig φ₀ := by
          rw [intervalIntegral.integral_of_le h2pi.le, ← MeasureTheory.integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioc fun φ₀ _ => by dsimp only [K2]; ring
        rw [hcongr]
        have hgc_r : Continuous (fun φ => g_pol r φ) :=
          continuous_iff_continuousAt.2 fun φ =>
            (hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn
              fun _ _ => ⟨⟨hr₀_lt_rp.le.trans hr.1.le, hr.2.le⟩, trivial⟩).continuousAt
              univ_mem
        have hcomb := plane_fourier_shift_combine hgc_r (hg_per r) k isSin (ψ r)
        rw [hcomb]
        have hn_pos := hn_pos_on r ⟨hr₀_lt_rp.le.trans hr.1.le, hr.2.le⟩
        have hρgt : p < rho n r := by rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1
        have hrt : 0 < √(rho n r ^ 2 - p ^ 2) := sqrt_pos.2 (by nlinarith [hpI.1])
        dsimp only [scaledMode, mode, w, trig]
        rw [rhoE_eq hrI, rho, mul_pow]
        field_simp [hr0.ne', hn_pos.ne', hrt.ne']
      have hrad_std : ∫ r in Ioo r_p R,
          (Real.cos ((k : ℝ) * ψ r) * (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))) *
            scaledMode r = 0 := by
        have h2 : 2 * ∫ r in Ioo r_p R,
            (Real.cos ((k : ℝ) * ψ r) * (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))) *
              scaledMode r = 0 := by
          rw [← MeasureTheory.integral_const_mul]
          refine Eq.trans ?_ (hswap.trans houter_zero)
          exact setIntegral_congr_fun measurableSet_Ioo fun r hr => (hinner_eval r hr).symm
        exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
      exact plane_mode_volterra_eq_zero hR hn_c hρd hρ'c hρ'pos hρinv_left hpI k hrad_std
    have hm_gt : ∀ r' ∈ Ioc r₀ R, mode r' = 0 := fun r' hr' => by
      have hr'0 : 0 < r' := hr₀0.trans hr'.1
      have hr'I : r' ∈ Icc 0 R := ⟨hr'0.le, hr'.2⟩
      set ε' := (ε + rho n r') / 2
      have hρr'_gt : ε < rho n r' := hm ⟨hr₀0.le, hr₀R.le⟩ hr'I hr'.1
      have hρr'_le : rho n r' ≤ P := hm.monotoneOn hr'I ⟨hR.le, le_rfl⟩ hr'.2
      have hε'_gt : ε < ε' := by dsimp only [ε']; linarith
      have hε'_0 : 0 < ε' := hε0.trans hε'_gt
      have hε'_lt_r' : ε' < rho n r' := by dsimp only [ε']; linarith
      have hε'_P : ε' < P := hε'_lt_r'.trans_le hρr'_le
      have hH0 := volterra_abel_cos_eq_zero k hε'_0 hε'_P hLq_nn
        (hq_cont.mono (Icc_subset_Icc_left hε'_0.le))
        (fun w hw => hq_pos_ε w ⟨hε'_gt.le.trans hw.1, hw.2⟩)
        (fun w₁ hw₁ w₂ hw₂ =>
          hq_lip w₁ ⟨hε'_0.le.trans hw₁.1, hw₁.2⟩ w₂ ⟨hε'_0.le.trans hw₂.1, hw₂.2⟩)
        (hH_cont.mono (Icc_subset_Icc_left hε'_gt.le))
        (fun p hp => hVolterra_open p ⟨hε'_gt.trans_le hp.1, hp.2⟩)
        (rho n r') ⟨hε'_lt_r'.le, hρr'_le⟩
      dsimp only [H, scaledMode] at hH0
      rw [hρinv_left r' hr'I] at hH0
      have hnr' : 0 < n r' := hn_pos_on r' ⟨hr'.1.le, hr'.2⟩
      have hfac1 : n r' ^ 2 * r' / ρ' r' ≠ 0 :=
        (div_pos (mul_pos (sq_pos_of_pos hnr') hr'0) (hρ'pos r' hr'I)).ne'
      have hdiv0 : mode r' / (r' ^ 3 * n r' ^ 6) = 0 :=
        (mul_eq_zero.1 hH0).resolve_left hfac1
      exact (div_eq_zero_iff.1 hdiv0).resolve_right
        (mul_ne_zero (pow_ne_zero 3 hr'0.ne') (pow_ne_zero 6 hnr'.ne'))
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hgt
    · have hlim : Tendsto mode (𝓝[>] r₀) (𝓝 (mode r₀)) :=
        ((hmode_c r₀ ⟨le_rfl, hr₀R.le⟩).mono_left
          (nhdsWithin_mono r₀ Ioo_subset_Icc_self)).mono_left
          (nhdsWithin_le_iff.2 (Ioo_mem_nhdsGT hr₀R))
      have hzero_ev : mode =ᶠ[𝓝[>] r₀] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhdsGT hr₀R] with t ht
        exact hm_gt t ⟨ht.1, ht.2.le⟩
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hzero_ev.symm)
    · exact hm_gt r ⟨hgt, hr.2⟩
  intro r hr φ
  let k0 : ℤ := ⌊φ / (2 * π)⌋
  let φ' := φ - (k0 : ℝ) * (2 * π)
  have hφ' : φ' ∈ Icc 0 (2 * π) := by
    have hf1 := Int.floor_le (φ / (2 * π))
    have hf2 := Int.lt_floor_add_one (φ / (2 * π))
    exact ⟨by linarith only [(le_div_iff₀ h2pi).1 hf1],
      by linarith only [(div_lt_iff₀ h2pi).1 hf2]⟩
  have hper : g_pol r φ = g_pol r φ' := by
    simp only [g_pol, u_e, w_e, φ', Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
  have hg_c : ContinuousOn (g_pol r) (Icc 0 (2 * π)) :=
    hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ _ => ⟨hr, trivial⟩
  change g_pol r φ = 0
  rw [hper]
  exact eq_zero_of_fourier_cos_sin_eq_zero hg_c
    (fun k => by simpa using hmode_zero k false r hr)
    (fun k => by simpa using hmode_zero k true r hr) φ' hφ'

omit [ProperSpace V] in
/-- **Exact forward gauge-kernel converse for `conformalSymCovDeriv3`:** For any `C²` simple
Herglotz radial index `n` on `[0, R]`, any ray parameter `p ∈ (0, rho n R)` with
`rayAngle n R p < π`, and any orthonormal `u₁, u₂`, the canonical minimizing Clairaut geodesic `c`
lies in the exact kernel of `I₃ ∘ d^s_{g₀}` for EVERY `C¹` symmetric 2-tensor potential `(v, Dv)`
on an outer shell `closedBall 0 R \ ball 0 r₀` (`0 < r₀ < turn n R p`) vanishing on `S²_R`. -/
theorem conformalSymCovDeriv3_clairaut_xray_eq_zero {n : ℝ → ℝ} {R p : ℝ} {u₁ u₂ : V}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hp : p ∈ Ioo 0 (rho n R)) (hπ : rayAngle n R p < π)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : inner ℝ u₁ u₂ = 0) :
    let Φ := rayAngle n R p / 2
    let u_dir : ℝ → V := fun a => Real.cos a • u₁ + Real.sin a • u₂
    ∃ c : AdmissibleRadialCurve R (R • u_dir (-Φ)) (R • u_dir Φ),
      radialLen n c.γ c.γ' = radialBdryDist n R (R • u_dir (-Φ)) (R • u_dir Φ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, turn n R p ≤ ‖c.γ t‖) ∧
      (∀ r₀ : ℝ, 0 < r₀ → r₀ < turn n R p →
        ∀ (v : V → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ)
          (Dv : V → V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ),
          ContinuousOn v (Metric.closedBall 0 R \ Metric.ball 0 r₀) →
          ContinuousOn Dv (Metric.closedBall 0 R \ Metric.ball 0 r₀) →
          (∀ x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀, IsSymMultilinear 2 (v x)) →
          (∀ x ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r₀, HasFDerivAt v (Dv x) x) →
          (∀ x ∈ Metric.sphere (0 : V) R, v x = 0) →
          symTensorXRayIntegral 3 n
            (conformalSymCovDeriv3 n (derivWithin n (Icc 0 R)) v Dv) c.γ c.γ' = 0) := by
  dsimp only
  obtain ⟨ρ', hρd, hρ'c, hρ'pos⟩ := hH.simple.exists_rho_deriv
  obtain ⟨c, hmin, hge_rp, -, -, hgauge⟩ := exists_minimizing_clairaut_symMTensor hR hH.simple.cont
    hρd hρ'c hρ'pos hH.simple.angle_strictAnti.antitoneOn hp hπ hu₁ hu₂ hu₁₂
  refine ⟨c, hmin, hge_rp, fun r₀ hr₀0 hr₀rp v Dv hv_c hDv_c hv_sym hv_d hv_bdry => ?_⟩
  have h0 := hgauge 1 r₀ hr₀0 hr₀rp v Dv hv_c hDv_c hv_sym hv_d hv_bdry
  dsimp only [symTensorXRayIntegral]
  norm_num at h0 ⊢
  refine Eq.trans ?_ h0
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hγ_ge : r₀ ≤ ‖c.γ t‖ := hr₀rp.le.trans (hge_rp t ht)
  have hγ_le : ‖c.γ t‖ ≤ R := c.in_ball t ht
  have hγ_mem : c.γ t ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀ :=
    ⟨Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact hγ_le),
      by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact hγ_ge⟩
  have hn'_eq : derivWithin n (Icc 0 R) ‖c.γ t‖ =
      (‖c.γ t‖ * ρ' ‖c.γ t‖ - rho n ‖c.γ t‖) / ‖c.γ t‖ ^ 2 :=
    derivWithin_n_eq_of_rho_deriv hR hρd ⟨hr₀0.trans_le hγ_ge, hγ_le⟩
  have hdiag := conformalSymCovDeriv3_diag n (derivWithin n (Icc 0 R)) (Dv := Dv)
    (hv_sym (c.γ t) hγ_mem) (c.γ' t)
  rw [hdiag]
  congr 1
  simp only [conformalSymCovDerivDiag, conformalChristoffel, hn'_eq]

/-- **Full ungauged arbitrary-amplitude 3D curved-metric outer-shell order-3 symmetric tensor
solenoidal injectivity (`I₃ T = 0 ⇒ T = d^s_{g₀} v`, `v|_{S²_R} = 0` — ZERO radial-gauge
hypothesis!):** For any `0 < r₀ < R`, any `C²` simple Herglotz radial index `n` on `[0, R]`, and
any symmetric 3-tensor `T` of class `C³` on an open neighborhood `U` of the outer shell
`Metric.closedBall 0 R \ Metric.ball 0 r₀` (completely unrestricted inside `Metric.ball 0 r₀`!),
if `I₃ T(c) = 0` along every minimizing curve `c` avoiding `Metric.closedBall 0 r₀`, then `T` is
identically equal on the outer shell to `conformalSymCovDeriv3 n (derivWithin n (Icc 0 R)) v Dv`
for the explicit closed-form `C¹` symmetric 2-tensor potential
`v = order3RadialGaugePot n (derivWithin (rho n) (Icc 0 R)) R T` vanishing on `S²_R`! -/
theorem curved_herglotz_outerShell_full_ungauged_order3_tensor_rigidity_3D {n : ℝ → ℝ} {R r₀ : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 3))}
    {T : EuclideanSpace ℝ (Fin 3) →
      ContinuousMultilinearMap ℝ (fun _ : Fin 3 => EuclideanSpace ℝ (Fin 3)) ℝ}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R)
    (hH : IsC2SimpleHerglotzRadial n R)
    (hU_open : IsOpen U)
    (hU_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀ ⊆ U)
    (hT_cd : ContDiffOn ℝ 3 T U)
    (hT_sym : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
      IsSymMultilinear 3 (T x))
    (hxray : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
        symTensorXRayIntegral 3 n T c.γ c.γ' = 0) :
    let ρ' := derivWithin (rho n) (Icc 0 R)
    let n' := derivWithin n (Icc 0 R)
    let v := order3RadialGaugePot n ρ' R T
    let Dv := order3RadialGaugePotDeriv n ρ' R T
    ContinuousOn v (Metric.closedBall 0 R \ Metric.ball 0 r₀) ∧
    ContinuousOn Dv (Metric.closedBall 0 R \ Metric.ball 0 r₀) ∧
    (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, v x = 0) ∧
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
      IsSymMultilinear 2 (v x)) ∧
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.closedBall 0 r₀,
      HasFDerivAt v (Dv x) x) ∧
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
      T x = conformalSymCovDeriv3 n n' v Dv x) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let A : Set E3 := Metric.closedBall 0 R \ Metric.ball 0 r₀
  obtain ⟨ρ₀', hρ₀d, hρ₀'c, hρ₀'pos⟩ := hH.simple.exists_rho_deriv
  let ρ' : ℝ → ℝ := derivWithin (rho n) (Icc 0 R)
  let n' : ℝ → ℝ := derivWithin n (Icc 0 R)
  have hρ'_eq : ∀ r ∈ Icc 0 R, ρ' r = ρ₀' r := fun r hr =>
    (hρ₀d r hr).derivWithin (uniqueDiffOn_Icc hR r hr)
  have hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r := fun r hr => by
    rw [hρ'_eq r hr]; exact hρ₀d r hr
  have hρ'c : ContinuousOn ρ' (Icc 0 R) := hρ₀'c.congr fun r hr => hρ'_eq r hr
  have hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r := fun r hr => by
    rw [hρ'_eq r hr]; exact hρ₀'pos r hr
  have hm := hH.simple.strictMono hR
  have hn_c := hH.simple.cont
  have hanti := hH.simple.angle_strictAnti.antitoneOn
  let n'f : ℝ → ℝ := fun s => (s * ρ' s - rho n s) / s ^ 2
  have hn'_eq : ∀ r ∈ Ioc 0 R, n' r = n'f r := fun r hr =>
    derivWithin_n_eq_of_rho_deriv hR hρd hr
  obtain ⟨hn_pos, hn_shell, hn'f_shell, -⟩ :=
    herglotz_shell_n_props hR hr₀0 hr₀R hn_c hρd hρ'c hm
  let v := order3RadialGaugePot n ρ' R T
  let Dv := order3RadialGaugePotDeriv n ρ' R T
  obtain ⟨hv_c, hDv_c, hv_bdry, hv_sym, hv_d, hrad_f⟩ :=
    order3RadialGaugePot_spec hR hr₀0 hr₀R hn_c hρd hρ'c hm hU_open hU_sub hT_cd hT_sym
  have hcov_eq : ∀ x ∈ A,
      conformalSymCovDeriv3 n n' v Dv x = conformalSymCovDeriv3 n n'f v Dv x := fun x hx => by
    have hge : r₀ ≤ ‖x‖ := by
      have := hx.2; rwa [Metric.mem_ball, dist_zero_right, not_lt] at this
    have hle : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
    have heq := hn'_eq ‖x‖ ⟨hr₀0.trans_le hge, hle⟩
    simp only [conformalSymCovDeriv3, conformalChristoffelBilin, heq]
  refine ⟨hv_c, hDv_c, hv_bdry, hv_sym, hv_d, fun x hx => ?_⟩
  let S : E3 → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E3) ℝ :=
    conformalSymCovDeriv3 n n'f v Dv
  let Δ : E3 → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E3) ℝ := fun z => T z - S z
  have hT_cont : ContinuousOn T A := hT_cd.continuousOn.mono hU_sub
  have hS_cont : ContinuousOn S A :=
    continuousOn_conformalSymCovDeriv3 hr₀0 hn_shell hn'f_shell hn_pos hv_c hDv_c
  have hΔ_cont : ContinuousOn Δ A := hT_cont.sub hS_cont
  have hΔ_sym : ∀ z ∈ A, IsSymMultilinear 3 (Δ z) := fun z hz σ m => by
    simp only [Δ, S, sub_apply, hT_sym z hz σ m,
      conformalSymCovDeriv3_isSym n n'f v Dv z σ m]
  have hΔ_rad : ∀ z ∈ A, IsRadialGaugeMultilinear 3 z (Δ z) := hrad_f
  have hΔ_zero : Δ x = 0 := by
    have hnx_ge : r₀ ≤ ‖x‖ := by
      have := hx.2; rwa [Metric.mem_ball, dist_zero_right, not_lt] at this
    have hnx_le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
    have hnx_pos : 0 < ‖x‖ := hr₀0.trans_le hnx_ge
    refine symMTensor_eq_zero_of_radial_gauge_and_tan_diag (norm_pos_iff.1 hnx_pos)
      (Δ x) (hΔ_sym x hx) (hΔ_rad x hx) fun w hxw => ?_
    by_cases hw0 : w = 0
    · subst hw0
      exact (Δ x).toMultilinearMap.map_coord_zero ⟨0, by norm_num⟩ rfl
    have hnw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    let e₁ : E3 := ‖x‖⁻¹ • x
    let e₂ : E3 := ‖w‖⁻¹ • w
    have he₁ : ‖e₁‖ = 1 := by
      dsimp only [e₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnx_pos.le),
        inv_mul_cancel₀ hnx_pos.ne']
    have he₂ : ‖e₂‖ = 1 := by
      dsimp only [e₂]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnw_pos.le),
        inv_mul_cancel₀ hnw_pos.ne']
    have he₁₂ : inner ℝ e₁ e₂ = 0 := by
      dsimp only [e₁, e₂]; rw [inner_smul_left, inner_smul_right, hxw, mul_zero, mul_zero]
    have hplane := outerShell_order3_radial_gauge_plane_eq_zero hR hr₀0 hr₀R hH
      he₁ he₂ he₁₂ hΔ_cont (fun p hp hπ φ₀ => by
        have hpI : p ∈ Ioo 0 (rho n R) := ⟨(by
          have := hm ⟨le_rfl, hR.le⟩ ⟨hr₀0.le, hr₀R.le⟩ hr₀0
          rwa [rho_zero] at this : 0 < rho n r₀).trans hp.1, hp.2⟩
        obtain ⟨hrp, hρrp, -, -, -, -⟩ := smooth_herglotz_integrability hR hn_c hρd hρ'c hρ'pos hpI
        have hr₀rp : r₀ < turn n R p :=
          (hm.lt_iff_lt ⟨hr₀0.le, hr₀R.le⟩ ⟨hrp.1.le, hrp.2.le⟩).1 (hρrp.symm ▸ hp.1)
        let u₁ : E3 := Real.cos φ₀ • e₁ + Real.sin φ₀ • e₂
        let u₂ : E3 := (-Real.sin φ₀) • e₁ + Real.cos φ₀ • e₂
        obtain ⟨hu₁, hu₂, hu₁₂⟩ := orthonormal_rot_frame he₁ he₂ he₁₂ φ₀
        obtain ⟨c, hmin, hge_rp, -, hrad_eval, hgauge⟩ :=
          exists_minimizing_clairaut_symMTensor hR hn_c hρd hρ'c hρ'pos hanti hpI hπ hu₁ hu₂ hu₁₂
        have hsph : ∀ a : ℝ, R • (Real.cos a • u₁ + Real.sin a • u₂) ∈ Metric.sphere (0 : E3) R :=
          fun a => by
            have hun := (orthonormal_rot_frame hu₁ hu₂ hu₁₂ a).1
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le, hun,
              mul_one]
        have hIT0 : symTensorXRayIntegral 3 n T c.γ c.γ' = 0 :=
          hxray _ (hsph _) _ (hsph _) c hmin fun t ht => hr₀rp.trans_le (hge_rp t ht)
        have hIS0 : symTensorXRayIntegral 3 n S c.γ c.γ' = 0 := by
          have hg0 := hgauge 1 r₀ hr₀0 hr₀rp v Dv hv_c hDv_c hv_sym hv_d hv_bdry
          dsimp only [symTensorXRayIntegral]
          norm_num at hg0 ⊢
          refine Eq.trans ?_ hg0
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [uIcc_of_le zero_le_one] at ht
          have hγ_mem : c.γ t ∈ A :=
            ⟨Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht),
              by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact hr₀rp.le.trans (hge_rp t ht)⟩
          rw [conformalSymCovDeriv3_diag n n'f (hv_sym (c.γ t) hγ_mem) (c.γ' t)]
        have hIΔ0 : symTensorXRayIntegral 3 n Δ c.γ c.γ' = 0 := by
          rw [symTensorXRayIntegral3_sub hr₀0 hn_shell hn_pos hT_cont hS_cont c
            (fun t ht => hr₀rp.le.trans (hge_rp t ht)), hIT0, hIS0, sub_self]
        have heval := hrad_eval 3 (by norm_num) r₀ hr₀0 hr₀rp Δ hΔ_cont hΔ_sym hΔ_rad
        rw [hIΔ0] at heval
        have hint0 := (mul_eq_zero.1 heval.symm).resolve_left (pow_ne_zero 3 hpI.1.ne')
        have hu_rot : ∀ a : ℝ, Real.cos a • u₁ + Real.sin a • u₂ =
            Real.cos (φ₀ + a) • e₁ + Real.sin (φ₀ + a) • e₂ := fun a => by
          dsimp only [u₁, u₂]; rw [Real.cos_add, Real.sin_add]; module
        have hw_rot : ∀ a : ℝ, (-Real.sin a) • u₁ + Real.cos a • u₂ =
            (-Real.sin (φ₀ + a)) • e₁ + Real.cos (φ₀ + a) • e₂ := fun a => by
          dsimp only [u₁, u₂]; rw [Real.cos_add, Real.sin_add]; module
        refine Eq.trans ?_ hint0
        refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
        have h1 := hu_rot (∫ s in turn n R p..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2)))
        have h2 := hu_rot (-(∫ s in turn n R p..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))))
        have h3 := hw_rot (∫ s in turn n R p..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2)))
        have h4 := hw_rot (-(∫ s in turn n R p..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))))
        rw [← sub_eq_add_neg] at h2 h4
        dsimp only
        rw [← h1, ← h2, ← h3, ← h4])
    have h0 := hplane ‖x‖ ⟨hnx_ge, hnx_le⟩ 0
    simp only [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, zero_add,
      neg_zero] at h0
    have hx_eq : ‖x‖ • e₁ = x := by
      dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hnx_pos.ne', one_smul]
    have hw_eq : w = ‖w‖ • e₂ := by
      dsimp only [e₂]; rw [smul_smul, mul_inv_cancel₀ hnw_pos.ne', one_smul]
    rw [hx_eq] at h0
    have hfun : (fun _ : Fin 3 => w) = fun _ : Fin 3 => ‖w‖ • e₂ := by funext _; exact hw_eq
    rw [hfun, ContinuousMultilinearMap.map_smul_univ, h0, smul_zero]
  rw [hcov_eq x hx]
  exact sub_eq_zero.1 hΔ_zero

/-- **Global full ungauged arbitrary-amplitude 3D curved-metric order-3 symmetric tensor solenoidal
injectivity (`I₃ T = 0 ⇒ T = d^s_{g₀} v`, `v|_{S²_R} = 0` on ALL of `closedBall 0 R \ {0}`):**
Because the closed-form 3-stage potential `(v, Dv)` is completely independent of `r₀`, applying the
outer-shell theorem at `r₀ = ‖x‖ / 2` yields a SINGLE global `C¹` symmetric 2-tensor potential
`(v, Dv)` on `Metric.closedBall 0 R \ {0}` vanishing on `Metric.sphere 0 R` such that
`T x = conformalSymCovDeriv3 n (derivWithin n (Icc 0 R)) v Dv x` everywhere on
`Metric.closedBall 0 R \ {0}`! -/
theorem curved_herglotz_full_ungauged_order3_tensor_rigidity_3D {n : ℝ → ℝ} {R : ℝ}
    {T : EuclideanSpace ℝ (Fin 3) →
      ContinuousMultilinearMap ℝ (fun _ : Fin 3 => EuclideanSpace ℝ (Fin 3)) ℝ}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hT_cd : ContDiffOn ℝ 3 T {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0})
    (hT_sym : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      IsSymMultilinear 3 (T x))
    (hxray : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        symTensorXRayIntegral 3 n T c.γ c.γ' = 0) :
    let ρ' := derivWithin (rho n) (Icc 0 R)
    let n' := derivWithin n (Icc 0 R)
    let v := order3RadialGaugePot n ρ' R T
    let Dv := order3RadialGaugePotDeriv n ρ' R T
    ContinuousOn v (Metric.closedBall 0 R \ {0}) ∧
    ContinuousOn Dv (Metric.closedBall 0 R \ {0}) ∧
    (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, v x = 0) ∧
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}, IsSymMultilinear 2 (v x)) ∧
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}, HasFDerivAt v (Dv x) x) ∧
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      T x = conformalSymCovDeriv3 n n' v Dv x) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let ρ' : ℝ → ℝ := derivWithin (rho n) (Icc 0 R)
  let n' : ℝ → ℝ := derivWithin n (Icc 0 R)
  let v := order3RadialGaugePot n ρ' R T
  let Dv := order3RadialGaugePotDeriv n ρ' R T
  have hshell : ∀ r₀ : ℝ, 0 < r₀ → r₀ < R →
      ContinuousOn v (Metric.closedBall 0 R \ Metric.ball 0 r₀) ∧
      ContinuousOn Dv (Metric.closedBall 0 R \ Metric.ball 0 r₀) ∧
      (∀ x ∈ Metric.sphere (0 : E3) R, v x = 0) ∧
      (∀ x ∈ Metric.closedBall (0 : E3) R \ Metric.ball 0 r₀, IsSymMultilinear 2 (v x)) ∧
      (∀ x ∈ Metric.ball (0 : E3) R \ Metric.closedBall 0 r₀, HasFDerivAt v (Dv x) x) ∧
      (∀ x ∈ Metric.closedBall (0 : E3) R \ Metric.ball 0 r₀,
        T x = conformalSymCovDeriv3 n n' v Dv x) := fun r₀ hr₀0 hr₀R => by
    have hsub : Metric.closedBall (0 : E3) R \ Metric.ball 0 r₀ ⊆ {z : E3 | z ≠ 0} :=
      fun z hz h0 => hz.2 (by rw [h0, Metric.mem_ball, dist_zero_right, norm_zero]; exact hr₀0)
    exact curved_herglotz_outerShell_full_ungauged_order3_tensor_rigidity_3D hR hr₀0 hr₀R hH
      isOpen_ne_zero hsub hT_cd (fun z hz => hT_sym z ⟨hz.1, hsub hz⟩)
      (fun a ha b hb c hmin _ => hxray a ha b hb c hmin)
  have hnhds_shell : ∀ x ∈ Metric.closedBall (0 : E3) R \ {0},
      Metric.closedBall (0 : E3) R \ Metric.ball 0 (‖x‖ / 2) ∈
        𝓝[Metric.closedBall (0 : E3) R \ {0}] x := fun x hx => by
    have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx.2
    have hopen : IsOpen (Metric.closedBall (0 : E3) (‖x‖ / 2))ᶜ :=
      Metric.isClosed_closedBall.isOpen_compl
    have hx_in : x ∈ (Metric.closedBall (0 : E3) (‖x‖ / 2))ᶜ := by
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]; linarith
    refine Filter.mem_of_superset (inter_mem_nhdsWithin _ (hopen.mem_nhds hx_in)) fun z hz => ?_
    refine ⟨hz.1.1, fun hb => hz.2 (Metric.ball_subset_closedBall hb)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx.2
    have hle : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
    have hx_s : x ∈ Metric.closedBall (0 : E3) R \ Metric.ball 0 (‖x‖ / 2) :=
      ⟨hx.1, by rw [Metric.mem_ball, dist_zero_right, not_lt]; linarith⟩
    exact ((hshell (‖x‖ / 2) (half_pos hnx) (by linarith)).1 x hx_s).mono_of_mem_nhdsWithin
      (hnhds_shell x hx)
  · intro x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx.2
    have hle : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
    have hx_s : x ∈ Metric.closedBall (0 : E3) R \ Metric.ball 0 (‖x‖ / 2) :=
      ⟨hx.1, by rw [Metric.mem_ball, dist_zero_right, not_lt]; linarith⟩
    exact ((hshell (‖x‖ / 2) (half_pos hnx) (by linarith)).2.1 x hx_s).mono_of_mem_nhdsWithin
      (hnhds_shell x hx)
  · exact (hshell (R / 2) (half_pos hR) (half_lt_self hR)).2.2.1
  · intro x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx.2
    have hle : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
    have hx_s : x ∈ Metric.closedBall (0 : E3) R \ Metric.ball 0 (‖x‖ / 2) :=
      ⟨hx.1, by rw [Metric.mem_ball, dist_zero_right, not_lt]; linarith⟩
    exact (hshell (‖x‖ / 2) (half_pos hnx) (by linarith)).2.2.2.1 x hx_s
  · intro x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx.2
    have hlt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
    have hx_o : x ∈ Metric.ball (0 : E3) R \ Metric.closedBall 0 (‖x‖ / 2) :=
      ⟨hx.1, by rw [Metric.mem_closedBall, dist_zero_right, not_le]; linarith⟩
    exact (hshell (‖x‖ / 2) (half_pos hnx) (by linarith)).2.2.2.2.1 x hx_o
  · intro x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx.2
    have hle : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
    have hx_s : x ∈ Metric.closedBall (0 : E3) R \ Metric.ball 0 (‖x‖ / 2) :=
      ⟨hx.1, by rw [Metric.mem_ball, dist_zero_right, not_lt]; linarith⟩
    exact (hshell (‖x‖ / 2) (half_pos hnx) (by linarith)).2.2.2.2.2 x hx_s

omit [CompleteSpace V] [ProperSpace V] in
/-- **Exact interior-cloaking sharpness converse for ungauged order-3 tomography:** Any 3-tensor `T`
vanishing on `Metric.closedBall 0 R \ Metric.ball 0 r₀` (completely arbitrary inside
`Metric.ball 0 r₀`!) yields `I₃ T(c) = 0` identically on every outer-shell curve `c` avoiding
`Metric.closedBall 0 r₀`. -/
theorem outerShell_order3_cloaking_converse {n : ℝ → ℝ} {R r₀ : ℝ} {x y : V}
    {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    (hT_supp : ∀ z ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀, T z = 0)
    (c : AdmissibleRadialCurve R x y) (hAvoid : ∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) :
    symTensorXRayIntegral 3 n T c.γ c.γ' = 0 := by
  dsimp only [symTensorXRayIntegral]
  have hcongr : ∫ t in (0 : ℝ)..1,
      T (c.γ t) (fun _ : Fin 3 => c.γ' t) / (n ‖c.γ t‖ * ‖c.γ' t‖) ^ (3 - 1) =
      ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      have hmem : c.γ t ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀ :=
        ⟨Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht),
          by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (hAvoid t ht).le⟩
      rw [hT_supp (c.γ t) hmem, zero_apply, zero_div]
  rw [hcongr, intervalIntegral.integral_zero]

/-- Concrete strongly curved 3D full ungauged order-3 solenoidal injectivity witness on
`Metric.closedBall 0 R \ {0} ⊂ ℝ³` for `n(r) = 1 + 10 r²` (`quadIndex 1 10`, arbitrary amplitude):
ZERO radial-gauge hypothesis! -/
theorem quadIndex_full_ungauged_order3_tensor_rigidity_3D_example {R : ℝ} (hR : 0 < R)
    {T : EuclideanSpace ℝ (Fin 3) →
      ContinuousMultilinearMap ℝ (fun _ : Fin 3 => EuclideanSpace ℝ (Fin 3)) ℝ}
    (hT_cd : ContDiffOn ℝ 3 T {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0})
    (hT_sym : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      IsSymMultilinear 3 (T x))
    (hxray : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) R x y →
        symTensorXRayIntegral 3 (quadIndex 1 10) T c.γ c.γ' = 0) :
    let ρ' := derivWithin (rho (quadIndex 1 10)) (Icc 0 R)
    let n' := derivWithin (quadIndex 1 10) (Icc 0 R)
    let v := order3RadialGaugePot (quadIndex 1 10) ρ' R T
    let Dv := order3RadialGaugePotDeriv (quadIndex 1 10) ρ' R T
    ContinuousOn v (Metric.closedBall 0 R \ {0}) ∧
    ContinuousOn Dv (Metric.closedBall 0 R \ {0}) ∧
    (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, v x = 0) ∧
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}, IsSymMultilinear 2 (v x)) ∧
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}, HasFDerivAt v (Dv x) x) ∧
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      T x = conformalSymCovDeriv3 (quadIndex 1 10) n' v Dv x) :=
  curved_herglotz_full_ungauged_order3_tensor_rigidity_3D hR
    (quadIndex_isC2SimpleHerglotzRadial hR one_pos (by norm_num)) hT_cd hT_sym hxray

end MathlibExt.Analysis.Scattering.CurvedHerglotzFullUngaugedOrder3TensorRigidity3D
