/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonRadialConformalHerglotzBackground3D
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Non-Radial 3D Conformal Liouville Theorem, Cotangent Unit-Coball Volume & Santaló Bridge

Advances the non-radial nonlinear 3D conformal boundary rigidity stack on `B_R ⊂ ℝ³`
(**Barrier Track B / `B2d-santalo`**, stacked on `NonRadialConformalHerglotzBackground3D`
`#1506` `B2c-conf`).

Working directly on flat cotangent phase space `T^* B_R ≅ ℝ³ × ℝ³` (`Phase3D`), Liouville measure
is literally flat 6D Lebesgue measure `dx dp`, eliminating manifold chart atlases while preserving
full non-radial generality for arbitrary positive `C¹` conformal metrics
`g₁(x) = λ₁(x) |dx|² = (1 + f(x)) n(‖x‖)² |dx|²`:

1. **Section 1 — Jacobi–Liouville Determinant Formula & `det(DΦ_t) = 1`:**
   - `hasDerivWithinAt_det_of_linear_ode`: proves `d/dt det(M t) = tr(A t) · det(M t)` for any
     finite matrix ODE `M' = A M` directly via `Matrix.det_transpose`,
     `HasDerivWithinAt.fun_finsetProd`,
     and `Matrix.det_updateRow_sum` (with zero invertibility or rank assumptions).
   - `det_eq_one_of_trace_zero`: proves `det(M t) = 1` identically whenever `tr(A t) = 0` and
     `M a = 1`.
   - `conformal_hamiltonianVF_fderiv_trace_eq_zero_3D` and
     `conformal_hamiltonian_flow_det_eq_one_3D`: links `#1506`'s divergence-free theorem
     (`conformal_hamiltonianVF_div_eq_zero_3D`) to the `6 × 6` Jacobian matrix of `X_{H₁}` in the
     standard `Fin 3 ⊕ Fin 3` cotangent basis, proving `LinearMap.det (J t).toLinearMap = 1`
     along every variational trajectory of `g₁`.

2. **Section 2 — True 6D Liouville Measure Preservation on `T^* B_R`:**
   - `liouville_lintegral_image_eq_6D`, `liouville_integral_image_eq_6D`, and
     `liouville_volume_image_eq_6D`: derives exact 6D Lebesgue volume and integral invariance
     `volume (Φ '' s) = volume s` from `|(J q).det| = 1` via `MeasureTheory.Function.Jacobian`.

3. **Section 3 — Exact 6D Cotangent Unit-Coball Volume Identity:**
   - `volume_closedBall_3D`: exact Euclidean 3-ball volume `ENNReal.ofReal ((4 / 3) * π * r ^ 3)`.
   - `volume_unitCoball_eq_four_thirds_pi_mul_riemVol3D`: proves for EVERY continuous nonnegative
     non-radial conformal factor `λ` on `closedBall 0 R ⊂ ℝ³` that the flat 6D Lebesgue measure of
     the cotangent unit coball `B^*(B_R, g₁) = {(x, p) | ‖x‖ ≤ R ∧ ‖p‖ ≤ √(λ(x))}` equals
     `ENNReal.ofReal ((4 / 3) * π * riemVol3D lam R)`, where
     `riemVol3D lam R = ∫ x in closedBall 0 R, (√(lam x)) ^ 3` is the exact 3D Riemannian volume.

4. **Section 4 — Flow-Box Jacobian, Exact Exit-Time-to-Length & Non-Radial Santaló Volume
   Comparison:**
   - `det_flowBox_jacobian_3D`: proves the exact `6 × 6` block-triangular flow-box determinant
     `|(M * B).det| = |⟨p, ν⟩| / λ(x)` (completely independent of `∇λ` and `t`) using
     `Matrix.det_fromBlocks_zero₁₂` and left-multiplication by the orthonormal boundary frame `Qᵀ`.
   - `conformal_boundary_flux_weight_eq_of_equal_bdryDist`: discharges equality of boundary flux
     weights `|⟨p, ν⟩| / λ₁(x) = |⟨p, ν⟩| / λ₀(x)` on `S²_R` from `#1504`'s unconditional boundary
     determination `f|_{S²_R} = 0`.
   - `conformal_hamiltonian_geodesic_length_eq_exitTime_mul_speed` and
     `conformal_hamiltonian_exitTime_eq_bdryDist_of_equal_bdryDist`: exact exit-time-to-length
     formula `L_{g₁}(γ) = τ · ‖p(0)‖ / √(λ₁(γ 0))` and `τ = (n R / ‖p 0‖) · d_{g₀}(γ 0, γ τ)` for
     minimizing `g₁`-geodesics under equal boundary distances.
   - `liouville_flowBox_unitCoball_volume_6D`, `prod_measure_exitTime_tube`,
     `nonradial_conformal_santalo_volume_le_3D`, and
     `nonradial_conformal_santalo_equal_volume_3D`: connects 6D flow-box volume representation and
     exit-time comparison to `riemVol3D lam₁ R ≤ riemVol3D lam₀ R` (and equality). Honest scope:
     discharging global non-trapping and flow-box injectivity/surjectivity for `g₁` is deferred to
     the next rung (`B2e-exit`).

5. **Section 5 — Concrete Strongly Curved Witness (`quadIndex 1 10` on `B_1 ⊂ ℝ³`):**
   - Explicit lower bound and positivity of `riemVol3D`, exact unit-coball volume identity, and
     concrete `det(J t) = 1` instantiation on `quadIndex 1 10`.

## References

The Santaló / equal-volume route is that of Mukhometov and of Croke.

* R. G. Mukhometov, *On a problem of reconstructing Riemannian metrics*, Siberian Math. J. 22
  (1981), 420–433.
* C. B. Croke, *Rigidity and the distance between boundary points*, J. Differential Geom. 33
  (1991), 445–464.
-/

open MeasureTheory Set Real Filter Topology InnerProductGeometry Matrix
open scoped NNReal ENNReal
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
open MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
open MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
open MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonRadialConformalGeodesicShooting3D
open MathlibExt.Analysis.Scattering.NonRadialConformalHerglotzBackground3D

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.NonRadialConformalLiouvilleSantalo3D

/-! ## Section 1: Jacobi–Liouville Determinant Formula & `det(DΦ_t) = 1` -/

/-- **Jacobi–Liouville Determinant Derivative Formula:**
For any finite square matrix curve `M : ℝ → Matrix ι ι ℝ` solving the linear matrix ODE
`M'(t) = A(t) · M(t)` entrywise on `[a, b]`, its determinant satisfies
`d/dt det(M t) = tr(A t) · det(M t)` on `[a, b]` (with zero invertibility assumption on `M t`). -/
theorem hasDerivWithinAt_det_of_linear_ode {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M A : ℝ → Matrix ι ι ℝ} {a b : ℝ}
    (hode : ∀ t ∈ Icc a b, ∀ i j : ι,
      HasDerivWithinAt (fun s => M s i j) ((A t * M t) i j) (Icc a b) t) :
    ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => (M s).det) ((A t).trace * (M t).det) (Icc a b) t := by
  intro t ht
  have hdet_eq : (fun s => (M s).det) =
      (fun s => ∑ σ : Equiv.Perm ι,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : ι, M s i (σ i)) := by
    funext s
    rw [← Matrix.det_transpose, Matrix.det_apply']
    simp [Matrix.transpose_apply]
  rw [hdet_eq]
  have hterm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm ι)),
      HasDerivWithinAt
        (fun s => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : ι, M s i (σ i))
        (((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ i : ι, (∏ k ∈ Finset.univ.erase i, M t k (σ k)) * (A t * M t) i (σ i))
        (Icc a b) t := by
    intro σ _
    have hprod := HasDerivWithinAt.fun_finsetProd (u := Finset.univ)
      (f := fun i s => M s i (σ i)) (f' := fun i => (A t * M t) i (σ i))
      (fun i _ => hode t ht i (σ i))
    simpa [smul_eq_mul] using hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
  have hsum := HasDerivWithinAt.fun_sum hterm
  convert hsum using 1
  have hrow_det : ∀ i : ι,
      ∑ σ : Equiv.Perm ι,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ((∏ k ∈ Finset.univ.erase i, M t k (σ k)) * (A t * M t) i (σ i)) =
      ((M t).updateRow i ((A t * M t) i)).det := by
    intro i
    rw [← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ (fun k => ((M t).updateRow i ((A t * M t) i))ᵀ (σ k) k)
      (Finset.mem_univ i)]
    simp only [Matrix.transpose_apply, Matrix.updateRow_self]
    have herase :
        ∏ k ∈ Finset.univ.erase i, ((M t).updateRow i ((A t * M t) i)) k (σ k) =
        ∏ k ∈ Finset.univ.erase i, M t k (σ k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hk)]
    rw [herase, mul_comm]
  have hrow_comb : ∀ i : ι,
      (A t * M t) i = ∑ k : ι, A t i k • M t k := by
    intro i
    funext j
    simp [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hupdate : ∀ i : ι,
      ((M t).updateRow i ((A t * M t) i)).det = A t i i * (M t).det := by
    intro i
    rw [hrow_comb i, Matrix.det_updateRow_sum, smul_eq_mul]
  calc (A t).trace * (M t).det
      = (∑ i : ι, A t i i) * (M t).det := by simp only [Matrix.trace, Matrix.diag_apply]
    _ = ∑ i : ι, A t i i * (M t).det := Finset.sum_mul _ _ _
    _ = ∑ i : ι, ((M t).updateRow i ((A t * M t) i)).det :=
        Finset.sum_congr rfl fun i _ => (hupdate i).symm
    _ = ∑ i : ι, ∑ σ : Equiv.Perm ι,
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ((∏ k ∈ Finset.univ.erase i, M t k (σ k)) * (A t * M t) i (σ i)) :=
        Finset.sum_congr rfl fun i _ => (hrow_det i).symm
    _ = ∑ σ : Equiv.Perm ι, ∑ i : ι,
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ((∏ k ∈ Finset.univ.erase i, M t k (σ k)) * (A t * M t) i (σ i)) :=
        Finset.sum_comm
    _ = ∑ σ : Equiv.Perm ι,
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∑ i : ι, (∏ k ∈ Finset.univ.erase i, M t k (σ k)) * (A t * M t) i (σ i) :=
        Finset.sum_congr rfl fun σ _ => (Finset.mul_sum _ _ _).symm

/-- **Liouville Unimodularity Theorem (`tr A = 0 ⇒ det M = 1`):**
If `M : ℝ → Matrix ι ι ℝ` solves `M' = A · M` on `[a, b]` with `M a = 1` and `tr(A t) = 0`
for every `t ∈ [a, b]`, then `(M t).det = 1` for every `t ∈ [a, b]`. -/
theorem det_eq_one_of_trace_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M A : ℝ → Matrix ι ι ℝ} {a b : ℝ} (hab : a ≤ b)
    (hinit : M a = 1)
    (hode : ∀ t ∈ Icc a b, ∀ i j : ι,
      HasDerivWithinAt (fun s => M s i j) ((A t * M t) i j) (Icc a b) t)
    (htr : ∀ t ∈ Icc a b, (A t).trace = 0) :
    ∀ t ∈ Icc a b, (M t).det = 1 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · intro t ht
    have hta : t = a := le_antisymm ht.2 ht.1
    rw [hta, hinit, Matrix.det_one]
  · have hderiv0 : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => (M s).det) 0 (Icc a b) t := by
      intro t ht
      have h := hasDerivWithinAt_det_of_linear_ode hode t ht
      rwa [htr t ht, zero_mul] at h
    intro t ht
    have hconst := (convex_Icc a b).is_const_of_fderivWithin_eq_zero
      (fun s hs => (hderiv0 s hs).differentiableWithinAt)
      (fun s hs => by
        have := (hderiv0 s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hlt s hs)
        simp [this])
      ht ⟨le_rfl, hab⟩
    rw [hconst, hinit, Matrix.det_one]

/-- Cotangent phase space `T^* ℝ³ ≅ ℝ³ × ℝ³` equipped with its flat 6D Lebesgue measure. -/
abbrev Phase3D := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)

/-- Standard 6D product basis of `Phase3D = ℝ³ × ℝ³` indexed by `Fin 3 ⊕ Fin 3`. -/
noncomputable def phaseSpaceBasis6D : Module.Basis (Fin 3 ⊕ Fin 3) ℝ Phase3D :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.prod (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

/-- Coordinate projection `Phase3D →L[ℝ] ℝ` corresponding to `i : Fin 3 ⊕ Fin 3`. -/
noncomputable def phaseCoord6D : Fin 3 ⊕ Fin 3 → Phase3D →L[ℝ] ℝ
  | Sum.inl k => (EuclideanSpace.proj k).comp (ContinuousLinearMap.fst ℝ _ _)
  | Sum.inr k => (EuclideanSpace.proj k).comp (ContinuousLinearMap.snd ℝ _ _)

/-- `6 × 6` matrix representation (indexed by `Fin 3 ⊕ Fin 3`) of a continuous linear endomorphism
of cotangent phase space `Phase3D`. -/
noncomputable def phaseMat6D (L : Phase3D →L[ℝ] Phase3D) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  LinearMap.toMatrix phaseSpaceBasis6D phaseSpaceBasis6D L.toLinearMap

@[simp]
theorem phaseSpaceBasis6D_inl (i : Fin 3) :
    phaseSpaceBasis6D (Sum.inl i) = (EuclideanSpace.single i 1, 0) := by
  simp [phaseSpaceBasis6D, Module.Basis.prod_apply]

@[simp]
theorem phaseSpaceBasis6D_inr (i : Fin 3) :
    phaseSpaceBasis6D (Sum.inr i) = (0, EuclideanSpace.single i 1) := by
  simp [phaseSpaceBasis6D, Module.Basis.prod_apply]

theorem phaseMat6D_apply (L : Phase3D →L[ℝ] Phase3D) (i j : Fin 3 ⊕ Fin 3) :
    phaseMat6D L i j = phaseCoord6D i (L (phaseSpaceBasis6D j)) := by
  cases i with
  | inl k =>
    simp [phaseMat6D, phaseSpaceBasis6D, phaseCoord6D, LinearMap.toMatrix_apply,
      Module.Basis.prod_repr_inl]
  | inr k =>
    simp [phaseMat6D, phaseSpaceBasis6D, phaseCoord6D, LinearMap.toMatrix_apply,
      Module.Basis.prod_repr_inr]

theorem phaseMat6D_det (L : Phase3D →L[ℝ] Phase3D) :
    (phaseMat6D L).det = LinearMap.det L.toLinearMap :=
  LinearMap.det_toMatrix phaseSpaceBasis6D L.toLinearMap

theorem phaseMat6D_comp (L₁ L₂ : Phase3D →L[ℝ] Phase3D) :
    phaseMat6D (L₁.comp L₂) = phaseMat6D L₁ * phaseMat6D L₂ :=
  LinearMap.toMatrix_comp phaseSpaceBasis6D phaseSpaceBasis6D phaseSpaceBasis6D
    L₁.toLinearMap L₂.toLinearMap

theorem phaseMat6D_id :
    phaseMat6D (ContinuousLinearMap.id ℝ Phase3D) = 1 :=
  LinearMap.toMatrix_id phaseSpaceBasis6D

theorem phaseMat6D_trace (L : Phase3D →L[ℝ] Phase3D) :
    (phaseMat6D L).trace =
      (∑ i : Fin 3, (L (EuclideanSpace.single i 1, 0)).1 i) +
      (∑ i : Fin 3, (L (0, EuclideanSpace.single i 1)).2 i) := by
  rw [Matrix.trace, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.diag_apply, phaseMat6D_apply, phaseCoord6D]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.diag_apply, phaseMat6D_apply, phaseCoord6D]

/-- **Trace-Free 6D Hamiltonian Jacobian Theorem:**
Whenever `X_{H₁} = conformalHamiltonianVF lam gradLam` is Fréchet differentiable at `(x, p)` with
derivative `L : Phase3D →L[ℝ] Phase3D`, and `0 < lam x` with `∇lam(x) = gradLam x`, the trace of
the `6 × 6` Jacobian matrix `phaseMat6D L` vanishes identically. -/
theorem conformal_hamiltonianVF_fderiv_trace_eq_zero_3D
    {lam : EuclideanSpace ℝ (Fin 3) → ℝ}
    {gradLam : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x p : EuclideanSpace ℝ (Fin 3)}
    {L : Phase3D →L[ℝ] Phase3D}
    (hlam_pos : 0 < lam x)
    (hlam_d : HasFDerivAt lam (innerSL ℝ (gradLam x)) x)
    (hX_d : HasFDerivAt (conformalHamiltonianVF lam gradLam) L (x, p)) :
    (phaseMat6D L).trace = 0 := by
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single i 1
  let X := conformalHamiltonianVF lam gradLam
  have h1 : ∀ i : Fin 3,
      deriv (fun s : ℝ => (X (x + s • e i, p)).1 i) 0 = (L (e i, 0)).1 i := by
    intro i
    have hline : HasDerivAt (fun s : ℝ => (x + s • e i, p)) (e i, (0 : EuclideanSpace ℝ (Fin 3)))
        0 := by
      have hx_line : HasDerivAt (fun s : ℝ => x + s • e i) (e i) 0 := by
        convert (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id' (0 : ℝ)).smul_const (e i))
          using 1
        simp
      exact hx_line.prodMk (hasDerivAt_const (0 : ℝ) p)
    have hX0 : HasFDerivAt X L (x + (0 : ℝ) • e i, p) := by
      simpa only [zero_smul, add_zero] using hX_d
    have hcomp := (phaseCoord6D (Sum.inl i)).hasFDerivAt.comp_hasDerivAt 0
      (hX0.comp_hasDerivAt 0 hline)
    simpa [phaseCoord6D, Function.comp_def] using hcomp.deriv
  have h2 : ∀ i : Fin 3,
      deriv (fun s : ℝ => (X (x, p + s • e i)).2 i) 0 = (L (0, e i)).2 i := by
    intro i
    have hline : HasDerivAt (fun s : ℝ => (x, p + s • e i)) ((0 : EuclideanSpace ℝ (Fin 3)), e i)
        0 := by
      have hp_line : HasDerivAt (fun s : ℝ => p + s • e i) (e i) 0 := by
        convert (hasDerivAt_const (0 : ℝ) p).add ((hasDerivAt_id' (0 : ℝ)).smul_const (e i))
          using 1
        simp
      exact (hasDerivAt_const (0 : ℝ) x).prodMk hp_line
    have hX0 : HasFDerivAt X L (x, p + (0 : ℝ) • e i) := by
      simpa only [zero_smul, add_zero] using hX_d
    have hcomp := (phaseCoord6D (Sum.inr i)).hasFDerivAt.comp_hasDerivAt 0
      (hX0.comp_hasDerivAt 0 hline)
    simpa [phaseCoord6D, Function.comp_def] using hcomp.deriv
  rw [phaseMat6D_trace]
  have hdiv := (conformal_hamiltonianVF_div_eq_zero_3D (p := p) hlam_pos hlam_d).2
  dsimp only [e, X] at h1 h2
  simpa only [h1, h2] using hdiv

/-- **CROWN JEWEL 1 — Exact Unimodularity `det(DΦ_t) = 1` of the 6D Conformal Hamiltonian Flow:**
Along any trajectory `q : ℝ → Phase3D` in the region `lam > 0`, if the flow differential
`J : ℝ → (Phase3D →L[ℝ] Phase3D)` solves the linearized variational equation
`J'(t) = DX_{H₁}(q t) ∘ J(t)` on `[a, b]` with `J a = id`, then
`LinearMap.det (J t).toLinearMap = 1`
(and `(phaseMat6D (J t)).det = 1`) for every `t ∈ [a, b]`. -/
theorem conformal_hamiltonian_flow_det_eq_one_3D
    {lam : EuclideanSpace ℝ (Fin 3) → ℝ}
    {gradLam : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {q : ℝ → Phase3D} {DX J : ℝ → (Phase3D →L[ℝ] Phase3D)} {a b : ℝ}
    (hab : a ≤ b)
    (hlam_pos : ∀ t ∈ Icc a b, 0 < lam (q t).1)
    (hlam_d : ∀ t ∈ Icc a b, HasFDerivAt lam (innerSL ℝ (gradLam (q t).1)) (q t).1)
    (hX_d : ∀ t ∈ Icc a b, HasFDerivAt (conformalHamiltonianVF lam gradLam) (DX t) (q t))
    (hJ_init : J a = ContinuousLinearMap.id ℝ Phase3D)
    (hJ_ode : ∀ t ∈ Icc a b, HasDerivWithinAt J ((DX t).comp (J t)) (Icc a b) t) :
    ∀ t ∈ Icc a b,
      LinearMap.det (J t).toLinearMap = 1 ∧ (phaseMat6D (J t)).det = 1 := by
  let M : ℝ → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ := fun s => phaseMat6D (J s)
  let A : ℝ → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ := fun s => phaseMat6D (DX s)
  have hM_init : M a = 1 := by
    simp [M, hJ_init, phaseMat6D_id]
  have hM_ode : ∀ t ∈ Icc a b, ∀ i j : Fin 3 ⊕ Fin 3,
      HasDerivWithinAt (fun s => M s i j) ((A t * M t) i j) (Icc a b) t := by
    intro t ht i j
    let evalCLM : (Phase3D →L[ℝ] Phase3D) →L[ℝ] ℝ :=
      (phaseCoord6D i).comp (ContinuousLinearMap.apply ℝ Phase3D (phaseSpaceBasis6D j))
    have hcomp := evalCLM.hasFDerivAt.comp_hasDerivWithinAt t (hJ_ode t ht)
    have hfun : (⇑evalCLM ∘ J) = (fun s => M s i j) := by
      funext s
      simp [evalCLM, M, phaseMat6D_apply]
    have hval : evalCLM ((DX t).comp (J t)) = (A t * M t) i j := by
      calc evalCLM ((DX t).comp (J t))
          = phaseMat6D ((DX t).comp (J t)) i j := by simp [evalCLM, phaseMat6D_apply]
        _ = (A t * M t) i j := by rw [phaseMat6D_comp]
    rw [hfun, hval] at hcomp
    exact hcomp
  have hA_tr : ∀ t ∈ Icc a b, (A t).trace = 0 := fun t ht =>
    conformal_hamiltonianVF_fderiv_trace_eq_zero_3D (hlam_pos t ht) (hlam_d t ht) (hX_d t ht)
  have hdet := det_eq_one_of_trace_zero hab hM_init hM_ode hA_tr
  intro t ht
  have hm : (phaseMat6D (J t)).det = 1 := hdet t ht
  exact ⟨by rw [← phaseMat6D_det, hm], hm⟩

/-! ## Section 2: True 6D Liouville Volume & Integral Preservation on `T^* B_R` -/

/-- **CROWN JEWEL 2A — 6D Liouville `lintegral` Preservation on `T^* ℝ³`:**
Any injective differentiable map `Φ : Phase3D → Phase3D` on a measurable set `s` whose Fréchet
derivative `J q` is unimodular (`|(J q).det| = 1`, supplied by Crown Jewel 1) preserves all
6D Lebesgue `lintegral`s over `s`. -/
theorem liouville_lintegral_image_eq_6D
    {Φ : Phase3D → Phase3D} {J : Phase3D → (Phase3D →L[ℝ] Phase3D)} {s : Set Phase3D}
    (hs : MeasurableSet s)
    (hΦ_d : ∀ q ∈ s, HasFDerivWithinAt Φ (J q) s q)
    (hΦ_inj : Set.InjOn Φ s)
    (hdet : ∀ q ∈ s, |LinearMap.det (J q).toLinearMap| = 1)
    (g : Phase3D → ℝ≥0∞) :
    ∫⁻ q in Φ '' s, g q = ∫⁻ q in s, g (Φ q) := by
  have : Measure.IsAddHaarMeasure (volume : Measure Phase3D) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hΦ_d hΦ_inj g]
  refine setLIntegral_congr_fun hs fun q hq => ?_
  change ENNReal.ofReal |LinearMap.det (J q).toLinearMap| * g (Φ q) = g (Φ q)
  rw [hdet q hq, ENNReal.ofReal_one, one_mul]

/-- **CROWN JEWEL 2B — 6D Liouville Bochner Integral Preservation on `T^* ℝ³`:**
Any unimodular injective differentiable flow map `Φ : Phase3D → Phase3D` on a measurable set `s`
preserves all Bochner integrals `∫ q in Φ '' s, g q = ∫ q in s, g (Φ q)`. -/
theorem liouville_integral_image_eq_6D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : Phase3D → Phase3D} {J : Phase3D → (Phase3D →L[ℝ] Phase3D)} {s : Set Phase3D}
    (hs : MeasurableSet s)
    (hΦ_d : ∀ q ∈ s, HasFDerivWithinAt Φ (J q) s q)
    (hΦ_inj : Set.InjOn Φ s)
    (hdet : ∀ q ∈ s, |LinearMap.det (J q).toLinearMap| = 1)
    (g : Phase3D → F) :
    ∫ q in Φ '' s, g q = ∫ q in s, g (Φ q) := by
  have : Measure.IsAddHaarMeasure (volume : Measure Phase3D) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs hΦ_d hΦ_inj g]
  refine setIntegral_congr_fun hs fun q hq => ?_
  change |LinearMap.det (J q).toLinearMap| • g (Φ q) = g (Φ q)
  rw [hdet q hq, one_smul]

/-- **CROWN JEWEL 2C — True 6D Liouville Volume Preservation on `T^* ℝ³`:**
`volume (Φ '' s) = volume s` for any measurable set `s ⊆ Phase3D` under an injective
differentiable map `Φ` with unimodular Fréchet derivative `|(J q).det| = 1`. -/
theorem liouville_volume_image_eq_6D
    {Φ : Phase3D → Phase3D} {J : Phase3D → (Phase3D →L[ℝ] Phase3D)} {s : Set Phase3D}
    (hs : MeasurableSet s)
    (hΦ_d : ∀ q ∈ s, HasFDerivWithinAt Φ (J q) s q)
    (hΦ_inj : Set.InjOn Φ s)
    (hdet : ∀ q ∈ s, |LinearMap.det (J q).toLinearMap| = 1) :
    volume (Φ '' s) = volume s := by
  have h := liouville_lintegral_image_eq_6D hs hΦ_d hΦ_inj hdet (fun _ => (1 : ℝ≥0∞))
  simpa only [setLIntegral_one] using h

/-! ## Section 3: Exact 6D Cotangent Unit-Coball Volume Identity -/

/-- Exact value `Γ(5/2) = (3/4) √π`. -/
theorem gamma_five_halves : Real.Gamma (5 / 2 : ℝ) = (3 / 4) * √π := by
  have h32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2) * √π := by
    have h := Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, Real.Gamma_one_half_eq] at h
    exact h
  have h52 := Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0)
  rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num, h32] at h52
  linarith

/-- Exact 3D Euclidean closed-ball Lebesgue volume: `Vol(B_r(x)) = (4/3) π r³` for `r ≥ 0`. -/
theorem volume_closedBall_3D (x : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal ((4 / 3) * π * r ^ 3) := by
  rw [EuclideanSpace.volume_closedBall, Fintype.card_fin]
  have hconst : √π ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1) = (4 / 3) * π := by
    rw [show (3 : ℝ) / 2 + 1 = 5 / 2 by norm_num, gamma_five_halves]
    have hsq : √π ^ 2 = π := Real.sq_sqrt pi_nonneg
    have hpos : √π ≠ 0 := (Real.sqrt_pos.2 pi_pos).ne'
    calc √π ^ 3 / ((3 / 4) * √π)
        = (√π ^ 2 * √π) / ((3 / 4) * √π) := by ring
      _ = (π * √π) / ((3 / 4) * √π) := by rw [hsq]
      _ = (4 / 3) * π := by field_simp [hpos]
  rw [show ((3 : ℕ) : ℝ) / 2 + 1 = (3 : ℝ) / 2 + 1 by norm_num, hconst,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr 3)]
  congr 1
  ring

/-- Exact 3D Riemannian volume `Vol_{g₁}(B_R) = ∫_{B_R} (√(λ(x)))³ dx` of the conformal metric
`g₁(x) = λ(x) |dx|²` on `closedBall 0 R ⊂ ℝ³`. -/
noncomputable def riemVol3D (lam : EuclideanSpace ℝ (Fin 3) → ℝ) (R : ℝ) : ℝ :=
  ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, (√(lam x)) ^ 3

/-- The 6D cotangent unit coball `B^*(B_R, g₁) = {(x, p) ∈ T^* B_R | ‖p‖ ≤ √(λ(x))}`
(equivalently `H₁(x, p) ≤ 1/2` when `λ > 0`). -/
def unitCoball (lam : EuclideanSpace ℝ (Fin 3) → ℝ) (R : ℝ) : Set Phase3D :=
  {q : Phase3D | q.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ∧ ‖q.2‖ ≤ √(lam q.1)}

/-- Equivalence between `unitCoball lam R` and the Hamiltonian sublevel set `H₁(x, p) ≤ 1/2`. -/
theorem mem_unitCoball_iff_hamiltonian_le_half {lam : EuclideanSpace ℝ (Fin 3) → ℝ} {R : ℝ}
    {q : Phase3D} (hlam : 0 < lam q.1) :
    q ∈ unitCoball lam R ↔
      q.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ∧
      conformalHamiltonian lam q ≤ 1 / 2 := by
  simp only [unitCoball, Set.mem_ofPred_eq, conformalHamiltonian]
  constructor
  · rintro ⟨hx, hp⟩
    refine ⟨hx, ?_⟩
    have hsq : ‖q.2‖ ^ 2 ≤ lam q.1 := by
      have := sq_le_sq' (by linarith [norm_nonneg q.2, Real.sqrt_nonneg (lam q.1)]) hp
      rwa [Real.sq_sqrt hlam.le] at this
    have hden : 0 < 2 * lam q.1 := by linarith
    rw [one_div, inv_mul_le_iff₀ hden]
    linarith
  · rintro ⟨hx, hH⟩
    refine ⟨hx, ?_⟩
    have hden : 0 < 2 * lam q.1 := by linarith
    have hsq : ‖q.2‖ ^ 2 ≤ lam q.1 := by
      rw [one_div, inv_mul_le_iff₀ hden] at hH
      linarith
    calc ‖q.2‖ = √(‖q.2‖ ^ 2) := (Real.sqrt_sq (norm_nonneg q.2)).symm
      _ ≤ √(lam q.1) := Real.sqrt_le_sqrt hsq

/-- For any `lam` continuous on `closedBall 0 R`, `unitCoball lam R` is closed in `Phase3D`. -/
theorem unitCoball_isClosed {lam : EuclideanSpace ℝ (Fin 3) → ℝ} {R : ℝ}
    (hlam_c : ContinuousOn lam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)) :
    IsClosed (unitCoball lam R) := by
  let B : Set Phase3D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ×ˢ Set.univ
  have hB : IsClosed B := Metric.isClosed_closedBall.prod isClosed_univ
  have hg : ContinuousOn (fun q : Phase3D => √(lam q.1) - ‖q.2‖) B := by
    have h1 : ContinuousOn (fun q : Phase3D => √(lam q.1)) B :=
      Real.continuous_sqrt.comp_continuousOn
        (hlam_c.comp continuous_fst.continuousOn fun q hq => hq.1)
    exact h1.sub (continuous_norm.comp continuous_snd).continuousOn
  have heq : unitCoball lam R = B ∩ (fun q : Phase3D => √(lam q.1) - ‖q.2‖) ⁻¹' Ici 0 := by
    ext q
    simp [unitCoball, B, sub_nonneg]
  rw [heq]
  exact hg.preimage_isClosed_of_isClosed hB isClosed_Ici

/-- **CROWN JEWEL 3 — Exact 6D Cotangent Unit-Coball Volume Identity:**
For EVERY non-radial continuous conformal factor `λ ≥ 0` on `closedBall 0 R ⊂ ℝ³`, the flat 6D
Lebesgue volume of `unitCoball lam R` is identically `(4π/3)` times the 3D Riemannian volume
`riemVol3D lam R = ∫_{B_R} (√(λ(x)))³ dx`. -/
theorem volume_unitCoball_eq_four_thirds_pi_mul_riemVol3D
    {lam : EuclideanSpace ℝ (Fin 3) → ℝ} {R : ℝ}
    (hlam_c : ContinuousOn lam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)) :
    volume (unitCoball lam R) = ENNReal.ofReal ((4 / 3) * π * riemVol3D lam R) := by
  have hmeas : MeasurableSet (unitCoball lam R) := (unitCoball_isClosed hlam_c).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hsec : ∀ x : EuclideanSpace ℝ (Fin 3),
      volume (Prod.mk x ⁻¹' unitCoball lam R) =
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R).indicator
          (fun z => ENNReal.ofReal ((4 / 3) * π * (√(lam z)) ^ 3)) x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R
    · rw [Set.indicator_of_mem hx]
      have hx' : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hpre : Prod.mk x ⁻¹' unitCoball lam R =
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (√(lam x)) := by
        ext p
        simp only [Set.mem_preimage, unitCoball, Set.mem_ofPred_eq,
          Metric.mem_closedBall, dist_zero_right, hx', true_and]
      rw [hpre, volume_closedBall_3D 0 (Real.sqrt_nonneg (lam x))]
    · rw [Set.indicator_of_notMem hx]
      have hpre : Prod.mk x ⁻¹' unitCoball lam R = ∅ := by
        ext p
        simp only [Set.mem_preimage, unitCoball, Set.mem_ofPred_eq, hx, false_and,
          Set.mem_empty_iff_false]
      rw [hpre, measure_empty]
  simp_rw [hsec]
  rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet]
  have hcont_dens : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 3) => (4 / 3) * π * (√(lam z)) ^ 3)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) := by
    exact continuousOn_const.mul ((Real.continuous_sqrt.comp_continuousOn hlam_c).pow 3)
  have hint : IntegrableOn (fun z : EuclideanSpace ℝ (Fin 3) => (4 / 3) * π * (√(lam z)) ^ 3)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) volume :=
    hcont_dens.integrableOn_compact (isCompact_closedBall 0 R)
  have hnn : 0 ≤ᵐ[volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)]
      fun z => (4 / 3) * π * (√(lam z)) ^ 3 :=
    Filter.Eventually.of_forall fun z => by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul, riemVol3D]

/-- Nonnegativity of `riemVol3D lam R`. -/
theorem riemVol3D_nonneg (lam : EuclideanSpace ℝ (Fin 3) → ℝ) (R : ℝ) :
    0 ≤ riemVol3D lam R :=
  setIntegral_nonneg Metric.isClosed_closedBall.measurableSet fun _ _ => by positivity

/-! ## Section 4: Flow-Box Jacobian, Exact Exit-Time-to-Length & Non-Radial Santaló Comparison -/

/-- Upper-left `3 × 3` spatial-time Jacobian block `[u₁ | u₂ | (1 / λ) p]` of the boundary
flow-box map `(s₁, s₂, t, p) ↦ Φ_t(x(s₁, s₂), p)` at `t = 0`. -/
noncomputable def flowBoxSpatialBlock (u₁ u₂ p : EuclideanSpace ℝ (Fin 3)) (lam_x : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match j with
    | ⟨0, _⟩ => u₁ i
    | ⟨1, _⟩ => u₂ i
    | ⟨2, _⟩ => (1 / lam_x) * p i

/-- Full `6 × 6` initial flow-box Jacobian matrix `B = [[A, 0], [C, I₃]]` in the `Fin 3 ⊕ Fin 3`
cotangent basis, where `C` carries the momentum derivative `(‖p‖² / (2 λ²)) ∇λ` along time `t`. -/
noncomputable def flowBoxInitMatrix (u₁ u₂ p : EuclideanSpace ℝ (Fin 3)) (lam_x : ℝ)
    (C : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks (flowBoxSpatialBlock u₁ u₂ p lam_x) 0 C 1

/-- **CROWN JEWEL 4A — Exact `6 × 6` Block-Triangular Flow-Box Jacobian Determinant:**
For any orthonormal boundary frame `(u₁, u₂, ν)` at `x ∈ S²_R`, any `λ(x) > 0`, ANY momentum-time
block `C` (so `∇λ` drops out identically!), and ANY unimodular flow Jacobian `M` (`|M.det| = 1`,
from Crown Jewel 1):
`|(M * flowBoxInitMatrix u₁ u₂ p lam_x C).det| = |⟨p, ν⟩| / lam_x`. -/
theorem det_flowBox_jacobian_3D
    {u₁ u₂ ν p : EuclideanSpace ℝ (Fin 3)} {lam_x : ℝ}
    {C : Matrix (Fin 3) (Fin 3) ℝ}
    {M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ}
    (hlam : 0 < lam_x)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hν : ‖ν‖ = 1)
    (hu₁u₂ : inner ℝ u₁ u₂ = 0) (hu₁ν : inner ℝ u₁ ν = 0) (hu₂ν : inner ℝ u₂ ν = 0)
    (hM : |M.det| = 1) :
    |(M * flowBoxInitMatrix u₁ u₂ p lam_x C).det| = |inner ℝ p ν| / lam_x := by
  have hB : (flowBoxInitMatrix u₁ u₂ p lam_x C).det = (flowBoxSpatialBlock u₁ u₂ p lam_x).det := by
    rw [flowBoxInitMatrix, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  rw [Matrix.det_mul, abs_mul, hM, one_mul, hB]
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j =>
    match j with
    | ⟨0, _⟩ => u₁ i
    | ⟨1, _⟩ => u₂ i
    | ⟨2, _⟩ => ν i
  have hinner_sum : ∀ v w : EuclideanSpace ℝ (Fin 3),
      v 0 * w 0 + v 1 * w 1 + v 2 * w 2 = inner ℝ v w := by
    intro v w
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [star_trivial]
    ring
  have hnorm_sum : ∀ v : EuclideanSpace ℝ (Fin 3),
      v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = ‖v‖ ^ 2 := fun v => by
    rw [hinner_sum v v, real_inner_self_eq_norm_sq]
  have hQtQ : Qᵀ * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three,
        Matrix.of_apply, Q, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ite_true]
    · rw [hnorm_sum u₁, hu₁]; norm_num
    · rw [hinner_sum u₁ u₂, hu₁u₂]; norm_num
    · rw [hinner_sum u₁ ν, hu₁ν]; norm_num
    · rw [hinner_sum u₂ u₁, real_inner_comm, hu₁u₂]; norm_num
    · rw [hnorm_sum u₂, hu₂]; norm_num
    · rw [hinner_sum u₂ ν, hu₂ν]; norm_num
    · rw [hinner_sum ν u₁, real_inner_comm, hu₁ν]; norm_num
    · rw [hinner_sum ν u₂, real_inner_comm, hu₂ν]; norm_num
    · rw [hnorm_sum ν, hν]; norm_num
  have hQdet_sq : Q.det ^ 2 = 1 := by
    calc Q.det ^ 2 = Qᵀ.det * Q.det := by rw [Matrix.det_transpose, sq]
      _ = (Qᵀ * Q).det := (Matrix.det_mul _ _).symm
      _ = 1 := by rw [hQtQ, Matrix.det_one]
  have hQdet_abs : |Q.det| = 1 := by
    have hsq : |Q.det| ^ 2 = 1 ^ 2 := by rw [sq_abs, hQdet_sq, one_pow]
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).1 hsq
  have hQtA_eq : Qᵀ * flowBoxSpatialBlock u₁ u₂ p lam_x =
      !![1, 0, inner ℝ p u₁ / lam_x;
         0, 1, inner ℝ p u₂ / lam_x;
         0, 0, inner ℝ p ν / lam_x] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.of_apply,
        Q, flowBoxSpatialBlock, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
    · rw [hnorm_sum u₁, hu₁]; norm_num
    · rw [hinner_sum u₁ u₂, hu₁u₂]
    · rw [← hinner_sum p u₁]; ring
    · rw [hinner_sum u₂ u₁, real_inner_comm, hu₁u₂]
    · rw [hnorm_sum u₂, hu₂]; norm_num
    · rw [← hinner_sum p u₂]; ring
    · rw [hinner_sum ν u₁, real_inner_comm, hu₁ν]
    · rw [hinner_sum ν u₂, real_inner_comm, hu₂ν]
    · rw [← hinner_sum p ν]; ring
  have hdet_QtA : (Qᵀ * flowBoxSpatialBlock u₁ u₂ p lam_x).det = inner ℝ p ν / lam_x := by
    rw [hQtA_eq, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  calc |(flowBoxSpatialBlock u₁ u₂ p lam_x).det|
      = |Qᵀ.det| * |(flowBoxSpatialBlock u₁ u₂ p lam_x).det| := by
        rw [Matrix.det_transpose, hQdet_abs, one_mul]
    _ = |(Qᵀ * flowBoxSpatialBlock u₁ u₂ p lam_x).det| := by rw [Matrix.det_mul, abs_mul]
    _ = |inner ℝ p ν / lam_x| := by rw [hdet_QtA]
    _ = |inner ℝ p ν| / lam_x := by rw [abs_div, abs_of_pos hlam]

/-- **Boundary Flux-Weight Equality from Equal Boundary Distances:**
Combining `#1504`'s unconditional boundary determination (`f|_{S²_R} = 0`) with Crown Jewel 4A
(`det_flowBox_jacobian_3D`), equal boundary distances `d_{g₁} = d_{g₀}` on `S²_R × S²_R` force the
flow-box Jacobian flux weights of `g₁ = (1 + f) g₀` and `g₀` to agree identically at EVERY
boundary point `x ∈ S²_R` and EVERY momentum `p ∈ ℝ³`. -/
theorem conformal_boundary_flux_weight_eq_of_equal_bdryDist
    {R : ℝ} {n : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR : 0 < R)
    (hn_c : ContinuousOn n (Icc 0 R))
    (hn_pos : ∀ r ∈ Icc 0 R, 0 < n r)
    (hf_c : ContinuousOn f (Metric.closedBall 0 R))
    (hf_nn : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, 0 ≤ 1 + f z)
    (hdist : ∀ a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        riemBdryDist (conformalPerturbMetric n f) R a b = radialBdryDist n R a b)
    {x u₁ u₂ ν p : EuclideanSpace ℝ (Fin 3)}
    {C₁ C₀ : Matrix (Fin 3) (Fin 3) ℝ}
    {M₁ M₀ : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hν : ‖ν‖ = 1)
    (hu₁u₂ : inner ℝ u₁ u₂ = 0) (hu₁ν : inner ℝ u₁ ν = 0) (hu₂ν : inner ℝ u₂ ν = 0)
    (hM₁ : |M₁.det| = 1) (hM₀ : |M₀.det| = 1) :
    |(M₁ * flowBoxInitMatrix u₁ u₂ p ((1 + f x) * n ‖x‖ ^ 2) C₁).det| =
      |(M₀ * flowBoxInitMatrix u₁ u₂ p (n ‖x‖ ^ 2) C₀).det| := by
  have hfx : f x = 0 :=
    nonradial_conformal_boundary_determination_3D hR hn_c hn_pos hf_c hf_nn hdist x hx
  have hnx : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hlam₀_pos : 0 < n ‖x‖ ^ 2 := by
    rw [hnx]
    exact sq_pos_of_pos (hn_pos R ⟨hR.le, le_rfl⟩)
  have hlam₁_eq : (1 + f x) * n ‖x‖ ^ 2 = n ‖x‖ ^ 2 := by rw [hfx, add_zero, one_mul]
  rw [hlam₁_eq, det_flowBox_jacobian_3D hlam₀_pos hu₁ hu₂ hν hu₁u₂ hu₁ν hu₂ν hM₁,
    det_flowBox_jacobian_3D hlam₀_pos hu₁ hu₂ hν hu₁u₂ hu₁ν hu₂ν hM₀]

/-- Hamiltonian energy conservation on an arbitrary interval `[0, τ]` (`τ ≥ 0`). -/
theorem conformal_hamiltonian_const_Icc {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {lam : V → ℝ} {gradLam : V → V} {γ p : ℝ → V} {τ : ℝ} (hτ : 0 ≤ τ)
    (hlam_pos : ∀ t ∈ Icc (0 : ℝ) τ, 0 < lam (γ t))
    (hham : ∀ t ∈ Icc (0 : ℝ) τ,
      HasDerivWithinAt (fun s => (γ s, p s))
        (conformalHamiltonianVF lam gradLam (γ t, p t)) (Icc 0 τ) t)
    (hlam_d : ∀ t ∈ Icc (0 : ℝ) τ,
      HasDerivWithinAt (fun s => lam (γ s))
        (inner ℝ (gradLam (γ t)) ((1 / lam (γ t)) • p t)) (Icc 0 τ) t) :
    ∀ t ∈ Icc (0 : ℝ) τ,
      conformalHamiltonian lam (γ t, p t) = conformalHamiltonian lam (γ 0, p 0) := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    rw [ht0]
  · have hderiv0 : ∀ t ∈ Icc (0 : ℝ) τ,
        HasDerivWithinAt (fun s => conformalHamiltonian lam (γ s, p s)) 0 (Icc 0 τ) t := by
      intro t ht
      have hp_d : HasDerivWithinAt p
          ((‖p t‖ ^ 2 / (2 * lam (γ t) ^ 2)) • gradLam (γ t)) (Icc 0 τ) t :=
        (hasFDerivAt_snd (𝕜 := ℝ) (E := V) (F := V)).comp_hasDerivWithinAt t (hham t ht)
      have hp2_d : HasDerivWithinAt (fun s => ‖p s‖ ^ 2)
          (2 * inner ℝ (p t) ((‖p t‖ ^ 2 / (2 * lam (γ t) ^ 2)) • gradLam (γ t)))
          (Icc 0 τ) t := by
        have h := hp_d.inner ℝ hp_d
        have heq : (fun s => inner ℝ (p s) (p s)) = (fun s => ‖p s‖ ^ 2) :=
          funext fun s => real_inner_self_eq_norm_sq _
        rw [heq] at h
        convert h using 1
        rw [real_inner_comm (p t)]; ring
      have hinv_d : HasDerivWithinAt (fun s => 1 / (2 * lam (γ s)))
          (-(2 * inner ℝ (gradLam (γ t)) ((1 / lam (γ t)) • p t)) / (2 * lam (γ t)) ^ 2)
          (Icc 0 τ) t := by
        have h := (hasDerivWithinAt_const t (Icc 0 τ) (1 : ℝ)).div
          ((hlam_d t ht).const_mul 2) (by linarith [hlam_pos t ht])
        convert h using 1; ring
      have hprod := hinv_d.mul hp2_d
      have hzero :
          (-(2 * inner ℝ (gradLam (γ t)) ((1 / lam (γ t)) • p t)) / (2 * lam (γ t)) ^ 2) *
            ‖p t‖ ^ 2 +
          (1 / (2 * lam (γ t))) *
            (2 * inner ℝ (p t) ((‖p t‖ ^ 2 / (2 * lam (γ t) ^ 2)) • gradLam (γ t))) = 0 := by
        rw [inner_smul_right, inner_smul_right, real_inner_comm (p t) (gradLam (γ t))]
        field_simp [(hlam_pos t ht).ne']
        ring
      rwa [hzero] at hprod
    intro t ht
    exact (convex_Icc (0 : ℝ) τ).is_const_of_fderivWithin_eq_zero
      (fun s hs => (hderiv0 s hs).differentiableWithinAt)
      (fun s hs => by
        have := (hderiv0 s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hτ_pos s hs)
        simp [this])
      ht ⟨le_rfl, hτ⟩

/-- **CROWN JEWEL 4B — Exact Hamiltonian Exit-Time-to-Length Identity:**
Along any Hamiltonian trajectory `(γ, p)` of `g₁ = (1 + f) · g₀` on `[0, τ]` (`τ ≥ 0`), the
instantaneous `g₁`-speed is identically `‖p 0‖ / √(λ₁(γ 0))` and the total `g₁`-length is
identically `τ * (‖p 0‖ / √(λ₁(γ 0)))`. -/
theorem conformal_hamiltonian_geodesic_length_eq_exitTime_mul_speed
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℝ → ℝ} {f : V → ℝ} {gradLam : V → V} {γ p : ℝ → V} {τ : ℝ} (hτ : 0 ≤ τ)
    (hlam_pos : ∀ t ∈ Icc (0 : ℝ) τ, 0 < (1 + f (γ t)) * n ‖γ t‖ ^ 2)
    (hham : ∀ t ∈ Icc (0 : ℝ) τ,
      HasDerivWithinAt (fun s => (γ s, p s))
        (conformalHamiltonianVF (fun z => (1 + f z) * n ‖z‖ ^ 2) gradLam (γ t, p t))
        (Icc 0 τ) t)
    (hlam_d : ∀ t ∈ Icc (0 : ℝ) τ,
      HasDerivWithinAt (fun s => (1 + f (γ s)) * n ‖γ s‖ ^ 2)
        (inner ℝ (gradLam (γ t)) ((1 / ((1 + f (γ t)) * n ‖γ t‖ ^ 2)) • p t)) (Icc 0 τ) t) :
    let lam : V → ℝ := fun z => (1 + f z) * n ‖z‖ ^ 2
    (∀ t ∈ Icc (0 : ℝ) τ,
      √(conformalPerturbMetric n f (γ t) ((1 / lam (γ t)) • p t) ((1 / lam (γ t)) • p t)) =
        ‖p 0‖ / √(lam (γ 0))) ∧
    (∫ t in (0 : ℝ)..τ,
      √(conformalPerturbMetric n f (γ t) ((1 / lam (γ t)) • p t) ((1 / lam (γ t)) • p t))) =
      τ * (‖p 0‖ / √(lam (γ 0))) := by
  intro lam
  have hH := conformal_hamiltonian_const_Icc hτ hlam_pos hham hlam_d
  have hspeed : ∀ t ∈ Icc (0 : ℝ) τ,
      √(conformalPerturbMetric n f (γ t) ((1 / lam (γ t)) • p t) ((1 / lam (γ t)) • p t)) =
        ‖p 0‖ / √(lam (γ 0)) := by
    intro t ht
    have hlt_pos : 0 < lam (γ t) := hlam_pos t ht
    have hl0_pos : 0 < lam (γ 0) := hlam_pos 0 ⟨le_rfl, hτ⟩
    have hquad : conformalPerturbMetric n f (γ t)
        ((1 / lam (γ t)) • p t) ((1 / lam (γ t)) • p t) =
        2 * conformalHamiltonian lam (γ t, p t) := by
      rw [conformalPerturbMetric_apply, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, conformalHamiltonian]
      simp only [starRingEnd_apply, star_trivial]
      change lam (γ t) * ((1 / lam (γ t)) * ((1 / lam (γ t)) * ‖p t‖ ^ 2)) =
        2 * (1 / (2 * lam (γ t)) * ‖p t‖ ^ 2)
      field_simp [hlt_pos.ne']
    rw [hquad, hH t ht, conformalHamiltonian]
    have h2H : 2 * (1 / (2 * lam (γ 0)) * ‖p 0‖ ^ 2) = ‖p 0‖ ^ 2 / lam (γ 0) := by
      field_simp [hl0_pos.ne']
    rw [h2H, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  refine ⟨hspeed, ?_⟩
  have hcongr : ∀ t ∈ uIcc (0 : ℝ) τ,
      √(conformalPerturbMetric n f (γ t) ((1 / lam (γ t)) • p t) ((1 / lam (γ t)) • p t)) =
        ‖p 0‖ / √(lam (γ 0)) := fun t ht => by
    rw [Set.uIcc_of_le hτ] at ht
    exact hspeed t ht
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul]

/-- **Exit-Time Determination from Equal Boundary Distances for Minimizing `g₁`-Geodesics:**
If `d_{g₁} = d_{g₀}` on `S²_R × S²_R` and a Hamiltonian trajectory `(γ, p)` on `[0, τ]` starts on
`S²_R`, exits at `γ τ ∈ S²_R` with `‖p 0‖ > 0`, and realizes `riemBdryDist` of `g₁` between its
endpoints, then its exit time is determined explicitly by the boundary distance:
`τ = (n R / ‖p 0‖) * radialBdryDist n R (γ 0) (γ τ)`. -/
theorem conformal_hamiltonian_exitTime_eq_bdryDist_of_equal_bdryDist
    {R τ : ℝ} {n : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {gradLam : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {γ p : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hτ : 0 ≤ τ)
    (hn_c : ContinuousOn n (Icc 0 R))
    (hn_pos : ∀ r ∈ Icc 0 R, 0 < n r)
    (hf_c : ContinuousOn f (Metric.closedBall 0 R))
    (hf_nn : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, 0 ≤ 1 + f z)
    (hdist : ∀ a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        riemBdryDist (conformalPerturbMetric n f) R a b = radialBdryDist n R a b)
    (hx : γ 0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R)
    (hy : γ τ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R)
    (hp0 : 0 < ‖p 0‖)
    (hlam_pos : ∀ t ∈ Icc (0 : ℝ) τ, 0 < (1 + f (γ t)) * n ‖γ t‖ ^ 2)
    (hham : ∀ t ∈ Icc (0 : ℝ) τ,
      HasDerivWithinAt (fun s => (γ s, p s))
        (conformalHamiltonianVF (fun z => (1 + f z) * n ‖z‖ ^ 2) gradLam (γ t, p t))
        (Icc 0 τ) t)
    (hlam_d : ∀ t ∈ Icc (0 : ℝ) τ,
      HasDerivWithinAt (fun s => (1 + f (γ s)) * n ‖γ s‖ ^ 2)
        (inner ℝ (gradLam (γ t)) ((1 / ((1 + f (γ t)) * n ‖γ t‖ ^ 2)) • p t)) (Icc 0 τ) t)
    (hmin :
      (∫ t in (0 : ℝ)..τ,
        √(conformalPerturbMetric n f (γ t)
          ((1 / ((1 + f (γ t)) * n ‖γ t‖ ^ 2)) • p t)
          ((1 / ((1 + f (γ t)) * n ‖γ t‖ ^ 2)) • p t))) =
        riemBdryDist (conformalPerturbMetric n f) R (γ 0) (γ τ)) :
    τ = (n R / ‖p 0‖) * radialBdryDist n R (γ 0) (γ τ) := by
  have hfx : f (γ 0) = 0 :=
    nonradial_conformal_boundary_determination_3D hR hn_c hn_pos hf_c hf_nn hdist (γ 0) hx
  have hnx : ‖γ 0‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hnR_pos : 0 < n R := hn_pos R ⟨hR.le, le_rfl⟩
  have hlen := (conformal_hamiltonian_geodesic_length_eq_exitTime_mul_speed
    hτ hlam_pos hham hlam_d).2
  have hsqrt : √((1 + f (γ 0)) * n ‖γ 0‖ ^ 2) = n R := by
    rw [hfx, add_zero, one_mul, hnx, Real.sqrt_sq hnR_pos.le]
  rw [hsqrt] at hlen
  have heq : τ * (‖p 0‖ / n R) = radialBdryDist n R (γ 0) (γ τ) := by
    rw [← hlen, hmin, hdist (γ 0) hx (γ τ) hy]
  calc τ = (τ * (‖p 0‖ / n R)) * (n R / ‖p 0‖) := by field_simp [hp0.ne', hnR_pos.ne']
    _ = (n R / ‖p 0‖) * radialBdryDist n R (γ 0) (γ τ) := by rw [heq, mul_comm]

/-- **CROWN JEWEL 4C — 6D Flow-Box Unit-Coball Volume Representation:**
If an injective differentiable flow-box map `Ψ : Phase3D → Phase3D` on a measurable set `S`
covers `unitCoball lam R` up to a 6D Lebesgue-null set (`Ψ '' S =ᵐ[volume] unitCoball lam R`)
with Jacobian modulus `|(DΨ q).det| = weight q` on `S`, then
`ENNReal.ofReal ((4 / 3) * π * riemVol3D lam R) = ∫⁻ q in S, ENNReal.ofReal (weight q)`. -/
theorem liouville_flowBox_unitCoball_volume_6D
    {lam : EuclideanSpace ℝ (Fin 3) → ℝ} {R : ℝ}
    {Ψ : Phase3D → Phase3D} {DΨ : Phase3D → (Phase3D →L[ℝ] Phase3D)}
    {S : Set Phase3D} {weight : Phase3D → ℝ}
    (hlam_c : ContinuousOn lam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R))
    (hS : MeasurableSet S)
    (hΨ_d : ∀ q ∈ S, HasFDerivWithinAt Ψ (DΨ q) S q)
    (hΨ_inj : Set.InjOn Ψ S)
    (hdet : ∀ q ∈ S, |LinearMap.det (DΨ q).toLinearMap| = weight q)
    (hcov : Ψ '' S =ᵐ[volume] unitCoball lam R) :
    ENNReal.ofReal ((4 / 3) * π * riemVol3D lam R) = ∫⁻ q in S, ENNReal.ofReal (weight q) := by
  have : Measure.IsAddHaarMeasure (volume : Measure Phase3D) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  rw [← volume_unitCoball_eq_four_thirds_pi_mul_riemVol3D hlam_c, ← measure_congr hcov]
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS hΨ_d hΨ_inj
    (fun _ => (1 : ℝ≥0∞))
  simp only [setLIntegral_one, mul_one] at h
  rw [h]
  refine setLIntegral_congr_fun hS fun q hq => ?_
  change ENNReal.ofReal |LinearMap.det (DΨ q).toLinearMap| = ENNReal.ofReal (weight q)
  rw [hdet q hq]

/-- Product measure of an exit-time tube `{(w, t) ∈ W₀ × ℝ | 0 ≤ t ≤ τ(w)}` equals the
integral of the exit time `τ` over `W₀` against the boundary flux measure `μ_W`. -/
theorem prod_measure_exitTime_tube {W : Type*} [MeasurableSpace W]
    (μ_W : Measure W) [SFinite μ_W] {W₀ : Set W} {τ : W → ℝ}
    (hW₀ : MeasurableSet W₀) (hτ_m : Measurable τ) :
    (μ_W.prod (volume : Measure ℝ)) {z : W × ℝ | z.1 ∈ W₀ ∧ 0 ≤ z.2 ∧ z.2 ≤ τ z.1} =
      ∫⁻ w in W₀, ENNReal.ofReal (τ w) ∂μ_W := by
  let T : Set (W × ℝ) := {z : W × ℝ | z.1 ∈ W₀ ∧ 0 ≤ z.2 ∧ z.2 ≤ τ z.1}
  have hT_meas : MeasurableSet T := by
    have h1 : MeasurableSet {z : W × ℝ | z.1 ∈ W₀} := measurable_fst hW₀
    have h2 : MeasurableSet {z : W × ℝ | (0 : ℝ) ≤ z.2} :=
      measurableSet_le measurable_const measurable_snd
    have h3 : MeasurableSet {z : W × ℝ | z.2 ≤ τ z.1} :=
      measurableSet_le measurable_snd (hτ_m.comp measurable_fst)
    exact h1.inter (h2.inter h3)
  rw [Measure.prod_apply hT_meas]
  have hsec : ∀ w : W,
      volume (Prod.mk w ⁻¹' T) = W₀.indicator (fun u => ENNReal.ofReal (τ u)) w := by
    intro w
    by_cases hw : w ∈ W₀
    · rw [Set.indicator_of_mem hw]
      have hpre : Prod.mk w ⁻¹' T = Icc (0 : ℝ) (τ w) := by
        ext t
        simp [T, hw, Set.mem_Icc]
      rw [hpre, Real.volume_Icc, sub_zero]
    · rw [Set.indicator_of_notMem hw]
      have hpre : Prod.mk w ⁻¹' T = ∅ := by
        ext t
        simp [T, hw]
      rw [hpre, measure_empty]
  simp_rw [hsec]
  exact lintegral_indicator hW₀ _

/-- **Non-Radial 3D Conformal Santaló Volume Comparison
(`τ₁ ≤ τ₀ ⇒ Vol_{g₁}(B_R) ≤ Vol_{g₀}(B_R)`):**
The content of a Santaló formula is in the hypotheses `hcov₁` and `hcov₀`, not proved here. Given
the cotangent unit-coball volume identity (Crown Jewel 3) and these boundary flux exit-time bounds
`Vol_{ℝ⁶}(B^*(B_R, g₁)) ≤ ∫_{W₀} τ₁ dμ_W` and `∫_{W₀} τ₀ dμ_W ≤ Vol_{ℝ⁶}(B^*(B_R, g₀))`,
pointwise exit-time dominance `τ₁ ≤ τ₀` on `W₀` yields `riemVol3D lam₁ R ≤ riemVol3D lam₀ R`. -/
theorem nonradial_conformal_santalo_volume_le_3D
    {W : Type*} [MeasurableSpace W] {μ_W : Measure W} {W₀ : Set W}
    {lam₁ lam₀ : EuclideanSpace ℝ (Fin 3) → ℝ} {R : ℝ} {τ₁ τ₀ : W → ℝ}
    (hlam₁_c : ContinuousOn lam₁ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R))
    (hlam₀_c : ContinuousOn lam₀ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R))
    (hW₀ : MeasurableSet W₀)
    (hcov₁ : volume (unitCoball lam₁ R) ≤ ∫⁻ w in W₀, ENNReal.ofReal (τ₁ w) ∂μ_W)
    (hcov₀ : ∫⁻ w in W₀, ENNReal.ofReal (τ₀ w) ∂μ_W ≤ volume (unitCoball lam₀ R))
    (hτ_le : ∀ w ∈ W₀, τ₁ w ≤ τ₀ w) :
    riemVol3D lam₁ R ≤ riemVol3D lam₀ R := by
  have hlint_le :
      ∫⁻ w in W₀, ENNReal.ofReal (τ₁ w) ∂μ_W ≤ ∫⁻ w in W₀, ENNReal.ofReal (τ₀ w) ∂μ_W :=
    setLIntegral_mono_ae' hW₀
      (Filter.Eventually.of_forall fun w hw => ENNReal.ofReal_le_ofReal (hτ_le w hw))
  have hvol_le : volume (unitCoball lam₁ R) ≤ volume (unitCoball lam₀ R) :=
    hcov₁.trans (hlint_le.trans hcov₀)
  rw [volume_unitCoball_eq_four_thirds_pi_mul_riemVol3D hlam₁_c,
    volume_unitCoball_eq_four_thirds_pi_mul_riemVol3D hlam₀_c] at hvol_le
  have hmul_le : (4 / 3) * π * riemVol3D lam₁ R ≤ (4 / 3) * π * riemVol3D lam₀ R :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (riemVol3D_nonneg lam₀ R))).1 hvol_le
  exact le_of_mul_le_mul_left hmul_le (by positivity)

/-- **Non-Radial 3D Conformal Santaló Equal-Volume Theorem
(`τ₁ = τ₀ ⇒ Vol_{g₁}(B_R) = Vol_{g₀}(B_R)`):**
The exit-time volume representations are the hypotheses `hcov₁` and `hcov₀`; this theorem does not
prove a Santaló formula. If both `unitCoball lam₁ R` and `unitCoball lam₀ R` have exact exit-time
volume representations against the shared boundary flux measure `μ_W` (whose density equality on
`S²_R` is discharged by `conformal_boundary_flux_weight_eq_of_equal_bdryDist`) and equal exit times
`τ₁ = τ₀` on `W₀`, then `riemVol3D lam₁ R = riemVol3D lam₀ R`. -/
theorem nonradial_conformal_santalo_equal_volume_3D
    {W : Type*} [MeasurableSpace W] {μ_W : Measure W} {W₀ : Set W}
    {lam₁ lam₀ : EuclideanSpace ℝ (Fin 3) → ℝ} {R : ℝ} {τ₁ τ₀ : W → ℝ}
    (hlam₁_c : ContinuousOn lam₁ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R))
    (hlam₀_c : ContinuousOn lam₀ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R))
    (hW₀ : MeasurableSet W₀)
    (hcov₁ : volume (unitCoball lam₁ R) = ∫⁻ w in W₀, ENNReal.ofReal (τ₁ w) ∂μ_W)
    (hcov₀ : volume (unitCoball lam₀ R) = ∫⁻ w in W₀, ENNReal.ofReal (τ₀ w) ∂μ_W)
    (hτ_eq : ∀ w ∈ W₀, τ₁ w = τ₀ w) :
    riemVol3D lam₁ R = riemVol3D lam₀ R :=
  le_antisymm
    (nonradial_conformal_santalo_volume_le_3D hlam₁_c hlam₀_c hW₀ hcov₁.le hcov₀.ge
      fun w hw => (hτ_eq w hw).le)
    (nonradial_conformal_santalo_volume_le_3D hlam₀_c hlam₁_c hW₀ hcov₀.le hcov₁.ge
      fun w hw => (hτ_eq w hw).ge)

/-! ## Section 5: Concrete Strongly Curved 3D Witness (`quadIndex 1 10` on `B_1 ⊂ ℝ³`) -/

/-- Exact lower bound and strict positivity of `riemVol3D` for `quadIndex c₀ c₁` on `B_R ⊂ ℝ³`. -/
theorem quadIndex_riemVol3D_ge_and_pos {c₀ c₁ R : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 ≤ c₁) (hR : 0 < R) :
    (4 / 3) * π * R ^ 3 * c₀ ^ 3 ≤
      riemVol3D (fun z : EuclideanSpace ℝ (Fin 3) => quadIndex c₀ c₁ ‖z‖ ^ 2) R ∧
    0 < riemVol3D (fun z : EuclideanSpace ℝ (Fin 3) => quadIndex c₀ c₁ ‖z‖ ^ 2) R := by
  let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 R
  have hcont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 3) =>
      (√(quadIndex c₀ c₁ ‖z‖ ^ 2)) ^ 3) B := by
    have hq : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 3) => quadIndex c₀ c₁ ‖z‖ ^ 2) B := by
      unfold quadIndex; fun_prop
    exact (Real.continuous_sqrt.comp_continuousOn hq).pow 3
  have hint : IntegrableOn (fun z : EuclideanSpace ℝ (Fin 3) =>
      (√(quadIndex c₀ c₁ ‖z‖ ^ 2)) ^ 3) B volume :=
    hcont.integrableOn_compact (isCompact_closedBall 0 R)
  have hint_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) => c₀ ^ 3) B volume :=
    continuousOn_const.integrableOn_compact (isCompact_closedBall 0 R)
  have hle : ∫ _ in B, c₀ ^ 3 ≤
      ∫ z in B, (√(quadIndex c₀ c₁ ‖z‖ ^ 2)) ^ 3 := by
    refine setIntegral_mono_on hint_c hint Metric.isClosed_closedBall.measurableSet fun z _ => ?_
    have hq_ge : c₀ ≤ quadIndex c₀ c₁ ‖z‖ := by
      dsimp only [quadIndex]; nlinarith [sq_nonneg ‖z‖]
    have hq_nn : 0 ≤ quadIndex c₀ c₁ ‖z‖ := hc₀.le.trans hq_ge
    rw [Real.sqrt_sq hq_nn]
    exact pow_le_pow_left₀ hc₀.le hq_ge 3
  have hconst_int : ∫ _ in B, c₀ ^ 3 = (4 / 3) * π * R ^ 3 * c₀ ^ 3 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def,
      volume_closedBall_3D 0 hR.le, ENNReal.toReal_ofReal (by positivity)]
  have hlb : (4 / 3) * π * R ^ 3 * c₀ ^ 3 ≤
      riemVol3D (fun z : EuclideanSpace ℝ (Fin 3) => quadIndex c₀ c₁ ‖z‖ ^ 2) R := by
    simpa [riemVol3D, B, hconst_int] using hle
  exact ⟨hlb, lt_of_lt_of_le (by positivity) hlb⟩

/-- Concrete strongly curved 3D unit-coball volume identity and strict positivity on
`quadIndex 1 10` (`n(r) = 1 + 10 r²` on `B_1 ⊂ ℝ³`). -/
theorem quadIndex_unitCoball_volume_3D :
    let lam₀ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => quadIndex 1 10 ‖z‖ ^ 2
    volume (unitCoball lam₀ 1) = ENNReal.ofReal ((4 / 3) * π * riemVol3D lam₀ 1) ∧
    (4 / 3) * π ≤ riemVol3D lam₀ 1 := by
  intro lam₀
  have hcont : ContinuousOn lam₀ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    dsimp only [lam₀, quadIndex]; fun_prop
  have hpos := (quadIndex_riemVol3D_ge_and_pos (c₀ := 1) (c₁ := 10) (R := 1)
    one_pos (by norm_num) one_pos).1
  refine ⟨volume_unitCoball_eq_four_thirds_pi_mul_riemVol3D hcont, ?_⟩
  simpa [lam₀] using hpos

/-- Concrete strongly curved 3D Hamiltonian flow unimodularity (`det(J t) = 1`) for
`quadIndex 1 10` (`n(r) = 1 + 10 r²`) on `B_1 ⊂ ℝ³`, completely discharging `hlam_pos` and
`hlam_d` from `quadIndex_sq_hasFDerivAt`. -/
theorem quadIndex_hamiltonian_flow_det_eq_one_3D
    {q : ℝ → Phase3D} {DX J : ℝ → (Phase3D →L[ℝ] Phase3D)} {a b : ℝ}
    (hab : a ≤ b)
    (hX_d : ∀ t ∈ Icc a b,
      HasFDerivAt
        (conformalHamiltonianVF
          (fun z : EuclideanSpace ℝ (Fin 3) => quadIndex 1 10 ‖z‖ ^ 2)
          (fun z : EuclideanSpace ℝ (Fin 3) => (4 * 10 * quadIndex 1 10 ‖z‖) • z))
        (DX t) (q t))
    (hJ_init : J a = ContinuousLinearMap.id ℝ Phase3D)
    (hJ_ode : ∀ t ∈ Icc a b, HasDerivWithinAt J ((DX t).comp (J t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, LinearMap.det (J t).toLinearMap = 1 := by
  intro t ht
  refine (conformal_hamiltonian_flow_det_eq_one_3D hab
    (fun s _ => by
      have hq : 0 < quadIndex 1 10 ‖(q s).1‖ := by
        dsimp only [quadIndex]; positivity
      exact sq_pos_of_pos hq)
    (fun s _ => by
      convert quadIndex_sq_hasFDerivAt (V := EuclideanSpace ℝ (Fin 3)) 1 10 (q s).1 using 1
      ext d
      simp [innerSL_apply_apply])
    hX_d hJ_init hJ_ode t ht).1

end MathlibExt.Analysis.Scattering.NonRadialConformalLiouvilleSantalo3D
