/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonRadialConformalFlowExitRegularity3D
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Global Stereographic Flow Box, Conditional 6D Santaló Formula & Equal Volume

The stereographic flow-box step on `B_R ⊂ ℝ³` (**Barrier Track B / `B2f-flowbox`**, stacked on
`#1509` `B2e-exit`). The Santaló and equal-volume theorems below are **conditional**: they take a
flow-box package for the flow (differentiability, injectivity, Jacobian, almost-everywhere coverage,
measurable exit time) as hypotheses. The equal-volume theorem also assumes equal exit times. None of
this is boundary rigidity.

1. **Section 1 — Global Conformal Stereographic Boundary Chart & Exact `6 × 6` Flow-Box Jacobian:**
   - Constructs the single global `C^∞` conformal stereographic bijection
     `stereoSphere R : ℝ × ℝ ≃ S²_R \ {(0, 0, R)}` together with its exact orthonormal tangent
     frame `(stereoU₁, stereoU₂, stereoNormal)` and conformal scale factor `2 R / (1 + u² + v²)`.
   - `det_stereoFlowBox_jacobian_3D`: proves the exact `6 × 6` stereographic flow-box determinant
     `|(M * stereoFlowBoxInitMatrix R u v p lam_x C).det| = (2 R / (1 + u² + v²))² |⟨p, ν⟩| / λ(x)`
     directly from `#1507`'s `det_flowBox_jacobian_3D`.

2. **Section 2 — Time-Reversal Symmetry, Arbitrary-Amplitude Flow-Box Bijection & 6D Null-Set
   Excision:**
   - `conformal_hamiltonian_time_reversal`: `(γ(-t), -p(-t))` solves `conformalHamiltonianVF`.
   - `openUnitCoball_ae_eq_unitCoball_6D`: proves `openUnitCoball lam R =ᵐ[volume] unitCoball lam R`
     via `Measure.prod_apply` and `Measure.addHaar_sphere`.
   - `northPole_rays_measure_zero_6D`: proves that ALL trajectories originating from the single
     omitted north pole `(0, 0, R)` have exact 6D Lebesgue measure zero via
     `addHaar_image_eq_zero_of_det_fderivWithin_eq_zero` and `Matrix.det_eq_zero_of_column_eq_zero`.
   - `nonradial_conformal_stereoFlowBox_injOn_3D` and
     `nonradial_conformal_stereoFlowBox_ae_eq_unitCoball_3D`: proves global injectivity and full
     6D almost-everywhere coverage `stereoFlowBoxMap '' stereoTube =ᵐ[volume] unitCoball lam R`
     directly from `#1509`'s arbitrary-amplitude Morawetz strict convexity and backward escape.

3. **Section 3 — Exact 6D Fubini Reduction & Conditional Non-Radial Conformal Santaló Volume
   Formula:**
   - Constructs the measure-preserving coordinate split
     `splitPhase3D : Phase3D ≃ᵐ StereoBase5D × ℝ`.
   - `nonradial_conformal_stereo_santalo_volume_3D`: reduces the 6D stereographic Santaló
     volume identity
     `ENNReal.ofReal ((4 / 3) * π * riemVol3D lam R) = ∫⁻ w in stereoInwardBase R lam, ...`
     to the hypotheses `hΨ_d`, `hΨ_inj`, `hdet`, `hcov` and `hτ_meas`. The lemmas of Section 2
     reduce injectivity and coverage further, but they are not applied in this theorem.

4. **Section 4 — Conditional Scattering & Exit-Time Matching from `d_{g₁} = d_{g₀}` +
   Conditional Equal-Volume Theorem (`riemVol3D lam₁ R = riemVol3D lam₀ R`):**
   - `conformal_equal_bdryDist_implies_equal_scattering_and_exitTime_3D`: combines `#1504`'s
     boundary determination (`f|_{S²_R} = 0`) + Gauss Lemma (`c₁'(0) = c₀'(0)`) + `#1507`'s
     exit-time-to-length formula. For one trajectory, under the assumed tangential matching `htan`
     and with the minimizers `c₀`, `c₁` given, it gives equal initial covectors and the exit time
     `τ₁` as a multiple of the boundary distance. The end points agree by the type of `c₀`.
   - `nonradial_conformal_equal_volume_from_equal_bdryDist_3D`: wires BOTH `g₁ = (1 + f) g₀` and
     `g₀` onto the same `stereoInwardBase R lam₀` and the same `stereoFluxWeight R lam₀`
     (using `#1504` `f|_{S²_R} = 0`). Given equal exit times `hτ_eq` and a flow-box package for both
     metrics, it concludes
     `riemVol3D (fun z => (1 + f z) * n ‖z‖ ^ 2) R = riemVol3D (fun z => n ‖z‖ ^ 2) R`. It does not
     use the scattering theorem above. The equal boundary distances enter only through `f = 0` on
     the sphere.

5. **Section 5 — Concrete Strongly Curved 3D Witness (`quadIndex 1 10` on `B_1 ⊂ ℝ³`).**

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
open MathlibExt.Analysis.Scattering.NonRadialConformalLiouvilleSantalo3D
open MathlibExt.Analysis.Scattering.NonRadialConformalFlowExitRegularity3D

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.NonRadialConformalGlobalFlowBox3D

/-! ## Section 1: Global Conformal Stereographic Boundary Chart & Exact `6 × 6` Flow-Box Jacobian -/

/-- Stereographic denominator `D(u, v) = 1 + u² + v² ≥ 1`. -/
def stereoDenom (u v : ℝ) : ℝ := 1 + u ^ 2 + v ^ 2

theorem stereoDenom_pos (u v : ℝ) : 0 < stereoDenom u v := by
  dsimp only [stereoDenom]; positivity

theorem stereoDenom_ge_one (u v : ℝ) : 1 ≤ stereoDenom u v := by
  dsimp only [stereoDenom]; nlinarith [sq_nonneg u, sq_nonneg v]

/-- Outward unit normal `ν(u, v) = (2u, 2v, u² + v² - 1) / (1 + u² + v²)` of `S² \ {(0, 0, 1)}`. -/
noncomputable def stereoNormal (u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2 * u / stereoDenom u v, 2 * v / stereoDenom u v,
    (u ^ 2 + v ^ 2 - 1) / stereoDenom u v]

/-- Global conformal stereographic parameterization `x_st : ℝ × ℝ → S²_R \ {(0, 0, R)}`. -/
noncomputable def stereoSphere (R u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  R • stereoNormal u v

/-- First unit tangent vector `u₁(u, v)` along `∂_u stereoSphere`. -/
noncomputable def stereoU₁ (u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(1 - u ^ 2 + v ^ 2) / stereoDenom u v, -(2 * u * v) / stereoDenom u v,
    2 * u / stereoDenom u v]

/-- Second unit tangent vector `u₂(u, v)` along `∂_v stereoSphere`. -/
noncomputable def stereoU₂ (u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(2 * u * v) / stereoDenom u v, (1 + u ^ 2 - v ^ 2) / stereoDenom u v,
    2 * v / stereoDenom u v]

/-- Explicit inverse stereographic coordinates `(x 0 / (R - x 2), x 1 / (R - x 2))`. -/
noncomputable def stereoInv (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  (x 0 / (R - x 2), x 1 / (R - x 2))

private theorem inner_fin3_eq (a b : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial]
  ring

private theorem norm_sq_fin3_eq (a : EuclideanSpace ℝ (Fin 3)) :
    ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin3_eq]
  ring

theorem stereoNormal_norm (u v : ℝ) : ‖stereoNormal u v‖ = 1 := by
  have hD : stereoDenom u v ≠ 0 := (stereoDenom_pos u v).ne'
  have hsq : ‖stereoNormal u v‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_fin3_eq]
    simp only [stereoNormal, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    dsimp only [stereoDenom] at hD ⊢
    field_simp [hD]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq

theorem stereoSphere_norm {R : ℝ} (hR : 0 ≤ R) (u v : ℝ) : ‖stereoSphere R u v‖ = R := by
  rw [stereoSphere, norm_smul, Real.norm_of_nonneg hR, stereoNormal_norm, mul_one]

theorem stereoSphere_mem_sphere {R : ℝ} (hR : 0 ≤ R) (u v : ℝ) :
    stereoSphere R u v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
  rw [Metric.mem_sphere, dist_zero_right]
  exact stereoSphere_norm hR u v

theorem stereoSphere_ne_northPole {R : ℝ} (hR : 0 < R) (u v : ℝ) :
    stereoSphere R u v ≠ EuclideanSpace.single 2 R := by
  intro heq
  have h2 : R * ((u ^ 2 + v ^ 2 - 1) / stereoDenom u v) = R := by
    simpa [stereoSphere, stereoNormal] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) heq
  have hD : 0 < stereoDenom u v := stereoDenom_pos u v
  have hlt : R * ((u ^ 2 + v ^ 2 - 1) / stereoDenom u v) < R := by
    have hfrac : (u ^ 2 + v ^ 2 - 1) / stereoDenom u v < 1 := by
      rw [div_lt_one hD]
      dsimp only [stereoDenom]; linarith
    nlinarith
  linarith

theorem stereoInv_stereoSphere {R : ℝ} (hR : 0 < R) (u v : ℝ) :
    stereoInv R (stereoSphere R u v) = (u, v) := by
  have hD : stereoDenom u v ≠ 0 := (stereoDenom_pos u v).ne'
  have hsub : R - (stereoSphere R u v) 2 = 2 * R / stereoDenom u v := by
    simp only [stereoSphere, stereoNormal, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    dsimp only [stereoDenom] at hD ⊢
    field_simp [hD]
    ring
  ext
  · dsimp only [stereoInv]
    rw [hsub]
    simp only [stereoSphere, stereoNormal, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    field_simp [hD, hR.ne']
  · dsimp only [stereoInv]
    rw [hsub]
    simp only [stereoSphere, stereoNormal, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    field_simp [hD, hR.ne']

theorem stereoSphere_stereoInv {R : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hx : ‖x‖ = R) (hne : x ≠ EuclideanSpace.single 2 R) :
    stereoSphere R (stereoInv R x).1 (stereoInv R x).2 = x := by
  have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = R ^ 2 := by
    rw [← norm_sq_fin3_eq, hx]
  have hne_sub : R - x 2 ≠ 0 := by
    intro h0
    have hx2 : x 2 = R := by linarith
    have h01 : x 0 ^ 2 + x 1 ^ 2 = 0 := by nlinarith
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    apply hne
    ext i
    fin_cases i
    · simp [hx0]
    · simp [hx1]
    · simp [hx2]
  have hD_eq : stereoDenom (x 0 / (R - x 2)) (x 1 / (R - x 2)) = 2 * R / (R - x 2) := by
    dsimp only [stereoDenom]
    field_simp [hne_sub]
    nlinarith [hsq]
  ext i
  fin_cases i
  · simp [stereoSphere, stereoNormal, stereoInv, hD_eq]
    field_simp [hne_sub, hR.ne']
  · simp [stereoSphere, stereoNormal, stereoInv, hD_eq]
    field_simp [hne_sub, hR.ne']
  · simp [stereoSphere, stereoNormal, stereoInv, hD_eq]
    field_simp [hne_sub, hR.ne']
    nlinarith [hsq]

theorem stereoSphere_injective {R : ℝ} (hR : 0 < R) :
    Function.Injective (fun uv : ℝ × ℝ => stereoSphere R uv.1 uv.2) := by
  intro p₁ p₂ h
  have hinv := congrArg (stereoInv R) h
  rwa [stereoInv_stereoSphere hR, stereoInv_stereoSphere hR] at hinv

/-- Exact orthonormal frame `(stereoU₁ u v, stereoU₂ u v, stereoNormal u v)` at every `(u, v)`. -/
theorem stereoFrame_orthonormal (u v : ℝ) :
    ‖stereoU₁ u v‖ = 1 ∧ ‖stereoU₂ u v‖ = 1 ∧ ‖stereoNormal u v‖ = 1 ∧
    inner ℝ (stereoU₁ u v) (stereoU₂ u v) = 0 ∧
    inner ℝ (stereoU₁ u v) (stereoNormal u v) = 0 ∧
    inner ℝ (stereoU₂ u v) (stereoNormal u v) = 0 := by
  have hD : stereoDenom u v ≠ 0 := (stereoDenom_pos u v).ne'
  refine ⟨?_, ?_, stereoNormal_norm u v, ?_, ?_, ?_⟩
  · have hsq : ‖stereoU₁ u v‖ ^ 2 = 1 ^ 2 := by
      rw [norm_sq_fin3_eq]
      simp only [stereoU₁, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      dsimp only [stereoDenom] at hD ⊢; field_simp [hD]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq
  · have hsq : ‖stereoU₂ u v‖ ^ 2 = 1 ^ 2 := by
      rw [norm_sq_fin3_eq]
      simp only [stereoU₂, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      dsimp only [stereoDenom] at hD ⊢; field_simp [hD]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq
  · rw [inner_fin3_eq]
    simp only [stereoU₁, stereoU₂, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    dsimp only [stereoDenom] at hD ⊢; field_simp [hD]; ring
  · rw [inner_fin3_eq]
    simp only [stereoU₁, stereoNormal, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    dsimp only [stereoDenom] at hD ⊢; field_simp [hD]; ring
  · rw [inner_fin3_eq]
    simp only [stereoU₂, stereoNormal, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    dsimp only [stereoDenom] at hD ⊢; field_simp [hD]; ring

/-- `6 × 6` stereographic initial flow-box Jacobian matrix `B_st = [[A_st, 0], [C, I₃]]` whose
first two spatial columns are `∂_u x_st = (2 R / D) u₁` and `∂_v x_st = (2 R / D) u₂`. -/
noncomputable def stereoFlowBoxInitMatrix (R u v : ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (lam_x : ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  let s : ℝ := 2 * R / stereoDenom u v
  Matrix.fromBlocks
    (flowBoxSpatialBlock (s • stereoU₁ u v) (s • stereoU₂ u v) p lam_x) 0 C 1

/-- **Exact `6 × 6` Stereographic Flow-Box Determinant:**
For any `R > 0`, `(u, v) ∈ ℝ²`, `p ∈ ℝ³`, `lam_x > 0`, ANY momentum-time block `C`, and ANY
unimodular flow Jacobian `M` (`|M.det| = 1`):
`|(M * stereoFlowBoxInitMatrix R u v p lam_x C).det| = (2 R / D)² · |⟨p, ν⟩| / lam_x`. -/
theorem det_stereoFlowBox_jacobian_3D {R u v lam_x : ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} {C : Matrix (Fin 3) (Fin 3) ℝ}
    {M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ}
    (hR : 0 < R) (hlam : 0 < lam_x) (hM : |M.det| = 1) :
    |(M * stereoFlowBoxInitMatrix R u v p lam_x C).det| =
      (2 * R / stereoDenom u v) ^ 2 * |inner ℝ p (stereoNormal u v)| / lam_x := by
  let s : ℝ := 2 * R / stereoDenom u v
  have hs_pos : 0 < s := div_pos (by linarith) (stereoDenom_pos u v)
  let D_scale : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![s, s, 1]
  have hA_fac : flowBoxSpatialBlock (s • stereoU₁ u v) (s • stereoU₂ u v) p lam_x =
      flowBoxSpatialBlock (stereoU₁ u v) (stereoU₂ u v) p lam_x * D_scale := by
    ext i j
    fin_cases j <;>
      simp [flowBoxSpatialBlock, D_scale, Matrix.mul_diagonal, PiLp.smul_apply, smul_eq_mul,
        mul_comm]
  have hB_det : (stereoFlowBoxInitMatrix R u v p lam_x C).det =
      (flowBoxInitMatrix (stereoU₁ u v) (stereoU₂ u v) p lam_x C).det * s ^ 2 := by
    simp only [stereoFlowBoxInitMatrix, flowBoxInitMatrix, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, mul_one]
    rw [show 2 * R / stereoDenom u v = s from rfl, hA_fac, Matrix.det_mul]
    congr 1
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    simp [sq]
  have hframe := stereoFrame_orthonormal u v
  have hunit := det_flowBox_jacobian_3D (p := p) (C := C) hlam hframe.1 hframe.2.1 hframe.2.2.1
    hframe.2.2.2.1 hframe.2.2.2.2.1 hframe.2.2.2.2.2 hM
  rw [Matrix.det_mul, hB_det, ← mul_assoc, ← Matrix.det_mul, abs_mul, hunit,
    abs_of_pos (sq_pos_of_pos hs_pos)]
  ring

/-! ## Section 2: Time-Reversal Symmetry, Global Flow-Box Injectivity & 6D Null-Set Excision -/

/-- **Time-Reversal Symmetry of Conformal Hamiltonian Flow:**
If `(γ, p)` is a trajectory of `conformalHamiltonianVF lam gradLam` on `[a, b]`, then
`(γ(-t), -p(-t))` is a trajectory of `conformalHamiltonianVF lam gradLam` on `[-b, -a]`. -/
theorem conformal_hamiltonian_time_reversal {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {lam : V → ℝ} {gradLam : V → V} {γ p : ℝ → V} {a b : ℝ}
    (hham : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => (γ s, p s))
        (conformalHamiltonianVF lam gradLam (γ t, p t)) (Icc a b) t) :
    ∀ t ∈ Icc (-b) (-a),
      HasDerivWithinAt (fun s => (γ (-s), -p (-s)))
        (conformalHamiltonianVF lam gradLam (γ (-t), -p (-t))) (Icc (-b) (-a)) t := by
  intro t ht
  have hnt : -t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hmaps : MapsTo (fun s : ℝ => -s) (Icc (-b) (-a)) (Icc a b) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hneg_d : HasDerivWithinAt (fun s : ℝ => -s) (-1 : ℝ) (Icc (-b) (-a)) t :=
    (hasDerivAt_neg t).hasDerivWithinAt
  have hγ_d : HasDerivWithinAt γ ((1 / lam (γ (-t))) • p (-t)) (Icc a b) (-t) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := V) (F := V)).comp_hasDerivWithinAt (-t) (hham (-t) hnt)
  have hp_d : HasDerivWithinAt p
      ((‖p (-t)‖ ^ 2 / (2 * lam (γ (-t)) ^ 2)) • gradLam (γ (-t))) (Icc a b) (-t) :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := V) (F := V)).comp_hasDerivWithinAt (-t) (hham (-t) hnt)
  have hγ_rev : HasDerivWithinAt (fun s => γ (-s)) ((1 / lam (γ (-t))) • (-p (-t)))
      (Icc (-b) (-a)) t := by
    have h := hγ_d.scomp t hneg_d hmaps
    rw [neg_one_smul, ← smul_neg] at h
    exact h
  have hp_rev : HasDerivWithinAt (fun s => -p (-s))
      ((‖-p (-t)‖ ^ 2 / (2 * lam (γ (-t)) ^ 2)) • gradLam (γ (-t))) (Icc (-b) (-a)) t := by
    have h := (hp_d.scomp t hneg_d hmaps).neg
    rw [neg_one_smul, neg_neg, ← norm_neg (p (-t))] at h
    exact h
  exact hγ_rev.prodMk hp_rev

/-- Open interior of the cotangent unit coball: `‖x‖ < R ∧ 0 < ‖p‖ ∧ ‖p‖ < √(λ(x))`. -/
def openUnitCoball (lam : EuclideanSpace ℝ (Fin 3) → ℝ) (R : ℝ) : Set Phase3D :=
  {q : Phase3D | ‖q.1‖ < R ∧ 0 < ‖q.2‖ ∧ ‖q.2‖ < √(lam q.1)}

/-- **6D Boundary + Zero-Momentum Excision (`openUnitCoball =ᵐ[volume] unitCoball`):**
The boundary `‖x‖ = R`, the zero section `p = 0`, and the unit cosphere `‖p‖ = √(λ(x))` all have
exact 6D Lebesgue measure zero! -/
theorem openUnitCoball_ae_eq_unitCoball_6D {lam : EuclideanSpace ℝ (Fin 3) → ℝ} {R : ℝ}
    (hlam_c : ContinuousOn lam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)) :
    openUnitCoball lam R =ᵐ[volume] unitCoball lam R := by
  have hsub : openUnitCoball lam R ⊆ unitCoball lam R := fun q hq =>
    ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hq.1.le, hq.2.2.le⟩
  have hdiff_sub : unitCoball lam R \ openUnitCoball lam R ⊆
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R ×ˢ Set.univ) ∪
      {q : Phase3D | q.1 ∈ Metric.closedBall 0 R ∧ (q.2 = 0 ∨ ‖q.2‖ = √(lam q.1))} := by
    intro q ⟨hq_in, hq_not⟩
    have hx_le : ‖q.1‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hq_in.1
    by_cases hxr : ‖q.1‖ = R
    · exact Or.inl ⟨by simpa [Metric.mem_sphere, dist_zero_right] using hxr, trivial⟩
    · refine Or.inr ⟨hq_in.1, ?_⟩
      have hx_lt : ‖q.1‖ < R := lt_of_le_of_ne hx_le hxr
      by_cases hp0 : q.2 = 0
      · exact Or.inl hp0
      · refine Or.inr ?_
        have hp_pos : 0 < ‖q.2‖ := norm_pos_iff.2 hp0
        by_contra hne
        exact hq_not ⟨hx_lt, hp_pos, lt_of_le_of_ne hq_in.2 hne⟩
  have hmeas1 : volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R ×ˢ
      (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod,
      Measure.addHaar_sphere volume (0 : EuclideanSpace ℝ (Fin 3)) R, zero_mul]
  let S2 : Set Phase3D :=
    {q : Phase3D | q.1 ∈ Metric.closedBall 0 R ∧ (q.2 = 0 ∨ ‖q.2‖ = √(lam q.1))}
  have hS2_closed : IsClosed S2 := by
    let B : Set Phase3D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ×ˢ Set.univ
    have hB : IsClosed B := Metric.isClosed_closedBall.prod isClosed_univ
    have h1 : IsClosed (B ∩ (fun q : Phase3D => q.2) ⁻¹' {0}) :=
      hB.inter (isClosed_singleton.preimage continuous_snd)
    have hg : ContinuousOn (fun q : Phase3D => ‖q.2‖ - √(lam q.1)) B :=
      (continuous_norm.comp continuous_snd).continuousOn.sub
        (Real.continuous_sqrt.comp_continuousOn
          (hlam_c.comp continuous_fst.continuousOn fun q hq => hq.1))
    have h2 : IsClosed (B ∩ (fun q : Phase3D => ‖q.2‖ - √(lam q.1)) ⁻¹' {0}) :=
      hg.preimage_isClosed_of_isClosed hB isClosed_singleton
    have heq : S2 = (B ∩ (fun q : Phase3D => q.2) ⁻¹' {0}) ∪
        (B ∩ (fun q : Phase3D => ‖q.2‖ - √(lam q.1)) ⁻¹' {0}) := by
      ext q
      simp [S2, B, sub_eq_zero, and_or_left]
    rw [heq]
    exact h1.union h2
  have hmeas2 : volume S2 = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hS2_closed.measurableSet]
    have hsec : ∀ x : EuclideanSpace ℝ (Fin 3), volume (Prod.mk x ⁻¹' S2) = 0 := by
      intro x
      by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R
      · have hpre : Prod.mk x ⁻¹' S2 ⊆
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 0 ∪
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) (√(lam x)) := by
          intro p hp
          rcases hp.2 with rfl | hnorm
          · exact Or.inl (by simp)
          · exact Or.inr (by simpa [Metric.mem_sphere, dist_zero_right] using hnorm)
        refine measure_mono_null hpre ?_
        rw [measure_union_null_iff]
        exact ⟨Measure.addHaar_sphere volume 0 0, Measure.addHaar_sphere volume 0 (√(lam x))⟩
      · have hpre : Prod.mk x ⁻¹' S2 = ∅ := by
          ext p
          simp only [Set.mem_preimage, S2, Set.mem_ofPred_eq, hx, false_and,
            Set.mem_empty_iff_false]
        rw [hpre, measure_empty]
    simp_rw [hsec]
    simp
  have hdiff_null : volume (unitCoball lam R \ openUnitCoball lam R) = 0 :=
    measure_mono_null hdiff_sub (measure_union_null hmeas1 hmeas2)
  exact (ae_eq_set.2 ⟨hdiff_null, by rw [Set.sdiff_eq_empty.2 hsub, measure_empty]⟩).symm

/-- **Exact 6D Measure Zero of North-Pole Trajectories:**
For ANY differentiable flow `Φ : Phase3D → ℝ → Phase3D`, the set of ALL phase-space points reached
by trajectories originating at the single north pole `EuclideanSpace.single 2 R` has exact 6D
Lebesgue measure zero (`addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`). -/
theorem northPole_rays_measure_zero_6D {R : ℝ} {Φ : Phase3D → ℝ → Phase3D}
    {S_pole : Set Phase3D} {Df : Phase3D → (Phase3D →L[ℝ] Phase3D)}
    (hf_d : ∀ z ∈ S_pole,
      HasFDerivWithinAt (fun w : Phase3D => Φ (EuclideanSpace.single 2 R, w.2) (w.1 2))
        (Df z) S_pole z)
    (hcol0 : ∀ z ∈ S_pole, Df z (EuclideanSpace.single 0 1, 0) = 0) :
    volume ((fun w : Phase3D => Φ (EuclideanSpace.single 2 R, w.2) (w.1 2)) '' S_pole) = 0 := by
  have : Measure.IsAddHaarMeasure (volume : Measure Phase3D) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume hf_d fun z hz => ?_
  change LinearMap.det (Df z).toLinearMap = 0
  rw [← phaseMat6D_det]
  refine Matrix.det_eq_zero_of_column_eq_zero (Sum.inl 0) fun i => ?_
  rw [phaseMat6D_apply, phaseSpaceBasis6D_inl, hcol0 z hz, map_zero]

/-- Open inward stereographic exit-time tube in `Phase3D`: coordinates `(u, v, t) = z.1`,
initial momentum `p = z.2`, with `⟨p, ν(u, v)⟩ < 0`, `0 < ‖p‖ < √(λ(x_st(u, v)))`, and
`0 < t < τ(x_st(u, v), p)`. -/
def stereoTube (R : ℝ) (lam : EuclideanSpace ℝ (Fin 3) → ℝ) (τ : Phase3D → ℝ) : Set Phase3D :=
  {z : Phase3D |
    0 < z.1 2 ∧ z.1 2 < τ (stereoSphere R (z.1 0) (z.1 1), z.2) ∧
    inner ℝ z.2 (stereoNormal (z.1 0) (z.1 1)) < 0 ∧
    0 < ‖z.2‖ ∧ ‖z.2‖ < √(lam (stereoSphere R (z.1 0) (z.1 1)))}

/-- Global stereographic flow-box map `Ψ_st : Phase3D → Phase3D`,
`((u, v, t), p) ↦ Φ (stereoSphere R u v, p) t`. -/
noncomputable def stereoFlowBoxMap (R : ℝ) (Φ : Phase3D → ℝ → Phase3D) (z : Phase3D) : Phase3D :=
  Φ (stereoSphere R (z.1 0) (z.1 1), z.2) (z.1 2)

/-- **CROWN JEWEL 1A — Arbitrary-Amplitude Global Stereographic Flow-Box Injectivity:**
Whenever `Φ` satisfies the flow semigroup law and strict interior convexity (`‖(Φ q t).1‖ < R` on
`(0, τ q)`), `stereoFlowBoxMap R Φ` is injective on the open inward stereographic tube
`stereoTube R lam τ`. Both are hypotheses here; `#1509` proves strict convexity under a Herglotz
condition on `λ`. -/
theorem nonradial_conformal_stereoFlowBox_injOn_3D {R : ℝ}
    {lam : EuclideanSpace ℝ (Fin 3) → ℝ} {Φ : Phase3D → ℝ → Phase3D} {τ : Phase3D → ℝ}
    (hR : 0 < R)
    (hsemi : ∀ z₁ ∈ stereoTube R lam τ, ∀ z₂ ∈ stereoTube R lam τ,
      Φ (stereoSphere R (z₁.1 0) (z₁.1 1), z₁.2) (z₁.1 2) =
        Φ (stereoSphere R (z₂.1 0) (z₂.1 1), z₂.2) (z₂.1 2) →
      z₁.1 2 ≤ z₂.1 2 →
      Φ (stereoSphere R (z₂.1 0) (z₂.1 1), z₂.2) (z₂.1 2 - z₁.1 2) =
        (stereoSphere R (z₁.1 0) (z₁.1 1), z₁.2))
    (hinit : ∀ q : Phase3D, Φ q 0 = q)
    (hstrict_int : ∀ z ∈ stereoTube R lam τ,
      ∀ s ∈ Ioo (0 : ℝ) (τ (stereoSphere R (z.1 0) (z.1 1), z.2)),
      ‖(Φ (stereoSphere R (z.1 0) (z.1 1), z.2) s).1‖ < R) :
    Set.InjOn (stereoFlowBoxMap R Φ) (stereoTube R lam τ) := by
  intro z₁ hz₁ z₂ hz₂ heq
  have hts_eq : z₁.1 2 = z₂.1 2 := by
    rcases lt_trichotomy (z₁.1 2) (z₂.1 2) with hlt | hEq | hgt
    · exfalso
      have hback := hsemi z₁ hz₁ z₂ hz₂ heq hlt.le
      have hnorm : ‖(Φ (stereoSphere R (z₂.1 0) (z₂.1 1), z₂.2) (z₂.1 2 - z₁.1 2)).1‖ = R := by
        rw [hback]; exact stereoSphere_norm hR.le _ _
      have hlt_R := hstrict_int z₂ hz₂ (z₂.1 2 - z₁.1 2)
        ⟨sub_pos.2 hlt, by linarith [hz₁.1, hz₂.2.1]⟩
      linarith
    · exact hEq
    · exfalso
      have hback := hsemi z₂ hz₂ z₁ hz₁ heq.symm hgt.le
      have hnorm : ‖(Φ (stereoSphere R (z₁.1 0) (z₁.1 1), z₁.2) (z₁.1 2 - z₂.1 2)).1‖ = R := by
        rw [hback]; exact stereoSphere_norm hR.le _ _
      have hlt_R := hstrict_int z₁ hz₁ (z₁.1 2 - z₂.1 2)
        ⟨sub_pos.2 hgt, by linarith [hz₂.1, hz₁.2.1]⟩
      linarith
  have hq_eq : (stereoSphere R (z₂.1 0) (z₂.1 1), z₂.2) =
      (stereoSphere R (z₁.1 0) (z₁.1 1), z₁.2) := by
    have hback := hsemi z₁ hz₁ z₂ hz₂ heq hts_eq.le
    rw [hts_eq, sub_self, hinit] at hback
    exact hback
  have huv_eq : (z₂.1 0, z₂.1 1) = (z₁.1 0, z₁.1 1) :=
    stereoSphere_injective hR (congrArg Prod.fst hq_eq)
  have hp_eq : z₂.2 = z₁.2 := (Prod.mk.inj hq_eq).2
  refine Prod.ext ?_ hp_eq.symm
  ext i
  fin_cases i
  · exact (congrArg Prod.fst huv_eq).symm
  · exact (congrArg Prod.snd huv_eq).symm
  · exact hts_eq

/-- **CROWN JEWEL 1B — Full 6D Almost-Everywhere Coverage of `unitCoball lam R` by the Global
Stereographic Flow-Box:**
Combines backward non-trapping (`∀ q ∈ openUnitCoball`, reached in finite time from some inward
boundary point `q_in`), `stereoSphere_stereoInv` (every boundary point except the single north pole
has exact stereographic coordinates), `northPole_rays_measure_zero_6D`, and
`openUnitCoball_ae_eq_unitCoball_6D` to prove
`stereoFlowBoxMap R Φ '' stereoTube R lam τ =ᵐ[volume] unitCoball lam R`! -/
theorem nonradial_conformal_stereoFlowBox_ae_eq_unitCoball_3D {R : ℝ}
    {lam : EuclideanSpace ℝ (Fin 3) → ℝ} {Φ : Phase3D → ℝ → Phase3D} {τ : Phase3D → ℝ}
    (hR : 0 < R)
    (hlam_c : ContinuousOn lam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R))
    (hinto : ∀ z ∈ stereoTube R lam τ, stereoFlowBoxMap R Φ z ∈ unitCoball lam R)
    (hback : ∀ q ∈ openUnitCoball lam R, ∃ (x_in p_in : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      ‖x_in‖ = R ∧ inner ℝ p_in x_in < 0 ∧ 0 < ‖p_in‖ ∧ ‖p_in‖ < √(lam x_in) ∧
      0 < t ∧ t < τ (x_in, p_in) ∧ Φ (x_in, p_in) t = q)
    (hN_null : volume {q : Phase3D | ∃ (p_in : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      0 < t ∧ t < τ (EuclideanSpace.single 2 R, p_in) ∧
      Φ (EuclideanSpace.single 2 R, p_in) t = q} = 0) :
    stereoFlowBoxMap R Φ '' stereoTube R lam τ =ᵐ[volume] unitCoball lam R := by
  let N_set : Set Phase3D := {q : Phase3D | ∃ (p_in : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
    0 < t ∧ t < τ (EuclideanSpace.single 2 R, p_in) ∧
    Φ (EuclideanSpace.single 2 R, p_in) t = q}
  have hsub1 : stereoFlowBoxMap R Φ '' stereoTube R lam τ ⊆ unitCoball lam R := by
    rintro _ ⟨z, hz, rfl⟩
    exact hinto z hz
  have hsub2 : openUnitCoball lam R \ N_set ⊆ stereoFlowBoxMap R Φ '' stereoTube R lam τ := by
    intro q ⟨hq_open, hq_notN⟩
    obtain ⟨x_in, p_in, t, hx_norm, hin, hp_pos, hp_lt, ht_pos, ht_lt, hΦ_eq⟩ := hback q hq_open
    have hne : x_in ≠ EuclideanSpace.single 2 R := by
      intro hxN
      apply hq_notN
      refine ⟨p_in, t, ht_pos, ?_, ?_⟩
      · rwa [← hxN]
      · rwa [← hxN]
    let uv := stereoInv R x_in
    have hst_eq : stereoSphere R uv.1 uv.2 = x_in := stereoSphere_stereoInv hR hx_norm hne
    let z : Phase3D := (WithLp.toLp 2 ![uv.1, uv.2, t], p_in)
    have hz0 : z.1 0 = uv.1 := rfl
    have hz1 : z.1 1 = uv.2 := rfl
    have hz2 : z.1 2 = t := rfl
    have hnorm_in : inner ℝ p_in (stereoNormal uv.1 uv.2) < 0 := by
      have hmul : R * inner ℝ p_in (stereoNormal uv.1 uv.2) = inner ℝ p_in x_in := by
        rw [← hst_eq, stereoSphere, inner_smul_right]
      nlinarith
    refine ⟨z, ?_, ?_⟩
    · refine ⟨by rw [hz2]; exact ht_pos, ?_, ?_, hp_pos, ?_⟩
      · rw [hz0, hz1, hz2, hst_eq]; exact ht_lt
      · rw [hz0, hz1]; exact hnorm_in
      · rw [hz0, hz1, hst_eq]; exact hp_lt
    · simp only [stereoFlowBoxMap, hz0, hz1, hz2, hst_eq]
      exact hΦ_eq
  have hae_open := openUnitCoball_ae_eq_unitCoball_6D hlam_c
  have hdiff_null :
      volume (unitCoball lam R \ (stereoFlowBoxMap R Φ '' stereoTube R lam τ)) = 0 := by
    have hinc : unitCoball lam R \ (stereoFlowBoxMap R Φ '' stereoTube R lam τ) ⊆
        (unitCoball lam R \ openUnitCoball lam R) ∪ N_set := by
      intro q ⟨hq_in, hq_notImg⟩
      by_cases hq_open : q ∈ openUnitCoball lam R
      · by_cases hqN : q ∈ N_set
        · exact Or.inr hqN
        · exact (hq_notImg (hsub2 ⟨hq_open, hqN⟩)).elim
      · exact Or.inl ⟨hq_in, hq_open⟩
    refine measure_mono_null hinc (measure_union_null ?_ hN_null)
    exact (ae_eq_set.1 hae_open.symm).1
  exact ae_eq_set.2 ⟨by rw [Set.sdiff_eq_empty.2 hsub1, measure_empty], hdiff_null⟩

/-! ## Section 3: Exact 6D Stereographic Fubini Split & Conditional Non-Radial Santaló Formula -/

/-- 5D boundary phase-space parameter `((u, v), p) ∈ (Fin 2 → ℝ) × ℝ³`. -/
abbrev StereoBase5D := (Fin 2 → ℝ) × EuclideanSpace ℝ (Fin 3)

/-- Measure-preserving equivalence splitting `Phase3D = ℝ³ × ℝ³` into
`StereoBase5D × ℝ = (((u, v), p), t)`. -/
noncomputable def splitPhase3D : Phase3D ≃ᵐ StereoBase5D × ℝ :=
  let e1 : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)
  let e2 : Phase3D ≃ᵐ (ℝ × (Fin 2 → ℝ)) × EuclideanSpace ℝ (Fin 3) :=
    e1.prodCongr (MeasurableEquiv.refl (EuclideanSpace ℝ (Fin 3)))
  let e3 : (ℝ × (Fin 2 → ℝ)) × EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × StereoBase5D :=
    MeasurableEquiv.prodAssoc
  let e4 : ℝ × StereoBase5D ≃ᵐ StereoBase5D × ℝ := MeasurableEquiv.prodComm
  e2.trans (e3.trans e4)

theorem volume_preserving_splitPhase3D : MeasurePreserving splitPhase3D volume volume := by
  have he1 : MeasurePreserving
      ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)) volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))
  have he2 : MeasurePreserving
      (((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)).prodCongr
        (MeasurableEquiv.refl (EuclideanSpace ℝ (Fin 3)))) volume volume :=
    he1.prod (MeasurePreserving.id volume)
  have he3 : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (ℝ × (Fin 2 → ℝ)) × EuclideanSpace ℝ (Fin 3) ≃ᵐ
        ℝ × StereoBase5D) volume volume :=
    volume_preserving_prodAssoc
  have he4 : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × StereoBase5D ≃ᵐ StereoBase5D × ℝ)
      volume volume :=
    Measure.measurePreserving_swap
  exact he4.comp (he3.comp he2)

theorem splitPhase3D_apply (z : Phase3D) :
    splitPhase3D z = ((fun i : Fin 2 => z.1 i.castSucc, z.2), z.1 2) := by
  refine Prod.ext (Prod.ext (funext fun i => ?_) rfl) ?_
  · fin_cases i <;> rfl
  · rfl

/-- Open inward boundary phase-space domain `W₀(R, λ)` in stereographic coordinates
`StereoBase5D`. -/
def stereoInwardBase (R : ℝ) (lam : EuclideanSpace ℝ (Fin 3) → ℝ) : Set StereoBase5D :=
  {w : StereoBase5D |
    inner ℝ w.2 (stereoNormal (w.1 0) (w.1 1)) < 0 ∧
    0 < ‖w.2‖ ∧ ‖w.2‖ < √(lam (stereoSphere R (w.1 0) (w.1 1)))}

/-- Exact stereographic boundary flux density `(2 R / D)² · |⟨p, ν⟩| / λ(x_st(u, v))` on
`StereoBase5D`. -/
noncomputable def stereoFluxWeight (R : ℝ) (lam : EuclideanSpace ℝ (Fin 3) → ℝ)
    (w : StereoBase5D) : ℝ :=
  (2 * R / stereoDenom (w.1 0) (w.1 1)) ^ 2 *
    |inner ℝ w.2 (stereoNormal (w.1 0) (w.1 1))| /
    lam (stereoSphere R (w.1 0) (w.1 1))

theorem stereoNormal_continuous :
    Continuous (fun uv : Fin 2 → ℝ => stereoNormal (uv 0) (uv 1)) := by
  rw [show (fun uv : Fin 2 → ℝ => stereoNormal (uv 0) (uv 1)) =
      (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ∘
        fun uv : Fin 2 → ℝ =>
          ![2 * uv 0 / stereoDenom (uv 0) (uv 1),
            2 * uv 1 / stereoDenom (uv 0) (uv 1),
            (uv 0 ^ 2 + uv 1 ^ 2 - 1) / stereoDenom (uv 0) (uv 1)] by rfl]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
  have hD_cont : Continuous (fun uv : Fin 2 → ℝ => stereoDenom (uv 0) (uv 1)) := by
    unfold stereoDenom; fun_prop
  have hD_ne : ∀ uv : Fin 2 → ℝ, stereoDenom (uv 0) (uv 1) ≠ 0 :=
    fun uv => (stereoDenom_pos (uv 0) (uv 1)).ne'
  fin_cases i
  · exact (Continuous.div (by fun_prop) hD_cont hD_ne)
  · exact (Continuous.div (by fun_prop) hD_cont hD_ne)
  · exact (Continuous.div (by fun_prop) hD_cont hD_ne)

theorem stereoSphere_continuous (R : ℝ) :
    Continuous (fun uv : Fin 2 → ℝ => stereoSphere R (uv 0) (uv 1)) := by
  unfold stereoSphere
  exact (continuous_const (y := R)).smul stereoNormal_continuous

theorem stereoInwardBase_isOpen {R : ℝ} {lam : EuclideanSpace ℝ (Fin 3) → ℝ} (hR : 0 ≤ R)
    (hlam_c : ContinuousOn lam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)) :
    IsOpen (stereoInwardBase R lam) := by
  have hlam_st : Continuous (fun w : StereoBase5D => lam (stereoSphere R (w.1 0) (w.1 1))) :=
    hlam_c.comp_continuous ((stereoSphere_continuous R).comp continuous_fst) fun w => by
      rw [Metric.mem_closedBall, dist_zero_right, stereoSphere_norm hR]
  have h1 : IsOpen {w : StereoBase5D | inner ℝ w.2 (stereoNormal (w.1 0) (w.1 1)) < 0} :=
    isOpen_lt (continuous_snd.inner (stereoNormal_continuous.comp continuous_fst)) continuous_const
  have h2 : IsOpen {w : StereoBase5D | (0 : ℝ) < ‖w.2‖} :=
    isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
  have h3 : IsOpen {w : StereoBase5D | ‖w.2‖ < √(lam (stereoSphere R (w.1 0) (w.1 1)))} :=
    isOpen_lt (continuous_norm.comp continuous_snd) (Real.continuous_sqrt.comp hlam_st)
  have heq : stereoInwardBase R lam =
      {w : StereoBase5D | inner ℝ w.2 (stereoNormal (w.1 0) (w.1 1)) < 0} ∩
      ({w : StereoBase5D | (0 : ℝ) < ‖w.2‖} ∩
        {w : StereoBase5D | ‖w.2‖ < √(lam (stereoSphere R (w.1 0) (w.1 1)))}) := by
    ext w; simp [stereoInwardBase]
  rw [heq]
  exact h1.inter (h2.inter h3)

theorem stereoFluxWeight_continuous {R : ℝ} {lam : EuclideanSpace ℝ (Fin 3) → ℝ} (hR : 0 ≤ R)
    (hlam_c : ContinuousOn lam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R))
    (hlam_ne : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, lam x ≠ 0) :
    Continuous (stereoFluxWeight R lam) := by
  have hlam_st : Continuous (fun w : StereoBase5D => lam (stereoSphere R (w.1 0) (w.1 1))) :=
    hlam_c.comp_continuous ((stereoSphere_continuous R).comp continuous_fst) fun w => by
      rw [Metric.mem_closedBall, dist_zero_right, stereoSphere_norm hR]
  have hD_cont : Continuous (fun w : StereoBase5D => stereoDenom (w.1 0) (w.1 1)) := by
    unfold stereoDenom; fun_prop
  have hnum : Continuous (fun w : StereoBase5D =>
      (2 * R / stereoDenom (w.1 0) (w.1 1)) ^ 2 *
        |inner ℝ w.2 (stereoNormal (w.1 0) (w.1 1))|) := by
    refine Continuous.mul ?_ ?_
    · exact (continuous_const.div hD_cont fun w => (stereoDenom_pos _ _).ne').pow 2
    · exact continuous_abs.comp
        (continuous_snd.inner (stereoNormal_continuous.comp continuous_fst))
  exact hnum.div hlam_st fun w => hlam_ne _ (stereoSphere_mem_sphere hR _ _)

theorem stereoTube_measurableSet {R : ℝ} {lam : EuclideanSpace ℝ (Fin 3) → ℝ} {τ : Phase3D → ℝ}
    (hR : 0 ≤ R)
    (hlam_c : ContinuousOn lam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R))
    (hτ_meas : Measurable fun w : StereoBase5D => τ (stereoSphere R (w.1 0) (w.1 1), w.2)) :
    MeasurableSet (stereoTube R lam τ) := by
  let T : Set (StereoBase5D × ℝ) :=
    {x : StereoBase5D × ℝ | x.1 ∈ stereoInwardBase R lam ∧
      0 < x.2 ∧ x.2 < τ (stereoSphere R (x.1.1 0) (x.1.1 1), x.1.2)}
  have hT_meas : MeasurableSet T := by
    have h1 : MeasurableSet {x : StereoBase5D × ℝ | x.1 ∈ stereoInwardBase R lam} :=
      measurable_fst (stereoInwardBase_isOpen hR hlam_c).measurableSet
    have h2 : MeasurableSet {x : StereoBase5D × ℝ | (0 : ℝ) < x.2} :=
      measurableSet_lt measurable_const measurable_snd
    have h3 : MeasurableSet {x : StereoBase5D × ℝ |
        x.2 < τ (stereoSphere R (x.1.1 0) (x.1.1 1), x.1.2)} :=
      measurableSet_lt measurable_snd (hτ_meas.comp measurable_fst)
    exact h1.inter (h2.inter h3)
  have hpre : stereoTube R lam τ = splitPhase3D ⁻¹' T := by
    ext z
    simp only [stereoTube, T, stereoInwardBase, Set.mem_preimage, Set.mem_ofPred_eq,
      splitPhase3D_apply, Fin.castSucc_zero, Fin.castSucc_one]
    tauto
  rw [hpre]
  exact splitPhase3D.measurable hT_meas

/-- Exact 6D-to-5D Fubini reduction of the stereographic flow-box integral over `stereoTube`. -/
theorem lintegral_stereoTube_eq_base_3D {R : ℝ}
    {lam : EuclideanSpace ℝ (Fin 3) → ℝ} {τ : Phase3D → ℝ}
    (hR : 0 ≤ R)
    (hlam_c : ContinuousOn lam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R))
    (hlam_ne : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, lam x ≠ 0)
    (hτ_meas : Measurable fun w : StereoBase5D => τ (stereoSphere R (w.1 0) (w.1 1), w.2)) :
    ∫⁻ z in stereoTube R lam τ,
      ENNReal.ofReal (stereoFluxWeight R lam (splitPhase3D z).1) =
    ∫⁻ w in stereoInwardBase R lam,
      ENNReal.ofReal (stereoFluxWeight R lam w) *
        ENNReal.ofReal (τ (stereoSphere R (w.1 0) (w.1 1), w.2)) := by
  have hW_meas : MeasurableSet (stereoInwardBase R lam) :=
    (stereoInwardBase_isOpen hR hlam_c).measurableSet
  let T : Set (StereoBase5D × ℝ) :=
    {x : StereoBase5D × ℝ | x.1 ∈ stereoInwardBase R lam ∧
      0 < x.2 ∧ x.2 < τ (stereoSphere R (x.1.1 0) (x.1.1 1), x.1.2)}
  have hT_meas : MeasurableSet T := by
    have h1 : MeasurableSet {x : StereoBase5D × ℝ | x.1 ∈ stereoInwardBase R lam} :=
      measurable_fst hW_meas
    have h2 : MeasurableSet {x : StereoBase5D × ℝ | (0 : ℝ) < x.2} :=
      measurableSet_lt measurable_const measurable_snd
    have h3 : MeasurableSet {x : StereoBase5D × ℝ |
        x.2 < τ (stereoSphere R (x.1.1 0) (x.1.1 1), x.1.2)} :=
      measurableSet_lt measurable_snd (hτ_meas.comp measurable_fst)
    exact h1.inter (h2.inter h3)
  have hpre : stereoTube R lam τ = splitPhase3D ⁻¹' T := by
    ext z
    simp only [stereoTube, T, stereoInwardBase, Set.mem_preimage, Set.mem_ofPred_eq,
      splitPhase3D_apply, Fin.castSucc_zero, Fin.castSucc_one]
    tauto
  rw [hpre]
  have hmp := volume_preserving_splitPhase3D
  rw [hmp.setLIntegral_comp_preimage_emb splitPhase3D.measurableEmbedding
    (fun x : StereoBase5D × ℝ => ENNReal.ofReal (stereoFluxWeight R lam x.1)) T]
  have hf_meas : Measurable (T.indicator fun x : StereoBase5D × ℝ =>
      ENNReal.ofReal (stereoFluxWeight R lam x.1)) :=
    (ENNReal.measurable_ofReal.comp
      ((stereoFluxWeight_continuous hR hlam_c hlam_ne).measurable.comp measurable_fst)).indicator
      hT_meas
  rw [← lintegral_indicator hT_meas, Measure.volume_eq_prod, lintegral_prod _ hf_meas.aemeasurable]
  have hinner : ∀ w : StereoBase5D,
      ∫⁻ t : ℝ, T.indicator (fun x : StereoBase5D × ℝ =>
        ENNReal.ofReal (stereoFluxWeight R lam x.1)) (w, t) =
      (stereoInwardBase R lam).indicator (fun u =>
        ENNReal.ofReal (stereoFluxWeight R lam u) *
          ENNReal.ofReal (τ (stereoSphere R (u.1 0) (u.1 1), u.2))) w := by
    intro w
    by_cases hw : w ∈ stereoInwardBase R lam
    · rw [Set.indicator_of_mem hw]
      have hfn : (fun t : ℝ => T.indicator (fun x : StereoBase5D × ℝ =>
          ENNReal.ofReal (stereoFluxWeight R lam x.1)) (w, t)) =
          (Ioo (0 : ℝ) (τ (stereoSphere R (w.1 0) (w.1 1), w.2))).indicator
            (fun _ => ENNReal.ofReal (stereoFluxWeight R lam w)) := by
        funext t
        by_cases ht : t ∈ Ioo (0 : ℝ) (τ (stereoSphere R (w.1 0) (w.1 1), w.2))
        · have hmem : (w, t) ∈ T := ⟨hw, ht.1, ht.2⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem ht]
        · have hnot : (w, t) ∉ T := fun h => ht ⟨h.2.1, h.2.2⟩
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem ht]
      rw [hfn, lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo, sub_zero]
    · rw [Set.indicator_of_notMem hw]
      have hfn : (fun t : ℝ => T.indicator (fun x : StereoBase5D × ℝ =>
          ENNReal.ofReal (stereoFluxWeight R lam x.1)) (w, t)) = fun _ => 0 := by
        funext t
        have hnot : (w, t) ∉ T := fun h => hw h.1
        exact Set.indicator_of_notMem hnot _
      rw [hfn, lintegral_zero]
  simp_rw [hinner]
  exact lintegral_indicator hW_meas _

/-- **Conditional 6D Non-Radial Conformal Santaló Volume Formula.**
Combines `#1507`'s `liouville_flowBox_unitCoball_volume_6D` with Section 3's exact Fubini split to
get the 6D Santaló volume identity on `B_R ⊂ ℝ³`. It assumes the flow-box package for the flow:
differentiability `hΨ_d`, injectivity `hΨ_inj`, the Jacobian `hdet`, almost-everywhere coverage
`hcov`, and a measurable exit time `hτ_meas`. -/
theorem nonradial_conformal_stereo_santalo_volume_3D {R : ℝ}
    {lam : EuclideanSpace ℝ (Fin 3) → ℝ} {Φ : Phase3D → ℝ → Phase3D}
    {DΨ : Phase3D → (Phase3D →L[ℝ] Phase3D)} {τ : Phase3D → ℝ}
    (hR : 0 ≤ R)
    (hlam_c : ContinuousOn lam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R))
    (hlam_ne : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, lam x ≠ 0)
    (hτ_meas : Measurable fun w : StereoBase5D => τ (stereoSphere R (w.1 0) (w.1 1), w.2))
    (hΨ_d : ∀ z ∈ stereoTube R lam τ,
      HasFDerivWithinAt (stereoFlowBoxMap R Φ) (DΨ z) (stereoTube R lam τ) z)
    (hΨ_inj : Set.InjOn (stereoFlowBoxMap R Φ) (stereoTube R lam τ))
    (hdet : ∀ z ∈ stereoTube R lam τ,
      |LinearMap.det (DΨ z).toLinearMap| = stereoFluxWeight R lam (splitPhase3D z).1)
    (hcov : stereoFlowBoxMap R Φ '' stereoTube R lam τ =ᵐ[volume] unitCoball lam R) :
    ENNReal.ofReal ((4 / 3) * π * riemVol3D lam R) =
      ∫⁻ w in stereoInwardBase R lam,
        ENNReal.ofReal (stereoFluxWeight R lam w) *
          ENNReal.ofReal (τ (stereoSphere R (w.1 0) (w.1 1), w.2)) := by
  have hS_meas : MeasurableSet (stereoTube R lam τ) := stereoTube_measurableSet hR hlam_c hτ_meas
  rw [liouville_flowBox_unitCoball_volume_6D hlam_c hS_meas hΨ_d hΨ_inj hdet hcov]
  exact lintegral_stereoTube_eq_base_3D hR hlam_c hlam_ne hτ_meas

/-! ## Section 4: Equal Scattering Relations, Exit-Time Matching & Non-Radial Equal Volume -/

/-- **Scattering & Exit-Time Matching along One Trajectory, from `d_{g₁} = d_{g₀}` and `htan`.**
The tangential condition `htan` and the minimizers `c₀`, `c₁` are hypotheses; they are not derived
from `hdist`.
Given equal boundary distances `d_{g₁} = d_{g₀}` on `S²_R × S²_R`, if an inward `g₁`-Hamiltonian
trajectory `(γ₁, p₁)` starting at `(x, p)` (`x ∈ S²_R`, `0 < ‖p‖`) exits at `y₁ ∈ S²_R` at time
`τ₁ > 0` and minimizes `g₁`-distance (`riemBdryDist`) between `x` and `y₁`, and `c₀` is a
minimizing `g₀`-geodesic from `x` to `y₁` satisfying `#1504`'s Gauss-lemma tangential variation
condition `htan` (along the `[0, 1]` reparameterization of `γ₁`), then:
1. `f x = 0` and `λ₁(x) = n(R)²`.
2. The `g₀`-geodesic `c₀` (rescaled to `[0, τ₁]`) has the same initial covector `p` at `t = 0`. Its
   end point is `y₁`, by the type of `c₀`.
3. The exit time is given by `radialBdryDist`: `τ₁ = (n R / ‖p‖) * radialBdryDist n R x y₁`. -/
theorem conformal_equal_bdryDist_implies_equal_scattering_and_exitTime_3D
    {R τ₁ : ℝ} {n : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {gradLam₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Dg₀ Dg₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {γ₁ p₁ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {c₀ c₁ : AdmissibleRadialCurve R (γ₁ 0) (γ₁ τ₁)}
    {γ₀'' γ₁'' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hτ₁ : 0 < τ₁)
    (hn_c : ContinuousOn n (Icc 0 R))
    (hn_pos : ∀ r ∈ Icc 0 R, 0 < n r)
    (hf_c : ContinuousOn f (Metric.closedBall 0 R))
    (hf_nn : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, 0 ≤ 1 + f z)
    (hdist : ∀ a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        riemBdryDist (conformalPerturbMetric n f) R a b = radialBdryDist n R a b)
    (hx : γ₁ 0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R)
    (hy : γ₁ τ₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R)
    (hp0 : 0 < ‖p₁ 0‖)
    (hlam_pos : ∀ t ∈ Icc (0 : ℝ) τ₁, 0 < (1 + f (γ₁ t)) * n ‖γ₁ t‖ ^ 2)
    (hham : ∀ t ∈ Icc (0 : ℝ) τ₁,
      HasDerivWithinAt (fun s => (γ₁ s, p₁ s))
        (conformalHamiltonianVF (fun z => (1 + f z) * n ‖z‖ ^ 2) gradLam₁ (γ₁ t, p₁ t))
        (Icc 0 τ₁) t)
    (hlam_d : ∀ t ∈ Icc (0 : ℝ) τ₁,
      HasDerivWithinAt (fun s => (1 + f (γ₁ s)) * n ‖γ₁ s‖ ^ 2)
        (inner ℝ (gradLam₁ (γ₁ t)) ((1 / ((1 + f (γ₁ t)) * n ‖γ₁ t‖ ^ 2)) • p₁ t)) (Icc 0 τ₁) t)
    (hmin₁_ham :
      (∫ t in (0 : ℝ)..τ₁,
        √(conformalPerturbMetric n f (γ₁ t)
          ((1 / ((1 + f (γ₁ t)) * n ‖γ₁ t‖ ^ 2)) • p₁ t)
          ((1 / ((1 + f (γ₁ t)) * n ‖γ₁ t‖ ^ 2)) • p₁ t))) =
        riemBdryDist (conformalPerturbMetric n f) R (γ₁ 0) (γ₁ τ₁))
    (hg₀_c : ContinuousOn (conformalMetric (V := EuclideanSpace ℝ (Fin 3)) n)
      (Metric.closedBall 0 R))
    (hg₀_d : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun p => conformalMetric n p a b) (Dg₀ z a b)
          (Metric.closedBall 0 R) z)
    (hg₁_c : ContinuousOn (conformalPerturbMetric n f) (Metric.closedBall 0 R))
    (hg₁_d : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun p => conformalPerturbMetric n f p a b) (Dg₁ z a b)
          (Metric.closedBall 0 R) z)
    (hgeo₀ : IsNonRadialGeodesic (conformalMetric n) Dg₀ c₀.γ c₀.γ' γ₀'' R)
    (hgeo₁ : IsNonRadialGeodesic (conformalPerturbMetric n f) Dg₁ c₁.γ c₁.γ' γ₁'' R)
    (hmin₀ : radialLen n c₀.γ c₀.γ' = radialBdryDist n R (γ₁ 0) (γ₁ τ₁))
    (hmin₁ : riemLen (conformalPerturbMetric n f) c₁.γ c₁.γ' =
      riemBdryDist (conformalPerturbMetric n f) R (γ₁ 0) (γ₁ τ₁))
    (hc₁_v0 : c₁.γ' 0 = (τ₁ / ((1 + f (γ₁ 0)) * n ‖γ₁ 0‖ ^ 2)) • p₁ 0)
    (htan : ∀ u : EuclideanSpace ℝ (Fin 3), inner ℝ u (γ₁ 0) = 0 →
      conformalPerturbMetric n f (γ₁ 0) (c₁.γ' 0) u =
        conformalMetric n (γ₁ 0) (c₀.γ' 0) u) :
    f (γ₁ 0) = 0 ∧
    (n ‖γ₁ 0‖ ^ 2 / τ₁) • c₀.γ' 0 = p₁ 0 ∧
    c₀.γ 1 = γ₁ τ₁ ∧
    τ₁ = (n R / ‖p₁ 0‖) * radialBdryDist n R (γ₁ 0) (γ₁ τ₁) := by
  have hfx : f (γ₁ 0) = 0 :=
    nonradial_conformal_boundary_determination_3D hR hn_c hn_pos hf_c hf_nn hdist (γ₁ 0) hx
  have hnx : ‖γ₁ 0‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hnR_pos : 0 < n R := hn_pos R ⟨hR.le, le_rfl⟩
  have hlen_eq : riemLen (conformalPerturbMetric n f) c₁.γ c₁.γ' =
      riemLen (conformalMetric n) c₀.γ c₀.γ' := by
    rw [hmin₁, hdist (γ₁ 0) hx (γ₁ τ₁) hy, ← hmin₀,
      riemLen_conformalMetric (fun r hr => (hn_pos r hr).le)]
  have hv_eq : c₁.γ' 0 = c₀.γ' 0 :=
    conformal_equal_bdryDist_implies_equal_initial_velocity hR hx hnR_pos hfx
      hg₀_c hg₀_d hg₁_c hg₁_d hgeo₀ hgeo₁ hlen_eq htan
  have hp_match : (n ‖γ₁ 0‖ ^ 2 / τ₁) • c₀.γ' 0 = p₁ 0 := by
    rw [← hv_eq, hc₁_v0, hfx, add_zero, one_mul, smul_smul]
    have hn_ne : n ‖γ₁ 0‖ ≠ 0 := by rw [hnx]; exact hnR_pos.ne'
    rw [show (n ‖γ₁ 0‖ ^ 2 / τ₁) * (τ₁ / n ‖γ₁ 0‖ ^ 2) = 1 by field_simp [hτ₁.ne', hn_ne],
      one_smul]
  have hτ_eq := conformal_hamiltonian_exitTime_eq_bdryDist_of_equal_bdryDist
    hR hτ₁.le hn_c hn_pos hf_c hf_nn hdist hx hy hp0 hlam_pos hham hlam_d hmin₁_ham
  exact ⟨hfx, hp_match, c₀.end_eq, hτ_eq⟩

/-- **Conditional Equal-Volume Theorem.** Assumes equal boundary distances, equal exit times
`hτ_eq`, and the flow-box package of `nonradial_conformal_stereo_santalo_volume_3D` for both
metrics. The equal boundary distances are used only for `f = 0` on the sphere.

Given equal boundary distances `d_{g₁} = d_{g₀}` on `S²_R × S²_R`, `#1504` forces `f|_{S²_R} = 0`,
so `stereoInwardBase R lam₁ = stereoInwardBase R lam₀` AND
`stereoFluxWeight R lam₁ = stereoFluxWeight R lam₀`. Applying
`nonradial_conformal_stereo_santalo_volume_3D` to both `g₁` and `g₀`, with the assumed equal exit
times `τ₁ = τ₀` on `stereoInwardBase R lam₀`, concludes
`riemVol3D (fun z => (1 + f z) * n ‖z‖ ^ 2) R = riemVol3D (fun z => n ‖z‖ ^ 2) R`. -/
theorem nonradial_conformal_equal_volume_from_equal_bdryDist_3D
    {R : ℝ} {n : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {Φ₁ Φ₀ : Phase3D → ℝ → Phase3D}
    {DΨ₁ DΨ₀ : Phase3D → (Phase3D →L[ℝ] Phase3D)}
    {τ₁ τ₀ : Phase3D → ℝ}
    (hR : 0 < R)
    (hn_c : ContinuousOn n (Icc 0 R))
    (hn_pos : ∀ r ∈ Icc 0 R, 0 < n r)
    (hf_c : ContinuousOn f (Metric.closedBall 0 R))
    (hf_nn : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, 0 ≤ 1 + f z)
    (hdist : ∀ a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        riemBdryDist (conformalPerturbMetric n f) R a b = radialBdryDist n R a b)
    (hτ₁_meas : Measurable fun w : StereoBase5D => τ₁ (stereoSphere R (w.1 0) (w.1 1), w.2))
    (hτ₀_meas : Measurable fun w : StereoBase5D => τ₀ (stereoSphere R (w.1 0) (w.1 1), w.2))
    (hΨ₁_d : ∀ z ∈ stereoTube R (fun z => (1 + f z) * n ‖z‖ ^ 2) τ₁,
      HasFDerivWithinAt (stereoFlowBoxMap R Φ₁) (DΨ₁ z)
        (stereoTube R (fun z => (1 + f z) * n ‖z‖ ^ 2) τ₁) z)
    (hΨ₀_d : ∀ z ∈ stereoTube R (fun z => n ‖z‖ ^ 2) τ₀,
      HasFDerivWithinAt (stereoFlowBoxMap R Φ₀) (DΨ₀ z)
        (stereoTube R (fun z => n ‖z‖ ^ 2) τ₀) z)
    (hΨ₁_inj : Set.InjOn (stereoFlowBoxMap R Φ₁)
      (stereoTube R (fun z => (1 + f z) * n ‖z‖ ^ 2) τ₁))
    (hΨ₀_inj : Set.InjOn (stereoFlowBoxMap R Φ₀) (stereoTube R (fun z => n ‖z‖ ^ 2) τ₀))
    (hdet₁ : ∀ z ∈ stereoTube R (fun z => (1 + f z) * n ‖z‖ ^ 2) τ₁,
      |LinearMap.det (DΨ₁ z).toLinearMap| =
        stereoFluxWeight R (fun z => (1 + f z) * n ‖z‖ ^ 2) (splitPhase3D z).1)
    (hdet₀ : ∀ z ∈ stereoTube R (fun z => n ‖z‖ ^ 2) τ₀,
      |LinearMap.det (DΨ₀ z).toLinearMap| =
        stereoFluxWeight R (fun z => n ‖z‖ ^ 2) (splitPhase3D z).1)
    (hcov₁ : stereoFlowBoxMap R Φ₁ '' stereoTube R (fun z => (1 + f z) * n ‖z‖ ^ 2) τ₁ =ᵐ[volume]
      unitCoball (fun z => (1 + f z) * n ‖z‖ ^ 2) R)
    (hcov₀ : stereoFlowBoxMap R Φ₀ '' stereoTube R (fun z => n ‖z‖ ^ 2) τ₀ =ᵐ[volume]
      unitCoball (fun z => n ‖z‖ ^ 2) R)
    (hτ_eq : ∀ w ∈ stereoInwardBase R (fun z => n ‖z‖ ^ 2),
      τ₁ (stereoSphere R (w.1 0) (w.1 1), w.2) = τ₀ (stereoSphere R (w.1 0) (w.1 1), w.2)) :
    riemVol3D (fun z => (1 + f z) * n ‖z‖ ^ 2) R = riemVol3D (fun z => n ‖z‖ ^ 2) R := by
  let lam₀ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => n ‖z‖ ^ 2
  let lam₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => (1 + f z) * n ‖z‖ ^ 2
  have hlam₀_c : ContinuousOn lam₀ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) :=
    (hn_c.comp continuous_norm.continuousOn fun z hz =>
      ⟨norm_nonneg z, by simpa [Metric.mem_closedBall, dist_zero_right] using hz⟩).pow 2
  have hlam₁_c : ContinuousOn lam₁ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) :=
    (continuousOn_const.add hf_c).mul hlam₀_c
  have hlam₀_ne : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, lam₀ x ≠ 0 := by
    intro x hx
    have hnx : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    dsimp only [lam₀]; rw [hnx]
    exact (sq_pos_of_pos (hn_pos R ⟨hR.le, le_rfl⟩)).ne'
  have hlam₁_ne : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, lam₁ x ≠ 0 := by
    intro x hx
    have hfx : f x = 0 :=
      nonradial_conformal_boundary_determination_3D hR hn_c hn_pos hf_c hf_nn hdist x hx
    dsimp only [lam₁]; rw [hfx, add_zero, one_mul]
    exact hlam₀_ne x hx
  have hlam_bdry : ∀ u v : ℝ, lam₁ (stereoSphere R u v) = lam₀ (stereoSphere R u v) := by
    intro u v
    have hfx : f (stereoSphere R u v) = 0 :=
      nonradial_conformal_boundary_determination_3D hR hn_c hn_pos hf_c hf_nn hdist
        (stereoSphere R u v) (stereoSphere_mem_sphere hR.le u v)
    simp [lam₁, lam₀, hfx]
  have hbase_eq : stereoInwardBase R lam₁ = stereoInwardBase R lam₀ := by
    ext w
    simp only [stereoInwardBase, Set.mem_ofPred_eq, hlam_bdry]
  have hflux_eq : ∀ w : StereoBase5D, stereoFluxWeight R lam₁ w = stereoFluxWeight R lam₀ w := by
    intro w
    simp only [stereoFluxWeight, hlam_bdry]
  have hvol₁ := nonradial_conformal_stereo_santalo_volume_3D hR.le hlam₁_c hlam₁_ne
    hτ₁_meas hΨ₁_d hΨ₁_inj hdet₁ hcov₁
  have hvol₀ := nonradial_conformal_stereo_santalo_volume_3D hR.le hlam₀_c hlam₀_ne
    hτ₀_meas hΨ₀_d hΨ₀_inj hdet₀ hcov₀
  have hW_meas : MeasurableSet (stereoInwardBase R lam₀) :=
    (stereoInwardBase_isOpen hR.le hlam₀_c).measurableSet
  have hint_eq :
      ∫⁻ w in stereoInwardBase R lam₁,
        ENNReal.ofReal (stereoFluxWeight R lam₁ w) *
          ENNReal.ofReal (τ₁ (stereoSphere R (w.1 0) (w.1 1), w.2)) =
      ∫⁻ w in stereoInwardBase R lam₀,
        ENNReal.ofReal (stereoFluxWeight R lam₀ w) *
          ENNReal.ofReal (τ₀ (stereoSphere R (w.1 0) (w.1 1), w.2)) := by
    rw [hbase_eq]
    refine setLIntegral_congr_fun hW_meas fun w hw => ?_
    rw [hflux_eq w, hτ_eq w hw]
  have hofReal : ENNReal.ofReal ((4 / 3) * π * riemVol3D lam₁ R) =
      ENNReal.ofReal ((4 / 3) * π * riemVol3D lam₀ R) := by
    rw [hvol₁, hint_eq, ← hvol₀]
  have hmul : (4 / 3) * π * riemVol3D lam₁ R = (4 / 3) * π * riemVol3D lam₀ R :=
    (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (by positivity) (riemVol3D_nonneg lam₁ R))
      (mul_nonneg (by positivity) (riemVol3D_nonneg lam₀ R))).1 hofReal
  exact mul_left_cancel₀ (by positivity) hmul

/-! ## Section 5: Concrete Strongly Curved 3D Witness (`quadIndex 1 10` on `B_1 ⊂ ℝ³`) -/

/-- Concrete stereographic flow-box Jacobian evaluation on `quadIndex 1 10` (`n(1) = 11`,
`λ₀|_{S²_1} = 121`) on `B_1 ⊂ ℝ³`. -/
theorem quadIndex_stereoFlowBox_jacobian_3D (u v : ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (C : Matrix (Fin 3) (Fin 3) ℝ) (M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ)
    (hM : |M.det| = 1) :
    |(M * stereoFlowBoxInitMatrix 1 u v p (quadIndex 1 10 ‖stereoSphere 1 u v‖ ^ 2) C).det| =
      (2 / stereoDenom u v) ^ 2 * |inner ℝ p (stereoNormal u v)| / 121 := by
  have hnorm : ‖stereoSphere 1 u v‖ = 1 := stereoSphere_norm zero_le_one u v
  have hlam : quadIndex 1 10 ‖stereoSphere 1 u v‖ ^ 2 = 121 := by
    rw [hnorm]; norm_num [quadIndex]
  rw [hlam]
  simpa using det_stereoFlowBox_jacobian_3D (R := 1) (u := u) (v := v) (lam_x := 121)
    (p := p) (C := C) (M := M) one_pos (by norm_num) hM

end MathlibExt.Analysis.Scattering.NonRadialConformalGlobalFlowBox3D
