/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.TransverselyIsotropicSeismicBoundaryRigidity3D

/-!
# 3D General-Axis Tilted Transversely Isotropic (TTI Seismic / Arbitrarily Oriented
# Uniaxial-Crystal) Zero-Gauge Boundary Rigidity

Rung 9 of `BDRY-RIGIDITY-3D-PARTIAL`: resolves the zero-gauge 3D **Tilted Transversely Isotropic
(TTI)** seismic / arbitrarily oriented uniaxial-crystal near-flat boundary rigidity problem on
`Ω = closedBall 0 R_Ω ⊂ ℝ³` (`3 * R_0 ≤ R_Ω`) for **any arbitrary unit symmetry axis `u_ax ∈ S²`**
(`‖u_ax‖ = 1`) from strictly disjoint antipodal boundary patches `Γ_- × Γ_+` (`Γ_- ∩ Γ_+ = ∅`).

For a 3D Tilted Transversely Isotropic metric `g(z) = I₃ + ttiAniso3D u_ax c b z` with
`ttiAniso3D u_ax c b z = c(z) I₃ + b(z) (u_ax ⊗ u_ax)` (`‖u_ax‖ = 1` arbitrary):

1. **Orthonormal Frame Alignment, Exact `O(3)` Riemannian Boundary-Distance & Tensor X-Ray
   Covariance, and Rotation-Invariant `iteratedFDeriv` Seminom Bounds (`Section 1`):**
   - `exists_orthonormalBasis_axis2_eq_3D`: every unit axis `u_ax ∈ S²` extends to an
     `OrthonormalBasis (Fin 3) ℝ R3` with `B 2 = u_ax`.
   - `riemDist_ttiAniso3D_rot_eq` & `rayTransform2_ttiAniso3D_rot_eq`: under `Q := B.repr.symm :
     R3 ≃ₗᵢ[ℝ] R3`, `riemDist` and `rayTransform2` of `ttiAniso3D (B 2) c b` at rotated endpoints
     equal `riemDist` and `rayTransform2` of `vtiAniso3D (c ∘ Q) (b ∘ Q)` identically!
   - `abs_multiDR3_le_norm_iteratedFDeriv` & `saintVenantSol3D_vtiAniso3D_rot_bounds`: bounds
     `saintVenantSol3D (vtiAniso3D (c ∘ Q) (b ∘ Q))` and its 1st & 2nd partial derivatives purely
     in terms of rotation-invariant Fréchet derivative operator norms `‖iteratedFDeriv ℝ r c z‖`
     and `‖iteratedFDeriv ℝ r b z‖` (`r ∈ {4, 5, 6}`).
2. **Simultaneous Zero-Gauge Quantitative Disjoint-Patch Logarithmic `L²(ℝ³)` Stability & Exact
   Pointwise Uniqueness for Arbitrary Tilted Axis `u_ax ∈ S²` (`Section 2`):**
   - `tti_disjoint_patch_simultaneous_log_stability_3D`: disjoint-patch travel-time discrepancy
     `≤ δ` simultaneously bounds `∫ (c₁ - c₂)²` and `∫ (b₁ - b₂)²` at explicit closed-form
     `O(1 / log(1 / η_0))` rates with **zero diffeomorphism gauge quotient** for any `u_ax ∈ S²`!
   - `tti_disjoint_patch_exact_uniqueness_3D`: equal `rayTransform2` on any arbitrarily small open
     direction cap `‖θ - θ₀‖ < η_dir` forces `(∀ z, c₁ z = c₂ z) ∧ (∀ z, b₁ z = b₂ z)`!
3. **Non-Vacuous Full-Shear Off-Axis (`u_ax = (1/√3, 1/√3, 1/√3)`) `C^∞_c(B(0, R_0))` TTI Witness
   (`Section 3`):**
   - `concrete_tilted_tti_full_shear_witness_3D`: explicit tilted body-diagonal axis `u_ax` and
     `C^∞_c(B(0, R_0))` profiles `(c_wit, b_wit)` satisfying all rotation-invariant `C⁶`
     calibration hypotheses, with **all 6 off-diagonal shear entries strictly non-zero**
     (`∀ i j : Fin 3, i ≠ j → ttiAniso3D u_ax c_wit b_wit 0 i j ≠ 0`)!
-/

@[expose] public section

open MeasureTheory Metric Set Filter Real Matrix FourierTransform

open scoped Topology BigOperators RealInnerProductSpace ENNReal Matrix

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann
open MathlibExt.Analysis.Scattering.NearFlatBoundaryRigidityCalibration3D
open MathlibExt.Analysis.Scattering.DisjointPatchBoundaryRigidityStability3D
open MathlibExt.Analysis.Scattering.GaugeFreeSaintVenantBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.ConformalWaveSpeedBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.RandersMagneticBoundaryActionRigidity3D
open MathlibExt.Analysis.Scattering.NonSimpleBoundaryRigidityObstruction3D
open MathlibExt.Analysis.Scattering.MovingMediumAcousticBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.TransverselyIsotropicSeismicBoundaryRigidity3D

namespace MathlibExt.Analysis.Scattering.GeneralAxisTransverselyIsotropicBoundaryRigidity3D

/-! ## Section 1: Arbitrary-Axis TTI Perturbations, `O(3)` / `OrthonormalBasis` Riemannian & X-Ray
    Covariance, and Rotation-Invariant `iteratedFDeriv` Seminom Bounds -/

/-- Rank-1 uniaxial symmetric tensor perturbation along arbitrary axis `u_ax : R3`:
`(uniaxialDirAniso3D u_ax b z)_{ij} = b(z) u_{ax, i} u_{ax, j}`. -/
def uniaxialDirAniso3D (u_ax : R3) (b : R3 → ℝ) : AnisoMatR 3 :=
  fun z i j => b z * (u_ax i * u_ax j)

/-- 2-parameter Tilted Transversely Isotropic (TTI) symmetric tensor perturbation along arbitrary
symmetry axis `u_ax : R3`: `ttiAniso3D u_ax c b z = c(z) I₃ + b(z) (u_ax ⊗ u_ax)`. -/
noncomputable def ttiAniso3D (u_ax : R3) (c b : R3 → ℝ) : AnisoMatR 3 :=
  fun z => conformalAniso3D c z + uniaxialDirAniso3D u_ax b z

lemma ttiAniso3D_e3_two_eq_vtiAniso3D (c b : R3 → ℝ) :
    ttiAniso3D (e3 2) c b = vtiAniso3D c b := by
  funext z
  ext i j
  have he2 : ∀ k : Fin 3, e3 2 k = if k = 2 then 1 else 0 := fun k => by
    rw [← inner_e3_right (e3 2) k, orthonormal_iff_ite.mp e3.orthonormal]
  simp only [ttiAniso3D, vtiAniso3D, Matrix.add_apply, uniaxialDirAniso3D, uniaxialAxis2Aniso3D,
    he2 i, he2 j]
  by_cases hi : i = 2 <;> by_cases hj : j = 2 <;> simp [hi, hj]

lemma ttiAniso3D_isSymm (u_ax : R3) (c b : R3 → ℝ) (z : R3) :
    (ttiAniso3D u_ax c b z).IsSymm := by
  ext i j
  have h1 : conformalAniso3D c z j i = conformalAniso3D c z i j :=
    congrFun (congrFun (conformalAniso3D_isSymm c z).eq i) j
  change conformalAniso3D c z j i + b z * (u_ax j * u_ax i) =
    conformalAniso3D c z i j + b z * (u_ax i * u_ax j)
  rw [h1]
  ring

lemma contDiff_ttiAniso3D (u_ax : R3) {n : ℕ∞} {c b : R3 → ℝ}
    (hc : ContDiff ℝ n c) (hb : ContDiff ℝ n b) (i j : Fin 3) :
    ContDiff ℝ n (fun z => ttiAniso3D u_ax c b z i j) :=
  (contDiff_conformalAniso3D hc i j).add (hb.mul contDiff_const)

lemma ttiAniso3D_eq_zero_of_outside (u_ax : R3) {R_0 : ℝ} {c b : R3 → ℝ}
    (hc : ∀ z : R3, R_0 < ‖z‖ → c z = 0) (hb : ∀ z : R3, R_0 < ‖z‖ → b z = 0)
    {z : R3} (hz : R_0 < ‖z‖) :
    ttiAniso3D u_ax c b z = 0 := by
  ext i j
  change conformalAniso3D c z i j + b z * (u_ax i * u_ax j) = 0
  rw [conformalAniso3D_eq_zero_of_outside hc hz, hb z hz, zero_mul, add_zero, Matrix.zero_apply]

lemma quadForm_ttiAniso3D_eq (u_ax : R3) (c b : R3 → ℝ) (z v : R3) :
    dotProduct v.ofLp ((ttiAniso3D u_ax c b z).mulVec v.ofLp) =
      c z * ‖v‖ ^ 2 + b z * ⟪v, u_ax⟫ ^ 2 := by
  rw [norm_sq_R3_eq_sum, inner_R3_eq_sum]
  simp only [dotProduct, Matrix.mulVec, ttiAniso3D, Matrix.add_apply,
    conformalAniso3D_apply, uniaxialDirAniso3D, Fin.sum_univ_three]
  norm_num
  ring

lemma quadForm_vtiAniso3D_eq (c b : R3 → ℝ) (z v : R3) :
    dotProduct v.ofLp ((vtiAniso3D c b z).mulVec v.ofLp) =
      c z * ‖v‖ ^ 2 + b z * (v 2) ^ 2 := by
  rw [norm_sq_R3_eq_sum]
  simp only [dotProduct, Matrix.mulVec, vtiAniso3D, Matrix.add_apply,
    conformalAniso3D_apply, uniaxialAxis2Aniso3D, Fin.sum_univ_three]
  norm_num
  ring

/-- Every unit vector `u_ax ∈ S²` (`‖u_ax‖ = 1`) extends to an `OrthonormalBasis (Fin 3) ℝ R3`
with `B 2 = u_ax`. -/
theorem exists_orthonormalBasis_axis2_eq_3D {u_ax : R3} (hu : ‖u_ax‖ = 1) :
    ∃ B : OrthonormalBasis (Fin 3) ℝ R3, B 2 = u_ax := by
  let s : Set (Fin 3) := {(2 : Fin 3)}
  let v : Fin 3 → R3 := fun _ => u_ax
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    refine ⟨fun ⟨i, _⟩ => hu, fun ⟨i, hi⟩ ⟨j, hj⟩ hij => ?_⟩
    have hi2 : i = 2 := hi
    have hj2 : j = 2 := hj
    exact False.elim (hij (Subtype.ext (hi2.trans hj2.symm)))
  have hcard : Module.finrank ℝ R3 = Fintype.card (Fin 3) := by simp
  obtain ⟨B, hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  exact ⟨B, hB 2 rfl⟩

/-- Under `Q := B.repr.symm : R3 ≃ₗᵢ[ℝ] R3`, `⟪Q v, B 2⟫ = v 2` for every `v : R3`. -/
lemma inner_repr_symm_axis2_eq (B : OrthonormalBasis (Fin 3) ℝ R3) (v : R3) :
    ⟪B.repr.symm v, B 2⟫ = v 2 := by
  rw [real_inner_comm, ← B.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Boundary cap membership transforms equivariantly under any `Q : R3 ≃ₗᵢ[ℝ] R3`. -/
lemma mem_bdryCap3D_rot_iff (Q : R3 ≃ₗᵢ[ℝ] R3) (R_Ω η_cap : ℝ) (u₀ p : R3) :
    p ∈ bdryCap3D R_Ω (Q.symm u₀) η_cap ↔ Q p ∈ bdryCap3D R_Ω u₀ η_cap := by
  change (‖p‖ = R_Ω ∧ ‖p - R_Ω • Q.symm u₀‖ < η_cap) ↔
    (‖Q p‖ = R_Ω ∧ ‖Q p - R_Ω • u₀‖ < η_cap)
  have hsub : Q (p - R_Ω • Q.symm u₀) = Q p - R_Ω • u₀ := by
    rw [map_sub, map_smul, LinearIsometryEquiv.apply_symm_apply]
  rw [LinearIsometryEquiv.norm_map Q p,
    ← LinearIsometryEquiv.norm_map Q (p - R_Ω • Q.symm u₀), hsub]

/-- Instantaneous Riemannian speed covariance between `1 + ttiAniso3D (B 2) c b` at `(Q y, Q v)`
and `1 + vtiAniso3D (c ∘ Q) (b ∘ Q)` at `(y, v)`. -/
lemma riemSpeed_ttiAniso3D_rot_eq (B : OrthonormalBasis (Fin 3) ℝ R3)
    (c b : R3 → ℝ) (y v : R3) :
    riemSpeed (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + ttiAniso3D (B 2) c b z)
        (B.repr.symm y) (B.repr.symm v) =
      riemSpeed (fun y' => (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          vtiAniso3D (fun w => c (B.repr.symm w)) (fun w => b (B.repr.symm w)) y') y v := by
  let Q : R3 ≃ₗᵢ[ℝ] R3 := B.repr.symm
  have h1_eq : ∀ u : R3, dotProduct u.ofLp ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec u.ofLp) =
      ‖u‖ ^ 2 := fun u => by
    rw [Matrix.one_mulVec, norm_sq_R3_eq_sum]
    simp [dotProduct, Fin.sum_univ_three, sq]
  unfold riemSpeed
  congr 1
  simp only [Matrix.add_mulVec, dotProduct_add, h1_eq,
    quadForm_ttiAniso3D_eq, quadForm_vtiAniso3D_eq]
  change ‖Q v‖ ^ 2 + (c (Q y) * ‖Q v‖ ^ 2 + b (Q y) * ⟪Q v, B 2⟫ ^ 2) =
    ‖v‖ ^ 2 + (c (Q y) * ‖v‖ ^ 2 + b (Q y) * (v 2) ^ 2)
  rw [LinearIsometryEquiv.norm_map, inner_repr_symm_axis2_eq]

/-- **Exact `O(3)` Riemannian Boundary-Distance Covariance (`TTI` ↔ `VTI`):**
Under `Q := B.repr.symm : R3 ≃ₗᵢ[ℝ] R3`, the Riemannian distance of `1 + ttiAniso3D (B 2) c b` on
`closedBall 0 R_Ω` between `(Q p, Q q)` equals the Riemannian distance of
`1 + vtiAniso3D (c ∘ Q) (b ∘ Q)` on `closedBall 0 R_Ω` between `(p, q)`! -/
theorem riemDist_ttiAniso3D_rot_eq (B : OrthonormalBasis (Fin 3) ℝ R3)
    (R_Ω : ℝ) (c b : R3 → ℝ) (p q : R3) :
    riemDist (Metric.closedBall (0 : R3) R_Ω)
        (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + ttiAniso3D (B 2) c b z)
        (B.repr.symm p) (B.repr.symm q) =
      riemDist (Metric.closedBall (0 : R3) R_Ω)
        (fun y => (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          vtiAniso3D (fun w => c (B.repr.symm w)) (fun w => b (B.repr.symm w)) y) p q := by
  let Q : R3 ≃ₗᵢ[ℝ] R3 := B.repr.symm
  let g_tti : AnisoMatR 3 := fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + ttiAniso3D (B 2) c b z
  let g_vti : AnisoMatR 3 := fun y => (1 : Matrix (Fin 3) (Fin 3) ℝ) +
    vtiAniso3D (fun w => c (Q w)) (fun w => b (Q w)) y
  have hlen_rot : ∀ {γ : ℝ → R3}, ContDiff ℝ 1 γ →
      riemCurveLen g_tti (Q ∘ γ) 0 1 = riemCurveLen g_vti γ 0 1 := fun {γ} hγ => by
    unfold riemCurveLen
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hd : deriv (Q ∘ γ) t = Q (deriv γ t) :=
      (Q.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (hγ.differentiable one_ne_zero t).hasDerivAt).deriv
    rw [Function.comp_apply, hd]
    exact riemSpeed_ttiAniso3D_rot_eq B c b (γ t) (deriv γ t)
  unfold riemDist
  congr 1
  ext ℓ
  constructor
  · rintro ⟨η, ⟨h0, h1, hmem, hη⟩, rfl⟩
    refine ⟨Q.symm ∘ η, ⟨?_, ?_, ?_, Q.symm.contDiff.comp hη⟩, ?_⟩
    · simp [Q, h0]
    · simp [Q, h1]
    · intro t ht
      have hm := hmem t ht
      rw [Metric.mem_closedBall, dist_zero_right] at hm ⊢
      dsimp only [Function.comp_apply]
      rwa [LinearIsometryEquiv.norm_map]
    · change riemCurveLen g_vti (Q.symm ∘ η) 0 1 = riemCurveLen g_tti η 0 1
      rw [← hlen_rot (Q.symm.contDiff.comp hη)]
      have hcomp : Q ∘ (Q.symm ∘ η) = η := funext fun t => Q.apply_symm_apply (η t)
      rw [hcomp]
  · rintro ⟨γ, ⟨h0, h1, hmem, hγ⟩, rfl⟩
    refine ⟨Q ∘ γ, ⟨?_, ?_, ?_, Q.contDiff.comp hγ⟩, hlen_rot hγ⟩
    · simp [Q, h0]
    · simp [Q, h1]
    · intro t ht
      have hm := hmem t ht
      rw [Metric.mem_closedBall, dist_zero_right] at hm ⊢
      dsimp only [Function.comp_apply]
      rwa [LinearIsometryEquiv.norm_map]

/-- **Exact `O(3)` 2-Tensor X-Ray Transform Covariance (`TTI` ↔ `VTI`):** -/
theorem rayTransform2_ttiAniso3D_rot_eq (B : OrthonormalBasis (Fin 3) ℝ R3)
    (c b : R3 → ℝ) (x θ : R3) :
    rayTransform2 (realAnisoToSymTensor2 (ttiAniso3D (B 2) c b))
        (B.repr.symm x) (B.repr.symm θ) =
      rayTransform2
        (realAnisoToSymTensor2
          (vtiAniso3D (fun w => c (B.repr.symm w)) (fun w => b (B.repr.symm w))))
        x θ := by
  let Q : R3 ≃ₗᵢ[ℝ] R3 := B.repr.symm
  rw [rayTransform2_realAniso_eq, rayTransform2_realAniso_eq]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only [rayDirQuad]
  have hpt : Q x + s • Q θ = Q (x + s • θ) := by rw [map_add, map_smul]
  rw [hpt, quadForm_ttiAniso3D_eq, quadForm_vtiAniso3D_eq,
    LinearIsometryEquiv.norm_map, inner_repr_symm_axis2_eq]

/-- Iterated `n`-fold coordinate partial derivative `∂_{idx 0} ⋯ ∂_{idx (n-1)} f(z)` in `e3`. -/
noncomputable def multiDR3 : ∀ (n : ℕ), (Fin n → Fin 3) → (R3 → ℝ) → R3 → ℝ
  | 0, _, f, z => f z
  | n + 1, idx, f, z => dR3 (idx 0) (multiDR3 n (Fin.tail idx) f) z

lemma multiDR3_eq_iteratedFDeriv :
    ∀ (n : ℕ) (idx : Fin n → Fin 3) {f : R3 → ℝ},
      ContDiff ℝ ((n : ℕ) : ℕ∞) f →
      ∀ z : R3, multiDR3 n idx f z = iteratedFDeriv ℝ n f z (fun r => e3 (idx r))
  | 0, _, _, _, z => by
      simp [multiDR3, iteratedFDeriv_zero_apply]
  | n + 1, idx, f, hf, z => by
      have hfn : ContDiff ℝ ((n : ℕ) : ℕ∞) f := hf.of_le (by norm_cast; omega)
      have hdiff_it : Differentiable ℝ (fun y => iteratedFDeriv ℝ n f y) :=
        hf.differentiable_iteratedFDeriv (mod_cast lt_add_one n)
      have hih : multiDR3 n (Fin.tail idx) f =
          fun y => iteratedFDeriv ℝ n f y (Fin.tail (fun r : Fin (n + 1) => e3 (idx r))) :=
        funext fun y => multiDR3_eq_iteratedFDeriv n (Fin.tail idx) hfn y
      simp only [multiDR3]
      rw [hih, (hdiff_it z).iteratedFDeriv_succ_apply_left' (m := fun r => e3 (idx r))]
      rfl

/-- **Rotation-Invariant Coordinate Partial Derivative Bound (`|∂^α f(z)| ≤ ‖D^n f(z)‖`):**
Every `n`-fold coordinate partial derivative in `e3` is bounded by the operator norm
`‖iteratedFDeriv ℝ n f z‖`! -/
theorem abs_multiDR3_le_norm_iteratedFDeriv (n : ℕ) (idx : Fin n → Fin 3)
    {f : R3 → ℝ} (hf : ContDiff ℝ ((n : ℕ) : ℕ∞) f) (z : R3) :
    |multiDR3 n idx f z| ≤ ‖iteratedFDeriv ℝ n f z‖ := by
  rw [multiDR3_eq_iteratedFDeriv n idx hf z, ← Real.norm_eq_abs]
  calc ‖iteratedFDeriv ℝ n f z (fun r => e3 (idx r))‖
      ≤ ‖iteratedFDeriv ℝ n f z‖ * ∏ r : Fin n, ‖e3 (idx r)‖ :=
        (iteratedFDeriv ℝ n f z).le_opNorm (fun r => e3 (idx r))
    _ = ‖iteratedFDeriv ℝ n f z‖ := by
        have h1 : (∏ r : Fin n, ‖e3 (idx r)‖) = 1 :=
          Finset.prod_eq_one fun r _ => e3.orthonormal.1 (idx r)
        rw [h1, mul_one]

/-- Every 4th-, 5th-, and 6th-order partial derivative of `(g ∘ Q)` is bounded by the uniform
rotation-invariant `iteratedFDeriv` bound `D_n` of `g`! -/
lemma abs_dR3_four_comp_le {Q : R3 ≃ₗᵢ[ℝ] R3} {g : R3 → ℝ} {D4 : ℝ}
    (hg : ContDiff ℝ (4 : ℕ∞) g) (hD4 : ∀ z : R3, ‖iteratedFDeriv ℝ 4 g z‖ ≤ D4)
    (k₁ k₂ k₃ k₄ : Fin 3) (y : R3) :
    |dR3 k₁ (dR3 k₂ (dR3 k₃ (dR3 k₄ (g ∘ Q)))) y| ≤ D4 := by
  let idx : Fin 4 → Fin 3 := ![k₁, k₂, k₃, k₄]
  have hcd : ContDiff ℝ ((4 : ℕ) : ℕ∞) (g ∘ Q) := hg.comp Q.contDiff
  have h1 := abs_multiDR3_le_norm_iteratedFDeriv 4 idx hcd y
  rw [Q.norm_iteratedFDeriv_comp_right g y 4] at h1
  have heq : multiDR3 4 idx (g ∘ Q) y = dR3 k₁ (dR3 k₂ (dR3 k₃ (dR3 k₄ (g ∘ Q)))) y := rfl
  rw [← heq]
  exact h1.trans (hD4 (Q y))

lemma abs_dR3_five_comp_le {Q : R3 ≃ₗᵢ[ℝ] R3} {g : R3 → ℝ} {D5 : ℝ}
    (hg : ContDiff ℝ (5 : ℕ∞) g) (hD5 : ∀ z : R3, ‖iteratedFDeriv ℝ 5 g z‖ ≤ D5)
    (k₁ k₂ k₃ k₄ k₅ : Fin 3) (y : R3) :
    |dR3 k₁ (dR3 k₂ (dR3 k₃ (dR3 k₄ (dR3 k₅ (g ∘ Q))))) y| ≤ D5 := by
  let idx : Fin 5 → Fin 3 := ![k₁, k₂, k₃, k₄, k₅]
  have hcd : ContDiff ℝ ((5 : ℕ) : ℕ∞) (g ∘ Q) := hg.comp Q.contDiff
  have h1 := abs_multiDR3_le_norm_iteratedFDeriv 5 idx hcd y
  rw [Q.norm_iteratedFDeriv_comp_right g y 5] at h1
  have heq : multiDR3 5 idx (g ∘ Q) y =
      dR3 k₁ (dR3 k₂ (dR3 k₃ (dR3 k₄ (dR3 k₅ (g ∘ Q))))) y := rfl
  rw [← heq]
  exact h1.trans (hD5 (Q y))

lemma abs_dR3_six_comp_le {Q : R3 ≃ₗᵢ[ℝ] R3} {g : R3 → ℝ} {D6 : ℝ}
    (hg : ContDiff ℝ (6 : ℕ∞) g) (hD6 : ∀ z : R3, ‖iteratedFDeriv ℝ 6 g z‖ ≤ D6)
    (k₁ k₂ k₃ k₄ k₅ k₆ : Fin 3) (y : R3) :
    |dR3 k₁ (dR3 k₂ (dR3 k₃ (dR3 k₄ (dR3 k₅ (dR3 k₆ (g ∘ Q)))))) y| ≤ D6 := by
  let idx : Fin 6 → Fin 3 := ![k₁, k₂, k₃, k₄, k₅, k₆]
  have hcd : ContDiff ℝ ((6 : ℕ) : ℕ∞) (g ∘ Q) := hg.comp Q.contDiff
  have h1 := abs_multiDR3_le_norm_iteratedFDeriv 6 idx hcd y
  rw [Q.norm_iteratedFDeriv_comp_right g y 6] at h1
  have heq : multiDR3 6 idx (g ∘ Q) y =
      dR3 k₁ (dR3 k₂ (dR3 k₃ (dR3 k₄ (dR3 k₅ (dR3 k₆ (g ∘ Q)))))) y := rfl
  rw [← heq]
  exact h1.trans (hD6 (Q y))

/-! ## Section 2: Rotation-Invariant Saint-Venant Seminom Bounds, Simultaneous Zero-Gauge TTI
    Disjoint-Patch Logarithmic `L²(ℝ³)` Stability & Exact Pointwise Uniqueness -/

lemma dR3_finset_sum_3D (k : Fin 3) {f : Fin 3 → R3 → ℝ}
    (hf : ∀ r : Fin 3, Differentiable ℝ (f r)) (y : R3) :
    dR3 k (fun w => ∑ r : Fin 3, f r w) y = ∑ r : Fin 3, dR3 k (f r) y := by
  have heq : (fun w => ∑ r : Fin 3, f r w) =
      fun w => (f 0 w + f 1 w) + f 2 w :=
    funext fun w => by simp [Fin.sum_univ_three, add_assoc]
  have hf01 : Differentiable ℝ (fun w => f 0 w + f 1 w) := (hf 0).add (hf 1)
  rw [heq, dR3_add_apply hf01 (hf 2) k y,
    dR3_add_apply (hf 0) (hf 1) k y, Fin.sum_univ_three, add_assoc]

/-- Expansion of `saintVenantSol3D h y i j` into a `3 × 3` sum of 4 fourth-order coordinate
partial derivatives. -/
lemma saintVenantSol3D_eq_sum_fourth_partials {h : AnisoMatR 3}
    (hh : ∀ r s : Fin 3, ContDiff ℝ (4 : ℕ∞) (fun w => h w r s)) (y : R3) (i j : Fin 3) :
    saintVenantSol3D h y i j =
      ∑ k₁ : Fin 3, ∑ k₂ : Fin 3,
        (dR3 k₁ (dR3 k₁ (dR3 k₂ (dR3 k₂ (fun w => h w i j)))) y -
          dR3 i (dR3 k₁ (dR3 k₁ (dR3 k₂ (fun w => h w j k₂)))) y -
          dR3 j (dR3 k₁ (dR3 k₁ (dR3 k₂ (fun w => h w i k₂)))) y +
          dR3 i (dR3 j (dR3 k₁ (dR3 k₂ (fun w => h w k₁ k₂)))) y) := by
  have hd2_cd2 : ∀ (k : Fin 3) (r s : Fin 3),
      ContDiff ℝ (2 : ℕ∞) (dR3 k (dR3 k (fun w => h w r s))) := fun k r s =>
    contDiff_nat_dR3 (m := 2) k
      (contDiff_nat_dR3 (m := 3) k ((hh r s) : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) _))
  have hd1_cd3 : ∀ (k : Fin 3) (r s : Fin 3),
      ContDiff ℝ (3 : ℕ∞) (dR3 k (fun w => h w r s)) := fun k r s =>
    contDiff_nat_dR3 (m := 3) k ((hh r s) : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) _)
  have hT1 : lapAnisoScalar3D (lapAnisoScalar3D (fun w => h w i j)) y =
      ∑ k₁ : Fin 3, ∑ k₂ : Fin 3,
        dR3 k₁ (dR3 k₁ (dR3 k₂ (dR3 k₂ (fun w => h w i j)))) y := by
    unfold lapAnisoScalar3D
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    have h1 : dR3 k₁ (fun w => ∑ k₂ : Fin 3, dR3 k₂ (dR3 k₂ (fun u => h u i j)) w) =
        fun w => ∑ k₂ : Fin 3, dR3 k₁ (dR3 k₂ (dR3 k₂ (fun u => h u i j))) w :=
      funext fun w => dR3_finset_sum_3D k₁
        (fun k₂ => (hd2_cd2 k₂ i j).differentiable (by norm_num)) w
    rw [h1]
    exact dR3_finset_sum_3D k₁
      (fun k₂ => (contDiff_nat_dR3 (m := 1) k₁
        ((hd2_cd2 k₂ i j) : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable one_ne_zero) y
  have hT_div : ∀ (p q : Fin 3),
      dR3 p (lapAnisoScalar3D (fun w => divAniso3D h w q)) y =
        ∑ k₁ : Fin 3, ∑ k₂ : Fin 3,
          dR3 p (dR3 k₁ (dR3 k₁ (dR3 k₂ (fun w => h w q k₂)))) y := fun p q => by
    have hlap_div : lapAnisoScalar3D (fun w => divAniso3D h w q) =
        fun w => ∑ k₁ : Fin 3, ∑ k₂ : Fin 3,
          dR3 k₁ (dR3 k₁ (dR3 k₂ (fun u => h u q k₂))) w :=
      funext fun w => by
        unfold lapAnisoScalar3D divAniso3D
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        have h1 : dR3 k₁ (fun u => ∑ k₂ : Fin 3, dR3 k₂ (fun v => h v q k₂) u) =
            fun u => ∑ k₂ : Fin 3, dR3 k₁ (dR3 k₂ (fun v => h v q k₂)) u :=
          funext fun u => dR3_finset_sum_3D k₁
            (fun k₂ => (hd1_cd3 k₂ q k₂).differentiable (by norm_num)) u
        rw [h1]
        exact dR3_finset_sum_3D k₁
          (fun k₂ => (contDiff_nat_dR3 (m := 2) k₁
            ((hd1_cd3 k₂ q k₂) : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) _)).differentiable
              (by norm_num)) w
    rw [hlap_div]
    have hsum_diff : ∀ k₁ : Fin 3, Differentiable ℝ
        (fun w => ∑ k₂ : Fin 3, dR3 k₁ (dR3 k₁ (dR3 k₂ (fun u => h u q k₂))) w) := fun k₁ =>
      (contDiff_finsetSum3D (n := 1) Finset.univ fun k₂ _ =>
        contDiff_nat_dR3 (m := 1) k₁
          (contDiff_nat_dR3 (m := 2) k₁
            ((hd1_cd3 k₂ q k₂) : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) _))).differentiable one_ne_zero
    rw [dR3_finset_sum_3D p hsum_diff y]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    exact dR3_finset_sum_3D p
      (fun k₂ => (contDiff_nat_dR3 (m := 1) k₁
        (contDiff_nat_dR3 (m := 2) k₁
          ((hd1_cd3 k₂ q k₂) : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) _))).differentiable one_ne_zero) y
  have hT4 : dR3 i (dR3 j (doubleDivAniso3D h)) y =
      ∑ k₁ : Fin 3, ∑ k₂ : Fin 3,
        dR3 i (dR3 j (dR3 k₁ (dR3 k₂ (fun w => h w k₁ k₂)))) y := by
    have hd12 : ∀ k₁ k₂ : Fin 3,
        ContDiff ℝ (2 : ℕ∞) (dR3 k₁ (dR3 k₂ (fun w => h w k₁ k₂))) := fun k₁ k₂ =>
      contDiff_nat_dR3 (m := 2) k₁ ((hd1_cd3 k₂ k₁ k₂) : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) _)
    have hdd1 : dR3 j (doubleDivAniso3D h) =
        fun w => ∑ k₁ : Fin 3, ∑ k₂ : Fin 3,
          dR3 j (dR3 k₁ (dR3 k₂ (fun u => h u k₁ k₂))) w :=
      funext fun w => by
        unfold doubleDivAniso3D
        rw [dR3_finset_sum_3D j
          (fun k₁ => (contDiff_finsetSum3D (n := 2) Finset.univ fun k₂ _ =>
            hd12 k₁ k₂).differentiable (by norm_num)) w]
        exact Finset.sum_congr rfl fun k₁ _ =>
          dR3_finset_sum_3D j (fun k₂ => (hd12 k₁ k₂).differentiable (by norm_num)) w
    rw [hdd1, dR3_finset_sum_3D i
      (fun k₁ => (contDiff_finsetSum3D (n := 1) Finset.univ fun k₂ _ =>
        contDiff_nat_dR3 (m := 1) j
          ((hd12 k₁ k₂) : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable one_ne_zero) y]
    exact Finset.sum_congr rfl fun k₁ _ =>
      dR3_finset_sum_3D i
        (fun k₂ => (contDiff_nat_dR3 (m := 1) j
          ((hd12 k₁ k₂) : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable one_ne_zero) y
  unfold saintVenantSol3D
  rw [hT1, hT_div i j, hT_div j i, hT4]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- Pointwise bound `|saintVenantSol3D h y i j| ≤ 36 * M` whenever all 4th-order coordinate
partials of `h` are bounded by `M`. -/
lemma abs_saintVenantSol3D_le_of_fourth_partials {h : AnisoMatR 3} {M : ℝ} {y : R3}
    (hh : ∀ r s : Fin 3, ContDiff ℝ (4 : ℕ∞) (fun w => h w r s))
    (hM : ∀ (r s k₁ k₂ k₃ k₄ : Fin 3),
      |dR3 k₁ (dR3 k₂ (dR3 k₃ (dR3 k₄ (fun w => h w r s)))) y| ≤ M)
    (i j : Fin 3) :
    |saintVenantSol3D h y i j| ≤ 36 * M := by
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 0 0 0 0 0)
  rw [saintVenantSol3D_eq_sum_fourth_partials hh y i j]
  calc |∑ k₁ : Fin 3, ∑ k₂ : Fin 3,
          (dR3 k₁ (dR3 k₁ (dR3 k₂ (dR3 k₂ (fun w => h w i j)))) y -
            dR3 i (dR3 k₁ (dR3 k₁ (dR3 k₂ (fun w => h w j k₂)))) y -
            dR3 j (dR3 k₁ (dR3 k₁ (dR3 k₂ (fun w => h w i k₂)))) y +
            dR3 i (dR3 j (dR3 k₁ (dR3 k₂ (fun w => h w k₁ k₂)))) y)|
      ≤ ∑ k₁ : Fin 3, ∑ k₂ : Fin 3, (4 * M) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k₁ _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k₂ _ => ?_)
          have b1 := hM i j k₁ k₁ k₂ k₂
          have b2 := hM j k₂ i k₁ k₁ k₂
          have b3 := hM i k₂ j k₁ k₁ k₂
          have b4 := hM k₁ k₂ i j k₁ k₂
          linarith [abs_add_le
              (dR3 k₁ (dR3 k₁ (dR3 k₂ (dR3 k₂ (fun w => h w i j)))) y -
                dR3 i (dR3 k₁ (dR3 k₁ (dR3 k₂ (fun w => h w j k₂)))) y -
                dR3 j (dR3 k₁ (dR3 k₁ (dR3 k₂ (fun w => h w i k₂)))) y)
              (dR3 i (dR3 j (dR3 k₁ (dR3 k₂ (fun w => h w k₁ k₂)))) y),
            abs_sub
              (dR3 k₁ (dR3 k₁ (dR3 k₂ (dR3 k₂ (fun w => h w i j)))) y -
                dR3 i (dR3 k₁ (dR3 k₁ (dR3 k₂ (fun w => h w j k₂)))) y)
              (dR3 j (dR3 k₁ (dR3 k₁ (dR3 k₂ (fun w => h w i k₂)))) y),
            abs_sub
              (dR3 k₁ (dR3 k₁ (dR3 k₂ (dR3 k₂ (fun w => h w i j)))) y)
              (dR3 i (dR3 k₁ (dR3 k₁ (dR3 k₂ (fun w => h w j k₂)))) y)]
    _ = 36 * M := by simp [Finset.sum_const, Finset.card_univ]; linarith [hM_nn]

/-- Commutation `dR3 k (fun y => saintVenantSol3D h y i j) = saintVenantSol3D (dR3 k h) · i j`! -/
lemma dR3_saintVenantSol3D_eq {h : AnisoMatR 3}
    (hh : ∀ r s : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun w => h w r s))
    (k i j : Fin 3) (y : R3) :
    dR3 k (fun w => saintVenantSol3D h w i j) y =
      saintVenantSol3D (fun w r s => dR3 k (fun u => h u r s) w) y i j := by
  have hh4 : ∀ r s : Fin 3, ContDiff ℝ (4 : ℕ∞) (fun w => h w r s) :=
    fun r s => (hh r s).of_le (by norm_num)
  have hdh4 : ∀ r s : Fin 3, ContDiff ℝ (4 : ℕ∞) (dR3 k (fun w => h w r s)) :=
    fun r s => contDiff_nat_dR3 (m := 4) k ((hh r s) : ContDiff ℝ ((4 + 1 : ℕ) : ℕ∞) _)
  have hcomm4 : ∀ (a₁ a₂ a₃ a₄ : Fin 3) {g : R3 → ℝ}, ContDiff ℝ (5 : ℕ∞) g →
      ∀ w : R3, dR3 k (dR3 a₁ (dR3 a₂ (dR3 a₃ (dR3 a₄ g)))) w =
        dR3 a₁ (dR3 a₂ (dR3 a₃ (dR3 a₄ (dR3 k g)))) w := fun a₁ a₂ a₃ a₄ {g} hg w => by
    have hg2 : ContDiff ℝ (2 : ℕ∞) g := hg.of_le (by norm_num)
    have h4 : dR3 k (dR3 a₄ g) = dR3 a₄ (dR3 k g) :=
      funext fun u => dR3_comm_of_contDiff_two hg2 k a₄ u
    have hg_a4 : ContDiff ℝ (4 : ℕ∞) (dR3 a₄ g) :=
      contDiff_nat_dR3 (m := 4) a₄ (hg : ContDiff ℝ ((4 + 1 : ℕ) : ℕ∞) g)
    have h3 : dR3 k (dR3 a₃ (dR3 a₄ g)) = dR3 a₃ (dR3 a₄ (dR3 k g)) :=
      funext fun u => by
        rw [dR3_comm_of_contDiff_two (hg_a4.of_le (by norm_num)) k a₃ u, h4]
    have hg_a34 : ContDiff ℝ (3 : ℕ∞) (dR3 a₃ (dR3 a₄ g)) :=
      contDiff_nat_dR3 (m := 3) a₃ (hg_a4 : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) _)
    have h2 : dR3 k (dR3 a₂ (dR3 a₃ (dR3 a₄ g))) = dR3 a₂ (dR3 a₃ (dR3 a₄ (dR3 k g))) :=
      funext fun u => by
        rw [dR3_comm_of_contDiff_two (hg_a34.of_le (by norm_num)) k a₂ u, h3]
    have hg_a234 : ContDiff ℝ (2 : ℕ∞) (dR3 a₂ (dR3 a₃ (dR3 a₄ g))) :=
      contDiff_nat_dR3 (m := 2) a₂ (hg_a34 : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) _)
    rw [dR3_comm_of_contDiff_two hg_a234 k a₁ w, h2]
  have hfn : (fun w => saintVenantSol3D h w i j) =
      fun w => ∑ k₁ : Fin 3, ∑ k₂ : Fin 3,
        (dR3 k₁ (dR3 k₁ (dR3 k₂ (dR3 k₂ (fun u => h u i j)))) w -
          dR3 i (dR3 k₁ (dR3 k₁ (dR3 k₂ (fun u => h u j k₂)))) w -
          dR3 j (dR3 k₁ (dR3 k₁ (dR3 k₂ (fun u => h u i k₂)))) w +
          dR3 i (dR3 j (dR3 k₁ (dR3 k₂ (fun u => h u k₁ k₂)))) w) :=
    funext fun w => saintVenantSol3D_eq_sum_fourth_partials hh4 w i j
  have hd4_diff : ∀ (a₁ a₂ a₃ a₄ r s : Fin 3),
      Differentiable ℝ (dR3 a₁ (dR3 a₂ (dR3 a₃ (dR3 a₄ (fun u => h u r s))))) :=
    fun a₁ a₂ a₃ a₄ r s =>
      (contDiff_nat_dR3 (m := 1) a₁
        (contDiff_nat_dR3 (m := 2) a₂
          (contDiff_nat_dR3 (m := 3) a₃
            (contDiff_nat_dR3 (m := 4) a₄
              ((hh r s) : ContDiff ℝ ((4 + 1 : ℕ) : ℕ∞) _))))).differentiable one_ne_zero
  have hterm_diff : ∀ k₁ k₂ : Fin 3, Differentiable ℝ
      (fun w =>
        dR3 k₁ (dR3 k₁ (dR3 k₂ (dR3 k₂ (fun u => h u i j)))) w -
          dR3 i (dR3 k₁ (dR3 k₁ (dR3 k₂ (fun u => h u j k₂)))) w -
          dR3 j (dR3 k₁ (dR3 k₁ (dR3 k₂ (fun u => h u i k₂)))) w +
          dR3 i (dR3 j (dR3 k₁ (dR3 k₂ (fun u => h u k₁ k₂)))) w) := fun k₁ k₂ =>
    (((hd4_diff k₁ k₁ k₂ k₂ i j).sub (hd4_diff i k₁ k₁ k₂ j k₂)).sub
      (hd4_diff j k₁ k₁ k₂ i k₂)).add (hd4_diff i j k₁ k₂ k₁ k₂)
  rw [hfn, saintVenantSol3D_eq_sum_fourth_partials hdh4 y i j,
    dR3_finset_sum_3D k (fun k₁ => by
      have heq : (fun w => ∑ k₂ : Fin 3,
          (dR3 k₁ (dR3 k₁ (dR3 k₂ (dR3 k₂ (fun u => h u i j)))) w -
            dR3 i (dR3 k₁ (dR3 k₁ (dR3 k₂ (fun u => h u j k₂)))) w -
            dR3 j (dR3 k₁ (dR3 k₁ (dR3 k₂ (fun u => h u i k₂)))) w +
            dR3 i (dR3 j (dR3 k₁ (dR3 k₂ (fun u => h u k₁ k₂)))) w)) =
        fun w =>
          ((dR3 k₁ (dR3 k₁ (dR3 0 (dR3 0 (fun u => h u i j)))) w -
              dR3 i (dR3 k₁ (dR3 k₁ (dR3 0 (fun u => h u j 0)))) w -
              dR3 j (dR3 k₁ (dR3 k₁ (dR3 0 (fun u => h u i 0)))) w +
              dR3 i (dR3 j (dR3 k₁ (dR3 0 (fun u => h u k₁ 0)))) w) +
            (dR3 k₁ (dR3 k₁ (dR3 1 (dR3 1 (fun u => h u i j)))) w -
              dR3 i (dR3 k₁ (dR3 k₁ (dR3 1 (fun u => h u j 1)))) w -
              dR3 j (dR3 k₁ (dR3 k₁ (dR3 1 (fun u => h u i 1)))) w +
              dR3 i (dR3 j (dR3 k₁ (dR3 1 (fun u => h u k₁ 1)))) w)) +
          (dR3 k₁ (dR3 k₁ (dR3 2 (dR3 2 (fun u => h u i j)))) w -
            dR3 i (dR3 k₁ (dR3 k₁ (dR3 2 (fun u => h u j 2)))) w -
            dR3 j (dR3 k₁ (dR3 k₁ (dR3 2 (fun u => h u i 2)))) w +
            dR3 i (dR3 j (dR3 k₁ (dR3 2 (fun u => h u k₁ 2)))) w) :=
        funext fun _ => by simp [Fin.sum_univ_three, add_assoc]
      rw [heq]; exact ((hterm_diff k₁ 0).add (hterm_diff k₁ 1)).add (hterm_diff k₁ 2)) y]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [dR3_finset_sum_3D k (fun k₂ => hterm_diff k₁ k₂) y]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  have hd_s1 : Differentiable ℝ
      (fun w => dR3 k₁ (dR3 k₁ (dR3 k₂ (dR3 k₂ (fun u => h u i j)))) w -
        dR3 i (dR3 k₁ (dR3 k₁ (dR3 k₂ (fun u => h u j k₂)))) w) :=
    (hd4_diff k₁ k₁ k₂ k₂ i j).sub (hd4_diff i k₁ k₁ k₂ j k₂)
  have hd_s2 : Differentiable ℝ
      (fun w => (dR3 k₁ (dR3 k₁ (dR3 k₂ (dR3 k₂ (fun u => h u i j)))) w -
        dR3 i (dR3 k₁ (dR3 k₁ (dR3 k₂ (fun u => h u j k₂)))) w) -
        dR3 j (dR3 k₁ (dR3 k₁ (dR3 k₂ (fun u => h u i k₂)))) w) :=
    hd_s1.sub (hd4_diff j k₁ k₁ k₂ i k₂)
  rw [dR3_add_apply hd_s2 (hd4_diff i j k₁ k₂ k₁ k₂) k y,
    dR3_sub_apply hd_s1 (hd4_diff j k₁ k₁ k₂ i k₂) k y,
    dR3_sub_apply (hd4_diff k₁ k₁ k₂ k₂ i j) (hd4_diff i k₁ k₁ k₂ j k₂) k y,
    hcomm4 k₁ k₁ k₂ k₂ (hh i j) y,
    hcomm4 i k₁ k₁ k₂ (hh j k₂) y,
    hcomm4 j k₁ k₁ k₂ (hh i k₂) y,
    hcomm4 i j k₁ k₂ (hh k₁ k₂) y]

/-- **Rotation-Invariant Bounds on `saintVenantSol3D (vtiAniso3D (c ∘ Q) (b ∘ Q))` and its 1st &
2nd Partial Derivatives (`≤ 72 * D4`, `≤ 72 * D5`, `≤ 72 * D6`):** -/
theorem saintVenantSol3D_vtiAniso3D_rot_bounds (Q : R3 ≃ₗᵢ[ℝ] R3)
    {c b : R3 → ℝ} {D4 D5 D6 : ℝ}
    (hD4_nn : 0 ≤ D4) (hD5_nn : 0 ≤ D5) (hD6_nn : 0 ≤ D6)
    (hc : ContDiff ℝ (6 : ℕ∞) c) (hb : ContDiff ℝ (6 : ℕ∞) b)
    (hD4 : ∀ z : R3, ‖iteratedFDeriv ℝ 4 c z‖ ≤ D4 ∧ ‖iteratedFDeriv ℝ 4 b z‖ ≤ D4)
    (hD5 : ∀ z : R3, ‖iteratedFDeriv ℝ 5 c z‖ ≤ D5 ∧ ‖iteratedFDeriv ℝ 5 b z‖ ≤ D5)
    (hD6 : ∀ z : R3, ‖iteratedFDeriv ℝ 6 c z‖ ≤ D6 ∧ ‖iteratedFDeriv ℝ 6 b z‖ ≤ D6)
    (y : R3) (i j k : Fin 3) :
    let h_rot := vtiAniso3D (c ∘ Q) (b ∘ Q)
    |saintVenantSol3D h_rot y i j| ≤ 72 * D4 ∧
    |dR3 k (fun w => saintVenantSol3D h_rot w i j) y| ≤ 72 * D5 ∧
    |dR3 k (dR3 k (fun w => saintVenantSol3D h_rot w i j)) y| ≤ 72 * D6 := by
  intro h_rot
  have hc_rot6 : ContDiff ℝ (6 : ℕ∞) (c ∘ Q) := hc.comp Q.contDiff
  have hb_rot6 : ContDiff ℝ (6 : ℕ∞) (b ∘ Q) := hb.comp Q.contDiff
  have hh_cd6 : ∀ r s : Fin 3, ContDiff ℝ (6 : ℕ∞) (fun w => h_rot w r s) :=
    fun r s => contDiff_vtiAniso3D hc_rot6 hb_rot6 r s
  have hentry_eq : ∀ r s : Fin 3,
      (fun w => h_rot w r s) =
        fun w => (if r = s then (c ∘ Q) w else 0) + (if r = 2 ∧ s = 2 then (b ∘ Q) w else 0) :=
    fun r s => funext fun w => by
      simp [h_rot, vtiAniso3D, conformalAniso3D_apply, uniaxialAxis2Aniso3D]
  have hd_ite4 : ∀ {g : R3 → ℝ} {D : ℝ} (P : Prop) [Decidable P],
      0 ≤ D → (∀ a₁ a₂ a₃ a₄ : Fin 3, |dR3 a₁ (dR3 a₂ (dR3 a₃ (dR3 a₄ g))) y| ≤ D) →
      ∀ a₁ a₂ a₃ a₄ : Fin 3,
        |dR3 a₁ (dR3 a₂ (dR3 a₃ (dR3 a₄ (fun w => if P then g w else 0)))) y| ≤ D :=
    fun {g D} P _ hD_nn hbd a₁ a₂ a₃ a₄ => by
      by_cases hP : P
      · simp only [hP, ↓reduceIte]; exact hbd a₁ a₂ a₃ a₄
      · simp only [hP, ↓reduceIte]
        have h0 : ∀ a : Fin 3, dR3 a (fun _ : R3 => (0 : ℝ)) = fun _ => 0 := fun a => by
          funext w; unfold dR3; simp
        rw [h0 a₄, h0 a₃, h0 a₂, h0 a₁, abs_zero]; exact hD_nn
  have hd4_add : ∀ {f₁ f₂ : R3 → ℝ}, ContDiff ℝ (4 : ℕ∞) f₁ → ContDiff ℝ (4 : ℕ∞) f₂ →
      ∀ a₁ a₂ a₃ a₄ : Fin 3,
        dR3 a₁ (dR3 a₂ (dR3 a₃ (dR3 a₄ (fun w => f₁ w + f₂ w)))) y =
          dR3 a₁ (dR3 a₂ (dR3 a₃ (dR3 a₄ f₁))) y +
            dR3 a₁ (dR3 a₂ (dR3 a₃ (dR3 a₄ f₂))) y := fun {f₁ f₂} hf₁ hf₂ a₁ a₂ a₃ a₄ => by
    have h1 : dR3 a₄ (fun w => f₁ w + f₂ w) = fun w => dR3 a₄ f₁ w + dR3 a₄ f₂ w :=
      funext fun w => dR3_add_apply (hf₁.differentiable (by norm_num))
        (hf₂.differentiable (by norm_num)) a₄ w
    have hf₁_3 := contDiff_nat_dR3 (m := 3) a₄ (hf₁ : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) _)
    have hf₂_3 := contDiff_nat_dR3 (m := 3) a₄ (hf₂ : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) _)
    have h2 : dR3 a₃ (fun w => dR3 a₄ f₁ w + dR3 a₄ f₂ w) =
        fun w => dR3 a₃ (dR3 a₄ f₁) w + dR3 a₃ (dR3 a₄ f₂) w :=
      funext fun w => dR3_add_apply (hf₁_3.differentiable (by norm_num))
        (hf₂_3.differentiable (by norm_num)) a₃ w
    have hf₁_2 := contDiff_nat_dR3 (m := 2) a₃ (hf₁_3 : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) _)
    have hf₂_2 := contDiff_nat_dR3 (m := 2) a₃ (hf₂_3 : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) _)
    have h3 : dR3 a₂ (fun w => dR3 a₃ (dR3 a₄ f₁) w + dR3 a₃ (dR3 a₄ f₂) w) =
        fun w => dR3 a₂ (dR3 a₃ (dR3 a₄ f₁)) w + dR3 a₂ (dR3 a₃ (dR3 a₄ f₂)) w :=
      funext fun w => dR3_add_apply (hf₁_2.differentiable (by norm_num))
        (hf₂_2.differentiable (by norm_num)) a₂ w
    have hf₁_1 := contDiff_nat_dR3 (m := 1) a₂ (hf₁_2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)
    have hf₂_1 := contDiff_nat_dR3 (m := 1) a₂ (hf₂_2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)
    rw [h1, h2, h3]
    exact dR3_add_apply (hf₁_1.differentiable one_ne_zero)
      (hf₂_1.differentiable one_ne_zero) a₁ y
  have hcd_ite : ∀ {g : R3 → ℝ} {m : ℕ} (P : Prop) [Decidable P],
      ContDiff ℝ ((m : ℕ) : ℕ∞) g → ContDiff ℝ ((m : ℕ) : ℕ∞) (fun w => if P then g w else 0) :=
    fun P _ hg => by
      by_cases hP : P
      · simp only [hP, ↓reduceIte]; exact hg
      · simp only [hP, ↓reduceIte]; exact contDiff_const
  -- 1. Order 0 on saintVenantSol3D:
  have hb0 : |saintVenantSol3D h_rot y i j| ≤ 72 * D4 := by
    have h72 : 72 * D4 = 36 * (2 * D4) := by ring
    rw [h72]
    refine abs_saintVenantSol3D_le_of_fourth_partials
      (fun r s => (hh_cd6 r s).of_le (by norm_num)) (fun r s a₁ a₂ a₃ a₄ => ?_) i j
    rw [hentry_eq r s,
      hd4_add (hcd_ite (m := 4) (r = s) (hc_rot6.of_le (by norm_num)))
        (hcd_ite (m := 4) (r = 2 ∧ s = 2) (hb_rot6.of_le (by norm_num))) a₁ a₂ a₃ a₄]
    have h1 := hd_ite4 (r = s) hD4_nn
      (fun b₁ b₂ b₃ b₄ => abs_dR3_four_comp_le (Q := Q) (hc.of_le (by norm_num))
        (fun z => (hD4 z).1) b₁ b₂ b₃ b₄ y) a₁ a₂ a₃ a₄
    have h2 := hd_ite4 (r = 2 ∧ s = 2) hD4_nn
      (fun b₁ b₂ b₃ b₄ => abs_dR3_four_comp_le (Q := Q) (hb.of_le (by norm_num))
        (fun z => (hD4 z).2) b₁ b₂ b₃ b₄ y) a₁ a₂ a₃ a₄
    linarith [abs_add_le
      (dR3 a₁ (dR3 a₂ (dR3 a₃ (dR3 a₄ (fun w => if r = s then (c ∘ Q) w else 0)))) y)
      (dR3 a₁ (dR3 a₂ (dR3 a₃ (dR3 a₄ (fun w => if r = 2 ∧ s = 2 then (b ∘ Q) w else 0)))) y)]
  -- 2. Order 1 (`dR3 k`) on saintVenantSol3D:
  let h_rot1 : AnisoMatR 3 := fun w r s => dR3 k (fun u => h_rot u r s) w
  have hh1_cd5 : ∀ r s : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun w => h_rot1 w r s) :=
    fun r s => contDiff_nat_dR3 (m := 5) k ((hh_cd6 r s) : ContDiff ℝ ((5 + 1 : ℕ) : ℕ∞) _)
  have hentry1_eq : ∀ r s : Fin 3,
      (fun w => h_rot1 w r s) =
        fun w => (if r = s then dR3 k (c ∘ Q) w else 0) +
          (if r = 2 ∧ s = 2 then dR3 k (b ∘ Q) w else 0) := fun r s =>
    funext fun w => by
      change dR3 k (fun u => h_rot u r s) w = _
      rw [hentry_eq r s,
        dR3_add_apply
          ((hcd_ite (m := 1) (r = s) (hc_rot6.of_le (by norm_num))).differentiable one_ne_zero)
          ((hcd_ite (m := 1) (r = 2 ∧ s = 2) (hb_rot6.of_le (by norm_num))).differentiable
            one_ne_zero) k w]
      have h_ite_d : ∀ {g : R3 → ℝ} (P : Prop) [Decidable P],
          dR3 k (fun u => if P then g u else 0) w = if P then dR3 k g w else 0 :=
        fun {g} P _ => by
          by_cases hP : P
          · simp only [hP, ↓reduceIte]
          · simp only [hP, ↓reduceIte]; unfold dR3; simp
      rw [h_ite_d (r = s), h_ite_d (r = 2 ∧ s = 2)]
  have hb1 : |dR3 k (fun w => saintVenantSol3D h_rot w i j) y| ≤ 72 * D5 := by
    rw [dR3_saintVenantSol3D_eq (fun r s => (hh_cd6 r s).of_le (by norm_num)) k i j y]
    have h72 : 72 * D5 = 36 * (2 * D5) := by ring
    rw [h72]
    refine abs_saintVenantSol3D_le_of_fourth_partials
      (fun r s => (hh1_cd5 r s).of_le (by norm_num)) (fun r s a₁ a₂ a₃ a₄ => ?_) i j
    have hdc4 : ContDiff ℝ ((4 : ℕ) : ℕ∞) (dR3 k (c ∘ Q)) :=
      contDiff_nat_dR3 (m := 4) k ((hc_rot6.of_le (by norm_num)) : ContDiff ℝ ((4 + 1 : ℕ) : ℕ∞) _)
    have hdb4 : ContDiff ℝ ((4 : ℕ) : ℕ∞) (dR3 k (b ∘ Q)) :=
      contDiff_nat_dR3 (m := 4) k ((hb_rot6.of_le (by norm_num)) : ContDiff ℝ ((4 + 1 : ℕ) : ℕ∞) _)
    rw [hentry1_eq r s,
      hd4_add (hcd_ite (r = s) hdc4) (hcd_ite (r = 2 ∧ s = 2) hdb4) a₁ a₂ a₃ a₄]
    have h1 := hd_ite4 (r = s) hD5_nn
      (fun b₁ b₂ b₃ b₄ => abs_dR3_five_comp_le (Q := Q) (hc.of_le (by norm_num))
        (fun z => (hD5 z).1) b₁ b₂ b₃ b₄ k y) a₁ a₂ a₃ a₄
    have h2 := hd_ite4 (r = 2 ∧ s = 2) hD5_nn
      (fun b₁ b₂ b₃ b₄ => abs_dR3_five_comp_le (Q := Q) (hb.of_le (by norm_num))
        (fun z => (hD5 z).2) b₁ b₂ b₃ b₄ k y) a₁ a₂ a₃ a₄
    linarith [abs_add_le
      (dR3 a₁ (dR3 a₂ (dR3 a₃ (dR3 a₄ (fun w => if r = s then dR3 k (c ∘ Q) w else 0)))) y)
      (dR3 a₁ (dR3 a₂ (dR3 a₃ (dR3 a₄ (fun w =>
        if r = 2 ∧ s = 2 then dR3 k (b ∘ Q) w else 0)))) y)]
  -- 3. Order 2 (`dR3 k (dR3 k ...)`) on saintVenantSol3D:
  let h_rot2 : AnisoMatR 3 := fun w r s => dR3 k (fun u => h_rot1 u r s) w
  have hh2_cd4 : ∀ r s : Fin 3, ContDiff ℝ (4 : ℕ∞) (fun w => h_rot2 w r s) :=
    fun r s => contDiff_nat_dR3 (m := 4) k ((hh1_cd5 r s) : ContDiff ℝ ((4 + 1 : ℕ) : ℕ∞) _)
  have hentry2_eq : ∀ r s : Fin 3,
      (fun w => h_rot2 w r s) =
        fun w => (if r = s then dR3 k (dR3 k (c ∘ Q)) w else 0) +
          (if r = 2 ∧ s = 2 then dR3 k (dR3 k (b ∘ Q)) w else 0) := fun r s =>
    funext fun w => by
      change dR3 k (fun u => h_rot1 u r s) w = _
      have hdc1 : ContDiff ℝ ((1 : ℕ) : ℕ∞) (dR3 k (c ∘ Q)) :=
        contDiff_nat_dR3 (m := 1) k
          ((hc_rot6.of_le (by norm_num)) : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)
      have hdb1 : ContDiff ℝ ((1 : ℕ) : ℕ∞) (dR3 k (b ∘ Q)) :=
        contDiff_nat_dR3 (m := 1) k
          ((hb_rot6.of_le (by norm_num)) : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)
      rw [hentry1_eq r s,
        dR3_add_apply ((hcd_ite (r = s) hdc1).differentiable one_ne_zero)
          ((hcd_ite (r = 2 ∧ s = 2) hdb1).differentiable one_ne_zero) k w]
      have h_ite_d : ∀ {g : R3 → ℝ} (P : Prop) [Decidable P],
          dR3 k (fun u => if P then g u else 0) w = if P then dR3 k g w else 0 :=
        fun {g} P _ => by
          by_cases hP : P
          · simp only [hP, ↓reduceIte]
          · simp only [hP, ↓reduceIte]; unfold dR3; simp
      rw [h_ite_d (r = s), h_ite_d (r = 2 ∧ s = 2)]
  have hb2 : |dR3 k (dR3 k (fun w => saintVenantSol3D h_rot w i j)) y| ≤ 72 * D6 := by
    have hstep1 : dR3 k (fun w => saintVenantSol3D h_rot w i j) =
        fun w => saintVenantSol3D h_rot1 w i j :=
      funext fun w => dR3_saintVenantSol3D_eq
        (fun r s => (hh_cd6 r s).of_le (by norm_num)) k i j w
    rw [hstep1, dR3_saintVenantSol3D_eq hh1_cd5 k i j y]
    have h72 : 72 * D6 = 36 * (2 * D6) := by ring
    rw [h72]
    refine abs_saintVenantSol3D_le_of_fourth_partials hh2_cd4 (fun r s a₁ a₂ a₃ a₄ => ?_) i j
    have hdc4 : ContDiff ℝ ((4 : ℕ) : ℕ∞) (dR3 k (dR3 k (c ∘ Q))) :=
      contDiff_nat_dR3 (m := 4) k
        (contDiff_nat_dR3 (m := 5) k (hc_rot6 : ContDiff ℝ ((5 + 1 : ℕ) : ℕ∞) _))
    have hdb4 : ContDiff ℝ ((4 : ℕ) : ℕ∞) (dR3 k (dR3 k (b ∘ Q))) :=
      contDiff_nat_dR3 (m := 4) k
        (contDiff_nat_dR3 (m := 5) k (hb_rot6 : ContDiff ℝ ((5 + 1 : ℕ) : ℕ∞) _))
    rw [hentry2_eq r s,
      hd4_add (hcd_ite (r = s) hdc4) (hcd_ite (r = 2 ∧ s = 2) hdb4) a₁ a₂ a₃ a₄]
    have h1 := hd_ite4 (r = s) hD6_nn
      (fun b₁ b₂ b₃ b₄ => abs_dR3_six_comp_le (Q := Q) hc
        (fun z => (hD6 z).1) b₁ b₂ b₃ b₄ k k y) a₁ a₂ a₃ a₄
    have h2 := hd_ite4 (r = 2 ∧ s = 2) hD6_nn
      (fun b₁ b₂ b₃ b₄ => abs_dR3_six_comp_le (Q := Q) hb
        (fun z => (hD6 z).2) b₁ b₂ b₃ b₄ k k y) a₁ a₂ a₃ a₄
    linarith [abs_add_le
      (dR3 a₁ (dR3 a₂ (dR3 a₃ (dR3 a₄
        (fun w => if r = s then dR3 k (dR3 k (c ∘ Q)) w else 0)))) y)
      (dR3 a₁ (dR3 a₂ (dR3 a₃ (dR3 a₄ (fun w =>
        if r = 2 ∧ s = 2 then dR3 k (dR3 k (b ∘ Q)) w else 0)))) y)]
  exact ⟨hb0, hb1, hb2⟩

/-- **Headline Simultaneous Zero-Gauge 3D Tilted Transversely Isotropic (`TTI`, Arbitrary Unit
Symmetry Axis `u_ax ∈ S²`) Disjoint-Patch (`Γ_- ∩ Γ_+ = ∅`) Logarithmic `L²(ℝ³)` Stability
Theorem:**
For **any** unit symmetry axis `u_ax : R3` (`‖u_ax‖ = 1`), any antipodal patch axis `θ₀ : R3`
(`‖θ₀‖ = 1`), and any two near-flat `C⁶` TTI seismic perturbations
`h_m = ttiAniso3D u_ax c_m b_m = c_m I₃ + b_m (u_ax ⊗ u_ax)` (`m = 1, 2`) supported in
`closedBall 0 R_0 ⊂ closedBall 0 R_Ω` (`3 * R_0 ≤ R_Ω`), travel-time discrepancy `≤ δ` across
strictly disjoint antipodal boundary caps `Γ_- × Γ_+` simultaneously bounds **both**
`∫ (c₁ - c₂)²` **and** `∫ (b₁ - b₂)²` by explicit closed-form `O(1 / log(1 / η_0))` rates with
**zero diffeomorphism gauge quotient**! -/
theorem tti_disjoint_patch_simultaneous_log_stability_3D
    {R_0 R_Ω η_dir η_cap ε L_c L_b D4 D5 D6 δ : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hδ_nn : 0 ≤ δ) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hLc_nn : 0 ≤ L_c) (hLb_nn : 0 ≤ L_b)
    (hMw_le : (R_Ω * (L_c + L_b)) * ε ≤ 1 / 2)
    (hD4_nn : 0 ≤ D4) (hD5_nn : 0 ≤ D5) (hD6_nn : 0 ≤ D6)
    {u_ax θ₀ : R3} (hu_ax : ‖u_ax‖ = 1) (hθ₀ : ‖θ₀‖ = 1)
    {c₁ b₁ c₂ b₂ : R3 → ℝ}
    (hc₁_cd : ContDiff ℝ (6 : ℕ∞) c₁) (hb₁_cd : ContDiff ℝ (6 : ℕ∞) b₁)
    (hc₂_cd : ContDiff ℝ (6 : ℕ∞) c₂) (hb₂_cd : ContDiff ℝ (6 : ℕ∞) b₂)
    (hsupp_c₁ : ∀ z : R3, R_0 < ‖z‖ → c₁ z = 0)
    (hsupp_b₁ : ∀ z : R3, R_0 < ‖z‖ → b₁ z = 0)
    (hsupp_c₂ : ∀ z : R3, R_0 < ‖z‖ → c₂ z = 0)
    (hsupp_b₂ : ∀ z : R3, R_0 < ‖z‖ → b₂ z = 0)
    (hc₁_bd : ∀ z : R3, |c₁ z| ≤ ε / 2) (hb₁_bd : ∀ z : R3, |b₁ z| ≤ ε / 2)
    (hc₂_bd : ∀ z : R3, |c₂ z| ≤ ε / 2) (hb₂_bd : ∀ z : R3, |b₂ z| ≤ ε / 2)
    (hc₁_lip : ∀ z w : R3, |fderiv ℝ c₁ z w| ≤ (L_c * ε) * ‖w‖)
    (hb₁_lip : ∀ z w : R3, |fderiv ℝ b₁ z w| ≤ (L_b * ε) * ‖w‖)
    (hc₂_lip : ∀ z w : R3, |fderiv ℝ c₂ z w| ≤ (L_c * ε) * ‖w‖)
    (hb₂_lip : ∀ z w : R3, |fderiv ℝ b₂ z w| ≤ (L_b * ε) * ‖w‖)
    (hD4_1 : ∀ z : R3, ‖iteratedFDeriv ℝ 4 c₁ z‖ ≤ D4 ∧ ‖iteratedFDeriv ℝ 4 b₁ z‖ ≤ D4)
    (hD4_2 : ∀ z : R3, ‖iteratedFDeriv ℝ 4 c₂ z‖ ≤ D4 ∧ ‖iteratedFDeriv ℝ 4 b₂ z‖ ≤ D4)
    (hD5_1 : ∀ z : R3, ‖iteratedFDeriv ℝ 5 c₁ z‖ ≤ D5 ∧ ‖iteratedFDeriv ℝ 5 b₁ z‖ ≤ D5)
    (hD5_2 : ∀ z : R3, ‖iteratedFDeriv ℝ 5 c₂ z‖ ≤ D5 ∧ ‖iteratedFDeriv ℝ 5 b₂ z‖ ≤ D5)
    (hD6_1 : ∀ z : R3, ‖iteratedFDeriv ℝ 6 c₁ z‖ ≤ D6 ∧ ‖iteratedFDeriv ℝ 6 b₁ z‖ ≤ D6)
    (hD6_2 : ∀ z : R3, ‖iteratedFDeriv ℝ 6 c₂ z‖ ≤ D6 ∧ ‖iteratedFDeriv ℝ 6 b₂ z‖ ≤ D6)
    (hpatch_data : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + ttiAniso3D u_ax c₁ b₁ z) p q -
        riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + ttiAniso3D u_ax c₂ b₂ z) p q| ≤ δ)
    (hη_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * (L_c + L_b)) ^ 2) * ε ^ 2))
    (hη_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * (L_c + L_b)) ^ 2) * ε ^ 2) < 1) :
    let α := min (1 / 2 : ℝ) (η_dir / 4)
    let N := Nat.ceil (32 / α)
    let θ_α := (1 / (2 : ℝ)) ^ N
    let L := 3 * R_0
    let η_0 := (2048 * R_0 ^ 2 / α ^ 2) *
      (2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * (L_c + L_b)) ^ 2) * ε ^ 2)
    let A_base := (1 + (2 * (72 * D4) + 1) * L ^ 3) * (1 + (θ_α / (4 * L)) ^ 4)
    let C_SV := 9 * (((A_base ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (26 / (3 * θ_α)) ^ 13) +
      (192 * L ^ 5 * (72 * D5) ^ 2) / θ_α ^ 2)
    let C_dec := 2 * C_SV + 216 * R_0 ^ 3 * (72 * D6) ^ 2
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    (∫ z : R3, (c₁ z - c₂ z) ^ 2 ≤
      (59049 * R_0 ^ 10 * C_dec) / Real.log (1 / η_0)) ∧
    (∫ z : R3, (b₁ z - b₂ z) ^ 2 ≤
      6561 * R_0 ^ 8 *
        ((2 * C_SV) / (Real.log (1 / η_0)) ^ 2 +
          (18 * R_0 ^ 2 * C_dec) / Real.log (1 / η_0))) := by
  intro α N θ_α L η_0 A_base C_SV C_dec
  obtain ⟨B, hB2⟩ := exists_orthonormalBasis_axis2_eq_3D hu_ax
  let Q : R3 ≃ₗᵢ[ℝ] R3 := B.repr.symm
  let θ_rot : R3 := Q.symm θ₀
  have hθ_rot : ‖θ_rot‖ = 1 := by rw [LinearIsometryEquiv.norm_map]; exact hθ₀
  have hRΩ_pos : 0 < R_Ω := by linarith
  have hdisj : Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) :=
    bdryCap3D_disjoint_antipodal hRΩ_pos hcap_le hθ₀
  have hlip_comp : ∀ {g : R3 → ℝ} {L_g : ℝ}, ContDiff ℝ (6 : ℕ∞) g →
      (∀ z w : R3, |fderiv ℝ g z w| ≤ (L_g * ε) * ‖w‖) →
      ∀ y w : R3, |fderiv ℝ (g ∘ Q) y w| ≤ (L_g * ε) * ‖w‖ := fun {g L_g} hg hlip y w => by
    have hfd : fderiv ℝ (g ∘ Q) y w = fderiv ℝ g (Q y) (Q w) := by
      have hd1 : HasFDerivAt g (fderiv ℝ g (Q y)) (Q y) :=
        ((hg.of_le (by norm_num)).differentiable one_ne_zero (Q y)).hasFDerivAt
      have hd2 : HasFDerivAt (fun x : R3 => Q x) Q.toContinuousLinearMap y :=
        Q.toContinuousLinearMap.hasFDerivAt
      rw [(hd1.comp y hd2).fderiv]
      rfl
    rw [hfd, ← LinearIsometryEquiv.norm_map Q w]
    exact hlip (Q y) (Q w)
  have hSV1 := saintVenantSol3D_vtiAniso3D_rot_bounds Q hD4_nn hD5_nn hD6_nn hc₁_cd hb₁_cd
    hD4_1 hD5_1 hD6_1
  have hSV2 := saintVenantSol3D_vtiAniso3D_rot_bounds Q hD4_nn hD5_nn hD6_nn hc₂_cd hb₂_cd
    hD4_2 hD5_2 hD6_2
  have hpatch_rot : ∀ p ∈ bdryCap3D R_Ω (-θ_rot) η_cap, ∀ q ∈ bdryCap3D R_Ω θ_rot η_cap,
      |riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun y => (1 : Matrix (Fin 3) (Fin 3) ℝ) + vtiAniso3D (c₁ ∘ Q) (b₁ ∘ Q) y) p q -
        riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun y => (1 : Matrix (Fin 3) (Fin 3) ℝ) + vtiAniso3D (c₂ ∘ Q) (b₂ ∘ Q) y) p q| ≤ δ := by
    intro p hp q hq
    have hp_neg : -θ_rot = Q.symm (-θ₀) := (map_neg Q.symm θ₀).symm
    rw [hp_neg] at hp
    have hQp : Q p ∈ bdryCap3D R_Ω (-θ₀) η_cap := (mem_bdryCap3D_rot_iff Q R_Ω η_cap (-θ₀) p).mp hp
    have hQq : Q q ∈ bdryCap3D R_Ω θ₀ η_cap := (mem_bdryCap3D_rot_iff Q R_Ω η_cap θ₀ q).mp hq
    have hr1 := riemDist_ttiAniso3D_rot_eq B R_Ω c₁ b₁ p q
    have hr2 := riemDist_ttiAniso3D_rot_eq B R_Ω c₂ b₂ p q
    rw [hB2] at hr1 hr2
    change |riemDist (Metric.closedBall (0 : R3) R_Ω)
        (fun y => (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          vtiAniso3D (fun w => c₁ (B.repr.symm w)) (fun w => b₁ (B.repr.symm w)) y) p q -
      riemDist (Metric.closedBall (0 : R3) R_Ω)
        (fun y => (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          vtiAniso3D (fun w => c₂ (B.repr.symm w)) (fun w => b₂ (B.repr.symm w)) y) p q| ≤ δ
    rw [← hr1, ← hr2]
    exact hpatch_data (Q p) hQp (Q q) hQq
  obtain ⟨_, hc_rot_L2, hb_rot_L2⟩ := vti_disjoint_patch_simultaneous_log_stability_3D
    hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le hδ_nn hε_nn hε_le hLc_nn hLb_nn hMw_le
    (by positivity : 0 ≤ 72 * D4) (by positivity : 0 ≤ 72 * D5) (by positivity : 0 ≤ 72 * D6)
    hθ_rot
    (hc₁_cd.comp Q.contDiff) (hb₁_cd.comp Q.contDiff)
    (hc₂_cd.comp Q.contDiff) (hb₂_cd.comp Q.contDiff)
    (fun y hy => hsupp_c₁ (Q y) (by rwa [LinearIsometryEquiv.norm_map]))
    (fun y hy => hsupp_b₁ (Q y) (by rwa [LinearIsometryEquiv.norm_map]))
    (fun y hy => hsupp_c₂ (Q y) (by rwa [LinearIsometryEquiv.norm_map]))
    (fun y hy => hsupp_b₂ (Q y) (by rwa [LinearIsometryEquiv.norm_map]))
    (fun y => hc₁_bd (Q y)) (fun y => hb₁_bd (Q y))
    (fun y => hc₂_bd (Q y)) (fun y => hb₂_bd (Q y))
    (hlip_comp hc₁_cd hc₁_lip) (hlip_comp hb₁_cd hb₁_lip)
    (hlip_comp hc₂_cd hc₂_lip) (hlip_comp hb₂_cd hb₂_lip)
    (fun y i j => (hSV1 y i j 0).1) (fun y i j => (hSV2 y i j 0).1)
    (fun y i j k => (hSV1 y i j k).2.1) (fun y i j k => (hSV2 y i j k).2.1)
    (fun y i j k => (hSV1 y i j k).2.2) (fun y i j k => (hSV2 y i j k).2.2)
    hpatch_rot hη_pos hη_lt1
  have hmp : MeasurePreserving Q volume volume := B.measurePreserving_repr_symm
  have hc_int_eq : (∫ y : R3, ((c₁ ∘ Q) y - (c₂ ∘ Q) y) ^ 2) =
      ∫ z : R3, (c₁ z - c₂ z) ^ 2 :=
    hmp.integral_comp Q.toHomeomorph.measurableEmbedding (fun z => (c₁ z - c₂ z) ^ 2)
  have hb_int_eq : (∫ y : R3, ((b₁ ∘ Q) y - (b₂ ∘ Q) y) ^ 2) =
      ∫ z : R3, (b₁ z - b₂ z) ^ 2 :=
    hmp.integral_comp Q.toHomeomorph.measurableEmbedding (fun z => (b₁ z - b₂ z) ^ 2)
  rw [hc_int_eq] at hc_rot_L2
  rw [hb_int_eq] at hb_rot_L2
  exact ⟨hdisj, hc_rot_L2, hb_rot_L2⟩

/-- **Exact Zero-Gauge Arbitrary-Axis TTI Pointwise Uniqueness (`c₁ = c₂ ∧ b₁ = b₂`):**
For **any** unit symmetry axis `u_ax ∈ S²` (`‖u_ax‖ = 1`), if two `C⁵` Tilted Transversely
Isotropic perturbations `ttiAniso3D u_ax c₁ b₁` and `ttiAniso3D u_ax c₂ b₂` supported in
`closedBall 0 R_0` (`0 < R_0`) have equal `rayTransform2` along any arbitrarily small open
direction cap `‖θ - θ₀‖ < η_dir` (`0 < η_dir`), then
**`c₁ z = c₂ z` AND `b₁ z = b₂ z` at every point `z ∈ ℝ³`**! -/
theorem tti_disjoint_patch_exact_uniqueness_3D
    {R_0 η_dir : ℝ} (hR0_pos : 0 < R_0) (hη_dir_pos : 0 < η_dir)
    {u_ax θ₀ : R3} (hu_ax : ‖u_ax‖ = 1) (hθ₀ : ‖θ₀‖ = 1)
    {c₁ b₁ c₂ b₂ : R3 → ℝ}
    (hc₁_cd : ContDiff ℝ (5 : ℕ∞) c₁) (hb₁_cd : ContDiff ℝ (5 : ℕ∞) b₁)
    (hc₂_cd : ContDiff ℝ (5 : ℕ∞) c₂) (hb₂_cd : ContDiff ℝ (5 : ℕ∞) b₂)
    (hsupp_c₁ : ∀ z : R3, R_0 < ‖z‖ → c₁ z = 0)
    (hsupp_b₁ : ∀ z : R3, R_0 < ‖z‖ → b₁ z = 0)
    (hsupp_c₂ : ∀ z : R3, R_0 < ‖z‖ → c₂ z = 0)
    (hsupp_b₂ : ∀ z : R3, R_0 < ‖z‖ → b₂ z = 0)
    (hcap_eq : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      rayTransform2 (realAnisoToSymTensor2 (ttiAniso3D u_ax c₁ b₁)) x θ =
        rayTransform2 (realAnisoToSymTensor2 (ttiAniso3D u_ax c₂ b₂)) x θ) :
    (∀ z : R3, c₁ z = c₂ z) ∧ (∀ z : R3, b₁ z = b₂ z) := by
  obtain ⟨B, hB2⟩ := exists_orthonormalBasis_axis2_eq_3D hu_ax
  let Q : R3 ≃ₗᵢ[ℝ] R3 := B.repr.symm
  let θ_rot : R3 := Q.symm θ₀
  have hθ_rot : ‖θ_rot‖ = 1 := by rw [LinearIsometryEquiv.norm_map]; exact hθ₀
  have hcap_rot : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ_rot‖ < η_dir → ⟪θ, x⟫ = 0 →
      rayTransform2 (realAnisoToSymTensor2 (vtiAniso3D (c₁ ∘ Q) (b₁ ∘ Q))) x θ =
        rayTransform2 (realAnisoToSymTensor2 (vtiAniso3D (c₂ ∘ Q) (b₂ ∘ Q))) x θ := by
    intro θ x hθ hdir horth
    have hr1 := rayTransform2_ttiAniso3D_rot_eq B c₁ b₁ x θ
    have hr2 := rayTransform2_ttiAniso3D_rot_eq B c₂ b₂ x θ
    rw [hB2] at hr1 hr2
    change rayTransform2
        (realAnisoToSymTensor2
          (vtiAniso3D (fun w => c₁ (B.repr.symm w)) (fun w => b₁ (B.repr.symm w)))) x θ =
      rayTransform2
        (realAnisoToSymTensor2
          (vtiAniso3D (fun w => c₂ (B.repr.symm w)) (fun w => b₂ (B.repr.symm w)))) x θ
    rw [← hr1, ← hr2]
    have hQθ : ‖Q θ‖ = 1 := by rw [LinearIsometryEquiv.norm_map]; exact hθ
    have hQdir : ‖Q θ - θ₀‖ < η_dir := by
      have hsub : Q θ - θ₀ = Q (θ - θ_rot) := by
        dsimp only [θ_rot]; rw [map_sub, LinearIsometryEquiv.apply_symm_apply]
      rw [hsub, LinearIsometryEquiv.norm_map]; exact hdir
    have hQorth : ⟪Q θ, Q x⟫ = 0 := by rw [LinearIsometryEquiv.inner_map_map]; exact horth
    exact hcap_eq (Q θ) (Q x) hQθ hQdir hQorth
  obtain ⟨hc_eq, hb_eq⟩ := vti_disjoint_patch_exact_uniqueness_3D
    hR0_pos hη_dir_pos hθ_rot
    (hc₁_cd.comp Q.contDiff) (hb₁_cd.comp Q.contDiff)
    (hc₂_cd.comp Q.contDiff) (hb₂_cd.comp Q.contDiff)
    (fun y hy => hsupp_c₁ (Q y) (by rwa [LinearIsometryEquiv.norm_map]))
    (fun y hy => hsupp_b₁ (Q y) (by rwa [LinearIsometryEquiv.norm_map]))
    (fun y hy => hsupp_c₂ (Q y) (by rwa [LinearIsometryEquiv.norm_map]))
    (fun y hy => hsupp_b₂ (Q y) (by rwa [LinearIsometryEquiv.norm_map]))
    hcap_rot
  refine ⟨fun z => ?_, fun z => ?_⟩
  · simpa [Q] using hc_eq (Q.symm z)
  · simpa [Q] using hb_eq (Q.symm z)

/-! ## Section 3: Non-Vacuous Full-Shear Body-Diagonal (`u_ax = (1/√3, 1/√3, 1/√3)`)
    `C^∞_c(B(0, R_0))` TTI Seismic Witness -/

/-- **Non-Vacuous Full-Shear Off-Axis (`u_ax = (1/√3, 1/√3, 1/√3)`) `C^∞_c(B(0, R_0))` TTI Seismic
Witness:**
For every core radius `0 < R_0`, domain radius `3 * R_0 ≤ R_Ω`, and near-flat threshold
`0 < ε ≤ 1 / 4`, there exist an explicit tilted body-diagonal unit symmetry axis `u_ax ∈ S²`
(`‖u_ax‖ = 1`), `C^∞_c(B(0, R_0))` TTI profiles `c_wit, b_wit`, and bounds
`L_c, L_b, D4, D5, D6 ≥ 0` satisfying **all** rotation-invariant hypotheses of
`tti_disjoint_patch_simultaneous_log_stability_3D`, with `c_wit 0 ≠ 0`, `b_wit 0 ≠ 0`, and
**all 6 off-diagonal shear entries strictly non-zero at the origin**
(`∀ i j : Fin 3, i ≠ j → ttiAniso3D u_ax c_wit b_wit 0 i j ≠ 0`)! -/
theorem concrete_tilted_tti_full_shear_witness_3D
    {R_0 R_Ω ε : ℝ} (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) :
    ∃ (u_ax : R3) (c_wit b_wit : R3 → ℝ) (L_c L_b D4 D5 D6 : ℝ),
      ‖u_ax‖ = 1 ∧
      0 ≤ L_c ∧ 0 ≤ L_b ∧
      (R_Ω * (L_c + L_b)) * ε ≤ 1 / 2 ∧
      0 ≤ D4 ∧ 0 ≤ D5 ∧ 0 ≤ D6 ∧
      (∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) c_wit ∧ ContDiff ℝ ((m : ℕ) : ℕ∞) b_wit) ∧
      (∀ z : R3, R_0 < ‖z‖ → c_wit z = 0 ∧ b_wit z = 0) ∧
      c_wit 0 ≠ 0 ∧ b_wit 0 ≠ 0 ∧
      (∀ i j : Fin 3, i ≠ j → ttiAniso3D u_ax c_wit b_wit 0 i j ≠ 0) ∧
      (∀ z : R3, |c_wit z| ≤ ε / 2 ∧ |b_wit z| ≤ ε / 2) ∧
      (∀ z w : R3, |fderiv ℝ c_wit z w| ≤ (L_c * ε) * ‖w‖ ∧
        |fderiv ℝ b_wit z w| ≤ (L_b * ε) * ‖w‖) ∧
      (∀ z : R3, ‖iteratedFDeriv ℝ 4 c_wit z‖ ≤ D4 ∧ ‖iteratedFDeriv ℝ 4 b_wit z‖ ≤ D4) ∧
      (∀ z : R3, ‖iteratedFDeriv ℝ 5 c_wit z‖ ≤ D5 ∧ ‖iteratedFDeriv ℝ 5 b_wit z‖ ≤ D5) ∧
      (∀ z : R3, ‖iteratedFDeriv ℝ 6 c_wit z‖ ≤ D6 ∧ ‖iteratedFDeriv ℝ 6 b_wit z‖ ≤ D6) := by
  let s3 : ℝ := 1 / Real.sqrt 3
  let u_ax : R3 := mkR3 s3 s3 s3
  have hs3_sq : s3 ^ 2 = 1 / 3 := by
    dsimp only [s3]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hu_ax : ‖u_ax‖ = 1 := by
    have hnsq : ‖u_ax‖ ^ 2 = 1 := by
      rw [norm_sq_R3_eq_sum, Fin.sum_univ_three]
      simp only [u_ax, mkR3_apply_0, mkR3_apply_1, mkR3_apply_2, hs3_sq]
      norm_num
    nlinarith only [norm_nonneg u_ax, hnsq]
  obtain ⟨c_wit, b_wit, L_c, L_b, _, _, _,
      hLc_nn, hLb_nn, hMw_le, _, _, _,
      hcb_cd, hcb_supp, hc0_ne, hb0_ne, _, _, hcb_bd, hcb_lip, _, _⟩ :=
    concrete_vti_two_param_witness_3D hR0_pos hR0_core hε_pos hε_le
  -- Bound ‖iteratedFDeriv ℝ r c_wit z‖ + ‖iteratedFDeriv ℝ r b_wit z‖ globally on ℝ³:
  have hex_D : ∀ r : ℕ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ z : R3, ‖iteratedFDeriv ℝ r c_wit z‖ ≤ D ∧ ‖iteratedFDeriv ℝ r b_wit z‖ ≤ D := fun r => by
    let F_r : R3 → ℝ := fun z =>
      ‖iteratedFDeriv ℝ r c_wit z‖ + ‖iteratedFDeriv ℝ r b_wit z‖
    have hF_cont : Continuous F_r :=
      (((hcb_cd r).1.continuous_iteratedFDeriv').norm).add
        (((hcb_cd r).2.continuous_iteratedFDeriv').norm)
    obtain ⟨mr, hmr⟩ := (isCompact_closedBall (0 : R3) (2 * R_0)).exists_bound_of_continuousOn
      hF_cont.continuousOn
    refine ⟨max mr 0 + 1, by positivity, fun z => ?_⟩
    by_cases hz : ‖z‖ ≤ 2 * R_0
    · have h1 := hmr z (by rwa [Metric.mem_closedBall, dist_zero_right])
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at h1
      exact ⟨by linarith [norm_nonneg (iteratedFDeriv ℝ r b_wit z), le_max_left mr 0],
        by linarith [norm_nonneg (iteratedFDeriv ℝ r c_wit z), le_max_left mr 0]⟩
    · let Uo : Set R3 := {w : R3 | R_0 < ‖w‖}
      have hUo : IsOpen Uo := isOpen_lt continuous_const continuous_norm
      have hzUo : z ∈ Uo := by change R_0 < ‖z‖; linarith [not_le.mp hz]
      have hevc : c_wit =ᶠ[𝓝 z] (0 : R3 → ℝ) :=
        Filter.eventually_of_mem (hUo.mem_nhds hzUo) fun w hw => (hcb_supp w hw).1
      have hevb : b_wit =ᶠ[𝓝 z] (0 : R3 → ℝ) :=
        Filter.eventually_of_mem (hUo.mem_nhds hzUo) fun w hw => (hcb_supp w hw).2
      rw [(hevc.iteratedFDeriv ℝ r).eq_of_nhds, (hevb.iteratedFDeriv ℝ r).eq_of_nhds,
        iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      exact ⟨by positivity, by positivity⟩
  obtain ⟨D4, hD4_nn, hD4⟩ := hex_D 4
  obtain ⟨D5, hD5_nn, hD5⟩ := hex_D 5
  obtain ⟨D6, hD6_nn, hD6⟩ := hex_D 6
  refine ⟨u_ax, c_wit, b_wit, L_c, L_b, D4, D5, D6,
    hu_ax, hLc_nn, hLb_nn, hMw_le, hD4_nn, hD5_nn, hD6_nn,
    hcb_cd, hcb_supp, hc0_ne, hb0_ne, ?_, hcb_bd, hcb_lip, hD4, hD5, hD6⟩
  intro i j hij
  have hu_coord : ∀ k : Fin 3, u_ax k = s3 := fun k => by
    fin_cases k <;> simp [u_ax]
  change conformalAniso3D c_wit 0 i j + b_wit 0 * (u_ax i * u_ax j) ≠ 0
  rw [conformalAniso3D_apply, hu_coord i, hu_coord j, ← sq, hs3_sq]
  simp only [hij, ↓reduceIte, zero_add]
  exact mul_ne_zero hb0_ne (by norm_num)

end MathlibExt.Analysis.Scattering.GeneralAxisTransverselyIsotropicBoundaryRigidity3D
