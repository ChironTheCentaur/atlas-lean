/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.GeneralAxisTransverselyIsotropicBoundaryRigidity3D

/-!
# Zero-Gauge 3D Orthotropic Seismic & Arbitrary-Frame Biaxial-Crystal Near-Flat Boundary Rigidity

This module establishes **Rung 10** of the 3D partial-data near-flat boundary rigidity stack:
**simultaneous zero-gauge 3-parameter recovery and explicit quantitative logarithmic `L²(ℝ³)`
stability** for 3D **Orthotropic Seismic / Arbitrary-Frame Biaxial-Crystal** metric perturbations
$$g(z) = I_3 + \sum_{r=0}^{2} a_r(z)\, (B_r \otimes B_r), \qquad B = (B_0, B_1, B_2) \in O(3),$$
from travel times measured exclusively across **strictly disjoint antipodal boundary patches**
`Γ_- ∩ Γ_+ = ∅` (`bdryCap3D R_Ω (-θ₀) η_cap` and `bdryCap3D R_Ω θ₀ η_cap`).

## Mathematical Architecture

1. **Axis-Aligned & Arbitrary-Frame 3-Parameter Orthotropic Perturbations (`Section 1`):**
   - `orthotropicDiagAniso3D a`: 3-parameter diagonal tensor `diag(a_0(z), a_1(z), a_2(z))`.
   - `orthotropicFrameAniso3D B a`: 3-parameter arbitrary-frame biaxial/orthotropic tensor
     `∑_{r=0}^2 a_r(z) (B_r ⊗ B_r)` for any `B : OrthonormalBasis (Fin 3) ℝ R3`.
   - `riemDist_orthotropicFrameAniso3D_rot_eq` & `rayTransform2_orthotropicFrameAniso3D_rot_eq`:
     exact `O(3)` Riemannian boundary-distance and rank-2 tensor X-ray covariance relating
     `orthotropicFrameAniso3D B a` to `orthotropicDiagAniso3D (fun r => a r ∘ B.repr.symm)`.
   - `orthotropic_saintVenant_sixth_order_decoupling_3D`: **Exact 6th-order Saint-Venant PDE
     decoupling identity** — for any pairwise distinct `(i, j, k)` in `Fin 3`,
     $$\partial_j \partial_k S_{ii} - \partial_i \partial_j S_{ik}
       - \partial_i \partial_k S_{ij} + \partial_i^2 S_{jk}
       = \partial_j \partial_k (\Delta^2 a_i),$$
     eliminating both off-axis moduli `a_j, a_k` and the double divergence `D = ∑_r ∂_r² a_r`
     identically with **zero diffeomorphism gauge quotient**.

2. **Double-IBP Cross-Derivative Coercivity, Simultaneous 3-Parameter Logarithmic `L²(ℝ³)`
   Stability & Exact Pointwise Uniqueness (`Section 2`):**
   - `poincare_axis_L2_3D`, `ibp_double_dR3_3D`, `orthotropic_cross_deriv_coercivity_L2_3D`:
     proves `∫ f² ≤ 6561 R_0⁸ ∫ (Δ(∂_j ∂_k f))²` and pairs `ψ = ∂_j ∂_k f` against the 6th-order
     Saint-Venant decoupling identity via double integration by parts (`C⁶` regularity only!).
   - `orthotropic_frame_disjoint_patch_simultaneous_log_stability_3D`: simultaneously bounds
     `∫ (a₁ r z - a₂ r z)² ≤ (6561 R_0⁸ (2 C_SV + 216 R_0³ D4²)) / log(1 / η_0)` for **all three**
     principal moduli `r ∈ {0, 1, 2}` from disjoint-patch travel times!
   - `orthotropic_frame_disjoint_patch_exact_uniqueness_3D`: exact pointwise uniqueness
     `∀ (r : Fin 3) (z : R3), a₁ r z = a₂ r z` from equal `rayTransform2` on any open direction cap.

3. **Non-Vacuous Biaxial Distinct-3-Moduli Rotated Full-Shear Witness (`Section 3`):**
   - `concrete_orthotropic_biaxial_rotated_witness_3D`: explicit non-coordinate orthonormal frame
     `B ∈ O(3)` and three pairwise-distinct `C^∞_c(B(0, R_0))` profiles `a_0(0) ≠ a_1(0) ≠ a_2(0)`
     with non-zero off-diagonal shear satisfying all stability hypotheses.
-/

@[expose] public section

open MeasureTheory Metric Set Real Matrix Filter
open scoped BigOperators RealInnerProductSpace Topology
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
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
open MathlibExt.Analysis.Scattering.GeneralAxisTransverselyIsotropicBoundaryRigidity3D

namespace MathlibExt.Analysis.Scattering.OrthotropicSeismicBoundaryRigidity3D

/-! ## Section 1: 3-Parameter Orthotropic Diagonal & Arbitrary-Frame Metrics, `O(3)` Covariance,
    and Exact 6th-Order Saint-Venant PDE Decoupling -/

/-- Axis-aligned 3-parameter orthotropic diagonal tensor perturbation
`diag(a 0 z, a 1 z, a 2 z)`. -/
def orthotropicDiagAniso3D (a : Fin 3 → R3 → ℝ) : AnisoMatR 3 :=
  fun z i j => if i = j then a i z else 0

/-- Arbitrary-frame 3-parameter orthotropic / biaxial-crystal tensor perturbation
`∑_{r=0}^2 a r z * (B r ⊗ B r)` along any `B : OrthonormalBasis (Fin 3) ℝ R3`. -/
noncomputable def orthotropicFrameAniso3D (B : OrthonormalBasis (Fin 3) ℝ R3)
    (a : Fin 3 → R3 → ℝ) : AnisoMatR 3 :=
  fun z i j => ∑ r : Fin 3, a r z * (B r i * B r j)

lemma orthotropicFrameAniso3D_e3_eq_diag (a : Fin 3 → R3 → ℝ) :
    orthotropicFrameAniso3D e3 a = orthotropicDiagAniso3D a := by
  funext z
  ext i j
  have he : ∀ (r k : Fin 3), e3 r k = if k = r then 1 else 0 := fun r k => by
    rw [← inner_e3_right (e3 r) k, orthonormal_iff_ite.mp e3.orthonormal]
  simp only [orthotropicFrameAniso3D, orthotropicDiagAniso3D, he]
  fin_cases i <;> fin_cases j <;> simp

lemma orthotropicDiagAniso3D_isSymm (a : Fin 3 → R3 → ℝ) (z : R3) :
    (orthotropicDiagAniso3D a z).IsSymm := by
  ext i j
  change orthotropicDiagAniso3D a z j i = orthotropicDiagAniso3D a z i j
  unfold orthotropicDiagAniso3D
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := fun h => hij h.symm
    simp only [hij, hji, ↓reduceIte]

lemma orthotropicFrameAniso3D_isSymm (B : OrthonormalBasis (Fin 3) ℝ R3)
    (a : Fin 3 → R3 → ℝ) (z : R3) :
    (orthotropicFrameAniso3D B a z).IsSymm := by
  ext i j
  change (∑ r : Fin 3, a r z * (B r j * B r i)) = ∑ r : Fin 3, a r z * (B r i * B r j)
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

lemma contDiff_orthotropicDiagAniso3D {n : ℕ∞} {a : Fin 3 → R3 → ℝ}
    (ha : ∀ r : Fin 3, ContDiff ℝ n (a r)) (i j : Fin 3) :
    ContDiff ℝ n (fun z => orthotropicDiagAniso3D a z i j) := by
  by_cases hij : i = j
  · have hfn : (fun z => orthotropicDiagAniso3D a z i j) = a i :=
      funext fun z => by simp [orthotropicDiagAniso3D, hij]
    rw [hfn]; exact ha i
  · have hfn : (fun z => orthotropicDiagAniso3D a z i j) = fun _ => 0 :=
      funext fun z => by simp [orthotropicDiagAniso3D, hij]
    rw [hfn]; exact contDiff_const

lemma contDiff_orthotropicFrameAniso3D (B : OrthonormalBasis (Fin 3) ℝ R3)
    {n : ℕ∞} {a : Fin 3 → R3 → ℝ}
    (ha : ∀ r : Fin 3, ContDiff ℝ n (a r)) (i j : Fin 3) :
    ContDiff ℝ n (fun z => orthotropicFrameAniso3D B a z i j) := by
  have hfn : (fun z => orthotropicFrameAniso3D B a z i j) =
      fun z => (a 0 z * (B 0 i * B 0 j) + a 1 z * (B 1 i * B 1 j)) +
        a 2 z * (B 2 i * B 2 j) :=
    funext fun z => by simp [orthotropicFrameAniso3D, Fin.sum_univ_three, add_assoc]
  rw [hfn]
  exact (((ha 0).mul contDiff_const).add ((ha 1).mul contDiff_const)).add
    ((ha 2).mul contDiff_const)

lemma orthotropicDiagAniso3D_eq_zero_of_outside {R_0 : ℝ} {a : Fin 3 → R3 → ℝ}
    (ha : ∀ (r : Fin 3) (z : R3), R_0 < ‖z‖ → a r z = 0) {z : R3} (hz : R_0 < ‖z‖) :
    orthotropicDiagAniso3D a z = 0 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [orthotropicDiagAniso3D, ha i z hz]
  · simp [orthotropicDiagAniso3D, hij]

lemma orthotropicFrameAniso3D_eq_zero_of_outside (B : OrthonormalBasis (Fin 3) ℝ R3)
    {R_0 : ℝ} {a : Fin 3 → R3 → ℝ}
    (ha : ∀ (r : Fin 3) (z : R3), R_0 < ‖z‖ → a r z = 0) {z : R3} (hz : R_0 < ‖z‖) :
    orthotropicFrameAniso3D B a z = 0 := by
  ext i j
  change (∑ r : Fin 3, a r z * (B r i * B r j)) = 0
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [ha r z hz, zero_mul]

lemma orthotropicDiagAniso3D_sub (a₁ a₂ : Fin 3 → R3 → ℝ) (z : R3) :
    orthotropicDiagAniso3D (fun r y => a₁ r y - a₂ r y) z =
      orthotropicDiagAniso3D a₁ z - orthotropicDiagAniso3D a₂ z := by
  ext i j
  by_cases hij : i = j <;> simp [orthotropicDiagAniso3D, hij]

lemma quadForm_orthotropicFrameAniso3D_eq (B : OrthonormalBasis (Fin 3) ℝ R3)
    (a : Fin 3 → R3 → ℝ) (z v : R3) :
    dotProduct v.ofLp ((orthotropicFrameAniso3D B a z).mulVec v.ofLp) =
      ∑ r : Fin 3, a r z * ⟪v, B r⟫ ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, orthotropicFrameAniso3D, inner_R3_eq_sum,
    Fin.sum_univ_three]
  ring

lemma quadForm_orthotropicDiagAniso3D_eq (a : Fin 3 → R3 → ℝ) (z v : R3) :
    dotProduct v.ofLp ((orthotropicDiagAniso3D a z).mulVec v.ofLp) =
      ∑ r : Fin 3, a r z * (v r) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, orthotropicDiagAniso3D, Fin.sum_univ_three]
  norm_num
  ring

/-- Sharp bilinear bound `|⟨u₁, diag(a(z)) u₂⟩| ≤ ε ‖u₁‖ ‖u₂‖` whenever `∀ r, |a r z| ≤ ε`! -/
lemma orthotropicDiagAniso3D_op_le {ε : ℝ} {a : Fin 3 → R3 → ℝ}
    (ha_bd : ∀ (r : Fin 3) (z : R3), |a r z| ≤ ε) :
    ∀ (z u₁ u₂ : R3),
      |dotProduct u₁.ofLp ((orthotropicDiagAniso3D a z).mulVec u₂.ofLp)| ≤
        ε * ‖u₁‖ * ‖u₂‖ := by
  intro z u₁ u₂
  have hε_nn : 0 ≤ ε := le_trans (abs_nonneg _) (ha_bd 0 z)
  have hexp : dotProduct u₁.ofLp ((orthotropicDiagAniso3D a z).mulVec u₂.ofLp) =
      a 0 z * (u₁ 0 * u₂ 0) + a 1 z * (u₁ 1 * u₂ 1) + a 2 z * (u₁ 2 * u₂ 2) := by
    simp only [dotProduct, Matrix.mulVec, orthotropicDiagAniso3D, Fin.sum_univ_three]
    norm_num
    ring
  have hcs_sq : (|u₁ 0| * |u₂ 0| + |u₁ 1| * |u₂ 1| + |u₁ 2| * |u₂ 2|) ^ 2 ≤
      (‖u₁‖ * ‖u₂‖) ^ 2 := by
    have hn1 : ‖u₁‖ ^ 2 = (u₁ 0) ^ 2 + (u₁ 1) ^ 2 + (u₁ 2) ^ 2 := by
      rw [norm_sq_R3_eq_sum, Fin.sum_univ_three]
    have hn2 : ‖u₂‖ ^ 2 = (u₂ 0) ^ 2 + (u₂ 1) ^ 2 + (u₂ 2) ^ 2 := by
      rw [norm_sq_R3_eq_sum, Fin.sum_univ_three]
    have hmul_sq : (‖u₁‖ * ‖u₂‖) ^ 2 = ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 := by ring
    rw [hmul_sq, hn1, hn2]
    nlinarith only [sq_nonneg (|u₁ 0| * |u₂ 1| - |u₁ 1| * |u₂ 0|),
      sq_nonneg (|u₁ 0| * |u₂ 2| - |u₁ 2| * |u₂ 0|),
      sq_nonneg (|u₁ 1| * |u₂ 2| - |u₁ 2| * |u₂ 1|),
      sq_abs (u₁ 0), sq_abs (u₁ 1), sq_abs (u₁ 2),
      sq_abs (u₂ 0), sq_abs (u₂ 1), sq_abs (u₂ 2)]
  have hcs : |u₁ 0| * |u₂ 0| + |u₁ 1| * |u₂ 1| + |u₁ 2| * |u₂ 2| ≤ ‖u₁‖ * ‖u₂‖ := by
    nlinarith only [hcs_sq, mul_nonneg (norm_nonneg u₁) (norm_nonneg u₂),
      mul_nonneg (abs_nonneg (u₁ 0)) (abs_nonneg (u₂ 0)),
      mul_nonneg (abs_nonneg (u₁ 1)) (abs_nonneg (u₂ 1)),
      mul_nonneg (abs_nonneg (u₁ 2)) (abs_nonneg (u₂ 2))]
  have hterm : ∀ r : Fin 3, |a r z * (u₁ r * u₂ r)| ≤ ε * (|u₁ r| * |u₂ r|) := fun r => by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (ha_bd r z) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [hexp]
  calc |a 0 z * (u₁ 0 * u₂ 0) + a 1 z * (u₁ 1 * u₂ 1) + a 2 z * (u₁ 2 * u₂ 2)|
      ≤ |a 0 z * (u₁ 0 * u₂ 0) + a 1 z * (u₁ 1 * u₂ 1)| + |a 2 z * (u₁ 2 * u₂ 2)| :=
        abs_add_le _ _
    _ ≤ |a 0 z * (u₁ 0 * u₂ 0)| + |a 1 z * (u₁ 1 * u₂ 1)| + |a 2 z * (u₁ 2 * u₂ 2)| := by
        linarith [abs_add_le (a 0 z * (u₁ 0 * u₂ 0)) (a 1 z * (u₁ 1 * u₂ 1))]
    _ ≤ ε * (|u₁ 0| * |u₂ 0|) + ε * (|u₁ 1| * |u₂ 1|) + ε * (|u₁ 2| * |u₂ 2|) := by
        linarith [hterm 0, hterm 1, hterm 2]
    _ = ε * (|u₁ 0| * |u₂ 0| + |u₁ 1| * |u₂ 1| + |u₁ 2| * |u₂ 2|) := by ring
    _ ≤ ε * (‖u₁‖ * ‖u₂‖) := mul_le_mul_of_nonneg_left hcs hε_nn
    _ = ε * ‖u₁‖ * ‖u₂‖ := by ring

/-- Convex-combination directional derivative bound on `rayDirQuad θ (orthotropicDiagAniso3D a)`
using `∑_{r=0}^2 (θ r)² = ‖θ‖² = 1`! -/
lemma fderiv_rayDirQuad_orthotropicDiagAniso3D_le {ε L_a : ℝ} {a : Fin 3 → R3 → ℝ}
    (ha_diff : ∀ r : Fin 3, Differentiable ℝ (a r))
    (ha_lip : ∀ (r : Fin 3) (z w : R3), |fderiv ℝ (a r) z w| ≤ (L_a * ε) * ‖w‖)
    {θ : R3} (hθ : ‖θ‖ = 1) (z w : R3) :
    |fderiv ℝ (rayDirQuad θ (orthotropicDiagAniso3D a)) z w| ≤ (L_a * ε) * ‖w‖ := by
  have hfn : rayDirQuad θ (orthotropicDiagAniso3D a) =
      ((fun y => (θ 0) ^ 2 * a 0 y) + (fun y => (θ 1) ^ 2 * a 1 y)) +
        (fun y => (θ 2) ^ 2 * a 2 y) :=
    funext fun y => by
      dsimp only [rayDirQuad, Pi.add_apply]
      rw [quadForm_orthotropicDiagAniso3D_eq, Fin.sum_univ_three]
      ring
  have hd : ∀ r : Fin 3, DifferentiableAt ℝ (fun y => (θ r) ^ 2 * a r y) z :=
    fun r => (ha_diff r z).const_mul ((θ r) ^ 2)
  rw [hfn, fderiv_add ((hd 0).add (hd 1)) (hd 2), fderiv_add (hd 0) (hd 1)]
  simp only [add_apply, fderiv_const_mul (ha_diff 0 z),
    fderiv_const_mul (ha_diff 1 z), fderiv_const_mul (ha_diff 2 z),
    smul_apply, smul_eq_mul]
  have hsum_θ : (θ 0) ^ 2 + (θ 1) ^ 2 + (θ 2) ^ 2 = 1 := by
    have h1 : ‖θ‖ ^ 2 = 1 := by rw [hθ, one_pow]
    rwa [norm_sq_R3_eq_sum, Fin.sum_univ_three] at h1
  have ht : ∀ r : Fin 3, |(θ r) ^ 2 * fderiv ℝ (a r) z w| ≤ (θ r) ^ 2 * ((L_a * ε) * ‖w‖) :=
    fun r => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (θ r))]
      exact mul_le_mul_of_nonneg_left (ha_lip r z w) (sq_nonneg (θ r))
  calc |(θ 0) ^ 2 * fderiv ℝ (a 0) z w + (θ 1) ^ 2 * fderiv ℝ (a 1) z w +
          (θ 2) ^ 2 * fderiv ℝ (a 2) z w|
      ≤ |(θ 0) ^ 2 * fderiv ℝ (a 0) z w + (θ 1) ^ 2 * fderiv ℝ (a 1) z w| +
          |(θ 2) ^ 2 * fderiv ℝ (a 2) z w| := abs_add_le _ _
    _ ≤ |(θ 0) ^ 2 * fderiv ℝ (a 0) z w| + |(θ 1) ^ 2 * fderiv ℝ (a 1) z w| +
          |(θ 2) ^ 2 * fderiv ℝ (a 2) z w| := by
        linarith [abs_add_le ((θ 0) ^ 2 * fderiv ℝ (a 0) z w) ((θ 1) ^ 2 * fderiv ℝ (a 1) z w)]
    _ ≤ (θ 0) ^ 2 * ((L_a * ε) * ‖w‖) + (θ 1) ^ 2 * ((L_a * ε) * ‖w‖) +
          (θ 2) ^ 2 * ((L_a * ε) * ‖w‖) := by linarith [ht 0, ht 1, ht 2]
    _ = ((θ 0) ^ 2 + (θ 1) ^ 2 + (θ 2) ^ 2) * ((L_a * ε) * ‖w‖) := by ring
    _ = (L_a * ε) * ‖w‖ := by rw [hsum_θ, one_mul]

lemma inner_repr_symm_eq (B : OrthonormalBasis (Fin 3) ℝ R3) (v : R3) (r : Fin 3) :
    ⟪B.repr.symm v, B r⟫ = v r := by
  rw [real_inner_comm, ← B.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]

lemma riemSpeed_orthotropicFrameAniso3D_rot_eq (B : OrthonormalBasis (Fin 3) ℝ R3)
    (a : Fin 3 → R3 → ℝ) (y v : R3) :
    riemSpeed (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + orthotropicFrameAniso3D B a z)
        (B.repr.symm y) (B.repr.symm v) =
      riemSpeed (fun y' => (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          orthotropicDiagAniso3D (fun r w => a r (B.repr.symm w)) y') y v := by
  let Q : R3 ≃ₗᵢ[ℝ] R3 := B.repr.symm
  have h1_eq : ∀ u : R3, dotProduct u.ofLp ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec u.ofLp) =
      ‖u‖ ^ 2 := fun u => by
    rw [Matrix.one_mulVec, norm_sq_R3_eq_sum]
    simp [dotProduct, Fin.sum_univ_three, sq]
  unfold riemSpeed
  congr 1
  simp only [Matrix.add_mulVec, dotProduct_add, h1_eq,
    quadForm_orthotropicFrameAniso3D_eq, quadForm_orthotropicDiagAniso3D_eq]
  change ‖Q v‖ ^ 2 + ∑ r : Fin 3, a r (Q y) * ⟪Q v, B r⟫ ^ 2 =
    ‖v‖ ^ 2 + ∑ r : Fin 3, a r (Q y) * (v r) ^ 2
  rw [LinearIsometryEquiv.norm_map]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [inner_repr_symm_eq]

/-- **Exact `O(3)` Riemannian Boundary-Distance Covariance (`orthotropicFrameAniso3D B a` ↔
`orthotropicDiagAniso3D (a ∘ B.repr.symm)`):** -/
theorem riemDist_orthotropicFrameAniso3D_rot_eq (B : OrthonormalBasis (Fin 3) ℝ R3)
    (R_Ω : ℝ) (a : Fin 3 → R3 → ℝ) (p q : R3) :
    riemDist (Metric.closedBall (0 : R3) R_Ω)
        (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + orthotropicFrameAniso3D B a z)
        (B.repr.symm p) (B.repr.symm q) =
      riemDist (Metric.closedBall (0 : R3) R_Ω)
        (fun y => (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          orthotropicDiagAniso3D (fun r w => a r (B.repr.symm w)) y) p q := by
  let Q : R3 ≃ₗᵢ[ℝ] R3 := B.repr.symm
  let g_fr : AnisoMatR 3 := fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + orthotropicFrameAniso3D B a z
  let g_dg : AnisoMatR 3 := fun y => (1 : Matrix (Fin 3) (Fin 3) ℝ) +
    orthotropicDiagAniso3D (fun r w => a r (Q w)) y
  have hlen_rot : ∀ {γ : ℝ → R3}, ContDiff ℝ 1 γ →
      riemCurveLen g_fr (Q ∘ γ) 0 1 = riemCurveLen g_dg γ 0 1 := fun {γ} hγ => by
    unfold riemCurveLen
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hd : deriv (Q ∘ γ) t = Q (deriv γ t) :=
      (Q.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (hγ.differentiable one_ne_zero t).hasDerivAt).deriv
    rw [Function.comp_apply, hd]
    exact riemSpeed_orthotropicFrameAniso3D_rot_eq B a (γ t) (deriv γ t)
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
    · change riemCurveLen g_dg (Q.symm ∘ η) 0 1 = riemCurveLen g_fr η 0 1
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

/-- **Exact `O(3)` 2-Tensor X-Ray Transform Covariance (`orthotropicFrameAniso3D B a` ↔
`orthotropicDiagAniso3D (a ∘ B.repr.symm)`):** -/
theorem rayTransform2_orthotropicFrameAniso3D_rot_eq (B : OrthonormalBasis (Fin 3) ℝ R3)
    (a : Fin 3 → R3 → ℝ) (x θ : R3) :
    rayTransform2 (realAnisoToSymTensor2 (orthotropicFrameAniso3D B a))
        (B.repr.symm x) (B.repr.symm θ) =
      rayTransform2
        (realAnisoToSymTensor2
          (orthotropicDiagAniso3D (fun r w => a r (B.repr.symm w))))
        x θ := by
  let Q : R3 ≃ₗᵢ[ℝ] R3 := B.repr.symm
  rw [rayTransform2_realAniso_eq, rayTransform2_realAniso_eq]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only [rayDirQuad]
  have hpt : Q x + s • Q θ = Q (x + s • θ) := by rw [map_add, map_smul]
  rw [hpt, quadForm_orthotropicFrameAniso3D_eq, quadForm_orthotropicDiagAniso3D_eq]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [inner_repr_symm_eq]

/-- Row divergence `(div (diag a))_r = ∂_r (a r)`. -/
lemma divAniso3D_orthotropicDiagAniso3D (a : Fin 3 → R3 → ℝ) (z : R3) (r : Fin 3) :
    divAniso3D (orthotropicDiagAniso3D a) z r = dR3 r (a r) z := by
  unfold divAniso3D
  rw [Finset.sum_eq_single r]
  · have hfn : (fun y => orthotropicDiagAniso3D a y r r) = a r :=
      funext fun y => by simp [orthotropicDiagAniso3D]
    rw [hfn]
  · intro s _ hsr
    have hrs : r ≠ s := fun h => hsr h.symm
    have hfn : (fun y => orthotropicDiagAniso3D a y r s) = fun _ => 0 :=
      funext fun y => by simp [orthotropicDiagAniso3D, hrs]
    rw [hfn]; unfold dR3; simp
  · intro hmem; exact False.elim (hmem (Finset.mem_univ r))

/-- **Exact 6th-Order Saint-Venant PDE Decoupling Identity for 3-Parameter Orthotropic Metrics:**
For any `C⁶` 3-parameter orthotropic diagonal metric perturbation `h = orthotropicDiagAniso3D a`
and **any** pairwise distinct index triple `(i, j, k)` in `Fin 3` (`i ≠ j`, `i ≠ k`, `j ≠ k`),
the 4th-order Saint-Venant tensor `S = saintVenantSol3D (orthotropicDiagAniso3D a)` satisfies
$$\partial_j \partial_k S_{ii} - \partial_i \partial_j S_{ik}
  - \partial_i \partial_k S_{ij} + \partial_i^2 S_{jk}
  = \partial_j \partial_k (\Delta^2 a_i)$$
pointwise at every `z ∈ ℝ³`, eliminating `a_j`, `a_k`, and `doubleDivAniso3D h` identically! -/
theorem orthotropic_saintVenant_sixth_order_decoupling_3D
    {a : Fin 3 → R3 → ℝ} (ha : ∀ r : Fin 3, ContDiff ℝ (6 : ℕ∞) (a r))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (z : R3) :
    let S := saintVenantSol3D (orthotropicDiagAniso3D a)
    dR3 j (dR3 k (fun y => S y i i)) z -
      dR3 i (dR3 j (fun y => S y i k)) z -
      dR3 i (dR3 k (fun y => S y i j)) z +
      dR3 i (dR3 i (fun y => S y j k)) z =
        dR3 j (dR3 k (lapAnisoScalar3D (lapAnisoScalar3D (a i)))) z := by
  intro S
  let h : AnisoMatR 3 := orthotropicDiagAniso3D a
  let F : Fin 3 → R3 → ℝ := fun r => lapAnisoScalar3D (dR3 r (a r))
  let D : R3 → ℝ := doubleDivAniso3D h
  have hF_cd3 : ∀ r : Fin 3, ContDiff ℝ (3 : ℕ∞) (F r) := fun r =>
    contDiff_lapAnisoScalar3D (m := 3)
      (contDiff_nat_dR3 (m := 5) r ((ha r) : ContDiff ℝ ((5 + 1 : ℕ) : ℕ∞) _))
  have hD_cd4 : ContDiff ℝ (4 : ℕ∞) D := by
    unfold D doubleDivAniso3D
    refine contDiff_finsetSum3D (n := 4) Finset.univ fun r _ => ?_
    refine contDiff_finsetSum3D (n := 4) Finset.univ fun s _ => ?_
    exact contDiff_nat_dR3 (m := 4) r
      (contDiff_nat_dR3 (m := 5) s
        (contDiff_orthotropicDiagAniso3D ha r s : ContDiff ℝ ((5 + 1 : ℕ) : ℕ∞) _))
  have hbih_cd2 : ContDiff ℝ (2 : ℕ∞) (lapAnisoScalar3D (lapAnisoScalar3D (a i))) :=
    contDiff_lapAnisoScalar3D (m := 2)
      (contDiff_lapAnisoScalar3D (m := 4) ((ha i) : ContDiff ℝ ((4 + 2 : ℕ) : ℕ∞) _))
  have hdiv_eq : ∀ r : Fin 3, (fun y => divAniso3D h y r) = dR3 r (a r) :=
    fun r => funext fun y => divAniso3D_orthotropicDiagAniso3D a y r
  -- Express S_{ii}, S_{ik}, S_{ij}, S_{jk} in terms of Δ²(a i), F, and D:
  have hS_ii : (fun y => S y i i) =
      fun y => (lapAnisoScalar3D (lapAnisoScalar3D (a i)) y - dR3 i (F i) y - dR3 i (F i) y) +
        dR3 i (dR3 i D) y :=
    funext fun y => by
      change saintVenantSol3D h y i i = _
      unfold saintVenantSol3D
      have hfn : (fun u => h u i i) = a i := funext fun u => by simp [h, orthotropicDiagAniso3D]
      rw [hfn, hdiv_eq i]
  have hS_off : ∀ {p q : Fin 3}, p ≠ q →
      (fun y => S y p q) =
        fun y => (-dR3 p (F q) y - dR3 q (F p) y) + dR3 p (dR3 q D) y :=
    fun {p q} hpq => funext fun y => by
      change saintVenantSol3D h y p q = _
      unfold saintVenantSol3D
      have hfn : (fun u => h u p q) = fun _ => 0 :=
        funext fun u => by simp [h, orthotropicDiagAniso3D, hpq]
      have hlap0 : lapAnisoScalar3D (lapAnisoScalar3D (fun _ : R3 => (0 : ℝ))) y = 0 := by
        have h1 : lapAnisoScalar3D (fun _ : R3 => (0 : ℝ)) = fun _ => 0 := by
          funext u; unfold lapAnisoScalar3D dR3; simp
        rw [h1]; unfold lapAnisoScalar3D dR3; simp
      rw [hfn, hlap0, hdiv_eq p, hdiv_eq q, zero_sub]
  -- Helper to distribute dR3 a₁ (dR3 a₂ ·) across sums/differences of C² functions:
  have hd2_add : ∀ (a₁ a₂ : Fin 3) {f₁ f₂ : R3 → ℝ},
      ContDiff ℝ (2 : ℕ∞) f₁ → ContDiff ℝ (2 : ℕ∞) f₂ →
      dR3 a₁ (dR3 a₂ (fun y => f₁ y + f₂ y)) z =
        dR3 a₁ (dR3 a₂ f₁) z + dR3 a₁ (dR3 a₂ f₂) z := fun a₁ a₂ {f₁ f₂} hf₁ hf₂ => by
    have h1 : dR3 a₂ (fun y => f₁ y + f₂ y) = fun y => dR3 a₂ f₁ y + dR3 a₂ f₂ y :=
      funext fun y => dR3_add_apply (hf₁.differentiable (by norm_num))
        (hf₂.differentiable (by norm_num)) a₂ y
    rw [h1]
    exact dR3_add_apply
      ((contDiff_nat_dR3 (m := 1) a₂ (hf₁ : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable
        one_ne_zero)
      ((contDiff_nat_dR3 (m := 1) a₂ (hf₂ : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable
        one_ne_zero) a₁ z
  have hd2_sub : ∀ (a₁ a₂ : Fin 3) {f₁ f₂ : R3 → ℝ},
      ContDiff ℝ (2 : ℕ∞) f₁ → ContDiff ℝ (2 : ℕ∞) f₂ →
      dR3 a₁ (dR3 a₂ (fun y => f₁ y - f₂ y)) z =
        dR3 a₁ (dR3 a₂ f₁) z - dR3 a₁ (dR3 a₂ f₂) z := fun a₁ a₂ {f₁ f₂} hf₁ hf₂ => by
    have h1 : dR3 a₂ (fun y => f₁ y - f₂ y) = fun y => dR3 a₂ f₁ y - dR3 a₂ f₂ y :=
      funext fun y => dR3_sub_apply (hf₁.differentiable (by norm_num))
        (hf₂.differentiable (by norm_num)) a₂ y
    rw [h1]
    exact dR3_sub_apply
      ((contDiff_nat_dR3 (m := 1) a₂ (hf₁ : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable
        one_ne_zero)
      ((contDiff_nat_dR3 (m := 1) a₂ (hf₂ : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable
        one_ne_zero) a₁ z
  have hd2_neg : ∀ (a₁ a₂ : Fin 3) {f₁ : R3 → ℝ},
      ContDiff ℝ (2 : ℕ∞) f₁ →
      dR3 a₁ (dR3 a₂ (fun y => -f₁ y)) z = -dR3 a₁ (dR3 a₂ f₁) z := fun a₁ a₂ {f₁} hf₁ => by
    have hfn : (fun y => -f₁ y) = fun y => (0 : ℝ) - f₁ y := funext fun y => (zero_sub _).symm
    have h0 : dR3 a₁ (dR3 a₂ (fun _ : R3 => (0 : ℝ))) z = 0 := by
      have h1 : dR3 a₂ (fun _ : R3 => (0 : ℝ)) = fun _ => 0 := by funext y; unfold dR3; simp
      rw [h1]; unfold dR3; simp
    rw [hfn, hd2_sub a₁ a₂ contDiff_const hf₁, h0, zero_sub]
  have hdF_cd2 : ∀ (p r : Fin 3), ContDiff ℝ (2 : ℕ∞) (dR3 p (F r)) := fun p r =>
    contDiff_nat_dR3 (m := 2) p ((hF_cd3 r) : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) _)
  have hdD_cd2 : ∀ (p q : Fin 3), ContDiff ℝ (2 : ℕ∞) (dR3 p (dR3 q D)) := fun p q =>
    contDiff_nat_dR3 (m := 2) p
      (contDiff_nat_dR3 (m := 3) q (hD_cd4 : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) D))
  -- Expand the 4 terms using hd2_add, hd2_sub, hd2_neg:
  have hT_ii : dR3 j (dR3 k (fun y => S y i i)) z =
      dR3 j (dR3 k (lapAnisoScalar3D (lapAnisoScalar3D (a i)))) z -
        2 * dR3 j (dR3 k (dR3 i (F i))) z +
        dR3 j (dR3 k (dR3 i (dR3 i D))) z := by
    rw [hS_ii,
      hd2_add j k ((hbih_cd2.sub (hdF_cd2 i i)).sub (hdF_cd2 i i)) (hdD_cd2 i i),
      hd2_sub j k (hbih_cd2.sub (hdF_cd2 i i)) (hdF_cd2 i i),
      hd2_sub j k hbih_cd2 (hdF_cd2 i i)]
    ring
  have hT_off : ∀ {c₁ c₂ p q : Fin 3}, p ≠ q →
      dR3 c₁ (dR3 c₂ (fun y => S y p q)) z =
        -dR3 c₁ (dR3 c₂ (dR3 p (F q))) z - dR3 c₁ (dR3 c₂ (dR3 q (F p))) z +
          dR3 c₁ (dR3 c₂ (dR3 p (dR3 q D))) z := fun {c₁ c₂ p q} hpq => by
    rw [hS_off hpq,
      hd2_add c₁ c₂ ((hdF_cd2 p q).neg.sub (hdF_cd2 q p)) (hdD_cd2 p q),
      hd2_sub c₁ c₂ (hdF_cd2 p q).neg (hdF_cd2 q p),
      hd2_neg c₁ c₂ (hdF_cd2 p q)]
  rw [hT_ii, hT_off hik, hT_off hij, hT_off hjk]
  -- Commute 3rd derivatives of F_i, F_j, F_k and 4th derivatives of D to canonical order:
  have hcomm3_abc : ∀ {g : R3 → ℝ}, ContDiff ℝ (3 : ℕ∞) g →
      dR3 j (dR3 k (dR3 i g)) z = dR3 i (dR3 j (dR3 k g)) z ∧
      dR3 i (dR3 k (dR3 j g)) z = dR3 i (dR3 j (dR3 k g)) z := fun {g} hg => by
    have hg2 : ContDiff ℝ (2 : ℕ∞) g := hg.of_le (by norm_num)
    have hki : dR3 k (dR3 i g) = dR3 i (dR3 k g) :=
      funext fun y => dR3_comm_of_contDiff_two hg2 k i y
    have hkj : dR3 k (dR3 j g) = dR3 j (dR3 k g) :=
      funext fun y => dR3_comm_of_contDiff_two hg2 k j y
    have hdk_cd2 : ContDiff ℝ (2 : ℕ∞) (dR3 k g) :=
      contDiff_nat_dR3 (m := 2) k (hg : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) g)
    constructor
    · rw [hki, dR3_comm_of_contDiff_two hdk_cd2 j i z]
    · rw [hkj]
  have hcomm3_iip : ∀ (p : Fin 3) {g : R3 → ℝ}, ContDiff ℝ (3 : ℕ∞) g →
      dR3 i (dR3 p (dR3 i g)) z = dR3 i (dR3 i (dR3 p g)) z := fun p {g} hg => by
    have hpi : dR3 p (dR3 i g) = dR3 i (dR3 p g) :=
      funext fun y => dR3_comm_of_contDiff_two (hg.of_le (by norm_num)) p i y
    rw [hpi]
  have hD1 : dR3 j (dR3 k (dR3 i (dR3 i D))) z = dR3 i (dR3 i (dR3 j (dR3 k D))) z := by
    have h1 : dR3 k (dR3 i (dR3 i D)) = dR3 i (dR3 i (dR3 k D)) :=
      funext fun y => by
        have hki : dR3 k (dR3 i D) = dR3 i (dR3 k D) :=
          funext fun u => dR3_comm_of_contDiff_two (hD_cd4.of_le (by norm_num)) k i u
        have hdi_cd2 : ContDiff ℝ (2 : ℕ∞) (dR3 i D) :=
          contDiff_nat_dR3 (m := 2) i
            ((hD_cd4.of_le (by norm_num)) : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) D)
        rw [dR3_comm_of_contDiff_two hdi_cd2 k i y, hki]
    have h2 : dR3 j (dR3 i (dR3 i (dR3 k D))) z = dR3 i (dR3 i (dR3 j (dR3 k D))) z := by
      have hdk_cd3 : ContDiff ℝ (3 : ℕ∞) (dR3 k D) :=
        contDiff_nat_dR3 (m := 3) k (hD_cd4 : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) D)
      have hji : dR3 j (dR3 i (dR3 k D)) = dR3 i (dR3 j (dR3 k D)) :=
        funext fun u => dR3_comm_of_contDiff_two (hdk_cd3.of_le (by norm_num)) j i u
      have hdik_cd2 : ContDiff ℝ (2 : ℕ∞) (dR3 i (dR3 k D)) :=
        contDiff_nat_dR3 (m := 2) i (hdk_cd3 : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) _)
      rw [dR3_comm_of_contDiff_two hdik_cd2 j i z, hji]
    rw [h1, h2]
  have hD2 : dR3 i (dR3 j (dR3 i (dR3 k D))) z = dR3 i (dR3 i (dR3 j (dR3 k D))) z :=
    hcomm3_iip j (contDiff_nat_dR3 (m := 3) k (hD_cd4 : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) D))
  have hD3 : dR3 i (dR3 k (dR3 i (dR3 j D))) z = dR3 i (dR3 i (dR3 j (dR3 k D))) z := by
    have hkj : dR3 k (dR3 j D) = dR3 j (dR3 k D) :=
      funext fun u => dR3_comm_of_contDiff_two (hD_cd4.of_le (by norm_num)) k j u
    have h1 := hcomm3_iip k
      (contDiff_nat_dR3 (m := 3) j (hD_cd4 : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) D))
    rwa [hkj] at h1
  rw [(hcomm3_abc (hF_cd3 i)).1, (hcomm3_abc (hF_cd3 i)).2,
    hcomm3_iip j (hF_cd3 k), hcomm3_iip k (hF_cd3 j),
    hD1, hD2, hD3]
  ring
/-! ## Section 2: Cross-Derivative Coercivity, Double-IBP Pairing, Simultaneous Zero-Gauge
    3-Parameter Orthotropic Disjoint-Patch Logarithmic `L²(ℝ³)` Stability & Exact Uniqueness -/

/-- Cyclic pair of complementary coordinate axes `(j, k)` for any `i : Fin 3`. -/
def orthotropicOtherIndices : Fin 3 → Fin 3 × Fin 3
  | 0 => (1, 2)
  | 1 => (2, 0)
  | 2 => (0, 1)

lemma orthotropicOtherIndices_distinct (i : Fin 3) :
    i ≠ (orthotropicOtherIndices i).1 ∧
    i ≠ (orthotropicOtherIndices i).2 ∧
    (orthotropicOtherIndices i).1 ≠ (orthotropicOtherIndices i).2 := by
  fin_cases i <;> decide

/-- **Arbitrary-Axis (`m : Fin 3`) 3D Compact-Support Poincaré Inequality:**
`∫ z : R3, (f z)² ≤ 9 * R_0² * ∫ z : R3, (dR3 m f z)²` for every `C¹` function `f : R3 → ℝ`
vanishing outside `closedBall 0 R_0` (`0 < R_0`). -/
theorem poincare_axis_L2_3D {R_0 : ℝ} (hR0 : 0 < R_0) (m : Fin 3) {f : R3 → ℝ}
    (hf_cd : ContDiff ℝ (1 : ℕ∞) f) (hsupp : ∀ z : R3, R_0 < ‖z‖ → f z = 0) :
    ∫ z : R3, (f z) ^ 2 ≤ (9 * R_0 ^ 2) * ∫ z : R3, (dR3 m f z) ^ 2 := by
  set L : ℝ := 3 * R_0
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hdfm_c : Continuous (dR3 m f) :=
    (contDiff_nat_dR3 (m := 0) m (hf_cd : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) f)).continuous
  have hf_box : ∀ z : R3, z ∉ boxSetND e3 L → f z = 0 :=
    fun z hz => hsupp z (norm_gt_of_notMem_three_box_3D hR0 hz)
  have hdfm_box : ∀ z : R3, z ∉ boxSetND e3 L → dR3 m f z = 0 :=
    fun z hz => dR3_eq_zero_of_outside hsupp m (norm_gt_of_notMem_three_box_3D hR0 hz)
  have hint_f : ∫ z : R3, (f z) ^ 2 = ∫ x in boxSetND e3 L, (f x) ^ 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hf_box x hx, zero_pow two_ne_zero]).symm
  have hint_dm : ∫ z : R3, (dR3 m f z) ^ 2 = ∫ x in boxSetND e3 L, (dR3 m f x) ^ 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hdfm_box x hx, zero_pow two_ne_zero]).symm
  have hslice : ∀ y : Fin 2 → ℝ,
      (∫ t in (-L / 2)..(L / 2), (f (boxPoint e3 m t y)) ^ 2) ≤
        L ^ 2 * ∫ s in (-L / 2)..(L / 2), (dR3 m f (boxPoint e3 m s y)) ^ 2 := fun y => by
    let ψ : ℝ → ℝ := fun s => dR3 m f (boxPoint e3 m s y)
    have hbox_t_c : Continuous (fun s : ℝ => boxPoint e3 m s y) := by
      have hfun : (fun s : ℝ => boxPoint e3 m s y) =
          fun s => boxPoint e3 m 0 y + s • e3 m :=
        funext fun s => boxPoint_eq_add_smul (m := 2) e3 m s y
      rw [hfun]; exact continuous_const.add (continuous_id.smul continuous_const)
    have hψ_c : Continuous ψ := hdfm_c.comp hbox_t_c
    have hpt_le : ∀ t ∈ Set.Icc (-L / 2) (L / 2),
        (f (boxPoint e3 m t y)) ^ 2 ≤ L * ∫ s in (-L / 2)..(L / 2), (ψ s) ^ 2 :=
      fun t ht => by
        have ht_lo : -L / 2 ≤ t := ht.1
        have ht_hi : t ≤ L / 2 := ht.2
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hasDerivAt_real_comp_boxPoint3D m hf_cd y s)
          (hψ_c.intervalIntegrable (-L / 2) t)
        have hface0 : f (boxPoint e3 m (-L / 2) y) = 0 :=
          hsupp _ (norm_gt_boxPoint_face_three_R0 hR0 m y
            (by dsimp only [L]; rw [neg_div, abs_neg, abs_of_pos (by positivity)]))
        rw [hface0, sub_zero] at hftc
        have hcs := interval_integral_sq_le_length_mul_integral_sq ht_lo hψ_c
        have hlen_le : t - (-L / 2) ≤ L := by linarith
        have hmono_int : (∫ s in (-L / 2)..t, (ψ s) ^ 2) ≤
            ∫ s in (-L / 2)..(L / 2), (ψ s) ^ 2 :=
          intervalIntegral.integral_mono_interval le_rfl ht_lo ht_hi
            (Eventually.of_forall fun s => sq_nonneg (ψ s))
            ((hψ_c.pow 2).intervalIntegrable (-L / 2) (L / 2))
        have hnn_int : 0 ≤ ∫ s in (-L / 2)..t, (ψ s) ^ 2 :=
          intervalIntegral.integral_nonneg ht_lo fun s _ => sq_nonneg (ψ s)
        rw [← hftc]
        calc (∫ s in (-L / 2)..t, ψ s) ^ 2
            ≤ (t - (-L / 2)) * ∫ s in (-L / 2)..t, (ψ s) ^ 2 := hcs
          _ ≤ L * ∫ s in (-L / 2)..(L / 2), (ψ s) ^ 2 :=
              mul_le_mul hlen_le hmono_int hnn_int hL_pos.le
    set C_y : ℝ := L * ∫ s in (-L / 2)..(L / 2), (ψ s) ^ 2
    have hconst_int : (∫ _t in (-L / 2)..(L / 2), C_y) =
        L ^ 2 * ∫ s in (-L / 2)..(L / 2), (ψ s) ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp only [C_y]; ring
    rw [← hconst_int]
    exact intervalIntegral.integral_mono_on (by linarith)
      (((hf_cd.continuous.comp hbox_t_c).pow 2).intervalIntegrable (-L / 2) (L / 2))
      intervalIntegrable_const fun t ht => hpt_le t ht
  have hbp_joint : Continuous (fun p : (Fin 2 → ℝ) × ℝ => boxPoint e3 m p.2 p.1) := by
    have hfun : (fun p : (Fin 2 → ℝ) × ℝ => boxPoint e3 m p.2 p.1) =
        fun p => boxPoint e3 m 0 p.1 + p.2 • e3 m :=
      funext fun p => boxPoint_eq_add_smul (m := 2) e3 m p.2 p.1
    rw [hfun]
    exact ((continuous_boxPoint (m := 2) e3 m 0).comp continuous_fst).add
      (continuous_snd.smul continuous_const)
  have hcont_y_lhs : Continuous
      (fun y : Fin 2 → ℝ => ∫ t in (-L / 2)..(L / 2), (f (boxPoint e3 m t y)) ^ 2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((hf_cd.continuous.comp hbp_joint).pow 2) (-L / 2) (L / 2)
  have hcont_y_rhs : Continuous
      (fun y : Fin 2 → ℝ =>
        L ^ 2 * ∫ s in (-L / 2)..(L / 2), (dR3 m f (boxPoint e3 m s y)) ^ 2) :=
    continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        ((hdfm_c.comp hbp_joint).pow 2) (-L / 2) (L / 2))
  have hm_bound : ∫ z : R3, (f z) ^ 2 ≤ L ^ 2 * ∫ z : R3, (dR3 m f z) ^ 2 := by
    rw [hint_f, hint_dm,
      integral_boxSet3DR_eq_iterated hL_pos m (f := fun x => (f x) ^ 2)
        (hf_cd.continuous.pow 2),
      integral_boxSet3DR_eq_iterated hL_pos m (f := fun x => (dR3 m f x) ^ 2)
        (hdfm_c.pow 2),
      ← integral_const_mul]
    exact setIntegral_mono_on (integrableOn_boxCube2_real_of_continuous L hcont_y_lhs)
      (integrableOn_boxCube2_real_of_continuous L hcont_y_rhs)
      (measurableSet_boxCube 2 L) fun y _ => hslice y
  have hL2 : L ^ 2 = 9 * R_0 ^ 2 := by dsimp only [L]; ring
  rwa [hL2] at hm_bound

/-- Double coordinate integration by parts `∫ f · ∂_p(∂_q g) = ∫ ∂_q(∂_p f) · g` for `C²` `f, g`
with `f` supported in `closedBall 0 R_0`. -/
lemma ibp_double_dR3_3D {R_0 : ℝ} (hR0 : 0 < R_0) (p q : Fin 3)
    {f g : R3 → ℝ} (hf_cd : ContDiff ℝ (2 : ℕ∞) f) (hg_cd : ContDiff ℝ (2 : ℕ∞) g)
    (hf_supp : ∀ z : R3, R_0 < ‖z‖ → f z = 0) :
    ∫ z : R3, f z * dR3 p (dR3 q g) z = ∫ z : R3, dR3 q (dR3 p f) z * g z := by
  have hstep1 := ibp_single_dR3_3D hR0 p (hf_cd.of_le (by norm_num))
    (contDiff_nat_dR3 (m := 1) q (hg_cd : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) g)) hf_supp
  have hstep2 := ibp_single_dR3_3D hR0 q
    (contDiff_nat_dR3 (m := 1) p (hf_cd : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) f))
    (hg_cd.of_le (by norm_num)) (fun z hz => dR3_eq_zero_of_outside hf_supp p hz)
  linarith

/-- Compact-support biharmonic `L²` pairing `∫ (Δ ψ)² = ∫ ψ · Δ² ψ` for `C⁴` `ψ` vanishing outside
`closedBall 0 R_0` (`0 < R_0`). -/
lemma ibp_mul_biharmonic_eq_lap_sq_3D {R_0 : ℝ} (hR0 : 0 < R_0)
    {ψ : R3 → ℝ} (hψ_cd : ContDiff ℝ (4 : ℕ∞) ψ)
    (hψ_supp : ∀ z : R3, R_0 < ‖z‖ → ψ z = 0) :
    ∫ z : R3, (lapAnisoScalar3D ψ z) ^ 2 =
      ∫ z : R3, ψ z * lapAnisoScalar3D (lapAnisoScalar3D ψ) z := by
  let u : R3 → ℝ := lapAnisoScalar3D ψ
  have hu_cd2 : ContDiff ℝ (2 : ℕ∞) u :=
    contDiff_lapAnisoScalar3D (m := 2) (hψ_cd : ContDiff ℝ ((2 + 2 : ℕ) : ℕ∞) ψ)
  have hψ_cd2 : ContDiff ℝ (2 : ℕ∞) ψ := hψ_cd.of_le (by norm_num)
  have hint_rhs : ∀ m : Fin 3,
      Integrable (fun z : R3 => ψ z * dR3 m (dR3 m u) z) volume := fun m => by
    have hcm : Continuous (dR3 m (dR3 m u)) :=
      (contDiff_nat_dR3 (m := 0) m
        (contDiff_nat_dR3 (m := 1) m (hu_cd2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) u))).continuous
    have hcs : HasCompactSupport (fun z : R3 => ψ z * dR3 m (dR3 m u) z) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          exact hz (by simp [hψ_supp z (not_le.mp hgt)])
    exact (hψ_cd2.continuous.mul hcm).integrable_of_hasCompactSupport hcs
  have hint_lhs : ∀ m : Fin 3,
      Integrable (fun z : R3 => dR3 m (dR3 m ψ) z * u z) volume := fun m => by
    have hcm : Continuous (dR3 m (dR3 m ψ)) :=
      (contDiff_nat_dR3 (m := 0) m
        (contDiff_nat_dR3 (m := 1) m (hψ_cd2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) ψ))).continuous
    have hcs : HasCompactSupport (fun z : R3 => dR3 m (dR3 m ψ) z * u z) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          have hs := dR3_eq_zero_of_outside
            (fun _ hw => dR3_eq_zero_of_outside hψ_supp m hw) m (not_le.mp hgt)
          exact hz (by simp [hs])
    exact (hcm.mul hu_cd2.continuous).integrable_of_hasCompactSupport hcs
  have hrhs_eq : ∫ z : R3, ψ z * lapAnisoScalar3D u z =
      ∑ m : Fin 3, ∫ z : R3, ψ z * dR3 m (dR3 m u) z := by
    rw [← conf_integral_finset_sum Finset.univ fun m _ => hint_rhs m]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only; unfold lapAnisoScalar3D; rw [Finset.mul_sum]
  have hlhs_eq : ∫ z : R3, (u z) ^ 2 =
      ∑ m : Fin 3, ∫ z : R3, dR3 m (dR3 m ψ) z * u z := by
    rw [← conf_integral_finset_sum Finset.univ fun m _ => hint_lhs m]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [← Finset.sum_mul]
    exact sq (u z)
  change ∫ z : R3, (u z) ^ 2 = ∫ z : R3, ψ z * lapAnisoScalar3D u z
  rw [hlhs_eq, hrhs_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact (ibp_double_dR3_3D hR0 m m hψ_cd2 hu_cd2 hψ_supp).symm

/-- Commutation `Δ²(∂_j ∂_k f) = ∂_j ∂_k (Δ² f)` for `C⁶` `f : R3 → ℝ`. -/
lemma lap_lap_dR3_two_comm_3D {f : R3 → ℝ} (hf_cd : ContDiff ℝ (6 : ℕ∞) f)
    (j k : Fin 3) (z : R3) :
    lapAnisoScalar3D (lapAnisoScalar3D (dR3 j (dR3 k f))) z =
      dR3 j (dR3 k (lapAnisoScalar3D (lapAnisoScalar3D f))) z := by
  have hdk5 : ContDiff ℝ (5 : ℕ∞) (dR3 k f) :=
    contDiff_nat_dR3 (m := 5) k (hf_cd : ContDiff ℝ ((5 + 1 : ℕ) : ℕ∞) f)
  have hlap4 : ContDiff ℝ (4 : ℕ∞) (lapAnisoScalar3D f) :=
    contDiff_lapAnisoScalar3D (m := 4) (hf_cd : ContDiff ℝ ((4 + 2 : ℕ) : ℕ∞) f)
  have hdlap3 : ContDiff ℝ (3 : ℕ∞) (dR3 k (lapAnisoScalar3D f)) :=
    contDiff_nat_dR3 (m := 3) k (hlap4 : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) _)
  have h1 : lapAnisoScalar3D (dR3 k f) = dR3 k (lapAnisoScalar3D f) :=
    funext fun y => (dR3_lapAnisoScalar3D_comm (hf_cd.of_le (by norm_num)) k y).symm
  have h2 : lapAnisoScalar3D (dR3 j (dR3 k f)) = dR3 j (dR3 k (lapAnisoScalar3D f)) :=
    funext fun y => by
      rw [← dR3_lapAnisoScalar3D_comm (hdk5.of_le (by norm_num)) j y, h1]
  have h3 : dR3 k (lapAnisoScalar3D (lapAnisoScalar3D f)) =
      lapAnisoScalar3D (dR3 k (lapAnisoScalar3D f)) :=
    funext fun y => dR3_lapAnisoScalar3D_comm (hlap4.of_le (by norm_num)) k y
  rw [h2, ← dR3_lapAnisoScalar3D_comm hdlap3 j z, ← h3]

/-- **Cross-Derivative Compact-Support `L²` Coercivity (`∫ f² ≤ 6561 R_0⁸ ∫ (Δ(∂_j ∂_k f))²`):** -/
theorem orthotropic_cross_deriv_coercivity_L2_3D {R_0 : ℝ} (hR0 : 0 < R_0) (j k : Fin 3)
    {f : R3 → ℝ} (hf_cd : ContDiff ℝ (4 : ℕ∞) f)
    (hf_supp : ∀ z : R3, R_0 < ‖z‖ → f z = 0) :
    ∫ z : R3, (f z) ^ 2 ≤
      6561 * R_0 ^ 8 * ∫ z : R3, (lapAnisoScalar3D (dR3 j (dR3 k f)) z) ^ 2 := by
  have hdk_cd3 : ContDiff ℝ (3 : ℕ∞) (dR3 k f) :=
    contDiff_nat_dR3 (m := 3) k (hf_cd : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) f)
  have hdjk_cd2 : ContDiff ℝ (2 : ℕ∞) (dR3 j (dR3 k f)) :=
    contDiff_nat_dR3 (m := 2) j (hdk_cd3 : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) _)
  have hdk_supp : ∀ z : R3, R_0 < ‖z‖ → dR3 k f z = 0 :=
    fun z hz => dR3_eq_zero_of_outside hf_supp k hz
  have hdjk_supp : ∀ z : R3, R_0 < ‖z‖ → dR3 j (dR3 k f) z = 0 :=
    fun z hz => dR3_eq_zero_of_outside hdk_supp j hz
  have hp1 := poincare_axis_L2_3D hR0 k (hf_cd.of_le (by norm_num)) hf_supp
  have hp2 := poincare_axis_L2_3D hR0 j (hdk_cd3.of_le (by norm_num)) hdk_supp
  have hlap := laplacian_coercivity_L2_3D hR0 hdjk_cd2 hdjk_supp
  calc ∫ z : R3, (f z) ^ 2
      ≤ (9 * R_0 ^ 2) * ∫ z : R3, (dR3 k f z) ^ 2 := hp1
    _ ≤ (9 * R_0 ^ 2) * ((9 * R_0 ^ 2) * ∫ z : R3, (dR3 j (dR3 k f) z) ^ 2) :=
        mul_le_mul_of_nonneg_left hp2 (by positivity)
    _ ≤ (9 * R_0 ^ 2) * ((9 * R_0 ^ 2) *
          (81 * R_0 ^ 4 * ∫ z : R3, (lapAnisoScalar3D (dR3 j (dR3 k f)) z) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlap (by positivity)) (by positivity)
    _ = 6561 * R_0 ^ 8 * ∫ z : R3, (lapAnisoScalar3D (dR3 j (dR3 k f)) z) ^ 2 := by ring

/-- Compact-support weighted AM-GM pairing bound:
`|∫ g(z) u(z)| ≤ (s / 2) * ∫ (u z)² + (27 * R_0³ * M²) / (2 * s)` whenever `g, u` vanish outside
`closedBall 0 R_0` and `∀ z, |g z| ≤ M`. -/
lemma abs_integral_mul_le_weighted_L2_3D {R_0 M s : ℝ}
    (hR0 : 0 < R_0) (_hM_nn : 0 ≤ M) (hs_pos : 0 < s)
    {g u : R3 → ℝ} (hg_c : Continuous g) (hu_c : Continuous u)
    (hg_supp : ∀ z : R3, R_0 < ‖z‖ → g z = 0)
    (hu_supp : ∀ z : R3, R_0 < ‖z‖ → u z = 0)
    (hg_bd : ∀ z : R3, |g z| ≤ M) :
    |∫ z : R3, g z * u z| ≤
      (s / 2) * (∫ z : R3, (u z) ^ 2) + (27 * R_0 ^ 3 * M ^ 2) / (2 * s) := by
  set L : ℝ := 3 * R_0
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hg_box : ∀ x : R3, x ∉ boxSetND e3 L → g x = 0 :=
    fun x hx => hg_supp x (norm_gt_of_notMem_three_box_3D hR0 hx)
  have hu_box : ∀ x : R3, x ∉ boxSetND e3 L → u x = 0 :=
    fun x hx => hu_supp x (norm_gt_of_notMem_three_box_3D hR0 hx)
  have hnorm_le : |∫ z : R3, g z * u z| ≤ ∫ z : R3, |g z * u z| := by
    have h1 := norm_integral_le_integral_norm (μ := volume) (fun z : R3 => g z * u z)
    simpa only [Real.norm_eq_abs] using h1
  have hbox_lhs : ∫ z : R3, |g z * u z| = ∫ x in boxSetND e3 L, |g x * u x| :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hg_box x hx, zero_mul, abs_zero]).symm
  have hbox_u2 : ∫ z : R3, (u z) ^ 2 = ∫ x in boxSetND e3 L, (u x) ^ 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hu_box x hx, zero_pow two_ne_zero]).symm
  have hvol : (volume (boxSetND e3 L)).toReal = L ^ 3 := by
    have hmp := measurePreserving_boxCoordEquiv e3
    have hpre : volume (boxSetND e3 L) = volume (boxCube 3 L) := by
      rw [← preimage_boxCoordEquiv_boxSetND e3 L]
      exact (hmp.measure_preimage (measurableSet_boxSetND e3 L).nullMeasurableSet).symm
    rw [hpre, volume_boxCube 3 hL_pos.le, ENNReal.toReal_ofReal (by positivity)]
  have hpt : ∀ x : R3, |g x * u x| ≤ (s / 2) * (u x) ^ 2 + M ^ 2 / (2 * s) := fun x => by
    have h1 : |g x * u x| ≤ M * |u x| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hg_bd x) (abs_nonneg _)
    have h2 : M * |u x| ≤ (s / 2) * (u x) ^ 2 + M ^ 2 / (2 * s) := by
      have hsq : 0 ≤ (s * |u x| - M) ^ 2 := sq_nonneg _
      have habs2 : |u x| ^ 2 = (u x) ^ 2 := sq_abs _
      have hrew : (s / 2) * (u x) ^ 2 + M ^ 2 / (2 * s) =
          (s ^ 2 * |u x| ^ 2 + M ^ 2) / (2 * s) := by
        rw [habs2]; field_simp [hs_pos.ne']
      rw [hrew, le_div_iff₀ (by positivity)]
      nlinarith only [hsq]
    exact h1.trans h2
  have hi_lhs : IntegrableOn (fun x : R3 => |g x * u x|) (boxSetND e3 L) volume :=
    integrableOn_boxSet3DR_3D L (hg_c.mul hu_c).abs
  have hi_u2 : IntegrableOn (fun x : R3 => (s / 2) * (u x) ^ 2) (boxSetND e3 L) volume :=
    integrableOn_boxSet3DR_3D L (continuous_const.mul (hu_c.pow 2))
  have hi_c : IntegrableOn (fun _ : R3 => M ^ 2 / (2 * s)) (boxSetND e3 L) volume :=
    integrableOn_boxSet3DR_3D L continuous_const
  have hmono := setIntegral_mono_on hi_lhs (hi_u2.add hi_c) (measurableSet_boxSetND e3 L)
    fun x _ => hpt x
  change ∫ x in boxSetND e3 L, |g x * u x| ≤
    ∫ x in boxSetND e3 L, ((s / 2) * (u x) ^ 2 + M ^ 2 / (2 * s)) at hmono
  rw [integral_add hi_u2 hi_c, integral_const_mul, setIntegral_const, smul_eq_mul,
    measureReal_def, hvol] at hmono
  have hL3 : L ^ 3 * (M ^ 2 / (2 * s)) = (27 * R_0 ^ 3 * M ^ 2) / (2 * s) := by
    dsimp only [L]; ring
  rw [hbox_lhs] at hnorm_le
  rw [hbox_u2]
  linarith [hnorm_le, hmono, hL3]

/-- **Rotation-Invariant Bounds (`≤ 36 * D4`, `≤ 36 * D5`) on `saintVenantSol3D` of
`orthotropicDiagAniso3D (fun r => a r ∘ Q)` and its 1st Partial Derivatives:** -/
theorem saintVenantSol3D_orthotropicDiagAniso3D_rot_bounds (Q : R3 ≃ₗᵢ[ℝ] R3)
    {a : Fin 3 → R3 → ℝ} {D4 D5 : ℝ}
    (hD4_nn : 0 ≤ D4) (hD5_nn : 0 ≤ D5)
    (ha : ∀ r : Fin 3, ContDiff ℝ (5 : ℕ∞) (a r))
    (hD4 : ∀ (r : Fin 3) (z : R3), ‖iteratedFDeriv ℝ 4 (a r) z‖ ≤ D4)
    (hD5 : ∀ (r : Fin 3) (z : R3), ‖iteratedFDeriv ℝ 5 (a r) z‖ ≤ D5)
    (y : R3) (i j k : Fin 3) :
    let h_rot := orthotropicDiagAniso3D (fun r => a r ∘ Q)
    |saintVenantSol3D h_rot y i j| ≤ 36 * D4 ∧
    |dR3 k (fun w => saintVenantSol3D h_rot w i j) y| ≤ 36 * D5 := by
  intro h_rot
  have ha_rot5 : ∀ r : Fin 3, ContDiff ℝ (5 : ℕ∞) (a r ∘ Q) :=
    fun r => (ha r).comp Q.contDiff
  have hh_cd5 : ∀ r s : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun w => h_rot w r s) :=
    fun r s => contDiff_orthotropicDiagAniso3D ha_rot5 r s
  have hb0 : |saintVenantSol3D h_rot y i j| ≤ 36 * D4 := by
    refine abs_saintVenantSol3D_le_of_fourth_partials
      (fun r s => (hh_cd5 r s).of_le (by norm_num)) (fun r s a₁ a₂ a₃ a₄ => ?_) i j
    by_cases hrs : r = s
    · have hfn : (fun w => h_rot w r s) = a r ∘ Q :=
        funext fun w => by simp [h_rot, orthotropicDiagAniso3D, hrs]
      rw [hfn]
      exact abs_dR3_four_comp_le (Q := Q) ((ha r).of_le (by norm_num)) (hD4 r) a₁ a₂ a₃ a₄ y
    · have hfn : (fun w => h_rot w r s) = fun _ => 0 :=
        funext fun w => by simp [h_rot, orthotropicDiagAniso3D, hrs]
      have h0 : ∀ m : Fin 3, dR3 m (fun _ : R3 => (0 : ℝ)) = fun _ => 0 := fun m => by
        funext w; unfold dR3; simp
      rw [hfn, h0 a₄, h0 a₃, h0 a₂, h0 a₁, abs_zero]
      exact hD4_nn
  let h_rot1 : AnisoMatR 3 := fun w r s => dR3 k (fun u => h_rot u r s) w
  have hh1_cd4 : ∀ r s : Fin 3, ContDiff ℝ (4 : ℕ∞) (fun w => h_rot1 w r s) :=
    fun r s => contDiff_nat_dR3 (m := 4) k ((hh_cd5 r s) : ContDiff ℝ ((4 + 1 : ℕ) : ℕ∞) _)
  have hb1 : |dR3 k (fun w => saintVenantSol3D h_rot w i j) y| ≤ 36 * D5 := by
    rw [dR3_saintVenantSol3D_eq hh_cd5 k i j y]
    refine abs_saintVenantSol3D_le_of_fourth_partials hh1_cd4 (fun r s a₁ a₂ a₃ a₄ => ?_) i j
    by_cases hrs : r = s
    · have hfn : (fun w => h_rot1 w r s) = dR3 k (a r ∘ Q) :=
        funext fun w => by
          change dR3 k (fun u => h_rot u r s) w = _
          have h1 : (fun u => h_rot u r s) = a r ∘ Q :=
            funext fun u => by simp [h_rot, orthotropicDiagAniso3D, hrs]
          rw [h1]
      rw [hfn]
      exact abs_dR3_five_comp_le (Q := Q) (ha r) (hD5 r) a₁ a₂ a₃ a₄ k y
    · have hfn : (fun w => h_rot1 w r s) = fun _ => 0 :=
        funext fun w => by
          change dR3 k (fun u => h_rot u r s) w = 0
          have h1 : (fun u => h_rot u r s) = fun _ => 0 :=
            funext fun u => by simp [h_rot, orthotropicDiagAniso3D, hrs]
          rw [h1]; unfold dR3; simp
      have h0 : ∀ m : Fin 3, dR3 m (fun _ : R3 => (0 : ℝ)) = fun _ => 0 := fun m => by
        funext w; unfold dR3; simp
      rw [hfn, h0 a₄, h0 a₃, h0 a₂, h0 a₁, abs_zero]
      exact hD5_nn
  exact ⟨hb0, hb1⟩

/-- **Headline Simultaneous Zero-Gauge 3-Parameter Arbitrary-Frame Orthotropic / Biaxial-Crystal
(`B ∈ O(3)`) Disjoint-Patch (`Γ_- ∩ Γ_+ = ∅`) Logarithmic `L²(ℝ³)` Stability Theorem:**
For **any** orthonormal principal frame `B : OrthonormalBasis (Fin 3) ℝ R3`, any antipodal patch
axis `θ₀ : R3` (`‖θ₀‖ = 1`), and any two near-flat `C⁶` 3-parameter orthotropic seismic
perturbations `h_m(z) = ∑_{r=0}^2 a_{m, r}(z) (B_r ⊗ B_r)` (`m = 1, 2`) supported in
`closedBall 0 R_0 ⊂ closedBall 0 R_Ω` (`3 * R_0 ≤ R_Ω`), travel-time discrepancy `≤ δ` across
strictly disjoint antipodal boundary caps `Γ_- × Γ_+` simultaneously bounds **all three** principal
moduli `∫ (a₁ r - a₂ r)²` (`r = 0, 1, 2`) by explicit closed-form `O(1 / log(1 / η_0))` rates with
**zero diffeomorphism gauge quotient**! -/
theorem orthotropic_frame_disjoint_patch_simultaneous_log_stability_3D
    {R_0 R_Ω η_dir η_cap ε L_a D4 D5 δ : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hδ_nn : 0 ≤ δ) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hLa_nn : 0 ≤ L_a) (hMw_le : (R_Ω * L_a) * ε ≤ 1 / 2)
    (hD4_nn : 0 ≤ D4) (hD5_nn : 0 ≤ D5)
    (B : OrthonormalBasis (Fin 3) ℝ R3) {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {a₁ a₂ : Fin 3 → R3 → ℝ}
    (ha₁_cd : ∀ r : Fin 3, ContDiff ℝ (6 : ℕ∞) (a₁ r))
    (ha₂_cd : ∀ r : Fin 3, ContDiff ℝ (6 : ℕ∞) (a₂ r))
    (hsupp₁ : ∀ (r : Fin 3) (z : R3), R_0 < ‖z‖ → a₁ r z = 0)
    (hsupp₂ : ∀ (r : Fin 3) (z : R3), R_0 < ‖z‖ → a₂ r z = 0)
    (ha₁_bd : ∀ (r : Fin 3) (z : R3), |a₁ r z| ≤ ε)
    (ha₂_bd : ∀ (r : Fin 3) (z : R3), |a₂ r z| ≤ ε)
    (ha₁_lip : ∀ (r : Fin 3) (z w : R3), |fderiv ℝ (a₁ r) z w| ≤ (L_a * ε) * ‖w‖)
    (ha₂_lip : ∀ (r : Fin 3) (z w : R3), |fderiv ℝ (a₂ r) z w| ≤ (L_a * ε) * ‖w‖)
    (hD4_1 : ∀ (r : Fin 3) (z : R3), ‖iteratedFDeriv ℝ 4 (a₁ r) z‖ ≤ D4)
    (hD4_2 : ∀ (r : Fin 3) (z : R3), ‖iteratedFDeriv ℝ 4 (a₂ r) z‖ ≤ D4)
    (hD5_1 : ∀ (r : Fin 3) (z : R3), ‖iteratedFDeriv ℝ 5 (a₁ r) z‖ ≤ D5)
    (hD5_2 : ∀ (r : Fin 3) (z : R3), ‖iteratedFDeriv ℝ 5 (a₂ r) z‖ ≤ D5)
    (hpatch_data : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + orthotropicFrameAniso3D B a₁ z) p q -
        riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + orthotropicFrameAniso3D B a₂ z) p q| ≤ δ)
    (hη_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_a) ^ 2) * ε ^ 2))
    (hη_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_a) ^ 2) * ε ^ 2) < 1) :
    let α := min (1 / 2 : ℝ) (η_dir / 4)
    let N := Nat.ceil (32 / α)
    let θ_α := (1 / (2 : ℝ)) ^ N
    let L := 3 * R_0
    let η_0 := (2048 * R_0 ^ 2 / α ^ 2) *
      (2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_a) ^ 2) * ε ^ 2)
    let A_base := (1 + (2 * (36 * D4) + 1) * L ^ 3) * (1 + (θ_α / (4 * L)) ^ 4)
    let C_SV := 9 * (((A_base ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (26 / (3 * θ_α)) ^ 13) +
      (192 * L ^ 5 * (36 * D5) ^ 2) / θ_α ^ 2)
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    ∀ i : Fin 3,
      ∫ z : R3, (a₁ i z - a₂ i z) ^ 2 ≤
        (6561 * R_0 ^ 8 * (2 * C_SV + 216 * R_0 ^ 3 * D4 ^ 2)) / Real.log (1 / η_0) := by
  intro α N θ_α L η_0 A_base C_SV
  let Q : R3 ≃ₗᵢ[ℝ] R3 := B.repr.symm
  let θ_rot : R3 := Q.symm θ₀
  have hθ_rot : ‖θ_rot‖ = 1 := by rw [LinearIsometryEquiv.norm_map]; exact hθ₀
  have hRΩ_pos : 0 < R_Ω := by linarith
  have hdisj : Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) :=
    bdryCap3D_disjoint_antipodal hRΩ_pos hcap_le hθ₀
  set s : ℝ := Real.log (1 / η_0)
  have hs_pos : 0 < s := Real.log_pos (one_lt_one_div hη_pos hη_lt1)
  let a₁_rot : Fin 3 → R3 → ℝ := fun r => a₁ r ∘ Q
  let a₂_rot : Fin 3 → R3 → ℝ := fun r => a₂ r ∘ Q
  have ha₁_rot6 : ∀ r : Fin 3, ContDiff ℝ (6 : ℕ∞) (a₁_rot r) :=
    fun r => (ha₁_cd r).comp Q.contDiff
  have ha₂_rot6 : ∀ r : Fin 3, ContDiff ℝ (6 : ℕ∞) (a₂_rot r) :=
    fun r => (ha₂_cd r).comp Q.contDiff
  have hsupp₁_rot : ∀ (r : Fin 3) (y : R3), R_0 < ‖y‖ → a₁_rot r y = 0 :=
    fun r y hy => hsupp₁ r (Q y) (by rwa [LinearIsometryEquiv.norm_map])
  have hsupp₂_rot : ∀ (r : Fin 3) (y : R3), R_0 < ‖y‖ → a₂_rot r y = 0 :=
    fun r y hy => hsupp₂ r (Q y) (by rwa [LinearIsometryEquiv.norm_map])
  have hlip_comp : ∀ {g : R3 → ℝ}, ContDiff ℝ (6 : ℕ∞) g →
      (∀ z w : R3, |fderiv ℝ g z w| ≤ (L_a * ε) * ‖w‖) →
      ∀ y w : R3, |fderiv ℝ (g ∘ Q) y w| ≤ (L_a * ε) * ‖w‖ := fun {g} hg hlip y w => by
    have hfd : fderiv ℝ (g ∘ Q) y w = fderiv ℝ g (Q y) (Q w) := by
      have hd1 : HasFDerivAt g (fderiv ℝ g (Q y)) (Q y) :=
        ((hg.of_le (by norm_num)).differentiable one_ne_zero (Q y)).hasFDerivAt
      have hd2 : HasFDerivAt (fun x : R3 => Q x) Q.toContinuousLinearMap y :=
        Q.toContinuousLinearMap.hasFDerivAt
      rw [(hd1.comp y hd2).fderiv]; rfl
    rw [hfd, ← LinearIsometryEquiv.norm_map Q w]
    exact hlip (Q y) (Q w)
  have hQ₁_lip : ∀ (θ y w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ (orthotropicDiagAniso3D a₁_rot)) y w| ≤ (L_a * ε) * ‖w‖ :=
    fun θ y w hθ => fderiv_rayDirQuad_orthotropicDiagAniso3D_le
      (fun r => (ha₁_rot6 r).differentiable (by norm_num))
      (fun r => hlip_comp (ha₁_cd r) (ha₁_lip r)) hθ y w
  have hQ₂_lip : ∀ (θ y w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ (orthotropicDiagAniso3D a₂_rot)) y w| ≤ (L_a * ε) * ‖w‖ :=
    fun θ y w hθ => fderiv_rayDirQuad_orthotropicDiagAniso3D_le
      (fun r => (ha₂_rot6 r).differentiable (by norm_num))
      (fun r => hlip_comp (ha₂_cd r) (ha₂_lip r)) hθ y w
  have hSV1 := saintVenantSol3D_orthotropicDiagAniso3D_rot_bounds Q hD4_nn hD5_nn
    (fun r => (ha₁_cd r).of_le (by norm_num)) hD4_1 hD5_1
  have hSV2 := saintVenantSol3D_orthotropicDiagAniso3D_rot_bounds Q hD4_nn hD5_nn
    (fun r => (ha₂_cd r).of_le (by norm_num)) hD4_2 hD5_2
  have hpatch_rot : ∀ p ∈ bdryCap3D R_Ω (-θ_rot) η_cap, ∀ q ∈ bdryCap3D R_Ω θ_rot η_cap,
      |riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun y => (1 : Matrix (Fin 3) (Fin 3) ℝ) + orthotropicDiagAniso3D a₁_rot y) p q -
        riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun y => (1 : Matrix (Fin 3) (Fin 3) ℝ) + orthotropicDiagAniso3D a₂_rot y) p q| ≤ δ := by
    intro p hp q hq
    have hp_neg : -θ_rot = Q.symm (-θ₀) := (map_neg Q.symm θ₀).symm
    rw [hp_neg] at hp
    have hQp : Q p ∈ bdryCap3D R_Ω (-θ₀) η_cap := (mem_bdryCap3D_rot_iff Q R_Ω η_cap (-θ₀) p).mp hp
    have hQq : Q q ∈ bdryCap3D R_Ω θ₀ η_cap := (mem_bdryCap3D_rot_iff Q R_Ω η_cap θ₀ q).mp hq
    have hr1 := riemDist_orthotropicFrameAniso3D_rot_eq B R_Ω a₁ p q
    have hr2 := riemDist_orthotropicFrameAniso3D_rot_eq B R_Ω a₂ p q
    change |riemDist (Metric.closedBall (0 : R3) R_Ω)
        (fun y => (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          orthotropicDiagAniso3D (fun r w => a₁ r (B.repr.symm w)) y) p q -
      riemDist (Metric.closedBall (0 : R3) R_Ω)
        (fun y => (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          orthotropicDiagAniso3D (fun r w => a₂ r (B.repr.symm w)) y) p q| ≤ δ
    rw [← hr1, ← hr2]
    exact hpatch_data (Q p) hQp (Q q) hQq
  obtain ⟨_, hSV_L2⟩ := ungauged_disjoint_patch_saintVenant_log_stability_3D
    hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le hδ_nn hε_nn hε_le hLa_nn hMw_le
    (by positivity : 0 ≤ 36 * D4) (by positivity : 0 ≤ 36 * D5) hθ_rot
    (contDiff_orthotropicDiagAniso3D fun r => (ha₁_rot6 r).of_le (by norm_num))
    (contDiff_orthotropicDiagAniso3D fun r => (ha₂_rot6 r).of_le (by norm_num))
    (orthotropicDiagAniso3D_isSymm a₁_rot) (orthotropicDiagAniso3D_isSymm a₂_rot)
    (fun _ hy => orthotropicDiagAniso3D_eq_zero_of_outside hsupp₁_rot hy)
    (fun _ hy => orthotropicDiagAniso3D_eq_zero_of_outside hsupp₂_rot hy)
    (orthotropicDiagAniso3D_op_le fun r y => ha₁_bd r (Q y))
    (orthotropicDiagAniso3D_op_le fun r y => ha₂_bd r (Q y))
    hQ₁_lip hQ₂_lip
    (fun y p q => (hSV1 y p q 0).1) (fun y p q => (hSV2 y p q 0).1)
    (fun y p q m => (hSV1 y p q m).2) (fun y p q m => (hSV2 y p q m).2)
    hpatch_rot hη_pos hη_lt1
  let ad : Fin 3 → R3 → ℝ := fun r y => a₁_rot r y - a₂_rot r y
  have had6 : ∀ r : Fin 3, ContDiff ℝ (6 : ℕ∞) (ad r) := fun r => (ha₁_rot6 r).sub (ha₂_rot6 r)
  have had_supp : ∀ (r : Fin 3) (y : R3), R_0 < ‖y‖ → ad r y = 0 :=
    fun r y hy => by simp [ad, hsupp₁_rot r y hy, hsupp₂_rot r y hy]
  let ΔS : R3 → Matrix (Fin 3) (Fin 3) ℝ := saintVenantSol3D (orthotropicDiagAniso3D ad)
  have hΔS_eq : ∀ (y : R3) (p q : Fin 3),
      ΔS y p q =
        saintVenantSol3D (orthotropicDiagAniso3D a₁_rot) y p q -
          saintVenantSol3D (orthotropicDiagAniso3D a₂_rot) y p q := fun y p q => by
    have hdg : orthotropicDiagAniso3D ad =
        fun w => orthotropicDiagAniso3D a₁_rot w - orthotropicDiagAniso3D a₂_rot w :=
      funext fun w => orthotropicDiagAniso3D_sub a₁_rot a₂_rot w
    change saintVenantSol3D (orthotropicDiagAniso3D ad) y p q = _
    rw [hdg,
      saintVenantSol3D_sub
        (contDiff_orthotropicDiagAniso3D fun r => (ha₁_rot6 r).of_le (by norm_num))
        (contDiff_orthotropicDiagAniso3D fun r => (ha₂_rot6 r).of_le (by norm_num)) y]
    rfl
  have hΔS_cd2 : ∀ p q : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun y => ΔS y p q) := fun p q =>
    contDiff_saintVenantSol3D (m := 2)
      (fun r s2 => contDiff_orthotropicDiagAniso3D
        (fun r' => ((had6 r') : ContDiff ℝ ((2 + 4 : ℕ) : ℕ∞) _)) r s2) p q
  have hΔS_supp : ∀ (p q : Fin 3) (y : R3), R_0 < ‖y‖ → ΔS y p q = 0 := fun p q y hy => by
    have h0 := saintVenantSol3D_eq_zero_of_outside
      (fun _ hw => orthotropicDiagAniso3D_eq_zero_of_outside had_supp hw) hy
    change (saintVenantSol3D (orthotropicDiagAniso3D ad) y) p q = 0
    rw [h0]; rfl
  have hΔS_entry_L2 : ∀ p q : Fin 3, ∫ y : R3, (ΔS y p q) ^ 2 ≤ C_SV / s ^ 2 := fun p q => by
    have heq : (∫ y : R3, (ΔS y p q) ^ 2) =
        ∫ y : R3, (saintVenantSol3D (orthotropicDiagAniso3D a₁_rot) y p q -
          saintVenantSol3D (orthotropicDiagAniso3D a₂_rot) y p q) ^ 2 :=
      integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [hΔS_eq y p q])
    rw [heq]
    have hle1 : ∫ y : R3, (saintVenantSol3D (orthotropicDiagAniso3D a₁_rot) y p q -
          saintVenantSol3D (orthotropicDiagAniso3D a₂_rot) y p q) ^ 2 ≤
        ∑ q' : Fin 3, ∫ y : R3, (saintVenantSol3D (orthotropicDiagAniso3D a₁_rot) y p q' -
          saintVenantSol3D (orthotropicDiagAniso3D a₂_rot) y p q') ^ 2 :=
      Finset.single_le_sum
        (f := fun q' : Fin 3 => ∫ y : R3,
          (saintVenantSol3D (orthotropicDiagAniso3D a₁_rot) y p q' -
            saintVenantSol3D (orthotropicDiagAniso3D a₂_rot) y p q') ^ 2)
        (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ q)
    have hle2 : ∑ q' : Fin 3, ∫ y : R3, (saintVenantSol3D (orthotropicDiagAniso3D a₁_rot) y p q' -
          saintVenantSol3D (orthotropicDiagAniso3D a₂_rot) y p q') ^ 2 ≤
        ∑ p' : Fin 3, ∑ q' : Fin 3, ∫ y : R3,
          (saintVenantSol3D (orthotropicDiagAniso3D a₁_rot) y p' q' -
            saintVenantSol3D (orthotropicDiagAniso3D a₂_rot) y p' q') ^ 2 :=
      Finset.single_le_sum
        (f := fun p' : Fin 3 => ∑ q' : Fin 3, ∫ y : R3,
          (saintVenantSol3D (orthotropicDiagAniso3D a₁_rot) y p' q' -
            saintVenantSol3D (orthotropicDiagAniso3D a₂_rot) y p' q') ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
        (Finset.mem_univ p)
    exact (hle1.trans hle2).trans hSV_L2
  refine ⟨hdisj, fun i => ?_⟩
  let j : Fin 3 := (orthotropicOtherIndices i).1
  let k : Fin 3 := (orthotropicOtherIndices i).2
  obtain ⟨hij, hik, hjk⟩ := orthotropicOtherIndices_distinct i
  let ψ : R3 → ℝ := dR3 j (dR3 k (ad i))
  have hψ_cd4 : ContDiff ℝ (4 : ℕ∞) ψ :=
    contDiff_nat_dR3 (m := 4) j
      (contDiff_nat_dR3 (m := 5) k ((had6 i) : ContDiff ℝ ((5 + 1 : ℕ) : ℕ∞) _))
  have hψ_supp : ∀ y : R3, R_0 < ‖y‖ → ψ y = 0 :=
    fun y hy => dR3_eq_zero_of_outside
      (fun _ hw => dR3_eq_zero_of_outside (had_supp i) k hw) j hy
  -- Bound all 4th derivatives |dR3 a₁ (dR3 a₂ ψ) y| ≤ 2 * D4:
  have hd2ψ_bd : ∀ (a₁ a₂ : Fin 3) (y : R3), |dR3 a₁ (dR3 a₂ ψ) y| ≤ 2 * D4 :=
    fun a₁ a₂ y => by
      have hc1 : ContDiff ℝ (4 : ℕ∞) (a₁_rot i) := (ha₁_rot6 i).of_le (by norm_num)
      have hc2 : ContDiff ℝ (4 : ℕ∞) (a₂_rot i) := (ha₂_rot6 i).of_le (by norm_num)
      have hs1 : dR3 k (ad i) = fun w => dR3 k (a₁_rot i) w - dR3 k (a₂_rot i) w :=
        funext fun w => dR3_sub_apply (hc1.differentiable (by norm_num))
          (hc2.differentiable (by norm_num)) k w
      have hc1_3 := contDiff_nat_dR3 (m := 3) k (hc1 : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) _)
      have hc2_3 := contDiff_nat_dR3 (m := 3) k (hc2 : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) _)
      have hs2 : ψ = fun w => dR3 j (dR3 k (a₁_rot i)) w - dR3 j (dR3 k (a₂_rot i)) w :=
        funext fun w => by
          change dR3 j (dR3 k (ad i)) w = _
          rw [hs1]
          exact dR3_sub_apply (hc1_3.differentiable (by norm_num))
            (hc2_3.differentiable (by norm_num)) j w
      have hc1_2 := contDiff_nat_dR3 (m := 2) j (hc1_3 : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) _)
      have hc2_2 := contDiff_nat_dR3 (m := 2) j (hc2_3 : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) _)
      have hs3 : dR3 a₂ ψ =
          fun w => dR3 a₂ (dR3 j (dR3 k (a₁_rot i))) w -
            dR3 a₂ (dR3 j (dR3 k (a₂_rot i))) w :=
        funext fun w => by
          rw [hs2]
          exact dR3_sub_apply (hc1_2.differentiable (by norm_num))
            (hc2_2.differentiable (by norm_num)) a₂ w
      have hc1_1 := contDiff_nat_dR3 (m := 1) a₂ (hc1_2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)
      have hc2_1 := contDiff_nat_dR3 (m := 1) a₂ (hc2_2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)
      rw [hs3, dR3_sub_apply (hc1_1.differentiable one_ne_zero)
        (hc2_1.differentiable one_ne_zero) a₁ y]
      have hb1 := abs_dR3_four_comp_le (Q := Q) ((ha₁_cd i).of_le (by norm_num))
        (hD4_1 i) a₁ a₂ j k y
      have hb2 := abs_dR3_four_comp_le (Q := Q) ((ha₂_cd i).of_le (by norm_num))
        (hD4_2 i) a₁ a₂ j k y
      linarith [abs_sub (dR3 a₁ (dR3 a₂ (dR3 j (dR3 k (a₁_rot i)))) y)
        (dR3 a₁ (dR3 a₂ (dR3 j (dR3 k (a₂_rot i)))) y)]
  -- Bound each paired term |∫ ψ · ∂_{p}(∂_{q} ΔS_{rs})| ≤ (C_SV / 2 + 54 R_0³ D4²) / s:
  have hpair_bd : ∀ (c₁ c₂ r s2 : Fin 3),
      |∫ y : R3, ψ y * dR3 c₁ (dR3 c₂ (fun w => ΔS w r s2)) y| ≤
        ((1 / 2 : ℝ) * C_SV + 54 * R_0 ^ 3 * D4 ^ 2) / s := fun c₁ c₂ r s2 => by
    rw [ibp_double_dR3_3D hR0_pos c₁ c₂ (hψ_cd4.of_le (by norm_num)) (hΔS_cd2 r s2) hψ_supp]
    have hg_c : Continuous (dR3 c₂ (dR3 c₁ ψ)) :=
      (contDiff_nat_dR3 (m := 0) c₂
        (contDiff_nat_dR3 (m := 1) c₁
          ((hψ_cd4.of_le (by norm_num)) : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) ψ))).continuous
    have hg_supp : ∀ y : R3, R_0 < ‖y‖ → dR3 c₂ (dR3 c₁ ψ) y = 0 :=
      fun y hy => dR3_eq_zero_of_outside
        (fun _ hw => dR3_eq_zero_of_outside hψ_supp c₁ hw) c₂ hy
    have h1 := abs_integral_mul_le_weighted_L2_3D hR0_pos (by positivity : 0 ≤ 2 * D4) hs_pos
      hg_c (hΔS_cd2 r s2).continuous hg_supp (hΔS_supp r s2) (hd2ψ_bd c₂ c₁)
    calc |∫ y : R3, dR3 c₂ (dR3 c₁ ψ) y * ΔS y r s2|
        ≤ (s / 2) * (∫ y : R3, (ΔS y r s2) ^ 2) +
            (27 * R_0 ^ 3 * (2 * D4) ^ 2) / (2 * s) := h1
      _ ≤ (s / 2) * (C_SV / s ^ 2) + (27 * R_0 ^ 3 * (2 * D4) ^ 2) / (2 * s) :=
          add_le_add (mul_le_mul_of_nonneg_left (hΔS_entry_L2 r s2) (by positivity)) le_rfl
      _ = ((1 / 2 : ℝ) * C_SV + 54 * R_0 ^ 3 * D4 ^ 2) / s := by
          field_simp [hs_pos.ne']; ring
  -- Pair ψ against the 6th-order Saint-Venant decoupling identity:
  have hlap_ψ_L2 : ∫ y : R3, (lapAnisoScalar3D ψ y) ^ 2 ≤
      (2 * C_SV + 216 * R_0 ^ 3 * D4 ^ 2) / s := by
    rw [ibp_mul_biharmonic_eq_lap_sq_3D hR0_pos hψ_cd4 hψ_supp]
    have hint_t : ∀ (c₁ c₂ r s2 : Fin 3),
        Integrable (fun y : R3 => ψ y * dR3 c₁ (dR3 c₂ (fun w => ΔS w r s2)) y) volume :=
      fun c₁ c₂ r s2 => by
        have hc : Continuous (dR3 c₁ (dR3 c₂ (fun w => ΔS w r s2))) :=
          (contDiff_nat_dR3 (m := 0) c₁
            (contDiff_nat_dR3 (m := 1) c₂
              ((hΔS_cd2 r s2) : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _))).continuous
        have hcs : HasCompactSupport
            (fun y : R3 => ψ y * dR3 c₁ (dR3 c₂ (fun w => ΔS w r s2)) y) :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
            fun y hy => by
              rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
              exact hy (by simp [hψ_supp y (not_le.mp hgt)])
        exact (hψ_cd4.continuous.mul hc).integrable_of_hasCompactSupport hcs
    let t₁ : R3 → ℝ := fun y => ψ y * dR3 j (dR3 k (fun w => ΔS w i i)) y
    let t₂ : R3 → ℝ := fun y => ψ y * dR3 i (dR3 j (fun w => ΔS w i k)) y
    let t₃ : R3 → ℝ := fun y => ψ y * dR3 i (dR3 k (fun w => ΔS w i j)) y
    let t₄ : R3 → ℝ := fun y => ψ y * dR3 i (dR3 i (fun w => ΔS w j k)) y
    have hrew : ∀ y : R3, ψ y * lapAnisoScalar3D (lapAnisoScalar3D ψ) y =
        ((t₁ y - t₂ y) - t₃ y) + t₄ y := fun y => by
      dsimp only [t₁, t₂, t₃, t₄]
      rw [lap_lap_dR3_two_comm_3D (had6 i) j k y,
        ← orthotropic_saintVenant_sixth_order_decoupling_3D had6 hij hik hjk y]
      ring
    have hi1 : Integrable t₁ volume := hint_t j k i i
    have hi2 : Integrable t₂ volume := hint_t i j i k
    have hi3 : Integrable t₃ volume := hint_t i k i j
    have hi4 : Integrable t₄ volume := hint_t i i j k
    have hint_split : ∫ y : R3, ψ y * lapAnisoScalar3D (lapAnisoScalar3D ψ) y =
        ((∫ y : R3, t₁ y) - (∫ y : R3, t₂ y) - (∫ y : R3, t₃ y)) + (∫ y : R3, t₄ y) := by
      have hc : ∫ y : R3, ψ y * lapAnisoScalar3D (lapAnisoScalar3D ψ) y =
          ∫ y : R3, (((t₁ y - t₂ y) - t₃ y) + t₄ y) :=
        integral_congr_ae (Eventually.of_forall hrew)
      have ha1 := integral_add ((hi1.sub hi2).sub hi3) hi4
      have ha2 := integral_sub (hi1.sub hi2) hi3
      have ha3 := integral_sub hi1 hi2
      dsimp only [Pi.add_apply, Pi.sub_apply] at ha1 ha2 ha3
      rw [hc, ha1, ha2, ha3]
    rw [hint_split]
    have hb1 := le_of_abs_le (hpair_bd j k i i)
    have hb2 := neg_le_of_abs_le (hpair_bd i j i k)
    have hb3 := neg_le_of_abs_le (hpair_bd i k i j)
    have hb4 := le_of_abs_le (hpair_bd i i j k)
    have h4B : 4 * (((1 / 2 : ℝ) * C_SV + 54 * R_0 ^ 3 * D4 ^ 2) / s) =
        (2 * C_SV + 216 * R_0 ^ 3 * D4 ^ 2) / s := by ring
    dsimp only [t₁, t₂, t₃, t₄]
    linarith [hb1, hb2, hb3, hb4, h4B]
  have had_L2 : ∫ y : R3, (ad i y) ^ 2 ≤
      (6561 * R_0 ^ 8 * (2 * C_SV + 216 * R_0 ^ 3 * D4 ^ 2)) / s := by
    calc ∫ y : R3, (ad i y) ^ 2
        ≤ 6561 * R_0 ^ 8 * ∫ y : R3, (lapAnisoScalar3D ψ y) ^ 2 :=
          orthotropic_cross_deriv_coercivity_L2_3D hR0_pos j k
            ((had6 i).of_le (by norm_num)) (had_supp i)
      _ ≤ 6561 * R_0 ^ 8 * ((2 * C_SV + 216 * R_0 ^ 3 * D4 ^ 2) / s) :=
          mul_le_mul_of_nonneg_left hlap_ψ_L2 (by positivity)
      _ = (6561 * R_0 ^ 8 * (2 * C_SV + 216 * R_0 ^ 3 * D4 ^ 2)) / s := by ring
  have hmp : MeasurePreserving Q volume volume := B.measurePreserving_repr_symm
  have hint_eq : (∫ y : R3, (ad i y) ^ 2) = ∫ z : R3, (a₁ i z - a₂ i z) ^ 2 :=
    hmp.integral_comp Q.toHomeomorph.measurableEmbedding (fun z => (a₁ i z - a₂ i z) ^ 2)
  rwa [hint_eq] at had_L2

/-- **Axis-Aligned 3-Parameter Orthotropic Diagonal (`B = e3`) Disjoint-Patch Logarithmic `L²`
Stability Corollary:** -/
theorem orthotropic_diag_disjoint_patch_simultaneous_log_stability_3D
    {R_0 R_Ω η_dir η_cap ε L_a D4 D5 δ : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hδ_nn : 0 ≤ δ) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hLa_nn : 0 ≤ L_a) (hMw_le : (R_Ω * L_a) * ε ≤ 1 / 2)
    (hD4_nn : 0 ≤ D4) (hD5_nn : 0 ≤ D5)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {a₁ a₂ : Fin 3 → R3 → ℝ}
    (ha₁_cd : ∀ r : Fin 3, ContDiff ℝ (6 : ℕ∞) (a₁ r))
    (ha₂_cd : ∀ r : Fin 3, ContDiff ℝ (6 : ℕ∞) (a₂ r))
    (hsupp₁ : ∀ (r : Fin 3) (z : R3), R_0 < ‖z‖ → a₁ r z = 0)
    (hsupp₂ : ∀ (r : Fin 3) (z : R3), R_0 < ‖z‖ → a₂ r z = 0)
    (ha₁_bd : ∀ (r : Fin 3) (z : R3), |a₁ r z| ≤ ε)
    (ha₂_bd : ∀ (r : Fin 3) (z : R3), |a₂ r z| ≤ ε)
    (ha₁_lip : ∀ (r : Fin 3) (z w : R3), |fderiv ℝ (a₁ r) z w| ≤ (L_a * ε) * ‖w‖)
    (ha₂_lip : ∀ (r : Fin 3) (z w : R3), |fderiv ℝ (a₂ r) z w| ≤ (L_a * ε) * ‖w‖)
    (hD4_1 : ∀ (r : Fin 3) (z : R3), ‖iteratedFDeriv ℝ 4 (a₁ r) z‖ ≤ D4)
    (hD4_2 : ∀ (r : Fin 3) (z : R3), ‖iteratedFDeriv ℝ 4 (a₂ r) z‖ ≤ D4)
    (hD5_1 : ∀ (r : Fin 3) (z : R3), ‖iteratedFDeriv ℝ 5 (a₁ r) z‖ ≤ D5)
    (hD5_2 : ∀ (r : Fin 3) (z : R3), ‖iteratedFDeriv ℝ 5 (a₂ r) z‖ ≤ D5)
    (hpatch_data : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + orthotropicDiagAniso3D a₁ z) p q -
        riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + orthotropicDiagAniso3D a₂ z) p q| ≤ δ)
    (hη_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_a) ^ 2) * ε ^ 2))
    (hη_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_a) ^ 2) * ε ^ 2) < 1) :
    let α := min (1 / 2 : ℝ) (η_dir / 4)
    let N := Nat.ceil (32 / α)
    let θ_α := (1 / (2 : ℝ)) ^ N
    let L := 3 * R_0
    let η_0 := (2048 * R_0 ^ 2 / α ^ 2) *
      (2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_a) ^ 2) * ε ^ 2)
    let A_base := (1 + (2 * (36 * D4) + 1) * L ^ 3) * (1 + (θ_α / (4 * L)) ^ 4)
    let C_SV := 9 * (((A_base ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (26 / (3 * θ_α)) ^ 13) +
      (192 * L ^ 5 * (36 * D5) ^ 2) / θ_α ^ 2)
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    ∀ i : Fin 3,
      ∫ z : R3, (a₁ i z - a₂ i z) ^ 2 ≤
        (6561 * R_0 ^ 8 * (2 * C_SV + 216 * R_0 ^ 3 * D4 ^ 2)) / Real.log (1 / η_0) := by
  have hpatch_e3 : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + orthotropicFrameAniso3D e3 a₁ z) p q -
        riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + orthotropicFrameAniso3D e3 a₂ z) p q| ≤ δ := by
    simp_rw [orthotropicFrameAniso3D_e3_eq_diag]
    exact hpatch_data
  exact orthotropic_frame_disjoint_patch_simultaneous_log_stability_3D
    hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le hδ_nn hε_nn hε_le hLa_nn hMw_le
    hD4_nn hD5_nn e3 hθ₀ ha₁_cd ha₂_cd hsupp₁ hsupp₂ ha₁_bd ha₂_bd ha₁_lip ha₂_lip
    hD4_1 hD4_2 hD5_1 hD5_2 hpatch_e3 hη_pos hη_lt1

/-- **Exact Zero-Gauge 3-Parameter Arbitrary-Frame Orthotropic Pointwise Uniqueness:**
For **any** orthonormal frame `B : OrthonormalBasis (Fin 3) ℝ R3`, if two `C⁶` 3-parameter
orthotropic perturbations `orthotropicFrameAniso3D B a₁` and `orthotropicFrameAniso3D B a₂`
supported in `closedBall 0 R_0` (`0 < R_0`) have equal `rayTransform2` along any arbitrarily small
open direction cap `‖θ - θ₀‖ < η_dir` (`0 < η_dir`), then **`a₁ i z = a₂ i z` for all `i ∈ Fin 3`
and all `z ∈ ℝ³`** (zero diffeomorphism gauge quotient)! -/
theorem orthotropic_frame_disjoint_patch_exact_uniqueness_3D
    {R_0 η_dir : ℝ} (hR0_pos : 0 < R_0) (hη_dir_pos : 0 < η_dir)
    (B : OrthonormalBasis (Fin 3) ℝ R3) {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {a₁ a₂ : Fin 3 → R3 → ℝ}
    (ha₁_cd : ∀ r : Fin 3, ContDiff ℝ (6 : ℕ∞) (a₁ r))
    (ha₂_cd : ∀ r : Fin 3, ContDiff ℝ (6 : ℕ∞) (a₂ r))
    (hsupp₁ : ∀ (r : Fin 3) (z : R3), R_0 < ‖z‖ → a₁ r z = 0)
    (hsupp₂ : ∀ (r : Fin 3) (z : R3), R_0 < ‖z‖ → a₂ r z = 0)
    (hcap_eq : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      rayTransform2 (realAnisoToSymTensor2 (orthotropicFrameAniso3D B a₁)) x θ =
        rayTransform2 (realAnisoToSymTensor2 (orthotropicFrameAniso3D B a₂)) x θ) :
    ∀ (i : Fin 3) (z : R3), a₁ i z = a₂ i z := by
  let Q : R3 ≃ₗᵢ[ℝ] R3 := B.repr.symm
  let θ_rot : R3 := Q.symm θ₀
  have hθ_rot : ‖θ_rot‖ = 1 := by rw [LinearIsometryEquiv.norm_map]; exact hθ₀
  let a₁_rot : Fin 3 → R3 → ℝ := fun r => a₁ r ∘ Q
  let a₂_rot : Fin 3 → R3 → ℝ := fun r => a₂ r ∘ Q
  have ha₁_rot6 : ∀ r : Fin 3, ContDiff ℝ (6 : ℕ∞) (a₁_rot r) :=
    fun r => (ha₁_cd r).comp Q.contDiff
  have ha₂_rot6 : ∀ r : Fin 3, ContDiff ℝ (6 : ℕ∞) (a₂_rot r) :=
    fun r => (ha₂_cd r).comp Q.contDiff
  have hsupp₁_rot : ∀ (r : Fin 3) (y : R3), R_0 < ‖y‖ → a₁_rot r y = 0 :=
    fun r y hy => hsupp₁ r (Q y) (by rwa [LinearIsometryEquiv.norm_map])
  have hsupp₂_rot : ∀ (r : Fin 3) (y : R3), R_0 < ‖y‖ → a₂_rot r y = 0 :=
    fun r y hy => hsupp₂ r (Q y) (by rwa [LinearIsometryEquiv.norm_map])
  have hcap_rot : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ_rot‖ < η_dir → ⟪θ, x⟫ = 0 →
      rayTransform2 (realAnisoToSymTensor2 (orthotropicDiagAniso3D a₁_rot)) x θ =
        rayTransform2 (realAnisoToSymTensor2 (orthotropicDiagAniso3D a₂_rot)) x θ := by
    intro θ x hθ hdir horth
    have hr1 := rayTransform2_orthotropicFrameAniso3D_rot_eq B a₁ x θ
    have hr2 := rayTransform2_orthotropicFrameAniso3D_rot_eq B a₂ x θ
    change rayTransform2
        (realAnisoToSymTensor2 (orthotropicDiagAniso3D (fun r w => a₁ r (B.repr.symm w)))) x θ =
      rayTransform2
        (realAnisoToSymTensor2 (orthotropicDiagAniso3D (fun r w => a₂ r (B.repr.symm w)))) x θ
    rw [← hr1, ← hr2]
    have hQθ : ‖Q θ‖ = 1 := by rw [LinearIsometryEquiv.norm_map]; exact hθ
    have hQdir : ‖Q θ - θ₀‖ < η_dir := by
      have hsub : Q θ - θ₀ = Q (θ - θ_rot) := by
        dsimp only [θ_rot]; rw [map_sub, LinearIsometryEquiv.apply_symm_apply]
      rw [hsub, LinearIsometryEquiv.norm_map]; exact hdir
    have hQorth : ⟪Q θ, Q x⟫ = 0 := by rw [LinearIsometryEquiv.inner_map_map]; exact horth
    exact hcap_eq (Q θ) (Q x) hQθ hQdir hQorth
  obtain ⟨hSV_eq, -⟩ := ungauged_disjoint_patch_rayTransform2_quotient_uniqueness_3D
    hR0_pos hη_dir_pos hθ_rot
    (contDiff_orthotropicDiagAniso3D fun r => (ha₁_rot6 r).of_le (by norm_num))
    (contDiff_orthotropicDiagAniso3D fun r => (ha₂_rot6 r).of_le (by norm_num))
    (orthotropicDiagAniso3D_isSymm a₁_rot) (orthotropicDiagAniso3D_isSymm a₂_rot)
    (fun _ hy => orthotropicDiagAniso3D_eq_zero_of_outside hsupp₁_rot hy)
    (fun _ hy => orthotropicDiagAniso3D_eq_zero_of_outside hsupp₂_rot hy)
    hcap_rot
  let ad : Fin 3 → R3 → ℝ := fun r y => a₁_rot r y - a₂_rot r y
  have had6 : ∀ r : Fin 3, ContDiff ℝ (6 : ℕ∞) (ad r) := fun r => (ha₁_rot6 r).sub (ha₂_rot6 r)
  have had_supp : ∀ (r : Fin 3) (y : R3), R_0 < ‖y‖ → ad r y = 0 :=
    fun r y hy => by simp [ad, hsupp₁_rot r y hy, hsupp₂_rot r y hy]
  have hSV_diff0 : ∀ y : R3, saintVenantSol3D (orthotropicDiagAniso3D ad) y = 0 := fun y => by
    have hdg : orthotropicDiagAniso3D ad =
        fun w => orthotropicDiagAniso3D a₁_rot w - orthotropicDiagAniso3D a₂_rot w :=
      funext fun w => orthotropicDiagAniso3D_sub a₁_rot a₂_rot w
    rw [hdg,
      saintVenantSol3D_sub
        (contDiff_orthotropicDiagAniso3D fun r => (ha₁_rot6 r).of_le (by norm_num))
        (contDiff_orthotropicDiagAniso3D fun r => (ha₂_rot6 r).of_le (by norm_num)) y,
      hSV_eq y, sub_self]
  intro i z
  let j : Fin 3 := (orthotropicOtherIndices i).1
  let k : Fin 3 := (orthotropicOtherIndices i).2
  obtain ⟨hij, hik, hjk⟩ := orthotropicOtherIndices_distinct i
  have hdjk_bih0 : ∀ y : R3,
      dR3 j (dR3 k (lapAnisoScalar3D (lapAnisoScalar3D (ad i)))) y = 0 := fun y => by
    have hdec := orthotropic_saintVenant_sixth_order_decoupling_3D had6 hij hik hjk y
    have hfn : ∀ p q : Fin 3,
        (fun w => saintVenantSol3D (orthotropicDiagAniso3D ad) w p q) = fun _ => 0 :=
      fun p q => funext fun w => by rw [hSV_diff0 w]; rfl
    have hd2_0 : ∀ p q : Fin 3, dR3 p (dR3 q (fun _ : R3 => (0 : ℝ))) y = 0 := fun p q => by
      have h1 : dR3 q (fun _ : R3 => (0 : ℝ)) = fun _ => 0 := by funext w; unfold dR3; simp
      rw [h1]; unfold dR3; simp
    dsimp only at hdec
    rw [hfn i i, hfn i k, hfn i j, hfn j k, hd2_0 j k, hd2_0 i j, hd2_0 i k, hd2_0 i i] at hdec
    linarith
  have hbih_cd2 : ContDiff ℝ (2 : ℕ∞) (lapAnisoScalar3D (lapAnisoScalar3D (ad i))) :=
    contDiff_lapAnisoScalar3D (m := 2)
      (contDiff_lapAnisoScalar3D (m := 4) ((had6 i) : ContDiff ℝ ((4 + 2 : ℕ) : ℕ∞) _))
  have hbih_supp : ∀ y : R3, R_0 < ‖y‖ →
      lapAnisoScalar3D (lapAnisoScalar3D (ad i)) y = 0 :=
    fun _ hy => lapAnisoScalar3D_eq_zero_of_outside
      (fun _ hw => lapAnisoScalar3D_eq_zero_of_outside (had_supp i) hw) hy
  have hdk_bih_cd1 : ContDiff ℝ (1 : ℕ∞) (dR3 k (lapAnisoScalar3D (lapAnisoScalar3D (ad i)))) :=
    contDiff_nat_dR3 (m := 1) k (hbih_cd2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)
  have hdk_bih_supp : ∀ y : R3, R_0 < ‖y‖ →
      dR3 k (lapAnisoScalar3D (lapAnisoScalar3D (ad i))) y = 0 :=
    fun _ hy => dR3_eq_zero_of_outside hbih_supp k hy
  have had_L2_le0 : ∫ y : R3, (ad i y) ^ 2 ≤ 0 := by
    have hp1 := poincare_axis_L2_3D hR0_pos j hdk_bih_cd1 hdk_bih_supp
    simp_rw [hdjk_bih0, zero_pow two_ne_zero, integral_zero, mul_zero] at hp1
    have hp2 := poincare_axis_L2_3D hR0_pos k (hbih_cd2.of_le (by norm_num)) hbih_supp
    have hbih_le0 : ∫ y : R3, (lapAnisoScalar3D (lapAnisoScalar3D (ad i)) y) ^ 2 ≤ 0 :=
      hp2.trans (by nlinarith only [hp1, show 0 ≤ 9 * R_0 ^ 2 by positivity])
    have hb := biharmonic_coercivity_L2_3D hR0_pos ((had6 i).of_le (by norm_num)) (had_supp i)
    exact hb.trans (by nlinarith only [hbih_le0, show 0 ≤ 6561 * R_0 ^ 8 by positivity])
  have had_int0 : ∫ y : R3, (ad i y) ^ 2 = 0 :=
    le_antisymm had_L2_le0 (integral_nonneg fun _ => sq_nonneg _)
  have hcs : HasCompactSupport (fun y : R3 => (ad i y) ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
      fun y hy => by
        rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
        exact hy (by simp [had_supp i y (not_le.mp hgt)])
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ => sq_nonneg _)
    (((had6 i).continuous.pow 2).integrable_of_hasCompactSupport hcs)).mp had_int0
  have hpt := ((had6 i).continuous.pow 2).ae_eq_iff_eq volume continuous_const |>.mp hae
  have hy0 : ad i (Q.symm z) = 0 := sq_eq_zero_iff.mp (congrFun hpt (Q.symm z))
  have hz0 : a₁ i (Q (Q.symm z)) - a₂ i (Q (Q.symm z)) = 0 := hy0
  rw [Q.apply_symm_apply] at hz0
  exact sub_eq_zero.mp hz0

/-! ## Section 3: Non-Vacuous Biaxial Distinct-3-Moduli Rotated Full-Shear `C^∞_c(B(0, R_0))`
    Orthotropic Seismic Witness -/

/-- **Non-Vacuous Biaxial Distinct-3-Moduli Rotated Full-Shear `C^∞_c(B(0, R_0))` Orthotropic
Seismic Witness:**
For every core radius `0 < R_0`, domain radius `3 * R_0 ≤ R_Ω`, and near-flat threshold
`0 < ε ≤ 1 / 4`, there exist an explicit non-coordinate orthonormal principal frame
`B : OrthonormalBasis (Fin 3) ℝ R3` (`B 2 = (1/√3, 1/√3, 1/√3)`), three `C^∞_c(B(0, R_0))`
principal profiles `a_wit : Fin 3 → R3 → ℝ`, and constants `L_a, D4, D5 ≥ 0` satisfying **all**
hypotheses of `orthotropic_frame_disjoint_patch_simultaneous_log_stability_3D`, such that:
1. All three principal moduli are strictly non-zero and **pairwise distinct** at the origin
   (`a_wit 0 0 ≠ 0`, `a_wit 1 0 ≠ 0`, `a_wit 2 0 ≠ 0`,
   `a_wit 0 0 ≠ a_wit 1 0 ∧ a_wit 1 0 ≠ a_wit 2 0 ∧ a_wit 0 0 ≠ a_wit 2 0` — genuinely biaxial!),
2. The rotated perturbation tensor `orthotropicFrameAniso3D B a_wit 0` has **strictly non-zero
   off-diagonal shear** (`∃ i j : Fin 3, i ≠ j ∧ orthotropicFrameAniso3D B a_wit 0 i j ≠ 0`)! -/
theorem concrete_orthotropic_biaxial_rotated_witness_3D
    {R_0 R_Ω ε : ℝ} (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) :
    ∃ (B : OrthonormalBasis (Fin 3) ℝ R3) (a_wit : Fin 3 → R3 → ℝ) (L_a D4 D5 : ℝ),
      0 ≤ L_a ∧ (R_Ω * L_a) * ε ≤ 1 / 2 ∧
      0 ≤ D4 ∧ 0 ≤ D5 ∧
      (∀ (m : ℕ) (r : Fin 3), ContDiff ℝ ((m : ℕ) : ℕ∞) (a_wit r)) ∧
      (∀ (r : Fin 3) (z : R3), R_0 < ‖z‖ → a_wit r z = 0) ∧
      (∀ r : Fin 3, a_wit r 0 ≠ 0) ∧
      (a_wit 0 0 ≠ a_wit 1 0 ∧ a_wit 1 0 ≠ a_wit 2 0 ∧ a_wit 0 0 ≠ a_wit 2 0) ∧
      (∃ i j : Fin 3, i ≠ j ∧ orthotropicFrameAniso3D B a_wit 0 i j ≠ 0) ∧
      (∀ (r : Fin 3) (z : R3), |a_wit r z| ≤ ε) ∧
      (∀ (r : Fin 3) (z w : R3), |fderiv ℝ (a_wit r) z w| ≤ (L_a * ε) * ‖w‖) ∧
      (∀ (r : Fin 3) (z : R3), ‖iteratedFDeriv ℝ 4 (a_wit r) z‖ ≤ D4) ∧
      (∀ (r : Fin 3) (z : R3), ‖iteratedFDeriv ℝ 5 (a_wit r) z‖ ≤ D5) := by
  let s3 : ℝ := 1 / Real.sqrt 3
  let u_ax : R3 := mkR3 s3 s3 s3
  have hs3_pos : 0 < s3 := by dsimp only [s3]; positivity
  have hs3_sq : s3 ^ 2 = 1 / 3 := by
    dsimp only [s3]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hu_ax : ‖u_ax‖ = 1 := by
    have hnsq : ‖u_ax‖ ^ 2 = 1 := by
      rw [norm_sq_R3_eq_sum, Fin.sum_univ_three]
      simp only [u_ax, mkR3_apply_0, mkR3_apply_1, mkR3_apply_2, hs3_sq]
      norm_num
    nlinarith only [norm_nonneg u_ax, hnsq]
  obtain ⟨B, hB2⟩ := exists_orthonormalBasis_axis2_eq_3D hu_ax
  obtain ⟨_, c_wit, _, L_c, L_b, D4_0, D5_0, _,
      _, hLc_nn, hLb_nn, hMw_cb, hD4_nn, hD5_nn, _,
      hcb_cd, hcb_supp, hc0_ne, _, _, hcb_bd, hcb_lip, hD4_0, hD5_0, _⟩ :=
    concrete_tilted_tti_full_shear_witness_3D hR0_pos hR0_core hε_pos hε_le
  let wt : Fin 3 → ℝ
    | 0 => 1 / 4
    | 1 => 1 / 2
    | 2 => 1
  have hwt_pos : ∀ r : Fin 3, 0 < wt r := fun r => by fin_cases r <;> norm_num [wt]
  have hwt_le1 : ∀ r : Fin 3, wt r ≤ 1 := fun r => by fin_cases r <;> norm_num [wt]
  let a_wit : Fin 3 → R3 → ℝ := fun r z => wt r * c_wit z
  have hRΩ_nn : 0 ≤ R_Ω := by linarith
  have hMw_c : (R_Ω * L_c) * ε ≤ 1 / 2 := by
    have h1 : (R_Ω * L_c) * ε ≤ (R_Ω * (L_c + L_b)) * ε :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith [hLb_nn]) hRΩ_nn) hε_pos.le
    exact h1.trans hMw_cb
  -- Prove non-zero off-diagonal shear by trace vs eigenvector B 2 contradiction:
  have hshear : ∃ i j : Fin 3, i ≠ j ∧ orthotropicFrameAniso3D B a_wit 0 i j ≠ 0 := by
    by_contra hno_shear
    have hno : ∀ i j : Fin 3, i ≠ j → orthotropicFrameAniso3D B a_wit 0 i j = 0 :=
      fun i j hij => Classical.not_not.mp fun hne => hno_shear ⟨i, j, hij, hne⟩
    let M : Matrix (Fin 3) (Fin 3) ℝ := orthotropicFrameAniso3D B a_wit 0
    have htr : M 0 0 + M 1 1 + M 2 2 = (7 / 4 : ℝ) * c_wit 0 := by
      have hsum : (∑ i : Fin 3, M i i) = ∑ r : Fin 3, a_wit r 0 * ∑ i : Fin 3, (B r i) ^ 2 := by
        dsimp only [M, orthotropicFrameAniso3D]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.mul_sum]
        refine congrArg (a_wit r 0 * ·) (Finset.sum_congr rfl fun i _ => by ring)
      have hB_norm : ∀ r : Fin 3, (∑ i : Fin 3, (B r i) ^ 2) = 1 := fun r => by
        rw [← norm_sq_R3_eq_sum, B.orthonormal.1 r, one_pow]
      simp only [hB_norm, mul_one] at hsum
      simp only [Fin.sum_univ_three, a_wit, wt] at hsum
      linarith
    have heig : ∀ i : Fin 3, M i i * s3 = c_wit 0 * s3 := fun i => by
      have hB2_coord : ∀ k : Fin 3, B 2 k = s3 := fun k => by
        rw [hB2]; fin_cases k <;> simp [u_ax]
      have hlhs : (∑ j : Fin 3, M i j * B 2 j) = M i i * s3 := by
        rw [Finset.sum_eq_single i]
        · rw [hB2_coord i]
        · intro j _ hji
          have hij : i ≠ j := fun h => hji h.symm
          dsimp only [M]
          rw [hno i j hij, zero_mul]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
      have hrhs : (∑ j : Fin 3, M i j * B 2 j) = c_wit 0 * s3 := by
        dsimp only [M, orthotropicFrameAniso3D]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        have hinner : ∀ r : Fin 3,
            (∑ j : Fin 3, a_wit r 0 * (B r i * B r j) * B 2 j) =
              a_wit r 0 * B r i * ⟪B r, B 2⟫ := fun r => by
          rw [inner_R3_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hinner]
        rw [Finset.sum_eq_single (2 : Fin 3)]
        · rw [real_inner_self_eq_norm_sq, B.orthonormal.1 2, one_pow, mul_one, hB2_coord i]
          dsimp only [a_wit, wt]; ring
        · intro r _ hr2
          rw [B.orthonormal.2 hr2, mul_zero]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ 2))
      linarith
    have hdiag_eq : ∀ i : Fin 3, M i i = c_wit 0 :=
      fun i => mul_right_cancel₀ hs3_pos.ne' (heig i)
    rw [hdiag_eq 0, hdiag_eq 1, hdiag_eq 2] at htr
    exact hc0_ne (by linarith)
  refine ⟨B, a_wit, L_c, D4_0, D5_0,
    hLc_nn, hMw_c, hD4_nn, hD5_nn,
    fun m r => contDiff_const.mul (hcb_cd m).1,
    fun r z hz => by dsimp only [a_wit]; rw [(hcb_supp z hz).1, mul_zero],
    fun r => mul_ne_zero (hwt_pos r).ne' hc0_ne,
    ⟨fun h => hc0_ne (by dsimp only [a_wit, wt] at h; linarith),
      fun h => hc0_ne (by dsimp only [a_wit, wt] at h; linarith),
      fun h => hc0_ne (by dsimp only [a_wit, wt] at h; linarith)⟩,
    hshear,
    fun r z => ?_,
    fun r z w => ?_,
    fun r z => ?_,
    fun r z => ?_⟩
  · dsimp only [a_wit]
    rw [abs_mul, abs_of_pos (hwt_pos r)]
    calc wt r * |c_wit z|
        ≤ 1 * (ε / 2) :=
          mul_le_mul (hwt_le1 r) (hcb_bd z).1 (abs_nonneg _) zero_le_one
      _ ≤ ε := by linarith [hε_pos]
  · have hfn : a_wit r = fun y => wt r * c_wit y := rfl
    have hc_diff : DifferentiableAt ℝ c_wit z := ((hcb_cd 1).1.differentiable one_ne_zero) z
    rw [hfn, fderiv_const_mul hc_diff, smul_apply, smul_eq_mul,
      abs_mul, abs_of_pos (hwt_pos r)]
    calc wt r * |fderiv ℝ c_wit z w|
        ≤ 1 * ((L_c * ε) * ‖w‖) :=
          mul_le_mul (hwt_le1 r) (hcb_lip z w).1 (abs_nonneg _) zero_le_one
      _ = (L_c * ε) * ‖w‖ := one_mul _
  · have hfn : a_wit r = (wt r) • c_wit := funext fun y => (smul_eq_mul (wt r) (c_wit y)).symm
    rw [hfn, iteratedFDeriv_const_smul_apply ((hcb_cd 4).1.contDiffAt), norm_smul,
      Real.norm_eq_abs, abs_of_pos (hwt_pos r)]
    calc wt r * ‖iteratedFDeriv ℝ 4 c_wit z‖
        ≤ 1 * D4_0 := mul_le_mul (hwt_le1 r) (hD4_0 z).1 (norm_nonneg _) zero_le_one
      _ = D4_0 := one_mul _
  · have hfn : a_wit r = (wt r) • c_wit := funext fun y => (smul_eq_mul (wt r) (c_wit y)).symm
    rw [hfn, iteratedFDeriv_const_smul_apply ((hcb_cd 5).1.contDiffAt), norm_smul,
      Real.norm_eq_abs, abs_of_pos (hwt_pos r)]
    calc wt r * ‖iteratedFDeriv ℝ 5 c_wit z‖
        ≤ 1 * D5_0 := mul_le_mul (hwt_le1 r) (hD5_0 z).1 (norm_nonneg _) zero_le_one
      _ = D5_0 := one_mul _

end MathlibExt.Analysis.Scattering.OrthotropicSeismicBoundaryRigidity3D
