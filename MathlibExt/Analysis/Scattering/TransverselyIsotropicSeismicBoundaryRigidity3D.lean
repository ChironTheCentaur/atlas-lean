/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.MovingMediumAcousticBoundaryRigidity3D

/-!
# 3D Transversely Isotropic (VTI Seismic / Uniaxial-Crystal) Zero-Gauge Boundary Rigidity

Rung 8 of `BDRY-RIGIDITY-3D-PARTIAL`: resolves the 2-parameter zero-gauge 3D Vertically
Transversely Isotropic (VTI) seismic / uniaxial-crystal near-flat boundary rigidity problem
on `Ω = closedBall 0 R_Ω ⊂ ℝ³` (`3 * R_0 ≤ R_Ω`) from strictly disjoint antipodal source and
receiver boundary patches `Γ_- × Γ_+` (`Γ_- ∩ Γ_+ = ∅`).

For a 3D transversely isotropic metric `g(z) = I₃ + h(z)` with 2 independent scalar profiles
`h(z) = vtiAniso3D c b z = c(z) I₃ + b(z) (e₂ ⊗ e₂)` (isotropic bulk wave-speed perturbation `c`
plus vertical/uniaxial seismic anisotropy profile `b`):

1. **Exact 5th-Order Horizontal Saint-Venant Decoupling & `(2, 2)` Horizontal Biharmonic Reduction
   (`Section 1`):**
   - `saintVenantSol3D_uniaxialAxis2Aniso3D_horiz` & `saintVenantSol3D_uniaxialAxis2Aniso3D_22`:
     for `i, j ∈ {0, 1}`, `(D_SV(b e₂⊗e₂))_{ij} = ∂_i ∂_j ∂_2² b`, while
     `(D_SV(b e₂⊗e₂))_{22} = Δ_H² b = (∂_0² + ∂_1²)² b`.
   - `vti_saintVenant_horiz_decoupling_3D`: exact 5th-order algebraic elimination of `b(z)`,
     `∂_0 (D_SV(c I₃ + b e₂⊗e₂))_{11} - ∂_1 (D_SV(c I₃ + b e₂⊗e₂))_{01} = ∂_0 (Δ² c)`,
     and `(D_SV(c I₃ + b e₂⊗e₂))_{22} = Δ (Δ_H c) + Δ_H² b`.
   - `poincare_axis0_L2_3D`, `horiz_biharmonic_coercivity_L2_3D` &
     `lap_horizLap_L2_le_biharmonic_L2_3D`:
     `∫ u² ≤ 9 R_0² ∫ (∂_0 u)²`, `∫ b² ≤ 6561 R_0⁸ ∫ (Δ_H² b)²`, and
     `∫ (Δ (Δ_H c))² ≤ ∫ (Δ² c)²` via compact-support mixed-Hessian IBP (`ibp_single_dR3_3D`).
2. **Simultaneous Zero-Gauge Quantitative Disjoint-Patch Logarithmic `L²(ℝ³)` Stability & Exact
   Pointwise Uniqueness (`Section 2`):**
   - `vti_disjoint_patch_simultaneous_log_stability_3D`: disjoint-patch travel-time discrepancy
     `|riemDist Ω (1 + vtiAniso3D c₁ b₁) p q - riemDist Ω (1 + vtiAniso3D c₂ b₂) p q| ≤ δ`
     simultaneously bounds **both** `∫ (c₁ - c₂)²` **and** `∫ (b₁ - b₂)²` by explicit closed-form
     `O(1 / log(1 / η_0))` rates with **zero diffeomorphism gauge quotient**!
   - `vti_disjoint_patch_exact_uniqueness_3D`: equal `rayTransform2` on any arbitrarily small open
     direction cap `‖θ - θ₀‖ < η_dir` forces `c₁ z = c₂ z` **and** `b₁ z = b₂ z` for all `z ∈ ℝ³`!
3. **Non-Vacuous `C^∞_c(B(0, R_0))` 2-Parameter VTI Seismic Witness (`Section 3`):**
   - `concrete_vti_two_param_witness_3D`: explicit `C^∞_c(B(0, R_0))` pair `(c_wit, b_wit)` with
     `c_wit 0 ≠ 0`, `b_wit 0 ≠ 0`, genuinely non-conformal anisotropy
     `vtiAniso3D c_wit b_wit 0 2 2 ≠ vtiAniso3D c_wit b_wit 0 0 0`, and non-vanishing decoupled
     invariants, satisfying all near-flat calibration hypotheses!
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

namespace MathlibExt.Analysis.Scattering.TransverselyIsotropicSeismicBoundaryRigidity3D

/-! ## Section 1: VTI Tensor Perturbations, Exact 5th-Order Saint-Venant Decoupling &
    Horizontal Biharmonic Coercivity -/

/-- Uniaxial vertical rank-1 symmetric perturbation
`(uniaxialAxis2Aniso3D b z)_{ij} = b(z) δ_{i2} δ_{j2}`. -/
def uniaxialAxis2Aniso3D (b : R3 → ℝ) : AnisoMatR 3 :=
  fun z i j => if i = 2 ∧ j = 2 then b z else 0

/-- 2-parameter Vertically Transversely Isotropic (VTI) symmetric tensor perturbation
`vtiAniso3D c b z = c(z) I₃ + b(z) (e₂ ⊗ e₂)`. -/
noncomputable def vtiAniso3D (c b : R3 → ℝ) : AnisoMatR 3 :=
  fun z => conformalAniso3D c z + uniaxialAxis2Aniso3D b z

/-- Horizontal 2D Laplacian `Δ_H u(z) = ∂_0² u(z) + ∂_1² u(z)` transverse to symmetry axis `e₂`. -/
noncomputable def horizLap3D (u : R3 → ℝ) (z : R3) : ℝ :=
  dR3 0 (dR3 0 u) z + dR3 1 (dR3 1 u) z

lemma uniaxialAxis2Aniso3D_isSymm (b : R3 → ℝ) (z : R3) :
    (uniaxialAxis2Aniso3D b z).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, uniaxialAxis2Aniso3D]
  by_cases hi : i = 2 <;> by_cases hj : j = 2 <;> simp [hi, hj]

lemma vtiAniso3D_isSymm (c b : R3 → ℝ) (z : R3) :
    (vtiAniso3D c b z).IsSymm := by
  ext i j
  have h1 : conformalAniso3D c z j i = conformalAniso3D c z i j :=
    congrFun (congrFun (conformalAniso3D_isSymm c z).eq i) j
  have h2 : uniaxialAxis2Aniso3D b z j i = uniaxialAxis2Aniso3D b z i j :=
    congrFun (congrFun (uniaxialAxis2Aniso3D_isSymm b z).eq i) j
  change conformalAniso3D c z j i + uniaxialAxis2Aniso3D b z j i =
    conformalAniso3D c z i j + uniaxialAxis2Aniso3D b z i j
  rw [h1, h2]

lemma contDiff_uniaxialAxis2Aniso3D {n : ℕ∞} {b : R3 → ℝ} (hb : ContDiff ℝ n b)
    (i j : Fin 3) :
    ContDiff ℝ n (fun z => uniaxialAxis2Aniso3D b z i j) := by
  by_cases h2 : i = 2 ∧ j = 2
  · have hf : (fun z => uniaxialAxis2Aniso3D b z i j) = b :=
      funext fun z => by simp [uniaxialAxis2Aniso3D, h2]
    rw [hf]; exact hb
  · have hf : (fun z => uniaxialAxis2Aniso3D b z i j) = fun _ => 0 :=
      funext fun z => by simp [uniaxialAxis2Aniso3D, h2]
    rw [hf]; exact contDiff_const

lemma contDiff_vtiAniso3D {n : ℕ∞} {c b : R3 → ℝ}
    (hc : ContDiff ℝ n c) (hb : ContDiff ℝ n b) (i j : Fin 3) :
    ContDiff ℝ n (fun z => vtiAniso3D c b z i j) :=
  (contDiff_conformalAniso3D hc i j).add (contDiff_uniaxialAxis2Aniso3D hb i j)

lemma uniaxialAxis2Aniso3D_eq_zero_of_outside {R_0 : ℝ} {b : R3 → ℝ}
    (hsupp : ∀ z : R3, R_0 < ‖z‖ → b z = 0) {z : R3} (hz : R_0 < ‖z‖) :
    uniaxialAxis2Aniso3D b z = 0 := by
  ext i j
  simp [uniaxialAxis2Aniso3D, hsupp z hz]

lemma vtiAniso3D_eq_zero_of_outside {R_0 : ℝ} {c b : R3 → ℝ}
    (hc : ∀ z : R3, R_0 < ‖z‖ → c z = 0) (hb : ∀ z : R3, R_0 < ‖z‖ → b z = 0)
    {z : R3} (hz : R_0 < ‖z‖) :
    vtiAniso3D c b z = 0 := by
  unfold vtiAniso3D
  rw [conformalAniso3D_eq_zero_of_outside hc hz, uniaxialAxis2Aniso3D_eq_zero_of_outside hb hz,
    add_zero]

lemma vtiAniso3D_sub (c₁ b₁ c₂ b₂ : R3 → ℝ) (z : R3) :
    vtiAniso3D (fun y => c₁ y - c₂ y) (fun y => b₁ y - b₂ y) z =
      vtiAniso3D c₁ b₁ z - vtiAniso3D c₂ b₂ z := by
  ext i j
  simp only [vtiAniso3D, Matrix.add_apply, Matrix.sub_apply, conformalAniso3D_apply,
    uniaxialAxis2Aniso3D]
  split_ifs <;> ring

lemma uniaxialAxis2Aniso3D_neg (b : R3 → ℝ) (z : R3) :
    uniaxialAxis2Aniso3D (fun y => -b y) z = -uniaxialAxis2Aniso3D b z := by
  ext i j
  simp only [Matrix.neg_apply, uniaxialAxis2Aniso3D]
  split_ifs <;> ring

lemma vtiAniso3D_op_le {ε : ℝ} {c b : R3 → ℝ}
    (hc_bd : ∀ z : R3, |c z| ≤ ε / 2) (hb_bd : ∀ z : R3, |b z| ≤ ε / 2) :
    ∀ (z u₁ u₂ : R3),
      |dotProduct u₁.ofLp ((vtiAniso3D c b z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖ := by
  intro z u₁ u₂
  have hexp : dotProduct u₁.ofLp ((vtiAniso3D c b z).mulVec u₂.ofLp) =
      c z * ⟪u₁, u₂⟫ + b z * (u₁ 2 * u₂ 2) := by
    rw [inner_R3_eq_sum]
    simp only [dotProduct, Matrix.mulVec, vtiAniso3D, Matrix.add_apply,
      conformalAniso3D_apply, uniaxialAxis2Aniso3D, Fin.sum_univ_three]
    norm_num
    ring
  rw [hexp]
  have hu1_2 : |u₁ 2| ≤ ‖u₁‖ := abs_apply_le_norm_R3 u₁ 2
  have hu2_2 : |u₂ 2| ≤ ‖u₂‖ := abs_apply_le_norm_R3 u₂ 2
  have h1 : |c z * ⟪u₁, u₂⟫| ≤ (ε / 2) * (‖u₁‖ * ‖u₂‖) := by
    rw [abs_mul]
    exact mul_le_mul (hc_bd z) (abs_real_inner_le_norm u₁ u₂) (abs_nonneg _)
      (le_trans (abs_nonneg _) (hc_bd z))
  have h2 : |b z * (u₁ 2 * u₂ 2)| ≤ (ε / 2) * (‖u₁‖ * ‖u₂‖) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (hb_bd z)
      (mul_le_mul hu1_2 hu2_2 (abs_nonneg _) (norm_nonneg u₁))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (le_trans (abs_nonneg _) (hb_bd z))
  calc |c z * ⟪u₁, u₂⟫ + b z * (u₁ 2 * u₂ 2)|
      ≤ |c z * ⟪u₁, u₂⟫| + |b z * (u₁ 2 * u₂ 2)| := abs_add_le _ _
    _ ≤ (ε / 2) * (‖u₁‖ * ‖u₂‖) + (ε / 2) * (‖u₁‖ * ‖u₂‖) := add_le_add h1 h2
    _ = ε * ‖u₁‖ * ‖u₂‖ := by ring

lemma rayDirQuad_vtiAniso3D_eq {θ : R3} (hθ : ‖θ‖ = 1) (c b : R3 → ℝ) :
    rayDirQuad θ (vtiAniso3D c b) = fun z => c z + (θ 2) ^ 2 * b z := by
  funext z
  have hconf := congrFun (rayDirQuad_conformalAniso3D_eq hθ c) z
  unfold rayDirQuad at hconf
  unfold rayDirQuad vtiAniso3D
  have hexp :
      dotProduct θ.ofLp ((conformalAniso3D c z + uniaxialAxis2Aniso3D b z).mulVec θ.ofLp) =
        dotProduct θ.ofLp ((conformalAniso3D c z).mulVec θ.ofLp) + (θ 2) ^ 2 * b z := by
    simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, uniaxialAxis2Aniso3D,
      Fin.sum_univ_three]
    norm_num
    ring
  rw [hexp, hconf]

lemma fderiv_rayDirQuad_vtiAniso3D_le {ε L_c L_b : ℝ} {c b : R3 → ℝ}
    (hc_diff : Differentiable ℝ c) (hb_diff : Differentiable ℝ b)
    (hc_lip : ∀ z w : R3, |fderiv ℝ c z w| ≤ (L_c * ε) * ‖w‖)
    (hb_lip : ∀ z w : R3, |fderiv ℝ b z w| ≤ (L_b * ε) * ‖w‖)
    {θ : R3} (hθ : ‖θ‖ = 1) (z w : R3) :
    |fderiv ℝ (rayDirQuad θ (vtiAniso3D c b)) z w| ≤ ((L_c + L_b) * ε) * ‖w‖ := by
  rw [rayDirQuad_vtiAniso3D_eq hθ c b]
  have hθ2_le1 : (θ 2) ^ 2 ≤ 1 := by
    have h1 : |θ 2| ≤ 1 := (abs_apply_le_norm_R3 θ 2).trans_eq hθ
    have h2 := pow_le_pow_left₀ (abs_nonneg (θ 2)) h1 2
    rwa [sq_abs, one_pow] at h2
  have hfun : (fun y : R3 => c y + (θ 2) ^ 2 * b y) =
      c + fun y => (θ 2) ^ 2 * b y := rfl
  rw [hfun, fderiv_add (hc_diff z) ((hb_diff z).const_mul ((θ 2) ^ 2)), add_apply,
    fderiv_const_mul (hb_diff z), smul_apply, smul_eq_mul]
  calc |fderiv ℝ c z w + (θ 2) ^ 2 * fderiv ℝ b z w|
      ≤ |fderiv ℝ c z w| + |(θ 2) ^ 2 * fderiv ℝ b z w| := abs_add_le _ _
    _ = |fderiv ℝ c z w| + (θ 2) ^ 2 * |fderiv ℝ b z w| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (θ 2))]
    _ ≤ (L_c * ε) * ‖w‖ + 1 * ((L_b * ε) * ‖w‖) :=
        add_le_add (hc_lip z w)
          (mul_le_mul hθ2_le1 (hb_lip z w) (abs_nonneg _) zero_le_one)
    _ = ((L_c + L_b) * ε) * ‖w‖ := by ring

/-- Row divergence of `uniaxialAxis2Aniso3D b`: `(div (b e₂⊗e₂))_j = δ_{j2} ∂_2 b`. -/
lemma divAniso3D_uniaxialAxis2Aniso3D (b : R3 → ℝ) (z : R3) (j : Fin 3) :
    divAniso3D (uniaxialAxis2Aniso3D b) z j = if j = 2 then dR3 2 b z else 0 := by
  unfold divAniso3D
  rw [Finset.sum_eq_single (2 : Fin 3)]
  · by_cases hj : j = 2
    · subst hj
      have hf : (fun y => uniaxialAxis2Aniso3D b y 2 2) = b :=
        funext fun y => by simp [uniaxialAxis2Aniso3D]
      rw [hf]; simp
    · have hf : (fun y => uniaxialAxis2Aniso3D b y j 2) = fun _ => 0 :=
        funext fun y => by simp [uniaxialAxis2Aniso3D, hj]
      rw [hf]; unfold dR3; simp [hj]
  · intro k _ hk2
    have hf : (fun y => uniaxialAxis2Aniso3D b y j k) = fun _ => 0 :=
      funext fun y => by simp [uniaxialAxis2Aniso3D, hk2]
    rw [hf]; unfold dR3; simp
  · intro h2; exact absurd (Finset.mem_univ (2 : Fin 3)) h2

/-- Double divergence of `uniaxialAxis2Aniso3D b`: `div div (b e₂⊗e₂) = ∂_2² b`. -/
lemma doubleDivAniso3D_uniaxialAxis2Aniso3D (b : R3 → ℝ) (z : R3) :
    doubleDivAniso3D (uniaxialAxis2Aniso3D b) z = dR3 2 (dR3 2 b) z := by
  unfold doubleDivAniso3D
  rw [Finset.sum_eq_single (2 : Fin 3)]
  · rw [Finset.sum_eq_single (2 : Fin 3)]
    · have hf : (fun y => uniaxialAxis2Aniso3D b y 2 2) = b :=
        funext fun y => by simp [uniaxialAxis2Aniso3D]
      rw [hf]
    · intro l _ hl2
      have hf : (fun y => uniaxialAxis2Aniso3D b y 2 l) = fun _ => 0 :=
        funext fun y => by simp [uniaxialAxis2Aniso3D, hl2]
      have hd0 : dR3 l (fun _ : R3 => (0 : ℝ)) = fun _ => 0 := by
        funext y; unfold dR3; simp
      rw [hf, hd0]; unfold dR3; simp
    · intro h2; exact absurd (Finset.mem_univ (2 : Fin 3)) h2
  · intro k _ hk2
    refine Finset.sum_eq_zero fun l _ => ?_
    have hf : (fun y => uniaxialAxis2Aniso3D b y k l) = fun _ => 0 :=
      funext fun y => by simp [uniaxialAxis2Aniso3D, hk2]
    have hd0 : dR3 l (fun _ : R3 => (0 : ℝ)) = fun _ => 0 := by
      funext y; unfold dR3; simp
    rw [hf, hd0]; unfold dR3; simp
  · intro h2; exact absurd (Finset.mem_univ (2 : Fin 3)) h2

/-- Horizontal `(i, j)` entries (`i ≠ 2`, `j ≠ 2`) of `saintVenantSol3D (uniaxialAxis2Aniso3D b)`
collapse cleanly to `∂_i ∂_j ∂_2² b`! -/
theorem saintVenantSol3D_uniaxialAxis2Aniso3D_horiz (b : R3 → ℝ) (z : R3)
    {i j : Fin 3} (hi : i ≠ 2) (hj : j ≠ 2) :
    saintVenantSol3D (uniaxialAxis2Aniso3D b) z i j =
      dR3 i (dR3 j (dR3 2 (dR3 2 b))) z := by
  have h0_ij : (fun y => uniaxialAxis2Aniso3D b y i j) = fun _ => 0 :=
    funext fun y => by simp [uniaxialAxis2Aniso3D, hi]
  have hdiv_i : (fun y => divAniso3D (uniaxialAxis2Aniso3D b) y i) = fun _ => 0 :=
    funext fun y => by simp [divAniso3D_uniaxialAxis2Aniso3D, hi]
  have hdiv_j : (fun y => divAniso3D (uniaxialAxis2Aniso3D b) y j) = fun _ => 0 :=
    funext fun y => by simp [divAniso3D_uniaxialAxis2Aniso3D, hj]
  have hdd : doubleDivAniso3D (uniaxialAxis2Aniso3D b) = dR3 2 (dR3 2 b) :=
    funext fun y => doubleDivAniso3D_uniaxialAxis2Aniso3D b y
  have hlap0 : lapAnisoScalar3D (fun _ : R3 => (0 : ℝ)) = fun _ => 0 := by
    funext y; unfold lapAnisoScalar3D dR3; simp
  have hd0 : ∀ r : Fin 3, dR3 r (fun _ : R3 => (0 : ℝ)) z = 0 := fun r => by
    unfold dR3; simp
  unfold saintVenantSol3D
  rw [h0_ij, hdiv_j, hdiv_i, hlap0, hlap0, hd0 i, hd0 j, hdd]
  ring

lemma contDiff_horizLap3D {m : ℕ} {u : R3 → ℝ}
    (hu : ContDiff ℝ ((m + 2 : ℕ) : ℕ∞) u) :
    ContDiff ℝ ((m : ℕ) : ℕ∞) (horizLap3D u) := by
  have hd0 : ContDiff ℝ ((m : ℕ) : ℕ∞) (dR3 0 (dR3 0 u)) :=
    contDiff_nat_dR3 (m := m) 0
      (contDiff_nat_dR3 (m := m + 1) 0 (hu : ContDiff ℝ ((m + 1 + 1 : ℕ) : ℕ∞) u))
  have hd1 : ContDiff ℝ ((m : ℕ) : ℕ∞) (dR3 1 (dR3 1 u)) :=
    contDiff_nat_dR3 (m := m) 1
      (contDiff_nat_dR3 (m := m + 1) 1 (hu : ContDiff ℝ ((m + 1 + 1 : ℕ) : ℕ∞) u))
  unfold horizLap3D
  exact hd0.add hd1

lemma horizLap3D_eq_zero_of_outside {R_0 : ℝ} {u : R3 → ℝ}
    (hsupp : ∀ z : R3, R_0 < ‖z‖ → u z = 0) {z : R3} (hz : R_0 < ‖z‖) :
    horizLap3D u z = 0 := by
  unfold horizLap3D
  have h0 : dR3 0 (dR3 0 u) z = 0 :=
    dR3_eq_zero_of_outside (fun _ hw => dR3_eq_zero_of_outside hsupp 0 hw) 0 hz
  have h1 : dR3 1 (dR3 1 u) z = 0 :=
    dR3_eq_zero_of_outside (fun _ hw => dR3_eq_zero_of_outside hsupp 1 hw) 1 hz
  rw [h0, h1, add_zero]

lemma lapAnisoScalar3D_eq_horizLap3D_add_d22 (u : R3 → ℝ) (z : R3) :
    lapAnisoScalar3D u z = horizLap3D u z + dR3 2 (dR3 2 u) z := by
  unfold lapAnisoScalar3D horizLap3D
  rw [Fin.sum_univ_three]

lemma dR3_horizLap3D_comm {u : R3 → ℝ} (hu : ContDiff ℝ (3 : ℕ∞) u) (k : Fin 3) (z : R3) :
    dR3 k (horizLap3D u) z = horizLap3D (dR3 k u) z := by
  have hd00 : ContDiff ℝ (1 : ℕ∞) (dR3 0 (dR3 0 u)) :=
    contDiff_nat_dR3 (m := 1) 0
      (contDiff_nat_dR3 (m := 2) 0 (hu : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) u))
  have hd11 : ContDiff ℝ (1 : ℕ∞) (dR3 1 (dR3 1 u)) :=
    contDiff_nat_dR3 (m := 1) 1
      (contDiff_nat_dR3 (m := 2) 1 (hu : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) u))
  have hcomm_r : ∀ r : Fin 3, dR3 k (dR3 r (dR3 r u)) z = dR3 r (dR3 r (dR3 k u)) z := fun r => by
    have hdr_cd2 : ContDiff ℝ (2 : ℕ∞) (dR3 r u) :=
      contDiff_nat_dR3 (m := 2) r (hu : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) u)
    rw [dR3_comm_of_contDiff_two hdr_cd2 k r z]
    have hfun : dR3 k (dR3 r u) = dR3 r (dR3 k u) :=
      funext fun y => dR3_comm_of_contDiff_two (hu.of_le (by norm_num)) k r y
    rw [hfun]
  unfold horizLap3D
  rw [dR3_add_apply (hd00.differentiable one_ne_zero) (hd11.differentiable one_ne_zero) k z,
    hcomm_r 0, hcomm_r 1]

/-- Vertical `(2, 2)` entry of `saintVenantSol3D (uniaxialAxis2Aniso3D b)` collapses cleanly to
the horizontal biharmonic operator `Δ_H² b = horizLap3D (horizLap3D b)`! -/
theorem saintVenantSol3D_uniaxialAxis2Aniso3D_22 {b : R3 → ℝ}
    (hb : ContDiff ℝ (4 : ℕ∞) b) (z : R3) :
    saintVenantSol3D (uniaxialAxis2Aniso3D b) z 2 2 =
      horizLap3D (horizLap3D b) z := by
  have hb3 : ContDiff ℝ (3 : ℕ∞) b := hb.of_le (by norm_num)
  have hd2_cd3 : ContDiff ℝ (3 : ℕ∞) (dR3 2 b) :=
    contDiff_nat_dR3 (m := 3) 2 (hb : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) b)
  have hd22_cd2 : ContDiff ℝ (2 : ℕ∞) (dR3 2 (dR3 2 b)) :=
    contDiff_nat_dR3 (m := 2) 2 (hd2_cd3 : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) _)
  have hH_cd2 : ContDiff ℝ (2 : ℕ∞) (horizLap3D b) :=
    contDiff_horizLap3D (m := 2) (hb : ContDiff ℝ ((2 + 2 : ℕ) : ℕ∞) b)
  have h22_fun : (fun y => uniaxialAxis2Aniso3D b y 2 2) = b :=
    funext fun y => by simp [uniaxialAxis2Aniso3D]
  have hdiv2_fun : (fun y => divAniso3D (uniaxialAxis2Aniso3D b) y 2) = dR3 2 b :=
    funext fun y => by simp [divAniso3D_uniaxialAxis2Aniso3D]
  have hdd_fun : doubleDivAniso3D (uniaxialAxis2Aniso3D b) = dR3 2 (dR3 2 b) :=
    funext fun y => doubleDivAniso3D_uniaxialAxis2Aniso3D b y
  -- Expand Δ² b = Δ_H² b + 2 ∂_2² (Δ_H b) + ∂_2⁴ b:
  have hlap_b : lapAnisoScalar3D b = fun y => horizLap3D b y + dR3 2 (dR3 2 b) y :=
    funext fun y => lapAnisoScalar3D_eq_horizLap3D_add_d22 b y
  have hlap_add : ∀ {f g : R3 → ℝ}, ContDiff ℝ (2 : ℕ∞) f → ContDiff ℝ (2 : ℕ∞) g →
      ∀ y : R3, lapAnisoScalar3D (fun w => f w + g w) y =
        lapAnisoScalar3D f y + lapAnisoScalar3D g y := fun {f g} hf hg y => by
    unfold lapAnisoScalar3D
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : dR3 k (fun w => f w + g w) = fun w => dR3 k f w + dR3 k g w :=
      funext fun w => dR3_add_apply (hf.differentiable (by norm_num))
        (hg.differentiable (by norm_num)) k w
    have hdf1 : ContDiff ℝ (1 : ℕ∞) (dR3 k f) :=
      contDiff_nat_dR3 (m := 1) k (hf : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) f)
    have hdg1 : ContDiff ℝ (1 : ℕ∞) (dR3 k g) :=
      contDiff_nat_dR3 (m := 1) k (hg : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) g)
    rw [h1]
    exact dR3_add_apply (hdf1.differentiable one_ne_zero) (hdg1.differentiable one_ne_zero) k y
  have hcomm_H22 : horizLap3D (dR3 2 (dR3 2 b)) z = dR3 2 (dR3 2 (horizLap3D b)) z := by
    have h1 : dR3 2 (horizLap3D b) = horizLap3D (dR3 2 b) :=
      funext fun y => dR3_horizLap3D_comm hb3 2 y
    rw [h1, dR3_horizLap3D_comm hd2_cd3 2 z]
  have hT1 : lapAnisoScalar3D (lapAnisoScalar3D b) z =
      horizLap3D (horizLap3D b) z + 2 * dR3 2 (dR3 2 (horizLap3D b)) z +
        dR3 2 (dR3 2 (dR3 2 (dR3 2 b))) z := by
    rw [hlap_b, hlap_add hH_cd2 hd22_cd2 z,
      lapAnisoScalar3D_eq_horizLap3D_add_d22 (horizLap3D b) z,
      lapAnisoScalar3D_eq_horizLap3D_add_d22 (dR3 2 (dR3 2 b)) z, hcomm_H22]
    ring
  have hT2 : dR3 2 (lapAnisoScalar3D (dR3 2 b)) z =
      dR3 2 (dR3 2 (horizLap3D b)) z + dR3 2 (dR3 2 (dR3 2 (dR3 2 b))) z := by
    have hlap_d2 : lapAnisoScalar3D (dR3 2 b) = dR3 2 (lapAnisoScalar3D b) :=
      funext fun y => (dR3_lapAnisoScalar3D_comm hb3 2 y).symm
    have hd2_H : ContDiff ℝ (1 : ℕ∞) (horizLap3D b) := hH_cd2.of_le (by norm_num)
    have hd2_22 : ContDiff ℝ (1 : ℕ∞) (dR3 2 (dR3 2 b)) := hd22_cd2.of_le (by norm_num)
    have h1 : dR3 2 (lapAnisoScalar3D b) =
        fun y => dR3 2 (horizLap3D b) y + dR3 2 (dR3 2 (dR3 2 b)) y :=
      funext fun y => by
        rw [hlap_b]
        exact dR3_add_apply (hd2_H.differentiable one_ne_zero)
          (hd2_22.differentiable one_ne_zero) 2 y
    have hd3_H : ContDiff ℝ (1 : ℕ∞) (dR3 2 (horizLap3D b)) :=
      contDiff_nat_dR3 (m := 1) 2 (hH_cd2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)
    have hd3_22 : ContDiff ℝ (1 : ℕ∞) (dR3 2 (dR3 2 (dR3 2 b))) :=
      contDiff_nat_dR3 (m := 1) 2 (hd22_cd2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)
    rw [hlap_d2, h1,
      dR3_add_apply (hd3_H.differentiable one_ne_zero) (hd3_22.differentiable one_ne_zero) 2 z]
  unfold saintVenantSol3D
  rw [h22_fun, hdiv2_fun, hdd_fun, hT1, hT2]
  ring

lemma saintVenantSol3D_vtiAniso3D_eq {c b : R3 → ℝ}
    (hc : ContDiff ℝ (4 : ℕ∞) c) (hb : ContDiff ℝ (4 : ℕ∞) b) (z : R3) :
    saintVenantSol3D (vtiAniso3D c b) z =
      saintVenantSol3D (conformalAniso3D c) z +
        saintVenantSol3D (uniaxialAxis2Aniso3D b) z := by
  let zeroMat : AnisoMatR 3 := fun _ => 0
  have hvti_eq : vtiAniso3D c b =
      fun y => conformalAniso3D c y - uniaxialAxis2Aniso3D (fun w => -b w) y :=
    funext fun y => by unfold vtiAniso3D; rw [uniaxialAxis2Aniso3D_neg, sub_neg_eq_add]
  have hneg_eq : uniaxialAxis2Aniso3D (fun w => -b w) =
      fun y => zeroMat y - uniaxialAxis2Aniso3D b y :=
    funext fun y => by simp [zeroMat, uniaxialAxis2Aniso3D_neg]
  have hcd0 : ∀ i j : Fin 3, ContDiff ℝ (4 : ℕ∞) (fun y : R3 => zeroMat y i j) :=
    fun _ _ => contDiff_const
  have hSV0 : ∀ y : R3, saintVenantSol3D zeroMat y = 0 := fun y => by
    have h0 : zeroMat = fun w => zeroMat w - zeroMat w :=
      funext fun _ => (sub_self _).symm
    have hsub := saintVenantSol3D_sub (h₁ := zeroMat) (h₂ := zeroMat) hcd0 hcd0 y
    rw [← h0, sub_self] at hsub
    exact hsub
  rw [hvti_eq,
    saintVenantSol3D_sub (contDiff_conformalAniso3D hc)
      (contDiff_uniaxialAxis2Aniso3D hb.neg) z,
    hneg_eq,
    saintVenantSol3D_sub hcd0 (contDiff_uniaxialAxis2Aniso3D hb) z,
    hSV0 z, zero_sub, sub_neg_eq_add]

/-- **Exact 5th-Order Horizontal Saint-Venant VTI Decoupling Identity:**
For every `C⁵` pair `c, b : R3 → ℝ`, with `S := saintVenantSol3D (vtiAniso3D c b)`:
1. `dR3 0 (S · 1 1) z - dR3 1 (S · 0 1) z = dR3 0 (Δ² c) z` (**complete algebraic elimination of
   `b(z)`**!), and
2. `S z 2 2 = Δ (Δ_H c) z + Δ_H² b z`! -/
theorem vti_saintVenant_horiz_decoupling_3D {c b : R3 → ℝ}
    (hc : ContDiff ℝ (5 : ℕ∞) c) (hb : ContDiff ℝ (5 : ℕ∞) b) (z : R3) :
    (dR3 0 (fun y => saintVenantSol3D (vtiAniso3D c b) y 1 1) z -
        dR3 1 (fun y => saintVenantSol3D (vtiAniso3D c b) y 0 1) z =
      dR3 0 (lapAnisoScalar3D (lapAnisoScalar3D c)) z) ∧
    (saintVenantSol3D (vtiAniso3D c b) z 2 2 =
      lapAnisoScalar3D (horizLap3D c) z + horizLap3D (horizLap3D b) z) := by
  have hc4 : ContDiff ℝ (4 : ℕ∞) c := hc.of_le (by norm_num)
  have hb4 : ContDiff ℝ (4 : ℕ∞) b := hb.of_le (by norm_num)
  refine ⟨?_, ?_⟩
  · -- Part 1: Horizontal curl elimination ∂_0 S_{11} - ∂_1 S_{01} = ∂_0 (Δ² c):
    let g_c : R3 → ℝ := dR3 1 (lapAnisoScalar3D c)
    let f_b : R3 → ℝ := dR3 1 (dR3 2 (dR3 2 b))
    have hlap_cd3 : ContDiff ℝ (3 : ℕ∞) (lapAnisoScalar3D c) :=
      contDiff_lapAnisoScalar3D (m := 3) (hc : ContDiff ℝ ((3 + 2 : ℕ) : ℕ∞) c)
    have hgc_cd2 : ContDiff ℝ (2 : ℕ∞) g_c :=
      contDiff_nat_dR3 (m := 2) 1 (hlap_cd3 : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) _)
    have hbih_cd1 : ContDiff ℝ (1 : ℕ∞) (lapAnisoScalar3D (lapAnisoScalar3D c)) :=
      contDiff_lapAnisoScalar3D (m := 1) (hlap_cd3 : ContDiff ℝ ((1 + 2 : ℕ) : ℕ∞) _)
    have hfb_cd2 : ContDiff ℝ (2 : ℕ∞) f_b :=
      contDiff_nat_dR3 (m := 2) 1
        (contDiff_nat_dR3 (m := 3) 2
          (contDiff_nat_dR3 (m := 4) 2 (hb : ContDiff ℝ ((4 + 1 : ℕ) : ℕ∞) b)))
    have hS11 : (fun y => saintVenantSol3D (vtiAniso3D c b) y 1 1) =
        fun y => (lapAnisoScalar3D (lapAnisoScalar3D c) y - dR3 1 g_c y) + dR3 1 f_b y :=
      funext fun y => by
        rw [saintVenantSol3D_vtiAniso3D_eq hc4 hb4 y, Matrix.add_apply,
          saintVenantSol3D_conformalAniso3D_entry hc4 y 1 1,
          saintVenantSol3D_uniaxialAxis2Aniso3D_horiz b y (by decide) (by decide)]
        dsimp only [g_c, f_b]; norm_num
    have hS01 : (fun y => saintVenantSol3D (vtiAniso3D c b) y 0 1) =
        fun y => -dR3 0 g_c y + dR3 0 f_b y :=
      funext fun y => by
        rw [saintVenantSol3D_vtiAniso3D_eq hc4 hb4 y, Matrix.add_apply,
          saintVenantSol3D_conformalAniso3D_entry hc4 y 0 1,
          saintVenantSol3D_uniaxialAxis2Aniso3D_horiz b y (by decide) (by decide)]
        dsimp only [g_c, f_b]; norm_num
    have hd1_gc : Differentiable ℝ (dR3 1 g_c) :=
      (contDiff_nat_dR3 (m := 1) 1 (hgc_cd2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable
        one_ne_zero
    have hd0_gc : Differentiable ℝ (dR3 0 g_c) :=
      (contDiff_nat_dR3 (m := 1) 0 (hgc_cd2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable
        one_ne_zero
    have hd1_fb : Differentiable ℝ (dR3 1 f_b) :=
      (contDiff_nat_dR3 (m := 1) 1 (hfb_cd2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable
        one_ne_zero
    have hd0_fb : Differentiable ℝ (dR3 0 f_b) :=
      (contDiff_nat_dR3 (m := 1) 0 (hfb_cd2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable
        one_ne_zero
    have hbih_diff : Differentiable ℝ (lapAnisoScalar3D (lapAnisoScalar3D c)) :=
      hbih_cd1.differentiable one_ne_zero
    have hsub_diff : Differentiable ℝ
        (fun y => lapAnisoScalar3D (lapAnisoScalar3D c) y - dR3 1 g_c y) :=
      hbih_diff.sub hd1_gc
    rw [hS11, hS01,
      dR3_add_apply hsub_diff hd1_fb 0 z,
      dR3_sub_apply hbih_diff hd1_gc 0 z]
    have h_rhs01 : dR3 1 (fun y => -dR3 0 g_c y + dR3 0 f_b y) z =
        -dR3 1 (dR3 0 g_c) z + dR3 1 (dR3 0 f_b) z := by
      have hfun : (fun y => -dR3 0 g_c y + dR3 0 f_b y) =
          fun y => (-1 : ℝ) * dR3 0 g_c y + dR3 0 f_b y :=
        funext fun _ => by ring
      rw [hfun, dR3_add_apply (hd0_gc.const_mul (-1)) hd0_fb 1 z,
        dR3_const_mul_apply (-1) hd0_gc 1 z]
      ring
    rw [h_rhs01,
      dR3_comm_of_contDiff_two hgc_cd2 0 1 z,
      dR3_comm_of_contDiff_two hfb_cd2 0 1 z]
    ring
  · -- Part 2: S z 2 2 = Δ (Δ_H c) z + Δ_H² b z:
    rw [saintVenantSol3D_vtiAniso3D_eq hc4 hb4 z, Matrix.add_apply,
      saintVenantSol3D_conformalAniso3D_entry hc4 z 2 2,
      saintVenantSol3D_uniaxialAxis2Aniso3D_22 hb4 z]
    have hc3 : ContDiff ℝ (3 : ℕ∞) c := hc.of_le (by norm_num)
    have hcomm_c : lapAnisoScalar3D (horizLap3D c) z = horizLap3D (lapAnisoScalar3D c) z := by
      have h1 : ∀ r : Fin 3, dR3 r (dR3 r (lapAnisoScalar3D c)) z =
          lapAnisoScalar3D (dR3 r (dR3 r c)) z := fun r => by
        have hdr_cd3 : ContDiff ℝ (3 : ℕ∞) (dR3 r c) :=
          contDiff_nat_dR3 (m := 3) r (hc4 : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) c)
        have hstep : dR3 r (lapAnisoScalar3D c) = lapAnisoScalar3D (dR3 r c) :=
          funext fun y => dR3_lapAnisoScalar3D_comm hc3 r y
        rw [hstep, dR3_lapAnisoScalar3D_comm hdr_cd3 r z]
      unfold horizLap3D
      rw [h1 0, h1 1]
      unfold lapAnisoScalar3D
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hd00 : ContDiff ℝ (2 : ℕ∞) (dR3 0 (dR3 0 c)) :=
        contDiff_nat_dR3 (m := 2) 0
          (contDiff_nat_dR3 (m := 3) 0 (hc4 : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) c))
      have hd11 : ContDiff ℝ (2 : ℕ∞) (dR3 1 (dR3 1 c)) :=
        contDiff_nat_dR3 (m := 2) 1
          (contDiff_nat_dR3 (m := 3) 1 (hc4 : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) c))
      have hstep : dR3 k (fun y => dR3 0 (dR3 0 c) y + dR3 1 (dR3 1 c) y) =
          fun y => dR3 k (dR3 0 (dR3 0 c)) y + dR3 k (dR3 1 (dR3 1 c)) y :=
        funext fun y => dR3_add_apply (hd00.differentiable (by norm_num))
          (hd11.differentiable (by norm_num)) k y
      have hd00_k : ContDiff ℝ (1 : ℕ∞) (dR3 k (dR3 0 (dR3 0 c))) :=
        contDiff_nat_dR3 (m := 1) k (hd00 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)
      have hd11_k : ContDiff ℝ (1 : ℕ∞) (dR3 k (dR3 1 (dR3 1 c))) :=
        contDiff_nat_dR3 (m := 1) k (hd11 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)
      rw [hstep,
        dR3_add_apply (hd00_k.differentiable one_ne_zero)
          (hd11_k.differentiable one_ne_zero) k z]
    rw [hcomm_c, lapAnisoScalar3D_eq_horizLap3D_add_d22 (lapAnisoScalar3D c) z]
    norm_num

/-- **Single-Axis (`axis 0`) 3D Compact-Support Poincaré Inequality:**
`∫ z : R3, (f z)² ≤ 9 * R_0² * ∫ z : R3, (dR3 0 f z)²` for every `C¹` function `f : R3 → ℝ`
vanishing outside `closedBall 0 R_0` (`0 < R_0`). -/
theorem poincare_axis0_L2_3D {R_0 : ℝ} (hR0 : 0 < R_0) {f : R3 → ℝ}
    (hf_cd : ContDiff ℝ (1 : ℕ∞) f) (hsupp : ∀ z : R3, R_0 < ‖z‖ → f z = 0) :
    ∫ z : R3, (f z) ^ 2 ≤ (9 * R_0 ^ 2) * ∫ z : R3, (dR3 0 f z) ^ 2 := by
  set L : ℝ := 3 * R_0
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hdf0_c : Continuous (dR3 0 f) :=
    (contDiff_nat_dR3 (m := 0) 0 (hf_cd : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) f)).continuous
  have hf_box : ∀ z : R3, z ∉ boxSetND e3 L → f z = 0 :=
    fun z hz => hsupp z (norm_gt_of_notMem_three_box_3D hR0 hz)
  have hdf0_box : ∀ z : R3, z ∉ boxSetND e3 L → dR3 0 f z = 0 :=
    fun z hz => dR3_eq_zero_of_outside hsupp 0 (norm_gt_of_notMem_three_box_3D hR0 hz)
  have hint_f : ∫ z : R3, (f z) ^ 2 = ∫ x in boxSetND e3 L, (f x) ^ 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hf_box x hx, zero_pow two_ne_zero]).symm
  have hint_d0 : ∫ z : R3, (dR3 0 f z) ^ 2 = ∫ x in boxSetND e3 L, (dR3 0 f x) ^ 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hdf0_box x hx, zero_pow two_ne_zero]).symm
  have hslice : ∀ y : Fin 2 → ℝ,
      (∫ t in (-L / 2)..(L / 2), (f (boxPoint e3 0 t y)) ^ 2) ≤
        L ^ 2 * ∫ s in (-L / 2)..(L / 2), (dR3 0 f (boxPoint e3 0 s y)) ^ 2 := fun y => by
    let ψ : ℝ → ℝ := fun s => dR3 0 f (boxPoint e3 0 s y)
    have hbox_t_c : Continuous (fun s : ℝ => boxPoint e3 0 s y) := by
      have hfun : (fun s : ℝ => boxPoint e3 0 s y) =
          fun s => boxPoint e3 0 0 y + s • e3 0 :=
        funext fun s => boxPoint_eq_add_smul (m := 2) e3 0 s y
      rw [hfun]; exact continuous_const.add (continuous_id.smul continuous_const)
    have hψ_c : Continuous ψ := hdf0_c.comp hbox_t_c
    have hpt_le : ∀ t ∈ Set.Icc (-L / 2) (L / 2),
        (f (boxPoint e3 0 t y)) ^ 2 ≤ L * ∫ s in (-L / 2)..(L / 2), (ψ s) ^ 2 :=
      fun t ht => by
        have ht_lo : -L / 2 ≤ t := ht.1
        have ht_hi : t ≤ L / 2 := ht.2
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hasDerivAt_real_comp_boxPoint3D 0 hf_cd y s)
          (hψ_c.intervalIntegrable (-L / 2) t)
        have hface0 : f (boxPoint e3 0 (-L / 2) y) = 0 :=
          hsupp _ (norm_gt_boxPoint_face_three_R0 hR0 0 y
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
  have hbp_joint : Continuous (fun p : (Fin 2 → ℝ) × ℝ => boxPoint e3 0 p.2 p.1) := by
    have hfun : (fun p : (Fin 2 → ℝ) × ℝ => boxPoint e3 0 p.2 p.1) =
        fun p => boxPoint e3 0 0 p.1 + p.2 • e3 0 :=
      funext fun p => boxPoint_eq_add_smul (m := 2) e3 0 p.2 p.1
    rw [hfun]
    exact ((continuous_boxPoint (m := 2) e3 0 0).comp continuous_fst).add
      (continuous_snd.smul continuous_const)
  have hcont_y_lhs : Continuous
      (fun y : Fin 2 → ℝ => ∫ t in (-L / 2)..(L / 2), (f (boxPoint e3 0 t y)) ^ 2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((hf_cd.continuous.comp hbp_joint).pow 2) (-L / 2) (L / 2)
  have hcont_y_rhs : Continuous
      (fun y : Fin 2 → ℝ =>
        L ^ 2 * ∫ s in (-L / 2)..(L / 2), (dR3 0 f (boxPoint e3 0 s y)) ^ 2) :=
    continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        ((hdf0_c.comp hbp_joint).pow 2) (-L / 2) (L / 2))
  have h0_bound : ∫ z : R3, (f z) ^ 2 ≤ L ^ 2 * ∫ z : R3, (dR3 0 f z) ^ 2 := by
    rw [hint_f, hint_d0,
      integral_boxSet3DR_eq_iterated hL_pos 0 (f := fun x => (f x) ^ 2)
        (hf_cd.continuous.pow 2),
      integral_boxSet3DR_eq_iterated hL_pos 0 (f := fun x => (dR3 0 f x) ^ 2)
        (hdf0_c.pow 2),
      ← integral_const_mul]
    exact setIntegral_mono_on (integrableOn_boxCube2_real_of_continuous L hcont_y_lhs)
      (integrableOn_boxCube2_real_of_continuous L hcont_y_rhs)
      (measurableSet_boxCube 2 L) fun y _ => hslice y
  have hL2 : L ^ 2 = 9 * R_0 ^ 2 := by dsimp only [L]; ring
  rwa [hL2] at h0_bound

/-- Mixed-Hessian `L²` identity `∫ (∂_i² v)(∂_j² v) = ∫ (∂_i ∂_j v)² ≥ 0` for `C³` `v` supported in
`closedBall 0 R_0` (`0 < R_0`). -/
lemma integral_dR3_sq_mul_dR3_sq_eq {R_0 : ℝ} (hR0 : 0 < R_0) (i j : Fin 3)
    {v : R3 → ℝ} (hv_cd : ContDiff ℝ (3 : ℕ∞) v)
    (hv_supp : ∀ z : R3, R_0 < ‖z‖ → v z = 0) :
    ∫ z : R3, dR3 i (dR3 i v) z * dR3 j (dR3 j v) z =
      ∫ z : R3, (dR3 j (dR3 i v) z) ^ 2 := by
  have hdi_cd2 : ContDiff ℝ (2 : ℕ∞) (dR3 i v) :=
    contDiff_nat_dR3 (m := 2) i (hv_cd : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) v)
  have hdj_cd2 : ContDiff ℝ (2 : ℕ∞) (dR3 j v) :=
    contDiff_nat_dR3 (m := 2) j (hv_cd : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) v)
  have hdjj_cd1 : ContDiff ℝ (1 : ℕ∞) (dR3 j (dR3 j v)) :=
    contDiff_nat_dR3 (m := 1) j (hdj_cd2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)
  have hdji_cd1 : ContDiff ℝ (1 : ℕ∞) (dR3 j (dR3 i v)) :=
    contDiff_nat_dR3 (m := 1) j (hdi_cd2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)
  have hdi_supp : ∀ z : R3, R_0 < ‖z‖ → dR3 i v z = 0 :=
    fun z hz => dR3_eq_zero_of_outside hv_supp i hz
  have hstep1 : ∫ z : R3, dR3 j (dR3 j v) z * dR3 i (dR3 i v) z =
      -∫ z : R3, dR3 i (dR3 j (dR3 j v)) z * dR3 i v z :=
    ibp_single_dR3_3D hR0 i hdjj_cd1 (hdi_cd2.of_le (by norm_num))
      (fun z hz => dR3_eq_zero_of_outside (fun _ hw => dR3_eq_zero_of_outside hv_supp j hw) j hz)
  have hcomm_fn : ∀ z : R3, dR3 i (dR3 j (dR3 j v)) z = dR3 j (dR3 j (dR3 i v)) z := fun z => by
    rw [dR3_comm_of_contDiff_two hdj_cd2 i j z]
    have h1 : dR3 i (dR3 j v) = dR3 j (dR3 i v) :=
      funext fun y => dR3_comm_of_contDiff_two (hv_cd.of_le (by norm_num)) i j y
    rw [h1]
  have hstep2 : ∫ z : R3, dR3 i v z * dR3 j (dR3 j (dR3 i v)) z =
      -∫ z : R3, dR3 j (dR3 i v) z * dR3 j (dR3 i v) z :=
    ibp_single_dR3_3D hR0 j (hdi_cd2.of_le (by norm_num)) hdji_cd1 hdi_supp
  have hmul1 : ∫ z : R3, dR3 i (dR3 i v) z * dR3 j (dR3 j v) z =
      ∫ z : R3, dR3 j (dR3 j v) z * dR3 i (dR3 i v) z :=
    integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  have hmul2 : ∫ z : R3, dR3 i (dR3 j (dR3 j v)) z * dR3 i v z =
      ∫ z : R3, dR3 i v z * dR3 j (dR3 j (dR3 i v)) z := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [hcomm_fn z, mul_comm]
  have hsq : ∫ z : R3, dR3 j (dR3 i v) z * dR3 j (dR3 i v) z =
      ∫ z : R3, (dR3 j (dR3 i v) z) ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun z => (sq _).symm)
  linarith

/-- Horizontal Laplacian dominates `∂_0²` in `L²(ℝ³)`:
`∫ (dR3 0 (dR3 0 v))² ≤ ∫ (horizLap3D v)²` for `C³` `v` supported in `closedBall 0 R_0`. -/
lemma integral_d00_sq_le_horizLap3D_sq {R_0 : ℝ} (hR0 : 0 < R_0)
    {v : R3 → ℝ} (hv_cd : ContDiff ℝ (3 : ℕ∞) v)
    (hv_supp : ∀ z : R3, R_0 < ‖z‖ → v z = 0) :
    ∫ z : R3, (dR3 0 (dR3 0 v) z) ^ 2 ≤ ∫ z : R3, (horizLap3D v z) ^ 2 := by
  have hd_int : ∀ (i j : Fin 3),
      Integrable (fun z : R3 => dR3 i (dR3 i v) z * dR3 j (dR3 j v) z) volume := fun i j => by
    have hci : Continuous (dR3 i (dR3 i v)) :=
      (contDiff_nat_dR3 (m := 0) i
        (contDiff_nat_dR3 (m := 1) i
          ((hv_cd.of_le (by norm_num)) : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) v))).continuous
    have hcj : Continuous (dR3 j (dR3 j v)) :=
      (contDiff_nat_dR3 (m := 0) j
        (contDiff_nat_dR3 (m := 1) j
          ((hv_cd.of_le (by norm_num)) : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) v))).continuous
    have hcs : HasCompactSupport (fun z : R3 => dR3 i (dR3 i v) z * dR3 j (dR3 j v) z) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          have hs0 := dR3_eq_zero_of_outside
            (fun _ hw => dR3_eq_zero_of_outside hv_supp i hw) i (not_le.mp hgt)
          exact hz (by simp [hs0])
    exact (hci.mul hcj).integrable_of_hasCompactSupport hcs
  have hsq_int : ∀ i : Fin 3, Integrable (fun z : R3 => (dR3 i (dR3 i v) z) ^ 2) volume :=
    fun i => by
      have hf : (fun z : R3 => (dR3 i (dR3 i v) z) ^ 2) =
          fun z => dR3 i (dR3 i v) z * dR3 i (dR3 i v) z := funext fun _ => sq _
      rw [hf]; exact hd_int i i
  have hexp : (fun z : R3 => (horizLap3D v z) ^ 2) =
      fun z => ((dR3 0 (dR3 0 v) z) ^ 2 + (dR3 1 (dR3 1 v) z) ^ 2) +
        2 * (dR3 0 (dR3 0 v) z * dR3 1 (dR3 1 v) z) :=
    funext fun z => by unfold horizLap3D; ring
  have hsum_int : Integrable
      (fun z : R3 => (dR3 0 (dR3 0 v) z) ^ 2 + (dR3 1 (dR3 1 v) z) ^ 2) volume :=
    (hsq_int 0).add (hsq_int 1)
  rw [hexp, integral_add hsum_int ((hd_int 0 1).const_mul 2),
    integral_add (hsq_int 0) (hsq_int 1), integral_const_mul,
    integral_dR3_sq_mul_dR3_sq_eq hR0 0 1 hv_cd hv_supp]
  have hnn1 : 0 ≤ ∫ z : R3, (dR3 1 (dR3 1 v) z) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hnn2 : 0 ≤ ∫ z : R3, (dR3 1 (dR3 0 v) z) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  linarith

/-- **Horizontal Biharmonic `L²(ℝ³)` Coercivity (`∫ b² ≤ 6561 R_0⁸ ∫ (Δ_H² b)²`):**
For every `C⁵` function `b : R3 → ℝ` vanishing outside `closedBall 0 R_0` (`0 < R_0`),
iterating `poincare_axis0_L2_3D` and `integral_d00_sq_le_horizLap3D_sq` proves full 3D `L²`
coercivity of the horizontal biharmonic operator `horizLap3D (horizLap3D b)`! -/
theorem horiz_biharmonic_coercivity_L2_3D {R_0 : ℝ} (hR0 : 0 < R_0)
    {b : R3 → ℝ} (hb_cd : ContDiff ℝ (5 : ℕ∞) b)
    (hb_supp : ∀ z : R3, R_0 < ‖z‖ → b z = 0) :
    ∫ z : R3, (b z) ^ 2 ≤
      6561 * R_0 ^ 8 * ∫ z : R3, (horizLap3D (horizLap3D b) z) ^ 2 := by
  have hb3 : ContDiff ℝ (3 : ℕ∞) b := hb_cd.of_le (by norm_num)
  have hH_cd3 : ContDiff ℝ (3 : ℕ∞) (horizLap3D b) :=
    contDiff_horizLap3D (m := 3) (hb_cd : ContDiff ℝ ((3 + 2 : ℕ) : ℕ∞) b)
  have hH_supp : ∀ z : R3, R_0 < ‖z‖ → horizLap3D b z = 0 :=
    fun _ hz => horizLap3D_eq_zero_of_outside hb_supp hz
  have hstep_v : ∀ {v : R3 → ℝ}, ContDiff ℝ (3 : ℕ∞) v →
      (∀ z : R3, R_0 < ‖z‖ → v z = 0) →
      ∫ z : R3, (v z) ^ 2 ≤ 81 * R_0 ^ 4 * ∫ z : R3, (horizLap3D v z) ^ 2 :=
    fun {v} hv hv_s => by
      have hp1 := poincare_axis0_L2_3D hR0 (hv.of_le (by norm_num)) hv_s
      have hd0_cd1 : ContDiff ℝ (1 : ℕ∞) (dR3 0 v) :=
        contDiff_nat_dR3 (m := 1) 0 ((hv.of_le (by norm_num)) : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) v)
      have hp2 := poincare_axis0_L2_3D hR0 hd0_cd1
        (fun _ hz => dR3_eq_zero_of_outside hv_s 0 hz)
      have hh := integral_d00_sq_le_horizLap3D_sq hR0 hv hv_s
      calc ∫ z : R3, (v z) ^ 2
          ≤ (9 * R_0 ^ 2) * ∫ z : R3, (dR3 0 v z) ^ 2 := hp1
        _ ≤ (9 * R_0 ^ 2) * ((9 * R_0 ^ 2) * ∫ z : R3, (dR3 0 (dR3 0 v) z) ^ 2) :=
            mul_le_mul_of_nonneg_left hp2 (by positivity)
        _ = 81 * R_0 ^ 4 * ∫ z : R3, (dR3 0 (dR3 0 v) z) ^ 2 := by ring
        _ ≤ 81 * R_0 ^ 4 * ∫ z : R3, (horizLap3D v z) ^ 2 :=
            mul_le_mul_of_nonneg_left hh (by positivity)
  calc ∫ z : R3, (b z) ^ 2
      ≤ 81 * R_0 ^ 4 * ∫ z : R3, (horizLap3D b z) ^ 2 := hstep_v hb3 hb_supp
    _ ≤ 81 * R_0 ^ 4 * (81 * R_0 ^ 4 * ∫ z : R3, (horizLap3D (horizLap3D b) z) ^ 2) :=
        mul_le_mul_of_nonneg_left (hstep_v hH_cd3 hH_supp) (by positivity)
    _ = 6561 * R_0 ^ 8 * ∫ z : R3, (horizLap3D (horizLap3D b) z) ^ 2 := by ring

/-- Full biharmonic `L²` norm dominates mixed `Δ (Δ_H c)` `L²` norm:
`∫ (lapAnisoScalar3D (horizLap3D c))² ≤ ∫ (lapAnisoScalar3D (lapAnisoScalar3D c))²` for `C⁵` `c`
supported in `closedBall 0 R_0`! -/
theorem lap_horizLap_L2_le_biharmonic_L2_3D {R_0 : ℝ} (hR0 : 0 < R_0)
    {c : R3 → ℝ} (hc_cd : ContDiff ℝ (5 : ℕ∞) c)
    (hc_supp : ∀ z : R3, R_0 < ‖z‖ → c z = 0) :
    ∫ z : R3, (lapAnisoScalar3D (horizLap3D c) z) ^ 2 ≤
      ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D c) z) ^ 2 := by
  let f : R3 → ℝ := lapAnisoScalar3D c
  have hf_cd3 : ContDiff ℝ (3 : ℕ∞) f :=
    contDiff_lapAnisoScalar3D (m := 3) (hc_cd : ContDiff ℝ ((3 + 2 : ℕ) : ℕ∞) c)
  have hf_supp : ∀ z : R3, R_0 < ‖z‖ → f z = 0 :=
    fun _ hz => lapAnisoScalar3D_eq_zero_of_outside hc_supp hz
  -- First note lapAnisoScalar3D (horizLap3D c) = horizLap3D f:
  have hc4 : ContDiff ℝ (4 : ℕ∞) c := hc_cd.of_le (by norm_num)
  have hc3 : ContDiff ℝ (3 : ℕ∞) c := hc_cd.of_le (by norm_num)
  have hcomm_c : ∀ z : R3, lapAnisoScalar3D (horizLap3D c) z = horizLap3D f z := fun z => by
    have h1 : ∀ r : Fin 3, dR3 r (dR3 r f) z = lapAnisoScalar3D (dR3 r (dR3 r c)) z := fun r => by
      have hdr_cd3 : ContDiff ℝ (3 : ℕ∞) (dR3 r c) :=
        contDiff_nat_dR3 (m := 3) r (hc4 : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) c)
      have hstep : dR3 r f = lapAnisoScalar3D (dR3 r c) :=
        funext fun y => dR3_lapAnisoScalar3D_comm hc3 r y
      rw [hstep, dR3_lapAnisoScalar3D_comm hdr_cd3 r z]
    unfold horizLap3D
    rw [h1 0, h1 1]
    unfold lapAnisoScalar3D
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hd00 : ContDiff ℝ (2 : ℕ∞) (dR3 0 (dR3 0 c)) :=
      contDiff_nat_dR3 (m := 2) 0
        (contDiff_nat_dR3 (m := 3) 0 (hc4 : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) c))
    have hd11 : ContDiff ℝ (2 : ℕ∞) (dR3 1 (dR3 1 c)) :=
      contDiff_nat_dR3 (m := 2) 1
        (contDiff_nat_dR3 (m := 3) 1 (hc4 : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) c))
    have hstep : dR3 k (fun y => dR3 0 (dR3 0 c) y + dR3 1 (dR3 1 c) y) =
        fun y => dR3 k (dR3 0 (dR3 0 c)) y + dR3 k (dR3 1 (dR3 1 c)) y :=
      funext fun y => dR3_add_apply (hd00.differentiable (by norm_num))
        (hd11.differentiable (by norm_num)) k y
    have hd00_k : ContDiff ℝ (1 : ℕ∞) (dR3 k (dR3 0 (dR3 0 c))) :=
      contDiff_nat_dR3 (m := 1) k (hd00 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)
    have hd11_k : ContDiff ℝ (1 : ℕ∞) (dR3 k (dR3 1 (dR3 1 c))) :=
      contDiff_nat_dR3 (m := 1) k (hd11 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)
    rw [hstep,
      dR3_add_apply (hd00_k.differentiable one_ne_zero)
        (hd11_k.differentiable one_ne_zero) k z]
  simp_rw [hcomm_c]
  have hd_int : ∀ (i j : Fin 3),
      Integrable (fun z : R3 => dR3 i (dR3 i f) z * dR3 j (dR3 j f) z) volume := fun i j => by
    have hci : Continuous (dR3 i (dR3 i f)) :=
      (contDiff_nat_dR3 (m := 0) i
        (contDiff_nat_dR3 (m := 1) i
          ((hf_cd3.of_le (by norm_num)) : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) f))).continuous
    have hcj : Continuous (dR3 j (dR3 j f)) :=
      (contDiff_nat_dR3 (m := 0) j
        (contDiff_nat_dR3 (m := 1) j
          ((hf_cd3.of_le (by norm_num)) : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) f))).continuous
    have hcs : HasCompactSupport (fun z : R3 => dR3 i (dR3 i f) z * dR3 j (dR3 j f) z) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          have hs0 := dR3_eq_zero_of_outside
            (fun _ hw => dR3_eq_zero_of_outside hf_supp i hw) i (not_le.mp hgt)
          exact hz (by simp [hs0])
    exact (hci.mul hcj).integrable_of_hasCompactSupport hcs
  have hH2_int : Integrable (fun z : R3 => (horizLap3D f z) ^ 2) volume := by
    have hcH : Continuous (horizLap3D f) :=
      (contDiff_horizLap3D (m := 0)
        ((hf_cd3.of_le (by norm_num)) : ContDiff ℝ ((0 + 2 : ℕ) : ℕ∞) f)).continuous
    have hcs : HasCompactSupport (fun z : R3 => (horizLap3D f z) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          exact hz (by simp [horizLap3D_eq_zero_of_outside hf_supp (not_le.mp hgt)])
    exact (hcH.pow 2).integrable_of_hasCompactSupport hcs
  have hd22_sq_int : Integrable (fun z : R3 => (dR3 2 (dR3 2 f) z) ^ 2) volume := by
    have hfn : (fun z : R3 => (dR3 2 (dR3 2 f) z) ^ 2) =
        fun z => dR3 2 (dR3 2 f) z * dR3 2 (dR3 2 f) z := funext fun _ => sq _
    rw [hfn]; exact hd_int 2 2
  have hexp : (fun z : R3 => (lapAnisoScalar3D f z) ^ 2) =
      fun z => ((horizLap3D f z) ^ 2 + (dR3 2 (dR3 2 f) z) ^ 2) +
        (2 * (dR3 0 (dR3 0 f) z * dR3 2 (dR3 2 f) z) +
          2 * (dR3 1 (dR3 1 f) z * dR3 2 (dR3 2 f) z)) :=
    funext fun z => by
      rw [lapAnisoScalar3D_eq_horizLap3D_add_d22 f z]
      unfold horizLap3D; ring
  have h1_int : Integrable
      (fun z : R3 => (horizLap3D f z) ^ 2 + (dR3 2 (dR3 2 f) z) ^ 2) volume :=
    hH2_int.add hd22_sq_int
  have h2_int : Integrable
      (fun z : R3 => 2 * (dR3 0 (dR3 0 f) z * dR3 2 (dR3 2 f) z) +
        2 * (dR3 1 (dR3 1 f) z * dR3 2 (dR3 2 f) z)) volume :=
    ((hd_int 0 2).const_mul 2).add ((hd_int 1 2).const_mul 2)
  change ∫ z : R3, (horizLap3D f z) ^ 2 ≤ ∫ z : R3, (lapAnisoScalar3D f z) ^ 2
  rw [hexp, integral_add h1_int h2_int, integral_add hH2_int hd22_sq_int,
    integral_add ((hd_int 0 2).const_mul 2) ((hd_int 1 2).const_mul 2),
    integral_const_mul, integral_const_mul,
    integral_dR3_sq_mul_dR3_sq_eq hR0 0 2 hf_cd3 hf_supp,
    integral_dR3_sq_mul_dR3_sq_eq hR0 1 2 hf_cd3 hf_supp]
  have hnn22 : 0 ≤ ∫ z : R3, (dR3 2 (dR3 2 f) z) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hnn02 : 0 ≤ ∫ z : R3, (dR3 2 (dR3 0 f) z) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hnn12 : 0 ≤ ∫ z : R3, (dR3 2 (dR3 1 f) z) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  linarith

/-! ## Section 2: Simultaneous Zero-Gauge 2-Parameter VTI Seismic Disjoint-Patch Logarithmic
    `L²(ℝ³)` Stability & Exact Pointwise Uniqueness -/

/-- Compact-support weighted AM-GM `L²`-`H²` first-derivative interpolation bound:
for any `C²` function `u : R3 → ℝ` vanishing outside `closedBall 0 R_0` (`0 < R_0`) with
`∀ z, |dR3 k (dR3 k u) z| ≤ M₂` (`0 ≤ M₂`) and any `0 < r`,
`∫ z : R3, (dR3 k u z)² ≤ (r / 2) * ∫ z : R3, (u z)² + (27 * R_0³ * M₂²) / (2 * r)`! -/
lemma grad_dR3_L2_le_weighted_L2_H2_3D {R_0 M₂ r : ℝ}
    (hR0 : 0 < R_0) (_hM₂_nn : 0 ≤ M₂) (hr_pos : 0 < r) (k : Fin 3)
    {u : R3 → ℝ} (hu_cd : ContDiff ℝ (2 : ℕ∞) u)
    (hu_supp : ∀ z : R3, R_0 < ‖z‖ → u z = 0)
    (hu_d2 : ∀ z : R3, |dR3 k (dR3 k u) z| ≤ M₂) :
    ∫ z : R3, (dR3 k u z) ^ 2 ≤
      (r / 2) * (∫ z : R3, (u z) ^ 2) + (27 * R_0 ^ 3 * M₂ ^ 2) / (2 * r) := by
  set L : ℝ := 3 * R_0
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hdu_cd1 : ContDiff ℝ (1 : ℕ∞) (dR3 k u) :=
    contDiff_nat_dR3 (m := 1) k (hu_cd : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) u)
  have hd2u_c : Continuous (dR3 k (dR3 k u)) :=
    (contDiff_nat_dR3 (m := 0) k (hdu_cd1 : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) _)).continuous
  have hibp := ibp_single_dR3_3D hR0 k (hu_cd.of_le (by norm_num)) hdu_cd1 hu_supp
  have hsq_eq : ∫ z : R3, (dR3 k u z) ^ 2 = ∫ z : R3, -(u z * dR3 k (dR3 k u) z) := by
    have h1 : ∫ z : R3, (dR3 k u z) ^ 2 = ∫ z : R3, dR3 k u z * dR3 k u z :=
      integral_congr_ae (Eventually.of_forall fun _ => sq _)
    rw [h1, integral_neg]; linarith [hibp]
  have hu_box : ∀ x : R3, x ∉ boxSetND e3 L → u x = 0 :=
    fun x hx => hu_supp x (norm_gt_of_notMem_three_box_3D hR0 hx)
  have hbox_lhs : ∫ z : R3, -(u z * dR3 k (dR3 k u) z) =
      ∫ x in boxSetND e3 L, -(u x * dR3 k (dR3 k u) x) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hu_box x hx, zero_mul, neg_zero]).symm
  have hbox_u2 : ∫ z : R3, (u z) ^ 2 = ∫ x in boxSetND e3 L, (u x) ^ 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hu_box x hx, zero_pow two_ne_zero]).symm
  have hvol : (volume (boxSetND e3 L)).toReal = L ^ 3 := by
    have hmp := measurePreserving_boxCoordEquiv e3
    have hpre : volume (boxSetND e3 L) = volume (boxCube 3 L) := by
      rw [← preimage_boxCoordEquiv_boxSetND e3 L]
      exact (hmp.measure_preimage (measurableSet_boxSetND e3 L).nullMeasurableSet).symm
    rw [hpre, volume_boxCube 3 hL_pos.le, ENNReal.toReal_ofReal (by positivity)]
  have hpt : ∀ x : R3,
      -(u x * dR3 k (dR3 k u) x) ≤ (r / 2) * (u x) ^ 2 + M₂ ^ 2 / (2 * r) := fun x => by
    have h1 : -(u x * dR3 k (dR3 k u) x) ≤ |u x| * M₂ := by
      calc -(u x * dR3 k (dR3 k u) x)
          ≤ |u x * dR3 k (dR3 k u) x| := neg_le_abs _
        _ = |u x| * |dR3 k (dR3 k u) x| := abs_mul _ _
        _ ≤ |u x| * M₂ := mul_le_mul_of_nonneg_left (hu_d2 x) (abs_nonneg _)
    have h2 : |u x| * M₂ ≤ (r / 2) * (u x) ^ 2 + M₂ ^ 2 / (2 * r) := by
      have hsq : 0 ≤ (r * |u x| - M₂) ^ 2 := sq_nonneg _
      have habs2 : |u x| ^ 2 = (u x) ^ 2 := sq_abs _
      have hrew : (r / 2) * (u x) ^ 2 + M₂ ^ 2 / (2 * r) =
          (r ^ 2 * |u x| ^ 2 + M₂ ^ 2) / (2 * r) := by
        rw [habs2]; field_simp [hr_pos.ne']
      rw [hrew, le_div_iff₀ (by positivity)]
      nlinarith only [hsq]
    exact h1.trans h2
  have hi_lhs : IntegrableOn (fun x : R3 => -(u x * dR3 k (dR3 k u) x)) (boxSetND e3 L) volume :=
    integrableOn_boxSet3DR_3D L (hu_cd.continuous.mul hd2u_c).neg
  have hi_u2 : IntegrableOn (fun x : R3 => (r / 2) * (u x) ^ 2) (boxSetND e3 L) volume :=
    integrableOn_boxSet3DR_3D L (continuous_const.mul (hu_cd.continuous.pow 2))
  have hi_c : IntegrableOn (fun _ : R3 => M₂ ^ 2 / (2 * r)) (boxSetND e3 L) volume :=
    integrableOn_boxSet3DR_3D L continuous_const
  have hmono := setIntegral_mono_on hi_lhs (hi_u2.add hi_c) (measurableSet_boxSetND e3 L)
    fun x _ => hpt x
  change ∫ x in boxSetND e3 L, -(u x * dR3 k (dR3 k u) x) ≤
    ∫ x in boxSetND e3 L, ((r / 2) * (u x) ^ 2 + M₂ ^ 2 / (2 * r)) at hmono
  rw [integral_add hi_u2 hi_c, integral_const_mul, setIntegral_const, smul_eq_mul,
    measureReal_def, hvol] at hmono
  have hL3 : L ^ 3 * (M₂ ^ 2 / (2 * r)) = (27 * R_0 ^ 3 * M₂ ^ 2) / (2 * r) := by
    dsimp only [L]; ring
  rw [hsq_eq, hbox_lhs, hbox_u2]
  linarith [hmono, hL3]

/-- **Headline Simultaneous Zero-Gauge 3D VTI Seismic 2-Parameter (`c`, `b`) Disjoint-Patch
(`Γ_- ∩ Γ_+ = ∅`) Logarithmic `L²(ℝ³)` Stability Theorem:**
For any two near-flat `C⁶` Vertically Transversely Isotropic (VTI) perturbations
`h_m = vtiAniso3D c_m b_m = c_m I₃ + b_m (e₂ ⊗ e₂)` (`m = 1, 2`) supported in
`closedBall 0 R_0 ⊂ closedBall 0 R_Ω` (`3 * R_0 ≤ R_Ω`), travel-time discrepancy `≤ δ` across
strictly disjoint antipodal boundary caps `Γ_- × Γ_+` simultaneously bounds **both** the
isotropic bulk speed `L²(ℝ³)` error `∫ (c₁ - c₂)²` **and** the uniaxial anisotropy `L²(ℝ³)` error
`∫ (b₁ - b₂)²` by explicit closed-form `O(1 / log(1 / η_0))` rates with **zero diffeomorphism
gauge quotient**! -/
theorem vti_disjoint_patch_simultaneous_log_stability_3D
    {R_0 R_Ω η_dir η_cap ε L_c L_b M_SV0 M_SV1 M_SV2 δ : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hδ_nn : 0 ≤ δ) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hLc_nn : 0 ≤ L_c) (hLb_nn : 0 ≤ L_b)
    (hMw_le : (R_Ω * (L_c + L_b)) * ε ≤ 1 / 2)
    (hMSV0_nn : 0 ≤ M_SV0) (hMSV1_nn : 0 ≤ M_SV1) (hMSV2_nn : 0 ≤ M_SV2)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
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
    (hSV₁_bd : ∀ (z : R3) (i j : Fin 3),
      |saintVenantSol3D (vtiAniso3D c₁ b₁) z i j| ≤ M_SV0)
    (hSV₂_bd : ∀ (z : R3) (i j : Fin 3),
      |saintVenantSol3D (vtiAniso3D c₂ b₂) z i j| ≤ M_SV0)
    (hSV₁_d1 : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D (vtiAniso3D c₁ b₁) y i j) z| ≤ M_SV1)
    (hSV₂_d1 : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D (vtiAniso3D c₂ b₂) y i j) z| ≤ M_SV1)
    (hSV₁_d2 : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (dR3 k (fun y => saintVenantSol3D (vtiAniso3D c₁ b₁) y i j)) z| ≤ M_SV2)
    (hSV₂_d2 : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (dR3 k (fun y => saintVenantSol3D (vtiAniso3D c₂ b₂) y i j)) z| ≤ M_SV2)
    (hpatch_data : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + vtiAniso3D c₁ b₁ z) p q -
        riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + vtiAniso3D c₂ b₂ z) p q| ≤ δ)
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
    let A_base := (1 + (2 * M_SV0 + 1) * L ^ 3) * (1 + (θ_α / (4 * L)) ^ 4)
    let C_SV := 9 * (((A_base ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (26 / (3 * θ_α)) ^ 13) +
      (192 * L ^ 5 * M_SV1 ^ 2) / θ_α ^ 2)
    let C_dec := 2 * C_SV + 216 * R_0 ^ 3 * M_SV2 ^ 2
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    (∫ z : R3, (c₁ z - c₂ z) ^ 2 ≤
      (59049 * R_0 ^ 10 * C_dec) / Real.log (1 / η_0)) ∧
    (∫ z : R3, (b₁ z - b₂ z) ^ 2 ≤
      6561 * R_0 ^ 8 *
        ((2 * C_SV) / (Real.log (1 / η_0)) ^ 2 +
          (18 * R_0 ^ 2 * C_dec) / Real.log (1 / η_0))) := by
  intro α N θ_α L η_0 A_base C_SV C_dec
  set s : ℝ := Real.log (1 / η_0)
  have hs_pos : 0 < s := Real.log_pos (one_lt_one_div hη_pos hη_lt1)
  have hQ₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ (vtiAniso3D c₁ b₁)) z w| ≤ ((L_c + L_b) * ε) * ‖w‖ :=
    fun θ z w hθ => fderiv_rayDirQuad_vtiAniso3D_le
      (hc₁_cd.differentiable (by norm_num)) (hb₁_cd.differentiable (by norm_num))
      hc₁_lip hb₁_lip hθ z w
  have hQ₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ (vtiAniso3D c₂ b₂)) z w| ≤ ((L_c + L_b) * ε) * ‖w‖ :=
    fun θ z w hθ => fderiv_rayDirQuad_vtiAniso3D_le
      (hc₂_cd.differentiable (by norm_num)) (hb₂_cd.differentiable (by norm_num))
      hc₂_lip hb₂_lip hθ z w
  obtain ⟨hdisj, hSV_L2⟩ := ungauged_disjoint_patch_saintVenant_log_stability_3D
    hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le hδ_nn hε_nn hε_le
    (add_nonneg hLc_nn hLb_nn) hMw_le hMSV0_nn hMSV1_nn hθ₀
    (contDiff_vtiAniso3D (hc₁_cd.of_le (by norm_num)) (hb₁_cd.of_le (by norm_num)))
    (contDiff_vtiAniso3D (hc₂_cd.of_le (by norm_num)) (hb₂_cd.of_le (by norm_num)))
    (vtiAniso3D_isSymm c₁ b₁) (vtiAniso3D_isSymm c₂ b₂)
    (fun _ hz => vtiAniso3D_eq_zero_of_outside hsupp_c₁ hsupp_b₁ hz)
    (fun _ hz => vtiAniso3D_eq_zero_of_outside hsupp_c₂ hsupp_b₂ hz)
    (vtiAniso3D_op_le hc₁_bd hb₁_bd) (vtiAniso3D_op_le hc₂_bd hb₂_bd)
    hQ₁_lip hQ₂_lip hSV₁_bd hSV₂_bd hSV₁_d1 hSV₂_d1 hpatch_data hη_pos hη_lt1
  let cd : R3 → ℝ := fun z => c₁ z - c₂ z
  let bd : R3 → ℝ := fun z => b₁ z - b₂ z
  have hcd6 : ContDiff ℝ (6 : ℕ∞) cd := hc₁_cd.sub hc₂_cd
  have hbd6 : ContDiff ℝ (6 : ℕ∞) bd := hb₁_cd.sub hb₂_cd
  have hcd5 : ContDiff ℝ (5 : ℕ∞) cd := hcd6.of_le (by norm_num)
  have hbd5 : ContDiff ℝ (5 : ℕ∞) bd := hbd6.of_le (by norm_num)
  have hcd_supp : ∀ z : R3, R_0 < ‖z‖ → cd z = 0 :=
    fun z hz => by simp [cd, hsupp_c₁ z hz, hsupp_c₂ z hz]
  have hbd_supp : ∀ z : R3, R_0 < ‖z‖ → bd z = 0 :=
    fun z hz => by simp [bd, hsupp_b₁ z hz, hsupp_b₂ z hz]
  let ΔS : R3 → Matrix (Fin 3) (Fin 3) ℝ := saintVenantSol3D (vtiAniso3D cd bd)
  have hΔS_eq : ∀ (z : R3) (i j : Fin 3),
      ΔS z i j =
        saintVenantSol3D (vtiAniso3D c₁ b₁) z i j -
          saintVenantSol3D (vtiAniso3D c₂ b₂) z i j := fun z i j => by
    have hvti : vtiAniso3D cd bd = fun y => vtiAniso3D c₁ b₁ y - vtiAniso3D c₂ b₂ y :=
      funext fun y => vtiAniso3D_sub c₁ b₁ c₂ b₂ y
    change saintVenantSol3D (vtiAniso3D cd bd) z i j = _
    rw [hvti,
      saintVenantSol3D_sub
        (contDiff_vtiAniso3D (hc₁_cd.of_le (by norm_num)) (hb₁_cd.of_le (by norm_num)))
        (contDiff_vtiAniso3D (hc₂_cd.of_le (by norm_num)) (hb₂_cd.of_le (by norm_num))) z]
    rfl
  have hΔS_cd2 : ∀ i j : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => ΔS z i j) := fun i j =>
    contDiff_saintVenantSol3D (m := 2)
      (fun r s2 => contDiff_vtiAniso3D
        (hcd6 : ContDiff ℝ ((2 + 4 : ℕ) : ℕ∞) cd)
        (hbd6 : ContDiff ℝ ((2 + 4 : ℕ) : ℕ∞) bd) r s2) i j
  have hΔS_supp : ∀ (i j : Fin 3) (z : R3), R_0 < ‖z‖ → ΔS z i j = 0 := fun i j z hz => by
    have h0 := saintVenantSol3D_eq_zero_of_outside
      (fun _ hw => vtiAniso3D_eq_zero_of_outside hcd_supp hbd_supp hw) hz
    change (saintVenantSol3D (vtiAniso3D cd bd) z) i j = 0
    rw [h0]; rfl
  have hΔS_entry_L2 : ∀ i j : Fin 3,
      ∫ z : R3, (ΔS z i j) ^ 2 ≤ C_SV / s ^ 2 := fun i j => by
    have heq : (∫ z : R3, (ΔS z i j) ^ 2) =
        ∫ z : R3, (saintVenantSol3D (vtiAniso3D c₁ b₁) z i j -
          saintVenantSol3D (vtiAniso3D c₂ b₂) z i j) ^ 2 :=
      integral_congr_ae (Eventually.of_forall fun z => by dsimp only; rw [hΔS_eq z i j])
    rw [heq]
    have hle1 : ∫ z : R3, (saintVenantSol3D (vtiAniso3D c₁ b₁) z i j -
          saintVenantSol3D (vtiAniso3D c₂ b₂) z i j) ^ 2 ≤
        ∑ j' : Fin 3, ∫ z : R3, (saintVenantSol3D (vtiAniso3D c₁ b₁) z i j' -
          saintVenantSol3D (vtiAniso3D c₂ b₂) z i j') ^ 2 :=
      Finset.single_le_sum
        (f := fun j' : Fin 3 => ∫ z : R3, (saintVenantSol3D (vtiAniso3D c₁ b₁) z i j' -
          saintVenantSol3D (vtiAniso3D c₂ b₂) z i j') ^ 2)
        (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)
    have hle2 : ∑ j' : Fin 3, ∫ z : R3, (saintVenantSol3D (vtiAniso3D c₁ b₁) z i j' -
          saintVenantSol3D (vtiAniso3D c₂ b₂) z i j') ^ 2 ≤
        ∑ i' : Fin 3, ∑ j' : Fin 3, ∫ z : R3, (saintVenantSol3D (vtiAniso3D c₁ b₁) z i' j' -
          saintVenantSol3D (vtiAniso3D c₂ b₂) z i' j') ^ 2 :=
      Finset.single_le_sum
        (f := fun i' : Fin 3 => ∑ j' : Fin 3,
          ∫ z : R3, (saintVenantSol3D (vtiAniso3D c₁ b₁) z i' j' -
            saintVenantSol3D (vtiAniso3D c₂ b₂) z i' j') ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
        (Finset.mem_univ i)
    exact (hle1.trans hle2).trans hSV_L2
  -- Bound second derivatives |dR3 k (dR3 k (ΔS · i j)) z| ≤ 2 * M_SV2:
  have hΔS_d2 : ∀ (i j k : Fin 3) (z : R3),
      |dR3 k (dR3 k (fun y => ΔS y i j)) z| ≤ 2 * M_SV2 := fun i j k z => by
    have hSV1_c2 := contDiff_saintVenantSol3D (m := 2)
      (fun r s2 => contDiff_vtiAniso3D (hc₁_cd : ContDiff ℝ ((2 + 4 : ℕ) : ℕ∞) _)
        (hb₁_cd : ContDiff ℝ ((2 + 4 : ℕ) : ℕ∞) _) r s2) i j
    have hSV2_c2 := contDiff_saintVenantSol3D (m := 2)
      (fun r s2 => contDiff_vtiAniso3D (hc₂_cd : ContDiff ℝ ((2 + 4 : ℕ) : ℕ∞) _)
        (hb₂_cd : ContDiff ℝ ((2 + 4 : ℕ) : ℕ∞) _) r s2) i j
    have hfn : (fun y => ΔS y i j) =
        fun y => saintVenantSol3D (vtiAniso3D c₁ b₁) y i j -
          saintVenantSol3D (vtiAniso3D c₂ b₂) y i j :=
      funext fun y => hΔS_eq y i j
    have hd1 : dR3 k (fun y => ΔS y i j) =
        fun y => dR3 k (fun w => saintVenantSol3D (vtiAniso3D c₁ b₁) w i j) y -
          dR3 k (fun w => saintVenantSol3D (vtiAniso3D c₂ b₂) w i j) y :=
      funext fun y => by
        rw [hfn]
        exact dR3_sub_apply (hSV1_c2.differentiable (by norm_num))
          (hSV2_c2.differentiable (by norm_num)) k y
    have hd1_1 : ContDiff ℝ (1 : ℕ∞)
        (dR3 k (fun w => saintVenantSol3D (vtiAniso3D c₁ b₁) w i j)) :=
      contDiff_nat_dR3 (m := 1) k (hSV1_c2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)
    have hd1_2 : ContDiff ℝ (1 : ℕ∞)
        (dR3 k (fun w => saintVenantSol3D (vtiAniso3D c₂ b₂) w i j)) :=
      contDiff_nat_dR3 (m := 1) k (hSV2_c2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)
    rw [hd1, dR3_sub_apply (hd1_1.differentiable one_ne_zero)
      (hd1_2.differentiable one_ne_zero) k z]
    linarith [abs_sub (dR3 k (dR3 k (fun w => saintVenantSol3D (vtiAniso3D c₁ b₁) w i j)) z)
      (dR3 k (dR3 k (fun w => saintVenantSol3D (vtiAniso3D c₂ b₂) w i j)) z),
      hSV₁_d2 z i j k, hSV₂_d2 z i j k]
  -- Gradient L² bound on ΔS_{ij} at weight r := s:
  have hΔS_grad_L2 : ∀ (i j k : Fin 3),
      ∫ z : R3, (dR3 k (fun y => ΔS y i j) z) ^ 2 ≤
        ((1 / 2 : ℝ) * C_SV + 54 * R_0 ^ 3 * M_SV2 ^ 2) / s := fun i j k => by
    have hg := grad_dR3_L2_le_weighted_L2_H2_3D hR0_pos (by positivity) hs_pos k
      (hΔS_cd2 i j) (hΔS_supp i j) (hΔS_d2 i j k)
    calc ∫ z : R3, (dR3 k (fun y => ΔS y i j) z) ^ 2
        ≤ (s / 2) * (∫ z : R3, (ΔS z i j) ^ 2) +
            (27 * R_0 ^ 3 * (2 * M_SV2) ^ 2) / (2 * s) := hg
      _ ≤ (s / 2) * (C_SV / s ^ 2) + (27 * R_0 ^ 3 * (2 * M_SV2) ^ 2) / (2 * s) :=
          add_le_add (mul_le_mul_of_nonneg_left (hΔS_entry_L2 i j) (by positivity)) le_rfl
      _ = ((1 / 2 : ℝ) * C_SV + 54 * R_0 ^ 3 * M_SV2 ^ 2) / s := by
          field_simp [hs_pos.ne']; ring
  -- Apply 5th-order horizontal Saint-Venant decoupling to (cd, bd):
  have hd0_bih_L2 : ∫ z : R3, (dR3 0 (lapAnisoScalar3D (lapAnisoScalar3D cd)) z) ^ 2 ≤
      C_dec / s := by
    have hint_g : ∀ (i j k : Fin 3),
        Integrable (fun z : R3 => (dR3 k (fun y => ΔS y i j) z) ^ 2) volume := fun i j k => by
      have hc : Continuous (dR3 k (fun y => ΔS y i j)) :=
        (contDiff_nat_dR3 (m := 0) k
          (((hΔS_cd2 i j).of_le (by norm_num)) : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) _)).continuous
      have hcs : HasCompactSupport (fun z : R3 => (dR3 k (fun y => ΔS y i j) z) ^ 2) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
          fun z hz => by
            rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
            exact hz (by simp [dR3_eq_zero_of_outside (hΔS_supp i j) k (not_le.mp hgt)])
      exact (hc.pow 2).integrable_of_hasCompactSupport hcs
    have hbih0_int : Integrable
        (fun z : R3 => (dR3 0 (lapAnisoScalar3D (lapAnisoScalar3D cd)) z) ^ 2) volume := by
      have hc : Continuous (dR3 0 (lapAnisoScalar3D (lapAnisoScalar3D cd))) :=
        (contDiff_nat_dR3 (m := 0) 0
          (contDiff_lapAnisoScalar3D (m := 1)
            (contDiff_lapAnisoScalar3D (m := 3)
              (hcd5 : ContDiff ℝ ((3 + 2 : ℕ) : ℕ∞) cd)))).continuous
      have hcs : HasCompactSupport
          (fun z : R3 => (dR3 0 (lapAnisoScalar3D (lapAnisoScalar3D cd)) z) ^ 2) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
          fun z hz => by
            rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
            have hs1 : ∀ w : R3, R_0 < ‖w‖ → lapAnisoScalar3D cd w = 0 :=
              fun _ hw => lapAnisoScalar3D_eq_zero_of_outside hcd_supp hw
            have hs2 : ∀ w : R3, R_0 < ‖w‖ → lapAnisoScalar3D (lapAnisoScalar3D cd) w = 0 :=
              fun _ hw => lapAnisoScalar3D_eq_zero_of_outside hs1 hw
            exact hz (by simp [dR3_eq_zero_of_outside hs2 0 (not_le.mp hgt)])
      exact (hc.pow 2).integrable_of_hasCompactSupport hcs
    have hmono := integral_mono_ae hbih0_int
      (((hint_g 1 1 0).const_mul 2).add ((hint_g 0 1 1).const_mul 2))
      (Eventually.of_forall fun z => by
        dsimp only [Pi.add_apply]
        have hdec : dR3 0 (fun y => ΔS y 1 1) z - dR3 1 (fun y => ΔS y 0 1) z =
            dR3 0 (lapAnisoScalar3D (lapAnisoScalar3D cd)) z :=
          (vti_saintVenant_horiz_decoupling_3D hcd5 hbd5 z).1
        rw [← hdec]
        nlinarith only [sq_nonneg (dR3 0 (fun y => ΔS y 1 1) z + dR3 1 (fun y => ΔS y 0 1) z)])
    change ∫ z : R3, (dR3 0 (lapAnisoScalar3D (lapAnisoScalar3D cd)) z) ^ 2 ≤
      ∫ z : R3,
        (2 * (dR3 0 (fun y => ΔS y 1 1) z) ^ 2 + 2 * (dR3 1 (fun y => ΔS y 0 1) z) ^ 2) at hmono
    rw [integral_add ((hint_g 1 1 0).const_mul 2) ((hint_g 0 1 1).const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
    calc ∫ z : R3, (dR3 0 (lapAnisoScalar3D (lapAnisoScalar3D cd)) z) ^ 2
        ≤ 2 * (∫ z : R3, (dR3 0 (fun y => ΔS y 1 1) z) ^ 2) +
            2 * (∫ z : R3, (dR3 1 (fun y => ΔS y 0 1) z) ^ 2) := hmono
      _ ≤ 2 * (((1 / 2 : ℝ) * C_SV + 54 * R_0 ^ 3 * M_SV2 ^ 2) / s) +
            2 * (((1 / 2 : ℝ) * C_SV + 54 * R_0 ^ 3 * M_SV2 ^ 2) / s) :=
          add_le_add (mul_le_mul_of_nonneg_left (hΔS_grad_L2 1 1 0) (by norm_num))
            (mul_le_mul_of_nonneg_left (hΔS_grad_L2 0 1 1) (by norm_num))
      _ = C_dec / s := by dsimp only [C_dec]; ring
  -- Deduce ∫ (Δ² cd)² ≤ (9 * R_0²) * (C_dec / s) and ∫ cd² ≤ (59049 * R_0¹⁰ * C_dec) / s:
  have hbih_cd1 : ContDiff ℝ (1 : ℕ∞) (lapAnisoScalar3D (lapAnisoScalar3D cd)) :=
    contDiff_lapAnisoScalar3D (m := 1)
      (contDiff_lapAnisoScalar3D (m := 3) (hcd5 : ContDiff ℝ ((3 + 2 : ℕ) : ℕ∞) cd))
  have hbih_supp : ∀ z : R3, R_0 < ‖z‖ → lapAnisoScalar3D (lapAnisoScalar3D cd) z = 0 :=
    fun _ hz => lapAnisoScalar3D_eq_zero_of_outside
      (fun _ hw => lapAnisoScalar3D_eq_zero_of_outside hcd_supp hw) hz
  have hbih_L2 : ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D cd) z) ^ 2 ≤
      (9 * R_0 ^ 2) * (C_dec / s) :=
    (poincare_axis0_L2_3D hR0_pos hbih_cd1 hbih_supp).trans
      (mul_le_mul_of_nonneg_left hd0_bih_L2 (by positivity))
  have hc_bound : ∫ z : R3, (c₁ z - c₂ z) ^ 2 ≤ (59049 * R_0 ^ 10 * C_dec) / s := by
    calc ∫ z : R3, (c₁ z - c₂ z) ^ 2
        ≤ 6561 * R_0 ^ 8 * ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D cd) z) ^ 2 :=
          biharmonic_coercivity_L2_3D hR0_pos (hcd5.of_le (by norm_num)) hcd_supp
      _ ≤ 6561 * R_0 ^ 8 * ((9 * R_0 ^ 2) * (C_dec / s)) :=
          mul_le_mul_of_nonneg_left hbih_L2 (by positivity)
      _ = (59049 * R_0 ^ 10 * C_dec) / s := by ring
  -- Now deduce ∫ (Δ_H² bd)² and ∫ (b₁ - b₂)² from ΔS_{22} = Δ (Δ_H cd) + Δ_H² bd:
  have hH2_bd_L2 : ∫ z : R3, (horizLap3D (horizLap3D bd) z) ^ 2 ≤
      (2 * C_SV) / s ^ 2 + (18 * R_0 ^ 2 * C_dec) / s := by
    have hH2_int : Integrable (fun z : R3 => (horizLap3D (horizLap3D bd) z) ^ 2) volume := by
      have hc : Continuous (horizLap3D (horizLap3D bd)) :=
        (contDiff_horizLap3D (m := 0)
          (contDiff_horizLap3D (m := 2)
            ((hbd5.of_le (by norm_num)) : ContDiff ℝ ((2 + 2 : ℕ) : ℕ∞) bd))).continuous
      have hcs : HasCompactSupport (fun z : R3 => (horizLap3D (horizLap3D bd) z) ^ 2) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
          fun z hz => by
            rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
            exact hz (by simp [horizLap3D_eq_zero_of_outside
              (fun _ hw => horizLap3D_eq_zero_of_outside hbd_supp hw) (not_le.mp hgt)])
      exact (hc.pow 2).integrable_of_hasCompactSupport hcs
    have hS22_int : Integrable (fun z : R3 => (ΔS z 2 2) ^ 2) volume := by
      have hcs : HasCompactSupport (fun z : R3 => (ΔS z 2 2) ^ 2) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
          fun z hz => by
            rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
            exact hz (by simp [hΔS_supp 2 2 z (not_le.mp hgt)])
      exact (((hΔS_cd2 2 2).continuous).pow 2).integrable_of_hasCompactSupport hcs
    have hlapH_int : Integrable
        (fun z : R3 => (lapAnisoScalar3D (horizLap3D cd) z) ^ 2) volume := by
      have hc : Continuous (lapAnisoScalar3D (horizLap3D cd)) :=
        (contDiff_lapAnisoScalar3D (m := 0)
          (contDiff_horizLap3D (m := 2)
            ((hcd5.of_le (by norm_num)) : ContDiff ℝ ((2 + 2 : ℕ) : ℕ∞) cd))).continuous
      have hcs : HasCompactSupport
          (fun z : R3 => (lapAnisoScalar3D (horizLap3D cd) z) ^ 2) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
          fun z hz => by
            rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
            exact hz (by simp [lapAnisoScalar3D_eq_zero_of_outside
              (fun _ hw => horizLap3D_eq_zero_of_outside hcd_supp hw) (not_le.mp hgt)])
      exact (hc.pow 2).integrable_of_hasCompactSupport hcs
    have hmono := integral_mono_ae hH2_int
      ((hS22_int.const_mul 2).add (hlapH_int.const_mul 2))
      (Eventually.of_forall fun z => by
        dsimp only [Pi.add_apply]
        have hdec2 := (vti_saintVenant_horiz_decoupling_3D hcd5 hbd5 z).2
        have hsub : horizLap3D (horizLap3D bd) z =
            ΔS z 2 2 - lapAnisoScalar3D (horizLap3D cd) z := by
          dsimp only [ΔS]; linarith [hdec2]
        rw [hsub]
        nlinarith only [sq_nonneg (ΔS z 2 2 + lapAnisoScalar3D (horizLap3D cd) z)])
    change ∫ z : R3, (horizLap3D (horizLap3D bd) z) ^ 2 ≤
      ∫ z : R3, (2 * (ΔS z 2 2) ^ 2 + 2 * (lapAnisoScalar3D (horizLap3D cd) z) ^ 2) at hmono
    rw [integral_add (hS22_int.const_mul 2) (hlapH_int.const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
    have hlapH_le := (lap_horizLap_L2_le_biharmonic_L2_3D hR0_pos hcd5 hcd_supp).trans hbih_L2
    calc ∫ z : R3, (horizLap3D (horizLap3D bd) z) ^ 2
        ≤ 2 * (∫ z : R3, (ΔS z 2 2) ^ 2) +
            2 * (∫ z : R3, (lapAnisoScalar3D (horizLap3D cd) z) ^ 2) := hmono
      _ ≤ 2 * (C_SV / s ^ 2) + 2 * ((9 * R_0 ^ 2) * (C_dec / s)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hΔS_entry_L2 2 2) (by norm_num))
            (mul_le_mul_of_nonneg_left hlapH_le (by norm_num))
      _ = (2 * C_SV) / s ^ 2 + (18 * R_0 ^ 2 * C_dec) / s := by ring
  have hb_bound : ∫ z : R3, (b₁ z - b₂ z) ^ 2 ≤
      6561 * R_0 ^ 8 * ((2 * C_SV) / s ^ 2 + (18 * R_0 ^ 2 * C_dec) / s) :=
    (horiz_biharmonic_coercivity_L2_3D hR0_pos hbd5 hbd_supp).trans
      (mul_le_mul_of_nonneg_left hH2_bd_L2 (by positivity))
  exact ⟨hdisj, hc_bound, hb_bound⟩

/-- **Exact Zero-Gauge 2-Parameter VTI Pointwise Uniqueness (`c₁ = c₂ ∧ b₁ = b₂`):**
If two `C⁵` Vertically Transversely Isotropic perturbations `vtiAniso3D c₁ b₁` and
`vtiAniso3D c₂ b₂` supported in `closedBall 0 R_0` (`0 < R_0`) have equal `rayTransform2` along
any arbitrarily small open direction cap `‖θ - θ₀‖ < η_dir` (`0 < η_dir`), then
**`c₁ z = c₂ z` AND `b₁ z = b₂ z` at every point `z ∈ ℝ³`** (zero diffeomorphism gauge quotient)! -/
theorem vti_disjoint_patch_exact_uniqueness_3D
    {R_0 η_dir : ℝ} (hR0_pos : 0 < R_0) (hη_dir_pos : 0 < η_dir)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {c₁ b₁ c₂ b₂ : R3 → ℝ}
    (hc₁_cd : ContDiff ℝ (5 : ℕ∞) c₁) (hb₁_cd : ContDiff ℝ (5 : ℕ∞) b₁)
    (hc₂_cd : ContDiff ℝ (5 : ℕ∞) c₂) (hb₂_cd : ContDiff ℝ (5 : ℕ∞) b₂)
    (hsupp_c₁ : ∀ z : R3, R_0 < ‖z‖ → c₁ z = 0)
    (hsupp_b₁ : ∀ z : R3, R_0 < ‖z‖ → b₁ z = 0)
    (hsupp_c₂ : ∀ z : R3, R_0 < ‖z‖ → c₂ z = 0)
    (hsupp_b₂ : ∀ z : R3, R_0 < ‖z‖ → b₂ z = 0)
    (hcap_eq : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      rayTransform2 (realAnisoToSymTensor2 (vtiAniso3D c₁ b₁)) x θ =
        rayTransform2 (realAnisoToSymTensor2 (vtiAniso3D c₂ b₂)) x θ) :
    (∀ z : R3, c₁ z = c₂ z) ∧ (∀ z : R3, b₁ z = b₂ z) := by
  obtain ⟨hSV_eq, -⟩ := ungauged_disjoint_patch_rayTransform2_quotient_uniqueness_3D
    hR0_pos hη_dir_pos hθ₀
    (contDiff_vtiAniso3D hc₁_cd hb₁_cd) (contDiff_vtiAniso3D hc₂_cd hb₂_cd)
    (vtiAniso3D_isSymm c₁ b₁) (vtiAniso3D_isSymm c₂ b₂)
    (fun _ hz => vtiAniso3D_eq_zero_of_outside hsupp_c₁ hsupp_b₁ hz)
    (fun _ hz => vtiAniso3D_eq_zero_of_outside hsupp_c₂ hsupp_b₂ hz)
    hcap_eq
  let cd : R3 → ℝ := fun z => c₁ z - c₂ z
  let bd : R3 → ℝ := fun z => b₁ z - b₂ z
  have hcd5 : ContDiff ℝ (5 : ℕ∞) cd := hc₁_cd.sub hc₂_cd
  have hbd5 : ContDiff ℝ (5 : ℕ∞) bd := hb₁_cd.sub hb₂_cd
  have hcd_supp : ∀ z : R3, R_0 < ‖z‖ → cd z = 0 :=
    fun z hz => by simp [cd, hsupp_c₁ z hz, hsupp_c₂ z hz]
  have hbd_supp : ∀ z : R3, R_0 < ‖z‖ → bd z = 0 :=
    fun z hz => by simp [bd, hsupp_b₁ z hz, hsupp_b₂ z hz]
  have hSV_diff0 : ∀ z : R3, saintVenantSol3D (vtiAniso3D cd bd) z = 0 := fun z => by
    have hvti : vtiAniso3D cd bd = fun y => vtiAniso3D c₁ b₁ y - vtiAniso3D c₂ b₂ y :=
      funext fun y => vtiAniso3D_sub c₁ b₁ c₂ b₂ y
    rw [hvti,
      saintVenantSol3D_sub
        (contDiff_vtiAniso3D (hc₁_cd.of_le (by norm_num)) (hb₁_cd.of_le (by norm_num)))
        (contDiff_vtiAniso3D (hc₂_cd.of_le (by norm_num)) (hb₂_cd.of_le (by norm_num))) z,
      hSV_eq z, sub_self]
  -- 1. Deduce cd = 0 pointwise:
  have hd0_bih0 : ∀ z : R3, dR3 0 (lapAnisoScalar3D (lapAnisoScalar3D cd)) z = 0 := fun z => by
    have hdec1 := (vti_saintVenant_horiz_decoupling_3D hcd5 hbd5 z).1
    have hfn11 : (fun y => saintVenantSol3D (vtiAniso3D cd bd) y 1 1) = fun _ => 0 :=
      funext fun y => by rw [hSV_diff0 y]; rfl
    have hfn01 : (fun y => saintVenantSol3D (vtiAniso3D cd bd) y 0 1) = fun _ => 0 :=
      funext fun y => by rw [hSV_diff0 y]; rfl
    rw [hfn11, hfn01] at hdec1
    have hd0_0 : dR3 0 (fun _ : R3 => (0 : ℝ)) z = 0 := by unfold dR3; simp
    have hd1_0 : dR3 1 (fun _ : R3 => (0 : ℝ)) z = 0 := by unfold dR3; simp
    linarith [hdec1, hd0_0, hd1_0]
  have hbih_cd1 : ContDiff ℝ (1 : ℕ∞) (lapAnisoScalar3D (lapAnisoScalar3D cd)) :=
    contDiff_lapAnisoScalar3D (m := 1)
      (contDiff_lapAnisoScalar3D (m := 3) (hcd5 : ContDiff ℝ ((3 + 2 : ℕ) : ℕ∞) cd))
  have hbih_supp : ∀ z : R3, R_0 < ‖z‖ → lapAnisoScalar3D (lapAnisoScalar3D cd) z = 0 :=
    fun _ hz => lapAnisoScalar3D_eq_zero_of_outside
      (fun _ hw => lapAnisoScalar3D_eq_zero_of_outside hcd_supp hw) hz
  have hcd_L2_le0 : ∫ z : R3, (cd z) ^ 2 ≤ 0 := by
    have hp := poincare_axis0_L2_3D hR0_pos hbih_cd1 hbih_supp
    simp_rw [hd0_bih0, zero_pow two_ne_zero, integral_zero, mul_zero] at hp
    have hb := biharmonic_coercivity_L2_3D hR0_pos (hcd5.of_le (by norm_num)) hcd_supp
    exact hb.trans (by nlinarith only [hp, show 0 ≤ 6561 * R_0 ^ 8 by positivity])
  have hzero_pt : ∀ {u : R3 → ℝ}, Continuous u → (∀ z : R3, R_0 < ‖z‖ → u z = 0) →
      (∫ z : R3, (u z) ^ 2 ≤ 0) → ∀ z : R3, u z = 0 := fun {u} hu_c hu_s hu_le z => by
    have hu0 : ∫ y : R3, (u y) ^ 2 = 0 :=
      le_antisymm hu_le (integral_nonneg fun _ => sq_nonneg _)
    have hcs : HasCompactSupport (fun y : R3 => (u y) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun y hy => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          exact hy (by simp [hu_s y (not_le.mp hgt)])
    have hint : Integrable (fun y : R3 => (u y) ^ 2) volume :=
      (hu_c.pow 2).integrable_of_hasCompactSupport hcs
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _) hint).mp hu0
    have hpt := (hu_c.pow 2).ae_eq_iff_eq volume continuous_const |>.mp hae
    exact sq_eq_zero_iff.mp (congrFun hpt z)
  have hcd_zero : ∀ z : R3, cd z = 0 := hzero_pt hcd5.continuous hcd_supp hcd_L2_le0
  -- 2. Deduce bd = 0 pointwise from S_{22} = Δ (Δ_H cd) + Δ_H² bd = 0:
  have hH2_bd0 : ∀ z : R3, horizLap3D (horizLap3D bd) z = 0 := fun z => by
    have hdec2 := (vti_saintVenant_horiz_decoupling_3D hcd5 hbd5 z).2
    have hS22_0 : saintVenantSol3D (vtiAniso3D cd bd) z 2 2 = 0 := by rw [hSV_diff0 z]; rfl
    have hcd_fn : cd = fun _ => 0 := funext hcd_zero
    have hlapH0 : lapAnisoScalar3D (horizLap3D cd) z = 0 := by
      rw [hcd_fn]
      have hH0 : horizLap3D (fun _ : R3 => (0 : ℝ)) = fun _ => 0 := by
        funext y; unfold horizLap3D dR3; simp
      rw [hH0]; unfold lapAnisoScalar3D dR3; simp
    linarith [hdec2, hS22_0, hlapH0]
  have hbd_L2_le0 : ∫ z : R3, (bd z) ^ 2 ≤ 0 := by
    have hb := horiz_biharmonic_coercivity_L2_3D hR0_pos hbd5 hbd_supp
    simp_rw [hH2_bd0, zero_pow two_ne_zero, integral_zero, mul_zero] at hb
    exact hb
  have hbd_zero : ∀ z : R3, bd z = 0 := hzero_pt hbd5.continuous hbd_supp hbd_L2_le0
  exact ⟨fun z => sub_eq_zero.mp (hcd_zero z), fun z => sub_eq_zero.mp (hbd_zero z)⟩

/-! ## Section 3: Non-Vacuous `C^∞_c(B(0, R_0))` 2-Parameter VTI Seismic Witness -/

/-- **Non-Vacuous `C^∞_c(B(0, R_0))` 2-Parameter VTI Seismic Witness:**
For every core radius `0 < R_0`, domain radius `3 * R_0 ≤ R_Ω`, and near-flat threshold
`0 < ε ≤ 1 / 4`, there exist `C^∞_c(B(0, R_0))` VTI parameters `c_wit, b_wit` and bounds
`L_c, L_b, M_SV0, M_SV1, M_SV2 ≥ 0` satisfying **all** hypotheses of
`vti_disjoint_patch_simultaneous_log_stability_3D`, with `c_wit 0 ≠ 0`, `b_wit 0 ≠ 0`,
genuinely non-conformal anisotropy `vtiAniso3D c_wit b_wit 0 2 2 ≠ vtiAniso3D c_wit b_wit 0 0 0`,
and `saintVenantSol3D (vtiAniso3D c_wit b_wit) 0 ≠ 0`! -/
theorem concrete_vti_two_param_witness_3D
    {R_0 R_Ω ε : ℝ} (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) :
    ∃ (c_wit b_wit : R3 → ℝ) (L_c L_b M_SV0 M_SV1 M_SV2 : ℝ),
      0 ≤ L_c ∧ 0 ≤ L_b ∧
      (R_Ω * (L_c + L_b)) * ε ≤ 1 / 2 ∧
      0 ≤ M_SV0 ∧ 0 ≤ M_SV1 ∧ 0 ≤ M_SV2 ∧
      (∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) c_wit ∧ ContDiff ℝ ((m : ℕ) : ℕ∞) b_wit) ∧
      (∀ z : R3, R_0 < ‖z‖ → c_wit z = 0 ∧ b_wit z = 0) ∧
      c_wit 0 ≠ 0 ∧ b_wit 0 ≠ 0 ∧
      vtiAniso3D c_wit b_wit 0 2 2 ≠ vtiAniso3D c_wit b_wit 0 0 0 ∧
      saintVenantSol3D (vtiAniso3D c_wit b_wit) 0 ≠ 0 ∧
      (∀ z : R3, |c_wit z| ≤ ε / 2 ∧ |b_wit z| ≤ ε / 2) ∧
      (∀ z w : R3, |fderiv ℝ c_wit z w| ≤ (L_c * ε) * ‖w‖ ∧
        |fderiv ℝ b_wit z w| ≤ (L_b * ε) * ‖w‖) ∧
      (∀ (z : R3) (i j : Fin 3),
        |saintVenantSol3D (vtiAniso3D c_wit b_wit) z i j| ≤ M_SV0) ∧
      (∀ (z : R3) (i j k : Fin 3),
        |dR3 k (fun y => saintVenantSol3D (vtiAniso3D c_wit b_wit) y i j) z| ≤ M_SV1 ∧
        |dR3 k (dR3 k (fun y => saintVenantSol3D (vtiAniso3D c_wit b_wit) y i j)) z| ≤ M_SV2) := by
  set ε_h : ℝ := ε / 4
  have hεh_pos : 0 < ε_h := by dsimp only [ε_h]; positivity
  have hεh_le : ε_h ≤ 1 / 4 := by dsimp only [ε_h]; linarith
  obtain ⟨c₀, Lg0, _, _, hLg0_nn, hLg0_bd, _, _,
      hc₀_cd, hc₀_supp, hc₀_ne, hSV_tr_ne, hc₀_bd, hc₀_lip, _, _⟩ :=
    concrete_conformal_wave_speed_witness_3D hR0_pos hR0_core hεh_pos hεh_le
  -- Choose B₀ := airyCutoff3D (R_0 / 2), which equals 1 on B(0, R_0 / 8) so ALL derivatives of
  -- b_wit := κ_b * B₀ vanish at 0 (`D_SV(b_wit e₂⊗e₂)(0) = 0`), while `b_wit(0) = κ_b ≠ 0`!
  let B₀ : R3 → ℝ := airyCutoff3D (R_0 / 2)
  have hB₀_cd : ∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) B₀ := fun m => by
    have hproj : ∀ k : Fin 3, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z : R3 => z k) := fun k =>
      (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff
    unfold B₀ airyCutoff3D
    exact Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub
        (contDiff_finsetSum3D Finset.univ fun k _ => (hproj k).pow 2)).div_const _)
  have hB₀_zero : ∀ z : R3, R_0 / 2 ≤ ‖z‖ → B₀ z = 0 := fun z hz => by
    unfold B₀ airyCutoff3D
    apply Real.smoothTransition.zero_of_nonpos
    rw [← norm_sq_R3_eq_sum, div_nonpos_iff]
    right; refine ⟨?_, by positivity⟩
    have hgt : 3 * (R_0 / 2) / 4 < ‖z‖ := by linarith
    have hsq := pow_lt_pow_left₀ hgt (by positivity) two_ne_zero
    linarith
  have hB₀_one : ∀ z : R3, ‖z‖ < R_0 / 8 → B₀ z = 1 := fun z hz => by
    unfold B₀ airyCutoff3D
    apply Real.smoothTransition.one_of_one_le
    rw [← norm_sq_R3_eq_sum, one_le_div (by positivity)]
    have hsq := pow_le_pow_left₀ (norm_nonneg z) hz.le 2
    nlinarith only [hR0_pos, hsq]
  have hB₀_0 : B₀ 0 = 1 := hB₀_one 0 (by rw [norm_zero]; positivity)
  have hB₀_le1 : ∀ z : R3, |B₀ z| ≤ 1 := fun z => by
    unfold B₀ airyCutoff3D
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  obtain ⟨mb1, hmb1⟩ := (isCompact_closedBall (0 : R3) R_0).exists_bound_of_continuousOn
    ((hB₀_cd 1).continuous_fderiv one_ne_zero).norm.continuousOn
  set BB1 : ℝ := max mb1 0 + 1
  have hBB1_pos : 0 < BB1 := by dsimp only [BB1]; positivity
  have hB₀_fd_le : ∀ z : R3, ‖fderiv ℝ B₀ z‖ ≤ BB1 := fun z => by
    by_cases hz : ‖z‖ ≤ R_0
    · have h1 := hmb1 z (by rwa [Metric.mem_closedBall, dist_zero_right])
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      dsimp only [BB1]; linarith [h1, le_max_left mb1 0]
    · let Uo : Set R3 := {w : R3 | R_0 / 2 < ‖w‖}
      have hUo : IsOpen Uo := isOpen_lt continuous_const continuous_norm
      have hzUo : z ∈ Uo := by change R_0 / 2 < ‖z‖; linarith [not_le.mp hz]
      have hev : B₀ =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) :=
        Filter.eventually_of_mem (hUo.mem_nhds hzUo) fun w hw => hB₀_zero w (le_of_lt hw)
      rw [hev.fderiv_eq]; simp [hBB1_pos.le]
  have hRΩ_pos : 0 < R_Ω := by linarith
  set κ_b : ℝ := min (ε / 4) (1 / (8 * (R_Ω + 1) * BB1))
  have hκb_pos : 0 < κ_b := lt_min (by positivity) (by positivity)
  let c_wit : R3 → ℝ := fun z => (1 / 2 : ℝ) * c₀ z
  let b_wit : R3 → ℝ := fun z => κ_b * B₀ z
  set L_c : ℝ := ((1 / 2 : ℝ) * (Lg0 * ε_h)) / ε
  set L_b : ℝ := (κ_b * BB1) / ε
  have hLc_ε : L_c * ε = (1 / 2 : ℝ) * (Lg0 * ε_h) := div_mul_cancel₀ _ hε_pos.ne'
  have hLb_ε : L_b * ε = κ_b * BB1 := div_mul_cancel₀ _ hε_pos.ne'
  -- Show saintVenantSol3D (uniaxialAxis2Aniso3D b_wit) 0 = 0 because b_wit ≡ κ_b on B(0, R_0 / 8):
  have hSV_bwit_0 : saintVenantSol3D (uniaxialAxis2Aniso3D b_wit) 0 = 0 := by
    let U8 : Set R3 := Metric.ball (0 : R3) (R_0 / 8)
    have hU8 : IsOpen U8 := Metric.isOpen_ball
    have hb_const : ∀ w ∈ U8, b_wit w = κ_b := fun w hw => by
      have hnw : ‖w‖ < R_0 / 8 := by simpa [U8, Metric.mem_ball, dist_zero_right] using hw
      dsimp only [b_wit]; rw [hB₀_one w hnw, mul_one]
    have hd_zero_on : ∀ {g : R3 → ℝ} {c_val : ℝ}, (∀ w ∈ U8, g w = c_val) →
        ∀ (k : Fin 3), ∀ w ∈ U8, dR3 k g w = 0 := fun {g c_val} hg k w hw => by
      have hev : g =ᶠ[𝓝 w] (fun _ => c_val) :=
        Filter.eventually_of_mem (hU8.mem_nhds hw) hg
      unfold dR3; rw [hev.fderiv_eq]; simp
    have hd1 : ∀ (k : Fin 3), ∀ w ∈ U8, dR3 k b_wit w = 0 := hd_zero_on hb_const
    have hd2 : ∀ (k₁ k₂ : Fin 3), ∀ w ∈ U8, dR3 k₁ (dR3 k₂ b_wit) w = 0 :=
      fun k₁ k₂ => hd_zero_on (hd1 k₂) k₁
    have h0U8 : (0 : R3) ∈ U8 := Metric.mem_ball_self (by positivity)
    have hlap_b_U8 : ∀ w ∈ U8, lapAnisoScalar3D b_wit w = 0 := fun w hw => by
      unfold lapAnisoScalar3D; simp [hd2 _ _ w hw]
    have hlap2_b_0 : lapAnisoScalar3D (lapAnisoScalar3D b_wit) 0 = 0 := by
      unfold lapAnisoScalar3D
      refine Finset.sum_eq_zero fun k _ => ?_
      exact hd_zero_on (fun w hw => hd_zero_on hlap_b_U8 k w hw) k 0 h0U8
    have hdiv_U8 : ∀ (r : Fin 3), ∀ w ∈ U8,
        divAniso3D (uniaxialAxis2Aniso3D b_wit) w r = 0 := fun r w hw => by
      rw [divAniso3D_uniaxialAxis2Aniso3D]; split_ifs with hr
      · exact hd1 2 w hw
      · rfl
    have hlap_div_U8 : ∀ (r : Fin 3), ∀ w ∈ U8,
        lapAnisoScalar3D (fun y => divAniso3D (uniaxialAxis2Aniso3D b_wit) y r) w = 0 :=
      fun r w hw => by
        unfold lapAnisoScalar3D
        refine Finset.sum_eq_zero fun k _ => ?_
        exact hd_zero_on (fun y hy => hd_zero_on (hdiv_U8 r) k y hy) k w hw
    have hdd_U8 : ∀ w ∈ U8, doubleDivAniso3D (uniaxialAxis2Aniso3D b_wit) w = 0 := fun w hw => by
      rw [doubleDivAniso3D_uniaxialAxis2Aniso3D]; exact hd2 2 2 w hw
    ext i j
    change saintVenantSol3D (uniaxialAxis2Aniso3D b_wit) 0 i j = 0
    unfold saintVenantSol3D
    have hT1 : lapAnisoScalar3D (lapAnisoScalar3D
        (fun y => uniaxialAxis2Aniso3D b_wit y i j)) 0 = 0 := by
      by_cases h2 : i = 2 ∧ j = 2
      · have hfn : (fun y => uniaxialAxis2Aniso3D b_wit y i j) = b_wit :=
          funext fun y => by simp [uniaxialAxis2Aniso3D, h2]
        rw [hfn]; exact hlap2_b_0
      · have hfn : (fun y => uniaxialAxis2Aniso3D b_wit y i j) = fun _ => 0 :=
          funext fun y => by simp [uniaxialAxis2Aniso3D, h2]
        rw [hfn]; unfold lapAnisoScalar3D dR3; simp
    have hT2 : dR3 i (lapAnisoScalar3D
        (fun y => divAniso3D (uniaxialAxis2Aniso3D b_wit) y j)) 0 = 0 :=
      hd_zero_on (hlap_div_U8 j) i 0 h0U8
    have hT3 : dR3 j (lapAnisoScalar3D
        (fun y => divAniso3D (uniaxialAxis2Aniso3D b_wit) y i)) 0 = 0 :=
      hd_zero_on (hlap_div_U8 i) j 0 h0U8
    have hT4 : dR3 i (dR3 j (doubleDivAniso3D (uniaxialAxis2Aniso3D b_wit))) 0 = 0 :=
      hd_zero_on (fun w hw => hd_zero_on hdd_U8 j w hw) i 0 h0U8
    rw [hT1, hT2, hT3, hT4]; ring
  -- Scaling of saintVenantSol3D (conformalAniso3D c_wit) by 1 / 2:
  have hSV_cwit : ∀ (z : R3) (i j : Fin 3),
      saintVenantSol3D (conformalAniso3D c_wit) z i j =
        (1 / 2 : ℝ) * saintVenantSol3D (conformalAniso3D c₀) z i j := fun z i j => by
    have hc4 : ContDiff ℝ (4 : ℕ∞) c₀ := hc₀_cd 4
    have hcw4 : ContDiff ℝ (4 : ℕ∞) c_wit := contDiff_const.mul hc4
    rw [saintVenantSol3D_conformalAniso3D_entry hcw4 z i j,
      saintVenantSol3D_conformalAniso3D_entry hc4 z i j]
    have hlap1 : lapAnisoScalar3D c_wit = fun y => (1 / 2 : ℝ) * lapAnisoScalar3D c₀ y :=
      funext fun y => lapAnisoScalar3D_const_mul (1 / 2) (hc₀_cd 2) y
    have hlap2 : lapAnisoScalar3D (lapAnisoScalar3D c_wit) z =
        (1 / 2 : ℝ) * lapAnisoScalar3D (lapAnisoScalar3D c₀) z := by
      rw [hlap1]
      exact lapAnisoScalar3D_const_mul (1 / 2)
        (contDiff_lapAnisoScalar3D (m := 2) (hc4 : ContDiff ℝ ((2 + 2 : ℕ) : ℕ∞) _)) z
    have hd_lap : dR3 i (dR3 j (lapAnisoScalar3D c_wit)) z =
        (1 / 2 : ℝ) * dR3 i (dR3 j (lapAnisoScalar3D c₀)) z := by
      have hlap_cd2 : ContDiff ℝ (2 : ℕ∞) (lapAnisoScalar3D c₀) :=
        contDiff_lapAnisoScalar3D (m := 2) (hc4 : ContDiff ℝ ((2 + 2 : ℕ) : ℕ∞) _)
      have h1 : dR3 j (lapAnisoScalar3D c_wit) =
          fun y => (1 / 2 : ℝ) * dR3 j (lapAnisoScalar3D c₀) y := by
        funext y; rw [hlap1]
        exact dR3_const_mul_apply (1 / 2) (hlap_cd2.differentiable (by norm_num)) j y
      rw [h1]
      exact dR3_const_mul_apply (1 / 2)
        ((contDiff_nat_dR3 (m := 1) j
          (hlap_cd2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable one_ne_zero) i z
    rw [hlap2, hd_lap]; ring
  -- Compactness bounds on S_wit := saintVenantSol3D (vtiAniso3D c_wit b_wit) and its 1st & 2nd
  -- partial derivatives over K2 := closedBall 0 (2 * R_0):
  let S_wit : R3 → Matrix (Fin 3) (Fin 3) ℝ := saintVenantSol3D (vtiAniso3D c_wit b_wit)
  have hSw_cd : ∀ (m : ℕ) (i j : Fin 3), ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => S_wit z i j) :=
    fun m i j => contDiff_saintVenantSol3D (m := m)
      (fun r s2 => contDiff_vtiAniso3D (contDiff_const.mul (hc₀_cd (m + 4)))
        (contDiff_const.mul (hB₀_cd (m + 4))) r s2) i j
  have hcw_supp : ∀ y : R3, R_0 < ‖y‖ → c_wit y = 0 := fun y hy => by
    dsimp only [c_wit]; rw [hc₀_supp y hy, mul_zero]
  have hbw_supp : ∀ y : R3, R_0 < ‖y‖ → b_wit y = 0 := fun y hy => by
    have hge : R_0 / 2 ≤ ‖y‖ := by linarith
    dsimp only [b_wit]; rw [hB₀_zero y hge, mul_zero]
  have hSw_out : ∀ z : R3, R_0 < ‖z‖ → ∀ i j : Fin 3, S_wit z i j = 0 := fun z hz i j => by
    have h0 : saintVenantSol3D (vtiAniso3D c_wit b_wit) z = 0 :=
      saintVenantSol3D_eq_zero_of_outside (R_0 := R_0) (h := vtiAniso3D c_wit b_wit)
        (fun _ hw => vtiAniso3D_eq_zero_of_outside hcw_supp hbw_supp hw) hz
    dsimp only [S_wit]; rw [h0]; rfl
  let F_s0 : R3 → ℝ := fun z => ∑ i : Fin 3, ∑ j : Fin 3, |S_wit z i j|
  let F_s1 : R3 → ℝ := fun z =>
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, |dR3 k (fun y => S_wit y i j) z|
  let F_s2 : R3 → ℝ := fun z =>
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      |dR3 k (dR3 k (fun y => S_wit y i j)) z|
  let K2 : Set R3 := Metric.closedBall (0 : R3) (2 * R_0)
  have hK2 : IsCompact K2 := isCompact_closedBall (0 : R3) (2 * R_0)
  obtain ⟨ms0, hms0⟩ := hK2.exists_bound_of_continuousOn
    (continuous_finsetSum3D Finset.univ fun i _ =>
      continuous_finsetSum3D Finset.univ fun j _ => (hSw_cd 0 i j).continuous.abs).continuousOn
  obtain ⟨ms1, hms1⟩ := hK2.exists_bound_of_continuousOn
    (continuous_finsetSum3D Finset.univ fun i _ =>
      continuous_finsetSum3D Finset.univ fun j _ =>
        continuous_finsetSum3D Finset.univ fun k _ =>
          (contDiff_nat_dR3 (m := 0) k (hSw_cd 1 i j)).continuous.abs).continuousOn
  obtain ⟨ms2, hms2⟩ := hK2.exists_bound_of_continuousOn
    (continuous_finsetSum3D Finset.univ fun i _ =>
      continuous_finsetSum3D Finset.univ fun j _ =>
        continuous_finsetSum3D Finset.univ fun k _ =>
          (contDiff_nat_dR3 (m := 0) k
            (contDiff_nat_dR3 (m := 1) k (hSw_cd 2 i j))).continuous.abs).continuousOn
  set M_SV0 : ℝ := max ms0 0 + 1
  set M_SV1 : ℝ := max ms1 0 + 1
  set M_SV2 : ℝ := max ms2 0 + 1
  refine ⟨c_wit, b_wit, L_c, L_b, M_SV0, M_SV1, M_SV2,
    by dsimp only [L_c]; positivity,
    by dsimp only [L_b]; positivity,
    ?_, by dsimp only [M_SV0]; positivity,
    by dsimp only [M_SV1]; positivity,
    by dsimp only [M_SV2]; positivity,
    fun m => ⟨contDiff_const.mul (hc₀_cd m), contDiff_const.mul (hB₀_cd m)⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (R_Ω * (L_c + L_b)) * ε ≤ 1 / 2:
    have hRLc : (R_Ω * L_c) * ε ≤ 1 / 4 := by
      calc (R_Ω * L_c) * ε = (1 / 2 : ℝ) * ((R_Ω * Lg0) * ε_h) := by
            rw [mul_assoc R_Ω L_c ε, hLc_ε]; ring
        _ ≤ (1 / 2 : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left hLg0_bd (by norm_num)
        _ = 1 / 4 := by norm_num
    have hRLb : (R_Ω * L_b) * ε ≤ 1 / 8 := by
      have h1 : κ_b * BB1 ≤ 1 / (8 * (R_Ω + 1)) := by
        calc κ_b * BB1 ≤ (1 / (8 * (R_Ω + 1) * BB1)) * BB1 :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hBB1_pos.le
          _ = 1 / (8 * (R_Ω + 1)) := by
              field_simp [hBB1_pos.ne', (by linarith : 0 < R_Ω + 1).ne']
      calc (R_Ω * L_b) * ε = R_Ω * (κ_b * BB1) := by rw [mul_assoc, hLb_ε]
        _ ≤ R_Ω * (1 / (8 * (R_Ω + 1))) := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ ≤ 1 / 8 := by
            rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith [hRLc, hRLb]
  · intro z hz
    refine ⟨by dsimp only [c_wit]; rw [hc₀_supp z hz, mul_zero], ?_⟩
    dsimp only [b_wit]; rw [hB₀_zero z (by linarith), mul_zero]
  · dsimp only [c_wit]; exact mul_ne_zero (by norm_num) hc₀_ne
  · dsimp only [b_wit]; rw [hB₀_0, mul_one]; exact hκb_pos.ne'
  · intro heq
    have hdiff : vtiAniso3D c_wit b_wit 0 2 2 - vtiAniso3D c_wit b_wit 0 0 0 = κ_b := by
      simp [vtiAniso3D, conformalAniso3D_apply, uniaxialAxis2Aniso3D, b_wit, hB₀_0]
    linarith [heq, hdiff, hκb_pos]
  · intro hSV0
    have heq_sv := saintVenantSol3D_vtiAniso3D_eq (c := c_wit) (b := b_wit)
      (contDiff_const.mul (hc₀_cd 4)) (contDiff_const.mul (hB₀_cd 4)) 0
    rw [hSV0, hSV_bwit_0, add_zero] at heq_sv
    have htr0 : ∑ i : Fin 3, saintVenantSol3D (conformalAniso3D c_wit) 0 i i = 0 := by
      rw [← heq_sv]; simp
    simp_rw [hSV_cwit 0, ← Finset.mul_sum] at htr0
    exact mul_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0) hSV_tr_ne htr0
  · intro z
    refine ⟨?_, ?_⟩
    · dsimp only [c_wit]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h1 := hc₀_bd z
      dsimp only [ε_h] at h1
      linarith
    · dsimp only [b_wit]; rw [abs_mul, abs_of_pos hκb_pos]
      have h1 : κ_b ≤ ε / 4 := min_le_left _ _
      calc κ_b * |B₀ z| ≤ (ε / 4) * 1 :=
            mul_le_mul h1 (hB₀_le1 z) (abs_nonneg _) (by positivity)
        _ ≤ ε / 2 := by linarith
  · intro z w
    refine ⟨?_, ?_⟩
    · dsimp only [c_wit]
      rw [fderiv_const_mul ((hc₀_cd 1).differentiable one_ne_zero z), smul_apply, smul_eq_mul,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hLc_ε, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hc₀_lip z w) (by norm_num)
    · dsimp only [b_wit]
      rw [fderiv_const_mul ((hB₀_cd 1).differentiable one_ne_zero z), smul_apply, smul_eq_mul,
        abs_mul, abs_of_pos hκb_pos, hLb_ε]
      have hop : |fderiv ℝ B₀ z w| ≤ ‖fderiv ℝ B₀ z‖ * ‖w‖ := by
        simpa [Real.norm_eq_abs] using (fderiv ℝ B₀ z).le_opNorm w
      calc κ_b * |fderiv ℝ B₀ z w|
          ≤ κ_b * (‖fderiv ℝ B₀ z‖ * ‖w‖) := mul_le_mul_of_nonneg_left hop hκb_pos.le
        _ ≤ κ_b * (BB1 * ‖w‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hB₀_fd_le z) (norm_nonneg w)) hκb_pos.le
        _ = (κ_b * BB1) * ‖w‖ := by ring
  · intro z i j
    change |S_wit z i j| ≤ M_SV0
    by_cases hz : ‖z‖ ≤ 2 * R_0
    · have hle_s : |S_wit z i j| ≤ F_s0 z :=
        (Finset.single_le_sum (f := fun j' : Fin 3 => |S_wit z i j'|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i' : Fin 3 => ∑ j' : Fin 3, |S_wit z i' j'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
      have h1 := hms0 z (by rwa [Metric.mem_closedBall, dist_zero_right])
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h1
      dsimp only [M_SV0]; linarith [hle_s, h1, le_max_left ms0 0]
    · have hgt0 : R_0 < ‖z‖ := by linarith [not_le.mp hz]
      rw [hSw_out z hgt0 i j, abs_zero]; dsimp only [M_SV0]; positivity
  · intro z i j k
    change |dR3 k (fun y => S_wit y i j) z| ≤ M_SV1 ∧
      |dR3 k (dR3 k (fun y => S_wit y i j)) z| ≤ M_SV2
    refine ⟨?_, ?_⟩
    · by_cases hz : ‖z‖ ≤ 2 * R_0
      · have hle_s : |dR3 k (fun y => S_wit y i j) z| ≤ F_s1 z :=
          ((Finset.single_le_sum
            (f := fun k' : Fin 3 => |dR3 k' (fun y => S_wit y i j) z|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ k)).trans
          (Finset.single_le_sum
            (f := fun j' : Fin 3 => ∑ k' : Fin 3, |dR3 k' (fun y => S_wit y i j') z|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j))).trans
          (Finset.single_le_sum
            (f := fun i' : Fin 3 => ∑ j' : Fin 3,
              ∑ k' : Fin 3, |dR3 k' (fun y => S_wit y i' j') z|)
            (fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
        have h1 := hms1 z (by rwa [Metric.mem_closedBall, dist_zero_right])
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h1
        dsimp only [M_SV1]; linarith [hle_s, h1, le_max_left ms1 0]
      · have hgt0 : R_0 < ‖z‖ := by linarith [not_le.mp hz]
        have hd0 := dR3_eq_zero_of_outside (R_0 := R_0) (g := fun y => S_wit y i j)
          (fun w hw => hSw_out w hw i j) k hgt0
        rw [hd0, abs_zero]; dsimp only [M_SV1]; positivity
    · by_cases hz : ‖z‖ ≤ 2 * R_0
      · have hle_s : |dR3 k (dR3 k (fun y => S_wit y i j)) z| ≤ F_s2 z :=
          ((Finset.single_le_sum
            (f := fun k' : Fin 3 => |dR3 k' (dR3 k' (fun y => S_wit y i j)) z|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ k)).trans
          (Finset.single_le_sum
            (f := fun j' : Fin 3 => ∑ k' : Fin 3,
              |dR3 k' (dR3 k' (fun y => S_wit y i j')) z|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j))).trans
          (Finset.single_le_sum
            (f := fun i' : Fin 3 => ∑ j' : Fin 3, ∑ k' : Fin 3,
              |dR3 k' (dR3 k' (fun y => S_wit y i' j')) z|)
            (fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
        have h1 := hms2 z (by rwa [Metric.mem_closedBall, dist_zero_right])
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h1
        dsimp only [M_SV2]; linarith [hle_s, h1, le_max_left ms2 0]
      · have hd1_out : ∀ w : R3, 3 * R_0 / 2 < ‖w‖ →
            dR3 k (fun y => S_wit y i j) w = 0 := fun w hw => by
          have hgtw : R_0 < ‖w‖ := by linarith
          exact dR3_eq_zero_of_outside (R_0 := R_0) (g := fun y => S_wit y i j)
            (fun u hu => hSw_out u hu i j) k hgtw
        have hgt32 : 3 * R_0 / 2 < ‖z‖ := by linarith [not_le.mp hz]
        have hd0 := dR3_eq_zero_of_outside (R_0 := 3 * R_0 / 2)
          (g := dR3 k (fun y => S_wit y i j)) hd1_out k hgt32
        rw [hd0, abs_zero]; dsimp only [M_SV2]; positivity

end MathlibExt.Analysis.Scattering.TransverselyIsotropicSeismicBoundaryRigidity3D
