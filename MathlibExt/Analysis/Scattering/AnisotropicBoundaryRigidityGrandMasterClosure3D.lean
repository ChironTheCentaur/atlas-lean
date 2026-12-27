/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.DiscreteSensorArrayRandersBoundaryRigidity3D

/-!
# Sharafutdinov–Helmholtz `L²` Pythagorean Minimum-Norm Projection, Ungauged Diffeomorphism × `U(1)`
  Quotient `H⁴ × H¹` Disjoint-Patch Recovery & 3D Boundary Rigidity Grand Master Closure (Rung 14)

This module establishes **Rung 14** — the **Grand Master Closure** of the 14-module
`BDRY-RIGIDITY-3D-PARTIAL` stack — uniting Rungs 1–13 into a single coordinate-free and
finite-sensor-array theory on `Ω = closedBall (0 : R3) R_Ω`:

1. **Exact 3D Sharafutdinov–Helmholtz `L²(ℝ³)` Orthogonality & Minimum-Norm Variational
   Characterization (`Section 1`):**
   - `ibp_mul_dR3_eq_neg_dR3_mul_3D`: universal compact-support product integration-by-parts
     `∫ z, u z * dR3 k w z = -∫ z, dR3 k u z * w z` on `ℝ³` (compact support only on `u`!).
   - `helmholtz_solenoidal_grad_L2_orthogonality_3D` &
     `helmholtz_solenoidal_grad_L2_pythagoras_3D`: proves `∑_k ∫ A_sol_k (∇φ)_k = 0` and exact
     `L²` Pythagoras `‖A_sol + ∇φ‖²_{L²} = ‖A_sol‖²_{L²} + ‖∇φ‖²_{L²}`, establishing the Coulomb
     representative `A_sol` as the **unique minimum-`L²`-energy representative** in its `U(1)`
     gauge class `A_sol + grad3D φ`.
   - `sharafutdinov_solenoidal_symGrad_L2_orthogonality_3D` &
     `sharafutdinov_solenoidal_symGrad_L2_pythagoras_3D`: proves
     `∑_{i, j} ∫ h_sol_{ij} (symGrad3D v)_{ij} = 0` and exact `L²`-Frobenius Pythagoras
     `‖h_sol + symGrad3D v‖²_{L²} = ‖h_sol‖²_{L²} + ‖symGrad3D v‖²_{L²}`, establishing the
     Sharafutdinov solenoidal representative `h_sol` as the **unique minimum-`L²`-Frobenius-norm
     representative** in its linearized diffeomorphism equivalence class `h_sol + symGrad3D v`.

2. **Ungauged Diffeomorphism × `U(1)` Quotient Finite-Sensor-Array `H⁴(ℝ³) × H¹(ℝ³)` Disjoint-Patch
   Recovery & Exact Gauge-Equivalence Uniqueness (`Section 2`):**
   - `ungauged_discrete_array_quotient_H4_H1_disjoint_patch_log_stability_3D`:
     For **arbitrary ungauged** near-flat perturbations `(h₁, A₁)` and `(h₂, A₂)` admitting
     `(κ, Coulomb)` gauge decompositions `h_m = h_m^{\mathrm{harm}} + symGrad3D v_m`,
     `A_m = A_m^{\mathrm{Coul}} + grad3D φ_m` (`κ ≠ 1`), noisy bidirectional travel times measured
     **directly on the ungauged metrics `(1 + h_m, A_m)`** at a finite disjoint-patch transceiver
     array `Fin M_- × Fin M_+ ⊂ Γ_- × Γ_+` (`Γ_- ∩ Γ_+ = ∅`) control the **entire 9-parameter
     `H⁴(ℝ³) × H¹(ℝ³)` Sobolev jet** of the gauge-projected difference
     `(h_1^{\mathrm{harm}} - h_2^{\mathrm{harm}}, A_1^{\mathrm{Coul}} - A_2^{\mathrm{Coul}})` at
     the sharp squared-logarithmic rate `O(1 / (log(1 / η_disc))²)`!
   - `ungauged_randers_disjoint_patch_exact_gauge_equivalence_3D`:
     Matching disjoint-patch X-ray data force **exact pointwise linearized diffeomorphism × `U(1)`
     gauge equivalence** `h₁ z - h₂ z = symGrad3D (v₁ - v₂) z` and
     `A₁ z - A₂ z = grad3D (φ₁ - φ₂) z` everywhere on `ℝ³`!

3. **Complete 4-Fold Obstruction & Non-Vacuous Grand Master Closure (`Section 3`):**
   - `anisotropic_randers_boundary_rigidity_3D_fourfold_obstruction_suite`: packages all four sharp
     phase-transition / breakdown mechanisms in a single theorem:
     (i) Non-simple trapping-annulus breakdown (`NonSimpleBoundaryRigidityObstruction3D`),
     (ii) Critical `κ = 1` potential-Hessian diffeomorphism gauge failure,
     (iii) Non-Coulomb longitudinal `U(1)` vector potential invisibility, and
     (iv) Universal finite-sensor `δ = 0` under-sampling exact invisibility on any `S : Finset`.
   - `concrete_ungauged_quotient_minimum_norm_witness_3D`: non-vacuous joint ungauged 9-parameter +
     non-trivial `(symGrad3D v_wit, grad3D φ_wit)` gauge-orbit witness strictly increasing `L²`.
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
open MathlibExt.Analysis.Scattering.OrthotropicSeismicBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.FullAnisotropicHarmonicGaugeBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.FullRandersAnisotropicHarmonicBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.DiscreteSensorArrayRandersBoundaryRigidity3D

namespace MathlibExt.Analysis.Scattering.AnisotropicBoundaryRigidityGrandMasterClosure3D

/-! ## Section 1: Universal 3D Compact-Support Product Integration by Parts & Exact
    Sharafutdinov–Helmholtz `L²(ℝ³)` Pythagorean Minimum-Norm Projection -/

/-- **Universal 3D Compact-Support Scalar Product Integration by Parts:**
For any `C¹` functions `u, w : R3 → ℝ` where `u` vanishes outside `closedBall 0 R_0` (`0 < R_0`)
(`w` need NOT have compact support!), every coordinate axis `k : Fin 3` satisfies
`∫ z : R3, u z * dR3 k w z = -∫ z : R3, dR3 k u z * w z`! -/
theorem ibp_mul_dR3_eq_neg_dR3_mul_3D {R_0 : ℝ} (hR0 : 0 < R_0) (k : Fin 3)
    {u w : R3 → ℝ} (hu_cd : ContDiff ℝ (1 : ℕ∞) u) (hw_cd : ContDiff ℝ (1 : ℕ∞) w)
    (hu_supp : ∀ z : R3, R_0 < ‖z‖ → u z = 0) :
    ∫ z : R3, u z * dR3 k w z = -∫ z : R3, dR3 k u z * w z := by
  set L : ℝ := 3 * R_0
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hdu_c : Continuous (dR3 k u) :=
    (contDiff_nat_dR3 (m := 0) k (hu_cd : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) u)).continuous
  have hdw_c : Continuous (dR3 k w) :=
    (contDiff_nat_dR3 (m := 0) k (hw_cd : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) w)).continuous
  have hu_box : ∀ z : R3, z ∉ boxSetND e3 L → u z = 0 :=
    fun z hz => hu_supp z (norm_gt_of_notMem_three_box_3D hR0 hz)
  have hdu_box : ∀ z : R3, z ∉ boxSetND e3 L → dR3 k u z = 0 :=
    fun z hz => dR3_eq_zero_of_outside hu_supp k (norm_gt_of_notMem_three_box_3D hR0 hz)
  have h1 : ∫ z : R3, u z * dR3 k w z = ∫ x in boxSetND e3 L, u x * dR3 k w x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hu_box x hx, zero_mul]).symm
  have h2 : ∫ z : R3, dR3 k u z * w z = ∫ x in boxSetND e3 L, dR3 k u x * w x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hdu_box x hx, zero_mul]).symm
  rw [h1, h2,
    integral_boxSet3DR_eq_iterated hL_pos k
      (show Continuous (fun x : R3 => u x * dR3 k w x) from hu_cd.continuous.mul hdw_c),
    integral_boxSet3DR_eq_iterated hL_pos k
      (show Continuous (fun x : R3 => dR3 k u x * w x) from hdu_c.mul hw_cd.continuous),
    ← integral_neg]
  refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
  have hbp_c : Continuous (fun s : ℝ => boxPoint e3 k s y) := by
    have hfun : (fun s : ℝ => boxPoint e3 k s y) = fun s => boxPoint e3 k 0 y + s • e3 k :=
      funext fun s => boxPoint_eq_add_smul (m := 2) e3 k s y
    rw [hfun]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have h_udw_i : IntervalIntegrable
      (fun s : ℝ => u (boxPoint e3 k s y) * dR3 k w (boxPoint e3 k s y)) volume (-L / 2) (L / 2) :=
    ((hu_cd.continuous.mul hdw_c).comp hbp_c).intervalIntegrable (-L / 2) (L / 2)
  have h_duw_i : IntervalIntegrable
      (fun s : ℝ => dR3 k u (boxPoint e3 k s y) * w (boxPoint e3 k s y)) volume (-L / 2) (L / 2) :=
    ((hdu_c.mul hw_cd.continuous).comp hbp_c).intervalIntegrable (-L / 2) (L / 2)
  have hprod_deriv : ∀ s : ℝ,
      HasDerivAt (fun t : ℝ => u (boxPoint e3 k t y) * w (boxPoint e3 k t y))
        (dR3 k u (boxPoint e3 k s y) * w (boxPoint e3 k s y) +
          u (boxPoint e3 k s y) * dR3 k w (boxPoint e3 k s y)) s :=
    fun s => (hasDerivAt_real_comp_boxPoint3D k hu_cd y s).mul
      (hasDerivAt_real_comp_boxPoint3D k hw_cd y s)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hprod_deriv s) (h_duw_i.add h_udw_i)
  have hface_pos : u (boxPoint e3 k (L / 2) y) = 0 :=
    hu_supp _ (norm_gt_boxPoint_face_three_R0 hR0 k y
      (by dsimp only [L]; rw [abs_of_pos (by positivity)]))
  have hface_neg : u (boxPoint e3 k (-L / 2) y) = 0 :=
    hu_supp _ (norm_gt_boxPoint_face_three_R0 hR0 k y
      (by dsimp only [L]; rw [neg_div, abs_neg, abs_of_pos (by positivity)]))
  rw [hface_pos, hface_neg, zero_mul, zero_mul, sub_self,
    intervalIntegral.integral_add h_duw_i h_udw_i] at hftc
  linarith

/-- **Helmholtz Vector `L²(ℝ³)` Orthogonality (`⟨A_sol, ∇φ⟩_{L²} = 0`):**
Every compactly supported `C¹` divergence-free vector field `A_sol : R3 → R3` (`divVec3D A_sol = 0`)
is strictly `L²(ℝ³)`-orthogonal to `grad3D φ` for **every** `C²` scalar potential `φ : R3 → ℝ`! -/
theorem helmholtz_solenoidal_grad_L2_orthogonality_3D {R_0 : ℝ} (hR0 : 0 < R_0)
    {A_sol : R3 → R3} {φ : R3 → ℝ}
    (hA_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => A_sol z k))
    (hφ_cd : ContDiff ℝ (2 : ℕ∞) φ)
    (hA_supp : ∀ z : R3, R_0 < ‖z‖ → A_sol z = 0)
    (hA_div0 : ∀ z : R3, divVec3D A_sol z = 0) :
    (∑ k : Fin 3, ∫ z : R3, A_sol z k * grad3D φ z k) = 0 := by
  have hφ1 : ContDiff ℝ (1 : ℕ∞) φ := hφ_cd.of_le (by norm_num)
  have hterm : ∀ k : Fin 3,
      ∫ z : R3, A_sol z k * grad3D φ z k = -∫ z : R3, dR3 k (fun y => A_sol y k) z * φ z :=
    fun k => by
      simp_rw [grad3D_apply]
      exact ibp_mul_dR3_eq_neg_dR3_mul_3D hR0 k (hA_cd k) hφ1 fun z hz => by
        rw [hA_supp z hz]; simp
  simp_rw [hterm]
  rw [Finset.sum_neg_distrib]
  have hint_k : ∀ k : Fin 3, Integrable (fun z : R3 => dR3 k (fun y => A_sol y k) z * φ z) volume :=
    fun k => by
      have hdk_c : Continuous (dR3 k (fun y => A_sol y k)) :=
        (contDiff_nat_dR3 (m := 0) k
          ((hA_cd k) : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) _)).continuous
      have hcs : HasCompactSupport (fun z : R3 => dR3 k (fun y => A_sol y k) z * φ z) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
          fun z hz => by
            rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
            have hd0 := dR3_eq_zero_of_outside
              (g := fun y => A_sol y k) (fun y hy => by rw [hA_supp y hy]; simp) k (not_le.mp hgt)
            exact hz (by change dR3 k (fun y => A_sol y k) z * φ z = 0; rw [hd0, zero_mul])
      exact (hdk_c.mul hφ_cd.continuous).integrable_of_hasCompactSupport hcs
  rw [← conf_integral_finset_sum Finset.univ fun k _ => hint_k k]
  have hzero_int : (∫ z : R3, ∑ k : Fin 3, dR3 k (fun y => A_sol y k) z * φ z) = 0 := by
    have hpt : (fun z : R3 => ∑ k : Fin 3, dR3 k (fun y => A_sol y k) z * φ z) = fun _ => 0 :=
      funext fun z => by
        rw [← Finset.sum_mul]
        change divVec3D A_sol z * φ z = 0
        rw [hA_div0 z, zero_mul]
    rw [hpt, integral_zero]
  rw [hzero_int, neg_zero]

/-- **Helmholtz Vector `L²(ℝ³)` Pythagorean Identity & Minimum-Norm Variational Theorem:**
For any `C¹` divergence-free `A_sol` and `C²` potential `φ` supported in `closedBall 0 R_0`,
`‖A_sol + grad3D φ‖²_{L²} = ‖A_sol‖²_{L²} + ‖grad3D φ‖²_{L²} ≥ ‖A_sol‖²_{L²}`! -/
theorem helmholtz_solenoidal_grad_L2_pythagoras_3D {R_0 : ℝ} (hR0 : 0 < R_0)
    {A_sol : R3 → R3} {φ : R3 → ℝ}
    (hA_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => A_sol z k))
    (hφ_cd : ContDiff ℝ (2 : ℕ∞) φ)
    (hA_supp : ∀ z : R3, R_0 < ‖z‖ → A_sol z = 0)
    (hφ_supp : ∀ z : R3, R_0 < ‖z‖ → φ z = 0)
    (hA_div0 : ∀ z : R3, divVec3D A_sol z = 0) :
    ((∑ k : Fin 3, ∫ z : R3, (A_sol z k + grad3D φ z k) ^ 2) =
      (∑ k : Fin 3, ∫ z : R3, (A_sol z k) ^ 2) +
        ∑ k : Fin 3, ∫ z : R3, (grad3D φ z k) ^ 2) ∧
    ((∑ k : Fin 3, ∫ z : R3, (A_sol z k) ^ 2) ≤
      ∑ k : Fin 3, ∫ z : R3, (A_sol z k + grad3D φ z k) ^ 2) := by
  have horth := helmholtz_solenoidal_grad_L2_orthogonality_3D hR0 hA_cd hφ_cd hA_supp hA_div0
  have hcs_mk : ∀ {f : R3 → ℝ}, Continuous f → (∀ z : R3, R_0 < ‖z‖ → f z = 0) →
      Integrable f volume := fun {f} hfc hfs =>
    hfc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          exact hz (hfs z (not_le.mp hgt)))
  have hg_c : ∀ k : Fin 3, Continuous (fun z : R3 => grad3D φ z k) := fun k => by
    have heq : (fun z : R3 => grad3D φ z k) = dR3 k φ := funext fun z => grad3D_apply φ z k
    rw [heq]
    exact (contDiff_nat_dR3 (m := 0) k
      ((hφ_cd.of_le (by norm_num)) : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) φ)).continuous
  have hg_s : ∀ (k : Fin 3) (z : R3), R_0 < ‖z‖ → grad3D φ z k = 0 := fun k z hz => by
    rw [grad3D_apply]
    exact dR3_eq_zero_of_outside hφ_supp k hz
  have hper_k : ∀ k : Fin 3,
      ∫ z : R3, (A_sol z k + grad3D φ z k) ^ 2 =
        (∫ z : R3, (A_sol z k) ^ 2) + 2 * (∫ z : R3, A_sol z k * grad3D φ z k) +
          ∫ z : R3, (grad3D φ z k) ^ 2 := fun k => by
    have hiA2 : Integrable (fun z : R3 => (A_sol z k) ^ 2) volume :=
      hcs_mk (f := fun z : R3 => (A_sol z k) ^ 2) ((hA_cd k).continuous.pow 2) fun z hz => by
        rw [hA_supp z hz]; simp
    have hig2 : Integrable (fun z : R3 => (grad3D φ z k) ^ 2) volume :=
      hcs_mk (f := fun z : R3 => (grad3D φ z k) ^ 2) ((hg_c k).pow 2) fun z hz => by
        rw [hg_s k z hz, zero_pow two_ne_zero]
    have hiAg : Integrable (fun z : R3 => 2 * (A_sol z k * grad3D φ z k)) volume :=
      (hcs_mk (f := fun z : R3 => A_sol z k * grad3D φ z k)
        ((hA_cd k).continuous.mul (hg_c k)) fun z hz => by
          rw [hg_s k z hz, mul_zero]).const_mul 2
    have hiA2g : Integrable
        (fun z : R3 => (A_sol z k) ^ 2 + 2 * (A_sol z k * grad3D φ z k)) volume :=
      hiA2.add hiAg
    have hexp : (fun z : R3 => (A_sol z k + grad3D φ z k) ^ 2) =
        fun z => ((A_sol z k) ^ 2 + 2 * (A_sol z k * grad3D φ z k)) + (grad3D φ z k) ^ 2 :=
      funext fun z => by ring
    rw [hexp, integral_add hiA2g hig2, integral_add hiA2 hiAg, integral_const_mul]
  have hpyth : (∑ k : Fin 3, ∫ z : R3, (A_sol z k + grad3D φ z k) ^ 2) =
      (∑ k : Fin 3, ∫ z : R3, (A_sol z k) ^ 2) +
        ∑ k : Fin 3, ∫ z : R3, (grad3D φ z k) ^ 2 := by
    simp_rw [hper_k, Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero]
  refine ⟨hpyth, ?_⟩
  rw [hpyth]
  have hnn : 0 ≤ ∑ k : Fin 3, ∫ z : R3, (grad3D φ z k) ^ 2 :=
    Finset.sum_nonneg fun k _ => integral_nonneg fun _ => sq_nonneg _
  linarith

/-- **Sharafutdinov Symmetric 2-Tensor `L²(ℝ³)` Orthogonality
(`⟨h_sol, symGrad3D v⟩_{L²} = 0`):**
Every compactly supported `C¹` symmetric solenoidal tensor `h_sol : AnisoMatR 3`
(`IsSolenoidalAniso3D h_sol`) is strictly `L²(ℝ³)`-Frobenius-orthogonal to `symGrad3D v` for
**every** `C²` vector field `v : R3 → R3`! -/
theorem sharafutdinov_solenoidal_symGrad_L2_orthogonality_3D {R_0 : ℝ} (hR0 : 0 < R_0)
    {h_sol : AnisoMatR 3} {v : R3 → R3}
    (hh_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h_sol z i j))
    (hh_symm : ∀ z : R3, (h_sol z).IsSymm)
    (hv_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => v z k))
    (hh_supp : ∀ z : R3, R_0 < ‖z‖ → h_sol z = 0)
    (hh_sol : ∀ (z : R3) (j : Fin 3), divAniso3D h_sol z j = 0) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, h_sol z i j * symGrad3D v z i j) = 0 := by
  have hv1 : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => v z k) :=
    fun k => (hv_cd k).of_le (by norm_num)
  have hcs_mk : ∀ {f : R3 → ℝ}, Continuous f → (∀ z : R3, R_0 < ‖z‖ → f z = 0) →
      Integrable f volume := fun {f} hfc hfs =>
    hfc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          exact hz (hfs z (not_le.mp hgt)))
  have hdv_c : ∀ i j : Fin 3, Continuous (dR3 i (fun y => v y j)) := fun i j =>
    (contDiff_nat_dR3 (m := 0) i ((hv1 j) : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) _)).continuous
  have hdh_c : ∀ i j k : Fin 3, Continuous (dR3 k (fun y => h_sol y i j)) := fun i j k =>
    (contDiff_nat_dR3 (m := 0) k ((hh_cd i j) : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) _)).continuous
  have hsplit : ∀ i j : Fin 3,
      ∫ z : R3, h_sol z i j * symGrad3D v z i j =
        (1 / 2 : ℝ) * (∫ z : R3, h_sol z i j * dR3 i (fun y => v y j) z) +
          (1 / 2 : ℝ) * (∫ z : R3, h_sol z i j * dR3 j (fun y => v y i) z) := fun i j => by
    have hi1 : Integrable (fun z : R3 => (1 / 2 : ℝ) * (h_sol z i j * dR3 i (fun y => v y j) z))
        volume :=
      (hcs_mk (f := fun z : R3 => h_sol z i j * dR3 i (fun y => v y j) z)
        ((hh_cd i j).continuous.mul (hdv_c i j)) fun z hz => by
          rw [hh_supp z hz]; simp).const_mul _
    have hi2 : Integrable (fun z : R3 => (1 / 2 : ℝ) * (h_sol z i j * dR3 j (fun y => v y i) z))
        volume :=
      (hcs_mk (f := fun z : R3 => h_sol z i j * dR3 j (fun y => v y i) z)
        ((hh_cd i j).continuous.mul (hdv_c j i)) fun z hz => by
          rw [hh_supp z hz]; simp).const_mul _
    have hexp : (fun z : R3 => h_sol z i j * symGrad3D v z i j) =
        fun z => (1 / 2 : ℝ) * (h_sol z i j * dR3 i (fun y => v y j) z) +
          (1 / 2 : ℝ) * (h_sol z i j * dR3 j (fun y => v y i) z) :=
      funext fun z => by unfold symGrad3D; ring
    rw [hexp, integral_add hi1 hi2, integral_const_mul, integral_const_mul]
  -- Each directional sum ∑_{i, j} ∫ h_{ij} ∂_j v_i = 0 by IBP and row divergence divAniso3D = 0:
  have hrow0 :
      (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, h_sol z i j * dR3 j (fun y => v y i) z) = 0 := by
    have hibp_ij : ∀ i j : Fin 3,
        ∫ z : R3, h_sol z i j * dR3 j (fun y => v y i) z =
          -∫ z : R3, dR3 j (fun y => h_sol y i j) z * v z i := fun i j =>
      ibp_mul_dR3_eq_neg_dR3_mul_3D hR0 j (hh_cd i j) (hv1 i) fun z hz => by
        rw [hh_supp z hz]; simp
    have hrow_i : ∀ i : Fin 3,
        (∑ j : Fin 3, ∫ z : R3, h_sol z i j * dR3 j (fun y => v y i) z) = 0 := fun i => by
      simp_rw [hibp_ij i, Finset.sum_neg_distrib]
      have hint_j : ∀ j : Fin 3,
          Integrable (fun z : R3 => dR3 j (fun y => h_sol y i j) z * v z i) volume := fun j =>
        hcs_mk (f := fun z : R3 => dR3 j (fun y => h_sol y i j) z * v z i)
          ((hdh_c i j j).mul (hv1 i).continuous) fun z hz => by
            have hd0 := dR3_eq_zero_of_outside (g := fun y => h_sol y i j)
              (fun y hy => by rw [hh_supp y hy]; simp) j hz
            rw [hd0, zero_mul]
      rw [← conf_integral_finset_sum Finset.univ fun j _ => hint_j j]
      have hpt : (fun z : R3 => ∑ j : Fin 3, dR3 j (fun y => h_sol y i j) z * v z i) =
          fun _ => 0 := funext fun z => by
        rw [← Finset.sum_mul]
        change divAniso3D h_sol z i * v z i = 0
        rw [hh_sol z i, zero_mul]
      rw [hpt, integral_zero, neg_zero]
    simp_rw [hrow_i, Finset.sum_const_zero]
  have hcol0 :
      (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, h_sol z i j * dR3 i (fun y => v y j) z) = 0 := by
    rw [Finset.sum_comm]
    have hsym_eq : (∑ j : Fin 3, ∑ i : Fin 3, ∫ z : R3, h_sol z i j * dR3 i (fun y => v y j) z) =
        ∑ j : Fin 3, ∑ i : Fin 3, ∫ z : R3, h_sol z j i * dR3 i (fun y => v y j) z :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        integral_congr_ae (Eventually.of_forall fun z => by
          dsimp only
          have hs : h_sol z i j = h_sol z j i := congrFun (congrFun (hh_symm z).eq j) i
          rw [hs])
    rw [hsym_eq]
    exact hrow0
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hcol0, hrow0, mul_zero, add_zero]

/-- **Sharafutdinov Symmetric 2-Tensor `L²(ℝ³)` Pythagorean Minimum-Norm Theorem:**
For any `C¹` symmetric solenoidal `h_sol` and `C²` vector field `v` supported in `closedBall 0 R_0`,
`‖h_sol + symGrad3D v‖²_{L²} = ‖h_sol‖²_{L²} + ‖symGrad3D v‖²_{L²} ≥ ‖h_sol‖²_{L²}`! -/
theorem sharafutdinov_solenoidal_symGrad_L2_pythagoras_3D {R_0 : ℝ} (hR0 : 0 < R_0)
    {h_sol : AnisoMatR 3} {v : R3 → R3}
    (hh_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h_sol z i j))
    (hh_symm : ∀ z : R3, (h_sol z).IsSymm)
    (hv_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => v z k))
    (hh_supp : ∀ z : R3, R_0 < ‖z‖ → h_sol z = 0)
    (hv_supp : ∀ z : R3, R_0 < ‖z‖ → v z = 0)
    (hh_sol : ∀ (z : R3) (j : Fin 3), divAniso3D h_sol z j = 0) :
    ((∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h_sol z i j + symGrad3D v z i j) ^ 2) =
      (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h_sol z i j) ^ 2) +
        ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (symGrad3D v z i j) ^ 2) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h_sol z i j) ^ 2) ≤
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h_sol z i j + symGrad3D v z i j) ^ 2) := by
  have horth := sharafutdinov_solenoidal_symGrad_L2_orthogonality_3D
    hR0 hh_cd hh_symm hv_cd hh_supp hh_sol
  have hcs_mk : ∀ {f : R3 → ℝ}, Continuous f → (∀ z : R3, R_0 < ‖z‖ → f z = 0) →
      Integrable f volume := fun {f} hfc hfs =>
    hfc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          exact hz (hfs z (not_le.mp hgt)))
  have hsg_c : ∀ i j : Fin 3, Continuous (fun z : R3 => symGrad3D v z i j) := fun i j => by
    unfold symGrad3D
    exact continuous_const.mul
      (((contDiff_nat_dR3 (m := 0) i
          (((hv_cd j).of_le (by norm_num)) : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) _)).continuous).add
        ((contDiff_nat_dR3 (m := 0) j
          (((hv_cd i).of_le (by norm_num)) : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) _)).continuous))
  have hsg_s : ∀ (i j : Fin 3) (z : R3), R_0 < ‖z‖ → symGrad3D v z i j = 0 := fun i j z hz => by
    unfold symGrad3D
    have h1 := dR3_eq_zero_of_outside (g := fun y => v y j)
      (fun y hy => by rw [hv_supp y hy]; simp) i hz
    have h2 := dR3_eq_zero_of_outside (g := fun y => v y i)
      (fun y hy => by rw [hv_supp y hy]; simp) j hz
    rw [h1, h2, add_zero, mul_zero]
  have hper_ij : ∀ i j : Fin 3,
      ∫ z : R3, (h_sol z i j + symGrad3D v z i j) ^ 2 =
        (∫ z : R3, (h_sol z i j) ^ 2) + 2 * (∫ z : R3, h_sol z i j * symGrad3D v z i j) +
          ∫ z : R3, (symGrad3D v z i j) ^ 2 := fun i j => by
    have hih2 : Integrable (fun z : R3 => (h_sol z i j) ^ 2) volume :=
      hcs_mk (f := fun z : R3 => (h_sol z i j) ^ 2) ((hh_cd i j).continuous.pow 2) fun z hz => by
        rw [hh_supp z hz]; simp
    have his2 : Integrable (fun z : R3 => (symGrad3D v z i j) ^ 2) volume :=
      hcs_mk (f := fun z : R3 => (symGrad3D v z i j) ^ 2) ((hsg_c i j).pow 2) fun z hz => by
        rw [hsg_s i j z hz, zero_pow two_ne_zero]
    have hihs : Integrable (fun z : R3 => 2 * (h_sol z i j * symGrad3D v z i j)) volume :=
      (hcs_mk (f := fun z : R3 => h_sol z i j * symGrad3D v z i j)
        ((hh_cd i j).continuous.mul (hsg_c i j)) fun z hz => by
          rw [hsg_s i j z hz, mul_zero]).const_mul 2
    have hih2s : Integrable
        (fun z : R3 => (h_sol z i j) ^ 2 + 2 * (h_sol z i j * symGrad3D v z i j)) volume :=
      hih2.add hihs
    have hexp : (fun z : R3 => (h_sol z i j + symGrad3D v z i j) ^ 2) =
        fun z => ((h_sol z i j) ^ 2 + 2 * (h_sol z i j * symGrad3D v z i j)) +
          (symGrad3D v z i j) ^ 2 :=
      funext fun z => by ring
    rw [hexp, integral_add hih2s his2, integral_add hih2 hihs, integral_const_mul]
  have hpyth : (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h_sol z i j + symGrad3D v z i j) ^ 2) =
      (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h_sol z i j) ^ 2) +
        ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (symGrad3D v z i j) ^ 2 := by
    simp_rw [hper_ij, Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero]
  refine ⟨hpyth, ?_⟩
  rw [hpyth]
  have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (symGrad3D v z i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  linarith

/-! ## Section 2: Ungauged Diffeomorphism × `U(1)` Quotient Finite-Sensor-Array `H⁴(ℝ³) × H¹(ℝ³)`
    Disjoint-Patch Recovery & Exact Gauge-Equivalence Uniqueness -/

/-- **Headline Ungauged Diffeomorphism × `U(1)` Quotient Finite-Sensor-Array (`Fin M_- × Fin M_+`)
`H⁴(ℝ³) × H¹(ℝ³)` Disjoint-Patch Squared-Logarithmic Stability (`κ ≠ 1`):**
Suppose `(h₁, A₁)` and `(h₂, A₂)` are **arbitrary ungauged** near-flat symmetric `3 × 3` metric
perturbations and magnetic / drift vector fields on `closedBall 0 R_Ω` (`supp ⊂ closedBall 0 R_0`,
`3 * R_0 ≤ R_Ω`) admitting `(κ, Coulomb)` decompositions (`κ ≠ 1`)
`h_m z = h_m_harm z + symGrad3D v_m z` and `A_m z = A_m_coul z + grad3D φ_m z` (`m ∈ {1, 2}`).
Then noisy bidirectional travel times measured **directly on the ungauged fields `(1 + h_m, A_m)`**
at a finite disjoint-patch transceiver array `P_minus × Q_plus ⊂ Γ_- × Γ_+` (`Γ_- ∩ Γ_+ = ∅`)
simultaneously bound the **entire 9-parameter `H⁴(ℝ³) × H¹(ℝ³)` Sobolev jet** of the gauge-projected
representatives `(h_1_harm - h_2_harm, A_1_coul - A_2_coul)` at the sharp squared-log rate
`O(1 / (log(1 / η_disc))²)`! -/
theorem ungauged_discrete_array_quotient_H4_H1_disjoint_patch_log_stability_3D
    {M_minus M_plus : ℕ}
    {R_0 R_Ω η_dir η_cap ε L_grad L_A M_SV0 M_SV1 M_F0 M_F1 κ h_minus h_plus δ_clock : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hδ_nn : 0 ≤ δ_clock) (hhm_nn : 0 ≤ h_minus) (hhp_nn : 0 ≤ h_plus)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hLg_nn : 0 ≤ L_grad) (hLA_nn : 0 ≤ L_A)
    (hMw_le : (R_Ω * (L_grad + 2 * L_A) + 1) * ε ≤ 1 / 2)
    (hMSV0_nn : 0 ≤ M_SV0) (hMSV1_nn : 0 ≤ M_SV1)
    (hMF0_nn : 0 ≤ M_F0) (hMF1_nn : 0 ≤ M_F1)
    (hκ : κ ≠ 1) {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {h₁ h₂ h₁_harm h₂_harm : AnisoMatR 3}
    {A₁ A₂ A₁_coul A₂_coul v₁ v₂ : R3 → R3} {φ₁ φ₂ : R3 → ℝ}
    (hh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₁ z i j))
    (hh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₂ z i j))
    (hh₁_symm : ∀ z : R3, (h₁ z).IsSymm) (hh₂_symm : ∀ z : R3, (h₂ z).IsSymm)
    (hsupp_h₁ : ∀ z : R3, R_0 < ‖z‖ → h₁ z = 0)
    (hsupp_h₂ : ∀ z : R3, R_0 < ‖z‖ → h₂ z = 0)
    (hA₁_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₁ z k))
    (hA₂_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₂ z k))
    (hsupp_A₁ : ∀ z : R3, R_0 < ‖z‖ → A₁ z = 0)
    (hsupp_A₂ : ∀ z : R3, R_0 < ‖z‖ → A₂ z = 0)
    (hh₁h_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₁_harm z i j))
    (hh₂h_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₂_harm z i j))
    (hsupp_h₁h : ∀ z : R3, R_0 < ‖z‖ → h₁_harm z = 0)
    (hsupp_h₂h : ∀ z : R3, R_0 < ‖z‖ → h₂_harm z = 0)
    (hA₁c_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₁_coul z k))
    (hA₂c_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₂_coul z k))
    (hsupp_A₁c : ∀ z : R3, R_0 < ‖z‖ → A₁_coul z = 0)
    (hsupp_A₂c : ∀ z : R3, R_0 < ‖z‖ → A₂_coul z = 0)
    (hv₁_cd : ∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => v₁ z k))
    (hv₂_cd : ∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => v₂ z k))
    (hφ₁_cd : ContDiff ℝ (2 : ℕ∞) φ₁) (hφ₂_cd : ContDiff ℝ (2 : ℕ∞) φ₂)
    (hdecomp_h₁ : ∀ z : R3, h₁ z = h₁_harm z + symGrad3D v₁ z)
    (hdecomp_h₂ : ∀ z : R3, h₂ z = h₂_harm z + symGrad3D v₂ z)
    (hdecomp_A₁ : ∀ z : R3, A₁ z = A₁_coul z + grad3D φ₁ z)
    (hdecomp_A₂ : ∀ z : R3, A₂ z = A₂_coul z + grad3D φ₂ z)
    (hgauge₁ : IsKappaHarmonicCoulombGauge3D κ h₁_harm A₁_coul)
    (hgauge₂ : IsKappaHarmonicCoulombGauge3D κ h₂_harm A₂_coul)
    (hh₁_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₁ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hh₂_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₂ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQ₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ h₁) z w| ≤ (L_grad * ε) * ‖w‖)
    (hQ₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ h₂) z w| ≤ (L_grad * ε) * ‖w‖)
    (hSV₁_bd : ∀ (z : R3) (i j : Fin 3), |saintVenantSol3D h₁ z i j| ≤ M_SV0)
    (hSV₂_bd : ∀ (z : R3) (i j : Fin 3), |saintVenantSol3D h₂ z i j| ≤ M_SV0)
    (hSV₁_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D h₁ y i j) z| ≤ M_SV1)
    (hSV₂_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D h₂ y i j) z| ≤ M_SV1)
    (hA₁_bd : ∀ z : R3, ‖A₁ z‖ ≤ ε) (hA₂_bd : ∀ z : R3, ‖A₂ z‖ ≤ ε)
    (hA₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => ⟪θ, A₁ y⟫) z w| ≤ (L_A * ε) * ‖w‖)
    (hA₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => ⟪θ, A₂ y⟫) z w| ≤ (L_A * ε) * ‖w‖)
    (hF₁_bd : ∀ (z : R3) (i j : Fin 3), |curl3D A₁ z i j| ≤ M_F0)
    (hF₂_bd : ∀ (z : R3) (i j : Fin 3), |curl3D A₂ z i j| ≤ M_F0)
    (hF₁_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => curl3D A₁ y i j) z| ≤ M_F1)
    (hF₂_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => curl3D A₂ y i j) z| ≤ M_F1)
    {P_minus : Fin M_minus → R3} {Q_plus : Fin M_plus → R3}
    (hP_in : ∀ i : Fin M_minus, P_minus i ∈ Metric.closedBall (0 : R3) R_Ω)
    (hQ_in : ∀ j : Fin M_plus, Q_plus j ∈ Metric.closedBall (0 : R3) R_Ω)
    (hP_mesh : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∃ i : Fin M_minus, ‖p - P_minus i‖ ≤ h_minus)
    (hQ_mesh : ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap, ∃ j : Fin M_plus, ‖q - Q_plus j‖ ≤ h_plus)
    (hfwd_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) A₁ (P_minus i) (Q_plus j) -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) A₂ (P_minus i) (Q_plus j)| ≤ δ_clock)
    (hrev_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) A₁ (Q_plus j) (P_minus i) -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) A₂ (Q_plus j) (P_minus i)| ≤ δ_clock)
    (hη_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * (δ_clock + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          24 * R_Ω * (5 + 9 * (R_Ω * (L_grad + 2 * L_A) + 1) ^ 2) * ε ^ 2))
    (hη_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * (δ_clock + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          24 * R_Ω * (5 + 9 * (R_Ω * (L_grad + 2 * L_A) + 1) ^ 2) * ε ^ 2) < 1) :
    let α := min (1 / 2 : ℝ) (η_dir / 4)
    let N := Nat.ceil (32 / α)
    let θ_α := (1 / (2 : ℝ)) ^ N
    let L := 3 * R_0
    let δ_disc := δ_clock + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)
    let C_cal := 5 + 9 * (R_Ω * (L_grad + 2 * L_A) + 1) ^ 2
    let η_disc := (2048 * R_0 ^ 2 / α ^ 2) * (2 * δ_disc + 24 * R_Ω * C_cal * ε ^ 2)
    let A_SV := (1 + (2 * M_SV0 + 1) * L ^ 3) * (1 + (θ_α / (4 * L)) ^ 4)
    let C_SV := 9 * (((A_SV ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (26 / (3 * θ_α)) ^ 13) +
      (192 * L ^ 5 * M_SV1 ^ 2) / θ_α ^ 2)
    let A_F := (1 + (2 * M_F0 + 1) * L ^ 3) * (1 + (θ_α / (4 * L)))
    let C_F := 9 * (((A_F ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (14 / (3 * θ_α)) ^ 7) +
      (192 * L ^ 5 * M_F1 ^ 2) / θ_α ^ 2)
    let K_κ := 2 + (6 * κ ^ 2) / (1 - κ) ^ 2
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h₁_harm z i j - h₂_harm z i j) ^ 2) ≤
      6561 * R_0 ^ 8 * K_κ * (C_SV / (Real.log (1 / η_disc)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3,
        ∫ z : R3, (dR3 a (fun y => h₁_harm y i j - h₂_harm y i j) z) ^ 2) ≤
      729 * R_0 ^ 6 * K_κ * (C_SV / (Real.log (1 / η_disc)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (fun y => h₁_harm y i j - h₂_harm y i j)) z) ^ 2) ≤
      81 * R_0 ^ 4 * K_κ * (C_SV / (Real.log (1 / η_disc)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (fun y => h₁_harm y i j - h₂_harm y i j))) z) ^ 2) ≤
      9 * R_0 ^ 2 * K_κ * (C_SV / (Real.log (1 / η_disc)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (dR3 d (fun y => h₁_harm y i j - h₂_harm y i j)))) z) ^ 2) ≤
      K_κ * (C_SV / (Real.log (1 / η_disc)) ^ 2)) ∧
    ((∑ k : Fin 3, ∫ z : R3, (A₁_coul z k - A₂_coul z k) ^ 2) ≤
      ((9 / 2 : ℝ) * R_0 ^ 2 * C_F) / (Real.log (1 / η_disc)) ^ 2) ∧
    ((∑ a : Fin 3, ∑ k : Fin 3, ∫ z : R3, (dR3 a (fun y => A₁_coul y k - A₂_coul y k) z) ^ 2) ≤
      ((1 / 2 : ℝ) * C_F) / (Real.log (1 / η_disc)) ^ 2) := by
  intro α N θ_α L δ_disc C_cal η_disc A_SV C_SV A_F C_F K_κ
  -- Step 1: Transfer discrete transceiver data to continuous patch data on ungauged (h_m, A_m):
  obtain ⟨hfwd_cont, hrev_cont⟩ := discrete_array_to_continuous_patch_randersDist_3D
    hε_nn hε_le
    (fun i j => (hh₁_cd i j).continuous) (fun i j => (hh₂_cd i j).continuous)
    (fun k => (hA₁_cd k).continuous) (fun k => (hA₂_cd k).continuous)
    hh₁_op hh₂_op hA₁_bd hA₂_bd hP_in hQ_in hP_mesh hQ_mesh hfwd_disc hrev_disc
  have hδ_disc_nn : 0 ≤ δ_disc := by
    have hK_nn : 0 ≤ Real.sqrt (1 + ε) + ε := add_nonneg (Real.sqrt_nonneg _) hε_nn
    dsimp only [δ_disc]; positivity
  -- Step 2: Obtain gauge-free Saint-Venant and curl L² bounds on ungauged (h₁ - h₂, A₁ - A₂):
  obtain ⟨hdisj, hSV_L2, hcurl_L2⟩ := randers_disjoint_patch_simultaneous_log_stability_3D
    hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le hδ_disc_nn hε_nn hε_le
    hLg_nn hLA_nn hMw_le hMSV0_nn hMSV1_nn hMF0_nn hMF1_nn hθ₀
    hh₁_cd hh₂_cd hh₁_symm hh₂_symm hsupp_h₁ hsupp_h₂
    hh₁_op hh₂_op hQ₁_lip hQ₂_lip hSV₁_bd hSV₂_bd hSV₁_d hSV₂_d
    hA₁_cd hA₂_cd hsupp_A₁ hsupp_A₂ hA₁_bd hA₂_bd hA₁_lip hA₂_lip
    hF₁_bd hF₂_bd hF₁_d hF₂_d hfwd_cont hrev_cont hη_pos hη_lt1
  -- Step 3: Gauge-invariance D_SV(h_m_harm) = D_SV(h_m) and curl(A_m_coul) = curl(A_m):
  have hsg_cd4 : ∀ {v : R3 → R3}, (∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => v z k)) →
      ∀ i j : Fin 3, ContDiff ℝ (4 : ℕ∞) (fun z => symGrad3D v z i j) :=
    fun {v} hv i j => by
      unfold symGrad3D
      exact contDiff_const.mul
        ((contDiff_nat_dR3 (m := 4) i ((hv j) : ContDiff ℝ ((4 + 1 : ℕ) : ℕ∞) _)).add
          (contDiff_nat_dR3 (m := 4) j ((hv i) : ContDiff ℝ ((4 + 1 : ℕ) : ℕ∞) _)))
  have hSV_h1 : ∀ z : R3, saintVenantSol3D h₁_harm z = saintVenantSol3D h₁ z := fun z => by
    have hsub_eq : h₁_harm = fun y => h₁ y - symGrad3D v₁ y :=
      funext fun y => eq_sub_of_add_eq (hdecomp_h₁ y).symm
    rw [hsub_eq, saintVenantSol3D_sub
      (fun r s => (hh₁_cd r s).of_le (by norm_num)) (hsg_cd4 hv₁_cd) z,
      saintVenantSol3D_symGrad3D_eq_zero hv₁_cd z, sub_zero]
  have hSV_h2 : ∀ z : R3, saintVenantSol3D h₂_harm z = saintVenantSol3D h₂ z := fun z => by
    have hsub_eq : h₂_harm = fun y => h₂ y - symGrad3D v₂ y :=
      funext fun y => eq_sub_of_add_eq (hdecomp_h₂ y).symm
    rw [hsub_eq, saintVenantSol3D_sub
      (fun r s => (hh₂_cd r s).of_le (by norm_num)) (hsg_cd4 hv₂_cd) z,
      saintVenantSol3D_symGrad3D_eq_zero hv₂_cd z, sub_zero]
  have hgr_cd1 : ∀ {φ : R3 → ℝ}, ContDiff ℝ (2 : ℕ∞) φ →
      ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => grad3D φ z k) := fun {φ} hφ k => by
    have heq : (fun z : R3 => grad3D φ z k) = dR3 k φ := funext fun z => grad3D_apply φ z k
    rw [heq]; exact contDiff_nat_dR3 (m := 1) k (hφ : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) φ)
  have hcurl_A1 : ∀ (z : R3) (i j : Fin 3), curl3D A₁_coul z i j = curl3D A₁ z i j :=
    fun z i j => by
      have hsub_eq : A₁_coul = fun y => A₁ y - grad3D φ₁ y :=
        funext fun y => eq_sub_of_add_eq (hdecomp_A₁ y).symm
      rw [hsub_eq, MovingMediumAcousticBoundaryRigidity3D.curl3D_sub
        (fun k => (hA₁_cd k).of_le (by norm_num)) (hgr_cd1 hφ₁_cd) z i j,
        curl3D_grad3D_eq_zero hφ₁_cd z, Matrix.zero_apply, sub_zero]
  have hcurl_A2 : ∀ (z : R3) (i j : Fin 3), curl3D A₂_coul z i j = curl3D A₂ z i j :=
    fun z i j => by
      have hsub_eq : A₂_coul = fun y => A₂ y - grad3D φ₂ y :=
        funext fun y => eq_sub_of_add_eq (hdecomp_A₂ y).symm
      rw [hsub_eq, MovingMediumAcousticBoundaryRigidity3D.curl3D_sub
        (fun k => (hA₂_cd k).of_le (by norm_num)) (hgr_cd1 hφ₂_cd) z i j,
        curl3D_grad3D_eq_zero hφ₂_cd z, Matrix.zero_apply, sub_zero]
  -- Step 4: Coercivity on hd_harm := h₁_harm - h₂_harm and Bd_coul := A₁_coul - A₂_coul:
  let hd : AnisoMatR 3 := fun z => h₁_harm z - h₂_harm z
  have hhd_cd5 : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => hd z i j) :=
    fun i j => (hh₁h_cd i j).sub (hh₂h_cd i j)
  have hhd_supp : ∀ z : R3, R_0 < ‖z‖ → hd z = 0 :=
    fun z hz => by change h₁_harm z - h₂_harm z = 0; rw [hsupp_h₁h z hz, hsupp_h₂h z hz, sub_self]
  have hhd_supp_ij : ∀ (i j : Fin 3) (z : R3), R_0 < ‖z‖ → hd z i j = 0 :=
    fun i j z hz => by
      change (h₁_harm z - h₂_harm z) i j = 0; rw [hsupp_h₁h z hz, hsupp_h₂h z hz]; simp
  have hhd_gauge : IsKappaHarmonicGauge3D κ hd :=
    isKappaHarmonicGauge3D_sub
      (fun i j => (hh₁h_cd i j).of_le (by norm_num))
      (fun i j => (hh₂h_cd i j).of_le (by norm_num))
      hgauge₁.1 hgauge₂.1
  have hbih_le := kappa_harmonic_biharmonic_L2_le_saintVenant_L2_3D
    hR0_pos hκ hhd_cd5 hhd_supp hhd_gauge
  have hSV_sum_eq : (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (saintVenantSol3D hd z i j) ^ 2) =
      ∑ i : Fin 3, ∑ j : Fin 3,
        ∫ z : R3, (saintVenantSol3D h₁ z i j - saintVenantSol3D h₂ z i j) ^ 2 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      integral_congr_ae (Eventually.of_forall fun z => by
        dsimp only
        have h1 := saintVenantSol3D_sub
          (fun r s => (hh₁h_cd r s).of_le (by norm_num))
          (fun r s => (hh₂h_cd r s).of_le (by norm_num)) z
        rw [congrFun (congrFun h1 i) j]
        change (saintVenantSol3D h₁_harm z i j - saintVenantSol3D h₂_harm z i j) ^ 2 = _
        rw [hSV_h1 z, hSV_h2 z])
  rw [hSV_sum_eq] at hbih_le
  have hbih_bound : (∑ i : Fin 3, ∑ j : Fin 3,
        ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2) ≤
      K_κ * (C_SV / (Real.log (1 / η_disc)) ^ 2) :=
    hbih_le.trans (mul_le_mul_of_nonneg_left hSV_L2 (by positivity))
  have hjet := fun i j : Fin 3 =>
    full_H4_sobolev_jet_le_biharmonic_L2_3D hR0_pos (hhd_cd5 i j) (hhd_supp_ij i j)
  have hm0 : (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h₁_harm z i j - h₂_harm z i j) ^ 2) ≤
      6561 * R_0 ^ 8 * K_κ * (C_SV / (Real.log (1 / η_disc)) ^ 2) := by
    calc (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h₁_harm z i j - h₂_harm z i j) ^ 2)
        ≤ ∑ i : Fin 3, ∑ j : Fin 3, (6561 * R_0 ^ 8 *
            ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hjet i j).1
      _ = 6561 * R_0 ^ 8 * (∑ i : Fin 3, ∑ j : Fin 3,
            ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ 6561 * R_0 ^ 8 * (K_κ * (C_SV / (Real.log (1 / η_disc)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbih_bound (by positivity)
      _ = 6561 * R_0 ^ 8 * K_κ * (C_SV / (Real.log (1 / η_disc)) ^ 2) := by ring
  have hm1 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3,
        ∫ z : R3, (dR3 a (fun y => h₁_harm y i j - h₂_harm y i j) z) ^ 2) ≤
      729 * R_0 ^ 6 * K_κ * (C_SV / (Real.log (1 / η_disc)) ^ 2) := by
    calc (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3,
            ∫ z : R3, (dR3 a (fun y => h₁_harm y i j - h₂_harm y i j) z) ^ 2)
        ≤ ∑ i : Fin 3, ∑ j : Fin 3, (729 * R_0 ^ 6 *
            ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hjet i j).2.1
      _ = 729 * R_0 ^ 6 * (∑ i : Fin 3, ∑ j : Fin 3,
            ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ 729 * R_0 ^ 6 * (K_κ * (C_SV / (Real.log (1 / η_disc)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbih_bound (by positivity)
      _ = 729 * R_0 ^ 6 * K_κ * (C_SV / (Real.log (1 / η_disc)) ^ 2) := by ring
  have hm2 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (fun y => h₁_harm y i j - h₂_harm y i j)) z) ^ 2) ≤
      81 * R_0 ^ 4 * K_κ * (C_SV / (Real.log (1 / η_disc)) ^ 2) := by
    calc (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
            ∫ z : R3, (dR3 a (dR3 b (fun y => h₁_harm y i j - h₂_harm y i j)) z) ^ 2)
        ≤ ∑ i : Fin 3, ∑ j : Fin 3, (81 * R_0 ^ 4 *
            ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hjet i j).2.2.1
      _ = 81 * R_0 ^ 4 * (∑ i : Fin 3, ∑ j : Fin 3,
            ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ 81 * R_0 ^ 4 * (K_κ * (C_SV / (Real.log (1 / η_disc)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbih_bound (by positivity)
      _ = 81 * R_0 ^ 4 * K_κ * (C_SV / (Real.log (1 / η_disc)) ^ 2) := by ring
  have hm3 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (fun y => h₁_harm y i j - h₂_harm y i j))) z) ^ 2) ≤
      9 * R_0 ^ 2 * K_κ * (C_SV / (Real.log (1 / η_disc)) ^ 2) := by
    calc (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
            ∫ z : R3, (dR3 a (dR3 b (dR3 c (fun y => h₁_harm y i j - h₂_harm y i j))) z) ^ 2)
        ≤ ∑ i : Fin 3, ∑ j : Fin 3, (9 * R_0 ^ 2 *
            ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hjet i j).2.2.2.1
      _ = 9 * R_0 ^ 2 * (∑ i : Fin 3, ∑ j : Fin 3,
            ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ 9 * R_0 ^ 2 * (K_κ * (C_SV / (Real.log (1 / η_disc)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbih_bound (by positivity)
      _ = 9 * R_0 ^ 2 * K_κ * (C_SV / (Real.log (1 / η_disc)) ^ 2) := by ring
  have hm4 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (dR3 d (fun y => h₁_harm y i j - h₂_harm y i j)))) z) ^ 2) ≤
      K_κ * (C_SV / (Real.log (1 / η_disc)) ^ 2) := by
    have heq4 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          ∫ z : R3,
            (dR3 a (dR3 b (dR3 c (dR3 d (fun y => h₁_harm y i j - h₂_harm y i j)))) z) ^ 2) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hjet i j).2.2.2.2
    rw [heq4]
    exact hbih_bound
  let Bd : R3 → R3 := fun z => A₁_coul z - A₂_coul z
  have hBd_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => Bd z k) :=
    fun k => (hA₁c_cd k).sub (hA₂c_cd k)
  have hBd_supp : ∀ z : R3, R_0 < ‖z‖ → Bd z = 0 :=
    fun z hz => by change A₁_coul z - A₂_coul z = 0; rw [hsupp_A₁c z hz, hsupp_A₂c z hz, sub_self]
  have hBd_div0 : ∀ z : R3, divVec3D Bd z = 0 := fun z => by
    rw [divVec3D_sub (fun k => (hA₁c_cd k).of_le (by norm_num))
      (fun k => (hA₂c_cd k).of_le (by norm_num)) z, hgauge₁.2 z, hgauge₂.2 z, sub_self]
  obtain ⟨hBd_H1, hBd_L2⟩ :=
    solenoidal_vec_L2_and_H1_le_curl3D_L2 hR0_pos hBd_cd hBd_supp hBd_div0
  have hcurl_Bd_eq : (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D Bd z i j) ^ 2) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D A₁ z i j - curl3D A₂ z i j) ^ 2 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      integral_congr_ae (Eventually.of_forall fun z => by
        dsimp only
        rw [MovingMediumAcousticBoundaryRigidity3D.curl3D_sub
          (fun k => (hA₁c_cd k).of_le (by norm_num))
          (fun k => (hA₂c_cd k).of_le (by norm_num)) z i j,
          hcurl_A1 z i j, hcurl_A2 z i j])
  rw [hcurl_Bd_eq] at hBd_H1 hBd_L2
  have hA_L2 : (∑ k : Fin 3, ∫ z : R3, (A₁_coul z k - A₂_coul z k) ^ 2) ≤
      ((9 / 2 : ℝ) * R_0 ^ 2 * C_F) / (Real.log (1 / η_disc)) ^ 2 := by
    calc (∑ k : Fin 3, ∫ z : R3, (A₁_coul z k - A₂_coul z k) ^ 2)
        ≤ ((9 / 2 : ℝ) * R_0 ^ 2) *
            ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D A₁ z i j - curl3D A₂ z i j) ^ 2 := hBd_L2
      _ ≤ ((9 / 2 : ℝ) * R_0 ^ 2) * (C_F / (Real.log (1 / η_disc)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcurl_L2 (by positivity)
      _ = ((9 / 2 : ℝ) * R_0 ^ 2 * C_F) / (Real.log (1 / η_disc)) ^ 2 := by ring
  have hA_H1 :
      (∑ a : Fin 3, ∑ k : Fin 3, ∫ z : R3, (dR3 a (fun y => A₁_coul y k - A₂_coul y k) z) ^ 2) ≤
      ((1 / 2 : ℝ) * C_F) / (Real.log (1 / η_disc)) ^ 2 := by
    calc (∑ a : Fin 3, ∑ k : Fin 3, ∫ z : R3, (dR3 a (fun y => A₁_coul y k - A₂_coul y k) z) ^ 2)
        = (1 / 2 : ℝ) *
            ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D A₁ z i j - curl3D A₂ z i j) ^ 2 := hBd_H1
      _ ≤ (1 / 2 : ℝ) * (C_F / (Real.log (1 / η_disc)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcurl_L2 (by norm_num)
      _ = ((1 / 2 : ℝ) * C_F) / (Real.log (1 / η_disc)) ^ 2 := by ring
  exact ⟨hdisj, hm0, hm1, hm2, hm3, hm4, hA_L2, hA_H1⟩

/-- **Exact Ungauged Diffeomorphism × `U(1)` Quotient Uniqueness (`h₁ - h₂ = symGrad3D (v₁ - v₂)`
and `A₁ - A₂ = grad3D (φ₁ - φ₂)` Everywhere on `ℝ³`):** -/
theorem ungauged_randers_disjoint_patch_exact_gauge_equivalence_3D
    {R_0 η_dir κ : ℝ} (hR0_pos : 0 < R_0) (hη_dir_pos : 0 < η_dir) (hκ : κ ≠ 1)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {h₁ h₂ h₁_harm h₂_harm : AnisoMatR 3}
    {A₁ A₂ A₁_coul A₂_coul v₁ v₂ : R3 → R3} {φ₁ φ₂ : R3 → ℝ}
    (hh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₁ z i j))
    (hh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₂ z i j))
    (hh₁_symm : ∀ z : R3, (h₁ z).IsSymm) (hh₂_symm : ∀ z : R3, (h₂ z).IsSymm)
    (hsupp_h₁ : ∀ z : R3, R_0 < ‖z‖ → h₁ z = 0)
    (hsupp_h₂ : ∀ z : R3, R_0 < ‖z‖ → h₂ z = 0)
    (hA₁_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₁ z k))
    (hA₂_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₂ z k))
    (hsupp_A₁ : ∀ z : R3, R_0 < ‖z‖ → A₁ z = 0)
    (hsupp_A₂ : ∀ z : R3, R_0 < ‖z‖ → A₂ z = 0)
    (hh₁h_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₁_harm z i j))
    (hh₂h_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₂_harm z i j))
    (hsupp_h₁h : ∀ z : R3, R_0 < ‖z‖ → h₁_harm z = 0)
    (hsupp_h₂h : ∀ z : R3, R_0 < ‖z‖ → h₂_harm z = 0)
    (hA₁c_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₁_coul z k))
    (hA₂c_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₂_coul z k))
    (hsupp_A₁c : ∀ z : R3, R_0 < ‖z‖ → A₁_coul z = 0)
    (hsupp_A₂c : ∀ z : R3, R_0 < ‖z‖ → A₂_coul z = 0)
    (hv₁_cd : ∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => v₁ z k))
    (hv₂_cd : ∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => v₂ z k))
    (hφ₁_cd : ContDiff ℝ (2 : ℕ∞) φ₁) (hφ₂_cd : ContDiff ℝ (2 : ℕ∞) φ₂)
    (hdecomp_h₁ : ∀ z : R3, h₁ z = h₁_harm z + symGrad3D v₁ z)
    (hdecomp_h₂ : ∀ z : R3, h₂ z = h₂_harm z + symGrad3D v₂ z)
    (hdecomp_A₁ : ∀ z : R3, A₁ z = A₁_coul z + grad3D φ₁ z)
    (hdecomp_A₂ : ∀ z : R3, A₂ z = A₂_coul z + grad3D φ₂ z)
    (hgauge₁ : IsKappaHarmonicCoulombGauge3D κ h₁_harm A₁_coul)
    (hgauge₂ : IsKappaHarmonicCoulombGauge3D κ h₂_harm A₂_coul)
    (hcap_eq2 : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      rayTransform2 (realAnisoToSymTensor2 h₁) x θ =
        rayTransform2 (realAnisoToSymTensor2 h₂) x θ)
    (hcap_eq1 : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      rayTransform1 A₁ x θ = rayTransform1 A₂ x θ) :
    (∀ (z : R3) (i j : Fin 3),
      h₁_harm z i j = h₂_harm z i j ∧
      h₁ z i j - h₂ z i j = symGrad3D (fun y => v₁ y - v₂ y) z i j) ∧
    (∀ z : R3,
      A₁_coul z = A₂_coul z ∧
      A₁ z - A₂ z = grad3D (fun y => φ₁ y - φ₂ y) z) := by
  obtain ⟨hSV_eq, hcurl_eq, -⟩ := randers_disjoint_patch_quotient_uniqueness_3D
    hR0_pos hη_dir_pos hθ₀ hh₁_cd hh₂_cd hh₁_symm hh₂_symm hsupp_h₁ hsupp_h₂
    hA₁_cd hA₂_cd hsupp_A₁ hsupp_A₂ hcap_eq2 hcap_eq1
  -- Show h₁_harm = h₂_harm via kappa_harmonic_biharmonic_L2_le_saintVenant_L2_3D + coercivity:
  have hsg_cd4 : ∀ {v : R3 → R3}, (∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => v z k)) →
      ∀ i j : Fin 3, ContDiff ℝ (4 : ℕ∞) (fun z => symGrad3D v z i j) :=
    fun {v} hv i j => by
      unfold symGrad3D
      exact contDiff_const.mul
        ((contDiff_nat_dR3 (m := 4) i ((hv j) : ContDiff ℝ ((4 + 1 : ℕ) : ℕ∞) _)).add
          (contDiff_nat_dR3 (m := 4) j ((hv i) : ContDiff ℝ ((4 + 1 : ℕ) : ℕ∞) _)))
  let hd : AnisoMatR 3 := fun z => h₁_harm z - h₂_harm z
  have hhd_cd5 : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => hd z i j) :=
    fun i j => (hh₁h_cd i j).sub (hh₂h_cd i j)
  have hhd_supp : ∀ z : R3, R_0 < ‖z‖ → hd z = 0 :=
    fun z hz => by change h₁_harm z - h₂_harm z = 0; rw [hsupp_h₁h z hz, hsupp_h₂h z hz, sub_self]
  have hhd_gauge : IsKappaHarmonicGauge3D κ hd :=
    isKappaHarmonicGauge3D_sub
      (fun i j => (hh₁h_cd i j).of_le (by norm_num))
      (fun i j => (hh₂h_cd i j).of_le (by norm_num))
      hgauge₁.1 hgauge₂.1
  have hSV_hd0 : ∀ (z : R3) (i j : Fin 3), (saintVenantSol3D hd z i j) ^ 2 = 0 := fun z i j => by
    have h1 := saintVenantSol3D_sub
      (fun r s => (hh₁h_cd r s).of_le (by norm_num))
      (fun r s => (hh₂h_cd r s).of_le (by norm_num)) z
    have hh1_sub : h₁_harm = fun y => h₁ y - symGrad3D v₁ y :=
      funext fun y => eq_sub_of_add_eq (hdecomp_h₁ y).symm
    have hh2_sub : h₂_harm = fun y => h₂ y - symGrad3D v₂ y :=
      funext fun y => eq_sub_of_add_eq (hdecomp_h₂ y).symm
    have hs1 : saintVenantSol3D h₁_harm z = saintVenantSol3D h₁ z := by
      rw [hh1_sub, saintVenantSol3D_sub
        (fun r s => (hh₁_cd r s).of_le (by norm_num)) (hsg_cd4 hv₁_cd) z,
        saintVenantSol3D_symGrad3D_eq_zero hv₁_cd z, sub_zero]
    have hs2 : saintVenantSol3D h₂_harm z = saintVenantSol3D h₂ z := by
      rw [hh2_sub, saintVenantSol3D_sub
        (fun r s => (hh₂_cd r s).of_le (by norm_num)) (hsg_cd4 hv₂_cd) z,
        saintVenantSol3D_symGrad3D_eq_zero hv₂_cd z, sub_zero]
    rw [congrFun (congrFun h1 i) j]
    change (saintVenantSol3D h₁_harm z i j - saintVenantSol3D h₂_harm z i j) ^ 2 = 0
    rw [hs1, hs2, hSV_eq z, sub_self, zero_pow two_ne_zero]
  have hbih_le := kappa_harmonic_biharmonic_L2_le_saintVenant_L2_3D
    hR0_pos hκ hhd_cd5 hhd_supp hhd_gauge
  simp_rw [hSV_hd0, integral_zero, Finset.sum_const_zero, mul_zero] at hbih_le
  have hh_harm_eq : ∀ (z : R3) (i j : Fin 3), h₁_harm z i j = h₂_harm z i j := fun z i j => by
    have hbih_ij_le : ∫ y : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun u => hd u i j)) y) ^ 2 ≤
        0 :=
      ((Finset.single_le_sum
        (f := fun s : Fin 3 =>
          ∫ y : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun u => hd u i s)) y) ^ 2)
        (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum
        (f := fun r : Fin 3 => ∑ s : Fin 3,
          ∫ y : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun u => hd u r s)) y) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
        (Finset.mem_univ i))).trans hbih_le
    have hcoerc := biharmonic_coercivity_L2_3D hR0_pos ((hhd_cd5 i j).of_le (by norm_num))
      (fun y hy => by
        change (h₁_harm y - h₂_harm y) i j = 0; rw [hsupp_h₁h y hy, hsupp_h₂h y hy]; simp)
    have h0_le : ∫ y : R3, (hd y i j) ^ 2 ≤ 0 :=
      hcoerc.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hbih_ij_le)
    have hint0 : ∫ y : R3, (hd y i j) ^ 2 = 0 :=
      le_antisymm h0_le (integral_nonneg fun _ => sq_nonneg _)
    have hcs : HasCompactSupport (fun y : R3 => (hd y i j) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun y hy => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          exact hy (by
            change ((h₁_harm y - h₂_harm y) i j) ^ 2 = 0
            rw [hsupp_h₁h y (not_le.mp hgt), hsupp_h₂h y (not_le.mp hgt)]; simp)
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _)
      (((hhd_cd5 i j).continuous.pow 2).integrable_of_hasCompactSupport hcs)).mp hint0
    have hpt := ((hhd_cd5 i j).continuous.pow 2).ae_eq_iff_eq volume continuous_const |>.mp hae
    have hz0 : (h₁_harm z i j - h₂_harm z i j) ^ 2 = 0 := congrFun hpt z
    linarith [sq_eq_zero_iff.mp hz0]
  -- Show A₁_coul = A₂_coul via solenoidal_vec_L2_and_H1_le_curl3D_L2:
  have hgr_cd1 : ∀ {φ : R3 → ℝ}, ContDiff ℝ (2 : ℕ∞) φ →
      ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => grad3D φ z k) := fun {φ} hφ k => by
    have heq : (fun z : R3 => grad3D φ z k) = dR3 k φ := funext fun z => grad3D_apply φ z k
    rw [heq]; exact contDiff_nat_dR3 (m := 1) k (hφ : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) φ)
  let Bd : R3 → R3 := fun z => A₁_coul z - A₂_coul z
  have hBd_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => Bd z k) :=
    fun k => (hA₁c_cd k).sub (hA₂c_cd k)
  have hBd_supp : ∀ z : R3, R_0 < ‖z‖ → Bd z = 0 :=
    fun z hz => by change A₁_coul z - A₂_coul z = 0; rw [hsupp_A₁c z hz, hsupp_A₂c z hz, sub_self]
  have hBd_div0 : ∀ z : R3, divVec3D Bd z = 0 := fun z => by
    rw [divVec3D_sub (fun k => (hA₁c_cd k).of_le (by norm_num))
      (fun k => (hA₂c_cd k).of_le (by norm_num)) z, hgauge₁.2 z, hgauge₂.2 z, sub_self]
  obtain ⟨-, hBd_L2⟩ := solenoidal_vec_L2_and_H1_le_curl3D_L2 hR0_pos hBd_cd hBd_supp hBd_div0
  have hcurl_Bd0 : ∀ (z : R3) (i j : Fin 3), (curl3D Bd z i j) ^ 2 = 0 := fun z i j => by
    have hA1_sub : A₁_coul = fun y => A₁ y - grad3D φ₁ y :=
      funext fun y => eq_sub_of_add_eq (hdecomp_A₁ y).symm
    have hA2_sub : A₂_coul = fun y => A₂ y - grad3D φ₂ y :=
      funext fun y => eq_sub_of_add_eq (hdecomp_A₂ y).symm
    have hc1 : curl3D A₁_coul z i j = curl3D A₁ z i j := by
      rw [hA1_sub, MovingMediumAcousticBoundaryRigidity3D.curl3D_sub
        (fun k => (hA₁_cd k).of_le (by norm_num)) (hgr_cd1 hφ₁_cd) z i j,
        curl3D_grad3D_eq_zero hφ₁_cd z, Matrix.zero_apply, sub_zero]
    have hc2 : curl3D A₂_coul z i j = curl3D A₂ z i j := by
      rw [hA2_sub, MovingMediumAcousticBoundaryRigidity3D.curl3D_sub
        (fun k => (hA₂_cd k).of_le (by norm_num)) (hgr_cd1 hφ₂_cd) z i j,
        curl3D_grad3D_eq_zero hφ₂_cd z, Matrix.zero_apply, sub_zero]
    rw [MovingMediumAcousticBoundaryRigidity3D.curl3D_sub
      (fun k => (hA₁c_cd k).of_le (by norm_num))
      (fun k => (hA₂c_cd k).of_le (by norm_num)) z i j,
      hc1, hc2, hcurl_eq z, sub_self, zero_pow two_ne_zero]
  simp_rw [hcurl_Bd0, integral_zero, Finset.sum_const_zero, mul_zero] at hBd_L2
  have hA_coul_eq : ∀ z : R3, A₁_coul z = A₂_coul z := fun z => by
    ext k
    have hk_le : ∫ y : R3, (Bd y k) ^ 2 ≤ 0 :=
      (Finset.single_le_sum (f := fun j : Fin 3 => ∫ y : R3, (Bd y j) ^ 2)
        (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ k)).trans hBd_L2
    have hk0 : ∫ y : R3, (Bd y k) ^ 2 = 0 :=
      le_antisymm hk_le (integral_nonneg fun _ => sq_nonneg _)
    have hcs : HasCompactSupport (fun y : R3 => (Bd y k) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun y hy => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          exact hy (by change (Bd y k) ^ 2 = 0; rw [hBd_supp y (not_le.mp hgt)]; simp)
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _)
      (((hBd_cd k).continuous.pow 2).integrable_of_hasCompactSupport hcs)).mp hk0
    have hpt := ((hBd_cd k).continuous.pow 2).ae_eq_iff_eq volume continuous_const |>.mp hae
    have hz0 : (A₁_coul z k - A₂_coul z k) ^ 2 = 0 := congrFun hpt z
    linarith [sq_eq_zero_iff.mp hz0]
  refine ⟨fun z i j => ⟨hh_harm_eq z i j, ?_⟩, fun z => ⟨hA_coul_eq z, ?_⟩⟩
  · have h1 := congrFun (congrFun (hdecomp_h₁ z) i) j
    have h2 := congrFun (congrFun (hdecomp_h₂ z) i) j
    change h₁ z i j = h₁_harm z i j + symGrad3D v₁ z i j at h1
    change h₂ z i j = h₂_harm z i j + symGrad3D v₂ z i j at h2
    rw [h1, h2, hh_harm_eq z i j]
    unfold symGrad3D
    have hdi : dR3 i (fun y => (v₁ y - v₂ y) j) z =
        dR3 i (fun y => v₁ y j) z - dR3 i (fun y => v₂ y j) z :=
      dR3_sub_apply (((hv₁_cd j).of_le (by norm_num)).differentiable one_ne_zero)
        (((hv₂_cd j).of_le (by norm_num)).differentiable one_ne_zero) i z
    have hdj : dR3 j (fun y => (v₁ y - v₂ y) i) z =
        dR3 j (fun y => v₁ y i) z - dR3 j (fun y => v₂ y i) z :=
      dR3_sub_apply (((hv₁_cd i).of_le (by norm_num)).differentiable one_ne_zero)
        (((hv₂_cd i).of_le (by norm_num)).differentiable one_ne_zero) j z
    rw [hdi, hdj]; ring
  · rw [hdecomp_A₁ z, hdecomp_A₂ z, hA_coul_eq z]
    ext k
    simp only [PiLp.sub_apply, PiLp.add_apply, grad3D_apply]
    have hdk : dR3 k (fun y => φ₁ y - φ₂ y) z = dR3 k φ₁ z - dR3 k φ₂ z :=
      dR3_sub_apply ((hφ₁_cd.of_le (by norm_num)).differentiable one_ne_zero)
        ((hφ₂_cd.of_le (by norm_num)).differentiable one_ne_zero) k z
    rw [hdk]; ring

/-! ## Section 3: Complete 4-Fold Obstruction Suite & Non-Vacuous Grand Master Witness -/

/-- **Complete 4-Fold Boundary Rigidity Sharpness & Obstruction Suite in `ℝ³`:**
Unifies all four fundamental breakdown mechanisms of 3D boundary rigidity in a single theorem:
1. **Non-Simple Trapping-Shell Obstruction:** violating near-flat simplicity (`3 * R_0 ≤ R_Ω`)
   yields two distinct `C^∞_c(B(0, R_0))` conformal metrics `g₁ ≠ g₂` (`0 < ∫ (c₁ - c₂)²`) with
   identical `riemDist` across the **entire** boundary `sphere 0 R_Ω × sphere 0 R_Ω`!
2. **Critical `κ = 1` Potential-Hessian Diffeomorphism Phase Transition:** `h_pot ≠ 0` satisfies
   `IsKappaHarmonicGauge3D 1 h_pot` with `saintVenantSol3D h_pot ≡ 0` and `rayTransform2 h_pot ≡ 0`!
3. **Non-Coulomb Longitudinal `U(1)` Vector Potential Obstruction:** `A_pot ≠ 0` (`div A_pot ≠ 0`)
   satisfies `curl3D A_pot ≡ 0` and `rayTransform1 A_pot ≡ 0`!
4. **Universal Finite-Sensor Under-Sampling (`δ = 0`) Exact Invisibility:** for **every** fixed
   finite transceiver set `S : Finset (R3 × R3)` on `closedBall 0 R_Ω` and `0 < ε ≤ 1 / 4`, there
   exists a near-flat conformal metric `g_alias = (1 + c_alias) I₃ ≠ I₃` (`D_SV(c_alias I₃) ≠ 0`)
   agreeing **with zero error (`δ = 0`)** with flat Euclidean space at every `(p, q) ∈ S`! -/
theorem anisotropic_randers_boundary_rigidity_3D_fourfold_obstruction_suite
    {R_0 R_Ω ε : ℝ} (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4)
    (S : Finset (R3 × R3))
    (hS_in : ∀ e ∈ S,
      e.1 ∈ Metric.closedBall (0 : R3) R_Ω ∧ e.2 ∈ Metric.closedBall (0 : R3) R_Ω) :
    (∃ c₁ c₂ : R3 → ℝ,
      (∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) c₁ ∧ ContDiff ℝ ((m : ℕ) : ℕ∞) c₂) ∧
      (∀ z : R3, R_0 < ‖z‖ → c₁ z = 0 ∧ c₂ z = 0) ∧
      0 < (∫ z : R3, (c₁ z - c₂ z) ^ 2) ∧
      (∀ p ∈ Metric.sphere (0 : R3) R_Ω, ∀ q ∈ Metric.sphere (0 : R3) R_Ω,
        riemDist (Metric.closedBall (0 : R3) R_Ω)
            (fun z => (1 + c₁ z) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) p q =
          riemDist (Metric.closedBall (0 : R3) R_Ω)
            (fun z => (1 + c₂ z) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) p q)) ∧
    (∃ (h_pot : AnisoMatR 3) (A_pot : R3 → R3),
      IsKappaHarmonicGauge3D 1 h_pot ∧
      (∃ (z : R3) (i : Fin 3), h_pot z i i ≠ 0) ∧
      A_pot 0 0 = 1 ∧
      (∃ z : R3, divVec3D A_pot z ≠ 0) ∧
      (∀ z : R3, saintVenantSol3D h_pot z = 0 ∧ curl3D A_pot z = 0) ∧
      (∀ (θ x : R3), ‖θ‖ = 1 → ⟪θ, x⟫ = 0 →
        rayTransform2 (realAnisoToSymTensor2 h_pot) x θ = 0 ∧
        rayTransform1 A_pot x θ = 0)) ∧
    (∃ (c_alias : R3 → ℝ) (z_star : R3),
      (∀ z : R3, 0 ≤ c_alias z ∧ c_alias z ≤ ε) ∧
      c_alias z_star = ε / 2 ∧
      (∃ y : R3, saintVenantSol3D (conformalAniso3D c_alias) y ≠ 0) ∧
      (∀ e ∈ S,
        let Ω := Metric.closedBall (0 : R3) R_Ω
        riemDist Ω (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + conformalAniso3D c_alias z)
            e.1 e.2 = ‖e.2 - e.1‖ ∧
        randersBoundaryDist3D Ω
            (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + conformalAniso3D c_alias z) 0 e.1 e.2 =
          ‖e.2 - e.1‖)) := by
  obtain ⟨c₁, c₂, hc₁_cd, hc₂_cd, _, hc_supp, _, _, hL2_pos, hfull_eq⟩ :=
    nonsimple_conformal_full_boundary_rigidity_counterexample_3D hR0_pos hR0_core
  obtain ⟨h_pot, A_pot, _, _, _, _, hgauge1, hh_ne, hA00, hdiv_ne, hcurv0, hray0⟩ :=
    dual_randers_kappa_one_and_longitudinal_gauge_obstruction_3D hR0_pos
  obtain ⟨c_alias, z_star, _, _, hc_bds, hc_zs, hSV_ne, hexact⟩ :=
    finite_sensor_array_exact_invisibility_obstruction_3D
      hR0_pos hR0_core hε_pos hε_le S hS_in
  exact ⟨⟨c₁, c₂, fun m => ⟨hc₁_cd m, hc₂_cd m⟩, hc_supp, hL2_pos, hfull_eq⟩,
    ⟨h_pot, A_pot, hgauge1, hh_ne, hA00, hdiv_ne, hcurv0, hray0⟩,
    ⟨c_alias, z_star, hc_bds, hc_zs, hSV_ne,
      fun e heS => ⟨(hexact e heS).1, (hexact e heS).2.2.1⟩⟩⟩

/-- **Non-Vacuous Strict Minimum-Norm Sharafutdinov–Helmholtz Gauge-Orbit Witness:**
Constructs a `C^∞_c(B(0, R_0))` doubly-solenoidal 9-parameter pair `(h_sol, A_sol)` together with
non-trivial `C^∞_c(B(0, R_0))` pure-gauge shifts `(symGrad3D v_g, grad3D φ_g)` demonstrating
**strict `L²(ℝ³)` norm increase** along both gauge fibers:
`‖h_sol‖²_{L²} < ‖h_sol + symGrad3D v_g‖²_{L²}` and
`‖A_sol‖²_{L²} < ‖A_sol + grad3D φ_g‖²_{L²}`, while leaving `(D_SV, curl)` unchanged! -/
theorem concrete_ungauged_quotient_minimum_norm_witness_3D
    {R_0 R_Ω ε : ℝ} (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) :
    ∃ (h_sol : AnisoMatR 3) (A_sol v_g : R3 → R3) (φ_g : R3 → ℝ),
      IsDoublySolenoidalRandersGauge3D h_sol A_sol ∧
      (∃ z : R3, h_sol z 0 2 ≠ 0) ∧
      curl3D A_sol 0 0 1 ≠ 0 ∧
      (∀ z : R3,
        saintVenantSol3D (fun y => h_sol y + symGrad3D v_g y) z = saintVenantSol3D h_sol z ∧
        curl3D (fun y => A_sol y + grad3D φ_g y) z = curl3D A_sol z) ∧
      ((∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h_sol z i j) ^ 2) <
        ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h_sol z i j + symGrad3D v_g z i j) ^ 2) ∧
      ((∑ k : Fin 3, ∫ z : R3, (A_sol z k) ^ 2) <
        ∑ k : Fin 3, ∫ z : R3, (A_sol z k + grad3D φ_g z k) ^ 2) := by
  obtain ⟨h_sol, A_sol, _, _, _, _, _, _,
      _, _, _, _, _, _, _,
      hh_cd, hA_cd, hh_symm, hsupp_hA, _, hgauge, _, hz02, hcurl_ne, _, _, _, _, _, _, _⟩ :=
    concrete_full_randers_9param_harmonic_coulomb_witness_3D hR0_pos hR0_core hε_pos hε_le
  have hh_sol0 : ∀ (z : R3) (j : Fin 3), divAniso3D h_sol z j = 0 := fun z j => by
    have hg0 := (hgauge 0).1 z j
    rwa [zero_mul] at hg0
  let φ_g : R3 → ℝ := fun z => z 0 * airyCutoff3D R_0 z
  let v_g : R3 → R3 := grad3D φ_g
  obtain ⟨hv_cd, hv_supp, hv00, -, -, -, -, -⟩ :=
    concrete_randers_gauge_vs_field_dichotomy_witness_3D hR0_pos
  have hcut_cd : ∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) (airyCutoff3D R_0) := fun m => by
    have hproj : ∀ k : Fin 3, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun w : R3 => w k) := fun k =>
      (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff
    have hsum := contDiff_finsetSum3D Finset.univ fun k _ => (hproj k).pow 2
    unfold airyCutoff3D
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hsum).div_const _)
  have hφ_cd : ∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) φ_g := fun m =>
    ((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).mul (hcut_cd m)
  have hφ_supp : ∀ z : R3, R_0 < ‖z‖ → φ_g z = 0 := fun z hz => by
    have hcut0 : airyCutoff3D R_0 z = 0 := by
      unfold airyCutoff3D
      apply Real.smoothTransition.zero_of_nonpos
      rw [← norm_sq_R3_eq_sum, div_nonpos_iff]
      right; refine ⟨?_, by positivity⟩
      have hsq := pow_lt_pow_left₀ hz hR0_pos.le two_ne_zero
      nlinarith [hR0_pos, hsq]
    dsimp only [φ_g]; rw [hcut0, mul_zero]
  have hvg_supp : ∀ z : R3, R_0 < ‖z‖ → v_g z = 0 := hv_supp
  -- Strict positivity ∫ (grad3D φ_g 0)^2 > 0 via grad3D φ_g 0 0 = 1:
  have hgrad_pos : 0 < ∑ k : Fin 3, ∫ z : R3, (grad3D φ_g z k) ^ 2 := by
    have h0_pos : 0 < ∫ z : R3, (v_g z 0) ^ 2 := by
      have hcs : HasCompactSupport (fun z : R3 => (v_g z 0) ^ 2) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
          fun z hz => by
            rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
            exact hz (by change (v_g z 0) ^ 2 = 0; rw [hvg_supp z (not_le.mp hgt)]; simp)
      have hint : Integrable (fun z : R3 => (v_g z 0) ^ 2) volume :=
        (((hv_cd 0 0).continuous).pow 2).integrable_of_hasCompactSupport hcs
      refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun heq0 => ?_
      have hae := (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ => sq_nonneg _) hint).mp heq0.symm
      have hpt := (((hv_cd 0 0).continuous).pow 2).ae_eq_iff_eq volume continuous_const |>.mp hae
      have hz0 : v_g 0 0 = 0 := sq_eq_zero_iff.mp (congrFun hpt 0)
      linarith [hv00]
    exact h0_pos.trans_le
      (Finset.single_le_sum (f := fun k : Fin 3 => ∫ z : R3, (grad3D φ_g z k) ^ 2)
        (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ 0))
  -- Strict positivity ∑_{i, j} ∫ (symGrad3D v_g)_{ij}^2 > 0 (otherwise Hess φ_g = 0 → v_g = 0):
  have hsym_pos : 0 < ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (symGrad3D v_g z i j) ^ 2 := by
    have hsg_eq_hess : ∀ (z : R3) (i j : Fin 3), symGrad3D v_g z i j = dR3 i (dR3 j φ_g) z :=
      fun z i j => by
        unfold symGrad3D
        have h1 : (fun y : R3 => v_g y j) = dR3 j φ_g := funext fun y => grad3D_apply φ_g y j
        have h2 : (fun y : R3 => v_g y i) = dR3 i φ_g := funext fun y => grad3D_apply φ_g y i
        rw [h1, h2, dR3_comm_of_contDiff_two (hφ_cd 2) j i z]
        ring
    simp_rw [hsg_eq_hess]
    rw [hessian_L2_eq_laplacian_L2_3D hR0_pos (hφ_cd 3) hφ_supp]
    have hgrad_le := grad_L2_le_nine_R0_sq_laplacian_L2_3D hR0_pos (hφ_cd 2) hφ_supp
    have hgrad_sum_eq : (∑ k : Fin 3, ∫ z : R3, (dR3 k φ_g z) ^ 2) =
        ∑ k : Fin 3, ∫ z : R3, (grad3D φ_g z k) ^ 2 :=
      Finset.sum_congr rfl fun k _ => by simp_rw [grad3D_apply]
    rw [hgrad_sum_eq] at hgrad_le
    by_contra hnot_pos
    have hlap_le0 : ∫ z : R3, (lapAnisoScalar3D φ_g z) ^ 2 ≤ 0 := not_lt.mp hnot_pos
    have h9_le0 : 9 * R_0 ^ 2 * ∫ z : R3, (lapAnisoScalar3D φ_g z) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hlap_le0
    linarith
  have hpyth_A := (helmholtz_solenoidal_grad_L2_pythagoras_3D hR0_pos
    (fun k => hA_cd 1 k) (hφ_cd 2) (fun z hz => (hsupp_hA z hz).2) hφ_supp (hgauge 0).2).1
  have hpyth_h := (sharafutdinov_solenoidal_symGrad_L2_pythagoras_3D hR0_pos
    (fun i j => hh_cd 1 i j) hh_symm (fun k => hv_cd 2 k)
    (fun z hz => (hsupp_hA z hz).1) hvg_supp hh_sol0).1
  have hsg_cd4 : ∀ i j : Fin 3, ContDiff ℝ (4 : ℕ∞) (fun z => symGrad3D v_g z i j) :=
    fun i j => by
      unfold symGrad3D
      exact contDiff_const.mul
        ((contDiff_nat_dR3 (m := 4) i ((hv_cd 5 j) : ContDiff ℝ ((4 + 1 : ℕ) : ℕ∞) _)).add
          (contDiff_nat_dR3 (m := 4) j ((hv_cd 5 i) : ContDiff ℝ ((4 + 1 : ℕ) : ℕ∞) _)))
  refine ⟨h_sol, A_sol, v_g, φ_g, hgauge 0, hz02, hcurl_ne, fun z => ⟨?_, ?_⟩, ?_, ?_⟩
  · have hsub : h_sol = fun y => (h_sol y + symGrad3D v_g y) - symGrad3D v_g y :=
      funext fun y => by simp
    have hsum_cd4 : ∀ r s : Fin 3,
        ContDiff ℝ (4 : ℕ∞) (fun z => (h_sol z + symGrad3D v_g z) r s) :=
      fun r s => (hh_cd 4 r s).add (hsg_cd4 r s)
    have h1 := saintVenantSol3D_sub (h₁ := fun y => h_sol y + symGrad3D v_g y)
      hsum_cd4 hsg_cd4 z
    rw [← hsub] at h1
    rw [h1, saintVenantSol3D_symGrad3D_eq_zero (fun k => hv_cd 5 k) z, sub_zero]
  · ext i j
    have hsub : A_sol = fun y => (A_sol y + grad3D φ_g y) - grad3D φ_g y :=
      funext fun y => by simp
    have hsumA_cd1 : ∀ k : Fin 3,
        ContDiff ℝ (1 : ℕ∞) (fun z => (A_sol z + grad3D φ_g z) k) :=
      fun k => (hA_cd 1 k).add (hv_cd 1 k)
    have hgrad_cd1 : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => grad3D φ_g z k) :=
      fun k => hv_cd 1 k
    have h1 := MovingMediumAcousticBoundaryRigidity3D.curl3D_sub
      (A₁ := fun y => A_sol y + grad3D φ_g y) (A₂ := grad3D φ_g)
      hsumA_cd1 hgrad_cd1 z i j
    rw [← hsub] at h1
    rw [h1, curl3D_grad3D_eq_zero (hφ_cd 2) z, Matrix.zero_apply, sub_zero]
  · linarith
  · linarith

end MathlibExt.Analysis.Scattering.AnisotropicBoundaryRigidityGrandMasterClosure3D
