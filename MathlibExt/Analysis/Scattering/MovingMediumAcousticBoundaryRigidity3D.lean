/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonSimpleBoundaryRigidityObstruction3D

/-!
# 3D Moving-Medium Acoustic & Incompressible Optical-Wind Exact Zero-Gauge Boundary Rigidity

Rung 7 of `BDRY-RIGIDITY-3D-PARTIAL`: resolves the exact zero-gauge 3D moving-fluid acoustic
tomography / stationary conformally-flat spacetime boundary rigidity problem (Stefanov–Uhlmann,
Oksanen–Salo–Stefanov–Uhlmann) on `Ω = closedBall 0 R_Ω ⊂ ℝ³` from strictly disjoint source and
receiver boundary caps `Γ_- × Γ_+` (`Γ_- ∩ Γ_+ = ∅`).

For a moving compressible/incompressible fluid with conformal acoustic metric
`g_m(z) = (1 + c_m(z)) I₃` and incompressible wind velocity `W_m : ℝ³ → ℝ³` (`divVec3D W_m = 0`)
governed by the Randers Finsler acoustic travel-time functional
`randersBoundaryDist3D Ω ((1 + c_m) • 1) W_m p q`:

1. **Exact 3D Gaffney–Friedrichs / Helmholtz–Hodge `L²` Identity (`Section 1`):**
   - `ibp_single_dR3_3D` & `ibp_mixed_partial_3D`: compact-support integration by parts on `ℝ³`
     via axis-aligned Fubini on `boxSetND e3 (3 * R_0)` + `dR3_comm_of_contDiff_two`, proving
     `∫ (∂_i v)(∂_j u) = ∫ (∂_j v)(∂_i u)` for all `C²` `u, v` supported in `closedBall 0 R_0`.
   - `curl3D_L2_eq_two_grad_L2_sub_two_divVec3D_L2`:
     `∑_{i,j} ∫ (curl3D B · i j)² = 2 ∑_{i,j} ∫ (∂_i B_j)² - 2 ∫ (divVec3D B)²`.
   - `solenoidal_vec_L2_and_H1_le_curl3D_L2`: when `divVec3D B = 0`, `curl3D B` controls the
     full `H¹` gradient seminorm **isometrically** (`∑_{i,j} ∫ (∂_i B_j)² = (1 / 2) ∑_{i,j} ∫
     (curl3D B)_{ij}²`) and the full vector `L²` norm (`∑_j ∫ (B_j)² ≤ (9 / 2) R_0² ∑_{i,j} ∫
     (curl3D B)_{ij}²`) with **zero `U(1)` gauge quotient and zero derivative loss**!
2. **Simultaneous Zero-Gauge Sound-Speed & Wind-Velocity Disjoint-Patch Log-Stability & Pointwise
   Uniqueness (`Section 2`):**
   - `moving_medium_disjoint_patch_simultaneous_log_stability_3D`: forward and reversed acoustic
     travel times across disjoint antipodal caps `Γ_- × Γ_+` simultaneously bound
     `‖c₁ - c₂‖_{L²(ℝ³)}²`, `‖W₁ - W₂‖_{L²(ℝ³)}²`, and `‖∇(W₁ - W₂)‖_{L²(ℝ³)}²` by
     `O(1 / (log(1 / η_eff))²)` with zero gauge fixing!
   - `moving_medium_disjoint_patch_exact_uniqueness_3D`: exact pointwise recovery `c₁ z = c₂ z`
     **and** `W₁ z = W₂ z` for all `z ∈ ℝ³`!
3. **Non-Vacuous `C^∞_c(B(0, R_0))` Solenoidal Vortex-Wind + Sound-Speed Witness (`Section 3`):**
   - `solenoidalVortexRaw3D` & `concrete_moving_medium_vortex_witness_3D`: explicit `C^∞_c`
     axisymmetric vortex field `(-z₁ ψ(‖z‖²), z₀ ψ(‖z‖²), 0)` satisfying `divVec3D W_wit ≡ 0`
     **everywhere on `ℝ³`** (`curl3D W_wit 0 0 1 ≠ 0`) together with `c_wit 0 ≠ 0` and all
     near-flat calibration hypotheses!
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

namespace MathlibExt.Analysis.Scattering.MovingMediumAcousticBoundaryRigidity3D

/-! ## Section 1: 3D Vector Divergence & Exact Gaffney–Friedrichs / Helmholtz–Hodge `L²` Identity -/

/-- 3D vector divergence `div W (z) = ∑_{k=0}^2 ∂_k W_k(z)`. -/
noncomputable def divVec3D (W : R3 → R3) (z : R3) : ℝ :=
  ∑ k : Fin 3, dR3 k (fun y => W y k) z

lemma contDiff_divVec3D {m : ℕ} {W : R3 → R3}
    (hW : ∀ k : Fin 3, ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) (fun z => W z k)) :
    ContDiff ℝ ((m : ℕ) : ℕ∞) (divVec3D W) := by
  unfold divVec3D
  exact contDiff_finsetSum3D Finset.univ fun k _ => contDiff_nat_dR3 (m := m) k (hW k)

lemma divVec3D_sub {W₁ W₂ : R3 → R3}
    (hW₁ : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => W₁ z k))
    (hW₂ : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => W₂ z k)) (z : R3) :
    divVec3D (fun y => W₁ y - W₂ y) z = divVec3D W₁ z - divVec3D W₂ z := by
  unfold divVec3D
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfun : (fun y : R3 => (W₁ y - W₂ y) k) = fun y => W₁ y k - W₂ y k :=
    funext fun _ => rfl
  rw [hfun]
  exact dR3_sub_apply ((hW₁ k).differentiable one_ne_zero)
    ((hW₂ k).differentiable one_ne_zero) k z

/-- Compact-support single-derivative 3D integration by parts:
`∫ z : R3, f z * dR3 k g z = -∫ z : R3, dR3 k f z * g z` whenever `f, g` are `C¹` and `f`
vanishes outside `closedBall 0 R_0` (`0 < R_0`). -/
theorem ibp_single_dR3_3D {R_0 : ℝ} (hR0 : 0 < R_0) (k : Fin 3)
    {f g : R3 → ℝ} (hf_cd : ContDiff ℝ (1 : ℕ∞) f) (hg_cd : ContDiff ℝ (1 : ℕ∞) g)
    (hf_supp : ∀ z : R3, R_0 < ‖z‖ → f z = 0) :
    ∫ z : R3, f z * dR3 k g z = -∫ z : R3, dR3 k f z * g z := by
  set L : ℝ := 3 * R_0
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hdf_c : Continuous (dR3 k f) :=
    (contDiff_nat_dR3 (m := 0) k (hf_cd : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) f)).continuous
  have hdg_c : Continuous (dR3 k g) :=
    (contDiff_nat_dR3 (m := 0) k (hg_cd : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) g)).continuous
  have hf_box : ∀ z : R3, z ∉ boxSetND e3 L → f z = 0 :=
    fun z hz => hf_supp z (norm_gt_of_notMem_three_box_3D hR0 hz)
  have hdf_box : ∀ z : R3, z ∉ boxSetND e3 L → dR3 k f z = 0 :=
    fun z hz => dR3_eq_zero_of_outside hf_supp k (norm_gt_of_notMem_three_box_3D hR0 hz)
  have h1 : ∫ z : R3, f z * dR3 k g z = ∫ x in boxSetND e3 L, f x * dR3 k g x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hf_box x hx, zero_mul]).symm
  have h2 : ∫ z : R3, dR3 k f z * g z = ∫ x in boxSetND e3 L, dR3 k f x * g x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hdf_box x hx, zero_mul]).symm
  rw [h1, h2,
    integral_boxSet3DR_eq_iterated hL_pos k (f := fun x => f x * dR3 k g x)
      (hf_cd.continuous.mul hdg_c),
    integral_boxSet3DR_eq_iterated hL_pos k (f := fun x => dR3 k f x * g x)
      (hdf_c.mul hg_cd.continuous),
    ← integral_neg]
  refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
  have hbp_c : Continuous (fun s : ℝ => boxPoint e3 k s y) := by
    have hfun : (fun s : ℝ => boxPoint e3 k s y) = fun s => boxPoint e3 k 0 y + s • e3 k :=
      funext fun s => boxPoint_eq_add_smul (m := 2) e3 k s y
    rw [hfun]; exact continuous_const.add (continuous_id.smul continuous_const)
  have hprod_hd : ∀ s : ℝ,
      HasDerivAt (fun t : ℝ => f (boxPoint e3 k t y) * g (boxPoint e3 k t y))
        (dR3 k f (boxPoint e3 k s y) * g (boxPoint e3 k s y) +
          f (boxPoint e3 k s y) * dR3 k g (boxPoint e3 k s y)) s := fun s =>
    (hasDerivAt_real_comp_boxPoint3D k hf_cd y s).mul
      (hasDerivAt_real_comp_boxPoint3D k hg_cd y s)
  have hint_a : IntervalIntegrable
      (fun s : ℝ => dR3 k f (boxPoint e3 k s y) * g (boxPoint e3 k s y))
      volume (-L / 2) (L / 2) :=
    ((hdf_c.comp hbp_c).mul (hg_cd.continuous.comp hbp_c)).intervalIntegrable (-L / 2) (L / 2)
  have hint_b : IntervalIntegrable
      (fun s : ℝ => f (boxPoint e3 k s y) * dR3 k g (boxPoint e3 k s y))
      volume (-L / 2) (L / 2) :=
    ((hf_cd.continuous.comp hbp_c).mul (hdg_c.comp hbp_c)).intervalIntegrable (-L / 2) (L / 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hprod_hd s) (hint_a.add hint_b)
  have hhi : f (boxPoint e3 k (L / 2) y) = 0 :=
    hf_supp _ (norm_gt_boxPoint_face_three_R0 hR0 k y (by
      dsimp only [L]; rw [abs_of_pos (by positivity)]))
  have hlo : f (boxPoint e3 k (-L / 2) y) = 0 :=
    hf_supp _ (norm_gt_boxPoint_face_three_R0 hR0 k y (by
      dsimp only [L]; rw [neg_div, abs_neg, abs_of_pos (by positivity)]))
  rw [hhi, hlo, zero_mul, zero_mul, sub_zero, intervalIntegral.integral_add hint_a hint_b] at hftc
  linarith

/-- **3D Mixed-Partial Integration by Parts (`∫ (∂_i v)(∂_j u) = ∫ (∂_j v)(∂_i u)`):**
For any `C²` functions `u, v : R3 → ℝ` vanishing outside `closedBall 0 R_0` (`0 < R_0`) and any
`i, j : Fin 3`, `∫ z : R3, dR3 i v z * dR3 j u z = ∫ z : R3, dR3 j v z * dR3 i u z`. -/
theorem ibp_mixed_partial_3D {R_0 : ℝ} (hR0 : 0 < R_0) (i j : Fin 3)
    {u v : R3 → ℝ} (hu_cd : ContDiff ℝ (2 : ℕ∞) u) (hv_cd : ContDiff ℝ (2 : ℕ∞) v)
    (hu_supp : ∀ z : R3, R_0 < ‖z‖ → u z = 0)
    (hv_supp : ∀ z : R3, R_0 < ‖z‖ → v z = 0) :
    ∫ z : R3, dR3 i v z * dR3 j u z = ∫ z : R3, dR3 j v z * dR3 i u z := by
  have hdu_j : ContDiff ℝ (1 : ℕ∞) (dR3 j u) :=
    contDiff_nat_dR3 (m := 1) j (hu_cd : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) u)
  have hdu_i : ContDiff ℝ (1 : ℕ∞) (dR3 i u) :=
    contDiff_nat_dR3 (m := 1) i (hu_cd : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) u)
  have hdu_j_supp : ∀ z : R3, R_0 < ‖z‖ → dR3 j u z = 0 :=
    fun z hz => dR3_eq_zero_of_outside hu_supp j hz
  have hstep1 : ∫ z : R3, dR3 j u z * dR3 i v z = -∫ z : R3, dR3 i (dR3 j u) z * v z :=
    ibp_single_dR3_3D hR0 i hdu_j (hv_cd.of_le (by norm_num)) hdu_j_supp
  have hstep2 : ∫ z : R3, v z * dR3 j (dR3 i u) z = -∫ z : R3, dR3 j v z * dR3 i u z :=
    ibp_single_dR3_3D hR0 j (hv_cd.of_le (by norm_num)) hdu_i hv_supp
  have hcomm : (∫ z : R3, dR3 i (dR3 j u) z * v z) = ∫ z : R3, v z * dR3 j (dR3 i u) z := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [dR3_comm_of_contDiff_two hu_cd i j z, mul_comm]
  have hmul_c : (∫ z : R3, dR3 i v z * dR3 j u z) = ∫ z : R3, dR3 j u z * dR3 i v z :=
    integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  linarith

/-- **Exact 3D Gaffney–Friedrichs / Helmholtz–Hodge `L²` Identity:**
For every `C²` vector field `B : R3 → R3` vanishing outside `closedBall 0 R_0` (`0 < R_0`):
`∑_{i,j} ∫ (curl3D B z i j)² = 2 * ∑_{i,j} ∫ (dR3 i (B · j) z)² - 2 * ∫ (divVec3D B z)²`! -/
theorem curl3D_L2_eq_two_grad_L2_sub_two_divVec3D_L2 {R_0 : ℝ} (hR0 : 0 < R_0)
    {B : R3 → R3} (hB_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => B z k))
    (hsupp : ∀ z : R3, R_0 < ‖z‖ → B z = 0) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D B z i j) ^ 2 =
      2 * (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (dR3 i (fun y => B y j) z) ^ 2) -
        2 * ∫ z : R3, (divVec3D B z) ^ 2 := by
  have hBs : ∀ (k : Fin 3) (z : R3), R_0 < ‖z‖ → B z k = 0 :=
    fun k z hz => by simp [hsupp z hz]
  have hd_c : ∀ i j : Fin 3, Continuous (dR3 i (fun y => B y j)) := fun i j =>
    (contDiff_nat_dR3 (m := 0) i
      ((hB_cd j).of_le (by norm_num) : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) _)).continuous
  have hd_s : ∀ (i j : Fin 3) (z : R3), R_0 < ‖z‖ → dR3 i (fun y => B y j) z = 0 :=
    fun i j z hz => dR3_eq_zero_of_outside (hBs j) i hz
  have hint_prod : ∀ (i₁ j₁ i₂ j₂ : Fin 3),
      Integrable (fun z : R3 =>
        dR3 i₁ (fun y => B y j₁) z * dR3 i₂ (fun y => B y j₂) z) volume :=
    fun i₁ j₁ i₂ j₂ => by
      have hcs : HasCompactSupport (fun z : R3 =>
          dR3 i₁ (fun y => B y j₁) z * dR3 i₂ (fun y => B y j₂) z) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
          fun z hz => by
            rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
            exact hz (by simp [hd_s i₁ j₁ z (not_le.mp hgt)])
      exact ((hd_c i₁ j₁).mul (hd_c i₂ j₂)).integrable_of_hasCompactSupport hcs
  have hint_sq : ∀ i j : Fin 3,
      Integrable (fun z : R3 => (dR3 i (fun y => B y j) z) ^ 2) volume := fun i j => by
    have heq : (fun z : R3 => (dR3 i (fun y => B y j) z) ^ 2) =
        fun z => dR3 i (fun y => B y j) z * dR3 i (fun y => B y j) z :=
      funext fun _ => sq _
    rw [heq]; exact hint_prod i j i j
  have hper_ij : ∀ i j : Fin 3,
      ∫ z : R3, (curl3D B z i j) ^ 2 =
        (∫ z : R3, (dR3 i (fun y => B y j) z) ^ 2) +
          (∫ z : R3, (dR3 j (fun y => B y i) z) ^ 2) -
          2 * ∫ z : R3, dR3 j (fun y => B y j) z * dR3 i (fun y => B y i) z := fun i j => by
    have hpt : (fun z : R3 => (curl3D B z i j) ^ 2) =
        fun z => ((dR3 i (fun y => B y j) z) ^ 2 + (dR3 j (fun y => B y i) z) ^ 2) -
          2 * (dR3 i (fun y => B y j) z * dR3 j (fun y => B y i) z) :=
      funext fun z => by unfold curl3D; ring
    have hsum_int : Integrable (fun z : R3 =>
        (dR3 i (fun y => B y j) z) ^ 2 + (dR3 j (fun y => B y i) z) ^ 2) volume :=
      (hint_sq i j).add (hint_sq j i)
    rw [hpt, integral_sub hsum_int ((hint_prod i j j i).const_mul 2),
      integral_add (hint_sq i j) (hint_sq j i), integral_const_mul,
      ibp_mixed_partial_3D hR0 i j (hB_cd i) (hB_cd j) (hBs i) (hBs j)]
  have hdiv_sq : ∫ z : R3, (divVec3D B z) ^ 2 =
      ∑ i : Fin 3, ∑ j : Fin 3,
        ∫ z : R3, dR3 j (fun y => B y j) z * dR3 i (fun y => B y i) z := by
    have hpt : (fun z : R3 => (divVec3D B z) ^ 2) =
        fun z => ∑ i : Fin 3, ∑ j : Fin 3,
          dR3 j (fun y => B y j) z * dR3 i (fun y => B y i) z :=
      funext fun z => by unfold divVec3D; simp only [Fin.sum_univ_three]; ring
    rw [hpt, conf_integral_finset_sum Finset.univ fun i _ =>
      conf_integrable_finset_sum Finset.univ fun j _ => hint_prod j j i i]
    exact Finset.sum_congr rfl fun i _ =>
      conf_integral_finset_sum Finset.univ fun j _ => hint_prod j j i i
  simp_rw [hper_ij]
  rw [hdiv_sq]
  simp only [Fin.sum_univ_three]
  ring

/-- **Direct Zero-Gauge Solenoidal `H¹` Isometry & `L²` Coercivity from `curl3D`:**
For every divergence-free (`∀ z, divVec3D B z = 0`) `C²` vector field `B : R3 → R3` supported in
`closedBall 0 R_0` (`0 < R_0`):
1. `∑_{i,j} ∫ (∂_i B_j)² = (1 / 2) * ∑_{i,j} ∫ (curl3D B · i j)²`, and
2. `∑_j ∫ (B_j)² ≤ ((9 / 2) * R_0²) * ∑_{i,j} ∫ (curl3D B · i j)²`! -/
theorem solenoidal_vec_L2_and_H1_le_curl3D_L2 {R_0 : ℝ} (hR0 : 0 < R_0)
    {B : R3 → R3} (hB_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => B z k))
    (hsupp : ∀ z : R3, R_0 < ‖z‖ → B z = 0)
    (hdiv0 : ∀ z : R3, divVec3D B z = 0) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (dR3 i (fun y => B y j) z) ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D B z i j) ^ 2) ∧
    (∑ j : Fin 3, ∫ z : R3, (B z j) ^ 2 ≤
      ((9 / 2 : ℝ) * R_0 ^ 2) *
        ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D B z i j) ^ 2) := by
  have hId := curl3D_L2_eq_two_grad_L2_sub_two_divVec3D_L2 hR0 hB_cd hsupp
  simp_rw [hdiv0, zero_pow two_ne_zero, integral_zero, mul_zero, sub_zero] at hId
  have hH1 : ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (dR3 i (fun y => B y j) z) ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D B z i j) ^ 2 := by
    linarith [hId]
  refine ⟨hH1, ?_⟩
  have hBs : ∀ (j : Fin 3) (z : R3), R_0 < ‖z‖ → B z j = 0 :=
    fun j z hz => by simp [hsupp z hz]
  have hpoinc_j : ∀ j : Fin 3,
      ∫ z : R3, (B z j) ^ 2 ≤
        (9 * R_0 ^ 2) * ∑ i : Fin 3, ∫ z : R3, (dR3 i (fun y => B y j) z) ^ 2 :=
    fun j => poincare_L2_le_grad_L2_3D hR0 ((hB_cd j).of_le (by norm_num)) (hBs j)
  calc ∑ j : Fin 3, ∫ z : R3, (B z j) ^ 2
      ≤ ∑ j : Fin 3, ((9 * R_0 ^ 2) * ∑ i : Fin 3, ∫ z : R3, (dR3 i (fun y => B y j) z) ^ 2) :=
        Finset.sum_le_sum fun j _ => hpoinc_j j
    _ = (9 * R_0 ^ 2) * ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (dR3 i (fun y => B y j) z) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = ((9 / 2 : ℝ) * R_0 ^ 2) *
          ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D B z i j) ^ 2 := by
        rw [hH1]; ring

/-! ## Section 2: Simultaneous Zero-Gauge Moving-Medium Sound-Speed & Wind-Velocity Disjoint-Patch
    Logarithmic `L²` / `H¹` Stability & Pointwise Uniqueness -/

lemma curl3D_sub {A₁ A₂ : R3 → R3}
    (hA₁ : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => A₁ z k))
    (hA₂ : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => A₂ z k)) (z : R3) (i j : Fin 3) :
    curl3D (fun y => A₁ y - A₂ y) z i j = curl3D A₁ z i j - curl3D A₂ z i j := by
  unfold curl3D
  have h1 : (fun y : R3 => (A₁ y - A₂ y) j) = fun y => A₁ y j - A₂ y j := funext fun _ => rfl
  have h2 : (fun y : R3 => (A₁ y - A₂ y) i) = fun y => A₁ y i - A₂ y i := funext fun _ => rfl
  rw [h1, h2,
    dR3_sub_apply ((hA₁ j).differentiable one_ne_zero) ((hA₂ j).differentiable one_ne_zero) i z,
    dR3_sub_apply ((hA₁ i).differentiable one_ne_zero) ((hA₂ i).differentiable one_ne_zero) j z]
  ring

/-- **Headline Simultaneous Zero-Gauge 3D Moving-Medium Acoustic Sound-Speed & Incompressible
Wind-Velocity Disjoint-Patch (`Γ_- ∩ Γ_+ = ∅`) Logarithmic `L²` & `H¹` Stability Theorem:**
For any two near-flat `C⁵` conformal sound-speed profiles `c₁, c₂ : R3 → ℝ` and `C²`
incompressible wind velocity fields `W₁, W₂ : R3 → R3` (`divVec3D W_m = 0`) supported in
`closedBall 0 R_0 ⊂ closedBall 0 R_Ω` (`3 * R_0 ≤ R_Ω`), forward and reversed Randers acoustic
travel-time discrepancy `≤ δ` across strictly disjoint antipodal boundary caps
`Γ_- = bdryCap3D R_Ω (-θ₀) η_cap` and `Γ_+ = bdryCap3D R_Ω θ₀ η_cap` simultaneously controls:
1. Sound-speed `L²(ℝ³)` error `∫ (c₁ - c₂)² ≤ ((19683 / 4) * R_0⁸ * C_SV) / (log(1 / η_eff))²`,
2. Wind-velocity `L²(ℝ³)` error `∑_k ∫ (W_{1,k} - W_{2,k})² ≤ ((9 / 2) * R_0² * C_F) /
   (log(1 / η_eff))²`, and
3. Wind-velocity `H¹(ℝ³)` gradient error `∑_{i,j} ∫ (∂_i (W_{1,j} - W_{2,j}))² ≤
   ((1 / 2) * C_F) / (log(1 / η_eff))²`,
**with zero diffeomorphism quotient and zero `U(1)` potential gauge ambiguity**! -/
theorem moving_medium_disjoint_patch_simultaneous_log_stability_3D
    {R_0 R_Ω η_dir η_cap ε L_grad L_A M_SV0 M_SV1 M_F0 M_F1 δ : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hδ_nn : 0 ≤ δ) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hLg_nn : 0 ≤ L_grad) (hLA_nn : 0 ≤ L_A)
    (hMw_le : (R_Ω * (L_grad + 2 * L_A) + 1) * ε ≤ 1 / 2)
    (hMSV0_nn : 0 ≤ M_SV0) (hMSV1_nn : 0 ≤ M_SV1)
    (hMF0_nn : 0 ≤ M_F0) (hMF1_nn : 0 ≤ M_F1)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {c₁ c₂ : R3 → ℝ} {W₁ W₂ : R3 → R3}
    (hc₁_cd : ContDiff ℝ (5 : ℕ∞) c₁) (hc₂_cd : ContDiff ℝ (5 : ℕ∞) c₂)
    (hsupp_c₁ : ∀ z : R3, R_0 < ‖z‖ → c₁ z = 0)
    (hsupp_c₂ : ∀ z : R3, R_0 < ‖z‖ → c₂ z = 0)
    (hc₁_bd : ∀ z : R3, |c₁ z| ≤ ε) (hc₂_bd : ∀ z : R3, |c₂ z| ≤ ε)
    (hc₁_lip : ∀ z w : R3, |fderiv ℝ c₁ z w| ≤ (L_grad * ε) * ‖w‖)
    (hc₂_lip : ∀ z w : R3, |fderiv ℝ c₂ z w| ≤ (L_grad * ε) * ‖w‖)
    (hSV₁_bd : ∀ (z : R3) (i j : Fin 3),
      |saintVenantSol3D (conformalAniso3D c₁) z i j| ≤ M_SV0)
    (hSV₂_bd : ∀ (z : R3) (i j : Fin 3),
      |saintVenantSol3D (conformalAniso3D c₂) z i j| ≤ M_SV0)
    (hSV₁_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D (conformalAniso3D c₁) y i j) z| ≤ M_SV1)
    (hSV₂_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D (conformalAniso3D c₂) y i j) z| ≤ M_SV1)
    (hW₁_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => W₁ z k))
    (hW₂_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => W₂ z k))
    (hsupp_W₁ : ∀ z : R3, R_0 < ‖z‖ → W₁ z = 0)
    (hsupp_W₂ : ∀ z : R3, R_0 < ‖z‖ → W₂ z = 0)
    (hdiv_W₁ : ∀ z : R3, divVec3D W₁ z = 0)
    (hdiv_W₂ : ∀ z : R3, divVec3D W₂ z = 0)
    (hW₁_bd : ∀ z : R3, ‖W₁ z‖ ≤ ε) (hW₂_bd : ∀ z : R3, ‖W₂ z‖ ≤ ε)
    (hW₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => ⟪θ, W₁ y⟫) z w| ≤ (L_A * ε) * ‖w‖)
    (hW₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => ⟪θ, W₂ y⟫) z w| ≤ (L_A * ε) * ‖w‖)
    (hF₁_bd : ∀ (z : R3) (i j : Fin 3), |curl3D W₁ z i j| ≤ M_F0)
    (hF₂_bd : ∀ (z : R3) (i j : Fin 3), |curl3D W₂ z i j| ≤ M_F0)
    (hF₁_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => curl3D W₁ y i j) z| ≤ M_F1)
    (hF₂_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => curl3D W₂ y i j) z| ≤ M_F1)
    (hfwd_data : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 + c₁ z) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) W₁ p q -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 + c₂ z) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) W₂ p q| ≤ δ)
    (hrev_data : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 + c₁ z) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) W₁ q p -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 + c₂ z) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) W₂ q p| ≤ δ)
    (hη_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ + 24 * R_Ω * (5 + 9 * (R_Ω * (L_grad + 2 * L_A) + 1) ^ 2) * ε ^ 2))
    (hη_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ + 24 * R_Ω * (5 + 9 * (R_Ω * (L_grad + 2 * L_A) + 1) ^ 2) * ε ^ 2) < 1) :
    let α := min (1 / 2 : ℝ) (η_dir / 4)
    let N := Nat.ceil (32 / α)
    let θ_α := (1 / (2 : ℝ)) ^ N
    let L := 3 * R_0
    let C_cal := 5 + 9 * (R_Ω * (L_grad + 2 * L_A) + 1) ^ 2
    let η_eff := (2048 * R_0 ^ 2 / α ^ 2) * (2 * δ + 24 * R_Ω * C_cal * ε ^ 2)
    let A_SV := (1 + (2 * M_SV0 + 1) * L ^ 3) * (1 + (θ_α / (4 * L)) ^ 4)
    let C_SV := 9 * (((A_SV ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (26 / (3 * θ_α)) ^ 13) +
      (192 * L ^ 5 * M_SV1 ^ 2) / θ_α ^ 2)
    let A_F := (1 + (2 * M_F0 + 1) * L ^ 3) * (1 + (θ_α / (4 * L)))
    let C_F := 9 * (((A_F ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (14 / (3 * θ_α)) ^ 7) +
      (192 * L ^ 5 * M_F1 ^ 2) / θ_α ^ 2)
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    (∫ z : R3, (c₁ z - c₂ z) ^ 2 ≤
      ((19683 / 4 : ℝ) * R_0 ^ 8 * C_SV) / (Real.log (1 / η_eff)) ^ 2) ∧
    (∑ k : Fin 3, ∫ z : R3, (W₁ z k - W₂ z k) ^ 2 ≤
      ((9 / 2 : ℝ) * R_0 ^ 2 * C_F) / (Real.log (1 / η_eff)) ^ 2) ∧
    (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (dR3 i (fun y => W₁ y j - W₂ y j) z) ^ 2 ≤
      ((1 / 2 : ℝ) * C_F) / (Real.log (1 / η_eff)) ^ 2) := by
  intro α N θ_α L C_cal η_eff A_SV C_SV A_F C_F
  have hQ₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ (conformalAniso3D c₁)) z w| ≤ (L_grad * ε) * ‖w‖ :=
    fun θ z w hθ => by rw [rayDirQuad_conformalAniso3D_eq hθ c₁]; exact hc₁_lip z w
  have hQ₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ (conformalAniso3D c₂)) z w| ≤ (L_grad * ε) * ‖w‖ :=
    fun θ z w hθ => by rw [rayDirQuad_conformalAniso3D_eq hθ c₂]; exact hc₂_lip z w
  have hfwd' : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + conformalAniso3D c₁ z) W₁ p q -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + conformalAniso3D c₂ z) W₂ p q| ≤ δ := by
    intro p hp q hq; simp_rw [one_add_conformalAniso3D_eq]; exact hfwd_data p hp q hq
  have hrev' : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + conformalAniso3D c₁ z) W₁ q p -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + conformalAniso3D c₂ z) W₂ q p| ≤ δ := by
    intro p hp q hq; simp_rw [one_add_conformalAniso3D_eq]; exact hrev_data p hp q hq
  obtain ⟨hdisj, hSV_L2, hcurl_L2⟩ := randers_disjoint_patch_simultaneous_log_stability_3D
    hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le hδ_nn hε_nn hε_le hLg_nn hLA_nn hMw_le
    hMSV0_nn hMSV1_nn hMF0_nn hMF1_nn hθ₀
    (contDiff_conformalAniso3D hc₁_cd) (contDiff_conformalAniso3D hc₂_cd)
    (conformalAniso3D_isSymm c₁) (conformalAniso3D_isSymm c₂)
    (fun _ hz => conformalAniso3D_eq_zero_of_outside hsupp_c₁ hz)
    (fun _ hz => conformalAniso3D_eq_zero_of_outside hsupp_c₂ hz)
    (conformalAniso3D_op_le hc₁_bd) (conformalAniso3D_op_le hc₂_bd)
    hQ₁_lip hQ₂_lip hSV₁_bd hSV₂_bd hSV₁_d hSV₂_d
    hW₁_cd hW₂_cd hsupp_W₁ hsupp_W₂ hW₁_bd hW₂_bd hW₁_lip hW₂_lip
    hF₁_bd hF₂_bd hF₁_d hF₂_d hfwd' hrev' hη_pos hη_lt1
  -- 1. Conformal scalar sound-speed L² bound via biharmonic coercivity:
  let cd : R3 → ℝ := fun z => c₁ z - c₂ z
  have hcd4 : ContDiff ℝ (4 : ℕ∞) cd := (hc₁_cd.sub hc₂_cd).of_le (by norm_num)
  have hcd_supp : ∀ z : R3, R_0 < ‖z‖ → cd z = 0 :=
    fun z hz => by simp [cd, hsupp_c₁ z hz, hsupp_c₂ z hz]
  have hbiharm := biharmonic_coercivity_L2_3D hR0_pos hcd4 hcd_supp
  have hbih2_int : Integrable
      (fun z : R3 => (lapAnisoScalar3D (lapAnisoScalar3D cd) z) ^ 2) volume := by
    have hc_lap2 : Continuous (lapAnisoScalar3D (lapAnisoScalar3D cd)) :=
      (contDiff_lapAnisoScalar3D (m := 0)
        (contDiff_lapAnisoScalar3D (m := 2)
          (hcd4 : ContDiff ℝ ((2 + 2 : ℕ) : ℕ∞) cd))).continuous
    have hcs : HasCompactSupport
        (fun z : R3 => (lapAnisoScalar3D (lapAnisoScalar3D cd) z) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          have hs1 : ∀ w : R3, R_0 < ‖w‖ → lapAnisoScalar3D cd w = 0 :=
            fun _ hw => lapAnisoScalar3D_eq_zero_of_outside hcd_supp hw
          exact hz (by simp [lapAnisoScalar3D_eq_zero_of_outside hs1 (not_le.mp hgt)])
    exact (hc_lap2.pow 2).integrable_of_hasCompactSupport hcs
  have hSV_entry_int : ∀ i j : Fin 3, Integrable
      (fun z : R3 =>
        (saintVenantSol3D (conformalAniso3D c₁) z i j -
          saintVenantSol3D (conformalAniso3D c₂) z i j) ^ 2) volume := fun i j => by
    have hc1 := (contDiff_saintVenantSol3D (m := 0)
      (fun r s => contDiff_conformalAniso3D (hc₁_cd.of_le (by norm_num)) r s) i j).continuous
    have hc2 := (contDiff_saintVenantSol3D (m := 0)
      (fun r s => contDiff_conformalAniso3D (hc₂_cd.of_le (by norm_num)) r s) i j).continuous
    have hcs : HasCompactSupport (fun z : R3 =>
        (saintVenantSol3D (conformalAniso3D c₁) z i j -
          saintVenantSol3D (conformalAniso3D c₂) z i j) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          have h1 := saintVenantSol3D_eq_zero_of_outside
            (fun _ hw => conformalAniso3D_eq_zero_of_outside hsupp_c₁ hw) (not_le.mp hgt)
          have h2 := saintVenantSol3D_eq_zero_of_outside
            (fun _ hw => conformalAniso3D_eq_zero_of_outside hsupp_c₂ hw) (not_le.mp hgt)
          exact hz (by simp [h1, h2])
    exact ((hc1.sub hc2).pow 2).integrable_of_hasCompactSupport hcs
  have hSV_sum_int : Integrable (fun z : R3 =>
      ∑ i : Fin 3, ∑ j : Fin 3,
        (saintVenantSol3D (conformalAniso3D c₁) z i j -
          saintVenantSol3D (conformalAniso3D c₂) z i j) ^ 2) volume :=
    conf_integrable_finset_sum Finset.univ fun i _ =>
      conf_integrable_finset_sum Finset.univ fun j _ => hSV_entry_int i j
  have htrace_L2 : ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D cd) z) ^ 2 ≤
      (3 / 4 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        ∫ z : R3,
          (saintVenantSol3D (conformalAniso3D c₁) z i j -
            saintVenantSol3D (conformalAniso3D c₂) z i j) ^ 2 := by
    have h1 : ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D cd) z) ^ 2 ≤
        ∫ z : R3, (3 / 4 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
          (saintVenantSol3D (conformalAniso3D c₁) z i j -
            saintVenantSol3D (conformalAniso3D c₂) z i j) ^ 2 :=
      integral_mono_ae hbih2_int (hSV_sum_int.const_mul (3 / 4))
        (Eventually.of_forall fun z =>
          biharmonic_sq_le_saintVenantSol3D_conformal_sub
            (hc₁_cd.of_le (by norm_num)) (hc₂_cd.of_le (by norm_num)) z)
    have hswap : (∫ z : R3, ∑ i : Fin 3, ∑ j : Fin 3,
          (saintVenantSol3D (conformalAniso3D c₁) z i j -
            saintVenantSol3D (conformalAniso3D c₂) z i j) ^ 2) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ z : R3,
            (saintVenantSol3D (conformalAniso3D c₁) z i j -
              saintVenantSol3D (conformalAniso3D c₂) z i j) ^ 2 := by
      rw [conf_integral_finset_sum Finset.univ fun i _ =>
        conf_integrable_finset_sum Finset.univ fun j _ => hSV_entry_int i j]
      exact Finset.sum_congr rfl fun i _ =>
        conf_integral_finset_sum Finset.univ fun j _ => hSV_entry_int i j
    rw [integral_const_mul, hswap] at h1
    exact h1
  have hc_bound : ∫ z : R3, (c₁ z - c₂ z) ^ 2 ≤
      ((19683 / 4 : ℝ) * R_0 ^ 8 * C_SV) / (Real.log (1 / η_eff)) ^ 2 := by
    calc ∫ z : R3, (c₁ z - c₂ z) ^ 2
        ≤ 6561 * R_0 ^ 8 * ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D cd) z) ^ 2 := hbiharm
      _ ≤ 6561 * R_0 ^ 8 *
            ((3 / 4 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
              ∫ z : R3,
                (saintVenantSol3D (conformalAniso3D c₁) z i j -
                  saintVenantSol3D (conformalAniso3D c₂) z i j) ^ 2) :=
          mul_le_mul_of_nonneg_left htrace_L2 (by positivity)
      _ ≤ 6561 * R_0 ^ 8 * ((3 / 4 : ℝ) * (C_SV / (Real.log (1 / η_eff)) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hSV_L2 (by norm_num)) (by positivity)
      _ = ((19683 / 4 : ℝ) * R_0 ^ 8 * C_SV) / (Real.log (1 / η_eff)) ^ 2 := by ring
  -- 2. Incompressible wind-velocity L² and H¹ bounds via solenoidal_vec_L2_and_H1_le_curl3D_L2:
  let B : R3 → R3 := fun z => W₁ z - W₂ z
  have hB_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => B z k) :=
    fun k => (hW₁_cd k).sub (hW₂_cd k)
  have hB_supp : ∀ z : R3, R_0 < ‖z‖ → B z = 0 :=
    fun z hz => by simp [B, hsupp_W₁ z hz, hsupp_W₂ z hz]
  have hB_div0 : ∀ z : R3, divVec3D B z = 0 := fun z => by
    rw [divVec3D_sub (fun k => (hW₁_cd k).of_le (by norm_num))
      (fun k => (hW₂_cd k).of_le (by norm_num)) z, hdiv_W₁ z, hdiv_W₂ z, sub_self]
  obtain ⟨hB_H1, hB_L2⟩ := solenoidal_vec_L2_and_H1_le_curl3D_L2 hR0_pos hB_cd hB_supp hB_div0
  have hcurl_B_eq : ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D B z i j) ^ 2 =
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D W₁ z i j - curl3D W₂ z i j) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [B]
    rw [curl3D_sub (fun k => (hW₁_cd k).of_le (by norm_num))
      (fun k => (hW₂_cd k).of_le (by norm_num)) z i j]
  rw [hcurl_B_eq] at hB_H1 hB_L2
  have hW_L2 : ∑ k : Fin 3, ∫ z : R3, (W₁ z k - W₂ z k) ^ 2 ≤
      ((9 / 2 : ℝ) * R_0 ^ 2 * C_F) / (Real.log (1 / η_eff)) ^ 2 := by
    calc ∑ k : Fin 3, ∫ z : R3, (W₁ z k - W₂ z k) ^ 2
        = ∑ k : Fin 3, ∫ z : R3, (B z k) ^ 2 := rfl
      _ ≤ ((9 / 2 : ℝ) * R_0 ^ 2) *
            ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D W₁ z i j - curl3D W₂ z i j) ^ 2 := hB_L2
      _ ≤ ((9 / 2 : ℝ) * R_0 ^ 2) * (C_F / (Real.log (1 / η_eff)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcurl_L2 (by positivity)
      _ = ((9 / 2 : ℝ) * R_0 ^ 2 * C_F) / (Real.log (1 / η_eff)) ^ 2 := by ring
  have hW_H1 : ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (dR3 i (fun y => W₁ y j - W₂ y j) z) ^ 2 ≤
      ((1 / 2 : ℝ) * C_F) / (Real.log (1 / η_eff)) ^ 2 := by
    calc ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (dR3 i (fun y => W₁ y j - W₂ y j) z) ^ 2
        = ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (dR3 i (fun y => B y j) z) ^ 2 := rfl
      _ = (1 / 2 : ℝ) *
            ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D W₁ z i j - curl3D W₂ z i j) ^ 2 := hB_H1
      _ ≤ (1 / 2 : ℝ) * (C_F / (Real.log (1 / η_eff)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcurl_L2 (by norm_num)
      _ = ((1 / 2 : ℝ) * C_F) / (Real.log (1 / η_eff)) ^ 2 := by ring
  exact ⟨hdisj, hc_bound, hW_L2, hW_H1⟩

/-- **Exact Zero-Gauge Pointwise Sound-Speed & Wind-Velocity Uniqueness (`c₁ = c₂ ∧ W₁ = W₂`):**
If two `C⁵` conformal sound-speed profiles `c₁, c₂` and `C²` incompressible wind fields `W₁, W₂`
(`divVec3D W_m = 0`) supported in `closedBall 0 R_0` have equal `rayTransform2` and `rayTransform1`
along any arbitrarily small open direction cap `‖θ - θ₀‖ < η_dir`, then
**`c₁ z = c₂ z` AND `W₁ z = W₂ z` at every point `z ∈ ℝ³`** (zero gauge quotient)! -/
theorem moving_medium_disjoint_patch_exact_uniqueness_3D
    {R_0 η_dir : ℝ} (hR0_pos : 0 < R_0) (hη_dir_pos : 0 < η_dir)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {c₁ c₂ : R3 → ℝ} {W₁ W₂ : R3 → R3}
    (hc₁_cd : ContDiff ℝ (5 : ℕ∞) c₁) (hc₂_cd : ContDiff ℝ (5 : ℕ∞) c₂)
    (hsupp_c₁ : ∀ z : R3, R_0 < ‖z‖ → c₁ z = 0)
    (hsupp_c₂ : ∀ z : R3, R_0 < ‖z‖ → c₂ z = 0)
    (hW₁_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => W₁ z k))
    (hW₂_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => W₂ z k))
    (hsupp_W₁ : ∀ z : R3, R_0 < ‖z‖ → W₁ z = 0)
    (hsupp_W₂ : ∀ z : R3, R_0 < ‖z‖ → W₂ z = 0)
    (hdiv_W₁ : ∀ z : R3, divVec3D W₁ z = 0)
    (hdiv_W₂ : ∀ z : R3, divVec3D W₂ z = 0)
    (hcap_eq2 : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      rayTransform2 (realAnisoToSymTensor2 (conformalAniso3D c₁)) x θ =
        rayTransform2 (realAnisoToSymTensor2 (conformalAniso3D c₂)) x θ)
    (hcap_eq1 : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      rayTransform1 W₁ x θ = rayTransform1 W₂ x θ) :
    (∀ z : R3, c₁ z = c₂ z) ∧ (∀ z : R3, W₁ z = W₂ z) := by
  have hc_eq := conformal_disjoint_patch_rayTransform2_uniqueness_3D
    hR0_pos hη_dir_pos hθ₀ hc₁_cd hc₂_cd hsupp_c₁ hsupp_c₂ hcap_eq2
  obtain ⟨-, hcurl_eq, -⟩ := randers_disjoint_patch_quotient_uniqueness_3D
    hR0_pos hη_dir_pos hθ₀
    (contDiff_conformalAniso3D hc₁_cd) (contDiff_conformalAniso3D hc₂_cd)
    (conformalAniso3D_isSymm c₁) (conformalAniso3D_isSymm c₂)
    (fun _ hz => conformalAniso3D_eq_zero_of_outside hsupp_c₁ hz)
    (fun _ hz => conformalAniso3D_eq_zero_of_outside hsupp_c₂ hz)
    hW₁_cd hW₂_cd hsupp_W₁ hsupp_W₂ hcap_eq2 hcap_eq1
  refine ⟨hc_eq, ?_⟩
  let B : R3 → R3 := fun z => W₁ z - W₂ z
  have hB_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => B z k) :=
    fun k => (hW₁_cd k).sub (hW₂_cd k)
  have hB_supp : ∀ z : R3, R_0 < ‖z‖ → B z = 0 :=
    fun z hz => by simp [B, hsupp_W₁ z hz, hsupp_W₂ z hz]
  have hB_div0 : ∀ z : R3, divVec3D B z = 0 := fun z => by
    rw [divVec3D_sub (fun k => (hW₁_cd k).of_le (by norm_num))
      (fun k => (hW₂_cd k).of_le (by norm_num)) z, hdiv_W₁ z, hdiv_W₂ z, sub_self]
  obtain ⟨-, hB_L2⟩ := solenoidal_vec_L2_and_H1_le_curl3D_L2 hR0_pos hB_cd hB_supp hB_div0
  have hcurl_B0 : ∀ (z : R3) (i j : Fin 3), (curl3D B z i j) ^ 2 = 0 := fun z i j => by
    rw [curl3D_sub (fun k => (hW₁_cd k).of_le (by norm_num))
      (fun k => (hW₂_cd k).of_le (by norm_num)) z i j, hcurl_eq z, sub_self, zero_pow two_ne_zero]
  simp_rw [hcurl_B0, integral_zero, Finset.sum_const_zero, mul_zero] at hB_L2
  intro z
  ext k
  have hk_le : ∫ y : R3, (B y k) ^ 2 ≤ 0 :=
    (Finset.single_le_sum (f := fun j : Fin 3 => ∫ y : R3, (B y j) ^ 2)
      (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ k)).trans hB_L2
  have hk0 : ∫ y : R3, (B y k) ^ 2 = 0 :=
    le_antisymm hk_le (integral_nonneg fun _ => sq_nonneg _)
  have hcs : HasCompactSupport (fun y : R3 => (B y k) ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
      fun y hy => by
        rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
        exact hy (by simp [hB_supp y (not_le.mp hgt)])
  have hint : Integrable (fun y : R3 => (B y k) ^ 2) volume :=
    ((hB_cd k).continuous.pow 2).integrable_of_hasCompactSupport hcs
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ => sq_nonneg _) hint).mp hk0
  have hpt := ((hB_cd k).continuous.pow 2).ae_eq_iff_eq volume continuous_const |>.mp hae
  have hz0 : (W₁ z k - W₂ z k) ^ 2 = 0 := congrFun hpt z
  linarith [sq_eq_zero_iff.mp hz0]

/-! ## Section 3: Non-Vacuous `C^∞_c(B(0, R_0))` Solenoidal Vortex-Wind + Sound-Speed Witness -/

/-- Axisymmetric `C^∞_c(B(0, R_0))` stream potential `ψ(z) = ((z 0)² + (z 1)²) * airyCutoff3D R_0 z`
generating the divergence-free 3D vortex wind field `solenoidalVortexRaw3D`. -/
noncomputable def vortexStreamPot3D (R_0 : ℝ) (z : R3) : ℝ :=
  ((z 0) ^ 2 + (z 1) ^ 2) * airyCutoff3D R_0 z

/-- Unscaled `C^∞_c(B(0, R_0))` incompressible 3D vortex wind field
`V(z) = (-∂_1 ψ(z), ∂_0 ψ(z), 0)`, satisfying `divVec3D V ≡ 0` **everywhere on `ℝ³`** by Schwarz
symmetry of mixed partials (`dR3_comm_of_contDiff_two`) and `curl3D V 0 0 1 = 4 ≠ 0`! -/
noncomputable def solenoidalVortexRaw3D (R_0 : ℝ) (z : R3) : R3 :=
  mkR3 (-dR3 1 (vortexStreamPot3D R_0) z) (dR3 0 (vortexStreamPot3D R_0) z) 0

lemma contDiff_vortexStreamPot3D (R_0 : ℝ) (m : ℕ) :
    ContDiff ℝ ((m : ℕ) : ℕ∞) (vortexStreamPot3D R_0) := by
  have hproj : ∀ k : Fin 3, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z : R3 => z k) := fun k =>
    (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff
  have hcut : ContDiff ℝ ((m : ℕ) : ℕ∞) (airyCutoff3D R_0) := by
    unfold airyCutoff3D
    exact Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub
        (contDiff_finsetSum3D Finset.univ fun k _ => (hproj k).pow 2)).div_const _)
  unfold vortexStreamPot3D
  exact (((hproj 0).pow 2).add ((hproj 1).pow 2)).mul hcut

lemma contDiff_solenoidalVortexRaw3D (R_0 : ℝ) (m : ℕ) (k : Fin 3) :
    ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => solenoidalVortexRaw3D R_0 z k) := by
  have hψ := contDiff_vortexStreamPot3D R_0 (m + 1)
  fin_cases k
  · exact (contDiff_nat_dR3 (m := m) 1 hψ).neg
  · exact contDiff_nat_dR3 (m := m) 0 hψ
  · exact contDiff_const

/-- **Exact Global Solenoidality (`divVec3D (solenoidalVortexRaw3D R_0) z = 0` on `ℝ³`):** -/
theorem divVec3D_solenoidalVortexRaw3D_eq_zero (R_0 : ℝ) (z : R3) :
    divVec3D (solenoidalVortexRaw3D R_0) z = 0 := by
  have hψ2 : ContDiff ℝ (2 : ℕ∞) (vortexStreamPot3D R_0) := contDiff_vortexStreamPot3D R_0 2
  have hψ1_1 : ContDiff ℝ (1 : ℕ∞) (dR3 1 (vortexStreamPot3D R_0)) :=
    contDiff_nat_dR3 (m := 1) 1 (hψ2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)
  unfold divVec3D
  rw [Fin.sum_univ_three]
  have hf0 : (fun y : R3 => solenoidalVortexRaw3D R_0 y 0) =
      fun y => (-1 : ℝ) * dR3 1 (vortexStreamPot3D R_0) y :=
    funext fun y => by simp [solenoidalVortexRaw3D]
  have hf1 : (fun y : R3 => solenoidalVortexRaw3D R_0 y 1) =
      dR3 0 (vortexStreamPot3D R_0) := funext fun _ => rfl
  have hf2 : (fun y : R3 => solenoidalVortexRaw3D R_0 y 2) = fun _ => 0 := funext fun _ => rfl
  have hd2 : dR3 2 (fun _ : R3 => (0 : ℝ)) z = 0 := by unfold dR3; simp
  rw [hf0, hf1, hf2, hd2,
    dR3_const_mul_apply (-1) (hψ1_1.differentiable one_ne_zero) 0 z,
    dR3_comm_of_contDiff_two hψ2 0 1 z]
  ring

/-- **Non-Vacuous `C^∞_c(B(0, R_0))` Solenoidal Vortex-Wind + Sound-Speed Moving-Medium Witness:**
For every core radius `0 < R_0`, domain radius `3 * R_0 ≤ R_Ω`, and near-flat threshold
`0 < ε ≤ 1 / 4`, there exist a `C^∞_c(B(0, R_0))` sound-speed perturbation `c_wit` and a
`C^∞_c(B(0, R_0))` **divergence-free** 3D wind velocity field `W_wit` (`∀ z, divVec3D W_wit z = 0`)
together with constants `L_grad, L_A, M_SV0, M_SV1, M_F0, M_F1 ≥ 0` satisfying **all** hypotheses
of `moving_medium_disjoint_patch_simultaneous_log_stability_3D`, with `c_wit 0 ≠ 0`,
`∑ i, saintVenantSol3D (conformalAniso3D c_wit) 0 i i ≠ 0`, `curl3D W_wit 0 0 1 ≠ 0`, and
`W_wit (mkR3 (R_0 / 8) 0 0) ≠ 0`! -/
theorem concrete_moving_medium_vortex_witness_3D
    {R_0 R_Ω ε : ℝ} (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) :
    ∃ (c_wit : R3 → ℝ) (W_wit : R3 → R3) (L_grad L_A M_SV0 M_SV1 M_F0 M_F1 : ℝ),
      0 ≤ L_grad ∧ 0 ≤ L_A ∧
      (R_Ω * (L_grad + 2 * L_A) + 1) * ε ≤ 1 / 2 ∧
      0 ≤ M_SV0 ∧ 0 ≤ M_SV1 ∧ 0 ≤ M_F0 ∧ 0 ≤ M_F1 ∧
      (∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) c_wit) ∧
      (∀ (m : ℕ) (k : Fin 3), ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => W_wit z k)) ∧
      (∀ z : R3, R_0 < ‖z‖ → c_wit z = 0 ∧ W_wit z = 0) ∧
      (∀ z : R3, divVec3D W_wit z = 0) ∧
      c_wit 0 ≠ 0 ∧
      (∑ i : Fin 3, saintVenantSol3D (conformalAniso3D c_wit) 0 i i) ≠ 0 ∧
      curl3D W_wit 0 0 1 ≠ 0 ∧
      W_wit (mkR3 (R_0 / 8) 0 0) ≠ 0 ∧
      (∀ z : R3, |c_wit z| ≤ ε ∧ ‖W_wit z‖ ≤ ε) ∧
      (∀ z w : R3, |fderiv ℝ c_wit z w| ≤ (L_grad * ε) * ‖w‖) ∧
      (∀ (θ z w : R3), ‖θ‖ = 1 →
        |fderiv ℝ (fun y => ⟪θ, W_wit y⟫) z w| ≤ (L_A * ε) * ‖w‖) ∧
      (∀ (z : R3) (i j : Fin 3),
        |saintVenantSol3D (conformalAniso3D c_wit) z i j| ≤ M_SV0 ∧
        |curl3D W_wit z i j| ≤ M_F0) ∧
      (∀ (z : R3) (i j k : Fin 3),
        |dR3 k (fun y => saintVenantSol3D (conformalAniso3D c_wit) y i j) z| ≤ M_SV1 ∧
        |dR3 k (fun y => curl3D W_wit y i j) z| ≤ M_F1) := by
  have _hR_pos : 0 < R_Ω := by linarith
  -- Obtain c_wit with (R_Ω * L_g0) * (ε / 4) ≤ 1 / 16 (by requesting ε_c := min (ε / 4) (1 / 16)):
  set ε_c : ℝ := min (ε / 4) (1 / 16)
  have hεc_pos : 0 < ε_c := lt_min (by positivity) (by norm_num)
  have hεc_le : ε_c ≤ 1 / 4 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨c_wit, Lg0, M_SV0, M_SV1, hLg0_nn, hLg0_bd, hMSV0_nn, hMSV1_nn,
      hc_cd, hc_supp, hc0_ne, hSV_tr_ne, hc_bd_c, hc_lip_c, hSV0_bd, hSV1_bd⟩ :=
    concrete_conformal_wave_speed_witness_3D hR0_pos hR0_core hεc_pos hεc_le
  -- Actually scale c_wit further by 1/8 so (R_Ω * L_grad) * ε ≤ 1 / 16!
  let c_fin : R3 → ℝ := fun z => (1 / 8 : ℝ) * c_wit z
  set L_grad : ℝ := ((1 / 8 : ℝ) * (Lg0 * ε_c)) / ε
  have hLg_ε : L_grad * ε = (1 / 8 : ℝ) * (Lg0 * ε_c) := div_mul_cancel₀ _ hε_pos.ne'
  have hRLg_le : (R_Ω * L_grad) * ε ≤ 1 / 16 := by
    calc (R_Ω * L_grad) * ε = (1 / 8 : ℝ) * ((R_Ω * Lg0) * ε_c) := by
          rw [mul_assoc R_Ω L_grad ε, hLg_ε]; ring
      _ ≤ (1 / 8 : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left hLg0_bd (by norm_num)
      _ = 1 / 16 := by norm_num
  -- Raw solenoidal vortex V₀ := solenoidalVortexRaw3D R_0:
  let V₀ : R3 → R3 := solenoidalVortexRaw3D R_0
  have hψ_zero : ∀ w : R3, 3 * R_0 / 4 < ‖w‖ → vortexStreamPot3D R_0 w = 0 := fun w hw => by
    have hcut0 : airyCutoff3D R_0 w = 0 := by
      unfold airyCutoff3D
      apply Real.smoothTransition.zero_of_nonpos
      rw [← norm_sq_R3_eq_sum, div_nonpos_iff]
      right; refine ⟨?_, by positivity⟩
      have hsq := pow_lt_pow_left₀ hw (by positivity) two_ne_zero
      linarith
    simp [vortexStreamPot3D, hcut0]
  have hV₀_zero : ∀ w : R3, 7 * R_0 / 8 < ‖w‖ → V₀ w = 0 := fun w hw => by
    have hd0 : ∀ k : Fin 3, dR3 k (vortexStreamPot3D R_0) w = 0 := fun k =>
      dR3_eq_zero_of_outside (R_0 := 3 * R_0 / 4) hψ_zero k (by linarith)
    ext l
    fin_cases l <;> simp [V₀, solenoidalVortexRaw3D, hd0]
  -- Evaluate V₀ on B(0, R_0 / 4) where ψ(w) = w₀² + w₁²:
  let U4 : Set R3 := Metric.ball (0 : R3) (R_0 / 4)
  have hU4 : IsOpen U4 := Metric.isOpen_ball
  have hψ_U4 : ∀ w ∈ U4, vortexStreamPot3D R_0 w = (w 0) ^ 2 + (w 1) ^ 2 := fun w hw => by
    have hnw : ‖w‖ < R_0 / 4 := by simpa [U4, Metric.mem_ball, dist_zero_right] using hw
    have hcut1 : airyCutoff3D R_0 w = 1 := by
      unfold airyCutoff3D
      apply Real.smoothTransition.one_of_one_le
      rw [← norm_sq_R3_eq_sum, one_le_div (by positivity)]
      have hsq := pow_le_pow_left₀ (norm_nonneg w) hnw.le 2
      linarith
    simp [vortexStreamPot3D, hcut1]
  let π₀ : R3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  let π₁ : R3 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 3)
  have hV₀_U4 : ∀ w ∈ U4, V₀ w = mkR3 (-2 * w 1) (2 * w 0) 0 := fun w hw => by
    have hfd_q := ((π₀.hasFDerivAt (x := w)).mul (π₀.hasFDerivAt (x := w))).add
      ((π₁.hasFDerivAt (x := w)).mul (π₁.hasFDerivAt (x := w)))
    have hev : vortexStreamPot3D R_0 =ᶠ[𝓝 w]
        ((π₀ : R3 → ℝ) * (π₀ : R3 → ℝ) + (π₁ : R3 → ℝ) * (π₁ : R3 → ℝ)) :=
      Filter.eventually_of_mem (hU4.mem_nhds hw) fun y hy => by
        dsimp only [Pi.add_apply, Pi.mul_apply]; rw [hψ_U4 y hy, sq, sq]; rfl
    have hd0 : dR3 0 (vortexStreamPot3D R_0) w = 2 * w 0 := by
      change fderiv ℝ (vortexStreamPot3D R_0) w (e3 0) = _
      rw [hev.fderiv_eq, hfd_q.fderiv]
      simp [π₀, π₁, EuclideanSpace.proj, e3]; ring
    have hd1 : dR3 1 (vortexStreamPot3D R_0) w = 2 * w 1 := by
      change fderiv ℝ (vortexStreamPot3D R_0) w (e3 1) = _
      rw [hev.fderiv_eq, hfd_q.fderiv]
      simp [π₀, π₁, EuclideanSpace.proj, e3]; ring
    ext l
    fin_cases l <;> simp [V₀, solenoidalVortexRaw3D, hd0, hd1]
  have hcurl_V₀_0 : curl3D V₀ 0 0 1 = 4 := by
    have h0U : (0 : R3) ∈ U4 := Metric.mem_ball_self (by positivity)
    have hev1 : (fun y : R3 => V₀ y 1) =ᶠ[𝓝 (0 : R3)] (fun y : R3 => (2 : ℝ) * π₀ y) :=
      Filter.eventually_of_mem (hU4.mem_nhds h0U) fun y hy => by
        dsimp only; rw [hV₀_U4 y hy]; simp [π₀, EuclideanSpace.proj]
    have hev0 : (fun y : R3 => V₀ y 0) =ᶠ[𝓝 (0 : R3)] (fun y : R3 => (-2 : ℝ) * π₁ y) :=
      Filter.eventually_of_mem (hU4.mem_nhds h0U) fun y hy => by
        dsimp only; rw [hV₀_U4 y hy]; simp [π₁, EuclideanSpace.proj]
    unfold curl3D
    have hp0 : dR3 0 (fun y => V₀ y 1) 0 = 2 := by
      change fderiv ℝ (fun y => V₀ y 1) 0 (e3 0) = 2
      rw [hev1.fderiv_eq, ((π₀.hasFDerivAt (x := (0 : R3))).const_mul (2 : ℝ)).fderiv]
      simp [π₀, EuclideanSpace.proj, e3]
    have hp1 : dR3 1 (fun y => V₀ y 0) 0 = -2 := by
      change fderiv ℝ (fun y => V₀ y 0) 0 (e3 1) = -2
      rw [hev0.fderiv_eq, ((π₁.hasFDerivAt (x := (0 : R3))).const_mul (-2 : ℝ)).fderiv]
      simp [π₁, EuclideanSpace.proj, e3]
    rw [hp0, hp1]; norm_num
  let z_pt : R3 := mkR3 (R_0 / 8) 0 0
  have hzpt_U4 : z_pt ∈ U4 := by
    rw [Metric.mem_ball, dist_zero_right]
    have hnsq : ‖z_pt‖ ^ 2 = (R_0 / 8) ^ 2 := by
      rw [norm_sq_R3_eq_sum, Fin.sum_univ_three]
      simp [z_pt]
    have hpos : 0 < R_0 / 8 := by positivity
    have hn : ‖z_pt‖ = R_0 / 8 := by
      nlinarith only [norm_nonneg z_pt, hpos, hnsq]
    linarith
  have hV₀_zpt_1 : V₀ z_pt 1 = R_0 / 4 := by
    rw [hV₀_U4 z_pt hzpt_U4]; simp [z_pt]; ring
  -- Compactness bounds on V₀, fderiv V₀, curl3D V₀, dR3 (curl3D V₀) over closedBall 0 R_0:
  have hV₀_cont : Continuous V₀ := by
    have hfun : V₀ = fun z : R3 => (V₀ z 0) • e3 0 + (V₀ z 1) • e3 1 :=
      funext fun z => by
        ext k; fin_cases k <;> simp [V₀, solenoidalVortexRaw3D, e3]
    rw [hfun]
    exact (((contDiff_solenoidalVortexRaw3D R_0 0 0).continuous).smul continuous_const).add
      (((contDiff_solenoidalVortexRaw3D R_0 0 1).continuous).smul continuous_const)
  obtain ⟨mv0, hmv0⟩ := (isCompact_closedBall (0 : R3) R_0).exists_bound_of_continuousOn
    hV₀_cont.norm.continuousOn
  let F_fd : R3 → ℝ := fun z => ∑ k : Fin 3, ‖fderiv ℝ (fun y => V₀ y k) z‖
  have hFfd_c : Continuous F_fd :=
    continuous_finsetSum3D Finset.univ fun k _ =>
      ((contDiff_solenoidalVortexRaw3D R_0 1 k).continuous_fderiv one_ne_zero).norm
  obtain ⟨mv1, hmv1⟩ := (isCompact_closedBall (0 : R3) R_0).exists_bound_of_continuousOn
    hFfd_c.continuousOn
  have hcurl0_cd : ∀ (m : ℕ) (i j : Fin 3),
      ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => curl3D V₀ z i j) := fun m i j => by
    unfold curl3D
    exact (contDiff_nat_dR3 (m := m) i (contDiff_solenoidalVortexRaw3D R_0 (m + 1) j)).sub
      (contDiff_nat_dR3 (m := m) j (contDiff_solenoidalVortexRaw3D R_0 (m + 1) i))
  let F_c0 : R3 → ℝ := fun z => ∑ i : Fin 3, ∑ j : Fin 3, |curl3D V₀ z i j|
  let F_c1 : R3 → ℝ := fun z =>
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, |dR3 k (fun y => curl3D V₀ y i j) z|
  obtain ⟨mc0, hmc0⟩ := (isCompact_closedBall (0 : R3) R_0).exists_bound_of_continuousOn
    (continuous_finsetSum3D Finset.univ fun i _ =>
      continuous_finsetSum3D Finset.univ fun j _ => (hcurl0_cd 0 i j).continuous.abs).continuousOn
  obtain ⟨mc1, hmc1⟩ := (isCompact_closedBall (0 : R3) R_0).exists_bound_of_continuousOn
    (continuous_finsetSum3D Finset.univ fun i _ =>
      continuous_finsetSum3D Finset.univ fun j _ =>
        continuous_finsetSum3D Finset.univ fun k _ =>
          (contDiff_nat_dR3 (m := 0) k (hcurl0_cd 1 i j)).continuous.abs).continuousOn
  set BV0 : ℝ := max mv0 0 + 1
  set BV1 : ℝ := max mv1 0 + 1
  set BC0 : ℝ := max mc0 0 + 1
  set BC1 : ℝ := max mc1 0 + 1
  have hBV0_pos : 0 < BV0 := by dsimp only [BV0]; positivity
  have hBV1_pos : 0 < BV1 := by dsimp only [BV1]; positivity
  have hV0_le : ∀ z : R3, ‖V₀ z‖ ≤ BV0 := fun z => by
    by_cases hz : ‖z‖ ≤ R_0
    · have h1 := hmv0 z (by rwa [Metric.mem_closedBall, dist_zero_right])
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      dsimp only [BV0]; linarith [le_max_left mv0 0]
    · rw [hV₀_zero z (by linarith [not_le.mp hz]), norm_zero]; exact hBV0_pos.le
  have hV1_le : ∀ z : R3, F_fd z ≤ BV1 := fun z => by
    by_cases hz : ‖z‖ ≤ R_0
    · have h1 := hmv1 z (by rwa [Metric.mem_closedBall, dist_zero_right])
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h1
      dsimp only [BV1]; linarith [le_max_left mv1 0]
    · have hfd0 : ∀ k : Fin 3, fderiv ℝ (fun y => V₀ y k) z = 0 := fun k => by
        let Uo : Set R3 := {w : R3 | 7 * R_0 / 8 < ‖w‖}
        have hUo : IsOpen Uo := isOpen_lt continuous_const continuous_norm
        have hzUo : z ∈ Uo := by change 7 * R_0 / 8 < ‖z‖; linarith [not_le.mp hz]
        have hev : (fun y : R3 => V₀ y k) =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) :=
          Filter.eventually_of_mem (hUo.mem_nhds hzUo) fun w hw => by
            dsimp only; rw [hV₀_zero w hw]; rfl
        rw [hev.fderiv_eq]; simp
      dsimp only [F_fd]
      simp_rw [hfd0, norm_zero, Finset.sum_const_zero]
      exact hBV1_pos.le
  have hcurl0_out : ∀ z : R3, 15 * R_0 / 16 < ‖z‖ → ∀ i j : Fin 3, curl3D V₀ z i j = 0 :=
    fun z hz i j => by
      unfold curl3D
      have hgt7 : 7 * R_0 / 8 < ‖z‖ := by linarith
      have h1 := dR3_eq_zero_of_outside (R_0 := 7 * R_0 / 8) (g := fun y => V₀ y j)
        (fun w hw => by dsimp only; rw [hV₀_zero w hw]; rfl) i hgt7
      have h2 := dR3_eq_zero_of_outside (R_0 := 7 * R_0 / 8) (g := fun y => V₀ y i)
        (fun w hw => by dsimp only; rw [hV₀_zero w hw]; rfl) j hgt7
      rw [h1, h2, sub_self]
  have hC0_le : ∀ (z : R3) (i j : Fin 3), |curl3D V₀ z i j| ≤ BC0 := fun z i j => by
    by_cases hz : ‖z‖ ≤ R_0
    · have hle_s : |curl3D V₀ z i j| ≤ F_c0 z :=
        (Finset.single_le_sum (f := fun j' : Fin 3 => |curl3D V₀ z i j'|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i' : Fin 3 => ∑ j' : Fin 3, |curl3D V₀ z i' j'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
      have h1 := hmc0 z (by rwa [Metric.mem_closedBall, dist_zero_right])
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h1
      dsimp only [BC0]; linarith [hle_s, h1, le_max_left mc0 0]
    · rw [hcurl0_out z (by linarith [not_le.mp hz]) i j, abs_zero]
      dsimp only [BC0]; positivity
  have hC1_le : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => curl3D V₀ y i j) z| ≤ BC1 := fun z i j k => by
    by_cases hz : ‖z‖ ≤ R_0
    · have hle_s : |dR3 k (fun y => curl3D V₀ y i j) z| ≤ F_c1 z :=
        ((Finset.single_le_sum
          (f := fun k' : Fin 3 => |dR3 k' (fun y => curl3D V₀ y i j) z|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ k)).trans
        (Finset.single_le_sum
          (f := fun j' : Fin 3 => ∑ k' : Fin 3, |dR3 k' (fun y => curl3D V₀ y i j') z|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j))).trans
        (Finset.single_le_sum
          (f := fun i' : Fin 3 => ∑ j' : Fin 3,
            ∑ k' : Fin 3, |dR3 k' (fun y => curl3D V₀ y i' j') z|)
          (fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
      have h1 := hmc1 z (by rwa [Metric.mem_closedBall, dist_zero_right])
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h1
      dsimp only [BC1]; linarith [hle_s, h1, le_max_left mc1 0]
    · have hgt15 : 15 * R_0 / 16 < ‖z‖ := by linarith [not_le.mp hz]
      have hd0 := dR3_eq_zero_of_outside (R_0 := 15 * R_0 / 16)
        (g := fun y => curl3D V₀ y i j) (fun w hw => hcurl0_out w hw i j) k hgt15
      rw [hd0, abs_zero]; dsimp only [BC1]; positivity
  -- Scale V₀ by κ_W > 0 so ‖W_wit z‖ ≤ ε and (R_Ω * 2 * L_A) * ε ≤ 1 / 8:
  set κ_W : ℝ := min (ε / BV0) (1 / (16 * (R_Ω + 1) * BV1))
  have hκW_pos : 0 < κ_W := lt_min (by positivity) (by positivity)
  have hκW_BV0 : κ_W * BV0 ≤ ε := by
    calc κ_W * BV0 ≤ (ε / BV0) * BV0 := mul_le_mul_of_nonneg_right (min_le_left _ _) hBV0_pos.le
      _ = ε := div_mul_cancel₀ ε hBV0_pos.ne'
  have hκW_BV1 : 2 * R_Ω * (κ_W * BV1) ≤ 1 / 8 := by
    have h1 : κ_W * BV1 ≤ 1 / (16 * (R_Ω + 1)) := by
      calc κ_W * BV1 ≤ (1 / (16 * (R_Ω + 1) * BV1)) * BV1 :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hBV1_pos.le
        _ = 1 / (16 * (R_Ω + 1)) := by
            field_simp [hBV1_pos.ne', (by positivity : 0 < R_Ω + 1).ne']
    calc 2 * R_Ω * (κ_W * BV1) ≤ 2 * R_Ω * (1 / (16 * (R_Ω + 1))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 / 8 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let W_wit : R3 → R3 := fun z => κ_W • V₀ z
  set L_A : ℝ := (κ_W * BV1) / ε
  have hLA_ε : L_A * ε = κ_W * BV1 := div_mul_cancel₀ _ hε_pos.ne'
  have hSV_cfin : ∀ (z : R3) (i j : Fin 3),
      saintVenantSol3D (conformalAniso3D c_fin) z i j =
        (1 / 8 : ℝ) * saintVenantSol3D (conformalAniso3D c_wit) z i j := fun z i j => by
    have hc4 : ContDiff ℝ (4 : ℕ∞) c_wit := hc_cd 4
    have hcf4 : ContDiff ℝ (4 : ℕ∞) c_fin := contDiff_const.mul hc4
    rw [saintVenantSol3D_conformalAniso3D_entry hcf4 z i j,
      saintVenantSol3D_conformalAniso3D_entry hc4 z i j]
    have hlap1 : lapAnisoScalar3D c_fin = fun y => (1 / 8 : ℝ) * lapAnisoScalar3D c_wit y :=
      funext fun y => lapAnisoScalar3D_const_mul (1 / 8) (hc_cd 2) y
    have hlap2 : lapAnisoScalar3D (lapAnisoScalar3D c_fin) z =
        (1 / 8 : ℝ) * lapAnisoScalar3D (lapAnisoScalar3D c_wit) z := by
      rw [hlap1]
      exact lapAnisoScalar3D_const_mul (1 / 8)
        (contDiff_lapAnisoScalar3D (m := 2) (hc4 : ContDiff ℝ ((2 + 2 : ℕ) : ℕ∞) _)) z
    have hd_lap : dR3 i (dR3 j (lapAnisoScalar3D c_fin)) z =
        (1 / 8 : ℝ) * dR3 i (dR3 j (lapAnisoScalar3D c_wit)) z := by
      have hlap_cd2 : ContDiff ℝ (2 : ℕ∞) (lapAnisoScalar3D c_wit) :=
        contDiff_lapAnisoScalar3D (m := 2) (hc4 : ContDiff ℝ ((2 + 2 : ℕ) : ℕ∞) _)
      have h1 : dR3 j (lapAnisoScalar3D c_fin) =
          fun y => (1 / 8 : ℝ) * dR3 j (lapAnisoScalar3D c_wit) y := by
        funext y; rw [hlap1]
        exact dR3_const_mul_apply (1 / 8) (hlap_cd2.differentiable (by norm_num)) j y
      rw [h1]
      exact dR3_const_mul_apply (1 / 8)
        ((contDiff_nat_dR3 (m := 1) j
          (hlap_cd2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable one_ne_zero) i z
    rw [hlap2, hd_lap]; ring
  have hcurl_W : ∀ (z : R3) (i j : Fin 3),
      curl3D W_wit z i j = κ_W * curl3D V₀ z i j := fun z i j => by
    unfold curl3D
    have hj : (fun y : R3 => W_wit y j) = fun y => κ_W * V₀ y j := funext fun _ => rfl
    have hi : (fun y : R3 => W_wit y i) = fun y => κ_W * V₀ y i := funext fun _ => rfl
    rw [hj, hi,
      dR3_const_mul_apply κ_W
        ((contDiff_solenoidalVortexRaw3D R_0 1 j).differentiable one_ne_zero) i z,
      dR3_const_mul_apply κ_W
        ((contDiff_solenoidalVortexRaw3D R_0 1 i).differentiable one_ne_zero) j z]
    ring
  refine ⟨c_fin, W_wit, L_grad, L_A, M_SV0, M_SV1, κ_W * BC0, κ_W * BC1,
    by dsimp only [L_grad]; positivity,
    by dsimp only [L_A]; positivity,
    ?_, hMSV0_nn, hMSV1_nn, by dsimp only [BC0]; positivity, by dsimp only [BC1]; positivity,
    fun m => contDiff_const.mul (hc_cd m),
    fun m k => contDiff_const.mul (contDiff_solenoidalVortexRaw3D R_0 m k),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (R_Ω * (L_grad + 2 * L_A) + 1) * ε ≤ 1 / 2:
    have h2LA : (2 * R_Ω * L_A) * ε ≤ 1 / 8 := by
      rw [mul_assoc (2 * R_Ω) L_A ε, hLA_ε]; exact hκW_BV1
    linarith [hRLg_le, h2LA, hε_le]
  · intro z hz
    refine ⟨by dsimp only [c_fin]; rw [hc_supp z hz, mul_zero], ?_⟩
    dsimp only [W_wit]; rw [hV₀_zero z (by linarith), smul_zero]
  · intro z
    unfold divVec3D
    have hper : ∀ k : Fin 3, dR3 k (fun y => W_wit y k) z = κ_W * dR3 k (fun y => V₀ y k) z :=
      fun k => dR3_const_mul_apply κ_W
        ((contDiff_solenoidalVortexRaw3D R_0 1 k).differentiable one_ne_zero) k z
    simp_rw [hper, ← Finset.mul_sum]
    have hdiv0 := divVec3D_solenoidalVortexRaw3D_eq_zero R_0 z
    unfold divVec3D at hdiv0
    rw [hdiv0, mul_zero]
  · dsimp only [c_fin]; exact mul_ne_zero (by norm_num) hc0_ne
  · simp_rw [hSV_cfin 0, ← Finset.mul_sum]
    exact mul_ne_zero (by norm_num) hSV_tr_ne
  · rw [hcurl_W 0 0 1, hcurl_V₀_0]; linarith
  · intro hW0
    have h1 : W_wit z_pt 1 = 0 := by rw [hW0]; rfl
    change κ_W * V₀ z_pt 1 = 0 at h1
    rw [hV₀_zpt_1] at h1
    have : 0 < κ_W * (R_0 / 4) := by positivity
    linarith
  · intro z
    refine ⟨?_, ?_⟩
    · dsimp only [c_fin]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      have h1 := hc_bd_c z
      have h2 : ε_c ≤ ε / 4 := min_le_left _ _
      linarith
    · dsimp only [W_wit]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκW_pos]
      exact (mul_le_mul_of_nonneg_left (hV0_le z) hκW_pos.le).trans hκW_BV0
  · intro z w
    dsimp only [c_fin]
    rw [fderiv_const_mul ((hc_cd 1).differentiable one_ne_zero z), smul_apply, smul_eq_mul,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), hLg_ε, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc_lip_c z w) (by norm_num)
  · intro θ z w hθ
    have hfun : (fun y : R3 => ⟪θ, W_wit y⟫) =
        fun y => κ_W * ∑ k : Fin 3, θ k * V₀ y k :=
      funext fun y => by
        dsimp only [W_wit]; rw [real_inner_smul_right, inner_R3_eq_sum]
    rw [hfun]
    have hdk : ∀ k : Fin 3, DifferentiableAt ℝ (fun y : R3 => θ k * V₀ y k) z := fun k =>
      ((contDiff_solenoidalVortexRaw3D R_0 1 k).differentiable one_ne_zero z).const_mul (θ k)
    have hsum_d : DifferentiableAt ℝ (fun y : R3 => ∑ k : Fin 3, θ k * V₀ y k) z := by
      have heq : (fun y : R3 => ∑ k : Fin 3, θ k * V₀ y k) =
          fun y => (θ 0 * V₀ y 0 + θ 1 * V₀ y 1) + θ 2 * V₀ y 2 :=
        funext fun y => by simp only [Fin.sum_univ_three]
      rw [heq]; exact ((hdk 0).add (hdk 1)).add (hdk 2)
    rw [fderiv_const_mul hsum_d, smul_apply, smul_eq_mul, abs_mul, abs_of_pos hκW_pos, hLA_ε]
    have hsum_fd : fderiv ℝ (fun y : R3 => ∑ k : Fin 3, θ k * V₀ y k) z w =
        ∑ k : Fin 3, θ k * fderiv ℝ (fun y => V₀ y k) z w := by
      have heq : (fun y : R3 => ∑ k : Fin 3, θ k * V₀ y k) =
          ((fun y => θ 0 * V₀ y 0) + (fun y => θ 1 * V₀ y 1)) + (fun y => θ 2 * V₀ y 2) :=
        funext fun y => by simp [Fin.sum_univ_three, add_assoc]
      rw [heq, fderiv_add ((hdk 0).add (hdk 1)) (hdk 2), fderiv_add (hdk 0) (hdk 1)]
      simp only [add_apply, Fin.sum_univ_three]
      have hk : ∀ k : Fin 3, fderiv ℝ (fun y : R3 => θ k * V₀ y k) z w =
          θ k * fderiv ℝ (fun y => V₀ y k) z w := fun k => by
        rw [fderiv_const_mul ((contDiff_solenoidalVortexRaw3D R_0 1 k).differentiable
          one_ne_zero z), smul_apply, smul_eq_mul]
      rw [hk 0, hk 1, hk 2, add_assoc]
    rw [hsum_fd]
    have hθk_le : ∀ k : Fin 3, |θ k| ≤ 1 := fun k => (abs_apply_le_norm_R3 θ k).trans_eq hθ
    have habs_sum : |∑ k : Fin 3, θ k * fderiv ℝ (fun y => V₀ y k) z w| ≤ F_fd z * ‖w‖ := by
      calc |∑ k : Fin 3, θ k * fderiv ℝ (fun y => V₀ y k) z w|
          ≤ ∑ k : Fin 3, |θ k * fderiv ℝ (fun y => V₀ y k) z w| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin 3, ‖fderiv ℝ (fun y => V₀ y k) z‖ * ‖w‖ := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul]
            have hop : |fderiv ℝ (fun y => V₀ y k) z w| ≤ ‖fderiv ℝ (fun y => V₀ y k) z‖ * ‖w‖ := by
              simpa [Real.norm_eq_abs] using (fderiv ℝ (fun y => V₀ y k) z).le_opNorm w
            calc |θ k| * |fderiv ℝ (fun y => V₀ y k) z w|
                ≤ 1 * (‖fderiv ℝ (fun y => V₀ y k) z‖ * ‖w‖) :=
                  mul_le_mul (hθk_le k) hop (abs_nonneg _) zero_le_one
              _ = ‖fderiv ℝ (fun y => V₀ y k) z‖ * ‖w‖ := one_mul _
        _ = F_fd z * ‖w‖ := by dsimp only [F_fd]; rw [Finset.sum_mul]
    calc κ_W * |∑ k : Fin 3, θ k * fderiv ℝ (fun y => V₀ y k) z w|
        ≤ κ_W * (F_fd z * ‖w‖) := mul_le_mul_of_nonneg_left habs_sum hκW_pos.le
      _ ≤ κ_W * (BV1 * ‖w‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hV1_le z) (norm_nonneg w)) hκW_pos.le
      _ = (κ_W * BV1) * ‖w‖ := by ring
  · intro z i j
    refine ⟨?_, ?_⟩
    · rw [hSV_cfin z i j, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      linarith [hSV0_bd z i j, abs_nonneg (saintVenantSol3D (conformalAniso3D c_wit) z i j)]
    · rw [hcurl_W z i j, abs_mul, abs_of_pos hκW_pos]
      exact mul_le_mul_of_nonneg_left (hC0_le z i j) hκW_pos.le
  · intro z i j k
    refine ⟨?_, ?_⟩
    · have hSV_cd1 : ContDiff ℝ (1 : ℕ∞)
          (fun y => saintVenantSol3D (conformalAniso3D c_wit) y i j) :=
        contDiff_saintVenantSol3D (m := 1)
          (fun r s => contDiff_conformalAniso3D (hc_cd 5) r s) i j
      have hfun : (fun y => saintVenantSol3D (conformalAniso3D c_fin) y i j) =
          fun y => (1 / 8 : ℝ) * saintVenantSol3D (conformalAniso3D c_wit) y i j :=
        funext fun y => hSV_cfin y i j
      rw [hfun, dR3_const_mul_apply (1 / 8) (hSV_cd1.differentiable one_ne_zero) k z,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      linarith [hSV1_bd z i j k,
        abs_nonneg (dR3 k (fun y => saintVenantSol3D (conformalAniso3D c_wit) y i j) z)]
    · have hfun : (fun y => curl3D W_wit y i j) = fun y => κ_W * curl3D V₀ y i j :=
        funext fun y => hcurl_W y i j
      rw [hfun, dR3_const_mul_apply κ_W ((hcurl0_cd 1 i j).differentiable one_ne_zero) k z,
        abs_mul, abs_of_pos hκW_pos]
      exact mul_le_mul_of_nonneg_left (hC1_le z i j k) hκW_pos.le

end MathlibExt.Analysis.Scattering.MovingMediumAcousticBoundaryRigidity3D
