/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.FullAnisotropicHarmonicGaugeBoundaryRigidity3D

/-!
# Full 9-Parameter Zero-Gauge 3D Nonlinear Randers–Finsler & Stationary-Spacetime Fermat Optical
  Disjoint-Patch Boundary Rigidity in `κ`-Harmonic × Coulomb Gauge (`H⁴(ℝ³) × H¹(ℝ³)`)

This module establishes **Rung 12** of the 3D partial-data near-flat boundary rigidity stack,
unifying Rung 5 (`RandersMagneticBoundaryActionRigidity3D`), Rung 7
(`MovingMediumAcousticBoundaryRigidity3D`), and Rung 11
(`FullAnisotropicHarmonicGaugeBoundaryRigidity3D`) into the **full 9-parameter zero-gauge
`H⁴(ℝ³) × H¹(ℝ³)` disjoint-patch reconstruction and squared-logarithmic stability theorem** for
3D nonlinear Randers–Finsler metrics
$$F_{g, A}(z, v) = \sqrt{v^T g(z)\, v} + \langle A(z), v \rangle, \qquad g(z) = I_3 + h(z),$$
and stationary `(3+1)`-dimensional Lorentzian Fermat optical arrival times
$$ds^2 = -(dt - \langle \omega(z), dx \rangle)^2 + \langle dx, (I_3 + h(z))\, dx \rangle$$
from bidirectional travel / light-arrival times measured exclusively across **strictly disjoint
antipodal boundary patches** `Γ_- ∩ Γ_+ = ∅` (`bdryCap3D R_Ω (-θ₀) η_cap` and
`bdryCap3D R_Ω θ₀ η_cap`).

Under the **joint `(κ, Coulomb)` harmonic-solenoidal coordinate gauge** (`κ ≠ 1`)
$$(\operatorname{div} h)_j(z) = \kappa\, \partial_j (\operatorname{tr} h)(z) \ (j \in \{0,1,2\}),
  \qquad \operatorname{div} A(z) = 0,$$
(specializing at `κ = 1 / 2` to **Einstein–De Donder + Coulomb stationary harmonic coordinates**
and at `κ = 0` to **Sharafutdinov–Helmholtz doubly solenoidal coordinates**), we recover **all 9
independent scalar functions** (`6` symmetric metric entries `(h_{ij})_{0 ≤ i ≤ j ≤ 2}` and `3`
magnetic / Zermelo drift / gravitomagnetic frame-dragging components `(A_0, A_1, A_2)`) with
**zero gauge quotient**, controlling the **entire 5-level `H⁴(ℝ³)` Sobolev jet** (`L²`, `Ḣ¹`,
`Ḣ²`, `Ḣ³`, and `Ḣ⁴` with geometric constants `(9 R_0²)^{4 - m}` for `m = 0, 1, 2, 3, 4`) of
`h₁ - h₂` and the **full `H¹(ℝ³)` Sobolev jet** (`L²` and `Ḣ¹`) of `A₁ - A₂` at the **sharp `C⁵`
squared-logarithmic rate `O(1 / (log(1 / η_eff))²)`**!

## Main Results

1. `fourth_partials_L2_eq_biharmonic_L2_3D`, `grad_L2_le_nine_R0_sq_laplacian_L2_3D`, &
   `full_H4_sobolev_jet_le_biharmonic_L2_3D`:
   Exact 81-component 4th-order Calderón–Zygmund isometry
   `∑_{a,b,c,d} ∫ (∂_a ∂_b ∂_c ∂_d f)² = ∫ (Δ² f)²` and full 5-level `(9 R_0²)^{4 - m}`
   (`m = 0, 1, 2, 3, 4`) `H⁴(ℝ³)` Sobolev coercivity ladder.
2. `stationaryNullOpticalLag3D` & `stationaryFermatArrivalDist3D_eq_randersBoundaryDist3D`:
   Exact stationary `(3+1)`D Lorentzian null-geodesic (`ds² = 0, dt > 0`) Fermat optical arrival
   functional and equivalence with `randersBoundaryDist3D`.
3. `full_randers_9param_harmonic_coulomb_H4_H1_disjoint_patch_log_stability_3D`,
   `stationary_spacetime_deDonder_coulomb_fermat_disjoint_patch_log_stability_3D`,
   `doubly_solenoidal_full_randers_9param_H4_H1_disjoint_patch_log_stability_3D`, &
   `full_randers_9param_harmonic_coulomb_disjoint_patch_exact_uniqueness_3D`:
   Headline zero-gauge **9-parameter `H⁴(ℝ³) × H¹(ℝ³)`** disjoint-patch squared-logarithmic
   stability and exact pointwise uniqueness `(∀ z i j, h₁ z i j = h₂ z i j) ∧ (∀ z, A₁ z = A₂ z)`.
4. `dual_randers_kappa_one_and_longitudinal_gauge_obstruction_3D` &
   `concrete_full_randers_9param_harmonic_coulomb_witness_3D`:
   Sharpness of **both** gauge conditions (`κ ≠ 1` and `div A = 0`) + non-vacuous joint 9-component
   (`(h_wit, A_wit)`) Transverse-Traceless full-shear metric + solenoidal vortex drift witness.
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

namespace MathlibExt.Analysis.Scattering.FullRandersAnisotropicHarmonicBoundaryRigidity3D

/-! ## Section 1: Exact 4th-Order Calderón–Zygmund `Ḣ⁴`–Biharmonic `L²` Isometry, Full 5-Level
    `H⁴(ℝ³)` Sobolev Coercivity Ladder & Stationary-Spacetime Fermat Optical Bridge -/

/-- **Joint `(κ, Coulomb)` Harmonic–Solenoidal Coordinate Gauge on `(h, A)`:**
`h` satisfies `IsKappaHarmonicGauge3D κ h` (`(div h)_j = κ ∂_j (tr h)`) and `A` satisfies Coulomb /
incompressible solenoidality `∀ z, divVec3D A z = 0`. -/
def IsKappaHarmonicCoulombGauge3D (κ : ℝ) (h : AnisoMatR 3) (A : R3 → R3) : Prop :=
  IsKappaHarmonicGauge3D κ h ∧ ∀ z : R3, divVec3D A z = 0

/-- **Einstein–De Donder + Coulomb Stationary Harmonic Coordinate Gauge (`κ = 1 / 2`):** -/
def IsDeDonderCoulombGauge3D (h : AnisoMatR 3) (A : R3 → R3) : Prop :=
  IsKappaHarmonicCoulombGauge3D (1 / 2) h A

/-- **Sharafutdinov–Helmholtz Doubly Solenoidal Coordinate Gauge
(`κ = 0`, `div h = 0 ∧ div A = 0`):** -/
def IsDoublySolenoidalRandersGauge3D (h : AnisoMatR 3) (A : R3 → R3) : Prop :=
  IsKappaHarmonicCoulombGauge3D 0 h A

/-- **Exact 4th-Order Calderón–Zygmund `Ḣ⁴(ℝ³)`–Biharmonic `L²(ℝ³)` Isometry:**
For any `C⁵` scalar field `f : R3 → ℝ` vanishing outside `closedBall 0 R_0` (`0 < R_0`),
$$\sum_{a=0}^{2} \sum_{b=0}^{2} \sum_{c=0}^{2} \sum_{d=0}^{2}
  \int_{\mathbb{R}^3} (\partial_a \partial_b \partial_c \partial_d f(z))^2\, dz
  = \int_{\mathbb{R}^3} (\Delta^2 f(z))^2\, dz!$$ -/
theorem fourth_partials_L2_eq_biharmonic_L2_3D {R_0 : ℝ} (hR0 : 0 < R_0)
    {f : R3 → ℝ} (hf_cd : ContDiff ℝ (5 : ℕ∞) f)
    (hf_supp : ∀ z : R3, R_0 < ‖z‖ → f z = 0) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (dR3 d f))) z) ^ 2) =
      ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D f) z) ^ 2 := by
  have hlap_cd3 : ContDiff ℝ (3 : ℕ∞) (lapAnisoScalar3D f) :=
    contDiff_lapAnisoScalar3D (m := 3) (hf_cd : ContDiff ℝ ((3 + 2 : ℕ) : ℕ∞) f)
  have hlap_supp : ∀ z : R3, R_0 < ‖z‖ → lapAnisoScalar3D f z = 0 :=
    fun _ hz => lapAnisoScalar3D_eq_zero_of_outside hf_supp hz
  have hinner : ∀ c d : Fin 3,
      (∑ a : Fin 3, ∑ b : Fin 3, ∫ z : R3, (dR3 a (dR3 b (dR3 c (dR3 d f))) z) ^ 2) =
        ∫ z : R3, (dR3 c (dR3 d (lapAnisoScalar3D f)) z) ^ 2 := fun c d => by
    have hd_cd4 : ContDiff ℝ (4 : ℕ∞) (dR3 d f) :=
      contDiff_nat_dR3 (m := 4) d (hf_cd : ContDiff ℝ ((4 + 1 : ℕ) : ℕ∞) f)
    have hcd_cd3 : ContDiff ℝ (3 : ℕ∞) (dR3 c (dR3 d f)) :=
      contDiff_nat_dR3 (m := 3) c (hd_cd4 : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) _)
    have hcd_supp : ∀ z : R3, R_0 < ‖z‖ → dR3 c (dR3 d f) z = 0 :=
      fun _ hz => dR3_eq_zero_of_outside (fun _ hw => dR3_eq_zero_of_outside hf_supp d hw) c hz
    rw [hessian_L2_eq_laplacian_L2_3D hR0 hcd_cd3 hcd_supp]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    have hc1 : lapAnisoScalar3D (dR3 c (dR3 d f)) z = dR3 c (lapAnisoScalar3D (dR3 d f)) z :=
      (dR3_lapAnisoScalar3D_comm (hd_cd4.of_le (by norm_num)) c z).symm
    have hc2 : lapAnisoScalar3D (dR3 d f) = dR3 d (lapAnisoScalar3D f) :=
      funext fun y => (dR3_lapAnisoScalar3D_comm (hf_cd.of_le (by norm_num)) d y).symm
    rw [hc1, hc2]
  have h1 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (dR3 d f))) z) ^ 2) =
      ∑ c : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (dR3 d f))) z) ^ 2 :=
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
  have h2 : (∑ c : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (dR3 d f))) z) ^ 2) =
      ∑ c : Fin 3, ∑ d : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (dR3 d f))) z) ^ 2 :=
    Finset.sum_congr rfl fun _ _ =>
      (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
  rw [h1, h2]
  simp_rw [hinner]
  exact hessian_L2_eq_laplacian_L2_3D hR0 hlap_cd3 hlap_supp

/-- **Sharp 3D Compact-Support Gradient–Laplacian `L²` Coercivity
(`∑_k ∫ (∂_k g)² ≤ 9 R_0² ∫ (Δ g)²`):** -/
theorem grad_L2_le_nine_R0_sq_laplacian_L2_3D {R_0 : ℝ} (hR0 : 0 < R_0)
    {g : R3 → ℝ} (hg_cd : ContDiff ℝ (2 : ℕ∞) g)
    (hg_supp : ∀ z : R3, R_0 < ‖z‖ → g z = 0) :
    (∑ k : Fin 3, ∫ z : R3, (dR3 k g z) ^ 2) ≤
      9 * R_0 ^ 2 * ∫ z : R3, (lapAnisoScalar3D g z) ^ 2 := by
  have hibp := ibp_grad_sq_eq_neg_mul_lap_3D hR0 hg_cd hg_supp
  have hlap_c : Continuous (lapAnisoScalar3D g) :=
    (contDiff_lapAnisoScalar3D (m := 0) (hg_cd : ContDiff ℝ ((0 + 2 : ℕ) : ℕ∞) g)).continuous
  have hcs_g : ∀ {u : R3 → ℝ}, Continuous u → (∀ z : R3, R_0 < ‖z‖ → u z = 0) →
      Integrable u volume := fun {u} huc hus =>
    huc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          exact hz (hus z (not_le.mp hgt)))
  have hint_prod : Integrable (fun z : R3 => -(g z * lapAnisoScalar3D g z)) volume :=
    hcs_g (hg_cd.continuous.mul hlap_c).neg fun z hz => by simp [hg_supp z hz]
  have hint_g2 : Integrable (fun z : R3 => (g z) ^ 2) volume :=
    hcs_g (hg_cd.continuous.pow 2) fun z hz => by simp [hg_supp z hz]
  have hint_l2 : Integrable (fun z : R3 => (lapAnisoScalar3D g z) ^ 2) volume :=
    hcs_g (hlap_c.pow 2) fun z hz => by simp [lapAnisoScalar3D_eq_zero_of_outside hg_supp hz]
  have hu1 : Integrable (fun z : R3 => (1 / (18 * R_0 ^ 2)) * (g z) ^ 2) volume :=
    hint_g2.const_mul _
  have hu2 : Integrable (fun z : R3 => ((9 / 2 : ℝ) * R_0 ^ 2) * (lapAnisoScalar3D g z) ^ 2)
      volume := hint_l2.const_mul _
  have hu12 : Integrable
      (fun z : R3 =>
        (1 / (18 * R_0 ^ 2)) * (g z) ^ 2 +
          ((9 / 2 : ℝ) * R_0 ^ 2) * (lapAnisoScalar3D g z) ^ 2) volume := hu1.add hu2
  have hpt : ∀ z : R3,
      -(g z * lapAnisoScalar3D g z) ≤
        (1 / (18 * R_0 ^ 2)) * (g z) ^ 2 +
          ((9 / 2 : ℝ) * R_0 ^ 2) * (lapAnisoScalar3D g z) ^ 2 := fun z => by
    have hR2_pos : 0 < R_0 ^ 2 := sq_pos_of_pos hR0
    have hsq : 0 ≤ (g z + 9 * R_0 ^ 2 * lapAnisoScalar3D g z) ^ 2 := sq_nonneg _
    have hdiv := div_nonneg hsq (by positivity : (0 : ℝ) ≤ 18 * R_0 ^ 2)
    have hexp : (g z + 9 * R_0 ^ 2 * lapAnisoScalar3D g z) ^ 2 / (18 * R_0 ^ 2) =
        (1 / (18 * R_0 ^ 2)) * (g z) ^ 2 + ((9 / 2 : ℝ) * R_0 ^ 2) * (lapAnisoScalar3D g z) ^ 2 +
          g z * lapAnisoScalar3D g z := by
      field_simp [hR2_pos.ne']
      ring
    linarith
  have hm := integral_mono_ae hint_prod hu12 (Eventually.of_forall hpt)
  rw [integral_neg, integral_add hu1 hu2, integral_const_mul, integral_const_mul] at hm
  have hcoerc := laplacian_coercivity_L2_3D hR0 hg_cd hg_supp
  have hmul := mul_le_mul_of_nonneg_left hcoerc (by positivity : (0 : ℝ) ≤ 1 / (18 * R_0 ^ 2))
  have hsimp : (1 / (18 * R_0 ^ 2)) * (81 * R_0 ^ 4 * ∫ z : R3, (lapAnisoScalar3D g z) ^ 2) =
      ((9 / 2 : ℝ) * R_0 ^ 2) * ∫ z : R3, (lapAnisoScalar3D g z) ^ 2 := by
    field_simp [hR0.ne']
    ring
  linarith

/-- **Full 5-Level `H⁴(ℝ³)` Sobolev Jet Coercivity Ladder (`m = 0, 1, 2, 3, 4`):**
For any `C⁵` scalar field `f : R3 → ℝ` vanishing outside `closedBall 0 R_0` (`0 < R_0`), all five
homogeneous Sobolev seminorms of order `0, 1, 2, 3, 4` are controlled by `∫ (Δ² f)²` with exact
geometric constants `(9 R_0²)^{4 - m}` (`6561 R_0⁸`, `729 R_0⁶`, `81 R_0⁴`, `9 R_0²`, `1`)! -/
theorem full_H4_sobolev_jet_le_biharmonic_L2_3D {R_0 : ℝ} (hR0 : 0 < R_0)
    {f : R3 → ℝ} (hf_cd : ContDiff ℝ (5 : ℕ∞) f)
    (hf_supp : ∀ z : R3, R_0 < ‖z‖ → f z = 0) :
    (∫ z : R3, (f z) ^ 2 ≤
      6561 * R_0 ^ 8 * ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D f) z) ^ 2) ∧
    ((∑ a : Fin 3, ∫ z : R3, (dR3 a f z) ^ 2) ≤
      729 * R_0 ^ 6 * ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D f) z) ^ 2) ∧
    ((∑ a : Fin 3, ∑ b : Fin 3, ∫ z : R3, (dR3 a (dR3 b f) z) ^ 2) ≤
      81 * R_0 ^ 4 * ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D f) z) ^ 2) ∧
    ((∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∫ z : R3, (dR3 a (dR3 b (dR3 c f)) z) ^ 2) ≤
      9 * R_0 ^ 2 * ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D f) z) ^ 2) ∧
    ((∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (dR3 d f))) z) ^ 2) =
      ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D f) z) ^ 2) := by
  have hlap_cd3 : ContDiff ℝ (3 : ℕ∞) (lapAnisoScalar3D f) :=
    contDiff_lapAnisoScalar3D (m := 3) (hf_cd : ContDiff ℝ ((3 + 2 : ℕ) : ℕ∞) f)
  have hlap_supp : ∀ z : R3, R_0 < ‖z‖ → lapAnisoScalar3D f z = 0 :=
    fun _ hz => lapAnisoScalar3D_eq_zero_of_outside hf_supp hz
  have hlap_L2 := laplacian_coercivity_L2_3D hR0 (hlap_cd3.of_le (by norm_num)) hlap_supp
  have h0 := biharmonic_coercivity_L2_3D hR0 (hf_cd.of_le (by norm_num)) hf_supp
  have h1 : (∑ a : Fin 3, ∫ z : R3, (dR3 a f z) ^ 2) ≤
      729 * R_0 ^ 6 * ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D f) z) ^ 2 := by
    calc (∑ a : Fin 3, ∫ z : R3, (dR3 a f z) ^ 2)
        ≤ 9 * R_0 ^ 2 * ∫ z : R3, (lapAnisoScalar3D f z) ^ 2 :=
          grad_L2_le_nine_R0_sq_laplacian_L2_3D hR0 (hf_cd.of_le (by norm_num)) hf_supp
      _ ≤ 9 * R_0 ^ 2 * (81 * R_0 ^ 4 * ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D f) z) ^ 2) :=
          mul_le_mul_of_nonneg_left hlap_L2 (by positivity)
      _ = 729 * R_0 ^ 6 * ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D f) z) ^ 2 := by ring
  have h2 : (∑ a : Fin 3, ∑ b : Fin 3, ∫ z : R3, (dR3 a (dR3 b f) z) ^ 2) ≤
      81 * R_0 ^ 4 * ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D f) z) ^ 2 := by
    rw [hessian_L2_eq_laplacian_L2_3D hR0 (hf_cd.of_le (by norm_num)) hf_supp]
    exact hlap_L2
  have h3 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∫ z : R3, (dR3 a (dR3 b (dR3 c f)) z) ^ 2) ≤
      9 * R_0 ^ 2 * ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D f) z) ^ 2 := by
    have hinner : ∀ c : Fin 3,
        (∑ a : Fin 3, ∑ b : Fin 3, ∫ z : R3, (dR3 a (dR3 b (dR3 c f)) z) ^ 2) =
          ∫ z : R3, (dR3 c (lapAnisoScalar3D f) z) ^ 2 := fun c => by
      have hc_cd3 : ContDiff ℝ (3 : ℕ∞) (dR3 c f) :=
        contDiff_nat_dR3 (m := 3) c ((hf_cd.of_le (by norm_num)) : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) f)
      have hc_supp : ∀ z : R3, R_0 < ‖z‖ → dR3 c f z = 0 :=
        fun _ hz => dR3_eq_zero_of_outside hf_supp c hz
      rw [hessian_L2_eq_laplacian_L2_3D hR0 hc_cd3 hc_supp]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [(dR3_lapAnisoScalar3D_comm (hf_cd.of_le (by norm_num)) c z).symm]
    have hswap : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          ∫ z : R3, (dR3 a (dR3 b (dR3 c f)) z) ^ 2) =
        ∑ c : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          ∫ z : R3, (dR3 a (dR3 b (dR3 c f)) z) ^ 2 :=
      (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
    rw [hswap]
    simp_rw [hinner]
    exact grad_L2_le_nine_R0_sq_laplacian_L2_3D hR0 (hlap_cd3.of_le (by norm_num)) hlap_supp
  exact ⟨h0, h1, h2, h3, fourth_partials_L2_eq_biharmonic_L2_3D hR0 hf_cd hf_supp⟩

/-- **Stationary `(3+1)`D Lorentzian Spacetime Line Element & Null-Ray Fermat Arrival Functional:**
For a stationary spacetime metric `ds² = -(dt - ⟨ω(z), dx⟩)² + ⟨dx, g(z) dx⟩` on `ℝ × Ω` with
spatial metric `g(z)` and gravitomagnetic frame-dragging 1-form `ω(z)`, a future-directed spatial
ray segment `(z, v)` satisfies the null condition `ds² = 0` (`(dt - ⟨ω(z), v⟩)² = v^T g(z) v` with
`dt - ⟨ω(z), v⟩ ≥ 0` and `0 ≤ v^T g(z) v`) iff the coordinate arrival-time increment is the Fermat
optical Lagrangian `dt = √(v^T g(z) v) + ⟨ω(z), v⟩`. -/
noncomputable def stationaryNullOpticalLag3D (g : AnisoMatR 3) (ω : R3 → R3) (z v : R3) : ℝ :=
  Real.sqrt (dotProduct v.ofLp ((g z).mulVec v.ofLp)) + ⟪ω z, v⟫

/-- Exact null Lorentzian (`ds² = 0`) characterization of `stationaryNullOpticalLag3D`: whenever
`0 ≤ v^T g(z) v`, `dt = stationaryNullOpticalLag3D g ω z v` is the unique root with
`dt - ⟪ω z, v⟫ ≥ 0` of `-(dt - ⟪ω z, v⟫)² + v^T g(z) v = 0`! -/
theorem stationaryNullOpticalLag3D_null_cone_iff (g : AnisoMatR 3) (ω : R3 → R3) (z v : R3)
    (hg_nn : 0 ≤ dotProduct v.ofLp ((g z).mulVec v.ofLp)) (dt : ℝ) :
    (-(dt - ⟪ω z, v⟫) ^ 2 + dotProduct v.ofLp ((g z).mulVec v.ofLp) = 0 ∧
      0 ≤ dt - ⟪ω z, v⟫) ↔
      dt = stationaryNullOpticalLag3D g ω z v := by
  unfold stationaryNullOpticalLag3D
  set r : ℝ := Real.sqrt (dotProduct v.ofLp ((g z).mulVec v.ofLp))
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  constructor
  · rintro ⟨hnull, hfut⟩
    have hsq : (dt - ⟪ω z, v⟫) ^ 2 = r ^ 2 := by
      dsimp only [r]; rw [Real.sq_sqrt hg_nn]; linarith
    have hfac : (dt - ⟪ω z, v⟫ - r) * (dt - ⟪ω z, v⟫ + r) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · linarith
  · intro hdt
    subst hdt
    refine ⟨?_, by linarith⟩
    have hsub : r + ⟪ω z, v⟫ - ⟪ω z, v⟫ = r := by ring
    rw [hsub]; dsimp only [r]; rw [Real.sq_sqrt hg_nn]; ring

/-- Stationary Fermat light-arrival boundary travel time between boundary points `p, q ∈ Ω`:
infimum over `C¹` spatial curves `γ : ℝ → R3` (`AdmissibleCurve Ω p q γ`) of
`∫ t in (0 : ℝ)..1, stationaryNullOpticalLag3D g ω (γ t) (deriv γ t)`. -/
noncomputable def stationaryFermatArrivalDist3D (Ω : Set R3) (g : AnisoMatR 3) (ω : R3 → R3)
    (p q : R3) : ℝ :=
  sInf {L : ℝ | ∃ γ : ℝ → R3,
    AdmissibleCurve Ω p q γ ∧
      L = ∫ t in (0 : ℝ)..1, stationaryNullOpticalLag3D g ω (γ t) (deriv γ t)}

/-- Exact equivalence between stationary Lorentzian Fermat light-arrival travel times
`stationaryFermatArrivalDist3D` and 3D Randers–Finsler boundary distance `randersBoundaryDist3D`! -/
theorem stationaryFermatArrivalDist3D_eq_randersBoundaryDist3D
    (Ω : Set R3) (g : AnisoMatR 3) (ω : R3 → R3) (p q : R3) :
    stationaryFermatArrivalDist3D Ω g ω p q = randersBoundaryDist3D Ω g ω p q :=
  rfl

/-! ## Section 2: Full 9-Parameter Zero-Gauge `H⁴(ℝ³) × H¹(ℝ³)` Disjoint-Patch Squared-Logarithmic
    Stability & Exact Pointwise Uniqueness in `(κ, Coulomb)` Harmonic–Solenoidal Gauge (`κ ≠ 1`) -/

/-- **Headline Full 9-Parameter Zero-Gauge 3D Nonlinear Randers–Finsler Disjoint-Patch
(`Γ_- ∩ Γ_+ = ∅`) `H⁴(ℝ³) × H¹(ℝ³)` Squared-Logarithmic Stability Theorem (`κ ≠ 1`):**
For any `κ ≠ 1` (including Einstein–De Donder harmonic coordinates `κ = 1/2` and Sharafutdinov
solenoidal gauge `κ = 0`), any two near-flat `C⁵` symmetric `3 × 3` anisotropic metric
perturbations `h₁, h₂ : AnisoMatR 3`, and any two `C²` magnetic / Zermelo drift vector fields
`A₁, A₂ : R3 → R3` supported in `closedBall 0 R_0 ⊂ closedBall 0 R_Ω` (`3 * R_0 ≤ R_Ω`)
satisfying `IsKappaHarmonicCoulombGauge3D κ h_m A_m`, bidirectional Randers–Finsler travel-time
discrepancy `≤ δ` measured **exclusively across strictly disjoint antipodal caps** `Γ_- × Γ_+`
simultaneously controls:
- **all 5 Sobolev levels (`L²`, `Ḣ¹`, `Ḣ²`, `Ḣ³`, `Ḣ⁴`) of all 6 metric components** `h₁ - h₂`, and
- **both `L²` and `Ḣ¹` of all 3 magnetic / drift vector components** `A₁ - A₂`,
at the **sharp `O(1 / (log(1 / η_eff))²)` squared-log rate** with **zero gauge quotient**! -/
theorem full_randers_9param_harmonic_coulomb_H4_H1_disjoint_patch_log_stability_3D
    {R_0 R_Ω η_dir η_cap ε L_grad L_A M_SV0 M_SV1 M_F0 M_F1 κ δ : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hδ_nn : 0 ≤ δ) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hLg_nn : 0 ≤ L_grad) (hLA_nn : 0 ≤ L_A)
    (hMw_le : (R_Ω * (L_grad + 2 * L_A) + 1) * ε ≤ 1 / 2)
    (hMSV0_nn : 0 ≤ M_SV0) (hMSV1_nn : 0 ≤ M_SV1)
    (hMF0_nn : 0 ≤ M_F0) (hMF1_nn : 0 ≤ M_F1)
    (hκ : κ ≠ 1) {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {h₁ h₂ : AnisoMatR 3} {A₁ A₂ : R3 → R3}
    (hh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₁ z i j))
    (hh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₂ z i j))
    (hh₁_symm : ∀ z : R3, (h₁ z).IsSymm) (hh₂_symm : ∀ z : R3, (h₂ z).IsSymm)
    (hsupp_h₁ : ∀ z : R3, R_0 < ‖z‖ → h₁ z = 0)
    (hsupp_h₂ : ∀ z : R3, R_0 < ‖z‖ → h₂ z = 0)
    (hA₁_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₁ z k))
    (hA₂_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₂ z k))
    (hsupp_A₁ : ∀ z : R3, R_0 < ‖z‖ → A₁ z = 0)
    (hsupp_A₂ : ∀ z : R3, R_0 < ‖z‖ → A₂ z = 0)
    (hgauge₁ : IsKappaHarmonicCoulombGauge3D κ h₁ A₁)
    (hgauge₂ : IsKappaHarmonicCoulombGauge3D κ h₂ A₂)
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
    (hfwd_data : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) A₁ p q -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) A₂ p q| ≤ δ)
    (hrev_data : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) A₁ q p -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) A₂ q p| ≤ δ)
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
    let K_κ := 2 + (6 * κ ^ 2) / (1 - κ) ^ 2
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h₁ z i j - h₂ z i j) ^ 2) ≤
      6561 * R_0 ^ 8 * K_κ * (C_SV / (Real.log (1 / η_eff)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3,
        ∫ z : R3, (dR3 a (fun y => h₁ y i j - h₂ y i j) z) ^ 2) ≤
      729 * R_0 ^ 6 * K_κ * (C_SV / (Real.log (1 / η_eff)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (fun y => h₁ y i j - h₂ y i j)) z) ^ 2) ≤
      81 * R_0 ^ 4 * K_κ * (C_SV / (Real.log (1 / η_eff)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (fun y => h₁ y i j - h₂ y i j))) z) ^ 2) ≤
      9 * R_0 ^ 2 * K_κ * (C_SV / (Real.log (1 / η_eff)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (dR3 d (fun y => h₁ y i j - h₂ y i j)))) z) ^ 2) ≤
      K_κ * (C_SV / (Real.log (1 / η_eff)) ^ 2)) ∧
    ((∑ k : Fin 3, ∫ z : R3, (A₁ z k - A₂ z k) ^ 2) ≤
      ((9 / 2 : ℝ) * R_0 ^ 2 * C_F) / (Real.log (1 / η_eff)) ^ 2) ∧
    ((∑ a : Fin 3, ∑ k : Fin 3, ∫ z : R3, (dR3 a (fun y => A₁ y k - A₂ y k) z) ^ 2) ≤
      ((1 / 2 : ℝ) * C_F) / (Real.log (1 / η_eff)) ^ 2) := by
  intro α N θ_α L C_cal η_eff A_SV C_SV A_F C_F K_κ
  obtain ⟨hdisj, hSV_L2, hcurl_L2⟩ := randers_disjoint_patch_simultaneous_log_stability_3D
    hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le hδ_nn hε_nn hε_le hLg_nn hLA_nn hMw_le
    hMSV0_nn hMSV1_nn hMF0_nn hMF1_nn hθ₀
    hh₁_cd hh₂_cd hh₁_symm hh₂_symm hsupp_h₁ hsupp_h₂
    hh₁_op hh₂_op hQ₁_lip hQ₂_lip hSV₁_bd hSV₂_bd hSV₁_d hSV₂_d
    hA₁_cd hA₂_cd hsupp_A₁ hsupp_A₂ hA₁_bd hA₂_bd hA₁_lip hA₂_lip
    hF₁_bd hF₂_bd hF₁_d hF₂_d hfwd_data hrev_data hη_pos hη_lt1
  -- 1. Metric H⁴ Sobolev jet via kappa_harmonic_biharmonic_L2_le_saintVenant_L2_3D:
  let hd : AnisoMatR 3 := fun z => h₁ z - h₂ z
  have hhd_cd5 : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => hd z i j) :=
    fun i j => (hh₁_cd i j).sub (hh₂_cd i j)
  have hhd_supp : ∀ z : R3, R_0 < ‖z‖ → hd z = 0 :=
    fun z hz => by change h₁ z - h₂ z = 0; rw [hsupp_h₁ z hz, hsupp_h₂ z hz, sub_self]
  have hhd_supp_ij : ∀ (i j : Fin 3) (z : R3), R_0 < ‖z‖ → hd z i j = 0 :=
    fun i j z hz => by change (h₁ z - h₂ z) i j = 0; rw [hsupp_h₁ z hz, hsupp_h₂ z hz]; simp
  have hhd_gauge : IsKappaHarmonicGauge3D κ hd :=
    isKappaHarmonicGauge3D_sub
      (fun i j => (hh₁_cd i j).of_le (by norm_num))
      (fun i j => (hh₂_cd i j).of_le (by norm_num))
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
          (fun r s => (hh₁_cd r s).of_le (by norm_num))
          (fun r s => (hh₂_cd r s).of_le (by norm_num)) z
        rw [congrFun (congrFun h1 i) j]
        rfl)
  rw [hSV_sum_eq] at hbih_le
  have hbih_bound : (∑ i : Fin 3, ∑ j : Fin 3,
        ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2) ≤
      K_κ * (C_SV / (Real.log (1 / η_eff)) ^ 2) :=
    hbih_le.trans (mul_le_mul_of_nonneg_left hSV_L2 (by positivity))
  have hjet := fun i j : Fin 3 =>
    full_H4_sobolev_jet_le_biharmonic_L2_3D hR0_pos (hhd_cd5 i j) (hhd_supp_ij i j)
  have hm0 : (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h₁ z i j - h₂ z i j) ^ 2) ≤
      6561 * R_0 ^ 8 * K_κ * (C_SV / (Real.log (1 / η_eff)) ^ 2) := by
    calc (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h₁ z i j - h₂ z i j) ^ 2)
        ≤ ∑ i : Fin 3, ∑ j : Fin 3, (6561 * R_0 ^ 8 *
            ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hjet i j).1
      _ = 6561 * R_0 ^ 8 * (∑ i : Fin 3, ∑ j : Fin 3,
            ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ 6561 * R_0 ^ 8 * (K_κ * (C_SV / (Real.log (1 / η_eff)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbih_bound (by positivity)
      _ = 6561 * R_0 ^ 8 * K_κ * (C_SV / (Real.log (1 / η_eff)) ^ 2) := by ring
  have hm1 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3,
        ∫ z : R3, (dR3 a (fun y => h₁ y i j - h₂ y i j) z) ^ 2) ≤
      729 * R_0 ^ 6 * K_κ * (C_SV / (Real.log (1 / η_eff)) ^ 2) := by
    calc (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3,
            ∫ z : R3, (dR3 a (fun y => h₁ y i j - h₂ y i j) z) ^ 2)
        ≤ ∑ i : Fin 3, ∑ j : Fin 3, (729 * R_0 ^ 6 *
            ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hjet i j).2.1
      _ = 729 * R_0 ^ 6 * (∑ i : Fin 3, ∑ j : Fin 3,
            ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ 729 * R_0 ^ 6 * (K_κ * (C_SV / (Real.log (1 / η_eff)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbih_bound (by positivity)
      _ = 729 * R_0 ^ 6 * K_κ * (C_SV / (Real.log (1 / η_eff)) ^ 2) := by ring
  have hm2 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (fun y => h₁ y i j - h₂ y i j)) z) ^ 2) ≤
      81 * R_0 ^ 4 * K_κ * (C_SV / (Real.log (1 / η_eff)) ^ 2) := by
    calc (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
            ∫ z : R3, (dR3 a (dR3 b (fun y => h₁ y i j - h₂ y i j)) z) ^ 2)
        ≤ ∑ i : Fin 3, ∑ j : Fin 3, (81 * R_0 ^ 4 *
            ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hjet i j).2.2.1
      _ = 81 * R_0 ^ 4 * (∑ i : Fin 3, ∑ j : Fin 3,
            ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ 81 * R_0 ^ 4 * (K_κ * (C_SV / (Real.log (1 / η_eff)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbih_bound (by positivity)
      _ = 81 * R_0 ^ 4 * K_κ * (C_SV / (Real.log (1 / η_eff)) ^ 2) := by ring
  have hm3 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (fun y => h₁ y i j - h₂ y i j))) z) ^ 2) ≤
      9 * R_0 ^ 2 * K_κ * (C_SV / (Real.log (1 / η_eff)) ^ 2) := by
    calc (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
            ∫ z : R3, (dR3 a (dR3 b (dR3 c (fun y => h₁ y i j - h₂ y i j))) z) ^ 2)
        ≤ ∑ i : Fin 3, ∑ j : Fin 3, (9 * R_0 ^ 2 *
            ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hjet i j).2.2.2.1
      _ = 9 * R_0 ^ 2 * (∑ i : Fin 3, ∑ j : Fin 3,
            ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ 9 * R_0 ^ 2 * (K_κ * (C_SV / (Real.log (1 / η_eff)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbih_bound (by positivity)
      _ = 9 * R_0 ^ 2 * K_κ * (C_SV / (Real.log (1 / η_eff)) ^ 2) := by ring
  have hm4 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (dR3 d (fun y => h₁ y i j - h₂ y i j)))) z) ^ 2) ≤
      K_κ * (C_SV / (Real.log (1 / η_eff)) ^ 2) := by
    have heq4 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          ∫ z : R3, (dR3 a (dR3 b (dR3 c (dR3 d (fun y => h₁ y i j - h₂ y i j)))) z) ^ 2) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hjet i j).2.2.2.2
    rw [heq4]
    exact hbih_bound
  -- 2. Vector field L² and H¹ bounds in Coulomb gauge divVec3D A_m = 0:
  let Bd : R3 → R3 := fun z => A₁ z - A₂ z
  have hBd_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => Bd z k) :=
    fun k => (hA₁_cd k).sub (hA₂_cd k)
  have hBd_supp : ∀ z : R3, R_0 < ‖z‖ → Bd z = 0 :=
    fun z hz => by change A₁ z - A₂ z = 0; rw [hsupp_A₁ z hz, hsupp_A₂ z hz, sub_self]
  have hBd_div0 : ∀ z : R3, divVec3D Bd z = 0 := fun z => by
    rw [divVec3D_sub (fun k => (hA₁_cd k).of_le (by norm_num))
      (fun k => (hA₂_cd k).of_le (by norm_num)) z, hgauge₁.2 z, hgauge₂.2 z, sub_self]
  obtain ⟨hBd_H1, hBd_L2⟩ :=
    solenoidal_vec_L2_and_H1_le_curl3D_L2 hR0_pos hBd_cd hBd_supp hBd_div0
  have hcurl_Bd_eq : (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D Bd z i j) ^ 2) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D A₁ z i j - curl3D A₂ z i j) ^ 2 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      integral_congr_ae (Eventually.of_forall fun z => by
        dsimp only
        rw [MovingMediumAcousticBoundaryRigidity3D.curl3D_sub
          (fun k => (hA₁_cd k).of_le (by norm_num))
          (fun k => (hA₂_cd k).of_le (by norm_num)) z i j])
  rw [hcurl_Bd_eq] at hBd_H1 hBd_L2
  have hA_L2 : (∑ k : Fin 3, ∫ z : R3, (A₁ z k - A₂ z k) ^ 2) ≤
      ((9 / 2 : ℝ) * R_0 ^ 2 * C_F) / (Real.log (1 / η_eff)) ^ 2 := by
    calc (∑ k : Fin 3, ∫ z : R3, (A₁ z k - A₂ z k) ^ 2)
        ≤ ((9 / 2 : ℝ) * R_0 ^ 2) *
            ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D A₁ z i j - curl3D A₂ z i j) ^ 2 := hBd_L2
      _ ≤ ((9 / 2 : ℝ) * R_0 ^ 2) * (C_F / (Real.log (1 / η_eff)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcurl_L2 (by positivity)
      _ = ((9 / 2 : ℝ) * R_0 ^ 2 * C_F) / (Real.log (1 / η_eff)) ^ 2 := by ring
  have hA_H1 : (∑ a : Fin 3, ∑ k : Fin 3, ∫ z : R3, (dR3 a (fun y => A₁ y k - A₂ y k) z) ^ 2) ≤
      ((1 / 2 : ℝ) * C_F) / (Real.log (1 / η_eff)) ^ 2 := by
    calc (∑ a : Fin 3, ∑ k : Fin 3, ∫ z : R3, (dR3 a (fun y => A₁ y k - A₂ y k) z) ^ 2)
        = (1 / 2 : ℝ) *
            ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D A₁ z i j - curl3D A₂ z i j) ^ 2 := hBd_H1
      _ ≤ (1 / 2 : ℝ) * (C_F / (Real.log (1 / η_eff)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcurl_L2 (by norm_num)
      _ = ((1 / 2 : ℝ) * C_F) / (Real.log (1 / η_eff)) ^ 2 := by ring
  exact ⟨hdisj, hm0, hm1, hm2, hm3, hm4, hA_L2, hA_H1⟩

/-- **Stationary `(3+1)`D Lorentzian Fermat Optical Disjoint-Patch Stability in Einstein–De Donder
(`κ = 1/2`) + Coulomb Harmonic Stationary Gauge (`9` Independent Spacetime Metric Components):**
Bidirectional null light-arrival travel-time discrepancy `≤ δ` across strictly disjoint celestial /
boundary patches `Γ_- × Γ_+` simultaneously bounds the full `H⁴(ℝ³)` Sobolev jet of all 6 spatial
metric components `h₁ - h₂` (constants `52488 R_0⁸`, `5832 R_0⁶`, `648 R_0⁴`, `72 R_0²`, `8`) and
the full `H¹(ℝ³)` Sobolev jet of all 3 gravitomagnetic frame-dragging components `ω₁ - ω₂`! -/
theorem stationary_spacetime_deDonder_coulomb_fermat_disjoint_patch_log_stability_3D
    {R_0 R_Ω η_dir η_cap ε L_grad L_A M_SV0 M_SV1 M_F0 M_F1 δ : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hδ_nn : 0 ≤ δ) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hLg_nn : 0 ≤ L_grad) (hLA_nn : 0 ≤ L_A)
    (hMw_le : (R_Ω * (L_grad + 2 * L_A) + 1) * ε ≤ 1 / 2)
    (hMSV0_nn : 0 ≤ M_SV0) (hMSV1_nn : 0 ≤ M_SV1)
    (hMF0_nn : 0 ≤ M_F0) (hMF1_nn : 0 ≤ M_F1)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {h₁ h₂ : AnisoMatR 3} {ω₁ ω₂ : R3 → R3}
    (hh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₁ z i j))
    (hh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₂ z i j))
    (hh₁_symm : ∀ z : R3, (h₁ z).IsSymm) (hh₂_symm : ∀ z : R3, (h₂ z).IsSymm)
    (hsupp_h₁ : ∀ z : R3, R_0 < ‖z‖ → h₁ z = 0)
    (hsupp_h₂ : ∀ z : R3, R_0 < ‖z‖ → h₂ z = 0)
    (hω₁_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => ω₁ z k))
    (hω₂_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => ω₂ z k))
    (hsupp_ω₁ : ∀ z : R3, R_0 < ‖z‖ → ω₁ z = 0)
    (hsupp_ω₂ : ∀ z : R3, R_0 < ‖z‖ → ω₂ z = 0)
    (hgauge₁ : IsDeDonderCoulombGauge3D h₁ ω₁)
    (hgauge₂ : IsDeDonderCoulombGauge3D h₂ ω₂)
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
    (hω₁_bd : ∀ z : R3, ‖ω₁ z‖ ≤ ε) (hω₂_bd : ∀ z : R3, ‖ω₂ z‖ ≤ ε)
    (hω₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => ⟪θ, ω₁ y⟫) z w| ≤ (L_A * ε) * ‖w‖)
    (hω₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => ⟪θ, ω₂ y⟫) z w| ≤ (L_A * ε) * ‖w‖)
    (hF₁_bd : ∀ (z : R3) (i j : Fin 3), |curl3D ω₁ z i j| ≤ M_F0)
    (hF₂_bd : ∀ (z : R3) (i j : Fin 3), |curl3D ω₂ z i j| ≤ M_F0)
    (hF₁_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => curl3D ω₁ y i j) z| ≤ M_F1)
    (hF₂_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => curl3D ω₂ y i j) z| ≤ M_F1)
    (hfwd_fermat : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |stationaryFermatArrivalDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) ω₁ p q -
        stationaryFermatArrivalDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) ω₂ p q| ≤ δ)
    (hrev_fermat : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |stationaryFermatArrivalDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) ω₁ q p -
        stationaryFermatArrivalDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) ω₂ q p| ≤ δ)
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
    ((∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h₁ z i j - h₂ z i j) ^ 2) ≤
      (52488 * R_0 ^ 8 * C_SV) / (Real.log (1 / η_eff)) ^ 2) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3,
        ∫ z : R3, (dR3 a (fun y => h₁ y i j - h₂ y i j) z) ^ 2) ≤
      (5832 * R_0 ^ 6 * C_SV) / (Real.log (1 / η_eff)) ^ 2) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (fun y => h₁ y i j - h₂ y i j)) z) ^ 2) ≤
      (648 * R_0 ^ 4 * C_SV) / (Real.log (1 / η_eff)) ^ 2) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (fun y => h₁ y i j - h₂ y i j))) z) ^ 2) ≤
      (72 * R_0 ^ 2 * C_SV) / (Real.log (1 / η_eff)) ^ 2) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (dR3 d (fun y => h₁ y i j - h₂ y i j)))) z) ^ 2) ≤
      (8 * C_SV) / (Real.log (1 / η_eff)) ^ 2) ∧
    ((∑ k : Fin 3, ∫ z : R3, (ω₁ z k - ω₂ z k) ^ 2) ≤
      ((9 / 2 : ℝ) * R_0 ^ 2 * C_F) / (Real.log (1 / η_eff)) ^ 2) ∧
    ((∑ a : Fin 3, ∑ k : Fin 3, ∫ z : R3, (dR3 a (fun y => ω₁ y k - ω₂ y k) z) ^ 2) ≤
      ((1 / 2 : ℝ) * C_F) / (Real.log (1 / η_eff)) ^ 2) := by
  intro α N θ_α L C_cal η_eff A_SV C_SV A_F C_F
  have hfwd : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) ω₁ p q -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) ω₂ p q| ≤ δ := by
    intro p hp q hq
    simp_rw [← stationaryFermatArrivalDist3D_eq_randersBoundaryDist3D]
    exact hfwd_fermat p hp q hq
  have hrev : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) ω₁ q p -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) ω₂ q p| ≤ δ := by
    intro p hp q hq
    simp_rw [← stationaryFermatArrivalDist3D_eq_randersBoundaryDist3D]
    exact hrev_fermat p hp q hq
  obtain ⟨hdisj, b0, b1, b2, b3, b4, bA0, bA1⟩ :=
    full_randers_9param_harmonic_coulomb_H4_H1_disjoint_patch_log_stability_3D
      (κ := 1 / 2) hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le hδ_nn hε_nn hε_le
      hLg_nn hLA_nn hMw_le hMSV0_nn hMSV1_nn hMF0_nn hMF1_nn (by norm_num) hθ₀
      hh₁_cd hh₂_cd hh₁_symm hh₂_symm hsupp_h₁ hsupp_h₂
      hω₁_cd hω₂_cd hsupp_ω₁ hsupp_ω₂ hgauge₁ hgauge₂
      hh₁_op hh₂_op hQ₁_lip hQ₂_lip hSV₁_bd hSV₂_bd hSV₁_d hSV₂_d
      hω₁_bd hω₂_bd hω₁_lip hω₂_lip hF₁_bd hF₂_bd hF₁_d hF₂_d
      hfwd hrev hη_pos hη_lt1
  exact ⟨hdisj,
    b0.trans_eq (by ring),
    b1.trans_eq (by ring),
    b2.trans_eq (by ring),
    b3.trans_eq (by ring),
    b4.trans_eq (by ring),
    bA0, bA1⟩

/-- **Sharafutdinov–Helmholtz Doubly Solenoidal (`κ = 0`, `div h = 0 ∧ div A = 0`) Full 9-Parameter
Disjoint-Patch `H⁴(ℝ³) × H¹(ℝ³)` Squared-Logarithmic Stability Corollary:**
At `κ = 0` (`K_0 = 2`), bidirectional Randers–Finsler travel-time discrepancy `≤ δ` across strictly
disjoint caps `Γ_- × Γ_+` simultaneously bounds the 5-level `H⁴(ℝ³)` metric Sobolev jet with
constants `13122 R_0⁸`, `1458 R_0⁶`, `162 R_0⁴`, `18 R_0²`, `2` and the `H¹(ℝ³)` drift jet! -/
theorem doubly_solenoidal_full_randers_9param_H4_H1_disjoint_patch_log_stability_3D
    {R_0 R_Ω η_dir η_cap ε L_grad L_A M_SV0 M_SV1 M_F0 M_F1 δ : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hδ_nn : 0 ≤ δ) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hLg_nn : 0 ≤ L_grad) (hLA_nn : 0 ≤ L_A)
    (hMw_le : (R_Ω * (L_grad + 2 * L_A) + 1) * ε ≤ 1 / 2)
    (hMSV0_nn : 0 ≤ M_SV0) (hMSV1_nn : 0 ≤ M_SV1)
    (hMF0_nn : 0 ≤ M_F0) (hMF1_nn : 0 ≤ M_F1)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {h₁ h₂ : AnisoMatR 3} {A₁ A₂ : R3 → R3}
    (hh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₁ z i j))
    (hh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₂ z i j))
    (hh₁_symm : ∀ z : R3, (h₁ z).IsSymm) (hh₂_symm : ∀ z : R3, (h₂ z).IsSymm)
    (hsupp_h₁ : ∀ z : R3, R_0 < ‖z‖ → h₁ z = 0)
    (hsupp_h₂ : ∀ z : R3, R_0 < ‖z‖ → h₂ z = 0)
    (hA₁_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₁ z k))
    (hA₂_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₂ z k))
    (hsupp_A₁ : ∀ z : R3, R_0 < ‖z‖ → A₁ z = 0)
    (hsupp_A₂ : ∀ z : R3, R_0 < ‖z‖ → A₂ z = 0)
    (hgauge₁ : IsDoublySolenoidalRandersGauge3D h₁ A₁)
    (hgauge₂ : IsDoublySolenoidalRandersGauge3D h₂ A₂)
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
    (hfwd_data : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) A₁ p q -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) A₂ p q| ≤ δ)
    (hrev_data : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) A₁ q p -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) A₂ q p| ≤ δ)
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
    ((∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h₁ z i j - h₂ z i j) ^ 2) ≤
      (13122 * R_0 ^ 8 * C_SV) / (Real.log (1 / η_eff)) ^ 2) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3,
        ∫ z : R3, (dR3 a (fun y => h₁ y i j - h₂ y i j) z) ^ 2) ≤
      (1458 * R_0 ^ 6 * C_SV) / (Real.log (1 / η_eff)) ^ 2) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (fun y => h₁ y i j - h₂ y i j)) z) ^ 2) ≤
      (162 * R_0 ^ 4 * C_SV) / (Real.log (1 / η_eff)) ^ 2) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (fun y => h₁ y i j - h₂ y i j))) z) ^ 2) ≤
      (18 * R_0 ^ 2 * C_SV) / (Real.log (1 / η_eff)) ^ 2) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (dR3 d (fun y => h₁ y i j - h₂ y i j)))) z) ^ 2) ≤
      (2 * C_SV) / (Real.log (1 / η_eff)) ^ 2) ∧
    ((∑ k : Fin 3, ∫ z : R3, (A₁ z k - A₂ z k) ^ 2) ≤
      ((9 / 2 : ℝ) * R_0 ^ 2 * C_F) / (Real.log (1 / η_eff)) ^ 2) ∧
    ((∑ a : Fin 3, ∑ k : Fin 3, ∫ z : R3, (dR3 a (fun y => A₁ y k - A₂ y k) z) ^ 2) ≤
      ((1 / 2 : ℝ) * C_F) / (Real.log (1 / η_eff)) ^ 2) := by
  intro α N θ_α L C_cal η_eff A_SV C_SV A_F C_F
  obtain ⟨hdisj, b0, b1, b2, b3, b4, bA0, bA1⟩ :=
    full_randers_9param_harmonic_coulomb_H4_H1_disjoint_patch_log_stability_3D
      (κ := 0) hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le hδ_nn hε_nn hε_le
      hLg_nn hLA_nn hMw_le hMSV0_nn hMSV1_nn hMF0_nn hMF1_nn (by norm_num) hθ₀
      hh₁_cd hh₂_cd hh₁_symm hh₂_symm hsupp_h₁ hsupp_h₂
      hA₁_cd hA₂_cd hsupp_A₁ hsupp_A₂ hgauge₁ hgauge₂
      hh₁_op hh₂_op hQ₁_lip hQ₂_lip hSV₁_bd hSV₂_bd hSV₁_d hSV₂_d
      hA₁_bd hA₂_bd hA₁_lip hA₂_lip hF₁_bd hF₂_bd hF₁_d hF₂_d
      hfwd_data hrev_data hη_pos hη_lt1
  exact ⟨hdisj,
    b0.trans_eq (by ring),
    b1.trans_eq (by ring),
    b2.trans_eq (by ring),
    b3.trans_eq (by ring),
    b4.trans_eq (by ring),
    bA0, bA1⟩

/-- **Exact Simultaneous 9-Parameter Zero-Gauge Pointwise Uniqueness
(`(∀ z i j, h₁ z i j = h₂ z i j) ∧ (∀ z, A₁ z = A₂ z)`) in `(κ, Coulomb)` Gauge (`κ ≠ 1`):** -/
theorem full_randers_9param_harmonic_coulomb_disjoint_patch_exact_uniqueness_3D
    {R_0 η_dir κ : ℝ} (hR0_pos : 0 < R_0) (hη_dir_pos : 0 < η_dir) (hκ : κ ≠ 1)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {h₁ h₂ : AnisoMatR 3} {A₁ A₂ : R3 → R3}
    (hh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₁ z i j))
    (hh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₂ z i j))
    (hh₁_symm : ∀ z : R3, (h₁ z).IsSymm) (hh₂_symm : ∀ z : R3, (h₂ z).IsSymm)
    (hsupp_h₁ : ∀ z : R3, R_0 < ‖z‖ → h₁ z = 0)
    (hsupp_h₂ : ∀ z : R3, R_0 < ‖z‖ → h₂ z = 0)
    (hA₁_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₁ z k))
    (hA₂_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₂ z k))
    (hsupp_A₁ : ∀ z : R3, R_0 < ‖z‖ → A₁ z = 0)
    (hsupp_A₂ : ∀ z : R3, R_0 < ‖z‖ → A₂ z = 0)
    (hgauge₁ : IsKappaHarmonicCoulombGauge3D κ h₁ A₁)
    (hgauge₂ : IsKappaHarmonicCoulombGauge3D κ h₂ A₂)
    (hcap_eq2 : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      rayTransform2 (realAnisoToSymTensor2 h₁) x θ =
        rayTransform2 (realAnisoToSymTensor2 h₂) x θ)
    (hcap_eq1 : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      rayTransform1 A₁ x θ = rayTransform1 A₂ x θ) :
    (∀ (z : R3) (i j : Fin 3), h₁ z i j = h₂ z i j) ∧ (∀ z : R3, A₁ z = A₂ z) := by
  have hh_eq := kappa_harmonic_full_anisotropic_disjoint_patch_exact_uniqueness_3D
    hR0_pos hη_dir_pos hκ hθ₀ hh₁_cd hh₂_cd hh₁_symm hh₂_symm hsupp_h₁ hsupp_h₂
    hgauge₁.1 hgauge₂.1 hcap_eq2
  obtain ⟨-, hcurl_eq, -⟩ := randers_disjoint_patch_quotient_uniqueness_3D
    hR0_pos hη_dir_pos hθ₀ hh₁_cd hh₂_cd hh₁_symm hh₂_symm hsupp_h₁ hsupp_h₂
    hA₁_cd hA₂_cd hsupp_A₁ hsupp_A₂ hcap_eq2 hcap_eq1
  refine ⟨hh_eq, ?_⟩
  let Bd : R3 → R3 := fun z => A₁ z - A₂ z
  have hBd_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => Bd z k) :=
    fun k => (hA₁_cd k).sub (hA₂_cd k)
  have hBd_supp : ∀ z : R3, R_0 < ‖z‖ → Bd z = 0 :=
    fun z hz => by change A₁ z - A₂ z = 0; rw [hsupp_A₁ z hz, hsupp_A₂ z hz, sub_self]
  have hBd_div0 : ∀ z : R3, divVec3D Bd z = 0 := fun z => by
    rw [divVec3D_sub (fun k => (hA₁_cd k).of_le (by norm_num))
      (fun k => (hA₂_cd k).of_le (by norm_num)) z, hgauge₁.2 z, hgauge₂.2 z, sub_self]
  obtain ⟨-, hBd_L2⟩ := solenoidal_vec_L2_and_H1_le_curl3D_L2 hR0_pos hBd_cd hBd_supp hBd_div0
  have hcurl_Bd0 : ∀ (z : R3) (i j : Fin 3), (curl3D Bd z i j) ^ 2 = 0 := fun z i j => by
    rw [MovingMediumAcousticBoundaryRigidity3D.curl3D_sub
      (fun k => (hA₁_cd k).of_le (by norm_num))
      (fun k => (hA₂_cd k).of_le (by norm_num)) z i j, hcurl_eq z, sub_self, zero_pow two_ne_zero]
  simp_rw [hcurl_Bd0, integral_zero, Finset.sum_const_zero, mul_zero] at hBd_L2
  intro z; ext k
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
  have hint : Integrable (fun y : R3 => (Bd y k) ^ 2) volume :=
    ((hBd_cd k).continuous.pow 2).integrable_of_hasCompactSupport hcs
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ => sq_nonneg _) hint).mp hk0
  have hpt := ((hBd_cd k).continuous.pow 2).ae_eq_iff_eq volume continuous_const |>.mp hae
  have hz0 : (A₁ z k - A₂ z k) ^ 2 = 0 := congrFun hpt z
  linarith [sq_eq_zero_iff.mp hz0]

/-! ## Section 3: Sharpness of Both Gauge Conditions (`κ ≠ 1` & `div A = 0`) and Non-Vacuous
    Joint 9-Component (`(h_wit, A_wit)`) Harmonic–Coulomb Full-Shear + Vortex Witness -/

/-- **Dual Gauge-Necessity / Phase-Transition Theorem (`κ = 1` Metric Gauge Obstruction +
Longitudinal Potential Vector Gauge Obstruction):**
For every core radius `0 < R_0`, there exist a smooth `C^∞_c(B(0, R_0))` symmetric `3 × 3` tensor
`h_pot` and a smooth `C^∞_c(B(0, R_0))` vector potential `A_pot` such that:
1. `h_pot` is strictly non-zero (`∃ z i, h_pot z i i ≠ 0`) and satisfies the critical `κ = 1`
   harmonic gauge `IsKappaHarmonicGauge3D 1 h_pot`,
2. `A_pot` is strictly non-zero (`A_pot 0 0 = 1`) and violates Coulomb gauge
   (`∃ z, divVec3D A_pot z ≠ 0`),
3. Yet **both** linearized X-ray transforms `(I₂(h_pot), I₁(A_pot))` AND **both** gauge-invariant
   curvature operators `(saintVenantSol3D h_pot, curl3D A_pot)` vanish identically everywhere! -/
theorem dual_randers_kappa_one_and_longitudinal_gauge_obstruction_3D
    {R_0 : ℝ} (hR0_pos : 0 < R_0) :
    ∃ (h_pot : AnisoMatR 3) (A_pot : R3 → R3),
      (∀ (m : ℕ) (i j : Fin 3), ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => h_pot z i j)) ∧
      (∀ (m : ℕ) (k : Fin 3), ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => A_pot z k)) ∧
      (∀ z : R3, (h_pot z).IsSymm) ∧
      (∀ z : R3, R_0 < ‖z‖ → h_pot z = 0 ∧ A_pot z = 0) ∧
      IsKappaHarmonicGauge3D 1 h_pot ∧
      (∃ (z : R3) (i : Fin 3), h_pot z i i ≠ 0) ∧
      A_pot 0 0 = 1 ∧
      (∃ z : R3, divVec3D A_pot z ≠ 0) ∧
      (∀ z : R3, saintVenantSol3D h_pot z = 0 ∧ curl3D A_pot z = 0) ∧
      (∀ (θ x : R3), ‖θ‖ = 1 → ⟪θ, x⟫ = 0 →
        rayTransform2 (realAnisoToSymTensor2 h_pot) x θ = 0 ∧
        rayTransform1 A_pot x θ = 0) := by
  obtain ⟨h_pot, hh_cd, hh_symm, hh_supp, hgauge1, hh_ne, hSV0, hray2_0⟩ :=
    kappa_one_potential_hessian_obstruction_3D hR0_pos
  obtain ⟨hA_cd, hA_supp, hA00, hcurl0, hray1_0, -, -, -⟩ :=
    concrete_randers_gauge_vs_field_dichotomy_witness_3D hR0_pos
  let A_pot : R3 → R3 := grad3D (fun z => z 0 * airyCutoff3D R_0 z)
  have hAp_supp : ∀ z : R3, R_0 < ‖z‖ → A_pot z = 0 := hA_supp
  have hdiv_ne : ∃ z : R3, divVec3D A_pot z ≠ 0 := by
    by_contra hall0
    have hdiv0 : ∀ z : R3, divVec3D A_pot z = 0 :=
      fun z => Classical.not_not.mp fun hne => hall0 ⟨z, hne⟩
    obtain ⟨-, hL2⟩ := solenoidal_vec_L2_and_H1_le_curl3D_L2 hR0_pos
      (fun k => hA_cd 2 k) hAp_supp hdiv0
    have hc0 : ∀ (z : R3) (i j : Fin 3), (curl3D A_pot z i j) ^ 2 = 0 :=
      fun z i j => by rw [hcurl0 z, Matrix.zero_apply, zero_pow two_ne_zero]
    have hrhs0 : ((9 / 2 : ℝ) * R_0 ^ 2) *
        ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D A_pot z i j) ^ 2 = 0 := by
      simp_rw [hc0, integral_zero, Finset.sum_const_zero, mul_zero]
    have hL2' : (∑ k : Fin 3, ∫ z : R3, (A_pot z k) ^ 2) ≤ 0 := hL2.trans_eq hrhs0
    have h0_le : ∫ z : R3, (A_pot z 0) ^ 2 ≤ 0 :=
      (Finset.single_le_sum (f := fun k : Fin 3 => ∫ z : R3, (A_pot z k) ^ 2)
        (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ 0)).trans hL2'
    have hint0 : ∫ z : R3, (A_pot z 0) ^ 2 = 0 :=
      le_antisymm h0_le (integral_nonneg fun _ => sq_nonneg _)
    have hcs : HasCompactSupport (fun z : R3 => (A_pot z 0) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          exact hz (by change (A_pot z 0) ^ 2 = 0; rw [hAp_supp z (not_le.mp hgt)]; simp)
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _)
      (((hA_cd 0 0).continuous.pow 2).integrable_of_hasCompactSupport hcs)).mp hint0
    have hpt := ((hA_cd 0 0).continuous.pow 2).ae_eq_iff_eq volume continuous_const |>.mp hae
    have hz0 : A_pot 0 0 = 0 := sq_eq_zero_iff.mp (congrFun hpt 0)
    linarith [hA00]
  exact ⟨h_pot, A_pot, hh_cd, hA_cd, hh_symm,
    fun z hz => ⟨hh_supp z hz, hA_supp z hz⟩,
    hgauge1, hh_ne, hA00, hdiv_ne,
    fun z => ⟨hSV0 z, hcurl0 z⟩,
    fun θ x hθ hx => ⟨hray2_0 x θ hθ, hray1_0 θ x hθ hx⟩⟩

/-- **Non-Vacuous Joint 9-Component (`(h_wit, A_wit)`) `C^∞_c(B(0, R_0))` Transverse-Traceless
Full-Shear Anisotropic Metric + Solenoidal Vortex Drift Witness:**
For every core radius `0 < R_0`, domain radius `3 * R_0 ≤ R_Ω`, and near-flat threshold
`0 < ε ≤ 1 / 4`, there exist a `C^∞_c(B(0, R_0))` symmetric `3 × 3` tensor perturbation `h_wit`
and a `C^∞_c(B(0, R_0))` divergence-free vector field `A_wit` satisfying
`IsKappaHarmonicCoulombGauge3D κ h_wit A_wit` simultaneously for **every `κ ∈ ℝ`** (including
De Donder–Coulomb `κ = 1/2` and doubly solenoidal `κ = 0`), together with constants
`L_grad, L_A, M_SV0, M_SV1, M_F0, M_F1 ≥ 0` satisfying **all** hypotheses of
`full_randers_9param_harmonic_coulomb_H4_H1_disjoint_patch_log_stability_3D` and
`stationary_spacetime_deDonder_coulomb_fermat_disjoint_patch_log_stability_3D`, with
`∃ z, h_wit z 2 2 ≠ 0`, `∃ z, h_wit z 0 2 ≠ 0`, `curl3D A_wit 0 0 1 ≠ 0`, and
`A_wit (mkR3 (R_0 / 8) 0 0) ≠ 0`! -/
theorem concrete_full_randers_9param_harmonic_coulomb_witness_3D
    {R_0 R_Ω ε : ℝ} (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) :
    ∃ (h_wit : AnisoMatR 3) (A_wit : R3 → R3)
      (L_grad L_A M_SV0 M_SV1 M_F0 M_F1 : ℝ),
      0 ≤ L_grad ∧ 0 ≤ L_A ∧
      (R_Ω * (L_grad + 2 * L_A) + 1) * ε ≤ 1 / 2 ∧
      0 ≤ M_SV0 ∧ 0 ≤ M_SV1 ∧ 0 ≤ M_F0 ∧ 0 ≤ M_F1 ∧
      (∀ (m : ℕ) (i j : Fin 3), ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => h_wit z i j)) ∧
      (∀ (m : ℕ) (k : Fin 3), ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => A_wit z k)) ∧
      (∀ z : R3, (h_wit z).IsSymm) ∧
      (∀ z : R3, R_0 < ‖z‖ → h_wit z = 0 ∧ A_wit z = 0) ∧
      (∀ z : R3, traceAniso3D h_wit z = 0) ∧
      (∀ κ : ℝ, IsKappaHarmonicCoulombGauge3D κ h_wit A_wit) ∧
      (∃ z : R3, h_wit z 2 2 ≠ 0) ∧
      (∃ z : R3, h_wit z 0 2 ≠ 0) ∧
      curl3D A_wit 0 0 1 ≠ 0 ∧
      A_wit (mkR3 (R_0 / 8) 0 0) ≠ 0 ∧
      (∀ (z u₁ u₂ : R3),
        |dotProduct u₁.ofLp ((h_wit z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖) ∧
      (∀ (θ z w : R3), ‖θ‖ = 1 →
        |fderiv ℝ (rayDirQuad θ h_wit) z w| ≤ (L_grad * ε) * ‖w‖) ∧
      (∀ z : R3, ‖A_wit z‖ ≤ ε) ∧
      (∀ (θ z w : R3), ‖θ‖ = 1 →
        |fderiv ℝ (fun y => ⟪θ, A_wit y⟫) z w| ≤ (L_A * ε) * ‖w‖) ∧
      (∀ (z : R3) (i j : Fin 3),
        |saintVenantSol3D h_wit z i j| ≤ M_SV0 ∧ |curl3D A_wit z i j| ≤ M_F0) ∧
      (∀ (z : R3) (i j k : Fin 3),
        |dR3 k (fun y => saintVenantSol3D h_wit y i j) z| ≤ M_SV1 ∧
        |dR3 k (fun y => curl3D A_wit y i j) z| ≤ M_F1) := by
  have h4R_core : 3 * R_0 ≤ 4 * R_Ω := by linarith
  obtain ⟨h_wit, L_grad, M_SV0, M_SV1,
      hLg_nn, h4RLg_le, hMSV0_nn, hMSV1_nn,
      hh_cd, hh_symm, hh_supp, hh_tr0, hh_gauge, hz22, hz02,
      hh_op, hh_lip, hSV0_bd, hSV1_bd⟩ :=
    concrete_transverse_traceless_full_shear_witness_3D hR0_pos h4R_core hε_pos hε_le
  obtain ⟨_, A_wit, Lg_unused, L_A, _, _, M_F0, M_F1,
      hLgu_nn, hLA_nn, h4RLA_le, _, _, hMF0_nn, hMF1_nn,
      _, hA_cd, hA_supp, hA_div0, _, _, hA_curl_ne, hA_pt_ne,
      hA_bd, _, hA_lip, hF0_bd, hF1_bd⟩ :=
    concrete_moving_medium_vortex_witness_3D hR0_pos h4R_core hε_pos hε_le
  have hRLg_le : (R_Ω * L_grad) * ε ≤ 1 / 8 := by linarith [h4RLg_le]
  have hRLgu_nn : 0 ≤ (R_Ω * Lg_unused) * ε :=
    mul_nonneg (mul_nonneg (by linarith) hLgu_nn) hε_pos.le
  have h2RLA_le : (R_Ω * (2 * L_A)) * ε ≤ 1 / 8 := by
    have h1 : 4 * ((R_Ω * Lg_unused) * ε) + 4 * ((R_Ω * (2 * L_A)) * ε) + ε =
        (4 * R_Ω * (Lg_unused + 2 * L_A) + 1) * ε := by ring
    linarith [h4RLA_le, hRLgu_nn, hε_pos]
  have hMw_le : (R_Ω * (L_grad + 2 * L_A) + 1) * ε ≤ 1 / 2 := by
    have h1 : (R_Ω * (L_grad + 2 * L_A) + 1) * ε =
        (R_Ω * L_grad) * ε + (R_Ω * (2 * L_A)) * ε + ε := by ring
    linarith [hRLg_le, h2RLA_le, hε_le]
  exact ⟨h_wit, A_wit, L_grad, L_A, M_SV0, M_SV1, M_F0, M_F1,
    hLg_nn, hLA_nn, hMw_le, hMSV0_nn, hMSV1_nn, hMF0_nn, hMF1_nn,
    hh_cd, hA_cd, hh_symm,
    fun z hz => ⟨hh_supp z hz, (hA_supp z hz).2⟩,
    hh_tr0, fun κ => ⟨hh_gauge κ, hA_div0⟩,
    hz22, hz02, hA_curl_ne, hA_pt_ne,
    hh_op, hh_lip, fun z => (hA_bd z).2, hA_lip,
    fun z i j => ⟨hSV0_bd z i j, (hF0_bd z i j).2⟩,
    fun z i j k => ⟨hSV1_bd z i j k, (hF1_bd z i j k).2⟩⟩

end MathlibExt.Analysis.Scattering.FullRandersAnisotropicHarmonicBoundaryRigidity3D
