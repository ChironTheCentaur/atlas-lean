/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.OrthotropicSeismicBoundaryRigidity3D

/-!
# Full 6-Component 3D Anisotropic Near-Flat Boundary Rigidity in `κ`-Harmonic / De Donder /
  Solenoidal Coordinate Gauge & Sharp `κ = 1` Diffeomorphism Phase Transition

This module establishes **Rung 11** of the 3D partial-data near-flat boundary rigidity stack:
**full 6-component zero-gauge recovery and sharp `O(1 / (log(1 / η_0))²)` squared-logarithmic
`L²(ℝ³)` stability** for **arbitrary smooth symmetric `3 × 3` anisotropic metric perturbations**
`g(z) = I₃ + h(z)` (`h(z)^T = h(z)`, all 6 independent tensor components
`(h_{ij}(z))_{0 ≤ i ≤ j ≤ 2}`) satisfying the **`κ`-harmonic coordinate gauge condition** (`κ ≠ 1`)
$$(\operatorname{div} h)_j(z) = \kappa\, \partial_j (\operatorname{tr} h)(z)
  \qquad (j \in \{0, 1, 2\})$$
from travel times measured exclusively across **strictly disjoint antipodal boundary patches**
`Γ_- ∩ Γ_+ = ∅` (`bdryCap3D R_Ω (-θ₀) η_cap` and `bdryCap3D R_Ω θ₀ η_cap`).

This simultaneously covers:
- **`κ = 1 / 2` (Einstein–De Donder / Linearized Harmonic Coordinate Gauge):**
  `divAniso3D h z j = (1 / 2) * ∂_j (tr h)(z)`, the physical harmonic coordinate gauge of
  Riemannian geometry and general relativity (`2 + 6 κ² / (1 - κ)² = 8`);
- **`κ = 0` (Sharafutdinov Solenoidal Symmetric 2-Tensor Gauge):**
  `divAniso3D h z j = 0`, the divergence-free part of Sharafutdinov's solenoidal decomposition
  `h = h^s + ∇^s V` (`2 + 6 κ² / (1 - κ)² = 2`);
- **`κ = 1` (Sharp Potential-Diffeomorphism Phase Transition Obstruction):**
  at the critical value `κ = 1`, every potential Hessian `h = 2 Hess(f)` (`f ∈ C^∞_c(B(0, R_0))`,
  `f ≠ 0`) satisfies `(div h)_j = ∂_j (tr h)` while having identically zero tensor X-ray transform
  `I₂(h) ≡ 0` and identically zero Saint-Venant tensor `S(h) ≡ 0`, proving **`κ ≠ 1` is both
  necessary and sufficient** for 6-component zero-gauge uniqueness!

## Main Results

1. `saintVenantSol3D_of_kappaHarmonicGauge` & `trace_saintVenantSol3D_of_kappaHarmonicGauge`:
   Under `IsKappaHarmonicGauge3D κ h`, `(D_SV h)_{ij} = Δ² h_{ij} - κ ∂_i ∂_j (Δ (tr h))` and
   `tr(D_SV h) = (1 - κ) Δ² (tr h)`.
2. `hessian_L2_eq_laplacian_L2_3D`:
   Exact 3D Calderón–Zygmund Hessian–Laplacian `L²(ℝ³)` isometry
   `∑_{i, j} ∫ (∂_i ∂_j w)² = ∫ (Δ w)²` for `C³` compactly supported `w`, avoiding **any**
   derivative loss on `D_SV h` and preserving the **sharp `C⁵` regularity and squared-logarithmic
   rate `O(1 / (log(1 / η_0))²)`**!
3. `kappa_harmonic_full_anisotropic_disjoint_patch_log_stability_3D`,
   `deDonder_harmonic_full_anisotropic_disjoint_patch_log_stability_3D`,
   `solenoidal_full_anisotropic_disjoint_patch_log_stability_3D`, &
   `kappa_harmonic_full_anisotropic_disjoint_patch_exact_uniqueness_3D`:
   Full 6-component `∑_{i, j} ∫ (h₁ z i j - h₂ z i j)²` stability & exact pointwise uniqueness
   `∀ z i j, h₁ z i j = h₂ z i j` whenever `κ ≠ 1`.
4. `kappa_one_potential_hessian_obstruction_3D` &
   `concrete_transverse_traceless_full_shear_witness_3D`:
   Sharp `κ = 1` non-uniqueness counterexample + explicit `C^∞_c(B(0, R_0))` order-4 Airy
   **Transverse-Traceless (`div h = 0 ∧ tr h = 0`)** symmetric 2-tensor witness with non-zero
   diagonal and off-diagonal shear entries satisfying `IsKappaHarmonicGauge3D κ` for all `κ ∈ ℝ`.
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

namespace MathlibExt.Analysis.Scattering.FullAnisotropicHarmonicGaugeBoundaryRigidity3D

/-! ## Section 1: Matrix Trace, `κ`-Harmonic / De Donder / Solenoidal Coordinate Gauge,
    Exact Saint-Venant Reduction & 3D Hessian–Laplacian `L²(ℝ³)` Isometry -/

/-- Pointwise matrix trace `(tr h)(z) = ∑_{k=0}^2 h_{kk}(z)` of a `3 × 3` tensor field `h`. -/
def traceAniso3D (h : AnisoMatR 3) (z : R3) : ℝ :=
  ∑ k : Fin 3, h z k k

/-- **`κ`-Harmonic Coordinate Gauge Condition (`(div h)_j = κ ∂_j (tr h)`):**
Specializes to Sharafutdinov's solenoidal gauge at `κ = 0` and Einstein–De Donder linearized
harmonic coordinates at `κ = 1 / 2`. -/
def IsKappaHarmonicGauge3D (κ : ℝ) (h : AnisoMatR 3) : Prop :=
  ∀ (z : R3) (j : Fin 3), divAniso3D h z j = κ * dR3 j (traceAniso3D h) z

/-- Sharafutdinov solenoidal symmetric 2-tensor gauge (`div h = 0`, i.e. `κ = 0`). -/
def IsSolenoidalAniso3D (h : AnisoMatR 3) : Prop :=
  IsKappaHarmonicGauge3D 0 h

/-- Einstein–De Donder linearized harmonic coordinate gauge (`(div h)_j = (1/2) ∂_j (tr h)`). -/
def IsDeDonderHarmonicGauge3D (h : AnisoMatR 3) : Prop :=
  IsKappaHarmonicGauge3D (1 / 2) h

lemma contDiff_traceAniso3D {n : ℕ∞} {h : AnisoMatR 3}
    (hh : ∀ i j : Fin 3, ContDiff ℝ n (fun z => h z i j)) :
    ContDiff ℝ n (traceAniso3D h) := by
  have hfn : traceAniso3D h = fun z => (h z 0 0 + h z 1 1) + h z 2 2 :=
    funext fun z => by simp [traceAniso3D, Fin.sum_univ_three, add_assoc]
  rw [hfn]
  exact ((hh 0 0).add (hh 1 1)).add (hh 2 2)

lemma traceAniso3D_eq_zero_of_outside {R_0 : ℝ} {h : AnisoMatR 3}
    (hh : ∀ z : R3, R_0 < ‖z‖ → h z = 0) {z : R3} (hz : R_0 < ‖z‖) :
    traceAniso3D h z = 0 := by
  unfold traceAniso3D
  rw [hh z hz]
  simp

lemma traceAniso3D_sub (h₁ h₂ : AnisoMatR 3) (z : R3) :
    traceAniso3D (fun y => h₁ y - h₂ y) z = traceAniso3D h₁ z - traceAniso3D h₂ z := by
  simp [traceAniso3D, Fin.sum_univ_three]

lemma isKappaHarmonicGauge3D_sub {κ : ℝ} {h₁ h₂ : AnisoMatR 3}
    (hh₁ : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h₁ z i j))
    (hh₂ : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h₂ z i j))
    (hg₁ : IsKappaHarmonicGauge3D κ h₁) (hg₂ : IsKappaHarmonicGauge3D κ h₂) :
    IsKappaHarmonicGauge3D κ (fun z => h₁ z - h₂ z) := by
  intro z j
  have hdiv : divAniso3D (fun y => h₁ y - h₂ y) z j =
      divAniso3D h₁ z j - divAniso3D h₂ z j := by
    unfold divAniso3D
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact dR3_sub_apply ((hh₁ j k).differentiable one_ne_zero)
      ((hh₂ j k).differentiable one_ne_zero) k z
  have htr_fn : traceAniso3D (fun y => h₁ y - h₂ y) =
      fun y => traceAniso3D h₁ y - traceAniso3D h₂ y :=
    funext fun y => traceAniso3D_sub h₁ h₂ y
  have htr1 := (contDiff_traceAniso3D hh₁).differentiable one_ne_zero
  have htr2 := (contDiff_traceAniso3D hh₂).differentiable one_ne_zero
  rw [hdiv, hg₁ z j, hg₂ z j, htr_fn, dR3_sub_apply htr1 htr2 j z]
  ring

/-- Under `IsKappaHarmonicGauge3D κ h`, `doubleDivAniso3D h = κ Δ (tr h)`. -/
lemma doubleDivAniso3D_of_kappaHarmonicGauge {κ : ℝ} {h : AnisoMatR 3}
    (hh : ∀ i j : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => h z i j))
    (hgauge : IsKappaHarmonicGauge3D κ h) (z : R3) :
    doubleDivAniso3D h z = κ * lapAnisoScalar3D (traceAniso3D h) z := by
  have htr_cd2 : ContDiff ℝ (2 : ℕ∞) (traceAniso3D h) := contDiff_traceAniso3D hh
  have hd_sum : doubleDivAniso3D h z = ∑ k : Fin 3, dR3 k (fun y => divAniso3D h y k) z := by
    unfold doubleDivAniso3D divAniso3D
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (dR3_finset_sum_3D k
      (fun l => (contDiff_nat_dR3 (m := 1) l
        ((hh k l) : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable one_ne_zero) z).symm
  rw [hd_sum]
  unfold lapAnisoScalar3D
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfn : (fun y => divAniso3D h y k) = fun y => κ * dR3 k (traceAniso3D h) y :=
    funext fun y => hgauge y k
  have hdk_diff : Differentiable ℝ (dR3 k (traceAniso3D h)) :=
    (contDiff_nat_dR3 (m := 1) k
      (htr_cd2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable one_ne_zero
  rw [hfn, dR3_const_mul_apply κ hdk_diff k z]

/-- **Exact Saint-Venant Reduction in `κ`-Harmonic Coordinate Gauge:**
For any `C⁴` tensor `h : AnisoMatR 3` satisfying `IsKappaHarmonicGauge3D κ h`,
$$(D_{\mathrm{SV}} h)_{ij}(z) =
  \Delta^2 h_{ij}(z) - \kappa\, \partial_i \partial_j (\Delta (\operatorname{tr} h))(z)!$$ -/
theorem saintVenantSol3D_of_kappaHarmonicGauge {κ : ℝ} {h : AnisoMatR 3}
    (hh : ∀ i j : Fin 3, ContDiff ℝ (4 : ℕ∞) (fun z => h z i j))
    (hgauge : IsKappaHarmonicGauge3D κ h) (z : R3) (i j : Fin 3) :
    saintVenantSol3D h z i j =
      lapAnisoScalar3D (lapAnisoScalar3D (fun y => h y i j)) z -
        κ * dR3 i (dR3 j (lapAnisoScalar3D (traceAniso3D h))) z := by
  have htr_cd4 : ContDiff ℝ (4 : ℕ∞) (traceAniso3D h) := contDiff_traceAniso3D hh
  have hlap_tr_cd2 : ContDiff ℝ (2 : ℕ∞) (lapAnisoScalar3D (traceAniso3D h)) :=
    contDiff_lapAnisoScalar3D (m := 2) (htr_cd4 : ContDiff ℝ ((2 + 2 : ℕ) : ℕ∞) _)
  have hlap_div : ∀ r : Fin 3,
      lapAnisoScalar3D (fun y => divAniso3D h y r) =
        fun y => κ * dR3 r (lapAnisoScalar3D (traceAniso3D h)) y := fun r =>
    funext fun y => by
      have hfn : (fun u => divAniso3D h u r) = fun u => κ * dR3 r (traceAniso3D h) u :=
        funext fun u => hgauge u r
      have hdr_cd3 : ContDiff ℝ (3 : ℕ∞) (dR3 r (traceAniso3D h)) :=
        contDiff_nat_dR3 (m := 3) r (htr_cd4 : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) _)
      rw [hfn, dR3_lapAnisoScalar3D_comm (htr_cd4.of_le (by norm_num)) r y]
      unfold lapAnisoScalar3D
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : dR3 k (fun u => κ * dR3 r (traceAniso3D h) u) =
          fun u => κ * dR3 k (dR3 r (traceAniso3D h)) u :=
        funext fun u => dR3_const_mul_apply κ (hdr_cd3.differentiable (by norm_num)) k u
      have hkr_diff : Differentiable ℝ (dR3 k (dR3 r (traceAniso3D h))) :=
        (contDiff_nat_dR3 (m := 2) k (hdr_cd3 : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) _)).differentiable
          (by norm_num)
      rw [h1, dR3_const_mul_apply κ hkr_diff k y]
  have hdd_fn : doubleDivAniso3D h = fun y => κ * lapAnisoScalar3D (traceAniso3D h) y :=
    funext fun y => doubleDivAniso3D_of_kappaHarmonicGauge
      (fun r s => (hh r s).of_le (by norm_num)) hgauge y
  have hdr_diff : ∀ r : Fin 3, Differentiable ℝ (dR3 r (lapAnisoScalar3D (traceAniso3D h))) :=
    fun r => (contDiff_nat_dR3 (m := 1) r
      (hlap_tr_cd2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable one_ne_zero
  have hdd_j : dR3 j (doubleDivAniso3D h) =
      fun y => κ * dR3 j (lapAnisoScalar3D (traceAniso3D h)) y :=
    funext fun y => by
      rw [hdd_fn, dR3_const_mul_apply κ (hlap_tr_cd2.differentiable (by norm_num)) j y]
  unfold saintVenantSol3D
  rw [hlap_div j, hlap_div i,
    dR3_const_mul_apply κ (hdr_diff j) i z,
    dR3_const_mul_apply κ (hdr_diff i) j z,
    hdd_j, dR3_const_mul_apply κ (hdr_diff j) i z,
    dR3_comm_of_contDiff_two hlap_tr_cd2 j i z]
  ring

/-- **Saint-Venant Trace Identity in `κ`-Harmonic Coordinate Gauge:**
$$\operatorname{tr}(D_{\mathrm{SV}} h)(z) = (1 - \kappa)\, \Delta^2 (\operatorname{tr} h)(z)!$$ -/
theorem trace_saintVenantSol3D_of_kappaHarmonicGauge {κ : ℝ} {h : AnisoMatR 3}
    (hh : ∀ i j : Fin 3, ContDiff ℝ (4 : ℕ∞) (fun z => h z i j))
    (hgauge : IsKappaHarmonicGauge3D κ h) (z : R3) :
    (∑ i : Fin 3, saintVenantSol3D h z i i) =
      (1 - κ) * lapAnisoScalar3D (lapAnisoScalar3D (traceAniso3D h)) z := by
  have hsum_bih : (∑ i : Fin 3, lapAnisoScalar3D (lapAnisoScalar3D (fun y => h y i i)) z) =
      lapAnisoScalar3D (lapAnisoScalar3D (traceAniso3D h)) z := by
    have hlap1 : lapAnisoScalar3D (traceAniso3D h) =
        fun y => ∑ i : Fin 3, lapAnisoScalar3D (fun u => h u i i) y :=
      funext fun y => by
        unfold lapAnisoScalar3D traceAniso3D
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : dR3 k (fun u => ∑ i : Fin 3, h u i i) =
            fun u => ∑ i : Fin 3, dR3 k (fun v => h v i i) u :=
          funext fun u => dR3_finset_sum_3D k
            (fun i => ((hh i i).of_le (by norm_num)).differentiable one_ne_zero) u
        rw [h1]
        exact dR3_finset_sum_3D k
          (fun i => (contDiff_nat_dR3 (m := 1) k
            (((hh i i).of_le (by norm_num)) : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable
            one_ne_zero) y
    rw [hlap1]
    unfold lapAnisoScalar3D
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hlap_i : ∀ i : Fin 3,
        ContDiff ℝ (2 : ℕ∞) (fun y => ∑ m : Fin 3, dR3 m (dR3 m (fun u => h u i i)) y) :=
      fun i => contDiff_lapAnisoScalar3D (m := 2) ((hh i i) : ContDiff ℝ ((2 + 2 : ℕ) : ℕ∞) _)
    have h1 : dR3 k (fun y => ∑ i : Fin 3, ∑ m : Fin 3, dR3 m (dR3 m (fun u => h u i i)) y) =
        fun y => ∑ i : Fin 3, dR3 k (fun u => ∑ m : Fin 3, dR3 m (dR3 m (fun v => h v i i)) u) y :=
      funext fun y => dR3_finset_sum_3D k
        (fun i => (hlap_i i).differentiable (by norm_num)) y
    rw [h1]
    exact (dR3_finset_sum_3D k
      (fun i => (contDiff_nat_dR3 (m := 1) k
        ((hlap_i i) : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable one_ne_zero) z).symm
  simp_rw [saintVenantSol3D_of_kappaHarmonicGauge hh hgauge z]
  rw [Finset.sum_sub_distrib, hsum_bih, ← Finset.mul_sum]
  change lapAnisoScalar3D (lapAnisoScalar3D (traceAniso3D h)) z -
      κ * lapAnisoScalar3D (lapAnisoScalar3D (traceAniso3D h)) z = _
  ring

/-- **Exact 3D Calderón–Zygmund Hessian–Laplacian `L²(ℝ³)` Isometry:**
For any `C³` scalar field `w : R3 → ℝ` vanishing outside `closedBall 0 R_0` (`0 < R_0`),
$$\sum_{i=0}^{2} \sum_{j=0}^{2} \int_{\mathbb{R}^3} (\partial_i \partial_j w(z))^2\, dz
  = \int_{\mathbb{R}^3} (\Delta w(z))^2\, dz!$$ -/
theorem hessian_L2_eq_laplacian_L2_3D {R_0 : ℝ} (hR0 : 0 < R_0)
    {w : R3 → ℝ} (hw_cd : ContDiff ℝ (3 : ℕ∞) w)
    (hw_supp : ∀ z : R3, R_0 < ‖z‖ → w z = 0) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (dR3 i (dR3 j w) z) ^ 2) =
      ∫ z : R3, (lapAnisoScalar3D w z) ^ 2 := by
  have hterm : ∀ i j : Fin 3,
      ∫ z : R3, (dR3 i (dR3 j w) z) ^ 2 = ∫ z : R3, dR3 j (dR3 j w) z * dR3 i (dR3 i w) z :=
    fun i j => (integral_dR3_sq_mul_dR3_sq_eq hR0 j i hw_cd hw_supp).symm
  simp_rw [hterm]
  have hint : ∀ i j : Fin 3,
      Integrable (fun z : R3 => dR3 j (dR3 j w) z * dR3 i (dR3 i w) z) volume := fun i j => by
    have hcj : Continuous (dR3 j (dR3 j w)) :=
      (contDiff_nat_dR3 (m := 0) j
        (contDiff_nat_dR3 (m := 1) j
          ((hw_cd.of_le (by norm_num)) : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) w))).continuous
    have hci : Continuous (dR3 i (dR3 i w)) :=
      (contDiff_nat_dR3 (m := 0) i
        (contDiff_nat_dR3 (m := 1) i
          ((hw_cd.of_le (by norm_num)) : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) w))).continuous
    have hcs : HasCompactSupport (fun z : R3 => dR3 j (dR3 j w) z * dR3 i (dR3 i w) z) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          have hs := dR3_eq_zero_of_outside
            (fun _ hu => dR3_eq_zero_of_outside hw_supp j hu) j (not_le.mp hgt)
          exact hz (by simp [hs])
    exact (hcj.mul hci).integrable_of_hasCompactSupport hcs
  have hrow : ∀ i : Fin 3,
      (∑ j : Fin 3, ∫ z : R3, dR3 j (dR3 j w) z * dR3 i (dR3 i w) z) =
        ∫ z : R3, lapAnisoScalar3D w z * dR3 i (dR3 i w) z := fun i => by
    rw [← conf_integral_finset_sum Finset.univ fun j _ => hint i j]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only; unfold lapAnisoScalar3D; rw [Finset.sum_mul]
  simp_rw [hrow]
  have hint2 : ∀ i : Fin 3,
      Integrable (fun z : R3 => lapAnisoScalar3D w z * dR3 i (dR3 i w) z) volume := fun i => by
    have hcl : Continuous (lapAnisoScalar3D w) :=
      (contDiff_lapAnisoScalar3D (m := 0)
        ((hw_cd.of_le (by norm_num)) : ContDiff ℝ ((0 + 2 : ℕ) : ℕ∞) w)).continuous
    have hci : Continuous (dR3 i (dR3 i w)) :=
      (contDiff_nat_dR3 (m := 0) i
        (contDiff_nat_dR3 (m := 1) i
          ((hw_cd.of_le (by norm_num)) : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) w))).continuous
    have hcs : HasCompactSupport (fun z : R3 => lapAnisoScalar3D w z * dR3 i (dR3 i w) z) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          exact hz (by simp [lapAnisoScalar3D_eq_zero_of_outside hw_supp (not_le.mp hgt)])
    exact (hcl.mul hci).integrable_of_hasCompactSupport hcs
  rw [← conf_integral_finset_sum Finset.univ fun i _ => hint2 i]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  change (∑ i : Fin 3, lapAnisoScalar3D w z * dR3 i (dR3 i w) z) = (lapAnisoScalar3D w z) ^ 2
  rw [← Finset.mul_sum]
  exact (sq (lapAnisoScalar3D w z)).symm
/-! ## Section 2: Full 6-Component Zero-Gauge `O(1 / (log(1 / η_0))²)` Disjoint-Patch Stability
    & Exact Uniqueness in `κ`-Harmonic / De Donder / Solenoidal Coordinate Gauge (`κ ≠ 1`) -/

/-- **Full 6-Component Biharmonic–Saint-Venant `L²(ℝ³)` Coercivity in `κ`-Harmonic Gauge
(`κ ≠ 1`):**
For any `κ ≠ 1` and any `C⁵` tensor field `h : AnisoMatR 3` vanishing outside `closedBall 0 R_0`
(`0 < R_0`) and satisfying `IsKappaHarmonicGauge3D κ h`,
$$\sum_{i=0}^{2} \sum_{j=0}^{2} \int_{\mathbb{R}^3} (\Delta^2 h_{ij}(z))^2\, dz
  \le \left(2 + \frac{6 \kappa^2}{(1 - \kappa)^2}\right)
      \sum_{i=0}^{2} \sum_{j=0}^{2} \int_{\mathbb{R}^3} ((D_{\mathrm{SV}} h)_{ij}(z))^2\, dz!$$ -/
theorem kappa_harmonic_biharmonic_L2_le_saintVenant_L2_3D
    {R_0 κ : ℝ} (hR0 : 0 < R_0) (hκ : κ ≠ 1)
    {h : AnisoMatR 3}
    (hh_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h z i j))
    (hh_supp : ∀ z : R3, R_0 < ‖z‖ → h z = 0)
    (hgauge : IsKappaHarmonicGauge3D κ h) :
    (∑ i : Fin 3, ∑ j : Fin 3,
        ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => h y i j)) z) ^ 2) ≤
      (2 + (6 * κ ^ 2) / (1 - κ) ^ 2) *
        ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (saintVenantSol3D h z i j) ^ 2 := by
  have h1mk_ne : 1 - κ ≠ 0 := sub_ne_zero.mpr hκ.symm
  have hh_cd4 : ∀ i j : Fin 3, ContDiff ℝ (4 : ℕ∞) (fun z => h z i j) :=
    fun i j => (hh_cd i j).of_le (by norm_num)
  let T : R3 → ℝ := traceAniso3D h
  let w : R3 → ℝ := lapAnisoScalar3D T
  have hT_cd5 : ContDiff ℝ (5 : ℕ∞) T := contDiff_traceAniso3D hh_cd
  have hT_supp : ∀ z : R3, R_0 < ‖z‖ → T z = 0 :=
    fun _ hz => traceAniso3D_eq_zero_of_outside hh_supp hz
  have hw_cd3 : ContDiff ℝ (3 : ℕ∞) w :=
    contDiff_lapAnisoScalar3D (m := 3) (hT_cd5 : ContDiff ℝ ((3 + 2 : ℕ) : ℕ∞) T)
  have hw_supp : ∀ z : R3, R_0 < ‖z‖ → w z = 0 :=
    fun _ hz => lapAnisoScalar3D_eq_zero_of_outside hT_supp hz
  let S : R3 → Matrix (Fin 3) (Fin 3) ℝ := saintVenantSol3D h
  have hS_cd1 : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => S z i j) := fun i j =>
    contDiff_saintVenantSol3D (m := 1)
      (fun r s => (hh_cd r s : ContDiff ℝ ((1 + 4 : ℕ) : ℕ∞) _)) i j
  have hS_supp : ∀ (i j : Fin 3) (z : R3), R_0 < ‖z‖ → S z i j = 0 := fun i j z hz => by
    have h0 := saintVenantSol3D_eq_zero_of_outside hh_supp hz
    change (saintVenantSol3D h z) i j = 0
    rw [h0]; rfl
  have hint_S2 : ∀ i j : Fin 3, Integrable (fun z : R3 => (S z i j) ^ 2) volume := fun i j => by
    have hcs : HasCompactSupport (fun z : R3 => (S z i j) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          exact hz (by simp [hS_supp i j z (not_le.mp hgt)])
    exact (((hS_cd1 i j).continuous).pow 2).integrable_of_hasCompactSupport hcs
  have hint_Hw2 : ∀ i j : Fin 3, Integrable (fun z : R3 => (dR3 i (dR3 j w) z) ^ 2) volume :=
    fun i j => by
      have hc : Continuous (dR3 i (dR3 j w)) :=
        (contDiff_nat_dR3 (m := 0) i
          (contDiff_nat_dR3 (m := 1) j
            ((hw_cd3.of_le (by norm_num)) : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) w))).continuous
      have hcs : HasCompactSupport (fun z : R3 => (dR3 i (dR3 j w) z) ^ 2) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
          fun z hz => by
            rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
            have hs := dR3_eq_zero_of_outside
              (fun _ hu => dR3_eq_zero_of_outside hw_supp j hu) i (not_le.mp hgt)
            exact hz (by simp [hs])
      exact (hc.pow 2).integrable_of_hasCompactSupport hcs
  have hint_bih2 : ∀ i j : Fin 3,
      Integrable (fun z : R3 => (lapAnisoScalar3D (lapAnisoScalar3D (fun y => h y i j)) z) ^ 2)
        volume := fun i j => by
    have hc : Continuous (lapAnisoScalar3D (lapAnisoScalar3D (fun y => h y i j))) :=
      (contDiff_lapAnisoScalar3D (m := 0)
        (contDiff_lapAnisoScalar3D (m := 2)
          ((hh_cd4 i j) : ContDiff ℝ ((2 + 2 : ℕ) : ℕ∞) _))).continuous
    have hcs : HasCompactSupport
        (fun z : R3 => (lapAnisoScalar3D (lapAnisoScalar3D (fun y => h y i j)) z) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          have hs0 : ∀ u : R3, R_0 < ‖u‖ → h u i j = 0 :=
            fun u hu => by rw [hh_supp u hu]; rfl
          have hs1 : ∀ u : R3, R_0 < ‖u‖ → lapAnisoScalar3D (fun y => h y i j) u = 0 :=
            fun _ hu => lapAnisoScalar3D_eq_zero_of_outside hs0 hu
          exact hz (by simp [lapAnisoScalar3D_eq_zero_of_outside hs1 (not_le.mp hgt)])
    exact (hc.pow 2).integrable_of_hasCompactSupport hcs
  -- Bound ∫ (Δ w)² ≤ (3 / (1 - κ)²) * ∑_{i, j} ∫ (S_{ij})²:
  have hlap_w_L2 : ∫ z : R3, (lapAnisoScalar3D w z) ^ 2 ≤
      (3 / (1 - κ) ^ 2) * ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (S z i j) ^ 2 := by
    have hcs_lw : HasCompactSupport (fun z : R3 => (lapAnisoScalar3D w z) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          exact hz (by simp [lapAnisoScalar3D_eq_zero_of_outside hw_supp (not_le.mp hgt)])
    have hint_lw : Integrable (fun z : R3 => (lapAnisoScalar3D w z) ^ 2) volume :=
      (((contDiff_lapAnisoScalar3D (m := 0)
        ((hw_cd3.of_le (by norm_num)) : ContDiff ℝ ((0 + 2 : ℕ) : ℕ∞) w)).continuous).pow
        2).integrable_of_hasCompactSupport hcs_lw
    let g_diag : R3 → ℝ := fun z => (S z 0 0) ^ 2 + (S z 1 1) ^ 2 + (S z 2 2) ^ 2
    have hint_gd : Integrable g_diag volume :=
      ((hint_S2 0 0).add (hint_S2 1 1)).add (hint_S2 2 2)
    have hpt_lw : ∀ z : R3, (lapAnisoScalar3D w z) ^ 2 ≤ (3 / (1 - κ) ^ 2) * g_diag z := fun z => by
      have htr_S := trace_saintVenantSol3D_of_kappaHarmonicGauge hh_cd4 hgauge z
      change (∑ i : Fin 3, S z i i) = (1 - κ) * lapAnisoScalar3D w z at htr_S
      have hlw_eq : lapAnisoScalar3D w z = (∑ i : Fin 3, S z i i) / (1 - κ) := by
        rw [htr_S, mul_div_cancel_left₀ _ h1mk_ne]
      rw [hlw_eq, div_pow, Fin.sum_univ_three]
      have h3 : (S z 0 0 + S z 1 1 + S z 2 2) ^ 2 ≤ 3 * g_diag z := by
        dsimp only [g_diag]
        nlinarith only [sq_nonneg (S z 0 0 - S z 1 1),
          sq_nonneg (S z 0 0 - S z 2 2), sq_nonneg (S z 1 1 - S z 2 2)]
      calc (S z 0 0 + S z 1 1 + S z 2 2) ^ 2 / (1 - κ) ^ 2
          ≤ (3 * g_diag z) / (1 - κ) ^ 2 :=
            div_le_div_of_nonneg_right h3 (sq_nonneg _)
        _ = (3 / (1 - κ) ^ 2) * g_diag z := by ring
    have hmono := integral_mono_ae hint_lw (hint_gd.const_mul (3 / (1 - κ) ^ 2))
      (Eventually.of_forall hpt_lw)
    have hgd_int : ∫ z : R3, g_diag z =
        ∑ i : Fin 3, ∫ z : R3, (S z i i) ^ 2 := by
      have ha1 := integral_add ((hint_S2 0 0).add (hint_S2 1 1)) (hint_S2 2 2)
      have ha2 := integral_add (hint_S2 0 0) (hint_S2 1 1)
      dsimp only [Pi.add_apply] at ha1 ha2
      change ∫ z : R3, ((S z 0 0) ^ 2 + (S z 1 1) ^ 2 + (S z 2 2) ^ 2) = _
      rw [ha1, ha2, Fin.sum_univ_three]
    have hdiag_le_all : (∑ i : Fin 3, ∫ z : R3, (S z i i) ^ 2) ≤
        ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (S z i j) ^ 2 :=
      Finset.sum_le_sum fun i _ =>
        Finset.single_le_sum (f := fun j : Fin 3 => ∫ z : R3, (S z i j) ^ 2)
          (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)
    rw [integral_const_mul, hgd_int] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left hdiag_le_all (by positivity))
  -- Bound each entry ∫ (Δ² h_{ij})² ≤ 2 ∫ (S_{ij})² + 2 κ² ∫ (∂_i ∂_j w)²:
  have hentry_le : ∀ i j : Fin 3,
      ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => h y i j)) z) ^ 2 ≤
        2 * (∫ z : R3, (S z i j) ^ 2) + 2 * κ ^ 2 * (∫ z : R3, (dR3 i (dR3 j w) z) ^ 2) :=
    fun i j => by
      have hu1 : Integrable (fun z => 2 * (S z i j) ^ 2) volume := (hint_S2 i j).const_mul 2
      have hu2 : Integrable (fun z => (2 * κ ^ 2) * (dR3 i (dR3 j w) z) ^ 2) volume :=
        (hint_Hw2 i j).const_mul (2 * κ ^ 2)
      have hu12 : Integrable (fun z => 2 * (S z i j) ^ 2 + (2 * κ ^ 2) * (dR3 i (dR3 j w) z) ^ 2)
          volume := hu1.add hu2
      have hpt : ∀ z : R3,
          (lapAnisoScalar3D (lapAnisoScalar3D (fun y => h y i j)) z) ^ 2 ≤
            2 * (S z i j) ^ 2 + (2 * κ ^ 2) * (dR3 i (dR3 j w) z) ^ 2 :=
        fun z => by
          have hsv := saintVenantSol3D_of_kappaHarmonicGauge hh_cd4 hgauge z i j
          have hbih_eq : lapAnisoScalar3D (lapAnisoScalar3D (fun y => h y i j)) z =
              S z i j + κ * dR3 i (dR3 j w) z := by linarith
          rw [hbih_eq]
          nlinarith only [sq_nonneg (S z i j - κ * dR3 i (dR3 j w) z)]
      have hm := integral_mono_ae (hint_bih2 i j) hu12 (Eventually.of_forall hpt)
      rwa [integral_add hu1 hu2, integral_const_mul, integral_const_mul] at hm
  calc (∑ i : Fin 3, ∑ j : Fin 3,
          ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => h y i j)) z) ^ 2)
      ≤ ∑ i : Fin 3, ∑ j : Fin 3,
          (2 * (∫ z : R3, (S z i j) ^ 2) +
            2 * κ ^ 2 * (∫ z : R3, (dR3 i (dR3 j w) z) ^ 2)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry_le i j
    _ = 2 * (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (S z i j) ^ 2) +
          2 * κ ^ 2 * (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (dR3 i (dR3 j w) z) ^ 2) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 2 * (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (S z i j) ^ 2) +
          2 * κ ^ 2 * ∫ z : R3, (lapAnisoScalar3D w z) ^ 2 := by
        rw [hessian_L2_eq_laplacian_L2_3D hR0 hw_cd3 hw_supp]
    _ ≤ 2 * (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (S z i j) ^ 2) +
          2 * κ ^ 2 * ((3 / (1 - κ) ^ 2) *
            ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (S z i j) ^ 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hlap_w_L2 (by positivity))
    _ = (2 + (6 * κ ^ 2) / (1 - κ) ^ 2) *
          ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (S z i j) ^ 2 := by ring

/-- **Headline Full 6-Component Zero-Gauge 3D Anisotropic Disjoint-Patch (`Γ_- ∩ Γ_+ = ∅`)
Squared-Logarithmic `L²(ℝ³)` Stability in `κ`-Harmonic Coordinate Gauge (`κ ≠ 1`):**
For any `κ ≠ 1` (including Einstein–De Donder harmonic coordinates `κ = 1/2` and Sharafutdinov
solenoidal gauge `κ = 0`) and any two near-flat `C⁵` symmetric `3 × 3` tensor perturbations
`h₁, h₂ : AnisoMatR 3` supported in `closedBall 0 R_0 ⊂ closedBall 0 R_Ω` (`3 * R_0 ≤ R_Ω`)
satisfying `IsKappaHarmonicGauge3D κ`, travel-time discrepancy `≤ δ` across strictly disjoint
antipodal caps `Γ_- × Γ_+` bounds **all 6 independent symmetric metric components** in `L²(ℝ³)` at
the **sharp squared-logarithmic rate `O(1 / (log(1 / η_0))²)`** with **zero gauge quotient**! -/
theorem kappa_harmonic_full_anisotropic_disjoint_patch_log_stability_3D
    {R_0 R_Ω η_dir η_cap ε L_h M_SV0 M_SV1 κ δ : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hδ_nn : 0 ≤ δ) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hLh_nn : 0 ≤ L_h) (hMw_le : (R_Ω * L_h) * ε ≤ 1 / 2)
    (hMSV0_nn : 0 ≤ M_SV0) (hMSV1_nn : 0 ≤ M_SV1)
    (hκ : κ ≠ 1) {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {h₁ h₂ : AnisoMatR 3}
    (hh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₁ z i j))
    (hh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₂ z i j))
    (hh₁_symm : ∀ z : R3, (h₁ z).IsSymm) (hh₂_symm : ∀ z : R3, (h₂ z).IsSymm)
    (hsupp₁ : ∀ z : R3, R_0 < ‖z‖ → h₁ z = 0)
    (hsupp₂ : ∀ z : R3, R_0 < ‖z‖ → h₂ z = 0)
    (hgauge₁ : IsKappaHarmonicGauge3D κ h₁) (hgauge₂ : IsKappaHarmonicGauge3D κ h₂)
    (hh₁_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₁ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hh₂_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₂ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQ₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ h₁) z w| ≤ (L_h * ε) * ‖w‖)
    (hQ₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ h₂) z w| ≤ (L_h * ε) * ‖w‖)
    (hSV₁_bd : ∀ (z : R3) (i j : Fin 3), |saintVenantSol3D h₁ z i j| ≤ M_SV0)
    (hSV₂_bd : ∀ (z : R3) (i j : Fin 3), |saintVenantSol3D h₂ z i j| ≤ M_SV0)
    (hSV₁_d1 : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D h₁ y i j) z| ≤ M_SV1)
    (hSV₂_d1 : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D h₂ y i j) z| ≤ M_SV1)
    (hpatch_data : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) p q -
        riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) p q| ≤ δ)
    (hη_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_h) ^ 2) * ε ^ 2))
    (hη_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_h) ^ 2) * ε ^ 2) < 1) :
    let α := min (1 / 2 : ℝ) (η_dir / 4)
    let N := Nat.ceil (32 / α)
    let θ_α := (1 / (2 : ℝ)) ^ N
    let L := 3 * R_0
    let η_0 := (2048 * R_0 ^ 2 / α ^ 2) *
      (2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_h) ^ 2) * ε ^ 2)
    let A_base := (1 + (2 * M_SV0 + 1) * L ^ 3) * (1 + (θ_α / (4 * L)) ^ 4)
    let C_SV := 9 * (((A_base ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (26 / (3 * θ_α)) ^ 13) +
      (192 * L ^ 5 * M_SV1 ^ 2) / θ_α ^ 2)
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h₁ z i j - h₂ z i j) ^ 2) ≤
      6561 * R_0 ^ 8 * (2 + (6 * κ ^ 2) / (1 - κ) ^ 2) *
        (C_SV / (Real.log (1 / η_0)) ^ 2) := by
  intro α N θ_α L η_0 A_base C_SV
  obtain ⟨hdisj, hSV_L2⟩ := ungauged_disjoint_patch_saintVenant_log_stability_3D
    hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le hδ_nn hε_nn hε_le hLh_nn hMw_le
    hMSV0_nn hMSV1_nn hθ₀ hh₁_cd hh₂_cd hh₁_symm hh₂_symm hsupp₁ hsupp₂
    hh₁_op hh₂_op hQ₁_lip hQ₂_lip hSV₁_bd hSV₂_bd hSV₁_d1 hSV₂_d1
    hpatch_data hη_pos hη_lt1
  let hd : AnisoMatR 3 := fun z => h₁ z - h₂ z
  have hhd_cd5 : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => hd z i j) :=
    fun i j => (hh₁_cd i j).sub (hh₂_cd i j)
  have hhd_supp : ∀ z : R3, R_0 < ‖z‖ → hd z = 0 :=
    fun z hz => by simp [hd, hsupp₁ z hz, hsupp₂ z hz]
  have hhd_gauge : IsKappaHarmonicGauge3D κ hd :=
    isKappaHarmonicGauge3D_sub
      (fun i j => (hh₁_cd i j).of_le (by norm_num))
      (fun i j => (hh₂_cd i j).of_le (by norm_num))
      hgauge₁ hgauge₂
  have hSV_hd_eq : ∀ (i j : Fin 3) (z : R3),
      saintVenantSol3D hd z i j =
        saintVenantSol3D h₁ z i j - saintVenantSol3D h₂ z i j := fun i j z => by
    have h1 := saintVenantSol3D_sub
      (fun r s => (hh₁_cd r s).of_le (by norm_num))
      (fun r s => (hh₂_cd r s).of_le (by norm_num)) z
    exact congrFun (congrFun h1 i) j
  have hbih_le := kappa_harmonic_biharmonic_L2_le_saintVenant_L2_3D
    hR0_pos hκ hhd_cd5 hhd_supp hhd_gauge
  have hSV_sum_eq : (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (saintVenantSol3D hd z i j) ^ 2) =
      ∑ i : Fin 3, ∑ j : Fin 3,
        ∫ z : R3, (saintVenantSol3D h₁ z i j - saintVenantSol3D h₂ z i j) ^ 2 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      integral_congr_ae (Eventually.of_forall fun z => by dsimp only; rw [hSV_hd_eq i j z])
  rw [hSV_sum_eq] at hbih_le
  refine ⟨hdisj, ?_⟩
  calc (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h₁ z i j - h₂ z i j) ^ 2)
      ≤ ∑ i : Fin 3, ∑ j : Fin 3,
          (6561 * R_0 ^ 8 *
            ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          biharmonic_coercivity_L2_3D hR0_pos ((hhd_cd5 i j).of_le (by norm_num))
            (fun z hz => by simp [hsupp₁ z hz, hsupp₂ z hz])
    _ = 6561 * R_0 ^ 8 *
          (∑ i : Fin 3, ∑ j : Fin 3,
            ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2) := by
        simp_rw [← Finset.mul_sum]
    _ ≤ 6561 * R_0 ^ 8 *
          ((2 + (6 * κ ^ 2) / (1 - κ) ^ 2) *
            ∑ i : Fin 3, ∑ j : Fin 3,
              ∫ z : R3, (saintVenantSol3D h₁ z i j - saintVenantSol3D h₂ z i j) ^ 2) :=
        mul_le_mul_of_nonneg_left hbih_le (by positivity)
    _ ≤ 6561 * R_0 ^ 8 * ((2 + (6 * κ ^ 2) / (1 - κ) ^ 2) *
          (C_SV / (Real.log (1 / η_0)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSV_L2 (by positivity))
          (by positivity)
    _ = 6561 * R_0 ^ 8 * (2 + (6 * κ ^ 2) / (1 - κ) ^ 2) *
          (C_SV / (Real.log (1 / η_0)) ^ 2) := by ring

/-- **Einstein–De Donder Harmonic Coordinate Gauge (`κ = 1 / 2`) Full 6-Component Disjoint-Patch
Squared-Logarithmic `L²(ℝ³)` Stability Corollary (`52488 R_0⁸ C_SV / (log(1 / η_0))²`):** -/
theorem deDonder_harmonic_full_anisotropic_disjoint_patch_log_stability_3D
    {R_0 R_Ω η_dir η_cap ε L_h M_SV0 M_SV1 δ : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hδ_nn : 0 ≤ δ) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hLh_nn : 0 ≤ L_h) (hMw_le : (R_Ω * L_h) * ε ≤ 1 / 2)
    (hMSV0_nn : 0 ≤ M_SV0) (hMSV1_nn : 0 ≤ M_SV1)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {h₁ h₂ : AnisoMatR 3}
    (hh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₁ z i j))
    (hh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₂ z i j))
    (hh₁_symm : ∀ z : R3, (h₁ z).IsSymm) (hh₂_symm : ∀ z : R3, (h₂ z).IsSymm)
    (hsupp₁ : ∀ z : R3, R_0 < ‖z‖ → h₁ z = 0)
    (hsupp₂ : ∀ z : R3, R_0 < ‖z‖ → h₂ z = 0)
    (hgauge₁ : IsDeDonderHarmonicGauge3D h₁) (hgauge₂ : IsDeDonderHarmonicGauge3D h₂)
    (hh₁_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₁ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hh₂_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₂ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQ₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ h₁) z w| ≤ (L_h * ε) * ‖w‖)
    (hQ₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ h₂) z w| ≤ (L_h * ε) * ‖w‖)
    (hSV₁_bd : ∀ (z : R3) (i j : Fin 3), |saintVenantSol3D h₁ z i j| ≤ M_SV0)
    (hSV₂_bd : ∀ (z : R3) (i j : Fin 3), |saintVenantSol3D h₂ z i j| ≤ M_SV0)
    (hSV₁_d1 : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D h₁ y i j) z| ≤ M_SV1)
    (hSV₂_d1 : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D h₂ y i j) z| ≤ M_SV1)
    (hpatch_data : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) p q -
        riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) p q| ≤ δ)
    (hη_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_h) ^ 2) * ε ^ 2))
    (hη_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_h) ^ 2) * ε ^ 2) < 1) :
    let α := min (1 / 2 : ℝ) (η_dir / 4)
    let N := Nat.ceil (32 / α)
    let θ_α := (1 / (2 : ℝ)) ^ N
    let L := 3 * R_0
    let η_0 := (2048 * R_0 ^ 2 / α ^ 2) *
      (2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_h) ^ 2) * ε ^ 2)
    let A_base := (1 + (2 * M_SV0 + 1) * L ^ 3) * (1 + (θ_α / (4 * L)) ^ 4)
    let C_SV := 9 * (((A_base ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (26 / (3 * θ_α)) ^ 13) +
      (192 * L ^ 5 * M_SV1 ^ 2) / θ_α ^ 2)
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h₁ z i j - h₂ z i j) ^ 2) ≤
      (52488 * R_0 ^ 8 * C_SV) / (Real.log (1 / η_0)) ^ 2 := by
  intro α N θ_α L η_0 A_base C_SV
  obtain ⟨hdisj, hbd⟩ := kappa_harmonic_full_anisotropic_disjoint_patch_log_stability_3D
    (κ := 1 / 2) hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le hδ_nn hε_nn hε_le
    hLh_nn hMw_le hMSV0_nn hMSV1_nn (by norm_num) hθ₀ hh₁_cd hh₂_cd hh₁_symm hh₂_symm
    hsupp₁ hsupp₂ hgauge₁ hgauge₂ hh₁_op hh₂_op hQ₁_lip hQ₂_lip
    hSV₁_bd hSV₂_bd hSV₁_d1 hSV₂_d1 hpatch_data hη_pos hη_lt1
  refine ⟨hdisj, hbd.trans_eq ?_⟩
  ring

/-- **Sharafutdinov Solenoidal Coordinate Gauge (`κ = 0`) Full 6-Component Disjoint-Patch
Squared-Logarithmic `L²(ℝ³)` Stability Corollary (`13122 R_0⁸ C_SV / (log(1 / η_0))²`):** -/
theorem solenoidal_full_anisotropic_disjoint_patch_log_stability_3D
    {R_0 R_Ω η_dir η_cap ε L_h M_SV0 M_SV1 δ : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hδ_nn : 0 ≤ δ) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hLh_nn : 0 ≤ L_h) (hMw_le : (R_Ω * L_h) * ε ≤ 1 / 2)
    (hMSV0_nn : 0 ≤ M_SV0) (hMSV1_nn : 0 ≤ M_SV1)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {h₁ h₂ : AnisoMatR 3}
    (hh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₁ z i j))
    (hh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₂ z i j))
    (hh₁_symm : ∀ z : R3, (h₁ z).IsSymm) (hh₂_symm : ∀ z : R3, (h₂ z).IsSymm)
    (hsupp₁ : ∀ z : R3, R_0 < ‖z‖ → h₁ z = 0)
    (hsupp₂ : ∀ z : R3, R_0 < ‖z‖ → h₂ z = 0)
    (hgauge₁ : IsSolenoidalAniso3D h₁) (hgauge₂ : IsSolenoidalAniso3D h₂)
    (hh₁_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₁ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hh₂_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₂ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQ₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ h₁) z w| ≤ (L_h * ε) * ‖w‖)
    (hQ₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ h₂) z w| ≤ (L_h * ε) * ‖w‖)
    (hSV₁_bd : ∀ (z : R3) (i j : Fin 3), |saintVenantSol3D h₁ z i j| ≤ M_SV0)
    (hSV₂_bd : ∀ (z : R3) (i j : Fin 3), |saintVenantSol3D h₂ z i j| ≤ M_SV0)
    (hSV₁_d1 : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D h₁ y i j) z| ≤ M_SV1)
    (hSV₂_d1 : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D h₂ y i j) z| ≤ M_SV1)
    (hpatch_data : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) p q -
        riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) p q| ≤ δ)
    (hη_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_h) ^ 2) * ε ^ 2))
    (hη_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_h) ^ 2) * ε ^ 2) < 1) :
    let α := min (1 / 2 : ℝ) (η_dir / 4)
    let N := Nat.ceil (32 / α)
    let θ_α := (1 / (2 : ℝ)) ^ N
    let L := 3 * R_0
    let η_0 := (2048 * R_0 ^ 2 / α ^ 2) *
      (2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_h) ^ 2) * ε ^ 2)
    let A_base := (1 + (2 * M_SV0 + 1) * L ^ 3) * (1 + (θ_α / (4 * L)) ^ 4)
    let C_SV := 9 * (((A_base ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (26 / (3 * θ_α)) ^ 13) +
      (192 * L ^ 5 * M_SV1 ^ 2) / θ_α ^ 2)
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h₁ z i j - h₂ z i j) ^ 2) ≤
      (13122 * R_0 ^ 8 * C_SV) / (Real.log (1 / η_0)) ^ 2 := by
  intro α N θ_α L η_0 A_base C_SV
  obtain ⟨hdisj, hbd⟩ := kappa_harmonic_full_anisotropic_disjoint_patch_log_stability_3D
    (κ := 0) hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le hδ_nn hε_nn hε_le
    hLh_nn hMw_le hMSV0_nn hMSV1_nn (by norm_num) hθ₀ hh₁_cd hh₂_cd hh₁_symm hh₂_symm
    hsupp₁ hsupp₂ hgauge₁ hgauge₂ hh₁_op hh₂_op hQ₁_lip hQ₂_lip
    hSV₁_bd hSV₂_bd hSV₁_d1 hSV₂_d1 hpatch_data hη_pos hη_lt1
  refine ⟨hdisj, hbd.trans_eq ?_⟩
  ring

/-- **Exact Full 6-Component Zero-Gauge Pointwise Uniqueness (`h₁ z i j = h₂ z i j`) in
`κ`-Harmonic Coordinate Gauge (`κ ≠ 1`):** -/
theorem kappa_harmonic_full_anisotropic_disjoint_patch_exact_uniqueness_3D
    {R_0 η_dir κ : ℝ} (hR0_pos : 0 < R_0) (hη_dir_pos : 0 < η_dir) (hκ : κ ≠ 1)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {h₁ h₂ : AnisoMatR 3}
    (hh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₁ z i j))
    (hh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₂ z i j))
    (hh₁_symm : ∀ z : R3, (h₁ z).IsSymm) (hh₂_symm : ∀ z : R3, (h₂ z).IsSymm)
    (hsupp₁ : ∀ z : R3, R_0 < ‖z‖ → h₁ z = 0)
    (hsupp₂ : ∀ z : R3, R_0 < ‖z‖ → h₂ z = 0)
    (hgauge₁ : IsKappaHarmonicGauge3D κ h₁) (hgauge₂ : IsKappaHarmonicGauge3D κ h₂)
    (hcap_eq : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      rayTransform2 (realAnisoToSymTensor2 h₁) x θ =
        rayTransform2 (realAnisoToSymTensor2 h₂) x θ) :
    ∀ (z : R3) (i j : Fin 3), h₁ z i j = h₂ z i j := by
  obtain ⟨hSV_eq, -⟩ := ungauged_disjoint_patch_rayTransform2_quotient_uniqueness_3D
    hR0_pos hη_dir_pos hθ₀ hh₁_cd hh₂_cd hh₁_symm hh₂_symm hsupp₁ hsupp₂ hcap_eq
  let hd : AnisoMatR 3 := fun z => h₁ z - h₂ z
  have hhd_cd5 : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => hd z i j) :=
    fun i j => (hh₁_cd i j).sub (hh₂_cd i j)
  have hhd_supp : ∀ z : R3, R_0 < ‖z‖ → hd z = 0 :=
    fun z hz => by simp [hd, hsupp₁ z hz, hsupp₂ z hz]
  have hhd_gauge : IsKappaHarmonicGauge3D κ hd :=
    isKappaHarmonicGauge3D_sub
      (fun i j => (hh₁_cd i j).of_le (by norm_num))
      (fun i j => (hh₂_cd i j).of_le (by norm_num))
      hgauge₁ hgauge₂
  have hSV_hd0 : ∀ (i j : Fin 3) (z : R3), saintVenantSol3D hd z i j = 0 := fun i j z => by
    have h1 := saintVenantSol3D_sub
      (fun r s => (hh₁_cd r s).of_le (by norm_num))
      (fun r s => (hh₂_cd r s).of_le (by norm_num)) z
    have h2 : saintVenantSol3D hd z = 0 := by
      change saintVenantSol3D (fun y => h₁ y - h₂ y) z = 0
      rw [h1, hSV_eq z, sub_self]
    rw [h2]; rfl
  have hbih_le := kappa_harmonic_biharmonic_L2_le_saintVenant_L2_3D
    hR0_pos hκ hhd_cd5 hhd_supp hhd_gauge
  simp_rw [hSV_hd0, zero_pow two_ne_zero, integral_zero, Finset.sum_const_zero, mul_zero] at hbih_le
  intro z i j
  have hbih_ij_le0 :
      ∫ y : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun u => hd u i j)) y) ^ 2 ≤ 0 := by
    have h1 : ∫ y : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun u => hd u i j)) y) ^ 2 ≤
        ∑ j' : Fin 3,
          ∫ y : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun u => hd u i j')) y) ^ 2 :=
      Finset.single_le_sum
        (f := fun j' : Fin 3 =>
          ∫ y : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun u => hd u i j')) y) ^ 2)
        (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)
    have h2 : (∑ j' : Fin 3,
          ∫ y : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun u => hd u i j')) y) ^ 2) ≤
        ∑ i' : Fin 3, ∑ j' : Fin 3,
          ∫ y : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun u => hd u i' j')) y) ^ 2 :=
      Finset.single_le_sum
        (f := fun i' : Fin 3 => ∑ j' : Fin 3,
          ∫ y : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun u => hd u i' j')) y) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
        (Finset.mem_univ i)
    exact (h1.trans h2).trans hbih_le
  have hhd_ij_le0 : ∫ y : R3, (hd y i j) ^ 2 ≤ 0 := by
    have hb := biharmonic_coercivity_L2_3D hR0_pos ((hhd_cd5 i j).of_le (by norm_num))
      (fun y hy => by rw [hhd_supp y hy]; rfl)
    exact hb.trans (by nlinarith only [hbih_ij_le0, show 0 ≤ 6561 * R_0 ^ 8 by positivity])
  have hhd_int0 : ∫ y : R3, (hd y i j) ^ 2 = 0 :=
    le_antisymm hhd_ij_le0 (integral_nonneg fun _ => sq_nonneg _)
  have hcs : HasCompactSupport (fun y : R3 => (hd y i j) ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
      fun y hy => by
        rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
        have hs : hd y i j = 0 := by rw [hhd_supp y (not_le.mp hgt)]; rfl
        exact hy (by simp [hs])
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ => sq_nonneg _)
    ((((hhd_cd5 i j).continuous).pow 2).integrable_of_hasCompactSupport hcs)).mp hhd_int0
  have hpt := (((hhd_cd5 i j).continuous).pow 2).ae_eq_iff_eq volume continuous_const |>.mp hae
  have hz0 : h₁ z i j - h₂ z i j = 0 := sq_eq_zero_iff.mp (congrFun hpt z)
  exact sub_eq_zero.mp hz0

/-! ## Section 3: Sharp `κ = 1` Potential-Hessian Obstruction & Explicit Order-4 Airy
    Transverse-Traceless (`div h = 0 ∧ tr h = 0`) Full-Shear Witness -/

/-- **Sharpness of `κ ≠ 1` (`κ = 1` Pure-Potential Hessian Obstruction Theorem):**
For every core radius `0 < R_0`, there exists a smooth `C^∞_c(B(0, R_0))` symmetric `3 × 3` tensor
perturbation `h_pot : AnisoMatR 3` (`h_pot(z)_{ij} = ∂_i ∂_j f(z)`) such that:
1. `h_pot` is **strictly non-zero** (`∃ z i, h_pot z i i ≠ 0`),
2. `h_pot` satisfies the critical **`κ = 1` harmonic gauge condition**
   `IsKappaHarmonicGauge3D 1 h_pot` (`(div h_pot)_j = ∂_j (tr h_pot)` everywhere on `ℝ³`),
3. Yet `saintVenantSol3D h_pot z = 0` for **all** `z ∈ ℝ³` and
   `rayTransform2 (realAnisoToSymTensor2 h_pot) x θ = 0` for **all** `(x, θ)` with `‖θ‖ = 1`! -/
theorem kappa_one_potential_hessian_obstruction_3D {R_0 : ℝ} (hR0_pos : 0 < R_0) :
    ∃ h_pot : AnisoMatR 3,
      (∀ (m : ℕ) (i j : Fin 3), ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => h_pot z i j)) ∧
      (∀ z : R3, (h_pot z).IsSymm) ∧
      (∀ z : R3, R_0 < ‖z‖ → h_pot z = 0) ∧
      IsKappaHarmonicGauge3D 1 h_pot ∧
      (∃ (z : R3) (i : Fin 3), h_pot z i i ≠ 0) ∧
      (∀ z : R3, saintVenantSol3D h_pot z = 0) ∧
      (∀ (x θ : R3), ‖θ‖ = 1 → rayTransform2 (realAnisoToSymTensor2 h_pot) x θ = 0) := by
  obtain ⟨_, c_wit, _, _, _, _, _, _,
      _, _, _, _, _, _, _,
      hcb_cd, hcb_supp, hc0_ne, _, _, _, _, _, _, _⟩ :=
    concrete_tilted_tti_full_shear_witness_3D hR0_pos (le_refl (3 * R_0))
      (by norm_num : (0 : ℝ) < 1 / 4) (le_refl (1 / 4))
  let v : R3 → R3 := fun z => mkR3 (dR3 0 c_wit z) (dR3 1 c_wit z) (dR3 2 c_wit z)
  have hv_coord : ∀ (k : Fin 3) (z : R3), v z k = dR3 k c_wit z := fun k z => by
    fin_cases k <;> simp [v]
  let h_pot : AnisoMatR 3 := symGrad3D v
  have hh_eq : ∀ (z : R3) (i j : Fin 3), h_pot z i j = dR3 i (dR3 j c_wit) z := fun z i j => by
    dsimp only [h_pot, symGrad3D]
    have hvi : (fun y => v y i) = dR3 i c_wit := funext fun y => hv_coord i y
    have hvj : (fun y => v y j) = dR3 j c_wit := funext fun y => hv_coord j y
    rw [hvi, hvj, dR3_comm_of_contDiff_two (hcb_cd 2).1 j i z]
    ring
  have hh_cd : ∀ (m : ℕ) (i j : Fin 3), ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => h_pot z i j) :=
    fun m i j => by
      have hfn : (fun z => h_pot z i j) = dR3 i (dR3 j c_wit) :=
        funext fun z => hh_eq z i j
      rw [hfn]
      exact contDiff_nat_dR3 (m := m) i
        (contDiff_nat_dR3 (m := m + 1) j (hcb_cd (m + 2)).1)
  have hc_supp : ∀ z : R3, R_0 < ‖z‖ → c_wit z = 0 := fun z hz => (hcb_supp z hz).1
  have hh_supp : ∀ z : R3, R_0 < ‖z‖ → h_pot z = 0 := fun z hz => by
    ext i j
    rw [hh_eq z i j]
    exact dR3_eq_zero_of_outside (fun _ hw => dR3_eq_zero_of_outside hc_supp j hw) i hz
  have hgauge1 : IsKappaHarmonicGauge3D 1 h_pot := fun z j => by
    rw [one_mul]
    have htr : traceAniso3D h_pot = lapAnisoScalar3D c_wit :=
      funext fun y => by
        unfold traceAniso3D lapAnisoScalar3D
        exact Finset.sum_congr rfl fun k _ => hh_eq y k k
    rw [htr, dR3_lapAnisoScalar3D_comm (hcb_cd 3).1 j z]
    unfold divAniso3D lapAnisoScalar3D
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfn : (fun y => h_pot y j k) = dR3 k (dR3 j c_wit) :=
      funext fun y => by
        rw [hh_eq y j k, dR3_comm_of_contDiff_two (hcb_cd 2).1 j k y]
    rw [hfn]
  have hnonzero : ∃ (z : R3) (i : Fin 3), h_pot z i i ≠ 0 := by
    by_contra hall0
    have hlap0 : ∀ z : R3, lapAnisoScalar3D c_wit z = 0 := fun z => by
      unfold lapAnisoScalar3D
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← hh_eq z i i]
      exact Classical.not_not.mp fun hne => hall0 ⟨z, i, hne⟩
    have hle := laplacian_coercivity_L2_3D hR0_pos (hcb_cd 2).1 hc_supp
    simp_rw [hlap0, zero_pow two_ne_zero, integral_zero, mul_zero] at hle
    have hint0 : ∫ z : R3, (c_wit z) ^ 2 = 0 :=
      le_antisymm hle (integral_nonneg fun _ => sq_nonneg _)
    have hcs : HasCompactSupport (fun z : R3 => (c_wit z) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          exact hz (by simp [hc_supp z (not_le.mp hgt)])
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _)
      ((((hcb_cd 0).1.continuous).pow 2).integrable_of_hasCompactSupport hcs)).mp hint0
    have hpt := (((hcb_cd 0).1.continuous).pow 2).ae_eq_iff_eq volume continuous_const |>.mp hae
    exact hc0_ne (sq_eq_zero_iff.mp (congrFun hpt 0))
  have hSV0 : ∀ z : R3, saintVenantSol3D h_pot z = 0 := fun z => by
    refine saintVenantSol3D_symGrad3D_eq_zero (fun k => ?_) z
    have hfn : (fun y => v y k) = dR3 k c_wit := funext fun y => hv_coord k y
    rw [hfn]
    exact contDiff_nat_dR3 (m := 5) k (hcb_cd 6).1
  have hray0 : ∀ (x θ : R3), ‖θ‖ = 1 →
      rayTransform2 (realAnisoToSymTensor2 h_pot) x θ = 0 := fun x θ hθ => by
    let vc : Fin 3 → R3 → ℂ := fun i y => ((v y i : ℝ) : ℂ)
    have hvc_cd : ∀ i : Fin 3, ContDiff ℝ 1 (vc i) := fun i => by
      have hfn : vc i = fun y => Complex.ofRealCLM (dR3 i c_wit y) :=
        funext fun y => by dsimp only [vc]; rw [hv_coord i y]; rfl
      rw [hfn]
      exact Complex.ofRealCLM.contDiff.comp (contDiff_nat_dR3 (m := 1) i (hcb_cd 2).1)
    have hvc_supp : ∀ (i : Fin 3) (y : R3), R_0 < ‖y‖ → vc i y = 0 := fun i y hy => by
      dsimp only [vc]
      rw [hv_coord i y, dR3_eq_zero_of_outside hc_supp i hy, Complex.ofReal_zero]
    have hnd_eq : realAnisoToSymTensor2 h_pot = symGradND e3 vc := by
      funext y i j
      have hdd : ∀ (p q : Fin 3), dirDeriv e3 p (vc q) y = ((dR3 p (fun u => v u q) y : ℝ) : ℂ) :=
        fun p q => by
          unfold dirDeriv dR3
          have h1 : HasFDerivAt (vc q)
              (Complex.ofRealCLM.comp (fderiv ℝ (fun u => v u q) y)) y := by
            have hvq_fn : (fun u => v u q) = dR3 q c_wit := funext fun u => hv_coord q u
            have hvq_diff : DifferentiableAt ℝ (fun u => v u q) y := by
              rw [hvq_fn]
              exact ((contDiff_nat_dR3 (m := 1) q (hcb_cd 2).1).differentiable one_ne_zero) y
            exact Complex.ofRealCLM.hasFDerivAt.comp y hvq_diff.hasFDerivAt
          rw [h1.fderiv]; rfl
      dsimp only [realAnisoToSymTensor2, symGradND, h_pot, symGrad3D]
      rw [hdd i j, hdd j i]
      push_cast
      ring
    rw [hnd_eq]
    exact rayTransform2_symGrad_eq_zero hR0_pos hvc_cd hvc_supp x θ hθ
  exact ⟨h_pot, hh_cd, symGrad3D_isSymm v, hh_supp, hgauge1, hnonzero, hSV0, hray0⟩

/-- Planar `(0, 1)` Airy stress tensor `A_{01}(g)`
(`div A_{01}(g) = 0`, `tr A_{01}(g) = (∂_0² + ∂_1²) g`). -/
noncomputable def airy01Aniso3D (g : R3 → ℝ) : AnisoMatR 3 :=
  fun z i j =>
    match i.val, j.val with
    | 0, 0 => dR3 1 (dR3 1 g) z
    | 1, 1 => dR3 0 (dR3 0 g) z
    | 0, 1 => -dR3 0 (dR3 1 g) z
    | 1, 0 => -dR3 0 (dR3 1 g) z
    | _, _ => 0

/-- Planar `(0, 2)` Airy stress tensor `A_{02}(g)`
(`div A_{02}(g) = 0`, `tr A_{02}(g) = (∂_0² + ∂_2²) g`). -/
noncomputable def airy02Aniso3D (g : R3 → ℝ) : AnisoMatR 3 :=
  fun z i j =>
    match i.val, j.val with
    | 0, 0 => dR3 2 (dR3 2 g) z
    | 2, 2 => dR3 0 (dR3 0 g) z
    | 0, 2 => -dR3 0 (dR3 2 g) z
    | 2, 0 => -dR3 0 (dR3 2 g) z
    | _, _ => 0

/-- **Order-4 Transverse-Traceless (`div = 0 ∧ tr = 0`) Airy Symmetric 2-Tensor Operator:**
`airyTTAniso3D f = A_{01}((∂_0² + ∂_2²) f) - A_{02}((∂_0² + ∂_1²) f)`. -/
noncomputable def airyTTAniso3D (f : R3 → ℝ) : AnisoMatR 3 :=
  fun z =>
    airy01Aniso3D (fun y => dR3 0 (dR3 0 f) y + dR3 2 (dR3 2 f) y) z -
      airy02Aniso3D (horizLap3D f) z

lemma airyTTAniso3D_isSymm (f : R3 → ℝ) (z : R3) :
    (airyTTAniso3D f z).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [airyTTAniso3D, airy01Aniso3D, airy02Aniso3D]

lemma divAniso3D_airy01Aniso3D {g : R3 → ℝ} (hg : ContDiff ℝ (3 : ℕ∞) g)
    (z : R3) (j : Fin 3) :
    divAniso3D (airy01Aniso3D g) z j = 0 := by
  have hg2 : ContDiff ℝ (2 : ℕ∞) g := hg.of_le (by norm_num)
  have hd0_2 : ContDiff ℝ (2 : ℕ∞) (dR3 0 g) :=
    contDiff_nat_dR3 (m := 2) 0 (hg : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) g)
  have hd1_2 : ContDiff ℝ (2 : ℕ∞) (dR3 1 g) :=
    contDiff_nat_dR3 (m := 2) 1 (hg : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) g)
  have hd01_d : Differentiable ℝ (dR3 0 (dR3 1 g)) :=
    (contDiff_nat_dR3 (m := 1) 0 (hd1_2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable
      one_ne_zero
  have hneg : ∀ k : Fin 3, dR3 k (fun y => -dR3 0 (dR3 1 g) y) z =
      -dR3 k (dR3 0 (dR3 1 g)) z := fun k => by
    have hfn : (fun y => -dR3 0 (dR3 1 g) y) = fun y => (-1 : ℝ) * dR3 0 (dR3 1 g) y :=
      funext fun _ => by ring
    rw [hfn, dR3_const_mul_apply (-1) hd01_d k z]; ring
  have hd0 : ∀ k : Fin 3, dR3 k (fun _ : R3 => (0 : ℝ)) z = 0 := fun k => by
    unfold dR3; simp
  unfold divAniso3D
  rw [Fin.sum_univ_three]
  fin_cases j
  · change dR3 0 (dR3 1 (dR3 1 g)) z + dR3 1 (fun y => -dR3 0 (dR3 1 g) y) z +
        dR3 2 (fun _ => 0) z = 0
    rw [hneg 1, hd0 2, dR3_comm_of_contDiff_two hd1_2 0 1 z]
    ring
  · change dR3 0 (fun y => -dR3 0 (dR3 1 g) y) z + dR3 1 (dR3 0 (dR3 0 g)) z +
        dR3 2 (fun _ => 0) z = 0
    have hc01 : dR3 0 (dR3 1 g) = dR3 1 (dR3 0 g) :=
      funext fun y => dR3_comm_of_contDiff_two hg2 0 1 y
    rw [hneg 0, hd0 2, hc01, dR3_comm_of_contDiff_two hd0_2 0 1 z]
    ring
  · change dR3 0 (fun _ => 0) z + dR3 1 (fun _ => 0) z + dR3 2 (fun _ => 0) z = 0
    rw [hd0 0, hd0 1, hd0 2]; ring

lemma divAniso3D_airy02Aniso3D {g : R3 → ℝ} (hg : ContDiff ℝ (3 : ℕ∞) g)
    (z : R3) (j : Fin 3) :
    divAniso3D (airy02Aniso3D g) z j = 0 := by
  have hg2 : ContDiff ℝ (2 : ℕ∞) g := hg.of_le (by norm_num)
  have hd0_2 : ContDiff ℝ (2 : ℕ∞) (dR3 0 g) :=
    contDiff_nat_dR3 (m := 2) 0 (hg : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) g)
  have hd2_2 : ContDiff ℝ (2 : ℕ∞) (dR3 2 g) :=
    contDiff_nat_dR3 (m := 2) 2 (hg : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) g)
  have hd02_d : Differentiable ℝ (dR3 0 (dR3 2 g)) :=
    (contDiff_nat_dR3 (m := 1) 0 (hd2_2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable
      one_ne_zero
  have hneg : ∀ k : Fin 3, dR3 k (fun y => -dR3 0 (dR3 2 g) y) z =
      -dR3 k (dR3 0 (dR3 2 g)) z := fun k => by
    have hfn : (fun y => -dR3 0 (dR3 2 g) y) = fun y => (-1 : ℝ) * dR3 0 (dR3 2 g) y :=
      funext fun _ => by ring
    rw [hfn, dR3_const_mul_apply (-1) hd02_d k z]; ring
  have hd0 : ∀ k : Fin 3, dR3 k (fun _ : R3 => (0 : ℝ)) z = 0 := fun k => by
    unfold dR3; simp
  unfold divAniso3D
  rw [Fin.sum_univ_three]
  fin_cases j
  · change dR3 0 (dR3 2 (dR3 2 g)) z + dR3 1 (fun _ => 0) z +
        dR3 2 (fun y => -dR3 0 (dR3 2 g) y) z = 0
    rw [hd0 1, hneg 2, dR3_comm_of_contDiff_two hd2_2 0 2 z]
    ring
  · change dR3 0 (fun _ => 0) z + dR3 1 (fun _ => 0) z + dR3 2 (fun _ => 0) z = 0
    rw [hd0 0, hd0 1, hd0 2]; ring
  · change dR3 0 (fun y => -dR3 0 (dR3 2 g) y) z + dR3 1 (fun _ => 0) z +
        dR3 2 (dR3 0 (dR3 0 g)) z = 0
    have hc02 : dR3 0 (dR3 2 g) = dR3 2 (dR3 0 g) :=
      funext fun y => dR3_comm_of_contDiff_two hg2 0 2 y
    rw [hneg 0, hd0 1, hc02, dR3_comm_of_contDiff_two hd0_2 0 2 z]
    ring

/-- **Exact Transverse-Traceless (`div = 0 ∧ tr = 0`) & Universal `κ`-Harmonic Gauge Property of
`airyTTAniso3D f`:** -/
theorem airyTTAniso3D_transverse_traceless_and_kappaGauge {f : R3 → ℝ}
    (hf : ContDiff ℝ (5 : ℕ∞) f) :
    (∀ z : R3, traceAniso3D (airyTTAniso3D f) z = 0) ∧
    (∀ (z : R3) (j : Fin 3), divAniso3D (airyTTAniso3D f) z j = 0) ∧
    (∀ κ : ℝ, IsKappaHarmonicGauge3D κ (airyTTAniso3D f)) := by
  let g02 : R3 → ℝ := fun y => dR3 0 (dR3 0 f) y + dR3 2 (dR3 2 f) y
  let g01 : R3 → ℝ := horizLap3D f
  have hd_rr : ∀ r : Fin 3, ContDiff ℝ (3 : ℕ∞) (dR3 r (dR3 r f)) := fun r =>
    contDiff_nat_dR3 (m := 3) r
      (contDiff_nat_dR3 (m := 4) r (hf : ContDiff ℝ ((4 + 1 : ℕ) : ℕ∞) f))
  have hg02_cd3 : ContDiff ℝ (3 : ℕ∞) g02 := (hd_rr 0).add (hd_rr 2)
  have hg01_cd3 : ContDiff ℝ (3 : ℕ∞) g01 :=
    contDiff_horizLap3D (m := 3) (hf : ContDiff ℝ ((3 + 2 : ℕ) : ℕ∞) f)
  have hA01_cd1 : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => airy01Aniso3D g02 z i j) :=
    fun i j => by
      fin_cases i <;> fin_cases j <;> simp only [airy01Aniso3D]
      · exact contDiff_nat_dR3 (m := 1) 1
          (contDiff_nat_dR3 (m := 2) 1 (hg02_cd3 : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) _))
      · exact (contDiff_nat_dR3 (m := 1) 0
          (contDiff_nat_dR3 (m := 2) 1 (hg02_cd3 : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) _))).neg
      · exact contDiff_const
      · exact (contDiff_nat_dR3 (m := 1) 0
          (contDiff_nat_dR3 (m := 2) 1 (hg02_cd3 : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) _))).neg
      · exact contDiff_nat_dR3 (m := 1) 0
          (contDiff_nat_dR3 (m := 2) 0 (hg02_cd3 : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) _))
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_const
  have hA02_cd1 : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => airy02Aniso3D g01 z i j) :=
    fun i j => by
      fin_cases i <;> fin_cases j <;> simp only [airy02Aniso3D]
      · exact contDiff_nat_dR3 (m := 1) 2
          (contDiff_nat_dR3 (m := 2) 2 (hg01_cd3 : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) _))
      · exact contDiff_const
      · exact (contDiff_nat_dR3 (m := 1) 0
          (contDiff_nat_dR3 (m := 2) 2 (hg01_cd3 : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) _))).neg
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_const
      · exact (contDiff_nat_dR3 (m := 1) 0
          (contDiff_nat_dR3 (m := 2) 2 (hg01_cd3 : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) _))).neg
      · exact contDiff_const
      · exact contDiff_nat_dR3 (m := 1) 0
          (contDiff_nat_dR3 (m := 2) 0 (hg01_cd3 : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) _))
  have hcomm_pair : ∀ (p q : Fin 3) (z : R3),
      dR3 p (dR3 p (dR3 q (dR3 q f))) z = dR3 q (dR3 q (dR3 p (dR3 p f))) z := fun p q z => by
    have hf2 : ContDiff ℝ (2 : ℕ∞) f := hf.of_le (by norm_num)
    have hq3 : ContDiff ℝ (3 : ℕ∞) (dR3 q f) :=
      contDiff_nat_dR3 (m := 3) q ((hf.of_le (by norm_num)) : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) f)
    have hp3 : ContDiff ℝ (3 : ℕ∞) (dR3 p f) :=
      contDiff_nat_dR3 (m := 3) p ((hf.of_le (by norm_num)) : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) f)
    have h1 : dR3 p (dR3 q (dR3 q f)) = dR3 q (dR3 q (dR3 p f)) :=
      funext fun y => by
        have hqp : dR3 p (dR3 q f) = dR3 q (dR3 p f) :=
          funext fun u => dR3_comm_of_contDiff_two hf2 p q u
        rw [dR3_comm_of_contDiff_two (hq3.of_le (by norm_num)) p q y, hqp]
    have h2 : dR3 p (dR3 q (dR3 q (dR3 p f))) z = dR3 q (dR3 q (dR3 p (dR3 p f))) z := by
      have hqp2 : dR3 p (dR3 q (dR3 p f)) = dR3 q (dR3 p (dR3 p f)) :=
        funext fun u => dR3_comm_of_contDiff_two (hp3.of_le (by norm_num)) p q u
      have hqp_cd2 : ContDiff ℝ (2 : ℕ∞) (dR3 q (dR3 p f)) :=
        contDiff_nat_dR3 (m := 2) q (hp3 : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) _)
      rw [dR3_comm_of_contDiff_two hqp_cd2 p q z, hqp2]
    rw [h1, h2]
  have hd2_add_r : ∀ (r : Fin 3) {u1 u2 : R3 → ℝ},
      ContDiff ℝ (2 : ℕ∞) u1 → ContDiff ℝ (2 : ℕ∞) u2 →
      ∀ z : R3, dR3 r (dR3 r (fun y => u1 y + u2 y)) z =
        dR3 r (dR3 r u1) z + dR3 r (dR3 r u2) z := fun r {u1 u2} hu1 hu2 z => by
    have h1 : dR3 r (fun y => u1 y + u2 y) = fun y => dR3 r u1 y + dR3 r u2 y :=
      funext fun y => dR3_add_apply (hu1.differentiable (by norm_num))
        (hu2.differentiable (by norm_num)) r y
    rw [h1]
    exact dR3_add_apply
      ((contDiff_nat_dR3 (m := 1) r (hu1 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable
        one_ne_zero)
      ((contDiff_nat_dR3 (m := 1) r (hu2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable
        one_ne_zero) r z
  have htr0 : ∀ z : R3, traceAniso3D (airyTTAniso3D f) z = 0 := fun z => by
    unfold traceAniso3D
    rw [Fin.sum_univ_three]
    change (dR3 1 (dR3 1 g02) z - dR3 2 (dR3 2 g01) z) + (dR3 0 (dR3 0 g02) z - 0) +
        (0 - dR3 0 (dR3 0 g01) z) = 0
    have e1 := hd2_add_r 1 ((hd_rr 0).of_le (by norm_num)) ((hd_rr 2).of_le (by norm_num)) z
    have e2 := hd2_add_r 2 ((hd_rr 0).of_le (by norm_num)) ((hd_rr 1).of_le (by norm_num)) z
    have e3 := hd2_add_r 0 ((hd_rr 0).of_le (by norm_num)) ((hd_rr 2).of_le (by norm_num)) z
    have e4 := hd2_add_r 0 ((hd_rr 0).of_le (by norm_num)) ((hd_rr 1).of_le (by norm_num)) z
    dsimp only [g02, g01]
    unfold horizLap3D
    rw [e1, e2, e3, e4, hcomm_pair 1 0 z, hcomm_pair 1 2 z, hcomm_pair 2 0 z]
    ring
  have hdiv0 : ∀ (z : R3) (j : Fin 3), divAniso3D (airyTTAniso3D f) z j = 0 := fun z j => by
    have hsub : divAniso3D (airyTTAniso3D f) z j =
        divAniso3D (airy01Aniso3D g02) z j - divAniso3D (airy02Aniso3D g01) z j := by
      unfold divAniso3D airyTTAniso3D
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact dR3_sub_apply ((hA01_cd1 j k).differentiable one_ne_zero)
        ((hA02_cd1 j k).differentiable one_ne_zero) k z
    rw [hsub, divAniso3D_airy01Aniso3D hg02_cd3 z j, divAniso3D_airy02Aniso3D hg01_cd3 z j,
      sub_self]
  refine ⟨htr0, hdiv0, fun κ z j => ?_⟩
  have htr_fn : traceAniso3D (airyTTAniso3D f) = fun _ => 0 := funext htr0
  rw [hdiv0 z j, htr_fn]
  unfold dR3; simp

/-- **Non-Vacuous `C^∞_c(B(0, R_0))` Transverse-Traceless (`div h = 0 ∧ tr h = 0`) Full-Shear
Symmetric 2-Tensor Witness Satisfying `IsKappaHarmonicGauge3D κ` for Every `κ ∈ ℝ`:**
For every core radius `0 < R_0`, domain radius `3 * R_0 ≤ R_Ω`, and near-flat threshold
`0 < ε ≤ 1 / 4`, there exist a smooth `C^∞_c(B(0, R_0))` symmetric `3 × 3` tensor perturbation
`h_wit : AnisoMatR 3` and constants `L_h, M_SV0, M_SV1 ≥ 0` satisfying **all** hypotheses of
`kappa_harmonic_full_anisotropic_disjoint_patch_log_stability_3D` and
`deDonder_harmonic_full_anisotropic_disjoint_patch_log_stability_3D` simultaneously for **every**
`κ ∈ ℝ`, with strictly non-zero diagonal entry (`∃ z, h_wit z 2 2 ≠ 0`) AND strictly non-zero
off-diagonal shear entry (`∃ z, h_wit z 0 2 ≠ 0`)! -/
theorem concrete_transverse_traceless_full_shear_witness_3D
    {R_0 R_Ω ε : ℝ} (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    (hε_pos : 0 < ε) (_hε_le : ε ≤ 1 / 4) :
    ∃ (h_wit : AnisoMatR 3) (L_h M_SV0 M_SV1 : ℝ),
      0 ≤ L_h ∧ (R_Ω * L_h) * ε ≤ 1 / 2 ∧
      0 ≤ M_SV0 ∧ 0 ≤ M_SV1 ∧
      (∀ (m : ℕ) (i j : Fin 3), ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => h_wit z i j)) ∧
      (∀ z : R3, (h_wit z).IsSymm) ∧
      (∀ z : R3, R_0 < ‖z‖ → h_wit z = 0) ∧
      (∀ z : R3, traceAniso3D h_wit z = 0) ∧
      (∀ κ : ℝ, IsKappaHarmonicGauge3D κ h_wit) ∧
      (∃ z : R3, h_wit z 2 2 ≠ 0) ∧
      (∃ z : R3, h_wit z 0 2 ≠ 0) ∧
      (∀ (z u₁ u₂ : R3),
        |dotProduct u₁.ofLp ((h_wit z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖) ∧
      (∀ (θ z w : R3), ‖θ‖ = 1 →
        |fderiv ℝ (rayDirQuad θ h_wit) z w| ≤ (L_h * ε) * ‖w‖) ∧
      (∀ (z : R3) (i j : Fin 3), |saintVenantSol3D h_wit z i j| ≤ M_SV0) ∧
      (∀ (z : R3) (i j k : Fin 3),
        |dR3 k (fun y => saintVenantSol3D h_wit y i j) z| ≤ M_SV1) := by
  obtain ⟨_, c_wit, _, _, _, _, _, _,
      _, _, _, _, _, _, _,
      hcb_cd, hcb_supp, hc0_ne, _, _, _, _, _, _, _⟩ :=
    concrete_tilted_tti_full_shear_witness_3D hR0_pos hR0_core hε_pos _hε_le
  have hc_supp : ∀ z : R3, R_0 < ‖z‖ → c_wit z = 0 := fun z hz => (hcb_supp z hz).1
  let h0 : AnisoMatR 3 := airyTTAniso3D c_wit
  have hh0_cd : ∀ (m : ℕ) (i j : Fin 3), ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => h0 z i j) :=
    fun m i j => by
      have hg02 : ContDiff ℝ (((m + 2 : ℕ) : ℕ∞))
          (fun y => dR3 0 (dR3 0 c_wit) y + dR3 2 (dR3 2 c_wit) y) :=
        (contDiff_nat_dR3 (m := m + 2) 0
          (contDiff_nat_dR3 (m := m + 3) 0 (hcb_cd (m + 4)).1)).add
        (contDiff_nat_dR3 (m := m + 2) 2
          (contDiff_nat_dR3 (m := m + 3) 2 (hcb_cd (m + 4)).1))
      have hg01 : ContDiff ℝ (((m + 2 : ℕ) : ℕ∞)) (horizLap3D c_wit) :=
        contDiff_horizLap3D (m := m + 2) (hcb_cd (m + 4)).1
      have h1 : ContDiff ℝ ((m : ℕ) : ℕ∞)
          (fun z => airy01Aniso3D (fun y => dR3 0 (dR3 0 c_wit) y + dR3 2 (dR3 2 c_wit) y) z i j) :=
        by
          fin_cases i <;> fin_cases j <;> simp only [airy01Aniso3D]
          · exact contDiff_nat_dR3 (m := m) 1 (contDiff_nat_dR3 (m := m + 1) 1 hg02)
          · exact (contDiff_nat_dR3 (m := m) 0 (contDiff_nat_dR3 (m := m + 1) 1 hg02)).neg
          · exact contDiff_const
          · exact (contDiff_nat_dR3 (m := m) 0 (contDiff_nat_dR3 (m := m + 1) 1 hg02)).neg
          · exact contDiff_nat_dR3 (m := m) 0 (contDiff_nat_dR3 (m := m + 1) 0 hg02)
          · exact contDiff_const
          · exact contDiff_const
          · exact contDiff_const
          · exact contDiff_const
      have h2 : ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => airy02Aniso3D (horizLap3D c_wit) z i j) := by
        fin_cases i <;> fin_cases j <;> simp only [airy02Aniso3D]
        · exact contDiff_nat_dR3 (m := m) 2 (contDiff_nat_dR3 (m := m + 1) 2 hg01)
        · exact contDiff_const
        · exact (contDiff_nat_dR3 (m := m) 0 (contDiff_nat_dR3 (m := m + 1) 2 hg01)).neg
        · exact contDiff_const
        · exact contDiff_const
        · exact contDiff_const
        · exact (contDiff_nat_dR3 (m := m) 0 (contDiff_nat_dR3 (m := m + 1) 2 hg01)).neg
        · exact contDiff_const
        · exact contDiff_nat_dR3 (m := m) 0 (contDiff_nat_dR3 (m := m + 1) 0 hg01)
      exact h1.sub h2
  have hh0_supp : ∀ z : R3, R_0 < ‖z‖ → h0 z = 0 := fun z hz => by
    have hs02 : ∀ y : R3, R_0 < ‖y‖ → dR3 0 (dR3 0 c_wit) y + dR3 2 (dR3 2 c_wit) y = 0 :=
      fun y hy => by
        rw [dR3_eq_zero_of_outside (fun _ hw => dR3_eq_zero_of_outside hc_supp 0 hw) 0 hy,
          dR3_eq_zero_of_outside (fun _ hw => dR3_eq_zero_of_outside hc_supp 2 hw) 2 hy, add_zero]
    have hs01 : ∀ y : R3, R_0 < ‖y‖ → horizLap3D c_wit y = 0 :=
      fun _ hy => horizLap3D_eq_zero_of_outside hc_supp hy
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [h0, airyTTAniso3D, Matrix.sub_apply,
      airy01Aniso3D, airy02Aniso3D, Matrix.zero_apply]
    · rw [dR3_eq_zero_of_outside (fun _ hw => dR3_eq_zero_of_outside hs02 1 hw) 1 hz,
        dR3_eq_zero_of_outside (fun _ hw => dR3_eq_zero_of_outside hs01 2 hw) 2 hz, sub_self]
    · rw [dR3_eq_zero_of_outside (fun _ hw => dR3_eq_zero_of_outside hs02 1 hw) 0 hz]; ring
    · rw [dR3_eq_zero_of_outside (fun _ hw => dR3_eq_zero_of_outside hs01 2 hw) 0 hz]; ring
    · rw [dR3_eq_zero_of_outside (fun _ hw => dR3_eq_zero_of_outside hs02 1 hw) 0 hz]; ring
    · rw [dR3_eq_zero_of_outside (fun _ hw => dR3_eq_zero_of_outside hs02 0 hw) 0 hz, sub_zero]
    · ring
    · rw [dR3_eq_zero_of_outside (fun _ hw => dR3_eq_zero_of_outside hs01 2 hw) 0 hz]; ring
    · ring
    · rw [dR3_eq_zero_of_outside (fun _ hw => dR3_eq_zero_of_outside hs01 0 hw) 0 hz, sub_zero]
  -- Non-vanishing of diagonal entry (2, 2) and off-diagonal shear entry (0, 2):
  have hH_not_zero : ¬(∀ z : R3, horizLap3D c_wit z = 0) := fun hH0 => by
    have hHH0 : ∀ z : R3, horizLap3D (horizLap3D c_wit) z = 0 := fun z => by
      have hfn : horizLap3D c_wit = fun _ => 0 := funext hH0
      rw [hfn]; unfold horizLap3D dR3; simp
    have hb := horiz_biharmonic_coercivity_L2_3D hR0_pos (hcb_cd 5).1 hc_supp
    simp_rw [hHH0, zero_pow two_ne_zero, integral_zero, mul_zero] at hb
    have hint0 : ∫ z : R3, (c_wit z) ^ 2 = 0 :=
      le_antisymm hb (integral_nonneg fun _ => sq_nonneg _)
    have hcs : HasCompactSupport (fun z : R3 => (c_wit z) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          exact hz (by simp [hc_supp z (not_le.mp hgt)])
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _)
      ((((hcb_cd 0).1.continuous).pow 2).integrable_of_hasCompactSupport hcs)).mp hint0
    have hpt := (((hcb_cd 0).1.continuous).pow 2).ae_eq_iff_eq volume continuous_const |>.mp hae
    exact hc0_ne (sq_eq_zero_iff.mp (congrFun hpt 0))
  have hh0_22_ne : ∃ z : R3, h0 z 2 2 ≠ 0 := by
    by_contra hall0
    apply hH_not_zero
    have hd00_0 : ∀ z : R3, dR3 0 (dR3 0 (horizLap3D c_wit)) z = 0 := fun z => by
      have hz0 : h0 z 2 2 = 0 := Classical.not_not.mp fun hne => hall0 ⟨z, hne⟩
      change 0 - dR3 0 (dR3 0 (horizLap3D c_wit)) z = 0 at hz0
      linarith
    have hH_cd2 : ContDiff ℝ (2 : ℕ∞) (horizLap3D c_wit) :=
      contDiff_horizLap3D (m := 2) (hcb_cd 4).1
    have hH_supp : ∀ z : R3, R_0 < ‖z‖ → horizLap3D c_wit z = 0 :=
      fun _ hz => horizLap3D_eq_zero_of_outside hc_supp hz
    have hp1 := poincare_axis_L2_3D hR0_pos 0
      (contDiff_nat_dR3 (m := 1) 0 hH_cd2) (fun _ hz => dR3_eq_zero_of_outside hH_supp 0 hz)
    simp_rw [hd00_0, zero_pow two_ne_zero, integral_zero, mul_zero] at hp1
    have hp2 := (poincare_axis_L2_3D hR0_pos 0 (hH_cd2.of_le (by norm_num)) hH_supp).trans
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hp1)
    have hint0 : ∫ z : R3, (horizLap3D c_wit z) ^ 2 = 0 :=
      le_antisymm hp2 (integral_nonneg fun _ => sq_nonneg _)
    have hcs : HasCompactSupport (fun z : R3 => (horizLap3D c_wit z) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          exact hz (by simp [hH_supp z (not_le.mp hgt)])
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _)
      (((hH_cd2.continuous).pow 2).integrable_of_hasCompactSupport hcs)).mp hint0
    have hpt := ((hH_cd2.continuous).pow 2).ae_eq_iff_eq volume continuous_const |>.mp hae
    exact fun z => sq_eq_zero_iff.mp (congrFun hpt z)
  have hh0_02_ne : ∃ z : R3, h0 z 0 2 ≠ 0 := by
    by_contra hall0
    apply hH_not_zero
    have hd02_0 : ∀ z : R3, dR3 0 (dR3 2 (horizLap3D c_wit)) z = 0 := fun z => by
      have hz0 : h0 z 0 2 = 0 := Classical.not_not.mp fun hne => hall0 ⟨z, hne⟩
      change 0 - (-dR3 0 (dR3 2 (horizLap3D c_wit)) z) = 0 at hz0
      linarith
    have hH_cd2 : ContDiff ℝ (2 : ℕ∞) (horizLap3D c_wit) :=
      contDiff_horizLap3D (m := 2) (hcb_cd 4).1
    have hH_supp : ∀ z : R3, R_0 < ‖z‖ → horizLap3D c_wit z = 0 :=
      fun _ hz => horizLap3D_eq_zero_of_outside hc_supp hz
    have hp1 := poincare_axis_L2_3D hR0_pos 0
      (contDiff_nat_dR3 (m := 1) 2 hH_cd2) (fun _ hz => dR3_eq_zero_of_outside hH_supp 2 hz)
    simp_rw [hd02_0, zero_pow two_ne_zero, integral_zero, mul_zero] at hp1
    have hp2 := (poincare_axis_L2_3D hR0_pos 2 (hH_cd2.of_le (by norm_num)) hH_supp).trans
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hp1)
    have hint0 : ∫ z : R3, (horizLap3D c_wit z) ^ 2 = 0 :=
      le_antisymm hp2 (integral_nonneg fun _ => sq_nonneg _)
    have hcs : HasCompactSupport (fun z : R3 => (horizLap3D c_wit z) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          exact hz (by simp [hH_supp z (not_le.mp hgt)])
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _)
      (((hH_cd2.continuous).pow 2).integrable_of_hasCompactSupport hcs)).mp hint0
    have hpt := ((hH_cd2.continuous).pow 2).ae_eq_iff_eq volume continuous_const |>.mp hae
    exact fun z => sq_eq_zero_iff.mp (congrFun hpt z)
  -- Uniform global bounds on h0, fderiv(h0), saintVenantSol3D(h0), and dR3(saintVenantSol3D h0):
  have hex_glob : ∀ {G : R3 → ℝ}, Continuous G → (∀ z : R3, R_0 < ‖z‖ → G z = 0) →
      ∃ M : ℝ, 0 < M ∧ ∀ z : R3, G z ≤ M := fun {G} hGc hGs => by
    obtain ⟨m, hm⟩ := (isCompact_closedBall (0 : R3) R_0).exists_bound_of_continuousOn
      hGc.continuousOn
    refine ⟨max m 0 + 1, by positivity, fun z => ?_⟩
    by_cases hz : ‖z‖ ≤ R_0
    · have h1 := hm z (by rwa [Metric.mem_closedBall, dist_zero_right])
      rw [Real.norm_eq_abs] at h1
      exact (le_abs_self (G z)).trans (by linarith [le_max_left m 0])
    · rw [hGs z (not_le.mp hz)]; positivity
  obtain ⟨M0, hM0_pos, hM0⟩ := hex_glob
    (G := fun z => ∑ i : Fin 3, ∑ j : Fin 3, |h0 z i j|)
    (continuous_finsetSum3D Finset.univ fun i _ =>
      continuous_finsetSum3D Finset.univ fun j _ => (hh0_cd 0 i j).continuous.abs)
    (fun z hz => by simp [hh0_supp z hz])
  obtain ⟨M1, hM1_pos, hM1⟩ := hex_glob
    (G := fun z => ∑ i : Fin 3, ∑ j : Fin 3, ‖fderiv ℝ (fun y => h0 y i j) z‖)
    (continuous_finsetSum3D Finset.univ fun i _ =>
      continuous_finsetSum3D Finset.univ fun j _ =>
        ((hh0_cd 1 i j).continuous_fderiv one_ne_zero).norm)
    (fun z hz => by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      let Uo : Set R3 := {w : R3 | R_0 < ‖w‖}
      have hUo : IsOpen Uo := isOpen_lt continuous_const continuous_norm
      have hev : (fun y => h0 y i j) =ᶠ[𝓝 z] (fun _ : R3 => (0 : ℝ)) :=
        Filter.eventually_of_mem (hUo.mem_nhds hz) fun w hw => by
          change (h0 w) i j = 0; rw [hh0_supp w hw]; rfl
      rw [hev.fderiv_eq]; simp)
  have hSV0_cd1 : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => saintVenantSol3D h0 z i j) :=
    fun i j => contDiff_saintVenantSol3D (m := 1) (fun r s => hh0_cd 5 r s) i j
  have hSV0_supp : ∀ (i j : Fin 3) (z : R3), R_0 < ‖z‖ → saintVenantSol3D h0 z i j = 0 :=
    fun i j z hz => by
      have hs := saintVenantSol3D_eq_zero_of_outside hh0_supp hz
      change (saintVenantSol3D h0 z) i j = 0; rw [hs]; rfl
  obtain ⟨B_SV0, hBSV0_pos, hBSV0⟩ := hex_glob
    (G := fun z => ∑ i : Fin 3, ∑ j : Fin 3, |saintVenantSol3D h0 z i j|)
    (continuous_finsetSum3D Finset.univ fun i _ =>
      continuous_finsetSum3D Finset.univ fun j _ => (hSV0_cd1 i j).continuous.abs)
    (fun z hz => Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      rw [hSV0_supp i j z hz, abs_zero])
  obtain ⟨B_SV1, hBSV1_pos, hBSV1⟩ := hex_glob
    (G := fun z => ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      |dR3 k (fun y => saintVenantSol3D h0 y i j) z|)
    (continuous_finsetSum3D Finset.univ fun i _ =>
      continuous_finsetSum3D Finset.univ fun j _ =>
        continuous_finsetSum3D Finset.univ fun k _ =>
          (contDiff_nat_dR3 (m := 0) k (hSV0_cd1 i j)).continuous.abs)
    (fun z hz => Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun k _ => by
        rw [dR3_eq_zero_of_outside (hSV0_supp i j) k hz, abs_zero])
  -- Rescale h_wit := τ * h0 with τ := ε / (2 * (M0 + R_Ω * M1 + 1)) > 0:
  have hRΩ_pos : 0 < R_Ω := by linarith
  let D_den : ℝ := M0 + R_Ω * M1 + 1
  have hD_pos : 0 < D_den := by dsimp only [D_den]; positivity
  let τ : ℝ := ε / (2 * D_den)
  have hτ_pos : 0 < τ := div_pos hε_pos (by positivity)
  let h_wit : AnisoMatR 3 := airyTTAniso3D (fun z => τ * c_wit z)
  have hlin_01 : ∀ (g : R3 → ℝ) (z : R3) (i j : Fin 3),
      Differentiable ℝ g → Differentiable ℝ (dR3 0 g) → Differentiable ℝ (dR3 1 g) →
      airy01Aniso3D (fun y => τ * g y) z i j = τ * airy01Aniso3D g z i j :=
    fun g z i j hg hd0g hd1g => by
      have hc0 : dR3 0 (fun y => τ * g y) = fun y => τ * dR3 0 g y :=
        funext fun y => dR3_const_mul_apply τ hg 0 y
      have hc1 : dR3 1 (fun y => τ * g y) = fun y => τ * dR3 1 g y :=
        funext fun y => dR3_const_mul_apply τ hg 1 y
      fin_cases i <;> fin_cases j <;> simp only [airy01Aniso3D]
      · rw [hc1, dR3_const_mul_apply τ hd1g 1 z]
      · rw [hc1, dR3_const_mul_apply τ hd1g 0 z]; ring
      · ring
      · rw [hc1, dR3_const_mul_apply τ hd1g 0 z]; ring
      · rw [hc0, dR3_const_mul_apply τ hd0g 0 z]
      · ring
      · ring
      · ring
      · ring
  have hlin_02 : ∀ (g : R3 → ℝ) (z : R3) (i j : Fin 3),
      Differentiable ℝ g → Differentiable ℝ (dR3 0 g) → Differentiable ℝ (dR3 2 g) →
      airy02Aniso3D (fun y => τ * g y) z i j = τ * airy02Aniso3D g z i j :=
    fun g z i j hg hd0g hd2g => by
      have hc0 : dR3 0 (fun y => τ * g y) = fun y => τ * dR3 0 g y :=
        funext fun y => dR3_const_mul_apply τ hg 0 y
      have hc2 : dR3 2 (fun y => τ * g y) = fun y => τ * dR3 2 g y :=
        funext fun y => dR3_const_mul_apply τ hg 2 y
      fin_cases i <;> fin_cases j <;> simp only [airy02Aniso3D]
      · rw [hc2, dR3_const_mul_apply τ hd2g 2 z]
      · ring
      · rw [hc2, dR3_const_mul_apply τ hd2g 0 z]; ring
      · ring
      · ring
      · ring
      · rw [hc2, dR3_const_mul_apply τ hd2g 0 z]; ring
      · ring
      · rw [hc0, dR3_const_mul_apply τ hd0g 0 z]
  have hhw_scale : ∀ (z : R3) (i j : Fin 3), h_wit z i j = τ * h0 z i j := fun z i j => by
    have hd_r : ∀ r : Fin 3, dR3 r (dR3 r (fun y => τ * c_wit y)) =
        fun y => τ * dR3 r (dR3 r c_wit) y := fun r =>
      funext fun y => by
        have h1 : dR3 r (fun u => τ * c_wit u) = fun u => τ * dR3 r c_wit u :=
          funext fun u => dR3_const_mul_apply τ ((hcb_cd 1).1.differentiable one_ne_zero) r u
        rw [h1]
        exact dR3_const_mul_apply τ
          ((contDiff_nat_dR3 (m := 1) r (hcb_cd 2).1).differentiable one_ne_zero) r y
    have hg02_s : (fun y => dR3 0 (dR3 0 (fun u => τ * c_wit u)) y +
          dR3 2 (dR3 2 (fun u => τ * c_wit u)) y) =
        fun y => τ * (dR3 0 (dR3 0 c_wit) y + dR3 2 (dR3 2 c_wit) y) :=
      funext fun y => by rw [hd_r 0, hd_r 2]; ring
    have hg01_s : horizLap3D (fun u => τ * c_wit u) = fun y => τ * horizLap3D c_wit y :=
      funext fun y => by unfold horizLap3D; rw [hd_r 0, hd_r 1]; ring
    have hg02_cd2 : ContDiff ℝ (2 : ℕ∞) (fun y => dR3 0 (dR3 0 c_wit) y + dR3 2 (dR3 2 c_wit) y) :=
      (contDiff_nat_dR3 (m := 2) 0 (contDiff_nat_dR3 (m := 3) 0 (hcb_cd 4).1)).add
      (contDiff_nat_dR3 (m := 2) 2 (contDiff_nat_dR3 (m := 3) 2 (hcb_cd 4).1))
    have hg01_cd2 : ContDiff ℝ (2 : ℕ∞) (horizLap3D c_wit) :=
      contDiff_horizLap3D (m := 2) (hcb_cd 4).1
    change airy01Aniso3D _ z i j - airy02Aniso3D _ z i j = _
    rw [hg02_s, hg01_s,
      hlin_01 _ z i j (hg02_cd2.differentiable (by norm_num))
        ((contDiff_nat_dR3 (m := 1) 0 hg02_cd2).differentiable one_ne_zero)
        ((contDiff_nat_dR3 (m := 1) 1 hg02_cd2).differentiable one_ne_zero),
      hlin_02 _ z i j (hg01_cd2.differentiable (by norm_num))
        ((contDiff_nat_dR3 (m := 1) 0 hg01_cd2).differentiable one_ne_zero)
        ((contDiff_nat_dR3 (m := 1) 2 hg01_cd2).differentiable one_ne_zero)]
    change τ * airy01Aniso3D _ z i j - τ * airy02Aniso3D _ z i j =
      τ * (airy01Aniso3D _ z i j - airy02Aniso3D _ z i j)
    ring
  -- Check saintVenantSol3D(h_wit) = τ * saintVenantSol3D(h0):
  have hSV_scale : ∀ (z : R3) (i j : Fin 3),
      saintVenantSol3D h_wit z i j = τ * saintVenantSol3D h0 z i j := fun z i j => by
    rw [saintVenantSol3D_eq_sum_fourth_partials (fun r s => hh0_cd 4 r s) z i j,
      saintVenantSol3D_eq_sum_fourth_partials
        (fun r s => by
          have hfn : (fun w => h_wit w r s) = fun w => τ * h0 w r s :=
            funext fun w => hhw_scale w r s
          rw [hfn]; exact contDiff_const.mul (hh0_cd 4 r s)) z i j]
    have hd4_s : ∀ (a₁ a₂ a₃ a₄ r s : Fin 3) (y : R3),
        dR3 a₁ (dR3 a₂ (dR3 a₃ (dR3 a₄ (fun w => h_wit w r s)))) y =
          τ * dR3 a₁ (dR3 a₂ (dR3 a₃ (dR3 a₄ (fun w => h0 w r s)))) y :=
      fun a₁ a₂ a₃ a₄ r s y => by
        have hfn : (fun w => h_wit w r s) = fun w => τ * h0 w r s :=
          funext fun w => hhw_scale w r s
        have hc4 := hh0_cd 4 r s
        have s4 : dR3 a₄ (fun w => τ * h0 w r s) = fun w => τ * dR3 a₄ (fun u => h0 u r s) w :=
          funext fun w => dR3_const_mul_apply τ (hc4.differentiable (by norm_num)) a₄ w
        have hc3 := contDiff_nat_dR3 (m := 3) a₄ hc4
        have s3 : dR3 a₃ (fun w => τ * dR3 a₄ (fun u => h0 u r s) w) =
            fun w => τ * dR3 a₃ (dR3 a₄ (fun u => h0 u r s)) w :=
          funext fun w => dR3_const_mul_apply τ (hc3.differentiable (by norm_num)) a₃ w
        have hc2 := contDiff_nat_dR3 (m := 2) a₃ hc3
        have s2 : dR3 a₂ (fun w => τ * dR3 a₃ (dR3 a₄ (fun u => h0 u r s)) w) =
            fun w => τ * dR3 a₂ (dR3 a₃ (dR3 a₄ (fun u => h0 u r s))) w :=
          funext fun w => dR3_const_mul_apply τ (hc2.differentiable (by norm_num)) a₂ w
        have hc1 := contDiff_nat_dR3 (m := 1) a₂ hc2
        rw [hfn, s4, s3, s2]
        exact dR3_const_mul_apply τ (hc1.differentiable one_ne_zero) a₁ y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [hd4_s k₁ k₁ k₂ k₂ i j z, hd4_s i k₁ k₁ k₂ j k₂ z,
      hd4_s j k₁ k₁ k₂ i k₂ z, hd4_s i j k₁ k₂ k₁ k₂ z]
    ring
  have hTT := airyTTAniso3D_transverse_traceless_and_kappaGauge
    (contDiff_const.mul (hcb_cd 5).1 : ContDiff ℝ (5 : ℕ∞) (fun z => τ * c_wit z))
  let L_h : ℝ := M1 / (2 * D_den)
  have hLh_nn : 0 ≤ L_h := by dsimp only [L_h]; positivity
  have hMw_le : (R_Ω * L_h) * ε ≤ 1 / 2 := by
    have h1 : R_Ω * M1 ≤ D_den := by dsimp only [D_den]; linarith [hM0_pos]
    have h2 : R_Ω * L_h ≤ 1 / 2 := by
      dsimp only [L_h]
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    calc (R_Ω * L_h) * ε
        ≤ (1 / 2) * (1 / 4) := mul_le_mul h2 _hε_le hε_pos.le (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  refine ⟨h_wit, L_h, τ * B_SV0, τ * B_SV1,
    hLh_nn, hMw_le, by positivity, by positivity,
    fun m i j => by
      have hfn : (fun z => h_wit z i j) = fun z => τ * h0 z i j :=
        funext fun z => hhw_scale z i j
      rw [hfn]; exact contDiff_const.mul (hh0_cd m i j),
    airyTTAniso3D_isSymm _,
    fun z hz => by ext i j; rw [hhw_scale z i j, show h0 z i j = 0 by rw [hh0_supp z hz]; rfl,
      mul_zero, Matrix.zero_apply],
    hTT.1, hTT.2.2,
    let ⟨z22, hz22⟩ := hh0_22_ne
    ⟨z22, by rw [hhw_scale z22 2 2]; exact mul_ne_zero hτ_pos.ne' hz22⟩,
    let ⟨z02, hz02⟩ := hh0_02_ne
    ⟨z02, by rw [hhw_scale z02 0 2]; exact mul_ne_zero hτ_pos.ne' hz02⟩,
    fun z u₁ u₂ => ?_,
    fun θ z w hθ => ?_,
    fun z i j => ?_,
    fun z i j k => ?_⟩
  · -- Operator bound |⟨u₁, h_wit(z) u₂⟩| ≤ ε * ‖u₁‖ * ‖u₂‖:
    have hexp : dotProduct u₁.ofLp ((h_wit z).mulVec u₂.ofLp) =
        τ * ∑ i : Fin 3, ∑ j : Fin 3, u₁ i * h0 z i j * u₂ j := by
      dsimp only [dotProduct, Matrix.mulVec]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hhw_scale z i j]; ring
    rw [hexp, abs_mul, abs_of_pos hτ_pos]
    have hsum_le : |∑ i : Fin 3, ∑ j : Fin 3, u₁ i * h0 z i j * u₂ j| ≤
        (∑ i : Fin 3, ∑ j : Fin 3, |h0 z i j|) * (‖u₁‖ * ‖u₂‖) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_mul, mul_comm |u₁ i| |h0 z i j|, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (abs_apply_le_norm_R3 u₁ i) (abs_apply_le_norm_R3 u₂ j)
          (abs_nonneg _) (norm_nonneg u₁)) (abs_nonneg _)
    have hτM0 : τ * M0 ≤ ε := by
      dsimp only [τ]
      have hle : M0 ≤ 2 * D_den := by
        have hRM_nn : 0 ≤ R_Ω * M1 := mul_nonneg hRΩ_pos.le hM1_pos.le
        dsimp only [D_den]; linarith [hM0_pos, hRM_nn]
      calc (ε / (2 * D_den)) * M0
          ≤ (ε / (2 * D_den)) * (2 * D_den) :=
            mul_le_mul_of_nonneg_left hle hτ_pos.le
        _ = ε := div_mul_cancel₀ ε (by positivity)
    calc τ * |∑ i : Fin 3, ∑ j : Fin 3, u₁ i * h0 z i j * u₂ j|
        ≤ τ * ((∑ i : Fin 3, ∑ j : Fin 3, |h0 z i j|) * (‖u₁‖ * ‖u₂‖)) :=
          mul_le_mul_of_nonneg_left hsum_le hτ_pos.le
      _ ≤ τ * (M0 * (‖u₁‖ * ‖u₂‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hM0 z) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
            hτ_pos.le
      _ = (τ * M0) * (‖u₁‖ * ‖u₂‖) := by ring
      _ ≤ ε * (‖u₁‖ * ‖u₂‖) :=
          mul_le_mul_of_nonneg_right hτM0 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ε * ‖u₁‖ * ‖u₂‖ := by ring
  · -- Directional derivative bound |fderiv (rayDirQuad θ h_wit) z w| ≤ (L_h * ε) * ‖w‖:
    have hq_eq : rayDirQuad θ h_wit =
        fun y => τ * ∑ i : Fin 3, ∑ j : Fin 3, (θ i * θ j) * h0 y i j :=
      funext fun y => by
        dsimp only [rayDirQuad, dotProduct, Matrix.mulVec]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hhw_scale y i j]; ring
    let S_θ : R3 → ℝ := fun y => ∑ i : Fin 3, ∑ j : Fin 3, (θ i * θ j) * h0 y i j
    have hS_diff : DifferentiableAt ℝ S_θ z :=
      DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
        (((hh0_cd 1 i j).differentiable one_ne_zero) z).const_mul (θ i * θ j)
    have hfd_S : |fderiv ℝ S_θ z w| ≤ M1 * ‖w‖ := by
      have h1 : fderiv ℝ S_θ z w =
          ∑ i : Fin 3, ∑ j : Fin 3, (θ i * θ j) * fderiv ℝ (fun y => h0 y i j) z w := by
        dsimp only [S_θ]
        rw [fderiv_fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
          (((hh0_cd 1 i j).differentiable one_ne_zero) z).const_mul (θ i * θ j)]
        simp only [sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [fderiv_fun_sum fun j _ =>
          (((hh0_cd 1 i j).differentiable one_ne_zero) z).const_mul (θ i * θ j)]
        simp only [sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [fderiv_const_mul (((hh0_cd 1 i j).differentiable one_ne_zero) z),
          smul_apply, smul_eq_mul]
      rw [h1]
      have hθ_bd : ∀ i j : Fin 3, |θ i * θ j| ≤ 1 := fun i j => by
        rw [abs_mul]
        have hi : |θ i| ≤ 1 := (abs_apply_le_norm_R3 θ i).trans_eq hθ
        have hj : |θ j| ≤ 1 := (abs_apply_le_norm_R3 θ j).trans_eq hθ
        calc |θ i| * |θ j| ≤ 1 * 1 := mul_le_mul hi hj (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      calc |∑ i : Fin 3, ∑ j : Fin 3, (θ i * θ j) * fderiv ℝ (fun y => h0 y i j) z w|
          ≤ ∑ i : Fin 3, ∑ j : Fin 3, |(θ i * θ j) * fderiv ℝ (fun y => h0 y i j) z w| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, (‖fderiv ℝ (fun y => h0 y i j) z‖ * ‖w‖) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              rw [abs_mul, ← Real.norm_eq_abs (fderiv ℝ (fun y => h0 y i j) z w)]
              calc |θ i * θ j| * ‖fderiv ℝ (fun y => h0 y i j) z w‖
                  ≤ 1 * (‖fderiv ℝ (fun y => h0 y i j) z‖ * ‖w‖) :=
                    mul_le_mul (hθ_bd i j) ((fderiv ℝ (fun y => h0 y i j) z).le_opNorm w)
                      (norm_nonneg _) zero_le_one
                _ = ‖fderiv ℝ (fun y => h0 y i j) z‖ * ‖w‖ := one_mul _
        _ = (∑ i : Fin 3, ∑ j : Fin 3, ‖fderiv ℝ (fun y => h0 y i j) z‖) * ‖w‖ := by
            simp_rw [← Finset.sum_mul]
        _ ≤ M1 * ‖w‖ := mul_le_mul_of_nonneg_right (hM1 z) (norm_nonneg w)
    change |fderiv ℝ (rayDirQuad θ h_wit) z w| ≤ _
    rw [hq_eq]
    change |fderiv ℝ (fun y => τ * S_θ y) z w| ≤ (L_h * ε) * ‖w‖
    rw [fderiv_const_mul hS_diff, smul_apply, smul_eq_mul, abs_mul, abs_of_pos hτ_pos]
    calc τ * |fderiv ℝ S_θ z w|
        ≤ τ * (M1 * ‖w‖) := mul_le_mul_of_nonneg_left hfd_S hτ_pos.le
      _ = (L_h * ε) * ‖w‖ := by dsimp only [τ, L_h]; ring
  · -- Order-0 Saint-Venant bound:
    rw [hSV_scale z i j, abs_mul, abs_of_pos hτ_pos]
    refine mul_le_mul_of_nonneg_left ?_ hτ_pos.le
    have h1 : |saintVenantSol3D h0 z i j| ≤ ∑ j' : Fin 3, |saintVenantSol3D h0 z i j'| :=
      Finset.single_le_sum (f := fun j' : Fin 3 => |saintVenantSol3D h0 z i j'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 : (∑ j' : Fin 3, |saintVenantSol3D h0 z i j'|) ≤
        ∑ i' : Fin 3, ∑ j' : Fin 3, |saintVenantSol3D h0 z i' j'| :=
      Finset.single_le_sum
        (f := fun i' : Fin 3 => ∑ j' : Fin 3, |saintVenantSol3D h0 z i' j'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    exact (h1.trans h2).trans (hBSV0 z)
  · -- Order-1 Saint-Venant bound:
    have hfn : (fun y => saintVenantSol3D h_wit y i j) =
        fun y => τ * saintVenantSol3D h0 y i j :=
      funext fun y => hSV_scale y i j
    rw [hfn, dR3_const_mul_apply τ ((hSV0_cd1 i j).differentiable one_ne_zero) k z,
      abs_mul, abs_of_pos hτ_pos]
    refine mul_le_mul_of_nonneg_left ?_ hτ_pos.le
    have h1 : |dR3 k (fun y => saintVenantSol3D h0 y i j) z| ≤
        ∑ k' : Fin 3, |dR3 k' (fun y => saintVenantSol3D h0 y i j) z| :=
      Finset.single_le_sum
        (f := fun k' : Fin 3 => |dR3 k' (fun y => saintVenantSol3D h0 y i j) z|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    have h2 : (∑ k' : Fin 3, |dR3 k' (fun y => saintVenantSol3D h0 y i j) z|) ≤
        ∑ j' : Fin 3, ∑ k' : Fin 3, |dR3 k' (fun y => saintVenantSol3D h0 y i j') z| :=
      Finset.single_le_sum
        (f := fun j' : Fin 3 => ∑ k' : Fin 3, |dR3 k' (fun y => saintVenantSol3D h0 y i j') z|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h3 : (∑ j' : Fin 3, ∑ k' : Fin 3, |dR3 k' (fun y => saintVenantSol3D h0 y i j') z|) ≤
        ∑ i' : Fin 3, ∑ j' : Fin 3, ∑ k' : Fin 3,
          |dR3 k' (fun y => saintVenantSol3D h0 y i' j') z| :=
      Finset.single_le_sum
        (f := fun i' : Fin 3 => ∑ j' : Fin 3, ∑ k' : Fin 3,
          |dR3 k' (fun y => saintVenantSol3D h0 y i' j') z|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
    exact ((h1.trans h2).trans h3).trans (hBSV1 z)

end MathlibExt.Analysis.Scattering.FullAnisotropicHarmonicGaugeBoundaryRigidity3D
