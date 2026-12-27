/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NearFlatBoundaryRigidityCalibration3D
public import MathlibExt.Analysis.Scattering.LimitedApertureRealSphereContinuationND
public import MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
public import MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann

/-!
# Disjoint-Patch (`Γ_- × Γ_+`, `Γ_- ∩ Γ_+ = ∅`) 3D Near-Flat Boundary Rigidity & Log-Stability

Rung 2 of `BDRY-RIGIDITY-3D-PARTIAL`: combines Rung 1's sub-eikonal calibration and true `riemDist`
(`sInf` over all `C¹` admissible curves) disjoint-cap reduction
(`NearFlatBoundaryRigidityCalibration3D`) with 3-angle solenoidal Fourier-slice reconstruction on
the visible equatorial belt, scale-invariant Hadamard analytic continuation into the missing cone,
and 3D `H¹` Plancherel frequency splitting to establish **end-to-end quantitative logarithmic `L²`
stability, solenoidal uniqueness, and non-vacuous Airy stress-tensor metric witnesses** from
strictly disjoint antipodal boundary patches `Γ_- × Γ_+` (`Γ_- ∩ Γ_+ = ∅`):

1. **Transverse Box Fourier-Slice Bound & 3-Angle Solenoidal Cap Reconstruction (`Section 1`):**
   - `fourier_slice_quadFormC_le_of_rayTransform2_le`: converts `‖rayTransform2 f x θ‖ ≤ δ_ray`
     (`⟪θ, x⟫ = 0`, `supp f ⊂ closedBall 0 R_0`) into `‖quadFormC (𝓕 f ξ) θ θ‖ ≤ 4 R_0² δ_ray` for
     all `ξ ⊥ θ`.
   - `solenoidal_three_angle_entry_bound_3D`: recovers EVERY matrix entry `(𝓕 f_{ij})(ξ)` of a
     Fourier-solenoidal symmetric 2-tensor from just **3** unit directions `θ_0, θ_+, θ_-` separated
     by angle `α ∈ (0, 1/2]` in `ξ^⊥`, with linear Lipschitz bound `(32 / α²) * B_Q` (zero
     logarithmic loss on the great circle `S¹_ξ`!).
   - `equatorial_belt_fourier_bound_3D`: proves that for EVERY nonzero frequency `ξ` in the visible
     equatorial belt `|⟪ξ, θ₀⟫| ≤ α ‖ξ‖` (`α = min (1/2) (η_dir / 4)`), all 3 probe directions lie
     strictly inside the open cap `‖θ - θ₀‖ < η_dir`, bounding
     `‖𝓕 f_{ij} ξ‖ ≤ (128 R_0² / α²) δ_ray`.
2. **Scale-Invariant Equatorial-to-Ball Hadamard Analytic Continuation (`Section 2`):**
   - `exists_unit_orth_vec_3D` & `equatorial_ball_subset_belt_3D`: locates a scaled frequency ball
     `closedBall (R' • e_⊥) ((α / 2) R')` (`⟪e_⊥, θ₀⟫ = 0`) entirely inside the visible belt.
   - `equatorial_hadamard_boxFourier_propagation_3D`: propagates the belt bound to **all**
     frequencies `‖ξ‖ ≤ R'` in a fixed aperture-only step count `N_α = ⌈32 / α⌉` (independent of
     `R'`!) via `hadamard_interval_expand_iter`.
3. **End-to-End Disjoint-Patch (`Γ_- × Γ_+`) Near-Flat Logarithmic `L²` Stability & Uniqueness
   (`Section 3`):**
   - `IsDivFreeAniso3D` & `fourier_solenoidal_of_divFree_3D`: proves classical spatial divergence
     `∑_j ∂_j h_{ij} = 0` implies Fourier solenoidality `∑_j (𝓕 h_{ij})(ξ) ξ_j = 0`.
   - `near_flat_disjoint_patch_boundary_rigidity_two_scale_3D`,
     `near_flat_disjoint_patch_boundary_rigidity_log_stability_3D`, and
     `disjoint_patch_solenoidal_rayTransform2_uniqueness_3D`.
4. **Non-Vacuous `C^∞_c(B(0, R_0))` Divergence-Free Airy Stress-Tensor Witness (`Section 4`):**
   - `airyStressTensor3D` & `concrete_solenoidal_metric_perturbation_witness_3D`: constructs an
     explicit smooth compactly supported symmetric divergence-free perturbation `h_wit` on
     `closedBall 0 R_0` with `h_wit 0 0 0 ≠ 0` satisfying all near-flat calibration hypotheses.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Real Matrix FourierTransform
open scoped Topology BigOperators RealInnerProductSpace ENNReal Matrix

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.LimitedApertureRealSphereContinuationND
open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann
open MathlibExt.Analysis.Scattering.NearFlatBoundaryRigidityCalibration3D

namespace MathlibExt.Analysis.Scattering.DisjointPatchBoundaryRigidityStability3D

/-! ## Section 1: Transverse Box Fourier-Slice Bound & 3-Angle Solenoidal Cap Reconstruction -/

lemma continuous_finsetSumC3D {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma abs_apply_le_norm_R3 (u : R3) (m : Fin 3) : |u m| ≤ ‖u‖ := by
  rw [← inner_e3_right u m]
  calc |⟪e3 m, u⟫| ≤ ‖e3 m‖ * ‖u‖ := abs_real_inner_le_norm _ _
    _ = ‖u‖ := by rw [e3.orthonormal.1 m, one_mul]

/-- Elementary lower bound `α / 2 ≤ Real.sin α` for `0 ≤ α ≤ 1 / 2` via `1 - t² / 2 ≤ cos t`. -/
lemma half_le_sin_of_le_half {α : ℝ} (hα_nn : 0 ≤ α) (hα_le : α ≤ 1 / 2) :
    α / 2 ≤ Real.sin α := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := Real.sin) (f' := Real.cos) (a := 0) (b := α)
    (fun t _ => Real.hasDerivAt_sin t)
    (Real.continuous_cos.intervalIntegrable (μ := volume) 0 α)
  rw [Real.sin_zero, sub_zero] at hftc
  rw [← hftc]
  have hconst : α / 2 = ∫ _t in (0 : ℝ)..α, (1 / 2 : ℝ) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hconst]
  refine intervalIntegral.integral_mono_on hα_nn
    (continuous_const.intervalIntegrable (μ := volume) 0 α)
    (Real.continuous_cos.intervalIntegrable (μ := volume) 0 α) fun t ht => ?_
  have hcos : 1 - t ^ 2 / 2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
  have ht_sq : t ^ 2 ≤ 1 / 4 := by
    calc t ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ ht.1 (ht.2.trans hα_le) 2
      _ = 1 / 4 := by norm_num
  linarith

/-- Elementary lower bound `1 / 2 ≤ Real.cos α` for `|α| ≤ 1`. -/
lemma half_le_cos_of_abs_le_one {α : ℝ} (hα : |α| ≤ 1) :
    (1 / 2 : ℝ) ≤ Real.cos α := by
  have hcos : 1 - α ^ 2 / 2 ≤ Real.cos α := Real.one_sub_sq_div_two_le_cos
  have hsq : α ^ 2 ≤ 1 := by
    rw [← sq_abs]
    calc |α| ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg α) hα 2
      _ = 1 := one_pow 2
  linarith

/-- For any continuous `SymTensor2 3` vanishing outside `closedBall 0 R_0` (`0 < R_0`) and any
orthonormal frame `c`, `y ↦ rayTransform2 f (y 0 • c 0 + y 1 • c 1) (c 2)` is continuous on
`Fin 2 → ℝ` and vanishes outside `[-R_0, R_0]²`. -/
lemma continuous_and_supp_rayTransform2_transverse {R_0 : ℝ} (hR0 : 0 < R_0)
    {f : SymTensor2 3} (hf_c : ∀ i j : Fin 3, Continuous (fun z => f z i j))
    (hsupp : ∀ z : R3, R_0 < ‖z‖ → f z = 0)
    (c : OrthonormalBasis (Fin 3) ℝ R3) :
    Continuous (fun y : Fin 2 → ℝ => rayTransform2 f (y 0 • c 0 + y 1 • c 1) (c 2)) ∧
    ∀ y : Fin 2 → ℝ, y ∉ Set.univ.pi (fun _ : Fin 2 => Set.Icc (-R_0) R_0) →
      rayTransform2 f (y 0 • c 0 + y 1 • c 1) (c 2) = 0 := by
  have hc2_norm : ‖c 2‖ = 1 := c.orthonormal.1 2
  have horth_y : ∀ y : Fin 2 → ℝ, ⟪c 2, y 0 • c 0 + y 1 • c 1⟫ = 0 := fun y => by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      c.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0),
      c.orthonormal.2 (by decide : (2 : Fin 3) ≠ 1)]
    ring
  have hfin_eq : ∀ y : Fin 2 → ℝ,
      rayTransform2 f (y 0 • c 0 + y 1 • c 1) (c 2) =
        ∫ t in Set.Icc (-R_0) R_0,
          ∑ i : Fin 3, ∑ j : Fin 3,
            f ((y 0 • c 0 + y 1 • c 1) + t • c 2) i j * (c 2 i : ℂ) * (c 2 j : ℂ) := fun y => by
    unfold rayTransform2
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Set.Icc (-R_0) R_0) fun t ht => ?_).symm
    have hgt : R_0 < |t| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at ht
      rcases ht with hlt | hgt'
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hnsq : R_0 ^ 2 < ‖(y 0 • c 0 + y 1 • c 1) + t • c 2‖ ^ 2 := by
      rw [norm_add_smul_orth_sq hc2_norm (horth_y y) t]
      have ht2 : R_0 ^ 2 < t ^ 2 := by
        have h1 := pow_lt_pow_left₀ hgt hR0.le two_ne_zero
        rwa [sq_abs] at h1
      nlinarith [sq_nonneg ‖y 0 • c 0 + y 1 • c 1‖]
    have hnorm : R_0 < ‖(y 0 • c 0 + y 1 • c 1) + t • c 2‖ := by
      nlinarith [norm_nonneg ((y 0 • c 0 + y 1 • c 1) + t • c 2), hR0, hnsq]
    simp [hsupp _ hnorm]
  constructor
  · have hfun : (fun y : Fin 2 → ℝ => rayTransform2 f (y 0 • c 0 + y 1 • c 1) (c 2)) =
        fun y => ∫ t in Set.Icc (-R_0) R_0,
          ∑ i : Fin 3, ∑ j : Fin 3,
            f ((y 0 • c 0 + y 1 • c 1) + t • c 2) i j * (c 2 i : ℂ) * (c 2 j : ℂ) :=
      funext hfin_eq
    rw [hfun]
    have hjoint : Continuous (Function.uncurry fun (y : Fin 2 → ℝ) (t : ℝ) =>
        ∑ i : Fin 3, ∑ j : Fin 3,
          f ((y 0 • c 0 + y 1 • c 1) + t • c 2) i j * (c 2 i : ℂ) * (c 2 j : ℂ)) := by
      have hpt : Continuous (fun p : (Fin 2 → ℝ) × ℝ =>
          (p.1 0 • c 0 + p.1 1 • c 1) + p.2 • c 2) :=
        (((continuous_apply 0).comp continuous_fst).smul continuous_const |>.add
          (((continuous_apply 1).comp continuous_fst).smul continuous_const)).add
          (continuous_snd.smul continuous_const)
      exact continuous_finsetSumC3D Finset.univ fun i _ =>
        continuous_finsetSumC3D Finset.univ fun j _ =>
          (((hf_c i j).comp hpt).mul continuous_const).mul continuous_const
    exact continuous_parametric_integral_of_continuous (μ := volume) hjoint isCompact_Icc
  · intro y hy
    unfold rayTransform2
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
    have hout : R_0 < |y 0| ∨ R_0 < |y 1| := by
      by_contra hle
      push Not at hle
      apply hy
      intro k _
      fin_cases k
      · exact abs_le.mp hle.1
      · exact abs_le.mp hle.2
    have hy_sq : ‖y 0 • c 0 + y 1 • c 1‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
      have hc0 : ‖c 0‖ = 1 := c.orthonormal.1 0
      have hc1 : ‖c 1‖ = 1 := c.orthonormal.1 1
      have hc10 : ⟪c 1, y 0 • c 0⟫ = 0 := by
        rw [real_inner_smul_right, c.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0), mul_zero]
      rw [norm_add_smul_orth_sq hc1 hc10 (y 1), norm_smul, Real.norm_eq_abs, hc0, mul_one, sq_abs]
    have hy_gt : R_0 ^ 2 < (y 0) ^ 2 + (y 1) ^ 2 := by
      rcases hout with h0 | h1
      · have : R_0 ^ 2 < (y 0) ^ 2 := by
          have h1 := pow_lt_pow_left₀ h0 hR0.le two_ne_zero
          rwa [sq_abs] at h1
        nlinarith [sq_nonneg (y 1)]
      · have : R_0 ^ 2 < (y 1) ^ 2 := by
          have h2 := pow_lt_pow_left₀ h1 hR0.le two_ne_zero
          rwa [sq_abs] at h2
        nlinarith [sq_nonneg (y 0)]
    have hnsq : R_0 ^ 2 < ‖(y 0 • c 0 + y 1 • c 1) + t • c 2‖ ^ 2 := by
      rw [norm_add_smul_orth_sq hc2_norm (horth_y y) t, hy_sq]
      nlinarith [sq_nonneg t]
    have hnorm : R_0 < ‖(y 0 • c 0 + y 1 • c 1) + t • c 2‖ := by
      nlinarith [norm_nonneg ((y 0 • c 0 + y 1 • c 1) + t • c 2), hR0, hnsq]
    simp [hsupp _ hnorm]

/-- **Transverse Box Fourier-Slice Bound (`‖quadFormC (𝓕 f ξ) θ θ‖ ≤ 4 R_0² δ_ray`):**
For any continuous symmetric 2-tensor `f` supported in `closedBall 0 R_0`, unit vector `θ`, and
`ξ ⊥ θ`, `‖rayTransform2 f x θ‖ ≤ δ_ray` on `θ^⊥` implies
`‖quadFormC (fun i j => 𝓕 (fun z => f z i j) ξ) θ θ‖ ≤ 4 * R_0 ^ 2 * δ_ray`! -/
theorem fourier_slice_quadFormC_le_of_rayTransform2_le {R_0 δ_ray : ℝ}
    (hR0 : 0 < R_0) (_hδ_nn : 0 ≤ δ_ray)
    {f : SymTensor2 3} (hf_c : ∀ i j : Fin 3, Continuous (fun z => f z i j))
    (hsupp : ∀ z : R3, R_0 < ‖z‖ → f z = 0)
    {θ ξ : R3} (hθ : ‖θ‖ = 1) (hξ : ⟪ξ, θ⟫ = 0)
    (hray : ∀ x : R3, ⟪θ, x⟫ = 0 → ‖rayTransform2 f x θ‖ ≤ δ_ray) :
    ‖quadFormC (fun i j => 𝓕 (fun z => f z i j) ξ) θ θ‖ ≤ 4 * R_0 ^ 2 * δ_ray := by
  have hf_int : ∀ i j : Fin 3, Integrable (fun z => f z i j) volume := fun i j => by
    have hcs : HasCompactSupport (fun z => f z i j) :=
      HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : R3) R_0) fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]
          by_contra hgt
          exact hz (by simp [hsupp z (not_le.mp hgt)])
    exact (hf_c i j).integrable_of_hasCompactSupport hcs
  have hcard : Module.finrank ℝ R3 = Fintype.card (Fin 3) := by simp
  have hs : Orthonormal ℝ (({(2 : Fin 3)} : Set (Fin 3)).domRestrict (fun _ => θ)) := by
    refine ⟨fun _ => by simpa using hθ, fun i j hij => ?_⟩
    exfalso; exact hij (Subtype.ext (i.2.trans j.2.symm))
  obtain ⟨c, hc⟩ := hs.exists_orthonormalBasis_extension_of_card_eq hcard
  have hc2 : c 2 = θ := hc 2 (Set.mem_singleton 2)
  have hslice := fourier_rayTransform2_eq_3D hf_int c (by rwa [hc2])
  have hq_eq : quadFormC (fun i j => 𝓕 (fun z => f z i j) ξ) θ θ =
      ∫ y : Fin 2 → ℝ,
        (Real.fourierChar (-⟪y 0 • c 0 + y 1 • c 1, ξ⟫) : ℂ) *
          rayTransform2 f (y 0 • c 0 + y 1 • c 1) (c 2) := by
    rw [← hc2]
    exact hslice.symm
  rw [hq_eq]
  obtain ⟨hray_c, hray_supp⟩ := continuous_and_supp_rayTransform2_transverse hR0 hf_c hsupp c
  let K : Set (Fin 2 → ℝ) := Set.univ.pi (fun _ : Fin 2 => Set.Icc (-R_0) R_0)
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hK_vol : (volume : Measure (Fin 2 → ℝ)) K = ENNReal.ofReal (4 * R_0 ^ 2) := by
    dsimp only [K]
    rw [volume_pi_pi]
    simp only [Fin.prod_univ_two, Real.volume_Icc]
    have h2 : R_0 - -R_0 = 2 * R_0 := by ring
    rw [h2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hK_fin : (volume : Measure (Fin 2 → ℝ)) K ≠ ⊤ := by
    rw [hK_vol]; exact ENNReal.ofReal_ne_top
  let G : (Fin 2 → ℝ) → ℂ := fun y =>
    (Real.fourierChar (-⟪y 0 • c 0 + y 1 • c 1, ξ⟫) : ℂ) *
      rayTransform2 f (y 0 • c 0 + y 1 • c 1) (c 2)
  have hG_cont : Continuous G := by
    have hlin_y : Continuous (fun y : Fin 2 → ℝ => ⟪y 0 • c 0 + y 1 • c 1, ξ⟫) := by
      have heq : (fun y : Fin 2 → ℝ => ⟪y 0 • c 0 + y 1 • c 1, ξ⟫) =
          fun y => ⟪ξ, y 0 • c 0 + y 1 • c 1⟫ :=
        funext fun y => real_inner_comm ξ _
      rw [heq]
      exact (innerSL ℝ ξ).continuous.comp
        (((continuous_apply 0).smul continuous_const).add
          ((continuous_apply 1).smul continuous_const))
    have hch : Continuous (fun y : Fin 2 → ℝ =>
        (Real.fourierChar (-⟪y 0 • c 0 + y 1 • c 1, ξ⟫) : ℂ)) :=
      continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_neg.comp hlin_y))
    exact hch.mul hray_c
  have hG_int_eq : (∫ y : Fin 2 → ℝ, G y) = ∫ y in K, G y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      dsimp only [G]; rw [hray_supp y hy, mul_zero]).symm
  rw [hG_int_eq]
  have horth_y : ∀ y : Fin 2 → ℝ, ⟪θ, y 0 • c 0 + y 1 • c 1⟫ = 0 := fun y => by
    rw [← hc2, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      c.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0),
      c.orthonormal.2 (by decide : (2 : Fin 3) ≠ 1)]
    ring
  calc ‖∫ y in K, G y‖
      ≤ ∫ y in K, ‖G y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _y in K, δ_ray := by
        refine setIntegral_mono_on (hG_cont.norm.continuousOn.integrableOn_compact hK_comp)
          (integrableOn_const (hs := hK_fin)) hK_meas fun y _ => ?_
        dsimp only [G]
        rw [norm_mul, Circle.norm_coe, one_mul, hc2]
        exact hray _ (horth_y y)
    _ = 4 * R_0 ^ 2 * δ_ray := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, hK_vol,
          ENNReal.toReal_ofReal (by positivity)]

/-- **3-Angle Solenoidal Entry Reconstruction Bound (Linear Lipschitz Constant `32 / α²`):**
For any symmetric `M : Matrix (Fin 3) (Fin 3) ℂ` and orthonormal basis `b` with `M (b 2) = 0`, if
`‖quadFormC M θ θ‖ ≤ B_Q` at the 3 unit vectors `b 0`, `cos α • b 0 + sin α • b 1`, and
`cos α • b 0 - sin α • b 1` (`0 < α ≤ 1 / 2`), then `‖M i j‖ ≤ (32 / α ^ 2) * B_Q`
for all `i, j`. -/
theorem solenoidal_three_angle_entry_bound_3D {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hMsym : M.IsSymm) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (hsol : ∀ i : Fin 3, ∑ j : Fin 3, M i j * (b 2 j : ℂ) = 0)
    {α B_Q : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1 / 2) (hBQ_nn : 0 ≤ B_Q)
    (hQ0 : ‖quadFormC M (b 0) (b 0)‖ ≤ B_Q)
    (hQp : ‖quadFormC M (Real.cos α • b 0 + Real.sin α • b 1)
        (Real.cos α • b 0 + Real.sin α • b 1)‖ ≤ B_Q)
    (hQm : ‖quadFormC M (Real.cos α • b 0 - Real.sin α • b 1)
        (Real.cos α • b 0 - Real.sin α • b 1)‖ ≤ B_Q)
    (i j : Fin 3) :
    ‖M i j‖ ≤ (32 / α ^ 2) * B_Q := by
  have hsym_q : ∀ u v : R3, quadFormC M u v = quadFormC M v u := fun u v => by
    unfold quadFormC
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have hkl : M l k = M k l := congrFun (congrFun hMsym.eq k) l
    rw [hkl]; ring
  have hz_r : ∀ u : R3, quadFormC M u (b 2) = 0 := fun u => by
    unfold quadFormC
    have h1 : ∀ k : Fin 3, ∑ l : Fin 3, M k l * (u k : ℂ) * (b 2 l : ℂ) =
        (u k : ℂ) * ∑ l : Fin 3, M k l * (b 2 l : ℂ) := fun k => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    simp_rw [h1, hsol, mul_zero, Finset.sum_const_zero]
  have hz_l : ∀ u : R3, quadFormC M (b 2) u = 0 := fun u => by rw [hsym_q, hz_r]
  set q00 := quadFormC M (b 0) (b 0)
  set q01 := quadFormC M (b 0) (b 1)
  set q11 := quadFormC M (b 1) (b 1)
  have hexp_lin : ∀ c₀ s₀ : ℝ,
      quadFormC M (c₀ • b 0 + s₀ • b 1) (c₀ • b 0 + s₀ • b 1) =
        (c₀ : ℂ) ^ 2 * q00 + 2 * (c₀ : ℂ) * (s₀ : ℂ) * q01 + (s₀ : ℂ) ^ 2 * q11 :=
    fun c₀ s₀ => by
      have hpt : ∀ k l : Fin 3,
          M k l * ((c₀ • b 0 + s₀ • b 1) k : ℂ) * ((c₀ • b 0 + s₀ • b 1) l : ℂ) =
            (c₀ : ℂ) ^ 2 * (M k l * (b 0 k : ℂ) * (b 0 l : ℂ)) +
            (c₀ : ℂ) * (s₀ : ℂ) * (M k l * (b 0 k : ℂ) * (b 1 l : ℂ)) +
            (c₀ : ℂ) * (s₀ : ℂ) * (M k l * (b 1 k : ℂ) * (b 0 l : ℂ)) +
            (s₀ : ℂ) ^ 2 * (M k l * (b 1 k : ℂ) * (b 1 l : ℂ)) := fun k l => by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_add,
          Complex.ofReal_mul]
        ring
      have hsum : quadFormC M (c₀ • b 0 + s₀ • b 1) (c₀ • b 0 + s₀ • b 1) =
          (c₀ : ℂ) ^ 2 * q00 + (c₀ : ℂ) * (s₀ : ℂ) * q01 +
            (c₀ : ℂ) * (s₀ : ℂ) * quadFormC M (b 1) (b 0) + (s₀ : ℂ) ^ 2 * q11 := by
        unfold quadFormC
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
        rfl
      rw [hsum, hsym_q (b 1) (b 0)]; ring
  have hQp_eq := hexp_lin (Real.cos α) (Real.sin α)
  have hQm_eq : quadFormC M (Real.cos α • b 0 - Real.sin α • b 1)
      (Real.cos α • b 0 - Real.sin α • b 1) =
      (Real.cos α : ℂ) ^ 2 * q00 - 2 * (Real.cos α : ℂ) * (Real.sin α : ℂ) * q01 +
        (Real.sin α : ℂ) ^ 2 * q11 := by
    have hsub : Real.cos α • b 0 - Real.sin α • b 1 =
        Real.cos α • b 0 + (-Real.sin α) • b 1 := by rw [sub_eq_add_neg, neg_smul]
    rw [hsub, hexp_lin (Real.cos α) (-Real.sin α), Complex.ofReal_neg]
    ring
  have hsin_ge : α / 2 ≤ Real.sin α := half_le_sin_of_le_half hα_pos.le hα_le
  have hsin_pos : 0 < Real.sin α := by linarith
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos α :=
    half_le_cos_of_abs_le_one (by rw [abs_of_pos hα_pos]; linarith)
  have hcos_pos : 0 < Real.cos α := by linarith
  have hcos_le1 : |Real.cos α| ≤ 1 := Real.abs_cos_le_one α
  have hα2_le1 : α ^ 2 ≤ 1 := by
    calc α ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hα_pos.le hα_le 2
      _ ≤ 1 := by norm_num
  -- Bound ‖q00‖, ‖q01‖, and ‖q11‖:
  have hq00_le : ‖q00‖ ≤ (8 / α ^ 2) * B_Q := by
    have h1 : (1 : ℝ) ≤ 8 / α ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    exact hQ0.trans (le_mul_of_one_le_left hBQ_nn h1)
  have hq01_le : ‖q01‖ ≤ (8 / α ^ 2) * B_Q := by
    have hdiff : ((4 * Real.cos α * Real.sin α : ℝ) : ℂ) * q01 =
        quadFormC M (Real.cos α • b 0 + Real.sin α • b 1)
          (Real.cos α • b 0 + Real.sin α • b 1) -
        quadFormC M (Real.cos α • b 0 - Real.sin α • b 1)
          (Real.cos α • b 0 - Real.sin α • b 1) := by
      rw [hQp_eq, hQm_eq]; push_cast; ring
    have hn1 : (4 * Real.cos α * Real.sin α) * ‖q01‖ ≤ 2 * B_Q := by
      have h0 := congrArg norm hdiff
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h0
      have htri : ‖quadFormC M (Real.cos α • b 0 + Real.sin α • b 1)
            (Real.cos α • b 0 + Real.sin α • b 1) -
          quadFormC M (Real.cos α • b 0 - Real.sin α • b 1)
            (Real.cos α • b 0 - Real.sin α • b 1)‖ ≤ 2 * B_Q := by
        calc _ ≤ _ + _ := norm_sub_le _ _
          _ ≤ B_Q + B_Q := add_le_add hQp hQm
          _ = 2 * B_Q := by ring
      linarith
    have hden_ge : α ^ 2 ≤ 4 * Real.cos α * Real.sin α := by
      have hprod : α ≤ 4 * Real.cos α * Real.sin α := by
        have h1 : (4 * (1 / 2 : ℝ)) * (α / 2) ≤ (4 * Real.cos α) * Real.sin α :=
          mul_le_mul (by linarith) hsin_ge (by positivity) (by positivity)
        linarith
      have hα_sq_le_α : α ^ 2 ≤ α := by
        have : α * α ≤ α * 1 := mul_le_mul_of_nonneg_left (by linarith) hα_pos.le
        simpa [sq] using this
      exact hα_sq_le_α.trans hprod
    have hmul : α ^ 2 * ‖q01‖ ≤ 8 * B_Q := by
      calc α ^ 2 * ‖q01‖ ≤ (4 * Real.cos α * Real.sin α) * ‖q01‖ :=
            mul_le_mul_of_nonneg_right hden_ge (norm_nonneg _)
        _ ≤ 2 * B_Q := hn1
        _ ≤ 8 * B_Q := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hq11_le : ‖q11‖ ≤ (8 / α ^ 2) * B_Q := by
    have hsum2 : ((2 * Real.sin α ^ 2 : ℝ) : ℂ) * q11 =
        quadFormC M (Real.cos α • b 0 + Real.sin α • b 1)
          (Real.cos α • b 0 + Real.sin α • b 1) +
        quadFormC M (Real.cos α • b 0 - Real.sin α • b 1)
          (Real.cos α • b 0 - Real.sin α • b 1) -
        ((2 * Real.cos α ^ 2 : ℝ) : ℂ) * q00 := by
      rw [hQp_eq, hQm_eq]; push_cast; ring
    have hn1 : (2 * Real.sin α ^ 2) * ‖q11‖ ≤ 4 * B_Q := by
      have h0 := congrArg norm hsum2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h0
      have hcos2_le1 : Real.cos α ^ 2 ≤ 1 := by
        rw [← sq_abs]
        calc |Real.cos α| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcos_le1 2
          _ = 1 := one_pow 2
      have h2q00 : ‖((2 * Real.cos α ^ 2 : ℝ) : ℂ) * q00‖ ≤ 2 * B_Q := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc (2 * Real.cos α ^ 2) * ‖q00‖ ≤ 2 * ‖q00‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ ≤ 2 * B_Q := mul_le_mul_of_nonneg_left hQ0 (by norm_num)
      have htri : ‖quadFormC M (Real.cos α • b 0 + Real.sin α • b 1)
            (Real.cos α • b 0 + Real.sin α • b 1) +
          quadFormC M (Real.cos α • b 0 - Real.sin α • b 1)
            (Real.cos α • b 0 - Real.sin α • b 1) -
          ((2 * Real.cos α ^ 2 : ℝ) : ℂ) * q00‖ ≤ 4 * B_Q := by
        calc _ ≤ ‖quadFormC M (Real.cos α • b 0 + Real.sin α • b 1)
                (Real.cos α • b 0 + Real.sin α • b 1) +
              quadFormC M (Real.cos α • b 0 - Real.sin α • b 1)
                (Real.cos α • b 0 - Real.sin α • b 1)‖ +
              ‖((2 * Real.cos α ^ 2 : ℝ) : ℂ) * q00‖ := norm_sub_le _ _
          _ ≤ (B_Q + B_Q) + 2 * B_Q := add_le_add ((norm_add_le _ _).trans (add_le_add hQp hQm))
                h2q00
          _ = 4 * B_Q := by ring
      linarith
    have hsin2_ge : α ^ 2 / 2 ≤ 2 * Real.sin α ^ 2 := by
      have hsq : (α / 2) ^ 2 ≤ Real.sin α ^ 2 := pow_le_pow_left₀ (by positivity) hsin_ge 2
      linarith
    have hmul : (α ^ 2 / 2) * ‖q11‖ ≤ 4 * B_Q :=
      (mul_le_mul_of_nonneg_right hsin2_ge (norm_nonneg _)).trans hn1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  -- Expand M i j in the orthonormal basis b:
  have hM_ij : M i j = ∑ a : Fin 3, ∑ c : Fin 3,
      (b a i : ℂ) * (b c j : ℂ) * quadFormC M (b a) (b c) := by
    have horth_row : ∀ r k : Fin 3, ∑ a : Fin 3, (b a r : ℂ) * (b a k : ℂ) =
        if r = k then 1 else 0 := fun r k => by
      have hreal := b.sum_inner_mul_inner (e3 r) (e3 k)
      have he3 : ⟪e3 r, e3 k⟫ = if r = k then 1 else 0 :=
        (orthonormal_iff_ite.mp e3.orthonormal) r k
      rw [he3] at hreal
      simp_rw [inner_e3_right, inner_e3_left] at hreal
      have hcast := congrArg (fun x : ℝ => (x : ℂ)) hreal
      by_cases hrk : r = k
      · subst hrk; simpa using hcast
      · simpa [hrk] using hcast
    unfold quadFormC
    have hexp_ac : ∀ a c : Fin 3,
        (b a i : ℂ) * (b c j : ℂ) *
            (∑ k : Fin 3, ∑ l : Fin 3, M k l * (b a k : ℂ) * (b c l : ℂ)) =
          ∑ k : Fin 3, ∑ l : Fin 3,
            M k l * ((b a i : ℂ) * (b a k : ℂ)) * ((b c j : ℂ) * (b c l : ℂ)) := fun a c => by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hexp_ac]
    have hswap : ∑ a : Fin 3, ∑ c : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          M k l * ((b a i : ℂ) * (b a k : ℂ)) * ((b c j : ℂ) * (b c l : ℂ)) =
        ∑ k : Fin 3, ∑ l : Fin 3,
          M k l * (∑ a : Fin 3, (b a i : ℂ) * (b a k : ℂ)) *
            (∑ c : Fin 3, (b c j : ℂ) * (b c l : ℂ)) := by
      simp only [Fin.sum_univ_three]
      ring
    rw [hswap]
    simp_rw [horth_row]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hl; simp [Ne.symm hl]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hcoord_le1 : ∀ (a m : Fin 3), ‖(b a m : ℂ)‖ ≤ 1 := fun a m => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_apply_le_norm_R3 (b a) m).trans_eq (b.orthonormal.1 a)
  rw [hM_ij]
  have hterm_le : ∀ a c : Fin 3,
      ‖(b a i : ℂ) * (b c j : ℂ) * quadFormC M (b a) (b c)‖ ≤
        ‖quadFormC M (b a) (b c)‖ := fun a c => by
    rw [norm_mul, norm_mul]
    have hprod1 : ‖(b a i : ℂ)‖ * ‖(b c j : ℂ)‖ ≤ 1 := by
      calc ‖(b a i : ℂ)‖ * ‖(b c j : ℂ)‖ ≤ 1 * 1 :=
            mul_le_mul (hcoord_le1 a i) (hcoord_le1 c j) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc ‖(b a i : ℂ)‖ * ‖(b c j : ℂ)‖ * ‖quadFormC M (b a) (b c)‖
        ≤ 1 * ‖quadFormC M (b a) (b c)‖ :=
          mul_le_mul_of_nonneg_right hprod1 (norm_nonneg _)
      _ = ‖quadFormC M (b a) (b c)‖ := one_mul _
  calc ‖∑ a : Fin 3, ∑ c : Fin 3, (b a i : ℂ) * (b c j : ℂ) * quadFormC M (b a) (b c)‖
      ≤ ∑ a : Fin 3, ‖∑ c : Fin 3, (b a i : ℂ) * (b c j : ℂ) * quadFormC M (b a) (b c)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ a : Fin 3, ∑ c : Fin 3, ‖(b a i : ℂ) * (b c j : ℂ) * quadFormC M (b a) (b c)‖ :=
        Finset.sum_le_sum fun a _ => norm_sum_le _ _
    _ ≤ ∑ a : Fin 3, ∑ c : Fin 3, ‖quadFormC M (b a) (b c)‖ :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => hterm_le a c
    _ = ‖q00‖ + 2 * ‖q01‖ + ‖q11‖ := by
        simp only [Fin.sum_univ_three, hz_r, hz_l, norm_zero, add_zero]
        rw [hsym_q (b 1) (b 0)]
        dsimp only [q00, q01, q11]; ring
    _ ≤ (8 / α ^ 2) * B_Q + 2 * ((8 / α ^ 2) * B_Q) + (8 / α ^ 2) * B_Q := by linarith
    _ = (32 / α ^ 2) * B_Q := by ring

/-- **Visible Equatorial Belt Pointwise Fourier Bound (`|⟪ξ, θ₀⟫| ≤ α ‖ξ‖`):**
For any `0 < η_dir` and `α = min (1 / 2) (η_dir / 4)`, every nonzero frequency `ξ ∈ R3` satisfying
`|⟪ξ, θ₀⟫| ≤ α * ‖ξ‖` admits 3 great-circle directions inside the open cap `‖θ - θ₀‖ < η_dir`,
yielding `‖𝓕 (fun z => f z i j) ξ‖ ≤ (128 * R_0 ^ 2 / α ^ 2) * δ_ray` for every Fourier-solenoidal
symmetric 2-tensor `f` supported in `closedBall 0 R_0`! -/
theorem equatorial_belt_fourier_bound_3D {R_0 η_dir δ_ray : ℝ}
    (hR0 : 0 < R_0) (hη_pos : 0 < η_dir) (hδ_nn : 0 ≤ δ_ray)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {f : SymTensor2 3} (hf_c : ∀ i j : Fin 3, Continuous (fun z => f z i j))
    (hfsym : ∀ z : R3, (f z).IsSymm)
    (hsupp : ∀ z : R3, R_0 < ‖z‖ → f z = 0)
    (hsol : ∀ (ζ : R3) (i : Fin 3), ∑ j : Fin 3, 𝓕 (fun z => f z i j) ζ * (ζ j : ℂ) = 0)
    (hcap_ray : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform2 f x θ‖ ≤ δ_ray)
    {ξ : R3} (hξ0 : ξ ≠ 0)
    (hbelt : |⟪ξ, θ₀⟫| ≤ min (1 / 2 : ℝ) (η_dir / 4) * ‖ξ‖) (i j : Fin 3) :
    let α := min (1 / 2 : ℝ) (η_dir / 4)
    ‖𝓕 (fun z => f z i j) ξ‖ ≤ (128 * R_0 ^ 2 / α ^ 2) * δ_ray := by
  intro α
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_le_half : α ≤ 1 / 2 := min_le_left _ _
  have hα_le_η : α ≤ η_dir / 4 := min_le_right _ _
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
  set u₂ : R3 := (‖ξ‖⁻¹ : ℝ) • ξ
  have hu₂_norm : ‖u₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hξ_pos), inv_mul_cancel₀ hξ_pos.ne']
  set β : ℝ := ⟪u₂, θ₀⟫
  have hβ_abs : |β| ≤ α := by
    dsimp only [β, u₂]
    rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hξ_pos)]
    exact (inv_mul_le_iff₀ hξ_pos).mpr (by linarith [hbelt])
  have hβ_sq_le : β ^ 2 ≤ α ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg β) hβ_abs 2
  have hα_sq_le : α ^ 2 ≤ 1 / 4 := by
    calc α ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hα_pos.le hα_le_half 2
      _ = 1 / 4 := by norm_num
  set w : R3 := θ₀ - β • u₂
  have hw_orth : ⟪u₂, w⟫ = 0 := by
    dsimp only [w]
    have hu₂_sq : ⟪u₂, u₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu₂_norm, one_pow]
    rw [inner_sub_right, real_inner_smul_right, hu₂_sq, mul_one]
    dsimp only [β]; ring
  have hw_sq : ‖w‖ ^ 2 = 1 - β ^ 2 := by
    have hθ_eq : θ₀ = w + β • u₂ := by dsimp only [w]; abel
    have h1 : ‖θ₀‖ ^ 2 = ‖w‖ ^ 2 + β ^ 2 := by
      conv_lhs => rw [hθ_eq]
      exact norm_add_smul_orth_sq hu₂_norm hw_orth β
    rw [hθ₀, one_pow] at h1
    linarith
  have hw_pos : 0 < ‖w‖ := by
    have h1 : (0 : ℝ) < ‖w‖ ^ 2 := by linarith
    nlinarith only [norm_nonneg w, h1]
  set u₀ : R3 := (‖w‖⁻¹ : ℝ) • w
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
  have hu₀_orth : ⟪u₂, u₀⟫ = 0 := by
    dsimp only [u₀]; rw [real_inner_smul_right, hw_orth, mul_zero]
  -- Distance ‖u₀ - θ₀‖ ≤ (3 / 2) * α:
  have hu₀_dist : ‖u₀ - θ₀‖ ≤ (3 / 2 : ℝ) * α := by
    have h_inn : ⟪u₀, θ₀⟫ = ‖w‖ := by
      have hθ_eq : θ₀ = w + β • u₂ := by dsimp only [w]; abel
      rw [hθ_eq, inner_add_right, real_inner_smul_right, real_inner_comm u₂ u₀, hu₀_orth,
        mul_zero, add_zero]
      dsimp only [u₀]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hw_pos.ne', one_mul]
    have hdist_sq : ‖u₀ - θ₀‖ ^ 2 = 2 * (1 - ‖w‖) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₀_norm, hθ₀,
        real_inner_comm u₀ θ₀, h_inn]
      ring
    have h1mw : 1 - ‖w‖ ≤ β ^ 2 := by
      have hprod : (1 - ‖w‖) * (1 + ‖w‖) = β ^ 2 := by nlinarith only [hw_sq]
      have hnn : 0 ≤ 1 - ‖w‖ := by nlinarith only [hw_sq, sq_nonneg β, norm_nonneg w]
      nlinarith only [hprod, hnn, norm_nonneg w]
    have hsq_le : ‖u₀ - θ₀‖ ^ 2 ≤ ((3 / 2 : ℝ) * α) ^ 2 := by
      calc ‖u₀ - θ₀‖ ^ 2 = 2 * (1 - ‖w‖) := hdist_sq
        _ ≤ 2 * β ^ 2 := mul_le_mul_of_nonneg_left h1mw (by norm_num)
        _ ≤ 2 * α ^ 2 := mul_le_mul_of_nonneg_left hβ_sq_le (by norm_num)
        _ ≤ ((3 / 2 : ℝ) * α) ^ 2 := by nlinarith only [sq_nonneg α]
    nlinarith only [norm_nonneg (u₀ - θ₀), hα_pos, hsq_le]
  -- Extend {0 ↦ u₀, 2 ↦ u₂} to an OrthonormalBasis (Fin 3) ℝ R3:
  let v_pair : Fin 3 → R3 := fun k => if k = 0 then u₀ else u₂
  have hv_orth : Orthonormal ℝ (({(0 : Fin 3), (2 : Fin 3)} : Set (Fin 3)).domRestrict v_pair) := by
    refine ⟨fun ⟨a, ha⟩ => ?_, fun {x y} hxy => ?_⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · simpa [v_pair] using hu₀_norm
      · simpa [v_pair] using hu₂_norm
    · rcases x with ⟨a, ha⟩
      rcases y with ⟨c, hc⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hc
      rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
      · exfalso; exact hxy rfl
      · change ⟪u₀, u₂⟫ = 0
        rw [real_inner_comm u₂ u₀, hu₀_orth]
      · change ⟪u₂, u₀⟫ = 0
        exact hu₀_orth
      · exfalso; exact hxy rfl
  have hcard : Module.finrank ℝ R3 = Fintype.card (Fin 3) := by simp
  obtain ⟨b, hb⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb0 : b 0 = u₀ := by
    simpa [v_pair] using hb 0 (by simp)
  have hb2 : b 2 = u₂ := by
    simpa [v_pair] using hb 2 (by simp)
  -- Check the 3 probe directions θ_0 = b 0, θ_+, and θ_-:
  set θ_p : R3 := Real.cos α • b 0 + Real.sin α • b 1
  set θ_m : R3 := Real.cos α • b 0 - Real.sin α • b 1
  have hb10 : ⟪b 1, Real.cos α • b 0⟫ = 0 := by
    rw [real_inner_smul_right, b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0), mul_zero]
  have hθp_norm : ‖θ_p‖ = 1 := by
    have hsq : ‖θ_p‖ ^ 2 = 1 := by
      dsimp only [θ_p]
      rw [norm_add_smul_orth_sq (b.orthonormal.1 1) hb10 (Real.sin α), norm_smul,
        Real.norm_eq_abs, b.orthonormal.1 0, mul_one, sq_abs, Real.cos_sq_add_sin_sq]
    nlinarith only [norm_nonneg θ_p, hsq]
  have hθm_norm : ‖θ_m‖ = 1 := by
    have hsq : ‖θ_m‖ ^ 2 = 1 := by
      have hsub : θ_m = Real.cos α • b 0 + (-Real.sin α) • b 1 := by
        dsimp only [θ_m]; rw [sub_eq_add_neg, neg_smul]
      rw [hsub, norm_add_smul_orth_sq (b.orthonormal.1 1) hb10 (-Real.sin α), norm_smul,
        Real.norm_eq_abs, b.orthonormal.1 0, mul_one, sq_abs, neg_sq, Real.cos_sq_add_sin_sq]
    nlinarith only [norm_nonneg θ_m, hsq]
  have hθp_b0 : ‖θ_p - b 0‖ ≤ α := by
    have hrew : θ_p - b 0 = (Real.cos α - 1) • b 0 + Real.sin α • b 1 := by
      dsimp only [θ_p]; ext k; simp; ring
    have hb10' : ⟪b 1, (Real.cos α - 1) • b 0⟫ = 0 := by
      rw [real_inner_smul_right, b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0), mul_zero]
    have hsq : ‖θ_p - b 0‖ ^ 2 ≤ α ^ 2 := by
      rw [hrew, norm_add_smul_orth_sq (b.orthonormal.1 1) hb10' (Real.sin α), norm_smul,
        Real.norm_eq_abs, b.orthonormal.1 0, mul_one, sq_abs]
      have hexp : (Real.cos α - 1) ^ 2 + Real.sin α ^ 2 =
          (Real.cos α ^ 2 + Real.sin α ^ 2) + 1 - 2 * Real.cos α := by ring
      have hsc := Real.cos_sq_add_sin_sq α
      have hcos : 1 - α ^ 2 / 2 ≤ Real.cos α := Real.one_sub_sq_div_two_le_cos
      rw [hexp, hsc]; linarith
    nlinarith only [norm_nonneg (θ_p - b 0), hα_pos, hsq]
  have hθm_b0 : ‖θ_m - b 0‖ ≤ α := by
    have hrew : θ_m - b 0 = (Real.cos α - 1) • b 0 + (-Real.sin α) • b 1 := by
      dsimp only [θ_m]; ext k; simp; ring
    have hb10' : ⟪b 1, (Real.cos α - 1) • b 0⟫ = 0 := by
      rw [real_inner_smul_right, b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0), mul_zero]
    have hsq : ‖θ_m - b 0‖ ^ 2 ≤ α ^ 2 := by
      rw [hrew, norm_add_smul_orth_sq (b.orthonormal.1 1) hb10' (-Real.sin α), norm_smul,
        Real.norm_eq_abs, b.orthonormal.1 0, mul_one, sq_abs, neg_sq]
      have hexp : (Real.cos α - 1) ^ 2 + Real.sin α ^ 2 =
          (Real.cos α ^ 2 + Real.sin α ^ 2) + 1 - 2 * Real.cos α := by ring
      have hsc := Real.cos_sq_add_sin_sq α
      have hcos : 1 - α ^ 2 / 2 ≤ Real.cos α := Real.one_sub_sq_div_two_le_cos
      rw [hexp, hsc]; linarith
    nlinarith only [norm_nonneg (θ_m - b 0), hα_pos, hsq]
  have hcap0 : ‖b 0 - θ₀‖ < η_dir := by
    rw [hb0]; linarith
  have hcapp : ‖θ_p - θ₀‖ < η_dir := by
    calc ‖θ_p - θ₀‖ ≤ ‖θ_p - b 0‖ + ‖b 0 - θ₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ α + (3 / 2 : ℝ) * α := add_le_add hθp_b0 (by rwa [hb0])
      _ < η_dir := by linarith
  have hcapm : ‖θ_m - θ₀‖ < η_dir := by
    calc ‖θ_m - θ₀‖ ≤ ‖θ_m - b 0‖ + ‖b 0 - θ₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ α + (3 / 2 : ℝ) * α := add_le_add hθm_b0 (by rwa [hb0])
      _ < η_dir := by linarith
  have hξ_eq : ξ = ‖ξ‖ • b 2 := by
    rw [hb2]; dsimp only [u₂]; rw [smul_smul, mul_inv_cancel₀ hξ_pos.ne', one_smul]
  have hξ_b0 : ⟪ξ, b 0⟫ = 0 := by
    rw [hξ_eq, real_inner_smul_left, b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0), mul_zero]
  have hξ_b1 : ⟪ξ, b 1⟫ = 0 := by
    rw [hξ_eq, real_inner_smul_left, b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 1), mul_zero]
  have hξ_θp : ⟪ξ, θ_p⟫ = 0 := by
    dsimp only [θ_p]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hξ_b0, hξ_b1]; ring
  have hξ_θm : ⟪ξ, θ_m⟫ = 0 := by
    dsimp only [θ_m]; rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      hξ_b0, hξ_b1]; ring
  let M : Matrix (Fin 3) (Fin 3) ℂ := fun r s => 𝓕 (fun z => f z r s) ξ
  have hMsym : M.IsSymm := by
    ext r s
    change 𝓕 (fun z => f z s r) ξ = 𝓕 (fun z => f z r s) ξ
    rw [show (fun z => f z s r) = fun z => f z r s from
      funext fun z => congrFun (congrFun (hfsym z).eq r) s]
  have hMsol : ∀ r : Fin 3, ∑ s : Fin 3, M r s * (b 2 s : ℂ) = 0 := fun r => by
    rw [hb2]
    have h1 : ∑ s : Fin 3, M r s * (u₂ s : ℂ) =
        ((‖ξ‖⁻¹ : ℝ) : ℂ) * ∑ s : Fin 3, M r s * (ξ s : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [u₂]; simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring
    rw [h1, hsol ξ r, mul_zero]
  have hQ0 := fourier_slice_quadFormC_le_of_rayTransform2_le hR0 hδ_nn hf_c hsupp
    (b.orthonormal.1 0) hξ_b0 (fun x hx => hcap_ray (b 0) x (b.orthonormal.1 0) hcap0 hx)
  have hQp := fourier_slice_quadFormC_le_of_rayTransform2_le hR0 hδ_nn hf_c hsupp
    hθp_norm hξ_θp (fun x hx => hcap_ray θ_p x hθp_norm hcapp hx)
  have hQm := fourier_slice_quadFormC_le_of_rayTransform2_le hR0 hδ_nn hf_c hsupp
    hθm_norm hξ_θm (fun x hx => hcap_ray θ_m x hθm_norm hcapm hx)
  have hentry := solenoidal_three_angle_entry_bound_3D hMsym b hMsol hα_pos hα_le_half
    (by positivity) hQ0 hQp hQm i j
  exact hentry.trans_eq (by ring)

/-! ## Section 2: Scale-Invariant Equatorial-to-Ball Hadamard Analytic Continuation -/

/-- Every unit vector `θ₀ ∈ R3` admits an orthogonal unit vector `e_⊥ ∈ R3` (`‖e_⊥‖ = 1`,
`⟪e_⊥, θ₀⟫ = 0`). -/
lemma exists_unit_orth_vec_3D {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1) :
    ∃ e_perp : R3, ‖e_perp‖ = 1 ∧ ⟪e_perp, θ₀⟫ = 0 := by
  have hcard : Module.finrank ℝ R3 = Fintype.card (Fin 3) := by simp
  have hs : Orthonormal ℝ (({(0 : Fin 3)} : Set (Fin 3)).domRestrict (fun _ => θ₀)) := by
    refine ⟨fun _ => by simpa using hθ₀, fun i j hij => ?_⟩
    exfalso; exact hij (Subtype.ext (i.2.trans j.2.symm))
  obtain ⟨b, hb⟩ := hs.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb0 : b 0 = θ₀ := hb 0 (Set.mem_singleton 0)
  refine ⟨b 1, b.orthonormal.1 1, ?_⟩
  rw [← hb0]
  exact b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0)

/-- Any frequency `ζ` in the scaled equatorial ball `closedBall (R' • e_⊥) ((α / 2) * R')`
(`0 < R'`, `0 < α ≤ 1 / 2`, `‖e_⊥‖ = 1`, `‖θ₀‖ = 1`, `⟪e_⊥, θ₀⟫ = 0`) is nonzero and lies inside
the visible equatorial belt `|⟪ζ, θ₀⟫| ≤ α * ‖ζ‖`! -/
lemma equatorial_ball_subset_belt_3D {R' α : ℝ} (hR' : 0 < R') (hα_pos : 0 < α)
    (hα_le : α ≤ 1 / 2) {θ₀ e_perp : R3} (hθ₀ : ‖θ₀‖ = 1) (he : ‖e_perp‖ = 1)
    (horth : ⟪e_perp, θ₀⟫ = 0)
    {ζ : R3} (hζ : ζ ∈ Metric.closedBall (R' • e_perp) ((α / 2) * R')) :
    ζ ≠ 0 ∧ |⟪ζ, θ₀⟫| ≤ α * ‖ζ‖ := by
  have hdist : ‖ζ - R' • e_perp‖ ≤ (α / 2) * R' := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hζ
  have hcenter_norm : ‖R' • e_perp‖ = R' := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR', he, mul_one]
  have hζ_ge : (3 / 4 : ℝ) * R' ≤ ‖ζ‖ := by
    have htri : ‖R' • e_perp‖ ≤ ‖ζ‖ + ‖ζ - R' • e_perp‖ := by
      have h1 := norm_add_le ζ (R' • e_perp - ζ)
      rw [add_sub_cancel, norm_sub_rev] at h1
      exact h1
    rw [hcenter_norm] at htri
    nlinarith
  have hζ_ne : ζ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hζ_ge; linarith
  refine ⟨hζ_ne, ?_⟩
  have hinn_eq : ⟪ζ, θ₀⟫ = ⟪ζ - R' • e_perp, θ₀⟫ := by
    rw [inner_sub_left, real_inner_smul_left, horth, mul_zero, sub_zero]
  rw [hinn_eq]
  calc |⟪ζ - R' • e_perp, θ₀⟫|
      ≤ ‖ζ - R' • e_perp‖ * ‖θ₀‖ := abs_real_inner_le_norm _ _
    _ = ‖ζ - R' • e_perp‖ := by rw [hθ₀, mul_one]
    _ ≤ (α / 2) * R' := hdist
    _ ≤ α * ((3 / 4 : ℝ) * R') := by nlinarith
    _ ≤ α * ‖ζ‖ := mul_le_mul_of_nonneg_left hζ_ge hα_pos.le

lemma norm_le_sqrt3_half_L_of_mem_3D {L : ℝ} (hL : 0 < L) {x : R3}
    (hx : x ∈ boxSetND e3 L) : ‖x‖ ≤ Real.sqrt 3 * (L / 2) := by
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 3 * (L / 2)) ^ 2 := by
    rw [norm_sq_R3_eq_sum, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hsum : ∑ j : Fin 3, (x j) ^ 2 ≤ ∑ _j : Fin 3, (L / 2) ^ 2 :=
      Finset.sum_le_sum fun j _ => by
        have hj := hx j
        rw [inner_e3_right] at hj
        have hab : |x j| ≤ L / 2 := abs_le.mpr ⟨by linarith [hj.1], hj.2⟩
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    simpa using hsum
  have hpos : 0 ≤ Real.sqrt 3 * (L / 2) := by positivity
  nlinarith [hsq, norm_nonneg x, hpos]

lemma integrableOn_boxSet3DR_3D (L : ℝ) {g : R3 → ℝ} (hg : Continuous g) :
    IntegrableOn g (boxSetND e3 L) volume := by
  have hsub : boxSetND e3 L ⊆ Metric.closedBall (0 : R3) (Real.sqrt 3 * (|L| / 2 + 1)) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcoord : ∀ j : Fin 3, (x j) ^ 2 ≤ (|L| / 2 + 1) ^ 2 := fun j => by
      have hj := hx j
      rw [inner_e3_right] at hj
      have hab : |x j| ≤ |L| / 2 + 1 := abs_le.mpr
        ⟨by linarith [hj.1, neg_abs_le L, le_abs_self L], by linarith [hj.2, le_abs_self L]⟩
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    have hsum : ‖x‖ ^ 2 ≤ (Real.sqrt 3 * (|L| / 2 + 1)) ^ 2 := by
      rw [norm_sq_R3_eq_sum, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have h3 : ∑ j : Fin 3, (x j) ^ 2 ≤ ∑ _j : Fin 3, (|L| / 2 + 1) ^ 2 :=
        Finset.sum_le_sum fun j _ => hcoord j
      simpa using h3
    have hpos : 0 ≤ Real.sqrt 3 * (|L| / 2 + 1) := by positivity
    nlinarith [hsum, norm_nonneg x, hpos]
  exact (hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hsub

/-- Entire complex-line restriction of `boxFourier3D L g` along `w ↦ ξ₀ + w • v`. -/
lemma differentiable_boxFourier3D_ray {L : ℝ} (hL : 0 < L) {g : R3 → ℂ} (hg : Continuous g)
    (ξ₀ v : R3) :
    Differentiable ℂ (fun w : ℂ =>
      ∫ x in boxSetND e3 L,
        Complex.exp (Complex.I * ((⟪ξ₀, x⟫ : ℂ) + w * (⟪v, x⟫ : ℂ))) * g x) := by
  intro w₀
  let G : ℂ → R3 → ℂ := fun w x =>
    Complex.exp (Complex.I * ((⟪ξ₀, x⟫ : ℂ) + w * (⟪v, x⟫ : ℂ))) * g x
  let G' : ℂ → R3 → ℂ := fun w x =>
    Complex.I * (⟪v, x⟫ : ℂ) * G w x
  have hbox_sub : boxSetND e3 L ⊆ Metric.closedBall (0 : R3) (Real.sqrt 3 * (L / 2)) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_sqrt3_half_L_of_mem_3D hL hx
  obtain ⟨Mg, hMg⟩ :=
    (isCompact_closedBall (0 : R3) (Real.sqrt 3 * (L / 2))).exists_bound_of_continuousOn
      hg.continuousOn
  set R_x : ℝ := Real.sqrt 3 * (L / 2)
  set B_d : ℝ := ‖v‖ * R_x * Real.exp ((‖w₀‖ + 1) * (‖v‖ * R_x)) * max Mg 0
  have hG_cont : ∀ w : ℂ, Continuous (G w) := fun w =>
    (Complex.continuous_exp.comp (continuous_const.mul
      ((Complex.continuous_ofReal.comp (innerSL ℝ ξ₀).continuous).add
        (continuous_const.mul (Complex.continuous_ofReal.comp (innerSL ℝ v).continuous))))).mul hg
  have hG'_cont : Continuous (G' w₀) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp (innerSL ℝ v).continuous)).mul
      (hG_cont w₀)
  have hderiv : ∀ w ∈ Metric.ball w₀ 1, ∀ x : R3, HasDerivAt (fun z => G z x) (G' w x) w :=
    fun w _ x => by
      have hlin : HasDerivAt (fun z : ℂ => Complex.I * ((⟪ξ₀, x⟫ : ℂ) + z * (⟪v, x⟫ : ℂ)))
          (Complex.I * (⟪v, x⟫ : ℂ)) w := by
        have h1 : HasDerivAt (fun z : ℂ => z * (⟪v, x⟫ : ℂ)) (⟪v, x⟫ : ℂ) w := by
          simpa using (hasDerivAt_id w).mul_const (⟪v, x⟫ : ℂ)
        exact (h1.const_add (⟪ξ₀, x⟫ : ℂ)).const_mul Complex.I
      have h2 := hlin.cexp.mul_const (g x)
      convert h2 using 1
      dsimp only [G', G]; ring
  have hdom : ∀ x ∈ boxSetND e3 L, ∀ w ∈ Metric.ball w₀ 1, ‖G' w x‖ ≤ B_d := fun x hx w hw => by
    have hnx : ‖x‖ ≤ R_x := by
      have h := hbox_sub hx; simpa [Metric.mem_closedBall, dist_zero_right] using h
    have hvx : |⟪v, x⟫| ≤ ‖v‖ * R_x :=
      (abs_real_inner_le_norm v x).trans (mul_le_mul_of_nonneg_left hnx (norm_nonneg v))
    have hnw : ‖w‖ ≤ ‖w₀‖ + 1 := by
      have hd : ‖w - w₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have h1 := norm_le_norm_add_norm_sub' w w₀
      linarith [norm_sub_rev w w₀]
    have hre : (Complex.I * ((⟪ξ₀, x⟫ : ℂ) + w * (⟪v, x⟫ : ℂ))).re ≤ (‖w₀‖ + 1) * (‖v‖ * R_x) := by
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add]
      calc -(w.im * ⟪v, x⟫) ≤ |-(w.im * ⟪v, x⟫)| := le_abs_self _
        _ = |w.im| * |⟪v, x⟫| := by rw [abs_neg, abs_mul]
        _ ≤ ‖w‖ * (‖v‖ * R_x) := mul_le_mul (Complex.abs_im_le_norm w) hvx (abs_nonneg _)
              (norm_nonneg w)
        _ ≤ (‖w₀‖ + 1) * (‖v‖ * R_x) := mul_le_mul_of_nonneg_right hnw (by positivity)
    have hgx : ‖g x‖ ≤ max Mg 0 := (hMg x (hbox_sub hx)).trans (le_max_left _ _)
    dsimp only [G', G]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp]
    have h1 : |⟪v, x⟫| * (Real.exp (Complex.I * (↑⟪ξ₀, x⟫ + w * ↑⟪v, x⟫)).re * ‖g x‖) ≤
        (‖v‖ * R_x) * (Real.exp ((‖w₀‖ + 1) * (‖v‖ * R_x)) * max Mg 0) :=
      mul_le_mul hvx (mul_le_mul (Real.exp_le_exp.mpr hre) hgx (norm_nonneg _)
        (Real.exp_pos _).le) (by positivity) (by positivity)
    dsimp only [B_d]; linarith
  have hhas := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (boxSetND e3 L))
    (Metric.ball_mem_nhds w₀ zero_lt_one)
    (Eventually.of_forall fun w => (hG_cont w).aestronglyMeasurable)
    (integrableOn_boxSetND_of_continuous e3 L (hG_cont w₀))
    hG'_cont.aestronglyMeasurable
    (ae_restrict_of_forall_mem (measurableSet_boxSetND e3 L) fun x hx w hw => hdom x hx w hw)
    (integrableOn_boxSet3DR_3D L continuous_const)
    (ae_restrict_of_forall_mem (measurableSet_boxSetND e3 L) fun x _ w hw => hderiv w hw x)
  exact hhas.2.differentiableAt

/-- **Scale-Invariant Equatorial-to-Ball Hadamard Fourier Propagation (`N = ⌈32 / α⌉`):**
Propagates `‖boxFourier3D L g ζ‖ ≤ δ_belt` from the scaled equatorial ball
`closedBall (R' • e_⊥) ((α / 2) * R')` (`0 < α ≤ 1 / 2`) to **every** frequency `‖ξ‖ ≤ R'` in a
fixed aperture-only step count `N = Nat.ceil (32 / α)` (independent of `R'`!):
`‖boxFourier3D L g ξ‖ ≤ δ_belt ^ ((1 / 2) ^ N) * (M_g * L³ * exp (L * R')) ^ (1 - (1 / 2) ^ N)`. -/
theorem equatorial_hadamard_boxFourier_propagation_3D {L M_g R' α δ_belt : ℝ}
    (hL : 0 < L) (_hMg : 0 ≤ M_g) (hR' : 0 < R') (hα_pos : 0 < α) (hα_le : α ≤ 1 / 2)
    (hδ_nn : 0 ≤ δ_belt) (hδM : δ_belt ≤ M_g * L ^ 3 * Real.exp (L * R'))
    {e_perp : R3} (he : ‖e_perp‖ = 1)
    {g : R3 → ℂ} (hg_c : Continuous g) (hg_bd : ∀ x ∈ boxSetND e3 L, ‖g x‖ ≤ M_g)
    (hball : ∀ ζ ∈ Metric.closedBall (R' • e_perp) ((α / 2) * R'),
      ‖boxFourier3D L g ζ‖ ≤ δ_belt) :
    let N := Nat.ceil (32 / α)
    ∀ ξ : R3, ‖ξ‖ ≤ R' →
      ‖boxFourier3D L g ξ‖ ≤
        δ_belt ^ ((1 / (2 : ℝ)) ^ N) *
          (M_g * L ^ 3 * Real.exp (L * R')) ^ (1 - (1 / (2 : ℝ)) ^ N) := by
  intro N ξ hξ
  set ξ₀ : R3 := R' • e_perp
  set v : R3 := ξ - ξ₀
  have hnv : ‖v‖ ≤ 2 * R' := by
    have hξ₀_norm : ‖ξ₀‖ = R' := by
      dsimp only [ξ₀]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR', he, mul_one]
    calc ‖v‖ = ‖ξ - ξ₀‖ := rfl
      _ ≤ ‖ξ‖ + ‖ξ₀‖ := norm_sub_le _ _
      _ ≤ R' + R' := by rw [hξ₀_norm]; linarith
      _ = 2 * R' := by ring
  let F : ℂ → ℂ := fun w =>
    ∫ x in boxSetND e3 L, Complex.exp (Complex.I * ((⟪ξ₀, x⟫ : ℂ) + w * (⟪v, x⟫ : ℂ))) * g x
  have hF_diff : Differentiable ℂ F := differentiable_boxFourier3D_ray hL hg_c ξ₀ v
  have hF_real : ∀ t : ℝ, F (t : ℂ) = boxFourier3D L g (ξ₀ + t • v) := fun t => by
    dsimp only [F]; unfold boxFourier3D
    refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
    have harg : (⟪ξ₀, x⟫ : ℂ) + (t : ℂ) * (⟪v, x⟫ : ℂ) = (⟪ξ₀ + t • v, x⟫ : ℂ) := by
      rw [inner_add_left ξ₀ (t • v) x, real_inner_smul_left v x t]; push_cast; rfl
    rw [harg]
  have hF_patch : ∀ t ∈ Set.Icc (0 : ℝ) (α / 4), ‖F (t : ℂ)‖ ≤ δ_belt := fun t ht => by
    rw [hF_real t]
    refine hball (ξ₀ + t • v) ?_
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.1]
    calc t * ‖v‖ ≤ (α / 4) * (2 * R') :=
          mul_le_mul ht.2 hnv (norm_nonneg v) (by positivity)
      _ = (α / 2) * R' := by ring
  have hF_strip : ∀ w : ℂ, |w.im| ≤ 1 / 2 → ‖F w‖ ≤ M_g * L ^ 3 * Real.exp (L * R') :=
    fun w hw => by
      have hvol : (volume (boxSetND e3 L)).toReal = L ^ 3 := by
        have hmp := measurePreserving_boxCoordEquiv e3
        have hpre : volume (boxSetND e3 L) = volume (boxCube 3 L) := by
          rw [← preimage_boxCoordEquiv_boxSetND e3 L]
          exact (hmp.measure_preimage (measurableSet_boxSetND e3 L).nullMeasurableSet).symm
        rw [hpre, volume_boxCube 3 hL.le, ENNReal.toReal_ofReal (by positivity)]
      have hconst : ∫ _x in boxSetND e3 L, (M_g * Real.exp (L * R')) =
          M_g * L ^ 3 * Real.exp (L * R') := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol]; ring
      rw [← hconst]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hG_c : Continuous (fun x : R3 =>
          Complex.exp (Complex.I * ((⟪ξ₀, x⟫ : ℂ) + w * (⟪v, x⟫ : ℂ))) * g x) :=
        (Complex.continuous_exp.comp (continuous_const.mul
          ((Complex.continuous_ofReal.comp (innerSL ℝ ξ₀).continuous).add
            (continuous_const.mul (Complex.continuous_ofReal.comp (innerSL ℝ v).continuous))))).mul
          hg_c
      refine setIntegral_mono_on (integrableOn_boxSet3DR_3D L hG_c.norm)
        (integrableOn_boxSet3DR_3D L continuous_const) (measurableSet_boxSetND e3 L) fun x hx => ?_
      have hnx : ‖x‖ ≤ Real.sqrt 3 * (L / 2) := norm_le_sqrt3_half_L_of_mem_3D hL hx
      have hre : (Complex.I * ((⟪ξ₀, x⟫ : ℂ) + w * (⟪v, x⟫ : ℂ))).re ≤ L * R' := by
        simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
          Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add]
        have hsqrt3_le2 : Real.sqrt 3 ≤ 2 := by
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
        calc -(w.im * ⟪v, x⟫) ≤ |-(w.im * ⟪v, x⟫)| := le_abs_self _
          _ = |w.im| * |⟪v, x⟫| := by rw [abs_neg, abs_mul]
          _ ≤ (1 / 2) * (‖v‖ * ‖x‖) := mul_le_mul hw (abs_real_inner_le_norm v x)
                (abs_nonneg _) (by norm_num)
          _ ≤ (1 / 2) * ((2 * R') * (Real.sqrt 3 * (L / 2))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hnv hnx (norm_nonneg x) (by positivity)) (by norm_num)
          _ = (Real.sqrt 3 / 2) * (L * R') := by ring
          _ ≤ 1 * (L * R') := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = L * R' := one_mul _
      rw [norm_mul, Complex.norm_exp]
      calc Real.exp (Complex.I * (↑⟪ξ₀, x⟫ + w * ↑⟪v, x⟫)).re * ‖g x‖
          ≤ Real.exp (L * R') * M_g :=
            mul_le_mul (Real.exp_le_exp.mpr hre) (hg_bd x hx) (norm_nonneg _) (Real.exp_pos _).le
        _ = M_g * Real.exp (L * R') := mul_comm _ _
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 - (N : ℝ) * ((α / 8) / 4))
      (α / 4 + (N : ℝ) * ((α / 8) / 4)) := by
    have hN_ge : 32 / α ≤ (N : ℝ) := Nat.le_ceil _
    have hN_mul : 1 ≤ (N : ℝ) * (α / 32) := by
      have h1 : 32 ≤ (N : ℝ) * α := (div_le_iff₀ hα_pos).mp hN_ge
      linarith
    constructor
    · have : 0 ≤ (N : ℝ) * ((α / 8) / 4) := by positivity
      linarith
    · have : (N : ℝ) * ((α / 8) / 4) = (N : ℝ) * (α / 32) := by ring
      linarith
  have hhad := hadamard_interval_expand_iter hF_diff
    (H := 1 / 2) (r := α / 8) (a := 0) (b := α / 4)
    (by norm_num) hδ_nn hδM (by positivity) (by linarith) (by linarith)
    hF_patch hF_strip N 1 h1_mem
  have h1 : F (1 : ℂ) = boxFourier3D L g ξ := by
    have h := hF_real 1
    simp only [Complex.ofReal_one, one_smul] at h
    rw [h]; congr 1; dsimp only [v]; abel
  simpa only [Complex.ofReal_one, h1] using hhad

/-! ## Section 3: End-to-End Disjoint-Patch (`Γ_- × Γ_+`) Near-Flat Logarithmic `L²` Stability
    & Solenoidal Uniqueness -/

/-- Classical spatial divergence-free (solenoidal gauge) condition `∑_j ∂_j h_{ij}(z) = 0` for a
real symmetric 2-tensor metric perturbation `h : AnisoMatR 3` on `ℝ³`. -/
def IsDivFreeAniso3D (h : AnisoMatR 3) : Prop :=
  ∀ (z : R3) (i : Fin 3), ∑ j : Fin 3, dR3 j (fun y => h y i j) z = 0

lemma IsDivFreeAniso3D.sub {h₁ h₂ : AnisoMatR 3}
    (hd₁ : ∀ i j : Fin 3, Differentiable ℝ (fun y => h₁ y i j))
    (hd₂ : ∀ i j : Fin 3, Differentiable ℝ (fun y => h₂ y i j))
    (hdiv₁ : IsDivFreeAniso3D h₁) (hdiv₂ : IsDivFreeAniso3D h₂) :
    IsDivFreeAniso3D (fun z => h₁ z - h₂ z) := by
  intro z i
  have hterm : ∀ j : Fin 3,
      dR3 j (fun y => (h₁ y - h₂ y) i j) z =
        dR3 j (fun y => h₁ y i j) z - dR3 j (fun y => h₂ y i j) z := fun j => by
    unfold dR3
    change fderiv ℝ ((fun y => h₁ y i j) - (fun y => h₂ y i j)) z (e3 j) = _
    rw [fderiv_sub (hd₁ i j z) (hd₂ i j z), sub_apply]
  simp_rw [hterm, Finset.sum_sub_distrib, hdiv₁ z i, hdiv₂ z i, sub_self]

lemma IsDivFreeAniso3D.zero : IsDivFreeAniso3D (fun _ : R3 => (0 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  intro z i
  unfold dR3
  simp

lemma dirDeriv_ofReal_eq_dR3 {g : R3 → ℝ} (hg : Differentiable ℝ g) (j : Fin 3) (z : R3) :
    dirDeriv e3 j (fun y => (g y : ℂ)) z = ((dR3 j g z : ℝ) : ℂ) := by
  unfold dirDeriv dR3
  have hf : HasFDerivAt (fun y : R3 => (g y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ g z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z (hg z).hasFDerivAt
  rw [hf.fderiv]
  rfl

/-- **Spatial Solenoidality `∑_j ∂_j h_{ij} = 0` Implies Fourier Solenoidality
`∑_j (𝓕 h_{ij})(ζ) ζ_j = 0`:**
For any `C¹` tensor `h : AnisoMatR 3` supported in `closedBall 0 R_0` (`0 < R_0`) satisfying
`IsDivFreeAniso3D h`, its complexified Fourier transform is pointwise transversal to `ζ`! -/
theorem fourier_solenoidal_of_divFree_3D {R_0 : ℝ} (_hR0 : 0 < R_0)
    {h : AnisoMatR 3} (hh_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h z i j))
    (hsupp : ∀ z : R3, R_0 < ‖z‖ → h z = 0)
    (hdiv : IsDivFreeAniso3D h) :
    ∀ (ζ : R3) (i : Fin 3),
      ∑ j : Fin 3, 𝓕 (fun z => realAnisoToSymTensor2 h z i j) ζ * (ζ j : ℂ) = 0 := by
  intro ζ i
  let f : Fin 3 → R3 → ℂ := fun j z => ((h z i j : ℝ) : ℂ)
  have hf_cd : ∀ j : Fin 3, ContDiff ℝ (1 : ℕ∞) (f j) := fun j =>
    Complex.ofRealCLM.contDiff.comp (hh_cd i j)
  have hf_cs : ∀ j : Fin 3, HasCompactSupport (f j) := fun j =>
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0) fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      exact hz (by simp [f, hsupp z (not_le.mp hgt)])
  have hf_int : ∀ j : Fin 3, Integrable (f j) volume := fun j =>
    (hf_cd j).continuous.integrable_of_hasCompactSupport (hf_cs j)
  have hfd_cs : ∀ j : Fin 3, HasCompactSupport (fderiv ℝ (f j)) := fun j => (hf_cs j).fderiv ℝ
  have hfd_int : ∀ j : Fin 3, Integrable (fderiv ℝ (f j)) volume := fun j =>
    ((hf_cd j).continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hfd_cs j)
  let evalCLM : R3 → (R3 →L[ℝ] ℂ) →L[ℂ] ℂ := fun v =>
    LinearMap.mkContinuous
      { toFun := fun L => L v
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      ‖v‖ (fun L => (L.le_opNorm v).trans_eq (mul_comm _ _))
  have hF_deriv : ∀ j : Fin 3,
      𝓕 (dirDeriv e3 j (f j)) ζ = (2 * Real.pi * Complex.I * (ζ j : ℂ)) * 𝓕 (f j) ζ := fun j => by
    have hcomm : 𝓕 (dirDeriv e3 j (f j)) ζ = (𝓕 (fderiv ℝ (f j)) ζ) (e3 j) := by
      rw [Real.fourier_eq, Real.fourier_eq]
      have hint_char : Integrable
          (fun x => Real.fourierChar (-⟪x, ζ⟫) • fderiv ℝ (f j) x) volume := by
        refine (hfd_int j).norm.mono' ?_ ?_
        · exact ((Real.continuous_fourierChar.comp
            (continuous_id.inner continuous_const).neg).aestronglyMeasurable).smul
            (hfd_int j).aestronglyMeasurable
        · exact Eventually.of_forall fun x => by
            change ‖(Real.fourierChar (-⟪x, ζ⟫) : ℂ) • fderiv ℝ (f j) x‖ ≤ _
            rw [norm_smul, Circle.norm_coe, one_mul]
      have hc := (evalCLM (e3 j)).integral_comp_comm hint_char
      refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans hc
      change Real.fourierChar (-⟪x, ζ⟫) • (evalCLM (e3 j) (fderiv ℝ (f j) x)) =
        evalCLM (e3 j) (Real.fourierChar (-⟪x, ζ⟫) • fderiv ℝ (f j) x)
      exact ((evalCLM (e3 j)).map_smul (Real.fourierChar (-⟪x, ζ⟫) : ℂ) (fderiv ℝ (f j) x)).symm
    rw [hcomm, Real.fourier_fderiv (hf_int j) ((hf_cd j).differentiable one_ne_zero) (hfd_int j)]
    simp only [VectorFourier.fourierSMulRight_apply, neg_apply, Complex.real_smul, smul_eq_mul,
      Complex.ofReal_neg]
    rw [innerSL_apply_apply, inner_e3_left]
    ring
  have hdj_int : ∀ j : Fin 3,
      Integrable (fun x => Real.fourierChar (-⟪x, ζ⟫) • dirDeriv e3 j (f j) x) volume := fun j => by
    have hdj_c : Continuous (dirDeriv e3 j (f j)) :=
      (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
        ((hf_cd j).continuous_fderiv one_ne_zero)
    have hdj_cs : HasCompactSupport (dirDeriv e3 j (f j)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]
          by_contra hgt
          replace hgt := not_le.mp hgt
          have hev : f j =ᶠ[𝓝 z] (fun _ : R3 => (0 : ℂ)) :=
            Filter.eventually_of_mem
              ((isOpen_lt continuous_const continuous_norm).mem_nhds hgt)
              fun w hw => by simp [f, hsupp w hw]
          exact hz (by unfold dirDeriv; rw [hev.fderiv_eq]; simp)
    have h1 : Integrable (dirDeriv e3 j (f j)) volume :=
      hdj_c.integrable_of_hasCompactSupport hdj_cs
    refine h1.norm.mono' ?_ ?_
    · exact ((Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const).neg).aestronglyMeasurable).smul
        h1.aestronglyMeasurable
    · exact Eventually.of_forall fun x => by
        change ‖(Real.fourierChar (-⟪x, ζ⟫) : ℂ) • dirDeriv e3 j (f j) x‖ ≤ _
        rw [norm_smul, Circle.norm_coe, one_mul]
  have hsum_zero : ∑ j : Fin 3, 𝓕 (dirDeriv e3 j (f j)) ζ = 0 := by
    simp_rw [Real.fourier_eq]
    have h01 := (integral_add (hdj_int 0) (hdj_int 1)).symm
    have h01_int : Integrable (fun x : R3 =>
        Real.fourierChar (-⟪x, ζ⟫) • dirDeriv e3 0 (f 0) x +
          Real.fourierChar (-⟪x, ζ⟫) • dirDeriv e3 1 (f 1) x) volume :=
      (hdj_int 0).add (hdj_int 1)
    have h012 := (integral_add h01_int (hdj_int 2)).symm
    rw [Fin.sum_univ_three, h01, h012]
    have hsum3 : ∀ x : R3,
        (Real.fourierChar (-⟪x, ζ⟫) • dirDeriv e3 0 (f 0) x +
          Real.fourierChar (-⟪x, ζ⟫) • dirDeriv e3 1 (f 1) x) +
          Real.fourierChar (-⟪x, ζ⟫) • dirDeriv e3 2 (f 2) x =
        ∑ j : Fin 3, Real.fourierChar (-⟪x, ζ⟫) • dirDeriv e3 j (f j) x :=
      fun x => (Fin.sum_univ_three (fun j : Fin 3 =>
        Real.fourierChar (-⟪x, ζ⟫) • dirDeriv e3 j (f j) x)).symm
    simp_rw [hsum3]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    have hpt : ∑ j : Fin 3, dirDeriv e3 j (f j) x = 0 := by
      have hd : ∀ j : Fin 3,
          dirDeriv e3 j (f j) x = ((dR3 j (fun y => h y i j) x : ℝ) : ℂ) := fun j =>
        dirDeriv_ofReal_eq_dR3 ((hh_cd i j).differentiable one_ne_zero) j x
      simp_rw [hd, ← Complex.ofReal_sum, hdiv x i, Complex.ofReal_zero]
    change ∑ j : Fin 3, Real.fourierChar (-⟪x, ζ⟫) • dirDeriv e3 j (f j) x = 0
    simp_rw [Circle.smul_def, smul_eq_mul, ← Finset.mul_sum]
    rw [hpt, mul_zero]
  have hrel : (2 * Real.pi * Complex.I) *
      (∑ j : Fin 3, 𝓕 (fun z => realAnisoToSymTensor2 h z i j) ζ * (ζ j : ℂ)) = 0 := by
    calc (2 * Real.pi * Complex.I) *
          (∑ j : Fin 3, 𝓕 (fun z => realAnisoToSymTensor2 h z i j) ζ * (ζ j : ℂ))
        = ∑ j : Fin 3, (2 * Real.pi * Complex.I * (ζ j : ℂ)) * 𝓕 (f j) ζ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [f, realAnisoToSymTensor2]; ring
      _ = ∑ j : Fin 3, 𝓕 (dirDeriv e3 j (f j)) ζ := by simp_rw [← hF_deriv]
      _ = 0 := hsum_zero
  have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact (mul_eq_zero.mp hrel).resolve_left hne

/-- Any point outside `boxSetND e3 (3 * R_0)` (`0 < R_0`) has norm strictly larger than `R_0`. -/
lemma norm_gt_of_notMem_three_box_3D {R_0 : ℝ} (hR0 : 0 < R_0) {x : R3}
    (hx : x ∉ boxSetND e3 (3 * R_0)) : R_0 < ‖x‖ := by
  by_contra hle
  replace hle := not_lt.mp hle
  apply hx
  intro j
  rw [inner_e3_right]
  have hj : |x j| ≤ R_0 := (abs_apply_le_norm_R3 x j).trans hle
  obtain ⟨hlo, hhi⟩ := abs_le.mp hj
  exact ⟨by linarith, by linarith⟩

/-- Rescaling bridge `boxFourier3D L g ξ = 𝓕 g ((-(2π)⁻¹) • ξ)` for `g` vanishing outside
`boxSetND e3 L`. -/
lemma boxFourier3D_eq_fourier_rescaled {L : ℝ} {g : R3 → ℂ}
    (hsupp : ∀ x : R3, x ∉ boxSetND e3 L → g x = 0) (ξ : R3) :
    boxFourier3D L g ξ = 𝓕 g ((-(2 * Real.pi)⁻¹ : ℝ) • ξ) := by
  rw [Real.fourier_eq]
  unfold boxFourier3D
  have hind : (boxSetND e3 L).indicator
        (fun x => Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * g x) =
      fun x : R3 => Real.fourierChar (-⟪x, ((-(2 * Real.pi)⁻¹ : ℝ) • ξ)⟫) • g x :=
    funext fun x => by
      by_cases hx : x ∈ boxSetND e3 L
      · rw [Set.indicator_of_mem hx, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
        congr 1; congr 1
        rw [real_inner_smul_right, real_inner_comm x ξ]
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
        push_cast
        field_simp [hpi]
      · rw [Set.indicator_of_notMem hx, hsupp x hx, smul_zero]
  rw [← integral_indicator (measurableSet_boxSetND e3 L), hind]

/-- Trivial uniform box Fourier bound `‖boxFourier3D L g ξ‖ ≤ M_g * L³` for `‖g x‖ ≤ M_g`. -/
lemma norm_boxFourier3D_le_vol {L M_g : ℝ} (hL : 0 < L) (_hMg : 0 ≤ M_g)
    {g : R3 → ℂ} (hg_c : Continuous g) (hg_bd : ∀ x ∈ boxSetND e3 L, ‖g x‖ ≤ M_g) (ξ : R3) :
    ‖boxFourier3D L g ξ‖ ≤ M_g * L ^ 3 := by
  unfold boxFourier3D
  have hvol : (volume (boxSetND e3 L)).toReal = L ^ 3 := by
    have hmp := measurePreserving_boxCoordEquiv e3
    have hpre : volume (boxSetND e3 L) = volume (boxCube 3 L) := by
      rw [← preimage_boxCoordEquiv_boxSetND e3 L]
      exact (hmp.measure_preimage (measurableSet_boxSetND e3 L).nullMeasurableSet).symm
    rw [hpre, volume_boxCube 3 hL.le, ENNReal.toReal_ofReal (by positivity)]
  have hconst : ∫ _x in boxSetND e3 L, M_g = M_g * L ^ 3 := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol]; ring
  rw [← hconst]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hG_c : Continuous (fun x : R3 => Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * g x) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (innerSL ℝ ξ).continuous))).mul hg_c
  refine setIntegral_mono_on (integrableOn_boxSet3DR_3D L hG_c.norm)
    (integrableOn_boxSet3DR_3D L continuous_const) (measurableSet_boxSetND e3 L) fun x hx => ?_
  rw [norm_mul, Complex.norm_exp]
  have hre0 : (Complex.I * (⟪ξ, x⟫ : ℂ)).re = 0 := by
    simp [Complex.mul_re]
  rw [hre0, Real.exp_zero, one_mul]
  exact hg_bd x hx

/-- **Two-Scale End-to-End Disjoint-Patch (`Γ_- × Γ_+`, `Γ_- ∩ Γ_+ = ∅`) 3D Near-Flat Boundary
Rigidity Estimate:**
For ANY bandwidth `R' > 0`, travel-time discrepancy `|riemDist Ω g₁ p q - riemDist Ω g₂ p q| ≤ δ`
across the strictly disjoint antipodal boundary patches `Γ_- × Γ_+` (`Γ_- ∩ Γ_+ = ∅`) bounds the
global `L²(ℝ³)` tensor difference `∑_{i, j} ∫ (h₁_{ij} - h₂_{ij})²` by an explicit two-scale
low-frequency Hadamard + high-frequency `H¹` tail bound! -/
theorem near_flat_disjoint_patch_boundary_rigidity_two_scale_3D
    {R_0 R_Ω η_dir η_cap ε L_grad M_H1 δ R' : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hδ_nn : 0 ≤ δ) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hLg_nn : 0 ≤ L_grad) (hMw_le : (R_Ω * L_grad) * ε ≤ 1 / 2)
    (_hMH1_nn : 0 ≤ M_H1) (hR'_pos : 0 < R')
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {h₁ h₂ : AnisoMatR 3}
    (hh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h₁ z i j))
    (hh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h₂ z i j))
    (hh₁_symm : ∀ z : R3, (h₁ z).IsSymm) (hh₂_symm : ∀ z : R3, (h₂ z).IsSymm)
    (hdiv₁ : IsDivFreeAniso3D h₁) (hdiv₂ : IsDivFreeAniso3D h₂)
    (hsupp₁ : ∀ z : R3, R_0 < ‖z‖ → h₁ z = 0) (hsupp₂ : ∀ z : R3, R_0 < ‖z‖ → h₂ z = 0)
    (hh₁_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₁ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hh₂_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₂ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQ₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 → |fderiv ℝ (rayDirQuad θ h₁) z w| ≤ (L_grad * ε) * ‖w‖)
    (hQ₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 → |fderiv ℝ (rayDirQuad θ h₂) z w| ≤ (L_grad * ε) * ‖w‖)
    (hh₁_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => h₁ y i j) z| ≤ M_H1)
    (hh₂_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => h₂ y i j) z| ≤ M_H1)
    (hpatch_data : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) p q -
        riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) p q| ≤ δ) :
    let α := min (1 / 2 : ℝ) (η_dir / 4)
    let N := Nat.ceil (32 / α)
    let L := 3 * R_0
    let δ_ray := 2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_grad) ^ 2) * ε ^ 2
    let η_eff := (128 * R_0 ^ 2 / α ^ 2) * δ_ray
    let ε_R' := η_eff ^ ((1 / (2 : ℝ)) ^ N) *
      (L ^ 3 * Real.exp (L * R')) ^ (1 - (1 / (2 : ℝ)) ^ N)
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h₁ z i j - h₂ z i j) ^ 2 ≤
      9 * ((R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_H1 ^ 2) / R' ^ 2) := by
  intro α N L δ_ray η_eff ε_R'
  obtain ⟨hdisj, hcap_ray⟩ := disjoint_patch_riemDist_to_rayTransform2_cap_3D
    hR0_pos hR0_core hcap_ap hcap_le hδ_nn hε_nn hε_le hLg_nn hMw_le hθ₀
    hh₁_cd hh₂_cd hh₁_symm hh₂_symm hsupp₁ hsupp₂ hh₁_op hh₂_op hQ₁_lip hQ₂_lip hpatch_data
  refine ⟨hdisj, ?_⟩
  have hR_pos : 0 < R_Ω := by linarith
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_le : α ≤ 1 / 2 := min_le_left _ _
  have hδray_nn : 0 ≤ δ_ray := by dsimp only [δ_ray]; positivity
  have hηeff_nn : 0 ≤ η_eff := by dsimp only [η_eff]; positivity
  let hd : AnisoMatR 3 := fun z => h₁ z - h₂ z
  have hhd_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => hd z i j) := fun i j =>
    (hh₁_cd i j).sub (hh₂_cd i j)
  have hhd_supp : ∀ z : R3, R_0 < ‖z‖ → hd z = 0 := fun z hz => by
    simp [hd, hsupp₁ z hz, hsupp₂ z hz]
  have hhd_div : IsDivFreeAniso3D hd :=
    IsDivFreeAniso3D.sub
      (fun i j => (hh₁_cd i j).differentiable one_ne_zero)
      (fun i j => (hh₂_cd i j).differentiable one_ne_zero)
      hdiv₁ hdiv₂
  have hsol := fourier_solenoidal_of_divFree_3D hR0_pos hhd_cd hhd_supp hhd_div
  let f : SymTensor2 3 := realAnisoToSymTensor2 hd
  have hf_c : ∀ i j : Fin 3, Continuous (fun z => f z i j) := fun i j =>
    Complex.continuous_ofReal.comp (hhd_cd i j).continuous
  have hfsym : ∀ z : R3, (f z).IsSymm := fun z => by
    ext r s
    have h1 : h₁ z s r = h₁ z r s := congrFun (congrFun (hh₁_symm z).eq r) s
    have h2 : h₂ z s r = h₂ z r s := congrFun (congrFun (hh₂_symm z).eq r) s
    change ((h₁ z s r - h₂ z s r : ℝ) : ℂ) = ((h₁ z r s - h₂ z r s : ℝ) : ℂ)
    rw [h1, h2]
  have hf_supp : ∀ z : R3, R_0 < ‖z‖ → f z = 0 := fun z hz => by
    ext r s; simp [f, realAnisoToSymTensor2, hhd_supp z hz]
  obtain ⟨e_perp, he_norm, he_orth⟩ := exists_unit_orth_vec_3D hθ₀
  -- Pointwise bound |hd z i j| ≤ 2 * ε ≤ 1:
  have hhd_le1 : ∀ (z : R3) (i j : Fin 3), ‖f z i j‖ ≤ 1 := fun z i j => by
    have hentry : ∀ (m : AnisoMatR 3),
        (∀ u₁ u₂ : R3, |dotProduct u₁.ofLp ((m z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖) →
        |m z i j| ≤ ε := fun m hm => by
      have h1 := hm (e3 i) (e3 j)
      have h2 : dotProduct (e3 i).ofLp ((m z).mulVec (e3 j).ofLp) = m z i j := by
        simp [e3, Matrix.mulVec, dotProduct]
      rw [h2, e3.orthonormal.1 i, e3.orthonormal.1 j, mul_one, mul_one] at h1
      exact h1
    have h1 := hentry h₁ (hh₁_op z)
    have h2 := hentry h₂ (hh₂_op z)
    change ‖((h₁ z i j - h₂ z i j : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    have htri : |h₁ z i j - h₂ z i j| ≤ |h₁ z i j| + |h₂ z i j| := abs_sub _ _
    linarith
  -- Per-component bound via Hadamard + Plancherel split:
  have hcomp : ∀ i j : Fin 3,
      ∫ z : R3, (h₁ z i j - h₂ z i j) ^ 2 ≤
        (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_H1 ^ 2) / R' ^ 2 := fun i j => by
    let g : R3 → ℂ := fun z => f z i j
    have hg_cd : ContDiff ℝ 1 g := Complex.ofRealCLM.contDiff.comp (hhd_cd i j)
    have hg_box_supp : ∀ x : R3, x ∉ boxSetND e3 L → g x = 0 := fun x hx => by
      have hgt : R_0 < ‖x‖ := norm_gt_of_notMem_three_box_3D hR0_pos hx
      simp [g, hf_supp x hgt]
    set M_exp : ℝ := 1 * L ^ 3 * Real.exp (L * R')
    set δ_belt : ℝ := min η_eff M_exp
    have hMexp_nn : 0 ≤ M_exp := by dsimp only [M_exp]; positivity
    have hδb_nn : 0 ≤ δ_belt := le_min hηeff_nn hMexp_nn
    have hδb_le : δ_belt ≤ M_exp := min_le_right _ _
    have hball : ∀ ζ ∈ Metric.closedBall (R' • e_perp) ((α / 2) * R'),
        ‖boxFourier3D L g ζ‖ ≤ δ_belt := fun ζ hζ => by
      refine le_min ?_ ?_
      · obtain ⟨hζ_ne, hζ_belt⟩ :=
          equatorial_ball_subset_belt_3D hR'_pos hα_pos hα_le hθ₀ he_norm he_orth hζ
        rw [boxFourier3D_eq_fourier_rescaled hg_box_supp ζ]
        set c_pi : ℝ := -(2 * Real.pi)⁻¹
        have hc_abs : |c_pi| = (2 * Real.pi)⁻¹ := by
          dsimp only [c_pi]; rw [abs_neg, abs_of_pos (by positivity)]
        have hc_ne : c_pi ≠ 0 := by
          dsimp only [c_pi]
          exact neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))
        have hζ'_ne : c_pi • ζ ≠ 0 := smul_ne_zero hc_ne hζ_ne
        have hζ'_belt : |⟪c_pi • ζ, θ₀⟫| ≤ α * ‖c_pi • ζ‖ := by
          rw [real_inner_smul_left, abs_mul, norm_smul, Real.norm_eq_abs, hc_abs]
          calc (2 * Real.pi)⁻¹ * |⟪ζ, θ₀⟫|
              ≤ (2 * Real.pi)⁻¹ * (α * ‖ζ‖) :=
                mul_le_mul_of_nonneg_left hζ_belt (by positivity)
            _ = α * ((2 * Real.pi)⁻¹ * ‖ζ‖) := by ring
        exact equatorial_belt_fourier_bound_3D hR0_pos hη_dir_pos hδray_nn hθ₀
          hf_c hfsym hf_supp hsol hcap_ray hζ'_ne hζ'_belt i j
      · calc ‖boxFourier3D L g ζ‖
            ≤ 1 * L ^ 3 := norm_boxFourier3D_le_vol hL_pos zero_le_one hg_cd.continuous
                (fun x _ => hhd_le1 x i j) ζ
          _ ≤ 1 * L ^ 3 * Real.exp (L * R') :=
              le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
    have hprop := equatorial_hadamard_boxFourier_propagation_3D hL_pos zero_le_one hR'_pos
      hα_pos hα_le hδb_nn hδb_le he_norm hg_cd.continuous (fun x _ => hhd_le1 x i j) hball
    have hεR_nn : 0 ≤ ε_R' := by dsimp only [ε_R']; positivity
    have hlow : ∀ ξ : R3, ‖ξ‖ ≤ R' → ‖boxFourier3D L g ξ‖ ≤ ε_R' := fun ξ hξ => by
      have h1 := hprop ξ hξ
      have hθ_nn : (0 : ℝ) ≤ (1 / (2 : ℝ)) ^ N := by positivity
      have hrpow : δ_belt ^ ((1 / (2 : ℝ)) ^ N) ≤ η_eff ^ ((1 / (2 : ℝ)) ^ N) :=
        Real.rpow_le_rpow hδb_nn (min_le_left _ _) hθ_nn
      calc ‖boxFourier3D L g ξ‖
          ≤ δ_belt ^ ((1 / (2 : ℝ)) ^ N) * M_exp ^ (1 - (1 / (2 : ℝ)) ^ N) := h1
        _ ≤ η_eff ^ ((1 / (2 : ℝ)) ^ N) * M_exp ^ (1 - (1 / (2 : ℝ)) ^ N) :=
            mul_le_mul_of_nonneg_right hrpow (by positivity)
        _ = ε_R' := by dsimp only [ε_R', M_exp]; rw [one_mul]
    have hplan := plancherel_box_fourier_split_3D hL_pos hR'_pos hεR_nn hg_cd hg_box_supp hlow
    -- Equality ∫_{R3} (h₁ - h₂)² = ∫_{boxSetND} ‖g‖²:
    have hint_eq : (∫ z : R3, (h₁ z i j - h₂ z i j) ^ 2) =
        ∫ x in boxSetND e3 L, ‖g x‖ ^ 2 := by
      have hpt : ∀ z : R3, (h₁ z i j - h₂ z i j) ^ 2 = ‖g z‖ ^ 2 := fun z => by
        change (h₁ z i j - h₂ z i j) ^ 2 = ‖((h₁ z i j - h₂ z i j : ℝ) : ℂ)‖ ^ 2
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp_rw [hpt]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hg_box_supp x hx, norm_zero, zero_pow two_ne_zero]).symm
    -- Bound H¹ tail ∑_k ∫_{boxSetND} ‖dirDeriv e3 k g x‖² ≤ 12 * L³ * M_H1²:
    have htail : ∑ k : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 k g x‖ ^ 2 ≤
        12 * L ^ 3 * M_H1 ^ 2 := by
      have hvol : (volume (boxSetND e3 L)).toReal = L ^ 3 := by
        have hmp := measurePreserving_boxCoordEquiv e3
        have hpre : volume (boxSetND e3 L) = volume (boxCube 3 L) := by
          rw [← preimage_boxCoordEquiv_boxSetND e3 L]
          exact (hmp.measure_preimage (measurableSet_boxSetND e3 L).nullMeasurableSet).symm
        rw [hpre, volume_boxCube 3 hL_pos.le, ENNReal.toReal_ofReal (by positivity)]
      have hper_k : ∀ k : Fin 3,
          ∫ x in boxSetND e3 L, ‖dirDeriv e3 k g x‖ ^ 2 ≤ 4 * L ^ 3 * M_H1 ^ 2 := fun k => by
        have hdj_c : Continuous (fun x : R3 => ‖dirDeriv e3 k g x‖ ^ 2) :=
          (((ContinuousLinearMap.apply ℝ ℂ (e3 k)).continuous.comp
            (hg_cd.continuous_fderiv one_ne_zero)).norm).pow 2
        have hconst : ∫ _x in boxSetND e3 L, (4 * M_H1 ^ 2) = 4 * L ^ 3 * M_H1 ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol]; ring
        rw [← hconst]
        refine setIntegral_mono_on (integrableOn_boxSet3DR_3D L hdj_c)
          (integrableOn_boxSet3DR_3D L continuous_const) (measurableSet_boxSetND e3 L) fun x _ => ?_
        have hd_eq : dirDeriv e3 k g x =
            ((dR3 k (fun y => h₁ y i j) x - dR3 k (fun y => h₂ y i j) x : ℝ) : ℂ) := by
          have h1 := dirDeriv_ofReal_eq_dR3 ((hhd_cd i j).differentiable one_ne_zero) k x
          have h2 : dR3 k (fun y => hd y i j) x =
              dR3 k (fun y => h₁ y i j) x - dR3 k (fun y => h₂ y i j) x := by
            unfold dR3
            change fderiv ℝ ((fun y => h₁ y i j) - (fun y => h₂ y i j)) x (e3 k) = _
            rw [fderiv_sub ((hh₁_cd i j).differentiable one_ne_zero x)
              ((hh₂_cd i j).differentiable one_ne_zero x), sub_apply]
          dsimp only [g, f, realAnisoToSymTensor2]
          rw [h1, h2]
        rw [hd_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have habs : |dR3 k (fun y => h₁ y i j) x - dR3 k (fun y => h₂ y i j) x| ≤ 2 * M_H1 := by
          calc |dR3 k (fun y => h₁ y i j) x - dR3 k (fun y => h₂ y i j) x|
              ≤ |dR3 k (fun y => h₁ y i j) x| + |dR3 k (fun y => h₂ y i j) x| := abs_sub _ _
            _ ≤ M_H1 + M_H1 := add_le_add (hh₁_d x i j k) (hh₂_d x i j k)
            _ = 2 * M_H1 := by ring
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [sq_abs] at hsq
        linarith [show (2 * M_H1) ^ 2 = 4 * M_H1 ^ 2 by ring]
      calc ∑ k : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 k g x‖ ^ 2
          ≤ ∑ _k : Fin 3, (4 * L ^ 3 * M_H1 ^ 2) := Finset.sum_le_sum fun k _ => hper_k k
        _ = 12 * L ^ 3 * M_H1 ^ 2 := by simp; ring
    rw [hint_eq]
    calc ∫ x in boxSetND e3 L, ‖g x‖ ^ 2
        ≤ (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 +
            (1 / R' ^ 2) * ∑ k : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 k g x‖ ^ 2 := hplan
      _ ≤ (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (1 / R' ^ 2) * (12 * L ^ 3 * M_H1 ^ 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left htail (by positivity))
      _ = (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_H1 ^ 2) / R' ^ 2 := by ring
  calc ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h₁ z i j - h₂ z i j) ^ 2
      ≤ ∑ _i : Fin 3, ∑ _j : Fin 3,
          ((R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_H1 ^ 2) / R' ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcomp i j
    _ = 9 * ((R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_H1 ^ 2) / R' ^ 2) := by
        simp; ring

/-- Elementary exponential-polynomial domination `s³ exp(-c s) ≤ (5 / c)⁵ / s²` for all `s, c > 0`
via `u ≤ 1 + u ≤ exp u` applied to `u = (c / 5) s`. -/
lemma cube_mul_exp_neg_le_inv_sq {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    s ^ 3 * Real.exp (-c * s) ≤ (5 / c) ^ 5 / s ^ 2 := by
  set u : ℝ := (c / 5) * s
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hu_le : u ≤ Real.exp u := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp u)
  have hpow : u ^ 5 ≤ Real.exp (c * s) := by
    calc u ^ 5 ≤ (Real.exp u) ^ 5 := pow_le_pow_left₀ hu_pos.le hu_le 5
      _ = Real.exp ((5 : ℕ) * u) := (Real.exp_nat_mul u 5).symm
      _ = Real.exp (c * s) := by congr 1; dsimp only [u]; push_cast; ring
  have hprod : u ^ 5 * Real.exp (-c * s) ≤ 1 := by
    calc u ^ 5 * Real.exp (-c * s)
        ≤ Real.exp (c * s) * Real.exp (-c * s) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = Real.exp (c * s + (-c * s)) := (Real.exp_add _ _).symm
      _ = 1 := by simp
  rw [le_div_iff₀ (by positivity)]
  have hrew : (s ^ 3 * Real.exp (-c * s)) * s ^ 2 = (5 / c) ^ 5 * (u ^ 5 * Real.exp (-c * s)) := by
    dsimp only [u]
    field_simp [hc.ne']
  rw [hrew]
  exact mul_le_of_le_one_right (by positivity) hprod

/-- **Headline End-to-End Disjoint-Patch (`Γ_- × Γ_+`, `Γ_- ∩ Γ_+ = ∅`) Near-Flat 3D Boundary
Rigidity Quantitative Logarithmic `L²` Stability Theorem:**
Choosing bandwidth `R' = (θ_α / (4 L)) * log(1 / η_eff)` (`θ_α = (1/2)^{⌈32/α⌉}`, `L = 3 R_0`)
proves that for **ALL** `0 < η_eff < 1`, true nonlinear Riemannian boundary distance discrepancy
`|riemDist Ω (I + h₁) p q - riemDist Ω (I + h₂) p q| ≤ δ` across strictly disjoint antipodal caps
`(p, q) ∈ Γ_- × Γ_+` (`Γ_- ∩ Γ_+ = ∅`) satisfies the closed-form logarithmic `L²(ℝ³)` stability law
`∑_{i, j} ∫ (h₁_{ij} - h₂_{ij})² ≤ C_stab / (log(1 / η_eff))²`! -/
theorem near_flat_disjoint_patch_boundary_rigidity_log_stability_3D
    {R_0 R_Ω η_dir η_cap ε L_grad M_H1 δ : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hδ_nn : 0 ≤ δ) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hLg_nn : 0 ≤ L_grad) (hMw_le : (R_Ω * L_grad) * ε ≤ 1 / 2)
    (hMH1_nn : 0 ≤ M_H1)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {h₁ h₂ : AnisoMatR 3}
    (hh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h₁ z i j))
    (hh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h₂ z i j))
    (hh₁_symm : ∀ z : R3, (h₁ z).IsSymm) (hh₂_symm : ∀ z : R3, (h₂ z).IsSymm)
    (hdiv₁ : IsDivFreeAniso3D h₁) (hdiv₂ : IsDivFreeAniso3D h₂)
    (hsupp₁ : ∀ z : R3, R_0 < ‖z‖ → h₁ z = 0) (hsupp₂ : ∀ z : R3, R_0 < ‖z‖ → h₂ z = 0)
    (hh₁_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₁ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hh₂_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₂ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQ₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 → |fderiv ℝ (rayDirQuad θ h₁) z w| ≤ (L_grad * ε) * ‖w‖)
    (hQ₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 → |fderiv ℝ (rayDirQuad θ h₂) z w| ≤ (L_grad * ε) * ‖w‖)
    (hh₁_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => h₁ y i j) z| ≤ M_H1)
    (hh₂_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => h₂ y i j) z| ≤ M_H1)
    (hpatch_data : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) p q -
        riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) p q| ≤ δ)
    (hη_pos : 0 < (128 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_grad) ^ 2) * ε ^ 2))
    (hη_lt1 : (128 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_grad) ^ 2) * ε ^ 2) < 1) :
    let α := min (1 / 2 : ℝ) (η_dir / 4)
    let N := Nat.ceil (32 / α)
    let θ_α := (1 / (2 : ℝ)) ^ N
    let L := 3 * R_0
    let η_eff := (128 * R_0 ^ 2 / α ^ 2) *
      (2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_grad) ^ 2) * ε ^ 2)
    let C_stab := 9 * ((((1 + L ^ 3) ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (10 / (3 * θ_α)) ^ 5 + (192 * L ^ 5 * M_H1 ^ 2) / θ_α ^ 2)
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h₁ z i j - h₂ z i j) ^ 2 ≤
      C_stab / (Real.log (1 / η_eff)) ^ 2 := by
  intro α N θ_α L η_eff C_stab
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hθ_pos : 0 < θ_α := by dsimp only [θ_α]; positivity
  have hθ_le1 : θ_α ≤ 1 := by
    dsimp only [θ_α]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  set s : ℝ := Real.log (1 / η_eff)
  have h1_lt : 1 < 1 / η_eff := one_lt_one_div hη_pos hη_lt1
  have hs_pos : 0 < s := Real.log_pos h1_lt
  set R' : ℝ := (θ_α / (4 * L)) * s
  have hR'_pos : 0 < R' := by dsimp only [R']; positivity
  obtain ⟨hdisj, htwo⟩ := near_flat_disjoint_patch_boundary_rigidity_two_scale_3D
    hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le hδ_nn hε_nn hε_le hLg_nn hMw_le
    hMH1_nn hR'_pos hθ₀ hh₁_cd hh₂_cd hh₁_symm hh₂_symm hdiv₁ hdiv₂ hsupp₁ hsupp₂
    hh₁_op hh₂_op hQ₁_lip hQ₂_lip hh₁_d hh₂_d hpatch_data
  refine ⟨hdisj, ?_⟩
  -- Bound ε_R' ≤ (1 + L^3) * exp(-(3 * θ_α / 4) * s):
  set ε_R' : ℝ := η_eff ^ θ_α * (L ^ 3 * Real.exp (L * R')) ^ (1 - θ_α)
  have hLR' : L * R' = (θ_α / 4) * s := by
    dsimp only [R']; field_simp [hL_pos.ne']
  have hη_eq : η_eff = Real.exp (-s) := by
    dsimp only [s]
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hη_pos]
  have hL3_rpow : (L ^ 3) ^ (1 - θ_α) ≤ 1 + L ^ 3 := by
    have hbase : L ^ 3 ≤ 1 + L ^ 3 := le_add_of_nonneg_left zero_le_one
    have h1 : (L ^ 3) ^ (1 - θ_α) ≤ (1 + L ^ 3) ^ (1 - θ_α) :=
      Real.rpow_le_rpow (by positivity) hbase (by linarith)
    have h2 : (1 + L ^ 3) ^ (1 - θ_α) ≤ (1 + L ^ 3) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [show (0 : ℝ) < L ^ 3 by positivity])
        (by linarith)
    rw [Real.rpow_one] at h2
    exact h1.trans h2
  have hexp_rpow : (Real.exp (L * R')) ^ (1 - θ_α) ≤ Real.exp ((θ_α / 4) * s) := by
    calc (Real.exp (L * R')) ^ (1 - θ_α)
        ≤ (Real.exp (L * R')) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp (by positivity)) (by linarith)
      _ = Real.exp ((θ_α / 4) * s) := by rw [Real.rpow_one, hLR']
  have hε_le_exp : ε_R' ≤ (1 + L ^ 3) * Real.exp (-(3 * θ_α / 4) * s) := by
    dsimp only [ε_R']
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le]
    have hη_pow : η_eff ^ θ_α = Real.exp (-θ_α * s) := by
      rw [hη_eq, ← Real.exp_mul]; congr 1; ring
    rw [hη_pow]
    calc Real.exp (-θ_α * s) * ((L ^ 3) ^ (1 - θ_α) * (Real.exp (L * R')) ^ (1 - θ_α))
        ≤ Real.exp (-θ_α * s) * ((1 + L ^ 3) * Real.exp ((θ_α / 4) * s)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hL3_rpow hexp_rpow (by positivity) (by positivity))
            (Real.exp_pos _).le
      _ = (1 + L ^ 3) * (Real.exp (-θ_α * s) * Real.exp ((θ_α / 4) * s)) := by ring
      _ = (1 + L ^ 3) * Real.exp (-(3 * θ_α / 4) * s) := by
          rw [← Real.exp_add]; congr 2; ring
  have hε_nn : 0 ≤ ε_R' := by dsimp only [ε_R']; positivity
  have hε2_le : ε_R' ^ 2 ≤ (1 + L ^ 3) ^ 2 * Real.exp (-((3 * θ_α / 2) * s)) := by
    calc ε_R' ^ 2 ≤ ((1 + L ^ 3) * Real.exp (-(3 * θ_α / 4) * s)) ^ 2 :=
          pow_le_pow_left₀ hε_nn hε_le_exp 2
      _ = (1 + L ^ 3) ^ 2 * (Real.exp (-(3 * θ_α / 4) * s)) ^ 2 := mul_pow _ _ 2
      _ = (1 + L ^ 3) ^ 2 * Real.exp (-((3 * θ_α / 2) * s)) := by
          congr 1
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  -- Low-frequency term bound via cube_mul_exp_neg_le_inv_sq:
  have hlow_term : (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 ≤
      ((((1 + L ^ 3) ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
        (10 / (3 * θ_α)) ^ 5) / s ^ 2 := by
    have hdom := cube_mul_exp_neg_le_inv_sq hs_pos (c := 3 * θ_α / 2) (by positivity)
    have h5c : 5 / (3 * θ_α / 2) = 10 / (3 * θ_α) := by
      field_simp [hθ_pos.ne']; ring
    rw [h5c] at hdom
    have hR3 : R' ^ 3 / Real.pi ^ 3 = (θ_α ^ 3 / (64 * L ^ 3 * Real.pi ^ 3)) * s ^ 3 := by
      dsimp only [R']; field_simp [hL_pos.ne', Real.pi_ne_zero]; ring
    calc (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2
        ≤ ((θ_α ^ 3 / (64 * L ^ 3 * Real.pi ^ 3)) * s ^ 3) *
            ((1 + L ^ 3) ^ 2 * Real.exp (-(3 * θ_α / 2) * s)) := by
          rw [hR3]
          have hneg : -((3 * θ_α / 2) * s) = -(3 * θ_α / 2) * s := by ring
          rw [← hneg]
          exact mul_le_mul_of_nonneg_left hε2_le (by positivity)
      _ = (((1 + L ^ 3) ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
            (s ^ 3 * Real.exp (-(3 * θ_α / 2) * s)) := by ring
      _ ≤ (((1 + L ^ 3) ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
            ((10 / (3 * θ_α)) ^ 5 / s ^ 2) :=
          mul_le_mul_of_nonneg_left hdom (by positivity)
      _ = ((((1 + L ^ 3) ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
            (10 / (3 * θ_α)) ^ 5) / s ^ 2 := by ring
  have hhigh_term : (12 * L ^ 3 * M_H1 ^ 2) / R' ^ 2 =
      ((192 * L ^ 5 * M_H1 ^ 2) / θ_α ^ 2) / s ^ 2 := by
    dsimp only [R']
    field_simp [hL_pos.ne', hθ_pos.ne', hs_pos.ne']
    ring
  calc ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h₁ z i j - h₂ z i j) ^ 2
      ≤ 9 * ((R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_H1 ^ 2) / R' ^ 2) := htwo
    _ ≤ 9 * (((((1 + L ^ 3) ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
          (10 / (3 * θ_α)) ^ 5) / s ^ 2 +
          ((192 * L ^ 5 * M_H1 ^ 2) / θ_α ^ 2) / s ^ 2) := by
        rw [hhigh_term]
        exact mul_le_mul_of_nonneg_left (add_le_add hlow_term le_rfl) (by norm_num)
    _ = C_stab / s ^ 2 := by dsimp only [C_stab]; ring

/-- **Exact Solenoidal Direction-Cap Uniqueness (`rayTransform2` Agreement on Any Open Cap
`‖θ - θ₀‖ < η_dir` Forces `h₁ = h₂` Pointwise on `ℝ³`):**
If two `C¹` symmetric divergence-free perturbations `h₁, h₂` supported in `closedBall 0 R_0` have
identical transverse `rayTransform2` integrals on an arbitrarily small open direction cap
`‖θ - θ₀‖ < η_dir` (`0 < η_dir`), then `h₁ z = h₂ z` for **every** `z ∈ ℝ³`! -/
theorem disjoint_patch_solenoidal_rayTransform2_uniqueness_3D
    {R_0 η_dir : ℝ} (hR0_pos : 0 < R_0) (hη_dir_pos : 0 < η_dir)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {h₁ h₂ : AnisoMatR 3}
    (hh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h₁ z i j))
    (hh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h₂ z i j))
    (hh₁_symm : ∀ z : R3, (h₁ z).IsSymm) (hh₂_symm : ∀ z : R3, (h₂ z).IsSymm)
    (hdiv₁ : IsDivFreeAniso3D h₁) (hdiv₂ : IsDivFreeAniso3D h₂)
    (hsupp₁ : ∀ z : R3, R_0 < ‖z‖ → h₁ z = 0) (hsupp₂ : ∀ z : R3, R_0 < ‖z‖ → h₂ z = 0)
    (hcap_eq : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      rayTransform2 (realAnisoToSymTensor2 h₁) x θ =
        rayTransform2 (realAnisoToSymTensor2 h₂) x θ) :
    ∀ z : R3, h₁ z = h₂ z := by
  set α : ℝ := min (1 / 2 : ℝ) (η_dir / 4)
  set L : ℝ := 3 * R_0
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_le : α ≤ 1 / 2 := min_le_left _ _
  let hd : AnisoMatR 3 := fun z => h₁ z - h₂ z
  have hhd_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => hd z i j) := fun i j =>
    (hh₁_cd i j).sub (hh₂_cd i j)
  have hhd_supp : ∀ z : R3, R_0 < ‖z‖ → hd z = 0 := fun z hz => by
    simp [hd, hsupp₁ z hz, hsupp₂ z hz]
  have hhd_div : IsDivFreeAniso3D hd :=
    IsDivFreeAniso3D.sub
      (fun i j => (hh₁_cd i j).differentiable one_ne_zero)
      (fun i j => (hh₂_cd i j).differentiable one_ne_zero)
      hdiv₁ hdiv₂
  have hsol := fourier_solenoidal_of_divFree_3D hR0_pos hhd_cd hhd_supp hhd_div
  let f : SymTensor2 3 := realAnisoToSymTensor2 hd
  have hf_c : ∀ i j : Fin 3, Continuous (fun z => f z i j) := fun i j =>
    Complex.continuous_ofReal.comp (hhd_cd i j).continuous
  have hfsym : ∀ z : R3, (f z).IsSymm := fun z => by
    ext r s
    have h1 : h₁ z s r = h₁ z r s := congrFun (congrFun (hh₁_symm z).eq r) s
    have h2 : h₂ z s r = h₂ z r s := congrFun (congrFun (hh₂_symm z).eq r) s
    change ((h₁ z s r - h₂ z s r : ℝ) : ℂ) = ((h₁ z r s - h₂ z r s : ℝ) : ℂ)
    rw [h1, h2]
  have hf_supp : ∀ z : R3, R_0 < ‖z‖ → f z = 0 := fun z hz => by
    ext r s; simp [f, realAnisoToSymTensor2, hhd_supp z hz]
  have hcap_ray0 : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform2 f x θ‖ ≤ 0 := fun θ x hθ hdir hx => by
    have hdiff : rayTransform2 f x θ =
        rayTransform2 (realAnisoToSymTensor2 h₁) x θ -
          rayTransform2 (realAnisoToSymTensor2 h₂) x θ := by
      rw [rayTransform2_realAniso_eq, rayTransform2_realAniso_eq, rayTransform2_realAniso_eq]
      have h1_int : Integrable (fun s : ℝ => rayDirQuad θ h₁ (x + s • θ)) volume := by
        have hcs : HasCompactSupport (fun s : ℝ => rayDirQuad θ h₁ (x + s • θ)) :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R_0) (b := R_0))
            fun s hs => by
              rw [Set.mem_Icc]
              by_contra hout
              have hgt_s : R_0 < |s| := by
                simp only [not_and_or, not_le] at hout
                rcases hout with h1 | h2
                · rw [abs_of_neg (by linarith)]; linarith
                · rw [abs_of_pos (by linarith)]; linarith
              have hnsq : R_0 ^ 2 < ‖x + s • θ‖ ^ 2 := by
                rw [norm_add_smul_orth_sq hθ hx s]
                have hs2 : R_0 ^ 2 < s ^ 2 := by
                  have htmp := pow_lt_pow_left₀ hgt_s hR0_pos.le two_ne_zero
                  rwa [sq_abs] at htmp
                nlinarith [sq_nonneg ‖x‖]
              have hnorm : R_0 < ‖x + s • θ‖ := by
                nlinarith [norm_nonneg (x + s • θ), hR0_pos, hnsq]
              exact hs (by simp [rayDirQuad, hsupp₁ _ hnorm])
        have hc1 : Continuous (fun s : ℝ => rayDirQuad θ h₁ (x + s • θ)) :=
          (contDiff_rayDirQuad (θ := θ) hh₁_cd).continuous.comp
            (continuous_const.add (continuous_id.smul continuous_const))
        exact hc1.integrable_of_hasCompactSupport hcs
      have h2_int : Integrable (fun s : ℝ => rayDirQuad θ h₂ (x + s • θ)) volume := by
        have hcs : HasCompactSupport (fun s : ℝ => rayDirQuad θ h₂ (x + s • θ)) :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R_0) (b := R_0))
            fun s hs => by
              rw [Set.mem_Icc]
              by_contra hout
              have hgt_s : R_0 < |s| := by
                simp only [not_and_or, not_le] at hout
                rcases hout with h1 | h2
                · rw [abs_of_neg (by linarith)]; linarith
                · rw [abs_of_pos (by linarith)]; linarith
              have hnsq : R_0 ^ 2 < ‖x + s • θ‖ ^ 2 := by
                rw [norm_add_smul_orth_sq hθ hx s]
                have hs2 : R_0 ^ 2 < s ^ 2 := by
                  have htmp := pow_lt_pow_left₀ hgt_s hR0_pos.le two_ne_zero
                  rwa [sq_abs] at htmp
                nlinarith [sq_nonneg ‖x‖]
              have hnorm : R_0 < ‖x + s • θ‖ := by
                nlinarith [norm_nonneg (x + s • θ), hR0_pos, hnsq]
              exact hs (by simp [rayDirQuad, hsupp₂ _ hnorm])
        have hc2 : Continuous (fun s : ℝ => rayDirQuad θ h₂ (x + s • θ)) :=
          (contDiff_rayDirQuad (θ := θ) hh₂_cd).continuous.comp
            (continuous_const.add (continuous_id.smul continuous_const))
        exact hc2.integrable_of_hasCompactSupport hcs
      have hpt : (fun s : ℝ => rayDirQuad θ hd (x + s • θ)) =
          fun s => rayDirQuad θ h₁ (x + s • θ) - rayDirQuad θ h₂ (x + s • θ) :=
        funext fun s => by
          unfold rayDirQuad hd
          simp [Matrix.sub_mulVec, dotProduct_sub]
      rw [hpt, integral_sub h1_int h2_int, Complex.ofReal_sub]
    rw [hdiff, hcap_eq θ x hθ hdir hx, sub_self, norm_zero]
  obtain ⟨e_perp, he_norm, he_orth⟩ := exists_unit_orth_vec_3D hθ₀
  have hentry_zero : ∀ (i j : Fin 3) (z : R3), h₁ z i j = h₂ z i j := fun i j => by
    let g : R3 → ℂ := fun z => f z i j
    have hg_cd : ContDiff ℝ 1 g := Complex.ofRealCLM.contDiff.comp (hhd_cd i j)
    have hg_box_supp : ∀ x : R3, x ∉ boxSetND e3 L → g x = 0 := fun x hx => by
      simp [g, hf_supp x (norm_gt_of_notMem_three_box_3D hR0_pos hx)]
    obtain ⟨Mg_raw, hMg_raw⟩ :=
      (isCompact_closedBall (0 : R3) (Real.sqrt 3 * (L / 2))).exists_bound_of_continuousOn
        hg_cd.continuous.continuousOn
    set Mg : ℝ := max Mg_raw 0
    have hMg_nn : 0 ≤ Mg := le_max_right _ _
    have hg_bd : ∀ x ∈ boxSetND e3 L, ‖g x‖ ≤ Mg := fun x hx => by
      have hmem : x ∈ Metric.closedBall (0 : R3) (Real.sqrt 3 * (L / 2)) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact norm_le_sqrt3_half_L_of_mem_3D hL_pos hx
      exact (hMg_raw x hmem).trans (le_max_left _ _)
    set C_tail : ℝ := ∑ k : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 k g x‖ ^ 2
    have hCtail_nn : 0 ≤ C_tail :=
      Finset.sum_nonneg fun k _ => setIntegral_nonneg (measurableSet_boxSetND e3 L)
        fun _ _ => sq_nonneg _
    have hfor_R' : ∀ R' : ℝ, 0 < R' →
        ∫ x in boxSetND e3 L, ‖g x‖ ^ 2 ≤ (1 / R' ^ 2) * C_tail := fun R' hR' => by
      have hball0 : ∀ ζ ∈ Metric.closedBall (R' • e_perp) ((α / 2) * R'),
          ‖boxFourier3D L g ζ‖ ≤ 0 := fun ζ hζ => by
        obtain ⟨hζ_ne, hζ_belt⟩ :=
          equatorial_ball_subset_belt_3D hR' hα_pos hα_le hθ₀ he_norm he_orth hζ
        rw [boxFourier3D_eq_fourier_rescaled hg_box_supp ζ]
        set c_pi : ℝ := -(2 * Real.pi)⁻¹
        have hc_abs : |c_pi| = (2 * Real.pi)⁻¹ := by
          dsimp only [c_pi]; rw [abs_neg, abs_of_pos (by positivity)]
        have hc_ne : c_pi ≠ 0 :=
          neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))
        have hζ'_belt : |⟪c_pi • ζ, θ₀⟫| ≤ α * ‖c_pi • ζ‖ := by
          rw [real_inner_smul_left, abs_mul, norm_smul, Real.norm_eq_abs, hc_abs]
          calc (2 * Real.pi)⁻¹ * |⟪ζ, θ₀⟫|
              ≤ (2 * Real.pi)⁻¹ * (α * ‖ζ‖) :=
                mul_le_mul_of_nonneg_left hζ_belt (by positivity)
            _ = α * ((2 * Real.pi)⁻¹ * ‖ζ‖) := by ring
        have hb := equatorial_belt_fourier_bound_3D hR0_pos hη_dir_pos le_rfl hθ₀
          hf_c hfsym hf_supp hsol hcap_ray0 (smul_ne_zero hc_ne hζ_ne) hζ'_belt i j
        simpa using hb
      have hprop0 := equatorial_hadamard_boxFourier_propagation_3D hL_pos hMg_nn hR'
        hα_pos hα_le le_rfl (by positivity) he_norm hg_cd.continuous hg_bd hball0
      have hlow0 : ∀ ξ : R3, ‖ξ‖ ≤ R' → ‖boxFourier3D L g ξ‖ ≤ 0 := fun ξ hξ => by
        have h1 := hprop0 ξ hξ
        have hθ_ne : ((1 / (2 : ℝ)) ^ Nat.ceil (32 / α)) ≠ 0 := by positivity
        rw [Real.zero_rpow hθ_ne, zero_mul] at h1
        exact h1
      have hplan := plancherel_box_fourier_split_3D hL_pos hR' le_rfl hg_cd hg_box_supp hlow0
      simpa [C_tail] using hplan
    have hint_zero : ∫ z : R3, ‖g z‖ ^ 2 = 0 := by
      have hbox_eq : ∫ z : R3, ‖g z‖ ^ 2 = ∫ x in boxSetND e3 L, ‖g x‖ ^ 2 :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [hg_box_supp x hx, norm_zero, zero_pow two_ne_zero]).symm
      rw [hbox_eq]
      set I := ∫ x in boxSetND e3 L, ‖g x‖ ^ 2
      have hI_nn : 0 ≤ I :=
        setIntegral_nonneg (measurableSet_boxSetND e3 L) fun _ _ => sq_nonneg _
      by_contra hne
      have hI_pos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hne)
      set R' : ℝ := Real.sqrt (C_tail / I) + 1
      have hR'_pos : 0 < R' := by dsimp only [R']; positivity
      have hbd := hfor_R' R' hR'_pos
      have hR'2_gt : C_tail / I < R' ^ 2 := by
        have h1 : Real.sqrt (C_tail / I) < R' := by dsimp only [R']; linarith
        calc C_tail / I = (Real.sqrt (C_tail / I)) ^ 2 :=
              (Real.sq_sqrt (by positivity)).symm
          _ < R' ^ 2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
      have hlt : (1 / R' ^ 2) * C_tail < I := by
        rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
        have hmul := (div_lt_iff₀ hI_pos).mp hR'2_gt
        linarith [mul_comm I (R' ^ 2)]
      linarith
    have hg2_int : Integrable (fun z : R3 => ‖g z‖ ^ 2) volume := by
      have hcs : HasCompactSupport (fun z : R3 => ‖g z‖ ^ 2) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
          fun z hz => by
            rw [Metric.mem_closedBall, dist_zero_right]
            by_contra hgt
            exact hz (by simp [g, hf_supp z (not_le.mp hgt)])
      exact (hg_cd.continuous.norm.pow 2).integrable_of_hasCompactSupport hcs
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun z => sq_nonneg ‖g z‖) hg2_int).mp hint_zero
    have hpt_eq : (fun z : R3 => ‖g z‖ ^ 2) = fun _ => (0 : ℝ) :=
      (hg_cd.continuous.norm.pow 2).ae_eq_iff_eq volume continuous_const |>.mp hae
    intro z
    have hz0 : ‖((h₁ z i j - h₂ z i j : ℝ) : ℂ)‖ ^ 2 = 0 := congrFun hpt_eq z
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hz0
    have hz1 : h₁ z i j - h₂ z i j = 0 := sq_eq_zero_iff.mp hz0
    linarith
  intro z
  ext i j
  exact hentry_zero i j z

/-! ## Section 4: Non-Vacuous `C^∞_c(B(0, R_0))` Divergence-Free Airy Stress-Tensor Witness -/

/-- Smooth radial cutoff `χ_{R_0}(z) = smoothTransition (((3 R_0 / 4)² - ∑_k z_k²) / (R_0² / 2))`:
identically `1` on `‖z‖ ≤ R_0 / 4` and identically `0` on `‖z‖ ≥ 3 * R_0 / 4`! -/
noncomputable def airyCutoff3D (R_0 : ℝ) (z : R3) : ℝ :=
  Real.smoothTransition (((3 * R_0 / 4) ^ 2 - ∑ k : Fin 3, (z k) ^ 2) / (R_0 ^ 2 / 2))

/-- Airy scalar potential `Φ_{R_0, c}(z) = c * (1 + z_1²) * airyCutoff3D R_0 z`. -/
noncomputable def airyPotential3D (R_0 c : ℝ) (z : R3) : ℝ :=
  c * (1 + (z 1) ^ 2) * airyCutoff3D R_0 z

/-- 2D-in-3D Airy stress tensor `H(Φ)`:
`H_{00} = ∂₁² Φ`, `H_{01} = H_{10} = -∂₀ ∂₁ Φ`, `H_{11} = ∂₀² Φ`, `H_{i2} = H_{2j} = 0`. -/
noncomputable def airyStressTensor3D (Φ : R3 → ℝ) (z : R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j =>
    if i = 0 ∧ j = 0 then dR3 1 (dR3 1 Φ) z
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -dR3 0 (dR3 1 Φ) z
    else if i = 1 ∧ j = 1 then dR3 0 (dR3 0 Φ) z
    else 0

lemma airyStressTensor3D_isSymm (Φ : R3 → ℝ) (z : R3) :
    (airyStressTensor3D Φ z).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [airyStressTensor3D]

lemma contDiff_nat_dR3 {m : ℕ} (k : Fin 3) {g : R3 → ℝ}
    (hg : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) g) :
    ContDiff ℝ ((m : ℕ) : ℕ∞) (dR3 k g) := by
  unfold dR3
  have hf1 : ContDiff ℝ ((m : ℕ) : ℕ∞) (fderiv ℝ g) := (contDiff_succ_iff_fderiv.mp hg).2.2
  exact (ContinuousLinearMap.apply ℝ ℝ (e3 k)).contDiff.comp hf1

/-- Second-order Schwarz symmetry `∂_j (∂_k g) = ∂_k (∂_j g)` for any `C²` function `g : R3 → ℝ`. -/
lemma dR3_comm_of_contDiff_two {g : R3 → ℝ} (hg : ContDiff ℝ (2 : ℕ∞) g)
    (j k : Fin 3) (z : R3) :
    dR3 j (dR3 k g) z = dR3 k (dR3 j g) z := by
  have hf1 : ContDiff ℝ ((1 : ℕ) : ℕ∞) (fderiv ℝ g) :=
    (contDiff_succ_iff_fderiv.mp (hg : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) g)).2.2
  have heval : ∀ r s : Fin 3,
      dR3 r (dR3 s g) z = (fderiv ℝ (fderiv ℝ g) z (e3 r)) (e3 s) := fun r s => by
    unfold dR3
    have hfd : HasFDerivAt (fun y : R3 => fderiv ℝ g y (e3 s))
        ((ContinuousLinearMap.apply ℝ ℝ (e3 s)).comp (fderiv ℝ (fderiv ℝ g) z)) z :=
      (ContinuousLinearMap.apply ℝ ℝ (e3 s)).hasFDerivAt.comp z
        (hf1.differentiable one_ne_zero z).hasFDerivAt
    rw [hfd.fderiv]
    rfl
  rw [heval j k, heval k j]
  have hsym := (hg.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)
  exact hsym (e3 j) (e3 k)

/-- **Exact Divergence-Free Property (`IsDivFreeAniso3D (airyStressTensor3D Φ)`) for Any `C³`
Potential `Φ`:**
Row `0` cancels `∂₀(∂₁² Φ) - ∂₁(∂₀ ∂₁ Φ) = 0` via Schwarz symmetry of `∂₁ Φ`, and Row `1` cancels
`-∂₀(∂₀ ∂₁ Φ) + ∂₁(∂₀² Φ) = 0` via Schwarz symmetry of `Φ` and `∂₀ Φ`! -/
theorem isDivFreeAniso3D_airyStressTensor3D {Φ : R3 → ℝ} (hΦ : ContDiff ℝ (3 : ℕ∞) Φ) :
    IsDivFreeAniso3D (airyStressTensor3D Φ) := by
  have hΦ2 : ContDiff ℝ (2 : ℕ∞) Φ := hΦ.of_le (by norm_num)
  have hd0_cd2 : ContDiff ℝ (2 : ℕ∞) (dR3 0 Φ) :=
    contDiff_nat_dR3 (m := 2) 0 (hΦ : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) Φ)
  have hd1_cd2 : ContDiff ℝ (2 : ℕ∞) (dR3 1 Φ) :=
    contDiff_nat_dR3 (m := 2) 1 (hΦ : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) Φ)
  have hd01_cd1 : ContDiff ℝ (1 : ℕ∞) (dR3 0 (dR3 1 Φ)) :=
    contDiff_nat_dR3 (m := 1) 0 (hd1_cd2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)
  have hd_neg : ∀ (k : Fin 3) (z : R3),
      dR3 k (fun y => -dR3 0 (dR3 1 Φ) y) z = -dR3 k (dR3 0 (dR3 1 Φ)) z := fun k z => by
    change fderiv ℝ (-(dR3 0 (dR3 1 Φ))) z (e3 k) =
      -(fderiv ℝ (dR3 0 (dR3 1 Φ)) z (e3 k))
    have hfd : fderiv ℝ (-(dR3 0 (dR3 1 Φ))) z = -fderiv ℝ (dR3 0 (dR3 1 Φ)) z :=
      ((hd01_cd1.differentiable one_ne_zero z).hasFDerivAt.neg).fderiv
    rw [hfd, neg_apply]
  intro z i
  rw [Fin.sum_univ_three]
  have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi_cases with rfl | rfl | rfl
  · -- Row 0: ∂₀(∂₁² Φ) + ∂₁(-∂₀ ∂₁ Φ) + 0 = 0
    have h00 : (fun y => airyStressTensor3D Φ y 0 0) = dR3 1 (dR3 1 Φ) :=
      funext fun y => by simp [airyStressTensor3D]
    have h01 : (fun y => airyStressTensor3D Φ y 0 1) = fun y => -dR3 0 (dR3 1 Φ) y :=
      funext fun y => by simp [airyStressTensor3D]
    have h02 : (fun y => airyStressTensor3D Φ y 0 2) = fun _ => 0 :=
      funext fun y => by simp [airyStressTensor3D]
    rw [h00, h01, h02, hd_neg 1 z]
    have hz2 : dR3 2 (fun _ : R3 => (0 : ℝ)) z = 0 := by unfold dR3; simp
    rw [hz2, add_zero, dR3_comm_of_contDiff_two hd1_cd2 0 1 z, add_neg_cancel]
  · -- Row 1: ∂₀(-∂₀ ∂₁ Φ) + ∂₁(∂₀² Φ) + 0 = 0
    have h10 : (fun y => airyStressTensor3D Φ y 1 0) = fun y => -dR3 0 (dR3 1 Φ) y :=
      funext fun y => by simp [airyStressTensor3D]
    have h11 : (fun y => airyStressTensor3D Φ y 1 1) = dR3 0 (dR3 0 Φ) :=
      funext fun y => by simp [airyStressTensor3D]
    have h12 : (fun y => airyStressTensor3D Φ y 1 2) = fun _ => 0 :=
      funext fun y => by simp [airyStressTensor3D]
    rw [h10, h11, h12, hd_neg 0 z]
    have hz2 : dR3 2 (fun _ : R3 => (0 : ℝ)) z = 0 := by unfold dR3; simp
    have hfun_comm : dR3 0 (dR3 1 Φ) = dR3 1 (dR3 0 Φ) :=
      funext fun y => dR3_comm_of_contDiff_two hΦ2 0 1 y
    rw [hz2, add_zero, hfun_comm, dR3_comm_of_contDiff_two hd0_cd2 0 1 z, neg_add_cancel]
  · -- Row 2: 0 + 0 + 0 = 0
    have h20 : (fun y => airyStressTensor3D Φ y 2 0) = fun _ => 0 :=
      funext fun y => by simp [airyStressTensor3D]
    have h21 : (fun y => airyStressTensor3D Φ y 2 1) = fun _ => 0 :=
      funext fun y => by simp [airyStressTensor3D]
    have h22 : (fun y => airyStressTensor3D Φ y 2 2) = fun _ => 0 :=
      funext fun y => by simp [airyStressTensor3D]
    rw [h20, h21, h22]
    unfold dR3; simp

lemma contDiff_airyPotential3D (R_0 c : ℝ) (m : ℕ) :
    ContDiff ℝ ((m : ℕ) : ℕ∞) (airyPotential3D R_0 c) := by
  have hproj : ∀ k : Fin 3, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z : R3 => z k) := fun k =>
    (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff
  have hsum : ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z : R3 => ∑ k : Fin 3, (z k) ^ 2) :=
    contDiff_finsetSum3D Finset.univ fun k _ => (hproj k).pow 2
  have hcut : ContDiff ℝ ((m : ℕ) : ℕ∞) (airyCutoff3D R_0) := by
    unfold airyCutoff3D
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hsum).div_const _)
  unfold airyPotential3D
  exact (contDiff_const.mul (contDiff_const.add ((hproj 1).pow 2))).mul hcut

lemma contDiff_airyStressTensor3D (R_0 c : ℝ) (m : ℕ) (i j : Fin 3) :
    ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => airyStressTensor3D (airyPotential3D R_0 c) z i j) := by
  have hΦ2 := contDiff_airyPotential3D R_0 c (m + 2)
  have hd0 := contDiff_nat_dR3 (m := m + 1) 0 hΦ2
  have hd1 := contDiff_nat_dR3 (m := m + 1) 1 hΦ2
  have hd11 := contDiff_nat_dR3 (m := m) 1 hd1
  have hd01 := contDiff_nat_dR3 (m := m) 0 hd1
  have hd00 := contDiff_nat_dR3 (m := m) 0 hd0
  fin_cases i <;> fin_cases j
  · simpa [airyStressTensor3D] using hd11
  · simpa [airyStressTensor3D] using hd01.neg
  · simpa [airyStressTensor3D] using (contDiff_const : ContDiff ℝ _ fun _ : R3 => (0 : ℝ))
  · simpa [airyStressTensor3D] using hd01.neg
  · simpa [airyStressTensor3D] using hd00
  · simpa [airyStressTensor3D] using (contDiff_const : ContDiff ℝ _ fun _ : R3 => (0 : ℝ))
  · simpa [airyStressTensor3D] using (contDiff_const : ContDiff ℝ _ fun _ : R3 => (0 : ℝ))
  · simpa [airyStressTensor3D] using (contDiff_const : ContDiff ℝ _ fun _ : R3 => (0 : ℝ))
  · simpa [airyStressTensor3D] using (contDiff_const : ContDiff ℝ _ fun _ : R3 => (0 : ℝ))

lemma airyStressTensor3D_eq_zero_of_ge {R_0 c : ℝ} (hR0 : 0 < R_0) {z : R3}
    (hz : 7 * R_0 / 8 ≤ ‖z‖) :
    airyStressTensor3D (airyPotential3D R_0 c) z = 0 := by
  let U : Set R3 := {w : R3 | 3 * R_0 / 4 < ‖w‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hΦ_zero : ∀ w ∈ U, airyPotential3D R_0 c w = 0 := fun w hw => by
    have hgt : 3 * R_0 / 4 < ‖w‖ := hw
    have hcut0 : airyCutoff3D R_0 w = 0 := by
      unfold airyCutoff3D
      apply Real.smoothTransition.zero_of_nonpos
      rw [ ← norm_sq_R3_eq_sum]
      have hden : 0 < R_0 ^ 2 / 2 := by positivity
      rw [div_nonpos_iff]
      right
      refine ⟨?_, hden.le⟩
      have hsq : (3 * R_0 / 4) ^ 2 < ‖w‖ ^ 2 :=
        pow_lt_pow_left₀ hgt (by positivity) two_ne_zero
      linarith
    simp [airyPotential3D, hcut0]
  have hd1_zero : ∀ (k : Fin 3), ∀ w ∈ U, dR3 k (airyPotential3D R_0 c) w = 0 := fun k w hw => by
    have hev : airyPotential3D R_0 c =ᶠ[𝓝 w] (fun _ : R3 => (0 : ℝ)) :=
      Filter.eventually_of_mem (hU_open.mem_nhds hw) hΦ_zero
    unfold dR3
    rw [hev.fderiv_eq]
    simp
  have hd2_zero : ∀ j k : Fin 3, dR3 j (dR3 k (airyPotential3D R_0 c)) z = 0 := fun j k => by
    have hzU : z ∈ U := by
      change 3 * R_0 / 4 < ‖z‖
      linarith
    have hev : dR3 k (airyPotential3D R_0 c) =ᶠ[𝓝 z] (fun _ : R3 => (0 : ℝ)) :=
      Filter.eventually_of_mem (hU_open.mem_nhds hzU) (hd1_zero k)
    change fderiv ℝ (dR3 k (airyPotential3D R_0 c)) z (e3 j) = 0
    rw [hev.fderiv_eq]
    simp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [airyStressTensor3D, hd2_zero]

lemma airyStressTensor3D_origin_00 {R_0 : ℝ} (hR0 : 0 < R_0) (c : ℝ) :
    airyStressTensor3D (airyPotential3D R_0 c) 0 0 0 = 2 * c := by
  simp only [airyStressTensor3D, and_self, ↓reduceIte]
  let V : Set R3 := Metric.ball (0 : R3) (R_0 / 4)
  let π₁ : R3 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 3)
  let P : R3 → ℝ := fun w => c * (1 + π₁ w * π₁ w)
  have hΦ_eq_P : ∀ w ∈ V, airyPotential3D R_0 c w = P w := fun w hw => by
    have hnw : ‖w‖ < R_0 / 4 := by simpa [V, Metric.mem_ball, dist_zero_right] using hw
    have hcut1 : airyCutoff3D R_0 w = 1 := by
      unfold airyCutoff3D
      apply Real.smoothTransition.one_of_one_le
      rw [← norm_sq_R3_eq_sum]
      have hden : 0 < R_0 ^ 2 / 2 := by positivity
      rw [one_le_div hden]
      have hsq : ‖w‖ ^ 2 ≤ (R_0 / 4) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg w) hnw.le 2
      linarith
    dsimp only [airyPotential3D, P, π₁]
    rw [hcut1, mul_one]
    simp [EuclideanSpace.proj, sq]
  have hdP : ∀ w : R3, dR3 1 P w = (2 * c) * π₁ w := fun w => by
    unfold dR3
    have hmul : HasFDerivAt (fun y : R3 => π₁ y * π₁ y) (π₁ w • π₁ + π₁ w • π₁) w :=
      π₁.hasFDerivAt.mul π₁.hasFDerivAt
    have hf : HasFDerivAt P (c • (π₁ w • π₁ + π₁ w • π₁)) w :=
      (hmul.const_add (1 : ℝ)).const_smul c
    rw [hf.fderiv]
    have hπe : π₁ (e3 1) = 1 := by simp [π₁, EuclideanSpace.proj, e3]
    simp only [smul_apply, add_apply, hπe, smul_eq_mul, mul_one]
    ring
  have hd1_eq : ∀ w ∈ V, dR3 1 (airyPotential3D R_0 c) w = (2 * c) * π₁ w := fun w hw => by
    have hev : airyPotential3D R_0 c =ᶠ[𝓝 w] P :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) hΦ_eq_P
    change fderiv ℝ (airyPotential3D R_0 c) w (e3 1) = (2 * c) * π₁ w
    rw [hev.fderiv_eq]
    exact hdP w
  have h0V : (0 : R3) ∈ V := Metric.mem_ball_self (by positivity)
  have hev0 : dR3 1 (airyPotential3D R_0 c) =ᶠ[𝓝 (0 : R3)] (fun w => ((2 * c) • π₁) w) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds h0V) fun w hw => by
      simpa using hd1_eq w hw
  change fderiv ℝ (dR3 1 (airyPotential3D R_0 c)) 0 (e3 1) = 2 * c
  rw [hev0.fderiv_eq, ((2 * c) • π₁).fderiv]
  have hπe : π₁ (e3 1) = 1 := by simp [π₁, EuclideanSpace.proj, e3]
  simp only [smul_apply, hπe, smul_eq_mul, mul_one]

/-- **Concrete Non-Vacuous `C^∞_c(B(0, R_0))` Divergence-Free Near-Flat Metric Perturbation
Witness:**
For ANY core radius `0 < R_0`, domain radius `3 * R_0 ≤ R_Ω`, and near-flat threshold
`0 < ε ≤ 1 / 4`, there exists an explicit `C^∞` non-zero (`h_wit 0 ≠ 0`) symmetric, compactly
supported (`∀ z, R_0 < ‖z‖ → h_wit z = 0`), divergence-free (`IsDivFreeAniso3D h_wit`) metric
perturbation `h_wit : AnisoMatR 3` together with constants `L_grad ≥ 0` and `M_H1 ≥ 0` satisfying
**EVERY** calibration, operator-norm, ray-Lipschitz, and `H¹` hypothesis of Rung 1 & Rung 2! -/
theorem concrete_solenoidal_metric_perturbation_witness_3D
    {R_0 R_Ω ε : ℝ} (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    (hε_pos : 0 < ε) (_hε_le : ε ≤ 1 / 4) :
    ∃ (h_wit : AnisoMatR 3) (L_grad M_H1 : ℝ),
      0 ≤ L_grad ∧
      (R_Ω * L_grad) * ε ≤ 1 / 2 ∧
      0 ≤ M_H1 ∧
      (∀ (m : ℕ) (i j : Fin 3), ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => h_wit z i j)) ∧
      (∀ z : R3, (h_wit z).IsSymm) ∧
      IsDivFreeAniso3D h_wit ∧
      (∀ z : R3, R_0 < ‖z‖ → h_wit z = 0) ∧
      h_wit 0 0 0 ≠ 0 ∧
      (∀ (z u₁ u₂ : R3),
        |dotProduct u₁.ofLp ((h_wit z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖) ∧
      (∀ (θ z w : R3), ‖θ‖ = 1 →
        |fderiv ℝ (rayDirQuad θ h_wit) z w| ≤ (L_grad * ε) * ‖w‖) ∧
      (∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => h_wit y i j) z| ≤ M_H1) := by
  have hR_pos : 0 < R_Ω := by linarith
  let H₁ : AnisoMatR 3 := airyStressTensor3D (airyPotential3D R_0 1)
  have hH₁_cd : ∀ (m : ℕ) (i j : Fin 3), ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => H₁ z i j) :=
    contDiff_airyStressTensor3D R_0 1
  have hH₁_zero : ∀ z : R3, 7 * R_0 / 8 ≤ ‖z‖ → H₁ z = 0 :=
    fun z hz => airyStressTensor3D_eq_zero_of_ge hR0_pos hz
  have hH₁_fd_zero : ∀ (i j : Fin 3) (z : R3), R_0 < ‖z‖ →
      fderiv ℝ (fun y => H₁ y i j) z = 0 := fun i j z hz => by
    let W : Set R3 := {w : R3 | 7 * R_0 / 8 < ‖w‖}
    have hW_open : IsOpen W := isOpen_lt continuous_const continuous_norm
    have hzW : z ∈ W := by change 7 * R_0 / 8 < ‖z‖; linarith
    have hev : (fun y => H₁ y i j) =ᶠ[𝓝 z] (fun _ : R3 => (0 : ℝ)) :=
      Filter.eventually_of_mem (hW_open.mem_nhds hzW) fun w hw => by
        have hw' : 7 * R_0 / 8 ≤ ‖w‖ := le_of_lt hw
        simp [hH₁_zero w hw']
    rw [hev.fderiv_eq]; simp
  -- Global uniform bounds B_0 > 0 and B_1 > 0 on H₁ and its gradient via compactness of closedBall:
  let S₀ : R3 → ℝ := fun z => ∑ i : Fin 3, ∑ j : Fin 3, |H₁ z i j|
  let S₁ : R3 → ℝ := fun z => ∑ i : Fin 3, ∑ j : Fin 3, ‖fderiv ℝ (fun y => H₁ y i j) z‖
  have hS₀_c : Continuous S₀ :=
    continuous_finsetSum3D Finset.univ fun i _ =>
      continuous_finsetSum3D Finset.univ fun j _ => (hH₁_cd 0 i j).continuous.abs
  have hS₁_c : Continuous S₁ :=
    continuous_finsetSum3D Finset.univ fun i _ =>
      continuous_finsetSum3D Finset.univ fun j _ =>
        ((hH₁_cd 1 i j).continuous_fderiv one_ne_zero).norm
  obtain ⟨M₀_raw, hM₀_raw⟩ :=
    (isCompact_closedBall (0 : R3) R_0).exists_bound_of_continuousOn hS₀_c.continuousOn
  obtain ⟨M₁_raw, hM₁_raw⟩ :=
    (isCompact_closedBall (0 : R3) R_0).exists_bound_of_continuousOn hS₁_c.continuousOn
  set B₀ : ℝ := max M₀_raw 0 + 1
  set B₁ : ℝ := max M₁_raw 0 + 1
  have hB₀_pos : 0 < B₀ := by dsimp only [B₀]; positivity
  have hB₁_pos : 0 < B₁ := by dsimp only [B₁]; positivity
  have hS₀_le : ∀ z : R3, S₀ z ≤ B₀ := fun z => by
    by_cases hz : ‖z‖ ≤ R_0
    · have hmem : z ∈ Metric.closedBall (0 : R3) R_0 := by
        rwa [Metric.mem_closedBall, dist_zero_right]
      have h1 := hM₀_raw z hmem
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => abs_nonneg _)] at h1
      have hmax : S₀ z ≤ max M₀_raw 0 := h1.trans (le_max_left _ _)
      dsimp only [B₀]; linarith
    · replace hz := not_le.mp hz
      have hz' : 7 * R_0 / 8 ≤ ‖z‖ := by linarith
      have h0 : S₀ z = 0 := by simp [S₀, hH₁_zero z hz']
      rw [h0]; exact hB₀_pos.le
  have hS₁_le : ∀ z : R3, S₁ z ≤ B₁ := fun z => by
    by_cases hz : ‖z‖ ≤ R_0
    · have hmem : z ∈ Metric.closedBall (0 : R3) R_0 := by
        rwa [Metric.mem_closedBall, dist_zero_right]
      have h1 := hM₁_raw z hmem
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => norm_nonneg _)] at h1
      have hmax : S₁ z ≤ max M₁_raw 0 := h1.trans (le_max_left _ _)
      dsimp only [B₁]; linarith
    · replace hz := not_le.mp hz
      have h0 : S₁ z = 0 := by simp [S₁, hH₁_fd_zero _ _ z hz]
      rw [h0]; exact hB₁_pos.le
  -- Choose positive scale c > 0:
  set c : ℝ := min (ε / B₀) (1 / (2 * (R_Ω + 1) * B₁))
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  have hc_B₀ : c * B₀ ≤ ε := by
    calc c * B₀ ≤ (ε / B₀) * B₀ := mul_le_mul_of_nonneg_right (min_le_left _ _) hB₀_pos.le
      _ = ε := div_mul_cancel₀ ε hB₀_pos.ne'
  have hc_B₁ : R_Ω * (c * B₁) ≤ 1 / 2 := by
    have h1 : c * B₁ ≤ 1 / (2 * (R_Ω + 1)) := by
      calc c * B₁ ≤ (1 / (2 * (R_Ω + 1) * B₁)) * B₁ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hB₁_pos.le
        _ = 1 / (2 * (R_Ω + 1)) := by field_simp [hB₁_pos.ne', (by positivity : 0 < R_Ω + 1).ne']
    calc R_Ω * (c * B₁) ≤ R_Ω * (1 / (2 * (R_Ω + 1))) :=
          mul_le_mul_of_nonneg_left h1 hR_pos.le
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  let h_wit : AnisoMatR 3 := fun z => c • H₁ z
  set L_grad : ℝ := (c * B₁) / ε
  set M_H1 : ℝ := c * B₁
  have hLg_ε : L_grad * ε = c * B₁ := div_mul_cancel₀ (c * B₁) hε_pos.ne'
  refine ⟨h_wit, L_grad, M_H1, by dsimp only [L_grad]; positivity, ?_,
    by dsimp only [M_H1]; positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc (R_Ω * L_grad) * ε = R_Ω * (L_grad * ε) := mul_assoc _ _ _
      _ = R_Ω * (c * B₁) := by rw [hLg_ε]
      _ ≤ 1 / 2 := hc_B₁
  · intro m i j
    change ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => c * H₁ z i j)
    exact contDiff_const.mul (hH₁_cd m i j)
  · intro z
    ext i j
    have hsym : H₁ z j i = H₁ z i j :=
      congrFun (congrFun (airyStressTensor3D_isSymm _ z).eq i) j
    change c * H₁ z j i = c * H₁ z i j
    rw [hsym]
  · intro z i
    have hdiv₁ : IsDivFreeAniso3D H₁ :=
      isDivFreeAniso3D_airyStressTensor3D (contDiff_airyPotential3D R_0 1 3)
    have hterm : ∀ j : Fin 3,
        dR3 j (fun y => h_wit y i j) z = c * dR3 j (fun y => H₁ y i j) z := fun j => by
      unfold dR3
      change fderiv ℝ (fun y => c * H₁ y i j) z (e3 j) = _
      rw [fderiv_const_mul ((hH₁_cd 1 i j).differentiable one_ne_zero z),
        smul_apply, smul_eq_mul]
    simp_rw [hterm, ← Finset.mul_sum, hdiv₁ z i, mul_zero]
  · intro z hz
    have hz' : 7 * R_0 / 8 ≤ ‖z‖ := by linarith
    simp [h_wit, hH₁_zero z hz']
  · change c * airyStressTensor3D (airyPotential3D R_0 1) 0 0 0 ≠ 0
    rw [airyStressTensor3D_origin_00 hR0_pos 1]
    linarith
  · intro z u₁ u₂
    have hexp : dotProduct u₁.ofLp ((h_wit z).mulVec u₂.ofLp) =
        c * ∑ i : Fin 3, ∑ j : Fin 3, H₁ z i j * u₁ i * u₂ j := by
      simp only [h_wit, dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hexp, abs_mul, abs_of_pos hc_pos]
    have hsum_le : |∑ i : Fin 3, ∑ j : Fin 3, H₁ z i j * u₁ i * u₂ j| ≤
        S₀ z * ‖u₁‖ * ‖u₂‖ := by
      calc |∑ i : Fin 3, ∑ j : Fin 3, H₁ z i j * u₁ i * u₂ j|
          ≤ ∑ i : Fin 3, |∑ j : Fin 3, H₁ z i j * u₁ i * u₂ j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |H₁ z i j * u₁ i * u₂ j| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |H₁ z i j| * ‖u₁‖ * ‖u₂‖ :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              rw [abs_mul, abs_mul]
              have hu1 : |u₁ i| ≤ ‖u₁‖ := abs_apply_le_norm_R3 u₁ i
              have hu2 : |u₂ j| ≤ ‖u₂‖ := abs_apply_le_norm_R3 u₂ j
              exact mul_le_mul (mul_le_mul_of_nonneg_left hu1 (abs_nonneg _)) hu2
                (abs_nonneg _) (by positivity)
        _ = S₀ z * ‖u₁‖ * ‖u₂‖ := by
            dsimp only [S₀]
            simp_rw [Finset.sum_mul]
    calc c * |∑ i : Fin 3, ∑ j : Fin 3, H₁ z i j * u₁ i * u₂ j|
        ≤ c * (S₀ z * ‖u₁‖ * ‖u₂‖) := mul_le_mul_of_nonneg_left hsum_le hc_pos.le
      _ ≤ c * (B₀ * ‖u₁‖ * ‖u₂‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hS₀_le z) (norm_nonneg u₁)) (norm_nonneg u₂))
            hc_pos.le
      _ = (c * B₀) * ‖u₁‖ * ‖u₂‖ := by ring
      _ ≤ ε * ‖u₁‖ * ‖u₂‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc_B₀ (norm_nonneg u₁)) (norm_nonneg u₂)
  · intro θ z w hθ
    have hθ_coord : ∀ k : Fin 3, |θ k| ≤ 1 := fun k =>
      (abs_apply_le_norm_R3 θ k).trans_eq hθ
    have hQ_eq : rayDirQuad θ h_wit =
        fun y => ∑ i : Fin 3, ∑ j : Fin 3, (c * (θ i * θ j)) * H₁ y i j := by
      funext y
      simp only [rayDirQuad, h_wit, dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hQ_hd : HasFDerivAt (rayDirQuad θ h_wit)
        (∑ i : Fin 3, ∑ j : Fin 3, (c * (θ i * θ j)) • fderiv ℝ (fun y => H₁ y i j) z) z := by
      rw [hQ_eq]
      exact HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
        (((hH₁_cd 1 i j).differentiable one_ne_zero z).hasFDerivAt).const_smul (c * (θ i * θ j))
    rw [hQ_hd.fderiv, hLg_ε]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    calc |∑ i : Fin 3, ∑ j : Fin 3, (c * (θ i * θ j)) * fderiv ℝ (fun y => H₁ y i j) z w|
        ≤ ∑ i : Fin 3, |∑ j : Fin 3, (c * (θ i * θ j)) * fderiv ℝ (fun y => H₁ y i j) z w| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |(c * (θ i * θ j)) * fderiv ℝ (fun y => H₁ y i j) z w| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, c * (‖fderiv ℝ (fun y => H₁ y i j) z‖ * ‖w‖) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc_pos]
            have hθij : |θ i| * |θ j| ≤ 1 := by
              calc |θ i| * |θ j| ≤ 1 * 1 :=
                    mul_le_mul (hθ_coord i) (hθ_coord j) (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            have hfd_le : |fderiv ℝ (fun y => H₁ y i j) z w| ≤
                ‖fderiv ℝ (fun y => H₁ y i j) z‖ * ‖w‖ := by
              simpa [Real.norm_eq_abs] using (fderiv ℝ (fun y => H₁ y i j) z).le_opNorm w
            calc c * (|θ i| * |θ j|) * |fderiv ℝ (fun y => H₁ y i j) z w|
                ≤ (c * 1) * (‖fderiv ℝ (fun y => H₁ y i j) z‖ * ‖w‖) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hθij hc_pos.le) hfd_le
                    (abs_nonneg _) (by positivity)
              _ = c * (‖fderiv ℝ (fun y => H₁ y i j) z‖ * ‖w‖) := by ring
      _ = c * S₁ z * ‖w‖ := by
          dsimp only [S₁]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (c * B₁) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hS₁_le z) hc_pos.le)
            (norm_nonneg w)
  · intro z i j k
    unfold dR3
    change |fderiv ℝ (fun y => c * H₁ y i j) z (e3 k)| ≤ M_H1
    rw [fderiv_const_mul ((hH₁_cd 1 i j).differentiable one_ne_zero z),
      smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc_pos]
    have hop : |fderiv ℝ (fun y => H₁ y i j) z (e3 k)| ≤ ‖fderiv ℝ (fun y => H₁ y i j) z‖ := by
      have h1 := (fderiv ℝ (fun y => H₁ y i j) z).le_opNorm (e3 k)
      rw [e3.orthonormal.1 k, mul_one, Real.norm_eq_abs] at h1
      exact h1
    have hterm_le : ‖fderiv ℝ (fun y => H₁ y i j) z‖ ≤ S₁ z := by
      have h1 : ‖fderiv ℝ (fun y => H₁ y i j) z‖ ≤
          ∑ j' : Fin 3, ‖fderiv ℝ (fun y => H₁ y i j') z‖ :=
        Finset.single_le_sum (f := fun j' : Fin 3 => ‖fderiv ℝ (fun y => H₁ y i j') z‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      exact h1.trans (Finset.single_le_sum
        (f := fun i' : Fin 3 => ∑ j' : Fin 3, ‖fderiv ℝ (fun y => H₁ y i' j') z‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
    dsimp only [M_H1]
    exact mul_le_mul_of_nonneg_left ((hop.trans hterm_le).trans (hS₁_le z)) hc_pos.le

end MathlibExt.Analysis.Scattering.DisjointPatchBoundaryRigidityStability3D
