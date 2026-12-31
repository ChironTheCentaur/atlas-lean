/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The curved ray integral as a kernel integral (BR-11a-4, cheapest piece)

`GeodesicKernelDiagonalSplit3D` defines the curved kernel
`K(z, y) = W(z, w/|w|, |w|) / (|w|² det D_w exp_z(w))` at `w = ψ(z, y)` and splits it near the
diagonal, but leaves open that `K` is the kernel of the ray operator. This file proves that change
of variables, locally: for `z` near `z₀` and `ρ` small,
`∫_{S²} ∫_0^ρ W(z, ω, t) f(exp_z(t ω)) dt dω = ∫_{exp_z(B_ρ)} K(z, y) f(y) dy`,
with the same `ψ` and the same neighbourhood `V` as `exists_curvedKernel_split`, so the kernel that
appears is the one that is split there.

## Main results

* `integral_eq_integral_sphere_Ioi`: polar coordinates in `ℝ³`,
  `∫ k = ∫_{S²} ∫_0^∞ t² k(t ω) dt dω`, for the sphere measure `volume.toSphere` (the measure of
  the lens-cap form `capForm`).
* `integral_ball_eq_integral_sphere_Ioo`: the same for `∫_{B_ρ} k(w) |w|⁻² dw`, as
  `∫_{S²} ∫_0^ρ k(t ω) dt dω`.
* `integral_sphere_ray_eq_curvedKernel`: the change of variables for one base point `z`, under
  explicit hypotheses (differentiable `exp_z` with positive Jacobian and a left inverse `ψ` on
  `B_ρ`; `W`, `f` bounded and measurable).
* `exists_curvedKernel_split_cov`: for the geodesic family of a `C³` coercive metric, the split
  of `exists_curvedKernel_split` together with the change of variables for every `z` in a ball
  around `z₀`, with one radius `ρ`.

## Scope

* One sheet, `t > 0`. For two-sided rays, `t < 0` gives the same identity with `W(z, -ω, -t)`;
  that sheet is not written out here.
* Local: only `|t| < ρ`, i.e. the part of the ray inside `exp_z(B_ρ)`. Relating this to the whole
  chord integral `chordIntegral` of `LensCapCarlemanInjectivity3D` (a different stack), the
  `g`-unit speed `launch g z w` and the homogeneity `exp_z(t ω) = γ_{z,ω}(t)` are not done.
  Note `launch g z w` is a positive multiple of `w`, so on the unit sphere it changes only the
  speed: with homogeneity, `t = s / √(g z w w)`, so the weight picks up the factor `√(g z w w)`
  and its time argument is rescaled the same way.
* `ω` is a Euclidean unit vector. `W` is any bounded measurable weight; the split needs it `C²`
  near `(z₀, ω, 0)`, as in `exists_curvedKernel_split`.

The mathematics is classical (polar coordinates and the change of variables formula); no novelty
is claimed.

## References

* P. Stefanov, G. Uhlmann, *Stability estimates for the X-ray transform of tensor fields and
  boundary rigidity*, Duke Math. J. 123 (2004), no. 3, 445-467,
  doi:10.1215/S0012-7094-04-12332-2 (kernel of the normal operator).
-/

@[expose] public section

open MeasureTheory Set Metric Filter Topology
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D

namespace MathlibExt.Analysis.Scattering.CurvedRayIntegralToKernelCoV3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Polar coordinates -/

/-- **Polar coordinates in `ℝ³`**: `∫ k = ∫_{S²} ∫_0^∞ t² k(t ω) dt dω`. -/
theorem integral_eq_integral_sphere_Ioi {k : E3 → ℝ} (hk : Integrable k) :
    ∫ x, k x = ∫ ω : sphere (0 : E3) 1, (∫ t in Ioi (0 : ℝ),
      t ^ 2 * k (t • (ω : E3))) ∂(volume : Measure E3).toSphere := by
  have hmp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  have hemb := (homeomorphUnitSphereProd E3).measurableEmbedding
  set G : sphere (0 : E3) 1 × Ioi (0 : ℝ) → ℝ := fun p => k ((p.2 : ℝ) • (p.1 : E3))
  have hG : ∀ x : ({0}ᶜ : Set E3), G (homeomorphUnitSphereProd E3 x) = k x := by
    rintro ⟨x, hx⟩
    have : ‖x‖ ≠ 0 := by simpa using hx
    simp [G, smul_smul, this]
  have h1 : ∫ x, k x = ∫ x : ({0}ᶜ : Set E3), k x ∂((volume : Measure E3).comap (↑)) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
  have h2 : ∫ x : ({0}ᶜ : Set E3), k x ∂((volume : Measure E3).comap (↑)) =
      ∫ p, G p ∂((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow
        (Module.finrank ℝ E3 - 1))) := by
    rw [← hmp.integral_comp hemb G]; simp_rw [hG]
  have hint : Integrable G ((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow
      (Module.finrank ℝ E3 - 1))) := by
    rw [← hmp.integrable_comp_emb hemb]
    simp_rw [Function.comp_def, hG]
    exact (integrableOn_iff_comap_subtypeVal (f := k) (measurableSet_singleton _).compl).1
      hk.integrableOn
  rw [h1, h2, integral_prod _ hint]
  congr 1; funext ω
  simp only [Measure.volumeIoiPow, G, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (by fun_prop),
    integral_subtype_comap measurableSet_Ioi
      (fun a : ℝ => Real.toNNReal (a ^ (Module.finrank ℝ E3 - 1)) • k (a • (ω : E3)))]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt ht) _), smul_eq_mul]
  simp [finrank_euclideanSpace]

/-- **Polar coordinates on a ball, with the density `|w|⁻²`**:
`∫_{B_ρ} k(w) |w|⁻² dw = ∫_{S²} ∫_0^ρ k(t ω) dt dω`, for `k` measurable and bounded on `B_ρ`. -/
theorem integral_ball_eq_integral_sphere_Ioo {k : E3 → ℝ} {ρ M : ℝ}
    (hk : AEStronglyMeasurable k (volume.restrict (ball (0 : E3) ρ)))
    (hM : ∀ w ∈ ball (0 : E3) ρ, |k w| ≤ M) :
    ∫ w in ball (0 : E3) ρ, k w / ‖w‖ ^ 2 =
      ∫ ω : sphere (0 : E3) 1, (∫ t in Ioo 0 ρ, k (t • (ω : E3)))
        ∂(volume : Measure E3).toSphere := by
  have hrad : IntegrableOn (fun w : E3 => M * (‖w‖ ^ 2)⁻¹) (ball (0 : E3) ρ) := by
    rw [integrableOn_fun_norm_addHaar volume (f := fun r : ℝ => M * (r ^ 2)⁻¹)]
    refine (integrableOn_const (μ := volume) (s := Ioo (0 : ℝ) ρ) (C := M)
      measure_Ioo_lt_top.ne).congr_fun
      (fun t ht => ?_) measurableSet_Ioo
    have : t ≠ 0 := ht.1.ne'
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
    field_simp
  have hint : IntegrableOn (fun w => k w / ‖w‖ ^ 2) (ball (0 : E3) ρ) := by
    simp only [div_eq_mul_inv]
    refine hrad.mono' (hk.mul
      (by fun_prop : Measurable fun w : E3 => (‖w‖ ^ 2)⁻¹).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.2 (sq_nonneg ‖w‖))]
    exact mul_le_mul_of_nonneg_right (hM w hw) (inv_nonneg.2 (sq_nonneg ‖w‖))
  rw [← integral_indicator measurableSet_ball,
    integral_eq_integral_sphere_Ioi ((integrable_indicator_iff measurableSet_ball).2 hint)]
  congr 1; funext ω
  have hω : ‖(ω : E3)‖ = 1 := by simp
  have hI : Ioi (0 : ℝ) ∩ Ioo 0 ρ = Ioo 0 ρ := by
    ext t; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]; tauto
  rw [← hI, ← setIntegral_indicator measurableSet_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := ht
  have hn : ‖t • (ω : E3)‖ = t := by rw [norm_smul, hω, mul_one, Real.norm_of_nonneg ht0.le]
  by_cases htρ : t < ρ
  · have hb : t • (ω : E3) ∈ ball (0 : E3) ρ := by simpa [hn] using htρ
    rw [indicator_of_mem hb, indicator_of_mem (show t ∈ Ioo 0 ρ from ⟨ht0, htρ⟩), hn]
    field_simp
  · have hb : t • (ω : E3) ∉ ball (0 : E3) ρ := by simpa [hn] using htρ
    rw [indicator_of_notMem hb,
      indicator_of_notMem fun h => htρ (show t ∈ Ioo 0 ρ from h).2, mul_zero]

/-! ## The change of variables at one base point -/

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {φ : E3 × E3 → ℝ → E3 × E3}

/-- **The curved ray integral is a kernel integral** at one base point `z`. If on `B_ρ` the map
`w ↦ exp_z w` is differentiable with positive Jacobian `expJac` and `ψ (z, ·)` is a left inverse,
then for bounded measurable `W` and `f`,
`∫_{S²} ∫_0^ρ W(z, ω, t) f(exp_z(t ω)) dt dω = ∫_{exp_z(B_ρ)} K(z, y) f(y) dy`, with
`K = curvedKernel g φ W ψ`. -/
theorem integral_sphere_ray_eq_curvedKernel {W : E3 × E3 × ℝ → ℝ} {ψ : E3 × E3 → E3}
    {f : E3 → ℝ} {z : E3} {ρ B m : ℝ}
    (hd : ∀ w ∈ ball (0 : E3) ρ, DifferentiableAt ℝ (fun w => expMap g φ (z, w)) w)
    (hJ : ∀ w ∈ ball (0 : E3) ρ, 0 < expJac g φ (z, w))
    (hinv : ∀ w ∈ ball (0 : E3) ρ, ψ (z, expMap g φ (z, w)) = w)
    (hWm : Measurable W) (hWb : ∀ x, |W x| ≤ B) (hfm : Measurable f) (hfb : ∀ y, |f y| ≤ m) :
    ∫ ω : sphere (0 : E3) 1, (∫ t in Ioo 0 ρ, W (z, (ω : E3), t) * f (expMap g φ (z, t • ω)))
        ∂(volume : Measure E3).toSphere =
      ∫ y in (fun w => expMap g φ (z, w)) '' ball (0 : E3) ρ,
        curvedKernel g φ W ψ (z, y) * f y := by
  set e : E3 → E3 := fun w => expMap g φ (z, w)
  set k : E3 → ℝ := fun w => W (z, ‖w‖⁻¹ • w, ‖w‖) * f (e w)
  have hcont : ContinuousOn e (ball (0 : E3) ρ) := fun w hw =>
    (hd w hw).continuousAt.continuousWithinAt
  have hk : AEStronglyMeasurable k (volume.restrict (ball (0 : E3) ρ)) := by
    have h1 : Measurable fun w : E3 => W (z, ‖w‖⁻¹ • w, ‖w‖) := hWm.comp (by fun_prop)
    have h2 : AEMeasurable (fun w => f (e w)) (volume.restrict (ball (0 : E3) ρ)) :=
      hfm.comp_aemeasurable (hcont.aemeasurable measurableSet_ball)
    exact (h1.aemeasurable.mul h2).aestronglyMeasurable
  have hkb : ∀ w ∈ ball (0 : E3) ρ, |k w| ≤ B * m := fun w _ => by
    rw [abs_mul]
    exact mul_le_mul (hWb _) (hfb _) (abs_nonneg _) ((abs_nonneg _).trans (hWb 0))
  have hpolar := integral_ball_eq_integral_sphere_Ioo hk hkb
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
    (fun w hw => (hd w hw).hasFDerivAt.hasFDerivWithinAt) (fun w hw w' hw' h => by
      rw [← hinv w hw, ← hinv w' hw']; exact congrArg (fun y => ψ (z, y)) h)
    (fun y => curvedKernel g φ W ψ (z, y) * f y)
  rw [hcov]
  have hrhs : ∫ w in ball (0 : E3) ρ, |(fderiv ℝ e w).det| •
      (curvedKernel g φ W ψ (z, e w) * f (e w)) = ∫ w in ball (0 : E3) ρ, k w / ‖w‖ ^ 2 := by
    refine setIntegral_congr_ae measurableSet_ball (Eventually.of_forall fun w hw => ?_)
    have hJw : (fderiv ℝ e w).det = expJac g φ (z, w) := rfl
    have hJ0 := hJ w hw
    rw [hJw, abs_of_pos hJ0, smul_eq_mul, curvedKernel]
    simp only [e, hinv w hw]
    by_cases hw0 : w = 0
    · simp [k, hw0]
    · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
      simp only [k, e]
      field_simp
  rw [hrhs, hpolar]
  congr 1; funext ω
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hω : ‖(ω : E3)‖ = 1 := by simp
  have hn : ‖t • (ω : E3)‖ = t := by rw [norm_smul, hω, mul_one, Real.norm_of_nonneg ht.1.le]
  simp only [k, e, hn, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]

/-! ## For the geodesic family, uniformly near `z₀` -/

variable {Ω : Set E3} {C S : Set (E3 × E3)} {δ T : ℝ} {P : Set (E3 × E3)}

/-- **Split and change of variables together** (`BR-11a-4`, cheapest piece). For the geodesic
family of a `C³` coercive metric and a weight `W` that is bounded, measurable and `C²` near
`(z₀, ω, 0)` for each unit `ω`, take `V`, `ψ` and the bounds of `exists_curvedKernel_split`. Then
there is one radius `ρ > 0` such that for every `z` with `|z - z₀| < ρ`, `exp_z(B_ρ)` lies in the
slice of `V` at `z`, and for every bounded measurable `f`,
`∫_{S²} ∫_0^ρ W(z, ω, t) f(exp_z(t ω)) dt dω = ∫_{exp_z(B_ρ)} K(z, y) f(y) dy`, where `K` is the
kernel that is split. -/
theorem exists_curvedKernel_split_cov (hF : IsGeodesicFamily g Ω C S δ T φ P) {z₀ : E3}
    (hz : (z₀, (0 : E3)) ∈ P) {W : E3 × E3 × ℝ → ℝ}
    (hW : ∀ ω : E3, ‖ω‖ = 1 → ContDiffAt ℝ 2 W (z₀, ω, 0)) (hWm : Measurable W) {B : ℝ}
    (hWb : ∀ x, |W x| ≤ B) :
    ∃ V : Set (E3 × E3), IsOpen V ∧ (z₀, z₀) ∈ V ∧ ∃ ψ : E3 × E3 → E3, ∃ Cq C₀ C₁ : ℝ,
      0 ≤ Cq ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ContDiffOn ℝ 2 ψ V ∧
      (∀ p ∈ V, (p.1, ψ p) ∈ P ∧ expMap g φ (p.1, ψ p) = p.2 ∧
        ‖ψ p - (p.2 - p.1)‖ ≤ Cq * ‖p.2 - p.1‖ ^ 2) ∧
      (∀ p ∈ V, p.1 ≠ p.2 → ψ p ≠ 0 ∧ 0 < expJac g φ (p.1, ψ p) ∧
        curvedKernel g φ W ψ p =
          W (p.1, ‖p.2 - p.1‖⁻¹ • (p.2 - p.1), 0) * (‖p.2 - p.1‖ ^ 2)⁻¹ +
            cDiag g φ W ψ p * (‖p.2 - p.1‖ ^ 2)⁻¹ ∧
        |cDiag g φ W ψ p| ≤ C₀ * ‖p.2 - p.1‖ ∧
        ContDiffAt ℝ 1 (cDiag g φ W ψ) p ∧ ‖fderiv ℝ (cDiag g φ W ψ) p‖ ≤ C₁) ∧
      ∃ ρ > 0, ∀ z ∈ ball z₀ ρ,
        (∀ w ∈ ball (0 : E3) ρ, (z, expMap g φ (z, w)) ∈ V ∧ ψ (z, expMap g φ (z, w)) = w) ∧
        ∀ f : E3 → ℝ, Measurable f → (∃ m, ∀ y, |f y| ≤ m) →
          ∫ ω : sphere (0 : E3) 1,
              (∫ t in Ioo 0 ρ, W (z, (ω : E3), t) * f (expMap g φ (z, t • ω)))
            ∂(volume : Measure E3).toSphere =
          ∫ y in (fun w => expMap g φ (z, w)) '' ball (0 : E3) ρ,
            curvedKernel g φ W ψ (z, y) * f y := by
  obtain ⟨V, hVo, hVz, ψ, Cq, C₀, C₁, hCq, hC₀, hC₁, hψ, hψV, hinv, hsplit⟩ :=
    exists_curvedKernel_split hF hz hW
  have hpos : ∀ᶠ p in 𝓝 (z₀, (0 : E3)), 0 < expJac g φ p := by
    have h := (contDiffAt_expJac hF hz).continuousAt
    exact h.eventually (lt_mem_nhds (by rw [expJac_zero hF hz]; exact one_pos))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (hinv.and (hpos.and (hF.isOpen_P.mem_nhds hz)))
  refine ⟨V, hVo, hVz, ψ, Cq, C₀, C₁, hCq, hC₀, hC₁, hψ, hψV, hsplit, r, hr, fun z hz' => ?_⟩
  have hmem : ∀ w ∈ ball (0 : E3) r, (z, w) ∈ ball (z₀, (0 : E3)) r := fun w hw => by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hz', by simpa using hw⟩
  refine ⟨fun w hw => (hball (hmem w hw)).1, fun f hfm ⟨m, hfb⟩ => ?_⟩
  refine integral_sphere_ray_eq_curvedKernel (fun w hw => ?_) (fun w hw => (hball (hmem w hw)).2.1)
    (fun w hw => (hball (hmem w hw)).1.2) hWm hWb hfm hfb
  exact (hasFDerivAt_expMap_snd hF (p := (z, w)) (hball (hmem w hw)).2.2).differentiableAt

end MathlibExt.Analysis.Scattering.CurvedRayIntegralToKernelCoV3D
