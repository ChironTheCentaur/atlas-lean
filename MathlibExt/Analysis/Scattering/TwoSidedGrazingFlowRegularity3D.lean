/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D

/-!
# Two-sided grazing geodesics: bounds, a uniform exit-time floor, and a non-radial witness (BR-8a)

`IsNonRadialGrazingGeodesic3D` (`NC-5`) asks that a grazing geodesic exits the sphere `S²_R` at the
SAME time `τ` forward and backward. For a generic non-radial metric the two exit times differ, so
`BR-5` (`CurvedGrazingGeodesicExistencePicard3D`) proves existence for the two-sided structure
`IsTwoSidedGrazingGeodesic3D g Dg γ γ' γ'' r₀ R tm tp` on `[-tm, tp]`, with no `tm = tp`.

This file is the first rung of `BR-8` (`NC-16b`):

* `twoSided_speed_const`, `twoSided_grazing_geodesic_bounds_3D`: the `NC-5` speed conservation and
  convexity / drift bounds on `Icc (-tm) tp`, with no assumption relating `tm` and `tp`.
* `twoSided_exit_times_ge`: each exit time is at least `(R - ‖γ 0‖) √c₀`.
* `twoSided_exit_times_uniform_floor`: hence, for every launch point with `‖x₀‖ ≤ r_max`, the
  explicit uniform floor `τ_min(r_max) = (R - r_max) √c₀ > 0` bounds `min tm tp` from below.
* `nonRadialAnisoCurvedMetric3D_lipschitz`: the Lipschitz hypotheses of `BR-5`'s existence theorem
  for Carbon's non-radial anisotropic metric `nonRadialAnisoCurvedMetric3D ε`.
* `exists_twoSided_grazing_geodesic_nonRadialAniso_3D`: the existence theorem instantiated on
  `nonRadialAnisoCurvedMetric3D (1 / 10)` on `outerShell3D (1 / 2) 1`, a genuinely non-radial,
  off-diagonal metric.

Not in this file (later rungs of `BR-8`): two-sided versions of the `NC-5`/`NC-6`/`NC-7` jet and
Carleman theorems, Gronwall continuity of the flow and of the exit times in `(x₀, v₀)`, and an
explicit metric with `tm ≠ tp` proved in Lean.
-/

@[expose] public section

open Set Metric Filter Topology
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonRadialGrazingJetRigidity3D
open MathlibExt.Analysis.Scattering.CarlemanPestovOuterShell3D
open MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D

namespace MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D

section Bounds

/-- Exact conservation of Riemannian speed along a non-radial grazing geodesic on `Icc (-tm) tp`. -/
theorem twoSided_speed_const {r₀ R tm tp : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g x u w = g x w u)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hg_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (Metric.closedBall 0 R) x)
    (hgeo : IsTwoSidedGrazingGeodesic3D g Dg γ γ' γ'' r₀ R tm tp) :
    ∀ t ∈ Icc (-tm) tp, g (γ t) (γ' t) (γ' t) = g (γ 0) (γ' 0) (γ' 0) := by
  have hmaps : MapsTo γ (Icc (-tm) tp) (Metric.closedBall 0 R) := fun s hs => by
    simpa [Metric.mem_closedBall, dist_zero_right] using (hgeo.in_shell s hs).2
  have hderiv0 : ∀ t ∈ Icc (-tm) tp,
      HasDerivWithinAt (fun s => g (γ s) (γ' s) (γ' s)) 0 (Icc (-tm) tp) t := by
    intro t ht
    have h1 : HasDerivWithinAt (fun s => g (γ s) (γ' t) (γ' t))
        (Dg (γ t) (γ' t) (γ' t) (γ' t)) (Icc (-tm) tp) t :=
      (hg_d (γ t) (hmaps ht) (γ' t) (γ' t)).comp_hasDerivWithinAt t (hgeo.hasDeriv_γ t ht) hmaps
    have hγ_cont : ContinuousWithinAt γ (Icc (-tm) tp) t :=
      (hgeo.hasDeriv_γ t ht).continuousWithinAt
    have hg_cont : ContinuousWithinAt (fun s => g (γ s)) (Icc (-tm) tp) t :=
      (hg_c (γ t) (hmaps ht)).comp hγ_cont hmaps
    have hu_cont : ContinuousWithinAt γ' (Icc (-tm) tp) t :=
      (hgeo.hasDeriv_γ' t ht).continuousWithinAt
    have hsub_nhds : 𝓝[Icc (-tm) tp \ {t}] t ≤ 𝓝[Icc (-tm) tp] t :=
      nhdsWithin_mono t Set.sdiff_subset
    have h2 : Tendsto (fun s => (s - t)⁻¹ * g (γ s) (γ' s - γ' t) (γ' t))
        (𝓝[Icc (-tm) tp \ {t}] t) (𝓝 (g (γ t) (γ'' t) (γ' t))) := by
      have hgu : Tendsto (fun s => g (γ s) (slope γ' t s) (γ' t))
          (𝓝[Icc (-tm) tp \ {t}] t) (𝓝 (g (γ t) (γ'' t) (γ' t))) := by
        have hg_t := hg_cont.tendsto.mono_left hsub_nhds
        have hsl := hasDerivWithinAt_iff_tendsto_slope.1 (hgeo.hasDeriv_γ' t ht)
        have h1_t : Tendsto (fun s => g (γ s) (slope γ' t s))
            (𝓝[Icc (-tm) tp \ {t}] t) (𝓝 (g (γ t) (γ'' t))) :=
          ((isBoundedBilinearMap_apply (𝕜 := ℝ)
            (F := EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).continuous.tendsto _).comp
            (hg_t.prodMk_nhds hsl)
        exact ((isBoundedBilinearMap_apply (𝕜 := ℝ) (F := ℝ)).continuous.tendsto _).comp
          (h1_t.prodMk_nhds tendsto_const_nhds)
      refine hgu.congr fun s => ?_
      simp [slope_def_module, map_smul, smul_eq_mul]
    have h3 : Tendsto (fun s => (s - t)⁻¹ * g (γ s) (γ' s) (γ' s - γ' t))
        (𝓝[Icc (-tm) tp \ {t}] t) (𝓝 (g (γ t) (γ' t) (γ'' t))) := by
      have hgw : Tendsto (fun s => g (γ s) (γ' s) (slope γ' t s))
          (𝓝[Icc (-tm) tp \ {t}] t) (𝓝 (g (γ t) (γ' t) (γ'' t))) := by
        have hg_t := hg_cont.tendsto.mono_left hsub_nhds
        have hu_t := hu_cont.tendsto.mono_left hsub_nhds
        have hsl := hasDerivWithinAt_iff_tendsto_slope.1 (hgeo.hasDeriv_γ' t ht)
        have h1_t : Tendsto (fun s => g (γ s) (γ' s))
            (𝓝[Icc (-tm) tp \ {t}] t) (𝓝 (g (γ t) (γ' t))) :=
          ((isBoundedBilinearMap_apply (𝕜 := ℝ)
            (F := EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).continuous.tendsto _).comp
            (hg_t.prodMk_nhds hu_t)
        exact ((isBoundedBilinearMap_apply (𝕜 := ℝ) (F := ℝ)).continuous.tendsto _).comp
          (h1_t.prodMk_nhds hsl)
      refine hgw.congr fun s => ?_
      simp [slope_def_module, map_smul, smul_eq_mul]
    have h1' := hasDerivWithinAt_iff_tendsto_slope.1 h1
    have hd : HasDerivWithinAt (fun s => g (γ s) (γ' s) (γ' s))
        (Dg (γ t) (γ' t) (γ' t) (γ' t) + g (γ t) (γ'' t) (γ' t) + g (γ t) (γ' t) (γ'' t))
        (Icc (-tm) tp) t := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      refine ((h1'.add h2).add h3).congr fun s => ?_
      simp only [slope_def_field, map_sub, sub_apply]; ring
    have hode := hgeo.ode t ht (γ' t)
    have hzero : Dg (γ t) (γ' t) (γ' t) (γ' t) + g (γ t) (γ'' t) (γ' t) +
        g (γ t) (γ' t) (γ'' t) = 0 := by
      rw [hg_symm _ (hmaps ht) (γ' t) (γ'' t)]
      simp only [koszulForm] at hode
      linarith
    rwa [hzero] at hd
  intro t ht
  exact (convex_Icc (-tm) tp).is_const_of_fderivWithin_eq_zero
    (fun s hs => (hderiv0 s hs).differentiableWithinAt)
    (fun s hs => by
      have hds := hderiv0 s hs
      have huniq : UniqueDiffWithinAt ℝ (Icc (-tm) tp) s :=
        uniqueDiffOn_Icc (by linarith [hgeo.htm, hgeo.htp]) s hs
      have hfd := hds.hasFDerivWithinAt
      rw [hfd.fderivWithin huniq]
      ext; simp)
    ht ⟨by linarith [hgeo.htm], hgeo.htp.le⟩

/-- **Two-Sided Convexity & Position/Velocity Drift Bounds on Non-Radial Grazing Geodesics:**
for ANY non-radial `C¹` SPD 3D metric `(g, Dg)` on `outerShell3D r₀ R` with
`c₀ ‖w‖² ≤ g x w w ≤ C_g ‖w‖²`, `|Dg x u v w| ≤ M_Dg ‖u‖ ‖v‖ ‖w‖`, `(3 / (2 c₀)) M_Dg R < 1`,
and any unit-speed grazing `g`-geodesic `γ` (`g (γ 0) (γ' 0) (γ' 0) = 1`), we obtain:
1. Speed bounds: `1 / √C_g ≤ ‖γ' t‖ ≤ 1 / √c₀`.
2. Acceleration bound: `‖γ'' t‖ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg`.
3. Two-sided radial-foliation convexity on `φ(t) = (1/2) ‖γ t‖²`:
   `(1 - (3 / (2 * c₀)) * M_Dg * R) / C_g ≤ φ'' t ≤ (1 + (3 / (2 * c₀)) * M_Dg * R) / c₀`.
4. Position and velocity drift:
   `‖γ t - γ 0‖ ≤ (1 / √c₀) * |t|` and `‖γ' t - γ' 0‖ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg * |t|`. -/
theorem twoSided_grazing_geodesic_bounds_3D {r₀ R c₀ C_g M_Dg tm tp : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc₀ : 0 < c₀) (hCg : 0 < C_g) (hMDg_nn : 0 ≤ M_Dg)
    (hconv : (3 / (2 * c₀)) * M_Dg * R < 1)
    (hg_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g x u w = g x w u)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hg_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (Metric.closedBall 0 R) x)
    (hg_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g x w w)
    (hg_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g x w w ≤ C_g * ‖w‖ ^ 2)
    (hDg_bd : ∀ x ∈ outerShell3D r₀ R, ∀ u v w : EuclideanSpace ℝ (Fin 3),
      |Dg x u v w| ≤ M_Dg * ‖u‖ * ‖v‖ * ‖w‖)
    (hgeo : IsTwoSidedGrazingGeodesic3D g Dg γ γ' γ'' r₀ R tm tp)
    (hunit : g (γ 0) (γ' 0) (γ' 0) = 1) :
    let φ : ℝ → ℝ := fun t => (1 / 2) * ‖γ t‖ ^ 2
    let φ' : ℝ → ℝ := fun t => inner ℝ (γ t) (γ' t)
    let φ'' : ℝ → ℝ := fun t => ‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t)
    (∀ t ∈ Icc (-tm) tp, HasDerivWithinAt φ (φ' t) (Icc (-tm) tp) t) ∧
    (∀ t ∈ Icc (-tm) tp, HasDerivWithinAt φ' (φ'' t) (Icc (-tm) tp) t) ∧
    (∀ t ∈ Icc (-tm) tp, 1 / √C_g ≤ ‖γ' t‖ ∧ ‖γ' t‖ ≤ 1 / √c₀) ∧
    (∀ t ∈ Icc (-tm) tp, ‖γ'' t‖ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg) ∧
    (∀ t ∈ Icc (-tm) tp,
      (1 - (3 / (2 * c₀)) * M_Dg * R) / C_g ≤ φ'' t ∧
      φ'' t ≤ (1 + (3 / (2 * c₀)) * M_Dg * R) / c₀) ∧
    (∀ t ∈ Icc (-tm) tp,
      ‖γ t - γ 0‖ ≤ (1 / √c₀) * |t| ∧
      ‖γ' t - γ' 0‖ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg * |t|) := by
  dsimp only
  have hspeed := twoSided_speed_const hg_symm hg_c hg_d hgeo
  have hvel : ∀ t ∈ Icc (-tm) tp, 1 / √C_g ≤ ‖γ' t‖ ∧ ‖γ' t‖ ≤ 1 / √c₀ := fun t ht => by
    have hsp := hspeed t ht; rw [hunit] at hsp
    have hlo_t := hg_lo (γ t) (hgeo.in_shell t ht) (γ' t)
    have hhi_t := hg_hi (γ t) (hgeo.in_shell t ht) (γ' t)
    rw [hsp] at hlo_t hhi_t
    have hsq_lo : 1 / C_g ≤ ‖γ' t‖ ^ 2 := by rw [div_le_iff₀ hCg]; linarith
    have hsq_hi : ‖γ' t‖ ^ 2 ≤ 1 / c₀ := by rw [le_div_iff₀ hc₀]; linarith
    constructor
    · rw [← Real.sqrt_sq (norm_nonneg (γ' t)), ← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
      exact Real.sqrt_le_sqrt hsq_lo
    · rw [← Real.sqrt_sq (norm_nonneg (γ' t)), ← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
      exact Real.sqrt_le_sqrt hsq_hi
  have hacc_sq : ∀ t ∈ Icc (-tm) tp, ‖γ'' t‖ ≤ (3 / (2 * c₀)) * M_Dg * ‖γ' t‖ ^ 2 := fun t ht => by
    by_cases h0 : ‖γ'' t‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖γ'' t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hode := hgeo.ode t ht (γ'' t)
      have hcoer := hg_lo (γ t) (hgeo.in_shell t ht) (γ'' t)
      have h1 := hDg_bd (γ t) (hgeo.in_shell t ht) (γ' t) (γ'' t) (γ' t)
      have h2 := hDg_bd (γ t) (hgeo.in_shell t ht) (γ' t) (γ' t) (γ'' t)
      have hK_le : |koszulForm Dg (γ t) (γ' t) (γ'' t)| ≤
          (3 / 2) * M_Dg * ‖γ' t‖ ^ 2 * ‖γ'' t‖ := by
        dsimp only [koszulForm]
        have htri : |Dg (γ t) (γ' t) (γ'' t) (γ' t) - (1 / 2) * Dg (γ t) (γ' t) (γ' t) (γ'' t)| ≤
            |Dg (γ t) (γ' t) (γ'' t) (γ' t)| + (1 / 2) * |Dg (γ t) (γ' t) (γ' t) (γ'' t)| := by
          calc |Dg (γ t) (γ' t) (γ'' t) (γ' t) - (1 / 2) * Dg (γ t) (γ' t) (γ' t) (γ'' t)|
              ≤ |Dg (γ t) (γ' t) (γ'' t) (γ' t)| +
                  |(1 / 2) * Dg (γ t) (γ' t) (γ' t) (γ'' t)| := abs_sub _ _
            _ = |Dg (γ t) (γ' t) (γ'' t) (γ' t)| +
                  (1 / 2) * |Dg (γ t) (γ' t) (γ' t) (γ'' t)| := by
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        nlinarith [h1, h2, htri]
      have hsq : c₀ * ‖γ'' t‖ ^ 2 ≤ (3 / 2) * M_Dg * ‖γ' t‖ ^ 2 * ‖γ'' t‖ := by
        have hneg : g (γ t) (γ'' t) (γ'' t) = -koszulForm Dg (γ t) (γ' t) (γ'' t) := by linarith
        have hle := neg_le_abs (koszulForm Dg (γ t) (γ' t) (γ'' t))
        linarith
      have hdiv : c₀ * ‖γ'' t‖ ≤ (3 / 2) * M_Dg * ‖γ' t‖ ^ 2 := by nlinarith [hpos, hsq]
      rw [show (3 / (2 * c₀)) * M_Dg * ‖γ' t‖ ^ 2 = ((3 / 2) * M_Dg * ‖γ' t‖ ^ 2) / c₀ by
        field_simp [hc₀.ne']]
      rwa [le_div_iff₀ hc₀, mul_comm]
  have hacc : ∀ t ∈ Icc (-tm) tp, ‖γ'' t‖ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg := fun t ht => by
    have hv2 : ‖γ' t‖ ^ 2 ≤ 1 / c₀ := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hvel t ht).2 2
      rwa [div_pow, one_pow, Real.sq_sqrt hc₀.le] at h1
    calc ‖γ'' t‖ ≤ (3 / (2 * c₀)) * M_Dg * ‖γ' t‖ ^ 2 := hacc_sq t ht
      _ ≤ (3 / (2 * c₀)) * M_Dg * (1 / c₀) := mul_le_mul_of_nonneg_left hv2 (by positivity)
      _ = (3 / (2 * c₀ ^ 2)) * M_Dg := by field_simp [hc₀.ne']
  have hφ_d : ∀ t ∈ Icc (-tm) tp,
      HasDerivWithinAt (fun s => (1 / 2) * ‖γ s‖ ^ 2) (inner ℝ (γ t) (γ' t)) (Icc (-tm) tp) t := by
    intro t ht
    have h1 : (fun s => (1 / 2) * ‖γ s‖ ^ 2) = fun s => (1 / 2) * inner ℝ (γ s) (γ s) :=
      funext fun s => by rw [real_inner_self_eq_norm_sq]
    rw [h1]
    have hd := ((hgeo.hasDeriv_γ t ht).inner ℝ (hgeo.hasDeriv_γ t ht)).const_mul (1 / 2 : ℝ)
    convert hd using 1
    rw [real_inner_comm (γ' t) (γ t)]; ring
  have hφ'_d : ∀ t ∈ Icc (-tm) tp,
      HasDerivWithinAt (fun s => inner ℝ (γ s) (γ' s))
        (‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t)) (Icc (-tm) tp) t := by
    intro t ht
    have hd := (hgeo.hasDeriv_γ t ht).inner ℝ (hgeo.hasDeriv_γ' t ht)
    convert hd using 1
    rw [real_inner_self_eq_norm_sq]; ring
  have hφ''_bd : ∀ t ∈ Icc (-tm) tp,
      (1 - (3 / (2 * c₀)) * M_Dg * R) / C_g ≤ ‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t) ∧
      ‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t) ≤ (1 + (3 / (2 * c₀)) * M_Dg * R) / c₀ := fun t ht => by
    have hcs : |inner ℝ (γ t) (γ'' t)| ≤ ‖γ t‖ * ‖γ'' t‖ := abs_real_inner_le_norm _ _
    have hR_le : ‖γ t‖ ≤ R := (hgeo.in_shell t ht).2
    have hprod : ‖γ t‖ * ‖γ'' t‖ ≤ R * ((3 / (2 * c₀)) * M_Dg * ‖γ' t‖ ^ 2) :=
      mul_le_mul hR_le (hacc_sq t ht) (norm_nonneg _) (le_trans (norm_nonneg _) hR_le)
    have hlo_v : 1 / C_g ≤ ‖γ' t‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) (hvel t ht).1 2
      rwa [div_pow, one_pow, Real.sq_sqrt hCg.le] at h1
    have hhi_v : ‖γ' t‖ ^ 2 ≤ 1 / c₀ := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hvel t ht).2 2
      rwa [div_pow, one_pow, Real.sq_sqrt hc₀.le] at h1
    have habs_le : |inner ℝ (γ t) (γ'' t)| ≤ (3 / (2 * c₀)) * M_Dg * R * ‖γ' t‖ ^ 2 := by
      linarith [show R * ((3 / (2 * c₀)) * M_Dg * ‖γ' t‖ ^ 2) =
        (3 / (2 * c₀)) * M_Dg * R * ‖γ' t‖ ^ 2 by ring]
    have h1 := neg_abs_le (inner ℝ (γ t) (γ'' t))
    have h2 := le_abs_self (inner ℝ (γ t) (γ'' t))
    constructor
    · have ha : (1 - (3 / (2 * c₀)) * M_Dg * R) * (1 / C_g) ≤
          (1 - (3 / (2 * c₀)) * M_Dg * R) * ‖γ' t‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hlo_v (by linarith)
      linarith [show (1 - (3 / (2 * c₀)) * M_Dg * R) * (1 / C_g) =
        (1 - (3 / (2 * c₀)) * M_Dg * R) / C_g by ring]
    · have hR_nn : 0 ≤ R := le_trans (norm_nonneg (γ t)) hR_le
      have hb : (1 + (3 / (2 * c₀)) * M_Dg * R) * ‖γ' t‖ ^ 2 ≤
          (1 + (3 / (2 * c₀)) * M_Dg * R) * (1 / c₀) :=
        mul_le_mul_of_nonneg_left hhi_v (by positivity)
      linarith [show (1 + (3 / (2 * c₀)) * M_Dg * R) * (1 / c₀) =
        (1 + (3 / (2 * c₀)) * M_Dg * R) / c₀ by ring]
  have hdrift : ∀ t ∈ Icc (-tm) tp,
      ‖γ t - γ 0‖ ≤ (1 / √c₀) * |t| ∧ ‖γ' t - γ' 0‖ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg * |t| := by
    have h0_mem : (0 : ℝ) ∈ Icc (-tm) tp := ⟨by linarith [hgeo.htm], hgeo.htp.le⟩
    intro t ht
    constructor
    · have hmv := (convex_Icc (-tm) tp).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs => hgeo.hasDeriv_γ s hs) (fun s hs => (hvel s hs).2) h0_mem ht
      simpa [Real.norm_eq_abs, sub_zero] using hmv
    · have hmv := (convex_Icc (-tm) tp).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs => hgeo.hasDeriv_γ' s hs) (fun s hs => hacc s hs) h0_mem ht
      simpa [Real.norm_eq_abs, sub_zero] using hmv
  exact ⟨hφ_d, hφ'_d, hvel, hacc, hφ''_bd, hdrift⟩


end Bounds

section OneD

/-- **Parabolic enclosure on an asymmetric interval.** If `φ` is `C²` on `Icc (-a) b`
(`0 < a`, `0 < b`) with `φ 0 = (1/2) r²`, `φ' 0 = 0` and `κ ≤ φ'' ≤ K_hi`, then
`(1/2) r² + (κ/2) t² ≤ φ t ≤ (1/2) r² + (K_hi/2) t²` on `Icc (-a) b`. This is
`grazing_parabola_enclosure_1D` of `NC-5` without `a = b`. -/
theorem twoSided_parabola_enclosure_1D {a b r κ K_hi : ℝ} {φ φ' φ'' : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hφ_d : ∀ t ∈ Icc (-a) b, HasDerivWithinAt φ (φ' t) (Icc (-a) b) t)
    (hφ'_d : ∀ t ∈ Icc (-a) b, HasDerivWithinAt φ' (φ'' t) (Icc (-a) b) t)
    (hφ0 : φ 0 = (1 / 2) * r ^ 2) (hφ'0 : φ' 0 = 0)
    (hκ : ∀ t ∈ Icc (-a) b, κ ≤ φ'' t)
    (hKhi : ∀ t ∈ Icc (-a) b, φ'' t ≤ K_hi) :
    ∀ t ∈ Icc (-a) b,
      (1 / 2) * r ^ 2 + (κ / 2) * t ^ 2 ≤ φ t ∧
      φ t ≤ (1 / 2) * r ^ 2 + (K_hi / 2) * t ^ 2 := by
  have h0_mem : (0 : ℝ) ∈ Icc (-a) b := ⟨by linarith, hb.le⟩
  have haux : ∀ (c : ℝ) (f f' f'' : ℝ → ℝ),
      (∀ t ∈ Icc (-a) b, HasDerivWithinAt f (f' t) (Icc (-a) b) t) →
      (∀ t ∈ Icc (-a) b, HasDerivWithinAt f' (f'' t) (Icc (-a) b) t) →
      f 0 = c → f' 0 = 0 →
      (∀ t ∈ Icc (-a) b, 0 ≤ f'' t) →
      ∀ t ∈ Icc (-a) b, c ≤ f t := by
    intro c f f' f'' hf_d hf'_d hf0 hf'0 hf''_nn t ht
    have hf'_mono : MonotoneOn f' (Icc (-a) b) :=
      monotoneOn_of_deriv_nonneg (convex_Icc (-a) b)
        (fun s hs => (hf'_d s hs).continuousWithinAt)
        (fun s hs => (hf'_d s (interior_subset hs)).differentiableWithinAt.mono interior_subset)
        (fun s hs => by
          have hsI : s ∈ Icc (-a) b := interior_subset hs
          rw [interior_Icc] at hs
          rw [(hf'_d s hsI).hasDerivAt (Icc_mem_nhds hs.1 hs.2) |>.deriv]
          exact hf''_nn s hsI)
    rcases le_total 0 t with ht0 | ht0
    · have hf_mono : MonotoneOn f (Icc 0 b) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
          (fun s hs => (hf_d s ⟨by linarith [hs.1], hs.2⟩).continuousWithinAt.mono
            (Icc_subset_Icc_left (by linarith)))
          (fun s hs => by
            have hsI : s ∈ Icc (-a) b :=
              ⟨by linarith [(interior_subset hs).1], (interior_subset hs).2⟩
            exact (hf_d s hsI).differentiableWithinAt.mono
              (interior_subset.trans (Icc_subset_Icc_left (by linarith))))
          (fun s hs => by
            have hs0 : s ∈ Icc (0 : ℝ) b := interior_subset hs
            have hsI : s ∈ Icc (-a) b := ⟨by linarith [hs0.1], hs0.2⟩
            rw [interior_Icc] at hs
            rw [(hf_d s hsI).hasDerivAt (Icc_mem_nhds (by linarith [hs.1]) hs.2) |>.deriv]
            have := hf'_mono h0_mem hsI hs0.1
            linarith)
      rw [← hf0]
      exact hf_mono ⟨le_rfl, hb.le⟩ ⟨ht0, ht.2⟩ ht0
    · have hf_anti : AntitoneOn f (Icc (-a) 0) :=
        antitoneOn_of_deriv_nonpos (convex_Icc (-a) 0)
          (fun s hs => (hf_d s ⟨hs.1, hs.2.trans hb.le⟩).continuousWithinAt.mono
            (Icc_subset_Icc_right hb.le))
          (fun s hs => by
            have hsI : s ∈ Icc (-a) b :=
              ⟨(interior_subset hs).1, (interior_subset hs).2.trans hb.le⟩
            exact (hf_d s hsI).differentiableWithinAt.mono
              (interior_subset.trans (Icc_subset_Icc_right hb.le)))
          (fun s hs => by
            have hs0 : s ∈ Icc (-a) 0 := interior_subset hs
            have hsI : s ∈ Icc (-a) b := ⟨hs0.1, hs0.2.trans hb.le⟩
            rw [interior_Icc] at hs
            rw [(hf_d s hsI).hasDerivAt (Icc_mem_nhds hs.1 (by linarith [hs.2])) |>.deriv]
            have := hf'_mono hsI h0_mem hs0.2
            linarith)
      rw [← hf0]
      exact hf_anti ⟨ht.1, ht0⟩ ⟨by linarith, le_rfl⟩ ht0
  intro t ht
  constructor
  · let f : ℝ → ℝ := fun s => φ s - (κ / 2) * s ^ 2
    let f' : ℝ → ℝ := fun s => φ' s - κ * s
    let f'' : ℝ → ℝ := fun s => φ'' s - κ
    have hf_d : ∀ s ∈ Icc (-a) b, HasDerivWithinAt f (f' s) (Icc (-a) b) s := fun s hs => by
      have hq : HasDerivWithinAt (fun x : ℝ => (κ / 2) * x ^ 2) (κ * s) (Icc (-a) b) s := by
        have h1 := (((hasDerivAt_id s).pow 2).const_mul (κ / 2)).hasDerivWithinAt
          (s := Icc (-a) b)
        convert h1 using 1
        · funext x; simp
        · dsimp only [id]; ring
      exact (hφ_d s hs).sub hq
    have hf'_d : ∀ s ∈ Icc (-a) b, HasDerivWithinAt f' (f'' s) (Icc (-a) b) s := fun s hs => by
      have hl : HasDerivWithinAt (fun x : ℝ => κ * x) κ (Icc (-a) b) s := by
        have h1 := ((hasDerivAt_id s).const_mul κ).hasDerivWithinAt (s := Icc (-a) b)
        convert h1 using 1
        · funext x; simp
        · ring
      exact (hφ'_d s hs).sub hl
    have hge := haux ((1 / 2) * r ^ 2) f f' f'' hf_d hf'_d
      (by simp [f, hφ0]) (by simp [f', hφ'0]) (fun s hs => by dsimp only [f'']; linarith [hκ s hs])
      t ht
    dsimp only [f] at hge
    linarith
  · let g : ℝ → ℝ := fun s => (K_hi / 2) * s ^ 2 - φ s
    let g' : ℝ → ℝ := fun s => K_hi * s - φ' s
    let g'' : ℝ → ℝ := fun s => K_hi - φ'' s
    have hg_d : ∀ s ∈ Icc (-a) b, HasDerivWithinAt g (g' s) (Icc (-a) b) s := fun s hs => by
      have hq : HasDerivWithinAt (fun x : ℝ => (K_hi / 2) * x ^ 2) (K_hi * s) (Icc (-a) b) s := by
        have h1 := (((hasDerivAt_id s).pow 2).const_mul (K_hi / 2)).hasDerivWithinAt
          (s := Icc (-a) b)
        convert h1 using 1
        · funext x; simp
        · dsimp only [id]; ring
      exact hq.sub (hφ_d s hs)
    have hg'_d : ∀ s ∈ Icc (-a) b, HasDerivWithinAt g' (g'' s) (Icc (-a) b) s := fun s hs => by
      have hl : HasDerivWithinAt (fun x : ℝ => K_hi * x) K_hi (Icc (-a) b) s := by
        have h1 := ((hasDerivAt_id s).const_mul K_hi).hasDerivWithinAt (s := Icc (-a) b)
        convert h1 using 1
        · funext x; simp
        · ring
      exact hl.sub (hφ'_d s hs)
    have hge := haux (-((1 / 2) * r ^ 2)) g g' g'' hg_d hg'_d
      (by simp [g, hφ0]) (by simp [g', hφ'0])
      (fun s hs => by dsimp only [g'']; linarith [hKhi s hs]) t ht
    dsimp only [g] at hge
    linarith

/-- **Two-sided exit-time bounds.** Under the hypotheses of `twoSided_parabola_enclosure_1D` with
`φ (-a) = φ b = (1 / 2) R²`, BOTH exit times lie in `[√((R² - r²)/K_hi), √((R² - r²)/κ)]`;
nothing relates `a` and `b` beyond this. -/
theorem twoSided_duration_bounds_1D {a b r R κ K_hi : ℝ} {φ φ' φ'' : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hκ_pos : 0 < κ) (hKhi_pos : 0 < K_hi)
    (hφ_d : ∀ t ∈ Icc (-a) b, HasDerivWithinAt φ (φ' t) (Icc (-a) b) t)
    (hφ'_d : ∀ t ∈ Icc (-a) b, HasDerivWithinAt φ' (φ'' t) (Icc (-a) b) t)
    (hφ0 : φ 0 = (1 / 2) * r ^ 2) (hφ'0 : φ' 0 = 0)
    (hφa : φ (-a) = (1 / 2) * R ^ 2) (hφb : φ b = (1 / 2) * R ^ 2)
    (hκ : ∀ t ∈ Icc (-a) b, κ ≤ φ'' t)
    (hKhi : ∀ t ∈ Icc (-a) b, φ'' t ≤ K_hi) :
    (√((R ^ 2 - r ^ 2) / K_hi) ≤ b ∧ b ≤ √((R ^ 2 - r ^ 2) / κ)) ∧
    (√((R ^ 2 - r ^ 2) / K_hi) ≤ a ∧ a ≤ √((R ^ 2 - r ^ 2) / κ)) := by
  have henc := twoSided_parabola_enclosure_1D ha hb hφ_d hφ'_d hφ0 hφ'0 hκ hKhi
  have hb_mem : b ∈ Icc (-a) b := ⟨by linarith, le_rfl⟩
  have ha_mem : -a ∈ Icc (-a) b := ⟨le_rfl, by linarith⟩
  have hB := henc b hb_mem
  have hA := henc (-a) ha_mem
  rw [hφb] at hB
  rw [hφa, neg_sq] at hA
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← Real.sqrt_sq hb.le]; apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ hKhi_pos]; linarith [hB.2]
  · rw [← Real.sqrt_sq hb.le]; apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ hκ_pos]; linarith [hB.1]
  · rw [← Real.sqrt_sq ha.le]; apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ hKhi_pos]; linarith [hA.2]
  · rw [← Real.sqrt_sq ha.le]; apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ hκ_pos]; linarith [hA.1]

end OneD

section ExitTimes

variable {r₀ R c₀ C_g M_Dg tm tp : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- **Exit-time floor from the speed bound.** Both exit times of a unit-speed two-sided grazing
geodesic are at least `(R - ‖γ 0‖) √c₀`: the Euclidean speed is at most `1 / √c₀`. -/
theorem twoSided_exit_times_ge (hc₀ : 0 < c₀) (hCg : 0 < C_g) (hMDg_nn : 0 ≤ M_Dg)
    (hconv : (3 / (2 * c₀)) * M_Dg * R < 1)
    (hg_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g x u w = g x w u)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hg_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (Metric.closedBall 0 R) x)
    (hg_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g x w w)
    (hg_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g x w w ≤ C_g * ‖w‖ ^ 2)
    (hDg_bd : ∀ x ∈ outerShell3D r₀ R, ∀ u v w : EuclideanSpace ℝ (Fin 3),
      |Dg x u v w| ≤ M_Dg * ‖u‖ * ‖v‖ * ‖w‖)
    (hgeo : IsTwoSidedGrazingGeodesic3D g Dg γ γ' γ'' r₀ R tm tp)
    (hunit : g (γ 0) (γ' 0) (γ' 0) = 1) :
    (R - ‖γ 0‖) * √c₀ ≤ tp ∧ (R - ‖γ 0‖) * √c₀ ≤ tm := by
  obtain ⟨-, -, -, -, -, hdrift⟩ := twoSided_grazing_geodesic_bounds_3D hc₀ hCg hMDg_nn hconv
    hg_symm hg_c hg_d hg_lo hg_hi hDg_bd hgeo hunit
  have hs : 0 < √c₀ := Real.sqrt_pos.2 hc₀
  have hP := (hdrift tp ⟨by linarith [hgeo.htm, hgeo.htp], le_rfl⟩).1
  have hN := (hdrift (-tm) ⟨le_rfl, by linarith [hgeo.htm, hgeo.htp]⟩).1
  rw [abs_of_pos hgeo.htp] at hP
  rw [abs_neg, abs_of_pos hgeo.htm] at hN
  have tri : ∀ s : ℝ, ‖γ s‖ = R → ‖γ s - γ 0‖ ≤ (1 / √c₀) * |s| → (R - ‖γ 0‖) * √c₀ ≤ |s| := by
    intro s hRs hd
    have h1 : R - ‖γ 0‖ ≤ ‖γ s - γ 0‖ := by
      have := norm_sub_norm_le (γ s) (γ 0); rw [hRs] at this; exact this
    have h2 : (R - ‖γ 0‖) ≤ |s| / √c₀ := by
      calc R - ‖γ 0‖ ≤ (1 / √c₀) * |s| := h1.trans hd
        _ = |s| / √c₀ := by ring
    rwa [le_div_iff₀ hs] at h2
  constructor
  · have := tri tp hgeo.bdry_pos (by rw [abs_of_pos hgeo.htp]; exact hP)
    rwa [abs_of_pos hgeo.htp] at this
  · have := tri (-tm) hgeo.bdry_neg (by rw [abs_neg, abs_of_pos hgeo.htm]; exact hN)
    rwa [abs_neg, abs_of_pos hgeo.htm] at this

/-- **Uniform positive floor for both exit times.** If the launch point satisfies
`‖γ 0‖ ≤ r_max < R`, then `0 < τ_min(r_max) := (R - r_max) √c₀ ≤ min tm tp`. The floor depends
only on `r_max`, `R` and the coercivity constant `c₀`, not on the geodesic. -/
theorem twoSided_exit_times_uniform_floor {r_max : ℝ} (hc₀ : 0 < c₀) (hCg : 0 < C_g)
    (hMDg_nn : 0 ≤ M_Dg)
    (hconv : (3 / (2 * c₀)) * M_Dg * R < 1)
    (hg_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g x u w = g x w u)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hg_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (Metric.closedBall 0 R) x)
    (hg_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g x w w)
    (hg_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g x w w ≤ C_g * ‖w‖ ^ 2)
    (hDg_bd : ∀ x ∈ outerShell3D r₀ R, ∀ u v w : EuclideanSpace ℝ (Fin 3),
      |Dg x u v w| ≤ M_Dg * ‖u‖ * ‖v‖ * ‖w‖)
    (hgeo : IsTwoSidedGrazingGeodesic3D g Dg γ γ' γ'' r₀ R tm tp)
    (hunit : g (γ 0) (γ' 0) (γ' 0) = 1) (hr : ‖γ 0‖ ≤ r_max) (hrR : r_max < R) :
    0 < (R - r_max) * √c₀ ∧ (R - r_max) * √c₀ ≤ min tm tp := by
  have hs : 0 < √c₀ := Real.sqrt_pos.2 hc₀
  obtain ⟨hp, hm⟩ := twoSided_exit_times_ge hc₀ hCg hMDg_nn hconv hg_symm hg_c hg_d hg_lo hg_hi
    hDg_bd hgeo hunit
  have hmono : (R - r_max) * √c₀ ≤ (R - ‖γ 0‖) * √c₀ :=
    mul_le_mul_of_nonneg_right (by linarith) hs.le
  exact ⟨mul_pos (by linarith) hs, le_min (hmono.trans hm) (hmono.trans hp)⟩

/-- **Two-sided exit-time bounds on the geodesic.** With `κ = (1 - (3/(2c₀)) M R)/C_g` and
`K = (1 + (3/(2c₀)) M R)/c₀`, EACH exit time lies in `[√((R² - ‖γ 0‖²)/K), √((R² - ‖γ 0‖²)/κ)]`.
This is the `tm ≠ tp`-free form of the `NC-5` duration scaling. -/
theorem twoSided_exit_times_bounds (hc₀ : 0 < c₀) (hCg : 0 < C_g) (hMDg_nn : 0 ≤ M_Dg)
    (hconv : (3 / (2 * c₀)) * M_Dg * R < 1)
    (hg_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g x u w = g x w u)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hg_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (Metric.closedBall 0 R) x)
    (hg_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g x w w)
    (hg_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g x w w ≤ C_g * ‖w‖ ^ 2)
    (hDg_bd : ∀ x ∈ outerShell3D r₀ R, ∀ u v w : EuclideanSpace ℝ (Fin 3),
      |Dg x u v w| ≤ M_Dg * ‖u‖ * ‖v‖ * ‖w‖)
    (hgeo : IsTwoSidedGrazingGeodesic3D g Dg γ γ' γ'' r₀ R tm tp)
    (hunit : g (γ 0) (γ' 0) (γ' 0) = 1) :
    let κ := (1 - (3 / (2 * c₀)) * M_Dg * R) / C_g
    let K := (1 + (3 / (2 * c₀)) * M_Dg * R) / c₀
    (√((R ^ 2 - ‖γ 0‖ ^ 2) / K) ≤ tp ∧ tp ≤ √((R ^ 2 - ‖γ 0‖ ^ 2) / κ)) ∧
    (√((R ^ 2 - ‖γ 0‖ ^ 2) / K) ≤ tm ∧ tm ≤ √((R ^ 2 - ‖γ 0‖ ^ 2) / κ)) := by
  dsimp only
  obtain ⟨hφ_d, hφ'_d, -, -, hφ''_bd, -⟩ := twoSided_grazing_geodesic_bounds_3D hc₀ hCg hMDg_nn
    hconv hg_symm hg_c hg_d hg_lo hg_hi hDg_bd hgeo hunit
  have hκ_pos : 0 < (1 - (3 / (2 * c₀)) * M_Dg * R) / C_g := div_pos (by linarith) hCg
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hgeo.in_shell 0
    ⟨by linarith [hgeo.htm], hgeo.htp.le⟩).2
  have hK_pos : 0 < (1 + (3 / (2 * c₀)) * M_Dg * R) / c₀ := div_pos (by positivity) hc₀
  exact twoSided_duration_bounds_1D (r := ‖γ 0‖) (R := R) hgeo.htm hgeo.htp hκ_pos hK_pos
    hφ_d hφ'_d rfl hgeo.tan_zero (by simp only [hgeo.bdry_neg]) (by simp only [hgeo.bdry_pos])
    (fun t ht => (hφ''_bd t ht).1) (fun t ht => (hφ''_bd t ht).2)

end ExitTimes

section Witness

/-- The radial index `n(r) = 1 + r² / 100` of Carbon's witness metric is `(1/50)`-Lipschitz on
`[0, 1]`. -/
lemma abs_quadIndex_sub_le {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    |quadIndex 1 (1 / 100) a - quadIndex 1 (1 / 100) b| ≤ (1 / 50) * |a - b| := by
  have h : quadIndex 1 (1 / 100) a - quadIndex 1 (1 / 100) b = (1 / 100) * (a + b) * (a - b) := by
    simp only [quadIndex]; ring
  rw [h, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100),
    abs_of_nonneg (by linarith : 0 ≤ a + b)]
  nlinarith [mul_nonneg (by linarith : 0 ≤ 2 - (a + b)) (abs_nonneg (a - b))]

lemma quadIndex_mem_Icc {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    1 ≤ quadIndex 1 (1 / 100) a ∧ quadIndex 1 (1 / 100) a ≤ 101 / 100 := by
  simp only [quadIndex]; constructor <;> nlinarith

/-- **Lipschitz bound for the metric.** On the unit ball,
`‖g_ε x - g_ε y‖ ≤ (1/20 + 2|ε|) ‖x - y‖` (operator norm of bilinear maps). -/
theorem nonRadialAnisoCurvedMetric3D_lipschitz {ε : ℝ} {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖nonRadialAnisoCurvedMetric3D ε x - nonRadialAnisoCurvedMetric3D ε y‖ ≤
      (1 / 20 + 2 * |ε|) * ‖x - y‖ := by
  set e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by simp [e0]
  set nx := quadIndex 1 (1 / 100) ‖x‖
  set ny := quadIndex 1 (1 / 100) ‖y‖
  have hnx := quadIndex_mem_Icc (norm_nonneg x) hx
  have hny := quadIndex_mem_Icc (norm_nonneg y) hy
  have hD : |nx - ny| ≤ (1 / 50) * ‖x - y‖ :=
    (abs_quadIndex_sub_le (norm_nonneg x) hx (norm_nonneg y) hy).trans
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by norm_num))
  have h1 : |nx ^ 2 - ny ^ 2| ≤ (1 / 20) * ‖x - y‖ := by
    have : nx ^ 2 - ny ^ 2 = (nx - ny) * (nx + ny) := by ring
    rw [this, abs_mul, abs_of_nonneg (by linarith : 0 ≤ nx + ny)]
    have hn : nx + ny ≤ 202 / 100 := by linarith
    calc |nx - ny| * (nx + ny) ≤ ((1 / 50) * ‖x - y‖) * (202 / 100) :=
          mul_le_mul hD hn (by linarith) (by positivity)
      _ ≤ (1 / 20) * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]
  have h3 : |ε * inner ℝ e0 (x - y)| ≤ |ε| * ‖x - y‖ := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa [he0] using abs_real_inner_le_norm e0 (x - y)
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u w => ?_
  have hu : (nonRadialAnisoCurvedMetric3D ε x - nonRadialAnisoCurvedMetric3D ε y) u w =
      (nx ^ 2 - ny ^ 2) * inner ℝ u w + (ε * inner ℝ e0 (x - y)) * anisoShear01 u w := by
    simp only [nonRadialAnisoCurvedMetric3D, sub_apply,
      add_apply, smul_apply, conformalMetric_apply,
      smul_eq_mul, inner_sub_right, nx, ny, e0]
    ring
  have h2 : |inner ℝ u w| ≤ ‖u‖ * ‖w‖ := abs_real_inner_le_norm u w
  have h4 := anisoShear01_abs_le u w
  rw [hu, Real.norm_eq_abs]
  calc |(nx ^ 2 - ny ^ 2) * inner ℝ u w + (ε * inner ℝ e0 (x - y)) * anisoShear01 u w|
      ≤ |nx ^ 2 - ny ^ 2| * |inner ℝ u w| + |ε * inner ℝ e0 (x - y)| * |anisoShear01 u w| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ ((1 / 20) * ‖x - y‖) * (‖u‖ * ‖w‖) + (|ε| * ‖x - y‖) * (2 * ‖u‖ * ‖w‖) :=
        add_le_add (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
          (mul_le_mul h3 h4 (abs_nonneg _) (by positivity))
    _ = (1 / 20 + 2 * |ε|) * ‖x - y‖ * ‖u‖ * ‖w‖ := by ring

/-- **Lipschitz bound for the metric derivative.** On the unit ball,
`|Dg_ε x u v w - Dg_ε y u v w| ≤ (1/20) ‖x - y‖ ‖u‖ ‖v‖ ‖w‖`; the shear part of `Dg_ε` does not
depend on the base point. -/
theorem nonRadialAnisoCurvedMetric3DDeriv_lipschitz {ε : ℝ} {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (u v w : EuclideanSpace ℝ (Fin 3)) :
    |nonRadialAnisoCurvedMetric3DDeriv ε x u v w - nonRadialAnisoCurvedMetric3DDeriv ε y u v w| ≤
      (1 / 20) * ‖x - y‖ * ‖u‖ * ‖v‖ * ‖w‖ := by
  set nx := quadIndex 1 (1 / 100) ‖x‖
  set ny := quadIndex 1 (1 / 100) ‖y‖
  have hnx := quadIndex_mem_Icc (norm_nonneg x) hx
  have hD : |nx - ny| ≤ (1 / 50) * ‖x - y‖ :=
    (abs_quadIndex_sub_le (norm_nonneg x) hx (norm_nonneg y) hy).trans
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by norm_num))
  have hu : nonRadialAnisoCurvedMetric3DDeriv ε x u v w -
      nonRadialAnisoCurvedMetric3DDeriv ε y u v w =
      (4 / 100) * inner ℝ u v * (nx * inner ℝ (x - y) w + (nx - ny) * inner ℝ y w) := by
    simp only [nonRadialAnisoCurvedMetric3DDeriv, add_apply,
      smul_apply, innerSL_apply_apply, smul_eq_mul, inner_sub_left, nx, ny]
    ring
  have huv : |inner ℝ u v| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
  have hxw : |inner ℝ (x - y) w| ≤ ‖x - y‖ * ‖w‖ := abs_real_inner_le_norm _ _
  have hyw : |inner ℝ y w| ≤ ‖w‖ := by
    calc |inner ℝ y w| ≤ ‖y‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hy (norm_nonneg _)
      _ = ‖w‖ := one_mul _
  have hin : |nx * inner ℝ (x - y) w + (nx - ny) * inner ℝ y w| ≤ (103 / 100) * ‖x - y‖ * ‖w‖ := by
    calc |nx * inner ℝ (x - y) w + (nx - ny) * inner ℝ y w|
        ≤ |nx| * |inner ℝ (x - y) w| + |nx - ny| * |inner ℝ y w| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (101 / 100) * (‖x - y‖ * ‖w‖) + ((1 / 50) * ‖x - y‖) * ‖w‖ := by
          rw [abs_of_nonneg (by linarith : 0 ≤ nx)]
          exact add_le_add (mul_le_mul hnx.2 hxw (abs_nonneg _) (by norm_num))
            (mul_le_mul hD hyw (abs_nonneg _) (by positivity))
      _ = (103 / 100) * ‖x - y‖ * ‖w‖ := by ring
  rw [hu, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 100)]
  calc 4 / 100 * |inner ℝ u v| * |nx * inner ℝ (x - y) w + (nx - ny) * inner ℝ y w|
      ≤ 4 / 100 * (‖u‖ * ‖v‖) * ((103 / 100) * ‖x - y‖ * ‖w‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left huv (by norm_num)) hin (abs_nonneg _)
          (by positivity)
    _ ≤ (1 / 20) * ‖x - y‖ * ‖u‖ * ‖v‖ * ‖w‖ := by
        have : 0 ≤ ‖x - y‖ * ‖u‖ * ‖v‖ * ‖w‖ := by positivity
        nlinarith

/-- **Concrete non-radial witness for two-sided grazing existence.** On Carbon's genuinely
non-radial, off-diagonal anisotropic metric `g = nonRadialAnisoCurvedMetric3D (1 / 10)` on
`outerShell3D (1 / 2) 1`, every `g`-unit vector tangent to a sphere at a point with
`1/2 < ‖x₀‖ < 1` launches a two-sided grazing geodesic, and both of its exit times are at least
`(1 - ‖x₀‖) √(1/2)`. -/
theorem exists_twoSided_grazing_geodesic_nonRadialAniso_3D {x₀ v₀ : EuclideanSpace ℝ (Fin 3)}
    (h0 : 1 / 2 < ‖x₀‖ ∧ ‖x₀‖ < 1) (htan : inner ℝ x₀ v₀ = 0)
    (hunit : nonRadialAnisoCurvedMetric3D (1 / 10) x₀ v₀ v₀ = 1) :
    ∃ (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)) (tm tp : ℝ),
      IsTwoSidedGrazingGeodesic3D (nonRadialAnisoCurvedMetric3D (1 / 10))
        (nonRadialAnisoCurvedMetric3DDeriv (1 / 10)) γ γ' γ'' (1 / 2) 1 tm tp ∧
      γ 0 = x₀ ∧ γ' 0 = v₀ ∧ (1 - ‖x₀‖) * √(1 / 2) ≤ min tm tp := by
  have W := quadIndex_nonradial_aniso_convex_foliation_witness_3D
    (ε := 1 / 10) (by rw [abs_of_pos (by norm_num)])
  dsimp only at W
  obtain ⟨hsymm, hcont, hderiv, hlo, hhi, hDg, hconv, -, -⟩ := W
  have hshell : ∀ x ∈ outerShell3D (1 / 2 : ℝ) 1, ‖x‖ ≤ 1 := fun x hx => hx.2
  obtain ⟨γ, γ', γ'', tm, tp, hgeo, hγ0, hγ'0⟩ :=
    exists_twoSided_grazing_geodesic_3D (r₀ := 1 / 2) (C_g := 2) (M := 1 / 4)
      (Lg := 1 / 20 + 2 * |(1 / 10 : ℝ)|) (L := 1 / 20) (R := 1) (c₀ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) (by norm_num)
      hconv hsymm hcont hderiv hlo hhi hDg
      (fun x hx y hy => nonRadialAnisoCurvedMetric3D_lipschitz (hshell x hx) (hshell y hy))
      (fun x hx y hy u v w =>
        nonRadialAnisoCurvedMetric3DDeriv_lipschitz (hshell x hx) (hshell y hy) u v w)
      h0 htan hunit
  refine ⟨γ, γ', γ'', tm, tp, hgeo, hγ0, hγ'0, ?_⟩
  have hfl := twoSided_exit_times_uniform_floor (r_max := ‖x₀‖) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) ≤ 1 / 4) hconv hsymm hcont hderiv hlo hhi
    hDg hgeo (by rw [hγ0, hγ'0]; exact hunit) (by rw [hγ0]) h0.2
  exact hfl.2

/-- The witness is not vacuous: `x₀ = (3/4) e₀`, `v₀ = (1600/1609) e₁` satisfy its hypotheses, so a
two-sided grazing geodesic of `nonRadialAnisoCurvedMetric3D (1 / 10)` exists with both exit times at
least `(1/4) √(1/2)`. -/
theorem exists_twoSided_grazing_geodesic_nonRadialAniso_3D_example :
    ∃ (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)) (tm tp : ℝ),
      IsTwoSidedGrazingGeodesic3D (nonRadialAnisoCurvedMetric3D (1 / 10))
        (nonRadialAnisoCurvedMetric3DDeriv (1 / 10)) γ γ' γ'' (1 / 2) 1 tm tp ∧
      γ 0 = EuclideanSpace.single 0 (3 / 4) ∧ γ' 0 = EuclideanSpace.single 1 (1600 / 1609) ∧
      (1 / 4) * √(1 / 2) ≤ min tm tp := by
  have hn : ‖(EuclideanSpace.single (0 : Fin 3) (3 / 4 : ℝ))‖ = 3 / 4 := by
    simp only [PiLp.norm_single, Real.norm_eq_abs]; norm_num
  obtain ⟨γ, γ', γ'', tm, tp, h, h0, h1, h2⟩ :=
    exists_twoSided_grazing_geodesic_nonRadialAniso_3D
      (x₀ := EuclideanSpace.single 0 (3 / 4)) (v₀ := EuclideanSpace.single 1 (1600 / 1609))
      (by rw [hn]; norm_num)
      (by simp [EuclideanSpace.inner_single_left])
      (by
        simp only [nonRadialAnisoCurvedMetric3D, add_apply,
          smul_apply, conformalMetric_apply, anisoShear01_apply, hn,
          smul_eq_mul, EuclideanSpace.inner_single_left, quadIndex]
        norm_num)
  refine ⟨γ, γ', γ'', tm, tp, h, h0, h1, ?_⟩
  rw [hn] at h2; norm_num at h2 ⊢; exact h2

end Witness

end MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
