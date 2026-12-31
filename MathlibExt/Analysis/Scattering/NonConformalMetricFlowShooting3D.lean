/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonRadialConformalSantaloAssembly3D

/-!
# Track NC / `NC-1`: Non-Conformal 3D Boundary Metric Determination, General-Metric Fermat–Gauss
Lens Equality, Geodesic Shooting Stability & Outer-Shell Partial-Data Contraction Rigidity

Advances the **non-conformal** 3D Riemannian boundary rigidity program around arbitrary-amplitude
curved Herglotz radial backgrounds `g₀(x) = n(‖x‖)² |dx|²` on `B_R ⊂ ℝ³`, stacked on
`NonRadialConformalSantaloAssembly3D` (`#1512`) and `NonRadialMetricGeodesicVariation3D` (`#1503`).

Unlike conformal-only rigidity (`e^{2μ} I` vs `e^{2ν} I`, already formalized on a cube in
`ChironTheCentaur/rh-lab-curved-3d-tensor-tomography-mukhometov-rigidity`), the results in this
module apply to **arbitrary 6-component symmetric positive-definite metrics** `g₁ = g₀ + h` (no
conformal or diagonal structure assumed) and localize to an **outer shell** `r₀ ≤ ‖x‖ ≤ R` with
**no global simplicity or non-trapping hypothesis on the interior core `‖x‖ < r₀`**.

## Main Results

1. **Section 1 — Michel's Unconditional Non-Conformal 3D Tangential Boundary Metric Determination
   & Quantitative Stability:**
   - `sym_psd_cauchy_schwarz`: coordinate-free Cauchy–Schwarz inequality for any symmetric positive
     semidefinite bilinear form `B : V →L[ℝ] V →L[ℝ] ℝ`.
   - `riemBdryDist_general_le_chord`, `riemBdryDist_general_ge_frozen`: straight-chord upper bound
     and frozen-coefficient `g_x`-Cauchy–Schwarz FTC lower bound for any continuous symmetric
     uniformly coercive metric `g` on `Metric.closedBall 0 R`.
   - `general_metric_bdryDist_arc_slope_tendsto_3D`: exact tangential short-arc distance slope
     `lim_{s → 0⁺} riemBdryDist g R x (sphereArc R x u s) / (R * s) = √(g x u u)`.
   - `michel_nonconformal_boundary_tangential_determination_3D`: equal boundary distances
     `riemBdryDist g₁ R = riemBdryDist g₂ R` (even on any neighborhood of `x` in `S²_R`)
     unconditionally determine the full tangential metric tensor `g₁ x u w = g₂ x u w` for all
     `u, w ∈ T_x S²_R`, with zero ODE or smoothness assumptions beyond continuity.
   - `michel_nonconformal_boundary_tangential_stability_3D`: quantitative boundary Lipschitz
     stability `|√(g₁ x u u) - √(g₂ x u u)| ≤ L_d` from `|d_{g₁} - d_{g₂}| ≤ L_d ‖y - x‖`.

2. **Section 2 — General Non-Conformal 3D Boundary-Variation Fermat–Gauss Lemma & Lens/Covector
   Rigidity:**
   - `general_geodesic_boundary_variation_in_ball`: metric-independent 3-zone admissibility of
     `c_s(t) = γ t + (1 - t)² • (sphereArc R x u s - x)` in `Metric.closedBall 0 R`.
   - `general_metric_fermat_gauss_lemma_3D`: for any `C¹` symmetric SPD metric `(g, Dg_op)` and any
     minimizing non-radial geodesic `γ` entering strictly inward at `x ∈ S²_R`, staying strictly in
     `B_R`, and exiting transversally at `y ∈ S²_R`, Fermat's Theorem + `#1503`'s exact first
     variation of Riemannian energy yield `D₀ = -g x (γ' 0) (R • u) / √(g x (γ' 0) (γ' 0))`.
   - `general_metric_equal_bdryDist_implies_equal_tangential_covector_3D`: equal boundary distances
     for two arbitrary `C¹` SPD metrics force identical unit-speed tangential entry covectors on
     `T_x S²_R`.
   - `general_metric_boundary_normal_equal_initial_velocity_3D`: when `g₁ x = g₂ x` on `S²_R`
     (boundary-normal gauge on top of Michel's tangential determination), equal boundary distances
     force identical initial geodesic velocities `γ₁' 0 = γ₂' 0`.

3. **Section 3 — Discharged Non-Conformal Geodesic Shooting Stability & Outer-Shell Partial-Data
   Stefanov–Uhlmann Contraction Rigidity (conditional; no hypothesis on `h` in the core):**
   - `nonconformal_ivp_shooting_stability_3D`, `nonconformal_equal_lens_shooting_stability_3D`,
     `nonconformal_bvp_nonconjugate_shooting_stability_3D`: explicit `C¹` trajectory stability for
     general 6-component perturbations `g₁ = g₀ + h` around curved radial `g₀`, discharging
     `#1503`'s `hcurve_stab` directly from `christoffel_sub_norm_le` and
     `nonradial_geodesic_gronwall_stability`.
   - `outer_shell_stefanov_uhlmann_pseudolinearization_3D`: two-sided quadratic pseudolinearization
     strictly localized to the outer shell `A(r₀, R) = {z | r₀ ≤ ‖z‖ ≤ R}` using only shell-confined
     chords, with zero metric perturbation hypothesis on the interior core `‖z‖ < r₀`.
   - `outer_shell_nonconformal_contraction_rigidity_3D` &
     `outer_shell_nonconformal_diffeo_rigidity_3D`: non-conformal contraction rigidity on `A(r₀, R)`
     (and gauge-free diffeomorphism pullback form via `#1503`'s `riemBdryDist_diffeo_invariant`)
     matching the `NC-3` stability upgrade of `#1500` (`D16g`).

4. **Section 4 — Concrete Non-Conformal 3D Anisotropic Witness around Curved `quadIndex 1 10`:**
   - `anisoShearTensor3D`, `quadIndex_anisoShear_boundary_rigidity_witness_3D`: explicit
     non-diagonal anisotropic perturbation `ε (dx₀ ⊗ dx₁ + dx₁ ⊗ dx₀)` of the strongly curved
     Herglotz ball `(1 + 10 ‖x‖²)² I` on `B_1`, proving unconditionally that equal boundary
     distances force `ε = 0` via `michel_nonconformal_boundary_tangential_determination_3D`.

## References

* P. Stefanov, G. Uhlmann, *Rigidity for metrics with the same lengths of geodesics*,
  Math. Res. Lett. 5 (1998), 83–96.
* P. Stefanov, G. Uhlmann, *Boundary rigidity and stability for generic simple metrics*,
  J. Amer. Math. Soc. 18 (2005), 975–1003.
-/

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
open MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
open MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
open MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
open MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonRadialConformalGeodesicShooting3D
open MathlibExt.Analysis.Scattering.NonRadialConformalHerglotzBackground3D
open MathlibExt.Analysis.Scattering.NonRadialConformalSantaloAssembly3D

namespace MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D

set_option autoImplicit false

@[expose] public section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ## Section 1: Michel's Unconditional Non-Conformal 3D Tangential Boundary Determination -/

omit [CompleteSpace V] in
/-- Coordinate-free Cauchy–Schwarz inequality for any symmetric positive semidefinite continuous
bilinear form `B : V →L[ℝ] V →L[ℝ] ℝ`. -/
theorem sym_psd_cauchy_schwarz {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hB_symm : ∀ u w : V, B u w = B w u)
    (hB_psd : ∀ v : V, 0 ≤ B v v) (u w : V) :
    (B u w) ^ 2 ≤ B u u * B w w := by
  have hquad : ∀ t : ℝ, 0 ≤ B u u + 2 * t * B u w + t ^ 2 * B w w := fun t => by
    have h0 := hB_psd (u + t • w)
    have hexp : B (u + t • w) (u + t • w) = B u u + 2 * t * B u w + t ^ 2 * B w w := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hB_symm w u]
      ring
    linarith
  rcases eq_or_lt_of_le (hB_psd w) with hw0 | hw_pos
  · have hbuw : B u w = 0 := by
      by_contra hne
      have ht := hquad (-(B u u + 1) / (2 * B u w))
      rw [← hw0, mul_zero, add_zero] at ht
      have hmul : 2 * (-(B u u + 1) / (2 * B u w)) * B u w = -(B u u + 1) := by
        field_simp [hne]
      linarith
    rw [hbuw, sq, mul_zero, ← hw0, mul_zero]
  · have ht := hquad (-(B u w) / B w w)
    have hmul : B u u + 2 * (-(B u w) / B w w) * B u w +
        (-(B u w) / B w w) ^ 2 * B w w =
        (B u u * B w w - (B u w) ^ 2) / B w w := by
      field_simp [hw_pos.ne']
      ring
    rw [hmul, le_div_iff₀ hw_pos, zero_mul] at ht
    linarith

omit [CompleteSpace V] in
/-- Square-root form of Cauchy–Schwarz for any symmetric PSD bilinear form `B`. -/
theorem sym_psd_abs_le_sqrt_mul {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hB_symm : ∀ u w : V, B u w = B w u)
    (hB_psd : ∀ v : V, 0 ≤ B v v) (u w : V) :
    |B u w| ≤ √(B u u) * √(B w w) := by
  have hsq : |B u w| ^ 2 ≤ (√(B u u) * √(B w w)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (hB_psd u), Real.sq_sqrt (hB_psd w)]
    exact sym_psd_cauchy_schwarz hB_symm hB_psd u w
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).1 hsq

omit [CompleteSpace V] in
/-- **General Metric Straight-Chord Upper Bound:**
For any continuous PSD metric `g` on `Metric.closedBall 0 R`, if
`g z (y - x) (y - x) ≤ M ^ 2` for all `z ∈ closedBall x ‖y - x‖ ∩ closedBall 0 R` (`0 ≤ M`),
then `riemBdryDist g R x y ≤ M`. -/
theorem riemBdryDist_general_le_chord {R M : ℝ} {x y : V} {g : V → V →L[ℝ] V →L[ℝ] ℝ}
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hM_nn : 0 ≤ M)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hM : ∀ z ∈ Metric.closedBall x ‖y - x‖ ∩ Metric.closedBall (0 : V) R,
      g z (y - x) (y - x) ≤ M ^ 2) :
    riemBdryDist g R x y ≤ M := by
  let c := segmentAdmissible hx hy
  refine (riemBdryDist_le g c).trans ?_
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hγ_m : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R) :=
    fun t ht => by simpa [Metric.mem_closedBall, dist_zero_right] using c.in_ball t ht
  have hcont : ContinuousOn (fun t => √(g (c.γ t) (c.γ' t) (c.γ' t))) (Icc 0 1) :=
    Real.continuous_sqrt.comp_continuousOn
      (((hg_c.comp hγ_c hγ_m).clm_apply c.cont_deriv).clm_apply c.cont_deriv)
  have hint := hcont.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const
    (f := fun t => √(g (c.γ t) (c.γ' t) (c.γ' t))) (g := fun _ => M) fun t ht => by
      have hcγ : c.γ t ∈ Metric.closedBall x ‖y - x‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub : c.γ t - x = t • (y - x) := by simp only [c, segmentAdmissible]; module
        rw [hsub, norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      have hle := hM _ ⟨hcγ, hγ_m ht⟩
      have hc' : c.γ' t = y - x := rfl
      rw [hc']
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq hM_nn)
  simpa [riemLen] using hmono

/-- **Frozen-Coefficient `g_x`-Cauchy–Schwarz FTC Lower Bound:**
For any continuous, symmetric, `c₀`-coercive non-conformal metric `g` on `Metric.closedBall 0 R`,
if `(1 - ε) * g x v v ≤ g z v v` on `closedBall x δ ∩ closedBall 0 R` (`0 < δ`, `0 ≤ ε ≤ 1`) and
`√(g x (y - x) (y - x)) ≤ √c₀ * δ`, then
`√(1 - ε) * √(g x (y - x) (y - x)) ≤ riemBdryDist g R x y`. -/
theorem riemBdryDist_general_ge_frozen {R c₀ δ ε : ℝ} {x y : V}
    {g : V → V →L[ℝ] V →L[ℝ] ℝ}
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hc₀ : 0 < c₀) (_hδ : 0 < δ)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1)
    (hg_symm : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ u w : V, g z u w = g z w u)
    (hg_lo : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ v : V, c₀ * ‖v‖ ^ 2 ≤ g z v v)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hclose : ∀ z ∈ Metric.closedBall x δ ∩ Metric.closedBall (0 : V) R, ∀ v : V,
      (1 - ε) * g x v v ≤ g z v v)
    (hsmall : √(g x (y - x) (y - x)) ≤ √c₀ * δ) :
    √(1 - ε) * √(g x (y - x) (y - x)) ≤ riemBdryDist g R x y := by
  have hx_ball : x ∈ Metric.closedBall (0 : V) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hg_psd : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ v : V, 0 ≤ g z v v :=
    fun z hz v => (mul_nonneg hc₀.le (sq_nonneg _)).trans (hg_lo z hz v)
  by_cases hxy : y = x
  · subst hxy
    simp only [sub_self, map_zero, Real.sqrt_zero, mul_zero]
    exact riemBdryDist_nonneg g hx hx
  have hgx_pos : 0 < g x (y - x) (y - x) :=
    lt_of_lt_of_le (mul_pos hc₀ (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy)) 2))
      (hg_lo x hx_ball (y - x))
  set N : ℝ := √(g x (y - x) (y - x))
  have hN_pos : 0 < N := Real.sqrt_pos.2 hgx_pos
  refine le_riemBdryDist g hx hy fun c => ?_
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hγ_m : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R) :=
    fun t ht => by simpa [Metric.mem_closedBall, dist_zero_right] using c.in_ball t ht
  have hlen_c : ContinuousOn (fun t => √(g (c.γ t) (c.γ' t) (c.γ' t))) (Icc 0 1) :=
    Real.continuous_sqrt.comp_continuousOn
      (((hg_c.comp hγ_c hγ_m).clm_apply c.cont_deriv).clm_apply c.cont_deriv)
  have hint_len : IntervalIntegrable (fun t => √(g (c.γ t) (c.γ' t) (c.γ' t))) volume 0 1 :=
    hlen_c.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  by_cases hall : ∀ t ∈ Icc (0 : ℝ) 1, ‖c.γ t - x‖ ≤ δ
  · let v₀ : V := N⁻¹ • (y - x)
    have hv₀_unit : g x v₀ v₀ = 1 := by
      dsimp only [v₀]
      simp only [map_smul, smul_apply, smul_eq_mul]
      have hNsq : g x (y - x) (y - x) = N ^ 2 := (Real.sq_sqrt hgx_pos.le).symm
      rw [hNsq]; field_simp [hN_pos.ne']
    let L₀ : V →L[ℝ] ℝ := (g x).flip v₀
    have hL₀_apply : ∀ v : V, L₀ v = g x v v₀ := fun v => rfl
    have hftc_d : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s => L₀ (c.γ s)) (g x (c.γ' t) v₀) (Icc 0 1) t := fun t ht =>
      L₀.hasFDerivAt.comp_hasDerivWithinAt t (c.hasDeriv t ht)
    have hL₀_int : IntervalIntegrable (fun t => g x (c.γ' t) v₀) volume 0 1 :=
      (L₀.continuous.continuousOn.comp c.cont_deriv (mapsTo_univ _ _)).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one
    have hftc : ∫ t in (0 : ℝ)..1, g x (c.γ' t) v₀ = N := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s => L₀ (c.γ s))
        zero_le_one (fun t ht => (hftc_d t ht).continuousWithinAt)
        (fun t ht => (hftc_d t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
        hL₀_int
      rw [h, c.end_eq, c.start_eq, ← map_sub]
      rw [hL₀_apply]
      dsimp only [v₀]
      simp only [map_smul, smul_eq_mul]
      have hNsq : g x (y - x) (y - x) = N ^ 2 := (Real.sq_sqrt hgx_pos.le).symm
      rw [hNsq]; field_simp [hN_pos.ne']
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
        √(1 - ε) * g x (c.γ' t) v₀ ≤ √(g (c.γ t) (c.γ' t) (c.γ' t)) := by
      intro t ht
      have hcs : g x (c.γ' t) v₀ ≤ √(g x (c.γ' t) (c.γ' t)) := by
        have h1 := (le_abs_self _).trans
          (sym_psd_abs_le_sqrt_mul (hg_symm x hx_ball) (hg_psd x hx_ball) (c.γ' t) v₀)
        rwa [hv₀_unit, Real.sqrt_one, mul_one] at h1
      have hmem : c.γ t ∈ Metric.closedBall x δ ∩ Metric.closedBall (0 : V) R :=
        ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hall t ht, hγ_m ht⟩
      have hcomp := hclose _ hmem (c.γ' t)
      have hsq := Real.sqrt_le_sqrt hcomp
      rw [Real.sqrt_mul (by linarith : 0 ≤ 1 - ε)] at hsq
      exact (mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)).trans hsq
    calc √(1 - ε) * N
        = √(1 - ε) * ∫ t in (0 : ℝ)..1, g x (c.γ' t) v₀ := by rw [hftc]
      _ = ∫ t in (0 : ℝ)..1, √(1 - ε) * g x (c.γ' t) v₀ :=
          (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ riemLen g c.γ c.γ' :=
          intervalIntegral.integral_mono_on zero_le_one (hL₀_int.const_mul _) hint_len hpt
  · push Not at hall
    obtain ⟨t₁, ht₁I, ht₁⟩ := hall
    let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | δ ≤ ‖c.γ t - x‖}
    have hS_ne : S.Nonempty := ⟨t₁, ht₁I, ht₁.le⟩
    have hdist_c : ContinuousOn (fun t => ‖c.γ t - x‖) (Icc 0 1) :=
      continuous_norm.continuousOn.comp (hγ_c.sub continuousOn_const) (mapsTo_univ _ _)
    have hS_closed : IsClosed S :=
      hdist_c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_cpt : IsCompact S :=
      isCompact_Icc.of_isClosed_subset hS_closed (fun _ ht => ht.1)
    obtain ⟨t₀, ht₀S, ht₀_min⟩ := hS_cpt.exists_isMinOn hS_ne continuousOn_id
    have ht₀I : t₀ ∈ Icc (0 : ℝ) 1 := ht₀S.1
    have ht₀_ge : δ ≤ ‖c.γ t₀ - x‖ := ht₀S.2
    have hsubI : Icc (0 : ℝ) t₀ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht₀I.2
    have hftc : ∫ t in (0 : ℝ)..t₀, c.γ' t = c.γ t₀ - x := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := c.γ) ht₀I.1
        (hγ_c.mono hsubI)
        (fun t ht => (c.hasDeriv t (hsubI (Ioo_subset_Icc_self ht))).hasDerivAt
          (Icc_mem_nhds ht.1 (ht.2.trans_le ht₀I.2)))
        ((c.cont_deriv.mono hsubI).intervalIntegrable_of_Icc (μ := volume) ht₀I.1)
      simpa [c.start_eq] using h
    have hnorm : δ ≤ ∫ t in (0 : ℝ)..t₀, ‖c.γ' t‖ := by
      calc δ ≤ ‖c.γ t₀ - x‖ := ht₀_ge
        _ = ‖∫ t in (0 : ℝ)..t₀, c.γ' t‖ := by rw [hftc]
        _ ≤ ∫ t in (0 : ℝ)..t₀, ‖c.γ' t‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht₀I.1
    have hint_v : IntervalIntegrable (fun t => √c₀ * ‖c.γ' t‖) volume 0 t₀ :=
      (continuousOn_const.mul ((continuous_norm.continuousOn.comp c.cont_deriv
        (mapsTo_univ _ _)).mono hsubI)).intervalIntegrable_of_Icc (μ := volume) ht₀I.1
    have hint_len0 : IntervalIntegrable (fun t => √(g (c.γ t) (c.γ' t) (c.γ' t))) volume 0 t₀ :=
      (hlen_c.mono hsubI).intervalIntegrable_of_Icc (μ := volume) ht₀I.1
    have hint_len1 : IntervalIntegrable (fun t => √(g (c.γ t) (c.γ' t) (c.γ' t))) volume t₀ 1 :=
      (hlen_c.mono (Icc_subset_Icc_left ht₀I.1)).intervalIntegrable_of_Icc (μ := volume) ht₀I.2
    have htail_nn : 0 ≤ ∫ t in t₀..1, √(g (c.γ t) (c.γ' t) (c.γ' t)) :=
      intervalIntegral.integral_nonneg ht₀I.2 fun _ _ => Real.sqrt_nonneg _
    have hsplit : riemLen g c.γ c.γ' =
        (∫ t in (0 : ℝ)..t₀, √(g (c.γ t) (c.γ' t) (c.γ' t))) +
        (∫ t in t₀..1, √(g (c.γ t) (c.γ' t) (c.γ' t))) :=
      (intervalIntegral.integral_add_adjacent_intervals hint_len0 hint_len1).symm
    have hpt_c₀ : ∀ t ∈ Icc (0 : ℝ) t₀,
        √c₀ * ‖c.γ' t‖ ≤ √(g (c.γ t) (c.γ' t) (c.γ' t)) := fun t ht => by
      have h1 := Real.sqrt_le_sqrt (hg_lo _ (hγ_m (hsubI ht)) (c.γ' t))
      rwa [Real.sqrt_mul hc₀.le, Real.sqrt_sq (norm_nonneg _)] at h1
    have hsqrt_le1 : √(1 - ε) ≤ 1 :=
      (Real.sqrt_le_sqrt (by linarith : 1 - ε ≤ 1)).trans_eq Real.sqrt_one
    calc √(1 - ε) * N
        ≤ 1 * N := mul_le_mul_of_nonneg_right hsqrt_le1 hN_pos.le
      _ = N := one_mul N
      _ ≤ √c₀ * δ := hsmall
      _ ≤ √c₀ * ∫ t in (0 : ℝ)..t₀, ‖c.γ' t‖ :=
          mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)
      _ = ∫ t in (0 : ℝ)..t₀, √c₀ * ‖c.γ' t‖ := (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ t in (0 : ℝ)..t₀, √(g (c.γ t) (c.γ' t) (c.γ' t)) :=
          intervalIntegral.integral_mono_on ht₀I.1 hint_v hint_len0 hpt_c₀
      _ ≤ riemLen g c.γ c.γ' := by rw [hsplit]; linarith

private lemma metric_closedBall_pert_bound_3D {R c₀ ε : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hc₀ : 0 < c₀) (hε : 0 < ε)
    (hx_ball : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)
    (hg_lo : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ v : EuclideanSpace ℝ (Fin 3), c₀ * ‖v‖ ^ 2 ≤ g z v v)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R)) :
    ∃ δ > 0, ∀ z ∈ Metric.closedBall x δ ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ v : EuclideanSpace ℝ (Fin 3),
        (1 - ε) * g x v v ≤ g z v v ∧ g z v v ≤ (1 + ε) * g x v v := by
  have hcomp : ∀ i j : Fin 3, ∃ δ > 0,
      ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, dist z x < δ →
        |g z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
          g x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| < ε * c₀ / 9 := by
    intro i j
    have hc_ij : ContinuousOn
        (fun z : EuclideanSpace ℝ (Fin 3) =>
          g z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        (Metric.closedBall 0 R) :=
      (hg_c.clm_apply continuousOn_const).clm_apply continuousOn_const
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousWithinAt_iff.1 (hc_ij x hx_ball) (ε * c₀ / 9) (by positivity)
    exact ⟨δ, hδ_pos, fun z hz hdz => by simpa [Real.dist_eq] using hδ hz hdz⟩
  choose δ_ij hδ_ij_pos hδ_ij using hcomp
  let S_idx : Finset (Fin 3 × Fin 3) := Finset.univ
  have hS_ne : S_idx.Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
  let δ₀ : ℝ := S_idx.inf' hS_ne (fun p => δ_ij p.1 p.2)
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hS_ne).2 fun p _ => hδ_ij_pos p.1 p.2
  refine ⟨δ₀ / 2, half_pos hδ₀_pos, fun z hz v => ?_⟩
  have hdz : dist z x < δ₀ :=
    lt_of_le_of_lt (Metric.mem_closedBall.1 hz.1) (half_lt_self hδ₀_pos)
  have hv_exp : v = ∑ i : Fin 3, v i • EuclideanSpace.single i 1 := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hbilin_one : ∀ B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      B v v = ∑ i : Fin 3, ∑ j : Fin 3, (v i * v j) *
        B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun B => by
    conv_lhs => rw [hv_exp]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hbilin : g z v v - g x v v =
      ∑ i : Fin 3, ∑ j : Fin 3,
        (v i * v j) * (g z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
          g x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
    rw [hbilin_one (g z), hbilin_one (g x), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hdiff : |g z v v - g x v v| ≤ ε * g x v v := by
    rw [hbilin]
    have hsum_le : |∑ i : Fin 3, ∑ j : Fin 3,
        (v i * v j) * (g z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
          g x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))| ≤
        ∑ i : Fin 3, ∑ j : Fin 3, (‖v‖ ^ 2 * (ε * c₀ / 9)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      have hvi : |v i| ≤ ‖v‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
      have hvj : |v j| ≤ ‖v‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
      have hdz_ij : dist z x < δ_ij i j :=
        lt_of_lt_of_le hdz (Finset.inf'_le (f := fun p : Fin 3 × Fin 3 => δ_ij p.1 p.2)
          (Finset.mem_univ (i, j)))
      have hij := (hδ_ij i j z hz.2 hdz_ij).le
      rw [abs_mul, abs_mul]
      have hvv : |v i| * |v j| ≤ ‖v‖ ^ 2 := by
        rw [sq]; exact mul_le_mul hvi hvj (abs_nonneg _) (norm_nonneg _)
      exact mul_le_mul hvv hij (abs_nonneg _) (sq_nonneg _)
    have hconst : (∑ _i : Fin 3, ∑ _j : Fin 3, (‖v‖ ^ 2 * (ε * c₀ / 9))) =
        ε * (c₀ * ‖v‖ ^ 2) := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    rw [hconst] at hsum_le
    exact hsum_le.trans (mul_le_mul_of_nonneg_left (hg_lo x hx_ball v) hε.le)
  rw [abs_le] at hdiff
  constructor <;> linarith

/-- **Exact Non-Conformal Short-Arc Boundary Distance Slope:**
For ANY continuous, symmetric, uniformly coercive 6-component metric `g` on `Metric.closedBall 0 R`,
any `x ∈ S²_R`, and any unit tangent vector `u ∈ T_x S²_R` (`‖u‖ = 1`, `⟨u, x⟩ = 0`):
`lim_{s → 0⁺} riemBdryDist g R x (sphereArc R x u s) / (R * s) = √(g x u u)`. -/
theorem general_metric_bdryDist_arc_slope_tendsto_3D
    {R c₀ : ℝ} {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {x u : EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hc₀ : 0 < c₀)
    (hx : ‖x‖ = R) (hu : ‖u‖ = 1) (horth : inner ℝ u x = 0)
    (hg_symm : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g z a b = g z b a)
    (hg_lo : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ v : EuclideanSpace ℝ (Fin 3), c₀ * ‖v‖ ^ 2 ≤ g z v v)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R)) :
    Tendsto (fun s => riemBdryDist g R x (sphereArc R x u s) / (R * s))
      (𝓝[>] (0 : ℝ)) (𝓝 √(g x u u)) := by
  have hx_ball : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx.le
  have hgu_pos : 0 < g x u u := by
    have := hg_lo x hx_ball u; rw [hu, one_pow, mul_one] at this; linarith
  have hslope_arc : Tendsto (fun s : ℝ => (R * s)⁻¹ • (sphereArc R x u s - x))
      (𝓝[>] (0 : ℝ)) (𝓝 u) := by
    have hd0 : HasDerivAt (sphereArc R x u) (R • u) 0 := by
      have h := sphereArc_hasDerivAt R x u 0
      simpa using h
    have hsl := (hasDerivAt_iff_tendsto_slope.1 hd0).mono_left
      (nhdsWithin_mono 0 fun s (hs : s ∈ Ioi (0 : ℝ)) =>
        Set.mem_compl_singleton_iff.2 (Set.mem_Ioi.1 hs).ne')
    have hsm : Tendsto (fun s : ℝ => (R * s)⁻¹ • (sphereArc R x u s - x))
        (𝓝[>] (0 : ℝ)) (𝓝 (R⁻¹ • (R • u))) :=
      (hsl.const_smul R⁻¹).congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun s (_ : 0 < s) => by
          simp only [slope_def_module, sub_zero, sphereArc_zero, smul_smul]
          congr 1; rw [mul_inv_rev, mul_comm])
    rwa [smul_smul, inv_mul_cancel₀ hR.ne', one_smul] at hsm
  have hq_tend : Tendsto (fun s : ℝ =>
      √(g x ((R * s)⁻¹ • (sphereArc R x u s - x)) ((R * s)⁻¹ • (sphereArc R x u s - x))))
      (𝓝[>] (0 : ℝ)) (𝓝 √(g x u u)) := by
    have hc : Continuous (fun v : EuclideanSpace ℝ (Fin 3) => √(g x v v)) :=
      Real.continuous_sqrt.comp ((continuous_const.clm_apply continuous_id).clm_apply continuous_id)
    exact (hc.tendsto u).comp hslope_arc
  have harc_cont : Tendsto (fun s : ℝ => sphereArc R x u s) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have h := (sphereArc_hasDerivAt R x u 0).continuousAt.tendsto
    rw [sphereArc_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  rw [Metric.tendsto_nhds]
  intro η hη
  have hM0_pos : 0 < √(g x u u) := Real.sqrt_pos.2 hgu_pos
  let ε : ℝ := min (1 / 2) (η / (2 * (√(g x u u) + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hη (by positivity))
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le1 : ε ≤ 1 := hε_le_half.trans (by norm_num)
  obtain ⟨δ, hδ_pos, hpert⟩ := metric_closedBall_pert_bound_3D hc₀ hε_pos hx_ball hg_lo hg_c
  have hev_arc : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖sphereArc R x u s - x‖ ≤ δ := by
    have h := (Metric.tendsto_nhds.1 harc_cont) δ hδ_pos
    exact h.mono fun s hs => by rw [dist_eq_norm] at hs; exact hs.le
  have hev_small : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      √(g x (sphereArc R x u s - x) (sphereArc R x u s - x)) ≤ √c₀ * δ := by
    have hc : Continuous (fun v : EuclideanSpace ℝ (Fin 3) => √(g x (v - x) (v - x))) :=
      Real.continuous_sqrt.comp
        ((continuous_const.clm_apply (continuous_id.sub continuous_const)).clm_apply
          (continuous_id.sub continuous_const))
    have ht0 : Tendsto (fun s => √(g x (sphereArc R x u s - x) (sphereArc R x u s - x)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun s => √(g x (sphereArc R x u s - x) (sphereArc R x u s - x)))
          (𝓝[>] (0 : ℝ)) (𝓝 √(g x (x - x) (x - x))) := (hc.tendsto x).comp harc_cont
      have h0 : √(g x (x - x) (x - x)) = 0 := by simp
      rwa [h0] at h1
    exact (Metric.tendsto_nhds.1 ht0) (√c₀ * δ) (mul_pos (Real.sqrt_pos.2 hc₀) hδ_pos)
      |>.mono fun s hs => by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hs; exact hs.le
  have hev_q : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      |√(g x ((R * s)⁻¹ • (sphereArc R x u s - x)) ((R * s)⁻¹ • (sphereArc R x u s - x))) -
        √(g x u u)| < min (η / 4) 1 := by
    have h := (Metric.tendsto_nhds.1 hq_tend) (min (η / 4) 1) (lt_min (by linarith) one_pos)
    exact h.mono fun s hs => by rwa [Real.dist_eq] at hs
  filter_upwards [self_mem_nhdsWithin, hev_arc, hev_small, hev_q] with s hs harc hsm hq
  have hRs : 0 < R * s := mul_pos hR hs
  have hy_norm : ‖sphereArc R x u s‖ = R := sphereArc_norm hR.le hx hu horth s
  set q_s : ℝ :=
    √(g x ((R * s)⁻¹ • (sphereArc R x u s - x)) ((R * s)⁻¹ • (sphereArc R x u s - x)))
  have hN_eq : √(g x (sphereArc R x u s - x) (sphereArc R x u s - x)) = (R * s) * q_s := by
    have hsc : g x ((R * s)⁻¹ • (sphereArc R x u s - x)) ((R * s)⁻¹ • (sphereArc R x u s - x)) =
        (R * s)⁻¹ ^ 2 * g x (sphereArc R x u s - x) (sphereArc R x u s - x) := by
      simp only [map_smul, smul_apply, smul_eq_mul]; ring
    dsimp only [q_s]
    rw [hsc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 hRs.le), ← mul_assoc,
      mul_inv_cancel₀ hRs.ne', one_mul]
  have hq_nn : 0 ≤ q_s := Real.sqrt_nonneg _
  have hup_raw : riemBdryDist g R x (sphereArc R x u s) ≤ √(1 + ε) * ((R * s) * q_s) := by
    refine riemBdryDist_general_le_chord hx.le hy_norm.le (by positivity) hg_c fun z hz => ?_
    have hz' : z ∈ Metric.closedBall x δ ∩
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R :=
      ⟨Metric.closedBall_subset_closedBall harc hz.1, hz.2⟩
    have h1 := (hpert z hz' (sphereArc R x u s - x)).2
    rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 + ε), ← hN_eq,
      Real.sq_sqrt ((mul_nonneg hc₀.le (sq_nonneg _)).trans (hg_lo x hx_ball _))]
    exact h1
  have hlo_raw : √(1 - ε) * ((R * s) * q_s) ≤ riemBdryDist g R x (sphereArc R x u s) := by
    rw [← hN_eq]
    exact riemBdryDist_general_ge_frozen hx.le hy_norm.le hc₀ hδ_pos hε_pos.le hε_le1
      hg_symm hg_lo hg_c (fun z hz v => (hpert z hz v).1) hsm
  have hup : riemBdryDist g R x (sphereArc R x u s) / (R * s) ≤ √(1 + ε) * q_s := by
    rw [div_le_iff₀ hRs]; linarith
  have hlo : √(1 - ε) * q_s ≤ riemBdryDist g R x (sphereArc R x u s) / (R * s) := by
    rw [le_div_iff₀ hRs]; linarith
  have hsqrt_up : √(1 + ε) ≤ 1 + ε := by
    have h1 : 1 + ε ≤ (1 + ε) ^ 2 := by nlinarith [hε_pos]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by linarith))
  have hsqrt_lo : 1 - ε ≤ √(1 - ε) := by
    have h1 : (1 - ε) ^ 2 ≤ 1 - ε := by nlinarith [hε_pos, hε_le1]
    exact (Real.sqrt_sq (by linarith)).symm.trans_le (Real.sqrt_le_sqrt h1)
  have hq_bd : q_s ≤ √(g x u u) + 1 := by
    have := (abs_lt.1 hq).2; linarith [min_le_right (η / 4) 1]
  have hq_diff : |q_s - √(g x u u)| < η / 4 := hq.trans_le (min_le_left _ _)
  have hε_q : ε * q_s ≤ η / 2 := by
    have h1 : ε ≤ η / (2 * (√(g x u u) + 1)) := min_le_right _ _
    have h2 : ε * q_s ≤ (η / (2 * (√(g x u u) + 1))) * (√(g x u u) + 1) :=
      mul_le_mul h1 hq_bd hq_nn (by positivity)
    have h3 : (η / (2 * (√(g x u u) + 1))) * (√(g x u u) + 1) = η / 2 := by
      field_simp [(by positivity : (0 : ℝ) < √(g x u u) + 1).ne']
    linarith
  rw [Real.dist_eq, abs_lt]
  have hq_a := (abs_lt.1 hq_diff).1
  have hq_b := (abs_lt.1 hq_diff).2
  have hu1 : √(1 + ε) * q_s ≤ q_s + ε * q_s := by
    have := mul_le_mul_of_nonneg_right hsqrt_up hq_nn; linarith
  have hl1 : q_s - ε * q_s ≤ √(1 - ε) * q_s := by
    have := mul_le_mul_of_nonneg_right hsqrt_lo hq_nn; linarith
  constructor <;> linarith

/-- **CROWN JEWEL 1 — Michel's Unconditional Non-Conformal 3D Tangential Boundary Metric
Determination (`B_R`):**
For ANY two continuous, symmetric, uniformly coercive 6-component Riemannian metrics `g₁, g₂` on
`Metric.closedBall 0 R`, if their boundary distances agree on `S²_R` near `x` (in particular, if
`riemBdryDist g₁ R = riemBdryDist g₂ R` on `S²_R × S²_R`), then their FULL tangential metric
tensors agree identically on `T_x S²_R`:
`∀ u w : EuclideanSpace ℝ (Fin 3), inner ℝ u x = 0 → inner ℝ w x = 0 → g₁ x u w = g₂ x u w`.
Zero conformal assumption, zero ODE assumption, zero smoothness beyond continuity! -/
theorem michel_nonconformal_boundary_tangential_determination_3D
    {R c₀ : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hc₀ : 0 < c₀) (hx : ‖x‖ = R)
    (hg₁_symm : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g₁ z a b = g₁ z b a)
    (hg₂_symm : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g₂ z a b = g₂ z b a)
    (hg₁_lo : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ v : EuclideanSpace ℝ (Fin 3), c₀ * ‖v‖ ^ 2 ≤ g₁ z v v)
    (hg₂_lo : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ v : EuclideanSpace ℝ (Fin 3), c₀ * ‖v‖ ^ 2 ≤ g₂ z v v)
    (hg₁_c : ContinuousOn g₁ (Metric.closedBall 0 R))
    (hg₂_c : ContinuousOn g₂ (Metric.closedBall 0 R))
    (hdist_loc : ∃ r > 0, ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ‖y - x‖ < r → riemBdryDist g₁ R x y = riemBdryDist g₂ R x y) :
    ∀ u w : EuclideanSpace ℝ (Fin 3), inner ℝ u x = 0 → inner ℝ w x = 0 →
      g₁ x u w = g₂ x u w := by
  have hx_ball : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx.le
  obtain ⟨r, hr_pos, hr⟩ := hdist_loc
  have hdiag : ∀ v : EuclideanSpace ℝ (Fin 3), inner ℝ v x = 0 → g₁ x v v = g₂ x v v := by
    intro v hv
    by_cases hv0 : v = 0
    · simp [hv0]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
    let u : EuclideanSpace ℝ (Fin 3) := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv_pos.le),
        inv_mul_cancel₀ hv_pos.ne']
    have hu_orth : inner ℝ u x = 0 := by
      dsimp only [u]; rw [real_inner_smul_left, hv, mul_zero]
    have ht1 := general_metric_bdryDist_arc_slope_tendsto_3D hR hc₀ hx hu_norm hu_orth
      hg₁_symm hg₁_lo hg₁_c
    have ht2 := general_metric_bdryDist_arc_slope_tendsto_3D hR hc₀ hx hu_norm hu_orth
      hg₂_symm hg₂_lo hg₂_c
    have heq_ev : (fun s => riemBdryDist g₁ R x (sphereArc R x u s) / (R * s)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun s => riemBdryDist g₂ R x (sphereArc R x u s) / (R * s)) := by
      have harc : Tendsto (fun s : ℝ => sphereArc R x u s) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
        have h := (sphereArc_hasDerivAt R x u 0).continuousAt.tendsto
        rw [sphereArc_zero] at h; exact h.mono_left nhdsWithin_le_nhds
      have hsmall := (Metric.tendsto_nhds.1 harc) r hr_pos
      exact hsmall.mono fun s hs => by
        have hy_sp : sphereArc R x u s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
          simpa [Metric.mem_sphere, dist_zero_right] using sphereArc_norm hR.le hx hu_norm hu_orth s
        rw [dist_eq_norm] at hs
        dsimp only
        rw [hr _ hy_sp hs]
    have hsqrt_eq : √(g₁ x u u) = √(g₂ x u u) :=
      tendsto_nhds_unique ht1 (ht2.congr' heq_ev.symm)
    have hgu_eq : g₁ x u u = g₂ x u u := by
      have h1 : 0 ≤ g₁ x u u := (mul_nonneg hc₀.le (sq_nonneg _)).trans (hg₁_lo x hx_ball u)
      have h2 : 0 ≤ g₂ x u u := (mul_nonneg hc₀.le (sq_nonneg _)).trans (hg₂_lo x hx_ball u)
      have hsq := congrArg (fun a : ℝ => a ^ 2) hsqrt_eq
      rwa [Real.sq_sqrt h1, Real.sq_sqrt h2] at hsq
    have hv_eq : v = ‖v‖ • u := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
    rw [hv_eq]
    simp only [map_smul, smul_apply, smul_eq_mul, hgu_eq]
  intro u w hu hw
  have hsum : g₁ x (u + w) (u + w) = g₂ x (u + w) (u + w) :=
    hdiag (u + w) (by rw [inner_add_left, hu, hw, add_zero])
  have hu_eq := hdiag u hu
  have hw_eq := hdiag w hw
  have hexp1 : g₁ x (u + w) (u + w) = g₁ x u u + 2 * g₁ x u w + g₁ x w w := by
    simp only [map_add, add_apply, hg₁_symm x hx_ball w u]; ring
  have hexp2 : g₂ x (u + w) (u + w) = g₂ x u u + 2 * g₂ x u w + g₂ x w w := by
    simp only [map_add, add_apply, hg₂_symm x hx_ball w u]; ring
  linarith

/-- **Quantitative Non-Conformal Tangential Boundary Lipschitz Stability:**
If `|riemBdryDist g₁ R x y - riemBdryDist g₂ R x y| ≤ L_d * ‖y - x‖` for all `y ∈ S²_R` near `x`,
then `|√(g₁ x u u) - √(g₂ x u u)| ≤ L_d` for every unit tangent vector `u ∈ T_x S²_R`. -/
theorem michel_nonconformal_boundary_tangential_stability_3D
    {R c₀ L_d : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {x u : EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hc₀ : 0 < c₀)
    (hx : ‖x‖ = R) (hu : ‖u‖ = 1) (horth : inner ℝ u x = 0)
    (hg₁_symm : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g₁ z a b = g₁ z b a)
    (hg₂_symm : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g₂ z a b = g₂ z b a)
    (hg₁_lo : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ v : EuclideanSpace ℝ (Fin 3), c₀ * ‖v‖ ^ 2 ≤ g₁ z v v)
    (hg₂_lo : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ v : EuclideanSpace ℝ (Fin 3), c₀ * ‖v‖ ^ 2 ≤ g₂ z v v)
    (hg₁_c : ContinuousOn g₁ (Metric.closedBall 0 R))
    (hg₂_c : ContinuousOn g₂ (Metric.closedBall 0 R))
    (hstab : ∃ r > 0, ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, ‖y - x‖ < r →
      |riemBdryDist g₁ R x y - riemBdryDist g₂ R x y| ≤ L_d * ‖y - x‖) :
    |√(g₁ x u u) - √(g₂ x u u)| ≤ L_d := by
  obtain ⟨r, hr_pos, hr⟩ := hstab
  have ht1 := general_metric_bdryDist_arc_slope_tendsto_3D hR hc₀ hx hu horth hg₁_symm hg₁_lo hg₁_c
  have ht2 := general_metric_bdryDist_arc_slope_tendsto_3D hR hc₀ hx hu horth hg₂_symm hg₂_lo hg₂_c
  have hdiff : Tendsto (fun s =>
      |riemBdryDist g₁ R x (sphereArc R x u s) / (R * s) -
        riemBdryDist g₂ R x (sphereArc R x u s) / (R * s)|)
      (𝓝[>] (0 : ℝ)) (𝓝 |√(g₁ x u u) - √(g₂ x u u)|) :=
    (ht1.sub ht2).abs
  have hchord : Tendsto (fun s => L_d * (‖sphereArc R x u s - x‖ / (R * s)))
      (𝓝[>] (0 : ℝ)) (𝓝 L_d) := by
    have hd0 : HasDerivAt (sphereArc R x u) (R • u) 0 := by
      simpa using sphereArc_hasDerivAt R x u 0
    have hsl := (hasDerivAt_iff_tendsto_slope.1 hd0).mono_left
      (nhdsWithin_mono 0 fun s (hs : s ∈ Ioi (0 : ℝ)) =>
        Set.mem_compl_singleton_iff.2 (Set.mem_Ioi.1 hs).ne')
    have hnorm_t : Tendsto (fun s : ℝ => ‖sphereArc R x u s - x‖ / (R * s))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h1 := hsl.norm.div_const R
      rw [norm_smul, Real.norm_of_nonneg hR.le, hu, mul_one, div_self hR.ne'] at h1
      refine h1.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) => ?_)
      simp only [slope_def_module, sub_zero, sphereArc_zero, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
      field_simp [hR.ne', hs.ne']
    simpa [mul_one] using hnorm_t.const_mul L_d
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      |riemBdryDist g₁ R x (sphereArc R x u s) / (R * s) -
        riemBdryDist g₂ R x (sphereArc R x u s) / (R * s)| ≤
      L_d * (‖sphereArc R x u s - x‖ / (R * s)) := by
    have harc : Tendsto (fun s : ℝ => sphereArc R x u s) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      have h := (sphereArc_hasDerivAt R x u 0).continuousAt.tendsto
      rw [sphereArc_zero] at h; exact h.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, (Metric.tendsto_nhds.1 harc) r hr_pos] with s hs hsm
    have hRs : 0 < R * s := mul_pos hR hs
    have hy_sp : sphereArc R x u s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
      simpa [Metric.mem_sphere, dist_zero_right] using sphereArc_norm hR.le hx hu horth s
    rw [dist_eq_norm] at hsm
    have hbd := hr _ hy_sp hsm
    rw [← sub_div, abs_div, abs_of_pos hRs, div_le_iff₀ hRs]
    have hrew : L_d * (‖sphereArc R x u s - x‖ / (R * s)) * (R * s) =
        L_d * ‖sphereArc R x u s - x‖ := by rw [mul_assoc, div_mul_cancel₀ _ hRs.ne']
    linarith
  exact le_of_tendsto_of_tendsto hdiff hchord hev

/-! ## Section 2: General Non-Conformal 3D Boundary-Variation Fermat–Gauss Lemma & Lens Rigidity -/

private theorem general_variation_norm_sq_bound
    {R : ℝ} {x u v : EuclideanSpace ℝ (Fin 3)}
    (hR : 0 ≤ R) (hx : ‖x‖ = R) (hu : ‖u‖ = 1) (horth : inner ℝ u x = 0)
    (s φ : ℝ) (hφ : φ ∈ Icc (0 : ℝ) 1) :
    ‖v + φ • (sphereArc R x u s - x)‖ ^ 2 ≤
      ‖v‖ ^ 2 + 2 * φ * ‖v - x‖ * ‖sphereArc R x u s - x‖ := by
  let w : EuclideanSpace ℝ (Fin 3) := sphereArc R x u s - x
  have hw_orth : 2 * inner ℝ x w = -(‖w‖ ^ 2) := by
    have hα_sq : ‖x + w‖ ^ 2 = R ^ 2 := by
      have : x + w = sphereArc R x u s := by dsimp only [w]; abel
      rw [this, sphereArc_norm hR hx hu horth s]
    rw [norm_add_sq_real, hx] at hα_sq
    linarith
  have hdecomp : inner ℝ v w = inner ℝ (v - x) w + inner ℝ x w := by
    rw [inner_sub_left]; ring
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hφ.1, mul_pow, inner_smul_right, hdecomp]
  have hcs : inner ℝ (v - x) w ≤ ‖v - x‖ * ‖w‖ := real_inner_le_norm _ _
  have hnonpos : φ ^ 2 * ‖w‖ ^ 2 + 2 * φ * inner ℝ x w ≤ 0 := by
    have h1 : 2 * φ * inner ℝ x w = -(φ * ‖w‖ ^ 2) := by linear_combination φ * hw_orth
    have h2 : (φ ^ 2 - φ) * ‖w‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by nlinarith [hφ.1, hφ.2]) (sq_nonneg _)
    linarith
  have hmul_cs : 2 * φ * inner ℝ (v - x) w ≤ 2 * φ * (‖v - x‖ * ‖w‖) :=
    mul_le_mul_of_nonneg_left hcs (by linarith [hφ.1])
  linarith

/-- **Metric-Independent Admissible Boundary Variation in `Metric.closedBall 0 R`:**
For ANY `C¹` curve `(γ, γ')` on `[0, 1]` starting at `x ∈ S²_R` with `⟨γ' 0, x⟩ < 0`, staying
strictly inside `‖γ t‖ < R` on `(0, 1)`, and exiting transversally at `γ 1 ∈ S²_R` with
`0 < ⟨γ 1, γ' 1⟩`, the quadratically damped boundary variation
`c_s(t) = γ t + (1 - t)² • (sphereArc R x u s - x)` stays inside `Metric.closedBall 0 R` for all
`t ∈ [0, 1]` and all sufficiently small `|s| < s₀`. -/
theorem general_geodesic_boundary_variation_in_ball
    {R : ℝ} {γ γ' : ℝ → EuclideanSpace ℝ (Fin 3)} {x u : EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hx : ‖x‖ = R) (hu : ‖u‖ = 1) (horth : inner ℝ u x = 0)
    (hγ0 : γ 0 = x)
    (hγ_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (γ' t) (Icc 0 1) t)
    (hγ'_c : ContinuousOn γ' (Icc 0 1))
    (hin : inner ℝ (γ' 0) x < 0)
    (hstay : ∀ t ∈ Ioo (0 : ℝ) 1, ‖γ t‖ < R)
    (hbdry : ‖γ 1‖ = R)
    (hout : 0 < inner ℝ (γ 1) (γ' 1)) :
    ∃ s₀ > 0, ∀ s, |s| < s₀ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖γ t + (1 - t) ^ 2 • (sphereArc R x u s - x)‖ ≤ R := by
  have hρ_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => ‖γ s‖ ^ 2) (2 * inner ℝ (γ t) (γ' t)) (Icc 0 1) t := by
    intro t ht
    have h := (hγ_d t ht).inner ℝ (hγ_d t ht)
    have heq : (fun s => inner ℝ (γ s) (γ s)) = (fun s => ‖γ s‖ ^ 2) :=
      funext fun s => real_inner_self_eq_norm_sq _
    rw [heq] at h
    convert h using 1
    rw [real_inner_comm (γ' t) (γ t)]; ring
  let c₁ : ℝ := -(inner ℝ (γ' 0) x)
  have hc₁_pos : 0 < c₁ := neg_pos.2 hin
  have hρ_d0 : HasDerivWithinAt (fun s => ‖γ s‖ ^ 2) (-2 * c₁) (Icc 0 1) 0 := by
    have h := hρ_d 0 ⟨le_rfl, zero_le_one⟩
    rw [hγ0, real_inner_comm] at h
    convert h using 1; dsimp only [c₁]; ring
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.mem_nhdsWithin_iff.1
    ((hasDerivWithinAt_iff_tendsto_slope.1 hρ_d0).eventually
      (Iio_mem_nhds (by linarith : -2 * c₁ < -c₁)))
  let δ₁ : ℝ := min (η₁ / 2) (1 / 3)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hη₁_pos) (by norm_num)
  have hzone1_sq : ∀ t ∈ Icc (0 : ℝ) δ₁, ‖γ t‖ ^ 2 ≤ R ^ 2 - c₁ * t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [hγ0, hx]; simp
    · have ht_le1 : t ≤ 1 := ht.2.trans ((min_le_right _ _).trans (by norm_num))
      have hmem : t ∈ Metric.ball (0 : ℝ) η₁ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact ht.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hη₁_pos))
      have hs : slope (fun s => ‖γ s‖ ^ 2) 0 t < -c₁ := hη₁ ⟨hmem, ⟨⟨ht.1, ht_le1⟩, ht_pos.ne'⟩⟩
      rw [slope_def_field, sub_zero, hγ0, hx, div_lt_iff₀ ht_pos] at hs
      linarith
  obtain ⟨L_γ0, hLγ0⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ'_c
  let L_γ : ℝ := max 0 L_γ0
  have hγ_lip : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - x‖ ≤ L_γ * t := by
    intro t ht
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := γ) (f' := γ') hγ_d (fun s hs => (hLγ0 s hs).trans (le_max_right 0 L_γ0))
      (convex_Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩ ht
    rw [hγ0, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h1
    exact h1
  let c₂ : ℝ := inner ℝ (γ 1) (γ' 1)
  have hc₂_pos : 0 < c₂ := hout
  have hρ_d1 : HasDerivWithinAt (fun s => ‖γ s‖ ^ 2) (2 * c₂) (Icc 0 1) 1 :=
    hρ_d 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.mem_nhdsWithin_iff.1
    ((hasDerivWithinAt_iff_tendsto_slope.1 hρ_d1).eventually
      (Ioi_mem_nhds (by linarith : c₂ < 2 * c₂)))
  let δ₂ : ℝ := min (η₂ / 2) (1 / 3)
  have hδ₂_pos : 0 < δ₂ := lt_min (half_pos hη₂_pos) (by norm_num)
  have hzone2_sq : ∀ t ∈ Icc (1 - δ₂) 1, ‖γ t‖ ^ 2 ≤ R ^ 2 - c₂ * (1 - t) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · simp [hbdry]
    · have ht_nn : 0 ≤ t := by
        have : δ₂ ≤ 1 / 3 := min_le_right _ _; linarith [ht.1]
      have hmem : t ∈ Metric.ball (1 : ℝ) η₂ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 ht_lt), neg_sub]
        have : 1 - t ≤ δ₂ := by linarith [ht.1]
        exact this.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hη₂_pos))
      have hs : c₂ < slope (fun s => ‖γ s‖ ^ 2) 1 t := hη₂ ⟨hmem, ⟨⟨ht_nn, ht.2⟩, ht_lt.ne⟩⟩
      rw [slope_def_field, hbdry] at hs
      have hmul := (lt_div_iff_of_neg (sub_neg.2 ht_lt)).1 hs
      linarith
  have hmid_le : δ₁ ≤ 1 - δ₂ := by
    have h1 : δ₁ ≤ 1 / 3 := min_le_right _ _
    have h2 : δ₂ ≤ 1 / 3 := min_le_right _ _
    linarith
  have hγ_c : ContinuousOn γ (Icc 0 1) := fun t ht => (hγ_d t ht).continuousWithinAt
  have hsub_mid : Icc δ₁ (1 - δ₂) ⊆ Icc (0 : ℝ) 1 :=
    fun t ht => ⟨hδ₁_pos.le.trans ht.1, ht.2.trans (by linarith [hδ₂_pos])⟩
  have hγ_norm_c : ContinuousOn (fun t => ‖γ t‖) (Icc δ₁ (1 - δ₂)) :=
    continuous_norm.continuousOn.comp (hγ_c.mono hsub_mid) (mapsTo_univ _ _)
  obtain ⟨t_mid, ht_midI, ht_mid⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨δ₁, ⟨le_rfl, hmid_le⟩⟩ hγ_norm_c
  have hRmid_lt : ‖γ t_mid‖ < R :=
    hstay t_mid ⟨lt_of_lt_of_le hδ₁_pos ht_midI.1, by linarith [ht_midI.2, hδ₂_pos]⟩
  let ε_arc : ℝ := min (c₁ / (2 * L_γ + 1)) (min (c₂ / (4 * R + 1)) (R - ‖γ t_mid‖))
  have hε_pos : 0 < ε_arc :=
    lt_min (div_pos hc₁_pos (by positivity))
      (lt_min (div_pos hc₂_pos (by positivity)) (by linarith))
  obtain ⟨s₀, hs₀_pos, hs₀⟩ := Metric.continuousAt_iff.1
    (sphereArc_hasDerivAt R x u 0).continuousAt ε_arc hε_pos
  refine ⟨s₀, hs₀_pos, fun s hs t ht => ?_⟩
  have hchord : ‖sphereArc R x u s - x‖ ≤ ε_arc := by
    have hlt := hs₀ (by simpa [Real.dist_eq] using hs)
    rw [sphereArc_zero, dist_eq_norm] at hlt
    exact hlt.le
  have h1mt_nn : 0 ≤ 1 - t := by linarith [ht.2]
  have h1mt_le1 : 1 - t ≤ 1 := by linarith [ht.1]
  have hφ_in : (1 - t) ^ 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, by rw [sq]; exact (mul_le_of_le_one_left h1mt_nn h1mt_le1).trans h1mt_le1⟩
  rcases le_or_gt t δ₁ with ht1 | ht1
  · have hsq1 := hzone1_sq t ⟨ht.1, ht1⟩
    have hlip1 := hγ_lip t ht
    have hbd := general_variation_norm_sq_bound (v := γ t) hR.le hx hu horth s ((1 - t) ^ 2) hφ_in
    have hch1 : ‖sphereArc R x u s - x‖ ≤ c₁ / (2 * L_γ + 1) := hchord.trans (min_le_left _ _)
    have hLγ_nn : 0 ≤ L_γ := le_max_left 0 L_γ0
    have hprod : 2 * (1 - t) ^ 2 * ‖γ t - x‖ * ‖sphereArc R x u s - x‖ ≤ c₁ * t := by
      have h2 : 2 * (1 - t) ^ 2 * ‖γ t - x‖ * ‖sphereArc R x u s - x‖ ≤
          2 * 1 * (L_γ * t) * (c₁ / (2 * L_γ + 1)) := by
        have ha : 2 * (1 - t) ^ 2 * ‖γ t - x‖ ≤ 2 * 1 * (L_γ * t) := by
          have hm := mul_le_mul hφ_in.2 hlip1 (norm_nonneg _) zero_le_one
          have hm2 := mul_le_mul_of_nonneg_left hm zero_le_two
          linarith
        exact mul_le_mul ha hch1 (norm_nonneg _)
          (mul_nonneg (mul_nonneg zero_le_two zero_le_one) (mul_nonneg hLγ_nn ht.1))
      have h3 : (2 * L_γ) * (c₁ / (2 * L_γ + 1)) ≤ c₁ := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < 2 * L_γ + 1)]
        calc (2 * L_γ) * c₁ ≤ (2 * L_γ) * c₁ + c₁ := le_add_of_nonneg_right hc₁_pos.le
          _ = c₁ * (2 * L_γ + 1) := by ring
      have h4 : 2 * 1 * (L_γ * t) * (c₁ / (2 * L_γ + 1)) =
          ((2 * L_γ) * (c₁ / (2 * L_γ + 1))) * t := by ring
      rw [h4] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right h3 ht.1)
    have hsq_le : ‖γ t + (1 - t) ^ 2 • (sphereArc R x u s - x)‖ ^ 2 ≤ R ^ 2 := by linarith
    exact (sq_le_sq₀ (norm_nonneg _) hR.le).1 hsq_le
  · rcases le_or_gt (1 - δ₂) t with ht2 | ht2
    · have hsq2 := hzone2_sq t ⟨ht2, ht.2⟩
      have hbd := general_variation_norm_sq_bound (v := γ t) hR.le hx hu horth s
        ((1 - t) ^ 2) hφ_in
      have hγ_le_R : ‖γ t‖ ≤ R := by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact hbdry.le
        · exact (hstay t ⟨lt_trans hδ₁_pos ht1, hlt⟩).le
      have hdiff_le : ‖γ t - x‖ ≤ 2 * R := by
        calc ‖γ t - x‖ ≤ ‖γ t‖ + ‖x‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add hγ_le_R hx.le
          _ = 2 * R := by ring
      have hch2 : ‖sphereArc R x u s - x‖ ≤ c₂ / (4 * R + 1) :=
        hchord.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hsq_1mt : (1 - t) ^ 2 ≤ 1 - t := by
        rw [sq]; exact mul_le_of_le_one_left h1mt_nn h1mt_le1
      have hprod : 2 * (1 - t) ^ 2 * ‖γ t - x‖ * ‖sphereArc R x u s - x‖ ≤ c₂ * (1 - t) := by
        have h2 : 2 * (1 - t) ^ 2 * ‖γ t - x‖ * ‖sphereArc R x u s - x‖ ≤
            2 * (1 - t) * (2 * R) * (c₂ / (4 * R + 1)) := by
          have ha : 2 * (1 - t) ^ 2 * ‖γ t - x‖ ≤ 2 * (1 - t) * (2 * R) := by
            have hm := mul_le_mul hsq_1mt hdiff_le (norm_nonneg _) h1mt_nn
            have hm2 := mul_le_mul_of_nonneg_left hm zero_le_two
            linarith
          exact mul_le_mul ha hch2 (norm_nonneg _)
            (mul_nonneg (mul_nonneg zero_le_two h1mt_nn) (by linarith [hR]))
        have h3 : (4 * R) * (c₂ / (4 * R + 1)) ≤ c₂ := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < 4 * R + 1)]
          calc (4 * R) * c₂ ≤ (4 * R) * c₂ + c₂ := le_add_of_nonneg_right hc₂_pos.le
            _ = c₂ * (4 * R + 1) := by ring
        have h4 : 2 * (1 - t) * (2 * R) * (c₂ / (4 * R + 1)) =
            ((4 * R) * (c₂ / (4 * R + 1))) * (1 - t) := by ring
        rw [h4] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right h3 h1mt_nn)
      have hsq_le : ‖γ t + (1 - t) ^ 2 • (sphereArc R x u s - x)‖ ^ 2 ≤ R ^ 2 := by linarith
      exact (sq_le_sq₀ (norm_nonneg _) hR.le).1 hsq_le
    · have hmid_bd : ‖γ t‖ ≤ ‖γ t_mid‖ := ht_mid ⟨ht1.le, ht2.le⟩
      have hch3 : ‖sphereArc R x u s - x‖ ≤ R - ‖γ t_mid‖ :=
        hchord.trans ((min_le_right _ _).trans (min_le_right _ _))
      calc ‖γ t + (1 - t) ^ 2 • (sphereArc R x u s - x)‖
          ≤ ‖γ t‖ + ‖(1 - t) ^ 2 • (sphereArc R x u s - x)‖ := norm_add_le _ _
        _ = ‖γ t‖ + (1 - t) ^ 2 * ‖sphereArc R x u s - x‖ := by
            rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
        _ ≤ ‖γ t_mid‖ + 1 * (R - ‖γ t_mid‖) :=
            add_le_add hmid_bd (mul_le_mul hφ_in.2 hch3 (norm_nonneg _) zero_le_one)
        _ = R := by ring

private theorem intervalIntegral_sqrt_le_sqrt_integral {f : ℝ → ℝ}
    (hf_nn : ∀ t, 0 ≤ f t) (hf_int : IntervalIntegrable f volume 0 1)
    (hsqrt_int : IntervalIntegrable (fun t => √(f t)) volume 0 1) :
    ∫ t in (0 : ℝ)..1, √(f t) ≤ √(∫ t in (0 : ℝ)..1, f t) := by
  set E : ℝ := ∫ t in (0 : ℝ)..1, f t
  have hE_nn : 0 ≤ E := intervalIntegral.integral_nonneg zero_le_one fun t _ => hf_nn t
  rcases eq_or_lt_of_le hE_nn with hE0 | hEpos
  · have hzero : ∫ t in (0 : ℝ)..1, √(f t) ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hpt : ∀ t, √(f t) ≤ f t / (2 * ε) + ε / 2 := fun t => by
        have hsq := sq_nonneg (√(f t) - ε)
        rw [sub_sq, Real.sq_sqrt (hf_nn t)] at hsq
        rw [show f t / (2 * ε) + ε / 2 = (f t + ε ^ 2) / (2 * ε) by field_simp [hε.ne']]
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ε)]
        linarith
      have hint_r : IntervalIntegrable (fun t => f t / (2 * ε) + ε / 2) volume 0 1 :=
        (hf_int.div_const (2 * ε)).add intervalIntegrable_const
      calc ∫ t in (0 : ℝ)..1, √(f t)
          ≤ ∫ t in (0 : ℝ)..1, (f t / (2 * ε) + ε / 2) :=
            intervalIntegral.integral_mono_on zero_le_one hsqrt_int hint_r fun t _ => hpt t
        _ = E / (2 * ε) + ε / 2 := by
            rw [intervalIntegral.integral_add (hf_int.div_const _) intervalIntegrable_const,
              intervalIntegral.integral_div, intervalIntegral.integral_const, smul_eq_mul,
              sub_zero, one_mul]
        _ ≤ 0 + ε := by rw [← hE0, zero_div]; linarith
    rw [← hE0, Real.sqrt_zero]; exact hzero
  · set M : ℝ := √E
    have hM_pos : 0 < M := Real.sqrt_pos.2 hEpos
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (√(f t) - M) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
    have hexp : ∫ t in (0 : ℝ)..1, (√(f t) - M) ^ 2 =
        E - 2 * M * (∫ t in (0 : ℝ)..1, √(f t)) + M ^ 2 := by
      have hcongr : ∫ t in (0 : ℝ)..1, (√(f t) - M) ^ 2 =
          ∫ t in (0 : ℝ)..1, ((f t - 2 * M * √(f t)) + M ^ 2) :=
        intervalIntegral.integral_congr fun t _ => by rw [sub_sq, Real.sq_sqrt (hf_nn t)]; ring
      rw [hcongr,
        intervalIntegral.integral_add (hf_int.sub (hsqrt_int.const_mul (2 * M)))
          intervalIntegrable_const,
        intervalIntegral.integral_sub hf_int (hsqrt_int.const_mul (2 * M)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
        sub_zero, one_mul]
    have hM_sq : E = M ^ 2 := (Real.sq_sqrt hE_nn).symm
    rw [hexp, hM_sq] at hnn
    nlinarith

private lemma general_metric_var_energy_hasDerivAt
    {R s₀ t s : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {x u p0 v0 : EuclideanSpace ℝ (Fin 3)}
    (hs₀_pos : 0 < s₀) (hs : s ∈ Ioo (-s₀ / 2) (s₀ / 2))
    (hg_symm : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g z a b = g z b a)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hg_d : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun p => g p a b) (Dg z a b) (Metric.closedBall 0 R) z)
    (hball : ∀ s' : ℝ, |s'| < s₀ →
      ‖p0 + (1 - t) ^ 2 • (sphereArc R x u s' - x)‖ ≤ R) :
    HasDerivAt
      (fun s' => g (p0 + (1 - t) ^ 2 • (sphereArc R x u s' - x))
        (v0 + (-2 * (1 - t)) • (sphereArc R x u s' - x))
        (v0 + (-2 * (1 - t)) • (sphereArc R x u s' - x)))
      (Dg (p0 + (1 - t) ^ 2 • (sphereArc R x u s - x))
        (v0 + (-2 * (1 - t)) • (sphereArc R x u s - x))
        (v0 + (-2 * (1 - t)) • (sphereArc R x u s - x))
        ((1 - t) ^ 2 • ((-Real.sin s) • x + Real.cos s • (R • u))) +
        2 * g (p0 + (1 - t) ^ 2 • (sphereArc R x u s - x))
          (v0 + (-2 * (1 - t)) • (sphereArc R x u s - x))
          ((-2 * (1 - t)) • ((-Real.sin s) • x + Real.cos s • (R • u)))) s := by
  let φ : ℝ → ℝ := fun r => -s₀ / 2 + s₀ * r
  let α's : EuclideanSpace ℝ (Fin 3) := (-Real.sin s) • x + Real.cos s • (R • u)
  let c0 : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s' => p0 + (1 - t) ^ 2 • (sphereArc R x u s' - x)
  let c1 : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s' => v0 + (-2 * (1 - t)) • (sphereArc R x u s' - x)
  have hφ_d : ∀ r : ℝ, HasDerivAt φ s₀ r := fun r => by
    have h1 : HasDerivAt (fun y : ℝ => s₀ * y) s₀ r := by
      simpa [mul_one] using (hasDerivAt_id r).const_mul s₀
    exact h1.const_add (-s₀ / 2)
  have hφ_ball : ∀ r ∈ Icc (0 : ℝ) 1, ‖c0 (φ r)‖ ≤ R := fun r hr => by
    have habs : |φ r| < s₀ := by
      rw [abs_lt]; dsimp only [φ]; constructor <;> nlinarith [hr.1, hr.2, hs₀_pos]
    exact hball (φ r) habs
  let r₀ : ℝ := (s + s₀ / 2) / s₀
  have hr₀_eq : φ r₀ = s := by dsimp only [φ, r₀]; field_simp [hs₀_pos.ne']; ring
  have hr₀_ioo : r₀ ∈ Ioo (0 : ℝ) 1 := by
    dsimp only [r₀]
    exact ⟨div_pos (by linarith [hs.1]) hs₀_pos, (div_lt_one hs₀_pos).2 (by linarith [hs.2])⟩
  have hr₀_icc : r₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hr₀_ioo
  have hα : HasDerivAt (fun r => sphereArc R x u (φ r)) (s₀ • α's) r₀ := by
    have h := (sphereArc_hasDerivAt R x u (φ r₀)).scomp r₀ (hφ_d r₀)
    rw [hr₀_eq] at h
    exact h
  have hcs_r : HasDerivAt (fun r => c0 (φ r)) ((1 - t) ^ 2 • (s₀ • α's)) r₀ :=
    ((hα.sub_const x).const_smul ((1 - t) ^ 2)).const_add p0
  have hcs'_r : HasDerivAt (fun r => c1 (φ r)) ((-2 * (1 - t)) • (s₀ • α's)) r₀ :=
    ((hα.sub_const x).const_smul (-2 * (1 - t))).const_add v0
  have heval := hasDerivWithinAt_metric_eval (R := R) (g := g) (Dg := Dg)
    (γ := fun r => c0 (φ r)) (γ' := fun _ => (1 - t) ^ 2 • (s₀ • α's))
    (u := fun r => c1 (φ r)) (u' := fun _ => (-2 * (1 - t)) • (s₀ • α's))
    (w := fun r => c1 (φ r)) (w' := fun _ => (-2 * (1 - t)) • (s₀ • α's))
    hr₀_icc hg_c hg_d hφ_ball hcs_r.hasDerivWithinAt hcs'_r.hasDerivWithinAt
    hcs'_r.hasDerivWithinAt
  have h1 := heval.hasDerivAt (Icc_mem_nhds hr₀_ioo.1 hr₀_ioo.2)
  rw [hr₀_eq] at h1
  have hcs_mem : c0 s ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := by
    have habs : |s| < s₀ := by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]
    simpa [Metric.mem_closedBall, dist_zero_right] using hball s habs
  have hder : Dg (c0 s) (c1 s) (c1 s) ((1 - t) ^ 2 • (s₀ • α's)) +
      g (c0 s) ((-2 * (1 - t)) • (s₀ • α's)) (c1 s) +
      g (c0 s) (c1 s) ((-2 * (1 - t)) • (s₀ • α's)) =
      s₀ * (Dg (c0 s) (c1 s) (c1 s) ((1 - t) ^ 2 • α's) +
        2 * g (c0 s) (c1 s) ((-2 * (1 - t)) • α's)) := by
    rw [hg_symm _ hcs_mem ((-2 * (1 - t)) • (s₀ • α's)) (c1 s)]
    simp only [map_smul, smul_eq_mul]
    ring
  rw [hder] at h1
  have hψ_d : HasDerivAt (fun s' : ℝ => (s' + s₀ / 2) / s₀) s₀⁻¹ s := by
    have h := ((hasDerivAt_id s).add_const (s₀ / 2)).div_const s₀
    simpa [one_div] using h
  have hcomp := h1.comp s hψ_d
  have hfun_eq : (fun r => g (c0 (φ r)) (c1 (φ r)) (c1 (φ r))) ∘
      (fun s' => (s' + s₀ / 2) / s₀) = fun s' => g (c0 s') (c1 s') (c1 s') := by
    funext s'; dsimp only [Function.comp_apply, φ]
    have hcancel : -s₀ / 2 + s₀ * ((s' + s₀ / 2) / s₀) = s' := by
      field_simp [hs₀_pos.ne']; ring
    rw [hcancel]
  have hmul : s₀ * (Dg (c0 s) (c1 s) (c1 s) ((1 - t) ^ 2 • α's) +
        2 * g (c0 s) (c1 s) ((-2 * (1 - t)) • α's)) * s₀⁻¹ =
      Dg (c0 s) (c1 s) (c1 s) ((1 - t) ^ 2 • α's) +
        2 * g (c0 s) (c1 s) ((-2 * (1 - t)) • α's) := by
    field_simp [hs₀_pos.ne']
  rw [hfun_eq, hmul] at hcomp
  exact hcomp

/-- **CROWN JEWEL 2 — General Non-Conformal 3D Fermat–Gauss Lemma:**
For ANY `C¹` symmetric positive-definite 6-component metric `(g, Dg)` on `Metric.closedBall 0 R`
(matching `#1503`'s `IsNonRadialGeodesic g Dg` directly!) and ANY minimizing non-radial geodesic
`(γ, γ', γ'')` joining `x ∈ S²_R` to `y ∈ S²_R` (entering strictly inward at `x`, staying strictly
in `B_R` on `(0, 1)`, and exiting transversally at `y`), if `d_bdry (sphereArc R x u s) y ≤
riemLen g c_s c_s'` with equality at `s = 0` and derivative `D₀` at `s = 0`, then Fermat's Theorem +
`#1503`'s exact first variation of Riemannian energy prove:
`D₀ = -(g x (γ' 0) (R • u) / √(g x (γ' 0) (γ' 0)))`! -/
theorem general_metric_fermat_gauss_lemma_3D
    {R D₀ : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {d_bdry : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)}
    {x u : EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R)
    (hg_symm : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g z a b = g z b a)
    (hg_psd : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ v : EuclideanSpace ℝ (Fin 3), 0 ≤ g z v v)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hg_d : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun p => g p a b) (Dg z a b) (Metric.closedBall 0 R) z)
    (hDg_c : ContinuousOn (fun p : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ×
        (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) =>
        Dg p.1.1 p.1.2 p.2.1 p.2.2)
      ((Metric.closedBall 0 R ×ˢ univ) ×ˢ (univ ×ˢ univ)))
    (hgeo : IsNonRadialGeodesic g Dg γ γ' γ'' R)
    (hγ0 : γ 0 = x) (hx : ‖x‖ = R) (hu : ‖u‖ = 1) (horth : inner ℝ u x = 0)
    (hspeed_pos : 0 < g x (γ' 0) (γ' 0))
    (hin : inner ℝ (γ' 0) x < 0)
    (hstay : ∀ t ∈ Ioo (0 : ℝ) 1, ‖γ t‖ < R)
    (hbdry : ‖γ 1‖ = R)
    (hout : 0 < inner ℝ (γ 1) (γ' 1))
    (hd_le : ∀ (s : ℝ) (c : AdmissibleRadialCurve R (sphereArc R x u s) (γ 1)),
      d_bdry (sphereArc R x u s) (γ 1) ≤ riemLen g c.γ c.γ')
    (hd_eq0 : d_bdry x (γ 1) = √(g x (γ' 0) (γ' 0)))
    (hd_deriv : HasDerivAt (fun s => d_bdry (sphereArc R x u s) (γ 1)) D₀ 0) :
    D₀ = -(g x (γ' 0) (R • u) / √(g x (γ' 0) (γ' 0))) := by
  obtain ⟨s₀, hs₀_pos, hvar_ball⟩ := general_geodesic_boundary_variation_in_ball hR hx hu horth
    hγ0 hgeo.hasDeriv_γ hgeo.cont_γ' hin hstay hbdry hout
  let c_s : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s t => γ t + (1 - t) ^ 2 • (sphereArc R x u s - x)
  let c_s' : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s t => γ' t + (-2 * (1 - t)) • (sphereArc R x u s - x)
  let α' : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s => (-Real.sin s) • x + Real.cos s • (R • u)
  let F : ℝ → ℝ → ℝ := fun s t => g (c_s s t) (c_s' s t) (c_s' s t)
  let F' : ℝ → ℝ → ℝ := fun s t =>
    Dg (c_s s t) (c_s' s t) (c_s' s t) ((1 - t) ^ 2 • α' s) +
      2 * g (c_s s t) (c_s' s t) ((-2 * (1 - t)) • α' s)
  let E : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..1, F s t
  let S2 : Set (ℝ × ℝ) := Icc (-s₀ / 2) (s₀ / 2) ×ˢ Icc (0 : ℝ) 1
  have hS2_maps : MapsTo (fun p : ℝ × ℝ => c_s p.1 p.2) S2 (Metric.closedBall 0 R) := by
    intro p hp
    have hs : |p.1| < s₀ := by rw [abs_lt]; constructor <;> linarith [hp.1.1, hp.1.2]
    simpa [Metric.mem_closedBall, dist_zero_right] using hvar_ball p.1 hs p.2 hp.2
  have hγ_c : ContinuousOn γ (Icc 0 1) := fun t ht => (hgeo.hasDeriv_γ t ht).continuousWithinAt
  have harc_c : Continuous (sphereArc R x u) :=
    continuous_iff_continuousAt.2 fun s => (sphereArc_hasDerivAt R x u s).continuousAt
  have harc'_c : Continuous α' :=
    (Real.continuous_sin.neg.smul continuous_const).add (Real.continuous_cos.smul continuous_const)
  have hcs_c : ContinuousOn (fun p : ℝ × ℝ => c_s p.1 p.2) S2 :=
    (hγ_c.comp continuousOn_snd fun (p : ℝ × ℝ) (hp : p ∈ S2) => hp.2).add
      (((continuousOn_const.sub continuousOn_snd).pow 2).smul
        ((harc_c.continuousOn.comp continuousOn_fst (mapsTo_univ _ _)).sub continuousOn_const))
  have hcs'_c : ContinuousOn (fun p : ℝ × ℝ => c_s' p.1 p.2) S2 :=
    (hgeo.cont_γ'.comp continuousOn_snd fun (p : ℝ × ℝ) (hp : p ∈ S2) => hp.2).add
      ((continuousOn_const.mul (continuousOn_const.sub continuousOn_snd)).smul
        ((harc_c.continuousOn.comp continuousOn_fst (mapsTo_univ _ _)).sub continuousOn_const))
  have hF_c : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) S2 :=
    ((hg_c.comp hcs_c hS2_maps).clm_apply hcs'_c).clm_apply hcs'_c
  have hF'_c : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) S2 := by
    have hη_c : ContinuousOn (fun p : ℝ × ℝ => (1 - p.2) ^ 2 • α' p.1) S2 :=
      ((continuousOn_const.sub continuousOn_snd).pow 2).smul
        (harc'_c.continuousOn.comp continuousOn_fst (mapsTo_univ _ _))
    have hη'_c : ContinuousOn (fun p : ℝ × ℝ => (-2 * (1 - p.2)) • α' p.1) S2 :=
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_snd)).smul
        (harc'_c.continuousOn.comp continuousOn_fst (mapsTo_univ _ _))
    have h1 : ContinuousOn (fun p : ℝ × ℝ =>
        Dg (c_s p.1 p.2) (c_s' p.1 p.2) (c_s' p.1 p.2) ((1 - p.2) ^ 2 • α' p.1)) S2 :=
      hDg_c.comp ((hcs_c.prodMk hcs'_c).prodMk (hcs'_c.prodMk hη_c))
        fun p hp => ⟨⟨hS2_maps hp, trivial⟩, ⟨trivial, trivial⟩⟩
    have h2 : ContinuousOn (fun p : ℝ × ℝ =>
        2 * g (c_s p.1 p.2) (c_s' p.1 p.2) ((-2 * (1 - p.2)) • α' p.1)) S2 :=
      continuousOn_const.mul (((hg_c.comp hcs_c hS2_maps).clm_apply hcs'_c).clm_apply hη'_c)
    exact h1.add h2
  have hspeed := hgeo.speed_const hg_symm hg_c hg_d
  set L : ℝ := √(g x (γ' 0) (γ' 0))
  have hL_pos : 0 < L := Real.sqrt_pos.2 hspeed_pos
  have hF0_const : ∀ t ∈ Icc (0 : ℝ) 1, F 0 t = L ^ 2 := fun t ht => by
    have h1 := hspeed t ht
    rw [hγ0] at h1
    have h2 : g x (γ' 0) (γ' 0) = L ^ 2 := (Real.sq_sqrt hspeed_pos.le).symm
    simp only [F, c_s, c_s', sphereArc_zero, sub_self, smul_zero, add_zero]
    linarith
  have hE0_eq : E 0 = L ^ 2 := by
    have hcongr : E 0 = ∫ _t in (0 : ℝ)..1, L ^ 2 :=
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le zero_le_one] at ht; exact hF0_const t ht
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
  obtain ⟨M_bd, hM_bd⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'_c
  have hF_deriv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioo (-s₀ / 2) (s₀ / 2),
      HasDerivAt (fun s' => F s' t) (F' s t) s := fun t ht s hs =>
    general_metric_var_energy_hasDerivAt hs₀_pos hs hg_symm hg_c hg_d
      (fun s' hs' => hvar_ball s' hs' t ht)
  have hE_deriv_raw := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (x₀ := (0 : ℝ)) (a := (0 : ℝ)) (b := (1 : ℝ))
    (F := F) (F' := F') (bound := fun _ => M_bd)
    (Ioo_mem_nhds (by linarith : -s₀ / 2 < 0) (by linarith : (0 : ℝ) < s₀ / 2))
    (Filter.eventually_of_mem (Ioo_mem_nhds (by linarith : -s₀ / 2 < 0)
      (by linarith : (0 : ℝ) < s₀ / 2)) fun s hs =>
      (hF_c.comp (continuousOn_const.prodMk continuousOn_id)
        fun t ht => ⟨Ioo_subset_Icc_self hs, ht⟩).aestronglyMeasurable measurableSet_Icc |>.mono_set
        (by rw [Set.uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self))
    ((hF_c.comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht => ⟨⟨by linarith, by linarith⟩, ht⟩).intervalIntegrable_of_Icc zero_le_one)
    ((hF'_c.comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht => ⟨⟨by linarith, by linarith⟩, ht⟩).aestronglyMeasurable measurableSet_Icc
      |>.mono_set (by rw [Set.uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self))
    (Filter.Eventually.of_forall fun t ht s hs => by
      have htI : t ∈ Icc (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht
      exact hM_bd (s, t) ⟨Ioo_subset_Icc_self hs, htI⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht s hs => by
      have htI : t ∈ Icc (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht
      exact hF_deriv t htI s hs)).2
  have hE_d0 : HasDerivAt E (∫ t in (0 : ℝ)..1, F' 0 t) 0 := hE_deriv_raw
  let η : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => (1 - t) ^ 2 • (R • u)
  let η' : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => (-2 * (1 - t)) • (R • u)
  have hη_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt η (η' t) (Icc 0 1) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => (1 - s) ^ 2) (-2 * (1 - t)) t := by
      have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (zero_sub 1)
      convert hsub.pow 2 using 1; ring
    exact (h1.smul_const (R • u)).hasDerivWithinAt
  have hη'_c : ContinuousOn η' (Icc 0 1) :=
    (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).smul continuousOn_const
  have hDg_int : IntervalIntegrable (fun t => Dg (γ t) (γ' t) (γ' t) (η t)) volume 0 1 := by
    have hη_c : ContinuousOn η (Icc 0 1) :=
      ((continuousOn_const.sub continuousOn_id).pow 2).smul continuousOn_const
    have hγ_maps : MapsTo γ (Icc 0 1) (Metric.closedBall 0 R) :=
      fun t ht => by simpa [Metric.mem_closedBall, dist_zero_right] using hgeo.in_ball t ht
    have hc : ContinuousOn (fun t => Dg (γ t) (γ' t) (γ' t) (η t)) (Icc 0 1) :=
      hDg_c.comp ((hγ_c.prodMk hgeo.cont_γ').prodMk (hgeo.cont_γ'.prodMk hη_c))
        fun t ht => ⟨⟨hγ_maps ht, trivial⟩, ⟨trivial, trivial⟩⟩
    exact hc.intervalIntegrable_of_Icc zero_le_one
  have hfv := nonradial_geodesic_first_variation_energy hg_c hg_d hgeo hη_d hη'_c hDg_int
  have hE'_val : ∫ t in (0 : ℝ)..1, F' 0 t = -2 * g x (γ' 0) (R • u) := by
    have hcongr : ∫ t in (0 : ℝ)..1, F' 0 t =
        2 * ∫ t in (0 : ℝ)..1,
          (g (γ t) (γ' t) (η' t) + (1 / 2) * Dg (γ t) (γ' t) (γ' t) (η t)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [F', c_s, c_s', α', η, η', sphereArc_zero, sub_self, smul_zero, add_zero,
        zero_add, Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul]
      ring
    rw [hcongr, hfv, hγ0]
    have hη1 : η 1 = 0 := by simp [η]
    have hη0 : η 0 = R • u := by simp [η]
    rw [hη1, hη0, map_zero, zero_sub]
    ring
  rw [hE'_val] at hE_d0
  have hsqrtE_d : HasDerivAt (fun s => √(E s)) (-(g x (γ' 0) (R • u) / L)) 0 := by
    have h := hE_d0.sqrt (by rw [hE0_eq]; exact (sq_pos_of_pos hL_pos).ne')
    convert h using 1
    rw [hE0_eq, Real.sqrt_sq hL_pos.le]
    field_simp [hL_pos.ne']
  have hupper : ∀ s, |s| < s₀ / 2 → d_bdry (sphereArc R x u s) (γ 1) ≤ √(E s) := by
    intro s hs
    have hs_lt : |s| < s₀ := hs.trans (half_lt_self hs₀_pos)
    have hs_half : s ∈ Icc (-s₀ / 2) (s₀ / 2) := by
      rw [abs_lt] at hs; exact ⟨by linarith, by linarith⟩
    let c : AdmissibleRadialCurve R (sphereArc R x u s) (γ 1) :=
      { γ := c_s s
        γ' := c_s' s
        hasDeriv := fun t ht => by
          have hφ : HasDerivAt (fun u' : ℝ => (1 - u') ^ 2) (-2 * (1 - t)) t := by
            have hsub : HasDerivAt (fun u' : ℝ => 1 - u') (-1) t :=
              ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (zero_sub 1)
            convert hsub.pow 2 using 1; ring
          exact (hgeo.hasDeriv_γ t ht).add
            (hφ.smul_const (sphereArc R x u s - x)).hasDerivWithinAt
        cont_deriv := hcs'_c.comp (continuousOn_const.prodMk continuousOn_id)
          fun t ht => ⟨hs_half, ht⟩
        in_ball := fun t ht => hvar_ball s hs_lt t ht
        start_eq := by simp [c_s, hγ0]
        end_eq := by simp [c_s] }
    have hF_c_s : ContinuousOn (fun t => F s t) (Icc 0 1) :=
      hF_c.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hs_half, ht⟩
    have hF_nn_on : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ F s t := fun t ht =>
      hg_psd (c_s s t) (hS2_maps (x := (s, t)) ⟨hs_half, ht⟩) (c_s' s t)
    have hcs_sq : riemLen g c.γ c.γ' ≤ √(E s) := by
      let f_pos : ℝ → ℝ := fun t => max 0 (F s t)
      have hf_eq : ∀ t ∈ Icc (0 : ℝ) 1, f_pos t = F s t := fun t ht =>
        max_eq_right (hF_nn_on t ht)
      have hf_c : ContinuousOn f_pos (Icc 0 1) := hF_c_s.congr fun t ht => hf_eq t ht
      have hlen_eq : riemLen g c.γ c.γ' = ∫ t in (0 : ℝ)..1, √(f_pos t) :=
        intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le zero_le_one] at ht; dsimp only [c, F]; rw [hf_eq t ht]
      have hE_eq : E s = ∫ t in (0 : ℝ)..1, f_pos t :=
        intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le zero_le_one] at ht; exact (hf_eq t ht).symm
      rw [hlen_eq, hE_eq]
      exact intervalIntegral_sqrt_le_sqrt_integral (fun t => le_max_left _ _)
        (hf_c.intervalIntegrable_of_Icc zero_le_one)
        ((Real.continuous_sqrt.comp_continuousOn hf_c).intervalIntegrable_of_Icc zero_le_one)
    exact (hd_le s c).trans hcs_sq
  have hmin : IsLocalMin (fun s => √(E s) - d_bdry (sphereArc R x u s) (γ 1)) 0 := by
    refine Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) (half_pos hs₀_pos)) fun s hs => ?_
    have hs_lt : |s| < s₀ / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    have h0 : √(E 0) - d_bdry (sphereArc R x u 0) (γ 1) = 0 := by
      rw [sphereArc_zero, hE0_eq, Real.sqrt_sq hL_pos.le, hd_eq0]; ring
    dsimp only; rw [h0]; linarith [hupper s hs_lt]
  have hzero := hmin.hasDerivAt_eq_zero (hsqrtE_d.sub hd_deriv)
  linarith

/-- **CROWN JEWEL 2B — Equal Boundary Distances Force Identical Unit-Speed Tangential Entry
Covectors for Arbitrary Non-Conformal `C¹` SPD 3D Metrics:** -/
theorem general_metric_equal_bdryDist_implies_equal_tangential_covector_3D
    {R : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₁ Dg₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {γ₁ γ₁' γ₁'' γ₂ γ₂' γ₂'' : ℝ → EuclideanSpace ℝ (Fin 3)}
    {x y : EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hx : ‖x‖ = R) (hy : ‖y‖ = R)
    (hg₁_symm : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g₁ z a b = g₁ z b a)
    (hg₂_symm : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g₂ z a b = g₂ z b a)
    (hg₁_psd : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ v : EuclideanSpace ℝ (Fin 3), 0 ≤ g₁ z v v)
    (hg₂_psd : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ v : EuclideanSpace ℝ (Fin 3), 0 ≤ g₂ z v v)
    (hg₁_c : ContinuousOn g₁ (Metric.closedBall 0 R))
    (hg₂_c : ContinuousOn g₂ (Metric.closedBall 0 R))
    (hg₁_d : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun p => g₁ p a b) (Dg₁ z a b) (Metric.closedBall 0 R) z)
    (hg₂_d : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun p => g₂ p a b) (Dg₂ z a b) (Metric.closedBall 0 R) z)
    (hDg₁_c : ContinuousOn (fun p : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ×
        (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) =>
        Dg₁ p.1.1 p.1.2 p.2.1 p.2.2)
      ((Metric.closedBall 0 R ×ˢ univ) ×ˢ (univ ×ˢ univ)))
    (hDg₂_c : ContinuousOn (fun p : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ×
        (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) =>
        Dg₂ p.1.1 p.1.2 p.2.1 p.2.2)
      ((Metric.closedBall 0 R ×ˢ univ) ×ˢ (univ ×ˢ univ)))
    (hgeo₁ : IsNonRadialGeodesic g₁ Dg₁ γ₁ γ₁' γ₁'' R)
    (hgeo₂ : IsNonRadialGeodesic g₂ Dg₂ γ₂ γ₂' γ₂'' R)
    (hγ₁0 : γ₁ 0 = x) (hγ₁1 : γ₁ 1 = y) (hγ₂0 : γ₂ 0 = x) (hγ₂1 : γ₂ 1 = y)
    (hsp₁ : 0 < g₁ x (γ₁' 0) (γ₁' 0)) (hsp₂ : 0 < g₂ x (γ₂' 0) (γ₂' 0))
    (hin₁ : inner ℝ (γ₁' 0) x < 0) (hin₂ : inner ℝ (γ₂' 0) x < 0)
    (hstay₁ : ∀ t ∈ Ioo (0 : ℝ) 1, ‖γ₁ t‖ < R) (hstay₂ : ∀ t ∈ Ioo (0 : ℝ) 1, ‖γ₂ t‖ < R)
    (hout₁ : 0 < inner ℝ y (γ₁' 1)) (hout₂ : 0 < inner ℝ y (γ₂' 1))
    (hmin₁ : riemBdryDist g₁ R x y = √(g₁ x (γ₁' 0) (γ₁' 0)))
    (hmin₂ : riemBdryDist g₂ R x y = √(g₂ x (γ₂' 0) (γ₂' 0)))
    (hdist : ∀ a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      riemBdryDist g₁ R a y = riemBdryDist g₂ R a y)
    (hdiff : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → inner ℝ u x = 0 →
      DifferentiableAt ℝ (fun s => riemBdryDist g₂ R (sphereArc R x u s) y) 0) :
    ∀ u : EuclideanSpace ℝ (Fin 3), inner ℝ u x = 0 →
      g₁ x (γ₁' 0) u / √(g₁ x (γ₁' 0) (γ₁' 0)) =
        g₂ x (γ₂' 0) u / √(g₂ x (γ₂' 0) (γ₂' 0)) := by
  intro w hw
  by_cases hw0 : w = 0
  · simp [hw0]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  let u : EuclideanSpace ℝ (Fin 3) := ‖w‖⁻¹ • w
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hw_pos.le),
      inv_mul_cancel₀ hw_pos.ne']
  have hu_orth : inner ℝ u x = 0 := by
    dsimp only [u]; rw [real_inner_smul_left, hw, mul_zero]
  have hD₀ := (hdiff u hu_norm hu_orth).hasDerivAt
  set D₀ := deriv (fun s => riemBdryDist g₂ R (sphereArc R x u s) y) 0
  have hD₀₁ : HasDerivAt (fun s => riemBdryDist g₁ R (sphereArc R x u s) (γ₁ 1)) D₀ 0 := by
    rw [hγ₁1]
    refine hD₀.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    have hsp : sphereArc R x u s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
      simpa [Metric.mem_sphere, dist_zero_right] using sphereArc_norm hR.le hx hu_norm hu_orth s
    exact hdist _ hsp
  have hD₀₂ : HasDerivAt (fun s => riemBdryDist g₂ R (sphereArc R x u s) (γ₂ 1)) D₀ 0 := by
    rwa [hγ₂1]
  have hfg₁ := general_metric_fermat_gauss_lemma_3D hR hg₁_symm hg₁_psd hg₁_c hg₁_d hDg₁_c hgeo₁
    hγ₁0 hx hu_norm hu_orth hsp₁ hin₁ hstay₁ (by rwa [hγ₁1]) (by rwa [hγ₁1])
    (fun s c => riemBdryDist_le g₁ c) (by rwa [hγ₁1]) hD₀₁
  have hfg₂ := general_metric_fermat_gauss_lemma_3D hR hg₂_symm hg₂_psd hg₂_c hg₂_d hDg₂_c hgeo₂
    hγ₂0 hx hu_norm hu_orth hsp₂ hin₂ hstay₂ (by rwa [hγ₂1]) (by rwa [hγ₂1])
    (fun s c => riemBdryDist_le g₂ c) (by rwa [hγ₂1]) hD₀₂
  have hRu_eq : g₁ x (γ₁' 0) (R • u) / √(g₁ x (γ₁' 0) (γ₁' 0)) =
      g₂ x (γ₂' 0) (R • u) / √(g₂ x (γ₂' 0) (γ₂' 0)) := by linarith
  simp only [map_smul, smul_eq_mul, mul_div_assoc] at hRu_eq
  have hu_eq : g₁ x (γ₁' 0) u / √(g₁ x (γ₁' 0) (γ₁' 0)) =
      g₂ x (γ₂' 0) u / √(g₂ x (γ₂' 0) (γ₂' 0)) := mul_left_cancel₀ hR.ne' hRu_eq
  have hw_eq : w = ‖w‖ • u := by
    dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
  rw [hw_eq]
  simp only [map_smul, smul_eq_mul, mul_div_assoc, hu_eq]

omit [CompleteSpace V] in
/-- **CROWN JEWEL 2C — Boundary-Normal Non-Conformal Initial-Velocity Rigidity (6-Line Algebraic
Proof!):**
For ANY symmetric positive-definite bilinear form `g_x` on `V`, if two strictly inward vectors
`v₁, v₂` (`⟨v₁, x⟩ < 0`, `⟨v₂, x⟩ < 0`) have equal `g_x`-speed (`g_x v₁ v₁ = g_x v₂ v₂`) and equal
tangential `g_x`-covectors (`g_x v₁ u = g_x v₂ u` for all `u ⊥ x`), then **`v₁ = v₂`**! -/
theorem general_metric_boundary_normal_equal_initial_velocity_3D
    {c₀ : ℝ} {g_x : V →L[ℝ] V →L[ℝ] ℝ} {x v₁ v₂ : V}
    (hc₀ : 0 < c₀)
    (hg_symm : ∀ a b : V, g_x a b = g_x b a)
    (hg_lo : ∀ v : V, c₀ * ‖v‖ ^ 2 ≤ g_x v v)
    (hin₁ : inner ℝ v₁ x < 0) (hin₂ : inner ℝ v₂ x < 0)
    (hspeed : g_x v₁ v₁ = g_x v₂ v₂)
    (htan : ∀ u : V, inner ℝ u x = 0 → g_x v₁ u = g_x v₂ u) :
    v₁ = v₂ := by
  let a : ℝ := inner ℝ v₁ x
  let b : ℝ := inner ℝ v₂ x
  let u₀ : V := b • v₁ - a • v₂
  have hu₀_orth : inner ℝ u₀ x = 0 := by
    dsimp only [u₀, a, b]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]; ring
  have h1 := htan u₀ hu₀_orth
  have hzero : (a + b) * (g_x v₁ v₁ - g_x v₁ v₂) = 0 := by
    dsimp only [u₀] at h1
    simp only [map_sub, map_smul, smul_eq_mul, hg_symm v₂ v₁] at h1
    calc (a + b) * (g_x v₁ v₁ - g_x v₁ v₂)
        = (b * g_x v₁ v₁ - a * g_x v₁ v₂) - (b * g_x v₁ v₂ - a * g_x v₂ v₂) +
            a * (g_x v₁ v₁ - g_x v₂ v₂) := by ring
      _ = 0 := by rw [h1, hspeed]; ring
  have hab_ne : a + b ≠ 0 := (add_neg hin₁ hin₂).ne
  have hcross : g_x v₁ v₂ = g_x v₁ v₁ :=
    sub_eq_zero.1 ((mul_eq_zero.1 hzero).resolve_left hab_ne) |>.symm
  have hdiff_zero : g_x (v₁ - v₂) (v₁ - v₂) = 0 := by
    simp only [map_sub, sub_apply, hg_symm v₂ v₁]
    linarith
  have hnorm_sq : c₀ * ‖v₁ - v₂‖ ^ 2 ≤ 0 := (hg_lo (v₁ - v₂)).trans_eq hdiff_zero
  have hnorm0 : ‖v₁ - v₂‖ = 0 := by
    have hle : ‖v₁ - v₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hnorm_sq hc₀
    exact sq_eq_zero_iff.1 (le_antisymm hle (sq_nonneg _))
  exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)

/-! ## Section 3: Discharged Non-Conformal Geodesic Shooting Stability & Outer-Shell Partial-Data
Stefanov–Uhlmann Contraction Rigidity (conditional; no hypothesis on `h` in the core) -/

omit [CompleteSpace V] in
private lemma gronwallBound_le_end_nc {δ K ε t : ℝ} (hδ : 0 ≤ δ) (hK : 0 < K) (hε : 0 ≤ ε)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    gronwallBound δ K ε t ≤ δ * Real.exp K + (ε / K) * (Real.exp K - 1) := by
  rw [gronwallBound_of_K_ne_0 hK.ne']
  have hexp : Real.exp (K * t) ≤ Real.exp K := Real.exp_le_exp.2 (by nlinarith [ht.2])
  have h1 : δ * Real.exp (K * t) ≤ δ * Real.exp K := mul_le_mul_of_nonneg_left hexp hδ
  have h2 : ε / K * (Real.exp (K * t) - 1) ≤ ε / K * (Real.exp K - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε hK.le)
  linarith

omit [CompleteSpace V] in
/-- **General Non-Conformal Geodesic IVP Shooting Stability:**
Combines `#1503`'s `christoffel_sub_norm_le` and `nonradial_geodesic_gronwall_stability` for ANY
6-component symmetric SPD perturbation `g₁ = g₀ + h` around a curved background `g₀` on ANY subset
`Ω ⊆ V` containing `γ₁` (in particular, the outer shell `A(r₀, R)` or the full ball `B_R`!). -/
theorem nonconformal_ivp_shooting_stability_3D
    {c₀ M_h M_Dh C_Γ₀ V₀ L_Γ : ℝ} {Ω : Set V}
    {g₀ h : V → V →L[ℝ] V →L[ℝ] ℝ}
    {Dg₀ Dh : V → V → V → V →L[ℝ] ℝ} {Γ₀ Γ₁ : V → V → V}
    {γ₀ γ₀' γ₀'' γ₁ γ₁' γ₁'' : ℝ → V}
    (hc₀ : 0 < c₀) (hMh : 0 ≤ M_h) (hMDh : 0 ≤ M_Dh) (hCΓ : 0 ≤ C_Γ₀)
    (hg₁_lo : ∀ z ∈ Ω, ∀ v : V, c₀ * ‖v‖ ^ 2 ≤ g₀ z v v + h z v v)
    (hh_bd : ∀ z ∈ Ω, ∀ u w : V, |h z u w| ≤ M_h * ‖u‖ * ‖w‖)
    (hDh_bd : ∀ z ∈ Ω, ∀ a b d : V, |Dh z a b d| ≤ M_Dh * ‖a‖ * ‖b‖ * ‖d‖)
    (hΓ₀_bd : ∀ z ∈ Ω, ∀ v : V, ‖Γ₀ z v‖ ≤ C_Γ₀ * ‖v‖ ^ 2)
    (hΓ₀ : ∀ z ∈ Ω, ∀ v w : V, g₀ z (Γ₀ z v) w = koszulForm Dg₀ z v w)
    (hΓ₁ : ∀ z ∈ Ω, ∀ v w : V,
      (g₀ z + h z) (Γ₁ z v) w = koszulForm (fun p a b => Dg₀ p a b + Dh p a b) z v w)
    (hγ₀_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₀ (γ₀' t) (Icc 0 1) t)
    (hγ₀'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₀' (γ₀'' t) (Icc 0 1) t)
    (hγ₁_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₁ (γ₁' t) (Icc 0 1) t)
    (hγ₁'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₁' (γ₁'' t) (Icc 0 1) t)
    (hγ₁_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ₁ t ∈ Ω)
    (hγ₁'_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ₁' t‖ ≤ V₀)
    (hode₀ : ∀ t ∈ Icc (0 : ℝ) 1, γ₀'' t + Γ₀ (γ₀ t) (γ₀' t) = 0)
    (hode₁ : ∀ t ∈ Icc (0 : ℝ) 1, γ₁'' t + Γ₁ (γ₁ t) (γ₁' t) = 0)
    (hLip : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Γ₀ (γ₁ t) (γ₁' t) - Γ₀ (γ₀ t) (γ₀' t)‖ ≤ L_Γ * max ‖γ₁ t - γ₀ t‖ ‖γ₁' t - γ₀' t‖) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      max ‖γ₁ t - γ₀ t‖ ‖γ₁' t - γ₀' t‖ ≤
        gronwallBound (max ‖γ₁ 0 - γ₀ 0‖ ‖γ₁' 0 - γ₀' 0‖) (max 1 L_Γ)
          (c₀⁻¹ * ((3 / 2) * M_Dh + C_Γ₀ * M_h) * V₀ ^ 2) t := by
  refine nonradial_geodesic_gronwall_stability hγ₀_d hγ₀'_d hγ₁_d hγ₁'_d hode₀ hode₁ hLip ?_
    (by positivity)
  intro t ht
  have hz : γ₁ t ∈ Ω := hγ₁_mem t ht
  have hdiff := christoffel_sub_norm_le (g₀ := g₀) (g₁ := fun z => g₀ z + h z)
    (Dg₀ := Dg₀) (Dg₁ := fun p a b => Dg₀ p a b + Dh p a b)
    (Γ₀ := Γ₀) (Γ₁ := Γ₁) (x := γ₁ t) (v := γ₁' t) hc₀
    (fun w => by simpa [add_apply] using hg₁_lo _ hz w)
    (hΓ₀ _ hz (γ₁' t)) (hΓ₁ _ hz (γ₁' t))
    (fun u w => by simpa [add_apply] using hh_bd _ hz u w)
    (fun a b d => by simpa [add_apply] using hDh_bd _ hz a b d)
  have hG0 := hΓ₀_bd _ hz (γ₁' t)
  have hv2 : ‖γ₁' t‖ ^ 2 ≤ V₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hγ₁'_bd t ht) 2
  have hstep : (3 / 2) * M_Dh * ‖γ₁' t‖ ^ 2 + M_h * ‖Γ₀ (γ₁ t) (γ₁' t)‖ ≤
      ((3 / 2) * M_Dh + C_Γ₀ * M_h) * V₀ ^ 2 := by
    have h1 : M_h * ‖Γ₀ (γ₁ t) (γ₁' t)‖ ≤ M_h * (C_Γ₀ * ‖γ₁' t‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hG0 hMh
    have h2 : ((3 / 2) * M_Dh + C_Γ₀ * M_h) * ‖γ₁' t‖ ^ 2 ≤
        ((3 / 2) * M_Dh + C_Γ₀ * M_h) * V₀ ^ 2 :=
      mul_le_mul_of_nonneg_left hv2 (by positivity)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hstep (inv_nonneg.2 hc₀.le)
  linarith

omit [CompleteSpace V] in
/-- **Zero-Nonconjugacy Single-Pass Non-Conformal Shooting Stability (Discharges `hcurve_stab`!):**
When `γ₁ 0 = γ₀ 0` and `γ₁' 0 = γ₀' 0` (proved in boundary-normal gauge from equal boundary
distances by Section 2!), proves explicit `C¹` trajectory stability:
`max ‖γ₁ t - γ₀ t‖ ‖γ₁' t - γ₀' t‖ ≤ C_shoot * (M_h + M_Dh)`! -/
theorem nonconformal_equal_lens_shooting_stability_3D
    {c₀ M_h M_Dh C_Γ₀ V₀ L_Γ : ℝ} {Ω : Set V}
    {g₀ h : V → V →L[ℝ] V →L[ℝ] ℝ}
    {Dg₀ Dh : V → V → V → V →L[ℝ] ℝ} {Γ₀ Γ₁ : V → V → V}
    {γ₀ γ₀' γ₀'' γ₁ γ₁' γ₁'' : ℝ → V}
    (hc₀ : 0 < c₀) (hMh : 0 ≤ M_h) (hMDh : 0 ≤ M_Dh) (hCΓ : 0 ≤ C_Γ₀)
    (hg₁_lo : ∀ z ∈ Ω, ∀ v : V, c₀ * ‖v‖ ^ 2 ≤ g₀ z v v + h z v v)
    (hh_bd : ∀ z ∈ Ω, ∀ u w : V, |h z u w| ≤ M_h * ‖u‖ * ‖w‖)
    (hDh_bd : ∀ z ∈ Ω, ∀ a b d : V, |Dh z a b d| ≤ M_Dh * ‖a‖ * ‖b‖ * ‖d‖)
    (hΓ₀_bd : ∀ z ∈ Ω, ∀ v : V, ‖Γ₀ z v‖ ≤ C_Γ₀ * ‖v‖ ^ 2)
    (hΓ₀ : ∀ z ∈ Ω, ∀ v w : V, g₀ z (Γ₀ z v) w = koszulForm Dg₀ z v w)
    (hΓ₁ : ∀ z ∈ Ω, ∀ v w : V,
      (g₀ z + h z) (Γ₁ z v) w = koszulForm (fun p a b => Dg₀ p a b + Dh p a b) z v w)
    (hγ₀_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₀ (γ₀' t) (Icc 0 1) t)
    (hγ₀'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₀' (γ₀'' t) (Icc 0 1) t)
    (hγ₁_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₁ (γ₁' t) (Icc 0 1) t)
    (hγ₁'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₁' (γ₁'' t) (Icc 0 1) t)
    (hγ₁_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ₁ t ∈ Ω)
    (hγ₁'_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ₁' t‖ ≤ V₀)
    (hode₀ : ∀ t ∈ Icc (0 : ℝ) 1, γ₀'' t + Γ₀ (γ₀ t) (γ₀' t) = 0)
    (hode₁ : ∀ t ∈ Icc (0 : ℝ) 1, γ₁'' t + Γ₁ (γ₁ t) (γ₁' t) = 0)
    (hLip : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Γ₀ (γ₁ t) (γ₁' t) - Γ₀ (γ₀ t) (γ₀' t)‖ ≤ L_Γ * max ‖γ₁ t - γ₀ t‖ ‖γ₁' t - γ₀' t‖)
    (hx₀ : γ₁ 0 = γ₀ 0) (hv₀ : γ₁' 0 = γ₀' 0) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      max ‖γ₁ t - γ₀ t‖ ‖γ₁' t - γ₀' t‖ ≤
        ((Real.exp (max 1 L_Γ) - 1) / max 1 L_Γ) *
          (c₀⁻¹ * max (3 / 2) C_Γ₀ * V₀ ^ 2) * (M_h + M_Dh) := by
  intro t ht
  have hivp := nonconformal_ivp_shooting_stability_3D hc₀ hMh hMDh hCΓ hg₁_lo hh_bd hDh_bd hΓ₀_bd
    hΓ₀ hΓ₁ hγ₀_d hγ₀'_d hγ₁_d hγ₁'_d hγ₁_mem hγ₁'_bd hode₀ hode₁ hLip t ht
  have hinit0 : max ‖γ₁ 0 - γ₀ 0‖ ‖γ₁' 0 - γ₀' 0‖ = 0 := by simp [hx₀, hv₀]
  rw [hinit0] at hivp
  have hK : 0 < max 1 L_Γ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hend := gronwallBound_le_end_nc le_rfl hK
    (by positivity : 0 ≤ c₀⁻¹ * ((3 / 2) * M_Dh + C_Γ₀ * M_h) * V₀ ^ 2) ht
  rw [zero_mul, zero_add] at hend
  have hcoef : (3 / 2) * M_Dh + C_Γ₀ * M_h ≤ max (3 / 2) C_Γ₀ * (M_h + M_Dh) := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left (3 / 2) C_Γ₀) hMDh
    have h2 := mul_le_mul_of_nonneg_right (le_max_right (3 / 2) C_Γ₀) hMh
    linarith
  have hexp_nn : 0 ≤ (Real.exp (max 1 L_Γ) - 1) / max 1 L_Γ :=
    div_nonneg (by linarith [Real.add_one_le_exp (max 1 L_Γ)]) hK.le
  have hbd : (c₀⁻¹ * ((3 / 2) * M_Dh + C_Γ₀ * M_h) * V₀ ^ 2 / max 1 L_Γ) *
      (Real.exp (max 1 L_Γ) - 1) ≤
      ((Real.exp (max 1 L_Γ) - 1) / max 1 L_Γ) *
        (c₀⁻¹ * max (3 / 2) C_Γ₀ * V₀ ^ 2) * (M_h + M_Dh) := by
    have hrew1 : (c₀⁻¹ * ((3 / 2) * M_Dh + C_Γ₀ * M_h) * V₀ ^ 2 / max 1 L_Γ) *
        (Real.exp (max 1 L_Γ) - 1) =
        ((Real.exp (max 1 L_Γ) - 1) / max 1 L_Γ) * (c₀⁻¹ * V₀ ^ 2) *
          ((3 / 2) * M_Dh + C_Γ₀ * M_h) := by ring
    have hrew2 : ((Real.exp (max 1 L_Γ) - 1) / max 1 L_Γ) *
        (c₀⁻¹ * max (3 / 2) C_Γ₀ * V₀ ^ 2) * (M_h + M_Dh) =
        ((Real.exp (max 1 L_Γ) - 1) / max 1 L_Γ) * (c₀⁻¹ * V₀ ^ 2) *
          (max (3 / 2) C_Γ₀ * (M_h + M_Dh)) := by ring
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_left hcoef (by positivity)
  linarith

omit [CompleteSpace V] in
/-- **Noisy-Data Non-Conjugate Non-Conformal BVP Shooting Stability:**
Two-pass Grönwall shooting bound for arbitrary 6-component perturbations `g₁ = g₀ + h` under
quantitative non-conjugacy `‖γ₁' 0 - γ₀' 0‖ ≤ C_jac * ‖η₀ 1 - γ₀ 1‖`, valid even when boundary
distances do NOT agree! -/
theorem nonconformal_bvp_nonconjugate_shooting_stability_3D
    {c₀ M_h M_Dh C_Γ₀ V₀ L_Γ C_jac : ℝ} {Ω : Set V}
    {g₀ h : V → V →L[ℝ] V →L[ℝ] ℝ}
    {Dg₀ Dh : V → V → V → V →L[ℝ] ℝ} {Γ₀ Γ₁ : V → V → V}
    {γ₀ γ₀' γ₀'' η₀ η₀' η₀'' γ₁ γ₁' γ₁'' : ℝ → V}
    (hc₀ : 0 < c₀) (hMh : 0 ≤ M_h) (hMDh : 0 ≤ M_Dh) (hCΓ : 0 ≤ C_Γ₀) (hCjac : 0 ≤ C_jac)
    (hg₁_lo : ∀ z ∈ Ω, ∀ v : V, c₀ * ‖v‖ ^ 2 ≤ g₀ z v v + h z v v)
    (hh_bd : ∀ z ∈ Ω, ∀ u w : V, |h z u w| ≤ M_h * ‖u‖ * ‖w‖)
    (hDh_bd : ∀ z ∈ Ω, ∀ a b d : V, |Dh z a b d| ≤ M_Dh * ‖a‖ * ‖b‖ * ‖d‖)
    (hΓ₀_bd : ∀ z ∈ Ω, ∀ v : V, ‖Γ₀ z v‖ ≤ C_Γ₀ * ‖v‖ ^ 2)
    (hΓ₀ : ∀ z ∈ Ω, ∀ v w : V, g₀ z (Γ₀ z v) w = koszulForm Dg₀ z v w)
    (hΓ₁ : ∀ z ∈ Ω, ∀ v w : V,
      (g₀ z + h z) (Γ₁ z v) w = koszulForm (fun p a b => Dg₀ p a b + Dh p a b) z v w)
    (hγ₀_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₀ (γ₀' t) (Icc 0 1) t)
    (hγ₀'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₀' (γ₀'' t) (Icc 0 1) t)
    (hη₀_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt η₀ (η₀' t) (Icc 0 1) t)
    (hη₀'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt η₀' (η₀'' t) (Icc 0 1) t)
    (hγ₁_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₁ (γ₁' t) (Icc 0 1) t)
    (hγ₁'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₁' (γ₁'' t) (Icc 0 1) t)
    (hγ₁_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ₁ t ∈ Ω)
    (hγ₁'_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ₁' t‖ ≤ V₀)
    (hode₀ : ∀ t ∈ Icc (0 : ℝ) 1, γ₀'' t + Γ₀ (γ₀ t) (γ₀' t) = 0)
    (hode_η : ∀ t ∈ Icc (0 : ℝ) 1, η₀'' t + Γ₀ (η₀ t) (η₀' t) = 0)
    (hode₁ : ∀ t ∈ Icc (0 : ℝ) 1, γ₁'' t + Γ₁ (γ₁ t) (γ₁' t) = 0)
    (hLip₀ : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Γ₀ (γ₁ t) (γ₁' t) - Γ₀ (γ₀ t) (γ₀' t)‖ ≤ L_Γ * max ‖γ₁ t - γ₀ t‖ ‖γ₁' t - γ₀' t‖)
    (hLip_η : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Γ₀ (γ₁ t) (γ₁' t) - Γ₀ (η₀ t) (η₀' t)‖ ≤ L_Γ * max ‖γ₁ t - η₀ t‖ ‖γ₁' t - η₀' t‖)
    (hstart₀ : γ₁ 0 = γ₀ 0) (hend₀ : γ₁ 1 = γ₀ 1)
    (hstart_η : η₀ 0 = γ₁ 0) (hvel_η : η₀' 0 = γ₁' 0)
    (hnonconj : ‖γ₁' 0 - γ₀' 0‖ ≤ C_jac * ‖η₀ 1 - γ₀ 1‖) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      max ‖γ₁ t - γ₀ t‖ ‖γ₁' t - γ₀' t‖ ≤
        (C_jac * Real.exp (max 1 L_Γ) + 1) *
          ((Real.exp (max 1 L_Γ) - 1) / max 1 L_Γ) *
          (c₀⁻¹ * max (3 / 2) C_Γ₀ * V₀ ^ 2) * (M_h + M_Dh) := by
  set K := max 1 L_Γ
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set B_sh : ℝ := ((Real.exp K - 1) / K) * (c₀⁻¹ * max (3 / 2) C_Γ₀ * V₀ ^ 2) * (M_h + M_Dh)
  have hB_nn : 0 ≤ B_sh := by
    have : 0 ≤ Real.exp K - 1 := by linarith [Real.add_one_le_exp K]
    positivity
  have hpass1 : ‖η₀ 1 - γ₀ 1‖ ≤ B_sh := by
    have h1 := nonconformal_equal_lens_shooting_stability_3D hc₀ hMh hMDh hCΓ hg₁_lo hh_bd hDh_bd
      hΓ₀_bd hΓ₀ hΓ₁ hη₀_d hη₀'_d hγ₁_d hγ₁'_d hγ₁_mem hγ₁'_bd hode_η hode₁ hLip_η
      hstart_η.symm hvel_η.symm 1 ⟨zero_le_one, le_rfl⟩
    have h2 : ‖η₀ 1 - γ₀ 1‖ = ‖γ₁ 1 - η₀ 1‖ := by rw [← hend₀, norm_sub_rev]
    rw [h2]; exact (le_max_left _ _).trans h1
  have hinit_bd : max ‖γ₁ 0 - γ₀ 0‖ ‖γ₁' 0 - γ₀' 0‖ ≤ C_jac * B_sh := by
    rw [hstart₀, sub_self, norm_zero, max_eq_right (norm_nonneg _)]
    exact hnonconj.trans (mul_le_mul_of_nonneg_left hpass1 hCjac)
  intro t ht
  have hivp := nonconformal_ivp_shooting_stability_3D hc₀ hMh hMDh hCΓ hg₁_lo hh_bd hDh_bd hΓ₀_bd
    hΓ₀ hΓ₁ hγ₀_d hγ₀'_d hγ₁_d hγ₁'_d hγ₁_mem hγ₁'_bd hode₀ hode₁ hLip₀ t ht
  have hinit_nn : 0 ≤ max ‖γ₁ 0 - γ₀ 0‖ ‖γ₁' 0 - γ₀' 0‖ :=
    (norm_nonneg (γ₁ 0 - γ₀ 0)).trans (le_max_left ‖γ₁ 0 - γ₀ 0‖ ‖γ₁' 0 - γ₀' 0‖)
  have hend := gronwallBound_le_end_nc hinit_nn hK
    (by positivity : 0 ≤ c₀⁻¹ * ((3 / 2) * M_Dh + C_Γ₀ * M_h) * V₀ ^ 2) ht
  have hcoef : (3 / 2) * M_Dh + C_Γ₀ * M_h ≤ max (3 / 2) C_Γ₀ * (M_h + M_Dh) := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left (3 / 2) C_Γ₀) hMDh
    have h2 := mul_le_mul_of_nonneg_right (le_max_right (3 / 2) C_Γ₀) hMh
    linarith
  have hexp_nn : 0 ≤ (Real.exp K - 1) / K :=
    div_nonneg (by linarith [Real.add_one_le_exp K]) hK.le
  have hterm1 : max ‖γ₁ 0 - γ₀ 0‖ ‖γ₁' 0 - γ₀' 0‖ * Real.exp K ≤
      C_jac * Real.exp K * B_sh := by
    have := mul_le_mul_of_nonneg_right hinit_bd (Real.exp_pos K).le
    linarith
  have hterm2 : (c₀⁻¹ * ((3 / 2) * M_Dh + C_Γ₀ * M_h) * V₀ ^ 2 / K) * (Real.exp K - 1) ≤ B_sh := by
    have hrew1 : (c₀⁻¹ * ((3 / 2) * M_Dh + C_Γ₀ * M_h) * V₀ ^ 2 / K) * (Real.exp K - 1) =
        ((Real.exp K - 1) / K) * (c₀⁻¹ * V₀ ^ 2) * ((3 / 2) * M_Dh + C_Γ₀ * M_h) := by ring
    have hrew2 : B_sh = ((Real.exp K - 1) / K) * (c₀⁻¹ * V₀ ^ 2) *
        (max (3 / 2) C_Γ₀ * (M_h + M_Dh)) := by dsimp only [B_sh]; ring
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_left hcoef (by positivity)
  have hsum : C_jac * Real.exp K * B_sh + B_sh = (C_jac * Real.exp K + 1) * B_sh := by ring
  have hgoal_eq : (C_jac * Real.exp K + 1) * B_sh =
      (C_jac * Real.exp K + 1) * ((Real.exp K - 1) / K) *
        (c₀⁻¹ * max (3 / 2) C_Γ₀ * V₀ ^ 2) * (M_h + M_Dh) := by
    dsimp only [B_sh]; ring
  linarith

/-- The closed outer shell `A(r₀, R) = {z | r₀ ≤ ‖z‖ ∧ ‖z‖ ≤ R}` in `ℝ³`. -/
def outerShell3D (r₀ R : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {z | r₀ ≤ ‖z‖ ∧ ‖z‖ ≤ R}

/-- **Outer-Shell Localized Two-Sided Stefanov–Uhlmann Pseudolinearization Bound (Core-Free):**
Restricts `#1503`'s quadratic pseudolinearization strictly to the outer shell `outerShell3D r₀ R`!
Requires `h, Dh` regularity/bounds and `g₀ + h ≥ 0` ONLY on `outerShell3D r₀ R` and ONLY for
shell-confined chords `c₀, c₁` (`c_i.γ t ∈ outerShell3D r₀ R`), with **ZERO assumption on the
interior core `‖z‖ < r₀`** (which may contain an arbitrary non-simple waveguide or trapping core!).
-/
theorem outer_shell_stefanov_uhlmann_pseudolinearization_3D
    {n : ℝ → ℝ} {r₀ R c_n L_n M_h M_Dh v₀ V₀ δ_c τ : ℝ}
    {x y : EuclideanSpace ℝ (Fin 3)}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (_hr₀ : 0 < r₀) (hcn : 0 < c_n) (hv₀ : 0 < v₀) (hLn : 0 ≤ L_n)
    (hMh_nn : 0 ≤ M_h) (hMDh_nn : 0 ≤ M_Dh) (hδc_nn : 0 ≤ δ_c) (hτ_nn : 0 ≤ τ)
    (hn_nn : ∀ r ∈ Icc 0 R, 0 ≤ n r)
    (hn_c : ContinuousOn n (Icc r₀ R)) (hn_lo : ∀ r ∈ Icc r₀ R, c_n ≤ n r)
    (hn_lip : ∀ r₁ ∈ Icc r₀ R, ∀ r₂ ∈ Icc r₀ R, |n r₁ - n r₂| ≤ L_n * |r₁ - r₂|)
    (hh_c : ContinuousOn h (outerShell3D r₀ R))
    (hh_bd : ∀ z ∈ outerShell3D r₀ R, ‖h z‖ ≤ M_h)
    (hh_d : ∀ z ∈ outerShell3D r₀ R, ∀ u w : EuclideanSpace ℝ (Fin 3),
      HasFDerivWithinAt (fun p => h p u w) (Dh z u w) (outerShell3D r₀ R) z)
    (hDh_bd : ∀ z ∈ outerShell3D r₀ R, ∀ u w : EuclideanSpace ℝ (Fin 3),
      ‖Dh z u w‖ ≤ M_Dh * ‖u‖ * ‖w‖)
    (hpsd : ∀ z ∈ outerShell3D r₀ R, ∀ v : EuclideanSpace ℝ (Fin 3),
      0 ≤ conformalMetric n z v v + h z v v)
    (c₀ c₁ : AdmissibleRadialCurve R x y)
    (hshell₀ : ∀ t ∈ Icc (0 : ℝ) 1, c₀.γ t ∈ outerShell3D r₀ R)
    (hshell₁ : ∀ t ∈ Icc (0 : ℝ) 1, c₁.γ t ∈ outerShell3D r₀ R)
    (hseg_shell : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      c₀.γ t + s • (c₁.γ t - c₀.γ t) ∈ outerShell3D r₀ R)
    (hmin₀ : radialLen n c₀.γ c₀.γ' = radialBdryDist n R x y)
    (hmin₁ : riemLen (fun z => conformalMetric n z + h z) c₁.γ c₁.γ' ≤
      riemBdryDist (fun z => conformalMetric n z + h z) R x y + τ)
    (hv₀_bd : ∀ t ∈ Icc (0 : ℝ) 1, v₀ ≤ ‖c₀.γ' t‖ ∧ ‖c₀.γ' t‖ ≤ V₀)
    (hv₁_bd : ∀ t ∈ Icc (0 : ℝ) 1, v₀ ≤ ‖c₁.γ' t‖ ∧ ‖c₁.γ' t‖ ≤ V₀)
    (hclose : ∀ t ∈ Icc (0 : ℝ) 1,
      max ‖c₁.γ t - c₀.γ t‖ ‖c₁.γ' t - c₀.γ' t‖ ≤ δ_c) :
    let E_Lip := ((V₀ / c_n) * M_Dh +
      ((2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
        V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h)) * δ_c
    |sym2TensorXRayIntegral n h c₀.γ c₀.γ'| ≤
      2 * |riemBdryDist (fun z => conformalMetric n z + h z) R x y - radialBdryDist n R x y| +
        2 * τ + (M_h ^ 2 / c_n ^ 4) * radialLen n c₁.γ c₁.γ' + E_Lip := by
  dsimp only
  have hV₀_pos : 0 < V₀ :=
    lt_of_lt_of_le hv₀ ((hv₀_bd 0 ⟨le_rfl, zero_le_one⟩).1.trans (hv₀_bd 0 ⟨le_rfl, zero_le_one⟩).2)
  have hγ₀_c : ContinuousOn c₀.γ (Icc 0 1) := fun t ht => (c₀.hasDeriv t ht).continuousWithinAt
  have hγ₁_c : ContinuousOn c₁.γ (Icc 0 1) := fun t ht => (c₁.hasDeriv t ht).continuousWithinAt
  have hn_m₀ : MapsTo (fun t => ‖c₀.γ t‖) (Icc 0 1) (Icc r₀ R) := fun t ht => hshell₀ t ht
  have hn_m₁ : MapsTo (fun t => ‖c₁.γ t‖) (Icc 0 1) (Icc r₀ R) := fun t ht => hshell₁ t ht
  -- Concavity upper bound along `c₀` (staying strictly in `outerShell3D r₀ R`)
  have hup : riemBdryDist (fun z => conformalMetric n z + h z) R x y - radialBdryDist n R x y ≤
      (1 / 2) * sym2TensorXRayIntegral n h c₀.γ c₀.γ' := by
    have hle := riemBdryDist_le (fun z => conformalMetric n z + h z) c₀
    have hlen_c₀ : ContinuousOn
        (fun t => √(conformalMetric n (c₀.γ t) (c₀.γ' t) (c₀.γ' t) +
          h (c₀.γ t) (c₀.γ' t) (c₀.γ' t))) (Icc 0 1) := by
      refine Real.continuous_sqrt.comp_continuousOn ?_
      have h1 : ContinuousOn (fun t => n ‖c₀.γ t‖ ^ 2 * ‖c₀.γ' t‖ ^ 2) (Icc 0 1) :=
        ((hn_c.comp (continuous_norm.continuousOn.comp hγ₀_c (mapsTo_univ _ _)) hn_m₀).pow 2).mul
          ((continuous_norm.continuousOn.comp c₀.cont_deriv (mapsTo_univ _ _)).pow 2)
      have h1' : ContinuousOn (fun t => conformalMetric n (c₀.γ t) (c₀.γ' t) (c₀.γ' t)) (Icc 0 1) :=
        h1.congr fun t _ => by rw [conformalMetric_self]
      exact h1'.add (((hh_c.comp hγ₀_c hshell₀).clm_apply c₀.cont_deriv).clm_apply c₀.cont_deriv)
    have hrad_c₀ : ContinuousOn (fun t => n ‖c₀.γ t‖ * ‖c₀.γ' t‖) (Icc 0 1) :=
      (hn_c.comp (continuous_norm.continuousOn.comp hγ₀_c (mapsTo_univ _ _)) hn_m₀).mul
        (continuous_norm.continuousOn.comp c₀.cont_deriv (mapsTo_univ _ _))
    have hxr_c₀ : ContinuousOn
        (fun t => h (c₀.γ t) (c₀.γ' t) (c₀.γ' t) / (n ‖c₀.γ t‖ * ‖c₀.γ' t‖)) (Icc 0 1) :=
      (((hh_c.comp hγ₀_c hshell₀).clm_apply c₀.cont_deriv).clm_apply c₀.cont_deriv).div hrad_c₀
        fun t ht => mul_ne_zero (lt_of_lt_of_le hcn (hn_lo _ (hn_m₀ ht))).ne'
          (lt_of_lt_of_le hv₀ (hv₀_bd t ht).1).ne'
    have hint_up : riemLen (fun z => conformalMetric n z + h z) c₀.γ c₀.γ' ≤
        radialLen n c₀.γ c₀.γ' + (1 / 2) * sym2TensorXRayIntegral n h c₀.γ c₀.γ' := by
      have hmono := intervalIntegral.integral_mono_on zero_le_one
        (hlen_c₀.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        ((hrad_c₀.intervalIntegrable_of_Icc (μ := volume) zero_le_one).add
          ((hxr_c₀.intervalIntegrable_of_Icc (μ := volume) zero_le_one).const_mul (1 / 2)))
        fun t ht => by
          have ha_pos : 0 < n ‖c₀.γ t‖ * ‖c₀.γ' t‖ :=
            mul_pos (lt_of_lt_of_le hcn (hn_lo _ (hn_m₀ ht)))
              (lt_of_lt_of_le hv₀ (hv₀_bd t ht).1)
          have hheq : conformalMetric n (c₀.γ t) (c₀.γ' t) (c₀.γ' t) =
              (n ‖c₀.γ t‖ * ‖c₀.γ' t‖) ^ 2 := by rw [conformalMetric_self, mul_pow]
          have hsq := sqrt_add_le_linear (a := (n ‖c₀.γ t‖ * ‖c₀.γ' t‖) ^ 2)
            (b := h (c₀.γ t) (c₀.γ' t) (c₀.γ' t)) (sq_pos_of_pos ha_pos)
            (by rw [← hheq]; exact hpsd _ (hshell₀ t ht) (c₀.γ' t))
          rw [Real.sqrt_sq ha_pos.le] at hsq
          have hdiv : h (c₀.γ t) (c₀.γ' t) (c₀.γ' t) / (2 * (n ‖c₀.γ t‖ * ‖c₀.γ' t‖)) =
              (1 / 2) * (h (c₀.γ t) (c₀.γ' t) (c₀.γ' t) / (n ‖c₀.γ t‖ * ‖c₀.γ' t‖)) := by ring
          rw [hheq]; linarith
      rw [intervalIntegral.integral_add
          (hrad_c₀.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
          ((hxr_c₀.intervalIntegrable_of_Icc (μ := volume) zero_le_one).const_mul (1 / 2)),
        intervalIntegral.integral_const_mul] at hmono
      simpa [riemLen, radialLen, sym2TensorXRayIntegral] using hmono
    linarith
  -- Quadratic lower bound along `c₁` (staying strictly in `outerShell3D r₀ R`)
  have hlo₁ : radialLen n c₁.γ c₁.γ' + (1 / 2) * sym2TensorXRayIntegral n h c₁.γ c₁.γ' -
      (M_h ^ 2 / (2 * c_n ^ 4)) * radialLen n c₁.γ c₁.γ' ≤
      riemLen (fun z => conformalMetric n z + h z) c₁.γ c₁.γ' := by
    have hlen_c₁ : ContinuousOn
        (fun t => √(conformalMetric n (c₁.γ t) (c₁.γ' t) (c₁.γ' t) +
          h (c₁.γ t) (c₁.γ' t) (c₁.γ' t))) (Icc 0 1) := by
      refine Real.continuous_sqrt.comp_continuousOn ?_
      have h1 : ContinuousOn (fun t => n ‖c₁.γ t‖ ^ 2 * ‖c₁.γ' t‖ ^ 2) (Icc 0 1) :=
        ((hn_c.comp (continuous_norm.continuousOn.comp hγ₁_c (mapsTo_univ _ _)) hn_m₁).pow 2).mul
          ((continuous_norm.continuousOn.comp c₁.cont_deriv (mapsTo_univ _ _)).pow 2)
      have h1' : ContinuousOn (fun t => conformalMetric n (c₁.γ t) (c₁.γ' t) (c₁.γ' t)) (Icc 0 1) :=
        h1.congr fun t _ => by rw [conformalMetric_self]
      exact h1'.add (((hh_c.comp hγ₁_c hshell₁).clm_apply c₁.cont_deriv).clm_apply c₁.cont_deriv)
    have hrad_c₁ : ContinuousOn (fun t => n ‖c₁.γ t‖ * ‖c₁.γ' t‖) (Icc 0 1) :=
      (hn_c.comp (continuous_norm.continuousOn.comp hγ₁_c (mapsTo_univ _ _)) hn_m₁).mul
        (continuous_norm.continuousOn.comp c₁.cont_deriv (mapsTo_univ _ _))
    have hxr_c₁ : ContinuousOn
        (fun t => h (c₁.γ t) (c₁.γ' t) (c₁.γ' t) / (n ‖c₁.γ t‖ * ‖c₁.γ' t‖)) (Icc 0 1) :=
      (((hh_c.comp hγ₁_c hshell₁).clm_apply c₁.cont_deriv).clm_apply c₁.cont_deriv).div hrad_c₁
        fun t ht => mul_ne_zero (lt_of_lt_of_le hcn (hn_lo _ (hn_m₁ ht))).ne'
          (lt_of_lt_of_le hv₀ (hv₁_bd t ht).1).ne'
    have hint_rad := hrad_c₁.intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hint_xr := hxr_c₁.intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hint_lhs := (hint_rad.add (hint_xr.const_mul (1 / 2))).sub
      (hint_rad.const_mul (M_h ^ 2 / (2 * c_n ^ 4)))
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint_lhs
      (hlen_c₁.intervalIntegrable_of_Icc (μ := volume) zero_le_one) fun t ht => by
        have hnt : c_n ≤ n ‖c₁.γ t‖ := hn_lo _ (hn_m₁ ht)
        have ha_pos : 0 < n ‖c₁.γ t‖ * ‖c₁.γ' t‖ :=
          mul_pos (lt_of_lt_of_le hcn hnt) (lt_of_lt_of_le hv₀ (hv₁_bd t ht).1)
        have hheq : conformalMetric n (c₁.γ t) (c₁.γ' t) (c₁.γ' t) =
            (n ‖c₁.γ t‖ * ‖c₁.γ' t‖) ^ 2 := by rw [conformalMetric_self, mul_pow]
        have hsq := sqrt_add_ge_linear_sub_quad (a := (n ‖c₁.γ t‖ * ‖c₁.γ' t‖) ^ 2)
          (b := h (c₁.γ t) (c₁.γ' t) (c₁.γ' t)) (sq_pos_of_pos ha_pos)
          (by rw [← hheq]; exact hpsd _ (hshell₁ t ht) (c₁.γ' t))
        rw [Real.sqrt_sq ha_pos.le] at hsq
        have hpow3 : 2 * (n ‖c₁.γ t‖ * ‖c₁.γ' t‖) ^ 2 * (n ‖c₁.γ t‖ * ‖c₁.γ' t‖) =
            2 * (n ‖c₁.γ t‖ * ‖c₁.γ' t‖) ^ 3 := by ring
        rw [hpow3] at hsq
        have hb_bd : |h (c₁.γ t) (c₁.γ' t) (c₁.γ' t)| ≤ M_h * ‖c₁.γ' t‖ ^ 2 := by
          calc |h (c₁.γ t) (c₁.γ' t) (c₁.γ' t)|
              = ‖h (c₁.γ t) (c₁.γ' t) (c₁.γ' t)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖h (c₁.γ t) (c₁.γ' t)‖ * ‖c₁.γ' t‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (‖h (c₁.γ t)‖ * ‖c₁.γ' t‖) * ‖c₁.γ' t‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ ≤ (M_h * ‖c₁.γ' t‖) * ‖c₁.γ' t‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hh_bd _ (hshell₁ t ht))
                  (norm_nonneg _)) (norm_nonneg _)
            _ = M_h * ‖c₁.γ' t‖ ^ 2 := by ring
        have hb2 : h (c₁.γ t) (c₁.γ' t) (c₁.γ' t) ^ 2 ≤ M_h ^ 2 * ‖c₁.γ' t‖ ^ 4 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hb_bd 2
          rw [sq_abs] at this; linarith
        have hq_le : h (c₁.γ t) (c₁.γ' t) (c₁.γ' t) ^ 2 / (2 * (n ‖c₁.γ t‖ * ‖c₁.γ' t‖) ^ 3) ≤
            (M_h ^ 2 / (2 * c_n ^ 4)) * (n ‖c₁.γ t‖ * ‖c₁.γ' t‖) := by
          have hden_pos : 0 < 2 * (n ‖c₁.γ t‖ * ‖c₁.γ' t‖) ^ 3 := by positivity
          have hcn4 : c_n ^ 4 ≤ n ‖c₁.γ t‖ ^ 4 := pow_le_pow_left₀ hcn.le hnt 4
          rw [div_le_iff₀ hden_pos]
          have hrew : (M_h ^ 2 / (2 * c_n ^ 4)) * (n ‖c₁.γ t‖ * ‖c₁.γ' t‖) *
              (2 * (n ‖c₁.γ t‖ * ‖c₁.γ' t‖) ^ 3) =
              M_h ^ 2 * (n ‖c₁.γ t‖ ^ 4 / c_n ^ 4) * ‖c₁.γ' t‖ ^ 4 := by
            field_simp [hcn.ne']
          rw [hrew]
          have hrat : 1 ≤ n ‖c₁.γ t‖ ^ 4 / c_n ^ 4 := (one_le_div (by positivity)).2 hcn4
          have hmul : M_h ^ 2 * ‖c₁.γ' t‖ ^ 4 ≤
              M_h ^ 2 * (n ‖c₁.γ t‖ ^ 4 / c_n ^ 4) * ‖c₁.γ' t‖ ^ 4 := by
            have := mul_le_mul_of_nonneg_left hrat (sq_nonneg M_h)
            have := mul_le_mul_of_nonneg_right this (pow_nonneg (norm_nonneg (c₁.γ' t)) 4)
            linarith
          exact hb2.trans hmul
        have hdiv : h (c₁.γ t) (c₁.γ' t) (c₁.γ' t) / (2 * (n ‖c₁.γ t‖ * ‖c₁.γ' t‖)) =
            (1 / 2) * (h (c₁.γ t) (c₁.γ' t) (c₁.γ' t) / (n ‖c₁.γ t‖ * ‖c₁.γ' t‖)) := by ring
        rw [hheq]; linarith
    rw [intervalIntegral.integral_sub (hint_rad.add (hint_xr.const_mul (1 / 2)))
        (hint_rad.const_mul _),
      intervalIntegral.integral_add hint_rad (hint_xr.const_mul (1 / 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    simpa [riemLen, radialLen, sym2TensorXRayIntegral] using hmono
  -- Lipschitz difference between `I₂(h)(c₁)` and `I₂(h)(c₀)` strictly inside `outerShell3D r₀ R`
  have hI_diff : |sym2TensorXRayIntegral n h c₁.γ c₁.γ' - sym2TensorXRayIntegral n h c₀.γ c₀.γ'| ≤
      ((V₀ / c_n) * M_Dh + ((2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
        V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h)) * δ_c := by
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
        |h (c₁.γ t) (c₁.γ' t) (c₁.γ' t) / (n ‖c₁.γ t‖ * ‖c₁.γ' t‖) -
          h (c₀.γ t) (c₀.γ' t) (c₀.γ' t) / (n ‖c₀.γ t‖ * ‖c₀.γ' t‖)| ≤
        ((V₀ / c_n) * M_Dh + ((2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
          V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h)) * δ_c := by
      intro t ht
      have hnt₀ : c_n ≤ n ‖c₀.γ t‖ := hn_lo _ (hn_m₀ ht)
      have hnt₁ : c_n ≤ n ‖c₁.γ t‖ := hn_lo _ (hn_m₁ ht)
      have hv₀_lo : v₀ ≤ ‖c₀.γ' t‖ := (hv₀_bd t ht).1
      have hv₀_hi : ‖c₀.γ' t‖ ≤ V₀ := (hv₀_bd t ht).2
      have hv₁_lo : v₀ ≤ ‖c₁.γ' t‖ := (hv₁_bd t ht).1
      have hv₁_hi : ‖c₁.γ' t‖ ≤ V₀ := (hv₁_bd t ht).2
      have hdx : ‖c₁.γ t - c₀.γ t‖ ≤ δ_c := (le_max_left _ _).trans (hclose t ht)
      have hdv : ‖c₁.γ' t - c₀.γ' t‖ ≤ δ_c := (le_max_right _ _).trans (hclose t ht)
      -- MVT along segment `s ↦ c₀.γ t + s • (c₁.γ t - c₀.γ t)` inside `outerShell3D r₀ R`
      have hdh_x : |h (c₁.γ t) (c₁.γ' t) (c₁.γ' t) - h (c₀.γ t) (c₁.γ' t) (c₁.γ' t)| ≤
          M_Dh * ‖c₁.γ' t‖ ^ 2 * ‖c₁.γ t - c₀.γ t‖ := by
        let φ : ℝ → ℝ := fun s => h (c₀.γ t + s • (c₁.γ t - c₀.γ t)) (c₁.γ' t) (c₁.γ' t)
        have hφ_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ
            (Dh (c₀.γ t + s • (c₁.γ t - c₀.γ t)) (c₁.γ' t) (c₁.γ' t) (c₁.γ t - c₀.γ t))
            (Icc 0 1) s := fun s hs => by
          have hseg_d : HasDerivWithinAt (fun u => c₀.γ t + u • (c₁.γ t - c₀.γ t))
              (c₁.γ t - c₀.γ t) (Icc 0 1) s := by
            have h1 := ((hasDerivAt_const s (c₀.γ t)).add
              ((hasDerivAt_id' s).smul_const (c₁.γ t - c₀.γ t)))
            rw [zero_add, one_smul] at h1; exact h1.hasDerivWithinAt
          exact (hh_d _ (hseg_shell t ht s hs) (c₁.γ' t) (c₁.γ' t)).comp_hasDerivWithinAt s
            hseg_d (fun u hu => hseg_shell t ht u hu)
        have hφ_bd : ∀ s ∈ Icc (0 : ℝ) 1,
            ‖Dh (c₀.γ t + s • (c₁.γ t - c₀.γ t)) (c₁.γ' t) (c₁.γ' t) (c₁.γ t - c₀.γ t)‖ ≤
              M_Dh * ‖c₁.γ' t‖ ^ 2 * ‖c₁.γ t - c₀.γ t‖ := fun s hs => by
          calc ‖Dh _ (c₁.γ' t) (c₁.γ' t) (c₁.γ t - c₀.γ t)‖
              ≤ ‖Dh _ (c₁.γ' t) (c₁.γ' t)‖ * ‖c₁.γ t - c₀.γ t‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ (M_Dh * ‖c₁.γ' t‖ * ‖c₁.γ' t‖) * ‖c₁.γ t - c₀.γ t‖ :=
                mul_le_mul_of_nonneg_right (hDh_bd _ (hseg_shell t ht s hs) _ _) (norm_nonneg _)
            _ = M_Dh * ‖c₁.γ' t‖ ^ 2 * ‖c₁.γ t - c₀.γ t‖ := by ring
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ_d hφ_bd
          (convex_Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        simpa [φ, Real.norm_eq_abs] using hmvt
      have hdh_v : |h (c₀.γ t) (c₁.γ' t) (c₁.γ' t) - h (c₀.γ t) (c₀.γ' t) (c₀.γ' t)| ≤
          2 * M_h * V₀ * ‖c₁.γ' t - c₀.γ' t‖ := by
        have hsplit : h (c₀.γ t) (c₁.γ' t) (c₁.γ' t) - h (c₀.γ t) (c₀.γ' t) (c₀.γ' t) =
            h (c₀.γ t) (c₁.γ' t - c₀.γ' t) (c₁.γ' t) +
            h (c₀.γ t) (c₀.γ' t) (c₁.γ' t - c₀.γ' t) := by
          simp only [map_sub, sub_apply]; ring
        rw [hsplit]
        have h1 : |h (c₀.γ t) (c₁.γ' t - c₀.γ' t) (c₁.γ' t)| ≤
            M_h * ‖c₁.γ' t - c₀.γ' t‖ * V₀ := by
          calc |h (c₀.γ t) (c₁.γ' t - c₀.γ' t) (c₁.γ' t)|
              = ‖h (c₀.γ t) (c₁.γ' t - c₀.γ' t) (c₁.γ' t)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖h (c₀.γ t) (c₁.γ' t - c₀.γ' t)‖ * ‖c₁.γ' t‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (‖h (c₀.γ t)‖ * ‖c₁.γ' t - c₀.γ' t‖) * ‖c₁.γ' t‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ ≤ (M_h * ‖c₁.γ' t - c₀.γ' t‖) * V₀ :=
                mul_le_mul (mul_le_mul_of_nonneg_right (hh_bd _ (hshell₀ t ht)) (norm_nonneg _))
                  hv₁_hi (norm_nonneg _) (by positivity)
        have h2 : |h (c₀.γ t) (c₀.γ' t) (c₁.γ' t - c₀.γ' t)| ≤
            M_h * V₀ * ‖c₁.γ' t - c₀.γ' t‖ := by
          calc |h (c₀.γ t) (c₀.γ' t) (c₁.γ' t - c₀.γ' t)|
              = ‖h (c₀.γ t) (c₀.γ' t) (c₁.γ' t - c₀.γ' t)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖h (c₀.γ t) (c₀.γ' t)‖ * ‖c₁.γ' t - c₀.γ' t‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (‖h (c₀.γ t)‖ * ‖c₀.γ' t‖) * ‖c₁.γ' t - c₀.γ' t‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ ≤ (M_h * V₀) * ‖c₁.γ' t - c₀.γ' t‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul (hh_bd _ (hshell₀ t ht)) hv₀_hi
                  (norm_nonneg _) hMh_nn) (norm_nonneg _)
        have := (abs_add_le _ _).trans (add_le_add h1 h2)
        linarith
      have hnum_bd : |h (c₀.γ t) (c₀.γ' t) (c₀.γ' t)| ≤ M_h * V₀ ^ 2 := by
        calc |h (c₀.γ t) (c₀.γ' t) (c₀.γ' t)|
            = ‖h (c₀.γ t) (c₀.γ' t) (c₀.γ' t)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖h (c₀.γ t) (c₀.γ' t)‖ * ‖c₀.γ' t‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖h (c₀.γ t)‖ * ‖c₀.γ' t‖) * ‖c₀.γ' t‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ (M_h * V₀) * V₀ :=
              mul_le_mul (mul_le_mul (hh_bd _ (hshell₀ t ht)) hv₀_hi (norm_nonneg _) hMh_nn)
                hv₀_hi (norm_nonneg _) (by positivity)
          _ = M_h * V₀ ^ 2 := by ring
      have hdn : |n ‖c₁.γ t‖ - n ‖c₀.γ t‖| ≤ L_n * δ_c :=
        (hn_lip _ (hn_m₁ ht) _ (hn_m₀ ht)).trans
          (mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans hdx) hLn)
      have hdn_v : |‖c₁.γ' t‖ - ‖c₀.γ' t‖| ≤ δ_c := (abs_norm_sub_norm_le _ _).trans hdv
      set A₁ := h (c₁.γ t) (c₁.γ' t) (c₁.γ' t)
      set A₀ := h (c₀.γ t) (c₀.γ' t) (c₀.γ' t)
      set n₁ := n ‖c₁.γ t‖
      set n₀ := n ‖c₀.γ t‖
      set v₁ := ‖c₁.γ' t‖
      set v₀' := ‖c₀.γ' t‖
      have hn₁_pos : 0 < n₁ := lt_of_lt_of_le hcn hnt₁
      have hn₀_pos : 0 < n₀ := lt_of_lt_of_le hcn hnt₀
      have hv₁_pos : 0 < v₁ := lt_of_lt_of_le hv₀ hv₁_lo
      have hv₀'_pos : 0 < v₀' := lt_of_lt_of_le hv₀ hv₀_lo
      have hdecomp : A₁ / (n₁ * v₁) - A₀ / (n₀ * v₀') =
          (A₁ - h (c₀.γ t) (c₁.γ' t) (c₁.γ' t)) / (n₁ * v₁) +
          (h (c₀.γ t) (c₁.γ' t) (c₁.γ' t) - A₀) / (n₁ * v₁) +
          A₀ * (n₀ - n₁) / (n₁ * n₀ * v₁) +
          A₀ * (v₀' - v₁) / (n₀ * v₁ * v₀') := by
        field_simp [hn₁_pos.ne', hn₀_pos.ne', hv₁_pos.ne', hv₀'_pos.ne']; ring
      rw [hdecomp]
      have ht1 : |(A₁ - h (c₀.γ t) (c₁.γ' t) (c₁.γ' t)) / (n₁ * v₁)| ≤ (V₀ / c_n) * M_Dh * δ_c := by
        rw [abs_div, abs_of_pos (mul_pos hn₁_pos hv₁_pos), div_le_iff₀ (mul_pos hn₁_pos hv₁_pos)]
        have h1 : M_Dh * v₁ ^ 2 * ‖c₁.γ t - c₀.γ t‖ ≤ (V₀ / c_n) * M_Dh * δ_c * (n₁ * v₁) := by
          have h2 : v₁ ^ 2 ≤ V₀ * v₁ := by
            rw [sq]; exact mul_le_mul_of_nonneg_right hv₁_hi hv₁_pos.le
          have h3 : (V₀ / c_n) * (n₁ * v₁) = (n₁ / c_n) * (V₀ * v₁) := by ring
          have h4 : 1 ≤ n₁ / c_n := (one_le_div hcn).2 hnt₁
          have h5 : v₁ ^ 2 ≤ (V₀ / c_n) * (n₁ * v₁) := by
            rw [h3]; exact h2.trans (le_mul_of_one_le_left (by positivity) h4)
          have h6 := mul_le_mul h5 hdx (norm_nonneg _) (by positivity)
          have h7 := mul_le_mul_of_nonneg_left h6 hMDh_nn
          linarith
        exact hdh_x.trans h1
      have ht2 : |(h (c₀.γ t) (c₁.γ' t) (c₁.γ' t) - A₀) / (n₁ * v₁)| ≤
          (2 * V₀ / (c_n * v₀)) * M_h * δ_c := by
        rw [abs_div, abs_of_pos (mul_pos hn₁_pos hv₁_pos), div_le_iff₀ (mul_pos hn₁_pos hv₁_pos)]
        have hcv : c_n * v₀ ≤ n₁ * v₁ := mul_le_mul hnt₁ hv₁_lo hv₀.le (by positivity)
        have h1 : 2 * M_h * V₀ * ‖c₁.γ' t - c₀.γ' t‖ ≤
            (2 * V₀ / (c_n * v₀)) * M_h * δ_c * (n₁ * v₁) := by
          have h2 : (2 * V₀ / (c_n * v₀)) * (n₁ * v₁) ≥ 2 * V₀ := by
            rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hcn hv₀)]
            exact mul_le_mul_of_nonneg_left hcv (by positivity)
          have h3 := mul_le_mul h2 hdv (norm_nonneg _) (by positivity)
          have h4 := mul_le_mul_of_nonneg_left h3 hMh_nn
          linarith
        exact hdh_v.trans h1
      have ht3 : |A₀ * (n₀ - n₁) / (n₁ * n₀ * v₁)| ≤
          ((L_n * V₀ ^ 2) / (c_n ^ 2 * v₀)) * M_h * δ_c := by
        rw [abs_div, abs_mul, abs_sub_comm, abs_of_pos (by positivity : 0 < n₁ * n₀ * v₁),
          div_le_iff₀ (by positivity : 0 < n₁ * n₀ * v₁)]
        have hden : c_n ^ 2 * v₀ ≤ n₁ * n₀ * v₁ := by
          have h1 : c_n * c_n ≤ n₁ * n₀ := mul_le_mul hnt₁ hnt₀ hcn.le (by positivity)
          have h2 := mul_le_mul h1 hv₁_lo hv₀.le (by positivity)
          linarith [sq c_n]
        have h1 : |A₀| * |n₁ - n₀| ≤ (M_h * V₀ ^ 2) * (L_n * δ_c) :=
          mul_le_mul hnum_bd hdn (abs_nonneg _) (by positivity)
        have h2 : (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) * (n₁ * n₀ * v₁) ≥ L_n * V₀ ^ 2 := by
          rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left hden (by positivity)
        have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hMh_nn hδc_nn)
        linarith
      have ht4 : |A₀ * (v₀' - v₁) / (n₀ * v₁ * v₀')| ≤
          (V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h * δ_c := by
        rw [abs_div, abs_mul, abs_sub_comm, abs_of_pos (by positivity : 0 < n₀ * v₁ * v₀'),
          div_le_iff₀ (by positivity : 0 < n₀ * v₁ * v₀')]
        have hden : c_n * v₀ ^ 2 ≤ n₀ * v₁ * v₀' := by
          have h1 : c_n * v₀ ≤ n₀ * v₁ := mul_le_mul hnt₀ hv₁_lo hv₀.le (by positivity)
          have h2 := mul_le_mul h1 hv₀_lo hv₀.le (by positivity)
          linarith [sq v₀]
        have h1 : |A₀| * |v₁ - v₀'| ≤ (M_h * V₀ ^ 2) * δ_c :=
          mul_le_mul hnum_bd hdn_v (abs_nonneg _) (by positivity)
        have h2 : V₀ ^ 2 / (c_n * v₀ ^ 2) * (n₀ * v₁ * v₀') ≥ V₀ ^ 2 := by
          rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left hden (sq_nonneg _)
        have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hMh_nn hδc_nn)
        linarith
      refine (abs_add_le _ _).trans ?_
      refine (add_le_add ((abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_
      linarith
    have hrad_c₀ : ContinuousOn (fun t => n ‖c₀.γ t‖ * ‖c₀.γ' t‖) (Icc 0 1) :=
      (hn_c.comp (continuous_norm.continuousOn.comp hγ₀_c (mapsTo_univ _ _)) hn_m₀).mul
        (continuous_norm.continuousOn.comp c₀.cont_deriv (mapsTo_univ _ _))
    have hrad_c₁ : ContinuousOn (fun t => n ‖c₁.γ t‖ * ‖c₁.γ' t‖) (Icc 0 1) :=
      (hn_c.comp (continuous_norm.continuousOn.comp hγ₁_c (mapsTo_univ _ _)) hn_m₁).mul
        (continuous_norm.continuousOn.comp c₁.cont_deriv (mapsTo_univ _ _))
    have hxr_c₀ : ContinuousOn
        (fun t => h (c₀.γ t) (c₀.γ' t) (c₀.γ' t) / (n ‖c₀.γ t‖ * ‖c₀.γ' t‖)) (Icc 0 1) :=
      (((hh_c.comp hγ₀_c hshell₀).clm_apply c₀.cont_deriv).clm_apply c₀.cont_deriv).div hrad_c₀
        fun t ht => mul_ne_zero (lt_of_lt_of_le hcn (hn_lo _ (hn_m₀ ht))).ne'
          (lt_of_lt_of_le hv₀ (hv₀_bd t ht).1).ne'
    have hxr_c₁ : ContinuousOn
        (fun t => h (c₁.γ t) (c₁.γ' t) (c₁.γ' t) / (n ‖c₁.γ t‖ * ‖c₁.γ' t‖)) (Icc 0 1) :=
      (((hh_c.comp hγ₁_c hshell₁).clm_apply c₁.cont_deriv).clm_apply c₁.cont_deriv).div hrad_c₁
        fun t ht => mul_ne_zero (lt_of_lt_of_le hcn (hn_lo _ (hn_m₁ ht))).ne'
          (lt_of_lt_of_le hv₀ (hv₁_bd t ht).1).ne'
    have hint0 := hxr_c₀.intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hint1 := hxr_c₁.intervalIntegrable_of_Icc (μ := volume) zero_le_one
    rw [sym2TensorXRayIntegral, sym2TensorXRayIntegral, ← intervalIntegral.integral_sub hint1 hint0]
    have hnorm_le := intervalIntegral.norm_integral_le_integral_norm (μ := volume) zero_le_one
      (f := fun t => h (c₁.γ t) (c₁.γ' t) (c₁.γ' t) / (n ‖c₁.γ t‖ * ‖c₁.γ' t‖) -
          h (c₀.γ t) (c₀.γ' t) (c₀.γ' t) / (n ‖c₀.γ t‖ * ‖c₀.γ' t‖))
    rw [Real.norm_eq_abs] at hnorm_le
    refine hnorm_le.trans ?_
    have hmono := intervalIntegral.integral_mono_on zero_le_one (hint1.sub hint0).norm
      intervalIntegrable_const fun t ht => by
        rw [Real.norm_eq_abs]
        exact hpt t ht
    simpa using hmono
  have hdist₀_le : radialBdryDist n R x y ≤ radialLen n c₁.γ c₁.γ' := radialBdryDist_le hn_nn c₁
  have hI_diff_l := (abs_le.1 hI_diff).1
  have hda := le_abs_self
    (riemBdryDist (fun z => conformalMetric n z + h z) R x y - radialBdryDist n R x y)
  have hdb := neg_le_abs
    (riemBdryDist (fun z => conformalMetric n z + h z) R x y - radialBdryDist n R x y)
  have hE_nn : 0 ≤ ((V₀ / c_n) * M_Dh +
      ((2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
        V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h)) * δ_c := by positivity
  have hlen_nn : 0 ≤ radialLen n c₁.γ c₁.γ' := radialLen_nonneg hn_nn c₁
  have hq_nn : 0 ≤ (M_h ^ 2 / c_n ^ 4) * radialLen n c₁.γ c₁.γ' := by positivity
  have h2q : 2 * ((M_h ^ 2 / (2 * c_n ^ 4)) * radialLen n c₁.γ c₁.γ') =
      (M_h ^ 2 / c_n ^ 4) * radialLen n c₁.γ c₁.γ' := by ring
  rw [abs_le]
  constructor <;> linarith

/-- **CROWN JEWEL 3 — Outer-Shell Partial-Data Non-Conformal Stefanov–Uhlmann Contraction Rigidity
(conditional on a quantitative linear stability estimate):**
On the outer shell `outerShell3D r₀ R = {z | r₀ ≤ ‖z‖ ≤ R}`, suppose `g₁ = g₀ + h` has identical
boundary distances to `g₀ = n(‖z‖)² I`
on **shell-confined pairs**, satisfies non-conformal geodesic shooting stability on the shell
(discharged by `nonconformal_equal_lens_shooting_stability_3D`), and obeys a quantitative
outer-shell 2-tensor X-ray stability estimate `M_h + M_Dh ≤ C_stab * B` (matching the `NC-3`
upgrade of `#1500` `D16g`). With **ZERO assumption on the interior core `‖z‖ < r₀`**, smallness
`C_stab * C_Q * (M_h + M_Dh) < 1` forces **`h z = 0` for every `z ∈ outerShell3D r₀ R`**.
No gauge is a hypothesis: it is hidden in the stability estimate, whose `B = 0` case is
s-injectivity of the shell X-ray transform for this `h`. "No assumption on the core" refers to the
hypotheses on `h`; the data `riemBdryDist (g₀ + h) R x y` are whole-ball distances, so the core
still enters through the data. -/
theorem outer_shell_nonconformal_contraction_rigidity_3D
    {n : ℝ → ℝ} {r₀ R c_n L_n M_h M_Dh v₀ V₀ L_max C_geo C_stab : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hr₀ : 0 < r₀) (hcn : 0 < c_n) (hv₀ : 0 < v₀) (hV₀ : 0 < V₀) (hLn : 0 ≤ L_n)
    (hMh_nn : 0 ≤ M_h) (hMDh_nn : 0 ≤ M_Dh) (hLmax_nn : 0 ≤ L_max) (hCgeo_nn : 0 ≤ C_geo)
    (hn_nn : ∀ r ∈ Icc 0 R, 0 ≤ n r)
    (hn_c : ContinuousOn n (Icc r₀ R)) (hn_lo : ∀ r ∈ Icc r₀ R, c_n ≤ n r)
    (hn_lip : ∀ r₁ ∈ Icc r₀ R, ∀ r₂ ∈ Icc r₀ R, |n r₁ - n r₂| ≤ L_n * |r₁ - r₂|)
    (hh_c : ContinuousOn h (outerShell3D r₀ R))
    (hh_bd : ∀ z ∈ outerShell3D r₀ R, ‖h z‖ ≤ M_h)
    (hh_d : ∀ z ∈ outerShell3D r₀ R, ∀ u w : EuclideanSpace ℝ (Fin 3),
      HasFDerivWithinAt (fun p => h p u w) (Dh z u w) (outerShell3D r₀ R) z)
    (hDh_bd : ∀ z ∈ outerShell3D r₀ R, ∀ u w : EuclideanSpace ℝ (Fin 3),
      ‖Dh z u w‖ ≤ M_Dh * ‖u‖ * ‖w‖)
    (hpsd : ∀ z ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3),
      0 ≤ conformalMetric n z w w + h z w w)
    (hcurve_stab : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c₀ : AdmissibleRadialCurve R x y,
        radialLen n c₀.γ c₀.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, c₀.γ t ∈ outerShell3D r₀ R) →
        (∀ t ∈ Icc (0 : ℝ) 1, v₀ ≤ ‖c₀.γ' t‖ ∧ ‖c₀.γ' t‖ ≤ V₀) →
        riemBdryDist (fun z => conformalMetric n z + h z) R x y = radialBdryDist n R x y ∧
        ∃ c₁ : AdmissibleRadialCurve R x y,
          (∀ t ∈ Icc (0 : ℝ) 1, c₁.γ t ∈ outerShell3D r₀ R) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
            c₀.γ t + s • (c₁.γ t - c₀.γ t) ∈ outerShell3D r₀ R) ∧
          riemLen (fun z => conformalMetric n z + h z) c₁.γ c₁.γ' =
            riemBdryDist (fun z => conformalMetric n z + h z) R x y ∧
          radialLen n c₁.γ c₁.γ' ≤ L_max ∧
          (∀ t ∈ Icc (0 : ℝ) 1, v₀ ≤ ‖c₁.γ' t‖ ∧ ‖c₁.γ' t‖ ≤ V₀) ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            max ‖c₁.γ t - c₀.γ t‖ ‖c₁.γ' t - c₀.γ' t‖ ≤ C_geo * (M_h + M_Dh)))
    (hlin_stab_shell : ∀ B : ℝ, 0 ≤ B →
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ c₀ : AdmissibleRadialCurve R x y,
          radialLen n c₀.γ c₀.γ' = radialBdryDist n R x y →
          (∀ t ∈ Icc (0 : ℝ) 1, c₀.γ t ∈ outerShell3D r₀ R) →
          (∀ t ∈ Icc (0 : ℝ) 1, v₀ ≤ ‖c₀.γ' t‖ ∧ ‖c₀.γ' t‖ ≤ V₀) →
          |sym2TensorXRayIntegral n h c₀.γ c₀.γ'| ≤ B) →
      M_h + M_Dh ≤ C_stab * B)
    (hsmall :
      C_stab *
        (L_max / c_n ^ 4 +
          (V₀ / c_n + 2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
            V₀ ^ 2 / (c_n * v₀ ^ 2)) * C_geo) * (M_h + M_Dh) < 1) :
    ∀ z ∈ outerShell3D r₀ R, h z = 0 := by
  set M := M_h + M_Dh
  have hM_nn : 0 ≤ M := add_nonneg hMh_nn hMDh_nn
  set K_lip := V₀ / c_n + 2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
    V₀ ^ 2 / (c_n * v₀ ^ 2)
  set C_Q := L_max / c_n ^ 4 + K_lip * C_geo
  have hCQ_nn : 0 ≤ C_Q := by positivity
  have hB : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c₀ : AdmissibleRadialCurve R x y,
        radialLen n c₀.γ c₀.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, c₀.γ t ∈ outerShell3D r₀ R) →
        (∀ t ∈ Icc (0 : ℝ) 1, v₀ ≤ ‖c₀.γ' t‖ ∧ ‖c₀.γ' t‖ ≤ V₀) →
        |sym2TensorXRayIntegral n h c₀.γ c₀.γ'| ≤ C_Q * M ^ 2 := by
    intro x hx y hy c₀ hmin₀ hsh₀ hv₀_c
    obtain ⟨hdeq, c₁, hsh₁, hseg, hmin₁, hL₁, hv₁_c, hclose⟩ :=
      hcurve_stab x hx y hy c₀ hmin₀ hsh₀ hv₀_c
    have hsu := outer_shell_stefanov_uhlmann_pseudolinearization_3D hr₀ hcn hv₀ hLn hMh_nn hMDh_nn
      (mul_nonneg hCgeo_nn hM_nn) le_rfl hn_nn hn_c hn_lo hn_lip hh_c hh_bd hh_d hDh_bd hpsd
      c₀ c₁ hsh₀ hsh₁ hseg hmin₀ (by rw [hmin₁, add_zero]) hv₀_c hv₁_c hclose
    simp only [hdeq, sub_self, abs_zero, mul_zero, zero_add] at hsu
    have h1 : (M_h ^ 2 / c_n ^ 4) * radialLen n c₁.γ c₁.γ' ≤ (L_max / c_n ^ 4) * M ^ 2 := by
      have hMhM : M_h ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hMh_nn (le_add_of_nonneg_right hMDh_nn) 2
      calc (M_h ^ 2 / c_n ^ 4) * radialLen n c₁.γ c₁.γ'
          ≤ (M_h ^ 2 / c_n ^ 4) * L_max := mul_le_mul_of_nonneg_left hL₁ (by positivity)
        _ = (L_max / c_n ^ 4) * M_h ^ 2 := by ring
        _ ≤ (L_max / c_n ^ 4) * M ^ 2 := mul_le_mul_of_nonneg_left hMhM (by positivity)
    have h2 : ((V₀ / c_n) * M_Dh +
          ((2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
            V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h)) * (C_geo * M) ≤
        (K_lip * C_geo) * M ^ 2 := by
      have hA : (V₀ / c_n) * M_Dh ≤ (V₀ / c_n) * M :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hMh_nn) (by positivity)
      have hB' : (2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
            V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h ≤
          (2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
            V₀ ^ 2 / (c_n * v₀ ^ 2)) * M :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hMDh_nn) (by positivity)
      have hsum : (V₀ / c_n) * M_Dh +
          (2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
            V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h ≤ K_lip * M := by dsimp only [K_lip]; linarith
      calc ((V₀ / c_n) * M_Dh +
            ((2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
              V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h)) * (C_geo * M)
          ≤ (K_lip * M) * (C_geo * M) :=
            mul_le_mul_of_nonneg_right hsum (mul_nonneg hCgeo_nn hM_nn)
        _ = (K_lip * C_geo) * M ^ 2 := by ring
    calc |sym2TensorXRayIntegral n h c₀.γ c₀.γ'|
        ≤ (M_h ^ 2 / c_n ^ 4) * radialLen n c₁.γ c₁.γ' +
          ((V₀ / c_n) * M_Dh +
            ((2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
              V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h)) * (C_geo * M) := hsu
      _ ≤ (L_max / c_n ^ 4) * M ^ 2 + (K_lip * C_geo) * M ^ 2 := add_le_add h1 h2
      _ = C_Q * M ^ 2 := by dsimp only [C_Q]; ring
  have hM_le : M ≤ C_stab * (C_Q * M ^ 2) := hlin_stab_shell (C_Q * M ^ 2) (by positivity) hB
  have hM0 : M = 0 := by
    by_contra hne
    have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hne)
    have hprod : C_stab * (C_Q * M ^ 2) = (C_stab * C_Q * M) * M := by ring
    rw [hprod] at hM_le
    nlinarith
  have hMh0 : M_h = 0 := by linarith
  intro z hz
  ext u w
  have h0 : ‖h z‖ ≤ 0 := (hh_bd z hz).trans_eq hMh0
  have hle : |h z u w| ≤ 0 := by
    have h1 : ‖h z u w‖ ≤ ‖h z‖ * ‖u‖ * ‖w‖ :=
      (ContinuousLinearMap.le_opNorm (h z u) w).trans
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm (h z) u) (norm_nonneg w))
    have h2 : ‖h z‖ * ‖u‖ * ‖w‖ ≤ 0 := by
      have h3 : ‖h z‖ * ‖u‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (norm_nonneg u)
      exact mul_nonpos_of_nonpos_of_nonneg h3 (norm_nonneg w)
    simpa [Real.norm_eq_abs] using h1.trans h2
  exact abs_nonpos_iff.1 hle

/-- **CROWN JEWEL 3B — Gauge-Free Outer-Shell Non-Conformal Diffeomorphism Pullback Rigidity:**
If a boundary-fixing `C¹` diffeomorphism `(ψ, Dψ)` on `Metric.closedBall 0 R` pulls an arbitrary
6-component SPD metric `g₁` into a solenoidal/boundary-normal gauge `pullbackMetric ψ Dψ g₁` equal
to `g₀ + h` on `outerShell3D r₀ R` satisfying the outer-shell contraction hypotheses, then `#1503`'s
`riemBdryDist_diffeo_invariant` + `outer_shell_nonconformal_contraction_rigidity_3D` yield
`pullbackMetric ψ Dψ g₁ z = conformalMetric n z` for every `z ∈ outerShell3D r₀ R`! -/
theorem outer_shell_nonconformal_diffeo_rigidity_3D
    {n : ℝ → ℝ} {r₀ R c_n L_n M_h M_Dh v₀ V₀ L_max C_geo C_stab : ℝ}
    {g₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {ψ ψ_inv : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Dψ Dψ_inv : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hr₀ : 0 < r₀) (hcn : 0 < c_n) (hv₀ : 0 < v₀) (hV₀ : 0 < V₀) (hLn : 0 ≤ L_n)
    (hMh_nn : 0 ≤ M_h) (hMDh_nn : 0 ≤ M_Dh) (hLmax_nn : 0 ≤ L_max) (hCgeo_nn : 0 ≤ C_geo)
    (hn_nn : ∀ r ∈ Icc 0 R, 0 ≤ n r)
    (hn_c : ContinuousOn n (Icc r₀ R)) (hn_lo : ∀ r ∈ Icc r₀ R, c_n ≤ n r)
    (hn_lip : ∀ r₁ ∈ Icc r₀ R, ∀ r₂ ∈ Icc r₀ R, |n r₁ - n r₂| ≤ L_n * |r₁ - r₂|)
    (hψ_d : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      HasFDerivWithinAt ψ (Dψ z) (Metric.closedBall 0 R) z)
    (hDψ_c : ContinuousOn Dψ (Metric.closedBall 0 R))
    (hψ_maps : MapsTo ψ (Metric.closedBall 0 R) (Metric.closedBall 0 R))
    (hψ_bdry : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, ψ z = z)
    (hψi_d : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      HasFDerivWithinAt ψ_inv (Dψ_inv z) (Metric.closedBall 0 R) z)
    (hDψi_c : ContinuousOn Dψ_inv (Metric.closedBall 0 R))
    (hψi_maps : MapsTo ψ_inv (Metric.closedBall 0 R) (Metric.closedBall 0 R))
    (hψi_bdry : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, ψ_inv z = z)
    (hψ_comp : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, ψ (ψ_inv z) = z)
    (hDψ_comp : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      (Dψ (ψ_inv z)).comp (Dψ_inv z) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
    (hdist_g₁ : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        riemBdryDist g₁ R x y = radialBdryDist n R x y)
    (hh_c : ContinuousOn (fun z => pullbackMetric ψ Dψ g₁ z - conformalMetric n z)
      (outerShell3D r₀ R))
    (hh_bd : ∀ z ∈ outerShell3D r₀ R,
      ‖pullbackMetric ψ Dψ g₁ z - conformalMetric n z‖ ≤ M_h)
    (hh_d : ∀ z ∈ outerShell3D r₀ R, ∀ u w : EuclideanSpace ℝ (Fin 3),
      HasFDerivWithinAt (fun p => (pullbackMetric ψ Dψ g₁ p - conformalMetric n p) u w)
        (Dh z u w) (outerShell3D r₀ R) z)
    (hDh_bd : ∀ z ∈ outerShell3D r₀ R, ∀ u w : EuclideanSpace ℝ (Fin 3),
      ‖Dh z u w‖ ≤ M_Dh * ‖u‖ * ‖w‖)
    (hpsd : ∀ z ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3),
      0 ≤ pullbackMetric ψ Dψ g₁ z w w)
    (hcurve_stab : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c₀ : AdmissibleRadialCurve R x y,
        radialLen n c₀.γ c₀.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, c₀.γ t ∈ outerShell3D r₀ R) →
        (∀ t ∈ Icc (0 : ℝ) 1, v₀ ≤ ‖c₀.γ' t‖ ∧ ‖c₀.γ' t‖ ≤ V₀) →
        ∃ c₁ : AdmissibleRadialCurve R x y,
          (∀ t ∈ Icc (0 : ℝ) 1, c₁.γ t ∈ outerShell3D r₀ R) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
            c₀.γ t + s • (c₁.γ t - c₀.γ t) ∈ outerShell3D r₀ R) ∧
          riemLen (pullbackMetric ψ Dψ g₁) c₁.γ c₁.γ' =
            riemBdryDist (pullbackMetric ψ Dψ g₁) R x y ∧
          radialLen n c₁.γ c₁.γ' ≤ L_max ∧
          (∀ t ∈ Icc (0 : ℝ) 1, v₀ ≤ ‖c₁.γ' t‖ ∧ ‖c₁.γ' t‖ ≤ V₀) ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            max ‖c₁.γ t - c₀.γ t‖ ‖c₁.γ' t - c₀.γ' t‖ ≤ C_geo * (M_h + M_Dh)))
    (hlin_stab_shell : ∀ B : ℝ, 0 ≤ B →
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ c₀ : AdmissibleRadialCurve R x y,
          radialLen n c₀.γ c₀.γ' = radialBdryDist n R x y →
          (∀ t ∈ Icc (0 : ℝ) 1, c₀.γ t ∈ outerShell3D r₀ R) →
          (∀ t ∈ Icc (0 : ℝ) 1, v₀ ≤ ‖c₀.γ' t‖ ∧ ‖c₀.γ' t‖ ≤ V₀) →
          |sym2TensorXRayIntegral n (fun z => pullbackMetric ψ Dψ g₁ z - conformalMetric n z)
            c₀.γ c₀.γ'| ≤ B) →
      M_h + M_Dh ≤ C_stab * B)
    (hsmall :
      C_stab *
        (L_max / c_n ^ 4 +
          (V₀ / c_n + 2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
            V₀ ^ 2 / (c_n * v₀ ^ 2)) * C_geo) * (M_h + M_Dh) < 1) :
    ∀ z ∈ outerShell3D r₀ R, pullbackMetric ψ Dψ g₁ z = conformalMetric n z := by
  let h := fun z => pullbackMetric ψ Dψ g₁ z - conformalMetric n z
  have hsum : (fun z => conformalMetric n z + h z) = pullbackMetric ψ Dψ g₁ := by
    funext z; dsimp only [h]; abel
  have h0 := outer_shell_nonconformal_contraction_rigidity_3D (h := h) hr₀ hcn hv₀ hV₀ hLn
    hMh_nn hMDh_nn hLmax_nn hCgeo_nn hn_nn hn_c hn_lo hn_lip hh_c hh_bd hh_d hDh_bd
    (fun z hz w => by
      have h1 : conformalMetric n z w w + h z w w = pullbackMetric ψ Dψ g₁ z w w := by
        simp only [h, sub_apply]; ring
      rw [h1]; exact hpsd z hz w)
    (fun x hx y hy c₀ hmin₀ hsh₀ hv₀_c => by
      rw [hsum]
      refine ⟨?_, hcurve_stab x hx y hy c₀ hmin₀ hsh₀ hv₀_c⟩
      rw [riemBdryDist_diffeo_invariant ψ ψ_inv Dψ Dψ_inv g₁
        (fun z hz => hψ_maps hz) (fun z hz => hψi_maps hz) hψ_d hψi_d hDψ_c hDψi_c hψ_comp
        (fun z hz v => by simpa using congrArg (fun L => L v) (hDψ_comp z hz))
        hψ_bdry hψi_bdry hx hy]
      exact hdist_g₁ x hx y hy)
    hlin_stab_shell hsmall
  intro z hz
  exact sub_eq_zero.1 (h0 z hz)

/-! ## Section 4: Concrete Non-Conformal 3D Anisotropic Witness around Curved `quadIndex 1 10` -/

/-- Explicit non-diagonal, non-conformal symmetric shear bilinear form
`ε * (u₀ w₁ + u₁ w₀)` on `ℝ³`. -/
noncomputable def anisoShearTensor3D (ε : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  ε • ((coordProj3 0).smulRight (coordProj3 1) + (coordProj3 1).smulRight (coordProj3 0))

@[simp]
theorem anisoShearTensor3D_apply (ε : ℝ) (u w : EuclideanSpace ℝ (Fin 3)) :
    anisoShearTensor3D ε u w = ε * (u 0 * w 1 + u 1 * w 0) := by
  simp only [anisoShearTensor3D, smul_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, coordProj3_apply, smul_eq_mul]

theorem anisoShearTensor3D_symm (ε : ℝ) (u w : EuclideanSpace ℝ (Fin 3)) :
    anisoShearTensor3D ε u w = anisoShearTensor3D ε w u := by
  simp only [anisoShearTensor3D_apply]; ring

/-- **Concrete Non-Conformal 3D Anisotropic Witness on the Curved `quadIndex 1 10` Ball `B_1`:**
Perturb the strongly curved Herglotz metric `g₀ = (1 + 10 ‖x‖²)² I` on `B_1` by the genuinely
non-conformal, non-diagonal anisotropic shear `ε (dx₀ ⊗ dx₁ + dx₁ ⊗ dx₀)` (`|ε| < 1 / 2`).
Then `g_ε = g₀ + anisoShearTensor3D ε` is uniformly symmetric positive-definite on `closedBall 0 1`,
and equal boundary distances to `g₀` on `S²_1 × S²_1` **unconditionally force `ε = 0`** via
`michel_nonconformal_boundary_tangential_determination_3D`. The constant shear is already visible
at the boundary, so this is an example of boundary determination, not of interior rigidity. -/
theorem quadIndex_anisoShear_boundary_rigidity_witness_3D {ε : ℝ} (hε : |ε| < 1 / 2)
    (hdist : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        riemBdryDist (fun z => conformalMetric (quadIndex 1 10) z + anisoShearTensor3D ε) 1 x y =
          radialBdryDist (quadIndex 1 10) 1 x y) :
    ε = 0 := by
  let g₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun z => conformalMetric (quadIndex 1 10) z + anisoShearTensor3D ε
  let g₂ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    conformalMetric (quadIndex 1 10)
  have hq_ge1 : ∀ r : ℝ, 1 ≤ quadIndex 1 10 r := fun r => by
    unfold quadIndex; nlinarith [sq_nonneg r]
  have hg₁_lo : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ v : EuclideanSpace ℝ (Fin 3), (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ g₁ z v v := by
    intro z _ v
    have hq : 1 ≤ quadIndex 1 10 ‖z‖ ^ 2 := by nlinarith [hq_ge1 ‖z‖]
    have hshear : |anisoShearTensor3D ε v v| ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
      rw [anisoShearTensor3D_apply]
      have h2 : |v 0 * v 1 + v 1 * v 0| ≤ v 0 ^ 2 + v 1 ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0 + v 1)]
      have hsum : v 0 ^ 2 + v 1 ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        linarith [sq_nonneg (v 2)]
      rw [abs_mul]
      exact mul_le_mul hε.le (h2.trans hsum) (abs_nonneg _) (by norm_num)
    have h1 : g₁ z v v = quadIndex 1 10 ‖z‖ ^ 2 * ‖v‖ ^ 2 + anisoShearTensor3D ε v v := by
      simp only [g₁, add_apply, conformalMetric_self]
    rw [h1]
    have h2 := (abs_le.1 hshear).1
    nlinarith [sq_nonneg ‖v‖]
  have hg₂_lo : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ v : EuclideanSpace ℝ (Fin 3), (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ g₂ z v v := by
    intro z _ v
    have hq : 1 ≤ quadIndex 1 10 ‖z‖ ^ 2 := by nlinarith [hq_ge1 ‖z‖]
    simp only [g₂, conformalMetric_self]
    nlinarith [sq_nonneg ‖v‖]
  have hg₂_c : Continuous g₂ := by
    have hsc : Continuous (fun z : EuclideanSpace ℝ (Fin 3) => quadIndex 1 10 ‖z‖ ^ 2) :=
      ((continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).pow 2)
    have heq : g₂ = fun z => (quadIndex 1 10 ‖z‖ ^ 2) • innerSL ℝ := by
      funext z; ext u w
      simp only [g₂, conformalMetric_apply, smul_apply, smul_eq_mul]
      rfl
    rw [heq]; exact hsc.smul continuous_const
  have hg₁_c : Continuous g₁ := by
    have hG : IsTopologicalAddGroup (EuclideanSpace ℝ (Fin 3) →L[ℝ]
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := ContinuousLinearMap.isTopologicalAddGroup
    exact hG.toContinuousAdd.continuous_add.comp (hg₂_c.prodMk continuous_const)
  let xN : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hxN : ‖xN‖ = 1 := by simp [xN]
  have htan := michel_nonconformal_boundary_tangential_determination_3D (R := 1) (c₀ := 1 / 2)
    (g₁ := g₁) (g₂ := g₂) (x := xN) one_pos (by norm_num) hxN
    (fun z _ a b => by
      simp only [g₁, add_apply, conformalMetric_apply, real_inner_comm, anisoShearTensor3D_symm])
    (fun z _ a b => by simp only [g₂, conformalMetric_apply, real_inner_comm])
    hg₁_lo hg₂_lo hg₁_c.continuousOn hg₂_c.continuousOn
    ⟨1, one_pos, fun y hy _ => by
      have hxN_sp : xN ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hxN
      rw [hdist xN hxN_sp y hy,
        ← riemBdryDist_conformalMetric (fun r _ => (zero_le_one.trans (hq_ge1 r)))]⟩
  have h01 := htan (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
    (by simp [xN, EuclideanSpace.inner_single_left])
    (by simp [xN, EuclideanSpace.inner_single_left])
  simp only [g₁, g₂, add_apply, anisoShearTensor3D_apply, PiLp.single_apply, Fin.reduceEq,
    ↓reduceIte, mul_one, mul_zero, add_zero] at h01
  linarith

end

end MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
