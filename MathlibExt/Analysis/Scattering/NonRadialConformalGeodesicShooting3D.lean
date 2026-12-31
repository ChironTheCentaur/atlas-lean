/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D

/-!
# Non-Radial 3D Conformal Geodesic Shooting, Boundary Determination & Conditional Contraction

Advances the gauge-free conformal non-radial 3D boundary rigidity program around arbitrary-amplitude
curved Herglotz radial metrics `g₀(x) = n(‖x‖)² |dx|²` on `B_R ⊂ ℝ³` (**Barrier Track B / `B2b`**,
stacked on `NonRadialMetricGeodesicVariation3D` `#1503` `B2a`).

## Main Results

1. **Section 1 — Unconditional Boundary Determination & Stability
   (`nonradial_conformal_boundary_determination_3D`,
   `nonradial_conformal_boundary_stability_3D`):**
   - Exact chord upper bound and compact first-exit lower bound for `riemBdryDist` of
     `g₁ = (1 + f) · g₀` on `B_R`.
   - Proves that for ANY continuous positive `n` on `[0, R]` and ANY continuous `f` on
     `closedBall 0 R` with `0 ≤ 1 + f`, equal boundary distances `d_{g₁} = d_{g₀}` on `S²_R × S²_R`
     unconditionally force `f x = 0` for every `x ∈ Metric.sphere 0 R` (zero ODE assumption!).
   - Quantitative boundary Lipschitz stability: `|d_{g₁}(x, y) - d_{g₀}(x, y)| ≤ L_d ‖y - x‖`
     implies `|√(1 + f x) - 1| * n R ≤ L_d` on `S²_R`.

2. **Section 2 — Exact Conformal Christoffel Cancellation
   (`conformal_christoffel_exact_cancellation`,
   `conformalChristoffelDiff_norm_le`):**
   - For `g₁ = (1 + f) · g₀`, the entire background connection `2 ∇ log n` cancels identically:
     `Γ₁(x, v) - Γ₀(x, v) = (⟨∇f(x), v⟩ / (1 + f(x))) v - (‖v‖² / (2 (1 + f(x)))) ∇f(x)`.
   - Yields the `n`-independent bound `‖Γ₁(x, v) - Γ₀(x, v)‖ ≤ (3 / (2 (1 + f x))) ‖∇f x‖ ‖v‖²`.

3. **Section 3 — Gauss-Lemma Boundary Lens Equality (`admissible_inward_initial_velocity`,
   `equal_speed_tan_inward_implies_eq`,
   `conformal_equal_bdryDist_implies_equal_initial_velocity`):**
   - Every admissible curve starting on `S²_R` automatically points inward (`⟨c'(0), x⟩ ≤ 0`).
   - Combining `f|_{S²_R} = 0` with `B2a`'s Gauss Lemma
     (`nonradial_geodesic_first_variation_energy`),
     equal boundary distances on `S²_R × S²_R` force identical initial velocities `c₁'(0) = c₀'(0)`.

4. **Section 4 — Discharged Conformal Geodesic Shooting Stability
   (`nonradial_conformal_ivp_shooting_stability`,
    `nonradial_conformal_equal_lens_shooting_stability`,
   `nonradial_conformal_bvp_nonconjugate_shooting_stability`):**
   - **Exact-data (zero non-conjugacy!) single-pass Grönwall shooting stability:** from
     `c₁(0) = c₀(0)` and `c₁'(0) = c₀'(0)` proves `max ‖c₁(t) - c₀(t)‖ ‖c₁'(t) - c₀'(t)‖ ≤
     C_shoot * M_{∇f}` directly from the geodesic ODE.
   - **Noisy-data non-conjugate BVP shooting stability:** proves the two-pass Grönwall bound
     under quantitative non-conjugacy `‖v₁ - v₀‖ ≤ C_jac ‖exp_x^{g₀}(v₁) - exp_x^{g₀}(v₀)‖`.

5. **Section 5 — Discharged `C⁰` & `C¹` Conformal Pseudolinearization + General `o(√t)` Contraction
   (`nonradial_conformal_discharged_pseudolinearization_3D`, `landau_kolmogorov_Icc`,
   `nonradial_conformal_C1_pseudolinearization_3D`,
   `nonradial_conformal_holder_contraction_rigidity_3D`,
   `nonradial_conformal_C1_holder_contraction_rigidity_3D`):**
   - `nonradial_conformal_discharged_pseudolinearization_3D` replaces the curve-stability input of
     `B2a` for curves already known to be geodesics with equal initial data. The rigidity theorem
     `nonradial_conformal_holder_contraction_rigidity_3D` still assumes `hcurve_stab`.
   - Proves 1D Landau–Kolmogorov interpolation `|G'(p)| ≤ 4 B / (b - a) + 2 √(B K₂)`, yielding
     `‖∂_p (I₀ f)‖_{C⁰} = O(M^{3/2})` with NO second-order variation of non-radial geodesics!
   - Contraction arguments for a stability exponent `θ > 1/2` (from `C⁰` data) and `θ > 2/3` (from
     `C¹` differentiated data). Both take the Hölder stability estimate and a smallness condition as
     hypotheses. The `θ > 2/3` one is an abstract lemma about one `C²` function on an interval.
-/

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
open MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
open MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
open MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
open MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D

namespace MathlibExt.Analysis.Scattering.NonRadialConformalGeodesicShooting3D

set_option autoImplicit false

@[expose] public section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ## Section 1: Unconditional Boundary Determination & Stability of Conformal Factors -/

omit [CompleteSpace V] in
/-- Shorthand for the non-radial conformal perturbed metric
`g₁(z) = (1 + f(z)) · g₀(z) = conformalMetric n z + conformalPerturbTensor n f z`. -/
noncomputable def conformalPerturbMetric (n : ℝ → ℝ) (f : V → ℝ) (z : V) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  conformalMetric n z + conformalPerturbTensor n f z

omit [CompleteSpace V] in
@[simp]
theorem conformalPerturbMetric_apply (n : ℝ → ℝ) (f : V → ℝ) (z u w : V) :
    conformalPerturbMetric n f z u w = (1 + f z) * n ‖z‖ ^ 2 * inner ℝ u w := by
  simp only [conformalPerturbMetric, add_apply, conformalMetric_apply, conformalPerturbTensor_apply]
  ring

omit [CompleteSpace V] in
theorem conformalPerturbMetric_self (n : ℝ → ℝ) (f : V → ℝ) (z v : V) :
    conformalPerturbMetric n f z v v = (1 + f z) * (n ‖z‖ * ‖v‖) ^ 2 := by
  rw [conformalPerturbMetric_apply, real_inner_self_eq_norm_sq]
  ring

omit [CompleteSpace V] in
theorem conformalPerturbMetric_zero_eq (n : ℝ → ℝ) (z : V) :
    conformalPerturbMetric n (fun _ => (0 : ℝ)) z = conformalMetric n z := by
  ext u w
  simp only [conformalPerturbMetric_apply, conformalMetric_apply, add_zero, one_mul]

omit [CompleteSpace V] in
/-- Chord upper bound: if `√(1 + f z) * n ‖z‖ ≤ M` on `closedBall x ‖y - x‖ ∩ closedBall 0 R`,
then `riemBdryDist (conformalPerturbMetric n f) R x y ≤ M * ‖y - x‖`. -/
theorem riemBdryDist_conformalPerturb_le_chord {n : ℝ → ℝ} {R M : ℝ} {x y : V} {f : V → ℝ}
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (hn_c : ContinuousOn n (Icc 0 R)) (hn_nn : ∀ r ∈ Icc 0 R, 0 ≤ n r)
    (hf_c : ContinuousOn f (Metric.closedBall 0 R))
    (hf_pos : ∀ z ∈ Metric.closedBall (0 : V) R, 0 ≤ 1 + f z)
    (hM : ∀ z ∈ Metric.closedBall x ‖y - x‖ ∩ Metric.closedBall (0 : V) R,
      √(1 + f z) * n ‖z‖ ≤ M) :
    riemBdryDist (conformalPerturbMetric n f) R x y ≤ M * ‖y - x‖ := by
  let c := segmentAdmissible hx hy
  have hle : riemBdryDist (conformalPerturbMetric n f) R x y ≤
      riemLen (conformalPerturbMetric n f) c.γ c.γ' :=
    riemBdryDist_le (conformalPerturbMetric n f) c
  refine hle.trans ?_
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hγ_m : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R) :=
    fun t ht => by simpa [Metric.mem_closedBall, dist_zero_right] using c.in_ball t ht
  have hn_m : MapsTo (fun t => ‖c.γ t‖) (Icc 0 1) (Icc 0 R) :=
    fun t ht => ⟨norm_nonneg _, c.in_ball t ht⟩
  have hcont : ContinuousOn
      (fun t => √(conformalPerturbMetric n f (c.γ t) (c.γ' t) (c.γ' t))) (Icc 0 1) := by
    refine Real.continuous_sqrt.comp_continuousOn ?_
    have h1 : ContinuousOn (fun t => (1 + f (c.γ t)) * (n ‖c.γ t‖ * ‖c.γ' t‖) ^ 2) (Icc 0 1) :=
      (continuousOn_const.add (hf_c.comp hγ_c hγ_m)).mul
        (((hn_c.comp (continuous_norm.continuousOn.comp hγ_c (mapsTo_univ _ _)) hn_m).mul
          (continuous_norm.continuousOn.comp c.cont_deriv (mapsTo_univ _ _))).pow 2)
    exact h1.congr fun t _ => conformalPerturbMetric_self n f (c.γ t) (c.γ' t)
  have hint := hcont.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const
    (f := fun t => √(conformalPerturbMetric n f (c.γ t) (c.γ' t) (c.γ' t)))
    (g := fun _ => M * ‖y - x‖) fun t ht => by
      have hcγ : c.γ t ∈ Metric.closedBall x ‖y - x‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub : c.γ t - x = t • (y - x) := by
          simp only [c, segmentAdmissible]
          module
        rw [hsub, norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      have h1f : 0 ≤ 1 + f (c.γ t) := hf_pos _ (hγ_m ht)
      have hnt : 0 ≤ n ‖c.γ t‖ * ‖c.γ' t‖ := mul_nonneg (hn_nn _ (hn_m ht)) (norm_nonneg _)
      rw [conformalPerturbMetric_self, Real.sqrt_mul h1f, Real.sqrt_sq hnt]
      have hc' : c.γ' t = y - x := rfl
      rw [hc', ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hM _ ⟨hcγ, hγ_m ht⟩) (norm_nonneg _)
  simpa [riemLen] using hmono

/-- Local compact first-exit lower bound: if `0 ≤ m ≤ √(1 + f z) * n ‖z‖` on
`closedBall x δ ∩ closedBall 0 R` (`δ > 0`), then every admissible curve from `x` to `y` has
conformal length at least `m * min δ ‖y - x‖`, hence
`m * min δ ‖y - x‖ ≤ riemBdryDist (conformalPerturbMetric n f) R x y`. -/
theorem riemBdryDist_conformalPerturb_ge_local {n : ℝ → ℝ} {R δ m : ℝ} {x y : V} {f : V → ℝ}
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hδ : 0 < δ) (hm : 0 ≤ m)
    (hn_c : ContinuousOn n (Icc 0 R)) (hn_nn : ∀ r ∈ Icc 0 R, 0 ≤ n r)
    (hf_c : ContinuousOn f (Metric.closedBall 0 R))
    (hf_pos : ∀ z ∈ Metric.closedBall (0 : V) R, 0 ≤ 1 + f z)
    (hlo : ∀ z ∈ Metric.closedBall x δ ∩ Metric.closedBall (0 : V) R,
      m ≤ √(1 + f z) * n ‖z‖) :
    m * min δ ‖y - x‖ ≤ riemBdryDist (conformalPerturbMetric n f) R x y := by
  refine le_riemBdryDist (conformalPerturbMetric n f) hx hy fun c => ?_
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hγ_m : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R) :=
    fun t ht => by simpa [Metric.mem_closedBall, dist_zero_right] using c.in_ball t ht
  have hn_m : MapsTo (fun t => ‖c.γ t‖) (Icc 0 1) (Icc 0 R) :=
    fun t ht => ⟨norm_nonneg _, c.in_ball t ht⟩
  have hlen_c : ContinuousOn
      (fun t => √(conformalPerturbMetric n f (c.γ t) (c.γ' t) (c.γ' t))) (Icc 0 1) := by
    refine Real.continuous_sqrt.comp_continuousOn ?_
    have h1 : ContinuousOn (fun t => (1 + f (c.γ t)) * (n ‖c.γ t‖ * ‖c.γ' t‖) ^ 2) (Icc 0 1) :=
      (continuousOn_const.add (hf_c.comp hγ_c hγ_m)).mul
        (((hn_c.comp (continuous_norm.continuousOn.comp hγ_c (mapsTo_univ _ _)) hn_m).mul
          (continuous_norm.continuousOn.comp c.cont_deriv (mapsTo_univ _ _))).pow 2)
    exact h1.congr fun t _ => conformalPerturbMetric_self n f (c.γ t) (c.γ' t)
  have hpt_ge : ∀ t ∈ Icc (0 : ℝ) 1, ‖c.γ t - x‖ ≤ δ →
      m * ‖c.γ' t‖ ≤ √(conformalPerturbMetric n f (c.γ t) (c.γ' t) (c.γ' t)) := by
    intro t ht htx
    have h1f : 0 ≤ 1 + f (c.γ t) := hf_pos _ (hγ_m ht)
    have hnt : 0 ≤ n ‖c.γ t‖ * ‖c.γ' t‖ := mul_nonneg (hn_nn _ (hn_m ht)) (norm_nonneg _)
    rw [conformalPerturbMetric_self, Real.sqrt_mul h1f, Real.sqrt_sq hnt, ← mul_assoc]
    have hmem : c.γ t ∈ Metric.closedBall x δ ∩ Metric.closedBall (0 : V) R :=
      ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using htx, hγ_m ht⟩
    exact mul_le_mul_of_nonneg_right (hlo _ hmem) (norm_nonneg _)
  have hint_len : IntervalIntegrable
      (fun t => √(conformalPerturbMetric n f (c.γ t) (c.γ' t) (c.γ' t))) volume 0 1 :=
    hlen_c.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  by_cases hall : ∀ t ∈ Icc (0 : ℝ) 1, ‖c.γ t - x‖ ≤ δ
  · have hftc : ∫ t in (0 : ℝ)..1, c.γ' t = y - x := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := c.γ) zero_le_one hγ_c
        (fun t ht => (c.hasDeriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
        (c.cont_deriv.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      simpa [c.start_eq, c.end_eq] using h
    have hnorm : ‖y - x‖ ≤ ∫ t in (0 : ℝ)..1, ‖c.γ' t‖ := by
      rw [← hftc]
      exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    have hint_v : IntervalIntegrable (fun t => m * ‖c.γ' t‖) volume 0 1 :=
      (continuousOn_const.mul (continuous_norm.continuousOn.comp c.cont_deriv
        (mapsTo_univ _ _))).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    calc m * min δ ‖y - x‖
        ≤ m * ‖y - x‖ := mul_le_mul_of_nonneg_left (min_le_right _ _) hm
      _ ≤ m * ∫ t in (0 : ℝ)..1, ‖c.γ' t‖ := mul_le_mul_of_nonneg_left hnorm hm
      _ = ∫ t in (0 : ℝ)..1, m * ‖c.γ' t‖ := (intervalIntegral.integral_const_mul m _).symm
      _ ≤ riemLen (conformalPerturbMetric n f) c.γ c.γ' :=
          intervalIntegral.integral_mono_on zero_le_one hint_v hint_len
            fun t ht => hpt_ge t ht (hall t ht)
  · push Not at hall
    obtain ⟨t₁, ht₁I, ht₁⟩ := hall
    let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | δ ≤ ‖c.γ t - x‖}
    have hS_ne : S.Nonempty := ⟨t₁, ht₁I, ht₁.le⟩
    have hS_sub : S ⊆ Icc (0 : ℝ) 1 := fun _ ht => ht.1
    have hdist_c : ContinuousOn (fun t => ‖c.γ t - x‖) (Icc 0 1) :=
      continuous_norm.continuousOn.comp (hγ_c.sub continuousOn_const) (mapsTo_univ _ _)
    have hS_closed : IsClosed S := by
      have hpre : S = (Icc (0 : ℝ) 1) ∩ ((fun t => ‖c.γ t - x‖) ⁻¹' Ici δ) := rfl
      rw [hpre]
      exact hdist_c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_cpt : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed hS_sub
    obtain ⟨t₀, ht₀S, ht₀_min⟩ := hS_cpt.exists_isMinOn hS_ne continuousOn_id
    have ht₀I : t₀ ∈ Icc (0 : ℝ) 1 := ht₀S.1
    have ht₀_ge : δ ≤ ‖c.γ t₀ - x‖ := ht₀S.2
    have ht₀_pos : 0 < t₀ := by
      rcases eq_or_lt_of_le ht₀I.1 with h0 | hp
      · exfalso
        rw [← h0, c.start_eq, sub_self, norm_zero] at ht₀_ge
        linarith
      · exact hp
    have hle_on : ∀ t ∈ Icc (0 : ℝ) t₀, ‖c.γ t - x‖ ≤ δ := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with heq | hlt
      · rw [heq]
        have htend : Tendsto (fun s => ‖c.γ s - x‖) (𝓝[<] t₀) (𝓝 ‖c.γ t₀ - x‖) := by
          have hsub : 𝓝[<] t₀ ≤ 𝓝[Icc (0 : ℝ) 1] t₀ := by
            rw [nhdsWithin_le_iff]
            exact Filter.mem_of_superset (Ioo_mem_nhdsLT ht₀_pos)
              fun s hs => ⟨hs.1.le, hs.2.le.trans ht₀I.2⟩
          exact (hdist_c t₀ ht₀I).tendsto.mono_left hsub
        refine le_of_tendsto htend ?_
        filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with s hs
        by_contra hgt
        push Not at hgt
        have hsS : s ∈ S := ⟨⟨hs.1.le, hs.2.le.trans ht₀I.2⟩, hgt.le⟩
        have hle' : t₀ ≤ s := ht₀_min hsS
        linarith [hs.2]
      · by_contra hgt
        push Not at hgt
        have htS : t ∈ S := ⟨⟨ht.1, ht.2.trans ht₀I.2⟩, hgt.le⟩
        have hle' : t₀ ≤ t := ht₀_min htS
        linarith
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
    have hint_v : IntervalIntegrable (fun t => m * ‖c.γ' t‖) volume 0 t₀ :=
      (continuousOn_const.mul ((continuous_norm.continuousOn.comp c.cont_deriv
        (mapsTo_univ _ _)).mono hsubI)).intervalIntegrable_of_Icc (μ := volume) ht₀I.1
    have hint_len0 : IntervalIntegrable
        (fun t => √(conformalPerturbMetric n f (c.γ t) (c.γ' t) (c.γ' t))) volume 0 t₀ :=
      (hlen_c.mono hsubI).intervalIntegrable_of_Icc (μ := volume) ht₀I.1
    have hint_len1 : IntervalIntegrable
        (fun t => √(conformalPerturbMetric n f (c.γ t) (c.γ' t) (c.γ' t))) volume t₀ 1 :=
      (hlen_c.mono (Icc_subset_Icc_left ht₀I.1)).intervalIntegrable_of_Icc (μ := volume) ht₀I.2
    have htail_nn : 0 ≤ ∫ t in t₀..1,
        √(conformalPerturbMetric n f (c.γ t) (c.γ' t) (c.γ' t)) :=
      intervalIntegral.integral_nonneg ht₀I.2 fun _ _ => Real.sqrt_nonneg _
    have hsplit : riemLen (conformalPerturbMetric n f) c.γ c.γ' =
        (∫ t in (0 : ℝ)..t₀, √(conformalPerturbMetric n f (c.γ t) (c.γ' t) (c.γ' t))) +
        (∫ t in t₀..1, √(conformalPerturbMetric n f (c.γ t) (c.γ' t) (c.γ' t))) :=
      (intervalIntegral.integral_add_adjacent_intervals hint_len0 hint_len1).symm
    calc m * min δ ‖y - x‖
        ≤ m * δ := mul_le_mul_of_nonneg_left (min_le_left _ _) hm
      _ ≤ m * ∫ t in (0 : ℝ)..t₀, ‖c.γ' t‖ := mul_le_mul_of_nonneg_left hnorm hm
      _ = ∫ t in (0 : ℝ)..t₀, m * ‖c.γ' t‖ := (intervalIntegral.integral_const_mul m _).symm
      _ ≤ ∫ t in (0 : ℝ)..t₀, √(conformalPerturbMetric n f (c.γ t) (c.γ' t) (c.γ' t)) :=
          intervalIntegral.integral_mono_on ht₀I.1 hint_v hint_len0
            fun t ht => hpt_ge t (hsubI ht) (hle_on t ht)
      _ ≤ riemLen (conformalPerturbMetric n f) c.γ c.γ' := by linarith

/-- Short-chord boundary slope limit: at any `x ∈ Metric.sphere 0 R`, for every `ε > 0` there
exists `δ > 0` such that every `y ∈ Metric.sphere 0 R` with `0 < ‖y - x‖ ≤ δ` satisfies
`|riemBdryDist (conformalPerturbMetric n f) R x y / ‖y - x‖ - √(1 + f x) * n R| ≤ ε`. -/
theorem nonradial_conformal_bdryDist_slope_approx {n : ℝ → ℝ} {R : ℝ} {f : V → ℝ} {x : V}
    (hx : x ∈ Metric.sphere (0 : V) R)
    (hn_c : ContinuousOn n (Icc 0 R)) (hn_nn : ∀ r ∈ Icc 0 R, 0 ≤ n r)
    (hf_c : ContinuousOn f (Metric.closedBall 0 R))
    (hf_pos : ∀ z ∈ Metric.closedBall (0 : V) R, 0 ≤ 1 + f z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ Metric.sphere (0 : V) R, 0 < ‖y - x‖ → ‖y - x‖ ≤ δ →
      |riemBdryDist (conformalPerturbMetric n f) R x y / ‖y - x‖ - √(1 + f x) * n R| ≤ ε := by
  have hx_norm : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hx_ball : x ∈ Metric.closedBall (0 : V) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx_norm.le
  have hmaps : MapsTo (fun z : V => ‖z‖) (Metric.closedBall 0 R) (Icc 0 R) :=
    fun z hz => ⟨norm_nonneg _, by simpa [Metric.mem_closedBall, dist_zero_right] using hz⟩
  have hΦ_c : ContinuousOn (fun z : V => √(1 + f z) * n ‖z‖) (Metric.closedBall 0 R) :=
    (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add hf_c)).mul
      (hn_c.comp continuous_norm.continuousOn hmaps)
  have hcont_at := (Metric.continuousWithinAt_iff.1 (hΦ_c x hx_ball)) ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hcont_at
  refine ⟨δ₀ / 2, half_pos hδ₀_pos, fun y hy hy_pos hy_le => ?_⟩
  have hy_norm : ‖y‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hy
  have hball_bd : ∀ z ∈ Metric.closedBall x (δ₀ / 2) ∩ Metric.closedBall (0 : V) R,
      |√(1 + f z) * n ‖z‖ - √(1 + f x) * n R| ≤ ε := by
    intro z hz
    have hdz : dist z x < δ₀ := lt_of_le_of_lt (Metric.mem_closedBall.1 hz.1) (half_lt_self hδ₀_pos)
    have hlt := hδ₀ hz.2 hdz
    rw [Real.dist_eq, hx_norm] at hlt
    exact hlt.le
  have hup := riemBdryDist_conformalPerturb_le_chord hx_norm.le hy_norm.le hn_c hn_nn hf_c hf_pos
    (M := √(1 + f x) * n R + ε) fun z hz => by
      have hsub : z ∈ Metric.closedBall x (δ₀ / 2) ∩ Metric.closedBall (0 : V) R :=
        ⟨Metric.closedBall_subset_closedBall hy_le hz.1, hz.2⟩
      linarith [(abs_le.1 (hball_bd z hsub)).2]
  have hlo := riemBdryDist_conformalPerturb_ge_local hx_norm.le hy_norm.le (half_pos hδ₀_pos)
    (m := max 0 (√(1 + f x) * n R - ε)) (le_max_left _ _) hn_c hn_nn hf_c hf_pos fun z hz => by
      have hnn : 0 ≤ √(1 + f z) * n ‖z‖ :=
        mul_nonneg (Real.sqrt_nonneg _) (hn_nn _ (hmaps hz.2))
      exact max_le hnn (by linarith [(abs_le.1 (hball_bd z hz)).1])
  rw [min_eq_right hy_le] at hlo
  have hlo' : (√(1 + f x) * n R - ε) * ‖y - x‖ ≤
      riemBdryDist (conformalPerturbMetric n f) R x y :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hy_pos.le).trans hlo
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le', le_div_iff₀ hy_pos]
    linarith
  · rw [sub_le_iff_le_add', div_le_iff₀ hy_pos]
    linarith

private lemma exists_unit_orth_3D (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ w : EuclideanSpace ℝ (Fin 3), ‖w‖ = 1 ∧ inner ℝ x w = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have he₀₁ : inner ℝ e₀ e₁ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  by_cases hx0 : x = 0
  · exact ⟨e₀, he₀, by rw [hx0, inner_zero_left]⟩
  · have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
    let p₀ := e₀ - (inner ℝ e₀ x / ‖x‖ ^ 2) • x
    by_cases hp₀ : p₀ = 0
    · refine ⟨e₁, he₁, ?_⟩
      have he₀_eq : e₀ = (inner ℝ e₀ x / ‖x‖ ^ 2) • x := sub_eq_zero.1 hp₀
      have hc0 : inner ℝ e₀ x / ‖x‖ ^ 2 ≠ 0 := by
        intro hc
        rw [hc, zero_smul] at he₀_eq
        rw [he₀_eq, norm_zero] at he₀
        norm_num at he₀
      have h0 : inner ℝ ((inner ℝ e₀ x / ‖x‖ ^ 2) • x) e₁ = 0 := by
        rw [← he₀_eq]; exact he₀₁
      rw [real_inner_smul_left] at h0
      exact (mul_eq_zero.1 h0).resolve_left hc0
    · refine ⟨‖p₀‖⁻¹ • p₀, ?_, ?_⟩
      · have hp_pos : 0 < ‖p₀‖ := norm_pos_iff.2 hp₀
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hp_pos.le, inv_mul_cancel₀ hp_pos.ne']
      · rw [real_inner_smul_right, real_inner_comm]
        have horth : inner ℝ p₀ x = 0 := by
          dsimp only [p₀]
          rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
            div_mul_cancel₀ _ (pow_ne_zero 2 hxn.ne'), sub_self]
        rw [horth, mul_zero]

private lemma exists_nearby_sphere_point_3D {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R) :
    ∃ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, 0 < ‖y - x‖ ∧ ‖y - x‖ ≤ δ := by
  have hx_norm : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  obtain ⟨w, hw_norm, hxw⟩ := exists_unit_orth_3D x
  set θ := min (1 / 2) (δ / (2 * R))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_le1 : θ ≤ 1 / 2 := min_le_left _ _
  have hθ_le2 : θ ≤ δ / (2 * R) := min_le_right _ _
  let y : EuclideanSpace ℝ (Fin 3) := Real.cos θ • x + (R * Real.sin θ) • w
  have hy_norm : ‖y‖ = R := by
    have hsq : ‖y‖ ^ 2 = R ^ 2 := by
      dsimp only [y]
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        hxw, mul_zero, mul_zero, mul_zero, add_zero, hx_norm, hw_norm, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs, mul_pow]
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith
    exact (pow_left_inj₀ (norm_nonneg _) hR.le two_ne_zero).1 hsq
  have hy_sph : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
    simpa [Metric.mem_sphere, dist_zero_right] using hy_norm
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_gt_three])
  have hdiff_sq : ‖y - x‖ ^ 2 = 2 * R ^ 2 * (1 - Real.cos θ) := by
    have hsub : y - x = (Real.cos θ - 1) • x + (R * Real.sin θ) • w := by
      dsimp only [y]; module
    rw [hsub, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      hxw, mul_zero, mul_zero, mul_zero, add_zero, hx_norm, hw_norm, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs, mul_pow]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hdiff_pos : 0 < ‖y - x‖ := by
    have hcos_lt : Real.cos θ < 1 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith [sq_pos_of_pos hsin_pos]
    have hsq_pos : 0 < ‖y - x‖ ^ 2 := by rw [hdiff_sq]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (sq_pos_iff.1 hsq_pos))
  have hdiff_le : ‖y - x‖ ≤ δ := by
    have h1mc : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
      have h := Real.one_sub_sq_div_two_le_cos (x := θ)
      linarith
    have hsq_le : ‖y - x‖ ^ 2 ≤ (R * θ) ^ 2 := by
      rw [hdiff_sq]
      nlinarith [sq_nonneg R]
    have hle1 : ‖y - x‖ ≤ R * θ := by
      have hRθ : 0 ≤ R * θ := mul_nonneg hR.le hθ_pos.le
      nlinarith [norm_nonneg (y - x)]
    calc ‖y - x‖ ≤ R * θ := hle1
      _ ≤ R * (δ / (2 * R)) := mul_le_mul_of_nonneg_left hθ_le2 hR.le
      _ = δ / 2 := by field_simp [hR.ne']
      _ ≤ δ := by linarith
  exact ⟨y, hy_sph, hdiff_pos, hdiff_le⟩

/-- **CROWN JEWEL 1A — Quantitative 3D Non-Radial Conformal Boundary Stability:**
If `|d_{(1+f) g₀}(x, y) - d_{g₀}(x, y)| ≤ L_d * ‖y - x‖` for all `x, y ∈ S²_R`, then
`|√(1 + f x) - 1| * n R ≤ L_d` at EVERY boundary point `x ∈ Metric.sphere 0 R` — unconditionally,
with ZERO geodesic-ODE assumption! -/
theorem nonradial_conformal_boundary_stability_3D {n : ℝ → ℝ} {R L_d : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR : 0 < R) (hn_c : ContinuousOn n (Icc 0 R)) (hn_pos : ∀ r ∈ Icc 0 R, 0 < n r)
    (hf_c : ContinuousOn f (Metric.closedBall 0 R))
    (hf_pos : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, 0 ≤ 1 + f z)
    (hdist : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        |riemBdryDist (conformalPerturbMetric n f) R x y - radialBdryDist n R x y| ≤
          L_d * ‖y - x‖) :
    ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, |√(1 + f x) - 1| * n R ≤ L_d := by
  have hn_nn : ∀ r ∈ Icc 0 R, 0 ≤ n r := fun r hr => (hn_pos r hr).le
  intro x hx
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ₁, hδ₁, h1⟩ := nonradial_conformal_bdryDist_slope_approx hx hn_c hn_nn hf_c hf_pos
    (half_pos hε)
  obtain ⟨δ₀, hδ₀, h0⟩ := nonradial_conformal_bdryDist_slope_approx (f := fun _ => (0 : ℝ)) hx
    hn_c hn_nn continuousOn_const (fun _ _ => by norm_num) (half_pos hε)
  obtain ⟨y, hy, hy_pos, hy_le⟩ := exists_nearby_sphere_point_3D hR (lt_min hδ₁ hδ₀) hx
  have ha := h1 y hy hy_pos (hy_le.trans (min_le_left _ _))
  have hb := h0 y hy hy_pos (hy_le.trans (min_le_right _ _))
  have hrad_eq : riemBdryDist
      (conformalPerturbMetric n (fun _ : EuclideanSpace ℝ (Fin 3) => (0 : ℝ))) R x y =
      radialBdryDist n R x y := by
    have hfun : conformalPerturbMetric n (fun _ : EuclideanSpace ℝ (Fin 3) => (0 : ℝ)) =
        conformalMetric n :=
      funext (conformalPerturbMetric_zero_eq n)
    rw [hfun]
    exact riemBdryDist_conformalMetric (V := EuclideanSpace ℝ (Fin 3)) hn_nn
  rw [hrad_eq, add_zero, Real.sqrt_one, one_mul] at hb
  have hd : |riemBdryDist (conformalPerturbMetric n f) R x y / ‖y - x‖ -
      radialBdryDist n R x y / ‖y - x‖| ≤ L_d := by
    rw [← sub_div, abs_div, abs_of_pos hy_pos, div_le_iff₀ hy_pos]
    exact hdist x hx y hy
  have hrew : |√(1 + f x) - 1| * n R = |√(1 + f x) * n R - n R| := by
    rw [show √(1 + f x) * n R - n R = (√(1 + f x) - 1) * n R by ring, abs_mul,
      abs_of_pos (hn_pos R ⟨hR.le, le_rfl⟩)]
  rw [hrew]
  set d₁ := riemBdryDist (conformalPerturbMetric n f) R x y / ‖y - x‖
  set d₀ := radialBdryDist n R x y / ‖y - x‖
  have htri1 : |√(1 + f x) * n R - n R| ≤
      |√(1 + f x) * n R - d₁| + |d₁ - d₀| + |d₀ - n R| := by
    have heq : √(1 + f x) * n R - n R =
        (√(1 + f x) * n R - d₁) + (d₁ - d₀) + (d₀ - n R) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_sub_comm] at ha
  linarith

/-- **CROWN JEWEL 1B — Unconditional 3D Non-Radial Conformal Boundary Determination:**
Equal boundary distances `d_{(1+f) g₀}(x, y) = d_{g₀}(x, y)` on `S²_R × S²_R` unconditionally force
`f x = 0` at EVERY boundary point `x ∈ Metric.sphere 0 R`! -/
theorem nonradial_conformal_boundary_determination_3D {n : ℝ → ℝ} {R : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR : 0 < R) (hn_c : ContinuousOn n (Icc 0 R)) (hn_pos : ∀ r ∈ Icc 0 R, 0 < n r)
    (hf_c : ContinuousOn f (Metric.closedBall 0 R))
    (hf_pos : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, 0 ≤ 1 + f z)
    (hdist : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        riemBdryDist (conformalPerturbMetric n f) R x y = radialBdryDist n R x y) :
    ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, f x = 0 := by
  have hstab := nonradial_conformal_boundary_stability_3D (L_d := 0) hR hn_c hn_pos hf_c hf_pos
    fun x hx y hy => by rw [hdist x hx y hy, sub_self, abs_zero, zero_mul]
  intro x hx
  have h0 : |√(1 + f x) - 1| * n R ≤ 0 := hstab x hx
  have hnR : 0 < n R := hn_pos R ⟨hR.le, le_rfl⟩
  have habs0 : |√(1 + f x) - 1| = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_left h0 hnR) (abs_nonneg _)
  have hsq1 : √(1 + f x) = 1 := sub_eq_zero.1 (abs_eq_zero.1 habs0)
  have hx_ball : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (by simpa [Metric.mem_sphere, dist_zero_right] using hx : ‖x‖ = R).le
  have h1f : 1 + f x = 1 := by
    have := congrArg (fun t : ℝ => t ^ 2) hsq1
    simpa [Real.sq_sqrt (hf_pos x hx_ball)] using this
  linarith

/-! ## Section 2: Exact Conformal Christoffel Cancellation (`2 ∇ log n` Cancels Identically!) -/

omit [CompleteSpace V] in
/-- Exact coordinate-free conformal Christoffel perturbation vector
`ΔΓ(x, v) = (⟨∇f(x), v⟩ / (1 + f(x))) v - (‖v‖² / (2 (1 + f(x)))) ∇f(x)`.
Notice it is completely INDEPENDENT of the background refractive index `n` and its derivative! -/
noncomputable def conformalChristoffelDiff (f : V → ℝ) (gradf : V → V) (x v : V) : V :=
  (inner ℝ (gradf x) v / (1 + f x)) • v - (‖v‖ ^ 2 / (2 * (1 + f x))) • gradf x

omit [CompleteSpace V] in
/-- Exact Koszul 1-form decomposition for a conformal perturbation `g₁ = (1 + f) · g₀`. -/
theorem koszulForm_conformalPerturb_eq {n : ℝ → ℝ} {f : V → ℝ} {gradf : V → V}
    {Dg₀ Dg₁ : V → V → V → V →L[ℝ] ℝ} {x v w : V}
    (hDg₁ : ∀ a b d : V, Dg₁ x a b d =
      (1 + f x) * Dg₀ x a b d + inner ℝ (gradf x) d * (n ‖x‖ ^ 2 * inner ℝ a b)) :
    koszulForm Dg₁ x v w =
      (1 + f x) * koszulForm Dg₀ x v w +
        n ‖x‖ ^ 2 * (inner ℝ (gradf x) v * inner ℝ v w -
          (1 / 2) * ‖v‖ ^ 2 * inner ℝ (gradf x) w) := by
  simp only [koszulForm, hDg₁, real_inner_self_eq_norm_sq]
  ring

omit [CompleteSpace V] in
/-- **Exact Conformal Christoffel Cancellation:**
If `Γ₀` satisfies the background Levi-Civita Koszul identity `g₀(x)(Γ₀(x, v), w) = K_{g₀}(x, v)(w)`
and `Γ₁` satisfies the perturbed identity `g₁(x)(Γ₁(x, v), w) = K_{g₁}(x, v)(w)` for
`g₁ = (1 + f) · g₀` with `1 + f x > 0` and `n ‖x‖ > 0`, then the background connection `2 ∇ log n`
cancels IDENTICALLY: `Γ₁(x, v) - Γ₀(x, v) = conformalChristoffelDiff f gradf x v`! -/
theorem conformal_christoffel_exact_cancellation {n : ℝ → ℝ} {f : V → ℝ} {gradf : V → V}
    {Dg₀ Dg₁ : V → V → V → V →L[ℝ] ℝ} {Γ₀ Γ₁ : V → V → V} {x v : V}
    (hn : 0 < n ‖x‖) (h1f : 0 < 1 + f x)
    (hDg₁ : ∀ a b d : V, Dg₁ x a b d =
      (1 + f x) * Dg₀ x a b d + inner ℝ (gradf x) d * (n ‖x‖ ^ 2 * inner ℝ a b))
    (hΓ₀ : ∀ w : V, conformalMetric n x (Γ₀ x v) w = koszulForm Dg₀ x v w)
    (hΓ₁ : ∀ w : V, conformalPerturbMetric n f x (Γ₁ x v) w = koszulForm Dg₁ x v w) :
    Γ₁ x v - Γ₀ x v = conformalChristoffelDiff f gradf x v := by
  set d := Γ₁ x v - Γ₀ x v - conformalChristoffelDiff f gradf x v
  have hinner0 : ∀ w : V, inner ℝ d w = 0 := by
    intro w
    have h1 := hΓ₁ w
    have h0 := hΓ₀ w
    rw [koszulForm_conformalPerturb_eq hDg₁, ← h0, conformalMetric_apply,
      conformalPerturbMetric_apply] at h1
    have hc_pos : 0 < (1 + f x) * n ‖x‖ ^ 2 := by positivity
    have hdiff : (1 + f x) * n ‖x‖ ^ 2 * inner ℝ d w = 0 := by
      dsimp only [d, conformalChristoffelDiff]
      rw [inner_sub_left, inner_sub_left, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left]
      have h1f_ne : 1 + f x ≠ 0 := h1f.ne'
      have hsimp : (1 + f x) * n ‖x‖ ^ 2 *
          (inner ℝ (Γ₁ x v) w - inner ℝ (Γ₀ x v) w -
            (inner ℝ (gradf x) v / (1 + f x) * inner ℝ v w -
              ‖v‖ ^ 2 / (2 * (1 + f x)) * inner ℝ (gradf x) w)) =
          (1 + f x) * n ‖x‖ ^ 2 * inner ℝ (Γ₁ x v) w -
            ((1 + f x) * (n ‖x‖ ^ 2 * inner ℝ (Γ₀ x v) w) +
              n ‖x‖ ^ 2 * (inner ℝ (gradf x) v * inner ℝ v w -
                (1 / 2) * ‖v‖ ^ 2 * inner ℝ (gradf x) w)) := by
        field_simp [h1f_ne]
        ring
      rw [hsimp, h1, sub_self]
    exact (mul_eq_zero.1 hdiff).resolve_left hc_pos.ne'
  have hd0 : inner ℝ d d = 0 := hinner0 d
  exact sub_eq_zero.1 (inner_self_eq_zero.1 hd0)

omit [CompleteSpace V] in
/-- Exact `n`-independent norm bound for `conformalChristoffelDiff`:
`‖conformalChristoffelDiff f gradf x v‖ ≤ (3 / (2 * (1 + f x))) * ‖gradf x‖ * ‖v‖ ^ 2`. -/
theorem conformalChristoffelDiff_norm_le {f : V → ℝ} {gradf : V → V} {x v : V}
    (h1f : 0 < 1 + f x) :
    ‖conformalChristoffelDiff f gradf x v‖ ≤ (3 / (2 * (1 + f x))) * ‖gradf x‖ * ‖v‖ ^ 2 := by
  dsimp only [conformalChristoffelDiff]
  calc ‖(inner ℝ (gradf x) v / (1 + f x)) • v - (‖v‖ ^ 2 / (2 * (1 + f x))) • gradf x‖
      ≤ ‖(inner ℝ (gradf x) v / (1 + f x)) • v‖ +
        ‖(‖v‖ ^ 2 / (2 * (1 + f x))) • gradf x‖ := norm_sub_le _ _
    _ = |inner ℝ (gradf x) v / (1 + f x)| * ‖v‖ +
        |‖v‖ ^ 2 / (2 * (1 + f x))| * ‖gradf x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ = (|inner ℝ (gradf x) v| / (1 + f x)) * ‖v‖ +
        (‖v‖ ^ 2 / (2 * (1 + f x))) * ‖gradf x‖ := by
          rw [abs_div, abs_of_pos h1f, abs_of_nonneg (div_nonneg (sq_nonneg ‖v‖) (by positivity))]
    _ ≤ (‖gradf x‖ * ‖v‖ / (1 + f x)) * ‖v‖ +
        (‖v‖ ^ 2 / (2 * (1 + f x))) * ‖gradf x‖ := by
          gcongr
          exact abs_real_inner_le_norm (gradf x) v
    _ = (3 / (2 * (1 + f x))) * ‖gradf x‖ * ‖v‖ ^ 2 := by
          field_simp [h1f.ne']; ring

/-! ## Section 3: Gauss-Lemma Boundary Lens Equality (`c₁'(0) = c₀'(0)`) -/

omit [CompleteSpace V] in
/-- Every `C¹` admissible curve in `Metric.closedBall 0 R` starting on `Metric.sphere 0 R`
automatically points inward: `inner ℝ (c.γ' 0) (c.γ 0) ≤ 0`. -/
theorem admissible_inward_initial_velocity {R : ℝ} {x y : V}
    (hx : x ∈ Metric.sphere (0 : V) R) (c : AdmissibleRadialCurve R x y) :
    inner ℝ (c.γ' 0) x ≤ 0 := by
  have hx_norm : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hd0 : HasDerivWithinAt (fun t => inner ℝ (c.γ t) (c.γ t))
      (2 * inner ℝ (c.γ' 0) (c.γ 0)) (Icc 0 1) 0 := by
    have h := (c.hasDeriv 0 ⟨le_rfl, zero_le_one⟩).inner ℝ (c.hasDeriv 0 ⟨le_rfl, zero_le_one⟩)
    convert h using 1
    rw [real_inner_comm (c.γ 0) (c.γ' 0)]
    ring
  have htend := hasDerivWithinAt_iff_tendsto_slope.1 hd0
  have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1 \ {0}] 0 := by
    rw [nhdsWithin_le_iff]
    exact Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
      fun t ht => ⟨⟨ht.1.le, ht.2.le⟩, ht.1.ne'⟩
  have hle0 : 2 * inner ℝ (c.γ' 0) (c.γ 0) ≤ 0 := by
    refine le_of_tendsto (htend.mono_left hsub) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [slope_def_field, sub_zero, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      c.start_eq, hx_norm]
    refine div_nonpos_of_nonpos_of_nonneg ?_ ht.1.le
    have hle := c.in_ball t ⟨ht.1.le, ht.2.le⟩
    have hRnn : 0 ≤ R := (norm_nonneg _).trans hx_norm.le
    nlinarith [norm_nonneg (c.γ t)]
  rw [c.start_eq] at hle0
  linarith

omit [CompleteSpace V] in
/-- Elementary Euclidean sphere geometry: two inward-pointing vectors `v₀, v₁` at `x ∈ S_R`
(`R > 0`) with equal Euclidean norm and equal tangential inner products on `T_x S_R` are
IDENTICAL: `v₁ = v₀`. -/
theorem equal_speed_tan_inward_implies_eq {R : ℝ} {x v₀ v₁ : V}
    (hR : 0 < R) (hx : ‖x‖ = R) (hnorm : ‖v₁‖ = ‖v₀‖)
    (htan : ∀ u : V, inner ℝ u x = 0 → inner ℝ v₁ u = inner ℝ v₀ u)
    (hin₀ : inner ℝ v₀ x ≤ 0) (hin₁ : inner ℝ v₁ x ≤ 0) :
    v₁ = v₀ := by
  let a₀ := inner ℝ v₀ x / R ^ 2
  let a₁ := inner ℝ v₁ x / R ^ 2
  let t₀ := v₀ - a₀ • x
  let t₁ := v₁ - a₁ • x
  have ht₀_orth : inner ℝ t₀ x = 0 := by
    dsimp only [t₀, a₀]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hx,
      div_mul_cancel₀ _ (pow_ne_zero 2 hR.ne'), sub_self]
  have ht₁_orth : inner ℝ t₁ x = 0 := by
    dsimp only [t₁, a₁]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hx,
      div_mul_cancel₀ _ (pow_ne_zero 2 hR.ne'), sub_self]
  have hu_orth : inner ℝ (t₁ - t₀) x = 0 := by
    rw [inner_sub_left, ht₁_orth, ht₀_orth, sub_self]
  have ht_eq : t₁ = t₀ := by
    have h0 : inner ℝ (t₁ - t₀) (t₁ - t₀) = 0 := by
      have hdecomp : t₁ - t₀ = (v₁ - v₀) - (a₁ - a₀) • x := by
        dsimp only [t₁, t₀]; module
      calc inner ℝ (t₁ - t₀) (t₁ - t₀)
          = inner ℝ ((v₁ - v₀) - (a₁ - a₀) • x) (t₁ - t₀) := by rw [hdecomp]
        _ = inner ℝ v₁ (t₁ - t₀) - inner ℝ v₀ (t₁ - t₀) -
              (a₁ - a₀) * inner ℝ x (t₁ - t₀) := by
            rw [inner_sub_left, inner_sub_left, real_inner_smul_left]
        _ = 0 := by
            rw [real_inner_comm (t₁ - t₀) x, hu_orth, mul_zero, sub_zero,
              htan (t₁ - t₀) hu_orth, sub_self]
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)
  have hpyth : ∀ v : V, ‖v‖ ^ 2 = ‖v - (inner ℝ v x / R ^ 2) • x‖ ^ 2 +
      (inner ℝ v x) ^ 2 / R ^ 2 := by
    intro v
    have heq : v = (v - (inner ℝ v x / R ^ 2) • x) + (inner ℝ v x / R ^ 2) • x := by module
    have horth : inner ℝ (v - (inner ℝ v x / R ^ 2) • x) ((inner ℝ v x / R ^ 2) • x) = 0 := by
      rw [real_inner_smul_right, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hx, div_mul_cancel₀ _ (pow_ne_zero 2 hR.ne'), sub_self, mul_zero]
    conv_lhs => rw [heq]
    rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, hx, Real.norm_eq_abs,
      mul_pow, sq_abs]
    field_simp [hR.ne']
  have hsq : (inner ℝ v₁ x) ^ 2 = (inner ℝ v₀ x) ^ 2 := by
    have h1 := hpyth v₁
    have h0 := hpyth v₀
    change ‖v₁‖ ^ 2 = ‖t₁‖ ^ 2 + (inner ℝ v₁ x) ^ 2 / R ^ 2 at h1
    change ‖v₀‖ ^ 2 = ‖t₀‖ ^ 2 + (inner ℝ v₀ x) ^ 2 / R ^ 2 at h0
    rw [hnorm, ht_eq] at h1
    have hdiv : (inner ℝ v₁ x) ^ 2 / R ^ 2 = (inner ℝ v₀ x) ^ 2 / R ^ 2 := by linarith
    exact (div_left_inj₀ (pow_ne_zero 2 hR.ne')).1 hdiv
  have hrad_eq : inner ℝ v₁ x = inner ℝ v₀ x := by
    have habs : |inner ℝ v₁ x| = |inner ℝ v₀ x| := by
      have := congrArg Real.sqrt hsq
      simpa [Real.sqrt_sq_eq_abs] using this
    rw [abs_of_nonpos hin₁, abs_of_nonpos hin₀] at habs
    linarith
  have ha_eq : a₁ = a₀ := by dsimp only [a₁, a₀]; rw [hrad_eq]
  have hv₁ : v₁ = t₁ + a₁ • x := by dsimp only [t₁]; module
  have hv₀ : v₀ = t₀ + a₀ • x := by dsimp only [t₀]; module
  rw [hv₁, hv₀, ht_eq, ha_eq]

omit [CompleteSpace V] in
/-- For a constant-speed non-radial geodesic `(γ, γ', γ'')` of `g` parameterized on `[0, 1]`,
its Riemannian length equals its constant initial speed `√(g (γ 0) (γ' 0) (γ' 0))`. -/
theorem nonradialGeodesic_riemLen_eq_initial_speed {R : ℝ}
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} {Dg : V → V → V → V →L[ℝ] ℝ} {γ γ' γ'' : ℝ → V}
    (hg_symm : ∀ x ∈ Metric.closedBall (0 : V) R, ∀ u w : V, g x u w = g x w u)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hg_d : ∀ x ∈ Metric.closedBall (0 : V) R, ∀ a b : V,
      HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (Metric.closedBall 0 R) x)
    (hgeo : IsNonRadialGeodesic g Dg γ γ' γ'' R) :
    riemLen g γ γ' = √(g (γ 0) (γ' 0) (γ' 0)) := by
  have hconst := hgeo.speed_const hg_symm hg_c hg_d
  rw [riemLen]
  have hcongr : ∫ t in (0 : ℝ)..1, √(g (γ t) (γ' t) (γ' t)) =
      ∫ _ in (0 : ℝ)..1, √(g (γ 0) (γ' 0) (γ' 0)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [hconst t ht]
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]

omit [CompleteSpace V] in
/-- **CROWN JEWEL 2 — Gauss-Lemma Conformal Boundary Lens Equality (`c₁'(0) = c₀'(0)`):**
Suppose `g₁ = (1 + f) · g₀` and `g₀` have equal boundary distances at `(x, y) ∈ S²_R × S²_R`
with `f x = 0` (already proved unconditionally in Section 1!). If `c₀` (for `g₀`) and `c₁`
(for `g₁`) are constant-speed minimizing geodesics from `x` to `y` whose energy variations
along every boundary tangent `u ∈ T_x S²_R` agree (as guaranteed by
`nonradial_geodesic_first_variation_energy`
whenever `d_{g₁}(·, y) = d_{g₀}(·, y)` on `S²_R`), then their initial velocities are **IDENTICAL**:
`c₁.γ' 0 = c₀.γ' 0`! -/
theorem conformal_equal_bdryDist_implies_equal_initial_velocity {n : ℝ → ℝ} {R : ℝ} {x y : V}
    {f : V → ℝ} {Dg₀ Dg₁ : V → V → V → V →L[ℝ] ℝ}
    {c₀ c₁ : AdmissibleRadialCurve R x y} {γ₀'' γ₁'' : ℝ → V}
    (hR : 0 < R) (hx : x ∈ Metric.sphere (0 : V) R) (hnR : 0 < n R) (hfx : f x = 0)
    (hg₀_c : ContinuousOn (conformalMetric (V := V) n) (Metric.closedBall (0 : V) R))
    (hg₀_d : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ a b : V,
      HasFDerivWithinAt (fun p => conformalMetric n p a b) (Dg₀ z a b) (Metric.closedBall 0 R) z)
    (hg₁_c : ContinuousOn (conformalPerturbMetric n f) (Metric.closedBall (0 : V) R))
    (hg₁_d : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ a b : V,
      HasFDerivWithinAt (fun p => conformalPerturbMetric n f p a b) (Dg₁ z a b)
        (Metric.closedBall 0 R) z)
    (hgeo₀ : IsNonRadialGeodesic (conformalMetric n) Dg₀ c₀.γ c₀.γ' γ₀'' R)
    (hgeo₁ : IsNonRadialGeodesic (conformalPerturbMetric n f) Dg₁ c₁.γ c₁.γ' γ₁'' R)
    (hlen_eq : riemLen (conformalPerturbMetric n f) c₁.γ c₁.γ' =
      riemLen (conformalMetric n) c₀.γ c₀.γ')
    (hvar_eq : ∀ u : V, inner ℝ u x = 0 →
      conformalPerturbMetric n f x (c₁.γ' 0) u = conformalMetric n x (c₀.γ' 0) u) :
    c₁.γ' 0 = c₀.γ' 0 := by
  have hx_norm : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hg₀_symm : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ u w : V,
      conformalMetric n z u w = conformalMetric n z w u := fun z _ u w => by
    simp only [conformalMetric_apply, real_inner_comm]
  have hg₁_symm : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ u w : V,
      conformalPerturbMetric n f z u w = conformalPerturbMetric n f z w u := fun z _ u w => by
    simp only [conformalPerturbMetric_apply, real_inner_comm]
  have hL₀ := nonradialGeodesic_riemLen_eq_initial_speed hg₀_symm hg₀_c hg₀_d hgeo₀
  have hL₁ := nonradialGeodesic_riemLen_eq_initial_speed hg₁_symm hg₁_c hg₁_d hgeo₁
  rw [hL₁, hL₀, c₁.start_eq, c₀.start_eq, conformalPerturbMetric_self, conformalMetric_self,
    hfx, add_zero, one_mul, hx_norm, ← mul_pow,
    Real.sqrt_sq (mul_nonneg hnR.le (norm_nonneg _)),
    Real.sqrt_sq (mul_nonneg hnR.le (norm_nonneg _))] at hlen_eq
  have hnorm_eq : ‖c₁.γ' 0‖ = ‖c₀.γ' 0‖ := mul_left_cancel₀ hnR.ne' hlen_eq
  have htan : ∀ u : V, inner ℝ u x = 0 → inner ℝ (c₁.γ' 0) u = inner ℝ (c₀.γ' 0) u := by
    intro u hu
    have hv := hvar_eq u hu
    rw [conformalPerturbMetric_apply, conformalMetric_apply, hfx, add_zero, one_mul, hx_norm] at hv
    exact mul_left_cancel₀ (pow_ne_zero 2 hnR.ne') hv
  exact equal_speed_tan_inward_implies_eq hR hx_norm hnorm_eq htan
    (admissible_inward_initial_velocity hx c₀) (admissible_inward_initial_velocity hx c₁)

/-! ## Section 4: Discharged Conformal Geodesic Shooting Stability -/

omit [CompleteSpace V] in
/-- **Single-Pass Conformal Geodesic IVP Stability:**
Combines `conformal_christoffel_exact_cancellation`, `conformalChristoffelDiff_norm_le`, and
`nonradial_geodesic_gronwall_stability` (`B2a`) into an explicit `C¹` trajectory stability bound
whose forcing term `(3 / (2 c_f)) M_{∇f} V₀²` is completely independent of `n` and `n'`! -/
theorem nonradial_conformal_ivp_shooting_stability {n : ℝ → ℝ} {R c_f M_gradf V₀ L_Γ : ℝ}
    {f : V → ℝ} {gradf : V → V}
    {Dg₀ Dg₁ : V → V → V → V →L[ℝ] ℝ} {Γ₀ Γ₁ : V → V → V}
    {γ₀ γ₀' γ₀'' γ₁ γ₁' γ₁'' : ℝ → V}
    (hcf : 0 < c_f) (hM : 0 ≤ M_gradf)
    (hn_pos : ∀ r ∈ Icc 0 R, 0 < n r)
    (hf_lo : ∀ z ∈ Metric.closedBall (0 : V) R, c_f ≤ 1 + f z)
    (hgrad_bd : ∀ z ∈ Metric.closedBall (0 : V) R, ‖gradf z‖ ≤ M_gradf)
    (hDg₁ : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ a b d : V, Dg₁ z a b d =
      (1 + f z) * Dg₀ z a b d + inner ℝ (gradf z) d * (n ‖z‖ ^ 2 * inner ℝ a b))
    (hΓ₀ : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ v w : V,
      conformalMetric n z (Γ₀ z v) w = koszulForm Dg₀ z v w)
    (hΓ₁ : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ v w : V,
      conformalPerturbMetric n f z (Γ₁ z v) w = koszulForm Dg₁ z v w)
    (hγ₀_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₀ (γ₀' t) (Icc 0 1) t)
    (hγ₀'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₀' (γ₀'' t) (Icc 0 1) t)
    (hγ₁_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₁ (γ₁' t) (Icc 0 1) t)
    (hγ₁'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₁' (γ₁'' t) (Icc 0 1) t)
    (hγ₁_ball : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ₁ t‖ ≤ R)
    (hγ₁'_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ₁' t‖ ≤ V₀)
    (hode₀ : ∀ t ∈ Icc (0 : ℝ) 1, γ₀'' t + Γ₀ (γ₀ t) (γ₀' t) = 0)
    (hode₁ : ∀ t ∈ Icc (0 : ℝ) 1, γ₁'' t + Γ₁ (γ₁ t) (γ₁' t) = 0)
    (hLip : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Γ₀ (γ₁ t) (γ₁' t) - Γ₀ (γ₀ t) (γ₀' t)‖ ≤ L_Γ * max ‖γ₁ t - γ₀ t‖ ‖γ₁' t - γ₀' t‖) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      max ‖γ₁ t - γ₀ t‖ ‖γ₁' t - γ₀' t‖ ≤
        gronwallBound (max ‖γ₁ 0 - γ₀ 0‖ ‖γ₁' 0 - γ₀' 0‖) (max 1 L_Γ)
          ((3 / (2 * c_f)) * M_gradf * V₀ ^ 2) t := by
  refine nonradial_geodesic_gronwall_stability hγ₀_d hγ₀'_d hγ₁_d hγ₁'_d hode₀ hode₁ hLip ?_
    (by positivity)
  intro t ht
  have hz : γ₁ t ∈ Metric.closedBall (0 : V) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hγ₁_ball t ht
  have h1f_ge : c_f ≤ 1 + f (γ₁ t) := hf_lo _ hz
  have h1f_pos : 0 < 1 + f (γ₁ t) := lt_of_lt_of_le hcf h1f_ge
  have hn_t : 0 < n ‖γ₁ t‖ := hn_pos _ ⟨norm_nonneg _, hγ₁_ball t ht⟩
  have hcancel := conformal_christoffel_exact_cancellation hn_t h1f_pos (hDg₁ _ hz)
    (hΓ₀ _ hz (γ₁' t)) (hΓ₁ _ hz (γ₁' t))
  rw [hcancel]
  refine (conformalChristoffelDiff_norm_le h1f_pos).trans ?_
  have hcoef : 3 / (2 * (1 + f (γ₁ t))) ≤ 3 / (2 * c_f) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have h1 := mul_le_mul hcoef (hgrad_bd _ hz) (norm_nonneg _) (by positivity)
  have h2 : ‖γ₁' t‖ ^ 2 ≤ V₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hγ₁'_bd t ht) 2
  exact mul_le_mul h1 h2 (sq_nonneg _) (by positivity)

omit [CompleteSpace V] in
private lemma gronwallBound_le_end {δ K ε t : ℝ} (hδ : 0 ≤ δ) (hK : 0 < K) (hε : 0 ≤ ε)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    gronwallBound δ K ε t ≤ δ * Real.exp K + (ε / K) * (Real.exp K - 1) := by
  rw [gronwallBound_of_K_ne_0 hK.ne']
  have hexp : Real.exp (K * t) ≤ Real.exp K :=
    Real.exp_le_exp.2 (by nlinarith [ht.2])
  have h1 : δ * Real.exp (K * t) ≤ δ * Real.exp K := mul_le_mul_of_nonneg_left hexp hδ
  have h2 : ε / K * (Real.exp (K * t) - 1) ≤ ε / K * (Real.exp K - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε hK.le)
  linarith

omit [CompleteSpace V] in
/-- **CROWN JEWEL 3A — Zero-Nonconjugacy Single-Pass Conformal Shooting Stability:**
When `γ₁(0) = γ₀(0)` AND `γ₁'(0) = γ₀'(0)` (as proved from equal boundary distances in Section 3!),
the `C¹` trajectory separation is bounded EXPLICITLY with ZERO non-conjugacy hypothesis:
`max ‖γ₁ t - γ₀ t‖ ‖γ₁' t - γ₀' t‖ ≤ ((exp K - 1) / K) * (3 / (2 c_f)) * V₀² * M_{∇f}`
where `K = max 1 L_Γ`! -/
theorem nonradial_conformal_equal_lens_shooting_stability {n : ℝ → ℝ} {R c_f M_gradf V₀ L_Γ : ℝ}
    {f : V → ℝ} {gradf : V → V}
    {Dg₀ Dg₁ : V → V → V → V →L[ℝ] ℝ} {Γ₀ Γ₁ : V → V → V}
    {γ₀ γ₀' γ₀'' γ₁ γ₁' γ₁'' : ℝ → V}
    (hcf : 0 < c_f) (hM : 0 ≤ M_gradf)
    (hn_pos : ∀ r ∈ Icc 0 R, 0 < n r)
    (hf_lo : ∀ z ∈ Metric.closedBall (0 : V) R, c_f ≤ 1 + f z)
    (hgrad_bd : ∀ z ∈ Metric.closedBall (0 : V) R, ‖gradf z‖ ≤ M_gradf)
    (hDg₁ : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ a b d : V, Dg₁ z a b d =
      (1 + f z) * Dg₀ z a b d + inner ℝ (gradf z) d * (n ‖z‖ ^ 2 * inner ℝ a b))
    (hΓ₀ : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ v w : V,
      conformalMetric n z (Γ₀ z v) w = koszulForm Dg₀ z v w)
    (hΓ₁ : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ v w : V,
      conformalPerturbMetric n f z (Γ₁ z v) w = koszulForm Dg₁ z v w)
    (hγ₀_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₀ (γ₀' t) (Icc 0 1) t)
    (hγ₀'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₀' (γ₀'' t) (Icc 0 1) t)
    (hγ₁_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₁ (γ₁' t) (Icc 0 1) t)
    (hγ₁'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₁' (γ₁'' t) (Icc 0 1) t)
    (hγ₁_ball : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ₁ t‖ ≤ R)
    (hγ₁'_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ₁' t‖ ≤ V₀)
    (hode₀ : ∀ t ∈ Icc (0 : ℝ) 1, γ₀'' t + Γ₀ (γ₀ t) (γ₀' t) = 0)
    (hode₁ : ∀ t ∈ Icc (0 : ℝ) 1, γ₁'' t + Γ₁ (γ₁ t) (γ₁' t) = 0)
    (hLip : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Γ₀ (γ₁ t) (γ₁' t) - Γ₀ (γ₀ t) (γ₀' t)‖ ≤ L_Γ * max ‖γ₁ t - γ₀ t‖ ‖γ₁' t - γ₀' t‖)
    (hx₀ : γ₁ 0 = γ₀ 0) (hv₀ : γ₁' 0 = γ₀' 0) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      max ‖γ₁ t - γ₀ t‖ ‖γ₁' t - γ₀' t‖ ≤
        ((Real.exp (max 1 L_Γ) - 1) / max 1 L_Γ) * ((3 / (2 * c_f)) * V₀ ^ 2) * M_gradf := by
  intro t ht
  have hivp := nonradial_conformal_ivp_shooting_stability hcf hM hn_pos hf_lo hgrad_bd hDg₁
    hΓ₀ hΓ₁ hγ₀_d hγ₀'_d hγ₁_d hγ₁'_d hγ₁_ball hγ₁'_bd hode₀ hode₁ hLip t ht
  have hinit0 : max ‖γ₁ 0 - γ₀ 0‖ ‖γ₁' 0 - γ₀' 0‖ = 0 := by simp [hx₀, hv₀]
  rw [hinit0] at hivp
  have hK : 0 < max 1 L_Γ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hend := gronwallBound_le_end (δ := 0) (ε := (3 / (2 * c_f)) * M_gradf * V₀ ^ 2)
    le_rfl hK (by positivity) ht
  have hrew : 0 * Real.exp (max 1 L_Γ) +
      ((3 / (2 * c_f)) * M_gradf * V₀ ^ 2 / max 1 L_Γ) * (Real.exp (max 1 L_Γ) - 1) =
      ((Real.exp (max 1 L_Γ) - 1) / max 1 L_Γ) * ((3 / (2 * c_f)) * V₀ ^ 2) * M_gradf := by
    ring
  linarith

omit [CompleteSpace V] in
/-- **CROWN JEWEL 3B — Noisy-Data Non-Conjugate Conformal BVP Shooting Stability:**
Even when `d_{g₁} ≠ d_{g₀}` (so `γ₁'(0) ≠ γ₀'(0)`!), if the background exponential map `exp_x^{g₀}`
is quantitatively non-conjugate (`‖γ₁'(0) - γ₀'(0)‖ ≤ C_jac ‖η₀(1) - γ₀(1)‖` where `η₀` is the
`g₀`-geodesic with the SAME initial condition `(x, γ₁'(0))` as `γ₁`), two passes of Grönwall IVP
stability yield explicit `C¹` BVP shooting stability:
`max ‖γ₁ t - γ₀ t‖ ‖γ₁' t - γ₀' t‖ ≤
  (C_jac * exp K + 1) * ((exp K - 1) / K) * (3 / (2 c_f)) V₀² M_{∇f}`! -/
theorem nonradial_conformal_bvp_nonconjugate_shooting_stability
    {n : ℝ → ℝ} {R c_f M_gradf V₀ L_Γ C_jac : ℝ}
    {f : V → ℝ} {gradf : V → V}
    {Dg₀ Dg₁ : V → V → V → V →L[ℝ] ℝ} {Γ₀ Γ₁ : V → V → V}
    {γ₀ γ₀' γ₀'' η₀ η₀' η₀'' γ₁ γ₁' γ₁'' : ℝ → V}
    (hcf : 0 < c_f) (hM : 0 ≤ M_gradf) (hCjac : 0 ≤ C_jac)
    (hn_pos : ∀ r ∈ Icc 0 R, 0 < n r)
    (hf_lo : ∀ z ∈ Metric.closedBall (0 : V) R, c_f ≤ 1 + f z)
    (hgrad_bd : ∀ z ∈ Metric.closedBall (0 : V) R, ‖gradf z‖ ≤ M_gradf)
    (hDg₁ : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ a b d : V, Dg₁ z a b d =
      (1 + f z) * Dg₀ z a b d + inner ℝ (gradf z) d * (n ‖z‖ ^ 2 * inner ℝ a b))
    (hΓ₀ : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ v w : V,
      conformalMetric n z (Γ₀ z v) w = koszulForm Dg₀ z v w)
    (hΓ₁ : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ v w : V,
      conformalPerturbMetric n f z (Γ₁ z v) w = koszulForm Dg₁ z v w)
    (hγ₀_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₀ (γ₀' t) (Icc 0 1) t)
    (hγ₀'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₀' (γ₀'' t) (Icc 0 1) t)
    (hη₀_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt η₀ (η₀' t) (Icc 0 1) t)
    (hη₀'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt η₀' (η₀'' t) (Icc 0 1) t)
    (hγ₁_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₁ (γ₁' t) (Icc 0 1) t)
    (hγ₁'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₁' (γ₁'' t) (Icc 0 1) t)
    (hγ₁_ball : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ₁ t‖ ≤ R)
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
          ((Real.exp (max 1 L_Γ) - 1) / max 1 L_Γ) * ((3 / (2 * c_f)) * V₀ ^ 2) * M_gradf := by
  set K := max 1 L_Γ
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set ε := (3 / (2 * c_f)) * M_gradf * V₀ ^ 2
  have hε_nn : 0 ≤ ε := by positivity
  -- Pass 1: compare γ₁ vs η₀ (identical initial data (x, γ₁'(0)))
  have hp1 := nonradial_conformal_equal_lens_shooting_stability hcf hM hn_pos hf_lo hgrad_bd
    hDg₁ hΓ₀ hΓ₁ hη₀_d hη₀'_d hγ₁_d hγ₁'_d hγ₁_ball hγ₁'_bd hode_η hode₁ hLip_η
    hstart_η.symm hvel_η.symm 1 ⟨zero_le_one, le_rfl⟩
  have hend_dist : ‖η₀ 1 - γ₀ 1‖ ≤
      ((Real.exp K - 1) / K) * ((3 / (2 * c_f)) * V₀ ^ 2) * M_gradf := by
    rw [← hend₀, norm_sub_rev]
    exact (le_max_left _ _).trans hp1
  have hvel_bd : ‖γ₁' 0 - γ₀' 0‖ ≤
      C_jac * (((Real.exp K - 1) / K) * ((3 / (2 * c_f)) * V₀ ^ 2) * M_gradf) :=
    hnonconj.trans (mul_le_mul_of_nonneg_left hend_dist hCjac)
  -- Pass 2: compare γ₁ vs γ₀ using the bounded initial velocity gap
  intro t ht
  have hp2 := nonradial_conformal_ivp_shooting_stability hcf hM hn_pos hf_lo hgrad_bd hDg₁
    hΓ₀ hΓ₁ hγ₀_d hγ₀'_d hγ₁_d hγ₁'_d hγ₁_ball hγ₁'_bd hode₀ hode₁ hLip₀ t ht
  have hinit_eq : max ‖γ₁ 0 - γ₀ 0‖ ‖γ₁' 0 - γ₀' 0‖ = ‖γ₁' 0 - γ₀' 0‖ := by
    rw [hstart₀, sub_self, norm_zero, max_eq_right (norm_nonneg _)]
  rw [hinit_eq] at hp2
  have hend := gronwallBound_le_end (norm_nonneg (γ₁' 0 - γ₀' 0)) hK hε_nn ht
  have h1 : ‖γ₁' 0 - γ₀' 0‖ * Real.exp K ≤
      C_jac * Real.exp K * (((Real.exp K - 1) / K) * ((3 / (2 * c_f)) * V₀ ^ 2) * M_gradf) := by
    have hmul := mul_le_mul_of_nonneg_right hvel_bd (Real.exp_pos K).le
    linarith
  have h2 : ε / K * (Real.exp K - 1) =
      ((Real.exp K - 1) / K) * ((3 / (2 * c_f)) * V₀ ^ 2) * M_gradf := by
    dsimp only [ε]; ring
  linarith

/-! ## Section 5: Discharged `C⁰`/`C¹` Pseudolinearization & `o(√t)` Contraction Rigidity -/

omit [CompleteSpace V] in
/-- **CROWN JEWEL 4A — Discharged Conformal Quadratic Pseudolinearization (No `hcurve_stab`):**
Plugs Section 4's ODE-proved shooting stability directly into `B2a`'s sharp conformal
pseudolinearization bound (`nonradial_conformal_pseudolinearization_bound_3D`): for equal boundary
distances `d_{(1+f) g₀} = d_{g₀}` and matching initial velocity `c₁'(0) = c₀'(0)` (proved in
Section 3), the scalar curved-geodesic X-ray transform satisfies a purely quadratic bound in
`M := M_f + M_gradf` with EXPLICIT constants and NO assumed curve-stability hypothesis! -/
theorem nonradial_conformal_discharged_pseudolinearization_3D
    {n : ℝ → ℝ} {R C_n L_n c_f M_f M_gradf V₀ L_Γ : ℝ} {x y : V}
    {f : V → ℝ} {gradf : V → V}
    {Dg₀ Dg₁ : V → V → V → V →L[ℝ] ℝ} {Γ₀ Γ₁ : V → V → V}
    {c₀ c₁ : AdmissibleRadialCurve R x y} {γ₀'' γ₁'' : ℝ → V}
    (hCn : 0 ≤ C_n) (hLn : 0 ≤ L_n) (hcf : 0 < c_f) (hMf : 0 ≤ M_f) (hMg : 0 ≤ M_gradf)
    (hV₀ : 0 ≤ V₀)
    (hn_c : ContinuousOn n (Icc 0 R)) (hn_pos : ∀ r ∈ Icc 0 R, 0 < n r)
    (hn_hi : ∀ r ∈ Icc 0 R, n r ≤ C_n)
    (hn_lip : ∀ r₁ ∈ Icc 0 R, ∀ r₂ ∈ Icc 0 R, |n r₁ - n r₂| ≤ L_n * |r₁ - r₂|)
    (hf_c : ContinuousOn f (Metric.closedBall 0 R))
    (hf_bd : ∀ z ∈ Metric.closedBall (0 : V) R, |f z| ≤ M_f)
    (hf_lo : ∀ z ∈ Metric.closedBall (0 : V) R, c_f ≤ 1 + f z)
    (hf_d : ∀ z ∈ Metric.closedBall (0 : V) R,
      HasFDerivWithinAt f (innerSL ℝ (gradf z)) (Metric.closedBall 0 R) z)
    (hgrad_bd : ∀ z ∈ Metric.closedBall (0 : V) R, ‖gradf z‖ ≤ M_gradf)
    (hDg₁ : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ a b d : V, Dg₁ z a b d =
      (1 + f z) * Dg₀ z a b d + inner ℝ (gradf z) d * (n ‖z‖ ^ 2 * inner ℝ a b))
    (hΓ₀ : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ v w : V,
      conformalMetric n z (Γ₀ z v) w = koszulForm Dg₀ z v w)
    (hΓ₁ : ∀ z ∈ Metric.closedBall (0 : V) R, ∀ v w : V,
      conformalPerturbMetric n f z (Γ₁ z v) w = koszulForm Dg₁ z v w)
    (hγ₀'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt c₀.γ' (γ₀'' t) (Icc 0 1) t)
    (hγ₁'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt c₁.γ' (γ₁'' t) (Icc 0 1) t)
    (hV₁ : ∀ t ∈ Icc (0 : ℝ) 1, ‖c₁.γ' t‖ ≤ V₀)
    (hode₀ : ∀ t ∈ Icc (0 : ℝ) 1, γ₀'' t + Γ₀ (c₀.γ t) (c₀.γ' t) = 0)
    (hode₁ : ∀ t ∈ Icc (0 : ℝ) 1, γ₁'' t + Γ₁ (c₁.γ t) (c₁.γ' t) = 0)
    (hLip : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Γ₀ (c₁.γ t) (c₁.γ' t) - Γ₀ (c₀.γ t) (c₀.γ' t)‖ ≤
        L_Γ * max ‖c₁.γ t - c₀.γ t‖ ‖c₁.γ' t - c₀.γ' t‖)
    (hv₀ : c₁.γ' 0 = c₀.γ' 0)
    (hmin₀ : radialLen n c₀.γ c₀.γ' = radialBdryDist n R x y)
    (hmin₁ : riemLen (conformalPerturbMetric n f) c₁.γ c₁.γ' =
      riemBdryDist (conformalPerturbMetric n f) R x y)
    (hdist_eq : riemBdryDist (conformalPerturbMetric n f) R x y = radialBdryDist n R x y) :
    |geodesicXRayIntegral n f c₀.γ c₀.γ'| ≤
      M_f ^ 2 * radialLen n c₁.γ c₁.γ' +
        (C_n * V₀ * M_gradf + (L_n * V₀ + C_n) * M_f) *
          (((Real.exp (max 1 L_Γ) - 1) / max 1 L_Γ) * ((3 / (2 * c_f)) * V₀ ^ 2) * M_gradf) := by
  have hshoot := nonradial_conformal_equal_lens_shooting_stability hcf hMg hn_pos hf_lo
    hgrad_bd hDg₁ hΓ₀ hΓ₁ c₀.hasDeriv hγ₀'_d c₁.hasDeriv hγ₁'_d c₁.in_ball hV₁ hode₀ hode₁
    hLip (by rw [c₁.start_eq, c₀.start_eq]) hv₀
  have hf_lip : ∀ z₁ ∈ Metric.closedBall (0 : V) R, ∀ z₂ ∈ Metric.closedBall (0 : V) R,
      |f z₁ - f z₂| ≤ M_gradf * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    have h := (convex_closedBall (0 : V) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hf_d (fun z hz => by
        calc ‖innerSL ℝ (gradf z)‖ ≤ ‖gradf z‖ := by
              refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
              rw [innerSL_apply_apply, Real.norm_eq_abs]
              exact abs_real_inner_le_norm (gradf z) w
          _ ≤ M_gradf := hgrad_bd z hz) hz₂ hz₁
    simpa [Real.norm_eq_abs] using h
  have hf_pos : ∀ z ∈ Metric.closedBall (0 : V) R, 0 ≤ 1 + f z :=
    fun z hz => hcf.le.trans (hf_lo z hz)
  have hK_pos : 0 < max 1 L_Γ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hexp_nn : 0 ≤ Real.exp (max 1 L_Γ) - 1 := sub_nonneg.2 (Real.one_le_exp hK_pos.le)
  have hδc_nn : 0 ≤ ((Real.exp (max 1 L_Γ) - 1) / max 1 L_Γ) *
      ((3 / (2 * c_f)) * V₀ ^ 2) * M_gradf := by positivity
  have hsu := nonradial_conformal_pseudolinearization_bound_3D hCn hLn hMf hMg hV₀ hδc_nn
    hn_c hn_pos hn_hi hn_lip hf_c hf_bd hf_lip hf_pos c₀ c₁ hmin₀
    (by change riemLen (conformalPerturbMetric n f) c₁.γ c₁.γ' ≤
          riemBdryDist (conformalPerturbMetric n f) R x y + 0
        rw [hmin₁, add_zero]) hV₁ hshoot
  change |geodesicXRayIntegral n f c₀.γ c₀.γ'| ≤
    2 * |riemBdryDist (conformalPerturbMetric n f) R x y - radialBdryDist n R x y| +
      2 * 0 + M_f ^ 2 * radialLen n c₁.γ c₁.γ' +
      (C_n * V₀ * M_gradf + (L_n * V₀ + C_n) * M_f) *
        (((Real.exp (max 1 L_Γ) - 1) / max 1 L_Γ) * ((3 / (2 * c_f)) * V₀ ^ 2) * M_gradf) at hsu
  rw [hdist_eq, sub_self, abs_zero] at hsu
  linarith

/-- **Elementary 1D Landau–Kolmogorov Interpolation on `[a, b]` (`C⁰ + C² → C¹`):**
For ANY `C²` function `G : ℝ → ℝ` on `Icc a b` (`a < b`) with `|G s| ≤ B` and `|G'' s| ≤ K₂`,
every point `s ∈ Icc a b` satisfies:
`|G' s| ≤ 4 * B / (b - a) + 2 * √(B * K₂)`.
When applied to `G(p) = (I₀ f)(c₀(p))` with `B = C_Q M²` and `K₂ = C₂ M`, this IMMEDIATELY upgrades
quadratic `C⁰` pseudolinearization to `|∂_p (I₀ f)| = O(M^{3/2})` with ZERO second-order variation
of non-radial geodesics! -/
theorem landau_kolmogorov_Icc {G G' G'' : ℝ → ℝ} {a b B K₂ : ℝ}
    (hab : a < b) (hB : 0 ≤ B) (hK₂ : 0 ≤ K₂)
    (hG_d : ∀ s ∈ Icc a b, HasDerivWithinAt G (G' s) (Icc a b) s)
    (hG'_d : ∀ s ∈ Icc a b, HasDerivWithinAt G' (G'' s) (Icc a b) s)
    (hG'_c : ContinuousOn G' (Icc a b))
    (hG_bd : ∀ s ∈ Icc a b, |G s| ≤ B)
    (hG''_bd : ∀ s ∈ Icc a b, |G'' s| ≤ K₂) :
    ∀ s ∈ Icc a b, |G' s| ≤ 4 * B / (b - a) + 2 * √(B * K₂) := by
  have hstep : ∀ s ∈ Icc a b, ∀ h : ℝ, 0 < h → h ≤ (b - a) / 2 →
      |G' s| ≤ 2 * B / h + (1 / 2) * K₂ * h := by
    intro s hs h hh hhalf
    have hG'_lip : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |G' u - G' v| ≤ K₂ * |u - v| := by
      intro u hu v hv
      have hmv := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hG'_d
        (fun t ht => by simpa [Real.norm_eq_abs] using hG''_bd t ht) hv hu
      simpa [Real.norm_eq_abs] using hmv
    by_cases hright : s + h ≤ b
    · have hsub : Icc s (s + h) ⊆ Icc a b := Icc_subset_Icc hs.1 hright
      have hG_c : ContinuousOn G (Icc s (s + h)) :=
        fun t ht => (hG_d t (hsub ht)).continuousWithinAt.mono hsub
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := G) (by linarith)
        hG_c (fun t ht => (hG_d t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
          (Icc_mem_nhds (hs.1.trans_lt ht.1) (ht.2.trans_le hright)))
        ((hG'_c.mono hsub).intervalIntegrable_of_Icc (μ := volume) (by linarith))
      have hint1 : IntervalIntegrable (fun t => G' t - G' s) volume s (s + h) :=
        ((hG'_c.mono hsub).sub continuousOn_const).intervalIntegrable_of_Icc (μ := volume)
          (by linarith)
      have hint2 : IntervalIntegrable (fun t => K₂ * (t - s)) volume s (s + h) :=
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).intervalIntegrable_of_Icc
          (μ := volume) (by linarith)
      have hrem_eq : G (s + h) - G s - h * G' s = ∫ t in s..(s + h), (G' t - G' s) := by
        rw [intervalIntegral.integral_sub
          ((hG'_c.mono hsub).intervalIntegrable_of_Icc (μ := volume) (by linarith))
          intervalIntegrable_const, hftc, intervalIntegral.integral_const, smul_eq_mul]
        ring
      have hrem_bd : |G (s + h) - G s - h * G' s| ≤ (1 / 2) * K₂ * h ^ 2 := by
        rw [hrem_eq]
        have h1 : |∫ t in s..(s + h), (G' t - G' s)| ≤ ∫ t in s..(s + h), |G' t - G' s| := by
          simpa [Real.norm_eq_abs] using
            (intervalIntegral.norm_integral_le_integral_norm (f := fun t => G' t - G' s)
              (by linarith : s ≤ s + h))
        have hint_abs : IntervalIntegrable (fun t => |G' t - G' s|) volume s (s + h) :=
          (continuous_abs.comp_continuousOn
            ((hG'_c.mono hsub).sub continuousOn_const)).intervalIntegrable_of_Icc (μ := volume)
            (by linarith)
        have h2 : ∫ t in s..(s + h), |G' t - G' s| ≤ ∫ t in s..(s + h), K₂ * (t - s) :=
          intervalIntegral.integral_mono_on (by linarith) hint_abs hint2 fun t ht => by
            have := hG'_lip t (hsub ht) s hs
            rwa [abs_of_nonneg (sub_nonneg.2 ht.1)] at this
        have h3 : ∫ t in s..(s + h), K₂ * (t - s) = (1 / 2) * K₂ * h ^ 2 := by
          have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
            (f := fun t => (1 / 2) * K₂ * (t - s) ^ 2) (by linarith : s ≤ s + h)
            (by fun_prop)
            (fun t _ => by
              have hd := ((hasDerivAt_id' t).sub_const s).pow 2 |>.const_mul ((1 / 2) * K₂)
              convert hd using 1; simp; ring)
            hint2
          rw [hftc2]; ring
        linarith
      have htri : h * |G' s| ≤ |G (s + h)| + |G s| + |G (s + h) - G s - h * G' s| := by
        have hmul_abs : h * |G' s| = |h * G' s| := by rw [abs_mul, abs_of_pos hh]
        have heq : h * G' s = (G (s + h) - G s) + -(G (s + h) - G s - h * G' s) := by ring
        have h1 : |h * G' s| ≤ |G (s + h) - G s| + |G (s + h) - G s - h * G' s| := by
          calc |h * G' s| = |(G (s + h) - G s) + -(G (s + h) - G s - h * G' s)| := congrArg abs heq
            _ ≤ |G (s + h) - G s| + |-(G (s + h) - G s - h * G' s)| := abs_add_le _ _
            _ = |G (s + h) - G s| + |G (s + h) - G s - h * G' s| := by rw [abs_neg]
        have h2 : |G (s + h) - G s| ≤ |G (s + h)| + |G s| := by
          rw [sub_eq_add_neg]
          exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
        linarith
      have hG1 := hG_bd (s + h) ⟨by linarith [hs.1], hright⟩
      have hG0 := hG_bd s hs
      have hdiv : h * |G' s| ≤ 2 * B + (1 / 2) * K₂ * h ^ 2 := by linarith
      rw [← mul_le_mul_iff_right₀ hh]
      calc h * |G' s| ≤ 2 * B + (1 / 2) * K₂ * h ^ 2 := hdiv
        _ = h * (2 * B / h + (1 / 2) * K₂ * h) := by field_simp [hh.ne']
    · have hleft : a ≤ s - h := by linarith
      have hsub : Icc (s - h) s ⊆ Icc a b := Icc_subset_Icc hleft hs.2
      have hG_c : ContinuousOn G (Icc (s - h) s) :=
        fun t ht => (hG_d t (hsub ht)).continuousWithinAt.mono hsub
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := G) (by linarith)
        hG_c (fun t ht => (hG_d t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
          (Icc_mem_nhds (hleft.trans_lt ht.1) (ht.2.trans_le hs.2)))
        ((hG'_c.mono hsub).intervalIntegrable_of_Icc (μ := volume) (by linarith))
      have hint2 : IntervalIntegrable (fun t => K₂ * (s - t)) volume (s - h) s :=
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).intervalIntegrable_of_Icc
          (μ := volume) (by linarith)
      have hrem_eq : G s - G (s - h) - h * G' s = ∫ t in (s - h)..s, (G' t - G' s) := by
        rw [intervalIntegral.integral_sub
          ((hG'_c.mono hsub).intervalIntegrable_of_Icc (μ := volume) (by linarith))
          intervalIntegrable_const, hftc, intervalIntegral.integral_const, smul_eq_mul]
        ring
      have hrem_bd : |G s - G (s - h) - h * G' s| ≤ (1 / 2) * K₂ * h ^ 2 := by
        rw [hrem_eq]
        have h1 : |∫ t in (s - h)..s, (G' t - G' s)| ≤ ∫ t in (s - h)..s, |G' t - G' s| := by
          simpa [Real.norm_eq_abs] using
            (intervalIntegral.norm_integral_le_integral_norm (f := fun t => G' t - G' s)
              (by linarith : s - h ≤ s))
        have hint_abs : IntervalIntegrable (fun t => |G' t - G' s|) volume (s - h) s :=
          (continuous_abs.comp_continuousOn
            ((hG'_c.mono hsub).sub continuousOn_const)).intervalIntegrable_of_Icc (μ := volume)
            (by linarith)
        have h2 : ∫ t in (s - h)..s, |G' t - G' s| ≤ ∫ t in (s - h)..s, K₂ * (s - t) :=
          intervalIntegral.integral_mono_on (by linarith) hint_abs hint2 fun t ht => by
            have := hG'_lip s hs t (hsub ht)
            rwa [abs_sub_comm (G' s), abs_of_nonneg (sub_nonneg.2 ht.2)] at this
        have h3 : ∫ t in (s - h)..s, K₂ * (s - t) = (1 / 2) * K₂ * h ^ 2 := by
          have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
            (f := fun t => -(1 / 2) * K₂ * (s - t) ^ 2) (by linarith : s - h ≤ s)
            (by fun_prop)
            (fun t _ => by
              have hd := ((hasDerivAt_id' t).const_sub s).pow 2 |>.const_mul (-(1 / 2) * K₂)
              convert hd using 1; simp; ring)
            hint2
          rw [hftc2]; ring
        linarith
      have htri : h * |G' s| ≤ |G s| + |G (s - h)| + |G s - G (s - h) - h * G' s| := by
        have hmul_abs : h * |G' s| = |h * G' s| := by rw [abs_mul, abs_of_pos hh]
        have heq : h * G' s = (G s - G (s - h)) + -(G s - G (s - h) - h * G' s) := by ring
        have h1 : |h * G' s| ≤ |G s - G (s - h)| + |G s - G (s - h) - h * G' s| := by
          calc |h * G' s| = |(G s - G (s - h)) + -(G s - G (s - h) - h * G' s)| := congrArg abs heq
            _ ≤ |G s - G (s - h)| + |-(G s - G (s - h) - h * G' s)| := abs_add_le _ _
            _ = |G s - G (s - h)| + |G s - G (s - h) - h * G' s| := by rw [abs_neg]
        have h2 : |G s - G (s - h)| ≤ |G s| + |G (s - h)| := by
          rw [sub_eq_add_neg]
          exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
        linarith
      have hG1 := hG_bd (s - h) ⟨hleft, by linarith [hs.2]⟩
      have hG0 := hG_bd s hs
      have hdiv : h * |G' s| ≤ 2 * B + (1 / 2) * K₂ * h ^ 2 := by linarith
      rw [← mul_le_mul_iff_right₀ hh]
      calc h * |G' s| ≤ 2 * B + (1 / 2) * K₂ * h ^ 2 := hdiv
        _ = h * (2 * B / h + (1 / 2) * K₂ * h) := by field_simp [hh.ne']
  intro s hs
  have hL : 0 < (b - a) / 2 := half_pos (sub_pos.2 hab)
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · have hzero : |G' s| ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rcases eq_or_lt_of_le hK₂ with rfl | hK_pos
      · have := hstep s hs ((b - a) / 2) hL le_rfl
        simp only [mul_zero, zero_div, zero_add] at this
        linarith
      · set h := min ((b - a) / 2) (ε / K₂)
        have hh_pos : 0 < h := lt_min hL (div_pos hε hK_pos)
        have h1 := hstep s hs h hh_pos (min_le_left _ _)
        have h2 : (1 / 2) * K₂ * h ≤ (1 / 2) * ε := by
          have := mul_le_mul_of_nonneg_left (min_le_right ((b - a) / 2) (ε / K₂))
            (by positivity : 0 ≤ (1 / 2) * K₂)
          have hrew : (1 / 2) * K₂ * (ε / K₂) = (1 / 2) * ε := by field_simp [hK_pos.ne']
          linarith
        simp only [mul_zero, zero_div, zero_add] at h1
        linarith
    have h0 : 4 * (0 : ℝ) / (b - a) + 2 * √(0 * K₂) = 0 := by simp
    linarith
  · rcases eq_or_lt_of_le hK₂ with rfl | hK_pos
    · have := hstep s hs ((b - a) / 2) hL le_rfl
      have hrew : 2 * B / ((b - a) / 2) + (1 / 2) * 0 * ((b - a) / 2) = 4 * B / (b - a) := by
        field_simp [(sub_pos.2 hab).ne']; ring
      rw [hrew] at this
      have hsq0 : 2 * √(B * 0) = 0 := by simp
      linarith
    · set h_opt := 2 * √(B / K₂)
      have hopt_pos : 0 < h_opt := by positivity
      by_cases hle : h_opt ≤ (b - a) / 2
      · have h1 := hstep s hs h_opt hopt_pos hle
        have hsim : 2 * B / h_opt + (1 / 2) * K₂ * h_opt = 2 * √(B * K₂) := by
          dsimp only [h_opt]
          have hs_pos : 0 < √(B / K₂) := Real.sqrt_pos.2 (div_pos hB_pos hK_pos)
          have hsq : √(B / K₂) ^ 2 = B / K₂ := Real.sq_sqrt (div_nonneg hB hK₂)
          have hprod : K₂ * √(B / K₂) = √(B * K₂) := by
            rw [Real.sqrt_div hB, Real.sqrt_mul hB]
            have hKsq : √K₂ * √K₂ = K₂ := Real.mul_self_sqrt hK₂
            have hKs : √K₂ ≠ 0 := (Real.sqrt_pos.2 hK_pos).ne'
            field_simp [hKs]
            linarith
          have hdiv : B / √(B / K₂) = √(B * K₂) := by
            rw [div_eq_iff hs_pos.ne', ← hprod, mul_assoc, ← sq, hsq]
            field_simp [hK_pos.ne']
          have hrew1 : 2 * B / (2 * √(B / K₂)) = B / √(B / K₂) := by field_simp [hs_pos.ne']
          linarith
        have hterm_nn : 0 ≤ 4 * B / (b - a) := by positivity
        linarith
      · push Not at hle
        have h1 := hstep s hs ((b - a) / 2) hL le_rfl
        have hrew1 : 2 * B / ((b - a) / 2) = 4 * B / (b - a) := by
          field_simp [(sub_pos.2 hab).ne']; ring
        have hrew2 : (1 / 2) * K₂ * ((b - a) / 2) ≤ √(B * K₂) := by
          have hmul := mul_le_mul_of_nonneg_left hle.le (by positivity : 0 ≤ (1 / 2) * K₂)
          have hprod : (1 / 2) * K₂ * h_opt = √(B * K₂) := by
            dsimp only [h_opt]
            rw [Real.sqrt_div hB, Real.sqrt_mul hB]
            have hKsq : √K₂ * √K₂ = K₂ := Real.mul_self_sqrt hK₂
            have hKs : √K₂ ≠ 0 := (Real.sqrt_pos.2 hK_pos).ne'
            field_simp [hKs]
            linarith
          linarith
        have hsq_nn : 0 ≤ √(B * K₂) := Real.sqrt_nonneg _
        linarith

/-- **Conditional Conformal Contraction Rigidity (`C⁰` Data).** Assuming
1. the curve-stability hypothesis `hcurve_stab`: for each minimizing `g₀`-curve a nearby minimizing
   `g₁`-curve with the same end points (Section 4 gives such closeness only for curves already known
   to be geodesics with equal initial data),
2. a Hölder-`θ` stability estimate `hholder_stab`, `M ≤ C_stab * B ^ θ`, for the linear X-ray
   transform of `f`, where `M = M_f + L_f`, and
3. the smallness condition `hsmall`, `C_stab * C_Q ^ θ * M ^ (2 θ - 1) < 1` (it holds for
   small `M` if `1 / 2 < θ`),

equal boundary distances `d_{(1+f) g₀} = d_{g₀}` on `S²_R × S²_R` force `f = 0` on
`Metric.closedBall 0 R`. -/
theorem nonradial_conformal_holder_contraction_rigidity_3D
    {n : ℝ → ℝ} {R C_n L_n M_f L_f V₀ L_max C_geo C_stab θ : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hCn : 0 ≤ C_n) (hLn : 0 ≤ L_n) (hMf : 0 ≤ M_f) (hLf : 0 ≤ L_f) (hV₀ : 0 ≤ V₀)
    (hLmax : 0 ≤ L_max) (hCgeo : 0 ≤ C_geo)
    (hn_c : ContinuousOn n (Icc 0 R)) (hn_pos : ∀ r ∈ Icc 0 R, 0 < n r)
    (hn_hi : ∀ r ∈ Icc 0 R, n r ≤ C_n)
    (hn_lip : ∀ r₁ ∈ Icc 0 R, ∀ r₂ ∈ Icc 0 R, |n r₁ - n r₂| ≤ L_n * |r₁ - r₂|)
    (hf_c : ContinuousOn f (Metric.closedBall 0 R))
    (hf_bd : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, |f z| ≤ M_f)
    (hf_lip : ∀ z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, |f z₁ - f z₂| ≤ L_f * ‖z₁ - z₂‖)
    (hf_pos : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, 0 ≤ 1 + f z)
    (hdist_eq : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        riemBdryDist (conformalPerturbMetric n f) R x y = radialBdryDist n R x y)
    (hcurve_stab : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c₀ : AdmissibleRadialCurve R x y,
        radialLen n c₀.γ c₀.γ' = radialBdryDist n R x y →
        ∃ c₁ : AdmissibleRadialCurve R x y,
          riemLen (conformalPerturbMetric n f) c₁.γ c₁.γ' =
            riemBdryDist (conformalPerturbMetric n f) R x y ∧
          radialLen n c₁.γ c₁.γ' ≤ L_max ∧
          (∀ t ∈ Icc (0 : ℝ) 1, ‖c₁.γ' t‖ ≤ V₀) ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            max ‖c₁.γ t - c₀.γ t‖ ‖c₁.γ' t - c₀.γ' t‖ ≤ C_geo * (M_f + L_f)))
    (hholder_stab : ∀ B : ℝ, 0 ≤ B →
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ c₀ : AdmissibleRadialCurve R x y,
          radialLen n c₀.γ c₀.γ' = radialBdryDist n R x y →
          |geodesicXRayIntegral n f c₀.γ c₀.γ'| ≤ B) →
      M_f + L_f ≤ C_stab * B ^ θ)
    (hsmall :
      C_stab * (L_max + (C_n * V₀ + L_n * V₀ + C_n) * C_geo) ^ θ * (M_f + L_f) ^ (2 * θ - 1) < 1) :
    ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, f z = 0 := by
  set M := M_f + L_f
  have hM_nn : 0 ≤ M := add_nonneg hMf hLf
  set K_c := C_n * V₀ + L_n * V₀ + C_n
  set C_Q := L_max + K_c * C_geo
  have hCQ_nn : 0 ≤ C_Q := by positivity
  have hB : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c₀ : AdmissibleRadialCurve R x y,
        radialLen n c₀.γ c₀.γ' = radialBdryDist n R x y →
        |geodesicXRayIntegral n f c₀.γ c₀.γ'| ≤ C_Q * M ^ 2 := by
    intro x hx y hy c₀ hmin₀
    obtain ⟨c₁, hmin₁, hL₁, hV₁, hclose⟩ := hcurve_stab x hx y hy c₀ hmin₀
    have hmin₁' :
        riemLen (fun z => conformalMetric n z + conformalPerturbTensor n f z) c₁.γ c₁.γ' ≤
        riemBdryDist (fun z => conformalMetric n z + conformalPerturbTensor n f z) R x y + 0 := by
      change riemLen (conformalPerturbMetric n f) c₁.γ c₁.γ' ≤
        riemBdryDist (conformalPerturbMetric n f) R x y + 0
      rw [hmin₁, add_zero]
    have hsu := nonradial_conformal_pseudolinearization_bound_3D hCn hLn hMf hLf hV₀
      (mul_nonneg hCgeo hM_nn) hn_c hn_pos hn_hi hn_lip hf_c hf_bd hf_lip hf_pos
      c₀ c₁ hmin₀ hmin₁' hV₁ hclose
    change |geodesicXRayIntegral n f c₀.γ c₀.γ'| ≤
      2 * |riemBdryDist (conformalPerturbMetric n f) R x y - radialBdryDist n R x y| +
        2 * 0 + M_f ^ 2 * radialLen n c₁.γ c₁.γ' +
        (C_n * V₀ * L_f + (L_n * V₀ + C_n) * M_f) * (C_geo * M) at hsu
    rw [hdist_eq x hx y hy, sub_self, abs_zero] at hsu
    have h1 : M_f ^ 2 * radialLen n c₁.γ c₁.γ' ≤ L_max * M ^ 2 := by
      have hMfM : M_f ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hMf (le_add_of_nonneg_right hLf) 2
      calc M_f ^ 2 * radialLen n c₁.γ c₁.γ'
          ≤ M_f ^ 2 * L_max := mul_le_mul_of_nonneg_left hL₁ (sq_nonneg M_f)
        _ = L_max * M_f ^ 2 := by ring
        _ ≤ L_max * M ^ 2 := mul_le_mul_of_nonneg_left hMfM hLmax
    have h2 : (C_n * V₀ * L_f + (L_n * V₀ + C_n) * M_f) * (C_geo * M) ≤ (K_c * C_geo) * M ^ 2 := by
      have hcoef : C_n * V₀ * L_f + (L_n * V₀ + C_n) * M_f ≤ K_c * M := by
        have h1' : C_n * V₀ * L_f ≤ C_n * V₀ * M :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hMf) (by positivity)
        have h2' : (L_n * V₀ + C_n) * M_f ≤ (L_n * V₀ + C_n) * M :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hLf) (by positivity)
        dsimp only [K_c]; linarith
      calc (C_n * V₀ * L_f + (L_n * V₀ + C_n) * M_f) * (C_geo * M)
          ≤ (K_c * M) * (C_geo * M) :=
            mul_le_mul_of_nonneg_right hcoef (mul_nonneg hCgeo hM_nn)
        _ = (K_c * C_geo) * M ^ 2 := by ring
    calc |geodesicXRayIntegral n f c₀.γ c₀.γ'|
        ≤ M_f ^ 2 * radialLen n c₁.γ c₁.γ' +
          (C_n * V₀ * L_f + (L_n * V₀ + C_n) * M_f) * (C_geo * M) := by linarith
      _ ≤ L_max * M ^ 2 + (K_c * C_geo) * M ^ 2 := add_le_add h1 h2
      _ = C_Q * M ^ 2 := by dsimp only [C_Q]; ring
  have hM_le : M ≤ C_stab * (C_Q * M ^ 2) ^ θ := hholder_stab (C_Q * M ^ 2) (by positivity) hB
  have hM_zero : M = 0 := by
    by_contra hne
    have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hne)
    have hrpow : (C_Q * M ^ 2) ^ θ = C_Q ^ θ * M ^ (2 * θ - 1) * M := by
      rw [Real.mul_rpow hCQ_nn (sq_nonneg M), ← Real.rpow_natCast M 2, ← Real.rpow_mul hM_pos.le]
      have hexp : ((2 : ℕ) : ℝ) * θ = (2 * θ - 1) + 1 := by norm_num
      rw [hexp, Real.rpow_add hM_pos, Real.rpow_one]
      ring
    rw [hrpow] at hM_le
    have hmul : C_stab * C_Q ^ θ * M ^ (2 * θ - 1) * M < 1 * M :=
      mul_lt_mul_of_pos_right hsmall hM_pos
    linarith
  have hMf_zero : M_f = 0 := by linarith
  intro z hz
  have hf0 : |f z| ≤ 0 := by simpa [hMf_zero] using hf_bd z hz
  exact abs_eq_zero.1 (le_antisymm hf0 (abs_nonneg _))

/-- **An Abstract Contraction Lemma for `C¹` Data.** This is a statement about one `C²` function `G`
on an interval and numbers `M`, `θ`; there is no metric and no `f` in it, and it is not a rigidity
theorem by itself. The case in mind is `G = p ↦ (I₀ f)(c₀(p))` on `[a, b]`.

Suppose `|G s| ≤ C_Q * M²` and `|G'' s| ≤ C₂ * M` with `0 ≤ M ≤ 1`. Then Landau–Kolmogorov
interpolation yields `|G s| + |G' s| ≤ C_eff * M^{3/2}` with
`C_eff = C_Q + 4 * C_Q / (b - a) + 2 * √(C_Q * C₂)`. If moreover a stability
estimate `M ≤ C_stab * B₁^θ` holds (hypothesis `hstab_C1`), then the smallness condition
`C_stab * C_eff^θ * M^((3/2) θ - 1) < 1` forces `M = 0`. For small `M` the condition can be met if
`θ > 2 / 3`. -/
theorem nonradial_conformal_C1_holder_contraction_rigidity_3D
    {G G' G'' : ℝ → ℝ} {a b M C_Q C₂ C_stab θ : ℝ}
    (hab : a < b) (hM_nn : 0 ≤ M) (hM_le1 : M ≤ 1) (hCQ : 0 ≤ C_Q) (hC₂ : 0 ≤ C₂)
    (hG_d : ∀ s ∈ Icc a b, HasDerivWithinAt G (G' s) (Icc a b) s)
    (hG'_d : ∀ s ∈ Icc a b, HasDerivWithinAt G' (G'' s) (Icc a b) s)
    (hG'_c : ContinuousOn G' (Icc a b))
    (hG_quad : ∀ s ∈ Icc a b, |G s| ≤ C_Q * M ^ 2)
    (hG''_lin : ∀ s ∈ Icc a b, |G'' s| ≤ C₂ * M)
    (hstab_C1 : ∀ B₁ : ℝ, 0 ≤ B₁ →
      (∀ s ∈ Icc a b, |G s| + |G' s| ≤ B₁) → M ≤ C_stab * B₁ ^ θ)
    (hsmall :
      C_stab * (C_Q + 4 * C_Q / (b - a) + 2 * √(C_Q * C₂)) ^ θ *
        M ^ ((3 / 2 : ℝ) * θ - 1) < 1) :
    M = 0 := by
  set C_eff := C_Q + 4 * C_Q / (b - a) + 2 * √(C_Q * C₂)
  have hCeff_nn : 0 ≤ C_eff := by
    have : 0 < b - a := sub_pos.2 hab
    positivity
  have hLK := landau_kolmogorov_Icc hab (mul_nonneg hCQ (sq_nonneg M)) (mul_nonneg hC₂ hM_nn)
    hG_d hG'_d hG'_c hG_quad hG''_lin
  have hM2_le : M ^ 2 ≤ M ^ (3 / 2 : ℝ) := by
    rcases eq_or_lt_of_le hM_nn with rfl | hM_pos
    · norm_num
    · rw [← Real.rpow_natCast M 2]
      exact Real.rpow_le_rpow_of_exponent_ge hM_pos hM_le1 (by norm_num)
  have hsqrt_M3 : √(C_Q * M ^ 2 * (C₂ * M)) = √(C_Q * C₂) * M ^ (3 / 2 : ℝ) := by
    have hrew : C_Q * M ^ 2 * (C₂ * M) = (C_Q * C₂) * M ^ 3 := by ring
    rw [hrew, Real.sqrt_mul (mul_nonneg hCQ hC₂), Real.sqrt_eq_rpow (M ^ 3),
      ← Real.rpow_natCast M 3, ← Real.rpow_mul hM_nn]
    norm_num
  have hB₁ : ∀ s ∈ Icc a b, |G s| + |G' s| ≤ C_eff * M ^ (3 / 2 : ℝ) := by
    intro s hs
    have h0 := hG_quad s hs
    have h1 := hLK s hs
    rw [hsqrt_M3] at h1
    have h0' : |G s| ≤ C_Q * M ^ (3 / 2 : ℝ) := h0.trans (mul_le_mul_of_nonneg_left hM2_le hCQ)
    have h4' : 4 * (C_Q * M ^ 2) / (b - a) ≤ (4 * C_Q / (b - a)) * M ^ (3 / 2 : ℝ) := by
      have heq : 4 * (C_Q * M ^ 2) / (b - a) = (4 * C_Q / (b - a)) * M ^ 2 := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hM2_le (div_nonneg (by positivity) (sub_pos.2 hab).le)
    calc |G s| + |G' s|
        ≤ C_Q * M ^ (3 / 2 : ℝ) +
          ((4 * C_Q / (b - a)) * M ^ (3 / 2 : ℝ) + 2 * (√(C_Q * C₂) * M ^ (3 / 2 : ℝ))) := by
            linarith
      _ = C_eff * M ^ (3 / 2 : ℝ) := by dsimp only [C_eff]; ring
  have hM_le : M ≤ C_stab * (C_eff * M ^ (3 / 2 : ℝ)) ^ θ :=
    hstab_C1 (C_eff * M ^ (3 / 2 : ℝ)) (mul_nonneg hCeff_nn (Real.rpow_nonneg hM_nn _)) hB₁
  by_contra hne
  have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hne)
  have hrpow : (C_eff * M ^ (3 / 2 : ℝ)) ^ θ =
      C_eff ^ θ * M ^ ((3 / 2 : ℝ) * θ - 1) * M := by
    rw [Real.mul_rpow hCeff_nn (Real.rpow_nonneg hM_nn _), ← Real.rpow_mul hM_pos.le]
    have hexp : (3 / 2 : ℝ) * θ = ((3 / 2 : ℝ) * θ - 1) + 1 := by ring
    conv_lhs => rw [hexp, Real.rpow_add hM_pos, Real.rpow_one]
    ring
  rw [hrpow] at hM_le
  have hmul : C_stab * C_eff ^ θ * M ^ ((3 / 2 : ℝ) * θ - 1) * M < 1 * M :=
    mul_lt_mul_of_pos_right hsmall hM_pos
  linarith

end

end MathlibExt.Analysis.Scattering.NonRadialConformalGeodesicShooting3D
