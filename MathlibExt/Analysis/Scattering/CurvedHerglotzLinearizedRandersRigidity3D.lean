/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D

/-!
# Curved-Metric 3D Herglotz Linearized Randers–Finsler Boundary Rigidity

Proves **arbitrary-amplitude (non-near-flat) 3D curved-metric linearized Randers–Finsler boundary
rigidity** on any `C²` simple Herglotz radial ball `(B_R, g₀ = n(‖x‖)² |dx|²) ⊂ ℝ³`:

For a 1-parameter family of asymmetric (non-reversible) Randers–Finsler metrics
`F_ε(x, v) = √(n(‖x‖)² ‖v‖² + 2 ε h_x(v, v)) + ε ⟨A(x), v⟩` perturbing the strongly curved
Riemannian background `g₀` by a `C²` symmetric 2-tensor `h` and a `C¹` drift 1-form `A`:

1. **Directed curve reversal & exact even/odd symmetry** (`AdmissibleRadialCurve.reverse`,
   `radialLen_reverse`, `radialBdryDist_symm`, `sym2TensorXRayIntegral_reverse`,
   `oneFormXRayIntegral_reverse`): reversing an admissible `C¹` curve preserves `g₀`-length,
   preserves `radialBdryDist`, keeps `I₂ h` invariant (even), and negates `I₁ A` (odd).
2. **Unconditional nonlinear-to-linear first variation of Randers–Finsler length**
   (`hasDerivAt_randersLen_zero`): for EVERY `C¹` admissible curve `c` in `(B_R, g₀)`—without any
   non-vanishing speed hypothesis `c.γ' t ≠ 0` or origin-avoidance hypothesis—the nonlinear
   Randers–Finsler length `ε ↦ randersLen n h A ε c.γ c.γ'` is differentiable at `ε = 0` with
   exact derivative `I₂ h(c) + I₁ A(c) = randersLinearizedXRay n h A c.γ c.γ'`.
3. **Exact forward gauge kernel (sharpness converse)** (`oneFormXRayIntegral_grad_eq_zero`,
   `randers_gauge_kernel_zero_on_clairaut`): every boundary-vanishing diffeomorphism-plus-potential
   gauge pair `(h, A) = (L_v g₀, ∇φ)` (`v|_{S²_R} = 0`, `φ|_{S²_R} = 0`) produces identically
   vanishing first variation `HasDerivAt (fun ε => randersLen n h A ε c.γ c.γ') 0 0` along every
   minimizing Clairaut geodesic `c` of `(B_R, g₀)`.
4. **Arbitrary-amplitude 3D linearized Randers–Finsler rigidity**
   (`curved_herglotz_linearized_randers_rigidity_3D`,
   `curved_herglotz_nonlinear_randers_stationary_rigidity_3D`,
   `quadIndex_linearized_randers_rigidity_3D_example`): stationary first-order Randers–Finsler
   lengths (equivalently `I₂ h(c) + I₁ A(c) = 0`) along all minimizing curves in `(B_R, g₀)`
   between two points of `Metric.sphere 0 R` (boundary data only) force `h = L_v g₀` on
   `Metric.closedBall 0 R \ {0}` (with `v` `C¹` away from the origin, `v|_{S²_R} = 0`, and
   continuous origin extension `v(x) → v₀`) AND `A = ∇φ` on `Metric.ball 0 R` (with `φ ∈ C¹`,
   `φ|_{S²_R} = 0`, and `curl A = 0`), instantiated on the strongly curved metric
   `n(r) = 1 + 10 r²` (`quadIndex 1 10`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CurvedHerglotzLinearizedRandersRigidity3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ## Section 1: Directed Curve Reversal & Even/Odd Symmetry -/

omit [CompleteSpace V] in
/-- Orientation reversal `t ↦ c.γ (1 - t)` of an admissible `C¹` curve in `B_R`. -/
def reverseCurve {R : ℝ} {x y : V} (c : AdmissibleRadialCurve R x y) :
    AdmissibleRadialCurve R y x where
  γ t := c.γ (1 - t)
  γ' t := -c.γ' (1 - t)
  hasDeriv t ht := by
    have hsub : HasDerivWithinAt (fun s : ℝ => 1 - s) (-1) (Icc 0 1) t := by
      simpa using ((hasDerivAt_id' t).const_sub (1 : ℝ)).hasDerivWithinAt (s := Icc 0 1)
    have hmaps : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
      ⟨sub_nonneg.2 hs.2, by linarith [hs.1]⟩
    have hcomp := (c.hasDeriv (1 - t) (hmaps ht)).scomp t hsub hmaps
    simpa only [Function.comp_def, neg_one_smul] using hcomp
  cont_deriv := by
    have hmaps : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
      ⟨sub_nonneg.2 hs.2, by linarith [hs.1]⟩
    exact (c.cont_deriv.comp (continuous_const.sub continuous_id).continuousOn hmaps).neg
  in_ball t ht := c.in_ball (1 - t) ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩
  start_eq := by simpa using c.end_eq
  end_eq := by simpa using c.start_eq

omit [CompleteSpace V] in
/-- Reversing a curve preserves its radial Riemannian arc length `radialLen n`. -/
theorem radialLen_reverse {n : ℝ → ℝ} {R : ℝ} {x y : V} (c : AdmissibleRadialCurve R x y) :
    radialLen n (reverseCurve c).γ (reverseCurve c).γ' = radialLen n c.γ c.γ' := by
  dsimp only [radialLen, reverseCurve]
  have hcongr : ∫ t in (0 : ℝ)..1, n ‖c.γ (1 - t)‖ * ‖-c.γ' (1 - t)‖ =
      ∫ t in (0 : ℝ)..1, (fun s => n ‖c.γ s‖ * ‖c.γ' s‖) (1 - t) :=
    intervalIntegral.integral_congr fun t _ => by rw [norm_neg]
  rw [hcongr, intervalIntegral.integral_comp_sub_left (fun s => n ‖c.γ s‖ * ‖c.γ' s‖) 1]
  simp only [sub_self, sub_zero]

omit [CompleteSpace V] in
/-- The radial Riemannian boundary distance is symmetric: `d(y, x) = d(x, y)`. -/
theorem radialBdryDist_symm {n : ℝ → ℝ} {R : ℝ} (x y : V) :
    radialBdryDist n R y x = radialBdryDist n R x y := by
  unfold radialBdryDist
  congr 1
  ext L
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨reverseCurve c, radialLen_reverse c⟩
  · rintro ⟨c, rfl⟩
    exact ⟨reverseCurve c, radialLen_reverse c⟩

omit [CompleteSpace V] in
/-- Orientation reversal preserves length-minimizing admissible curves. -/
theorem isMinimizing_reverse {n : ℝ → ℝ} {R : ℝ} {x y : V} {c : AdmissibleRadialCurve R x y}
    (hmin : radialLen n c.γ c.γ' = radialBdryDist n R x y) :
    radialLen n (reverseCurve c).γ (reverseCurve c).γ' = radialBdryDist n R y x := by
  rw [radialLen_reverse, hmin, radialBdryDist_symm]

omit [CompleteSpace V] in
/-- **Evenness of the symmetric 2-tensor X-ray integral:** `I₂ h(c_rev) = I₂ h(c)`. -/
theorem sym2TensorXRayIntegral_reverse {n : ℝ → ℝ} {R : ℝ} {x y : V}
    (h : V → V →L[ℝ] V →L[ℝ] ℝ) (c : AdmissibleRadialCurve R x y) :
    sym2TensorXRayIntegral n h (reverseCurve c).γ (reverseCurve c).γ' =
      sym2TensorXRayIntegral n h c.γ c.γ' := by
  dsimp only [sym2TensorXRayIntegral, reverseCurve]
  have hcongr : ∫ t in (0 : ℝ)..1,
        h (c.γ (1 - t)) (-c.γ' (1 - t)) (-c.γ' (1 - t)) /
          (n ‖c.γ (1 - t)‖ * ‖-c.γ' (1 - t)‖) =
      ∫ t in (0 : ℝ)..1,
        (fun s => h (c.γ s) (c.γ' s) (c.γ' s) / (n ‖c.γ s‖ * ‖c.γ' s‖)) (1 - t) :=
    intervalIntegral.integral_congr fun t _ => by
      simp only [map_neg, neg_apply, neg_neg, norm_neg]
  rw [hcongr, intervalIntegral.integral_comp_sub_left
    (fun s => h (c.γ s) (c.γ' s) (c.γ' s) / (n ‖c.γ s‖ * ‖c.γ' s‖)) 1]
  simp only [sub_self, sub_zero]

omit [CompleteSpace V] in
/-- **Oddness of the 1-form X-ray integral:** `I₁ A(c_rev) = -I₁ A(c)`. -/
theorem oneFormXRayIntegral_reverse {R : ℝ} {x y : V}
    (A : V → V) (c : AdmissibleRadialCurve R x y) :
    oneFormXRayIntegral A (reverseCurve c).γ (reverseCurve c).γ' =
      -oneFormXRayIntegral A c.γ c.γ' := by
  dsimp only [oneFormXRayIntegral, reverseCurve]
  have hcongr : ∫ t in (0 : ℝ)..1, inner ℝ (A (c.γ (1 - t))) (-c.γ' (1 - t)) =
      ∫ t in (0 : ℝ)..1, -(fun s => inner ℝ (A (c.γ s)) (c.γ' s)) (1 - t) :=
    intervalIntegral.integral_congr fun t _ => by rw [inner_neg_right]
  rw [hcongr, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left (fun s => inner ℝ (A (c.γ s)) (c.γ' s)) 1]
  simp only [sub_self, sub_zero]

/-! ## Section 2: Nonlinear Asymmetric Randers–Finsler Length & Exact First Variation -/

omit [CompleteSpace V] in
/-- Nonlinear asymmetric (non-reversible) Randers–Finsler arc-length functional
`L_ε(γ) = ∫₀¹ (√(n(‖γ t‖)² ‖γ' t‖² + 2 ε h(γ t)(γ' t, γ' t)) + ε ⟨A(γ t), γ' t⟩) dt`
for the 1-parameter Randers–Finsler perturbation `(g₀ + 2 ε h, ε A)` of `g₀ = n(‖x‖)² |dx|²`. -/
def randersLen (n : ℝ → ℝ) (h : V → V →L[ℝ] V →L[ℝ] ℝ) (A : V → V) (ε : ℝ)
    (γ γ' : ℝ → V) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    (√(n ‖γ t‖ ^ 2 * ‖γ' t‖ ^ 2 + 2 * ε * h (γ t) (γ' t) (γ' t)) +
      ε * inner ℝ (A (γ t)) (γ' t))

omit [CompleteSpace V] in
/-- Linearized Randers–Finsler geodesic X-ray transform `I_R(h, A)(γ) = I₂ h(γ) + I₁ A(γ)`. -/
def randersLinearizedXRay (n : ℝ → ℝ) (h : V → V →L[ℝ] V →L[ℝ] ℝ) (A : V → V)
    (γ γ' : ℝ → V) : ℝ :=
  sym2TensorXRayIntegral n h γ γ' + oneFormXRayIntegral A γ γ'

omit [CompleteSpace V] in
/-- At `ε = 0`, the Randers–Finsler length reduces to the Riemannian length `radialLen`. -/
theorem randersLen_zero {n : ℝ → ℝ} {R : ℝ} {x y : V}
    (h : V → V →L[ℝ] V →L[ℝ] ℝ) (A : V → V)
    (hnn : ∀ r ∈ Icc 0 R, 0 ≤ n r) (c : AdmissibleRadialCurve R x y) :
    randersLen n h A 0 c.γ c.γ' = radialLen n c.γ c.γ' := by
  dsimp only [randersLen, radialLen]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hn0 : 0 ≤ n ‖c.γ t‖ := hnn ‖c.γ t‖ ⟨norm_nonneg _, c.in_ball t ht⟩
  simp only [mul_zero, zero_mul, add_zero]
  rw [← mul_pow, Real.sqrt_sq (mul_nonneg hn0 (norm_nonneg _))]

omit [CompleteSpace V] in
/-- **Exact non-reversibility of the nonlinear Randers–Finsler length:**
reversing the curve negates the drift 1-form `A ↦ -A`. -/
theorem randersLen_reverse {n : ℝ → ℝ} {R : ℝ} {x y : V}
    (h : V → V →L[ℝ] V →L[ℝ] ℝ) (A : V → V) (ε : ℝ) (c : AdmissibleRadialCurve R x y) :
    randersLen n h A ε (reverseCurve c).γ (reverseCurve c).γ' =
      randersLen n h (fun z => -A z) ε c.γ c.γ' := by
  dsimp only [randersLen, reverseCurve]
  have hcongr : ∫ t in (0 : ℝ)..1,
        (√(n ‖c.γ (1 - t)‖ ^ 2 * ‖-c.γ' (1 - t)‖ ^ 2 +
            2 * ε * h (c.γ (1 - t)) (-c.γ' (1 - t)) (-c.γ' (1 - t))) +
          ε * inner ℝ (A (c.γ (1 - t))) (-c.γ' (1 - t))) =
      ∫ t in (0 : ℝ)..1,
        (fun s => √(n ‖c.γ s‖ ^ 2 * ‖c.γ' s‖ ^ 2 + 2 * ε * h (c.γ s) (c.γ' s) (c.γ' s)) +
          ε * inner ℝ (-A (c.γ s)) (c.γ' s)) (1 - t) :=
    intervalIntegral.integral_congr fun t _ => by
      simp only [norm_neg, map_neg, neg_apply, neg_neg, inner_neg_right, inner_neg_left]
  rw [hcongr, intervalIntegral.integral_comp_sub_left
    (fun s => √(n ‖c.γ s‖ ^ 2 * ‖c.γ' s‖ ^ 2 + 2 * ε * h (c.γ s) (c.γ' s) (c.γ' s)) +
      ε * inner ℝ (-A (c.γ s)) (c.γ' s)) 1]
  simp only [sub_self, sub_zero]

private lemma herglotz_index_lower_bound {n : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R) :
    ∃ c_n : ℝ, 0 < c_n ∧ ∀ r ∈ Icc 0 R, c_n ≤ n r := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos, -, -, -⟩ := hH.exists_rho_deriv_lip
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  have hn_c := hH.simple.cont
  have hn_pos : ∀ r ∈ Ioc 0 R, 0 < n r := fun r hr => by
    have hρpos : 0 < r * n r := by
      have := hm ⟨le_rfl, hR.le⟩ ⟨hr.1.le, hr.2⟩ hr.1; rwa [rho_zero] at this
    exact pos_of_mul_pos_right hρpos hr.1.le
  have hn0_eq : n 0 = ρ' 0 := by
    have hd0 : HasDerivWithinAt (rho n) (n 0) (Icc 0 R) 0 := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      have h1 : Tendsto n (𝓝[Icc 0 R \ {0}] 0) (𝓝 (n 0)) :=
        (hn_c 0 ⟨le_rfl, hR.le⟩).mono_left (nhdsWithin_mono 0 sdiff_subset)
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      simp [slope_def_field, rho, mul_div_cancel_left₀ _ hr.2]
    have hu := uniqueDiffOn_Icc hR 0 ⟨le_rfl, hR.le⟩
    exact (hd0.derivWithin hu).symm.trans ((hρd 0 ⟨le_rfl, hR.le⟩).derivWithin hu)
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 hR.le⟩ hn_c
  have hpos : 0 < n u₀ := by
    rcases eq_or_lt_of_le hu₀.1 with h0 | hgt
    · rw [← h0, hn0_eq]; exact hρ'pos 0 ⟨le_rfl, hR.le⟩
    · exact hn_pos u₀ ⟨hgt, hu₀.2⟩
  exact ⟨n u₀, hpos, fun r hr => hmin hr⟩

private lemma exists_sym2_bound_on_ball {R : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hh_c : ContinuousOn h (Metric.closedBall 0 R)) :
    ∃ Mh : ℝ, 0 ≤ Mh ∧ ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), |h x u w| ≤ Mh * ‖u‖ * ‖w‖ := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let e : Fin 3 → E3 := fun i => EuclideanSpace.single i (1 : ℝ)
  have hcomp : ∀ j l : Fin 3, ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ Metric.closedBall (0 : E3) R, |h x (e j) (e l)| ≤ M := fun j l => by
    have hc : ContinuousOn (fun x : E3 => h x (e j) (e l)) (Metric.closedBall 0 R) :=
      (hh_c.clm_apply (continuousOn_const (c := e j))).clm_apply (continuousOn_const (c := e l))
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn hc
    exact ⟨max M 0, le_max_right _ _, fun x hx =>
      le_trans (by simpa [Real.norm_eq_abs] using hM x hx) (le_max_left _ _)⟩
  choose M hM_nn hM using hcomp
  refine ⟨∑ j : Fin 3, ∑ l : Fin 3, M j l,
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => hM_nn j l, fun x hx u w => ?_⟩
  have hexp : h x u w = ∑ j : Fin 3, ∑ l : Fin 3,
      inner ℝ (e j) u * inner ℝ (e l) w * h x (e j) (e l) := by
    have hu : u = ∑ j : Fin 3, inner ℝ (e j) u • e j := by
      dsimp only [e, E3]
      simp only [EuclideanSpace.inner_single_left, one_mul, conj_trivial]
      ext k
      change u.ofLp k = (∑ j : Fin 3, u.ofLp j • EuclideanSpace.single j (1 : ℝ)).ofLp k
      simp [Finset.sum_apply, Pi.single_apply]
    have hw : w = ∑ l : Fin 3, inner ℝ (e l) w • e l := by
      dsimp only [e, E3]
      simp only [EuclideanSpace.inner_single_left, one_mul, conj_trivial]
      ext k
      change w.ofLp k = (∑ l : Fin 3, w.ofLp l • EuclideanSpace.single l (1 : ℝ)).ofLp k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu, hw]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hexp]
  have h1 := Finset.abs_sum_le_sum_abs
    (fun j : Fin 3 => ∑ l : Fin 3, inner ℝ (e j) u * inner ℝ (e l) w * h x (e j) (e l))
    Finset.univ
  have h2 : ∑ j : Fin 3, |∑ l : Fin 3,
        inner ℝ (e j) u * inner ℝ (e l) w * h x (e j) (e l)| ≤
      ∑ j : Fin 3, ∑ l : Fin 3, M j l * ‖u‖ * ‖w‖ := by
    refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun l _ => ?_
    have hej : ‖e j‖ = 1 := by
      dsimp only [e]; rw [PiLp.norm_single, Real.norm_of_nonneg zero_le_one]
    have hel : ‖e l‖ = 1 := by
      dsimp only [e]; rw [PiLp.norm_single, Real.norm_of_nonneg zero_le_one]
    have hiu : |inner ℝ (e j) u| ≤ ‖u‖ := by
      simpa [hej] using abs_real_inner_le_norm (e j) u
    have hiw : |inner ℝ (e l) w| ≤ ‖w‖ := by
      simpa [hel] using abs_real_inner_le_norm (e l) w
    rw [abs_mul, abs_mul]
    calc |inner ℝ (e j) u| * |inner ℝ (e l) w| * |h x (e j) (e l)|
        ≤ ‖u‖ * ‖w‖ * M j l :=
          mul_le_mul (mul_le_mul hiu hiw (abs_nonneg _) (norm_nonneg _)) (hM j l x hx)
            (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = M j l * ‖u‖ * ‖w‖ := by ring
  refine h1.trans (h2.trans_eq ?_)
  simp_rw [← Finset.sum_mul]

/-- **Unconditional exact first variation of the nonlinear asymmetric Randers–Finsler length:**
for ANY `C²` simple Herglotz radial index `n` on `B_R ⊂ ℝ³`, continuous 2-tensor `h`, continuous
drift 1-form `A`, and ANY `C¹` admissible curve `c : AdmissibleRadialCurve R x y` (with NO
non-vanishing speed or origin-avoidance restriction!), `ε ↦ randersLen n h A ε c.γ c.γ'` has exact
derivative `randersLinearizedXRay n h A c.γ c.γ' = I₂ h(c) + I₁ A(c)` at `ε = 0`. -/
theorem hasDerivAt_randersLen_zero {n : ℝ → ℝ} {R : ℝ}
    {x y : EuclideanSpace ℝ (Fin 3)}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hh_c : ContinuousOn h (Metric.closedBall 0 R))
    (hA_c : ContinuousOn A (Metric.closedBall 0 R))
    (c : AdmissibleRadialCurve R x y) :
    HasDerivAt (fun ε : ℝ => randersLen n h A ε c.γ c.γ')
      (randersLinearizedXRay n h A c.γ c.γ') 0 := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  have hn_c := hH.simple.cont
  obtain ⟨c_n, hcn_pos, hcn_le⟩ := herglotz_index_lower_bound hR hH
  obtain ⟨Mh, hMh_nn, hMh⟩ := exists_sym2_bound_on_ball hh_c
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hγ_maps : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R) := fun t ht =>
    Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht)
  obtain ⟨MA, hMA⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn hA_c
  have hMA_nn : 0 ≤ max MA 0 := le_max_right _ _
  let M_A := max MA 0
  have hA_bd : ∀ z ∈ Metric.closedBall (0 : E3) R, ‖A z‖ ≤ M_A := fun z hz =>
    (hMA z hz).trans (le_max_left _ _)
  obtain ⟨Mγ', hMγ'⟩ := isCompact_Icc.exists_bound_of_continuousOn c.cont_deriv.norm
  have hMγ'_nn : 0 ≤ Mγ' := (norm_nonneg _).trans (hMγ' 0 ⟨le_rfl, zero_le_one⟩)
  have hγ'_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖c.γ' t‖ ≤ Mγ' := fun t ht => by
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hMγ' t ht
  let F : ℝ → ℝ → ℝ := fun ε t =>
    √(n ‖c.γ t‖ ^ 2 * ‖c.γ' t‖ ^ 2 + 2 * ε * h (c.γ t) (c.γ' t) (c.γ' t)) +
      ε * inner ℝ (A (c.γ t)) (c.γ' t)
  let F' : ℝ → ℝ → ℝ := fun ε t =>
    h (c.γ t) (c.γ' t) (c.γ' t) /
        √(n ‖c.γ t‖ ^ 2 * ‖c.γ' t‖ ^ 2 + 2 * ε * h (c.γ t) (c.γ' t) (c.γ' t)) +
      inner ℝ (A (c.γ t)) (c.γ' t)
  let δ : ℝ := c_n ^ 2 / (4 * (Mh + 1))
  have hδ_pos : 0 < δ := div_pos (pow_pos hcn_pos 2) (by positivity)
  let B : ℝ := (√2 * Mh / c_n + M_A) * Mγ'
  have hB_nn : 0 ≤ B := by positivity
  have hrad_ge : ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ t ∈ Icc (0 : ℝ) 1,
      (c_n ^ 2 / 2) * ‖c.γ' t‖ ^ 2 ≤
        n ‖c.γ t‖ ^ 2 * ‖c.γ' t‖ ^ 2 + 2 * ε * h (c.γ t) (c.γ' t) (c.γ' t) := by
    intro ε hε t ht
    have hε_lt : |ε| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hε
    have hnt : c_n ≤ n ‖c.γ t‖ := hcn_le ‖c.γ t‖ ⟨norm_nonneg _, c.in_ball t ht⟩
    have hn_sq : c_n ^ 2 ≤ n ‖c.γ t‖ ^ 2 := by nlinarith
    have hh_t : |h (c.γ t) (c.γ' t) (c.γ' t)| ≤ Mh * ‖c.γ' t‖ ^ 2 := by
      have := hMh (c.γ t) (hγ_maps ht) (c.γ' t) (c.γ' t)
      linarith [show Mh * ‖c.γ' t‖ * ‖c.γ' t‖ = Mh * ‖c.γ' t‖ ^ 2 by ring]
    have hpert : |2 * ε * h (c.γ t) (c.γ' t) (c.γ' t)| ≤ (c_n ^ 2 / 2) * ‖c.γ' t‖ ^ 2 := by
      rw [abs_mul, abs_mul, abs_two]
      have h1 : 2 * |ε| * |h (c.γ t) (c.γ' t) (c.γ' t)| ≤ 2 * δ * (Mh * ‖c.γ' t‖ ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hε_lt.le zero_le_two) hh_t
          (abs_nonneg _) (by positivity)
      have h2 : 2 * δ * Mh ≤ c_n ^ 2 / 2 := by
        dsimp only [δ]
        have hM1 : 0 < Mh + 1 := by positivity
        rw [show 2 * (c_n ^ 2 / (4 * (Mh + 1))) * Mh =
          (c_n ^ 2 / 2) * (Mh / (Mh + 1)) by field_simp [hM1.ne']; ring]
        exact mul_le_of_le_one_right (by positivity) ((div_le_one hM1).2 (by linarith))
      calc 2 * |ε| * |h (c.γ t) (c.γ' t) (c.γ' t)|
          ≤ 2 * δ * (Mh * ‖c.γ' t‖ ^ 2) := h1
        _ = (2 * δ * Mh) * ‖c.γ' t‖ ^ 2 := by ring
        _ ≤ (c_n ^ 2 / 2) * ‖c.γ' t‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    have hlow : -((c_n ^ 2 / 2) * ‖c.γ' t‖ ^ 2) ≤ 2 * ε * h (c.γ t) (c.γ' t) (c.γ' t) :=
      (abs_le.1 hpert).1
    have hmain : c_n ^ 2 * ‖c.γ' t‖ ^ 2 ≤ n ‖c.γ t‖ ^ 2 * ‖c.γ' t‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hn_sq (sq_nonneg _)
    linarith
  have hF_cont : ∀ ε : ℝ, ContinuousOn (F ε) (Icc 0 1) := fun ε => by
    have h1 : ContinuousOn (fun t => n ‖c.γ t‖ ^ 2 * ‖c.γ' t‖ ^ 2) (Icc 0 1) :=
      ((hn_c.comp hγ_c.norm fun t ht => ⟨norm_nonneg _, c.in_ball t ht⟩).pow 2).mul
        (c.cont_deriv.norm.pow 2)
    have h2 : ContinuousOn (fun t => 2 * ε * h (c.γ t) (c.γ' t) (c.γ' t)) (Icc 0 1) :=
      continuousOn_const.mul
        (((hh_c.comp hγ_c hγ_maps).clm_apply c.cont_deriv).clm_apply c.cont_deriv)
    have h3 : ContinuousOn (fun t => ε * inner ℝ (A (c.γ t)) (c.γ' t)) (Icc 0 1) :=
      continuousOn_const.mul (ContinuousOn.inner (𝕜 := ℝ) (hA_c.comp hγ_c hγ_maps) c.cont_deriv)
    exact ((h1.add h2).sqrt).add h3
  have hF'_meas : AEStronglyMeasurable (F' 0) (volume.restrict (uIoc 0 1)) := by
    rw [uIoc_of_le zero_le_one]
    have hnum_c : ContinuousOn (fun t => h (c.γ t) (c.γ' t) (c.γ' t)) (Icc 0 1) :=
      ((hh_c.comp hγ_c hγ_maps).clm_apply c.cont_deriv).clm_apply c.cont_deriv
    have hden_c : ContinuousOn
        (fun t => √(n ‖c.γ t‖ ^ 2 * ‖c.γ' t‖ ^ 2 + 2 * 0 * h (c.γ t) (c.γ' t) (c.γ' t)))
        (Icc 0 1) :=
      (((hn_c.comp hγ_c.norm fun t ht => ⟨norm_nonneg _, c.in_ball t ht⟩).pow 2).mul
        (c.cont_deriv.norm.pow 2) |>.add (continuousOn_const.mul hnum_c)).sqrt
    have hA_t : ContinuousOn (fun t => inner ℝ (A (c.γ t)) (c.γ' t)) (Icc 0 1) :=
      ContinuousOn.inner (𝕜 := ℝ) (hA_c.comp hγ_c hγ_maps) c.cont_deriv
    exact ((((hnum_c.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc).div
        ((hden_c.mono Ioc_subset_Icc_self).aemeasurable
          measurableSet_Ioc)).aestronglyMeasurable).add
      ((hA_t.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
  have hF'_bd : ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ t ∈ Icc (0 : ℝ) 1, ‖F' ε t‖ ≤ B := by
    intro ε hε t ht
    rw [Real.norm_eq_abs]
    have hA_term : |inner ℝ (A (c.γ t)) (c.γ' t)| ≤ M_A * Mγ' := by
      calc |inner ℝ (A (c.γ t)) (c.γ' t)| ≤ ‖A (c.γ t)‖ * ‖c.γ' t‖ := abs_real_inner_le_norm _ _
        _ ≤ M_A * Mγ' := mul_le_mul (hA_bd _ (hγ_maps ht)) (hγ'_bd t ht) (norm_nonneg _) hMA_nn
    by_cases h0 : c.γ' t = 0
    · dsimp only [F']
      simp only [h0, map_zero, norm_zero, sq, mul_zero, add_zero, Real.sqrt_zero, div_zero,
        inner_zero_right, abs_zero]
      exact hB_nn
    · have hng : 0 < ‖c.γ' t‖ := norm_pos_iff.2 h0
      have hge := hrad_ge ε hε t ht
      have hrad_pos : 0 < n ‖c.γ t‖ ^ 2 * ‖c.γ' t‖ ^ 2 + 2 * ε * h (c.γ t) (c.γ' t) (c.γ' t) :=
        lt_of_lt_of_le (by positivity) hge
      have hsqrt_ge : c_n / √2 * ‖c.γ' t‖ ≤
          √(n ‖c.γ t‖ ^ 2 * ‖c.γ' t‖ ^ 2 + 2 * ε * h (c.γ t) (c.γ' t) (c.γ' t)) := by
        have hlhs : √((c_n ^ 2 / 2) * ‖c.γ' t‖ ^ 2) = c_n / √2 * ‖c.γ' t‖ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg _),
            Real.sqrt_sq hcn_pos.le, Real.sqrt_sq hng.le]
        rw [← hlhs]
        exact Real.sqrt_le_sqrt hge
      have hh_term : |h (c.γ t) (c.γ' t) (c.γ' t) /
            √(n ‖c.γ t‖ ^ 2 * ‖c.γ' t‖ ^ 2 + 2 * ε * h (c.γ t) (c.γ' t) (c.γ' t))| ≤
          (√2 * Mh / c_n) * Mγ' := by
        rw [abs_div, abs_of_pos (Real.sqrt_pos.2 hrad_pos)]
        have hhh : |h (c.γ t) (c.γ' t) (c.γ' t)| ≤ Mh * ‖c.γ' t‖ * ‖c.γ' t‖ :=
          hMh (c.γ t) (hγ_maps ht) (c.γ' t) (c.γ' t)
        calc |h (c.γ t) (c.γ' t) (c.γ' t)| /
              √(n ‖c.γ t‖ ^ 2 * ‖c.γ' t‖ ^ 2 + 2 * ε * h (c.γ t) (c.γ' t) (c.γ' t))
            ≤ (Mh * ‖c.γ' t‖ * ‖c.γ' t‖) / (c_n / √2 * ‖c.γ' t‖) :=
              div_le_div₀ (by positivity) hhh (by positivity) hsqrt_ge
          _ = (√2 * Mh / c_n) * ‖c.γ' t‖ := by
              field_simp [hng.ne', hcn_pos.ne', (Real.sqrt_pos.2 two_pos).ne']
          _ ≤ (√2 * Mh / c_n) * Mγ' :=
              mul_le_mul_of_nonneg_left (hγ'_bd t ht) (by positivity)
      dsimp only [F']
      calc |h (c.γ t) (c.γ' t) (c.γ' t) /
              √(n ‖c.γ t‖ ^ 2 * ‖c.γ' t‖ ^ 2 + 2 * ε * h (c.γ t) (c.γ' t) (c.γ' t)) +
            inner ℝ (A (c.γ t)) (c.γ' t)|
          ≤ |h (c.γ t) (c.γ' t) (c.γ' t) /
              √(n ‖c.γ t‖ ^ 2 * ‖c.γ' t‖ ^ 2 + 2 * ε * h (c.γ t) (c.γ' t) (c.γ' t))| +
            |inner ℝ (A (c.γ t)) (c.γ' t)| := abs_add_le _ _
        _ ≤ (√2 * Mh / c_n) * Mγ' + M_A * Mγ' := add_le_add hh_term hA_term
        _ = B := by dsimp only [B]; ring
  have hF_deriv : ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun x => F x t) (F' ε t) ε := by
    intro ε hε t ht
    by_cases h0 : c.γ' t = 0
    · have hfun : (fun x : ℝ => F x t) = fun _ => (0 : ℝ) := by
        ext x; dsimp only [F]; simp [h0]
      have hval : F' ε t = 0 := by dsimp only [F']; simp [h0]
      rw [hfun, hval]; exact hasDerivAt_const ε (0 : ℝ)
    · have hng : 0 < ‖c.γ' t‖ := norm_pos_iff.2 h0
      have hrad_pos : 0 < n ‖c.γ t‖ ^ 2 * ‖c.γ' t‖ ^ 2 + 2 * ε * h (c.γ t) (c.γ' t) (c.γ' t) :=
        lt_of_lt_of_le (by positivity) (hrad_ge ε hε t ht)
      have hlin : HasDerivAt
          (fun x : ℝ => n ‖c.γ t‖ ^ 2 * ‖c.γ' t‖ ^ 2 + 2 * x * h (c.γ t) (c.γ' t) (c.γ' t))
          (2 * h (c.γ t) (c.γ' t) (c.γ' t)) ε := by
        have h1 := ((hasDerivAt_id' ε).const_mul 2).mul_const (h (c.γ t) (c.γ' t) (c.γ' t))
        simpa [mul_assoc] using h1.const_add (n ‖c.γ t‖ ^ 2 * ‖c.γ' t‖ ^ 2)
      have hsq : HasDerivAt
          (fun x : ℝ => √(n ‖c.γ t‖ ^ 2 * ‖c.γ' t‖ ^ 2 + 2 * x * h (c.γ t) (c.γ' t) (c.γ' t)))
          (h (c.γ t) (c.γ' t) (c.γ' t) /
            √(n ‖c.γ t‖ ^ 2 * ‖c.γ' t‖ ^ 2 + 2 * ε * h (c.γ t) (c.γ' t) (c.γ' t))) ε := by
        refine (hlin.sqrt hrad_pos.ne').congr_deriv ?_
        have hsne : √(n ‖c.γ t‖ ^ 2 * ‖c.γ' t‖ ^ 2 + 2 * ε * h (c.γ t) (c.γ' t) (c.γ' t)) ≠ 0 :=
          (Real.sqrt_pos.2 hrad_pos).ne'
        field_simp [hsne]
      have hdrift : HasDerivAt (fun x : ℝ => x * inner ℝ (A (c.γ t)) (c.γ' t))
          (inner ℝ (A (c.γ t)) (c.γ' t)) ε := by
        simpa using (hasDerivAt_id' ε).mul_const (inner ℝ (A (c.γ t)) (c.γ' t))
      exact hsq.add hdrift
  have hdiff := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 hδ_pos)
    (Filter.Eventually.of_forall fun ε =>
      ((hF_cont ε).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
        |>.mono_set (by rw [uIoc_of_le zero_le_one]))
    ((hF_cont 0).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    hF'_meas
    (Filter.Eventually.of_forall fun t ht ε hε => by
      rw [uIoc_of_le zero_le_one] at ht
      exact hF'_bd ε hε t (Ioc_subset_Icc_self ht))
    (intervalIntegrable_const (μ := volume) (c := B))
    (Filter.Eventually.of_forall fun t ht ε hε => by
      rw [uIoc_of_le zero_le_one] at ht
      exact hF_deriv ε hε t (Ioc_subset_Icc_self ht))).2
  refine hdiff.congr_deriv ?_
  have hint1 : IntervalIntegrable
      (fun t => h (c.γ t) (c.γ' t) (c.γ' t) / (n ‖c.γ t‖ * ‖c.γ' t‖)) volume 0 1 := by
    have hmeas1 : AEStronglyMeasurable
        (fun t => h (c.γ t) (c.γ' t) (c.γ' t) / (n ‖c.γ t‖ * ‖c.γ' t‖))
        (volume.restrict (Ioc 0 1)) := by
      have hnum_c : ContinuousOn (fun t => h (c.γ t) (c.γ' t) (c.γ' t)) (Icc 0 1) :=
        ((hh_c.comp hγ_c hγ_maps).clm_apply c.cont_deriv).clm_apply c.cont_deriv
      have hden_c : ContinuousOn (fun t => n ‖c.γ t‖ * ‖c.γ' t‖) (Icc 0 1) :=
        (hn_c.comp hγ_c.norm fun t ht => ⟨norm_nonneg _, c.in_ball t ht⟩).mul c.cont_deriv.norm
      exact (((hnum_c.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc).div
        ((hden_c.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc)).aestronglyMeasurable
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 ?_
    refine Integrable.mono' (integrableOn_const (C := Mh * Mγ' / c_n)
      (hs := measure_Ioc_lt_top.ne)) hmeas1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htI := Ioc_subset_Icc_self ht
    by_cases h0 : c.γ' t = 0
    · simp only [h0, map_zero, norm_zero, mul_zero, div_zero]
      positivity
    · have hng : 0 < ‖c.γ' t‖ := norm_pos_iff.2 h0
      have hnt : c_n ≤ n ‖c.γ t‖ := hcn_le ‖c.γ t‖ ⟨norm_nonneg _, c.in_ball t htI⟩
      have hnt_pos : 0 < n ‖c.γ t‖ := hcn_pos.trans_le hnt
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hnt_pos hng)]
      calc |h (c.γ t) (c.γ' t) (c.γ' t)| / (n ‖c.γ t‖ * ‖c.γ' t‖)
          ≤ (Mh * ‖c.γ' t‖ * ‖c.γ' t‖) / (c_n * ‖c.γ' t‖) :=
            div_le_div₀ (by positivity) (hMh (c.γ t) (hγ_maps htI) (c.γ' t) (c.γ' t))
              (mul_pos hcn_pos hng) (mul_le_mul_of_nonneg_right hnt hng.le)
        _ = Mh * ‖c.γ' t‖ / c_n := by field_simp [hng.ne', hcn_pos.ne']
        _ ≤ Mh * Mγ' / c_n := by gcongr; exact hγ'_bd t htI
  have hint2 : IntervalIntegrable (fun t => inner ℝ (A (c.γ t)) (c.γ' t)) volume 0 1 :=
    (ContinuousOn.inner (𝕜 := ℝ) (hA_c.comp hγ_c hγ_maps) c.cont_deriv).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
  have heq_f : ∫ t in (0 : ℝ)..1, F' 0 t =
      ∫ t in (0 : ℝ)..1,
        (h (c.γ t) (c.γ' t) (c.γ' t) / (n ‖c.γ t‖ * ‖c.γ' t‖) +
          inner ℝ (A (c.γ t)) (c.γ' t)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hn0 : 0 ≤ n ‖c.γ t‖ :=
      (hcn_pos.trans_le (hcn_le ‖c.γ t‖ ⟨norm_nonneg _, c.in_ball t ht⟩)).le
    dsimp only [F']
    simp only [mul_zero, zero_mul, add_zero]
    rw [← mul_pow, Real.sqrt_sq (mul_nonneg hn0 (norm_nonneg _))]
  rw [heq_f, intervalIntegral.integral_add hint1 hint2]
  rfl

/-! ## Section 3: Exact Forward Gauge Kernel (Sharpness / Converse Obstruction) -/

/-- For any `C¹` scalar potential `φ` continuous on `Metric.closedBall 0 R`, vanishing on `S²_R`,
with gradient `A` on `Metric.ball 0 R`, the 1-form line integral `I₁ A(c) = 0` along any admissible
curve staying in `Metric.ball 0 R` for `t ∈ (0, 1)`. -/
theorem oneFormXRayIntegral_grad_eq_zero {R : ℝ}
    {x y : EuclideanSpace ℝ (Fin 3)}
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R)
    (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R)
    (hφ_c : ContinuousOn φ (Metric.closedBall 0 R))
    (hφ_bdry : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, φ z = 0)
    (hφ_d : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
      HasFDerivAt φ (innerSL ℝ (A z)) z)
    (hA_c : ContinuousOn A (Metric.closedBall 0 R))
    (c : AdmissibleRadialCurve R x y)
    (hball : ∀ t ∈ Ioo (0 : ℝ) 1, c.γ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) :
    oneFormXRayIntegral A c.γ c.γ' = 0 := by
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hγ_maps : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R) := fun t ht =>
    Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht)
  have hφγ_c : ContinuousOn (φ ∘ c.γ) (Icc 0 1) := hφ_c.comp hγ_c hγ_maps
  have hφγ_d : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (φ ∘ c.γ) (inner ℝ (A (c.γ t)) (c.γ' t)) t := fun t ht => by
    have hd1 : HasDerivAt c.γ (c.γ' t) t :=
      (c.hasDeriv t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    simpa [innerSL_apply_apply] using (hφ_d (c.γ t) (hball t ht)).comp_hasDerivAt t hd1
  have hint : IntervalIntegrable (fun t => inner ℝ (A (c.γ t)) (c.γ' t)) volume 0 1 :=
    (ContinuousOn.inner (𝕜 := ℝ) (hA_c.comp hγ_c hγ_maps) c.cont_deriv).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hφγ_c hφγ_d hint
  dsimp only [oneFormXRayIntegral]
  rw [hftc]
  simp only [Function.comp_apply, c.start_eq, c.end_eq, hφ_bdry x hx, hφ_bdry y hy, sub_self]

/-- **Sharpness / forward gauge kernel on curved minimizing Clairaut geodesics:**
every boundary-vanishing diffeomorphism-plus-potential gauge pair `(L_v g₀, ∇φ)` (`v|_{S²_R} = 0`,
`φ|_{S²_R} = 0`) has identically vanishing linearized Randers–Finsler X-ray integral along every
minimizing Clairaut geodesic `c` of `(B_R, n(‖x‖)² |dx|²)`. -/
theorem randers_gauge_kernel_zero_on_clairaut {n ρ' : ℝ → ℝ} {R p : ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Dv : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hp : p ∈ Ioo 0 (rho n R)) (hπ : rayAngle n R p < π)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : inner ℝ u₁ u₂ = 0)
    (hv_c : ContinuousOn v (Metric.closedBall 0 R \ {0}))
    (hDv_c : ContinuousOn Dv (Metric.closedBall 0 R \ {0}))
    (hv_d : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}, HasFDerivAt v (Dv x) x)
    (hv_bdry : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, v x = 0)
    (hφ_c : ContinuousOn φ (Metric.closedBall 0 R))
    (hφ_bdry : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, φ x = 0)
    (hφ_d : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
      HasFDerivAt φ (innerSL ℝ (A x)) x)
    (hA_c : ContinuousOn A (Metric.closedBall 0 R)) :
    let Φ := rayAngle n R p / 2
    let u_dir : ℝ → EuclideanSpace ℝ (Fin 3) := fun a => Real.cos a • u₁ + Real.sin a • u₂
    let n' : ℝ → ℝ := fun r => (r * ρ' r - rho n r) / r ^ 2
    ∃ c : AdmissibleRadialCurve R (R • u_dir (-Φ)) (R • u_dir Φ),
      radialLen n c.γ c.γ' = radialBdryDist n R (R • u_dir (-Φ)) (R • u_dir Φ) ∧
      randersLinearizedXRay n (conformalLieDerivCLM n n' v Dv) A c.γ c.γ' = 0 := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  have hn_c := hH.simple.cont
  have hanti := hH.simple.angle_strictAnti.antitoneOn
  obtain ⟨hrp, -, -, -, -, -⟩ := smooth_herglotz_integrability hR hn_c hρd hρ'c hρ'pos hp
  obtain ⟨c, hmin, -, hball, hgauge_c, -⟩ :=
    exists_minimizing_clairaut_sym2Tensor hR hn_c hρd hρ'c hρ'pos hanti hp hπ hu₁ hu₂ hu₁₂
  let r₀ := turn n R p / 2
  have hr₀_pos : 0 < r₀ := half_pos hrp.1
  have hr₀_lt : r₀ < turn n R p := half_lt_self hrp.1
  have hann_sub : Metric.closedBall (0 : E3) R \ Metric.ball 0 r₀ ⊆
      Metric.closedBall (0 : E3) R \ {0} := fun y hy =>
    ⟨hy.1, fun h0 => hy.2 (by rw [h0]; exact Metric.mem_ball_self hr₀_pos)⟩
  have hann_open_sub : Metric.ball (0 : E3) R \ Metric.closedBall 0 r₀ ⊆
      Metric.ball (0 : E3) R \ {0} := fun y hy =>
    ⟨hy.1, fun h0 => hy.2 (by rw [h0]; exact Metric.mem_closedBall_self hr₀_pos.le)⟩
  have hI2 : sym2TensorXRayIntegral n
      (conformalLieDerivCLM n (fun r => (r * ρ' r - rho n r) / r ^ 2) v Dv) c.γ c.γ' = 0 :=
    hgauge_c r₀ hr₀_pos hr₀_lt v Dv (hv_c.mono hann_sub) (hDv_c.mono hann_sub)
      (fun y hy => hv_d y (hann_open_sub hy)) hv_bdry
  have hu_norm : ∀ a : ℝ, ‖Real.cos a • u₁ + Real.sin a • u₂‖ = 1 := fun a => by
    have hsq : ‖Real.cos a • u₁ + Real.sin a • u₂‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hu₁, hu₂, hu₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq a]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have hxS : R • (Real.cos (-(rayAngle n R p / 2)) • u₁ +
      Real.sin (-(rayAngle n R p / 2)) • u₂) ∈ Metric.sphere (0 : E3) R := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le, hu_norm, mul_one]
  have hyS : R • (Real.cos (rayAngle n R p / 2) • u₁ +
      Real.sin (rayAngle n R p / 2) • u₂) ∈ Metric.sphere (0 : E3) R := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le, hu_norm, mul_one]
  have hI1 : oneFormXRayIntegral A c.γ c.γ' = 0 :=
    oneFormXRayIntegral_grad_eq_zero hxS hyS hφ_c hφ_bdry hφ_d hA_c c hball
  refine ⟨c, hmin, ?_⟩
  dsimp only [randersLinearizedXRay]
  rw [hI2, hI1, add_zero]

/-! ## Section 4: Arbitrary-Amplitude 3D Curved-Metric Linearized Randers–Finsler Rigidity -/

/-- **Arbitrary-amplitude 3D curved-metric linearized Randers–Finsler boundary rigidity:**
for any `C²` simple Herglotz radial index `n` on `B_R ⊂ ℝ³` (`g₀ = n(‖x‖)² |dx|²`, arbitrary
amplitude — NOT restricted to near-flat metrics!), any `C²` symmetric 2-tensor `h` on
`Metric.closedBall 0 R`, and any `C¹` drift 1-form `A` on `Metric.closedBall 0 R`, if the
linearized Randers–Finsler X-ray transform `I₂ h(c) + I₁ A(c) = 0` along every directed
length-minimizing `C¹` curve `c` in `(B_R, g₀)` between two points of `Metric.sphere 0 R`, then
simultaneously (s-injectivity of `I₂`, with a potential that is `C¹` away from the origin and
continuous at it):
1. `h = L_v g₀` on `Metric.closedBall 0 R \ {0}` for a potential vector field `v`, `C¹` on
   `Metric.ball 0 R \ {0}`, vanishing on `Metric.sphere 0 R` with continuous origin limit
   `v(x) → v₀` as `x → 0`, AND
2. `A = ∇φ` on `Metric.ball 0 R` for a `C¹` scalar potential `φ` continuous on
   `Metric.closedBall 0 R` vanishing on `Metric.sphere 0 R`, with `DA` symmetric (`curl A = 0`)
   everywhere on `Metric.closedBall 0 R`! -/
theorem curved_herglotz_linearized_randers_rigidity_3D {n : ℝ → ℝ} {R : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hh : IsC2Sym2TensorOnBall h Dh D2h R) (hA : IsC1VectorFieldOnBall A DA R)
    (hxray : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        randersLinearizedXRay n h A c.γ c.γ' = 0) :
    (∃ (n' : ℝ → ℝ)
      (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Dv : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (v₀ : EuclideanSpace ℝ (Fin 3)),
      (∀ r ∈ Ioo 0 R, HasDerivAt n (n' r) r) ∧
      ContinuousOn v (Metric.closedBall 0 R \ {0}) ∧
      ContinuousOn Dv (Metric.closedBall 0 R \ {0}) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}, HasFDerivAt v (Dv x) x) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, v x = 0) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
        ∀ u w : EuclideanSpace ℝ (Fin 3), h x u w = conformalLieDeriv n n' v Dv x u w) ∧
      Filter.Tendsto v (𝓝[Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}] 0) (𝓝 v₀)) ∧
    ((∃ φ : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContinuousOn φ (Metric.closedBall 0 R) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, φ x = 0) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
        HasFDerivAt φ (innerSL ℝ (A x)) x)) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3), inner ℝ (DA x w₁) w₂ = inner ℝ (DA x w₂) w₁)) := by
  have hdecouple : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        sym2TensorXRayIntegral n h c.γ c.γ' = 0 ∧ oneFormXRayIntegral A c.γ c.γ' = 0 := by
    intro x hx y hy c hmin
    have hfwd : sym2TensorXRayIntegral n h c.γ c.γ' + oneFormXRayIntegral A c.γ c.γ' = 0 :=
      hxray x hx y hy c hmin
    have hrev : sym2TensorXRayIntegral n h c.γ c.γ' - oneFormXRayIntegral A c.γ c.γ' = 0 := by
      have h1 := hxray y hy x hx (reverseCurve c) (isMinimizing_reverse hmin)
      dsimp only [randersLinearizedXRay] at h1
      rw [sym2TensorXRayIntegral_reverse, oneFormXRayIntegral_reverse] at h1
      linarith
    exact ⟨by linarith, by linarith⟩
  exact ⟨curved_herglotz_sym2Tensor_xray_rigidity_3D hR hH hh fun x hx y hy c hmin =>
      (hdecouple x hx y hy c hmin).1,
    curved_herglotz_oneForm_xray_rigidity_3D hR hH hA fun x hx y hy c hmin =>
      (hdecouple x hx y hy c hmin).2⟩

/-- **Nonlinear stationary-length Randers–Finsler rigidity (no curve-regularity side conditions):**
if the nonlinear asymmetric Randers–Finsler length `ε ↦ randersLen n h A ε c.γ c.γ'` is
stationary to first order at `ε = 0` (`HasDerivAt ... 0 0`) along every length-minimizing `C¹`
curve `c` in `(B_R, g₀)` between two points of `Metric.sphere 0 R`, then `(h, A) = (L_v g₀, ∇φ)`
with boundary-vanishing potentials
`v|_{S²_R} = 0`, `φ|_{S²_R} = 0`, continuous origin extension `v(x) → v₀`, and `curl A = 0`! -/
theorem curved_herglotz_nonlinear_randers_stationary_rigidity_3D {n : ℝ → ℝ} {R : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hh : IsC2Sym2TensorOnBall h Dh D2h R) (hA : IsC1VectorFieldOnBall A DA R)
    (hstat : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        HasDerivAt (fun ε : ℝ => randersLen n h A ε c.γ c.γ') 0 0) :
    (∃ (n' : ℝ → ℝ)
      (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Dv : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (v₀ : EuclideanSpace ℝ (Fin 3)),
      (∀ r ∈ Ioo 0 R, HasDerivAt n (n' r) r) ∧
      ContinuousOn v (Metric.closedBall 0 R \ {0}) ∧
      ContinuousOn Dv (Metric.closedBall 0 R \ {0}) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}, HasFDerivAt v (Dv x) x) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, v x = 0) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
        ∀ u w : EuclideanSpace ℝ (Fin 3), h x u w = conformalLieDeriv n n' v Dv x u w) ∧
      Filter.Tendsto v (𝓝[Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}] 0) (𝓝 v₀)) ∧
    ((∃ φ : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContinuousOn φ (Metric.closedBall 0 R) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, φ x = 0) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
        HasFDerivAt φ (innerSL ℝ (A x)) x)) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3), inner ℝ (DA x w₁) w₂ = inner ℝ (DA x w₂) w₁)) :=
  curved_herglotz_linearized_randers_rigidity_3D hR hH hh hA fun x hx y hy c hmin =>
    (hasDerivAt_randersLen_zero hR hH hh.cont_h hA.cont_A c).unique (hstat x hx y hy c hmin)

/-- **Concrete strongly curved 3D non-near-flat Randers–Finsler witness:**
for `n(r) = quadIndex 1 10 r = 1 + 10 r²` on `B_R ⊂ ℝ³` (`R > 0`, arbitrary amplitude!), any `C²`
metric perturbation `h` and `C¹` drift 1-form `A` whose nonlinear Randers–Finsler lengths are
stationary to first order along all minimizing curves of `(B_R, (1 + 10 ‖x‖²)² |dx|²)` between
boundary points are a pure
gauge pair `(h, A) = (L_v g₀, ∇φ)` with `v|_{S²_R} = 0`, `φ|_{S²_R} = 0`, and `v(x) → v₀`. -/
theorem quadIndex_linearized_randers_rigidity_3D_example {R : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hh : IsC2Sym2TensorOnBall h Dh D2h R) (hA : IsC1VectorFieldOnBall A DA R)
    (hstat : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) R x y →
        HasDerivAt (fun ε : ℝ => randersLen (quadIndex 1 10) h A ε c.γ c.γ') 0 0) :
    (∃ (n' : ℝ → ℝ)
      (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Dv : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (v₀ : EuclideanSpace ℝ (Fin 3)),
      (∀ r ∈ Ioo 0 R, HasDerivAt (quadIndex 1 10) (n' r) r) ∧
      ContinuousOn v (Metric.closedBall 0 R \ {0}) ∧
      ContinuousOn Dv (Metric.closedBall 0 R \ {0}) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}, HasFDerivAt v (Dv x) x) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, v x = 0) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
        ∀ u w : EuclideanSpace ℝ (Fin 3),
          h x u w = conformalLieDeriv (quadIndex 1 10) n' v Dv x u w) ∧
      Filter.Tendsto v (𝓝[Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}] 0) (𝓝 v₀)) ∧
    ((∃ φ : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContinuousOn φ (Metric.closedBall 0 R) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, φ x = 0) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
        HasFDerivAt φ (innerSL ℝ (A x)) x)) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3), inner ℝ (DA x w₁) w₂ = inner ℝ (DA x w₂) w₁)) :=
  curved_herglotz_nonlinear_randers_stationary_rigidity_3D hR
    (quadIndex_isC2SimpleHerglotzRadial hR one_pos (by norm_num)) hh hA hstat

end MathlibExt.Analysis.Scattering.CurvedHerglotzLinearizedRandersRigidity3D
