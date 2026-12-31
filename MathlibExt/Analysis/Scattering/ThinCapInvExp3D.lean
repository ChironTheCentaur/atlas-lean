/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D
public import MathlibExt.Analysis.Scattering.ThinCapDefs3D

/-!
# Small bounds for the exponential map at a point where the metric is flat to first order (A2)

Piece `A2` of the thin-cap route (`ThinCapDefs3D`). Let `φ` be a geodesic family of a `C³`
metric `g` with `Dg(x₁) = 0` and `(x₁, 0)` in its launch domain. Then:

* `exists_christoffel_cubic`, `exists_expG_cubic`: `‖Γ(x, v)‖ ≤ B ‖x - x₁‖ ‖v‖²`, so
  `‖expG q‖ ≤ c ‖q - (x₁, 0)‖³`;
* `hasFDerivAt_zero_of_cubic`, `fderiv_fderiv_eq_zero_of_cubic`: a `C²` map that is cubic at a
  point has zero second derivative there;
* `exists_expG_small`: for every `ε > 0`, near `(x₁, 0)`, `‖D expG (z, w)‖ ≤ ε ‖w‖` and
  `‖expG (z, w)‖ ≤ ε ‖w‖²`;
* `exists_inv_small`: the inverse exponential map `ψ` satisfies the bounds of `SmallInvExp`;
* `exists_a2_data`: everything `A2Statement` asks for besides the family itself, including
  `AmpBounds` for the inverse Jacobian `1 / det D_w exp`, equal to `1` on the diagonal;
* `a2_of_familyNearRest`: `FamilyNearRest → A2Statement`.

## Not in this file

* `FamilyNearRest`: a geodesic family on `ℝ³` of a `C³` metric whose launch domain contains
  `(x₁, 0)`. Nothing in the tree builds one for a curved metric yet.
-/

@[expose] public section

open Set Metric Filter Topology Asymptotics

noncomputable section

namespace MathlibExt.Analysis.Scattering.ThinCapInvExp3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

section Cubic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function bounded by `c ‖y - x‖³` near `x` has zero value and zero derivative at `x`. -/
theorem hasFDerivAt_zero_of_cubic {f : E → F} {x : E} {c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r)
    (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ c * ‖y - x‖ ^ 3) :
    f x = 0 ∧ HasFDerivAt f (0 : E →L[ℝ] F) x := by
  have h0 : f x = 0 := by
    have := hb x (mem_ball_self hr); simpa using this
  refine ⟨h0, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine isLittleO_iff.2 fun k hk => ?_
  have hball : ball (0 : E) (min r (√(k / (c + 1)))) ∈ 𝓝 (0 : E) :=
    ball_mem_nhds _ (lt_min hr (Real.sqrt_pos.2 (by positivity)))
  filter_upwards [hball] with h hh
  rw [mem_ball_zero_iff] at hh
  have h1 : ‖h‖ < r := hh.trans_le (min_le_left _ _)
  have h2 : ‖h‖ < √(k / (c + 1)) := hh.trans_le (min_le_right _ _)
  have hb' := hb (x + h) (by simpa [dist_eq_norm] using h1)
  simp only [h0, sub_zero, zero_apply, add_sub_cancel_left] at hb' ⊢
  have hsq : ‖h‖ ^ 2 ≤ k / (c + 1) := by
    have := Real.sq_sqrt (show 0 ≤ k / (c + 1) by positivity)
    nlinarith [norm_nonneg h, Real.sqrt_nonneg (k / (c + 1))]
  have hsq' : (c + 1) * ‖h‖ ^ 2 ≤ k := by
    rw [le_div_iff₀ (by positivity)] at hsq; linarith
  calc ‖f (x + h)‖ ≤ c * ‖h‖ ^ 3 := hb'
    _ ≤ (c + 1) * ‖h‖ ^ 2 * ‖h‖ := by nlinarith [norm_nonneg h, pow_nonneg (norm_nonneg h) 3]
    _ ≤ k * ‖h‖ := by gcongr

/-- **A `C²` function that is `O(‖y - x‖³)` near `x` has zero second derivative at `x`.** -/
theorem fderiv_fderiv_eq_zero_of_cubic {f : E → F} {x : E} {c r : ℝ} (hf : ContDiffAt ℝ 2 f x)
    (hc : 0 ≤ c) (hr : 0 < r) (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ c * ‖y - x‖ ^ 3) :
    fderiv ℝ (fderiv ℝ f) x = 0 := by
  obtain ⟨h0, hd⟩ := hasFDerivAt_zero_of_cubic hc hr hb
  have hev : ∀ᶠ y in 𝓝 x, HasFDerivAt f (fderiv ℝ f y) y :=
    (hf.eventually (by simp)).mono fun y hy =>
      (hy.differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  set f'' := fderiv ℝ (fderiv ℝ f) x with hf''
  obtain ⟨ε, εpos, hε⟩ := Metric.mem_nhds_iff.1 hev
  set ε' := min ε r with hε'
  have ε'pos : 0 < ε' := lt_min εpos hr
  have hint : interior (ball x ε') = ball x ε' := isOpen_ball.interior_eq
  have hfs : ∀ y ∈ interior (ball x ε'), HasFDerivAt f (fderiv ℝ f y) y := fun y hy => by
    rw [hint] at hy; exact hε (ball_subset_ball (min_le_left _ _) hy)
  have hxs : HasFDerivWithinAt (fderiv ℝ f) f'' (interior (ball x ε')) x := h2.hasFDerivWithinAt
  -- the diagonal values vanish, first for short vectors
  have hshort : ∀ w : E, ‖w‖ < ε' → f'' w w = 0 := by
    intro w hw
    have hv : x + (0 : E) ∈ interior (ball x ε') := by
      rw [hint, add_zero]; exact mem_ball_self ε'pos
    have hw' : x + (0 : E) + w ∈ interior (ball x ε') := by
      rw [hint]; simpa [dist_eq_norm] using hw
    have hT := (convex_ball x ε').taylor_approx_two_segment hfs (mem_ball_self ε'pos) hxs hv hw'
    have hd0 : fderiv ℝ f x = 0 := hd.fderiv
    simp only [smul_zero, add_zero, hd0, zero_apply, smul_zero, sub_zero,
      map_zero, h0] at hT
    -- the cubic bound makes `f (x + h w)` itself `o(h²)`
    have hcub : (fun h : ℝ => f (x + h • w)) =o[𝓝[>] 0] fun h => h ^ 2 := by
      refine isLittleO_iff.2 fun k hk => ?_
      have hlim : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < 1 ∧ c * ‖w‖ ^ 3 * h ≤ k := by
        have t1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < 1 :=
          nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
        have t2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), c * ‖w‖ ^ 3 * h ≤ k := by
          have : Tendsto (fun h : ℝ => c * ‖w‖ ^ 3 * h) (𝓝[>] 0) (𝓝 (c * ‖w‖ ^ 3 * 0)) :=
            (tendsto_const_nhds.mul tendsto_id).mono_left nhdsWithin_le_nhds
          rw [mul_zero] at this
          exact this.eventually (ge_mem_nhds hk)
        exact t1.and t2
      filter_upwards [hlim, self_mem_nhdsWithin] with h hh hpos
      have hpos' : (0 : ℝ) < h := hpos
      have hmem : x + h • w ∈ ball x r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hpos'.le]
        calc h * ‖w‖ ≤ 1 * ‖w‖ := by gcongr; exact hh.1.le
          _ < r := by rw [one_mul]; exact hw.trans_le (min_le_right _ _)
      have hb' := hb _ hmem
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hpos'.le] at hb'
      rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ 2)]
      calc ‖f (x + h • w)‖ ≤ c * (h * ‖w‖) ^ 3 := hb'
        _ = (c * ‖w‖ ^ 3 * h) * h ^ 2 := by ring
        _ ≤ k * h ^ 2 := by gcongr; exact hh.2
    have hq : (fun h : ℝ => (h ^ 2 / 2) • f'' w w) =o[𝓝[>] 0] fun h => h ^ 2 := by
      have := hcub.sub hT
      refine this.congr_left fun h => ?_
      abel
    by_contra hne
    have hpos : 0 < ‖f'' w w‖ / 4 := by have := norm_pos_iff.2 hne; positivity
    obtain ⟨h, hh, hpos'⟩ := ((isLittleO_iff.1 hq hpos).and self_mem_nhdsWithin).exists
    have hpos'' : (0 : ℝ) < h := hpos'
    rw [norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hh
    have : h ^ 2 * ‖f'' w w‖ ≤ 0 := by nlinarith
    have : 0 < h ^ 2 * ‖f'' w w‖ := by positivity
    linarith
  -- scale to all vectors
  have hdiag : ∀ w : E, f'' w w = 0 := by
    intro w
    set a : ℝ := ε' / (2 * (‖w‖ + 1))
    have ha : 0 < a := by positivity
    have hw : ‖a • w‖ < ε' := by
      rw [norm_smul, Real.norm_of_nonneg ha.le]
      have : a * ‖w‖ ≤ ε' / 2 := by
        rw [show a * ‖w‖ = ε' / 2 * (‖w‖ / (‖w‖ + 1)) by simp only [a]; field_simp]
        have : ‖w‖ / (‖w‖ + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        nlinarith
      linarith
    have := hshort _ hw
    simp only [map_smul, smul_apply, smul_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (by positivity)
  have hsymm : ∀ v w : E, f'' v w = f'' w v := second_derivative_symmetric_of_eventually hev h2
  ext v w
  have h3 := hdiag (v + w)
  simp only [map_add, add_apply, hdiag v, hdiag w, zero_add, add_zero] at h3
  rw [hsymm w v] at h3
  simp only [zero_apply]
  have : (2 : ℝ) • f'' v w = 0 := by rw [two_smul]; exact h3
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

end Cubic

section Geodesic

open scoped NNReal
open MathlibExt.Analysis.ODE.FlowContDiffDependence
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3}

/-- **The spray vanishes to first order where the metric is flat to first order**:
if `Dg(x₁) = 0` then `‖Γ(x, v)‖ ≤ B ‖x - x₁‖ ‖v‖²` near `x₁`. -/
theorem exists_christoffel_cubic (hW : IsOpen W) (hg : ContDiffOn ℝ 3 g W)
    (hcoer : ∀ x ∈ W, IsCoercive (g x)) {x₁ : E3} (hx₁ : x₁ ∈ W) (hD : fderiv ℝ g x₁ = 0) :
    ∃ r > 0, ∃ B, 0 ≤ B ∧ closedBall x₁ r ⊆ W ∧ ∀ x ∈ closedBall x₁ r, ∀ v : E3,
      ‖christoffel g (metricDeriv g) x v‖ ≤ B * ‖x - x₁‖ * ‖v‖ ^ 2 := by
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hW x₁ hx₁
  set r' := r / 2
  have hr' : 0 < r' := by positivity
  have hcW : closedBall x₁ r' ⊆ W := (closedBall_subset_ball (by simp [r']; linarith)).trans hrW
  set Γp : E3 × E3 → E3 := fun p => christoffel g (metricDeriv g) p.1 p.2
  have hc := contDiffOn_christoffel hW hg hcoer
  have hO : IsOpen (W ×ˢ (univ : Set E3)) := hW.prod isOpen_univ
  set K := closedBall x₁ r' ×ˢ closedBall (0 : E3) 1
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKO : K ⊆ W ×ˢ univ := prod_mono hcW (subset_univ _)
  have hKconv : Convex ℝ K := (convex_closedBall _ _).prod (convex_closedBall _ _)
  have hcf : ContinuousOn (fderiv ℝ Γp) (W ×ˢ univ) :=
    hc.continuousOn_fderiv_of_isOpen hO (by norm_num)
  obtain ⟨B₁, hB₁⟩ := hKc.exists_bound_of_continuousOn (hcf.mono hKO)
  have hdiff : ∀ p ∈ K, DifferentiableAt ℝ Γp p := fun p hp =>
    ((hc.contDiffAt (hO.mem_nhds (hKO hp))).differentiableAt (by norm_num))
  have hzero : ∀ u, Γp (x₁, u) = 0 := fun u => by
    simp only [Γp]
    rw [christoffel_metricDeriv_eq (hcoer x₁ hx₁)]
    have : koszulLin g x₁ u = 0 := by ext w; simp [koszulLin, hD]
    rw [this, map_zero, neg_zero]
  refine ⟨r', hr', max B₁ 0, le_max_right _ _, hcW, fun x hx v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp [christoffel_zero (hcoer x (hcW hx))]
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  set u := ‖v‖⁻¹ • v
  have hu : u ∈ closedBall (0 : E3) 1 := by simp [u, norm_smul, inv_mul_cancel₀ hn.ne']
  have hvu : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hn.ne']
  have hmv := hKconv.norm_image_sub_le_of_norm_fderiv_le (f := Γp) (C := max B₁ 0) hdiff
    (fun p hp => (hB₁ p hp).trans (le_max_left _ _))
    (show (x₁, u) ∈ K from ⟨mem_closedBall_self hr'.le, hu⟩) (show (x, u) ∈ K from ⟨hx, hu⟩)
  rw [hzero, sub_zero] at hmv
  have hnorm : ‖(x, u) - (x₁, u)‖ = ‖x - x₁‖ := by simp [Prod.norm_def]
  rw [hnorm] at hmv
  have e1 : christoffel g (metricDeriv g) x v = ‖v‖ ^ 2 • Γp (x, u) := by
    simp only [Γp]; rw [hvu, christoffel_smul (hcoer x (hcW hx)), ← hvu]
  rw [e1, norm_smul, norm_pow, Real.norm_of_nonneg hn.le]
  calc ‖v‖ ^ 2 * ‖Γp (x, u)‖ ≤ ‖v‖ ^ 2 * (max B₁ 0 * ‖x - x₁‖) := by gcongr
    _ = max B₁ 0 * ‖x - x₁‖ * ‖v‖ ^ 2 := by ring

variable {C S : Set (E3 × E3)} {δ T : ℝ} {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

/-- **`expG` is cubic at a rest point where the metric is flat to first order**:
`‖expG q‖ ≤ c ‖q - (x₁, 0)‖³` near `(x₁, 0)`. -/
theorem exists_expG_cubic (hF : IsGeodesicFamily g W C S δ T φ P) {x₁ : E3}
    (hx : (x₁, (0 : E3)) ∈ P) (hD : fderiv ℝ g x₁ = 0) :
    ∃ c, 0 ≤ c ∧ ∃ r > 0, ball (x₁, (0 : E3)) r ⊆ P ∧ ∀ q ∈ ball (x₁, (0 : E3)) r,
      ‖expG g φ q‖ ≤ c * ‖q - (x₁, 0)‖ ^ 3 := by
  have hx₁W : x₁ ∈ W :=
    (hF.C_subset (hF.ball_subset _ (hF.mem_self hx) (mem_closedBall_self hF.δ_pos.le))).1
  obtain ⟨r₀, hr₀, B, hB0, -, hB⟩ :=
    exists_christoffel_cubic hF.isOpen_W hF.contDiffOn_g hF.coercive hx₁W hD
  obtain ⟨Lf, hL⟩ := hF.exists_lipschitz
  obtain ⟨rP, hrP, hrPsub⟩ := Metric.isOpen_iff.1 hF.isOpen_P _ hx
  set E := Real.exp Lf
  have hE : 0 < E := Real.exp_pos _
  refine ⟨B * E ^ 3, by positivity, min rP (r₀ / E), lt_min hrP (by positivity),
    (ball_subset_ball (min_le_left _ _)).trans hrPsub, fun q hq => ?_⟩
  have hqP : q ∈ P := hrPsub (ball_subset_ball (min_le_left _ _) hq)
  set d := ‖q - (x₁, 0)‖
  have hd : d < r₀ / E := by
    have := mem_ball.1 hq; rw [dist_eq_norm] at this; exact this.trans_le (min_le_right _ _)
  have hdE : d * E ≤ r₀ := by rw [lt_div_iff₀ hE] at hd; exact hd.le
  have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖(1 - s) • sprayAlong g φ q (s * 1)‖ ≤
      B * E ^ 3 * d ^ 3 := by
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    have hsI : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
    rw [mul_one, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
    have hfl := hF.dist_flow_le hL hqP hx hsI
    rw [hF.flow_zero hx (hF.Icc_subset hsI), dist_eq_norm, dist_eq_norm] at hfl
    have hfl' : ‖φ q s - (x₁, 0)‖ ≤ d * E := hfl.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_of_le_one_right Lf.coe_nonneg hsI.2))
        (norm_nonneg _))
    have h1 : ‖(φ q s).1 - x₁‖ ≤ d * E := by
      have := norm_fst_le (φ q s - (x₁, 0)); simp only [Prod.fst_sub] at this; linarith
    have h2 : ‖(φ q s).2‖ ≤ d * E := by
      have := norm_snd_le (φ q s - (x₁, 0)); simp only [Prod.snd_sub, sub_zero] at this; linarith
    have hmem : (φ q s).1 ∈ closedBall x₁ r₀ := by
      rw [mem_closedBall, dist_eq_norm]; linarith
    have hA := hB _ hmem (φ q s).2
    calc (1 - s) * ‖sprayAlong g φ q s‖ ≤ 1 * ‖sprayAlong g φ q s‖ := by
          gcongr; linarith [hs.1]
      _ ≤ B * ‖(φ q s).1 - x₁‖ * ‖(φ q s).2‖ ^ 2 := by rw [one_mul]; exact hA
      _ ≤ B * (d * E) * (d * E) ^ 2 := by gcongr
      _ = B * E ^ 3 * d ^ 3 := by ring
  have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  simpa [expG, geodesicG, hadamardG] using this

/-- **Small bounds for `expG` near a flat rest point**: for every `ε > 0`, near `(x₁, 0)`,
`‖D expG (z, w)‖ ≤ ε ‖w‖` and `‖expG (z, w)‖ ≤ ε ‖w‖²`. -/
theorem exists_expG_small (hF : IsGeodesicFamily g W C S δ T φ P) {x₁ : E3}
    (hx : (x₁, (0 : E3)) ∈ P) (hD : fderiv ℝ g x₁ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ball (x₁, (0 : E3)) r ⊆ P ∧ ∀ q ∈ ball (x₁, (0 : E3)) r,
      ‖fderiv ℝ (expG g φ) q‖ ≤ ε * ‖q.2‖ ∧ ‖expG g φ q‖ ≤ ε * ‖q.2‖ ^ 2 := by
  set f := expG g φ
  have hf : ContDiffOn ℝ 2 f P := hF.contDiffOn_expG
  have hPo := hF.isOpen_P
  have hf1 : ContDiffOn ℝ 1 (fderiv ℝ f) P := hf.fderiv_of_isOpen hPo (by norm_num)
  obtain ⟨c, hc0, rc, hrc, -, hcub⟩ := exists_expG_cubic hF hx hD
  have hzero : fderiv ℝ (fderiv ℝ f) (x₁, 0) = 0 :=
    fderiv_fderiv_eq_zero_of_cubic (hf.contDiffAt (hPo.mem_nhds hx)) hc0 hrc hcub
  have hstrict : HasStrictFDerivAt (fderiv ℝ f) (0 : E3 × E3 →L[ℝ] E3 × E3 →L[ℝ] E3) (x₁, 0) := by
    have hc1 := hf1.contDiffAt (hPo.mem_nhds hx)
    have hd := (hc1.differentiableAt one_ne_zero).hasFDerivAt
    rw [hzero] at hd
    exact hc1.hasStrictFDerivAt hd one_ne_zero
  have hev := Asymptotics.isLittleO_iff.1 (hasStrictFDerivAt_iff_isLittleO.1 hstrict) hε
  obtain ⟨r₁, hr₁, hr₁b⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨rP, hrP, hrPsub⟩ := Metric.isOpen_iff.1 hPo _ hx
  set r := min r₁ rP
  have hsub : ball (x₁, (0 : E3)) r ⊆ P := (ball_subset_ball (min_le_right _ _)).trans hrPsub
  refine ⟨r, lt_min hr₁ hrP, hsub, fun q hq => ?_⟩
  have hdiff0 : ∀ p ∈ ball (x₁, (0 : E3)) r, DifferentiableAt ℝ f p := fun p hp =>
    (hf.contDiffAt (hPo.mem_nhds (hsub hp))).differentiableAt (by norm_num)
  have hbase : ∀ p ∈ ball (x₁, (0 : E3)) r, (p.1, (0 : E3)) ∈ ball (x₁, (0 : E3)) r := by
    rintro ⟨z, w⟩ hp
    rw [mem_ball, dist_eq_norm] at hp ⊢
    refine lt_of_le_of_lt ?_ hp
    simp only [Prod.mk_sub_mk, sub_zero, Prod.norm_def, norm_zero]
    exact max_le_max le_rfl (norm_nonneg _)
  have hgap : ∀ p : E3 × E3, ‖p - (p.1, (0 : E3))‖ = ‖p.2‖ := by
    rintro ⟨z, w⟩; simp [Prod.norm_def]
  have hDq : ∀ p ∈ ball (x₁, (0 : E3)) r, ‖fderiv ℝ f p‖ ≤ ε * ‖p.2‖ := fun p hp => by
    have hp0 := hbase p hp
    have h0 : fderiv ℝ f (p.1, 0) = 0 := (hF.hasFDerivAt_expG_zero (hsub hp0)).fderiv
    have hpr : dist (p, (p.1, (0 : E3))) ((x₁, 0), (x₁, 0)) < r₁ := by
      rw [Prod.dist_eq]
      exact max_lt ((mem_ball.1 hp).trans_le (min_le_left _ _))
        ((mem_ball.1 hp0).trans_le (min_le_left _ _))
    have := hr₁b hpr
    simp only [zero_apply, sub_zero, h0] at this
    rwa [hgap] at this
  refine ⟨hDq q hq, ?_⟩
  have hq0 := hbase q hq
  set s := ball (x₁, (0 : E3)) r ∩ (univ ×ˢ closedBall (0 : E3) ‖q.2‖)
  have hs : Convex ℝ s := (convex_ball _ _).inter (convex_univ.prod (convex_closedBall _ _))
  have hbd : ∀ p ∈ s, ‖fderiv ℝ f p‖ ≤ ε * ‖q.2‖ := fun p hp => by
    have h2 : ‖p.2‖ ≤ ‖q.2‖ := by simpa using hp.2.2
    exact (hDq p hp.1).trans (by gcongr)
  have hmv := hs.norm_image_sub_le_of_norm_fderiv_le (fun p (hp : p ∈ s) => hdiff0 p hp.1) hbd
    (show (q.1, (0 : E3)) ∈ s from ⟨hq0, mem_univ _, by simp⟩)
    (show q ∈ s from ⟨hq, mem_univ _, by simp⟩)
  obtain ⟨c', -, hc'⟩ := hF.exists_expG_bound
  have hf0 : f (q.1, 0) = 0 := by
    have := hc' q.1 0 (hsub hq0) (hsub hq0); simpa using this
  rw [hf0, sub_zero, hgap] at hmv
  calc ‖f q‖ ≤ ε * ‖q.2‖ * ‖q.2‖ := hmv
    _ = ε * ‖q.2‖ ^ 2 := by ring

/-- `‖Δ‖ < 2ρ` and `p ∈ ball (x₁, x₁) ρ` when both points are in `ball x₁ ρ`. -/
theorem mem_ball_pair {x₁ : E3} {ρ : ℝ} {p : E3 × E3} (h1 : p.1 ∈ ball x₁ ρ)
    (h2 : p.2 ∈ ball x₁ ρ) : p ∈ ball (x₁, x₁) ρ ∧ ‖p.2 - p.1‖ < 2 * ρ := by
  rw [mem_ball] at h1 h2
  refine ⟨by rw [mem_ball, Prod.dist_eq]; exact max_lt h1 h2, ?_⟩
  calc ‖p.2 - p.1‖ = dist p.2 p.1 := (dist_eq_norm _ _).symm
    _ ≤ dist p.2 x₁ + dist p.1 x₁ := dist_triangle_right _ _ _
    _ < ρ + ρ := add_lt_add h2 h1
    _ = 2 * ρ := by ring

/-- **Small bounds for the inverse exponential map** (the content of `SmallInvExp`): if `ψ`
inverts the exponential map on a neighbourhood `V` of `(x₁, x₁)` with `‖ψ y‖ ≤ 2 ‖y.2 - y.1‖`, and
`Dg(x₁) = 0`, then near `(x₁, x₁)`, `‖ψ p - Δ‖ ≤ ε ‖Δ‖²` and `‖Dψ p - (snd - fst)‖ ≤ ε ‖Δ‖`. -/
theorem exists_inv_small (hF : IsGeodesicFamily g W C S δ T φ P) {x₁ : E3}
    (hx : (x₁, (0 : E3)) ∈ P) (hD : fderiv ℝ g x₁ = 0) {V : Set (E3 × E3)} (hVo : IsOpen V)
    (hxV : (x₁, x₁) ∈ V) {ψ : E3 × E3 → E3} (hψ : ContDiffOn ℝ 2 ψ V)
    (hψV : ∀ y ∈ V, (y.1, ψ y) ∈ P ∧ expMap g φ (y.1, ψ y) = y.2 ∧ ‖ψ y‖ ≤ 2 * ‖y.2 - y.1‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ p : E3 × E3, p.1 ∈ ball x₁ ρ → p.2 ∈ ball x₁ ρ →
      ContDiffAt ℝ 1 ψ p ∧ ‖ψ p - (p.2 - p.1)‖ ≤ ε * ‖p.2 - p.1‖ ^ 2 ∧
      ‖fderiv ℝ ψ p - (ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3)‖ ≤
        ε * ‖p.2 - p.1‖ := by
  obtain ⟨rV, hrV, hrVsub⟩ := Metric.isOpen_iff.1 hVo _ hxV
  set rK := rV / 2
  have hrK : 0 < rK := by positivity
  have hKV : closedBall (x₁, x₁) rK ⊆ V :=
    (closedBall_subset_ball (by simp only [rK]; linarith)).trans hrVsub
  have hcf : ContinuousOn (fderiv ℝ ψ) V := hψ.continuousOn_fderiv_of_isOpen hVo (by norm_num)
  obtain ⟨Kb, hKb⟩ := (isCompact_closedBall (x₁, x₁) rK).exists_bound_of_continuousOn
    (hcf.mono hKV)
  set K' := max Kb 1
  have hK' : 1 ≤ K' := le_max_right _ _
  have hK'0 : 0 < K' := lt_of_lt_of_le one_pos hK'
  set ε' := ε / (4 * K')
  have hε' : 0 < ε' := by positivity
  obtain ⟨r, hr, -, hsm⟩ := exists_expG_small hF hx hD hε'
  refine ⟨min rK (r / 4), lt_min hrK (by positivity), fun p hp1 hp2 => ?_⟩
  obtain ⟨hpb, hΔ⟩ := mem_ball_pair hp1 hp2
  have hpK : p ∈ closedBall (x₁, x₁) rK :=
    ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hpb)
  have hpV : p ∈ V := hKV hpK
  obtain ⟨hqP, hexp, hψle⟩ := hψV p hpV
  set Δ := p.2 - p.1
  set q : E3 × E3 := (p.1, ψ p)
  have hρ4 : min rK (r / 4) ≤ r / 4 := min_le_right _ _
  have hψr : ‖ψ p‖ < r := by linarith
  have hqb : q ∈ ball (x₁, (0 : E3)) r := by
    rw [mem_ball, Prod.dist_eq, dist_zero_right]
    refine max_lt ?_ hψr
    have := mem_ball.1 hp1; linarith
  obtain ⟨hDq, hvq⟩ := hsm q hqb
  have hid : ∀ y ∈ V, ψ y = (y.2 - y.1) - expG g φ (y.1, ψ y) := fun y hy => by
    have h := (hψV y hy).2.1
    simp only [expMap] at h
    rw [← h]; abel
  have hval : ψ p - Δ = -expG g φ q := by rw [hid p hpV]; simp only [Δ, q]; abel
  have hψc : ContDiffAt ℝ 2 ψ p := hψ.contDiffAt (hVo.mem_nhds hpV)
  refine ⟨hψc.of_le (by norm_num), ?_, ?_⟩
  · rw [hval, norm_neg]
    calc ‖expG g φ q‖ ≤ ε' * ‖ψ p‖ ^ 2 := hvq
      _ ≤ ε' * (2 * ‖Δ‖) ^ 2 := by gcongr
      _ = ε / K' * ‖Δ‖ ^ 2 := by simp only [ε']; field_simp; ring
      _ ≤ ε * ‖Δ‖ ^ 2 := by
          gcongr; exact div_le_self hε.le hK'
  · have h1 : HasFDerivAt (fun y : E3 × E3 => y.2 - y.1)
        (ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3) p :=
      hasFDerivAt_snd.sub hasFDerivAt_fst
    have hψd : HasFDerivAt ψ (fderiv ℝ ψ p) p :=
      (hψc.differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasFDerivAt (fun y : E3 × E3 => (y.1, ψ y))
        ((ContinuousLinearMap.fst ℝ E3 E3).prod (fderiv ℝ ψ p)) p :=
      hasFDerivAt_fst.prodMk hψd
    have h3 : HasFDerivAt (expG g φ) (fderiv ℝ (expG g φ) q) q :=
      ((hF.contDiffOn_expG.contDiffAt (hF.isOpen_P.mem_nhds hqP)).differentiableAt
        (by norm_num)).hasFDerivAt
    have h4 := h1.sub (h3.comp p h2)
    have h5 : HasFDerivAt ψ ((ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3)
        - (fderiv ℝ (expG g φ) q).comp ((ContinuousLinearMap.fst ℝ E3 E3).prod
          (fderiv ℝ ψ p))) p :=
      h4.congr_of_eventuallyEq (eventually_of_mem (hVo.mem_nhds hpV) hid)
    rw [h5.fderiv, sub_sub_cancel_left, norm_neg]
    have hL : ‖(ContinuousLinearMap.fst ℝ E3 E3).prod (fderiv ℝ ψ p)‖ ≤ K' := by
      rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def]
      exact max_le ((ContinuousLinearMap.norm_fst_le ℝ E3 E3).trans hK')
        ((hKb p hpK).trans (le_max_left _ _))
    calc ‖(fderiv ℝ (expG g φ) q).comp ((ContinuousLinearMap.fst ℝ E3 E3).prod
          (fderiv ℝ ψ p))‖
        ≤ ‖fderiv ℝ (expG g φ) q‖ * ‖(ContinuousLinearMap.fst ℝ E3 E3).prod (fderiv ℝ ψ p)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (ε' * (2 * ‖Δ‖)) * K' := by
          gcongr
          exact hDq.trans (by gcongr)
      _ = ε / 2 * ‖Δ‖ := by simp only [ε']; field_simp; ring
      _ ≤ ε * ‖Δ‖ := by gcongr; linarith

end Geodesic

section Assembly

open scoped NNReal
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3}
variable {C S : Set (E3 × E3)} {δ T : ℝ} {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

/-- **A2 from a geodesic family**: given the geodesic family of a metric with `Dg(x₁) = 0`, with
`(x₁, 0)` in its domain, the inverse exponential map, the inverse Jacobian and the radius that
`A2Statement` asks for exist. -/
theorem exists_a2_data (hF : IsGeodesicFamily g W C S δ T φ P) {x₁ : E3}
    (hx : (x₁, (0 : E3)) ∈ P) (hD : fderiv ℝ g x₁ = 0) :
    ∃ (ψ : E3 × E3 → E3) (ρ₁ CJ : ℝ), 0 < ρ₁ ∧ 0 ≤ CJ ∧ SmallInvExp x₁ ψ ∧
      AmpBounds x₁ ρ₁ CJ 1 (fun p => (expJac g φ (p.1, ψ p))⁻¹) ∧
      (∀ z ∈ ball x₁ ρ₁, ∀ w ∈ ball (0 : E3) ρ₁,
        (z, w) ∈ P ∧ 0 < expJac g φ (z, w) ∧ ψ (z, expMap g φ (z, w)) = w) ∧
      ∀ z ∈ ball x₁ ρ₁, ∀ y ∈ ball x₁ ρ₁, (z, ψ (z, y)) ∈ P ∧ expMap g φ (z, ψ (z, y)) = y := by
  obtain ⟨V₁, hV₁, ψ, Cq, hCq, hψ, hψV, U₁, hU₁, hinv⟩ := hF.exists_expInv hx
  obtain ⟨V₀, hV₀sub, hV₀o, hxV₀⟩ := _root_.mem_nhds_iff.1 hV₁
  have hψ0 : ContDiffOn ℝ 2 ψ V₀ := hψ.mono hV₀sub
  -- small bounds
  have hsmall : SmallInvExp x₁ ψ := fun ε hε =>
    exists_inv_small hF hx hD hV₀o hxV₀ hψ0
      (fun y hy => ⟨(hψV y (hV₀sub hy)).1, (hψV y (hV₀sub hy)).2.1, (hψV y (hV₀sub hy)).2.2.2⟩) hε
  -- the Jacobian along the inverse map
  set j : E3 × E3 → ℝ := fun p => expJac g φ (p.1, ψ p)
  have hjAt : ∀ p ∈ V₀, ContDiffAt ℝ 1 j p := fun p hp => by
    refine ContDiffAt.comp (g := expJac g φ) p ?_
      (contDiffAt_fst.prodMk ((hψ0.contDiffAt (hV₀o.mem_nhds hp)).of_le (by norm_num)))
    exact contDiffAt_expJac hF (hψV p (hV₀sub hp)).1
  have hψd : ∀ z : E3, (z, z) ∈ V₀ → ψ (z, z) = 0 := fun z hz => by
    simpa using (hψV _ (hV₀sub hz)).2.2.1
  have hjd : ∀ z : E3, (z, z) ∈ V₀ → j (z, z) = 1 := fun z hz => by
    have hP := (hψV _ (hV₀sub hz)).1
    simp only [hψd z hz] at hP
    simp only [j, hψd z hz]
    exact expJac_zero hF hP
  have hev : ∀ᶠ p in 𝓝 (x₁, x₁), 1 / 2 < j p ∧ p ∈ V₀ := by
    refine ((hjAt _ hxV₀).continuousAt.eventually (lt_mem_nhds ?_)).and (hV₀o.mem_nhds hxV₀)
    rw [hjd _ hxV₀]; norm_num
  obtain ⟨rj, hrj, hrjsub⟩ := Metric.mem_nhds_iff.1 hev
  set J : E3 × E3 → ℝ := fun p => (j p)⁻¹
  have hJAt : ∀ p ∈ ball (x₁, x₁) rj, ContDiffAt ℝ 1 J p := fun p hp =>
    (hjAt p (hrjsub hp).2).inv (by linarith [(hrjsub hp).1])
  have hJo : ContDiffOn ℝ 1 J (ball (x₁, x₁) rj) := fun p hp => (hJAt p hp).contDiffWithinAt
  have hcf : ContinuousOn (fderiv ℝ J) (ball (x₁, x₁) rj) :=
    hJo.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hKsub : closedBall (x₁, x₁) (rj / 2) ⊆ ball (x₁, x₁) rj :=
    closedBall_subset_ball (by linarith)
  obtain ⟨BJ, hBJ⟩ := (isCompact_closedBall (x₁, x₁) (rj / 2)).exists_bound_of_continuousOn
    (hcf.mono hKsub)
  -- the launch side
  have hpos : ∀ᶠ p in 𝓝 (x₁, (0 : E3)), 0 < expJac g φ p := by
    refine (contDiffAt_expJac hF hx).continuousAt.eventually (lt_mem_nhds ?_)
    rw [expJac_zero hF hx]; norm_num
  obtain ⟨rU, hrU, hrUsub⟩ :=
    Metric.mem_nhds_iff.1 (inter_mem hU₁ (inter_mem (hF.isOpen_P.mem_nhds hx) hpos))
  set ρ₁ := min (rj / 2) rU
  have hρ₁ : 0 < ρ₁ := lt_min (by positivity) hrU
  refine ⟨ψ, ρ₁, max BJ 0, hρ₁, le_max_right _ _, hsmall, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp1 hp2 _
    exact hJAt p (ball_subset_ball ((min_le_left _ _).trans (by linarith))
      (mem_ball_pair hp1 hp2).1)
  · intro p hp1 hp2
    have hpb := ball_subset_ball (min_le_left _ _) (mem_ball_pair hp1 hp2).1
    have hdb : (p.1, p.1) ∈ ball (x₁, x₁) (rj / 2) := by
      have h1 := mem_ball.1 hp1
      rw [mem_ball, Prod.dist_eq, max_self]; exact h1.trans_le (min_le_left _ _)
    have hdiff : ∀ q ∈ ball (x₁, x₁) (rj / 2), DifferentiableAt ℝ J q := fun q hq =>
      (hJAt q (ball_subset_ball (by linarith) hq)).differentiableAt one_ne_zero
    have hbd : ∀ q ∈ ball (x₁, x₁) (rj / 2), ‖fderiv ℝ J q‖ ≤ max BJ 0 := fun q hq =>
      (hBJ q (ball_subset_closedBall hq)).trans (le_max_left _ _)
    have hmv := (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le hdiff hbd hdb hpb
    have hJd : J (p.1, p.1) = 1 := by
      simp only [J]; rw [hjd _ (hrjsub (hKsub (ball_subset_closedBall hdb))).2, inv_one]
    have hgap : ‖p - (p.1, p.1)‖ = ‖p.2 - p.1‖ := by
      obtain ⟨a, b⟩ := p; simp [Prod.norm_def]
    rw [hJd, hgap] at hmv
    rw [← Real.norm_eq_abs]
    exact hmv
  · intro p hp1 hp2 _
    have hpb := ball_subset_ball (min_le_left _ _) (mem_ball_pair hp1 hp2).1
    exact (hBJ p (ball_subset_closedBall hpb)).trans (le_max_left _ _)
  · intro z hz w hw
    have hzw : (z, w) ∈ ball (x₁, (0 : E3)) rU := by
      rw [mem_ball, Prod.dist_eq]
      exact max_lt ((mem_ball.1 hz).trans_le (min_le_right _ _))
        ((mem_ball.1 hw).trans_le (min_le_right _ _))
    obtain ⟨hU, hP, hJ⟩ := hrUsub hzw
    exact ⟨hP, hJ, (hinv _ hU).2⟩
  · intro z hz y hy
    have hzy : (z, y) ∈ V₀ := (hrjsub (ball_subset_ball ((min_le_left _ _).trans (by linarith))
      (mem_ball_pair (p := (z, y)) hz hy).1)).2
    exact ⟨(hψV _ (hV₀sub hzy)).1, (hψV _ (hV₀sub hzy)).2.1⟩

/-- The geodesic-family input of `A2`, which this file does not build: every `C³` metric has a
geodesic family on `ℝ³` whose launch domain contains the rest point `(x₁, 0)`. -/
def FamilyNearRest : Prop :=
  ∀ (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (x₁ : E3), SmoothMetric g →
    ∃ (C S P : Set (E3 × E3)) (δ T : ℝ) (φ : E3 × E3 → ℝ → E3 × E3),
      IsGeodesicFamily g univ C S δ T φ P ∧ (x₁, (0 : E3)) ∈ P

/-- **`A2` from the family input.** -/
theorem a2_of_familyNearRest (h : FamilyNearRest) : A2Statement := by
  intro g x₁ hg hD
  obtain ⟨C, S, P, δ, T, φ, hF, hx⟩ := h g x₁ hg
  obtain ⟨ψ, ρ₁, CJ, h1, h2, h3, h4, h5, h6⟩ := exists_a2_data hF hx hD
  exact ⟨C, S, P, δ, T, φ, ψ, ρ₁, CJ, hF, h1, h2, h3, h4, h5, h6⟩

end Assembly

end MathlibExt.Analysis.Scattering.ThinCapInvExp3D
