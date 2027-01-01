/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxModelOwnBend3D
public import MathlibExt.Analysis.Scattering.ThinCapInvExp3D
public import MathlibExt.Analysis.Scattering.PolarCapScatChart3D
public import MathlibExt.Analysis.Scattering.MetricSphereToEuclideanJacobian3D

/-!
# The own bend is the Christoffel symbol of the metric (K2B-4c, items T1 and T2)

`BoxModelOwnBend3D` reads the own-point bend off `bil ψ z = D²_yψ(z, z)`, the second
`y`-derivative of the inverse launch map `ψ` at the diagonal. Here that derivative is computed from
the geodesic equation, so that "the true bend is at least `κ_min`" becomes a statement about the
metric:

* `exists_expG_quad`: for a geodesic family (`IsGeodesicFamily`), at a rest point `(z, 0)`,
  `‖expG(z, w) − ½ Γ(z, w)‖ ≤ c ‖w‖³` near `w = 0`, with `Γ(z, w) = christoffel g (metricDeriv g)
  z w` the geodesic acceleration (`γ'' = Γ(γ, γ')`). So `exp_z w = z + w + ½ Γ(z, w) + O(‖w‖³)`.
* `inv_taylor_eq` (abstract): if `ψ(z, E w) = w` for small `w`, `E w = z + w + ½ Q w + O(‖w‖³)`
  with `Q` quadratic, and `ψ` has a third-order Taylor bound at `(z, z)` in `y`, then
  `ψ(z, z) = 0`, `∂_yψ(z, z) = id` and `bil ψ z v v = −Q v`.
* `inv_first_second` (T1, headline): for the inverse launch map of a geodesic family,
  `ψ(z, z) = 0`, `∂_yψ(z, z)(0, v) = v` (this discharges `hψ0`/`hψ1` of `box_model_le` and
  `box_model_fderiv_le`, review note N2) and `D²_yψ(z, z)(v, v) = −Γ(z, v)`.
* `ownKappa_eq_christoffel`: `κ_z(θ) = (1/(2a)) Γ(z, ω(θ))₀`.
* `christoffel_apply_eq_chr`: `Γ(x, v)ᵐ = −Σᵢⱼ Γᵐᵢⱼ vⁱ vʲ` with the chart symbols
  `PolarCapScatChart3D.chr` (symmetric positive definite `C¹` metric). Sign: `γ'' = Γ(γ, γ')` is
  `γ''ᵐ + Γᵐᵢⱼ γ'ⁱ γ'ʲ = 0`, so `D²_yψ(z, z)(v, v)ᵐ = +Γᵐᵢⱼ vⁱ vʲ` (`bil_apply_eq_chr`).
* `own_eq_chr` (T1 tie): `ownA₁ = −ρ Γ⁰₁₁(z)/2`, `ownA₂ = −ρ Γ⁰₂₂(z)/2`, `ownB = −ρ Γ⁰₁₂(z)/2`
  at `a = 1/ρ`: `C2`'s `a1C, a2C, bC` (`PolarBoxDeviation3D`, #1752) at the launch point.
* `ownKappa_ge_class` (T2): a class bound `κ_c ≤ −(ρ(z)/2) Γ⁰(z)(ω, ω)` in the point's own
  normalisation and `ρ(z) ≤ e^{1/4} ρ_j` give `κ_z(θ) ≥ e^{−1/4} κ_c` for the box radius `ρ_j`.
* `expMap_smul_eq_flow`, `near_bend` (K5b near part): along `s ↦ exp_z(s u) = γ_u(s)`, `|s| ≤ 1`,
  `X = γ_u₀` has `X″(s) = Γ(γ_u, γ_u′)₀ ≥ Γ(z, u)₀ − c₃ ‖u‖³`.

## Not in this file

* Which `CHART_CLASS` field supplies the pointwise class bound `hκ` of `ownKappa_ge_class`
  (field 4 is convexity of the levels of `x̃`, not of the chart's own `x`): plan owner's ruling.
* The kernel-factor bounds (step 3 of `STATEMENT_K2B4C.md`).
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open scoped NNReal
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.BoxCurveTaylor3D (taylor2 taylor2_remainder_le)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.BoxModelChristoffel3D

/-! ## The exponential map to second order -/

section Exp

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3} {C S : Set (E3 × E3)} {δ T : ℝ}
  {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

/-- **The spray along a short geodesic is `Γ(z, w)` up to `O(‖w‖³)`** on `s ∈ [0, 1]`, at a rest
point `(z, 0)` of a geodesic family. -/
theorem exists_spray_near (hF : IsGeodesicFamily g W C S δ T φ P) {z : E3}
    (hz : (z, (0 : E3)) ∈ P) :
    ∃ c, 0 ≤ c ∧ ∃ r > 0, ∀ w : E3, ‖w‖ < r → (z, w) ∈ P ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ‖sprayAlong g φ (z, w) s - christoffel g (metricDeriv g) z w‖ ≤
        c * ‖w‖ ^ 3 := by
  have hzW : z ∈ W :=
    (hF.C_subset (hF.ball_subset _ (hF.mem_self hz) (mem_closedBall_self hF.δ_pos.le))).1
  obtain ⟨r₁, hr₁, hr₁W⟩ := Metric.isOpen_iff.1 hF.isOpen_W z hzW
  set r₀ := r₁ / 2
  have hr₀ : 0 < r₀ := by positivity
  have hKW : closedBall z r₀ ⊆ W :=
    (closedBall_subset_ball (by simp only [r₀]; linarith)).trans hr₁W
  obtain ⟨Lf, hL⟩ := hF.exists_lipschitz
  set E := Real.exp Lf
  have hE1 : 1 ≤ E := Real.one_le_exp Lf.coe_nonneg
  have hE0 : 0 < E := by linarith
  -- the spray is quadratic, `‖Γ(x, v)‖ ≤ B ‖v‖²` on `closedBall z r₀`
  obtain ⟨B, hB0, hB⟩ := exists_christoffel_sq_bound hF.isOpen_W hF.contDiffOn_g hF.coercive
    (isCompact_closedBall z r₀) hKW
  -- `Γ` is `C¹` on `closedBall z r₀ × closedBall 0 E`
  set Γp : E3 × E3 → E3 := fun p => christoffel g (metricDeriv g) p.1 p.2 with hΓp
  have hc := contDiffOn_christoffel hF.isOpen_W hF.contDiffOn_g hF.coercive
  have hO : IsOpen (W ×ˢ (univ : Set E3)) := hF.isOpen_W.prod isOpen_univ
  set K := closedBall z r₀ ×ˢ closedBall (0 : E3) E
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKO : K ⊆ W ×ˢ univ := prod_mono hKW (subset_univ _)
  have hKconv : Convex ℝ K := (convex_closedBall _ _).prod (convex_closedBall _ _)
  have hcf : ContinuousOn (fderiv ℝ Γp) (W ×ˢ univ) :=
    hc.continuousOn_fderiv_of_isOpen hO (by norm_num)
  obtain ⟨B₁, hB₁⟩ := hKc.exists_bound_of_continuousOn (hcf.mono hKO)
  have hdiff : ∀ p ∈ K, DifferentiableAt ℝ Γp p := fun p hp =>
    ((hc.contDiffAt (hO.mem_nhds (hKO hp))).differentiableAt (by norm_num))
  set B₁' := max B₁ 0
  obtain ⟨rP, hrP, hrPsub⟩ := Metric.isOpen_iff.1 hF.isOpen_P _ hz
  refine ⟨B₁' * (E + B * E ^ 2), by positivity, min rP (r₀ / E), lt_min hrP (by positivity),
    fun w hw => ?_⟩
  have hdw : dist (z, w) (z, (0 : E3)) = ‖w‖ := by simp [dist_eq_norm]
  have hwP : (z, w) ∈ P := hrPsub (by rw [mem_ball, hdw]; exact hw.trans_le (min_le_left _ _))
  refine ⟨hwP, ?_⟩
  have hwr : ‖w‖ * E ≤ r₀ := by
    have := hw.trans_le (min_le_right _ _); rw [lt_div_iff₀ hE0] at this; exact this.le
  -- pointwise bounds along the geodesic, `s ∈ [0, 1]`
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖(φ (z, w) s).1 - z‖ ≤ ‖w‖ * E ∧ ‖(φ (z, w) s).2‖ ≤ ‖w‖ * E := by
    intro s hs
    have hfl := hF.dist_flow_le hL hwP hz hs
    rw [hF.flow_zero hz (hF.Icc_subset hs), hdw] at hfl
    have hfl' : dist (φ (z, w) s) (z, 0) ≤ ‖w‖ * E := hfl.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_of_le_one_right Lf.coe_nonneg hs.2))
        (norm_nonneg _))
    rw [dist_eq_norm] at hfl'
    refine ⟨?_, ?_⟩
    · have := norm_fst_le (φ (z, w) s - (z, 0)); simp only [Prod.fst_sub] at this; linarith
    · have := norm_snd_le (φ (z, w) s - (z, 0)); simp only [Prod.snd_sub, sub_zero] at this
      linarith
  have hmemK : ∀ s ∈ Icc (0 : ℝ) 1, (φ (z, w) s).1 ∈ closedBall z r₀ := fun s hs => by
    rw [mem_closedBall, dist_eq_norm]; exact (hpos s hs).1.trans hwr
  -- the velocity moves by `O(‖w‖²)`
  have hvel : ∀ s ∈ Icc (0 : ℝ) 1, ‖(φ (z, w) s).2 - w‖ ≤ B * E ^ 2 * ‖w‖ ^ 2 := by
    have hder : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => (φ (z, w) s).2)
        (sprayAlong g φ (z, w) x) (Icc 0 1) x := fun x hx =>
      (show HasDerivAt (fun s => (φ (z, w) s).2) (sprayAlong g φ (z, w) x) x from
        (hF.deriv _ hwP x (hF.Icc_subset hx)).snd).hasDerivWithinAt
    have hbd : ∀ x ∈ Ico (0 : ℝ) 1, ‖sprayAlong g φ (z, w) x‖ ≤ B * E ^ 2 * ‖w‖ ^ 2 := by
      intro x hx
      have hxI := Ico_subset_Icc_self hx
      calc ‖sprayAlong g φ (z, w) x‖ ≤ B * ‖(φ (z, w) x).2‖ ^ 2 := hB _ (hmemK x hxI) _
        _ ≤ B * (‖w‖ * E) ^ 2 := by gcongr; exact (hpos x hxI).2
        _ = B * E ^ 2 * ‖w‖ ^ 2 := by ring
    intro s hs
    have h := norm_image_sub_le_of_norm_deriv_le_segment' hder hbd s hs
    have h0 : (φ (z, w) 0).2 = w := by rw [hF.init _ hwP]
    rw [h0] at h
    calc _ ≤ B * E ^ 2 * ‖w‖ ^ 2 * (s - 0) := h
      _ ≤ B * E ^ 2 * ‖w‖ ^ 2 * 1 := by gcongr; linarith [hs.2]
      _ = _ := mul_one _
  -- the spray along the geodesic is `Γ(z, w)` up to `O(‖w‖³)`
  have hspray : ∀ s ∈ Icc (0 : ℝ) 1, ‖sprayAlong g φ (z, w) s - Γp (z, w)‖ ≤
      B₁' * (E + B * E ^ 2) * ‖w‖ ^ 3 := by
    intro s hs
    rcases eq_or_ne w 0 with rfl | hw0
    · have hx := hpos s hs; simp only [norm_zero, zero_mul] at hx
      have h1 : (φ (z, 0) s).2 = 0 := norm_eq_zero.1 (le_antisymm hx.2 (norm_nonneg _))
      simp [sprayAlong, Γp, h1, christoffel_zero (hF.coercive _ (hKW (hmemK s hs))),
        christoffel_zero (hF.coercive z hzW)]
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    set l := ‖w‖
    set x := (φ (z, w) s).1
    set v := (φ (z, w) s).2
    have hxW : x ∈ W := hKW (hmemK s hs)
    have hsc : ∀ y ∈ W, ∀ u : E3, christoffel g (metricDeriv g) y u =
        l ^ 2 • christoffel g (metricDeriv g) y (l⁻¹ • u) := fun y hy u => by
      rw [← christoffel_smul (hF.coercive y hy), smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have hp1 : (x, l⁻¹ • v) ∈ K := by
      refine ⟨hmemK s hs, ?_⟩
      rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, norm_norm]
      rw [inv_mul_le_iff₀ hn]; exact (hpos s hs).2
    have hp2 : (z, l⁻¹ • w) ∈ K := by
      refine ⟨mem_closedBall_self hr₀.le, ?_⟩
      rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hn.ne']
      exact hE1
    have hmv := hKconv.norm_image_sub_le_of_norm_fderiv_le (f := Γp) (C := B₁') hdiff
      (fun p hp => (hB₁ p hp).trans (le_max_left _ _)) hp2 hp1
    have hdist : ‖(x, l⁻¹ • v) - (z, l⁻¹ • w)‖ ≤ E * l + B * E ^ 2 * l := by
      rw [Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub]
      refine max_le ?_ ?_
      · have := (hpos s hs).1; nlinarith [mul_nonneg hB0 (sq_nonneg E), hn.le]
      · rw [← smul_sub, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hn]
        have := hvel s hs
        nlinarith [mul_nonneg hE0.le hn.le, hn.le]
    have e1 : sprayAlong g φ (z, w) s - Γp (z, w) =
        l ^ 2 • (Γp (x, l⁻¹ • v) - Γp (z, l⁻¹ • w)) := by
      simp only [sprayAlong, Γp]
      rw [smul_sub, ← hsc x hxW v, ← hsc z hzW w]
    rw [e1, norm_smul, norm_pow, Real.norm_of_nonneg hn.le]
    calc l ^ 2 * ‖Γp (x, l⁻¹ • v) - Γp (z, l⁻¹ • w)‖
        ≤ l ^ 2 * (B₁' * (E * l + B * E ^ 2 * l)) := by
          gcongr; exact hmv.trans (mul_le_mul_of_nonneg_left hdist (le_max_right _ _))
      _ = B₁' * (E + B * E ^ 2) * l ^ 3 := by ring
  exact hspray

/-- **`exp_z w = z + w + ½ Γ(z, w) + O(‖w‖³)`** at a rest point `(z, 0)` of a geodesic family. -/
theorem exists_expG_quad (hF : IsGeodesicFamily g W C S δ T φ P) {z : E3}
    (hz : (z, (0 : E3)) ∈ P) :
    ∃ c, 0 ≤ c ∧ ∃ r > 0, ∀ w : E3, ‖w‖ < r → (z, w) ∈ P ∧
      ‖expG g φ (z, w) - (1 / 2 : ℝ) • christoffel g (metricDeriv g) z w‖ ≤ c * ‖w‖ ^ 3 := by
  obtain ⟨c, hc, r, hr, hn⟩ := exists_spray_near hF hz
  refine ⟨c, hc, r, hr, fun w hw => ⟨(hn w hw).1, ?_⟩⟩
  obtain ⟨hwP, hspray⟩ := hn w hw
  set Γp : E3 × E3 → E3 := fun p => christoffel g (metricDeriv g) p.1 p.2 with hΓp
  change ‖expG g φ (z, w) - (1 / 2 : ℝ) • Γp (z, w)‖ ≤ c * ‖w‖ ^ 3
  -- integrate: `expG − ½ Γ = ∫₀¹ (1 − s) (A s − Γ(z, w)) ds`
  have hAc : ContinuousOn (sprayAlong g φ (z, w)) (Icc 0 1) := by
    have hA := contDiffOn_sprayAlong hF.isOpen_W hF.contDiffOn_g hF.coercive hF.isCompact_C
      hF.C_subset hF.δ_pos hF.ball_subset hF.isOpen_P hF.init hF.deriv hF.mem
    have := hA.continuousOn.comp (Continuous.continuousOn (f := fun s : ℝ => ((z, w), s))
      (by fun_prop)) (fun s hs => ⟨hwP, hF.Icc_subset hs⟩)
    exact this
  have hint1 : IntervalIntegrable (fun s : ℝ => (1 - s) • sprayAlong g φ (z, w) (s * 1))
      MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    have h1 : ContinuousOn (fun s : ℝ => sprayAlong g φ (z, w) (s * 1)) (Icc 0 1) := by
      simpa using hAc
    exact (continuousOn_const.sub continuousOn_id).smul h1
  have hint2 : IntervalIntegrable (fun s : ℝ => (1 - s) • Γp (z, w)) MeasureTheory.volume 0 1 :=
    (continuous_const.sub continuous_id).smul continuous_const |>.intervalIntegrable _ _
  have hhalf : ∫ s in (0 : ℝ)..1, (1 - s) • Γp (z, w) = (1 / 2 : ℝ) • Γp (z, w) := by
    rw [intervalIntegral.integral_smul_const]
    congr 1
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id, integral_id]
    norm_num
  have hexp : expG g φ (z, w) = ∫ s in (0 : ℝ)..1, (1 - s) • sprayAlong g φ (z, w) (s * 1) := rfl
  have hdiffI : expG g φ (z, w) - (1 / 2 : ℝ) • Γp (z, w) =
      ∫ s in (0 : ℝ)..1, ((1 - s) • sprayAlong g φ (z, w) (s * 1) - (1 - s) • Γp (z, w)) := by
    rw [intervalIntegral.integral_sub hint1 hint2, hhalf, hexp]
  rw [hdiffI]
  have hpt : ∀ s ∈ uIoc (0 : ℝ) 1,
      ‖(1 - s) • sprayAlong g φ (z, w) (s * 1) - (1 - s) • Γp (z, w)‖ ≤
        c * ‖w‖ ^ 3 := by
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    have hsI : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2]), mul_one]
    calc (1 - s) * ‖sprayAlong g φ (z, w) s - Γp (z, w)‖
        ≤ 1 * ‖sprayAlong g φ (z, w) s - Γp (z, w)‖ := by gcongr; linarith [hs.1]
      _ ≤ _ := by rw [one_mul]; exact hspray s hsI
  have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  simpa using this

end Exp

/-! ## The inverse map to second order (abstract) -/

section Inverse

/-- `x = 0` if `‖x‖ ≤ C ε` for all small `ε > 0`. -/
theorem eq_zero_of_norm_le_mul {x : E3} {C ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ‖x‖ ≤ C * ε) : x = 0 := by
  by_contra hx
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  set ε := min ε₀ (‖x‖ / (2 * (|C| + 1)))
  have hε : 0 < ε := lt_min hε₀ (by positivity)
  have h1 := h ε hε (min_le_left _ _)
  have h2 : C * ε ≤ |C| * ε := mul_le_mul_of_nonneg_right (le_abs_self C) hε.le
  have h3 : ε ≤ ‖x‖ / (2 * (|C| + 1)) := min_le_right _ _
  have h4 : |C| * ε ≤ ‖x‖ / 2 := by
    calc |C| * ε ≤ (|C| + 1) * ε := by nlinarith [abs_nonneg C]
      _ ≤ (|C| + 1) * (‖x‖ / (2 * (|C| + 1))) := by gcongr
      _ = ‖x‖ / 2 := by field_simp
  linarith

/-- **The inverse of a map with a quadratic term.** If `ψ(z, E w) = w` for small `w`, with
`E w = z + w + ½ Q w + O(‖w‖³)` and `Q` quadratic, and `y ↦ ψ(z, y)` has a third-order Taylor
bound at `y = z`, then `ψ(z, z) = 0`, `∂_yψ(z, z) = id` and `D²_yψ(z, z)(v, v) = −Q v`. -/
theorem inv_taylor_eq {ψ : E3 × E3 → E3} {z : E3} {Ex Q : E3 → E3} {r K c ε₀ : ℝ}
    (hr : 0 < r) (hε₀ : 0 < ε₀) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hQ : ∀ (t : ℝ) (v : E3), Q (t • v) = t ^ 2 • Q v)
    (hT : ∀ h : E3, ‖h‖ < r → ‖ψ (z, z + h) - taylor2 ψ (z, z) ((0 : E3), h)‖ ≤ K * ‖h‖ ^ 3)
    (hE : ∀ w : E3, ‖w‖ < ε₀ → ‖Ex w - z - w - (1 / 2 : ℝ) • Q w‖ ≤ c * ‖w‖ ^ 3)
    (hinv : ∀ w : E3, ‖w‖ < ε₀ → ψ (z, Ex w) = w) :
    ψ (z, z) = 0 ∧ (∀ v, fderiv ℝ ψ (z, z) ((0 : E3), v) = v) ∧ ∀ v, bil ψ z v v = -Q v := by
  have hQ0 : Q 0 = 0 := by simpa using hQ 0 0
  have hEx0 : Ex 0 = z := by
    have := hE 0 (by simpa using hε₀)
    simp only [norm_zero, hQ0, smul_zero, sub_zero] at this
    have h3 : (0 : ℝ) ^ 3 = 0 := by norm_num
    rw [h3, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hψ0 : ψ (z, z) = 0 := by have := hinv 0 (by simpa using hε₀); rwa [hEx0] at this
  set Lc : E3 →L[ℝ] E3 := (fderiv ℝ ψ (z, z)).comp (ContinuousLinearMap.inr ℝ E3 E3) with hLc
  have hLc_apply : ∀ v, Lc v = fderiv ℝ ψ (z, z) ((0 : E3), v) := fun v => rfl
  set Mb := ‖iteratedFDeriv ℝ 2 ψ (z, z)‖
  have hMb : 0 ≤ Mb := norm_nonneg _
  have hbil : ∀ u v, ‖bil ψ z u v‖ ≤ Mb * ‖u‖ * ‖v‖ := norm_bil_le ψ z
  -- the shared setup along the ray `w = ε v`
  have key : ∀ v : E3, ∃ A, 0 ≤ A ∧ ∃ ε₁ > 0, ε₁ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
      ‖Ex (ε • v) - z - ε • v‖ ≤ ε ^ 2 * A ∧ ‖Ex (ε • v) - z‖ ≤ ε * (‖v‖ + A) ∧
      ‖(Ex (ε • v) - z - ε • v) - (ε ^ 2 / 2) • Q v‖ ≤ c * ε ^ 3 * ‖v‖ ^ 3 ∧
      ‖ε • v - (Lc (Ex (ε • v) - z) + (1 / 2 : ℝ) •
          bil ψ z (Ex (ε • v) - z) (Ex (ε • v) - z))‖ ≤ K * (ε * (‖v‖ + A)) ^ 3 := by
    intro v
    set n := ‖v‖
    have hn : 0 ≤ n := norm_nonneg v
    set A := ‖Q v‖ / 2 + c * n ^ 3
    have hA : 0 ≤ A := by positivity
    set ε₁ := min 1 (min (ε₀ / (2 * (n + 1))) (r / (2 * (n + A + 1))))
    have hε₁ : 0 < ε₁ := lt_min one_pos (lt_min (by positivity) (by positivity))
    refine ⟨A, hA, ε₁, hε₁, min_le_left _ _, fun ε hε hεle => ?_⟩
    have hε1 : ε ≤ 1 := hεle.trans (min_le_left _ _)
    have hεa : ε ≤ ε₀ / (2 * (n + 1)) := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hεb : ε ≤ r / (2 * (n + A + 1)) :=
      hεle.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hw : ‖ε • v‖ < ε₀ := by
      rw [norm_smul, Real.norm_of_nonneg hε.le]
      rw [le_div_iff₀ (by positivity)] at hεa
      nlinarith
    have hEw := hE _ hw
    rw [hQ, norm_smul, Real.norm_of_nonneg hε.le, smul_smul] at hEw
    have e1 : Ex (ε • v) - z - ε • v - (1 / 2 * ε ^ 2) • Q v =
        (Ex (ε • v) - z - ε • v) - (ε ^ 2 / 2) • Q v := by congr 1; congr 1; ring
    rw [e1] at hEw
    have hcub : c * (ε * n) ^ 3 = c * ε ^ 3 * n ^ 3 := by ring
    rw [hcub] at hEw
    have hD : ‖Ex (ε • v) - z - ε • v‖ ≤ ε ^ 2 * A := by
      have h1 : ‖Ex (ε • v) - z - ε • v‖ ≤ ‖(ε ^ 2 / 2) • Q v‖ + c * ε ^ 3 * n ^ 3 := by
        have := norm_sub_norm_le (Ex (ε • v) - z - ε • v) ((ε ^ 2 / 2) • Q v); linarith
      rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h1
      have h2 : c * ε ^ 3 * n ^ 3 ≤ c * ε ^ 2 * n ^ 3 := by
        have : ε ^ 3 ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
        gcongr
      calc _ ≤ ε ^ 2 / 2 * ‖Q v‖ + c * ε ^ 3 * n ^ 3 := h1
        _ ≤ ε ^ 2 / 2 * ‖Q v‖ + c * ε ^ 2 * n ^ 3 := by linarith
        _ = ε ^ 2 * A := by ring
    have hh : ‖Ex (ε • v) - z‖ ≤ ε * (n + A) := by
      have e2 : Ex (ε • v) - z = ε • v + (Ex (ε • v) - z - ε • v) := by abel
      rw [e2]
      calc _ ≤ ‖ε • v‖ + ‖Ex (ε • v) - z - ε • v‖ := norm_add_le _ _
        _ ≤ ε * n + ε ^ 2 * A := by
            rw [norm_smul, Real.norm_of_nonneg hε.le]; linarith
        _ ≤ ε * n + ε * A := by
            have h2 : ε ^ 2 ≤ ε := by nlinarith
            have := mul_le_mul_of_nonneg_right h2 hA; linarith
        _ = ε * (n + A) := by ring
    have hhr : ‖Ex (ε • v) - z‖ < r := by
      rw [le_div_iff₀ (by positivity)] at hεb
      nlinarith
    refine ⟨hD, hh, hEw, ?_⟩
    have hTh := hT _ hhr
    rw [add_sub_cancel, hinv _ hw, taylor2_eq, hψ0, zero_add] at hTh
    calc _ ≤ K * ‖Ex (ε • v) - z‖ ^ 3 := hTh
      _ ≤ K * (ε * (n + A)) ^ 3 := by gcongr
  -- first order: `∂_yψ(z, z) = id`
  have h1 : ∀ v, Lc v = v := by
    intro v
    obtain ⟨A, hA, ε₁, hε₁, hε₁1, hk⟩ := key v
    set n := ‖v‖
    have hn : 0 ≤ n := norm_nonneg v
    set C1 := K * (n + A) ^ 3 + ‖Lc‖ * A + 1 / 2 * Mb * (n + A) ^ 2
    have := eq_zero_of_norm_le_mul (x := v - Lc v) (C := C1) hε₁ (fun ε hε hεle => by
      obtain ⟨hD, hh, -, hR⟩ := hk ε hε hεle
      have hε1 : ε ≤ 1 := hεle.trans hε₁1
      set h := Ex (ε • v) - z
      have e : ε • (v - Lc v) = (ε • v - (Lc h + (1 / 2 : ℝ) • bil ψ z h h)) +
          Lc (h - ε • v) + (1 / 2 : ℝ) • bil ψ z h h := by
        rw [map_sub Lc h (ε • v), map_smul, smul_sub]; abel
      have hb : ‖(1 / 2 : ℝ) • bil ψ z h h‖ ≤ 1 / 2 * Mb * (ε * (n + A)) ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        have := hbil h h
        have hh2 : ‖h‖ * ‖h‖ ≤ (ε * (n + A)) ^ 2 := by
          rw [← sq]; exact pow_le_pow_left₀ (norm_nonneg _) hh 2
        nlinarith [mul_nonneg hMb (mul_nonneg (norm_nonneg h) (norm_nonneg h))]
      have hl : ‖Lc (h - ε • v)‖ ≤ ‖Lc‖ * (ε ^ 2 * A) :=
        (Lc.le_opNorm _).trans (mul_le_mul_of_nonneg_left hD (norm_nonneg _))
      have hsum : ε * ‖v - Lc v‖ ≤ ε ^ 2 * C1 := by
        have h0 : ε * ‖v - Lc v‖ = ‖ε • (v - Lc v)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hε.le]
        rw [h0, e]
        have hp3 : (ε * (n + A)) ^ 3 ≤ ε ^ 2 * (n + A) ^ 3 := by
          rw [mul_pow]
          have : ε ^ 3 ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
          have : 0 ≤ (n + A) ^ 3 := by positivity
          nlinarith
        calc _ ≤ ‖ε • v - (Lc h + (1 / 2 : ℝ) • bil ψ z h h)‖ + ‖Lc (h - ε • v)‖ +
              ‖(1 / 2 : ℝ) • bil ψ z h h‖ := norm_add₃_le
          _ ≤ K * (ε * (n + A)) ^ 3 + ‖Lc‖ * (ε ^ 2 * A) + 1 / 2 * Mb * (ε * (n + A)) ^ 2 := by
              gcongr
          _ ≤ K * (ε ^ 2 * (n + A) ^ 3) + ‖Lc‖ * (ε ^ 2 * A) +
              1 / 2 * Mb * (ε * (n + A)) ^ 2 := by gcongr
          _ = ε ^ 2 * C1 := by ring
      have : ε * ‖v - Lc v‖ ≤ ε * (C1 * ε) := by
        have e3 : ε * (C1 * ε) = ε ^ 2 * C1 := by ring
        rw [e3]; exact hsum
      exact le_of_mul_le_mul_left this hε)
    exact (sub_eq_zero.1 this).symm
  refine ⟨hψ0, fun v => by rw [← hLc_apply]; exact h1 v, fun v => ?_⟩
  -- second order: `D²_yψ(z, z)(v, v) = −Q v`
  obtain ⟨A, hA, ε₁, hε₁, hε₁1, hk⟩ := key v
  set n := ‖v‖
  have hn : 0 ≤ n := norm_nonneg v
  set C2 := 2 * (c * n ^ 3 + 1 / 2 * (Mb * (2 * n * A + A ^ 2)) + K * (n + A) ^ 3)
  have := eq_zero_of_norm_le_mul (x := bil ψ z v v + Q v) (C := C2) hε₁ (fun ε hε hεle => by
    obtain ⟨hD, hh, hDQ, hR⟩ := hk ε hε hεle
    have hε1 : ε ≤ 1 := hεle.trans hε₁1
    set h := Ex (ε • v) - z
    set D := h - ε • v
    have hhD : h = ε • v + D := by simp [D]
    have hLh : Lc h = h := h1 h
    rw [hLh] at hR
    have e : (ε ^ 2 / 2) • (bil ψ z v v + Q v) =
        ((ε ^ 2 / 2) • Q v - D) + (1 / 2 : ℝ) • ((ε ^ 2) • bil ψ z v v - bil ψ z h h) -
          (ε • v - (h + (1 / 2 : ℝ) • bil ψ z h h)) := by
      simp only [D, smul_add, smul_sub, smul_smul]
      have : (1 / 2 : ℝ) * ε ^ 2 = ε ^ 2 / 2 := by ring
      rw [this]; abel
    have ebil : (ε ^ 2) • bil ψ z v v - bil ψ z h h =
        -(ε • bil ψ z v D + ε • bil ψ z D v + bil ψ z D D) := by
      rw [hhD]
      simp only [map_add, map_smul, add_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_add, smul_smul]
      rw [sq]; abel
    have hbb : ‖(ε ^ 2) • bil ψ z v v - bil ψ z h h‖ ≤ Mb * (2 * n * A + A ^ 2) * ε ^ 3 := by
      rw [ebil, norm_neg]
      have b1 := hbil v D; have b2 := hbil D v; have b3 := hbil D D
      have hDn : 0 ≤ ‖D‖ := norm_nonneg _
      calc _ ≤ ‖ε • bil ψ z v D‖ + ‖ε • bil ψ z D v‖ + ‖bil ψ z D D‖ := norm_add₃_le
        _ = ε * ‖bil ψ z v D‖ + ε * ‖bil ψ z D v‖ + ‖bil ψ z D D‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hε.le]
        _ ≤ ε * (Mb * n * ‖D‖) + ε * (Mb * ‖D‖ * n) + Mb * ‖D‖ * ‖D‖ := by gcongr
        _ ≤ ε * (Mb * n * (ε ^ 2 * A)) + ε * (Mb * (ε ^ 2 * A) * n) +
            Mb * (ε ^ 2 * A) * (ε ^ 2 * A) := by gcongr
        _ = Mb * (2 * n * A) * ε ^ 3 + Mb * A ^ 2 * ε ^ 4 := by ring
        _ ≤ Mb * (2 * n * A) * ε ^ 3 + Mb * A ^ 2 * ε ^ 3 := by
            have : ε ^ 4 ≤ ε ^ 3 := by
              have := pow_le_pow_of_le_one hε.le hε1 (show 3 ≤ 4 by norm_num); exact this
            gcongr
        _ = _ := by ring
    have hp3 : (ε * (n + A)) ^ 3 = ε ^ 3 * (n + A) ^ 3 := by ring
    have hsum : ε ^ 2 / 2 * ‖bil ψ z v v + Q v‖ ≤ ε ^ 3 * (C2 / 2) := by
      have h0 : ε ^ 2 / 2 * ‖bil ψ z v v + Q v‖ = ‖(ε ^ 2 / 2) • (bil ψ z v v + Q v)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [h0, e]
      have hDQ' : ‖(ε ^ 2 / 2) • Q v - D‖ ≤ c * ε ^ 3 * n ^ 3 := by rw [norm_sub_rev]; exact hDQ
      calc _ ≤ ‖((ε ^ 2 / 2) • Q v - D) + (1 / 2 : ℝ) • ((ε ^ 2) • bil ψ z v v - bil ψ z h h)‖ +
            ‖ε • v - (h + (1 / 2 : ℝ) • bil ψ z h h)‖ := norm_sub_le _ _
        _ ≤ ‖(ε ^ 2 / 2) • Q v - D‖ + ‖(1 / 2 : ℝ) • ((ε ^ 2) • bil ψ z v v - bil ψ z h h)‖ +
            ‖ε • v - (h + (1 / 2 : ℝ) • bil ψ z h h)‖ := by gcongr; exact norm_add_le _ _
        _ ≤ c * ε ^ 3 * n ^ 3 + 1 / 2 * (Mb * (2 * n * A + A ^ 2) * ε ^ 3) +
            K * (ε * (n + A)) ^ 3 := by
            gcongr
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; gcongr
        _ = ε ^ 3 * (C2 / 2) := by rw [hp3]; ring
    have : ε ^ 2 * ‖bil ψ z v v + Q v‖ ≤ ε ^ 2 * (C2 * ε) := by
      have e3 : ε ^ 2 * (C2 * ε) = 2 * (ε ^ 3 * (C2 / 2)) := by ring
      rw [e3]; linarith
    exact le_of_mul_le_mul_left this (by positivity))
  exact eq_neg_of_add_eq_zero_left this

end Inverse

/-! ## T1: the second derivative of the inverse launch map is the Christoffel acceleration -/

section T1

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3} {C S : Set (E3 × E3)} {δ T : ℝ}
  {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

/-- **T1.** Let `ψ` invert the exponential map of a geodesic family at `z`, `ψ(z, exp_z w) = w`
for `‖w‖ < ε₀`, and be `C³` near `(z, z)` with `‖D³ψ‖ ≤ M₃` there (#1750's `exists_uniform_C3`).
Then `ψ(z, z) = 0`, `∂_yψ(z, z)(0, v) = v`, and `D²_yψ(z, z)(v, v) = −Γ(z, v)`, where
`Γ(z, v) = christoffel g (metricDeriv g) z v` is the geodesic acceleration (`γ'' = Γ(γ, γ')`;
in index notation `Γ(z, v)ᵐ = −Γᵐᵢⱼ vⁱ vʲ`, `christoffel_apply_eq_chr`). -/
theorem inv_first_second (hF : IsGeodesicFamily g W C S δ T φ P) {z : E3}
    (hz : (z, (0 : E3)) ∈ P) {ψ : E3 × E3 → E3} {r M₃ ε₀ : ℝ} (hr : 0 < r) (hε₀ : 0 < ε₀)
    (hC3 : ∀ p ∈ ball (z, z) r, ContDiffAt ℝ 3 ψ p)
    (hM3 : ∀ p ∈ ball (z, z) r, ‖iteratedFDeriv ℝ 3 ψ p‖ ≤ M₃)
    (hinv : ∀ w : E3, ‖w‖ < ε₀ → ψ (z, expMap g φ (z, w)) = w) :
    ψ (z, z) = 0 ∧ (∀ v, fderiv ℝ ψ (z, z) ((0 : E3), v) = v) ∧
      ∀ v, bil ψ z v v = -christoffel g (metricDeriv g) z v := by
  have hzW : z ∈ W :=
    (hF.C_subset (hF.ball_subset _ (hF.mem_self hz) (mem_closedBall_self hF.δ_pos.le))).1
  obtain ⟨c, hc, r', hr', hq⟩ := exists_expG_quad hF hz
  have hM0 : 0 ≤ M₃ := (norm_nonneg _).trans (hM3 _ (mem_ball_self hr))
  refine inv_taylor_eq (Ex := fun w => expMap g φ (z, w)) (r := r) (K := M₃ / 2) (c := c)
    (ε₀ := min ε₀ r') hr (lt_min hε₀ hr') (by positivity) hc
    (fun t v => christoffel_smul (hF.coercive z hzW) v t) ?_ ?_
    (fun w hw => hinv w (hw.trans_le (min_le_left _ _)))
  · intro h hh
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (z, z) + t • ((0 : E3), h) ∈ ball (z, z) r := by
      intro t ht
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      have : ‖((0 : E3), h)‖ = ‖h‖ := by simp [Prod.norm_def]
      rw [this]
      calc t * ‖h‖ ≤ 1 * ‖h‖ := by gcongr; exact ht.2
        _ < r := by rw [one_mul]; exact hh
    have hT := taylor2_remainder_le (f := ψ) (x := (z, z)) (y := ((0 : E3), h)) (M := M₃)
      (fun t ht => hC3 _ (hseg t ht)) (fun t ht => hM3 _ (hseg t ht))
    have e : (z, z) + ((0 : E3), h) = (z, z + h) := by ext <;> simp
    have hn : ‖((0 : E3), h)‖ = ‖h‖ := by simp [Prod.norm_def]
    rw [e, hn] at hT
    exact hT
  · intro w hw
    obtain ⟨-, hb⟩ := hq w (hw.trans_le (min_le_right _ _))
    have e : expMap g φ (z, w) - z - w = expG g φ (z, w) := by simp [expMap]; abel
    change ‖expMap g φ (z, w) - z - w - (1 / 2 : ℝ) • christoffel g (metricDeriv g) z w‖ ≤ _
    rw [e]; exact hb

/-- **The own bend is the Christoffel acceleration**: under the hypotheses of
`inv_first_second`, `κ_z(θ) = (1/(2a)) Γ(z, ω(θ))₀`. -/
theorem ownKappa_eq_christoffel (hF : IsGeodesicFamily g W C S δ T φ P) {z : E3}
    (hz : (z, (0 : E3)) ∈ P) {ψ : E3 × E3 → E3} {r M₃ ε₀ a : ℝ} (ha : a ≠ 0) (hr : 0 < r)
    (hε₀ : 0 < ε₀) (hC3 : ∀ p ∈ ball (z, z) r, ContDiffAt ℝ 3 ψ p)
    (hM3 : ∀ p ∈ ball (z, z) r, ‖iteratedFDeriv ℝ 3 ψ p‖ ≤ M₃)
    (hinv : ∀ w : E3, ‖w‖ < ε₀ → ψ (z, expMap g φ (z, w)) = w) (θ : ℝ) :
    ownKappa a ψ z θ = (1 / (2 * a)) * christoffel g (metricDeriv g) z (omegaθ θ) 0 := by
  rw [ownKappa_eq ha, (inv_first_second hF hz hr hε₀ hC3 hM3 hinv).2.2]
  simp only [PiLp.neg_apply]
  ring

end T1

/-! ## The Christoffel acceleration in index form -/

section Index

open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (chr chrL gmat e e_apply sum_gmat_chr
  isUnit_det_gmat dg dg_symm)

/-- Coordinates of a vector in the standard basis. -/
theorem eq_sum_e (u : E3) : u = ∑ l, u l • e l := by
  ext i; fin_cases i <;> simp [Fin.sum_univ_three, e_apply]

/-- **Index form.** For a symmetric positive definite `C¹` metric, the geodesic acceleration is
`Γ(x, v)ᵐ = −Σᵢⱼ Γᵐᵢⱼ(x) vⁱ vʲ` with `Γᵐᵢⱼ = chr g x m i j` (`PolarCapScatChart3D.chr`), so
`γ'' = Γ(γ, γ')` is the usual `γ''ᵐ + Γᵐᵢⱼ γ'ⁱ γ'ʲ = 0`. -/
theorem christoffel_apply_eq_chr {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} (hg : Differentiable ℝ g)
    (hsym : ∀ z a b, g z a b = g z b a) (hpos : ∀ w a, a ≠ 0 → 0 < g w a a) {x : E3}
    (hx : IsCoercive (g x)) (v : E3) (m : Fin 3) :
    christoffel g (metricDeriv g) x v m = -∑ i, ∑ j, chr g x m i j * v i * v j := by
  set b : E3 := ∑ k, (-∑ i, ∑ j, chr g x k i j * v i * v j) • e k with hbdef
  have hbm : b m = -∑ i, ∑ j, chr g x m i j * v i * v j := by
    fin_cases m <;> simp [b, Fin.sum_univ_three, e_apply]
  rw [← hbm]
  set a := christoffel g (metricDeriv g) x v
  set D := fderiv ℝ g x
  have ha : ∀ w, g x a w = -(D v v w - (1 / 2 : ℝ) * D w v v) := fun w => by
    have h1 := solveLM_spec hx (-koszulCLM (metricDeriv g) x v) w
    simp only [a, christoffel]
    rw [h1, koszulCLM_metricDeriv]
    simp [koszulLin, D]
  have hdet := isUnit_det_gmat hpos x
  have hsy : ∀ k i j : Fin 3, D (e k) (e i) (e j) = D (e k) (e j) (e i) := fun k i j => by
    have := dg_symm hg hsym x k i j; simpa [dg, D] using this
  have hb : ∀ l : Fin 3, g x b (e l) = g x a (e l) := by
    intro l
    have hS : ∀ i j : Fin 3, g x (e 0) (e l) * chr g x 0 i j + g x (e 1) (e l) * chr g x 1 i j +
        g x (e 2) (e l) * chr g x 2 i j =
          (D (e i) (e l) (e j) + D (e j) (e l) (e i) - D (e l) (e i) (e j)) / 2 := by
      intro i j
      have := sum_gmat_chr hsym hdet l i j
      simpa [Fin.sum_univ_three, gmat, chrL, dg, D] using this
    rw [ha]
    have hv := eq_sum_e v
    have hl : D v v (e l) = ∑ i, ∑ j, v i * v j * D (e i) (e j) (e l) := by
      conv_lhs => rw [hv]
      simp [Fin.sum_univ_three, map_add, map_smul]; ring
    have hl2 : D (e l) v v = ∑ i, ∑ j, v i * v j * D (e l) (e i) (e j) := by
      conv_lhs => rw [hv]
      simp [Fin.sum_univ_three, map_add, map_smul]; ring
    have hgb : g x b (e l) = ∑ k, (-∑ i, ∑ j, chr g x k i j * v i * v j) * g x (e k) (e l) := by
      simp [b, map_sum, map_smul]
    rw [hl, hl2, hgb]
    simp only [Fin.sum_univ_three]
    linear_combination
      (-(v 0 * v 0)) * hS 0 0 +
      (-(v 0 * v 0) / 2) * hsy 0 l 0 +
      (-(v 0 * v 0) / 2) * hsy 0 l 0 +
      (-(v 0 * v 1)) * hS 0 1 +
      (-(v 0 * v 1) / 2) * hsy 0 l 1 +
      (-(v 0 * v 1) / 2) * hsy 1 l 0 +
      (-(v 0 * v 2)) * hS 0 2 +
      (-(v 0 * v 2) / 2) * hsy 0 l 2 +
      (-(v 0 * v 2) / 2) * hsy 2 l 0 +
      (-(v 1 * v 0)) * hS 1 0 +
      (-(v 1 * v 0) / 2) * hsy 1 l 0 +
      (-(v 1 * v 0) / 2) * hsy 0 l 1 +
      (-(v 1 * v 1)) * hS 1 1 +
      (-(v 1 * v 1) / 2) * hsy 1 l 1 +
      (-(v 1 * v 1) / 2) * hsy 1 l 1 +
      (-(v 1 * v 2)) * hS 1 2 +
      (-(v 1 * v 2) / 2) * hsy 1 l 2 +
      (-(v 1 * v 2) / 2) * hsy 2 l 1 +
      (-(v 2 * v 0)) * hS 2 0 +
      (-(v 2 * v 0) / 2) * hsy 2 l 0 +
      (-(v 2 * v 0) / 2) * hsy 0 l 2 +
      (-(v 2 * v 1)) * hS 2 1 +
      (-(v 2 * v 1) / 2) * hsy 2 l 1 +
      (-(v 2 * v 1) / 2) * hsy 1 l 2 +
      (-(v 2 * v 2)) * hS 2 2 +
      (-(v 2 * v 2) / 2) * hsy 2 l 2 +
      (-(v 2 * v 2) / 2) * hsy 2 l 2
  -- `g x (a − b) = 0` on the basis, so `a = b` by coercivity
  have hz : ∀ w, g x (a - b) w = 0 := by
    intro w
    rw [eq_sum_e w]
    simp [map_sum, map_smul, map_sub, hb]
  obtain ⟨C, hC, hco⟩ := hx
  have h0 := hco (a - b)
  rw [hz] at h0
  have : ‖a - b‖ = 0 := by
    by_contra hne
    have hp : 0 < ‖a - b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have := mul_pos (mul_pos hC hp) hp
    linarith
  rw [sub_eq_zero.1 (norm_eq_zero.1 this)]

end Index

/-! ## The own bend in chart Christoffel symbols, and the box radius (T1 tie, T2) -/

section Tie

open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (chr e e_apply chr_symm)

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {ψ : E3 × E3 → E3} {z : E3}

/-- With T1 (`hT1`, from `inv_first_second`) and the index form:
`D²_yψ(z, z)(v, v)ᵐ = Σᵢⱼ Γᵐᵢⱼ(z) vⁱ vʲ`. -/
theorem bil_apply_eq_chr (hg : Differentiable ℝ g) (hsym : ∀ z a b, g z a b = g z b a)
    (hpos : ∀ w a, a ≠ 0 → 0 < g w a a) (hz : IsCoercive (g z))
    (hT1 : ∀ v, bil ψ z v v = -christoffel g (metricDeriv g) z v) (v : E3) (m : Fin 3) :
    bil ψ z v v m = ∑ i, ∑ j, chr g z m i j * v i * v j := by
  rw [hT1, PiLp.neg_apply, christoffel_apply_eq_chr hg hsym hpos hz, neg_neg]

/-- **The own bend coefficients are `C2`'s `a1C, a2C, bC` at the launch point** (box radius
`ρ`, `a = 1/ρ`): `ownA₁ = −ρ Γ⁰₁₁(z)/2`, `ownA₂ = −ρ Γ⁰₂₂(z)/2`, `ownB = −ρ Γ⁰₁₂(z)/2`. -/
theorem own_eq_chr (hg : Differentiable ℝ g) (hsym : ∀ z a b, g z a b = g z b a)
    (hpos : ∀ w a, a ≠ 0 → 0 < g w a a) (hz : IsCoercive (g z))
    (hT1 : ∀ v, bil ψ z v v = -christoffel g (metricDeriv g) z v) (ρ : ℝ) :
    ownA₁ (1 / ρ) ψ z = -(ρ * chr g z 0 1 1) / 2 ∧ ownA₂ (1 / ρ) ψ z = -(ρ * chr g z 0 2 2) / 2 ∧
      ownB (1 / ρ) ψ z = -(ρ * chr g z 0 1 2) / 2 := by
  have hb := bil_apply_eq_chr hg hsym hpos hz hT1
  have h11 := hb (ei 1) 0
  have h22 := hb (ei 2) 0
  have h33 := hb (ei 1 + ei 2) 0
  have hs := chr_symm hg hsym z 0 2 1
  simp only [Fin.sum_univ_three, ei, PiLp.add_apply, PiLp.single_apply] at h11 h22 h33
  norm_num at h11 h22 h33
  refine ⟨?_, ?_, ?_⟩
  · simp only [ownA₁, ei]; rw [h11]; field_simp
  · simp only [ownA₂, ei]; rw [h22]; field_simp
  · have h12 : bil ψ z (ei 1) (ei 2) 0 + bil ψ z (ei 2) (ei 1) 0 =
        chr g z 0 1 2 + chr g z 0 2 1 := by
      simp only [ei]; linarith [h33, h11, h22]
    simp only [ownB]; rw [h12, hs]; field_simp; ring

/-- **T2: the own bend against the chart class, with the box radius `ρ_j` and the point's own
`ρ(z)`.** If the class bound holds at `z` in the chart's own normalisation,
`κ_c ≤ −(ρ(z)/2) Σ Γ⁰ᵢⱼ(z) ωⁱωʲ` for unit tangential `ω(θ)`, and `ρ(z) ≤ e^{1/4} ρ_j`, then the
own bend of the box (`a = 1/ρ_j`) satisfies `κ_z(θ) ≥ e^{−1/4} κ_c`. Which class field gives the
pointwise hypothesis `hκ` is the plan owner's (box-data thread's question about CHART_CLASS
field 4, 12-31); this lemma only does the conversion. -/
theorem ownKappa_ge_class (hg : Differentiable ℝ g) (hsym : ∀ z a b, g z a b = g z b a)
    (hpos : ∀ w a, a ≠ 0 → 0 < g w a a) (hz : IsCoercive (g z))
    (hT1 : ∀ v, bil ψ z v v = -christoffel g (metricDeriv g) z v) {ρj ρz κc : ℝ}
    (hρj : 0 < ρj) (hρz : 0 < ρz) (hρ : ρz ≤ Real.exp (1 / 4) * ρj) (hκc : 0 ≤ κc)
    (hκ : ∀ θ, κc ≤ -(ρz / 2) * ∑ i, ∑ j, chr g z 0 i j * omegaθ θ i * omegaθ θ j) (θ : ℝ) :
    Real.exp (-(1 / 4)) * κc ≤ ownKappa (1 / ρj) ψ z θ := by
  rw [ownKappa_eq (by positivity), bil_apply_eq_chr hg hsym hpos hz hT1]
  set sc := ∑ i, ∑ j, chr g z 0 i j * omegaθ θ i * omegaθ θ j
  have h1 := hκ θ
  have hq : 0 ≤ -(ρz / 2) * sc := hκc.trans h1
  have hrat : Real.exp (-(1 / 4)) ≤ ρj / ρz := by
    rw [le_div_iff₀ hρz, Real.exp_neg]
    have := Real.exp_pos (1 / 4)
    rw [inv_mul_le_iff₀ this]; linarith
  have e : -(1 / (2 * (1 / ρj))) * sc = (ρj / ρz) * (-(ρz / 2) * sc) := by
    field_simp
  rw [e]
  calc Real.exp (-(1 / 4)) * κc ≤ (ρj / ρz) * κc := by gcongr
    _ ≤ (ρj / ρz) * (-(ρz / 2) * sc) := by gcongr

end Tie

/-! ## K5b near part: the normal acceleration along a short launch -/

section NearBend

open MathlibExt.Analysis.Scattering.MetricSphereToEuclideanJacobian3D (flow_smul scaleVel_apply)

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3} {C S : Set (E3 × E3)} {δ T : ℝ}
  {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

/-- **The launch ray is the geodesic**: `exp_z(s u) = γ_u(s)` for `|s| ≤ 1` (flow homogeneity). -/
theorem expMap_smul_eq_flow (hF : IsGeodesicFamily g W C S δ T φ P) {z u : E3} (hu : (z, u) ∈ P)
    {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (hsu : (z, s • u) ∈ P) :
    expMap g φ (z, s • u) = (φ (z, u) s).1 := by
  have h1 : (1 : ℝ) ∈ Ioo (-T) T := ⟨by linarith [hF.one_lt], hF.one_lt⟩
  have hsT : s * 1 ∈ Ioo (-T) T :=
    ⟨by linarith [hs.1, hF.one_lt], by linarith [hs.2, hF.one_lt]⟩
  have := flow_smul hF hu hsu h1 hsT
  rw [← hF.flow_one hsu, this, scaleVel_apply, mul_one]

/-- **K5b near part** (`LaunchStayPositive3D.stays_pos_of_weight`'s `hbend`, near the diagonal).
Along the launch `s ↦ exp_z(s u)`, `|s| ≤ 1`, which is the geodesic `γ_u(s)`, the normal
coordinate `X(s) = γ_u(s)₀` has `X′ = γ_u′₀`, `X″ = Γ(γ_u, γ_u′)₀`, and
`X″(s) ≥ Γ(z, u)₀ − c₃ ‖u‖³` on the whole of `[-1, 1]`, for `‖u‖ < r`. With T1,
`Γ(z, u)₀ = −D²_yψ(z, z)(u, u)₀`; for tangential `u = ‖u‖ ω(θ)` this is `2a ‖u‖² κ_z(θ)`
(`ownKappa_eq`), so the relative dip is `c₃ ‖u‖ / (2a κ_z)`. -/
theorem near_bend (hF : IsGeodesicFamily g W C S δ T φ P) {z : E3} (hz : (z, (0 : E3)) ∈ P) :
    ∃ c₃, 0 ≤ c₃ ∧ ∃ r > 0, ∀ u : E3, ‖u‖ < r → ∀ s ∈ Icc (-1 : ℝ) 1,
      expMap g φ (z, s • u) = (φ (z, u) s).1 ∧
      HasDerivAt (fun s => (φ (z, u) s).1) (φ (z, u) s).2 s ∧
      HasDerivAt (fun s => (φ (z, u) s).2) (sprayAlong g φ (z, u) s) s ∧
      christoffel g (metricDeriv g) z u 0 - c₃ * ‖u‖ ^ 3 ≤ sprayAlong g φ (z, u) s 0 := by
  have hzW : z ∈ W :=
    (hF.C_subset (hF.ball_subset _ (hF.mem_self hz) (mem_closedBall_self hF.δ_pos.le))).1
  obtain ⟨c, hc, r, hr, hn⟩ := exists_spray_near hF hz
  refine ⟨c, hc, r, hr, fun u hu s hs => ?_⟩
  have huP := (hn u hu).1
  have hsu : ‖s • u‖ < r := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |s| * ‖u‖ ≤ 1 * ‖u‖ := by gcongr; exact abs_le.2 hs
      _ < r := by rw [one_mul]; exact hu
  have hsT : s ∈ Ioo (-T) T := ⟨by linarith [hs.1, hF.one_lt], by linarith [hs.2, hF.one_lt]⟩
  have hd := hF.deriv _ huP s hsT
  refine ⟨expMap_smul_eq_flow hF huP hs (hn _ hsu).1, hd.fst, hd.snd, ?_⟩
  -- the bound on `[0, 1]`, and on `[-1, 0]` through the launch `-u`
  have hb : ‖sprayAlong g φ (z, u) s - christoffel g (metricDeriv g) z u‖ ≤ c * ‖u‖ ^ 3 := by
    rcases le_total 0 s with h0 | h0
    · exact (hn u hu).2 s ⟨h0, hs.2⟩
    · have hnu : ‖(-1 : ℝ) • u‖ < r := by simpa using hu
      have hnuP := (hn _ hnu).1
      have h1 : (-s) ∈ Ioo (-T) T := ⟨by linarith [hs.2, hF.one_lt], by linarith [hs.1, hF.one_lt]⟩
      have h2 : (-1 : ℝ) * -s ∈ Ioo (-T) T := by rw [neg_one_mul, neg_neg]; exact hsT
      have hfl := flow_smul hF huP hnuP h1 h2
      rw [neg_one_mul, neg_neg, scaleVel_apply] at hfl
      have hxW : (φ (z, u) s).1 ∈ W := (hF.C_subset (hF.mem_C huP hsT)).1
      have hsp : sprayAlong g φ (z, (-1 : ℝ) • u) (-s) = sprayAlong g φ (z, u) s := by
        simp only [sprayAlong, hfl]
        rw [christoffel_smul (hF.coercive _ hxW)]; norm_num
      have hcz : christoffel g (metricDeriv g) z ((-1 : ℝ) • u) =
          christoffel g (metricDeriv g) z u := by
        rw [christoffel_smul (hF.coercive _ hzW)]; norm_num
      have := (hn _ hnu).2 (-s) ⟨by linarith, by linarith [hs.1]⟩
      rwa [hsp, hcz, norm_smul, norm_neg, norm_one, one_mul] at this
  have hco := abs_apply_le (sprayAlong g φ (z, u) s - christoffel g (metricDeriv g) z u) 0
  rw [PiLp.sub_apply] at hco
  linarith [(abs_le.1 (hco.trans hb)).1]

end NearBend

end MathlibExt.Analysis.Scattering.BoxModelChristoffel3D
