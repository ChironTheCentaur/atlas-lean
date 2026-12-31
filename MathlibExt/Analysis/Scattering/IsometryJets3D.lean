/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D

/-!
# Jets of an isometry between two metrics (nonlinear rigidity, rung L-B1)

`Φ` is `C²` on an open set `U` and an isometry there from `g₁` to `g₂`:
`g₂ (Φ z) (DΦ z a) (DΦ z b) = g₁ z a b`. The Christoffel accelerations are main's
`christoffel g (metricDeriv g)` (the TRUE derivative fields; `γ'' = christoffel g Dg γ γ'`).

## Main results

* `isometry_fderiv_key`: the differentiated isometry identity at `z`.
* `isometry_fderiv2` (a): `D²Φ z u u = Γ₂(Φ z, DΦ z u) - DΦ z Γ₁(z, u)`, and
  `isometry_fderiv2_polar`, the polarised form.
* `isometry_norm_fderiv_le` (b): `‖DΦ z‖ ≤ √(C₁ / c₂)` when `‖g₁ z‖ ≤ C₁` and `g₂ (Φ z)` is
  `c₂`-coercive.
* `isometry_norm_fderiv2_apply_le`, `isometry_norm_fderiv2_le` (c): with `‖Dgᵢ‖ ≤ Mᵢ`,
  `‖D²Φ z u u‖ ≤ K ‖u‖²` and `‖D²Φ z‖ ≤ K`,
  `K = isoJet2 c₁ c₂ C₁ M₁ M₂ = (3/2) M₂ C₁ / c₂² + √(C₁ / c₂) (3/2) M₁ / c₁`.

Orders `k ≥ 3` are not here (planner RULING 9: the limit level gets `C^∞` by exp intertwining).

No mathematical novelty is claimed: an isometry maps the Levi-Civita connection of `g₁` to that of
`g₂` (do Carmo, *Riemannian Geometry*, Ch. 2; P. Stefanov, G. Uhlmann, A. Vasy, Ann. of Math. 194
(2021), arXiv:1702.03638, the continuity argument in the level).
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D

namespace MathlibExt.Analysis.Scattering.IsometryJets3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {g₁ g₂ : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {Φ : E3 → E3} {U : Set E3}

/-- The Christoffel identity for the true derivative field:
`g x (Γ(x, v)) w = -koszulLin g x v w`. -/
lemma metric_christoffel_apply {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {x : E3} (hx : IsCoercive (g x))
    (v w : E3) : g x (christoffel g (metricDeriv g) x v) w = -koszulLin g x v w := by
  rw [christoffel, solveLM_spec hx, neg_apply, koszulCLM_metricDeriv]

lemma koszulLin_apply' (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (x v w : E3) :
    koszulLin g x v w = fderiv ℝ g x v v w - (1 / 2) * fderiv ℝ g x w v v := by
  simp [koszulLin]

/-- **The differentiated isometry identity** at `z ∈ U`, in direction `c`. -/
theorem isometry_fderiv_key (hU : IsOpen U) (hΦ : ContDiffOn ℝ 2 Φ U)
    (hiso : ∀ y ∈ U, ∀ a b, g₂ (Φ y) (fderiv ℝ Φ y a) (fderiv ℝ Φ y b) = g₁ y a b)
    {z : E3} (hz : z ∈ U) (hg₁ : DifferentiableAt ℝ g₁ z) (hg₂ : DifferentiableAt ℝ g₂ (Φ z))
    (a b c : E3) :
    fderiv ℝ g₂ (Φ z) (fderiv ℝ Φ z c) (fderiv ℝ Φ z a) (fderiv ℝ Φ z b) +
        g₂ (Φ z) (fderiv ℝ (fderiv ℝ Φ) z c a) (fderiv ℝ Φ z b) +
        g₂ (Φ z) (fderiv ℝ Φ z a) (fderiv ℝ (fderiv ℝ Φ) z c b) =
      fderiv ℝ g₁ z c a b := by
  have hΦz : ContDiffAt ℝ 2 Φ z := hΦ.contDiffAt (hU.mem_nhds hz)
  have h1 : HasFDerivAt Φ (fderiv ℝ Φ z) z :=
    (hΦz.differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) z) z :=
    ((hΦz.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hG : HasFDerivAt (fun y => g₂ (Φ y)) ((fderiv ℝ g₂ (Φ z)).comp (fderiv ℝ Φ z)) z :=
    hg₂.hasFDerivAt.comp z h1
  have hA := h2.clm_apply (hasFDerivAt_const a z)
  have hB := h2.clm_apply (hasFDerivAt_const b z)
  have hF := (hG.clm_apply hA).clm_apply hB
  have heq : (fun y => g₂ (Φ y) (fderiv ℝ Φ y a) (fderiv ℝ Φ y b)) =ᶠ[𝓝 z]
      fun y => g₁ y a b :=
    Filter.eventually_of_mem (hU.mem_nhds hz) fun y hy => hiso y hy a b
  have hF' := (hF.congr_of_eventuallyEq heq.symm)
  have h3 := hasFDerivAt_metric_apply hg₁ a b
  have huniq := hF'.unique h3
  have := congrArg (fun L : E3 →L[ℝ] ℝ => L c) huniq
  simp only [metricDeriv_apply] at this
  rw [← this]
  simp
  ring

/-- `DΦ z` is onto when `g₁ z` is coercive. -/
lemma isometry_fderiv_surjective {z : E3}
    (hiso : ∀ a b, g₂ (Φ z) (fderiv ℝ Φ z a) (fderiv ℝ Φ z b) = g₁ z a b)
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hco₁ : ∀ w, c₁ * ‖w‖ ^ 2 ≤ g₁ z w w) :
    Function.Surjective (fderiv ℝ Φ z) := by
  have hinj : Function.Injective (fderiv ℝ Φ z) := by
    intro a a' h
    have hd : fderiv ℝ Φ z (a - a') = 0 := by rw [map_sub, h, sub_self]
    have hco := hco₁ (a - a')
    rw [← hiso, hd] at hco
    simp only [map_zero] at hco
    have h0 : ‖a - a'‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖a - a'‖]
    exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (a - a')]))
  exact (LinearMap.injective_iff_surjective (f := (fderiv ℝ Φ z : E3 →ₗ[ℝ] E3))).1 hinj

/-- **(a) The jet equation.** `D²Φ z u u = Γ₂(Φ z, DΦ z u) - DΦ z Γ₁(z, u)`. -/
theorem isometry_fderiv2 (hU : IsOpen U) (hΦ : ContDiffOn ℝ 2 Φ U)
    (hiso : ∀ y ∈ U, ∀ a b, g₂ (Φ y) (fderiv ℝ Φ y a) (fderiv ℝ Φ y b) = g₁ y a b)
    {z : E3} (hz : z ∈ U) (hg₁ : DifferentiableAt ℝ g₁ z) (hg₂ : DifferentiableAt ℝ g₂ (Φ z))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hco₁ : ∀ w, c₁ * ‖w‖ ^ 2 ≤ g₁ z w w)
    (hc₂ : 0 < c₂) (hco₂ : ∀ w, c₂ * ‖w‖ ^ 2 ≤ g₂ (Φ z) w w)
    (hs₂ : ∀ a b, g₂ (Φ z) a b = g₂ (Φ z) b a) (u : E3) :
    fderiv ℝ (fderiv ℝ Φ) z u u =
      christoffel g₂ (metricDeriv g₂) (Φ z) (fderiv ℝ Φ z u) -
        fderiv ℝ Φ z (christoffel g₁ (metricDeriv g₁) z u) := by
  have hΦz : ContDiffAt ℝ 2 Φ z := hΦ.contDiffAt (hU.mem_nhds hz)
  have hsym : ∀ v w, fderiv ℝ (fderiv ℝ Φ) z v w = fderiv ℝ (fderiv ℝ Φ) z w v :=
    fun v w => (hΦz.isSymmSndFDerivAt (by simp)) v w
  have hsurj := isometry_fderiv_surjective (hiso z hz) hc₁ hco₁
  refine eq_of_coercive (g := g₂) hc₂ hco₂ fun w' => ?_
  obtain ⟨w, rfl⟩ := hsurj w'
  have k1 := isometry_fderiv_key hU hΦ hiso hz hg₁ hg₂ u w u
  have k2 := isometry_fderiv_key hU hΦ hiso hz hg₁ hg₂ u u w
  have hc1 := metric_christoffel_apply (isCoercive_of_lower hc₂ hco₂) (fderiv ℝ Φ z u)
    (fderiv ℝ Φ z w)
  have hc2 := metric_christoffel_apply (isCoercive_of_lower hc₁ hco₁) u w
  rw [koszulLin_apply'] at hc1 hc2
  have hi := hiso z hz (christoffel g₁ (metricDeriv g₁) z u) w
  rw [(g₂ (Φ z)).map_sub, sub_apply, hc1, hi, hc2]
  rw [hsym w u, hs₂ (fderiv ℝ Φ z u) (fderiv ℝ (fderiv ℝ Φ) z u w)] at k2
  rw [hs₂ (fderiv ℝ Φ z u) (fderiv ℝ (fderiv ℝ Φ) z u w)] at k1
  linear_combination k1 - (1 / 2 : ℝ) * k2

/-- **(a′) Polarised jet equation.** -/
theorem isometry_fderiv2_polar (hU : IsOpen U) (hΦ : ContDiffOn ℝ 2 Φ U)
    (hiso : ∀ y ∈ U, ∀ a b, g₂ (Φ y) (fderiv ℝ Φ y a) (fderiv ℝ Φ y b) = g₁ y a b)
    {z : E3} (hz : z ∈ U) (hg₁ : DifferentiableAt ℝ g₁ z) (hg₂ : DifferentiableAt ℝ g₂ (Φ z))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hco₁ : ∀ w, c₁ * ‖w‖ ^ 2 ≤ g₁ z w w)
    (hc₂ : 0 < c₂) (hco₂ : ∀ w, c₂ * ‖w‖ ^ 2 ≤ g₂ (Φ z) w w)
    (hs₂ : ∀ a b, g₂ (Φ z) a b = g₂ (Φ z) b a) (u v : E3) :
    fderiv ℝ (fderiv ℝ Φ) z u v = (1 / 4 : ℝ) •
      ((christoffel g₂ (metricDeriv g₂) (Φ z) (fderiv ℝ Φ z (u + v)) -
          fderiv ℝ Φ z (christoffel g₁ (metricDeriv g₁) z (u + v))) -
        (christoffel g₂ (metricDeriv g₂) (Φ z) (fderiv ℝ Φ z (u - v)) -
          fderiv ℝ Φ z (christoffel g₁ (metricDeriv g₁) z (u - v)))) := by
  have hΦz : ContDiffAt ℝ 2 Φ z := hΦ.contDiffAt (hU.mem_nhds hz)
  have hsym : ∀ v w, fderiv ℝ (fderiv ℝ Φ) z v w = fderiv ℝ (fderiv ℝ Φ) z w v :=
    fun v w => (hΦz.isSymmSndFDerivAt (by simp)) v w
  rw [← isometry_fderiv2 hU hΦ hiso hz hg₁ hg₂ hc₁ hco₁ hc₂ hco₂ hs₂,
    ← isometry_fderiv2 hU hΦ hiso hz hg₁ hg₂ hc₁ hco₁ hc₂ hco₂ hs₂]
  simp only [map_add, map_sub, add_apply, sub_apply]
  rw [hsym v u]
  module

/-- **(b)** `‖DΦ z‖ ≤ √(C₁ / c₂)`. -/
theorem isometry_norm_fderiv_le {z : E3}
    (hiso : ∀ a b, g₂ (Φ z) (fderiv ℝ Φ z a) (fderiv ℝ Φ z b) = g₁ z a b)
    {c₂ C₁ : ℝ} (hc₂ : 0 < c₂) (hco₂ : ∀ w, c₂ * ‖w‖ ^ 2 ≤ g₂ (Φ z) w w)
    (hC₁ : ‖g₁ z‖ ≤ C₁) : ‖fderiv ℝ Φ z‖ ≤ Real.sqrt (C₁ / c₂) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun a => ?_
  have h1 := hco₂ (fderiv ℝ Φ z a)
  rw [hiso] at h1
  have h2 : g₁ z a a ≤ C₁ * ‖a‖ ^ 2 := by
    calc g₁ z a a ≤ ‖g₁ z a a‖ := le_abs_self _
      _ ≤ ‖g₁ z a‖ * ‖a‖ := (g₁ z a).le_opNorm a
      _ ≤ ‖g₁ z‖ * ‖a‖ * ‖a‖ := by gcongr; exact (g₁ z).le_opNorm a
      _ ≤ C₁ * ‖a‖ * ‖a‖ := by gcongr
      _ = C₁ * ‖a‖ ^ 2 := by ring
  have h3 : ‖fderiv ℝ Φ z a‖ ^ 2 ≤ (C₁ / c₂) * ‖a‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₂]; nlinarith
  have hC : 0 ≤ C₁ / c₂ := by
    have := sq_nonneg ‖fderiv ℝ Φ z a‖
    rcases (norm_nonneg a).eq_or_lt with h | h
    · exact div_nonneg (le_trans (norm_nonneg (g₁ z)) hC₁) hc₂.le
    · exact div_nonneg (le_trans (norm_nonneg (g₁ z)) hC₁) hc₂.le
  calc ‖fderiv ℝ Φ z a‖ = Real.sqrt (‖fderiv ℝ Φ z a‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((C₁ / c₂) * ‖a‖ ^ 2) := Real.sqrt_le_sqrt h3
    _ = Real.sqrt (C₁ / c₂) * ‖a‖ := by
        rw [Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg _)]

set_option maxSynthPendingDepth 3 in
/-- The quadratic spray bound from `‖Dg x‖ ≤ M`: `‖Γ(x, v)‖ ≤ (3/2) M ‖v‖² / c`. -/
lemma norm_metric_christoffel_le {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {x : E3} {c M : ℝ}
    (hc : 0 < c) (hco : ∀ w, c * ‖w‖ ^ 2 ≤ g x w w) (hM : ‖fderiv ℝ g x‖ ≤ M) (v : E3) :
    ‖christoffel g (metricDeriv g) x v‖ ≤ (3 / 2) * M * ‖v‖ ^ 2 / c := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (fderiv ℝ g x)) hM
  refine (norm_le_of_coercive_solution hc hco (ℓ := -koszulLin g x v)
    (fun w => metric_christoffel_apply (isCoercive_of_lower hc hco) v w)).trans ?_
  gcongr
  rw [norm_neg]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have h3 : ∀ a b d : E3, ‖fderiv ℝ g x a b d‖ ≤ M * ‖a‖ * ‖b‖ * ‖d‖ := fun a b d => by
    calc ‖fderiv ℝ g x a b d‖ ≤ ‖fderiv ℝ g x a b‖ * ‖d‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ g x a‖ * ‖b‖ * ‖d‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ g x‖ * ‖a‖ * ‖b‖ * ‖d‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖a‖ * ‖b‖ * ‖d‖ := by gcongr
  rw [koszulLin_apply']
  calc ‖fderiv ℝ g x v v w - 1 / 2 * fderiv ℝ g x w v v‖
      ≤ ‖fderiv ℝ g x v v w‖ + ‖1 / 2 * fderiv ℝ g x w v v‖ := norm_sub_le _ _
    _ ≤ M * ‖v‖ * ‖v‖ * ‖w‖ + 1 / 2 * (M * ‖w‖ * ‖v‖ * ‖v‖) := by
        gcongr
        · exact h3 v v w
        · rw [norm_mul]; norm_num; exact h3 w v v
    _ = 3 / 2 * M * ‖v‖ ^ 2 * ‖w‖ := by ring

/-- The `C²` jet constant `K` of (c). -/
def isoJet2 (c₁ c₂ C₁ M₁ M₂ : ℝ) : ℝ :=
  (3 / 2) * M₂ * (C₁ / c₂) / c₂ + Real.sqrt (C₁ / c₂) * ((3 / 2) * M₁ / c₁)

set_option maxSynthPendingDepth 3 in
/-- **(c) The quadratic `C²` bound** `‖D²Φ z u u‖ ≤ K ‖u‖²`. -/
theorem isometry_norm_fderiv2_apply_le (hU : IsOpen U) (hΦ : ContDiffOn ℝ 2 Φ U)
    (hiso : ∀ y ∈ U, ∀ a b, g₂ (Φ y) (fderiv ℝ Φ y a) (fderiv ℝ Φ y b) = g₁ y a b)
    {z : E3} (hz : z ∈ U) (hg₁ : DifferentiableAt ℝ g₁ z) (hg₂ : DifferentiableAt ℝ g₂ (Φ z))
    {c₁ c₂ C₁ M₁ M₂ : ℝ} (hc₁ : 0 < c₁) (hco₁ : ∀ w, c₁ * ‖w‖ ^ 2 ≤ g₁ z w w)
    (hc₂ : 0 < c₂) (hco₂ : ∀ w, c₂ * ‖w‖ ^ 2 ≤ g₂ (Φ z) w w)
    (hs₂ : ∀ a b, g₂ (Φ z) a b = g₂ (Φ z) b a) (hC₁ : ‖g₁ z‖ ≤ C₁)
    (hM₁ : ‖fderiv ℝ g₁ z‖ ≤ M₁) (hM₂ : ‖fderiv ℝ g₂ (Φ z)‖ ≤ M₂) (u : E3) :
    ‖fderiv ℝ (fderiv ℝ Φ) z u u‖ ≤ isoJet2 c₁ c₂ C₁ M₁ M₂ * ‖u‖ ^ 2 := by
  have hM₁0 : 0 ≤ M₁ := le_trans (norm_nonneg (fderiv ℝ g₁ z)) hM₁
  have hM₂0 : 0 ≤ M₂ := le_trans (norm_nonneg (fderiv ℝ g₂ (Φ z))) hM₂
  have hC0 : 0 ≤ C₁ / c₂ := div_nonneg (le_trans (norm_nonneg (g₁ z)) hC₁) hc₂.le
  have hA := isometry_norm_fderiv_le (hiso z hz) hc₂ hco₂ hC₁
  have hAu : ‖fderiv ℝ Φ z u‖ ≤ Real.sqrt (C₁ / c₂) * ‖u‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg u))
  have hAu2 : ‖fderiv ℝ Φ z u‖ ^ 2 ≤ (C₁ / c₂) * ‖u‖ ^ 2 := by
    calc _ ≤ (Real.sqrt (C₁ / c₂) * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hAu 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hC0]
  rw [isometry_fderiv2 hU hΦ hiso hz hg₁ hg₂ hc₁ hco₁ hc₂ hco₂ hs₂]
  have hΓ₂ := norm_metric_christoffel_le hc₂ hco₂ hM₂ (fderiv ℝ Φ z u)
  have hΓ₁ := norm_metric_christoffel_le hc₁ hco₁ hM₁ u
  have t1 : ‖christoffel g₂ (metricDeriv g₂) (Φ z) (fderiv ℝ Φ z u)‖ ≤
      (3 / 2) * M₂ * ((C₁ / c₂) * ‖u‖ ^ 2) / c₂ :=
    hΓ₂.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hAu2 (by positivity)) hc₂.le)
  have t2 : ‖fderiv ℝ Φ z (christoffel g₁ (metricDeriv g₁) z u)‖ ≤
      Real.sqrt (C₁ / c₂) * ((3 / 2) * M₁ * ‖u‖ ^ 2 / c₁) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hA hΓ₁ (norm_nonneg _) (Real.sqrt_nonneg _))
  have e : (3 / 2) * M₂ * ((C₁ / c₂) * ‖u‖ ^ 2) / c₂ +
      Real.sqrt (C₁ / c₂) * ((3 / 2) * M₁ * ‖u‖ ^ 2 / c₁) =
      isoJet2 c₁ c₂ C₁ M₁ M₂ * ‖u‖ ^ 2 := by
    unfold isoJet2; ring
  exact (norm_sub_le _ _).trans ((add_le_add t1 t2).trans e.le)

lemma isoJet2_nonneg {c₁ c₂ C₁ M₁ M₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hC₁ : 0 ≤ C₁)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) : 0 ≤ isoJet2 c₁ c₂ C₁ M₁ M₂ := by
  unfold isoJet2; positivity

/-- A symmetric bilinear map with `‖H u u‖ ≤ K ‖u‖²` has `‖H u v‖ ≤ K ‖u‖ ‖v‖`. -/
lemma norm_apply_le_of_quadratic {H : E3 →L[ℝ] E3 →L[ℝ] E3} {K : ℝ} (hK : 0 ≤ K)
    (hsym : ∀ u v, H u v = H v u) (hq : ∀ u, ‖H u u‖ ≤ K * ‖u‖ ^ 2) (u v : E3) :
    ‖H u v‖ ≤ K * ‖u‖ * ‖v‖ := by
  -- polarisation: `4 H u v = H(u+v)(u+v) - H(u-v)(u-v)`
  have hpol : ∀ a b : E3, (4 : ℝ) • H a b = H (a + b) (a + b) - H (a - b) (a - b) := by
    intro a b
    simp only [map_add, map_sub, add_apply, sub_apply]
    rw [hsym b a]; module
  have hbd : ∀ a b : E3, ‖H a b‖ ≤ K / 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    intro a b
    have h := congrArg norm (hpol a b)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h
    have h1 := (norm_sub_le _ _).trans (add_le_add (hq (a + b)) (hq (a - b)))
    rw [← h] at h1
    have hpar : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      have := parallelogram_law_with_norm ℝ a b
      nlinarith [this]
    nlinarith
  rcases (norm_nonneg u).eq_or_lt with hu | hu
  · have : u = 0 := norm_eq_zero.1 hu.symm
    subst this; simp
  rcases (norm_nonneg v).eq_or_lt with hv | hv
  · have : v = 0 := norm_eq_zero.1 hv.symm
    subst this; simp
  -- scale: `t = √(‖v‖ / ‖u‖)`
  set t := Real.sqrt (‖v‖ / ‖u‖) with ht
  have htpos : 0 < t := Real.sqrt_pos.2 (div_pos hv hu)
  have ht2 : t ^ 2 = ‖v‖ / ‖u‖ := Real.sq_sqrt (div_pos hv hu).le
  have h := hbd (t • u) (t⁻¹ • v)
  simp only [map_smul, smul_apply, smul_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos htpos, abs_of_pos (inv_pos.2 htpos)] at h
  rw [inv_mul_cancel₀ htpos.ne', abs_one, one_mul] at h
  have e1 : (t * ‖u‖) ^ 2 = ‖u‖ * ‖v‖ := by
    rw [mul_pow, ht2]; field_simp
  have e2 : (t⁻¹ * ‖v‖) ^ 2 = ‖u‖ * ‖v‖ := by
    rw [mul_pow, inv_pow, ht2]; field_simp
  rw [e1, e2] at h
  linarith

set_option maxSynthPendingDepth 3 in
/-- **(c) The `C²` operator bound** `‖D²Φ z‖ ≤ K`. -/
theorem isometry_norm_fderiv2_le (hU : IsOpen U) (hΦ : ContDiffOn ℝ 2 Φ U)
    (hiso : ∀ y ∈ U, ∀ a b, g₂ (Φ y) (fderiv ℝ Φ y a) (fderiv ℝ Φ y b) = g₁ y a b)
    {z : E3} (hz : z ∈ U) (hg₁ : DifferentiableAt ℝ g₁ z) (hg₂ : DifferentiableAt ℝ g₂ (Φ z))
    {c₁ c₂ C₁ M₁ M₂ : ℝ} (hc₁ : 0 < c₁) (hco₁ : ∀ w, c₁ * ‖w‖ ^ 2 ≤ g₁ z w w)
    (hc₂ : 0 < c₂) (hco₂ : ∀ w, c₂ * ‖w‖ ^ 2 ≤ g₂ (Φ z) w w)
    (hs₂ : ∀ a b, g₂ (Φ z) a b = g₂ (Φ z) b a) (hC₁ : ‖g₁ z‖ ≤ C₁)
    (hM₁ : ‖fderiv ℝ g₁ z‖ ≤ M₁) (hM₂ : ‖fderiv ℝ g₂ (Φ z)‖ ≤ M₂) :
    ‖fderiv ℝ (fderiv ℝ Φ) z‖ ≤ isoJet2 c₁ c₂ C₁ M₁ M₂ := by
  have hΦz : ContDiffAt ℝ 2 Φ z := hΦ.contDiffAt (hU.mem_nhds hz)
  have hK := isoJet2_nonneg hc₁ hc₂ (le_trans (norm_nonneg (g₁ z)) hC₁)
    (le_trans (norm_nonneg (fderiv ℝ g₁ z)) hM₁) (le_trans (norm_nonneg (fderiv ℝ g₂ (Φ z))) hM₂)
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun u => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  exact norm_apply_le_of_quadratic hK (fun u v => (hΦz.isSymmSndFDerivAt (by simp)) u v)
    (isometry_norm_fderiv2_apply_le hU hΦ hiso hz hg₁ hg₂ hc₁ hco₁ hc₂ hco₂ hs₂ hC₁ hM₁ hM₂)
    u v

/-! ### The bilinear Christoffel field

`christoffelBil g x u v = -(g x)⁻¹ K(u, v)` with the symmetrised Koszul form
`K(u, v)(w) = ½ (Dg u v w + Dg v u w) - ¼ (Dg w u v + Dg w v u)`, so that
`christoffelBil g x u u = christoffel g (metricDeriv g) x u` and `christoffelBil g x` is symmetric
whatever `g` is. -/

section Bil

set_option maxSynthPendingDepth 3

/-- The flip `v ↦ w ↦ B w v` of a bilinear form, as a continuous linear map. -/
noncomputable def flip₂ : (E3 →L[ℝ] E3 →L[ℝ] ℝ) →L[ℝ] (E3 →L[ℝ] E3 →L[ℝ] ℝ) :=
  (ContinuousLinearMap.flipₗᵢ ℝ E3 E3 ℝ).toContinuousLinearEquiv.toContinuousLinearMap

/-- `u ↦ v ↦ w ↦ D w u v`. -/
noncomputable def koszulRot (D : E3 →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] ℝ) :
    E3 →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  flip₂.comp D.flip

/-- The symmetrised Koszul form `K(u, v)(w)` of `D = Dg x`. -/
noncomputable def koszulBilL (D : E3 →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] ℝ) :
    E3 →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (D + D.flip) - (1 / 4 : ℝ) • (koszulRot D + (koszulRot D).flip)

lemma koszulBilL_apply (D : E3 →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] ℝ) (u v w : E3) :
    koszulBilL D u v w = (1 / 2) * (D u v w + D v u w) - (1 / 4) * (D w u v + D w v u) := by
  simp [koszulBilL, koszulRot, flip₂]
  ring

/-- The bilinear Christoffel field `Γ(x)(u, v)`, with values in `E3 →L E3 →L E3`. -/
noncomputable def christoffelBil (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (x : E3) :
    E3 →L[ℝ] E3 →L[ℝ] E3 :=
  -((ContinuousLinearMap.compL ℝ E3 (E3 →L[ℝ] ℝ) E3 (ContinuousLinearMap.inverse (g x))).comp
    (koszulBilL (fderiv ℝ g x)))

lemma christoffelBil_apply (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (x u v : E3) :
    christoffelBil g x u v =
      -(ContinuousLinearMap.inverse (g x)) (koszulBilL (fderiv ℝ g x) u v) := by
  simp [christoffelBil]

lemma christoffelBil_comm (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (x u v : E3) :
    christoffelBil g x u v = christoffelBil g x v u := by
  rw [christoffelBil_apply, christoffelBil_apply]
  congr 2
  ext w
  rw [koszulBilL_apply, koszulBilL_apply]
  ring

/-- On the diagonal the bilinear field is main's Christoffel acceleration. -/
lemma christoffelBil_apply_self {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {x : E3} (hx : IsCoercive (g x))
    (u : E3) : christoffelBil g x u u = christoffel g (metricDeriv g) x u := by
  rw [christoffelBil_apply, christoffel_metricDeriv_eq hx]
  congr 2
  ext w
  rw [koszulBilL_apply, koszulLin_apply']
  ring

/-- **(a″) The bilinear jet equation.**
`D²Φ z u w = Γ₂(Φ z)(DΦ z u, DΦ z w) - DΦ z (Γ₁(z)(u, w))`. -/
theorem isometry_fderiv2_bil (hU : IsOpen U) (hΦ : ContDiffOn ℝ 2 Φ U)
    (hiso : ∀ y ∈ U, ∀ a b, g₂ (Φ y) (fderiv ℝ Φ y a) (fderiv ℝ Φ y b) = g₁ y a b)
    {z : E3} (hz : z ∈ U) (hg₁ : DifferentiableAt ℝ g₁ z) (hg₂ : DifferentiableAt ℝ g₂ (Φ z))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hco₁ : ∀ w, c₁ * ‖w‖ ^ 2 ≤ g₁ z w w)
    (hc₂ : 0 < c₂) (hco₂ : ∀ w, c₂ * ‖w‖ ^ 2 ≤ g₂ (Φ z) w w)
    (hs₂ : ∀ a b, g₂ (Φ z) a b = g₂ (Φ z) b a) (u w : E3) :
    fderiv ℝ (fderiv ℝ Φ) z u w =
      christoffelBil g₂ (Φ z) (fderiv ℝ Φ z u) (fderiv ℝ Φ z w) -
        fderiv ℝ Φ z (christoffelBil g₁ z u w) := by
  have h₁ := isCoercive_of_lower hc₁ hco₁
  have h₂ := isCoercive_of_lower hc₂ hco₂
  rw [isometry_fderiv2_polar hU hΦ hiso hz hg₁ hg₂ hc₁ hco₁ hc₂ hco₂ hs₂ u w,
    ← christoffelBil_apply_self h₂, ← christoffelBil_apply_self h₂,
    ← christoffelBil_apply_self h₁, ← christoffelBil_apply_self h₁]
  simp only [map_add, map_sub, add_apply, sub_apply]
  rw [christoffelBil_comm g₂ (Φ z) (fderiv ℝ Φ z w) (fderiv ℝ Φ z u),
    christoffelBil_comm g₁ z w u]
  module

/-- **Smoothness of the bilinear field.** If `g` is `C^(n+1)` on an open `W` and every `g x` is
coercive there, `christoffelBil g` is `C^n` on `W`. -/
theorem contDiffOn_christoffelBil {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3} (hW : IsOpen W)
    {n : WithTop ℕ∞} (hg : ContDiffOn ℝ (n + 1) g W) (hcoer : ∀ x ∈ W, IsCoercive (g x)) :
    ContDiffOn ℝ n (christoffelBil g) W := by
  intro x hx
  have hxW : W ∈ 𝓝 x := hW.mem_nhds hx
  refine ContDiffAt.contDiffWithinAt ?_
  have hD : ContDiffOn ℝ n (fderiv ℝ g) W := hg.fderiv_of_isOpen hW le_rfl
  have hgx : ContDiffAt ℝ n g x := (hg.contDiffAt hxW).of_le le_self_add
  have hinv0 := contDiffAt_map_inverse (𝕜 := ℝ) (n := n) (coerciveEquiv (hcoer x hx))
  rw [coe_coerciveEquiv] at hinv0
  have hinv : ContDiffAt ℝ n (fun y => ContinuousLinearMap.inverse (g y)) x := hinv0.comp x hgx
  have hc : ContDiffAt ℝ n
      (fun y => ContinuousLinearMap.compL ℝ E3 (E3 →L[ℝ] ℝ) E3 (ContinuousLinearMap.inverse (g y)))
      x := (ContinuousLinearMap.compL ℝ E3 (E3 →L[ℝ] ℝ) E3).contDiff.contDiffAt.comp x hinv
  have hDx : ContDiffAt ℝ n (fderiv ℝ g) x := hD.contDiffAt hxW
  have hF : ∀ {f : E3 → E3 →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] ℝ}, ContDiffAt ℝ n f x →
      ContDiffAt ℝ n (fun y => (f y).flip) x := fun hf =>
    (ContinuousLinearMap.flipₗᵢ ℝ E3 E3 (E3 →L[ℝ] ℝ)).contDiff.contDiffAt.comp x hf
  have hR : ContDiffAt ℝ n (fun y => koszulRot (fderiv ℝ g y)) x :=
    contDiffAt_const.clm_comp (hF hDx)
  have hK : ContDiffAt ℝ n (fun y => koszulBilL (fderiv ℝ g y)) x :=
    ((hDx.add (hF hDx)).const_smul _).sub ((hR.add (hF hR)).const_smul _)
  exact (hc.clm_comp hK).neg

/-- `christoffelBil g` is continuous on `W` when `g` is `C¹` and coercive there. -/
theorem continuousOn_christoffelBil {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3} (hW : IsOpen W)
    (hg : ContDiffOn ℝ 1 g W) (hcoer : ∀ x ∈ W, IsCoercive (g x)) :
    ContinuousOn (christoffelBil g) W :=
  (contDiffOn_christoffelBil hW (n := 0) (by simpa using hg) hcoer).continuousOn

end Bil

end MathlibExt.Analysis.Scattering.IsometryJets3D
