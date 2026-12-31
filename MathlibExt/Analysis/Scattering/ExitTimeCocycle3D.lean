/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.ExitTimeChart3D
public import MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
public import MathlibExt.Analysis.Scattering.LensFirstGauge3D
public import MathlibExt.Analysis.Scattering.NonlinearGaugeStep3D

/-!
# Wiring 2, the rest: foliation convexity bridge and the flow property of the chart

`ExitTimeChart3D.exists_exitTimeHyp` assumes the tangent convexity of `S_{r_c}` in Christoffel form
(`hconv`) and gives the exit-time data along the chart's level. This file closes both loose ends.

* **Bridge.** `hconv_of_unitMargin`: the end theorem's unit-vector margin (the body of
  `FoliationConvex` at one radius, with any true derivative field `Dg`) implies `hconv`, by
  quadratic homogeneity of the Christoffel acceleration. `hconv_of_foliationConvex`,
  `exists_exitTimeHyp_of_foliationConvex` and `exists_exitTimeHyp_of_pairHyp` wire it to the
  skeleton's `FoliationConvex` / `PairHyp` (RULINGS 7, 28, 31).
* **Flow property.** `biFlow_add` (the semigroup law of the two-sided flow), the chart inverse
  `chartInv` with `launchChart_chartInv`, and `levelAlong_cocycle`: relaunching from the phase
  point at time `s` and flowing `t` is flowing `s + t`. Hence `geodX_cocycle` for the exit-time
  data of `exists_exitTimeHyp` on its region, for the curve `P s = chartInv (flow at time s)`.
* `exitTime_flow_local`: `SUVEdgeExitTime3D.exitTime_flow` with the cocycle asked only on
  `0 < t ≤ ℓ - s` (the cut-off `α` matches the level only for `|t| ≤ t₁`, so the global
  `∀ t > 0` form is not available), and `exitTime_flow_of_chart`, its use for the chart curve.
-/

set_option autoImplicit false

open Set Metric Filter Topology
open scoped ContDiff NNReal

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.ExitTimeCocycle3D

open MathlibExt.Analysis.Scattering.ExitTimeChart3D
open MathlibExt.Analysis.Scattering.SphereNormalExpMap3D
open MathlibExt.Analysis.Scattering.GeodesicFlowSmooth3D
open MathlibExt.Analysis.Scattering.SUVEdgeExitTime3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## The semigroup law of the two-sided flow -/

section Semigroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {X : E → E} {K : ℝ≥0}

/-- **Flow property** `Φ_t (Φ_s x) = Φ_{s+t} x`, for all real `s, t`. -/
theorem biFlow_add (hX : LipschitzWith K X) (x : E) (s t : ℝ) :
    biFlow hX (biFlow hX x s) t = biFlow hX x (s + t) := by
  have hu := ODE_solution_unique_univ (v := fun _ => X) (s := fun _ => (univ : Set E))
    (K := K) (t₀ := 0) (f := fun t => biFlow hX (biFlow hX x s) t)
    (g := fun t => biFlow hX x (s + t)) (fun _ => hX.lipschitzOnWith)
    (fun t => ⟨hasDerivAt_biFlow hX _ t, mem_univ _⟩)
    (fun t => ⟨(hasDerivAt_biFlow hX x (s + t)).comp_const_add s t, mem_univ _⟩)
    (by simp [biFlow_zero])
  exact congrFun hu t

end Semigroup

/-! ## The chart inverse and the cocycle of the level -/

section Cocycle

/-- **The chart inverse**: the canonical launch parameters of a phase point `(Y, U)` in the tube:
`w = e⁻¹ Y`, `u = D(e⁻¹)_Y U`, `x = ‖w‖ - r_c`, `y = w`, `λ = ⟪ŵ, u⟫`, `ω = u - λ ŵ`. -/
def chartInv (e : OpenPartialHomeomorph E3 E3) (rc : ℝ) (Z : E3 × E3) : Coord Q3 :=
  (‖e.symm Z.1‖ - rc,
    (e.symm Z.1, fderiv ℝ e.symm Z.1 Z.2 -
      inner ℝ (unitDir (e.symm Z.1)) (fderiv ℝ e.symm Z.1 Z.2) • unitDir (e.symm Z.1)),
    inner ℝ (unitDir (e.symm Z.1)) (fderiv ℝ e.symm Z.1 Z.2))

/-- The level of the relaunched point is the level coordinate. -/
lemma chartInv_fst (e : OpenPartialHomeomorph E3 E3) (rc : ℝ) (Z : E3 × E3) :
    (chartInv e rc Z).1 = levelCoord e rc Z.1 := rfl

variable {g : Metric3} {rc ρ V η : ℝ} (h : NormalExpSetting g rc ρ V)
  {e : OpenPartialHomeomorph E3 E3} (hc : TubeChart g rc ρ V η e)
include h hc

/-- The launch position of the chart inverse is `e⁻¹ Y`. -/
lemma launchW_chartInv {Z : E3 × E3} (hZ : Z.1 ∈ e.target) :
    launchW rc (chartInv e rc Z) = e.symm Z.1 := by
  have hw0 : e.symm Z.1 ≠ 0 := hc.ne_zero h (e.map_target hZ)
  have hn : ‖e.symm Z.1‖ ≠ 0 := norm_ne_zero_iff.2 hw0
  simp only [launchW, chartInv, unitDir, add_sub_cancel, smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- The launch direction of the chart inverse is `D(e⁻¹)_Y U`. -/
lemma launchU_chartInv {Z : E3 × E3} (hZ : Z.1 ∈ e.target) :
    launchU (chartInv e rc Z) = fderiv ℝ e.symm Z.1 Z.2 := by
  have hw0 : e.symm Z.1 ≠ 0 := hc.ne_zero h (e.map_target hZ)
  set n := unitDir (e.symm Z.1) with hn
  set u := fderiv ℝ e.symm Z.1 Z.2 with hu
  have hnn : inner ℝ n n = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hn, norm_unitDir hw0, one_pow]
  have h0 : inner ℝ n (u - inner ℝ n u • n) = (0 : ℝ) := by
    rw [inner_sub_right, inner_smul_right, hnn, mul_one, sub_self]
  change u - inner ℝ n u • n - inner ℝ n (u - inner ℝ n u • n) • n + inner ℝ n u • n = u
  rw [h0, zero_smul, sub_zero, sub_add_cancel]

/-- The chart inverse is in the launch set. -/
lemma chartInv_mem_launchSet {Z : E3 × E3} (hZ : Z.1 ∈ e.target) :
    chartInv e rc Z ∈ launchSet η := by
  have hs := e.map_target hZ
  refine ⟨hc.ne_zero h hs, ?_⟩
  rw [hc.source_eq] at hs
  exact hs

/-- **The chart inverse is a right inverse of the launch chart** on the tube. -/
theorem launchChart_chartInv {Z : E3 × E3} (hZ : Z.1 ∈ e.target) :
    launchChart e rc (chartInv e rc Z) = Z := by
  have hs : e.symm Z.1 ∈ e.source := e.map_target hZ
  have hd : DifferentiableAt ℝ e (e.symm Z.1) :=
    (hc.smooth.contDiffAt (e.open_source.mem_nhds hs)).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ e.symm Z.1 :=
    (hc.smooth_symm.contDiffAt (e.open_target.mem_nhds hZ)).differentiableAt (by simp)
  have hcomp : fderiv ℝ (e ∘ e.symm) Z.1 = ContinuousLinearMap.id ℝ E3 := by
    have hev : (e ∘ e.symm) =ᶠ[𝓝 Z.1] id := e.eventually_right_inverse hZ
    rw [hev.fderiv_eq]
    exact fderiv_id
  rw [fderiv_comp Z.1 hd hd'] at hcomp
  unfold launchChart
  rw [launchW_chartInv h hc hZ, launchU_chartInv h hc hZ, e.right_inv hZ]
  have := congrArg (fun L : E3 →L[ℝ] E3 => L Z.2) hcomp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
  rw [this]

variable {K : ℝ≥0} (hX : LipschitzWith K (cutField g rc ρ V))

/-- **Cocycle of the level**: relaunching at the phase point of time `s` and flowing `t` is
flowing `s + t` from the original launch. -/
theorem levelAlong_cocycle {p : Coord Q3} {s : ℝ} (hZ : (flowAt hX e rc (p, s)).1 ∈ e.target)
    (t : ℝ) :
    levelAlong hX e rc (chartInv e rc (flowAt hX e rc (p, s)), t) =
      levelAlong hX e rc (p, s + t) := by
  simp only [levelAlong, flowAt]
  rw [launchChart_chartInv h hc (Z := biFlow hX (launchChart e rc p) s) hZ, biFlow_add]

/-- **The `geodX` cocycle** for exit-time data that match the level on the region (the output of
`exists_exitTimeHyp`), along the chart curve `P s = chartInv (flow at time s)`. -/
theorem geodX_cocycle {α : Coord Q3 → ℝ → ℝ} {Uq : Set Q3} {r₀ t₁ : ℝ}
    (hgeo : ∀ p, InRegion Uq r₀ p → ∀ t ∈ Icc (-t₁) t₁,
      geodX α p t = levelAlong hX e rc (p, t) ∧ (p, t) ∈ chartDom hX e rc η V)
    {p₀ : Coord Q3} (hp₀ : InRegion Uq r₀ p₀) {s t : ℝ} (hs : s ∈ Icc (-t₁) t₁)
    (ht : t ∈ Icc (-t₁) t₁) (hst : s + t ∈ Icc (-t₁) t₁)
    (hPs : InRegion Uq r₀ (chartInv e rc (flowAt hX e rc (p₀, s)))) :
    geodX α (chartInv e rc (flowAt hX e rc (p₀, s))) t = geodX α p₀ (s + t) := by
  rw [(hgeo _ hPs t ht).1, (hgeo _ hp₀ (s + t) hst).1]
  exact levelAlong_cocycle h hc hX (hgeo _ hp₀ s hs).2.2.1 t

end Cocycle

/-! ## Exit time along the flow with a local cocycle -/

section ExitFlow

variable {Q : Type*}

/-- `exitTime_flow` with the cocycle asked only for `0 < t ≤ ℓ - s`. -/
theorem exitTime_flow_local {α : Coord Q → ℝ → ℝ} {δ ℓ s : ℝ} {P : ℝ → Coord Q}
    (hcoc : ∀ t ∈ Ioc 0 (ℓ - s), geodX α (P s) t = geodX α (P 0) (s + t))
    (hroot : geodX α (P 0) ℓ = δ)
    (hbefore : ∀ t ∈ Ioo 0 ℓ, geodX α (P 0) t ≠ δ) (hs : 0 ≤ s) (hsℓ : s < ℓ) :
    exitTime α δ (P s) = ℓ - s := by
  apply IsLeast.csInf_eq
  refine ⟨⟨by linarith, ?_⟩, fun t ⟨ht0, ht⟩ => ?_⟩
  · rw [hcoc _ ⟨by linarith, le_rfl⟩]
    convert hroot using 2
    ring
  · by_contra hlt
    push Not at hlt
    rw [hcoc t ⟨ht0, hlt.le⟩] at ht
    exact hbefore (s + t) ⟨by linarith, by linarith⟩ ht

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]

omit [CompleteSpace Q] in
/-- **Exit time along the flow** (`exitTime_flow_of_suvRegion` with a local cocycle): if the
cocycle holds for `0 < t ≤ ℓ - s` along `P`, where `ℓ` is the exit time of `P 0`. -/
theorem exitTime_flow_of_suvRegion_local {α : Coord Q → ℝ → ℝ} {Uq : Set Q} {r₀ t₁ κ Λ₀ : ℝ}
    (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) {Kq : Set Q}
    (hKU : Kq ⊆ Uq) {δ : ℝ} (hδ : δ ∈ Ioc 0 ((sMax r₀ t₁ κ Λ₀ / 2) ^ 2)) {P : ℝ → Coord Q}
    (hp : SUVRegion Kq Λ₀ δ (P 0))
    (hcoc : ∀ s ∈ Ico 0 (exitTime α δ (P 0)), ∀ t ∈ Ioc 0 (exitTime α δ (P 0) - s),
      geodX α (P s) t = geodX α (P 0) (s + t)) :
    ∀ s ∈ Ico 0 (exitTime α δ (P 0)), exitTime α δ (P s) = exitTime α δ (P 0) - s := by
  intro s hs
  obtain ⟨-, hroot, hb⟩ := exitTime_root_of_suvRegion h hΛ hKU hδ hp
  exact exitTime_flow_local (hcoc s hs) hroot (fun t ht => (hb t ⟨ht.1.le, ht.2⟩).ne) hs.1 hs.2

omit [CompleteSpace Q] in
/-- **`weight_flow` with a local cocycle** (`SUVEdgeExitTime3D.weight_flow` asks the cocycle for
every `t > 0`): the weight read at the exit time along the curve is the weight at `ℓ - s`, with the
cocycle asked only on `0 < t ≤ ℓ - s`. This is the form `suv_identity_u`'s integrand uses. -/
theorem weight_flow_local {F : Type*} {α : Coord Q → ℝ → ℝ} {Uq : Set Q} {r₀ t₁ κ Λ₀ : ℝ}
    (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) {Kq : Set Q}
    (hKU : Kq ⊆ Uq) {δ : ℝ} (hδ : δ ∈ Ioc 0 ((sMax r₀ t₁ κ Λ₀ / 2) ^ 2)) {P : ℝ → Coord Q}
    (hp : SUVRegion Kq Λ₀ δ (P 0))
    (hcoc : ∀ s ∈ Ico 0 (exitTime α δ (P 0)), ∀ t ∈ Ioc 0 (exitTime α δ (P 0) - s),
      geodX α (P s) t = geodX α (P 0) (s + t)) (W : Coord Q → ℝ → F) :
    ∀ s ∈ Ico 0 (exitTime α δ (P 0)),
      W (P s) (exitTime α δ (P s)) = W (P s) (exitTime α δ (P 0) - s) := by
  intro s hs
  rw [exitTime_flow_of_suvRegion_local h hΛ hKU hδ hp hcoc s hs]

end ExitFlow

section ChartExit

variable {g : Metric3} {rc ρ V η : ℝ} (h : NormalExpSetting g rc ρ V)
  {e : OpenPartialHomeomorph E3 E3} (hc : TubeChart g rc ρ V η e)
  {K : ℝ≥0} (hX : LipschitzWith K (cutField g rc ρ V))
include h hc

/-- **Exit time along the chart curve.** For the exit-time data of `exists_exitTimeHyp`, the chart
curve `P s = chartInv (flow at time s from p₀)`, `P 0` in the SUV region, with `p₀` and every
`P s` (`0 ≤ s < ℓ`) in the hypothesis region and the exit time `ℓ` of `P 0` at most `t₁`:
`τ(P s) = ℓ - s`. -/
theorem exitTime_flow_of_chart {α : Coord Q3 → ℝ → ℝ} {Uq : Set Q3} {r₀ t₁ κ Λ₀ : ℝ}
    (hE : ExitTimeHyp α Uq r₀ t₁ κ)
    (hgeo : ∀ p, InRegion Uq r₀ p → ∀ t ∈ Icc (-t₁) t₁,
      geodX α p t = levelAlong hX e rc (p, t) ∧ (p, t) ∈ chartDom hX e rc η V)
    (hΛ : 0 ≤ Λ₀) {Kq : Set Q3} (hKU : Kq ⊆ Uq) {δ : ℝ}
    (hδ : δ ∈ Ioc 0 ((sMax r₀ t₁ κ Λ₀ / 2) ^ 2)) {p₀ : Coord Q3} (hp₀ : InRegion Uq r₀ p₀)
    (hp : SUVRegion Kq Λ₀ δ (chartInv e rc (flowAt hX e rc (p₀, 0))))
    (hℓ : exitTime α δ (chartInv e rc (flowAt hX e rc (p₀, 0))) ≤ t₁)
    (hreg : ∀ s ∈ Ico 0 (exitTime α δ (chartInv e rc (flowAt hX e rc (p₀, 0)))),
      InRegion Uq r₀ (chartInv e rc (flowAt hX e rc (p₀, s)))) :
    ∀ s ∈ Ico 0 (exitTime α δ (chartInv e rc (flowAt hX e rc (p₀, 0)))),
      exitTime α δ (chartInv e rc (flowAt hX e rc (p₀, s))) =
        exitTime α δ (chartInv e rc (flowAt hX e rc (p₀, 0))) - s := by
  have ht₁ : 0 ≤ t₁ := hE.t₁_pos.le
  refine exitTime_flow_of_suvRegion_local
    (P := fun s => chartInv e rc (flowAt hX e rc (p₀, s))) hE hΛ hKU hδ hp fun s hs t ht => ?_
  beta_reduce at hs ht ⊢
  have hs' : s ∈ Icc (-t₁) t₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have ht' : t ∈ Icc (-t₁) t₁ := ⟨by linarith [ht.1], by linarith [ht.2, hs.1]⟩
  have hst : s + t ∈ Icc (-t₁) t₁ := ⟨by linarith [hs.1, ht.1], by linarith [ht.2]⟩
  have h0 : (0 : ℝ) ∈ Ico 0 (exitTime α δ (chartInv e rc (flowAt hX e rc (p₀, 0)))) :=
    ⟨le_rfl, hs.1.trans_lt hs.2⟩
  have hst0 : s + t ∈ Icc (-t₁) t₁ := hst
  rw [geodX_cocycle h hc hX hgeo hp₀ hs' ht' hst (hreg s hs),
    geodX_cocycle h hc hX hgeo hp₀ ⟨by linarith, ht₁⟩ hst0 (by simpa using hst0) (hreg 0 h0),
    zero_add]

end ChartExit

/-! ## From the end theorem's margin to the tangent convexity `hconv` -/

section Bridge

open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D

variable {g : Metric3} {rc : ℝ}

/-- The Christoffel acceleration of the true derivative field is homogeneous of degree two. -/
lemma christoffel_smul {z : E3} (hz : IsCoercive (g z)) (r : ℝ) (v : E3) :
    christoffel g (metricDeriv g) z (r • v) = r ^ 2 • christoffel g (metricDeriv g) z v := by
  obtain ⟨C, hC, hco⟩ := hz
  set a := christoffel g (metricDeriv g) z (r • v)
  set b := r ^ 2 • christoffel g (metricDeriv g) z v
  have hab : ∀ w, g z (a - b) w = 0 := fun w => by
    have h1 := christoffel_metricDeriv_spec' ⟨C, hC, hco⟩ (r • v) w
    have h2 := christoffel_metricDeriv_spec' ⟨C, hC, hco⟩ v w
    simp only [koszulForm, metricDeriv_apply, map_smul, smul_apply,
      smul_eq_mul] at h1 h2
    simp only [b, map_sub, map_smul, sub_apply,
      smul_apply, smul_eq_mul]
    linear_combination h1 - r ^ 2 * h2
  have hz0 := hab (a - b)
  have : C * ‖a - b‖ * ‖a - b‖ ≤ 0 := hz0 ▸ hco (a - b)
  have hn : ‖a - b‖ = 0 := by
    by_contra hne
    have hp := lt_of_le_of_ne (norm_nonneg (a - b)) (Ne.symm hne)
    nlinarith [mul_pos (mul_pos hC hp) hp]
  exact sub_eq_zero.1 (norm_eq_zero.1 hn)

/-- **The bridge.** A unit-vector tangent margin `κ > 0` on `S_{r_c}` for some TRUE derivative
field `Dg` of a differentiable `g`, coercive on `S_{r_c}`, gives `hconv`. -/
theorem hconv_of_unitMargin {Dg : DForm3D} {κ : ℝ} (hκ : 0 < κ) (hg : Differentiable ℝ g)
    (hDg : IsDerivField g Dg) (hco : ∀ z : E3, ‖z‖ = rc → IsCoercive (g z))
    (hmar : ∀ z v a : E3, ‖z‖ = rc → inner ℝ z v = 0 → g z v v = 1 →
      (∀ w, g z a w + koszulForm Dg z v w = 0) → κ ≤ ‖v‖ ^ 2 + inner ℝ z a) :
    ∀ z v : E3, ‖z‖ = rc → v ≠ 0 → inner ℝ z v = 0 →
      0 < ‖v‖ ^ 2 + inner ℝ z (christoffel g (metricDeriv g) z v) := by
  intro z v hz hv hzv
  obtain ⟨C, hC, hcoz⟩ := hco z hz
  have hcpos : 0 < g z v v := by
    have := hcoz v
    have : 0 < C * ‖v‖ * ‖v‖ := by have := norm_pos_iff.2 hv; positivity
    linarith
  set r := Real.sqrt (g z v v) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hcpos
  set u := r⁻¹ • v with hu
  have hvu : v = r • u := by rw [hu, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
  have hguu : g z u u = 1 := by
    have hr2 : r ^ 2 = g z v v := Real.sq_sqrt hcpos.le
    have : g z u u = r⁻¹ * r⁻¹ * g z v v := by rw [hu]; simp [mul_assoc]
    rw [this, ← hr2]
    field_simp
  have hzu : inner ℝ z u = (0 : ℝ) := by rw [hu, inner_smul_right, hzv, mul_zero]
  have hDeq : ∀ a b : E3, Dg z a b = metricDeriv g z a b := fun a b =>
    (hDg z a b).unique (hasFDerivAt_metric_apply (hg z) a b)
  have hspec : ∀ w, g z (christoffel g (metricDeriv g) z u) w + koszulForm Dg z u w = 0 :=
    fun w => by
      have := christoffel_metricDeriv_spec' ⟨C, hC, hcoz⟩ u w
      simpa only [koszulForm, hDeq] using this
  have hm := hmar z u _ hz hzu hguu hspec
  rw [hvu, christoffel_smul ⟨C, hC, hcoz⟩, norm_smul, inner_smul_right,
    Real.norm_of_nonneg hr0.le]
  have : 0 < r ^ 2 * κ := by positivity
  nlinarith

/-- **`FoliationConvex` gives `hconv`** on every level sphere of the foliation. -/
theorem hconv_of_foliationConvex {Dg : DForm3D} {r₀ R : ℝ} (hfol : FoliationConvex g Dg r₀ R)
    (hg : Differentiable ℝ g) (hDg : IsDerivField g Dg) (hrc : rc ∈ Icc r₀ R) (hrc0 : 0 < rc)
    (hco : ∀ z : E3, ‖z‖ = rc → IsCoercive (g z)) :
    ∀ z v : E3, ‖z‖ = rc → v ≠ 0 → inner ℝ z v = 0 →
      0 < ‖v‖ ^ 2 + inner ℝ z (christoffel g (metricDeriv g) z v) := by
  obtain ⟨κ, hκ, hmar⟩ := hfol
  exact hconv_of_unitMargin hκ hg hDg hco (hmar rc hrc hrc0)

/-- The sphere lies in the coercive symmetric neighbourhood of a `NormalExpSetting`. -/
lemma coercive_sphere {ρ V : ℝ} (h : NormalExpSetting g rc ρ V) {z : E3}
    (hz : ‖z‖ = rc) : IsCoercive (g z) ∧ ∀ u w : E3, g z u w = g z w u := by
  obtain ⟨W, -, hW, hWc⟩ := h.nhd
  refine hWc z (hW ?_)
  change |‖z‖ - rc| ≤ 3 * ρ
  rw [hz, sub_self, abs_zero]
  linarith [h.ρ_pos]

/-- **Wiring 2 from `FoliationConvex`**: `exists_exitTimeHyp` with `hconv` discharged. -/
theorem exists_exitTimeHyp_of_foliationConvex {ρ V : ℝ} (h : NormalExpSetting g rc ρ V)
    {Dg : DForm3D} {r₀ R : ℝ} (hfol : FoliationConvex g Dg r₀ R) (hDg : IsDerivField g Dg)
    (hrc : rc ∈ Icc r₀ R) {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν : ν₂ < V + 1) :
    ∃ (K : ℝ≥0) (hX : LipschitzWith K (cutField g rc ρ V)) (η : ℝ)
      (e : OpenPartialHomeomorph E3 E3), TubeChart g rc ρ V η e ∧
      ∃ (α : Coord Q3 → ℝ → ℝ) (Uq : Set Q3) (r₀ t₁ κ : ℝ),
        ExitTimeHyp α Uq r₀ t₁ κ ∧ baseSet rc ν₁ ν₂ ⊆ Uq ∧
        ∀ p, InRegion Uq r₀ p → ∀ t ∈ Icc (-t₁) t₁,
          geodX α p t = levelAlong hX e rc (p, t) ∧ (p, t) ∈ chartDom hX e rc η V :=
  exists_exitTimeHyp h hν₁ hν (hconv_of_foliationConvex hfol
    (h.smooth.differentiable (by simp)) hDg hrc h.rc_pos
    fun z hz => (coercive_sphere h hz).1)

/-- **Wiring 2 for the known metric of the end theorem**: at every level `r_c ∈ [r₀, R]` with a
normal-exp setting for `g₁` (e.g. the one of `NonlinearGaugeStep3D.exists_gaugeSetting`). -/
theorem exists_exitTimeHyp_of_pairHyp {g₁ g₂ : Metric3} {Dg₁ Dg₂ : DForm3D} {r₀ R ρ V : ℝ}
    (H : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R) (hrc : rc ∈ Icc r₀ R) (h : NormalExpSetting g₁ rc ρ V)
    {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν : ν₂ < V + 1) :
    ∃ (K : ℝ≥0) (hX : LipschitzWith K (cutField g₁ rc ρ V)) (η : ℝ)
      (e : OpenPartialHomeomorph E3 E3), TubeChart g₁ rc ρ V η e ∧
      ∃ (α : Coord Q3 → ℝ → ℝ) (Uq : Set Q3) (r₁ t₁ κ : ℝ),
        ExitTimeHyp α Uq r₁ t₁ κ ∧ baseSet rc ν₁ ν₂ ⊆ Uq ∧
        ∀ p, InRegion Uq r₁ p → ∀ t ∈ Icc (-t₁) t₁,
          geodX α p t = levelAlong hX e rc (p, t) ∧ (p, t) ∈ chartDom hX e rc η V :=
  exists_exitTimeHyp_of_foliationConvex h H.foliation₁ H.deriv₁ hrc hν₁ hν

/-- A larger speed bound keeps the setting. -/
lemma NormalExpSetting_mono_V {ρ V V' : ℝ} (h : NormalExpSetting g rc ρ V) (hV : V ≤ V') :
    NormalExpSetting g rc ρ V' :=
  { h with speed := fun p hp => (h.speed p hp).trans hV }

/-- **Wiring 2 from the end theorem's hypotheses alone**: at every level `r_c ∈ [r₀, R]` and for
every band `[ν₁, ν₂]` (`0 < ν₁`), the setting comes from
`NonlinearGaugeStep3D.exists_normalExpSetting_le` (#1755 @ b53608800; speed bound raised above
`ν₂`), convexity from `FoliationConvex`. -/
theorem exists_exitTimeHyp_of_pairHyp' {g₁ g₂ : Metric3} {Dg₁ Dg₂ : DForm3D} {r₀ R : ℝ}
    (H : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R) (hrc : rc ∈ Icc r₀ R) {ν₁ : ℝ} (hν₁ : 0 < ν₁) (ν₂ : ℝ) :
    ∃ ρ V : ℝ, NormalExpSetting g₁ rc ρ V ∧ ν₂ < V + 1 ∧
    ∃ (K : ℝ≥0) (hX : LipschitzWith K (cutField g₁ rc ρ V)) (η : ℝ)
      (e : OpenPartialHomeomorph E3 E3), TubeChart g₁ rc ρ V η e ∧
      ∃ (α : Coord Q3 → ℝ → ℝ) (Uq : Set Q3) (r₁ t₁ κ : ℝ),
        ExitTimeHyp α Uq r₁ t₁ κ ∧ baseSet rc ν₁ ν₂ ⊆ Uq ∧
        ∀ p, InRegion Uq r₁ p → ∀ t ∈ Icc (-t₁) t₁,
          geodX α p t = levelAlong hX e rc (p, t) ∧ (p, t) ∈ chartDom hX e rc η V := by
  obtain ⟨ρ, V, h⟩ := MathlibExt.Analysis.Scattering.NonlinearGaugeStep3D.exists_normalExpSetting_le
    (H.pos.trans_le hrc.1) hrc.2 H.smooth₁ H.metric₁
  have h' := NormalExpSetting_mono_V h (le_max_left V ν₂)
  exact ⟨ρ, max V ν₂, h', by linarith [le_max_right V ν₂],
    exists_exitTimeHyp_of_pairHyp H hrc h' hν₁ (by linarith [le_max_right V ν₂])⟩

end Bridge

end MathlibExt.Analysis.Scattering.ExitTimeCocycle3D
