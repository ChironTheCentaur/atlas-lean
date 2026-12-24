/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularPeriod

/-!
# Band form of the separated density (mirror input, rung R1)

First rung of the `mirror` input of `AngularInduction.AngularInputs` (Qiu `lem:two-mirrors`):
the band form of the limit moments (`BandSep`, a statement about rotated TESTS) gives the band form
of the separated density at every separated POINT:

  `S (R_θ x) = c₀(x) + c₄(x) e^{4iθ} + c₋₄(x) e^{-4iθ}` for every `x ∈ sepSet` and every `θ`,

where `R_θ = planeRot i j θ` acts on every point of the configuration.

Route: the moment of the rotated tents `tent (x l) r ∘ R_{-θ}` is `∫ S (R_θ z) ∏ tent (x l) r (z l)`
(the separated-density representation, then the substitution `y = R_θ z` in every slot). Divided by
the mass of the tents it is a band function of `θ` for each small `r`, and it tends to
`S (R_θ x)` as `r → 0` for each `θ` (`tendsto_tentAvg`). The band functions are a finite-dimensional
subspace of `ℝ → ℂ`, hence closed for pointwise convergence (`isClosed_range_bandMap`).

* `bandMap`, `mem_range_bandMap`, `isClosed_range_bandMap`: the band functions;
* `tendsto_tentAvg`: tent averages of a function continuous at the centre tend to its value;
* `isingMoment_rotTents`: the moment of rotated tents, as an integral of the rotated density;
* `bandSep_density`: the band form of `S` at every separated point.

Only `IsSepDensity` and `BandSep` at the same order `k` are used: no rotation invariance, no
reflection positivity.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.AngularInduction

open MeasureTheory Set Filter Metric Topology
open scoped Real
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.Law.SepBlock StatMech.Ising.Scaling.SepDensity

variable {d : ℕ}

/-! ## The band functions -/

/-- The band functions `θ ↦ c₀ + c₄ e^{4iθ} + c₋₄ e^{-4iθ}`, as a linear map of `(c₀, c₄, c₋₄)`. -/
noncomputable def bandMap : (Fin 3 → ℂ) →ₗ[ℂ] (ℝ → ℂ) where
  toFun c θ := c 0 + c 1 * Complex.exp (4 * Complex.I * θ) +
    c 2 * Complex.exp (-4 * Complex.I * θ)
  map_add' a b := by funext θ; simp only [Pi.add_apply]; ring
  map_smul' a b := by funext θ; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem mem_range_bandMap {f : ℝ → ℂ} :
    f ∈ LinearMap.range bandMap ↔ ∃ c0 c4 cm4 : ℂ, ∀ θ : ℝ,
      f θ = c0 + c4 * Complex.exp (4 * Complex.I * θ) + cm4 * Complex.exp (-4 * Complex.I * θ) := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c 0, c 1, c 2, fun θ => rfl⟩
  · rintro ⟨c0, c4, cm4, h⟩
    refine ⟨![c0, c4, cm4], funext fun θ => ?_⟩
    rw [h θ]
    rfl

/-- The band functions are closed under pointwise limits (a finite-dimensional subspace). -/
theorem isClosed_range_bandMap : IsClosed (LinearMap.range bandMap : Set (ℝ → ℂ)) :=
  Submodule.isClosed_of_finiteDimensional _

/-! ## Tent averages -/

variable {k : ℕ}

theorem hasCompactSupport_tentProd (x₀ : Fin k → Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (tentProd x₀ r) :=
  (isCompact_closedBall x₀ r).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_tentProd_subset x₀ hr)

theorem integrable_tentProd (x₀ : Fin k → Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    Integrable (tentProd x₀ r) :=
  (continuous_tentProd x₀ r).integrable_of_hasCompactSupport (hasCompactSupport_tentProd x₀ hr)

theorem integral_tentProd_pos (x₀ : Fin k → Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    0 < ∫ x, tentProd x₀ r x := by
  have hsupp : Function.support (tentProd x₀ r) = ball x₀ r := by
    ext x
    exact tentProd_ne_zero_iff hr
  rw [integral_pos_iff_support_of_nonneg (fun x => tentProd_nonneg x₀ x r)
    (integrable_tentProd x₀ hr), hsupp]
  exact measure_ball_pos _ _ hr

/-- **Tent averages** of a function continuous at the centre tend to its value there. -/
theorem tendsto_tentAvg {g : (Fin k → Fin d → ℝ) → ℝ} {U : Set (Fin k → Fin d → ℝ)}
    (hU : IsOpen U) (hg : ContinuousOn g U) {x₀ : Fin k → Fin d → ℝ} (hx₀ : x₀ ∈ U) :
    Tendsto (fun r => (∫ x, g x * tentProd x₀ r x) / ∫ x, tentProd x₀ r x) (𝓝[>] 0)
      (𝓝 (g x₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont : ContinuousAt g x₀ := hg.continuousAt (hU.mem_nhds hx₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((hcont.eventually (Metric.ball_mem_nhds (g x₀) (half_pos hε))).and (hU.mem_nhds hx₀))
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < δ :=
    (eventually_mem_nhdsWithin.mono fun r (hr : r ∈ Ioi (0 : ℝ)) => (hr : 0 < r)).and
      (Filter.Tendsto.eventually_lt_const hδ tendsto_id |>.filter_mono nhdsWithin_le_nhds)
  refine hev.mono fun r ⟨hr, hrδ⟩ => ?_
  have hcl : closedBall x₀ r ⊆ ball x₀ δ := closedBall_subset_ball hrδ
  have hclU : closedBall x₀ r ⊆ U := fun x hx => (hball (hcl hx)).2
  have hsuppT := tsupport_tentProd_subset x₀ hr
  have hI1 : Integrable fun x => g x * tentProd x₀ r x :=
    integrable_of_tsupport hU (hg.mul (continuous_tentProd x₀ r).continuousOn)
      (isCompact_closedBall x₀ r) hclU (tsupport_mul_subset_right.trans hsuppT)
  have hIt := integrable_tentProd x₀ hr
  have hm := integral_tentProd_pos x₀ hr
  have hdiff : (∫ x, g x * tentProd x₀ r x) / (∫ x, tentProd x₀ r x) - g x₀ =
      (∫ x, (g x - g x₀) * tentProd x₀ r x) / ∫ x, tentProd x₀ r x := by
    have : (fun x => (g x - g x₀) * tentProd x₀ r x) =
        fun x => g x * tentProd x₀ r x - g x₀ * tentProd x₀ r x := by funext x; ring
    rw [this, integral_sub hI1 (hIt.const_mul _), integral_const_mul]
    field_simp
  have hbound : ‖∫ x, (g x - g x₀) * tentProd x₀ r x‖ ≤ ∫ x, ε / 2 * tentProd x₀ r x := by
    refine norm_integral_le_of_norm_le (hIt.const_mul _) (Eventually.of_forall fun x => ?_)
    by_cases hx : tentProd x₀ r x = 0
    · simp [hx]
    · have hxb : x ∈ ball x₀ δ :=
        ball_subset_ball hrδ.le ((tentProd_ne_zero_iff hr).1 hx)
      have h1 : |g x - g x₀| < ε / 2 := by
        have := (hball hxb).1
        rwa [Real.dist_eq] at this
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (tentProd_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_right h1.le (tentProd_nonneg _ _ _)
  rw [integral_const_mul] at hbound
  rw [Real.dist_eq, hdiff, abs_div, abs_of_pos hm, div_lt_iff₀ hm]
  rw [Real.norm_eq_abs] at hbound
  nlinarith

/-! ## Rotated tents -/

section rot

variable {i j : Fin d}

/-- A plane rotation at most doubles the sup norm. -/
theorem norm_planeRot_le_two (hij : i ≠ j) (s : ℝ) (z : Fin d → ℝ) :
    ‖planeRot i j s z‖ ≤ 2 * ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
  rw [Real.norm_eq_abs]
  refine planeRot_bound hij (-s) (planeRot i j s z) ‖z‖ (fun m => ?_) l
  rw [planeRot_add hij, neg_add_cancel, planeRot_zero]
  simpa [Real.norm_eq_abs] using norm_le_pi_norm z m

theorem continuous_planeRot_of (s : ℝ) : Continuous (planeRot (d := d) i j s) := by
  rw [← funext (planeMat_mulVec i j s)]
  exact continuous_const.matrix_mulVec continuous_id

theorem coordRot_rot (hij : i ≠ j) (θ : ℝ) : (coordRot hij).rot θ = planeRot i j (-θ) := rfl

theorem planeRot_injective (hij : i ≠ j) (s : ℝ) : Function.Injective (planeRot (d := d) i j s) :=
  fun a b h => by
    have := congrArg (planeRot i j (-s)) h
    rwa [planeRot_add hij, planeRot_add hij, neg_add_cancel, planeRot_zero, planeRot_zero] at this

theorem planeRot_mem_sepSet (hij : i ≠ j) (s : ℝ) {x : Fin k → Fin d → ℝ}
    (hx : x ∈ sepSet d k) : (fun l => planeRot i j s (x l)) ∈ sepSet d k :=
  fun _ _ hab h => hx hab (planeRot_injective hij s h)

theorem tsupport_tent_subset (p : Fin d → ℝ) {r : ℝ} : tsupport (tent p r) ⊆ closedBall p r :=
  closure_minimal (fun _ hy => ball_subset_closedBall (mem_ball.2 (tent_ne_zero_iff.1 hy)))
    isClosed_closedBall

/-- **The moment of rotated tents** is the integral of the rotated density against the tents. -/
theorem isingMoment_rotTents [MomentScales d]
    (hd : 2 < d) (hij : i ≠ j) {S : (Fin k → Fin d → ℝ) → ℝ}
    (hS : IsSepDensity hd k S) {x₀ : Fin k → Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    (hsep : ∀ a b, a ≠ b → 4 * r < dist (x₀ a) (x₀ b)) {N : ℕ} (hN : 1 ≤ N)
    (hsupp : ∀ l, SupportedIn (N : ℝ) (tent (x₀ l) r)) (θ : ℝ) :
    isingMoment hd k (fun _ => 2 * N) (fun l => tent (x₀ l) r ∘ (coordRot hij).rot θ) =
      ∫ z, S (fun l => planeRot i j θ (z l)) * tentProd x₀ r z := by
  rw [coordRot_rot]
  have hsepT : SepProdTest r (fun l => tent (x₀ l) r ∘ planeRot i j (-θ)) := by
    refine ⟨fun l => (continuous_tent _ _).comp (continuous_planeRot_of (-θ)),
      fun a b hab y y' hy hy' => ?_⟩
    have h1 := tent_ne_zero_iff.1 hy
    have h2 := tent_ne_zero_iff.1 hy'
    have h3 := hsep a b hab
    have h4 := dist_triangle4 (x₀ a) (planeRot i j (-θ) y) (planeRot i j (-θ) y') (x₀ b)
    have h5 : dist (planeRot i j (-θ) y) (planeRot i j (-θ) y') ≤ 2 * dist y y' := by
      rw [dist_eq_norm, dist_eq_norm, ← planeRot_sub]
      exact norm_planeRot_le_two hij _ _
    linarith [dist_comm (x₀ a) (planeRot i j (-θ) y)]
  have hsupp' : ∀ l, SupportedIn (((2 * N : ℕ) : ℕ) : ℝ) (tent (x₀ l) r ∘ planeRot i j (-θ)) := by
    intro l y hy m
    have hb := planeRot_bound hij (-θ) y N (fun m' => hsupp l _ hy m') m
    push_cast
    exact hb
  rw [hS.2 r hr (fun _ => 2 * N) (fun _ => by omega) _ hsepT hsupp']
  rw [← (measurePreserving_slotRot hij (fun _ : Fin k => False) θ).integral_comp' _]
  congr 1
  funext z
  have e : slotRot hij (fun _ : Fin k => False) θ z = fun l => planeRot i j θ (z l) :=
    funext fun l => by rw [slotRot_apply]; simp
  rw [e]
  simp only [tentProd, Function.comp, planeRot_add hij, neg_add_cancel, planeRot_zero]

end rot

/-! ## The band form of the density -/

section band

variable {i j : Fin d}

/-- **Band form of the separated density** (rung R1 of the mirror input): if the limit moments of
order `k` have the band form for the chart rotation of the plane `(i, j)` (`BandSep`), then the
separated density of order `k` has it at every separated point. -/
theorem bandSep_density [MomentScales d] (hd : 2 < d) (hij : i ≠ j) {S : (Fin k → Fin d → ℝ) → ℝ}
    (hS : IsSepDensity hd k S) (hb : BandSep (isingMoment hd) (coordRot hij) k)
    {x₀ : Fin k → Fin d → ℝ} (hx₀ : x₀ ∈ sepSet d k) :
    ∃ c0 c4 cm4 : ℂ, ∀ θ : ℝ, ((S fun l => planeRot i j θ (x₀ l) : ℝ) : ℂ) =
      c0 + c4 * Complex.exp (4 * Complex.I * θ) + cm4 * Complex.exp (-4 * Complex.I * θ) := by
  rw [← mem_range_bandMap (f := fun θ : ℝ => ((S fun l => planeRot i j θ (x₀ l) : ℝ) : ℂ))]
  set avg : ℝ → ℝ → ℝ := fun r θ =>
    (∫ z, S (fun l => planeRot i j θ (z l)) * tentProd x₀ r z) / ∫ z, tentProd x₀ r z with havg
  -- pointwise convergence of the tent averages
  have hlim : Tendsto (fun r θ => ((avg r θ : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 fun θ : ℝ => ((S fun l => planeRot i j θ (x₀ l) : ℝ) : ℂ)) := by
    refine tendsto_pi_nhds.2 fun θ => ?_
    have hcont : ContinuousOn (fun z : Fin k → Fin d → ℝ => S fun l => planeRot i j θ (z l))
        (sepSet d k) :=
      hS.1.comp (continuous_pi fun l =>
          (continuous_planeRot_of θ).comp (continuous_apply l)).continuousOn
        fun z hz => planeRot_mem_sepSet hij θ hz
    exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_tentAvg sepSet_isOpen hcont hx₀)
  refine isClosed_range_bandMap.mem_of_tendsto hlim ?_
  -- for small `r` the tent average is a band function
  have hlin : ∀ a : ℝ, Tendsto (fun r : ℝ => a * r) (𝓝[>] 0) (𝓝 0) := fun a => by
    have h : Tendsto (fun r : ℝ => a * r) (𝓝 0) (𝓝 (a * 0)) := tendsto_const_nhds.mul tendsto_id
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < 1 ∧
      ∀ a b, a ≠ b → 4 * r < dist (x₀ a) (x₀ b) := by
    refine (eventually_mem_nhdsWithin.mono fun r (hr : r ∈ Ioi (0 : ℝ)) => (hr : 0 < r)).and
      ((Filter.Eventually.and ?_ ?_))
    · exact (hlin 1).eventually (gt_mem_nhds one_pos) |>.mono fun r hr => by linarith
    · refine Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_
      by_cases hab : a = b
      · exact Eventually.of_forall fun _ h => absurd hab h
      · have hd0 : 0 < dist (x₀ a) (x₀ b) := dist_pos.2 (hx₀ hab)
        exact ((hlin 4).eventually (gt_mem_nhds hd0)).mono fun r hr _ => hr
  refine hev.mono fun r ⟨hr, hr1, hsep⟩ => ?_
  set N : ℕ := ⌈‖x₀‖ + 1⌉₊ + 1 with hNdef
  have hN : 1 ≤ N := by omega
  have hsupp : ∀ l, SupportedIn (N : ℝ) (tent (x₀ l) r) := by
    intro l y hy m
    have h1 := tent_supportedIn (x₀ l) (r := r) y hy m
    have h2 : (⌈‖x₀ l‖ + r⌉₊ : ℝ) ≤ ⌈‖x₀‖ + 1⌉₊ := by
      exact_mod_cast Nat.ceil_mono (by linarith [norm_le_pi_norm x₀ l])
    simp only [hNdef]
    push_cast at h1 ⊢
    linarith
  have hdis : Pairwise fun a b =>
      Disjoint (tsupport (tent (x₀ a) r)) (tsupport (tent (x₀ b) r)) :=
    fun a b hab => (closedBall_disjoint_closedBall (by linarith [hsep a b hab])).mono
      (tsupport_tent_subset _) (tsupport_tent_subset _)
  obtain ⟨c0, c4, cm4, hband⟩ :=
    hb N (fun l => tent (x₀ l) r) hN (fun l => continuous_tent _ _) hsupp hdis
  have hm := (integral_tentProd_pos x₀ hr).ne'
  have hmem : (fun θ : ℝ => ((isingMoment hd k (fun _ => 2 * N)
      (fun l => tent (x₀ l) r ∘ (coordRot hij).rot θ) : ℝ) : ℂ)) ∈ LinearMap.range bandMap :=
    mem_range_bandMap.2 ⟨c0, c4, cm4, hband⟩
  have heq : (fun θ => ((avg r θ : ℝ) : ℂ)) = ((((∫ z, tentProd x₀ r z) : ℝ) : ℂ)⁻¹) •
      (fun θ : ℝ => ((isingMoment hd k (fun _ => 2 * N)
        (fun l => tent (x₀ l) r ∘ (coordRot hij).rot θ) : ℝ) : ℂ)) := by
    funext θ
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [isingMoment_rotTents hd hij hS hr hsep hN hsupp θ]
    simp only [havg, Complex.ofReal_div]
    field_simp
  rw [heq]
  exact Submodule.smul_mem _ _ hmem

end band

end StatMech.Ising.Scaling.AngularInduction
