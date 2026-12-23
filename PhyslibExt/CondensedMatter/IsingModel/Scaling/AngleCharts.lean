/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.PSeries

/-!
# One Center in Odd Order: Chart Gluing and the Fourier Pairing (Qiu, `sec:odd`, part 1)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, Section `sec:odd`: "Pairing the two Fourier coefficients across this slab gives a
holomorphic function on every smaller rectangle. [...] By uniqueness these extensions agree at
different heights and on overlapping real charts. Consequently `Q` is entire and, on
`|Im θ| = Y = Y₀ - 2`, `|Q(θ)| ≤ C exp{(2μ + o(1)) Y}`."

This file proves the two complex-analytic steps of that paragraph, with the slab data as inputs:
* `entire_of_charts` (2d-5A): holomorphic extensions on rectangles `chart c a (Y k)` around real
  charts `c ∈ cs` covering `ℝ`, at heights `Y k` unbounded above, that agree with `Q` on the real
  axis glue to one entire function; `norm_le_of_charts` passes bounds on horizontal lines.
* `differentiableOn_tsum_pairing` (2d-5B): an absolutely dominated sum of holomorphic pairings is
  holomorphic and bounded by the sum of the dominating weights; `summable_fourier_weight`: the
  weights `((1 + |p₁|)(1 + |p₂|))⁻²` of the Fourier coefficients in the offset are summable on `ℤ²`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.AngleCharts

open Complex Set Filter Topology

/-- The open rectangle `|Re z - c| < a`, `|Im z| < Y`. -/
def chart (c a Y : ℝ) : Set ℂ := Ioo (c - a) (c + a) ×ℂ Ioo (-Y) Y

theorem isOpen_chart (c a Y : ℝ) : IsOpen (chart c a Y) := isOpen_Ioo.reProdIm isOpen_Ioo

theorem convex_chart (c a Y : ℝ) : Convex ℝ (chart c a Y) :=
  (convex_Ioo _ _).linear_preimage reLm |>.inter ((convex_Ioo _ _).linear_preimage imLm)

theorem mem_chart {c a Y : ℝ} {z : ℂ} :
    z ∈ chart c a Y ↔ z.re ∈ Ioo (c - a) (c + a) ∧ z.im ∈ Ioo (-Y) Y := mem_reProdIm

theorem ofReal_mem_chart {c a Y : ℝ} {z : ℂ} (hz : z ∈ chart c a Y) :
    ((z.re : ℝ) : ℂ) ∈ chart c a Y := by
  rw [mem_chart] at hz ⊢
  refine ⟨by simpa using hz.1, ?_⟩
  simp only [ofReal_im, mem_Ioo]
  constructor <;> linarith [hz.2.1, hz.2.2]

/-- **Identity theorem through a real segment**: two holomorphic functions on a preconnected open
set that agree on the real axis near a real point of it agree on the whole set. -/
theorem eqOn_of_eventuallyEq_real {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hc : IsPreconnected U) (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) {x₀ : ℝ}
    (hx₀ : (x₀ : ℂ) ∈ U) (hreal : ∀ᶠ x : ℝ in 𝓝 x₀, f x = g x) : EqOn f g U := by
  refine (hf.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd hU) hc hx₀ ?_
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] x₀) (𝓝[≠] (x₀ : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_ofReal.tendsto x₀ |>.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun h => hx (ofReal_injective h)
  exact ht.frequently (hreal.filter_mono nhdsWithin_le_nhds).frequently

variable {Q : ℝ → ℂ} {a : ℝ} {cs : Set ℝ} {Y : ℕ → ℝ} {G : ℝ → ℕ → ℂ → ℂ}

/-- Two charts agree on their overlap. -/
theorem eqOn_chart_inter
    (hd : ∀ c ∈ cs, ∀ k, DifferentiableOn ℂ (G c k) (chart c a (Y k)))
    (hreal : ∀ c ∈ cs, ∀ k, ∀ x ∈ Ioo (c - a) (c + a), G c k x = Q x)
    {c c' : ℝ} (hc : c ∈ cs) (hc' : c' ∈ cs) (k k' : ℕ) :
    EqOn (G c k) (G c' k') (chart c a (Y k) ∩ chart c' a (Y k')) := by
  intro z hz
  have hU := (isOpen_chart c a (Y k)).inter (isOpen_chart c' a (Y k'))
  refine eqOn_of_eventuallyEq_real hU
    ((convex_chart _ _ _).inter (convex_chart _ _ _)).isPreconnected
    ((hd c hc k).mono inter_subset_left) ((hd c' hc' k').mono inter_subset_right)
    ⟨ofReal_mem_chart hz.1, ofReal_mem_chart hz.2⟩ ?_ hz
  have h1 := (mem_chart.1 hz.1).1
  have h2 := (mem_chart.1 hz.2).1
  filter_upwards [isOpen_Ioo.mem_nhds h1, isOpen_Ioo.mem_nhds h2] with x hx1 hx2
  rw [hreal c hc k x hx1, hreal c' hc' k' x hx2]

/-- **Chart gluing** (2d-5A): the local extensions define one entire function. -/
theorem entire_of_charts (hcover : ∀ x : ℝ, ∃ c ∈ cs, x ∈ Ioo (c - a) (c + a))
    (hY : ∀ t : ℝ, ∃ k, t < Y k)
    (hd : ∀ c ∈ cs, ∀ k, DifferentiableOn ℂ (G c k) (chart c a (Y k)))
    (hreal : ∀ c ∈ cs, ∀ k, ∀ x ∈ Ioo (c - a) (c + a), G c k x = Q x) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∀ c ∈ cs, ∀ k, EqOn F (G c k) (chart c a (Y k)) := by
  choose cz hcz hczm using fun z : ℂ => hcover z.re
  choose kz hkz using fun z : ℂ => hY |z.im|
  have hmem : ∀ z, z ∈ chart (cz z) a (Y (kz z)) := fun z => by
    rw [mem_chart]; refine ⟨hczm z, ?_⟩
    have := hkz z; rw [mem_Ioo]; constructor <;> linarith [neg_abs_le z.im, le_abs_self z.im]
  set F : ℂ → ℂ := fun z => G (cz z) (kz z) z
  have hF : ∀ c ∈ cs, ∀ k, EqOn F (G c k) (chart c a (Y k)) := fun c hc k z hz =>
    eqOn_chart_inter hd hreal (hcz z) hc _ _ ⟨hmem z, hz⟩
  refine ⟨F, fun z => ?_, fun x => ?_, hF⟩
  · have hU := isOpen_chart (cz z) a (Y (kz z))
    have hdz := ((hd _ (hcz z) _).differentiableAt (hU.mem_nhds (hmem z)))
    refine hdz.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds (hmem z)] with w hw
    exact hF _ (hcz z) _ hw
  · have h := hmem (x : ℂ)
    simp only [F]
    exact hreal _ (hcz _) _ x (by simpa using (mem_chart.1 h).1)

/-- Bounds on a horizontal line pass from the charts to the glued function. -/
theorem norm_le_of_charts (hcover : ∀ x : ℝ, ∃ c ∈ cs, x ∈ Ioo (c - a) (c + a)) {F : ℂ → ℂ}
    (hF : ∀ c ∈ cs, ∀ k, EqOn F (G c k) (chart c a (Y k))) {k : ℕ} {t B : ℝ} (ht : t < Y k)
    (hB : ∀ c ∈ cs, ∀ z ∈ chart c a (Y k), |z.im| = t → ‖G c k z‖ ≤ B) {z : ℂ}
    (hz : |z.im| = t) : ‖F z‖ ≤ B := by
  obtain ⟨c, hc, hcm⟩ := hcover z.re
  have hmem : z ∈ chart c a (Y k) := by
    rw [mem_chart]; refine ⟨hcm, ?_⟩
    rw [mem_Ioo]; constructor <;> linarith [neg_abs_le z.im, le_abs_self z.im]
  rw [hF c hc k hmem]; exact hB c hc z hmem hz

/-! ### The Fourier pairing -/

/-- **Fourier pairing** (2d-5B): a dominated sum of holomorphic pairings is holomorphic and bounded
by the sum of the weights. -/
theorem differentiableOn_tsum_pairing {ι : Type*} {U : Set ℂ} (hU : IsOpen U) {f : ι → ℂ → ℂ}
    {u : ι → ℝ} (hu : Summable u) (hf : ∀ i, DifferentiableOn ℂ (f i) U)
    (hb : ∀ i, ∀ z ∈ U, ‖f i z‖ ≤ u i) :
    DifferentiableOn ℂ (fun z => ∑' i, f i z) U ∧ ∀ z ∈ U, ‖∑' i, f i z‖ ≤ ∑' i, u i := by
  refine ⟨differentiableOn_tsum_of_summable_norm hu hf hU hb, fun z hz => ?_⟩
  have hs : Summable fun i => ‖f i z‖ := hu.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun i => hb i z hz)
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun i => hb i z hz) hu)

/-- `(1 + |n|)⁻²` is summable over `ℤ`. -/
theorem summable_one_add_abs_inv_sq : Summable fun n : ℤ => ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
  refine (Real.summable_abs_int_rpow (b := 2) one_lt_two).of_norm_bounded_eventually ?_
  filter_upwards [eventually_cofinite_ne 0] with n hn
  have hn' : (0 : ℝ) < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), Real.rpow_neg (abs_nonneg _), Real.rpow_two]
  exact inv_anti₀ (by positivity) (by nlinarith)

/-- The weight of one Fourier coefficient in the offset `A ∈ (-1, 1)²`. -/
noncomputable def fourierWeight (p : ℤ × ℤ) : ℝ :=
  ((1 + |(p.1 : ℝ)|) ^ 2)⁻¹ * ((1 + |(p.2 : ℝ)|) ^ 2)⁻¹

theorem fourierWeight_nonneg (p : ℤ × ℤ) : 0 ≤ fourierWeight p := by
  unfold fourierWeight; positivity

/-- The Fourier weights are summable on `ℤ²`. -/
theorem summable_fourierWeight : Summable fourierWeight :=
  summable_one_add_abs_inv_sq.mul_of_nonneg summable_one_add_abs_inv_sq (fun _ => by positivity)
    (fun _ => by positivity)

/-- The paired weights of the two Fourier coefficients are summable on `ℤ² × ℤ²`. -/
theorem summable_fourierWeight_pair :
    Summable fun pq : (ℤ × ℤ) × (ℤ × ℤ) => fourierWeight pq.1 * fourierWeight pq.2 :=
  summable_fourierWeight.mul_of_nonneg summable_fourierWeight fourierWeight_nonneg
    fourierWeight_nonneg

/-- **The odd-order pairing** (Qiu, `sec:odd`): if the left coefficient decays like
`C₋ · fourierWeight p` and the slab action on the right coefficient like
`K · fourierWeight q` (`lem:cost`), the paired Fourier sum is holomorphic on `U` with bound
`C₋ K (∑ fourierWeight)²`. -/
theorem pairing_bound {U : Set ℂ} (hU : IsOpen U) {P : (ℤ × ℤ) → (ℤ × ℤ) → ℂ → ℂ} {C K : ℝ}
    (hP : ∀ p q, DifferentiableOn ℂ (P p q) U)
    (hb : ∀ p q, ∀ z ∈ U, ‖P p q z‖ ≤ C * K * (fourierWeight p * fourierWeight q)) :
    DifferentiableOn ℂ (fun z => ∑' pq : (ℤ × ℤ) × (ℤ × ℤ), P pq.1 pq.2 z) U ∧
      ∀ z ∈ U, ‖∑' pq : (ℤ × ℤ) × (ℤ × ℤ), P pq.1 pq.2 z‖ ≤
        C * K * (∑' p, fourierWeight p) ^ 2 := by
  have hs := summable_fourierWeight_pair.mul_left (C * K)
  obtain ⟨h1, h2⟩ := differentiableOn_tsum_pairing hU hs (fun pq => hP pq.1 pq.2)
    (fun pq z hz => hb pq.1 pq.2 z hz)
  refine ⟨h1, fun z hz => (h2 z hz).trans_eq ?_⟩
  rw [tsum_mul_left, sq, tsum_mul_tsum_of_summable_norm]
  · simpa [Real.norm_eq_abs, abs_of_nonneg (fourierWeight_nonneg _)] using summable_fourierWeight
  · simpa [Real.norm_eq_abs, abs_of_nonneg (fourierWeight_nonneg _)] using summable_fourierWeight

end StatMech.Ising.Scaling.AngleCharts
