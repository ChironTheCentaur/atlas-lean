/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising4DSuscRegularityAndBlowUp

/-!
# Aizenman–Graham Inequality: Integrated Form and Derivative-Free Log Window

`Ising4DLogCorrections` states the Aizenman–Graham lower differential inequality as the named
hypothesis `IsingAizenmanGraham d β₀ c`: `c χ² ≤ (1 + B) χ'` on `[β₀, β_c(d))`, with `χ' = deriv χ`.
Because `deriv` is `0` where `χ` is not differentiable, that Prop contains differentiability of `χ`
(which `Ising4DSuscRegularityAndBlowUp` leaves open as `IsingSuscDifferentiable`).

This file separates the two:

* **Integrated form** (`IsingAGIntegrated d β₀ c`, a named hypothesis): for
  `β₀ ≤ s ≤ t < β_c(d)`, `c (t - s) χ(s)² ≤ (1 + B(t)) (χ(t) - χ(s))`. It mentions no derivative.
* **Equivalence** (`isingAizenmanGraham_iff`, `d ≥ 2`, `β₀ ≥ 0`, `c > 0`):
  `IsingAizenmanGraham d β₀ c ↔ IsingSuscDifferentiable d β₀ ∧ IsingAGIntegrated d β₀ c`.
  `→`: `c χ² > 0` forces `deriv χ ≠ 0`, hence differentiability; then `χ - κ t` is monotone for
  `κ = c χ(s)² / (1 + B(t))` because `χ` and `B` are nondecreasing. `←`: right difference
  quotients, with `B` right-continuous (`B(t) - B(s) ≤ 2 χ(t) (χ(t) - χ(s))`) and `χ` continuous
  (from the integrated Simon–Lebowitz bound of `Ising4DSuscRegularityAndBlowUp`).
* **Derivative-free potential bound** (`iag_phi_ge_of_intIneq`): the ODE bridge of
  `Ising4DLogCorrections` (`i4l_phi_ge_of_diffIneq`) holds for continuous `f` with only the
  integrated inequality. The potential `Φ(f(t)) + c t` has upper right Dini derivative `≤ 0`, so it
  is nonincreasing (`image_le_of_liminf_slope_right_lt_deriv_boundary'`).
* **4D log window from `IsingAGIntegrated` alone** (`ising4dSusc_two_sided_log_of_integrated`,
  `ising4dSusc_log_ratio_tendsto_one_of_integrated`): with P24's bubble bound
  `B ≤ A₀ + K₀ log χ` and the unconditional `γ ≥ 1`, `IsingSuscDifferentiable` is no longer
  needed. **`d ≥ 5`** (`isingSusc_two_sided_dim_ge_five_of_integrated`): `χ ≍ (β_c - β)⁻¹`.

Not proved here: the Aizenman–Graham inequality itself (random-current switching with the
improved tree-diagram bound). `IsingAGIntegrated` is the single remaining hypothesis of the 4D
log window.

## References

- M. Aizenman and R. Graham, *On the renormalized coupling constant and the susceptibility in
  φ⁴₄ field theory and the Ising model in four dimensions*, Nucl. Phys. B 225 (1983), 261–288.
-/

@[expose] public section

open Filter Topology Set

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality
open StatMech.Lattice StatMech.Percolation StatMech.Sharpness

section AizenmanGrahamIneq

/-! ### A. A derivative-free ODE bridge -/

/-- **Potential drop.** For `1 ≤ y ≤ z`, `(z - y) (a + K log y) / z² ≤ Φ(y) - Φ(z)`, where
`Φ = i4lPhi a K`. -/
lemma iag_phi_drop {a K y z : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (hy : 1 ≤ y) (hyz : y ≤ z) :
    (z - y) * ((a + K * Real.log y) / z ^ 2) ≤ i4lPhi a K y - i4lPhi a K z := by
  rcases hyz.eq_or_lt with rfl | hlt
  · simp
  have hy0 : 0 < y := by linarith
  have hcont : ContinuousOn (i4lPhi a K) (Icc y z) := fun s hs =>
    (i4lPhi_hasDerivAt (a := a) (K := K)
      (by linarith [hs.1] : 0 < s)).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (i4lPhi a K) _ hlt hcont
    (fun s hs => i4lPhi_hasDerivAt (by linarith [hs.1]))
  have hξ0 : 0 < ξ := by linarith [hξ.1]
  have hzy : 0 < z - y := sub_pos.mpr hlt
  have hnum : a + K * Real.log y ≤ a + K * Real.log ξ := by
    have := Real.log_le_log hy0 hξ.1.le
    nlinarith
  have hnum0 : 0 ≤ a + K * Real.log y := by
    have := Real.log_nonneg hy
    nlinarith
  have hfrac : (a + K * Real.log y) / z ^ 2 ≤ (a + K * Real.log ξ) / ξ ^ 2 := by
    calc (a + K * Real.log y) / z ^ 2 ≤ (a + K * Real.log y) / ξ ^ 2 :=
          div_le_div_of_nonneg_left hnum0 (by positivity) (by nlinarith [hξ.2])
      _ ≤ (a + K * Real.log ξ) / ξ ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
  have h2 : i4lPhi a K z - i4lPhi a K y = (z - y) * (-(a + K * Real.log ξ) / ξ ^ 2) := by
    rw [hslope]
    field_simp
  have h3 : i4lPhi a K y - i4lPhi a K z = (z - y) * ((a + K * Real.log ξ) / ξ ^ 2) := by
    rw [neg_div, mul_neg] at h2
    linarith
  rw [h3]
  exact mul_le_mul_of_nonneg_left hfrac hzy.le

/-- **Derivative-free ODE bridge.** If `f ≥ 1` is continuous on `[β, β_c)` and, for
`β ≤ s ≤ t < β_c`, `c (t - s) f(s)² ≤ (a + K log f(t)) (f(t) - f(s))`, then
`c (β_c - β) ≤ Φ(f(β))` with `Φ(x) = (a + K + K log x) / x`. This is
`i4l_phi_ge_of_diffIneq` without differentiability. -/
theorem iag_phi_ge_of_intIneq {f : ℝ → ℝ} {β βc c a K : ℝ}
    (hβ : β < βc) (hc : 0 < c) (ha : 0 < a) (hK : 0 ≤ K)
    (hf1 : ∀ t ∈ Ico β βc, 1 ≤ f t) (hcont : ContinuousOn f (Ico β βc))
    (hint : ∀ s t, β ≤ s → s ≤ t → t < βc →
      c * (t - s) * f s ^ 2 ≤ (a + K * Real.log (f t)) * (f t - f s)) :
    c * (βc - β) ≤ i4lPhi a K (f β) := by
  have hden : ∀ t ∈ Ico β βc, 0 < a + K * Real.log (f t) := fun t ht => by
    have := Real.log_nonneg (hf1 t ht)
    nlinarith
  let g : ℝ → ℝ := fun s => i4lPhi a K (f s) + c * s
  -- `g` has upper right Dini derivative `≤ 0` on `[β, β_c)`
  have hslope : ∀ x ∈ Ico β βc, ∀ r : ℝ, 0 < r → ∀ᶠ z in 𝓝[>] x, slope g x z < r := by
    intro x hx r hr
    have hfx := hf1 x hx
    have hfx0 : 0 < f x := by linarith
    have hdx := hden x hx
    -- `q(z) = f(x)² (a + K log f x) / ((a + K log f z) f(z)²) → 1`
    let q : ℝ → ℝ := fun z =>
      f x ^ 2 * (a + K * Real.log (f x)) / ((a + K * Real.log (f z)) * f z ^ 2)
    have hfz : Tendsto f (𝓝[>] x) (𝓝 (f x)) := by
      have hmem : Ico β βc ∈ 𝓝[>] x :=
        mem_of_superset (Ioo_mem_nhdsGT hx.2) (fun z hz => ⟨hx.1.trans hz.1.le, hz.2⟩)
      exact (hcont x hx).tendsto.mono_left (nhdsWithin_le_of_mem hmem)
    have hq : Tendsto q (𝓝[>] x) (𝓝 1) := by
      have hlog : Tendsto (fun z => a + K * Real.log (f z)) (𝓝[>] x)
          (𝓝 (a + K * Real.log (f x))) :=
        tendsto_const_nhds.add ((Real.continuousAt_log hfx0.ne').tendsto.comp hfz |>.const_mul K)
      have := (tendsto_const_nhds (x := f x ^ 2 * (a + K * Real.log (f x)))).div
        (hlog.mul (hfz.pow 2)) (by positivity)
      rwa [show f x ^ 2 * (a + K * Real.log (f x)) / ((a + K * Real.log (f x)) * f x ^ 2) = 1 by
        field_simp] at this
    have hq' : ∀ᶠ z in 𝓝[>] x, 1 - r / (2 * c) < q z :=
      hq.eventually (lt_mem_nhds (by have : 0 < r / (2 * c) := by positivity
                                     linarith))
    filter_upwards [hq', Ioo_mem_nhdsGT hx.2] with z hqz hz
    have hz' : z ∈ Ico β βc := ⟨hx.1.trans hz.1.le, hz.2⟩
    have hzx : 0 < z - x := sub_pos.mpr hz.1
    have hfz1 := hf1 z hz'
    have hfz0 : 0 < f z := by linarith
    have hdz := hden z hz'
    have hI := hint x z hx.1 hz.1.le hz.2
    have hinc : 0 < f z - f x := by
      by_contra hneg
      push Not at hneg
      have : 0 < c * (z - x) * f x ^ 2 := by positivity
      nlinarith
    have hdrop := iag_phi_drop ha.le hK hfx (by linarith : f x ≤ f z)
    -- `f z - f x ≥ c (z - x) f(x)² / (a + K log f z)`
    have hstep : c * (z - x) * f x ^ 2 / (a + K * Real.log (f z)) ≤ f z - f x := by
      rw [div_le_iff₀ hdz]
      linarith
    have hfrac0 : 0 ≤ (a + K * Real.log (f x)) / f z ^ 2 := by positivity
    have hkey : c * (z - x) * q z ≤ i4lPhi a K (f x) - i4lPhi a K (f z) := by
      have h1 := mul_le_mul_of_nonneg_right hstep hfrac0
      have h2 : c * (z - x) * q z =
          c * (z - x) * f x ^ 2 / (a + K * Real.log (f z)) *
            ((a + K * Real.log (f x)) / f z ^ 2) := by
        simp only [q]
        field_simp
      linarith [h1, h2, hdrop]
    rw [slope_def_field, div_lt_iff₀ hzx]
    simp only [g]
    have : c * (z - x) * (1 - r / (2 * c)) ≤ c * (z - x) * q z :=
      mul_le_mul_of_nonneg_left hqz.le (by positivity)
    have hexp : c * (z - x) * (1 - r / (2 * c)) = c * (z - x) - r / 2 * (z - x) := by
      field_simp
    nlinarith
  -- hence `g` is nonincreasing on `[β, t]` for every `t < β_c`
  have key : ∀ t ∈ Ioo β βc, c * (t - β) ≤ i4lPhi a K (f β) := by
    intro t ht
    have hsub : Icc β t ⊆ Ico β βc := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have hgc : ContinuousOn g (Icc β t) := by
      intro s hs
      have hfs : 0 < f s := lt_of_lt_of_le one_pos (hf1 s (hsub hs))
      have h1 : ContinuousWithinAt (fun s => i4lPhi a K (f s)) (Icc β t) s :=
        (i4lPhi_hasDerivAt (a := a) (K := K) hfs).continuousAt.comp_continuousWithinAt
          ((hcont s (hsub hs)).mono hsub)
      exact h1.add (continuousWithinAt_const.mul continuousWithinAt_id)
    have hle : ∀ ε : ℝ, 0 < ε → g t ≤ g β + ε * (t - β) := by
      intro ε hε
      have := image_le_of_liminf_slope_right_lt_deriv_boundary' (f := g) (f' := fun _ => 0)
        (a := β) (b := t) hgc
        (fun x hx r hr => (hslope x (hsub (Ico_subset_Icc_self hx)) r hr).frequently)
        (B := fun x => g β + ε * (x - β)) (B' := fun _ => ε) (by simp)
        ((continuous_const.add (continuous_const.mul
          (continuous_id.sub continuous_const))).continuousOn)
        (fun x _ => by
          have := (((hasDerivAt_id x).sub_const β).const_mul ε).const_add (g β)
          simpa using this.hasDerivWithinAt)
        (fun x _ _ => hε) ⟨ht.1.le, le_rfl⟩
      simpa using this
    have hgle : g t ≤ g β := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have htb : 0 < t - β := sub_pos.mpr ht.1
      have := hle (ε / (t - β)) (div_pos hε htb)
      rwa [div_mul_cancel₀ _ htb.ne'] at this
    have hnn := i4lPhi_nonneg ha.le hK (hf1 t (hsub ⟨ht.1.le, le_rfl⟩))
    simp only [g] at hgle
    linarith
  refine le_of_tendsto (f := fun t => c * (t - β)) (x := 𝓝[<] βc) ?_ ?_
  · have : Tendsto (fun t => c * (t - β)) (𝓝 βc) (𝓝 (c * (βc - β))) :=
      ((continuous_id.sub continuous_const).const_mul c).tendsto βc
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT hβ] with t ht using key t ht

/-! ### B. Continuity and the bubble in `β` -/

/-- `χ` is continuous on `[β₀, β_c(d))` (`d ≥ 2`, `β₀ ≥ 0`): locally Lipschitz by the integrated
Simon–Lebowitz bound `0 ≤ χ(t) - χ(s) ≤ 2d (t - s) χ(t)²`. -/
theorem iag_susc_continuousOn {d : ℕ} (hd : 2 ≤ d) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) :
    ContinuousOn (isingSusc d) (Ico β₀ (Ising.betaC d)) := by
  intro p hp
  obtain ⟨q, hpq, hq⟩ := exists_between hp.2
  set L : ℝ := (2 * d : ℝ) * isingSusc d q ^ 2
  have hL0 : 0 ≤ L := by positivity
  have hlip : LipschitzOnWith (Real.toNNReal L) (isingSusc d) (Icc β₀ q) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.coe_toNNReal _ hL0, Real.dist_eq, Real.dist_eq]
    have key : ∀ u v, u ∈ Icc β₀ q → v ∈ Icc β₀ q → u ≤ v →
        |isingSusc d u - isingSusc d v| ≤ L * |u - v| := by
      intro u v hu hv huv
      have hv' : v < Ising.betaC d := lt_of_le_of_lt hv.2 hq
      have hmono := isr_susc_mono hd (hβ₀.trans hu.1) huv hv'
      have hSL := isingSusc_sub_le_simonLebowitz hd (hβ₀.trans hu.1) huv hv'
      have hvq := isr_susc_mono hd (hβ₀.trans hv.1) hv.2 hq
      have h1 : 1 ≤ isingSusc d v := isr_one_le_susc hd (hβ₀.trans hv.1) hv'
      have hsq : isingSusc d v ^ 2 ≤ isingSusc d q ^ 2 := pow_le_pow_left₀ (by linarith) hvq 2
      rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
      have hd0 : (0 : ℝ) ≤ 2 * d := by positivity
      calc isingSusc d v - isingSusc d u ≤ (2 * d : ℝ) * (v - u) * isingSusc d v ^ 2 := hSL
        _ ≤ (2 * d : ℝ) * (v - u) * isingSusc d q ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg hd0 (by linarith))
        _ = L * (v - u) := by ring
    rcases le_total x y with hxy | hxy
    · exact key x y hx hy hxy
    · rw [abs_sub_comm, abs_sub_comm x]
      exact key y x hy hx hxy
  have hmem : Icc β₀ q ∈ 𝓝[Ico β₀ (Ising.betaC d)] p :=
    mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hpq))
      (fun z hz => ⟨hz.1.1, le_of_lt hz.2⟩)
  exact (hlip.continuousOn p ⟨hp.1, hpq.le⟩).mono_of_mem_nhdsWithin hmem

/-- Single correlations are at most the susceptibility. -/
lemma iag_corr_le_susc {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 ≤ β) (hlt : β < Ising.betaC d)
    (x : Site d) : freePhysTwoPoint d β x ≤ isingSusc d β := by
  simpa using (isingSusc_summable_subcritical hd hβ hlt).2.2 {x}

lemma iag_bubble_summable {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    (hlt : β < Ising.betaC d) : Summable fun x => freePhysTwoPoint d β x ^ 2 := by
  have hs := (isingSusc_summable_subcritical hd hβ hlt).1
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun x => ?_) (hs.mul_left (isingSusc d β))
  have h0 := i4b_freePhys_nonneg hβ x
  rw [sq]
  exact mul_le_mul_of_nonneg_right (iag_corr_le_susc hd hβ hlt x) h0

/-- **Bubble monotonicity and right-continuity bound.** For `0 ≤ s ≤ t < β_c(d)`,
`0 ≤ B(t) - B(s) ≤ 2 χ(t) (χ(t) - χ(s))`. -/
theorem iag_bubble_sub_le {d : ℕ} (hd : 2 ≤ d) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t < Ising.betaC d) :
    0 ≤ isingBubble d t - isingBubble d s ∧
      isingBubble d t - isingBubble d s ≤ 2 * isingSusc d t * (isingSusc d t - isingSusc d s) := by
  have ht0 : 0 ≤ t := hs.trans hst
  have hsl : s < Ising.betaC d := lt_of_le_of_lt hst ht
  have hBt := iag_bubble_summable hd ht0 ht
  have hBs := iag_bubble_summable hd hs hsl
  have hGt := (isingSusc_summable_subcritical hd ht0 ht).1
  have hGs := (isingSusc_summable_subcritical hd hs hsl).1
  have hdiff : isingBubble d t - isingBubble d s =
      ∑' x, (freePhysTwoPoint d t x ^ 2 - freePhysTwoPoint d s x ^ 2) := by
    unfold isingBubble
    rw [hBt.tsum_sub hBs]
  have hχ : isingSusc d t - isingSusc d s =
      ∑' x, (freePhysTwoPoint d t x - freePhysTwoPoint d s x) := by
    unfold isingSusc
    rw [hGt.tsum_sub hGs]
  have hterm : ∀ x, 0 ≤ freePhysTwoPoint d s x ∧
      freePhysTwoPoint d s x ≤ freePhysTwoPoint d t x ∧
      freePhysTwoPoint d t x ≤ isingSusc d t := fun x =>
    ⟨i4b_freePhys_nonneg hs x, isr_freePhys_mono hs hst x, iag_corr_le_susc hd ht0 ht x⟩
  refine ⟨?_, ?_⟩
  · rw [hdiff]
    refine tsum_nonneg fun x => ?_
    obtain ⟨h0, h1, -⟩ := hterm x
    nlinarith
  · rw [hdiff, hχ, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun x => ?_) (hBt.sub hBs) ((hGt.sub hGs).mul_left _)
    obtain ⟨h0, h1, h2⟩ := hterm x
    nlinarith

/-! ### C. The integrated Aizenman–Graham hypothesis -/

/-- **Integrated Aizenman–Graham inequality** on `[β₀, β_c(d))`: for `β₀ ≤ s ≤ t < β_c(d)`,
`c (t - s) χ(s)² ≤ (1 + B(t)) (χ(t) - χ(s))`. No derivative appears. -/
def IsingAGIntegrated (d : ℕ) (β₀ c : ℝ) : Prop :=
  ∀ s t, β₀ ≤ s → s ≤ t → t < Ising.betaC d →
    c * (t - s) * isingSusc d s ^ 2 ≤ (1 + isingBubble d t) * (isingSusc d t - isingSusc d s)

/-- **Integrated form ⇒ derivative form under differentiability.** -/
theorem isingAizenmanGraham_of_integrated {d : ℕ} (hd : 2 ≤ d) {β₀ c : ℝ} (hβ₀ : 0 ≤ β₀)
    (hdiff : IsingSuscDifferentiable d β₀) (hint : IsingAGIntegrated d β₀ c) :
    IsingAizenmanGraham d β₀ c := by
  intro t ht
  have ht0 : 0 ≤ t := hβ₀.trans ht.1
  have hB0 : 0 ≤ isingBubble d t := isingBubble_nonneg d t
  have hD : HasDerivAt (isingSusc d) (deriv (isingSusc d) t) t :=
    (hdiff t ht).hasDerivAt
  have hsl : Tendsto (slope (isingSusc d) t) (𝓝[>] t) (𝓝 (deriv (isingSusc d) t)) :=
    (hasDerivAt_iff_tendsto_slope.mp hD).mono_left
      (nhdsWithin_mono _ fun z hz => ne_of_gt hz)
  -- `χ` and `B` are right-continuous at `t`
  have hmem : Ico β₀ (Ising.betaC d) ∈ 𝓝[>] t :=
    mem_of_superset (Ioo_mem_nhdsGT ht.2) (fun z hz => ⟨ht.1.trans hz.1.le, hz.2⟩)
  have hχc : Tendsto (isingSusc d) (𝓝[>] t) (𝓝 (isingSusc d t)) :=
    ((iag_susc_continuousOn hd hβ₀) t ht).tendsto.mono_left (nhdsWithin_le_of_mem hmem)
  have hBc : Tendsto (isingBubble d) (𝓝[>] t) (𝓝 (isingBubble d t)) := by
    have hup : Tendsto (fun z => isingBubble d t +
        2 * isingSusc d z * (isingSusc d z - isingSusc d t)) (𝓝[>] t)
        (𝓝 (isingBubble d t + 2 * isingSusc d t * (isingSusc d t - isingSusc d t))) :=
      tendsto_const_nhds.add ((hχc.const_mul 2).mul (hχc.sub tendsto_const_nhds))
    rw [sub_self, mul_zero, add_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT ht.2] with z hz
      linarith [(iag_bubble_sub_le hd ht0 hz.1.le hz.2).1]
    · filter_upwards [Ioo_mem_nhdsGT ht.2] with z hz
      linarith [(iag_bubble_sub_le hd ht0 hz.1.le hz.2).2]
  have hlow : Tendsto (fun z => c * isingSusc d t ^ 2 / (1 + isingBubble d z)) (𝓝[>] t)
      (𝓝 (c * isingSusc d t ^ 2 / (1 + isingBubble d t))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add hBc) (by linarith)
  have hle : c * isingSusc d t ^ 2 / (1 + isingBubble d t) ≤ deriv (isingSusc d) t := by
    refine le_of_tendsto_of_tendsto hlow hsl ?_
    filter_upwards [Ioo_mem_nhdsGT ht.2] with z hz
    have hzt : 0 < z - t := sub_pos.mpr hz.1
    have hBz : 0 < 1 + isingBubble d z := by linarith [isingBubble_nonneg d z]
    have hI := hint t z ht.1 hz.1.le hz.2
    rw [slope_def_field, div_le_div_iff₀ hBz hzt]
    linarith
  rw [div_le_iff₀ (by linarith)] at hle
  linarith

/-- **Derivative form ⇒ integrated form** (`c > 0`): `c χ² > 0` forces `deriv χ ≠ 0`, so `χ` is
differentiable on the window, and `χ - κ u` with `κ = c χ(s)² / (1 + B(t))` is monotone on
`[s, t]` because `χ` and `B` are nondecreasing. -/
theorem isingAGIntegrated_of_aizenmanGraham {d : ℕ} (hd : 2 ≤ d) {β₀ c : ℝ} (hβ₀ : 0 ≤ β₀)
    (hc : 0 < c) (hAG : IsingAizenmanGraham d β₀ c) :
    IsingSuscDifferentiable d β₀ ∧ IsingAGIntegrated d β₀ c := by
  have hdiff : IsingSuscDifferentiable d β₀ := by
    intro t ht
    by_contra hnd
    have h := hAG t ht
    rw [deriv_zero_of_not_differentiableAt hnd, mul_zero] at h
    have h1 := isr_one_le_susc hd (hβ₀.trans ht.1) ht.2
    have : 0 < c * isingSusc d t ^ 2 := by positivity
    linarith
  refine ⟨hdiff, fun s t hs hst ht => ?_⟩
  have hs0 : 0 ≤ s := hβ₀.trans hs
  have hB1 : 0 < 1 + isingBubble d t := by linarith [isingBubble_nonneg d t]
  set κ : ℝ := c * isingSusc d s ^ 2 / (1 + isingBubble d t)
  have hsub : Icc s t ⊆ Ico β₀ (Ising.betaC d) := fun u hu => ⟨hs.trans hu.1, hu.2.trans_lt ht⟩
  have hda : ∀ u ∈ Ico β₀ (Ising.betaC d), HasDerivAt (fun u => isingSusc d u - κ * u)
      (deriv (isingSusc d) u - κ) u := fun u hu =>
    ((hdiff u hu).hasDerivAt.sub ((hasDerivAt_id u).const_mul κ)).congr_deriv (by simp)
  have hmono : MonotoneOn (fun u => isingSusc d u - κ * u) (Icc s t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s t) ?_ ?_ ?_
    · exact ((iag_susc_continuousOn hd hβ₀).mono hsub).sub
        (continuousOn_const.mul continuousOn_id)
    · intro u hu
      rw [interior_Icc] at hu
      exact (hda u (hsub (Ioo_subset_Icc_self hu))).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu' := hsub (Ioo_subset_Icc_self hu)
      have hu0 : 0 ≤ u := hβ₀.trans hu'.1
      rw [(hda u hu').deriv, sub_nonneg]
      have hAGu := hAG u hu'
      have hBu : 0 < 1 + isingBubble d u := by linarith [isingBubble_nonneg d u]
      have hχsu := isr_susc_mono hd hs0 hu.1.le hu'.2
      have hχs1 := isr_one_le_susc hd hs0 (hst.trans_lt ht)
      have hBut := (iag_bubble_sub_le hd hu0 hu.2.le ht).1
      have hDnn : 0 ≤ deriv (isingSusc d) u := by
        by_contra hneg
        push Not at hneg
        have : (1 + isingBubble d u) * deriv (isingSusc d) u < 0 :=
          mul_neg_of_pos_of_neg hBu hneg
        nlinarith
      rw [div_le_iff₀ hB1]
      have hsq : isingSusc d s ^ 2 ≤ isingSusc d u ^ 2 := pow_le_pow_left₀ (by linarith) hχsu 2
      calc c * isingSusc d s ^ 2 ≤ c * isingSusc d u ^ 2 := mul_le_mul_of_nonneg_left hsq hc.le
        _ ≤ (1 + isingBubble d u) * deriv (isingSusc d) u := hAGu
        _ ≤ deriv (isingSusc d) u * (1 + isingBubble d t) := by nlinarith
  have h := hmono ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  simp only at h
  have hκ : κ * (t - s) ≤ isingSusc d t - isingSusc d s := by linarith
  simp only [κ] at hκ
  rw [div_mul_eq_mul_div, div_le_iff₀ hB1] at hκ
  linarith

/-- **`IsingAizenmanGraham` splits into differentiability and the integrated form**
(`d ≥ 2`, `β₀ ≥ 0`, `c > 0`). -/
theorem isingAizenmanGraham_iff {d : ℕ} (hd : 2 ≤ d) {β₀ c : ℝ} (hβ₀ : 0 ≤ β₀) (hc : 0 < c) :
    IsingAizenmanGraham d β₀ c ↔ IsingSuscDifferentiable d β₀ ∧ IsingAGIntegrated d β₀ c :=
  ⟨isingAGIntegrated_of_aizenmanGraham hd hβ₀ hc,
    fun h => isingAizenmanGraham_of_integrated hd hβ₀ h.1 h.2⟩

/-! ### D. Windows from the integrated form alone -/

/-- **Potential bound from the integrated inequality** (`d ≥ 2`): if `B ≤ A + K log χ` on the
window, then `c (β_c - β) ≤ Φ_{1+A,K}(χ(β))`. -/
theorem isingSusc_phi_ge_of_integrated {d : ℕ} (hd : 2 ≤ d) {β₀ β c A K : ℝ} (hβ₀ : 0 ≤ β₀)
    (hc : 0 < c) (hA : 0 ≤ A) (hK : 0 ≤ K) (hint : IsingAGIntegrated d β₀ c)
    (hbub : ∀ t ∈ Ico β₀ (Ising.betaC d), isingBubble d t ≤ A + K * Real.log (isingSusc d t))
    (hβ : β ∈ Ico β₀ (Ising.betaC d)) :
    c * (Ising.betaC d - β) ≤ i4lPhi (1 + A) K (isingSusc d β) := by
  have hsub : Ico β (Ising.betaC d) ⊆ Ico β₀ (Ising.betaC d) := Ico_subset_Ico_left hβ.1
  refine iag_phi_ge_of_intIneq hβ.2 hc (by linarith) hK
    (fun t ht => isr_one_le_susc hd (hβ₀.trans (hsub ht).1) ht.2)
    ((iag_susc_continuousOn hd hβ₀).mono hsub) ?_
  intro s t hs hst ht
  have hs0 : 0 ≤ s := hβ₀.trans (hβ.1.trans hs)
  have hI := hint s t (hβ.1.trans hs) hst ht
  have hmono := isr_susc_mono hd hs0 hst ht
  have hB := hbub t ⟨hβ.1.trans (hs.trans hst), ht⟩
  have : (1 + isingBubble d t) * (isingSusc d t - isingSusc d s) ≤
      (1 + A + K * Real.log (isingSusc d t)) * (isingSusc d t - isingSusc d s) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith

/-- **`d ≥ 5`, from the integrated form:** `χ(β) ≤ (1 + C_d / β₀²) / (c (β_c - β))`. -/
theorem isingSusc_le_of_integrated_dim_ge_five {d : ℕ} (hd : 5 ≤ d) {β₀ β c : ℝ}
    (hβ₀ : 0 < β₀) (hc : 0 < c) (hint : IsingAGIntegrated d β₀ c)
    (hβ : β ∈ Ico β₀ (Ising.betaC d)) :
    isingSusc d β ≤ (1 + bubbleConstant d / β₀ ^ 2) / (c * (Ising.betaC d - β)) := by
  have hd2 : 2 ≤ d := by omega
  have hA : 0 ≤ bubbleConstant d / β₀ ^ 2 := div_nonneg (bubbleConstant_nonneg d) (sq_nonneg _)
  have h := isingSusc_phi_ge_of_integrated (K := 0) hd2 hβ₀.le hc hA le_rfl hint
    (fun t ht => by simpa using isingBubble_le_window_dim_ge_five hd hβ₀ ht) hβ
  have hχ1 := isr_one_le_susc hd2 (hβ₀.le.trans hβ.1) hβ.2
  have hχpos : 0 < isingSusc d β := lt_of_lt_of_le one_pos hχ1
  have hδ : 0 < c * (Ising.betaC d - β) := mul_pos hc (sub_pos.mpr hβ.2)
  unfold i4lPhi at h
  simp only [zero_mul, add_zero] at h
  rw [le_div_iff₀ hχpos] at h
  rw [le_div_iff₀ hδ]
  linarith

/-- **`d ≥ 5`, two-sided, from the integrated form alone:**
`1 / (2d (β_c - β)) ≤ χ(β) ≤ (1 + C_d / β₀²) / (c (β_c - β))`. -/
theorem isingSusc_two_sided_dim_ge_five_of_integrated {d : ℕ} (hd : 5 ≤ d) {β₀ β c : ℝ}
    (hβ₀ : 0 < β₀) (hc : 0 < c) (hint : IsingAGIntegrated d β₀ c)
    (hβ : β ∈ Ico β₀ (Ising.betaC d)) :
    1 / ((2 * d : ℝ) * (Ising.betaC d - β)) ≤ isingSusc d β ∧
      isingSusc d β ≤ (1 + bubbleConstant d / β₀ ^ 2) / (c * (Ising.betaC d - β)) :=
  ⟨isingSusc_ge_meanfield (by omega) (hβ₀.le.trans hβ.1) hβ.2,
    isingSusc_le_of_integrated_dim_ge_five hd hβ₀ hc hint hβ⟩

/-- **4D log-corrected upper bound from the integrated form alone.** With `δ = β_c(4) - β`,
`A₀ = (27 / 8) β₀⁻² (log(1 + 4β_c(4)) + log(3 · 33⁴))` and `K₀ = (27 / 2) β₀⁻²`,
`χ(β) ≤ (2 / (c δ)) (1 + A₀ + K₀ log (2 K₀ / (c δ)))`. -/
theorem ising4dSusc_le_log_of_integrated {beta0 β c : ℝ} (hbeta0 : 0 < beta0) (hc : 0 < c)
    (hint : IsingAGIntegrated 4 beta0 c) (hβ : β ∈ Ico beta0 (Ising.betaC 4)) :
    isingSusc 4 β ≤ 2 / (c * (Ising.betaC 4 - β)) *
      (1 + (27 / 8) / beta0 ^ 2 *
          (Real.log (1 + 4 * Ising.betaC 4) + Real.log (3 * 33 ^ 4)) +
        (27 / 2) / beta0 ^ 2 *
          Real.log (2 * ((27 / 2) / beta0 ^ 2) / (c * (Ising.betaC 4 - β)))) := by
  have hβc := isr_betaC_pos (d := 4) (by norm_num)
  have hA : 0 ≤ (27 / 8) / beta0 ^ 2 *
      (Real.log (1 + 4 * Ising.betaC 4) + Real.log (3 * 33 ^ 4)) := by
    have h1 : 0 ≤ Real.log (1 + 4 * Ising.betaC 4) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log (3 * 33 ^ 4 : ℝ) := Real.log_nonneg (by norm_num)
    positivity
  have hK : 0 < (27 / 2) / beta0 ^ 2 := by positivity
  exact i4l_le_of_phi_ge hc (sub_pos.mpr hβ.2) hK
    (isr_one_le_susc (by norm_num) (hbeta0.le.trans hβ.1) hβ.2)
    (isingSusc_phi_ge_of_integrated (by norm_num) hbeta0.le hc hA hK.le hint
      (ising4DBubbleLogBound_of_pos hbeta0) hβ)

/-- **4D two-sided log window from the integrated form alone.** -/
theorem ising4dSusc_two_sided_log_of_integrated {beta0 β c : ℝ} (hbeta0 : 0 < beta0)
    (hc : 0 < c) (hint : IsingAGIntegrated 4 beta0 c) (hβ : β ∈ Ico beta0 (Ising.betaC 4)) :
    1 / (8 * (Ising.betaC 4 - β)) ≤ isingSusc 4 β ∧
      isingSusc 4 β ≤ 2 / (c * (Ising.betaC 4 - β)) *
        (1 + (27 / 8) / beta0 ^ 2 *
            (Real.log (1 + 4 * Ising.betaC 4) + Real.log (3 * 33 ^ 4)) +
          (27 / 2) / beta0 ^ 2 *
            Real.log (2 * ((27 / 2) / beta0 ^ 2) / (c * (Ising.betaC 4 - β)))) :=
  ⟨ising4dSusc_ge_meanfield (hbeta0.le.trans hβ.1) hβ.2,
    ising4dSusc_le_log_of_integrated hbeta0 hc hint hβ⟩

/-- **4D exponent `1` up to logarithms from the integrated form alone:**
`log χ(β) / log (1 / (β_c(4) - β)) → 1` as `β ↑ β_c(4)`. -/
theorem ising4dSusc_log_ratio_tendsto_one_of_integrated {beta0 c : ℝ} (hbeta0 : 0 < beta0)
    (hlt : beta0 < Ising.betaC 4) (hc : 0 < c) (hint : IsingAGIntegrated 4 beta0 c) :
    Tendsto (fun β => Real.log (isingSusc 4 β) / Real.log (1 / (Ising.betaC 4 - β)))
      (𝓝[<] Ising.betaC 4) (𝓝 1) := by
  refine i4l_log_ratio_tendsto_one (C := 8) (K := (27 / 2) / beta0 ^ 2)
    (a := 1 + (27 / 8) / beta0 ^ 2 *
      (Real.log (1 + 4 * Ising.betaC 4) + Real.log (3 * 33 ^ 4)))
    (by norm_num) hc (by positivity) ?_
  filter_upwards [Ioo_mem_nhdsLT hlt] with β hβ
  exact ising4dSusc_two_sided_log_of_integrated hbeta0 hc hint ⟨hβ.1.le, hβ.2⟩

end AizenmanGrahamIneq

end Triviality
end Ising
end StatMech
