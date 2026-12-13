/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.BubbleTriviality

/-!
# 4D Ising Susceptibility / Bubble Logarithmic-Scaling Differential-Inequality Bridge

The classical route to the behaviour of the susceptibility `χ(β) = ∑_x ⟨σ_0 σ_x⟩_β` as
`β ↑ β_c(d)` combines two differential inequalities:

* the **Simon–Lebowitz upper inequality** `χ' ≤ 2 d χ²`, which with `χ(β) → ∞` at `β_c` gives the
  mean-field lower bound `χ(β) ≥ 1 / (2 d (β_c - β))` (`γ ≥ 1`), and
* the **Aizenman–Graham lower inequality** `c χ² ≤ (1 + B(β)) χ'` (Aizenman–Graham 1983, used again
  in Aizenman–Duminil-Copin 2021), where `B(β) = ∑_x ⟨σ_0 σ_x⟩_β²` is the bubble diagram.

In `d ≥ 5` the bubble stays bounded below `β_c`, so `χ ≍ (β_c - β)⁻¹`. In `d = 4` the infrared
bound only gives `B ≤ A + K log χ`, and the two inequalities combine into the log-corrected window
`1 / (8 (β_c - β)) ≤ χ(β) ≤ C (β_c - β)⁻¹ log (1 / (β_c - β))`, hence
`log χ(β) / log (1 / (β_c - β)) → 1`.

## Contents

* **Section A (analysis, unconditional).** For an arbitrary `f ≥ 1` differentiable on `[β, β_c)`:
  * `i4l_phi_ge_of_diffIneq`: `c f² ≤ (a + K log f) f'` gives
    `c (β_c - β) ≤ (a + K + K log f(β)) / f(β)` (potential `i4lPhi`; no blow-up hypothesis);
  * `i4l_le_of_phi_ge`: inversion, `f(β) ≤ (2 / (c δ)) (a + K log (2 K / (c δ)))`;
  * `i4l_le_of_diffIneq_const`: the `K = 0` case, `f(β) ≤ a / (c (β_c - β))`;
  * `i4l_ge_of_upperDiffIneq`: `f' ≤ C f²` and `f → ∞` give `1 / (C (β_c - β)) ≤ f(β)`;
  * `i4l_log_ratio_tendsto_one`: two-sided log-corrected bounds give `log f / log (1/δ) → 1`.
* **Section B (`ℤ^d` Ising, unconditional input).** `isingSusc d β` and `isingBubble d β` (as
  `tsum`s of `freePhysTwoPoint`), `isingBubble_nonneg`, and the unconditional `d ≥ 5` bound
  `isingBubble_le_dim_ge_five`: `B(β) ≤ bubbleConstant d / β²` for `0 < β < β_c(d)`.
* **Section C (`ℤ^d` Ising, conditional; hypotheses are named `Prop`s, never axioms).**
  `IsingSuscRegular`, `IsingSimonLebowitz`, `IsingAizenmanGraham`, `IsingSuscBlowUp`,
  `Ising4DBubbleLogBound`. Results:
  * `isingSusc_ge_of_simonLebowitz` (`γ ≥ 1`, any `d`);
  * `isingSusc_le_of_aizenmanGraham_dim_ge_five` (`d ≥ 5`, bubble input unconditional) and
    `isingSusc_two_sided_dim_ge_five` (`χ ≍ (β_c - β)⁻¹`);
  * `ising4dSusc_le_log_of_aizenmanGraham` (the 4D log-corrected upper bound),
    `ising4dSusc_two_sided_log` and `ising4dSusc_log_ratio_tendsto_one`.

Not covered here: the Aizenman–Graham inequality itself (random-current switching plus the
improved tree-diagram bound), differentiability of the infinite-volume susceptibility, and the
4D bubble bound `B ≤ A + K log χ` in infinite volume. Each is a separate named hypothesis.
-/

@[expose] public section

open Filter Topology Set

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Ising StatMech.Lattice StatMech.Percolation

/-! ## A. Differential-Inequality Bridge (pure analysis) -/

section Bridge

/-- The potential `Φ(x) = (a + K + K log x) / x` whose derivative along the flow of
`f' ≥ c f² / (a + K log f)` is at most `-c`. -/
noncomputable def i4lPhi (a K x : ℝ) : ℝ := (a + K + K * Real.log x) / x

lemma i4lPhi_nonneg {a K x : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (hx : 1 ≤ x) :
    0 ≤ i4lPhi a K x := by
  unfold i4lPhi
  have := Real.log_nonneg hx
  have : 0 ≤ K * Real.log x := mul_nonneg hK this
  exact div_nonneg (by linarith) (by linarith)

lemma i4lPhi_hasDerivAt {a K x : ℝ} (hx : 0 < x) :
    HasDerivAt (i4lPhi a K) (-(a + K * Real.log x) / x ^ 2) x := by
  have h1 : HasDerivAt (fun y => a + K + K * Real.log y) (K * x⁻¹) x := by
    simpa using ((Real.hasDerivAt_log hx.ne').const_mul K).const_add (a + K)
  have h2 := h1.div (hasDerivAt_id x) hx.ne'
  refine h2.congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- **Integrated Aizenman–Graham bridge.** If `f ≥ 1` is differentiable on `[β, β_c)` and obeys
`c f² ≤ (a + K log f) f'` there, then `c (β_c - β) ≤ (a + K + K log f(β)) / f(β)`.
No blow-up assumption at `β_c` is needed. -/
theorem i4l_phi_ge_of_diffIneq {f f' : ℝ → ℝ} {β βc c a K : ℝ}
    (hβ : β < βc) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hf1 : ∀ t ∈ Ico β βc, 1 ≤ f t)
    (hderiv : ∀ t ∈ Ico β βc, HasDerivAt f (f' t) t)
    (hAG : ∀ t ∈ Ico β βc, c * f t ^ 2 ≤ (a + K * Real.log (f t)) * f' t) :
    c * (βc - β) ≤ i4lPhi a K (f β) := by
  -- for every `t ∈ (β, β_c)`, `c (t - β) ≤ Φ(f β) - Φ(f t) ≤ Φ(f β)`
  have key : ∀ t ∈ Ioo β βc, c * (t - β) ≤ i4lPhi a K (f β) := by
    intro t ht
    let g : ℝ → ℝ := fun s => i4lPhi a K (f s) + c * s
    have hsub : Icc β t ⊆ Ico β βc := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have hgd : ∀ s ∈ Icc β t, HasDerivAt g
        (-(a + K * Real.log (f s)) / f s ^ 2 * f' s + c) s := by
      intro s hs
      have hfpos : 0 < f s := lt_of_lt_of_le one_pos (hf1 s (hsub hs))
      have := (i4lPhi_hasDerivAt (a := a) (K := K) hfpos).comp s (hderiv s (hsub hs))
      exact this.add ((hasDerivAt_id s).const_mul c) |>.congr_deriv (by simp)
    have hcont : ContinuousOn g (Icc β t) := fun s hs =>
      (hgd s hs).continuousAt.continuousWithinAt
    obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope g _ ht.1 hcont
      (fun s hs => hgd s (Ioo_subset_Icc_self hs))
    have hs' : s ∈ Ico β βc := hsub (Ioo_subset_Icc_self hs)
    have hfpos : 0 < f s := lt_of_lt_of_le one_pos (hf1 s hs')
    have hle : -(a + K * Real.log (f s)) / f s ^ 2 * f' s + c ≤ 0 := by
      have h := hAG s hs'
      have hsq : 0 < f s ^ 2 := by positivity
      rw [div_mul_eq_mul_div, div_add' _ _ _ hsq.ne', div_nonpos_iff]
      right
      exact ⟨by nlinarith, hsq.le⟩
    rw [hslope] at hle
    have htb : 0 < t - β := sub_pos.mpr ht.1
    have hgle : g t ≤ g β := by
      rw [div_nonpos_iff] at hle
      rcases hle with ⟨_, h⟩ | ⟨h, _⟩
      · linarith
      · linarith
    have hnn := i4lPhi_nonneg ha hK (hf1 t (hsub ⟨ht.1.le, le_rfl⟩))
    simp only [g] at hgle
    linarith
  refine le_of_tendsto (f := fun t => c * (t - β)) (x := 𝓝[<] βc) ?_ ?_
  · have : Tendsto (fun t => c * (t - β)) (𝓝 βc) (𝓝 (c * (βc - β))) :=
      ((continuous_id.sub continuous_const).const_mul c).tendsto βc
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT hβ] with t ht using key t ht

/-- **Inversion of the potential bound.** If `x ≥ 1` and `c δ ≤ (a + K + K log x) / x`, then
`x ≤ (2 / (c δ)) (a + K log (2 K / (c δ)))`: `x` is at most `δ⁻¹ log δ⁻¹` up to constants. -/
theorem i4l_le_of_phi_ge {x δ c a K : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hK : 0 < K)
    (hx : 1 ≤ x) (h : c * δ ≤ i4lPhi a K x) :
    x ≤ 2 / (c * δ) * (a + K * Real.log (2 * K / (c * δ))) := by
  have hxpos : 0 < x := lt_of_lt_of_le one_pos hx
  have hcd : 0 < c * δ := mul_pos hc hδ
  have h1 : c * δ * x ≤ a + K + K * Real.log x := by
    unfold i4lPhi at h; rwa [le_div_iff₀ hxpos] at h
  have hy : 0 < x * (c * δ) / (2 * K) := by positivity
  have hlogy := Real.log_le_sub_one_of_pos hy
  have hsplit : Real.log (x * (c * δ) / (2 * K)) =
      Real.log x - Real.log (2 * K / (c * δ)) := by
    rw [show x * (c * δ) / (2 * K) = x / (2 * K / (c * δ)) by field_simp,
      Real.log_div hxpos.ne' (by positivity)]
  rw [hsplit] at hlogy
  have h2 : K * Real.log x ≤ K * Real.log (2 * K / (c * δ)) + c * δ * x / 2 - K := by
    have := mul_le_mul_of_nonneg_left hlogy hK.le
    have hK2 : K * (x * (c * δ) / (2 * K) - 1) = c * δ * x / 2 - K := by
      field_simp
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hcd]
  nlinarith

/-- The `K = 0` case of the bridge: `c f² ≤ a f'` on `[β, β_c)` gives `f(β) ≤ a / (c (β_c - β))`.
-/
theorem i4l_le_of_diffIneq_const {f f' : ℝ → ℝ} {β βc c a : ℝ}
    (hβ : β < βc) (hc : 0 < c) (ha : 0 ≤ a)
    (hf1 : ∀ t ∈ Ico β βc, 1 ≤ f t)
    (hderiv : ∀ t ∈ Ico β βc, HasDerivAt f (f' t) t)
    (hAG : ∀ t ∈ Ico β βc, c * f t ^ 2 ≤ a * f' t) :
    f β ≤ a / (c * (βc - β)) := by
  have h := i4l_phi_ge_of_diffIneq (K := 0) hβ ha le_rfl hf1 hderiv
    (fun t ht => by simpa using hAG t ht)
  have hfpos : 0 < f β := lt_of_lt_of_le one_pos (hf1 β ⟨le_rfl, hβ⟩)
  have hδ : 0 < c * (βc - β) := mul_pos hc (sub_pos.mpr hβ)
  unfold i4lPhi at h
  simp only [zero_mul, add_zero] at h
  rw [le_div_iff₀ hfpos] at h
  rw [le_div_iff₀ hδ]
  linarith

/-- **Integrated Lebowitz / Simon bridge.** If `f ≥ 1` is differentiable on `[β, β_c)`,
`f' ≤ C f²` there and `f → ∞` as `t ↑ β_c`, then `1 / (C (β_c - β)) ≤ f β`. -/
theorem i4l_ge_of_upperDiffIneq {f f' : ℝ → ℝ} {β βc C : ℝ}
    (hβ : β < βc)
    (hf1 : ∀ t ∈ Ico β βc, 1 ≤ f t)
    (hderiv : ∀ t ∈ Ico β βc, HasDerivAt f (f' t) t)
    (hup : ∀ t ∈ Ico β βc, f' t ≤ C * f t ^ 2)
    (hblow : Tendsto f (𝓝[<] βc) atTop) :
    1 / (C * (βc - β)) ≤ f β := by
  have key : ∀ t ∈ Ioo β βc, (f β)⁻¹ ≤ (f t)⁻¹ + C * (t - β) := by
    intro t ht
    let g : ℝ → ℝ := fun s => -(f s)⁻¹ - C * s
    have hsub : Icc β t ⊆ Ico β βc := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have hgd : ∀ s ∈ Icc β t, HasDerivAt g (f' s / f s ^ 2 - C) s := by
      intro s hs
      have hfpos : 0 < f s := lt_of_lt_of_le one_pos (hf1 s (hsub hs))
      have h1 := ((hderiv s (hsub hs)).inv hfpos.ne').neg
      have h2 := (hasDerivAt_id s).const_mul C
      exact (h1.sub h2).congr_deriv (by simp; ring)
    have hcont : ContinuousOn g (Icc β t) := fun s hs =>
      (hgd s hs).continuousAt.continuousWithinAt
    obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope g _ ht.1 hcont
      (fun s hs => hgd s (Ioo_subset_Icc_self hs))
    have hs' : s ∈ Ico β βc := hsub (Ioo_subset_Icc_self hs)
    have hfpos : 0 < f s := lt_of_lt_of_le one_pos (hf1 s hs')
    have hle : f' s / f s ^ 2 - C ≤ 0 := by
      have hsq : 0 < f s ^ 2 := by positivity
      rw [sub_nonpos, div_le_iff₀ hsq]
      exact hup s hs'
    rw [hslope] at hle
    have hgle : g t ≤ g β := by
      rw [div_nonpos_iff] at hle
      rcases hle with ⟨_, h⟩ | ⟨h, _⟩
      · linarith [ht.1]
      · linarith
    simp only [g] at hgle
    linarith
  have hlim : Tendsto (fun t => (f t)⁻¹ + C * (t - β)) (𝓝[<] βc) (𝓝 (0 + C * (βc - β))) := by
    refine (tendsto_inv_atTop_zero.comp hblow).add ?_
    exact ((((continuous_id.sub continuous_const).const_mul C).tendsto βc)).mono_left
      nhdsWithin_le_nhds
  have hinv : (f β)⁻¹ ≤ C * (βc - β) := by
    have h := ge_of_tendsto hlim
      (by filter_upwards [Ioo_mem_nhdsLT hβ] with t ht using key t ht)
    simpa using h
  have hfpos : 0 < f β := lt_of_lt_of_le one_pos (hf1 β ⟨le_rfl, hβ⟩)
  rw [one_div]
  calc (C * (βc - β))⁻¹ ≤ ((f β)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hfpos) hinv
    _ = f β := inv_inv _

/-- `log (A + K L) / L → 0` as `L → ∞`. -/
lemma i4l_tendsto_log_affine_div {A K : ℝ} (hK : 0 < K) :
    Tendsto (fun L : ℝ => Real.log (A + K * L) / L) atTop (𝓝 0) := by
  have hlog : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hup : Tendsto (fun L : ℝ => Real.log (2 * K) / L + Real.log L / L) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).add hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop (max 1 ((1 - A) / K))] with L hL
    have hL1 : 1 ≤ L := le_of_max_le_left hL
    have hAK : 1 ≤ A + K * L := by
      have := le_of_max_le_right hL
      rw [div_le_iff₀ hK] at this; linarith
    exact div_nonneg (Real.log_nonneg hAK) (by linarith)
  · filter_upwards [eventually_ge_atTop (max 1 ((1 - A) / K)),
      eventually_ge_atTop (|A| / K)] with L hL hL2
    have hL1 : 1 ≤ L := le_of_max_le_left hL
    have hLpos : 0 < L := by linarith
    have hAK : 1 ≤ A + K * L := by
      have := le_of_max_le_right hL
      rw [div_le_iff₀ hK] at this; linarith
    have hle : A + K * L ≤ 2 * K * L := by
      rw [div_le_iff₀ hK] at hL2; linarith [le_abs_self A]
    have := Real.log_le_log (by linarith) hle
    rw [Real.log_mul (by positivity) hLpos.ne'] at this
    rw [← add_div]
    exact div_le_div_of_nonneg_right this hLpos.le

/-- **Log-ratio exponent from two-sided log-corrected bounds.** If, as `β ↑ β_c`, eventually
`1 / (C (β_c - β)) ≤ f β ≤ (2 / (c (β_c - β))) (a + K log (2 K / (c (β_c - β))))`, then
`log f β / log (1 / (β_c - β)) → 1`: the exponent is exactly `1`, and the correction is at most a
logarithm. -/
theorem i4l_log_ratio_tendsto_one {f : ℝ → ℝ} {βc C c a K : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hK : 0 < K)
    (hbd : ∀ᶠ β in 𝓝[<] βc, 1 / (C * (βc - β)) ≤ f β ∧
      f β ≤ 2 / (c * (βc - β)) * (a + K * Real.log (2 * K / (c * (βc - β))))) :
    Tendsto (fun β => Real.log (f β) / Real.log (1 / (βc - β))) (𝓝[<] βc) (𝓝 1) := by
  -- `L(β) = log (1 / (β_c - β)) → ∞`
  have hu : Tendsto (fun β => βc - β) (𝓝[<] βc) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun β => βc - β) (𝓝 βc) (𝓝 (βc - βc)) :=
        (continuous_const.sub continuous_id).tendsto βc
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with β hβ
      exact sub_pos.mpr (Set.mem_Iio.mp hβ)
  have hLtop : Tendsto (fun β => Real.log (1 / (βc - β))) (𝓝[<] βc) atTop := by
    have h1 : Tendsto (fun u : ℝ => Real.log (1 / u)) (𝓝[>] 0) atTop := by
      simp only [one_div, Real.log_inv]
      exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    exact h1.comp hu
  set A' : ℝ := a + K * Real.log (2 * K / c)
  have hlow : Tendsto (fun L : ℝ => 1 - Real.log C / L) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := Real.log C)).div_atTop tendsto_id)
    simpa using this
  have hhigh : Tendsto (fun L : ℝ => 1 + Real.log (2 / c) / L + Real.log (A' + K * L) / L)
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).add
      (i4l_tendsto_log_affine_div (A := A') hK)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlow.comp hLtop) (hhigh.comp hLtop) ?_ ?_
  · filter_upwards [hbd, hLtop.eventually_gt_atTop 0, self_mem_nhdsWithin] with β hb hL hβ
    have hδ : 0 < βc - β := sub_pos.mpr (Set.mem_Iio.mp hβ)
    set L := Real.log (1 / (βc - β))
    have hpos : 0 < 1 / (C * (βc - β)) := by positivity
    have hlog := Real.log_le_log hpos hb.1
    have heq : Real.log (1 / (C * (βc - β))) = L - Real.log C := by
      rw [show 1 / (C * (βc - β)) = (1 / (βc - β)) / C by field_simp,
        Real.log_div (by positivity) hC.ne']
    rw [heq] at hlog
    simp only [Function.comp]
    rw [sub_div' hL.ne', div_le_div_iff_of_pos_right hL]
    linarith
  · filter_upwards [hbd, hLtop.eventually_gt_atTop 0, self_mem_nhdsWithin,
      hLtop.eventually_gt_atTop (-A' / K)] with β hb hL hβ hLA
    have hδ : 0 < βc - β := sub_pos.mpr (Set.mem_Iio.mp hβ)
    set L := Real.log (1 / (βc - β))
    have hApos : 0 < A' + K * L := by
      rw [div_lt_iff₀ hK] at hLA; linarith
    have hfpos : 0 < f β := lt_of_lt_of_le (by positivity) hb.1
    have hinner : a + K * Real.log (2 * K / (c * (βc - β))) = A' + K * L := by
      rw [show 2 * K / (c * (βc - β)) = (2 * K / c) * (1 / (βc - β)) by field_simp,
        Real.log_mul (by positivity) (by positivity)]
      ring
    rw [hinner] at hb
    have hlog := Real.log_le_log hfpos hb.2
    rw [Real.log_mul (by positivity) hApos.ne',
      show 2 / (c * (βc - β)) = (2 / c) * (1 / (βc - β)) by field_simp,
      Real.log_mul (by positivity) (by positivity)] at hlog
    simp only [Function.comp]
    rw [div_le_iff₀ hL]
    have hexp : (1 + Real.log (2 / c) / L + Real.log (A' + K * L) / L) * L =
        L + Real.log (2 / c) + Real.log (A' + K * L) := by
      field_simp
    rw [hexp]
    linarith

end Bridge

/-! ## B. `ℤ^d` Ising Susceptibility and Bubble -/

section IsingObjects

/-- Infinite-volume free-boundary `ℤ^d` Ising susceptibility `χ(β) = ∑' x, ⟨σ_0 σ_x⟩_β`. -/
noncomputable def isingSusc (d : ℕ) (β : ℝ) : ℝ :=
  ∑' x : Site d, freePhysTwoPoint d β x

/-- Infinite-volume free-boundary `ℤ^d` Ising bubble diagram `B(β) = ∑' x, ⟨σ_0 σ_x⟩_β²`. -/
noncomputable def isingBubble (d : ℕ) (β : ℝ) : ℝ :=
  ∑' x : Site d, (freePhysTwoPoint d β x) ^ 2

lemma isingBubble_nonneg (d : ℕ) (β : ℝ) : 0 ≤ isingBubble d β :=
  tsum_nonneg fun _ => sq_nonneg _

/-- **Unconditional `d ≥ 5` subcritical bubble bound:** for `0 < β < β_c(d)`,
`B(β) ≤ bubbleConstant d / β²`. -/
theorem isingBubble_le_dim_ge_five {d : ℕ} (hd : 5 ≤ d) {β : ℝ} (hβ : 0 < β)
    (hlt : β < Ising.betaC d) :
    isingBubble d β ≤ bubbleConstant d / β ^ 2 := by
  rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le (by omega : 2 ≤ d)] at hlt
  exact Real.tsum_le_of_sum_le (fun _ => sq_nonneg _)
    (subcritical_ising_bubble_finset_le_dim_ge_five hd hβ hlt)

/-- The `d ≥ 5` bubble bound is uniform on every window `[β₀, β_c(d))` with `β₀ > 0`. -/
theorem isingBubble_le_window_dim_ge_five {d : ℕ} (hd : 5 ≤ d) {β₀ β : ℝ} (hβ₀ : 0 < β₀)
    (hβ : β ∈ Ico β₀ (Ising.betaC d)) :
    isingBubble d β ≤ bubbleConstant d / β₀ ^ 2 := by
  have hβpos : 0 < β := lt_of_lt_of_le hβ₀ hβ.1
  refine (isingBubble_le_dim_ge_five hd hβpos hβ.2).trans ?_
  have hb : 0 ≤ bubbleConstant d := bubbleConstant_nonneg d
  exact div_le_div_of_nonneg_left hb (by positivity) (pow_le_pow_left₀ hβ₀.le hβ.1 2)

end IsingObjects

/-! ## C. Conditional Susceptibility Scaling (named hypotheses) -/

section IsingScaling

/-- Regularity of the infinite-volume susceptibility on the window `[β₀, β_c(d))`: it is finite
with `χ ≥ 1` (the `x = 0` term) and differentiable. Not proved in this repository. -/
def IsingSuscRegular (d : ℕ) (β₀ : ℝ) : Prop :=
  ∀ t ∈ Ico β₀ (Ising.betaC d),
    1 ≤ isingSusc d t ∧ HasDerivAt (isingSusc d) (deriv (isingSusc d) t) t

/-- Simon–Lebowitz upper differential inequality `χ' ≤ 2 d χ²` on `[β₀, β_c(d))`
(proved in this repository on finite tori: `hasDerivAt_vertexSusceptibility_le_lebowitz`). -/
def IsingSimonLebowitz (d : ℕ) (β₀ : ℝ) : Prop :=
  ∀ t ∈ Ico β₀ (Ising.betaC d),
    deriv (isingSusc d) t ≤ (2 * d : ℝ) * isingSusc d t ^ 2

/-- Aizenman–Graham lower differential inequality `c χ² ≤ (1 + B) χ'` on `[β₀, β_c(d))`
(Aizenman–Graham 1983, constant `c > 0` left free). -/
def IsingAizenmanGraham (d : ℕ) (β₀ c : ℝ) : Prop :=
  ∀ t ∈ Ico β₀ (Ising.betaC d),
    c * isingSusc d t ^ 2 ≤ (1 + isingBubble d t) * deriv (isingSusc d) t

/-- Divergence of the susceptibility at criticality: `χ(β) → ∞` as `β ↑ β_c(d)`. -/
def IsingSuscBlowUp (d : ℕ) : Prop :=
  Tendsto (isingSusc d) (𝓝[<] Ising.betaC d) atTop

/-- 4D infrared bubble bound `B(β) ≤ A + K log χ(β)` on `[β₀, β_c(4))`. -/
def Ising4DBubbleLogBound (β₀ A K : ℝ) : Prop :=
  ∀ t ∈ Ico β₀ (Ising.betaC 4), isingBubble 4 t ≤ A + K * Real.log (isingSusc 4 t)

/-- **Mean-field lower bound `γ ≥ 1` (any `d`):** under regularity, Simon–Lebowitz and blow-up,
`1 / (2 d (β_c - β)) ≤ χ(β)` for every `β ∈ [β₀, β_c(d))`. -/
theorem isingSusc_ge_of_simonLebowitz {d : ℕ} {β₀ β : ℝ}
    (hreg : IsingSuscRegular d β₀) (hSL : IsingSimonLebowitz d β₀) (hblow : IsingSuscBlowUp d)
    (hβ : β ∈ Ico β₀ (Ising.betaC d)) :
    1 / ((2 * d : ℝ) * (Ising.betaC d - β)) ≤ isingSusc d β := by
  have hsub : Ico β (Ising.betaC d) ⊆ Ico β₀ (Ising.betaC d) :=
    Ico_subset_Ico_left hβ.1
  exact i4l_ge_of_upperDiffIneq hβ.2 (fun t ht => (hreg t (hsub ht)).1)
    (fun t ht => (hreg t (hsub ht)).2) (fun t ht => hSL t (hsub ht)) hblow

/-- From Aizenman–Graham and a bubble bound `B ≤ A + K log χ` on the window, the integrated
inequality `c (β_c - β) ≤ (1 + A + K + K log χ(β)) / χ(β)`. -/
theorem isingSusc_phi_ge_of_aizenmanGraham {d : ℕ} {β₀ β c A K : ℝ}
    (hc : 0 < c) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hreg : IsingSuscRegular d β₀) (hAG : IsingAizenmanGraham d β₀ c)
    (hbub : ∀ t ∈ Ico β₀ (Ising.betaC d), isingBubble d t ≤ A + K * Real.log (isingSusc d t))
    (hβ : β ∈ Ico β₀ (Ising.betaC d)) :
    c * (Ising.betaC d - β) ≤ i4lPhi (1 + A) K (isingSusc d β) := by
  have hsub : Ico β (Ising.betaC d) ⊆ Ico β₀ (Ising.betaC d) :=
    Ico_subset_Ico_left hβ.1
  refine i4l_phi_ge_of_diffIneq hβ.2 (by linarith) hK (fun t ht => (hreg t (hsub ht)).1)
    (fun t ht => (hreg t (hsub ht)).2) ?_
  intro t ht
  have ht' := hsub ht
  have h1 := hAG t ht'
  have hB := isingBubble_nonneg d t
  have hχ1 := (hreg t ht').1
  have hderiv_nn : 0 ≤ deriv (isingSusc d) t := by
    by_contra hneg
    rw [not_le] at hneg
    have : (1 + isingBubble d t) * deriv (isingSusc d) t < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hneg
    have : 0 < c * isingSusc d t ^ 2 := by positivity
    linarith
  calc c * isingSusc d t ^ 2 ≤ (1 + isingBubble d t) * deriv (isingSusc d) t := h1
    _ ≤ (1 + A + K * Real.log (isingSusc d t)) * deriv (isingSusc d) t := by
      have := hbub t ht'
      exact mul_le_mul_of_nonneg_right (by linarith) hderiv_nn

/-- **Mean-field upper bound in `d ≥ 5`:** under regularity and Aizenman–Graham on
`[β₀, β_c(d))` with `β₀ > 0` (the bubble input is unconditional here),
`χ(β) ≤ (1 + bubbleConstant d / β₀²) / (c (β_c - β))`. -/
theorem isingSusc_le_of_aizenmanGraham_dim_ge_five {d : ℕ} (hd : 5 ≤ d) {β₀ β c : ℝ}
    (hβ₀ : 0 < β₀) (hc : 0 < c)
    (hreg : IsingSuscRegular d β₀) (hAG : IsingAizenmanGraham d β₀ c)
    (hβ : β ∈ Ico β₀ (Ising.betaC d)) :
    isingSusc d β ≤ (1 + bubbleConstant d / β₀ ^ 2) / (c * (Ising.betaC d - β)) := by
  have hA : 0 ≤ bubbleConstant d / β₀ ^ 2 := div_nonneg (bubbleConstant_nonneg d) (sq_nonneg _)
  have h := isingSusc_phi_ge_of_aizenmanGraham (K := 0) hc hA le_rfl hreg hAG
    (fun t ht => by simpa using isingBubble_le_window_dim_ge_five hd hβ₀ ht) hβ
  have hχ1 := (hreg β hβ).1
  have hχpos : 0 < isingSusc d β := lt_of_lt_of_le one_pos hχ1
  have hδ : 0 < c * (Ising.betaC d - β) := mul_pos hc (sub_pos.mpr hβ.2)
  unfold i4lPhi at h
  simp only [zero_mul, add_zero] at h
  rw [le_div_iff₀ hχpos] at h
  rw [le_div_iff₀ hδ]
  linarith

/-- **Two-sided mean-field scaling `χ ≍ (β_c - β)⁻¹` in `d ≥ 5`.** -/
theorem isingSusc_two_sided_dim_ge_five {d : ℕ} (hd : 5 ≤ d) {β₀ β c : ℝ}
    (hβ₀ : 0 < β₀) (hc : 0 < c)
    (hreg : IsingSuscRegular d β₀) (hSL : IsingSimonLebowitz d β₀) (hblow : IsingSuscBlowUp d)
    (hAG : IsingAizenmanGraham d β₀ c) (hβ : β ∈ Ico β₀ (Ising.betaC d)) :
    1 / ((2 * d : ℝ) * (Ising.betaC d - β)) ≤ isingSusc d β ∧
      isingSusc d β ≤ (1 + bubbleConstant d / β₀ ^ 2) / (c * (Ising.betaC d - β)) :=
  ⟨isingSusc_ge_of_simonLebowitz hreg hSL hblow hβ,
    isingSusc_le_of_aizenmanGraham_dim_ge_five hd hβ₀ hc hreg hAG hβ⟩

/-- **4D log-corrected upper bound.** Under regularity, Aizenman–Graham and the 4D infrared
bubble bound `B ≤ A + K log χ` on `[β₀, β_c(4))`, with `δ = β_c(4) - β`,
`χ(β) ≤ (2 / (c δ)) (1 + A + K log (2 K / (c δ)))`. -/
theorem ising4dSusc_le_log_of_aizenmanGraham {β₀ β c A K : ℝ}
    (hc : 0 < c) (hA : 0 ≤ A) (hK : 0 < K)
    (hreg : IsingSuscRegular 4 β₀) (hAG : IsingAizenmanGraham 4 β₀ c)
    (hbub : Ising4DBubbleLogBound β₀ A K) (hβ : β ∈ Ico β₀ (Ising.betaC 4)) :
    isingSusc 4 β ≤ 2 / (c * (Ising.betaC 4 - β)) *
      (1 + A + K * Real.log (2 * K / (c * (Ising.betaC 4 - β)))) :=
  i4l_le_of_phi_ge hc (sub_pos.mpr hβ.2) hK (hreg β hβ).1
    (isingSusc_phi_ge_of_aizenmanGraham hc hA hK.le hreg hAG hbub hβ)

/-- **4D two-sided log-corrected window.** With `δ = β_c(4) - β`,
`1 / (8 δ) ≤ χ(β) ≤ (2 / (c δ)) (1 + A + K log (2 K / (c δ)))`. -/
theorem ising4dSusc_two_sided_log {β₀ β c A K : ℝ}
    (hc : 0 < c) (hA : 0 ≤ A) (hK : 0 < K)
    (hreg : IsingSuscRegular 4 β₀) (hSL : IsingSimonLebowitz 4 β₀) (hblow : IsingSuscBlowUp 4)
    (hAG : IsingAizenmanGraham 4 β₀ c) (hbub : Ising4DBubbleLogBound β₀ A K)
    (hβ : β ∈ Ico β₀ (Ising.betaC 4)) :
    1 / (8 * (Ising.betaC 4 - β)) ≤ isingSusc 4 β ∧
      isingSusc 4 β ≤ 2 / (c * (Ising.betaC 4 - β)) *
        (1 + A + K * Real.log (2 * K / (c * (Ising.betaC 4 - β)))) := by
  refine ⟨?_, ising4dSusc_le_log_of_aizenmanGraham hc hA hK hreg hAG hbub hβ⟩
  have h := isingSusc_ge_of_simonLebowitz hreg hSL hblow hβ
  norm_num at h ⊢
  exact h

/-- **4D susceptibility exponent is exactly `1` up to logarithms:**
`log χ(β) / log (1 / (β_c(4) - β)) → 1` as `β ↑ β_c(4)`. -/
theorem ising4dSusc_log_ratio_tendsto_one {β₀ c A K : ℝ}
    (hβ₀ : β₀ < Ising.betaC 4) (hc : 0 < c) (hA : 0 ≤ A) (hK : 0 < K)
    (hreg : IsingSuscRegular 4 β₀) (hSL : IsingSimonLebowitz 4 β₀) (hblow : IsingSuscBlowUp 4)
    (hAG : IsingAizenmanGraham 4 β₀ c) (hbub : Ising4DBubbleLogBound β₀ A K) :
    Tendsto (fun β => Real.log (isingSusc 4 β) / Real.log (1 / (Ising.betaC 4 - β)))
      (𝓝[<] Ising.betaC 4) (𝓝 1) := by
  refine i4l_log_ratio_tendsto_one (C := 8) (a := 1 + A) (by norm_num) hc hK ?_
  filter_upwards [Ioo_mem_nhdsLT hβ₀] with β hβ
  exact ising4dSusc_two_sided_log hc hA hK hreg hSL hblow hAG hbub ⟨hβ.1.le, hβ.2⟩

end IsingScaling

end Triviality
end Ising
end StatMech
