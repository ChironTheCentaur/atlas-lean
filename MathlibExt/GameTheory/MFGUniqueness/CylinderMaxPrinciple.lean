/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.GameTheory.MFGUniqueness.MaxPrinciple

/-!
# A forward minimum principle on a bounded cylinder, with boundary data in the liminf sense

Rung V3d (b). Let `Ω ⊆ ℝᵈ` be open and bounded and `D = Ω × (0, t₁]`. If `w` is continuous on `D`,
differentiable in space with differentiable first partials and differentiable in time at every
point of `D` (separately: no joint `C^{2,1}` is assumed), is a pointwise supersolution of the
heat equation, `Δw ≤ ∂ₜw` on `D`, and `liminf w ≥ 0` at every point of the parabolic boundary
`(closure Ω × [0, t₁]) \ D` (approach from inside `D`), then `w ≥ 0` on `D`.

The boundary data are only asked as `liminf` from inside: `w` need not be defined continuously up to
the boundary. This is the form needed to compare a subsolution with the sum of hyperplane
potentials, whose boundary values are known only from below (`hypPot_face_lower`).

## Main results

* `deriv2_nonneg_of_isLocalMin`, `pderiv_pderiv_nonneg_of_isLocalMin`: local second-derivative
  tests needing differentiability only near the point.
* `deriv_nonpos_of_left_min`: a left-sided minimum in time forces `∂ₜ ≤ 0`.
* `nonneg_of_forward_super`: the minimum principle.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.3.3, Theorem 8 (weak maximum principle
  on a bounded cylinder), with the usual `w + δt` perturbation.
-/

@[expose] public section

open Set Filter Topology
open MathlibExt.Probability.FokkerPlanck

namespace MathlibExt.GameTheory.MFGUniqueness

/-- One-dimensional second-derivative test, local form: at a local minimum, `g'' ≥ 0`. -/
theorem deriv2_nonneg_of_isLocalMin {g g' : ℝ → ℝ} {c x : ℝ}
    (hg : ∀ᶠ s in 𝓝 x, HasDerivAt g (g' s) s) (hg' : HasDerivAt g' c x)
    (hmin : IsLocalMin g x) : 0 ≤ c := by
  by_contra hc
  push Not at hc
  have h0 : g' x = 0 := hmin.hasDerivAt_eq_zero hg.self_of_nhds
  have hslope := hg'.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (g' (x + t) - g' x) < 0 :=
    hslope.eventually (gt_mem_nhds hc)
  have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), g' (x + t) < 0 := by
    filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
    rw [h0, sub_zero, smul_eq_mul] at ht
    have htp : (0 : ℝ) < t := htpos
    have : g' (x + t) = t * (t⁻¹ * g' (x + t)) := by field_simp
    rw [this]
    exact mul_neg_of_pos_of_neg htp ht
  obtain ⟨δ, hδpos, hδ⟩ : ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, g' (x + t) < 0 := by
    rcases Metric.mem_nhdsWithin_iff.mp hneg with ⟨ε, hε, hsub⟩
    refine ⟨ε, hε, fun t ht => hsub ⟨?_, ht.1⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2
  rcases Metric.eventually_nhds_iff.mp hg with ⟨ε, hε, hder⟩
  rcases Metric.eventually_nhds_iff.mp hmin with ⟨η, hη, hloc⟩
  set t := min δ (min ε η) / 2 with ht
  have hm0 : 0 < min δ (min ε η) := lt_min hδpos (lt_min hε hη)
  have ht0 : 0 < t := by positivity
  have htδ : t < δ := by
    have := min_le_left δ (min ε η); linarith
  have htε : t < ε := by
    have := (min_le_right δ (min ε η)).trans (min_le_left ε η); linarith
  have htη : t < η := by
    have := (min_le_right δ (min ε η)).trans (min_le_right ε η); linarith
  have hnear : ∀ s ∈ Icc x (x + t), dist s x < ε := by
    intro s hs
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
    linarith [hs.2]
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : x < x + t)
    (fun s hs => (hder (hnear s hs)).continuousAt.continuousWithinAt)
    (fun s hs => hder (hnear s (Ioo_subset_Icc_self hs)))
  have hξneg : g' ξ < 0 := by
    have := hδ (ξ - x) ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    simpa using this
  have hle : g x ≤ g (x + t) := hloc (by
    rw [Real.dist_eq, show x + t - x = t by ring, abs_of_pos ht0]; exact htη)
  rw [hξeq] at hξneg
  have : g (x + t) - g x < 0 := by
    have hden : 0 < x + t - x := by linarith
    exact (div_neg_iff.mp hξneg).elim (fun h => absurd h.2 (not_lt.mpr hden.le))
      (fun h => h.1)
  linarith

/-- Second-derivative test for a pure second partial at a local minimum, assuming only that `f` is
differentiable near the point and `∂ᵢ f` is differentiable at it. -/
theorem pderiv_pderiv_nonneg_of_isLocalMin {d : ℕ} {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (i : Fin d) (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hf2 : DifferentiableAt ℝ (pderiv i f) x) (hmin : IsLocalMin f x) :
    0 ≤ pderiv i (pderiv i f) x := by
  set e : Fin d → ℝ := Pi.single i 1
  have hline : ∀ s : ℝ, HasDerivAt (fun r : ℝ => x + r • e) e s := by
    intro s
    simpa using ((hasDerivAt_id s).smul_const e).const_add x
  have hlc : Continuous (fun r : ℝ => x + r • e) := by fun_prop
  have hlt : Tendsto (fun r : ℝ => x + r • e) (𝓝 0) (𝓝 x) := by
    simpa using hlc.tendsto (0 : ℝ)
  refine deriv2_nonneg_of_isLocalMin (g := fun s => f (x + s • e))
    (g' := fun s => pderiv i f (x + s • e)) (x := 0) ?_ ?_ ?_
  · filter_upwards [hlt.eventually hf] with s hs
    exact hs.hasFDerivAt.comp_hasDerivAt s (hline s)
  · have hf2' : DifferentiableAt ℝ (pderiv i f) (x + (0 : ℝ) • e) := by simpa using hf2
    have := hf2'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hline 0)
    convert this using 1
    · rfl
    · simp only [zero_smul, add_zero]; rfl
  · show IsLocalMin (f ∘ fun r : ℝ => x + r • e) 0
    exact IsLocalMin.comp_continuous (g := fun r : ℝ => x + r • e) (by simpa using hmin)
      hlc.continuousAt

/-- A left-sided minimum forces a nonpositive derivative. -/
theorem deriv_nonpos_of_left_min {h : ℝ → ℝ} {c t η : ℝ} (hd : HasDerivAt h c t) (hη : 0 < η)
    (hle : ∀ s ∈ Ioo (0 : ℝ) η, h t ≤ h (t - s)) : c ≤ 0 := by
  have hslope := hd.tendsto_slope_zero_left
  refine le_of_tendsto hslope ?_
  have hmem : Ioo (-η) (0 : ℝ) ∈ 𝓝[<] (0 : ℝ) := Ioo_mem_nhdsLT (by linarith)
  filter_upwards [hmem] with s hs
  rw [smul_eq_mul]
  have h1 := hle (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [sub_neg_eq_add] at h1
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hs.2.le) (by linarith)

variable {d : ℕ}

/-- **Forward minimum principle on a bounded cylinder, boundary data as `liminf`.**
`Ω` open and bounded, `D = Ω × (0, t₁]`. If `w` is continuous on `D`, differentiable in space with
differentiable first partials and differentiable in time at each point of `D`, satisfies
`Δw ≤ ∂ₜw` on `D`, and for every point `p` of the parabolic boundary `(closure Ω × [0, t₁]) \ D`
and every `ε > 0`, `w ≥ -ε` on `D` near `p`, then `w ≥ 0` on `D`. -/
theorem nonneg_of_forward_super {Ω : Set (Fin d → ℝ)} {w : (Fin d → ℝ) → ℝ → ℝ} {t₁ : ℝ}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hcont : ContinuousOn (fun q : (Fin d → ℝ) × ℝ => w q.1 q.2) (Ω ×ˢ Ioc 0 t₁))
    (hx1 : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 t₁, DifferentiableAt ℝ (fun y => w y t) x)
    (hx2 : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 t₁, ∀ k, DifferentiableAt ℝ (pderiv k fun y => w y t) x)
    (ht : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 t₁, DifferentiableAt ℝ (w x) t)
    (hsuper : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 t₁, divergence (grad fun y => w y t) x ≤ deriv (w x) t)
    (hbdry : ∀ p ∈ closure Ω ×ˢ Icc 0 t₁, p ∉ Ω ×ˢ Ioc 0 t₁ → ∀ ε > 0,
      ∀ᶠ q in 𝓝 p, q ∈ Ω ×ˢ Ioc 0 t₁ → -ε ≤ w q.1 q.2) :
    ∀ x ∈ Ω, ∀ t ∈ Ioc 0 t₁, 0 ≤ w x t := by
  intro x0 hx0 t0 ht0
  by_contra hneg
  push Not at hneg
  set D := Ω ×ˢ Ioc (0 : ℝ) t₁ with hD
  set C := closure Ω ×ˢ Icc (0 : ℝ) t₁ with hC
  have ht1 : 0 < t₁ := ht0.1.trans_le ht0.2
  set a := -w x0 t0 with ha
  have ha0 : 0 < a := by linarith
  set δ := a / (2 * t₁) with hδ
  have hδ0 : 0 < δ := by positivity
  set v : (Fin d → ℝ) × ℝ → ℝ := fun q => w q.1 q.2 + δ * q.2 with hv
  set c := v (x0, t0) with hc
  have hδt1 : δ * t₁ = a / 2 := by rw [hδ]; field_simp
  have hcle : c ≤ -a / 2 := by
    have : δ * t0 ≤ δ * t₁ := mul_le_mul_of_nonneg_left ht0.2 hδ0.le
    simp only [hc, hv]
    linarith
  have hDC : D ⊆ C := prod_mono subset_closure Ioc_subset_Icc_self
  -- open neighbourhoods of boundary points on which `v > c`
  have hU : ∀ p ∈ C \ D, ∃ U : Set ((Fin d → ℝ) × ℝ), IsOpen U ∧ p ∈ U ∧ ∀ q ∈ U ∩ D, c < v q := by
    intro p hp
    have hev := hbdry p hp.1 hp.2 (a / 4) (by positivity)
    rcases mem_nhds_iff.mp hev with ⟨U, hUsub, hUo, hpU⟩
    refine ⟨U, hUo, hpU, fun q hq => ?_⟩
    have h1 : -(a / 4) ≤ w q.1 q.2 := hUsub hq.1 hq.2
    have h2 : 0 ≤ δ * q.2 := mul_nonneg hδ0.le hq.2.2.1.le
    simp only [hv]
    linarith
  choose! U hUo hpU hUv using hU
  set W := ⋃ p ∈ C \ D, U p with hW
  have hWo : IsOpen W := isOpen_biUnion fun p hp => hUo p hp
  set K := C \ W with hK
  have hKc : IsCompact K :=
    (hΩb.isCompact_closure.prod isCompact_Icc).diff hWo
  have hKD : K ⊆ D := by
    intro q hq
    by_contra hqD
    exact hq.2 (mem_biUnion (x := q) ⟨hq.1, hqD⟩ (hpU q ⟨hq.1, hqD⟩))
  have hq0D : (x0, t0) ∈ D := ⟨hx0, ht0⟩
  have hq0K : (x0, t0) ∈ K := by
    refine ⟨hDC hq0D, fun hW' => ?_⟩
    rcases mem_iUnion₂.mp hW' with ⟨p, hp, hq⟩
    exact lt_irrefl c (hUv p hp _ ⟨hq, hq0D⟩)
  have hvD : ContinuousOn v D :=
    hcont.add (continuousOn_const.mul continuous_snd.continuousOn)
  obtain ⟨qs, hqsK, hmin⟩ := hKc.exists_isMinOn ⟨_, hq0K⟩ (hvD.mono hKD)
  have hglob : ∀ q ∈ D, v qs ≤ v q := by
    intro q hq
    by_cases hqK : q ∈ K
    · exact hmin hqK
    · have hqW : q ∈ W := by
        by_contra hqW
        exact hqK ⟨hDC hq, hqW⟩
      rcases mem_iUnion₂.mp hqW with ⟨p, hp, hqU⟩
      have h1 := hUv p hp q ⟨hqU, hq⟩
      have h2 : v qs ≤ c := hmin hq0K
      linarith
  obtain ⟨hxs, hts⟩ := hKD hqsK
  -- space: a local minimum of `w(·, tₛ)` at `xₛ`
  have hlocmin : IsLocalMin (fun y => w y qs.2) qs.1 := by
    filter_upwards [hΩo.mem_nhds hxs] with y hy
    have := hglob (y, qs.2) ⟨hy, hts⟩
    simp only [hv] at this
    linarith
  have hlap : 0 ≤ divergence (grad fun y => w y qs.2) qs.1 := by
    simp only [divergence, grad]
    refine Finset.sum_nonneg fun k _ => ?_
    exact pderiv_pderiv_nonneg_of_isLocalMin k
      (by filter_upwards [hΩo.mem_nhds hxs] with y hy using hx1 y hy qs.2 hts)
      (hx2 qs.1 hxs qs.2 hts k) hlocmin
  -- time: a left minimum of `w(xₛ, ·) + δ ·` at `tₛ`
  have hder : HasDerivAt (fun s => w qs.1 s + δ * s) (deriv (w qs.1) qs.2 + δ) qs.2 := by
    have h2 : HasDerivAt (fun s => δ * s) δ qs.2 := by
      simpa using (hasDerivAt_id qs.2).const_mul δ
    exact (ht qs.1 hxs qs.2 hts).hasDerivAt.fun_add h2
  have htime : deriv (w qs.1) qs.2 + δ ≤ 0 := by
    refine deriv_nonpos_of_left_min hder hts.1 fun s hs => ?_
    have hmem : (qs.1, qs.2 - s) ∈ D :=
      ⟨hxs, by linarith [hs.2], by linarith [hs.1, hts.2]⟩
    have := hglob _ hmem
    simp only [hv] at this
    exact this
  have := hsuper qs.1 hxs qs.2 hts
  linarith

end MathlibExt.GameTheory.MFGUniqueness
