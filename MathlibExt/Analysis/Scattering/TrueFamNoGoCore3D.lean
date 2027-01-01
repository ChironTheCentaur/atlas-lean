/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# Why no cap-chart family is geodesic for all launches (tensor rigidity 5d, step 6 control)

The chart-free half of the no-go of `FAMILY_PLAN.md` §0 (herglotz-d1/t3-scat-4f/5d/step6). A curve
family of a polar cap chart moves in the scattering frame `V₀ = x² ∂_x`, `V_i = x ∂_{y_i}`, which
vanishes at `x = 0`; an affinely parametrised geodesic of a flat metric is a straight line after the
polar map `Ψ`, and a strongly inward line reaches `x = 0` in finite time. The three lemmas here are
stated for an abstract frame, connection and map `Ψ`; `TrueFamNoGoWitness3D` applies them to the
witness chart.

* `pos_of_hasDerivAt_mul`: `u' = u·a` with `a` continuous keeps the sign of `u 0` (so `x ∘ γ > 0`
  for all times, since `(x ∘ γ)' = (x ∘ γ)² vel₀`).
* `hasDerivAt_frameVel`: if `∇_{V_i} V_j = Σ_k Γ k i j V_k` with `∇_V W = DW(V) + C(V, W)`, the
  frame geodesic ODE `vel' = -Γ(vel, vel)` gives `W' = -C(W, W)` for `W = Σ vel_i V_i(γ)`.
* `hasDerivAt_dPsi_vel`, `eq_line_of_deriv`: with the Christoffel law `DΨ C(a, b) = D²Ψ(a, b)` of a
  flat pullback, `Ψ ∘ γ` is a straight line on every open interval where the ODE holds.
* `no_frame_geodesic`: the exit argument. If the line leaves `‖Ψ w + c‖ > s₀` inside
  `‖Ψ w‖ < Rad`, a frame geodesic (ODE only while in the region) with `‖Ψ γ + c‖ > s₀` at all times
  cannot exist.

No mathematical novelty is claimed.
-/

@[expose] public section

open Set Filter Topology Real

noncomputable section

namespace MathlibExt.Analysis.Scattering.TrueFamNoGoCore3D


local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## L1: a solution of `u' = u · a` with `a` continuous keeps the sign of `u 0` -/

theorem pos_of_hasDerivAt_mul {u a : ℝ → ℝ} (ha : Continuous a)
    (hu : ∀ t, HasDerivAt u (u t * a t) t) (h0 : 0 < u 0) (t : ℝ) : 0 < u t := by
  set A : ℝ → ℝ := fun s => ∫ τ in (0 : ℝ)..s, a τ with hA
  have hAd : ∀ s, HasDerivAt A (a s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
      ha.aestronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  set h : ℝ → ℝ := fun s => u s * rexp (-A s) with hh
  have hhd : ∀ s, HasDerivAt h 0 s := fun s => by
    have := (hu s).mul ((hAd s).neg.exp)
    convert this using 1
    ring
  have hconst := is_const_of_deriv_eq_zero (fun s => (hhd s).differentiableAt)
    (fun s => (hhd s).deriv) t 0
  have hA0 : A 0 = 0 := by simp [hA]
  have h0' : h 0 = u 0 := by simp [hh, hA0]
  have : 0 < h t := by rw [hconst, h0']; exact h0
  have he := exp_pos (-A t)
  by_contra hn
  have : h t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) he.le
  linarith

/-! ## L2a: the frame geodesic ODE is the coordinate geodesic equation

If `∇_{V_i} V_j = Σ_k Γ k i j V_k` with `∇_V W = DW(V) + C(V, W)`, then along a curve with
`γ' = W := Σ vel_i V_i(γ)` and `vel'_k = -Σ Γ k i j vel_i vel_j`, `W' = -C(W, W)`. -/

theorem hasDerivAt_frameVel {V : E3 → Fin 3 → E3}
    (hV : ∀ i, Differentiable ℝ fun w => V w i)
    {Γ : E3 → Fin 3 → Fin 3 → Fin 3 → ℝ} {C : E3 → E3 →L[ℝ] E3 →L[ℝ] E3}
    (hcov : ∀ w i j, fderiv ℝ (fun w => V w j) w (V w i) + C w (V w i) (V w j) =
      ∑ k, Γ w k i j • V w k)
    {γ vel : ℝ → E3} {t : ℝ}
    (hγ : HasDerivAt γ (∑ i, vel t i • V (γ t) i) t)
    (hvel : HasDerivAt vel
      (WithLp.toLp 2 fun k => -∑ i, ∑ j, Γ (γ t) k i j * vel t i * vel t j) t) :
    HasDerivAt (fun s => ∑ i, vel s i • V (γ s) i)
      (-C (γ t) (∑ i, vel t i • V (γ t) i) (∑ i, vel t i • V (γ t) i)) t := by
  set W := ∑ i, vel t i • V (γ t) i with hW
  have hvi : ∀ i, HasDerivAt (fun s => vel s i)
      (-∑ a, ∑ b, Γ (γ t) i a b * vel t a * vel t b) t := fun i => by
    have := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hvel
    simpa [Function.comp_def] using this
  have hVi : ∀ i, HasDerivAt (fun s => V (γ s) i) (fderiv ℝ (fun w => V w i) (γ t) W) t :=
    fun i => ((hV i) (γ t)).hasFDerivAt.comp_hasDerivAt t hγ
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hvi i).smul (hVi i))
  convert hsum using 1
  have hD : ∀ i, fderiv ℝ (fun w => V w i) (γ t) W =
      ∑ j, vel t j •
        (∑ k, Γ (γ t) k j i • V (γ t) k - C (γ t) (V (γ t) j) (V (γ t) i)) := by
    intro i
    rw [hW, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← hcov (γ t) j i, add_sub_cancel_right]
  simp only [hD]
  rw [hW]
  simp only [Fin.sum_univ_three, map_add, map_smul, add_apply,
    smul_apply, smul_sub, smul_add, neg_add]
  module

/-! ## L2b: a coordinate geodesic of a flat pullback is straight after `Ψ`

If `DΨ (C(a, b)) = D²Ψ(a, b)` (the Christoffel law for `Ψ^* G`, `G` constant), then along
`γ' = W`, `W' = -C(W, W)`, the velocity `DΨ(γ) W` of `Ψ ∘ γ` is constant. -/

theorem hasDerivAt_dPsi_vel {Ψ : E3 → E3} (hΨ : ContDiff ℝ 2 Ψ)
    {C : E3 → E3 →L[ℝ] E3 →L[ℝ] E3}
    (hlaw : ∀ w a b, fderiv ℝ Ψ w (C w a b) = fderiv ℝ (fderiv ℝ Ψ) w a b)
    {γ W : ℝ → E3} {t : ℝ} (hγ : HasDerivAt γ (W t) t)
    (hW : HasDerivAt W (-C (γ t) (W t) (W t)) t) :
    HasDerivAt (fun s => fderiv ℝ Ψ (γ s) (W s)) 0 t := by
  have hD1 : ContDiff ℝ 1 (fderiv ℝ Ψ) := hΨ.fderiv_right (m := 1) (by norm_num)
  have hD : HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) (γ t)) (γ t) :=
    (hD1.differentiable one_ne_zero (γ t)).hasFDerivAt
  have h := (hD.comp_hasDerivAt t hγ).clm_apply hW
  refine h.congr_deriv ?_
  change _ + fderiv ℝ Ψ (γ t) _ = (0 : E3)
  rw [map_neg, hlaw, add_neg_cancel]

/-! ## L2c: zero second derivative on an open interval gives a straight line -/

theorem eq_line_of_deriv {P P' : ℝ → E3} {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    (h0 : (0 : ℝ) ∈ I) (hP : ∀ s ∈ I, HasDerivAt P (P' s) s)
    (hP' : ∀ s ∈ I, HasDerivAt P' 0 s) : ∀ s ∈ I, P s = P 0 + s • P' 0 := by
  have hc : ∀ s ∈ I, P' s = P' 0 := fun s hs =>
    hI.is_const_of_deriv_eq_zero hIc
      (fun x hx => (hP' x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hP' x hx).deriv) hs h0
  set Q : ℝ → E3 := fun s => P s - s • P' 0 with hQ
  have hQd : ∀ s ∈ I, HasDerivAt Q 0 s := fun s hs => by
    have := (hP s hs).sub ((hasDerivAt_id s).smul_const (P' 0))
    convert this using 1
    · funext x; simp [hQ]
    · rw [hc s hs, one_smul, sub_self]
  have hQc : ∀ s ∈ I, Q s = Q 0 := fun s hs =>
    hI.is_const_of_deriv_eq_zero hIc
      (fun x hx => (hQd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hQd x hx).deriv) hs h0
  intro s hs
  have := hQc s hs
  simp only [hQ, zero_smul, sub_zero] at this
  rw [← this]; abel

/-! ## L3: the exit argument

A frame geodesic that stays in the region `R = {s₀ < ‖Ψ w + c‖, ‖Ψ w‖ < Rad}` while it is there is
straight after `Ψ`. If the straight line from `Ψ (γ 0)` stays in `‖·‖ < Rad` on `[0, T]` and meets
`‖· + c‖ ≤ s₀` at `T`, the curve must reach `‖Ψ γ + c‖ = s₀` (that is, `x = 0`) at some time in
`(0, T]`, contradicting `hpos`. -/

theorem no_frame_geodesic {Ψ : E3 → E3} (hΨ : ContDiff ℝ 2 Ψ)
    {C : E3 → E3 →L[ℝ] E3 →L[ℝ] E3}
    (hlaw : ∀ w a b, fderiv ℝ Ψ w (C w a b) = fderiv ℝ (fderiv ℝ Ψ) w a b)
    {V : E3 → Fin 3 → E3} (hV : ∀ i, Differentiable ℝ fun w => V w i)
    {Γ : E3 → Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hcov : ∀ w i j, fderiv ℝ (fun w => V w j) w (V w i) + C w (V w i) (V w j) =
      ∑ k, Γ w k i j • V w k)
    {R : Set E3} (hR : IsOpen R) {c : E3} {s₀ Rad : ℝ}
    (hRmem : ∀ w, w ∈ R ↔ s₀ < ‖Ψ w + c‖ ∧ ‖Ψ w‖ < Rad)
    {γ vel : ℝ → E3} (hγ : ∀ t, HasDerivAt γ (∑ i, vel t i • V (γ t) i) t)
    (hode : ∀ t, γ t ∈ R → HasDerivAt vel
      (WithLp.toLp 2 fun k => -∑ i, ∑ j, Γ (γ t) k i j * vel t i * vel t j) t)
    (hpos : ∀ t, s₀ < ‖Ψ (γ t) + c‖) (h0 : γ 0 ∈ R) {T : ℝ} (hT : 0 < T)
    (hline : ∀ τ ∈ Icc 0 T,
      ‖Ψ (γ 0) + τ • fderiv ℝ Ψ (γ 0) (∑ i, vel 0 i • V (γ 0) i)‖ < Rad)
    (hhit : ‖Ψ (γ 0) + T • fderiv ℝ Ψ (γ 0) (∑ i, vel 0 i • V (γ 0) i) + c‖ ≤ s₀) : False := by
  set W : ℝ → E3 := fun s => ∑ i, vel s i • V (γ s) i with hWdef
  set L : ℝ → E3 := fun τ => Ψ (γ 0) + τ • fderiv ℝ Ψ (γ 0) (W 0) with hL
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have hΨd : Differentiable ℝ Ψ := hΨ.differentiable (by norm_num)
  have hU : IsOpen (γ ⁻¹' R) := hR.preimage hγc
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU 0 h0
  have key : ∀ τ₀ ∈ Ioc 0 T, (∀ τ ∈ Ico 0 τ₀, γ τ ∈ R) → Ψ (γ τ₀) = L τ₀ := by
    intro τ₀ hτ₀ hin
    set I : Set ℝ := Ioo (-ε) τ₀ with hI
    have hIU : ∀ s ∈ I, γ s ∈ R := by
      intro s hs
      by_cases hs0 : s < 0
      · refine hεU ?_
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hs0]
        linarith [hs.1]
      · exact hin s ⟨not_lt.1 hs0, hs.2⟩
    have hline' := eq_line_of_deriv (P := fun s => Ψ (γ s))
      (P' := fun s => fderiv ℝ Ψ (γ s) (W s)) isOpen_Ioo isPreconnected_Ioo
      ⟨by linarith, hτ₀.1⟩
      (fun s _ => (hΨd (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s))
      (fun s hs => hasDerivAt_dPsi_vel hΨ hlaw (hγ s)
        (hasDerivAt_frameVel hV hcov (hγ s) (hode s (hIU s hs))))
    have hev : (fun s => Ψ (γ s)) =ᶠ[𝓝[<] τ₀] L := by
      filter_upwards [Ioo_mem_nhdsLT (show -ε < τ₀ by linarith [hτ₀.1])] with s hs
      exact hline' s hs
    have h1 : Tendsto (fun s => Ψ (γ s)) (𝓝[<] τ₀) (𝓝 (Ψ (γ τ₀))) :=
      ((hΨd.continuous.comp hγc).tendsto τ₀).mono_left nhdsWithin_le_nhds
    have hLc : Continuous L := by
      simp only [hL]; fun_prop
    have h2 : Tendsto L (𝓝[<] τ₀) (𝓝 (L τ₀)) := (hLc.tendsto τ₀).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (h1.congr' hev) h2
  by_cases hA : ∃ τ ∈ Icc 0 T, γ τ ∉ R
  · set A : Set ℝ := Icc 0 T ∩ γ ⁻¹' Rᶜ with hAdef
    have hAc : IsClosed A := isClosed_Icc.inter (hR.isClosed_compl.preimage hγc)
    have hAne : A.Nonempty := by
      obtain ⟨τ, hτ, hτR⟩ := hA; exact ⟨τ, hτ, hτR⟩
    have hAb : BddBelow A := ⟨0, fun τ hτ => hτ.1.1⟩
    set τ₀ := sInf A with hτ₀
    have hmem : τ₀ ∈ A := hAc.csInf_mem hAne hAb
    have hτ₀pos : 0 < τ₀ := by
      rcases hmem.1.1.lt_or_eq with h | h
      · exact h
      · exfalso; exact hmem.2 (by rw [← h]; exact h0)
    have hin : ∀ τ ∈ Ico 0 τ₀, γ τ ∈ R := by
      intro τ hτ
      by_contra hn
      have : τ₀ ≤ τ := csInf_le hAb ⟨⟨hτ.1, hτ.2.le.trans hmem.1.2⟩, hn⟩
      linarith [hτ.2]
    have hk := key τ₀ ⟨hτ₀pos, hmem.1.2⟩ hin
    apply hmem.2
    have hp := hpos τ₀
    rw [hk] at hp
    rw [hRmem, hk]
    exact ⟨hp, hline τ₀ hmem.1⟩
  · push Not at hA
    have hk := key T ⟨hT, le_rfl⟩ fun τ hτ => hA τ ⟨hτ.1, hτ.2.le⟩
    have := hpos T
    rw [hk] at this
    exact absurd hhit (not_le.2 this)

end MathlibExt.Analysis.Scattering.TrueFamNoGoCore3D
