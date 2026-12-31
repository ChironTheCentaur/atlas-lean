/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# Unique continuation for the coordinate Killing equation (rung 5e-core)

A covector field `w` (ℝ-linear and ℂ-valued, so that complex frame components are covered) on
an open set `U` of a real normed space solves the *coordinate Killing
equation* with Christoffel coefficients `Γ` when, in holonomic coordinates,
`∂ᵢ wⱼ + ∂ⱼ wᵢ = 2 Γˡᵢⱼ wₗ`. Coordinate-free on `E`: `Dw(x) u v + Dw(x) v u = 2 w(x) (Γ(x) u v)`.

Main results:
* `KillingOn.hessian_eq` : differentiating the equation once gives
  `2 ∂ₖ∂ᵢ wⱼ = Qₖᵢⱼ + Qᵢₖⱼ − Qⱼₖᵢ` with `Qₖᵢⱼ = 2 ∂ₖ(Γˡᵢⱼ wₗ)`, so the second derivative of `w` is
  a linear expression in the 1-jet `(w, Dw)`. No curvature identity and no symmetry of `Γ` is used.
* `KillingOn.norm_hessian_le` : the resulting bound `‖D²w‖ ≤ 3 (‖Dw‖ ‖Γ‖ + ‖w‖ ‖DΓ‖)`.
* `KillingOn.uniqueContinuation` : **unique continuation**. If `U` is open and
  preconnected, `w` is `C²` and `Γ` is `C¹` on `U`, `w` solves the Killing equation on `U` and
  vanishes on a nonempty open subset of `U`, then `w = 0` on `U`. Proof: the 1-jet satisfies
  `‖DJ‖ ≤ K ‖J‖` locally, Grönwall along segments in a ball, and a clopen argument.
* `KillingOn.eq_zero_of_smul` : the same for `v` when `φ • v` solves the equation and `φ ≠ 0`
  (in the application `φ = e^{F/x}`).
* Control `killing_uc_needs_connected`: on the disconnected open set
  `(0,1) ∪ (2,3) ⊆ ℝ` with `Γ = 0` there is a smooth solution that vanishes on `(0,1)` and not on
  `(2,3)`, so preconnectedness cannot be dropped.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016));
the unique continuation of Killing fields from their 1-jet is classical.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric

-- the norm on three-fold nested continuous linear maps needs one more pending level
set_option maxSynthPendingDepth 3

namespace MathlibExt.Analysis.Scattering.KillingUniqueContinuation3D

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coordinate Killing equation `∂ᵢ wⱼ + ∂ⱼ wᵢ = 2 Γˡᵢⱼ wₗ` on `U`. -/
def KillingOn (Γ : E → E →L[ℝ] E →L[ℝ] E) (w : E → E →L[ℝ] ℂ) (U : Set E) : Prop :=
  ∀ x ∈ U, ∀ u v : E, fderiv ℝ w x u v + fderiv ℝ w x v u = 2 * w x (Γ x u v)

/-- The 1-jet `(w, Dw)` of a covector field. -/
def jet (w : E → E →L[ℝ] ℂ) (x : E) : (E →L[ℝ] ℂ) × (E →L[ℝ] E →L[ℝ] ℂ) :=
  (w x, fderiv ℝ w x)

/-- The differentiated equation: `∂ₖ` of the Killing equation, in the direction `k`. -/
theorem KillingOn.deriv_eq {Γ : E → E →L[ℝ] E →L[ℝ] E} {w : E → E →L[ℝ] ℂ} {U : Set E}
    (hU : IsOpen U) (hK : KillingOn Γ w U) {x : E} (hx : x ∈ U)
    (hw : ContDiffAt ℝ 2 w x) (hΓ : DifferentiableAt ℝ Γ x) (k u v : E) :
    fderiv ℝ (fderiv ℝ w) x k u v + fderiv ℝ (fderiv ℝ w) x k v u =
      2 * (fderiv ℝ w x k (Γ x u v) + w x (fderiv ℝ Γ x k u v)) := by
  have hw1 : DifferentiableAt ℝ w x := hw.differentiableAt (by norm_num)
  have hw2 : DifferentiableAt ℝ (fderiv ℝ w) x :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hT := hw2.hasFDerivAt
  have h1 := (hT.clm_apply (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const v x)
  have h2 := (hT.clm_apply (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const u x)
  have h3 := hw1.hasFDerivAt.clm_apply
    ((hΓ.hasFDerivAt.clm_apply (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const v x))
  have hsum := (h1.add h2).sub (h3.const_mul 2)
  have hzero : (fun y => fderiv ℝ w y u v + fderiv ℝ w y v u - 2 * w y (Γ y u v)) =ᶠ[𝓝 x]
      fun _ => (0 : ℂ) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    simp only [hK y hy u v, sub_self]
  have hc : HasFDerivAt (fun y => fderiv ℝ w y u v + fderiv ℝ w y v u - 2 * w y (Γ y u v))
      (0 : E →L[ℝ] ℂ) x := (hasFDerivAt_const (0 : ℂ) x).congr_of_eventuallyEq hzero
  have := congrArg (fun L => L k) (hsum.unique hc)
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add, smul_eq_mul] at this
  linear_combination this

/-- **The second derivative is determined by the 1-jet.** -/
theorem KillingOn.hessian_eq {Γ : E → E →L[ℝ] E →L[ℝ] E} {w : E → E →L[ℝ] ℂ} {U : Set E}
    (hU : IsOpen U) (hK : KillingOn Γ w U) {x : E} (hx : x ∈ U)
    (hw : ContDiffAt ℝ 2 w x) (hΓ : DifferentiableAt ℝ Γ x) (k i j : E) :
    2 * fderiv ℝ (fderiv ℝ w) x k i j =
      2 * (fderiv ℝ w x k (Γ x i j) + w x (fderiv ℝ Γ x k i j)) +
      2 * (fderiv ℝ w x i (Γ x k j) + w x (fderiv ℝ Γ x i k j)) -
      2 * (fderiv ℝ w x j (Γ x k i) + w x (fderiv ℝ Γ x j k i)) := by
  have hS := hw.isSymmSndFDerivAt (by simp)
  have e1 := hK.deriv_eq hU hx hw hΓ k i j
  have e2 := hK.deriv_eq hU hx hw hΓ i k j
  have e3 := hK.deriv_eq hU hx hw hΓ j k i
  have s1 : fderiv ℝ (fderiv ℝ w) x i k j = fderiv ℝ (fderiv ℝ w) x k i j := by rw [hS i k]
  have s2 : fderiv ℝ (fderiv ℝ w) x i j k = fderiv ℝ (fderiv ℝ w) x j i k := by rw [hS i j]
  have s3 : fderiv ℝ (fderiv ℝ w) x k j i = fderiv ℝ (fderiv ℝ w) x j k i := by rw [hS k j]
  rw [s1, s2] at e2
  rw [← s3] at e3
  linear_combination e1 + e2 - e3

/-- Norm form of `hessian_eq`. -/
theorem KillingOn.norm_hessian_le {Γ : E → E →L[ℝ] E →L[ℝ] E} {w : E → E →L[ℝ] ℂ} {U : Set E}
    (hU : IsOpen U) (hK : KillingOn Γ w U) {x : E} (hx : x ∈ U)
    (hw : ContDiffAt ℝ 2 w x) (hΓ : DifferentiableAt ℝ Γ x) :
    ‖fderiv ℝ (fderiv ℝ w) x‖ ≤
      3 * (‖fderiv ℝ w x‖ * ‖Γ x‖ + ‖w x‖ * ‖fderiv ℝ Γ x‖) := by
  set M := 3 * (‖fderiv ℝ w x‖ * ‖Γ x‖ + ‖w x‖ * ‖fderiv ℝ Γ x‖)
  have hM : 0 ≤ M := by positivity
  have hQ : ∀ a b c : E, ‖fderiv ℝ w x a (Γ x b c) + w x (fderiv ℝ Γ x a b c)‖ ≤
      (‖fderiv ℝ w x‖ * ‖Γ x‖ + ‖w x‖ * ‖fderiv ℝ Γ x‖) * (‖a‖ * ‖b‖ * ‖c‖) := by
    intro a b c
    have t1 : ‖fderiv ℝ w x a (Γ x b c)‖ ≤ ‖fderiv ℝ w x‖ * ‖a‖ * (‖Γ x‖ * ‖b‖ * ‖c‖) :=
      ((fderiv ℝ w x).le_opNorm₂ a _).trans
        (mul_le_mul_of_nonneg_left ((Γ x).le_opNorm₂ b c) (by positivity))
    have t2 : ‖w x (fderiv ℝ Γ x a b c)‖ ≤ ‖w x‖ * (‖fderiv ℝ Γ x‖ * ‖a‖ * ‖b‖ * ‖c‖) := by
      refine ((w x).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      calc ‖fderiv ℝ Γ x a b c‖ ≤ ‖fderiv ℝ Γ x a‖ * ‖b‖ * ‖c‖ := (fderiv ℝ Γ x a).le_opNorm₂ b c
        _ ≤ ‖fderiv ℝ Γ x‖ * ‖a‖ * ‖b‖ * ‖c‖ := by
          gcongr; exact (fderiv ℝ Γ x).le_opNorm a
    calc _ ≤ ‖fderiv ℝ w x a (Γ x b c)‖ + ‖w x (fderiv ℝ Γ x a b c)‖ := norm_add_le _ _
      _ ≤ _ := by nlinarith [t1, t2]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun k => ?_
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun i => ?_
  intro j
  have h := hK.hessian_eq hU hx hw hΓ k i j
  have q1 := hQ k i j
  have q2 := hQ i k j
  have q3 := hQ j k i
  have hT : fderiv ℝ (fderiv ℝ w) x k i j =
      (fderiv ℝ w x k (Γ x i j) + w x (fderiv ℝ Γ x k i j)) +
      (fderiv ℝ w x i (Γ x k j) + w x (fderiv ℝ Γ x i k j)) -
      (fderiv ℝ w x j (Γ x k i) + w x (fderiv ℝ Γ x j k i)) := by linear_combination h / 2
  rw [hT]
  have e : ‖k‖ * ‖i‖ * ‖j‖ = ‖i‖ * ‖k‖ * ‖j‖ := by ring
  have e' : ‖k‖ * ‖i‖ * ‖j‖ = ‖j‖ * ‖k‖ * ‖i‖ := by ring
  rw [← e] at q2; rw [← e'] at q3
  calc _ ≤ ‖fderiv ℝ w x k (Γ x i j) + w x (fderiv ℝ Γ x k i j)‖ +
        ‖fderiv ℝ w x i (Γ x k j) + w x (fderiv ℝ Γ x i k j)‖ +
        ‖fderiv ℝ w x j (Γ x k i) + w x (fderiv ℝ Γ x j k i)‖ := by
        refine (norm_sub_le _ _).trans ?_; gcongr; exact norm_add_le _ _
    _ ≤ M * ‖k‖ * ‖i‖ * ‖j‖ := by
        simp only [M]; nlinarith [q1, q2, q3]

/-- The 1-jet has derivative `(Dw, D²w)`. -/
theorem hasFDerivAt_jet {w : E → E →L[ℝ] ℂ} {x : E} (hw : ContDiffAt ℝ 2 w x) :
    HasFDerivAt (jet w) ((fderiv ℝ w x).prod (fderiv ℝ (fderiv ℝ w) x)) x :=
  (hw.differentiableAt (by norm_num)).hasFDerivAt.prodMk
    ((hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt

/-- **Linear jet bound** `‖DJ‖ ≤ (1 + 3(‖Γ‖ + ‖DΓ‖)) ‖J‖`. -/
theorem KillingOn.norm_jet_deriv_le {Γ : E → E →L[ℝ] E →L[ℝ] E} {w : E → E →L[ℝ] ℂ}
    {U : Set E} (hU : IsOpen U) (hK : KillingOn Γ w U) {x : E} (hx : x ∈ U)
    (hw : ContDiffAt ℝ 2 w x) (hΓ : DifferentiableAt ℝ Γ x) :
    ‖(fderiv ℝ w x).prod (fderiv ℝ (fderiv ℝ w) x)‖ ≤
      (1 + 3 * (‖Γ x‖ + ‖fderiv ℝ Γ x‖)) * ‖jet w x‖ := by
  rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  have hJ1 : ‖w x‖ ≤ ‖jet w x‖ := norm_fst_le (jet w x)
  have hJ2 : ‖fderiv ℝ w x‖ ≤ ‖jet w x‖ := norm_snd_le (jet w x)
  have hH := hK.norm_hessian_le hU hx hw hΓ
  have h0 : 0 ≤ ‖Γ x‖ := norm_nonneg _
  have h1 : 0 ≤ ‖fderiv ℝ Γ x‖ := norm_nonneg _
  refine max_le ?_ ?_
  · nlinarith [norm_nonneg (jet w x)]
  · nlinarith [norm_nonneg (fderiv ℝ w x), norm_nonneg (w x), norm_nonneg (jet w x)]

/-- **Grönwall along a segment.** On a ball inside `U` where `‖Γ‖ + ‖DΓ‖ ≤ C`, a jet vanishing
at one point vanishes at every point of the ball. -/
theorem KillingOn.jet_eq_zero_of_ball {Γ : E → E →L[ℝ] E →L[ℝ] E} {w : E → E →L[ℝ] ℂ}
    {U : Set E} (hU : IsOpen U) (hK : KillingOn Γ w U) (hw : ContDiffOn ℝ 2 w U)
    (hΓ : DifferentiableOn ℝ Γ U) {x₀ : E} {r C : ℝ} (hB : ball x₀ r ⊆ U)
    (hC : ∀ y ∈ ball x₀ r, ‖Γ y‖ + ‖fderiv ℝ Γ y‖ ≤ C) {y z : E} (hy : y ∈ ball x₀ r)
    (hz : z ∈ ball x₀ r) (h0 : jet w y = 0) : jet w z = 0 := by
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, y + t • (z - y) ∈ ball x₀ r := by
    intro t ht
    have : y + t • (z - y) = (1 - t) • y + t • z := by
      simp only [smul_sub, sub_smul, one_smul]; abel
    rw [this]
    exact (convex_ball x₀ r) hy hz (by linarith [ht.2]) ht.1 (by ring)
  have hwA : ∀ p ∈ U, ContDiffAt ℝ 2 w p := fun p hp => hw.contDiffAt (hU.mem_nhds hp)
  have hΓA : ∀ p ∈ U, DifferentiableAt ℝ Γ p :=
    fun p hp => hΓ.differentiableAt (hU.mem_nhds hp)
  set f : ℝ → (E →L[ℝ] ℂ) × (E →L[ℝ] E →L[ℝ] ℂ) := fun t => jet w (y + t • (z - y))
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => y + s • (z - y)) (z - y) t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const (z - y)).const_add y
  have hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f
      (((fderiv ℝ w (y + t • (z - y))).prod (fderiv ℝ (fderiv ℝ w) (y + t • (z - y)))) (z - y))
      t := by
    intro t ht
    exact (hasFDerivAt_jet (hwA _ (hB (hseg t ht)))).comp_hasDerivAt t (hline t)
  have key := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := f)
    (K := (1 + 3 * C) * ‖z - y‖) (a := 0) (b := 1)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simpa [f] using h0)
    (by
      intro t ht
      have hp := hseg t (Ico_subset_Icc_self ht)
      have hb := hK.norm_jet_deriv_le hU (hB hp) (hwA _ (hB hp)) (hΓA _ (hB hp))
      have hCt := hC _ hp
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have hn : 0 ≤ ‖jet w (y + t • (z - y))‖ := norm_nonneg _
      calc _ ≤ (1 + 3 * (‖Γ (y + t • (z - y))‖ + ‖fderiv ℝ Γ (y + t • (z - y))‖)) *
            ‖jet w (y + t • (z - y))‖ * ‖z - y‖ := by gcongr
        _ ≤ (1 + 3 * C) * ‖jet w (y + t • (z - y))‖ * ‖z - y‖ := by gcongr
        _ = _ := by simp only [f]; ring)
  simpa [f] using key 1 ⟨zero_le_one, le_rfl⟩

/-- **Unique continuation for the coordinate Killing equation.** -/
theorem KillingOn.uniqueContinuation {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {w : E → E →L[ℝ] ℂ} {U W : Set E} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hw : ContDiffOn ℝ 2 w U) (hΓ : ContDiffOn ℝ 1 Γ U) (hK : KillingOn Γ w U)
    (hW : IsOpen W) (hWU : W ⊆ U) (hWne : W.Nonempty) (hw0 : ∀ x ∈ W, w x = 0) :
    ∀ x ∈ U, w x = 0 := by
  set A : Set E := {x | ∀ᶠ y in 𝓝 x, jet w y = 0}
  have hAo : IsOpen A := isOpen_setOfPred_eventually_nhds
  have hΓd : DifferentiableOn ℝ Γ U := hΓ.differentiableOn (by norm_num)
  have hcont : ContinuousOn (fun y => ‖Γ y‖ + ‖fderiv ℝ Γ y‖) U :=
    (hΓ.continuousOn.norm).add (hΓ.continuousOn_fderiv_of_isOpen hU le_rfl).norm
  -- every point of `U` in the closure of `A` is in `A`
  have hcl : ∀ x ∈ U, x ∈ closure A → x ∈ A := by
    intro x hx hxA
    obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.isOpen_iff.1 hU x hx
    have hev : ∀ᶠ y in 𝓝 x, ‖Γ y‖ + ‖fderiv ℝ Γ y‖ < (‖Γ x‖ + ‖fderiv ℝ Γ x‖) + 1 :=
      (hcont.continuousAt (hU.mem_nhds hx)).eventually_lt continuousAt_const (lt_add_one _)
    obtain ⟨r₂, hr₂, hr₂b⟩ := Metric.eventually_nhds_iff_ball.1 hev
    set r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    have hBU : ball x r ⊆ U := (ball_subset_ball (min_le_left _ _)).trans hr₁U
    have hC : ∀ y ∈ ball x r, ‖Γ y‖ + ‖fderiv ℝ Γ y‖ ≤ (‖Γ x‖ + ‖fderiv ℝ Γ x‖) + 1 :=
      fun y hy => (hr₂b y (ball_subset_ball (min_le_right _ _) hy)).le
    obtain ⟨y, hyB, hyA⟩ := (mem_closure_iff_nhds.1 hxA) _ (ball_mem_nhds x hr)
    have hy0 : jet w y = 0 := hyA.self_of_nhds
    have hball : ∀ z ∈ ball x r, jet w z = 0 := fun z hz =>
      hK.jet_eq_zero_of_ball hU hw hΓd hBU hC hyB hz hy0
    exact Filter.mem_of_superset (ball_mem_nhds x hr) hball
  -- `A` meets `U`
  obtain ⟨p, hp⟩ := hWne
  have hpA : p ∈ A := by
    have hev : w =ᶠ[𝓝 p] fun _ => 0 :=
      Filter.mem_of_superset (hW.mem_nhds hp) fun y hy => hw0 y hy
    filter_upwards [hev.eventuallyEq_nhds] with y hy
    simp only [jet, hy.self_of_nhds, hy.fderiv_eq, Prod.mk_eq_zero]
    exact ⟨trivial, by simp⟩
  have hsub : U ⊆ A ∪ (closure A)ᶜ := by
    intro x hx
    by_cases h : x ∈ closure A
    · exact Or.inl (hcl x hx h)
    · exact Or.inr h
  have hUA : U ⊆ A := hUc.subset_left_of_subset_union hAo isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_right (compl_subset_compl.2 subset_closure))
    hsub ⟨p, hWU hp, hpA⟩
  intro x hx
  have := (hUA hx).self_of_nhds
  exact (Prod.mk_eq_zero.1 this).1

/-- Unique continuation for `v` when `φ • v` solves the equation and `φ ≠ 0`
(`φ = e^{F/x}` in the scattering application). -/
theorem KillingOn.eq_zero_of_smul {Γ : E → E →L[ℝ] E →L[ℝ] E} {φ : E → ℝ}
    {v : E → E →L[ℝ] ℂ} {U W : Set E} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hw : ContDiffOn ℝ 2 (fun x => φ x • v x) U) (hΓ : ContDiffOn ℝ 1 Γ U)
    (hK : KillingOn Γ (fun x => φ x • v x) U) (hφ : ∀ x ∈ U, φ x ≠ 0)
    (hW : IsOpen W) (hWU : W ⊆ U) (hWne : W.Nonempty) (hv0 : ∀ x ∈ W, v x = 0) :
    ∀ x ∈ U, v x = 0 := by
  intro x hx
  have := hK.uniqueContinuation hU hUc hw hΓ hW hWU hWne
    (fun y hy => by simp [hv0 y hy]) x hx
  exact (smul_eq_zero.1 this).resolve_left (hφ x hx)

/-! ### Control: preconnectedness cannot be dropped -/

/-- The control field on `ℝ`: `0` for `x ≤ 1`, the covector `t ↦ (t : ℂ)` for `x ≥ 2`. -/
def ctrlW (x : ℝ) : ℝ →L[ℝ] ℂ := Real.smoothTransition (x - 1) • Complex.ofRealCLM

/-- The control set `(0,1) ∪ (2,3)`. -/
def ctrlU : Set ℝ := Ioo 0 1 ∪ Ioo 2 3

theorem ctrlW_eventually_const {x : ℝ} (hx : x ∈ ctrlU) :
    ∃ c : ℝ →L[ℝ] ℂ, ctrlW =ᶠ[𝓝 x] fun _ => c := by
  rcases hx with hx | hx
  · refine ⟨0, Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun y hy => ?_⟩
    change ctrlW y = 0
    rw [ctrlW, Real.smoothTransition.zero_of_nonpos (by linarith [hy.2] : y - 1 ≤ 0), zero_smul]
  · refine ⟨Complex.ofRealCLM,
      Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun y hy => ?_⟩
    simp [ctrlW, Real.smoothTransition.one_of_one_le (by linarith [hy.1] : 1 ≤ y - 1)]

/-- **Control.** Without preconnectedness unique continuation fails: `(0,1) ∪ (2,3)` is open and
not preconnected, `ctrlW` is smooth and solves the Killing equation with `Γ = 0` there, vanishes
on the nonempty open `(0,1)`, and does not vanish at `5/2`. -/
theorem killing_uc_needs_connected :
    IsOpen ctrlU ∧ ¬ IsPreconnected ctrlU ∧ ContDiff ℝ 2 ctrlW ∧
      KillingOn (fun _ => 0) ctrlW ctrlU ∧ (∀ x ∈ Ioo (0 : ℝ) 1, ctrlW x = 0) ∧
      ctrlW (5 / 2) ≠ 0 := by
  refine ⟨isOpen_Ioo.union isOpen_Ioo, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨z, -, hz1, hz2⟩ := h (Ioo 0 1) (Ioo 2 3) isOpen_Ioo isOpen_Ioo subset_rfl
      ⟨1 / 2, Or.inl ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
      ⟨5 / 2, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    linarith [hz1.2, hz2.1]
  · exact ((Real.smoothTransition.contDiff).comp (contDiff_id.sub contDiff_const)).smul
      contDiff_const
  · intro x hx u v
    obtain ⟨c, hc⟩ := ctrlW_eventually_const hx
    simp [hc.fderiv_eq]
  · intro x hx
    simp [ctrlW, Real.smoothTransition.zero_of_nonpos (by linarith [hx.2] : x - 1 ≤ 0)]
  · intro h
    have := congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) h
    simp [ctrlW, Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 5 / 2 - 1)] at this

end MathlibExt.Analysis.Scattering.KillingUniqueContinuation3D
