/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SUVCurveWeights3D

/-!
# Launch pullback of the weights and the edge-to-box bridge (W5b-3)

W2's multiplier reads SUV's weight `a_δ = W(·, τ_δ) - w₀` at curve points, as a function of the
launch variables `L`: `w(L) = a_δ(Φ L)` with `Φ` the launch map into SUV's curve coordinates
`(x, q, λ)`. Along curves the natural scaling is the curve scaling `scaleS s` (`x = s² X`,
`λ = s Λ`, `s = √δ`); the launch variables carry their own box scaling `σ s` (for instance
`T = t / √δ` in the curve parameter). The named hypothesis `LaunchRescaled` says that `Φ` is
smooth after both rescalings: `Φ (σ s P') = scaleS s (Φt (s, P'))` with `Φt` jointly `C^∞`
(SUV's `(γ(x t̂), γ̇(x t̂))` expansion, arXiv 1702.03638 l.3990-4000).

Then the launch weight in box units, `g_s(P') = a_{s²}(Φ (σ s P'))`, is the slice at `s` of the
jointly smooth `G'(s, P') = curveG (s, Φt (s, P'))`, which vanishes at `s = 0`. So every plain
`P'`-derivative of order `≤ 2` of `g_s` is `≤ C s = C √δ` (`launch_weight_bounds`). Comparing the
true launch map with the frozen one gives the bridge W3 consumes (`launch_bridge`):
`δw = w - m` with `‖δw‖ ≤ C s · dist` and `‖D δw‖ ≤ C s (dist + ‖DΦt - DΦt_f‖)`, the distance taken
in the rescaled curve coordinates `(X, q, Λ)`.

## Main results

* `curveG`, `contDiffOn_curveG`, `curveG_zero`, `curveWeight_eq_curveG`: the rescaled weight of
  `curve_weight_edge_bound_sqrt`, made public.
* `slice_bounds`: a jointly `C^∞` family vanishing at `s = 0` has its slice and its first two
  slice derivatives `≤ C s` on `[0, s₀] × K`.
* `LaunchRescaled`, `launch_weight_bounds`, `launch_bridge`.

Credit: P. Stefanov, G. Uhlmann, A. Vasy, Ann. of Math. 194 (2021), §7.2, proof of
`thm:X-ray-weights` (the chain-rule step).
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff
open MathlibExt.Analysis.Scattering.SUVEdgeExitTime3D
open MathlibExt.Analysis.Scattering.SUVCurveWeights3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.SUVLaunchPullback3D

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Slice derivatives of a jointly smooth family -/

/-- The partial derivative of `G (s, P)` in `P`, as a function of the joint variable. -/
def pD (G : ℝ × E → F) (z : ℝ × E) : E →L[ℝ] F :=
  (fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ ℝ E)

section slice

variable {O : Set (ℝ × E)} {G : ℝ × E → F}

lemma contDiffOn_pD (hO : IsOpen O) (hG : ContDiffOn ℝ ∞ G O) : ContDiffOn ℝ ∞ (pD G) O :=
  (hG.fderiv_of_isOpen hO (by simp)).clm_comp contDiffOn_const

omit [NormedSpace ℝ E] in
lemma isOpen_slice (hO : IsOpen O) (s : ℝ) : IsOpen {P : E | (s, P) ∈ O} :=
  hO.preimage (continuous_const.prodMk continuous_id)

/-- On `O`, the derivative of the slice `G (s, ·)` is the partial derivative. -/
lemma fderiv_slice_eq (hO : IsOpen O) (hG : ContDiffOn ℝ ∞ G O) {s : ℝ} {P : E}
    (hz : (s, P) ∈ O) : fderiv ℝ (fun P' => G (s, P')) P = pD G (s, P) := by
  have hdiff : DifferentiableAt ℝ G (s, P) :=
    (hG.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hcomp : HasFDerivAt (fun P' => G (s, P'))
      ((fderiv ℝ G (s, P)).comp (ContinuousLinearMap.inr ℝ ℝ E)) P :=
    hdiff.hasFDerivAt.comp P ((hasFDerivAt_const s P).prodMk (hasFDerivAt_id P))
  exact hcomp.fderiv

lemma fderiv_slice_eventuallyEq (hO : IsOpen O) (hG : ContDiffOn ℝ ∞ G O) {s : ℝ} {P : E}
    (hz : (s, P) ∈ O) :
    (fun P' => fderiv ℝ (fun P'' => G (s, P'')) P') =ᶠ[𝓝 P] fun P' => pD G (s, P') :=
  eventually_of_mem ((isOpen_slice hO s).mem_nhds hz) fun _ hP' => fderiv_slice_eq hO hG hP'

lemma differentiableAt_slice (hO : IsOpen O) (hG : ContDiffOn ℝ ∞ G O) {s : ℝ} {P : E}
    (hz : (s, P) ∈ O) : DifferentiableAt ℝ (fun P' => G (s, P')) P :=
  ((hG.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).comp P
    ((differentiableAt_const s).prodMk differentiableAt_id)

/-- If the family vanishes at `s = 0`, so does its partial derivative. -/
lemma pD_zero (hO : IsOpen O) (hG : ContDiffOn ℝ ∞ G O)
    (hG0 : ∀ P, ((0 : ℝ), P) ∈ O → G (0, P) = 0) {P : E} (hz : ((0 : ℝ), P) ∈ O) :
    pD G (0, P) = 0 := by
  rw [← fderiv_slice_eq hO hG hz]
  have : (fun P' => G (0, P')) =ᶠ[𝓝 P] fun _ => (0 : F) :=
    eventually_of_mem ((isOpen_slice hO 0).mem_nhds hz) fun P' hP' => hG0 P' hP'
  rw [this.fderiv_eq]
  simp

variable {K : Set E} {s₀ : ℝ}

/-- **Vanishing at `s = 0` gives `O(s)`.** A jointly `C^∞` family vanishing at `s = 0` is
`≤ C s` on `[0, s₀] × K` (mean value theorem in `s`). -/
theorem norm_le_mul_of_zero (hO : IsOpen O) (hG : ContDiffOn ℝ ∞ G O)
    (hG0 : ∀ P, ((0 : ℝ), P) ∈ O → G (0, P) = 0) (hK : IsCompact K)
    (hsub : Icc 0 s₀ ×ˢ K ⊆ O) : ∃ C, 0 ≤ C ∧ ∀ s ∈ Icc 0 s₀, ∀ P ∈ K, ‖G (s, P)‖ ≤ C * s := by
  have hD : ContinuousOn (fun z => fderiv ℝ G z (1, 0)) O :=
    ((hG.fderiv_of_isOpen (m := ∞) hO (by simp)).clm_apply contDiffOn_const).continuousOn
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn (hD.mono hsub)
  refine ⟨max C 0, le_max_right _ _, fun s hs P hP => ?_⟩
  have hmem : ∀ t ∈ Icc 0 s, (t, P) ∈ Icc 0 s₀ ×ˢ K := fun t ht =>
    ⟨⟨ht.1, ht.2.trans hs.2⟩, hP⟩
  have hderiv : ∀ t ∈ Icc 0 s, HasDerivWithinAt (fun t => G (t, P))
      (fderiv ℝ G (t, P) (1, 0)) (Icc 0 s) t := by
    intro t ht
    have hdiff : DifferentiableAt ℝ G (t, P) :=
      (hG.contDiffAt (hO.mem_nhds (hsub (hmem t ht)))).differentiableAt (by simp)
    have hp : HasDerivAt (fun t : ℝ => (t, P)) ((1 : ℝ), (0 : E)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t P)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt t hp).hasDerivWithinAt
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hderiv
    (fun t ht => (hC _ (hmem t (Ico_subset_Icc_self ht))).trans (le_max_left C 0)) s
    ⟨hs.1, le_rfl⟩
  rw [hG0 P (hsub ⟨⟨le_rfl, hs.1.trans hs.2⟩, hP⟩), sub_zero, sub_zero] at hmv
  exact hmv

/-- **Slice bounds.** A jointly `C^∞` family vanishing at `s = 0`: its slice and the slice's first
and second derivatives are `≤ C s` on `[0, s₀] × K`. -/
theorem slice_bounds (hO : IsOpen O) (hG : ContDiffOn ℝ ∞ G O)
    (hG0 : ∀ P, ((0 : ℝ), P) ∈ O → G (0, P) = 0) (hK : IsCompact K)
    (hsub : Icc 0 s₀ ×ˢ K ⊆ O) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ Icc 0 s₀, ∀ P ∈ K,
      ‖G (s, P)‖ ≤ C * s ∧ ‖fderiv ℝ (fun P' => G (s, P')) P‖ ≤ C * s ∧
        ‖fderiv ℝ (fun P' => fderiv ℝ (fun P'' => G (s, P'')) P') P‖ ≤ C * s := by
  have h1 := contDiffOn_pD hO hG
  have h10 : ∀ P, ((0 : ℝ), P) ∈ O → pD G (0, P) = 0 := fun P hP => pD_zero hO hG hG0 hP
  obtain ⟨C₀, hC₀, b₀⟩ := norm_le_mul_of_zero hO hG hG0 hK hsub
  obtain ⟨C₁, hC₁, b₁⟩ := norm_le_mul_of_zero hO h1 h10 hK hsub
  obtain ⟨C₂, hC₂, b₂⟩ := norm_le_mul_of_zero hO (contDiffOn_pD hO h1)
    (fun P hP => pD_zero hO h1 h10 hP) hK hsub
  refine ⟨max C₀ (max C₁ C₂), by positivity, fun s hs P hP => ?_⟩
  have hz : (s, P) ∈ O := hsub ⟨hs, hP⟩
  have m₀ : C₀ * s ≤ max C₀ (max C₁ C₂) * s :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hs.1
  have m₁ : C₁ * s ≤ max C₀ (max C₁ C₂) * s :=
    mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hs.1
  have m₂ : C₂ * s ≤ max C₀ (max C₁ C₂) * s :=
    mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hs.1
  refine ⟨(b₀ s hs P hP).trans m₀, ?_, ?_⟩
  · rw [fderiv_slice_eq hO hG hz]; exact (b₁ s hs P hP).trans m₁
  · rw [(fderiv_slice_eventuallyEq hO hG hz).fderiv_eq, fderiv_slice_eq hO h1 hz]
    exact (b₂ s hs P hP).trans m₂

end slice

/-! ## The rescaled curve weight, made public -/

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The rescaled curve weight `G(s, P) = W(scaleS s P, s · root(s, P)) - w₀`: for `s > 0` it is
`a_{s²} = W(·, τ_{s²}) - w₀` read at the curve point `scaleS s P` (`curveWeight_eq_curveG`). -/
def curveG (α : Coord Q → ℝ → ℝ) (κ Λ₀ : ℝ) (W : Coord Q → ℝ → F) (w₀ : F) :
    ℝ × Coord Q → F := fun z =>
  W (scaleS z.1 z.2) (z.1 * rootG (curveEqn α) (TmC κ Λ₀) z) - w₀

variable {α : Coord Q → ℝ → ℝ} {Uq : Set Q} {r₀ t₁ κ Λ₀ : ℝ} {W : Coord Q → ℝ → F}

lemma contDiffOn_curveG [CompleteSpace Q] (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀)
    (hW : ContDiff ℝ ∞ (fun z : Coord Q × ℝ => W z.1 z.2)) (w₀ : F) :
    ContDiffOn ℝ ∞ (curveG α κ Λ₀ W w₀) (curveDom Uq r₀ t₁ κ Λ₀) := by
  have hR := rootSetup_curve h hΛ
  have hsc : ContDiff ℝ ∞ (fun z : ℝ × Coord Q => scaleS z.1 z.2) := by
    simp only [scaleS]; fun_prop
  exact (hW.comp_contDiffOn (hsc.contDiffOn.prodMk
    (contDiff_fst.contDiffOn.mul hR.contDiffOn_root))).sub contDiffOn_const

omit [NormedSpace ℝ F] [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
lemma curveG_zero {w₀ : F} (hW0 : ∀ p, W p 0 = w₀) (P : Coord Q) :
    curveG α κ Λ₀ W w₀ (0, P) = 0 := by
  simp [curveG, hW0]

omit [NormedSpace ℝ F] in
lemma curveWeight_eq_curveG (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) (w₀ : F) {s : ℝ}
    (hs : s ∈ Ioo 0 (sC r₀ t₁ κ Λ₀)) {P : Coord Q} (hP : P ∈ curveBox Uq Λ₀) :
    W (scaleS s P) (exitTime α (s ^ 2) (scaleS s P)) - w₀ = curveG α κ Λ₀ W w₀ (s, P) := by
  simp only [curveG, exitTime_curve h hΛ hs hP]

/-! ## The launch pullback -/

/-- **Rescaled launch map (named hypothesis, owner: the chart owner).** The launch map `Φ` from
launch variables to SUV curve coordinates is smooth after rescaling: for `s > 0`,
`Φ (σ s P') = scaleS s (Φt (s, P'))` with `Φt` jointly `C^∞` on the open set `O'`. Here `σ s` is
the box scaling of the launch variables, so plain `P'`-derivatives are box-unit derivatives. -/
structure LaunchRescaled (Φ : E → Coord Q) (σ : ℝ → E → E) (Φt : ℝ × E → Coord Q)
    (O' : Set (ℝ × E)) : Prop where
  isOpen : IsOpen O'
  smooth : ContDiffOn ℝ ∞ Φt O'
  eq : ∀ z ∈ O', 0 < z.1 → Φ (σ z.1 z.2) = scaleS z.1 (Φt z)

/-- The launch weight `w(L) = a_δ(Φ L) = W(Φ L, τ_δ(Φ L)) - w₀` (W2's multiplier minus its
constant). -/
def launchWeight (α : Coord Q → ℝ → ℝ) (W : Coord Q → ℝ → F) (w₀ : F) (Φ : E → Coord Q)
    (δ : ℝ) (L : E) : F :=
  W (Φ L) (exitTime α δ (Φ L)) - w₀

/-- The set where the pulled-back family is defined: launch points whose rescaled curve point lies
in the rescaled curve domain. -/
def pullDom (Uq : Set Q) (r₀ t₁ κ Λ₀ : ℝ) (Φt : ℝ × E → Coord Q) (O' : Set (ℝ × E)) :
    Set (ℝ × E) :=
  O' ∩ (fun z => (z.1, Φt z)) ⁻¹' curveDom Uq r₀ t₁ κ Λ₀

section launch

variable {Φ : E → Coord Q} {σ : ℝ → E → E} {Φt : ℝ × E → Coord Q} {O' : Set (ℝ × E)}

lemma isOpen_pullDom (h : ExitTimeHyp α Uq r₀ t₁ κ) (hL : LaunchRescaled Φ σ Φt O') :
    IsOpen (pullDom Uq r₀ t₁ κ Λ₀ Φt O') :=
  (continuous_fst.continuousOn.prodMk hL.smooth.continuousOn).isOpen_inter_preimage hL.isOpen
    (isOpen_curveDom h)

lemma contDiffOn_pull [CompleteSpace Q] (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀)
    (hW : ContDiff ℝ ∞ (fun z : Coord Q × ℝ => W z.1 z.2)) (w₀ : F)
    (hL : LaunchRescaled Φ σ Φt O') :
    ContDiffOn ℝ ∞ (fun z => curveG α κ Λ₀ W w₀ (z.1, Φt z)) (pullDom Uq r₀ t₁ κ Λ₀ Φt O') :=
  (contDiffOn_curveG h hΛ hW w₀).comp
    (contDiff_fst.contDiffOn.prodMk (hL.smooth.mono inter_subset_left)) fun _ hz => hz.2

omit [NormedSpace ℝ F] in
/-- The exact identity behind the launch bounds: in box units the launch weight is the slice of the
pulled-back rescaled family. -/
lemma launchWeight_eq (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) (w₀ : F)
    (hL : LaunchRescaled Φ σ Φt O') {z : ℝ × E} (hz : z ∈ pullDom Uq r₀ t₁ κ Λ₀ Φt O')
    (hs : 0 < z.1) :
    launchWeight α W w₀ Φ (z.1 ^ 2) (σ z.1 z.2) = curveG α κ Λ₀ W w₀ (z.1, Φt z) := by
  obtain ⟨hz', hs', hP⟩ := hz
  simp only [launchWeight, hL.eq z hz' hs]
  exact curveWeight_eq_curveG h hΛ w₀ ⟨hs, hs'.2⟩ hP

omit [NormedSpace ℝ F] in
lemma launchWeight_eventuallyEq (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) (w₀ : F)
    (hL : LaunchRescaled Φ σ Φt O') {s : ℝ} (hs : 0 < s) {P' : E}
    (hz : (s, P') ∈ pullDom Uq r₀ t₁ κ Λ₀ Φt O') :
    (fun P'' => launchWeight α W w₀ Φ (s ^ 2) (σ s P'')) =ᶠ[𝓝 P']
      fun P'' => curveG α κ Λ₀ W w₀ (s, Φt (s, P'')) :=
  eventually_of_mem ((isOpen_slice (isOpen_pullDom h hL) s).mem_nhds hz) fun _ hP'' =>
    launchWeight_eq h hΛ w₀ hL hP'' hs

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma pull_sub (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) {K' : Set E} {s₀ : ℝ}
    (hs₀ : s₀ < sC r₀ t₁ κ Λ₀)
    (hsub : Icc 0 s₀ ×ˢ K' ⊆ O') (hbox : ∀ z ∈ Icc 0 s₀ ×ˢ K', Φt z ∈ curveBox Uq Λ₀) :
    Icc 0 s₀ ×ˢ K' ⊆ pullDom Uq r₀ t₁ κ Λ₀ Φt O' := by
  intro z hz
  refine ⟨hsub hz, ⟨?_, ?_⟩, hbox z hz⟩
  · linarith [hz.1.1, sC_pos h hΛ]
  · linarith [hz.1.2]

/-- **W5b-3: launch weights in box units.** Under the rescaled-launch-map hypothesis, if the curve
points `Φt (s, P')` of the launch box `[0, s₀] × K'` stay in the curve box, the launch weight in box
units `g_s = a_{s²} ∘ Φ ∘ σ s` and its first two derivatives are `≤ C s = C √δ` on `K'`, uniformly
in `s ∈ (0, s₀]`. (With `Φt` valued in `curveK Kq Λ₀ ½` this is the ruled region `X ≤ ½`.) The same
statement for the frozen launch map gives the bounds on W3c's `m`, `∂_λ m`, `∂²_λ m`. -/
theorem launch_weight_bounds [CompleteSpace Q] (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀)
    (hW : ContDiff ℝ ∞ (fun z : Coord Q × ℝ => W z.1 z.2)) (w₀ : F) (hW0 : ∀ p, W p 0 = w₀)
    (hL : LaunchRescaled Φ σ Φt O') {K' : Set E} (hK' : IsCompact K') {s₀ : ℝ}
    (hs₀ : s₀ < sC r₀ t₁ κ Λ₀) (hsub : Icc 0 s₀ ×ˢ K' ⊆ O')
    (hbox : ∀ z ∈ Icc 0 s₀ ×ˢ K', Φt z ∈ curveBox Uq Λ₀) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ Ioc 0 s₀, ∀ P' ∈ K',
      ‖launchWeight α W w₀ Φ (s ^ 2) (σ s P')‖ ≤ C * s ∧
      ‖fderiv ℝ (fun P'' => launchWeight α W w₀ Φ (s ^ 2) (σ s P'')) P'‖ ≤ C * s ∧
      ‖fderiv ℝ (fun P₁ => fderiv ℝ (fun P'' => launchWeight α W w₀ Φ (s ^ 2) (σ s P'')) P₁)
        P'‖ ≤ C * s := by
  have hO := isOpen_pullDom (Λ₀ := Λ₀) h hL
  have hG := contDiffOn_pull h hΛ hW w₀ hL
  have hsub' := pull_sub (Φt := Φt) h hΛ hs₀ hsub hbox
  obtain ⟨C, hC, b⟩ := slice_bounds hO hG (fun P _ => curveG_zero hW0 _) hK' hsub'
  refine ⟨C, hC, fun s hs P' hP' => ?_⟩
  have hz : (s, P') ∈ pullDom Uq r₀ t₁ κ Λ₀ Φt O' := hsub' ⟨Ioc_subset_Icc_self hs, hP'⟩
  have he := launchWeight_eventuallyEq (W := W) h hΛ w₀ hL hs.1 hz
  obtain ⟨b0, b1, b2⟩ := b s (Ioc_subset_Icc_self hs) P' hP'
  refine ⟨?_, ?_, ?_⟩
  · rw [he.eq_of_nhds]; exact b0
  · rw [he.fderiv_eq]; exact b1
  · have he1 : (fun P₁ => fderiv ℝ (fun P'' => launchWeight α W w₀ Φ (s ^ 2) (σ s P'')) P₁)
        =ᶠ[𝓝 P'] fun P₁ => fderiv ℝ (fun P'' => curveG α κ Λ₀ W w₀ (s, Φt (s, P''))) P₁ :=
      he.eventuallyEq_nhds.mono fun _ e => e.fderiv_eq
    rw [he1.fderiv_eq]; exact b2

/-- **W5b-3: the edge-to-box bridge.** Compare the true launch map `Φ` with the frozen one `Φf`
(same box scaling `σ`; both under the rescaled-launch-map hypothesis). If both rescaled curve
points stay in a compact convex part `Kc` of the curve box, then `δw = w - m` (true weight minus
the weight read on the frozen curve), in box units, satisfies
`‖δw‖ ≤ C s ‖Φt - Φtf‖` and `‖D δw‖ ≤ C s (‖Φt - Φtf‖ + ‖DΦt - DΦtf‖)`, with `s = √δ` and the
distances in the rescaled curve coordinates `(X, q, Λ) = (x / δ, q, λ / √δ)`. -/
theorem launch_bridge [CompleteSpace Q] (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀)
    (hW : ContDiff ℝ ∞ (fun z : Coord Q × ℝ => W z.1 z.2)) (w₀ : F) (hW0 : ∀ p, W p 0 = w₀)
    {Φf : E → Coord Q} {Φtf : ℝ × E → Coord Q}
    (hL : LaunchRescaled Φ σ Φt O') (hLf : LaunchRescaled Φf σ Φtf O') {K' : Set E}
    (hK' : IsCompact K') {s₀ : ℝ} (hs₀ : s₀ < sC r₀ t₁ κ Λ₀) (hsub : Icc 0 s₀ ×ˢ K' ⊆ O')
    {Kc : Set (Coord Q)} (hKc : IsCompact Kc) (hKcv : Convex ℝ Kc)
    (hKcB : Kc ⊆ curveBox Uq Λ₀) (hin : ∀ z ∈ Icc 0 s₀ ×ˢ K', Φt z ∈ Kc)
    (hinf : ∀ z ∈ Icc 0 s₀ ×ˢ K', Φtf z ∈ Kc) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ Ioc 0 s₀, ∀ P' ∈ K',
      ‖launchWeight α W w₀ Φ (s ^ 2) (σ s P') - launchWeight α W w₀ Φf (s ^ 2) (σ s P')‖ ≤
        C * s * ‖Φt (s, P') - Φtf (s, P')‖ ∧
      ‖fderiv ℝ (fun P'' => launchWeight α W w₀ Φ (s ^ 2) (σ s P'') -
          launchWeight α W w₀ Φf (s ^ 2) (σ s P'')) P'‖ ≤
        C * s * (‖Φt (s, P') - Φtf (s, P')‖ +
          ‖fderiv ℝ (fun P'' => Φt (s, P'')) P' - fderiv ℝ (fun P'' => Φtf (s, P'')) P'‖) := by
  set H := curveG α κ Λ₀ W w₀
  have hOH := isOpen_curveDom (Λ₀ := Λ₀) h
  have hH : ContDiffOn ℝ ∞ H (curveDom Uq r₀ t₁ κ Λ₀) := contDiffOn_curveG h hΛ hW w₀
  have hm := sC_pos h hΛ
  have hsubC : Icc 0 s₀ ×ˢ Kc ⊆ curveDom Uq r₀ t₁ κ Λ₀ := fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hKcB hz.2⟩
  obtain ⟨C₁, hC₁, b⟩ := slice_bounds hOH hH (fun P _ => curveG_zero hW0 P) hKc hsubC
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK').exists_bound_of_continuousOn
    ((contDiffOn_pD hL.isOpen hL.smooth).continuousOn.mono hsub)
  set M' := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  refine ⟨C₁ * (M' + 1), by positivity, fun s hs P' hP' => ?_⟩
  have hs' : s ∈ Icc 0 s₀ := Ioc_subset_Icc_self hs
  have hzK : (s, P') ∈ Icc 0 s₀ ×ˢ K' := ⟨hs', hP'⟩
  set p := Φt (s, P')
  set pf := Φtf (s, P')
  have hp : p ∈ Kc := hin _ hzK
  have hpf : pf ∈ Kc := hinf _ hzK
  set f : Coord Q → F := fun P => H (s, P)
  have hfd : ∀ P ∈ Kc, DifferentiableAt ℝ f P := fun P hP =>
    differentiableAt_slice hOH hH (hsubC ⟨hs', hP⟩)
  have hfb : ∀ P ∈ Kc, ‖fderiv ℝ f P‖ ≤ C₁ * s := fun P hP => (b s hs' P hP).2.1
  have hgd : ∀ P ∈ Kc, DifferentiableAt ℝ (fun P => fderiv ℝ f P) P := fun P hP =>
    (differentiableAt_slice hOH (contDiffOn_pD hOH hH) (hsubC ⟨hs', hP⟩)).congr_of_eventuallyEq
      (fderiv_slice_eventuallyEq hOH hH (hsubC ⟨hs', hP⟩))
  have hgb : ∀ P ∈ Kc, ‖fderiv ℝ (fun P => fderiv ℝ f P) P‖ ≤ C₁ * s := fun P hP =>
    (b s hs' P hP).2.2
  have hD1 : ‖f p - f pf‖ ≤ C₁ * s * ‖p - pf‖ :=
    hKcv.norm_image_sub_le_of_norm_fderiv_le hfd hfb hpf hp
  have hD2 : ‖fderiv ℝ f p - fderiv ℝ f pf‖ ≤ C₁ * s * ‖p - pf‖ :=
    hKcv.norm_image_sub_le_of_norm_fderiv_le hgd hgb hpf hp
  have hbox : ∀ z ∈ Icc 0 s₀ ×ˢ K', Φt z ∈ curveBox Uq Λ₀ := fun z hz => hKcB (hin z hz)
  have hboxf : ∀ z ∈ Icc 0 s₀ ×ˢ K', Φtf z ∈ curveBox Uq Λ₀ := fun z hz => hKcB (hinf z hz)
  have hz : (s, P') ∈ pullDom Uq r₀ t₁ κ Λ₀ Φt O' := pull_sub h hΛ hs₀ hsub hbox hzK
  have hzf : (s, P') ∈ pullDom Uq r₀ t₁ κ Λ₀ Φtf O' := pull_sub h hΛ hs₀ hsub hboxf hzK
  have he := launchWeight_eventuallyEq (W := W) h hΛ w₀ hL hs.1 hz
  have hef := launchWeight_eventuallyEq (W := W) h hΛ w₀ hLf hs.1 hzf
  have hsC : s * ‖p - pf‖ * M' ≤ s * ‖p - pf‖ * (M' + 1) := by
    have : 0 ≤ s * ‖p - pf‖ := mul_nonneg hs.1.le (norm_nonneg _)
    nlinarith
  constructor
  · rw [he.eq_of_nhds, hef.eq_of_nhds]
    calc ‖f p - f pf‖ ≤ C₁ * s * ‖p - pf‖ := hD1
      _ ≤ C₁ * (M' + 1) * s * ‖p - pf‖ := by
        have : 0 ≤ C₁ * s * ‖p - pf‖ := mul_nonneg (mul_nonneg hC₁ hs.1.le) (norm_nonneg _)
        nlinarith
  · have hφ := differentiableAt_slice hL.isOpen hL.smooth (hsub hzK)
    have hφf := differentiableAt_slice hLf.isOpen hLf.smooth (hsub hzK)
    have hc1 : HasFDerivAt (fun P'' => f (Φt (s, P'')))
        ((fderiv ℝ f p).comp (fderiv ℝ (fun P'' => Φt (s, P'')) P')) P' := by
      have := (hfd p hp).hasFDerivAt.comp P' hφ.hasFDerivAt
      exact this
    have hc2 : HasFDerivAt (fun P'' => f (Φtf (s, P'')))
        ((fderiv ℝ f pf).comp (fderiv ℝ (fun P'' => Φtf (s, P'')) P')) P' := by
      have := (hfd pf hpf).hasFDerivAt.comp P' hφf.hasFDerivAt
      exact this
    have heq : (fun P'' => launchWeight α W w₀ Φ (s ^ 2) (σ s P'') -
        launchWeight α W w₀ Φf (s ^ 2) (σ s P'')) =ᶠ[𝓝 P']
        fun P'' => f (Φt (s, P'')) - f (Φtf (s, P'')) := he.sub hef
    have hd : HasFDerivAt (fun P'' => f (Φt (s, P'')) - f (Φtf (s, P'')))
        ((fderiv ℝ f p).comp (fderiv ℝ (fun P'' => Φt (s, P'')) P') -
          (fderiv ℝ f pf).comp (fderiv ℝ (fun P'' => Φtf (s, P'')) P')) P' := hc1.sub hc2
    rw [heq.fderiv_eq, hd.fderiv]
    set a := fderiv ℝ (fun P'' => Φt (s, P'')) P'
    set b' := fderiv ℝ (fun P'' => Φtf (s, P'')) P'
    have ha : ‖a‖ ≤ M' := by
      change ‖fderiv ℝ (fun P'' => Φt (s, P'')) P'‖ ≤ M'
      rw [fderiv_slice_eq hL.isOpen hL.smooth (hsub hzK)]
      exact (hM _ hzK).trans (le_max_left _ _)
    have hsplit : (fderiv ℝ f p).comp a - (fderiv ℝ f pf).comp b' =
        (fderiv ℝ f p - fderiv ℝ f pf).comp a + (fderiv ℝ f pf).comp (a - b') := by
      ext v; simp
    rw [hsplit]
    have hB := hfb pf hpf
    calc ‖(fderiv ℝ f p - fderiv ℝ f pf).comp a + (fderiv ℝ f pf).comp (a - b')‖
        ≤ ‖fderiv ℝ f p - fderiv ℝ f pf‖ * ‖a‖ + ‖fderiv ℝ f pf‖ * ‖a - b'‖ :=
          (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _))
      _ ≤ C₁ * s * ‖p - pf‖ * M' + C₁ * s * ‖a - b'‖ :=
          add_le_add (mul_le_mul hD2 ha (norm_nonneg _)
            (mul_nonneg (mul_nonneg hC₁ hs.1.le) (norm_nonneg _)))
            (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
      _ ≤ C₁ * (M' + 1) * s * (‖p - pf‖ + ‖a - b'‖) := by
        have h1 : 0 ≤ C₁ * s * ‖a - b'‖ :=
          mul_nonneg (mul_nonneg hC₁ hs.1.le) (norm_nonneg _)
        have h2 : C₁ * (s * ‖p - pf‖ * M') ≤ C₁ * (s * ‖p - pf‖ * (M' + 1)) :=
          mul_le_mul_of_nonneg_left hsC hC₁
        nlinarith

end launch

/-! ## SUV's `x_c`: edge fields with coefficient `x + c`

SUV's `C^k_sc` is taken with `x_c = x̃ + c`, the artificial-boundary function (arXiv 1702.03638
l.3915), while `lemma:tau` is in the plain `x̃`. For `c ≤ κ₀ δ` the two are compatible: under the
curve scaling `x_c ∂ = (X + c/δ) ∂_X`, a smooth coefficient bounded on the box, uniformly in
`κ = c/δ ∈ [0, κ₀]`. So the `√δ` bound holds for the `x_c` edge fields too
(`curve_weight_edgeC_bound_sqrt`). -/

section xc

/-- The `x_c` coefficient: `x + c` for `x ∂ₓ` and `x ∂_λ`, `1` for `∂_q`. -/
def coefC (c : ℝ) : EdgeOp Q → Coord Q → ℝ
  | .x => fun p => p.1 + c
  | .lam => fun p => p.1 + c
  | .q _ => fun _ => 1

/-- One `x_c` edge derivative. -/
def edgeApplyC (c : ℝ) (o : EdgeOp Q) (f : Coord Q → F) (p : Coord Q) : F :=
  coefC c o p • fderiv ℝ f p o.dir

/-- A word of `x_c` edge derivatives (`c = 0` is `edgeWord`). -/
def edgeWordC (c : ℝ) : List (EdgeOp Q) → (Coord Q → F) → Coord Q → F
  | [], f => f
  | o :: w, f => edgeApplyC c o (edgeWordC c w f)

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
lemma coefC_zero (o : EdgeOp Q) : coefC 0 o = o.coef := by
  cases o <;> funext p <;> simp [coefC, EdgeOp.coef]

lemma edgeWordC_zero_shift (w : List (EdgeOp Q)) (f : Coord Q → F) :
    edgeWordC 0 w f = edgeWord w f := by
  induction w with
  | nil => rfl
  | cons o w ih =>
    funext p
    simp only [edgeWordC, edgeWord, edgeApplyC, edgeApply, ih, coefC_zero]

lemma scaleAB_dirC (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (κ : ℝ) (o : EdgeOp Q) {p : Coord Q} :
    coefC κ o p • (scaleAB (Q := Q) a b ha hb : Coord Q →L[ℝ] Coord Q) o.dir =
      factor a b o • coefC (κ * a) o (scaleAB (Q := Q) a b ha hb p) • o.dir := by
  cases o with
  | x => simp [coefC, EdgeOp.dir, factor, Prod.smul_mk, add_mul]
  | lam =>
    simp only [coefC, EdgeOp.dir, factor, ContinuousLinearEquiv.coe_coe, scaleAB_apply,
      Prod.smul_mk, smul_eq_mul, zero_mul, mul_zero, smul_zero, Prod.mk.injEq, true_and]
    field_simp
  | q v => simp [coefC, EdgeOp.dir, factor]

lemma edgeApplyC_comp_scaleAB (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (κ : ℝ) (o : EdgeOp Q)
    (f : Coord Q → F) :
    edgeApplyC κ o (f ∘ scaleAB a b ha hb) =
      factor a b o • (edgeApplyC (κ * a) o f ∘ scaleAB a b ha hb) := by
  funext p
  simp only [edgeApplyC, Function.comp_apply, (scaleAB (Q := Q) a b ha hb).comp_right_fderiv,
    ContinuousLinearMap.comp_apply, Pi.smul_apply]
  rw [← ContinuousLinearMap.map_smul, ← ContinuousLinearEquiv.coe_coe, scaleAB_dirC,
    ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, smul_smul, smul_smul]
  rfl

lemma edgeApplyC_smul (κ : ℝ) (o : EdgeOp Q) (c : ℝ) (f : Coord Q → F) :
    edgeApplyC κ o (c • f) = c • edgeApplyC κ o f := by
  funext p
  simp only [edgeApplyC, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
    smul_comm (coefC κ o p) c]

/-- **`x_c` words under the anisotropic scaling**: `w_κ (f ∘ S) = (b/a)^{#λ} • (w_{κa} f) ∘ S`,
i.e. the shift `c = κ a` on the original side is the fixed shift `κ` on the rescaled side. -/
theorem edgeWordC_comp_scaleAB (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (κ : ℝ)
    (w : List (EdgeOp Q)) (f : Coord Q → F) :
    edgeWordC κ w (f ∘ scaleAB a b ha hb) =
      wordFactor a b w • (edgeWordC (κ * a) w f ∘ scaleAB a b ha hb) := by
  induction w with
  | nil => simp [edgeWordC, wordFactor]
  | cons o w ih =>
    simp only [edgeWordC, ih, edgeApplyC_smul, edgeApplyC_comp_scaleAB, wordFactor, smul_smul]
    rw [mul_comm]

lemma edgeWordC_eqOn {U : Set (Coord Q)} (hU : IsOpen U) {f g : Coord Q → F} (h : EqOn f g U)
    (κ : ℝ) (w : List (EdgeOp Q)) : EqOn (edgeWordC κ w f) (edgeWordC κ w g) U := by
  induction w with
  | nil => exact h
  | cons o w ih =>
    intro p hp
    simp only [edgeWordC, edgeApplyC]
    rw [Filter.EventuallyEq.fderiv_eq (eventually_of_mem (hU.mem_nhds hp) ih)]

lemma edgeWordC_const_zero (κ : ℝ) (w : List (EdgeOp Q)) :
    edgeWordC κ w (fun _ : Coord Q => (0 : F)) = 0 := by
  induction w with
  | nil => rfl
  | cons o w ih =>
    funext p
    simp only [edgeWordC, edgeApplyC, ih]
    simp

/-- The `x_c` word of the slice `G ((κ, s), ·)`, as a function of the joint variable
`((κ, s), P)` (the shift `κ` is a variable too, for bounds uniform in `κ`). -/
def edgeWordK : List (EdgeOp Q) → ((ℝ × ℝ) × Coord Q → F) → (ℝ × ℝ) × Coord Q → F
  | [], G => G
  | o :: w, G => fun z => coefC z.1.1 o z.2 • fderiv ℝ (edgeWordK w G) z (0, o.dir)

variable {OK : Set ((ℝ × ℝ) × Coord Q)} {GK : (ℝ × ℝ) × Coord Q → F}

lemma contDiffOn_edgeWordK (hO : IsOpen OK) (hG : ContDiffOn ℝ ∞ GK OK) (w : List (EdgeOp Q)) :
    ContDiffOn ℝ ∞ (edgeWordK w GK) OK := by
  induction w with
  | nil => exact hG
  | cons o w ih =>
    have hc : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × Coord Q => coefC z.1.1 o z.2) := by
      cases o <;> simp only [coefC] <;> fun_prop
    have hd : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (edgeWordK w GK) z) OK :=
      ih.fderiv_of_isOpen hO (by simp)
    exact hc.contDiffOn.smul (hd.clm_apply contDiffOn_const)

lemma edgeWordC_slice_eq (hO : IsOpen OK) (hG : ContDiffOn ℝ ∞ GK OK) (w : List (EdgeOp Q))
    {κ s : ℝ} {P : Coord Q} (hz : ((κ, s), P) ∈ OK) :
    edgeWordC κ w (fun P' => GK ((κ, s), P')) P = edgeWordK w GK ((κ, s), P) := by
  induction w generalizing P with
  | nil => rfl
  | cons o w ih =>
    simp only [edgeWordC, edgeWordK, edgeApplyC]
    congr 1
    have hopen : IsOpen {P' : Coord Q | ((κ, s), P') ∈ OK} :=
      hO.preimage (continuous_const.prodMk continuous_id)
    have heq : (fun P' => edgeWordC κ w (fun P' => GK ((κ, s), P')) P') =ᶠ[𝓝 P]
        fun P' => edgeWordK w GK ((κ, s), P') :=
      eventually_of_mem (hopen.mem_nhds hz) fun P' hP' => ih hP'
    rw [heq.fderiv_eq]
    have hdiff : DifferentiableAt ℝ (edgeWordK w GK) ((κ, s), P) :=
      ((contDiffOn_edgeWordK hO hG w).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have hcomp : HasFDerivAt (fun P' => edgeWordK w GK ((κ, s), P'))
        ((fderiv ℝ (edgeWordK w GK) ((κ, s), P)).comp
          (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Coord Q))) P :=
      hdiff.hasFDerivAt.comp P ((hasFDerivAt_const (κ, s) P).prodMk (hasFDerivAt_id P))
    rw [hcomp.fderiv]
    rfl

/-- The joint `x_c` word of a family vanishing at `s = 0` is `≤ C s` on
`[0, κ₀] × [0, s₀] × K`, uniformly in the shift `κ`. -/
lemma edgeWordK_bound_zero (hO : IsOpen OK) (hG : ContDiffOn ℝ ∞ GK OK)
    (hG0 : ∀ κ P, ((κ, (0 : ℝ)), P) ∈ OK → GK ((κ, 0), P) = 0) {K : Set (Coord Q)}
    (hK : IsCompact K) {κ₀ s₀ : ℝ} (hsub : (Icc 0 κ₀ ×ˢ Icc 0 s₀) ×ˢ K ⊆ OK)
    (w : List (EdgeOp Q)) :
    ∃ C, ∀ κ ∈ Icc 0 κ₀, ∀ s ∈ Icc 0 s₀, ∀ P ∈ K, ‖edgeWordK w GK ((κ, s), P)‖ ≤ C * s := by
  set h := edgeWordK w GK
  have hh : ContDiffOn ℝ ∞ h OK := contDiffOn_edgeWordK hO hG w
  have hD : ContinuousOn (fun z => fderiv ℝ h z ((0, 1), 0)) OK :=
    ((hh.fderiv_of_isOpen (m := ∞) hO (by simp)).clm_apply contDiffOn_const).continuousOn
  obtain ⟨C, hC⟩ := ((isCompact_Icc.prod isCompact_Icc).prod hK).exists_bound_of_continuousOn
    (hD.mono hsub)
  have h0 : ∀ κ P, ((κ, (0 : ℝ)), P) ∈ OK → h ((κ, 0), P) = 0 := by
    intro κ P hP
    have hopen0 : IsOpen {P' : Coord Q | ((κ, (0 : ℝ)), P') ∈ OK} :=
      hO.preimage (continuous_const.prodMk continuous_id)
    change edgeWordK w GK ((κ, 0), P) = 0
    rw [← edgeWordC_slice_eq hO hG w hP,
      edgeWordC_eqOn hopen0 (g := fun _ => (0 : F)) (fun P' hP' => hG0 κ P' hP') κ w hP,
      edgeWordC_const_zero]
    rfl
  refine ⟨C, fun κ hκ s hs P hP => ?_⟩
  have hmem : ∀ t ∈ Icc 0 s, ((κ, t), P) ∈ (Icc 0 κ₀ ×ˢ Icc 0 s₀) ×ˢ K := fun t ht =>
    ⟨⟨hκ, ht.1, ht.2.trans hs.2⟩, hP⟩
  have hderiv : ∀ t ∈ Icc 0 s, HasDerivWithinAt (fun t => h ((κ, t), P))
      (fderiv ℝ h ((κ, t), P) ((0, 1), 0)) (Icc 0 s) t := by
    intro t ht
    have hdiff : DifferentiableAt ℝ h ((κ, t), P) :=
      (hh.contDiffAt (hO.mem_nhds (hsub (hmem t ht)))).differentiableAt (by simp)
    have hp : HasDerivAt (fun t : ℝ => ((κ, t), P)) (((0 : ℝ), (1 : ℝ)), (0 : Coord Q)) t :=
      ((hasDerivAt_const t κ).prodMk (hasDerivAt_id t)).prodMk (hasDerivAt_const t P)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt t hp).hasDerivWithinAt
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hderiv
    (fun t ht => hC _ (hmem t (Ico_subset_Icc_self ht))) s ⟨hs.1, le_rfl⟩
  rw [h0 κ P (hsub (hmem 0 ⟨le_rfl, hs.1⟩)), sub_zero, sub_zero] at hmv
  exact hmv

/-- **W5b-2 in SUV's `x_c` edge fields.** The weight bound of `curve_weight_edge_bound_sqrt` holds
for the edge fields with coefficient `x_c = x + c`, uniformly in `0 ≤ c ≤ κ₀ δ`:
`‖w_c (a_δ - w₀)‖ ≤ C √δ` on the curve region. (SUV's `C^k_sc` uses `x_c`; RULING 22 takes
`c ≤ δ / K(T₀)`, i.e. `κ₀ = 1/K`; `c ≤ δ/2` is `κ₀ = ½`.) -/
theorem curve_weight_edgeC_bound_sqrt [CompleteSpace Q] (h : ExitTimeHyp α Uq r₀ t₁ κ)
    (hΛ : 0 ≤ Λ₀) {Kq : Set Q} (hKq : IsCompact Kq) (hKU : Kq ⊆ Uq) {η : ℝ} (hη : 0 < η)
    (hW : ContDiff ℝ ∞ (fun z : Coord Q × ℝ => W z.1 z.2)) (w₀ : F)
    (hW0 : ∀ p, W p 0 = w₀) (κ₀ : ℝ) (w : List (EdgeOp Q)) :
    ∃ δ₁ > 0, ∃ C, ∀ δ ∈ Ioc 0 δ₁, ∀ c ∈ Icc 0 (κ₀ * δ), ∀ p, CurveRegion Kq Λ₀ η δ p →
      ‖edgeWordC c w (fun p => W p (exitTime α δ p) - w₀) p‖ ≤ C * Real.sqrt δ := by
  have hm := sC_pos h hΛ
  set O := curveDom Uq r₀ t₁ κ Λ₀
  set s₀ := sC r₀ t₁ κ Λ₀ / 2
  set OK : Set ((ℝ × ℝ) × Coord Q) := (fun z => (z.1.2, z.2)) ⁻¹' O
  set GK : (ℝ × ℝ) × Coord Q → F := fun z => curveG α κ Λ₀ W w₀ (z.1.2, z.2)
  have hOK : IsOpen OK := (isOpen_curveDom h).preimage (by fun_prop)
  have hGK : ContDiffOn ℝ ∞ GK OK :=
    (contDiffOn_curveG h hΛ hW w₀).comp (by fun_prop) fun _ hz => hz
  have hG0 : ∀ κ' P, ((κ', (0 : ℝ)), P) ∈ OK → GK ((κ', 0), P) = 0 := fun _ P _ =>
    curveG_zero hW0 P
  have hsub : (Icc 0 κ₀ ×ˢ Icc 0 s₀) ×ˢ curveK Kq Λ₀ η ⊆ OK := by
    rintro ⟨⟨κ', s⟩, P⟩ ⟨⟨-, hs1, hs2⟩, hP⟩
    change 0 ≤ s at hs1
    change s ≤ sC r₀ t₁ κ Λ₀ / 2 at hs2
    exact ⟨⟨show -sC r₀ t₁ κ Λ₀ < s by linarith, show s < sC r₀ t₁ κ Λ₀ by linarith⟩,
      curveK_subset hKU hη hP⟩
  obtain ⟨C, hC⟩ := edgeWordK_bound_zero hOK hGK hG0 (isCompact_curveK hKq Λ₀ η) hsub w
  refine ⟨s₀ ^ 2, by positivity, C, fun δ hδ c hc p hp => ?_⟩
  obtain ⟨P, hP, rfl⟩ := curveRegion_eq_scale hδ.1 hp
  set s := Real.sqrt δ with hsdef
  have hδs : δ = s ^ 2 := (Real.sq_sqrt hδ.1.le).symm
  have hs0 : 0 < s := Real.sqrt_pos.2 hδ.1
  have hs1 : s ≤ s₀ := by
    have := Real.sqrt_le_sqrt hδ.2
    rwa [Real.sqrt_sq (by positivity)] at this
  have hsle1 : s ≤ 1 := by
    have : sC r₀ t₁ κ Λ₀ ≤ 1 := min_le_left _ _
    change s ≤ sC r₀ t₁ κ Λ₀ / 2 at hs1
    linarith
  have hsC : s < sC r₀ t₁ κ Λ₀ := by
    change s ≤ sC r₀ t₁ κ Λ₀ / 2 at hs1
    linarith
  set κ' := c / δ
  have hκ' : κ' ∈ Icc 0 κ₀ :=
    ⟨div_nonneg hc.1 hδ.1.le, by rw [div_le_iff₀ hδ.1]; exact hc.2⟩
  have hcκ : c = κ' * s ^ 2 := by
    rw [← hδs]; exact (div_mul_cancel₀ c hδ.1.ne').symm
  have hz : ((κ', s), P) ∈ OK := hsub ⟨⟨hκ', hs0.le, hs1⟩, hP⟩
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0.ne'
  set f : Coord Q → F := fun p => W p (exitTime α δ p) - w₀
  have hopen : IsOpen {P' : Coord Q | ((κ', s), P') ∈ OK} :=
    hOK.preimage (continuous_const.prodMk continuous_id)
  have hEq : EqOn (f ∘ scaleAB (s ^ 2) s hs2 hs0.ne') (fun P' => GK ((κ', s), P'))
      {P' | ((κ', s), P') ∈ OK} := by
    intro P' hP'
    simp only [Function.comp_apply, f, GK, ← scaleS_eq hs0.ne']
    rw [hδs]
    exact curveWeight_eq_curveG h hΛ w₀ ⟨hs0, hsC⟩ hP'.2
  have key := congrFun (edgeWordC_comp_scaleAB (s ^ 2) s hs2 hs0.ne' κ' w f) P
  rw [edgeWordC_eqOn hopen hEq κ' w hz, edgeWordC_slice_eq hOK hGK w hz, Pi.smul_apply,
    Function.comp_apply] at key
  have hfin : edgeWordC c w f (scaleS s P) =
      (wordFactor (s ^ 2) s w)⁻¹ • edgeWordK w GK ((κ', s), P) := by
    rw [key, smul_smul, inv_mul_cancel₀ (wordFactor_ne_zero hs2 hs0.ne' w), one_smul,
      scaleS_eq hs0.ne', hcκ]
  rw [hfin, norm_smul]
  obtain ⟨hpos, hle⟩ := wordFactor_sq s hs0 hsle1 w (Q := Q)
  have hb := hC κ' hκ' s ⟨hs0.le, hs1⟩ P hP
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos)]
  calc (wordFactor (s ^ 2) s w)⁻¹ * ‖edgeWordK w GK ((κ', s), P)‖ ≤ 1 * (C * s) :=
        mul_le_mul hle hb (norm_nonneg _) zero_le_one
    _ = C * s := one_mul _

end xc

/-! ## The bridge with the compared points given directly

On W3b's sheets the true and frozen curve data are functions of the box variable `Δ` (indexed by
the own point and the box size, not by `s = √δ`), so the comparison is stated for arbitrary
differentiable maps `p, pf` into the rescaled curve box. -/

section pts

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- **Slice bridge.** For a jointly `C^∞` family vanishing at `s = 0` and a compact convex `Kc`:
`‖G(s, p u) - G(s, pf u)‖ ≤ C s ‖p u - pf u‖` and the derivative of `u ↦ G(s, p u) - G(s, pf u)`
is `≤ C s (‖p u - pf u‖ ‖Dp u‖ + ‖Dp u - Dpf u‖)`, for all differentiable `p, pf` with values in
`Kc` at `u`. -/
theorem slice_bridge {O : Set (ℝ × E)} {G : ℝ × E → F} (hO : IsOpen O)
    (hG : ContDiffOn ℝ ∞ G O) (hG0 : ∀ P, ((0 : ℝ), P) ∈ O → G (0, P) = 0) {Kc : Set E}
    (hKc : IsCompact Kc) (hKcv : Convex ℝ Kc) {s₀ : ℝ} (hsub : Icc 0 s₀ ×ˢ Kc ⊆ O) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ Icc 0 s₀, ∀ (p pf : E' → E) (u : E'), p u ∈ Kc → pf u ∈ Kc →
      DifferentiableAt ℝ p u → DifferentiableAt ℝ pf u →
      ‖G (s, p u) - G (s, pf u)‖ ≤ C * s * ‖p u - pf u‖ ∧
      ‖fderiv ℝ (fun u' => G (s, p u') - G (s, pf u')) u‖ ≤
        C * s * (‖p u - pf u‖ * ‖fderiv ℝ p u‖ + ‖fderiv ℝ p u - fderiv ℝ pf u‖) := by
  obtain ⟨C, hC, b⟩ := slice_bounds hO hG hG0 hKc hsub
  refine ⟨C, hC, fun s hs p pf u hp hpf hdp hdpf => ?_⟩
  set f : E → F := fun P => G (s, P)
  have hfd : ∀ P ∈ Kc, DifferentiableAt ℝ f P := fun P hP =>
    differentiableAt_slice hO hG (hsub ⟨hs, hP⟩)
  have hfb : ∀ P ∈ Kc, ‖fderiv ℝ f P‖ ≤ C * s := fun P hP => (b s hs P hP).2.1
  have hgd : ∀ P ∈ Kc, DifferentiableAt ℝ (fun P => fderiv ℝ f P) P := fun P hP =>
    (differentiableAt_slice hO (contDiffOn_pD hO hG) (hsub ⟨hs, hP⟩)).congr_of_eventuallyEq
      (fderiv_slice_eventuallyEq hO hG (hsub ⟨hs, hP⟩))
  have hgb : ∀ P ∈ Kc, ‖fderiv ℝ (fun P => fderiv ℝ f P) P‖ ≤ C * s := fun P hP =>
    (b s hs P hP).2.2
  have hD1 : ‖f (p u) - f (pf u)‖ ≤ C * s * ‖p u - pf u‖ :=
    hKcv.norm_image_sub_le_of_norm_fderiv_le hfd hfb hpf hp
  have hD2 : ‖fderiv ℝ f (p u) - fderiv ℝ f (pf u)‖ ≤ C * s * ‖p u - pf u‖ :=
    hKcv.norm_image_sub_le_of_norm_fderiv_le hgd hgb hpf hp
  refine ⟨hD1, ?_⟩
  have hc1 : HasFDerivAt (fun u' => f (p u')) ((fderiv ℝ f (p u)).comp (fderiv ℝ p u)) u := by
    have := (hfd _ hp).hasFDerivAt.comp u hdp.hasFDerivAt
    exact this
  have hc2 : HasFDerivAt (fun u' => f (pf u')) ((fderiv ℝ f (pf u)).comp (fderiv ℝ pf u)) u := by
    have := (hfd _ hpf).hasFDerivAt.comp u hdpf.hasFDerivAt
    exact this
  have hd : HasFDerivAt (fun u' => f (p u') - f (pf u'))
      ((fderiv ℝ f (p u)).comp (fderiv ℝ p u) - (fderiv ℝ f (pf u)).comp (fderiv ℝ pf u)) u :=
    hc1.sub hc2
  change ‖fderiv ℝ (fun u' => f (p u') - f (pf u')) u‖ ≤ _
  rw [hd.fderiv]
  have hsplit : (fderiv ℝ f (p u)).comp (fderiv ℝ p u) - (fderiv ℝ f (pf u)).comp (fderiv ℝ pf u)
      = (fderiv ℝ f (p u) - fderiv ℝ f (pf u)).comp (fderiv ℝ p u) +
        (fderiv ℝ f (pf u)).comp (fderiv ℝ p u - fderiv ℝ pf u) := by
    ext v; simp
  rw [hsplit]
  have hB := hfb _ hpf
  calc ‖(fderiv ℝ f (p u) - fderiv ℝ f (pf u)).comp (fderiv ℝ p u) +
        (fderiv ℝ f (pf u)).comp (fderiv ℝ p u - fderiv ℝ pf u)‖
      ≤ ‖fderiv ℝ f (p u) - fderiv ℝ f (pf u)‖ * ‖fderiv ℝ p u‖ +
          ‖fderiv ℝ f (pf u)‖ * ‖fderiv ℝ p u - fderiv ℝ pf u‖ :=
        (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _))
    _ ≤ C * s * ‖p u - pf u‖ * ‖fderiv ℝ p u‖ + C * s * ‖fderiv ℝ p u - fderiv ℝ pf u‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hD2 (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
    _ = C * s * (‖p u - pf u‖ * ‖fderiv ℝ p u‖ + ‖fderiv ℝ p u - fderiv ℝ pf u‖) := by ring

/-- **Weight bridge with the compared points given directly** (W3b's sheets). For `δ = s²`,
`s ∈ (0, s₀]`, rescaled curve points `p u, pf u` in a compact convex `Kc ⊆ curveBox`:
the curve weights `a_δ` at `scaleS s (p u)` and `scaleS s (pf u)` differ by `≤ C s ‖p u - pf u‖`,
and the derivative in `u` of the difference is `≤ C s (‖p - pf‖ ‖Dp‖ + ‖Dp - Dpf‖)`. -/
theorem curve_bridge_pts [CompleteSpace Q] (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀)
    (hW : ContDiff ℝ ∞ (fun z : Coord Q × ℝ => W z.1 z.2)) (w₀ : F) (hW0 : ∀ p, W p 0 = w₀)
    {Kc : Set (Coord Q)} (hKc : IsCompact Kc) (hKcv : Convex ℝ Kc)
    (hKcB : Kc ⊆ curveBox Uq Λ₀) {s₀ : ℝ} (hs₀ : s₀ < sC r₀ t₁ κ Λ₀) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ Ioc 0 s₀, ∀ (p pf : E' → Coord Q) (u : E'), p u ∈ Kc → pf u ∈ Kc →
      DifferentiableAt ℝ p u → DifferentiableAt ℝ pf u →
      ‖(W (scaleS s (p u)) (exitTime α (s ^ 2) (scaleS s (p u))) - w₀) -
          (W (scaleS s (pf u)) (exitTime α (s ^ 2) (scaleS s (pf u))) - w₀)‖ ≤
        C * s * ‖p u - pf u‖ ∧
      ‖fderiv ℝ (fun u' => (W (scaleS s (p u')) (exitTime α (s ^ 2) (scaleS s (p u'))) - w₀) -
          (W (scaleS s (pf u')) (exitTime α (s ^ 2) (scaleS s (pf u'))) - w₀)) u‖ ≤
        C * s * (‖p u - pf u‖ * ‖fderiv ℝ p u‖ + ‖fderiv ℝ p u - fderiv ℝ pf u‖) := by
  have hm := sC_pos h hΛ
  have hsubC : Icc 0 s₀ ×ˢ Kc ⊆ curveDom Uq r₀ t₁ κ Λ₀ := fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hKcB hz.2⟩
  obtain ⟨C, hC, b⟩ := slice_bridge (E := Coord Q) (F := F) (E' := E')
    (isOpen_curveDom (Λ₀ := Λ₀) h) (contDiffOn_curveG h hΛ hW w₀) (fun P _ => curveG_zero hW0 P)
    hKc hKcv hsubC
  refine ⟨C, hC, fun s hs p pf u hp hpf hdp hdpf => ?_⟩
  have hsC : s ∈ Ioo 0 (sC r₀ t₁ κ Λ₀) := ⟨hs.1, by linarith [hs.2]⟩
  have hbox : IsOpen (curveBox Uq Λ₀) := by
    have h1 : IsOpen {P : Coord Q | |P.1| < 1} := isOpen_lt (by fun_prop) continuous_const
    have h2 : IsOpen {P : Coord Q | P.2.1 ∈ Uq} := h.isOpen.preimage (by fun_prop)
    have h3 : IsOpen {P : Coord Q | |P.2.2| < Λ₀ + 1} := isOpen_lt (by fun_prop) continuous_const
    exact h1.inter (h2.inter h3)
  have e1 : ∀ᶠ u' in 𝓝 u, p u' ∈ curveBox Uq Λ₀ :=
    hdp.continuousAt.preimage_mem_nhds (hbox.mem_nhds (hKcB hp))
  have e2 : ∀ᶠ u' in 𝓝 u, pf u' ∈ curveBox Uq Λ₀ :=
    hdpf.continuousAt.preimage_mem_nhds (hbox.mem_nhds (hKcB hpf))
  have he : (fun u' => (W (scaleS s (p u')) (exitTime α (s ^ 2) (scaleS s (p u'))) - w₀) -
      (W (scaleS s (pf u')) (exitTime α (s ^ 2) (scaleS s (pf u'))) - w₀)) =ᶠ[𝓝 u]
      fun u' => curveG α κ Λ₀ W w₀ (s, p u') - curveG α κ Λ₀ W w₀ (s, pf u') := by
    filter_upwards [e1, e2] with u' h1 h2
    rw [curveWeight_eq_curveG h hΛ w₀ hsC h1, curveWeight_eq_curveG h hΛ w₀ hsC h2]
  obtain ⟨b1, b2⟩ := b s (Ioc_subset_Icc_self hs) p pf u hp hpf hdp hdpf
  refine ⟨?_, ?_⟩
  · rw [he.eq_of_nhds]; exact b1
  · rw [he.fderiv_eq]; exact b2

end pts

end MathlibExt.Analysis.Scattering.SUVLaunchPullback3D
