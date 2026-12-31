/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Exit times and weights in edge derivatives (SUV Lemmas `lemma:tau`, `lemma:A`) (W1b)

Stefanov–Uhlmann–Vasy (Ann. of Math. 194 (2021), §7.2) work in coordinates `(x, y, λ, ω)` near a
point of a hypersurface: `x` a level function, `λ` the `x`-component of the velocity, `(y, ω)` the
remaining position and direction. We write `p = (x, q, λ)` with `q = (y, ω)` in a normed space `Q`.
Their weights are measured in `C^k_sc`: suprema of up to `k` *edge derivatives*
`x ∂ₓ, ∂_y, x ∂_λ, ∂_ω` (their eq. `edge-derivs`), here `EdgeOp` and `edgeWord`.

## The reduction used throughout

With `scaleCLE c (X, q, Λ) = (c X, q, c Λ)` every edge operator commutes with the scaling
(`edgeWord_comp_scale`, an identity, no smoothness needed). SUV's region
`{|x| ≤ δ/2, |λ| ≤ C δ}` is the image under `scaleCLE δ` of a fixed box, so a `C^k_sc` bound
uniform in `δ = s²` follows once `f ∘ scaleCLE s² = G(s, ·)` with `G` jointly `C^∞` in `(s, P)`
on an open set (`edgeWord_bound_of_rescaled`), and the bound is `≤ C s = C √δ` when
`G(0, ·) = 0` (`edgeWord_bound_of_rescaled_zero`).

## Main results

* `edgeWord_comp_scale`, `edgeWord_bound_of_rescaled`, `edgeWord_bound_of_rescaled_zero`.

## References

* P. Stefanov, G. Uhlmann, A. Vasy, *Local and global boundary rigidity and the geodesic X-ray
  transform in the normal gauge*, Ann. of Math. 194 (2021), 1–95; arXiv 1702.03638.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace MathlibExt.Analysis.Scattering.SUVEdgeExitTime3D

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- SUV coordinates `p = (x, q, λ)`: level `x`, the remaining variables `q = (y, ω)`, and the
normal velocity component `λ`. -/
abbrev Coord (Q : Type*) := ℝ × Q × ℝ

/-- The edge vector fields of SUV eq. `edge-derivs`: `x ∂ₓ`, `x ∂_λ`, and `∂_q` in a direction. -/
inductive EdgeOp (Q : Type*) where
  | x : EdgeOp Q
  | lam : EdgeOp Q
  | q (v : Q) : EdgeOp Q

namespace EdgeOp

/-- The coordinate direction of an edge operator. -/
def dir : EdgeOp Q → Coord Q
  | x => (1, 0, 0)
  | lam => (0, 0, 1)
  | q v => (0, v, 0)

/-- The coefficient of an edge operator: `x` for `x ∂ₓ` and `x ∂_λ`, `1` for `∂_q`. -/
def coef : EdgeOp Q → Coord Q → ℝ
  | x => fun p => p.1
  | lam => fun p => p.1
  | q _ => fun _ => 1

/-- The plain (non-edge) operator with the same direction: `∂ₓ`, `∂_λ`, `∂_q`. Only used to state
that the plain version of the estimates fails. -/
def plainCoef : EdgeOp Q → Coord Q → ℝ := fun _ _ => 1

end EdgeOp

/-- One edge derivative: `(o f)(p) = coef(p) • Df(p)(dir)`. -/
def edgeApply (o : EdgeOp Q) (f : Coord Q → F) (p : Coord Q) : F :=
  o.coef p • fderiv ℝ f p o.dir

/-- A word of edge derivatives, applied right to left. `C^k_sc` is the supremum over words of
length `≤ k`. -/
def edgeWord : List (EdgeOp Q) → (Coord Q → F) → Coord Q → F
  | [], f => f
  | o :: w, f => edgeApply o (edgeWord w f)

/-- The scaling `(X, q, Λ) ↦ (c X, q, c Λ)` (used with `c = δ = s²`). -/
def scaleCLE (c : ℝ) (hc : c ≠ 0) : Coord Q ≃L[ℝ] Coord Q :=
  (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc)).prodCongr
    ((ContinuousLinearEquiv.refl ℝ Q).prodCongr
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc)))

@[simp] lemma scaleCLE_apply (c : ℝ) (hc : c ≠ 0) (p : Coord Q) :
    scaleCLE c hc p = (p.1 * c, p.2.1, p.2.2 * c) := rfl

/-- The scaling as a plain function (no nonvanishing proof needed in statements). -/
def scale (c : ℝ) (p : Coord Q) : Coord Q := (p.1 * c, p.2.1, p.2.2 * c)

lemma scale_eq (c : ℝ) (hc : c ≠ 0) : (scale c : Coord Q → Coord Q) = scaleCLE c hc := rfl

lemma scaleCLE_dir (c : ℝ) (hc : c ≠ 0) (o : EdgeOp Q) {p : Coord Q} :
    o.coef p • (scaleCLE (Q := Q) c hc : Coord Q →L[ℝ] Coord Q) o.dir =
      o.coef (scaleCLE (Q := Q) c hc p) • o.dir := by
  cases o <;> simp [EdgeOp.coef, EdgeOp.dir, smul_eq_mul, Prod.smul_mk]

/-- Every edge operator commutes with the scaling. -/
lemma edgeApply_comp_scale (c : ℝ) (hc : c ≠ 0) (o : EdgeOp Q) (f : Coord Q → F) :
    edgeApply o (f ∘ scaleCLE c hc) = edgeApply o f ∘ scaleCLE c hc := by
  funext p
  simp only [edgeApply, Function.comp_apply, (scaleCLE (Q := Q) c hc).comp_right_fderiv,
    ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.map_smul, ← ContinuousLinearEquiv.coe_coe, scaleCLE_dir,
    ContinuousLinearMap.map_smul]
  rfl

/-- Every edge word commutes with the scaling (an identity; no smoothness of `f` is needed). -/
theorem edgeWord_comp_scale (c : ℝ) (hc : c ≠ 0) (w : List (EdgeOp Q)) (f : Coord Q → F) :
    edgeWord w (f ∘ scaleCLE c hc) = edgeWord w f ∘ scaleCLE c hc := by
  induction w with
  | nil => rfl
  | cons o w ih => simp only [edgeWord, ih, edgeApply_comp_scale]

/-- Edge words are local: functions that agree on an open set have the same edge words there. -/
lemma edgeWord_eqOn {U : Set (Coord Q)} (hU : IsOpen U) {f g : Coord Q → F} (h : EqOn f g U)
    (w : List (EdgeOp Q)) : EqOn (edgeWord w f) (edgeWord w g) U := by
  induction w with
  | nil => exact h
  | cons o w ih =>
    intro p hp
    simp only [edgeWord, edgeApply]
    rw [Filter.EventuallyEq.fderiv_eq (eventually_of_mem (hU.mem_nhds hp) ih)]

/-! ### Edge words of a family, in the joint variables -/

/-- The edge word of `P ↦ G (s, P)`, written as a function of the joint variable `(s, P)`. -/
def edgeWordJ : List (EdgeOp Q) → (ℝ × Coord Q → F) → ℝ × Coord Q → F
  | [], G => G
  | o :: w, G => fun z => o.coef z.2 • fderiv ℝ (edgeWordJ w G) z (0, o.dir)

lemma contDiffOn_edgeWordJ {O : Set (ℝ × Coord Q)} (hO : IsOpen O) {G : ℝ × Coord Q → F}
    (hG : ContDiffOn ℝ ∞ G O) (w : List (EdgeOp Q)) : ContDiffOn ℝ ∞ (edgeWordJ w G) O := by
  induction w with
  | nil => exact hG
  | cons o w ih =>
    have hc : ContDiff ℝ ∞ (fun z : ℝ × Coord Q => o.coef z.2) := by
      cases o
      · exact contDiff_fst.comp contDiff_snd
      · exact contDiff_fst.comp contDiff_snd
      · exact contDiff_const
    have hd : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (edgeWordJ w G) z) O :=
      ih.fderiv_of_isOpen hO (by simp)
    exact hc.contDiffOn.smul (hd.clm_apply contDiffOn_const)

/-- On the open set `O`, the edge word of the slice `G (s, ·)` is the joint edge word. -/
lemma edgeWord_slice_eq {O : Set (ℝ × Coord Q)} (hO : IsOpen O) {G : ℝ × Coord Q → F}
    (hG : ContDiffOn ℝ ∞ G O) (w : List (EdgeOp Q)) {s : ℝ} {P : Coord Q} (hz : (s, P) ∈ O) :
    edgeWord w (fun P' => G (s, P')) P = edgeWordJ w G (s, P) := by
  induction w generalizing P with
  | nil => rfl
  | cons o w ih =>
    simp only [edgeWord, edgeWordJ, edgeApply]
    congr 1
    have hopen : IsOpen {P' : Coord Q | (s, P') ∈ O} :=
      hO.preimage (continuous_const.prodMk continuous_id)
    have heq : (fun P' => edgeWord w (fun P' => G (s, P')) P') =ᶠ[𝓝 P]
        fun P' => edgeWordJ w G (s, P') :=
      eventually_of_mem (hopen.mem_nhds hz) fun P' hP' => ih hP'
    rw [heq.fderiv_eq]
    have hdiff : DifferentiableAt ℝ (edgeWordJ w G) (s, P) :=
      ((contDiffOn_edgeWordJ hO hG w).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have hcomp : HasFDerivAt (fun P' => edgeWordJ w G (s, P'))
        ((fderiv ℝ (edgeWordJ w G) (s, P)).comp (ContinuousLinearMap.inr ℝ ℝ (Coord Q))) P :=
      hdiff.hasFDerivAt.comp P ((hasFDerivAt_const s P).prodMk (hasFDerivAt_id P))
    rw [hcomp.fderiv]
    rfl

/-- The exact identity behind the rescaled bounds: the edge word of `f` at a scaled point is the
joint edge word of the rescaled family. -/
lemma edgeWord_rescaled_eq {O : Set (ℝ × Coord Q)} (hO : IsOpen O) {G : ℝ × Coord Q → F}
    (hG : ContDiffOn ℝ ∞ G O) (w : List (EdgeOp Q)) {s : ℝ} (hs : s ≠ 0) (f : Coord Q → F)
    (hf : ∀ P, (s, P) ∈ O → f (scale (s ^ 2) P) = G (s, P)) {P : Coord Q} (hz : (s, P) ∈ O) :
    edgeWord w f (scale (s ^ 2) P) = edgeWordJ w G (s, P) := by
  have hc : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have hopen : IsOpen {P' : Coord Q | (s, P') ∈ O} :=
    hO.preimage (continuous_const.prodMk continuous_id)
  have hEq : EqOn (f ∘ scaleCLE (s ^ 2) hc) (fun P' => G (s, P')) {P' | (s, P') ∈ O} :=
    fun P' hP' => hf P' hP'
  rw [scale_eq _ hc, ← Function.comp_apply (f := edgeWord w f), ← edgeWord_comp_scale,
    edgeWord_eqOn hopen hEq w hz, edgeWord_slice_eq hO hG w hz]

/-- **Rescaled bound.** If `f ∘ scale(s²) = G(s, ·)` near a compact box `K`, for each
`s ∈ (0, s₀]`, and `G` is jointly `C^∞` on an open set containing `[0, s₀] × K`, then every edge
word of `f` is bounded on `scale(s²) K` uniformly in `s`. -/
theorem edgeWord_bound_of_rescaled {O : Set (ℝ × Coord Q)} (hO : IsOpen O)
    {G : ℝ × Coord Q → F} (hG : ContDiffOn ℝ ∞ G O) {K : Set (Coord Q)} (hK : IsCompact K)
    {s₀ : ℝ} (hsub : Icc 0 s₀ ×ˢ K ⊆ O) (w : List (EdgeOp Q)) :
    ∃ C, ∀ s ∈ Ioc 0 s₀, ∀ (f : Coord Q → F),
      (∀ P, (s, P) ∈ O → f (scale (s ^ 2) P) = G (s, P)) →
      ∀ P ∈ K, ‖edgeWord w f (scale (s ^ 2) P)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    ((contDiffOn_edgeWordJ hO hG w).continuousOn.mono hsub)
  refine ⟨C, fun s hs f hf P hP => ?_⟩
  have hz : (s, P) ∈ O := hsub ⟨Ioc_subset_Icc_self hs, hP⟩
  rw [edgeWord_rescaled_eq hO hG w hs.1.ne' f hf hz]
  exact hC _ ⟨Ioc_subset_Icc_self hs, hP⟩

lemma edgeWord_zero (w : List (EdgeOp Q)) : edgeWord w (fun _ : Coord Q => (0 : F)) = 0 := by
  induction w with
  | nil => rfl
  | cons o w ih =>
    funext p
    simp only [edgeWord, edgeApply, ih]
    simp

/-- **Rescaled bound, vanishing at `s = 0`.** If moreover `G (0, ·) = 0`, every edge word of `f` is
`≤ C s = C √δ` on `scale(s²) K`. -/
theorem edgeWord_bound_of_rescaled_zero {O : Set (ℝ × Coord Q)} (hO : IsOpen O)
    {G : ℝ × Coord Q → F} (hG : ContDiffOn ℝ ∞ G O) (hG0 : ∀ P, (0, P) ∈ O → G (0, P) = 0)
    {K : Set (Coord Q)} (hK : IsCompact K) {s₀ : ℝ} (hsub : Icc 0 s₀ ×ˢ K ⊆ O)
    (w : List (EdgeOp Q)) :
    ∃ C, ∀ s ∈ Ioc 0 s₀, ∀ (f : Coord Q → F),
      (∀ P, (s, P) ∈ O → f (scale (s ^ 2) P) = G (s, P)) →
      ∀ P ∈ K, ‖edgeWord w f (scale (s ^ 2) P)‖ ≤ C * s := by
  set h := edgeWordJ w G
  have hh : ContDiffOn ℝ ∞ h O := contDiffOn_edgeWordJ hO hG w
  have hD : ContinuousOn (fun z => fderiv ℝ h z (1, 0)) O :=
    ((hh.fderiv_of_isOpen (m := ∞) hO (by simp)).clm_apply contDiffOn_const).continuousOn
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn (hD.mono hsub)
  have hopen0 : IsOpen {P' : Coord Q | ((0 : ℝ), P') ∈ O} :=
    hO.preimage (continuous_const.prodMk continuous_id)
  have h0 : ∀ P, ((0 : ℝ), P) ∈ O → h (0, P) = 0 := by
    intro P hP
    change edgeWordJ w G (0, P) = 0
    rw [← edgeWord_slice_eq hO hG w hP,
      edgeWord_eqOn hopen0 (g := fun _ => (0 : F)) (fun P' hP' => hG0 P' hP') w hP,
      edgeWord_zero]
    rfl
  refine ⟨C, fun s hs f hf P hP => ?_⟩
  have hz : (s, P) ∈ O := hsub ⟨Ioc_subset_Icc_self hs, hP⟩
  rw [edgeWord_rescaled_eq hO hG w hs.1.ne' f hf hz]
  have hmem : ∀ t ∈ Icc 0 s, (t, P) ∈ Icc 0 s₀ ×ˢ K := fun t ht =>
    ⟨⟨ht.1, ht.2.trans hs.2⟩, hP⟩
  have hderiv : ∀ t ∈ Icc 0 s, HasDerivWithinAt (fun t => h (t, P))
      (fderiv ℝ h (t, P) (1, 0)) (Icc 0 s) t := by
    intro t ht
    have hdiff : DifferentiableAt ℝ h (t, P) :=
      (hh.contDiffAt (hO.mem_nhds (hsub (hmem t ht)))).differentiableAt (by simp)
    have hp : HasDerivAt (fun t : ℝ => (t, P)) ((1 : ℝ), (0 : Coord Q)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t P)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt t hp).hasDerivWithinAt
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hderiv
    (fun t ht => hC _ (hmem t (Ico_subset_Icc_self ht))) s ⟨hs.1.le, le_rfl⟩
  rw [h0 P (hsub ⟨⟨le_rfl, hs.1.le.trans hs.2⟩, hP⟩), sub_zero, sub_zero] at hmv
  exact hmv

/-! ### The exit time (SUV Lemma `lemma:tau`) -/

/-- SUV eq. `geod-form`: the level function along the bicharacteristic from `p = (x, q, λ)`,
`x + λ t + t² α(p, t)` (SUV write `α t² + t³ Γ⁽¹⁾`; here both are in `α`). -/
def geodX (α : Coord Q → ℝ → ℝ) (p : Coord Q) (t : ℝ) : ℝ :=
  p.1 + p.2.2 * t + t ^ 2 * α p t

/-- The exit time to the level `δ`: the first `t > 0` with `geodX α p t = δ`. -/
def exitTime (α : Coord Q → ℝ → ℝ) (δ : ℝ) (p : Coord Q) : ℝ :=
  sInf {t | 0 < t ∧ geodX α p t = δ}

/-- The region where the hypotheses on `α` are asked for. -/
def InRegion (Uq : Set Q) (r₀ : ℝ) (p : Coord Q) : Prop :=
  |p.1| ≤ r₀ ∧ p.2.1 ∈ Uq ∧ |p.2.2| ≤ r₀

/-- Hypotheses of SUV Lemma `lemma:tau` on the curve `geodX α`: smoothness, the convexity margin
`κ ≤ α` (strict convexity of the levels of `x`, SUV: `α(x, y, 0, ω) > 0`) and strict convexity in
`t`, on the region `|x|, |λ| ≤ r₀`, `q ∈ Uq`, `|t| ≤ t₁`. The chart owner builds them from the
foliation margin; `α` may be any smooth extension off the region. -/
structure ExitTimeHyp (α : Coord Q → ℝ → ℝ) (Uq : Set Q) (r₀ t₁ κ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (fun z : Coord Q × ℝ => α z.1 z.2)
  isOpen : IsOpen Uq
  r₀_pos : 0 < r₀
  t₁_pos : 0 < t₁
  κ_pos : 0 < κ
  lower : ∀ p, InRegion Uq r₀ p → ∀ t, |t| ≤ t₁ → κ ≤ α p t
  convex : ∀ p, InRegion Uq r₀ p → StrictConvexOn ℝ (Icc (-t₁) t₁) (geodX α p)

/-- The rescaled exit equation `H(s, P, T) = X - 1 + s Λ T + T² α(scale(s²) P, s T)`; for `s ≠ 0`,
`geodX α (scale(s²) P) (s T) = s² (1 + H)` (`geodX_scale`). -/
def exitEqn (α : Coord Q → ℝ → ℝ) (z : (ℝ × Coord Q) × ℝ) : ℝ :=
  z.1.2.1 - 1 + z.1.1 * z.1.2.2.2 * z.2 + z.2 ^ 2 * α (scale (z.1.1 ^ 2) z.1.2) (z.1.1 * z.2)

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
lemma geodX_scale (α : Coord Q → ℝ → ℝ) (s T : ℝ) (P : Coord Q) :
    geodX α (scale (s ^ 2) P) (s * T) = s ^ 2 + s ^ 2 * exitEqn α ((s, P), T) := by
  simp only [geodX, exitEqn, scale]
  ring

/-- The open box of rescaled points: `|X| < 3/4`, `q ∈ Uq`, `|Λ| < Λ₀ + 1`. -/
def boxOpen (Uq : Set Q) (Λ₀ : ℝ) : Set (Coord Q) :=
  {P | |P.1| < 3 / 4 ∧ P.2.1 ∈ Uq ∧ |P.2.2| < Λ₀ + 1}

/-- The compact box of SUV's region: `|X| ≤ 1/2`, `q ∈ Kq`, `|Λ| ≤ Λ₀`. -/
def boxClosed (Kq : Set Q) (Λ₀ : ℝ) : Set (Coord Q) :=
  Icc (-(1 / 2)) (1 / 2) ×ˢ Kq ×ˢ Icc (-Λ₀) Λ₀

omit [NormedSpace ℝ Q] in
lemma isOpen_boxOpen {Uq : Set Q} (hU : IsOpen Uq) (Λ₀ : ℝ) : IsOpen (boxOpen Uq Λ₀) := by
  refine (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    ((hU.preimage (continuous_fst.comp continuous_snd)).inter
      (isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_snd)) continuous_const))

omit [NormedSpace ℝ Q] in
lemma isCompact_boxClosed {Kq : Set Q} (hK : IsCompact Kq) (Λ₀ : ℝ) :
    IsCompact (boxClosed Kq Λ₀) :=
  isCompact_Icc.prod (hK.prod isCompact_Icc)

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
lemma boxClosed_subset {Kq Uq : Set Q} (h : Kq ⊆ Uq) {Λ₀ : ℝ} :
    boxClosed Kq Λ₀ ⊆ boxOpen Uq Λ₀ := by
  rintro ⟨X, q, Λ⟩ ⟨hX, hq, hΛ⟩
  refine ⟨?_, h hq, ?_⟩
  · rw [abs_lt]; constructor <;> linarith [hX.1, hX.2]
  · rw [abs_lt]; constructor <;> linarith [hΛ.1, hΛ.2]

/-- The time window `T ∈ [0, Tm]` of the rescaled equation. -/
def Tm (κ : ℝ) : ℝ := 4 / κ + 1

/-- The admissible range of `s = √δ`. -/
def sMax (r₀ t₁ κ Λ₀ : ℝ) : ℝ :=
  min 1 (min (t₁ / Tm κ) (min (r₀ / (Λ₀ + 1)) (1 / ((Λ₀ + 1) * Tm κ))))

section exit

variable {α : Coord Q → ℝ → ℝ} {Uq : Set Q} {r₀ t₁ κ Λ₀ : ℝ}

lemma Tm_pos (hκ : 0 < κ) : 0 < Tm κ := by unfold Tm; positivity

lemma sMax_pos (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) : 0 < sMax r₀ t₁ κ Λ₀ := by
  have := Tm_pos h.κ_pos
  have := h.r₀_pos
  have := h.t₁_pos
  have : 0 < Λ₀ + 1 := by linarith
  unfold sMax
  refine lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))

lemma contDiff_scale_pair : ContDiff ℝ ∞ (fun z : (ℝ × Coord Q) × ℝ =>
    (scale (z.1.1 ^ 2) z.1.2, z.1.1 * z.2)) := by
  simp only [scale]
  fun_prop

lemma contDiff_exitEqn (h : ExitTimeHyp α Uq r₀ t₁ κ) : ContDiff ℝ ∞ (exitEqn α) := by
  have hα : ContDiff ℝ ∞ (fun z : (ℝ × Coord Q) × ℝ =>
      α (scale (z.1.1 ^ 2) z.1.2) (z.1.1 * z.2)) :=
    h.smooth.comp contDiff_scale_pair
  have h1 : ContDiff ℝ ∞ (fun z : (ℝ × Coord Q) × ℝ => z.1.2.1 - 1 + z.1.1 * z.1.2.2.2 * z.2) := by
    fun_prop
  have h2 : ContDiff ℝ ∞ (fun z : (ℝ × Coord Q) × ℝ => z.2 ^ 2) := by fun_prop
  exact h1.add (h2.mul hα)

/-- Rescaled points with `|s| < sMax`, `|T| ≤ Tm` land in the hypothesis region. -/
lemma scaled_mem (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) {s : ℝ} {P : Coord Q}
    (hs : |s| < sMax r₀ t₁ κ Λ₀) (hP : P ∈ boxOpen Uq Λ₀) {T : ℝ} (hT : |T| ≤ Tm κ) :
    InRegion Uq r₀ (scale (s ^ 2) P) ∧ |s * T| ≤ t₁ := by
  have hTm := Tm_pos h.κ_pos
  have h1 : |s| ≤ 1 := hs.le.trans (min_le_left _ _)
  have h2 : |s| ≤ t₁ / Tm κ := hs.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : |s| ≤ r₀ / (Λ₀ + 1) :=
    hs.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hss : s ^ 2 ≤ |s| := by
    rw [← sq_abs]; nlinarith [abs_nonneg s]
  have hs2 : s ^ 2 * (Λ₀ + 1) ≤ r₀ := by
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < Λ₀ + 1)).1 h3
    nlinarith [sq_nonneg s]
  obtain ⟨hX, hq, hL⟩ := hP
  refine ⟨⟨?_, hq, ?_⟩, ?_⟩
  · simp only [scale, abs_mul, abs_pow, sq_abs]
    nlinarith [abs_nonneg P.1, sq_nonneg s]
  · simp only [scale, abs_mul, abs_pow, sq_abs]
    nlinarith [abs_nonneg P.2.2, sq_nonneg s]
  · rw [abs_mul]
    calc |s| * |T| ≤ (t₁ / Tm κ) * Tm κ :=
          mul_le_mul h2 hT (abs_nonneg _) (div_nonneg h.t₁_pos.le hTm.le)
      _ = t₁ := by field_simp

/-- The rescaled open set `O = (-sMax, sMax) × boxOpen`. -/
def exitDom (Uq : Set Q) (r₀ t₁ κ Λ₀ : ℝ) : Set (ℝ × Coord Q) :=
  Ioo (-sMax r₀ t₁ κ Λ₀) (sMax r₀ t₁ κ Λ₀) ×ˢ boxOpen Uq Λ₀

lemma isOpen_exitDom (h : ExitTimeHyp α Uq r₀ t₁ κ) : IsOpen (exitDom Uq r₀ t₁ κ Λ₀) :=
  isOpen_Ioo.prod (isOpen_boxOpen h.isOpen Λ₀)

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
lemma abs_lt_of_mem_exitDom {z : ℝ × Coord Q} (hz : z ∈ exitDom Uq r₀ t₁ κ Λ₀) :
    |z.1| < sMax r₀ t₁ κ Λ₀ := abs_lt.2 hz.1

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
lemma exitEqn_zero_neg {z : ℝ × Coord Q} (hz : z ∈ exitDom Uq r₀ t₁ κ Λ₀) :
    exitEqn α (z, 0) < 0 := by
  have := (abs_lt.1 hz.2.1).2
  simp only [exitEqn]
  simp
  linarith

lemma exitEqn_Tm_pos (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) {z : ℝ × Coord Q}
    (hz : z ∈ exitDom Uq r₀ t₁ κ Λ₀) : 0 < exitEqn α (z, Tm κ) := by
  have hκ := h.κ_pos
  have hTm := Tm_pos hκ
  have hs := abs_lt_of_mem_exitDom hz
  obtain ⟨hreg, ht⟩ := scaled_mem h hΛ hs hz.2 (T := Tm κ) (by rw [abs_of_pos hTm])
  have hα := h.lower _ hreg _ ht
  have hX := (abs_lt.1 hz.2.1).1
  have hL : |z.2.2.2| < Λ₀ + 1 := hz.2.2.2
  have h4 : |z.1| ≤ 1 / ((Λ₀ + 1) * Tm κ) :=
    hs.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsl : |z.1 * z.2.2.2 * Tm κ| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_of_pos hTm]
    have : |z.1| * ((Λ₀ + 1) * Tm κ) ≤ 1 := by
      rwa [le_div_iff₀ (by positivity)] at h4
    nlinarith [abs_nonneg z.1, abs_nonneg z.2.2.2]
  have hk : 8 ≤ κ * Tm κ ^ 2 := by
    unfold Tm
    have : κ * (4 / κ + 1) ^ 2 = 16 / κ + 8 + κ := by field_simp; ring
    rw [this]; have : 0 < 16 / κ := by positivity
    linarith
  have hsl' := (abs_le.1 hsl).1
  simp only [exitEqn]
  nlinarith [sq_nonneg (Tm κ)]

/-- For `z ∈ O`, the rescaled equation is strictly convex in `T ∈ [0, Tm]`. -/
lemma strictConvexOn_exitEqn (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) {z : ℝ × Coord Q}
    (hz : z ∈ exitDom Uq r₀ t₁ κ Λ₀) :
    StrictConvexOn ℝ (Icc 0 (Tm κ)) (fun T => exitEqn α (z, T)) := by
  have hTm := Tm_pos h.κ_pos
  have hs := abs_lt_of_mem_exitDom hz
  have hT : ∀ T ∈ Icc 0 (Tm κ), |T| ≤ Tm κ := fun T hT => by rw [abs_of_nonneg hT.1]; exact hT.2
  refine ⟨convex_Icc _ _, fun x hx y hy hxy a b ha hb hab => ?_⟩
  obtain ⟨s, P⟩ := z
  rcases eq_or_ne s 0 with rfl | hs0
  · obtain ⟨hreg, -⟩ := scaled_mem h hΛ hs hz.2 (T := 0) (by simp only [abs_zero]; positivity)
    have hα := h.lower _ hreg 0 (by simp only [abs_zero]; exact h.t₁_pos.le)
    simp only [exitEqn, zero_mul, add_zero, smul_eq_mul]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hα ⊢
    have hb' : b = 1 - a := by linarith
    subst hb'
    have hxy' : 0 < (x - y) ^ 2 := by positivity [sub_ne_zero.2 hxy]
    have : 0 < a * (1 - a) * (x - y) ^ 2 * α (scale 0 P) 0 := by
      have : 0 < α (scale 0 P) 0 := h.κ_pos.trans_le hα
      have : 0 < 1 - a := by linarith
      positivity
    nlinarith
  · obtain ⟨hreg, hx'⟩ := scaled_mem h hΛ hs hz.2 (hT x hx)
    obtain ⟨-, hy'⟩ := scaled_mem h hΛ hs hz.2 (hT y hy)
    have hc := (h.convex _ hreg).2 (abs_le.1 hx') (abs_le.1 hy')
      (fun he => hxy (mul_left_cancel₀ hs0 he)) ha hb hab
    have ex : ∀ T, exitEqn α ((s, P), T) =
        (geodX α (scale (s ^ 2) P) (s * T) - s ^ 2) / s ^ 2 := by
      intro T; rw [geodX_scale]; field_simp; ring
    simp only [ex, smul_eq_mul] at hc ⊢
    have hmul : s * (a * x + b * y) = a * (s * x) + b * (s * y) := by ring
    rw [hmul]
    have hs2 : 0 < s ^ 2 := by positivity
    rw [div_lt_iff₀ hs2]
    have e1 : a * ((geodX α (scale (s ^ 2) P) (s * x) - s ^ 2) / s ^ 2) +
        b * ((geodX α (scale (s ^ 2) P) (s * y) - s ^ 2) / s ^ 2) =
        (a * geodX α (scale (s ^ 2) P) (s * x) + b * geodX α (scale (s ^ 2) P) (s * y) -
          s ^ 2) / s ^ 2 := by
      field_simp; linear_combination (-(s ^ 2)) * hab
    rw [e1, div_mul_cancel₀ _ hs2.ne']
    linarith

/-- The rescaled exit time: the root of `exitEqn` in `(0, Tm]`. -/
def rootE (α : Coord Q → ℝ → ℝ) (κ : ℝ) (z : ℝ × Coord Q) : ℝ :=
  sInf {T | T ∈ Ioc 0 (Tm κ) ∧ exitEqn α (z, T) = 0}

lemma continuous_exitEqn_slice (h : ExitTimeHyp α Uq r₀ t₁ κ) (z : ℝ × Coord Q) :
    Continuous (fun T => exitEqn α (z, T)) :=
  (contDiff_exitEqn h).continuous.comp (continuous_const.prodMk continuous_id)

/-- A strictly convex function negative at `0` has at most one zero in `(0, b]`. -/
lemma root_unique_of_convex {f : ℝ → ℝ} {b : ℝ} (hf : StrictConvexOn ℝ (Icc 0 b) f)
    (h0 : f 0 < 0) {T₁ T₂ : ℝ} (h₁ : T₁ ∈ Ioc 0 b) (h₂ : T₂ ∈ Ioc 0 b) (e₁ : f T₁ = 0)
    (e₂ : f T₂ = 0) : T₁ = T₂ := by
  by_contra hne
  wlog hlt : T₁ < T₂ generalizing T₁ T₂
  · exact this h₂ h₁ e₂ e₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hT2 : 0 < T₂ := h₂.1
  have ha : 0 < 1 - T₁ / T₂ := by rw [sub_pos, div_lt_one hT2]; exact hlt
  have hb : 0 < T₁ / T₂ := div_pos h₁.1 hT2
  have hc := hf.2 (x := 0) (y := T₂) ⟨le_rfl, hT2.le.trans h₂.2⟩ (Ioc_subset_Icc_self h₂)
    hT2.ne ha hb (by ring)
  have hx : (1 - T₁ / T₂) • (0 : ℝ) + (T₁ / T₂) • T₂ = T₁ := by
    simp only [smul_eq_mul, mul_zero, zero_add]; field_simp
  rw [hx, e₁, e₂, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hc
  nlinarith

/-- The root of the rescaled equation, its uniqueness, and the sign before it. -/
lemma rootE_spec (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) {z : ℝ × Coord Q}
    (hz : z ∈ exitDom Uq r₀ t₁ κ Λ₀) :
    rootE α κ z ∈ Ioo 0 (Tm κ) ∧ exitEqn α (z, rootE α κ z) = 0 ∧
      (∀ T ∈ Ioc 0 (Tm κ), exitEqn α (z, T) = 0 → T = rootE α κ z) ∧
      ∀ T ∈ Ico 0 (rootE α κ z), exitEqn α (z, T) < 0 := by
  have hTm := Tm_pos h.κ_pos
  have hcont := (continuous_exitEqn_slice h z).continuousOn (s := Icc 0 (Tm κ))
  have h0 := exitEqn_zero_neg (α := α) hz
  have hT := exitEqn_Tm_pos h hΛ hz
  have hconv := strictConvexOn_exitEqn h hΛ hz
  obtain ⟨T₀, hT₀, e₀⟩ := intermediate_value_Ioo hTm.le hcont ⟨h0, hT⟩
  have huniq : ∀ T ∈ Ioc 0 (Tm κ), exitEqn α (z, T) = 0 → T = T₀ := fun T hT' e =>
    root_unique_of_convex hconv h0 hT' (Ioo_subset_Ioc_self hT₀) e e₀
  have hset : {T | T ∈ Ioc 0 (Tm κ) ∧ exitEqn α (z, T) = 0} = {T₀} := by
    ext T
    simp only [mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ => huniq T h1 h2, fun e => e ▸ ⟨Ioo_subset_Ioc_self hT₀, e₀⟩⟩
  have hroot : rootE α κ z = T₀ := by rw [rootE, hset, csInf_singleton]
  rw [hroot]
  refine ⟨hT₀, e₀, huniq, fun T hT' => ?_⟩
  rcases eq_or_lt_of_le hT'.1 with rfl | hpos
  · exact h0
  by_contra hge
  replace hge := not_lt.1 hge
  rcases eq_or_lt_of_le hge with e | hlt
  · exact absurd (huniq T ⟨hpos, hT'.2.le.trans hT₀.2.le⟩ e.symm) hT'.2.ne
  · obtain ⟨T₁, hT₁, e₁⟩ := intermediate_value_Ioo hpos.le
      ((continuous_exitEqn_slice h z).continuousOn) ⟨h0, hlt⟩
    have := huniq T₁ ⟨hT₁.1, hT₁.2.le.trans (hT'.2.le.trans hT₀.2.le)⟩ e₁
    linarith [hT₁.2, hT'.2]

/-- The partial derivative of `exitEqn` in `T` at the root is positive (strict convexity). -/
lemma exitEqn_deriv_pos (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) {z : ℝ × Coord Q}
    (hz : z ∈ exitDom Uq r₀ t₁ κ Λ₀) :
    0 < (fderiv ℝ (exitEqn α) (z, rootE α κ z) ∘L
      ContinuousLinearMap.inr ℝ (ℝ × Coord Q) ℝ) 1 := by
  obtain ⟨hE, e, -, -⟩ := rootE_spec h hΛ hz
  have hdiff : DifferentiableAt ℝ (exitEqn α) (z, rootE α κ z) :=
    (contDiff_exitEqn h).differentiable (by simp) _
  have hp : HasDerivAt (fun T : ℝ => (z, T)) ((0 : ℝ × Coord Q), (1 : ℝ)) (rootE α κ z) :=
    HasDerivAt.prodMk (hasDerivAt_const _ z) (hasDerivAt_id _)
  have hd : HasDerivAt (fun T => exitEqn α (z, T))
      ((fderiv ℝ (exitEqn α) (z, rootE α κ z) ∘L
        ContinuousLinearMap.inr ℝ (ℝ × Coord Q) ℝ) 1) (rootE α κ z) := by
    have := hdiff.hasFDerivAt.comp_hasDerivAt (rootE α κ z) hp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    exact this
  have hsl := (strictConvexOn_exitEqn h hΛ hz).slope_lt_of_hasDerivAt
    (x := 0) ⟨le_rfl, (Tm_pos h.κ_pos).le⟩ ⟨hE.1.le, hE.2.le⟩ hE.1 hd
  have h0 := exitEqn_zero_neg (α := α) hz
  rw [slope_def_field, e] at hsl
  have : 0 < (0 - exitEqn α (z, 0)) / (rootE α κ z - 0) :=
    div_pos (by linarith) (by linarith [hE.1])
  linarith

lemma isInvertible_of_ne_zero {L : ℝ →L[ℝ] ℝ} (hL : L 1 ≠ 0) : L.IsInvertible := by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (L 1) hL), ?_⟩
  ext
  simp

/-- **SUV Lemma `lemma:tau`, smoothness.** The rescaled exit time is `C^∞` on the open set
`exitDom` (implicit function theorem at each point, glued by uniqueness of the root). -/
theorem contDiffOn_rootE [CompleteSpace Q] (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) :
    ContDiffOn ℝ ∞ (rootE α κ) (exitDom Uq r₀ t₁ κ Λ₀) := by
  intro z hz
  set u : (ℝ × Coord Q) × ℝ := (z, rootE α κ z)
  have cdf : ContDiffAt ℝ ∞ (exitEqn α) u := (contDiff_exitEqn h).contDiffAt
  have pn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have if₂ := isInvertible_of_ne_zero (exitEqn_deriv_pos h hΛ hz).ne'
  obtain ⟨hE, e, -, -⟩ := rootE_spec h hΛ hz
  have hψ := cdf.contDiffAt_implicitFunction pn if₂
  have hself : cdf.implicitFunction pn if₂ z = rootE α κ z :=
    cdf.implicitFunction_apply_self pn if₂
  have hev := cdf.eventually_apply_implicitFunction pn if₂
  have hin : ∀ᶠ z' in 𝓝 z, cdf.implicitFunction pn if₂ z' ∈ Ioo 0 (Tm κ) :=
    hψ.continuousAt.eventually_mem (by rw [hself]; exact isOpen_Ioo.mem_nhds hE)
  have hdom : ∀ᶠ z' in 𝓝 z, z' ∈ exitDom Uq r₀ t₁ κ Λ₀ := (isOpen_exitDom h).mem_nhds hz
  have heq : rootE α κ =ᶠ[𝓝 z] cdf.implicitFunction pn if₂ := by
    filter_upwards [hev, hin, hdom] with z' h1 h2 h3
    have h1' : exitEqn α (z', cdf.implicitFunction pn if₂ z') = 0 := by
      rw [h1]; exact e
    exact ((rootE_spec h hΛ h3).2.2.1 _ (Ioo_subset_Ioc_self h2) h1').symm
  exact (hψ.congr_of_eventuallyEq heq).contDiffWithinAt

/-- **SUV Lemma `lemma:tau`.** For `δ = s²`, `0 < s < sMax`, the exit time from the scaled point
`scale(δ) P` is `s · rootE(s, P)`: the curve reaches the level `δ` at that time and stays strictly
below `δ` before it. (SUV: `τ = √(δ - x) τ̃(√(δ - x), y, λ/√(δ - x), ω)`; here `x = δ X`,
`√(δ - x) = s √(1 - X)`.) -/
theorem exitTime_scale (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) {s : ℝ}
    (hs : s ∈ Ioo 0 (sMax r₀ t₁ κ Λ₀)) {P : Coord Q} (hP : P ∈ boxOpen Uq Λ₀) :
    exitTime α (s ^ 2) (scale (s ^ 2) P) = s * rootE α κ (s, P) ∧
      geodX α (scale (s ^ 2) P) (s * rootE α κ (s, P)) = s ^ 2 ∧
      ∀ t ∈ Ico 0 (s * rootE α κ (s, P)), geodX α (scale (s ^ 2) P) t < s ^ 2 := by
  have hz : (s, P) ∈ exitDom Uq r₀ t₁ κ Λ₀ := ⟨⟨by linarith [hs.1, sMax_pos h hΛ], hs.2⟩, hP⟩
  obtain ⟨hE, e, -, hneg⟩ := rootE_spec h hΛ hz
  have hs0 : 0 < s := hs.1
  have hgE : geodX α (scale (s ^ 2) P) (s * rootE α κ (s, P)) = s ^ 2 := by
    rw [geodX_scale, e, mul_zero, add_zero]
  have hbefore : ∀ t ∈ Ico 0 (s * rootE α κ (s, P)), geodX α (scale (s ^ 2) P) t < s ^ 2 := by
    intro t ht
    have ht' : t / s ∈ Ico 0 (rootE α κ (s, P)) :=
      ⟨div_nonneg ht.1 hs0.le, by rw [div_lt_iff₀ hs0]; linarith [ht.2]⟩
    have := hneg _ ht'
    have hg := geodX_scale α s (t / s) P
    rw [mul_div_cancel₀ _ hs0.ne'] at hg
    rw [hg]
    have : s ^ 2 * exitEqn α ((s, P), t / s) < 0 := mul_neg_of_pos_of_neg (by positivity) this
    linarith
  refine ⟨?_, hgE, hbefore⟩
  apply IsLeast.csInf_eq
  refine ⟨⟨mul_pos hs0 hE.1, hgE⟩, fun t ⟨ht0, ht⟩ => ?_⟩
  by_contra hlt
  replace hlt := not_le.1 hlt
  exact (hbefore t ⟨ht0.le, hlt⟩).ne ht

/-! ### Weights (SUV Lemma `lemma:A`) -/

/-- SUV's region `{|x| ≤ δ/2, q ∈ Kq, |λ| ≤ Λ₀ δ}` (Lemma `lemma:tau`: `|x| ≤ δ/2`, `|λ| ≤ C δ`). -/
def SUVRegion (Kq : Set Q) (Λ₀ δ : ℝ) (p : Coord Q) : Prop :=
  |p.1| ≤ δ / 2 ∧ p.2.1 ∈ Kq ∧ |p.2.2| ≤ Λ₀ * δ

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
lemma suvRegion_eq_scale {Kq : Set Q} {Λ₀ δ : ℝ} (hδ : 0 < δ) {p : Coord Q}
    (hp : SUVRegion Kq Λ₀ δ p) :
    ∃ P ∈ boxClosed Kq Λ₀, scale (Real.sqrt δ ^ 2) P = p := by
  have hs : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
  refine ⟨(p.1 / δ, p.2.1, p.2.2 / δ), ⟨?_, hp.2.1, ?_⟩, ?_⟩
  · have := hp.1
    rw [abs_le] at this
    constructor
    · rw [le_div_iff₀ hδ]; linarith
    · rw [div_le_iff₀ hδ]; linarith
  · have := hp.2.2
    rw [abs_le] at this
    constructor
    · rw [le_div_iff₀ hδ]; linarith
    · rw [div_le_iff₀ hδ]; linarith
  · rw [hs]
    simp only [scale]
    rw [div_mul_cancel₀ _ hδ.ne', div_mul_cancel₀ _ hδ.ne']

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
/-- Transfer of a rescaled bound to SUV's region: `‖·‖ ≤ C sᵐ` on `scale(s²) K` for `s ∈ (0, s₁]`
becomes `‖·‖ ≤ C (√δ)ᵐ` on `SUVRegion` for `δ ∈ (0, s₁²]`. -/
lemma bound_on_suvRegion {Kq : Set Q} {Λ₀ s₁ C : ℝ} (hs₁ : 0 ≤ s₁) (m : ℕ)
    (g : ℝ → Coord Q → ℝ)
    (hb : ∀ s ∈ Ioc 0 s₁, ∀ P ∈ boxClosed Kq Λ₀, g (s ^ 2) (scale (s ^ 2) P) ≤ C * s ^ m) :
    ∀ δ ∈ Ioc 0 (s₁ ^ 2), ∀ p, SUVRegion Kq Λ₀ δ p → g δ p ≤ C * Real.sqrt δ ^ m := by
  intro δ hδ p hp
  obtain ⟨P, hP, rfl⟩ := suvRegion_eq_scale hδ.1 hp
  have hs : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.1.le
  have hsqrt : Real.sqrt δ ∈ Ioc 0 s₁ := by
    refine ⟨Real.sqrt_pos.2 hδ.1, ?_⟩
    have := Real.sqrt_le_sqrt hδ.2
    rwa [Real.sqrt_sq hs₁] at this
  have := hb _ hsqrt P hP
  rw [hs] at this ⊢
  exact this

variable [CompleteSpace Q]

/-- The joint rescaled weight `W(scale(s²) P, s · rootE(s, P))`. -/
lemma contDiffOn_rescaled_weight (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀)
    {W : Coord Q → ℝ → F} (hW : ContDiff ℝ ∞ (fun z : Coord Q × ℝ => W z.1 z.2)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Coord Q => W (scale (z.1 ^ 2) z.2) (z.1 * rootE α κ z))
      (exitDom Uq r₀ t₁ κ Λ₀) := by
  have hsc : ContDiff ℝ ∞ (fun z : ℝ × Coord Q => scale (z.1 ^ 2) z.2) := by
    simp only [scale]; fun_prop
  exact hW.comp_contDiffOn (hsc.contDiffOn.prodMk
    (contDiff_fst.contDiffOn.mul (contDiffOn_rootE h hΛ)))

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace Q] in
lemma rescaled_weight_eq (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) (W : Coord Q → ℝ → F)
    {s : ℝ} (hs : s ∈ Ioc 0 (sMax r₀ t₁ κ Λ₀ / 2)) :
    ∀ P, (s, P) ∈ exitDom Uq r₀ t₁ κ Λ₀ →
      W (scale (s ^ 2) P) (exitTime α (s ^ 2) (scale (s ^ 2) P)) =
        W (scale ((s, P).1 ^ 2) (s, P).2) ((s, P).1 * rootE α κ (s, P)) := by
  intro P hP
  have := sMax_pos h hΛ
  rw [(exitTime_scale h hΛ ⟨hs.1, by linarith [hs.2]⟩ hP.2).1]

omit [CompleteSpace Q] in
lemma sub_box_exitDom (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) {Kq : Set Q}
    (hKU : Kq ⊆ Uq) :
    Icc 0 (sMax r₀ t₁ κ Λ₀ / 2) ×ˢ boxClosed Kq Λ₀ ⊆ exitDom Uq r₀ t₁ κ Λ₀ := by
  have := sMax_pos h hΛ
  rintro ⟨s, P⟩ ⟨hs, hP⟩
  exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, boxClosed_subset hKU hP⟩

/-- **SUV Lemma `lemma:A`, the `A`-weight.** If `W(p, t)` is `C^∞` with `W(p, 0) = w₀` (for SUV's
`A`, `w₀ = -½ δ`), then `a_δ(p) = W(p, τ_δ(p))` with `τ_δ = exitTime α δ` satisfies, for every
edge word `w`: `‖w (a_δ - w₀)‖ ≤ C √δ` on SUV's region, uniformly in `δ ∈ (0, δ₁]`. -/
theorem weight_edge_bound_sqrt (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) {Kq : Set Q}
    (hKq : IsCompact Kq) (hKU : Kq ⊆ Uq) {W : Coord Q → ℝ → F}
    (hW : ContDiff ℝ ∞ (fun z : Coord Q × ℝ => W z.1 z.2)) (w₀ : F) (hW0 : ∀ p, W p 0 = w₀)
    (w : List (EdgeOp Q)) :
    ∃ δ₁ > 0, ∃ C, ∀ δ ∈ Ioc 0 δ₁, ∀ p, SUVRegion Kq Λ₀ δ p →
      ‖edgeWord w (fun p => W p (exitTime α δ p) - w₀) p‖ ≤ C * Real.sqrt δ := by
  set O := exitDom Uq r₀ t₁ κ Λ₀
  set G : ℝ × Coord Q → F := fun z => W (scale (z.1 ^ 2) z.2) (z.1 * rootE α κ z) - w₀
  have hG : ContDiffOn ℝ ∞ G O := (contDiffOn_rescaled_weight h hΛ hW).sub contDiffOn_const
  have hG0 : ∀ P, ((0 : ℝ), P) ∈ O → G (0, P) = 0 := fun P _ => by simp [G, hW0]
  obtain ⟨C, hC⟩ := edgeWord_bound_of_rescaled_zero (isOpen_exitDom h) hG hG0
    (isCompact_boxClosed hKq Λ₀) (sub_box_exitDom h hΛ hKU) w
  refine ⟨(sMax r₀ t₁ κ Λ₀ / 2) ^ 2, by have := sMax_pos h hΛ; positivity, C, ?_⟩
  have := bound_on_suvRegion (Kq := Kq) (Λ₀ := Λ₀) (C := C) (s₁ := sMax r₀ t₁ κ Λ₀ / 2)
    (by have := sMax_pos h hΛ; positivity) 1
    (fun δ p => ‖edgeWord w (fun p => W p (exitTime α δ p) - w₀) p‖) (fun s hs P hP => by
      rw [pow_one]
      refine hC s hs _ (fun P' hP' => ?_) P hP
      simp only [G]
      rw [rescaled_weight_eq h hΛ W hs P' hP'])
  simpa using this

/-- **SUV Lemma `lemma:A`, the `B`-weight.** For any `C^∞` `W`, `b_δ(p) = W(p, τ_δ(p))` has every
edge word bounded on SUV's region uniformly in `δ ∈ (0, δ₁]`. -/
theorem weight_edge_bound (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) {Kq : Set Q}
    (hKq : IsCompact Kq) (hKU : Kq ⊆ Uq) {W : Coord Q → ℝ → F}
    (hW : ContDiff ℝ ∞ (fun z : Coord Q × ℝ => W z.1 z.2)) (w : List (EdgeOp Q)) :
    ∃ δ₁ > 0, ∃ C, ∀ δ ∈ Ioc 0 δ₁, ∀ p, SUVRegion Kq Λ₀ δ p →
      ‖edgeWord w (fun p => W p (exitTime α δ p)) p‖ ≤ C := by
  set O := exitDom Uq r₀ t₁ κ Λ₀
  set G : ℝ × Coord Q → F := fun z => W (scale (z.1 ^ 2) z.2) (z.1 * rootE α κ z)
  obtain ⟨C, hC⟩ := edgeWord_bound_of_rescaled (isOpen_exitDom h)
    (contDiffOn_rescaled_weight h hΛ hW) (isCompact_boxClosed hKq Λ₀)
    (sub_box_exitDom h hΛ hKU) w
  refine ⟨(sMax r₀ t₁ κ Λ₀ / 2) ^ 2, by have := sMax_pos h hΛ; positivity, C, ?_⟩
  have := bound_on_suvRegion (Kq := Kq) (Λ₀ := Λ₀) (C := C) (s₁ := sMax r₀ t₁ κ Λ₀ / 2)
    (by have := sMax_pos h hΛ; positivity) 0
    (fun δ p => ‖edgeWord w (fun p => W p (exitTime α δ p)) p‖) (fun s hs P hP => by
      rw [pow_zero, mul_one]
      exact hC s hs _ (fun P' hP' => rescaled_weight_eq h hΛ W hs P' hP') P hP)
  simpa using this

/-- **SUV Lemma `lemma:tau`, edge form** (`τ = O(√δ)` in `C^k_sc`, used in SUV's proof of
`lemma:A`): every edge word of the exit time is `≤ C √δ` on SUV's region. -/
theorem exitTime_edge_bound (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) {Kq : Set Q}
    (hKq : IsCompact Kq) (hKU : Kq ⊆ Uq) (w : List (EdgeOp Q)) :
    ∃ δ₁ > 0, ∃ C, ∀ δ ∈ Ioc 0 δ₁, ∀ p, SUVRegion Kq Λ₀ δ p →
      ‖edgeWord w (exitTime α δ) p‖ ≤ C * Real.sqrt δ := by
  have := weight_edge_bound_sqrt h hΛ hKq hKU (W := fun _ t => t)
    (by fun_prop) (0 : ℝ) (fun _ => rfl) w
  simpa using this

/-! ## The flow property `τ(Z s) = ℓ - s` -/

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
/-- **Flow property of the exit time.** Let `P s` be the coordinates of the points of one curve,
`geodX α (P s)` its `x`-coordinate seen from `P s` (cocycle `x_{P s}(t) = x_{P 0}(s + t)`, the
geodesic flow property). If `ℓ` is the first positive time with `x_{P 0}(ℓ) = δ`, then
`exitTime α δ (P s) = ℓ - s` for `0 ≤ s < ℓ`. -/
theorem exitTime_flow {α : Coord Q → ℝ → ℝ} {δ ℓ s : ℝ} {P : ℝ → Coord Q}
    (hcoc : ∀ t, 0 < t → geodX α (P s) t = geodX α (P 0) (s + t))
    (hroot : geodX α (P 0) ℓ = δ)
    (hbefore : ∀ t ∈ Ioo 0 ℓ, geodX α (P 0) t ≠ δ) (hs : 0 ≤ s) (hsℓ : s < ℓ) :
    exitTime α δ (P s) = ℓ - s := by
  apply IsLeast.csInf_eq
  refine ⟨⟨by linarith, ?_⟩, fun t ⟨ht0, ht⟩ => ?_⟩
  · rw [hcoc _ (by linarith)]
    convert hroot using 2
    ring
  · rw [hcoc t ht0] at ht
    by_contra hlt
    exact hbefore (s + t) ⟨by linarith, by linarith⟩ ht

omit [CompleteSpace Q] in
/-- On SUV's region the exit time is attained: it is positive, `x = δ` there, and `x < δ` before. -/
lemma exitTime_root_of_suvRegion (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) {Kq : Set Q}
    (hKU : Kq ⊆ Uq) {δ : ℝ} (hδ : δ ∈ Ioc 0 ((sMax r₀ t₁ κ Λ₀ / 2) ^ 2)) {p : Coord Q}
    (hp : SUVRegion Kq Λ₀ δ p) :
    0 < exitTime α δ p ∧ geodX α p (exitTime α δ p) = δ ∧
      ∀ t ∈ Ico 0 (exitTime α δ p), geodX α p t < δ := by
  obtain ⟨P, hP, rfl⟩ := suvRegion_eq_scale hδ.1 hp
  have hm := sMax_pos h hΛ
  set s := Real.sqrt δ with hsdef
  have hδs : δ = s ^ 2 := (Real.sq_sqrt hδ.1.le).symm
  have hs0 : 0 < s := Real.sqrt_pos.2 hδ.1
  have hs1 : s ≤ sMax r₀ t₁ κ Λ₀ / 2 := by
    have := Real.sqrt_le_sqrt hδ.2
    rwa [Real.sqrt_sq (by positivity)] at this
  have hP' := boxClosed_subset hKU hP
  have hz : (s, P) ∈ exitDom Uq r₀ t₁ κ Λ₀ := ⟨⟨by linarith, by linarith⟩, hP'⟩
  obtain ⟨he, hg, hb⟩ := exitTime_scale h hΛ ⟨hs0, by linarith⟩ hP'
  rw [hδs, he]
  exact ⟨mul_pos hs0 (rootE_spec h hΛ hz).1.1, hg, hb⟩

omit [CompleteSpace Q] in
/-- **SUV's flow property on the region**: if the curve starts in SUV's region (`δ ≤ δ₁`), then
`exitTime α δ (P s) = exitTime α δ (P 0) - s` along it, for `0 ≤ s < ℓ := exitTime α δ (P 0)`. -/
theorem exitTime_flow_of_suvRegion (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) {Kq : Set Q}
    (hKU : Kq ⊆ Uq) {δ : ℝ} (hδ : δ ∈ Ioc 0 ((sMax r₀ t₁ κ Λ₀ / 2) ^ 2)) {P : ℝ → Coord Q}
    (hp : SUVRegion Kq Λ₀ δ (P 0))
    (hcoc : ∀ s ∈ Ico 0 (exitTime α δ (P 0)), ∀ t, 0 < t →
      geodX α (P s) t = geodX α (P 0) (s + t)) :
    ∀ s ∈ Ico 0 (exitTime α δ (P 0)), exitTime α δ (P s) = exitTime α δ (P 0) - s := by
  intro s hs
  obtain ⟨-, hroot, hb⟩ := exitTime_root_of_suvRegion h hΛ hKU hδ hp
  exact exitTime_flow (hcoc s hs) hroot (fun t ht => (hb t ⟨ht.1.le, ht.2⟩).ne) hs.1 hs.2

omit [CompleteSpace Q] [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- The weight read at the exit time along the curve is the weight at `ℓ - s` (the form that
`suv_identity_u`'s integrand uses). -/
theorem weight_flow (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) {Kq : Set Q}
    (hKU : Kq ⊆ Uq) {δ : ℝ} (hδ : δ ∈ Ioc 0 ((sMax r₀ t₁ κ Λ₀ / 2) ^ 2)) {P : ℝ → Coord Q}
    (hp : SUVRegion Kq Λ₀ δ (P 0))
    (hcoc : ∀ s ∈ Ico 0 (exitTime α δ (P 0)), ∀ t, 0 < t →
      geodX α (P s) t = geodX α (P 0) (s + t)) (W : Coord Q → ℝ → F) :
    ∀ s ∈ Ico 0 (exitTime α δ (P 0)),
      W (P s) (exitTime α δ (P s)) = W (P s) (exitTime α δ (P 0) - s) := by
  intro s hs
  rw [exitTime_flow_of_suvRegion h hΛ hKU hδ hp hcoc s hs]

end exit

end MathlibExt.Analysis.Scattering.SUVEdgeExitTime3D
