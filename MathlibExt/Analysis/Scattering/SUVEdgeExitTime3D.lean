/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv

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

end MathlibExt.Analysis.Scattering.SUVEdgeExitTime3D
