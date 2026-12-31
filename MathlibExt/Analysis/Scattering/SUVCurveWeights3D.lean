/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SUVEdgeExitTime3D

/-!
# Weights on the curve region (W5b)

Along a curve launched in SUV's region the velocity component grows to `λ ~ √δ`, so the weights
are read on the curve region, rescaled by `(X, q, Λ) ↦ (a X, q, b Λ)` with `a = δ`, `b = √δ`.
Under such an anisotropic scaling the edge operators no longer commute exactly: `x ∂_λ` picks up
the factor `b / a` (`edgeApply_comp_scaleAB`), so an edge word picks up `(b / a) ^ (#λ-letters)`
(`edgeWord_comp_scaleAB`). For `a = s²`, `b = s` this is `s⁻¹` per letter on the rescaled side,
i.e. `edgeWord w f (S P) = s ^ #λ • edgeWord w (f ∘ S) P`: a gain, not a loss.

Credit: P. Stefanov, G. Uhlmann, A. Vasy, Ann. of Math. 194 (2021), §7.2 and the proof of
`thm:X-ray-weights` (the chain-rule step).
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff
open MathlibExt.Analysis.Scattering.SUVEdgeExitTime3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.SUVCurveWeights3D

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The anisotropic scaling `(X, q, Λ) ↦ (a X, q, b Λ)`. -/
def scaleAB (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : Coord Q ≃L[ℝ] Coord Q :=
  (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 a ha)).prodCongr
    ((ContinuousLinearEquiv.refl ℝ Q).prodCongr
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 b hb)))

@[simp] lemma scaleAB_apply (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (p : Coord Q) :
    scaleAB a b ha hb p = (p.1 * a, p.2.1, p.2.2 * b) := rfl

/-- The factor an edge operator picks up under `scaleAB a b`: `b / a` for `x ∂_λ`, else `1`. -/
def factor (a b : ℝ) : EdgeOp Q → ℝ
  | .x => 1
  | .lam => b / a
  | .q _ => 1

/-- The factor of a word: the product of the letters' factors. -/
def wordFactor (a b : ℝ) : List (EdgeOp Q) → ℝ
  | [] => 1
  | o :: w => factor a b o * wordFactor a b w

lemma scaleAB_dir (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (o : EdgeOp Q) {p : Coord Q} :
    o.coef p • (scaleAB (Q := Q) a b ha hb : Coord Q →L[ℝ] Coord Q) o.dir =
      factor a b o • o.coef (scaleAB (Q := Q) a b ha hb p) • o.dir := by
  cases o with
  | x => simp [EdgeOp.coef, EdgeOp.dir, factor, Prod.smul_mk, mul_comm]
  | lam =>
    simp only [EdgeOp.coef, EdgeOp.dir, factor, ContinuousLinearEquiv.coe_coe, scaleAB_apply,
      Prod.smul_mk, smul_eq_mul, zero_mul, mul_zero, smul_zero, Prod.mk.injEq, true_and]
    field_simp
  | q v => simp [EdgeOp.coef, EdgeOp.dir, factor]

/-- One edge operator under the anisotropic scaling. -/
lemma edgeApply_comp_scaleAB (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (o : EdgeOp Q)
    (f : Coord Q → F) :
    edgeApply o (f ∘ scaleAB a b ha hb) = factor a b o • (edgeApply o f ∘ scaleAB a b ha hb) := by
  funext p
  simp only [edgeApply, Function.comp_apply, (scaleAB (Q := Q) a b ha hb).comp_right_fderiv,
    ContinuousLinearMap.comp_apply, Pi.smul_apply]
  rw [← ContinuousLinearMap.map_smul, ← ContinuousLinearEquiv.coe_coe, scaleAB_dir,
    ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, smul_smul, smul_smul]
  rfl

lemma edgeApply_smul (o : EdgeOp Q) (c : ℝ) (f : Coord Q → F) :
    edgeApply o (c • f) = c • edgeApply o f := by
  funext p
  simp only [edgeApply, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
    smul_comm (o.coef p) c]

/-- **Edge words under the anisotropic scaling**: `w (f ∘ S) = (b/a)^{#λ} • (w f) ∘ S`. -/
theorem edgeWord_comp_scaleAB (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (w : List (EdgeOp Q))
    (f : Coord Q → F) :
    edgeWord w (f ∘ scaleAB a b ha hb) = wordFactor a b w • (edgeWord w f ∘ scaleAB a b ha hb) := by
  induction w with
  | nil => simp [edgeWord, wordFactor]
  | cons o w ih =>
    simp only [edgeWord, ih, edgeApply_smul, edgeApply_comp_scaleAB, wordFactor, smul_smul]
    rw [mul_comm]

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
/-- For `a = s²`, `b = s` the word factor is `s⁻¹` per `λ`-letter, so it is `s⁻ⁿ` with
`n ≤ |w|`; we only need that `wordFactor a b w` is nonzero and that its inverse is `≤ 1` in size
when `0 < s ≤ 1`. -/
lemma wordFactor_sq (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (w : List (EdgeOp Q)) :
    0 < wordFactor (s ^ 2) s w ∧ (wordFactor (s ^ 2) s w)⁻¹ ≤ 1 := by
  induction w with
  | nil => simp [wordFactor]
  | cons o w ih =>
    obtain ⟨h0, h1⟩ := ih
    have hf : 0 < factor (s ^ 2) s o ∧ (factor (s ^ 2) s o)⁻¹ ≤ 1 := by
      cases o with
      | x => simp [factor]
      | lam =>
        simp only [factor]
        have : s / s ^ 2 = s⁻¹ := by field_simp
        rw [this, inv_inv]
        exact ⟨inv_pos.2 hs, hs1⟩
      | q v => simp [factor]
    refine ⟨mul_pos hf.1 h0, ?_⟩
    simp only [wordFactor, mul_inv]
    calc (factor (s ^ 2) s o)⁻¹ * (wordFactor (s ^ 2) s w)⁻¹ ≤ 1 * 1 :=
          mul_le_mul hf.2 h1 (by positivity) zero_le_one
      _ = 1 := one_mul 1

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
lemma wordFactor_ne_zero {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (w : List (EdgeOp Q)) :
    wordFactor a b w ≠ 0 := by
  induction w with
  | nil => simp [wordFactor]
  | cons o w ih =>
    refine mul_ne_zero ?_ ih
    cases o <;> simp [factor, ha, hb]

/-! ## The generic smooth root -/

/-- Hypotheses for a smooth simple root in `T ∈ (0, Tm)`: `H` smooth, `H(z, 0) < 0 < H(z, Tm)`
and `H(z, ·)` strictly convex on `[0, Tm]`, for `z` in the open set `O`. -/
structure RootSetup (H : (ℝ × Coord Q) × ℝ → ℝ) (O : Set (ℝ × Coord Q)) (Tm : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ H
  isOpen : IsOpen O
  Tm_pos : 0 < Tm
  zero_neg : ∀ z ∈ O, H (z, 0) < 0
  top_pos : ∀ z ∈ O, 0 < H (z, Tm)
  convex : ∀ z ∈ O, StrictConvexOn ℝ (Icc 0 Tm) (fun T => H (z, T))

/-- The root of `H(z, ·)` in `(0, Tm]`. -/
def rootG (H : (ℝ × Coord Q) × ℝ → ℝ) (Tm : ℝ) (z : ℝ × Coord Q) : ℝ :=
  sInf {T | T ∈ Ioc 0 Tm ∧ H (z, T) = 0}

section root

variable {H : (ℝ × Coord Q) × ℝ → ℝ} {O : Set (ℝ × Coord Q)} {Tm : ℝ}

lemma RootSetup.cont_slice (hR : RootSetup H O Tm) (z : ℝ × Coord Q) :
    Continuous (fun T => H (z, T)) :=
  hR.smooth.continuous.comp (continuous_const.prodMk continuous_id)

lemma RootSetup.spec (hR : RootSetup H O Tm) {z : ℝ × Coord Q} (hz : z ∈ O) :
    rootG H Tm z ∈ Ioo 0 Tm ∧ H (z, rootG H Tm z) = 0 ∧
      (∀ T ∈ Ioc 0 Tm, H (z, T) = 0 → T = rootG H Tm z) ∧
      ∀ T ∈ Ico 0 (rootG H Tm z), H (z, T) < 0 := by
  have hTm := hR.Tm_pos
  have h0 := hR.zero_neg z hz
  have hT := hR.top_pos z hz
  have hconv := hR.convex z hz
  obtain ⟨T₀, hT₀, e₀⟩ := intermediate_value_Ioo hTm.le (hR.cont_slice z).continuousOn ⟨h0, hT⟩
  have huniq : ∀ T ∈ Ioc 0 Tm, H (z, T) = 0 → T = T₀ := fun T hT' e =>
    root_unique_of_convex hconv h0 hT' (Ioo_subset_Ioc_self hT₀) e e₀
  have hset : {T | T ∈ Ioc 0 Tm ∧ H (z, T) = 0} = {T₀} := by
    ext T
    simp only [mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ => huniq T h1 h2, fun e => e ▸ ⟨Ioo_subset_Ioc_self hT₀, e₀⟩⟩
  have hroot : rootG H Tm z = T₀ := by rw [rootG, hset, csInf_singleton]
  rw [hroot]
  refine ⟨hT₀, e₀, huniq, fun T hT' => ?_⟩
  rcases eq_or_lt_of_le hT'.1 with rfl | hpos
  · exact h0
  by_contra hge
  replace hge := not_lt.1 hge
  rcases eq_or_lt_of_le hge with e | hlt
  · exact absurd (huniq T ⟨hpos, hT'.2.le.trans hT₀.2.le⟩ e.symm) hT'.2.ne
  · obtain ⟨T₁, hT₁, e₁⟩ := intermediate_value_Ioo hpos.le
      (hR.cont_slice z).continuousOn ⟨h0, hlt⟩
    have := huniq T₁ ⟨hT₁.1, hT₁.2.le.trans (hT'.2.le.trans hT₀.2.le)⟩ e₁
    linarith [hT₁.2, hT'.2]

lemma RootSetup.deriv_pos (hR : RootSetup H O Tm) {z : ℝ × Coord Q} (hz : z ∈ O) :
    0 < (fderiv ℝ H (z, rootG H Tm z) ∘L ContinuousLinearMap.inr ℝ (ℝ × Coord Q) ℝ) 1 := by
  obtain ⟨hE, e, -, -⟩ := hR.spec hz
  have hdiff : DifferentiableAt ℝ H (z, rootG H Tm z) := hR.smooth.differentiable (by simp) _
  have hp : HasDerivAt (fun T : ℝ => (z, T)) ((0 : ℝ × Coord Q), (1 : ℝ)) (rootG H Tm z) :=
    HasDerivAt.prodMk (hasDerivAt_const _ z) (hasDerivAt_id _)
  have hd : HasDerivAt (fun T => H (z, T))
      ((fderiv ℝ H (z, rootG H Tm z) ∘L ContinuousLinearMap.inr ℝ (ℝ × Coord Q) ℝ) 1)
      (rootG H Tm z) := by
    have := hdiff.hasFDerivAt.comp_hasDerivAt (rootG H Tm z) hp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    exact this
  have hsl := (hR.convex z hz).slope_lt_of_hasDerivAt (x := 0) ⟨le_rfl, hR.Tm_pos.le⟩
    ⟨hE.1.le, hE.2.le⟩ hE.1 hd
  have h0 := hR.zero_neg z hz
  rw [slope_def_field, e] at hsl
  have : 0 < (0 - H (z, 0)) / (rootG H Tm z - 0) := div_pos (by linarith) (by linarith [hE.1])
  linarith

/-- The root is `C^∞` on `O` (implicit function theorem, glued by uniqueness). -/
theorem RootSetup.contDiffOn_root [CompleteSpace Q] (hR : RootSetup H O Tm) :
    ContDiffOn ℝ ∞ (rootG H Tm) O := by
  intro z hz
  set u : (ℝ × Coord Q) × ℝ := (z, rootG H Tm z)
  have cdf : ContDiffAt ℝ ∞ H u := hR.smooth.contDiffAt
  have pn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have if₂ := isInvertible_of_ne_zero (hR.deriv_pos hz).ne'
  obtain ⟨hE, e, -, -⟩ := hR.spec hz
  have hψ := cdf.contDiffAt_implicitFunction pn if₂
  have hself : cdf.implicitFunction pn if₂ z = rootG H Tm z :=
    cdf.implicitFunction_apply_self pn if₂
  have hev := cdf.eventually_apply_implicitFunction pn if₂
  have hin : ∀ᶠ z' in 𝓝 z, cdf.implicitFunction pn if₂ z' ∈ Ioo 0 Tm :=
    hψ.continuousAt.eventually_mem (by rw [hself]; exact isOpen_Ioo.mem_nhds hE)
  have hdom : ∀ᶠ z' in 𝓝 z, z' ∈ O := hR.isOpen.mem_nhds hz
  have heq : rootG H Tm =ᶠ[𝓝 z] cdf.implicitFunction pn if₂ := by
    filter_upwards [hev, hin, hdom] with z' h1 h2 h3
    have h1' : H (z', cdf.implicitFunction pn if₂ z') = 0 := by rw [h1]; exact e
    exact ((hR.spec h3).2.2.1 _ (Ioo_subset_Ioc_self h2) h1').symm
  exact (hψ.congr_of_eventuallyEq heq).contDiffWithinAt

end root

/-! ## The exit time on the curve region -/

/-- The curve-region scaling `(X, q, Λ) ↦ (s² X, q, s Λ)` (`x = δ X`, `λ = √δ Λ`, `s = √δ`). -/
def scaleS (s : ℝ) (P : Coord Q) : Coord Q := (P.1 * s ^ 2, P.2.1, P.2.2 * s)

lemma scaleS_eq {s : ℝ} (hs : s ≠ 0) :
    (scaleS s : Coord Q → Coord Q) = scaleAB (s ^ 2) s (pow_ne_zero 2 hs) hs := rfl

/-- The rescaled exit equation on the curve region (`t = s T`):
`X - 1 + Λ T + T² α(scaleS s P, s T)`. -/
def curveEqn (α : Coord Q → ℝ → ℝ) (z : (ℝ × Coord Q) × ℝ) : ℝ :=
  z.1.2.1 - 1 + z.1.2.2.2 * z.2 + z.2 ^ 2 * α (scaleS z.1.1 z.1.2) (z.1.1 * z.2)

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
lemma geodX_scaleS (α : Coord Q → ℝ → ℝ) (s T : ℝ) (P : Coord Q) :
    geodX α (scaleS s P) (s * T) = s ^ 2 + s ^ 2 * curveEqn α ((s, P), T) := by
  simp only [geodX, scaleS, curveEqn]
  ring

/-- The cap on the rescaled root. -/
def TmC (κ Λ₀ : ℝ) : ℝ := (Λ₀ + 3) / κ + 1

/-- The cap on `s = √δ`. -/
def sC (r₀ t₁ κ Λ₀ : ℝ) : ℝ := min 1 (min r₀ (min (r₀ / (Λ₀ + 1)) (t₁ / TmC κ Λ₀)))

/-- The open curve box: `|X| < 1`, `q ∈ Uq`, `|Λ| < Λ₀ + 1`. -/
def curveBox (Uq : Set Q) (Λ₀ : ℝ) : Set (Coord Q) :=
  {P | |P.1| < 1 ∧ P.2.1 ∈ Uq ∧ |P.2.2| < Λ₀ + 1}

/-- The compact interior part of the curve region: `-1/2 ≤ X ≤ 1 - η`, `q ∈ Kq`, `|Λ| ≤ Λ₀`
(the exit layer `X > 1 - η` is excluded). -/
def curveK (Kq : Set Q) (Λ₀ η : ℝ) : Set (Coord Q) :=
  Icc (-(1 / 2)) (1 - η) ×ˢ Kq ×ˢ Icc (-Λ₀) Λ₀

/-- The rescaled open domain. -/
def curveDom (Uq : Set Q) (r₀ t₁ κ Λ₀ : ℝ) : Set (ℝ × Coord Q) :=
  Ioo (-sC r₀ t₁ κ Λ₀) (sC r₀ t₁ κ Λ₀) ×ˢ curveBox Uq Λ₀

/-- The curve region in the original coordinates: `-δ/2 ≤ x ≤ (1 - η) δ`, `q ∈ Kq`,
`|λ| ≤ Λ₀ √δ`. -/
def CurveRegion (Kq : Set Q) (Λ₀ η δ : ℝ) (p : Coord Q) : Prop :=
  -(δ / 2) ≤ p.1 ∧ p.1 ≤ (1 - η) * δ ∧ p.2.1 ∈ Kq ∧ |p.2.2| ≤ Λ₀ * Real.sqrt δ

section curve

variable {α : Coord Q → ℝ → ℝ} {Uq : Set Q} {r₀ t₁ κ Λ₀ : ℝ}

lemma TmC_pos (hκ : 0 < κ) (hΛ : 0 ≤ Λ₀) : 1 < TmC κ Λ₀ := by
  unfold TmC; have : 0 < (Λ₀ + 3) / κ := by positivity
  linarith

lemma sC_pos (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) : 0 < sC r₀ t₁ κ Λ₀ := by
  have := TmC_pos h.κ_pos hΛ
  have := h.r₀_pos
  have := h.t₁_pos
  unfold sC
  refine lt_min one_pos (lt_min h.r₀_pos (lt_min (by positivity) (by positivity)))

lemma isOpen_curveDom (h : ExitTimeHyp α Uq r₀ t₁ κ) : IsOpen (curveDom Uq r₀ t₁ κ Λ₀) := by
  refine isOpen_Ioo.prod ?_
  have h1 : IsOpen {P : Coord Q | |P.1| < 1} := isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {P : Coord Q | P.2.1 ∈ Uq} := h.isOpen.preimage (by fun_prop)
  have h3 : IsOpen {P : Coord Q | |P.2.2| < Λ₀ + 1} := isOpen_lt (by fun_prop) continuous_const
  exact h1.inter (h2.inter h3)

lemma scaledC_mem (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) {s : ℝ} {P : Coord Q}
    (hs : |s| < sC r₀ t₁ κ Λ₀) (hP : P ∈ curveBox Uq Λ₀) {T : ℝ} (hT : |T| ≤ TmC κ Λ₀) :
    InRegion Uq r₀ (scaleS s P) ∧ |s * T| ≤ t₁ := by
  have hTm := (zero_lt_one).trans (TmC_pos h.κ_pos hΛ)
  have h1 : |s| ≤ 1 := hs.le.trans (min_le_left _ _)
  have h2 : |s| ≤ r₀ := hs.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : |s| ≤ r₀ / (Λ₀ + 1) :=
    hs.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h4 : |s| ≤ t₁ / TmC κ Λ₀ :=
    hs.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hss : s ^ 2 ≤ |s| := by rw [← sq_abs]; nlinarith [abs_nonneg s]
  obtain ⟨hX, hq, hL⟩ := hP
  refine ⟨⟨?_, hq, ?_⟩, ?_⟩
  · simp only [scaleS, abs_mul, abs_pow, sq_abs]
    nlinarith [abs_nonneg P.1, sq_nonneg s]
  · simp only [scaleS, abs_mul]
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < Λ₀ + 1)).1 h3
    nlinarith [abs_nonneg P.2.2, abs_nonneg s]
  · rw [abs_mul]
    calc |s| * |T| ≤ (t₁ / TmC κ Λ₀) * TmC κ Λ₀ :=
          mul_le_mul h4 hT (abs_nonneg _) (div_nonneg h.t₁_pos.le hTm.le)
      _ = t₁ := by field_simp

/-- The curve exit equation meets the hypotheses of `RootSetup`. -/
theorem rootSetup_curve (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) :
    RootSetup (curveEqn α) (curveDom Uq r₀ t₁ κ Λ₀) (TmC κ Λ₀) := by
  have hκ := h.κ_pos
  have hTm1 := TmC_pos hκ hΛ
  have hTm : 0 < TmC κ Λ₀ := zero_lt_one.trans hTm1
  refine ⟨?_, isOpen_curveDom h, hTm, ?_, ?_, ?_⟩
  · have hα : ContDiff ℝ ∞ (fun z : (ℝ × Coord Q) × ℝ =>
        α (scaleS z.1.1 z.1.2) (z.1.1 * z.2)) := by
      have hp : ContDiff ℝ ∞ (fun z : (ℝ × Coord Q) × ℝ =>
          ((scaleS z.1.1 z.1.2, z.1.1 * z.2) : Coord Q × ℝ)) := by
        simp only [scaleS]; fun_prop
      exact h.smooth.comp hp
    have h1 : ContDiff ℝ ∞ (fun z : (ℝ × Coord Q) × ℝ => z.1.2.1 - 1 + z.1.2.2.2 * z.2) := by
      fun_prop
    have h2 : ContDiff ℝ ∞ (fun z : (ℝ × Coord Q) × ℝ => z.2 ^ 2) := by fun_prop
    exact h1.add (h2.mul hα)
  · intro z hz
    have := (abs_lt.1 hz.2.1).2
    simp only [curveEqn]
    simp
    linarith
  · intro z hz
    have hs := abs_lt.2 hz.1
    obtain ⟨hreg, ht⟩ := scaledC_mem h hΛ hs hz.2 (T := TmC κ Λ₀) (by rw [abs_of_pos hTm])
    have hα := h.lower _ hreg _ ht
    have hX := (abs_lt.1 hz.2.1).1
    have hL := (abs_lt.1 hz.2.2.2).1
    have hk : Λ₀ + 3 ≤ κ * TmC κ Λ₀ := by
      unfold TmC
      have : κ * ((Λ₀ + 3) / κ + 1) = Λ₀ + 3 + κ := by field_simp
      rw [this]; linarith
    simp only [curveEqn]
    have hLT : -((Λ₀ + 1) * TmC κ Λ₀) ≤ z.2.2.2 * TmC κ Λ₀ := by nlinarith
    have hαT : κ * TmC κ Λ₀ ^ 2 ≤ TmC κ Λ₀ ^ 2 * α (scaleS z.1 z.2) (z.1 * TmC κ Λ₀) := by
      nlinarith [sq_nonneg (TmC κ Λ₀)]
    nlinarith
  · intro z hz
    have hs := abs_lt.2 hz.1
    have hT : ∀ T ∈ Icc 0 (TmC κ Λ₀), |T| ≤ TmC κ Λ₀ := fun T hT => by
      rw [abs_of_nonneg hT.1]; exact hT.2
    refine ⟨convex_Icc _ _, fun x hx y hy hxy a b ha hb hab => ?_⟩
    obtain ⟨s, P⟩ := z
    rcases eq_or_ne s 0 with rfl | hs0
    · obtain ⟨hreg, -⟩ := scaledC_mem h hΛ hs hz.2 (T := 0) (by simp only [abs_zero]; positivity)
      have hα := h.lower _ hreg 0 (by simp only [abs_zero]; exact h.t₁_pos.le)
      simp only [curveEqn, zero_mul, smul_eq_mul]
      have hb' : b = 1 - a := by linarith
      subst hb'
      have hxy' : 0 < (x - y) ^ 2 := by positivity [sub_ne_zero.2 hxy]
      have : 0 < a * (1 - a) * (x - y) ^ 2 * α (scaleS 0 P) 0 := by
        have : 0 < α (scaleS 0 P) 0 := hκ.trans_le hα
        have : 0 < 1 - a := by linarith
        positivity
      nlinarith
    · obtain ⟨hreg, hx'⟩ := scaledC_mem h hΛ hs hz.2 (hT x hx)
      obtain ⟨-, hy'⟩ := scaledC_mem h hΛ hs hz.2 (hT y hy)
      have hc := (h.convex _ hreg).2 (abs_le.1 hx') (abs_le.1 hy')
        (fun he => hxy (mul_left_cancel₀ hs0 he)) ha hb hab
      have ex : ∀ T, curveEqn α ((s, P), T) = (geodX α (scaleS s P) (s * T) - s ^ 2) / s ^ 2 := by
        intro T; rw [geodX_scaleS]; field_simp; ring
      simp only [ex, smul_eq_mul] at hc ⊢
      have hmul : s * (a * x + b * y) = a * (s * x) + b * (s * y) := by ring
      rw [hmul]
      have hs2 : 0 < s ^ 2 := by positivity
      rw [div_lt_iff₀ hs2]
      have e1 : a * ((geodX α (scaleS s P) (s * x) - s ^ 2) / s ^ 2) +
          b * ((geodX α (scaleS s P) (s * y) - s ^ 2) / s ^ 2) =
          (a * geodX α (scaleS s P) (s * x) + b * geodX α (scaleS s P) (s * y) - s ^ 2) /
            s ^ 2 := by
        field_simp; linear_combination (-(s ^ 2)) * hab
      rw [e1, div_mul_cancel₀ _ hs2.ne']
      linarith

/-- **Exit time on the curve region.** For `δ = s²`, `0 < s < sC`, the exit time from the
curve point `scaleS s P` is `s · rootG(s, P)` (`λ` here is of size `√δ`, beyond SUV's lemma:tau
region `|λ| ≤ C δ`). -/
theorem exitTime_curve (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) {s : ℝ}
    (hs : s ∈ Ioo 0 (sC r₀ t₁ κ Λ₀)) {P : Coord Q} (hP : P ∈ curveBox Uq Λ₀) :
    exitTime α (s ^ 2) (scaleS s P) = s * rootG (curveEqn α) (TmC κ Λ₀) (s, P) := by
  have hR := rootSetup_curve h hΛ
  have hz : (s, P) ∈ curveDom Uq r₀ t₁ κ Λ₀ :=
    ⟨⟨show -sC r₀ t₁ κ Λ₀ < s by linarith [hs.1, sC_pos h hΛ], hs.2⟩, hP⟩
  obtain ⟨hE, e, -, hneg⟩ := hR.spec hz
  have hs0 : 0 < s := hs.1
  have hgE : geodX α (scaleS s P) (s * rootG (curveEqn α) (TmC κ Λ₀) (s, P)) = s ^ 2 := by
    rw [geodX_scaleS, e, mul_zero, add_zero]
  apply IsLeast.csInf_eq
  refine ⟨⟨mul_pos hs0 hE.1, hgE⟩, fun t ⟨ht0, ht⟩ => ?_⟩
  by_contra hlt
  replace hlt := not_le.1 hlt
  have ht' : t / s ∈ Ico 0 (rootG (curveEqn α) (TmC κ Λ₀) (s, P)) :=
    ⟨div_nonneg ht0.le hs0.le, by rw [div_lt_iff₀ hs0]; linarith⟩
  have := hneg _ ht'
  have hg := geodX_scaleS α s (t / s) P
  rw [mul_div_cancel₀ _ hs0.ne', ht] at hg
  have : s ^ 2 * curveEqn α ((s, P), t / s) < 0 := mul_neg_of_pos_of_neg (by positivity) this
  linarith

end curve

/-! ## Edge bounds on the curve region -/

/-- The joint edge word of a rescaled family vanishing at `s = 0` is `≤ C s` on `[0, s₀] × K`
(read off from `edgeWord_bound_of_rescaled_zero` with the slice function itself). -/
lemma edgeWordJ_bound_zero {O : Set (ℝ × Coord Q)} (hO : IsOpen O) {G : ℝ × Coord Q → F}
    (hG : ContDiffOn ℝ ∞ G O) (hG0 : ∀ P, (0, P) ∈ O → G (0, P) = 0) {K : Set (Coord Q)}
    (hK : IsCompact K) {s₀ : ℝ} (hsub : Icc 0 s₀ ×ˢ K ⊆ O) (w : List (EdgeOp Q)) :
    ∃ C, ∀ s ∈ Ioc 0 s₀, ∀ P ∈ K, ‖edgeWordJ w G (s, P)‖ ≤ C * s := by
  obtain ⟨C, hC⟩ := edgeWord_bound_of_rescaled_zero hO hG hG0 hK hsub w
  refine ⟨C, fun s hs P hP => ?_⟩
  have hz : (s, P) ∈ O := hsub ⟨Ioc_subset_Icc_self hs, hP⟩
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.1.ne'
  set f : Coord Q → F := fun p => G (s, (p.1 / s ^ 2, p.2.1, p.2.2 / s ^ 2))
  have hf : ∀ P, (s, P) ∈ O → f (scale (s ^ 2) P) = G (s, P) := by
    intro P _
    simp only [f, scale, mul_div_cancel_right₀ _ hs2]
  rw [← edgeWord_rescaled_eq hO hG w hs.1.ne' f hf hz]
  exact hC s hs f hf P hP

/-- The edge word of `f` at a curve point `scaleS s P` is the joint edge word of the rescaled
family, divided by the word factor. -/
lemma edgeWord_scaleS_eq {O : Set (ℝ × Coord Q)} (hO : IsOpen O) {G : ℝ × Coord Q → F}
    (hG : ContDiffOn ℝ ∞ G O) (w : List (EdgeOp Q)) {s : ℝ} (hs : s ≠ 0) (f : Coord Q → F)
    (hf : ∀ P, (s, P) ∈ O → f (scaleS s P) = G (s, P)) {P : Coord Q} (hz : (s, P) ∈ O) :
    edgeWord w f (scaleS s P) = (wordFactor (s ^ 2) s w)⁻¹ • edgeWordJ w G (s, P) := by
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have hopen : IsOpen {P' : Coord Q | (s, P') ∈ O} :=
    hO.preimage (continuous_const.prodMk continuous_id)
  have hEq : EqOn (f ∘ scaleAB (s ^ 2) s hs2 hs) (fun P' => G (s, P')) {P' | (s, P') ∈ O} :=
    fun P' hP' => hf P' hP'
  have key := congrFun (edgeWord_comp_scaleAB (s ^ 2) s hs2 hs w f) P
  rw [edgeWord_eqOn hopen hEq w hz, edgeWord_slice_eq hO hG w hz, Pi.smul_apply,
    Function.comp_apply] at key
  rw [key, smul_smul, inv_mul_cancel₀ (wordFactor_ne_zero hs2 hs w), one_smul, scaleS_eq hs]

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
lemma curveRegion_eq_scale {Kq : Set Q} {Λ₀ η δ : ℝ} (hδ : 0 < δ) {p : Coord Q}
    (hp : CurveRegion Kq Λ₀ η δ p) :
    ∃ P ∈ curveK Kq Λ₀ η, scaleS (Real.sqrt δ) P = p := by
  have hs : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
  have hs0 : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  obtain ⟨h1, h2, hq, hL⟩ := hp
  refine ⟨(p.1 / δ, p.2.1, p.2.2 / Real.sqrt δ), ⟨⟨?_, ?_⟩, hq, ?_⟩, ?_⟩
  · rw [le_div_iff₀ hδ]; linarith
  · rw [div_le_iff₀ hδ]; linarith
  · rw [abs_le] at hL
    constructor
    · rw [le_div_iff₀ hs0]; linarith
    · rw [div_le_iff₀ hs0]; linarith
  · simp only [scaleS, hs]
    rw [div_mul_cancel₀ _ hδ.ne', div_mul_cancel₀ _ hs0.ne']

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
lemma curveK_subset {Kq Uq : Set Q} (hKU : Kq ⊆ Uq) {Λ₀ η : ℝ} (hη : 0 < η) :
    curveK Kq Λ₀ η ⊆ curveBox Uq Λ₀ := by
  rintro ⟨X, q, Λ⟩ ⟨⟨hX1, hX2⟩, hq, hΛ1, hΛ2⟩
  refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, hKU hq, abs_lt.2 ⟨by linarith, by linarith⟩⟩

omit [NormedSpace ℝ Q] in
lemma isCompact_curveK {Kq : Set Q} (hK : IsCompact Kq) (Λ₀ η : ℝ) :
    IsCompact (curveK Kq Λ₀ η) :=
  isCompact_Icc.prod (hK.prod isCompact_Icc)

variable {α : Coord Q → ℝ → ℝ} {Uq : Set Q} {r₀ t₁ κ Λ₀ : ℝ}

/-- **W5b-2: weights on the curve region.** If `W(p, t)` is `C^∞` with `W(p, 0) = w₀`, then
`a_δ(p) = W(p, τ_δ(p))` satisfies `‖w (a_δ - w₀)‖ ≤ C √δ` for every edge word `w` on the curve
region `-δ/2 ≤ x ≤ (1 - η) δ`, `|λ| ≤ Λ₀ √δ`, uniformly in `δ ∈ (0, δ₁]`. (The exit layer
`x > (1 - η) δ` is excluded; there `τ ~ √(δ - x)` and `x ∂ₓ τ` is unbounded.) -/
theorem curve_weight_edge_bound_sqrt [CompleteSpace Q] (h : ExitTimeHyp α Uq r₀ t₁ κ)
    (hΛ : 0 ≤ Λ₀) {Kq : Set Q} (hKq : IsCompact Kq) (hKU : Kq ⊆ Uq) {η : ℝ} (hη : 0 < η)
    {W : Coord Q → ℝ → F} (hW : ContDiff ℝ ∞ (fun z : Coord Q × ℝ => W z.1 z.2)) (w₀ : F)
    (hW0 : ∀ p, W p 0 = w₀) (w : List (EdgeOp Q)) :
    ∃ δ₁ > 0, ∃ C, ∀ δ ∈ Ioc 0 δ₁, ∀ p, CurveRegion Kq Λ₀ η δ p →
      ‖edgeWord w (fun p => W p (exitTime α δ p) - w₀) p‖ ≤ C * Real.sqrt δ := by
  have hR := rootSetup_curve h hΛ
  have hm := sC_pos h hΛ
  set O := curveDom Uq r₀ t₁ κ Λ₀
  set s₀ := sC r₀ t₁ κ Λ₀ / 2
  set G : ℝ × Coord Q → F := fun z =>
    W (scaleS z.1 z.2) (z.1 * rootG (curveEqn α) (TmC κ Λ₀) z) - w₀
  have hG : ContDiffOn ℝ ∞ G O := by
    have hsc : ContDiff ℝ ∞ (fun z : ℝ × Coord Q => scaleS z.1 z.2) := by
      simp only [scaleS]; fun_prop
    exact (hW.comp_contDiffOn (hsc.contDiffOn.prodMk
      (contDiff_fst.contDiffOn.mul hR.contDiffOn_root))).sub contDiffOn_const
  have hG0 : ∀ P, ((0 : ℝ), P) ∈ O → G (0, P) = 0 := fun P _ => by simp [G, hW0]
  have hsub : Icc 0 s₀ ×ˢ curveK Kq Λ₀ η ⊆ O := by
    rintro ⟨s, P⟩ ⟨⟨hs1, hs2⟩, hP⟩
    change 0 ≤ s at hs1
    change s ≤ sC r₀ t₁ κ Λ₀ / 2 at hs2
    exact ⟨⟨show -sC r₀ t₁ κ Λ₀ < s by linarith, show s < sC r₀ t₁ κ Λ₀ by linarith⟩,
      curveK_subset hKU hη hP⟩
  obtain ⟨C, hC⟩ := edgeWordJ_bound_zero hR.isOpen hG hG0 (isCompact_curveK hKq Λ₀ η) hsub w
  refine ⟨s₀ ^ 2, by positivity, C, fun δ hδ p hp => ?_⟩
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
  have hz : (s, P) ∈ O := hsub ⟨⟨hs0.le, hs1⟩, hP⟩
  have hsC : s < sC r₀ t₁ κ Λ₀ := by
    change s ≤ sC r₀ t₁ κ Λ₀ / 2 at hs1
    linarith
  have hf : ∀ P', (s, P') ∈ O →
      (fun p => W p (exitTime α δ p) - w₀) (scaleS s P') = G (s, P') := by
    intro P' hP'
    simp only [G]
    rw [hδs, exitTime_curve h hΛ ⟨hs0, hsC⟩ hP'.2]
  rw [edgeWord_scaleS_eq hR.isOpen hG w hs0.ne' _ hf hz, norm_smul]
  obtain ⟨hpos, hle⟩ := wordFactor_sq s hs0 hsle1 w (Q := Q)
  have hb := hC s ⟨hs0, hs1⟩ P hP
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos)]
  calc (wordFactor (s ^ 2) s w)⁻¹ * ‖edgeWordJ w G (s, P)‖ ≤ 1 * (C * s) :=
        mul_le_mul hle hb (norm_nonneg _) zero_le_one
    _ = C * s := one_mul _

end MathlibExt.Analysis.Scattering.SUVCurveWeights3D
