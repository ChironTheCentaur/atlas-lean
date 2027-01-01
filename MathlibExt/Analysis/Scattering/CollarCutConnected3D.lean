/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D

/-!
# The cut collar of a polar cap chart is connected

For the polar cap chart (box coordinates `w = (w₀, y)`, `x = s₀ (e^{w₀} − 1)`), the cut collar

  `cutSet = {0 < x < X, |y| < Y, r < ‖Ψ w‖ < r + η₂}`

(the collar `Ω₂ \ M` cut at height `X` and lateral radius `Y`) is preconnected whenever
`d r < s₀` and `η < X`. This is the set on which step 5 of rung 5d runs unique continuation
(`GraphLimitUC3D.graph_limit_uc`).

The proof is by fibres in `w₀`:

* along each fibre `y = q` the radius `‖Ψ‖` is increasing in `w₀` (`norm_Ψ_mono_w0`: on
  `ρ ≥ s₀ > d r`
  the exact radius `‖Ψ‖² = d²r² + ρ² − 2 d r ρ cos θ` is increasing in `ρ`), so the fibre is an
  interval (`ordConnected_fiber`);
* the projection to `y` is convex (`convex_proj`): a smaller `|y|` has a smaller radius at the same
  `w₀` (`norm_Ψ_mono_y`), and if it drops into `M`, the intermediate value theorem in `w₀` (on
  `x > η`, `‖Ψ‖ ≥ ρ − d r > r`) gives a point of the fibre;
* an open set with preconnected fibres over a preconnected image of an open map is preconnected
  (`isPreconnected_of_fibers`).

No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Real Topology Filter
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D
open MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D (ynorm norm_Ψ_sq continuous_ynorm)

namespace MathlibExt.Analysis.Scattering.CollarCutConnected3D

/-! ## Fibres over an open map -/

/-- An open set whose fibres over an open map are preconnected, with preconnected image, is
preconnected. -/
theorem isPreconnected_of_fibers {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set X} (pr : X → Y) (hpr : IsOpenMap pr) (hU : IsOpen U) (hD : IsPreconnected (pr '' U))
    (hfib : ∀ q ∈ pr '' U, IsPreconnected (U ∩ pr ⁻¹' {q})) : IsPreconnected U := by
  intro u v hu hv hcov ⟨a, haU, hau⟩ ⟨b, hbU, hbv⟩
  by_contra hne
  have hcov' : pr '' U ⊆ pr '' (U ∩ u) ∪ pr '' (U ∩ v) := by
    rintro _ ⟨z, hz, rfl⟩
    rcases hcov hz with h | h
    · exact Or.inl ⟨z, ⟨hz, h⟩, rfl⟩
    · exact Or.inr ⟨z, ⟨hz, h⟩, rfl⟩
  obtain ⟨q, hqU, ⟨z₁, ⟨hz₁U, hz₁u⟩, hq₁⟩, ⟨z₂, ⟨hz₂U, hz₂v⟩, hq₂⟩⟩ :=
    hD _ _ (hpr _ (hU.inter hu)) (hpr _ (hU.inter hv)) hcov'
      ⟨pr a, ⟨a, haU, rfl⟩, a, ⟨haU, hau⟩, rfl⟩ ⟨pr b, ⟨b, hbU, rfl⟩, b, ⟨hbU, hbv⟩, rfl⟩
  obtain ⟨z, ⟨hzU, -⟩, hzuv⟩ := hfib q hqU u v hu hv
    (fun z hz => hcov hz.1) ⟨z₁, ⟨hz₁U, hq₁⟩, hz₁u⟩ ⟨z₂, ⟨hz₂U, hq₂⟩, hz₂v⟩
  exact hne ⟨z, hzU, hzuv⟩

/-! ## The `y`-projection and its sections -/

/-- The projection `w ↦ y = (w₁, w₂)`. -/
def yProjₗ : E3 →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun w := !₂[w 1, w 2]
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' t a := by ext i; fin_cases i <;> simp

/-- The projection `w ↦ y`, as a continuous linear map. -/
def yProj : E3 →L[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.toContinuousLinearMap yProjₗ

lemma yProj_apply (w : E3) : yProj w = !₂[w 1, w 2] := rfl

/-- The section `(t, q) ↦ w = (t, q₀, q₁)`. -/
def lift2 (t : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : E3 := t • e 0 + q 0 • e 1 + q 1 • e 2

@[simp] lemma lift2_zero (t : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : lift2 t q 0 = t := by
  simp [lift2, e_apply]

@[simp] lemma lift2_one (t : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : lift2 t q 1 = q 0 := by
  simp [lift2, e_apply]

@[simp] lemma lift2_two (t : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : lift2 t q 2 = q 1 := by
  simp [lift2, e_apply]

lemma yProj_lift2 (t : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : yProj (lift2 t q) = q := by
  rw [yProj_apply]; ext i; fin_cases i <;> simp

lemma lift2_yProj (w : E3) : lift2 (w 0) (yProj w) = w := by
  ext i; fin_cases i <;> simp [yProj_apply]

lemma continuous_lift2 (q : EuclideanSpace ℝ (Fin 2)) : Continuous fun t => lift2 t q := by
  unfold lift2; fun_prop

lemma isOpenMap_yProj : IsOpenMap yProj :=
  yProj.isOpenMap fun q => ⟨lift2 0 q, yProj_lift2 0 q⟩

lemma ynorm_eq_norm_yProj (w : E3) : ynorm w = ‖yProj w‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, yProj_apply]
  simp [ynorm, Real.norm_eq_abs, sq_abs]

lemma ynorm_lift2 (t : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ynorm (lift2 t q) = ‖q‖ := by
  rw [ynorm_eq_norm_yProj, yProj_lift2]

/-! ## The radius along fibres and across them -/

variable {O : E3 ≃ₗᵢ[ℝ] E3} {r d η : ℝ}

lemma xc_eq_w0 (w : E3) : xc r d η w = s₀ r d η * (rexp (w 0) - 1) := rfl

lemma ρc_eq_w0 (w : E3) : ρc r d η w = s₀ r d η * rexp (w 0) := rfl

lemma one_le_sqrt_one_add (w : E3) : 1 ≤ √(1 + w 1 ^ 2 + w 2 ^ 2) := by
  calc (1 : ℝ) = √1 := Real.sqrt_one.symm
    _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)])

/-- **Along a fibre** (same `y`), the radius is increasing in `ρ` on `ρ ≥ s₀ > d r`. -/
theorem norm_Ψ_mono_w0 (hs : 0 < s₀ r d η) (hd : 0 ≤ d) (hr : 0 < r) (hdr : d * r < s₀ r d η)
    {w w' : E3} (h1 : w 1 = w' 1) (h2 : w 2 = w' 2) (hρ : s₀ r d η ≤ ρc r d η w)
    (hρ' : ρc r d η w ≤ ρc r d η w') : ‖Ψ O r d η w‖ ≤ ‖Ψ O r d η w'‖ := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, norm_Ψ_sq hs,
    norm_Ψ_sq hs, ← h1, ← h2]
  set q := √(1 + w 1 ^ 2 + w 2 ^ 2)
  have hq : 1 ≤ q := one_le_sqrt_one_add w
  have hq0 : 0 < q := by linarith
  have hdr0 : 0 ≤ d * r := by positivity
  have key : 2 * d * r * ρc r d η w' / q - 2 * d * r * ρc r d η w / q ≤
      ρc r d η w' ^ 2 - ρc r d η w ^ 2 := by
    rw [← sub_div, div_le_iff₀ hq0]
    have hδ : 0 ≤ ρc r d η w' - ρc r d η w := by linarith
    have hA : 2 * d * r ≤ (ρc r d η w' + ρc r d η w) * q := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hA hδ]
  linarith

/-- **Across fibres** (same `w₀`), the radius is increasing in `|y|`. -/
theorem norm_Ψ_mono_y (hs : 0 < s₀ r d η) (hd : 0 ≤ d) (hr : 0 < r) {w w' : E3}
    (h0 : w 0 = w' 0) (hy : ynorm w ≤ ynorm w') : ‖Ψ O r d η w‖ ≤ ‖Ψ O r d η w'‖ := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, norm_Ψ_sq hs,
    norm_Ψ_sq hs, show ρc r d η w' = ρc r d η w by rw [ρc_eq_w0, ρc_eq_w0, h0]]
  have hq : √(1 + w 1 ^ 2 + w 2 ^ 2) ≤ √(1 + w' 1 ^ 2 + w' 2 ^ 2) := by
    have e1 : ynorm w ^ 2 = w 1 ^ 2 + w 2 ^ 2 := Real.sq_sqrt (by positivity)
    have e2 : ynorm w' ^ 2 = w' 1 ^ 2 + w' 2 ^ 2 := Real.sq_sqrt (by positivity)
    have : ynorm w ^ 2 ≤ ynorm w' ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hy 2
    exact Real.sqrt_le_sqrt (by rw [add_assoc, add_assoc, ← e1, ← e2]; linarith)
  have hq0 : 0 < √(1 + w 1 ^ 2 + w 2 ^ 2) := lt_of_lt_of_le one_pos (one_le_sqrt_one_add w)
  have hn : 0 ≤ 2 * d * r * ρc r d η w := by have := ρc_pos hs w; positivity
  have := div_le_div_of_nonneg_left hn hq0 hq
  linarith

/-- **The radius is at least `ρ − d r`** (`‖d x₀‖ = d r`, `cos θ ≤ 1`). -/
theorem sub_le_norm_Ψ (hs : 0 < s₀ r d η) (hd : 0 ≤ d) (hr : 0 < r) {w : E3}
    (hρ : d * r ≤ ρc r d η w) : ρc r d η w - d * r ≤ ‖Ψ O r d η w‖ := by
  rw [← pow_le_pow_iff_left₀ (by linarith) (norm_nonneg _) two_ne_zero, norm_Ψ_sq hs]
  have hq := one_le_sqrt_one_add w
  have hq0 : 0 < √(1 + w 1 ^ 2 + w 2 ^ 2) := by linarith
  have hn : 0 ≤ 2 * d * r * ρc r d η w := by have := ρc_pos hs w; positivity
  have : 2 * d * r * ρc r d η w / √(1 + w 1 ^ 2 + w 2 ^ 2) ≤ 2 * d * r * ρc r d η w :=
    div_le_self hn hq
  nlinarith

/-- **On the axis** `y = 0` the radius is `|ρ − d r|`. -/
theorem norm_Ψ_axis (hs : 0 < s₀ r d η) {w : E3} (h1 : w 1 = 0) (h2 : w 2 = 0) :
    ‖Ψ O r d η w‖ = |ρc r d η w - d * r| := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_Ψ_sq hs, h1, h2, ← Real.sqrt_sq_eq_abs]
  congr 1
  simp; ring

/-! ## The cut collar -/

variable (O r d η) in
/-- **The cut collar** `{0 < x < X, |y| < Y, r < ‖Ψ w‖ < r + η₂}` (box coordinates). -/
def cutSet (η₂ X Y : ℝ) : Set E3 :=
  {w | 0 < xc r d η w ∧ ‖Ψ O r d η w‖ < r + η₂ ∧ r < ‖Ψ O r d η w‖ ∧ xc r d η w < X ∧
    ynorm w < Y}

theorem isOpen_cutSet (η₂ X Y : ℝ) : IsOpen (cutSet O r d η η₂ X Y) := by
  have hx : Continuous (xc r d η) := (contDiff_xc (n := 0)).continuous
  have hΨ : Continuous fun w => ‖Ψ O r d η w‖ := (contDiff_Ψ (n := 0)).continuous.norm
  exact (isOpen_lt continuous_const hx).and ((isOpen_lt hΨ continuous_const).and
    ((isOpen_lt continuous_const hΨ).and ((isOpen_lt hx continuous_const).and
      (isOpen_lt continuous_ynorm continuous_const))))

lemma xc_lift2 (t : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    xc r d η (lift2 t q) = s₀ r d η * (rexp t - 1) := by
  rw [xc_eq_w0, lift2_zero]

lemma ρc_lift2 (t : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    ρc r d η (lift2 t q) = s₀ r d η * rexp t := by
  rw [ρc_eq_w0, lift2_zero]

variable {η₂ X Y : ℝ}

/-- **Fibres are intervals.** -/
theorem ordConnected_fiber (hs : 0 < s₀ r d η) (hd : 0 ≤ d) (hr : 0 < r)
    (hdr : d * r < s₀ r d η) (q : EuclideanSpace ℝ (Fin 2)) :
    OrdConnected {t | lift2 t q ∈ cutSet O r d η η₂ X Y} := by
  refine ⟨fun a ha b hb t ⟨hat, htb⟩ => ?_⟩
  obtain ⟨ha0, haR, har, haX, haY⟩ := ha
  obtain ⟨hb0, hbR, hbr, hbX, hbY⟩ := hb
  rw [xc_lift2] at ha0 haX hb0 hbX
  have hea : rexp a ≤ rexp t := exp_le_exp.2 hat
  have heb : rexp t ≤ rexp b := exp_le_exp.2 htb
  have hρa : s₀ r d η ≤ ρc r d η (lift2 a q) := by
    rw [ρc_lift2]; nlinarith
  refine ⟨?_, ?_, ?_, ?_, by rw [ynorm_lift2] at haY ⊢; exact haY⟩
  · rw [xc_lift2]; nlinarith
  · refine lt_of_le_of_lt (norm_Ψ_mono_w0 hs hd hr hdr (by simp) (by simp) ?_ ?_) hbR
    · rw [ρc_lift2]; nlinarith
    · rw [ρc_lift2, ρc_lift2]; nlinarith
  · refine lt_of_lt_of_le har (norm_Ψ_mono_w0 hs hd hr hdr (by simp) (by simp) hρa ?_)
    rw [ρc_lift2, ρc_lift2]; nlinarith
  · rw [xc_lift2]; nlinarith

theorem isPreconnected_fiber (hs : 0 < s₀ r d η) (hd : 0 ≤ d) (hr : 0 < r)
    (hdr : d * r < s₀ r d η) (q : EuclideanSpace ℝ (Fin 2)) :
    IsPreconnected (cutSet O r d η η₂ X Y ∩ yProj ⁻¹' {q}) := by
  have he : cutSet O r d η η₂ X Y ∩ yProj ⁻¹' {q} =
      (fun t => lift2 t q) '' {t | lift2 t q ∈ cutSet O r d η η₂ X Y} := by
    ext z
    constructor
    · rintro ⟨hz, hzq⟩
      have hzq' : yProj z = q := hzq
      refine ⟨z 0, ?_, ?_⟩
      · have h := lift2_yProj z
        rw [hzq'] at h
        rw [mem_ofPred_eq, h]; exact hz
      · change lift2 (z 0) q = z; rw [← hzq', lift2_yProj]
    · rintro ⟨t, ht, rfl⟩
      exact ⟨ht, yProj_lift2 t q⟩
  rw [he]
  exact (ordConnected_fiber hs hd hr hdr q).isPreconnected.image _
    (continuous_lift2 q).continuousOn

/-- **Downward closure in `|y|`.** If `z` is in the cut collar and `‖q‖ ≤ |y(z)|`, some point
over `q` is too. -/
theorem exists_lift_of_le (hs : 0 < s₀ r d η) (hd : 0 ≤ d) (hr : 0 < r)
    (hdr : d * r < s₀ r d η) (hηs : s₀ r d η + η = (1 + d) * r) (hX : η < X)
    {z : E3} (hz : z ∈ cutSet O r d η η₂ X Y) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : ‖q‖ ≤ ynorm z) : q ∈ yProj '' cutSet O r d η η₂ X Y := by
  obtain ⟨hz0, hzR, hzr, hzX, hzY⟩ := hz
  have hyq : ‖q‖ < Y := lt_of_le_of_lt hq hzY
  set w₁ := lift2 (z 0) q
  have hxw₁ : xc r d η w₁ = xc r d η z := by rw [xc_lift2, xc_eq_w0]
  have hw₁R : ‖Ψ O r d η w₁‖ < r + η₂ :=
    lt_of_le_of_lt (norm_Ψ_mono_y hs hd hr (by simp [w₁]) (by rw [ynorm_lift2]; exact hq)) hzR
  by_cases hw₁r : r < ‖Ψ O r d η w₁‖
  · exact ⟨w₁, ⟨by rw [hxw₁]; exact hz0, hw₁R, hw₁r, by rw [hxw₁]; exact hzX,
      by rw [ynorm_lift2]; exact hyq⟩, yProj_lift2 _ _⟩
  push Not at hw₁r
  -- the top point `x_T ∈ (max η x(z), X)` of the fibre, where `‖Ψ‖ > r`
  set xT := (max η (xc r d η z) + X) / 2 with hxT
  have hxT1 : max η (xc r d η z) < xT := by
    rw [hxT]; linarith [max_lt hX hzX]
  have hxT2 : xT < X := by rw [hxT]; linarith [max_lt hX hzX]
  have hxTη : η < xT := lt_of_le_of_lt (le_max_left _ _) hxT1
  have hxTz : xc r d η z < xT := lt_of_le_of_lt (le_max_right _ _) hxT1
  have hxT0 : 0 < xT := lt_trans hz0 hxTz
  set T := Real.log (1 + xT / s₀ r d η)
  have hpos : 0 < 1 + xT / s₀ r d η := by positivity
  have heT : rexp T = 1 + xT / s₀ r d η := Real.exp_log hpos
  have hxTT : xc r d η (lift2 T q) = xT := by
    rw [xc_lift2, heT]; field_simp; ring
  have hρT : ρc r d η (lift2 T q) = s₀ r d η + xT := by
    rw [ρc_lift2, heT]; field_simp
  have hTr : r < ‖Ψ O r d η (lift2 T q)‖ := by
    have h := sub_le_norm_Ψ (O := O) hs hd hr (w := lift2 T q) (by rw [hρT]; linarith)
    rw [hρT] at h
    linarith
  have hz0T : z 0 < T := by
    have h1 : rexp (z 0) < rexp T := by
      rw [heT]
      have h2 : s₀ r d η * (rexp (z 0) - 1) < xT := (xc_eq_w0 (r := r) (d := d) (η := η) z) ▸ hxTz
      rw [← sub_lt_iff_lt_add', lt_div_iff₀ hs]
      linarith
    exact Real.exp_lt_exp.1 h1
  -- IVT in `w₀`
  set h : ℝ → ℝ := fun t => ‖Ψ O r d η (lift2 t q)‖
  have hcont : Continuous h := (contDiff_Ψ (n := 0)).continuous.norm.comp (continuous_lift2 q)
  set m := (r + min (h T) (r + η₂)) / 2 with hm
  have hηpos : r < r + η₂ := lt_trans hzr hzR
  have hmin : r < min (h T) (r + η₂) := lt_min hTr hηpos
  have hm1 : h (z 0) < m := by
    have : h (z 0) ≤ r := hw₁r
    rw [hm]; linarith
  have hm2 : m < h T := by
    rw [hm]; linarith [min_le_left (h T) (r + η₂)]
  obtain ⟨t, ⟨ht1, ht2⟩, hht⟩ :=
    intermediate_value_Ioo hz0T.le hcont.continuousOn ⟨hm1, hm2⟩
  have hext : rexp (z 0) < rexp t := Real.exp_lt_exp.2 ht1
  have hexT : rexp t < rexp T := Real.exp_lt_exp.2 ht2
  refine ⟨lift2 t q, ⟨?_, ?_, ?_, ?_, ?_⟩, yProj_lift2 _ _⟩
  · rw [xc_lift2]
    have : 0 < s₀ r d η * (rexp (z 0) - 1) := (xc_eq_w0 (r := r) (d := d) (η := η) z) ▸ hz0
    nlinarith
  · change h t < r + η₂
    rw [hht, hm]; linarith [min_le_right (h T) (r + η₂)]
  · change r < h t
    rw [hht, hm]; linarith
  · have h1 : xc r d η (lift2 t q) < xc r d η (lift2 T q) := by
      rw [xc_lift2, xc_lift2]; nlinarith
    rw [hxTT] at h1; linarith
  · rw [ynorm_lift2]; exact hyq

/-- **The projection is convex.** -/
theorem convex_proj (hs : 0 < s₀ r d η) (hd : 0 ≤ d) (hr : 0 < r)
    (hdr : d * r < s₀ r d η) (hηs : s₀ r d η + η = (1 + d) * r) (hX : η < X) :
    Convex ℝ (yProj '' cutSet O r d η η₂ X Y) := by
  rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
  have hn : ‖a • yProj z₁ + b • yProj z₂‖ ≤ max (ynorm z₁) (ynorm z₂) := by
    rw [ynorm_eq_norm_yProj, ynorm_eq_norm_yProj]
    calc ‖a • yProj z₁ + b • yProj z₂‖ ≤ a * ‖yProj z₁‖ + b * ‖yProj z₂‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * max ‖yProj z₁‖ ‖yProj z₂‖ + b * max ‖yProj z₁‖ ‖yProj z₂‖ := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = _ := by rw [← add_mul, hab, one_mul]
  rcases le_total (ynorm z₁) (ynorm z₂) with h | h
  · rw [max_eq_right h] at hn
    exact exists_lift_of_le hs hd hr hdr hηs hX hz₂ hn
  · rw [max_eq_left h] at hn
    exact exists_lift_of_le hs hd hr hdr hηs hX hz₁ hn

/-- **The cut collar is preconnected** (for `d r < s₀` and `η < X`). -/
theorem isPreconnected_cutSet (hs : 0 < s₀ r d η) (hd : 0 ≤ d) (hr : 0 < r)
    (hdr : d * r < s₀ r d η) (hX : η < X) : IsPreconnected (cutSet O r d η η₂ X Y) :=
  isPreconnected_of_fibers yProj isOpenMap_yProj (isOpen_cutSet _ _ _)
    (convex_proj hs hd hr hdr (by simp only [s₀]; ring) hX).isPreconnected
    fun q _ => isPreconnected_fiber hs hd hr hdr q

/-- **A point of the cut collar on the axis**: `y = 0` and `x = X₀` with `η < X₀ < X`,
`X₀ < η + η₂`, `0 < Y`. -/
theorem axis_mem_cutSet (hs : 0 < s₀ r d η) (hr : 0 < r) (hη : 0 < η)
    (hηs : s₀ r d η + η = (1 + d) * r) {X₀ : ℝ} (h1 : η < X₀) (h2 : X₀ < X)
    (h3 : X₀ < η + η₂) (hY : 0 < Y) :
    lift2 (Real.log (1 + X₀ / s₀ r d η)) 0 ∈ cutSet O r d η η₂ X Y ∧
      xc r d η (lift2 (Real.log (1 + X₀ / s₀ r d η)) 0) = X₀ := by
  have hX0 : 0 < X₀ := hη.trans h1
  have hpos : 0 < 1 + X₀ / s₀ r d η := by
    have := div_pos hX0 hs
    linarith
  set T := Real.log (1 + X₀ / s₀ r d η)
  have heT : rexp T = 1 + X₀ / s₀ r d η := Real.exp_log hpos
  have hx : xc r d η (lift2 T 0) = X₀ := by rw [xc_lift2, heT]; field_simp; ring
  have hρ : ρc r d η (lift2 T 0) = s₀ r d η + X₀ := by rw [ρc_lift2, heT]; field_simp
  have hn : ‖Ψ O r d η (lift2 T 0)‖ = s₀ r d η + X₀ - d * r := by
    rw [norm_Ψ_axis hs (by simp) (by simp), hρ, abs_of_nonneg]
    nlinarith
  refine ⟨⟨by rw [hx]; exact hX0, ?_, ?_, by rw [hx]; exact h2, ?_⟩, hx⟩
  · rw [hn]; linarith
  · rw [hn]; linarith
  · rw [ynorm_lift2, norm_zero]; exact hY

end MathlibExt.Analysis.Scattering.CollarCutConnected3D
