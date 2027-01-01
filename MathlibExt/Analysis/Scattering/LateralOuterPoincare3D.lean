/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D
public import MathlibExt.Analysis.Scattering.CollarOuterPoincareClass3D

/-!
# Outward collar Poincaré estimate off a core (tensor rigidity, rung 5d, lateral part)

On the lens-cap chart, let `core = {x < a} ∩ {|y| < b}` (any `a, b ≥ 0`) and
`O = region \ core`. This file proves the one-sided Poincaré estimate
`∫_O ‖v‖² ≤ (C / F²) ∫_O ‖dsF v‖²` for test fields `v`, with `C` and the threshold `F₀`
uniform over a chart class (`outer_poincare_class`). The estimate does not see `M`: only
`dsF v` **off the core** enters the right side.

The route (note `herglotz-d1/t3-scat-4f/5d/LATERAL_P.md`, reviewed in `REVIEW_LATERAL_P.md`):

* **Outward flows.** Four closed sectors `{±y_i ≥ |y_j|/2}` cover the `y`-plane. In each, four
  frame directions `secDir σ k` with `c₀ = 1` and `y · c ≥ 0` (`secDir_inner_nonneg`). Along the
  exact flows `flowMap` of `PolarCapCollarGeom3D` (`x ↦ x/(1 - s x)`, `y ↦ y - c log(1 - s x)`)
  both `x` and `|y|` are nondecreasing (`xc_le_flowMap`, `ynorm_le_flowMap`), so a flow started
  off the core never enters it (`flowMap_notMem_core`).
* **No room is needed at the outer edge.** The flows run in an *enlarged* chart (slack
  `η₂' = d r + s₀ + 2 ξ₂`, same `x`, frame and connection, `bigChart`); where they leave the true
  region the test field is already `0`. Only `v ≠ 0` points need the class Christoffel bound,
  so `collar_poincare_nz` (a copy of `collar_poincare` that asks for `|Γs| ≤ Γ_B` only at
  points of `S₂` where `v ≠ 0`) is used.
* **Selection.** `C_lin = 14` in each sector (`sec_select`), `16` directions in all.

No mathematical novelty is claimed: it is the cone/FTC Poincaré method of
`ScatCollarPoincare3D` with outward directions.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Filter Topology
open scoped ENNReal NNReal

namespace MathlibExt.Analysis.Scattering.LateralOuterPoincare3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D
open MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D
open MathlibExt.Analysis.Scattering.ScatCollarPoincare3D

/-! ## Sectors and outward directions -/

section Sectors

/-- The four closed sectors of the `y`-plane: `y₁ ≥ |y₂|/2`, `-y₁ ≥ |y₂|/2`, `y₂ ≥ |y₁|/2`,
`-y₂ ≥ |y₁|/2` (written `|y_j| ≤ 2 (±y_i)`). -/
def sector : Fin 4 → Set E3
  | 0 => {w | |w 2| ≤ 2 * w 1}
  | 1 => {w | |w 2| ≤ -(2 * w 1)}
  | 2 => {w | |w 1| ≤ 2 * w 2}
  | 3 => {w | |w 1| ≤ -(2 * w 2)}

/-- The outward directions of sector `σ`: `(1, 0, 0)`, `(1, ±2/5 e_i)`, `(1, ±2/5 e_i ± 1/5 e_j)`.
All have `c₀ = 1` and `c₁² + c₂² ≤ 1/4`. -/
def secDir : Fin 4 → Fin 4 → Fin 3 → ℝ :=
  ![![![1, 0, 0], ![1, 2 / 5, 0], ![1, 2 / 5, 1 / 5], ![1, 2 / 5, -(1 / 5)]],
    ![![1, 0, 0], ![1, -(2 / 5), 0], ![1, -(2 / 5), 1 / 5], ![1, -(2 / 5), -(1 / 5)]],
    ![![1, 0, 0], ![1, 0, 2 / 5], ![1, 1 / 5, 2 / 5], ![1, -(1 / 5), 2 / 5]],
    ![![1, 0, 0], ![1, 0, -(2 / 5)], ![1, 1 / 5, -(2 / 5)], ![1, -(1 / 5), -(2 / 5)]]]

lemma secDir_zero (σ k : Fin 4) : secDir σ k 0 = 1 := by
  fin_cases σ <;> fin_cases k <;> simp [secDir]

lemma secDir_sq (σ k : Fin 4) : secDir σ k 1 ^ 2 + secDir σ k 2 ^ 2 ≤ 1 / 4 := by
  fin_cases σ <;> fin_cases k <;> norm_num [secDir]

lemma secDir_le (σ k : Fin 4) (i : Fin 3) : |secDir σ k i| ≤ 1 := by
  fin_cases σ <;> fin_cases k <;> fin_cases i <;> norm_num [secDir, abs_of_nonneg, abs_of_neg]

lemma measurableSet_sector (σ : Fin 4) : MeasurableSet (sector σ) := by
  have h1 : Continuous fun w : E3 => w 1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  have h2 : Continuous fun w : E3 => w 2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  fin_cases σ
  · exact (isClosed_le h2.abs (continuous_const.mul h1)).measurableSet
  · exact (isClosed_le h2.abs (continuous_const.mul h1).neg).measurableSet
  · exact (isClosed_le h1.abs (continuous_const.mul h2)).measurableSet
  · exact (isClosed_le h1.abs (continuous_const.mul h2).neg).measurableSet

/-- The sectors cover. -/
lemma exists_sector (w : E3) : ∃ σ, w ∈ sector σ := by
  rcases le_total |w 2| |w 1| with h | h
  · rcases le_total 0 (w 1) with h1 | h1
    · refine ⟨0, ?_⟩
      change |w 2| ≤ 2 * w 1
      rw [abs_of_nonneg h1] at h; linarith
    · refine ⟨1, ?_⟩
      change |w 2| ≤ -(2 * w 1)
      rw [abs_of_nonpos h1] at h; linarith
  · rcases le_total 0 (w 2) with h2 | h2
    · refine ⟨2, ?_⟩
      change |w 1| ≤ 2 * w 2
      rw [abs_of_nonneg h2] at h; linarith
    · refine ⟨3, ?_⟩
      change |w 1| ≤ -(2 * w 2)
      rw [abs_of_nonpos h2] at h; linarith

/-- **The directions point outward in `y`**: `y · c ≥ 0` on the sector. -/
lemma secDir_inner_nonneg {σ : Fin 4} {w : E3} (hw : w ∈ sector σ) (k : Fin 4) :
    0 ≤ secDir σ k 1 * w 1 + secDir σ k 2 * w 2 := by
  fin_cases σ <;> simp only [sector, mem_ofPred_eq] at hw <;> obtain ⟨h1, h2⟩ := abs_le.1 hw <;>
    fin_cases k <;> norm_num [secDir] <;> linarith

/-- Real form of the selection bound: three coordinates recovered from four directional
components. -/
lemma sel_aux {w0 u v a0 a1 a2 a3 : ℂ} (h0 : w0 = a0) (hu : ‖u‖ = ‖(5 / 2 : ℂ) * (a1 - a0)‖)
    (hv : ‖v‖ = ‖(5 / 2 : ℂ) * (a2 - a3)‖) :
    ‖w0‖ ^ 2 + ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ 14 * (‖a0‖ ^ 2 + ‖a1‖ ^ 2 + ‖a2‖ ^ 2 + ‖a3‖ ^ 2) := by
  have h52 : ‖(5 / 2 : ℂ)‖ = 5 / 2 := by
    rw [norm_div]; simp only [Complex.norm_ofNat]
  rw [norm_mul, h52] at hu hv
  have e1 := norm_sub_le a1 a0
  have e2 := norm_sub_le a2 a3
  have := norm_nonneg a0; have := norm_nonneg a1; have := norm_nonneg a2
  have := norm_nonneg a3; have := norm_nonneg (a1 - a0); have := norm_nonneg (a2 - a3)
  subst h0
  rw [hu, hv]
  nlinarith [sq_nonneg (‖a1‖ - ‖w0‖), sq_nonneg (‖a2‖ - ‖a3‖),
    mul_le_mul e1 e1 (norm_nonneg _) (by positivity),
    mul_le_mul e2 e2 (norm_nonneg _) (by positivity)]

lemma enorm_sum_four (f : Fin 4 → ℂ) :
    ∑ k, ‖f k‖ₑ ^ 2 = ENNReal.ofReal (‖f 0‖ ^ 2 + ‖f 1‖ ^ 2 + ‖f 2‖ ^ 2 + ‖f 3‖ ^ 2) := by
  simp only [Fin.sum_univ_four, enorm_sq_eq]
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]

/-- **Selection in a sector, `C_lin = 14`.** -/
theorem sec_select (σ : Fin 4) (w : Vec3C) :
    ‖w‖ₑ ^ 2 ≤ 14 * ∑ k, ‖∑ j, (secDir σ k j : ℂ) * w j‖ₑ ^ 2 := by
  have hn : ‖w‖ ^ 2 = ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  rw [enorm_sum_four, show (14 : ℝ≥0∞) = ENNReal.ofReal 14 by simp,
    ← ENNReal.ofReal_mul (by norm_num), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hn]
  refine ENNReal.ofReal_le_ofReal ?_
  fin_cases σ <;> simp only [Fin.sum_univ_three, secDir, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_ofNat, one_mul, zero_mul, add_zero]
  · refine sel_aux rfl (congrArg _ (by ring)) (congrArg _ (by ring))
  · refine sel_aux rfl ?_ (congrArg _ (by ring))
    rw [← norm_neg]; congr 1; ring
  · have := sel_aux (w0 := w 0) (u := w 2) (v := w 1) rfl (congrArg _ (by ring))
      (a1 := w 0 + 2 / 5 * w 2) (a2 := w 0 + 1 / 5 * w 1 + 2 / 5 * w 2)
      (a3 := w 0 + -(1 / 5) * w 1 + 2 / 5 * w 2) (congrArg _ (by ring))
    linarith
  · have := sel_aux (w0 := w 0) (u := w 2) (v := w 1) rfl
      (a1 := w 0 + -(2 / 5) * w 2) (a2 := w 0 + 1 / 5 * w 1 + -(2 / 5) * w 2)
      (a3 := w 0 + -(1 / 5) * w 1 + -(2 / 5) * w 2)
      (by rw [← norm_neg]; congr 1; ring)
      (congrArg _ (by ring))
    linarith

end Sectors

/-! ## The flows never enter the core -/

section Core

variable {r d η : ℝ}

/-- The core `{x < a} ∩ {|y| < b}`. -/
def core (r d η a b : ℝ) : Set E3 := {w | xc r d η w < a ∧ ynorm w < b}

lemma isOpen_core (a b : ℝ) : IsOpen (core r d η a b) :=
  (isOpen_lt (contDiff_xc (n := 0)).continuous continuous_const).inter
    (isOpen_lt continuous_ynorm continuous_const)

lemma measurableSet_core (a b : ℝ) : MeasurableSet (core r d η a b) :=
  (isOpen_core a b).measurableSet

/-- `x` does not decrease along the flow. -/
lemma xc_le_flowMap (hs : 0 < s₀ r d η) (c : Fin 3 → ℝ) {s : ℝ} {p : E3}
    (hx : 0 ≤ xf r d η (p 0)) (hu0 : 0 < uf r d η s (p 0)) (hu1 : uf r d η s (p 0) ≤ 1) :
    xc r d η p ≤ xc r d η (flowMap r d η c s p) := by
  rw [xc_flowMap hs c hx hu0, xc_eq_xf]
  exact le_div_self hx hu0 hu1

/-- `|y|` does not decrease along an outward flow (`y · c ≥ 0`). -/
lemma ynorm_le_flowMap {c : Fin 3 → ℝ} {s : ℝ} {p : E3} (hin : 0 ≤ c 1 * p 1 + c 2 * p 2)
    (hu0 : 0 < uf r d η s (p 0)) (hu1 : uf r d η s (p 0) ≤ 1) :
    ynorm p ≤ ynorm (flowMap r d η c s p) := by
  obtain ⟨-, h1, h2⟩ := flowMap_apply (r := r) (d := d) (η := η) c s p
  have hτ : 0 ≤ -Real.log (uf r d η s (p 0)) := neg_nonneg.2 (Real.log_nonpos hu0.le hu1)
  unfold ynorm
  rw [h1, h2]
  refine Real.sqrt_le_sqrt ?_
  set τ := -Real.log (uf r d η s (p 0))
  have e1 : p 1 - c 1 * Real.log (uf r d η s (p 0)) = p 1 + c 1 * τ := by simp only [τ]; ring
  have e2 : p 2 - c 2 * Real.log (uf r d η s (p 0)) = p 2 + c 2 * τ := by simp only [τ]; ring
  rw [e1, e2]
  nlinarith [mul_nonneg hτ hin, sq_nonneg (c 1 * τ), sq_nonneg (c 2 * τ)]

/-- **A flow started off the core in a sector never enters the core** (for flow time
`≤ 1/(2 ξ₂)` from the box). -/
lemma flowMap_notMem_core (hs : 0 < s₀ r d η) {ξ₂ Y a b : ℝ} {A : Set E3}
    (hAb : A ⊆ box r d η 0 ξ₂ Y) (hAc : Disjoint A (core r d η a b)) {p : E3} (hp : p ∈ A)
    {σ : Fin 4} (hσ : p ∈ sector σ) (k : Fin 4) {s : ℝ} (hsL : s ∈ Icc (0 : ℝ) (1 / 2 / ξ₂)) :
    flowMap r d η (secDir σ k) s p ∈ (core r d η a b)ᶜ := by
  obtain ⟨hx, hu1, hu2, -⟩ := flow_bounds hs le_rfl (by norm_num) (by norm_num)
    (secDir_sq σ k) (hAb hp) hsL
  have hu0 : 0 < uf r d η s (p 0) := by linarith
  have hpc : p ∉ core r d η a b := fun h => hAc.ne_of_mem hp h rfl
  intro ⟨h1, h2⟩
  exact hpc ⟨(xc_le_flowMap hs (secDir σ k) hx.le hu0 hu2).trans_lt h1,
    (ynorm_le_flowMap (secDir_inner_nonneg hσ k) hu0 hu2).trans_lt h2⟩

end Core

/-! ## The collar estimate with the Christoffel bound only where `v ≠ 0` -/

section NZ

variable {ch : ScatChart} {r : ℝ}

/-- **`collar_poincare` with `|Γs| ≤ Γ_B` asked only where `v ≠ 0`** (the connection term
`accTerm` is linear in `v z`, so it vanishes where `v` does). The proof is that of
`ScatCollarPoincare3D.collar_poincare`; only the last bullet changes. The same variant is
`LateralZonePoincare3D.collar_poincare_two` (draft #1772) in its two-set form. -/
theorem collar_poincare_nz (G : CollarGeom ch r) {F : ℝ} (hF : 0 < F) {v : E3 → Vec3C}
    (hv : ContDiff ℝ 1 v) (hv0 : ∀ p ∈ G.S₂ \ G.A, v p = 0) {ΓB : ℝ} (hΓ0 : 0 ≤ ΓB)
    (hΓ : ∀ z ∈ G.S₂, v z ≠ 0 → ∀ k i j, |ch.Γs z k i j| ≤ ΓB)
    (hfin : ∫⁻ p in G.A, ‖v p‖ₑ ^ 2 ∂ch.measureF r ≠ ∞)
    (hsmall : G.Clin * Fintype.card G.ι *
      ((G.J * ENNReal.ofReal (2 * Real.exp (-(2 * (F * G.cone) * G.L)))) * 9 +
        2 * (G.J * ENNReal.ofReal (2 / (F * G.cone) ^ 2)) * ENNReal.ofReal (27 * ΓB) ^ 2) ≤ 2⁻¹) :
    ∫⁻ p in G.A, ‖v p‖ₑ ^ 2 ∂ch.measureF r ≤
      2 * (G.Clin * Fintype.card G.ι * (2 * (G.J * ENNReal.ofReal (2 / (F * G.cone) ^ 2))) *
        ∫⁻ p in G.S₂, (9 * ‖ch.dsF F v p‖ₑ) ^ 2 ∂ch.measureF r) := by
  set μ := ch.measureF r
  have : SFinite μ := by simp only [μ, ScatChart.measureF]; infer_instance
  have hκ : 0 < F * G.cone := mul_pos hF G.cone_pos
  have hL := G.L_pos
  have hvc := hv.continuous
  have hdsFm := measurable_dsF ch G.measurable_x F hvc
  have hsrcm : ∀ k, Measurable (src ch F v (G.dir k)) := fun k =>
    ((continuous_contr (G.dir k)).measurable.comp hdsFm).add
      (continuous_accTerm hvc (G.dir k)).measurable
  have hcm : ∀ k, Measurable (comp v (G.dir k)) := fun k => (continuous_comp hvc _).measurable
  -- the pointwise cone bound along each segment
  have hpt : ∀ k, ∀ p ∈ G.Ak k, ‖comp v (G.dir k) p‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * Real.exp (-(2 * (F * G.cone) * G.L))) *
        ‖comp v (G.dir k) (G.T k G.L p)‖ₑ ^ 2 + ENNReal.ofReal (2 / (F * G.cone)) *
        ∫⁻ s in Ioc (0 : ℝ) G.L, ENNReal.ofReal (Real.exp (-((F * G.cone) * s))) *
          ‖src ch F v (G.dir k) (G.T k s p)‖ₑ ^ 2 := by
    intro k p hp
    set d := G.dir k
    have hcT : ContinuousOn (fun s => G.T k s p) (Icc 0 G.L) := fun s hs =>
      (G.flow k p hp s hs).continuousAt.continuousWithinAt
    have hmaps : MapsTo (fun s => G.T k s p) (Icc 0 G.L) ch.region := fun s hs =>
      G.inRegion k p hp s hs
    have hgc : ContinuousOn (fun σ => gammaX ch d (G.T k σ p)) (Icc 0 G.L) :=
      (continuousOn_gammaX ch d).comp hcT hmaps
    set b : ℝ → ℂ := fun s => ((F * gammaX ch d (G.T k (projIcc 0 G.L hL.le s) p) : ℝ) : ℂ)
    have hb : Continuous b := by
      have : Continuous fun s => gammaX ch d (G.T k (projIcc 0 G.L hL.le s) p) :=
        hgc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
          fun s => (projIcc 0 G.L hL.le s).2
      exact Complex.continuous_ofReal.comp (continuous_const.mul this)
    have hpr : ∀ s ∈ Icc (0 : ℝ) G.L, ((projIcc 0 G.L hL.le s : Icc 0 G.L) : ℝ) = s :=
      fun s hs => by rw [projIcc_of_mem _ hs]
    have hbκ : ∀ s ∈ Icc (0 : ℝ) G.L, F * G.cone ≤ (b s).re := fun s hs => by
      simp only [b, Complex.ofReal_re, hpr s hs]
      exact mul_le_mul_of_nonneg_left (G.cone_le k p hp s hs) hF.le
    have hw : ContinuousOn (fun s => comp v d (G.T k s p)) (Icc 0 G.L) :=
      (continuous_comp hvc d).comp_continuousOn hcT
    have hh : ContinuousOn (fun s => src ch F v d (G.T k s p)) (Icc 0 G.L) := by
      have : ContinuousOn (src ch F v d) ch.region :=
        ((continuous_contr d).comp_continuousOn (continuousOn_dsF ch F hv)).add
          (continuous_accTerm hvc d).continuousOn
      exact this.comp hcT hmaps
    have hd : ∀ s ∈ Ioo (0 : ℝ) G.L, HasDerivAt (fun s => comp v d (G.T k s p))
        (src ch F v d (G.T k s p) + b s * comp v d (G.T k s p)) s := fun s hs => by
      have hs' := Ioo_subset_Icc_self hs
      have hder := hasDerivAt_comp_along ch F (G.flow k p hp s hs') (G.inRegion k p hp s hs')
        ((hv.differentiable one_ne_zero) _)
      convert hder using 1
      simp only [src, b, hpr s hs']
      ring
    have := pointwise_enorm_of_ode hκ hL.le hb hbκ hw hh hd
    simpa only [G.T_zero] using this
  -- the `L²` bound for each direction
  have hk : ∀ k, ∫⁻ p in G.Ak k, ‖comp v (G.dir k) p‖ₑ ^ 2 ∂μ ≤
      (G.J * ENNReal.ofReal (2 * Real.exp (-(2 * (F * G.cone) * G.L)))) *
        ∫⁻ p in G.S₂, ‖comp v (G.dir k) p‖ₑ ^ 2 ∂μ +
      (G.J * ENNReal.ofReal (2 / (F * G.cone) ^ 2)) *
        ∫⁻ p in G.S₂, ‖src ch F v (G.dir k) p‖ₑ ^ 2 ∂μ := fun k =>
    cone_l2_two (G.measurableSet_Ak k) (G.measurable_T k) (hcm k) (hsrcm k) hκ hL.le (G.push k)
      (hpt k)
  refine collar_assembly (μ := μ) G.measurableSet_A G.measurableSet_S₂ G.A_subset
    G.measurableSet_Ak (V := v) (W := fun k => comp v (G.dir k))
    (H := fun k => src ch F v (G.dir k)) (G := fun p => 9 * ‖ch.dsF F v p‖ₑ) hcm
    hvc.measurable.eNorm (measurable_const.mul hdsFm.eNorm) hk ?_ (Cw := 9) ?_
    (Cacc := ENNReal.ofReal (27 * ΓB)) ?_ hv0 hsmall hfin
  · intro p hp
    refine (G.select p hp (v p)).trans_eq ?_
    congr 1
  · intro k p _
    have h3 := norm_comp_le v (G.dir_le k) p
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), show (9 : ℝ≥0∞) = ENNReal.ofReal 9 by simp,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg (comp v (G.dir k) p)])
  · intro k p hp
    have hc := norm_contr_le (ch.dsF F v p) (G.dir_le k)
    have ha : ‖accTerm ch v (G.dir k) p‖ ≤ 27 * ΓB * ‖v p‖ := by
      by_cases hvp : v p = 0
      · have : accTerm ch v (G.dir k) p = 0 := by
          simp [accTerm, hvp]
        rw [this, hvp, norm_zero, norm_zero, mul_zero]
      · exact norm_accTerm_le ch v (G.dir_le k) (hΓ p hp hvp)
    have hH : ‖src ch F v (G.dir k) p‖ ≤ 9 * ‖ch.dsF F v p‖ + 27 * ΓB * ‖v p‖ :=
      (norm_add_le _ _).trans (add_le_add hc ha)
    have h0 : 0 ≤ 27 * ΓB := by linarith
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm]
    exact sq_bound_aux (norm_nonneg _) (norm_nonneg _) h0 (norm_nonneg _) hH

end NZ

/-! ## The collar geometry off the core -/

section Geom

variable {O : E3 ≃ₗᵢ[ℝ] E3} {r d η η₂ : ℝ} {G : Form3D} {hs : 0 < s₀ r d η}
  {hG : ThinCapDefs3D.SmoothMetric G} {ξ₂ Y a b : ℝ}

/-- The slack of the enlarged chart: `d r + s₀ + 2 ξ₂`. -/
def slack (r d η ξ₂ : ℝ) : ℝ := d * r + s₀ r d η + 2 * ξ₂

/-- The enlarged chart: same `x`, frame and connection, region `‖Ψ‖ < r + slack`. -/
abbrev bigChart (O : E3 ≃ₗᵢ[ℝ] E3) (r d η ξ₂ : ℝ) (G : Form3D) (hs : 0 < s₀ r d η)
    (hG : ThinCapDefs3D.SmoothMetric G) : ScatChart :=
  polarCapChart O r d η (slack r d η ξ₂) G hs hG

/-- The big box of flow time `1/(2 ξ₂)` lies in the enlarged chart's region. -/
theorem hbig_slack (hs : 0 < s₀ r d η) (hd : 0 ≤ d) (hr : 0 < r) (hξ₂ : 0 ≤ ξ₂) :
    ∀ w ∈ bigBox r d η (1 / 2) 0 ξ₂ Y, ‖Ψ O r d η w‖ < r + slack r d η ξ₂ := by
  refine hbig_of_sq hs hd hr.le (by unfold slack; positivity) (by norm_num) fun ρ hρ => ?_
  obtain ⟨h1, h2⟩ := hρ
  have h2' : ρ ≤ s₀ r d η + 2 * ξ₂ := by
    have : ξ₂ / (1 - 1 / 2) = 2 * ξ₂ := by ring
    linarith
  have hρ0 : 0 < ρ := by linarith
  have hq : 0 < √(1 + (Y + marg (1 / 2)) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have ht : 0 ≤ 2 * d * r * ρ / √(1 + (Y + marg (1 / 2)) ^ 2) := by positivity
  unfold slack
  nlinarith [mul_nonneg hd hr.le]

/-- **The off-core collar geometry.** `A` is any measurable set in the box
`0 < x ≤ ξ₂, |y| ≤ Y` that misses the core. Directions `secDir`, sets `A_{σ,k} = A ∩ sector σ`,
`S₂ = bigBox \ core`, `C_lin = 14`, `L = 1/(2 ξ₂)`, `J = 2^{|2ν-3|}`, `cone = 1`; the field
`Γ_B` is a compactness bound on the big box (it is not used by `collar_poincare_nz`). -/
def outerGeom (O : E3 ≃ₗᵢ[ℝ] E3) (r d η ξ₂ Y a b : ℝ) (G : Form3D) (hs : 0 < s₀ r d η)
    (hG : ThinCapDefs3D.SmoothMetric G) (ν : ℝ) (hd : 0 ≤ d) (hr : 0 < r) (hξ₂ : 0 < ξ₂)
    (A : Set E3) (hA : MeasurableSet A) (hAb : A ⊆ box r d η 0 ξ₂ Y)
    (hAc : Disjoint A (core r d η a b)) :
    CollarGeom (bigChart O r d η ξ₂ G hs hG) ν where
  ι := Fin 4 × Fin 4
  dir q := secDir q.1 q.2
  dir_le q i := secDir_le q.1 q.2 i
  A := A
  S₂ := bigBox r d η (1 / 2) 0 ξ₂ Y \ core r d η a b
  measurableSet_A := hA
  measurableSet_S₂ := measurableSet_bigBox.diff (measurableSet_core a b)
  A_subset := fun p hp => ⟨box_subset_bigBox le_rfl (by norm_num) (by norm_num) (hAb hp),
    fun hpc => hAc.ne_of_mem hp hpc rfl⟩
  Ak q := A ∩ sector q.1
  measurableSet_Ak q := hA.inter (measurableSet_sector q.1)
  Clin := 14
  select p hp w := by
    obtain ⟨σ, hσ⟩ := exists_sector p
    refine (sec_select σ w).trans ?_
    gcongr
    rw [Fintype.sum_prod_type]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun σ' => ∑ k : Fin 4,
      (A ∩ sector σ').indicator (fun _ => ‖∑ j, (secDir σ' k j : ℂ) * w j‖ₑ ^ 2) p)
      (fun _ _ => by positivity) (Finset.mem_univ σ))
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [indicator_of_mem (show p ∈ A ∩ sector σ from ⟨hp, hσ⟩)]
  L := 1 / 2 / ξ₂
  L_pos := by positivity
  T q := flowMap r d η (secDir q.1 q.2)
  measurable_T q := measurable_flowMap2 _
  T_zero q p := flowMap_zero hs _ p
  flow q p hp s hsL := by
    obtain ⟨hx, hu1, -, -⟩ := flow_bounds hs le_rfl (by norm_num) (by norm_num)
      (secDir_sq q.1 q.2) (hAb hp.1) hsL
    exact hasDerivAt_flowMap hs (secDir_zero q.1 q.2) hx.le (by linarith)
  inRegion q p hp s hsL := bigBox_subset_region le_rfl (hbig_slack hs hd hr hξ₂.le)
    (flow_bounds hs le_rfl (by norm_num) (by norm_num) (secDir_sq q.1 q.2) (hAb hp.1) hsL).2.2.2
  J := ENNReal.ofReal (2 ^ |2 * ν - 3|)
  push q s hsL g hg := by
    have hAb' : A ∩ sector q.1 ⊆ box r d η 0 ξ₂ Y := inter_subset_left.trans hAb
    have hgm : Measurable ((core r d η a b)ᶜ.indicator g) :=
      hg.indicator (measurableSet_core a b).compl
    have e1 : ∫⁻ p in A ∩ sector q.1, g (flowMap r d η (secDir q.1 q.2) s p)
        ∂(bigChart O r d η ξ₂ G hs hG).measureF ν =
        ∫⁻ p in A ∩ sector q.1, (core r d η a b)ᶜ.indicator g
          (flowMap r d η (secDir q.1 q.2) s p) ∂(bigChart O r d η ξ₂ G hs hG).measureF ν := by
      refine setLIntegral_congr_fun (hA.inter (measurableSet_sector q.1)) fun p hp => ?_
      rw [indicator_of_mem]
      exact flowMap_notMem_core hs hAb hAc hp.1 hp.2 q.2 hsL
    rw [e1]
    refine (push_flowMap hs (fun _ => rfl) ν le_rfl (by norm_num) (by norm_num)
      (bigBox_subset_region le_rfl (hbig_slack hs hd hr hξ₂.le)) (secDir_sq q.1 q.2)
      (hA.inter (measurableSet_sector q.1)) hAb' hsL _ hgm).trans_eq ?_
    congr 1
    rw [lintegral_indicator (measurableSet_core a b).compl,
      Measure.restrict_restrict (measurableSet_core a b).compl,
      show (core r d η a b)ᶜ ∩ bigBox r d η (1 / 2) 0 ξ₂ Y =
        bigBox r d η (1 / 2) 0 ξ₂ Y \ core r d η a b by rw [Set.sdiff_eq, Set.inter_comm]]
  cone := 1
  cone_pos := one_pos
  cone_le q p hp s hsL := by
    have hm := bigBox_subset_region (O := O) (G := G) (hs := hs) (hG := hG) le_rfl
      (hbig_slack hs hd hr hξ₂.le)
      (flow_bounds hs le_rfl (by norm_num) (by norm_num) (secDir_sq q.1 q.2) (hAb hp.1)
        hsL).2.2.2
    rw [gammaX_polarCap (secDir_zero q.1 q.2) hm.1.ne']
  ΓB := Classical.choose (exists_Γs_bound (O := O) (η₂ := slack r d η ξ₂) (G := G) (hs := hs)
    (hG := hG) (ξ₂ := ξ₂) (Y := Y) (ξ₁ := 0) (ℓ := 1 / 2) le_rfl (by norm_num))
  Γs_le z hz := Classical.choose_spec (exists_Γs_bound (O := O) (η₂ := slack r d η ξ₂) (G := G)
    (hs := hs) (hG := hG) (ξ₂ := ξ₂) (Y := Y) (ξ₁ := 0) (ℓ := 1 / 2) le_rfl (by norm_num)) z hz.1
  measurable_x := (contDiff_xc (n := 0)).continuous.measurable

end Geom

/-! ## The estimate on one chart -/

section Chart

variable {O : E3 ≃ₗᵢ[ℝ] E3} {r d η η₂ : ℝ} {G : Form3D} {hs : 0 < s₀ r d η}
  {hG : ThinCapDefs3D.SmoothMetric G}

/-- Two charts with the same `x` give the same `μ_ν` on a set inside both regions. -/
lemma measureF_restrict_eq {ch ch' : ScatChart} (hx : ∀ z, ch.x z = ch'.x z) (ν : ℝ)
    {S : Set E3} (hS : MeasurableSet S) (h1 : S ⊆ ch.region) (h2 : S ⊆ ch'.region) :
    (ch'.measureF ν).restrict S = (ch.measureF ν).restrict S := by
  simp only [ScatChart.measureF]
  rw [restrict_withDensity hS, restrict_withDensity hS]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem hS] with z hz
  simp only [ScatChart.dens, ScatChart.weight, indicator_of_mem (h1 hz),
    indicator_of_mem (h2 hz), hx]

lemma region_mono {η₂' : ℝ} (h : η₂ ≤ η₂') :
    region O r d η η₂ ⊆ region O r d η η₂' := fun _ hw => ⟨hw.1, hw.2.trans_le (by linarith)⟩

/-- **The outward Poincaré estimate on one chart**: for a test field `v` of the chart
`polarCapChart O r d η η₂`, whose region lies in the box `0 < x ≤ ξ₂, |y| ≤ Y`, with
`|Γs| ≤ Γ_B` on the region and `hsmall`:
`∫_{region \ core} ‖v‖² ≤ 2·14·16·2J(2/F²) ∫_{region \ core} (9 ‖dsF v‖)²`. -/
theorem outer_poincare_chart (ν : ℝ) {ξ₂ Y a b ΓB F : ℝ} (hd : 0 ≤ d) (hr : 0 < r)
    (hξ₂ : 0 < ξ₂) (hη₂ : η₂ ≤ slack r d η ξ₂) (hreg : region O r d η η₂ ⊆ box r d η 0 ξ₂ Y)
    (hΓ0 : 0 ≤ ΓB)
    (hΓ : ∀ z ∈ region O r d η η₂, ∀ k i j, |(polarCapChart O r d η η₂ G hs hG).Γs z k i j| ≤ ΓB)
    (hF : 0 < F)
    (hsmall : (14 : ℝ≥0∞) * 16 *
      ((ENNReal.ofReal (2 ^ |2 * ν - 3|) *
          ENNReal.ofReal (2 * Real.exp (-(2 * (F * 1) * (1 / 2 / ξ₂))))) * 9 +
        2 * (ENNReal.ofReal (2 ^ |2 * ν - 3|) * ENNReal.ofReal (2 / (F * 1) ^ 2)) *
          ENNReal.ofReal (27 * ΓB) ^ 2) ≤ 2⁻¹)
    {v : E3 → Vec3C} (hv : (polarCapChart O r d η η₂ G hs hG).IsTestField v) :
    ∫⁻ z in region O r d η η₂ \ core r d η a b, ‖v z‖ₑ ^ 2
        ∂(polarCapChart O r d η η₂ G hs hG).measureF ν ≤
      2 * (14 * 16 * (2 * (ENNReal.ofReal (2 ^ |2 * ν - 3|) * ENNReal.ofReal (2 / (F * 1) ^ 2)))) *
        ∫⁻ z in region O r d η η₂ \ core r d η a b,
          (9 * ‖(polarCapChart O r d η η₂ G hs hG).dsF F v z‖ₑ) ^ 2
          ∂(polarCapChart O r d η η₂ G hs hG).measureF ν := by
  set ch := polarCapChart O r d η η₂ G hs hG
  set ch' := bigChart O r d η ξ₂ G hs hG
  set A := region O r d η η₂ \ core r d η a b
  have hregO : IsOpen (region O r d η η₂) := ch.isOpen_region
  have hA : MeasurableSet A := hregO.measurableSet.diff (measurableSet_core a b)
  have hAb : A ⊆ box r d η 0 ξ₂ Y := sdiff_subset.trans hreg
  have hAc : Disjoint A (core r d η a b) := disjoint_sdiff_left
  set Gm := outerGeom O r d η ξ₂ Y a b G hs hG ν hd hr hξ₂ A hA hAb hAc
  have hR : region O r d η η₂ ⊆ ch'.region := region_mono hη₂
  have hμ : (ch'.measureF ν).restrict A = (ch.measureF ν).restrict A :=
    measureF_restrict_eq (ch := ch) (ch' := ch') (fun _ => rfl) ν hA sdiff_subset
      (sdiff_subset.trans hR)
  have hsupp : ∀ z, z ∉ region O r d η η₂ → v z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (hv.2.2 h)
  have hv0 : ∀ p ∈ Gm.S₂ \ Gm.A, v p = 0 := by
    rintro p ⟨⟨-, hpc⟩, hpA⟩
    exact hsupp p fun hp => hpA ⟨hp, hpc⟩
  have hΓ' : ∀ z ∈ Gm.S₂, v z ≠ 0 → ∀ k i j, |ch'.Γs z k i j| ≤ ΓB := fun z _ hz =>
    hΓ z (hv.2.2 (subset_tsupport _ (Function.mem_support.2 hz)))
  have hfin : ∫⁻ p in Gm.A, ‖v p‖ₑ ^ 2 ∂ch'.measureF ν ≠ ∞ := by
    change ∫⁻ p in A, ‖v p‖ₑ ^ 2 ∂ch'.measureF ν ≠ ∞
    rw [hμ]
    refine ne_top_of_le_ne_top ?_ (setLIntegral_le_lintegral _ _)
    rw [CollarDecayDsF3D.lintegral_enorm_sq_eq (CollarDecayDsF3D.memLp_testField ν hv)]
    exact ENNReal.ofReal_ne_top
  have hcard : (Fintype.card Gm.ι : ℝ≥0∞) = 16 := by
    change (Fintype.card (Fin 4 × Fin 4) : ℝ≥0∞) = 16
    simp
  have key := collar_poincare_nz Gm hF (hv.1.of_le (by simp)) hv0 hΓ0 hΓ' hfin
    (by rw [hcard]; exact hsmall)
  rw [hcard] at key
  change ∫⁻ p in A, ‖v p‖ₑ ^ 2 ∂ch'.measureF ν ≤ _ at key
  rw [hμ] at key
  refine key.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_right ?_ _
  -- the right side: `dsF v = 0` off the true region, and the measures agree on `A`
  have hS : MeasurableSet Gm.S₂ := Gm.measurableSet_S₂
  calc ∫⁻ p in Gm.S₂, (9 * ‖ch'.dsF F v p‖ₑ) ^ 2 ∂ch'.measureF ν
      = ∫⁻ p in Gm.S₂, A.indicator (fun p => (9 * ‖ch.dsF F v p‖ₑ) ^ 2) p ∂ch'.measureF ν := by
        refine setLIntegral_congr_fun hS fun p hp => ?_
        by_cases hpA : p ∈ A
        · rw [indicator_of_mem hpA]; rfl
        · rw [indicator_of_notMem hpA]
          have hpr : p ∉ region O r d η η₂ := fun h => hpA ⟨h, hp.2⟩
          change (9 * ‖ch.dsF F v p‖ₑ) ^ 2 = 0
          rw [ch.dsF_eq_zero_of_notMem_region F hv hpr]
          simp
    _ ≤ ∫⁻ p, A.indicator (fun p => (9 * ‖ch.dsF F v p‖ₑ) ^ 2) p ∂ch'.measureF ν :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ p in A, (9 * ‖ch.dsF F v p‖ₑ) ^ 2 ∂ch.measureF ν := by
        rw [lintegral_indicator hA, hμ]

end Chart

/-! ## Uniformly over a chart class -/

section Class

open MathlibExt.Analysis.Scattering.CollarOuterPoincareClass3D (lens_of_class metric_bounds_at
  hc_margin_of_le)
open MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D (abs_Γs_le)
open MathlibExt.Analysis.Scattering.CollarChristoffelBounds3D (chr_bounds_class_at X0)
open MathlibExt.Analysis.Scattering.LocalInjectivity3D (ChartAt)

/-- The `ENNReal` form of the smallness condition from a real one. -/
lemma hsmall_of_real {Jr E Q Γ : ℝ} (hJ : 0 ≤ Jr) (hE : 0 ≤ E) (hQ : 0 ≤ Q) (hΓ : 0 ≤ Γ)
    (h : 14 * 16 * ((Jr * E) * 9 + 2 * (Jr * Q) * (27 * Γ) ^ 2) ≤ 1 / 2) :
    (14 : ℝ≥0∞) * 16 * ((ENNReal.ofReal Jr * ENNReal.ofReal E) * 9 +
      2 * (ENNReal.ofReal Jr * ENNReal.ofReal Q) * ENNReal.ofReal (27 * Γ) ^ 2) ≤ 2⁻¹ := by
  have e : ENNReal.ofReal (14 * 16 * ((Jr * E) * 9 + 2 * (Jr * Q) * (27 * Γ) ^ 2)) =
      (14 : ℝ≥0∞) * 16 * ((ENNReal.ofReal Jr * ENNReal.ofReal E) * 9 +
        2 * (ENNReal.ofReal Jr * ENNReal.ofReal Q) * ENNReal.ofReal (27 * Γ) ^ 2) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul hJ, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul hJ, ENNReal.ofReal_pow (by positivity)]
    simp
  rw [← e, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp]
  exact ENNReal.ofReal_le_ofReal h

/-- The constant of the chart estimate, as one real number. -/
lemma const_eq {Jr F : ℝ} (hJ : 0 ≤ Jr) (hF : 0 < F) :
    2 * (14 * 16 * (2 * (ENNReal.ofReal Jr * ENNReal.ofReal (2 / (F * 1) ^ 2)))) * 81 =
      ENNReal.ofReal (145152 * Jr / F ^ 2) := by
  rw [show 145152 * Jr / F ^ 2 = 2 * (14 * 16 * (2 * (Jr * (2 / (F * 1) ^ 2)))) * 81 by
      field_simp; ring,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hJ]
  simp

/-- The real smallness condition for `F ≥ 448 J (9 + 2916 Γ²) + 1`, flow time `≥ 1`. -/
lemma small_real {Jr G F ξ₂ : ℝ} (hJ : 0 ≤ Jr) (hξ₂ : 0 < ξ₂) (hξ₂h : ξ₂ ≤ 1 / 2)
    (hF : 448 * Jr * (9 + 2916 * G ^ 2) + 1 ≤ F) :
    14 * 16 * ((Jr * (2 * Real.exp (-(2 * (F * 1) * (1 / 2 / ξ₂))))) * 9 +
      2 * (Jr * (2 / (F * 1) ^ 2)) * (27 * G) ^ 2) ≤ 1 / 2 := by
  have hP : 0 ≤ 448 * Jr * (9 + 2916 * G ^ 2) := by positivity
  have hF1 : 1 ≤ F := by linarith
  have hFpos : 0 < F := by linarith
  have hexp : 2 * Real.exp (-(2 * (F * 1) * (1 / 2 / ξ₂))) ≤ 1 / F := by
    have h1 : Real.exp (-(2 * (F * 1) * (1 / 2 / ξ₂))) ≤ Real.exp (-(2 * F)) := by
      refine Real.exp_le_exp.2 ?_
      have : 1 ≤ 1 / 2 / ξ₂ := by rw [le_div_iff₀ hξ₂]; linarith
      have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 2 * (F * 1))
      linarith
    have h2 : 2 * F ≤ Real.exp (2 * F) := by linarith [Real.add_one_le_exp (2 * F)]
    have h3 : Real.exp (-(2 * F)) = (Real.exp (2 * F))⁻¹ := Real.exp_neg _
    rw [h3] at h1
    have h4 : (Real.exp (2 * F))⁻¹ ≤ (2 * F)⁻¹ := inv_anti₀ (by positivity) h2
    calc 2 * Real.exp (-(2 * (F * 1) * (1 / 2 / ξ₂))) ≤ 2 * (2 * F)⁻¹ := by linarith
      _ = 1 / F := by field_simp
  have hq : 2 / (F * 1) ^ 2 ≤ 2 / F := by
    rw [mul_one]
    exact div_le_div_of_nonneg_left (by norm_num) hFpos (le_self_pow₀ hF1 (by norm_num))
  have hb1 : Jr * (2 * Real.exp (-(2 * (F * 1) * (1 / 2 / ξ₂)))) * 9 ≤ Jr * (1 / F) * 9 := by
    have := mul_le_mul_of_nonneg_left hexp hJ
    linarith
  have hb2 : 2 * (Jr * (2 / (F * 1) ^ 2)) * (27 * G) ^ 2 ≤ 2 * (Jr * (2 / F)) * (27 * G) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hq hJ
    have h27 : 0 ≤ (27 * G) ^ 2 := sq_nonneg _
    nlinarith
  have e : 14 * 16 * ((Jr * (1 / F)) * 9 + 2 * (Jr * (2 / F)) * (27 * G) ^ 2) =
      224 * Jr * (9 + 2916 * G ^ 2) / F := by field_simp; ring
  have hc : 224 * Jr * (9 + 2916 * G ^ 2) / F ≤ 1 / 2 := by
    rw [div_le_iff₀ hFpos]; linarith
  linarith

/-- **The outward Poincaré estimate, uniformly over a chart class.** With
`C_P = 145152 · 2^{|2r - 3|}` and explicit `F₀, η₁ > 0` depending on `K` only: for every chart of
height `η ≤ η₁`, every core `{x < a} ∩ {|y| < b}`, every `F ≥ F₀` and every test field,
`∫_{region \ core} ‖v‖² ≤ (C_P/F²) ∫_{region \ core} ‖dsF v‖²`. -/
theorem outer_poincare_class (K : LocalInjectivity3D.ChartClass) :
    ∃ CP : ℝ, 0 ≤ CP ∧ ∃ F₀ > 0, ∃ η₁ > 0, ∀ F, F₀ ≤ F → ∀ c : ChartAt K, c.η ≤ η₁ →
      ∀ a b : ℝ, ∀ v : E3 → Vec3C, c.ch.IsTestField v →
        ∫⁻ z in c.ch.region \ core c.rr c.d c.η a b, ‖v z‖ₑ ^ 2 ∂c.ch.measureF K.r ≤
          ENNReal.ofReal (CP / F ^ 2) *
            ∫⁻ z in c.ch.region \ core c.rr c.d c.η a b, ‖c.ch.dsF F v z‖ₑ ^ 2
              ∂c.ch.measureF K.r := by
  have hl₂ : 0 < K.l₂ := by have := K.lateral_room; linarith [K.lt_pos, K.lw_pos]
  have hrlo := K.rlo_pos
  have hdlo := K.dlo_pos
  have hm₄ := K.m₄_pos
  have hrhi : 0 < K.rhi := hrlo.trans_le K.rlo_le
  have hdhi : 0 < K.dhi := hdlo.trans_le K.dlo_le
  obtain ⟨Cm, hCm⟩ : ∃ Cm, Cm = 2 * (1 + K.dhi) * K.rhi + 2 * K.rhi * K.l₂ + K.l₂ ^ 2 :=
    ⟨_, rfl⟩
  have hCm0 : 0 ≤ Cm := by rw [hCm]; positivity
  obtain ⟨η₁, hη₁⟩ : ∃ η₁, η₁ = min K.ηbar (min (1 / 2) (min ((1 + K.dlo) * K.rlo / 2)
      (min (K.m₄ / (2 * (Cm + 1))) (1 / (2 * (1 + K.l₂)))))) := ⟨_, rfl⟩
  have hη1 : 0 < η₁ := by
    rw [hη₁]
    exact lt_min K.ηbar_pos (lt_min (by norm_num) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  have hη1b : η₁ ≤ K.ηbar := hη₁ ▸ min_le_left _ _
  have hη1h : η₁ ≤ 1 / 2 := hη₁ ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hη1r : η₁ ≤ (1 + K.dlo) * K.rlo / 2 :=
    hη₁ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη1m : η₁ ≤ K.m₄ / (2 * (Cm + 1)) := hη₁ ▸ (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hη1l : η₁ ≤ 1 / (2 * (1 + K.l₂)) := hη₁ ▸ (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hη1lt : η₁ < (1 + K.dlo) * K.rlo := by
    have : 0 < (1 + K.dlo) * K.rlo := by positivity
    linarith
  have hX : 0 ≤ (1 + K.l₂) * η₁ := by positivity
  set ξ₂ := (1 + K.l₂) * η₁ with hξ₂def
  have hξ₂ : 0 < ξ₂ := by positivity
  have hξ₂h : ξ₂ ≤ 1 / 2 := by
    rw [hξ₂def]
    calc (1 + K.l₂) * η₁ ≤ (1 + K.l₂) * (1 / (2 * (1 + K.l₂))) := by gcongr
      _ = 1 / 2 := by field_simp
  set Ymax := 2 * K.dhi * K.rhi * ((1 + K.dhi) * K.rhi + (1 + K.l₂) * η₁) / (K.m₄ / 2)
  obtain ⟨D1, D2, D3, σ, hD1, hD2, hD3, hσ, hcb⟩ := chr_bounds_class_at (rlo := K.rlo)
    (rhi := K.rhi) (dlo := K.dlo) (dhi := K.dhi) (η₀ := η₁) (X := (1 + K.l₂) * η₁)
    (Ymax := Ymax) hrlo hdlo.le hη1.le hη1lt hX
  obtain ⟨Cref, hCref⟩ : ∃ Cref, Cref = X0 K.B K.cG D1 D2 σ := ⟨_, rfl⟩
  have hCref0 : 0 ≤ Cref := by
    have := K.B_nonneg; have := K.cG_pos
    rw [hCref]; simp only [X0]; positivity
  obtain ⟨G, hGdef⟩ : ∃ G, G = 2 * ((1 + K.l₂) * η₁) +
      ((1 + K.dhi) * K.rhi + (1 + K.l₂) * η₁) * Cref := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hGdef]; positivity
  set Jr : ℝ := 2 ^ |2 * K.r - 3| with hJr
  have hJ : 0 ≤ Jr := by positivity
  set F₀ : ℝ := 448 * Jr * (9 + 2916 * G ^ 2) + 1 with hF₀def
  have hF₀ : 0 < F₀ := by positivity
  refine ⟨145152 * Jr, by positivity, F₀, hF₀, η₁, hη1, fun F hF c hc a b v hv => ?_⟩
  have hFpos : 0 < F := hF₀.trans_le hF
  have hηp := c.η_pos
  have hηbar : c.η ∈ Ioc 0 K.ηbar := ⟨hηp, hc.trans hη1b⟩
  have hr := c.mem.rr_mem
  have hd := c.mem.d_mem
  have hrr0 : 0 < c.rr := c.mem.rr_pos
  have hsmall0 : c.η * (2 * (1 + c.d) * c.rr + 2 * c.rr * K.l₂ + K.l₂ ^ 2) ≤ K.m₄ / 2 := by
    have h1 : 2 * (1 + c.d) * c.rr + 2 * c.rr * K.l₂ + K.l₂ ^ 2 ≤ Cm := by
      have e1 : (1 + c.d) * c.rr ≤ (1 + K.dhi) * K.rhi :=
        mul_le_mul (by linarith [hd.2]) hr.2 hrr0.le (by linarith)
      have e2 : c.rr * K.l₂ ≤ K.rhi * K.l₂ := mul_le_mul_of_nonneg_right hr.2 hl₂.le
      rw [hCm]; linarith
    have h2 : c.η * (2 * (Cm + 1)) ≤ K.m₄ :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Cm + 1))).1 (hc.trans hη1m)
    calc _ ≤ c.η * Cm := mul_le_mul_of_nonneg_left h1 hηp.le
      _ ≤ K.m₄ / 2 := by linarith
  have hmar := hc_margin_of_le (rr := c.rr) (d := c.d) (η := c.η) (l₂ := K.l₂)
    c.mem.hc_margin hηp.le (by linarith) hsmall0
  have hΓ : ∀ z ∈ c.ch.region, ∀ k i j, |c.ch.Γs z k i j| ≤ G := by
    intro z hz k i j
    obtain ⟨hx0, hxX, hρ, hy⟩ := lens_of_class c hc hmar hz
    obtain ⟨hB0, hB1, hB2, hBc⟩ := metric_bounds_at c hηbar hz
    have hC : ∀ m a b, |chr (pullMetric c.O c.rr c.d c.η c.G) z m a b| ≤ Cref := fun m a b =>
      hCref ▸ (hcb K.B_nonneg K.cG_pos c.O c.rr c.d hr hd c.G (c.mem.smooth.of_le (by norm_num))
        c.mem.metric.coercive c.η hηp.le hc z hx0 hxX hy hB0 hB1 hB2 hBc m a b).1
    have hΓ := abs_Γs_le c.s₀_pos hx0 hC k i j
    change |(Γp c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z k i j +
      Γp c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) z k j i) / 2| ≤ G
    refine hΓ.trans ?_
    have := mul_le_mul_of_nonneg_right hρ hCref0
    rw [hGdef]; linarith
  have hreg : region c.O c.rr c.d c.η (K.l₂ * c.η) ⊆ box c.rr c.d c.η 0 ξ₂ Ymax := fun z hz => by
    obtain ⟨-, hxX, -, hy⟩ := lens_of_class c hc hmar hz
    exact ⟨hz.1, hxX, hy⟩
  have hη₂ : K.l₂ * c.η ≤ slack c.rr c.d c.η ξ₂ := by
    unfold slack s₀
    have h1 : c.η ≤ η₁ := hc
    have h2 : 0 ≤ c.d * c.rr := mul_nonneg c.mem.d_pos.le hrr0.le
    have h3 : 0 ≤ (1 + c.d) * c.rr := mul_nonneg (by linarith [c.mem.d_pos]) hrr0.le
    have h4 : K.l₂ * c.η ≤ K.l₂ * η₁ := mul_le_mul_of_nonneg_left h1 hl₂.le
    rw [hξ₂def]
    linarith
  have hsm := small_real hJ hξ₂ hξ₂h hF
  have hsmallE := hsmall_of_real hJ (by positivity) (by positivity) hG0 hsm
  have key := outer_poincare_chart (O := c.O) (r := c.rr) (d := c.d) (η := c.η)
    (η₂ := K.l₂ * c.η) (G := c.G) (hs := c.s₀_pos) (hG := c.mem.metric) K.r (a := a) (b := b)
    c.mem.d_pos.le hrr0 hξ₂ hη₂ hreg hG0 hΓ hFpos hsmallE hv
  refine key.trans (le_of_eq ?_)
  simp_rw [mul_pow (9 : ℝ≥0∞) _ 2]
  rw [lintegral_const_mul' _ _ (by simp), ← mul_assoc,
    show (9 : ℝ≥0∞) ^ 2 = 81 by norm_num, const_eq hJ hFpos]
  rfl

end Class

end MathlibExt.Analysis.Scattering.LateralOuterPoincare3D

end
