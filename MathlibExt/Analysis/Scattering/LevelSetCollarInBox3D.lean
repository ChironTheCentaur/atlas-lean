/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PolarChartFrameFacts3D

/-!
# The coordinate-gap collar lies in a box (tensor rigidity, rung 5c-in)

On the polar-cap chart, the lens `M = {‖Ψ‖ ≤ r}` is the region `x ≤ x_M(y)` below the graph
`x_M(y) = ρ_M(y) - s₀`, `ρ_M = d r cos θ + √(r² - d²r² sin²θ)`. In place of the scattering distance
to `M` (not available in Lean), the collar is cut by the **coordinate gap** `f = x - x_M(y)`:
`A = {x > 0, 0 < f < W, |y| ≤ Y}`.

## Main results

* `lt_norm_iff_gap_pos`: outside the lens iff `f > 0` (where the sphere meets the ray).
* `gapCollar_subset_box`: (i) `A ⊆ box 0 (η + W) Y`, since `x_M ≤ η`.
* `hbig_gapBox`: (ii) the box's flow margin lies in the chart region of a wider slack `η₂'`
  for `W < W₀ = (1 - ℓ)(K + S - s₀) - η`, with `K = d r/√(1 + (Y + marg ℓ)²)`,
  `S = √(K² - d²r² + (r + η₂')²)`.
* `collarInBox_gapCollar`: `CollarInBox` from (i) and the named input (iii) that `v = 0` on the
  margin outside `A`.
* `fderiv_gap_frame0`, `exists_frame_gap_bound`: `df(V₀) = x²` and `|df(Vᵢ)| ≤ C x` on `A`
  (`d ≤ 1`), the frame form of `|df|²_g = x⁴ + x²|∇x_M|²`.
* Witness `(r, d, η, η₂) = (1, 1, 1/10, 1/10)`, chart slack `η₂' = 3/10`, `ℓ = 1/8`, `Y = 1/2`,
  `W = 1/25`: `witness_W₀` (`W₀ > 1/25`), `witnessGapCollarGeom`, `witness_gapCollar_nonempty`,
  `witness_region_ynorm`.

The chart's slack `η₂'` only enlarges the chart region; the lens, `Σ` and the support of `v` stay
at `η₂`. No mathematical novelty is claimed: the collar construction follows
Stefanov–Uhlmann–Vasy (local and global boundary rigidity and tensor tomography, 2016–2018);
this file is a formalization.
-/

@[expose] public section

noncomputable section

open Set Real

namespace MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 Vec3C)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D
open MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D
open MathlibExt.Analysis.Scattering.PolarChartFrameFacts3D
open MathlibExt.Analysis.Scattering.ScatCollarPoincare3D (CollarGeom)

variable {O : E3 ≃ₗᵢ[ℝ] E3} {r d η : ℝ}

/-! ## The lens boundary as a graph `x = x_M(y)` -/

/-- `cos θ = 1/√(1 + |y|²)`. -/
def cosT (w : E3) : ℝ := (√(1 + w 1 ^ 2 + w 2 ^ 2))⁻¹

/-- The radius of the sphere `‖z‖ = r` along the ray of `y`: `ρ_M = d r cos θ + √(r² - d²r² sin²θ)`. -/
def ρM (r d : ℝ) (w : E3) : ℝ := d * r * cosT w + √(r ^ 2 - d ^ 2 * r ^ 2 * (1 - cosT w ^ 2))

/-- The lens boundary in the chart: `x_M(y) = ρ_M(y) - s₀`. -/
def xM (r d η : ℝ) (w : E3) : ℝ := ρM r d w - s₀ r d η

/-- The coordinate gap `f = x - x_M(y)`, which replaces the scattering distance to `M`. -/
def gap (r d η : ℝ) (w : E3) : ℝ := xc r d η w - xM r d η w

lemma cosT_pos (w : E3) : 0 < cosT w := inv_pos.2 (sqrt_one_add_pos w)

lemma cosT_le_one (w : E3) : cosT w ≤ 1 := by
  unfold cosT
  rw [inv_le_one₀ (sqrt_one_add_pos w)]
  exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)])

/-- The sphere `‖z‖ = r` lies at `x ≤ η`: `x_M ≤ (1 + d) r - s₀ = η`. -/
theorem xM_le (hd : 0 ≤ d) (hr : 0 ≤ r) (w : E3) : xM r d η w ≤ η := by
  have hc0 := (cosT_pos w).le
  have hc1 := cosT_le_one w
  have h1 : d * r * cosT w ≤ d * r := mul_le_of_le_one_right (by positivity) hc1
  have h2 : √(r ^ 2 - d ^ 2 * r ^ 2 * (1 - cosT w ^ 2)) ≤ r := by
    rw [Real.sqrt_le_left hr]
    have : 0 ≤ d ^ 2 * r ^ 2 * (1 - cosT w ^ 2) := by
      have : cosT w ^ 2 ≤ 1 := by nlinarith
      positivity
    linarith
  simp only [xM, ρM, s₀]
  linarith

/-- **Outside the lens ⟺ positive gap.** `‖Ψ w‖² - r² = (ρ - ρ_M)(ρ - ρ_M')` with the other root
`ρ_M' ≤ d r < s₀ ≤ ρ`, so `r < ‖Ψ w‖` iff `x > x_M(y)` (when the sphere meets the ray). -/
theorem norm_sq_sub_eq (hs : 0 < s₀ r d η) (w : E3)
    (hD : 0 ≤ r ^ 2 - d ^ 2 * r ^ 2 * (1 - cosT w ^ 2)) :
    ‖Ψ O r d η w‖ ^ 2 - r ^ 2 = (ρc r d η w - ρM r d w) *
      (ρc r d η w - (d * r * cosT w - √(r ^ 2 - d ^ 2 * r ^ 2 * (1 - cosT w ^ 2)))) := by
  have hsq := Real.sq_sqrt hD
  rw [norm_Ψ_sq hs]
  have hc : 2 * d * r * ρc r d η w / √(1 + w 1 ^ 2 + w 2 ^ 2) = 2 * d * r * ρc r d η w * cosT w := by
    rw [cosT, div_eq_mul_inv]
  rw [hc, ρM]
  set S := √(r ^ 2 - d ^ 2 * r ^ 2 * (1 - cosT w ^ 2))
  set c := cosT w
  set ρ := ρc r d η w
  have : (ρ - (d * r * c + S)) * (ρ - (d * r * c - S)) = (ρ - d * r * c) ^ 2 - S ^ 2 := by ring
  rw [this, hsq]
  ring

/-- **Outside the lens iff positive gap**, on the chart (`d, r ≥ 0`, `d r < s₀`). -/
theorem lt_norm_iff_gap_pos (hs : 0 < s₀ r d η) (hd : 0 ≤ d) (hr : 0 < r) (hdr : d * r < s₀ r d η)
    (w : E3) (hD : 0 ≤ r ^ 2 - d ^ 2 * r ^ 2 * (1 - cosT w ^ 2)) (hx : 0 ≤ xc r d η w) :
    r < ‖Ψ O r d η w‖ ↔ 0 < gap r d η w := by
  have hρ : s₀ r d η ≤ ρc r d η w := by rw [ρc_eq]; linarith
  have h2 : 0 < ρc r d η w - (d * r * cosT w - √(r ^ 2 - d ^ 2 * r ^ 2 * (1 - cosT w ^ 2))) := by
    have : d * r * cosT w ≤ d * r := mul_le_of_le_one_right (by positivity) (cosT_le_one w)
    have := Real.sqrt_nonneg (r ^ 2 - d ^ 2 * r ^ 2 * (1 - cosT w ^ 2))
    linarith
  have hgap : gap r d η w = ρc r d η w - ρM r d w := by
    simp only [gap, xM, ρc_eq]; ring
  have key := norm_sq_sub_eq (O := O) hs w hD
  rw [hgap]
  constructor
  · intro h
    have : 0 < ‖Ψ O r d η w‖ ^ 2 - r ^ 2 := by nlinarith
    rw [key] at this
    exact pos_of_mul_pos_left this h2.le
  · intro h
    have : 0 < ‖Ψ O r d η w‖ ^ 2 - r ^ 2 := by rw [key]; positivity
    nlinarith [norm_nonneg (Ψ O r d η w)]

/-! ## The collar and its box -/

/-- **The coordinate-gap collar** `A = {x > 0, 0 < x - x_M(y) < W, |y| ≤ Y}`. -/
def gapCollar (r d η W Y : ℝ) : Set E3 :=
  {w | 0 < xc r d η w ∧ 0 < gap r d η w ∧ gap r d η w < W ∧ ynorm w ≤ Y}

/-- **(i) The collar lies in the box** `0 < x ≤ η + W`, `|y| ≤ Y`. -/
theorem gapCollar_subset_box (hd : 0 ≤ d) (hr : 0 ≤ r) {W Y : ℝ} :
    gapCollar r d η W Y ⊆ box r d η 0 (η + W) Y := by
  rintro w ⟨h0, -, h2, h3⟩
  have := xM_le (η := η) hd hr w
  refine ⟨h0, ?_, h3⟩
  simp only [gap] at h2
  linarith


lemma continuous_cosT : Continuous cosT := by
  unfold cosT
  refine Continuous.inv₀ ?_ fun w => (sqrt_one_add_pos w).ne'
  have h1 := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (1 : Fin 3)
  have h2 := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (2 : Fin 3)
  exact ((continuous_const.add (h1.pow 2)).add (h2.pow 2)).sqrt

lemma continuous_gap : Continuous (gap r d η) := by
  unfold gap xM ρM
  have hc := continuous_cosT
  exact (contDiff_xc (n := 0)).continuous.sub
    (((continuous_const.mul hc).add ((continuous_const.sub
      (continuous_const.mul (continuous_const.sub (hc.pow 2)))).sqrt)).sub continuous_const)

lemma measurableSet_gapCollar {W Y : ℝ} : MeasurableSet (gapCollar r d η W Y) := by
  have hx := (contDiff_xc (r := r) (d := d) (η := η) (n := 0)).continuous
  have hg := continuous_gap (r := r) (d := d) (η := η)
  exact (isOpen_lt continuous_const hx).measurableSet.inter
    ((isOpen_lt continuous_const hg).measurableSet.inter
      ((isOpen_lt hg continuous_const).measurableSet.inter
        (isClosed_le continuous_ynorm continuous_const).measurableSet))

/-! ## (ii) The margin lies in a wider chart region, with an explicit `W₀` -/

/-- `K = d r / √(1 + (Y + marg ℓ)²)`, the value of `d r cos θ` at the edge of the big box. -/
def Kc (r d ℓ Y : ℝ) : ℝ := d * r / √(1 + (Y + marg ℓ) ^ 2)

/-- `S = √(K² - d²r² + (r + η₂')²)`. -/
def Sc (r d η₂' ℓ Y : ℝ) : ℝ := √(Kc r d ℓ Y ^ 2 - d ^ 2 * r ^ 2 + (r + η₂') ^ 2)

/-- **The explicit collar width** `W₀ = (1 - ℓ)(K + S - s₀) - η`: for `W < W₀` the margin of the
collar's box lies in the chart region of slack `η₂'`. -/
def W₀ (r d η η₂' ℓ Y : ℝ) : ℝ := (1 - ℓ) * (Kc r d ℓ Y + Sc r d η₂' ℓ Y - s₀ r d η) - η

/-- **(ii) `hbig` for the collar's box**, on the chart with slack `η₂'`, for `W < W₀`. -/
theorem hbig_gapBox (hs : 0 < s₀ r d η) (hd : 0 ≤ d) (hr : 0 ≤ r) {η₂' ℓ Y W : ℝ}
    (hη : 0 < r + η₂') (hℓ : ℓ < 1)
    (hdisc : 0 ≤ Kc r d ℓ Y ^ 2 - d ^ 2 * r ^ 2 + (r + η₂') ^ 2)
    (hlow : Kc r d ℓ Y - Sc r d η₂' ℓ Y < s₀ r d η) (hW : W < W₀ r d η η₂' ℓ Y) :
    ∀ w ∈ bigBox r d η ℓ 0 (η + W) Y, ‖Ψ O r d η w‖ < r + η₂' := by
  refine hbig_of_sq hs hd hr hη hℓ fun ρ ⟨h1, h2⟩ => ?_
  set K := Kc r d ℓ Y
  set S := Sc r d η₂' ℓ Y
  have hS2 : S ^ 2 = K ^ 2 - d ^ 2 * r ^ 2 + (r + η₂') ^ 2 := Real.sq_sqrt hdisc
  have hℓ1 : 0 < 1 - ℓ := by linarith
  have hK : 2 * d * r * ρ / √(1 + (Y + marg ℓ) ^ 2) = 2 * K * ρ := by
    simp only [K, Kc]; ring
  have hup : ρ < K + S := by
    have : (η + W) / (1 - ℓ) < K + S - s₀ r d η := by
      rw [div_lt_iff₀ hℓ1]; simp only [W₀] at hW; linarith
    linarith
  have hlo : K - S < ρ := by linarith
  rw [hK]
  nlinarith

/-- **The collar in a box, assembled.** For `W < W₀` and `v = 0` on the margin (`hv`, the named
input (iii)), `CollarInBox` holds for the coordinate-gap collar with `ξ₁ = 0`, `ξ₂ = η + W`. -/
theorem collarInBox_gapCollar (hd : 0 ≤ d) (hr : 0 ≤ r) {ℓ W Y : ℝ} {v : E3 → Vec3C}
    (hv : ∀ p ∈ bigBox r d η ℓ 0 (η + W) Y \ gapCollar r d η W Y, v p = 0) :
    CollarInBox r d η ℓ 0 (η + W) Y (gapCollar r d η W Y) v :=
  ⟨gapCollar_subset_box hd hr, hv⟩

/-! ## The gap is frame-Lipschitz and increases along `V₀` -/

/-- For `d ≤ 1` the sphere meets every ray: `r² - d²r² sin²θ > 0`. -/
lemma disc_pos (hd0 : 0 ≤ d) (hd : d ≤ 1) (hr : 0 < r) (w : E3) :
    0 < r ^ 2 - d ^ 2 * r ^ 2 * (1 - cosT w ^ 2) := by
  have hc := cosT_pos w
  have h1 : 1 - cosT w ^ 2 < 1 := by nlinarith
  have hd2 : d ^ 2 ≤ 1 := by nlinarith
  have : d ^ 2 * r ^ 2 * (1 - cosT w ^ 2) < r ^ 2 := by
    by_cases h : d = 0
    · simp [h]; positivity
    · have hd' : 0 < d ^ 2 * r ^ 2 := by positivity
      calc d ^ 2 * r ^ 2 * (1 - cosT w ^ 2) < d ^ 2 * r ^ 2 * 1 := by gcongr
        _ ≤ 1 * r ^ 2 := by nlinarith
        _ = r ^ 2 := one_mul _
  linarith

lemma contDiff_cosT {n : WithTop ℕ∞} : ContDiff ℝ n cosT := by
  unfold cosT
  have h1 : ContDiff ℝ n fun w : E3 => w 1 := contDiff_coord 1
  have h2 : ContDiff ℝ n fun w : E3 => w 2 := contDiff_coord 2
  exact (((contDiff_const.add (h1.pow 2)).add (h2.pow 2)).sqrt fun w =>
    (one_add_sq_pos w).ne').inv fun w => (sqrt_one_add_pos w).ne'

lemma contDiff_xM {n : WithTop ℕ∞} (hd0 : 0 ≤ d) (hd : d ≤ 1) (hr : 0 < r) :
    ContDiff ℝ n (xM r d η) := by
  unfold xM ρM
  have hc := contDiff_cosT (n := n)
  exact ((contDiff_const.mul hc).add ((contDiff_const.sub (contDiff_const.mul
    (contDiff_const.sub (hc.pow 2)))).sqrt fun w => (disc_pos hd0 hd hr w).ne')).sub
    contDiff_const

/-- `x_M` does not depend on `w₀`: its derivative along `e₀` vanishes. -/
lemma fderiv_xM_e0 (hd0 : 0 ≤ d) (hd : d ≤ 1) (hr : 0 < r) (w : E3) :
    fderiv ℝ (xM r d η) w (e 0) = 0 := by
  have hdiff : DifferentiableAt ℝ (xM r d η) (w + (0 : ℝ) • e 0) :=
    ((contDiff_xM (n := 1) hd0 hd hr).differentiable one_ne_zero) _
  have hline : HasDerivAt (fun t : ℝ => w + t • e 0) (e 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e 0)).const_add w
  have h1 := hdiff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have hconst : (fun t : ℝ => xM r d η (w + t • e 0)) = fun _ => xM r d η w := by
    funext t
    simp [xM, ρM, cosT, e_apply]
  rw [Function.comp_def, hconst, zero_smul, add_zero] at h1
  exact (h1.unique (hasDerivAt_const _ _)).trans rfl

/-- **The gap increases along `V₀ = (x²/ρ) ∂_{w₀}`**: `df(V₀) = x² > 0` (`d ≤ 1`). -/
theorem fderiv_gap_frame0 (hs : 0 < s₀ r d η) (hd0 : 0 ≤ d) (hd : d ≤ 1) (hr : 0 < r) (w : E3) :
    fderiv ℝ (gap r d η) w (frame r d η w 0) = xc r d η w ^ 2 := by
  have hx := ((contDiff_xc (r := r) (d := d) (η := η) (n := 1)).differentiable one_ne_zero) w
  have hM := ((contDiff_xM (η := η) (n := 1) hd0 hd hr).differentiable one_ne_zero) w
  rw [show gap r d η = fun w => xc r d η w - xM r d η w from rfl, fderiv_fun_sub hx hM]
  simp only [ContinuousLinearMap.sub_apply, frame, map_smul, fderiv_xc, fderiv_xM_e0 hd0 hd hr,
    smul_eq_mul, mul_zero, sub_zero, e_apply, ite_true, mul_one, scale]
  have hρ := (ρc_pos hs w).ne'
  field_simp

/-- **The gap is frame-Lipschitz on the collar**: `|df(Vᵢ)| ≤ C x` for `i ≠ 0` (`C` from
compactness, a bound for `|∇ x_M|`), together with `df(V₀) = x²`; so
`|df|² = x⁴ + x²|∇x_M|²` in the frame is bounded on the collar. -/
theorem exists_frame_gap_bound (hs : 0 < s₀ r d η) (hd0 : 0 ≤ d) (hd : d ≤ 1) (hr : 0 < r)
    (W Y : ℝ) : ∃ C, ∀ w ∈ gapCollar r d η W Y, ∀ i : Fin 3, i ≠ 0 →
      |fderiv ℝ (gap r d η) w (frame r d η w i)| ≤ C * xc r d η w := by
  have hM := contDiff_xM (η := η) (n := 1) hd0 hd hr
  have hcont : Continuous fun w => ‖fderiv ℝ (xM r d η) w‖ :=
    (hM.continuous_fderiv one_ne_zero).norm
  have hB : Bornology.IsBounded (box r d η 0 (η + W) Y) :=
    (isBounded_bigBox (ℓ := 0) (Y := Y) hs le_rfl (by norm_num)).subset
      (box_subset_bigBox le_rfl le_rfl (by norm_num))
  obtain ⟨C, hC⟩ := hB.isCompact_closure.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨C, fun w hw i hi => ?_⟩
  have hwb := gapCollar_subset_box (η := η) hd0 hr.le hw
  have hx := ((contDiff_xc (r := r) (d := d) (η := η) (n := 1)).differentiable one_ne_zero) w
  have hMw := (hM.differentiable one_ne_zero) w
  have hx0 : 0 < xc r d η w := hw.1
  rw [show gap r d η = fun w => xc r d η w - xM r d η w from rfl, fderiv_fun_sub hx hMw]
  simp only [ContinuousLinearMap.sub_apply, frame, map_smul, fderiv_xc, smul_eq_mul, e_apply,
    scale, hi, Ne.symm hi, ite_false, mul_zero, zero_sub, abs_neg]
  have hn : ‖fderiv ℝ (xM r d η) w‖ ≤ C := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hC w (subset_closure hwb)
  have he : |fderiv ℝ (xM r d η) w (e i)| ≤ ‖fderiv ℝ (xM r d η) w‖ := by
    have := (fderiv ℝ (xM r d η) w).le_opNorm (e i)
    rw [Real.norm_eq_abs] at this
    have h1 : ‖e i‖ = 1 := by simp [e]
    simpa [h1] using this
  rw [abs_mul, abs_of_pos hx0, mul_comm, abs_neg]
  exact mul_le_mul_of_nonneg_right (he.trans hn) hx0.le


/-! ## Witness: `(r, d, η, η₂) = (1, 1, 1/10, 1/10)`, chart slack `η₂' = 3/10` -/

/-- `K² = 49/65` at `Y = 1/2`, `ℓ = 1/8` (`Y + marg ℓ = 4/7`). -/
lemma witness_Kc : Kc 1 1 (1 / 8) (1 / 2) = 7 / √65 := by
  have h : (1 : ℝ) + (1 / 2 + marg (1 / 8)) ^ 2 = 65 / 49 := by norm_num [marg]
  rw [Kc, h, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 49),
    show √(49 : ℝ) = 7 by rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  field_simp

lemma witness_Kc_sq : Kc 1 1 (1 / 8) (1 / 2) ^ 2 = 49 / 65 := by
  rw [witness_Kc, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- **`c(η₂') > 0` for the witness**: `W₀ > 1/25` at `η₂' = 3/10` (`W₀ = 0.04861…`). -/
theorem witness_W₀ : 1 / 25 < W₀ 1 1 (1 / 10) (3 / 10) (1 / 8) (1 / 2) := by
  have hK : 8681 / 10000 ≤ Kc 1 1 (1 / 8) (1 / 2) := by
    rw [witness_Kc, le_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    have : √65 ≤ 8063 / 1000 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hS : 12015 / 10000 ≤ Sc 1 1 (3 / 10) (1 / 8) (1 / 2) := by
    rw [Sc, witness_Kc_sq]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hs : s₀ 1 1 (1 / 10) = 19 / 10 := by norm_num [s₀]
  rw [W₀, hs]
  nlinarith

theorem witness_hbig :
    ∀ w ∈ bigBox 1 1 (1 / 10) (1 / 8) 0 (1 / 10 + 1 / 25) (1 / 2),
      ‖Ψ (LinearIsometryEquiv.refl ℝ E3) 1 1 (1 / 10) w‖ < 1 + 3 / 10 := by
  have hs : s₀ 1 1 (1 / 10) = 19 / 10 := by norm_num [s₀]
  refine hbig_gapBox s₀_witness zero_le_one zero_le_one (by norm_num) (by norm_num)
    (by rw [witness_Kc_sq]; norm_num) ?_ witness_W₀
  have hK : Kc 1 1 (1 / 8) (1 / 2) ≤ 1 := by
    rw [witness_Kc, div_le_one (Real.sqrt_pos.2 (by norm_num))]
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have := Real.sqrt_nonneg (Kc 1 1 (1 / 8) (1 / 2) ^ 2 - 1 ^ 2 * 1 ^ 2 + (1 + 3 / 10) ^ 2)
  rw [hs, Sc]
  linarith

/-- The witness chart, with slack `η₂' = 3/10`. -/
abbrev gapWitnessChart := polarCapChart (LinearIsometryEquiv.refl ℝ E3) 1 1 (1 / 10) (3 / 10)
  (fun _ => innerSL ℝ) s₀_witness smoothMetric_euclid

/-- **The coordinate-gap collar's geometry on the witness chart**: collar width `W = 1/25`,
`|y| ≤ 1/2` (which contains the `η₂ = 1/10` region's `y`-extent `√(72)/17`), margin `ℓ = 1/8`. -/
def witnessGapCollarGeom (ν : ℝ) : CollarGeom gapWitnessChart ν :=
  polarCollarGeom (LinearIsometryEquiv.refl ℝ E3) 1 1 (1 / 10) (3 / 10) (fun _ => innerSL ℝ)
    s₀_witness smoothMetric_euclid ν (1 / 8) (by norm_num) (by norm_num) le_rfl
    (by norm_num) witness_hbig _ measurableSet_gapCollar
    (gapCollar_subset_box zero_le_one zero_le_one)

/-- The `η₂ = 1/10` region's `y`-extent fits the witness collar's `|y| ≤ 1/2`. -/
theorem witness_region_ynorm (w : E3)
    (hw : w ∈ region (LinearIsometryEquiv.refl ℝ E3) 1 1 (1 / 10) (1 / 10)) : ynorm w ≤ 1 / 2 := by
  have h := (witness_region_subset_box hw).2.2
  refine h.trans ?_
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

/-- The witness gap collar is nonempty: `(log (101/95), 0, 0)` has `x = 3/25`, `x_M = 1/10`. -/
theorem witness_gapCollar_nonempty : (gapCollar 1 1 (1 / 10) (1 / 25) (1 / 2)).Nonempty := by
  refine ⟨!₂[Real.log (101 / 95), 0, 0], ?_⟩
  have hexp : rexp ((!₂[Real.log (101 / 95), 0, 0] : E3) 0) = 101 / 95 := by
    simp [Real.exp_log (by norm_num : (0 : ℝ) < 101 / 95)]
  have hx : xc 1 1 (1 / 10) (!₂[Real.log (101 / 95), 0, 0] : E3) = 3 / 25 := by
    simp only [xc, hexp, s₀]; norm_num
  have hc : cosT (!₂[Real.log (101 / 95), 0, 0] : E3) = 1 := by simp [cosT]
  have hM : xM 1 1 (1 / 10) (!₂[Real.log (101 / 95), 0, 0] : E3) = 1 / 10 := by
    simp only [xM, ρM, hc, s₀]; norm_num
  have hy : ynorm (!₂[Real.log (101 / 95), 0, 0] : E3) = 0 := by simp [ynorm]
  refine ⟨by rw [hx]; norm_num, ?_, ?_, by rw [hy]; norm_num⟩ <;>
    simp only [gap, hx, hM] <;> norm_num

end MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D

end
