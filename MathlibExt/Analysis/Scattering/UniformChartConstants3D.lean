/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D
public import MathlibExt.Analysis.Scattering.CurvedRayIntegralToKernelCoV3D

/-!
# Uniform chart constants for the small-`η` family (tensor rigidity)

Done: the reference bound `C_ref` of `Γs_le_uniform` exists (compactness of `refSet`), so the
frame connection bound `Γ_B` holds on every chart of the family with no hypothesis left
(`exists_Γs_le_uniform`).

## Main results

* `isCompact_refSet`: `refSet r d η₀ X Ymax` is compact once `0 ≤ η₀ < (1 + d) r`.
* `exists_Cref`: a `C³` metric `G` (`SmoothMetric`) has one bound `C_ref` on the coordinate
  Christoffel symbols of the reference chart `η = 0` over `refSet`.
* `exists_Γs_le_uniform`: hence one bound on `Γs` for every `η ∈ [0, η₀]`.
* Control `not_isBounded_refSet`: at `η₀ = (1 + d) r` the set is unbounded (so the hypothesis
  `η₀ < (1 + d) r` cannot be dropped).

No mathematical novelty is claimed: this is the compactness step of the chart family of
P. Stefanov, G. Uhlmann, A. Vasy (J. Anal. Math. 136 (2018), arXiv:1410.5145).
-/

@[expose] public section

noncomputable section

open Set Real

namespace MathlibExt.Analysis.Scattering.UniformChartConstants3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D
open MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D
open MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D
open MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D (cosT xM ρM gap cosT_pos
  lt_norm_iff_gap_pos disc_pos)

variable {O : E3 ≃ₗᵢ[ℝ] E3} {r d η : ℝ}

/-! ## `refSet` is compact -/

lemma continuous_ynorm : Continuous ynorm := by
  unfold ynorm
  exact Real.continuous_sqrt.comp
    (((contDiff_coord (n := 0) 1).continuous.pow 2).add
      ((contDiff_coord (n := 0) 2).continuous.pow 2))

lemma isClosed_refSet (η₀ X Ymax : ℝ) : IsClosed (refSet r d η₀ X Ymax) := by
  have hx : Continuous (xc r d 0) := (contDiff_xc (n := 0)).continuous
  exact (isClosed_le continuous_const hx).inter
    ((isClosed_le hx continuous_const).inter (isClosed_le continuous_ynorm continuous_const))

lemma abs_coord_le_ynorm (w : E3) : |w 1| ≤ ynorm w ∧ |w 2| ≤ ynorm w := by
  unfold ynorm
  constructor
  · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (w 2)])
  · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (w 1)])

/-- The first coordinate is bounded on `refSet`: `log(1 - η₀/s₀) ≤ w₀ ≤ log(1 + X/s₀)`. -/
lemma w0_mem_refSet {η₀ X Ymax : ℝ} (hs : 0 < s₀ r d 0) (hη : η₀ < s₀ r d 0) {w : E3}
    (hw : w ∈ refSet r d η₀ X Ymax) :
    Real.log (1 - η₀ / s₀ r d 0) ≤ w 0 ∧ w 0 ≤ Real.log (1 + X / s₀ r d 0) := by
  obtain ⟨h1, h2, -⟩ := hw
  simp only [xc] at h1 h2
  have hpos : 0 < 1 - η₀ / s₀ r d 0 := by
    rw [sub_pos, div_lt_one hs]; exact hη
  constructor
  · rw [Real.log_le_iff_le_exp hpos, div_eq_mul_inv]
    have : -η₀ ≤ s₀ r d 0 * (rexp (w 0) - 1) := h1
    have hi : s₀ r d 0 * (s₀ r d 0)⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
    nlinarith [inv_pos.2 hs]
  · have h3 : s₀ r d 0 * rexp (w 0) ≤ s₀ r d 0 + X := by nlinarith
    have hq : 1 + X / s₀ r d 0 = (s₀ r d 0 + X) / s₀ r d 0 := by field_simp
    have hpos' : 0 < 1 + X / s₀ r d 0 := by
      rw [hq]; exact div_pos (by nlinarith [exp_pos (w 0)]) hs
    rw [Real.le_log_iff_exp_le hpos', hq, le_div_iff₀ hs]
    linarith

/-- **`refSet` is compact** for `η₀ < s₀(0) = (1 + d) r`. -/
theorem isCompact_refSet {η₀ X Ymax : ℝ} (hs : 0 < s₀ r d 0) (hη : η₀ < s₀ r d 0) :
    IsCompact (refSet r d η₀ X Ymax) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_refSet η₀ X Ymax) ?_
  set B := |Real.log (1 - η₀ / s₀ r d 0)| + |Real.log (1 + X / s₀ r d 0)|
  refine (Metric.isBounded_closedBall (x := (0 : E3)) (r := B + 2 * |Ymax|)).subset ?_
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨hl, hu⟩ := w0_mem_refSet hs hη hw
  have h0 : |w 0| ≤ B := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log (1 - η₀ / s₀ r d 0)),
        abs_nonneg (Real.log (1 + X / s₀ r d 0))]
    · linarith [le_abs_self (Real.log (1 + X / s₀ r d 0)),
        abs_nonneg (Real.log (1 - η₀ / s₀ r d 0))]
  obtain ⟨h1, h2⟩ := abs_coord_le_ynorm w
  have hy : ynorm w ≤ |Ymax| := hw.2.2.trans (le_abs_self _)
  have hn : ‖w‖ ≤ |w 0| + |w 1| + |w 2| := by
    have hsq : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
    have hpos : 0 ≤ |w 0| + |w 1| + |w 2| := by positivity
    by_contra hc
    have hc := not_le.1 hc
    nlinarith [sq_abs (w 0), sq_abs (w 1), sq_abs (w 2), abs_nonneg (w 0),
      abs_nonneg (w 1), abs_nonneg (w 2), norm_nonneg w]
  linarith

/-! ## The reference bound `C_ref` -/

section Cref

variable {G : Form3D}

/-- The Christoffel symbols of a pulled-back `C¹` coercive metric are continuous. -/
lemma continuous_chr_pullMetric (hG : ContDiff ℝ 1 G) (hGc : ∀ z, IsCoercive (G z))
    (hs : 0 < s₀ r d η) (k i j : Fin 3) :
    Continuous fun w => chr (pullMetric O r d η G) w k i j  := by
  have hP : ContDiff ℝ (0 + 1) (pullMetric O r d η G) := by
    simpa using contDiff_pullMetric (O := O) (r := r) (d := d) (η := η) hG
  exact (contDiff_chr hP (fun w a ha => pullMetric_pos hs hGc w a ha) k i j).continuous

/-- **`C_ref` exists**: for a `C¹` coercive metric `G`, one constant bounds every coordinate
Christoffel symbol of the reference chart `η = 0` on `refSet` (compact for `η₀ < (1 + d) r`). -/
theorem exists_Cref (hG : ContDiff ℝ 1 G) (hGc : ∀ z, IsCoercive (G z))
    {η₀ X Ymax : ℝ} (hs : 0 < s₀ r d 0) (hη : η₀ < s₀ r d 0) :
    ∃ Cref, 0 ≤ Cref ∧ ∀ w ∈ refSet r d η₀ X Ymax, ∀ k i j,
      |chr (pullMetric O r d 0 G) w k i j| ≤ Cref := by
  set F : E3 → ℝ := fun w => ∑ k, ∑ i, ∑ j, |chr (pullMetric O r d 0 G) w k i j|
  have hF : Continuous F := continuous_finsetSum _ fun k _ => continuous_finsetSum _
    fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_chr_pullMetric (O := O) hG hGc hs k i j).abs
  obtain ⟨C, hC⟩ := (isCompact_refSet (X := X) (Ymax := Ymax) hs hη).exists_bound_of_continuousOn
    hF.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun w hw k i j => ?_⟩
  have hFw : F w ≤ C := by
    have := hC w hw
    rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
  have hk : |chr (pullMetric O r d 0 G) w k i j| ≤ F w := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => ∑ i, ∑ j,
      |chr (pullMetric O r d 0 G) w k i j|) (fun _ _ => by positivity) (Finset.mem_univ k))
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j,
      |chr (pullMetric O r d 0 G) w k i j|) (fun _ _ => by positivity) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j => |chr (pullMetric O r d 0 G) w k i j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  exact hk.trans (hFw.trans (le_max_left _ _))

/-- **`Γ_B` uniform in `η`, no hypothesis left**: for a `C¹` coercive metric there is one bound
`C_B` with `|Γs| ≤ C_B` on every chart `η ∈ [0, η₀]` of the family at `0 ≤ x ≤ X`,
`|y| ≤ Y_max` (`η₀ < (1 + d) r`). `C_B = 2X + ((1 + d) r + X) C_ref`. -/
theorem exists_Γs_le_uniform (hG : ContDiff ℝ 1 G) (hGc : ∀ z, IsCoercive (G z))
    (hr : 0 < r) (hd : 0 ≤ d) {η₀ X Ymax : ℝ} (hη : η₀ < (1 + d) * r) :
    ∃ CB, ∀ η, 0 ≤ η → η ≤ η₀ → ∀ w : E3, 0 ≤ xc r d η w → xc r d η w ≤ X →
      ynorm w ≤ Ymax → ∀ k i j,
        |(Γp r d η (pullMetric O r d η G) w k i j +
          Γp r d η (pullMetric O r d η G) w k j i) / 2| ≤ CB := by
  have hs0 : 0 < s₀ r d 0 := by simp only [s₀]; nlinarith
  have hη' : η₀ < s₀ r d 0 := by simp only [s₀]; linarith
  obtain ⟨Cref, hC0, hC⟩ := exists_Cref (O := O) (X := X) (Ymax := Ymax) hG hGc hs0 hη'
  refine ⟨2 * X + ((1 + d) * r + X) * Cref, fun η hη0 hηη w hx hxX hy k i j => ?_⟩
  have hs : 0 < s₀ r d η := by simp only [s₀]; linarith
  exact Γs_le_uniform hr hd hη0 hηη hs hC0 hC hx hxX hy k i j

end Cref

/-! ## Control: the bound `η₀ < (1 + d) r` is needed -/

/-- At `η₀ = s₀(0)` the set `refSet` is unbounded (every `w₀ ≤ 0` is in it), so it is not compact
and `exists_Cref`'s hypothesis `η₀ < s₀(0)` cannot be dropped. -/
theorem not_isBounded_refSet (hs : 0 < s₀ r d 0) {X : ℝ} (hX : 0 ≤ X) :
    ¬ Bornology.IsBounded (refSet r d (s₀ r d 0) X 0) := by
  intro hb
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : E3)
  set t : ℝ := -(|R| + 1)
  have hmem : t • e 0 ∈ refSet r d (s₀ r d 0) X 0 := by
    have h0 : (t • e 0) 0 = t := by simp [e]
    have h1 : (t • e 0) 1 = 0 := by simp [e]
    have h2 : (t • e 0) 2 = 0 := by simp [e]
    have ht : rexp t ≤ 1 := Real.exp_le_one_iff.2 (by simp only [t]; linarith [abs_nonneg R])
    refine ⟨?_, ?_, ?_⟩
    · simp only [xc, h0]; nlinarith [exp_pos t]
    · simp only [xc, h0]; nlinarith
    · simp [ynorm, h1, h2]
  have := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs] at this
  have he : ‖e 0‖ = 1 := by simp [e]
  rw [he, mul_one] at this
  have : |t| = |R| + 1 := by simp only [t, abs_neg]; exact abs_of_pos (by positivity)
  linarith [le_abs_self R]


/-! ## `LateralCover`: four half-planes avoid the lens and cover the lateral cutoff -/

section LateralCover

/-- The cosine `1/√(1 + a²)` of the gnomonic radius `a`. -/
def latCos (a : ℝ) : ℝ := (√(1 + a ^ 2))⁻¹

/-- The lens radius along a ray of cosine `c`: `d r c + √(r² - d²r²(1 - c²))` (`= ρ_M`). -/
def ρMc (r d c : ℝ) : ℝ := d * r * c + √(r ^ 2 - d ^ 2 * r ^ 2 * (1 - c ^ 2))

lemma cosT_eq_latCos (w : E3) : cosT w = latCos (ynorm w) := by
  have h : ynorm w ^ 2 = w 1 ^ 2 + w 2 ^ 2 := Real.sq_sqrt (by positivity)
  simp only [cosT, latCos, h, add_assoc]

lemma latCos_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : latCos b ≤ latCos a := by
  unfold latCos
  have h1 : 0 < √(1 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
  exact inv_anti₀ h1 (Real.sqrt_le_sqrt (by nlinarith))

lemma ρMc_mono (hd : 0 ≤ d) (hr : 0 ≤ r) {c c' : ℝ} (hc : 0 ≤ c) (hcc : c ≤ c') :
    ρMc r d c ≤ ρMc r d c' := by
  unfold ρMc
  have h1 : d * r * c ≤ d * r * c' := mul_le_mul_of_nonneg_left hcc (by positivity)
  have h2 : r ^ 2 - d ^ 2 * r ^ 2 * (1 - c ^ 2) ≤ r ^ 2 - d ^ 2 * r ^ 2 * (1 - c' ^ 2) := by
    have : c ^ 2 ≤ c' ^ 2 := by nlinarith
    have : 0 ≤ d ^ 2 * r ^ 2 := by positivity
    nlinarith
  linarith [Real.sqrt_le_sqrt h2]

/-- **Beyond the lens edge**: if the lens radius at gnomonic radius `a_c` is `≤ s₀`
(`ρMc r d (latCos a_c) ≤ s₀`, i.e. `a_c ≥ tan φ_c`), then `x_M ≤ 0` wherever `|y| ≥ a_c`. -/
theorem xM_nonpos (hd : 0 ≤ d) (hr : 0 ≤ r) {ac : ℝ} (hac0 : 0 ≤ ac)
    (hac : ρMc r d (latCos ac) ≤ s₀ r d η) {w : E3} (hw : ac ≤ ynorm w) : xM r d η w ≤ 0 := by
  have hc : cosT w ≤ latCos ac := by
    rw [cosT_eq_latCos]; exact latCos_anti hac0 hw
  have : ρM r d w ≤ ρMc r d (latCos ac) := ρMc_mono hd hr (cosT_pos w).le hc
  simp only [xM]
  linarith

/-- **The half-planes avoid the lens**: for `a ≥ a_c ≥ tan φ_c`, every point of a half-plane
`σ_i y_i > a` (`i = 1, 2`) with `x > 0` is outside `M = {‖Ψ‖ ≤ r}`. -/
theorem halfPlane_avoids_lens (hd : 0 ≤ d) (hd1 : d ≤ 1) (hr : 0 < r) (hs : 0 < s₀ r d η)
    (hdr : d * r < s₀ r d η) {ac a : ℝ} (hac0 : 0 ≤ ac) (hac : ρMc r d (latCos ac) ≤ s₀ r d η)
    (ha : ac ≤ a) {σ : Fin 3 → ℝ} (hσ : IsSign σ) {i : Fin 3} (hi : i ≠ 0) {w : E3}
    (hw : w ∈ halfPlane σ i a) (hx : 0 < xc r d η w) : r < ‖Ψ O r d η w‖ := by
  have hwi : |w i| ≤ ynorm w := by
    obtain ⟨h1, h2⟩ := abs_coord_le_ynorm w
    fin_cases i
    · exact absurd rfl hi
    · exact h1
    · exact h2
  have hσw : σ i * w i ≤ |w i| := by
    calc σ i * w i ≤ |σ i * w i| := le_abs_self _
      _ = |w i| := by rw [abs_mul, hσ.abs, one_mul]
  have hy : ac ≤ ynorm w := by
    have : a < σ i * w i := hw
    linarith
  have hM := xM_nonpos (η := η) hd hr.le hac0 hac hy
  rw [lt_norm_iff_gap_pos hs hd hr hdr w (disc_pos hd hd1 hr w).le hx.le]
  simp only [gap]
  linarith

/-- The sign pattern that points `y_i` outward. -/
def outSign (w : E3) (j : Fin 3) : ℝ := if j = 0 then 1 else if 0 ≤ w j then 1 else -1

lemma isSign_outSign (w : E3) : IsSign (outSign w) := by
  refine ⟨by simp [outSign], ?_, ?_⟩
  · unfold outSign; split_ifs <;> simp_all
  · unfold outSign; split_ifs <;> simp_all

lemma outSign_mul (w : E3) (i : Fin 3) (hi : i ≠ 0) : outSign w i * w i = |w i| := by
  unfold outSign
  split_ifs with h0 h
  · exact absurd h0 hi
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (not_le.1 h)]

/-- **The four half-planes cover `|y| ≥ Y_c`** when `√2 a < Y_c`: `max |y_i| ≥ |y|/√2`. -/
theorem halfPlanes_cover {a Yc : ℝ} (hYc : √2 * a < Yc) {w : E3} (hw : Yc ≤ ynorm w) :
    ∃ σ i, IsSign σ ∧ i ≠ 0 ∧ w ∈ halfPlane σ i a := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : 0 < √2 := by positivity
  have hy : ynorm w ^ 2 = w 1 ^ 2 + w 2 ^ 2 := Real.sq_sqrt (by positivity)
  by_cases h1 : a < |w 1|
  · exact ⟨outSign w, 1, isSign_outSign w, by decide, by
      change a < outSign w 1 * w 1; rw [outSign_mul w 1 (by decide)]; exact h1⟩
  by_cases h2' : a < |w 2|
  · exact ⟨outSign w, 2, isSign_outSign w, by decide, by
      change a < outSign w 2 * w 2; rw [outSign_mul w 2 (by decide)]; exact h2'⟩
  exfalso
  push Not at h1 h2'
  have hYc0 : 0 ≤ Yc := by
    rcases le_or_gt 0 a with ha | ha
    · nlinarith
    · nlinarith [abs_nonneg (w 1)]
  have ha0 : 0 ≤ a := le_trans (abs_nonneg _) h1
  have hw1 : w 1 ^ 2 ≤ a ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 1)]
  have hw2 : w 2 ^ 2 ≤ a ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 2)]
  have hY2 : Yc ^ 2 ≤ ynorm w ^ 2 := by nlinarith
  have hlt : (√2 * a) ^ 2 < Yc ^ 2 := by nlinarith [mul_nonneg hs2.le ha0]
  rw [mul_pow, h2] at hlt
  linarith

/-- **`LateralCover`.** Let `a_c ≥ tan φ_c` (`ρMc r d (latCos a_c) ≤ s₀`: the lens meets no ray
of gnomonic radius `≥ a_c` at `x > 0`) and let the lateral cutoff's gradient sit in
`Y_c ≤ |y|`, with **`√2 a_c < Y_c`**. Then one `a` gives four half-planes
`σ_i y_i > a` (`i = 1, 2`, `σ_i = ±1`) that (i) avoid `M` at `x > 0` and (ii) cover `|y| ≥ Y_c`.
At leading order in `η` (`tan φ_c ≈ √(η/c_M)`, room edge `≈ √(η/c_M) √(λ₂ - λ_t - λ_w)`), the
condition reads `λ₂ > λ_t + λ_w + 2` (not `λ₂ > 1 + λ_t + λ_w`). -/
theorem LateralCover (hd : 0 ≤ d) (hd1 : d ≤ 1) (hr : 0 < r) (hs : 0 < s₀ r d η)
    (hdr : d * r < s₀ r d η) {ac Yc : ℝ} (hac0 : 0 ≤ ac)
    (hac : ρMc r d (latCos ac) ≤ s₀ r d η) (hYc : √2 * ac < Yc) :
    ∃ a, ac ≤ a ∧
      (∀ σ i, IsSign σ → i ≠ 0 → ∀ w ∈ halfPlane σ i a, 0 < xc r d η w →
        r < ‖Ψ O r d η w‖) ∧
      (∀ w : E3, Yc ≤ ynorm w → ∃ σ i, IsSign σ ∧ i ≠ 0 ∧ w ∈ halfPlane σ i a) := by
  have hs2 : 0 < √2 := by positivity
  set a := (ac + Yc / √2) / 2
  have hlt : ac < Yc / √2 := by rw [lt_div_iff₀ hs2]; linarith
  refine ⟨a, by simp only [a]; linarith, fun σ i hσ hi w hw hx =>
    halfPlane_avoids_lens hd hd1 hr hs hdr hac0 hac (by simp only [a]; linarith) hσ hi hw hx,
    fun w hw => halfPlanes_cover ?_ hw⟩
  have : a < Yc / √2 := by simp only [a]; linarith
  rwa [lt_div_iff₀ hs2, mul_comm] at this

/-- **Control**: the cover fails at `√2 a = Y_c`: the point `y = (a, a)` has `|y| = Y_c` and lies
in none of the four half-planes. So `√2 a < Y_c` cannot be weakened to `≤`. -/
theorem not_cover_diag {a : ℝ} (ha : 0 ≤ a) :
    ∃ w : E3, ynorm w = √2 * a ∧ ∀ σ i, IsSign σ → i ≠ 0 → w ∉ halfPlane σ i a := by
  refine ⟨!₂[0, a, a], ?_, fun σ i hσ hi hw => ?_⟩
  · have h1 : (![0, a, a] : Fin 3 → ℝ) 1 = a := rfl
    have h2 : (![0, a, a] : Fin 3 → ℝ) 2 = a := rfl
    simp only [ynorm]
    rw [h1, h2, show a ^ 2 + a ^ 2 = 2 * a ^ 2 by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq ha]
  · have hw' : a < σ i * (!₂[0, a, a] : E3) i := hw
    have hσi : σ i * a ≤ a := by
      calc σ i * a ≤ |σ i * a| := le_abs_self _
        _ = a := by rw [abs_mul, hσ.abs, one_mul, abs_of_nonneg ha]
    fin_cases i
    · exact hi rfl
    · exact absurd hw' (not_lt.2 hσi)
    · exact absurd hw' (not_lt.2 hσi)

end LateralCover


/-! ## `ClassUniformCoVRadius`: one change-of-variables radius for every chart of the class -/

section CoV

open MeasureTheory Metric
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D (expMap)
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D (expJac curvedKernel)
open MathlibExt.Analysis.Scattering.CurvedRayIntegralToKernelCoV3D
  (integral_sphere_ray_eq_curvedKernel)

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

/-- The change of variables at the base point `z` with radius `ρ`, inverse `ψ` and quadratic
constant `Cq` (the per-point body of lane A2's `exists_normalKernelCoV`): on `B(0, ρ)` the map
`w ↦ exp_z w` is defined, differentiable, with positive Jacobian, `ψ (z, ·)` is its left inverse,
and `|w - (exp_z w - z)| ≤ Cq |exp_z w - z|²`. -/
def CoVAt (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (φ : E3 × E3 → ℝ → E3 × E3) (P : Set (E3 × E3))
    (ρ : ℝ) (ψ : E3 × E3 → E3) (Cq : ℝ) (z : E3) : Prop :=
  ∀ w ∈ ball (0 : E3) ρ, (z, w) ∈ P ∧ DifferentiableAt ℝ (fun w => expMap g φ (z, w)) w ∧
    0 < expJac g φ (z, w) ∧ ψ (z, expMap g φ (z, w)) = w ∧
    ‖w - (expMap g φ (z, w) - z)‖ ≤ Cq * ‖expMap g φ (z, w) - z‖ ^ 2

/-- A change-of-variables radius uniform on `K`: one `ρ > 0`, `ψ` and `Cq` for every `z ∈ K`.
This is the shape lane A2 (B1) proves for a compact `K` by a finite subcover. -/
def UniformCoVOn (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (φ : E3 × E3 → ℝ → E3 × E3)
    (P : Set (E3 × E3)) (K : Set E3) : Prop :=
  ∃ ρ > 0, ∃ ψ : E3 × E3 → E3, Measurable ψ ∧ ∃ Cq, 0 ≤ Cq ∧ ∀ z ∈ K, CoVAt g φ P ρ ψ Cq z

lemma UniformCoVOn.mono {K K' : Set E3} (h : UniformCoVOn g φ P K) (hK : K' ⊆ K) :
    UniformCoVOn g φ P K' := by
  obtain ⟨ρ, hρ, ψ, hψ, Cq, hCq, h⟩ := h
  exact ⟨ρ, hρ, ψ, hψ, Cq, hCq, fun z hz => h z (hK hz)⟩

/-- The shell annulus `R_lo ≤ ‖z‖ ≤ R` (compact; the geodesic family must be defined at rest on
it). -/
def annulus (Rlo R : ℝ) : Set E3 := {z | Rlo ≤ ‖z‖ ∧ ‖z‖ ≤ R}

lemma isCompact_annulus (Rlo R : ℝ) : IsCompact (annulus Rlo R) :=
  (isCompact_closedBall (0 : E3) R).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    fun z hz => by rw [mem_closedBall, dist_zero_right]; exact hz.2

/-- Every chart of level `r`, shift `d`, height `η` and lens slack `η₂` maps its region into the
annulus `r - η < ‖z‖ < r + η₂`, whatever the rotation `O`. -/
lemma Ψ_region_subset (hr : 0 ≤ r) (hd : 0 ≤ d) (hs : 0 < s₀ r d η) {η₂ Rlo R : ℝ}
    (hlo : Rlo ≤ r - η) (hR : r + η₂ ≤ R) :
    Ψ O r d η '' region O r d η η₂ ⊆ annulus Rlo R := by
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨?_, (le_of_lt hw.2).trans hR⟩
  have h1 := norm_Ψ_add (O := O) hs w
  have h2 : ‖d • x₀ O r‖ = d * r := by rw [norm_smul, norm_x₀ hr, Real.norm_of_nonneg hd]
  have h3 : ‖Ψ O r d η w + d • x₀ O r‖ ≤ ‖Ψ O r d η w‖ + ‖d • x₀ O r‖ := norm_add_le _ _
  have h4 : s₀ r d η < ρc r d η w := by rw [ρc_eq]; linarith [hw.1]
  simp only [s₀] at h4
  linarith

/-- **`ClassUniformCoVRadius`** (for one metric `g`). If the change of variables is uniform on the
shell annulus `R_lo ≤ ‖z‖ ≤ R` (lane A2's output on that compact set), then ONE `ρ₀ > 0`, `ψ`,
`Cq` serve every chart of the class: every rotation `O` (base point), every level `r` (`τ`), every
`d`, `η`, `η₂` with `R_lo ≤ r - η` and `r + η₂ ≤ R`, at every point of its region; and there the
curved ray integral is the kernel integral with `K = curvedKernel g φ W ψ` for every bounded
measurable `W`, `f`. The constants are chosen before the chart: `τ` enters only through the two annulus bounds. -/
theorem classUniformCoVRadius {Rlo R : ℝ}
    (hB1 : UniformCoVOn g φ P (annulus Rlo R)) :
    ∃ ρ₀ > 0, ∃ ψ : E3 × E3 → E3, Measurable ψ ∧ ∃ Cq, 0 ≤ Cq ∧
      ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r d η η₂ : ℝ), 0 ≤ r → 0 ≤ d → 0 < s₀ r d η → Rlo ≤ r - η →
        r + η₂ ≤ R → ∀ w ∈ region O r d η η₂,
        CoVAt g φ P ρ₀ ψ Cq (Ψ O r d η w) ∧
        ∀ W : E3 × E3 × ℝ → ℝ, Measurable W → (∃ B, ∀ x, |W x| ≤ B) →
        ∀ f : E3 → ℝ, Measurable f → (∃ m, ∀ y, |f y| ≤ m) →
          ∫ ω : sphere (0 : E3) 1, (∫ t in Ioo 0 ρ₀,
              W (Ψ O r d η w, (ω : E3), t) * f (expMap g φ (Ψ O r d η w, t • (ω : E3))))
              ∂(volume : Measure E3).toSphere =
            ∫ y in (fun v => expMap g φ (Ψ O r d η w, v)) '' ball (0 : E3) ρ₀,
              curvedKernel g φ W ψ (Ψ O r d η w, y) * f y := by
  obtain ⟨ρ, hρ, ψ, hψ, Cq, hCq, h⟩ := hB1
  refine ⟨ρ, hρ, ψ, hψ, Cq, hCq, fun O r d η η₂ hr hd hs hlo hR w hw => ?_⟩
  have hz := h _ (Ψ_region_subset (O := O) hr hd hs hlo hR ⟨w, hw, rfl⟩)
  refine ⟨hz, fun W hWm ⟨B, hWb⟩ f hfm ⟨m, hfb⟩ => ?_⟩
  exact integral_sphere_ray_eq_curvedKernel (fun v hv => (hz v hv).2.1)
    (fun v hv => (hz v hv).2.2.1) (fun v hv => (hz v hv).2.2.2.1) hWm hWb hfm hfb

end CoV

end MathlibExt.Analysis.Scattering.UniformChartConstants3D

end
