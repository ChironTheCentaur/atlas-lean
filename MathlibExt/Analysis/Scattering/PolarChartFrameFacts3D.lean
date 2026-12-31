/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PolarCapScatChart3D
public import MathlibExt.Analysis.Scattering.KillingScatFrameBridge3D
public import MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D

/-!
# Frame facts for the lens-cap chart (tensor rigidity, rung 3a″)

Three facts about the cap chart `polarCapChart` of `PolarCapScatChart3D`, for the rungs that use it.

* **(a) A coframe.** `polarCoframe`, `θ^i = a_i⁻¹ dw_i`, is dual to the frame `V_i = a_i e_i` on the
  chart's region (`isCoframe_polarCapChart`, the `IsCoframe` of `KillingScatFrameBridge3D`) and is
  `C^∞` there (`contDiffOn_polarCoframe`). This is the hypothesis of `dsF_uniqueContinuation`.
* **(b) Metric compatibility in frame form** (#1686 review N1). `polarCapChart_frame_compat`:
  `V_k(g(V_i, V_j)) = Σ_m Γ_{mki} g(V_m, V_j) + Σ_m Γ_{mkj} g(V_i, V_m)`. It comes from the Leibniz
  rule `fderiv_apply_cov` for the coordinate Levi-Civita connection and `cov_frame`.
* **(c) The collar in a box.**
  - `gnomAngle w = arccos (1/√(1 + |y|²))` is the polar angle of `Ψ w + d x₀` from the axis
    (`angle_axis_eq_gnomAngle`), with `tan θ = |y|` (`tan_gnomAngle`).
  - `abs_y_le_of_angle`: the 5b0′ bound `φ = s₀ θ ≤ φ_Σ,max` with `φ_Σ,max / s₀ < π/2` gives
    `|y| ≤ Y := tan (φ_Σ,max / s₀)` (`ynorm_le_of_angle`), so `θ_Σ = φ_Σ,max / s₀` is
    proved, not assumed.
  - `region_subset_box`: the whole region lies in the box `0 < x ≤ ξ₂* = r + η₂ + d r - s₀`,
    `|y| ≤ √(1/c² - 1)`, with `c = (d²r² + s₀² - (r + η₂)²)/(2 d r s₀) > 0` (#1686 review N3).
    The box is open at `x = 0`, which `PolarCapCollarGeom3D` now allows (`ξ₁ = 0`).
  - `CollarInBox` names what is left (#1688 review N1): the collar set lies in a box, and `v = 0`
    on the margin `bigBox \ A`. The margin (`x` up to `ξ₂/(1-ℓ)`, `|y|` up to `Y + ℓ/(2(1-ℓ))`)
    has to lie in the region (`hbig`), so the box for `A` must sit strictly inside the region's
    box.
    The level-set collar of `Φ` and the support of `v` are properties of the application.

No mathematical novelty is claimed. The scattering frame and its coframe follow P. Stefanov,
G. Uhlmann and A. Vasy (J. Anal. Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann and A. Vasy
(Invent. Math. 205 (2016)).
-/

@[expose] public section

noncomputable section

open Set Real

namespace MathlibExt.Analysis.Scattering.PolarChartFrameFacts3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 ScatChart)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D

/-! ## Metric compatibility in frame form (#1686 review N1) -/

section Compat

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ}

/-- A bilinear form in coordinates. -/
lemma apply_eq_sum (w a b : E3) :
    g w a b = ∑ i, ∑ j, a i * b j * gmat g w i j := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr a,
    ← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr b]
  simp [map_sum, gmat, e]
  simp only [Fin.sum_univ_three]; ring

/-- The derivative of a bilinear form in coordinates. -/
lemma fderiv_apply_eq_sum (w u a b : E3) :
    fderiv ℝ g w u a b = ∑ k, ∑ i, ∑ j, u k * a i * b j * dg g w k i j := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr u,
    ← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr a,
    ← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr b]
  simp [map_sum, dg, e]
  simp only [Fin.sum_univ_three]; ring

/-- The Christoffel correction `Σ_m (Σ_{p,q} Γ^m_{pq} u^p a^q) e_m` of `cov`. -/
def chrVec (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (w u a : E3) : E3 :=
  ∑ m, (∑ p, ∑ q, chr g w m p q * u p * a q) • e m

lemma chrVec_apply (w u a : E3) (l : Fin 3) :
    chrVec g w u a l = ∑ p, ∑ q, chr g w l p q * u p * a q := by
  simp [chrVec, e_apply]

/-- **Metric compatibility, vector form**: `(D_u g)(a, b) = g(Γ(u, a), b) + g(a, Γ(u, b))`. -/
theorem fderiv_apply_eq_chrVec (hg : Differentiable ℝ g) (hsym : ∀ z a b, g z a b = g z b a)
    {w : E3} (hdet : IsUnit (gmat g w).det) (u a b : E3) :
    fderiv ℝ g w u a b = g w (chrVec g w u a) b + g w a (chrVec g w u b) := by
  rw [fderiv_apply_eq_sum, apply_eq_sum w _ b, apply_eq_sum w a _]
  simp only [dg_eq_sum_chr hg hsym hdet, chrVec_apply]
  simp only [Fin.sum_univ_three]
  ring

lemma cov_eq (U V : E3 → E3) (w : E3) :
    cov g U V w = fderiv ℝ V w (U w) + chrVec g w (U w) (V w) := rfl

/-- **Leibniz rule for the Levi-Civita connection**:
`U(g(V, W)) = g(∇_U V, W) + g(V, ∇_U W)`. -/
theorem fderiv_apply_cov (hg : Differentiable ℝ g) (hsym : ∀ z a b, g z a b = g z b a)
    {w : E3} (hdet : IsUnit (gmat g w).det) (U : E3 → E3) {V W : E3 → E3}
    (hV : DifferentiableAt ℝ V w) (hW : DifferentiableAt ℝ W w) :
    fderiv ℝ (fun z => g z (V z) (W z)) w (U w) =
      g w (cov g U V w) (W w) + g w (V w) (cov g U W w) := by
  have hgV : DifferentiableAt ℝ (fun z => g z (V z)) w := hg.differentiableAt.clm_apply hV
  rw [fderiv_clm_apply hgV hW, fderiv_clm_apply hg.differentiableAt hV]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  rw [fderiv_apply_eq_chrVec hg hsym hdet, cov_eq, cov_eq, map_add, map_add,
    add_apply]
  ring

end Compat

/-! ### The chart -/

section Chart

open MathlibExt.Analysis.Scattering.KillingScatFrameBridge3D

variable {O : E3 ≃ₗᵢ[ℝ] E3} {r d η η₂ : ℝ} {G : Form3D} {hs : 0 < s₀ r d η}
  {hG : ThinCapDefs3D.SmoothMetric G}

/-- **Frame-form metric compatibility** for the cap chart (#1686 review N1):
`V_k(g(V_i, V_j)) = Σ_m Γ_{mki} g(V_m, V_j) + Σ_m Γ_{mkj} g(V_i, V_m)`. -/
theorem polarCapChart_frame_compat (w : E3) (k i j : Fin 3) :
    fderiv ℝ (fun z => (polarCapChart O r d η η₂ G hs hG).g z
        ((polarCapChart O r d η η₂ G hs hG).frame z i)
        ((polarCapChart O r d η η₂ G hs hG).frame z j)) w
        ((polarCapChart O r d η η₂ G hs hG).frame w k) =
      ∑ m, (polarCapChart O r d η η₂ G hs hG).Γ w m k i *
          (polarCapChart O r d η η₂ G hs hG).g w ((polarCapChart O r d η η₂ G hs hG).frame w m)
            ((polarCapChart O r d η η₂ G hs hG).frame w j) +
        ∑ m, (polarCapChart O r d η η₂ G hs hG).Γ w m k j *
          (polarCapChart O r d η η₂ G hs hG).g w ((polarCapChart O r d η η₂ G hs hG).frame w i)
            ((polarCapChart O r d η η₂ G hs hG).frame w m) := by
  have hg : Differentiable ℝ (pullMetric O r d η G) :=
    (contDiff_pullMetric (n := 1) (hG.smooth.of_le (by norm_num))).differentiable one_ne_zero
  have hsym : ∀ z a b, pullMetric O r d η G z a b = pullMetric O r d η G z b a := fun z a b => by
    simp only [pullMetric_apply]; exact hG.symm _ _ _
  have hdet := isUnit_det_gmat (g := pullMetric O r d η G)
    (fun w a ha => pullMetric_pos (O := O) hs hG.coercive w a ha) w
  have h := fderiv_apply_cov hg hsym hdet (fun z => frame r d η z k)
    ((contDiff_frame (n := 1) hs i).differentiable one_ne_zero).differentiableAt
    ((contDiff_frame (n := 1) hs j).differentiable one_ne_zero).differentiableAt
  change fderiv ℝ (fun z => pullMetric O r d η G z (frame r d η z i) (frame r d η z j)) w
    (frame r d η w k) = _
  rw [h, cov_frame hs, cov_frame hs, map_sum, map_sum]
  simp only [map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rfl

/-- **The coframe of the cap chart**: `θ^i = a_i⁻¹ dw_i`, dual to `V_i = a_i e_i`. -/
def polarCoframe (r d η : ℝ) (z : E3) (i : Fin 3) : E3 →L[ℝ] ℝ :=
  (scale r d η z i)⁻¹ • EuclideanSpace.proj i

/-- The coframe is dual to the frame wherever `x ≠ 0`, in particular on the region. -/
theorem isCoframe_polarCapChart :
    IsCoframe (polarCapChart O r d η η₂ G hs hG) (polarCoframe r d η)
      (polarCapChart O r d η η₂ G hs hG).region where
  dual z hz i j := by
    have hne := scale_ne_zero hs hz.1.ne' i
    change (scale r d η z i)⁻¹ * (frame r d η z j) i = _
    rw [frame_apply]
    by_cases h : i = j
    · subst h; simp [hne]
    · simp [h]
  span z hz a := by
    ext l
    change a l = (∑ i, polarCoframe r d η z i a • frame r d η z i) l
    rw [sum_frame_apply]
    change a l = (scale r d η z l)⁻¹ * a l * scale r d η z l
    field_simp [scale_ne_zero hs hz.1.ne' l]

/-- The coframe is `C^∞` (so `C²`) on `{x ≠ 0}`, in particular on the region. -/
theorem contDiffOn_polarCoframe {n : WithTop ℕ∞} (i : Fin 3) :
    ContDiffOn ℝ n (fun z => polarCoframe r d η z i)
      (polarCapChart O r d η η₂ G hs hG).region := by
  have h : ContDiffOn ℝ n (fun z => polarCoframe r d η z i) {z | xc r d η z ≠ 0} :=
    ((contDiff_scale hs i).contDiffOn.inv fun z hz => scale_ne_zero hs hz i).smul
      contDiffOn_const
  exact h.mono fun z hz => hz.1.ne'

end Chart

/-! ## The collar in a box (part (c)) -/

section Box

open MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (Vec3C)

variable {O : E3 ≃ₗᵢ[ℝ] E3} {r d η η₂ : ℝ}

lemma inner_axis_uhat (w : E3) :
    inner ℝ (O (e 0)) (O (uhat w)) = (√(1 + w 1 ^ 2 + w 2 ^ 2))⁻¹ := by
  rw [LinearIsometryEquiv.inner_map_map, e, EuclideanSpace.inner_single_left, uhat_apply]
  simp [lift, e_apply]

/-- The polar angle `θ` of `Ψ w + d x₀` from the cap's axis `O e₀`, in gnomonic coordinates:
`θ = arccos (1/√(1 + |y|²))`. -/
def gnomAngle (w : E3) : ℝ := Real.arccos (√(1 + w 1 ^ 2 + w 2 ^ 2))⁻¹

/-- `gnomAngle` is the true angle of `Ψ w + d x₀` from the axis. -/
theorem angle_axis_eq_gnomAngle (hs : 0 < s₀ r d η) (w : E3) :
    InnerProductGeometry.angle (O (e 0)) (Ψ O r d η w + d • x₀ O r) = gnomAngle w := by
  rw [Ψ_add, InnerProductGeometry.angle_smul_right_of_pos _ _ (ρc_pos hs w),
    InnerProductGeometry.angle, inner_axis_uhat, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map, norm_uhat]
  simp [gnomAngle, e]

/-- **`tan θ = |y|`** in the gnomonic chart. -/
theorem tan_gnomAngle (w : E3) : Real.tan (gnomAngle w) = √(w 1 ^ 2 + w 2 ^ 2) := by
  have hq := one_add_sq_pos w
  have hsq := Real.sqrt_pos.2 hq
  rw [gnomAngle, Real.tan_arccos, inv_pow, Real.sq_sqrt hq.le, div_eq_mul_inv, inv_inv,
    ← Real.sqrt_mul (by
      rw [sub_nonneg, inv_le_one₀ hq]; nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]) ]
  congr 1
  field_simp
  ring

lemma gnomAngle_nonneg (w : E3) : 0 ≤ gnomAngle w := Real.arccos_nonneg _

/-- **From the angular extent to `Y`.** If the cone angle `φ = s₀ θ` of a point is at most `φ_max`
and `φ_max / s₀ < π/2` (`θ_Σ = φ_max/s₀`, the 5b0′ hypothesis `φ_Σ,max < π/2` with `s₀ ≥ 1`), then
`|y_i| ≤ tan (φ_max / s₀)`. -/
theorem abs_y_le_of_angle (hs : 0 < s₀ r d η) {φmax : ℝ} (hφ : φmax / s₀ r d η < π / 2)
    {w : E3} (hw : s₀ r d η * gnomAngle w ≤ φmax) :
    |w 1| ≤ Real.tan (φmax / s₀ r d η) ∧ |w 2| ≤ Real.tan (φmax / s₀ r d η) := by
  have hθ : gnomAngle w ≤ φmax / s₀ r d η := by rw [le_div_iff₀ hs]; linarith
  have h0 := gnomAngle_nonneg w
  have htan : Real.tan (gnomAngle w) ≤ Real.tan (φmax / s₀ r d η) :=
    Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], hφ⟩ hθ
  rw [tan_gnomAngle] at htan
  constructor
  · exact (Real.abs_le_sqrt (by nlinarith [sq_nonneg (w 2)])).trans htan
  · exact (Real.abs_le_sqrt (by nlinarith [sq_nonneg (w 1)])).trans htan

/-- The round form of `abs_y_le_of_angle`: `|y| = tan θ ≤ tan (φ_max / s₀)`. -/
theorem ynorm_le_of_angle (hs : 0 < s₀ r d η) {φmax : ℝ} (hφ : φmax / s₀ r d η < π / 2)
    {w : E3} (hw : s₀ r d η * gnomAngle w ≤ φmax) : ynorm w ≤ Real.tan (φmax / s₀ r d η) := by
  have hθ : gnomAngle w ≤ φmax / s₀ r d η := by rw [le_div_iff₀ hs]; linarith
  have h0 := gnomAngle_nonneg w
  have htan : Real.tan (gnomAngle w) ≤ Real.tan (φmax / s₀ r d η) :=
    Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], hφ⟩ hθ
  rwa [tan_gnomAngle] at htan

/-- The top of the region: `x ≤ ξ₂* := r + η₂ + d r - s₀` there. -/
theorem xc_le_of_mem_region (hs : 0 < s₀ r d η) (hd : 0 ≤ d) (hr : 0 ≤ r) {w : E3}
    (hw : w ∈ region O r d η η₂) : xc r d η w < r + η₂ + d * r - s₀ r d η := by
  have h := norm_Ψ_add (O := O) hs w
  have htri : ‖Ψ O r d η w + d • x₀ O r‖ ≤ ‖Ψ O r d η w‖ + d * r := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_x₀ hr, Real.norm_eq_abs, abs_of_nonneg hd]
  have := hw.2
  rw [ρc_eq] at h
  linarith

/-- **The y-range of the region** (#1686 review N3): with
`c = (d²r² + s₀² - (r + η₂)²) / (2 d r s₀) > 0` and `d²r² - (r + η₂)² ≤ s₀²`, every point of the
region has `|y|² < 1/c² - 1`. -/
theorem y_sq_lt_of_mem_region (hs : 0 < s₀ r d η) (hd : 0 < d) (hr : 0 < r)
    (hA : d ^ 2 * r ^ 2 - (r + η₂) ^ 2 ≤ s₀ r d η ^ 2)
    (hc : 0 < (d ^ 2 * r ^ 2 + s₀ r d η ^ 2 - (r + η₂) ^ 2) / (2 * d * r * s₀ r d η))
    {w : E3} (hw : w ∈ region O r d η η₂) :
    w 1 ^ 2 + w 2 ^ 2 <
      1 / ((d ^ 2 * r ^ 2 + s₀ r d η ^ 2 - (r + η₂) ^ 2) / (2 * d * r * s₀ r d η)) ^ 2 - 1 := by
  set c := (d ^ 2 * r ^ 2 + s₀ r d η ^ 2 - (r + η₂) ^ 2) / (2 * d * r * s₀ r d η) with hcdef
  set ρ := ρc r d η w
  set S := s₀ r d η
  have hρ : 0 < ρ := ρc_pos hs w
  have hρS : S ≤ ρ := by
    have h := hw.1
    have h' := ρc_eq (r := r) (d := d) (η := η) w
    change 0 < xc r d η w at h
    linarith
  have hq := one_add_sq_pos w
  have hsq := Real.sqrt_pos.2 hq
  have hn := norm_Ψ_sq (O := O) hs w
  have hlt : ‖Ψ O r d η w‖ ^ 2 < (r + η₂) ^ 2 := by
    have := hw.2
    exact pow_lt_pow_left₀ this (norm_nonneg _) (by norm_num)
  -- `2 d r ρ / √q > d²r² + ρ² - (r+η₂)² ≥ (d²r² + S² - (r+η₂)²) ρ / S`
  have hmono : (d ^ 2 * r ^ 2 + S ^ 2 - (r + η₂) ^ 2) * ρ ≤
      (d ^ 2 * r ^ 2 + ρ ^ 2 - (r + η₂) ^ 2) * S := by
    nlinarith [mul_nonneg (sub_nonneg.2 hρS) (sub_nonneg.2 (show
      d ^ 2 * r ^ 2 - (r + η₂) ^ 2 ≤ S * ρ by nlinarith))]
  have hdr : 0 < 2 * d * r * S := by positivity
  have key : c < (√(1 + w 1 ^ 2 + w 2 ^ 2))⁻¹ := by
    rw [hcdef, div_lt_iff₀ hdr]
    have h1 : d ^ 2 * r ^ 2 + ρ ^ 2 - (r + η₂) ^ 2 < 2 * d * r * ρ / √(1 + w 1 ^ 2 + w 2 ^ 2) := by
      rw [hn] at hlt; linarith
    have h2 : (d ^ 2 * r ^ 2 + S ^ 2 - (r + η₂) ^ 2) * ρ < 2 * d * r * ρ /
        √(1 + w 1 ^ 2 + w 2 ^ 2) * S := by
      have hS : 0 < S := hs
      nlinarith [mul_lt_mul_of_pos_right h1 hS]
    have h3 : 2 * d * r * ρ / √(1 + w 1 ^ 2 + w 2 ^ 2) * S =
        (√(1 + w 1 ^ 2 + w 2 ^ 2))⁻¹ * (2 * d * r * S) * ρ := by
      field_simp
    rw [h3] at h2
    exact lt_of_mul_lt_mul_right h2 hρ.le
  have hsqlt : √(1 + w 1 ^ 2 + w 2 ^ 2) < 1 / c := by
    rw [lt_div_iff₀ hc]
    have := mul_lt_mul_of_pos_left key hsq
    rwa [mul_inv_cancel₀ hsq.ne'] at this
  have h1c : 0 < 1 / c := by positivity
  have := (Real.sqrt_lt' h1c).1 hsqlt
  rw [div_pow, one_pow] at this
  linarith

/-- **The region lies in an explicit box open at `x = 0`**: `0 < x ≤ r + η₂ + d r - s₀` and
`|y| ≤ √(1/c² - 1)`, `c` as in `y_sq_lt_of_mem_region`. -/
theorem region_subset_box (hs : 0 < s₀ r d η) (hd : 0 < d) (hr : 0 < r)
    (hA : d ^ 2 * r ^ 2 - (r + η₂) ^ 2 ≤ s₀ r d η ^ 2)
    (hc : 0 < (d ^ 2 * r ^ 2 + s₀ r d η ^ 2 - (r + η₂) ^ 2) / (2 * d * r * s₀ r d η)) :
    region O r d η η₂ ⊆ box r d η 0 (r + η₂ + d * r - s₀ r d η)
      √(1 / ((d ^ 2 * r ^ 2 + s₀ r d η ^ 2 - (r + η₂) ^ 2) / (2 * d * r * s₀ r d η)) ^ 2 - 1) := by
  intro w hw
  have hy := y_sq_lt_of_mem_region (O := O) hs hd hr hA hc hw
  exact ⟨hw.1, (xc_le_of_mem_region hs hd.le hr.le hw).le, Real.sqrt_le_sqrt hy.le⟩

/-- **The collar-in-box input** (#1688 review N1), named: the collar set `A` lies in the box, and
`v` vanishes on the margin `bigBox \ A` (`x` up to `ξ₂/(1 - ℓ)`, `|y|` up to `Y + marg ℓ`).
This is the input `collar_poincare` needs beyond `polarCollarGeom`; it is a property of the
application (the level-set collar of `Φ` and the support of `v`), not of the chart. -/
def CollarInBox (r d η ℓ ξ₁ ξ₂ Y : ℝ) (A : Set E3) (v : E3 → Vec3C) : Prop :=
  A ⊆ box r d η ξ₁ ξ₂ Y ∧ ∀ p ∈ bigBox r d η ℓ ξ₁ ξ₂ Y \ A, v p = 0

/-- Non-vacuity of `region_subset_box`: on `witnessChart` (`r = d = 1`, `η = η₂ = 1/10`,
`s₀ = 19/10`, so `c = 17/19`) the region lies in the box `0 < x ≤ 1/5`, `|y| ≤ √(1/c² - 1)`. -/
theorem witness_region_subset_box :
    region (LinearIsometryEquiv.refl ℝ E3) 1 1 (1 / 10) (1 / 10) ⊆
      box 1 1 (1 / 10) 0 (1 / 5) √(1 / (17 / 19) ^ 2 - 1) := by
  have hs : s₀ 1 1 (1 / 10) = 19 / 10 := by norm_num [s₀]
  have h := region_subset_box (O := LinearIsometryEquiv.refl ℝ E3) (η₂ := 1 / 10) s₀_witness
    one_pos one_pos (by rw [hs]; norm_num) (by rw [hs]; norm_num)
  rw [hs] at h
  convert h using 2 <;> norm_num

end Box

end MathlibExt.Analysis.Scattering.PolarChartFrameFacts3D

end
