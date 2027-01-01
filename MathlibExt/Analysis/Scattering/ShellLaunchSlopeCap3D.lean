/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PolarCapScatChart3D
public import MathlibExt.Analysis.Scattering.ShellLaunchSlope3D
public import MathlibExt.Analysis.Scattering.TensorChartClass3D

/-!
# Exits of the cap chord windows (tensor rigidity, ruling (iv) of RULING_EXIT_FRAME)

The chord window of `ShellChordWindowBand3D` for the launches of a polar cap: `Φ` is the
Euclidean curve launched at `Ψ w` with the cap's scattering-frame velocity
`DΨ_w (λ V₀ + cos θ V₁ + sin θ V₂)`, levels `‖Φ‖² = R² + xw/4, R² + xw/2` about `0`. Only the
launch data of `Φ` come from the cap; the exits use the sphere form of `Φ` on the convex shell,
which reaches outside the cap chart's region.

* `norm_Ψ_sq`: `‖Ψ w‖² = ρ² - 2 d r ρ q + d² r²` with `q = (1 + |y|²)^{-1/2}`.
* `inner_Ψ_fderiv`: **the radial row against the centred spheres**,
  `⟪Ψ w, DΨ_w a⟫ = (ρ² - d r ρ q) a₀ + d r ρ q³ (y₁ a₁ + y₂ a₂)`.
  At the scattering launch `a = (x²λ/ρ, x cos θ, x sin θ)` the cross term is FIRST order in `x`
  (`d r ρ q³ x ⟪y, ω⟫`): against the `|z|` spheres the relative slope keeps a fixed part
  `≍ d r ρ |y| / c_t`, which the ζ cut does not remove (`capLaunch_rad`).
* `capLaunch_rad`, `capLaunch_tan`: `hrad` (`a = ρ + d r`, `b = d r ρ Y` for `|y| ≤ Y`) and
  `htan` (`c_t = 1 / L` from a Lipschitz bound `‖a‖ ≤ L ‖DΨ_w a‖`).
* `fderiv_Ψ_apply`, `norm_fderiv_Ψ_ge`: `DΨ` explicitly and `ρ q² ‖a‖ ≤ ‖DΨ_w a‖`.
* Region bounds: `ρc_lt_of_mem_region`, `xc_lt_of_mem_region`, `sq_norm_Ψ_ge_of_mem_region`,
  `q₀_lt_qc_of_mem_region`, `sq_y_lt_of_mem_region` and the `O(η)` step
  `sq_y_lt_eight_of_mem_region`.
* `CapWindowAt`: the named window inputs of one cap launch (interface agreed with
  "Wire tensor rigidity end theorem"); `capExits_of_cut`: its fields `hexf`, `hexb` for a launch
  that the cut keeps, with `|y| ≤ Y`, a thin collar and a small fixed part.
* `capηExit`, `capηExit_pos`, `capExits_of_eta`, `capExits_of_class`: the same exits from the cap
  height alone, `0 < η ≤ η_exit`, with `η_exit` explicit in the class constants.
* `measurable_shellWindow_on`: C3 of REVIEW_1774_N2. The window is measurable on the launch set
  `S` where the exits exist, extended by `0` off `S` (`S` measurable).

Route and status: thread "Prove exit slopes for tensor rigidity",
`herglotz-d1/t3-scat-4f/kernel2box/k2b5/win3/STATUS_N2.md`. No novelty is claimed.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real MeasureTheory

namespace MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D
open MathlibExt.Analysis.Scattering.KernelToBox3D (ownBendWeightCut)
open MathlibExt.Analysis.Scattering.ShellLaunchSlope3D (windowExits_of_cut₁)
open MathlibExt.Analysis.Scattering.ShellChordWindowBand3D (shellWindow measurable_shellWindow)

variable {O : E3 ≃ₗᵢ[ℝ] E3} {r d η : ℝ}

/-- `q = (1 + y₁² + y₂²)^{-1/2}`, the cosine of the gnomonic angle. -/
def qc (w : E3) : ℝ := (√(1 + w 1 ^ 2 + w 2 ^ 2))⁻¹

lemma qc_pos (w : E3) : 0 < qc w := inv_pos.2 (Real.sqrt_pos.2 (one_add_sq_pos w))

lemma qc_le_one (w : E3) : qc w ≤ 1 := by
  unfold qc
  apply inv_le_one_of_one_le₀
  exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)])

lemma inner_e0_uhat (w : E3) : inner ℝ (e 0) (uhat w) = qc w := by
  simp [uhat, inner_smul_right, lift, inner_add_right, e, qc, EuclideanSpace.inner_single_left]

/-- **The centred radius on a polar cap**: `‖Ψ w‖² = ρ² - 2 d r ρ q + d² r²`. -/
theorem norm_Ψ_sq (hs : 0 < s₀ r d η) (hr : 0 ≤ r) (w : E3) :
    ‖Ψ O r d η w‖ ^ 2 =
      ρc r d η w ^ 2 - 2 * d * r * ρc r d η w * qc w + d ^ 2 * r ^ 2 := by
  have hρ := ρc_pos hs w
  have hx := norm_x₀ (O := O) hr
  have hin : inner ℝ (x₀ O r) (O (uhat w)) = r * qc w := by
    rw [x₀, inner_smul_left, LinearIsometryEquiv.inner_map_map, inner_e0_uhat]; simp
  have hu : ‖O (uhat w)‖ = 1 := by rw [LinearIsometryEquiv.norm_map, norm_uhat]
  have hin' : inner ℝ (O (uhat w)) (x₀ O r) = r * qc w := by rw [real_inner_comm]; exact hin
  rw [Ψ, neg_add_eq_sub, ← neg_sub, norm_neg, norm_sub_sq_real, norm_smul, norm_smul, hu,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hρ, inner_smul_left, inner_smul_right]
  rw [hin, hx]
  simp only [RCLike.conj_to_real, mul_one]
  rw [mul_pow, sq_abs]
  ring

/-- **The radial row of `DΨ` against the centred spheres**:
`⟪Ψ w, DΨ_w a⟫ = (ρ² - d r ρ q) a₀ + d r ρ q³ (y₁ a₁ + y₂ a₂)`. -/
theorem inner_Ψ_fderiv (hs : 0 < s₀ r d η) (hr : 0 ≤ r) (w a : E3) :
    inner ℝ (Ψ O r d η w) (fderiv ℝ (Ψ O r d η) w a) =
      (ρc r d η w ^ 2 - d * r * ρc r d η w * qc w) * a 0 +
        d * r * ρc r d η w * qc w ^ 3 * (w 1 * a 1 + w 2 * a 2) := by
  -- the line `ℓ t = w + t a`
  have hℓ : HasDerivAt (fun t : ℝ => w + t • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add w
  have hΨd : DifferentiableAt ℝ (Ψ O r d η) (w + (0 : ℝ) • a) := by
    simpa using (contDiff_Ψ (O := O) (r := r) (d := d) (η := η) (n := 1)).differentiable
      one_ne_zero w
  have h1 : HasDerivAt (fun t : ℝ => ‖Ψ O r d η (w + t • a)‖ ^ 2)
      (2 * inner ℝ (Ψ O r d η w) (fderiv ℝ (Ψ O r d η) w a)) 0 := by
    have := (hΨd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hℓ).norm_sq
    simpa using this
  -- the explicit form along the line
  have hSd : HasDerivAt (fun t : ℝ => 1 + (w 1 + t * a 1) ^ 2 + (w 2 + t * a 2) ^ 2)
      (2 * w 1 * a 1 + 2 * w 2 * a 2) 0 := by
    have h1' := (((hasDerivAt_id' (0 : ℝ)).mul_const (a 1)).const_add (w 1)).fun_pow' 2
    have h2' := (((hasDerivAt_id' (0 : ℝ)).mul_const (a 2)).const_add (w 2)).fun_pow' 2
    convert (h1'.const_add 1).add h2' using 1
    norm_num [Finset.sum_range_succ]
    ring
  set S : ℝ → ℝ := fun t => 1 + (w 1 + t * a 1) ^ 2 + (w 2 + t * a 2) ^ 2 with hSdef
  have hS0 : S 0 = 1 + w 1 ^ 2 + w 2 ^ 2 := by simp [hSdef]
  have hSpos : 0 < S 0 := by rw [hS0]; exact one_add_sq_pos w
  have hsq0 : 0 < √(S 0) := Real.sqrt_pos.2 hSpos
  have hq : HasDerivAt (fun t => (√(S t))⁻¹)
      (-((2 * w 1 * a 1 + 2 * w 2 * a 2) / (2 * √(S 0))) / √(S 0) ^ 2) 0 :=
    (hSd.sqrt hSpos.ne').inv hsq0.ne'
  have hρl : HasDerivAt (fun t : ℝ => s₀ r d η * rexp (w 0 + t * a 0))
      (s₀ r d η * rexp (w 0) * a 0) 0 := by
    have := (((hasDerivAt_id' (0 : ℝ)).mul_const (a 0)).const_add (w 0)).exp.const_mul
      (s₀ r d η)
    convert this using 1
    simp only [zero_mul, add_zero, one_mul]
    ring
  have h2 : HasDerivAt (fun t : ℝ => (s₀ r d η * rexp (w 0 + t * a 0)) ^ 2 -
        2 * d * r * (s₀ r d η * rexp (w 0 + t * a 0)) * (√(S t))⁻¹ + d ^ 2 * r ^ 2)
      (2 * (s₀ r d η * rexp (w 0)) * (s₀ r d η * rexp (w 0) * a 0) -
        2 * d * r * ((s₀ r d η * rexp (w 0) * a 0) * (√(S 0))⁻¹ +
          (s₀ r d η * rexp (w 0)) *
            (-((2 * w 1 * a 1 + 2 * w 2 * a 2) / (2 * √(S 0))) / √(S 0) ^ 2))) 0 := by
    have := ((hρl.fun_pow' 2).sub ((hρl.const_mul (2 * d * r)).mul hq)).add_const
      (d ^ 2 * r ^ 2)
    convert this using 1
    norm_num [Finset.sum_range_succ]
    ring
  have heq : (fun t : ℝ => ‖Ψ O r d η (w + t • a)‖ ^ 2) = fun t : ℝ =>
      (s₀ r d η * rexp (w 0 + t * a 0)) ^ 2 -
        2 * d * r * (s₀ r d η * rexp (w 0 + t * a 0)) * (√(S t))⁻¹ + d ^ 2 * r ^ 2 := by
    funext t
    rw [norm_Ψ_sq hs hr]
    simp [ρc, qc, hSdef]
  rw [heq] at h1
  have hu := h1.unique h2
  have hqS : qc w = (√(S 0))⁻¹ := by rw [hS0]; rfl
  have hρ : ρc r d η w = s₀ r d η * rexp (w 0) := rfl
  rw [show inner ℝ (Ψ O r d η w) (fderiv ℝ (Ψ O r d η) w a) =
    (2 * inner ℝ (Ψ O r d η w) (fderiv ℝ (Ψ O r d η) w a)) / 2 by ring, hu, hqS, hρ]
  field_simp
  ring

/-- **The gnomonic cosine on a polar cap's region** is above `q₀`. -/
theorem q₀_lt_qc_of_mem_region {η₂ : ℝ} (hs : 0 < s₀ r d η) (hr : 0 < r) (hd : 0 < d)
    (hK : d ^ 2 * r ^ 2 ≤ (r + η₂) ^ 2)
    {w : E3} (hw : w ∈ region O r d η η₂) :
    (s₀ r d η ^ 2 + d ^ 2 * r ^ 2 - (r + η₂) ^ 2) / (2 * d * r * s₀ r d η) < qc w := by
  set q₀ := (s₀ r d η ^ 2 + d ^ 2 * r ^ 2 - (r + η₂) ^ 2) / (2 * d * r * s₀ r d η) with hq₀def
  set s := s₀ r d η
  set K := d ^ 2 * r ^ 2 - (r + η₂) ^ 2 with hKdef
  obtain ⟨hx, hn⟩ := hw
  have hρ : ρc r d η w = s + xc r d η w := ρc_eq w
  set ρ := ρc r d η w
  have hρs : s < ρ := by rw [hρ]; linarith
  have hρ0 : 0 < ρ := hs.trans hρs
  have hn2 : ‖Ψ O r d η w‖ ^ 2 < (r + η₂) ^ 2 := by
    have := norm_nonneg (Ψ O r d η w)
    nlinarith
  rw [norm_Ψ_sq hs hr.le] at hn2
  set q := qc w
  have hq0 : 0 < q := qc_pos w
  -- `ρ² + K ≥ ρ (s² + K) / s`, since `(ρ - s)(ρ - K / s) ≥ 0`
  have hKs : K / s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by rw [hKdef]; linarith) hs.le
  have hfac : 0 ≤ (ρ - s) * (ρ - K / s) := mul_nonneg (by linarith) (by linarith)
  have hmono : ρ * ((s ^ 2 + K) / s) ≤ ρ ^ 2 + K := by
    have : ρ * ((s ^ 2 + K) / s) = ρ ^ 2 + K - (ρ - s) * (ρ - K / s) := by
      field_simp; ring
    linarith
  have hdr : 0 < 2 * d * r * ρ := by positivity
  have hqq : q₀ < q := by
    have h1 : ρ * ((s ^ 2 + K) / s) < 2 * d * r * ρ * q := by nlinarith
    have h2 : q₀ = ρ * ((s ^ 2 + K) / s) / (2 * d * r * ρ) := by
      rw [hq₀def, hKdef]; field_simp; ring
    rw [h2, div_lt_iff₀ hdr]; linarith
  exact hqq

/-- **The `y`-range of a polar cap** (RULING_EXIT_FRAME addendum (a)): on the chart's region
`{x_c > 0, ‖Ψ w‖ < r + η₂}` the gnomonic cosine is above
`q₀ = (s₀² + d² r² - (r + η₂)²) / (2 d r s₀)`, so `|y|² < q₀⁻² - 1`. As `η → 0` (with `η₂`
of order `η`) this is `|y|² ≲ 2(1 - q₀) = O(η)`, i.e. the reviewer's `|y|² ≤ C_Y η`. -/
theorem sq_y_lt_of_mem_region {η₂ : ℝ} (hs : 0 < s₀ r d η) (hr : 0 < r) (hd : 0 < d)
    (hK : d ^ 2 * r ^ 2 ≤ (r + η₂) ^ 2)
    (hq₀ : 0 < (s₀ r d η ^ 2 + d ^ 2 * r ^ 2 - (r + η₂) ^ 2) / (2 * d * r * s₀ r d η))
    {w : E3} (hw : w ∈ region O r d η η₂) :
    w 1 ^ 2 + w 2 ^ 2 <
      ((s₀ r d η ^ 2 + d ^ 2 * r ^ 2 - (r + η₂) ^ 2) / (2 * d * r * s₀ r d η))⁻¹ ^ 2 - 1 := by
  have hqq := q₀_lt_qc_of_mem_region hs hr hd hK hw
  set q₀ := (s₀ r d η ^ 2 + d ^ 2 * r ^ 2 - (r + η₂) ^ 2) / (2 * d * r * s₀ r d η)
  set q := qc w
  -- `q² = 1 / (1 + |y|²)`
  have hS := one_add_sq_pos w
  have hq2 : q ^ 2 = (1 + w 1 ^ 2 + w 2 ^ 2)⁻¹ := by
    simp only [q, qc, inv_pow, Real.sq_sqrt hS.le]
  have hlt : q₀ ^ 2 < q ^ 2 := by gcongr
  rw [hq2] at hlt
  have : 1 + w 1 ^ 2 + w 2 ^ 2 < (q₀ ^ 2)⁻¹ := (lt_inv_comm₀ (by positivity) hS).1 hlt
  rw [inv_pow]; linarith

/-- The box velocity of a scattering-frame launch: `Σ vᵢ Vᵢ(w)` with `v = (λ, cos θ, sin θ)`. -/
lemma frame_launch_apply (w : E3) (lam θ : ℝ) :
    (∑ i, (WithLp.toLp 2 ![lam, Real.cos θ, Real.sin θ] : E3) i • frame r d η w i) =
      WithLp.toLp 2 ![xc r d η w ^ 2 / ρc r d η w * lam, xc r d η w * Real.cos θ,
        xc r d η w * Real.sin θ] := by
  ext k
  fin_cases k <;> simp [Fin.sum_univ_three, frame, scale, e, mul_comm]

/-- **`hrad` on a polar cap** at a scattering-frame launch, against the centred spheres:
`|⟪Ψ w, DΨ_w a⟫| ≤ (ρ + d r) x² |λ| + (d r ρ Y) x` when `|y| ≤ Y` (`y₁² + y₂² ≤ Y²`). -/
theorem capLaunch_rad (hs : 0 < s₀ r d η) (hr : 0 ≤ r) (hd : 0 ≤ d) {w : E3} {lam θ Y : ℝ}
    (hx : 0 ≤ xc r d η w) (hY : 0 ≤ Y) (hy : w 1 ^ 2 + w 2 ^ 2 ≤ Y ^ 2) :
    |inner ℝ (Ψ O r d η w) (fderiv ℝ (Ψ O r d η) w
        (∑ i, (WithLp.toLp 2 ![lam, Real.cos θ, Real.sin θ] : E3) i • frame r d η w i))| ≤
      (ρc r d η w + d * r) * xc r d η w ^ 2 * |lam| +
        d * r * ρc r d η w * Y * xc r d η w := by
  rw [frame_launch_apply, inner_Ψ_fderiv hs hr]
  set ρ := ρc r d η w
  set x := xc r d η w
  set q := qc w
  have hρ : 0 < ρ := ρc_pos hs w
  have hq0 : 0 < q := qc_pos w
  have hq1 : q ≤ 1 := qc_le_one w
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  -- the cross term `|y₁ cos θ + y₂ sin θ| ≤ Y`
  have hcs : |w 1 * Real.cos θ + w 2 * Real.sin θ| ≤ Y := by
    apply abs_le_of_sq_le_sq' _ hY |>.elim (fun h1 h2 => abs_le.2 ⟨h1, h2⟩)
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (w 1 * Real.sin θ - w 2 * Real.cos θ)]
  have hdr : 0 ≤ d * r := mul_nonneg hd hr
  have hq3 : q ^ 3 ≤ 1 := pow_le_one₀ hq0.le hq1
  have e1 : (ρ ^ 2 - d * r * ρ * q) * (x ^ 2 / ρ * lam) = (ρ - d * r * q) * x ^ 2 * lam := by
    field_simp
  have e2 : d * r * ρ * q ^ 3 * (w 1 * (x * Real.cos θ) + w 2 * (x * Real.sin θ)) =
      d * r * ρ * q ^ 3 * x * (w 1 * Real.cos θ + w 2 * Real.sin θ) := by ring
  rw [e1, e2]
  calc |(ρ - d * r * q) * x ^ 2 * lam + d * r * ρ * q ^ 3 * x * (w 1 * Real.cos θ +
        w 2 * Real.sin θ)|
      ≤ |(ρ - d * r * q) * x ^ 2 * lam| +
          |d * r * ρ * q ^ 3 * x * (w 1 * Real.cos θ + w 2 * Real.sin θ)| := abs_add_le _ _
    _ = |ρ - d * r * q| * x ^ 2 * |lam| +
          d * r * ρ * q ^ 3 * x * |w 1 * Real.cos θ + w 2 * Real.sin θ| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x), abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ d * r * ρ * q ^ 3 * x)]
    _ ≤ (ρ + d * r) * x ^ 2 * |lam| + d * r * ρ * 1 * x * Y := by
        have hab : |ρ - d * r * q| ≤ ρ + d * r := by
          rw [abs_le]; constructor <;> nlinarith [mul_le_mul_of_nonneg_left hq1 hdr]
        gcongr
    _ = (ρ + d * r) * x ^ 2 * |lam| + d * r * ρ * Y * x := by ring

/-- **`htan` on a polar cap**: from a Lipschitz bound `‖a‖ ≤ L ‖DΨ_w a‖` of the inverse, the
launch speed is `≥ x / L`. -/
theorem capLaunch_tan {w : E3} {lam θ L : ℝ} (hL : 0 < L)
    (hlip : ∀ a, ‖a‖ ≤ L * ‖fderiv ℝ (Ψ O r d η) w a‖) :
    1 / L * xc r d η w ≤ ‖fderiv ℝ (Ψ O r d η) w
        (∑ i, (WithLp.toLp 2 ![lam, Real.cos θ, Real.sin θ] : E3) i • frame r d η w i)‖ := by
  rw [frame_launch_apply]
  set x := xc r d η w
  have hn : x ≤ ‖(WithLp.toLp 2 ![x ^ 2 / ρc r d η w * lam, x * Real.cos θ, x * Real.sin θ] :
      E3)‖ := by
    rw [EuclideanSpace.norm_eq]
    apply Real.le_sqrt_of_sq_le
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (x ^ 2 / ρc r d η w * lam)]
  have := hn.trans (hlip _)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hL]
  linarith

/-! ## The inverse Lipschitz bound of `Ψ` -/

/-- **The derivative of `Ψ` along `a`**: `DΨ_w a = O(ρ a₀ û + ρ û′)` with
`û′ = q (0, a₁, a₂) - q³ (y₁ a₁ + y₂ a₂) (1, y₁, y₂)`. -/
theorem fderiv_Ψ_apply (w a : E3) :
    fderiv ℝ (Ψ O r d η) w a = O ((ρc r d η w * a 0) • uhat w + ρc r d η w •
      (qc w • (a 1 • e 1 + a 2 • e 2) +
        (-(qc w ^ 3 * (w 1 * a 1 + w 2 * a 2))) • lift w)) := by
  have hℓ : HasDerivAt (fun t : ℝ => w + t • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add w
  have hΨd : HasFDerivAt (Ψ O r d η) (fderiv ℝ (Ψ O r d η) w) (w + (0 : ℝ) • a) := by
    simpa using ((contDiff_Ψ (O := O) (r := r) (d := d) (η := η) (n := 1)).differentiable
      one_ne_zero w).hasFDerivAt
  have h1 := hΨd.comp_hasDerivAt (0 : ℝ) hℓ
  -- the pieces along the line
  have hSd : HasDerivAt (fun t : ℝ => 1 + (w 1 + t * a 1) ^ 2 + (w 2 + t * a 2) ^ 2)
      (2 * w 1 * a 1 + 2 * w 2 * a 2) 0 := by
    have h1' := (((hasDerivAt_id' (0 : ℝ)).mul_const (a 1)).const_add (w 1)).fun_pow' 2
    have h2' := (((hasDerivAt_id' (0 : ℝ)).mul_const (a 2)).const_add (w 2)).fun_pow' 2
    convert (h1'.const_add 1).add h2' using 1
    norm_num [Finset.sum_range_succ]
    ring
  set S : ℝ → ℝ := fun t => 1 + (w 1 + t * a 1) ^ 2 + (w 2 + t * a 2) ^ 2 with hSdef
  have hS0 : S 0 = 1 + w 1 ^ 2 + w 2 ^ 2 := by simp [hSdef]
  have hSpos : 0 < S 0 := by rw [hS0]; exact one_add_sq_pos w
  have hsq0 : 0 < √(S 0) := Real.sqrt_pos.2 hSpos
  have hq : HasDerivAt (fun t => (√(S t))⁻¹)
      (-((2 * w 1 * a 1 + 2 * w 2 * a 2) / (2 * √(S 0))) / √(S 0) ^ 2) 0 :=
    (hSd.sqrt hSpos.ne').inv hsq0.ne'
  have hlift : HasDerivAt (fun t : ℝ => lift (w + t • a)) (a 1 • e 1 + a 2 • e 2) 0 := by
    have : (fun t : ℝ => lift (w + t • a)) =
        fun t : ℝ => lift w + t • (a 1 • e 1 + a 2 • e 2) := by
      funext t
      simp only [lift, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_smul, smul_add,
        mul_smul]
      abel
    rw [this]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (a 1 • e 1 + a 2 • e 2)).const_add (lift w)
  have hu : HasDerivAt (fun t : ℝ => uhat (w + t • a))
      ((√(S 0))⁻¹ • (a 1 • e 1 + a 2 • e 2) +
        (-((2 * w 1 * a 1 + 2 * w 2 * a 2) / (2 * √(S 0))) / √(S 0) ^ 2) • lift w) 0 := by
    have := hq.smul hlift
    convert this using 1
    · funext t; simp [uhat, hSdef]
    · simp
  have hOu := O.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hu
  have hρl : HasDerivAt (fun t : ℝ => ρc r d η (w + t • a)) (ρc r d η w * a 0) 0 := by
    have := (((hasDerivAt_id' (0 : ℝ)).mul_const (a 0)).const_add (w 0)).exp.const_mul
      (s₀ r d η)
    convert this using 1
    · funext t; simp [ρc]
    · simp only [zero_mul, add_zero, one_mul, ρc]; ring
  have h2 := (hρl.smul hOu).const_add (-(d • x₀ O r))
  have heq : (fun t : ℝ => Ψ O r d η (w + t • a)) = fun t : ℝ =>
      -(d • x₀ O r) + ρc r d η (w + t • a) •
        (O.toContinuousLinearEquiv.toContinuousLinearMap ∘ fun t => uhat (w + t • a)) t := by
    funext t; simp [Ψ]
  have h1' : HasDerivAt (fun t : ℝ => Ψ O r d η (w + t • a)) (fderiv ℝ (Ψ O r d η) w a) 0 := h1
  rw [heq] at h1'
  rw [h1'.unique h2]
  have hqS : qc w = (√(S 0))⁻¹ := by rw [hS0]; rfl
  simp only [Function.comp_apply, zero_smul, add_zero,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv, map_add,
    map_smul, hqS, smul_add, smul_smul]
  set σ := √(S 0)
  have hσ : σ ≠ 0 := hsq0.ne'
  module

/-- **The inverse Lipschitz bound of `Ψ`**: `ρ q² ‖a‖ ≤ ‖DΨ_w a‖` (`q = qc w`). -/
theorem norm_fderiv_Ψ_ge (hs : 0 < s₀ r d η) (w a : E3) :
    ρc r d η w * qc w ^ 2 * ‖a‖ ≤ ‖fderiv ℝ (Ψ O r d η) w a‖ := by
  rw [fderiv_Ψ_apply, LinearIsometryEquiv.norm_map]
  set ρ := ρc r d η w
  set q := qc w
  have hρ : 0 < ρ := ρc_pos hs w
  have hq0 : 0 < q := qc_pos w
  have hq1 : q ≤ 1 := qc_le_one w
  have hS := one_add_sq_pos w
  have hq2 : q ^ 2 * (1 + w 1 ^ 2 + w 2 ^ 2) = 1 := by
    simp only [q, qc, inv_pow, Real.sq_sqrt hS.le]; field_simp
  have huq : uhat w = q • lift w := rfl
  set B := w 1 * a 1 + w 2 * a 2
  -- the squared norm in coordinates
  have hN : ‖(ρ * a 0) • uhat w + ρ • (q • (a 1 • e 1 + a 2 • e 2) + (-(q ^ 3 * B)) • lift w)‖ ^ 2
      = ρ ^ 2 * (a 0 ^ 2 - q ^ 4 * B ^ 2 + q ^ 2 * (a 1 ^ 2 + a 2 ^ 2)) := by
    rw [huq, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lift_apply_zero, lift_apply_one,
      lift_apply_two, e_apply, Real.norm_eq_abs, sq_abs]
    norm_num
    linear_combination (ρ ^ 2 * (a 0 - q ^ 2 * B) ^ 2) * hq2
  have hcs : B ^ 2 ≤ (w 1 ^ 2 + w 2 ^ 2) * (a 1 ^ 2 + a 2 ^ 2) := by
    nlinarith [sq_nonneg (w 1 * a 2 - w 2 * a 1)]
  have hqw : q ^ 4 * (w 1 ^ 2 + w 2 ^ 2) = q ^ 2 - q ^ 4 := by linear_combination q ^ 2 * hq2
  have hq4 : q ^ 4 ≤ 1 := pow_le_one₀ hq0.le hq1
  have hA : ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have hlow : (ρ * q ^ 2 * ‖a‖) ^ 2 ≤
      ‖(ρ * a 0) • uhat w + ρ • (q • (a 1 • e 1 + a 2 • e 2) + (-(q ^ 3 * B)) • lift w)‖ ^ 2 := by
    rw [hN, mul_pow, mul_pow, hA]
    have h4 : q ^ 4 * B ^ 2 ≤ (q ^ 2 - q ^ 4) * (a 1 ^ 2 + a 2 ^ 2) := by
      rw [← hqw, mul_assoc]; exact mul_le_mul_of_nonneg_left hcs (by positivity)
    have ha0 : q ^ 4 * a 0 ^ 2 ≤ a 0 ^ 2 := by nlinarith [sq_nonneg (a 0)]
    have : (q ^ 2) ^ 2 = q ^ 4 := by ring
    rw [this]
    have hρ2 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
    nlinarith [mul_le_mul_of_nonneg_left h4 hρ2, mul_le_mul_of_nonneg_left ha0 hρ2]
  exact (abs_le_of_sq_le_sq' hlow (norm_nonneg _)).2

/-! ## The named window inputs of a cap launch -/

/-- **The window inputs of one cap launch** (interface of "Wire tensor rigidity end theorem"):
`Φ` is the Euclidean `G`-geodesic launched at `Ψ w` with the cap's scattering-frame velocity
`DΨ_w (λ V₀ + cos θ V₁ + sin θ V₂)` (it leaves the cap chart's region before it reaches the levels,
so it is NOT `Ψ ∘ γ` of a chart family; "Build geodesic families", FAMILY_PLAN §0), with levels
`R² + xw/4` and `R² + xw/2` about `0` (`R` = `NullG`'s radius, `xw` a fixed window thickness). -/
structure CapWindowAt (R xw : ℝ) (Φ : ℝ → E3) : Prop where
  hexf : ∃ t, 0 ≤ t ∧ R ^ 2 + xw / 2 ≤ ‖Φ t‖ ^ 2
  hexb : ∃ t, 0 ≤ t ∧ R ^ 2 + xw / 2 ≤ ‖Φ (-t)‖ ^ 2
  h0 : ‖Φ 0‖ ^ 2 < R ^ 2 + xw / 4
  rad : ∃ φ' φ'' : ℝ → ℝ,
    (∀ s, HasDerivAt (fun t => ‖Φ t‖ ^ 2) (φ' s) s) ∧
    (∀ s, HasDerivAt φ' (φ'' s) s) ∧
    ∀ s, R ^ 2 < ‖Φ s‖ ^ 2 → 0 ≤ φ'' s

/-- **The exits of a cap launch kept by the ζ cut** (`hexf`, `hexb` of `CapWindowAt`). The family
is launched at `Φ 0 = Ψ w` with `Φ′ 0 = DΨ_w` of the scattering-frame velocity `(λ, cos θ, sin θ)`;
`γE'`, `γE''` are the derivatives of the Euclidean curve `Φ`, with the sphere form and
speed floor of the convex shell `τlo ≤ ‖·‖ ≤ R₁`, `R₁² = R² + xw/2`. Inputs on the launch:
`|y| ≤ Y`, `ρ ≤ ρhi`, the Lipschitz bound `L` of `Ψ⁻¹`, a small fixed part
`d r ρhi Y L ≤ M` for a window `M ≤ s √(κs / (2(C₁+1)))`, a thin collar
`x_c(w) ≤ ((M - d r ρhi Y L) / ((ρhi + d r) √(3κmax) L))²` and the dip condition
`τlo² + 4 M² / (κs s²) < ‖Ψ w‖²` (a small `M` meets it without enlarging `C₁`). -/
theorem capExits_of_cut {F S : ℝ} {χ ζ : ℝ → ℝ} (hζ : ∀ t, 3 / 4 ≤ t → ζ t = 0)
    (hs0 : 0 < s₀ r d η) (hr : 0 ≤ r) (hd : 0 ≤ d) {Φ : ℝ → E3} {w : E3} {lam θ : ℝ}
    (hΦ0 : Φ 0 = Ψ O r d η w)
    {γE' γE'' : ℝ → E3} {R xw τlo R₁ κs C₁ s κz κmax Y ρhi L M : ℝ}
    (hτ : 0 ≤ τlo) (hR₁ : 0 < R₁) (hR₁x : R₁ ^ 2 = R ^ 2 + xw / 2) (hκs : 0 < κs)
    (hC₁ : 0 ≤ C₁) (hs : 0 < s)
    (hγ : ∀ t, HasDerivAt (Φ) (γE' t) t)
    (hγ' : ∀ t, HasDerivAt γE' (γE'' t) t)
    (hE0 : γE' 0 = fderiv ℝ (Ψ O r d η) w
      (∑ i, (WithLp.toLp 2 ![lam, Real.cos θ, Real.sin θ] : E3) i • frame r d η w i))
    (hform : ∀ t, τlo ≤ ‖Φ t‖ → ‖Φ t‖ ≤ R₁ →
      κs * ‖γE' t‖ ^ 2 - C₁ * inner ℝ (Φ t) (γE' t) ^ 2 ≤
        ‖γE' t‖ ^ 2 + inner ℝ (Φ t) (γE'' t))
    (hspeed : ∀ t, τlo ≤ ‖Φ t‖ → ‖Φ t‖ ≤ R₁ →
      s * ‖γE' 0‖ ≤ ‖γE' t‖)
    (h0 : ‖Ψ O r d η w‖ < R₁) (hxpos : 0 < xc r d η w) (hκz : 0 < κz) (hκmax : κz ≤ κmax)
    (hY : 0 ≤ Y) (hy : w 1 ^ 2 + w 2 ^ 2 ≤ Y ^ 2) (hρhi : ρc r d η w ≤ ρhi) (hL : 0 < L)
    (hlip : ∀ a, ‖a‖ ≤ L * ‖fderiv ℝ (Ψ O r d η) w a‖)
    (hW : ownBendWeightCut F S χ ζ (xc r d η w) κz lam ≠ 0)
    (hM : M ≤ s * √(κs / (2 * (C₁ + 1)))) (hfix : d * r * ρhi * Y * L ≤ M)
    (hthin : xc r d η w ≤ ((M - d * r * ρhi * Y * L) / ((ρhi + d * r) * √(3 * κmax) * L)) ^ 2)
    (hlev : τlo ^ 2 + 4 * M ^ 2 / (κs * s ^ 2) < ‖Ψ O r d η w‖ ^ 2) :
    (∃ t, 0 ≤ t ∧ R ^ 2 + xw / 2 ≤ ‖Φ t‖ ^ 2) ∧
      ∃ t, 0 ≤ t ∧ R ^ 2 + xw / 2 ≤ ‖Φ (-t)‖ ^ 2 := by
  have hρ : 0 < ρc r d η w := ρc_pos hs0 w
  have hρhi0 : 0 < ρhi := hρ.trans_le hρhi
  have hx := hxpos.le
  -- `hrad` and `htan`, with `a = ρhi + d r`, `b = d r ρhi Y`, `c_t = 1 / L`
  have hrad : |inner ℝ (Φ 0) (γE' 0)| ≤
      (ρhi + d * r) * xc r d η w ^ 2 * |lam| + d * r * ρhi * Y * xc r d η w := by
    rw [hΦ0, hE0]
    refine (capLaunch_rad hs0 hr hd hx hY hy).trans ?_
    have hdr : 0 ≤ d * r := mul_nonneg hd hr
    gcongr
  have htan : 1 / L * xc r d η w ≤ ‖γE' 0‖ := by
    rw [hE0]; exact capLaunch_tan hL hlip
  have hv : γE' 0 ≠ 0 := by
    intro h0'
    rw [h0', norm_zero] at htan
    have : 0 < 1 / L * xc r d η w := by positivity
    linarith
  have e1 : d * r * ρhi * Y / (1 / L) = d * r * ρhi * Y * L := by field_simp
  have e2 : (ρhi + d * r) * √(3 * κmax) / (1 / L) = (ρhi + d * r) * √(3 * κmax) * L := by
    field_simp
  have hdrY : 0 ≤ d * r * ρhi * Y := by have := mul_nonneg hd hr; positivity
  have hab : 0 < ρhi + d * r := by have := mul_nonneg hd hr; linarith
  have := windowExits_of_cut₁ (γ := Φ) (γ' := γE')
    (γ'' := γE'') (R := R) (x := xw) (lam := lam) (b := d * r * ρhi * Y) hζ hτ hR₁ hR₁x hκs
    hC₁ hs hv hγ hγ' hform hspeed (by rwa [hΦ0]) hxpos hκz hκmax hab hdrY
    (one_div_pos.2 hL) hW hrad htan hM (by rw [e1]; exact hfix) (by rw [e1, e2]; exact hthin)
    (by rw [hΦ0]; exact hlev)
  exact this

/-! ## Uniform constants on the cap's region -/

section Region

variable {η₂ : ℝ} {w : E3}

lemma ρc_lt_of_mem_region (hs : 0 < s₀ r d η) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hw : w ∈ region O r d η η₂) : ρc r d η w < r + η₂ + d * r := by
  have h := norm_add_le (Ψ O r d η w) (d • x₀ O r)
  rw [norm_Ψ_add hs, norm_smul, norm_x₀ hr, Real.norm_of_nonneg hd] at h
  linarith [hw.2]

lemma xc_lt_of_mem_region (hs : 0 < s₀ r d η) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hw : w ∈ region O r d η η₂) : xc r d η w < η + η₂ := by
  have h := ρc_lt_of_mem_region hs hr hd hw
  rw [ρc_eq] at h
  simp only [s₀] at h
  linarith

lemma sq_norm_Ψ_ge_of_mem_region (hs : 0 < s₀ r d η) (hr : 0 ≤ r) (hd : 0 ≤ d) (hηr : η ≤ r)
    (hw : w ∈ region O r d η η₂) : (r - η) ^ 2 ≤ ‖Ψ O r d η w‖ ^ 2 := by
  rw [norm_Ψ_sq hs hr]
  have hρ : s₀ r d η < ρc r d η w := by rw [ρc_eq]; linarith [hw.1]
  have hq := qc_le_one w
  have hq0 := (qc_pos w).le
  have hdr : 0 ≤ d * r := mul_nonneg hd hr
  have h1 : r - η ≤ ρc r d η w - d * r := by simp only [s₀] at hρ; linarith
  have h2 : 0 ≤ r - η := by linarith
  have h3 : 2 * d * r * ρc r d η w * qc w ≤ 2 * d * r * ρc r d η w := by
    have : 0 ≤ 2 * d * r * ρc r d η w := by have := (ρc_pos hs w).le; positivity
    nlinarith
  nlinarith

/-- `1 - q₀ = (η + η₂)(2r + η₂ - η) / (2 d r s₀)`. -/
lemma one_sub_q₀ (hs : 0 < s₀ r d η) (hr : 0 < r) (hd : 0 < d) :
    1 - (s₀ r d η ^ 2 + d ^ 2 * r ^ 2 - (r + η₂) ^ 2) / (2 * d * r * s₀ r d η) =
      (η + η₂) * (2 * r + η₂ - η) / (2 * d * r * s₀ r d η) := by
  have : 2 * d * r * s₀ r d η ≠ 0 := by positivity
  field_simp
  simp only [s₀]
  ring

/-- **The `O(η)` step** (RULING_EXIT_FRAME addendum (a)): if `e := 1 - q₀ ≤ 1/2`, then
`|y|² < 8 e` on the region. -/
theorem sq_y_lt_eight_of_mem_region (hs : 0 < s₀ r d η) (hr : 0 < r) (hd : 0 < d) (hd1 : d ≤ 1)
    (hη : 0 ≤ η) (hη₂ : 0 ≤ η₂) (hηr : η ≤ r)
    (he : (η + η₂) * (2 * r + η₂ - η) / (2 * d * r * s₀ r d η) ≤ 1 / 2)
    (hw : w ∈ region O r d η η₂) :
    w 1 ^ 2 + w 2 ^ 2 < 8 * ((η + η₂) * (2 * r + η₂ - η) / (2 * d * r * s₀ r d η)) := by
  have hK : d ^ 2 * r ^ 2 ≤ (r + η₂) ^ 2 := by
    have : d * r ≤ r + η₂ := by nlinarith
    nlinarith [mul_nonneg hd.le hr.le]
  set e := (η + η₂) * (2 * r + η₂ - η) / (2 * d * r * s₀ r d η) with hedef
  have he0 : 0 ≤ e := by
    have : 0 ≤ 2 * r + η₂ - η := by linarith
    positivity
  set q₀ := (s₀ r d η ^ 2 + d ^ 2 * r ^ 2 - (r + η₂) ^ 2) / (2 * d * r * s₀ r d η) with hq₀def
  have hq₀e : q₀ = 1 - e := by rw [hedef, ← one_sub_q₀ hs hr hd]; ring
  have hq₀ : 0 < q₀ := by rw [hq₀e]; linarith
  have h := sq_y_lt_of_mem_region hs hr hd hK hq₀ hw
  have hinv : q₀⁻¹ ^ 2 - 1 ≤ 8 * e := by
    rw [inv_pow, sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ (by positivity), hq₀e]
    have h1 : 0 ≤ 1 / 2 - e := by linarith
    have h2 : 0 ≤ 11 - 8 * e := by linarith
    nlinarith [mul_nonneg he0 (mul_nonneg h1 h2)]
  linarith

end Region

/-! ## The exit height: the exits from `η ≤ η_exit` alone -/

/-- The `O(η)` constant of `1 - q₀` over the class: `1 - q₀ ≤ C₀ η` for `η ≤ min 1 (d_lo r_lo)`,
`η₂ = l₂ η`. -/
def capC₀ (rlo rhi dlo l₂ : ℝ) : ℝ := (1 + l₂) * (2 * rhi + l₂) / (2 * dlo * rlo ^ 2)

/-- The uniform bound `ρ < 2 r_hi + l₂` (`d ≤ 1`, `η ≤ 1`). -/
def capρhi (rhi l₂ : ℝ) : ℝ := 2 * rhi + l₂

/-- The window used by the exits: below the sphere-form window `s √(κs / (2(C₁+1)))` and small
enough for the dip condition at the launch radius `(r_lo + τ_lo) / 2`. -/
def capWin (rlo τlo κs C₁ s : ℝ) : ℝ :=
  min (s * √(κs / (2 * (C₁ + 1)))) (√(κs * s ^ 2 * (((rlo + τlo) / 2) ^ 2 - τlo ^ 2) / 8))

/-- The slope constant `A = (ρhi + r_hi) √(3 κmax) L` with `L = 4 / r_lo`. -/
def capA (rlo rhi l₂ κmax : ℝ) : ℝ := (capρhi rhi l₂ + rhi) * √(3 * κmax) * (4 / rlo)

/-- **The exit height `η_exit`** of the cap exits, explicit in the class constants
`r_lo, r_hi, d_lo, l₂` and the exit constants `τ_lo, κs, C₁, s, κmax` of the convex shell.
`C₀ ∝ 1 / d_lo` (REVIEW_1785_SECOND N2): `d` is fixed before `η`. -/
def capηExit (rlo rhi dlo l₂ τlo κs C₁ s κmax : ℝ) : ℝ :=
  min (min (min 1 (dlo * rlo)) (min (1 / (2 * capC₀ rlo rhi dlo l₂)) ((rlo - τlo) / 2)))
    (min ((capWin rlo τlo κs C₁ s * rlo / (8 * rhi * capρhi rhi l₂)) ^ 2 /
        (8 * capC₀ rlo rhi dlo l₂))
      ((capWin rlo τlo κs C₁ s / (2 * capA rlo rhi l₂ κmax)) ^ 2 / (1 + l₂)))

/-- **`η_exit > 0`** (non-vacuity): for every admissible set of constants there are cap heights the
exits accept. -/
theorem capηExit_pos {rlo rhi dlo l₂ τlo κs C₁ s κmax : ℝ} (hrlo : 0 < rlo) (hrhi : rlo ≤ rhi)
    (hdlo : 0 < dlo) (hl₂ : 0 ≤ l₂) (hτ : 0 ≤ τlo) (hτr : τlo < rlo) (hκs : 0 < κs)
    (hC₁ : 0 ≤ C₁) (hs : 0 < s) (hκmax : 0 < κmax) :
    0 < capηExit rlo rhi dlo l₂ τlo κs C₁ s κmax := by
  have hrhi0 : 0 < rhi := hrlo.trans_le hrhi
  have hC₀ : 0 < capC₀ rlo rhi dlo l₂ := by unfold capC₀; positivity
  have hρ : 0 < capρhi rhi l₂ := by unfold capρhi; positivity
  have hg : 0 < ((rlo + τlo) / 2) ^ 2 - τlo ^ 2 := by
    have h := mul_pos (sub_pos.2 hτr) (by linarith : 0 < rlo + 3 * τlo)
    nlinarith
  have hM : 0 < capWin rlo τlo κs C₁ s := by
    unfold capWin
    exact lt_min (mul_pos hs (Real.sqrt_pos.2 (by positivity))) (Real.sqrt_pos.2 (by positivity))
  have hA : 0 < capA rlo rhi l₂ κmax := by
    unfold capA
    have : 0 < √(3 * κmax) := Real.sqrt_pos.2 (by positivity)
    positivity
  unfold capηExit
  refine lt_min (lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by linarith)))
    (lt_min (by positivity) (by positivity))

/-- **The exits of a cap launch from the cap height alone**: for a cap `(O, r, d, η)` of the class
(`r ∈ [r_lo, r_hi]`, `d ∈ [d_lo, 1]`, region with `η₂ = l₂ η`) and `0 < η ≤ η_exit`
(`capηExit`), every launch at a point of the region that the ζ cut keeps has both exits
`hexf`, `hexb` through `‖Φ‖² = R² + xw/2`. The class gives `|y|² < 8 C₀ η`, `ρ < ρhi`, the
inverse Lipschitz bound `4 / r_lo` and `x_c < (1 + l₂) η`; the inputs on `Φ` are the sphere form
(`κs`, `C₁`) and speed floor `s` of the convex shell `τlo ≤ ‖·‖ ≤ R₁`, `0 ≤ τlo < r_lo`. -/
theorem capExits_of_eta {F S : ℝ} {χ ζ : ℝ → ℝ} (hζ : ∀ t, 3 / 4 ≤ t → ζ t = 0)
    {rlo rhi dlo l₂ : ℝ} (hrlo : 0 < rlo) (hdlo : 0 < dlo) (hl₂ : 0 ≤ l₂)
    (hr : r ∈ Icc rlo rhi) (hd : d ∈ Icc dlo 1)
    {Φ : ℝ → E3} {w : E3} {lam θ : ℝ} (hΦ0 : Φ 0 = Ψ O r d η w)
    {γE' γE'' : ℝ → E3} {R xw τlo R₁ κs C₁ s κz κmax : ℝ}
    (hτ : 0 ≤ τlo) (hτr : τlo < rlo) (hR₁ : 0 < R₁) (hR₁x : R₁ ^ 2 = R ^ 2 + xw / 2)
    (hκs : 0 < κs) (hC₁ : 0 ≤ C₁) (hs : 0 < s)
    (hγ : ∀ t, HasDerivAt (Φ) (γE' t) t)
    (hγ' : ∀ t, HasDerivAt γE' (γE'' t) t)
    (hE0 : γE' 0 = fderiv ℝ (Ψ O r d η) w
      (∑ i, (WithLp.toLp 2 ![lam, Real.cos θ, Real.sin θ] : E3) i • frame r d η w i))
    (hform : ∀ t, τlo ≤ ‖Φ t‖ → ‖Φ t‖ ≤ R₁ →
      κs * ‖γE' t‖ ^ 2 - C₁ * inner ℝ (Φ t) (γE' t) ^ 2 ≤
        ‖γE' t‖ ^ 2 + inner ℝ (Φ t) (γE'' t))
    (hspeed : ∀ t, τlo ≤ ‖Φ t‖ → ‖Φ t‖ ≤ R₁ →
      s * ‖γE' 0‖ ≤ ‖γE' t‖)
    (h0 : ‖Ψ O r d η w‖ < R₁) (hκz : 0 < κz) (hκmax : κz ≤ κmax)
    (hη : 0 < η) (hηe : η ≤ capηExit rlo rhi dlo l₂ τlo κs C₁ s κmax)
    (hw : w ∈ region O r d η (l₂ * η))
    (hW : ownBendWeightCut F S χ ζ (xc r d η w) κz lam ≠ 0) :
    (∃ t, 0 ≤ t ∧ R ^ 2 + xw / 2 ≤ ‖Φ t‖ ^ 2) ∧
      ∃ t, 0 ≤ t ∧ R ^ 2 + xw / 2 ≤ ‖Φ (-t)‖ ^ 2 := by
  obtain ⟨hr1, hr2⟩ := hr
  obtain ⟨hd1, hd2⟩ := hd
  have hr0 : 0 < r := hrlo.trans_le hr1
  have hd0 : 0 < d := hdlo.trans_le hd1
  have hrhi : 0 < rhi := hrlo.trans_le (hr1.trans hr2)
  set C₀ := capC₀ rlo rhi dlo l₂ with hC₀
  set ρhi := capρhi rhi l₂ with hρhidef
  set M := capWin rlo τlo κs C₁ s with hMdef
  set A := capA rlo rhi l₂ κmax with hAdef
  -- the six conditions packed in `η_exit`
  simp only [capηExit, le_min_iff] at hηe
  obtain ⟨⟨⟨hη1, hηd⟩, hηC, hητ⟩, hηfix, hηthin⟩ := hηe
  have hC₀pos : 0 < C₀ := by rw [hC₀, capC₀]; positivity
  have hρhipos : 0 < ρhi := by rw [hρhidef, capρhi]; positivity
  have hκmax0 : 0 < κmax := hκz.trans_le hκmax
  have hApos : 0 < A := by
    rw [hAdef, capA, ← hρhidef]
    have : 0 < √(3 * κmax) := Real.sqrt_pos.2 (by linarith)
    positivity
  set g := ((rlo + τlo) / 2) ^ 2 - τlo ^ 2 with hgdef
  have hg : 0 < g := by
    have h := mul_pos (sub_pos.2 hτr) (by linarith : 0 < rlo + 3 * τlo)
    have : g = (rlo - τlo) * (rlo + 3 * τlo) / 4 := by rw [hgdef]; ring
    rw [this]; linarith
  have hMpos : 0 < M := by
    rw [hMdef, capWin, lt_min_iff]
    refine ⟨mul_pos hs (Real.sqrt_pos.2 (by positivity)), Real.sqrt_pos.2 (by positivity)⟩
  have hMle : M ≤ s * √(κs / (2 * (C₁ + 1))) := min_le_left _ _
  have hM2 : M ^ 2 ≤ κs * s ^ 2 * g / 8 := by
    have h := min_le_right (s * √(κs / (2 * (C₁ + 1)))) (√(κs * s ^ 2 * g / 8))
    rw [← capWin, ← hMdef] at h
    calc M ^ 2 ≤ √(κs * s ^ 2 * g / 8) ^ 2 := pow_le_pow_left₀ hMpos.le h 2
      _ = κs * s ^ 2 * g / 8 := Real.sq_sqrt (by positivity)
  -- `s₀ ≥ r_lo`
  have hdr : dlo * rlo ≤ d * r := mul_le_mul hd1 hr1 hrlo.le hd0.le
  have hdlo1 : dlo * rlo ≤ rlo := mul_le_of_le_one_left hrlo.le (hd1.trans hd2)
  have hs0lo : rlo ≤ s₀ r d η := by
    have : (1 + d) * r = r + d * r := by ring
    simp only [s₀]; rw [this]; linarith
  have hs0 : 0 < s₀ r d η := hrlo.trans_le hs0lo
  have hηr : η ≤ r := by linarith
  have hη₂ : 0 ≤ l₂ * η := mul_nonneg hl₂ hη.le
  -- `e = 1 - q₀ ≤ C₀ η ≤ 1/2`
  set e := (η + l₂ * η) * (2 * r + l₂ * η - η) / (2 * d * r * s₀ r d η) with hedef
  have heC : e ≤ C₀ * η := by
    have hnum : (η + l₂ * η) * (2 * r + l₂ * η - η) ≤ (1 + l₂) * (2 * rhi + l₂) * η := by
      have h1 : 2 * r + l₂ * η - η ≤ 2 * rhi + l₂ := by
        linarith [mul_le_of_le_one_right hl₂ hη1]
      have h2 : 0 ≤ η + l₂ * η := by positivity
      calc (η + l₂ * η) * (2 * r + l₂ * η - η) ≤ (η + l₂ * η) * (2 * rhi + l₂) :=
            mul_le_mul_of_nonneg_left h1 h2
        _ = (1 + l₂) * (2 * rhi + l₂) * η := by ring
    have hden : 2 * dlo * rlo ^ 2 ≤ 2 * d * r * s₀ r d η := by
      have : dlo * rlo * rlo ≤ d * r * s₀ r d η :=
        mul_le_mul hdr hs0lo hrlo.le (by positivity)
      calc 2 * dlo * rlo ^ 2 = 2 * (dlo * rlo * rlo) := by ring
        _ ≤ 2 * (d * r * s₀ r d η) := by linarith
        _ = 2 * d * r * s₀ r d η := by ring
    have hnn : 0 ≤ (1 + l₂) * (2 * rhi + l₂) * η := by positivity
    calc e ≤ (1 + l₂) * (2 * rhi + l₂) * η / (2 * dlo * rlo ^ 2) :=
          div_le_div₀ hnn hnum (by positivity) hden
      _ = C₀ * η := by rw [hC₀, capC₀]; ring
  have he2 : e ≤ 1 / 2 := by
    calc e ≤ C₀ * η := heC
      _ ≤ C₀ * (1 / (2 * C₀)) := by gcongr
      _ = 1 / 2 := by field_simp
  -- the uniform constants
  have hy8 := sq_y_lt_eight_of_mem_region hs0 hr0 hd0 hd2 hη.le hη₂ hηr he2 hw
  set Y := √(8 * C₀ * η) with hYdef
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have hy : w 1 ^ 2 + w 2 ^ 2 ≤ Y ^ 2 := by
    rw [hYdef, Real.sq_sqrt (by positivity)]; linarith
  have hρ : ρc r d η w ≤ ρhi := by
    have := ρc_lt_of_mem_region hs0 hr0.le hd0.le hw
    rw [hρhidef, capρhi]
    linarith [mul_le_of_le_one_left hr0.le hd2, mul_le_of_le_one_right hl₂ hη1]
  have hK : d ^ 2 * r ^ 2 ≤ (r + l₂ * η) ^ 2 := by
    have h : d * r ≤ r + l₂ * η := by linarith [mul_le_of_le_one_left hr0.le hd2]
    calc d ^ 2 * r ^ 2 = (d * r) ^ 2 := by ring
      _ ≤ (r + l₂ * η) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  have hqq := q₀_lt_qc_of_mem_region hs0 hr0 hd0 hK hw
  rw [show (s₀ r d η ^ 2 + d ^ 2 * r ^ 2 - (r + l₂ * η) ^ 2) / (2 * d * r * s₀ r d η) = 1 - e by
    rw [hedef, ← one_sub_q₀ hs0 hr0 hd0]; ring] at hqq
  have hq : 1 / 2 ≤ qc w := by linarith
  have hlip : ∀ a, ‖a‖ ≤ 4 / rlo * ‖fderiv ℝ (Ψ O r d η) w a‖ := by
    intro a
    have h := norm_fderiv_Ψ_ge (O := O) hs0 w a
    have hρlo : rlo ≤ ρc r d η w := by rw [ρc_eq]; linarith [hw.1]
    have hq2 : 1 / 4 ≤ qc w ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) hq 2
      norm_num at this; linarith
    have : rlo / 4 * ‖a‖ ≤ ‖fderiv ℝ (Ψ O r d η) w a‖ := by
      have hn := norm_nonneg a
      calc rlo / 4 * ‖a‖ ≤ ρc r d η w * qc w ^ 2 * ‖a‖ := by
            apply mul_le_mul_of_nonneg_right _ hn
            calc rlo / 4 = rlo * (1 / 4) := by ring
              _ ≤ ρc r d η w * qc w ^ 2 := mul_le_mul hρlo hq2 (by norm_num) (ρc_pos hs0 w).le
        _ ≤ _ := h
    rw [div_mul_eq_mul_div, le_div_iff₀ hrlo]
    linarith
  -- the fixed part is at most `M / 2`
  have hYle : Y ≤ M * rlo / (8 * rhi * ρhi) := by
    rw [hYdef]
    calc √(8 * C₀ * η) ≤ √((M * rlo / (8 * rhi * ρhi)) ^ 2) := by
          apply Real.sqrt_le_sqrt
          have := (le_div_iff₀ (by positivity : 0 < 8 * C₀)).1 hηfix
          linarith
      _ = M * rlo / (8 * rhi * ρhi) := Real.sqrt_sq (by positivity)
  have hfix2 : d * r * ρhi * Y * (4 / rlo) ≤ M / 2 := by
    calc d * r * ρhi * Y * (4 / rlo) ≤ 1 * rhi * ρhi * (M * rlo / (8 * rhi * ρhi)) * (4 / rlo) := by
          gcongr
      _ = M / 2 := by field_simp; ring
  have hfix : d * r * ρhi * Y * (4 / rlo) ≤ M := by linarith
  -- the collar is thin
  have hxc : xc r d η w < (1 + l₂) * η := by
    have := xc_lt_of_mem_region hs0 hr0.le hd0.le hw; linarith
  have hthin : xc r d η w ≤
      ((M - d * r * ρhi * Y * (4 / rlo)) / ((ρhi + d * r) * √(3 * κmax) * (4 / rlo))) ^ 2 := by
    have hD : 0 < (ρhi + d * r) * √(3 * κmax) * (4 / rlo) := by
      have : 0 < √(3 * κmax) := Real.sqrt_pos.2 (by linarith)
      have : 0 ≤ d * r := by positivity
      positivity
    have hDA : (ρhi + d * r) * √(3 * κmax) * (4 / rlo) ≤ A := by
      rw [hAdef, capA, ← hρhidef]
      have : d * r ≤ rhi := by linarith [mul_le_of_le_one_left hr0.le hd2]
      gcongr
    have hq1 : M / (2 * A) ≤
        (M - d * r * ρhi * Y * (4 / rlo)) / ((ρhi + d * r) * √(3 * κmax) * (4 / rlo)) := by
      rw [show M / (2 * A) = (M / 2) / A by ring]
      exact div_le_div₀ (by linarith) (by linarith) hD hDA
    have h1 : (1 + l₂) * η ≤ (M / (2 * A)) ^ 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 1 + l₂)).1 hηthin; linarith
    have h2 : (M / (2 * A)) ^ 2 ≤
        ((M - d * r * ρhi * Y * (4 / rlo)) / ((ρhi + d * r) * √(3 * κmax) * (4 / rlo))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hq1 2
    linarith
  -- the dip condition at the launch radius
  have hlev : τlo ^ 2 + 4 * M ^ 2 / (κs * s ^ 2) < ‖Ψ O r d η w‖ ^ 2 := by
    have h1 := sq_norm_Ψ_ge_of_mem_region hs0 hr0.le hd0.le hηr hw
    have h2 : (rlo + τlo) / 2 ≤ r - η := by linarith
    have h3 : ((rlo + τlo) / 2) ^ 2 ≤ (r - η) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
    have h4 : 4 * M ^ 2 / (κs * s ^ 2) ≤ g / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  exact capExits_of_cut hζ hs0 hr0.le hd0.le hΦ0 hτ hR₁ hR₁x hκs hC₁ hs hγ hγ' hE0 hform
    hspeed h0 hw.1 hκz hκmax hY0 hy hρ (by positivity) hlip hW hMle hfix hthin hlev

open MathlibExt.Analysis.Scattering.TensorChartClass3D (ChartClass) in
/-- **The cap exits over the chart class `K`**: `capExits_of_eta` with `r_lo, r_hi, d_lo, l₂` read
off `K` (a member cap has `rr ∈ [K.rlo, K.rhi]`, `d ∈ [K.dlo, 1]`, region height `η₂ = K.l₂ η`).
The exits need only `0 < η ≤ capηExit K.rlo K.rhi K.dlo K.l₂ τlo κs C₁ s κmax`. -/
theorem capExits_of_class (K : ChartClass) {G : Form3D} {Ucol : Set E3} {xt : E3 → ℝ}
    (hK : K.Mem O r d G Ucol xt) {F S : ℝ} {χ ζ : ℝ → ℝ} (hζ : ∀ t, 3 / 4 ≤ t → ζ t = 0)
    {Φ : ℝ → E3} {w : E3} {lam θ : ℝ} (hΦ0 : Φ 0 = Ψ O r d η w)
    {γE' γE'' : ℝ → E3} {R xw τlo R₁ κs C₁ s κz κmax : ℝ}
    (hτ : 0 ≤ τlo) (hτr : τlo < K.rlo) (hR₁ : 0 < R₁) (hR₁x : R₁ ^ 2 = R ^ 2 + xw / 2)
    (hκs : 0 < κs) (hC₁ : 0 ≤ C₁) (hs : 0 < s)
    (hγ : ∀ t, HasDerivAt (Φ) (γE' t) t)
    (hγ' : ∀ t, HasDerivAt γE' (γE'' t) t)
    (hE0 : γE' 0 = fderiv ℝ (Ψ O r d η) w
      (∑ i, (WithLp.toLp 2 ![lam, Real.cos θ, Real.sin θ] : E3) i • frame r d η w i))
    (hform : ∀ t, τlo ≤ ‖Φ t‖ → ‖Φ t‖ ≤ R₁ →
      κs * ‖γE' t‖ ^ 2 - C₁ * inner ℝ (Φ t) (γE' t) ^ 2 ≤
        ‖γE' t‖ ^ 2 + inner ℝ (Φ t) (γE'' t))
    (hspeed : ∀ t, τlo ≤ ‖Φ t‖ → ‖Φ t‖ ≤ R₁ →
      s * ‖γE' 0‖ ≤ ‖γE' t‖)
    (h0 : ‖Ψ O r d η w‖ < R₁) (hκz : 0 < κz) (hκmax : κz ≤ κmax)
    (hη : 0 < η) (hηe : η ≤ capηExit K.rlo K.rhi K.dlo K.l₂ τlo κs C₁ s κmax)
    (hw : w ∈ region O r d η (K.l₂ * η))
    (hW : ownBendWeightCut F S χ ζ (xc r d η w) κz lam ≠ 0) :
    (∃ t, 0 ≤ t ∧ R ^ 2 + xw / 2 ≤ ‖Φ t‖ ^ 2) ∧
      ∃ t, 0 ≤ t ∧ R ^ 2 + xw / 2 ≤ ‖Φ (-t)‖ ^ 2 :=
  capExits_of_eta hζ K.rlo_pos K.dlo_pos K.l₂_pos.le hK.rr_mem ⟨hK.d_mem.1, hK.d_le_one⟩ hΦ0
    hτ hτr hR₁ hR₁x hκs hC₁ hs hγ hγ' hE0 hform hspeed h0 hκz hκmax hη hηe hw hW

/-! ## C3: measurability on the launch set where the exits exist -/

/-- **C3** (REVIEW_1774_N2): the window, extended by `0` off a measurable launch set `S` on which
both exits exist, is jointly measurable. -/
theorem measurable_shellWindow_on {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {Φ : X × ℝ → E3} {R xw : ℝ} {S : Set X} (hS : MeasurableSet S)
    (hΦ : Continuous Φ) (hxw : 0 ≤ xw)
    (hexf : ∀ p ∈ S, ∃ t, 0 ≤ t ∧ R ^ 2 + xw / 2 ≤ ‖Φ (p, t)‖ ^ 2)
    (hexb : ∀ p ∈ S, ∃ t, 0 ≤ t ∧ R ^ 2 + xw / 2 ≤ ‖Φ (p, -t)‖ ^ 2) :
    Measurable ((Prod.fst ⁻¹' S).indicator fun q : X × ℝ => shellWindow Φ R xw q.1 q.2) := by
  set ΦS : S × ℝ → E3 := fun q => Φ ((q.1 : X), q.2)
  have hΦS : Continuous ΦS := hΦ.comp (continuous_subtype_val.prodMap continuous_id)
  have hm := measurable_shellWindow (Φ := ΦS) (R := R) (x := xw) hΦS
    (fun p => hexf p.1 p.2) (fun p => hexb p.1 p.2) hxw
  have hT : MeasurableSet (Prod.fst ⁻¹' S : Set (X × ℝ)) := measurable_fst hS
  refine measurable_of_restrict_of_restrict_compl hT ?_ ?_
  · have hmap : Measurable fun q : (Prod.fst ⁻¹' S : Set (X × ℝ)) =>
        ((⟨(q : X × ℝ).1, q.2⟩ : S), (q : X × ℝ).2) :=
      (measurable_fst.comp measurable_subtype_coe).subtype_mk.prodMk
        (measurable_snd.comp measurable_subtype_coe)
    convert hm.comp hmap using 1
    funext q
    simp only [Set.domRestrict_apply, Function.comp_apply, Set.indicator_of_mem q.2]
    rfl
  · convert (measurable_const : Measurable fun _ : ((Prod.fst ⁻¹' S)ᶜ : Set (X × ℝ)) => (0 : ℝ))
      using 1
    funext q
    simp only [Set.domRestrict_apply]
    exact Set.indicator_of_notMem q.2 _

end MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D
