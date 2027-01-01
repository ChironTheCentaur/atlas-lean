/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PolarCapScatChart3D
public import MathlibExt.Analysis.Scattering.ShellLaunchSlope3D

/-!
# Exits of the cap chord windows (tensor rigidity, ruling (iv) of RULING_EXIT_FRAME)

The chord window of `ShellChordWindowBand3D` read on a polar-cap family: `Φ_c(p, t) = Ψ(γ_p t)`
(the Euclidean image of the box curve), levels `‖Φ_c‖² = R² + xw/4, R² + xw/2` about `0`.

* `norm_Ψ_sq`: `‖Ψ w‖² = ρ² - 2 d r ρ q + d² r²` with `q = (1 + |y|²)^{-1/2}`.
* `inner_Ψ_fderiv`: **the radial row against the centred spheres**,
  `⟪Ψ w, DΨ_w a⟫ = (ρ² - d r ρ q) a₀ + d r ρ q³ (y₁ a₁ + y₂ a₂)`.
  At the scattering launch `a = (x²λ/ρ, x cos θ, x sin θ)` the cross term is FIRST order in `x`
  (`d r ρ q³ x ⟪y, ω⟫`): against the `|z|` spheres the relative slope keeps a fixed part
  `≍ d r ρ |y| / c_t`, which the ζ cut does not remove (`capLaunch_rad`).
* `capLaunch_rad`, `capLaunch_tan`: `hrad` (`a = ρ + d r`, `b = d r ρ Y` for `|y| ≤ Y`) and
  `htan` (`c_t = 1 / L` from a Lipschitz bound `‖a‖ ≤ L ‖DΨ_w a‖`).
* `CapWindowAt`: the named window inputs of one cap launch (interface agreed with
  "Wire tensor rigidity end theorem"); `capExits_of_cut`: its fields `hexf`, `hexb` for a launch
  that the cut keeps, with `|y| ≤ Y`, a thin collar and a small fixed part.
* `measurable_shellWindow_on`: C3 of REVIEW_1774_N2. The window is measurable on the launch set
  `S` where the exits exist, extended by `0` off `S` (`S` measurable).

Route and status: thread "Prove exit slopes for tensor rigidity",
`herglotz-d1/t3-scat-4f/kernel2box/k2b5/win3/STATUS_N2.md`. No novelty is claimed.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real MeasureTheory

namespace MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 ScatChart CurveFamily)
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

/-! ## The named window inputs of a cap launch -/

/-- **The window inputs of one cap launch** (interface of "Wire tensor rigidity end theorem"):
`Φ_c(p, t) = Ψ(γ_p t)`, levels `R² + xw/4` and `R² + xw/2` about `0` (`R` = `NullG`'s radius,
`xw` a fixed window thickness). -/
structure CapWindowAt (O : E3 ≃ₗᵢ[ℝ] E3) (rr d η R xw : ℝ) {ch : ScatChart}
    (fam : CurveFamily ch) (w : E3) (lam θ : ℝ) : Prop where
  hexf : ∃ t, 0 ≤ t ∧ R ^ 2 + xw / 2 ≤ ‖Ψ O rr d η (fam.γ w lam θ t)‖ ^ 2
  hexb : ∃ t, 0 ≤ t ∧ R ^ 2 + xw / 2 ≤ ‖Ψ O rr d η (fam.γ w lam θ (-t))‖ ^ 2
  h0 : ‖Ψ O rr d η w‖ ^ 2 < R ^ 2 + xw / 4
  rad : ∃ φ' φ'' : ℝ → ℝ,
    (∀ s, HasDerivAt (fun t => ‖Ψ O rr d η (fam.γ w lam θ t)‖ ^ 2) (φ' s) s) ∧
    (∀ s, HasDerivAt φ' (φ'' s) s) ∧
    ∀ s, R ^ 2 < ‖Ψ O rr d η (fam.γ w lam θ s)‖ ^ 2 → 0 ≤ φ'' s

/-- **The exits of a cap launch kept by the ζ cut** (`hexf`, `hexb` of `CapWindowAt`). The family
is launched with the scattering-frame velocity `(λ, cos θ, sin θ)` at `w` (`Launch`); `γE`,
`γE'`, `γE''` are the Euclidean curve `Ψ ∘ γ` and its derivatives, with the sphere form and
speed floor of the convex shell `τlo ≤ ‖·‖ ≤ R₁`, `R₁² = R² + xw/2`. Inputs on the launch:
`|y| ≤ Y`, `ρ ≤ ρhi`, the Lipschitz bound `L` of `Ψ⁻¹`, a small fixed part
`d r ρhi Y L ≤ M = s √(κs / (2(C₁+1)))`, a thin collar `x_c(w) ≤ ((M - d r ρhi Y L) /
((ρhi + d r) √(3κmax) L))²` and the dip condition `τlo² + 4 M² / (κs s²) < ‖Ψ w‖²`. -/
theorem capExits_of_cut {F S : ℝ} {χ ζ : ℝ → ℝ} (hζ : ∀ t, 3 / 4 ≤ t → ζ t = 0)
    (hs0 : 0 < s₀ r d η) (hr : 0 ≤ r) (hd : 0 ≤ d) {ch : ScatChart} (hfr : ch.frame = frame r d η)
    {fam : CurveFamily ch} {w : E3} {lam θ : ℝ}
    (hvel : fam.vel w lam θ 0 = WithLp.toLp 2 ![lam, Real.cos θ, Real.sin θ])
    {γE' γE'' : ℝ → E3} {R xw τlo R₁ κs C₁ s κz κmax Y ρhi L : ℝ}
    (hτ : 0 ≤ τlo) (hR₁ : 0 < R₁) (hR₁x : R₁ ^ 2 = R ^ 2 + xw / 2) (hκs : 0 < κs)
    (hC₁ : 0 ≤ C₁) (hs : 0 < s)
    (hγ : ∀ t, HasDerivAt (fun t => Ψ O r d η (fam.γ w lam θ t)) (γE' t) t)
    (hγ' : ∀ t, HasDerivAt γE' (γE'' t) t)
    (hform : ∀ t, τlo ≤ ‖Ψ O r d η (fam.γ w lam θ t)‖ → ‖Ψ O r d η (fam.γ w lam θ t)‖ ≤ R₁ →
      κs * ‖γE' t‖ ^ 2 - C₁ * inner ℝ (Ψ O r d η (fam.γ w lam θ t)) (γE' t) ^ 2 ≤
        ‖γE' t‖ ^ 2 + inner ℝ (Ψ O r d η (fam.γ w lam θ t)) (γE'' t))
    (hspeed : ∀ t, τlo ≤ ‖Ψ O r d η (fam.γ w lam θ t)‖ → ‖Ψ O r d η (fam.γ w lam θ t)‖ ≤ R₁ →
      s * ‖γE' 0‖ ≤ ‖γE' t‖)
    (h0 : ‖Ψ O r d η w‖ < R₁) (hxpos : 0 < xc r d η w) (hκz : 0 < κz) (hκmax : κz ≤ κmax)
    (hY : 0 ≤ Y) (hy : w 1 ^ 2 + w 2 ^ 2 ≤ Y ^ 2) (hρhi : ρc r d η w ≤ ρhi) (hL : 0 < L)
    (hlip : ∀ a, ‖a‖ ≤ L * ‖fderiv ℝ (Ψ O r d η) w a‖)
    (hW : ownBendWeightCut F S χ ζ (xc r d η w) κz lam ≠ 0)
    (hfix : d * r * ρhi * Y * L ≤ s * √(κs / (2 * (C₁ + 1))))
    (hthin : xc r d η w ≤ ((s * √(κs / (2 * (C₁ + 1))) - d * r * ρhi * Y * L) /
      ((ρhi + d * r) * √(3 * κmax) * L)) ^ 2)
    (hlev : τlo ^ 2 + 4 * (s * √(κs / (2 * (C₁ + 1)))) ^ 2 / (κs * s ^ 2) < ‖Ψ O r d η w‖ ^ 2) :
    (∃ t, 0 ≤ t ∧ R ^ 2 + xw / 2 ≤ ‖Ψ O r d η (fam.γ w lam θ t)‖ ^ 2) ∧
      ∃ t, 0 ≤ t ∧ R ^ 2 + xw / 2 ≤ ‖Ψ O r d η (fam.γ w lam θ (-t))‖ ^ 2 := by
  have hγ0 : fam.γ w lam θ 0 = w := fam.start w lam θ
  -- the Euclidean launch velocity
  set a := ∑ i, (WithLp.toLp 2 ![lam, Real.cos θ, Real.sin θ] : E3) i • frame r d η w i
  have hbox : HasDerivAt (fam.γ w lam θ) a 0 := by
    have := fam.hasDerivAt_γ w lam θ 0
    rwa [hγ0, hvel, hfr] at this
  have hΨd : HasFDerivAt (Ψ O r d η) (fderiv ℝ (Ψ O r d η) w) (fam.γ w lam θ 0) := by
    rw [hγ0]
    exact ((contDiff_Ψ (O := O) (r := r) (d := d) (η := η) (n := 1)).differentiable
      one_ne_zero w).hasFDerivAt
  have hE0 : γE' 0 = fderiv ℝ (Ψ O r d η) w a :=
    (hγ 0).unique (hΨd.comp_hasDerivAt 0 hbox)
  have hρ : 0 < ρc r d η w := ρc_pos hs0 w
  have hρhi0 : 0 < ρhi := hρ.trans_le hρhi
  have hx := hxpos.le
  -- `hrad` and `htan`, with `a = ρhi + d r`, `b = d r ρhi Y`, `c_t = 1 / L`
  have hrad : |inner ℝ (Ψ O r d η (fam.γ w lam θ 0)) (γE' 0)| ≤
      (ρhi + d * r) * xc r d η w ^ 2 * |lam| + d * r * ρhi * Y * xc r d η w := by
    rw [hγ0, hE0]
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
  have := windowExits_of_cut₁ (γ := fun t => Ψ O r d η (fam.γ w lam θ t)) (γ' := γE')
    (γ'' := γE'') (R := R) (x := xw) (lam := lam) (b := d * r * ρhi * Y) hζ hτ hR₁ hR₁x hκs
    hC₁ hs hv hγ hγ' hform hspeed (by rwa [hγ0]) hxpos hκz hκmax hab hdrY
    (one_div_pos.2 hL) hW hrad htan (by rw [e1]; exact hfix) (by rw [e1, e2]; exact hthin)
    (by rw [hγ0]; exact hlev)
  exact this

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
