/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedHerglotzConformalSliceArea3D

/-! # Conformal volume inequality on a curved Herglotz ball in `ℝ³`, and `c ≡ 1` under an
equal-volume hypothesis

The background is the simple radial metric `g₀ = n(‖x‖)² |dx|²` on the ball of radius `R` in
Euclidean three-space `E3` (`IsSimpleHerglotzRadial`), and `g₁ = c² g₀` is a conformal
perturbation by a continuous `c ≥ 0`. Write `d₀ = radialBdryDist` and `d_c = confBdryDist` for the
two boundary distances. The `g₁`-volume of the ball is
`confVolume n R c = ∫_{‖x‖<R} c(x)³ n(‖x‖)³ dx`, and `confVolume n R 1` is the `g₀`-volume.

## Main results

* `conformal_sliceVol_ge`: on every central plane, `d_c ≥ d₀` gives
  `∫_P n³ |x| dA ≤ ∫_P c n³ |x| dA` (#1505's Santaló identity with the impact-parameter weight
  `p`, whose kernel is `∫₀^ρ p / √(ρ² - p²) dp = ρ`).
* `crofton_coord`: a Funk–Crofton formula for central planes in coordinates: averaging the
  `|x|`-weighted plane integral of `G ≥ 0` against `sin φ dφ dα` over the plane normals gives
  `2π ∫_{ℝ³} G`. Proved through signed polar coordinates, the angular integral
  `∫_{-π}^{π} dψ / (ρ² cos² ψ + c²) = 2π / (|c| √(ρ² + c²))`, an axial average and
  cylindrical coordinates.
* `conformal_mean_volume_ge`: if `d_c ≥ d₀` on boundary pairs, `∫_B n³ ≤ ∫_B c n³`.
* `conformal_volume_ge`: if `d_c ≥ d₀` on boundary pairs, `confVolume n R 1 ≤ confVolume n R c`,
  from `c³ - 3c + 2 = (c - 1)² (c + 2) ≥ 0`.
* `conformal_eq_one_of_volume_le`: if in addition the `g₁`-volume is NOT LARGER than the
  `g₀`-volume, then `c ≡ 1` on the closed ball.
* `confVolume_eq_integral_sqrt`: `confVolume n R c = ∫_{‖x‖≤R} (√(c² n²))³`, the form of the
  Riemannian volume `∫ (√λ)³` of `λ |dx|²` with `λ = c² n²`.

## What it does not claim

This is NOT boundary rigidity: `d_c = d₀` alone is not shown to force `c ≡ 1`. The equality case
assumes the volume comparison, which for a general `g₁` needs Santaló's formula for the non-radial
metric `g₁` and the matching of its exit times with `g₀`'s; that is not formalized here. The
background `g₀` is radial and the space is `ℝ³`.

The hypothesis `d_c ≥ d₀` holds trivially for `c ≥ 1`, where the conclusions are immediate; the
inequality has content only where `c < 1` somewhere, and no such example is formalized here.
The constant factor `c ≡ 2` (`area_hypothesis_needed` in #1505) also shows the equal-volume
hypothesis cannot be dropped.

Known on paper: Croke, J. Differential Geom. 33 (1991) 445–464 (conformal volume inequality via
Santaló's formula; statement not re-read against the source); Mukhometov, Dokl. Akad. Nauk SSSR
232 (1977) and Sibirsk. Mat. Zh. 22 (1981) (2D); Mukhometov–Romanov, Dokl. Akad. Nauk SSSR 243
(1978) and Beylkin, Zap. Nauchn. Sem. LOMI 84 (1979) (conformal uniqueness). The Funk–Crofton
formula for planes through the origin is classical integral geometry (Santaló, Integral Geometry
and Geometric Probability, 1976). This file formalizes the volume inequality for radial simple
`g₀` in `ℝ³` through central slices; conformal rigidity itself is not formalized.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CurvedHerglotzConformalVolume3D

open MeasureTheory Set Real Filter Topology
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzConformalSliceArea3D

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- `∫₀^ρ p dp / √(ρ² - p²) = ρ`, as a lower Lebesgue integral. -/
theorem lintegral_p_div_sqrt {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ p in Ioo 0 ρ, ENNReal.ofReal p * ENNReal.ofReal (1 / √(ρ ^ 2 - p ^ 2)) =
      ENNReal.ofReal ρ := by
  set g : ℝ → ℝ := fun p => -√(ρ ^ 2 - p ^ 2)
  have hcont : ContinuousOn g (Icc 0 ρ) := by fun_prop
  have hderiv : ∀ p ∈ Ioo 0 ρ, HasDerivAt g (p * (1 / √(ρ ^ 2 - p ^ 2))) p := by
    intro p hp
    have hpos : 0 < ρ ^ 2 - p ^ 2 := by nlinarith [hp.1, hp.2]
    have h := ((hasDerivAt_id p).pow 2 |>.const_sub (ρ ^ 2)).sqrt hpos.ne' |>.neg
    convert h using 1
    · ext y; simp [g]
    · have hs : 0 < √(ρ ^ 2 - p ^ 2) := Real.sqrt_pos.2 hpos
      simp only [Pi.pow_apply, id, Nat.cast_ofNat]
      field_simp
      ring
  have hnn : ∀ p ∈ Ioo 0 ρ, 0 ≤ p * (1 / √(ρ ^ 2 - p ^ 2)) := fun p hp => by
    have := hp.1; positivity
  have hint : IntegrableOn (fun p => p * (1 / √(ρ ^ 2 - p ^ 2))) (Ioc 0 ρ) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hnn
  have hval : ∫ p in (0 : ℝ)..ρ, p * (1 / √(ρ ^ 2 - p ^ 2)) = ρ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hρ.le hcont hderiv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hρ.le).2 hint)]
    simp [g, Real.sqrt_sq hρ.le]
  have hcongr : ∀ p ∈ Ioo 0 ρ, ENNReal.ofReal p * ENNReal.ofReal (1 / √(ρ ^ 2 - p ^ 2)) =
      ENNReal.ofReal (p * (1 / √(ρ ^ 2 - p ^ 2))) := fun p hp =>
    (ENNReal.ofReal_mul hp.1.le).symm
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
    ← ofReal_integral_eq_lintegral_ofReal (hint.mono_set Ioo_subset_Ioc_self)
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hnn)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ.le, hval]


/-- The `|x|`-weighted `g₀`-area integral of `f` over a central slice, in polar coordinates:
`∫₀^R (∫₀^{2π} f(r e(θ)) dθ) n(r)³ r² dr = ∫_P f n³ |x| dA`. -/
def sliceVol (n : ℝ → ℝ) (R : ℝ) (f : V → ℝ) (u₁ u₂ : V) : ℝ :=
  ∫ r in (0 : ℝ)..R, circleInt f u₁ u₂ r * (n r ^ 3 * r ^ 2)

omit [CompleteSpace V] in
theorem sliceVol_nonneg (n : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) (hnn : ∀ r ∈ Icc 0 R, 0 ≤ n r)
    {f : V → ℝ} (hf0 : ∀ x, 0 ≤ f x) (u₁ u₂ : V) : 0 ≤ sliceVol n R f u₁ u₂ :=
  intervalIntegral.integral_nonneg hR fun r hr =>
    mul_nonneg (circleInt_nonneg hf0 u₁ u₂ r) (mul_nonneg (pow_nonneg (hnn r hr) 3) (sq_nonneg _))

omit [CompleteSpace V] in
/-- **Santaló identity with the impact-parameter weight `p`** (the 3D line density restricted to
a central plane): `∫_p p ∫_θ I_f(p, θ) = 2 ∫_P f n³ |x| dA`. -/
theorem fan_santalo_p {n ρ' : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    {f : V → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) (u₁ u₂ : V) :
    ∫⁻ p in Ioo 0 (rho n R), ENNReal.ofReal p * ∫⁻ θ in Ioc 0 (2 * π),
        ENNReal.ofReal (fanXRay n R f u₁ u₂ p θ) =
      ENNReal.ofReal (2 * sliceVol n R f u₁ u₂) := by
  rw [fan_santalo_weighted hR hn hρd hρ'c hρ'pos hf hf0 u₁ u₂ ENNReal.measurable_ofReal]
  have hnn : ∀ r ∈ Ioo 0 R, 0 ≤ circleInt f u₁ u₂ r * (n r ^ 3 * r ^ 2) := fun r hr =>
    mul_nonneg (circleInt_nonneg hf0 u₁ u₂ r) (mul_nonneg (pow_nonneg
      (index_pos_of_mem hR hρd hρ'c hρ'pos ⟨hr.1, hr.2.le⟩).le 3) (sq_nonneg _))
  have hstep : ∀ r ∈ Ioo 0 R,
      ENNReal.ofReal (2 * circleInt f u₁ u₂ r * (n r ^ 2 * r)) *
        ∫⁻ p in Ioo 0 (rho n r), ENNReal.ofReal p * ENNReal.ofReal (1 / √(rho n r ^ 2 - p ^ 2)) =
      ENNReal.ofReal (2 * (circleInt f u₁ u₂ r * (n r ^ 3 * r ^ 2))) := by
    intro r hr
    have h0 : 0 ≤ 2 * circleInt f u₁ u₂ r * (n r ^ 2 * r) :=
      mul_nonneg (mul_nonneg zero_le_two (circleInt_nonneg hf0 u₁ u₂ r))
        (mul_nonneg (sq_nonneg _) hr.1.le)
    rw [lintegral_p_div_sqrt (rho_pos_of_mem hR hρd hρ'c hρ'pos ⟨hr.1, hr.2.le⟩),
      ← ENNReal.ofReal_mul h0, rho]
    congr 1; ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hstep]
  have hcont : ContinuousOn (fun r => 2 * (circleInt f u₁ u₂ r * (n r ^ 3 * r ^ 2))) (Icc 0 R) :=
    continuousOn_const.mul ((continuous_circleInt hf u₁ u₂).continuousOn.mul
      ((hn.pow 3).mul (continuousOn_id.pow 2)))
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun r hr => mul_nonneg zero_le_two (hnn r hr))), integral_const_mul,
    sliceVol, intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]

/-- **Weighted slice inequality.** Under `d_c ≥ d₀`, every central slice has
`∫_P c n³ |x| dA ≥ ∫_P n³ |x| dA`. -/
theorem conformal_sliceVol_ge {n : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (h : IsSimpleHerglotzRadial n R)
    {c : V → ℝ} (hc : Continuous c) (hc0 : ∀ x, 0 ≤ c x)
    (hd : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      radialBdryDist n R x y ≤ confBdryDist n R c x y)
    {u₁ u₂ : V} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : inner ℝ u₁ u₂ = 0) :
    sliceVol n R (fun _ => 1) u₁ u₂ ≤ sliceVol n R c u₁ u₂ := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos⟩ := h.exists_rho_deriv
  have hnn := index_nonneg_of_strictMono hR h.cont (h.strictMono hR)
  have hle : ∫⁻ p in Ioo 0 (rho n R), ENNReal.ofReal p * ∫⁻ θ in Ioc 0 (2 * π),
      ENNReal.ofReal (fanXRay n R (fun _ => 1) u₁ u₂ p θ) ≤
      ∫⁻ p in Ioo 0 (rho n R), ENNReal.ofReal p * ∫⁻ θ in Ioc 0 (2 * π),
        ENNReal.ofReal (fanXRay n R c u₁ u₂ p θ) :=
    setLIntegral_mono' measurableSet_Ioo fun p hp => mul_le_mul_right (lintegral_mono fun θ =>
      ENNReal.ofReal_le_ofReal (fanXRay_one_le hR h hc hc0 hd hu₁ hu₂ hu₁₂ hp θ)) _
  rw [fan_santalo_p hR h.cont hρd hρ'c hρ'pos continuous_const (fun _ => zero_le_one) u₁ u₂,
    fan_santalo_p hR h.cont hρd hρ'c hρ'pos hc hc0 u₁ u₂,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two (sliceVol_nonneg n hR.le hnn hc0 u₁ u₂))]
    at hle
  linarith


theorem setLIntegral_Ioc_periodic {f : ℝ → ENNReal} (hf : Function.Periodic f (2 * π)) (s t : ℝ) :
    ∫⁻ a in Ioc s (s + 2 * π), f a = ∫⁻ a in Ioc t (t + 2 * π), f a := by
  have : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  have h : ∀ u, ∫⁻ a in Ioc u (u + 2 * π), f a = ∫⁻ b : AddCircle (2 * π), hf.lift b := fun u => by
    rw [← AddCircle.lintegral_preimage (T := 2 * π) u]
    simp only [Function.Periodic.lift_coe]
  rw [h s, h t]

/-- Shifting the angle does not change the full-period lower integral. -/
theorem lintegral_Ioc_shift {f : ℝ → ENNReal} (hf : Function.Periodic f (2 * π)) (ψ : ℝ) :
    ∫⁻ α in Ioc (-π) π, f (α + ψ) = ∫⁻ α in Ioc (-π) π, f α := by
  have e1 : ∫⁻ α in Ioc (-π) π, f (α + ψ) =
      ∫⁻ α, (Ioc (-π + ψ) (-π + ψ + 2 * π)).indicator f (α + ψ) := by
    rw [← lintegral_indicator measurableSet_Ioc]
    congr 1; ext α
    simp only [Set.indicator_apply, mem_Ioc]
    congr 1
    apply propext; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [e1, lintegral_add_right_eq_self (fun x => (Ioc (-π + ψ) (-π + ψ + 2 * π)).indicator f x) ψ,
    lintegral_indicator measurableSet_Ioc, setLIntegral_Ioc_periodic hf (-π + ψ) (-π)]
  rw [show -π + 2 * π = π by ring]


/-- Polar coordinates with the weight `|sin φ|`: the Jacobian `s` turns `|sin φ|` into
`|c| / (a² + c²)`. -/
theorem lintegral_polar_abs_sin {F : ℝ × ℝ → ENNReal} (hF : Measurable F) :
    ∫⁻ s in Ioi 0, ∫⁻ φ in Ioo (-π) π,
        ENNReal.ofReal |Real.sin φ| * F (s * Real.cos φ, s * Real.sin φ) =
      ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (|q.2| / (q.1 ^ 2 + q.2 ^ 2)) * F q := by
  rw [← lintegral_comp_polarCoord_symm]
  have hK : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 • (ENNReal.ofReal (|(polarCoord.symm p).2| /
        ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)) * F (polarCoord.symm p)) := by
    have hc : Continuous fun p : ℝ × ℝ => polarCoord.symm p := by
      simp only [polarCoord_symm_apply]; fun_prop
    refine (ENNReal.measurable_ofReal.comp measurable_fst).smul ?_
    refine (ENNReal.measurable_ofReal.comp ?_).mul (hF.comp hc.measurable)
    exact ((continuous_abs.comp (continuous_snd.comp hc)).measurable).div
      (((continuous_fst.comp hc).pow 2).add ((continuous_snd.comp hc).pow 2)).measurable
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [htarget, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hK.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
  simp only [polarCoord_symm_apply, smul_eq_mul]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hs)]
  congr 2
  have hs0 : (0 : ℝ) < s := hs
  have h1 : (s * Real.cos φ) ^ 2 + (s * Real.sin φ) ^ 2 = s ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq φ]
  rw [h1, abs_mul, abs_of_pos hs0]
  field_simp


/-- Cylindrical coordinates on `ℝ × ℝ × ℝ` (polar in the first two coordinates). -/
theorem lintegral_cylindrical {f : ℝ × ℝ × ℝ → ENNReal} (hf : Measurable f) :
    ∫⁻ v, f v = ∫⁻ ρ in Ioi 0, ∫⁻ ψ in Ioo (-π) π,
      ENNReal.ofReal ρ * ∫⁻ c, f (ρ * Real.cos ψ, ρ * Real.sin ψ, c) := by
  have h1 : ∫⁻ v, f v = ∫⁻ q : (ℝ × ℝ) × ℝ, f (MeasurableEquiv.prodAssoc q) :=
    ((volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)).lintegral_comp_emb
      MeasurableEquiv.prodAssoc.measurableEmbedding f).symm
  have hg : Measurable fun q : ℝ × ℝ => ∫⁻ c, f (q.1, q.2, c) :=
    (hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk
      measurable_snd))).lintegral_prod_right'
  rw [h1, Measure.volume_eq_prod, lintegral_prod (fun q : (ℝ × ℝ) × ℝ =>
    f (MeasurableEquiv.prodAssoc q)) (hf.comp MeasurableEquiv.prodAssoc.measurable).aemeasurable]
  simp only [MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_mk, Equiv.prodAssoc_apply]
  change ∫⁻ q : ℝ × ℝ, (fun q : ℝ × ℝ => ∫⁻ c, f (q.1, q.2, c)) q = _
  rw [← lintegral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  have hK : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 •
      ∫⁻ c, f ((polarCoord.symm p).1, (polarCoord.symm p).2, c) := by
    have hc : Continuous fun p : ℝ × ℝ => polarCoord.symm p := by
      simp only [polarCoord_symm_apply]; fun_prop
    exact (ENNReal.measurable_ofReal.comp measurable_fst).smul (hg.comp hc.measurable)
  rw [htarget, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hK.aemeasurable]
  simp only [polarCoord_symm_apply, smul_eq_mul]


theorem lintegral_Iic_neg (g : ℝ → ENNReal) :
    ∫⁻ s in Iic 0, g s = ∫⁻ s in Ioi 0, g (-s) := by
  rw [← lintegral_indicator measurableSet_Iic, ← lintegral_neg_eq_self,
    setLIntegral_congr Ioi_ae_eq_Ici, ← lintegral_indicator measurableSet_Ici]
  congr 1; ext s
  simp only [Set.indicator_apply, mem_Iic, mem_Ici, neg_nonpos]

theorem lintegral_Ioo_sub_pi (f : ℝ → ENNReal) :
    ∫⁻ φ in Ioo 0 π, f (φ - π) = ∫⁻ φ in Ioo (-π) 0, f φ := by
  have e1 : ∫⁻ φ in Ioo 0 π, f (φ - π) = ∫⁻ φ, (Ioo (-π) 0).indicator f (φ + -π) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    congr 1; ext φ
    simp only [Set.indicator_apply, mem_Ioo, ← sub_eq_add_neg]
    congr 1
    apply propext; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [e1, lintegral_add_right_eq_self (fun x => (Ioo (-π) 0).indicator f x) (-π),
    lintegral_indicator measurableSet_Ioo]

/-- **Signed polar coordinates.** `s` runs over all of `ℝ` and `φ` over `(0, π)`. -/
theorem lintegral_signed_polar {H : ℝ × ℝ → ENNReal} (hH : Measurable H) :
    ∫⁻ φ in Ioo 0 π, ∫⁻ s, ENNReal.ofReal (Real.sin φ) * H (s * Real.cos φ, s * Real.sin φ) =
      ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (|q.2| / (q.1 ^ 2 + q.2 ^ 2)) * H q := by
  rw [← lintegral_polar_abs_sin hH]
  set F : ℝ → ℝ → ENNReal := fun s φ =>
    ENNReal.ofReal |Real.sin φ| * H (s * Real.cos φ, s * Real.sin φ) with hFdef
  have hF : Measurable (Function.uncurry F) := by
    refine (ENNReal.measurable_ofReal.comp ?_).mul (hH.comp ?_)
    · exact (continuous_abs.comp (Real.continuous_sin.comp continuous_snd)).measurable
    · exact (by fun_prop : Continuous fun p : ℝ × ℝ =>
        (p.1 * Real.cos p.2, p.1 * Real.sin p.2)).measurable
  have hA : Measurable fun φ => ∫⁻ s in Ioi 0, F s φ :=
    (hF.comp measurable_swap).lintegral_prod_right'
  have hA' : Measurable fun φ => ∫⁻ s in Ioi 0, F s (φ - π) := hA.comp (measurable_id.sub_const π)
  rw [lintegral_lintegral_swap hF.aemeasurable]
  rw [← Ioo_union_Ico_eq_Ioo (neg_lt_zero.2 pi_pos) pi_pos.le,
    lintegral_union measurableSet_Ico (Set.disjoint_left.2 fun x h1 h2 => by
      exact absurd h2.1 (not_le.2 h1.2)),
    setLIntegral_congr (Ioo_ae_eq_Ico (a := (0 : ℝ)) (b := π)).symm,
    ← lintegral_Ioo_sub_pi,
    ← lintegral_add_left hA']
  refine setLIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  rw [← lintegral_add_compl _ measurableSet_Ioi, compl_Ioi, lintegral_Iic_neg, add_comm]
  congr 1
  · refine setLIntegral_congr_fun measurableSet_Ioi fun σ _ => ?_
    simp only [hFdef, Real.sin_sub_pi, Real.cos_sub_pi, abs_neg, abs_of_pos hs, neg_mul, mul_neg]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun σ _ => ?_
    simp only [hFdef, abs_of_pos hs]

theorem integral_inv_cos_sq_half {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) :
    ∫ ψ in (-(π / 2))..(π / 2), 1 / (A * Real.cos ψ ^ 2 + B) = π / (√B * √(A + B)) := by
  have hAB : 0 < A + B := by linarith
  have hsB : 0 < √B := Real.sqrt_pos.2 hB
  have hsAB : 0 < √(A + B) := Real.sqrt_pos.2 hAB
  set k := √B / √(A + B) with hk
  have hkpos : 0 < k := div_pos hsB hsAB
  set F : ℝ → ℝ := fun ψ => arctan (k * Real.tan ψ) / (√B * √(A + B))
  have hderiv : ∀ ψ ∈ Ioo (-(π / 2)) (π / 2), HasDerivAt F (1 / (A * Real.cos ψ ^ 2 + B)) ψ := by
    intro ψ hψ
    have hc : Real.cos ψ ≠ 0 := (Real.cos_pos_of_mem_Ioo hψ).ne'
    have h := (((Real.hasDerivAt_tan hc).const_mul k).arctan).div_const (√B * √(A + B))
    convert h using 1
    have hc2 : 0 < Real.cos ψ ^ 2 := by positivity
    have hsq : √B ^ 2 = B := Real.sq_sqrt hB.le
    have hsq2 : √(A + B) ^ 2 = A + B := Real.sq_sqrt hAB.le
    rw [Real.tan_eq_sin_div_cos, hk]
    have hden : 0 < A * Real.cos ψ ^ 2 + B := by positivity
    field_simp
    have hs : Real.sin ψ ^ 2 = 1 - Real.cos ψ ^ 2 := by linarith [Real.sin_sq_add_cos_sq ψ]
    rw [hs]
    nlinarith [hsq, hsq2]
  have hcont : Continuous fun ψ => 1 / (A * Real.cos ψ ^ 2 + B) := by
    refine continuous_const.div ((continuous_const.mul (Real.continuous_cos.pow 2)).add
      continuous_const) fun ψ => ?_
    have : 0 ≤ A * Real.cos ψ ^ 2 := by positivity
    exact (by linarith : (0 : ℝ) < A * Real.cos ψ ^ 2 + B).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by linarith [pi_pos]) hderiv
    (hcont.intervalIntegrable _ _) (fa := (-(π / 2)) / (√B * √(A + B)))
    (fb := (π / 2) / (√B * √(A + B)))]
  · ring
  · refine ((tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp ?_).div_const _
    exact (tendsto_tan_neg_pi_div_two).const_mul_atBot hkpos
  · refine ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ?_).div_const _
    exact (tendsto_tan_pi_div_two).const_mul_atTop hkpos

theorem integral_inv_cos_sq {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) :
    ∫ ψ in (-π)..π, 1 / (A * Real.cos ψ ^ 2 + B) = 2 * π / (√B * √(A + B)) := by
  set g : ℝ → ℝ := fun ψ => 1 / (A * Real.cos ψ ^ 2 + B)
  have hper : Function.Periodic g π := fun ψ => by simp [g, Real.cos_add_pi]
  have hcont : Continuous g := by
    refine continuous_const.div ((continuous_const.mul (Real.continuous_cos.pow 2)).add
      continuous_const) fun ψ => ?_
    have : 0 ≤ A * Real.cos ψ ^ 2 := by positivity
    exact (by linarith : (0 : ℝ) < A * Real.cos ψ ^ 2 + B).ne'
  have h1 := hper.intervalIntegral_add_eq (-π) (-(π / 2))
  have h2 := hper.intervalIntegral_add_eq 0 (-(π / 2))
  rw [show -π + π = 0 by ring, show -(π / 2) + π = π / 2 by ring] at h1
  rw [show (0 : ℝ) + π = π by ring, show -(π / 2) + π = π / 2 by ring] at h2
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hcont.intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _), h1, h2, integral_inv_cos_sq_half hA hB]
  ring


/-- The fiber weight of the Funk–Crofton average: for `c ≠ 0` the angular integral of
`|c| √(ρ² + c²) / (ρ² cos² ψ + c²)` is `2π`. -/
theorem lintegral_fiber_weight {K : ℝ × ℝ → ENNReal} (hK : Measurable K) {c : ℝ} (hc : c ≠ 0) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (|c| / (p.1 ^ 2 + c ^ 2)) *
        (ENNReal.ofReal √(p.2 ^ 2 + p.1 ^ 2 + c ^ 2) * K (√(p.1 ^ 2 + p.2 ^ 2), c)) =
      ENNReal.ofReal (2 * π) * ∫⁻ ρ in Ioi 0, ENNReal.ofReal ρ * K (ρ, c) := by
  have hc2 : 0 < c ^ 2 := by positivity
  have hcont : Continuous fun p : ℝ × ℝ => polarCoord.symm p := by
    simp only [polarCoord_symm_apply]; fun_prop
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (|c| / (p.1 ^ 2 + c ^ 2)) *
      (ENNReal.ofReal √(p.2 ^ 2 + p.1 ^ 2 + c ^ 2) * K (√(p.1 ^ 2 + p.2 ^ 2), c)) := by
    refine (ENNReal.measurable_ofReal.comp ?_).mul ((ENNReal.measurable_ofReal.comp ?_).mul
      (hK.comp ?_))
    · exact ((continuous_const.div ((continuous_fst.pow 2).add continuous_const)
        fun p => (by positivity : (0 : ℝ) < p.1 ^ 2 + c ^ 2).ne' :
        Continuous fun p : ℝ × ℝ => |c| / (p.1 ^ 2 + c ^ 2))).measurable
    · exact (by fun_prop : Continuous fun p : ℝ × ℝ => √(p.2 ^ 2 + p.1 ^ 2 + c ^ 2)).measurable
    · exact (by fun_prop : Continuous fun p : ℝ × ℝ => (√(p.1 ^ 2 + p.2 ^ 2), c)).measurable
  rw [← lintegral_comp_polarCoord_symm]
  have hm' : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 •
      (ENNReal.ofReal (|c| / ((polarCoord.symm p).1 ^ 2 + c ^ 2)) *
        (ENNReal.ofReal √((polarCoord.symm p).2 ^ 2 + (polarCoord.symm p).1 ^ 2 + c ^ 2) *
          K (√((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2), c))) :=
    measurable_fst.ennreal_ofReal.smul (hm.comp hcont.measurable)
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [htarget, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ hm'.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
  have hρ0 : (0 : ℝ) < ρ := hρ
  have hw : ∀ ψ : ℝ, ENNReal.ofReal ρ • (ENNReal.ofReal (|c| / ((polarCoord.symm (ρ, ψ)).1 ^ 2 +
      c ^ 2)) * (ENNReal.ofReal √((polarCoord.symm (ρ, ψ)).2 ^ 2 + (polarCoord.symm (ρ, ψ)).1 ^ 2 +
        c ^ 2) * K (√((polarCoord.symm (ρ, ψ)).1 ^ 2 + (polarCoord.symm (ρ, ψ)).2 ^ 2), c))) =
      ENNReal.ofReal (|c| * √(ρ ^ 2 + c ^ 2) * (1 / (ρ ^ 2 * Real.cos ψ ^ 2 + c ^ 2))) *
        (ENNReal.ofReal ρ * K (ρ, c)) := by
    intro ψ
    simp only [polarCoord_symm_apply, smul_eq_mul]
    have e1 : (ρ * Real.sin ψ) ^ 2 + (ρ * Real.cos ψ) ^ 2 + c ^ 2 = ρ ^ 2 + c ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq ψ]
    have e2 : √((ρ * Real.cos ψ) ^ 2 + (ρ * Real.sin ψ) ^ 2) = ρ := by
      rw [show (ρ * Real.cos ψ) ^ 2 + (ρ * Real.sin ψ) ^ 2 = ρ ^ 2 by
        nlinarith [Real.sin_sq_add_cos_sq ψ], Real.sqrt_sq hρ0.le]
    rw [e1, e2, show (ρ * Real.cos ψ) ^ 2 = ρ ^ 2 * Real.cos ψ ^ 2 by ring]
    have hd : 0 < ρ ^ 2 * Real.cos ψ ^ 2 + c ^ 2 := by positivity
    rw [show |c| * √(ρ ^ 2 + c ^ 2) * (1 / (ρ ^ 2 * Real.cos ψ ^ 2 + c ^ 2)) =
      |c| / (ρ ^ 2 * Real.cos ψ ^ 2 + c ^ 2) * √(ρ ^ 2 + c ^ 2) by ring,
      ENNReal.ofReal_mul (by positivity)]
    ring
  simp_rw [hw]
  have hgc : Continuous fun ψ : ℝ =>
      |c| * √(ρ ^ 2 + c ^ 2) * (1 / (ρ ^ 2 * Real.cos ψ ^ 2 + c ^ 2)) :=
    continuous_const.mul (continuous_const.div (continuous_const.mul
      (Real.continuous_cos.pow 2) |>.add continuous_const)
      fun ψ => (by positivity : (0 : ℝ) < ρ ^ 2 * Real.cos ψ ^ 2 + c ^ 2).ne')
  have hgm : Measurable fun ψ : ℝ =>
      ENNReal.ofReal (|c| * √(ρ ^ 2 + c ^ 2) * (1 / (ρ ^ 2 * Real.cos ψ ^ 2 + c ^ 2))) :=
    ENNReal.measurable_ofReal.comp hgc.measurable
  rw [lintegral_mul_const _ hgm]
  congr 1
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((hgc.integrableOn_Icc (a := -π) (b := π)).mono_set Ioo_subset_Icc_self)
    (Filter.Eventually.of_forall fun ψ => by positivity),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
    intervalIntegral.integral_const_mul,
    integral_inv_cos_sq (sq_nonneg ρ) hc2, Real.sqrt_sq_eq_abs,
    show ρ ^ 2 + c ^ 2 = c ^ 2 + ρ ^ 2 by ring]
  have h1 : 0 < |c| := abs_pos.2 hc
  have h2 : 0 < √(c ^ 2 + ρ ^ 2) := Real.sqrt_pos.2 (by positivity)
  congr 1
  field_simp


/-- **Funk–Crofton average for axially symmetric data.** The plane with unit normal at polar
angle `φ` is parametrized by `(t, s) ↦ (s cos φ, t, s sin φ)`; a function of the cylindrical
radius and height `K(ρ, c)`, weighted by `|x|` on the plane and averaged over `sin φ dφ`, gives
`2π` times its cylindrical volume integral. -/
theorem crofton_axial {K : ℝ × ℝ → ENNReal} (hK : Measurable K) :
    ∫⁻ φ in Ioo 0 π, ENNReal.ofReal (Real.sin φ) * ∫⁻ q : ℝ × ℝ,
      ENNReal.ofReal √(q.1 ^ 2 + q.2 ^ 2) *
        K (√((q.2 * Real.cos φ) ^ 2 + q.1 ^ 2), q.2 * Real.sin φ) =
    ENNReal.ofReal (2 * π) * ∫⁻ c, ∫⁻ ρ in Ioi 0, ENNReal.ofReal ρ * K (ρ, c) := by
  set V : ℝ × ℝ × ℝ → ENNReal := fun v => ENNReal.ofReal (|v.2.2| / (v.2.1 ^ 2 + v.2.2 ^ 2)) *
    (ENNReal.ofReal √(v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2) * K (√(v.2.1 ^ 2 + v.1 ^ 2), v.2.2))
    with hVdef
  have hV : Measurable V := by
    refine (ENNReal.measurable_ofReal.comp ?_).mul ((ENNReal.measurable_ofReal.comp ?_).mul
      (hK.comp ?_))
    · exact (measurable_snd.snd.abs).div ((measurable_snd.fst.pow_const 2).add
        (measurable_snd.snd.pow_const 2))
    · exact (by fun_prop : Continuous fun v : ℝ × ℝ × ℝ =>
        √(v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2)).measurable
    · exact (by fun_prop : Continuous fun v : ℝ × ℝ × ℝ =>
        (√(v.2.1 ^ 2 + v.1 ^ 2), v.2.2)).measurable
  -- the joint integrand in `(φ, t, s)`
  set X : ℝ × ℝ × ℝ → ENNReal := fun w => ENNReal.ofReal (Real.sin w.1) *
    (ENNReal.ofReal √(w.2.1 ^ 2 + w.2.2 ^ 2) *
      K (√((w.2.2 * Real.cos w.1) ^ 2 + w.2.1 ^ 2), w.2.2 * Real.sin w.1)) with hXdef
  have hX : Measurable X := by
    refine (ENNReal.measurable_ofReal.comp ?_).mul ((ENNReal.measurable_ofReal.comp ?_).mul
      (hK.comp ?_))
    · exact (by fun_prop : Continuous fun w : ℝ × ℝ × ℝ => Real.sin w.1).measurable
    · exact (by fun_prop : Continuous fun w : ℝ × ℝ × ℝ => √(w.2.1 ^ 2 + w.2.2 ^ 2)).measurable
    · exact (by fun_prop : Continuous fun w : ℝ × ℝ × ℝ =>
        (√((w.2.2 * Real.cos w.1) ^ 2 + w.2.1 ^ 2), w.2.2 * Real.sin w.1)).measurable
  have stepA : ∀ φ, ENNReal.ofReal (Real.sin φ) * ∫⁻ q : ℝ × ℝ,
      ENNReal.ofReal √(q.1 ^ 2 + q.2 ^ 2) *
        K (√((q.2 * Real.cos φ) ^ 2 + q.1 ^ 2), q.2 * Real.sin φ) =
      ∫⁻ t, ∫⁻ s, X (φ, t, s) := by
    intro φ
    have hY : Measurable fun q : ℝ × ℝ => ENNReal.ofReal √(q.1 ^ 2 + q.2 ^ 2) *
        K (√((q.2 * Real.cos φ) ^ 2 + q.1 ^ 2), q.2 * Real.sin φ) :=
      (ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun q : ℝ × ℝ =>
        √(q.1 ^ 2 + q.2 ^ 2)).measurable).mul (hK.comp (by fun_prop : Continuous fun q : ℝ × ℝ =>
          (√((q.2 * Real.cos φ) ^ 2 + q.1 ^ 2), q.2 * Real.sin φ)).measurable)
    rw [Measure.volume_eq_prod, lintegral_prod _ hY.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun t => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_congr stepA]
  have hXi : Measurable fun p : ℝ × ℝ => ∫⁻ s, X (p.1, p.2, s) :=
    (hX.comp ((measurable_fst.fst).prodMk ((measurable_fst.snd).prodMk
      measurable_snd))).lintegral_prod_right'
  rw [lintegral_lintegral_swap hXi.aemeasurable]
  -- signed polar coordinates in `(φ, s)` for each `t`
  have stepC : ∀ t, ∫⁻ φ in Ioo 0 π, ∫⁻ s, X (φ, t, s) = ∫⁻ q : ℝ × ℝ, V (t, q.1, q.2) := by
    intro t
    have hH : Measurable fun q : ℝ × ℝ => ENNReal.ofReal √(t ^ 2 + q.1 ^ 2 + q.2 ^ 2) *
        K (√(q.1 ^ 2 + t ^ 2), q.2) :=
      (ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun q : ℝ × ℝ =>
        √(t ^ 2 + q.1 ^ 2 + q.2 ^ 2)).measurable).mul
        (hK.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (√(q.1 ^ 2 + t ^ 2), q.2)).measurable)
    rw [← lintegral_signed_polar hH]
    refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ => lintegral_congr fun s => ?_
    have e : t ^ 2 + (s * Real.cos φ) ^ 2 + (s * Real.sin φ) ^ 2 = t ^ 2 + s ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq φ]
    simp only [hXdef, e]
  rw [lintegral_congr stepC]
  -- reorder `t, a, c` to `c, (a, t)`
  have e1 : ∀ t, ∫⁻ q : ℝ × ℝ, V (t, q.1, q.2) = ∫⁻ a, ∫⁻ c, V (t, a, c) := fun t => by
    have hm : Measurable fun q : ℝ × ℝ => V (t, q.1, q.2) :=
      hV.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
    rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  rw [lintegral_congr e1]
  have m1 : Measurable fun p : ℝ × ℝ => ∫⁻ c, V (p.1, p.2, c) :=
    (hV.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk
      measurable_snd))).lintegral_prod_right'
  rw [lintegral_lintegral_swap m1.aemeasurable]
  have e2 : ∀ a, ∫⁻ t, ∫⁻ c, V (t, a, c) = ∫⁻ c, ∫⁻ t, V (t, a, c) := fun a => by
    have hm : Measurable fun p : ℝ × ℝ => V (p.1, a, p.2) :=
      hV.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    exact lintegral_lintegral_swap hm.aemeasurable
  rw [lintegral_congr e2]
  have m3 : Measurable fun p : ℝ × ℝ => ∫⁻ t, V (t, p.1, p.2) :=
    (hV.comp (measurable_snd.prodMk (measurable_fst.fst.prodMk
      measurable_fst.snd))).lintegral_prod_right'
  rw [lintegral_lintegral_swap m3.aemeasurable]
  have e4 : ∀ c, ∫⁻ a, ∫⁻ t, V (t, a, c) = ∫⁻ p : ℝ × ℝ, V (p.2, p.1, c) := fun c => by
    have hm : Measurable fun p : ℝ × ℝ => V (p.2, p.1, c) :=
      hV.comp (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))
    rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  rw [lintegral_congr e4, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hae : ∀ᵐ c : ℝ, c ≠ 0 := by
    exact measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℝ))
  refine lintegral_congr_ae (hae.mono fun c hc => ?_)
  exact lintegral_fiber_weight hK hc


/-- Rotation about the third axis. -/
def rotZ (α : ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (v.1 * Real.cos α - v.2.1 * Real.sin α, v.1 * Real.sin α + v.2.1 * Real.cos α, v.2.2)

/-- The point `t u₁ + s u₂` of the central plane with normal at azimuth `α`, polar angle `φ`. -/
def planePt (α φ t s : ℝ) : ℝ × ℝ × ℝ := rotZ α (s * Real.cos φ, t, s * Real.sin φ)

/-- The axial average of `G`. -/
def axialAvg (G : ℝ × ℝ × ℝ → ENNReal) (p : ℝ × ℝ) : ENNReal :=
  ∫⁻ α in Ioc (-π) π, G (p.1 * Real.cos α, p.1 * Real.sin α, p.2)

theorem measurable_axialAvg {G : ℝ × ℝ × ℝ → ENNReal} (hG : Measurable G) :
    Measurable (axialAvg G) := by
  have h : Measurable (Function.uncurry fun (p : ℝ × ℝ) (α : ℝ) =>
      G (p.1 * Real.cos α, p.1 * Real.sin α, p.2)) :=
    hG.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ =>
      (q.1.1 * Real.cos q.2, q.1.1 * Real.sin q.2, q.1.2)).measurable
  exact h.lintegral_prod_right

theorem lintegral_rotZ {G : ℝ × ℝ × ℝ → ENNReal} (a b c : ℝ) :
    ∫⁻ α in Ioc (-π) π, G (rotZ α (a, b, c)) = axialAvg G (√(a ^ 2 + b ^ 2), c) := by
  set z : ℂ := ⟨a, b⟩
  have hρ : ‖z‖ = √(a ^ 2 + b ^ 2) := Complex.norm_eq_sqrt_sq_add_sq z
  have ha : ‖z‖ * Real.cos (Complex.arg z) = a := Complex.norm_mul_cos_arg z
  have hb : ‖z‖ * Real.sin (Complex.arg z) = b := Complex.norm_mul_sin_arg z
  set ψ := Complex.arg z
  set ρ := ‖z‖
  have hper : Function.Periodic (fun α => G (ρ * Real.cos α, ρ * Real.sin α, c)) (2 * π) :=
    fun α => by simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]
  rw [axialAvg, ← hρ, ← lintegral_Ioc_shift hper ψ]
  refine lintegral_congr fun α => ?_
  simp only [rotZ, Real.cos_add, Real.sin_add]
  rw [← ha, ← hb]
  congr 1
  ext <;> simp only <;> ring


theorem lintegral_axialAvg {G : ℝ × ℝ × ℝ → ENNReal} (hG : Measurable G) :
    ∫⁻ c, ∫⁻ ρ in Ioi 0, ENNReal.ofReal ρ * axialAvg G (ρ, c) = ∫⁻ v, G v := by
  rw [lintegral_cylindrical hG]
  have hm' : Measurable (Function.uncurry fun (c ρ : ℝ) =>
      ENNReal.ofReal ρ * axialAvg G (ρ, c)) :=
    measurable_snd.ennreal_ofReal.mul ((measurable_axialAvg hG).comp
      (measurable_snd.prodMk measurable_fst))
  rw [lintegral_lintegral_swap hm'.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ _ => ?_
  rw [lintegral_const_mul' (ENNReal.ofReal ρ) _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' (ENNReal.ofReal ρ) _ ENNReal.ofReal_ne_top]
  refine congrArg (ENNReal.ofReal ρ * ·) ?_
  simp only [axialAvg]
  have hG' : Measurable (Function.uncurry fun (c α : ℝ) =>
      G (ρ * Real.cos α, ρ * Real.sin α, c)) :=
    hG.comp (by fun_prop : Continuous fun q : ℝ × ℝ =>
      (ρ * Real.cos q.2, ρ * Real.sin q.2, q.1)).measurable
  rw [lintegral_lintegral_swap hG'.aemeasurable, setLIntegral_congr Ioo_ae_eq_Ioc]

/-- **Funk–Crofton formula for central planes.** Averaging the `|x|`-weighted integral of `G`
over the central plane with unit normal at azimuth `α` and polar angle `φ`, against
`sin φ dφ dα`, gives `2π ∫ G`. -/
theorem crofton_coord {G : ℝ × ℝ × ℝ → ENNReal} (hG : Measurable G) :
    ∫⁻ α in Ioc (-π) π, ∫⁻ φ in Ioo 0 π, ENNReal.ofReal (Real.sin φ) *
      ∫⁻ q : ℝ × ℝ, ENNReal.ofReal √(q.1 ^ 2 + q.2 ^ 2) * G (planePt α φ q.1 q.2) =
    ENNReal.ofReal (2 * π) * ∫⁻ v, G v := by
  rw [← lintegral_axialAvg hG, ← crofton_axial (measurable_axialAvg hG)]
  have hP : Continuous fun w : (ℝ × ℝ) × (ℝ × ℝ) => planePt w.1.1 w.1.2 w.2.1 w.2.2 := by
    simp only [planePt, rotZ]; fun_prop
  set J : (ℝ × ℝ) × (ℝ × ℝ) → ENNReal := fun w => ENNReal.ofReal (Real.sin w.1.2) *
    (ENNReal.ofReal √(w.2.1 ^ 2 + w.2.2 ^ 2) * G (planePt w.1.1 w.1.2 w.2.1 w.2.2)) with hJdef
  have hJ : Measurable J :=
    (ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      Real.sin w.1.2).measurable).mul ((ENNReal.measurable_ofReal.comp
        (by fun_prop : Continuous fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
          √(w.2.1 ^ 2 + w.2.2 ^ 2)).measurable).mul (hG.comp hP.measurable))
  have e1 : ∀ α φ, ENNReal.ofReal (Real.sin φ) *
      ∫⁻ q : ℝ × ℝ, ENNReal.ofReal √(q.1 ^ 2 + q.2 ^ 2) * G (planePt α φ q.1 q.2) =
      ∫⁻ q, J ((α, φ), q) := fun α φ => by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [e1]
  have hJ1 : Measurable (Function.uncurry fun (α φ : ℝ) => ∫⁻ q, J ((α, φ), q)) :=
    hJ.lintegral_prod_right'
  rw [lintegral_lintegral_swap hJ1.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
  have hJ2 : Measurable (Function.uncurry fun (α : ℝ) (q : ℝ × ℝ) => J ((α, φ), q)) :=
    hJ.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  rw [lintegral_lintegral_swap hJ2.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun q => ?_
  simp only [hJdef]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 2
  exact lintegral_rotZ _ _ _


/-! ### The plane integral of the volume density is the slice volume -/

/-- `n` extended continuously outside `[0, R]` by its end values. -/
def nExt (n : ℝ → ℝ) (R r : ℝ) : ℝ := n (max 0 (min r R))

theorem continuous_nExt {n : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hn : ContinuousOn n (Icc 0 R)) :
    Continuous (nExt n R) :=
  hn.comp_continuous (by fun_prop) fun r => ⟨le_max_left _ _, max_le hR (min_le_right _ _)⟩

theorem nExt_eq {n : ℝ → ℝ} {R r : ℝ} (hr : r ∈ Icc 0 R) : nExt n R r = n r := by
  simp [nExt, min_eq_left hr.2, max_eq_right hr.1]

/-- The conformal volume density `f(x) n(|x|)³` on the open ball, as an `ENNReal` function. -/
def volDensity (n : ℝ → ℝ) (R : ℝ) (f : V → ℝ) : V → ENNReal :=
  (Metric.ball (0 : V) R).indicator fun x => ENNReal.ofReal (f x * nExt n R ‖x‖ ^ 3)

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
theorem measurable_volDensity [MeasurableSpace V] [OpensMeasurableSpace V] {n : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hn : ContinuousOn n (Icc 0 R)) {f : V → ℝ} (hf : Continuous f) :
    Measurable (volDensity n R f) := by
  have hc := continuous_nExt hR hn
  exact (ENNReal.measurable_ofReal.comp
    (hf.mul ((hc.comp continuous_norm).pow 3)).measurable).indicator
    measurableSet_ball

omit [CompleteSpace V] in
theorem ofReal_circleInt {f : V → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) (u₁ u₂ : V)
    (r : ℝ) : ENNReal.ofReal (circleInt f u₁ u₂ r) =
      ∫⁻ θ in Ioc (-π) π, ENNReal.ofReal (f (r • planeDir u₁ u₂ θ)) := by
  have hc : Continuous fun θ => f (r • planeDir u₁ u₂ θ) :=
    hf.comp (continuous_const.smul (continuous_planeDir u₁ u₂))
  have hper : Function.Periodic (fun θ => ENNReal.ofReal (f (r • planeDir u₁ u₂ θ))) (2 * π) :=
    fun θ => by simp only [planeDir, Real.cos_add_two_pi, Real.sin_add_two_pi]
  rw [circleInt, intervalIntegral.integral_of_le two_pi_pos.le,
    ofReal_integral_eq_lintegral_ofReal ((hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall fun θ => hf0 _)]
  have := setLIntegral_Ioc_periodic hper 0 (-π)
  rw [zero_add, show -π + 2 * π = π by ring] at this
  exact this

omit [CompleteSpace V] in
/-- The `|x|`-weighted integral of the volume density over the plane of `(u₁, u₂)` is the slice
volume. -/
theorem lintegral_plane_volDensity [MeasurableSpace V] [BorelSpace V] {n : ℝ → ℝ}
    {R : ℝ} (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R)) (hnn : ∀ r ∈ Icc 0 R, 0 ≤ n r)
    {f : V → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) {u₁ u₂ : V} (hu₁ : ‖u₁‖ = 1)
    (hu₂ : ‖u₂‖ = 1) (hu₁₂ : inner ℝ u₁ u₂ = 0) :
    ∫⁻ q : ℝ × ℝ, ENNReal.ofReal √(q.1 ^ 2 + q.2 ^ 2) * volDensity n R f (q.1 • u₁ + q.2 • u₂) =
      ENNReal.ofReal (sliceVol n R f u₁ u₂) := by
  have hD := measurable_volDensity hR.le hn hf (V := V)
  have hcont : Continuous fun p : ℝ × ℝ => polarCoord.symm p := by
    simp only [polarCoord_symm_apply]; fun_prop
  have hm : Measurable fun q : ℝ × ℝ => ENNReal.ofReal √(q.1 ^ 2 + q.2 ^ 2) *
      volDensity n R f (q.1 • u₁ + q.2 • u₂) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun q : ℝ × ℝ =>
      √(q.1 ^ 2 + q.2 ^ 2)).measurable).mul (hD.comp (by fun_prop : Continuous fun q : ℝ × ℝ =>
        q.1 • u₁ + q.2 • u₂).measurable)
  rw [← lintegral_comp_polarCoord_symm]
  have hm' : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 •
      (ENNReal.ofReal √((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) *
        volDensity n R f ((polarCoord.symm p).1 • u₁ + (polarCoord.symm p).2 • u₂)) :=
    measurable_fst.ennreal_ofReal.smul (hm.comp hcont.measurable)
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [htarget, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm'.aemeasurable]
  -- the right side as a lower integral over `(0, R]`
  have hsl : ContinuousOn (fun r => circleInt f u₁ u₂ r * (n r ^ 3 * r ^ 2)) (Icc 0 R) :=
    ((continuous_circleInt hf u₁ u₂).continuousOn).mul ((hn.pow 3).mul (continuousOn_pow 2))
  rw [sliceVol, intervalIntegral.integral_of_le hR.le,
    ofReal_integral_eq_lintegral_ofReal ((hsl.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun r hr =>
        mul_nonneg (circleInt_nonneg hf0 u₁ u₂ r)
          (mul_nonneg (pow_nonneg (hnn r (Ioc_subset_Icc_self hr)) 3) (sq_nonneg r))))]
  set g : ℝ → ENNReal := fun r => ENNReal.ofReal (circleInt f u₁ u₂ r * (n r ^ 3 * r ^ 2))
    with hgdef
  have key : ∀ r ∈ Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (r, θ).1 •
      (ENNReal.ofReal √((polarCoord.symm (r, θ)).1 ^ 2 + (polarCoord.symm (r, θ)).2 ^ 2) *
        volDensity n R f ((polarCoord.symm (r, θ)).1 • u₁ + (polarCoord.symm (r, θ)).2 • u₂)) =
      (Iio R).indicator g r := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    have hpt : ∀ θ : ℝ, (polarCoord.symm (r, θ)).1 • u₁ + (polarCoord.symm (r, θ)).2 • u₂ =
        r • planeDir u₁ u₂ θ := fun θ => by
      simp only [polarCoord_symm_apply, planeDir, smul_add, smul_smul]
    have hnorm : ∀ θ : ℝ, ‖r • planeDir u₁ u₂ θ‖ = r := fun θ => by
      rw [norm_smul, (planeDir_orthonormal hu₁ hu₂ hu₁₂ θ).1, mul_one, Real.norm_of_nonneg hr0.le]
    have hsq : ∀ θ : ℝ, √((polarCoord.symm (r, θ)).1 ^ 2 + (polarCoord.symm (r, θ)).2 ^ 2) = r :=
      fun θ => by
        simp only [polarCoord_symm_apply]
        rw [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 by
          nlinarith [Real.sin_sq_add_cos_sq θ], Real.sqrt_sq hr0.le]
    simp_rw [hpt, hsq]
    by_cases hrR : r < R
    · rw [Set.indicator_of_mem hrR]
      have hv : ∀ θ : ℝ, volDensity n R f (r • planeDir u₁ u₂ θ) =
          ENNReal.ofReal (f (r • planeDir u₁ u₂ θ) * n r ^ 3) := fun θ => by
        rw [volDensity, Set.indicator_of_mem (by rw [mem_ball_zero_iff, hnorm]; exact hrR),
          hnorm, nExt_eq ⟨hr0.le, hrR.le⟩]
      simp_rw [hv]
      have e : ∀ θ : ℝ, ENNReal.ofReal r • (ENNReal.ofReal r *
          ENNReal.ofReal (f (r • planeDir u₁ u₂ θ) * n r ^ 3)) =
          ENNReal.ofReal (n r ^ 3 * r ^ 2) * ENNReal.ofReal (f (r • planeDir u₁ u₂ θ)) :=
        fun θ => by
          have hn3 : 0 ≤ n r ^ 3 := pow_nonneg (hnn r ⟨hr0.le, hrR.le⟩) 3
          rw [smul_eq_mul, ← ENNReal.ofReal_mul hr0.le, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      simp_rw [e]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_congr Ioo_ae_eq_Ioc,
        ← ofReal_circleInt hf hf0, hgdef, ← ENNReal.ofReal_mul
          (mul_nonneg (pow_nonneg (hnn r ⟨hr0.le, hrR.le⟩) 3) (sq_nonneg r)), mul_comm]
    · rw [Set.indicator_of_notMem hrR]
      have hv : ∀ θ : ℝ, volDensity n R f (r • planeDir u₁ u₂ θ) = 0 := fun θ => by
        rw [volDensity, Set.indicator_of_notMem (by rw [mem_ball_zero_iff, hnorm]; exact hrR)]
      simp_rw [hv, mul_zero, smul_zero, lintegral_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi key, setLIntegral_indicator measurableSet_Iio,
    Set.inter_comm, Set.Ioi_inter_Iio, setLIntegral_congr Ioo_ae_eq_Ioc]


/-! ### Euclidean three-space -/

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Coordinates on Euclidean three-space. -/
def e3 : E3 ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans ((MeasurableEquiv.piFinSuccAbove
    (fun _ => ℝ) 0).trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      MeasurableEquiv.finTwoArrow))

theorem e3_apply (x : E3) : e3 x = (x 0, x 1, x 2) := by
  simp [e3, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.finTwoArrow,
    MeasurableEquiv.prodCongr, MeasurableEquiv.piFinTwo, Fin.tail]

theorem measurePreserving_e3 : MeasurePreserving e3 :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    ((volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).trans
      ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)))

theorem e3_symm_apply (v : ℝ × ℝ × ℝ) :
    (e3.symm v) 0 = v.1 ∧ (e3.symm v) 1 = v.2.1 ∧ (e3.symm v) 2 = v.2.2 := by
  have h := e3_apply (e3.symm v)
  rw [MeasurableEquiv.apply_symm_apply] at h
  exact ⟨(congrArg Prod.fst h).symm, (congrArg (fun p => p.2.1) h).symm,
    (congrArg (fun p => p.2.2) h).symm⟩

/-- First unit vector of the central plane with normal at azimuth `α`. -/
def planeU₁ (α : ℝ) : E3 := e3.symm (-Real.sin α, Real.cos α, 0)

/-- Second unit vector of the central plane with normal at azimuth `α`, polar angle `φ`. -/
def planeU₂ (α φ : ℝ) : E3 :=
  e3.symm (Real.cos φ * Real.cos α, Real.cos φ * Real.sin α, Real.sin φ)

theorem e3_symm_planePt (α φ t s : ℝ) :
    e3.symm (planePt α φ t s) = t • planeU₁ α + s • planeU₂ α φ := by
  rw [MeasurableEquiv.symm_apply_eq, e3_apply]
  obtain ⟨a0, a1, a2⟩ := e3_symm_apply (-Real.sin α, Real.cos α, 0)
  obtain ⟨b0, b1, b2⟩ := e3_symm_apply
    (Real.cos φ * Real.cos α, Real.cos φ * Real.sin α, Real.sin φ)
  simp only [planeU₁, planeU₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a0, a1, a2, b0, b1, b2,
    planePt, rotZ]
  ext <;> simp only <;> ring

theorem norm_e3_symm (v : ℝ × ℝ × ℝ) : ‖e3.symm v‖ = √(v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2) := by
  obtain ⟨h0, h1, h2⟩ := e3_symm_apply v
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, h0, h1, h2]
  simp only [Real.norm_eq_abs, sq_abs]

theorem inner_e3_symm (v w : ℝ × ℝ × ℝ) :
    inner ℝ (e3.symm v) (e3.symm w) = v.1 * w.1 + v.2.1 * w.2.1 + v.2.2 * w.2.2 := by
  obtain ⟨h0, h1, h2⟩ := e3_symm_apply v
  obtain ⟨k0, k1, k2⟩ := e3_symm_apply w
  rw [PiLp.inner_apply, Fin.sum_univ_three, h0, h1, h2, k0, k1, k2]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem planeU_orthonormal (α φ : ℝ) :
    ‖planeU₁ α‖ = 1 ∧ ‖planeU₂ α φ‖ = 1 ∧ inner ℝ (planeU₁ α) (planeU₂ α φ) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [planeU₁, norm_e3_symm]
    simp only
    rw [show (-Real.sin α) ^ 2 + Real.cos α ^ 2 + 0 ^ 2 = 1 by
      nlinarith [Real.sin_sq_add_cos_sq α], Real.sqrt_one]
  · rw [planeU₂, norm_e3_symm]
    simp only
    rw [show (Real.cos φ * Real.cos α) ^ 2 + (Real.cos φ * Real.sin α) ^ 2 + Real.sin φ ^ 2 = 1 by
      nlinarith [Real.sin_sq_add_cos_sq α, Real.sin_sq_add_cos_sq φ], Real.sqrt_one]
  · rw [planeU₁, planeU₂, inner_e3_symm]
    simp only
    ring


/-- The Funk–Crofton formula for the volume density on Euclidean three-space. -/
theorem two_pi_mul_lintegral_volDensity {n : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hn : ContinuousOn n (Icc 0 R)) (hnn : ∀ r ∈ Icc 0 R, 0 ≤ n r) {f : E3 → ℝ}
    (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (2 * π) * ∫⁻ x, volDensity n R f x =
      ∫⁻ α in Ioc (-π) π, ∫⁻ φ in Ioo 0 π, ENNReal.ofReal (Real.sin φ) *
        ENNReal.ofReal (sliceVol n R f (planeU₁ α) (planeU₂ α φ)) := by
  have hD := measurable_volDensity hR.le hn hf (V := E3)
  rw [← (MeasurePreserving.symm e3 measurePreserving_e3).lintegral_comp_emb
      e3.symm.measurableEmbedding,
    ← crofton_coord (G := fun v => volDensity n R f (e3.symm v)) (hD.comp e3.symm.measurable)]
  refine setLIntegral_congr_fun measurableSet_Ioc fun α _ =>
    setLIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
  obtain ⟨h1, h2, h12⟩ := planeU_orthonormal α φ
  rw [← lintegral_plane_volDensity hR hn hnn hf hf0 h1 h2 h12]
  simp only [e3_symm_planePt]

/-- **The mean conformal factor is at least one**, in volume: `∫ n³ ≤ ∫ c n³` on the ball. -/
theorem lintegral_volDensity_one_le {n : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (h : IsSimpleHerglotzRadial n R) {c : E3 → ℝ} (hc : Continuous c) (hc0 : ∀ x, 0 ≤ c x)
    (hd : ∀ x ∈ Metric.sphere (0 : E3) R, ∀ y ∈ Metric.sphere (0 : E3) R,
      radialBdryDist n R x y ≤ confBdryDist n R c x y) :
    ∫⁻ x, volDensity n R (fun _ : E3 => 1) x ≤ ∫⁻ x, volDensity n R c x := by
  have hnn := index_nonneg_of_strictMono hR h.cont (h.strictMono hR)
  have h2 : ENNReal.ofReal (2 * π) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  rw [← ENNReal.mul_le_mul_iff_right h2 ENNReal.ofReal_ne_top,
    two_pi_mul_lintegral_volDensity hR h.cont hnn continuous_const (fun _ => zero_le_one),
    two_pi_mul_lintegral_volDensity hR h.cont hnn hc hc0]
  refine setLIntegral_mono' measurableSet_Ioc fun α _ =>
    setLIntegral_mono' measurableSet_Ioo fun φ _ => ?_
  obtain ⟨hu1, hu2, hu12⟩ := planeU_orthonormal α φ
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (conformal_sliceVol_ge hR h hc hc0 hd hu1 hu2 hu12)) _


/-! ### The volume inequality -/

/-- The Riemannian volume of the ball for the conformal metric `c² g₀`, where
`g₀ = n(|x|)² |dx|²`: `∫_{|x|<R} c(x)³ n(|x|)³ dx`. -/
def confVolume (n : ℝ → ℝ) (R : ℝ) (c : E3 → ℝ) : ℝ :=
  ∫ x in Metric.ball (0 : E3) R, c x ^ 3 * n ‖x‖ ^ 3

theorem continuousOn_index_norm {n : ℝ → ℝ} {R : ℝ} (hn : ContinuousOn n (Icc 0 R)) :
    ContinuousOn (fun x : E3 => n ‖x‖) (Metric.closedBall (0 : E3) R) :=
  hn.comp continuous_norm.continuousOn fun x hx =>
    ⟨norm_nonneg x, mem_closedBall_zero_iff.1 hx⟩

theorem integrableOn_ball {n : ℝ → ℝ} {R : ℝ} (hn : ContinuousOn n (Icc 0 R)) {f : E3 → ℝ}
    (hf : Continuous f) : IntegrableOn (fun x => f x * n ‖x‖ ^ 3) (Metric.ball (0 : E3) R) :=
  ((hf.continuousOn.mul ((continuousOn_index_norm hn).pow 3)).integrableOn_compact
    (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall

theorem ofReal_setIntegral_ball {n : ℝ → ℝ} {R : ℝ} (hn : ContinuousOn n (Icc 0 R))
    {f : E3 → ℝ} (hf : Continuous f)
    (hnn : ∀ r ∈ Icc 0 R, 0 ≤ n r) (hf0 : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x in Metric.ball (0 : E3) R, f x * n ‖x‖ ^ 3) =
      ∫⁻ x, volDensity n R f x := by
  have hb : ∀ x ∈ Metric.ball (0 : E3) R, ‖x‖ ∈ Icc 0 R := fun x hx =>
    ⟨norm_nonneg x, (mem_ball_zero_iff.1 hx).le⟩
  rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_ball hn hf)
    ((ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall fun x hx =>
      mul_nonneg (hf0 x) (pow_nonneg (hnn _ (hb x hx)) 3))),
    volDensity, lintegral_indicator measurableSet_ball]
  refine setLIntegral_congr_fun measurableSet_ball fun x hx => ?_
  rw [nExt_eq (hb x hx)]

theorem setIntegral_ball_nonneg {n : ℝ → ℝ} {R : ℝ} (hnn : ∀ r ∈ Icc 0 R, 0 ≤ n r)
    {f : E3 → ℝ} (hf0 : ∀ x, 0 ≤ f x) :
    0 ≤ ∫ x in Metric.ball (0 : E3) R, f x * n ‖x‖ ^ 3 :=
  setIntegral_nonneg measurableSet_ball fun x hx =>
    mul_nonneg (hf0 x) (pow_nonneg (hnn _ ⟨norm_nonneg x, (mem_ball_zero_iff.1 hx).le⟩) 3)

/-- **Volume form of the boundary-distance comparison.** If the boundary distance of `c² g₀`
dominates that of `g₀`, the mean of `c` against `n³` on the ball is at least one. -/
theorem conformal_mean_volume_ge {n : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (h : IsSimpleHerglotzRadial n R) {c : E3 → ℝ} (hc : Continuous c) (hc0 : ∀ x, 0 ≤ c x)
    (hd : ∀ x ∈ Metric.sphere (0 : E3) R, ∀ y ∈ Metric.sphere (0 : E3) R,
      radialBdryDist n R x y ≤ confBdryDist n R c x y) :
    ∫ x in Metric.ball (0 : E3) R, n ‖x‖ ^ 3 ≤
      ∫ x in Metric.ball (0 : E3) R, c x * n ‖x‖ ^ 3 := by
  have hnn := index_nonneg_of_strictMono hR h.cont (h.strictMono hR)
  have hle := lintegral_volDensity_one_le hR h hc hc0 hd
  rw [← ofReal_setIntegral_ball h.cont continuous_const hnn (fun _ => zero_le_one),
    ← ofReal_setIntegral_ball h.cont hc hnn hc0,
    ENNReal.ofReal_le_ofReal_iff (setIntegral_ball_nonneg hnn hc0)] at hle
  simpa only [one_mul] using hle

theorem integral_volume_identity {n : ℝ → ℝ} {R : ℝ} (hn : ContinuousOn n (Icc 0 R))
    {c : E3 → ℝ} (hc : Continuous c) :
    ∫ x in Metric.ball (0 : E3) R, (c x - 1) ^ 2 * (c x + 2) * n ‖x‖ ^ 3 =
      confVolume n R c - 3 * (∫ x in Metric.ball (0 : E3) R, c x * n ‖x‖ ^ 3) +
        2 * ∫ x in Metric.ball (0 : E3) R, n ‖x‖ ^ 3 := by
  have i3 := integrableOn_ball hn (f := fun x => c x ^ 3) (hc.pow 3)
  have i1 := integrableOn_ball hn hc
  have i0 := integrableOn_ball hn (continuous_const : Continuous fun _ : E3 => (1 : ℝ))
  simp only [one_mul] at i0
  have e : ∫ x in Metric.ball (0 : E3) R, (c x - 1) ^ 2 * (c x + 2) * n ‖x‖ ^ 3 =
      ∫ x in Metric.ball (0 : E3) R, (c x ^ 3 * n ‖x‖ ^ 3 - 3 * (c x * n ‖x‖ ^ 3) +
        2 * n ‖x‖ ^ 3) :=
    setIntegral_congr_fun measurableSet_ball fun x _ => by ring
  have j1 : IntegrableOn (fun x => 3 * (c x * n ‖x‖ ^ 3)) (Metric.ball (0 : E3) R) :=
    i1.const_mul 3
  have j2 : IntegrableOn (fun x => 2 * n ‖x‖ ^ 3) (Metric.ball (0 : E3) R) := i0.const_mul 2
  have j3 : IntegrableOn (fun x => c x ^ 3 * n ‖x‖ ^ 3 - 3 * (c x * n ‖x‖ ^ 3))
      (Metric.ball (0 : E3) R) := i3.sub j1
  rw [e, integral_add j3 j2, integral_sub i3 j1, integral_const_mul, integral_const_mul,
    confVolume]

/-- **Conformal volume inequality** (radial background, dimension three). If the boundary
distance of `c² g₀` dominates that of `g₀ = n(|x|)² |dx|²` on the sphere of radius `R`, then the
volume of the ball for `c² g₀` is at least its volume for `g₀`. -/
theorem conformal_volume_ge {n : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (h : IsSimpleHerglotzRadial n R) {c : E3 → ℝ} (hc : Continuous c) (hc0 : ∀ x, 0 ≤ c x)
    (hd : ∀ x ∈ Metric.sphere (0 : E3) R, ∀ y ∈ Metric.sphere (0 : E3) R,
      radialBdryDist n R x y ≤ confBdryDist n R c x y) :
    confVolume n R (fun _ => 1) ≤ confVolume n R c := by
  have hnn := index_nonneg_of_strictMono hR h.cont (h.strictMono hR)
  have hmean := conformal_mean_volume_ge hR h hc hc0 hd
  have hg0 : 0 ≤ ∫ x in Metric.ball (0 : E3) R, (c x - 1) ^ 2 * (c x + 2) * n ‖x‖ ^ 3 :=
    setIntegral_ball_nonneg hnn (f := fun x => (c x - 1) ^ 2 * (c x + 2))
      fun x => mul_nonneg (sq_nonneg _) (by linarith [hc0 x])
  rw [integral_volume_identity h.cont hc] at hg0
  have h1 : confVolume n R (fun _ => 1) = ∫ x in Metric.ball (0 : E3) R, n ‖x‖ ^ 3 := by
    simp only [confVolume, one_pow, one_mul]
  rw [h1]
  linarith

/-- **Equality case.** If moreover the volume of `c² g₀` is not larger than that of `g₀`, then
`c ≡ 1` on the closed ball. The equal-volume hypothesis is essential: the inequality alone does not
force `c ≡ 1`. -/
theorem conformal_eq_one_of_volume_le {n : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (h : IsSimpleHerglotzRadial n R) {c : E3 → ℝ} (hc : Continuous c) (hc0 : ∀ x, 0 ≤ c x)
    (hd : ∀ x ∈ Metric.sphere (0 : E3) R, ∀ y ∈ Metric.sphere (0 : E3) R,
      radialBdryDist n R x y ≤ confBdryDist n R c x y)
    (hvol : confVolume n R c ≤ confVolume n R (fun _ => 1)) :
    ∀ x ∈ Metric.closedBall (0 : E3) R, c x = 1 := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos⟩ := h.exists_rho_deriv
  have hnn := index_nonneg_of_strictMono hR h.cont (h.strictMono hR)
  have hmean := conformal_mean_volume_ge hR h hc hc0 hd
  set g : E3 → ℝ := fun x => (c x - 1) ^ 2 * (c x + 2) * n ‖x‖ ^ 3 with hgdef
  have hgi : IntegrableOn g (Metric.ball (0 : E3) R) :=
    integrableOn_ball h.cont (f := fun x => (c x - 1) ^ 2 * (c x + 2)) (by fun_prop)
  have hg0 : ∀ x ∈ Metric.ball (0 : E3) R, 0 ≤ g x := fun x hx =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hc0 x]))
      (pow_nonneg (hnn _ ⟨norm_nonneg x, (mem_ball_zero_iff.1 hx).le⟩) 3)
  have hint : ∫ x in Metric.ball (0 : E3) R, g x = 0 := by
    have hid := integral_volume_identity h.cont hc (R := R)
    have h1 : confVolume n R (fun _ => 1) = ∫ x in Metric.ball (0 : E3) R, n ‖x‖ ^ 3 := by
      simp only [confVolume, one_pow, one_mul]
    have hnon : 0 ≤ ∫ x in Metric.ball (0 : E3) R, g x :=
      setIntegral_nonneg measurableSet_ball hg0
    rw [h1] at hvol
    simp only [hgdef] at hnon ⊢
    linarith
  have hae : g =ᵐ[volume.restrict (Metric.ball (0 : E3) R)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae ((ae_restrict_iff' measurableSet_ball).2
      (Filter.Eventually.of_forall hg0)) hgi).1 hint
  have hgc : ContinuousOn g (Metric.ball (0 : E3) R) :=
    ((by fun_prop : Continuous fun x => (c x - 1) ^ 2 * (c x + 2)).continuousOn.mul
      ((continuousOn_index_norm h.cont).pow 3)).mono Metric.ball_subset_closedBall
  have hzero := Measure.eqOn_open_of_ae_eq hae Metric.isOpen_ball hgc continuousOn_const
  -- `c = 1` away from the centre
  have hS : ∀ x ∈ Metric.ball (0 : E3) R ∩ {0}ᶜ, c x = 1 := by
    rintro x ⟨hx, hx0⟩
    have hr : ‖x‖ ∈ Ioc 0 R := ⟨norm_pos_iff.2 hx0, (mem_ball_zero_iff.1 hx).le⟩
    have hnpos := index_pos_of_mem hR hρd hρ'c hρ'pos hr
    have := hzero hx
    simp only [hgdef, Pi.zero_apply] at this
    have h3 : 0 < n ‖x‖ ^ 3 := pow_pos hnpos 3
    have h2 : 0 < c x + 2 := by linarith [hc0 x]
    have : (c x - 1) ^ 2 = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact h
        · exact absurd h h2.ne'
      · exact absurd h h3.ne'
    nlinarith [sq_nonneg (c x - 1)]
  have hsub : Metric.closedBall (0 : E3) R ⊆ closure (Metric.ball (0 : E3) R ∩ {0}ᶜ) := by
    rw [← closure_ball (0 : E3) hR.ne']
    exact closure_minimal ((dense_compl_singleton (0 : E3)).open_subset_closure_inter
      Metric.isOpen_ball) isClosed_closure
  exact Set.EqOn.of_subset_closure hS hc.continuousOn continuousOn_const
    (Set.inter_subset_left.trans Metric.ball_subset_closedBall) hsub


/-- **Interface with the Riemannian volume `∫_{closedBall} (√λ)³`** of the conformal metric
`λ |dx|²` with `λ = c² n²`: the conformal volume equals that integral (the sphere is null). -/
theorem confVolume_eq_integral_sqrt {n : ℝ → ℝ} {R : ℝ} (hnn : ∀ r ∈ Icc 0 R, 0 ≤ n r)
    {c : E3 → ℝ} (hc0 : ∀ x, 0 ≤ c x) :
    confVolume n R c = ∫ x in Metric.closedBall (0 : E3) R, (√(c x ^ 2 * n ‖x‖ ^ 2)) ^ 3 := by
  have hae : Metric.ball (0 : E3) R =ᵐ[volume] Metric.closedBall (0 : E3) R := by
    refine ae_eq_set.2 ⟨by simp [Set.sdiff_eq_empty.2 Metric.ball_subset_closedBall], ?_⟩
    rw [Metric.closedBall_sdiff_ball]
    exact Measure.addHaar_sphere volume 0 R
  rw [confVolume, ← setIntegral_congr_set hae]
  refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
  have hn0 := hnn _ ⟨norm_nonneg x, (mem_ball_zero_iff.1 hx).le⟩
  rw [show c x ^ 2 * n ‖x‖ ^ 2 = (c x * n ‖x‖) ^ 2 by ring,
    Real.sqrt_sq (mul_nonneg (hc0 x) hn0)]
  ring

end MathlibExt.Analysis.Scattering.CurvedHerglotzConformalVolume3D
