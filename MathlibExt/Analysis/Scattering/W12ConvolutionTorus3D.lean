/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12ConvolutionBound3D

/-!
# RC1 rung 2: torus coordinates around the zero circle (Steps 2-3 of the (3.10) paper proof)

Coordinates `y = (t, w) ∈ ℝ × ℂ`; the zero circle is `S = {t = 0, ‖w‖ = 1}` and
`tδ y = √(t² + (‖w‖ - 1)²) = dist(y, S)`.

* `lintegral_cyl`: cylindrical coordinates,
  `∫⁻ y, f y = ∫⁻ σ ∈ (-π, π), ∫⁻ ρ > 0, ∫⁻ t, ρ f(t, ρ e^{iσ})`.
* `lintegral_radial_plane`: `∫⁻ q : ℝ², g(√(q₁² + q₂²)) = 2π ∫⁻ r > 0, r g(r)`.
* `torus_lintegral_le`: the key estimate (the Jacobian `r` cancels `1/tδ`):
  `∫⁻_{tδ < 1/2} (tδ · max(tδ, m(arg w)))⁻¹ ≤ 3π ∫⁻ σ ∈ (-π,π), ∫⁻ r ∈ (0,1/2), (max(r, m σ))⁻¹`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12ConvolutionBound3D

open MeasureTheory Real Set
open scoped ENNReal

/-- Distance to the zero circle `{t = 0, ‖w‖ = 1}` in `ℝ × ℂ`. -/
def tδ (y : ℝ × ℂ) : ℝ := √(y.1 ^ 2 + (‖y.2‖ - 1) ^ 2)

theorem measurable_tδ : Measurable tδ := by
  unfold tδ; fun_prop

/-- The point `ρ e^{iσ}`. -/
def cyl (ρ σ : ℝ) : ℂ := (ρ : ℂ) * (Real.cos σ + Real.sin σ * Complex.I)

theorem continuous_cyl : Continuous fun p : ℝ × ℝ => cyl p.1 p.2 := by
  unfold cyl; fun_prop

/-- Cylindrical coordinates on `ℝ × ℂ`. -/
theorem lintegral_cyl (f : ℝ × ℂ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y, f y = ∫⁻ σ in Ioo (-π) π, ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ t,
      ENNReal.ofReal ρ * f (t, cyl ρ σ) := by
  rw [Measure.volume_eq_prod, lintegral_prod _ hf.aemeasurable]
  have h1 : ∀ t : ℝ, ∫⁻ w, f (t, w) = ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      ENNReal.ofReal p.1 * f (t, cyl p.1 p.2) := by
    intro t
    rw [← Complex.lintegral_comp_polarCoord_symm]
    simp [cyl]
  simp_rw [h1]
  have hm : Measurable fun q : ℝ × (ℝ × ℝ) =>
      ENNReal.ofReal q.2.1 * f (q.1, cyl q.2.1 q.2.2) := by
    refine (ENNReal.measurable_ofReal.comp (measurable_fst.comp measurable_snd)).mul
      (hf.comp (measurable_fst.prodMk ?_))
    exact continuous_cyl.measurable.comp measurable_snd
  rw [lintegral_lintegral_swap hm.aemeasurable, Measure.volume_eq_prod (α := ℝ) (β := ℝ),
    ← Measure.prod_restrict, lintegral_prod_symm]
  have hm2 : Measurable fun p : ℝ × ℝ => ∫⁻ t, ENNReal.ofReal p.1 * f (t, cyl p.1 p.2) :=
    (hm.comp (measurable_snd.prodMk measurable_fst)).lintegral_prod_right'
  exact hm2.aemeasurable

theorem norm_cyl {ρ : ℝ} (hρ : 0 < ρ) (σ : ℝ) : ‖cyl ρ σ‖ = ρ := by
  have := Complex.norm_polarCoord_symm (ρ, σ)
  simp only [Complex.polarCoord_symm_apply] at this
  rw [cyl, this, abs_of_pos hρ]

theorem arg_cyl {ρ : ℝ} (hρ : 0 < ρ) {σ : ℝ} (hσ : σ ∈ Ioo (-π) π) :
    Complex.arg (cyl ρ σ) = σ := by
  have := Complex.arg_mul_cos_add_sin_mul_I hρ ⟨hσ.1, hσ.2.le⟩
  simpa [cyl, Complex.ofReal_cos, Complex.ofReal_sin] using this

/-- Radial functions on the plane: `∫⁻ q, g(√(q₁² + q₂²)) = 2π ∫⁻ r > 0, r g(r)`. -/
theorem lintegral_radial_plane (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ q : ℝ × ℝ, g √(q.1 ^ 2 + q.2 ^ 2)
      = ENNReal.ofReal (2 * π) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g r := by
  rw [← lintegral_comp_polarCoord_symm]
  have hc : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • g √((polarCoord.symm p).1 ^ 2 +
      (polarCoord.symm p).2 ^ 2) = ENNReal.ofReal p.1 * g p.1 := by
    rintro ⟨r, φ⟩ ⟨hr, -⟩
    simp only [polarCoord_symm_apply, smul_eq_mul]
    congr 2
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq (le_of_lt hr)]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hc, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod (f := fun x : ℝ × ℝ => ENNReal.ofReal x.1 * g x.1)
      ((ENNReal.measurable_ofReal.comp measurable_fst).mul (hg.comp measurable_fst)).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioo, sub_neg_eq_add]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, show π + π = 2 * π by ring, mul_comm]

/-- The radial profile after both polar coordinates: `h_c(s) = 1_{s < 1/2} (s · max(s, c))⁻¹`. -/
def hprof (c : ℝ) (s : ℝ) : ℝ≥0∞ :=
  (Iio (1 / 2 : ℝ)).indicator (fun s => (ENNReal.ofReal (s * max s c))⁻¹) s

theorem measurable_hprof (c : ℝ) : Measurable (hprof c) := by
  unfold hprof
  refine Measurable.indicator ?_ measurableSet_Iio
  exact (ENNReal.measurable_ofReal.comp (by fun_prop)).inv

theorem tδ_cyl {ρ : ℝ} (hρ : 0 < ρ) (σ t : ℝ) : tδ (t, cyl ρ σ) = √(t ^ 2 + (ρ - 1) ^ 2) := by
  simp [tδ, norm_cyl hρ]

/-- Radial integral of the profile: `∫_{r>0} r h_c(r) = ∫_0^{1/2} (max(r, c))⁻¹`. -/
theorem lintegral_Ioi_mul_hprof (c : ℝ) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * hprof c r
      = ∫⁻ r in Ioo (0 : ℝ) (1 / 2), (ENNReal.ofReal (max r c))⁻¹ := by
  have : ∀ r, ENNReal.ofReal r * hprof c r = (Iio (1 / 2 : ℝ)).indicator
      (fun r => ENNReal.ofReal r * (ENNReal.ofReal (r * max r c))⁻¹) r := by
    intro r; unfold hprof
    simp only [Set.indicator]; split_ifs <;> simp
  simp_rw [this]
  rw [setLIntegral_indicator measurableSet_Iio, Set.inter_comm, Ioi_inter_Iio]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro r hr
  have hr0 : 0 < r := hr.1
  have hM : 0 < max r c := lt_of_lt_of_le hr0 (le_max_left _ _)
  dsimp only
  rw [ENNReal.ofReal_mul hr0.le, ENNReal.mul_inv (Or.inl (by simp [hr0])) (Or.inl ENNReal.ofReal_ne_top),
    ← mul_assoc, ENNReal.mul_inv_cancel (by simp [hr0]) ENNReal.ofReal_ne_top, one_mul]

/-- One normal disc: `∫_{ρ>0} ∫_t ρ h_c(√(t² + (ρ-1)²)) ≤ 3π ∫_0^{1/2} (max(r, c))⁻¹`. -/
theorem normal_disc_le (c : ℝ) :
    ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ t, ENNReal.ofReal ρ * hprof c √(t ^ 2 + (ρ - 1) ^ 2)
      ≤ ENNReal.ofReal (3 * π) * ∫⁻ r in Ioo (0 : ℝ) (1 / 2), (ENNReal.ofReal (max r c))⁻¹ := by
  have hmh := measurable_hprof c
  calc ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ t, ENNReal.ofReal ρ * hprof c √(t ^ 2 + (ρ - 1) ^ 2)
      ≤ ∫⁻ ρ, ∫⁻ t, ENNReal.ofReal ρ * hprof c √(t ^ 2 + (ρ - 1) ^ 2) :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ u, ∫⁻ t, ENNReal.ofReal (u + 1) * hprof c √(t ^ 2 + u ^ 2) := by
        rw [← lintegral_add_right_eq_self _ (1 : ℝ)]
        simp
    _ ≤ ∫⁻ u, ∫⁻ t, ENNReal.ofReal (3 / 2) * hprof c √(u ^ 2 + t ^ 2) := by
        apply lintegral_mono; intro u; apply lintegral_mono; intro t
        dsimp only
        rw [add_comm (t ^ 2)]
        by_cases h : √(u ^ 2 + t ^ 2) < 1 / 2
        · gcongr
          have hu : |u| ≤ √(u ^ 2 + t ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
          linarith [le_abs_self u]
        · have h' : ¬ √(u ^ 2 + t ^ 2) < 2⁻¹ := by simpa using h
          simp [hprof, Set.indicator, h']
    _ = ENNReal.ofReal (3 / 2) * ∫⁻ q : ℝ × ℝ, hprof c √(q.1 ^ 2 + q.2 ^ 2) := by
        rw [Measure.volume_eq_prod, lintegral_prod (f := fun q : ℝ × ℝ => hprof c √(q.1 ^ 2 + q.2 ^ 2))
          (hmh.comp (by fun_prop)).aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1; funext u
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (3 * π) * ∫⁻ r in Ioo (0 : ℝ) (1 / 2), (ENNReal.ofReal (max r c))⁻¹ := by
        rw [lintegral_radial_plane _ hmh, lintegral_Ioi_mul_hprof, ← mul_assoc,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 2; ring

/-- The key torus estimate: in torus coordinates the Jacobian `r` cancels `1/tδ`. -/
theorem torus_lintegral_le (m : ℝ → ℝ) (hm : Measurable m) :
    ∫⁻ y, {y : ℝ × ℂ | tδ y < 1 / 2}.indicator
        (fun y => (ENNReal.ofReal (tδ y * max (tδ y) (m (Complex.arg y.2))))⁻¹) y
      ≤ ENNReal.ofReal (3 * π) * ∫⁻ σ in Ioo (-π) π, ∫⁻ r in Ioo (0 : ℝ) (1 / 2),
          (ENNReal.ofReal (max r (m σ)))⁻¹ := by
  have hmeas : Measurable fun y : ℝ × ℂ => {y : ℝ × ℂ | tδ y < 1 / 2}.indicator
      (fun y => (ENNReal.ofReal (tδ y * max (tδ y) (m (Complex.arg y.2))))⁻¹) y := by
    refine Measurable.indicator ?_ (measurableSet_lt measurable_tδ measurable_const)
    refine (ENNReal.measurable_ofReal.comp ?_).inv
    exact measurable_tδ.mul (measurable_tδ.max (hm.comp (Complex.measurable_arg.comp measurable_snd)))
  rw [lintegral_cyl _ hmeas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
  refine le_trans (le_of_eq ?_) (normal_disc_le (m σ))
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro ρ hρ
  dsimp only
  refine lintegral_congr fun t => ?_
  congr 1
  simp only [hprof, mem_ofPred_eq, tδ_cyl hρ, arg_cyl hρ hσ, indicator, mem_Iio]

/-! ## The projection trick (Step 3) -/

/-- Euclidean distance on `ℝ × ℂ ≅ ℝ³`. -/
def dist3 (a b : ℝ × ℂ) : ℝ := √((a.1 - b.1) ^ 2 + ‖a.2 - b.2‖ ^ 2)

theorem tδ_eq_norm (y : ℝ × ℂ) : tδ y = ‖((y.1 : ℂ) + ((‖y.2‖ - 1 : ℝ) : ℂ) * Complex.I)‖ := by
  rw [tδ, Complex.norm_add_mul_I]

/-- `tδ` is 1-Lipschitz for the Euclidean distance. -/
theorem tδ_le_add (a b : ℝ × ℂ) : tδ a ≤ tδ b + dist3 a b := by
  rw [tδ_eq_norm a, tδ_eq_norm b]
  refine (norm_le_norm_add_norm_sub' _ ((b.1 : ℂ) + ((‖b.2‖ - 1 : ℝ) : ℂ) * Complex.I)).trans ?_
  gcongr
  rw [Complex.norm_def, Complex.normSq_apply, dist3]
  apply Real.sqrt_le_sqrt
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.add_im, Complex.mul_im]
  have h := abs_norm_sub_norm_le a.2 b.2
  have h2 : (‖a.2‖ - ‖b.2‖) ^ 2 ≤ ‖a.2 - b.2‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith [h2]

theorem dist3_comm (a b : ℝ × ℂ) : dist3 a b = dist3 b a := by
  rw [dist3, dist3, ← neg_sub a.2, norm_neg]; congr 1; ring

theorem dist3_sub_right (a b z : ℝ × ℂ) : dist3 (a - z) (b - z) = dist3 a b := by
  simp [dist3]

theorem norm_cyl_any (x σ : ℝ) : ‖cyl x σ‖ = |x| := by
  have := Complex.norm_polarCoord_symm (x, σ)
  unfold cyl
  simpa only [Complex.polarCoord_symm_apply] using this

theorem cyl_sub (a b σ : ℝ) : cyl a σ - cyl b σ = cyl (a - b) σ := by
  simp only [cyl]; push_cast; ring

/-- The nearest circle point `γ(σ) = (0, e^{iσ})`. -/
def γc (σ : ℝ) : ℝ × ℂ := (0, cyl 1 σ)

/-- `β_ζ(σ) = dist(γ(σ), S + ζ)`. -/
def βc (ζ : ℝ × ℂ) (σ : ℝ) : ℝ := tδ (γc σ - ζ)

theorem continuous_βc (ζ : ℝ × ℂ) : Continuous (βc ζ) := by
  unfold βc γc tδ cyl; fun_prop

theorem dist3_γc (y : ℝ × ℂ) : dist3 y (γc (Complex.arg y.2)) = tδ y := by
  have hy2 : y.2 = cyl ‖y.2‖ (Complex.arg y.2) := by
    rw [cyl]; exact_mod_cast (Complex.norm_mul_cos_add_sin_mul_I y.2).symm
  have hsub : y.2 - cyl 1 (Complex.arg y.2) = cyl (‖y.2‖ - 1) (Complex.arg y.2) := by
    rw [← cyl_sub, ← hy2]
  rw [dist3, tδ, γc]
  simp only [sub_zero]
  rw [hsub, norm_cyl_any, sq_abs]

/-- Projection trick: `dist(y, S + ζ) ≥ β_ζ(arg w) - dist(y, S)`. -/
theorem βc_le (ζ y : ℝ × ℂ) :
    βc ζ (Complex.arg y.2) ≤ tδ (y - ζ) + tδ y := by
  have := tδ_le_add (γc (Complex.arg y.2) - ζ) (y - ζ)
  rw [dist3_sub_right, dist3_comm, dist3_γc y] at this
  exact this

/-- The torus integrand for the circle `S` and shift `ζ`. -/
def torusInt (ζ y : ℝ × ℂ) : ℝ≥0∞ :=
  {y : ℝ × ℂ | tδ y < 1 / 2}.indicator
    (fun y => (ENNReal.ofReal (tδ y * max (tδ y) (βc ζ (Complex.arg y.2) / 2)))⁻¹) y

/-- Pointwise splitting (Step 7): `(δ δ_ζ)⁻¹ ≤ T_ζ(y) + T_{-ζ}(y - ζ) + 4`. -/
theorem inv_mul_tδ_le (ζ y : ℝ × ℂ) :
    (ENNReal.ofReal (tδ y * tδ (y - ζ)))⁻¹ ≤ torusInt ζ y + torusInt (-ζ) (y - ζ) + 4 := by
  have key : ∀ (z w : ℝ × ℂ), tδ w ≤ tδ (w - z) →
      (ENNReal.ofReal (tδ w * tδ (w - z)))⁻¹ ≤ torusInt z w + 4 := by
    intro z w hab
    by_cases ha : tδ w < 1 / 2
    · have hb : βc z (Complex.arg w.2) / 2 ≤ tδ (w - z) := by
        have := βc_le z w; linarith
      have hle : tδ w * max (tδ w) (βc z (Complex.arg w.2) / 2) ≤ tδ w * tδ (w - z) :=
        mul_le_mul_of_nonneg_left (max_le hab hb) (Real.sqrt_nonneg _)
      refine le_trans ?_ le_self_add
      rw [torusInt, Set.indicator_of_mem (show w ∈ {y : ℝ × ℂ | tδ y < 1 / 2} from ha)]
      exact ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal hle)
    · replace ha := not_lt.mp ha
      refine le_trans ?_ le_add_self
      have h4 : (1 / 4 : ℝ) ≤ tδ w * tδ (w - z) := by nlinarith
      calc (ENNReal.ofReal (tδ w * tδ (w - z)))⁻¹ ≤ (ENNReal.ofReal (1 / 4))⁻¹ :=
            ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal h4)
        _ = 4 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rcases le_or_gt (tδ y) (tδ (y - ζ)) with h | h
  · calc _ ≤ torusInt ζ y + 4 := key ζ y h
      _ ≤ _ := by gcongr; exact le_self_add
  · have h' : tδ (y - ζ) ≤ tδ (y - ζ - -ζ) := by simpa using h.le
    have := key (-ζ) (y - ζ) h'
    rw [show y - ζ - -ζ = y by abel, mul_comm] at this
    calc _ ≤ torusInt (-ζ) (y - ζ) + 4 := this
      _ ≤ _ := by gcongr; exact le_add_self

theorem measurable_torusInt (ζ : ℝ × ℂ) : Measurable (torusInt ζ) := by
  unfold torusInt
  refine Measurable.indicator ?_ (measurableSet_lt measurable_tδ measurable_const)
  refine (ENNReal.measurable_ofReal.comp ?_).inv
  exact measurable_tδ.mul (measurable_tδ.max
    (((continuous_βc ζ).measurable.comp (Complex.measurable_arg.comp measurable_snd)).div_const 2))

/-- The circle factor `K_ζ = ∫_σ ∫_0^{1/2} (max(r, β_ζ(σ)/2))⁻¹ dr dσ`. -/
def circK (ζ : ℝ × ℂ) : ℝ≥0∞ :=
  ∫⁻ σ in Ioo (-π) π, ∫⁻ r in Ioo (0 : ℝ) (1 / 2), (ENNReal.ofReal (max r (βc ζ σ / 2)))⁻¹

theorem lintegral_torusInt_le (ζ : ℝ × ℂ) :
    ∫⁻ y, torusInt ζ y ≤ ENNReal.ofReal (3 * π) * circK ζ :=
  torus_lintegral_le (fun σ => βc ζ σ / 2) ((continuous_βc ζ).measurable.div_const 2)

/-- Step 7 in `ℝ × ℂ`: `∫_B (δ δ_ζ)⁻¹ ≤ 4|B| + 3π (K_ζ + K_{-ζ})` for every set `B`. -/
theorem setLIntegral_inv_tδ_mul_le (ζ : ℝ × ℂ) (B : Set (ℝ × ℂ)) :
    ∫⁻ y in B, (ENNReal.ofReal (tδ y * tδ (y - ζ)))⁻¹
      ≤ 4 * volume B + ENNReal.ofReal (3 * π) * (circK ζ + circK (-ζ)) := by
  have h2 : Measurable fun y => torusInt (-ζ) (y - ζ) :=
    (measurable_torusInt (-ζ)).comp (measurable_id.sub_const ζ)
  calc ∫⁻ y in B, (ENNReal.ofReal (tδ y * tδ (y - ζ)))⁻¹
      ≤ ∫⁻ y in B, (torusInt ζ y + torusInt (-ζ) (y - ζ) + 4) :=
        lintegral_mono fun y => inv_mul_tδ_le ζ y
    _ = (∫⁻ y in B, torusInt ζ y) + (∫⁻ y in B, torusInt (-ζ) (y - ζ)) + 4 * volume B := by
        rw [lintegral_add_right _ measurable_const, lintegral_add_left (measurable_torusInt ζ),
          setLIntegral_const, mul_comm]
    _ ≤ (∫⁻ y, torusInt ζ y) + (∫⁻ y, torusInt (-ζ) (y - ζ)) + 4 * volume B := by
        exact add_le_add (add_le_add (setLIntegral_le_lintegral _ _)
          (setLIntegral_le_lintegral _ _)) le_rfl
    _ ≤ ENNReal.ofReal (3 * π) * circK ζ + ENNReal.ofReal (3 * π) * circK (-ζ) + 4 * volume B := by
        have ht : ∫⁻ y, torusInt (-ζ) (y - ζ) = ∫⁻ y, torusInt (-ζ) y := by
          rw [Measure.volume_eq_prod]; exact lintegral_sub_right_eq_self (torusInt (-ζ)) ζ
        rw [ht]
        exact add_le_add (add_le_add (lintegral_torusInt_le ζ) (lintegral_torusInt_le (-ζ))) le_rfl
    _ = _ := by ring

end MathlibExt.Analysis.Scattering.W12ConvolutionBound3D

end
