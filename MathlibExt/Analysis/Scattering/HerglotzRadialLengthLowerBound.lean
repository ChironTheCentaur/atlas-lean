/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime

/-! # A lower bound for lengths in a radial metric (Herglotz)

For a radial index `n` on the ball of radius `R` in a real inner product space (for example
`ℝ³`), the length of a `C¹` curve `γ : [0, 1] → V` in the conformal metric `n(|x|)² |dx|²` is
`radialLen n γ γ' = ∫₀¹ n(‖γ‖) ‖γ'‖`.

* `angle_le_integral_norm_deriv`: a `C¹` path of unit vectors has length at least the angle
  between its end points.
* `radialLen_ge`: under Herglotz's condition (`ρ = r n` strictly increasing), a `C¹` curve that
  starts and ends on the sphere `‖x‖ = R`, stays in the ball and avoids the origin, with smallest
  radius `r₀` and `p = ρ(r₀)`, has `radialLen ≥ delayTime(p) + p θ`, `θ` the angle between its
  end points (polar split, Cauchy–Schwarz, and the fundamental theorem of calculus).

This is the lower-bound half of radial boundary rigidity. Classical (Fermat's principle in a radial
medium; the ray integrals are Herglotz's, 1907).
Not covered: curves through the origin, the minimisation of `q ↦ delayTime(q) + q θ` (it needs
the inverse function `p(θ)`), the explicit ray that attains the bound, and hence the identity of
the boundary distance with the time integral and rigidity itself. -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ## Spherical length is at least the angle -/

omit [CompleteSpace V] in
/-- The angle between unit vectors is at most `d + d³`, `d` the chord, for `d ≤ 1`. -/
theorem angle_le_chord {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hd : ‖a - b‖ ≤ 1) :
    angle a b ≤ ‖a - b‖ + ‖a - b‖ ^ 3 := by
  have hθ0 : 0 ≤ angle a b := angle_nonneg a b
  have hθπ : angle a b ≤ π := angle_le_pi a b
  have hcos : Real.cos (angle a b) = inner ℝ a b := by rw [cos_angle, ha, hb]; simp
  have hsq : ‖a - b‖ ^ 2 = 2 - 2 * Real.cos (angle a b) := by
    rw [hcos, norm_sub_sq_real, ha, hb]; ring
  obtain ⟨x, hx⟩ : ∃ x, x = angle a b / 2 := ⟨_, rfl⟩
  have hθ : angle a b = 2 * x := by rw [hx]; ring
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hxπ : x ≤ π / 2 := by rw [hx]; linarith
  have hs0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [pi_pos])
  have hc0 : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hxπ⟩
  have hsc := Real.sin_sq_add_cos_sq x
  have hcθ : Real.cos (angle a b) = 1 - 2 * Real.sin x ^ 2 := by
    rw [hθ, Real.cos_two_mul]; linarith
  have hD : ‖a - b‖ = 2 * Real.sin x := by
    have h2 : ‖a - b‖ ^ 2 = (2 * Real.sin x) ^ 2 := by rw [hsq, hcθ]; ring
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
  rw [hD] at hd ⊢
  have hcpos : 0 < Real.cos x := by nlinarith
  have hxlt : x < π / 2 := by
    rcases lt_or_eq_of_le hxπ with h | h
    · exact h
    · rw [h, Real.cos_pi_div_two] at hcpos; exact absurd hcpos (lt_irrefl _)
  have htan : x * Real.cos x ≤ Real.sin x := by
    have := Real.le_tan hx0 hxlt
    rwa [Real.tan_eq_sin_div_cos, le_div_iff₀ hcpos] at this
  have hone : 1 ≤ Real.cos x * (1 + 4 * Real.sin x ^ 2) := by
    have h1 : 1 ≤ Real.cos x ^ 2 * (1 + 4 * Real.sin x ^ 2) ^ 2 := by
      have hy : Real.sin x ^ 2 ≤ 1 / 4 := by nlinarith
      have hc2 : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith
      rw [hc2]; nlinarith [sq_nonneg (Real.sin x), sq_nonneg (Real.sin x ^ 2)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by rw [one_pow, mul_pow]; exact h1)
  have hxs : x ≤ Real.sin x * (1 + 4 * Real.sin x ^ 2) := by
    have : x * Real.cos x ≤ Real.sin x * (1 + 4 * Real.sin x ^ 2) * Real.cos x := by
      nlinarith
    exact le_of_mul_le_mul_right this hcpos
  rw [hθ]; nlinarith

/-- **Spherical length is at least the angle**: a `C¹` path of unit vectors on `[a, b]` has
`∫ ‖u'‖ ≥ angle (u a) (u b)`. -/
theorem angle_le_integral_norm_deriv {u u' : ℝ → V} {a b : ℝ} (hab : a ≤ b)
    (hu : ∀ t ∈ Icc a b, ‖u t‖ = 1) (hd : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Icc a b) t)
    (hc : ContinuousOn u' (Icc a b)) :
    angle (u a) (u b) ≤ ∫ t in a..b, ‖u' t‖ := by
  have hcu : ContinuousOn u (Icc a b) := fun t ht => (hd t ht).continuousWithinAt
  have hφ : ContinuousOn (fun t => ‖u' t‖) (Icc a b) := hc.norm
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  set M := max M₀ 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMb : ∀ t ∈ Icc a b, ‖u' t‖ ≤ M := fun t ht => (hM₀ t ht).trans (le_max_left _ _)
  have hint : ∀ s t, a ≤ s → s ≤ t → t ≤ b → IntervalIntegrable (fun t => ‖u' t‖) volume s t :=
    fun s t h1 h2 h3 => (hφ.mono (Icc_subset_Icc h1 h3)).intervalIntegrable_of_Icc h2
  -- the chord is at most the length
  have hchord : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖u t - u s‖ ≤ ∫ r in s..t, ‖u' r‖ := by
    intro s t h1 h2 h3
    have hft : ∫ r in s..t, u' r = u t - u s := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le h2
        (hcu.mono (Icc_subset_Icc h1 h3)) (fun x hx => ?_)
        ((hc.mono (Icc_subset_Icc h1 h3)).intervalIntegrable_of_Icc h2)
      have hxI : x ∈ Ioo a b := ⟨h1.trans_lt hx.1, hx.2.trans_le h3⟩
      exact ((hd x (Ioo_subset_Icc_self hxI)).hasDerivAt
        (Icc_mem_nhds hxI.1 hxI.2)).hasDerivWithinAt
    rw [← hft]
    exact intervalIntegral.norm_integral_le_integral_norm h2
  have hlen : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ∫ r in s..t, ‖u' r‖ ≤ M * (t - s) := by
    intro s t h1 h2 h3
    have := intervalIntegral.integral_mono_on h2 (hint s t h1 h2 h3) intervalIntegrable_const
      (fun r hr => hMb r ⟨h1.trans hr.1, hr.2.trans h3⟩)
    simpa [intervalIntegral.integral_const, mul_comm] using this
  have hua : u a ≠ 0 := by
    intro h; have := hu a ⟨le_rfl, hab⟩; rw [h, norm_zero] at this; exact zero_ne_one this
  have hf : ContinuousOn (fun t => angle (u a) (u t)) (Icc a b) := by
    intro t ht
    have hut : u t ≠ 0 := by
      intro h; have := hu t ht; rw [h, norm_zero] at this; exact zero_ne_one this
    have h2 : ContinuousWithinAt (fun t => (u a, u t)) (Icc a b) t :=
      continuousWithinAt_const.prodMk (hcu t ht)
    exact ContinuousAt.comp_continuousWithinAt (g := fun y : V × V => angle y.1 y.2)
      (f := fun t => (u a, u t)) (continuousAt_angle (x := (u a, u t)) hua hut) h2
  -- for every `ε > 0`, `angle ≤ ∫ φ + ε (t - a)` on `[a, b]`
  have key : ∀ ε > 0, ∀ t ∈ Icc a b,
      angle (u a) (u t) ≤ (∫ r in a..t, ‖u' r‖) + ε * (t - a) := by
    intro ε hε
    set B : ℝ → ℝ := fun t => (∫ r in a..t, ‖u' r‖) + ε * (t - a) with hB
    have hBc : ContinuousOn B (Icc a b) := by
      have h1 : ContinuousOn (fun t => ∫ r in a..t, ‖u' r‖) (Icc a b) := by
        have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := a) (b := b)
          (f := fun t => ‖u' t‖) (by rw [uIcc_of_le hab]; exact hφ.integrableOn_Icc)
        rwa [uIcc_of_le hab] at this
      exact h1.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hcl : IsClosed ({t | angle (u a) (u t) ≤ B t} ∩ Icc a b) := by
      have := (hf.prodMk hBc).preimage_isClosed_of_isClosed isClosed_Icc isClosed_le_prod
      rw [inter_comm]; exact this
    refine fun t ht => (hcl.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_) ht
    · change angle (u a) (u a) ≤ B a
      rw [hB]; simp only [intervalIntegral.integral_same, sub_self, mul_zero, add_zero]
      rw [angle_self hua]
    · rintro x ⟨hxs, hxI⟩
      -- choose `δ` with `M δ ≤ 1` and `M³ δ² ≤ ε`
      obtain ⟨δ, hδ0, hδ1, hδε⟩ : ∃ δ > 0, M * δ ≤ 1 ∧ M ^ 3 * δ ^ 2 ≤ ε := by
        refine ⟨min (1 / M) (√(ε / M ^ 3)), lt_min (by positivity) (by positivity), ?_, ?_⟩
        · calc M * min (1 / M) (√(ε / M ^ 3)) ≤ M * (1 / M) :=
                mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
            _ = 1 := by field_simp
        · have h2 : min (1 / M) (√(ε / M ^ 3)) ^ 2 ≤ ε / M ^ 3 := by
            calc min (1 / M) (√(ε / M ^ 3)) ^ 2 ≤ √(ε / M ^ 3) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) (min_le_right _ _) 2
              _ = ε / M ^ 3 := sq_sqrt (by positivity)
          calc M ^ 3 * min (1 / M) (√(ε / M ^ 3)) ^ 2 ≤ M ^ 3 * (ε / M ^ 3) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = ε := by field_simp
      filter_upwards [Ioo_mem_nhdsGT (lt_min hxI.2 (by linarith : x < x + δ))] with z hz
      have hzb : z ≤ b := (hz.2.trans_le (min_le_left _ _)).le
      have hzδ : z - x ≤ δ := by linarith [hz.2.trans_le (min_le_right _ _)]
      have hxz : x ≤ z := hz.1.le
      have hI := hchord x z hxI.1 hxz hzb
      have hIM := hlen x z hxI.1 hxz hzb
      set I := ∫ r in x..z, ‖u' r‖ with hIdef
      have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hxz fun _ _ => norm_nonneg _
      have hMz : M * (z - x) ≤ 1 := (mul_le_mul_of_nonneg_left hzδ (by positivity)).trans hδ1
      have hD1 : ‖u x - u z‖ ≤ 1 := by rw [norm_sub_rev]; linarith
      have hang := angle_le_chord (hu x (Ico_subset_Icc_self hxI)) (hu z ⟨hxI.1.trans hxz, hzb⟩) hD1
      have hDI : ‖u x - u z‖ ≤ I := by rw [norm_sub_rev]; exact hI
      have hcube : ‖u x - u z‖ ^ 3 ≤ I ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hDI 3
      have hI3 : I ^ 3 ≤ ε * (z - x) := by
        have h1 : I ^ 3 ≤ (M * (z - x)) ^ 3 := pow_le_pow_left₀ hI0 hIM 3
        have h2 : (M * (z - x)) ^ 3 = M ^ 3 * (z - x) ^ 2 * (z - x) := by ring
        have h3 : M ^ 3 * (z - x) ^ 2 ≤ ε := by
          calc M ^ 3 * (z - x) ^ 2 ≤ M ^ 3 * δ ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hzδ 2) (by positivity)
            _ ≤ ε := hδε
        nlinarith
      have htri := angle_le_angle_add_angle (u a) (u x) (u z)
      have hsplit : ∫ r in a..z, ‖u' r‖ = (∫ r in a..x, ‖u' r‖) + I :=
        (intervalIntegral.integral_add_adjacent_intervals (hint a x le_rfl hxI.1 hxI.2.le)
          (hint x z hxI.1 hxz hzb)).symm
      change angle (u a) (u z) ≤ B z
      have hxs' : angle (u a) (u x) ≤ B x := hxs
      simp only [hB] at hxs' ⊢
      rw [hsplit]
      nlinarith
  -- let `ε → 0`
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := key (ε / (b - a + 1)) (by positivity) b ⟨hab, le_rfl⟩
  have : ε / (b - a + 1) * (b - a) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-! ## Polar decomposition of a curve -/

/-- The radial speed `r'` of a curve `γ` with velocity `γ'`. -/
def radSpeed (γ γ' : ℝ → V) (t : ℝ) : ℝ := inner ℝ (γ t) (γ' t) / ‖γ t‖

/-- The direction `γ / ‖γ‖`. -/
def dirC (γ : ℝ → V) (t : ℝ) : V := ‖γ t‖⁻¹ • γ t

/-- The derivative of the direction. -/
def dirD (γ γ' : ℝ → V) (t : ℝ) : V :=
  ‖γ t‖⁻¹ • γ' t - (radSpeed γ γ' t / ‖γ t‖ ^ 2) • γ t

omit [CompleteSpace V] in
theorem hasDerivWithinAt_norm_curve {γ γ' : ℝ → V} {s : Set ℝ} {t : ℝ}
    (hd : HasDerivWithinAt γ (γ' t) s t) (h0 : γ t ≠ 0) :
    HasDerivWithinAt (fun t => ‖γ t‖) (radSpeed γ γ' t) s t := by
  have hN : 0 < ‖γ t‖ := norm_pos_iff.2 h0
  have h1 := hd.norm_sq.sqrt (by positivity)
  convert h1 using 1
  · funext y; exact (sqrt_sq (norm_nonneg _)).symm
  · rw [sqrt_sq (norm_nonneg _), radSpeed]; field_simp

omit [CompleteSpace V] in
theorem hasDerivWithinAt_dirC {γ γ' : ℝ → V} {s : Set ℝ} {t : ℝ}
    (hd : HasDerivWithinAt γ (γ' t) s t) (h0 : γ t ≠ 0) :
    HasDerivWithinAt (dirC γ) (dirD γ γ' t) s t := by
  have hN : ‖γ t‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have h := ((hasDerivWithinAt_norm_curve hd h0).inv hN).smul hd
  unfold dirC dirD
  convert h using 1
  rw [sub_eq_add_neg, ← neg_smul, neg_div]
  rfl

omit [CompleteSpace V] in
theorem norm_dirC {γ : ℝ → V} {t : ℝ} (h0 : γ t ≠ 0) : ‖dirC γ t‖ = 1 := by
  have hN : 0 < ‖γ t‖ := norm_pos_iff.2 h0
  rw [dirC, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hN.ne']

omit [CompleteSpace V] in
/-- `‖γ'‖² = r'² + ‖γ‖² ‖u'‖²`. -/
theorem norm_sq_polar {γ γ' : ℝ → V} {t : ℝ} (h0 : γ t ≠ 0) :
    ‖γ' t‖ ^ 2 = radSpeed γ γ' t ^ 2 + (‖γ t‖ * ‖dirD γ γ' t‖) ^ 2 := by
  have hN : 0 < ‖γ t‖ := norm_pos_iff.2 h0
  have hin : inner ℝ (γ' t) (γ t) = radSpeed γ γ' t * ‖γ t‖ := by
    rw [real_inner_comm, radSpeed]; field_simp
  have e : ‖dirD γ γ' t‖ ^ 2 = (‖γ' t‖ ^ 2 - radSpeed γ γ' t ^ 2) / ‖γ t‖ ^ 2 := by
    rw [dirD, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hin,
      Real.norm_eq_abs]
    simp only [conj_trivial, mul_pow, sq_abs, Real.norm_eq_abs]
    field_simp
    ring
  rw [mul_pow, e]
  field_simp
  ring

/-- Cauchy–Schwarz in the plane. -/
theorem cs_plane {A B c d : ℝ} (h : c ^ 2 + d ^ 2 = 1) :
    c * A + d * B ≤ √(A ^ 2 + B ^ 2) :=
  (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (c * B - d * A)]))

/-! ## The lower bound -/

/-- The length of a curve `γ` with velocity `γ'` on `[0, 1]` in the metric `n(|x|)² |dx|²`. -/
def radialLen (n : ℝ → ℝ) (γ γ' : ℝ → V) : ℝ := ∫ t in (0 : ℝ)..1, n ‖γ t‖ * ‖γ' t‖

/-- The radial weight `√(ρ² - p²) / s`, with `ρ` clamped to `[0, R]`. -/
def radG (n : ℝ → ℝ) (R p s : ℝ) : ℝ := √(rhoE n R s ^ 2 - p ^ 2) / s

omit [CompleteSpace V] in
/-- The turning radius of `p = ρ(r₀)` is `r₀`. -/
theorem turn_rho_eq {n : ℝ → ℝ} {R r₀ : ℝ} (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hr₀ : r₀ ∈ Icc 0 R) : turn n R (rho n r₀) = r₀ := by
  have hS : r₀ ∈ {r | r ∈ Icc 0 R ∧ rho n r ≤ rho n r₀} := ⟨hr₀, le_rfl⟩
  refine le_antisymm (csSup_le ⟨r₀, hS⟩ fun r hr => ?_) (le_csSup ⟨R, fun x hx => hx.1.2⟩ hS)
  by_contra h
  push Not at h
  exact absurd hr.2 (not_le.2 (hm hr₀ hr.1 h))

/-- **The lower bound.** Under Herglotz's condition, a `C¹` curve in the ball of radius `R` that
starts and ends on the sphere and avoids the origin, with smallest radius `r₀ = ‖γ t₀‖` and
`p = ρ(r₀)`, has length at least `delayTime(p) + p · θ`, `θ` the angle between its end points. -/
theorem radialLen_ge {n : ℝ → ℝ} {R : ℝ} {γ γ' : ℝ → V} {t₀ : ℝ} (hR : 0 < R)
    (hn : ContinuousOn n (Icc 0 R)) (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (γ' t) (Icc 0 1) t)
    (hc : ContinuousOn γ' (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) (hle : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ R)
    (h0 : ‖γ 0‖ = R) (h1 : ‖γ 1‖ = R)
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hmin : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t₀‖ ≤ ‖γ t‖) :
    delayTime n R (rho n ‖γ t₀‖) + rho n ‖γ t₀‖ * angle (γ 0) (γ 1) ≤ radialLen n γ γ' := by
  set I := Icc (0 : ℝ) 1 with hI
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  set r₀ := ‖γ t₀‖ with hr₀
  set p := rho n r₀ with hp
  have hNpos : ∀ t ∈ I, 0 < ‖γ t‖ := fun t ht => norm_pos_iff.2 (hne t ht)
  have hNI : ∀ t ∈ I, ‖γ t‖ ∈ Icc 0 R := fun t ht => ⟨norm_nonneg _, hle t ht⟩
  have hr₀I : r₀ ∈ Icc 0 R := hNI t₀ ht₀
  have hr₀0 : 0 < r₀ := hNpos t₀ ht₀
  have hp0 : 0 < p := by
    have := hm ⟨le_rfl, hR.le⟩ hr₀I hr₀0; rwa [rho_zero] at this
  have hpρ : ∀ t ∈ I, p ≤ rho n ‖γ t‖ := fun t ht => hm.monotoneOn hr₀I (hNI t ht) (hmin t ht)
  have hcE := rhoE_continuous hR.le hn
  -- continuity
  have hγc : ContinuousOn γ I := fun t ht => (hd t ht).continuousWithinAt
  have hNc : ContinuousOn (fun t => ‖γ t‖) I := hγc.norm
  have hNne : ∀ t ∈ I, ‖γ t‖ ≠ 0 := fun t ht => (hNpos t ht).ne'
  have hrs : ContinuousOn (radSpeed γ γ') I := (hγc.inner hc).div hNc hNne
  have hDc : ContinuousOn (dirD γ γ') I :=
    ((hNc.inv₀ hNne).smul hc).sub
      ((hrs.div (hNc.pow 2) fun t ht => pow_ne_zero 2 (hNne t ht)).smul hγc)
  have hnc : ContinuousOn (fun t => n ‖γ t‖) I := hn.comp hNc fun t ht => hNI t ht
  have hGc0 : ContinuousOn (radG n R p) (Ioi 0) :=
    (((hcE.pow 2).sub continuous_const).sqrt.continuousOn).div continuousOn_id fun x hx => hx.ne'
  have hGc : ContinuousOn (fun t => radG n R p ‖γ t‖) I :=
    hGc0.comp hNc fun t ht => hNpos t ht
  have hGnn : ∀ s, 0 < s → 0 ≤ radG n R p s := fun s hs => div_nonneg (sqrt_nonneg _) hs.le
  -- the pointwise bound
  have hpt : ∀ t ∈ I, radG n R p ‖γ t‖ * |radSpeed γ γ' t| + p * ‖dirD γ γ' t‖ ≤
      n ‖γ t‖ * ‖γ' t‖ := by
    intro t ht
    set N := ‖γ t‖ with hN
    have hN0 : 0 < N := hNpos t ht
    set ρ := rho n N with hρ
    have hρp : p ≤ ρ := hpρ t ht
    have hρ0 : 0 < ρ := hp0.trans_le hρp
    have hsq0 : 0 ≤ ρ ^ 2 - p ^ 2 := by nlinarith
    have hγ' : ‖γ' t‖ = √(|radSpeed γ γ' t| ^ 2 + (N * ‖dirD γ γ' t‖) ^ 2) := by
      rw [sq_abs, ← norm_sq_polar (hne t ht), sqrt_sq (norm_nonneg _)]
    have hcd : (√(ρ ^ 2 - p ^ 2) / ρ) ^ 2 + (p / ρ) ^ 2 = 1 := by
      rw [div_pow, div_pow, sq_sqrt hsq0]; field_simp; ring
    have hcs := cs_plane (A := |radSpeed γ γ' t|) (B := N * ‖dirD γ γ' t‖) hcd
    rw [← hγ'] at hcs
    have hnN : n N = ρ / N := by rw [hρ, rho]; field_simp
    have hG : radG n R p N = √(ρ ^ 2 - p ^ 2) / N := by rw [radG, rhoE_eq (hNI t ht)]
    rw [hG, hnN]
    have hρN : 0 ≤ ρ / N := by positivity
    have := mul_le_mul_of_nonneg_left hcs hρN
    calc √(ρ ^ 2 - p ^ 2) / N * |radSpeed γ γ' t| + p * ‖dirD γ γ' t‖ =
          ρ / N * (√(ρ ^ 2 - p ^ 2) / ρ * |radSpeed γ γ' t| + p / ρ * (N * ‖dirD γ γ' t‖)) := by
            field_simp
      _ ≤ ρ / N * ‖γ' t‖ := this
  -- integrability
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f I → IntervalIntegrable f volume 0 1 :=
    fun h => h.intervalIntegrable_of_Icc zero_le_one
  have hA := ii (hGc.mul hrs.abs)
  have hB := ii (hDc.norm)
  have step1 : (∫ t in (0 : ℝ)..1, radG n R p ‖γ t‖ * |radSpeed γ γ' t|) +
      p * ∫ t in (0 : ℝ)..1, ‖dirD γ γ' t‖ ≤ radialLen n γ γ' := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (f := fun t => radG n R p ‖γ t‖ * |radSpeed γ γ' t|) (g := fun t => p * ‖dirD γ γ' t‖)
      hA (hB.const_mul p)]
    exact intervalIntegral.integral_mono_on zero_le_one (hA.add (hB.const_mul p))
      (ii (hnc.mul hc.norm)) hpt
  -- the angle
  have hang : angle (γ 0) (γ 1) ≤ ∫ t in (0 : ℝ)..1, ‖dirD γ γ' t‖ := by
    have := angle_le_integral_norm_deriv zero_le_one (u := dirC γ) (u' := dirD γ γ')
      (fun t ht => norm_dirC (hne t ht))
      (fun t ht => hasDerivWithinAt_dirC (hd t ht) (hne t ht)) hDc
    rwa [dirC, dirC, angle_smul_left_of_pos _ _ (inv_pos.2 (hNpos 0 h0I)),
      angle_smul_right_of_pos _ _ (inv_pos.2 (hNpos 1 h1I))] at this
  -- the radial part
  set G : ℝ → ℝ := fun s => ∫ x in r₀..s, radG n R p x with hGdef
  have hGd : ∀ s, 0 < s → HasDerivAt G (radG n R p s) s := by
    intro s hs
    have hsub : uIcc r₀ s ⊆ Ioi 0 := fun x hx => by
      rcases le_total r₀ s with h | h
      · rw [uIcc_of_le h] at hx; exact hr₀0.trans_le hx.1
      · rw [uIcc_of_ge h] at hx; exact hs.trans_le hx.1
    exact intervalIntegral.integral_hasDerivAt_right
      ((hGc0.mono hsub).intervalIntegrable)
      (hGc0.stronglyMeasurableAtFilter isOpen_Ioi s hs)
      (hGc0.continuousAt (Ioi_mem_nhds hs))
  have hGN : ∀ t ∈ I, HasDerivWithinAt (fun t => G ‖γ t‖)
      (radG n R p ‖γ t‖ * radSpeed γ γ' t) I t := fun t ht =>
    HasDerivAt.comp_hasDerivWithinAt (h₂ := G) t (hGd _ (hNpos t ht))
      (hasDerivWithinAt_norm_curve (hd t ht) (hne t ht))
  have hGNc : ContinuousOn (fun t => G ‖γ t‖) I := fun t ht => (hGN t ht).continuousWithinAt
  have hint' := ii (hGc.mul hrs)
  have ftc : ∀ a b, a ∈ I → b ∈ I → a ≤ b →
      ∫ t in a..b, radG n R p ‖γ t‖ * radSpeed γ γ' t = G ‖γ b‖ - G ‖γ a‖ := by
    intro a b ha hb hab
    have hsub : Icc a b ⊆ I := Icc_subset_Icc ha.1 hb.2
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab (hGNc.mono hsub)
      (fun x hx => ?_) ((hGc.mul hrs).mono hsub |>.intervalIntegrable_of_Icc hab)
    have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans_lt hx.1, hx.2.trans_le hb.2⟩
    exact ((hGN x (Ioo_subset_Icc_self hxI)).hasDerivAt
      (Icc_mem_nhds hxI.1 hxI.2)).hasDerivWithinAt
  have e1 := ftc t₀ 1 ht₀ h1I ht₀.2
  have e0 := ftc 0 t₀ h0I ht₀ ht₀.1
  rw [h1, ← hr₀] at e1
  rw [h0, ← hr₀] at e0
  have hG0 : G r₀ = 0 := intervalIntegral.integral_same
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (f := fun t => radG n R p ‖γ t‖ * |radSpeed γ γ' t|)
    (hA.mono_set (by
      rw [uIcc_of_le ht₀.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht₀.2))
    (hA.mono_set (by
      rw [uIcc_of_le ht₀.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left ht₀.1))
  have hlo0 : -(∫ t in (0 : ℝ)..t₀, radG n R p ‖γ t‖ * radSpeed γ γ' t) ≤
      ∫ t in (0 : ℝ)..t₀, radG n R p ‖γ t‖ * |radSpeed γ γ' t| := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on ht₀.1
      ((hGc.mul hrs).neg.mono (Icc_subset_Icc_right ht₀.2) |>.intervalIntegrable_of_Icc ht₀.1)
      ((hGc.mul hrs.abs).mono (Icc_subset_Icc_right ht₀.2) |>.intervalIntegrable_of_Icc ht₀.1)
      fun t ht => ?_
    have := hGnn _ (hNpos t ⟨ht.1, ht.2.trans ht₀.2⟩)
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) this
  have hlo1 : (∫ t in t₀..1, radG n R p ‖γ t‖ * radSpeed γ γ' t) ≤
      ∫ t in t₀..1, radG n R p ‖γ t‖ * |radSpeed γ γ' t| := by
    refine intervalIntegral.integral_mono_on ht₀.2
      ((hGc.mul hrs).mono (Icc_subset_Icc_left ht₀.1) |>.intervalIntegrable_of_Icc ht₀.2)
      ((hGc.mul hrs.abs).mono (Icc_subset_Icc_left ht₀.1) |>.intervalIntegrable_of_Icc ht₀.2)
      fun t ht => ?_
    have := hGnn _ (hNpos t ⟨ht₀.1.trans ht.1, ht.2⟩)
    exact mul_le_mul_of_nonneg_left (le_abs_self _) this
  have hdelay : delayTime n R p = 2 * G R := by
    rw [delayTime, setIntegral_rhoE hR.le hp0.le (fun r x => √(x ^ 2 - p ^ 2) / r),
      turn_rho_eq hm hr₀I,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr₀I.2]
    rfl
  rw [hdelay]
  have hpa := mul_le_mul_of_nonneg_left hang hp0.le
  linarith

end MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
