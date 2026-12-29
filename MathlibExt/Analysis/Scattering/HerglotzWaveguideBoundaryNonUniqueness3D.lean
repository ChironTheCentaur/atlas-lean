/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D

/-! # 3D Riemannian waveguide boundary-distance non-uniqueness (Gerver–Markushevich)

Upgrades the ray-integral blind zone `waveguide_blind_zone` of `HerglotzWaveguideRayData` to
genuine **3D Riemannian boundary distances** `radialBdryDist` on the closed ball `B_3 ⊂ ℝ³`:

For any continuous nonnegative bump `b : ℝ → ℝ` on `[0, 1]` vanishing at `0` and `1`, the
low-velocity waveguide `wgN b` satisfies `wgN b ≥ wgN 0` on `[0, 3]` and agrees with the constant
index `exp (-1)` on `[e, 3]`. We prove:

* **Generalized polar lower bound** (`radialLen_ge_of_rho_ge`): removes Herglotz's monotonicity
  assumption from `radialLen_ge`, requiring only `0 < p ≤ rho n r` on `[r₀, R]`.
* **Exact closed-form boundary distance** (`radialBdryDist_wgN_eq`): for every `x, y ∈ S²_3` at
  angle `θ = angle x y`, `radialBdryDist (wgN b) 3 x y = wgDistOfAngle θ`, realized by the
  straight outer chord when `θ ≤ 2 arccos(e / 3)` and by an explicit `C¹` tangent–glide–tangent
  head wave along `r = e` when `θ > 2 arccos(e / 3)`.
* **True 3D boundary-distance non-uniqueness** (`waveguide_3D_boundary_distance_nonuniqueness`,
  `herglotz_condition_needed_for_boundary_rigidity_3D`): the distinct continuous positive media
  `wgN wgB₁` and `wgN wgB₂` on `B_3 ⊂ ℝ³` have identical 3D Riemannian boundary distances
  `radialBdryDist (wgN wgB₁) 3 x y = radialBdryDist (wgN wgB₂) 3 x y` for ALL `x, y ∈ S²_3` (as
  well as identical ray integrals `rayAngle` and `rayTime`), proving that the Herglotz condition
  cannot be dropped from 3D radial boundary rigidity.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HerglotzWaveguideBoundaryNonUniqueness3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The reference zero-bump waveguide `wgN 0` (lower envelope of all `wgN b` with `b ≥ 0`). -/
def wgN0 (r : ℝ) : ℝ := wgN (fun _ => 0) r

/-- Exact closed-form boundary distance on `S²_3` for any waveguide `wgN b` (`b ≥ 0`, `b 1 = 0`):
straight chord in `[e, 3]` for `θ ≤ 2 arccos(e / 3)`, and tangent–glide–tangent head wave along
`r = e` for `θ > 2 arccos(e / 3)`. -/
def wgDistOfAngle (θ : ℝ) : ℝ :=
  if θ ≤ 2 * Real.arccos (exp 1 / 3) then
    2 * (3 * exp (-1)) * Real.sin (θ / 2)
  else
    2 * (√((3 * exp (-1)) ^ 2 - 1) - Real.arccos (exp 1 / 3)) + θ

/-! ## Section 1: Generalized polar lower bound without Herglotz's condition -/

/-- **Polar length lower bound without Herglotz's condition.** For any continuous radial index `n`
on `[0, R]` and any `C¹` origin-avoiding curve in `B_R` starting and ending on `∂B_R` with minimum
radius `r₀ = ‖γ t₀‖`, if `0 < p ≤ rho n r` for every `r ∈ [r₀, R]`, then
`2 ∫_{r₀}^R √(ρ(s)² - p²) / s ds + p · angle (γ 0) (γ 1) ≤ radialLen n γ γ'`. -/
theorem radialLen_ge_of_rho_ge {n : ℝ → ℝ} {R p : ℝ} {γ γ' : ℝ → V} {t₀ : ℝ} (hR : 0 < R)
    (hn : ContinuousOn n (Icc 0 R)) (hp0 : 0 < p)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (γ' t) (Icc 0 1) t)
    (hc : ContinuousOn γ' (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) (hle : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ R)
    (h0 : ‖γ 0‖ = R) (h1 : ‖γ 1‖ = R)
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hmin : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t₀‖ ≤ ‖γ t‖)
    (hpρ_on : ∀ r ∈ Icc ‖γ t₀‖ R, p ≤ rho n r) :
    2 * (∫ s in ‖γ t₀‖..R, radG n R p s) + p * angle (γ 0) (γ 1) ≤ radialLen n γ γ' := by
  set I := Icc (0 : ℝ) 1 with hI
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  set r₀ := ‖γ t₀‖ with hr₀
  have hNpos : ∀ t ∈ I, 0 < ‖γ t‖ := fun t ht => norm_pos_iff.2 (hne t ht)
  have hNI : ∀ t ∈ I, ‖γ t‖ ∈ Icc 0 R := fun t ht => ⟨norm_nonneg _, hle t ht⟩
  have hr₀0 : 0 < r₀ := hNpos t₀ ht₀
  have hpρ : ∀ t ∈ I, p ≤ rho n ‖γ t‖ := fun t ht => hpρ_on ‖γ t‖ ⟨hmin t ht, hle t ht⟩
  have hcE := rhoE_continuous hR.le hn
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
  have hang : angle (γ 0) (γ 1) ≤ ∫ t in (0 : ℝ)..1, ‖dirD γ γ' t‖ := by
    have := angle_le_integral_norm_deriv zero_le_one (u := dirC γ) (u' := dirD γ γ')
      (fun t ht => norm_dirC (hne t ht))
      (fun t ht => hasDerivWithinAt_dirC (hd t ht) (hne t ht)) hDc
    rwa [dirC, dirC, angle_smul_left_of_pos _ _ (inv_pos.2 (hNpos 0 h0I)),
      angle_smul_right_of_pos _ _ (inv_pos.2 (hNpos 1 h1I))] at this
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
  have hpa := mul_le_mul_of_nonneg_left hang hp0.le
  linarith

/-! ## Section 2: Zero-bump lower envelope `wgN0` and exact lower bound -/

theorem wgN0_continuous : Continuous wgN0 :=
  wgN_continuous continuous_const rfl

theorem wgN0_le_wgN {b : ℝ → ℝ} (hb : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t) (r : ℝ) :
    wgN0 r ≤ wgN b r := by
  unfold wgN0 wgN
  split_ifs with he
  · have h1 : 1 ≤ max r 1 := le_max_right r 1
    have hl0 : 0 ≤ Real.log (max r 1) := Real.log_nonneg h1
    have hl1 : Real.log (max r 1) ≤ 1 :=
      (Real.log_le_log (by linarith) (max_le he one_lt_e.le)).trans (Real.log_exp 1).le
    have hpos : 0 < max r 1 := lt_of_lt_of_le one_pos h1
    exact div_le_div_of_nonneg_right (by linarith [hb _ ⟨hl0, hl1⟩]) hpos.le
  · exact le_rfl

theorem exp_neg_one_le_wgN0 {r : ℝ} : exp (-1) ≤ wgN0 r := by
  unfold wgN0 wgN
  split_ifs with he
  · have h1 : 1 ≤ max r 1 := le_max_right r 1
    have hmax_le : max r 1 ≤ exp 1 := max_le he one_lt_e.le
    rw [add_zero, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (lt_of_lt_of_le one_pos h1) hmax_le
  · exact le_rfl

theorem wgN_eq_exp_neg_one_of_ge_e {b : ℝ → ℝ} (hb1 : b 1 = 0) {r : ℝ} (hr : exp 1 ≤ r) :
    wgN b r = exp (-1) := by
  unfold wgN
  rcases eq_or_lt_of_le hr with rfl | hgt
  · rw [ite_eq_left le_rfl, max_eq_left one_lt_e.le, Real.log_exp, hb1, add_zero,
      Real.exp_neg, one_div]
  · rw [ite_eq_right (not_le.2 hgt)]

theorem rho_wgN0_le_one {r : ℝ} (hr : r ≤ 1) : rho wgN0 r = r :=
  rho_wgN_le_one rfl hr

theorem rho_wgN0_mid {r : ℝ} (h1 : 1 ≤ r) (he : r ≤ exp 1) : rho wgN0 r = 1 := by
  unfold wgN0; simpa using rho_wgN_mid (b := fun _ => 0) h1 he

theorem rho_wgN0_ge_e {r : ℝ} (he : exp 1 ≤ r) : rho wgN0 r = exp (-1) * r := by
  rcases eq_or_lt_of_le he with rfl | hgt
  · rw [rho_wgN0_mid one_lt_e.le le_rfl, Real.exp_neg, inv_mul_cancel₀ (exp_pos 1).ne']
  · unfold wgN0; rw [rho_wgN_gt hgt, mul_comm]

theorem rho_wgN0_ge_of_ge {r₀ r : ℝ} (_h0 : 0 ≤ r₀) (hle : r₀ ≤ r) :
    rho wgN0 r₀ ≤ rho wgN0 r := by
  rcases le_or_gt r₀ 1 with hr₀1 | hr₀1
  · rw [rho_wgN0_le_one hr₀1]
    rcases le_or_gt r 1 with hr1 | hr1
    · rw [rho_wgN0_le_one hr1]; exact hle
    · exact hr₀1.trans (one_le_rho_wgN (fun _ _ => le_rfl) hr1)
  · rcases le_or_gt r₀ (exp 1) with hr₀e | hr₀e
    · rw [rho_wgN0_mid hr₀1.le hr₀e]
      exact one_le_rho_wgN (fun _ _ => le_rfl) (hr₀1.trans_le hle)
    · rw [rho_wgN0_ge_e hr₀e.le, rho_wgN0_ge_e (hr₀e.le.trans hle)]
      exact mul_le_mul_of_nonneg_left hle (exp_pos _).le

/-- Closed-form antiderivative of `√((a s)² - q²) / s` for `a > 0, q > 0, q < a s`. -/
def wgAntideriv (a q s : ℝ) : ℝ :=
  √((a * s) ^ 2 - q ^ 2) - q * Real.arccos (q / (a * s))

theorem wgAntideriv_hasDerivAt {a q s : ℝ} (ha : 0 < a) (hq : 0 < q) (hs : q < a * s) :
    HasDerivAt (wgAntideriv a q) (√((a * s) ^ 2 - q ^ 2) / s) s := by
  have has0 : 0 < a * s := hq.trans hs
  have hs0 : 0 < s := pos_of_mul_pos_right has0 ha.le
  have hsq_pos : 0 < (a * s) ^ 2 - q ^ 2 := by nlinarith
  have hrt_pos : 0 < √((a * s) ^ 2 - q ^ 2) := sqrt_pos.2 hsq_pos
  have hd1 : HasDerivAt (fun x => √((a * x) ^ 2 - q ^ 2))
      (a ^ 2 * s / √((a * s) ^ 2 - q ^ 2)) s := by
    have hlin : HasDerivAt (fun x => a * x) a s := by
      simpa using (hasDerivAt_id' s).const_mul a
    have hsq : HasDerivAt (fun x => (a * x) ^ 2 - q ^ 2) (2 * (a * s) * a) s := by
      have h := ((hasDerivAt_pow 2 (a * s)).comp s hlin).sub_const (q ^ 2)
      have hval : (2 : ℕ) * (a * s) ^ (2 - 1) * a = 2 * (a * s) * a := by norm_num
      rwa [hval] at h
    have h1 := hsq.sqrt hsq_pos.ne'
    convert h1 using 1
    field_simp [hrt_pos.ne']
  have hfrac_lt : q / (a * s) < 1 := (div_lt_one has0).2 hs
  have hfrac_pos : 0 < q / (a * s) := div_pos hq has0
  have hd_frac : HasDerivAt (fun x => q / (a * x)) (-(q / (a * s ^ 2))) s := by
    have h1 := (((hasDerivAt_id' s).const_mul a).inv has0.ne').const_mul q
    have hfun : (fun x => q / (a * x)) = fun x => q * (a * x)⁻¹ := by
      ext x; rw [div_eq_mul_inv]
    rw [hfun]
    convert h1 using 1
    field_simp [ha.ne', hs0.ne']
  have hd2 : HasDerivAt (fun x => q * Real.arccos (q / (a * x)))
      (q * (-(1 / √(1 - (q / (a * s)) ^ 2)) * -(q / (a * s ^ 2)))) s := by
    have harc := Real.hasDerivAt_arccos (x := q / (a * s)) (by linarith) hfrac_lt.ne
    exact (harc.comp s hd_frac).const_mul q
  have hsub := hd1.sub hd2
  have hfun : wgAntideriv a q =
      fun x => √((a * x) ^ 2 - q ^ 2) - q * Real.arccos (q / (a * x)) := rfl
  rw [hfun]
  convert hsub using 1
  have e1 : 1 - (q / (a * s)) ^ 2 = (√((a * s) ^ 2 - q ^ 2) / (a * s)) ^ 2 := by
    rw [div_pow, div_pow, sq_sqrt hsq_pos.le]; field_simp [ha.ne', hs0.ne']
  rw [e1, sqrt_sq (by positivity)]
  have hsq_eq : √((a * s) ^ 2 - q ^ 2) ^ 2 = (a * s) ^ 2 - q ^ 2 := sq_sqrt hsq_pos.le
  field_simp [ha.ne', hs0.ne', hrt_pos.ne']
  simp_rw [← mul_pow]
  rw [eq_div_iff hrt_pos.ne', ← sq]
  exact hsq_eq

theorem wgAntideriv_continuousOn {a q r₁ r₂ : ℝ} (ha : 0 < a) (hq : 0 < q) (hr₁ : q ≤ a * r₁) :
    ContinuousOn (wgAntideriv a q) (Icc r₁ r₂) := by
  unfold wgAntideriv
  refine (((continuousOn_const.mul continuousOn_id).pow 2).sub continuousOn_const).sqrt.sub
    (continuousOn_const.mul (Real.continuous_arccos.comp_continuousOn
      (continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun s hs => ?_)))
  have hs1 : 0 < a * s := hq.trans_le (hr₁.trans (mul_le_mul_of_nonneg_left hs.1 ha.le))
  exact hs1.ne'

theorem wgAntideriv_integral {a q r₁ r₂ : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hr₁ : q ≤ a * r₁) (h12 : r₁ ≤ r₂) :
    ∫ s in r₁..r₂, √((a * s) ^ 2 - q ^ 2) / s = wgAntideriv a q r₂ - wgAntideriv a q r₁ := by
  have hr₁_pos : 0 < r₁ := pos_of_mul_pos_right (hq.trans_le hr₁) ha.le
  have hcont : ContinuousOn (fun s => √((a * s) ^ 2 - q ^ 2) / s) (Icc r₁ r₂) :=
    ((((continuousOn_const.mul continuousOn_id).pow 2).sub continuousOn_const).sqrt).div
      continuousOn_id fun s hs => (hr₁_pos.trans_le hs.1).ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h12
    (wgAntideriv_continuousOn ha hq hr₁)
    (fun s hs => wgAntideriv_hasDerivAt ha hq
      (hr₁.trans_lt (mul_lt_mul_of_pos_left hs.1 ha)))
    (hcont.intervalIntegrable_of_Icc h12)

theorem wgN0_radG_integral_outer {r₀ : ℝ} (hr₀ : r₀ ∈ Icc (exp 1) 3) :
    ∫ s in r₀..3, radG wgN0 3 (exp (-1) * r₀) s =
      √((3 * exp (-1)) ^ 2 - (exp (-1) * r₀) ^ 2) -
        (exp (-1) * r₀) * Real.arccos ((exp (-1) * r₀) / (3 * exp (-1))) := by
  set p := exp (-1) * r₀
  have hp0 : 0 < p := mul_pos (exp_pos _) ((exp_pos 1).trans_le hr₀.1)
  have heq : ∫ s in r₀..3, radG wgN0 3 p s =
      ∫ s in r₀..3, √((exp (-1) * s) ^ 2 - p ^ 2) / s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hr₀.2] at hs
    have hsI : s ∈ Icc (0 : ℝ) 3 := ⟨((exp_pos 1).le.trans hr₀.1).trans hs.1, hs.2⟩
    rw [radG, rhoE_eq hsI, rho_wgN0_ge_e (hr₀.1.trans hs.1)]
  rw [heq, wgAntideriv_integral (exp_pos _) hp0 le_rfl hr₀.2]
  unfold wgAntideriv
  rw [sub_self, sqrt_zero, div_self hp0.ne', Real.arccos_one, mul_zero, sub_zero, sub_zero,
    mul_comm (exp (-1)) 3]

theorem wgN0_radG_integral_mid {r₀ : ℝ} (hr₀ : r₀ ∈ Icc (1 : ℝ) (exp 1)) :
    ∫ s in r₀..3, radG wgN0 3 1 s =
      √((3 * exp (-1)) ^ 2 - 1) - Real.arccos (exp 1 / 3) := by
  have hcE := rhoE_continuous (by norm_num : (0 : ℝ) ≤ 3) wgN0_continuous.continuousOn
  have hGc0 : ContinuousOn (radG wgN0 3 1) (Ioi 0) :=
    (((hcE.pow 2).sub continuous_const).sqrt.continuousOn).div continuousOn_id fun x hx => hx.ne'
  have hi1 : IntervalIntegrable (radG wgN0 3 1) volume r₀ (exp 1) :=
    (hGc0.mono fun x hx => by
      rw [uIcc_of_le hr₀.2] at hx; exact zero_lt_one.trans_le (hr₀.1.trans hx.1)).intervalIntegrable
  have hi2 : IntervalIntegrable (radG wgN0 3 1) volume (exp 1) 3 :=
    (hGc0.mono fun x hx => by
      rw [uIcc_of_le e_lt_three.le] at hx; exact (exp_pos 1).trans_le hx.1).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hzero : ∫ s in r₀..(exp 1), radG wgN0 3 1 s = 0 := by
    have heq : ∫ s in r₀..(exp 1), radG wgN0 3 1 s = ∫ _ in r₀..(exp 1), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hr₀.2] at hs
      have hsI : s ∈ Icc (0 : ℝ) 3 :=
        ⟨(zero_le_one.trans hr₀.1).trans hs.1, hs.2.trans e_lt_three.le⟩
      rw [radG, rhoE_eq hsI, rho_wgN0_mid (hr₀.1.trans hs.1) hs.2]; simp
    rw [heq]; simp
  have hout := wgN0_radG_integral_outer ⟨le_rfl, e_lt_three.le⟩
  have hmul : exp (-1) * exp 1 = 1 := by rw [Real.exp_neg, inv_mul_cancel₀ (exp_pos 1).ne']
  rw [hmul, one_pow, one_mul] at hout
  have h1P : (1 : ℝ) / (3 * exp (-1)) = exp 1 / 3 := by
    rw [Real.exp_neg]; field_simp [(exp_pos 1).ne']
  rw [hzero, zero_add, hout, h1P]

theorem wgN0_radG_integral_inner {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    ∫ s in q..3, radG wgN0 3 q s =
      √(1 - q ^ 2) + √((3 * exp (-1)) ^ 2 - q ^ 2) - q * Real.arccos (q / (3 * exp (-1))) := by
  have hcE := rhoE_continuous (by norm_num : (0 : ℝ) ≤ 3) wgN0_continuous.continuousOn
  have hGc0 : ContinuousOn (radG wgN0 3 q) (Ioi 0) :=
    (((hcE.pow 2).sub continuous_const).sqrt.continuousOn).div continuousOn_id fun x hx => hx.ne'
  have hi1 : IntervalIntegrable (radG wgN0 3 q) volume q 1 :=
    (hGc0.mono fun x hx => by
      rw [uIcc_of_le hq.2.le] at hx; exact hq.1.trans_le hx.1).intervalIntegrable
  have hi2 : IntervalIntegrable (radG wgN0 3 q) volume 1 (exp 1) :=
    (hGc0.mono fun x hx => by
      rw [uIcc_of_le one_lt_e.le] at hx; exact zero_lt_one.trans_le hx.1).intervalIntegrable
  have hi3 : IntervalIntegrable (radG wgN0 3 q) volume (exp 1) 3 :=
    (hGc0.mono fun x hx => by
      rw [uIcc_of_le e_lt_three.le] at hx; exact (exp_pos 1).trans_le hx.1).intervalIntegrable
  have hsplit : ∫ s in q..3, radG wgN0 3 q s =
      (∫ s in q..1, radG wgN0 3 q s) + (∫ s in (1 : ℝ)..(exp 1), radG wgN0 3 q s) +
        (∫ s in (exp 1)..3, radG wgN0 3 q s) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
  have hI1 : ∫ s in q..1, radG wgN0 3 q s = √(1 - q ^ 2) - q * Real.arccos q := by
    have heq : ∫ s in q..1, radG wgN0 3 q s = ∫ s in q..1, √((1 * s) ^ 2 - q ^ 2) / s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hq.2.le] at hs
      have hsI : s ∈ Icc (0 : ℝ) 3 := ⟨(hq.1.le.trans hs.1), hs.2.trans (by norm_num)⟩
      rw [radG, rhoE_eq hsI, rho_wgN0_le_one hs.2, one_mul]
    rw [heq, wgAntideriv_integral one_pos hq.1 (by linarith) hq.2.le]
    unfold wgAntideriv
    rw [one_mul, one_mul, one_pow, div_one, sub_self, sqrt_zero, div_self hq.1.ne',
      Real.arccos_one, mul_zero, sub_zero, sub_zero]
  have hI2 : ∫ s in (1 : ℝ)..(exp 1), radG wgN0 3 q s = √(1 - q ^ 2) := by
    have heq : ∫ s in (1 : ℝ)..(exp 1), radG wgN0 3 q s =
        ∫ s in (1 : ℝ)..(exp 1), √(1 - q ^ 2) * s⁻¹ := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le one_lt_e.le] at hs
      have hsI : s ∈ Icc (0 : ℝ) 3 := ⟨zero_le_one.trans hs.1, hs.2.trans e_lt_three.le⟩
      rw [radG, rhoE_eq hsI, rho_wgN0_mid hs.1 hs.2, one_pow, div_eq_mul_inv]
    rw [heq, intervalIntegral.integral_const_mul, integral_inv_of_pos one_pos (exp_pos 1),
      div_one, Real.log_exp, mul_one]
  have hI3 : ∫ s in (exp 1)..3, radG wgN0 3 q s =
      (√((3 * exp (-1)) ^ 2 - q ^ 2) - q * Real.arccos (q / (3 * exp (-1)))) -
        (√(1 - q ^ 2) - q * Real.arccos q) := by
    have heq : ∫ s in (exp 1)..3, radG wgN0 3 q s =
        ∫ s in (exp 1)..3, √((exp (-1) * s) ^ 2 - q ^ 2) / s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le e_lt_three.le] at hs
      have hsI : s ∈ Icc (0 : ℝ) 3 := ⟨(exp_pos 1).le.trans hs.1, hs.2⟩
      rw [radG, rhoE_eq hsI, rho_wgN0_ge_e hs.1]
    have hmul : exp (-1) * exp 1 = 1 := by rw [Real.exp_neg, inv_mul_cancel₀ (exp_pos 1).ne']
    rw [heq, wgAntideriv_integral (exp_pos _) hq.1 (by rw [hmul]; exact hq.2.le) e_lt_three.le]
    unfold wgAntideriv
    rw [hmul, one_pow, div_one, mul_comm (exp (-1)) 3]
  rw [hsplit, hI1, hI2, hI3]; ring

theorem wgN0_inner_lower_bound {q θ : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hθ : θ ∈ Icc (0 : ℝ) π) :
    2 * (√((3 * exp (-1)) ^ 2 - 1) - Real.arccos (exp 1 / 3)) + θ ≤
      2 * (√(1 - q ^ 2) + √((3 * exp (-1)) ^ 2 - q ^ 2) -
        q * Real.arccos (q / (3 * exp (-1)))) + q * θ := by
  set P : ℝ := 3 * exp (-1) with hPdef
  have hP1 : 1 < P := by
    rw [hPdef, Real.exp_neg, ← div_eq_mul_inv, one_lt_div (exp_pos 1)]
    exact e_lt_three
  have hP0 : 0 < P := zero_lt_one.trans hP1
  have h1P : 1 / P = exp 1 / 3 := by
    rw [hPdef, Real.exp_neg]; field_simp [(exp_pos 1).ne']
  let g : ℝ → ℝ := fun x => 2 * x / √(1 - x ^ 2) + 2 * Real.arccos (x / P)
  have hg_gt_pi : ∀ x ∈ Ioo (0 : ℝ) 1, π < g x := by
    intro x hx
    have hg_cont : ContinuousOn g (Icc 0 x) := by
      refine (continuousOn_const.mul continuousOn_id |>.div
        ((continuousOn_const.sub (continuousOn_id.pow 2)).sqrt) fun t ht => ?_).add
        (continuousOn_const.mul (Real.continuous_arccos.comp_continuousOn
          (continuousOn_id.div_const P)))
      have ht1 : t < 1 := ht.2.trans_lt hx.2
      have hsq : 0 < 1 - t ^ 2 := by nlinarith [ht.1]
      exact (sqrt_pos.2 hsq).ne'
    have hg_deriv : ∀ t ∈ Ioo 0 x,
        HasDerivAt g (2 / ((1 - t ^ 2) * √(1 - t ^ 2)) - 2 / √(P ^ 2 - t ^ 2)) t := by
      intro t ht
      have ht1 : t < 1 := ht.2.trans hx.2
      have htP : t < P := ht1.trans hP1
      have hsq1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1]
      have hsqP : 0 < P ^ 2 - t ^ 2 := by nlinarith [ht.1]
      have hrt1 : 0 < √(1 - t ^ 2) := sqrt_pos.2 hsq1
      have hrtP : 0 < √(P ^ 2 - t ^ 2) := sqrt_pos.2 hsqP
      have hd_rt1 : HasDerivAt (fun u => √(1 - u ^ 2)) (-(t / √(1 - t ^ 2))) t := by
        have h1 := ((hasDerivAt_pow 2 t).const_sub (1 : ℝ)).sqrt hsq1.ne'
        convert h1 using 1; push_cast; field_simp [hrt1.ne']
      have hd1 : HasDerivAt (fun u => 2 * u / √(1 - u ^ 2))
          (2 / ((1 - t ^ 2) * √(1 - t ^ 2))) t := by
        have h1 := ((hasDerivAt_id' t).const_mul 2).div hd_rt1 hrt1.ne'
        convert h1 using 1
        have hs1 : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := sq_sqrt hsq1.le
        field_simp [hsq1.ne', hrt1.ne']
        rw [hs1]; ring
      have hfrac_lt : t / P < 1 := (div_lt_one hP0).2 htP
      have hfrac_pos : 0 < t / P := div_pos ht.1 hP0
      have hd2 : HasDerivAt (fun u => 2 * Real.arccos (u / P)) (-(2 / √(P ^ 2 - t ^ 2))) t := by
        have harc := Real.hasDerivAt_arccos (x := t / P) (by linarith) hfrac_lt.ne
        have h1 := (harc.comp t ((hasDerivAt_id' t).div_const P)).const_mul 2
        have hval : -(2 / √(P ^ 2 - t ^ 2)) =
            2 * (-(1 / √(1 - (t / P) ^ 2)) * (1 / P)) := by
          have e1 : 1 - (t / P) ^ 2 = (√(P ^ 2 - t ^ 2) / P) ^ 2 := by
            rw [div_pow, div_pow, sq_sqrt hsqP.le]; field_simp [hP0.ne']
          rw [e1, sqrt_sq (by positivity)]
          field_simp [hP0.ne', hrtP.ne']
        rw [hval]; exact h1
      have hsum : HasDerivAt g (2 / ((1 - t ^ 2) * √(1 - t ^ 2)) + -(2 / √(P ^ 2 - t ^ 2))) t :=
        hd1.add hd2
      rwa [← sub_eq_add_neg] at hsum
    have hg_mono : StrictMonoOn g (Icc 0 x) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos
        (f' := fun t => 2 / ((1 - t ^ 2) * √(1 - t ^ 2)) - 2 / √(P ^ 2 - t ^ 2))
        (convex_Icc 0 x) hg_cont ?_ ?_
      · intro t ht; rw [interior_Icc] at ht; exact (hg_deriv t ht).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht1 : t < 1 := ht.2.trans hx.2
        have hsq1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1]
        have hsq1_lt : 1 - t ^ 2 < 1 := by nlinarith [ht.1]
        have hsqP : 1 - t ^ 2 < P ^ 2 - t ^ 2 := by nlinarith [hP1]
        have hrt1 : 0 < √(1 - t ^ 2) := sqrt_pos.2 hsq1
        have hrt_lt : √(1 - t ^ 2) < √(P ^ 2 - t ^ 2) := sqrt_lt_sqrt hsq1.le hsqP
        have hprod_lt : (1 - t ^ 2) * √(1 - t ^ 2) < √(P ^ 2 - t ^ 2) := by
          calc (1 - t ^ 2) * √(1 - t ^ 2) < 1 * √(1 - t ^ 2) :=
                mul_lt_mul_of_pos_right hsq1_lt hrt1
            _ = √(1 - t ^ 2) := one_mul _
            _ < √(P ^ 2 - t ^ 2) := hrt_lt
        exact sub_pos.2 (div_lt_div_of_pos_left two_pos (by positivity) hprod_lt)
    have hg0 : g 0 = π := by simp [g, Real.arccos_zero]; ring
    rw [← hg0]
    exact hg_mono ⟨le_rfl, hx.1.le⟩ ⟨hx.1.le, le_rfl⟩ hx.1
  let Φ : ℝ → ℝ := fun x =>
    2 * (√(1 - x ^ 2) + √(P ^ 2 - x ^ 2) - x * Real.arccos (x / P)) + x * θ
  have hΦ_cont : ContinuousOn Φ (Icc 0 1) := by
    unfold Φ
    refine (continuousOn_const.mul (((continuousOn_const.sub (continuousOn_id.pow 2)).sqrt.add
      ((continuousOn_const.sub (continuousOn_id.pow 2)).sqrt)).sub
      (continuousOn_id.mul (Real.continuous_arccos.comp_continuousOn
        (continuousOn_id.div_const P))))).add (continuousOn_id.mul continuousOn_const)
  have hΦ_anti : AntitoneOn Φ (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hΦ_cont ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      have hxP : x < P := hx.2.trans hP1
      have hsq1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hsqP : 0 < P ^ 2 - x ^ 2 := by nlinarith [hx.1, hxP]
      have hfrac_lt : x / P < 1 := (div_lt_one hP0).2 hxP
      have hfrac_pos : 0 < x / P := div_pos hx.1 hP0
      have hd1 := ((hasDerivAt_pow 2 x).const_sub (1 : ℝ)).sqrt hsq1.ne'
      have hd2 := ((hasDerivAt_pow 2 x).const_sub (P ^ 2)).sqrt hsqP.ne'
      have hd3 := (hasDerivAt_id' x).mul
        ((Real.hasDerivAt_arccos (by linarith) hfrac_lt.ne).comp x ((hasDerivAt_id' x).div_const P))
      exact (((((hd1.add hd2).sub hd3).const_mul 2).add
        ((hasDerivAt_id' x).mul_const θ)).differentiableAt).differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxP : x < P := hx.2.trans hP1
      have hsq1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hsqP : 0 < P ^ 2 - x ^ 2 := by nlinarith [hx.1, hxP]
      have hrt1 : 0 < √(1 - x ^ 2) := sqrt_pos.2 hsq1
      have hrtP : 0 < √(P ^ 2 - x ^ 2) := sqrt_pos.2 hsqP
      have hfrac_lt : x / P < 1 := (div_lt_one hP0).2 hxP
      have hfrac_pos : 0 < x / P := div_pos hx.1 hP0
      have hd1 : HasDerivAt (fun u => √(1 - u ^ 2)) (-(x / √(1 - x ^ 2))) x := by
        have h1 := ((hasDerivAt_pow 2 x).const_sub (1 : ℝ)).sqrt hsq1.ne'
        convert h1 using 1; push_cast; field_simp [hrt1.ne']
      have hd2 : HasDerivAt (fun u => √(P ^ 2 - u ^ 2)) (-(x / √(P ^ 2 - x ^ 2))) x := by
        have h1 := ((hasDerivAt_pow 2 x).const_sub (P ^ 2)).sqrt hsqP.ne'
        convert h1 using 1; push_cast; field_simp [hrtP.ne']
      have hd3 : HasDerivAt (fun u => u * Real.arccos (u / P))
          (Real.arccos (x / P) - x / √(P ^ 2 - x ^ 2)) x := by
        have harc := Real.hasDerivAt_arccos (x := x / P) (by linarith) hfrac_lt.ne
        have h1 := (hasDerivAt_id' x).mul (harc.comp x ((hasDerivAt_id' x).div_const P))
        have hval : Real.arccos (x / P) - x / √(P ^ 2 - x ^ 2) =
            1 * Real.arccos (x / P) + x * (-(1 / √(1 - (x / P) ^ 2)) * (1 / P)) := by
          have e1 : 1 - (x / P) ^ 2 = (√(P ^ 2 - x ^ 2) / P) ^ 2 := by
            rw [div_pow, div_pow, sq_sqrt hsqP.le]; field_simp [hP0.ne']
          rw [e1, sqrt_sq (by positivity)]
          field_simp [hP0.ne', hrtP.ne']
          ring
        rw [hval]; exact h1
      have hdΦ : HasDerivAt Φ (θ - g x) x := by
        have h1 := (((hd1.add hd2).sub hd3).const_mul 2).add ((hasDerivAt_id' x).mul_const θ)
        convert h1 using 1
        dsimp only [g]; ring
      rw [hdΦ.deriv]
      linarith [hg_gt_pi x hx, hθ.2]
  have h1 := hΦ_anti ⟨hq.1.le, hq.2.le⟩ ⟨zero_le_one, le_rfl⟩ hq.2.le
  dsimp only [Φ] at h1
  rw [one_pow, sub_self, sqrt_zero, zero_add, one_mul, one_mul, h1P] at h1
  exact h1

theorem wgN0_outer_lower_bound {p θ : ℝ} (hp : p ∈ Icc (1 : ℝ) (3 * exp (-1)))
    (hθ : 2 * Real.arccos (exp 1 / 3) ≤ θ) :
    2 * (√((3 * exp (-1)) ^ 2 - 1) - Real.arccos (exp 1 / 3)) + θ ≤
      2 * (√((3 * exp (-1)) ^ 2 - p ^ 2) - p * Real.arccos (p / (3 * exp (-1)))) + p * θ := by
  set P : ℝ := 3 * exp (-1) with hPdef
  have hP1 : 1 < P := by
    rw [hPdef, Real.exp_neg, ← div_eq_mul_inv, one_lt_div (exp_pos 1)]
    exact e_lt_three
  have hP0 : 0 < P := zero_lt_one.trans hP1
  have h1P : 1 / P = exp 1 / 3 := by
    rw [hPdef, Real.exp_neg]; field_simp [(exp_pos 1).ne']
  let Ψ : ℝ → ℝ := fun x => 2 * (√(P ^ 2 - x ^ 2) - x * Real.arccos (x / P)) + x * θ
  have hΨ_cont : ContinuousOn Ψ (Icc 1 P) := by
    unfold Ψ
    refine (continuousOn_const.mul ((continuousOn_const.sub (continuousOn_id.pow 2)).sqrt.sub
      (continuousOn_id.mul (Real.continuous_arccos.comp_continuousOn
        (continuousOn_id.div_const P))))).add (continuousOn_id.mul continuousOn_const)
  have hΨ_mono : MonotoneOn Ψ (Icc 1 P) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 1 P) hΨ_cont ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := zero_lt_one.trans hx.1
      have hsqP : 0 < P ^ 2 - x ^ 2 := by nlinarith [hx.2]
      have hfrac_lt : x / P < 1 := (div_lt_one hP0).2 hx.2
      have hfrac_pos : 0 < x / P := div_pos hx0 hP0
      have hd1 := ((hasDerivAt_pow 2 x).const_sub (P ^ 2)).sqrt hsqP.ne'
      have hd2 := (hasDerivAt_id' x).mul
        ((Real.hasDerivAt_arccos (by linarith) hfrac_lt.ne).comp x ((hasDerivAt_id' x).div_const P))
      exact ((((hd1.sub hd2).const_mul 2).add
        ((hasDerivAt_id' x).mul_const θ)).differentiableAt).differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := zero_lt_one.trans hx.1
      have hsqP : 0 < P ^ 2 - x ^ 2 := by nlinarith [hx.2]
      have hrtP : 0 < √(P ^ 2 - x ^ 2) := sqrt_pos.2 hsqP
      have hfrac_lt : x / P < 1 := (div_lt_one hP0).2 hx.2
      have hfrac_pos : 0 < x / P := div_pos hx0 hP0
      have hd1 : HasDerivAt (fun u => √(P ^ 2 - u ^ 2)) (-(x / √(P ^ 2 - x ^ 2))) x := by
        have h1 := ((hasDerivAt_pow 2 x).const_sub (P ^ 2)).sqrt hsqP.ne'
        convert h1 using 1; push_cast; field_simp [hrtP.ne']
      have hd2 : HasDerivAt (fun u => u * Real.arccos (u / P))
          (Real.arccos (x / P) - x / √(P ^ 2 - x ^ 2)) x := by
        have harc := Real.hasDerivAt_arccos (x := x / P) (by linarith) hfrac_lt.ne
        have h1 := (hasDerivAt_id' x).mul (harc.comp x ((hasDerivAt_id' x).div_const P))
        have hval : Real.arccos (x / P) - x / √(P ^ 2 - x ^ 2) =
            1 * Real.arccos (x / P) + x * (-(1 / √(1 - (x / P) ^ 2)) * (1 / P)) := by
          have e1 : 1 - (x / P) ^ 2 = (√(P ^ 2 - x ^ 2) / P) ^ 2 := by
            rw [div_pow, div_pow, sq_sqrt hsqP.le]; field_simp [hP0.ne']
          rw [e1, sqrt_sq (by positivity)]
          field_simp [hP0.ne', hrtP.ne']
          ring
        rw [hval]; exact h1
      have hdΨ : HasDerivAt Ψ (θ - 2 * Real.arccos (x / P)) x := by
        have h1 := ((hd1.sub hd2).const_mul 2).add ((hasDerivAt_id' x).mul_const θ)
        convert h1 using 1; ring
      rw [hdΨ.deriv]
      have harc_le : Real.arccos (x / P) ≤ Real.arccos (1 / P) :=
        Real.antitone_arccos (div_le_div_of_nonneg_right hx.1.le hP0.le)
      rw [h1P] at harc_le
      linarith
  have h1 := hΨ_mono ⟨le_rfl, hP1.le⟩ hp hp.1
  dsimp only [Ψ] at h1
  rw [one_pow, one_mul, one_mul, h1P] at h1
  exact h1

theorem wgN0_origin_lower_bound {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) π) :
    wgDistOfAngle θ ≤ 2 * ∫ r in (0 : ℝ)..3, wgN0 r := by
  have hint_wg : 2 * ∫ r in (0 : ℝ)..3, wgN0 r = 2 + 6 * exp (-1) := by
    have hi01 : IntervalIntegrable wgN0 volume 0 1 :=
      wgN0_continuous.continuousOn.intervalIntegrable_of_Icc zero_le_one
    have hi1e : IntervalIntegrable wgN0 volume 1 (exp 1) :=
      wgN0_continuous.continuousOn.intervalIntegrable_of_Icc one_lt_e.le
    have hie3 : IntervalIntegrable wgN0 volume (exp 1) 3 :=
      wgN0_continuous.continuousOn.intervalIntegrable_of_Icc e_lt_three.le
    have hsplit : ∫ r in (0 : ℝ)..3, wgN0 r =
        (∫ r in (0 : ℝ)..1, wgN0 r) + (∫ r in (1 : ℝ)..(exp 1), wgN0 r) +
          (∫ r in (exp 1)..3, wgN0 r) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hi01 hi1e,
        intervalIntegral.integral_add_adjacent_intervals (hi01.trans hi1e) hie3]
    have hI1 : ∫ r in (0 : ℝ)..1, wgN0 r = 1 := by
      have heq : ∫ r in (0 : ℝ)..1, wgN0 r = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le zero_le_one] at hr
        unfold wgN0 wgN
        rw [ite_eq_left (hr.2.trans one_lt_e.le), max_eq_right hr.2]; norm_num
      rw [heq]; simp
    have hI2 : ∫ r in (1 : ℝ)..(exp 1), wgN0 r = 1 := by
      have heq : ∫ r in (1 : ℝ)..(exp 1), wgN0 r = ∫ r in (1 : ℝ)..(exp 1), r⁻¹ := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le one_lt_e.le] at hr
        unfold wgN0 wgN
        rw [ite_eq_left hr.2, max_eq_left hr.1, add_zero, one_div]
      rw [heq, integral_inv_of_pos one_pos (exp_pos 1), div_one, Real.log_exp]
    have hI3 : ∫ r in (exp 1)..3, wgN0 r = 3 * exp (-1) - 1 := by
      have heq : ∫ r in (exp 1)..3, wgN0 r = ∫ _ in (exp 1)..3, exp (-1) := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le e_lt_three.le] at hr
        exact wgN_eq_exp_neg_one_of_ge_e rfl hr.1
      rw [heq, intervalIntegral.integral_const, smul_eq_mul, sub_mul, Real.exp_neg,
        mul_inv_cancel₀ (exp_pos 1).ne']
    rw [hsplit, hI1, hI2, hI3]; ring
  rw [hint_wg]
  have he_gt : (2.718 : ℝ) < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
  have he_lt : exp 1 < 2.719 := lt_trans exp_one_lt_d9 (by norm_num)
  have hP_lt : 3 * exp (-1) < 1.11 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos 1)]; linarith
  have hP_gt : 1.103 < 3 * exp (-1) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (exp_pos 1)]; linarith
  have hpi : π < 3.15 := Real.pi_lt_d2
  have hrt_le : √((3 * exp (-1)) ^ 2 - 1) ≤ 1 / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have hP0 : 0 < 3 * exp (-1) := by positivity
    nlinarith
  have harc_nn : 0 ≤ Real.arccos (exp 1 / 3) := Real.arccos_nonneg _
  unfold wgDistOfAngle
  split_ifs with hle
  · have hsin : Real.sin (θ / 2) ≤ 1 := Real.sin_le_one _
    have hP0 : 0 ≤ 3 * exp (-1) := by positivity
    nlinarith
  · linarith [hθ.2]

omit [CompleteSpace V] in
theorem chord_norm_eq_six_sin {x y : V} (hx : ‖x‖ = 3) (hy : ‖y‖ = 3) :
    ‖y - x‖ = 6 * Real.sin (angle x y / 2) := by
  have hθ0 : 0 ≤ angle x y / 2 := by linarith [angle_nonneg x y]
  have hθπ : angle x y / 2 ≤ π / 2 := by linarith [angle_le_pi x y]
  have hsin0 : 0 ≤ Real.sin (angle x y / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [pi_pos])
  have hcos : inner ℝ x y = 9 * Real.cos (angle x y) := by
    have h1 := cos_angle x y
    rw [hx, hy] at h1
    rw [h1]; field_simp; ring
  have hcos2 : Real.cos (angle x y) = 1 - 2 * Real.sin (angle x y / 2) ^ 2 := by
    have h := Real.cos_two_mul (angle x y / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h
    linarith [Real.sin_sq_add_cos_sq (angle x y / 2)]
  have hsq : ‖y - x‖ ^ 2 = (6 * Real.sin (angle x y / 2)) ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm, hcos, hx, hy, hcos2]; ring
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- **Unified lower bound for all `C¹` curves in `B_3` for any waveguide `wgN b`.** -/
theorem wgDistOfAngle_le_radialLen {b : ℝ → ℝ} {x y : V}
    (hbc : Continuous b) (hb1 : b 1 = 0) (hb : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t)
    (hx : ‖x‖ = 3) (hy : ‖y‖ = 3) (c : AdmissibleRadialCurve 3 x y) :
    wgDistOfAngle (angle x y) ≤ radialLen (wgN b) c.γ c.γ' := by
  have hγc : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hNc : ContinuousOn (fun t => ‖c.γ t‖) (Icc 0 1) := hγc.norm
  have hle_wgN0 : radialLen wgN0 c.γ c.γ' ≤ radialLen (wgN b) c.γ c.γ' := by
    unfold radialLen
    have hi0 : IntervalIntegrable (fun t => wgN0 ‖c.γ t‖ * ‖c.γ' t‖) volume 0 1 :=
      ((wgN0_continuous.continuousOn.comp hNc (mapsTo_univ _ _)).mul
        c.cont_deriv.norm).intervalIntegrable_of_Icc zero_le_one
    have hib : IntervalIntegrable (fun t => wgN b ‖c.γ t‖ * ‖c.γ' t‖) volume 0 1 :=
      (((wgN_continuous hbc hb1).continuousOn.comp hNc (mapsTo_univ _ _)).mul
        c.cont_deriv.norm).intervalIntegrable_of_Icc zero_le_one
    exact intervalIntegral.integral_mono_on zero_le_one hi0 hib fun t _ =>
      mul_le_mul_of_nonneg_right (wgN0_le_wgN hb ‖c.γ t‖) (norm_nonneg _)
  refine le_trans ?_ hle_wgN0
  by_cases hsmall : angle x y ≤ 2 * Real.arccos (exp 1 / 3)
  · -- Small-angle case: direct Euclidean length lower bound via `exp (-1) ≤ wgN0`
    unfold wgDistOfAngle
    rw [ite_eq_left hsmall]
    have hftc : ∫ t in (0 : ℝ)..1, c.γ' t = y - x := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hγc
        (fun t ht => ((c.hasDeriv t (Ioo_subset_Icc_self ht)).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
        (c.cont_deriv.intervalIntegrable_of_Icc zero_le_one)
      rwa [c.start_eq, c.end_eq] at h1
    have hlen_ge : ‖y - x‖ ≤ ∫ t in (0 : ℝ)..1, ‖c.γ' t‖ := by
      rw [← hftc]; exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    have hmon : exp (-1) * ∫ t in (0 : ℝ)..1, ‖c.γ' t‖ ≤ radialLen wgN0 c.γ c.γ' := by
      rw [radialLen, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one
        ((c.cont_deriv.norm.intervalIntegrable_of_Icc zero_le_one).const_mul _)
        (((wgN0_continuous.continuousOn.comp hNc (mapsTo_univ _ _)).mul
          c.cont_deriv.norm).intervalIntegrable_of_Icc zero_le_one)
        fun t _ => mul_le_mul_of_nonneg_right exp_neg_one_le_wgN0 (norm_nonneg _)
    calc 2 * (3 * exp (-1)) * Real.sin (angle x y / 2)
        = exp (-1) * (6 * Real.sin (angle x y / 2)) := by ring
      _ = exp (-1) * ‖y - x‖ := by rw [chord_norm_eq_six_sin hx hy]
      _ ≤ exp (-1) * ∫ t in (0 : ℝ)..1, ‖c.γ' t‖ :=
          mul_le_mul_of_nonneg_left hlen_ge (exp_pos _).le
      _ ≤ radialLen wgN0 c.γ c.γ' := hmon
  · -- Large-angle case (`angle x y > 2 arccos(e / 3)`)
    have hgt : 2 * Real.arccos (exp 1 / 3) < angle x y := lt_of_not_ge hsmall
    by_cases hhit : ∃ t₀ ∈ Icc (0 : ℝ) 1, c.γ t₀ = 0
    · exact (wgN0_origin_lower_bound ⟨angle_nonneg x y, angle_le_pi x y⟩).trans
        (radialLen_ge_of_origin (by norm_num) wgN0_continuous.continuousOn
          (fun r _ => (wgN_pos (fun _ _ => le_rfl) r).le) hx hy c hhit)
    · push Not at hhit
      obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 zero_le_one⟩ hNc
      set r₀ := ‖c.γ t₀‖ with hr₀def
      have hr₀0 : 0 < r₀ := norm_pos_iff.2 (hhit t₀ ht₀)
      have hr₀3 : r₀ ≤ 3 := c.in_ball t₀ ht₀
      unfold wgDistOfAngle
      rw [ite_eq_right hsmall]
      rcases lt_or_ge r₀ 1 with hr₀1 | hr₀1
      · -- `r₀ ∈ (0, 1)`
        have hpol := radialLen_ge_of_rho_ge (n := wgN0) (R := 3) (p := r₀) (by norm_num)
          wgN0_continuous.continuousOn hr₀0 c.hasDeriv c.cont_deriv hhit c.in_ball
          (by rw [c.start_eq, hx]) (by rw [c.end_eq, hy]) ht₀ (fun t ht => hmin ht)
          fun r hr => by
            have := rho_wgN0_ge_of_ge hr₀0.le hr.1
            rwa [rho_wgN0_le_one hr₀1.le] at this
        rw [c.start_eq, c.end_eq, ← hr₀def, wgN0_radG_integral_inner ⟨hr₀0, hr₀1⟩] at hpol
        exact (wgN0_inner_lower_bound ⟨hr₀0, hr₀1⟩ ⟨angle_nonneg x y, angle_le_pi x y⟩).trans hpol
      · rcases le_or_gt r₀ (exp 1) with hr₀e | hr₀e
        · -- `r₀ ∈ [1, e]`
          have hpol := radialLen_ge_of_rho_ge (n := wgN0) (R := 3) (p := 1) (by norm_num)
            wgN0_continuous.continuousOn one_pos c.hasDeriv c.cont_deriv hhit c.in_ball
            (by rw [c.start_eq, hx]) (by rw [c.end_eq, hy]) ht₀ (fun t ht => hmin ht)
            fun r hr => by
              have := rho_wgN0_ge_of_ge (zero_le_one.trans hr₀1) hr.1
              rwa [rho_wgN0_mid hr₀1 hr₀e] at this
          rw [c.start_eq, c.end_eq, ← hr₀def, wgN0_radG_integral_mid ⟨hr₀1, hr₀e⟩, one_mul] at hpol
          exact hpol
        · -- `r₀ ∈ (e, 3]`
          set p := exp (-1) * r₀
          have hp1 : 1 < p := calc
            (1 : ℝ) = exp (-1) * exp 1 := by
              rw [Real.exp_neg, inv_mul_cancel₀ (exp_pos 1).ne']
            _ < p := mul_lt_mul_of_pos_left hr₀e (exp_pos _)
          have hpP : p ≤ 3 * exp (-1) := by
            rw [mul_comm (3 : ℝ)]; exact mul_le_mul_of_nonneg_left hr₀3 (exp_pos _).le
          have hpol := radialLen_ge_of_rho_ge (n := wgN0) (R := 3) (p := p) (by norm_num)
            wgN0_continuous.continuousOn (zero_lt_one.trans hp1) c.hasDeriv c.cont_deriv hhit
            c.in_ball (by rw [c.start_eq, hx]) (by rw [c.end_eq, hy]) ht₀ (fun t ht => hmin ht)
            fun r hr => by
              have := rho_wgN0_ge_of_ge ((exp_pos 1).le.trans hr₀e.le) hr.1
              rwa [rho_wgN0_ge_e hr₀e.le] at this
          rw [c.start_eq, c.end_eq, ← hr₀def, wgN0_radG_integral_outer ⟨hr₀e.le, hr₀3⟩] at hpol
          exact (wgN0_outer_lower_bound ⟨hp1.le, hpP⟩ hgt.le).trans hpol

/-! ## Section 3: Explicit `C¹` upper-bound curves (outer chord & head wave) -/

/-- Any two points on `S²_3 ⊂ ℝ³` with `angle x y > 0` lie in the plane of an orthonormal pair
`(e₁, e₂)` at angles `-(angle x y / 2)` and `+(angle x y / 2)`. -/
theorem exists_orthonormal_pair_sphere_3D {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ = 3) (hy : ‖y‖ = 3) (hang0 : 0 < angle x y) :
    ∃ e₁ e₂ : EuclideanSpace ℝ (Fin 3), ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ inner ℝ e₁ e₂ = 0 ∧
      x = (3 : ℝ) • (Real.cos (-(angle x y / 2)) • e₁ + Real.sin (-(angle x y / 2)) • e₂) ∧
      y = (3 : ℝ) • (Real.cos (angle x y / 2) • e₁ + Real.sin (angle x y / 2) • e₂) := by
  rcases lt_or_eq_of_le (angle_le_pi x y) with hlt | heq
  · exact exists_orthonormal_span_of_angle (Φ := angle x y / 2) (by norm_num) hx hy
      ⟨by linarith, by linarith⟩ (by ring)
  · -- Antipodal case `angle x y = π`, so `y = -x`
    have hyx : y = -x := by
      have hcos := cos_angle x y
      rw [heq, Real.cos_pi, hx, hy] at hcos
      have hin : inner ℝ x y = -9 := by
        have h1 : inner ℝ x y / (3 * 3) = -1 := hcos.symm
        linarith [(div_eq_iff (by norm_num : (3 : ℝ) * 3 ≠ 0)).1 h1]
      have hsq : ‖x + y‖ ^ 2 = 0 := by rw [norm_add_sq_real, hx, hy, hin]; ring
      have h0 : x + y = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)
      exact eq_neg_of_add_eq_zero_right h0
    set u : EuclideanSpace ℝ (Fin 3) := (3 : ℝ)⁻¹ • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hx]; norm_num
    have hsum : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
      have h1 : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u i‖ ^ 2 := EuclideanSpace.norm_sq_eq u
      rw [hu, one_pow, Fin.sum_univ_three] at h1
      simpa only [Real.norm_eq_abs, sq_abs] using h1.symm
    have hex : ∃ i : Fin 3, u i ^ 2 < 1 := by
      by_contra h; push Not at h
      linarith [h 0, h 1, h 2]
    obtain ⟨i, hi⟩ := hex
    set b_i : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
    have hbi : ‖b_i‖ = 1 := by simp [b_i]
    have hbiu : inner ℝ b_i u = u i := by
      simp [b_i, EuclideanSpace.inner_single_left]
    set w := b_i - (u i) • u
    have hwu : inner ℝ w u = 0 := by
      rw [inner_sub_left, inner_smul_left, hbiu, real_inner_self_eq_norm_sq, hu]
      simp only [conj_trivial, one_pow, mul_one, sub_self]
    have hw_sq : ‖w‖ ^ 2 = 1 - u i ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, inner_smul_right, hbi, hu, hbiu, Real.norm_eq_abs]
      simp only [mul_one, sq_abs]; ring
    have hw_pos : 0 < ‖w‖ := by
      have : 0 < ‖w‖ ^ 2 := by linarith
      exact norm_pos_iff.2 fun h => by rw [h, norm_zero] at this; norm_num at this
    set e₁ := ‖w‖⁻¹ • w
    set e₂ := -u
    refine ⟨e₁, e₂, ?_, ?_, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    · rw [norm_neg, hu]
    · rw [inner_smul_left, inner_neg_right, hwu, neg_zero, mul_zero]
    · dsimp only [e₂, u]
      rw [heq, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two,
        zero_smul, zero_add, neg_smul, one_smul, neg_neg, smul_smul]
      norm_num
    · dsimp only [e₂, u]
      rw [heq, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, zero_add, one_smul,
        smul_neg, smul_smul, hyx]
      norm_num

omit [CompleteSpace V] in
/-- **Small-angle upper bound:** for `angle x y ≤ 2 arccos(e / 3)`, the straight chord stays in
`[e, 3]` and attains `wgDistOfAngle (angle x y)`. -/
theorem exists_wg_outer_chord {b : ℝ → ℝ} {x y : V} (hb1 : b 1 = 0)
    (hx : ‖x‖ = 3) (hy : ‖y‖ = 3) (hsmall : angle x y ≤ 2 * Real.arccos (exp 1 / 3)) :
    ∃ c : AdmissibleRadialCurve 3 x y,
      radialLen (wgN b) c.γ c.γ' = wgDistOfAngle (angle x y) := by
  let c := segmentAdmissible (R := 3) hx.le hy.le
  refine ⟨c, ?_⟩
  have hθ0 : 0 ≤ angle x y / 2 := by linarith [angle_nonneg x y]
  have hθπ : angle x y / 2 ≤ π / 2 := by linarith [angle_le_pi x y]
  have hcos_ge : exp 1 / 3 ≤ Real.cos (angle x y / 2) := by
    have h1 := Real.cos_le_cos_of_nonneg_of_le_pi hθ0
      (by linarith [Real.arccos_le_pi (exp 1 / 3)])
      (by linarith : angle x y / 2 ≤ Real.arccos (exp 1 / 3))
    have he_le : exp 1 / 3 ≤ 1 := (div_le_one (by norm_num)).2 e_lt_three.le
    rwa [Real.cos_arccos (by linarith [exp_pos 1]) he_le] at h1
  have hcos_xy : inner ℝ x y = 9 * (2 * Real.cos (angle x y / 2) ^ 2 - 1) := by
    have h1 := cos_angle x y
    rw [hx, hy] at h1
    have h2 : inner ℝ x y = 9 * Real.cos (angle x y) := by rw [h1]; field_simp; ring
    have h3 := Real.cos_two_mul (angle x y / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h3
    rw [h2, h3]
  have hge_e : ∀ t ∈ Icc (0 : ℝ) 1, exp 1 ≤ ‖c.γ t‖ := by
    intro t ht
    have hsq : exp 1 ^ 2 ≤ ‖c.γ t‖ ^ 2 := by
      change exp 1 ^ 2 ≤ ‖(1 - t) • x + t • y‖ ^ 2
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hx, hy, hcos_xy, Real.norm_of_nonneg (sub_nonneg.2 ht.2), Real.norm_of_nonneg ht.1]
      simp only [conj_trivial]
      have hsc : Real.sin (angle x y / 2) ^ 2 = 1 - Real.cos (angle x y / 2) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (angle x y / 2)]
      have hident : ((1 - t) * 3) ^ 2 +
          2 * ((1 - t) * (t * (9 * (2 * Real.cos (angle x y / 2) ^ 2 - 1)))) +
          (t * 3) ^ 2 = 9 * Real.cos (angle x y / 2) ^ 2 +
            9 * (2 * t - 1) ^ 2 * (1 - Real.cos (angle x y / 2) ^ 2) := by ring
      rw [hident]
      have h1 : 0 ≤ 9 * (2 * t - 1) ^ 2 * (1 - Real.cos (angle x y / 2) ^ 2) :=
        mul_nonneg (by positivity) (by rw [← hsc]; positivity)
      have h2 : exp 1 ≤ 3 * Real.cos (angle x y / 2) := by linarith
      have h3 : exp 1 ^ 2 ≤ (3 * Real.cos (angle x y / 2)) ^ 2 :=
        pow_le_pow_left₀ (exp_pos 1).le h2 2
      nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
  unfold radialLen wgDistOfAngle
  rw [ite_eq_left hsmall]
  have hcongr : ∫ t in (0 : ℝ)..1, wgN b ‖c.γ t‖ * ‖c.γ' t‖ =
      ∫ _ in (0 : ℝ)..1, exp (-1) * ‖y - x‖ := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [wgN_eq_exp_neg_one_of_ge_e hb1 (hge_e t ht)]
    rfl
  rw [hcongr, intervalIntegral.integral_const, sub_zero, one_smul, chord_norm_eq_six_sin hx hy]
  ring

omit [CompleteSpace V] in
/-- **Large-angle `C¹` tangent–glide–tangent head wave:** for `2 arccos(e / 3) < angle x y`, builds
an explicit `C¹` curve staying in `[e, 3]` that attains `wgDistOfAngle (angle x y)`. -/
theorem exists_wg_head_wave {b : ℝ → ℝ} {θ : ℝ} {x y e₁ e₂ : V} (hb1 : b 1 = 0)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (hθ : 2 * Real.arccos (exp 1 / 3) < θ) (_hθπ : θ ≤ π)
    (hx_eq : x = (3 : ℝ) • (Real.cos (-(θ / 2)) • e₁ + Real.sin (-(θ / 2)) • e₂))
    (hy_eq : y = (3 : ℝ) • (Real.cos (θ / 2) • e₁ + Real.sin (θ / 2) • e₂)) :
    ∃ c : AdmissibleRadialCurve 3 x y, radialLen (wgN b) c.γ c.γ' = wgDistOfAngle θ := by
  set α₀ := Real.arccos (exp 1 / 3) with hα₀def
  have he_div_pos : 0 < exp 1 / 3 := by positivity
  have he_div_lt : exp 1 / 3 < 1 := (div_lt_one (by norm_num)).2 e_lt_three
  have hL₀sq : 0 < 9 - exp 1 ^ 2 := by nlinarith [exp_pos 1, e_lt_three]
  set L₀ := √(9 - exp 1 ^ 2) with hL₀def
  have hL₀_pos : 0 < L₀ := sqrt_pos.2 hL₀sq
  have hcos_α₀ : Real.cos α₀ = exp 1 / 3 :=
    Real.cos_arccos (by linarith) he_div_lt.le
  have hsin_α₀ : Real.sin α₀ = L₀ / 3 := by
    rw [hα₀def, Real.sin_arccos, show 1 - (exp 1 / 3) ^ 2 = (9 - exp 1 ^ 2) / 9 by ring,
      sqrt_div hL₀sq.le, show √(9 : ℝ) = 3 by norm_num, hL₀def]
  set ϕ₁ := -(θ / 2) + α₀ with hϕ₁def
  set ϕ₂ := θ / 2 - α₀ with hϕ₂def
  have hgap_pos : 0 < θ - 2 * α₀ := by linarith
  set L_arc := exp 1 * (θ - 2 * α₀) with hLarcdef
  have hLarc_pos : 0 < L_arc := mul_pos (exp_pos 1) hgap_pos
  set L_tot := 2 * L₀ + L_arc with hLtotdef
  have hLtot_pos : 0 < L_tot := by linarith
  set u : ℝ → V := fun a => Real.cos a • e₁ + Real.sin a • e₂ with hudef
  set w : ℝ → V := fun a => (-Real.sin a) • e₁ + Real.cos a • e₂ with hwdef
  have he₂₁ : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he₁₂]
  have hu_norm : ∀ a : ℝ, ‖u a‖ = 1 := fun a => by
    have hsq : ‖u a‖ ^ 2 = 1 := by
      rw [hudef, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        he₁, he₂, he₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq a]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have hw_norm : ∀ a : ℝ, ‖w a‖ = 1 := fun a => by
    have hsq : ‖w a‖ ^ 2 = 1 := by
      rw [hwdef, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        he₁, he₂, he₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq a]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have huw_orth : ∀ a : ℝ, inner ℝ (u a) (w a) = 0 := fun a => by
    rw [hudef, hwdef, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₁, he₂, he₁₂, he₂₁]
    simp only [conj_trivial]; ring
  have hnorm_tan : ∀ (a d : ℝ), ‖exp 1 • u a + d • w a‖ ^ 2 = exp 1 ^ 2 + d ^ 2 := fun a d => by
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
      hu_norm, hw_norm, huw_orth, Real.norm_of_nonneg (exp_pos 1).le, Real.norm_eq_abs]
    simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
  have hstart_pt : exp 1 • u ϕ₁ + (-L₀) • w ϕ₁ = x := by
    have hc1 : exp 1 * Real.cos ϕ₁ + (-L₀) * (-Real.sin ϕ₁) = 3 * Real.cos (-(θ / 2)) := by
      have hsub : ϕ₁ - α₀ = -(θ / 2) := by rw [hϕ₁def]; ring
      rw [← hsub, Real.cos_sub, hcos_α₀, hsin_α₀]; ring
    have hs1 : exp 1 * Real.sin ϕ₁ + (-L₀) * Real.cos ϕ₁ = 3 * Real.sin (-(θ / 2)) := by
      have hsub : ϕ₁ - α₀ = -(θ / 2) := by rw [hϕ₁def]; ring
      rw [← hsub, Real.sin_sub, hcos_α₀, hsin_α₀]; ring
    rw [hx_eq, hudef, hwdef]; simp only [smul_add, smul_smul]
    rw [← hc1, ← hs1]; module
  have hend_pt : exp 1 • u ϕ₂ + L₀ • w ϕ₂ = y := by
    have hc2 : exp 1 * Real.cos ϕ₂ + L₀ * (-Real.sin ϕ₂) = 3 * Real.cos (θ / 2) := by
      have hadd : ϕ₂ + α₀ = θ / 2 := by rw [hϕ₂def]; ring
      rw [← hadd, Real.cos_add, hcos_α₀, hsin_α₀]; ring
    have hs2 : exp 1 * Real.sin ϕ₂ + L₀ * Real.cos ϕ₂ = 3 * Real.sin (θ / 2) := by
      have hadd : ϕ₂ + α₀ = θ / 2 := by rw [hϕ₂def]; ring
      rw [← hadd, Real.sin_add, hcos_α₀, hsin_α₀]; ring
    rw [hy_eq, hudef, hwdef]; simp only [smul_add, smul_smul]
    rw [← hc2, ← hs2]; module
  have hϕ_end : ϕ₁ + L_arc / exp 1 = ϕ₂ := by
    rw [hLarcdef, mul_div_cancel_left₀ _ (exp_pos 1).ne', hϕ₁def, hϕ₂def]; ring
  -- Piecewise arc-length curve `η` and velocity `η'` on `[0, L_tot]`
  set η : ℝ → V := fun s =>
    if s ≤ L₀ then exp 1 • u ϕ₁ + (s - L₀) • w ϕ₁
    else if s ≤ L₀ + L_arc then exp 1 • u (ϕ₁ + (s - L₀) / exp 1)
    else exp 1 • u ϕ₂ + (s - (L₀ + L_arc)) • w ϕ₂
  set η' : ℝ → V := fun s =>
    if s ≤ L₀ then w ϕ₁
    else if s ≤ L₀ + L_arc then w (ϕ₁ + (s - L₀) / exp 1)
    else w ϕ₂
  have hη_leg1 : EqOn η (fun s => exp 1 • u ϕ₁ + (s - L₀) • w ϕ₁) (Icc 0 L₀) := fun s hs => by
    dsimp only [η]; rw [ite_eq_left hs.2]
  have hη_leg2 : EqOn η (fun s => exp 1 • u (ϕ₁ + (s - L₀) / exp 1)) (Icc L₀ (L₀ + L_arc)) := by
    intro s hs
    dsimp only [η]
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · rw [ite_eq_left le_rfl, sub_self, zero_div, add_zero, zero_smul, add_zero]
    · rw [ite_eq_right (not_le.2 hgt), ite_eq_left hs.2]
  have hη_leg3 : EqOn η (fun s => exp 1 • u ϕ₂ + (s - (L₀ + L_arc)) • w ϕ₂)
      (Icc (L₀ + L_arc) L_tot) := by
    intro s hs
    dsimp only [η]
    have hgt1 : L₀ < s := (lt_add_of_pos_right L₀ hLarc_pos).trans_le hs.1
    rw [ite_eq_right (not_le.2 hgt1)]
    rcases eq_or_lt_of_le hs.1 with rfl | hgt2
    · rw [ite_eq_left le_rfl, add_sub_cancel_left, hϕ_end, sub_self, zero_smul, add_zero]
    · rw [ite_eq_right (not_le.2 hgt2)]
  have hη'_cont : ContinuousOn η' (Icc 0 L_tot) := by
    have h1 : ContinuousOn η' (Icc 0 L₀) :=
      continuousOn_const.congr fun s hs => by dsimp only [η']; rw [ite_eq_left hs.2]
    have h2 : ContinuousOn η' (Icc L₀ (L₀ + L_arc)) := by
      have hw_c : Continuous w := by unfold w; fun_prop
      have hc : ContinuousOn (fun s => w (ϕ₁ + (s - L₀) / exp 1)) (Icc L₀ (L₀ + L_arc)) :=
        (hw_c.comp (by fun_prop)).continuousOn
      refine hc.congr fun s hs => ?_
      dsimp only [η']
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · rw [ite_eq_left le_rfl, sub_self, zero_div, add_zero]
      · rw [ite_eq_right (not_le.2 hgt), ite_eq_left hs.2]
    have h3 : ContinuousOn η' (Icc (L₀ + L_arc) L_tot) := by
      refine (continuousOn_const (c := w ϕ₂)).congr fun s hs => ?_
      dsimp only [η']
      have hgt1 : L₀ < s := (lt_add_of_pos_right L₀ hLarc_pos).trans_le hs.1
      rw [ite_eq_right (not_le.2 hgt1)]
      rcases eq_or_lt_of_le hs.1 with rfl | hgt2
      · rw [ite_eq_left le_rfl, add_sub_cancel_left, hϕ_end]
      · rw [ite_eq_right (not_le.2 hgt2)]
    have h12 : ContinuousOn η' (Icc 0 (L₀ + L_arc)) := by
      rw [← Icc_union_Icc_eq_Icc hL₀_pos.le (le_add_of_nonneg_right hLarc_pos.le)]
      intro s hs
      rcases lt_trichotomy s L₀ with hlt | rfl | hgt
      · have hnhds : Icc 0 L₀ ∈ 𝓝[Icc 0 L₀ ∪ Icc L₀ (L₀ + L_arc)] s :=
          mem_nhdsWithin.2 ⟨Iio L₀, isOpen_Iio, hlt, fun x hx =>
            ⟨by rw [Icc_union_Icc_eq_Icc hL₀_pos.le (le_add_of_nonneg_right hLarc_pos.le)] at hx
                exact hx.2.1, hx.1.le⟩⟩
        have hs0 : 0 ≤ s := by
          rw [Icc_union_Icc_eq_Icc hL₀_pos.le (le_add_of_nonneg_right hLarc_pos.le)] at hs
          exact hs.1
        exact (h1 s ⟨hs0, hlt.le⟩).mono_of_mem_nhdsWithin hnhds
      · exact (h1 L₀ ⟨hL₀_pos.le, le_rfl⟩).union
          (h2 L₀ ⟨le_rfl, le_add_of_nonneg_right hLarc_pos.le⟩)
      · have hnhds : Icc L₀ (L₀ + L_arc) ∈ 𝓝[Icc 0 L₀ ∪ Icc L₀ (L₀ + L_arc)] s :=
          mem_nhdsWithin.2 ⟨Ioi L₀, isOpen_Ioi, hgt, fun x hx =>
            ⟨hx.1.le, by
              rw [Icc_union_Icc_eq_Icc hL₀_pos.le (le_add_of_nonneg_right hLarc_pos.le)] at hx
              exact hx.2.2⟩⟩
        exact (h2 s ⟨hgt.le, by
          rw [Icc_union_Icc_eq_Icc hL₀_pos.le (le_add_of_nonneg_right hLarc_pos.le)] at hs
          exact hs.2⟩).mono_of_mem_nhdsWithin hnhds
    have h01 : (0 : ℝ) ≤ L₀ + L_arc := by linarith
    have h12' : L₀ + L_arc ≤ L_tot := by linarith
    rw [← Icc_union_Icc_eq_Icc h01 h12']
    intro s hs
    rcases lt_trichotomy s (L₀ + L_arc) with hlt | rfl | hgt
    · have hnhds : Icc 0 (L₀ + L_arc) ∈ 𝓝[Icc 0 (L₀ + L_arc) ∪ Icc (L₀ + L_arc) L_tot] s :=
        mem_nhdsWithin.2 ⟨Iio (L₀ + L_arc), isOpen_Iio, hlt, fun x hx =>
          ⟨by rw [Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at hx; exact hx.2.1, hx.1.le⟩⟩
      exact (h12 s ⟨by rw [Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at hs; exact hs.1,
        hlt.le⟩).mono_of_mem_nhdsWithin hnhds
    · exact (h12 (L₀ + L_arc) ⟨by linarith, le_rfl⟩).union (h3 (L₀ + L_arc) ⟨le_rfl, by linarith⟩)
    · have hnhds : Icc (L₀ + L_arc) L_tot ∈ 𝓝[Icc 0 (L₀ + L_arc) ∪ Icc (L₀ + L_arc) L_tot] s :=
        mem_nhdsWithin.2 ⟨Ioi (L₀ + L_arc), isOpen_Ioi, hgt, fun x hx =>
          ⟨hx.1.le, by rw [Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at hx; exact hx.2.2⟩⟩
      have hs2 : s ≤ L_tot := by rw [Icc_union_Icc_eq_Icc h01 h12'] at hs; exact hs.2
      exact (h3 s ⟨hgt.le, hs2⟩).mono_of_mem_nhdsWithin hnhds
  have hd_leg1 : ∀ s ∈ Icc 0 L₀, HasDerivWithinAt η (w ϕ₁) (Icc 0 L₀) s := fun s hs => by
    have h1 : HasDerivAt (fun x : ℝ => exp 1 • u ϕ₁ + (x - L₀) • w ϕ₁) (w ϕ₁) s := by
      simpa using (((hasDerivAt_id' s).sub_const L₀).smul_const (w ϕ₁)).const_add (exp 1 • u ϕ₁)
    exact h1.hasDerivWithinAt.congr hη_leg1 (hη_leg1 hs)
  have hd_leg2 : ∀ s ∈ Icc L₀ (L₀ + L_arc),
      HasDerivWithinAt η (w (ϕ₁ + (s - L₀) / exp 1)) (Icc L₀ (L₀ + L_arc)) s := fun s hs => by
    have harg : HasDerivAt (fun x : ℝ => ϕ₁ + (x - L₀) / exp 1) (1 / exp 1) s := by
      simpa using (((hasDerivAt_id' s).sub_const L₀).div_const (exp 1)).const_add ϕ₁
    have hu_d : ∀ a : ℝ, HasDerivAt u (w a) a := fun a =>
      ((Real.hasDerivAt_cos a).smul_const e₁).add ((Real.hasDerivAt_sin a).smul_const e₂)
    have hcomp : HasDerivAt (fun x => exp 1 • u (ϕ₁ + (x - L₀) / exp 1))
        (w (ϕ₁ + (s - L₀) / exp 1)) s := by
      have h1 := ((hu_d _).scomp s harg).const_smul (exp 1)
      have hval : exp 1 • (1 / exp 1) • w (ϕ₁ + (s - L₀) / exp 1) =
          w (ϕ₁ + (s - L₀) / exp 1) := by
        rw [smul_smul, mul_one_div_cancel (exp_pos 1).ne', one_smul]
      rwa [hval] at h1
    exact hcomp.hasDerivWithinAt.congr hη_leg2 (hη_leg2 hs)
  have hd_leg3 : ∀ s ∈ Icc (L₀ + L_arc) L_tot,
      HasDerivWithinAt η (w ϕ₂) (Icc (L₀ + L_arc) L_tot) s := fun s hs => by
    have h1 : HasDerivAt (fun x : ℝ => exp 1 • u ϕ₂ + (x - (L₀ + L_arc)) • w ϕ₂) (w ϕ₂) s := by
      simpa using (((hasDerivAt_id' s).sub_const (L₀ + L_arc)).smul_const (w ϕ₂)).const_add
        (exp 1 • u ϕ₂)
    exact h1.hasDerivWithinAt.congr hη_leg3 (hη_leg3 hs)
  have hη_deriv : ∀ s ∈ Icc 0 L_tot, HasDerivWithinAt η (η' s) (Icc 0 L_tot) s := by
    intro s hs
    rcases lt_trichotomy s L₀ with hlt1 | rfl | hgt1
    · have hnhds : Icc 0 L₀ ∈ 𝓝[Icc 0 L_tot] s :=
        mem_nhdsWithin.2 ⟨Iio L₀, isOpen_Iio, hlt1, fun x hx => ⟨hx.2.1, hx.1.le⟩⟩
      dsimp only [η']; rw [ite_eq_left hlt1.le]
      exact (hd_leg1 s ⟨hs.1, hlt1.le⟩).mono_of_mem_nhdsWithin hnhds
    · have hunion := (hd_leg1 L₀ ⟨hL₀_pos.le, le_rfl⟩).union
        (by simpa [sub_self, zero_div, add_zero] using
          hd_leg2 L₀ ⟨le_rfl, le_add_of_nonneg_right hLarc_pos.le⟩)
      rw [Icc_union_Icc_eq_Icc hL₀_pos.le (le_add_of_nonneg_right hLarc_pos.le)] at hunion
      have hnhds : Icc 0 (L₀ + L_arc) ∈ 𝓝[Icc 0 L_tot] L₀ :=
        mem_nhdsWithin.2 ⟨Iio (L₀ + L_arc), isOpen_Iio, lt_add_of_pos_right L₀ hLarc_pos,
          fun x hx => ⟨hx.2.1, hx.1.le⟩⟩
      dsimp only [η']; rw [ite_eq_left le_rfl]
      exact hunion.mono_of_mem_nhdsWithin hnhds
    · rcases lt_trichotomy s (L₀ + L_arc) with hlt2 | rfl | hgt2
      · have hnhds : Icc L₀ (L₀ + L_arc) ∈ 𝓝[Icc 0 L_tot] s :=
          mem_nhdsWithin.2 ⟨Ioo L₀ (L₀ + L_arc), isOpen_Ioo, ⟨hgt1, hlt2⟩,
            fun x hx => ⟨hx.1.1.le, hx.1.2.le⟩⟩
        dsimp only [η']; rw [ite_eq_right (not_le.2 hgt1), ite_eq_left hlt2.le]
        exact (hd_leg2 s ⟨hgt1.le, hlt2.le⟩).mono_of_mem_nhdsWithin hnhds
      · have hL2 : HasDerivWithinAt η (w ϕ₂) (Icc L₀ (L₀ + L_arc)) (L₀ + L_arc) := by
          simpa [add_sub_cancel_left, hϕ_end] using
            hd_leg2 (L₀ + L_arc) ⟨le_add_of_nonneg_right hLarc_pos.le, le_rfl⟩
        have hunion := hL2.union (hd_leg3 (L₀ + L_arc) ⟨le_rfl, by linarith⟩)
        rw [Icc_union_Icc_eq_Icc (le_add_of_nonneg_right hLarc_pos.le) (by linarith)] at hunion
        have hnhds : Icc L₀ L_tot ∈ 𝓝[Icc 0 L_tot] (L₀ + L_arc) :=
          mem_nhdsWithin.2 ⟨Ioi L₀, isOpen_Ioi, lt_add_of_pos_right L₀ hLarc_pos,
            fun x hx => ⟨hx.1.le, hx.2.2⟩⟩
        dsimp only [η']
        rw [ite_eq_right (not_le.2 (lt_add_of_pos_right L₀ hLarc_pos)), ite_eq_left le_rfl,
          add_sub_cancel_left, hϕ_end]
        exact hunion.mono_of_mem_nhdsWithin hnhds
      · have hnhds : Icc (L₀ + L_arc) L_tot ∈ 𝓝[Icc 0 L_tot] s :=
          mem_nhdsWithin.2 ⟨Ioi (L₀ + L_arc), isOpen_Ioi, hgt2, fun x hx => ⟨hx.1.le, hx.2.2⟩⟩
        dsimp only [η']; rw [ite_eq_right (not_le.2 hgt1), ite_eq_right (not_le.2 hgt2)]
        exact (hd_leg3 s ⟨hgt2.le, hs.2⟩).mono_of_mem_nhdsWithin hnhds
  have hη_rad : ∀ s ∈ Icc 0 L_tot, exp 1 ≤ ‖η s‖ ∧ ‖η s‖ ≤ 3 := by
    intro s hs
    dsimp only [η]
    split_ifs with h1 h2
    · have hsq := hnorm_tan ϕ₁ (s - L₀)
      have hd_sq : (s - L₀) ^ 2 ≤ L₀ ^ 2 := by nlinarith only [hs.1, h1]
      have hL₀_sq : L₀ ^ 2 = 9 - exp 1 ^ 2 := sq_sqrt hL₀sq.le
      have hlo : exp 1 ^ 2 ≤ ‖exp 1 • u ϕ₁ + (s - L₀) • w ϕ₁‖ ^ 2 := by
        linarith only [hsq, sq_nonneg (s - L₀)]
      have hhi : ‖exp 1 • u ϕ₁ + (s - L₀) • w ϕ₁‖ ^ 2 ≤ (3 : ℝ) ^ 2 := by
        linarith only [hsq, hd_sq, hL₀_sq]
      exact ⟨le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hlo,
        le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hhi⟩
    · rw [norm_smul, Real.norm_of_nonneg (exp_pos 1).le, hu_norm, mul_one]
      exact ⟨le_rfl, e_lt_three.le⟩
    · have hsq := hnorm_tan ϕ₂ (s - (L₀ + L_arc))
      have h2' : L₀ + L_arc < s := lt_of_not_ge h2
      have hd_sq : (s - (L₀ + L_arc)) ^ 2 ≤ L₀ ^ 2 := by nlinarith only [hs.2, h2', hLtotdef]
      have hL₀_sq : L₀ ^ 2 = 9 - exp 1 ^ 2 := sq_sqrt hL₀sq.le
      have hlo : exp 1 ^ 2 ≤ ‖exp 1 • u ϕ₂ + (s - (L₀ + L_arc)) • w ϕ₂‖ ^ 2 := by
        linarith only [hsq, sq_nonneg (s - (L₀ + L_arc))]
      have hhi : ‖exp 1 • u ϕ₂ + (s - (L₀ + L_arc)) • w ϕ₂‖ ^ 2 ≤ (3 : ℝ) ^ 2 := by
        linarith only [hsq, hd_sq, hL₀_sq]
      exact ⟨le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hlo,
        le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hhi⟩
  have hη'_norm : ∀ s : ℝ, ‖η' s‖ = 1 := fun s => by
    dsimp only [η']; split_ifs <;> exact hw_norm _
  have hmul_mem : ∀ t ∈ Icc (0 : ℝ) 1, L_tot * t ∈ Icc 0 L_tot := fun t ht =>
    ⟨mul_nonneg hLtot_pos.le ht.1, mul_le_of_le_one_right hLtot_pos.le ht.2⟩
  let c : AdmissibleRadialCurve 3 x y := {
    γ := fun t => η (L_tot * t)
    γ' := fun t => L_tot • η' (L_tot * t)
    hasDeriv := fun t ht => by
      have hlin : HasDerivAt (fun r : ℝ => L_tot * r) L_tot t := by
        simpa using (hasDerivAt_id' t).const_mul L_tot
      exact (hη_deriv (L_tot * t) (hmul_mem t ht)).scomp t hlin.hasDerivWithinAt hmul_mem
    cont_deriv :=
      continuousOn_const.smul (hη'_cont.comp (continuousOn_const.mul continuousOn_id) hmul_mem)
    in_ball := fun t ht => (hη_rad (L_tot * t) (hmul_mem t ht)).2
    start_eq := by
      rw [mul_zero]
      dsimp only [η]
      rw [ite_eq_left hL₀_pos.le, zero_sub]
      exact hstart_pt
    end_eq := by
      rw [mul_one]
      have hgt1 : L₀ < L_tot := by linarith
      have hgt2 : L₀ + L_arc < L_tot := by linarith
      dsimp only [η]
      rw [ite_eq_right (not_le.2 hgt1), ite_eq_right (not_le.2 hgt2),
        show L_tot - (L₀ + L_arc) = L₀ by rw [hLtotdef]; ring]
      exact hend_pt
  }
  refine ⟨c, ?_⟩
  unfold radialLen wgDistOfAngle
  rw [ite_eq_right (not_le.2 hθ)]
  have hcongr : ∫ t in (0 : ℝ)..1, wgN b ‖c.γ t‖ * ‖c.γ' t‖ =
      ∫ _ in (0 : ℝ)..1, exp (-1) * L_tot := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hrad := (hη_rad (L_tot * t) (hmul_mem t ht)).1
    change wgN b ‖η (L_tot * t)‖ * ‖L_tot • η' (L_tot * t)‖ = exp (-1) * L_tot
    rw [wgN_eq_exp_neg_one_of_ge_e hb1 hrad, norm_smul, Real.norm_of_nonneg hLtot_pos.le,
      hη'_norm, mul_one]
  rw [hcongr, intervalIntegral.integral_const, sub_zero, one_smul, hLtotdef, hLarcdef]
  have hrt_eq : exp (-1) * L₀ = √((3 * exp (-1)) ^ 2 - 1) := by
    calc exp (-1) * L₀ = √(exp (-1) ^ 2) * √(9 - exp 1 ^ 2) := by
          rw [sqrt_sq (exp_pos (-1)).le, hL₀def]
      _ = √(exp (-1) ^ 2 * (9 - exp 1 ^ 2)) := (sqrt_mul (sq_nonneg _) (9 - exp 1 ^ 2)).symm
      _ = √((3 * exp (-1)) ^ 2 - 1) := by
          congr 1
          rw [mul_sub, mul_pow, Real.exp_neg, inv_pow,
            inv_mul_cancel₀ (pow_ne_zero 2 (exp_pos 1).ne')]
          ring
  have he_cancel : exp (-1) * (exp 1 * (θ - 2 * α₀)) = θ - 2 * α₀ := by
    rw [← mul_assoc, Real.exp_neg, inv_mul_cancel₀ (exp_pos 1).ne', one_mul]
  rw [mul_add, ← mul_assoc, mul_comm (exp (-1)) 2, mul_assoc, hrt_eq, he_cancel, hα₀def]
  ring

/-! ## Section 4: Exact 3D waveguide boundary distance and non-uniqueness -/

/-- **Exact 3D waveguide boundary distance.** For any continuous nonnegative bump `b` on `[0, 1]`
vanishing at `0` and `1`, the 3D Riemannian boundary distance `radialBdryDist (wgN b) 3 x y` on
`S²_3 ⊂ ℝ³` is independent of `b` and equals `wgDistOfAngle (angle x y)`. -/
theorem radialBdryDist_wgN_eq {b : ℝ → ℝ} (hbc : Continuous b) (hb1 : b 1 = 0)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t)
    {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3)
    (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3) :
    radialBdryDist (wgN b) 3 x y = wgDistOfAngle (angle x y) := by
  have hx3 : ‖x‖ = 3 := by simpa [Metric.mem_sphere] using hx
  have hy3 : ‖y‖ = 3 := by simpa [Metric.mem_sphere] using hy
  refine le_antisymm ?_ (le_radialBdryDist hx3.le hy3.le fun c =>
    wgDistOfAngle_le_radialLen hbc hb1 hb hx3 hy3 c)
  by_cases hsmall : angle x y ≤ 2 * Real.arccos (exp 1 / 3)
  · obtain ⟨c, hlen⟩ := exists_wg_outer_chord hb1 hx3 hy3 hsmall
    exact hlen ▸ radialBdryDist_le (fun r _ => (wgN_pos hb r).le) c
  · have hgt : 2 * Real.arccos (exp 1 / 3) < angle x y := lt_of_not_ge hsmall
    have hang0 : 0 < angle x y := (mul_nonneg zero_le_two (Real.arccos_nonneg _)).trans_lt hgt
    obtain ⟨e₁, e₂, he₁, he₂, he₁₂, hx_eq, hy_eq⟩ :=
      exists_orthonormal_pair_sphere_3D hx3 hy3 hang0
    obtain ⟨c, hlen⟩ :=
      exists_wg_head_wave hb1 he₁ he₂ he₁₂ hgt (angle_le_pi x y) hx_eq hy_eq
    exact hlen ▸ radialBdryDist_le (fun r _ => (wgN_pos hb r).le) c

/-- **3D Riemannian waveguide boundary-distance non-uniqueness (Gerver–Markushevich).** The two
distinct continuous positive radial media `wgN wgB₁` and `wgN wgB₂` on the closed 3D ball `B_3`
have identical 3D Riemannian boundary distances `radialBdryDist` for EVERY pair `x, y ∈ S²_3`
(as well as identical ray integrals `rayAngle` and `rayTime` for every `p`). -/
theorem waveguide_3D_boundary_distance_nonuniqueness :
    Continuous (wgN wgB₁) ∧ Continuous (wgN wgB₂) ∧
      (∀ r, 0 < wgN wgB₁ r) ∧ (∀ r, 0 < wgN wgB₂ r) ∧
      wgN wgB₁ (exp (1 / 4)) ≠ wgN wgB₂ (exp (1 / 4)) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3,
        radialBdryDist (wgN wgB₁) 3 x y = radialBdryDist (wgN wgB₂) 3 x y) ∧
      (∀ p, rayAngle (wgN wgB₁) 3 p = rayAngle (wgN wgB₂) 3 p ∧
        rayTime (wgN wgB₁) 3 p = rayTime (wgN wgB₂) 3 p) := by
  obtain ⟨hc₁, hc₂, hp₁, hp₂, hne, -, hdata⟩ := waveguide_blind_zone
  have hb₁1 : wgB₁ 1 = 0 := by simp [wgB₁]
  have hb₂1 : wgB₂ 1 = 0 := by simp [wgB₂, wgB₁]
  have hbc₂ : Continuous wgB₂ := wgB₁_continuous.comp (continuous_const.sub continuous_id)
  have hb₂_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ wgB₂ t := fun t ht =>
    wgB₁_nonneg _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨hc₁, hc₂, hp₁, hp₂, hne, fun x hx y hy => ?_, hdata⟩
  rw [radialBdryDist_wgN_eq wgB₁_continuous hb₁1 wgB₁_nonneg hx hy,
    radialBdryDist_wgN_eq hbc₂ hb₂1 hb₂_nn hx hy]

/-- Herglotz's condition cannot be dropped from 3D radial boundary rigidity: there exist distinct
continuous positive radial media on `B_3 ⊂ ℝ³` with identical 3D Riemannian boundary distances
for all pairs of boundary points. -/
theorem herglotz_condition_needed_for_boundary_rigidity_3D :
    ¬ ∀ n₁ n₂ : ℝ → ℝ, ContinuousOn n₁ (Icc 0 3) → ContinuousOn n₂ (Icc 0 3) →
      (∀ r ∈ Icc 0 3, 0 < n₁ r) → (∀ r ∈ Icc 0 3, 0 < n₂ r) →
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3,
        radialBdryDist n₁ 3 x y = radialBdryDist n₂ 3 x y) →
      EqOn n₁ n₂ (Icc 0 3) := by
  intro h
  obtain ⟨hc₁, hc₂, hp₁, hp₂, hne, hdist, -⟩ := waveguide_3D_boundary_distance_nonuniqueness
  exact hne (h _ _ hc₁.continuousOn hc₂.continuousOn (fun r _ => hp₁ r) (fun r _ => hp₂ r) hdist
    ⟨(exp_pos _).le, (exp_le_exp.2 (by norm_num : (1 : ℝ) / 4 ≤ 1)).trans e_lt_three.le⟩)

end MathlibExt.Analysis.Scattering.HerglotzWaveguideBoundaryNonUniqueness3D
