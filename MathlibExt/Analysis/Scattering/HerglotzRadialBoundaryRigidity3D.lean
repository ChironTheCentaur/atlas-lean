/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound

/-! # Arbitrary-amplitude 3D radial boundary rigidity (Herglotz–Wiechert)

For a conformal radial Riemannian metric `g = n(‖x‖)² |dx|²` on the closed ball `B_R ⊂ V` (in
particular `B_R ⊂ ℝ³`), the boundary distance `radialBdryDist n R x y` between `x, y ∈ ∂B_R` is
the infimum of `radialLen n γ γ' = ∫₀¹ n(‖γ t‖) ‖γ' t‖ dt` over all `C¹` curves
`γ : [0, 1] → B_R` joining `x` to `y`.

This module completes the full geometric boundary-rigidity theorem stacked on
`HerglotzRadialLengthLowerBound`:

* **Origin-crossing lower bound** (`radialLen_ge_of_origin`): any `C¹` curve from `∂B_R` to `∂B_R`
  passing through `0` has length at least `2 ∫₀^R n(r) dr = delayTime n R 0` (holds for any
  continuous nonnegative `n`, without Herglotz's condition).
* **Global Legendre minimization** (`delayTime_add_mul_ge_rayTime`, `delayTime_add_mul_pi_ge`,
  `radialLen_ge_rayTime_of_antitone`): combining `radialLen_ge` with `radialLen_ge_of_origin`,
  every `C¹` curve in `B_R` between `x, y ∈ ∂B_R` at angle `ΔΘ(p)` has length at least `T(p)`.
* **Explicit `C¹` Clairaut ray curve & exact distance identity** (`exists_clairaut_curve`,
  `radialBdryDist_eq_rayTime`, `radialBdryDist_antipodal_eq`): under the smooth Herglotz condition
  `(r n(r))' > 0`, the inverse `r_rad` of the half-angle integral `ψ(r)` has `r_rad'(0⁺) = 0`, its
  even extension builds an explicit `C¹` curve in `B_R` realizing `radialLen = rayTime n R p`, and
  hence `radialBdryDist n R x y = rayTime n R p` (and `= delayTime n R 0` for antipodal points).
* **True arbitrary-amplitude 3D radial boundary rigidity** (`radial_boundary_rigidity_3D`):
  equal Riemannian boundary distances `radialBdryDist n₁ R x y = radialBdryDist n₂ R x y` for all
  `x, y ∈ S²_R` determine `n₁ = n₂` on `[0, R]` for all `IsSimpleHerglotzRadial` metrics (via
  differential Benndorf's law `D'(θ) = p(θ)` and Herglotz–Wiechert inversion), with no near-flat
  or smallness restriction and no pre-assumed boundary value `ρ(R)`.
* **General monotonicity criterion & arbitrary-amplitude witness family**
  (`isSimpleHerglotzRadial_of_ratio_antitone`, `quadIndex_isSimpleHerglotzRadial`,
  `quadIndex_boundary_rigidity_3D_example`): every `C¹` radial index with `ρ' > 0` and
  `r ↦ n(r) / ρ'(r)` antitone on `[0, R]`—in particular `n(r) = c₀ + c₁ r²` for arbitrary
  `c₀ > 0`, `c₁ ≥ 0` (arbitrary amplitude, arbitrarily far from Euclidean)—satisfies all
  hypotheses of `radial_boundary_rigidity_3D`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
open scoped ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ## Admissible curves and Riemannian boundary distance -/

/-- A `C¹` curve on `[0, 1]` staying inside the closed ball of radius `R` and joining `x` to `y`. -/
structure AdmissibleRadialCurve (R : ℝ) (x y : V) where
  γ : ℝ → V
  γ' : ℝ → V
  hasDeriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (γ' t) (Icc 0 1) t
  cont_deriv : ContinuousOn γ' (Icc 0 1)
  in_ball : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ R
  start_eq : γ 0 = x
  end_eq : γ 1 = y

/-- The Riemannian boundary distance between `x` and `y` in the closed ball of radius `R`
equipped with the conformal radial metric `n(‖z‖)² |dz|²`. -/
def radialBdryDist (n : ℝ → ℝ) (R : ℝ) (x y : V) : ℝ :=
  sInf {L : ℝ | ∃ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = L}

omit [CompleteSpace V] in
/-- The straight line segment between two points in the closed ball is admissible. -/
def segmentAdmissible {R : ℝ} {x y : V} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    AdmissibleRadialCurve R x y where
  γ t := (1 - t) • x + t • y
  γ' _ := y - x
  hasDeriv t _ := by
    have h1 : HasDerivAt (fun s : ℝ => (1 - s) • x) ((-1 : ℝ) • x) t := by
      simpa using ((hasDerivAt_id' t).const_sub (1 : ℝ)).smul_const x
    have h2 : HasDerivAt (fun s : ℝ => s • y) ((1 : ℝ) • y) t := by
      simpa using (hasDerivAt_id' t).smul_const y
    have h := (h1.add h2).hasDerivWithinAt (s := Icc 0 1)
    convert h using 1
    simp [sub_eq_add_neg, add_comm]
  cont_deriv := continuousOn_const
  in_ball t ht := by
    have h0 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    calc ‖(1 - t) • x + t • y‖
        ≤ ‖(1 - t) • x‖ + ‖t • y‖ := norm_add_le _ _
      _ = (1 - t) * ‖x‖ + t * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg ht.1]
      _ ≤ (1 - t) * R + t * R := by nlinarith [ht.1, ht.2, hx, hy]
      _ = R := by ring
  start_eq := by simp
  end_eq := by simp

omit [CompleteSpace V] in
theorem radialLen_nonneg {n : ℝ → ℝ} {R : ℝ} {x y : V}
    (hnn : ∀ r ∈ Icc 0 R, 0 ≤ n r) (c : AdmissibleRadialCurve R x y) :
    0 ≤ radialLen n c.γ c.γ' :=
  intervalIntegral.integral_nonneg zero_le_one fun t ht =>
    mul_nonneg (hnn ‖c.γ t‖ ⟨norm_nonneg _, c.in_ball t ht⟩) (norm_nonneg _)

omit [CompleteSpace V] in
theorem radialBdryDist_le {n : ℝ → ℝ} {R : ℝ} {x y : V}
    (hnn : ∀ r ∈ Icc 0 R, 0 ≤ n r) (c : AdmissibleRadialCurve R x y) :
    radialBdryDist n R x y ≤ radialLen n c.γ c.γ' :=
  csInf_le ⟨0, by rintro _ ⟨c', rfl⟩; exact radialLen_nonneg hnn c'⟩ ⟨c, rfl⟩

omit [CompleteSpace V] in
theorem le_radialBdryDist {n : ℝ → ℝ} {R L : ℝ} {x y : V} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (hle : ∀ c : AdmissibleRadialCurve R x y, L ≤ radialLen n c.γ c.γ') :
    L ≤ radialBdryDist n R x y :=
  le_csInf ⟨_, segmentAdmissible hx hy, rfl⟩ (by rintro _ ⟨c, rfl⟩; exact hle c)

omit [CompleteSpace V] in
/-- The straight diameter from `x` to `-x` has length `2 ∫₀^R n(r) dr`. -/
theorem radialLen_diameter_eq {n : ℝ → ℝ} {R : ℝ} {x : V} (hR : 0 < R) (hx : ‖x‖ = R)
    (hn : ContinuousOn n (Icc 0 R)) :
    radialLen n (segmentAdmissible (x := x) (y := -x) hx.le (by rw [norm_neg]; exact hx.le)).γ
      (segmentAdmissible (x := x) (y := -x) hx.le (by rw [norm_neg]; exact hx.le)).γ' =
      2 * ∫ r in (0 : ℝ)..R, n r := by
  have hγ : ∀ t : ℝ, (1 - t) • x + t • (-x) = (1 - 2 * t) • x := fun t => by
    rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]; congr 1; ring
  have hγ' : ‖(-x) - x‖ = 2 * R := by
    rw [show (-x) - x = (-2 : ℝ) • x by module,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos two_pos, hx]
  have hlen : radialLen n
      (segmentAdmissible (x := x) (y := -x) hx.le (by rw [norm_neg]; exact hx.le)).γ
      (segmentAdmissible (x := x) (y := -x) hx.le (by rw [norm_neg]; exact hx.le)).γ' =
      ∫ t in (0 : ℝ)..1, n (|1 - 2 * t| * R) * (2 * R) := by
    unfold radialLen segmentAdmissible
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only
    rw [hγ t, hγ', norm_smul, Real.norm_eq_abs, hx]
  rw [hlen]
  have hcont_f : ContinuousOn (fun t : ℝ => n (|1 - 2 * t| * R) * (2 * R)) (Icc 0 1) := by
    refine (hn.comp (by fun_prop) fun t ht => ?_).mul continuousOn_const
    constructor
    · positivity
    · have habs : |1 - 2 * t| ≤ 1 := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
      nlinarith
  have hi1 : IntervalIntegrable (fun t : ℝ => n (|1 - 2 * t| * R) * (2 * R)) volume 0 (1 / 2) :=
    (hcont_f.mono (Icc_subset_Icc_right (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
  have hi2 : IntervalIntegrable (fun t : ℝ => n (|1 - 2 * t| * R) * (2 * R)) volume (1 / 2) 1 :=
    (hcont_f.mono (Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hleft : ∫ t in (0 : ℝ)..(1 / 2), n (|1 - 2 * t| * R) * (2 * R) =
      ∫ r in (0 : ℝ)..R, n r := by
    have heq : ∫ t in (0 : ℝ)..(1 / 2), n (|1 - 2 * t| * R) * (2 * R) =
        -(∫ t in (0 : ℝ)..(1 / 2), (n ∘ fun t : ℝ => (1 - 2 * t) * R) t * (-(2 * R))) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      have h1 : 0 ≤ 1 - 2 * t := by linarith [ht.2]
      simp [abs_of_nonneg h1]
    rw [heq]
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
      (f := fun t : ℝ => (1 - 2 * t) * R) (f' := fun _ => -(2 * R)) (g := n)
      (a := 0) (b := 1 / 2) (by fun_prop)
      (fun t _ => by
        have := (((hasDerivAt_id' t).const_mul 2).const_sub (1 : ℝ)).mul_const R
        convert this using 1; ring)
      (fun _ _ => by linarith)
    rw [hsub, show (1 - 2 * (0 : ℝ)) * R = R by ring,
      show (1 - 2 * ((1 : ℝ) / 2)) * R = 0 by ring, intervalIntegral.integral_symm, neg_neg]
  have hright : ∫ t in (1 / 2 : ℝ)..1, n (|1 - 2 * t| * R) * (2 * R) =
      ∫ r in (0 : ℝ)..R, n r := by
    have heq : ∫ t in (1 / 2 : ℝ)..1, n (|1 - 2 * t| * R) * (2 * R) =
        ∫ t in (1 / 2 : ℝ)..1, (n ∘ fun t : ℝ => (2 * t - 1) * R) t * (2 * R) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
      have h1 : 1 - 2 * t ≤ 0 := by linarith [ht.1]
      simp [abs_of_nonpos h1, show -(1 - 2 * t) = 2 * t - 1 by ring]
    rw [heq]
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := fun t : ℝ => (2 * t - 1) * R) (f' := fun _ => 2 * R) (g := n)
      (a := 1 / 2) (b := 1) (by fun_prop)
      (fun t _ => by
        have := (((hasDerivAt_id' t).const_mul 2).sub_const (1 : ℝ)).mul_const R
        convert this using 1; ring)
      (fun _ _ => by linarith)
    rw [hsub, show (2 * ((1 : ℝ) / 2) - 1) * R = 0 by ring,
      show (2 * (1 : ℝ) - 1) * R = R by ring]
  rw [hleft, hright]; ring

/-! ## Section 1: Origin-crossing lower bound and global Legendre minimization -/

/-- `n` clamped to `[0, R]`: continuous on `ℝ` and equal to `n` on `[0, R]`. -/
def nClamp (n : ℝ → ℝ) (R r : ℝ) : ℝ := n (max 0 (min R r))

theorem nClamp_eq {n : ℝ → ℝ} {R r : ℝ} (hr : r ∈ Icc 0 R) : nClamp n R r = n r := by
  unfold nClamp; rw [min_eq_right hr.2, max_eq_right hr.1]

theorem nClamp_continuous {n : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hn : ContinuousOn n (Icc 0 R)) :
    Continuous (nClamp n R) :=
  hn.comp_continuous (by fun_prop) fun _ => ⟨le_max_left _ _, max_le hR (min_le_left _ _)⟩

omit [CompleteSpace V] in
theorem abs_radSpeed_le_norm {γ γ' : ℝ → V} {t : ℝ} (h0 : γ t ≠ 0) :
    |radSpeed γ γ' t| ≤ ‖γ' t‖ := by
  have hN : 0 < ‖γ t‖ := norm_pos_iff.2 h0
  rw [radSpeed, abs_div, abs_of_pos hN, div_le_iff₀ hN, mul_comm]
  exact abs_real_inner_le_norm (γ t) (γ' t)

omit [CompleteSpace V] in
/-- **Origin-crossing lower bound.** Any `C¹` curve in `B_R` starting and ending on `∂B_R` that
passes through the origin has length at least `2 ∫₀^R n(r) dr`. Requires no Herglotz condition. -/
theorem radialLen_ge_of_origin {n : ℝ → ℝ} {R : ℝ} {x y : V} (hR : 0 < R)
    (hn : ContinuousOn n (Icc 0 R)) (hnn : ∀ r ∈ Icc 0 R, 0 ≤ n r)
    (hx : ‖x‖ = R) (hy : ‖y‖ = R) (c : AdmissibleRadialCurve R x y)
    (h0 : ∃ t₀ ∈ Icc (0 : ℝ) 1, c.γ t₀ = 0) :
    2 * ∫ r in (0 : ℝ)..R, n r ≤ radialLen n c.γ c.γ' := by
  obtain ⟨t₀, ht₀, hγ0⟩ := h0
  set I := Icc (0 : ℝ) 1 with hI
  have hγc : ContinuousOn c.γ I := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hNc : ContinuousOn (fun t => ‖c.γ t‖) I := hγc.norm
  have hnc : ContinuousOn (fun t => n ‖c.γ t‖) I :=
    hn.comp hNc fun t ht => ⟨norm_nonneg _, c.in_ball t ht⟩
  have hfc : ContinuousOn (fun t => n ‖c.γ t‖ * ‖c.γ' t‖) I := hnc.mul c.cont_deriv.norm
  have hfi : IntervalIntegrable (fun t => n ‖c.γ t‖ * ‖c.γ' t‖) volume 0 1 :=
    hfc.intervalIntegrable_of_Icc zero_le_one
  have hnc_cl : Continuous (nClamp n R) := nClamp_continuous hR.le hn
  set N : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, nClamp n R r with hNdef
  have hNd : ∀ s : ℝ, HasDerivAt N (nClamp n R s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hnc_cl.intervalIntegrable 0 s)
      (hnc_cl.continuousOn.stronglyMeasurableAtFilter (μ := volume) isOpen_univ s
        (mem_univ s))
      hnc_cl.continuousAt
  have hNR : N R = ∫ r in (0 : ℝ)..R, n r := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hR.le] at hr; exact nClamp_eq hr
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hn
  set C := max C₀ 1 with hCdef
  have hCpos : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hNbdd : ∀ ε ∈ Ioo 0 R, N ε ≤ C * ε := by
    intro ε hε
    have hle : ∀ r ∈ Icc 0 ε, nClamp n R r ≤ C := fun r hr => by
      have hrI : r ∈ Icc 0 R := ⟨hr.1, hr.2.trans hε.2.le⟩
      rw [nClamp_eq hrI]
      calc n r ≤ ‖n r‖ := Real.le_norm_self _
        _ ≤ C₀ := hC₀ r hrI
        _ ≤ C := le_max_left _ _
    have := intervalIntegral.integral_mono_on hε.1.le (hnc_cl.intervalIntegrable 0 ε)
      (intervalIntegrable_const (μ := volume) (c := C)) hle
    simpa [intervalIntegral.integral_const, mul_comm] using this
  have hstep : ∀ ε ∈ Ioo 0 R, 2 * (N R - N ε) ≤ radialLen n c.γ c.γ' := by
    intro ε hε
    set S₁ := {t ∈ Icc (0 : ℝ) t₀ | ‖c.γ t‖ ≤ ε} with hS₁
    have hS₁_ne : S₁.Nonempty := ⟨t₀, ⟨ht₀.1, le_rfl⟩, by rw [hγ0, norm_zero]; exact hε.1.le⟩
    have hS₁_bdd : BddBelow S₁ := ⟨0, fun _ ht => ht.1.1⟩
    have hS₁_cl : IsClosed S₁ := by
      have h1 : ContinuousOn (fun t => ‖c.γ t‖) (Icc 0 t₀) :=
        hNc.mono (Icc_subset_Icc_right ht₀.2)
      have h2 := h1.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := ε))
      convert h2 using 1; ext x; rfl
    set t₁ := sInf S₁ with ht₁def
    have ht₁_mem : t₁ ∈ S₁ := hS₁_cl.csInf_mem hS₁_ne hS₁_bdd
    have ht₁_pos : 0 < t₁ := by
      rcases eq_or_lt_of_le ht₁_mem.1.1 with h | h
      · have hRle : R ≤ ε := by
          have := ht₁_mem.2; rw [← h, c.start_eq, hx] at this; exact this
        linarith [hε.2]
      · exact h
    have hnorm₁ : ∀ t ∈ Icc (0 : ℝ) t₁, ε ≤ ‖c.γ t‖ := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · by_contra hlt'
        push Not at hlt'
        have hcont : ContinuousWithinAt (fun s => ‖c.γ s‖) (Icc 0 t₀) t₁ :=
          (hNc.mono (Icc_subset_Icc_right ht₀.2)) t₁ ht₁_mem.1
        have hev : ∀ᶠ s in 𝓝[Icc 0 t₀] t₁, ‖c.γ s‖ < ε :=
          hcont.eventually (Iio_mem_nhds hlt')
        have hle_f : 𝓝[Ioo (0 : ℝ) t₁] t₁ ≤ 𝓝[Icc 0 t₀] t₁ :=
          nhdsWithin_mono t₁ fun s hs => ⟨hs.1.le, hs.2.le.trans ht₁_mem.1.2⟩
        have hne_f : (𝓝[Ioo (0 : ℝ) t₁] t₁).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.1
            (by rw [closure_Ioo ht₁_pos.ne]; exact ⟨ht₁_pos.le, le_rfl⟩)
        obtain ⟨s, hsε, hsI⟩ := ((hev.filter_mono hle_f).and self_mem_nhdsWithin).exists
        have hsS₁ : s ∈ S₁ := ⟨⟨hsI.1.le, hsI.2.le.trans ht₁_mem.1.2⟩, hsε.le⟩
        exact absurd (csInf_le hS₁_bdd hsS₁) (not_le.2 hsI.2)
      · by_contra hlt'
        push Not at hlt'
        have hsS₁ : t ∈ S₁ := ⟨⟨ht.1, ht.2.trans ht₁_mem.1.2⟩, hlt'.le⟩
        exact absurd (csInf_le hS₁_bdd hsS₁) (not_le.2 hlt)
    have hnorm_t₁ : ‖c.γ t₁‖ = ε := le_antisymm ht₁_mem.2 (hnorm₁ t₁ ⟨ht₁_pos.le, le_rfl⟩)
    set S₂ := {t ∈ Icc t₀ 1 | ‖c.γ t‖ ≤ ε} with hS₂
    have hS₂_ne : S₂.Nonempty := ⟨t₀, ⟨le_rfl, ht₀.2⟩, by rw [hγ0, norm_zero]; exact hε.1.le⟩
    have hS₂_bdd : BddAbove S₂ := ⟨1, fun _ ht => ht.1.2⟩
    have hS₂_cl : IsClosed S₂ := by
      have h1 : ContinuousOn (fun t => ‖c.γ t‖) (Icc t₀ 1) :=
        hNc.mono (Icc_subset_Icc_left ht₀.1)
      have h2 := h1.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := ε))
      convert h2 using 1; ext x; rfl
    set t₂ := sSup S₂ with ht₂def
    have ht₂_mem : t₂ ∈ S₂ := hS₂_cl.csSup_mem hS₂_ne hS₂_bdd
    have ht₂_lt : t₂ < 1 := by
      rcases eq_or_lt_of_le ht₂_mem.1.2 with h | h
      · have hRle : R ≤ ε := by
          have := ht₂_mem.2; rw [h, c.end_eq, hy] at this; exact this
        linarith [hε.2]
      · exact h
    have hnorm₂ : ∀ t ∈ Icc t₂ 1, ε ≤ ‖c.γ t‖ := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · by_contra hlt'
        push Not at hlt'
        have hcont : ContinuousWithinAt (fun s => ‖c.γ s‖) (Icc t₀ 1) t₂ :=
          (hNc.mono (Icc_subset_Icc_left ht₀.1)) t₂ ht₂_mem.1
        have hev : ∀ᶠ s in 𝓝[Icc t₀ 1] t₂, ‖c.γ s‖ < ε :=
          hcont.eventually (Iio_mem_nhds hlt')
        have hle_f : 𝓝[Ioo t₂ 1] t₂ ≤ 𝓝[Icc t₀ 1] t₂ :=
          nhdsWithin_mono t₂ fun s hs => ⟨ht₂_mem.1.1.trans hs.1.le, hs.2.le⟩
        have hne_f : (𝓝[Ioo t₂ 1] t₂).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.1
            (by rw [closure_Ioo ht₂_lt.ne]; exact ⟨le_rfl, ht₂_lt.le⟩)
        obtain ⟨s, hsε, hsI⟩ := ((hev.filter_mono hle_f).and self_mem_nhdsWithin).exists
        have hsS₂ : s ∈ S₂ := ⟨⟨ht₂_mem.1.1.trans hsI.1.le, hsI.2.le⟩, hsε.le⟩
        exact absurd (le_csSup hS₂_bdd hsS₂) (not_le.2 hsI.1)
      · by_contra hlt'
        push Not at hlt'
        have hsS₂ : t ∈ S₂ := ⟨⟨ht₂_mem.1.1.trans ht.1, ht.2⟩, hlt'.le⟩
        exact absurd (le_csSup hS₂_bdd hsS₂) (not_le.2 hlt)
    have hnorm_t₂ : ‖c.γ t₂‖ = ε := le_antisymm ht₂_mem.2 (hnorm₂ t₂ ⟨le_rfl, ht₂_lt.le⟩)
    have hsub₁ : Icc (0 : ℝ) t₁ ⊆ I := Icc_subset_Icc_right (ht₁_mem.1.2.trans ht₀.2)
    have hne₁ : ∀ t ∈ Icc (0 : ℝ) t₁, c.γ t ≠ 0 := fun t ht =>
      norm_pos_iff.1 (hε.1.trans_le (hnorm₁ t ht))
    have hNγ₁ : ∀ t ∈ Icc (0 : ℝ) t₁,
        HasDerivWithinAt (fun s => N ‖c.γ s‖) (n ‖c.γ t‖ * radSpeed c.γ c.γ' t) (Icc 0 t₁) t := by
      intro t ht
      have h1 := HasDerivAt.comp_hasDerivWithinAt (h₂ := N) t (hNd ‖c.γ t‖)
        (hasDerivWithinAt_norm_curve ((c.hasDeriv t (hsub₁ ht)).mono hsub₁) (hne₁ t ht))
      rwa [nClamp_eq ⟨norm_nonneg _, c.in_ball t (hsub₁ ht)⟩] at h1
    have hrs₁ : ContinuousOn (radSpeed c.γ c.γ') (Icc 0 t₁) :=
      ((hγc.mono hsub₁).inner (c.cont_deriv.mono hsub₁)).div (hNc.mono hsub₁)
        fun t ht => norm_ne_zero_iff.2 (hne₁ t ht)
    have hftc₁ : ∫ t in (0 : ℝ)..t₁, n ‖c.γ t‖ * radSpeed c.γ c.γ' t = N ε - N R := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht₁_pos.le
        (fun t ht => (hNγ₁ t ht).continuousWithinAt)
        (fun t ht => ((hNγ₁ t (Ioo_subset_Icc_self ht)).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
        (((hnc.mono hsub₁).mul hrs₁).intervalIntegrable_of_Icc ht₁_pos.le)
      rwa [hnorm_t₁, c.start_eq, hx] at h1
    have hbd₁ : N R - N ε ≤ ∫ t in (0 : ℝ)..t₁, n ‖c.γ t‖ * ‖c.γ' t‖ := by
      have h1 : -(∫ t in (0 : ℝ)..t₁, n ‖c.γ t‖ * radSpeed c.γ c.γ' t) ≤
          ∫ t in (0 : ℝ)..t₁, n ‖c.γ t‖ * ‖c.γ' t‖ := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_mono_on ht₁_pos.le
          (((hnc.mono hsub₁).mul hrs₁).neg.intervalIntegrable_of_Icc ht₁_pos.le)
          ((hfc.mono hsub₁).intervalIntegrable_of_Icc ht₁_pos.le) fun t ht => ?_
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left
          ((neg_le_abs _).trans (abs_radSpeed_le_norm (hne₁ t ht)))
          (hnn _ ⟨norm_nonneg _, c.in_ball t (hsub₁ ht)⟩)
      linarith
    have hsub₂ : Icc t₂ 1 ⊆ I := Icc_subset_Icc_left (ht₀.1.trans ht₂_mem.1.1)
    have hne₂ : ∀ t ∈ Icc t₂ 1, c.γ t ≠ 0 := fun t ht =>
      norm_pos_iff.1 (hε.1.trans_le (hnorm₂ t ht))
    have hNγ₂ : ∀ t ∈ Icc t₂ 1,
        HasDerivWithinAt (fun s => N ‖c.γ s‖) (n ‖c.γ t‖ * radSpeed c.γ c.γ' t) (Icc t₂ 1) t := by
      intro t ht
      have h1 := HasDerivAt.comp_hasDerivWithinAt (h₂ := N) t (hNd ‖c.γ t‖)
        (hasDerivWithinAt_norm_curve ((c.hasDeriv t (hsub₂ ht)).mono hsub₂) (hne₂ t ht))
      rwa [nClamp_eq ⟨norm_nonneg _, c.in_ball t (hsub₂ ht)⟩] at h1
    have hrs₂ : ContinuousOn (radSpeed c.γ c.γ') (Icc t₂ 1) :=
      ((hγc.mono hsub₂).inner (c.cont_deriv.mono hsub₂)).div (hNc.mono hsub₂)
        fun t ht => norm_ne_zero_iff.2 (hne₂ t ht)
    have hftc₂ : ∫ t in t₂..1, n ‖c.γ t‖ * radSpeed c.γ c.γ' t = N R - N ε := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht₂_lt.le
        (fun t ht => (hNγ₂ t ht).continuousWithinAt)
        (fun t ht => ((hNγ₂ t (Ioo_subset_Icc_self ht)).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
        (((hnc.mono hsub₂).mul hrs₂).intervalIntegrable_of_Icc ht₂_lt.le)
      rwa [hnorm_t₂, c.end_eq, hy] at h1
    have hbd₂ : N R - N ε ≤ ∫ t in t₂..1, n ‖c.γ t‖ * ‖c.γ' t‖ := by
      rw [← hftc₂]
      refine intervalIntegral.integral_mono_on ht₂_lt.le
        (((hnc.mono hsub₂).mul hrs₂).intervalIntegrable_of_Icc ht₂_lt.le)
        ((hfc.mono hsub₂).intervalIntegrable_of_Icc ht₂_lt.le) fun t ht =>
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_radSpeed_le_norm (hne₂ t ht)))
          (hnn _ ⟨norm_nonneg _, c.in_ball t (hsub₂ ht)⟩)
    have ht₁₂ : t₁ ≤ t₂ := ht₁_mem.1.2.trans ht₂_mem.1.1
    have hi_01 := hfi.mono_set (by
      rw [uIcc_of_le ht₁_pos.le, uIcc_of_le zero_le_one]; exact hsub₁)
    have hi_12 := hfi.mono_set (by
      rw [uIcc_of_le ht₁₂, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc ht₁_pos.le ht₂_lt.le)
    have hi_21 := hfi.mono_set (by
      rw [uIcc_of_le ht₂_lt.le, uIcc_of_le zero_le_one]; exact hsub₂)
    have hmid : 0 ≤ ∫ t in t₁..t₂, n ‖c.γ t‖ * ‖c.γ' t‖ :=
      intervalIntegral.integral_nonneg ht₁₂ fun t ht =>
        mul_nonneg (hnn _ ⟨norm_nonneg _, c.in_ball t ⟨ht₁_pos.le.trans ht.1,
          ht.2.trans ht₂_lt.le⟩⟩) (norm_nonneg _)
    have htot : (∫ t in (0 : ℝ)..t₁, n ‖c.γ t‖ * ‖c.γ' t‖) +
        (∫ t in t₁..t₂, n ‖c.γ t‖ * ‖c.γ' t‖) +
        (∫ t in t₂..1, n ‖c.γ t‖ * ‖c.γ' t‖) = radialLen n c.γ c.γ' := by
      rw [intervalIntegral.integral_add_adjacent_intervals hi_01 hi_12,
        intervalIntegral.integral_add_adjacent_intervals (hi_01.trans hi_12) hi_21, radialLen]
    linarith
  rw [← hNR]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := min (R / 2) (δ / (2 * C)) with hεdef
  have hεI : ε ∈ Ioo 0 R :=
    ⟨lt_min (by positivity) (by positivity), (min_le_left _ _).trans_lt (by linarith)⟩
  have h1 := hstep ε hεI
  have h2 := hNbdd ε hεI
  have h3 : 2 * C * ε ≤ δ := by
    calc 2 * C * ε ≤ 2 * C * (δ / (2 * C)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = δ := by field_simp
  linarith

theorem index_nonneg_of_strictMono {n : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hn : ContinuousOn n (Icc 0 R)) (hm : StrictMonoOn (rho n) (Icc 0 R)) :
    ∀ r ∈ Icc 0 R, 0 ≤ n r := by
  have hpos : ∀ r ∈ Ioc 0 R, 0 ≤ n r := fun r hr => by
    have h1 := hm ⟨le_rfl, hR.le⟩ ⟨hr.1.le, hr.2⟩ hr.1
    rw [rho_zero, rho] at h1
    exact (pos_of_mul_pos_right h1 hr.1.le).le
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hlt
  · have hcl : (0 : ℝ) ∈ closure (Ioc 0 R) := by rw [closure_Ioc hR.ne]; exact ⟨le_rfl, hR.le⟩
    have hne : (𝓝[Ioc 0 R] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have ht : Tendsto n (𝓝[Ioc 0 R] 0) (𝓝 (n 0)) :=
      (hn 0 ⟨le_rfl, hR.le⟩).mono_left (nhdsWithin_mono 0 Ioc_subset_Icc_self)
    exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall hpos)
  · exact hpos r ⟨hlt, hr.2⟩

theorem delayTime_zero_eq {n : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hm : StrictMonoOn (rho n) (Icc 0 R)) :
    delayTime n R 0 = 2 * ∫ r in (0 : ℝ)..R, n r := by
  rw [delayTime]
  have ht0 : turn n R 0 = 0 := by
    simpa [rho_zero] using turn_rho_eq hm ⟨le_rfl, hR.le⟩
  rw [ht0]
  congr 1
  have hcongr : ∫ r in Ioo 0 R, √(rho n r ^ 2 - 0 ^ 2) / r = ∫ r in Ioo 0 R, n r := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hρ : 0 < rho n r := by
      have := hm ⟨le_rfl, hR.le⟩ ⟨hr.1.le, hr.2.le⟩ hr.1; rwa [rho_zero] at this
    rw [zero_pow two_ne_zero, sub_zero, sqrt_sq hρ.le, rho, mul_div_cancel_left₀ _ hr.1.ne']
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]

theorem delayTime_le_delayTime_zero {n : ℝ → ℝ} {R q : ℝ} (hR : 0 < R)
    (hn : ContinuousOn n (Icc 0 R)) (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hq : q ∈ Ioo 0 (rho n R)) :
    delayTime n R q ≤ delayTime n R 0 := by
  rw [delayTime_zero_eq hR hm, delayTime, intervalIntegral.integral_of_le hR.le,
    integral_Ioc_eq_integral_Ioo]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  have hnn := index_nonneg_of_strictMono hR hn hm
  have hint_n : IntegrableOn n (Ioo 0 R) := hn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hsub : Ioo (turn n R q) R ⊆ Ioo 0 R :=
    Ioo_subset_Ioo_left (turn_nonneg hR.le hq.1.le)
  have hint_sub : IntegrableOn n (Ioo (turn n R q) R) := hint_n.mono_set hsub
  have hcE := rhoE_continuous hR.le hn
  have hmeas : Measurable fun r => √(rhoE n R r ^ 2 - q ^ 2) / r := by
    have := hcE.measurable; fun_prop
  have hle_pt : ∀ r ∈ Ioo (turn n R q) R, √(rhoE n R r ^ 2 - q ^ 2) / r ≤ n r := by
    intro r hr
    obtain ⟨hr0, hrI, hqr⟩ := mem_ray_domain hR.le hn hm hq.1.le hr
    have hρ0 : 0 < rhoE n R r := hq.1.trans hqr
    calc √(rhoE n R r ^ 2 - q ^ 2) / r
        ≤ √(rhoE n R r ^ 2) / r :=
          div_le_div_of_nonneg_right (sqrt_le_sqrt (by nlinarith)) hr0.le
      _ = rhoE n R r / r := by rw [sqrt_sq hρ0.le]
      _ = n r := by rw [rhoE_eq hrI, rho, mul_div_cancel_left₀ _ hr0.ne']
  have hint_g : IntegrableOn (fun r => √(rhoE n R r ^ 2 - q ^ 2) / r) (Ioo (turn n R q) R) := by
    refine Integrable.mono' hint_sub hmeas.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr => ?_))
    have hr0 : 0 < r := (turn_nonneg hR.le hq.1.le).trans_lt hr.1
    rw [Real.norm_of_nonneg (div_nonneg (sqrt_nonneg _) hr0.le)]
    exact hle_pt r hr
  rw [setIntegral_rhoE hR.le hq.1.le (fun r x => √(x ^ 2 - q ^ 2) / r)]
  calc ∫ r in Ioo (turn n R q) R, √(rhoE n R r ^ 2 - q ^ 2) / r
      ≤ ∫ r in Ioo (turn n R q) R, n r :=
        setIntegral_mono_on hint_g hint_sub measurableSet_Ioo hle_pt
    _ ≤ ∫ r in Ioo 0 R, n r :=
        setIntegral_mono_set hint_n
          ((ae_restrict_iff' measurableSet_Ioo).2
            (Eventually.of_forall fun r hr => hnn r ⟨hr.1.le, hr.2.le⟩))
          (Eventually.of_forall hsub)

/-- **Global Legendre minimization.** When `rayAngle n R` is antitone on `(0, ρ(R))`, for every
`p₀ ∈ (0, ρ(R))` with finite time integral and every `q ∈ [0, ρ(R)]`,
`rayTime n R p₀ ≤ delayTime n R q + q * rayAngle n R p₀`. -/
theorem delayTime_add_mul_ge_rayTime {n : ℝ → ℝ} {R p₀ q : ℝ} (hR : 0 < R)
    (hn : ContinuousOn n (Icc 0 R)) (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hanti : AntitoneOn (rayAngle n R) (Ioo 0 (rho n R)))
    (hp₀ : p₀ ∈ Ioo 0 (rho n R)) (hf₀ : timeL n R p₀ ≠ ⊤) (hq : q ∈ Icc 0 (rho n R)) :
    rayTime n R p₀ ≤ delayTime n R q + q * rayAngle n R p₀ := by
  have hP0 : 0 < rho n R := hp₀.1.trans hp₀.2
  have hT₀ := rayTime_eq_delay_add hR.le hn hm hp₀.1 hf₀
  have hint_case : ∀ q' ∈ Ioo 0 (rho n R),
      rayTime n R p₀ ≤ delayTime n R q' + q' * rayAngle n R p₀ := by
    intro q' hq'
    rcases lt_trichotomy q' p₀ with hlt | rfl | hgt
    · obtain ⟨hiq, eqq⟩ := delayTime_eq_integral_rayAngle hR hn hm hq'
      obtain ⟨-, eqp⟩ := delayTime_eq_integral_rayAngle hR hn hm hp₀
      have hii : IntervalIntegrable (rayAngle n R) volume q' (rho n R) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hq'.2.le).2 hiq
      have hi1 := hii.mono_set (by
        rw [uIcc_of_le hlt.le, uIcc_of_le hq'.2.le]; exact Icc_subset_Icc_right hp₀.2.le)
      have hi2 := hii.mono_set (by
        rw [uIcc_of_le hp₀.2.le, uIcc_of_le hq'.2.le]; exact Icc_subset_Icc_left hlt.le)
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hq'.2.le,
        ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2] at eqq
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp₀.2.le] at eqp
      have hlo : (p₀ - q') * rayAngle n R p₀ ≤ ∫ s in q'..p₀, rayAngle n R s := by
        have := intervalIntegral.integral_mono_on hlt.le intervalIntegrable_const hi1
          fun s hs => hanti ⟨hq'.1.trans_le hs.1, hs.2.trans_lt hp₀.2⟩ hp₀ hs.2
        simpa [intervalIntegral.integral_const] using this
      linarith
    · linarith
    · obtain ⟨hip, eqp⟩ := delayTime_eq_integral_rayAngle hR hn hm hp₀
      obtain ⟨-, eqq⟩ := delayTime_eq_integral_rayAngle hR hn hm hq'
      have hii : IntervalIntegrable (rayAngle n R) volume p₀ (rho n R) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hp₀.2.le).2 hip
      have hi1 := hii.mono_set (by
        rw [uIcc_of_le hgt.le, uIcc_of_le hp₀.2.le]; exact Icc_subset_Icc_right hq'.2.le)
      have hi2 := hii.mono_set (by
        rw [uIcc_of_le hq'.2.le, uIcc_of_le hp₀.2.le]; exact Icc_subset_Icc_left hgt.le)
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp₀.2.le,
        ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2] at eqp
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hq'.2.le] at eqq
      have hhi : ∫ s in p₀..q', rayAngle n R s ≤ (q' - p₀) * rayAngle n R p₀ := by
        have := intervalIntegral.integral_mono_on hgt.le hi1 intervalIntegrable_const
          fun s hs => hanti hp₀ ⟨hp₀.1.trans_le hs.1, hs.2.trans_lt hq'.2⟩ hs.1
        simpa [intervalIntegral.integral_const] using this
      linarith
  rcases eq_or_lt_of_le hq.1 with rfl | hq0
  · rw [zero_mul, add_zero]
    have hA0 : 0 ≤ rayAngle n R p₀ := by
      rw [rayAngle]
      exact mul_nonneg (by linarith [hp₀.1])
        (setIntegral_nonneg measurableSet_Ioo fun r hr => by
          have hr0 : 0 < r := (turn_nonneg hR.le hp₀.1.le).trans_lt hr.1
          positivity)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set q' := min (rho n R / 2) (ε / (rayAngle n R p₀ + 1)) with hq'def
    have hq'I : q' ∈ Ioo 0 (rho n R) :=
      ⟨lt_min (by positivity) (by positivity), (min_le_left _ _).trans_lt (by linarith)⟩
    have h1 := hint_case q' hq'I
    have h2 := delayTime_le_delayTime_zero hR hn hm hq'I
    have h3 : q' * rayAngle n R p₀ ≤ ε := by
      have hq'le : q' ≤ ε / (rayAngle n R p₀ + 1) := min_le_right _ _
      calc q' * rayAngle n R p₀
          ≤ ε / (rayAngle n R p₀ + 1) * rayAngle n R p₀ :=
            mul_le_mul_of_nonneg_right hq'le hA0
        _ ≤ ε / (rayAngle n R p₀ + 1) * (rayAngle n R p₀ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ε := by field_simp
    linarith
  · rcases eq_or_lt_of_le hq.2 with rfl | hqP
    · have hdP : delayTime n R (rho n R) = 0 := by
        rw [delayTime, turn_rho_eq hm ⟨hR.le, le_rfl⟩, Ioo_self, setIntegral_empty, mul_zero]
      rw [hdP, zero_add]
      obtain ⟨hip, eqp⟩ := delayTime_eq_integral_rayAngle hR hn hm hp₀
      have hconst : IntegrableOn (fun _ : ℝ => rayAngle n R p₀) (Ioo p₀ (rho n R)) :=
        integrableOn_const (by simp)
      have hhi : delayTime n R p₀ ≤ (rho n R - p₀) * rayAngle n R p₀ := by
        rw [eqp]
        calc ∫ s in Ioo p₀ (rho n R), rayAngle n R s
            ≤ ∫ _ in Ioo p₀ (rho n R), rayAngle n R p₀ :=
              setIntegral_mono_on hip hconst measurableSet_Ioo
                fun s hs => hanti hp₀ ⟨hp₀.1.trans hs.1, hs.2⟩ hs.1.le
          _ = (rho n R - p₀) * rayAngle n R p₀ := by
              rw [setIntegral_const, Real.volume_real_Ioo_of_le hp₀.2.le, smul_eq_mul]
      linarith
    · exact hint_case q ⟨hq0, hqP⟩

/-- **Antipodal Legendre minimization.** When `rayAngle n R ≤ π` on `(0, ρ(R))`, for every
`q ∈ [0, ρ(R)]`, `delayTime n R 0 ≤ delayTime n R q + q * π`. -/
theorem delayTime_add_mul_pi_ge {n : ℝ → ℝ} {R q : ℝ} (hR : 0 < R)
    (hn : ContinuousOn n (Icc 0 R)) (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hle_pi : ∀ s ∈ Ioo 0 (rho n R), rayAngle n R s ≤ π) (hq : q ∈ Icc 0 (rho n R)) :
    delayTime n R 0 ≤ delayTime n R q + q * π := by
  have hP0 : 0 < rho n R := by
    have := hm ⟨le_rfl, hR.le⟩ ⟨hR.le, le_rfl⟩ hR; rwa [rho_zero] at this
  rcases eq_or_lt_of_le hq.1 with rfl | hq0
  · simp
  have hbound_eps : ∀ ε ∈ Ioo 0 q, delayTime n R ε ≤ delayTime n R q + q * π := by
    intro ε hε
    have hεP : ε < rho n R := hε.2.trans_le hq.2
    obtain ⟨hiε, eqε⟩ := delayTime_eq_integral_rayAngle hR hn hm ⟨hε.1, hεP⟩
    rcases eq_or_lt_of_le hq.2 with rfl | hqP
    · have hdP : delayTime n R (rho n R) = 0 := by
        rw [delayTime, turn_rho_eq hm ⟨hR.le, le_rfl⟩, Ioo_self, setIntegral_empty, mul_zero]
      rw [hdP, zero_add, eqε]
      have hconst : IntegrableOn (fun _ : ℝ => π) (Ioo ε (rho n R)) :=
        integrableOn_const (by simp)
      calc ∫ s in Ioo ε (rho n R), rayAngle n R s
          ≤ ∫ _ in Ioo ε (rho n R), π :=
            setIntegral_mono_on hiε hconst measurableSet_Ioo
              fun s hs => hle_pi s ⟨hε.1.trans hs.1, hs.2⟩
        _ = (rho n R - ε) * π := by
            rw [setIntegral_const, Real.volume_real_Ioo_of_le hεP.le, smul_eq_mul]
        _ ≤ rho n R * π := by nlinarith [pi_pos, hε.1]
    · obtain ⟨-, eqq⟩ := delayTime_eq_integral_rayAngle hR hn hm ⟨hq0, hqP⟩
      have hii : IntervalIntegrable (rayAngle n R) volume ε (rho n R) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hεP.le).2 hiε
      have hi1 := hii.mono_set (by
        rw [uIcc_of_le hε.2.le, uIcc_of_le hεP.le]; exact Icc_subset_Icc_right hqP.le)
      have hi2 := hii.mono_set (by
        rw [uIcc_of_le hqP.le, uIcc_of_le hεP.le]; exact Icc_subset_Icc_left hε.2.le)
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hεP.le,
        ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2] at eqε
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hqP.le] at eqq
      have hhi : ∫ s in ε..q, rayAngle n R s ≤ (q - ε) * π := by
        have := intervalIntegral.integral_mono_on hε.2.le hi1 intervalIntegrable_const
          fun s hs => hle_pi s ⟨hε.1.trans_le hs.1, hs.2.trans_lt hqP⟩
        simpa [intervalIntegral.integral_const] using this
      nlinarith [pi_pos, hε.1]
  have hdelta : ∀ δ ∈ Ioo 0 R, 2 * ∫ r in δ..R, n r ≤ delayTime n R q + q * π := by
    intro δ hδ
    have hqδ : 0 < rho n δ := by
      have := hm ⟨le_rfl, hR.le⟩ ⟨hδ.1.le, hδ.2.le⟩ hδ.1; rwa [rho_zero] at this
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hδ0 : 0 < δ := hδ.1
    set ε := min (min (q / 2) (rho n δ / 2)) (η * δ / (2 * R)) with hεdef
    have hε0 : 0 < ε := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
    have hεq : ε < q := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    have hεrδ : ε < rho n δ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
    have hturn : turn n R ε < δ :=
      (turn_lt_iff hR.le hn hm hε0.le ⟨hδ.1.le, hδ.2.le⟩).2 hεrδ
    have hsub : Ioo δ R ⊆ Ioo (turn n R ε) R := Ioo_subset_Ioo_left hturn.le
    have hcE := rhoE_continuous hR.le hn
    have hmeas : Measurable fun r => √(rhoE n R r ^ 2 - ε ^ 2) / r := by
      have := hcE.measurable; fun_prop
    have hint_n_full : IntegrableOn n (Ioo 0 R) :=
      hn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint_g : IntegrableOn (fun r => √(rhoE n R r ^ 2 - ε ^ 2) / r)
        (Ioo (turn n R ε) R) := by
      refine Integrable.mono'
        (hint_n_full.mono_set (Ioo_subset_Ioo_left (turn_nonneg hR.le hε0.le)))
        hmeas.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr => ?_))
      obtain ⟨hr0, hrI, hεr⟩ := mem_ray_domain hR.le hn hm hε0.le hr
      rw [Real.norm_of_nonneg (div_nonneg (sqrt_nonneg _) hr0.le)]
      calc √(rhoE n R r ^ 2 - ε ^ 2) / r
          ≤ √(rhoE n R r ^ 2) / r :=
            div_le_div_of_nonneg_right (sqrt_le_sqrt (by nlinarith)) hr0.le
        _ = rhoE n R r / r := by rw [sqrt_sq (hε0.trans hεr).le]
        _ = n r := by rw [rhoE_eq hrI, rho, mul_div_cancel_left₀ _ hr0.ne']
    have hpt : ∀ r ∈ Ioo δ R, n r - ε / δ ≤ √(rhoE n R r ^ 2 - ε ^ 2) / r := by
      intro r hr
      have hr0 : 0 < r := hδ.1.trans hr.1
      have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
      have hρr : ε ≤ rho n r := hεrδ.le.trans (hm.monotoneOn ⟨hδ.1.le, hδ.2.le⟩ hrI hr.1.le)
      have hsqrt : rho n r - ε ≤ √(rho n r ^ 2 - ε ^ 2) := by
        rw [Real.le_sqrt (sub_nonneg.2 hρr) (by nlinarith)]
        nlinarith
      have h1 : n r - ε / r ≤ √(rho n r ^ 2 - ε ^ 2) / r := by
        rw [show n r - ε / r = (rho n r - ε) / r by
          rw [rho, sub_div, mul_div_cancel_left₀ _ hr0.ne']]
        exact div_le_div_of_nonneg_right hsqrt hr0.le
      have h2 : ε / r ≤ ε / δ := div_le_div_of_nonneg_left hε0.le hδ.1 hr.1.le
      rw [rhoE_eq hrI]
      linarith
    have hint_lo : IntegrableOn (fun r => n r - ε / δ) (Ioo δ R) :=
      (hint_n_full.mono_set (Ioo_subset_Ioo_left hδ.1.le)).sub (integrableOn_const (by simp))
    have hmono1 : ∫ r in Ioo δ R, (n r - ε / δ) ≤
        ∫ r in Ioo (turn n R ε) R, √(rhoE n R r ^ 2 - ε ^ 2) / r := by
      calc ∫ r in Ioo δ R, (n r - ε / δ)
          ≤ ∫ r in Ioo δ R, √(rhoE n R r ^ 2 - ε ^ 2) / r :=
            setIntegral_mono_on hint_lo (hint_g.mono_set hsub) measurableSet_Ioo hpt
        _ ≤ ∫ r in Ioo (turn n R ε) R, √(rhoE n R r ^ 2 - ε ^ 2) / r :=
            setIntegral_mono_set hint_g
              ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr =>
                div_nonneg (sqrt_nonneg _) ((turn_nonneg hR.le hε0.le).trans hr.1.le)))
              (Eventually.of_forall hsub)
    have hsub_int : ∫ r in Ioo δ R, (n r - ε / δ) =
        (∫ r in δ..R, n r) - (R - δ) * (ε / δ) := by
      rw [integral_sub (hint_n_full.mono_set (Ioo_subset_Ioo_left hδ.1.le))
        (integrableOn_const (by simp)), setIntegral_const,
        Real.volume_real_Ioo_of_le hδ.2.le, smul_eq_mul,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ.2.le]
    have hd_eq : delayTime n R ε =
        2 * ∫ r in Ioo (turn n R ε) R, √(rhoE n R r ^ 2 - ε ^ 2) / r := by
      rw [delayTime, setIntegral_rhoE hR.le hε0.le (fun r x => √(x ^ 2 - ε ^ 2) / r)]
    have h2R : 2 * (R - δ) * (ε / δ) ≤ η := by
      have hε_le : ε ≤ η * δ / (2 * R) := min_le_right _ _
      calc 2 * (R - δ) * (ε / δ)
          ≤ 2 * R * (ε / δ) := by nlinarith [div_nonneg hε0.le hδ.1.le, hδ.1]
        _ ≤ 2 * R * ((η * δ / (2 * R)) / δ) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hε_le hδ.1.le) (by positivity)
        _ = η := by field_simp [hR.ne', hδ0.ne']
    have hbe := hbound_eps ε ⟨hε0, hεq⟩
    linarith
  rw [delayTime_zero_eq hR hm]
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hn
  set C := max C₀ 1 with hCdef
  have hCpos : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine le_of_forall_pos_le_add fun η hη => ?_
  set δ := min (R / 2) (η / (2 * C)) with hδdef
  have hδI : δ ∈ Ioo 0 R :=
    ⟨lt_min (by positivity) (by positivity), (min_le_left _ _).trans_lt (by linarith)⟩
  have h1 := hdelta δ hδI
  have hi0 : IntervalIntegrable n volume 0 δ :=
    (hn.mono (Icc_subset_Icc_right hδI.2.le)).intervalIntegrable_of_Icc hδI.1.le
  have hi1 : IntervalIntegrable n volume δ R :=
    (hn.mono (Icc_subset_Icc_left hδI.1.le)).intervalIntegrable_of_Icc hδI.2.le
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi0 hi1
  have hhead : ∫ r in (0 : ℝ)..δ, n r ≤ C * δ := by
    have := intervalIntegral.integral_mono_on hδI.1.le hi0
      (intervalIntegrable_const (c := C)) fun r hr =>
      (Real.le_norm_self _).trans ((hC₀ r ⟨hr.1, hr.2.trans hδI.2.le⟩).trans (le_max_left _ _))
    simpa [intervalIntegral.integral_const, mul_comm] using this
  have h2C : 2 * C * δ ≤ η := by
    calc 2 * C * δ ≤ 2 * C * (η / (2 * C)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = η := by field_simp
  linarith

/-- **Complete lower bound for all `C¹` curves** (origin-avoiding and origin-crossing): if
`angle x y = rayAngle n R p₀`, then `rayTime n R p₀ ≤ radialLen n c.γ c.γ'`. -/
theorem radialLen_ge_rayTime_of_antitone {n : ℝ → ℝ} {R p₀ : ℝ} {x y : V} (hR : 0 < R)
    (hn : ContinuousOn n (Icc 0 R)) (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hanti : AntitoneOn (rayAngle n R) (Ioo 0 (rho n R)))
    (hp₀ : p₀ ∈ Ioo 0 (rho n R)) (hf₀ : timeL n R p₀ ≠ ⊤)
    (hx : ‖x‖ = R) (hy : ‖y‖ = R) (hang : angle x y = rayAngle n R p₀)
    (c : AdmissibleRadialCurve R x y) :
    rayTime n R p₀ ≤ radialLen n c.γ c.γ' := by
  by_cases hhit : ∃ t₀ ∈ Icc (0 : ℝ) 1, c.γ t₀ = 0
  · have h1 := radialLen_ge_of_origin hR hn (index_nonneg_of_strictMono hR hn hm) hx hy c hhit
    have h2 := delayTime_add_mul_ge_rayTime hR hn hm hanti hp₀ hf₀
      ⟨le_rfl, (hp₀.1.trans hp₀.2).le⟩
    rw [zero_mul, add_zero, delayTime_zero_eq hR hm] at h2
    exact h2.trans h1
  · push Not at hhit
    have hγc : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
    have hNc : ContinuousOn (fun t => ‖c.γ t‖) (Icc 0 1) := hγc.norm
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 zero_le_one⟩ hNc
    have h1 := radialLen_ge hR hn hm c.hasDeriv c.cont_deriv hhit c.in_ball
      (by rw [c.start_eq, hx]) (by rw [c.end_eq, hy]) ht₀ fun t ht => hmin ht
    rw [c.start_eq, c.end_eq, hang] at h1
    have hqI : rho n ‖c.γ t₀‖ ∈ Icc 0 (rho n R) := by
      have hrI : ‖c.γ t₀‖ ∈ Icc 0 R := ⟨norm_nonneg _, c.in_ball t₀ ht₀⟩
      exact ⟨by simpa [rho_zero] using hm.monotoneOn ⟨le_rfl, hR.le⟩ hrI hrI.1,
        hm.monotoneOn hrI ⟨hR.le, le_rfl⟩ hrI.2⟩
    exact (delayTime_add_mul_ge_rayTime hR hn hm hanti hp₀ hf₀ hqI).trans h1

/-- **Complete antipodal lower bound** for all `C¹` curves from `x` to `-x`. -/
theorem radialLen_ge_delayTime_zero_of_antipodal {n : ℝ → ℝ} {R : ℝ} {x : V} (hR : 0 < R)
    (hn : ContinuousOn n (Icc 0 R)) (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hle_pi : ∀ s ∈ Ioo 0 (rho n R), rayAngle n R s ≤ π)
    (hx : ‖x‖ = R) (c : AdmissibleRadialCurve R x (-x)) :
    delayTime n R 0 ≤ radialLen n c.γ c.γ' := by
  have hy : ‖-x‖ = R := by rwa [norm_neg]
  by_cases hhit : ∃ t₀ ∈ Icc (0 : ℝ) 1, c.γ t₀ = 0
  · rw [delayTime_zero_eq hR hm]
    exact radialLen_ge_of_origin hR hn (index_nonneg_of_strictMono hR hn hm) hx hy c hhit
  · push Not at hhit
    have hγc : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
    have hNc : ContinuousOn (fun t => ‖c.γ t‖) (Icc 0 1) := hγc.norm
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 zero_le_one⟩ hNc
    have h1 := radialLen_ge hR hn hm c.hasDeriv c.cont_deriv hhit c.in_ball
      (by rw [c.start_eq, hx]) (by rw [c.end_eq, hy]) ht₀ fun t ht => hmin ht
    have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hx; linarith
    rw [c.start_eq, c.end_eq, angle_self_neg_of_ne_zero hx0] at h1
    have hqI : rho n ‖c.γ t₀‖ ∈ Icc 0 (rho n R) := by
      have hrI : ‖c.γ t₀‖ ∈ Icc 0 R := ⟨norm_nonneg _, c.in_ball t₀ ht₀⟩
      exact ⟨by simpa [rho_zero] using hm.monotoneOn ⟨le_rfl, hR.le⟩ hrI hrI.1,
        hm.monotoneOn hrI ⟨hR.le, le_rfl⟩ hrI.2⟩
    exact (delayTime_add_mul_pi_ge hR hn hm hle_pi hqI).trans h1

/-! ## Section 2: Explicit `C¹` Clairaut ray curve and exact boundary distance -/

/-- Inverse of a strictly increasing continuous function on a compact interval `[a, b]`. -/
theorem exists_strictMono_inv {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b)) :
    ∃ g : ℝ → ℝ, (∀ y ∈ Icc (f a) (f b), g y ∈ Icc a b ∧ f (g y) = y) ∧
      (∀ x ∈ Icc a b, g (f x) = x) ∧ StrictMonoOn g (Icc (f a) (f b)) ∧
      ContinuousOn g (Icc (f a) (f b)) := by
  let g : ℝ → ℝ := fun y => sSup {x ∈ Icc a b | f x ≤ y}
  have hg_mem : ∀ y ∈ Icc (f a) (f b), g y ∈ Icc a b ∧ f (g y) = y := by
    intro y hy
    set S := {x ∈ Icc a b | f x ≤ y} with hS
    have hne : S.Nonempty := ⟨a, ⟨le_rfl, hab⟩, hy.1⟩
    have hbdd : BddAbove S := ⟨b, fun _ hx => hx.1.2⟩
    have hcl : IsClosed S := by
      have h2 := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := y))
      convert h2 using 1; ext x; rfl
    have hm' : g y ∈ S := hcl.csSup_mem hne hbdd
    refine ⟨hm'.1, le_antisymm hm'.2 ?_⟩
    by_contra hlt
    push Not at hlt
    have hgb : g y < b := by
      rcases eq_or_lt_of_le hm'.1.2 with h | h
      · rw [h] at hlt; linarith [hy.2]
      · exact h
    have hev : ∀ᶠ x in 𝓝[Icc a b] (g y), f x < y :=
      (hc (g y) hm'.1).eventually (Iio_mem_nhds hlt)
    have hle_f : 𝓝[Ioo (g y) b] (g y) ≤ 𝓝[Icc a b] (g y) :=
      nhdsWithin_mono (g y) fun x hx => ⟨hm'.1.1.trans hx.1.le, hx.2.le⟩
    have hne_f : (𝓝[Ioo (g y) b] (g y)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1
        (by rw [closure_Ioo hgb.ne]; exact ⟨le_rfl, hgb.le⟩)
    obtain ⟨x, hxlt, hxI⟩ := ((hev.filter_mono hle_f).and self_mem_nhdsWithin).exists
    have hxS : x ∈ S := ⟨⟨hm'.1.1.trans hxI.1.le, hxI.2.le⟩, hxlt.le⟩
    exact absurd (le_csSup hbdd hxS) (not_le.2 hxI.1)
  have hgf : ∀ x ∈ Icc a b, g (f x) = x := fun x hx =>
    hm.injOn (hg_mem (f x) ⟨hm.monotoneOn ⟨le_rfl, hab⟩ hx hx.1,
      hm.monotoneOn hx ⟨hab, le_rfl⟩ hx.2⟩).1 hx
      (hg_mem (f x) ⟨hm.monotoneOn ⟨le_rfl, hab⟩ hx hx.1,
        hm.monotoneOn hx ⟨hab, le_rfl⟩ hx.2⟩).2
  have hg_mono : StrictMonoOn g (Icc (f a) (f b)) := by
    intro y₁ hy₁ y₂ hy₂ hlt
    by_contra hle
    push Not at hle
    have := hm.monotoneOn (hg_mem y₂ hy₂).1 (hg_mem y₁ hy₁).1 hle
    rw [(hg_mem y₂ hy₂).2, (hg_mem y₁ hy₁).2] at this
    linarith
  have hg_cont : ContinuousOn g (Icc (f a) (f b)) := by
    intro y hy
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hgx := (hg_mem y hy).1
    have hlo : ∃ δ₁ > 0, ∀ y' ∈ Icc (f a) (f b), y - δ₁ < y' → g y - ε < g y' := by
      rcases eq_or_lt_of_le hgx.1 with heq | hlt
      · refine ⟨1, one_pos, fun y' hy' _ => ?_⟩
        linarith [(hg_mem y' hy').1.1]
      · set x₁ := max a (g y - ε / 2)
        have hx₁I : x₁ ∈ Icc a b :=
          ⟨le_max_left _ _, max_le hab ((sub_le_self _ (by positivity)).trans hgx.2)⟩
        have hx₁lt : x₁ < g y := max_lt hlt (by linarith)
        have hfx₁ : f x₁ < y := by
          rw [← (hg_mem y hy).2]; exact hm hx₁I hgx hx₁lt
        refine ⟨y - f x₁, sub_pos.2 hfx₁, fun y' hy' hdist => ?_⟩
        have hy'gt : f x₁ < y' := by linarith
        have hgx' : x₁ < g y' := by
          rw [← hgf x₁ hx₁I]
          exact hg_mono ⟨hm.monotoneOn ⟨le_rfl, hab⟩ hx₁I hx₁I.1,
            hm.monotoneOn hx₁I ⟨hab, le_rfl⟩ hx₁I.2⟩ hy' hy'gt
        have : g y - ε / 2 ≤ x₁ := le_max_right _ _
        linarith
    have hhi : ∃ δ₂ > 0, ∀ y' ∈ Icc (f a) (f b), y' < y + δ₂ → g y' < g y + ε := by
      rcases eq_or_lt_of_le hgx.2 with heq | hlt
      · refine ⟨1, one_pos, fun y' hy' _ => ?_⟩
        linarith [(hg_mem y' hy').1.2]
      · set x₂ := min b (g y + ε / 2)
        have hx₂I : x₂ ∈ Icc a b :=
          ⟨le_min hab (hgx.1.trans (le_add_of_nonneg_right (by positivity))), min_le_left _ _⟩
        have hx₂gt : g y < x₂ := lt_min hlt (by linarith)
        have hfx₂ : y < f x₂ := by
          rw [← (hg_mem y hy).2]; exact hm hgx hx₂I hx₂gt
        refine ⟨f x₂ - y, sub_pos.2 hfx₂, fun y' hy' hdist => ?_⟩
        have hy'lt : y' < f x₂ := by linarith
        have hgx' : g y' < x₂ := by
          rw [← hgf x₂ hx₂I]
          exact hg_mono hy' ⟨hm.monotoneOn ⟨le_rfl, hab⟩ hx₂I hx₂I.1,
            hm.monotoneOn hx₂I ⟨hab, le_rfl⟩ hx₂I.2⟩ hy'lt
        have : x₂ ≤ g y + ε / 2 := min_le_right _ _
        linarith
    obtain ⟨δ₁, hδ₁, h1⟩ := hlo
    obtain ⟨δ₂, hδ₂, h2⟩ := hhi
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y' hy' hdist => ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist ⊢
    exact ⟨by linarith [h1 y' hy' (by linarith [min_le_left δ₁ δ₂])],
      by linarith [h2 y' hy' (by linarith [min_le_right δ₁ δ₂])]⟩
  exact ⟨g, hg_mem, hgf, hg_mono, hg_cont⟩

/-- Smooth Herglotz condition `(r n(r))' > 0` on `[0, R]` implies `StrictMonoOn (rho n)` and a
uniform positive linear growth lower bound `m * (b - a) ≤ ρ(b) - ρ(a)`. -/
theorem rho_strictMono_and_linear_lower {n ρ' : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r) :
    StrictMonoOn (rho n) (Icc 0 R) ∧
      ∃ m > 0, ∀ a ∈ Icc 0 R, ∀ b ∈ Icc 0 R, a ≤ b → m * (b - a) ≤ rho n b - rho n a := by
  have hρc : ContinuousOn (rho n) (Icc 0 R) := fun r hr => (hρd r hr).continuousWithinAt
  have hm : StrictMonoOn (rho n) (Icc 0 R) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := ρ') (convex_Icc 0 R) hρc ?_ ?_
    · intro r hr
      rw [interior_Icc] at hr
      exact ((hρd r (Ioo_subset_Icc_self hr)).hasDerivAt
        (Icc_mem_nhds hr.1 hr.2)).hasDerivWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      exact hρ'pos r (Ioo_subset_Icc_self hr)
  obtain ⟨r_min, hr_minI, hr_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 hR.le⟩ hρ'c
  refine ⟨hm, ρ' r_min, hρ'pos r_min hr_minI, fun a ha b hb hab => ?_⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (rho n) ρ' hlt
    (hρc.mono (Icc_subset_Icc ha.1 hb.2))
    fun x hx => (hρd x ⟨ha.1.trans hx.1.le, hx.2.le.trans hb.2⟩).hasDerivAt
      (Icc_mem_nhds (ha.1.trans_lt hx.1) (hx.2.trans_le hb.2))
  have hcI : c ∈ Icc 0 R := ⟨ha.1.trans hc.1.le, hc.2.le.trans hb.2⟩
  have hcm : ρ' r_min ≤ ρ' c := hr_min hcI
  rw [eq_div_iff (sub_pos.2 hlt).ne'] at hslope
  nlinarith

/-- Under the smooth Herglotz condition, both the angle and time integrands are integrable on
`(turn n R p, R]`, `timeL n R p ≠ ⊤`, and `0 < rayAngle n R p`. -/
theorem smooth_herglotz_integrability {n ρ' : ℝ → ℝ} {R p : ℝ} (hR : 0 < R)
    (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hp : p ∈ Ioo 0 (rho n R)) :
    let r_p := turn n R p
    r_p ∈ Ioo 0 R ∧ rho n r_p = p ∧
      IntegrableOn (fun r => p / (r * √(rhoE n R r ^ 2 - p ^ 2))) (Ioc r_p R) ∧
      IntegrableOn (fun r => 2 * rhoE n R r ^ 2 / (r * √(rhoE n R r ^ 2 - p ^ 2))) (Ioc r_p R) ∧
      timeL n R p ≠ ⊤ ∧ 0 < rayAngle n R p := by
  obtain ⟨hm, m, hmpos, hlin⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  have hρc : ContinuousOn (rho n) (Icc 0 R) := continuousOn_id.mul hn
  obtain ⟨r_p, hrpI, hρrp⟩ : ∃ r_p ∈ Icc 0 R, rho n r_p = p := by
    have := intermediate_value_Icc hR.le hρc
    rw [rho_zero] at this
    exact this ⟨hp.1.le, hp.2.le⟩
  have hrp0 : 0 < r_p := by
    rcases eq_or_lt_of_le hrpI.1 with rfl | h
    · rw [rho_zero] at hρrp; linarith [hp.1]
    · exact h
  have hrpR : r_p < R := by
    rcases eq_or_lt_of_le hrpI.2 with rfl | h
    · linarith [hp.2]
    · exact h
  have hturn : turn n R p = r_p := by rw [← hρrp, turn_rho_eq hm hrpI]
  have hsqrt_int : IntegrableOn (fun r : ℝ => 1 / √(r - r_p)) (Ioc r_p R) := by
    have hcont : ContinuousOn (fun r : ℝ => 2 * √(r - r_p)) (Icc r_p R) := by fun_prop
    refine intervalIntegral.integrableOn_deriv_of_nonneg hcont (fun r hr => ?_)
      (fun r hr => by have : 0 < r - r_p := sub_pos.2 hr.1; positivity)
    have hsub : 0 < r - r_p := sub_pos.2 hr.1
    have h1 := (((hasDerivAt_id' r).sub_const r_p).sqrt hsub.ne').const_mul 2
    convert h1 using 1
    have hsp : 0 < √(r - r_p) := sqrt_pos.2 hsub
    field_simp
  have hcE := rhoE_continuous hR.le hn
  have hcm := hcE.measurable
  have hdom_inv : ∀ r ∈ Ioc r_p R,
      1 / (r * √(rhoE n R r ^ 2 - p ^ 2)) ≤
        (1 / (r_p * √(2 * p * m))) * (1 / √(r - r_p)) := by
    intro r hr
    have hrI : r ∈ Icc 0 R := ⟨(hrp0.trans hr.1).le, hr.2⟩
    have hdiff : m * (r - r_p) ≤ rho n r - p := by
      rw [← hρrp]; exact hlin r_p hrpI r hrI hr.1.le
    have hρge : p ≤ rho n r := by linarith [mul_nonneg hmpos.le (sub_nonneg.2 hr.1.le)]
    have hsq : 2 * p * m * (r - r_p) ≤ rho n r ^ 2 - p ^ 2 := by
      have : rho n r ^ 2 - p ^ 2 = (rho n r + p) * (rho n r - p) := by ring
      rw [this]; nlinarith [hp.1]
    have hp0 : 0 < p := hp.1
    have hsq_rt : √(2 * p * m) * √(r - r_p) ≤ √(rho n r ^ 2 - p ^ 2) := by
      rw [← sqrt_mul (by positivity)]
      exact sqrt_le_sqrt hsq
    have hsub_pos : 0 < r - r_p := sub_pos.2 hr.1
    have hprod_pos : 0 < r_p * (√(2 * p * m) * √(r - r_p)) := by positivity
    rw [rhoE_eq hrI]
    calc 1 / (r * √(rho n r ^ 2 - p ^ 2))
        ≤ 1 / (r_p * (√(2 * p * m) * √(r - r_p))) := by
          refine one_div_le_one_div_of_le hprod_pos ?_
          exact mul_le_mul hr.1.le hsq_rt (by positivity) (hrp0.trans hr.1).le
      _ = (1 / (r_p * √(2 * p * m))) * (1 / √(r - r_p)) := by field_simp
  have hmeas_A : Measurable fun r => p / (r * √(rhoE n R r ^ 2 - p ^ 2)) := by fun_prop
  have hp0 : 0 < p := hp.1
  have hAi : IntegrableOn (fun r => p / (r * √(rhoE n R r ^ 2 - p ^ 2))) (Ioc r_p R) := by
    refine Integrable.mono' (hsqrt_int.const_mul (p * (1 / (r_p * √(2 * p * m)))))
      hmeas_A.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr => ?_))
    have hr0 : 0 < r := hrp0.trans hr.1
    rw [Real.norm_of_nonneg (by positivity), div_eq_mul_one_div p, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hdom_inv r hr) hp.1.le
  have hmeas_T : Measurable fun r => 2 * rhoE n R r ^ 2 / (r * √(rhoE n R r ^ 2 - p ^ 2)) := by
    fun_prop
  have hTi : IntegrableOn
      (fun r => 2 * rhoE n R r ^ 2 / (r * √(rhoE n R r ^ 2 - p ^ 2))) (Ioc r_p R) := by
    refine Integrable.mono'
      (hsqrt_int.const_mul (2 * rho n R ^ 2 * (1 / (r_p * √(2 * p * m)))))
      hmeas_T.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr => ?_))
    have hr0 : 0 < r := hrp0.trans hr.1
    have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2⟩
    have hρle : rhoE n R r ^ 2 ≤ rho n R ^ 2 := by
      rw [rhoE_eq hrI]
      have hρ0 : 0 ≤ rho n r := by
        simpa [rho_zero] using hm.monotoneOn ⟨le_rfl, hR.le⟩ hrI hr0.le
      exact pow_le_pow_left₀ hρ0 (hm.monotoneOn hrI ⟨hR.le, le_rfl⟩ hr.2) 2
    rw [Real.norm_of_nonneg (by positivity), mul_assoc]
    calc 2 * rhoE n R r ^ 2 / (r * √(rhoE n R r ^ 2 - p ^ 2))
        = 2 * rhoE n R r ^ 2 * (1 / (r * √(rhoE n R r ^ 2 - p ^ 2))) := by ring
      _ ≤ 2 * rho n R ^ 2 * ((1 / (r_p * √(2 * p * m))) * (1 / √(r - r_p))) :=
          mul_le_mul (by linarith) (hdom_inv r hr) (by positivity) (by positivity)
      _ = 2 * rho n R ^ 2 * (1 / (r_p * √(2 * p * m)) * (1 / √(r - r_p))) := by ring
  have htimeL : timeL n R p ≠ ⊤ := by
    rw [timeL, hturn]
    have hfin := (hTi.mono_set Ioo_subset_Ioc_self).hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr => by
        have hr0 : 0 < r := hrp0.trans hr.1; positivity))] at hfin
    exact hfin.ne
  have hApos : 0 < rayAngle n R p := by
    rw [rayAngle, setIntegral_rhoE hR.le hp.1.le (fun r x => 1 / (r * √(x ^ 2 - p ^ 2))), hturn,
      ← integral_const_mul]
    set mid := (r_p + R) / 2
    have hmid1 : r_p < mid := by dsimp only [mid]; linarith [hrpR]
    have hmid2 : mid < R := by dsimp only [mid]; linarith [hrpR]
    have hsub : Ioo mid R ⊆ Ioo r_p R := Ioo_subset_Ioo_left hmid1.le
    have hAi' : IntegrableOn (fun r => 2 * p * (1 / (r * √(rhoE n R r ^ 2 - p ^ 2))))
        (Ioo r_p R) := by
      have hAi0 : IntegrableOn (fun r => 2 * (p / (r * √(rhoE n R r ^ 2 - p ^ 2)))) (Ioo r_p R) :=
        (hAi.mono_set Ioo_subset_Ioc_self).const_mul 2
      refine hAi0.congr_fun (fun r _ => by ring) measurableSet_Ioo
    have hlow : ∀ r ∈ Ioo mid R,
        2 * p / (R * rho n R) ≤ 2 * p * (1 / (r * √(rhoE n R r ^ 2 - p ^ 2))) := by
      intro r hr
      have hr0 : 0 < r := (hrp0.trans hmid1).trans hr.1
      have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
      have hρgt : p < rho n r := by rw [← hρrp]; exact hm hrpI hrI (hmid1.trans hr.1)
      have hρle : rho n r ≤ rho n R := hm.monotoneOn hrI ⟨hR.le, le_rfl⟩ hr.2.le
      have hsq_pos : 0 < √(rho n r ^ 2 - p ^ 2) := sqrt_pos.2 (by nlinarith [hp.1])
      have hsq_le : √(rho n r ^ 2 - p ^ 2) ≤ rho n R := by
        calc √(rho n r ^ 2 - p ^ 2) ≤ √(rho n r ^ 2) := sqrt_le_sqrt (by nlinarith)
          _ = rho n r := sqrt_sq (hp.1.trans hρgt).le
          _ ≤ rho n R := hρle
      rw [rhoE_eq hrI, mul_one_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul hr.2.le hsq_le hsq_pos.le hR.le)
    have hP0 : 0 < rho n R := hp.1.trans hp.2
    have hpos_c : 0 < (R - mid) * (2 * p / (R * rho n R)) := by positivity
    calc (0 : ℝ) < (R - mid) * (2 * p / (R * rho n R)) := hpos_c
      _ = ∫ _ in Ioo mid R, 2 * p / (R * rho n R) := by
            rw [setIntegral_const, Real.volume_real_Ioo_of_le hmid2.le, smul_eq_mul]
      _ ≤ ∫ r in Ioo mid R, 2 * p * (1 / (r * √(rhoE n R r ^ 2 - p ^ 2))) :=
            setIntegral_mono_on (integrableOn_const (by simp)) (hAi'.mono_set hsub)
              measurableSet_Ioo hlow
      _ ≤ ∫ r in Ioo r_p R, 2 * p * (1 / (r * √(rhoE n R r ^ 2 - p ^ 2))) :=
            setIntegral_mono_set hAi'
              ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr => by
                have hr0 : 0 < r := hrp0.trans hr.1; positivity))
              (Eventually.of_forall hsub)
  simpa only [hturn] using ⟨⟨hrp0, hrpR⟩, hρrp, hAi, hTi, htimeL, hApos⟩

omit [CompleteSpace V] in
/-- Any two points on the sphere of radius `R > 0` separated by angle `2 Φ ∈ (0, π)` lie in the
plane spanned by an orthonormal pair `(e₁, e₂)` at angles `-Φ` and `+Φ`. -/
theorem exists_orthonormal_span_of_angle {R Φ : ℝ} {x y : V} (hR : 0 < R)
    (hx : ‖x‖ = R) (hy : ‖y‖ = R) (hΦ : Φ ∈ Ioo 0 (π / 2)) (hang : angle x y = 2 * Φ) :
    ∃ e₁ e₂ : V, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ inner ℝ e₁ e₂ = 0 ∧
      x = R • (Real.cos (-Φ) • e₁ + Real.sin (-Φ) • e₂) ∧
      y = R • (Real.cos Φ • e₁ + Real.sin Φ • e₂) := by
  set u := R⁻¹ • x with hudef
  set v := R⁻¹ • y with hvdef
  have hu : ‖u‖ = 1 := by
    rw [hudef, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), hx, inv_mul_cancel₀ hR.ne']
  have hv : ‖v‖ = 1 := by
    rw [hvdef, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), hy, inv_mul_cancel₀ hR.ne']
  have huv : inner ℝ u v = Real.cos (2 * Φ) := by
    have hcos := cos_angle x y
    rw [hang, hx, hy] at hcos
    rw [hudef, hvdef, inner_smul_left, inner_smul_right, hcos]
    simp only [conj_trivial]
    field_simp
  have hcos_pos : 0 < Real.cos Φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hΦ.1, pi_pos], hΦ.2⟩
  have hsin_pos : 0 < Real.sin Φ :=
    Real.sin_pos_of_pos_of_lt_pi hΦ.1 (by linarith [hΦ.2, pi_pos])
  set e₁ := (2 * Real.cos Φ)⁻¹ • (u + v)
  set e₂ := (2 * Real.sin Φ)⁻¹ • (v - u)
  have hsc := Real.sin_sq_add_cos_sq Φ
  have hcos2 : Real.cos (2 * Φ) = 2 * Real.cos Φ ^ 2 - 1 := Real.cos_two_mul Φ
  have hcos2' : Real.cos (2 * Φ) = 1 - 2 * Real.sin Φ ^ 2 := by linarith
  have hnuv : ‖u + v‖ = 2 * Real.cos Φ := by
    have hsq : ‖u + v‖ ^ 2 = (2 * Real.cos Φ) ^ 2 := by
      rw [norm_add_sq_real, hu, hv, huv, hcos2]; ring
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  have hnvmu : ‖v - u‖ = 2 * Real.sin Φ := by
    have hsq : ‖v - u‖ ^ 2 = (2 * Real.sin Φ) ^ 2 := by
      rw [norm_sub_sq_real, hu, hv, real_inner_comm, huv, hcos2']; ring
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  refine ⟨e₁, e₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), hnuv, inv_mul_cancel₀ (by positivity)]
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), hnvmu, inv_mul_cancel₀ (by positivity)]
  · rw [inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v u, hu, hv]
    simp only [conj_trivial]; ring
  · rw [Real.cos_neg, Real.sin_neg, neg_smul, smul_smul, smul_smul]
    have h1 : Real.cos Φ * (2 * Real.cos Φ)⁻¹ = (1 / 2 : ℝ) := by field_simp
    have h2 : Real.sin Φ * (2 * Real.sin Φ)⁻¹ = (1 / 2 : ℝ) := by field_simp
    rw [h1, h2]
    have hu_eq : (1 / 2 : ℝ) • (u + v) + -((1 / 2 : ℝ) • (v - u)) = u := by module
    rw [hu_eq, hudef, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  · rw [smul_smul, smul_smul]
    have h1 : Real.cos Φ * (2 * Real.cos Φ)⁻¹ = (1 / 2 : ℝ) := by field_simp
    have h2 : Real.sin Φ * (2 * Real.sin Φ)⁻¹ = (1 / 2 : ℝ) := by field_simp
    rw [h1, h2]
    have hv_eq : (1 / 2 : ℝ) • (u + v) + (1 / 2 : ℝ) • (v - u) = v := by module
    rw [hv_eq, hvdef, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

omit [CompleteSpace V] in
/-- **Explicit `C¹` Clairaut ray curve.** Under the smooth Herglotz condition, for any
`p ∈ (0, ρ(R))` with `rayAngle n R p < π` and any `x, y ∈ ∂B_R` with `angle x y = rayAngle n R p`,
there is an explicit `C¹` admissible curve in `B_R` joining `x` to `y` with
`radialLen n c.γ c.γ' = rayTime n R p`. -/
theorem exists_clairaut_curve {n ρ' : ℝ → ℝ} {R p : ℝ} {x y : V} (hR : 0 < R)
    (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hp : p ∈ Ioo 0 (rho n R)) (hπ : rayAngle n R p < π)
    (hx : ‖x‖ = R) (hy : ‖y‖ = R) (hang : angle x y = rayAngle n R p) :
    ∃ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = rayTime n R p := by
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  obtain ⟨hrp, hρrp, hAi, hTi, -, hApos⟩ :=
    smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
  set r_p := turn n R p with hrpdef
  set Φ := rayAngle n R p / 2 with hΦdef
  have hΦI : Φ ∈ Ioo 0 (π / 2) := ⟨by linarith, by linarith⟩
  obtain ⟨e₁, e₂, he₁, he₂, he₁₂, hx_eq, hy_eq⟩ :=
    exists_orthonormal_span_of_angle hR hx hy hΦI (by rw [hang, hΦdef]; ring)
  have hcE := rhoE_continuous hR.le hn
  set f_ψ : ℝ → ℝ := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2)) with hfψdef
  set ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, f_ψ s with hψdef
  have hψ_0 : ψ r_p = 0 := intervalIntegral.integral_same
  have hp0 : 0 < p := hp.1
  have hψ_R : ψ R = Φ := by
    dsimp only [ψ]
    rw [intervalIntegral.integral_of_le hrp.2.le, integral_Ioc_eq_integral_Ioo, hΦdef,
      rayAngle, setIntegral_rhoE hR.le hp.1.le (fun r x => 1 / (r * √(x ^ 2 - p ^ 2)))]
    have hmul : (2 * p * ∫ r in Ioo r_p R, 1 / (r * √(rhoE n R r ^ 2 - p ^ 2))) / 2 =
        ∫ r in Ioo r_p R, p / (r * √(rhoE n R r ^ 2 - p ^ 2)) := by
      rw [show 2 * p * (∫ r in Ioo r_p R, 1 / (r * √(rhoE n R r ^ 2 - p ^ 2))) / 2 =
        p * ∫ r in Ioo r_p R, 1 / (r * √(rhoE n R r ^ 2 - p ^ 2)) by ring,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ => by ring
    rw [hmul]
  have hfψ_cont : ContinuousOn f_ψ (Ioi r_p) := by
    refine continuousOn_const.div (continuousOn_id.mul
      (((hcE.pow 2).sub continuous_const).sqrt.continuousOn)) fun s hs => ?_
    have hs0 : 0 < s := hrp.1.trans hs
    have hρgt : p < rhoE n R s := by
      rcases le_or_gt s R with hle | hgt
      · rw [rhoE_eq ⟨hs0.le, hle⟩, ← hρrp]
        exact hm ⟨hrp.1.le, hrp.2.le⟩ ⟨hs0.le, hle⟩ hs
      · rw [rhoE, min_eq_left hgt.le, max_eq_right hR.le]
        exact hp.2
    have hsq : 0 < √(rhoE n R s ^ 2 - p ^ 2) := sqrt_pos.2 (by nlinarith [hp.1])
    positivity
  have hψ_cont : ContinuousOn ψ (Icc r_p R) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := r_p) (b := R)
      (f := f_ψ) (by rw [uIcc_of_le hrp.2.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hAi)
    rwa [uIcc_of_le hrp.2.le] at h1
  have hψ_deriv : ∀ r ∈ Ioc r_p R, HasDerivAt ψ (f_ψ r) r := by
    intro r hr
    have hint_r : IntervalIntegrable f_ψ volume r_p r :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).2
        (hAi.mono_set (Ioc_subset_Ioc_right hr.2))
    exact intervalIntegral.integral_hasDerivAt_right hint_r
      (hfψ_cont.stronglyMeasurableAtFilter isOpen_Ioi r hr.1)
      (hfψ_cont.continuousAt (Ioi_mem_nhds hr.1))
  have hfψ_pos : ∀ r ∈ Ioc r_p R, 0 < f_ψ r := by
    intro r hr
    have hr0 : 0 < r := hrp.1.trans hr.1
    have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2⟩
    have hρgt : p < rho n r := by rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1
    have hsq : 0 < √(rhoE n R r ^ 2 - p ^ 2) := by
      rw [rhoE_eq hrI]; exact sqrt_pos.2 (by nlinarith [hp.1])
    simp only [hfψdef]; positivity
  have hψ_mono : StrictMonoOn ψ (Icc r_p R) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := f_ψ) (convex_Icc r_p R) hψ_cont ?_ ?_
    · intro r hr; rw [interior_Icc] at hr
      exact (hψ_deriv r ⟨hr.1, hr.2.le⟩).hasDerivWithinAt
    · intro r hr; rw [interior_Icc] at hr
      exact hfψ_pos r ⟨hr.1, hr.2.le⟩
  obtain ⟨r_rad, hr_mem, hrr_inv, hr_mono, hr_cont⟩ :=
    exists_strictMono_inv hrp.2.le hψ_cont hψ_mono
  rw [hψ_0, hψ_R] at hr_mem hr_mono hr_cont
  have hr_0 : r_rad 0 = r_p := by rw [← hψ_0]; exact hrr_inv r_p ⟨le_rfl, hrp.2.le⟩
  have hr_Φ : r_rad Φ = R := by rw [← hψ_R]; exact hrr_inv R ⟨hrp.2.le, le_rfl⟩
  set g_rad : ℝ → ℝ := fun r => r * √(rhoE n R r ^ 2 - p ^ 2) / p with hgraddef
  have hgrad_cont : Continuous g_rad := by
    unfold g_rad; fun_prop
  have hgrad_0 : g_rad r_p = 0 := by
    simp [hgraddef, rhoE_eq ⟨hrp.1.le, hrp.2.le⟩, hρrp]
  have hr_deriv : ∀ β ∈ Icc 0 Φ, HasDerivWithinAt r_rad (g_rad (r_rad β)) (Icc 0 Φ) β := by
    intro β hβ
    rcases eq_or_lt_of_le hβ.1 with rfl | hβ0
    · -- Derivative at `β = 0`: `(r_rad β' - r_p) / β' → 0` by squeeze
      rw [hr_0, hgrad_0, hasDerivWithinAt_iff_tendsto_slope]
      have hset : Icc (0 : ℝ) Φ \ {0} = Ioc 0 Φ := by
        ext x; simp only [Set.mem_sdiff, mem_Icc, mem_singleton_iff, mem_Ioc]
        exact ⟨fun ⟨⟨h1, h2⟩, hne⟩ => ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩,
          fun ⟨h1, h2⟩ => ⟨⟨h1.le, h2⟩, h1.ne'⟩⟩
      rw [hset]
      have hup_tendsto : Tendsto
          (fun b => R * √(rhoE n R (r_rad b) ^ 2 - p ^ 2) / p) (𝓝[Ioc 0 Φ] 0) (𝓝 0) := by
        have h1 : Tendsto (fun b => R * √(rhoE n R (r_rad b) ^ 2 - p ^ 2) / p)
            (𝓝[Icc 0 Φ] 0) (𝓝 (R * √(rhoE n R (r_rad 0) ^ 2 - p ^ 2) / p)) := by
          have h2 : Continuous fun r => R * √(rhoE n R r ^ 2 - p ^ 2) / p := by fun_prop
          exact h2.continuousAt.comp_continuousWithinAt (hr_cont 0 ⟨le_rfl, hΦI.1.le⟩)
        have hval : R * √(rhoE n R (r_rad 0) ^ 2 - p ^ 2) / p = 0 := by
          rw [hr_0, rhoE_eq ⟨hrp.1.le, hrp.2.le⟩, hρrp]; simp
        rw [hval] at h1
        exact h1.mono_left (nhdsWithin_mono 0 Ioc_subset_Icc_self)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_tendsto ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with b hb
        rw [slope_def_field, sub_zero, hr_0]
        exact div_nonneg (sub_nonneg.2 (hr_mem b (Ioc_subset_Icc_self hb)).1.1) hb.1.le
      · filter_upwards [self_mem_nhdsWithin] with b hb
        rw [slope_def_field, sub_zero, hr_0]
        set r := r_rad b with hrdef
        have hrI' : r ∈ Icc r_p R := (hr_mem b (Ioc_subset_Icc_self hb)).1
        have hrgt : r_p < r := by
          rw [← hr_0]; exact hr_mono ⟨le_rfl, hΦI.1.le⟩ (Ioc_subset_Icc_self hb) hb.1
        have hψb : ψ r = b := (hr_mem b (Ioc_subset_Icc_self hb)).2
        have hρgt : p < rho n r := by
          rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ ⟨(hrp.1.trans hrgt).le, hrI'.2⟩ hrgt
        have hsq_pos : 0 < √(rhoE n R r ^ 2 - p ^ 2) := by
          rw [rhoE_eq ⟨(hrp.1.trans hrgt).le, hrI'.2⟩]; exact sqrt_pos.2 (by nlinarith [hp.1])
        have hlow : (r - r_p) * (p / (R * √(rhoE n R r ^ 2 - p ^ 2))) ≤ b := by
          rw [← hψb]
          dsimp only [ψ]
          rw [intervalIntegral.integral_of_le hrgt.le, integral_Ioc_eq_integral_Ioo]
          have hint_r : IntegrableOn f_ψ (Ioo r_p r) :=
            hAi.mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hrI'.2))
          calc (r - r_p) * (p / (R * √(rhoE n R r ^ 2 - p ^ 2)))
              = ∫ _ in Ioo r_p r, p / (R * √(rhoE n R r ^ 2 - p ^ 2)) := by
                  rw [setIntegral_const, Real.volume_real_Ioo_of_le hrgt.le, smul_eq_mul]
            _ ≤ ∫ s in Ioo r_p r, f_ψ s := by
                  refine setIntegral_mono_on (integrableOn_const (by simp)) hint_r
                    measurableSet_Ioo fun s hs => ?_
                  have hs0 : 0 < s := hrp.1.trans hs.1
                  have hsI : s ∈ Icc 0 R := ⟨hs0.le, hs.2.le.trans hrI'.2⟩
                  have hρsgt : p < rho n s := by
                    rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hsI hs.1
                  have hρsle : rho n s ≤ rho n r :=
                    hm.monotoneOn hsI ⟨(hrp.1.trans hrgt).le, hrI'.2⟩ hs.2.le
                  have hs_sq : 0 < √(rhoE n R s ^ 2 - p ^ 2) := by
                    rw [rhoE_eq hsI]; exact sqrt_pos.2 (by nlinarith [hp.1])
                  have hrt_le : √(rhoE n R s ^ 2 - p ^ 2) ≤ √(rhoE n R r ^ 2 - p ^ 2) := by
                    rw [rhoE_eq hsI, rhoE_eq ⟨(hrp.1.trans hrgt).le, hrI'.2⟩]
                    exact sqrt_le_sqrt (by nlinarith [hp.1])
                  simp only [hfψdef]
                  exact div_le_div_of_nonneg_left hp.1.le (by positivity)
                    (mul_le_mul (hs.2.le.trans hrI'.2) hrt_le hs_sq.le hR.le)
        rw [div_le_iff₀ hb.1]
        have hmul := mul_le_mul_of_nonneg_right hlow
          (show 0 ≤ R * √(rhoE n R r ^ 2 - p ^ 2) / p by positivity)
        calc r - r_p = (r - r_p) * (p / (R * √(rhoE n R r ^ 2 - p ^ 2))) *
              (R * √(rhoE n R r ^ 2 - p ^ 2) / p) := by field_simp [hR.ne', hp0.ne', hsq_pos.ne']
          _ ≤ b * (R * √(rhoE n R r ^ 2 - p ^ 2) / p) := hmul
          _ = R * √(rhoE n R r ^ 2 - p ^ 2) / p * b := mul_comm _ _
    · -- Derivative at `β ∈ (0, Φ]` by inverse slope
      set r := r_rad β with hrdef
      have hrI' : r ∈ Icc r_p R := (hr_mem β hβ).1
      have hrgt : r_p < r := by
        rw [← hr_0]; exact hr_mono ⟨le_rfl, hΦI.1.le⟩ hβ hβ0
      have hψd := hψ_deriv r ⟨hrgt, hrI'.2⟩
      have hfpos := hfψ_pos r ⟨hrgt, hrI'.2⟩
      have hinv_eq : (f_ψ r)⁻¹ = g_rad r := by
        simp only [hfψdef, hgraddef]; field_simp
      rw [← hinv_eq, hasDerivWithinAt_iff_tendsto_slope]
      have ht_r : Tendsto r_rad (𝓝[Icc 0 Φ \ {β}] β) (𝓝[≠] r) := by
        refine tendsto_nhdsWithin_iff.2 ⟨(hr_cont β hβ).mono_left
          (nhdsWithin_mono β sdiff_subset), ?_⟩
        filter_upwards [self_mem_nhdsWithin] with b hb
        exact fun h => hb.2 (hr_mono.injOn hb.1 hβ h)
      have hcomp := (hψd.tendsto_slope.comp ht_r).inv₀ hfpos.ne'
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with b hb
      simp only [Function.comp_apply, slope_def_field, (hr_mem b hb.1).2, hrdef,
        (hr_mem β hβ).2, inv_div]
  -- Even extension `R_sym` on `[-Φ, Φ]`
  set R_sym : ℝ → ℝ := fun a => r_rad |a| with hRsymdef
  set R_sym' : ℝ → ℝ := fun a => if 0 ≤ a then g_rad (r_rad a) else -g_rad (r_rad (-a))
    with hRsym'def
  have hRsym'_cont : ContinuousOn R_sym' (Icc (-Φ) Φ) := by
    have hR_pos : ContinuousOn R_sym' (Icc 0 Φ) :=
      (hgrad_cont.comp_continuousOn hr_cont).congr fun a ha => by
        dsimp only [R_sym']; rw [ite_eq_left ha.1]; rfl
    have hR_neg : ContinuousOn R_sym' (Icc (-Φ) 0) := by
      have h1 : ContinuousOn (fun a => -g_rad (r_rad (-a))) (Icc (-Φ) 0) :=
        (hgrad_cont.comp_continuousOn (hr_cont.comp continuousOn_neg
          fun a (ha : a ∈ Icc (-Φ) 0) => ⟨neg_nonneg.2 ha.2, neg_le.2 ha.1⟩)).neg
      refine h1.congr fun a ha => ?_
      dsimp only [R_sym']
      rcases eq_or_lt_of_le ha.2 with rfl | hlt
      · simp [hr_0, hgrad_0]
      · rw [ite_eq_right (not_le.2 hlt)]
    intro a ha
    rw [← Icc_union_Icc_eq_Icc (neg_nonpos.2 hΦI.1.le) hΦI.1.le]
    rcases lt_trichotomy a 0 with hlt | rfl | hgt
    · have hnhds : Icc (-Φ) 0 ∈ 𝓝[Icc (-Φ) 0 ∪ Icc 0 Φ] a :=
        mem_nhdsWithin.2 ⟨Iio 0, isOpen_Iio, hlt, fun x hx =>
          ⟨by rw [Icc_union_Icc_eq_Icc (neg_nonpos.2 hΦI.1.le) hΦI.1.le] at hx; exact hx.2.1,
            hx.1.le⟩⟩
      exact (hR_neg a ⟨ha.1, hlt.le⟩).mono_of_mem_nhdsWithin hnhds
    · exact (hR_neg 0 ⟨neg_nonpos.2 hΦI.1.le, le_rfl⟩).union (hR_pos 0 ⟨le_rfl, hΦI.1.le⟩)
    · have hnhds : Icc 0 Φ ∈ 𝓝[Icc (-Φ) 0 ∪ Icc 0 Φ] a :=
        mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, hgt, fun x hx =>
          ⟨hx.1.le, by
            rw [Icc_union_Icc_eq_Icc (neg_nonpos.2 hΦI.1.le) hΦI.1.le] at hx; exact hx.2.2⟩⟩
      exact (hR_pos a ⟨hgt.le, ha.2⟩).mono_of_mem_nhdsWithin hnhds
  have hRsym_deriv : ∀ a ∈ Icc (-Φ) Φ, HasDerivWithinAt R_sym (R_sym' a) (Icc (-Φ) Φ) a := by
    intro a ha
    rcases lt_trichotomy a 0 with hneg | rfl | hpos
    · have hnhds : Icc (-Φ) 0 ∈ 𝓝[Icc (-Φ) Φ] a :=
        mem_nhdsWithin.2 ⟨Iio 0, isOpen_Iio, hneg, fun x hx => ⟨hx.2.1, hx.1.le⟩⟩
      have heq : EqOn R_sym (fun x => r_rad (-x)) (Icc (-Φ) 0) := fun x hx => by
        simp [hRsymdef, abs_of_nonpos hx.2]
      have hd1 : HasDerivWithinAt (fun x => r_rad (-x)) (g_rad (r_rad (-a)) * (-1))
          (Icc (-Φ) 0) a :=
        (hr_deriv (-a) ⟨neg_nonneg.2 hneg.le, neg_le.2 ha.1⟩).comp a
          (hasDerivAt_neg a).hasDerivWithinAt
          (fun x hx => ⟨neg_nonneg.2 hx.2, neg_le.2 hx.1⟩)
      have hd2 : HasDerivWithinAt R_sym (-g_rad (r_rad (-a))) (Icc (-Φ) 0) a := by
        have := hd1.congr heq (heq ⟨ha.1, hneg.le⟩)
        simpa using this
      dsimp only [R_sym']
      rw [ite_eq_right (not_le.2 hneg)]
      exact hd2.mono_of_mem_nhdsWithin hnhds
    · have hdR : HasDerivWithinAt R_sym 0 (Icc 0 Φ) 0 := by
        have h1 := hr_deriv 0 ⟨le_rfl, hΦI.1.le⟩
        rw [hr_0, hgrad_0] at h1
        exact h1.congr (fun x hx => by simp [hRsymdef, abs_of_nonneg hx.1]) (by simp [hRsymdef])
      have hdL : HasDerivWithinAt R_sym 0 (Icc (-Φ) 0) 0 := by
        have hneg0 : HasDerivWithinAt (fun x : ℝ => -x) (-1) (Icc (-Φ) 0) 0 :=
          (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
        have h1 : HasDerivWithinAt (fun x => r_rad (-x)) (g_rad (r_rad (-0)) * (-1))
            (Icc (-Φ) 0) 0 :=
          (hr_deriv (-0) (by rw [neg_zero]; exact ⟨le_rfl, hΦI.1.le⟩)).comp (0 : ℝ) hneg0
            (fun x hx => ⟨neg_nonneg.2 hx.2, neg_le.2 hx.1⟩)
        rw [neg_zero, hr_0, hgrad_0, zero_mul] at h1
        exact h1.congr (fun x hx => by dsimp only [R_sym]; rw [abs_of_nonpos hx.2])
          (by dsimp only [R_sym]; rw [abs_zero, neg_zero])
      have hunion := hdL.union hdR
      rw [Icc_union_Icc_eq_Icc (neg_nonpos.2 hΦI.1.le) hΦI.1.le] at hunion
      dsimp only [R_sym']
      rw [ite_eq_left le_rfl, hr_0, hgrad_0]
      exact hunion
    · have hnhds : Icc 0 Φ ∈ 𝓝[Icc (-Φ) Φ] a :=
        mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, hpos, fun x hx => ⟨hx.1.le, hx.2.2⟩⟩
      have hd1 : HasDerivWithinAt R_sym (g_rad (r_rad a)) (Icc 0 Φ) a :=
        (hr_deriv a ⟨hpos.le, ha.2⟩).congr
          (fun x hx => by dsimp only [R_sym]; rw [abs_of_nonneg hx.1])
          (by dsimp only [R_sym]; rw [abs_of_nonneg hpos.le])
      dsimp only [R_sym']
      rw [ite_eq_left hpos.le]
      exact hd1.mono_of_mem_nhdsWithin hnhds
  -- Construct the `C¹` curve `γ` on `[0, 1]`
  set α : ℝ → ℝ := fun t => (2 * t - 1) * Φ with hαdef
  set u_dir : ℝ → V := fun a => Real.cos a • e₁ + Real.sin a • e₂ with hudirdef
  set w_dir : ℝ → V := fun a => (-Real.sin a) • e₁ + Real.cos a • e₂ with hwdirdef
  have hα_mem : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ Icc (-Φ) Φ := fun t ht => by
    simp only [hαdef]; exact ⟨by nlinarith [ht.1, hΦI.1], by nlinarith [ht.2, hΦI.1]⟩
  have hu_norm : ∀ a : ℝ, ‖u_dir a‖ = 1 := fun a => by
    have hsq : ‖u_dir a‖ ^ 2 = 1 := by
      rw [hudirdef, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        he₁, he₂, he₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq a]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have hw_norm : ∀ a : ℝ, ‖w_dir a‖ = 1 := fun a => by
    have hsq : ‖w_dir a‖ ^ 2 = 1 := by
      rw [hwdirdef, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        he₁, he₂, he₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq a]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have huw_orth : ∀ a : ℝ, inner ℝ (u_dir a) (w_dir a) = 0 := fun a => by
    have he₂₁ : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he₁₂]
    rw [hudirdef, hwdirdef, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      he₁, he₂, he₁₂, he₂₁]
    simp only [conj_trivial]; ring
  set γ : ℝ → V := fun t => R_sym (α t) • u_dir (α t)
  set γ' : ℝ → V := fun t => (2 * Φ) • (R_sym' (α t) • u_dir (α t) + R_sym (α t) • w_dir (α t))
  let hc_adm : AdmissibleRadialCurve R x y := {
    γ := γ
    γ' := γ'
    hasDeriv := fun t ht => by
      have hαd : HasDerivAt α (2 * Φ) t := by
        have := (((hasDerivAt_id' t).const_mul 2).sub_const 1).mul_const Φ
        convert this using 1; ring
      have hud : ∀ a : ℝ, HasDerivAt u_dir (w_dir a) a := fun a =>
        ((Real.hasDerivAt_cos a).smul_const e₁).add ((Real.hasDerivAt_sin a).smul_const e₂)
      have hprod : HasDerivWithinAt (fun a => R_sym a • u_dir a)
          (R_sym' (α t) • u_dir (α t) + R_sym (α t) • w_dir (α t)) (Icc (-Φ) Φ) (α t) := by
        rw [add_comm]
        exact (hRsym_deriv (α t) (hα_mem t ht)).smul (hud (α t)).hasDerivWithinAt
      exact hprod.scomp t hαd.hasDerivWithinAt (fun s hs => hα_mem s hs)
    cont_deriv := by
      have hαc : ContinuousOn α (Icc 0 1) := by unfold α; fun_prop
      have hRsym_c : ContinuousOn R_sym (Icc (-Φ) Φ) :=
        hr_cont.comp continuous_abs.continuousOn fun a ha => ⟨abs_nonneg a, abs_le.2 ha⟩
      have hu_c : Continuous u_dir := by unfold u_dir; fun_prop
      have hw_c : Continuous w_dir := by unfold w_dir; fun_prop
      exact continuousOn_const.smul
        (((hRsym'_cont.comp hαc hα_mem).smul (hu_c.continuousOn.comp hαc (mapsTo_univ _ _))).add
          ((hRsym_c.comp hαc hα_mem).smul (hw_c.continuousOn.comp hαc (mapsTo_univ _ _))))
    in_ball := fun t ht => by
      have hmem := (hr_mem |α t| ⟨abs_nonneg _, abs_le.2 (hα_mem t ht)⟩).1
      have hnormγ : ‖γ t‖ = R_sym (α t) := by
        change ‖R_sym (α t) • u_dir (α t)‖ = R_sym (α t)
        rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (hrp.1.le.trans hmem.1)]
      rw [hnormγ]
      exact hmem.2
    start_eq := by
      change R_sym (α 0) • u_dir (α 0) = x
      rw [show α 0 = -Φ by simp [hαdef]]
      dsimp only [R_sym, u_dir]
      rw [abs_neg, abs_of_pos hΦI.1, hr_Φ]
      exact hx_eq.symm
    end_eq := by
      change R_sym (α 1) • u_dir (α 1) = y
      rw [show α 1 = Φ by simp [hαdef]; ring]
      dsimp only [R_sym, u_dir]
      rw [abs_of_pos hΦI.1, hr_Φ]
      exact hy_eq.symm
  }
  refine ⟨hc_adm, ?_⟩
  -- Compute `radialLen n γ γ' = rayTime n R p`
  have hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      n ‖γ t‖ * ‖γ' t‖ = (rhoE n R (r_rad |α t|) ^ 2 / p) * (2 * Φ) := by
    intro t ht
    set a := α t
    have haI : a ∈ Icc (-Φ) Φ := hα_mem t ht
    have hmem := (hr_mem |a| ⟨abs_nonneg _, abs_le.2 haI⟩).1
    have hr0 : 0 < R_sym a := hrp.1.trans_le hmem.1
    have hrI : R_sym a ∈ Icc 0 R := ⟨hr0.le, hmem.2⟩
    have hnormγ : ‖γ t‖ = R_sym a := by
      change ‖R_sym a • u_dir a‖ = R_sym a
      rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hr0.le]
    have hR'sq : R_sym' a ^ 2 = (R_sym a) ^ 2 * (rhoE n R (R_sym a) ^ 2 - p ^ 2) / p ^ 2 := by
      have hρge : p ^ 2 ≤ rhoE n R (R_sym a) ^ 2 := by
        rw [rhoE_eq hrI]
        have h1 : p ≤ rho n (R_sym a) := by
          rw [← hρrp]; exact hm.monotoneOn ⟨hrp.1.le, hrp.2.le⟩ hrI hmem.1
        nlinarith [hp.1]
      have hgsq : g_rad (R_sym a) ^ 2 =
          (R_sym a) ^ 2 * (rhoE n R (R_sym a) ^ 2 - p ^ 2) / p ^ 2 := by
        dsimp only [g_rad]; rw [div_pow, mul_pow, sq_sqrt (sub_nonneg.2 hρge)]
      by_cases h0 : 0 ≤ a
      · dsimp only [R_sym']
        rw [ite_eq_left h0]
        simpa [hRsymdef, abs_of_nonneg h0] using hgsq
      · dsimp only [R_sym']
        rw [ite_eq_right h0, neg_sq]
        simpa [hRsymdef, abs_of_neg (lt_of_not_ge h0)] using hgsq
    have hsum_sq : R_sym' a ^ 2 + R_sym a ^ 2 = (R_sym a * rhoE n R (R_sym a) / p) ^ 2 := by
      rw [hR'sq]; field_simp [hp0.ne']; ring
    have hρpos : 0 < rhoE n R (R_sym a) := by
      rw [rhoE_eq hrI]
      have := hm ⟨le_rfl, hR.le⟩ hrI hr0; rwa [rho_zero] at this
    have hvec_norm : ‖R_sym' a • u_dir a + R_sym a • w_dir a‖ =
        R_sym a * rhoE n R (R_sym a) / p := by
      have hsq : ‖R_sym' a • u_dir a + R_sym a • w_dir a‖ ^ 2 =
          (R_sym a * rhoE n R (R_sym a) / p) ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
          hu_norm, hw_norm, huw_orth, Real.norm_eq_abs, Real.norm_eq_abs]
        simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
        exact hsum_sq
      exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
    have hγ'_norm : ‖γ' t‖ = (2 * Φ) * (R_sym a * rhoE n R (R_sym a) / p) := by
      change ‖(2 * Φ) • (R_sym' a • u_dir a + R_sym a • w_dir a)‖ = _
      rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ 2 * Φ by linarith [hΦI.1]), hvec_norm]
    have hn_eq : n (R_sym a) = rhoE n R (R_sym a) / R_sym a := by
      rw [rhoE_eq hrI, rho, mul_div_cancel_left₀ _ hr0.ne']
    rw [hnormγ, hγ'_norm, hn_eq]
    dsimp only [R_sym] at hr0 ⊢
    field_simp [hr0.ne', hp0.ne']
  change radialLen n γ γ' = rayTime n R p
  rw [radialLen]
  have hlen1 : ∫ t in (0 : ℝ)..1, n ‖γ t‖ * ‖γ' t‖ =
      ∫ t in (0 : ℝ)..1, ((fun a => rhoE n R (r_rad |a|) ^ 2 / p) ∘ α) t * (2 * Φ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    exact hspeed t ht
  rw [hlen1]
  have hsub1 := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := α) (f' := fun _ => 2 * Φ) (g := fun a => rhoE n R (r_rad |a|) ^ 2 / p)
    (a := 0) (b := 1) (by unfold α; fun_prop)
    (fun t _ => by
      have := (((hasDerivAt_id' t).const_mul 2).sub_const 1).mul_const Φ
      convert this using 1; ring)
    (fun _ _ => by linarith [hΦI.1])
  rw [hsub1, show α 0 = -Φ by simp [hαdef], show α 1 = Φ by simp [hαdef]; ring]
  -- Split `[-Φ, Φ]` at `0` using even symmetry
  have hGcont : ContinuousOn (fun a => rhoE n R (r_rad |a|) ^ 2 / p) (Icc (-Φ) Φ) := by
    have h1 : ContinuousOn (fun a => r_rad |a|) (Icc (-Φ) Φ) :=
      hr_cont.comp continuous_abs.continuousOn fun a ha => ⟨abs_nonneg a, abs_le.2 ha⟩
    exact ((hcE.continuousOn.comp h1 (mapsTo_univ _ _)).pow 2).div_const p
  have hiL : IntervalIntegrable (fun a => rhoE n R (r_rad |a|) ^ 2 / p) volume (-Φ) 0 :=
    (hGcont.mono (Icc_subset_Icc_right hΦI.1.le)).intervalIntegrable_of_Icc (neg_nonpos.2 hΦI.1.le)
  have hiR : IntervalIntegrable (fun a => rhoE n R (r_rad |a|) ^ 2 / p) volume 0 Φ :=
    (hGcont.mono (Icc_subset_Icc_left (neg_nonpos.2 hΦI.1.le))).intervalIntegrable_of_Icc hΦI.1.le
  rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiR]
  have heven : ∫ a in (-Φ)..0, rhoE n R (r_rad |a|) ^ 2 / p =
      ∫ a in (0 : ℝ)..Φ, rhoE n R (r_rad a) ^ 2 / p := by
    have h1 : ∫ a in (-Φ)..0, rhoE n R (r_rad |a|) ^ 2 / p =
        -(∫ a in (-Φ)..0, ((fun u => rhoE n R (r_rad u) ^ 2 / p) ∘ fun a => -a) a * (-1)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun a ha => ?_
      rw [uIcc_of_le (neg_nonpos.2 hΦI.1.le)] at ha
      simp [abs_of_nonpos ha.2]
    rw [h1]
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
      (f := fun a : ℝ => -a) (f' := fun _ => -1) (g := fun u => rhoE n R (r_rad u) ^ 2 / p)
      (a := -Φ) (b := 0) (by fun_prop) (fun x _ => hasDerivAt_neg x) (fun _ _ => by norm_num)
    rw [hsub, neg_neg, neg_zero, intervalIntegral.integral_symm, neg_neg]
  have hright_eq : ∫ a in (0 : ℝ)..Φ, rhoE n R (r_rad |a|) ^ 2 / p =
      ∫ a in (0 : ℝ)..Φ, rhoE n R (r_rad a) ^ 2 / p := by
    refine intervalIntegral.integral_congr fun a ha => ?_
    rw [uIcc_of_le hΦI.1.le] at ha; rw [abs_of_nonneg ha.1]
  rw [heven, hright_eq, ← two_mul]
  -- Substitute `a = ψ(r)` via `integral_comp_mul_deriv_of_deriv_nonneg` directly on `[r_p, R]`
  have hsub2 := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := ψ) (f' := f_ψ) (g := fun a => rhoE n R (r_rad a) ^ 2 / p)
    (a := r_p) (b := R) (by rw [uIcc_of_le hrp.2.le]; exact hψ_cont)
    (fun r hr => by
      rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hr
      exact hψ_deriv r ⟨hr.1, hr.2.le⟩)
    (fun r hr => by
      rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hr
      exact (hfψ_pos r ⟨hr.1, hr.2.le⟩).le)
  rw [hψ_0, hψ_R] at hsub2
  rw [← hsub2, intervalIntegral.integral_of_le hrp.2.le, integral_Ioc_eq_integral_Ioo,
    rayTime, setIntegral_rhoE hR.le hp.1.le (fun r x => x ^ 2 / (r * √(x ^ 2 - p ^ 2)))]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  simp only [Function.comp_apply, hrr_inv r ⟨hr.1.le, hr.2.le⟩, hfψdef]
  field_simp

/-- **Exact boundary distance identity.** Under the smooth Herglotz condition with antitone
`rayAngle`, if `angle x y = rayAngle n R p < π`, then `radialBdryDist n R x y = rayTime n R p`. -/
theorem radialBdryDist_eq_rayTime {n ρ' : ℝ → ℝ} {R p : ℝ} {x y : V} (hR : 0 < R)
    (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hanti : AntitoneOn (rayAngle n R) (Ioo 0 (rho n R)))
    (hp : p ∈ Ioo 0 (rho n R)) (hπ : rayAngle n R p < π)
    (hx : ‖x‖ = R) (hy : ‖y‖ = R) (hang : angle x y = rayAngle n R p) :
    radialBdryDist n R x y = rayTime n R p := by
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  obtain ⟨-, -, -, -, hfin, -⟩ := smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
  obtain ⟨c, hc_len⟩ := exists_clairaut_curve hR hn hρd hρ'c hρ'pos hp hπ hx hy hang
  exact le_antisymm
    (hc_len ▸ radialBdryDist_le (index_nonneg_of_strictMono hR hn hm) c)
    (le_radialBdryDist hx.le hy.le fun c' =>
      radialLen_ge_rayTime_of_antitone hR hn hm hanti hp hfin hx hy hang c')

/-- **Exact antipodal boundary distance identity.** When `rayAngle n R ≤ π`, the boundary distance
between antipodal points `x` and `-x` on `∂B_R` equals `delayTime n R 0 = 2 ∫₀^R n(r) dr`. -/
theorem radialBdryDist_antipodal_eq {n : ℝ → ℝ} {R : ℝ} {x : V} (hR : 0 < R)
    (hn : ContinuousOn n (Icc 0 R)) (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hle_pi : ∀ s ∈ Ioo 0 (rho n R), rayAngle n R s ≤ π) (hx : ‖x‖ = R) :
    radialBdryDist n R x (-x) = delayTime n R 0 := by
  have hy : ‖-x‖ = R := by rwa [norm_neg]
  have hup := radialBdryDist_le (index_nonneg_of_strictMono hR hn hm)
    (segmentAdmissible (x := x) (y := -x) hx.le hy.le)
  rw [radialLen_diameter_eq hR hx hn, ← delayTime_zero_eq hR hm] at hup
  exact le_antisymm hup (le_radialBdryDist hx.le hy.le fun c =>
    radialLen_ge_delayTime_zero_of_antipodal hR hn hm hle_pi hx c)

/-! ## Section 3: Arbitrary-amplitude 3D radial boundary rigidity -/

/-- Classical simple Herglotz radial medium on `[0, R]`: continuous refractive index `n`, smooth
Herglotz condition `(r n(r))' > 0` on `[0, R]`, and a continuous strictly decreasing epicentral
angle `rayAngle n R : (0, ρ(R)) → (0, π)` spanning `(0, π)` (no triplications / caustics). -/
structure IsSimpleHerglotzRadial (n : ℝ → ℝ) (R : ℝ) : Prop where
  cont : ContinuousOn n (Icc 0 R)
  exists_rho_deriv : ∃ ρ' : ℝ → ℝ,
    (∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r) ∧
      ContinuousOn ρ' (Icc 0 R) ∧ (∀ r ∈ Icc 0 R, 0 < ρ' r)
  angle_strictAnti : StrictAntiOn (rayAngle n R) (Ioo 0 (rho n R))
  angle_cont : ContinuousOn (rayAngle n R) (Ioo 0 (rho n R))
  angle_tendsto_zero : Tendsto (rayAngle n R) (𝓝[<] (rho n R)) (𝓝 0)
  angle_tendsto_pi : Tendsto (rayAngle n R) (𝓝[>] 0) (𝓝 π)

theorem IsSimpleHerglotzRadial.strictMono {n : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (h : IsSimpleHerglotzRadial n R) : StrictMonoOn (rho n) (Icc 0 R) := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos⟩ := h.exists_rho_deriv
  exact (rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos).1

theorem IsSimpleHerglotzRadial.rho_R_pos {n : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (h : IsSimpleHerglotzRadial n R) : 0 < rho n R := by
  have := h.strictMono hR ⟨le_rfl, hR.le⟩ ⟨hR.le, le_rfl⟩ hR
  rwa [rho_zero] at this

/-- For a simple Herglotz radial medium, `rayAngle n R` maps `(0, ρ(R))` bijectively onto `(0, π)`,
with a continuous strictly decreasing inverse `p_inv : (0, π) → (0, ρ(R))` satisfying
`p_inv(θ) → ρ(R)` as `θ → 0⁺`. -/
theorem IsSimpleHerglotzRadial.exists_angle_inv {n : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (h : IsSimpleHerglotzRadial n R) :
    (∀ p ∈ Ioo 0 (rho n R), rayAngle n R p ∈ Ioo 0 π) ∧
      ∃ p_inv : ℝ → ℝ,
        (∀ θ ∈ Ioo 0 π, p_inv θ ∈ Ioo 0 (rho n R) ∧ rayAngle n R (p_inv θ) = θ) ∧
        (∀ p ∈ Ioo 0 (rho n R), p_inv (rayAngle n R p) = p) ∧
        StrictAntiOn p_inv (Ioo 0 π) ∧
        ContinuousOn p_inv (Ioo 0 π) ∧
        Tendsto p_inv (𝓝[>] 0) (𝓝 (rho n R)) := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos⟩ := h.exists_rho_deriv
  have hP0 : 0 < rho n R := h.rho_R_pos hR
  have hmaps : ∀ p ∈ Ioo 0 (rho n R), rayAngle n R p ∈ Ioo 0 π := by
    intro p hp
    refine ⟨(smooth_herglotz_integrability hR h.cont hρd hρ'c hρ'pos hp).2.2.2.2.2, ?_⟩
    have hp0 : 0 < p := hp.1
    have hpP : p < rho n R := hp.2
    set p₁ := p / 2
    have hp₁I : p₁ ∈ Ioo 0 (rho n R) :=
      ⟨by dsimp only [p₁]; linarith, by dsimp only [p₁]; linarith⟩
    have hlt : rayAngle n R p < rayAngle n R p₁ :=
      h.angle_strictAnti hp₁I hp (by dsimp only [p₁]; linarith)
    have hle : rayAngle n R p₁ ≤ π := by
      refine ge_of_tendsto h.angle_tendsto_pi ?_
      filter_upwards [Ioo_mem_nhdsGT hp₁I.1] with q hq
      exact (h.angle_strictAnti ⟨hq.1, hq.2.trans hp₁I.2⟩ hp₁I hq.2).le
    exact hlt.trans_le hle
  have hsurj : ∀ θ ∈ Ioo 0 π, ∃ p ∈ Ioo 0 (rho n R), rayAngle n R p = θ := by
    intro θ hθ
    have hev0 : ∀ᶠ p in 𝓝[>] 0, θ < rayAngle n R p :=
      h.angle_tendsto_pi.eventually (Ioi_mem_nhds hθ.2)
    have hevP : ∀ᶠ p in 𝓝[<] (rho n R), rayAngle n R p < θ :=
      h.angle_tendsto_zero.eventually (Iio_mem_nhds hθ.1)
    obtain ⟨a, ha1, ha2⟩ := (hev0.and (Ioo_mem_nhdsGT hP0)).exists
    obtain ⟨b, hb1, hb2⟩ := (hevP.and (Ioo_mem_nhdsLT ha2.2)).exists
    have hsub : Icc a b ⊆ Ioo 0 (rho n R) := fun x hx => ⟨ha2.1.trans_le hx.1, hx.2.trans_lt hb2.2⟩
    obtain ⟨p, hpI, hpeq⟩ := intermediate_value_Icc' hb2.1.le (h.angle_cont.mono hsub)
      ⟨hb1.le, ha1.le⟩
    exact ⟨p, hsub hpI, hpeq⟩
  let pinv : ℝ → ℝ := fun θ =>
    if hθ : θ ∈ Ioo 0 π then Classical.choose (hsurj θ hθ) else 0
  have hpinv_spec : ∀ θ ∈ Ioo 0 π, pinv θ ∈ Ioo 0 (rho n R) ∧ rayAngle n R (pinv θ) = θ := by
    intro θ hθ
    dsimp only [pinv]
    rw [dite_eq_left hθ]
    exact Classical.choose_spec (hsurj θ hθ)
  have hpinv_left : ∀ p ∈ Ioo 0 (rho n R), pinv (rayAngle n R p) = p := fun p hp =>
    h.angle_strictAnti.injOn (hpinv_spec _ (hmaps p hp)).1 hp (hpinv_spec _ (hmaps p hp)).2
  have hpinv_anti : StrictAntiOn pinv (Ioo 0 π) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hlt
    by_contra hle
    push Not at hle
    have := h.angle_strictAnti.antitoneOn (hpinv_spec θ₁ hθ₁).1 (hpinv_spec θ₂ hθ₂).1 hle
    rw [(hpinv_spec θ₁ hθ₁).2, (hpinv_spec θ₂ hθ₂).2] at this
    linarith
  have hpinv_cont : ContinuousOn pinv (Ioo 0 π) := by
    intro θ hθ
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    set p := pinv θ
    have hpI : p ∈ Ioo 0 (rho n R) := (hpinv_spec θ hθ).1
    have hp0 : 0 < p := hpI.1
    have hpP : p < rho n R := hpI.2
    set p_lo := max (p / 2) (p - ε / 2)
    set p_hi := min ((p + rho n R) / 2) (p + ε / 2)
    have hp_loI : p_lo ∈ Ioo 0 (rho n R) :=
      ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
    have hp_hiI : p_hi ∈ Ioo 0 (rho n R) :=
      ⟨lt_min (by linarith) (by linarith), (min_le_left _ _).trans_lt (by linarith)⟩
    have hp_lo_lt : p_lo < p := max_lt (by linarith) (by linarith)
    have hp_hi_gt : p < p_hi := lt_min (by linarith) (by linarith)
    have hθ_hi : θ < rayAngle n R p_lo := by
      rw [← (hpinv_spec θ hθ).2]; exact h.angle_strictAnti hp_loI hpI hp_lo_lt
    have hθ_lo : rayAngle n R p_hi < θ := by
      rw [← (hpinv_spec θ hθ).2]; exact h.angle_strictAnti hpI hp_hiI hp_hi_gt
    set δ := min (rayAngle n R p_lo - θ) (θ - rayAngle n R p_hi)
    refine ⟨δ, lt_min (sub_pos.2 hθ_hi) (sub_pos.2 hθ_lo), fun θ' hθ' hdist => ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist ⊢
    have h1 : rayAngle n R p_hi < θ' := by
      linarith [min_le_right (rayAngle n R p_lo - θ) (θ - rayAngle n R p_hi)]
    have h2 : θ' < rayAngle n R p_lo := by
      linarith [min_le_left (rayAngle n R p_lo - θ) (θ - rayAngle n R p_hi)]
    have hlt1 : p_lo < pinv θ' := by
      rw [← hpinv_left p_lo hp_loI]
      exact hpinv_anti hθ' (hmaps p_lo hp_loI) h2
    have hlt2 : pinv θ' < p_hi := by
      rw [← hpinv_left p_hi hp_hiI]
      exact hpinv_anti (hmaps p_hi hp_hiI) hθ' h1
    exact ⟨by linarith [le_max_right (p / 2) (p - ε / 2)],
      by linarith [min_le_right ((p + rho n R) / 2) (p + ε / 2)]⟩
  have hpinv_tendsto : Tendsto pinv (𝓝[>] 0) (𝓝 (rho n R)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set q := max (rho n R / 2) (rho n R - ε / 2)
    have hqI : q ∈ Ioo 0 (rho n R) :=
      ⟨lt_of_lt_of_le (by positivity) (le_max_left _ _),
        max_lt (by linarith) (by linarith)⟩
    have hAq : 0 < rayAngle n R q := (hmaps q hqI).1
    refine ⟨rayAngle n R q, hAq, fun θ hθ0 hdist => ?_⟩
    have hθ_lt : θ < rayAngle n R q := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hθ0] at hdist; exact hdist
    have hθI : θ ∈ Ioo 0 π := ⟨hθ0, hθ_lt.trans (hmaps q hqI).2⟩
    have hgt : q < pinv θ := by
      rw [← hpinv_left q hqI]
      exact hpinv_anti hθI (hmaps q hqI) hθ_lt
    have hlt : pinv θ < rho n R := (hpinv_spec θ hθI).1.2
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right (rho n R / 2) (rho n R - ε / 2)], by linarith⟩
  exact ⟨hmaps, pinv, hpinv_spec, hpinv_left, hpinv_anti, hpinv_cont, hpinv_tendsto⟩

/-- **Differential Benndorf's law.** For a simple Herglotz radial medium, the travel-time function
`D(θ) = rayTime n R (p_inv θ)` is differentiable on `(0, π)` with derivative `D'(θ) = p_inv θ`. -/
theorem hasDerivAt_travelTime_of_benndorf {n : ℝ → ℝ} {R : ℝ} {p_inv : ℝ → ℝ} (hR : 0 < R)
    (h : IsSimpleHerglotzRadial n R)
    (hspec : ∀ θ ∈ Ioo 0 π, p_inv θ ∈ Ioo 0 (rho n R) ∧ rayAngle n R (p_inv θ) = θ)
    (hanti : StrictAntiOn p_inv (Ioo 0 π)) (hcont : ContinuousOn p_inv (Ioo 0 π))
    {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    HasDerivAt (fun α => rayTime n R (p_inv α)) (p_inv θ) θ := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos⟩ := h.exists_rho_deriv
  have hm := h.strictMono hR
  have hfin : ∀ α ∈ Ioo 0 π, timeL n R (p_inv α) ≠ ⊤ := fun α hα =>
    (smooth_herglotz_integrability hR h.cont hρd hρ'c hρ'pos (hspec α hα).1).2.2.2.2.1
  rw [hasDerivAt_iff_tendsto_slope]
  have hpc : ContinuousAt p_inv θ := hcont.continuousAt (Ioo_mem_nhds hθ.1 hθ.2)
  have ht_min : Tendsto (fun α => min (p_inv θ) (p_inv α)) (𝓝[≠] θ) (𝓝 (p_inv θ)) := by
    have h1 : Tendsto (fun α => min (p_inv θ) (p_inv α)) (𝓝 θ) (𝓝 (min (p_inv θ) (p_inv θ))) :=
      (tendsto_const_nhds (x := p_inv θ)).min hpc.tendsto
    rw [min_self] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have ht_max : Tendsto (fun α => max (p_inv θ) (p_inv α)) (𝓝[≠] θ) (𝓝 (p_inv θ)) := by
    have h1 : Tendsto (fun α => max (p_inv θ) (p_inv α)) (𝓝 θ) (𝓝 (max (p_inv θ) (p_inv θ))) :=
      (tendsto_const_nhds (x := p_inv θ)).max hpc.tendsto
    rw [max_self] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hmem_Ioo : Ioo (0 : ℝ) π ∈ 𝓝[≠] θ :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hθ.1 hθ.2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_min ht_max ?_ ?_
  · filter_upwards [hmem_Ioo, self_mem_nhdsWithin] with α hα hne
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp_lt : p_inv θ < p_inv α := hanti hα hθ hlt
      have hb := benndorf_law hR h.cont hm h.angle_strictAnti.antitoneOn
        (hspec θ hθ).1.1 hp_lt (hspec α hα).1.2 (hfin α hα) (hfin θ hθ)
      rw [(hspec θ hθ).2, (hspec α hα).2] at hb
      have hdiv : p_inv θ ≤ (rayTime n R (p_inv α) - rayTime n R (p_inv θ)) / (α - θ) := by
        rw [show (rayTime n R (p_inv α) - rayTime n R (p_inv θ)) / (α - θ) =
          (rayTime n R (p_inv θ) - rayTime n R (p_inv α)) / (θ - α) by
            rw [← neg_div_neg_eq]; congr 1 <;> ring,
          le_div_iff₀ (sub_pos.2 hlt)]
        linarith [hb.1]
      exact (min_le_left _ _).trans hdiv
    · have hp_lt : p_inv α < p_inv θ := hanti hθ hα hgt
      have hb := benndorf_law hR h.cont hm h.angle_strictAnti.antitoneOn
        (hspec α hα).1.1 hp_lt (hspec θ hθ).1.2 (hfin θ hθ) (hfin α hα)
      rw [(hspec θ hθ).2, (hspec α hα).2] at hb
      have hdiv : p_inv α ≤ (rayTime n R (p_inv α) - rayTime n R (p_inv θ)) / (α - θ) := by
        rw [le_div_iff₀ (sub_pos.2 hgt)]; linarith [hb.1]
      exact (min_le_right _ _).trans hdiv
  · filter_upwards [hmem_Ioo, self_mem_nhdsWithin] with α hα hne
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp_lt : p_inv θ < p_inv α := hanti hα hθ hlt
      have hb := benndorf_law hR h.cont hm h.angle_strictAnti.antitoneOn
        (hspec θ hθ).1.1 hp_lt (hspec α hα).1.2 (hfin α hα) (hfin θ hθ)
      rw [(hspec θ hθ).2, (hspec α hα).2] at hb
      have hdiv : (rayTime n R (p_inv α) - rayTime n R (p_inv θ)) / (α - θ) ≤ p_inv α := by
        rw [show (rayTime n R (p_inv α) - rayTime n R (p_inv θ)) / (α - θ) =
          (rayTime n R (p_inv θ) - rayTime n R (p_inv α)) / (θ - α) by
            rw [← neg_div_neg_eq]; congr 1 <;> ring,
          div_le_iff₀ (sub_pos.2 hlt)]
        linarith [hb.2]
      exact hdiv.trans (le_max_right _ _)
    · have hp_lt : p_inv α < p_inv θ := hanti hθ hα hgt
      have hb := benndorf_law hR h.cont hm h.angle_strictAnti.antitoneOn
        (hspec α hα).1.1 hp_lt (hspec θ hθ).1.2 (hfin θ hθ) (hfin α hα)
      rw [(hspec θ hθ).2, (hspec α hα).2] at hb
      have hdiv : (rayTime n R (p_inv α) - rayTime n R (p_inv θ)) / (α - θ) ≤ p_inv θ := by
        rw [div_le_iff₀ (sub_pos.2 hgt)]; linarith [hb.2]
      exact hdiv.trans (le_max_left _ _)

/-- **Arbitrary-amplitude radial boundary rigidity** in any real Hilbert space `V` of dimension
at least `2` (witnessed by an orthonormal pair `e₁, e₂`). -/
theorem radial_boundary_rigidity {n₁ n₂ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (e₁ e₂ : V) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (h₁ : IsSimpleHerglotzRadial n₁ R) (h₂ : IsSimpleHerglotzRadial n₂ R)
    (hdist : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      radialBdryDist n₁ R x y = radialBdryDist n₂ R x y) :
    EqOn n₁ n₂ (Icc 0 R) := by
  obtain ⟨ρ₁', hρ₁d, hρ₁'c, hρ₁'pos⟩ := h₁.exists_rho_deriv
  obtain ⟨ρ₂', hρ₂d, hρ₂'c, hρ₂'pos⟩ := h₂.exists_rho_deriv
  obtain ⟨hmaps₁, p₁, hp₁_spec, hp₁_left, hp₁_anti, hp₁_cont, hp₁_lim⟩ := h₁.exists_angle_inv hR
  obtain ⟨hmaps₂, p₂, hp₂_spec, hp₂_left, hp₂_anti, hp₂_cont, hp₂_lim⟩ := h₂.exists_angle_inv hR
  -- Equal boundary distances force equal travel-time curves `D₁(θ) = D₂(θ)` on `(0, π)`
  have hD_eq : ∀ θ ∈ Ioo 0 π, rayTime n₁ R (p₁ θ) = rayTime n₂ R (p₂ θ) := by
    intro θ hθ
    set x₀ : V := R • e₁
    set yθ : V := R • (Real.cos θ • e₁ + Real.sin θ • e₂)
    have hx₀ : ‖x₀‖ = R := by rw [norm_smul, Real.norm_of_nonneg hR.le, he₁, mul_one]
    have hyθ : ‖yθ‖ = R := by
      have hu : ‖Real.cos θ • e₁ + Real.sin θ • e₂‖ = 1 := by
        have hsq : ‖Real.cos θ • e₁ + Real.sin θ • e₂‖ ^ 2 = 1 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
            he₁, he₂, he₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
          simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
          linarith [Real.sin_sq_add_cos_sq θ]
        exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
      rw [norm_smul, Real.norm_of_nonneg hR.le, hu, mul_one]
    have hang : angle x₀ yθ = θ := by
      have hcos : Real.cos (angle x₀ yθ) = Real.cos θ := by
        rw [cos_angle, hx₀, hyθ, inner_smul_left, inner_smul_right, inner_add_right,
          inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, he₁, he₁₂]
        simp only [conj_trivial, one_pow, mul_one, mul_zero, add_zero]
        field_simp
      exact Real.injOn_cos ⟨angle_nonneg x₀ yθ, angle_le_pi x₀ yθ⟩ ⟨hθ.1.le, hθ.2.le⟩ hcos
    have hxS : x₀ ∈ Metric.sphere (0 : V) R := by simpa [Metric.mem_sphere] using hx₀
    have hyS : yθ ∈ Metric.sphere (0 : V) R := by simpa [Metric.mem_sphere] using hyθ
    have hd1 := radialBdryDist_eq_rayTime hR h₁.cont hρ₁d hρ₁'c hρ₁'pos
      h₁.angle_strictAnti.antitoneOn (hp₁_spec θ hθ).1 ((hp₁_spec θ hθ).2.symm ▸ hθ.2)
      hx₀ hyθ (hang.trans (hp₁_spec θ hθ).2.symm)
    have hd2 := radialBdryDist_eq_rayTime hR h₂.cont hρ₂d hρ₂'c hρ₂'pos
      h₂.angle_strictAnti.antitoneOn (hp₂_spec θ hθ).1 ((hp₂_spec θ hθ).2.symm ▸ hθ.2)
      hx₀ hyθ (hang.trans (hp₂_spec θ hθ).2.symm)
    rw [← hd1, ← hd2, hdist x₀ hxS yθ hyS]
  -- Differential Benndorf's law recovers `p₁ θ = p₂ θ` for all `θ ∈ (0, π)`
  have hp_eq : ∀ θ ∈ Ioo 0 π, p₁ θ = p₂ θ := by
    intro θ hθ
    have hd1 := hasDerivAt_travelTime_of_benndorf hR h₁ hp₁_spec hp₁_anti hp₁_cont hθ
    have hd2 := hasDerivAt_travelTime_of_benndorf hR h₂ hp₂_spec hp₂_anti hp₂_cont hθ
    have hd2' : HasDerivAt (fun α => rayTime n₁ R (p₁ α)) (p₂ θ) θ :=
      hd2.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hθ.1 hθ.2)
        fun α hα => hD_eq α hα)
    exact hd1.unique hd2'
  -- Letting `θ → 0⁺` recovers the boundary value `ρ₁(R) = ρ₂(R)`
  have hRR : rho n₁ R = rho n₂ R := by
    have hp₂_lim' : Tendsto p₁ (𝓝[>] 0) (𝓝 (rho n₂ R)) :=
      hp₂_lim.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT pi_pos)
        fun θ hθ => (hp_eq θ hθ).symm)
    exact tendsto_nhds_unique hp₁_lim hp₂_lim'
  -- Equal inverse ray parameters force equal `rayAngle` functions
  have hangle_eq : ∀ p ∈ Ioo 0 (rho n₁ R), rayAngle n₁ R p = rayAngle n₂ R p := by
    intro p hp
    set θ := rayAngle n₁ R p
    have hθ : θ ∈ Ioo 0 π := hmaps₁ p hp
    have h1 : p₂ θ = p := (hp_eq θ hθ).symm.trans (hp₁_left p hp)
    rw [← h1, (hp₂_spec θ hθ).2]
  exact rayAngle_determines_index hR h₁.cont h₂.cont (h₁.strictMono hR) (h₂.strictMono hR)
    hRR hangle_eq

/-- **Arbitrary-amplitude 3D radial boundary rigidity.** Equal Riemannian boundary distances
`radialBdryDist n₁ R x y = radialBdryDist n₂ R x y` on the 3D sphere `S²_R ⊂ ℝ³` determine the
refractive index `n₁ = n₂` on `[0, R]` for all simple Herglotz radial media—with no near-flat
restriction and no pre-assumed boundary value `ρ(R)`. -/
theorem radial_boundary_rigidity_3D {n₁ n₂ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (h₁ : IsSimpleHerglotzRadial n₁ R) (h₂ : IsSimpleHerglotzRadial n₂ R)
    (hdist : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      radialBdryDist n₁ R x y = radialBdryDist n₂ R x y) :
    EqOn n₁ n₂ (Icc 0 R) := by
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) 1
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have he₂ : ‖e₂‖ = 1 := by simp [e₂]
  have he₁₂ : inner ℝ e₁ e₂ = 0 := by
    simp [e₁, e₂, EuclideanSpace.inner_single_left]
  exact radial_boundary_rigidity hR e₁ e₂ he₁ he₂ he₁₂ h₁ h₂ hdist

/-! ## Section 4: General monotonicity criterion and arbitrary-amplitude witness family -/

/-- Antiderivative `-arcsin(1 / v)` of `1 / (v √(v² - 1))` on `(1, ∞)`. -/
def secF (v : ℝ) : ℝ := -Real.arcsin (1 / v)

theorem secF_hasDerivAt {v : ℝ} (hv : 1 < v) :
    HasDerivAt secF (1 / (v * √(v ^ 2 - 1))) v := by
  have hv0 : 0 < v := zero_lt_one.trans hv
  have hlt1 : 1 / v < 1 := (div_lt_one hv0).2 hv
  have hgt0 : 0 < 1 / v := by positivity
  have hinv : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / v ^ 2)) v := by
    simpa [one_div] using (hasDerivAt_inv hv0.ne')
  have hcomp : HasDerivAt (fun x => -Real.arcsin (1 / x))
      (-(1 / √(1 - (1 / v) ^ 2) * -(1 / v ^ 2))) v :=
    ((Real.hasDerivAt_arcsin (by linarith) hlt1.ne).comp v hinv).neg
  have hfun : secF = fun x => -Real.arcsin (1 / x) := rfl
  rw [hfun]
  convert hcomp using 1
  have hb : 0 < v ^ 2 - 1 := by nlinarith
  have hsb : 0 < √(v ^ 2 - 1) := sqrt_pos.2 hb
  have e1 : 1 - (1 / v) ^ 2 = (√(v ^ 2 - 1) / v) ^ 2 := by
    rw [div_pow, div_pow, sq_sqrt hb.le]; field_simp
  rw [e1, sqrt_sq (by positivity)]
  field_simp

theorem secK_integrableOn {b : ℝ} (_hb : 1 ≤ b) :
    IntegrableOn (fun v : ℝ => 1 / (v * √(v ^ 2 - 1))) (Ioc 1 b) := by
  have hcont : ContinuousOn secF (Icc 1 b) := by
    unfold secF
    exact (Real.continuous_arcsin.comp_continuousOn
      (continuousOn_const.div continuousOn_id
        fun v (hv : v ∈ Icc 1 b) => (zero_lt_one.trans_le hv.1).ne')).neg
  exact intervalIntegral.integrableOn_deriv_of_nonneg hcont (fun v hv => secF_hasDerivAt hv.1)
    (fun v hv => by have : 0 < v := zero_lt_one.trans hv.1; positivity)

theorem secK_integral {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ v in a..b, 1 / (v * √(v ^ 2 - 1)) = Real.arcsin (1 / a) - Real.arcsin (1 / b) := by
  have hcont : ContinuousOn secF (Icc a b) := by
    unfold secF
    exact (Real.continuous_arcsin.comp_continuousOn
      (continuousOn_const.div continuousOn_id fun v (hv : v ∈ Icc a b) =>
        (zero_lt_one.trans_le (ha.trans hv.1)).ne')).neg
  have hint : IntervalIntegrable (fun v : ℝ => 1 / (v * √(v ^ 2 - 1))) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      ((secK_integrableOn (ha.trans hab)).mono_set (Ioc_subset_Ioc_left ha))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont
    (fun v hv => secF_hasDerivAt (ha.trans_lt hv.1)) hint]
  simp only [secF]; ring

theorem secK_integral_from_one {b : ℝ} (hb : 1 ≤ b) :
    ∫ v in (1 : ℝ)..b, 1 / (v * √(v ^ 2 - 1)) = π / 2 - Real.arcsin (1 / b) := by
  rw [secK_integral le_rfl hb, div_one, Real.arcsin_one]

/-- **General sufficiency criterion for `IsSimpleHerglotzRadial`.** Any `C¹` radial index `n` on
`[0, R]` with `(r n(r))' = ρ'(r) > 0` on `[0, R]` such that the elasticity ratio `r ↦ n(r) / ρ'(r)`
is antitone on `[0, R]` satisfies all six hypotheses of `IsSimpleHerglotzRadial n R`. -/
theorem isSimpleHerglotzRadial_of_ratio_antitone {n ρ' : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hratio_anti : AntitoneOn (fun r => n r / ρ' r) (Icc 0 R)) :
    IsSimpleHerglotzRadial n R := by
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  have hρc : ContinuousOn (rho n) (Icc 0 R) := continuousOn_id.mul hn
  have hP0 : 0 < rho n R := by
    have := hm ⟨le_rfl, hR.le⟩ ⟨hR.le, le_rfl⟩ hR; rwa [rho_zero] at this
  -- Automatically `ρ' 0 = n 0`, so `n 0 / ρ' 0 = 1`
  have hρ'0_eq : ρ' 0 = n 0 := by
    have hd0 : HasDerivWithinAt (rho n) (n 0) (Icc 0 R) 0 := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      have h1 : Tendsto n (𝓝[Icc 0 R \ {0}] 0) (𝓝 (n 0)) :=
        (hn 0 ⟨le_rfl, hR.le⟩).mono_left (nhdsWithin_mono 0 sdiff_subset)
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      simp [slope_def_field, rho, mul_div_cancel_left₀ _ hr.2]
    have hu := uniqueDiffOn_Icc hR 0 ⟨le_rfl, hR.le⟩
    exact ((hρd 0 ⟨le_rfl, hR.le⟩).derivWithin hu).symm.trans (hd0.derivWithin hu)
  have hratio_0 : n 0 / ρ' 0 = 1 := by
    rw [← hρ'0_eq, div_self (hρ'pos 0 ⟨le_rfl, hR.le⟩).ne']
  have hratio_pos : ∀ r ∈ Icc 0 R, 0 < n r / ρ' r := by
    intro r hr
    have hn_pos : 0 < n r := by
      rcases eq_or_lt_of_le hr.1 with rfl | hr0
      · rw [← hρ'0_eq]; exact hρ'pos 0 ⟨le_rfl, hR.le⟩
      · have h1 := hm ⟨le_rfl, hR.le⟩ hr hr0
        rw [rho_zero, rho] at h1
        exact pos_of_mul_pos_right h1 hr0.le
    exact div_pos hn_pos (hρ'pos r hr)
  have hratio_le1 : ∀ r ∈ Icc 0 R, n r / ρ' r ≤ 1 := fun r hr => by
    rw [← hratio_0]; exact hratio_anti ⟨le_rfl, hR.le⟩ hr hr.1
  -- Invert `rho n : [0, R] → [0, P]` and define `H(u) = n(ρ_inv u) / ρ'(ρ_inv u)`
  obtain ⟨ρ_inv, hρinv_mem, hρinv_left, hρinv_mono, hρinv_cont⟩ :=
    exists_strictMono_inv hR.le hρc hm
  rw [rho_zero] at hρinv_mem hρinv_mono hρinv_cont
  have hρinv_0 : ρ_inv 0 = 0 := by simpa [rho_zero] using hρinv_left 0 ⟨le_rfl, hR.le⟩
  set H : ℝ → ℝ := fun u => n (ρ_inv u) / ρ' (ρ_inv u) with hHdef
  have hH_cont : ContinuousOn H (Icc 0 (rho n R)) :=
    (hn.comp hρinv_cont fun u hu => (hρinv_mem u hu).1).div
      (hρ'c.comp hρinv_cont fun u hu => (hρinv_mem u hu).1)
      fun u hu => (hρ'pos _ (hρinv_mem u hu).1).ne'
  have hH_0 : H 0 = 1 := by simp only [hHdef, hρinv_0, hratio_0]
  have hH_pos : ∀ u ∈ Icc 0 (rho n R), 0 < H u := fun u hu => hratio_pos _ (hρinv_mem u hu).1
  have hH_le1 : ∀ u ∈ Icc 0 (rho n R), H u ≤ 1 := fun u hu => hratio_le1 _ (hρinv_mem u hu).1
  have hH_anti : AntitoneOn H (Icc 0 (rho n R)) := fun u₁ hu₁ u₂ hu₂ hle =>
    hratio_anti (hρinv_mem u₁ hu₁).1 (hρinv_mem u₂ hu₂).1 (hρinv_mono.monotoneOn hu₁ hu₂ hle)
  obtain ⟨u_min, hu_minI, hu_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 hP0.le⟩ hH_cont
  set c_min := H u_min
  have hcmin_pos : 0 < c_min := hH_pos u_min hu_minI
  -- Universal change of variables: `rayAngle n R p = 2 ∫₁^{P/p} H(p v) / (v √(v² - 1)) dv`
  have hray_formula : ∀ p ∈ Ioo 0 (rho n R),
      rayAngle n R p = 2 * ∫ v in (1 : ℝ)..(rho n R / p), H (p * v) / (v * √(v ^ 2 - 1)) := by
    intro p hp
    obtain ⟨hrp, hρrp, -, -, -, -⟩ :=
      smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
    set r_p := turn n R p
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := fun r => rho n r / p) (f' := fun r => ρ' r / p)
      (g := fun v => H (p * v) / (v * √(v ^ 2 - 1)))
      (a := r_p) (b := R)
      (by rw [uIcc_of_le hrp.2.le]; exact (hρc.mono (Icc_subset_Icc_left hrp.1.le)).div_const p)
      (fun r hr => by
        rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hr
        exact ((hρd r ⟨(hrp.1.trans hr.1).le, hr.2.le⟩).hasDerivAt
          (Icc_mem_nhds (hrp.1.trans hr.1) hr.2)).div_const p)
      (fun r hr => by
        rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hr
        exact div_nonneg (hρ'pos r ⟨(hrp.1.trans hr.1).le, hr.2.le⟩).le hp.1.le)
    rw [hρrp, div_self hp.1.ne'] at hsub
    rw [← hsub, intervalIntegral.integral_of_le hrp.2.le, integral_Ioc_eq_integral_Ioo,
      rayAngle, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hr0 : 0 < r := hrp.1.trans hr.1
    have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
    have hρgt : p < rho n r := by rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1
    have hρ0 : 0 < rho n r := hp.1.trans hρgt
    have hρ'0 : 0 < ρ' r := hρ'pos r hrI
    have hsq_pos : 0 < √(rho n r ^ 2 - p ^ 2) := sqrt_pos.2 (by nlinarith [hp.1])
    have hmul_p : p * (rho n r / p) = rho n r := mul_div_cancel₀ _ hp.1.ne'
    have hp0 : 0 < p := hp.1
    have hH_val : H (rho n r) = rho n r / (r * ρ' r) := by
      dsimp only [H]
      rw [hρinv_left r hrI, rho]
      field_simp [hr0.ne', hρ'0.ne']
    have hrt : √((rho n r / p) ^ 2 - 1) = √(rho n r ^ 2 - p ^ 2) / p := by
      rw [show (rho n r / p) ^ 2 - 1 = (rho n r ^ 2 - p ^ 2) / p ^ 2 by field_simp [hp0.ne'],
        sqrt_div (by nlinarith [hp0]), sqrt_sq hp0.le]
    simp only [Function.comp_apply, hmul_p, hH_val, hrt]
    field_simp [hp0.ne', hr0.ne', hρ0.ne', hρ'0.ne', hsq_pos.ne']
  have hint_Hv : ∀ p ∈ Ioo 0 (rho n R), ∀ b ∈ Icc 1 (rho n R / p),
      IntegrableOn (fun v => H (p * v) / (v * √(v ^ 2 - 1))) (Ioc 1 b) := by
    intro p hp b hb
    have hp0 : 0 < p := hp.1
    have hcont_H : ContinuousOn (fun v => H (p * v)) (Icc 1 b) :=
      hH_cont.comp (continuousOn_const.mul continuousOn_id) fun v hv =>
        ⟨mul_nonneg hp0.le (zero_le_one.trans hv.1), by
          have : v ≤ rho n R / p := hv.2.trans hb.2
          rwa [le_div_iff₀ hp0, mul_comm] at this⟩
    have hcont_div : ContinuousOn (fun v => H (p * v) / (v * √(v ^ 2 - 1))) (Ioc 1 b) :=
      (hcont_H.mono Ioc_subset_Icc_self).div
        (continuousOn_id.mul (((continuous_id.pow 2).sub continuous_const).sqrt.continuousOn))
        fun v hv => by
          have hv0 : 0 < v := zero_lt_one.trans hv.1
          have hsq : 0 < √(v ^ 2 - 1) := sqrt_pos.2 (by nlinarith [hv.1])
          exact (mul_pos hv0 hsq).ne'
    have hmeas : AEStronglyMeasurable (fun v => H (p * v) / (v * √(v ^ 2 - 1)))
        (volume.restrict (Ioc 1 b)) :=
      hcont_div.aestronglyMeasurable measurableSet_Ioc
    refine Integrable.mono' (secK_integrableOn hb.1) hmeas
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun v hv => ?_))
    have hv0 : 0 < v := zero_lt_one.trans hv.1
    have hvI : p * v ∈ Icc 0 (rho n R) :=
      ⟨mul_nonneg hp0.le hv0.le, by
        have : v ≤ rho n R / p := hv.2.trans hb.2
        rwa [le_div_iff₀ hp0, mul_comm] at this⟩
    rw [Real.norm_of_nonneg (div_nonneg (hH_pos _ hvI).le (by positivity))]
    exact div_le_div_of_nonneg_right (hH_le1 _ hvI) (by positivity)
  refine ⟨hn, ⟨ρ', hρd, hρ'c, hρ'pos⟩, ?_, ?_, ?_, ?_⟩
  · -- `angle_strictAnti`
    intro p₁ hp₁ p₂ hp₂ hlt
    have hp₁0 : 0 < p₁ := hp₁.1
    have hp₂0 : 0 < p₂ := hp₂.1
    rw [hray_formula p₁ hp₁, hray_formula p₂ hp₂]
    have hb2 : 1 < rho n R / p₂ := (one_lt_div hp₂.1).2 hp₂.2
    have hb12 : rho n R / p₂ < rho n R / p₁ := div_lt_div_of_pos_left hP0 hp₁.1 hlt
    have hi1_full : IntervalIntegrable (fun v => H (p₁ * v) / (v * √(v ^ 2 - 1)))
        volume 1 (rho n R / p₁) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hb2.trans hb12).le).2
        (hint_Hv p₁ hp₁ (rho n R / p₁) ⟨(hb2.trans hb12).le, le_rfl⟩)
    have hi1_a : IntervalIntegrable (fun v => H (p₁ * v) / (v * √(v ^ 2 - 1)))
        volume 1 (rho n R / p₂) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb2.le).2
        (hint_Hv p₁ hp₁ (rho n R / p₂) ⟨hb2.le, hb12.le⟩)
    have hi1_b : IntervalIntegrable (fun v => H (p₁ * v) / (v * √(v ^ 2 - 1)))
        volume (rho n R / p₂) (rho n R / p₁) :=
      hi1_full.mono_set (by
        rw [uIcc_of_le hb12.le, uIcc_of_le (hb2.trans hb12).le]; exact Icc_subset_Icc_left hb2.le)
    have hi2 : IntervalIntegrable (fun v => H (p₂ * v) / (v * √(v ^ 2 - 1)))
        volume 1 (rho n R / p₂) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb2.le).2
        (hint_Hv p₂ hp₂ (rho n R / p₂) ⟨hb2.le, le_rfl⟩)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1_a hi1_b]
    have hmain : ∫ v in (1 : ℝ)..(rho n R / p₂), H (p₂ * v) / (v * √(v ^ 2 - 1)) ≤
        ∫ v in (1 : ℝ)..(rho n R / p₂), H (p₁ * v) / (v * √(v ^ 2 - 1)) := by
      refine intervalIntegral.integral_mono_on hb2.le hi2 hi1_a fun v hv => ?_
      have hv0 : 0 < v := zero_lt_one.trans_le hv.1
      have h1I : p₁ * v ∈ Icc 0 (rho n R) :=
        ⟨by positivity, by nlinarith [hv.2, (le_div_iff₀ hp₂.1).1 hv.2]⟩
      have h2I : p₂ * v ∈ Icc 0 (rho n R) :=
        ⟨by positivity, by rw [mul_comm]; exact (le_div_iff₀ hp₂.1).1 hv.2⟩
      exact div_le_div_of_nonneg_right (hH_anti h1I h2I (by nlinarith)) (by positivity)
    have htail : 0 < ∫ v in (rho n R / p₂)..(rho n R / p₁), H (p₁ * v) / (v * √(v ^ 2 - 1)) := by
      have hk_int : IntervalIntegrable (fun v => c_min * (1 / (v * √(v ^ 2 - 1))))
          volume (rho n R / p₂) (rho n R / p₁) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb12.le).2
          ((secK_integrableOn (hb2.trans hb12).le).mono_set
            (Ioc_subset_Ioc_left hb2.le))).const_mul _
      have hle := intervalIntegral.integral_mono_on hb12.le hk_int hi1_b fun v hv => by
        have hv0 : 0 < v := zero_lt_one.trans (hb2.trans_le hv.1)
        have h1I : p₁ * v ∈ Icc 0 (rho n R) :=
          ⟨by positivity, by rw [mul_comm]; exact (le_div_iff₀ hp₁.1).1 hv.2⟩
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (hu_min h1I) (by positivity)
      rw [intervalIntegral.integral_const_mul, secK_integral hb2.le hb12.le] at hle
      have hdiv_lt : 1 / (rho n R / p₁) < 1 / (rho n R / p₂) :=
        one_div_lt_one_div_of_lt (by positivity) hb12
      have harc : Real.arcsin (1 / (rho n R / p₁)) < Real.arcsin (1 / (rho n R / p₂)) :=
        Real.arcsin_lt_arcsin (by linarith [show (0 : ℝ) < 1 / (rho n R / p₁) by positivity])
          hdiv_lt (by rw [one_div_div]; exact (div_lt_one hP0).2 hp₂.2 |>.le)
      have hpos : 0 < c_min * (Real.arcsin (1 / (rho n R / p₂)) -
          Real.arcsin (1 / (rho n R / p₁))) := mul_pos hcmin_pos (sub_pos.2 harc)
      exact hpos.trans_le hle
    linarith
  · -- `angle_cont`: uniform continuity of `H` on `[0, P]` + tail bound
    intro p₀ hp₀
    have hp₀0 : 0 < p₀ := hp₀.1
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hH_uc : UniformContinuousOn H (Icc 0 (rho n R)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hH_cont
    rw [Metric.uniformContinuousOn_iff] at hH_uc
    obtain ⟨η, hη, hHη⟩ := hH_uc (ε / (2 * π)) (by positivity)
    have harcsin_c : ContinuousAt (fun p => Real.arcsin (p / rho n R)) p₀ :=
      Real.continuous_arcsin.continuousAt.comp (continuousAt_id.div_const _)
    rw [Metric.continuousAt_iff] at harcsin_c
    obtain ⟨δ₁, hδ₁, hδ₁_arc⟩ := harcsin_c (ε / 4) (by positivity)
    set δ := min (min (p₀ / 2) (rho n R - p₀)) (min δ₁ (η * p₀ / (4 * rho n R)))
    refine ⟨δ, lt_min (lt_min (by linarith [hp₀.1]) (sub_pos.2 hp₀.2))
      (lt_min hδ₁ (by positivity)), fun p hp hdist => ?_⟩
    have hp0 : 0 < p := hp.1
    rw [Real.dist_eq] at hdist ⊢
    rw [hray_formula p hp, hray_formula p₀ hp₀, ← mul_sub, abs_mul, abs_of_pos two_pos]
    set a := min (rho n R / p) (rho n R / p₀)
    set b := max (rho n R / p) (rho n R / p₀)
    have ha1 : 1 < a := lt_min ((one_lt_div hp.1).2 hp.2) ((one_lt_div hp₀.1).2 hp₀.2)
    have hab : a ≤ b := min_le_max
    have hpgt : p₀ / 2 < p := by
      have : |p - p₀| < p₀ / 2 := hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      linarith [(abs_lt.1 this).1]
    have ha_le : a ≤ 2 * rho n R / p₀ := by
      calc a ≤ rho n R / p₀ := min_le_right _ _
        _ ≤ 2 * rho n R / p₀ := by
            exact div_le_div_of_nonneg_right (by linarith [hP0]) hp₀.1.le
    have hH_close : ∀ v ∈ Icc 1 a, |H (p * v) - H (p₀ * v)| ≤ ε / (2 * π) := by
      intro v hv
      have h1I : p * v ∈ Icc 0 (rho n R) :=
        ⟨by have : 0 < v := zero_lt_one.trans_le hv.1; positivity, by
          have : v ≤ rho n R / p := hv.2.trans (min_le_left _ _)
          rwa [le_div_iff₀ hp.1, mul_comm] at this⟩
      have h2I : p₀ * v ∈ Icc 0 (rho n R) :=
        ⟨by have : 0 < v := zero_lt_one.trans_le hv.1; positivity, by
          have : v ≤ rho n R / p₀ := hv.2.trans (min_le_right _ _)
          rwa [le_div_iff₀ hp₀.1, mul_comm] at this⟩
      have hdiff : dist (p * v) (p₀ * v) < η := by
        rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_pos (zero_lt_one.trans_le hv.1)]
        have hd_lt : |p - p₀| < η * p₀ / (4 * rho n R) :=
          hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        calc |p - p₀| * v ≤ |p - p₀| * (2 * rho n R / p₀) :=
              mul_le_mul_of_nonneg_left (hv.2.trans ha_le) (abs_nonneg _)
          _ < (η * p₀ / (4 * rho n R)) * (2 * rho n R / p₀) :=
              mul_lt_mul_of_pos_right hd_lt (by positivity)
          _ = η / 2 := by field_simp; ring
          _ < η := by linarith
      exact (Real.dist_eq _ _ ▸ hHη _ h1I _ h2I hdiff).le
    have htail_bound : ∫ v in a..b, 1 / (v * √(v ^ 2 - 1)) < ε / 4 := by
      rw [secK_integral ha1.le hab]
      have h1a : 1 / a = max (p / rho n R) (p₀ / rho n R) := by
        rcases le_total p p₀ with hle | hle
        · have hdiv : rho n R / p₀ ≤ rho n R / p := div_le_div_of_nonneg_left hP0.le hp.1 hle
          rw [show a = rho n R / p₀ from min_eq_right hdiv, one_div_div,
            max_eq_right (div_le_div_of_nonneg_right hle hP0.le)]
        · have hdiv : rho n R / p ≤ rho n R / p₀ := div_le_div_of_nonneg_left hP0.le hp₀.1 hle
          rw [show a = rho n R / p from min_eq_left hdiv, one_div_div,
            max_eq_left (div_le_div_of_nonneg_right hle hP0.le)]
      have h1b : 1 / b = min (p / rho n R) (p₀ / rho n R) := by
        rcases le_total p p₀ with hle | hle
        · have hdiv : rho n R / p₀ ≤ rho n R / p := div_le_div_of_nonneg_left hP0.le hp.1 hle
          rw [show b = rho n R / p from max_eq_left hdiv, one_div_div,
            min_eq_left (div_le_div_of_nonneg_right hle hP0.le)]
        · have hdiv : rho n R / p ≤ rho n R / p₀ := div_le_div_of_nonneg_left hP0.le hp₀.1 hle
          rw [show b = rho n R / p₀ from max_eq_right hdiv, one_div_div,
            min_eq_right (div_le_div_of_nonneg_right hle hP0.le)]
      rw [h1a, h1b]
      have harc_dist := hδ₁_arc (by
        rw [Real.dist_eq]
        exact hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      rw [Real.dist_eq] at harc_dist
      rcases le_total (p / rho n R) (p₀ / rho n R) with hle | hle
      · rw [max_eq_right hle, min_eq_left hle]
        have := (abs_lt.1 harc_dist).1; linarith
      · rw [max_eq_left hle, min_eq_right hle]
        have := (abs_lt.1 harc_dist).2; linarith
    -- Split `∫_1^{P/p} - ∫_1^{P/p₀}` into `∫_1^a (diff)` and `± ∫_a^b`
    have hip_a : IntervalIntegrable (fun v => H (p * v) / (v * √(v ^ 2 - 1))) volume 1 a :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha1.le).2
        (hint_Hv p hp a ⟨ha1.le, min_le_left _ _⟩)
    have hip0_a : IntervalIntegrable (fun v => H (p₀ * v) / (v * √(v ^ 2 - 1))) volume 1 a :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha1.le).2
        (hint_Hv p₀ hp₀ a ⟨ha1.le, min_le_right _ _⟩)
    have hdiff_bound : |∫ v in (1 : ℝ)..a,
        (H (p * v) / (v * √(v ^ 2 - 1)) - H (p₀ * v) / (v * √(v ^ 2 - 1)))| ≤ ε / 4 := by
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) ha1.le
        (f := fun v => H (p * v) / (v * √(v ^ 2 - 1)) - H (p₀ * v) / (v * √(v ^ 2 - 1)))
      have hk_int : IntervalIntegrable (fun v => (ε / (2 * π)) * (1 / (v * √(v ^ 2 - 1))))
          volume 1 a :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha1.le).2
          (secK_integrableOn ha1.le)).const_mul _
      have h2 : ∫ v in (1 : ℝ)..a,
          |H (p * v) / (v * √(v ^ 2 - 1)) - H (p₀ * v) / (v * √(v ^ 2 - 1))| ≤
          ∫ v in (1 : ℝ)..a, (ε / (2 * π)) * (1 / (v * √(v ^ 2 - 1))) := by
        refine intervalIntegral.integral_mono_on ha1.le (hip_a.sub hip0_a).abs hk_int fun v hv => ?_
        have hv0 : 0 < v := zero_lt_one.trans_le hv.1
        rw [← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ v * √(v ^ 2 - 1)), mul_one_div]
        exact div_le_div_of_nonneg_right (hH_close v hv) (by positivity)
      rw [intervalIntegral.integral_const_mul, secK_integral_from_one ha1.le] at h2
      have h3 : (ε / (2 * π)) * (π / 2 - Real.arcsin (1 / a)) ≤ ε / 4 := by
        have harc_nn : 0 ≤ Real.arcsin (1 / a) :=
          Real.arcsin_nonneg.2 (by have : 0 < a := zero_lt_one.trans ha1; positivity)
        calc (ε / (2 * π)) * (π / 2 - Real.arcsin (1 / a))
            ≤ (ε / (2 * π)) * (π / 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = ε / 4 := by field_simp; ring
      exact h1.trans (h2.trans h3)
    have hsplit_abs : |(∫ v in (1 : ℝ)..(rho n R / p), H (p * v) / (v * √(v ^ 2 - 1))) -
        (∫ v in (1 : ℝ)..(rho n R / p₀), H (p₀ * v) / (v * √(v ^ 2 - 1)))| < ε / 2 := by
      rcases le_total (rho n R / p) (rho n R / p₀) with hle | hle
      · have ha_eq : a = rho n R / p := min_eq_left hle
        have hb_eq : b = rho n R / p₀ := max_eq_right hle
        have hip0_full : IntervalIntegrable (fun v => H (p₀ * v) / (v * √(v ^ 2 - 1)))
            volume 1 b :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (ha1.trans_le hab).le).2
            (hint_Hv p₀ hp₀ b ⟨(ha1.trans_le hab).le, hb_eq.le⟩)
        have hip0_b : IntervalIntegrable (fun v => H (p₀ * v) / (v * √(v ^ 2 - 1))) volume a b :=
          hip0_full.mono_set (by
            rw [uIcc_of_le hab, uIcc_of_le (ha1.trans_le hab).le]; exact Icc_subset_Icc_left ha1.le)
        rw [← ha_eq, ← hb_eq, ← intervalIntegral.integral_add_adjacent_intervals hip0_a hip0_b,
          show (∫ v in (1 : ℝ)..a, H (p * v) / (v * √(v ^ 2 - 1))) -
            ((∫ v in (1 : ℝ)..a, H (p₀ * v) / (v * √(v ^ 2 - 1))) +
              ∫ v in a..b, H (p₀ * v) / (v * √(v ^ 2 - 1))) =
            (∫ v in (1 : ℝ)..a,
              (H (p * v) / (v * √(v ^ 2 - 1)) - H (p₀ * v) / (v * √(v ^ 2 - 1)))) -
              ∫ v in a..b, H (p₀ * v) / (v * √(v ^ 2 - 1)) by
              rw [intervalIntegral.integral_sub hip_a hip0_a]; ring]
        have htail_le : |∫ v in a..b, H (p₀ * v) / (v * √(v ^ 2 - 1))| ≤
            ∫ v in a..b, 1 / (v * √(v ^ 2 - 1)) := by
          have hnn : 0 ≤ ∫ v in a..b, H (p₀ * v) / (v * √(v ^ 2 - 1)) :=
            intervalIntegral.integral_nonneg hab fun v hv => by
              have hv0 : 0 < v := zero_lt_one.trans (ha1.trans_le hv.1)
              have hI : p₀ * v ∈ Icc 0 (rho n R) :=
                ⟨by positivity, by
                  have : v ≤ rho n R / p₀ := hv.2.trans hb_eq.le
                  rwa [le_div_iff₀ hp₀.1, mul_comm] at this⟩
              exact div_nonneg (hH_pos _ hI).le (by positivity)
          rw [abs_of_nonneg hnn]
          exact intervalIntegral.integral_mono_on hab hip0_b
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
              ((secK_integrableOn (ha1.trans_le hab).le).mono_set (Ioc_subset_Ioc_left ha1.le)))
            fun v hv => by
              have hv0 : 0 < v := zero_lt_one.trans (ha1.trans_le hv.1)
              have hI : p₀ * v ∈ Icc 0 (rho n R) :=
                ⟨by positivity, by
                  have : v ≤ rho n R / p₀ := hv.2.trans hb_eq.le
                  rwa [le_div_iff₀ hp₀.1, mul_comm] at this⟩
              exact div_le_div_of_nonneg_right (hH_le1 _ hI) (by positivity)
        have htri := abs_sub
          (∫ v in (1 : ℝ)..a,
            (H (p * v) / (v * √(v ^ 2 - 1)) - H (p₀ * v) / (v * √(v ^ 2 - 1))))
          (∫ v in a..b, H (p₀ * v) / (v * √(v ^ 2 - 1)))
        linarith
      · have ha_eq : a = rho n R / p₀ := min_eq_right hle
        have hb_eq : b = rho n R / p := max_eq_left hle
        have hip_full : IntervalIntegrable (fun v => H (p * v) / (v * √(v ^ 2 - 1))) volume 1 b :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (ha1.trans_le hab).le).2
            (hint_Hv p hp b ⟨(ha1.trans_le hab).le, hb_eq.le⟩)
        have hip_b : IntervalIntegrable (fun v => H (p * v) / (v * √(v ^ 2 - 1))) volume a b :=
          hip_full.mono_set (by
            rw [uIcc_of_le hab, uIcc_of_le (ha1.trans_le hab).le]; exact Icc_subset_Icc_left ha1.le)
        rw [← ha_eq, ← hb_eq, ← intervalIntegral.integral_add_adjacent_intervals hip_a hip_b,
          show ((∫ v in (1 : ℝ)..a, H (p * v) / (v * √(v ^ 2 - 1))) +
              ∫ v in a..b, H (p * v) / (v * √(v ^ 2 - 1))) -
            (∫ v in (1 : ℝ)..a, H (p₀ * v) / (v * √(v ^ 2 - 1))) =
            (∫ v in (1 : ℝ)..a,
              (H (p * v) / (v * √(v ^ 2 - 1)) - H (p₀ * v) / (v * √(v ^ 2 - 1)))) +
              ∫ v in a..b, H (p * v) / (v * √(v ^ 2 - 1)) by
              rw [intervalIntegral.integral_sub hip_a hip0_a]; ring]
        have htail_le : |∫ v in a..b, H (p * v) / (v * √(v ^ 2 - 1))| ≤
            ∫ v in a..b, 1 / (v * √(v ^ 2 - 1)) := by
          have hnn : 0 ≤ ∫ v in a..b, H (p * v) / (v * √(v ^ 2 - 1)) :=
            intervalIntegral.integral_nonneg hab fun v hv => by
              have hv0 : 0 < v := zero_lt_one.trans (ha1.trans_le hv.1)
              have hI : p * v ∈ Icc 0 (rho n R) :=
                ⟨by positivity, by
                  have : v ≤ rho n R / p := hv.2.trans hb_eq.le
                  rwa [le_div_iff₀ hp.1, mul_comm] at this⟩
              exact div_nonneg (hH_pos _ hI).le (by positivity)
          rw [abs_of_nonneg hnn]
          exact intervalIntegral.integral_mono_on hab hip_b
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
              ((secK_integrableOn (ha1.trans_le hab).le).mono_set (Ioc_subset_Ioc_left ha1.le)))
            fun v hv => by
              have hv0 : 0 < v := zero_lt_one.trans (ha1.trans_le hv.1)
              have hI : p * v ∈ Icc 0 (rho n R) :=
                ⟨by positivity, by
                  have : v ≤ rho n R / p := hv.2.trans hb_eq.le
                  rwa [le_div_iff₀ hp.1, mul_comm] at this⟩
              exact div_le_div_of_nonneg_right (hH_le1 _ hI) (by positivity)
        have htri := abs_add_le
          (∫ v in (1 : ℝ)..a,
            (H (p * v) / (v * √(v ^ 2 - 1)) - H (p₀ * v) / (v * √(v ^ 2 - 1))))
          (∫ v in a..b, H (p * v) / (v * √(v ^ 2 - 1)))
        linarith
    linarith
  · -- `angle_tendsto_zero`
    have hup : Tendsto (fun p => π - 2 * Real.arcsin (p / rho n R)) (𝓝[<] (rho n R)) (𝓝 0) := by
      have h1 : Tendsto (fun p => π - 2 * Real.arcsin (p / rho n R)) (𝓝 (rho n R))
          (𝓝 (π - 2 * Real.arcsin (rho n R / rho n R))) :=
        tendsto_const_nhds.sub ((Real.continuous_arcsin.tendsto _).comp
          (tendsto_id.div_const _) |>.const_mul 2)
      rw [div_self hP0.ne', Real.arcsin_one, show π - 2 * (π / 2) = 0 by ring] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT hP0] with p hp
      exact (smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp).2.2.2.2.2.le
    · filter_upwards [Ioo_mem_nhdsLT hP0] with p hp
      have hp0 : 0 < p := hp.1
      rw [hray_formula p hp]
      have hb : 1 < rho n R / p := (one_lt_div hp.1).2 hp.2
      have hle := intervalIntegral.integral_mono_on hb.le
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).2
          (hint_Hv p hp (rho n R / p) ⟨hb.le, le_rfl⟩))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).2 (secK_integrableOn hb.le))
        fun v hv => by
          have hv0 : 0 < v := zero_lt_one.trans_le hv.1
          have hI : p * v ∈ Icc 0 (rho n R) :=
            ⟨by positivity, by rw [mul_comm]; exact (le_div_iff₀ hp.1).1 hv.2⟩
          exact div_le_div_of_nonneg_right (hH_le1 _ hI) (by positivity)
      rw [secK_integral_from_one hb.le, one_div_div] at hle
      linarith
  · -- `angle_tendsto_pi`
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hH0_c : ContinuousWithinAt H (Icc 0 (rho n R)) 0 := hH_cont 0 ⟨le_rfl, hP0.le⟩
    rw [Metric.continuousWithinAt_iff] at hH0_c
    obtain ⟨δ₀, hδ₀, hHδ⟩ := hH0_c (ε / (2 * π)) (by positivity)
    set δ := min (rho n R / 2) (δ₀ / 2)
    have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδP : δ < rho n R := (min_le_left _ _).trans_lt (by linarith)
    have hsin_c : ContinuousAt (fun p => Real.arcsin (p / δ)) 0 :=
      Real.continuous_arcsin.continuousAt.comp (continuousAt_id.div_const _)
    rw [Metric.continuousAt_iff] at hsin_c
    obtain ⟨δ₁, hδ₁, hδ₁_sin⟩ := hsin_c (ε / 4) (by positivity)
    refine ⟨min δ δ₁, lt_min hδpos hδ₁, fun p hp0 hdist => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hp0] at hdist
    have hpδ : p < δ := hdist.trans_le (min_le_left _ _)
    have hpI : p ∈ Ioo 0 (rho n R) := ⟨hp0, hpδ.trans hδP⟩
    rw [hray_formula p hpI]
    have hbP : 1 < rho n R / p := (one_lt_div hp0).2 hpI.2
    have hbδ : 1 < δ / p := (one_lt_div hp0).2 hpδ
    have hbδP : δ / p ≤ rho n R / p := div_le_div_of_nonneg_right hδP.le hp0.le
    -- Upper bound `≤ π`
    have hp_pos : 0 < p := hp0
    have hup_le : 2 * ∫ v in (1 : ℝ)..(rho n R / p), H (p * v) / (v * √(v ^ 2 - 1)) ≤ π := by
      have hle := intervalIntegral.integral_mono_on hbP.le
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hbP.le).2
          (hint_Hv p hpI (rho n R / p) ⟨hbP.le, le_rfl⟩))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hbP.le).2 (secK_integrableOn hbP.le))
        fun v hv => by
          have hv0 : 0 < v := zero_lt_one.trans_le hv.1
          have hI : p * v ∈ Icc 0 (rho n R) :=
            ⟨mul_nonneg hp_pos.le hv0.le, by rw [mul_comm]; exact (le_div_iff₀ hp_pos).1 hv.2⟩
          exact div_le_div_of_nonneg_right (hH_le1 _ hI) (by positivity)
      rw [secK_integral_from_one hbP.le, one_div_div] at hle
      have harc_nn : 0 ≤ Real.arcsin (p / rho n R) :=
        Real.arcsin_nonneg.2 (div_nonneg hp_pos.le hP0.le)
      linarith
    -- Lower bound `> π - ε`
    have hi_full : IntervalIntegrable (fun v => H (p * v) / (v * √(v ^ 2 - 1)))
        volume 1 (rho n R / p) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hbP.le).2
        (hint_Hv p hpI (rho n R / p) ⟨hbP.le, le_rfl⟩)
    have hi_a : IntervalIntegrable (fun v => H (p * v) / (v * √(v ^ 2 - 1)))
        volume 1 (δ / p) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hbδ.le).2
        (hint_Hv p hpI (δ / p) ⟨hbδ.le, hbδP⟩)
    have hi_b : IntervalIntegrable (fun v => H (p * v) / (v * √(v ^ 2 - 1)))
        volume (δ / p) (rho n R / p) :=
      hi_full.mono_set (by
        rw [uIcc_of_le hbδP, uIcc_of_le hbP.le]; exact Icc_subset_Icc_left hbδ.le)
    have htail_nn : 0 ≤ ∫ v in (δ / p)..(rho n R / p), H (p * v) / (v * √(v ^ 2 - 1)) :=
      intervalIntegral.integral_nonneg hbδP fun v hv => by
        have hv0 : 0 < v := zero_lt_one.trans (hbδ.trans_le hv.1)
        have hI : p * v ∈ Icc 0 (rho n R) :=
          ⟨mul_nonneg hp_pos.le hv0.le, by rw [mul_comm]; exact (le_div_iff₀ hp_pos).1 hv.2⟩
        exact div_nonneg (hH_pos _ hI).le (by positivity)
    have hlo_a : (1 - ε / (2 * π)) * (π / 2 - Real.arcsin (p / δ)) ≤
        ∫ v in (1 : ℝ)..(δ / p), H (p * v) / (v * √(v ^ 2 - 1)) := by
      have hk_int : IntervalIntegrable
          (fun v => (1 - ε / (2 * π)) * (1 / (v * √(v ^ 2 - 1)))) volume 1 (δ / p) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hbδ.le).2
          (secK_integrableOn hbδ.le)).const_mul _
      have hle := intervalIntegral.integral_mono_on hbδ.le hk_int hi_a fun v hv => by
        have hv0 : 0 < v := zero_lt_one.trans_le hv.1
        have hI : p * v ∈ Icc 0 (rho n R) :=
          ⟨mul_nonneg hp_pos.le hv0.le, by
            have : p * v ≤ δ := by rw [mul_comm]; exact (le_div_iff₀ hp_pos).1 hv.2
            exact this.trans hδP.le⟩
        have hlt_δ₀ : dist (p * v) 0 < δ₀ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hI.1]
          have : p * v ≤ δ := by rw [mul_comm]; exact (le_div_iff₀ hp_pos).1 hv.2
          exact this.trans_lt ((min_le_right _ _).trans_lt (by linarith))
        have hH_ge : 1 - ε / (2 * π) ≤ H (p * v) := by
          have h1 := hHδ hI hlt_δ₀
          rw [Real.dist_eq, hH_0, abs_lt] at h1; linarith
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right hH_ge (by positivity)
      rw [intervalIntegral.integral_const_mul, secK_integral_from_one hbδ.le, one_div_div] at hle
      exact hle
    have hsin_lt : Real.arcsin (p / δ) < ε / 4 := by
      have h1 := hδ₁_sin (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hp_pos]
        exact hdist.trans_le (min_le_right _ _))
      rw [Real.dist_eq, zero_div, Real.arcsin_zero, sub_zero, abs_lt] at h1
      exact h1.2
    have hsin_nn : 0 ≤ Real.arcsin (p / δ) :=
      Real.arcsin_nonneg.2 (div_nonneg hp_pos.le hδpos.le)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_a hi_b] at hup_le ⊢
    rw [Real.dist_eq, abs_lt]
    have hlo_final : π - ε < 2 * ((1 - ε / (2 * π)) * (π / 2 - Real.arcsin (p / δ))) := by
      have hmul : 2 * ((1 - ε / (2 * π)) * (π / 2 - Real.arcsin (p / δ))) =
          π - ε / 2 - 2 * Real.arcsin (p / δ) + (ε / π) * Real.arcsin (p / δ) := by
        field_simp; ring
      rw [hmul]
      have hterm : 0 ≤ (ε / π) * Real.arcsin (p / δ) := by positivity
      linarith
    exact ⟨by linarith, by linarith⟩

/-- Explicit arbitrary-amplitude quadratic radial refractive index `n(r) = c₀ + c₁ r²`. -/
def quadIndex (c₀ c₁ r : ℝ) : ℝ := c₀ + c₁ * r ^ 2

/-- **Arbitrary-amplitude non-near-flat witness family.** For ANY `R > 0`, `c₀ > 0`, and `c₁ ≥ 0`
(with arbitrarily large `c₁ R²`, arbitrarily far from constant/flat metrics), `quadIndex c₀ c₁`
satisfies every hypothesis of `IsSimpleHerglotzRadial`. -/
theorem quadIndex_isSimpleHerglotzRadial {R c₀ c₁ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀)
    (hc₁ : 0 ≤ c₁) :
    IsSimpleHerglotzRadial (quadIndex c₀ c₁) R := by
  refine isSimpleHerglotzRadial_of_ratio_antitone (ρ' := fun r => c₀ + 3 * c₁ * r ^ 2) hR
    (by unfold quadIndex; fun_prop) ?_ (by fun_prop) (fun r _ => by positivity) ?_
  · intro r _
    have h1 : HasDerivAt (fun x : ℝ => c₀ * x + c₁ * x ^ 3) (c₀ + 3 * c₁ * r ^ 2) r := by
      have ha := (hasDerivAt_id' r).const_mul c₀
      have hb := (hasDerivAt_pow 3 r).const_mul c₁
      convert ha.add hb using 1; push_cast; ring
    have hfun : rho (quadIndex c₀ c₁) = fun x => c₀ * x + c₁ * x ^ 3 := by
      ext x; unfold rho quadIndex; ring
    rw [hfun]; exact h1.hasDerivWithinAt
  · intro a ha b hb hab
    simp only [quadIndex]
    have hda : 0 < c₀ + 3 * c₁ * a ^ 2 := by positivity
    have hdb : 0 < c₀ + 3 * c₁ * b ^ 2 := by positivity
    rw [div_le_div_iff₀ hdb hda]
    have hsq : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha.1 hab 2
    have hprod : 0 ≤ 2 * c₀ * c₁ * (b ^ 2 - a ^ 2) :=
      mul_nonneg (mul_nonneg (by positivity) hc₁) (sub_nonneg.2 hsq)
    linarith

/-- **Concrete arbitrary-amplitude 3D rigidity corollary:** if any simple Herglotz radial medium
on `B_R ⊂ ℝ³` has the same 3D Riemannian boundary distances on `S²_R` as the non-near-flat medium
`n₀(r) = 1 + 10 r²`, then `n(r) = 1 + 10 r²` for all `r ∈ [0, R]`. -/
theorem quadIndex_boundary_rigidity_3D_example {n : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (h : IsSimpleHerglotzRadial n R)
    (hdist : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      radialBdryDist n R x y = radialBdryDist (quadIndex 1 10) R x y) :
    ∀ r ∈ Icc 0 R, n r = 1 + 10 * r ^ 2 :=
  radial_boundary_rigidity_3D hR h
    (quadIndex_isSimpleHerglotzRadial hR one_pos (by norm_num)) hdist

end MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
