/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.HerglotzWaveguideBoundaryNonUniqueness3D

/-!
# 3D Outer-Shell Nonlinear Boundary Rigidity Above a Waveguide (Gerver–Markushevich Dichotomy)

Proves **arbitrary-amplitude (non-near-flat) 3D nonlinear outer-shell boundary rigidity** above an
**arbitrary** interior core / low-velocity waveguide `[0, rs)`, together with the **exact 3D
Gerver–Markushevich sharp uniqueness / non-uniqueness dichotomy** pairing outer-shell uniqueness
with the 3D waveguide counterexample of `HerglotzWaveguideBoundaryNonUniqueness3D`:

1. **Smooth `C¹` rational core extension (`outerShellExt`, `outerShellExtDeriv`):** Given any
   continuous nonnegative radial index `n` on `[0, R]` whose outer shell `[rs, R]` (`0 < rs < R`)
   satisfies Herglotz's condition `ρ' > 0` with `n(rs) > 0`, constructs an explicit `C¹`-matching
   strictly monotone Herglotz extension `nExt` on all of `[0, R]` agreeing identically with `n` on
   `[rs, R]`, so `turn`, `rayAngle`, `rayTime`, `delayTime`, and `timeL` agree identically for
   every outer-shell ray parameter `p ∈ (ρ(rs), ρ(R))` with **zero** hypotheses on `n` inside
   `[0, rs)`.
2. **Local outer-shell Herglotz–Wiechert inversion & Benndorf's law
   (`herglotz_wiechert_inversion_outerShell`, `rayAngle_determines_outerShell_index`,
   `benndorf_law_outerShell`, `delayTime_add_mul_ge_rayTime_outerShell`):** Proves exact local
   Abel–Herglotz–Wiechert inversion on `(rs, R)`, outer-shell uniqueness from ray-angle data on
   `(p_*, ρ(R))`, local Benndorf bounds, local Legendre minimization, and `rayTime n R p → 0` as
   `p → ρ(R)⁻`.
3. **Unconditional interior-dip lower bound & outer-shell Clairaut realization
   (`radialLen_ge_twice_radial_integral`, `radialLen_ge_rayTime_of_outerShell_curve`,
   `radialBdryDist_eq_rayTime_of_shell_dominant`):** Any admissible `C¹` curve entering
   `Metric.closedBall 0 rs` has length at least `2 ∫_{rs}^R n(r) dr > 0` regardless of what `n`
   does inside `[0, rs)`, while any curve staying in `[rs, R]` has length at least `rayTime`.
   Consequently, whenever `rayTime n R p < 2 ∫_{rs}^R n(r) dr` (which holds automatically in an
   explicit boundary collar `(p_c, ρ(R))`), the outer-shell Clairaut geodesic realizes
   `radialBdryDist n R x y` unconditionally.
4. **Unconditional arbitrary-interior local collar 3D boundary rigidity
   (`radial_collar_boundary_rigidity_3D`):** For ANY two radial media `n₁, n₂` with outer Herglotz
   shells `[r₁, R]` and `[r₂, R]`—with **ZERO** hypotheses inside `[0, r₁)` or `[0, r₂)` beyond
   continuity and nonnegativity—equal small-angle 3D boundary distances (`angle x y < θ₀`) force
   `n₁ = n₂` on a positive-thickness boundary collar `[r_c, R]` (`max r₁ r₂ < r_c < R`).
5. **Full outer-shell horizon 3D boundary rigidity**
   (`radial_outerShell_horizon_boundary_rigidity_3D`):
   Whenever outer-shell Clairaut rays realize `radialBdryDist` down to the waveguide horizon `rs`
   (with `rayAngle < π` on `(ρ(rs), ρ(R))`), equal 3D boundary distances on `S²_R × S²_R` uniquely
   determine `n₁ = n₂` on the **entire** outer shell `[rs, R]` down to `rs`, without pre-assuming
   either `ρ(R)` or `ρ(rs)`.
6. **Exact 3D Gerver–Markushevich sharp waveguide dichotomy (`wgN_isOuterShellHerglotzRadial`,
   `wgN_outerShell_realizes_bdryDist`, `gerver_markushevich_3D_sharp_dichotomy`):** On `B_3 ⊂ ℝ³`,
   any outer-shell Herglotz medium sharing `radialBdryDist` with `wgN wgB₁` is uniquely forced to
   equal `exp (-1)` on the entire outer shell `[exp 1, 3]`, while `wgN wgB₁` and `wgN wgB₂` are
   distinct inside the low-velocity waveguide `(1, exp 1)` yet have identical 3D boundary distances
   for every pair `x, y ∈ S²_3`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStripping3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.HerglotzWaveguideBoundaryNonUniqueness3D

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ## Section 1: Outer-Shell Herglotz Structure & Smooth `C¹` Rational Extension -/

/-- An **outer-shell Herglotz radial medium** on `[rs, R] ⊆ [0, R]` with an **arbitrary** interior
core `[0, rs)` (allowing arbitrary low-velocity waveguides, high-velocity anomalies, or
non-monotone profiles inside `[0, rs)`): `n` is continuous and nonnegative on `[0, R]`, positive
at `rs`, `ρ(r) = r n(r)` has a continuous strictly positive derivative on `[rs, R]`, and the
outer-shell epicentral angle `rayAngle n R` is continuous and strictly decreasing on
`(ρ(rs), ρ(R))`, tending to `0` as `p → ρ(R)⁻`. -/
structure IsOuterShellHerglotzRadial (n : ℝ → ℝ) (rs R : ℝ) : Prop where
  cont : ContinuousOn n (Icc 0 R)
  nonneg : ∀ r ∈ Icc 0 R, 0 ≤ n r
  n_rstar_pos : 0 < n rs
  exists_rho_deriv : ∃ ρ' : ℝ → ℝ,
    (∀ r ∈ Icc rs R, HasDerivWithinAt (rho n) (ρ' r) (Icc rs R) r) ∧
      ContinuousOn ρ' (Icc rs R) ∧ (∀ r ∈ Icc rs R, 0 < ρ' r)
  angle_strictAnti : StrictAntiOn (rayAngle n R) (Ioo (rho n rs) (rho n R))
  angle_cont : ContinuousOn (rayAngle n R) (Ioo (rho n rs) (rho n R))
  angle_tendsto_zero : Tendsto (rayAngle n R) (𝓝[<] (rho n R)) (𝓝 0)

/-- Denominator `D(r) = ρ'(rs) (1 - r / rs) + n(rs) (r / rs)` for the smooth `C¹` rational
extension of an outer-shell Herglotz medium across `r = rs`. -/
def outerShellExtDenom (n ρ' : ℝ → ℝ) (rs r : ℝ) : ℝ :=
  ρ' rs * (1 - r / rs) + n rs * (r / rs)

/-- Smooth `C¹`-matching Herglotz extension of `n|_{[rs, R]}` to `[0, R]`: agrees identically with
`n` on `[rs, R]`, and replaces `[0, rs)` by `n(rs)² / D(r)`, whose `ρ`-derivative matches
`ρ'(rs)` continuously at `r = rs` and stays strictly positive everywhere on `[0, R]`. -/
def outerShellExt (n ρ' : ℝ → ℝ) (rs r : ℝ) : ℝ :=
  if rs ≤ r then n r else n rs ^ 2 / outerShellExtDenom n ρ' rs r

/-- Continuous strictly positive `ρ`-derivative of `outerShellExt n ρ' rs` on `[0, R]`. -/
def outerShellExtDeriv (n ρ' : ℝ → ℝ) (rs r : ℝ) : ℝ :=
  if rs ≤ r then ρ' r else n rs ^ 2 * ρ' rs / outerShellExtDenom n ρ' rs r ^ 2

theorem outerShellExtDenom_rstar (n ρ' : ℝ → ℝ) {rs : ℝ} (hr : 0 < rs) :
    outerShellExtDenom n ρ' rs rs = n rs := by
  dsimp only [outerShellExtDenom]
  rw [div_self hr.ne', sub_self, mul_zero, zero_add, mul_one]

theorem outerShellExtDenom_pos {n ρ' : ℝ → ℝ} {rs r : ℝ} (hr : 0 < rs)
    (hn : 0 < n rs) (hρ' : 0 < ρ' rs) (hrI : r ∈ Icc 0 rs) :
    0 < outerShellExtDenom n ρ' rs r := by
  dsimp only [outerShellExtDenom]
  have hu0 : 0 ≤ r / rs := div_nonneg hrI.1 hr.le
  have hu1 : r / rs ≤ 1 := (div_le_one hr).2 hrI.2
  have h1 : 0 ≤ 1 - r / rs := sub_nonneg.2 hu1
  have hm : 0 < min (ρ' rs) (n rs) := lt_min hρ' hn
  have hge : min (ρ' rs) (n rs) * (1 - r / rs) + min (ρ' rs) (n rs) * (r / rs) ≤
      ρ' rs * (1 - r / rs) + n rs * (r / rs) :=
    add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) h1)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hu0)
  have hsum : min (ρ' rs) (n rs) * (1 - r / rs) + min (ρ' rs) (n rs) * (r / rs) =
      min (ρ' rs) (n rs) := by ring
  linarith

theorem outerShellExt_eq_of_ge (n ρ' : ℝ → ℝ) {rs r : ℝ} (h : rs ≤ r) :
    outerShellExt n ρ' rs r = n r := by
  simp [outerShellExt, h]

theorem rho_outerShellExt_eq_of_ge (n ρ' : ℝ → ℝ) {rs r : ℝ} (h : rs ≤ r) :
    rho (outerShellExt n ρ' rs) r = rho n r := by
  simp [rho, outerShellExt, h]

theorem outerShellExt_continuousOn {n ρ' : ℝ → ℝ} {rs R : ℝ}
    (hr0 : 0 < rs) (hrR : rs < R) (hn_c : ContinuousOn n (Icc 0 R))
    (hn_pos : 0 < n rs) (hρ'_pos : 0 < ρ' rs) :
    ContinuousOn (outerShellExt n ρ' rs) (Icc 0 R) := by
  have hD_c : Continuous (outerShellExtDenom n ρ' rs) := by
    unfold outerShellExtDenom; fun_prop
  have h_in_c : ContinuousOn (fun r => n rs ^ 2 / outerShellExtDenom n ρ' rs r) (Icc 0 rs) :=
    continuousOn_const.div hD_c.continuousOn fun r hr =>
      (outerShellExtDenom_pos hr0 hn_pos hρ'_pos hr).ne'
  have h_out_c : ContinuousOn n (Icc rs R) := hn_c.mono (Icc_subset_Icc_left hr0.le)
  have hmatch : n rs = n rs ^ 2 / outerShellExtDenom n ρ' rs rs := by
    rw [outerShellExtDenom_rstar n ρ' hr0]; field_simp [hn_pos.ne']
  have hpiece : ContinuousOn (outerShellExt n ρ' rs) (Icc 0 rs ∪ Icc rs R) := by
    refine ContinuousOn.union_of_isClosed (s := Icc 0 rs) (t := Icc rs R) ?_ ?_
      isClosed_Icc isClosed_Icc
    · refine h_in_c.congr fun r hr => ?_
      by_cases h : rs ≤ r
      · have heq : r = rs := le_antisymm hr.2 h
        rw [heq, outerShellExt_eq_of_ge _ _ le_rfl]; exact hmatch
      · simp [outerShellExt, h]
    · exact h_out_c.congr fun r hr => outerShellExt_eq_of_ge n ρ' hr.1
  rwa [Icc_union_Icc_eq_Icc hr0.le hrR.le] at hpiece

theorem outerShellExtDeriv_continuousOn {n ρ' : ℝ → ℝ} {rs R : ℝ}
    (hr0 : 0 < rs) (hrR : rs < R) (hρ'_c : ContinuousOn ρ' (Icc rs R))
    (hn_pos : 0 < n rs) (hρ'_pos : 0 < ρ' rs) :
    ContinuousOn (outerShellExtDeriv n ρ' rs) (Icc 0 R) := by
  have hD_c : Continuous (outerShellExtDenom n ρ' rs) := by
    unfold outerShellExtDenom; fun_prop
  have h_in_c : ContinuousOn
      (fun r => n rs ^ 2 * ρ' rs / outerShellExtDenom n ρ' rs r ^ 2) (Icc 0 rs) :=
    continuousOn_const.div (hD_c.continuousOn.pow 2) fun r hr =>
      pow_ne_zero 2 (outerShellExtDenom_pos hr0 hn_pos hρ'_pos hr).ne'
  have hmatch : ρ' rs = n rs ^ 2 * ρ' rs / outerShellExtDenom n ρ' rs rs ^ 2 := by
    rw [outerShellExtDenom_rstar n ρ' hr0]; field_simp [hn_pos.ne']
  have hpiece : ContinuousOn (outerShellExtDeriv n ρ' rs) (Icc 0 rs ∪ Icc rs R) := by
    refine ContinuousOn.union_of_isClosed (s := Icc 0 rs) (t := Icc rs R) ?_ ?_
      isClosed_Icc isClosed_Icc
    · refine h_in_c.congr fun r hr => ?_
      by_cases h : rs ≤ r
      · have heq : r = rs := le_antisymm hr.2 h
        rw [heq]; simp only [outerShellExtDeriv, le_rfl, ite_true]; exact hmatch
      · simp [outerShellExtDeriv, h]
    · exact hρ'_c.congr fun r hr => by simp [outerShellExtDeriv, hr.1]
  rwa [Icc_union_Icc_eq_Icc hr0.le hrR.le] at hpiece

theorem outerShellExtDeriv_pos {n ρ' : ℝ → ℝ} {rs R : ℝ}
    (hr0 : 0 < rs) (hn_pos : 0 < n rs) (hρ'_pos : ∀ r ∈ Icc rs R, 0 < ρ' r)
    (hrR : rs < R) :
    ∀ r ∈ Icc 0 R, 0 < outerShellExtDeriv n ρ' rs r := by
  intro r hr
  have hρ'r : 0 < ρ' rs := hρ'_pos rs ⟨le_rfl, hrR.le⟩
  by_cases h : rs ≤ r
  · simp only [outerShellExtDeriv, ite_eq_left h]; exact hρ'_pos r ⟨h, hr.2⟩
  · simp only [outerShellExtDeriv, ite_eq_right h]
    have hD := outerShellExtDenom_pos hr0 hn_pos hρ'r ⟨hr.1, (not_le.1 h).le⟩
    positivity

theorem outerShellExt_hasDerivWithinAt {n ρ' : ℝ → ℝ} {rs R : ℝ}
    (hr0 : 0 < rs) (hrR : rs < R) (hn_pos : 0 < n rs)
    (hρd : ∀ r ∈ Icc rs R, HasDerivWithinAt (rho n) (ρ' r) (Icc rs R) r)
    (hρ'_pos : ∀ r ∈ Icc rs R, 0 < ρ' r) :
    ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho (outerShellExt n ρ' rs))
      (outerShellExtDeriv n ρ' rs r) (Icc 0 R) r := by
  have hρ'r : 0 < ρ' rs := hρ'_pos rs ⟨le_rfl, hrR.le⟩
  have h_in_deriv : ∀ r ∈ Icc 0 rs,
      HasDerivAt (fun s => s * (n rs ^ 2 / outerShellExtDenom n ρ' rs s))
        (n rs ^ 2 * ρ' rs / outerShellExtDenom n ρ' rs r ^ 2) r := by
    intro r hr
    have hD_pos : 0 < outerShellExtDenom n ρ' rs r :=
      outerShellExtDenom_pos hr0 hn_pos hρ'r hr
    have hD_d : HasDerivAt (outerShellExtDenom n ρ' rs) ((n rs - ρ' rs) / rs) r := by
      have h1 : HasDerivAt (fun s : ℝ => s / rs) (1 / rs) r :=
        (hasDerivAt_id' r).div_const rs
      have h2 : HasDerivAt (fun s : ℝ => 1 - s / rs) (-(1 / rs)) r := by
        simpa using h1.const_sub (1 : ℝ)
      have h3 := (h2.const_mul (ρ' rs)).add (h1.const_mul (n rs))
      refine h3.congr_deriv ?_
      field_simp [hr0.ne']; ring
    have hnum : HasDerivAt (fun s : ℝ => s * n rs ^ 2) (n rs ^ 2) r := by
      simpa using (hasDerivAt_id' r).mul_const (n rs ^ 2)
    have hq := hnum.div hD_d hD_pos.ne'
    have hfun : (fun s : ℝ => s * (n rs ^ 2 / outerShellExtDenom n ρ' rs s)) =
        fun s => s * n rs ^ 2 / outerShellExtDenom n ρ' rs s := by
      funext s; ring
    rw [hfun]
    refine hq.congr_deriv ?_
    dsimp only [outerShellExtDenom]
    field_simp [hr0.ne', hD_pos.ne']; ring
  intro r hr
  have hmatch_fn : ∀ s ∈ Icc 0 rs,
      rho (outerShellExt n ρ' rs) s = s * (n rs ^ 2 / outerShellExtDenom n ρ' rs s) := by
    intro s hs
    by_cases h : rs ≤ s
    · have heq : s = rs := le_antisymm hs.2 h
      subst heq
      rw [rho_outerShellExt_eq_of_ge _ _ le_rfl, rho, outerShellExtDenom_rstar n ρ' hr0]
      field_simp [hn_pos.ne']
    · simp [rho, outerShellExt, h]
  have hmatch_out : ∀ s ∈ Icc rs R, rho (outerShellExt n ρ' rs) s = rho n s :=
    fun s hs => rho_outerShellExt_eq_of_ge n ρ' hs.1
  rcases lt_trichotomy r rs with hlt | heq | hgt
  · have hd := (h_in_deriv r ⟨hr.1, hlt.le⟩).hasDerivWithinAt (s := Icc 0 R)
    have heq_f : rho (outerShellExt n ρ' rs) =ᶠ[𝓝[Icc 0 R] r]
        fun s => s * (n rs ^ 2 / outerShellExtDenom n ρ' rs s) := by
      have hmem : Iio rs ∈ 𝓝[Icc 0 R] r := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)
      filter_upwards [hmem, self_mem_nhdsWithin] with s hs_lt hs_I
      exact hmatch_fn s ⟨hs_I.1, hs_lt.le⟩
    have hval : outerShellExtDeriv n ρ' rs r =
        n rs ^ 2 * ρ' rs / outerShellExtDenom n ρ' rs r ^ 2 := by
      simp [outerShellExtDeriv, not_le.2 hlt]
    rw [hval]
    exact hd.congr_of_eventuallyEq heq_f (hmatch_fn r ⟨hr.1, hlt.le⟩)
  · rw [heq]
    have hleft : HasDerivWithinAt (rho (outerShellExt n ρ' rs)) (ρ' rs) (Icc 0 rs) rs := by
      have hd := (h_in_deriv rs ⟨hr0.le, le_rfl⟩).hasDerivWithinAt (s := Icc 0 rs)
      have hdv : n rs ^ 2 * ρ' rs / outerShellExtDenom n ρ' rs rs ^ 2 = ρ' rs := by
        rw [outerShellExtDenom_rstar n ρ' hr0]; field_simp [hn_pos.ne']
      rw [hdv] at hd
      exact hd.congr hmatch_fn (hmatch_fn rs ⟨hr0.le, le_rfl⟩)
    have hright : HasDerivWithinAt (rho (outerShellExt n ρ' rs)) (ρ' rs) (Icc rs R) rs :=
      (hρd rs ⟨le_rfl, hrR.le⟩).congr hmatch_out (hmatch_out rs ⟨le_rfl, hrR.le⟩)
    have hu := hleft.union hright
    rw [Icc_union_Icc_eq_Icc hr0.le hrR.le] at hu
    simpa [outerShellExtDeriv] using hu
  · have hmem : Ioi rs ∈ 𝓝[Icc 0 R] r := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgt)
    have hd_sub : HasDerivWithinAt (rho (outerShellExt n ρ' rs)) (ρ' r) (Icc rs R) r :=
      (hρd r ⟨hgt.le, hr.2⟩).congr hmatch_out (hmatch_out r ⟨hgt.le, hr.2⟩)
    have hd_full : HasDerivWithinAt (rho (outerShellExt n ρ' rs)) (ρ' r) (Icc 0 R) r := by
      refine hd_sub.mono_of_mem_nhdsWithin ?_
      filter_upwards [hmem, self_mem_nhdsWithin] with s hs_gt hs_I
      exact ⟨hs_gt.le, hs_I.2⟩
    simpa [outerShellExtDeriv, hgt.le] using hd_full

theorem outerShellExt_strictMono {n ρ' : ℝ → ℝ} {rs R : ℝ}
    (hr0 : 0 < rs) (hrR : rs < R) (hn_pos : 0 < n rs)
    (hρd : ∀ r ∈ Icc rs R, HasDerivWithinAt (rho n) (ρ' r) (Icc rs R) r)
    (hρ'_c : ContinuousOn ρ' (Icc rs R)) (hρ'_pos : ∀ r ∈ Icc rs R, 0 < ρ' r) :
    StrictMonoOn (rho (outerShellExt n ρ' rs)) (Icc 0 R) :=
  (rho_strictMono_and_linear_lower (hr0.trans hrR)
    (outerShellExt_hasDerivWithinAt hr0 hrR hn_pos hρd hρ'_pos)
    (outerShellExtDeriv_continuousOn hr0 hrR hρ'_c hn_pos (hρ'_pos rs ⟨le_rfl, hrR.le⟩))
    (outerShellExtDeriv_pos hr0 hn_pos hρ'_pos hrR)).1

theorem IsOuterShellHerglotzRadial.strictMono_shell {n : ℝ → ℝ} {rs R : ℝ}
    (hr0 : 0 < rs) (hrR : rs < R) (h : IsOuterShellHerglotzRadial n rs R) :
    StrictMonoOn (rho n) (Icc rs R) := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos⟩ := h.exists_rho_deriv
  have hm := outerShellExt_strictMono hr0 hrR h.n_rstar_pos hρd hρ'c hρ'pos
  intro r₁ hr₁ r₂ hr₂ hlt
  have h1 := hm ⟨hr0.le.trans hr₁.1, hr₁.2⟩ ⟨hr0.le.trans hr₂.1, hr₂.2⟩ hlt
  rwa [rho_outerShellExt_eq_of_ge n ρ' hr₁.1, rho_outerShellExt_eq_of_ge n ρ' hr₂.1] at h1

theorem IsOuterShellHerglotzRadial.rho_rstar_pos {n : ℝ → ℝ} {rs R : ℝ}
    (hr0 : 0 < rs) (h : IsOuterShellHerglotzRadial n rs R) : 0 < rho n rs :=
  mul_pos hr0 h.n_rstar_pos

theorem IsOuterShellHerglotzRadial.rho_rstar_lt_rho_R {n : ℝ → ℝ} {rs R : ℝ}
    (hr0 : 0 < rs) (hrR : rs < R) (h : IsOuterShellHerglotzRadial n rs R) :
    rho n rs < rho n R :=
  h.strictMono_shell hr0 hrR ⟨le_rfl, hrR.le⟩ ⟨hrR.le, le_rfl⟩ hrR

/-- **Outer-shell turning radius coincidence (zero interior hypotheses):** For ANY `p ∈ (ρ(rs),
ρ(R))`, there is a unique `r_p ∈ (rs, R)` with `ρ(r_p) = p`, and BOTH `turn n R p = r_p` and
`turn (outerShellExt n ρ' rs) R p = r_p` hold regardless of what `n` does inside `[0, rs)`. -/
theorem outerShell_turn_eq {n ρ' : ℝ → ℝ} {rs R p : ℝ}
    (hr0 : 0 < rs) (hrR : rs < R) (h : IsOuterShellHerglotzRadial n rs R)
    (hρd : ∀ r ∈ Icc rs R, HasDerivWithinAt (rho n) (ρ' r) (Icc rs R) r)
    (hρ'c : ContinuousOn ρ' (Icc rs R)) (hρ'pos : ∀ r ∈ Icc rs R, 0 < ρ' r)
    (hp : p ∈ Ioo (rho n rs) (rho n R)) :
    turn n R p ∈ Ioo rs R ∧ rho n (turn n R p) = p ∧
      turn (outerShellExt n ρ' rs) R p = turn n R p := by
  have hm_sh := h.strictMono_shell hr0 hrR
  have hρc_sh : ContinuousOn (rho n) (Icc rs R) :=
    continuousOn_id.mul (h.cont.mono (Icc_subset_Icc_left hr0.le))
  obtain ⟨r_p, hrpI, hρrp⟩ : ∃ r_p ∈ Icc rs R, rho n r_p = p :=
    intermediate_value_Icc hrR.le hρc_sh ⟨hp.1.le, hp.2.le⟩
  have hrp_gt : rs < r_p := by
    rcases eq_or_lt_of_le hrpI.1 with rfl | hlt
    · linarith [hp.1]
    · exact hlt
  have hrp_lt : r_p < R := by
    rcases eq_or_lt_of_le hrpI.2 with rfl | hlt
    · linarith [hp.2]
    · exact hlt
  have hturn_n : turn n R p = r_p := by
    unfold turn
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨r_p, ⟨hr0.le.trans hrpI.1, hrpI.2⟩, hρrp.le⟩ ?_
      intro r hr
      by_contra hgt
      push Not at hgt
      have hr_sh : r ∈ Icc rs R := ⟨hrpI.1.trans hgt.le, hr.1.2⟩
      have := hm_sh hrpI hr_sh hgt
      linarith [hr.2]
    · exact le_csSup ⟨R, fun r hr => hr.1.2⟩ ⟨⟨hr0.le.trans hrpI.1, hrpI.2⟩, hρrp.le⟩
  have hm_ext := outerShellExt_strictMono hr0 hrR h.n_rstar_pos hρd hρ'c hρ'pos
  have hturn_ext : turn (outerShellExt n ρ' rs) R p = r_p := by
    rw [← hρrp, ← rho_outerShellExt_eq_of_ge n ρ' hrpI.1]
    exact turn_rho_eq hm_ext ⟨hr0.le.trans hrpI.1, hrpI.2⟩
  rw [hturn_n]
  exact ⟨⟨hrp_gt, hrp_lt⟩, hρrp, hturn_ext⟩

/-- For every `p ∈ (ρ(rs), ρ(R))`, `rayAngle`, `rayTime`, `delayTime`, and `timeL` of `n` match
those of the `C¹` extension `outerShellExt n ρ' rs` identically. -/
theorem outerShellExt_rayData_eq {n ρ' : ℝ → ℝ} {rs R p : ℝ}
    (hr0 : 0 < rs) (hrR : rs < R) (h : IsOuterShellHerglotzRadial n rs R)
    (hρd : ∀ r ∈ Icc rs R, HasDerivWithinAt (rho n) (ρ' r) (Icc rs R) r)
    (hρ'c : ContinuousOn ρ' (Icc rs R)) (hρ'pos : ∀ r ∈ Icc rs R, 0 < ρ' r)
    (hp : p ∈ Ioo (rho n rs) (rho n R)) :
    let nExt := outerShellExt n ρ' rs
    rayAngle nExt R p = rayAngle n R p ∧
      rayTime nExt R p = rayTime n R p ∧
      delayTime nExt R p = delayTime n R p ∧
      timeL nExt R p = timeL n R p := by
  set nExt := outerShellExt n ρ' rs
  obtain ⟨hrp, -, hturn⟩ := outerShell_turn_eq hr0 hrR h hρd hρ'c hρ'pos hp
  have hρ_on : ∀ r ∈ Ioo (turn n R p) R, rho nExt r = rho n r := fun r hr =>
    rho_outerShellExt_eq_of_ge n ρ' (hrp.1.trans hr.1).le
  have hρE_on : ∀ r ∈ Ioo (turn n R p) R, rhoE nExt R r = rhoE n R r := fun r hr => by
    have hrI : r ∈ Icc 0 R := ⟨(hr0.trans (hrp.1.trans hr.1)).le, hr.2.le⟩
    rw [rhoE_eq hrI, rhoE_eq hrI, hρ_on r hr]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rayAngle
    rw [hturn]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun r hr => by rw [hρ_on r hr]
  · unfold rayTime
    rw [hturn]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun r hr => by rw [hρ_on r hr]
  · unfold delayTime
    rw [hturn]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun r hr => by rw [hρ_on r hr]
  · unfold timeL
    rw [hturn]
    exact setLIntegral_congr_fun measurableSet_Ioo fun r hr => by rw [hρE_on r hr]

/-! ## Section 2: Local Outer-Shell Herglotz–Wiechert, Benndorf & Legendre Bounds -/

/-- **Local outer-shell Herglotz–Wiechert inversion (zero interior hypotheses):** For any
outer-shell Herglotz radial medium `n` on `[rs, R]` (with completely arbitrary core `[0, rs)`),
the Abel–Herglotz–Wiechert formula recovers every radius `r₀ ∈ (rs, R)` directly from the
outer-shell angle data `rayAngle n R` on `(ρ(r₀), ρ(R))`. -/
theorem herglotz_wiechert_inversion_outerShell {n : ℝ → ℝ} {rs R r₀ : ℝ}
    (hr0 : 0 < rs) (hrR : rs < R) (h : IsOuterShellHerglotzRadial n rs R)
    (hr₀ : r₀ ∈ Ioo rs R) :
    Real.log (R / r₀) =
      π⁻¹ * ∫ p in Ioo (rho n r₀) (rho n R), rayAngle n R p / √(p ^ 2 - rho n r₀ ^ 2) := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos⟩ := h.exists_rho_deriv
  set nExt := outerShellExt n ρ' rs
  have hnExt_c := outerShellExt_continuousOn hr0 hrR h.cont h.n_rstar_pos
    (hρ'pos rs ⟨le_rfl, hrR.le⟩)
  have hmExt := outerShellExt_strictMono hr0 hrR h.n_rstar_pos hρd hρ'c hρ'pos
  have hinv := herglotz_wiechert_inversion hnExt_c hmExt ⟨hr0.trans hr₀.1, hr₀.2⟩
  rw [rho_outerShellExt_eq_of_ge n ρ' hr₀.1.le, rho_outerShellExt_eq_of_ge n ρ' hrR.le] at hinv
  rw [hinv]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
  have hρ_gt : rho n rs < rho n r₀ :=
    h.strictMono_shell hr0 hrR ⟨le_rfl, hrR.le⟩ ⟨hr₀.1.le, hr₀.2.le⟩ hr₀.1
  have hdata := (outerShellExt_rayData_eq hr0 hrR h hρd hρ'c hρ'pos ⟨hρ_gt.trans hp.1, hp.2⟩).1
  rw [hdata]

/-- **Outer-shell ray-angle uniqueness:** If two outer-shell Herglotz media `n₁, n₂` on `[rs, R]`
share `ρ₁(R) = ρ₂(R)` and `rayAngle n₁ R p = rayAngle n₂ R p` for all `p ∈ (p_lo, ρ₁(R))` where
`max (ρ₁(rs)) (ρ₂(rs)) ≤ p_lo < ρ₁(R)`, then `n₁ = n₂` on `[r_c, R]` where
`r_c = max (turn n₁ R p_lo) (turn n₂ R p_lo)` (and in particular on all of `[rs, R]` when
`p_lo = max (ρ₁(rs)) (ρ₂(rs))`!). -/
theorem rayAngle_determines_outerShell_index {n₁ n₂ : ℝ → ℝ} {rs R p_lo : ℝ}
    (hr0 : 0 < rs) (hrR : rs < R)
    (h₁ : IsOuterShellHerglotzRadial n₁ rs R) (h₂ : IsOuterShellHerglotzRadial n₂ rs R)
    (hRR : rho n₁ R = rho n₂ R)
    (hplo₁ : rho n₁ rs ≤ p_lo) (hplo₂ : rho n₂ rs ≤ p_lo) (hploR : p_lo < rho n₁ R)
    (hdata : ∀ p ∈ Ioo p_lo (rho n₁ R), rayAngle n₁ R p = rayAngle n₂ R p) :
    ∀ r ∈ Icc rs R, p_lo < rho n₁ r → n₁ r = n₂ r := by
  intro r hr hpr
  rcases eq_or_lt_of_le hr.2 with rfl | hrlt
  · exact mul_left_cancel₀ (hr0.trans hrR).ne' hRR
  have hr_gt : rs < r := by
    rcases eq_or_lt_of_le hr.1 with rfl | hlt
    · linarith
    · exact hlt
  have hsP : rho n₁ r < rho n₁ R :=
    h₁.strictMono_shell hr0 hrR hr ⟨hrR.le, le_rfl⟩ hrlt
  have hρ₂c : ContinuousOn (rho n₂) (Icc rs R) :=
    continuousOn_id.mul (h₂.cont.mono (Icc_subset_Icc_left hr0.le))
  obtain ⟨r₂, hr₂I, hr₂⟩ : ∃ r₂ ∈ Icc rs R, rho n₂ r₂ = rho n₁ r :=
    intermediate_value_Icc hrR.le hρ₂c ⟨hplo₂.trans hpr.le, hRR ▸ hsP.le⟩
  have hr₂_gt : rs < r₂ := by
    rcases eq_or_lt_of_le hr₂I.1 with rfl | hlt
    · linarith
    · exact hlt
  have hr₂_lt : r₂ < R := by
    rcases eq_or_lt_of_le hr₂I.2 with rfl | hlt
    · linarith [hRR]
    · exact hlt
  have e₁ := herglotz_wiechert_inversion_outerShell hr0 hrR h₁ ⟨hr_gt, hrlt⟩
  have e₂ := herglotz_wiechert_inversion_outerShell hr0 hrR h₂ ⟨hr₂_gt, hr₂_lt⟩
  rw [hr₂, ← hRR] at e₂
  have hint : ∫ p in Ioo (rho n₁ r) (rho n₁ R), rayAngle n₁ R p / √(p ^ 2 - rho n₁ r ^ 2) =
      ∫ p in Ioo (rho n₁ r) (rho n₁ R), rayAngle n₂ R p / √(p ^ 2 - rho n₁ r ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioo fun p hp => by rw [hdata p ⟨hpr.trans hp.1, hp.2⟩]
  have hlog : Real.log (R / r) = Real.log (R / r₂) := by rw [e₁, e₂, hint]
  have hdiv : R / r = R / r₂ :=
    Real.log_injOn_pos (div_pos (hr0.trans hrR) (hr0.trans hr_gt))
      (div_pos (hr0.trans hrR) (hr0.trans hr₂_gt)) hlog
  have hrr : r = r₂ := by
    rw [div_eq_div_iff (hr0.trans hr_gt).ne' (hr0.trans hr₂_gt).ne'] at hdiv
    exact (mul_left_cancel₀ (hr0.trans hrR).ne' hdiv).symm
  rw [← hrr] at hr₂
  exact (mul_left_cancel₀ (hr0.trans hr_gt).ne' hr₂).symm

/-- Outer-shell integrability, finiteness of `timeL`, and positivity of `rayAngle` for every
`p ∈ (ρ(rs), ρ(R))`. -/
theorem outerShell_rayData_props {n : ℝ → ℝ} {rs R p : ℝ}
    (hr0 : 0 < rs) (hrR : rs < R) (h : IsOuterShellHerglotzRadial n rs R)
    (hp : p ∈ Ioo (rho n rs) (rho n R)) :
    timeL n R p ≠ ⊤ ∧ 0 < rayAngle n R p := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos⟩ := h.exists_rho_deriv
  set nExt := outerShellExt n ρ' rs
  have hnExt_c := outerShellExt_continuousOn hr0 hrR h.cont h.n_rstar_pos
    (hρ'pos rs ⟨le_rfl, hrR.le⟩)
  have hρExt_d := outerShellExt_hasDerivWithinAt hr0 hrR h.n_rstar_pos hρd hρ'pos
  have hρExt'c := outerShellExtDeriv_continuousOn hr0 hrR hρ'c h.n_rstar_pos
    (hρ'pos rs ⟨le_rfl, hrR.le⟩)
  have hρExt'p := outerShellExtDeriv_pos hr0 h.n_rstar_pos hρ'pos hrR
  have hp' : p ∈ Ioo 0 (rho nExt R) := by
    rw [rho_outerShellExt_eq_of_ge n ρ' hrR.le]
    exact ⟨(h.rho_rstar_pos hr0).trans hp.1, hp.2⟩
  obtain ⟨-, -, -, -, hfin, hApos⟩ :=
    smooth_herglotz_integrability (hr0.trans hrR) hnExt_c hρExt_d hρExt'c hρExt'p hp'
  obtain ⟨hA_eq, -, -, hL_eq⟩ := outerShellExt_rayData_eq hr0 hrR h hρd hρ'c hρ'pos hp
  exact ⟨hL_eq ▸ hfin, hA_eq ▸ hApos⟩

/-- **Local outer-shell Benndorf's law (difference form):** For `ρ(rs) < p₂ < p₁ < ρ(R)`,
`p₂ (ΔΘ(p₂) - ΔΘ(p₁)) ≤ T(p₂) - T(p₁) ≤ p₁ (ΔΘ(p₂) - ΔΘ(p₁))`, requiring `rayAngle` antitone ONLY
on `(ρ(rs), ρ(R))`! -/
theorem benndorf_law_outerShell {n : ℝ → ℝ} {rs R p₁ p₂ : ℝ}
    (hr0 : 0 < rs) (hrR : rs < R) (h : IsOuterShellHerglotzRadial n rs R)
    (hp₂ : rho n rs < p₂) (h21 : p₂ < p₁) (hp₁ : p₁ < rho n R) :
    p₂ * (rayAngle n R p₂ - rayAngle n R p₁) ≤ rayTime n R p₂ - rayTime n R p₁ ∧
      rayTime n R p₂ - rayTime n R p₁ ≤ p₁ * (rayAngle n R p₂ - rayAngle n R p₁) := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos⟩ := h.exists_rho_deriv
  set nExt := outerShellExt n ρ' rs
  have hR : 0 < R := hr0.trans hrR
  have hnExt_c := outerShellExt_continuousOn hr0 hrR h.cont h.n_rstar_pos
    (hρ'pos rs ⟨le_rfl, hrR.le⟩)
  have hmExt := outerShellExt_strictMono hr0 hrR h.n_rstar_pos hρd hρ'c hρ'pos
  have hP_eq : rho nExt R = rho n R := rho_outerShellExt_eq_of_ge n ρ' hrR.le
  have hp₂0 : 0 < p₂ := (h.rho_rstar_pos hr0).trans hp₂
  have hp₁0 : 0 < p₁ := hp₂0.trans h21
  have hp₂I : p₂ ∈ Ioo (rho n rs) (rho n R) := ⟨hp₂, h21.trans hp₁⟩
  have hp₁I : p₁ ∈ Ioo (rho n rs) (rho n R) := ⟨hp₂.trans h21, hp₁⟩
  obtain ⟨hA₂, hT₂, hD₂, hL₂⟩ := outerShellExt_rayData_eq hr0 hrR h hρd hρ'c hρ'pos hp₂I
  obtain ⟨hA₁, hT₁, hD₁, hL₁⟩ := outerShellExt_rayData_eq hr0 hrR h hρd hρ'c hρ'pos hp₁I
  obtain ⟨hf₂, -⟩ := outerShell_rayData_props hr0 hrR h hp₂I
  obtain ⟨hf₁, -⟩ := outerShell_rayData_props hr0 hrR h hp₁I
  obtain ⟨hi₂, e₂⟩ := delayTime_eq_integral_rayAngle hR hnExt_c hmExt
    ⟨hp₂0, hP_eq.symm ▸ (h21.trans hp₁)⟩
  obtain ⟨-, e₁⟩ := delayTime_eq_integral_rayAngle hR hnExt_c hmExt ⟨hp₁0, hP_eq.symm ▸ hp₁⟩
  rw [hP_eq] at hi₂ e₂ e₁
  have hii : IntervalIntegrable (rayAngle nExt R) volume p₂ (rho n R) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (h21.trans hp₁).le).2 hi₂
  have hi21 : IntervalIntegrable (rayAngle nExt R) volume p₂ p₁ :=
    hii.mono_set (by
      rw [uIcc_of_le h21.le, uIcc_of_le (h21.trans hp₁).le]; exact Icc_subset_Icc_right hp₁.le)
  have hi1P : IntervalIntegrable (rayAngle nExt R) volume p₁ (rho n R) :=
    hii.mono_set (by
      rw [uIcc_of_le hp₁.le, uIcc_of_le (h21.trans hp₁).le]; exact Icc_subset_Icc_left h21.le)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (h21.trans hp₁).le,
    ← intervalIntegral.integral_add_adjacent_intervals hi21 hi1P] at e₂
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp₁.le] at e₁
  have hcongr21 : ∀ x ∈ Icc p₂ p₁, rayAngle nExt R x = rayAngle n R x := fun x hx =>
    (outerShellExt_rayData_eq hr0 hrR h hρd hρ'c hρ'pos
      ⟨hp₂.trans_le hx.1, hx.2.trans_lt hp₁⟩).1
  have hlo : (p₁ - p₂) * rayAngle n R p₁ ≤ ∫ q in p₂..p₁, rayAngle nExt R q := by
    have := intervalIntegral.integral_mono_on h21.le intervalIntegrable_const hi21
      (fun x hx => by
        rw [hcongr21 x hx]
        exact h.angle_strictAnti.antitoneOn ⟨hp₂.trans_le hx.1, hx.2.trans_lt hp₁⟩ hp₁I hx.2)
    simpa [intervalIntegral.integral_const] using this
  have hhi : ∫ q in p₂..p₁, rayAngle nExt R q ≤ (p₁ - p₂) * rayAngle n R p₂ := by
    have := intervalIntegral.integral_mono_on h21.le hi21 intervalIntegrable_const
      (fun x hx => by
        rw [hcongr21 x hx]
        exact h.angle_strictAnti.antitoneOn hp₂I ⟨hp₂.trans_le hx.1, hx.2.trans_lt hp₁⟩ hx.1)
    simpa [intervalIntegral.integral_const] using this
  have t₁ := rayTime_eq_delay_add hR.le hnExt_c hmExt hp₁0 (hL₁.symm ▸ hf₁)
  have t₂ := rayTime_eq_delay_add hR.le hnExt_c hmExt hp₂0 (hL₂.symm ▸ hf₂)
  rw [hA₁, hT₁, hD₁] at t₁
  rw [hA₂, hT₂, hD₂] at t₂
  rw [hD₂] at e₂; rw [hD₁] at e₁
  constructor <;> nlinarith

/-- **Local outer-shell Legendre minimization:** For every `p₀ ∈ (ρ(rs), ρ(R))` and every
`q ∈ [ρ(rs), ρ(R)]`, `rayTime n R p₀ ≤ delayTime nExt R q + q * rayAngle n R p₀` (using ONLY
antitonicity of `rayAngle n R` on `(ρ(rs), ρ(R))`). -/
theorem delayTime_add_mul_ge_rayTime_outerShell {n ρ' : ℝ → ℝ} {rs R p₀ q : ℝ}
    (hr0 : 0 < rs) (hrR : rs < R) (h : IsOuterShellHerglotzRadial n rs R)
    (hρd : ∀ r ∈ Icc rs R, HasDerivWithinAt (rho n) (ρ' r) (Icc rs R) r)
    (hρ'c : ContinuousOn ρ' (Icc rs R)) (hρ'pos : ∀ r ∈ Icc rs R, 0 < ρ' r)
    (hp₀ : p₀ ∈ Ioo (rho n rs) (rho n R)) (hq : q ∈ Icc (rho n rs) (rho n R)) :
    rayTime n R p₀ ≤ delayTime (outerShellExt n ρ' rs) R q + q * rayAngle n R p₀ := by
  set nExt := outerShellExt n ρ' rs
  have hR : 0 < R := hr0.trans hrR
  have hnExt_c := outerShellExt_continuousOn hr0 hrR h.cont h.n_rstar_pos
    (hρ'pos rs ⟨le_rfl, hrR.le⟩)
  have hmExt := outerShellExt_strictMono hr0 hrR h.n_rstar_pos hρd hρ'c hρ'pos
  have hP_eq : rho nExt R = rho n R := rho_outerShellExt_eq_of_ge n ρ' hrR.le
  have hp₀0 : 0 < p₀ := (h.rho_rstar_pos hr0).trans hp₀.1
  have hq0 : 0 < q := (h.rho_rstar_pos hr0).trans_le hq.1
  obtain ⟨hA₀, hT₀, hD₀, hL₀⟩ := outerShellExt_rayData_eq hr0 hrR h hρd hρ'c hρ'pos hp₀
  obtain ⟨hf₀, -⟩ := outerShell_rayData_props hr0 hrR h hp₀
  have hT_eq := rayTime_eq_delay_add hR.le hnExt_c hmExt hp₀0 (hL₀.symm ▸ hf₀)
  rw [hA₀, hT₀, hD₀] at hT_eq
  rcases eq_or_lt_of_le hq.2 with rfl | hq_lt
  · -- Endpoint `q = rho n R`: `delayTime nExt R (rho n R) = 0`, prove `T(p₀) ≤ ρ(R) * ΔΘ(p₀)`
    obtain ⟨hip, eqp⟩ := delayTime_eq_integral_rayAngle hR hnExt_c hmExt ⟨hp₀0, hP_eq.symm ▸ hp₀.2⟩
    rw [hP_eq, hD₀] at eqp; rw [hP_eq] at hip
    have hii : IntervalIntegrable (rayAngle nExt R) volume p₀ (rho n R) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hp₀.2.le).2 hip
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp₀.2.le] at eqp
    have hhi : ∫ s in p₀..(rho n R), rayAngle nExt R s ≤ (rho n R - p₀) * rayAngle n R p₀ := by
      have hae : ∀ s ∈ Ioo p₀ (rho n R), rayAngle nExt R s ≤ rayAngle n R p₀ := fun s hs => by
        rw [(outerShellExt_rayData_eq hr0 hrR h hρd hρ'c hρ'pos
          ⟨hp₀.1.trans hs.1, hs.2⟩).1]
        exact h.angle_strictAnti.antitoneOn hp₀ ⟨hp₀.1.trans hs.1, hs.2⟩ hs.1.le
      rw [intervalIntegral.integral_of_le hp₀.2.le, integral_Ioc_eq_integral_Ioo]
      have hconst_int : IntegrableOn (fun _ : ℝ => rayAngle n R p₀) (Ioo p₀ (rho n R)) :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      have hle := setIntegral_mono_on hip hconst_int measurableSet_Ioo hae
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.2 hp₀.2.le)] at hle
      exact hle
    have hD_nn : 0 ≤ delayTime nExt R (rho n R) := delayTime_nonneg hR.le hq0.le
    linarith
  · rcases lt_trichotomy q p₀ with hlt | rfl | hgt
    · -- Case `rho n rs ≤ q < p₀`: works even at `q = rho n rs`!
      obtain ⟨hiq, eqq⟩ := delayTime_eq_integral_rayAngle hR hnExt_c hmExt ⟨hq0, hP_eq.symm ▸ hq_lt⟩
      obtain ⟨-, eqp⟩ := delayTime_eq_integral_rayAngle hR hnExt_c hmExt ⟨hp₀0, hP_eq.symm ▸ hp₀.2⟩
      rw [hP_eq] at hiq eqq eqp
      have hii : IntervalIntegrable (rayAngle nExt R) volume q (rho n R) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hq_lt.le).2 hiq
      have hi1 := hii.mono_set (by
        rw [uIcc_of_le hlt.le, uIcc_of_le hq_lt.le]; exact Icc_subset_Icc_right hp₀.2.le)
      have hi2 := hii.mono_set (by
        rw [uIcc_of_le hp₀.2.le, uIcc_of_le hq_lt.le]; exact Icc_subset_Icc_left hlt.le)
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hq_lt.le,
        ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2] at eqq
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp₀.2.le] at eqp
      have hlo : (p₀ - q) * rayAngle n R p₀ ≤ ∫ s in q..p₀, rayAngle nExt R s := by
        rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo]
        have hi1_oo : IntegrableOn (rayAngle nExt R) (Ioo q p₀) :=
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).1 hi1)
        have hconst_int : IntegrableOn (fun _ : ℝ => rayAngle n R p₀) (Ioo q p₀) :=
          integrableOn_const (hs := measure_Ioo_lt_top.ne)
        have hle := setIntegral_mono_on hconst_int hi1_oo measurableSet_Ioo fun s hs => by
          rw [(outerShellExt_rayData_eq hr0 hrR h hρd hρ'c hρ'pos
            ⟨hq.1.trans_lt hs.1, hs.2.trans hp₀.2⟩).1]
          exact h.angle_strictAnti.antitoneOn ⟨hq.1.trans_lt hs.1, hs.2.trans hp₀.2⟩ hp₀ hs.2.le
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.2 hlt.le)] at hle
        exact hle
      rw [hD₀] at eqp
      linarith
    · rw [hD₀]; linarith
    · -- Case `p₀ < q < rho n R`
      obtain ⟨hip, eqp⟩ := delayTime_eq_integral_rayAngle hR hnExt_c hmExt
        ⟨hp₀0, hP_eq.symm ▸ hp₀.2⟩
      obtain ⟨-, eqq⟩ := delayTime_eq_integral_rayAngle hR hnExt_c hmExt ⟨hq0, hP_eq.symm ▸ hq_lt⟩
      rw [hP_eq] at hip eqp eqq
      have hii : IntervalIntegrable (rayAngle nExt R) volume p₀ (rho n R) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hp₀.2.le).2 hip
      have hi1 := hii.mono_set (by
        rw [uIcc_of_le hgt.le, uIcc_of_le hp₀.2.le]; exact Icc_subset_Icc_right hq_lt.le)
      have hi2 := hii.mono_set (by
        rw [uIcc_of_le hq_lt.le, uIcc_of_le hp₀.2.le]; exact Icc_subset_Icc_left hgt.le)
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp₀.2.le,
        ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2] at eqp
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hq_lt.le] at eqq
      have hhi : ∫ s in p₀..q, rayAngle nExt R s ≤ (q - p₀) * rayAngle n R p₀ := by
        have := intervalIntegral.integral_mono_on hgt.le hi1 intervalIntegrable_const
          fun s hs => by
            rw [(outerShellExt_rayData_eq hr0 hrR h hρd hρ'c hρ'pos
              ⟨hp₀.1.trans_le hs.1, hs.2.trans_lt hq_lt⟩).1]
            exact h.angle_strictAnti.antitoneOn hp₀ ⟨hp₀.1.trans_le hs.1, hs.2.trans_lt hq_lt⟩ hs.1
        simpa [intervalIntegral.integral_const] using this
      rw [hD₀] at eqp
      linarith

/-- As `p → ρ(R)⁻`, the outer-shell ray travel time `rayTime n R p → 0`. -/
theorem rayTime_tendsto_zero_outerShell {n : ℝ → ℝ} {rs R : ℝ}
    (hr0 : 0 < rs) (hrR : rs < R) (h : IsOuterShellHerglotzRadial n rs R) :
    Tendsto (rayTime n R) (𝓝[<] (rho n R)) (𝓝 0) := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos⟩ := h.exists_rho_deriv
  set nExt := outerShellExt n ρ' rs
  have hR : 0 < R := hr0.trans hrR
  have hnExt_c := outerShellExt_continuousOn hr0 hrR h.cont h.n_rstar_pos
    (hρ'pos rs ⟨le_rfl, hrR.le⟩)
  have hmExt := outerShellExt_strictMono hr0 hrR h.n_rstar_pos hρd hρ'c hρ'pos
  have hP_eq : rho nExt R = rho n R := rho_outerShellExt_eq_of_ge n ρ' hrR.le
  have hρr0 : 0 < rho n rs := h.rho_rstar_pos hr0
  have hρrR : rho n rs < rho n R := h.rho_rstar_lt_rho_R hr0 hrR
  have hupper : Tendsto (fun p => (rho n R ^ 2 / rho n rs) * rayAngle n R p)
      (𝓝[<] (rho n R)) (𝓝 0) := by
    simpa using h.angle_tendsto_zero.const_mul (rho n R ^ 2 / rho n rs)
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [Ioo_mem_nhdsLT hρrR] with p hp
    have hp0 : 0 < p := hρr0.trans hp.1
    obtain ⟨hA_eq, hT_eq, -, hL_eq⟩ := outerShellExt_rayData_eq hr0 hrR h hρd hρ'c hρ'pos hp
    obtain ⟨hfin, hApos⟩ := outerShell_rayData_props hr0 hrR h hp
    have hmem := rayTime_div_rayAngle_mem hR hnExt_c hmExt ⟨hp0, hP_eq.symm ▸ hp.2⟩
      (hL_eq.symm ▸ hfin) (hA_eq.symm ▸ hApos)
    rw [hA_eq, hT_eq] at hmem
    have h1 := (le_div_iff₀ hApos).1 hmem.1
    nlinarith [hp0, hApos]
  · filter_upwards [Ioo_mem_nhdsLT hρrR] with p hp
    have hp0 : 0 < p := hρr0.trans hp.1
    obtain ⟨hA_eq, hT_eq, -, hL_eq⟩ := outerShellExt_rayData_eq hr0 hrR h hρd hρ'c hρ'pos hp
    obtain ⟨hfin, hApos⟩ := outerShell_rayData_props hr0 hrR h hp
    have hmem := rayTime_div_rayAngle_mem hR hnExt_c hmExt ⟨hp0, hP_eq.symm ▸ hp.2⟩
      (hL_eq.symm ▸ hfin) (hA_eq.symm ▸ hApos)
    rw [hA_eq, hT_eq, hP_eq] at hmem
    have h1 := (div_le_iff₀ hApos).1 hmem.2
    have hdiv : rho n R ^ 2 / p ≤ rho n R ^ 2 / rho n rs :=
      div_le_div_of_nonneg_left (sq_nonneg _) hρr0 hp.1.le
    exact h1.trans (mul_le_mul_of_nonneg_right hdiv hApos.le)

/-! ## Section 3: Unconditional Interior-Dip Bound & Outer-Shell Realization -/

omit [CompleteSpace V] in
/-- **Unconditional interior-dip radial length lower bound (zero interior hypotheses):**
For ANY continuous nonnegative radial index `n` on `[0, R]` and ANY admissible `C¹` curve `c`
starting and ending on `∂B_R` that enters `Metric.closedBall 0 rs` (`∃ t₀ ∈ [0, 1], ‖c.γ t₀‖ ≤
rs`), the Riemannian length satisfies `2 * ∫ s in rs..R, n s ≤ radialLen n c.γ c.γ'`. -/
theorem radialLen_ge_twice_radial_integral {n : ℝ → ℝ} {rs R : ℝ} {x y : V}
    (hr0 : 0 < rs) (hrR : rs < R) (hn_c : ContinuousOn n (Icc 0 R))
    (hn_nn : ∀ r ∈ Icc 0 R, 0 ≤ n r)
    (hx : ‖x‖ = R) (hy : ‖y‖ = R) (c : AdmissibleRadialCurve R x y)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hdip : ‖c.γ t₀‖ ≤ rs) :
    2 * (∫ s in rs..R, n s) ≤ radialLen n c.γ c.γ' := by
  have hR : 0 < R := hr0.trans hrR
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hN_c : ContinuousOn (fun t => ‖c.γ t‖) (Icc 0 1) := hγ_c.norm
  have h0R : ‖c.γ 0‖ = R := by rw [c.start_eq, hx]
  have h1R : ‖c.γ 1‖ = R := by rw [c.end_eq, hy]
  -- First entry time `t₁ ∈ (0, t₀]` and last exit time `t₂ ∈ [t₀, 1)` into `closedBall 0 rs`
  let S₁ : Set ℝ := {t ∈ Icc 0 t₀ | ‖c.γ t‖ ≤ rs}
  let t₁ : ℝ := sInf S₁
  have hS₁_ne : S₁.Nonempty := ⟨t₀, ⟨ht₀.1, le_rfl⟩, hdip⟩
  have hS₁_closed : IsClosed S₁ := by
    have hpre : IsClosed {t ∈ Icc (0 : ℝ) 1 | ‖c.γ t‖ ≤ rs} :=
      hN_c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have heq : S₁ = Icc 0 t₀ ∩ {t ∈ Icc (0 : ℝ) 1 | ‖c.γ t‖ ≤ rs} := by
      ext t; simp only [S₁, mem_inter_iff, mem_ofPred_eq, mem_Icc]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h2⟩, ⟨⟨h1, h2.trans ht₀.2⟩, h3⟩⟩,
        fun ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [heq]; exact isClosed_Icc.inter hpre
  have ht₁_mem : t₁ ∈ S₁ := hS₁_closed.csInf_mem hS₁_ne ⟨0, fun _ ht => ht.1.1⟩
  have ht₁_pos : 0 < t₁ := by
    rcases eq_or_lt_of_le ht₁_mem.1.1 with h0 | hpos
    · have : R ≤ rs := by rw [← h0R, h0]; exact ht₁_mem.2
      linarith
    · exact hpos
  have ht₁_gt : ∀ t ∈ Ico (0 : ℝ) t₁, rs < ‖c.γ t‖ := by
    intro t ht
    by_contra hle
    push Not at hle
    have : t₁ ≤ t := csInf_le ⟨0, fun _ hu => hu.1.1⟩ ⟨⟨ht.1, ht.2.le.trans ht₁_mem.1.2⟩, hle⟩
    linarith [ht.2]
  have ht₁_eq : ‖c.γ t₁‖ = rs := by
    refine le_antisymm ht₁_mem.2 ?_
    have hlim : Tendsto (fun t => ‖c.γ t‖) (𝓝[<] t₁) (𝓝 ‖c.γ t₁‖) :=
      (hN_c t₁ ⟨ht₁_mem.1.1, ht₁_mem.1.2.trans ht₀.2⟩).mono_left
        (nhdsWithin_mono t₁ fun t ht => ht) |>.mono_left (by
          rw [nhdsWithin_le_iff]
          filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with t ht
          exact ⟨ht.1.le, ht.2.le.trans (ht₁_mem.1.2.trans ht₀.2)⟩)
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with t ht
    exact (ht₁_gt t ⟨ht.1.le, ht.2⟩).le
  let S₂ : Set ℝ := {t ∈ Icc t₀ 1 | ‖c.γ t‖ ≤ rs}
  let t₂ : ℝ := sSup S₂
  have hS₂_ne : S₂.Nonempty := ⟨t₀, ⟨le_rfl, ht₀.2⟩, hdip⟩
  have hS₂_closed : IsClosed S₂ := by
    have hpre : IsClosed {t ∈ Icc (0 : ℝ) 1 | ‖c.γ t‖ ≤ rs} :=
      hN_c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have heq : S₂ = Icc t₀ 1 ∩ {t ∈ Icc (0 : ℝ) 1 | ‖c.γ t‖ ≤ rs} := by
      ext t; simp only [S₂, mem_inter_iff, mem_ofPred_eq, mem_Icc]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h2⟩, ⟨⟨ht₀.1.trans h1, h2⟩, h3⟩⟩,
        fun ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [heq]; exact isClosed_Icc.inter hpre
  have ht₂_mem : t₂ ∈ S₂ := hS₂_closed.csSup_mem hS₂_ne ⟨1, fun _ ht => ht.1.2⟩
  have ht₂_lt1 : t₂ < 1 := by
    rcases eq_or_lt_of_le ht₂_mem.1.2 with h1 | hlt
    · have : R ≤ rs := by rw [← h1R, ← h1]; exact ht₂_mem.2
      linarith
    · exact hlt
  have ht₂_gt : ∀ t ∈ Ioc t₂ (1 : ℝ), rs < ‖c.γ t‖ := by
    intro t ht
    by_contra hle
    push Not at hle
    have : t ≤ t₂ := le_csSup ⟨1, fun _ hu => hu.1.2⟩ ⟨⟨ht₂_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩
    linarith [ht.1]
  have ht₂_eq : ‖c.γ t₂‖ = rs := by
    refine le_antisymm ht₂_mem.2 ?_
    have hlim : Tendsto (fun t => ‖c.γ t‖) (𝓝[>] t₂) (𝓝 ‖c.γ t₂‖) :=
      (hN_c t₂ ⟨ht₀.1.trans ht₂_mem.1.1, ht₂_mem.1.2⟩).mono_left (by
        rw [nhdsWithin_le_iff]
        filter_upwards [Ioo_mem_nhdsGT ht₂_lt1] with t ht
        exact ⟨(ht₀.1.trans ht₂_mem.1.1).trans ht.1.le, ht.2.le⟩)
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT ht₂_lt1] with t ht
    exact (ht₂_gt t ⟨ht.1, ht.2.le⟩).le
  -- Radial primitive `N(r) = ∫ s in rs..r, nClamp n R s`
  let N : ℝ → ℝ := fun r => ∫ s in rs..r, nClamp n R s
  have hnc_all : Continuous (nClamp n R) := nClamp_continuous hR.le hn_c
  have hN_d : ∀ r : ℝ, HasDerivAt N (nClamp n R r) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right
      (hnc_all.intervalIntegrable rs r)
      (hnc_all.stronglyMeasurableAtFilter _ _) hnc_all.continuousAt
  have hN_cont : Continuous N :=
    continuous_iff_continuousAt.2 fun r => (hN_d r).continuousAt
  have hN_R : N R - N rs = ∫ s in rs..R, n s := by
    dsimp only [N]
    rw [intervalIntegral.integral_same, sub_zero]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hrR.le] at hs
    exact nClamp_eq ⟨hr0.le.trans hs.1, hs.2⟩
  have h_integrand_c : ContinuousOn (fun t => n ‖c.γ t‖ * ‖c.γ' t‖) (Icc 0 1) :=
    (hn_c.comp hN_c fun t ht => ⟨norm_nonneg _, c.in_ball t ht⟩).mul c.cont_deriv.norm
  have hint_full : IntervalIntegrable (fun t => n ‖c.γ t‖ * ‖c.γ' t‖) volume 0 1 :=
    h_integrand_c.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have ht₁₂ : t₁ ≤ t₂ := ht₁_mem.1.2.trans ht₂_mem.1.1
  -- Leg 1: `[0, t₁]`
  have hleg1 : ∫ s in rs..R, n s ≤ ∫ t in (0 : ℝ)..t₁, n ‖c.γ t‖ * ‖c.γ' t‖ := by
    have hsub1 : Icc (0 : ℝ) t₁ ⊆ Icc 0 1 := Icc_subset_Icc_right (ht₁_mem.1.2.trans ht₀.2)
    have hne1 : ∀ t ∈ Icc (0 : ℝ) t₁, c.γ t ≠ 0 := fun t ht => by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact norm_pos_iff.1 (ht₁_eq.symm ▸ hr0)
      · exact norm_pos_iff.1 (hr0.trans (ht₁_gt t ⟨ht.1, hlt⟩))
    have hcomp_c : ContinuousOn (fun t => -(N ‖c.γ t‖)) (Icc 0 t₁) :=
      (hN_cont.comp_continuousOn (hN_c.mono hsub1)).neg
    have hcomp_d : ∀ t ∈ Ioo (0 : ℝ) t₁,
        HasDerivAt (fun s => -(N ‖c.γ s‖)) (-(n ‖c.γ t‖ * radSpeed c.γ c.γ' t)) t := by
      intro t ht
      have htI : t ∈ Icc (0 : ℝ) 1 := hsub1 ⟨ht.1.le, ht.2.le⟩
      have hd1 : HasDerivWithinAt (fun s => ‖c.γ s‖) (radSpeed c.γ c.γ' t) (Icc 0 1) t :=
        hasDerivWithinAt_norm_curve (c.hasDeriv t htI) (hne1 t ⟨ht.1.le, ht.2.le⟩)
      have hd2 : HasDerivAt (fun s => ‖c.γ s‖) (radSpeed c.γ c.γ' t) t :=
        hd1.hasDerivAt (Icc_mem_nhds ht.1 (ht.2.trans_le (ht₁_mem.1.2.trans ht₀.2)))
      have hd3 := ((hN_d ‖c.γ t‖).comp t hd2).neg
      rwa [nClamp_eq ⟨norm_nonneg _, c.in_ball t htI⟩] at hd3
    have hrs_c : ContinuousOn (fun t => -(n ‖c.γ t‖ * radSpeed c.γ c.γ' t)) (Icc 0 t₁) :=
      ((hn_c.comp (hN_c.mono hsub1) fun t ht => ⟨norm_nonneg _, c.in_ball t (hsub1 ht)⟩).mul
        (((hγ_c.mono hsub1).inner (c.cont_deriv.mono hsub1)).div (hN_c.mono hsub1)
          fun t ht => norm_ne_zero_iff.2 (hne1 t ht))).neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁_pos.le hcomp_c hcomp_d
      (hrs_c.intervalIntegrable_of_Icc (μ := volume) ht₁_pos.le)
    have hval : ∫ t in (0 : ℝ)..t₁, -(n ‖c.γ t‖ * radSpeed c.γ c.γ' t) = ∫ s in rs..R, n s := by
      rw [hftc, ht₁_eq, h0R, ← hN_R]; ring
    rw [← hval]
    refine intervalIntegral.integral_mono_on ht₁_pos.le
      (hrs_c.intervalIntegrable_of_Icc (μ := volume) ht₁_pos.le)
      ((h_integrand_c.mono hsub1).intervalIntegrable_of_Icc (μ := volume) ht₁_pos.le) fun t ht => ?_
    have hn0 : 0 ≤ n ‖c.γ t‖ := hn_nn ‖c.γ t‖ ⟨norm_nonneg _, c.in_ball t (hsub1 ht)⟩
    have habs : -radSpeed c.γ c.γ' t ≤ ‖c.γ' t‖ :=
      (neg_le_abs _).trans (abs_radSpeed_le_norm (hne1 t ht))
    nlinarith
  -- Leg 2: `[t₂, 1]`
  have hleg2 : ∫ s in rs..R, n s ≤ ∫ t in t₂..1, n ‖c.γ t‖ * ‖c.γ' t‖ := by
    have hsub2 : Icc t₂ (1 : ℝ) ⊆ Icc 0 1 := Icc_subset_Icc_left (ht₀.1.trans ht₂_mem.1.1)
    have hne2 : ∀ t ∈ Icc t₂ (1 : ℝ), c.γ t ≠ 0 := fun t ht => by
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · exact norm_pos_iff.1 (ht₂_eq.symm ▸ hr0)
      · exact norm_pos_iff.1 (hr0.trans (ht₂_gt t ⟨hlt, ht.2⟩))
    have hcomp_c : ContinuousOn (fun t => N ‖c.γ t‖) (Icc t₂ 1) :=
      hN_cont.comp_continuousOn (hN_c.mono hsub2)
    have hcomp_d : ∀ t ∈ Ioo t₂ (1 : ℝ),
        HasDerivAt (fun s => N ‖c.γ s‖) (n ‖c.γ t‖ * radSpeed c.γ c.γ' t) t := by
      intro t ht
      have htI : t ∈ Icc (0 : ℝ) 1 := hsub2 ⟨ht.1.le, ht.2.le⟩
      have hd1 : HasDerivWithinAt (fun s => ‖c.γ s‖) (radSpeed c.γ c.γ' t) (Icc 0 1) t :=
        hasDerivWithinAt_norm_curve (c.hasDeriv t htI) (hne2 t ⟨ht.1.le, ht.2.le⟩)
      have hd2 : HasDerivAt (fun s => ‖c.γ s‖) (radSpeed c.γ c.γ' t) t :=
        hd1.hasDerivAt (Icc_mem_nhds ((ht₀.1.trans ht₂_mem.1.1).trans_lt ht.1) ht.2)
      have hd3 := (hN_d ‖c.γ t‖).comp t hd2
      rwa [nClamp_eq ⟨norm_nonneg _, c.in_ball t htI⟩] at hd3
    have hrs_c : ContinuousOn (fun t => n ‖c.γ t‖ * radSpeed c.γ c.γ' t) (Icc t₂ 1) :=
      (hn_c.comp (hN_c.mono hsub2) fun t ht => ⟨norm_nonneg _, c.in_ball t (hsub2 ht)⟩).mul
        (((hγ_c.mono hsub2).inner (c.cont_deriv.mono hsub2)).div (hN_c.mono hsub2)
          fun t ht => norm_ne_zero_iff.2 (hne2 t ht))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₂_lt1.le hcomp_c hcomp_d
      (hrs_c.intervalIntegrable_of_Icc (μ := volume) ht₂_lt1.le)
    have hval : ∫ t in t₂..1, n ‖c.γ t‖ * radSpeed c.γ c.γ' t = ∫ s in rs..R, n s := by
      rw [hftc, h1R, ht₂_eq, hN_R]
    rw [← hval]
    refine intervalIntegral.integral_mono_on ht₂_lt1.le
      (hrs_c.intervalIntegrable_of_Icc (μ := volume) ht₂_lt1.le)
      ((h_integrand_c.mono hsub2).intervalIntegrable_of_Icc (μ := volume) ht₂_lt1.le) fun t ht => ?_
    have hn0 : 0 ≤ n ‖c.γ t‖ := hn_nn ‖c.γ t‖ ⟨norm_nonneg _, c.in_ball t (hsub2 ht)⟩
    have habs : radSpeed c.γ c.γ' t ≤ ‖c.γ' t‖ :=
      (le_abs_self _).trans (abs_radSpeed_le_norm (hne2 t ht))
    nlinarith
  -- Middle leg `[t₁, t₂]` nonnegative
  have hmid : 0 ≤ ∫ t in t₁..t₂, n ‖c.γ t‖ * ‖c.γ' t‖ :=
    intervalIntegral.integral_nonneg ht₁₂ fun t ht =>
      mul_nonneg (hn_nn ‖c.γ t‖ ⟨norm_nonneg _, c.in_ball t
        ⟨ht₁_pos.le.trans ht.1, ht.2.trans ht₂_lt1.le⟩⟩) (norm_nonneg _)
  have hi01 := hint_full.mono_set (by
    rw [uIcc_of_le ht₁_pos.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right (ht₁_mem.1.2.trans ht₀.2))
  have hi12 := hint_full.mono_set (by
    rw [uIcc_of_le ht₁₂, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ht₁_pos.le ht₂_lt1.le)
  have hi21 := hint_full.mono_set (by
    rw [uIcc_of_le ht₂_lt1.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_left (ht₀.1.trans ht₂_mem.1.1))
  have hsplit : radialLen n c.γ c.γ' =
      (∫ t in (0 : ℝ)..t₁, n ‖c.γ t‖ * ‖c.γ' t‖) +
        (∫ t in t₁..t₂, n ‖c.γ t‖ * ‖c.γ' t‖) +
        (∫ t in t₂..1, n ‖c.γ t‖ * ‖c.γ' t‖) := by
    dsimp only [radialLen]
    rw [intervalIntegral.integral_add_adjacent_intervals hi01 hi12,
      intervalIntegral.integral_add_adjacent_intervals (hi01.trans hi12) hi21]
  linarith

/-- Any admissible curve staying in `[rs, R]` has Riemannian length at least `rayTime n R p₀`
whenever `angle x y = rayAngle n R p₀`. -/
theorem radialLen_ge_rayTime_of_outerShell_curve {n : ℝ → ℝ} {rs R p₀ : ℝ} {x y : V}
    (hr0 : 0 < rs) (hrR : rs < R) (h : IsOuterShellHerglotzRadial n rs R)
    (hp₀ : p₀ ∈ Ioo (rho n rs) (rho n R)) (hx : ‖x‖ = R) (hy : ‖y‖ = R)
    (hang : angle x y = rayAngle n R p₀) (c : AdmissibleRadialCurve R x y)
    (hstay : ∀ t ∈ Icc (0 : ℝ) 1, rs ≤ ‖c.γ t‖) :
    rayTime n R p₀ ≤ radialLen n c.γ c.γ' := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos⟩ := h.exists_rho_deriv
  set nExt := outerShellExt n ρ' rs
  have hR : 0 < R := hr0.trans hrR
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  obtain ⟨t₀, ht₀, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hγ_c.norm
  set r₀ := ‖c.γ t₀‖
  have hr₀_ge : rs ≤ r₀ := hstay t₀ ht₀
  have hr₀_le : r₀ ≤ R := c.in_ball t₀ ht₀
  have hq_mem : rho n r₀ ∈ Icc (rho n rs) (rho n R) :=
    ⟨h.strictMono_shell hr0 hrR |>.monotoneOn ⟨le_rfl, hrR.le⟩ ⟨hr₀_ge, hr₀_le⟩ hr₀_ge,
      h.strictMono_shell hr0 hrR |>.monotoneOn ⟨hr₀_ge, hr₀_le⟩ ⟨hrR.le, le_rfl⟩ hr₀_le⟩
  have hq0 : 0 < rho n r₀ := (h.rho_rstar_pos hr0).trans_le hq_mem.1
  have hlb := radialLen_ge_of_rho_ge hR h.cont hq0 c.hasDeriv c.cont_deriv
    (fun t ht => norm_pos_iff.1 (hr0.trans_le (hstay t ht))) c.in_ball
    (by rw [c.start_eq, hx]) (by rw [c.end_eq, hy]) ht₀ (fun t ht => hmin ht)
    (fun r hr => h.strictMono_shell hr0 hrR |>.monotoneOn ⟨hr₀_ge, hr₀_le⟩
      ⟨hr₀_ge.trans hr.1, hr.2⟩ hr.1)
  rw [c.start_eq, c.end_eq, hang] at hlb
  have hmExt := outerShellExt_strictMono hr0 hrR h.n_rstar_pos hρd hρ'c hρ'pos
  have hturn_q : turn nExt R (rho n r₀) = r₀ := by
    rw [← rho_outerShellExt_eq_of_ge n ρ' hr₀_ge]
    exact turn_rho_eq hmExt ⟨hr0.le.trans hr₀_ge, hr₀_le⟩
  have hdelay_eq : 2 * (∫ s in r₀..R, radG n R (rho n r₀) s) = delayTime nExt R (rho n r₀) := by
    unfold delayTime
    rw [hturn_q, intervalIntegral.integral_of_le hr₀_le, integral_Ioc_eq_integral_Ioo]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hsI : s ∈ Icc 0 R := ⟨(hr0.trans_le (hr₀_ge.trans hs.1.le)).le, hs.2.le⟩
    rw [radG, rhoE_eq hsI, rho_outerShellExt_eq_of_ge n ρ' (hr₀_ge.trans hs.1.le)]
  have hleg := delayTime_add_mul_ge_rayTime_outerShell hr0 hrR h hρd hρ'c hρ'pos hp₀ hq_mem
  linarith

/-- **Exact outer-shell boundary-distance realization (shell-dominant regime):**
Whenever `rayTime n R p < 2 * ∫ s in rs..R, n s` and `rayAngle n R p < π` for an outer-shell
parameter `p ∈ (ρ(rs), ρ(R))`, the outer-shell Clairaut curve stays strictly outside `B̄_{rs}`
and realizes `radialBdryDist n R x y = rayTime n R p` with **ZERO** hypotheses on `n` inside
`[0, rs)` beyond continuity and nonnegativity! -/
theorem radialBdryDist_eq_rayTime_of_shell_dominant {n : ℝ → ℝ} {rs R p : ℝ} {x y : V}
    (hr0 : 0 < rs) (hrR : rs < R) (h : IsOuterShellHerglotzRadial n rs R)
    (hp : p ∈ Ioo (rho n rs) (rho n R)) (hπ : rayAngle n R p < π)
    (hdom : rayTime n R p < 2 * (∫ s in rs..R, n s))
    (hx : ‖x‖ = R) (hy : ‖y‖ = R) (hang : angle x y = rayAngle n R p) :
    radialBdryDist n R x y = rayTime n R p := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos⟩ := h.exists_rho_deriv
  set nExt := outerShellExt n ρ' rs
  have hR : 0 < R := hr0.trans hrR
  have hnExt_c := outerShellExt_continuousOn hr0 hrR h.cont h.n_rstar_pos
    (hρ'pos rs ⟨le_rfl, hrR.le⟩)
  have hρExt_d := outerShellExt_hasDerivWithinAt hr0 hrR h.n_rstar_pos hρd hρ'pos
  have hρExt'c := outerShellExtDeriv_continuousOn hr0 hrR hρ'c h.n_rstar_pos
    (hρ'pos rs ⟨le_rfl, hrR.le⟩)
  have hρExt'p := outerShellExtDeriv_pos hr0 h.n_rstar_pos hρ'pos hrR
  have hP_eq : rho nExt R = rho n R := rho_outerShellExt_eq_of_ge n ρ' hrR.le
  obtain ⟨hA_eq, hT_eq, -, -⟩ := outerShellExt_rayData_eq hr0 hrR h hρd hρ'c hρ'pos hp
  have hp' : p ∈ Ioo 0 (rho nExt R) := ⟨(h.rho_rstar_pos hr0).trans hp.1, hP_eq.symm ▸ hp.2⟩
  obtain ⟨c, hlen_ext⟩ := exists_clairaut_curve hR hnExt_c hρExt_d hρExt'c hρExt'p hp'
    (hA_eq.symm ▸ hπ) hx hy (hA_eq.symm ▸ hang)
  rw [hT_eq] at hlen_ext
  -- `c` CANNOT dip into `closedBall 0 rs`, otherwise `radialLen nExt c ≥ 2 ∫_{rs}^R n > rayTime`!
  have hstay : ∀ t ∈ Icc (0 : ℝ) 1, rs < ‖c.γ t‖ := by
    intro t ht
    by_contra hle
    push Not at hle
    have hnExt_nn : ∀ r ∈ Icc 0 R, 0 ≤ nExt r :=
      index_nonneg_of_strictMono hR hnExt_c (outerShellExt_strictMono hr0 hrR h.n_rstar_pos
        hρd hρ'c hρ'pos)
    have hdip := radialLen_ge_twice_radial_integral hr0 hrR hnExt_c hnExt_nn hx hy c ht hle
    have hint_eq : ∫ s in rs..R, nExt s = ∫ s in rs..R, n s :=
      intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le hrR.le] at hs; exact outerShellExt_eq_of_ge n ρ' hs.1
    rw [hint_eq, hlen_ext] at hdip
    linarith
  have hlen_n : radialLen n c.γ c.γ' = rayTime n R p := by
    rw [← hlen_ext]
    dsimp only [radialLen]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [outerShellExt_eq_of_ge n ρ' (hstay t ht).le]
  refine le_antisymm ?_ ?_
  · rw [← hlen_n]; exact radialBdryDist_le h.nonneg c
  · refine le_radialBdryDist hx.le hy.le fun c' => ?_
    by_cases hstay' : ∀ t ∈ Icc (0 : ℝ) 1, rs ≤ ‖c'.γ t‖
    · exact radialLen_ge_rayTime_of_outerShell_curve hr0 hrR h hp hx hy hang c' hstay'
    · push Not at hstay'
      obtain ⟨t₀, ht₀, hlt⟩ := hstay'
      exact hdom.le.trans (radialLen_ge_twice_radial_integral hr0 hrR h.cont h.nonneg hx hy c'
        ht₀ hlt.le)

/-! ## Section 4: Local Angle Inverse, Local Benndorf & 3D Outer-Shell Boundary Rigidity -/

/-- For an outer-shell Herglotz medium `n` on `[rs, R]`, `rayAngle n R` has a continuous strictly
decreasing inverse `p_inv` on `(0, θ_max)` (with `θ_max = rayAngle n R p_min` for any chosen
`p_min ∈ (ρ(rs), ρ(R))`, or `θ_max = sSup (rayAngle n R '' Ioo (ρ(rs)) (ρ(R)))` when bounded
above by `π`), satisfying `p_inv θ → ρ(R)` as `θ → 0⁺`. -/
theorem IsOuterShellHerglotzRadial.exists_angle_inv_above {n : ℝ → ℝ} {rs R p_min : ℝ}
    (hr0 : 0 < rs) (hrR : rs < R) (h : IsOuterShellHerglotzRadial n rs R)
    (hp_min : p_min ∈ Ioo (rho n rs) (rho n R)) :
    let θ_max := rayAngle n R p_min
    0 < θ_max ∧
      (∀ p ∈ Ioo p_min (rho n R), rayAngle n R p ∈ Ioo 0 θ_max) ∧
      ∃ p_inv : ℝ → ℝ,
        (∀ θ ∈ Ioo 0 θ_max, p_inv θ ∈ Ioo p_min (rho n R) ∧ rayAngle n R (p_inv θ) = θ) ∧
        (∀ p ∈ Ioo p_min (rho n R), p_inv (rayAngle n R p) = p) ∧
        StrictAntiOn p_inv (Ioo 0 θ_max) ∧
        ContinuousOn p_inv (Ioo 0 θ_max) ∧
        Tendsto p_inv (𝓝[>] 0) (𝓝 (rho n R)) := by
  set θ_max := rayAngle n R p_min
  have hθ0 : 0 < θ_max := (outerShell_rayData_props hr0 hrR h hp_min).2
  have hmaps : ∀ p ∈ Ioo p_min (rho n R), rayAngle n R p ∈ Ioo 0 θ_max := fun p hp =>
    ⟨(outerShell_rayData_props hr0 hrR h ⟨hp_min.1.trans hp.1, hp.2⟩).2,
      h.angle_strictAnti hp_min ⟨hp_min.1.trans hp.1, hp.2⟩ hp.1⟩
  have hsurj : ∀ θ ∈ Ioo 0 θ_max, ∃ p ∈ Ioo p_min (rho n R), rayAngle n R p = θ := by
    intro θ hθ
    have hevP : ∀ᶠ p in 𝓝[<] (rho n R), rayAngle n R p < θ :=
      h.angle_tendsto_zero.eventually (Iio_mem_nhds hθ.1)
    obtain ⟨b, hb1, hb2⟩ := (hevP.and (Ioo_mem_nhdsLT hp_min.2)).exists
    have hsub : Icc p_min b ⊆ Ioo (rho n rs) (rho n R) := fun x hx =>
      ⟨hp_min.1.trans_le hx.1, hx.2.trans_lt hb2.2⟩
    obtain ⟨p, hpI, hpeq⟩ := intermediate_value_Icc' hb2.1.le (h.angle_cont.mono hsub)
      ⟨hb1.le, hθ.2.le⟩
    have hp_gt : p_min < p := by
      rcases eq_or_lt_of_le hpI.1 with rfl | hlt
      · linarith [hθ.2]
      · exact hlt
    exact ⟨p, ⟨hp_gt, hpI.2.trans_lt hb2.2⟩, hpeq⟩
  let pinv : ℝ → ℝ := fun θ =>
    if hθ : θ ∈ Ioo 0 θ_max then Classical.choose (hsurj θ hθ) else 0
  have hspec : ∀ θ ∈ Ioo 0 θ_max, pinv θ ∈ Ioo p_min (rho n R) ∧ rayAngle n R (pinv θ) = θ := by
    intro θ hθ; dsimp only [pinv]; rw [dite_eq_left hθ]; exact Classical.choose_spec (hsurj θ hθ)
  have hleft : ∀ p ∈ Ioo p_min (rho n R), pinv (rayAngle n R p) = p := fun p hp =>
    h.angle_strictAnti.injOn ⟨hp_min.1.trans (hspec _ (hmaps p hp)).1.1, (hspec _ (hmaps p hp)).1.2⟩
      ⟨hp_min.1.trans hp.1, hp.2⟩ (hspec _ (hmaps p hp)).2
  have hanti : StrictAntiOn pinv (Ioo 0 θ_max) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hlt
    by_contra hle; push Not at hle
    have := h.angle_strictAnti.antitoneOn
      ⟨hp_min.1.trans (hspec θ₁ hθ₁).1.1, (hspec θ₁ hθ₁).1.2⟩
      ⟨hp_min.1.trans (hspec θ₂ hθ₂).1.1, (hspec θ₂ hθ₂).1.2⟩ hle
    rw [(hspec θ₁ hθ₁).2, (hspec θ₂ hθ₂).2] at this; linarith
  have hcont : ContinuousOn pinv (Ioo 0 θ_max) := by
    intro θ hθ
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    set p := pinv θ
    have hpI := (hspec θ hθ).1
    set p_lo := max ((p_min + p) / 2) (p - ε / 2)
    set p_hi := min ((p + rho n R) / 2) (p + ε / 2)
    have hp_loI : p_lo ∈ Ioo p_min (rho n R) :=
      ⟨lt_of_lt_of_le (by linarith [hpI.1]) (le_max_left _ _),
        max_lt (by linarith [hpI.1, hpI.2]) (by linarith [hpI.2])⟩
    have hp_hiI : p_hi ∈ Ioo p_min (rho n R) :=
      ⟨lt_min (by linarith [hpI.1, hpI.2]) (by linarith [hpI.1]),
        (min_le_left _ _).trans_lt (by linarith [hpI.2])⟩
    have hθ_hi : θ < rayAngle n R p_lo := by
      rw [← (hspec θ hθ).2]
      exact h.angle_strictAnti ⟨hp_min.1.trans hp_loI.1, hp_loI.2⟩
        ⟨hp_min.1.trans hpI.1, hpI.2⟩ (max_lt (by linarith [hpI.1]) (by linarith))
    have hθ_lo : rayAngle n R p_hi < θ := by
      rw [← (hspec θ hθ).2]
      exact h.angle_strictAnti ⟨hp_min.1.trans hpI.1, hpI.2⟩
        ⟨hp_min.1.trans hp_hiI.1, hp_hiI.2⟩ (lt_min (by linarith [hpI.2]) (by linarith))
    refine ⟨min (rayAngle n R p_lo - θ) (θ - rayAngle n R p_hi),
      lt_min (sub_pos.2 hθ_hi) (sub_pos.2 hθ_lo), fun θ' hθ' hd => ?_⟩
    rw [Real.dist_eq, abs_lt] at hd ⊢
    have h1 : rayAngle n R p_hi < θ' := by
      linarith [min_le_right (rayAngle n R p_lo - θ) (θ - rayAngle n R p_hi)]
    have h2 : θ' < rayAngle n R p_lo := by
      linarith [min_le_left (rayAngle n R p_lo - θ) (θ - rayAngle n R p_hi)]
    have hlt1 : p_lo < pinv θ' := by
      rw [← hleft p_lo hp_loI]; exact hanti hθ' (hmaps p_lo hp_loI) h2
    have hlt2 : pinv θ' < p_hi := by
      rw [← hleft p_hi hp_hiI]; exact hanti (hmaps p_hi hp_hiI) hθ' h1
    exact ⟨by linarith [le_max_right ((p_min + p) / 2) (p - ε / 2)],
      by linarith [min_le_right ((p + rho n R) / 2) (p + ε / 2)]⟩
  have htend : Tendsto pinv (𝓝[>] 0) (𝓝 (rho n R)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set q := max ((p_min + rho n R) / 2) (rho n R - ε / 2)
    have hqI : q ∈ Ioo p_min (rho n R) :=
      ⟨lt_of_lt_of_le (by linarith [hp_min.2]) (le_max_left _ _),
        max_lt (by linarith [hp_min.2]) (by linarith)⟩
    refine ⟨rayAngle n R q, (hmaps q hqI).1, fun θ hθ0 hd => ?_⟩
    have hθ_lt : θ < rayAngle n R q := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hθ0] at hd; exact hd
    have hθI : θ ∈ Ioo 0 θ_max := ⟨hθ0, hθ_lt.trans (hmaps q hqI).2⟩
    have hgt : q < pinv θ := by rw [← hleft q hqI]; exact hanti hθI (hmaps q hqI) hθ_lt
    have hlt : pinv θ < rho n R := (hspec θ hθI).1.2
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right ((p_min + rho n R) / 2) (rho n R - ε / 2)], by linarith⟩
  exact ⟨hθ0, hmaps, pinv, hspec, hleft, hanti, hcont, htend⟩

/-- **Local outer-shell differential Benndorf's law:** On any open interval `(0, θ_max)` where
`p_inv` inverts `rayAngle n R` into `(ρ(rs), ρ(R))`, `D(θ) = rayTime n R (p_inv θ)` has exact
derivative `D'(θ) = p_inv θ`. -/
theorem hasDerivAt_travelTime_of_benndorf_outerShell {n : ℝ → ℝ} {rs R θ_max : ℝ}
    {p_inv : ℝ → ℝ} (hr0 : 0 < rs) (hrR : rs < R) (h : IsOuterShellHerglotzRadial n rs R)
    (hspec : ∀ θ ∈ Ioo 0 θ_max, p_inv θ ∈ Ioo (rho n rs) (rho n R) ∧ rayAngle n R (p_inv θ) = θ)
    (hanti : StrictAntiOn p_inv (Ioo 0 θ_max)) (hcont : ContinuousOn p_inv (Ioo 0 θ_max))
    {θ : ℝ} (hθ : θ ∈ Ioo 0 θ_max) :
    HasDerivAt (fun α => rayTime n R (p_inv α)) (p_inv θ) θ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hpc : ContinuousAt p_inv θ := hcont.continuousAt (Ioo_mem_nhds hθ.1 hθ.2)
  have ht_min : Tendsto (fun α => min (p_inv θ) (p_inv α)) (𝓝[≠] θ) (𝓝 (p_inv θ)) := by
    have h1 : Tendsto (fun α => min (p_inv θ) (p_inv α)) (𝓝 θ) (𝓝 (min (p_inv θ) (p_inv θ))) :=
      (tendsto_const_nhds (x := p_inv θ)).min hpc.tendsto
    rw [min_self] at h1; exact h1.mono_left nhdsWithin_le_nhds
  have ht_max : Tendsto (fun α => max (p_inv θ) (p_inv α)) (𝓝[≠] θ) (𝓝 (p_inv θ)) := by
    have h1 : Tendsto (fun α => max (p_inv θ) (p_inv α)) (𝓝 θ) (𝓝 (max (p_inv θ) (p_inv θ))) :=
      (tendsto_const_nhds (x := p_inv θ)).max hpc.tendsto
    rw [max_self] at h1; exact h1.mono_left nhdsWithin_le_nhds
  have hmem_Ioo : Ioo (0 : ℝ) θ_max ∈ 𝓝[≠] θ :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hθ.1 hθ.2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_min ht_max ?_ ?_
  · filter_upwards [hmem_Ioo, self_mem_nhdsWithin] with α hα hne
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp_lt : p_inv θ < p_inv α := hanti hα hθ hlt
      have hb := benndorf_law_outerShell hr0 hrR h (hspec θ hθ).1.1 hp_lt (hspec α hα).1.2
      rw [(hspec θ hθ).2, (hspec α hα).2] at hb
      have hdiv : p_inv θ ≤ (rayTime n R (p_inv α) - rayTime n R (p_inv θ)) / (α - θ) := by
        rw [show (rayTime n R (p_inv α) - rayTime n R (p_inv θ)) / (α - θ) =
          (rayTime n R (p_inv θ) - rayTime n R (p_inv α)) / (θ - α) by
            rw [← neg_div_neg_eq]; congr 1 <;> ring,
          le_div_iff₀ (sub_pos.2 hlt)]
        linarith [hb.1]
      exact (min_le_left _ _).trans hdiv
    · have hp_lt : p_inv α < p_inv θ := hanti hθ hα hgt
      have hb := benndorf_law_outerShell hr0 hrR h (hspec α hα).1.1 hp_lt (hspec θ hθ).1.2
      rw [(hspec θ hθ).2, (hspec α hα).2] at hb
      have hdiv : p_inv α ≤ (rayTime n R (p_inv α) - rayTime n R (p_inv θ)) / (α - θ) := by
        rw [le_div_iff₀ (sub_pos.2 hgt)]; linarith [hb.1]
      exact (min_le_right _ _).trans hdiv
  · filter_upwards [hmem_Ioo, self_mem_nhdsWithin] with α hα hne
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp_lt : p_inv θ < p_inv α := hanti hα hθ hlt
      have hb := benndorf_law_outerShell hr0 hrR h (hspec θ hθ).1.1 hp_lt (hspec α hα).1.2
      rw [(hspec θ hθ).2, (hspec α hα).2] at hb
      have hdiv : (rayTime n R (p_inv α) - rayTime n R (p_inv θ)) / (α - θ) ≤ p_inv α := by
        rw [show (rayTime n R (p_inv α) - rayTime n R (p_inv θ)) / (α - θ) =
          (rayTime n R (p_inv θ) - rayTime n R (p_inv α)) / (θ - α) by
            rw [← neg_div_neg_eq]; congr 1 <;> ring,
          div_le_iff₀ (sub_pos.2 hlt)]
        linarith [hb.2]
      exact hdiv.trans (le_max_right _ _)
    · have hp_lt : p_inv α < p_inv θ := hanti hθ hα hgt
      have hb := benndorf_law_outerShell hr0 hrR h (hspec α hα).1.1 hp_lt (hspec θ hθ).1.2
      rw [(hspec θ hθ).2, (hspec α hα).2] at hb
      have hdiv : (rayTime n R (p_inv α) - rayTime n R (p_inv θ)) / (α - θ) ≤ p_inv θ := by
        rw [div_le_iff₀ (sub_pos.2 hgt)]; linarith [hb.2]
      exact hdiv.trans (le_max_left _ _)

/-- **Unconditional arbitrary-interior local collar 3D boundary rigidity:**
For ANY two radial media `n₁, n₂` on `B_R ⊂ ℝ³` with outer Herglotz shells `[r₁, R]` and `[r₂, R]`
(and **COMPLETELY ARBITRARY** interiors inside `[0, r₁)` and `[0, r₂)`—allowing any low-velocity
waveguides, high-velocity cores, or non-monotone anomalies!), if `radialBdryDist n₁ R x y =
radialBdryDist n₂ R x y` for all boundary pairs `x, y ∈ S²_R` within ANY positive angular aperture
`angle x y < θ₀` (`0 < θ₀`), then there exists a positive-thickness boundary collar `[r_c, R]`
(`max r₁ r₂ < r_c < R`) on which `n₁ = n₂` identically (`EqOn n₁ n₂ (Icc r_c R)`). -/
theorem radial_collar_boundary_rigidity_3D {n₁ n₂ : ℝ → ℝ} {r₁ r₂ R θ₀ : ℝ}
    (hr₁0 : 0 < r₁) (hr₁R : r₁ < R) (hr₂0 : 0 < r₂) (hr₂R : r₂ < R) (hθ₀ : 0 < θ₀)
    (h₁ : IsOuterShellHerglotzRadial n₁ r₁ R) (h₂ : IsOuterShellHerglotzRadial n₂ r₂ R)
    (hdist : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      angle x y < θ₀ → radialBdryDist n₁ R x y = radialBdryDist n₂ R x y) :
    ∃ r_c ∈ Ioo (max r₁ r₂) R, EqOn n₁ n₂ (Icc r_c R) := by
  set rs := max r₁ r₂
  have hr0 : 0 < rs := lt_of_lt_of_le hr₁0 (le_max_left _ _)
  have hrR : rs < R := max_lt hr₁R hr₂R
  have hR : 0 < R := hr0.trans hrR
  -- Restrict both media to the common outer shell `[rs, R]`
  have hrest : ∀ {n : ℝ → ℝ} {r_a : ℝ}, 0 < r_a → r_a < R → r_a ≤ rs →
      IsOuterShellHerglotzRadial n r_a R → IsOuterShellHerglotzRadial n rs R := by
    intro n r_a hra0 hraR hle ha
    have hρ_le : rho n r_a ≤ rho n rs :=
      (ha.strictMono_shell hra0 hraR).monotoneOn ⟨le_rfl, hraR.le⟩ ⟨hle, hrR.le⟩ hle
    have hsubIoo : Ioo (rho n rs) (rho n R) ⊆ Ioo (rho n r_a) (rho n R) :=
      Ioo_subset_Ioo_left hρ_le
    obtain ⟨ρ', hρd, hρ'c, hρ'p⟩ := ha.exists_rho_deriv
    have hnr : 0 < n rs := by
      have hpos : 0 < rho n rs := (ha.rho_rstar_pos hra0).trans_le hρ_le
      exact (mul_pos_iff_of_pos_left hr0).1 hpos
    exact {
      cont := ha.cont
      nonneg := ha.nonneg
      n_rstar_pos := hnr
      exists_rho_deriv := ⟨ρ', fun r hr => (hρd r ⟨hle.trans hr.1, hr.2⟩).mono
        (Icc_subset_Icc_left hle), hρ'c.mono (Icc_subset_Icc_left hle),
        fun r hr => hρ'p r ⟨hle.trans hr.1, hr.2⟩⟩
      angle_strictAnti := ha.angle_strictAnti.mono hsubIoo
      angle_cont := ha.angle_cont.mono hsubIoo
      angle_tendsto_zero := ha.angle_tendsto_zero
    }
  have hs₁ := hrest hr₁0 hr₁R (le_max_left _ _) h₁
  have hs₂ := hrest hr₂0 hr₂R (le_max_right _ _) h₂
  -- Positive radial integrals `2 ∫_{rs}^R nᵢ > 0`
  have hint_pos : ∀ {n : ℝ → ℝ}, IsOuterShellHerglotzRadial n rs R →
      0 < 2 * (∫ s in rs..R, n s) := by
    intro n hn
    have hpos_on : ∀ s ∈ Icc rs R, 0 < n s := fun s hs => by
      have h1 : 0 < rho n s := (hn.rho_rstar_pos hr0).trans_le
        ((hn.strictMono_shell hr0 hrR).monotoneOn ⟨le_rfl, hrR.le⟩ hs hs.1)
      exact (mul_pos_iff_of_pos_left (hr0.trans_le hs.1)).1 h1
    have hnc : ContinuousOn n (Icc rs R) := hn.cont.mono (Icc_subset_Icc_left hr0.le)
    obtain ⟨s_m, hs_m, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hrR.le) hnc
    have hcm : 0 < n s_m := hpos_on s_m hs_m
    have hle : (R - rs) * n s_m ≤ ∫ s in rs..R, n s := by
      have := intervalIntegral.integral_mono_on hrR.le intervalIntegrable_const
        (hnc.intervalIntegrable_of_Icc (μ := volume) hrR.le) fun s hs => hmin hs
      simpa [intervalIntegral.integral_const] using this
    nlinarith [sub_pos.2 hrR]
  have hL₁_pos := hint_pos hs₁
  have hL₂_pos := hint_pos hs₂
  -- Choose `p_minᵢ ∈ (ρᵢ(rs), ρᵢ(R))` such that for all `p > p_minᵢ`,
  -- `rayAngle < min θ₀ π` AND `rayTime < 2 ∫_{rs}^R nᵢ`!
  have hpick : ∀ {n : ℝ → ℝ}, IsOuterShellHerglotzRadial n rs R →
      0 < 2 * (∫ s in rs..R, n s) →
      ∃ p_m ∈ Ioo (rho n rs) (rho n R),
        ∀ p ∈ Ioo p_m (rho n R),
          rayAngle n R p < min θ₀ π ∧ rayTime n R p < 2 * (∫ s in rs..R, n s) := by
    intro n hn hLpos
    have h1 := hn.angle_tendsto_zero.eventually (Iio_mem_nhds (lt_min hθ₀ pi_pos))
    have h2 := (rayTime_tendsto_zero_outerShell hr0 hrR hn).eventually (Iio_mem_nhds hLpos)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (h1.and h2)
    set p_m := max ((rho n rs + rho n R) / 2) (rho n R - δ / 2)
    have hρlt := hn.rho_rstar_lt_rho_R hr0 hrR
    have hp_mI : p_m ∈ Ioo (rho n rs) (rho n R) :=
      ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
    refine ⟨p_m, hp_mI, fun p hp => hsub ⟨?_, hp.2⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hpm_ge : rho n R - δ / 2 ≤ p_m := le_max_right _ _
    exact ⟨by linarith [hp.1, hpm_ge], by linarith [hp.2]⟩
  obtain ⟨pm₁, hpm₁, hdom₁⟩ := hpick hs₁ hL₁_pos
  obtain ⟨pm₂, hpm₂, hdom₂⟩ := hpick hs₂ hL₂_pos
  obtain ⟨hθ₁0, hmaps₁, p₁, hspec₁, hleft₁, hanti₁, hcont₁, hlim₁⟩ :=
    hs₁.exists_angle_inv_above hr0 hrR hpm₁
  obtain ⟨hθ₂0, hmaps₂, p₂, hspec₂, hleft₂, hanti₂, hcont₂, hlim₂⟩ :=
    hs₂.exists_angle_inv_above hr0 hrR hpm₂
  set θ_c := min (rayAngle n₁ R pm₁) (rayAngle n₂ R pm₂)
  have hθc0 : 0 < θ_c := lt_min hθ₁0 hθ₂0
  -- Equal boundary distances force `rayTime n₁ R (p₁ θ) = rayTime n₂ R (p₂ θ)` on `(0, θ_c)`
  have hD_eq : ∀ θ ∈ Ioo 0 θ_c, rayTime n₁ R (p₁ θ) = rayTime n₂ R (p₂ θ) := by
    intro θ hθ
    have hθ₁ : θ ∈ Ioo 0 (rayAngle n₁ R pm₁) := ⟨hθ.1, hθ.2.trans_le (min_le_left _ _)⟩
    have hθ₂ : θ ∈ Ioo 0 (rayAngle n₂ R pm₂) := ⟨hθ.1, hθ.2.trans_le (min_le_right _ _)⟩
    have hp₁I := (hspec₁ θ hθ₁).1
    have hp₂I := (hspec₂ θ hθ₂).1
    have hA₁ : rayAngle n₁ R (p₁ θ) = θ := (hspec₁ θ hθ₁).2
    have hA₂ : rayAngle n₂ R (p₂ θ) = θ := (hspec₂ θ hθ₂).2
    have hθ_lt : θ < min θ₀ π := hA₁ ▸ (hdom₁ (p₁ θ) hp₁I).1
    let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) 1
    let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) 1
    have he₁ : ‖e₁‖ = 1 := by simp [e₁]
    have he₂ : ‖e₂‖ = 1 := by simp [e₂]
    have he₁₂ : inner ℝ e₁ e₂ = 0 := by simp [e₁, e₂, EuclideanSpace.inner_single_left]
    set x₀ := R • e₁
    set yθ := R • (Real.cos θ • e₁ + Real.sin θ • e₂)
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
      exact Real.injOn_cos ⟨angle_nonneg x₀ yθ, angle_le_pi x₀ yθ⟩
        ⟨hθ.1.le, (hθ_lt.trans_le (min_le_right _ _)).le⟩ hcos
    have hxS : x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
      simpa [Metric.mem_sphere] using hx₀
    have hyS : yθ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
      simpa [Metric.mem_sphere] using hyθ
    have hd1 := radialBdryDist_eq_rayTime_of_shell_dominant hr0 hrR hs₁
      ⟨hpm₁.1.trans hp₁I.1, hp₁I.2⟩ (hA₁.symm ▸ (hθ_lt.trans_le (min_le_right _ _)))
      (hdom₁ (p₁ θ) hp₁I).2 hx₀ hyθ (hang.trans hA₁.symm)
    have hd2 := radialBdryDist_eq_rayTime_of_shell_dominant hr0 hrR hs₂
      ⟨hpm₂.1.trans hp₂I.1, hp₂I.2⟩ (hA₂.symm ▸ (hθ_lt.trans_le (min_le_right _ _)))
      (hdom₂ (p₂ θ) hp₂I).2 hx₀ hyθ (hang.trans hA₂.symm)
    rw [← hd1, ← hd2, hdist x₀ hxS yθ hyS (hang.symm ▸ (hθ_lt.trans_le (min_le_left _ _)))]
  -- Local differential Benndorf's law on `(0, θ_c)` recovers `p₁ = p₂` and `ρ₁(R) = ρ₂(R)`
  have hp_eq : ∀ θ ∈ Ioo 0 θ_c, p₁ θ = p₂ θ := by
    intro θ hθ
    have hθ₁ : θ ∈ Ioo 0 (rayAngle n₁ R pm₁) := ⟨hθ.1, hθ.2.trans_le (min_le_left _ _)⟩
    have hθ₂ : θ ∈ Ioo 0 (rayAngle n₂ R pm₂) := ⟨hθ.1, hθ.2.trans_le (min_le_right _ _)⟩
    have hd1 := hasDerivAt_travelTime_of_benndorf_outerShell hr0 hrR hs₁
      (fun α hα => ⟨⟨hpm₁.1.trans (hspec₁ α hα).1.1, (hspec₁ α hα).1.2⟩, (hspec₁ α hα).2⟩)
      hanti₁ hcont₁ hθ₁
    have hd2 := hasDerivAt_travelTime_of_benndorf_outerShell hr0 hrR hs₂
      (fun α hα => ⟨⟨hpm₂.1.trans (hspec₂ α hα).1.1, (hspec₂ α hα).1.2⟩, (hspec₂ α hα).2⟩)
      hanti₂ hcont₂ hθ₂
    have hd2' : HasDerivAt (fun α => rayTime n₁ R (p₁ α)) (p₂ θ) θ :=
      hd2.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hθ.1 hθ.2)
        fun α hα => hD_eq α hα)
    exact hd1.unique hd2'
  have hRR : rho n₁ R = rho n₂ R := by
    have hlim₂' : Tendsto p₁ (𝓝[>] 0) (𝓝 (rho n₂ R)) :=
      hlim₂.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hθc0) fun θ hθ => (hp_eq θ hθ).symm)
    exact tendsto_nhds_unique hlim₁ hlim₂'
  -- Pick `q_cut ∈ (max pm₁ pm₂, ρ₁(R))` such that `rayAngle n₁ R q_cut < θ_c`
  have hev_cut := hs₁.angle_tendsto_zero.eventually (Iio_mem_nhds hθc0)
  have hmax_lt : max pm₁ pm₂ < rho n₁ R := max_lt hpm₁.2 (hRR ▸ hpm₂.2)
  obtain ⟨q_cut, hq_ang, hqI⟩ := (hev_cut.and (Ioo_mem_nhdsLT hmax_lt)).exists
  have hq₁ : q_cut ∈ Ioo (rho n₁ rs) (rho n₁ R) :=
    ⟨hpm₁.1.trans ((le_max_left _ _).trans_lt hqI.1), hqI.2⟩
  have hq₂ : q_cut ∈ Ioo (rho n₂ rs) (rho n₂ R) :=
    ⟨hpm₂.1.trans ((le_max_right _ _).trans_lt hqI.1), hRR ▸ hqI.2⟩
  have hdata : ∀ p ∈ Ioo q_cut (rho n₁ R), rayAngle n₁ R p = rayAngle n₂ R p := by
    intro p hp
    have hp₁I : p ∈ Ioo pm₁ (rho n₁ R) := ⟨(le_max_left _ _).trans_lt (hqI.1.trans hp.1), hp.2⟩
    set θ := rayAngle n₁ R p
    have hθ_lt : θ < θ_c :=
      (hs₁.angle_strictAnti hq₁ ⟨hpm₁.1.trans hp₁I.1, hp₁I.2⟩ hp.1).trans hq_ang
    have hθ_mem : θ ∈ Ioo 0 θ_c := ⟨(hmaps₁ p hp₁I).1, hθ_lt⟩
    have hθ₂ : θ ∈ Ioo 0 (rayAngle n₂ R pm₂) := ⟨hθ_mem.1, hθ_mem.2.trans_le (min_le_right _ _)⟩
    have h1 : p₂ θ = p := (hp_eq θ hθ_mem).symm.trans (hleft₁ p hp₁I)
    rw [← h1, (hspec₂ θ hθ₂).2]
  -- Turn radius `r_c = turn n₁ R q_cut ∈ (rs, R)`, and `n₁ = n₂` on `[r_c, R]`!
  obtain ⟨ρ₁', hρ₁d, hρ₁'c, hρ₁'p⟩ := hs₁.exists_rho_deriv
  obtain ⟨hrcI, hρrc, -⟩ := outerShell_turn_eq hr0 hrR hs₁ hρ₁d hρ₁'c hρ₁'p hq₁
  set r_c := turn n₁ R q_cut
  refine ⟨r_c, hrcI, ?_⟩
  have hIoc : EqOn n₁ n₂ (Ioc r_c R) := fun r hr => by
    have hgt : q_cut < rho n₁ r := by
      rw [← hρrc]; exact hs₁.strictMono_shell hr0 hrR ⟨hrcI.1.le, hrcI.2.le⟩
        ⟨hrcI.1.le.trans hr.1.le, hr.2⟩ hr.1
    exact rayAngle_determines_outerShell_index hr0 hrR hs₁ hs₂ hRR hq₁.1.le hq₂.1.le hq₁.2 hdata
      r ⟨hrcI.1.le.trans hr.1.le, hr.2⟩ hgt
  refine hIoc.of_subset_closure (h₁.cont.mono (Icc_subset_Icc_left (hr0.trans hrcI.1).le))
    (h₂.cont.mono (Icc_subset_Icc_left (hr0.trans hrcI.1).le)) Ioc_subset_Icc_self ?_
  rw [closure_Ioc hrcI.2.ne]

/-- **Full outer-shell horizon 3D boundary rigidity (layer-stripping down to the waveguide
horizon `[rs, R]`):** For ANY two outer-shell Herglotz media `n₁, n₂` on `[rs, R]` (with
completely arbitrary interiors inside `[0, rs)`) whose outer-shell Clairaut rays satisfy
`rayAngle < π` and realize `radialBdryDist` on `(ρ(rs), ρ(R))`, equal 3D boundary distances on
`S²_R × S²_R` uniquely determine `n₁ = n₂` on the **ENTIRE** outer shell `[rs, R]` down to the
waveguide horizon `rs`—without pre-assuming `ρ(R)` or `ρ(rs)`! -/
theorem radial_outerShell_horizon_boundary_rigidity_3D {n₁ n₂ : ℝ → ℝ} {rs R : ℝ}
    (hr0 : 0 < rs) (hrR : rs < R)
    (h₁ : IsOuterShellHerglotzRadial n₁ rs R) (h₂ : IsOuterShellHerglotzRadial n₂ rs R)
    (hπ₁ : ∀ p ∈ Ioo (rho n₁ rs) (rho n₁ R), rayAngle n₁ R p < π)
    (hπ₂ : ∀ p ∈ Ioo (rho n₂ rs) (rho n₂ R), rayAngle n₂ R p < π)
    (hreal₁ : ∀ p ∈ Ioo (rho n₁ rs) (rho n₁ R),
      ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      angle x y = rayAngle n₁ R p → radialBdryDist n₁ R x y = rayTime n₁ R p)
    (hreal₂ : ∀ p ∈ Ioo (rho n₂ rs) (rho n₂ R),
      ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      angle x y = rayAngle n₂ R p → radialBdryDist n₂ R x y = rayTime n₂ R p)
    (hdist : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      radialBdryDist n₁ R x y = radialBdryDist n₂ R x y) :
    EqOn n₁ n₂ (Icc rs R) := by
  have hR : 0 < R := hr0.trans hrR
  -- Global outer-shell inverse `p_inv : Ioo 0 Θ → Ioo (ρ(rs)) (ρ(R))` with endpoint limits
  have hinv_build : ∀ {n : ℝ → ℝ}, IsOuterShellHerglotzRadial n rs R →
      (∀ p ∈ Ioo (rho n rs) (rho n R), rayAngle n R p < π) →
      ∃ Θ ∈ Ioc 0 π, ∃ pinv : ℝ → ℝ,
        (∀ p ∈ Ioo (rho n rs) (rho n R), rayAngle n R p ∈ Ioo 0 Θ) ∧
        (∀ θ ∈ Ioo 0 Θ, pinv θ ∈ Ioo (rho n rs) (rho n R) ∧ rayAngle n R (pinv θ) = θ) ∧
        (∀ p ∈ Ioo (rho n rs) (rho n R), pinv (rayAngle n R p) = p) ∧
        StrictAntiOn pinv (Ioo 0 Θ) ∧
        ContinuousOn pinv (Ioo 0 Θ) ∧
        Tendsto pinv (𝓝[>] 0) (𝓝 (rho n R)) ∧
        Tendsto pinv (𝓝[<] Θ) (𝓝 (rho n rs)) := by
    intro n hn hπ
    have hρlt := hn.rho_rstar_lt_rho_R hr0 hrR
    set S := rayAngle n R '' Ioo (rho n rs) (rho n R)
    have hS_ne : S.Nonempty := ⟨rayAngle n R ((rho n rs + rho n R) / 2),
      ⟨(rho n rs + rho n R) / 2, ⟨by linarith, by linarith⟩, rfl⟩⟩
    have hS_bdd : BddAbove S := ⟨π, by rintro _ ⟨p, hp, rfl⟩; exact (hπ p hp).le⟩
    set Θ := sSup S
    have hmaps : ∀ p ∈ Ioo (rho n rs) (rho n R), rayAngle n R p ∈ Ioo 0 Θ := by
      intro p hp
      refine ⟨(outerShell_rayData_props hr0 hrR hn hp).2, ?_⟩
      let q := (rho n rs + p) / 2
      have hqI : q ∈ Ioo (rho n rs) (rho n R) :=
        ⟨by dsimp only [q]; linarith [hp.1], by dsimp only [q]; linarith [hp.1, hp.2]⟩
      exact (hn.angle_strictAnti hqI hp (by dsimp only [q]; linarith [hp.1])).trans_le
        (le_csSup hS_bdd ⟨q, hqI, rfl⟩)
    have hΘ_mem : Θ ∈ Ioc 0 π := by
      have hmid : (rho n rs + rho n R) / 2 ∈ Ioo (rho n rs) (rho n R) :=
        ⟨by linarith, by linarith⟩
      exact ⟨(hmaps _ hmid).1.trans (hmaps _ hmid).2,
        csSup_le hS_ne (by rintro _ ⟨p, hp, rfl⟩; exact (hπ p hp).le)⟩
    have hsurj : ∀ θ ∈ Ioo 0 Θ, ∃ p ∈ Ioo (rho n rs) (rho n R), rayAngle n R p = θ := by
      intro θ hθ
      obtain ⟨_, ⟨a, haI, rfl⟩, ha_gt⟩ := exists_lt_of_lt_csSup hS_ne hθ.2
      have hevP : ∀ᶠ p in 𝓝[<] (rho n R), rayAngle n R p < θ :=
        hn.angle_tendsto_zero.eventually (Iio_mem_nhds hθ.1)
      obtain ⟨b, hb1, hb2⟩ := (hevP.and (Ioo_mem_nhdsLT haI.2)).exists
      have hsub : Icc a b ⊆ Ioo (rho n rs) (rho n R) := fun x hx =>
        ⟨haI.1.trans_le hx.1, hx.2.trans_lt hb2.2⟩
      obtain ⟨p, hpI, hpeq⟩ := intermediate_value_Icc' hb2.1.le (hn.angle_cont.mono hsub)
        ⟨hb1.le, ha_gt.le⟩
      exact ⟨p, hsub hpI, hpeq⟩
    let pinv : ℝ → ℝ := fun θ =>
      if hθ : θ ∈ Ioo 0 Θ then Classical.choose (hsurj θ hθ) else 0
    have hspec : ∀ θ ∈ Ioo 0 Θ, pinv θ ∈ Ioo (rho n rs) (rho n R) ∧ rayAngle n R (pinv θ) = θ := by
      intro θ hθ; dsimp only [pinv]; rw [dite_eq_left hθ]; exact Classical.choose_spec (hsurj θ hθ)
    have hleft : ∀ p ∈ Ioo (rho n rs) (rho n R), pinv (rayAngle n R p) = p := fun p hp =>
      hn.angle_strictAnti.injOn (hspec _ (hmaps p hp)).1 hp (hspec _ (hmaps p hp)).2
    have hanti : StrictAntiOn pinv (Ioo 0 Θ) := by
      intro θ₁ hθ₁ θ₂ hθ₂ hlt
      by_contra hle; push Not at hle
      have := hn.angle_strictAnti.antitoneOn (hspec θ₁ hθ₁).1 (hspec θ₂ hθ₂).1 hle
      rw [(hspec θ₁ hθ₁).2, (hspec θ₂ hθ₂).2] at this; linarith
    have hcont : ContinuousOn pinv (Ioo 0 Θ) := by
      intro θ hθ
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      set p := pinv θ; have hpI := (hspec θ hθ).1
      set p_lo := max ((rho n rs + p) / 2) (p - ε / 2)
      set p_hi := min ((p + rho n R) / 2) (p + ε / 2)
      have hp_loI : p_lo ∈ Ioo (rho n rs) (rho n R) :=
        ⟨lt_of_lt_of_le (by linarith [hpI.1]) (le_max_left _ _),
          max_lt (by linarith [hpI.1, hpI.2]) (by linarith [hpI.2])⟩
      have hp_hiI : p_hi ∈ Ioo (rho n rs) (rho n R) :=
        ⟨lt_min (by linarith [hpI.1, hpI.2]) (by linarith [hpI.1]),
          (min_le_left _ _).trans_lt (by linarith [hpI.2])⟩
      have hθ_hi : θ < rayAngle n R p_lo := by
        rw [← (hspec θ hθ).2]
        exact hn.angle_strictAnti hp_loI hpI (max_lt (by linarith [hpI.1]) (by linarith))
      have hθ_lo : rayAngle n R p_hi < θ := by
        rw [← (hspec θ hθ).2]
        exact hn.angle_strictAnti hpI hp_hiI (lt_min (by linarith [hpI.2]) (by linarith))
      refine ⟨min (rayAngle n R p_lo - θ) (θ - rayAngle n R p_hi),
        lt_min (sub_pos.2 hθ_hi) (sub_pos.2 hθ_lo), fun θ' hθ' hd => ?_⟩
      rw [Real.dist_eq, abs_lt] at hd ⊢
      have h1 : rayAngle n R p_hi < θ' := by
        linarith [min_le_right (rayAngle n R p_lo - θ) (θ - rayAngle n R p_hi)]
      have h2 : θ' < rayAngle n R p_lo := by
        linarith [min_le_left (rayAngle n R p_lo - θ) (θ - rayAngle n R p_hi)]
      have hlt1 : p_lo < pinv θ' := by
        rw [← hleft p_lo hp_loI]; exact hanti hθ' (hmaps p_lo hp_loI) h2
      have hlt2 : pinv θ' < p_hi := by
        rw [← hleft p_hi hp_hiI]; exact hanti (hmaps p_hi hp_hiI) hθ' h1
      exact ⟨by linarith [le_max_right ((rho n rs + p) / 2) (p - ε / 2)],
        by linarith [min_le_right ((p + rho n R) / 2) (p + ε / 2)]⟩
    have htend0 : Tendsto pinv (𝓝[>] 0) (𝓝 (rho n R)) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      set q := max ((rho n rs + rho n R) / 2) (rho n R - ε / 2)
      have hqI : q ∈ Ioo (rho n rs) (rho n R) :=
        ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
      refine ⟨rayAngle n R q, (hmaps q hqI).1, fun θ hθ0 hd => ?_⟩
      have hθ_lt : θ < rayAngle n R q := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hθ0] at hd; exact hd
      have hθI : θ ∈ Ioo 0 Θ := ⟨hθ0, hθ_lt.trans (hmaps q hqI).2⟩
      have hgt : q < pinv θ := by rw [← hleft q hqI]; exact hanti hθI (hmaps q hqI) hθ_lt
      have hlt : pinv θ < rho n R := (hspec θ hθI).1.2
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right ((rho n rs + rho n R) / 2) (rho n R - ε / 2)], by linarith⟩
    have htendΘ : Tendsto pinv (𝓝[<] Θ) (𝓝 (rho n rs)) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      set q := min ((rho n rs + rho n R) / 2) (rho n rs + ε / 2)
      have hqI : q ∈ Ioo (rho n rs) (rho n R) :=
        ⟨lt_min (by linarith) (by linarith), (min_le_left _ _).trans_lt (by linarith)⟩
      refine ⟨Θ - rayAngle n R q, sub_pos.2 (hmaps q hqI).2, fun θ hθlt hd => ?_⟩
      have hθ_gt : rayAngle n R q < θ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.2 hθlt)] at hd; linarith
      have hθI : θ ∈ Ioo 0 Θ := ⟨(hmaps q hqI).1.trans hθ_gt, hθlt⟩
      have hlt : pinv θ < q := by rw [← hleft q hqI]; exact hanti (hmaps q hqI) hθI hθ_gt
      have hgt : rho n rs < pinv θ := (hspec θ hθI).1.1
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith,
        by linarith [min_le_right ((rho n rs + rho n R) / 2) (rho n rs + ε / 2)]⟩
    exact ⟨Θ, hΘ_mem, pinv, hmaps, hspec, hleft, hanti, hcont, htend0, htendΘ⟩
  obtain ⟨Θ₁, hΘ₁, p₁, hmaps₁, hspec₁, hleft₁, hanti₁, hcont₁, hlim0₁, hlimΘ₁⟩ := hinv_build h₁ hπ₁
  obtain ⟨Θ₂, hΘ₂, p₂, hmaps₂, hspec₂, hleft₂, hanti₂, hcont₂, hlim0₂, hlimΘ₂⟩ := hinv_build h₂ hπ₂
  set Θ_m := min Θ₁ Θ₂
  have hΘm0 : 0 < Θ_m := lt_min hΘ₁.1 hΘ₂.1
  have hD_eq : ∀ θ ∈ Ioo 0 Θ_m, rayTime n₁ R (p₁ θ) = rayTime n₂ R (p₂ θ) := by
    intro θ hθ
    have hθ₁ : θ ∈ Ioo 0 Θ₁ := ⟨hθ.1, hθ.2.trans_le (min_le_left _ _)⟩
    have hθ₂ : θ ∈ Ioo 0 Θ₂ := ⟨hθ.1, hθ.2.trans_le (min_le_right _ _)⟩
    have hθπ : θ < π := hθ₁.2.trans_le hΘ₁.2
    let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) 1
    let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) 1
    have he₁ : ‖e₁‖ = 1 := by simp [e₁]
    have he₂ : ‖e₂‖ = 1 := by simp [e₂]
    have he₁₂ : inner ℝ e₁ e₂ = 0 := by simp [e₁, e₂, EuclideanSpace.inner_single_left]
    set x₀ := R • e₁
    set yθ := R • (Real.cos θ • e₁ + Real.sin θ • e₂)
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
      exact Real.injOn_cos ⟨angle_nonneg x₀ yθ, angle_le_pi x₀ yθ⟩ ⟨hθ.1.le, hθπ.le⟩ hcos
    have hxS : x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
      simpa [Metric.mem_sphere] using hx₀
    have hyS : yθ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
      simpa [Metric.mem_sphere] using hyθ
    have hd1 := hreal₁ (p₁ θ) (hspec₁ θ hθ₁).1 x₀ hxS yθ hyS (hang.trans (hspec₁ θ hθ₁).2.symm)
    have hd2 := hreal₂ (p₂ θ) (hspec₂ θ hθ₂).1 x₀ hxS yθ hyS (hang.trans (hspec₂ θ hθ₂).2.symm)
    rw [← hd1, ← hd2, hdist x₀ hxS yθ hyS]
  have hp_eq : ∀ θ ∈ Ioo 0 Θ_m, p₁ θ = p₂ θ := by
    intro θ hθ
    have hθ₁ : θ ∈ Ioo 0 Θ₁ := ⟨hθ.1, hθ.2.trans_le (min_le_left _ _)⟩
    have hθ₂ : θ ∈ Ioo 0 Θ₂ := ⟨hθ.1, hθ.2.trans_le (min_le_right _ _)⟩
    have hd1 := hasDerivAt_travelTime_of_benndorf_outerShell hr0 hrR h₁ hspec₁ hanti₁ hcont₁ hθ₁
    have hd2 := hasDerivAt_travelTime_of_benndorf_outerShell hr0 hrR h₂ hspec₂ hanti₂ hcont₂ hθ₂
    have hd2' : HasDerivAt (fun α => rayTime n₁ R (p₁ α)) (p₂ θ) θ :=
      hd2.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hθ.1 hθ.2)
        fun α hα => hD_eq α hα)
    exact hd1.unique hd2'
  have hRR : rho n₁ R = rho n₂ R := by
    have hlim₂' : Tendsto p₁ (𝓝[>] 0) (𝓝 (rho n₂ R)) :=
      hlim0₂.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hΘm0) fun θ hθ => (hp_eq θ hθ).symm)
    exact tendsto_nhds_unique hlim0₁ hlim₂'
  -- Whichever of `Θ₁, Θ₂` is smaller forces `ρ_other(rs) ≤ ρ_smaller(rs)`, closing `[rs, R]`!
  rcases le_total Θ₁ Θ₂ with h12 | h21
  · have hΘm_eq : Θ_m = Θ₁ := min_eq_left h12
    have hρ_le : rho n₂ rs ≤ rho n₁ rs := by
      refine ge_of_tendsto hlimΘ₁ ?_
      filter_upwards [Ioo_mem_nhdsLT hΘ₁.1] with θ hθ
      have hθm : θ ∈ Ioo 0 Θ_m := hΘm_eq.symm ▸ hθ
      rw [hp_eq θ hθm]
      exact (hspec₂ θ ⟨hθ.1, hθ.2.trans_le h12⟩).1.1.le
    have hdata : ∀ p ∈ Ioo (rho n₁ rs) (rho n₁ R), rayAngle n₁ R p = rayAngle n₂ R p := by
      intro p hp
      set θ := rayAngle n₁ R p
      have hθ₁ : θ ∈ Ioo 0 Θ₁ := hmaps₁ p hp
      have hθm : θ ∈ Ioo 0 Θ_m := hΘm_eq.symm ▸ hθ₁
      have h1 : p₂ θ = p := (hp_eq θ hθm).symm.trans (hleft₁ p hp)
      rw [← h1, (hspec₂ θ ⟨hθ₁.1, hθ₁.2.trans_le h12⟩).2]
    have hIoc : EqOn n₁ n₂ (Ioc rs R) := fun r hr =>
      rayAngle_determines_outerShell_index hr0 hrR h₁ h₂ hRR le_rfl hρ_le
        (h₁.rho_rstar_lt_rho_R hr0 hrR) hdata r ⟨hr.1.le, hr.2⟩
        (h₁.strictMono_shell hr0 hrR ⟨le_rfl, hrR.le⟩ ⟨hr.1.le, hr.2⟩ hr.1)
    refine hIoc.of_subset_closure (h₁.cont.mono (Icc_subset_Icc_left hr0.le))
      (h₂.cont.mono (Icc_subset_Icc_left hr0.le)) Ioc_subset_Icc_self ?_
    rw [closure_Ioc hrR.ne]
  · have hΘm_eq : Θ_m = Θ₂ := min_eq_right h21
    have hρ_le : rho n₁ rs ≤ rho n₂ rs := by
      refine ge_of_tendsto hlimΘ₂ ?_
      filter_upwards [Ioo_mem_nhdsLT hΘ₂.1] with θ hθ
      have hθm : θ ∈ Ioo 0 Θ_m := hΘm_eq.symm ▸ hθ
      rw [← hp_eq θ hθm]
      exact (hspec₁ θ ⟨hθ.1, hθ.2.trans_le h21⟩).1.1.le
    have hdata : ∀ p ∈ Ioo (rho n₂ rs) (rho n₂ R), rayAngle n₂ R p = rayAngle n₁ R p := by
      intro p hp
      set θ := rayAngle n₂ R p
      have hθ₂ : θ ∈ Ioo 0 Θ₂ := hmaps₂ p hp
      have hθm : θ ∈ Ioo 0 Θ_m := hΘm_eq.symm ▸ hθ₂
      have h1 : p₁ θ = p := (hp_eq θ hθm).trans (hleft₂ p hp)
      rw [← h1, (hspec₁ θ ⟨hθ₂.1, hθ₂.2.trans_le h21⟩).2]
    have hIoc : EqOn n₂ n₁ (Ioc rs R) := fun r hr =>
      rayAngle_determines_outerShell_index hr0 hrR h₂ h₁ hRR.symm le_rfl hρ_le
        (h₂.rho_rstar_lt_rho_R hr0 hrR) hdata r ⟨hr.1.le, hr.2⟩
        (h₂.strictMono_shell hr0 hrR ⟨le_rfl, hrR.le⟩ ⟨hr.1.le, hr.2⟩ hr.1)
    have hIcc : EqOn n₂ n₁ (Icc rs R) := by
      refine hIoc.of_subset_closure (h₂.cont.mono (Icc_subset_Icc_left hr0.le))
        (h₁.cont.mono (Icc_subset_Icc_left hr0.le)) Ioc_subset_Icc_self ?_
      rw [closure_Ioc hrR.ne]
    exact hIcc.symm

/-! ## Section 5: Exact 3D Gerver–Markushevich Sharp Waveguide Dichotomy on `B_3 ⊂ ℝ³` -/

/-- Exact outer-shell `rayAngle` formula for the waveguide family `wgN b` on `[exp 1, 3]`:
`rayAngle (wgN b) 3 p = 2 * arccos (p * exp 1 / 3)` for every `p ∈ (1, 3 * exp (-1))`. -/
theorem wgN_outerShell_rayAngle_eq {b : ℝ → ℝ}
    {p : ℝ} (hp : p ∈ Ioo (1 : ℝ) (3 * exp (-1))) :
    rayAngle (wgN b) 3 p = 2 * Real.arccos (p * exp 1 / 3) := by
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  have he_pos : 0 < exp 1 := exp_pos 1
  have he_inv : exp 1 * exp (-1) = 1 := by rw [Real.exp_neg]; field_simp [he_pos.ne']
  have hrp_gt_e : exp 1 < p * exp 1 := by nlinarith [hp.1, he_pos]
  have hrp_lt_3 : p * exp 1 < 3 := by
    have h1 := mul_lt_mul_of_pos_right hp.2 he_pos
    calc p * exp 1 < 3 * exp (-1) * exp 1 := h1
      _ = 3 * (exp 1 * exp (-1)) := by ring
      _ = 3 := by rw [he_inv, mul_one]
  set c := p * exp 1
  have hc0 : 0 < c := mul_pos hp0 he_pos
  have hρc : rho (wgN b) c = p := by
    rw [rho_wgN_gt hrp_gt_e]; dsimp only [c]; rw [mul_assoc, he_inv, mul_one]
  have hturn : turn (wgN b) 3 p = c := by
    unfold turn
    refine le_antisymm ?_ (le_csSup ⟨3, fun _ hr => hr.1.2⟩ ⟨⟨hc0.le, hrp_lt_3.le⟩, hρc.le⟩)
    refine csSup_le ⟨c, ⟨hc0.le, hrp_lt_3.le⟩, hρc.le⟩ fun r hr => ?_
    by_contra hgt; push Not at hgt
    have h1 : rho (wgN b) r = r * exp (-1) := rho_wgN_gt (hrp_gt_e.trans hgt)
    have h2 : p < r * exp (-1) := by
      calc p = c * exp (-1) := by dsimp only [c]; rw [mul_assoc, he_inv, mul_one]
        _ < r * exp (-1) := mul_lt_mul_of_pos_right hgt (exp_pos _)
    linarith [hr.2]
  have h3c : 1 < 3 / c := (one_lt_div hc0).2 hrp_lt_3
  have hsub_eq : ∫ r in Ioo c 3, 1 / (r * √(rho (wgN b) r ^ 2 - p ^ 2)) =
      (1 / p) * ∫ v in (1 : ℝ)..(3 / c), 1 / (v * √(v ^ 2 - 1)) := by
    have hcongr_oo : ∫ r in Ioo c 3, 1 / (r * √(rho (wgN b) r ^ 2 - p ^ 2)) =
        ∫ r in Ioo c 3, (1 / p) * ((1 / (c⁻¹ * r * √((c⁻¹ * r) ^ 2 - 1))) * c⁻¹) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      have hr_gt_e : exp 1 < r := hrp_gt_e.trans hr.1
      rw [rho_wgN_gt hr_gt_e]
      have hratio : r * exp (-1) = p * (c⁻¹ * r) := by
        dsimp only [c]; rw [mul_inv, ← Real.exp_neg]; field_simp [hp0.ne']
      have hsq : (r * exp (-1)) ^ 2 - p ^ 2 = p ^ 2 * ((c⁻¹ * r) ^ 2 - 1) := by
        rw [hratio]; ring
      rw [hsq, Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp0.le]
      field_simp [hc0.ne', hp0.ne']
    rw [hcongr_oo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hrp_lt_3.le,
      intervalIntegral.integral_const_mul]
    congr 1
    have hch := intervalIntegral.integral_comp_mul_left
      (f := fun v => 1 / (v * √(v ^ 2 - 1))) (a := c) (b := 3) (inv_ne_zero hc0.ne')
    simp only [inv_mul_cancel₀ hc0.ne', smul_eq_mul] at hch
    rw [intervalIntegral.integral_mul_const, mul_comm, hch, inv_inv,
      inv_mul_cancel_left₀ hc0.ne', div_eq_inv_mul]
  unfold rayAngle
  rw [hturn, hsub_eq, secK_integral_from_one h3c.le]
  have harg : 1 / (3 / c) = p * exp 1 / 3 := by dsimp only [c]; field_simp [hc0.ne']
  rw [harg, Real.arccos_eq_pi_div_two_sub_arcsin]
  dsimp only [c]
  field_simp [hp0.ne']

/-- Exact outer-shell `rayTime` formula for the waveguide family `wgN b` on `[exp 1, 3]`:
`rayTime (wgN b) 3 p = 2 * √((3 * exp (-1))² - p²)` for every `p ∈ (1, 3 * exp (-1))`. -/
theorem wgN_outerShell_rayTime_eq {b : ℝ → ℝ}
    {p : ℝ} (hp : p ∈ Ioo (1 : ℝ) (3 * exp (-1))) :
    rayTime (wgN b) 3 p = 2 * √((3 * exp (-1)) ^ 2 - p ^ 2) := by
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  have he_pos : 0 < exp 1 := exp_pos 1
  have he_inv : exp 1 * exp (-1) = 1 := by rw [Real.exp_neg]; field_simp [he_pos.ne']
  have hrp_gt_e : exp 1 < p * exp 1 := by nlinarith [hp.1, he_pos]
  have hrp_lt_3 : p * exp 1 < 3 := by
    calc p * exp 1 < 3 * exp (-1) * exp 1 := mul_lt_mul_of_pos_right hp.2 he_pos
      _ = 3 * (exp 1 * exp (-1)) := by ring
      _ = 3 := by rw [he_inv, mul_one]
  set c := p * exp 1
  have hc0 : 0 < c := mul_pos hp0 he_pos
  have hρc : rho (wgN b) c = p := by
    rw [rho_wgN_gt hrp_gt_e]; dsimp only [c]; rw [mul_assoc, he_inv, mul_one]
  have hturn : turn (wgN b) 3 p = c := by
    unfold turn
    refine le_antisymm ?_ (le_csSup ⟨3, fun _ hr => hr.1.2⟩ ⟨⟨hc0.le, hrp_lt_3.le⟩, hρc.le⟩)
    refine csSup_le ⟨c, ⟨hc0.le, hrp_lt_3.le⟩, hρc.le⟩ fun r hr => ?_
    by_contra hgt; push Not at hgt
    have h1 : rho (wgN b) r = r * exp (-1) := rho_wgN_gt (hrp_gt_e.trans hgt)
    have h2 : p < r * exp (-1) := by
      calc p = c * exp (-1) := by dsimp only [c]; rw [mul_assoc, he_inv, mul_one]
        _ < r * exp (-1) := mul_lt_mul_of_pos_right hgt (exp_pos _)
    linarith [hr.2]
  let F : ℝ → ℝ := fun r => √((r * exp (-1)) ^ 2 - p ^ 2)
  have hFc : ContinuousOn F (Icc c 3) := by unfold F; fun_prop
  have hFd : ∀ r ∈ Ioo c 3,
      HasDerivAt F ((r * exp (-1)) ^ 2 / (r * √((r * exp (-1)) ^ 2 - p ^ 2))) r := by
    intro r hr
    have hr0 : 0 < r := (mul_pos hp0 he_pos).trans hr.1
    have hre_gt : p < r * exp (-1) := by
      calc p = p * (exp 1 * exp (-1)) := by rw [he_inv, mul_one]
        _ = c * exp (-1) := by dsimp only [c]; ring
        _ < r * exp (-1) := mul_lt_mul_of_pos_right hr.1 (exp_pos _)
    have hsq_pos : 0 < (r * exp (-1)) ^ 2 - p ^ 2 := by nlinarith
    have h1 : HasDerivAt (fun s : ℝ => (s * exp (-1)) ^ 2 - p ^ 2)
        (2 * (r * exp (-1)) * exp (-1)) r := by
      have ha := ((hasDerivAt_id' r).mul_const (exp (-1))).pow 2
      have hb := ha.sub_const (p ^ 2)
      refine hb.congr_deriv ?_; ring
    have h2 := h1.sqrt hsq_pos.ne'
    refine h2.congr_deriv ?_
    have hrt_ne : √((r * exp (-1)) ^ 2 - p ^ 2) ≠ 0 := (Real.sqrt_pos.2 hsq_pos).ne'
    field_simp [hr0.ne', hrt_ne]
  have hF_int : IntervalIntegrable
      (fun r => (r * exp (-1)) ^ 2 / (r * √((r * exp (-1)) ^ 2 - p ^ 2))) volume c 3 := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hrp_lt_3.le).2 ?_
    exact intervalIntegral.integrableOn_deriv_of_nonneg hFc hFd fun r hr => by
      have hr0 : 0 < r := (mul_pos hp0 he_pos).trans hr.1
      positivity
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrp_lt_3.le hFc hFd hF_int
  have hFc_val : F c = 0 := by
    dsimp only [F, c]
    have : p * exp 1 * exp (-1) = p := by rw [mul_assoc, he_inv, mul_one]
    rw [this, sub_self, Real.sqrt_zero]
  unfold rayTime
  rw [hturn]
  have hcongr : ∫ r in Ioo c 3, rho (wgN b) r ^ 2 / (r * √(rho (wgN b) r ^ 2 - p ^ 2)) =
      ∫ r in Ioo c 3, (r * exp (-1)) ^ 2 / (r * √((r * exp (-1)) ^ 2 - p ^ 2)) :=
    setIntegral_congr_fun measurableSet_Ioo fun r hr => by rw [rho_wgN_gt (hrp_gt_e.trans hr.1)]
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hrp_lt_3.le,
    hftc, hFc_val, sub_zero]

/-- Every waveguide medium `wgN b` (`b` continuous, nonnegative on `[0, 1]`, `b 1 = 0`) satisfies
`IsOuterShellHerglotzRadial (wgN b) (exp 1) 3`, with `rayAngle < π` on `(1, 3 * exp (-1))` and
exact outer-shell realization `radialBdryDist (wgN b) 3 x y = rayTime (wgN b) 3 p` all the way
down to the waveguide horizon `rs = exp 1`! -/
theorem wgN_isOuterShellHerglotzRadial {b : ℝ → ℝ} (hbc : Continuous b) (hb1 : b 1 = 0)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t) :
    IsOuterShellHerglotzRadial (wgN b) (exp 1) 3 ∧
      (∀ p ∈ Ioo (rho (wgN b) (exp 1)) (rho (wgN b) 3), rayAngle (wgN b) 3 p < π) ∧
      (∀ p ∈ Ioo (rho (wgN b) (exp 1)) (rho (wgN b) 3),
        ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3,
        angle x y = rayAngle (wgN b) 3 p →
        radialBdryDist (wgN b) 3 x y = rayTime (wgN b) 3 p) := by
  have he_pos : 0 < exp 1 := exp_pos 1
  have he_inv : exp 1 * exp (-1) = 1 := by rw [Real.exp_neg]; field_simp [he_pos.ne']
  have hρe : rho (wgN b) (exp 1) = 1 := rho_wgN_e hb1
  have hρ3 : rho (wgN b) 3 = 3 * exp (-1) := rho_wgN_gt e_lt_three
  have hρ_on : ∀ r ∈ Icc (exp 1) 3, rho (wgN b) r = r * exp (-1) := fun r hr => by
    rcases eq_or_lt_of_le hr.1 with rfl | hlt
    · rw [hρe, he_inv]
    · exact rho_wgN_gt hlt
  have hshell : IsOuterShellHerglotzRadial (wgN b) (exp 1) 3 := {
    cont := (wgN_continuous hbc hb1).continuousOn
    nonneg := fun r _ => (wgN_pos hb r).le
    n_rstar_pos := wgN_pos hb (exp 1)
    exists_rho_deriv := ⟨fun _ => exp (-1), fun r hr => by
      have hd : HasDerivWithinAt (fun s : ℝ => s * exp (-1)) (exp (-1)) (Icc (exp 1) 3) r := by
        simpa using ((hasDerivAt_id' r).mul_const (exp (-1))).hasDerivWithinAt
      exact hd.congr hρ_on (hρ_on r hr), continuousOn_const, fun _ _ => exp_pos _⟩
    angle_strictAnti := by
      rw [hρe, hρ3]
      intro p₁ hp₁ p₂ hp₂ hlt
      rw [wgN_outerShell_rayAngle_eq hp₁, wgN_outerShell_rayAngle_eq hp₂]
      have harg_lt : p₁ * exp 1 / 3 < p₂ * exp 1 / 3 := by
        have := mul_lt_mul_of_pos_right hlt he_pos; linarith
      have ha1_lo : -1 ≤ p₁ * exp 1 / 3 := by
        have hp10 : 0 < p₁ := zero_lt_one.trans hp₁.1
        have : 0 ≤ p₁ * exp 1 / 3 := by positivity
        linarith
      have ha2_hi : p₂ * exp 1 / 3 ≤ 1 := by
        have := mul_lt_mul_of_pos_right hp₂.2 he_pos
        have : p₂ * exp 1 < 3 := by
          calc p₂ * exp 1 < 3 * exp (-1) * exp 1 := this
            _ = 3 * (exp 1 * exp (-1)) := by ring
            _ = 3 := by rw [he_inv, mul_one]
        linarith
      have harc := Real.arccos_lt_arccos ha1_lo harg_lt ha2_hi
      linarith
    angle_cont := by
      rw [hρe, hρ3]
      refine (Continuous.continuousOn (f := fun p => 2 * Real.arccos (p * exp 1 / 3))
        (by fun_prop)).congr fun p hp => wgN_outerShell_rayAngle_eq hp
    angle_tendsto_zero := by
      rw [hρ3]
      have hlim : Tendsto (fun p => 2 * Real.arccos (p * exp 1 / 3))
          (𝓝[<] (3 * exp (-1))) (𝓝 0) := by
        have h1 : Tendsto (fun p => 2 * Real.arccos (p * exp 1 / 3))
            (𝓝 (3 * exp (-1))) (𝓝 (2 * Real.arccos (3 * exp (-1) * exp 1 / 3))) :=
          (Continuous.continuousAt (by fun_prop)).tendsto
        have hval : 3 * exp (-1) * exp 1 / 3 = 1 := by
          rw [mul_assoc, mul_comm (exp (-1)) (exp 1), he_inv, mul_one, div_self three_ne_zero]
        rw [hval, Real.arccos_one, mul_zero] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      refine hlim.congr' ?_
      have h1lt : (1 : ℝ) < 3 * exp (-1) := by
        have := mul_lt_mul_of_pos_right e_lt_three (exp_pos (-1))
        rwa [he_inv] at this
      filter_upwards [Ioo_mem_nhdsLT h1lt] with p hp
      exact (wgN_outerShell_rayAngle_eq hp).symm
  }
  refine ⟨hshell, ?_, ?_⟩
  · intro p hp
    rw [hρe, hρ3] at hp
    rw [wgN_outerShell_rayAngle_eq hp]
    have hpos : 0 < p * exp 1 / 3 := by
      have : 0 < p := zero_lt_one.trans hp.1; positivity
    have harc : Real.arccos (p * exp 1 / 3) < π / 2 :=
      Real.arccos_lt_pi_div_two.2 hpos
    linarith
  · intro p hp x hx y hy hang
    rw [hρe, hρ3] at hp
    rw [radialBdryDist_wgN_eq hbc hb1 hb hx hy, hang, wgN_outerShell_rayAngle_eq hp,
      wgN_outerShell_rayTime_eq hp]
    have hle : 2 * Real.arccos (p * exp 1 / 3) ≤ 2 * Real.arccos (exp 1 / 3) := by
      have h1 : exp 1 / 3 ≤ p * exp 1 / 3 := by nlinarith [hp.1, he_pos]
      have h2 : p * exp 1 / 3 ≤ 1 := by
        have := mul_lt_mul_of_pos_right hp.2 he_pos
        have : p * exp 1 < 3 := by
          calc p * exp 1 < 3 * exp (-1) * exp 1 := this
            _ = 3 * (exp 1 * exp (-1)) := by ring
            _ = 3 := by rw [he_inv, mul_one]
        linarith
      linarith [Real.arccos_le_arccos h1]
    dsimp only [wgDistOfAngle]
    rw [ite_eq_left hle, mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arccos]
    have h3e_pos : 0 < 3 * exp (-1) := by positivity
    have hsq : (3 * exp (-1)) ^ 2 * (1 - (p * exp 1 / 3) ^ 2) = (3 * exp (-1)) ^ 2 - p ^ 2 := by
      have hprod : (3 * exp (-1)) * (p * exp 1 / 3) = p := by
        calc (3 * exp (-1)) * (p * exp 1 / 3) = p * (exp 1 * exp (-1)) := by ring
          _ = p := by rw [he_inv, mul_one]
      calc (3 * exp (-1)) ^ 2 * (1 - (p * exp 1 / 3) ^ 2)
          = (3 * exp (-1)) ^ 2 - ((3 * exp (-1)) * (p * exp 1 / 3)) ^ 2 := by ring
        _ = (3 * exp (-1)) ^ 2 - p ^ 2 := by rw [hprod]
    calc 2 * (3 * exp (-1)) * √(1 - (p * exp 1 / 3) ^ 2)
        = 2 * (√((3 * exp (-1)) ^ 2) * √(1 - (p * exp 1 / 3) ^ 2)) := by
          rw [Real.sqrt_sq h3e_pos.le, mul_assoc]
      _ = 2 * √((3 * exp (-1)) ^ 2 * (1 - (p * exp 1 / 3) ^ 2)) := by
          rw [← Real.sqrt_mul (sq_nonneg _)]
      _ = 2 * √((3 * exp (-1)) ^ 2 - p ^ 2) := by rw [hsq]

/-- **Exact 3D Gerver–Markushevich Sharp Waveguide Dichotomy on `B_3 ⊂ ℝ³`:**
1. **(Outer-Shell Uniqueness down to the waveguide horizon `[exp 1, 3]`):** ANY outer-shell
   Herglotz medium `n` on `[exp 1, 3]` (with arbitrary interior inside `[0, exp 1)`) whose
   outer-shell Clairaut rays have `rayAngle < π` and realize `radialBdryDist` and whose 3D
   boundary distances match `wgN wgB₁` on `S²_3 × S²_3` MUST satisfy `n r = exp (-1)` for every
   `r ∈ [exp 1, 3]`.
2. **(Interior Waveguide Non-Uniqueness inside `(1, exp 1)`):** Meanwhile `wgN wgB₁` and
   `wgN wgB₂` BOTH satisfy all outer-shell hypotheses above, agree identically on `[exp 1, 3]`,
   produce IDENTICAL 3D boundary distances `radialBdryDist` on ALL of `S²_3 × S²_3`, and are
   strictly distinct inside the low-velocity waveguide at `r = exp (1 / 4) ∈ (1, exp 1)`. -/
theorem gerver_markushevich_3D_sharp_dichotomy :
    (∀ n : ℝ → ℝ, IsOuterShellHerglotzRadial n (exp 1) 3 →
      (∀ p ∈ Ioo (rho n (exp 1)) (rho n 3), rayAngle n 3 p < π) →
      (∀ p ∈ Ioo (rho n (exp 1)) (rho n 3),
        ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3,
        angle x y = rayAngle n 3 p → radialBdryDist n 3 x y = rayTime n 3 p) →
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3,
        radialBdryDist n 3 x y = radialBdryDist (wgN wgB₁) 3 x y) →
      ∀ r ∈ Icc (exp 1) 3, n r = exp (-1)) ∧
    (IsOuterShellHerglotzRadial (wgN wgB₁) (exp 1) 3 ∧
      IsOuterShellHerglotzRadial (wgN wgB₂) (exp 1) 3 ∧
      wgN wgB₁ (exp (1 / 4)) ≠ wgN wgB₂ (exp (1 / 4)) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3,
        radialBdryDist (wgN wgB₁) 3 x y = radialBdryDist (wgN wgB₂) 3 x y)) := by
  have hb₁1 : wgB₁ 1 = 0 := by simp [wgB₁]
  have hb₂1 : wgB₂ 1 = 0 := by simp [wgB₂, wgB₁]
  have hbc₂ : Continuous wgB₂ := wgB₁_continuous.comp (continuous_const.sub continuous_id)
  have hb₂_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ wgB₂ t := fun t ht =>
    wgB₁_nonneg _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨hsh₁, hπ₁, hreal₁⟩ := wgN_isOuterShellHerglotzRadial wgB₁_continuous hb₁1 wgB₁_nonneg
  obtain ⟨hsh₂, -, -⟩ := wgN_isOuterShellHerglotzRadial hbc₂ hb₂1 hb₂_nn
  obtain ⟨-, -, -, -, hne, hdist12, -⟩ := waveguide_3D_boundary_distance_nonuniqueness
  refine ⟨fun n hn hπ hreal hdist r hr => ?_, hsh₁, hsh₂, hne, hdist12⟩
  have heq := radial_outerShell_horizon_boundary_rigidity_3D (exp_pos 1) e_lt_three
    hn hsh₁ hπ hπ₁ hreal hreal₁ hdist hr
  rw [heq, wgN_eq_exp_neg_one_of_ge_e hb₁1 hr.1]

end MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStripping3D
