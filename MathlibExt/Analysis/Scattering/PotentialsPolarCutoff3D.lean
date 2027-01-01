/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.PotentialsCutoff3D
public import MathlibExt.Analysis.Scattering.ScatKornPolarFeed3D

/-!
# Potentials of fields vanishing at `Σ₂` on the polar cap chart (rung 3e-density, (ii) + (iii))

On #1686's polar cap chart (region `{x > 0, ‖Ψ w‖ < r + η₂}`, bounded under N1's condition
`(r + η₂)² < s₀² + d² r²`), let `v` be `C¹` with `dsF v ∈ L²_F` and `x ‖v‖ ∈ L²_F`, vanishing at
the outer boundary `Σ₂ = {‖Ψ w‖ = r + η₂}` at a linear rate: `‖v‖ ≤ L · gap` on the region, with
`gap w = (r + η₂)² − ‖Ψ w‖²`. Then the class of `dsF v` lies in `potSpace F q`
(`polar_dsF_mem_potSpace`), so the extended transform kills it
(`polar_dsF_killed`, legacy: see its docstring).

Two cutoffs, applied in turn by `PotentialsCutoff3D`:
* (ii) at `x → 0`: `χₙ = β((n+1) x)`. The frame derivative is `V₀ x = x²`, `V_{1,2} x = 0`, so
  `|V χₙ| ≤ 2 sup|β'| x`, and the commutator is dominated by `x ‖v‖`.
* (iii) at `Σ₂`: `ψₘ = β((m+1) gap)`. `|V ψₘ| ≲ m` on the band `gap ≤ 2/(m+1)`, where
  `‖v‖ ≤ L gap ≤ 2L/(m+1)`: the commutator is bounded, on a set of finite measure once `x` is
  cut off.

Here `β(t) = smoothTransition (t − 1)`. The linear vanishing at `Σ₂` is a hypothesis: it holds
for a field `C¹` up to `Σ₂` that is zero there, but the trace argument for an `H¹` field is not
done here.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016))
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real Metric
open scoped ContDiff ENNReal
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.ScatKorn3D
open MathlibExt.Analysis.Scattering.PotentialsDensity3D
open MathlibExt.Analysis.Scattering.PotentialsCutoff3D
open MathlibExt.Analysis.Scattering.ScatKornPolarFeed3D (polar_region_bounded)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (xc ρc s₀ polarCapChart ρc_pos Form3D Ψ
  contDiff_xc contDiff_Ψ fderiv_xc)

namespace MathlibExt.Analysis.Scattering.PotentialsPolarCutoff3D

/-! ### The step function -/

/-- `β(t) = smoothTransition (t − 1)`: `0` for `t ≤ 1`, `1` for `t ≥ 2`. -/
def β (t : ℝ) : ℝ := Real.smoothTransition (t - 1)

theorem contDiff_β {n : ℕ∞} : ContDiff ℝ n β :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem β_nonneg (t : ℝ) : 0 ≤ β t := Real.smoothTransition.nonneg _

theorem β_le_one (t : ℝ) : β t ≤ 1 := Real.smoothTransition.le_one _

theorem abs_β_le (t : ℝ) : |β t| ≤ 1 := by
  rw [abs_of_nonneg (β_nonneg t)]; exact β_le_one t

theorem β_eq_one {t : ℝ} (ht : 2 ≤ t) : β t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem β_eq_zero {t : ℝ} (ht : t ≤ 1) : β t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem deriv_β_eq_zero_of_gt {t : ℝ} (ht : 2 < t) : deriv β t = 0 := by
  have h : β =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds ht] with s hs
    exact β_eq_one (le_of_lt hs)
  rw [h.deriv_eq, deriv_const]

theorem exists_deriv_β_le : ∃ C, 0 < C ∧ ∀ t, |deriv β t| ≤ C := by
  have hc : HasCompactSupport (deriv β) :=
    HasCompactSupport.intro (isCompact_Icc (a := 1) (b := 2)) fun t ht => by
      simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with h | h
      · have e : β =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds h] with s hs
          exact β_eq_zero (le_of_lt hs)
        rw [e.deriv_eq, deriv_const]
      · exact deriv_β_eq_zero_of_gt h
  obtain ⟨C, hC⟩ :=
    ((contDiff_β (n := 1)).continuous_deriv le_rfl).bounded_above_of_compact_support hc
  exact ⟨max C 1, by positivity, fun t => (hC t).trans (le_max_left _ _)⟩

/-- The cutoff `β((n+1) h)` of a `C¹` function `h`. -/
def cut (h : E3 → ℝ) (n : ℕ) (w : E3) : ℝ := β ((n + 1) * h w)

theorem contDiff_cut {h : E3 → ℝ} (hh : ContDiff ℝ 1 h) (n : ℕ) : ContDiff ℝ 1 (cut h n) :=
  contDiff_β.comp (contDiff_const.mul hh)

theorem fderiv_cut {h : E3 → ℝ} (hh : Differentiable ℝ h) (n : ℕ) (w a : E3) :
    fderiv ℝ (cut h n) w a = deriv β ((n + 1) * h w) * ((n + 1) * fderiv ℝ h w a) := by
  have h1 : HasFDerivAt (fun y => (n + 1 : ℝ) * h y) ((n + 1 : ℝ) • fderiv ℝ h w) w :=
    (hh w).hasFDerivAt.const_mul _
  have h2 := ((contDiff_β (n := 1)).differentiable one_ne_zero ((n + 1) * h w)).hasDerivAt
  rw [show cut h n = β ∘ fun y => (n + 1 : ℝ) * h y from rfl, (h2.comp_hasFDerivAt w h1).fderiv]
  simp [smul_eq_mul]

theorem abs_cut_le (h : E3 → ℝ) (n : ℕ) (w : E3) : |cut h n w| ≤ 1 := abs_β_le _

theorem cut_eventually_one {h : E3 → ℝ} {w : E3} (hw : 0 < h w) :
    ∀ᶠ n : ℕ in atTop, cut h n w = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / h w)
  filter_upwards [eventually_ge_atTop N] with n hn
  apply β_eq_one
  have : 2 / h w < n + 1 := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
  rw [div_lt_iff₀ hw] at this; linarith

theorem fderiv_cut_eventually_zero {h : E3 → ℝ} (hh : Differentiable ℝ h) {w : E3}
    (hw : 0 < h w) (a : E3) : ∀ᶠ n : ℕ in atTop, fderiv ℝ (cut h n) w a = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / h w)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [fderiv_cut hh, deriv_β_eq_zero_of_gt, zero_mul]
  have : 3 / h w < n + 1 := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
  rw [div_lt_iff₀ hw] at this; linarith

/-- Where `cut h n` is not zero, `(n+1) h > 1`. -/
theorem lt_of_cut_ne_zero {h : E3 → ℝ} {n : ℕ} {w : E3} (hw : cut h n w ≠ 0) :
    1 < (n + 1) * h w := by
  by_contra hc; exact hw (β_eq_zero (not_lt.1 hc))

/-- `|V (cut h n)| ≤ C (n+1) |V h|`, and it vanishes unless `(n+1) h ≤ 2`. -/
theorem abs_fderiv_cut_le {h : E3 → ℝ} (hh : Differentiable ℝ h) {C : ℝ}
    (hC : ∀ t, |deriv β t| ≤ C) (n : ℕ) (w a : E3) :
    |fderiv ℝ (cut h n) w a| ≤ C * ((n + 1) * |fderiv ℝ h w a|) ∧
      ((n + 1) * h w ≤ 2 ∨ fderiv ℝ (cut h n) w a = 0) := by
  rw [fderiv_cut hh, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
  refine ⟨mul_le_mul_of_nonneg_right (hC _) (by positivity), ?_⟩
  by_cases h2 : (n + 1) * h w ≤ 2
  · exact Or.inl h2
  · right; rw [deriv_β_eq_zero_of_gt (not_le.1 h2), zero_mul]

/-! ### The polar cap chart -/

variable {O : E3 ≃ₗᵢ[ℝ] E3} {rr d η η₂ : ℝ} {G : Form3D} {hs : 0 < s₀ rr d η}
  {hG : ThinCapDefs3D.SmoothMetric G}

/-- The gap to `Σ₂`: `(r + η₂)² − ‖Ψ w‖²`, positive on the region. -/
def gap (O : E3 ≃ₗᵢ[ℝ] E3) (rr d η η₂ : ℝ) (w : E3) : ℝ := (rr + η₂) ^ 2 - ‖Ψ O rr d η w‖ ^ 2

theorem contDiff_gap {n : ℕ∞} : ContDiff ℝ n (gap O rr d η η₂) :=
  contDiff_const.sub (contDiff_Ψ.norm_sq ℝ)

theorem gap_pos {w : E3}
    (hw : w ∈ (polarCapChart O rr d η η₂ G hs hG).region) : 0 < gap O rr d η η₂ w := by
  have h := hw.2
  have h0 := norm_nonneg (Ψ O rr d η w)
  simp only [gap]; nlinarith

theorem mem_region_of {w : E3} (hη : 0 ≤ rr + η₂) (hx : 0 < xc rr d η w)
    (hg : 0 < gap O rr d η η₂ w) : w ∈ (polarCapChart O rr d η η₂ G hs hG).region := by
  refine ⟨hx, ?_⟩
  simp only [gap] at hg
  exact lt_of_pow_lt_pow_left₀ 2 hη (by linarith)

/-- The frame derivative of `x`: `V₀ x = x²`, `V₁ x = V₂ x = 0`. -/
theorem fderiv_xc_frame (w : E3) (i : Fin 3) :
    fderiv ℝ (xc rr d η) w ((polarCapChart O rr d η η₂ G hs hG).frame w i) =
      if i = 0 then xc rr d η w ^ 2 else 0 := by
  rw [show (polarCapChart O rr d η η₂ G hs hG).frame w i =
    PolarCapScatChart3D.frame rr d η w i from rfl, fderiv_xc,
    PolarCapScatChart3D.frame_apply]
  by_cases hi : i = 0
  · subst hi
    simp only [PolarCapScatChart3D.scale, ite_true]
    field_simp [(ρc_pos hs w).ne']
  · simp [hi, Ne.symm hi]

/-- Points with `x > 0` and `‖Ψ w‖ ≤ r + η₂` lie in a ball (N1 with a slightly larger `η₂`). -/
theorem exists_bound_closed (hs : 0 < s₀ rr d η) (hd : 0 < d) (hr : 0 < rr) (hη₂ : 0 ≤ η₂)
    (hc : (rr + η₂) ^ 2 < s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2) :
    ∃ M, ∀ w, 0 < xc rr d η w → ‖Ψ O rr d η w‖ ≤ rr + η₂ → ‖w‖ ≤ M := by
  set S := √(s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2)
  have hS : rr + η₂ < S := Real.lt_sqrt_of_sq_lt hc
  set δ := (S - (rr + η₂)) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hc' : (rr + (η₂ + δ)) ^ 2 < s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2 := by
    have h1 : rr + (η₂ + δ) < S := by simp only [δ]; linarith
    have h2 : 0 ≤ rr + (η₂ + δ) := by linarith
    calc (rr + (η₂ + δ)) ^ 2 < S ^ 2 := pow_lt_pow_left₀ h1 h2 two_ne_zero
      _ = _ := Real.sq_sqrt (by positivity)
  obtain ⟨M, hM⟩ := polar_region_bounded (O := O) hs hd hr (by linarith) hc'
  exact ⟨M, fun w hx hn => hM w ⟨hx, by linarith⟩⟩

/-- A compact set on which `x > 0` has finite `μ_q` measure. -/
theorem measureF_lt_top_of_xc (q : ℝ) {K : Set E3} (hK : IsCompact K)
    (hKx : ∀ w ∈ K, 0 < xc rr d η w) :
    (polarCapChart O rr d η η₂ G hs hG).measureF q K < ⊤ := by
  set ch := polarCapChart O rr d η η₂ G hs hG
  have hcont : ContinuousOn (fun w => xc rr d η w ^ (2 * q - 4)) K :=
    (contDiff_xc (n := 0)).continuous.continuousOn.rpow_const fun w hw => Or.inl (hKx w hw).ne'
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  rw [ScatChart.measureF, withDensity_apply _ hK.measurableSet]
  calc ∫⁻ z in K, (ch.dens q z : ℝ≥0∞) ≤ ∫⁻ _z in K, ENNReal.ofReal C :=
        setLIntegral_mono measurable_const fun z hz => by
          have h1 := hC z hz
          rw [Real.norm_eq_abs] at h1
          simp only [ScatChart.dens]
          by_cases hzr : z ∈ ch.region
          · rw [indicator_of_mem hzr]
            exact ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal ((le_abs_self _).trans h1))
          · rw [indicator_of_notMem hzr, Real.toNNReal_zero, ENNReal.coe_zero]; exact zero_le
    _ = ENNReal.ofReal C * volume K := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-- **The cutoff at `Σ₂` (part (iii)).** Let `u` be `C¹` with `dsF u ∈ L²_F`, zero where `x < ε`,
and `‖u‖ ≤ L · gap` on the region. Then the class of `dsF u` is in `potSpace F q`. -/
theorem polar_sigma2_mem_potSpace (hd : 0 < d) (hr : 0 < rr) (hη₂ : 0 ≤ η₂)
    (hc : (rr + η₂) ^ 2 < s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2) (F q : ℝ) {u : E3 → Vec3C}
    (hu : ContDiff ℝ 1 u)
    (huL : MemLp ((polarCapChart O rr d η η₂ G hs hG).dsF F u) 2
      ((polarCapChart O rr d η η₂ G hs hG).measureF q))
    {ε : ℝ} (hε : 0 < ε) (hux : ∀ w, xc rr d η w < ε → u w = 0) {L : ℝ}
    (hgap : ∀ w ∈ (polarCapChart O rr d η η₂ G hs hG).region,
      ‖u w‖ ≤ L * gap O rr d η η₂ w) :
    huL.toLp _ ∈ (polarCapChart O rr d η η₂ G hs hG).potSpace F q := by
  set ch := polarCapChart O rr d η η₂ G hs hG with hch
  have hη : 0 ≤ rr + η₂ := by linarith
  have hgd : Differentiable ℝ (gap O rr d η η₂) := contDiff_gap.differentiable one_ne_zero
  obtain ⟨M, hM⟩ := exists_bound_closed (O := O) hs hd hr hη₂ hc
  obtain ⟨Cβ, hCβ0, hCβ⟩ := exists_deriv_β_le
  -- a bound on the frame derivatives of the gap
  have hcf : Continuous fun w => ∑ i, ‖fderiv ℝ (gap O rr d η η₂) w‖ * ‖ch.frame w i‖ :=
    continuous_finsetSum _ fun i _ => ((contDiff_gap (n := 2)).continuous_fderiv
      (by norm_num)).norm.mul (ch.contDiff_frame i).continuous.norm
  obtain ⟨Gq0, hGq⟩ := (isCompact_closedBall (0 : E3) M).exists_bound_of_continuousOn
    hcf.continuousOn
  set Gq := |Gq0|
  have hVg : ∀ w ∈ ch.region, ∀ i, |fderiv ℝ (gap O rr d η η₂) w (ch.frame w i)| ≤ Gq :=
    fun w hw i => by
      have hb := hGq w (mem_closedBall_zero_iff.2 (hM w hw.1 hw.2.le))
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)] at hb
      calc |fderiv ℝ (gap O rr d η η₂) w (ch.frame w i)|
          ≤ ‖fderiv ℝ (gap O rr d η η₂) w‖ * ‖ch.frame w i‖ := by
            rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ∑ i, ‖fderiv ℝ (gap O rr d η η₂) w‖ * ‖ch.frame w i‖ :=
            Finset.single_le_sum (f := fun i => ‖fderiv ℝ (gap O rr d η η₂) w‖ *
              ‖ch.frame w i‖) (fun i _ => by positivity) (Finset.mem_univ i)
        _ ≤ Gq := hb.trans (le_abs_self _)
  -- the sets
  set Kε : Set E3 := {w | ε ≤ xc rr d η w ∧ ‖Ψ O rr d η w‖ ≤ rr + η₂} with hKε
  have hKεc : IsClosed Kε := (isClosed_le continuous_const (contDiff_xc (n := 0)).continuous).inter
    (isClosed_le (contDiff_Ψ (n := 0)).continuous.norm continuous_const)
  have hKεk : IsCompact Kε := Metric.isCompact_of_isClosed_isBounded hKεc
    ((isBounded_closedBall (x := (0 : E3)) (r := M)).subset fun w hw =>
      mem_closedBall_zero_iff.2 (hM w (hε.trans_le hw.1) hw.2))
  have hμ : ch.measureF q Kε < ⊤ := measureF_lt_top_of_xc q hKεk fun w hw => hε.trans_le hw.1
  set D : E3 → ℝ := Kε.indicator fun _ => 2 * Cβ * Gq * |L| with hD
  have hDL : MemLp D 2 (ch.measureF q) :=
    memLp_indicator_const 2 hKεc.measurableSet.nullMeasurableSet _ (Or.inr hμ.ne)
  have hD0 : ∀ w, 0 ≤ D w := fun w =>
    indicator_nonneg (fun _ _ => by positivity) w
  refine dsF_mem_potSpace_of_cutoff ch F q hu.contDiffOn huL (cut (gap O rr d η η₂))
    (fun m => (contDiff_cut contDiff_gap m).contDiffOn) ?_ ?_
    (fun m z _ => abs_cut_le _ m z) ?_ hDL ?_ ?_
  · -- compact support
    intro m
    refine HasCompactSupport.intro (K := Kε ∩ {w | 1 / (m + 1) ≤ gap O rr d η η₂ w})
      (hKεk.inter_right (isClosed_le continuous_const (contDiff_gap (n := 0)).continuous))
      fun w hw => ?_
    by_contra hne
    apply hw
    have h1 : cut (gap O rr d η η₂) m w ≠ 0 := fun h => hne (by simp [h])
    have h2 : u w ≠ 0 := fun h => hne (by simp [h])
    have hg := lt_of_cut_ne_zero h1
    have hx : ε ≤ xc rr d η w := not_lt.1 fun h => h2 (hux w h)
    have hgp : 0 < gap O rr d η η₂ w := by
      by_contra h; nlinarith [not_lt.1 h]
    refine ⟨⟨hx, (mem_region_of (G := G) (hs := hs) (hG := hG) hη (hε.trans_le hx) hgp).2.le⟩,
      ?_⟩
    change 1 / ((m : ℝ) + 1) ≤ _
    rw [div_le_iff₀ (by positivity)]; linarith
  · -- support in the region
    intro m
    have hsub : Function.support (fun y => (cut (gap O rr d η η₂) m y : ℂ) • u y) ⊆
        {w | ε ≤ xc rr d η w ∧ 1 / ((m : ℝ) + 1) ≤ gap O rr d η η₂ w} := fun w hw => by
      have h1 : cut (gap O rr d η η₂) m w ≠ 0 := fun h => hw (by simp [h])
      have h2 : u w ≠ 0 := fun h => hw (by simp [h])
      refine ⟨not_lt.1 fun h => h2 (hux w h), ?_⟩
      have hg := lt_of_cut_ne_zero h1
      change 1 / ((m : ℝ) + 1) ≤ _
      rw [div_le_iff₀ (by positivity)]; linarith
    exact (closure_minimal hsub ((isClosed_le continuous_const
      (contDiff_xc (n := 0)).continuous).inter (isClosed_le continuous_const
        (contDiff_gap (n := 0)).continuous))).trans fun w hw =>
      mem_region_of hη (hε.trans_le hw.1) (lt_of_lt_of_le (by positivity) hw.2)
  · -- the cutoffs tend to one
    intro z hz
    exact tendsto_const_nhds.congr'
      ((cut_eventually_one (gap_pos (hs := hs) hz)).mono fun _ h => h.symm)
  · -- the commutator bound
    intro m w hw i
    by_cases hx : xc rr d η w < ε
    · rw [hux w hx, norm_zero, mul_zero]; exact hD0 w
    have hwK : w ∈ Kε := ⟨not_lt.1 hx, hw.2.le⟩
    rw [hD, indicator_of_mem hwK]
    obtain ⟨h1, h2⟩ := abs_fderiv_cut_le hgd hCβ m w (ch.frame w i)
    rcases h2 with h2 | h2
    · have hg0 := gap_pos (G := G) (hs := hs) (hG := hG) hw
      have hu' := (hgap w hw).trans (mul_le_mul_of_nonneg_right (le_abs_self L) hg0.le)
      have hV := h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hVg w hw i)
        (by positivity)) hCβ0.le)
      calc |fderiv ℝ (cut (gap O rr d η η₂) m) w (ch.frame w i)| * ‖u w‖
          ≤ (Cβ * ((m + 1) * Gq)) * (|L| * gap O rr d η η₂ w) :=
            mul_le_mul hV hu' (norm_nonneg _) (by positivity)
        _ = Cβ * Gq * |L| * ((m + 1) * gap O rr d η η₂ w) := by ring
        _ ≤ Cβ * Gq * |L| * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 * Cβ * Gq * |L| := by ring
    · rw [h2, abs_zero, zero_mul]; positivity
  · -- the commutators tend to zero
    intro z hz i
    refine tendsto_const_nhds.congr' ((fderiv_cut_eventually_zero hgd (gap_pos (hs := hs) hz)
      (ch.frame z i)).mono fun n h => ?_)
    simp only [h, zero_mul]

/-- **Potentials of fields vanishing at `Σ₂` (3e-density, parts (ii) + (iii)).** On the polar
cap chart under N1's condition, let `v` be `C¹` with `dsF v ∈ L²_F` and `x ‖v‖ ∈ L²_F`, and
`‖v‖ ≤ L · gap` on the region. Then the class of `dsF v` lies in `potSpace F q`. -/
theorem polar_dsF_mem_potSpace (hd : 0 < d) (hr : 0 < rr) (hη₂ : 0 ≤ η₂)
    (hc : (rr + η₂) ^ 2 < s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2) (F q : ℝ) {v : E3 → Vec3C}
    (hv : ContDiff ℝ 1 v)
    (hvL : MemLp ((polarCapChart O rr d η η₂ G hs hG).dsF F v) 2
      ((polarCapChart O rr d η η₂ G hs hG).measureF q))
    (hxv : MemLp (fun w => xc rr d η w * ‖v w‖) 2
      ((polarCapChart O rr d η η₂ G hs hG).measureF q)) {L : ℝ}
    (hgap : ∀ w ∈ (polarCapChart O rr d η η₂ G hs hG).region,
      ‖v w‖ ≤ L * gap O rr d η η₂ w) :
    hvL.toLp _ ∈ (polarCapChart O rr d η η₂ G hs hG).potSpace F q := by
  set ch := polarCapChart O rr d η η₂ G hs hG with hch
  have hxd : Differentiable ℝ (xc rr d η) := contDiff_xc.differentiable one_ne_zero
  obtain ⟨Cβ, hCβ0, hCβ⟩ := exists_deriv_β_le
  -- the frame derivatives of the x-cutoff
  have hV : ∀ n, ∀ w ∈ ch.region, ∀ i,
      |fderiv ℝ (cut (xc rr d η) n) w (ch.frame w i)| ≤ 2 * Cβ * xc rr d η w := by
    intro n w hw i
    have hx : 0 < xc rr d η w := hw.1
    obtain ⟨h1, h2⟩ := abs_fderiv_cut_le hxd hCβ n w (ch.frame w i)
    rcases h2 with h2 | h2
    · refine h1.trans ?_
      rw [fderiv_xc_frame]
      split_ifs
      · rw [abs_of_nonneg (sq_nonneg _)]
        calc Cβ * ((n + 1) * xc rr d η w ^ 2) = Cβ * xc rr d η w * ((n + 1) * xc rr d η w) := by
              ring
          _ ≤ Cβ * xc rr d η w * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 2 * Cβ * xc rr d η w := by ring
      · simp only [abs_zero, mul_zero]; positivity
    · rw [h2, abs_zero]; positivity
  set χ := cut (xc rr d η) with hχdef
  have hwd : ∀ n, ContDiff ℝ 1 fun y => (χ n y : ℂ) • v y := fun n =>
    (Complex.ofRealCLM.contDiff.comp (contDiff_cut contDiff_xc n)).smul hv
  have hmem : ∀ n, MemLp (ch.dsF F fun y => (χ n y : ℂ) • v y) 2 (ch.measureF q) := by
    intro n
    refine MemLp.of_le ((hvL.norm.add (hxv.const_mul (18 * Cβ))))
      (aestronglyMeasurable_of_continuousOn ch q (continuousOn_dsF ch F (hwd n))) ?_
    filter_upwards [ae_mem_region ch q] with w hw
    have hb := norm_dsF_smul_le ch F hw
      ((contDiff_cut (contDiff_xc (r := rr) (d := d) (η := η)) n).differentiable one_ne_zero w)
      (hv.differentiable one_ne_zero w)
    have hs3 : (∑ i, |fderiv ℝ (χ n) w (ch.frame w i)|) ≤ 3 * (2 * Cβ * xc rr d η w) := by
      simp only [Fin.sum_univ_three]
      linarith [hV n w hw 0, hV n w hw 1, hV n w hw 2]
    have hx : 0 < xc rr d η w := hw.1
    rw [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖ch.dsF F (fun y => (χ n y : ℂ) • v y) w‖
        ≤ |χ n w| * ‖ch.dsF F v w‖ + 3 * ((∑ i, |fderiv ℝ (χ n) w (ch.frame w i)|) * ‖v w‖) := hb
      _ ≤ 1 * ‖ch.dsF F v w‖ + 3 * ((3 * (2 * Cβ * xc rr d η w)) * ‖v w‖) := by
          gcongr; exact abs_cut_le _ n w
      _ = ‖ch.dsF F v w‖ + 18 * Cβ * (xc rr d η w * ‖v w‖) := by ring
  refine mem_potSpace_of_cutoff ch F q hv.contDiffOn hvL χ
    (fun n => (contDiff_cut contDiff_xc n).contDiffOn) hmem (fun n => ?_)
    (fun n z _ => abs_cut_le _ n z)
    (fun z hz => tendsto_const_nhds.congr' ((cut_eventually_one hz.1).mono fun _ h => h.symm))
    (hxv.const_mul (2 * Cβ)) (fun n w hw i => ?_) (fun z hz i => ?_)
  · -- the inner cutoff at `Σ₂`
    refine polar_sigma2_mem_potSpace hd hr hη₂ hc F q (hwd n) (hmem n)
      (ε := 1 / ((n : ℝ) + 1)) (by positivity) (fun w hw => ?_) (L := L) fun w hw => ?_
    · have h0 : χ n w = 0 := by
        apply β_eq_zero
        rw [lt_div_iff₀ (by positivity)] at hw; linarith
      simp [h0]
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      calc |χ n w| * ‖v w‖ ≤ 1 * ‖v w‖ :=
            mul_le_mul_of_nonneg_right (abs_cut_le _ n w) (norm_nonneg _)
        _ ≤ L * gap O rr d η η₂ w := by rw [one_mul]; exact hgap w hw
  · -- the commutator bound
    have hx : 0 < xc rr d η w := hw.1
    calc |fderiv ℝ (χ n) w (ch.frame w i)| * ‖v w‖ ≤ (2 * Cβ * xc rr d η w) * ‖v w‖ :=
          mul_le_mul_of_nonneg_right (hV n w hw i) (norm_nonneg _)
      _ = 2 * Cβ * (xc rr d η w * ‖v w‖) := by ring
  · -- the commutators tend to zero
    refine tendsto_const_nhds.congr' ((fderiv_cut_eventually_zero hxd hz.1
      (ch.frame z i)).mono fun n h => ?_)
    change (0 : ℝ) = fderiv ℝ (cut (xc rr d η) n) z (ch.frame z i) * ‖v z‖
    rw [h, zero_mul]

/-- **The extended transform kills these potentials.** Under the hypotheses of
`PotentialsKilled3D.potSpace_killed` on the polar cap chart, `I` vanishes on the class of
`dsF v` for every `v` as in `polar_dsF_mem_potSpace`.

*Legacy.* `hgeo : fam.IsGeodesic` asks for the frame geodesic equation at all times and for every
launch. On a polar cap chart that cannot hold together with `LocalInjectivity3D.Launch`
(`TrueFamNoGoWitness3D.no_geodesicOn_launch`), so this theorem does not reach the families of the
tensor-rigidity headline. Those go through `LocalInjectivity3D.BF_dsF_eq_zero_on` and the
`χ`-guarded `NormalKernelCoV` instead. -/
theorem polar_dsF_killed (hd : 0 < d) (hr : 0 < rr) (hη₂ : 0 ≤ η₂)
    (hc : (rr + η₂) ^ 2 < s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2)
    {fam : CurveFamily (polarCapChart O rr d η η₂ G hs hG)} (hgeo : fam.IsGeodesic) (F q : ℝ)
    (hesc : ∀ K : Set E3, IsCompact K → K ⊆ (polarCapChart O rr d η η₂ G hs hG).region →
      ∀ z lam θ, ∃ T, ∀ t, T < |t| → fam.γ z lam θ t ∉ K)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (I : (polarCapChart O rr d η η₂ G hs hG).L2F q →L[ℂ] Y)
    (hI : ∀ v, (polarCapChart O rr d η η₂ G hs hG).IsTestField v →
      ∀ f : (polarCapChart O rr d η η₂ G hs hG).L2F q,
      (f : E3 → Sym6) =ᵐ[(polarCapChart O rr d η η₂ G hs hG).measureF q]
        (polarCapChart O rr d η η₂ G hs hG).dsF F v →
      (∀ z lam θ, fam.BF F ((polarCapChart O rr d η η₂ G hs hG).dsF F v) z lam θ = 0) →
        I f = 0)
    {v : E3 → Vec3C} (hv : ContDiff ℝ 1 v)
    (hvL : MemLp ((polarCapChart O rr d η η₂ G hs hG).dsF F v) 2
      ((polarCapChart O rr d η η₂ G hs hG).measureF q))
    (hxv : MemLp (fun w => xc rr d η w * ‖v w‖) 2
      ((polarCapChart O rr d η η₂ G hs hG).measureF q)) {L : ℝ}
    (hgap : ∀ w ∈ (polarCapChart O rr d η η₂ G hs hG).region,
      ‖v w‖ ≤ L * gap O rr d η η₂ w) :
    I (hvL.toLp _) = 0 :=
  PotentialsKilled3D.potSpace_killed fam hgeo F q hesc I hI
    (polar_dsF_mem_potSpace hd hr hη₂ hc F q hv hvL hxv hgap)

end MathlibExt.Analysis.Scattering.PotentialsPolarCutoff3D
