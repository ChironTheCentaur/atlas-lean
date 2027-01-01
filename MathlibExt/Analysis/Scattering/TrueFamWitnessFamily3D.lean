/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.TrueFamFamilyCore3D
public import MathlibExt.Analysis.Scattering.TrueFamMiss3D

/-!
# A family meeting the restated `TrueFam` on the witness chart (5d step 6)

On `c40 = chart₁ (1/40)` every launch `(z, λ, θ)` with `x(z) ≠ 0` runs along the straight line
`ℓ(s) = Ψ z + s DΨ_z(Σ launch_i V_i(z))`, pulled back by `Φ = Ψ⁻¹` and reparametrised by a clamp
`σ = clamp a b δ` (`TrueFamFamilyCore3D`); a launch with `x(z) = 0` stays at `z` (the frame vanishes
there). The clamp data `(a, b, δ)` (`ClampData`) keep the line in `capH ∩ {x ≠ 0}`, and for
`|λ| < 1/2` they make `[a, b]` the times of the closed ball `‖ℓ‖ ≤ 11/10` (by the miss condition
`TrueFamMiss3D.miss40`), so the curve is in the region only at times where `σ = id`.

Route: `HANDOFF_FAMILY.md` (herglotz-d1/t3-scat-4f/5d/step6). No mathematical novelty is claimed.
-/

@[expose] public section

open Set Filter Topology Real

noncomputable section

namespace MathlibExt.Analysis.Scattering.TrueFamWitnessFamily3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D
open MathlibExt.Analysis.Scattering.LocalInjectivity3D
open MathlibExt.Analysis.Scattering.TensorChartClassWitness3D
open MathlibExt.Analysis.Scattering.TrueFamNoGoWitness3D (c40 hs40 s₀_40 law40 cov40
  surj_fderiv_Ψ c40_ch)
open MathlibExt.Analysis.Scattering.TrueFamFamilyCore3D
open MathlibExt.Analysis.Scattering.TrueFamMiss3D (R40 miss40 capH_of_shell40 x₀_O₁)
open MathlibExt.Analysis.Scattering.CapToEuclid3D (capH isOpen_capH isInvPair_cap IsInvPair)

/-! ## The launch line -/

/-- The box launch velocity `Σ (λ, cos θ, sin θ)_i V_i(z)`. -/
def launchW (z : E3) (lam θ : ℝ) : E3 :=
  ∑ i, (WithLp.toLp 2 ![lam, Real.cos θ, Real.sin θ] : E3) i • frame 1 (1 / 5) (1 / 40) z i

/-- Its Euclidean image `u = DΨ_z W`. -/
def uvec (z : E3) (lam θ : ℝ) : E3 := fderiv ℝ (Ψ O₁ 1 (1 / 5) (1 / 40)) z (launchW z lam θ)

/-- The straight line `ℓ(s) = Ψ z + s u`. -/
def lline (z : E3) (lam θ s : ℝ) : E3 := Ψ O₁ 1 (1 / 5) (1 / 40) z + s • uvec z lam θ

lemma lline_zero (z : E3) (lam θ : ℝ) : lline z lam θ 0 = Ψ O₁ 1 (1 / 5) (1 / 40) z := by
  simp [lline]

lemma hasDerivAt_lline (z : E3) (lam θ s : ℝ) :
    HasDerivAt (lline z lam θ) (uvec z lam θ) s := by
  have := ((hasDerivAt_id s).smul_const (uvec z lam θ)).const_add (Ψ O₁ 1 (1 / 5) (1 / 40) z)
  rw [one_smul] at this; exact this

lemma continuous_lline (z : E3) (lam θ : ℝ) : Continuous (lline z lam θ) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_lline z lam θ s).continuousAt

/-- The set where the frame is usable: `capH ∩ {x ∘ Φ ≠ 0}`. -/
def good : Set E3 :=
  {q | q ∈ capH O₁ 1 (1 / 5) ∧ xc 1 (1 / 5) (1 / 40) (Φ O₁ 1 (1 / 5) (1 / 40) q) ≠ 0}

lemma isOpen_good : IsOpen good := by
  have hc : ContinuousOn (fun q => xc 1 (1 / 5) (1 / 40) (Φ O₁ 1 (1 / 5) (1 / 40) q))
      (capH O₁ 1 (1 / 5)) :=
    (contDiff_xc (n := 0)).continuous.comp_continuousOn (isInvPair_cap hs40).smooth_inv.continuousOn
  exact hc.isOpen_inter_preimage isOpen_capH isOpen_ne

/-- The witness region. -/
abbrev reg40 : Set E3 := c40.ch.region

lemma mem_reg40 {w : E3} : w ∈ reg40 ↔
    0 < xc 1 (1 / 5) (1 / 40) w ∧ ‖Ψ O₁ 1 (1 / 5) (1 / 40) w‖ < R40 := Iff.rfl

/-- Points `Φ q` with `‖q‖ ≥ 11/10` are not in the region. -/
lemma not_mem_reg40_of_norm {q : E3} (hq : q ∈ capH O₁ 1 (1 / 5)) (hn : R40 ≤ ‖q‖) :
    Φ O₁ 1 (1 / 5) (1 / 40) q ∉ reg40 := by
  rw [mem_reg40, (isInvPair_cap hs40).right q hq]
  exact fun h => absurd h.2 (not_lt.2 hn)

/-! ## The clamp data -/

/-- Clamp data for a launch: the clamped line stays in `good`, and for `|λ| < 1/2` it is outside the
region at clamped times (`σ t ∉ (a, b)`). -/
structure ClampData (z : E3) (lam θ a b δ : ℝ) : Prop where
  ha : a ≤ 0
  hb : 0 ≤ b
  hδ : 0 < δ
  hgood : ∀ s ∈ Icc (a - 2 * δ) (b + 2 * δ), lline z lam θ s ∈ good
  hout : |lam| < 1 / 2 → ∀ s ∈ Icc (a - 2 * δ) (b + 2 * δ), s ∉ Ioo a b →
    Φ O₁ 1 (1 / 5) (1 / 40) (lline z lam θ s) ∉ reg40

lemma exists_delta {U : Set ℝ} (hU : IsOpen U) {c : ℝ} (hc : c ∈ U) :
    ∃ ε > 0, Icc (c - ε) (c + ε) ⊆ U := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU c hc
  refine ⟨ε / 2, by positivity, fun s hs => hb ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hs.1, hs.2]

lemma mem_good_zero {z : E3} (hx : xc 1 (1 / 5) (1 / 40) z ≠ 0) (lam θ : ℝ) :
    lline z lam θ 0 ∈ good := by
  rw [lline_zero]
  exact ⟨CapToEuclid3D.Ψ_mem_capH hs40 z, by rw [(isInvPair_cap hs40).left]; exact hx⟩

lemma xc_Φ_eq {q : E3} (hq : q ∈ capH O₁ 1 (1 / 5)) :
    xc 1 (1 / 5) (1 / 40) (Φ O₁ 1 (1 / 5) (1 / 40) q) = ‖q + (1 / 5 : ℝ) • x₀ O₁ 1‖ - 47 / 40 := by
  rw [xc_eq (O := O₁) hs40, (isInvPair_cap hs40).right q hq]; norm_num; ring

/-- Launches that need no ball: a tiny clamp (`a = b = 0`). -/
lemma exists_clampData_tiny {z : E3} {lam θ : ℝ} (hx : xc 1 (1 / 5) (1 / 40) z ≠ 0)
    (hnot : |lam| < 1 / 2 → xc 1 (1 / 5) (1 / 40) z < 0 ∨ R40 < ‖Ψ O₁ 1 (1 / 5) (1 / 40) z‖) :
    ∃ a b δ, ClampData z lam θ a b δ := by
  -- an open set of times around `0` where the line is good (and off the region if needed)
  obtain ⟨U, hU, h0, hUg, hUr⟩ : ∃ U : Set ℝ, IsOpen U ∧ (0 : ℝ) ∈ U ∧
      (∀ s ∈ U, lline z lam θ s ∈ good) ∧
      (|lam| < 1 / 2 → ∀ s ∈ U, Φ O₁ 1 (1 / 5) (1 / 40) (lline z lam θ s) ∉ reg40) := by
    by_cases hl : |lam| < 1 / 2
    · rcases hnot hl with hneg | hfar
      · -- inside the inner ball: `x ∘ Φ < 0`
        have hc : ContinuousOn (fun q => xc 1 (1 / 5) (1 / 40) (Φ O₁ 1 (1 / 5) (1 / 40) q))
            (capH O₁ 1 (1 / 5)) :=
          (contDiff_xc (n := 0)).continuous.comp_continuousOn
            (isInvPair_cap hs40).smooth_inv.continuousOn
        have hV := hc.isOpen_inter_preimage isOpen_capH (isOpen_gt' (0 : ℝ))
        refine ⟨lline z lam θ ⁻¹' (capH O₁ 1 (1 / 5) ∩ _), hV.preimage (continuous_lline _ _ _),
          ?_, fun s hs => ⟨hs.1, (show _ < (0 : ℝ) from hs.2).ne⟩, fun _ s hs hr => ?_⟩
        · refine ⟨(mem_good_zero hx lam θ).1, ?_⟩
          change xc 1 (1 / 5) (1 / 40) (Φ O₁ 1 (1 / 5) (1 / 40) (lline z lam θ 0)) < 0
          rw [lline_zero, (isInvPair_cap hs40).left]; exact hneg
        · exact absurd (mem_reg40.1 hr).1 (not_lt.2 (show _ < (0 : ℝ) from hs.2).le)
      · -- outside the closed ball
        refine ⟨lline z lam θ ⁻¹' (good ∩ {q | R40 < ‖q‖}),
          (isOpen_good.inter (isOpen_lt continuous_const continuous_norm)).preimage
            (continuous_lline _ _ _), ⟨mem_good_zero hx lam θ, ?_⟩, fun s hs => hs.1,
          fun _ s hs => not_mem_reg40_of_norm hs.1.1 hs.2.le⟩
        change R40 < ‖lline z lam θ 0‖
        rw [lline_zero]; exact hfar
    · exact ⟨lline z lam θ ⁻¹' good, isOpen_good.preimage (continuous_lline _ _ _),
        mem_good_zero hx lam θ, fun s hs => hs, fun h => absurd h hl⟩
  obtain ⟨ε, hε, hsub⟩ := exists_delta hU h0
  refine ⟨0, 0, ε / 2, le_rfl, le_rfl, by positivity, fun s hs => hUg s (hsub ?_),
    fun hl s hs _ => hUr hl s (hsub ?_)⟩ <;>
  · constructor <;> linarith [hs.1, hs.2]

/-- Launches from the closed cap with `|λ| < 1/2`: `[a, b]` = the times of the closed ball. -/
lemma exists_clampData_ball {z : E3} {lam θ : ℝ} (hx : 0 < xc 1 (1 / 5) (1 / 40) z)
    (hn : ‖Ψ O₁ 1 (1 / 5) (1 / 40) z‖ ≤ R40) (hlam : |lam| < 1 / 2) :
    ∃ a b δ, ClampData z lam θ a b δ := by
  set p := Ψ O₁ 1 (1 / 5) (1 / 40) z
  set u := uvec z lam θ
  -- `u ≠ 0`
  have hW : launchW z lam θ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : E3 => v 1) h0
    have h2 := congrArg (fun v : E3 => v 2) h0
    simp only [launchW, TrueFamMiss3D.frame_launch_apply] at h1 h2
    simp at h1 h2
    have hx' : xc 1 5⁻¹ 40⁻¹ z ≠ 0 := by simpa using hx.ne'
    have hc : Real.cos θ = 0 := h1.resolve_left hx'
    have hs : Real.sin θ = 0 := h2.resolve_left hx'
    have := Real.sin_sq_add_cos_sq θ
    rw [hc, hs] at this; norm_num at this
  have hu : u ≠ 0 := fun h => hW (fderiv_Ψ_injective hs40 z h)
  set A := ‖u‖ ^ 2 with hAdef
  have hA : 0 < A := by positivity
  set B := inner ℝ p u
  set D := B ^ 2 - A * (‖p‖ ^ 2 - R40 ^ 2) with hDdef
  have hpR : ‖p‖ ^ 2 - R40 ^ 2 ≤ 0 := by
    have := norm_nonneg p; nlinarith
  have hD : 0 ≤ D := by nlinarith [sq_nonneg B]
  set a := (-B - √D) / A
  set b := (-B + √D) / A
  have hquad : ∀ s, A * (‖lline z lam θ s‖ ^ 2 - R40 ^ 2) = (A * s + B) ^ 2 - D := by
    intro s
    simp only [lline, hDdef]
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hsD := Real.sq_sqrt hD
  have hsD0 := Real.sqrt_nonneg D
  have hle : ∀ s, ‖lline z lam θ s‖ ≤ R40 ↔ s ∈ Icc a b := by
    intro s
    have hq := hquad s
    constructor
    · intro h
      have h2 : ‖lline z lam θ s‖ ^ 2 ≤ R40 ^ 2 := by
        have := norm_nonneg (lline z lam θ s); nlinarith
      have h3 : (A * s + B) ^ 2 ≤ √D ^ 2 := by nlinarith
      have h4 := abs_le_of_sq_le_sq' h3 hsD0
      constructor
      · rw [div_le_iff₀ hA]; nlinarith [h4.1]
      · rw [le_div_iff₀ hA]; nlinarith [h4.2]
    · rintro ⟨h1, h2⟩
      rw [div_le_iff₀ hA] at h1
      rw [le_div_iff₀ hA] at h2
      have h3 : (A * s + B) ^ 2 ≤ D := by
        rw [← hsD]; exact sq_le_sq' (by linarith) (by linarith)
      have h5 : ‖lline z lam θ s‖ ^ 2 ≤ R40 ^ 2 := by nlinarith
      exact le_of_sq_le_sq (by norm_num at h5 ⊢; linarith) (by norm_num)
  have hlt : ∀ s, ‖lline z lam θ s‖ < R40 → s ∈ Ioo a b := by
    intro s h
    have hq := hquad s
    have h2 : ‖lline z lam θ s‖ ^ 2 < R40 ^ 2 := by
      have := norm_nonneg (lline z lam θ s); nlinarith
    have h3 : (A * s + B) ^ 2 < √D ^ 2 := by nlinarith
    have h4 := abs_lt.1 (abs_lt_of_sq_lt_sq' h3 hsD0 |> fun h => abs_lt.2 h)
    constructor
    · rw [div_lt_iff₀ hA]; nlinarith [h4.1]
    · rw [lt_div_iff₀ hA]; nlinarith [h4.2]
  have h0 : (0 : ℝ) ∈ Icc a b := (hle 0).1 (by rw [lline_zero]; exact hn)
  -- the ball times are good
  have hIg : ∀ s ∈ Icc a b, lline z lam θ s ∈ good := by
    intro s hs
    have hnr := (hle s).2 hs
    have hm := miss40 (θ := θ) hx hn hlam s
    have hm' : 47 / 40 < ‖lline z lam θ s + (1 / 5 : ℝ) • x₀ O₁ 1‖ := by
      simpa only [lline, uvec, launchW, add_right_comm] using hm
    have hH := capH_of_shell40 hnr hm'
    refine ⟨hH, ?_⟩
    rw [xc_Φ_eq hH]; linarith
  obtain ⟨εa, hεa, hsa⟩ := exists_delta (isOpen_good.preimage (continuous_lline z lam θ))
    (hIg a ⟨le_rfl, h0.1.trans h0.2⟩)
  obtain ⟨εb, hεb, hsb⟩ := exists_delta (isOpen_good.preimage (continuous_lline z lam θ))
    (hIg b ⟨h0.1.trans h0.2, le_rfl⟩)
  refine ⟨a, b, min εa εb / 2, h0.1, h0.2, by positivity, fun s hs => ?_, fun _ s hs hno => ?_⟩
  · have hm1 := min_le_left εa εb
    have hm2 := min_le_right εa εb
    rcases lt_or_ge s a with hsa' | hsa'
    · exact hsa ⟨by linarith [hs.1], by linarith⟩
    rcases le_or_gt s b with hsb' | hsb'
    · exact hIg s ⟨hsa', hsb'⟩
    · exact hsb ⟨by linarith, by linarith [hs.2]⟩
  · have hg : lline z lam θ s ∈ good := by
      have hm1 := min_le_left εa εb
      have hm2 := min_le_right εa εb
      rcases lt_or_ge s a with hsa' | hsa'
      · exact hsa ⟨by linarith [hs.1], by linarith⟩
      rcases le_or_gt s b with hsb' | hsb'
      · exact hIg s ⟨hsa', hsb'⟩
      · exact hsb ⟨by linarith, by linarith [hs.2]⟩
    exact not_mem_reg40_of_norm hg.1 (not_lt.1 fun h => hno (hlt s h))

/-- **Every launch with `x(z) ≠ 0` has clamp data.** -/
theorem exists_clampData {z : E3} (hx : xc 1 (1 / 5) (1 / 40) z ≠ 0) (lam θ : ℝ) :
    ∃ a b δ, ClampData z lam θ a b δ := by
  by_cases hball : 0 < xc 1 (1 / 5) (1 / 40) z ∧ ‖Ψ O₁ 1 (1 / 5) (1 / 40) z‖ ≤ R40 ∧ |lam| < 1 / 2
  · exact exists_clampData_ball hball.1 hball.2.1 hball.2.2
  · refine exists_clampData_tiny hx fun hl => ?_
    rcases lt_or_gt_of_ne hx with h | h
    · exact Or.inl h
    · exact Or.inr (not_le.1 fun hn => hball ⟨h, hn, hl⟩)

/-! ## The family -/

/-- The chosen clamp data (`(0, 0, 1)` when `x(z) = 0`, where it is not used). -/
def cd (z : E3) (lam θ : ℝ) : ℝ × ℝ × ℝ :=
  if h : xc 1 (1 / 5) (1 / 40) z ≠ 0 then
    ((exists_clampData h lam θ).choose, (exists_clampData h lam θ).choose_spec.choose,
      (exists_clampData h lam θ).choose_spec.choose_spec.choose)
  else (0, 0, 1)

lemma cd_spec {z : E3} (h : xc 1 (1 / 5) (1 / 40) z ≠ 0) (lam θ : ℝ) :
    ClampData z lam θ (cd z lam θ).1 (cd z lam θ).2.1 (cd z lam θ).2.2 := by
  rw [cd, dite_eq_left_of_eq_true (eq_true h)]
  exact (exists_clampData h lam θ).choose_spec.choose_spec.choose_spec

/-- The clamp of a launch. -/
def σf (z : E3) (lam θ t : ℝ) : ℝ := clamp (cd z lam θ).1 (cd z lam θ).2.1 (cd z lam θ).2.2 t

/-- Its derivative. -/
def σ'f (z : E3) (lam θ t : ℝ) : ℝ := clampK (cd z lam θ).1 (cd z lam θ).2.1 (cd z lam θ).2.2 t

/-- The curves. -/
def γf (z : E3) (lam θ t : ℝ) : E3 :=
  if xc 1 (1 / 5) (1 / 40) z = 0 then z else Φ O₁ 1 (1 / 5) (1 / 40) (lline z lam θ (σf z lam θ t))

/-- The frame velocities. -/
def velf (z : E3) (lam θ t : ℝ) : E3 :=
  if xc 1 (1 / 5) (1 / 40) z = 0 then WithLp.toLp 2 ![lam, Real.cos θ, Real.sin θ] else
    WithLp.toLp 2 fun i => σ'f z lam θ t *
      fderiv ℝ (Φ O₁ 1 (1 / 5) (1 / 40)) (lline z lam θ (σf z lam θ t)) (uvec z lam θ) i /
        scale 1 (1 / 5) (1 / 40) (γf z lam θ t) i

section Facts

variable {z : E3} (hx : xc 1 (1 / 5) (1 / 40) z ≠ 0) (lam θ : ℝ)
include hx

lemma σf_mem (t : ℝ) : σf z lam θ t ∈ Icc ((cd z lam θ).1 - 2 * (cd z lam θ).2.2)
    ((cd z lam θ).2.1 + 2 * (cd z lam θ).2.2) := by
  have D := cd_spec hx lam θ
  unfold σf
  rcases lt_or_ge t (cd z lam θ).1 with h | h
  · have := clamp_left D.ha D.hb D.hδ h
    exact ⟨this.1.le, by linarith [D.hb, D.ha, D.hδ]⟩
  rcases le_or_gt t (cd z lam θ).2.1 with h' | h'
  · rw [clamp_eq_self D.ha D.hb ⟨h, h'⟩]
    exact ⟨by linarith [D.hδ], by linarith [D.hδ]⟩
  · have := clamp_right D.ha D.hb D.hδ h'
    exact ⟨by linarith [D.hb, D.ha, D.hδ], this.2.le⟩

lemma σf_not_mem {t : ℝ} (ht : t ∉ Ioo (cd z lam θ).1 (cd z lam θ).2.1) :
    σf z lam θ t ∉ Ioo (cd z lam θ).1 (cd z lam θ).2.1 := by
  have D := cd_spec hx lam θ
  rcases lt_or_ge t (cd z lam θ).1 with h | h
  · exact fun hm => absurd hm.1 (not_lt.2 (clamp_left D.ha D.hb D.hδ h).2.le)
  rcases le_or_gt t (cd z lam θ).2.1 with h' | h'
  · rw [σf, clamp_eq_self D.ha D.hb ⟨h, h'⟩]; exact ht
  · exact fun hm => absurd hm.2 (not_lt.2 (clamp_right D.ha D.hb D.hδ h').1.le)

lemma lline_good (t : ℝ) : lline z lam θ (σf z lam θ t) ∈ good :=
  (cd_spec hx lam θ).hgood _ (σf_mem hx lam θ t)

lemma γf_eq (t : ℝ) : γf z lam θ t = Φ O₁ 1 (1 / 5) (1 / 40) (lline z lam θ (σf z lam θ t)) := by
  simp only [γf, hx, ↓reduceIte]

lemma scale_γf_ne (t : ℝ) (i : Fin 3) : scale 1 (1 / 5) (1 / 40) (γf z lam θ t) i ≠ 0 := by
  have hg := (lline_good hx lam θ t).2
  rw [← γf_eq hx] at hg
  unfold scale
  split_ifs
  · exact div_ne_zero (pow_ne_zero 2 hg) (ρc_pos hs40 _).ne'
  · exact hg

omit hx in
lemma hasFDerivAt_Φ {q : E3} (hq : q ∈ capH O₁ 1 (1 / 5)) :
    HasFDerivAt (Φ O₁ 1 (1 / 5) (1 / 40)) (fderiv ℝ (Φ O₁ 1 (1 / 5) (1 / 40)) q) q :=
  (((isInvPair_cap hs40).smooth_inv.contDiffAt (isOpen_capH.mem_nhds hq)).differentiableAt
    (by norm_num)).hasFDerivAt

lemma sum_velf (t : ℝ) : ∑ i, velf z lam θ t i • frame 1 (1 / 5) (1 / 40) (γf z lam θ t) i =
    σ'f z lam θ t • fderiv ℝ (Φ O₁ 1 (1 / 5) (1 / 40)) (lline z lam θ (σf z lam θ t))
      (uvec z lam θ) := by
  have hv : ∀ i, velf z lam θ t i • frame 1 (1 / 5) (1 / 40) (γf z lam θ t) i =
      (σ'f z lam θ t • fderiv ℝ (Φ O₁ 1 (1 / 5) (1 / 40)) (lline z lam θ (σf z lam θ t))
        (uvec z lam θ)) i • e i := by
    intro i
    rw [frame, smul_smul]
    congr 1
    simp only [velf, hx, ↓reduceIte, PiLp.smul_apply, smul_eq_mul]
    exact div_mul_cancel₀ _ (scale_γf_ne hx lam θ t i)
  simp only [hv]
  exact CapToEuclid3D.sum_smul_e _

lemma hasDerivAt_γf (t : ℝ) : HasDerivAt (γf z lam θ)
    (∑ i, velf z lam θ t i • frame 1 (1 / 5) (1 / 40) (γf z lam θ t) i) t := by
  rw [sum_velf hx]
  have hΦ := hasFDerivAt_Φ (lline_good hx lam θ t).1
  have hσ : HasDerivAt (σf z lam θ) (σ'f z lam θ t) t := hasDerivAt_clamp t
  have hl := (hasDerivAt_lline z lam θ (σf z lam θ t)).scomp t hσ
  have h := hΦ.comp_hasDerivAt t hl
  have hfun : γf z lam θ = Φ O₁ 1 (1 / 5) (1 / 40) ∘ (lline z lam θ ∘ σf z lam θ) := by
    funext s; exact γf_eq hx lam θ s
  rw [hfun]
  simpa [map_smul] using h

end Facts

lemma frame_eq_zero {w : E3} (hw : xc 1 (1 / 5) (1 / 40) w = 0) (i : Fin 3) :
    frame 1 (1 / 5) (1 / 40) w i = 0 := by
  simp only [frame, scale, hw]
  split_ifs <;> simp

/-- **The witness family** on `chart₁ (1/40)`. -/
def fam40 : CurveFamily c40.ch where
  γ := γf
  vel := velf
  χ := χ₁
  start z lam θ := by
    by_cases hx : xc 1 (1 / 5) (1 / 40) z = 0
    · simp only [γf, hx, ↓reduceIte]
    · have D := cd_spec hx lam θ
      rw [γf_eq hx, σf, clamp_eq_self D.ha D.hb ⟨D.ha, D.hb⟩, lline_zero]
      exact (isInvPair_cap hs40).left z
  hasDerivAt_γ z lam θ t := by
    by_cases hx : xc 1 (1 / 5) (1 / 40) z = 0
    · have hc : γf z lam θ = fun _ => z := by funext s; simp only [γf, hx, ↓reduceIte]
      change HasDerivAt (γf z lam θ) (∑ i, velf z lam θ t i • frame 1 (1 / 5) (1 / 40)
        (γf z lam θ t) i) t
      rw [hc]
      simp only [frame_eq_zero hx, smul_zero, Finset.sum_const_zero]
      exact hasDerivAt_const t z
    · exact hasDerivAt_γf hx lam θ t

/-- `fam40` is launched by `Launch`. -/
theorem launch_fam40 : Launch (K := K₁') fam40 := by
  refine ⟨rfl, fun z lam θ => ?_⟩
  change velf z lam θ 0 = _
  by_cases hx : xc 1 (1 / 5) (1 / 40) z = 0
  · simp only [velf, hx, ↓reduceIte]
  · have D := cd_spec hx lam θ
    have h0 : σf z lam θ 0 = 0 := by rw [σf, clamp_eq_self D.ha D.hb ⟨D.ha, D.hb⟩]
    have h0' : σ'f z lam θ 0 = 1 := by rw [σ'f, clampK_eq_one ⟨D.ha, D.hb⟩]
    have hγ0 : γf z lam θ 0 = z := by
      rw [γf_eq hx, h0, lline_zero]; exact (isInvPair_cap hs40).left z
    ext i
    simp only [velf, hx, ↓reduceIte, h0, h0', one_mul, lline_zero, hγ0]
    rw [uvec, (isInvPair_cap hs40).fderiv_inv_comp]
    have hsc : scale 1 (1 / 5) (1 / 40) z i ≠ 0 := by
      have := scale_γf_ne hx lam θ 0 i; rwa [hγ0] at this
    have hW : launchW z lam θ i =
        (WithLp.toLp 2 ![lam, Real.cos θ, Real.sin θ] : E3) i * scale 1 (1 / 5) (1 / 40) z i := by
      simp only [launchW, frame]
      fin_cases i <;> simp [Fin.sum_univ_three, e_apply]
    rw [hW, mul_div_cancel_right₀ _ hsc]

/-! ## Geodesic while in the region, and escape -/

lemma not_mem_reg40_of_x {w : E3} (hw : xc 1 (1 / 5) (1 / 40) w = 0) : w ∉ reg40 :=
  fun h => absurd (mem_reg40.1 h).1 (by rw [hw]; exact lt_irrefl 0)

/-- The curve of a launch with `|λ| < 1/2` is in the region only at times of `(a, b)`. -/
theorem mem_Ioo_of_reg {z : E3} (hx : xc 1 (1 / 5) (1 / 40) z ≠ 0) {lam θ : ℝ}
    (hlam : |lam| < 1 / 2) {t : ℝ} (hr : γf z lam θ t ∈ reg40) :
    t ∈ Ioo (cd z lam θ).1 (cd z lam θ).2.1 := by
  by_contra ht
  rw [γf_eq hx] at hr
  exact (cd_spec hx lam θ).hout hlam _ (σf_mem hx lam θ t) (σf_not_mem hx lam θ ht) hr

lemma velf_eq_sum {z : E3} (hx : xc 1 (1 / 5) (1 / 40) z ≠ 0) (lam θ t : ℝ) :
    velf z lam θ t = ∑ i, (σ'f z lam θ t *
      fderiv ℝ (Φ O₁ 1 (1 / 5) (1 / 40)) (lline z lam θ (σf z lam θ t)) (uvec z lam θ) i /
        scale 1 (1 / 5) (1 / 40) (γf z lam θ t) i) • e i := by
  rw [← CapToEuclid3D.sum_smul_e (velf z lam θ t)]
  simp only [velf, hx, ↓reduceIte]

lemma continuous_γf {z : E3} (hx : xc 1 (1 / 5) (1 / 40) z ≠ 0) (lam θ : ℝ) :
    Continuous (γf z lam θ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_γf hx lam θ t).continuousAt

lemma continuous_fderiv_line {z : E3} (hx : xc 1 (1 / 5) (1 / 40) z ≠ 0) (lam θ : ℝ) :
    Continuous fun t => fderiv ℝ (Φ O₁ 1 (1 / 5) (1 / 40)) (lline z lam θ (σf z lam θ t)) := by
  have hc : ContinuousOn (fderiv ℝ (Φ O₁ 1 (1 / 5) (1 / 40))) (capH O₁ 1 (1 / 5)) :=
    (isInvPair_cap hs40).smooth_inv.continuousOn_fderiv_of_isOpen isOpen_capH (by norm_num)
  have hσ : Continuous (σf z lam θ) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_clamp t).continuousAt
  exact hc.comp_continuous ((continuous_lline z lam θ).comp hσ)
    fun t => (lline_good hx lam θ t).1

theorem continuous_velf (z : E3) (lam θ : ℝ) : Continuous (velf z lam θ) := by
  by_cases hx : xc 1 (1 / 5) (1 / 40) z = 0
  · have : velf z lam θ = fun _ => WithLp.toLp 2 ![lam, Real.cos θ, Real.sin θ] := by
      funext t; simp only [velf, hx, ↓reduceIte]
    rw [this]; exact continuous_const
  · have h : velf z lam θ = fun t => ∑ i, (σ'f z lam θ t *
        fderiv ℝ (Φ O₁ 1 (1 / 5) (1 / 40)) (lline z lam θ (σf z lam θ t)) (uvec z lam θ) i /
          scale 1 (1 / 5) (1 / 40) (γf z lam θ t) i) • e i := funext (velf_eq_sum hx lam θ)
    rw [h]
    refine continuous_finsetSum _ fun i _ => ?_
    have hcomp : Continuous fun t => σ'f z lam θ t *
        fderiv ℝ (Φ O₁ 1 (1 / 5) (1 / 40)) (lline z lam θ (σf z lam θ t)) (uvec z lam θ) i /
          scale 1 (1 / 5) (1 / 40) (γf z lam θ t) i := by
      refine Continuous.div ?_ ((contDiff_scale (n := 0) hs40 i).continuous.comp
        (continuous_γf hx lam θ)) fun t => scale_γf_ne hx lam θ t i
      refine continuous_clampK.mul ?_
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        ((continuous_fderiv_line hx lam θ).clm_apply continuous_const)
    exact hcomp.smul continuous_const

lemma frame_indep {w : E3} (hw : xc 1 (1 / 5) (1 / 40) w ≠ 0) (c : Fin 3 → ℝ)
    (hc : ∑ k, c k • frame 1 (1 / 5) (1 / 40) w k = 0) (k : Fin 3) : c k = 0 := by
  have hsc : scale 1 (1 / 5) (1 / 40) w k ≠ 0 := by
    unfold scale
    split_ifs
    · exact div_ne_zero (pow_ne_zero 2 hw) (ρc_pos hs40 _).ne'
    · exact hw
  have h := congrArg (fun v : E3 => v k) hc
  have hk : (∑ j, c j • frame 1 (1 / 5) (1 / 40) w j) k = c k * scale 1 (1 / 5) (1 / 40) w k := by
    simp only [frame]
    fin_cases k <;> simp [Fin.sum_univ_three, e_apply]
  simp only at h
  rw [hk] at h
  exact (mul_eq_zero.1 h).resolve_right hsc

/-- **`fam40` is geodesic while in the region, for launches in `supp χ₁`.** -/
theorem isGeodesicOn_fam40 :
    IsGeodesicOn fam40 (Function.support K₁'.χ) c40.ch.region := by
  intro z lam θ hlam
  have hlam' : |lam| < 1 / 2 := (χ₁_ne_zero_iff lam).1 hlam
  refine ⟨continuous_velf z lam θ, fun t hr => ?_⟩
  change γf z lam θ t ∈ reg40 at hr
  have hx : xc 1 (1 / 5) (1 / 40) z ≠ 0 := by
    intro h0
    have : γf z lam θ t = z := by simp only [γf, h0, ↓reduceIte]
    rw [this] at hr
    exact not_mem_reg40_of_x h0 hr
  have ht := mem_Ioo_of_reg hx hlam' hr
  set a := (cd z lam θ).1
  set b := (cd z lam θ).2.1
  have hev : ∀ᶠ s in 𝓝 t, s ∈ Ioo a b := isOpen_Ioo.mem_nhds ht
  have hσ : ∀ s ∈ Ioo a b, σf z lam θ s = s := fun s hs => by
    have D := cd_spec hx lam θ
    exact clamp_eq_self D.ha D.hb ⟨hs.1.le, hs.2.le⟩
  have hσ' : ∀ s ∈ Ioo a b, σ'f z lam θ s = 1 := fun s hs => clampK_eq_one ⟨hs.1.le, hs.2.le⟩
  -- the straight line after `Ψ`
  have hline : ∀ᶠ s in 𝓝 t, fderiv ℝ (Ψ O₁ 1 (1 / 5) (1 / 40)) (γf z lam θ s)
      (∑ i, velf z lam θ s i • frame 1 (1 / 5) (1 / 40) (γf z lam θ s) i) = uvec z lam θ := by
    filter_upwards [hev] with s hs
    rw [sum_velf hx, hσ' s hs, one_smul, γf_eq hx]
    exact (isInvPair_cap hs40).fderiv_comp_inv (lline_good hx lam θ s).1 _
  -- `vel` is differentiable at `t`
  set F : ℝ → E3 := fun s => ∑ i, (fderiv ℝ (Φ O₁ 1 (1 / 5) (1 / 40)) (lline z lam θ s)
    (uvec z lam θ) i / scale 1 (1 / 5) (1 / 40) (Φ O₁ 1 (1 / 5) (1 / 40) (lline z lam θ s)) i) • e i
  have hvF : velf z lam θ =ᶠ[𝓝 t] F := by
    filter_upwards [hev] with s hs
    rw [velf_eq_sum hx, γf_eq hx, hσ s hs, hσ' s hs]
    simp only [one_mul, F]
  have hq : lline z lam θ t ∈ capH O₁ 1 (1 / 5) := by
    have := (lline_good hx lam θ t).1; rwa [hσ t ht] at this
  have hΦ2 : ContDiffAt ℝ 2 (Φ O₁ 1 (1 / 5) (1 / 40)) (lline z lam θ t) :=
    (isInvPair_cap hs40).smooth_inv.contDiffAt (isOpen_capH.mem_nhds hq)
  have hDΦ : DifferentiableAt ℝ (fderiv ℝ (Φ O₁ 1 (1 / 5) (1 / 40))) (lline z lam θ t) :=
    (hΦ2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hl : DifferentiableAt ℝ (lline z lam θ) t := (hasDerivAt_lline z lam θ t).differentiableAt
  have hFd : DifferentiableAt ℝ F t := by
    refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.smul_const ?_ _
    refine DifferentiableAt.div ?_ ?_ ?_
    · exact (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp t
        ((hDΦ.comp t hl).clm_apply (differentiableAt_const _))
    · exact ((contDiff_scale (n := 1) hs40 i).differentiable one_ne_zero _).comp t
        ((hΦ2.differentiableAt (by norm_num)).comp t hl)
    · have := scale_γf_ne hx lam θ t i
      rwa [γf_eq hx, hσ t ht] at this
  have hvd : DifferentiableAt ℝ (velf z lam θ) t := hFd.congr_of_eventuallyEq hvF
  have hinj : ∀ w, Function.Injective (fderiv ℝ (Ψ O₁ 1 (1 / 5) (1 / 40)) w) := fun w a b h =>
    sub_eq_zero.1 (fderiv_Ψ_injective hs40 w (by rw [map_sub, h, sub_self]))
  have hind : ∀ c : Fin 3 → ℝ, ∑ k, c k • frame 1 (1 / 5) (1 / 40) (γf z lam θ t) k = 0 →
      ∀ k, c k = 0 := fun c hc k => by
    have hg := (lline_good hx lam θ t).2
    rw [← γf_eq hx] at hg
    exact frame_indep hg c hc k
  exact hasDerivAt_vel_of_line (V := frame 1 (1 / 5) (1 / 40))
    (fun i => (contDiff_frame (n := 1) hs40 i).differentiable one_ne_zero) cov40 contDiff_Ψ
    law40 hinj (hasDerivAt_γf hx lam θ t) hline hvd.hasDerivAt hind

/-- **`fam40` escapes compact subsets of the region**, for launches in `supp χ₁`. -/
theorem escapesOn_fam40 : EscapesOn fam40 (Function.support K₁'.χ) := by
  intro L _ hLr z lam θ hlam
  have hlam' : |lam| < 1 / 2 := (χ₁_ne_zero_iff lam).1 hlam
  by_cases hx : xc 1 (1 / 5) (1 / 40) z = 0
  · refine ⟨0, fun t _ hL => ?_⟩
    have : fam40.γ z lam θ t = z := by
      change γf z lam θ t = z; simp only [γf, hx, ↓reduceIte]
    rw [this] at hL
    exact not_mem_reg40_of_x hx (hLr hL)
  · refine ⟨|(cd z lam θ).1| + |(cd z lam θ).2.1|, fun t ht hL => ?_⟩
    have hm := mem_Ioo_of_reg hx hlam' (hLr hL)
    have : |t| ≤ |(cd z lam θ).1| + |(cd z lam θ).2.1| := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (cd z lam θ).1, abs_nonneg (cd z lam θ).2.1, hm.1]
      · linarith [le_abs_self (cd z lam θ).2.1, abs_nonneg (cd z lam θ).1, hm.2]
    linarith

/-- **The restated `TrueFam` is inhabited on the witness chart** (the (c′) restatement is not
vacuous there, unlike `TrueFamAll`: `TrueFamNoGoWitness3D.trueFamAll_empty`). -/
theorem trueFam_fam40 : TrueFam K₁' fam40 :=
  ⟨isGeodesicOn_fam40, escapesOn_fam40, launch_fam40⟩

theorem trueFam_nonempty : ∃ fam : CurveFamily c40.ch, TrueFam K₁' fam := ⟨fam40, trueFam_fam40⟩

end MathlibExt.Analysis.Scattering.TrueFamWitnessFamily3D
