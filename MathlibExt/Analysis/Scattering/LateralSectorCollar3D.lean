/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LateralOuterPoincare3D
public import MathlibExt.Analysis.Scattering.LocalInjectivityStep4_3D

/-!
# `LateralSectorCollar K` for every chart class (tensor rigidity, rung 5d)

Discharges 5d's named hypothesis `LocalInjectivityStep4_3D.LateralSectorCollar K`, word for
word (`lateralSectorCollar`), with `C_lat = 12` and no use of `θ`. The whole region off the core
`U = {x < η(1 + λ_t)} ∩ {|y| < Y_c}` contains `cutZone`, and on it
`∫_{region \ U} (‖v₂‖² + ‖p‖²) ≤ 12 · cutMass` (`stepS`).

* **The cutoff `ψ = ψX · ψ_lat`** (5d's `ChartAt.psi`): smooth (`contDiff_psi`), in `[0, 1]`
  (`psi_mem`), `= 1` on `U` (`psi_eq_one`), with frame derivatives
  `|V_j ψ| ≤ psiBound = D₀ (1 + λ₂)² η / λ_w + D₁ (1 + λ₂) η / Y_c` on the region
  (`psi_frame_le`), where `D₀, D₁` bound `ψ₀', ψ₁'`. Since `(η / Y_c)² ≤ η r_hi`
  (`eta_div_Yc_sq_le`), `psiBound → 0` uniformly as `η → 0` (`psiBound_small`).
* **`M` lies in `U`** on the region (`mem_U_of_mem_M`, from `lateralCover_class`).
* **Step S.** With `χ = 1 - ψ` (zero on the open `U ⊇ M ∩ region`), `p` is orthogonal to
  `dsF (χ² w_n)`, so the IMS identity `CollarDecayDsF3D.lintegral_cut_eq` gives
  `∫ ‖χ p + β‖² = ∫ ‖β‖² =: B`, `β = sym(dχ ⊗ v₂)`, and `B ≤ 9 A² V`, `V = ∫_{region \ U} ‖v₂‖²`.
  Pointwise `p = (χ p + β) - β + ψ p`, so `P = ∫_{region \ U} ‖p‖² ≤ 6 B + 3 cutMass`. The
  outward Poincaré estimate `LateralOuterPoincare3D.outer_poincare_class`, passed to graph
  limits (`graph_poincare`), gives `V ≤ (C_P/F²) P`; with `C_P/F² ≤ 1` and `54 A² ≤ 1/2` the
  loop closes (`absorb_alg`): `V + P ≤ 12 cutMass`.

Quantifiers: `F₀ = max F₀^{op} (√C_P + 1)` depends on `K` only; `η₁ = min η₁^{op} (min ηLat η_A)`
on `K` and `ψ₀, ψ₁` (through `D₀, D₁`; `A ≤ 1/11`). Route: `herglotz-d1/t3-scat-4f/5d/LATERAL_P.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Filter Topology
open scoped ENNReal NNReal InnerProductSpace ContDiff

namespace MathlibExt.Analysis.Scattering.LateralSectorCollar3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D
open MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D (ynorm continuous_ynorm)
open MathlibExt.Analysis.Scattering.LocalInjectivity3D
open MathlibExt.Analysis.Scattering.LocalInjectivityStep4_3D
open MathlibExt.Analysis.Scattering.LateralCoverClass3D
open MathlibExt.Analysis.Scattering.LateralOuterPoincare3D (core isOpen_core measurableSet_core)

/-! ## Profiles -/

section Profile

variable {ψ : ℝ → ℝ}

theorem deriv_profile_eq_zero (h : SlabProfile ψ) {s : ℝ} (hs : s < 0 ∨ 1 < s) :
    deriv ψ s = 0 := by
  rcases hs with hs | hs
  · have : ψ =ᶠ[𝓝 s] fun _ => 1 :=
      (eventually_lt_nhds hs).mono fun t ht => h.2.1 t ht.le
    rw [this.deriv_eq, deriv_const]
  · have : ψ =ᶠ[𝓝 s] fun _ => 0 :=
      (eventually_gt_nhds hs).mono fun t ht => h.2.2.1 t ht.le
    rw [this.deriv_eq, deriv_const]

/-- A profile has a bounded derivative. -/
theorem exists_profile_deriv_le (h : SlabProfile ψ) : ∃ D, 0 ≤ D ∧ ∀ s, |deriv ψ s| ≤ D := by
  have hc : Continuous (deriv ψ) := h.1.continuous_deriv (by simp)
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max D 0, le_max_right _ _, fun s => ?_⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · exact (by simpa [Real.norm_eq_abs] using hD s hs : |deriv ψ s| ≤ D).trans (le_max_left _ _)
  · have : s < 0 ∨ 1 < s := by
      simp only [mem_Icc, not_and_or, not_le] at hs; exact hs
    rw [deriv_profile_eq_zero h this, abs_zero]
    exact le_max_right _ _

end Profile

/-! ## The room `Y_c` and `M` -/

section Room

variable {K : ChartClass} (c : ChartAt K)

/-- `0 < t ≤ Y_c` for `η ≤ ηLat K` (from `Yc_sq_ge`, slack `κ = L - 1 ≥ 1`). -/
theorem tOf_pos_le_Yc (hη : c.η ≤ ηLat K.toChartClass) :
    0 < tOf c.rr c.d c.η ∧ tOf c.rr c.d c.η ≤ c.Yc := by
  have hL := roomL_gt K.toChartClass
  have hd := c.mem.d_mem
  have hr := c.mem.rr_mem
  have hdlo := K.dlo_pos; have hrlo := K.rlo_pos
  have hd0 : 0 < c.d := hdlo.trans_le hd.1
  have hd1 : c.d ≤ 1 := hd.2.trans K.dhi_le_one
  have hr0 : 0 < c.rr := hrlo.trans_le hr.1
  have hη0 := c.η_pos
  set L := roomL K.toChartClass with hLdef
  have hκ : (1 : ℝ) ≤ L - 1 := by linarith
  have hk1 : 1 + (L - 1) = L := by ring
  have hη2' : c.η ≤ K.dlo ^ 2 * K.rlo / (L * (1 + L)) := hη.trans (min_le_right _ _)
  have hη2 : c.η ≤ c.d ^ 2 * c.rr / ((1 + (L - 1)) * (2 + (L - 1))) := by
    refine hη2'.trans ?_
    rw [hk1, show 2 + (L - 1) = 1 + L by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : K.dlo ^ 2 ≤ c.d ^ 2 := pow_le_pow_left₀ hdlo.le hd.1 2
    exact mul_le_mul this hr.1 hrlo.le (by positivity)
  have hYsq := Yc_sq_ge hd0 hd1 hr0 hκ hη0 hη2
  have ht0 : 0 < tOf c.rr c.d c.η := Real.sqrt_pos.2 (by positivity)
  refine ⟨ht0, ?_⟩
  change tOf c.rr c.d c.η ≤ YcOf c.rr c.d c.η (L - 1)
  unfold YcOf
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg (tOf c.rr c.d c.η)]

theorem Yc_pos (hη : c.η ≤ ηLat K.toChartClass) : 0 < c.Yc :=
  (tOf_pos_le_Yc c hη).1.trans_le (tOf_pos_le_Yc c hη).2

/-- **`M` stays inside `|y| < Y_c`** on the region (`lateralCover_class`). -/
theorem ynorm_lt_of_mem_M (hη : c.η ≤ ηLat K.toChartClass) {z : E3} (hz : z ∈ c.ch.region)
    (hzM : z ∈ c.M) : ynorm z < c.Yc := by
  by_contra h
  push Not at h
  obtain ⟨a, -, hhalf, hcov⟩ := lateralCover_class (O := c.O) K.toChartClass c.mem.d_mem
    c.mem.rr_mem c.η_pos hη
  obtain ⟨σ, i, hσ, hi, hw⟩ := hcov z h
  have h1 := hhalf σ i hσ hi z hw hz.1
  have h2 : ‖Ψ c.O c.rr c.d c.η z‖ ≤ c.rr := hzM
  linarith

/-- The core of the chart: `U = {x < η(1 + λ_t)} ∩ {|y| < Y_c}`. -/
def U : Set E3 := core c.rr c.d c.η (c.η + K.lt * c.η) c.Yc

/-- **`M ∩ region ⊆ U`.** -/
theorem mem_U_of_mem_M (hη : c.η ≤ ηLat K.toChartClass) {z : E3} (hz : z ∈ c.ch.region)
    (hzM : z ∈ c.M) : z ∈ U c :=
  ⟨((CollarDecayDsF3D.chart_x_le_of_mem_M c) hzM).trans_lt
      (by have := mul_pos K.lt_pos c.η_pos; linarith),
    ynorm_lt_of_mem_M c hη hz hzM⟩

end Room

/-! ## The cutoff `ψ` -/

section Cutoff

variable {K : ChartClass} (c : ChartAt K) {ψ₀ ψ₁ : ℝ → ℝ}

theorem contDiff_psiX (h₀ : SlabProfile ψ₀) : ContDiff ℝ ∞ (c.psiX ψ₀) := by
  unfold ChartAt.psiX
  exact h₀.1.comp (((contDiff_xc.sub contDiff_const).sub contDiff_const).div_const _)

theorem contDiff_psiLat (hη : c.η ≤ ηLat K.toChartClass) (h₁ : SlabProfile ψ₁) :
    ContDiff ℝ ∞ (c.psiLat ψ₁) := by
  have hY := Yc_pos c hη
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : ynorm z < c.Yc
  · have hev : c.psiLat ψ₁ =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [(continuous_ynorm.tendsto z).eventually (eventually_lt_nhds hz)] with y hy
      exact h₁.2.1 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hY.le)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at hz
    have hq : (fun w : E3 => w 1 ^ 2 + w 2 ^ 2) z ≠ 0 := by
      intro h0
      have : ynorm z = 0 := by
        unfold ynorm; simp only at h0; rw [h0, Real.sqrt_zero]
      linarith
    have h1 : ContDiff ℝ ∞ fun w : E3 => w 1 ^ 2 + w 2 ^ 2 :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff).pow 2).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).pow 2)
    have hs : ContDiffAt ℝ ∞ ynorm z := h1.contDiffAt.sqrt hq
    unfold ChartAt.psiLat
    exact h₁.1.contDiffAt.comp z ((hs.sub contDiffAt_const).div_const _)

theorem contDiff_psi (hη : c.η ≤ ηLat K.toChartClass) (h₀ : SlabProfile ψ₀)
    (h₁ : SlabProfile ψ₁) : ContDiff ℝ ∞ (c.psi ψ₀ ψ₁) :=
  ((contDiff_psiX c h₀).mul (contDiff_psiLat c hη h₁)).mul (contDiff_psiLev c h₁)

theorem psiLev_mem (h₁ : SlabProfile ψ₁) (z : E3) : c.psiLev ψ₁ z ∈ Icc (0 : ℝ) 1 :=
  h₁.2.2.2 _

theorem psi_mem (h₀ : SlabProfile ψ₀) (h₁ : SlabProfile ψ₁) (z : E3) :
    c.psi ψ₀ ψ₁ z ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨a0, a1⟩ := h₀.2.2.2 ((c.ch.x z - c.η - K.lt * c.η) / (K.lw * c.η))
  obtain ⟨b0, b1⟩ := h₁.2.2.2 ((ynorm z - c.Yc) / c.Yc)
  obtain ⟨e0, e1⟩ := psiLev_mem c h₁ z
  have hab : c.psiX ψ₀ z * c.psiLat ψ₁ z ≤ 1 :=
    (mul_le_mul a1 b1 b0 zero_le_one).trans_eq (one_mul 1)
  exact ⟨mul_nonneg (mul_nonneg a0 b0) e0,
    (mul_le_mul hab e1 e0 zero_le_one).trans_eq (one_mul 1)⟩

/-- The smallness `ηLat` in the form `η ≤ d² r / ((1 + κ)(2 + κ))`, `κ = L − 1`. -/
theorem eta_le_of_ηLat (hη : c.η ≤ ηLat K.toChartClass) :
    c.η ≤ c.d ^ 2 * c.rr /
      ((1 + (roomL K.toChartClass - 1)) * (2 + (roomL K.toChartClass - 1))) := by
  have hL := roomL_gt K.toChartClass
  have hd := c.mem.d_mem
  have hr := c.mem.rr_mem
  have hdlo := K.dlo_pos; have hrlo := K.rlo_pos
  set L := roomL K.toChartClass
  have hk1 : 1 + (L - 1) = L := by ring
  have hη2' : c.η ≤ K.dlo ^ 2 * K.rlo / (L * (1 + L)) := hη.trans (min_le_right _ _)
  refine hη2'.trans ?_
  rw [hk1, show 2 + (L - 1) = 1 + L by ring]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : K.dlo ^ 2 ≤ c.d ^ 2 := pow_le_pow_left₀ hdlo.le hd.1 2
  exact mul_le_mul this hr.1 hrlo.le (by positivity)

/-- **The core sits below the level cut** (RULING_LATERAL §2, `rim_levels`): on
`U = {x < η(1 + λ_t)} ∩ {|y| < Y_c}`, `‖Ψ‖ < r + (l₂ − λ_w) η`. The room edge `Y_c` is where the
level `r + (L − 1) η` meets `x = 0`; moving out by `x < (1 + λ_t) η` raises the level by at most
`x` (exactly: `s₀ − d r c₀ ≤ r + κ η` iff `L η ≤ 2 d r`, which `ηLat` gives). -/
theorem norm_Ψ_lt_of_mem_U (hη : c.η ≤ ηLat K.toChartClass) {z : E3} (hz : z ∈ U c) :
    ‖Ψ c.O c.rr c.d c.η z‖ < c.rr + (K.l₂ - K.lw) * c.η := by
  obtain ⟨hx, hy⟩ := hz
  have hL := roomL_gt K.toChartClass
  have hd0 : 0 < c.d := K.dlo_pos.trans_le c.mem.d_mem.1
  have hd1 : c.d ≤ 1 := c.mem.d_mem.2.trans K.dhi_le_one
  have hr0 : 0 < c.rr := K.rlo_pos.trans_le c.mem.rr_mem.1
  have hη0 := c.η_pos
  have hs := c.s₀_pos
  set L := roomL K.toChartClass with hLdef
  set κ := L - 1 with hκdef
  have hκ0 : (0 : ℝ) ≤ κ := by linarith
  have hη2 := eta_le_of_ηLat c hη
  rw [← hκdef] at hη2
  have hηr : c.η ≤ c.rr := SmallEtaChartFamily3D.le_r_of_small hd0 hd1 hr0 hκ0 hη2
  have hc2 : 1 / 2 ≤ SmallEtaChartFamily3D.cosC c.rr c.d c.η (κ * c.η) :=
    SmallEtaChartFamily3D.half_le_cosC hd0 hd1 hr0 hκ0 hη0 hη2
  set c0 := SmallEtaChartFamily3D.cosC c.rr c.d c.η (κ * c.η) with hc0def
  set s := s₀ c.rr c.d c.η with hsdef
  have hsv : s = (1 + c.d) * c.rr - c.η := rfl
  -- `L η ≤ 2 d r`
  have hLη : L * c.η ≤ 2 * (c.d * c.rr) := by
    have hp : 0 < (1 + κ) * (2 + κ) := by positivity
    rw [le_div_iff₀ hp] at hη2
    have h1 : (1 + κ) * (2 + κ) = L * (1 + L) := by rw [hκdef]; ring
    rw [h1] at hη2
    have hdr0 : 0 < c.d * c.rr := mul_pos hd0 hr0
    have h2 : c.d ^ 2 * c.rr ≤ c.d * c.rr := by
      have := mul_le_mul_of_nonneg_right hd1 hdr0.le
      nlinarith
    have h3 : L * c.η ≤ c.η * (L * (1 + L)) := by
      have : 0 ≤ L * c.η := by positivity
      nlinarith
    linarith
  -- `c0 ≤ 1` and the identity `2 d r s c0 = d² r² + s² − (r + κ η)²`
  have hc0id : 2 * c.d * c.rr * s * c0 = c.d ^ 2 * c.rr ^ 2 + s ^ 2 - (c.rr + κ * c.η) ^ 2 := by
    rw [hc0def, SmallEtaChartFamily3D.cosC, ← hsdef]
    field_simp
  have hc01 : c0 ≤ 1 := by
    have := SmallEtaChartFamily3D.one_sub_cosC hd0 hr0 hs (κ * c.η)
    rw [← hc0def] at this
    have hnum : 0 ≤ (c.η + κ * c.η) * (2 * c.rr + κ * c.η - c.η) := by
      have : 0 ≤ 2 * c.rr + κ * c.η - c.η := by nlinarith
      positivity
    have : 0 ≤ 1 - c0 := by rw [this]; positivity
    linarith
  -- `|y| < Y_c` gives `cos θ > c0`
  have hY : ynorm z ^ 2 < 1 / c0 ^ 2 - 1 := by
    have hy' : ynorm z < √(1 / c0 ^ 2 - 1) := hy
    exact (Real.lt_sqrt (PolarCapCollarGeom3D.ynorm_nonneg z)).1 hy'
  have hyn : ynorm z ^ 2 = z 1 ^ 2 + z 2 ^ 2 := Real.sq_sqrt (by positivity)
  set q := √(1 + z 1 ^ 2 + z 2 ^ 2) with hqdef
  have hq0 : 0 < q := sqrt_one_add_pos z
  have hqsq : q ^ 2 = 1 + z 1 ^ 2 + z 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hc0pos : 0 < c0 := by linarith
  have hcq : c0 * q < 1 := by
    have h1 : q ^ 2 < 1 / c0 ^ 2 := by rw [hqsq]; linarith
    have h2 : (c0 * q) ^ 2 < 1 := by
      rw [mul_pow]
      calc c0 ^ 2 * q ^ 2 < c0 ^ 2 * (1 / c0 ^ 2) := mul_lt_mul_of_pos_left h1 (by positivity)
        _ = 1 := by field_simp
    nlinarith [mul_pos hc0pos hq0]
  set t := 1 / q with htdef
  have ht : c0 < t := by
    rw [htdef, lt_div_iff₀ hq0]; linarith
  -- the radius
  set ρ := ρc c.rr c.d c.η z with hρdef
  have hρ0 : 0 < ρ := ρc_pos hs z
  have hρx : ρ = s + xc c.rr c.d c.η z := ρc_eq z
  set X := (1 + K.lt) * c.η with hXdef
  have hxX : xc c.rr c.d c.η z < X := by
    have : xc c.rr c.d c.η z < c.η + K.lt * c.η := hx
    rw [hXdef]; linarith
  have hQ : ‖Ψ c.O c.rr c.d c.η z‖ ^ 2 = c.d ^ 2 * c.rr ^ 2 + ρ ^ 2 - 2 * c.d * c.rr * ρ * t := by
    rw [PolarCapCollarGeom3D.norm_Ψ_sq hs z, htdef]
    ring
  set R := c.rr + κ * c.η with hRdef
  have hdr : 0 < c.d * c.rr := mul_pos hd0 hr0
  have hlt0 := K.lt_pos
  -- the chain
  have hdrρ : 0 < 2 * c.d * c.rr * ρ := mul_pos (mul_pos (mul_pos two_pos hd0) hr0) hρ0
  have e1 : c.d ^ 2 * c.rr ^ 2 + ρ ^ 2 - 2 * c.d * c.rr * ρ * t <
      c.d ^ 2 * c.rr ^ 2 + ρ ^ 2 - 2 * c.d * c.rr * ρ * c0 := by
    have : 2 * c.d * c.rr * ρ * c0 < 2 * c.d * c.rr * ρ * t := mul_lt_mul_of_pos_left ht hdrρ
    linarith
  have hX' : X = c.η + K.lt * c.η := by rw [hXdef]; ring
  have hltη : 0 < K.lt * c.η := mul_pos hlt0 hη0
  have hX0 : 0 ≤ X := by rw [hX']; linarith
  have e2 : c.d ^ 2 * c.rr ^ 2 + ρ ^ 2 - 2 * c.d * c.rr * ρ * c0 ≤
      c.d ^ 2 * c.rr ^ 2 + (s + X) ^ 2 - 2 * c.d * c.rr * (s + X) * c0 := by
    have hA : 0 ≤ s + X - ρ := by rw [hρx]; linarith
    have hB : 0 ≤ s + X + ρ - 2 * c.d * c.rr * c0 := by
      have h1 : 2 * c.d * c.rr * c0 ≤ 2 * c.d * c.rr * 1 :=
        mul_le_mul_of_nonneg_left hc01 (mul_pos (mul_pos two_pos hd0) hr0).le
      have h2 : c.d * c.rr ≤ 1 * c.rr := mul_le_mul_of_nonneg_right hd1 hr0.le
      have h3 : 2 * (c.d * c.rr) - c.η ≤ s := by rw [hsv]; linarith
      linarith
    have key : (s + X) ^ 2 - 2 * c.d * c.rr * (s + X) * c0 - (ρ ^ 2 - 2 * c.d * c.rr * ρ * c0) =
        (s + X - ρ) * (s + X + ρ - 2 * c.d * c.rr * c0) := by ring
    have := mul_nonneg hA hB
    linarith
  have hsR : s - c.d * c.rr * c0 ≤ R := by
    have h2s : 0 < 2 * s := by linarith
    have hLη0 : 0 ≤ L * c.η := mul_nonneg (by linarith) hη0.le
    have hdiff : (s - R) ^ 2 ≤ (c.d * c.rr) ^ 2 := by
      have h1 : s - R = c.d * c.rr - L * c.η := by rw [hsv, hRdef, hκdef]; ring
      have h2 : (c.d * c.rr - L * c.η) ^ 2 - (c.d * c.rr) ^ 2 =
          (L * c.η) * (L * c.η - 2 * (c.d * c.rr)) := by ring
      have h3 : (L * c.η) * (L * c.η - 2 * (c.d * c.rr)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hLη0 (by linarith)
      rw [h1]; linarith
    have key : 2 * s * (s - c.d * c.rr * c0) = s ^ 2 - (c.d * c.rr) ^ 2 + R ^ 2 := by
      have : 2 * s * (s - c.d * c.rr * c0) = 2 * s ^ 2 - 2 * c.d * c.rr * s * c0 := by ring
      rw [this, hc0id, hRdef]; ring
    have hexp : (s - R) ^ 2 = s ^ 2 - 2 * s * R + R ^ 2 := by ring
    have : 2 * s * (s - c.d * c.rr * c0) ≤ 2 * s * R := by rw [key]; linarith
    exact le_of_mul_le_mul_left this h2s
  have e3 : c.d ^ 2 * c.rr ^ 2 + (s + X) ^ 2 - 2 * c.d * c.rr * (s + X) * c0 ≤ (R + X) ^ 2 := by
    have h1 : c.d ^ 2 * c.rr ^ 2 + (s + X) ^ 2 - 2 * c.d * c.rr * (s + X) * c0 =
        (c.d ^ 2 * c.rr ^ 2 + s ^ 2 - 2 * c.d * c.rr * s * c0) + 2 * X * (s - c.d * c.rr * c0)
          + X ^ 2 := by ring
    have h2 : 2 * X * (s - c.d * c.rr * c0) ≤ 2 * X * R :=
      mul_le_mul_of_nonneg_left hsR (by linarith)
    have h3 : c.d ^ 2 * c.rr ^ 2 + s ^ 2 - 2 * c.d * c.rr * s * c0 = R ^ 2 := by
      rw [hc0id]; ring
    rw [h1, h3]
    have h4 : (R + X) ^ 2 = R ^ 2 + 2 * X * R + X ^ 2 := by ring
    linarith
  have hRX : R + X = c.rr + (K.l₂ - K.lw) * c.η := by
    rw [hRdef, hXdef, hκdef, hLdef, roomL]; ring
  have hlt : ‖Ψ c.O c.rr c.d c.η z‖ ^ 2 < (R + X) ^ 2 := by
    rw [hQ]; linarith
  have hRX0 : 0 ≤ R + X := by
    have : 0 ≤ κ * c.η := mul_nonneg hκ0 hη0.le
    rw [hRdef]; linarith
  rw [← hRX]
  exact lt_of_pow_lt_pow_left₀ 2 hRX0 hlt

/-- The real-number core of `exists_strip_point`: on the ray `ρ = s₀ + x`, the level
`m = r + a η` is reached at some `t = 1/√(1 + |y|²) ∈ (0, 1]`. -/
theorem strip_t_mem {d r η a x : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) (hr : 0 < r) (hη : 0 < η)
    (ha : 0 ≤ a) (hx : 0 < x) (hxη : x ≤ η) (hsm : (1 + a) * η < d * r) :
    0 < (d ^ 2 * r ^ 2 + ((1 + d) * r - η + x) ^ 2 - (r + a * η) ^ 2) /
        (2 * d * r * ((1 + d) * r - η + x)) ∧
      (d ^ 2 * r ^ 2 + ((1 + d) * r - η + x) ^ 2 - (r + a * η) ^ 2) /
        (2 * d * r * ((1 + d) * r - η + x)) ≤ 1 := by
  have haη : 0 ≤ a * η := mul_nonneg ha hη.le
  have hdr : d * r ≤ r := by nlinarith
  have hηr : η < r := by nlinarith
  have hm : r + a * η < (1 + d) * r - η + x := by nlinarith
  have hρ : 0 < (1 + d) * r - η + x := by linarith
  have hden : 0 < 2 * d * r * ((1 + d) * r - η + x) := by positivity
  have hm0 : 0 ≤ r + a * η := by linarith
  refine ⟨div_pos ?_ hden, (div_le_one hden).2 ?_⟩
  · nlinarith [mul_pos hd0 hr]
  · have h1 : 0 ≤ (1 + d) * r - η + x - d * r := by linarith
    have h2 : (1 + d) * r - η + x - d * r ≤ r + a * η := by linarith
    nlinarith [mul_le_mul h2 h2 h1 hm0]

/-- **Control for the lateral cut** (RULING_LATERAL §1). For a chart with `(1 + l₂) η < d r`
(true for `η` small), every slab `{x < δ₀}` of the region meets the lateral strip
`{‖Ψ‖ ≥ r + (l₂ − λ_w/3) η}` outside `U_lat`: at the point it returns, `‖Ψ‖ = r + (l₂ − λ_w/6) η`.
So `admSet c c.ch.region δ₀` admits fields there (the ruling's `dsF v`), while
`admSet c c.Ulat δ₀` does not (`admSet_Ulat_zero_of_level`). -/
theorem exists_strip_point_lt (hsm : (1 + K.l₂) * c.η < c.d * c.rr) {δ₀ : ℝ} (hδ : 0 < δ₀) :
    ∃ z ∈ c.ch.region, c.ch.x z < δ₀ ∧
      c.rr + (K.l₂ - K.lw / 3) * c.η < ‖Ψ c.O c.rr c.d c.η z‖ := by
  have hd0 : 0 < c.d := K.dlo_pos.trans_le c.mem.d_mem.1
  have hd1 : c.d ≤ 1 := c.mem.d_mem.2.trans K.dhi_le_one
  have hr0 : 0 < c.rr := K.rlo_pos.trans_le c.mem.rr_mem.1
  have hη0 := c.η_pos
  have hs := c.s₀_pos
  have hlw := K.lw_pos
  have hl₂ : K.lw < K.l₂ := by have := K.lateral_room; linarith [K.lt_pos]
  obtain ⟨x, hx⟩ : ∃ x, x = min (δ₀ / 2) c.η := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; exact lt_min (by linarith) hη0
  have hxδ : x < δ₀ := by rw [hx]; exact (min_le_left _ _).trans_lt (by linarith)
  have hxη : x ≤ c.η := by rw [hx]; exact min_le_right _ _
  obtain ⟨a, ha⟩ : ∃ a, a = K.l₂ - K.lw / 6 := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have hsma : (1 + a) * c.η < c.d * c.rr := by
    refine lt_of_le_of_lt ?_ hsm
    exact mul_le_mul_of_nonneg_right (by rw [ha]; linarith) hη0.le
  obtain ⟨ht0, ht1⟩ := strip_t_mem hd0 hd1 hr0 hη0 ha0 hx0 hxη hsma
  set t := (c.d ^ 2 * c.rr ^ 2 + ((1 + c.d) * c.rr - c.η + x) ^ 2 - (c.rr + a * c.η) ^ 2) /
    (2 * c.d * c.rr * ((1 + c.d) * c.rr - c.η + x)) with htdef
  set s := s₀ c.rr c.d c.η with hsdef
  have hsv : s = (1 + c.d) * c.rr - c.η := rfl
  have hlog : 0 < 1 + x / s := by have := div_pos hx0 hs; linarith
  let z : E3 := EuclideanSpace.single 0 (Real.log (1 + x / s)) +
    EuclideanSpace.single 1 (√(1 / t ^ 2 - 1))
  have hz0 : z 0 = Real.log (1 + x / s) := by simp [z]
  have hz1 : z 1 = √(1 / t ^ 2 - 1) := by simp [z]
  have hz2 : z 2 = 0 := by simp [z]
  have hexp : rexp (z 0) = 1 + x / s := by rw [hz0, Real.exp_log hlog]
  have hxz : xc c.rr c.d c.η z = x := by
    rw [xc, hexp, ← hsdef]; field_simp; ring
  have hρz : ρc c.rr c.d c.η z = (1 + c.d) * c.rr - c.η + x := by
    rw [ρc, hexp, ← hsdef, ← hsv]; field_simp
  have h1t : 0 ≤ 1 / t ^ 2 - 1 := by
    rw [sub_nonneg, le_div_iff₀ (by positivity), one_mul]
    nlinarith
  have hq : √(1 + z 1 ^ 2 + z 2 ^ 2) = 1 / t := by
    rw [hz1, hz2, Real.sq_sqrt h1t]
    rw [show 1 + (1 / t ^ 2 - 1) + (0 : ℝ) ^ 2 = (1 / t) ^ 2 by rw [one_div_pow]; ring]
    exact Real.sqrt_sq (by positivity)
  have hQ : ‖Ψ c.O c.rr c.d c.η z‖ ^ 2 = (c.rr + a * c.η) ^ 2 := by
    rw [PolarCapCollarGeom3D.norm_Ψ_sq hs z, hq, hρz]
    have hρ : 0 < (1 + c.d) * c.rr - c.η + x := by
      rw [← hsv]; linarith
    have hD : 2 * c.d * c.rr * ((1 + c.d) * c.rr - c.η + x) ≠ 0 := by positivity
    rw [div_div_eq_mul_div, div_one, htdef, mul_div_assoc', mul_div_cancel_left₀ _ hD]
    ring
  have hm0 : 0 ≤ c.rr + a * c.η := by have := mul_nonneg ha0 hη0.le; linarith
  have hN : ‖Ψ c.O c.rr c.d c.η z‖ = c.rr + a * c.η := by
    rw [← Real.sqrt_sq (norm_nonneg _), hQ, Real.sqrt_sq hm0]
  have hreg : z ∈ c.ch.region := by
    refine ⟨?_, ?_⟩
    · rw [hxz]; exact hx0
    · rw [hN, ha]
      have : (K.l₂ - K.lw / 6) * c.η < K.l₂ * c.η :=
        mul_lt_mul_of_pos_right (by linarith) hη0
      linarith
  refine ⟨z, hreg, ?_, ?_⟩
  · change xc c.rr c.d c.η z < δ₀; rw [hxz]; exact hxδ
  · rw [hN, ha]
    have : (K.l₂ - K.lw / 3) * c.η < (K.l₂ - K.lw / 6) * c.η :=
      mul_lt_mul_of_pos_right (by linarith) hη0
    linarith

/-- **Control for the lateral cut** (RULING_LATERAL §1), point form: see `exists_strip_point_lt`;
for a chart with `(1 + l₂) η < d r`, every slab `{x < δ₀}` of the region leaves `U_lat`. -/
theorem exists_strip_point (hsm : (1 + K.l₂) * c.η < c.d * c.rr) {δ₀ : ℝ} (hδ : 0 < δ₀) :
    ∃ z ∈ c.ch.region, c.ch.x z < δ₀ ∧ z ∉ c.Ulat := by
  obtain ⟨z, hz, hx, hlt⟩ := exists_strip_point_lt c hsm hδ
  exact ⟨z, hz, hx, fun h => absurd h.2 (not_lt.2 hlt.le)⟩

/-- Real powers between two positive levels: `min (a^p) (b^p) ≤ y^p ≤ a^p + b^p` on `[a, b]`. -/
theorem rpow_between {a b y p : ℝ} (ha : 0 < a) (hay : a ≤ y) (hyb : y ≤ b) :
    min (a ^ p) (b ^ p) ≤ y ^ p ∧ y ^ p ≤ a ^ p + b ^ p := by
  have hy : 0 < y := ha.trans_le hay
  have hA := Real.rpow_pos_of_pos ha p
  have hB := Real.rpow_pos_of_pos (hy.trans_le hyb) p
  rcases le_total 0 p with hp | hp
  · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow ha.le hay hp),
      (Real.rpow_le_rpow hy.le hyb hp).trans (by linarith)⟩
  · exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hy hyb hp),
      (Real.rpow_le_rpow_of_nonpos ha hay hp).trans (by linarith)⟩

/-- **Control for the lateral cut, field form** (RULING_LATERAL §1). For a chart with
`(1 + l₂) η < d r` and every `δ₀ > 0` there is an `L²` field `u` (a constant on a small ball in the
strip `{‖Ψ‖ > r + (l₂ − λ_w/3) η}`, of positive `μ_r` mass) that the old admissible set
`admSet c c.ch.region δ₀` admits and the new one `admSet c c.Ulat δ₀` does not. So `(★sol′)` on the
old set would have to bound fields that `U_lat` excludes. -/
theorem exists_strip_field (hsm : (1 + K.l₂) * c.η < c.d * c.rr) {δ₀ : ℝ} (hδ : 0 < δ₀) :
    ∃ u : c.ch.L2F K.r, u ∈ admSet c c.ch.region δ₀ ∧ u ∉ admSet c c.Ulat δ₀ := by
  obtain ⟨z₀, hz₀, hx₀, hlev⟩ := exists_strip_point_lt c hsm hδ
  have hx0pos : 0 < c.ch.x z₀ := hz₀.1
  set X := c.ch.x z₀ with hXdef
  have hxc : Continuous c.ch.x := (contDiff_xc (n := 0)).continuous
  have hΨc : Continuous fun z => ‖Ψ c.O c.rr c.d c.η z‖ := (contDiff_Ψ (n := 0)).continuous.norm
  set W : Set E3 := c.ch.region ∩ {z | c.ch.x z < δ₀} ∩
    {z | c.rr + (K.l₂ - K.lw / 3) * c.η < ‖Ψ c.O c.rr c.d c.η z‖} ∩
    {z | X / 2 < c.ch.x z ∧ c.ch.x z < 2 * X} with hWdef
  have hWo : IsOpen W :=
    ((c.ch.isOpen_region.inter (isOpen_lt hxc continuous_const)).inter
      (isOpen_lt continuous_const hΨc)).inter
      ((isOpen_lt continuous_const hxc).inter (isOpen_lt hxc continuous_const))
  have hzW : z₀ ∈ W := ⟨⟨⟨hz₀, hx₀⟩, hlev⟩, by linarith, by linarith⟩
  obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 hWo z₀ hzW
  set B := Metric.ball z₀ ε with hBdef
  have hBm : MeasurableSet B := measurableSet_ball
  set μ := c.ch.measureF K.r with hμ
  set p := 2 * K.r - 4 with hp
  -- the density on `B` lies between two positive constants
  have hdens : ∀ z ∈ B, (c.ch.dens K.r z : ℝ) = c.ch.x z ^ p := fun z hz => by
    have hzr : z ∈ c.ch.region := (hB hz).1.1.1
    have hw : 0 ≤ c.ch.weight K.r z := Real.rpow_nonneg (hB hz).1.1.1.1.le _
    simp only [ScatChart.dens, Set.indicator_of_mem hzr, Real.coe_toNNReal _ hw]
    rfl
  have hbd : ∀ z ∈ B, min ((X / 2) ^ p) ((2 * X) ^ p) ≤ c.ch.x z ^ p ∧
      c.ch.x z ^ p ≤ (X / 2) ^ p + (2 * X) ^ p := fun z hz =>
    rpow_between (by linarith) (hB hz).2.1.le (hB hz).2.2.le
  set m := min ((X / 2) ^ p) ((2 * X) ^ p) with hm
  set M := (X / 2) ^ p + (2 * X) ^ p with hM
  have hm0 : 0 < m := lt_min (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_pos_of_pos (by linarith) _)
  have hμB : μ B = ∫⁻ z in B, (c.ch.dens K.r z : ℝ≥0∞) := by
    rw [hμ, ScatChart.measureF, withDensity_apply _ hBm]
  have hfin : μ B ≠ ⊤ := by
    rw [hμB]
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal M * volume B) ?_ ?_
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
    · rw [← setLIntegral_const]
      refine setLIntegral_mono' hBm fun z hz => ?_
      rw [← ENNReal.ofReal_coe_nnreal, hdens z hz]
      exact ENNReal.ofReal_le_ofReal (hbd z hz).2
  have hpos : μ B ≠ 0 := by
    rw [hμB]
    refine (lt_of_lt_of_le ?_ (setLIntegral_mono' (f := fun _ => ENNReal.ofReal m) hBm
      fun z hz => ?_)).ne'
    · rw [setLIntegral_const]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hm0).ne' (Metric.measure_ball_pos _ _ hε).ne'
    · rw [← ENNReal.ofReal_coe_nnreal, hdens z hz]
      exact ENNReal.ofReal_le_ofReal (hbd z hz).1
  set e : Sym6 := EuclideanSpace.single 0 1 with he
  have he0 : e ≠ 0 := by
    intro h
    have := congrArg (fun v : Sym6 => v 0) h
    simp [he] at this
  have hmem : MemLp (B.indicator fun _ => e) 2 μ :=
    memLp_indicator_const 2 hBm.nullMeasurableSet e (Or.inr hfin)
  refine ⟨hmem.toLp _, ?_, ?_⟩
  · change ∀ᵐ z ∂μ, _
    filter_upwards [hmem.coeFn_toLp] with z hz hnot
    rw [hz, Set.indicator_of_notMem]
    exact fun hzB => hnot ⟨(hB hzB).1.1.2, (hB hzB).1.1.1⟩
  · intro hu
    change ∀ᵐ z ∂μ, _ at hu
    apply hpos
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hu, hmem.coeFn_toLp] with z h1 h2 hzB
    have hnU : z ∉ {w | c.ch.x w < δ₀} ∩ c.Ulat := fun h => by
      have h2 : ‖Ψ c.O c.rr c.d c.η z‖ < c.rr + (K.l₂ - K.lw / 3) * c.η := h.2.2
      exact absurd h2 (not_lt.2 (hB hzB).1.2.le)
    have := h1 hnU
    rw [h2, Set.indicator_of_mem hzB] at this
    exact he0 this

/-- **`ψ = 1` on the core `U`** (all three factors). -/
theorem psi_eq_one (hη : c.η ≤ ηLat K.toChartClass) (h₀ : SlabProfile ψ₀) (h₁ : SlabProfile ψ₁)
    {z : E3} (hz : z ∈ U c) : c.psi ψ₀ ψ₁ z = 1 := by
  have hlev := norm_Ψ_lt_of_mem_U c hη hz
  obtain ⟨hx, hy⟩ := hz
  have hX : c.psiX ψ₀ z = 1 := h₀.2.1 _ (div_nonpos_of_nonpos_of_nonneg
    (by change xc c.rr c.d c.η z - c.η - K.lt * c.η ≤ 0; linarith)
    (mul_pos K.lw_pos c.η_pos).le)
  have hL : c.psiLat ψ₁ z = 1 := h₁.2.1 _ (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (Yc_pos c hη).le)
  have hV : c.psiLev ψ₁ z = 1 := by
    refine psiLev_eq_one c h₁ (le_of_lt (hlev.trans_le ?_))
    unfold ChartAt.levA
    have := mul_pos K.lw_pos c.η_pos
    nlinarith
  simp only [ChartAt.psi, hX, hL, hV, mul_one]

/-- Off the core where `ψ_lat < 1`: `|y| > Y_c`. -/
theorem Yc_lt_of_psiLat_lt (hη : c.η ≤ ηLat K.toChartClass) (h₁ : SlabProfile ψ₁) {z : E3}
    (hz : c.psiLat ψ₁ z < 1) : c.Yc < ynorm z := by
  by_contra h
  push Not at h
  have : c.psiLat ψ₁ z = 1 := h₁.2.1 _ (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (Yc_pos c hη).le)
  linarith

end Cutoff

/-! ## Frame derivatives of `ψ` -/

section Grad

variable {K : ChartClass} (c : ChartAt K) {ψ₀ ψ₁ : ℝ → ℝ}

/-- The derivative of `|y|` off `y = 0`. -/
theorem hasFDerivAt_ynorm {z : E3} (hz : ynorm z ≠ 0) :
    HasFDerivAt ynorm ((ynorm z)⁻¹ • ((z 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) +
      (z 2) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)))) z := by
  set P1 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1
  set P2 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2
  have h1 : HasFDerivAt (fun w : E3 => w 1 ^ 2) ((2 * z 1) • P1) z := by
    have := (P1.hasFDerivAt (x := z)).pow 2
    simpa [P1] using this
  have h2 : HasFDerivAt (fun w : E3 => w 2 ^ 2) ((2 * z 2) • P2) z := by
    have := (P2.hasFDerivAt (x := z)).pow 2
    simpa [P2] using this
  have hq0 : z 1 ^ 2 + z 2 ^ 2 ≠ 0 := by
    intro h0; apply hz; unfold ynorm; rw [h0, Real.sqrt_zero]
  have hs := (h1.add h2).sqrt hq0
  have hq : 0 < √(z 1 ^ 2 + z 2 ^ 2) := Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) hq0.symm)
  refine HasFDerivAt.congr_fderiv (f := ynorm) hs ?_
  ext u
  simp only [smul_apply, add_apply, smul_eq_mul, Pi.add_apply]
  change _ = (√(z 1 ^ 2 + z 2 ^ 2))⁻¹ * _
  field_simp

/-- `|z_i| ≤ |y|` for `i = 1, 2`. -/
lemma abs_le_ynorm (z : E3) : |z 1| ≤ ynorm z ∧ |z 2| ≤ ynorm z := by
  constructor
  · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (z 2)])
  · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (z 1)])

/-- **`ψ_lat`'s frame derivatives**: `|V_j ψ_lat| ≤ D₁ x / Y_c`. -/
theorem psiLat_hasFDerivAt (hη : c.η ≤ ηLat K.toChartClass) (h₁ : SlabProfile ψ₁) {D₁ : ℝ}
    (hD₁ : ∀ s, |deriv ψ₁ s| ≤ D₁) {z : E3} (hx : 0 ≤ c.ch.x z) :
    ∃ L : E3 →L[ℝ] ℝ, HasFDerivAt (c.psiLat ψ₁) L z ∧
      ∀ j, |L (c.ch.frame z j)| ≤ D₁ * (c.Yc)⁻¹ * c.ch.x z := by
  have hY := Yc_pos c hη
  have hD0 : 0 ≤ D₁ := (abs_nonneg _).trans (hD₁ 0)
  by_cases hz : ynorm z < c.Yc
  · have hev : c.psiLat ψ₁ =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [(continuous_ynorm.tendsto z).eventually (eventually_lt_nhds hz)] with y hy
      exact h₁.2.1 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hY.le)
    refine ⟨0, (hasFDerivAt_const (1 : ℝ) z).congr_of_eventuallyEq hev, fun j => ?_⟩
    simpa using (by positivity : (0 : ℝ) ≤ D₁ * (c.Yc)⁻¹ * c.ch.x z)
  · push Not at hz
    have hz0 : ynorm z ≠ 0 := by linarith
    set Ly := (ynorm z)⁻¹ • ((z 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) +
      (z 2) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)))
    have hs : HasFDerivAt (fun y => (ynorm y - c.Yc) / c.Yc) ((c.Yc)⁻¹ • Ly) z := by
      have := ((hasFDerivAt_ynorm hz0).sub_const c.Yc).const_mul (c.Yc)⁻¹
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_) |>.congr_fderiv ?_
      · simp only [div_eq_inv_mul]
      · ext u; simp [Ly]
    have hψ : HasDerivAt ψ₁ (deriv ψ₁ ((ynorm z - c.Yc) / c.Yc)) ((ynorm z - c.Yc) / c.Yc) :=
      ((h₁.1.differentiable (by simp)) _).hasDerivAt
    refine ⟨_, hψ.comp_hasFDerivAt z hs, fun j => ?_⟩
    have hLy : |Ly (c.ch.frame z j)| ≤ c.ch.x z := by
      have hyp : 0 < ynorm z := lt_of_le_of_ne (PolarCapCollarGeom3D.ynorm_nonneg z) hz0.symm
      obtain ⟨a1, a2⟩ := abs_le_ynorm z
      change |(ynorm z)⁻¹ * (z 1 * frame c.rr c.d c.η z j 1 + z 2 * frame c.rr c.d c.η z j 2)| ≤
        xc c.rr c.d c.η z
      rw [frame_apply, frame_apply]
      fin_cases j <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, one_ne_zero, ↓reduceIte,
          scale, mul_zero, Fin.reduceEq, add_zero, zero_add, abs_zero, abs_mul, abs_inv]
      all_goals first
        | exact hx
        | (simp only [abs_of_nonneg (show 0 ≤ xc c.rr c.d c.η z from hx), abs_of_pos hyp]
           rw [inv_mul_le_iff₀ hyp]
           first
             | exact mul_le_mul_of_nonneg_right a1 (show 0 ≤ xc c.rr c.d c.η z from hx)
             | exact mul_le_mul_of_nonneg_right a2 (show 0 ≤ xc c.rr c.d c.η z from hx))
    simp only [smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hY]
    calc |deriv ψ₁ ((ynorm z - c.Yc) / c.Yc)| * ((c.Yc)⁻¹ * |Ly (c.ch.frame z j)|)
        ≤ D₁ * ((c.Yc)⁻¹ * c.ch.x z) := by gcongr; exact hD₁ _
      _ = D₁ * (c.Yc)⁻¹ * c.ch.x z := by ring

/-- **`ψX`'s frame derivatives**: `|V_j ψX| ≤ D₀ x² / (λ_w η)`. -/
theorem psiX_hasFDerivAt (h₀ : SlabProfile ψ₀) {D₀ : ℝ} (hD₀ : ∀ s, |deriv ψ₀ s| ≤ D₀)
    (z : E3) :
    ∃ L : E3 →L[ℝ] ℝ, HasFDerivAt (c.psiX ψ₀) L z ∧
      ∀ j, |L (c.ch.frame z j)| ≤ D₀ * (K.lw * c.η)⁻¹ * c.ch.x z ^ 2 := by
  have hb : 0 < K.lw * c.η := mul_pos K.lw_pos c.η_pos
  have hD0 : 0 ≤ D₀ := (abs_nonneg _).trans (hD₀ 0)
  set u : E3 → ℝ := fun y => (c.ch.x y - c.η - K.lt * c.η) / (K.lw * c.η)
  have hxd : HasFDerivAt (xc c.rr c.d c.η) (fderiv ℝ (xc c.rr c.d c.η) z) z :=
    ((contDiff_xc (n := 1)).differentiable one_ne_zero z).hasFDerivAt
  have hu : HasFDerivAt u ((K.lw * c.η)⁻¹ • fderiv ℝ (xc c.rr c.d c.η) z) z := by
    have := ((hxd.sub_const c.η).sub_const (K.lt * c.η)).const_mul (K.lw * c.η)⁻¹
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_) |>.congr_fderiv ?_
    · simp only [u, div_eq_inv_mul]; rfl
    · ext v; simp
  have hψ : HasDerivAt ψ₀ (deriv ψ₀ (u z)) (u z) :=
    ((h₀.1.differentiable (by simp)) _).hasDerivAt
  refine ⟨_, hψ.comp_hasFDerivAt z hu, fun j => ?_⟩
  simp only [smul_apply, smul_eq_mul]
  rw [CollarDecayDsF3D.chart_fderiv_x_frame c z j]
  by_cases hj : j = 0
  · simp only [hj, ite_true, abs_mul, abs_inv, abs_of_pos hb, abs_of_nonneg (sq_nonneg (c.ch.x z))]
    calc |deriv ψ₀ (u z)| * ((K.lw * c.η)⁻¹ * c.ch.x z ^ 2) ≤
        D₀ * ((K.lw * c.η)⁻¹ * c.ch.x z ^ 2) := by gcongr; exact hD₀ _
      _ = _ := by ring
  · simp only [hj, ite_false, mul_zero, abs_zero]
    positivity

/-- The bound on the frame derivatives of `ψX ψ_lat` (the first two factors). -/
def psiBound2 (c : ChartAt K) (D₀ D₁ : ℝ) : ℝ :=
  D₀ * (1 + K.l₂) ^ 2 * c.η / K.lw + D₁ * (1 + K.l₂) * c.η / c.Yc

/-- **The frame derivatives of `ψX ψ_lat` on the region**: `|V_j (ψX ψ_lat)| ≤ psiBound2`. -/
theorem psi2_hasFDerivAt (hη : c.η ≤ ηLat K.toChartClass) (h₀ : SlabProfile ψ₀)
    (h₁ : SlabProfile ψ₁) {D₀ D₁ : ℝ} (hD₀ : ∀ s, |deriv ψ₀ s| ≤ D₀)
    (hD₁ : ∀ s, |deriv ψ₁ s| ≤ D₁) {z : E3} (hz : z ∈ c.ch.region) :
    ∃ L : E3 →L[ℝ] ℝ, HasFDerivAt (fun y => c.psiX ψ₀ y * c.psiLat ψ₁ y) L z ∧
      ∀ j, |L (c.ch.frame z j)| ≤ psiBound2 c D₀ D₁ := by
  obtain ⟨hx0, hx1⟩ := (CollarDecayDsF3D.chart_x_lt_of_mem_region c) hz
  have hY := Yc_pos c hη
  have hD00 : 0 ≤ D₀ := (abs_nonneg _).trans (hD₀ 0)
  have hD10 : 0 ≤ D₁ := (abs_nonneg _).trans (hD₁ 0)
  obtain ⟨LX, hLX, hbX⟩ := psiX_hasFDerivAt c h₀ hD₀ z
  obtain ⟨LL, hLL, hbL⟩ := psiLat_hasFDerivAt c hη h₁ hD₁ hx0.le
  refine ⟨_, hLX.mul hLL, fun j => ?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul]
  obtain ⟨a0, a1⟩ := h₀.2.2.2 ((c.ch.x z - c.η - K.lt * c.η) / (K.lw * c.η))
  obtain ⟨b0, b1⟩ := h₁.2.2.2 ((ynorm z - c.Yc) / c.Yc)
  have hX : |c.psiX ψ₀ z| ≤ 1 := abs_le.2 ⟨by change -1 ≤ ψ₀ _; linarith, a1⟩
  have hL : |c.psiLat ψ₁ z| ≤ 1 := abs_le.2 ⟨by change -1 ≤ ψ₁ _; linarith, b1⟩
  have hb : 0 < K.lw * c.η := mul_pos K.lw_pos c.η_pos
  have e1 : D₀ * (K.lw * c.η)⁻¹ * c.ch.x z ^ 2 ≤ D₀ * (1 + K.l₂) ^ 2 * c.η / K.lw := by
    have hsq : c.ch.x z ^ 2 ≤ ((1 + K.l₂) * c.η) ^ 2 := pow_le_pow_left₀ hx0.le hx1.le 2
    calc D₀ * (K.lw * c.η)⁻¹ * c.ch.x z ^ 2 ≤ D₀ * (K.lw * c.η)⁻¹ * ((1 + K.l₂) * c.η) ^ 2 := by
          gcongr
      _ = D₀ * (1 + K.l₂) ^ 2 * c.η / K.lw := by
          have := c.η_pos; have := K.lw_pos; field_simp
  have e2 : D₁ * (c.Yc)⁻¹ * c.ch.x z ≤ D₁ * (1 + K.l₂) * c.η / c.Yc := by
    calc D₁ * (c.Yc)⁻¹ * c.ch.x z ≤ D₁ * (c.Yc)⁻¹ * ((1 + K.l₂) * c.η) := by gcongr
      _ = _ := by field_simp
  calc |c.psiX ψ₀ z * LL (c.ch.frame z j) + c.psiLat ψ₁ z * LX (c.ch.frame z j)|
      ≤ |c.psiX ψ₀ z| * |LL (c.ch.frame z j)| + |c.psiLat ψ₁ z| * |LX (c.ch.frame z j)| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ 1 * (D₁ * (c.Yc)⁻¹ * c.ch.x z) + 1 * (D₀ * (K.lw * c.η)⁻¹ * c.ch.x z ^ 2) := by
        gcongr
        · exact hbL j
        · exact hbX j
    _ ≤ psiBound2 c D₀ D₁ := by unfold psiBound2; linarith

/-! ### The level factor `ψ_lev` -/

/-- A directional derivative of a differentiable function, as the derivative along the line. -/
lemma fderiv_eq_of_line {f : E3 → ℝ} {z : E3} (hf : DifferentiableAt ℝ f z) (v : E3) {D : ℝ}
    (hD : HasDerivAt (fun t : ℝ => f (z + t • v)) D 0) : fderiv ℝ f z v = D := by
  have h1 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have h2 : HasDerivAt (fun t : ℝ => f (z + t • v)) (fderiv ℝ f z v) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)
  exact h2.unique hD

/-- The squared level `Q = ‖Ψ‖²`. -/
def levQ (c : ChartAt K) (z : E3) : ℝ := ‖Ψ c.O c.rr c.d c.η z‖ ^ 2

theorem contDiff_levQ : ContDiff ℝ ∞ (levQ c) :=
  (contDiff_norm_sq ℝ).comp contDiff_Ψ

lemma line_coord (z : E3) (t : ℝ) (i j : Fin 3) :
    (z + t • e i) j = z j + if j = i then t else 0 := by
  simp [e_apply]

/-- `∂_{w₀} Q = 2 ρ² − 2 d r ρ / q`, `q = √(1 + |y|²)`. -/
theorem fderiv_levQ_e0 (z : E3) :
    fderiv ℝ (levQ c) z (e 0) = 2 * ρc c.rr c.d c.η z ^ 2 -
      2 * c.d * c.rr * ρc c.rr c.d c.η z / √(1 + z 1 ^ 2 + z 2 ^ 2) := by
  have hs := c.s₀_pos
  refine fderiv_eq_of_line ((contDiff_levQ c).differentiable (by simp) z) _ ?_
  set q := √(1 + z 1 ^ 2 + z 2 ^ 2)
  have hE : HasDerivAt (fun t : ℝ => s₀ c.rr c.d c.η * rexp (z 0 + t))
      (s₀ c.rr c.d c.η * rexp (z 0 + 0)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_add (z 0)).exp.const_mul _).congr_deriv (by simp)
  have hfun : (fun t : ℝ => levQ c (z + t • e 0)) = fun t =>
      c.d ^ 2 * c.rr ^ 2 + (s₀ c.rr c.d c.η * rexp (z 0 + t)) ^ 2 -
        2 * c.d * c.rr * (s₀ c.rr c.d c.η * rexp (z 0 + t)) / q := by
    funext t
    rw [levQ, PolarCapCollarGeom3D.norm_Ψ_sq hs]
    simp [ρc, q, e_apply]
  rw [hfun]
  have := ((hE.pow 2).const_add (c.d ^ 2 * c.rr ^ 2)).sub
    ((hE.const_mul (2 * c.d * c.rr)).div_const q)
  refine this.congr_deriv ?_
  simp only [ρc, add_zero]
  ring

/-- `∂_{w_i} Q = 2 d r ρ w_i / q³` for `i = 1, 2`. -/
theorem fderiv_levQ_ei (z : E3) {i : Fin 3} (hi : i ≠ 0) :
    fderiv ℝ (levQ c) z (e i) = 2 * c.d * c.rr * ρc c.rr c.d c.η z * z i /
      √(1 + z 1 ^ 2 + z 2 ^ 2) ^ 3 := by
  have hs := c.s₀_pos
  refine fderiv_eq_of_line ((contDiff_levQ c).differentiable (by simp) z) _ ?_
  set ρ := ρc c.rr c.d c.η z
  set f : ℝ → ℝ := fun t => 1 + (z 1 + if (1 : Fin 3) = i then t else 0) ^ 2 +
    (z 2 + if (2 : Fin 3) = i then t else 0) ^ 2 with hf
  have hρline : ∀ t : ℝ, ρc c.rr c.d c.η (z + t • e i) = ρ := fun t => by
    simp [ρc, ρ, e_apply, Ne.symm hi]
  have hfun : (fun t : ℝ => levQ c (z + t • e i)) = fun t =>
      c.d ^ 2 * c.rr ^ 2 + ρ ^ 2 - 2 * c.d * c.rr * ρ / √(f t) := by
    funext t
    rw [levQ, PolarCapCollarGeom3D.norm_Ψ_sq hs, hρline]
    simp only [line_coord, hf]
  rw [hfun]
  have hf0 : f 0 = 1 + z 1 ^ 2 + z 2 ^ 2 := by simp [hf]
  have hfpos : 0 < f 0 := by rw [hf0]; positivity
  have hfd : HasDerivAt f (2 * z i) 0 := by
    fin_cases i
    · exact absurd rfl hi
    · have := ((((hasDerivAt_id (0 : ℝ)).const_add (z 1)).pow 2).const_add 1).add_const (z 2 ^ 2)
      refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp [hf]
    · have := (((hasDerivAt_id (0 : ℝ)).const_add (z 2)).pow 2).const_add (1 + z 1 ^ 2)
      refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp [hf]
  have hsq := hfd.sqrt hfpos.ne'
  have hq0 : 0 < √(f 0) := Real.sqrt_pos.2 hfpos
  have := (hasDerivAt_const (0 : ℝ) (c.d ^ 2 * c.rr ^ 2 + ρ ^ 2)).sub
    ((hasDerivAt_const (0 : ℝ) (2 * c.d * c.rr * ρ)).div hsq hq0.ne')
  refine this.congr_deriv ?_
  rw [← hf0]
  have hq2 : √(f 0) ^ 2 = f 0 := Real.sq_sqrt hfpos.le
  field_simp
  rw [hq2]
  ring

/-- A real inequality for the lateral frame directions: with `D = d r ρ`, `q = √(1 + a² + b²)`
and `Q = d² r² + ρ² − 2 D / q`, `(D a / q³)² ≤ D (Q − (ρ − d r)²)`. -/
lemma lat_sq_le {D a b q : ℝ} (hq : q = √(1 + a ^ 2 + b ^ 2)) :
    (D * a / q ^ 3) ^ 2 ≤ D * (2 * D * (1 - 1 / q)) := by
  have hq2 : q ^ 2 = 1 + a ^ 2 + b ^ 2 := by rw [hq]; exact Real.sq_sqrt (by positivity)
  have hq1 : 1 ≤ q := by
    rw [hq]; exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg a, sq_nonneg b])
  have hq0 : 0 < q := by linarith
  have ha : a ^ 2 ≤ (q - 1) * (q + 1) := by nlinarith [sq_nonneg b]
  -- `a² / q⁶ ≤ 2 (q − 1)/q`
  have key : a ^ 2 / q ^ 6 ≤ 2 * (1 - 1 / q) := by
    rw [div_le_iff₀ (by positivity)]
    have : 2 * (1 - 1 / q) * q ^ 6 = 2 * (q - 1) * q ^ 5 := by field_simp
    rw [this]
    have h5 : q + 1 ≤ 2 * q ^ 5 := by
      have : q ≤ q ^ 5 := le_self_pow₀ hq1 (by norm_num)
      nlinarith
    have hq10 : 0 ≤ q - 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h5 hq10]
  calc (D * a / q ^ 3) ^ 2 = D ^ 2 * (a ^ 2 / q ^ 6) := by field_simp
    _ ≤ D ^ 2 * (2 * (1 - 1 / q)) := mul_le_mul_of_nonneg_left key (sq_nonneg D)
    _ = D * (2 * D * (1 - 1 / q)) := by ring

/-- The class constant of the level factor's frame derivatives. -/
def Kq (K : ChartClass) : ℝ :=
  (1 + K.l₂) ^ 2 * (3 * K.rhi + K.l₂) +
    (1 + K.l₂) * √(K.rhi * (2 * K.rhi + K.l₂) * ((1 + K.l₂) * (2 * K.rhi + K.l₂)))

lemma Kq_nonneg (K : ChartClass) : 0 ≤ Kq K := by
  have hl := K.l₂_pos
  have hr := K.rlo_pos.trans_le K.rlo_le
  have h1 : 0 ≤ 1 + K.l₂ := by linarith
  have h2 : 0 ≤ 3 * K.rhi + K.l₂ := by linarith
  exact add_nonneg (mul_nonneg (sq_nonneg _) h2) (mul_nonneg h1 (Real.sqrt_nonneg _))

/-- The radial frame direction, in real numbers: `|x²/ρ · (2ρ² − 2 D₀ ρ / q)| ≤ 2 x² (ρ + D₀)`. -/
lemma frame0_le {x ρ D₀ q : ℝ} (hρ : 0 < ρ) (hq : 1 ≤ q) (hD : 0 ≤ D₀) :
    |x ^ 2 / ρ * (2 * ρ ^ 2 - 2 * D₀ * ρ / q)| ≤ 2 * x ^ 2 * (ρ + D₀) := by
  have hq0 : 0 < q := by linarith
  have heq : x ^ 2 / ρ * (2 * ρ ^ 2 - 2 * D₀ * ρ / q) = 2 * x ^ 2 * (ρ - D₀ / q) := by
    field_simp
  rw [heq, abs_mul, abs_of_nonneg (by positivity)]
  have h1 : 0 ≤ D₀ / q := div_nonneg hD hq0.le
  have h2 : D₀ / q ≤ D₀ := div_le_self hD hq
  have hab : |ρ - D₀ / q| ≤ ρ + D₀ := by
    rw [abs_le]; constructor <;> linarith
  exact mul_le_mul_of_nonneg_left hab (by positivity)

/-- The lateral frame directions, in real numbers: `|x · 2 D a / q³| ≤ 2 x √(D G)` when
`2 D (1 − 1/q) ≤ G` (`lat_sq_le`). -/
lemma framei_le {x D a b q G : ℝ} (hx : 0 ≤ x) (hD : 0 ≤ D) (hq : q = √(1 + a ^ 2 + b ^ 2))
    (hG : 2 * D * (1 - 1 / q) ≤ G) : |x * (2 * D * a / q ^ 3)| ≤ 2 * x * √(D * G) := by
  have hsq := lat_sq_le (D := D) hq
  have h1 : (D * a / q ^ 3) ^ 2 ≤ D * G := hsq.trans (mul_le_mul_of_nonneg_left hG hD)
  have h2 : |D * a / q ^ 3| ≤ √(D * G) := Real.abs_le_sqrt h1
  have : x * (2 * D * a / q ^ 3) = 2 * x * (D * a / q ^ 3) := by ring
  rw [this, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **The frame derivatives of `Q = ‖Ψ‖²` on the region**: `|V_j Q| ≤ 2 K_q η^{3/2}`
(for `η ≤ min ηLat 1`). `V₀ Q = 2 x² (ρ − d r / q)`; `V_i Q = x · 2 d r ρ w_i / q³` and
`(d r ρ w_i/q³)² ≤ d r ρ (Q − (ρ − d r)²) = O(η)` since `r − η ≤ ρ − d r` and `Q < (r + l₂ η)²`. -/
theorem levQ_frame_le (hη : c.η ≤ ηLat K.toChartClass) (hη1 : c.η ≤ 1) {z : E3}
    (hz : z ∈ c.ch.region) (j : Fin 3) :
    |fderiv ℝ (levQ c) z (c.ch.frame z j)| ≤ 2 * Kq K * (c.η * √c.η) := by
  obtain ⟨hx0, hx1⟩ := (CollarDecayDsF3D.chart_x_lt_of_mem_region c) hz
  change 0 < xc c.rr c.d c.η z at hx0
  change xc c.rr c.d c.η z < (1 + K.l₂) * c.η at hx1
  have hd0 : 0 < c.d := K.dlo_pos.trans_le c.mem.d_mem.1
  have hd1 : c.d ≤ 1 := c.mem.d_mem.2.trans K.dhi_le_one
  have hr0 : 0 < c.rr := K.rlo_pos.trans_le c.mem.rr_mem.1
  have hrhi : c.rr ≤ K.rhi := c.mem.rr_mem.2
  have hη0 := c.η_pos
  have hs := c.s₀_pos
  have hl₂ := K.l₂_pos
  have hL := roomL_gt K.toChartClass
  have hηr : c.η ≤ c.rr := by
    have h2 := eta_le_of_ηLat c hη
    exact SmallEtaChartFamily3D.le_r_of_small hd0 hd1 hr0 (by linarith) h2
  have hρx : ρc c.rr c.d c.η z = s₀ c.rr c.d c.η + xc c.rr c.d c.η z := ρc_eq z
  have hsv : s₀ c.rr c.d c.η = (1 + c.d) * c.rr - c.η := rfl
  have hρ0 : 0 < ρc c.rr c.d c.η z := ρc_pos hs z
  have hq1 : 1 ≤ √(1 + z 1 ^ 2 + z 2 ^ 2) :=
    Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (z 1), sq_nonneg (z 2)])
  have hQ := PolarCapCollarGeom3D.norm_Ψ_sq (O := c.O) hs z
  have hQlt : ‖Ψ c.O c.rr c.d c.η z‖ ^ 2 < (c.rr + K.l₂ * c.η) ^ 2 :=
    pow_lt_pow_left₀ hz.2 (norm_nonneg _) two_ne_zero
  have hframe : c.ch.frame z j = scale c.rr c.d c.η z j • e j := rfl
  rw [hframe, map_smul, smul_eq_mul]
  -- numeric facts, with the chart quantities as plain reals
  have hsqη : c.η ≤ √c.η := by
    have h := Real.sqrt_le_sqrt hη1
    rw [Real.sqrt_one] at h
    calc c.η = √c.η * √c.η := (Real.mul_self_sqrt hη0.le).symm
      _ ≤ √c.η * 1 := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
      _ = √c.η := mul_one _
  have hh0 : 0 ≤ c.η * √c.η := mul_nonneg hη0.le (Real.sqrt_nonneg _)
  have hl1 : 0 ≤ 1 + K.l₂ := by linarith
  have hrhi0 : 0 ≤ K.rhi := by linarith
  have hdr : c.d * c.rr ≤ K.rhi := by
    have := mul_le_mul_of_nonneg_right hd1 hr0.le; linarith
  have hdr0 : 0 ≤ c.d * c.rr := (mul_pos hd0 hr0).le
  have hlη : K.l₂ * c.η ≤ K.l₂ := mul_le_of_le_one_right hl₂.le hη1
  by_cases hj : j = 0
  · subst hj
    rw [fderiv_levQ_e0 c z]
    simp only [scale, ite_true]
    generalize hX : xc c.rr c.d c.η z = x at *
    generalize hR : ρc c.rr c.d c.η z = ρ at *
    generalize √(1 + z 1 ^ 2 + z 2 ^ 2) = q at *
    have hb := frame0_le (x := x) hρ0 hq1 (D₀ := c.d * c.rr) hdr0
    have e1 : 2 * c.d * c.rr * ρ / q = 2 * (c.d * c.rr) * ρ / q := by ring
    rw [e1]
    refine hb.trans ?_
    have hρle : ρ + c.d * c.rr ≤ 3 * K.rhi + K.l₂ := by
      have e1 : (1 + c.d) * c.rr = c.rr + c.d * c.rr := by ring
      have e2 : (1 + K.l₂) * c.η = c.η + K.l₂ * c.η := by ring
      rw [hρx, hsv]; linarith
    have hx2 : x ^ 2 ≤ (1 + K.l₂) ^ 2 * (c.η * √c.η) := by
      have h1 := pow_le_pow_left₀ hx0.le hx1.le 2
      have h2 : c.η ^ 2 ≤ c.η * √c.η := by rw [sq]; exact mul_le_mul_of_nonneg_left hsqη hη0.le
      calc x ^ 2 ≤ ((1 + K.l₂) * c.η) ^ 2 := h1
        _ = (1 + K.l₂) ^ 2 * c.η ^ 2 := by ring
        _ ≤ (1 + K.l₂) ^ 2 * (c.η * √c.η) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    have hB : 0 ≤ (1 + K.l₂) *
        √(K.rhi * (2 * K.rhi + K.l₂) * ((1 + K.l₂) * (2 * K.rhi + K.l₂))) :=
      mul_nonneg hl1 (Real.sqrt_nonneg _)
    have hprod : 2 * x ^ 2 * (ρ + c.d * c.rr) ≤
        2 * ((1 + K.l₂) ^ 2 * (c.η * √c.η)) * (3 * K.rhi + K.l₂) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hx2 two_pos.le) hρle (by linarith)
        (by have := mul_nonneg (sq_nonneg (1 + K.l₂)) hh0; linarith)
    refine hprod.trans ?_
    unfold Kq
    have := mul_nonneg hB hh0
    nlinarith
  · rw [fderiv_levQ_ei c z hj]
    simp only [scale, hj, ite_false]
    have hb2 : ∃ b, √(1 + z 1 ^ 2 + z 2 ^ 2) = √(1 + z j ^ 2 + b ^ 2) := by
      fin_cases j
      · exact absurd rfl hj
      · exact ⟨z 2, rfl⟩
      · exact ⟨z 1, by simp only [Fin.reduceFinMk, Fin.isValue]; ring_nf⟩
    obtain ⟨b, hb⟩ := hb2
    have hQ' : ‖Ψ c.O c.rr c.d c.η z‖ ^ 2 = c.d ^ 2 * c.rr ^ 2 + ρc c.rr c.d c.η z ^ 2 -
        2 * (c.d * c.rr * ρc c.rr c.d c.η z) / √(1 + z 1 ^ 2 + z 2 ^ 2) := by rw [hQ]; ring
    generalize hX : xc c.rr c.d c.η z = x at *
    generalize hR : ρc c.rr c.d c.η z = ρ at *
    generalize hqq : √(1 + z 1 ^ 2 + z 2 ^ 2) = q at *
    generalize hNQ : ‖Ψ c.O c.rr c.d c.η z‖ ^ 2 = Q at *
    have hq0 : 0 < q := by linarith
    set D := c.d * c.rr * ρ with hDdef
    have hD0 : 0 ≤ D := mul_nonneg hdr0 hρ0.le
    have hρdr : c.rr - c.η ≤ ρ - c.d * c.rr := by rw [hρx, hsv]; linarith
    have hG : 2 * D * (1 - 1 / q) ≤ (1 + K.l₂) * (2 * K.rhi + K.l₂) * c.η := by
      have e1 : 2 * D * (1 - 1 / q) = Q - (ρ - c.d * c.rr) ^ 2 := by
        rw [hQ', hDdef]; field_simp; ring
      have e2 : (c.rr - c.η) ^ 2 ≤ (ρ - c.d * c.rr) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hρdr 2
      have e3 : (c.rr + K.l₂ * c.η) ^ 2 - (c.rr - c.η) ^ 2 =
          (1 + K.l₂) * c.η * (2 * c.rr + (K.l₂ - 1) * c.η) := by ring
      have e4 : (1 + K.l₂) * c.η * (2 * c.rr + (K.l₂ - 1) * c.η) ≤
          (1 + K.l₂) * c.η * (2 * K.rhi + K.l₂) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hl1 hη0.le)
      have e5 : (1 + K.l₂) * c.η * (2 * K.rhi + K.l₂) =
          (1 + K.l₂) * (2 * K.rhi + K.l₂) * c.η := by ring
      linarith
    have hfi := framei_le (x := x) (a := z j) (b := b) hx0.le hD0 hb hG
    have e6 : x * (2 * c.d * c.rr * ρ * z j / q ^ 3) = x * (2 * D * z j / q ^ 3) := by
      rw [hDdef]; ring
    rw [e6]
    refine hfi.trans ?_
    have hρle : ρ ≤ 2 * K.rhi + K.l₂ := by
      have e1 : (1 + c.d) * c.rr = c.rr + c.d * c.rr := by ring
      have e2 : (1 + K.l₂) * c.η = c.η + K.l₂ * c.η := by ring
      rw [hρx, hsv]; linarith
    have hDle : D ≤ K.rhi * (2 * K.rhi + K.l₂) :=
      mul_le_mul hdr hρle hρ0.le hrhi0
    obtain ⟨M, hM⟩ : ∃ M, M = K.rhi * (2 * K.rhi + K.l₂) * ((1 + K.l₂) * (2 * K.rhi + K.l₂)) :=
      ⟨_, rfl⟩
    have h2r : 0 ≤ 2 * K.rhi + K.l₂ := by linarith
    have hg0 : 0 ≤ (1 + K.l₂) * (2 * K.rhi + K.l₂) * c.η :=
      mul_nonneg (mul_nonneg hl1 h2r) hη0.le
    have hprod : D * ((1 + K.l₂) * (2 * K.rhi + K.l₂) * c.η) ≤ M * c.η := by
      calc D * ((1 + K.l₂) * (2 * K.rhi + K.l₂) * c.η)
          ≤ K.rhi * (2 * K.rhi + K.l₂) * ((1 + K.l₂) * (2 * K.rhi + K.l₂) * c.η) :=
            mul_le_mul_of_nonneg_right hDle hg0
        _ = M * c.η := by rw [hM]; ring
    have hsqrt : √(D * ((1 + K.l₂) * (2 * K.rhi + K.l₂) * c.η)) ≤ √M * √c.η := by
      rw [← Real.sqrt_mul' _ hη0.le]; exact Real.sqrt_le_sqrt hprod
    have hx' : 2 * x ≤ 2 * ((1 + K.l₂) * c.η) := by linarith
    calc 2 * x * √(D * ((1 + K.l₂) * (2 * K.rhi + K.l₂) * c.η))
        ≤ 2 * ((1 + K.l₂) * c.η) * (√M * √c.η) :=
          mul_le_mul hx' hsqrt (Real.sqrt_nonneg _) (by have := mul_nonneg hl1 hη0.le; linarith)
      _ = 2 * ((1 + K.l₂) * √M) * (c.η * √c.η) := by ring
      _ ≤ 2 * Kq K * (c.η * √c.η) := by
          have hA : 0 ≤ (1 + K.l₂) ^ 2 * (3 * K.rhi + K.l₂) :=
            mul_nonneg (sq_nonneg _) (by linarith)
          have h1 := mul_nonneg hA hh0
          have hK : Kq K = (1 + K.l₂) ^ 2 * (3 * K.rhi + K.l₂) + (1 + K.l₂) * √M := by
            rw [hM]; rfl
          rw [hK]
          have e : 2 * ((1 + K.l₂) ^ 2 * (3 * K.rhi + K.l₂) + (1 + K.l₂) * √M) * (c.η * √c.η) =
              2 * ((1 + K.l₂) * √M) * (c.η * √c.η) +
                2 * ((1 + K.l₂) ^ 2 * (3 * K.rhi + K.l₂) * (c.η * √c.η)) := by ring
          rw [e]; linarith

/-- The class-uniform bound on the frame derivatives of `ψ_lev`:
`D₁ · (3 K_q / (λ_w r_lo)) · √η`. -/
def levBound (c : ChartAt K) (D₁ : ℝ) : ℝ := D₁ * (3 * Kq K / (K.lw * K.rlo)) * √c.η

/-- **`ψ_lev`'s frame derivatives** on the region: `|V_j ψ_lev| ≤ D₁ |V_j Q| / (levB² − levA²)`
and `levB² − levA² ≥ (2/3) λ_w r_lo η`. -/
theorem psiLev_hasFDerivAt (hη : c.η ≤ ηLat K.toChartClass) (hη1 : c.η ≤ 1)
    (h₁ : SlabProfile ψ₁) {D₁ : ℝ} (hD₁ : ∀ s, |deriv ψ₁ s| ≤ D₁) {z : E3}
    (hz : z ∈ c.ch.region) :
    ∃ L : E3 →L[ℝ] ℝ, HasFDerivAt (c.psiLev ψ₁) L z ∧
      ∀ j, |L (c.ch.frame z j)| ≤ levBound c D₁ := by
  have hD10 : 0 ≤ D₁ := (abs_nonneg _).trans (hD₁ 0)
  set Δ := c.levB ^ 2 - c.levA ^ 2 with hΔ
  have hΔ0 : 0 < Δ := levGap_pos c
  have hQd : HasFDerivAt (levQ c) (fderiv ℝ (levQ c) z) z :=
    ((contDiff_levQ c).differentiable (by simp) z).hasFDerivAt
  set u : E3 → ℝ := fun y => (levQ c y - c.levA ^ 2) / Δ with hu
  have hud : HasFDerivAt u (Δ⁻¹ • fderiv ℝ (levQ c) z) z := by
    have := (hQd.sub_const (c.levA ^ 2)).const_mul Δ⁻¹
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_) |>.congr_fderiv ?_
    · simp only [hu, div_eq_inv_mul]
    · ext v; simp
  have hψ : HasDerivAt ψ₁ (deriv ψ₁ (u z)) (u z) :=
    ((h₁.1.differentiable (by simp)) _).hasDerivAt
  have hfun : c.psiLev ψ₁ = ψ₁ ∘ u := by
    funext y; simp only [ChartAt.psiLev, Function.comp, hu, levQ, hΔ]
  refine ⟨_, hfun ▸ hψ.comp_hasFDerivAt z hud, fun j => ?_⟩
  simp only [smul_apply, smul_eq_mul]
  have hQ := levQ_frame_le c hη hη1 hz j
  -- `Δ ≥ (2/3) λ_w r_lo η`
  have hΔge : 2 / 3 * (K.lw * K.rlo) * c.η ≤ Δ := by
    have hr := c.mem.rr_mem.1
    have hA := levA_pos c
    have hAB : c.levB - c.levA = K.lw * c.η / 3 := by
      unfold ChartAt.levA ChartAt.levB; ring
    have hsum : 2 * K.rlo ≤ c.levA + c.levB := by
      have := levA_lt_levB c
      have : K.rlo ≤ c.levA := by
        unfold ChartAt.levA
        have : 0 ≤ (K.l₂ - 2 * K.lw / 3) * c.η :=
          (mul_pos (by linarith [K.lateral_room, K.lt_pos, K.lw_pos]) c.η_pos).le
        linarith
      linarith
    have : Δ = (c.levB - c.levA) * (c.levA + c.levB) := by rw [hΔ]; ring
    rw [this, hAB]
    have := mul_pos K.lw_pos c.η_pos
    nlinarith
  have hlw := K.lw_pos; have hrlo := K.rlo_pos; have hη0 := c.η_pos
  have hKq := Kq_nonneg K
  calc |deriv ψ₁ (u z) * (Δ⁻¹ * fderiv ℝ (levQ c) z (c.ch.frame z j))|
      = |deriv ψ₁ (u z)| * (Δ⁻¹ * |fderiv ℝ (levQ c) z (c.ch.frame z j)|) := by
        rw [abs_mul, abs_mul, abs_inv, abs_of_pos hΔ0]
    _ ≤ D₁ * (Δ⁻¹ * (2 * Kq K * (c.η * √c.η))) := by gcongr; exact hD₁ _
    _ ≤ D₁ * ((2 / 3 * (K.lw * K.rlo) * c.η)⁻¹ * (2 * Kq K * (c.η * √c.η))) := by
        gcongr
    _ = levBound c D₁ := by
        unfold levBound
        field_simp

/-- The bound `A` on the frame derivatives of `ψ = ψX ψ_lat ψ_lev` (and of `χ = 1 - ψ`). -/
def psiBound (c : ChartAt K) (D₀ D₁ : ℝ) : ℝ := psiBound2 c D₀ D₁ + levBound c D₁

lemma psiBound2_nonneg (hη : c.η ≤ ηLat K.toChartClass) {D₀ D₁ : ℝ} (hD₀ : 0 ≤ D₀)
    (hD₁ : 0 ≤ D₁) : 0 ≤ psiBound2 c D₀ D₁ := by
  have hY := Yc_pos c hη
  have hl₂ : 0 ≤ 1 + K.l₂ := by linarith [K.l₂_pos]
  unfold psiBound2
  exact add_nonneg (div_nonneg (mul_nonneg (mul_nonneg hD₀ (sq_nonneg _)) c.η_pos.le)
    K.lw_pos.le) (div_nonneg (mul_nonneg (mul_nonneg hD₁ hl₂) c.η_pos.le) hY.le)

lemma levBound_nonneg {D₁ : ℝ} (hD₁ : 0 ≤ D₁) : 0 ≤ levBound c D₁ := by
  have := Kq_nonneg K; have := K.lw_pos; have := K.rlo_pos
  unfold levBound; positivity

lemma psiBound_nonneg (hη : c.η ≤ ηLat K.toChartClass) {D₀ D₁ : ℝ} (hD₀ : 0 ≤ D₀)
    (hD₁ : 0 ≤ D₁) : 0 ≤ psiBound c D₀ D₁ :=
  add_nonneg (psiBound2_nonneg c hη hD₀ hD₁) (levBound_nonneg c hD₁)

/-- **The frame derivatives of `ψ = ψX ψ_lat ψ_lev` on the region**: `|V_j ψ| ≤ A`. -/
theorem psi_frame_le (hη : c.η ≤ ηLat K.toChartClass) (hη1 : c.η ≤ 1) (h₀ : SlabProfile ψ₀)
    (h₁ : SlabProfile ψ₁) {D₀ D₁ : ℝ} (hD₀ : ∀ s, |deriv ψ₀ s| ≤ D₀)
    (hD₁ : ∀ s, |deriv ψ₁ s| ≤ D₁) :
    ∀ z ∈ c.ch.region, ∀ j, |fderiv ℝ (c.psi ψ₀ ψ₁) z (c.ch.frame z j)| ≤ psiBound c D₀ D₁ := by
  intro z hz j
  obtain ⟨L2, hL2, hb2⟩ := psi2_hasFDerivAt c hη h₀ h₁ hD₀ hD₁ hz
  obtain ⟨LV, hLV, hbV⟩ := psiLev_hasFDerivAt c hη hη1 h₁ hD₁ hz
  have hd : HasFDerivAt (fun y => c.psiX ψ₀ y * c.psiLat ψ₁ y * c.psiLev ψ₁ y)
      ((c.psiX ψ₀ z * c.psiLat ψ₁ z) • LV + c.psiLev ψ₁ z • L2) z := hL2.mul hLV
  rw [show c.psi ψ₀ ψ₁ = fun y => (c.psiX ψ₀ y * c.psiLat ψ₁ y) * c.psiLev ψ₁ y from rfl,
    hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  obtain ⟨a0, a1⟩ := h₀.2.2.2 ((c.ch.x z - c.η - K.lt * c.η) / (K.lw * c.η))
  obtain ⟨b0, b1⟩ := h₁.2.2.2 ((ynorm z - c.Yc) / c.Yc)
  obtain ⟨e0, e1⟩ := psiLev_mem c h₁ z
  have h2 : |c.psiX ψ₀ z * c.psiLat ψ₁ z| ≤ 1 := by
    have hm : 0 ≤ c.psiX ψ₀ z * c.psiLat ψ₁ z := mul_nonneg a0 b0
    rw [abs_of_nonneg hm]
    exact (mul_le_mul a1 b1 b0 zero_le_one).trans_eq (one_mul 1)
  have hV : |c.psiLev ψ₁ z| ≤ 1 := by rw [abs_of_nonneg e0]; exact e1
  calc |c.psiX ψ₀ z * c.psiLat ψ₁ z * LV (c.ch.frame z j) + c.psiLev ψ₁ z * L2 (c.ch.frame z j)|
      ≤ |c.psiX ψ₀ z * c.psiLat ψ₁ z| * |LV (c.ch.frame z j)| +
          |c.psiLev ψ₁ z| * |L2 (c.ch.frame z j)| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ 1 * levBound c D₁ + 1 * psiBound2 c D₀ D₁ := by
        gcongr
        · exact hbV j
        · exact hb2 j
    _ = psiBound c D₀ D₁ := by unfold psiBound; ring

end Grad

section Small

variable {K : ChartClass}

/-- **`(η / Y_c)² ≤ η r_hi`** (uniform in the chart): `Y_c ≥ t` and `t² = 2η/(d r (1+d))`. -/
theorem eta_div_Yc_sq_le (c : ChartAt K) (hη : c.η ≤ ηLat K.toChartClass) :
    (c.η / c.Yc) ^ 2 ≤ c.η * K.rhi := by
  obtain ⟨ht0, htY⟩ := tOf_pos_le_Yc c hη
  have hd := c.mem.d_mem
  have hr := c.mem.rr_mem
  have hd0 : 0 < c.d := K.dlo_pos.trans_le hd.1
  have hd1 : c.d ≤ 1 := hd.2.trans K.dhi_le_one
  have hr0 : 0 < c.rr := K.rlo_pos.trans_le hr.1
  have hη0 := c.η_pos
  have h0 : 0 ≤ c.η / c.Yc := div_nonneg hη0.le (Yc_pos c hη).le
  have h1 : c.η / c.Yc ≤ c.η / tOf c.rr c.d c.η := div_le_div_of_nonneg_left hη0.le ht0 htY
  have hsq : tOf c.rr c.d c.η ^ 2 = 2 * c.η / (c.d * c.rr * (1 + c.d)) := by
    unfold tOf; rw [Real.sq_sqrt (by positivity)]
  calc (c.η / c.Yc) ^ 2 ≤ (c.η / tOf c.rr c.d c.η) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = c.η * (c.d * c.rr * (1 + c.d)) / 2 := by
        rw [div_pow, hsq]; field_simp
    _ ≤ c.η * K.rhi := by
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hη0.le
        have : c.d * (1 + c.d) ≤ 2 := by nlinarith
        have : c.d * c.rr * (1 + c.d) ≤ 2 * c.rr := by nlinarith
        linarith [hr.2]

/-- **`A → 0` with `η`**: for fixed profile-derivative bounds the frame-derivative bound
`psiBound` of `ψ` is below any `ε > 0` once `η` is small, uniformly over the class. -/
theorem psiBound2_small {D₀ D₁ : ℝ} (h0 : 0 ≤ D₀) (h1 : 0 ≤ D₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ ηA > 0, ∀ c : ChartAt K, c.η ≤ ηLat K.toChartClass → c.η ≤ ηA →
      psiBound2 c D₀ D₁ ≤ ε := by
  have hl₂ : 0 ≤ K.l₂ := by linarith [K.lateral_room, K.lt_pos, K.lw_pos]
  have hlw := K.lw_pos
  have hrhi : 0 < K.rhi := K.rlo_pos.trans_le K.rlo_le
  set a := D₀ * (1 + K.l₂) ^ 2 / K.lw + 1 with ha
  set b := D₁ * (1 + K.l₂) + 1 with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  refine ⟨min (ε / (2 * a)) ((ε / (2 * b)) ^ 2 / (K.rhi + 1)), by positivity, ?_⟩
  intro c hη hηA
  have hη0 := c.η_pos
  have hY := Yc_pos c hη
  have e1 : c.η ≤ ε / (2 * a) := hηA.trans (min_le_left _ _)
  have e2 : c.η ≤ (ε / (2 * b)) ^ 2 / (K.rhi + 1) := hηA.trans (min_le_right _ _)
  -- first term
  have t1 : D₀ * (1 + K.l₂) ^ 2 * c.η / K.lw ≤ ε / 2 := by
    have : D₀ * (1 + K.l₂) ^ 2 * c.η / K.lw = (D₀ * (1 + K.l₂) ^ 2 / K.lw) * c.η := by ring
    rw [this]
    have hA0 : 0 ≤ D₀ * (1 + K.l₂) ^ 2 / K.lw := by positivity
    calc (D₀ * (1 + K.l₂) ^ 2 / K.lw) * c.η ≤ a * c.η :=
          mul_le_mul_of_nonneg_right (by linarith) hη0.le
      _ ≤ a * (ε / (2 * a)) := mul_le_mul_of_nonneg_left e1 ha0.le
      _ = ε / 2 := by field_simp
  -- second term
  have hq0 : 0 ≤ c.η / c.Yc := div_nonneg hη0.le hY.le
  have hq : c.η / c.Yc ≤ ε / (2 * b) := by
    have hsq : (c.η / c.Yc) ^ 2 ≤ (ε / (2 * b)) ^ 2 := by
      refine (eta_div_Yc_sq_le c hη).trans ?_
      have := (le_div_iff₀ (by linarith : (0 : ℝ) < K.rhi + 1)).1 e2
      nlinarith
    exact (pow_le_pow_iff_left₀ hq0 (by positivity) two_ne_zero).1 hsq
  have t2 : D₁ * (1 + K.l₂) * c.η / c.Yc ≤ ε / 2 := by
    have : D₁ * (1 + K.l₂) * c.η / c.Yc = (D₁ * (1 + K.l₂)) * (c.η / c.Yc) := by ring
    rw [this]
    calc (D₁ * (1 + K.l₂)) * (c.η / c.Yc) ≤ b * (c.η / c.Yc) :=
          mul_le_mul_of_nonneg_right (by linarith) hq0
      _ ≤ b * (ε / (2 * b)) := mul_le_mul_of_nonneg_left hq hb0.le
      _ = ε / 2 := by field_simp
  unfold psiBound2
  linarith

/-- **`A → 0` with `η`**: for fixed profile-derivative bounds the frame-derivative bound
`psiBound` of `ψ` is below any `ε > 0` once `η` is small, uniformly over the class (the level
factor adds `D₁ · 3K_q/(λ_w r_lo) · √η`). -/
theorem psiBound_small {D₀ D₁ : ℝ} (h0 : 0 ≤ D₀) (h1 : 0 ≤ D₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ ηA > 0, ∀ c : ChartAt K, c.η ≤ ηLat K.toChartClass → c.η ≤ ηA →
      psiBound c D₀ D₁ ≤ ε := by
  obtain ⟨η2, hη2, h2⟩ := psiBound2_small (K := K) h0 h1 (ε := ε / 2) (by positivity)
  set k := D₁ * (3 * Kq K / (K.lw * K.rlo)) + 1 with hk
  have hKq := Kq_nonneg K
  have hk0 : 0 < k := by have := K.lw_pos; have := K.rlo_pos; positivity
  refine ⟨min η2 ((ε / (2 * k)) ^ 2), lt_min hη2 (by positivity), fun c hL hc => ?_⟩
  have hb2 := h2 c hL (hc.trans (min_le_left _ _))
  have hsq : √c.η ≤ ε / (2 * k) := by
    have := Real.sqrt_le_sqrt (hc.trans (min_le_right _ _))
    rwa [Real.sqrt_sq (by positivity)] at this
  have hlev : levBound c D₁ ≤ ε / 2 := by
    unfold levBound
    have hk1 : 0 ≤ D₁ * (3 * Kq K / (K.lw * K.rlo)) := by
      have := K.lw_pos; have := K.rlo_pos; positivity
    calc D₁ * (3 * Kq K / (K.lw * K.rlo)) * √c.η ≤ k * √c.η :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ ≤ k * (ε / (2 * k)) := mul_le_mul_of_nonneg_left hsq hk0.le
      _ = ε / 2 := by field_simp
  unfold psiBound
  linarith

end Small

/-! ## Graph limits and the absorption algebra -/

section Limits

open CollarDecayDsF3D

/-- `eLpNorm (f n - g) → 0` gives `eLpNorm (f n) → eLpNorm g`. -/
theorem tendsto_eLpNorm_of_sub {X : Type*} [NormedAddCommGroup X] {μ : Measure E3}
    {f : ℕ → E3 → X} {g : E3 → X}
    (h : Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 (eLpNorm g 2 μ)) := by
  have hup : ∀ n, eLpNorm (f n) 2 μ ≤ eLpNorm g 2 μ + eLpNorm (f n - g) 2 μ := fun n => by
    have := eLpNorm_add_le (μ := μ) (f := g) (g := f n - g) (p := 2) one_le_two
    simpa using this
  have hlo : ∀ n, eLpNorm g 2 μ - eLpNorm (f n - g) 2 μ ≤ eLpNorm (f n) 2 μ := fun n => by
    rw [tsub_le_iff_right]
    have := eLpNorm_add_le (μ := μ) (f := f n) (g := g - f n) (p := 2) one_le_two
    rw [eLpNorm_sub_comm] at this
    simpa using this
  have h1 : Tendsto (fun n => eLpNorm g 2 μ + eLpNorm (f n - g) 2 μ) atTop
      (𝓝 (eLpNorm g 2 μ)) := by
    simpa using tendsto_const_nhds.add h
  have h2 : Tendsto (fun n => eLpNorm g 2 μ - eLpNorm (f n - g) 2 μ) atTop
      (𝓝 (eLpNorm g 2 μ)) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds h (Or.inr ENNReal.zero_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h2 h1 hlo hup

/-- **Quadratic bounds pass to `L²` limits.** -/
theorem sq_le_of_tendsto {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {μ : Measure E3} {f : ℕ → E3 → X} {g : E3 → X} {G : ℕ → E3 → Y} {h : E3 → Y}
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hf : Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0))
    (hG : Tendsto (fun n => eLpNorm (G n - h) 2 μ) atTop (𝓝 0))
    (hle : ∀ n, eLpNorm (f n) 2 μ ^ 2 ≤ C * eLpNorm (G n) 2 μ ^ 2) :
    eLpNorm g 2 μ ^ 2 ≤ C * eLpNorm h 2 μ ^ 2 :=
  le_of_tendsto_of_tendsto' (ENNReal.Tendsto.pow (tendsto_eLpNorm_of_sub hf))
    (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow (tendsto_eLpNorm_of_sub hG)) (Or.inr hC)) hle

/-- `L²` convergence on `μ` gives it on `μ.restrict S`. -/
theorem tendsto_restrict {X : Type*} [NormedAddCommGroup X] {μ : Measure E3} (S : Set E3)
    {f : ℕ → E3 → X} {g : E3 → X} (h : Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n - g) 2 (μ.restrict S)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self

/-- **A test-field Poincaré estimate on `S` holds for graph limits.** -/
theorem graph_poincare {ch : ScatChart} {r F k : ℝ} {S : Set E3}
    (hP : ∀ v, ch.IsTestField v → ∫⁻ z in S, ‖v z‖ₑ ^ 2 ∂ch.measureF r ≤
      ENNReal.ofReal k * ∫⁻ z in S, ‖ch.dsF F v z‖ₑ ^ 2 ∂ch.measureF r)
    {w : ℕ → E3 → Vec3C} (hw : ∀ n, ch.IsTestField (w n)) {v₂ : E3 → Vec3C} {p : E3 → Sym6}
    (hv : Tendsto (fun n => eLpNorm (w n - v₂) 2 (ch.measureF r)) atTop (𝓝 0))
    (hp : Tendsto (fun n => eLpNorm (ch.dsF F (w n) - p) 2 (ch.measureF r)) atTop (𝓝 0)) :
    ∫⁻ z in S, ‖v₂ z‖ₑ ^ 2 ∂ch.measureF r ≤
      ENNReal.ofReal k * ∫⁻ z in S, ‖p z‖ₑ ^ 2 ∂ch.measureF r := by
  set μ := ch.measureF r
  have hwm : ∀ n, AEStronglyMeasurable (w n) μ := fun n =>
    (memLp_testField r (hw n)).aestronglyMeasurable
  have hdm : ∀ n, AEStronglyMeasurable (ch.dsF F (w n)) μ := fun n =>
    (PotentialsDensity3D.memLp_dsF ch F r ((hw n).1.of_le (by simp)) (hw n).2.1
      (hw n).2.2).aestronglyMeasurable
  have hvm := aestronglyMeasurable_of_tendsto hwm hv
  have hpm := aestronglyMeasurable_of_tendsto hdm hp
  rw [CollarKornClosure3D.lintegral_sq_eq hvm.restrict,
    CollarKornClosure3D.lintegral_sq_eq hpm.restrict]
  refine sq_le_of_tendsto ENNReal.ofReal_ne_top (tendsto_restrict S hv) (tendsto_restrict S hp)
    fun n => ?_
  rw [← CollarKornClosure3D.lintegral_sq_eq (hwm n).restrict,
    ← CollarKornClosure3D.lintegral_sq_eq (hdm n).restrict]
  exact hP _ (hw n)

/-- `‖a - b + c‖² ≤ 3 (‖a‖² + ‖b‖² + ‖c‖²)`. -/
theorem enorm_sq_le_three {X : Type*} [NormedAddCommGroup X] {x a b e : X}
    (h : x = a - b + e) :
    ‖x‖ₑ ^ 2 ≤ 3 * ‖a‖ₑ ^ 2 + 3 * ‖b‖ₑ ^ 2 + 3 * ‖e‖ₑ ^ 2 := by
  have h1 : ‖x‖ ≤ ‖a‖ + ‖b‖ + ‖e‖ := by
    rw [h]; exact (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
  have hr : ‖x‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖e‖ ^ 2 := by
    have h0 := norm_nonneg x
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖e‖), sq_nonneg (‖a‖ - ‖e‖),
      norm_nonneg a, norm_nonneg b, norm_nonneg e]
  have := ENNReal.ofReal_le_ofReal hr
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm, ofReal_norm, ofReal_norm,
    ENNReal.ofReal_ofNat] at this
  exact this

/-- **The absorption algebra.** `P ≤ 6 B + 3 Z`, `B ≤ a V`, `V ≤ k P`, `k ≤ 1`, `6 a ≤ 1/2`,
`V < ∞` give `V + P ≤ 12 Z`. -/
theorem absorb_alg {V P B Z a k : ℝ≥0∞} (hV : V ≠ ⊤) (h1 : P ≤ 6 * B + 3 * Z)
    (h2 : B ≤ a * V) (h3 : V ≤ k * P) (hk : k ≤ 1) (ha : 6 * a ≤ 2⁻¹) :
    V + P ≤ 12 * Z := by
  have hP' : P ≤ 6 * a * V + 3 * Z := h1.trans (by rw [mul_assoc]; gcongr)
  have hV' : V ≤ 3 * Z + 6 * a * V :=
    h3.trans ((mul_le_of_le_one_left zero_le hk).trans (hP'.trans_eq (add_comm _ _)))
  have hV2 : V ≤ 2 * (3 * Z) := le_two_mul_of_le_add hV ha hV'
  have hP2 : P ≤ 2⁻¹ * (2 * (3 * Z)) + 3 * Z :=
    hP'.trans (by gcongr)
  rw [← mul_assoc (2⁻¹ : ℝ≥0∞), ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
    one_mul] at hP2
  calc V + P ≤ 2 * (3 * Z) + (3 * Z + 3 * Z) := add_le_add hV2 hP2
    _ = 12 * Z := by ring

end Limits

/-! ## The solenoidal step on the region off the core -/

section StepS

open CollarDecayDsF3D

variable {K : ChartClass} (c : ChartAt K) {ψ₀ ψ₁ : ℝ → ℝ}

/-- **Step S.** For a graph limit `(v₂, p)` weakly solenoidal off `M`, with `|V_j ψ| ≤ A`, an
outward Poincaré constant `k ≤ 1` on `region \ U` and `54 A² ≤ 1/2`:
`massOn cutZone ≤ 12 · cutMass`. -/
theorem stepS (hη : c.η ≤ ηLat K.toChartClass) (h₀ : SlabProfile ψ₀) (h₁ : SlabProfile ψ₁)
    {A k F : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ z ∈ c.ch.region, ∀ j, |fderiv ℝ (c.psi ψ₀ ψ₁) z (c.ch.frame z j)| ≤ A)
    (hk : ENNReal.ofReal k ≤ 1) (ha : 6 * ENNReal.ofReal ((3 * A) ^ 2) ≤ 2⁻¹)
    (hP : ∀ v, c.ch.IsTestField v →
      ∫⁻ z in c.ch.region \ U c, ‖v z‖ₑ ^ 2 ∂c.ch.measureF K.r ≤
        ENNReal.ofReal k * ∫⁻ z in c.ch.region \ U c, ‖c.ch.dsF F v z‖ₑ ^ 2 ∂c.ch.measureF K.r)
    {w : ℕ → E3 → Vec3C} {v₂ : E3 → Vec3C} {p : E3 → Sym6} (hg : GraphLimitOffM c F w v₂ p) :
    massOn c (c.cutZone ψ₀ ψ₁) v₂ p ≤ 12 * cutMass c ψ₀ ψ₁ p := by
  obtain ⟨hvL, hpL⟩ := memLp_of_graph c hg
  obtain ⟨hw, hv, hp, hsol⟩ := hg
  set μ := c.ch.measureF K.r with hμ
  set S := c.ch.region \ U c with hSdef
  set χ : E3 → ℝ := fun z => 1 - c.psi ψ₀ ψ₁ z with hχdef
  have hU : IsOpen (U c) := isOpen_core _ _
  have hS : MeasurableSet S := c.ch.isOpen_region.measurableSet.diff hU.measurableSet
  have hχ : ContDiff ℝ ∞ χ := contDiff_const.sub (contDiff_psi c hη h₀ h₁)
  have hχ1 : ∀ z, |χ z| ≤ 1 := fun z => by
    obtain ⟨a0, a1⟩ := psi_mem c h₀ h₁ z
    exact abs_le.2 ⟨by simp only [hχdef]; linarith, by simp only [hχdef]; linarith⟩
  have hAχ : ∀ z ∈ c.ch.region, ∀ j, |fderiv ℝ χ z (c.ch.frame z j)| ≤ A := by
    intro z hz j
    rw [hχdef, fderiv_const_sub, neg_apply, abs_neg]
    exact hA z hz j
  have hχU : ∀ z ∈ U c, χ z = 0 := fun z hz => by
    simp only [hχdef, psi_eq_one c hη h₀ h₁ hz, sub_self]
  have hfd0 : ∀ z ∈ U c, fderiv ℝ χ z = 0 := by
    intro z hz
    have : χ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := Filter.eventuallyEq_of_mem (hU.mem_nhds hz) hχU
    rw [this.fderiv_eq]; simp
  have hβ0 : ∀ z ∈ U c, bterm c.ch χ v₂ z = 0 := by
    intro z hz
    simp only [bterm, hfd0 z hz, zero_apply, Complex.ofReal_zero, zero_mul,
      ScatKorn3D.symD, add_zero, zero_div, toSym6, mul_zero]
    rfl
  have hMU : ∀ z ∈ c.ch.region, z ∈ c.M → z ∈ U c := fun z hz hzM => mem_U_of_mem_M c hη hz hzM
  -- solenoidality against `χ² w n`, supported off `U ⊇ M ∩ region`
  have hθsupp : tsupport (fun y => χ y * χ y) ⊆ (U c)ᶜ := by
    refine closure_minimal (fun z hz hzU => hz ?_) hU.isClosed_compl
    simp only [hχU z hzU, mul_zero]
  have hsol' : ∀ n, ∫ z, ⟪p z, c.ch.dsF F (fun y => ((χ y * χ y : ℝ) : ℂ) • w n y) z⟫_ℂ ∂μ =
      0 := by
    intro n
    refine hsol _ (isTestField_smul c.ch (hχ.mul hχ) (hw n)) (Set.disjoint_left.2 ?_)
    intro z hz hzM
    have h2 := hθsupp ((tsupport_comp_subset Complex.ofReal_zero _)
      ((tsupport_smul_subset_left _ _) hz))
    have h3 : z ∈ c.ch.region := (hw n).2.2 ((tsupport_smul_subset_right _ _) hz)
    exact h2 (hMU z h3 hzM)
  have hIMS := lintegral_cut_eq F K.r hχ hχ1 hA0 hAχ hw hv hp hsol'
  have hdm : ∀ {φ : E3 → Vec3C}, c.ch.IsTestField φ → MemLp (c.ch.dsF F φ) 2 μ := fun hφ =>
    PotentialsDensity3D.memLp_dsF c.ch F K.r (hφ.1.of_le (by simp)) hφ.2.1 hφ.2.2
  have hqm := memLp_of_tendsto (fun n => hdm (isTestField_smul c.ch hχ (hw n)))
    (tendsto_dsF_cut F K.r hχ hχ1 hA0 hAχ hw hv hp)
  have hβm : AEStronglyMeasurable (bterm c.ch χ v₂) μ :=
    aestronglyMeasurable_bterm c.ch (hχ.of_le (by simp)) hvL.aestronglyMeasurable
  have hψc : Continuous (c.psi ψ₀ ψ₁) := (contDiff_psi c hη h₀ h₁).continuous
  have hψpm : AEStronglyMeasurable (fun z => ((c.psi ψ₀ ψ₁ z : ℝ) : ℂ) • p z) μ :=
    (Complex.continuous_ofReal.comp hψc).aestronglyMeasurable.smul hpL.aestronglyMeasurable
  have hcol : MeasurableSet c.collar := c.isOpen_collar.measurableSet
  -- (1) `∫ ‖β‖² ≤ 9 A² ∫_S ‖v₂‖²`
  have h2 : ∫⁻ z, ‖bterm c.ch χ v₂ z‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal ((3 * A) ^ 2) * ∫⁻ z in S, ‖v₂ z‖ₑ ^ 2 ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hS]
    refine lintegral_mono_ae ?_
    filter_upwards [PotentialsCutoff3D.ae_mem_region c.ch K.r] with z hz
    by_cases hzS : z ∈ S
    · rw [indicator_of_mem hzS]
      have h1 := norm_bterm_le c.ch (hAχ z hz) v₂ (z := z)
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    · rw [indicator_of_notMem hzS]
      have hzU : z ∈ U c := by by_contra h; exact hzS ⟨hz, h⟩
      simp [hβ0 z hzU]
  -- (2) `∫_S ‖p‖² ≤ 6 ∫ ‖β‖² + 3 cutMass`
  have h1 : ∫⁻ z in S, ‖p z‖ₑ ^ 2 ∂μ ≤
      6 * ∫⁻ z, ‖bterm c.ch χ v₂ z‖ₑ ^ 2 ∂μ + 3 * cutMass c ψ₀ ψ₁ p := by
    have hpt : ∀ᵐ z ∂μ, S.indicator (fun z => ‖p z‖ₑ ^ 2) z ≤
        3 * ‖(χ z : ℂ) • p z + bterm c.ch χ v₂ z‖ₑ ^ 2 + 3 * ‖bterm c.ch χ v₂ z‖ₑ ^ 2 +
          3 * c.collar.indicator (fun z => ‖((c.psi ψ₀ ψ₁ z : ℝ) : ℂ) • p z‖ₑ ^ 2) z := by
      filter_upwards with z
      by_cases hzS : z ∈ S
      · rw [indicator_of_mem hzS,
          indicator_of_mem (show z ∈ c.collar from ⟨hzS.1, fun hzM => hzS.2 (hMU z hzS.1 hzM)⟩)]
        refine enorm_sq_le_three ?_
        simp only [hχdef]
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
        abel
      · rw [indicator_of_notMem hzS]; exact zero_le
    have hint := lintegral_mono_ae hpt
    rw [lintegral_indicator hS] at hint
    refine hint.trans_eq ?_
    rw [lintegral_add_right' _ (((hψpm.eNorm.pow_const 2).indicator hcol).const_mul 3),
      lintegral_add_right' _ ((hβm.eNorm.pow_const 2).const_mul 3),
      lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_indicator hcol, hIMS]
    unfold cutMass
    ring
  -- (3) the outward Poincaré estimate for the graph limit
  have h3 := graph_poincare hP hw hv hp
  -- (5) `cutZone ⊆ S`
  have hcutS : c.cutZone ψ₀ ψ₁ ⊆ S := by
    rintro z ⟨⟨hzc, -⟩, hzl⟩
    refine ⟨hzc.1, fun hzU => ?_⟩
    have h1 : c.psi ψ₀ ψ₁ z = 1 := psi_eq_one c hη h₀ h₁ hzU
    have hX : c.psiX ψ₀ z * (c.psiLat ψ₁ z * c.psiLev ψ₁ z) = 1 := by
      rw [← mul_assoc]; exact h1
    have hX1 : c.psiX ψ₀ z ≤ 1 :=
      (h₀.2.2.2 ((c.ch.x z - c.η - K.lt * c.η) / (K.lw * c.η))).2
    have hLV0 : 0 ≤ c.psiLat ψ₁ z * c.psiLev ψ₁ z :=
      mul_nonneg (h₁.2.2.2 _).1 (psiLev_mem c h₁ z).1
    have hzl' : c.psiLat ψ₁ z * c.psiLev ψ₁ z < 1 := hzl
    have := mul_le_mul_of_nonneg_right hX1 hLV0
    linarith
  have h5 : massOn c (c.cutZone ψ₀ ψ₁) v₂ p ≤
      ∫⁻ z in S, ‖v₂ z‖ₑ ^ 2 ∂μ + ∫⁻ z in S, ‖p z‖ₑ ^ 2 ∂μ := by
    unfold massOn
    refine (lintegral_mono_set hcutS).trans_eq ?_
    exact lintegral_add_right' _ (hpL.aestronglyMeasurable.restrict.eNorm.pow_const 2)
  exact h5.trans (absorb_alg (lintegral_sq_ne_top hvL S) h1 h2 h3 hk ha)

end StepS

/-! ## The named lateral piece -/

/-- **`LateralSectorCollar K` holds for every chart class**, with `C_lat = 12` and `θ` unused:
`F₀ = max F₀^{op} (√C_P + 1)` (so `C_P/F² ≤ 1`), and
`η₁ = min η₁^{op} (min ηLat η_A)`, `η_A` from `psiBound_small` at `ε = 1/11`. -/
theorem lateralSectorCollar (K : ChartClass) : LateralSectorCollar K := by
  obtain ⟨CP, hCP, F₀, -, η₁, hη₁, hP⟩ := LateralOuterPoincare3D.outer_poincare_class K
  refine ⟨max F₀ (√CP + 1), fun F hF ψ₀ ψ₁ h₀ h₁ θ _ => ?_⟩
  obtain ⟨D₀, hD₀0, hD₀⟩ := exists_profile_deriv_le h₀
  obtain ⟨D₁, hD₁0, hD₁⟩ := exists_profile_deriv_le h₁
  obtain ⟨ηA, hηA, hsmall⟩ :=
    psiBound_small (K := K) hD₀0 hD₁0 (ε := 1 / 11) (by norm_num)
  refine ⟨12, by norm_num, min (min η₁ 1) (min (ηLat K.toChartClass) ηA),
    lt_min (lt_min hη₁ one_pos) (lt_min (ηLat_pos _) hηA), ?_⟩
  intro c hc w v₂ p hg
  have hcη1 : c.η ≤ η₁ := hc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hc1 : c.η ≤ 1 := hc.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcL : c.η ≤ ηLat K.toChartClass := hc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcA : c.η ≤ ηA := hc.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hF0 : F₀ ≤ F := (le_max_left _ _).trans hF
  have hFs : √CP + 1 ≤ F := (le_max_right _ _).trans hF
  have hk : ENNReal.ofReal (CP / F ^ 2) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hFpos : 0 < F := by linarith [Real.sqrt_nonneg CP]
    rw [div_le_one (by positivity)]
    have hsF : √CP ≤ F := by linarith
    calc CP = √CP ^ 2 := (Real.sq_sqrt hCP).symm
      _ ≤ F ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsF 2
  have hA0 : 0 ≤ psiBound c D₀ D₁ := psiBound_nonneg c hcL hD₀0 hD₁0
  have hA1 : psiBound c D₀ D₁ ≤ 1 / 11 := hsmall c hcL hcA
  have ha : 6 * ENNReal.ofReal ((3 * psiBound c D₀ D₁) ^ 2) ≤ 2⁻¹ := by
    rw [← ENNReal.ofReal_ofNat 6, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith
  have hPc : ∀ v, c.ch.IsTestField v →
      ∫⁻ z in c.ch.region \ U c, ‖v z‖ₑ ^ 2 ∂c.ch.measureF K.r ≤
        ENNReal.ofReal (CP / F ^ 2) *
          ∫⁻ z in c.ch.region \ U c, ‖c.ch.dsF F v z‖ₑ ^ 2 ∂c.ch.measureF K.r :=
    fun v hv => hP F hF0 c hcη1 _ _ v hv
  refine (stepS c hcL h₀ h₁ hA0 (psi_frame_le c hcL hc1 h₀ h₁ hD₀ hD₁) hk ha hPc hg).trans ?_
  rw [ENNReal.ofReal_ofNat]
  exact le_self_add

end MathlibExt.Analysis.Scattering.LateralSectorCollar3D

end
