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
  (contDiff_psiX c h₀).mul (contDiff_psiLat c hη h₁)

theorem psi_mem (h₀ : SlabProfile ψ₀) (h₁ : SlabProfile ψ₁) (z : E3) :
    c.psi ψ₀ ψ₁ z ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨a0, a1⟩ := h₀.2.2.2 ((c.ch.x z - c.η - K.lt * c.η) / (K.lw * c.η))
  obtain ⟨b0, b1⟩ := h₁.2.2.2 ((ynorm z - c.Yc) / c.Yc)
  exact ⟨mul_nonneg a0 b0, (mul_le_mul a1 b1 b0 zero_le_one).trans_eq (one_mul 1)⟩

/-- **`ψ = 1` on the core `U`.** -/
theorem psi_eq_one (hη : c.η ≤ ηLat K.toChartClass) (h₀ : SlabProfile ψ₀) (h₁ : SlabProfile ψ₁)
    {z : E3} (hz : z ∈ U c) : c.psi ψ₀ ψ₁ z = 1 := by
  obtain ⟨hx, hy⟩ := hz
  have hX : c.psiX ψ₀ z = 1 := h₀.2.1 _ (div_nonpos_of_nonpos_of_nonneg
    (by change xc c.rr c.d c.η z - c.η - K.lt * c.η ≤ 0; linarith)
    (mul_pos K.lw_pos c.η_pos).le)
  have hL : c.psiLat ψ₁ z = 1 := h₁.2.1 _ (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (Yc_pos c hη).le)
  simp only [ChartAt.psi, hX, hL, mul_one]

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

/-- The bound `A` on the frame derivatives of `ψ` (and of `χ = 1 - ψ`). -/
def psiBound (c : ChartAt K) (D₀ D₁ : ℝ) : ℝ :=
  D₀ * (1 + K.l₂) ^ 2 * c.η / K.lw + D₁ * (1 + K.l₂) * c.η / c.Yc

/-- **The frame derivatives of `ψ = ψX ψ_lat` on the region**: `|V_j ψ| ≤ A`. -/
theorem psi_frame_le (hη : c.η ≤ ηLat K.toChartClass) (h₀ : SlabProfile ψ₀)
    (h₁ : SlabProfile ψ₁) {D₀ D₁ : ℝ} (hD₀ : ∀ s, |deriv ψ₀ s| ≤ D₀)
    (hD₁ : ∀ s, |deriv ψ₁ s| ≤ D₁) :
    ∀ z ∈ c.ch.region, ∀ j, |fderiv ℝ (c.psi ψ₀ ψ₁) z (c.ch.frame z j)| ≤ psiBound c D₀ D₁ := by
  intro z hz j
  obtain ⟨hx0, hx1⟩ := (CollarDecayDsF3D.chart_x_lt_of_mem_region c) hz
  have hY := Yc_pos c hη
  have hD00 : 0 ≤ D₀ := (abs_nonneg _).trans (hD₀ 0)
  have hD10 : 0 ≤ D₁ := (abs_nonneg _).trans (hD₁ 0)
  obtain ⟨LX, hLX, hbX⟩ := psiX_hasFDerivAt c h₀ hD₀ z
  obtain ⟨LL, hLL, hbL⟩ := psiLat_hasFDerivAt c hη h₁ hD₁ hx0.le
  have hd := hLX.mul hLL
  rw [show c.psi ψ₀ ψ₁ = c.psiX ψ₀ * c.psiLat ψ₁ from rfl, hd.fderiv]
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
    _ ≤ psiBound c D₀ D₁ := by unfold psiBound; linarith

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
theorem psiBound_small {D₀ D₁ : ℝ} (h0 : 0 ≤ D₀) (h1 : 0 ≤ D₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ ηA > 0, ∀ c : ChartAt K, c.η ≤ ηLat K.toChartClass → c.η ≤ ηA →
      psiBound c D₀ D₁ ≤ ε := by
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
    exact ⟨hzc.1, fun hzU => lt_asymm hzU.2 (Yc_lt_of_psiLat_lt c hη h₁ hzl)⟩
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
  refine ⟨12, by norm_num, min η₁ (min (ηLat K.toChartClass) ηA),
    lt_min hη₁ (lt_min (ηLat_pos _) hηA), ?_⟩
  intro c hc w v₂ p hg
  have hcη1 : c.η ≤ η₁ := hc.trans (min_le_left _ _)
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
  have hY := Yc_pos c hcL
  have hl₂ : 0 ≤ 1 + K.l₂ := by linarith [K.lateral_room, K.lt_pos, K.lw_pos]
  have hA0 : 0 ≤ psiBound c D₀ D₁ :=
    add_nonneg (div_nonneg (mul_nonneg (mul_nonneg hD₀0 (sq_nonneg _)) c.η_pos.le)
      K.lw_pos.le) (div_nonneg (mul_nonneg (mul_nonneg hD₁0 hl₂) c.η_pos.le) hY.le)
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
  refine (stepS c hcL h₀ h₁ hA0 (psi_frame_le c hcL h₀ h₁ hD₀ hD₁) hk ha hPc hg).trans ?_
  rw [ENNReal.ofReal_ofNat]
  exact le_self_add

end MathlibExt.Analysis.Scattering.LateralSectorCollar3D

end
