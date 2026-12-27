/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Surface Plasmon Polariton Waveguide Tomography in 3D

Track S rung **S3**. A metal half-space `z < 0` (Drude permittivity `ε_m`) meets a dielectric
half-space `z > 0` (`ε_d > 0`). We prove, with exact arithmetic and no hypotheses beyond the stated
ones:

1. **Drude model** (`Section 1`): `drude ωp γ ω = 1 - ωp² / (ω² + iγω)` has the closed form
   `Re = 1 - ωp²/(ω²+γ²)`, `Im = ωp² γ / (ω (ω²+γ²)) ≥ 0`; lossless case `1 - ωp²/ω²`.
2. **Bound TM mode condition** (`Section 2`): a TM mode `H_y` decaying on both sides
   (`κ_d, κ_m > 0`, `κ² = β² - ε k²`, transmission `κ_d/ε_d + κ_m/ε_m = 0`) exists **iff**
   `ε_m < -ε_d` (`exists_boundSPP_iff`), and then `β² = k² ε_m ε_d / (ε_m + ε_d)`
   (`IsBoundSPP.dispersion`). Lossless Drude window: `ω² (1 + ε_d) < ωp²` (`drude_spp_window`).
3. **3D fields** (`Section 3`): the fields `A e^{iβθ·x_∥ ∓ κ z}` solve `Δu + ε k² u = 0` in each
   half-space (coordinate-line Laplacian `lap3`), are continuous at `z = 0`, satisfy the TM flux
   condition iff the transmission relation holds, and decay as `z → ±∞` at the exact rates.
4. **Kretschmann coupling and loss** (`Section 4`): the SPP lies outside the dielectric light cone,
   so no incidence angle from the dielectric matches it; a prism of index `n_p` with
   `β < n_p k` matches it at some `θ ∈ (0, π/2)`, and `β ≤ n_p k` is necessary. With loss
   (`Im ε_m > 0`) the squared SPP index has positive imaginary part: no real wavenumber exists.
5. **Born-level interface tomography** (`Section 5`): the 2D Born amplitude of an in-plane
   perturbation `η(x₁, x₂)` under SPP illumination is exactly `𝓕 η (k (θ' - θ) / (2π))`; the
   reachable set `{k (θ' - θ)}` is exactly the Ewald disk `‖q‖ ≤ 2k`; a band-limited `η` is
   recovered exactly, with noisy-data pointwise stability `δ π (k/π)²`.

## Honest scope (NOT ATTACKED)
* Full vector Maxwell: only the TM `H_y` scalar mode on a planar interface is modelled.
* Born model only: no multiple scattering, no coupling of `η` into the mode profile in `z`.
* Recovery is for perturbations whose Fourier transform vanishes outside the Ewald disk; the
  invisible high-frequency part is not reconstructed. Lossy (complex `β`) data are not inverted.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D

open Complex Filter Topology MeasureTheory Metric FourierTransform
open scoped RealInnerProductSpace

/-! ### Section 1: Drude permittivity -/

/-- Drude permittivity `ε_m(ω) = 1 - ωp² / (ω² + iγω)` (time convention `e^{-iωt}`). -/
def drude (ωp γ ω : ℝ) : ℂ := 1 - (ωp : ℂ) ^ 2 / ((ω : ℂ) ^ 2 + I * γ * ω)

theorem drude_eq {ωp γ ω : ℝ} (hω : 0 < ω) :
    drude ωp γ ω = ((1 - ωp ^ 2 / (ω ^ 2 + γ ^ 2) : ℝ) : ℂ) +
      ((ωp ^ 2 * γ / (ω * (ω ^ 2 + γ ^ 2)) : ℝ) : ℂ) * I := by
  have h1 : (0:ℝ) < ω ^ 2 + γ ^ 2 := by positivity
  have hD : ((ω : ℂ) ^ 2 + I * γ * ω) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [pow_two] at this
    nlinarith
  unfold drude
  have key : (ωp : ℂ) ^ 2 / ((ω : ℂ) ^ 2 + I * γ * ω) =
      ((ωp ^ 2 / (ω ^ 2 + γ ^ 2) : ℝ) : ℂ) -
        ((ωp ^ 2 * γ / (ω * (ω ^ 2 + γ ^ 2)) : ℝ) : ℂ) * I := by
    rw [div_eq_iff hD]
    have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
    have h1' : ((ω:ℂ) ^ 2 + (γ:ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1.ne'
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [key]; push_cast; ring

theorem drude_lossless (ωp ω : ℝ) (hω : 0 < ω) :
    drude ωp 0 ω = ((1 - ωp ^ 2 / ω ^ 2 : ℝ) : ℂ) := by
  rw [drude_eq hω]; simp

theorem drude_im_nonneg {ωp γ ω : ℝ} (hω : 0 < ω) (hγ : 0 ≤ γ) : 0 ≤ (drude ωp γ ω).im := by
  rw [drude_eq hω]
  simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, mul_zero, mul_one, zero_add]
  positivity

/-! ### Section 2: Bound TM surface mode condition and dispersion -/

/-- A bound TM SPP: decay rates `κ_d, κ_m > 0` and TM transmission condition. -/
def IsBoundSPP (εd εm k β κd κm : ℝ) : Prop :=
  0 < κd ∧ 0 < κm ∧ κd ^ 2 = β ^ 2 - εd * k ^ 2 ∧ κm ^ 2 = β ^ 2 - εm * k ^ 2 ∧
    κd / εd + κm / εm = 0

theorem IsBoundSPP.flux {εd εm k β κd κm : ℝ} (hd : 0 < εd) (h : IsBoundSPP εd εm k β κd κm) :
    εm ≠ 0 ∧ κm = -(εm / εd) * κd := by
  obtain ⟨h1, h2, -, -, h5⟩ := h
  have hm : εm ≠ 0 := by
    rintro rfl
    simp only [div_zero, add_zero, div_eq_zero_iff] at h5
    rcases h5 with h | h <;> linarith
  refine ⟨hm, ?_⟩
  field_simp at h5 ⊢
  linarith

theorem IsBoundSPP.metal_lt {εd εm k β κd κm : ℝ} (hd : 0 < εd) (hk : 0 < k)
    (h : IsBoundSPP εd εm k β κd κm) : εm < -εd := by
  obtain ⟨hm, hflux⟩ := h.flux hd
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  have hneg : εm < 0 := by
    rcases lt_or_gt_of_ne hm with h | h
    · exact h
    · exfalso
      have : -(εm / εd) * κd < 0 := by
        have := div_pos h hd; nlinarith
      linarith
  have hgt : κd < κm := by
    have : κd ^ 2 < κm ^ 2 := by
      nlinarith [mul_pos (by linarith : 0 < εd - εm) (pow_pos hk 2)]
    nlinarith
  have : κd < -(εm / εd) * κd := hflux ▸ hgt
  have hr : 1 < -(εm / εd) := by nlinarith
  have hr' : εm / εd < -1 := by linarith
  rw [div_lt_iff₀ hd] at hr'
  linarith

theorem IsBoundSPP.dispersion {εd εm k β κd κm : ℝ} (hd : 0 < εd) (hk : 0 < k)
    (h : IsBoundSPP εd εm k β κd κm) : β ^ 2 = k ^ 2 * (εm * εd / (εm + εd)) := by
  have hlt := h.metal_lt hd hk
  obtain ⟨hm, hflux⟩ := h.flux hd
  obtain ⟨-, -, h3, h4, -⟩ := h
  have hs : εm + εd ≠ 0 := by linarith
  have hsq : κm ^ 2 * εd ^ 2 = εm ^ 2 * κd ^ 2 := by
    rw [hflux]; field_simp
  rw [h3, h4] at hsq
  have hdm : εm - εd ≠ 0 := by linarith
  field_simp
  have : (εm - εd) * (β ^ 2 * (εm + εd) - k ^ 2 * (εm * εd)) = 0 := by linear_combination -hsq
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hdm
  · linarith

theorem exists_boundSPP_iff {εd εm k : ℝ} (hd : 0 < εd) (hk : 0 < k) :
    (∃ β κd κm, IsBoundSPP εd εm k β κd κm) ↔ εm < -εd := by
  refine ⟨fun ⟨β, κd, κm, h⟩ => h.metal_lt hd hk, fun hlt => ?_⟩
  set s := Real.sqrt (-(εm + εd)) with hs
  have hpos : 0 < -(εm + εd) := by linarith
  have hs0 : 0 < s := Real.sqrt_pos.2 hpos
  have hss : s ^ 2 = -(εm + εd) := Real.sq_sqrt hpos.le
  have hr : 0 ≤ εm * εd / (εm + εd) := by
    apply div_nonneg_of_nonpos
    · nlinarith
    · linarith
  refine ⟨k * Real.sqrt (εm * εd / (εm + εd)), k * εd / s, -(k * εm) / s, ?_, ?_, ?_, ?_, ?_⟩
  · positivity
  · apply div_pos _ hs0; nlinarith
  · rw [mul_pow, Real.sq_sqrt hr, div_pow, mul_pow, hss]
    have : εm + εd ≠ 0 := by linarith
    field_simp; ring
  · rw [mul_pow, Real.sq_sqrt hr, div_pow, neg_sq, mul_pow, hss]
    have : εm + εd ≠ 0 := by linarith
    field_simp; ring
  · have hm : εm ≠ 0 := by linarith
    field_simp; ring

/-! ### Section 3: 3D fields, Helmholtz equations, interface conditions, decay -/

/-- Laplacian along the three coordinate lines. -/
def lap3 (u : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : ℂ :=
  deriv (deriv fun s => u s y z) x + deriv (deriv fun s => u x s z) y +
    deriv (deriv fun s => u x y s) z

def planeExp (A a b c : ℂ) (x y z : ℝ) : ℂ := A * cexp (a * x + b * y + c * z)

theorem hasDerivAt_mulExp (A a b : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => A * cexp (a * s + b)) (a * (A * cexp (a * t + b))) t := by
  have h1 : HasDerivAt (fun s : ℝ => a * (s : ℂ) + b) a t := by
    simpa using ((hasDerivAt_id (t : ℝ)).ofReal_comp.const_mul a).add_const b
  have := (h1.cexp).const_mul A
  convert this using 1; ring

theorem deriv2_mulExp (A a b : ℂ) (t : ℝ) :
    deriv (deriv fun s : ℝ => A * cexp (a * s + b)) t = a ^ 2 * (A * cexp (a * t + b)) := by
  have h1 : deriv (fun s : ℝ => A * cexp (a * s + b)) =
      fun s : ℝ => (a * A) * cexp (a * s + b) := by
    funext s; rw [(hasDerivAt_mulExp A a b s).deriv]; ring
  rw [h1, (hasDerivAt_mulExp (a * A) a b t).deriv]; ring

theorem lap3_planeExp (A a b c : ℂ) (x y z : ℝ) :
    lap3 (planeExp A a b c) x y z = (a ^ 2 + b ^ 2 + c ^ 2) * planeExp A a b c x y z := by
  unfold lap3 planeExp
  have e1 : (fun s : ℝ => A * cexp (a * s + b * y + c * z)) =
      fun s : ℝ => A * cexp (a * s + (b * y + c * z)) := by funext s; ring_nf
  have e2 : (fun s : ℝ => A * cexp (a * x + b * s + c * z)) =
      fun s : ℝ => A * cexp (b * s + (a * x + c * z)) := by funext s; ring_nf
  have e3 : (fun s : ℝ => A * cexp (a * x + b * y + c * s)) =
      fun s : ℝ => A * cexp (c * s + (a * x + b * y)) := by funext s; ring_nf
  rw [e1, e2, e3, deriv2_mulExp, deriv2_mulExp, deriv2_mulExp]
  ring_nf

/-- Field above the interface (`z > 0`, dielectric). -/
def upperField (A : ℂ) (β θ₁ θ₂ κd : ℝ) : ℝ → ℝ → ℝ → ℂ :=
  planeExp A (I * β * θ₁) (I * β * θ₂) (-(κd : ℂ))

def lowerField (A : ℂ) (β θ₁ θ₂ κm : ℝ) : ℝ → ℝ → ℝ → ℂ :=
  planeExp A (I * β * θ₁) (I * β * θ₂) (κm : ℂ)

theorem helmholtz_upper {A : ℂ} {εd k β θ₁ θ₂ κd : ℝ} (hθ : θ₁ ^ 2 + θ₂ ^ 2 = 1)
    (h : κd ^ 2 = β ^ 2 - εd * k ^ 2) (x y z : ℝ) :
    lap3 (upperField A β θ₁ θ₂ κd) x y z +
      (εd * k ^ 2 : ℝ) * upperField A β θ₁ θ₂ κd x y z = 0 := by
  unfold upperField; rw [lap3_planeExp]
  have hc : ((I * β * θ₁) ^ 2 + (I * β * θ₂) ^ 2 + (-(κd : ℂ)) ^ 2 : ℂ) =
      -((εd * k ^ 2 : ℝ) : ℂ) := by
    have hθ' : ((θ₁ : ℂ) ^ 2 + (θ₂ : ℂ) ^ 2) = 1 := by exact_mod_cast hθ
    have h' : ((κd : ℂ) ^ 2) = (β : ℂ) ^ 2 - εd * k ^ 2 := by exact_mod_cast h
    push_cast
    linear_combination (I ^ 2 * (β:ℂ) ^ 2) * hθ' + h' + (β : ℂ) ^ 2 * I_sq
  rw [hc]; ring

theorem helmholtz_lower {A : ℂ} {εm k β θ₁ θ₂ κm : ℝ} (hθ : θ₁ ^ 2 + θ₂ ^ 2 = 1)
    (h : κm ^ 2 = β ^ 2 - εm * k ^ 2) (x y z : ℝ) :
    lap3 (lowerField A β θ₁ θ₂ κm) x y z +
      (εm * k ^ 2 : ℝ) * lowerField A β θ₁ θ₂ κm x y z = 0 := by
  unfold lowerField; rw [lap3_planeExp]
  have hc : ((I * β * θ₁) ^ 2 + (I * β * θ₂) ^ 2 + ((κm : ℂ)) ^ 2 : ℂ) =
      -((εm * k ^ 2 : ℝ) : ℂ) := by
    have hθ' : ((θ₁ : ℂ) ^ 2 + (θ₂ : ℂ) ^ 2) = 1 := by exact_mod_cast hθ
    have h' : ((κm : ℂ) ^ 2) = (β : ℂ) ^ 2 - εm * k ^ 2 := by exact_mod_cast h
    push_cast
    linear_combination (I ^ 2 * (β:ℂ) ^ 2) * hθ' + h' + (β : ℂ) ^ 2 * I_sq
  rw [hc]; ring

theorem norm_upperField (A : ℂ) (β θ₁ θ₂ κd x y z : ℝ) :
    ‖upperField A β θ₁ θ₂ κd x y z‖ = ‖A‖ * Real.exp (-(κd * z)) := by
  simp [upperField, planeExp, norm_exp]

theorem norm_lowerField (A : ℂ) (β θ₁ θ₂ κm x y z : ℝ) :
    ‖lowerField A β θ₁ θ₂ κm x y z‖ = ‖A‖ * Real.exp (κm * z) := by
  simp [lowerField, planeExp, norm_exp]

theorem tendsto_upperField (A : ℂ) (β θ₁ θ₂ : ℝ) {κd : ℝ} (hκ : 0 < κd) (x y : ℝ) :
    Tendsto (fun z => upperField A β θ₁ θ₂ κd x y z) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_upperField]
  have : Tendsto (fun z : ℝ => -(κd * z)) atTop atBot := by
    exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hκ)
  simpa using (Real.tendsto_exp_atBot.comp this).const_mul ‖A‖

theorem tendsto_lowerField (A : ℂ) (β θ₁ θ₂ : ℝ) {κm : ℝ} (hκ : 0 < κm) (x y : ℝ) :
    Tendsto (fun z => lowerField A β θ₁ θ₂ κm x y z) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_lowerField]
  have : Tendsto (fun z : ℝ => κm * z) atBot atBot := tendsto_id.const_mul_atBot hκ
  simpa using (Real.tendsto_exp_atBot.comp this).const_mul ‖A‖

theorem fields_continuous (A : ℂ) (β θ₁ θ₂ κd κm x y : ℝ) :
    upperField A β θ₁ θ₂ κd x y 0 = lowerField A β θ₁ θ₂ κm x y 0 := by
  simp [upperField, lowerField, planeExp]

theorem deriv_upperField_zero (A : ℂ) (β θ₁ θ₂ κd x y : ℝ) :
    deriv (fun z => upperField A β θ₁ θ₂ κd x y z) 0 =
      -(κd : ℂ) * upperField A β θ₁ θ₂ κd x y 0 := by
  have e : (fun z : ℝ => upperField A β θ₁ θ₂ κd x y z) =
      fun s : ℝ => A * cexp (-(κd : ℂ) * s + (I * β * θ₁ * x + I * β * θ₂ * y)) := by
    funext s; simp only [upperField, planeExp]; ring_nf
  rw [e, (hasDerivAt_mulExp _ _ _ _).deriv]; simp [upperField, planeExp]

theorem deriv_lowerField_zero (A : ℂ) (β θ₁ θ₂ κm x y : ℝ) :
    deriv (fun z => lowerField A β θ₁ θ₂ κm x y z) 0 =
      (κm : ℂ) * lowerField A β θ₁ θ₂ κm x y 0 := by
  have e : (fun z : ℝ => lowerField A β θ₁ θ₂ κm x y z) =
      fun s : ℝ => A * cexp ((κm : ℂ) * s + (I * β * θ₁ * x + I * β * θ₂ * y)) := by
    funext s; simp only [lowerField, planeExp]; ring_nf
  rw [e, (hasDerivAt_mulExp _ _ _ _).deriv]; simp [lowerField, planeExp]

/-- TM transmission condition: `(1/ε) ∂_z H` continuous across `z = 0`. -/
theorem flux_continuous_iff {A : ℂ} (hA : A ≠ 0) {εd εm : ℝ} (β θ₁ θ₂ κd κm x y : ℝ) :
    ((εd : ℂ))⁻¹ * deriv (fun z => upperField A β θ₁ θ₂ κd x y z) 0 =
      ((εm : ℂ))⁻¹ * deriv (fun z => lowerField A β θ₁ θ₂ κm x y z) 0 ↔
      κd / εd + κm / εm = 0 := by
  rw [deriv_upperField_zero, deriv_lowerField_zero, ← fields_continuous A β θ₁ θ₂ κd κm]
  have hE : upperField A β θ₁ θ₂ κd x y 0 ≠ 0 := by
    simp [upperField, planeExp, hA, Complex.exp_ne_zero]
  constructor
  · intro h
    have h2 : ((-(κd / εd) - κm / εm : ℝ) : ℂ) * upperField A β θ₁ θ₂ κd x y 0 = 0 := by
      push_cast; linear_combination h
    rcases mul_eq_zero.1 h2 with h3 | h3
    · have : (-(κd / εd) - κm / εm : ℝ) = 0 := by exact_mod_cast h3
      linarith
    · exact absurd h3 hE
  · intro h
    have h' : ((κd / εd + κm / εm : ℝ) : ℂ) = 0 := by exact_mod_cast h
    push_cast at h'
    linear_combination (-(upperField A β θ₁ θ₂ κd x y 0)) * h'

/-! ### Section 4: Kretschmann coupling and lossy damping -/

/-- Squared effective SPP index `ε_m ε_d / (ε_m + ε_d)`. -/
def sppIndexSq (εd εm : ℝ) : ℝ := εm * εd / (εm + εd)

theorem lightcone_lt_sppIndexSq {εd εm : ℝ} (hd : 0 < εd) (hm : εm < -εd) :
    εd < sppIndexSq εd εm := by
  unfold sppIndexSq
  have hs : εm + εd < 0 := by linarith
  rw [lt_div_iff_of_neg hs]; nlinarith

theorem no_direct_coupling {εd k β : ℝ} (hd : 0 < εd) (hk : 0 < k) (hβ : 0 < β)
    (h : εd * k ^ 2 < β ^ 2) (θ : ℝ) : Real.sqrt εd * k * Real.sin θ < β := by
  have h1 : Real.sqrt εd * k < β := by
    have : (Real.sqrt εd * k) ^ 2 < β ^ 2 := by rw [mul_pow, Real.sq_sqrt hd.le]; exact h
    exact lt_of_pow_lt_pow_left₀ 2 hβ.le this
  have h2 : 0 ≤ Real.sqrt εd * k := by positivity
  nlinarith [Real.sin_le_one θ]

theorem kretschmann_match {np k β : ℝ} (hβ : 0 < β) (hlt : β < np * k) :
    ∃ θ ∈ Set.Ioo 0 (Real.pi / 2), np * k * Real.sin θ = β := by
  have hnk : 0 < np * k := hβ.trans hlt
  have hr0 : 0 < β / (np * k) := div_pos hβ hnk
  have hr1 : β / (np * k) < 1 := (div_lt_one hnk).2 hlt
  refine ⟨Real.arcsin (β / (np * k)), ⟨Real.arcsin_pos.2 hr0, ?_⟩, ?_⟩
  · exact Real.arcsin_lt_pi_div_two.2 hr1
  · rw [Real.sin_arcsin (by linarith) hr1.le]; exact mul_div_cancel₀ β hnk.ne'

theorem kretschmann_necessary {np k β θ : ℝ} (hn : 0 ≤ np) (hk : 0 < k)
    (h : np * k * Real.sin θ = β) : β ≤ np * k := by
  rw [← h]; have : 0 ≤ np * k := by positivity
  nlinarith [Real.sin_le_one θ]

theorem lossy_sppIndexSq_im_pos {εm : ℂ} {εd : ℝ} (hd : 0 < εd) (hm : 0 < εm.im) :
    0 < (εm * εd / (εm + εd)).im := by
  have hw : εm + εd ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have e : εm * εd / (εm + εd) = εd - εd ^ 2 * (εm + εd)⁻¹ := by
    field_simp; ring
  rw [e]
  simp only [sub_im, ofReal_im, mul_im, inv_im, add_im, inv_re]
  have hn : 0 < normSq (εm + εd) := normSq_pos.2 hw
  simp only [← ofReal_pow, ofReal_re, ofReal_im, zero_mul, add_zero]
  rw [show (0:ℝ) - (εd ^ 2 * (-εm.im / normSq (εm + ↑εd))) =
    εd ^ 2 * εm.im / normSq (εm + ↑εd) by ring]
  positivity

theorem lossy_no_real_wavenumber {εm : ℂ} {εd k : ℝ} (hd : 0 < εd) (hm : 0 < εm.im) (hk : k ≠ 0)
    (β : ℝ) : (β : ℂ) ^ 2 ≠ (k : ℂ) ^ 2 * (εm * εd / (εm + εd)) := by
  intro h
  have := congrArg Complex.im h
  have hp := lossy_sppIndexSq_im_pos hd hm
  rw [← ofReal_pow, ← ofReal_pow, ofReal_im, im_ofReal_mul] at this
  have : 0 < k ^ 2 * (εm * εd / (εm + εd)).im := by positivity
  linarith

/-! ### Section 5: Born-level interface tomography on the Ewald disk -/

/-- The interface plane. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- 2D Born amplitude on the interface plane: outgoing (conjugated) times incident plane wave. -/
def bornAmp (η : E2 → ℂ) (k : ℝ) (θ θ' : E2) : ℂ :=
  ∫ y, cexp (-(I * k * ⟪θ', y⟫)) * η y * cexp (I * k * ⟪θ, y⟫)

theorem bornAmp_eq_fourier (η : E2 → ℂ) (k : ℝ) (θ θ' : E2) :
    bornAmp η k θ θ' = 𝓕 η ((k / (2 * Real.pi)) • (θ' - θ)) := by
  rw [Real.fourier_eq', bornAmp]
  congr 1; funext y
  rw [smul_eq_mul, mul_comm (cexp _) (η y), mul_assoc, ← Complex.exp_add, mul_comm (η y)]
  congr 2
  rw [real_inner_smul_right, inner_sub_right, real_inner_comm y θ, real_inner_comm y θ']
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring

theorem norm_sq_E2 (v : E2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]

/-- Ewald disk in 2D: every `q` with `‖q‖ ≤ 2k` is `k (θ' - θ)` with unit `θ, θ'`. -/
theorem exists_unit_pair {k : ℝ} (hk : 0 < k) {q : E2} (hq : ‖q‖ ≤ 2 * k) :
    ∃ θ θ' : E2, ‖θ‖ = 1 ∧ ‖θ'‖ = 1 ∧ k • (θ' - θ) = q := by
  set r := ‖q‖
  by_cases hr : r = 0
  · have hq0 : q = 0 := norm_eq_zero.1 hr
    refine ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 0 1, by simp, by simp, ?_⟩
    simp [hq0]
  have hr0 : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
  have hrr : q 0 ^ 2 + q 1 ^ 2 = r ^ 2 := (norm_sq_E2 q).symm
  set h := Real.sqrt (k ^ 2 - r ^ 2 / 4)
  have hh : h ^ 2 = k ^ 2 - r ^ 2 / 4 := Real.sq_sqrt (by nlinarith [norm_nonneg q])
  let a : E2 := !₂[q 0 / 2 - h / r * q 1, q 1 / 2 + h / r * q 0]
  let b : E2 := !₂[-q 0 / 2 - h / r * q 1, -q 1 / 2 + h / r * q 0]
  have na : ‖a‖ ^ 2 = k ^ 2 := by
    rw [norm_sq_E2]; simp [a]; field_simp; nlinarith [hh, hrr]
  have nb : ‖b‖ ^ 2 = k ^ 2 := by
    rw [norm_sq_E2]; simp [b]; field_simp; nlinarith [hh, hrr]
  have hn : ∀ v : E2, ‖v‖ ^ 2 = k ^ 2 → ‖k⁻¹ • v‖ = 1 := by
    intro v hv
    have : ‖v‖ = k := by
      have := (sq_eq_sq₀ (norm_nonneg v) hk.le).1 hv; exact this
    rw [norm_smul, this, Real.norm_eq_abs, abs_inv, abs_of_pos hk, inv_mul_cancel₀ hk.ne']
  refine ⟨k⁻¹ • b, k⁻¹ • a, hn b nb, hn a na, ?_⟩
  rw [← smul_sub, smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
  ext i; fin_cases i <;> simp [a, b] <;> ring

theorem norm_sub_le_two {k : ℝ} (hk : 0 ≤ k) {θ θ' : E2} (h : ‖θ‖ = 1) (h' : ‖θ'‖ = 1) :
    ‖k • (θ' - θ)‖ ≤ 2 * k := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk]
  have := norm_sub_le θ' θ
  nlinarith

theorem ewald_disk {k : ℝ} (hk : 0 < k) :
    {q : E2 | ∃ θ θ' : E2, ‖θ‖ = 1 ∧ ‖θ'‖ = 1 ∧ k • (θ' - θ) = q} = closedBall 0 (2 * k) := by
  ext q; simp only [Set.mem_ofPred_eq, mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨θ, θ', h, h', rfl⟩; exact norm_sub_le_two hk.le h h'
  · exact exists_unit_pair hk

theorem exists_pair_freq {k : ℝ} (hk : 0 < k) {ξ : E2} (hξ : ‖ξ‖ ≤ k / Real.pi) :
    ∃ p : E2 × E2, ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ (k / (2 * Real.pi)) • (p.2 - p.1) = ξ := by
  have hq : ‖(2 * Real.pi) • ξ‖ ≤ 2 * k := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [le_div_iff₀ Real.pi_pos] at hξ; nlinarith
  obtain ⟨θ, θ', h, h', he⟩ := exists_unit_pair hk hq
  refine ⟨(θ, θ'), h, h', ?_⟩
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  change (k / (2 * Real.pi)) • (θ' - θ) = ξ
  rw [div_eq_mul_inv, mul_comm, ← smul_smul, he, smul_smul, inv_mul_cancel₀ hπ, one_smul]

/-- Chosen illumination/observation pair realising frequency `ξ` (junk outside the disk). -/
def pairOf (k : ℝ) (ξ : E2) : E2 × E2 :=
  if h : 0 < k ∧ ‖ξ‖ ≤ k / Real.pi then Classical.choose (exists_pair_freq h.1 h.2) else (0, 0)

theorem pairOf_spec {k : ℝ} (hk : 0 < k) {ξ : E2} (hξ : ‖ξ‖ ≤ k / Real.pi) :
    ‖(pairOf k ξ).1‖ = 1 ∧ ‖(pairOf k ξ).2‖ = 1 ∧
      (k / (2 * Real.pi)) • ((pairOf k ξ).2 - (pairOf k ξ).1) = ξ := by
  rw [pairOf, dite_eq_left_of_eq_true (eq_true ⟨hk, hξ⟩)]
  exact Classical.choose_spec (exists_pair_freq hk hξ)

/-- Born-data spectrum: read data at the chosen pair inside the Ewald disk, zero outside. -/
def reconFreq (D : E2 → E2 → ℂ) (k : ℝ) (ξ : E2) : ℂ :=
  if ‖ξ‖ ≤ k / Real.pi then D (pairOf k ξ).1 (pairOf k ξ).2 else 0

theorem reconFreq_bornAmp {η : E2 → ℂ} {k : ℝ} (hk : 0 < k) {ξ : E2}
    (hξ : ‖ξ‖ ≤ k / Real.pi) : reconFreq (bornAmp η k) k ξ = 𝓕 η ξ := by
  rw [reconFreq, ite_eq_left_of_eq_true _ _ (eq_true hξ), bornAmp_eq_fourier,
    (pairOf_spec hk hξ).2.2]

theorem reconFreq_eq_fourier {η : E2 → ℂ} {k : ℝ} (hk : 0 < k)
    (hband : ∀ ξ : E2, k / Real.pi < ‖ξ‖ → 𝓕 η ξ = 0) :
    reconFreq (bornAmp η k) k = 𝓕 η := by
  funext ξ
  by_cases hξ : ‖ξ‖ ≤ k / Real.pi
  · exact reconFreq_bornAmp hk hξ
  · rw [reconFreq, ite_eq_right_of_eq_false _ _ (eq_false hξ), hband ξ (not_le.1 hξ)]

/-- Exact recovery of a band-limited interface perturbation from its Born SPP data. -/
theorem recover {η : E2 → ℂ} {k : ℝ} (hk : 0 < k) (hc : Continuous η) (hi : Integrable η)
    (hF : Integrable (𝓕 η)) (hband : ∀ ξ : E2, k / Real.pi < ‖ξ‖ → 𝓕 η ξ = 0) :
    𝓕⁻ (reconFreq (bornAmp η k) k) = η := by
  rw [reconFreq_eq_fourier hk hband]; exact hc.fourierInv_fourier_eq hi hF

theorem fourierInv_sub_of_integrable {f g : E2 → ℂ} (hf : Integrable f) (hg : Integrable g)
    (x : E2) : 𝓕⁻ f x - 𝓕⁻ g x = 𝓕⁻ (f - g) x := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg,
    Real.fourierInv_eq_fourier_neg, Real.fourier_eq, Real.fourier_eq, Real.fourier_eq,
    ← integral_sub ((Real.fourierIntegral_convergent_iff _).2 hf)
      ((Real.fourierIntegral_convergent_iff _).2 hg)]
  congr 1; funext v; simp [smul_sub]

theorem volume_real_closedBall (ρ : ℝ) (hρ : 0 ≤ ρ) :
    volume.real (closedBall (0 : E2) ρ) = ρ ^ 2 * Real.pi := by
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ, ENNReal.toReal_ofReal Real.pi_pos.le]

/-- Noisy stability: data error `δ` gives pointwise image error `δ · π (k/π)²`. -/
theorem recover_noisy {η : E2 → ℂ} {k δ : ℝ} (hk : 0 < k) (hc : Continuous η)
    (hi : Integrable η) (hF : Integrable (𝓕 η))
    (hband : ∀ ξ : E2, k / Real.pi < ‖ξ‖ → 𝓕 η ξ = 0) (D : E2 → E2 → ℂ)
    (hD : ∀ θ θ' : E2, ‖θ‖ = 1 → ‖θ'‖ = 1 → ‖D θ θ' - bornAmp η k θ θ'‖ ≤ δ)
    (hDi : Integrable (reconFreq D k)) (x : E2) :
    ‖𝓕⁻ (reconFreq D k) x - η x‖ ≤ δ * ((k / Real.pi) ^ 2 * Real.pi) := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hD _ _ (by simp) (by simp) :
    ‖D (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) -
      bornAmp η k (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)‖ ≤ δ)
  conv_lhs => rw [← recover hk hc hi hF hband]
  rw [reconFreq_eq_fourier hk hband] at *
  rw [fourierInv_sub_of_integrable hDi hF, Real.fourierInv_eq_fourier_neg]
  refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
  have hρ : 0 ≤ k / Real.pi := by positivity
  have hbound : ∀ ξ, ‖(reconFreq D k - 𝓕 η) ξ‖ ≤
      (closedBall (0 : E2) (k / Real.pi)).indicator (fun _ => δ) ξ := by
    intro ξ
    by_cases hξ : ‖ξ‖ ≤ k / Real.pi
    · have hm : ξ ∈ closedBall (0 : E2) (k / Real.pi) := by simpa using hξ
      rw [Set.indicator_of_mem hm, Pi.sub_apply, reconFreq, ite_eq_left_of_eq_true _ _ (eq_true hξ),
        ← reconFreq_bornAmp (η := η) hk hξ, reconFreq, ite_eq_left_of_eq_true _ _ (eq_true hξ)]
      obtain ⟨h1, h2, -⟩ := pairOf_spec hk hξ
      exact hD _ _ h1 h2
    · have hm : ξ ∉ closedBall (0 : E2) (k / Real.pi) := by simpa using hξ
      rw [Set.indicator_of_notMem hm, Pi.sub_apply, reconFreq,
        ite_eq_right_of_eq_false _ _ (eq_false hξ),
        hband ξ (not_le.1 hξ), sub_zero, norm_zero]
  calc ∫ ξ, ‖(reconFreq D k - 𝓕 η) ξ‖
      ≤ ∫ ξ, (closedBall (0 : E2) (k / Real.pi)).indicator (fun _ => δ) ξ := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        · exact (integrableOn_const (measure_closedBall_lt_top).ne).integrable_indicator
            measurableSet_closedBall
        · exact Filter.Eventually.of_forall hbound
    _ = δ * ((k / Real.pi) ^ 2 * Real.pi) := by
        rw [integral_indicator_const _ measurableSet_closedBall, volume_real_closedBall _ hρ,
          smul_eq_mul, mul_comm]

/-! ### Section 6: Capstones -/

/-- Lossless Drude metal: a bound SPP exists iff `ω² (1 + ε_d) < ωp²` (below `ωp/√(1+ε_d)`). -/
theorem drude_spp_window {ωp ω εd k : ℝ} (hω : 0 < ω) (hd : 0 < εd) (hk : 0 < k) :
    (∃ β κd κm, IsBoundSPP εd (drude ωp 0 ω).re k β κd κm) ↔ ω ^ 2 * (1 + εd) < ωp ^ 2 := by
  rw [exists_boundSPP_iff hd hk, drude_lossless ωp ω hω, ofReal_re]
  have h2 : 0 < ω ^ 2 := by positivity
  constructor
  · intro h
    have : 1 + εd < ωp ^ 2 / ω ^ 2 := by linarith
    rw [lt_div_iff₀ h2] at this; linarith
  · intro h
    have : 1 + εd < ωp ^ 2 / ω ^ 2 := by rw [lt_div_iff₀ h2]; linarith
    linarith

/-- A bound SPP has positive wavenumber squared beyond the dielectric light line. -/
theorem IsBoundSPP.beyond_lightline {εd εm k β κd κm : ℝ} (h : IsBoundSPP εd εm k β κd κm) :
    εd * k ^ 2 < β ^ 2 := by
  obtain ⟨h1, -, h3, -, -⟩ := h
  nlinarith

/-- **SPP mode capstone.** For `ε_m < -ε_d` there is a bound TM mode with `β > 0`,
`β² = k² ε_m ε_d / (ε_m + ε_d) > ε_d k²`, whose 3D fields solve both Helmholtz equations,
match across the interface (value and TM flux) and decay on both sides. -/
theorem spp_mode {εd εm k : ℝ} (hd : 0 < εd) (hk : 0 < k) (hm : εm < -εd) :
    ∃ β κd κm : ℝ, 0 < β ∧ IsBoundSPP εd εm k β κd κm ∧
      β ^ 2 = k ^ 2 * sppIndexSq εd εm ∧ εd * k ^ 2 < β ^ 2 ∧
      ∀ (A : ℂ) (θ₁ θ₂ : ℝ), A ≠ 0 → θ₁ ^ 2 + θ₂ ^ 2 = 1 →
        (∀ x y z, lap3 (upperField A β θ₁ θ₂ κd) x y z +
            (εd * k ^ 2 : ℝ) * upperField A β θ₁ θ₂ κd x y z = 0) ∧
        (∀ x y z, lap3 (lowerField A β θ₁ θ₂ κm) x y z +
            (εm * k ^ 2 : ℝ) * lowerField A β θ₁ θ₂ κm x y z = 0) ∧
        (∀ x y, upperField A β θ₁ θ₂ κd x y 0 = lowerField A β θ₁ θ₂ κm x y 0) ∧
        (∀ x y, ((εd : ℂ))⁻¹ * deriv (fun z => upperField A β θ₁ θ₂ κd x y z) 0 =
            ((εm : ℂ))⁻¹ * deriv (fun z => lowerField A β θ₁ θ₂ κm x y z) 0) ∧
        (∀ x y, Tendsto (fun z => upperField A β θ₁ θ₂ κd x y z) atTop (𝓝 0)) ∧
        (∀ x y, Tendsto (fun z => lowerField A β θ₁ θ₂ κm x y z) atBot (𝓝 0)) := by
  obtain ⟨β₀, κd, κm, h⟩ := (exists_boundSPP_iff hd hk).2 hm
  have hb : IsBoundSPP εd εm k |β₀| κd κm := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨h1, h2, by rw [sq_abs]; exact h3, by rw [sq_abs]; exact h4, h5⟩
  have hlight := hb.beyond_lightline
  have hβ : 0 < |β₀| := by
    rcases (abs_nonneg β₀).lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at hlight; nlinarith
  refine ⟨|β₀|, κd, κm, hβ, hb, hb.dispersion hd hk, hlight, ?_⟩
  intro A θ₁ θ₂ hA hθ
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  exact ⟨helmholtz_upper hθ h3, helmholtz_lower hθ h4, fields_continuous A _ θ₁ θ₂ κd κm,
    fun x y => (flux_continuous_iff hA _ θ₁ θ₂ κd κm x y).2 h5,
    tendsto_upperField A _ θ₁ θ₂ h1, tendsto_lowerField A _ θ₁ θ₂ h2⟩

/-- Resolution gain: the SPP Ewald disk (frequency radius `β/π`) strictly contains the
dielectric one (radius `√ε_d k / π`). -/
theorem spp_resolution_gain {εd k β : ℝ} (hd : 0 < εd) (hk : 0 < k) (hβ : 0 < β)
    (h : εd * k ^ 2 < β ^ 2) : Real.sqrt εd * k / Real.pi < β / Real.pi := by
  apply div_lt_div_of_pos_right _ Real.pi_pos
  simpa using no_direct_coupling hd hk hβ h (Real.pi / 2)

/-- **Tomography capstone.** For a metal with `ε_m < -ε_d` there is a bound SPP wavenumber
`β > √ε_d k` such that the Born SPP data `bornAmp η β` on unit illumination/observation pairs
determine every continuous integrable `η` whose spectrum lives in the SPP Ewald disk
`‖ξ‖ ≤ β/π`, exactly; noisy data give the explicit pointwise bound `δ π (β/π)²`. -/
theorem spp_tomography {εd εm k : ℝ} (hd : 0 < εd) (hk : 0 < k) (hm : εm < -εd) :
    ∃ β : ℝ, 0 < β ∧ β ^ 2 = k ^ 2 * sppIndexSq εd εm ∧
      Real.sqrt εd * k / Real.pi < β / Real.pi ∧
      ∀ η : E2 → ℂ, Continuous η → Integrable η → Integrable (𝓕 η) →
        (∀ ξ : E2, β / Real.pi < ‖ξ‖ → 𝓕 η ξ = 0) →
        𝓕⁻ (reconFreq (bornAmp η β) β) = η ∧
        ∀ (δ : ℝ) (D : E2 → E2 → ℂ),
          (∀ θ θ' : E2, ‖θ‖ = 1 → ‖θ'‖ = 1 → ‖D θ θ' - bornAmp η β θ θ'‖ ≤ δ) →
          Integrable (reconFreq D β) →
          ∀ x, ‖𝓕⁻ (reconFreq D β) x - η x‖ ≤ δ * ((β / Real.pi) ^ 2 * Real.pi) := by
  obtain ⟨β, κd, κm, hβ, hb, hdisp, hlight, -⟩ := spp_mode hd hk hm
  refine ⟨β, hβ, hdisp, spp_resolution_gain hd hk hβ hlight, ?_⟩
  intro η hc hi hF hband
  exact ⟨recover hβ hc hi hF hband, fun δ D hD hDi x => recover_noisy hβ hc hi hF hband D hD hDi x⟩

end MathlibExt.Analysis.Scattering.SurfacePlasmonPolaritonWaveguideTomography3D
