/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HelmholtzPDERadiation

/-!
# Slab Waveguide Mode Tomography in `ℝ² × (0, H)`

Inverse scattering in a planar acoustic waveguide (slab) `ℝ² × (0, H)` through its transverse
modes. Everything is closed form; Mathlib has no 2D Hankel functions, so the waveguide Green
function is handled through its modal (`x₂`-invariant, one longitudinal coordinate `s`) kernel.

## Main results

1. **Transverse modes (`Sections 1, 4`).** `sinMode` (Dirichlet / sound-soft walls) and `cosMode`
   (Neumann / sound-hard walls) satisfy `φ_m'' = -(mπ/H)² φ_m` (`hasDerivAt_deriv_sinMode`), the
   wall conditions (`sinMode_boundary`, `deriv_cosMode_boundary`) and exact orthogonality on
   `(0, H)` (`integral_sinMode_mul_sinMode`, `integral_cosMode_mul_cosMode`).
2. **Guided modes solve the 3D Helmholtz equation (`Section 6`).** `guidedMode H m a x =
   e^{i⟨x,a⟩} sin(mπ x₃/H)` equals a difference of two plane waves
   (`guidedMode_eq_planeWaves`), so `Δu + k²u = 0` on all of `ℝ³` under the dispersion relation
   `|a|² + (mπ/H)² = k²`, `a ⊥ e₃` (`helmholtz_guidedMode`), and `u = 0` on both walls.
3. **Propagating vs evanescent cutoff (`Section 3`).** Mode `m` propagates iff `mπ/H < k`
   (`isPropagating_iff`); the propagating Dirichlet modes are exactly `Ioo 0 ⌈kH/π⌉₊`
   (`dirichlet_propagating_iff`, count `⌈kH/π⌉₊ - 1`). The outgoing modal wavenumber
   `β_m` (`Im β_m ≥ 0`, `β_m² = k² - (mπ/H)²`) gives `|e^{iβ_m s}| = 1` for propagating modes and
   `e^{-γ_m s}` (`γ_m ≥ mπ/H - k`) for evanescent ones, which die out with distance.
   The modal factors are absolutely summable for `s > 0` (`summable_norm_exp_beta`, explicit
   tail bound `tsum_norm_exp_beta_tail_le`) and NOT summable on the source plane `s = 0`
   (`not_summable_norm_exp_beta_zero`).
4. **Modal Green kernel (`Section 4`).** `g_m(s) = i e^{iβ_m|s|}/(2β_m)` solves `g'' = -β_m² g`
   off `s = 0` with unit jump `g'(0⁺) - g'(0⁻) = -1`; each modal term `φ_m(z) g_m(s)` solves
   `(∂_s² + ∂_z² + k²) = 0`; the modal Green series `∑ (2/H) φ_m(z) φ_m(z') g_m(s)` converges
   absolutely for `s ≠ 0` under a non-cutoff gap `c ≤ |β_m|` (`summable_modalGreenTerm`).
5. **Modal Born inversion (`Sections 2, 5`).** With `η̂(q, z)` the horizontal Fourier transform and
   first-Born modal data `k² ∫₀ᴴ η̂(ξ' - ξ, z) φ_m φ_n dz`:
   - **Neumann walls**, modes `0..M`: the cosine coefficients `C_p`, `p ≤ 2M`, of `η̂(q, ·)` are
     recovered by the explicit formula `neumannInvert` (`neumann_modal_born_inversion`), with
     noisy stability `3δ / k²` (`neumann_modal_born_stability`).
   - **Dirichlet walls** only see differences `C_0 - C_{2j}`, `C_1 - C_{2j+1}`; the horizontally
     modulated wall comb `a(ρ) (1/H + (2/H) ∑_{j ≤ M} cos(2jπz/H))` has ZERO Dirichlet Born data
     on modes `≤ M` at every horizontal transfer (`bornDirichlet_wallCombContrast_eq_zero`)
     while its Neumann `(0,0)` datum is `k² â(ξ' - ξ)` (`bornNeumann_wallCombContrast_zero`).

## Scope (honest)

- The modal Born data are a model: the horizontal integral is taken first (no Fubini step), and
  recovery is of the cosine coefficients `p ≤ 2M` of `η̂(q, ·)` at each transfer `q`, not of `η`
  itself (no completeness of the cosine system is used).
- The full 3D waveguide Green function (2D Hankel / Macdonald modal kernels) and a volume
  Lippmann–Schwinger operator built from it are NOT formalized; the modal kernel is the
  `x₂`-invariant one-longitudinal-coordinate kernel, and the termwise PDE is not summed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.WaveguideModeTomography3D

open Real Laplacian
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation

/-! ### Section 1: transverse modes -/


def modeFreq (H : ℝ) (m : ℕ) : ℝ := m * π / H
def sinMode (H : ℝ) (m : ℕ) (z : ℝ) : ℝ := Real.sin (modeFreq H m * z)
def cosMode (H : ℝ) (m : ℕ) (z : ℝ) : ℝ := Real.cos (modeFreq H m * z)

theorem modeFreq_mul_self {H : ℝ} (hH : 0 < H) (m : ℕ) : modeFreq H m * H = m * π := by
  unfold modeFreq; field_simp

theorem integral_cosMode {H : ℝ} (hH : 0 < H) (p : ℕ) :
    ∫ z in (0 : ℝ)..H, cosMode H p z = if p = 0 then H else 0 := by
  unfold cosMode
  split_ifs with hp
  · subst hp; simp [modeFreq]
  · have hc : modeFreq H p ≠ 0 := by
      unfold modeFreq; have : (p : ℝ) ≠ 0 := by exact_mod_cast hp
      positivity
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hc, integral_cos,
      modeFreq_mul_self hH, mul_zero, Real.sin_zero, Real.sin_nat_mul_pi]
    simp

theorem cos_natAbs_mul (m n : ℕ) (t : ℝ) :
    Real.cos ((((m : ℤ) - n).natAbs : ℝ) * t) = Real.cos (((m : ℝ) - n) * t) := by
  rw [Nat.cast_natAbs]
  push_cast
  rcases abs_choice ((m : ℝ) - n) with h | h <;> rw [h]
  rw [neg_mul, Real.cos_neg]

theorem cosMode_mul_cosMode (H : ℝ) (m n : ℕ) (z : ℝ) :
    cosMode H m z * cosMode H n z =
      (cosMode H ((m : ℤ) - n).natAbs z + cosMode H (m + n) z) / 2 := by
  unfold cosMode modeFreq
  have h1 : (((m : ℤ) - n).natAbs : ℝ) * π / H * z = (((m : ℤ) - n).natAbs : ℝ) * (π / H * z) := by
    ring
  rw [h1, cos_natAbs_mul]
  have e1 : ((m : ℝ) - n) * (π / H * z) = m * π / H * z - n * π / H * z := by ring
  have e2 : ((m + n : ℕ) : ℝ) * π / H * z = m * π / H * z + n * π / H * z := by push_cast; ring
  rw [e1, e2, Real.cos_sub, Real.cos_add]; ring

theorem sinMode_mul_sinMode (H : ℝ) (m n : ℕ) (z : ℝ) :
    sinMode H m z * sinMode H n z =
      (cosMode H ((m : ℤ) - n).natAbs z - cosMode H (m + n) z) / 2 := by
  unfold sinMode cosMode modeFreq
  have h1 : (((m : ℤ) - n).natAbs : ℝ) * π / H * z = (((m : ℤ) - n).natAbs : ℝ) * (π / H * z) := by
    ring
  rw [h1, cos_natAbs_mul]
  have e1 : ((m : ℝ) - n) * (π / H * z) = m * π / H * z - n * π / H * z := by ring
  have e2 : ((m + n : ℕ) : ℝ) * π / H * z = m * π / H * z + n * π / H * z := by push_cast; ring
  rw [e1, e2, Real.cos_sub, Real.cos_add]; ring

/-- orthogonality of cosine modes -/
theorem integral_cosMode_mul_cosMode {H : ℝ} (hH : 0 < H) (m n : ℕ) :
    ∫ z in (0 : ℝ)..H, cosMode H m z * cosMode H n z =
      ((if m = n then H else 0) + (if m + n = 0 then H else 0)) / 2 := by
  simp_rw [cosMode_mul_cosMode]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add, integral_cosMode hH,
    integral_cosMode hH]
  · congr 2; simp [Int.natAbs_eq_zero, sub_eq_zero]
  all_goals exact
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _

theorem integral_sinMode_mul_sinMode {H : ℝ} (hH : 0 < H) (m n : ℕ) :
    ∫ z in (0 : ℝ)..H, sinMode H m z * sinMode H n z =
      ((if m = n then H else 0) - (if m + n = 0 then H else 0)) / 2 := by
  simp_rw [sinMode_mul_sinMode]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub, integral_cosMode hH,
    integral_cosMode hH]
  · congr 2; simp [Int.natAbs_eq_zero, sub_eq_zero]
  all_goals exact
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _


/-! ### Section 2: modal Born data on `(0, H)` -/
def cosCoeff (H : ℝ) (f : ℝ → ℂ) (p : ℕ) : ℂ := ∫ z in (0 : ℝ)..H, f z * (cosMode H p z : ℂ)

def neumannData (H : ℝ) (f : ℝ → ℂ) (m n : ℕ) : ℂ :=
  ∫ z in (0 : ℝ)..H, f z * ((cosMode H m z * cosMode H n z : ℝ) : ℂ)

def dirichletData (H : ℝ) (f : ℝ → ℂ) (m n : ℕ) : ℂ :=
  ∫ z in (0 : ℝ)..H, f z * ((sinMode H m z * sinMode H n z : ℝ) : ℂ)

@[fun_prop] theorem continuous_cosMode (H : ℝ) (p : ℕ) : Continuous (cosMode H p) :=
  Real.continuous_cos.comp (continuous_const.mul continuous_id)

theorem intervalIntegrable_mul_cosMode {H : ℝ} {f : ℝ → ℂ}
    (hf : IntervalIntegrable f MeasureTheory.volume 0 H) (p : ℕ) :
    IntervalIntegrable (fun z => f z * (cosMode H p z : ℂ)) MeasureTheory.volume 0 H :=
  hf.mul_continuousOn (Complex.continuous_ofReal.comp (continuous_cosMode H p)).continuousOn

theorem neumannData_eq {H : ℝ} {f : ℝ → ℂ}
    (hf : IntervalIntegrable f MeasureTheory.volume 0 H) (m n : ℕ) :
    neumannData H f m n = (cosCoeff H f ((m : ℤ) - n).natAbs + cosCoeff H f (m + n)) / 2 := by
  unfold neumannData cosCoeff
  rw [← intervalIntegral.integral_add (intervalIntegrable_mul_cosMode hf _)
    (intervalIntegrable_mul_cosMode hf _), ← intervalIntegral.integral_div]
  congr 1; ext z
  rw [cosMode_mul_cosMode]; push_cast; ring

theorem dirichletData_eq {H : ℝ} {f : ℝ → ℂ}
    (hf : IntervalIntegrable f MeasureTheory.volume 0 H) (m n : ℕ) :
    dirichletData H f m n = (cosCoeff H f ((m : ℤ) - n).natAbs - cosCoeff H f (m + n)) / 2 := by
  unfold dirichletData cosCoeff
  rw [← intervalIntegral.integral_sub (intervalIntegrable_mul_cosMode hf _)
    (intervalIntegrable_mul_cosMode hf _), ← intervalIntegral.integral_div]
  congr 1; ext z
  rw [sinMode_mul_sinMode]; push_cast; ring

/-- Explicit Neumann modal inversion from modes `0..M`. -/
def neumannInvert (M : ℕ) (B : ℕ → ℕ → ℂ) (p : ℕ) : ℂ :=
  if p ≤ M then B 0 p else 2 * B M (p - M) - B 0 (2 * M - p)


theorem neumannInvert_eq_cosCoeff {H : ℝ} {f : ℝ → ℂ}
    (hf : IntervalIntegrable f MeasureTheory.volume 0 H) {M p : ℕ} (hp : p ≤ 2 * M) :
    neumannInvert M (neumannData H f) p = cosCoeff H f p := by
  unfold neumannInvert
  split_ifs with h
  · rw [neumannData_eq hf]; simp
  · rw [neumannData_eq hf, neumannData_eq hf]
    have h1 : ((M : ℤ) - (p - M : ℕ)).natAbs = 2 * M - p := by omega
    have h2 : M + (p - M) = p := by omega
    have h3 : ((0 : ℕ) : ℤ) - ((2 * M - p : ℕ) : ℤ) = -((2 * M - p : ℕ) : ℤ) := by simp
    rw [h1, h2]; simp only [Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast, zero_add]
    ring

/-- Neumann data on modes `0..M` only enter the inversion. -/
theorem neumannInvert_congr {M : ℕ} {B B' : ℕ → ℕ → ℂ}
    (h : ∀ m ≤ M, ∀ n ≤ M, B m n = B' m n) {p : ℕ} (hp : p ≤ 2 * M) :
    neumannInvert M B p = neumannInvert M B' p := by
  unfold neumannInvert
  split_ifs with h0
  · exact h 0 (Nat.zero_le _) p h0
  · rw [h M le_rfl (p - M) (by omega), h 0 (Nat.zero_le _) (2 * M - p) (by omega)]

theorem norm_neumannInvert_sub_le {M : ℕ} {B B' : ℕ → ℕ → ℂ} {δ : ℝ}
    (h : ∀ m ≤ M, ∀ n ≤ M, ‖B m n - B' m n‖ ≤ δ) {p : ℕ} (hp : p ≤ 2 * M) :
    ‖neumannInvert M B p - neumannInvert M B' p‖ ≤ 3 * δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (h 0 (Nat.zero_le _) 0 (Nat.zero_le _))
  unfold neumannInvert
  split_ifs with h0
  · linarith [h 0 (Nat.zero_le _) p h0]
  · have e : 2 * B M (p - M) - B 0 (2 * M - p) - (2 * B' M (p - M) - B' 0 (2 * M - p)) =
        2 * (B M (p - M) - B' M (p - M)) - (B 0 (2 * M - p) - B' 0 (2 * M - p)) := by ring
    rw [e]
    calc _ ≤ ‖2 * (B M (p - M) - B' M (p - M))‖ + ‖B 0 (2 * M - p) - B' 0 (2 * M - p)‖ :=
          norm_sub_le _ _
      _ ≤ 2 * δ + δ := by
          rw [norm_mul, Complex.norm_two]
          gcongr
          · exact h M le_rfl _ (by omega)
          · exact h 0 (Nat.zero_le _) _ (by omega)
      _ = 3 * δ := by ring


/-- Dirichlet data on modes `1..M` determine only the differences `C₀ - C_{2j}`. -/
theorem cosCoeff_zero_sub_even {H : ℝ} {f : ℝ → ℂ}
    (hf : IntervalIntegrable f MeasureTheory.volume 0 H) (j : ℕ) :
    cosCoeff H f 0 - cosCoeff H f (2 * j) = 2 * dirichletData H f j j := by
  rw [dirichletData_eq hf]; simp [two_mul]

theorem cosCoeff_one_sub_odd {H : ℝ} {f : ℝ → ℂ}
    (hf : IntervalIntegrable f MeasureTheory.volume 0 H) (j : ℕ) :
    cosCoeff H f 1 - cosCoeff H f (2 * j + 1) = 2 * dirichletData H f j (j + 1) := by
  rw [dirichletData_eq hf]
  have h1 : ((j : ℤ) - ((j + 1 : ℕ) : ℤ)).natAbs = 1 := by omega
  have h2 : j + (j + 1) = 2 * j + 1 := by ring
  rw [h1, h2]; ring

/-- The wall comb `1/H + (2/H) ∑_{j=1}^M cos(2jπz/H)`. -/
def wallComb (H : ℝ) (M : ℕ) (z : ℝ) : ℝ :=
  1 / H + 2 / H * ∑ j ∈ Finset.Icc 1 M, cosMode H (2 * j) z

theorem continuous_wallComb (H : ℝ) (M : ℕ) : Continuous (wallComb H M) := by
  unfold wallComb
  fun_prop

theorem integral_wallComb_mul_cosMode {H : ℝ} (hH : 0 < H) (M p : ℕ) :
    ∫ z in (0 : ℝ)..H, wallComb H M z * cosMode H p z =
      (if p = 0 then 1 else 0) + ∑ j ∈ Finset.Icc 1 M, if 2 * j = p then 1 else 0 := by
  unfold wallComb
  simp_rw [add_mul, mul_assoc, Finset.sum_mul]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · rw [integral_cosMode hH, Finset.mul_sum]
    congr 1
    · split_ifs <;> simp [hH.ne']
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [integral_cosMode_mul_cosMode hH]
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have : 2 * j + p ≠ 0 := by omega
      simp only [this, ↓reduceIte, add_zero]
      split_ifs <;> simp [hH.ne']
  · intro j _
    exact ((continuous_cosMode H _).mul (continuous_cosMode H _)).intervalIntegrable _ _
  · exact (continuous_const.mul (continuous_cosMode H _)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun z => 2 / H * ∑ i ∈ Finset.Icc 1 M,
      cosMode H (2 * i) z * cosMode H p z).intervalIntegrable _ _

theorem comb_coeff_eq {M p : ℕ} (hp : p ≤ 2 * M) :
    ((if p = 0 then 1 else 0) + ∑ j ∈ Finset.Icc 1 M, if 2 * j = p then (1 : ℝ) else 0) =
      if Even p then 1 else 0 := by
  rcases Nat.even_or_odd p with ⟨i, hi⟩ | ⟨i, hi⟩
  · have hev : Even p := ⟨i, hi⟩
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · have hp0 : p = 0 := by omega
      subst hp0
      rw [Finset.sum_eq_zero]
      · simp
      · intro j hj
        have := (Finset.mem_Icc.mp hj).1
        simp [show ¬ (2 * j = 0) by omega]
    · rw [Finset.sum_eq_single i]
      · simp [hev, show p ≠ 0 by omega, show 2 * i = p by omega]
      · intro j _ hji
        simp [show ¬ (2 * j = p) by omega]
      · intro hi'
        exact absurd (Finset.mem_Icc.mpr ⟨h0, by omega⟩) hi'
  · have hodd : ¬ Even p := by rintro ⟨r, hr⟩; omega
    rw [Finset.sum_eq_zero]
    · simp [hodd, show p ≠ 0 by omega]
    · intro j _
      simp [show ¬ (2 * j = p) by omega]

/-- cosine coefficients of the wall comb: `1` on even indices `≤ 2M`, `0` on odd ones. -/
theorem cosCoeff_wallComb {H : ℝ} (hH : 0 < H) {M p : ℕ} (hp : p ≤ 2 * M) :
    cosCoeff H (fun z => (wallComb H M z : ℂ)) p = if Even p then 1 else 0 := by
  unfold cosCoeff
  have : (fun z => (wallComb H M z : ℂ) * (cosMode H p z : ℂ)) =
      fun z => ((wallComb H M z * cosMode H p z : ℝ) : ℂ) := by ext z; push_cast; ring
  rw [this, intervalIntegral.integral_ofReal, integral_wallComb_mul_cosMode hH, comb_coeff_eq hp]
  split_ifs <;> simp

theorem even_natAbs_sub_iff (m n : ℕ) : Even ((m : ℤ) - n).natAbs ↔ Even (m + n) := by
  rw [Int.natAbs_even, Int.even_sub, ← Int.even_add]; exact_mod_cast Iff.rfl

/-- **Dirichlet non-identifiability:** the wall comb is invisible to Dirichlet modes `0..M`. -/
theorem dirichletData_wallComb {H : ℝ} (hH : 0 < H) {M m n : ℕ} (hm : m ≤ M) (hn : n ≤ M) :
    dirichletData H (fun z => (wallComb H M z : ℂ)) m n = 0 := by
  have hf : IntervalIntegrable (fun z => (wallComb H M z : ℂ)) MeasureTheory.volume 0 H :=
    (Complex.continuous_ofReal.comp (continuous_wallComb H M)).intervalIntegrable _ _
  rw [dirichletData_eq hf, cosCoeff_wallComb hH (by omega), cosCoeff_wallComb hH (by omega)]
  have h := even_natAbs_sub_iff m n
  rw [Int.natAbs_even] at h
  simp [h]

theorem neumannData_wallComb_zero {H : ℝ} (hH : 0 < H) (M : ℕ) :
    neumannData H (fun z => (wallComb H M z : ℂ)) 0 0 = 1 := by
  have hf : IntervalIntegrable (fun z => (wallComb H M z : ℂ)) MeasureTheory.volume 0 H :=
    (Complex.continuous_ofReal.comp (continuous_wallComb H M)).intervalIntegrable _ _
  rw [neumannData_eq hf]; simp [cosCoeff_wallComb hH (Nat.zero_le _)]


/-! ### Section 3: propagating vs evanescent cutoff -/
def IsPropagating (k H : ℝ) (m : ℕ) : Prop := modeFreq H m < k

theorem modeFreq_nonneg {H : ℝ} (hH : 0 < H) (m : ℕ) : 0 ≤ modeFreq H m := by
  unfold modeFreq; positivity

theorem isPropagating_iff {k H : ℝ} (hH : 0 < H) (m : ℕ) :
    IsPropagating k H m ↔ (m : ℝ) < k * H / π := by
  unfold IsPropagating modeFreq
  rw [div_lt_iff₀ hH, lt_div_iff₀ pi_pos]

theorem isPropagating_iff_lt_ceil {k H : ℝ} (hH : 0 < H) (m : ℕ) :
    IsPropagating k H m ↔ m < ⌈k * H / π⌉₊ := by
  rw [isPropagating_iff hH, Nat.lt_ceil]

theorem dirichlet_propagating_iff {k H : ℝ} (hH : 0 < H) (m : ℕ) :
    (1 ≤ m ∧ IsPropagating k H m) ↔ m ∈ Finset.Ioo 0 ⌈k * H / π⌉₊ := by
  rw [isPropagating_iff_lt_ceil hH, Finset.mem_Ioo]; omega

theorem card_dirichlet_propagating (k H : ℝ) :
    (Finset.Ioo 0 ⌈k * H / π⌉₊).card = ⌈k * H / π⌉₊ - 1 := by
  simp

/-- Modal (longitudinal) wavenumber with the outgoing branch `Im β ≥ 0`. -/
def beta (k H : ℝ) (m : ℕ) : ℂ :=
  if modeFreq H m ≤ k then (Real.sqrt (k ^ 2 - modeFreq H m ^ 2) : ℂ)
  else Complex.I * (Real.sqrt (modeFreq H m ^ 2 - k ^ 2) : ℂ)

/-- Decay rate `γ_m = √((mπ/H)² - k²)` of an evanescent mode. -/
def gammaEv (k H : ℝ) (m : ℕ) : ℝ := Real.sqrt (modeFreq H m ^ 2 - k ^ 2)

theorem beta_sq {k H : ℝ} (hk : 0 ≤ k) (hH : 0 < H) (m : ℕ) :
    beta k H m ^ 2 = ((k ^ 2 - modeFreq H m ^ 2 : ℝ) : ℂ) := by
  have hq := modeFreq_nonneg hH m
  unfold beta
  split_ifs with h
  · rw [← Complex.ofReal_pow, Real.sq_sqrt (by nlinarith)]
  · push Not at h
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by nlinarith)]
    push_cast; ring

theorem im_beta_nonneg (k H : ℝ) (m : ℕ) : 0 ≤ (beta k H m).im := by
  unfold beta; split_ifs <;> simp [Real.sqrt_nonneg]

theorem norm_exp_beta (k H : ℝ) (m : ℕ) (s : ℝ) :
    ‖Complex.exp (Complex.I * beta k H m * s)‖ =
      if modeFreq H m ≤ k then 1 else Real.exp (-(gammaEv k H m * s)) := by
  rw [Complex.norm_exp]
  unfold beta gammaEv
  split_ifs with h1
  · simp [Complex.mul_re]
  · congr 1; simp [Complex.mul_re, Complex.mul_im]

theorem sub_le_gammaEv {k H : ℝ} (hk : 0 ≤ k) {m : ℕ} (h : k ≤ modeFreq H m) :
    modeFreq H m - k ≤ gammaEv k H m := by
  unfold gammaEv
  apply Real.le_sqrt_of_sq_le
  nlinarith

/-- Every mode factor is dominated by `e^{ks} e^{-(mπ/H)s}`. -/
theorem norm_exp_beta_le {k H : ℝ} (hk : 0 ≤ k) {s : ℝ} (hs : 0 ≤ s) (m : ℕ) :
    ‖Complex.exp (Complex.I * beta k H m * s)‖ ≤
      Real.exp (k * s) * Real.exp (-(modeFreq H m * s)) := by
  rw [norm_exp_beta, ← Real.exp_add]
  split_ifs with h
  · apply Real.one_le_exp
    nlinarith
  · push Not at h
    apply Real.exp_le_exp.mpr
    have := sub_le_gammaEv hk h.le
    nlinarith

theorem exp_neg_modeFreq_mul (H : ℝ) (m : ℕ) (s : ℝ) :
    Real.exp (-(modeFreq H m * s)) = Real.exp (-(π / H * s)) ^ m := by
  rw [← Real.exp_nat_mul]; congr 1; unfold modeFreq; ring

theorem exp_neg_ratio_lt_one {H s : ℝ} (hH : 0 < H) (hs : 0 < s) :
    Real.exp (-(π / H * s)) < 1 := by
  have := pi_pos; have : 0 < π / H * s := by positivity
  rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)

/-- Off the source plane (`s > 0`) the modal factors are absolutely summable. -/
theorem summable_norm_exp_beta {k H s : ℝ} (hk : 0 ≤ k) (hH : 0 < H) (hs : 0 < s) :
    Summable fun m => ‖Complex.exp (Complex.I * beta k H m * s)‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => norm_exp_beta_le hk hs.le m) ?_
  simp_rw [exp_neg_modeFreq_mul]
  exact (summable_geometric_of_lt_one (Real.exp_pos _).le (exp_neg_ratio_lt_one hH hs)).mul_left _

/-- On the source plane (`s = 0`) the modal factors are not summable. -/
theorem not_summable_norm_exp_beta_zero (k H : ℝ) :
    ¬ Summable fun m => ‖Complex.exp (Complex.I * beta k H m * (0 : ℝ))‖ := by
  simp [summable_const_iff]

/-- Explicit tail bound past `N` modes, `r = e^{-πs/H}`. -/
theorem tsum_norm_exp_beta_tail_le {k H s : ℝ} (hk : 0 ≤ k) (hH : 0 < H) (hs : 0 < s) (N : ℕ) :
    ∑' m, ‖Complex.exp (Complex.I * beta k H (m + N) * s)‖ ≤
      Real.exp (k * s) * Real.exp (-(π / H * s)) ^ N / (1 - Real.exp (-(π / H * s))) := by
  set r := Real.exp (-(π / H * s)) with hr_def
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := exp_neg_ratio_lt_one hH hs
  have hg : Summable fun m : ℕ => Real.exp (k * s) * r ^ N * r ^ m :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hle : ∀ m : ℕ, ‖Complex.exp (Complex.I * beta k H (m + N) * s)‖ ≤
      Real.exp (k * s) * r ^ N * r ^ m := by
    intro m
    have := norm_exp_beta_le (H := H) hk hs.le (m + N)
    rw [exp_neg_modeFreq_mul, ← hr_def, pow_add] at this
    linarith [show Real.exp (k * s) * (r ^ m * r ^ N) = Real.exp (k * s) * r ^ N * r ^ m by ring]
  calc ∑' m, ‖Complex.exp (Complex.I * beta k H (m + N) * s)‖
      ≤ ∑' m : ℕ, Real.exp (k * s) * r ^ N * r ^ m :=
        Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hg) hg
    _ = Real.exp (k * s) * r ^ N / (1 - r) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]; ring

/-- Evanescent modes die out with distance; propagating ones keep unit modulus. -/
theorem tendsto_norm_exp_beta_evanescent {k H : ℝ} (hk : 0 ≤ k) {m : ℕ}
    (h : k < modeFreq H m) :
    Filter.Tendsto (fun s : ℝ => ‖Complex.exp (Complex.I * beta k H m * s)‖) Filter.atTop
      (nhds 0) := by
  have hγ : 0 < gammaEv k H m := by
    unfold gammaEv; apply Real.sqrt_pos.mpr
    nlinarith
  simp only [norm_exp_beta, not_le.mpr h, ↓reduceIte]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop hγ)

theorem norm_exp_beta_propagating {k H : ℝ} {m : ℕ} (h : modeFreq H m ≤ k) (s : ℝ) :
    ‖Complex.exp (Complex.I * beta k H m * s)‖ = 1 := by
  simp [norm_exp_beta, h]

/-! ### Section 4: modal Green kernel -/
/-- 1D modal Green kernel `g_m(s) = i e^{iβ_m|s|}/(2β_m)`, solving `g'' + β_m² g = -δ`. -/
def modalKernel (k H : ℝ) (m : ℕ) (s : ℝ) : ℂ :=
  Complex.I * Complex.exp (Complex.I * beta k H m * |s|) / (2 * beta k H m)

theorem modalKernel_neg (k H : ℝ) (m : ℕ) (s : ℝ) :
    modalKernel k H m (-s) = modalKernel k H m s := by
  simp [modalKernel]

theorem hasDerivAt_modalKernel_pos {k H : ℝ} {m : ℕ} (hβ : beta k H m ≠ 0) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (modalKernel k H m) (-Complex.exp (Complex.I * beta k H m * s) / 2) s := by
  have he : modalKernel k H m =ᶠ[nhds s]
      fun t => Complex.I * Complex.exp (Complex.I * beta k H m * t) / (2 * beta k H m) := by
    filter_upwards [lt_mem_nhds hs] with t ht
    simp [modalKernel, abs_of_pos ht]
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  have h1 : HasDerivAt (fun t : ℝ => Complex.I * beta k H m * (t : ℂ))
      (Complex.I * beta k H m) s := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (Complex.I * beta k H m))
  have h2 := (h1.cexp.const_mul Complex.I).div_const (2 * beta k H m)
  convert h2 using 1
  field_simp
  ring_nf
  simp [Complex.I_sq]

theorem hasDerivAt_modalKernel_neg {k H : ℝ} {m : ℕ} (hβ : beta k H m ≠ 0) {s : ℝ} (hs : s < 0) :
    HasDerivAt (modalKernel k H m) (Complex.exp (Complex.I * beta k H m * (-s)) / 2) s := by
  have h := hasDerivAt_modalKernel_pos hβ (neg_pos.mpr hs)
  have h2 := h.scomp s (hasDerivAt_neg s)
  have he : modalKernel k H m ∘ Neg.neg = modalKernel k H m :=
    funext fun t => modalKernel_neg k H m t
  rw [he] at h2
  convert h2 using 1
  simp only [neg_smul, one_smul]
  push_cast
  ring

theorem deriv_modalKernel_pos {k H : ℝ} {m : ℕ} (hβ : beta k H m ≠ 0) {s : ℝ} (hs : 0 < s) :
    deriv (modalKernel k H m) s = -Complex.exp (Complex.I * beta k H m * s) / 2 :=
  (hasDerivAt_modalKernel_pos hβ hs).deriv

/-- Modal ODE `g'' = -β² g` away from the source plane `s = 0`. -/
theorem hasDerivAt_deriv_modalKernel_pos {k H : ℝ} {m : ℕ} (hβ : beta k H m ≠ 0) {s : ℝ}
    (hs : 0 < s) :
    HasDerivAt (deriv (modalKernel k H m)) (-(beta k H m ^ 2) * modalKernel k H m s) s := by
  have he : deriv (modalKernel k H m) =ᶠ[nhds s]
      fun t => -Complex.exp (Complex.I * beta k H m * t) / 2 := by
    filter_upwards [lt_mem_nhds hs] with t ht
    exact deriv_modalKernel_pos hβ ht
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  have h1 : HasDerivAt (fun t : ℝ => Complex.I * beta k H m * (t : ℂ))
      (Complex.I * beta k H m) s := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (Complex.I * beta k H m))
  have h2 := (h1.cexp.neg).div_const 2
  convert h2 using 1
  simp only [modalKernel, abs_of_pos hs]
  field_simp

/-- Unit jump of `g'` across the source plane: `g'(0⁺) - g'(0⁻) = -1`. -/
theorem tendsto_modalKernel_jump {k H : ℝ} {m : ℕ} (hβ : beta k H m ≠ 0) :
    Filter.Tendsto (fun s => deriv (modalKernel k H m) s - deriv (modalKernel k H m) (-s))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by
  have he : (fun s => deriv (modalKernel k H m) s - deriv (modalKernel k H m) (-s))
      =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun s : ℝ => -Complex.exp (Complex.I * beta k H m * s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [deriv_modalKernel_pos hβ hs, (hasDerivAt_modalKernel_neg hβ (neg_neg_of_pos hs)).deriv]
    push_cast
    simp only [neg_neg]
    ring
  refine Filter.Tendsto.congr' he.symm ?_
  have hc : Continuous fun s : ℝ => -Complex.exp (Complex.I * beta k H m * s) := by fun_prop
  have := hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  simpa using this.tendsto


theorem hasDerivAt_sinMode (H : ℝ) (m : ℕ) (z : ℝ) :
    HasDerivAt (sinMode H m) (modeFreq H m * cosMode H m z) z := by
  have h := ((hasDerivAt_id z).const_mul (modeFreq H m)).sin
  simp only [id, mul_one] at h
  unfold sinMode cosMode
  convert h using 1
  ring

theorem hasDerivAt_cosMode (H : ℝ) (m : ℕ) (z : ℝ) :
    HasDerivAt (cosMode H m) (-(modeFreq H m * sinMode H m z)) z := by
  have := ((hasDerivAt_id z).const_mul (modeFreq H m)).cos
  simp only [id, mul_one] at this
  unfold cosMode sinMode
  convert this using 1
  ring

/-- Transverse mode ODE `φ_m'' = -(mπ/H)² φ_m`. -/
theorem hasDerivAt_deriv_sinMode (H : ℝ) (m : ℕ) (z : ℝ) :
    HasDerivAt (deriv (sinMode H m)) (-(modeFreq H m ^ 2 * sinMode H m z)) z := by
  have he : deriv (sinMode H m) = fun z => modeFreq H m * cosMode H m z :=
    funext fun z => (hasDerivAt_sinMode H m z).deriv
  rw [he]
  convert (hasDerivAt_cosMode H m z).const_mul (modeFreq H m) using 1; ring

/-- Dirichlet boundary conditions of the sine modes. -/
theorem sinMode_boundary {H : ℝ} (hH : 0 < H) (m : ℕ) : sinMode H m 0 = 0 ∧ sinMode H m H = 0 := by
  refine ⟨by simp [sinMode], ?_⟩
  unfold sinMode; rw [modeFreq_mul_self hH]; exact Real.sin_nat_mul_pi m

/-- Neumann boundary conditions of the cosine modes. -/
theorem deriv_cosMode_boundary {H : ℝ} (hH : 0 < H) (m : ℕ) :
    deriv (cosMode H m) 0 = 0 ∧ deriv (cosMode H m) H = 0 := by
  rw [(hasDerivAt_cosMode H m 0).deriv, (hasDerivAt_cosMode H m H).deriv]
  exact ⟨by simp [sinMode], by rw [(sinMode_boundary hH m).2, mul_zero, neg_zero]⟩

/-- Each modal term `φ_m(z) g_m(s)` solves `(∂_s² + ∂_z² + k²) = 0` off the source plane. -/
theorem modalTerm_helmholtz {k H : ℝ} (hk : 0 ≤ k) (hH : 0 < H) (m : ℕ) (s z : ℝ) :
    (-(beta k H m ^ 2) * modalKernel k H m s) * (sinMode H m z : ℂ) +
      modalKernel k H m s * ((-(modeFreq H m ^ 2 * sinMode H m z) : ℝ) : ℂ) +
      (k : ℂ) ^ 2 * (modalKernel k H m s * (sinMode H m z : ℂ)) = 0 := by
  rw [beta_sq hk hH]; push_cast; ring

/-- The `m`-th term of the modal Green series of the Dirichlet guide. -/
def modalGreenTerm (k H : ℝ) (s z z' : ℝ) (m : ℕ) : ℂ :=
  ((2 / H * sinMode H m z * sinMode H m z' : ℝ) : ℂ) * modalKernel k H m s

/-- The modal Green function `∑ (2/H) φ_m(z) φ_m(z') g_m(s)`. -/
def modalGreen (k H : ℝ) (s z z' : ℝ) : ℂ := ∑' m, modalGreenTerm k H s z z' m

theorem norm_modalGreenTerm_le {k H : ℝ} (hH : 0 < H) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ m, c ≤ ‖beta k H m‖) (s z z' : ℝ) (m : ℕ) :
    ‖modalGreenTerm k H s z z' m‖ ≤
      1 / (H * c) * ‖Complex.exp (Complex.I * beta k H m * |s|)‖ := by
  have hβ : 0 < ‖beta k H m‖ := hc.trans_le (hgap m)
  unfold modalGreenTerm modalKernel
  rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_two,
    Real.norm_eq_abs]
  have h1 : |2 / H * sinMode H m z * sinMode H m z'| ≤ 2 / H := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / H)]
    have := Real.abs_sin_le_one (modeFreq H m * z)
    have := Real.abs_sin_le_one (modeFreq H m * z')
    unfold sinMode
    calc 2 / H * |Real.sin (modeFreq H m * z)| * |Real.sin (modeFreq H m * z')|
        ≤ 2 / H * 1 * 1 := by gcongr
      _ = 2 / H := by ring
  set E := ‖Complex.exp (Complex.I * beta k H m * |s|)‖
  have hE : 0 ≤ E := norm_nonneg _
  calc |2 / H * sinMode H m z * sinMode H m z'| * (1 * E / (2 * ‖beta k H m‖))
      ≤ 2 / H * (1 * E / (2 * c)) := by
        gcongr
        exact hgap m
    _ = 1 / (H * c) * E := by field_simp

/-- **Modal Green series converges absolutely off the source plane** (`s ≠ 0`), given a
non-cutoff gap `c ≤ |β_m|`. -/
theorem summable_modalGreenTerm {k H : ℝ} (hk : 0 ≤ k) (hH : 0 < H) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ m, c ≤ ‖beta k H m‖) {s : ℝ} (hs : s ≠ 0) (z z' : ℝ) :
    Summable fun m => ‖modalGreenTerm k H s z z' m‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_modalGreenTerm_le hH hc hgap s z z')
    ((summable_norm_exp_beta hk hH (abs_pos.mpr hs)).mul_left _)


/-! ### Section 5: 3D slab waveguide `ℝ² × (0,H)`: horizontal transform and modal Born data -/
abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Horizontal Fourier transform `η̂(q, z) = ∫ e^{-i⟨q,ρ⟩} η(ρ, z) dρ`. -/
def hTrans (η : R2 → ℝ → ℂ) (q : R2) (z : ℝ) : ℂ :=
  ∫ ρ, Complex.exp (-(Complex.I * (inner ℝ q ρ : ℂ))) * η ρ z

/-- First-Born modal amplitude, incident guided mode `(ξ, m)`, outgoing `(ξ', n)`, Neumann walls
(`φ_m = cos(mπz/H)`), integrated horizontally first: `k² ∫₀ᴴ η̂(ξ' - ξ, z) φ_m φ_n dz`. -/
def bornNeumann (k H : ℝ) (η : R2 → ℝ → ℂ) (ξ ξ' : R2) (m n : ℕ) : ℂ :=
  (k : ℂ) ^ 2 * neumannData H (hTrans η (ξ' - ξ)) m n

/-- Same with Dirichlet walls (`φ_m = sin(mπz/H)`). -/
def bornDirichlet (k H : ℝ) (η : R2 → ℝ → ℂ) (ξ ξ' : R2) (m n : ℕ) : ℂ :=
  (k : ℂ) ^ 2 * dirichletData H (hTrans η (ξ' - ξ)) m n

/-- **Neumann modal Born inversion in the slab:** modes `0..M` at the horizontal transfer
`q = ξ' - ξ` recover the cosine coefficients `p ≤ 2M` of `η̂(q, ·)` in closed form. -/
theorem neumann_modal_born_inversion {k H : ℝ} (hk : k ≠ 0) {η : R2 → ℝ → ℂ} {ξ ξ' : R2}
    (hη : IntervalIntegrable (hTrans η (ξ' - ξ)) MeasureTheory.volume 0 H) {M p : ℕ}
    (hp : p ≤ 2 * M) :
    neumannInvert M (fun m n => bornNeumann k H η ξ ξ' m n / (k : ℂ) ^ 2) p =
      cosCoeff H (hTrans η (ξ' - ξ)) p := by
  have hk2 : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hk)
  have : (fun m n => bornNeumann k H η ξ ξ' m n / (k : ℂ) ^ 2) =
      neumannData H (hTrans η (ξ' - ξ)) := by
    ext m n; unfold bornNeumann; field_simp
    have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    field_simp
  rw [this, neumannInvert_eq_cosCoeff hη hp]

/-- **Noisy Neumann modal inversion:** data within `δ` give coefficients within `3δ / k²`. -/
theorem neumann_modal_born_stability {k H : ℝ} (hk : k ≠ 0) {η : R2 → ℝ → ℂ} {ξ ξ' : R2}
    (hη : IntervalIntegrable (hTrans η (ξ' - ξ)) MeasureTheory.volume 0 H) {M p : ℕ}
    (hp : p ≤ 2 * M) {B : ℕ → ℕ → ℂ} {δ : ℝ}
    (hB : ∀ m ≤ M, ∀ n ≤ M, ‖B m n - bornNeumann k H η ξ ξ' m n‖ ≤ δ) :
    ‖neumannInvert M (fun m n => B m n / (k : ℂ) ^ 2) p - cosCoeff H (hTrans η (ξ' - ξ)) p‖ ≤
      3 * δ / k ^ 2 := by
  have hk2 : (0 : ℝ) < k ^ 2 := by positivity
  rw [← neumann_modal_born_inversion hk hη hp]
  have h := norm_neumannInvert_sub_le (M := M)
    (B := fun m n => B m n / (k : ℂ) ^ 2)
    (B' := fun m n => bornNeumann k H η ξ ξ' m n / (k : ℂ) ^ 2)
    (δ := δ / k ^ 2) (fun m hm n hn => by
      rw [← sub_div, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact div_le_div_of_nonneg_right (hB m hm n hn) hk2.le) hp
  calc _ ≤ 3 * (δ / k ^ 2) := h
    _ = 3 * δ / k ^ 2 := by ring

/-- A horizontally modulated wall comb `η₀(ρ, z) = a(ρ) · comb_M(z)`. -/
def wallCombContrast (H : ℝ) (M : ℕ) (a : R2 → ℂ) (ρ : R2) (z : ℝ) : ℂ := a ρ * wallComb H M z

theorem hTrans_wallCombContrast (H : ℝ) (M : ℕ) (a : R2 → ℂ) (q : R2) (z : ℝ) :
    hTrans (wallCombContrast H M a) q z =
      (∫ ρ, Complex.exp (-(Complex.I * (inner ℝ q ρ : ℂ))) * a ρ) * wallComb H M z := by
  unfold hTrans wallCombContrast
  simp_rw [← mul_assoc]
  exact MeasureTheory.integral_mul_const _ _

/-- **Dirichlet invisibility:** `a(ρ)·comb_M(z)` has zero Dirichlet Born data on modes `≤ M` at
every pair of horizontal wavevectors. -/
theorem bornDirichlet_wallCombContrast_eq_zero {k H : ℝ} (hH : 0 < H) (M : ℕ) (a : R2 → ℂ)
    (ξ ξ' : R2) {m n : ℕ} (hm : m ≤ M) (hn : n ≤ M) :
    bornDirichlet k H (wallCombContrast H M a) ξ ξ' m n = 0 := by
  unfold bornDirichlet
  set A := ∫ ρ, Complex.exp (-(Complex.I * (inner ℝ (ξ' - ξ) ρ : ℂ))) * a ρ
  have h1 : hTrans (wallCombContrast H M a) (ξ' - ξ) = fun z => A * (wallComb H M z : ℂ) := by
    ext z; rw [hTrans_wallCombContrast]
  have h2 : dirichletData H (fun z => A * (wallComb H M z : ℂ)) m n =
      A * dirichletData H (fun z => (wallComb H M z : ℂ)) m n := by
    unfold dirichletData; rw [← intervalIntegral.integral_const_mul]; congr 1; ext z; ring
  rw [h1, h2, dirichletData_wallComb hH hm hn, mul_zero, mul_zero]

/-- ... while Neumann walls see it: the `(0,0)` Neumann datum is `k² â(ξ' - ξ)`. -/
theorem bornNeumann_wallCombContrast_zero {k H : ℝ} (hH : 0 < H) (M : ℕ) (a : R2 → ℂ)
    (ξ ξ' : R2) :
    bornNeumann k H (wallCombContrast H M a) ξ ξ' 0 0 =
      (k : ℂ) ^ 2 * ∫ ρ, Complex.exp (-(Complex.I * (inner ℝ (ξ' - ξ) ρ : ℂ))) * a ρ := by
  unfold bornNeumann
  set A := ∫ ρ, Complex.exp (-(Complex.I * (inner ℝ (ξ' - ξ) ρ : ℂ))) * a ρ
  have h1 : hTrans (wallCombContrast H M a) (ξ' - ξ) = fun z => A * (wallComb H M z : ℂ) := by
    ext z; rw [hTrans_wallCombContrast]
  have h2 : neumannData H (fun z => A * (wallComb H M z : ℂ)) 0 0 =
      A * neumannData H (fun z => (wallComb H M z : ℂ)) 0 0 := by
    unfold neumannData; rw [← intervalIntegral.integral_const_mul]; congr 1; ext z; ring
  rw [h1, h2, neumannData_wallComb_zero hH, mul_one]

/-! ### Section 6: guided modes in `ℝ³` -/

/-- Vertical unit vector `e₃` (coordinate index `2`). -/
def eVert : R3 := EuclideanSpace.single 2 1

theorem inner_eVert (x : R3) : ⟪x, eVert⟫ = x 2 := by
  simp [eVert, EuclideanSpace.inner_single_right]

/-- Guided mode `e^{i⟨x,a⟩} sin(mπ x₃/H)` with horizontal wavevector `a`. -/
def guidedMode (H : ℝ) (m : ℕ) (a : R3) (x : R3) : ℂ :=
  Complex.exp (Complex.I * (⟪x, a⟫ : ℂ)) * (sinMode H m (x 2) : ℂ)

/-- Upward / downward plane-wave directions of a guided mode. -/
def dirUp (k H : ℝ) (m : ℕ) (a : R3) : R3 := k⁻¹ • (a + modeFreq H m • eVert)
def dirDown (k H : ℝ) (m : ℕ) (a : R3) : R3 := k⁻¹ • (a - modeFreq H m • eVert)

theorem guidedMode_eq_planeWaves {k : ℝ} (hk : k ≠ 0) (H : ℝ) (m : ℕ) (a : R3) :
    guidedMode H m a = (2 * Complex.I)⁻¹ •
      (planeWaveFun k (dirUp k H m a) - planeWaveFun k (dirDown k H m a)) := by
  ext x
  have hup : (k : ℂ) * (⟪x, dirUp k H m a⟫ : ℂ) = ⟪x, a⟫ + modeFreq H m * x 2 := by
    rw [dirUp, real_inner_smul_right, inner_add_right, real_inner_smul_right, inner_eVert]
    have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    push_cast; field_simp
  have hdn : (k : ℂ) * (⟪x, dirDown k H m a⟫ : ℂ) = ⟪x, a⟫ - modeFreq H m * x 2 := by
    rw [dirDown, real_inner_smul_right, inner_sub_right, real_inner_smul_right, inner_eVert]
    have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    push_cast; field_simp
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, planeWaveFun, guidedMode, sinMode]
  rw [mul_assoc Complex.I, hup, mul_assoc Complex.I, hdn, Complex.ofReal_sin, Complex.sin]
  set A : ℂ := (⟪x, a⟫ : ℂ)
  set t : ℂ := (modeFreq H m : ℂ) * (x 2 : ℂ)
  have h1 : Complex.I * (A + t) = Complex.I * A + Complex.I * t := by ring
  have h2 : Complex.I * (A - t) = Complex.I * A + -(Complex.I * t) := by ring
  have h3 : -t * Complex.I = -(Complex.I * t) := by ring
  have h4 : t * Complex.I = Complex.I * t := by ring
  push_cast
  rw [h1, h2, h3, h4, Complex.exp_add, Complex.exp_add, Complex.exp_neg]
  have hF : Complex.exp (Complex.I * t) ≠ 0 := Complex.exp_ne_zero _
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem norm_eVert : ‖eVert‖ = 1 := by simp [eVert]

theorem norm_add_smul_eVert_sq {a : R3} (ha : ⟪a, eVert⟫ = 0) (c : ℝ) :
    ‖a + c • eVert‖ ^ 2 = ‖a‖ ^ 2 + c ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, ha, norm_smul, norm_eVert, Real.norm_eq_abs]
  ring_nf; rw [sq_abs]

theorem norm_dir_of_sq {k : ℝ} (hk : 0 < k) {v : R3} (hv : ‖v‖ ^ 2 = k ^ 2) : ‖k⁻¹ • v‖ = 1 := by
  have : ‖v‖ = k := by
    have := congrArg Real.sqrt hv
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hk.le] at this
  rw [norm_smul, this, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk), inv_mul_cancel₀ hk.ne']

theorem norm_dirUp {k H : ℝ} (hk : 0 < k) {m : ℕ} {a : R3} (ha : ⟪a, eVert⟫ = 0)
    (hdisp : ‖a‖ ^ 2 + modeFreq H m ^ 2 = k ^ 2) : ‖dirUp k H m a‖ = 1 :=
  norm_dir_of_sq hk (by rw [norm_add_smul_eVert_sq ha]; exact hdisp)

theorem norm_dirDown {k H : ℝ} (hk : 0 < k) {m : ℕ} {a : R3} (ha : ⟪a, eVert⟫ = 0)
    (hdisp : ‖a‖ ^ 2 + modeFreq H m ^ 2 = k ^ 2) : ‖dirDown k H m a‖ = 1 :=
  norm_dir_of_sq hk (by
    rw [sub_eq_add_neg, ← neg_smul, norm_add_smul_eVert_sq ha, neg_sq]; exact hdisp)

theorem contDiff_planeWaveFun (k : ℝ) (θ : R3) : ContDiff ℝ 2 (planeWaveFun k θ) := by
  have h1 : ContDiff ℝ 2 (fun x : R3 => ((⟪x, θ⟫ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const)
  exact Complex.contDiff_exp.comp (contDiff_const.mul h1)

/-- **Guided modes solve the 3D Helmholtz equation** under the dispersion relation
`|a|² + (mπ/H)² = k²` (horizontal `a ⊥ e₃`). -/
theorem helmholtz_guidedMode {k H : ℝ} (hk : 0 < k) {m : ℕ} {a : R3} (ha : ⟪a, eVert⟫ = 0)
    (hdisp : ‖a‖ ^ 2 + modeFreq H m ^ 2 = k ^ 2) (x : R3) :
    Δ (guidedMode H m a) x + (k : ℂ) ^ 2 * guidedMode H m a x = 0 := by
  have hsub : ContDiffAt ℝ 2
      (planeWaveFun k (dirUp k H m a) - planeWaveFun k (dirDown k H m a)) x :=
    ((contDiff_planeWaveFun k _).sub (contDiff_planeWaveFun k _)).contDiffAt
  rw [guidedMode_eq_planeWaves hk.ne', InnerProductSpace.laplacian_smul _ hsub,
    ContDiffAt.laplacian_sub (contDiff_planeWaveFun k _).contDiffAt
      (contDiff_planeWaveFun k _).contDiffAt]
  have hu := helmholtz_planeWaveFun k (norm_dirUp hk ha hdisp) x
  have hd := helmholtz_planeWaveFun k (norm_dirDown hk ha hdisp) x
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  linear_combination (2 * Complex.I)⁻¹ * hu - (2 * Complex.I)⁻¹ * hd

/-- Guided modes vanish on both walls `x₃ = 0` and `x₃ = H`. -/
theorem guidedMode_walls {H : ℝ} (hH : 0 < H) (m : ℕ) (a x : R3) (hx : x 2 = 0 ∨ x 2 = H) :
    guidedMode H m a x = 0 := by
  unfold guidedMode sinMode
  rcases hx with hx | hx <;> rw [hx]
  · simp
  · have : modeFreq H m * H = m * π := by unfold modeFreq; field_simp
    rw [this, Real.sin_nat_mul_pi]; simp


end MathlibExt.Analysis.Scattering.WaveguideModeTomography3D
