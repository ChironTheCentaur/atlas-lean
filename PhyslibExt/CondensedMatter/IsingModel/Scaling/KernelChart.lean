/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.KernelDerivative
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.OffCentreCharts

/-!
# Eq. `(kbound)` on the Whole Off-Centre Chart (Qiu, `sec:two`, rung K2)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, Section `sec:two`: "For any fixed `l` the Fourier coefficients satisfy, with
`Y = |Im z|`, `‖K_{p,q}‖ ≤ C_l (1+|p|+|q|)^{-l} R^{-1} exp{-c(log R - Y)²}`. Indeed `|sin z| ≍ e^Y`,
the imaginary part of its logarithm stays bounded, and `h/u` is bounded."

`KernelDerivative.kbound_qiu` proves eq. `(kbound)` for Qiu's kernel on `0 < Re z < π/2`,
`1 ≤ |Im z| ≤ Y₀`. The lower bound `1 ≤ |Im z|` enters only through `|log|sin z| - |Im z|| ≤ log 4`
(`KernelGaussian.abs_log_norm_sin_sub_le`). On Qiu's chart `b ≤ Re z` (eq. `(chart)`, `b = π/32`)
the same comparison `|sin z| ≍ e^{|Im z|}` holds for every `Im z`, with the constant
`log 4 + 1 - log sin b`, since `|sin z| ≥ sin(Re z) ≥ sin b` near the real axis. So eq. `(kbound)`
holds on the whole chart `b ≤ Re z ≤ a₀ < π/2`, `|Im z| ≤ Y₀`, real axis included, with one
constant. This also gives the summability of the kernel coefficients at real angles.

* `abs_log_norm_sin_sub_le_of_sin_re`: `|log|sin z| - |Im z|| ≤ log 4 + 1 - log sin(Re z)` whenever
  `sin(Re z) > 0`, for every `Im z`.
* `weightConstL`, `kernelWeight_le_of`, `kbound_of`: `KernelGaussian.kernelWeight_le` and
  `KernelGaussian.kbound` with the hypothesis `1 ≤ |Im z|` replaced by
  `|log|sin z| - |Im z|| ≤ L` (`weightConst σ m κ l = weightConstL σ m κ (log 4) l`).
* `kbound_qiu_chart` (headline): eq. `(kbound)` for Qiu's kernel on `b ≤ Re z ≤ a₀`,
  `|Im z| ≤ Y₀`, `0 < b`, `a₀ < π/2`, whenever `32 h ≤ sin b · cos a₀ · e^{-2Y₀} R`, with a constant
  uniform in `z`, `R`, `h`, `Y₀`, `v`.
* `kbound_qiu_offRect`: the same in the shape of the kernel hypothesis `hKb` of
  `OffCentreCharts.eq_two_of_cost_offCentre`, `c = 1/(8σ²)`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.KernelChart

open Complex Set
open StatMech.Ising.Scaling.KernelGaussian StatMech.Ising.Scaling.TorusFourierDecay
open StatMech.Ising.Scaling.KernelDerivative StatMech.Ising.Scaling.OffCentreCharts
open scoped Real

/-! ### `|sin z| ≍ e^{|Im z|}` on the chart -/

theorem sin_re_le_norm_sin {z : ℂ} (hx : 0 ≤ Real.sin z.re) : Real.sin z.re ≤ ‖Complex.sin z‖ := by
  have h := norm_sin_sq z
  have : Real.sin z.re ^ 2 ≤ ‖Complex.sin z‖ ^ 2 := by
    rw [h]; nlinarith [sq_nonneg (Real.sinh z.im)]
  exact (pow_le_pow_iff_left₀ hx (norm_nonneg _) two_ne_zero).1 this

theorem sin_ne_zero_of_sin_re_pos {z : ℂ} (hx : 0 < Real.sin z.re) : Complex.sin z ≠ 0 := by
  intro h
  have := sin_re_le_norm_sin hx.le
  rw [h, norm_zero] at this
  linarith

/-- **`|sin z| ≍ e^{|Im z|}` for every `Im z`** once `sin(Re z) > 0`:
`|log|sin z| - |Im z|| ≤ log 4 + 1 - log sin(Re z)`. -/
theorem abs_log_norm_sin_sub_le_of_sin_re {z : ℂ} (hx : 0 < Real.sin z.re) :
    abs (Real.log ‖Complex.sin z‖ - |z.im|) ≤ Real.log 4 + 1 - Real.log (Real.sin z.re) := by
  have hs1 : Real.log (Real.sin z.re) ≤ 0 := Real.log_nonpos hx.le (Real.sin_le_one _)
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hpos : 0 < ‖Complex.sin z‖ := hx.trans_le (sin_re_le_norm_sin hx.le)
  have hu : Real.log ‖Complex.sin z‖ ≤ |z.im| := by
    have := Real.log_le_log hpos (norm_sin_le_exp_abs_im z)
    rwa [Real.log_exp] at this
  rw [abs_le]
  refine ⟨?_, by linarith⟩
  by_cases hY : 1 ≤ |z.im|
  · have := (abs_le.1 (abs_log_norm_sin_sub_le hY)).1
    linarith
  · push Not at hY
    have := Real.log_le_log hx (sin_re_le_norm_sin hx.le)
    linarith

/-! ### The Gaussian factor with a general comparison constant -/

/-- The constant of `kernelWeight_le_of` (`weightConst` with `log 4` replaced by `L`). -/
noncomputable def weightConstL (σ m κ L : ℝ) (l : ℕ) : ℝ :=
  κ * (1 + π ^ 2) ^ l * Real.exp (π ^ 2 / (2 * σ ^ 2)) *
    (2 ^ l * (1 + l.factorial * (2 / (1 / (2 * σ ^ 2))) ^ l)) *
    Real.exp ((Real.log κ + L + |m|) ^ 2 / (4 * σ ^ 2))

theorem weightConst_eq (σ m κ : ℝ) (l : ℕ) :
    weightConst σ m κ l = weightConstL σ m κ (Real.log 4) l := rfl

theorem weightConstL_nonneg (σ m : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (L : ℝ) (l : ℕ) :
    0 ≤ weightConstL σ m κ L l := by
  unfold weightConstL; positivity

/-- **The Gaussian factor of `(kbound)`** for `u ∈ [R/κ, κR]` and `|log|sin z| - |Im z|| ≤ L`:
`(1+‖w-m‖²)^l ‖g(w)‖/u ≤ C R⁻¹ exp(-(log R - |Im z|)²/(8σ²))`. -/
theorem kernelWeight_le_of {σ m κ R u L : ℝ} {z : ℂ} (l : ℕ) (hσ : σ ≠ 0) (hκ : 1 ≤ κ)
    (hR : 0 < R) (hu : u ∈ Icc (R / κ) (κ * R))
    (hL : abs (Real.log ‖Complex.sin z‖ - |z.im|) ≤ L) :
    kernelWeight σ m l u z ≤
      weightConstL σ m κ L l * R⁻¹ * Real.exp (-(Real.log R - |z.im|) ^ 2 / (8 * σ ^ 2)) := by
  have hκ0 : 0 < κ := by linarith
  have hu0 : 0 < u := (div_pos hR hκ0).trans_le hu.1
  set w := logArg u z with hw
  have hre : w.re = Real.log u - Real.log ‖Complex.sin z‖ := by
    simp [hw, logArg, Complex.log_re]
  have him : |w.im| ≤ π := by
    have : w.im = -(Complex.sin z).arg := by simp [hw, logArg, Complex.log_im]
    rw [this, abs_neg, abs_le]
    exact ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  have him2 : w.im ^ 2 ≤ π ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
  -- `|log u - log R| ≤ log κ`
  have hlogu : |Real.log u - Real.log R| ≤ Real.log κ := by
    rw [abs_le]; constructor
    · have := Real.log_le_log (div_pos hR hκ0) hu.1
      rw [Real.log_div hR.ne' hκ0.ne'] at this; linarith
    · have := Real.log_le_log hu0 hu.2
      rw [Real.log_mul hκ0.ne' hR.ne'] at this; linarith
  have hlogs := hL
  set a := Real.log R - |z.im| with ha
  set e := w.re - m - a with he
  have hE : |e| ≤ Real.log κ + L + |m| := by
    have : e = (Real.log u - Real.log R) - (Real.log ‖Complex.sin z‖ - |z.im|) - m := by
      rw [he, hre, ha]; ring
    rw [this]
    calc abs ((Real.log u - Real.log R) - (Real.log ‖Complex.sin z‖ - |z.im|) - m)
        ≤ |Real.log u - Real.log R| + abs (Real.log ‖Complex.sin z‖ - |z.im|) + |m| := by
          refine (abs_sub _ _).trans ?_
          gcongr
          exact abs_sub _ _
      _ ≤ _ := by gcongr
  set E := Real.log κ + L + |m| with hEdef
  have hσ2 : 0 < σ ^ 2 := by positivity
  set c := 1 / (2 * σ ^ 2) with hc
  have hc0 : 0 < c := by positivity
  -- polynomial factor: `‖w - m‖² ≤ (Re w - m)² + π²`
  have hnorm : ‖w - m‖ ^ 2 = (w.re - m) ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]; simp [sq]
  have hpoly : (1 + ‖w - m‖ ^ 2) ^ l ≤ (1 + π ^ 2) ^ l * (1 + (w.re - m) ^ 2) ^ l := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ l
    rw [hnorm]; nlinarith [sq_nonneg (w.re - m)]
  have hg := norm_gaussC_le σ m w
  have hg' : ‖gaussC σ m w‖ ≤ Real.exp (π ^ 2 / (2 * σ ^ 2)) * Real.exp (-c * (w.re - m) ^ 2) := by
    refine hg.trans ?_
    gcongr
    · exact le_of_eq (by rw [hc]; ring)
  have habs := one_add_sq_pow_mul_exp_le hc0 l (w.re - m)
  -- `exp(-(c/2) (a+e)²) ≤ exp(c E²/2) exp(-(c/4) a²)`
  have hgauss : Real.exp (-(c / 2) * (w.re - m) ^ 2) ≤
      Real.exp (E ^ 2 / (4 * σ ^ 2)) * Real.exp (-(Real.log R - |z.im|) ^ 2 / (8 * σ ^ 2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hr : w.re - m = a + e := by rw [he]; ring
    have h1 := sq_add_ge a e
    have h2 : e ^ 2 ≤ E ^ 2 := by
      rw [← sq_abs e]; exact pow_le_pow_left₀ (abs_nonneg _) hE 2
    rw [hr, hc, ← ha]
    have : 0 < 4 * σ ^ 2 := by positivity
    rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
    field_simp
    nlinarith [h1, h2]
  -- assemble
  unfold kernelWeight
  rw [← hw]
  have hP : 0 ≤ (1 + (w.re - m) ^ 2) ^ l := by positivity
  have hstep : (1 + ‖w - m‖ ^ 2) ^ l * ‖gaussC σ m w‖ ≤
      (1 + π ^ 2) ^ l * Real.exp (π ^ 2 / (2 * σ ^ 2)) *
        (2 ^ l * (1 + l.factorial * (2 / c) ^ l)) *
        (Real.exp (E ^ 2 / (4 * σ ^ 2)) *
          Real.exp (-(Real.log R - |z.im|) ^ 2 / (8 * σ ^ 2))) := by
    calc (1 + ‖w - m‖ ^ 2) ^ l * ‖gaussC σ m w‖
        ≤ ((1 + π ^ 2) ^ l * (1 + (w.re - m) ^ 2) ^ l) *
            (Real.exp (π ^ 2 / (2 * σ ^ 2)) * Real.exp (-c * (w.re - m) ^ 2)) :=
          mul_le_mul hpoly hg' (norm_nonneg _) (by positivity)
      _ = (1 + π ^ 2) ^ l * Real.exp (π ^ 2 / (2 * σ ^ 2)) *
            ((1 + (w.re - m) ^ 2) ^ l * Real.exp (-c * (w.re - m) ^ 2)) := by ring
      _ ≤ (1 + π ^ 2) ^ l * Real.exp (π ^ 2 / (2 * σ ^ 2)) *
            (2 ^ l * (1 + l.factorial * (2 / c) ^ l) * Real.exp (-(c / 2) * (w.re - m) ^ 2)) := by
          gcongr
      _ ≤ _ := by
          rw [← mul_assoc]
          gcongr
  have hinv : 1 / u ≤ κ * R⁻¹ := by
    rw [div_le_iff₀ hu0]
    have := hu.1
    rw [div_le_iff₀ hκ0] at this
    calc (1 : ℝ) = R⁻¹ * R := by field_simp
      _ ≤ R⁻¹ * (u * κ) := by gcongr
      _ = κ * R⁻¹ * u := by ring
  rw [div_eq_mul_one_div]
  calc (1 + ‖w - m‖ ^ 2) ^ l * ‖gaussC σ m w‖ * (1 / u)
      ≤ ((1 + π ^ 2) ^ l * Real.exp (π ^ 2 / (2 * σ ^ 2)) *
          (2 ^ l * (1 + l.factorial * (2 / c) ^ l)) *
          (Real.exp (E ^ 2 / (4 * σ ^ 2)) *
            Real.exp (-(Real.log R - |z.im|) ^ 2 / (8 * σ ^ 2)))) * (κ * R⁻¹) :=
        mul_le_mul hstep hinv (by positivity) (by positivity)
    _ = weightConstL σ m κ L l * R⁻¹ * Real.exp (-(Real.log R - |z.im|) ^ 2 / (8 * σ ^ 2)) := by
        rw [weightConstL, hc, hEdef]; ring

/-! ### Eq. `(kbound)` with a general comparison constant -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Eq. `(kbound)`** with the hypothesis `1 ≤ |Im z|` of `KernelGaussian.kbound` replaced by
`|log|sin z| - |Im z|| ≤ L`. -/
theorem kbound_of {F : (Fin 4 → ℝ) → E} {l : ℕ} {σ m κ R D L : ℝ} {z : ℂ}
    (hF : KernelDerivBound F l σ m κ R D z) (hσ : σ ≠ 0) (hκ : 1 ≤ κ) (hR : 0 < R)
    (hD : 0 ≤ D) (hL : abs (Real.log ‖Complex.sin z‖ - |z.im|) ≤ L) (n : Fin 4 → ℤ) :
    ‖torusCoeff F n‖ ≤
      max 1 (2 * ((4 : ℕ) + 1) / π) ^ l * (D * weightConstL σ m κ L l) /
          (1 + ∑ i, |(n i : ℝ)|) ^ l *
        (R⁻¹ * Real.exp (-(Real.log R - |z.im|) ^ 2 / (8 * σ ^ 2))) := by
  set B := D * (weightConstL σ m κ L l * R⁻¹ *
    Real.exp (-(Real.log R - |z.im|) ^ 2 / (8 * σ ^ 2))) with hB
  have hdom : ∀ x, ‖F x‖ ≤ B ∧ ‖iteratedFDeriv ℝ l F x‖ ≤ B := by
    intro x
    obtain ⟨u, hu, h0, h1⟩ := hF.dom x
    have hw := kernelWeight_le_of l hσ hκ hR hu hL (m := m)
    exact ⟨h0.trans (mul_le_mul_of_nonneg_left hw hD), h1.trans (mul_le_mul_of_nonneg_left hw hD)⟩
  have h := norm_torusCoeff_le_poly (k := 4) l hF.contDiff hF.support_subset
    (fun x => (hdom x).1) (fun x => (hdom x).2) n
  rw [max_self] at h
  refine h.trans (le_of_eq ?_)
  rw [hB]
  push_cast
  ring

/-! ### Qiu's kernel on the chart -/

section Qiu

open ReflectionSemigroup UniformSpace

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H] (G : RPSemigroup H)

/-- The constant of `kbound_qiu_chart`. -/
noncomputable def chartConst (l : ℕ) (Mχ Mη σ m b NU : ℝ) : ℝ :=
  max 1 (2 * ((4 : ℕ) + 1) / π) ^ l *
    (derivConst l (2 ^ l * (Mχ * Mη)) (1 + 1 / Real.sin b) ((2 * σ ^ 2)⁻¹) NU *
      weightConstL σ m 2 (Real.log 4 + 1 - Real.log (Real.sin b)) l)

/-- **Eq. `(kbound)` for Qiu's kernel on the whole chart** `b ≤ Re z ≤ a₀`, `|Im z| ≤ Y₀`
(`0 < b`, `a₀ < π/2`; Qiu: `b = π/32`, `a₀ = π/3`), the real axis included, whenever
`32 h ≤ sin b cos a₀ e^{-2Y₀} R`. The constant is uniform in `z`, `R`, `h`, `Y₀`, `v`. -/
theorem kbound_qiu_chart (U : Completion H →L[ℂ] Completion H) {l : ℕ} {χ : (Fin 4 → ℝ) → ℂ}
    {η : ℝ → ℂ} (hχ : ContDiff ℝ l χ) (hη : ContDiff ℝ l η) {Mχ Mη : ℝ}
    (hMχ : ∀ i ≤ l, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Mχ)
    (hMη : ∀ i ≤ l, ∀ t, ‖iteratedFDeriv ℝ i η t‖ ≤ Mη)
    (hχbox : tsupport χ ⊆ torusBox 4) (hηsupp : tsupport η ⊆ Icc (1 / 2) 2)
    {σ m : ℝ} (hσ : σ ≠ 0) {b a₀ : ℝ} (hb : 0 < b) (ha₀ : a₀ < Real.pi / 2) {z : ℂ}
    (hx0 : b ≤ z.re) (hx1 : z.re ≤ a₀) {Y0 : ℝ} (hYY : |z.im| ≤ Y0) {v h R : ℝ} (hR : 0 < R)
    (hh : 0 ≤ h) (hhR : 32 * h ≤ Real.sin b * Real.cos a₀ * Real.exp (-(2 * Y0)) * R)
    (n : Fin 4 → ℤ) :
    ‖torusCoeff (kernelFn (cutoff χ η v h R) ((2 * σ ^ 2)⁻¹) (Complex.log (Complex.sin z) + m) v
        (corrU h) (fun w => (G.Qc w).comp U)
        ((v : ℂ) * (Complex.cos z / Complex.sin z) - 4 * h)
        (corrS h (Complex.cos z / Complex.sin z))) n‖ ≤
      chartConst l Mχ Mη σ m b ‖U‖ / (1 + ∑ i, |(n i : ℝ)|) ^ l *
        (R⁻¹ * Real.exp (-(Real.log R - |z.im|) ^ 2 / (8 * σ ^ 2))) := by
  set cotz := Complex.cos z / Complex.sin z
  have hpi := Real.pi_pos
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb (by linarith)
  have hsbx : Real.sin b ≤ Real.sin z.re :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hx0
  have hs : 0 < Real.sin z.re := hsb.trans_le hsbx
  have hca : 0 < Real.cos a₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha₀⟩
  have hcax : Real.cos a₀ ≤ Real.cos z.re :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hx1
  set ρ := Real.sin b * Real.cos a₀ * Real.exp (-(2 * Y0))
  have hρ : 0 < ρ := by positivity
  have hs0 : Complex.sin z ≠ 0 := sin_ne_zero_of_sin_re_pos hs
  have hρc : ρ ≤ cotz.re := by
    refine le_trans ?_ (re_cot_ge (mul_pos hs (hca.trans_le hcax)).le hs0)
    exact mul_le_mul (mul_le_mul hsbx hcax hca.le hs.le)
      (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (mul_pos hs (hca.trans_le hcax)).le
  have hK : ‖cotz‖ ≤ 1 / Real.sin b :=
    (norm_cot_le hs).trans (one_div_le_one_div_of_le hsb hsbx)
  have hρ1 : ρ ≤ 1 := by
    have h1 : Real.sin b * Real.cos a₀ ≤ 1 := by
      nlinarith [Real.sin_le_one b, Real.cos_le_one a₀]
    have h2 : Real.exp (-(2 * Y0)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [abs_nonneg z.im])
    calc ρ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have h2R : 2 * h ≤ R := by nlinarith
  have hU0 : 0 ≤ ‖U‖ := norm_nonneg _
  have hM0 : 0 ≤ 2 ^ l * (Mχ * Mη) := mul_nonneg (by positivity)
    (mul_nonneg ((norm_nonneg _).trans (hMχ 0 (Nat.zero_le _) 0))
      ((norm_nonneg _).trans (hMη 0 (Nat.zero_le _) 0)))
  have hβ : 0 ≤ 1 + 1 / Real.sin b := add_nonneg zero_le_one (one_div_nonneg.2 hsb.le)
  have hsupp : ∀ x ∈ tsupport (cutoff χ η v h R),
      v + corrU h x ∈ Icc (R / 2) (2 * R) ∧ 0 < ((v : ℂ) * cotz - 4 * h + corrS h cotz x).re ∧
      ‖corrU h‖ ≤ (1 + 1 / Real.sin b) * (v + corrU h x) ∧
      ‖corrS h cotz‖ ≤ (1 + 1 / Real.sin b) * ((v : ℂ) * cotz - 4 * h + corrS h cotz x).re := by
    intro x hx
    have hx' := tsupport_cutoff_subset χ η v h R hx
    have hη' := hηsupp hx'.2
    have hu : v + corrU h x ∈ Icc (R / 2) (2 * R) := by
      constructor
      · have := hη'.1; rw [le_div_iff₀ hR] at this; linarith
      · have := hη'.2; rw [div_le_iff₀ hR] at this; linarith
    exact ⟨hu, corr_support hρ hρc hK hh hhR hR (hχbox hx'.1) hu⟩
  have hqc := qcU G U
  have hkd := kernelDerivBound_of (contDiff_cutoff hχ hη v h R)
    (fun i hi x => norm_iteratedFDeriv_cutoff_le hχ hη hMχ hMη hh hR h2R hi x)
    ((tsupport_cutoff_subset χ η v h R).trans (inter_subset_left.trans hχbox))
    (σ := σ) (m := m) (z := z) (by norm_num : (1 : ℝ) ≤ 2) hR hβ hqc.1 hqc.2 hsupp
  have hL : abs (Real.log ‖Complex.sin z‖ - |z.im|) ≤
      Real.log 4 + 1 - Real.log (Real.sin b) := by
    refine (abs_log_norm_sin_sub_le_of_sin_re hs).trans ?_
    linarith [Real.log_le_log hsb hsbx]
  refine (kbound_of hkd hσ (by norm_num) hR (derivConst_nonneg hM0 hβ hU0) hL n).trans_eq ?_
  unfold chartConst
  ring

/-- **Eq. `(kbound)` for Qiu's kernel in the shape of `hKb`**
(`OffCentreCharts.eq_two_of_cost_offCentre`): on `offRect b a₀ Y₀`, with `c = 1/(8σ²)` and the
constant `chartConst`. -/
theorem kbound_qiu_offRect (U : Completion H →L[ℂ] Completion H) {l : ℕ}
    {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} (hχ : ContDiff ℝ l χ) (hη : ContDiff ℝ l η) {Mχ Mη : ℝ}
    (hMχ : ∀ i ≤ l, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Mχ)
    (hMη : ∀ i ≤ l, ∀ t, ‖iteratedFDeriv ℝ i η t‖ ≤ Mη)
    (hχbox : tsupport χ ⊆ torusBox 4) (hηsupp : tsupport η ⊆ Icc (1 / 2) 2)
    {σ m : ℝ} (hσ : σ ≠ 0) {b a₀ : ℝ} (hb : 0 < b) (ha₀ : a₀ < Real.pi / 2) {Y0 : ℝ} {z : ℂ}
    (hz : z ∈ offRect b a₀ Y0) {v h R : ℝ} (hR : 0 < R) (hh : 0 ≤ h)
    (hhR : 32 * h ≤ Real.sin b * Real.cos a₀ * Real.exp (-(2 * Y0)) * R) (n : Fin 4 → ℤ) :
    ‖torusCoeff (kernelFn (cutoff χ η v h R) ((2 * σ ^ 2)⁻¹) (Complex.log (Complex.sin z) + m) v
        (corrU h) (fun w => (G.Qc w).comp U)
        ((v : ℂ) * (Complex.cos z / Complex.sin z) - 4 * h)
        (corrS h (Complex.cos z / Complex.sin z))) n‖ ≤
      chartConst l Mχ Mη σ m b ‖U‖ / (1 + ∑ i, |(n i : ℝ)|) ^ l *
        (R⁻¹ * Real.exp (-(1 / (8 * σ ^ 2)) * (Real.log R - |z.im|) ^ 2)) := by
  simp only [offRect, mem_reProdIm, mem_Ioo] at hz
  have hY : |z.im| ≤ Y0 := (abs_lt.2 hz.2).le
  refine (kbound_qiu_chart G U hχ hη hMχ hMη hχbox hηsupp hσ hb ha₀ hz.1.1.le hz.1.2.le hY hR hh
    hhR n).trans_eq ?_
  congr 3
  ring

end Qiu

end StatMech.Ising.Scaling.KernelChart
