/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Caro–Rogers Fourier multipliers `m(D)^s` on Schwartz functions on `ℝ³` (AH74, multiplier rung 1)

Continuous-Fourier-transform tool for Caro–Rogers, *Global uniqueness for the Calderón problem
with Lipschitz conductivities*, Forum Math. Pi **4** (2016) e2 (arXiv:1411.8001v2),
Sections 2 and 4.
The lattice `Y^{±1/2}` norms of `AH74` (`CaroRogersMultiplierAnd1DCarleman3D`) cannot carry the
non-periodic convex weight of Theorem 2; this file builds the same symbol as a Fourier multiplier on
Schwartz functions on `ℝ³`, on top of Mathlib's `SchwartzMap.fourierMultiplierCLM`.

Mathlib's Fourier transform is `𝓕 f (ξ) = ∫ e^{-2πi⟨x,ξ⟩} f(x) dx`, so `D = -i∇` has symbol
`k = 2π ξ` (`freq`), and `m(D)^s` is the multiplier with `m(2πξ)^s`.

## Main results

* `hasTemperateGrowth_rpow_of_pos_le`: if `g` has temperate growth and `0 < c ≤ g`, then `g ^ r`
  has temperate growth for every real `r` (generalizes Mathlib's Bessel-potential lemma).
* `crSymSq M τ k = M⁻¹ (‖k‖² - τ²)² + M⁻¹ τ² k₂² + M τ²` (the square of `crMult` of `AH74`),
  `crSym M τ s ξ = crSymSq M τ (2πξ)^{s/2}`, temperate growth for all real `s` (`M, τ > 0`).
* `crMD M τ s = m(D)^s : 𝓢(ℝ³, ℂ) →L[ℂ] 𝓢(ℝ³, ℂ)`, group law `crMD_crMD`, `crMD_zero_apply`,
  `fourier_crMD` (`𝓕 (m(D)^s u) = m(2π·)^s 𝓕 u`).
* `norm_fourierMultiplierCLM_toL2_le`: a multiplier bounded by `C` is `L²`-bounded by `C`.
* `crY M τ s u = ‖m(D)^s u‖_{L²}` (the norm `Y^s`), `crY_eq_fourier`, `crY_sq_eq_integral`
  (`‖u‖²_{Y^s} = ∫ m(2πξ)^{2s} |𝓕u|²`), `crY_le_of_crSym_le` (order comparison),
  `norm_toL2_le_crY_half` (`‖u‖_{L²} ≤ M^{-1/4} τ^{-1/2} ‖u‖_{Y^{1/2}}`),
  `crY_neg_half_le_norm_toL2` (`‖u‖_{Y^{-1/2}} ≤ M^{-1/4} τ^{-1/2} ‖u‖_{L²}`).
* `inner_crMD_left` (symmetry of `m(D)^s` on `L²`) and `norm_inner_le_crY`
  (`|⟨u, v⟩| ≤ ‖u‖_{Y^{-a}} ‖v‖_{Y^{a}}`).
* `crPTau τ u = -Δu + 2τ ∂₂u - τ² u` (`= e^{τx₂}(-Δ)(e^{-τx₂}u)`), `fourier_crPTau`,
  `crPTau_eq_fourierMultiplierCLM` (symbol `(‖k‖² - τ²) + 2iτk₂`), `normSq_pTau_le`, and
  `crY_crPTau_le`: `‖P_τ u‖_{Y^{-1/2}} ≤ 2 √M ‖u‖_{Y^{1/2}}` (the easy direction of Theorem 2).

## Scope (what is NOT proved here)

* Caro–Rogers **Theorem 2** (`‖u‖_{Y^{1/2}} ≤ C R ‖e^{φ}(-Δ)(e^{-φ}u)‖_{Y^{-1/2}}` for
  `φ = τ x₂ + M x₂²/2`, `supp u ⊆ {|x₂| ≤ R}`) is not proved. Only the linear weight `τ x₂` is a
  Fourier multiplier; the quadratic part needs the commutator `[x₂, m(D)^s]` and the
  pseudo-locality estimates of Lemmas 4.2–4.6 (later rungs).
* The identification `crSymSq M τ k = crMult M τ k ^ 2` with `AH74` is by the identical formula;
  this file imports Mathlib only and does not state it.
* Lemma 2.2 on `ℝ`, Lemma 2.3 and Proposition 2.4 are not attempted.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CaroRogersFourierMultiplier3D

open MeasureTheory Real SchwartzMap FourierTransform
open scoped SchwartzMap ContDiff

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: `g ^ r` has temperate growth when `g ≥ 1` has -/

section Rpow

/-- `x ↦ x ^ r` has polynomially bounded derivatives on `{y | 1/2 < y}` (the one-variable step of
Mathlib's `Function.hasTemperateGrowth_one_add_norm_sq_rpow`, split out to reuse it). -/
theorem rpow_iteratedFDerivWithin_bound (r : ℝ) (N : ℕ) :
    ∃ (k : ℕ) (C : ℝ), ∃ (_hC : 0 ≤ C), ∀ n ≤ N, ∀ x ∈ {y : ℝ | 1 / 2 < y},
      ‖iteratedFDerivWithin ℝ n (fun x : ℝ ↦ x ^ r) {y : ℝ | 1 / 2 < y} x‖ ≤
        C * (1 + ‖x‖) ^ k := by
  set t := {y : ℝ | 1 / 2 < y}
  have hunique : UniqueDiffOn ℝ t := (isOpen_lt' (1 / 2)).uniqueDiffOn
  obtain ⟨k, hk⟩ := exists_nat_ge (max r <| (N - r) * Real.log 2 / (Real.log (3 / 2)))
  have hk₁ : r ≤ k := le_sup_left.trans hk
  have hk₂ : Real.log 2 * (N - r) ≤ (Real.log (3 / 2)) * k := by
    have := le_sup_right.trans hk
    field_simp at this
    grind
  refine ⟨k, ∑ k ∈ Finset.range (N + 1), ‖Polynomial.eval r (descPochhammer ℝ k)‖, by positivity,
    ?_⟩
  intro n hn x hx
  have : ContDiffAt ℝ n (fun x ↦ x ^ r) x :=
    Real.contDiffAt_rpow_const <| Or.inl (lt_trans (by norm_num) hx).ne'
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedDerivWithin_eq_iteratedDeriv hunique this hx, iteratedDeriv_eq_iterate,
    Real.iter_deriv_rpow_const, norm_mul]
  gcongr 1
  · have : n ∈ Finset.range (N + 1) := by grind
    apply Finset.single_le_sum (fun _ _ ↦ by positivity) this
  have hx' : 1 / 2 < x := by simpa [t] using hx
  have hx'' : 0 < x := lt_of_lt_of_le (by norm_num) hx'.le
  simp only [Real.norm_eq_abs]
  apply (Real.abs_rpow_le_abs_rpow _ _).trans
  by_cases! h : 0 ≤ r - n
  · have : r - n ≤ k := by simpa using hk₁.trans (by simp)
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow (by positivity) (by simp) h).trans
      (Real.rpow_le_rpow_of_exponent_le (by simp) this)
  have h : 0 < n - r := by grind
  calc
    _ = x ^ (-(n - r)) := by
      rw [neg_sub]
      congr
      simpa using hx''.le
    _ ≤ (2 : ℝ) ^ (n - r) := by
      simp only [one_div, Set.mem_ofPred_eq, t] at hx
      rw [Real.rpow_neg_eq_inv_rpow]
      gcongr
      exact ((inv_lt_comm₀ hx'' (by norm_num)).mpr hx).le
    _ = Real.exp (Real.log 2 * (n - r)) := by
      rw [Real.rpow_def_of_pos]
      norm_num
    _ ≤ Real.exp (Real.log (3 / 2) * k) := by
      gcongr 1
      apply le_trans _ hk₂
      gcongr
    _ ≤ (3 / 2) ^ k := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos]
      norm_num
    _ ≤ _ := by
      gcongr
      grind

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `g` has temperate growth and `1 ≤ g`, then `g ^ r` has temperate growth for every real
`r`. -/
theorem hasTemperateGrowth_rpow_of_one_le {g : E → ℝ} (hg : g.HasTemperateGrowth)
    (h1 : ∀ x, 1 ≤ g x) (r : ℝ) : (fun x ↦ g x ^ r).HasTemperateGrowth := by
  set t := {y : ℝ | 1 / 2 < y}
  have ht : Set.range g ⊆ t := by
    rintro - ⟨y, rfl⟩
    simp only [Set.mem_ofPred_eq, t]
    linarith [h1 y]
  have hdiff : ContDiffOn ℝ ∞ (fun x ↦ x ^ r) t :=
    contDiffOn_fun_id.rpow_const_of_ne fun x hx ↦ (lt_trans (by norm_num) hx).ne'
  have hunique : UniqueDiffOn ℝ t := (isOpen_lt' (1 / 2)).uniqueDiffOn
  exact Function.HasTemperateGrowth.comp' ht hunique hdiff (rpow_iteratedFDerivWithin_bound r) hg

/-- If `g` has temperate growth and `0 < c ≤ g`, then `g ^ r` has temperate growth. -/
theorem hasTemperateGrowth_rpow_of_pos_le {g : E → ℝ} (hg : g.HasTemperateGrowth) {c : ℝ}
    (hc : 0 < c) (hcg : ∀ x, c ≤ g x) (r : ℝ) : (fun x ↦ g x ^ r).HasTemperateGrowth := by
  have hg' : (fun x ↦ c⁻¹ * g x).HasTemperateGrowth := by fun_prop
  have h1 : ∀ x, 1 ≤ c⁻¹ * g x := fun x ↦ by
    rw [le_inv_mul_iff₀ hc]; simpa using hcg x
  have key := hasTemperateGrowth_rpow_of_one_le hg' h1 r
  have heq : (fun x ↦ g x ^ r) = fun x ↦ c ^ r * (c⁻¹ * g x) ^ r := by
    funext x
    rw [← Real.mul_rpow hc.le (by have := h1 x; positivity), ← mul_assoc, mul_inv_cancel₀ hc.ne',
      one_mul]
  rw [heq]
  fun_prop

end Rpow

/-! ## Section 2: the Caro–Rogers symbol and its powers -/

section Symbol

/-- Coordinates of `ℝ³` have temperate growth. -/
@[fun_prop]
theorem hasTemperateGrowth_coord (i : Fin 3) : (fun k : R3 ↦ k i).HasTemperateGrowth := by
  simpa using (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).hasTemperateGrowth

/-- The square of the Caro–Rogers symbol at frequency `k` (`k` plays the role of `D = -i∇`):
`M⁻¹ (‖k‖² - τ²)² + M⁻¹ τ² k₂² + M τ²`. Same formula as `crMult M τ k ^ 2` of `AH74` (#982). -/
def crSymSq (M τ : ℝ) (k : R3) : ℝ :=
  M⁻¹ * (‖k‖ ^ 2 - τ ^ 2) ^ 2 + M⁻¹ * τ ^ 2 * (k 2) ^ 2 + M * τ ^ 2

theorem hasTemperateGrowth_crSymSq (M τ : ℝ) : (crSymSq M τ).HasTemperateGrowth := by
  unfold crSymSq; fun_prop

theorem crSymSq_ge {M : ℝ} (hM : 0 < M) (τ : ℝ) (k : R3) : M * τ ^ 2 ≤ crSymSq M τ k := by
  unfold crSymSq
  have : 0 ≤ M⁻¹ := inv_nonneg.mpr hM.le
  have : 0 ≤ M⁻¹ * (‖k‖ ^ 2 - τ ^ 2) ^ 2 + M⁻¹ * τ ^ 2 * (k 2) ^ 2 := by positivity
  linarith

theorem crSymSq_pos {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) (k : R3) : 0 < crSymSq M τ k :=
  lt_of_lt_of_le (by positivity) (crSymSq_ge hM τ k)

/-- The frequency `k = 2π ξ` of `D = -i∇` under Mathlib's `e^{-2πi⟨x,ξ⟩}` Fourier transform. -/
def freq (ξ : R3) : R3 := (2 * π) • ξ

theorem hasTemperateGrowth_freq : freq.HasTemperateGrowth := by
  unfold freq; fun_prop

/-- The real power `m(2πξ)^s = (crSymSq M τ (2πξ))^{s/2}` of the Caro–Rogers symbol. -/
def crSym (M τ s : ℝ) (ξ : R3) : ℝ := crSymSq M τ (freq ξ) ^ (s / 2)

theorem crSym_pos {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) (s : ℝ) (ξ : R3) : 0 < crSym M τ s ξ :=
  Real.rpow_pos_of_pos (crSymSq_pos hM hτ _) _

theorem hasTemperateGrowth_crSym {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) (s : ℝ) :
    (crSym M τ s).HasTemperateGrowth := by
  have h := (hasTemperateGrowth_crSymSq M τ).comp hasTemperateGrowth_freq
  exact hasTemperateGrowth_rpow_of_pos_le h (by positivity : 0 < M * τ ^ 2)
    (fun ξ ↦ crSymSq_ge hM τ (freq ξ)) (s / 2)

theorem crSym_add {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) (s t : ℝ) (ξ : R3) :
    crSym M τ (s + t) ξ = crSym M τ s ξ * crSym M τ t ξ := by
  unfold crSym
  rw [← Real.rpow_add (crSymSq_pos hM hτ _)]
  ring_nf

@[simp] theorem crSym_zero (M τ : ℝ) (ξ : R3) : crSym M τ 0 ξ = 1 := by simp [crSym]

/-- `m^s` at `s = 2` is the polynomial symbol itself. -/
theorem crSym_two (M τ : ℝ) (ξ : R3) : crSym M τ 2 ξ = crSymSq M τ (freq ξ) := by
  simp [crSym]

/-- The complex-valued symbol used as a Fourier multiplier. -/
def crSymC (M τ s : ℝ) (ξ : R3) : ℂ := (crSym M τ s ξ : ℂ)

theorem hasTemperateGrowth_crSymC {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) (s : ℝ) :
    (crSymC M τ s).HasTemperateGrowth := by
  have := hasTemperateGrowth_crSym hM hτ s
  unfold crSymC; fun_prop

end Symbol

/-! ## Section 3: the operators `m(D)^s` and the norms `Y^s` -/

section Operator

/-- Caro–Rogers multiplier `m(D)^s` on `𝓢(ℝ³, ℂ)`. -/
def crMD (M τ s : ℝ) : 𝓢(R3, ℂ) →L[ℂ] 𝓢(R3, ℂ) := fourierMultiplierCLM ℂ (crSymC M τ s)

variable {M τ s : ℝ}

theorem crMD_crMD (hM : 0 < M) (hτ : 0 < τ) (s t : ℝ) (u : 𝓢(R3, ℂ)) :
    crMD M τ s (crMD M τ t u) = crMD M τ (s + t) u := by
  unfold crMD
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply (hasTemperateGrowth_crSymC hM hτ s)
    (hasTemperateGrowth_crSymC hM hτ t)]
  congr 2
  funext ξ
  simp [crSymC, crSym_add hM hτ]

@[simp] theorem crMD_zero_apply (u : 𝓢(R3, ℂ)) : crMD M τ 0 u = u := by
  have : crSymC M τ 0 = fun _ ↦ (1 : ℂ) := by funext ξ; simp [crSymC]
  simp [crMD, this]

/-- On the Fourier side `m(D)^s` is multiplication by `m(2πξ)^s`. -/
theorem fourier_crMD (u : 𝓢(R3, ℂ)) :
    𝓕 (crMD M τ s u) = smulLeftCLM ℂ (crSymC M τ s) (𝓕 u) := by
  simp [crMD, fourierMultiplierCLM_apply]

end Operator

/-! ## Section 4: `L²` bounds for bounded multipliers, and the `Y^s` norms -/

section L2

/-- Fourier transform of a Fourier multiplier. -/
theorem fourier_fourierMultiplierCLM (g : R3 → ℂ) (u : 𝓢(R3, ℂ)) :
    𝓕 (fourierMultiplierCLM ℂ g u) = smulLeftCLM ℂ g (𝓕 u) := by
  simp [fourierMultiplierCLM_apply]

/-- **Bounded multipliers are `L²`-bounded**: if `‖g‖ ≤ C` pointwise, then
`‖g(D) u‖_{L²} ≤ C ‖u‖_{L²}` (Plancherel on Schwartz functions). -/
theorem norm_fourierMultiplierCLM_toL2_le {g : R3 → ℂ} (hg : g.HasTemperateGrowth) {C : ℝ}
    (hC : ∀ ξ, ‖g ξ‖ ≤ C) (u : 𝓢(R3, ℂ)) :
    ‖(fourierMultiplierCLM ℂ g u).toLp 2‖ ≤ C * ‖u.toLp 2‖ := by
  rw [← norm_fourier_toL2_eq, ← norm_fourier_toL2_eq u, fourier_fourierMultiplierCLM]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coeFn_toLp (smulLeftCLM ℂ g (𝓕 u)) 2, coeFn_toLp (𝓕 u) 2] with ξ h1 h2
  rw [h1, h2, smulLeftCLM_apply_apply hg, norm_smul]
  exact mul_le_mul_of_nonneg_right (hC ξ) (norm_nonneg _)

/-- The Caro–Rogers norm `‖u‖_{Y^s} = ‖m(D)^s u‖_{L²}`. -/
def crY (M τ s : ℝ) (u : 𝓢(R3, ℂ)) : ℝ := ‖(crMD M τ s u).toLp 2‖

variable {M τ : ℝ}

theorem crY_nonneg (s : ℝ) (u : 𝓢(R3, ℂ)) : 0 ≤ crY M τ s u := norm_nonneg _

@[simp] theorem crY_zero (u : 𝓢(R3, ℂ)) : crY M τ 0 u = ‖u.toLp 2‖ := by simp [crY]

/-- `‖f‖²_{L²} = ∫ |f|²` for Schwartz `f`. -/
theorem norm_toL2_sq (f : 𝓢(R3, ℂ)) : ‖f.toLp 2‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, inner_toL2_toL2_eq f f volume]
  have h : ∀ x, inner ℂ (f x) (f x) = ((‖f x‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [integral_congr_ae (Filter.Eventually.of_forall h)]
  have := integral_ofReal (𝕜 := ℂ) (μ := (volume : Measure R3)) (f := fun a ↦ ‖f a‖ ^ 2)
  convert congrArg RCLike.re this using 1

/-- Plancherel form of the `Y^s` norm: `‖u‖_{Y^s} = ‖m(2π·)^s 𝓕u‖_{L²}`. -/
theorem crY_eq_fourier (s : ℝ) (u : 𝓢(R3, ℂ)) :
    crY M τ s u = ‖(smulLeftCLM ℂ (crSymC M τ s) (𝓕 u)).toLp 2‖ := by
  rw [crY, ← norm_fourier_toL2_eq, fourier_crMD]

/-- Squared Plancherel form: `‖u‖²_{Y^s} = ∫ m(2πξ)^{2s} |𝓕u(ξ)|² dξ`. -/
theorem crY_sq_eq_integral (hM : 0 < M) (hτ : 0 < τ) (s : ℝ) (u : 𝓢(R3, ℂ)) :
    crY M τ s u ^ 2 = ∫ ξ, crSym M τ (2 * s) ξ * ‖𝓕 u ξ‖ ^ 2 := by
  rw [crY_eq_fourier, norm_toL2_sq]
  congr 1
  funext ξ
  rw [smulLeftCLM_apply_apply (hasTemperateGrowth_crSymC hM hτ s), norm_smul, crSymC,
    Complex.norm_real, Real.norm_of_nonneg (crSym_pos hM hτ _ ξ).le, two_mul, crSym_add hM hτ]
  ring

/-- **Monotonicity in the order**: if `m^{s-t} ≤ C` pointwise then `‖u‖_{Y^s} ≤ C ‖u‖_{Y^t}`. -/
theorem crY_le_of_crSym_le (hM : 0 < M) (hτ : 0 < τ) {s t C : ℝ}
    (hC : ∀ ξ, crSym M τ (s - t) ξ ≤ C) (u : 𝓢(R3, ℂ)) :
    crY M τ s u ≤ C * crY M τ t u := by
  have h := norm_fourierMultiplierCLM_toL2_le (hasTemperateGrowth_crSymC hM hτ (s - t))
    (C := C) (fun ξ ↦ by
      rw [crSymC, Complex.norm_real, Real.norm_of_nonneg (crSym_pos hM hτ _ ξ).le]
      exact hC ξ) (crMD M τ t u)
  have : fourierMultiplierCLM ℂ (crSymC M τ (s - t)) (crMD M τ t u) = crMD M τ s u := by
    rw [← crMD, crMD_crMD hM hτ]; ring_nf
  rwa [this] at h

/-- Pointwise lower bound `(√M τ) ≤ m`, in the form `m^{-r} ≤ (M τ²)^{-r/2}` for `0 ≤ r`. -/
theorem crSym_neg_le (hM : 0 < M) (hτ : 0 < τ) {r : ℝ} (hr : 0 ≤ r) (ξ : R3) :
    crSym M τ (-r) ξ ≤ (M * τ ^ 2) ^ (-r / 2) := by
  unfold crSym
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (crSymSq_ge hM τ _) (by linarith)

/-- `‖u‖_{L²} ≤ M^{-1/4} τ^{-1/2} ‖u‖_{Y^{1/2}}`. -/
theorem norm_toL2_le_crY_half (hM : 0 < M) (hτ : 0 < τ) (u : 𝓢(R3, ℂ)) :
    ‖u.toLp 2‖ ≤ M ^ (-(1 / 4) : ℝ) * τ ^ (-(1 / 2) : ℝ) * crY M τ (1 / 2) u := by
  have h := crY_le_of_crSym_le hM hτ (s := 0) (t := 1 / 2) (C := (M * τ ^ 2) ^ ((-(1 / 2) : ℝ) / 2))
    (fun ξ ↦ by
      have := crSym_neg_le hM hτ (r := 1 / 2) (by norm_num) ξ
      simpa using this) u
  rw [crY_zero] at h
  convert h using 2
  rw [Real.mul_rpow hM.le (by positivity), ← Real.rpow_natCast τ 2, ← Real.rpow_mul hτ.le]
  norm_num

/-- `‖u‖_{Y^{-1/2}} ≤ M^{-1/4} τ^{-1/2} ‖u‖_{L²}`. -/
theorem crY_neg_half_le_norm_toL2 (hM : 0 < M) (hτ : 0 < τ) (u : 𝓢(R3, ℂ)) :
    crY M τ (-(1 / 2)) u ≤ M ^ (-(1 / 4) : ℝ) * τ ^ (-(1 / 2) : ℝ) * ‖u.toLp 2‖ := by
  have h := crY_le_of_crSym_le hM hτ (s := -(1 / 2)) (t := 0)
    (C := (M * τ ^ 2) ^ ((-(1 / 2) : ℝ) / 2))
    (fun ξ ↦ by
      have := crSym_neg_le hM hτ (r := 1 / 2) (by norm_num) ξ
      simpa using this) u
  rw [crY_zero] at h
  convert h using 2
  rw [Real.mul_rpow hM.le (by positivity), ← Real.rpow_natCast τ 2, ← Real.rpow_mul hτ.le]
  norm_num

end L2

/-! ## Section 5: self-adjointness and the `Y^{-s}`–`Y^{s}` duality -/

section Duality

variable {M τ : ℝ}

/-- `m(D)^s` is symmetric on `L²`. -/
theorem inner_crMD_left (hM : 0 < M) (hτ : 0 < τ) (s : ℝ) (u v : 𝓢(R3, ℂ)) :
    inner ℂ ((crMD M τ s u).toLp 2) (v.toLp 2) = inner ℂ (u.toLp 2) ((crMD M τ s v).toLp 2) := by
  rw [← inner_fourier_toL2_eq, ← inner_fourier_toL2_eq u, fourier_crMD, fourier_crMD,
    inner_toL2_toL2_eq _ _ volume, inner_toL2_toL2_eq _ _ volume]
  congr 1
  funext ξ
  rw [smulLeftCLM_apply_apply (hasTemperateGrowth_crSymC hM hτ s),
    smulLeftCLM_apply_apply (hasTemperateGrowth_crSymC hM hτ s), inner_smul_left,
    inner_smul_right, crSymC, Complex.conj_ofReal]

/-- **Duality** `|⟨u, v⟩| ≤ ‖u‖_{Y^{-a}} ‖v‖_{Y^{a}}`, for every real `a`. -/
theorem norm_inner_le_crY (hM : 0 < M) (hτ : 0 < τ) (a : ℝ) (u v : 𝓢(R3, ℂ)) :
    ‖inner ℂ (u.toLp 2) (v.toLp 2)‖ ≤ crY M τ (-a) u * crY M τ a v := by
  have hv : v = crMD M τ (-a) (crMD M τ a v) := by
    rw [crMD_crMD hM hτ]; simp
  rw [hv, ← inner_crMD_left hM hτ, crMD_crMD hM hτ, neg_add_cancel, crMD_zero_apply]
  exact norm_inner_le_norm _ _

end Duality

/-! ## Section 6: the linearly conjugated Laplacian `P_τ = e^{τ x₂} (-Δ) e^{-τ x₂}` -/

section Conjugated

open LineDeriv Laplacian

/-- The unit vector `e₂` (the Carleman direction `x₂`). -/
def e2 : R3 := EuclideanSpace.single 2 1

/-- `P_τ u = -Δu + 2τ ∂₂u - τ² u`, i.e. `e^{τ x₂} (-Δ) (e^{-τ x₂} u)` expanded. -/
def crPTau (τ : ℝ) (u : 𝓢(R3, ℂ)) : 𝓢(R3, ℂ) :=
  -(Δ u) + ((2 * τ : ℝ) : ℂ) • ∂_{e2} u - ((τ ^ 2 : ℝ) : ℂ) • u

/-- Symbol of `P_τ`: `(‖k‖² - τ²) + 2 i τ k₂` at `k = 2π ξ`. -/
def pTau (τ : ℝ) (ξ : R3) : ℂ :=
  ((‖freq ξ‖ ^ 2 - τ ^ 2 : ℝ) : ℂ) + 2 * τ * Complex.I * ((freq ξ 2 : ℝ) : ℂ)

theorem hasTemperateGrowth_pTau (τ : ℝ) : (pTau τ).HasTemperateGrowth := by
  have h1 : (fun ξ : R3 ↦ ‖freq ξ‖ ^ 2 - τ ^ 2).HasTemperateGrowth := by
    have := (Function.hasTemperateGrowth_norm_sq R3).comp hasTemperateGrowth_freq
    exact this.sub (Function.HasTemperateGrowth.const _)
  have h2 : (fun ξ : R3 ↦ freq ξ 2).HasTemperateGrowth :=
    (hasTemperateGrowth_coord 2).comp hasTemperateGrowth_freq
  unfold pTau; fun_prop

/-- `P_τ` is the Fourier multiplier with symbol `pTau τ`. -/
theorem fourier_crPTau (τ : ℝ) (u : 𝓢(R3, ℂ)) (ξ : R3) :
    𝓕 (crPTau τ u) ξ = pTau τ ξ * 𝓕 u ξ := by
  have hΔ : 𝓕 (Δ u) ξ = -(2 * π) ^ 2 • ((‖ξ‖ ^ 2 : ℝ) • 𝓕 u ξ) := by
    rw [laplacian_eq_fourierMultiplierCLM (F := ℂ) u]
    simp [fourierMultiplierCLM_apply,
      smulLeftCLM_apply_apply (Function.hasTemperateGrowth_norm_sq R3)]
  have hd : 𝓕 (∂_{e2} u) ξ = (2 * π * Complex.I) • ((inner ℝ ξ e2 : ℝ) • 𝓕 u ξ) := by
    rw [fourier_lineDerivOp_eq]
    simp [smulLeftCLM_apply_apply (Function.hasTemperateGrowth_inner_left e2), Complex.real_smul]
  simp only [crPTau, FourierTransform.fourier_sub, FourierTransform.fourier_add,
    FourierTransform.fourier_neg, FourierTransform.fourier_smul]
  simp only [sub_apply, add_apply, neg_apply, smul_apply, hΔ, hd]
  have hk : freq ξ 2 = 2 * π * inner ℝ ξ e2 := by
    simp [freq, e2, EuclideanSpace.inner_single_right]
  have hn : ‖freq ξ‖ ^ 2 = (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by
    simp [freq, norm_smul, mul_pow, abs_of_pos Real.pi_pos]
  simp only [pTau, hk, hn, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

/-- `P_τ = pTau τ (D)` as operators on `𝓢(ℝ³, ℂ)`. -/
theorem crPTau_eq_fourierMultiplierCLM (τ : ℝ) (u : 𝓢(R3, ℂ)) :
    crPTau τ u = fourierMultiplierCLM ℂ (pTau τ) u := by
  have h : 𝓕 (crPTau τ u) = 𝓕 (fourierMultiplierCLM ℂ (pTau τ) u) := by
    ext ξ
    rw [fourier_crPTau, fourier_fourierMultiplierCLM,
      smulLeftCLM_apply_apply (hasTemperateGrowth_pTau τ), smul_eq_mul]
  have := congrArg (fun f : 𝓢(R3, ℂ) ↦ 𝓕⁻ f) h
  simpa only [FourierTransform.fourierInv_fourier_eq] using this

variable {M τ : ℝ}

/-- `|pTau τ ξ|² ≤ 4 M m(2πξ)²`. -/
theorem normSq_pTau_le (hM : 0 < M) (ξ : R3) :
    ‖pTau τ ξ‖ ^ 2 ≤ 4 * M * crSymSq M τ (freq ξ) := by
  have hn : ‖pTau τ ξ‖ ^ 2 = (‖freq ξ‖ ^ 2 - τ ^ 2) ^ 2 + (2 * τ * freq ξ 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, pTau, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [hn, crSymSq]
  have hM' : M * M⁻¹ = 1 := mul_inv_cancel₀ hM.ne'
  have : 0 ≤ M ^ 2 * τ ^ 2 := by positivity
  nlinarith [sq_nonneg (‖freq ξ‖ ^ 2 - τ ^ 2), sq_nonneg (τ * freq ξ 2)]

/-- **Easy direction of Theorem 2**: `‖P_τ u‖_{Y^{-1/2}} ≤ 2 √M ‖u‖_{Y^{1/2}}`. -/
theorem crY_crPTau_le (hM : 0 < M) (hτ : 0 < τ) (u : 𝓢(R3, ℂ)) :
    crY M τ (-(1 / 2)) (crPTau τ u) ≤ 2 * Real.sqrt M * crY M τ (1 / 2) u := by
  set g : R3 → ℂ := crSymC M τ (-1) * pTau τ with hg_def
  have hg : g.HasTemperateGrowth :=
    (hasTemperateGrowth_crSymC hM hτ (-1)).mul (hasTemperateGrowth_pTau τ)
  have hbound : ∀ ξ, ‖g ξ‖ ≤ 2 * Real.sqrt M := fun ξ ↦ by
    have hq := crSymSq_pos hM hτ (freq ξ)
    have hp := normSq_pTau_le (τ := τ) hM ξ
    have hm1 : crSym M τ (-1) ξ = (Real.sqrt (crSymSq M τ (freq ξ)))⁻¹ := by
      rw [crSym, Real.sqrt_eq_rpow, ← Real.rpow_neg hq.le]; norm_num
    have hpn : ‖pTau τ ξ‖ ≤ 2 * Real.sqrt M * Real.sqrt (crSymSq M τ (freq ξ)) := by
      rw [← Real.sqrt_mul_self (norm_nonneg _), ← sq,
        show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num),
        ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hp
    have hs := Real.sqrt_pos.mpr hq
    rw [hg_def, Pi.mul_apply, norm_mul, crSymC, Complex.norm_real,
      Real.norm_of_nonneg (crSym_pos hM hτ _ ξ).le, hm1]
    rw [inv_mul_le_iff₀ hs]
    linarith
  have h := norm_fourierMultiplierCLM_toL2_le hg hbound (crMD M τ (1 / 2) u)
  have heq : fourierMultiplierCLM ℂ g (crMD M τ (1 / 2) u) = crMD M τ (-(1 / 2)) (crPTau τ u) := by
    rw [crPTau_eq_fourierMultiplierCLM, crMD, crMD,
      fourierMultiplierCLM_fourierMultiplierCLM_apply hg (hasTemperateGrowth_crSymC hM hτ _),
      fourierMultiplierCLM_fourierMultiplierCLM_apply (hasTemperateGrowth_crSymC hM hτ _)
        (hasTemperateGrowth_pTau τ)]
    congr 2
    funext ξ
    simp only [hg_def, Pi.mul_apply, crSymC]
    rw [show (-(1 / 2) : ℝ) = -1 + 1 / 2 by norm_num, crSym_add hM hτ]
    push_cast; ring
  rw [heq] at h
  exact h

end Conjugated

end MathlibExt.Analysis.Scattering.CaroRogersFourierMultiplier3D
