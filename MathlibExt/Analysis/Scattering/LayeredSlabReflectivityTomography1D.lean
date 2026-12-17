/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.InverseBornSeries
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# 1D Layered Slab Reflectivity Tomography

A lossless stack of `N` homogeneous layers `(nⱼ, dⱼ)` (refractive index `nⱼ > 0`, thickness
`dⱼ > 0`, top layer first) sits between two half-spaces of index `1`. In each layer the field obeys
`u'' + k² nⱼ² u = 0`.

## Main definitions

* `layerMatrix k l`: the `2 × 2` transfer matrix of one layer acting on Cauchy data `(u, u')`
  (`layerMatrix_mulVec`, `hasDerivAt_layerField`, `hasDerivAt_layerDeriv` show it propagates
  solutions of `u'' + k² n² u = 0`), and `transfer k s = M_N(k)`, the product over the stack.
* `reflOf k M`, `transOf k M`: the closed-form reflection and transmission coefficients solving
  `M (1 + r, i k (1 - r)) = (t, i k t)` (`scattering_eqs`).
* `admY κ s`: the scaled impedance `u' / (κ u)` at the top of the stack for the decaying solution at
  imaginary frequency `k = iκ`, computed by the Möbius (Redheffer) recursion `mob`.
* `strip N Yd` / `reflStrip N R`: closed-form **layer stripping**: top index `n₁ = -lim Y`,
  travel time `n₁ d₁ = lim -log |Y + n₁| / (2κ)`, then the inverse Möbius step `mobInv` gives the
  data of the remaining stack; repeat.
* `Admissible s`: all `nⱼ, dⱼ > 0` and consecutive indices in `(n₁, …, n_N, 1)` differ (without
  this, two adjacent layers of equal index are indistinguishable from one layer).
* `bornTerm η m`: the `m`-th Born (weak-contrast) term of the top impedance `n = √(1 + η)`,
  `η = n² - 1`.

## Main theorems

* `det_transfer`: `det M_N(k) = 1`; `stack_scattering`: the scattering equations and the energy
  identity `|r|² + |t|² = 1` at every real frequency `k > 0`.
* `refl_imag`: `r(iκ) = (1 + Y(κ)) / (1 - Y(κ))`, linking the reflectivity to the impedance.
* `reflStrip_refl`: **layer stripping recovers every `(nⱼ, dⱼ)` of an admissible stack at any
  contrast** from the imaginary-frequency reflectivity `κ ↦ r(iκ)`, `κ > 0`;
  `eq_of_refl_eq` / `eq_of_admY_eq`: uniqueness.
* `tendsto_topIndex`, `tendsto_travelTime`, `mobInv_mob`: the three closed-form stripping steps.
* `hasSum_bornTerm`, `not_summable_bornTerm`: the Born series of the top impedance converges to
  `√(1 + η)` for `|η| < 1` and diverges (terms not summable) for `|η| > 1`.
* `stripping_succeeds_born_diverges`, `stripping_succeeds_born_diverges_two`: witnesses (any
  admissible stack with `n₁² > 2`, e.g. one layer of index `2`, contrast `η = 3`) where stripping
  recovers the stack exactly while the Born series diverges.

## Scope

The reflectivity data used for stripping is the reflection coefficient on the imaginary frequency
axis, `κ ↦ r(iκ)` (the Laplace-domain transform of the impulse response), given by the same
closed-form transfer-matrix formula `reflOf` evaluated at `k = iκ`. Passing from real-frequency
data `r(k)`, `k > 0`, to `r(iκ)` by analytic continuation is not formalized here.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.LayeredSlabReflectivityTomography1D

open Complex Matrix Filter Topology

/-- A layer `(n, d)`: refractive index `n` and thickness `d`. -/
abbrev Layer := ℝ × ℝ

/-- Transfer matrix of one layer `(n, d)` on Cauchy data `(u, u')` of `u'' + k² n² u = 0`. -/
noncomputable def layerMatrix (k : ℂ) (l : Layer) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.cos (k * l.1 * l.2), Complex.sin (k * l.1 * l.2) / (k * l.1);
    -(k * l.1) * Complex.sin (k * l.1 * l.2), Complex.cos (k * l.1 * l.2)]

/-- Stack transfer matrix `M_N(k) = P_N ⋯ P_1` (top layer first in the list). -/
noncomputable def transfer (k : ℂ) : List Layer → Matrix (Fin 2) (Fin 2) ℂ
  | [] => 1
  | l :: s => transfer k s * layerMatrix k l

/-- A layer matrix is unimodular. -/
theorem det_layerMatrix {k : ℂ} (hk : k ≠ 0) {l : Layer} (hn : l.1 ≠ 0) :
    (layerMatrix k l).det = 1 := by
  have hn' : (l.1 : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [layerMatrix, det_fin_two_of]
  field_simp
  linear_combination Complex.cos_sq_add_sin_sq (k * l.1 * l.2)

/-- `det M_N(k) = 1`. -/
theorem det_transfer {k : ℂ} (hk : k ≠ 0) :
    ∀ {s : List Layer}, (∀ l ∈ s, l.1 ≠ 0) → (transfer k s).det = 1
  | [], _ => by simp [transfer]
  | l :: s, h => by
    rw [transfer, det_mul, det_transfer hk (fun l' hl' => h l' (List.mem_cons_of_mem _ hl')),
      det_layerMatrix hk (h l List.mem_cons_self), one_mul]

/-- Real layer matrix (real frequency). -/
noncomputable def realLayerMatrix (k : ℝ) (l : Layer) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos (k * l.1 * l.2), Real.sin (k * l.1 * l.2) / (k * l.1);
    -(k * l.1) * Real.sin (k * l.1 * l.2), Real.cos (k * l.1 * l.2)]

/-- Real stack transfer matrix (real frequency). -/
noncomputable def realTransfer (k : ℝ) : List Layer → Matrix (Fin 2) (Fin 2) ℝ
  | [] => 1
  | l :: s => realTransfer k s * realLayerMatrix k l

/-- At real frequency the layer matrix has real entries. -/
theorem layerMatrix_ofReal (k : ℝ) (l : Layer) :
    layerMatrix (k : ℂ) l = (realLayerMatrix k l).map ((↑) : ℝ → ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [layerMatrix, realLayerMatrix]

/-- At real frequency the stack transfer matrix has real entries. -/
theorem transfer_ofReal (k : ℝ) : ∀ s : List Layer,
    transfer (k : ℂ) s = (realTransfer k s).map ((↑) : ℝ → ℂ)
  | [] => by simp [transfer, realTransfer]
  | l :: s => by
    rw [transfer, realTransfer, transfer_ofReal k s, layerMatrix_ofReal]
    ext i j; simp [Matrix.mul_apply]

/-- Common denominator `D` of the reflection and transmission coefficients. -/
noncomputable def reflDen (k : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (M 1 0 - k ^ 2 * M 0 1) - I * k * (M 0 0 + M 1 1)

/-- Closed-form reflection coefficient of a transfer matrix `M` at frequency `k`. -/
noncomputable def reflOf (k : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (-M 1 0 - k ^ 2 * M 0 1 + I * k * (M 0 0 - M 1 1)) / reflDen k M

/-- Closed-form transmission coefficient of a transfer matrix `M` at frequency `k`. -/
noncomputable def transOf (k : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  -2 * I * k / reflDen k M

/-- `(r, t)` solve the scattering equations `M (1 + r, i k (1 - r)) = (t, i k t)`. -/
theorem scattering_eqs {k : ℂ} {M : Matrix (Fin 2) (Fin 2) ℂ} (hdet : M.det = 1)
    (hD : reflDen k M ≠ 0) :
    M 0 0 * (1 + reflOf k M) + M 0 1 * (I * k * (1 - reflOf k M)) = transOf k M ∧
    M 1 0 * (1 + reflOf k M) + M 1 1 * (I * k * (1 - reflOf k M)) =
      I * k * transOf k M := by
  rw [det_fin_two] at hdet
  have hr := div_mul_cancel₀ (-M 1 0 - k ^ 2 * M 0 1 + I * k * (M 0 0 - M 1 1)) hD
  have ht := div_mul_cancel₀ (-2 * I * k) hD
  have hj : (I * k) ^ 2 = -k ^ 2 := by rw [mul_pow, I_sq]; ring
  rw [← reflOf] at hr
  rw [← transOf] at ht
  unfold reflDen at hr ht hD
  constructor
  · apply mul_right_cancel₀ hD
    linear_combination (M 0 0 - I * k * M 0 1) * hr - ht - 2 * (I * k) * hdet
      - 2 * M 0 0 * M 0 1 * hj
  · apply mul_right_cancel₀ hD
    linear_combination (M 1 0 - I * k * M 1 1) * hr - I * k * ht + 2 * k ^ 2 * hdet
      - 2 * M 1 1 * M 0 0 * hj + 2 * hj

/-- `|D|²` in real coordinates. -/
theorem normSq_den (k a b c d : ℝ) :
    normSq (((c : ℂ) - (k : ℂ) ^ 2 * b) - I * k * (a + d)) =
      (c - k ^ 2 * b) ^ 2 + k ^ 2 * (a + d) ^ 2 := by
  rw [normSq_apply]; simp [sq]; ring

/-- `|N|²` in real coordinates. -/
theorem normSq_num (k a b c d : ℝ) :
    normSq (-(c : ℂ) - (k : ℂ) ^ 2 * b + I * k * (a - d)) =
      (c + k ^ 2 * b) ^ 2 + k ^ 2 * (a - d) ^ 2 := by
  rw [normSq_apply]; simp [sq]; ring

/-- Energy identity for a real unimodular transfer matrix at real `k ≠ 0`. -/
theorem energy_real {k : ℝ} (hk : k ≠ 0) {R : Matrix (Fin 2) (Fin 2) ℝ} (hdet : R.det = 1) :
    reflDen k (R.map (↑)) ≠ 0 ∧
    normSq (reflOf k (R.map (↑))) + normSq (transOf k (R.map (↑))) = 1 := by
  rw [det_fin_two] at hdet
  have hD := normSq_den k (R 0 0) (R 0 1) (R 1 0) (R 1 1)
  have hN := normSq_num k (R 0 0) (R 0 1) (R 1 0) (R 1 1)
  have hpos : 0 < (R 1 0 - k ^ 2 * R 0 1) ^ 2 + k ^ 2 * (R 0 0 + R 1 1) ^ 2 := by
    nlinarith [sq_nonneg (R 1 0 + k ^ 2 * R 0 1), sq_nonneg (R 0 0 - R 1 1),
      sq_pos_of_ne_zero hk, mul_pos (sq_pos_of_ne_zero hk) (sq_pos_of_ne_zero hk)]
  have hne : reflDen k (R.map (↑)) ≠ 0 := by
    intro h0
    have : normSq (reflDen k (R.map (↑))) = 0 := by rw [h0, map_zero]
    simp only [reflDen, map_apply] at this
    rw [hD] at this; linarith
  refine ⟨hne, ?_⟩
  unfold reflOf transOf
  rw [normSq_div, normSq_div]
  simp only [reflDen, map_apply] at *
  rw [hD, hN]
  have h2 : normSq (-2 * I * (k : ℂ)) = 4 * k ^ 2 := by
    rw [normSq_apply]; simp; ring
  rw [h2, ← add_div, div_eq_one_iff_eq hpos.ne']
  linear_combination (-4 * k ^ 2) * hdet

/-! ### Imaginary frequency: impedance recursion -/

/-- Top index seen from above, with substrate index 1. -/
def topIndex : List Layer → ℝ
  | [] => 1
  | l :: _ => l.1

/-- Admissible stack: positive indices and thicknesses, consecutive indices of
`(n₁, …, n_N, 1)` distinct. -/
def Admissible : List Layer → Prop
  | [] => True
  | l :: s => 0 < l.1 ∧ 0 < l.2 ∧ l.1 ≠ topIndex s ∧ Admissible s

/-- All indices and thicknesses positive. -/
def Positive : List Layer → Prop
  | [] => True
  | l :: s => 0 < l.1 ∧ 0 < l.2 ∧ Positive s

/-- Admissible stacks are positive. -/
theorem Admissible.positive : ∀ {s : List Layer}, Admissible s → Positive s
  | [], _ => trivial
  | _ :: _, ⟨h1, h2, _, h⟩ => ⟨h1, h2, h.positive⟩

/-- The top index of a positive stack is positive. -/
theorem topIndex_pos : ∀ {s : List Layer}, Positive s → 0 < topIndex s
  | [], _ => one_pos
  | _ :: _, ⟨h, _⟩ => h

/-- One layer of the impedance Möbius (Redheffer) recursion at imaginary frequency:
`y ↦ n (y cosh ψ - n sinh ψ) / (n cosh ψ - y sinh ψ)`, `ψ = κ n d`. -/
noncomputable def mob (n ψ y : ℝ) : ℝ :=
  n * (y * Real.cosh ψ - n * Real.sinh ψ) / (n * Real.cosh ψ - y * Real.sinh ψ)

/-- One layer of the impedance Möbius (Redheffer) recursion at imaginary frequency:
`y ↦ n (y cosh ψ - n sinh ψ) / (n cosh ψ - y sinh ψ)`, `ψ = κ n d`. -/
noncomputable def mobInv (n ψ y : ℝ) : ℝ :=
  n * (y * Real.cosh ψ + n * Real.sinh ψ) / (n * Real.cosh ψ + y * Real.sinh ψ)

/-- Scaled top impedance `u' / (κ u)` of the decaying solution at `k = iκ` (`-1` below). -/
noncomputable def admY (κ : ℝ) : List Layer → ℝ
  | [] => -1
  | l :: s => mob l.1 (κ * l.1 * l.2) (admY κ s)

/-- The Möbius denominator is positive for `y < 0`. -/
theorem mob_den_pos {n ψ y : ℝ} (hn : 0 < n) (hψ : 0 ≤ ψ) (hy : y < 0) :
    0 < n * Real.cosh ψ - y * Real.sinh ψ := by
  have := Real.cosh_pos ψ
  have : 0 ≤ Real.sinh ψ := Real.sinh_nonneg_iff.mpr hψ
  nlinarith

/-- The Möbius step preserves negativity. -/
theorem mob_neg {n ψ y : ℝ} (hn : 0 < n) (hψ : 0 ≤ ψ) (hy : y < 0) : mob n ψ y < 0 := by
  have hd := mob_den_pos hn hψ hy
  have := Real.cosh_pos ψ
  have : 0 ≤ Real.sinh ψ := Real.sinh_nonneg_iff.mpr hψ
  apply div_neg_of_neg_of_pos _ hd
  apply mul_neg_of_pos_of_neg hn
  nlinarith

/-- The imaginary-frequency impedance is negative. -/
theorem admY_neg {κ : ℝ} (hκ : 0 ≤ κ) : ∀ {s : List Layer}, Positive s → admY κ s < 0
  | [], _ => by simp [admY]
  | l :: s, ⟨h1, h2, h⟩ => mob_neg h1 (by positivity) (admY_neg hκ h)

/-- **Stripping step**: `mobInv` inverts `mob`. -/
theorem mobInv_mob {n ψ y : ℝ} (hn : 0 < n) (hψ : 0 ≤ ψ) (hy : y < 0) :
    mobInv n ψ (mob n ψ y) = y := by
  have hd := mob_den_pos hn hψ hy
  have hc := Real.cosh_sq_sub_sinh_sq ψ
  unfold mobInv mob
  have h2 : n * Real.cosh ψ + n * (y * Real.cosh ψ - n * Real.sinh ψ) /
      (n * Real.cosh ψ - y * Real.sinh ψ) * Real.sinh ψ =
      n * n / (n * Real.cosh ψ - y * Real.sinh ψ) := by
    field_simp
    linear_combination n * hc
  rw [h2]
  have hnn : n * n ≠ 0 := by positivity
  field_simp
  linear_combination y * hc

/-- The Möbius step is injective on `y < 0`. -/
theorem mob_injective {n ψ y₁ y₂ : ℝ} (hn : 0 < n) (hψ : 0 ≤ ψ) (h₁ : y₁ < 0) (h₂ : y₂ < 0)
    (h : mob n ψ y₁ = mob n ψ y₂) : y₁ = y₂ := by
  rw [← mobInv_mob hn hψ h₁, h, mobInv_mob hn hψ h₂]

/-- The exponential form of `mob + n`. -/
theorem mob_add_eq {n ψ y : ℝ} (hn : 0 < n) (hψ : 0 ≤ ψ) (hy : y < 0) :
    mob n ψ y + n = 2 * n * (y + n) * Real.exp (-(2 * ψ)) /
      (n * (1 + Real.exp (-(2 * ψ))) - y * (1 - Real.exp (-(2 * ψ)))) := by
  have hd := mob_den_pos hn hψ hy
  have he := Real.exp_pos ψ
  have h2 : Real.exp (-(2 * ψ)) = (Real.exp ψ ^ 2)⁻¹ := by
    rw [Real.exp_neg, ← Real.exp_nat_mul]; norm_num
  have hc : Real.cosh ψ = (Real.exp ψ + (Real.exp ψ)⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg]
  have hs : Real.sinh ψ = (Real.exp ψ - (Real.exp ψ)⁻¹) / 2 := by
    rw [Real.sinh_eq, Real.exp_neg]
  unfold mob
  rw [h2]
  rw [hc, hs] at hd ⊢
  set e := Real.exp ψ
  have hh : n * (1 + (e ^ 2)⁻¹) - y * (1 - (e ^ 2)⁻¹) =
      (2 / e) * (n * ((e + e⁻¹) / 2) - y * ((e - e⁻¹) / 2)) := by
    field_simp
  have hd' : 0 < n * (1 + (e ^ 2)⁻¹) - y * (1 - (e ^ 2)⁻¹) := by rw [hh]; positivity
  rw [div_add' _ _ _ hd.ne', div_eq_div_iff hd.ne' hd'.ne']
  field_simp
  ring

/-- `exp (-2 κ n d) → 0` as `κ → ∞`. -/
theorem tendsto_exp_layer {n d : ℝ} (hn : 0 < n) (hd : 0 < d) :
    Tendsto (fun κ : ℝ => Real.exp (-(2 * (κ * n * d)))) atTop (𝓝 0) := by
  have h : Tendsto (fun κ : ℝ => κ * (2 * n * d)) atTop atTop :=
    tendsto_id.atTop_mul_const (by positivity)
  have := Real.tendsto_exp_neg_atTop_nhds_zero.comp h
  refine this.congr fun κ => ?_
  simp only [Function.comp_apply]; ring_nf

/-- Limit of the Möbius denominator. -/
theorem tendsto_den {n m d : ℝ} (hn : 0 < n) (hd : 0 < d) {f : ℝ → ℝ}
    (hf : Tendsto f atTop (𝓝 (-m))) :
    Tendsto (fun κ => n * (1 + Real.exp (-(2 * (κ * n * d)))) -
      f κ * (1 - Real.exp (-(2 * (κ * n * d))))) atTop (𝓝 (n + m)) := by
  have hE := tendsto_exp_layer hn hd
  have := ((tendsto_const_nhds (x := n)).mul ((tendsto_const_nhds (x := (1 : ℝ))).add hE)).sub
    (hf.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hE))
  simpa using this

/-- Rate lemma: `(Y + n₁) e^{2 κ n₁ d₁} → 2 n₁ (n₁ - m) / (n₁ + m)`. -/
theorem tendsto_admY_rate {l : Layer} {s : List Layer} (hl1 : 0 < l.1) (hl2 : 0 < l.2)
    (hs : Positive s) (ih : Tendsto (fun κ => admY κ s) atTop (𝓝 (-topIndex s))) :
    Tendsto (fun κ => (admY κ (l :: s) + l.1) * Real.exp (2 * (κ * l.1 * l.2))) atTop
      (𝓝 (2 * l.1 * (l.1 - topIndex s) / (l.1 + topIndex s))) := by
  have hm := topIndex_pos hs
  have hden := tendsto_den (m := topIndex s) hl1 hl2 ih
  have hnum : Tendsto (fun κ => 2 * l.1 * (admY κ s + l.1)) atTop
      (𝓝 (2 * l.1 * (l.1 - topIndex s))) := by
    have := tendsto_const_nhds (x := 2 * l.1) |>.mul (ih.add (tendsto_const_nhds (x := l.1)))
    simpa [add_comm, sub_eq_add_neg] using this
  refine (hnum.div hden (by positivity)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with κ hκ
  have hψ : 0 ≤ κ * l.1 * l.2 := by positivity
  rw [admY, mob_add_eq hl1 hψ (admY_neg hκ.le hs)]
  have hx : Real.exp (-(2 * (κ * l.1 * l.2))) * Real.exp (2 * (κ * l.1 * l.2)) = 1 := by
    rw [← Real.exp_add]; simp
  rw [div_mul_eq_mul_div, mul_assoc, hx, mul_one]
  rfl

/-- `Y(κ) → -n₁` as `κ → ∞`. -/
theorem tendsto_admY : ∀ {s : List Layer}, Positive s →
    Tendsto (fun κ => admY κ s) atTop (𝓝 (-topIndex s))
  | [], _ => by simp [admY, topIndex]
  | l :: s, ⟨h1, h2, h⟩ => by
    have hr := tendsto_admY_rate h1 h2 h (tendsto_admY h)
    have hE := tendsto_exp_layer h1 h2
    have := (hr.mul hE).sub_const l.1
    simp only [mul_zero, zero_sub] at this
    refine this.congr fun κ => ?_
    rw [mul_assoc, ← Real.exp_add]; simp

/-- The rate constant `2 n₁ (n₁ - n₂) / (n₁ + n₂)` is nonzero for admissible stacks. -/
theorem rateConst_ne_zero {l : Layer} {s : List Layer} (h : Admissible (l :: s)) :
    2 * l.1 * (l.1 - topIndex s) / (l.1 + topIndex s) ≠ 0 := by
  obtain ⟨h1, _, hne, hs⟩ := h
  have hm := topIndex_pos hs.positive
  have : l.1 - topIndex s ≠ 0 := sub_ne_zero.mpr hne
  positivity

/-- Rate lemma for admissible stacks. -/
theorem tendsto_admY_rate' {l : Layer} {s : List Layer} (h : Admissible (l :: s)) :
    Tendsto (fun κ => (admY κ (l :: s) + l.1) * Real.exp (2 * (κ * l.1 * l.2))) atTop
      (𝓝 (2 * l.1 * (l.1 - topIndex s) / (l.1 + topIndex s))) :=
  tendsto_admY_rate h.1 h.2.1 h.2.2.2.positive (tendsto_admY h.2.2.2.positive)

/-- A nonempty admissible stack is not invisible: `Y ≢ -1`. -/
theorem not_eventually_admY_eq_neg_one {l : Layer} {s : List Layer} (h : Admissible (l :: s)) :
    ¬ ∀ᶠ κ in atTop, admY κ (l :: s) = -1 := by
  intro hev
  by_cases h1 : l.1 = 1
  · have hr := tendsto_admY_rate' h
    have h0 : Tendsto (fun κ => (admY κ (l :: s) + l.1) * Real.exp (2 * (κ * l.1 * l.2))) atTop
        (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with κ hκ
      rw [hκ, h1]; simp
    exact rateConst_ne_zero h (tendsto_nhds_unique hr h0)
  · have hA := tendsto_admY (s := l :: s) h.positive
    have hB : Tendsto (fun κ => admY κ (l :: s)) atTop (𝓝 (-1)) :=
      tendsto_const_nhds.congr' (hev.mono fun κ hκ => hκ.symm)
    exact h1 (by simpa [topIndex] using tendsto_nhds_unique hA hB)

/-- A nonzero limit cannot survive multiplication by a growing exponential. -/
theorem no_faster_rate {F : ℝ → ℝ} {C C' a : ℝ} (hC : C ≠ 0) (ha : 0 < a)
    (hF : Tendsto F atTop (𝓝 C)) (hG : Tendsto (fun κ => F κ * Real.exp (κ * a)) atTop (𝓝 C')) :
    False := by
  have h1 : Tendsto (fun κ => |F κ| * Real.exp (κ * a)) atTop atTop :=
    Tendsto.pos_mul_atTop (abs_pos.mpr hC) hF.abs
      (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const ha))
  have h2 : Tendsto (fun κ => |F κ| * Real.exp (κ * a)) atTop (𝓝 |C'|) := by
    refine hG.abs.congr fun κ => ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact not_tendsto_atTop_of_tendsto_nhds h2 h1

/-- Equal impedance data and equal top index force equal top thickness. -/
theorem thickness_eq {l l' : Layer} {s s' : List Layer} (h : Admissible (l :: s))
    (h' : Admissible (l' :: s')) (hn : l.1 = l'.1)
    (hY : ∀ κ > 0, admY κ (l :: s) = admY κ (l' :: s')) : l.2 = l'.2 := by
  have key : ∀ {l l' : Layer} {s s' : List Layer}, Admissible (l :: s) → Admissible (l' :: s') →
      l.1 = l'.1 → (∀ κ > 0, admY κ (l :: s) = admY κ (l' :: s')) → ¬ l.2 < l'.2 := by
    intro l l' s s' h h' hn hY hlt
    have hr := tendsto_admY_rate' h
    have hr' := tendsto_admY_rate' h'
    refine no_faster_rate (rateConst_ne_zero h) (a := 2 * l.1 * (l'.2 - l.2))
      (C' := 2 * l'.1 * (l'.1 - topIndex s') / (l'.1 + topIndex s'))
      (mul_pos (by linarith [h.1]) (sub_pos.mpr hlt)) hr ?_
    refine hr'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with κ hκ
    rw [hY κ hκ, ← hn, mul_assoc _ (Real.exp _), ← Real.exp_add]
    congr 2; ring
  rcases lt_trichotomy l.2 l'.2 with hlt | heq | hgt
  · exact absurd hlt (key h h' hn hY)
  · exact heq
  · exact absurd hgt (key h' h hn.symm (fun κ hκ => (hY κ hκ).symm))

/-- **Uniqueness**: the imaginary-frequency impedance determines an admissible stack. -/
theorem eq_of_admY_eq : ∀ {s s' : List Layer}, Admissible s → Admissible s' →
    (∀ κ > 0, admY κ s = admY κ s') → s = s'
  | [], [], _, _, _ => rfl
  | [], l' :: s', _, h', hY => absurd (Filter.eventually_atTop.2 ⟨1, fun κ hκ =>
      ((hY κ (by linarith)).symm.trans (by simp [admY]))⟩) (not_eventually_admY_eq_neg_one h')
  | l :: s, [], h, _, hY => absurd (Filter.eventually_atTop.2 ⟨1, fun κ hκ =>
      ((hY κ (by linarith)).trans (by simp [admY]))⟩) (not_eventually_admY_eq_neg_one h)
  | l :: s, l' :: s', h, h', hY => by
    have hn : l.1 = l'.1 := by
      have hA := tendsto_admY (s := l :: s) h.positive
      have hB := tendsto_admY (s := l' :: s') h'.positive
      have hB' : Tendsto (fun κ => admY κ (l :: s)) atTop (𝓝 (-l'.1)) := by
        refine hB.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with κ hκ using (hY κ hκ).symm
      simpa [topIndex] using tendsto_nhds_unique hA hB'
    have hd := thickness_eq h h' hn hY
    have hl : l = l' := Prod.ext hn hd
    subst hl
    have hs : ∀ κ > 0, admY κ s = admY κ s' := by
      intro κ hκ
      have := hY κ hκ
      simp only [admY] at this
      exact mob_injective h.1 (by have := h.1; have := h.2.1; positivity)
        (admY_neg hκ.le h.2.2.2.positive) (admY_neg hκ.le h'.2.2.2.positive) this
    rw [eq_of_admY_eq h.2.2.2 h'.2.2.2 hs]

/-- Closed-form top index: `n₁ = -lim_{κ→∞} Y(κ)`. -/
theorem tendsto_topIndex {s : List Layer} (h : Admissible s) :
    Tendsto (fun κ => -admY κ s) atTop (𝓝 (topIndex s)) := by
  simpa using (tendsto_admY h.positive).neg

/-- Closed-form travel time: `n₁ d₁ = lim_{κ→∞} -log |Y(κ) + n₁| / (2κ)`. -/
theorem tendsto_travelTime {l : Layer} {s : List Layer} (h : Admissible (l :: s)) :
    Tendsto (fun κ => -Real.log |admY κ (l :: s) + l.1| / (2 * κ)) atTop (𝓝 (l.1 * l.2)) := by
  have hr := tendsto_admY_rate' h
  have hC := rateConst_ne_zero h
  have hlog := (hr.abs.log (abs_ne_zero.mpr hC))
  have h2 : Tendsto (fun κ : ℝ => 2 * κ) atTop atTop := tendsto_id.const_mul_atTop two_pos
  have hq := hlog.div_atTop h2
  have := (tendsto_const_nhds (x := l.1 * l.2)).sub hq
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [hr.eventually_ne hC, eventually_gt_atTop 0] with κ hne hκ
  have hne' : admY κ (l :: s) + l.1 ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
  rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.log_mul (abs_ne_zero.mpr hne')
    (Real.exp_pos _).ne', Real.log_exp]
  field_simp
  ring

/-- Stripped top index `-lim Y`. -/
noncomputable def stripIndex (Yd : ℝ → ℝ) : ℝ := -limUnder atTop Yd

/-- Stripped travel time `lim -log |Y + n| / (2κ)`. -/
noncomputable def stripTime (Yd : ℝ → ℝ) : ℝ :=
  limUnder atTop (fun κ => -Real.log |Yd κ + stripIndex Yd| / (2 * κ))

/-- Data of the remaining stack after removing the top layer (inverse Möbius step). -/
noncomputable def stripRest (Yd : ℝ → ℝ) (κ : ℝ) : ℝ :=
  mobInv (stripIndex Yd) (κ * stripIndex Yd * (stripTime Yd / stripIndex Yd)) (Yd κ)

open Classical in
/-- **Closed-form layer stripping** from imaginary-frequency impedance data `Yd`, with fuel `N`. -/
noncomputable def strip : ℕ → (ℝ → ℝ) → List Layer
  | 0, _ => []
  | N + 1, Yd =>
    if ∀ κ > 0, Yd κ = -1 then [] else
      (stripIndex Yd, stripTime Yd / stripIndex Yd) :: strip N (stripRest Yd)

/-- `stripIndex` only sees `κ > 0`. -/
theorem stripIndex_congr {Y₁ Y₂ : ℝ → ℝ} (h : ∀ κ > 0, Y₁ κ = Y₂ κ) :
    stripIndex Y₁ = stripIndex Y₂ := by
  have hev : Y₁ =ᶠ[atTop] Y₂ := by
    filter_upwards [eventually_gt_atTop 0] with κ hκ using h κ hκ
  simp only [stripIndex, limUnder]; rw [Filter.map_congr hev]

/-- `stripTime` only sees `κ > 0`. -/
theorem stripTime_congr {Y₁ Y₂ : ℝ → ℝ} (h : ∀ κ > 0, Y₁ κ = Y₂ κ) :
    stripTime Y₁ = stripTime Y₂ := by
  have hev : (fun κ => -Real.log |Y₁ κ + stripIndex Y₁| / (2 * κ)) =ᶠ[atTop]
      (fun κ => -Real.log |Y₂ κ + stripIndex Y₂| / (2 * κ)) := by
    filter_upwards [eventually_gt_atTop 0] with κ hκ
    rw [h κ hκ, stripIndex_congr h]
  simp only [stripTime, limUnder]; rw [Filter.map_congr hev]

/-- Stripping stops on the empty-stack signature `Y ≡ -1`. -/
theorem strip_succ_of_pos {N : ℕ} {Yd : ℝ → ℝ} (h : ∀ κ > 0, Yd κ = -1) :
    strip (N + 1) Yd = [] := by
  rw [strip]; split_ifs; rfl

/-- One stripping step. -/
theorem strip_succ_of_neg {N : ℕ} {Yd : ℝ → ℝ} (h : ¬ ∀ κ > 0, Yd κ = -1) :
    strip (N + 1) Yd = (stripIndex Yd, stripTime Yd / stripIndex Yd) :: strip N (stripRest Yd) := by
  rw [strip]; split_ifs; rfl

/-- Stripping only sees `κ > 0`. -/
theorem strip_congr : ∀ (N : ℕ) {Y₁ Y₂ : ℝ → ℝ}, (∀ κ > 0, Y₁ κ = Y₂ κ) →
    strip N Y₁ = strip N Y₂
  | 0, _, _, _ => rfl
  | N + 1, Y₁, Y₂, h => by
    have hc : (∀ κ > 0, Y₁ κ = -1) ↔ (∀ κ > 0, Y₂ κ = -1) :=
      forall₂_congr fun κ hκ => by rw [h κ hκ]
    by_cases h1 : ∀ κ > 0, Y₁ κ = -1
    · rw [strip_succ_of_pos h1, strip_succ_of_pos (hc.1 h1)]
    · rw [strip_succ_of_neg h1, strip_succ_of_neg (fun h2 => h1 (hc.2 h2)),
        stripIndex_congr h, stripTime_congr h,
        strip_congr N (Y₁ := stripRest Y₁) (Y₂ := stripRest Y₂) fun κ hκ => by
          simp only [stripRest, stripIndex_congr h, stripTime_congr h, h κ hκ]]

/-- One stripping step recovers the top layer exactly. -/
theorem strip_cons_admY {l : Layer} {s : List Layer} {N : ℕ} (h : Admissible (l :: s)) :
    strip (N + 1) (fun κ => admY κ (l :: s)) = l :: strip N (fun κ => admY κ s) := by
  have hnot : ¬ ∀ κ > 0, admY κ (l :: s) = -1 := fun hall =>
    not_eventually_admY_eq_neg_one h (by
      filter_upwards [eventually_gt_atTop 0] with κ hκ using hall κ hκ)
  have hn : stripIndex (fun κ => admY κ (l :: s)) = l.1 := by
    rw [stripIndex, (tendsto_admY (s := l :: s) h.positive).limUnder_eq]; simp [topIndex]
  have hτ : stripTime (fun κ => admY κ (l :: s)) = l.1 * l.2 := by
    rw [stripTime, hn]; exact (tendsto_travelTime h).limUnder_eq
  have hd : l.1 * l.2 / l.1 = l.2 := by field_simp [h.1.ne']
  have hrest : strip N (stripRest (fun κ => admY κ (l :: s))) = strip N (fun κ => admY κ s) := by
    refine strip_congr N fun κ hκ => ?_
    change mobInv (stripIndex _) (κ * stripIndex _ * (stripTime _ / stripIndex _))
      (admY κ (l :: s)) = admY κ s
    rw [hn, hτ, hd]
    exact mobInv_mob h.1 (by have := h.1; have := h.2.1; positivity)
      (admY_neg hκ.le h.2.2.2.positive)
  rw [strip_succ_of_neg hnot, hrest, hn, hτ, hd]

/-- **Layer stripping recovers every `(nⱼ, dⱼ)` at any contrast.** -/
theorem strip_admY {s : List Layer} (h : Admissible s) {N : ℕ} (hN : s.length ≤ N) :
    strip N (fun κ => admY κ s) = s := by
  induction s generalizing N with
  | nil =>
    cases N with
    | zero => rfl
    | succ N => exact strip_succ_of_pos fun κ _ => rfl
  | cons l s ih =>
    cases N with
    | zero => simp at hN
    | succ N =>
      rw [strip_cons_admY h, ih h.2.2.2 (Nat.le_of_succ_le_succ hN)]

/-- Outgoing-solution boundary vector `adj(M) (1, i k)`. -/
noncomputable def outVec (k : ℂ) (s : List Layer) : Fin 2 → ℂ :=
  (transfer k s).adjugate *ᵥ ![1, I * k]

/-- Reflectivity through the outgoing boundary vector. -/
theorem reflOf_eq_outVec (k : ℂ) (s : List Layer) :
    reflOf k (transfer k s) = (I * k * outVec k s 0 - outVec k s 1) /
      (I * k * outVec k s 0 + outVec k s 1) := by
  have hj : (I * k) ^ 2 = -k ^ 2 := by rw [mul_pow, I_sq]; ring
  rw [reflOf, reflDen, ← neg_div_neg_eq]
  simp only [outVec, adjugate_fin_two, mulVec, dotProduct, Fin.sum_univ_two]
  simp
  congr 1 <;> linear_combination (transfer k s 0 1) * hj

/-- Peeling: `adj(M_s P_l) = adj(P_l) adj(M_s)`. -/
theorem outVec_cons (k : ℂ) (l : Layer) (s : List Layer) :
    outVec k (l :: s) = (layerMatrix k l).adjugate *ᵥ outVec k s := by
  rw [outVec, outVec, transfer, adjugate_mul_distrib, mulVec_mulVec]

/-- `cos (i κ n d) = cosh (κ n d)`. -/
theorem cos_imag {κ n d : ℝ} : Complex.cos (I * κ * n * d) = (Real.cosh (κ * n * d) : ℂ) := by
  rw [show I * (κ : ℂ) * n * d = ((κ * n * d : ℝ) : ℂ) * I by push_cast; ring, cos_mul_I,
    ofReal_cosh]

/-- `sin (i κ n d) = i sinh (κ n d)`. -/
theorem sin_imag {κ n d : ℝ} :
    Complex.sin (I * κ * n * d) = (Real.sinh (κ * n * d) : ℂ) * I := by
  rw [show I * (κ : ℂ) * n * d = ((κ * n * d : ℝ) : ℂ) * I by push_cast; ring, sin_mul_I,
    ofReal_sinh]

/-- At `k = iκ` the outgoing boundary vector is proportional to `(1, κ Y)`. -/
theorem outVec_imag {κ : ℝ} (hκ : 0 < κ) : ∀ {s : List Layer}, Positive s →
    ∃ c : ℂ, c ≠ 0 ∧ outVec (I * κ) s 0 = c ∧ outVec (I * κ) s 1 = c * (κ * admY κ s)
  | [], _ => ⟨1, one_ne_zero, by simp [outVec, transfer],
      by simp [outVec, transfer, admY, ← mul_assoc, I_mul_I]⟩
  | l :: s, ⟨h1, h2, h⟩ => by
    obtain ⟨c, hc, h0, h1'⟩ := outVec_imag hκ h
    have hy := admY_neg hκ.le h
    have hψ : 0 ≤ κ * l.1 * l.2 := by positivity
    have hD := mob_den_pos h1 hψ hy
    have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
    have hn' : (l.1 : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
    rw [outVec_cons]
    simp only [admY, mob, adjugate_fin_two, layerMatrix, mulVec, dotProduct, Fin.sum_univ_two,
      of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
      h0, h1', cos_imag, sin_imag]
    generalize admY κ s = y at hy hD ⊢
    generalize Real.cosh (κ * l.1 * l.2) = C at hD ⊢
    generalize Real.sinh (κ * l.1 * l.2) = S at hD ⊢
    have hD' : ((l.1 * C - y * S : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    have hpos : 0 < C - S * y / l.1 := by
      have : C - S * y / l.1 = (l.1 * C - y * S) / l.1 := by field_simp
      rw [this]; exact div_pos hD h1
    refine ⟨c * ((C - S * y / l.1 : ℝ) : ℂ), mul_ne_zero hc (by exact_mod_cast hpos.ne'), ?_, ?_⟩
    · push_cast
      field_simp
      ring_nf
    · have hD'' : (l.1 : ℂ) * C - S * y ≠ 0 := by
        push_cast at hD'; rwa [mul_comm (y : ℂ)] at hD'
      push_cast
      field_simp
      ring_nf
      rw [I_sq]; ring

/-- **Reflectivity at imaginary frequency**: `r(iκ) = (1 + Y(κ)) / (1 - Y(κ))`. -/
theorem refl_imag {κ : ℝ} (hκ : 0 < κ) {s : List Layer} (hs : Positive s) :
    reflOf (I * κ) (transfer (I * κ) s) = (((1 + admY κ s) / (1 - admY κ s) : ℝ) : ℂ) := by
  obtain ⟨c, hc, h0, h1⟩ := outVec_imag hκ hs
  have hy := admY_neg hκ.le hs
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have h1y : (1 : ℂ) - admY κ s ≠ 0 := by
    have : (1 : ℝ) - admY κ s ≠ 0 := by linarith
    exact_mod_cast this
  rw [reflOf_eq_outVec, h0, h1]
  push_cast
  rw [div_eq_div_iff ?_ h1y]
  · ring_nf; rw [I_sq]; ring
  · intro h0'
    have : -(c * κ) * (1 - admY κ s) = 0 := by
      linear_combination h0' - (c * κ) * I_sq
    rcases mul_eq_zero.1 this with h | h
    · exact mul_ne_zero hc hκ' (neg_eq_zero.1 h)
    · exact h1y h

/-- Impedance recovered from a reflection coefficient: `Y = (r - 1) / (r + 1)`. -/
noncomputable def impedanceOfRefl (r : ℂ) : ℝ := ((r - 1) / (r + 1)).re

/-- Layer stripping fed directly with imaginary-frequency reflectivity data. -/
noncomputable def reflStrip (N : ℕ) (R : ℝ → ℂ) : List Layer :=
  strip N (fun κ => impedanceOfRefl (R κ))

/-- The impedance is recovered from the reflectivity: `Y = (r - 1)/(r + 1)`. -/
theorem impedanceOfRefl_refl_imag {κ : ℝ} (hκ : 0 < κ) {s : List Layer} (hs : Positive s) :
    impedanceOfRefl (reflOf (I * κ) (transfer (I * κ) s)) = admY κ s := by
  have hy := admY_neg hκ.le hs
  have h1 : (1 : ℝ) - admY κ s ≠ 0 := by linarith
  rw [impedanceOfRefl, refl_imag hκ hs]
  have : (((1 + admY κ s) / (1 - admY κ s) : ℝ) : ℂ) - 1 =
      ((((1 + admY κ s) / (1 - admY κ s) - 1 : ℝ)) : ℂ) := by push_cast; ring
  rw [this, show (((1 + admY κ s) / (1 - admY κ s) : ℝ) : ℂ) + 1 =
      ((((1 + admY κ s) / (1 - admY κ s) + 1 : ℝ)) : ℂ) by push_cast; ring, ← ofReal_div,
    ofReal_re]
  field_simp
  ring

/-- **Reflectivity tomography**: stripping the imaginary-frequency reflection coefficient
recovers every admissible stack, at any contrast. -/
theorem reflStrip_refl {s : List Layer} (h : Admissible s) {N : ℕ} (hN : s.length ≤ N) :
    reflStrip N (fun κ => reflOf (I * κ) (transfer (I * κ) s)) = s := by
  rw [reflStrip, strip_congr N (Y₂ := fun κ => admY κ s)
    (fun κ hκ => impedanceOfRefl_refl_imag hκ h.positive), strip_admY h hN]

/-- **Uniqueness from reflectivity.** -/
theorem eq_of_refl_eq {s s' : List Layer} (h : Admissible s) (h' : Admissible s')
    (hR : ∀ κ : ℝ, 0 < κ →
      reflOf (I * κ) (transfer (I * κ) s) = reflOf (I * κ) (transfer (I * κ) s')) :
    s = s' := by
  calc s = reflStrip (max s.length s'.length) (fun κ => reflOf (I * κ) (transfer (I * κ) s)) :=
        (reflStrip_refl h (le_max_left _ _)).symm
    _ = reflStrip (max s.length s'.length) (fun κ => reflOf (I * κ) (transfer (I * κ) s')) :=
        strip_congr _ fun κ hκ => by simp only [hR κ hκ]
    _ = s' := reflStrip_refl h' (le_max_right _ _)

/-- A real layer matrix is unimodular. -/
theorem det_realLayerMatrix {k : ℝ} (hk : k ≠ 0) {l : Layer} (hn : l.1 ≠ 0) :
    (realLayerMatrix k l).det = 1 := by
  rw [realLayerMatrix, det_fin_two_of]
  field_simp
  linear_combination Real.cos_sq_add_sin_sq (k * l.1 * l.2)

/-- The real stack transfer matrix is unimodular. -/
theorem det_realTransfer {k : ℝ} (hk : k ≠ 0) :
    ∀ {s : List Layer}, Positive s → (realTransfer k s).det = 1
  | [], _ => by simp [realTransfer]
  | l :: s, ⟨h1, _, h⟩ => by
    rw [realTransfer, det_mul, det_realTransfer hk h, det_realLayerMatrix hk h1.ne', one_mul]

/-- **Energy conservation** `|r|² + |t|² = 1` for a lossless stack at real frequency, together
with the scattering equations `M (1 + r, i k (1 - r)) = (t, i k t)`. -/
theorem stack_scattering {k : ℝ} (hk : 0 < k) {s : List Layer} (hs : Positive s) :
    reflDen k (transfer k s) ≠ 0 ∧
    (transfer k s 0 0 * (1 + reflOf k (transfer k s)) +
        transfer k s 0 1 * (I * k * (1 - reflOf k (transfer k s))) = transOf k (transfer k s) ∧
      transfer k s 1 0 * (1 + reflOf k (transfer k s)) +
        transfer k s 1 1 * (I * k * (1 - reflOf k (transfer k s))) =
          I * k * transOf k (transfer k s)) ∧
    normSq (reflOf k (transfer k s)) + normSq (transOf k (transfer k s)) = 1 := by
  have hdet := det_realTransfer hk.ne' hs
  obtain ⟨hD, hE⟩ := energy_real hk.ne' hdet
  rw [← transfer_ofReal] at hD hE
  refine ⟨hD, scattering_eqs ?_ hD, hE⟩
  rw [transfer_ofReal]
  have := (RingHom.map_det Complex.ofRealHom (realTransfer k s)).symm
  rw [hdet, map_one] at this
  exact this

/-! ### Born divergence -/

/-- The `m`-th Born (weak-contrast) term of the top impedance `n = √(1 + η)`. -/
noncomputable def bornTerm (η : ℝ) (m : ℕ) : ℝ := Ring.choose (1 / 2 : ℝ) m * η ^ m

/-- For `|η| < 1` the Born series of the top impedance converges to `√(1 + η)`. -/
theorem hasSum_bornTerm {η : ℝ} (hη : |η| < 1) :
    HasSum (bornTerm η) ((1 + η) ^ (1 / 2 : ℝ)) := by
  have hmem : η ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_lt_one.2 hη
  have := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := 1 / 2)).hasSum hmem
  simp only [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    zero_add] at this
  convert this using 1
  funext m; simp [bornTerm, mul_comm]

/-- For `|η| > 1` the Born series of the top impedance diverges. -/
theorem not_summable_bornTerm {η : ℝ} (hη : 1 < |η|) : ¬ Summable (bornTerm η) := by
  intro hsum
  obtain ⟨C, hC⟩ := hsum.tendsto_atTop_zero.abs.bddAbove_range
  have hrad : ((‖η‖₊ : NNReal) : ENNReal) ≤ (binomialSeries ℝ (1 / 2 : ℝ)).radius := by
    refine FormalMultilinearSeries.le_radius_of_bound _ C fun m => ?_
    calc ‖binomialSeries ℝ (1 / 2 : ℝ) m‖ * (‖η‖₊ : ℝ) ^ m = |bornTerm η m| := by
          rw [binomialSeries, FormalMultilinearSeries.ofScalars_norm, bornTerm, abs_mul, abs_pow,
            coe_nnNorm]
          simp only [Real.norm_eq_abs]
      _ ≤ C := hC ⟨m, rfl⟩
  rw [binomialSeries_radius_eq_one] at hrad
  · have : ‖η‖₊ ≤ 1 := by exact_mod_cast hrad
    have : |η| ≤ 1 := by rw [← Real.norm_eq_abs, ← coe_nnNorm]; exact_mod_cast this
    linarith
  · intro k hk
    have h2 : ((2 * k : ℕ) : ℝ) = 1 := by push_cast; linarith
    norm_cast at h2
    omega

/-- Witness: for every admissible stack whose top index has `n₁² > 2`, stripping recovers the
stack exactly while the Born series of its top impedance diverges. -/
theorem stripping_succeeds_born_diverges {s : List Layer} (h : Admissible s)
    (hn : 2 < topIndex s ^ 2) :
    reflStrip s.length (fun κ => reflOf (I * κ) (transfer (I * κ) s)) = s ∧
      Tendsto (fun κ => -admY κ s) atTop (𝓝 (topIndex s)) ∧
      topIndex s = (1 + (topIndex s ^ 2 - 1)) ^ (1 / 2 : ℝ) ∧
      ¬ Summable (bornTerm (topIndex s ^ 2 - 1)) := by
  have hpos := topIndex_pos h.positive
  refine ⟨reflStrip_refl h le_rfl, tendsto_topIndex h, ?_, not_summable_bornTerm ?_⟩
  · rw [← Real.sqrt_eq_rpow, add_sub_cancel, Real.sqrt_sq hpos.le]
  · rw [abs_of_pos (by linarith)]; linarith

/-- Concrete witness: one layer of index `2` (contrast `η = 3`) and any thickness. -/
theorem stripping_succeeds_born_diverges_two {d : ℝ} (hd : 0 < d) :
    Admissible [((2 : ℝ), d)] ∧
      reflStrip 1 (fun κ => reflOf (I * κ) (transfer (I * κ) [((2 : ℝ), d)])) = [(2, d)] ∧
      ¬ Summable (bornTerm 3) := by
  have h : Admissible [((2 : ℝ), d)] := ⟨two_pos, hd, by norm_num [topIndex], trivial⟩
  obtain ⟨h1, -, -, h4⟩ := stripping_succeeds_born_diverges h (by norm_num [topIndex])
  exact ⟨h, h1, by norm_num [topIndex] at h4; exact h4⟩

/-! ### The layer matrix propagates solutions of `u'' + k² n² u = 0` -/

/-- Field in a homogeneous layer of index `n`: `u(x) = cos(k n x) A + sin(k n x)/(k n) B`. -/
noncomputable def layerField (k : ℂ) (n : ℝ) (A B : ℂ) (x : ℝ) : ℂ :=
  Complex.cos (k * n * x) * A + Complex.sin (k * n * x) / (k * n) * B

/-- Its derivative `u'(x)`. -/
noncomputable def layerDeriv (k : ℂ) (n : ℝ) (A B : ℂ) (x : ℝ) : ℂ :=
  -(k * n) * Complex.sin (k * n * x) * A + Complex.cos (k * n * x) * B

/-- `u' = layerDeriv`. -/
theorem hasDerivAt_layerField {k : ℂ} (hk : k ≠ 0) {n : ℝ} (hn : n ≠ 0) (A B : ℂ) (x : ℝ) :
    HasDerivAt (layerField k n A B) (layerDeriv k n A B x) x := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hlin : HasDerivAt (fun z : ℂ => k * n * z) (k * n) (x : ℂ) := by
    simpa using (hasDerivAt_id (x : ℂ)).const_mul (k * n)
  have hc := ((hlin.ccos.mul_const A).add ((hlin.csin.div_const (k * n)).mul_const B)).comp_ofReal
  refine hc.congr_deriv ?_
  unfold layerDeriv
  field_simp

/-- `u'' = -(k n)² u`: the layer field solves the Helmholtz equation. -/
theorem hasDerivAt_layerDeriv {k : ℂ} (hk : k ≠ 0) {n : ℝ} (hn : n ≠ 0) (A B : ℂ) (x : ℝ) :
    HasDerivAt (layerDeriv k n A B) (-(k * n) ^ 2 * layerField k n A B x) x := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hlin : HasDerivAt (fun z : ℂ => k * n * z) (k * n) (x : ℂ) := by
    simpa using (hasDerivAt_id (x : ℂ)).const_mul (k * n)
  have hc := (((hlin.csin.const_mul (-(k * n))).mul_const A).add
    (hlin.ccos.mul_const B)).comp_ofReal
  refine hc.congr_deriv ?_
  unfold layerField
  field_simp
  ring

/-- The layer matrix maps the Cauchy data `(u(0), u'(0))` to `(u(d), u'(d))`. -/
theorem layerMatrix_mulVec (k : ℂ) (l : Layer) (A B : ℂ) :
    layerMatrix k l *ᵥ ![A, B] = ![layerField k l.1 A B l.2, layerDeriv k l.1 A B l.2] := by
  ext i; fin_cases i <;>
    simp [layerMatrix, layerField, layerDeriv, mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Initial Cauchy data `(u(0), u'(0)) = (A, B)`. -/
theorem layerField_zero (k : ℂ) (n : ℝ) (A B : ℂ) :
    layerField k n A B 0 = A ∧ layerDeriv k n A B 0 = B := by
  simp [layerField, layerDeriv]

end MathlibExt.Analysis.Scattering.LayeredSlabReflectivityTomography1D
