/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.Order.Chebyshev
public import MathlibExt.Probability.Quantile

/-!
# Optimal-Transport (Wasserstein-2) Misfit for Full-Waveform Inversion in 3D

Full-waveform inversion (FWI) fits a model to recorded traces by minimising a data misfit. The
classical `L²` misfit of oscillatory traces suffers from *cycle skipping*: as a function of a
time shift `τ` it is not convex, and its descent direction points away from the true shift as
soon as the initial shift exceeds half a period. The quadratic Wasserstein misfit `W₂²` instead
compares traces as *distributions* through their quantile functions, and is exactly convex in
`τ` with a single global basin.

## Normalisation (signals are not densities)

A trace is turned into a probability distribution before it is compared. This module works with
two exact models of that normalised object and states the shift `τ` as a translation of it:

* **Discrete (empirical) model.** The normalised trace is the uniform measure on `n` atoms
  `x : Fin n → ℝ` (for example equal-mass quantile points of the positive part, the square or
  the exponential of the trace). A time shift by `τ` moves every atom by `τ`.
* **Continuous model.** The normalised trace is a probability measure `μ` on `ℝ`, its quantile
  function is `ProbabilityTheory.cdfQuantile μ`, and a time shift is `μ.map (· + τ)`.

## Main results

1. **Discrete optimal transport and the quantile formula (`Section 1`).**
   `w2sq x y` is the minimum over all permutations `σ` of the matching cost
   `(1/n) ∑ (x i - y (σ i))²` (optimal transport between uniform empirical measures).
   `w2sq_eq_sorted` proves that for sorted atoms the identity matching is optimal
   (rearrangement inequality), and `w2sq_eq_quantile` gives the quantile formula for arbitrary
   atoms: `W₂² = (1/n) ∑ (x_(i) - y_(i))²` with order statistics `x_(i)`, `y_(i)`.
2. **Exact convexity in the shift (`Section 2`).** `w2sq_shift` proves, for all atoms,
   `W₂²(x + τ, y) = W₂²(x, y) + 2 τ (x̄ - ȳ) + τ²`; hence `w2sq_shift_misfit`
   `W₂²(x + τ, x + τ₀) = (τ - τ₀)²`, strict convexity, the unique critical point `τ = τ₀`, and
   global linear convergence of gradient descent from every start (`gdIter_tendsto`).
3. **Quantile gradient (`Section 3`).** The derivative of the sorted matching cost in one atom
   is the adjoint source `2 (x_i - y_i) / n` (`hasDerivAt_sortedCost_update`).
4. **Continuous quantile `W₂` (`Section 4`).** `w2QuantileSq μ ν = ∫₀¹ (Q_μ - Q_ν)²`;
   quantiles of a shifted measure are shifted (`cdfQuantile_map_add`), so
   `w2QuantileSq (μ.map (· + τ)) (μ.map (· + τ₀)) = (τ - τ₀)²`; and the quantile coupling is a
   genuine transport plan with marginals `μ`, `ν` whose cost is `w2QuantileSq μ ν`.
5. **`L²` cycle skipping (`Section 5`).** For the cosine trace,
   `∫₀^{2π/ω} (cos(ω(t - τ)) - cos(ω t))² dt = (2π/ω)(1 - cos(ω τ))` (`l2ShiftMisfit_eq`): not
   convex on `[0, 2π/ω]`, zero again at the wrong shift `2π/ω`, and its derivative
   `2π sin(ω τ)` is negative on `(π/ω, 2π/ω)`, so descent moves away from the true shift `0`.
6. **3D model space (`Section 6`).** With linearised travel-time shifts `τ_r(θ) = ⟪g_r, θ⟫` for
   a model parameter `θ ∈ ℝ³` and receivers `r`, the multi-receiver `W₂` misfit equals
   `∑_r ⟪g_r, θ - θ₀⟫²`: convex, and zero only at `θ₀` when the `g_r` span `ℝ³`. The `L²`
   misfit has a spurious zero at `θ₀ + (2π/ω) g / ‖g‖²` where `W₂` stays positive.

## Not attacked

Optimality of the quantile coupling among *all* couplings of two continuous measures (only the
discrete case is proved, and the continuous coupling is shown admissible); nonlinear
(non-shift) waveform perturbations; the adjoint-state wave-equation gradient.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D

open Finset Real MeasureTheory Set Filter
open ProbabilityTheory (cdf cdfQuantile)
open scoped Topology RealInnerProductSpace

/-! ## Section 1: Discrete optimal transport and the quantile formula -/

section Discrete

variable {n : ℕ}

/-- **Matching cost.** For atoms `x y : Fin n → ℝ` and a matching `σ`, the transport cost
$\frac1n \sum_i (x_i - y_{\sigma(i)})^2$ of the uniform empirical measures. -/
noncomputable def matchCost (x y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  (∑ i, (x i - y (σ i)) ^ 2) / n

/-- **Discrete quadratic Wasserstein distance (squared).** The minimum over all matchings `σ`
of `matchCost x y σ`: optimal transport between the uniform measures on the atoms `x` and `y`. -/
noncomputable def w2sq (x y : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (matchCost x y)

/-- **Mean of the atoms.** -/
noncomputable def mean (x : Fin n → ℝ) : ℝ := (∑ i, x i) / n

/-- **Shifted atoms.** The atoms of a trace delayed by `τ`. -/
def shiftAtoms (x : Fin n → ℝ) (τ : ℝ) : Fin n → ℝ := fun i => x i + τ

/-- **Order statistics.** The atoms sorted increasingly. -/
noncomputable def sortedAtoms (x : Fin n → ℝ) : Fin n → ℝ := x ∘ Tuple.sort x

theorem w2sq_le_matchCost (x y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    w2sq x y ≤ matchCost x y σ :=
  Finset.inf'_le _ (Finset.mem_univ σ)

theorem exists_matchCost_eq_w2sq (x y : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), matchCost x y σ = w2sq x y := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (matchCost x y)
  exact ⟨σ, hσ.symm⟩

theorem matchCost_nonneg (x y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    0 ≤ matchCost x y σ :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg n)

theorem w2sq_nonneg (x y : Fin n → ℝ) : 0 ≤ w2sq x y := by
  obtain ⟨σ, hσ⟩ := exists_matchCost_eq_w2sq x y
  rw [← hσ]
  exact matchCost_nonneg x y σ

theorem w2sq_self (x : Fin n → ℝ) : w2sq x x = 0 := by
  refine le_antisymm ?_ (w2sq_nonneg x x)
  calc w2sq x x ≤ matchCost x x 1 := w2sq_le_matchCost x x 1
    _ = 0 := by simp [matchCost]

/-- **Rearrangement.** For increasingly sorted atoms, the identity matching is optimal. -/
theorem matchCost_one_le_of_monotone {x y : Fin n → ℝ} (hx : Monotone x) (hy : Monotone y)
    (σ : Equiv.Perm (Fin n)) : matchCost x y 1 ≤ matchCost x y σ := by
  unfold matchCost
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  have hre : ∑ i, x i * y (σ i) ≤ ∑ i, x i * y i :=
    (hx.monovary hy).sum_mul_comp_perm_le_sum_mul
  have hsq : ∑ i, y (σ i) ^ 2 = ∑ i, y i ^ 2 := Equiv.sum_comp σ (fun i => y i ^ 2)
  have e1 : ∑ i, (x i - y ((1 : Equiv.Perm (Fin n)) i)) ^ 2
      = ∑ i, x i ^ 2 + ∑ i, y i ^ 2 - 2 * ∑ i, x i * y i := by
    simp only [Equiv.Perm.one_apply, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum]
    ring_nf
  have e2 : ∑ i, (x i - y (σ i)) ^ 2
      = ∑ i, x i ^ 2 + ∑ i, y (σ i) ^ 2 - 2 * ∑ i, x i * y (σ i) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    ring_nf
  rw [e1, e2, hsq]
  linarith

/-- **Discrete quantile formula, sorted atoms.** -/
theorem w2sq_eq_sorted {x y : Fin n → ℝ} (hx : Monotone x) (hy : Monotone y) :
    w2sq x y = (∑ i, (x i - y i) ^ 2) / n := by
  have h1 : matchCost x y 1 = (∑ i, (x i - y i) ^ 2) / n := by simp [matchCost]
  refine le_antisymm (h1 ▸ w2sq_le_matchCost x y 1) ?_
  rw [← h1]
  exact Finset.le_inf' _ _ fun σ _ => matchCost_one_le_of_monotone hx hy σ

/-- Relabelling the first family of atoms does not change the optimal cost. -/
theorem w2sq_comp_perm_left (x y : Fin n → ℝ) (p : Equiv.Perm (Fin n)) :
    w2sq (x ∘ p) y = w2sq x y := by
  have key : ∀ σ : Equiv.Perm (Fin n), matchCost (x ∘ p) y σ = matchCost x y (σ * p⁻¹) := by
    intro σ
    unfold matchCost
    congr 1
    rw [← Equiv.sum_comp p (fun j => (x j - y ((σ * p⁻¹) j)) ^ 2)]
    simp
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := exists_matchCost_eq_w2sq x y
    calc w2sq (x ∘ p) y ≤ matchCost (x ∘ p) y (σ * p) := w2sq_le_matchCost _ _ _
      _ = matchCost x y σ := by rw [key]; simp
      _ = w2sq x y := hσ
  · obtain ⟨σ, hσ⟩ := exists_matchCost_eq_w2sq (x ∘ p) y
    calc w2sq x y ≤ matchCost x y (σ * p⁻¹) := w2sq_le_matchCost _ _ _
      _ = w2sq (x ∘ p) y := by rw [← key, hσ]

/-- Relabelling the second family of atoms does not change the optimal cost. -/
theorem w2sq_comp_perm_right (x y : Fin n → ℝ) (p : Equiv.Perm (Fin n)) :
    w2sq x (y ∘ p) = w2sq x y := by
  have key : ∀ σ : Equiv.Perm (Fin n), matchCost x (y ∘ p) σ = matchCost x y (p * σ) := by
    intro σ
    simp [matchCost]
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := exists_matchCost_eq_w2sq x y
    calc w2sq x (y ∘ p) ≤ matchCost x (y ∘ p) (p⁻¹ * σ) := w2sq_le_matchCost _ _ _
      _ = matchCost x y σ := by rw [key]; simp
      _ = w2sq x y := hσ
  · obtain ⟨σ, hσ⟩ := exists_matchCost_eq_w2sq x (y ∘ p)
    calc w2sq x y ≤ matchCost x y (p * σ) := w2sq_le_matchCost _ _ _
      _ = w2sq x (y ∘ p) := by rw [← key, hσ]

theorem sortedAtoms_monotone (x : Fin n → ℝ) : Monotone (sortedAtoms x) :=
  Tuple.monotone_sort x

/-- **Discrete quantile formula.** For arbitrary atoms, the optimal transport cost is the mean
squared difference of the order statistics (the quantile functions of the empirical measures). -/
theorem w2sq_eq_quantile (x y : Fin n → ℝ) :
    w2sq x y = (∑ i, (sortedAtoms x i - sortedAtoms y i) ^ 2) / n := by
  rw [← w2sq_eq_sorted (sortedAtoms_monotone x) (sortedAtoms_monotone y), sortedAtoms,
    sortedAtoms, w2sq_comp_perm_left, w2sq_comp_perm_right]

end Discrete

/-! ## Section 2: Exact convexity in the shift and the global basin -/

section Shift

variable {n : ℕ}

theorem matchCost_shift (hn : 0 < n) (x y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (τ : ℝ) :
    matchCost (shiftAtoms x τ) y σ = matchCost x y σ + 2 * τ * (mean x - mean y) + τ ^ 2 := by
  have hy : ∑ i, y (σ i) = ∑ i, y i := Equiv.sum_comp σ y
  have hpt : ∀ i, (x i + τ - y (σ i)) ^ 2
      = (x i - y (σ i)) ^ 2 + 2 * τ * x i - 2 * τ * y (σ i) + τ ^ 2 := fun i => by ring
  have hnr : (n : ℝ) ≠ 0 := by positivity
  simp only [matchCost, mean, shiftAtoms, hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hy, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- **Shift identity.** For all atoms, delaying `x` by `τ` changes the squared Wasserstein
distance by the exact quadratic `2 τ (x̄ - ȳ) + τ²`. -/
theorem w2sq_shift (hn : 0 < n) (x y : Fin n → ℝ) (τ : ℝ) :
    w2sq (shiftAtoms x τ) y = w2sq x y + 2 * τ * (mean x - mean y) + τ ^ 2 := by
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := exists_matchCost_eq_w2sq x y
    calc w2sq (shiftAtoms x τ) y ≤ matchCost (shiftAtoms x τ) y σ := w2sq_le_matchCost _ _ _
      _ = _ := by rw [matchCost_shift hn, hσ]
  · obtain ⟨σ, hσ⟩ := exists_matchCost_eq_w2sq (shiftAtoms x τ) y
    have h := w2sq_le_matchCost x y σ
    rw [← hσ, matchCost_shift hn]
    linarith

theorem w2sq_shift_self (hn : 0 < n) (x : Fin n → ℝ) (τ : ℝ) :
    w2sq (shiftAtoms x τ) x = τ ^ 2 := by
  rw [w2sq_shift hn, w2sq_self]
  ring

/-- **The `W₂` shift misfit is exactly quadratic.** Observed trace = true trace delayed by
`τ₀`; predicted trace delayed by `τ`: `W₂² = (τ - τ₀)²`. -/
theorem w2sq_shift_misfit (hn : 0 < n) (x : Fin n → ℝ) (τ τ₀ : ℝ) :
    w2sq (shiftAtoms x τ) (shiftAtoms x τ₀) = (τ - τ₀) ^ 2 := by
  have h : shiftAtoms x τ = shiftAtoms (shiftAtoms x τ₀) (τ - τ₀) := by
    funext i
    simp only [shiftAtoms]
    ring
  rw [h, w2sq_shift_self hn]

/-- **Convexity in the shift**, for arbitrary observed atoms `y`. -/
theorem strictConvexOn_w2sq_shift (hn : 0 < n) (x y : Fin n → ℝ) :
    StrictConvexOn ℝ univ (fun τ => w2sq (shiftAtoms x τ) y) := by
  set c := mean x - mean y
  have hf : (fun τ => w2sq (shiftAtoms x τ) y)
      = (fun τ => (τ + c) ^ 2) + fun _ => w2sq x y - c ^ 2 := by
    funext τ
    simp only [Pi.add_apply, w2sq_shift hn]
    ring
  rw [hf]
  refine StrictConvexOn.add_const ?_ _
  have h := ((Even.strictConvexOn_pow (n := 2) even_two two_ne_zero).translate_right c)
  simpa [Function.comp_def, add_comm] using h

theorem w2sq_shift_misfit_eq_zero_iff (hn : 0 < n) (x : Fin n → ℝ) (τ τ₀ : ℝ) :
    w2sq (shiftAtoms x τ) (shiftAtoms x τ₀) = 0 ↔ τ = τ₀ := by
  rw [w2sq_shift_misfit hn, sq_eq_zero_iff, sub_eq_zero]

/-- **Quantile-misfit gradient in the shift.** -/
theorem hasDerivAt_w2sq_shift_misfit (hn : 0 < n) (x : Fin n → ℝ) (τ τ₀ : ℝ) :
    HasDerivAt (fun s => w2sq (shiftAtoms x s) (shiftAtoms x τ₀)) (2 * (τ - τ₀)) τ := by
  have h : (fun s => w2sq (shiftAtoms x s) (shiftAtoms x τ₀)) = fun s => (s - τ₀) ^ 2 := by
    funext s
    exact w2sq_shift_misfit hn x s τ₀
  rw [h]
  convert ((hasDerivAt_id τ).sub_const τ₀).pow 2 using 1
  · funext s
    simp
  · simp

/-- **Single global basin.** The only critical point of the `W₂` shift misfit is the true
shift. -/
theorem w2_critical_iff (hn : 0 < n) (x : Fin n → ℝ) (τ τ₀ : ℝ) :
    deriv (fun s => w2sq (shiftAtoms x s) (shiftAtoms x τ₀)) τ = 0 ↔ τ = τ₀ := by
  rw [(hasDerivAt_w2sq_shift_misfit hn x τ τ₀).deriv]
  constructor
  · intro h
    linarith
  · intro h
    rw [h]
    ring

/-- Gradient descent on the `W₂` shift misfit with step `η`. -/
def gdIter (τ₀ η τi : ℝ) : ℕ → ℝ
  | 0 => τi
  | k + 1 => gdIter τ₀ η τi k - η * (2 * (gdIter τ₀ η τi k - τ₀))

theorem gdIter_sub (τ₀ η τi : ℝ) (k : ℕ) :
    gdIter τ₀ η τi k - τ₀ = (1 - 2 * η) ^ k * (τi - τ₀) := by
  induction k with
  | zero => simp [gdIter]
  | succ k ih =>
    simp only [gdIter, pow_succ]
    rw [show gdIter τ₀ η τi k - η * (2 * (gdIter τ₀ η τi k - τ₀)) - τ₀
        = (1 - 2 * η) * (gdIter τ₀ η τi k - τ₀) by ring, ih]
    ring

/-- **Global convergence from every start.** For any step `0 < η < 1` and ANY initial shift,
gradient descent on the `W₂` misfit converges to the true shift (no cycle skipping). -/
theorem gdIter_tendsto (τ₀ τi : ℝ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    Tendsto (gdIter τ₀ η τi) atTop (𝓝 τ₀) := by
  have habs : |1 - 2 * η| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have h := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).mul_const (τi - τ₀)).add_const τ₀
  simp only [zero_mul, zero_add] at h
  refine h.congr fun k => ?_
  have := gdIter_sub τ₀ η τi k
  linarith

end Shift

/-! ## Section 3: The quantile (adjoint-source) gradient -/

section Gradient

variable {n : ℕ}

/-- **Sorted (quantile) matching cost.** `(1/n) ∑ (x i - y i)²`, the `W₂²` of sorted atoms. -/
noncomputable def sortedCost (x y : Fin n → ℝ) : ℝ := (∑ i, (x i - y i) ^ 2) / n

theorem w2sq_eq_sortedCost {x y : Fin n → ℝ} (hx : Monotone x) (hy : Monotone y) :
    w2sq x y = sortedCost x y :=
  w2sq_eq_sorted hx hy

/-- **Adjoint source.** Moving the single atom `x i` changes the quantile cost at rate
`2 (x i - y i) / n`. -/
theorem hasDerivAt_sortedCost_update (x y : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun s => sortedCost (Function.update x i s) y) (2 * (x i - y i) / n) (x i) := by
  classical
  set C := ∑ j ∈ Finset.univ \ {i}, (x j - y j) ^ 2
  have h : (fun s => sortedCost (Function.update x i s) y) = fun s => ((s - y i) ^ 2 + C) / n := by
    funext s
    have hu : ∀ j, (Function.update x i s j - y j) ^ 2
        = Function.update (fun j => (x j - y j) ^ 2) i ((s - y i) ^ 2) j := by
      intro j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Function.update_of_ne hj]
    simp only [sortedCost, hu]
    rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
  rw [h]
  have h1 := ((((hasDerivAt_id (x i)).sub_const (y i)).pow 2).add_const C).div_const (n : ℝ)
  convert h1 using 1
  · funext s
    simp
  · simp

end Gradient

/-! ## Section 4: Continuous quantile `W₂` -/

section Continuous

/-- **Quantile form of `W₂²`.** `∫₀¹ (Q_μ(u) - Q_ν(u))² du`. -/
noncomputable def w2QuantileSq (μ ν : Measure ℝ) : ℝ :=
  ∫ u in Ioo (0 : ℝ) 1, (cdfQuantile μ u - cdfQuantile ν u) ^ 2

theorem cdf_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (τ x : ℝ) :
    cdf (μ.map (· + τ)) x = cdf μ (x - τ) := by
  have hm : Measurable (fun y : ℝ => y + τ) := measurable_add_const τ
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real,
    map_measureReal_apply hm measurableSet_Iic]
  congr 1
  ext y
  simp [le_sub_iff_add_le]

/-- **Quantiles of a shifted distribution are shifted.** -/
theorem cdfQuantile_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (τ : ℝ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : cdfQuantile (μ.map (· + τ)) u = cdfQuantile μ u + τ := by
  have key : ∀ z : ℝ, cdfQuantile (μ.map (· + τ)) u ≤ z ↔ cdfQuantile μ u + τ ≤ z := by
    intro z
    rw [ProbabilityTheory.cdfQuantile_le_iff _ hu, cdf_map_add,
      ← ProbabilityTheory.cdfQuantile_le_iff _ hu, le_sub_iff_add_le]
  exact le_antisymm ((key _).2 le_rfl) ((key _).1 le_rfl)

/-- **Continuous `W₂` shift misfit is exactly quadratic.** -/
theorem w2QuantileSq_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (τ τ₀ : ℝ) :
    w2QuantileSq (μ.map (· + τ)) (μ.map (· + τ₀)) = (τ - τ₀) ^ 2 := by
  unfold w2QuantileSq
  rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (τ - τ₀) ^ 2) fun u hu => by
    simp only
    rw [cdfQuantile_map_add μ τ hu, cdfQuantile_map_add μ τ₀ hu]
    ring]
  simp [Real.volume_real_Ioo]

/-- **Shifted copy against the original.** -/
theorem w2QuantileSq_map_add_self (μ : Measure ℝ) [IsProbabilityMeasure μ] (τ : ℝ) :
    w2QuantileSq (μ.map (· + τ)) μ = τ ^ 2 := by
  unfold w2QuantileSq
  rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ => τ ^ 2) fun u hu => by
    simp only
    rw [cdfQuantile_map_add μ τ hu]
    ring]
  simp [Real.volume_real_Ioo]

/-- **Quantile coupling.** The joint law of `(Q_μ(U), Q_ν(U))` for `U` uniform on `[0, 1]`. -/
noncomputable def quantileCoupling (μ ν : Measure ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Icc (0 : ℝ) 1)).map fun u => (cdfQuantile μ u, cdfQuantile ν u)

theorem measurable_quantilePair (μ ν : Measure ℝ) :
    Measurable fun u : ℝ => (cdfQuantile μ u, cdfQuantile ν u) :=
  (ProbabilityTheory.measurable_cdfQuantile μ).prodMk (ProbabilityTheory.measurable_cdfQuantile ν)

/-- **First marginal of the quantile coupling.** -/
theorem quantileCoupling_fst (μ ν : Measure ℝ) [IsProbabilityMeasure μ] :
    (quantileCoupling μ ν).map Prod.fst = μ := by
  rw [quantileCoupling, Measure.map_map measurable_fst (measurable_quantilePair μ ν)]
  exact ProbabilityTheory.map_cdfQuantile_restrict_Icc μ

/-- **Second marginal of the quantile coupling.** -/
theorem quantileCoupling_snd (μ ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (quantileCoupling μ ν).map Prod.snd = ν := by
  rw [quantileCoupling, Measure.map_map measurable_snd (measurable_quantilePair μ ν)]
  exact ProbabilityTheory.map_cdfQuantile_restrict_Icc ν

/-- **The quantile formula is the cost of an admissible transport plan.** -/
theorem integral_quantileCoupling (μ ν : Measure ℝ) :
    ∫ p, (p.1 - p.2) ^ 2 ∂(quantileCoupling μ ν) = w2QuantileSq μ ν := by
  rw [quantileCoupling, integral_map (measurable_quantilePair μ ν).aemeasurable
    (by fun_prop), w2QuantileSq, integral_Icc_eq_integral_Ioo]

end Continuous

/-! ## Section 5: `L²` cycle skipping for an oscillatory trace -/

section CycleSkipping

/-- **`L²` shift misfit of a cosine trace** over one period `[0, 2π/ω]`. -/
noncomputable def l2ShiftMisfit (ω τ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(2 * π / ω), (cos (ω * (t - τ)) - cos (ω * t)) ^ 2

theorem l2_integrand_eq (ω τ t : ℝ) :
    (cos (ω * (t - τ)) - cos (ω * t)) ^ 2
      = 1 - cos (ω * τ) + cos (2 * ω * t - 2 * ω * τ) / 2 + cos (2 * ω * t) / 2
        - cos (2 * ω * t - ω * τ) := by
  have h1 : ω * (t - τ) = ω * t - ω * τ := by ring
  have h2 : 2 * ω * t - 2 * ω * τ = 2 * (ω * t - ω * τ) := by ring
  have h3 : 2 * ω * t = 2 * (ω * t) := by ring
  rw [h1, h2, h3, cos_two_mul (ω * t - ω * τ), cos_two_mul (ω * t), cos_sub (2 * (ω * t)),
    cos_two_mul, sin_two_mul, cos_sub]
  ring

/-- **Closed form of the `L²` shift misfit:** `(2π/ω)(1 - cos(ωτ))`. -/
theorem l2ShiftMisfit_eq {ω : ℝ} (hω : 0 < ω) (τ : ℝ) :
    l2ShiftMisfit ω τ = 2 * π / ω * (1 - cos (ω * τ)) := by
  set F : ℝ → ℝ := fun t => (1 - cos (ω * τ)) * t + sin (2 * ω * t - 2 * ω * τ) / (4 * ω)
    + sin (2 * ω * t) / (4 * ω) - sin (2 * ω * t - ω * τ) / (2 * ω) with hF
  have hω0 : ω ≠ 0 := hω.ne'
  have hderiv : ∀ t, HasDerivAt F ((cos (ω * (t - τ)) - cos (ω * t)) ^ 2) t := by
    intro t
    rw [l2_integrand_eq]
    have hl : ∀ a b : ℝ, HasDerivAt (fun t => a * t - b) a t := fun a b => by
      simpa using ((hasDerivAt_id t).const_mul a).sub_const b
    have e1 := ((hasDerivAt_id t).const_mul (1 - cos (ω * τ)))
    have e2 := ((hl (2 * ω) (2 * ω * τ)).sin).div_const (4 * ω)
    have e3 := ((hl (2 * ω) 0).sin).div_const (4 * ω)
    have e4 := ((hl (2 * ω) (ω * τ)).sin).div_const (2 * ω)
    convert ((e1.add e2).add e3).sub e4 using 1
    · funext s
      simp [hF]
    · simp only [sub_zero, mul_one]
      field_simp
      ring
  have hcont : Continuous fun t => (cos (ω * (t - τ)) - cos (ω * t)) ^ 2 := by fun_prop
  rw [l2ShiftMisfit, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable _ _)]
  have q : ∀ c : ℝ, sin (2 * ω * (2 * π / ω) - c) = sin (-c) := fun c => by
    rw [show 2 * ω * (2 * π / ω) - c = -c + ((2 : ℤ) : ℝ) * (2 * π) by field_simp; push_cast; ring,
      sin_add_int_mul_two_pi]
  have q0 : sin (2 * ω * (2 * π / ω)) = 0 := by
    simpa using q 0
  simp only [hF]
  rw [q, q, q0]
  simp only [mul_zero, zero_sub, sin_neg, sin_zero, zero_div, add_zero]
  field_simp
  ring

theorem l2ShiftMisfit_nonneg {ω : ℝ} (hω : 0 < ω) (τ : ℝ) : 0 ≤ l2ShiftMisfit ω τ := by
  rw [l2ShiftMisfit_eq hω]
  have := cos_le_one (ω * τ)
  have : 0 < 2 * π / ω := by positivity
  nlinarith

/-- **Spurious zero.** The `L²` misfit vanishes again at the wrong shift `2π/ω`. -/
theorem l2ShiftMisfit_period {ω : ℝ} (hω : 0 < ω) : l2ShiftMisfit ω (2 * π / ω) = 0 := by
  rw [l2ShiftMisfit_eq hω, show ω * (2 * π / ω) = 2 * π by field_simp, cos_two_pi]
  ring

theorem l2ShiftMisfit_half_period {ω : ℝ} (hω : 0 < ω) :
    l2ShiftMisfit ω (π / ω) = 2 * (2 * π / ω) := by
  rw [l2ShiftMisfit_eq hω, show ω * (π / ω) = π by field_simp, cos_pi]
  ring

/-- **Non-convexity (cycle skipping).** The `L²` shift misfit is not convex on one period. -/
theorem not_convexOn_l2ShiftMisfit {ω : ℝ} (hω : 0 < ω) :
    ¬ ConvexOn ℝ (Icc 0 (2 * π / ω)) (l2ShiftMisfit ω) := by
  intro h
  have hp : 0 < 2 * π / ω := by positivity
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * π / ω) := ⟨le_rfl, hp.le⟩
  have h1 : 2 * π / ω ∈ Icc 0 (2 * π / ω) := ⟨hp.le, le_rfl⟩
  have hc := h.2 h0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmid : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (2 * π / ω) = π / ω := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [hmid, l2ShiftMisfit_half_period hω, l2ShiftMisfit_period hω,
    show l2ShiftMisfit ω 0 = 0 by rw [l2ShiftMisfit_eq hω]; simp] at hc
  simp only [smul_eq_mul, mul_zero, add_zero] at hc
  linarith

/-- **`L²` gradient.** `d/dτ (2π/ω)(1 - cos(ωτ)) = 2π sin(ωτ)`. -/
theorem hasDerivAt_l2ShiftMisfit {ω : ℝ} (hω : 0 < ω) (τ : ℝ) :
    HasDerivAt (l2ShiftMisfit ω) (2 * π * sin (ω * τ)) τ := by
  have h : l2ShiftMisfit ω = fun s => 2 * π / ω * (1 - cos (ω * s)) := by
    funext s
    exact l2ShiftMisfit_eq hω s
  rw [h]
  have := (((hasDerivAt_id τ).const_mul ω).cos.const_sub 1).const_mul (2 * π / ω)
  convert this using 1
  · funext s
    simp
  · simp only [id, mul_one]
    field_simp

/-- **Cycle skipping.** Beyond half a period, the `L²` gradient is negative, so a descent step
increases `τ`, moving away from the true shift `0` toward the spurious zero `2π/ω`. -/
theorem l2_gradient_neg_of_mem {ω : ℝ} (hω : 0 < ω) {τ : ℝ} (hτ : τ ∈ Ioo (π / ω) (2 * π / ω)) :
    deriv (l2ShiftMisfit ω) τ < 0 := by
  rw [(hasDerivAt_l2ShiftMisfit hω τ).deriv]
  have h1 : π < ω * τ := by
    have := hτ.1
    rw [div_lt_iff₀ hω] at this
    linarith
  have h2 : ω * τ < 2 * π := by
    have := hτ.2
    rw [lt_div_iff₀ hω] at this
    linarith
  have hs : sin (ω * τ) < 0 := by
    have hp : 0 < sin (ω * τ - π) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [sin_sub_pi] at hp
    linarith
  have := pi_pos
  nlinarith

/-- **`W₂` versus `L²` at the spurious shift.** At `τ = 2π/ω` the `L²` misfit is zero while
the `W₂` misfit equals `(2π/ω)² > 0`; the `W₂` gradient `2τ` points back to `0`. -/
theorem w2_vs_l2_at_period {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) {ω : ℝ} (hω : 0 < ω) :
    l2ShiftMisfit ω (2 * π / ω) = 0 ∧
      w2sq (shiftAtoms x (2 * π / ω)) x = (2 * π / ω) ^ 2 ∧
      0 < w2sq (shiftAtoms x (2 * π / ω)) x :=
  ⟨l2ShiftMisfit_period hω, w2sq_shift_self hn x _, by
    rw [w2sq_shift_self hn]
    positivity⟩

end CycleSkipping

/-! ## Section 6: 3D model space with linearised travel-time shifts -/

section ThreeD

/-- Euclidean model space `ℝ³` (for example a source-location or slowness-anomaly parameter). -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

variable {n m : ℕ}

/-- **Multi-receiver `W₂` misfit.** Receiver `r` records atoms `x r` delayed by the linearised
travel time `⟪g r, θ⟫`; the observed data come from the true model `θ₀`. -/
noncomputable def w2Misfit3D (x : Fin m → Fin n → ℝ) (g : Fin m → R3) (θ θ₀ : R3) : ℝ :=
  ∑ r, w2sq (shiftAtoms (x r) ⟪g r, θ⟫) (shiftAtoms (x r) ⟪g r, θ₀⟫)

theorem w2Misfit3D_eq (hn : 0 < n) (x : Fin m → Fin n → ℝ) (g : Fin m → R3) (θ θ₀ : R3) :
    w2Misfit3D x g θ θ₀ = ∑ r, ⟪g r, θ - θ₀⟫ ^ 2 := by
  unfold w2Misfit3D
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [w2sq_shift_misfit hn, inner_sub_right]

/-- **Convexity of the 3D `W₂` misfit** in the model parameter. -/
theorem convexOn_w2Misfit3D (hn : 0 < n) (x : Fin m → Fin n → ℝ) (g : Fin m → R3) (θ₀ : R3) :
    ConvexOn ℝ univ (fun θ => w2Misfit3D x g θ θ₀) := by
  have hf : (fun θ => w2Misfit3D x g θ θ₀) = fun θ => ∑ r, (⟪g r, θ⟫ - ⟪g r, θ₀⟫) ^ 2 := by
    funext θ
    rw [w2Misfit3D_eq hn]
    simp [inner_sub_right]
  rw [hf]
  have hterm : ∀ r : Fin m, ConvexOn ℝ univ (fun θ : R3 => (⟪g r, θ⟫ - ⟪g r, θ₀⟫) ^ 2) := by
    intro r
    have hsq : ConvexOn ℝ univ (fun s : ℝ => (s - ⟪g r, θ₀⟫) ^ 2) := by
      have h := (Even.convexOn_pow (𝕜 := ℝ) (n := 2) even_two).translate_right (-⟪g r, θ₀⟫)
      simpa [Function.comp_def, neg_add_eq_sub] using h
    have h := hsq.comp_linearMap (innerₛₗ ℝ (g r))
    simpa [Function.comp_def] using h
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simpa using (convexOn_const (0 : ℝ) convex_univ)
  | insert a s ha ih =>
    have hsum : (fun θ : R3 => ∑ r ∈ insert a s, (⟪g r, θ⟫ - ⟪g r, θ₀⟫) ^ 2)
        = (fun θ => (⟪g a, θ⟫ - ⟪g a, θ₀⟫) ^ 2)
          + fun θ => ∑ r ∈ s, (⟪g r, θ⟫ - ⟪g r, θ₀⟫) ^ 2 := by
      funext θ
      simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hterm a).add ih

theorem w2Misfit3D_nonneg (hn : 0 < n) (x : Fin m → Fin n → ℝ) (g : Fin m → R3)
    (θ θ₀ : R3) : 0 ≤ w2Misfit3D x g θ θ₀ := by
  rw [w2Misfit3D_eq hn]
  exact Finset.sum_nonneg fun r _ => sq_nonneg _

/-- **Global identifiability.** If the sensitivities `g r` determine every direction of `ℝ³`,
the 3D `W₂` misfit vanishes only at the true model. -/
theorem w2Misfit3D_eq_zero_iff (hn : 0 < n) (x : Fin m → Fin n → ℝ) (g : Fin m → R3)
    (hg : ∀ v : R3, (∀ r, ⟪g r, v⟫ = 0) → v = 0) (θ θ₀ : R3) :
    w2Misfit3D x g θ θ₀ = 0 ↔ θ = θ₀ := by
  rw [w2Misfit3D_eq hn]
  constructor
  · intro h
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg _).1 h
    have := hg (θ - θ₀) fun r => by
      have := hall r (Finset.mem_univ r)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    exact sub_eq_zero.1 this
  · intro h
    simp [h]

/-- **3D cycle-skipping witness.** For one receiver with sensitivity `g ≠ 0`, the model
`θ₁ = θ₀ + (2π/ω)/‖g‖² • g` has zero `L²` misfit but `W₂` misfit `(2π/ω)² > 0`. -/
theorem l2_spurious_model_3D (hn : 0 < n) (x : Fin n → ℝ) {ω : ℝ} (hω : 0 < ω) {g : R3}
    (hg : g ≠ 0) (θ₀ : R3) :
    l2ShiftMisfit ω ⟪g, (θ₀ + ((2 * π / ω) / ‖g‖ ^ 2) • g) - θ₀⟫ = 0 ∧
      w2Misfit3D (fun _ : Fin 1 => x) (fun _ => g) (θ₀ + ((2 * π / ω) / ‖g‖ ^ 2) • g) θ₀
        = (2 * π / ω) ^ 2 ∧
      θ₀ + ((2 * π / ω) / ‖g‖ ^ 2) • g ≠ θ₀ := by
  have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.2 hg
  have hinner : ⟪g, (θ₀ + ((2 * π / ω) / ‖g‖ ^ 2) • g) - θ₀⟫ = 2 * π / ω := by
    rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  refine ⟨by rw [hinner]; exact l2ShiftMisfit_period hω, ?_, ?_⟩
  · rw [w2Misfit3D_eq hn, Fin.sum_univ_one, hinner]
  · intro h
    have h2 : ((2 * π / ω) / ‖g‖ ^ 2) • g = 0 := by
      have := congrArg (· - θ₀) h
      simpa using this
    rcases smul_eq_zero.1 h2 with h3 | h3
    · have : 0 < (2 * π / ω) / ‖g‖ ^ 2 := by positivity
      linarith
    · exact hg h3

end ThreeD

end MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D
