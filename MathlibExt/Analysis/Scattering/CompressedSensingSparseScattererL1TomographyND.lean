/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Compressed sensing for sparse scatterers: `ℓ¹` recovery, coherence, stability and ISTA

A sparse scatterer `η = ∑ⱼ zⱼ δ_{xⱼ}` supported on a finite candidate grid `(xⱼ)_{j ∈ ι}` produces
Born far-field data `meas a z = ∑ⱼ zⱼ • aⱼ ∈ ℂᵐ`, where the column `aⱼ` collects the `m` Born
phases `exp (-i kₜ · xⱼ) / √m` (`bornCol`). With `m < |ι|` the data underdetermine `z`; this file
proves, in finite dimension and with explicit constants, when basis pursuit (`ℓ¹` minimisation)
nevertheless recovers a sparse scatterer exactly and stably.

## Main results

* `bp_unique_of_nsp`, `nsp_of_bp_unique`, `isBPSolution_iff_of_nsp`: the null-space property of
  order `s` holds **iff** every `s`-sparse `x` is the unique `ℓ¹` minimiser among all `z` with the
  same data (Gribonval–Nielsen / Donoho–Huo), so basis pursuit returns `x` exactly.
* `norm_coord_le_coherence`, `robustNSP_of_coherence`, `nsp_of_coherence`: unit-norm columns with
  mutual coherence `μ` and `μ (2s - 1) < 1` satisfy the robust null-space property with explicit
  `ρ = sμ / (1 + μ - sμ) < 1` and `τ = s / (1 + μ - sμ)` (Donoho–Elad / Tropp bound).
* `l1_sub_le_of_robustNSP`: the `ℓ¹` instance-optimality estimate (Foucart–Rauhut, Thm 4.20)
  `‖z - x‖₁ ≤ (1+ρ)/(1-ρ) (‖z‖₁ - ‖x‖₁ + 2‖x_{Sᶜ}‖₁) + 2τ/(1-ρ) ‖A(z - x)‖`.
* `sparse_scatterer_recovery`: the capstone. For coherence `μ (2s - 1) < 1`, noisy data
  `y = A x + e`, `‖e‖ ≤ ε`, every basis-pursuit-denoising solution `z` obeys
  `‖z - x‖₁ ≤ C₀ ‖x_{Sᶜ}‖₁ + C₁ ε` with `C₀ = 2(1+μ)/(1+μ-2sμ)`, `C₁ = 4s/(1+μ-2sμ)`;
  `exact_support_recovery` (noise-free, `s`-sparse: `z = x`, so the support is recovered) and
  `threshold_support_eq` (noisy: thresholding `z` at `C₁ ε` returns exactly `supp x` once every
  nonzero amplitude exceeds `2 C₁ ε`).
* `ista_rate`: ISTA (proximal gradient with soft thresholding, step `1/L`, `‖A v‖² ≤ L‖v‖²`) for the
  real LASSO objective `½‖A x - y‖² + λ‖x‖₁` satisfies `F(xₖ) - F(z) ≤ L ‖x₀ - z‖² / (2k)` for every
  comparator `z` (Beck–Teboulle `O(1/k)` rate), together with monotone descent `ista_descent`.
* `norm_bornCol`: Born point-scatterer columns have unit norm, so the coherence theory applies to
  them verbatim. Witness (`Witness`): the `2 × 4` partial DFT (`m = 2` Born samples, four grid
  scatterers, phases `iᵗʲ`) has coherence `√2/2`, hence recovers every `1`-sparse scatterer by
  basis pursuit (`witness_recovery`), while recovery of `2`-sparse scatterers is impossible for
  any decoder (`witness_two_sparse_collision`).

## Scope (honest)

The ISTA rate is proved for the real LASSO (real `A`, `x`, `y`); the complex soft-thresholding
variant is not attacked. RIP-based stability (with its RIP constants) is not attacked: stability
is proved through the coherence ⇒ robust-NSP route, where every constant is explicit. Existence
of a BPDN minimiser is not needed: the bounds hold for every feasible `z` with `‖z‖₁ ≤ ‖x‖₁`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND

open Complex Finset

/-! ## Section 1: measurement map, `ℓ¹` norms, sparsity, null-space property -/

section Basics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- Born data of the grid amplitudes `z`: `∑ⱼ zⱼ • aⱼ`. -/
def meas (a : ι → EuclideanSpace ℂ (Fin m)) (z : ι → ℂ) : EuclideanSpace ℂ (Fin m) :=
  ∑ j, z j • a j

/-- `ℓ¹` norm of the amplitude vector. -/
def l1 (z : ι → ℂ) : ℝ := ∑ j, ‖z j‖

/-- `ℓ¹` norm restricted to an index set. -/
def l1On (S : Finset ι) (z : ι → ℂ) : ℝ := ∑ j ∈ S, ‖z j‖

/-- Support of an amplitude vector. -/
def supp (z : ι → ℂ) : Finset ι := univ.filter (fun j => z j ≠ 0)

/-- `z` is `s`-sparse. -/
def IsSparse (s : ℕ) (z : ι → ℂ) : Prop := (supp z).card ≤ s

/-- Null-space property of order `s`. -/
def NSP (a : ι → EuclideanSpace ℂ (Fin m)) (s : ℕ) : Prop :=
  ∀ v : ι → ℂ, meas a v = 0 → v ≠ 0 → ∀ S : Finset ι, S.card ≤ s → l1On S v < l1On Sᶜ v

/-- Robust null-space property of order `s` with constants `ρ`, `τ`. -/
def RobustNSP (a : ι → EuclideanSpace ℂ (Fin m)) (s : ℕ) (ρ τ : ℝ) : Prop :=
  ∀ v : ι → ℂ, ∀ S : Finset ι, S.card ≤ s → l1On S v ≤ ρ * l1On Sᶜ v + τ * ‖meas a v‖

/-- `z` solves basis pursuit for data `y`: it fits `y` and has least `ℓ¹` norm among fits. -/
def IsBPSolution (a : ι → EuclideanSpace ℂ (Fin m)) (y : EuclideanSpace ℂ (Fin m))
    (z : ι → ℂ) : Prop :=
  meas a z = y ∧ ∀ w, meas a w = y → l1 z ≤ l1 w

/-- `z` solves basis pursuit denoising at noise level `ε`. -/
def IsBPDNSolution (a : ι → EuclideanSpace ℂ (Fin m)) (y : EuclideanSpace ℂ (Fin m)) (ε : ℝ)
    (z : ι → ℂ) : Prop :=
  ‖meas a z - y‖ ≤ ε ∧ ∀ w, ‖meas a w - y‖ ≤ ε → l1 z ≤ l1 w

omit [DecidableEq ι] in
theorem meas_sub (a : ι → EuclideanSpace ℂ (Fin m)) (z w : ι → ℂ) :
    meas a (z - w) = meas a z - meas a w := by
  simp only [meas, Pi.sub_apply, sub_smul, sum_sub_distrib]

omit [DecidableEq ι] in
theorem meas_neg (a : ι → EuclideanSpace ℂ (Fin m)) (z : ι → ℂ) :
    meas a (-z) = -meas a z := by
  simp only [meas, Pi.neg_apply, neg_smul, sum_neg_distrib]

theorem l1On_add_compl (S : Finset ι) (z : ι → ℂ) : l1On S z + l1On Sᶜ z = l1 z :=
  sum_add_sum_compl S _

omit [Fintype ι] [DecidableEq ι] in
theorem l1On_nonneg (S : Finset ι) (z : ι → ℂ) : 0 ≤ l1On S z :=
  sum_nonneg fun _ _ => norm_nonneg _

omit [DecidableEq ι] in
theorem eq_zero_of_l1_eq_zero {z : ι → ℂ} (h : l1 z = 0) : z = 0 := by
  funext j
  have := (sum_eq_zero_iff_of_nonneg fun i _ => norm_nonneg (z i)).1 h j (mem_univ j)
  simpa using this

omit [DecidableEq ι] in
theorem norm_le_l1 (z : ι → ℂ) (j : ι) : ‖z j‖ ≤ l1 z :=
  single_le_sum (f := fun i => ‖z i‖) (fun _ _ => norm_nonneg _) (mem_univ j)

/-- Restriction of `z` to `S` (zero off `S`). -/
def restrict (S : Finset ι) (z : ι → ℂ) : ι → ℂ := fun j => if j ∈ S then z j else 0

theorem supp_restrict_subset (S : Finset ι) (z : ι → ℂ) : supp (restrict S z) ⊆ S := by
  intro j hj
  by_contra h
  simp [supp, restrict, h] at hj

end Basics

/-! ## Section 2: null-space property ⇔ exact recovery by basis pursuit -/

section NullSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- Splitting inequality: on `S` and off `S` the triangle inequality gives
`‖x_S‖ - ‖v_S‖ + ‖v_{Sᶜ}‖ - ‖x_{Sᶜ}‖ ≤ ‖z‖₁` for `v = z - x`. -/
theorem l1_split_le (S : Finset ι) (x z : ι → ℂ) :
    l1On S x - l1On S (z - x) + (l1On Sᶜ (z - x) - l1On Sᶜ x) ≤ l1 z := by
  rw [← l1On_add_compl S z]
  have h1 : l1On S x - l1On S (z - x) ≤ l1On S z := by
    simp only [l1On, ← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    have := norm_sub_norm_le (x j) (x j - z j)
    simp only [Pi.sub_apply] at *
    rw [norm_sub_rev (z j)]
    calc ‖x j‖ - ‖x j - z j‖ ≤ ‖x j - (x j - z j)‖ := this
      _ = ‖z j‖ := by ring_nf
  have h2 : l1On Sᶜ (z - x) - l1On Sᶜ x ≤ l1On Sᶜ z := by
    simp only [l1On, ← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    have := norm_sub_le (z j) (x j)
    simp only [Pi.sub_apply]
    linarith
  linarith

/-- **Exact recovery from the null-space property.** -/
theorem bp_unique_of_nsp {a : ι → EuclideanSpace ℂ (Fin m)} {s : ℕ} (h : NSP a s)
    {x : ι → ℂ} (hx : IsSparse s x) {z : ι → ℂ} (hz : meas a z = meas a x) (hne : z ≠ x) :
    l1 x < l1 z := by
  set v := z - x with hv
  have hv0 : meas a v = 0 := by rw [hv, meas_sub, hz, sub_self]
  have hvne : v ≠ 0 := fun h0 => hne (sub_eq_zero.1 h0)
  have hS := h v hv0 hvne (supp x) hx
  have hsplit := l1_split_le (supp x) x z
  have hoff : l1On (supp x)ᶜ x = 0 := by
    refine sum_eq_zero fun j hj => ?_
    simp only [supp, mem_compl, mem_filter, mem_univ, true_and, not_not] at hj
    simp [hj]
  rw [← l1On_add_compl (supp x) x]
  linarith

/-- **Converse (Gribonval–Nielsen):** unique recovery of every `s`-sparse vector forces the
null-space property of order `s`. -/
theorem nsp_of_bp_unique {a : ι → EuclideanSpace ℂ (Fin m)} {s : ℕ}
    (h : ∀ x : ι → ℂ, IsSparse s x → ∀ z, meas a z = meas a x → z ≠ x → l1 x < l1 z) :
    NSP a s := by
  intro v hv hvne S hS
  set x := restrict S v
  set z := -restrict Sᶜ v
  have hvxz : v = x - z := by
    funext j; simp only [x, z, restrict, Pi.sub_apply, Pi.neg_apply, mem_compl]
    split_ifs <;> simp_all
  have hz : meas a z = meas a x := by
    have : meas a (x - z) = 0 := by rw [← hvxz]; exact hv
    rw [meas_sub, sub_eq_zero] at this
    exact this.symm
  have hne : z ≠ x := fun h0 => hvne (by rw [hvxz, h0, sub_self])
  have hlt := h x ((card_le_card (supp_restrict_subset S v)).trans hS) z hz hne
  have e1 : l1 x = l1On S v := by
    rw [← l1On_add_compl S x]
    have : l1On Sᶜ x = 0 := sum_eq_zero fun j hj => by
      simp [x, restrict, mem_compl.1 hj]
    rw [this, add_zero]
    exact sum_congr rfl fun j hj => by simp [x, restrict, hj]
  have e2 : l1 z = l1On Sᶜ v := by
    rw [← l1On_add_compl S z]
    have : l1On S z = 0 := sum_eq_zero fun j hj => by
      simp [z, restrict, hj]
    rw [this, zero_add]
    exact sum_congr rfl fun j hj => by simp [z, restrict, mem_compl.1 hj]
  rwa [e1, e2] at hlt

/-- Null-space property ⇔ every `s`-sparse vector is the unique `ℓ¹` minimiser of its data. -/
theorem nsp_iff_bp_unique (a : ι → EuclideanSpace ℂ (Fin m)) (s : ℕ) :
    NSP a s ↔ ∀ x : ι → ℂ, IsSparse s x → ∀ z, meas a z = meas a x → z ≠ x → l1 x < l1 z :=
  ⟨fun h _ hx _ hz hne => bp_unique_of_nsp h hx hz hne, nsp_of_bp_unique⟩

/-- Under the null-space property, the basis-pursuit solutions for sparse data are exactly `x`. -/
theorem isBPSolution_iff_of_nsp {a : ι → EuclideanSpace ℂ (Fin m)} {s : ℕ} (h : NSP a s)
    {x : ι → ℂ} (hx : IsSparse s x) (z : ι → ℂ) : IsBPSolution a (meas a x) z ↔ z = x := by
  constructor
  · rintro ⟨hz, hmin⟩
    by_contra hne
    exact absurd (hmin x rfl) (not_le.2 (bp_unique_of_nsp h hx hz hne))
  · rintro rfl
    refine ⟨rfl, fun w hw => ?_⟩
    by_cases hwz : w = z
    · rw [hwz]
    · exact (bp_unique_of_nsp h hx hw hwz).le

/-- The robust null-space property with `ρ < 1` implies the null-space property. -/
theorem nsp_of_robustNSP {a : ι → EuclideanSpace ℂ (Fin m)} {s : ℕ} {ρ τ : ℝ}
    (h : RobustNSP a s ρ τ) (hρ : ρ < 1) : NSP a s := by
  intro v hv hvne S hS
  have h1 := h v S hS
  rw [hv, norm_zero, mul_zero, add_zero] at h1
  have hpos : 0 < l1On Sᶜ v := by
    rcases (l1On_nonneg Sᶜ v).lt_or_eq with h2 | h2
    · exact h2
    · exfalso
      have hS0 : l1On S v ≤ 0 := by rw [← h2] at h1; simpa using h1
      have : l1 v = 0 := by
        rw [← l1On_add_compl S v, ← h2]; linarith [l1On_nonneg S v]
      exact hvne (eq_zero_of_l1_eq_zero this)
  nlinarith

end NullSpace

/-! ## Section 3: mutual coherence ⇒ robust null-space property -/

section Coherence

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- Columns of unit Euclidean norm. -/
def UnitCols (a : ι → EuclideanSpace ℂ (Fin m)) : Prop := ∀ j, ‖a j‖ = 1

/-- Mutual coherence at most `μ`: `|⟪aⱼ, aₖ⟫| ≤ μ` for `j ≠ k`. -/
def CoherenceLe (a : ι → EuclideanSpace ℂ (Fin m)) (μ : ℝ) : Prop :=
  ∀ j k, j ≠ k → ‖inner ℂ (a j) (a k)‖ ≤ μ

omit [DecidableEq ι] in
theorem inner_meas (a : ι → EuclideanSpace ℂ (Fin m)) (z : ι → ℂ) (j : ι) :
    inner ℂ (a j) (meas a z) = ∑ k, z k * inner ℂ (a j) (a k) := by
  simp only [meas, inner_sum, inner_smul_right]

omit [DecidableEq ι] in
/-- Coordinate bound: `|vⱼ| ≤ ‖A v‖ + μ (‖v‖₁ - |vⱼ|)`. -/
theorem norm_coord_le_coherence {a : ι → EuclideanSpace ℂ (Fin m)} {μ : ℝ} (hu : UnitCols a)
    (hc : CoherenceLe a μ) (v : ι → ℂ) (j : ι) :
    ‖v j‖ ≤ ‖meas a v‖ + μ * (l1 v - ‖v j‖) := by
  classical
  have hjj : inner ℂ (a j) (a j) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu j]; simp
  have hsplit := inner_meas a v j
  rw [← add_sum_erase _ _ (mem_univ j), hjj, mul_one] at hsplit
  have hvj : v j = inner ℂ (a j) (meas a v) - ∑ k ∈ univ.erase j, v k * inner ℂ (a j) (a k) := by
    rw [hsplit]; ring
  have hA : ‖inner ℂ (a j) (meas a v)‖ ≤ ‖meas a v‖ := by
    calc _ ≤ ‖a j‖ * ‖meas a v‖ := norm_inner_le_norm _ _
      _ = ‖meas a v‖ := by rw [hu j, one_mul]
  have hB : ‖∑ k ∈ univ.erase j, v k * inner ℂ (a j) (a k)‖ ≤ μ * (l1 v - ‖v j‖) := by
    have herase : l1 v - ‖v j‖ = ∑ k ∈ univ.erase j, ‖v k‖ := by
      rw [l1, ← add_sum_erase _ _ (mem_univ j)]; ring
    rw [herase, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hc j k (ne_of_mem_erase hk).symm) (norm_nonneg _)
  calc ‖v j‖ ≤ ‖inner ℂ (a j) (meas a v)‖ + ‖∑ k ∈ univ.erase j, v k * inner ℂ (a j) (a k)‖ := by
        rw [hvj]; exact norm_sub_le _ _
    _ ≤ _ := add_le_add hA hB

/-- **Coherence ⇒ robust null-space property** with explicit constants. -/
theorem robustNSP_of_coherence {a : ι → EuclideanSpace ℂ (Fin m)} {μ : ℝ} {s : ℕ}
    (hu : UnitCols a) (hc : CoherenceLe a μ) (hμ : 0 ≤ μ) (hs : μ * (2 * s - 1) < 1) :
    RobustNSP a s (s * μ / (1 + μ - s * μ)) (s / (1 + μ - s * μ)) := by
  intro v S hS
  have hD : 0 < 1 + μ - s * μ := by nlinarith
  have hc' : (S.card : ℝ) ≤ s := by exact_mod_cast hS
  set N := ‖meas a v‖
  have hsum : l1On S v ≤ S.card * N + μ * (S.card * l1 v - l1On S v) := by
    have := sum_le_sum fun j (_ : j ∈ S) => norm_coord_le_coherence hu hc v j
    simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul] at this
    simpa [l1On] using this
  rw [← l1On_add_compl S v] at hsum
  set A := l1On S v
  set B := l1On Sᶜ v
  have hA := l1On_nonneg S v
  have hB := l1On_nonneg Sᶜ v
  have hN : 0 ≤ N := norm_nonneg _
  have key : A * (1 + μ - s * μ) ≤ s * N + s * μ * B := by
    nlinarith [mul_le_mul_of_nonneg_right hc' hN, mul_le_mul_of_nonneg_right hc' (mul_nonneg hμ hB),
      mul_le_mul_of_nonneg_right hc' (mul_nonneg hμ hA)]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hD]
  linarith

/-- The robust-NSP constant `ρ = sμ/(1+μ-sμ)` is `< 1` exactly under `μ (2s - 1) < 1`. -/
theorem rho_lt_one {μ : ℝ} {s : ℕ} (hμ : 0 ≤ μ) (hs : μ * (2 * s - 1) < 1) :
    s * μ / (1 + μ - s * μ) < 1 := by
  have hD : 0 < 1 + μ - s * μ := by nlinarith
  rw [div_lt_one hD]; nlinarith

/-- **Coherence ⇒ null-space property** (Donoho–Elad / Gribonval–Nielsen / Tropp). -/
theorem nsp_of_coherence {a : ι → EuclideanSpace ℂ (Fin m)} {μ : ℝ} {s : ℕ}
    (hu : UnitCols a) (hc : CoherenceLe a μ) (hμ : 0 ≤ μ) (hs : μ * (2 * s - 1) < 1) :
    NSP a s :=
  nsp_of_robustNSP (robustNSP_of_coherence hu hc hμ hs) (rho_lt_one hμ hs)

end Coherence

/-! ## Section 4: `ℓ¹` stability and the sparse-scatterer capstone -/

section Stability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- **`ℓ¹` instance optimality from the robust NSP** (Foucart–Rauhut, Thm 4.20, `q = 1`). -/
theorem l1_sub_le_of_robustNSP {a : ι → EuclideanSpace ℂ (Fin m)} {s : ℕ} {ρ τ : ℝ}
    (h : RobustNSP a s ρ τ) (hρ : ρ < 1) (hρ0 : 0 ≤ ρ) (x z : ι → ℂ) {S : Finset ι}
    (hS : S.card ≤ s) :
    l1 (z - x) ≤ (1 + ρ) / (1 - ρ) * (l1 z - l1 x + 2 * l1On Sᶜ x) +
      2 * τ / (1 - ρ) * ‖meas a (z - x)‖ := by
  have h1 := h (z - x) S hS
  have hsplit := l1_split_le S x z
  have hx := l1On_add_compl S x
  have hv := l1On_add_compl S (z - x)
  set N := ‖meas a (z - x)‖
  set D := l1 z - l1 x + 2 * l1On Sᶜ x
  have hpos : 0 < 1 - ρ := by linarith
  have hoff : l1On Sᶜ (z - x) * (1 - ρ) ≤ D + τ * N := by
    simp only [D]; nlinarith
  have hoff' : l1On Sᶜ (z - x) ≤ (D + τ * N) / (1 - ρ) := by rwa [le_div_iff₀ hpos]
  have : l1 (z - x) ≤ (1 + ρ) * ((D + τ * N) / (1 - ρ)) + τ * N := by
    nlinarith [mul_le_mul_of_nonneg_left hoff' (by linarith : (0 : ℝ) ≤ 1 + ρ)]
  calc l1 (z - x) ≤ (1 + ρ) * ((D + τ * N) / (1 - ρ)) + τ * N := this
    _ = (1 + ρ) / (1 - ρ) * D + 2 * τ / (1 - ρ) * N := by field_simp; ring

/-- **Basis pursuit denoising error bound** under the robust NSP. -/
theorem bpdn_error_le {a : ι → EuclideanSpace ℂ (Fin m)} {s : ℕ} {ρ τ : ℝ}
    (h : RobustNSP a s ρ τ) (hρ : ρ < 1) (hρ0 : 0 ≤ ρ) (hτ : 0 ≤ τ) {x : ι → ℂ}
    {e : EuclideanSpace ℂ (Fin m)} {ε : ℝ} (he : ‖e‖ ≤ ε) {z : ι → ℂ}
    (hz : IsBPDNSolution a (meas a x + e) ε z) {S : Finset ι} (hS : S.card ≤ s) :
    l1 (z - x) ≤ 2 * (1 + ρ) / (1 - ρ) * l1On Sᶜ x + 4 * τ / (1 - ρ) * ε := by
  have hfeas : ‖meas a x - (meas a x + e)‖ ≤ ε := by simpa using he
  have hl1 : l1 z ≤ l1 x := hz.2 x hfeas
  have hN : ‖meas a (z - x)‖ ≤ 2 * ε := by
    rw [meas_sub]
    calc ‖meas a z - meas a x‖ = ‖(meas a z - (meas a x + e)) + e‖ := by congr 1; abel
      _ ≤ ‖meas a z - (meas a x + e)‖ + ‖e‖ := norm_add_le _ _
      _ ≤ 2 * ε := by linarith [hz.1]
  have hb := l1_sub_le_of_robustNSP h hρ hρ0 x z hS
  have hpos : 0 < 1 - ρ := by linarith
  have c1 : 0 ≤ (1 + ρ) / (1 - ρ) := div_nonneg (by linarith) hpos.le
  have c2 : 0 ≤ 2 * τ / (1 - ρ) := div_nonneg (by linarith) hpos.le
  have hxS := l1On_nonneg Sᶜ x
  calc l1 (z - x) ≤ (1 + ρ) / (1 - ρ) * (l1 z - l1 x + 2 * l1On Sᶜ x) +
        2 * τ / (1 - ρ) * ‖meas a (z - x)‖ := hb
    _ ≤ (1 + ρ) / (1 - ρ) * (2 * l1On Sᶜ x) + 2 * τ / (1 - ρ) * (2 * ε) := by
        gcongr; linarith
    _ = 2 * (1 + ρ) / (1 - ρ) * l1On Sᶜ x + 4 * τ / (1 - ρ) * ε := by ring

/-- Explicit stability constant `C₀ = 2(1+μ)/(1+μ-2sμ)`. -/
def stabC0 (μ : ℝ) (s : ℕ) : ℝ := 2 * (1 + μ) / (1 + μ - 2 * s * μ)

/-- Explicit noise constant `C₁ = 4s/(1+μ-2sμ)`. -/
def stabC1 (μ : ℝ) (s : ℕ) : ℝ := 4 * s / (1 + μ - 2 * s * μ)

/-- **Capstone: stable sparse-scatterer recovery from coherent Born data.** Unit columns with
coherence `μ`, `μ (2s - 1) < 1`, data `y = A x + e` with `‖e‖ ≤ ε`: every BPDN solution `z`
satisfies `‖z - x‖₁ ≤ C₀ ‖x_{Sᶜ}‖₁ + C₁ ε` for every `S` with `|S| ≤ s`. -/
theorem sparse_scatterer_recovery {a : ι → EuclideanSpace ℂ (Fin m)} {μ : ℝ} {s : ℕ}
    (hu : UnitCols a) (hc : CoherenceLe a μ) (hμ : 0 ≤ μ) (hs : μ * (2 * s - 1) < 1)
    {x : ι → ℂ} {e : EuclideanSpace ℂ (Fin m)} {ε : ℝ} (he : ‖e‖ ≤ ε) {z : ι → ℂ}
    (hz : IsBPDNSolution a (meas a x + e) ε z) {S : Finset ι} (hS : S.card ≤ s) :
    l1 (z - x) ≤ stabC0 μ s * l1On Sᶜ x + stabC1 μ s * ε := by
  have hD : 0 < 1 + μ - s * μ := by nlinarith
  have hD2 : 0 < 1 + μ - 2 * s * μ := by nlinarith
  have hρ0 : 0 ≤ s * μ / (1 + μ - s * μ) := div_nonneg (by positivity) hD.le
  have hb := bpdn_error_le (robustNSP_of_coherence hu hc hμ hs) (rho_lt_one hμ hs) hρ0
    (div_nonneg (by positivity) hD.le) he hz hS
  have hq : 1 - s * μ / (1 + μ - s * μ) = (1 + μ - 2 * s * μ) / (1 + μ - s * μ) := by
    field_simp; ring
  have e1 : 2 * (1 + s * μ / (1 + μ - s * μ)) / (1 - s * μ / (1 + μ - s * μ)) = stabC0 μ s := by
    rw [stabC0, hq, div_div_eq_mul_div]
    field_simp
    ring
  have e2 : 4 * (s / (1 + μ - s * μ)) / (1 - s * μ / (1 + μ - s * μ)) = stabC1 μ s := by
    rw [stabC1, hq, div_div_eq_mul_div]
    field_simp
  rwa [e1, e2] at hb

omit [DecidableEq ι] in
/-- **Exact support recovery (noise-free).** Under `μ (2s - 1) < 1` the basis-pursuit solution
for the data of an `s`-sparse scatterer is that scatterer, so its support is recovered. -/
theorem exact_support_recovery {a : ι → EuclideanSpace ℂ (Fin m)} {μ : ℝ} {s : ℕ}
    (hu : UnitCols a) (hc : CoherenceLe a μ) (hμ : 0 ≤ μ) (hs : μ * (2 * s - 1) < 1)
    {x : ι → ℂ} (hx : IsSparse s x) {z : ι → ℂ} (hz : IsBPSolution a (meas a x) z) :
    z = x ∧ supp z = supp x := by
  classical
  have := (isBPSolution_iff_of_nsp (nsp_of_coherence hu hc hμ hs) hx z).1 hz
  exact ⟨this, by rw [this]⟩

/-- Hard thresholding at level `t`: indices whose amplitude exceeds `t`. -/
def threshold (t : ℝ) (z : ι → ℂ) : Finset ι := univ.filter (fun j => t < ‖z j‖)

omit [DecidableEq ι] in
/-- Thresholding recovers the support once the `ℓ¹` error is `≤ t` and every nonzero
amplitude exceeds `2t`. -/
theorem threshold_eq_supp_of_l1 {x z : ι → ℂ} {t : ℝ} (ht : l1 (z - x) ≤ t)
    (hmin : ∀ j ∈ supp x, 2 * t < ‖x j‖) : threshold t z = supp x := by
  ext j
  have hj : ‖z j - x j‖ ≤ t := (norm_le_l1 (z - x) j).trans ht
  have h1 := norm_sub_norm_le (z j) (x j)
  have h2 := norm_sub_norm_le (x j) (z j)
  rw [norm_sub_rev] at h2
  simp only [threshold, supp, mem_filter, mem_univ, true_and]
  constructor
  · intro h h0
    rw [h0, sub_zero] at hj
    linarith
  · intro h
    have := hmin j (by simp [supp, h])
    linarith

omit [DecidableEq ι] in
/-- **Noisy exact support recovery.** Under `μ (2s - 1) < 1`, `s`-sparse `x`, `‖e‖ ≤ ε`, and
`|xⱼ| > 2 C₁ ε` on `supp x`, thresholding any BPDN solution at `C₁ ε` returns `supp x`. -/
theorem threshold_support_eq {a : ι → EuclideanSpace ℂ (Fin m)} {μ : ℝ} {s : ℕ}
    (hu : UnitCols a) (hc : CoherenceLe a μ) (hμ : 0 ≤ μ) (hs : μ * (2 * s - 1) < 1)
    {x : ι → ℂ} (hx : IsSparse s x) {e : EuclideanSpace ℂ (Fin m)} {ε : ℝ} (he : ‖e‖ ≤ ε)
    {z : ι → ℂ} (hz : IsBPDNSolution a (meas a x + e) ε z)
    (hmin : ∀ j ∈ supp x, 2 * (stabC1 μ s * ε) < ‖x j‖) :
    threshold (stabC1 μ s * ε) z = supp x := by
  classical
  refine threshold_eq_supp_of_l1 ?_ hmin
  have hb := sparse_scatterer_recovery hu hc hμ hs he hz hx
  have hoff : l1On (supp x)ᶜ x = 0 := by
    refine sum_eq_zero fun j hj => ?_
    simp only [supp, mem_compl, mem_filter, mem_univ, true_and, not_not] at hj
    simp [hj]
  rw [hoff, mul_zero, zero_add] at hb
  exact hb

end Stability

/-! ## Section 5: ISTA for the real LASSO, `O(1/k)` objective rate -/

section ISTA

open Matrix

variable {n m : ℕ}

/-- Soft thresholding at level `t`, the proximal map of `t |·|`. -/
def soft (t u : ℝ) : ℝ := if t < u then u - t else if u < -t then u + t else 0

/-- Prox optimality of soft thresholding: `t |p| + (u - p)(w - p) ≤ t |w|` for `p = soft t u`. -/
theorem soft_subgrad {t : ℝ} (ht : 0 ≤ t) (u w : ℝ) :
    t * |soft t u| + (u - soft t u) * (w - soft t u) ≤ t * |w| := by
  have hw := mul_le_mul_of_nonneg_left (le_abs_self w) ht
  have hw' := mul_le_mul_of_nonneg_left (neg_abs_le w) ht
  unfold soft
  split_ifs with h1 h2
  · rw [abs_of_pos (by linarith : 0 < u - t)]; nlinarith
  · rw [abs_of_neg (by linarith : u + t < 0)]; nlinarith
  · have hu : |u| ≤ t := abs_le.2 ⟨by linarith, by linarith⟩
    simp only [abs_zero, mul_zero, sub_zero, zero_add]
    calc u * w ≤ |u * w| := le_abs_self _
      _ = |u| * |w| := abs_mul _ _
      _ ≤ t * |w| := mul_le_mul_of_nonneg_right hu (abs_nonneg _)

/-- Least-squares misfit `½ ‖A x - y‖²`. -/
def lsq (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (x : Fin n → ℝ) : ℝ :=
  (A *ᵥ x - y) ⬝ᵥ (A *ᵥ x - y) / 2

/-- LASSO objective `F(x) = ½ ‖A x - y‖² + λ ‖x‖₁`. -/
def lassoObj (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (lam : ℝ) (x : Fin n → ℝ) : ℝ :=
  lsq A y x + lam * ∑ j, |x j|

/-- Gradient `Aᵀ (A x - y)` of the misfit. -/
def grad (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  (A *ᵥ x - y) ᵥ* A

/-- One ISTA step with step size `1/L`. -/
def istaStep (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (lam L : ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  fun j => soft (lam / L) (x j - grad A y x j / L)

/-- ISTA iterates from `x₀`. -/
def ista (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (lam L : ℝ) (x₀ : Fin n → ℝ) :
    ℕ → Fin n → ℝ
  | 0 => x₀
  | k + 1 => istaStep A y lam L (ista A y lam L x₀ k)

/-- Squared Euclidean norm. -/
def sqn (v : Fin n → ℝ) : ℝ := v ⬝ᵥ v

theorem sqn_nonneg (v : Fin n → ℝ) : 0 ≤ sqn v := by
  unfold sqn dotProduct
  exact sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- Exact second-order expansion of the misfit. -/
theorem lsq_expand (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (x z : Fin n → ℝ) :
    lsq A y z = lsq A y x + grad A y x ⬝ᵥ (z - x) + (A *ᵥ (z - x)) ⬝ᵥ (A *ᵥ (z - x)) / 2 := by
  have h : A *ᵥ z - y = (A *ᵥ x - y) + A *ᵥ (z - x) := by rw [Matrix.mulVec_sub]; abel
  rw [lsq, lsq, h, grad, ← Matrix.dotProduct_mulVec]
  simp only [add_dotProduct, dotProduct_add]
  rw [dotProduct_comm (A *ᵥ (z - x)) (A *ᵥ x - y)]
  ring

/-- Pointwise ISTA inequality, with `g = L (x - u)` and `λ = L t`. -/
theorem ista_pointwise {L t lam g x u z : ℝ} (hL : 0 ≤ L) (ht : 0 ≤ t) (hg : g = L * (x - u))
    (hl : lam = L * t) :
    L / 2 * ((soft t u - z) * (soft t u - z) - (x - z) * (x - z)) ≤
      g * (z - x) - g * (soft t u - x) - L / 2 * ((soft t u - x) * (soft t u - x)) +
        lam * |z| - lam * |soft t u| := by
  subst hg hl
  have h := mul_le_mul_of_nonneg_left (soft_subgrad ht u z) hL
  linear_combination h

/-- **Key ISTA inequality** (Beck–Teboulle Lemma 2.3 for the LASSO):
`F(z) - F(T x) ≥ (L/2) (‖T x - z‖² - ‖x - z‖²)` whenever `‖A v‖² ≤ L ‖v‖²`. -/
theorem ista_key {A : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ} {lam L : ℝ} (hL : 0 < L)
    (hA : ∀ v, (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ L * sqn v) (hlam : 0 ≤ lam) (x z : Fin n → ℝ) :
    L / 2 * (sqn (istaStep A y lam L x - z) - sqn (x - z)) ≤
      lassoObj A y lam z - lassoObj A y lam (istaStep A y lam L x) := by
  set p := istaStep A y lam L x with hp
  have Q1 : lsq A y x + grad A y x ⬝ᵥ (z - x) ≤ lsq A y z := by
    have h0 := sqn_nonneg (A *ᵥ (z - x)); unfold sqn at h0; rw [lsq_expand A y x z]; linarith
  have Q2 : lsq A y p ≤ lsq A y x + grad A y x ⬝ᵥ (p - x) + L / 2 * sqn (p - x) := by
    rw [lsq_expand A y x p]; linarith [hA (p - x)]
  have hpt : ∀ j, L / 2 * ((p j - z j) * (p j - z j) - (x j - z j) * (x j - z j)) ≤
      grad A y x j * (z j - x j) - grad A y x j * (p j - x j) -
        L / 2 * ((p j - x j) * (p j - x j)) +
        lam * |z j| - lam * |p j| := fun j =>
    ista_pointwise (u := x j - grad A y x j / L) hL.le (div_nonneg hlam hL.le)
      (by field_simp; ring) (by field_simp)
  have hsum := sum_le_sum fun j (_ : j ∈ univ) => hpt j
  have e1 : ∑ j, L / 2 * ((p j - z j) * (p j - z j) - (x j - z j) * (x j - z j)) =
      L / 2 * (sqn (p - z) - sqn (x - z)) := by
    simp only [sqn, dotProduct, Pi.sub_apply]; rw [← sum_sub_distrib, mul_sum]
  have e2 : ∑ j, (grad A y x j * (z j - x j) - grad A y x j * (p j - x j) -
        L / 2 * ((p j - x j) * (p j - x j)) +
        lam * |z j| - lam * |p j|) =
      grad A y x ⬝ᵥ (z - x) - grad A y x ⬝ᵥ (p - x) - L / 2 * sqn (p - x) + lam * ∑ j, |z j| -
        lam * ∑ j, |p j| := by
    simp only [sqn, dotProduct, Pi.sub_apply, sum_add_distrib, sum_sub_distrib, mul_sum]
  rw [e1, e2] at hsum
  simp only [lassoObj]
  linarith

/-- **Monotone descent** of ISTA. -/
theorem ista_descent {A : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ} {lam L : ℝ} (hL : 0 < L)
    (hA : ∀ v, (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ L * sqn v) (hlam : 0 ≤ lam) (x : Fin n → ℝ) :
    lassoObj A y lam (istaStep A y lam L x) ≤ lassoObj A y lam x := by
  have h := ista_key (y := y) hL hA hlam x x
  have h0 : sqn (x - x) = 0 := by simp [sqn]
  rw [h0, sub_zero] at h
  nlinarith [sqn_nonneg (istaStep A y lam L x - x)]

/-- Telescoped ISTA estimate: `k (F(xₖ) - F(z)) + (L/2) ‖xₖ - z‖² ≤ (L/2) ‖x₀ - z‖²`. -/
theorem ista_telescope {A : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ} {lam L : ℝ} (hL : 0 < L)
    (hA : ∀ v, (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ L * sqn v) (hlam : 0 ≤ lam) (x₀ z : Fin n → ℝ) (k : ℕ) :
    k * (lassoObj A y lam (ista A y lam L x₀ k) - lassoObj A y lam z) +
        L / 2 * sqn (ista A y lam L x₀ k - z) ≤ L / 2 * sqn (x₀ - z) := by
  induction k with
  | zero => simp [ista]
  | succ k ih =>
    have hk := ista_key (y := y) hL hA hlam (ista A y lam L x₀ k) z
    have hd := ista_descent (y := y) hL hA hlam (ista A y lam L x₀ k)
    simp only [ista] at *
    push_cast
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [mul_le_mul_of_nonneg_left hd hk0]

/-- **ISTA `O(1/k)` rate** (Beck–Teboulle): `F(xₖ) - F(z) ≤ L ‖x₀ - z‖² / (2k)` for every
comparator `z`, in particular for every LASSO minimiser. -/
theorem ista_rate {A : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ} {lam L : ℝ} (hL : 0 < L)
    (hA : ∀ v, (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ L * sqn v) (hlam : 0 ≤ lam) (x₀ z : Fin n → ℝ) {k : ℕ}
    (hk : 0 < k) :
    lassoObj A y lam (ista A y lam L x₀ k) - lassoObj A y lam z ≤ L * sqn (x₀ - z) / (2 * k) := by
  have h := ista_telescope (y := y) hL hA hlam x₀ z k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sqn_nonneg (ista A y lam L x₀ k - z)]

end ISTA

/-! ## Section 6: Born point-scatterer dictionaries and a partial-DFT witness -/

section Born

variable {ι : Type*} {m d : ℕ}

/-- Born column of a point scatterer at `pos j` for wave vectors `kv t`:
`exp (-i kₜ · xⱼ) / √m`. -/
def bornCol (kv : Fin m → Fin d → ℝ) (pos : ι → Fin d → ℝ) (j : ι) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 fun t => Complex.exp (((-∑ l, kv t l * pos j l : ℝ) : ℂ) * I) / (Real.sqrt m : ℂ)

/-- The coherent data of `meas (bornCol kv pos)` is the Born far field of `∑ⱼ zⱼ δ_{xⱼ}`. -/
theorem meas_bornCol [Fintype ι] (kv : Fin m → Fin d → ℝ) (pos : ι → Fin d → ℝ) (z : ι → ℂ)
    (t : Fin m) :
    (meas (bornCol kv pos) z).ofLp t =
      (∑ j, z j * Complex.exp (((-∑ l, kv t l * pos j l : ℝ) : ℂ) * I)) / (Real.sqrt m : ℂ) := by
  simp only [meas, bornCol, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, sum_div, mul_div_assoc]

/-- **Born columns have unit norm**, so the coherence theory applies to point scatterers. -/
theorem norm_bornCol (hm : 0 < m) (kv : Fin m → Fin d → ℝ) (pos : ι → Fin d → ℝ) (j : ι) :
    ‖bornCol kv pos j‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hs : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have : ∀ t : Fin m, ‖(bornCol kv pos j).ofLp t‖ ^ 2 = 1 / m := by
    intro t
    simp only [bornCol, norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs, div_pow, one_pow]
    rw [Real.sq_sqrt (by positivity)]
  simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div_cancel (by exact_mod_cast hm.ne'), Real.sqrt_one]

theorem unitCols_bornCol (hm : 0 < m) (kv : Fin m → Fin d → ℝ) (pos : ι → Fin d → ℝ) :
    UnitCols (bornCol kv pos) := norm_bornCol hm kv pos

end Born

/-! ## Section 7: witness — the `2 × 4` partial DFT as a Born dictionary -/

section Witness

/-- Wave vectors of the two Born samples (`d = 1`): `k₀ = 0`, `k₁ = -π/2`. -/
def wKv : Fin 2 → Fin 1 → ℝ := fun t _ => -(Real.pi / 2) * t

/-- Four candidate scatterer positions `xⱼ = j` on a line. -/
def wPos : Fin 4 → Fin 1 → ℝ := fun j _ => j

/-- The witness dictionary: Born columns of four point scatterers from two samples. -/
def wcol : Fin 4 → EuclideanSpace ℂ (Fin 2) := bornCol wKv wPos

theorem exp_pi_half_mul (n : ℕ) : Complex.exp (((Real.pi / 2 * n : ℝ) : ℂ) * I) = I ^ n := by
  rw [show (((Real.pi / 2 * n : ℝ) : ℂ) * I) = n * (((Real.pi / 2 : ℝ) : ℂ) * I) by
    push_cast; ring, Complex.exp_nat_mul, Complex.exp_mul_I]
  simp

/-- The witness columns are the `2 × 4` partial DFT: entries `iᵗʲ / √2`. -/
theorem wcol_apply (j : Fin 4) (t : Fin 2) :
    (wcol j).ofLp t = I ^ ((t : ℕ) * (j : ℕ)) / (Real.sqrt 2 : ℂ) := by
  simp only [wcol, bornCol, wKv, wPos, Fin.sum_univ_one, Nat.cast_ofNat]
  rw [← exp_pi_half_mul]
  congr 3
  push_cast; ring

theorem wcol_inner (j k : Fin 4) :
    inner ℂ (wcol j) (wcol k) = (1 + I ^ (k : ℕ) * (-I) ^ (j : ℕ)) / 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, wcol_apply, Fin.val_zero, Fin.val_one,
    zero_mul, pow_zero, one_mul, star_div₀, star_pow, Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal]
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h0 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  field_simp
  rw [sq, h2]
  ring

/-- **Witness unit columns.** -/
theorem witness_unitCols : UnitCols wcol := unitCols_bornCol (by norm_num) wKv wPos

/-- **Witness coherence** `μ = √2/2`. -/
theorem witness_coherence : CoherenceLe wcol (Real.sqrt 2 / 2) := by
  have h1 : ‖(1 + I : ℂ)‖ = Real.sqrt 2 := by
    have h := Complex.norm_add_mul_I 1 1
    rw [Complex.ofReal_one, one_mul] at h
    rw [h]; norm_num
  have h2 : ‖(1 - I : ℂ)‖ = Real.sqrt 2 := by
    have h := Complex.norm_add_mul_I 1 (-1)
    rw [Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
      ← sub_eq_add_neg] at h
    rw [h]; norm_num
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  intro j k hjk
  rw [wcol_inner]
  fin_cases j <;> fin_cases k <;> simp at hjk <;> simp [pow_succ] <;> ring_nf <;> simp [h1, h2]

theorem witness_coherence_lt : Real.sqrt 2 / 2 * (2 * (1 : ℕ) - 1) < 1 := by
  have : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  push_cast; linarith

/-- **Witness recovery:** from two Born samples, basis pursuit recovers every `1`-sparse
scatterer on the four-point grid exactly. -/
theorem witness_recovery {x : Fin 4 → ℂ} (hx : IsSparse 1 x) (z : Fin 4 → ℂ) :
    IsBPSolution wcol (meas wcol x) z ↔ z = x :=
  isBPSolution_iff_of_nsp
    (nsp_of_coherence witness_unitCols witness_coherence (by positivity) witness_coherence_lt) hx z

/-- Two distinct `2`-sparse scatterers with identical Born data. -/
def wx : Fin 4 → ℂ := ![1, 0, 1, 0]

/-- Two distinct `2`-sparse scatterers with identical Born data. -/
def wz : Fin 4 → ℂ := ![0, 1, 0, 1]

/-- **Sharpness of the witness:** `2`-sparse scatterers collide, so no decoder whatsoever
recovers every `2`-sparse scatterer from these two Born samples. -/
theorem witness_two_sparse_collision :
    IsSparse 2 wx ∧ IsSparse 2 wz ∧ wx ≠ wz ∧ meas wcol wx = meas wcol wz ∧
      ∀ dec : EuclideanSpace ℂ (Fin 2) → Fin 4 → ℂ,
        ∃ x, IsSparse 2 x ∧ dec (meas wcol x) ≠ x := by
  have hx : IsSparse 2 wx := by
    refine (card_le_card (t := ({0, 2} : Finset (Fin 4))) fun j hj => ?_).trans (by decide)
    simp only [supp, mem_filter, mem_univ, true_and] at hj
    fin_cases j <;> simp_all [wx]
  have hz : IsSparse 2 wz := by
    refine (card_le_card (t := ({1, 3} : Finset (Fin 4))) fun j hj => ?_).trans (by decide)
    simp only [supp, mem_filter, mem_univ, true_and] at hj
    fin_cases j <;> simp_all [wz]
  have hne : wx ≠ wz := fun h => by simpa [wx, wz] using congrFun h 0
  have hm : meas wcol wx = meas wcol wz := by
    ext t
    simp only [meas, wx, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, one_smul,
      Matrix.cons_val_one, zero_smul, add_zero, Matrix.cons_val, PiLp.add_apply, wz, zero_add]
    fin_cases t <;> simp [wcol_apply, pow_succ]
    ring
  refine ⟨hx, hz, hne, hm, fun dec => ?_⟩
  by_cases h : dec (meas wcol wx) = wx
  · exact ⟨wz, hz, by rw [← hm, h]; exact hne⟩
  · exact ⟨wx, hx, h⟩

end Witness

end MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND
