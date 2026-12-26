/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

/-!
# Log stability of the full `χ⁽³⁾` tensor in `∇×∇×E − k²E + P(E) = 0`: frozen statement (R0)

Line "χ⁽³⁾ tensor in time-harmonic Maxwell" (paper step `diffraction-tomography/chi3/PAPER_STEP.md`,
Theorem T, reviewed in `chi3/REVIEW_PAPER_STEP.md`). This file **fixes the statement**
`Chi3StabThmT : Prop`; it is **not proved here**. Later rungs (R1 forward problem, R2 uniqueness of
small solutions, R3 polarization, R4 separation lemma T₂, R5 assembly, R6 a pair with `χ ≠ χ′`) must
prove exactly this statement.

Wording: possibly new, medium confidence (`chi3/OPENNESS.md`); it extends Theorem K
(`KerrMaxwellStability3D`, the scalar case `q|E|²E`) to the full third-order tensor. Nothing here
proves it.

Everything but the tensor is **reused unchanged** from Theorem K's frozen file: the cube, the class
`KClass a M`, the data `IsMaxData`, the size `C4LeV`, the space `W2PNormLe`, the tangential-curl
norm `tanCurlSq` and the curls.

## Scope, stated openly

* Tensor: `χ x i j k l`, **real**, **symmetric in `(j, l)`** (`TSymm`). Every one of the 81
  entries lies in `KClass a M` (`C⁴`, support in `[a, π−a]³`, three `L²` layers `≤ M`); by the
  symmetry that is the same as asking it of the 54 independent entries. The symmetry is not a
  restriction: the part of `χ` antisymmetric in `(j, l)` does not enter `P(E)`
  (`polT_eq_zero_of_antisymm`), so without it the conclusion would be false.
* Equation: `∇×∇×E − k²E + P(E) = 0` in `Q` with `P(E)ᵢ = Σⱼₖₗ χᵢⱼₖₗ Eⱼ Ēₖ Eₗ` (`polT`).
  The Kerr case `q|E|²E` is the tensor `q(δᵢⱼδₖₗ + δᵢₗδₖⱼ)/2` (`polT_kerrT`), with the same
  sign as Theorem K.
* Wave number, data, small solutions and the data hypothesis (Neumann-map form, tangential curls on
  `∂Q` `δ`-close for every small datum) are exactly those of Theorem K, with `q|u|²u` replaced by
  `P(u)`.
* Conclusion: `(∫_Q Σᵢⱼₖₗ (χᵢⱼₖₗ − χ′ᵢⱼₖₗ)²)^{1/2} ≤ C (log 1/δ)⁻⁴`, the `L²` norm over **all 81
  entries** (it is between 1 and `√2` times the norm over the 54 independent ones). Only `χ` is
  recovered; nothing about an antisymmetric part is claimed.
* Constants: `C` depends on `a, M, k` only (not on `ρ₀, r₀`); `r₁` and `δ₀` are not explicit.

Non-vacuity: shown only for `χ = χ′` (`χ = χ′ = 0`, `u = v`) and for a nonzero member of the class.
No pair with `χ ≠ χ′` meeting the data hypothesis is built here (rung R6).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Filter Topology

namespace MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

/-- Real fourth-order tensor fields `χ x i j k l` on `ℝ³`. -/
abbrev Tens4 := R3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ

/-- Symmetry in the two non-conjugated slots: `χᵢⱼₖₗ = χᵢₗₖⱼ`. -/
def TSymm (χ : Tens4) : Prop := ∀ x i j k l, χ x i j k l = χ x i l k j

/-- The class: `(j, l)`-symmetric, every entry in `KClass a M`. -/
def TClass (a M : ℝ) (χ : Tens4) : Prop :=
  TSymm χ ∧ ∀ i j k l, KClass a M (fun x => χ x i j k l)

/-- The polarization `P(E)ᵢ = Σⱼₖₗ χᵢⱼₖₗ Eⱼ Ēₖ Eₗ` at the point `x`. -/
def polT (χ : Tens4) (x : R3) (E : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun i => ∑ j, ∑ k, ∑ l, (χ x i j k l : ℂ) * E j * (starRingEnd ℂ) (E k) * E l

/-- `u` is a small solution for `χ` with tangential data `v`: `u ∈ C²(Q̄)`,
`∇×∇×u − k²u + P(u) = 0` in `Q`, `ν×u = ν×v` on `∂Q`, `‖u − v‖_{W²,𝒫} ≤ r₀`. -/
def IsSmallSolT (χ : Tens4) (k r₀ : ℝ) (v u : VF) : Prop :=
  ContDiffOn ℝ 2 u cubeQc ∧
    (∀ x ∈ cubeQ, curlW (curlW u) x - ((k ^ 2 : ℝ) : ℂ) • u x + polT χ x (u x) = 0) ∧
    (∀ x ∈ cubeQc, ∀ i, (x i = 0 ∨ x i = π) → ∀ j, j ≠ i → u x j = v x j) ∧
    W2PNormLe (fun x => u x - v x) r₀

/-- Data hypothesis, Neumann-map form: for every small datum `v` there are small solutions `u`
(for `χ`) and `u′` (for `χ′`) with `‖ν×∇×u − ν×∇×u′‖_{L²(∂Q)} ≤ δ`. -/
def TDataClose (k ρ₀ r₀ δ : ℝ) (χ χ' : Tens4) : Prop :=
  ∀ v, IsMaxData k v → C4LeV v ρ₀ → ∃ u u', IsSmallSolT χ k r₀ v u ∧ IsSmallSolT χ' k r₀ v u' ∧
    tanCurlSq (fun x => u x - u' x) ≤ δ ^ 2

/-- **Theorem T** (frozen, not proved here): log stability of the full `χ⁽³⁾` tensor in
`∇×∇×E − k²E + P(E) = 0`. For `0 < a < π/2`, `M > 0` and `k > 0` with `k² ∈ ℤ + ½` there are a
constant `C > 0` and a radius `r₁ > 0` such that for data and solution sizes `ρ₀, r₀ ∈ (0, r₁]`
there is `δ₀` with `‖χ − χ′‖_{L²(Q)} ≤ C (log 1/δ)⁻⁴` (over all 81 entries) whenever the
tangential-curl maps are `δ`-close, `δ ≤ δ₀`. `C` does not depend on `ρ₀, r₀`. -/
def Chi3StabThmT : Prop :=
  ∀ a : ℝ, 0 < a → a < π / 2 → ∀ M : ℝ, 0 < M → ∀ k : ℝ, 0 < k → (∃ m : ℤ, k ^ 2 = m + 1 / 2) →
    ∃ C : ℝ, 0 < C ∧ ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ ρ₀ r₀ : ℝ, 0 < ρ₀ → 0 < r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧
        ∀ χ χ' : Tens4, TClass a M χ → TClass a M χ' →
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → TDataClose k ρ₀ r₀ δ χ χ' →
          √(∫ x in cubeQ, ∑ i, ∑ j, ∑ k, ∑ l, (χ x i j k l - χ' x i j k l) ^ 2) ≤
            C * Real.log (1 / δ) ^ (-4 : ℝ)

/-! ## The symmetry hypothesis is the right one -/

/-- The part of `χ` antisymmetric in `(j, l)` does not enter `P(E)`. -/
theorem polT_eq_zero_of_antisymm (χ : Tens4) (x : R3)
    (h : ∀ i j k l, χ x i j k l = -χ x i l k j) (E : Fin 3 → ℂ) : polT χ x E = 0 := by
  funext i
  have hs : ∑ j, ∑ k, ∑ l, (χ x i j k l : ℂ) * E j * (starRingEnd ℂ) (E k) * E l =
      ∑ j, ∑ k, ∑ l, (χ x i l k j : ℂ) * E l * (starRingEnd ℂ) (E k) * E j := by
    set F : Fin 3 → Fin 3 → Fin 3 → ℂ :=
      fun j k l => (χ x i j k l : ℂ) * E j * (starRingEnd ℂ) (E k) * E l
    change ∑ j, ∑ k, ∑ l, F j k l = ∑ j, ∑ k, ∑ l, F l k j
    calc ∑ j, ∑ k, ∑ l, F j k l = ∑ j, ∑ l, ∑ k, F j k l :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ l, ∑ j, ∑ k, F j k l := Finset.sum_comm
      _ = ∑ l, ∑ k, ∑ j, F j k l := Finset.sum_congr rfl fun l _ => Finset.sum_comm
  have hn : ∑ j, ∑ k, ∑ l, (χ x i l k j : ℂ) * E l * (starRingEnd ℂ) (E k) * E j =
      -∑ j, ∑ k, ∑ l, (χ x i j k l : ℂ) * E j * (starRingEnd ℂ) (E k) * E l := by
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => ?_
    rw [h i l k j]
    push_cast
    ring
  have h2 := hs.trans hn
  simp only [polT, Pi.zero_apply]
  linear_combination h2 / 2

/-! ## The Kerr case -/

/-- The Kerr tensor of a scalar `q`: `q(δᵢⱼδₖₗ + δᵢₗδₖⱼ)/2`. -/
def kerrT (q : R3 → ℝ) : Tens4 := fun x i j k l =>
  q x * ((if i = j ∧ k = l then 1 else 0) + (if i = l ∧ k = j then 1 else 0)) / 2

lemma tSymm_kerrT (q : R3 → ℝ) : TSymm (kerrT q) := by
  intro x i j k l
  simp only [kerrT]
  rw [add_comm (if i = j ∧ k = l then (1 : ℝ) else 0)]

/-- `P(E) = q|E|²E` for the Kerr tensor: Theorem K's equation, with the same sign. -/
theorem polT_kerrT (q : R3 → ℝ) (x : R3) (E : Fin 3 → ℂ) :
    polT (kerrT q) x E = ((q x * nsq E : ℝ) : ℂ) • E := by
  have hn : ((nsq E : ℝ) : ℂ) = ∑ k, (starRingEnd ℂ) (E k) * E k := by
    simp only [nsq, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  funext i
  simp only [polT, kerrT, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, hn]
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

/-! ## Non-vacuity -/

/-- The class is not empty: `χ = 0`. -/
theorem tClass_zero (a M : ℝ) : TClass a M (fun _ _ _ _ _ => 0) :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => kClass_zero a M⟩

/-- The class contains a nonzero member: a bump in the entry `χ₀₀₀₀` (and a Kerr tensor of a
bump, `kerrT`, in every entry). -/
theorem exists_tClass_ne_zero (a M : ℝ) (ha : 0 < a) (ha' : a < π / 2) (hM : 0 < M) :
    ∃ χ : Tens4, TClass a M χ ∧ χ ≠ 0 := by
  obtain ⟨q, hq, hq0⟩ := exists_kClass_ne_zero a M ha ha' hM
  set e : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ :=
    fun i j k l => if i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 then 1 else 0
  refine ⟨fun x i j k l => e i j k l * q x, ⟨fun x i j k l => ?_, fun i j k l => ?_⟩, fun h => ?_⟩
  · simp only [e]
    congr 1
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> by_cases hl : l = 0 <;>
      simp [hi, hj, hk, hl]
  · by_cases he : i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0
    · simpa [e, he] using hq
    · simpa [e, he] using kClass_zero a M
  · apply hq0
    funext x
    simpa [e] using congrFun (congrFun (congrFun (congrFun (congrFun h x) 0) 0) 0) 0

lemma polT_zero (x : R3) (E : Fin 3 → ℂ) : polT (fun _ _ _ _ _ => 0) x E = 0 := by
  funext i
  simp [polT]

/-- With `χ = 0` the datum itself is a small solution. -/
lemma isSmallSolT_zero {k r₀ : ℝ} (hr₀ : 0 ≤ r₀) {v : VF} (hv : IsMaxData k v) :
    IsSmallSolT (fun _ _ _ _ _ => 0) k r₀ v v := by
  obtain ⟨h1, h2, h3, h4⟩ := isSmallSolK_zero hr₀ hv
  refine ⟨h1, fun x hx => ?_, h3, h4⟩
  have := h2 x hx
  rw [polT_zero, add_zero]
  simpa using this

/-- The data hypothesis is satisfiable: it holds for `χ = χ′ = 0`, every `δ`. -/
theorem tDataClose_zero (k ρ₀ : ℝ) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (δ : ℝ) :
    TDataClose k ρ₀ r₀ δ (fun _ _ _ _ _ => 0) (fun _ _ _ _ _ => 0) := by
  intro v hv _
  refine ⟨v, v, isSmallSolT_zero hr₀ hv, isSmallSolT_zero hr₀ hv, ?_⟩
  rw [tanCurlSq_sub_self]
  positivity

end MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D
