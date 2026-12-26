/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

/-!
# Log stability of the full second-harmonic tensor `χ⁽²⁾` in Maxwell on a cube: frozen statement

Rung R0 of the line "full χ⁽²⁾ tensor in second-harmonic Maxwell" (paper step
`diffraction-tomography/shg/PAPER_STEP.md`, Theorem S, which passed an independent review with
fixes on 2026-12-26; plan `shg/LEAN_PLAN.md`). This file **fixes the statement**
`SHGStabThmS : Prop`; it is **not proved here**. Later rungs (R1 forward problem, R2 uniqueness of
small solutions, R3 Green identity and polarization, R4 the plane-wave design certificate, R5
assembly, R6 a pair with `χ ≠ χ′`) must prove exactly this statement.

Wording: to our knowledge the first stability estimate for a second-harmonic coefficient in
time-harmonic Maxwell, and for the full (anisotropic) tensor; uniqueness of an isotropic vector
`χ⁽²⁾` is known (Assylbekov–Zhou 2009.03467), and in the known-vacuum setting here full-tensor
uniqueness is a short corollary of the plane-wave design, so the claim is stability only; medium
confidence.

## The system and its scope, stated openly
* Domain: the cube `Q = (0,π)³`, perfectly conducting boundary (tangential data), vacuum
  background (`ε = ε₀`, `μ = μ₀` known; constants absorbed into the tensors).
* Unknowns: two **real** tensor fields `χ i j l` (the 2ω-channel tensor `χ(2ω;ω,ω)`) and `χo i j l`
  (the ω-channel tensor `χ(ω;−ω,2ω)`), each entry in Kerr's `KClass a M` (C⁴, support in
  `K = [a,π−a]³`, H⁴-type bounds), each symmetric in its last two indices. The antisymmetric
  `(j,l)` part is not a parameter of the system. No Kleinman symmetry, no crystal class, no relation
  between `χ` and `χo` is assumed. The paper step allows complex tensors; that is not frozen.
* System (bilinear contractions `χ(A,B)ᵢ = Σⱼₗ χᵢⱼₗ Aⱼ Bₗ`, with the conjugate in the ω channel):
  `∇×∇×u₁ − k²u₁ = 2χo(ū₁, u₂)`, `∇×∇×u₂ − 4k²u₂ = χ(u₁, u₁)` in `Q`.
* Wave number: `k > 0` with `8k²` odd, so neither `k²` (gap 1/8) nor `4k² ∈ ℤ + ½` (gap 1/2) is a
  PEC eigenvalue `|n|²` of the cube.
* **Data: only the ω channel is driven, only the 2ω channel is measured.** Small full fields `v`
  (C⁴ size `≤ ρ₀`) with `∇×∇×v = k²v` are the ω data; the 2ω data are zero. Solutions:
  `u₁, u₂ ∈ C²(Q̄)`, tangential parts `ν×u₁ = ν×v`, `ν×u₂ = 0` on `∂Q`, corrections `u₁ − v`, `u₂`
  in the `W²,𝒫` ball of radius `r₀`. Data hypothesis in Neumann-map form (as Kerr R0): small
  solutions exist for both tensor pairs and their 2ω tangential curls are `δ`-close in `L²(∂Q)`.
  R2 proves uniqueness of small solutions, so this is "the 2ω impedance maps are `δ`-close".
* Conclusion: `‖χ − χ′‖_{L²(Q)} ≤ C (log 1/δ)⁻⁴` in the **full 27-entry Frobenius norm**.
  **`χo` is not estimated here** (it enters the measured channel only at order `ε⁴`; it is not
  invisible).

Non-vacuity: shown here only for `χ = χ′` (all tensors zero, `u₁ = v`, `u₂ = 0`): `sClass_zero`,
`exists_sClass_ne_zero`, `isSmallSolS_zero`, `sDataClose_zero`. A pair with `χ ≠ χ′` is rung R6.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Filter Topology

namespace MathlibExt.Analysis.Scattering.SHGMaxwellStability3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

/-- A real tensor field `χ i j l : ℝ³ → ℝ`. -/
abbrev Tens := Fin 3 → Fin 3 → Fin 3 → R3 → ℝ

/-- The class: every entry is in Kerr's `KClass a M`, and the tensor is symmetric in its last two
indices. -/
def SClass (a M : ℝ) (χ : Tens) : Prop :=
  (∀ i j l, KClass a M (χ i j l)) ∧ ∀ i j l x, χ i j l x = χ i l j x

/-- The bilinear contraction `χ(A,B)ᵢ = Σⱼₗ χᵢⱼₗ(x) Aⱼ Bₗ` (no conjugate). -/
def tAct (χ : Tens) (x : R3) (A B : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun i => ∑ j, ∑ l, ((χ i j l x : ℝ) : ℂ) * A j * B l

/-- `(u₁, u₂)` is a small solution of the second-harmonic system for the tensors `(χ, χo)`, with
ω-data `v` and zero 2ω-data: `u₁, u₂ ∈ C²(Q̄)`,
`∇×∇×u₁ − k²u₁ = 2χo(ū₁,u₂)` and `∇×∇×u₂ − 4k²u₂ = χ(u₁,u₁)` in `Q`, `ν×u₁ = ν×v` and
`ν×u₂ = 0` on `∂Q`, and `‖u₁ − v‖_{W²,𝒫}, ‖u₂‖_{W²,𝒫} ≤ r₀`. -/
def IsSmallSolS (χ χo : Tens) (k r₀ : ℝ) (v u₁ u₂ : VF) : Prop :=
  ContDiffOn ℝ 2 u₁ cubeQc ∧ ContDiffOn ℝ 2 u₂ cubeQc ∧
    (∀ x ∈ cubeQ, curlW (curlW u₁) x - ((k ^ 2 : ℝ) : ℂ) • u₁ x =
      (2 : ℂ) • tAct χo x (fun j => (starRingEnd ℂ) (u₁ x j)) (u₂ x)) ∧
    (∀ x ∈ cubeQ, curlW (curlW u₂) x - ((4 * k ^ 2 : ℝ) : ℂ) • u₂ x = tAct χ x (u₁ x) (u₁ x)) ∧
    (∀ x ∈ cubeQc, ∀ i, (x i = 0 ∨ x i = π) → ∀ j, j ≠ i → u₁ x j = v x j ∧ u₂ x j = 0) ∧
    W2PNormLe (fun x => u₁ x - v x) r₀ ∧ W2PNormLe u₂ r₀

/-- Data hypothesis (2ω channel only), Neumann-map form: for every small ω-datum `v` there are
small solutions for `(χ, χo)` and for `(χ′, χo′)` whose 2ω tangential curls `ν×(∇×u₂)` are
`δ`-close in `L²(∂Q)`. -/
def SDataClose (k ρ₀ r₀ δ : ℝ) (χ χo χ' χo' : Tens) : Prop :=
  ∀ v, IsMaxData k v → C4LeV v ρ₀ → ∃ u₁ u₂ u₁' u₂' : VF,
    IsSmallSolS χ χo k r₀ v u₁ u₂ ∧ IsSmallSolS χ' χo' k r₀ v u₁' u₂' ∧
      tanCurlSq (fun x => u₂ x - u₂' x) ≤ δ ^ 2

/-- **Theorem S** (frozen, not proved here): log stability of the full second-harmonic tensor.
For `0 < a < π/2`, `M > 0` and `k > 0` with `8k²` odd there are a constant `C > 0` and a radius
`r₁ > 0` such that for data and solution sizes `ρ₀, r₀ ∈ (0, r₁]` there is `δ₀` with
`‖χ − χ′‖_{L²(Q)} ≤ C (log 1/δ)⁻⁴` (full 27-entry Frobenius norm) whenever the 2ω tangential-curl
maps are `δ`-close, `δ ≤ δ₀`. The ω-channel tensors `χo, χo′` are in the class but are not
estimated. `C` does not depend on `ρ₀, r₀`. -/
def SHGStabThmS : Prop :=
  ∀ a : ℝ, 0 < a → a < π / 2 → ∀ M : ℝ, 0 < M → ∀ k : ℝ, 0 < k →
    (∃ m : ℤ, 8 * k ^ 2 = 2 * m + 1) →
    ∃ C : ℝ, 0 < C ∧ ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ ρ₀ r₀ : ℝ, 0 < ρ₀ → 0 < r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧
        ∀ χ χo χ' χo' : Tens, SClass a M χ → SClass a M χo → SClass a M χ' → SClass a M χo' →
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → SDataClose k ρ₀ r₀ δ χ χo χ' χo' →
          √(∫ x in cubeQ, ∑ i, ∑ j, ∑ l, (χ i j l x - χ' i j l x) ^ 2) ≤
            C * Real.log (1 / δ) ^ (-4 : ℝ)

/-! ## Non-vacuity -/

/-- The class is not empty: `χ = 0`. -/
theorem sClass_zero (a M : ℝ) : SClass a M (fun _ _ _ _ => 0) :=
  ⟨fun _ _ _ => kClass_zero a M, fun _ _ _ _ => rfl⟩

/-- The class contains a nonzero tensor: a scaled bump in the entry `(0,0,0)` (symmetric in the
last two indices because they coincide). -/
theorem exists_sClass_ne_zero (a M : ℝ) (ha : 0 < a) (ha' : a < π / 2) (hM : 0 < M) :
    ∃ χ : Tens, SClass a M χ ∧ χ ≠ 0 := by
  obtain ⟨q, hq, hq0⟩ := exists_kClass_ne_zero a M ha ha' hM
  refine ⟨fun i j l => if i = 0 ∧ j = 0 ∧ l = 0 then q else fun _ => 0, ⟨fun i j l => ?_,
    fun i j l x => ?_⟩, fun h => hq0 ?_⟩
  · by_cases h : i = 0 ∧ j = 0 ∧ l = 0
    · simpa [h] using hq
    · simpa [h] using kClass_zero a M
  · by_cases hj : j = l
    · subst hj; rfl
    · have h1 : ¬(i = 0 ∧ j = 0 ∧ l = 0) := fun h => hj (h.2.1.trans h.2.2.symm)
      have h2 : ¬(i = 0 ∧ l = 0 ∧ j = 0) := fun h => hj (h.2.2.trans h.2.1.symm)
      simp only [h1, h2, ite_false]
  · have := congrFun (congrFun (congrFun h 0) 0) 0
    simpa using this

lemma tAct_zero (x : R3) (A B : Fin 3 → ℂ) : tAct (fun _ _ _ _ => 0) x A B = 0 := by
  funext i; simp [tAct]

lemma w2PNormLe_zero {r₀ : ℝ} (hr₀ : 0 ≤ r₀) : W2PNormLe (fun _ => 0) r₀ := by
  have h0 : ∀ j n, pecCoeff (fun _ => 0) j n = 0 := fun j n => by simp [pecCoeff]
  simp only [W2PNormLe, h0, norm_zero, mul_zero, tsum_zero, Finset.sum_const_zero]
  exact ⟨fun _ => summable_zero, hr₀⟩

/-- With all tensors zero, `(v, 0)` is a small solution. -/
lemma isSmallSolS_zero {k r₀ : ℝ} (hr₀ : 0 ≤ r₀) {v : VF} (hv : IsMaxData k v) :
    IsSmallSolS (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) k r₀ v v (fun _ => 0) := by
  refine ⟨hv.1.contDiffOn.of_le (by norm_num), contDiffOn_const, fun x hx => ?_, fun x hx => ?_,
    fun _ _ _ _ _ _ => ⟨rfl, rfl⟩, ?_, w2PNormLe_zero hr₀⟩
  · rw [curlW_curlW_eq v hx, hv.2 x, tAct_zero]
    simp
  · have h0 : ∀ i (y : R3), pdWC i (fun _ : R3 => (0 : ℂ)) y = 0 := fun i y => by simp [pdWC]
    have hc : curlW (fun (_ : R3) (_ : Fin 3) => (0 : ℂ)) = fun _ _ => 0 := by
      funext y l
      fin_cases l <;> simp [curlW, h0]
    have hc0 : curlW (fun _ : R3 => (0 : Fin 3 → ℂ)) = fun _ _ => 0 := hc
    rw [tAct_zero, hc0, hc]
    funext i
    simp
  · simpa using w2PNormLe_zero hr₀

/-- The data hypothesis is satisfiable: it holds when all four tensors are zero, every `δ`. -/
theorem sDataClose_zero (k ρ₀ : ℝ) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (δ : ℝ) :
    SDataClose k ρ₀ r₀ δ (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) (fun _ _ _ _ => 0)
      (fun _ _ _ _ => 0) := by
  intro v hv _
  refine ⟨v, fun _ => 0, v, fun _ => 0, isSmallSolS_zero hr₀ hv, isSmallSolS_zero hr₀ hv, ?_⟩
  rw [tanCurlSq_sub_self]
  positivity

/-- The wave-number hypothesis is satisfiable: `k² = 9/8` (the design of `shg/LIGHT_CERT.md`). -/
theorem exists_k_eightOdd : ∃ k : ℝ, 0 < k ∧ ∃ m : ℤ, 8 * k ^ 2 = 2 * m + 1 :=
  ⟨√(9 / 8), by positivity, 4, by rw [Real.sq_sqrt (by norm_num)]; norm_num⟩

/-- Under the hypothesis, `4k² ∈ ℤ + ½`: the 2ω channel meets Kerr's non-resonance condition with
wave number `2k`. -/
theorem twoK_half {k : ℝ} (h : ∃ m : ℤ, 8 * k ^ 2 = 2 * m + 1) :
    ∃ m : ℤ, (2 * k) ^ 2 = m + 1 / 2 := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by linarith⟩

end MathlibExt.Analysis.Scattering.SHGMaxwellStability3D
