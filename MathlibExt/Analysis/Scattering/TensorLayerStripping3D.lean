/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Layer stripping for the tensor X-ray transform, abstract outer loop (tensor rigidity rung 6b)

The level sets of `x̃ : M → ℝ` foliate `M`; `Ω_τ = {x̃ > τ}` grows as `τ` decreases. A field `f`
is a potential on `Ω_τ` (`IsPot`) when `f = d^s v` on `Ω_τ` for some `v` with the boundary
condition (`v = 0` on `∂M`). Here `d^s`, the boundary condition and the vanishing of the X-ray
transform on the family curves in `Ω_σ` (`null σ`) are abstract.

* `LocalStep`: the local step for `τ₀ < τ ≤ τ₁`, with a **uniform** step `c > 0`: a potential
  `v_τ` on `Ω_τ` and `null (τ - c)` give a potential `v_{τ-c}` on `Ω_{τ-c}` that **agrees**
  with `v_τ` on `Ω_τ`.
* `layer_stripping` (rung 6b): from a potential `v₁` on `Ω_{τ₁}` and `null σ` for
  `τ₀ - c < σ ≤ τ₁`, there is a potential `v` on `Ω_{τ₀}` with `v = v₁` on `Ω_{τ₁}`.
  The proof strips `⌈(τ₁ - τ₀)/c⌉` layers of width `c`.
* Controls, both on explicit models on `ℝ`:
  * `not_stripping_of_shrinking_step`: with a step `c_τ = τ/2 → 0` the hypotheses hold (with
    agreement) and no potential exists on `Ω_{-1}`. A uniform `c` is needed.
  * `not_stripping_without_agreement`: with a uniform step but no agreement clause, every
    potential has a potential one layer down, and no potential on `Ω_{-1}` agrees with the given
    `v₁` on `Ω_1`. The agreement clause is needed for the compatibility `v = v₁`.

Note: in this abstract form, existence of some potential on `Ω_{τ₀}` already follows from the
step without the agreement clause (iterate it); the clause is what makes the potentials
compatible, which is the form the gluing (rung 5e) supplies and the uniqueness argument uses.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy (J. Anal.
Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016)).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.TensorLayerStripping3D

open Set

variable {M V W : Type*}

/-- `Ω_τ = {x̃ > τ}`. -/
def Omega (xt : M → ℝ) (τ : ℝ) : Set M := {p | τ < xt p}

theorem Omega_anti (xt : M → ℝ) {σ τ : ℝ} (h : σ ≤ τ) : Omega xt τ ⊆ Omega xt σ :=
  fun _ hp => lt_of_le_of_lt h hp

/-- `f = d^s v` on `Ω_τ`, and `v` satisfies the boundary condition. -/
def IsPot (xt : M → ℝ) (ds : (M → V) → M → W) (bdry : (M → V) → Prop) (f : M → W) (τ : ℝ)
    (v : M → V) : Prop :=
  (∀ p ∈ Omega xt τ, f p = ds v p) ∧ bdry v

theorem IsPot.mono {xt : M → ℝ} {ds : (M → V) → M → W} {bdry : (M → V) → Prop} {f : M → W}
    {σ τ : ℝ} {v : M → V} (h : IsPot xt ds bdry f σ v) (hστ : σ ≤ τ) :
    IsPot xt ds bdry f τ v :=
  ⟨fun p hp => h.1 p (Omega_anti xt hστ hp), h.2⟩

/-- **The local step on `τ₀ < τ ≤ τ₁`, with a uniform step `c`** and the agreement clause. -/
structure LocalStep (xt : M → ℝ) (ds : (M → V) → M → W) (bdry : (M → V) → Prop) (f : M → W)
    (null : ℝ → Prop) (c τ₀ τ₁ : ℝ) : Prop where
  c_pos : 0 < c
  step : ∀ τ, τ₀ < τ → τ ≤ τ₁ → ∀ v, IsPot xt ds bdry f τ v → null (τ - c) →
    ∃ w, IsPot xt ds bdry f (τ - c) w ∧ ∀ p ∈ Omega xt τ, w p = v p

/-- **Rung 6b: layer stripping.** -/
theorem layer_stripping {xt : M → ℝ} {ds : (M → V) → M → W} {bdry : (M → V) → Prop}
    {f : M → W} {null : ℝ → Prop} {c τ₀ τ₁ : ℝ} (h : LocalStep xt ds bdry f null c τ₀ τ₁)
    (hnull : ∀ σ, τ₀ - c < σ → σ ≤ τ₁ → null σ) {v₁ : M → V}
    (h₁ : IsPot xt ds bdry f τ₁ v₁) :
    ∃ v, IsPot xt ds bdry f τ₀ v ∧ ∀ p ∈ Omega xt τ₁, v p = v₁ p := by
  have hc := h.c_pos
  set N := ⌈(τ₁ - τ₀) / c⌉₊
  -- after `n ≤ N` layers: a potential on `Ω_{τ₁ - n c}` agreeing with `v₁` on `Ω_{τ₁}`
  have key : ∀ n : ℕ, n ≤ N → ∃ w, IsPot xt ds bdry f (τ₁ - n * c) w ∧
      ∀ p ∈ Omega xt τ₁, w p = v₁ p := by
    intro n
    induction n with
    | zero => intro _; exact ⟨v₁, by simpa using h₁, fun _ _ => rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨w, hw, hwa⟩ := ih (Nat.le_of_succ_le hn)
      have hnN : (n : ℝ) < (τ₁ - τ₀) / c := by
        have := Nat.lt_of_succ_le hn
        exact (Nat.lt_ceil).1 this
      have hlt : (n : ℝ) * c < τ₁ - τ₀ := by rwa [lt_div_iff₀ hc] at hnN
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hσ : null (τ₁ - n * c - c) := hnull _ (by linarith) (by nlinarith)
      obtain ⟨w', hw', hwa'⟩ := h.step _ (by linarith) (by nlinarith) w hw hσ
      refine ⟨w', ?_, fun p hp => ?_⟩
      · have e : τ₁ - ((n + 1 : ℕ) : ℝ) * c = τ₁ - n * c - c := by push_cast; ring
        rw [e]; exact hw'
      · rw [hwa' p (Omega_anti xt (by nlinarith) hp), hwa p hp]
  obtain ⟨w, hw, hwa⟩ := key N le_rfl
  refine ⟨w, hw.mono ?_, hwa⟩
  have : (τ₁ - τ₀) / c ≤ N := Nat.le_ceil _
  rw [div_le_iff₀ hc] at this
  linarith

/-! ## Controls -/

/-- The model for the first control: `f = 1`, `d^s v = v`, boundary condition `v = 0` near
`(-∞, ε)` for some `ε > 0`; so a potential on `Ω_τ` exists exactly when `τ > 0`. -/
def bdry₁ (v : ℝ → ℝ) : Prop := ∃ ε > 0, ∀ p < ε, v p = 0

/-- **Control: a shrinking step is not enough.** With `c_τ = τ / 2` for `τ > 0` (and `1`
otherwise) the step holds with agreement, `v₁` is a potential on `Ω_1`, and no potential exists
on `Ω_{-1}`. -/
theorem not_stripping_of_shrinking_step :
    let cτ : ℝ → ℝ := fun τ => if 0 < τ then τ / 2 else 1
    let v₁ : ℝ → ℝ := fun p => if 1 / 2 < p then 1 else 0
    (∀ τ, 0 < cτ τ) ∧
    (∀ τ v, IsPot id (fun v => v) bdry₁ (fun _ => (1 : ℝ)) τ v →
      ∃ w, IsPot id (fun v => v) bdry₁ (fun _ => (1 : ℝ)) (τ - cτ τ) w ∧
        ∀ p ∈ Omega id τ, w p = v p) ∧
    IsPot id (fun v => v) bdry₁ (fun _ => (1 : ℝ)) 1 v₁ ∧
    ¬ ∃ v, IsPot id (fun v => v) bdry₁ (fun _ => (1 : ℝ)) (-1) v := by
  intro cτ v₁
  -- a potential on `Ω_τ` forces `τ > 0`
  have pos : ∀ τ v, IsPot id (fun v => v) bdry₁ (fun _ => (1 : ℝ)) τ v → 0 < τ := by
    rintro τ v ⟨hf, ε, hε, h0⟩
    by_contra hτ; replace hτ := not_lt.1 hτ
    have h1 := hf (min (ε / 2) 1) (by simp [Omega]; constructor <;> linarith)
    have h2 := h0 (min (ε / 2) 1) (by have := min_le_left (ε / 2) 1; linarith)
    simp only at h1; rw [h2] at h1; norm_num at h1
  refine ⟨fun τ => ?_, fun τ v hv => ?_, ⟨fun p hp => ?_, 1 / 2, by norm_num, fun p hp => ?_⟩,
    fun ⟨v, hv⟩ => absurd (pos _ v hv) (by norm_num)⟩
  · simp only [cτ]; split_ifs with h <;> linarith
  · have hτ := pos τ v hv
    have e : τ - cτ τ = τ / 2 := by simp only [cτ, hτ, ↓reduceIte]; ring
    refine ⟨fun p => if τ / 2 < p then 1 else 0, ⟨fun p hp => ?_, τ / 2, by linarith,
      fun p hp => ?_⟩, fun p hp => ?_⟩
    · rw [e] at hp; simp only [Omega, id, mem_ofPred_eq] at hp; simp [hp]
    · simp [not_lt.2 hp.le]
    · simp only [Omega, id, mem_ofPred_eq] at hp
      have := hv.1 p hp
      simp only at this
      rw [← this]; simp [show τ / 2 < p by linarith]
  · simp only [Omega, id, mem_ofPred_eq] at hp
    have : (2 : ℝ)⁻¹ < p := by norm_num; linarith
    simp [v₁, this]
  · have : ¬ (2 : ℝ)⁻¹ < p := by norm_num; linarith
    simp [v₁, this]

/-- The model for the second control: `d^s v` records the jumps of `v` to the right, `f = 0`,
boundary condition `v 0 = 0`. A potential on `Ω_τ` is constant on `(τ, ∞)`, and `0` there when
`τ < 0`. -/
def ds₂ (v : ℝ → ℝ) (p : ℝ) : ℝ → ℝ := fun q => if p < q then v q - v p else 0

/-- **Control: the agreement clause is needed.** With the uniform step `c = 1` but no agreement
clause, every potential has a potential one layer down (the zero field), `v₁` is a potential on
`Ω_1`, and no potential on `Ω_{-1}` agrees with `v₁` on `Ω_1`. -/
theorem not_stripping_without_agreement :
    let v₁ : ℝ → ℝ := fun p => if 1 / 2 < p then 1 else 0
    (∀ τ v, IsPot id ds₂ (fun v => v 0 = 0) (fun _ _ => (0 : ℝ)) τ v →
      ∃ w, IsPot id ds₂ (fun v => v 0 = 0) (fun _ _ => (0 : ℝ)) (τ - 1) w) ∧
    IsPot id ds₂ (fun v => v 0 = 0) (fun _ _ => (0 : ℝ)) 1 v₁ ∧
    ¬ ∃ v, IsPot id ds₂ (fun v => v 0 = 0) (fun _ _ => (0 : ℝ)) (-1) v ∧
      ∀ p ∈ Omega id 1, v p = v₁ p := by
  intro v₁
  refine ⟨fun τ v _ => ⟨fun _ => 0, fun p _ => ?_, rfl⟩, ⟨fun p hp => ?_, by simp [v₁]⟩, ?_⟩
  · funext q; simp [ds₂]
  · simp only [Omega, id, mem_ofPred_eq] at hp
    funext q; simp only [ds₂]
    split_ifs with hq
    · have h1 : (2 : ℝ)⁻¹ < q := by norm_num; linarith
      have h2 : (2 : ℝ)⁻¹ < p := by norm_num; linarith
      simp [v₁, h1, h2]
    · rfl
  · rintro ⟨v, ⟨hf, h0⟩, hag⟩
    have h1 := congrFun (hf 0 (by simp [Omega])) 2
    simp only [ds₂, show (0 : ℝ) < 2 by norm_num, ↓reduceIte, h0, sub_zero] at h1
    have h2 := hag 2 (by simp [Omega])
    rw [← h1] at h2
    norm_num [v₁] at h2

end MathlibExt.Analysis.Scattering.TensorLayerStripping3D
