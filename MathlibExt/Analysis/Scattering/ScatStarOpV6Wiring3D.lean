/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatBoxOverlapOp3D
public import MathlibExt.Analysis.Scattering.ScatStarOpAssembly3D

/-!
# Wiring the box-overlap term into `star_op_assembly`, and the v6 bookkeeping (rung 4f-A)

`ScatBoxOverlapOp3D.overlap_gauge_shape` bounds ONE overlap term `ψ_k² (Op_k − Op_j)(φ_j u)`
(one neighbour `k`, one output row `i`) in 4e-op's `H¹` norm (`halfWeight 1`). The hypothesis
`hgauge` (H-GF) of `ScatStarOpAssembly3D.star_op_assembly` is about the whole box term in the
assembly's single weight `w_F`, `w_F(ν)² = F² + 4π²‖ν‖²` (INTERFACE_4F, conversion C1). This file

* sums the overlap terms over the near neighbours `k ∈ nb` of box `j` (at most `Kn` of them; `Kn`
  is the near count `N(τ)` of INTERFACE_4F v6, 63 for the bare neighbour set) and over the six
  output rows, by Cauchy–Schwarz pointwise in frequency (`wSq_sum_le`);
* converts the weight `halfWeight 1 → w_F` with the factor `max(F², 4)` (`wSq_wF_le`, the C1
  inequality, proved here pointwise so that this file does not depend on 4f-C's branch);
* states the result in the exact shape of H-GF: `boxOverlapH1 ≤ (C/R + C x_j R) √N_j` with
  `C = √6 · Kn · max(F, 2) · C_g` and `C_g` the constant of `overlap_gauge_shape`
  (`overlap_HGF`), and `hgf_add` adds it to the other gauge-freezing pieces.

The v6 bookkeeping (INTERFACE_4F v6, 16:55Z) needs no change to the absorption core; it is a
re-reading of the constants:

* near / `χ̃_j` / `M`: `N_j` is the norm over the near boxes of `j` (the `χ̃_j` of v6) and
  `M = N(τ) Λ Λ′` in H-ovl. These are inputs of `star_op_assembly` and need no lemma.
* NormalFreeze in the `τR` range has the shape `(C_n/R + C_n τ x_j R) √N_j`
  (`NormalFreezeTau`); it implies the old shape with `C_n max(1, τ)` (`normalFreeze_of_tau`).
* Parameter order `F → τ → R → δ₀`: `star_op_assembly_v6` takes `NormalFreezeTau`, the threshold
  `R₀ = absorbR0 C_* M C_c (C_n max(1,τ)) C_g C_o` (every constant fixed once `F` and `τ` are), and
  the collar `x_j ≤ 1/(R R₀)`; the other upper bounds on `δ₀` of v6 (`1/(c τ R²)`, `1/(136 R)`)
  are conditions of the lemmas that PRODUCE the hypotheses, and only shrink `δ₀`.

As far as we know nothing here is new; it is bookkeeping for the route of Stefanov–Uhlmann–Vasy.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ScatStarOpV6Wiring3D

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.GaugeOpTrue3D (trueOp)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (wSq WInt halfWeight)
open MathlibExt.Analysis.Scattering.ScatBoxOverlapOp3D (trueOpM jwInv overlap_gauge_shape
  h1_overlap_le)
open MathlibExt.Analysis.Scattering.ScatStarOpAssembly3D (NormalFreeze absorbR0
  star_op_assembly_delta)
open MeasureTheory Real

local notation "L2" => Lp (α := E3) ℂ 2 (volume : Measure E3)
local notation "𝓕₂" => Lp.fourierTransformₗᵢ E3 ℂ

/-! ## The assembly's weight and the C1 conversion -/

/-- The assembly's single `H¹` weight (INTERFACE_4F, C1): `w_F(ν)² = F² + 4π²‖ν‖²`. -/
def wF (F : ℝ) (ν : E3) : ℝ := √(F ^ 2 + 4 * π ^ 2 * ‖ν‖ ^ 2)

theorem wF_sq (F : ℝ) (ν : E3) : wF F ν ^ 2 = F ^ 2 + 4 * π ^ 2 * ‖ν‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem halfWeight_one_sq (ν : E3) : halfWeight 1 ν ^ 2 = 1 + π ^ 2 * ‖ν‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- C1 pointwise: `w_F² ≤ max(F², 4) · (1 + π²‖ν‖²)`. -/
theorem wF_sq_le (F : ℝ) (ν : E3) :
    wF F ν ^ 2 ≤ max (F ^ 2) 4 * halfWeight 1 ν ^ 2 := by
  rw [wF_sq, halfWeight_one_sq]
  have h1 : F ^ 2 ≤ max (F ^ 2) 4 := le_max_left _ _
  have h2 : (4 : ℝ) ≤ max (F ^ 2) 4 := le_max_right _ _
  have h3 : 0 ≤ π ^ 2 * ‖ν‖ ^ 2 := by positivity
  nlinarith

theorem max_sq_eq (F : ℝ) (hF : 0 ≤ F) : max (F ^ 2) 4 = max F 2 ^ 2 := by
  rcases le_total F 2 with h | h
  · have h4 : F ^ 2 ≤ 4 := by nlinarith [mul_le_mul h h hF (by norm_num : (0:ℝ) ≤ 2)]
    rw [max_eq_right h4, max_eq_right h]; norm_num
  · rw [max_eq_left h, max_eq_left]; nlinarith

/-- C1 for the squared norm: `WInt` and `wSq` pass from `halfWeight 1` to `w_F` with the factor
`max(F², 4)`. -/
theorem wSq_wF_le (F : ℝ) {g : L2} (hg : WInt (halfWeight 1) g) :
    WInt (wF F) g ∧ wSq (wF F) g ≤ max (F ^ 2) 4 * wSq (halfWeight 1) g := by
  have hle : ∀ ξ, wF F ξ ^ 2 * ‖(g : E3 → ℂ) ξ‖ ^ 2 ≤
      max (F ^ 2) 4 * (halfWeight 1 ξ ^ 2 * ‖(g : E3 → ℂ) ξ‖ ^ 2) := fun ξ => by
    have := mul_le_mul_of_nonneg_right (wF_sq_le F ξ) (sq_nonneg ‖(g : E3 → ℂ) ξ‖)
    linarith
  have hint : Integrable (fun ξ => wF F ξ ^ 2 * ‖(g : E3 → ℂ) ξ‖ ^ 2) := by
    refine (hg.const_mul (max (F ^ 2) 4)).mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
    · have hm : AEStronglyMeasurable (fun ξ => ‖(g : E3 → ℂ) ξ‖ ^ 2) :=
        ((Lp.aestronglyMeasurable g).norm.pow 2)
      have hw : Continuous (fun ξ => wF F ξ ^ 2) := by
        unfold wF; fun_prop
      exact hw.aestronglyMeasurable.mul hm
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hle ξ
  refine ⟨hint, ?_⟩
  unfold wSq
  rw [← integral_const_mul]
  exact integral_mono hint (hg.const_mul _) hle

/-! ## Summing over neighbours -/

/-- **Cauchy–Schwarz over a finite family**, in any weight: for `g = Σ_{k∈s} g_k` with each `g_k`
`w`-integrable, `wSq w (Σ g_k) ≤ #s · Σ wSq w g_k`. -/
theorem wSq_sum_le {κ : Type*} (s : Finset κ) (w : E3 → ℝ) (g : κ → L2)
    (hg : ∀ k ∈ s, WInt w (g k)) :
    wSq w (∑ k ∈ s, g k) ≤ s.card * ∑ k ∈ s, wSq w (g k) := by
  unfold wSq
  have hae : ((∑ k ∈ s, g k : L2) : E3 → ℂ) =ᵐ[volume] fun ξ => ∑ k ∈ s, (g k : E3 → ℂ) ξ :=
    (Lp.coeFn_finsetSum s g).trans (Filter.Eventually.of_forall fun ξ => by simp)
  have hint : Integrable (fun ξ => (s.card : ℝ) *
      ∑ k ∈ s, w ξ ^ 2 * ‖(g k : E3 → ℂ) ξ‖ ^ 2) :=
    (integrable_finsetSum s fun k hk => hg k hk).const_mul _
  rw [← integral_finsetSum s (fun k hk => hg k hk), ← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ => by positivity) hint ?_
  filter_upwards [hae] with ξ hξ
  rw [hξ]
  have h1 : ‖∑ k ∈ s, (g k : E3 → ℂ) ξ‖ ≤ ∑ k ∈ s, ‖(g k : E3 → ℂ) ξ‖ := norm_sum_le _ _
  have h2 : (∑ k ∈ s, ‖(g k : E3 → ℂ) ξ‖) ^ 2 ≤ s.card * ∑ k ∈ s, ‖(g k : E3 → ℂ) ξ‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h3 : ‖∑ k ∈ s, (g k : E3 → ℂ) ξ‖ ^ 2 ≤ s.card * ∑ k ∈ s, ‖(g k : E3 → ℂ) ξ‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have e : (s.card : ℝ) * ∑ k ∈ s, w ξ ^ 2 * ‖(g k : E3 → ℂ) ξ‖ ^ 2 =
      w ξ ^ 2 * ((s.card : ℝ) * ∑ k ∈ s, ‖(g k : E3 → ℂ) ξ‖ ^ 2) := by
    rw [← Finset.mul_sum]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)

/-! ## The box term and H-GF -/

/-- Row `i` of the overlap part of box `j`'s gauge-freezing term: the sum over the near neighbours
`k ∈ nb` of `trueOpM ⟨G_k ·⟩⁻³ − trueOp` (box `k`'s middle read in box `j`'s coordinates by
`boxMiddle_in_j`, with `G_k = (A_k⁻¹)ᵀ`; `α k` carries box `k`'s cut-off `ψ_k²`). -/
def boxOverlap {κ : Type*} (F : ℝ) (nb : Finset κ) (G : κ → E3 →L[ℝ] E3)
    (α : κ → Option (Fin 3) → Fin 6 → Fin 3 → E3 → ℂ)
    (β : Option (Fin 3) → Fin 3 → Fin 6 → E3 → ℂ) (u : Fin 6 → L2) (i : Fin 6) : L2 :=
  ∑ k ∈ nb, (trueOpM (fun ν => jwInv F (G k ν)) (α k) β u i - trueOp F (α k) β u i)

/-- Its norm in the assembly's box `H¹` (weight `w_F`, all six rows): this is the overlap part of
`gj j` in `star_op_assembly`. -/
def boxOverlapH1 {κ : Type*} (F : ℝ) (nb : Finset κ) (G : κ → E3 →L[ℝ] E3)
    (α : κ → Option (Fin 3) → Fin 6 → Fin 3 → E3 → ℂ)
    (β : Option (Fin 3) → Fin 3 → Fin 6 → E3 → ℂ) (u : Fin 6 → L2) : ℝ :=
  √(∑ i, wSq (wF F) (𝓕₂ (boxOverlap F nb G α β u i)))

/-- The constant of `overlap_gauge_shape`. -/
def cgOne (F Cε B K₀ K₁ : ℝ) : ℝ :=
  48 * 168 * Cε * B * √6 * √(K₀ ^ 2 + 3 * (K₀ + K₁ * (1 / F)) ^ 2 / 4)

/-- The H-GF constant of the whole overlap part: `√6 · Kn · max(F, 2) · C_g`. -/
def cgOvl (F Kn Cε B K₀ K₁ : ℝ) : ℝ := √6 * Kn * max F 2 * cgOne F Cε B K₀ K₁

/-- **The overlap part of H-GF.** Box `j` (base point `x`, scale `R`, near neighbours `nb`, at most
`Kn` of them). For every `k ∈ nb`: `‖G_k − 1‖ ≤ ε ≤ 1/4`, `ε ≤ C_ε x R`, and box `k`'s outer
coefficients `α k` satisfy 4e-op's bounds with the SAME `K₀, K₁` (the cut-offs `ψ_k²` are uniform).
With `Σ_l ‖u_l‖² ≤ N` (`N = N_j`), the overlap part of box `j`'s gauge-freezing term satisfies
`boxOverlapH1 ≤ (C/R + C x R) √N`, `C = cgOvl`, which is the shape of `hgauge`. -/
theorem overlap_HGF {κ : Type*} {F : ℝ} (hF : 1 ≤ F) {ε Cε x R N Kn : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 4) (hεx : ε ≤ Cε * x * R) (hCε : 0 ≤ Cε) (hR : 0 < R) (hx0 : 0 ≤ x)
    (nb : Finset κ) (hKn : (nb.card : ℝ) ≤ Kn) {G : κ → E3 →L[ℝ] E3}
    (hG : ∀ k ∈ nb, ‖G k - ContinuousLinearMap.id ℝ E3‖ ≤ ε)
    {α : κ → Option (Fin 3) → Fin 6 → Fin 3 → E3 → ℂ}
    {β : Option (Fin 3) → Fin 3 → Fin 6 → E3 → ℂ} {K₀ K₁ B : ℝ}
    (hα : ∀ k ∈ nb, ∀ o i l, Differentiable ℝ (α k o i l))
    (hα0 : ∀ k ∈ nb, ∀ o i l x, ‖α k o i l x‖ ≤ K₀)
    (hα1 : ∀ k ∈ nb, ∀ o i l x, ‖fderiv ℝ (α k o i l) x‖ ≤ K₁)
    (hβm : ∀ o l j, AEStronglyMeasurable (β o l j)) (hβ : ∀ o l j x, ‖β o l j x‖ ≤ B)
    (u : Fin 6 → L2) (hN : ∑ j, ‖u j‖ ^ 2 ≤ N) :
    boxOverlapH1 F nb G α β u ≤
      (cgOvl F Kn Cε B K₀ K₁ / R + cgOvl F Kn Cε B K₀ K₁ * x * R) * √N := by
  have hF0 : 0 ≤ F := by linarith
  have hB : 0 ≤ B := (norm_nonneg _).trans (hβ none 0 0 0)
  have hN0 : 0 ≤ N := (Finset.sum_nonneg fun j _ => sq_nonneg ‖u j‖).trans hN
  have hx : 0 ≤ x * R := mul_nonneg hx0 hR.le
  set D : κ → Fin 6 → L2 := fun k i =>
    trueOpM (fun ν => jwInv F (G k ν)) (α k) β u i - trueOp F (α k) β u i with hD
  set b : ℝ := (cgOne F Cε B K₀ K₁ / R + cgOne F Cε B K₀ K₁ * x * R) * √N with hb
  have hc1 : 0 ≤ cgOne F Cε B K₀ K₁ := by unfold cgOne; positivity
  have hb0 : 0 ≤ b := by
    rw [hb]
    have : 0 ≤ cgOne F Cε B K₀ K₁ * x * R := by rw [mul_assoc]; exact mul_nonneg hc1 hx
    positivity
  have hbN : b = (cgOne F Cε B K₀ K₁ / R + cgOne F Cε B K₀ K₁ * x * R) * √N := hb
  clear_value b
  have hKn0 : 0 ≤ Kn := (Nat.cast_nonneg _).trans hKn
  have hmax : 0 ≤ max (F ^ 2) 4 := le_max_of_le_right (by norm_num)
  -- per (k, i): the `w_F` bound and integrability
  have hper : ∀ k ∈ nb, ∀ i, WInt (wF F) (𝓕₂ (D k i)) ∧
      wSq (wF F) (𝓕₂ (D k i)) ≤ max (F ^ 2) 4 * b ^ 2 := by
    intro k hk i
    have hw1 := (h1_overlap_le hF hε0 hε (hG k hk) (hα k hk) (hα0 k hk) (hα1 k hk) hβm hβ u i).1
    have hs : √(wSq (halfWeight 1) (𝓕₂ (D k i))) ≤ b := by
      have := overlap_gauge_shape hF hε0 hε hεx hCε hR (hG k hk) (hα k hk) (hα0 k hk) (hα1 k hk)
        hβm hβ u hN i
      rw [hb]; unfold cgOne; exact this
    have hnn : 0 ≤ wSq (halfWeight 1) (𝓕₂ (D k i)) :=
      integral_nonneg fun ξ => by positivity
    have hsq : wSq (halfWeight 1) (𝓕₂ (D k i)) ≤ b ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
      rwa [Real.sq_sqrt hnn] at this
    obtain ⟨hi, hle⟩ := wSq_wF_le F hw1
    exact ⟨hi, hle.trans (mul_le_mul_of_nonneg_left hsq hmax)⟩
  -- per row: sum over the neighbours
  have hrow : ∀ i, wSq (wF F) (𝓕₂ (boxOverlap F nb G α β u i)) ≤
      Kn ^ 2 * max (F ^ 2) 4 * b ^ 2 := by
    intro i
    have e : 𝓕₂ (boxOverlap F nb G α β u i) = ∑ k ∈ nb, 𝓕₂ (D k i) := by
      unfold boxOverlap; rw [map_sum]
    rw [e]
    refine (wSq_sum_le nb (wF F) (fun k => 𝓕₂ (D k i)) fun k hk => (hper k hk i).1).trans ?_
    have hsum : ∑ k ∈ nb, wSq (wF F) (𝓕₂ (D k i)) ≤ nb.card * (max (F ^ 2) 4 * b ^ 2) := by
      have := Finset.sum_le_sum fun k hk => (hper k hk i).2
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    have hc0 : (0 : ℝ) ≤ nb.card := Nat.cast_nonneg _
    have hmb : 0 ≤ max (F ^ 2) 4 * b ^ 2 := by positivity
    calc (nb.card : ℝ) * ∑ k ∈ nb, wSq (wF F) (𝓕₂ (D k i))
        ≤ nb.card * (nb.card * (max (F ^ 2) 4 * b ^ 2)) := mul_le_mul_of_nonneg_left hsum hc0
      _ ≤ Kn * (Kn * (max (F ^ 2) 4 * b ^ 2)) := by
          apply mul_le_mul hKn _ (by positivity) hKn0
          exact mul_le_mul_of_nonneg_right hKn hmb
      _ = Kn ^ 2 * max (F ^ 2) 4 * b ^ 2 := by ring
  -- all six rows
  have htot : ∑ i, wSq (wF F) (𝓕₂ (boxOverlap F nb G α β u i)) ≤
      (√6 * Kn * max F 2 * b) ^ 2 := by
    calc ∑ i, wSq (wF F) (𝓕₂ (boxOverlap F nb G α β u i))
        ≤ ∑ _i : Fin 6, Kn ^ 2 * max (F ^ 2) 4 * b ^ 2 := Finset.sum_le_sum fun i _ => hrow i
      _ = (√6 * Kn * max F 2 * b) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, max_sq_eq F hF0]
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
          norm_num; ring
  unfold boxOverlapH1
  calc √(∑ i, wSq (wF F) (𝓕₂ (boxOverlap F nb G α β u i)))
      ≤ √((√6 * Kn * max F 2 * b) ^ 2) := Real.sqrt_le_sqrt htot
    _ = √6 * Kn * max F 2 * b := Real.sqrt_sq (by
          have : 0 ≤ max F 2 := le_max_of_le_right (by norm_num)
          exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hKn0) this) hb0)
    _ = (cgOvl F Kn Cε B K₀ K₁ / R + cgOvl F Kn Cε B K₀ K₁ * x * R) * √N := by
          rw [hbN]; unfold cgOvl; ring

/-- H-GF is additive: the overlap part and the other gauge-freezing parts (4e-op's `locErr`, the
box-wise commutators folded into H-GF) add, with `C_g = C₁ + C₂`. -/
theorem hgf_add {g g₁ g₂ C₁ C₂ R x N : ℝ} (h : g ≤ g₁ + g₂)
    (h₁ : g₁ ≤ (C₁ / R + C₁ * x * R) * √N) (h₂ : g₂ ≤ (C₂ / R + C₂ * x * R) * √N) :
    g ≤ ((C₁ + C₂) / R + (C₁ + C₂) * x * R) * √N := by
  have e : ((C₁ + C₂) / R + (C₁ + C₂) * x * R) * √N =
      (C₁ / R + C₁ * x * R) * √N + (C₂ / R + C₂ * x * R) * √N := by ring
  rw [e]; linarith

/-! ## The v6 bookkeeping -/

/-- **NormalFreeze in the `τR` range** (INTERFACE_4F v6 item 1): near now reaches `dsc < τR`, so the
`x_j R` term carries a factor `τ`. -/
def NormalFreezeTau {ι : Type*} (s : Finset ι) (C τ R : ℝ) (x N n : ι → ℝ) : Prop :=
  ∀ j ∈ s, n j ≤ (C / R + C * τ * x j * R) * √(N j)

/-- The `τ` shape implies the original shape with `C max(1, τ)`. -/
theorem normalFreeze_of_tau {ι : Type*} {s : Finset ι} {C τ R : ℝ} {x N n : ι → ℝ}
    (hC : 0 ≤ C) (hR : 0 < R) (hx : ∀ j ∈ s, 0 ≤ x j) (h : NormalFreezeTau s C τ R x N n) :
    NormalFreeze s (C * max 1 τ) R x N n := by
  intro j hj
  refine (h j hj).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have h1 : (1 : ℝ) ≤ max 1 τ := le_max_left _ _
  have h2 : τ ≤ max 1 τ := le_max_right _ _
  have hxR : 0 ≤ x j * R := mul_nonneg (hx j hj) hR.le
  have a : C / R ≤ C * max 1 τ / R :=
    div_le_div_of_nonneg_right (by nlinarith) hR.le
  have b : C * τ * x j * R ≤ C * max 1 τ * x j * R := by
    have := mul_le_mul_of_nonneg_left h2 hC
    have := mul_le_mul_of_nonneg_right this hxR
    linarith [mul_assoc (C * τ) (x j) R, mul_assoc (C * max 1 τ) (x j) R]
  linarith

/-- **`(★op)` with the v6 shapes**, parameter order `F → τ → R → δ₀`. All constants (`C_*`, `M =
N(τ)ΛΛ′`, `C_c`, `C_n`, `C_g`, `C_o`) are fixed once `F` and `τ` are; NormalFreeze is taken in its
`τ` shape; `R ≥ R₀ := absorbR0 C_* M C_c (C_n max(1,τ)) C_g C_o`, and the collar is
`0 ≤ x_j ≤ 1/(R R₀)`. N4's tail (v4) enters only through `hfroz` (`C_*` there is `2 C_s`). -/
theorem star_op_assembly_v6 {ι : Type*} (s : Finset ι)
    {U A M Cs Kout R Cc Cn τ Cg Co : ℝ} {x Uj Nj fj aj cj nj gj oj : ι → ℝ}
    (hU0 : 0 ≤ U) (hM : 0 ≤ M) (hCs : 0 ≤ Cs) (hCc : 0 ≤ Cc) (hCn : 0 ≤ Cn) (hCg : 0 ≤ Cg)
    (hCo : 0 ≤ Co)
    (hN0 : ∀ j ∈ s, 0 ≤ Nj j) (hf0 : ∀ j ∈ s, 0 ≤ fj j) (hc0 : ∀ j ∈ s, 0 ≤ cj j)
    (hn0 : ∀ j ∈ s, 0 ≤ nj j) (hg0 : ∀ j ∈ s, 0 ≤ gj j) (hx0 : ∀ j ∈ s, 0 ≤ x j)
    (hpou : U ≤ ∑ j ∈ s, Uj j)
    (hovl : ∑ j ∈ s, Nj j ≤ M * U)
    (hfroz : ∀ j ∈ s, Uj j ≤ Cs ^ 2 * fj j ^ 2)
    (hdec : ∀ j ∈ s, fj j ≤ aj j + cj j + nj j + gj j + oj j)
    (hcomm : ∀ j ∈ s, cj j ≤ Cc / R * √(Nj j))
    (hnormal : NormalFreezeTau s Cn τ R x Nj nj)
    (hgauge : ∀ j ∈ s, gj j ≤ (Cg / R + Cg * x j * R) * √(Nj j))
    (hoff : ∑ j ∈ s, oj j ^ 2 ≤ Co ^ 2 * U / R ^ 2)
    (hout : ∑ j ∈ s, aj j ^ 2 ≤ Kout * A)
    (hR : absorbR0 Cs M Cc (Cn * max 1 τ) Cg Co ≤ R)
    (hδ : ∀ j ∈ s, x j ≤ 1 / (R * absorbR0 Cs M Cc (Cn * max 1 τ) Cg Co)) :
    U ≤ 6 * Cs ^ 2 * Kout * A := by
  have hCn' : 0 ≤ Cn * max 1 τ := mul_nonneg hCn (le_max_of_le_left zero_le_one)
  have hR₀ : 0 < absorbR0 Cs M Cc (Cn * max 1 τ) Cg Co :=
    MathlibExt.Analysis.Scattering.ScatStarOpAssembly3D.absorbR0_pos hCs (by positivity) hCo
  exact star_op_assembly_delta s hU0 hM hCs hCc hCn' hCg hCo hN0 hf0 hc0 hn0 hg0 hx0 hpou hovl
    hfroz hdec hcomm (normalFreeze_of_tau hCn (hR₀.trans_le hR) hx0 hnormal) hgauge hoff hout hR hδ

end MathlibExt.Analysis.Scattering.ScatStarOpV6Wiring3D
