/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCWideAnnulusChain

/-!
# Box mixing for the re-rooted weight from single-current mixing (P35-C7a)

#122 reduced 4D triviality on wide super-exponential annuli to four named Props, one of them
#112's `InfVol4ReRootedBoxMixing` at `ρout = ρin^m`: mixing between the currents inside
`B(u, ρin)` and outside `B(u, ρout)` for the four-current weight **conditioned** on
`x₁ ↔ u` and `x₃ ↔ u`. This file reduces it to ADC 2021 Thm 6.4 for a **single** current.

## 1. Only sum events are needed (proved)

#122's wide shell event depends on the four-current only through the two summed currents
`n₁ + n₁'`, `n₂ + n₂'`. `InfVol4ReRootedSumBoxMixing` is #112's Prop restricted to inner and
outer events of the summed currents (implied by #112's, `sumBoxMixing_of_boxMixing`), and
`evOuterMixing_of_sumBoxMixing` feeds it into #115's chain for any *sum-local* family
(`IvEvSumLocal`); the wide shell family is sum-local (`ivWideShellEv_sumLocal`,
`ivGeo_sumLocal`). Headlines `adc_4d_infinite_volume_block_wick_of_sumLocalBlockEv`,
`adc_4d_infinite_volume_block_wick_of_wideAnnuli_sumMixing`.

## 2. The conditioning cancels on sum events (proved; the planner's claim, checked)

`wInt_reRootedWeight_sumEvent`: by the switching lemma applied to each double current (with the
other one fixed), for every event `Q` of the two sums
`Z^{A₁,∅,A₂,∅}[x₁ ↔ u, x₃ ↔ u, Q] = Z^{A₁∆x₁u, x₁u, A₂∆x₃u, x₃u}[Q]`.
With `A₁ = {x₁,x₂}`, `A₂ = {x₃,x₄}` the right side is the **unconditioned** product of four
single currents with sources `{x₂,u}, {x₁,u}, {x₄,u}, {x₃,u}` (`pairSrc_symmDiff_pairSrc`).
The identity is false for general events of the four individual currents (switching moves
weight between `n₁` and `n₁'`), which is why section 1 restricts to sums first.

## 3. Product subadditivity of rectangle mixing (proved)

`innerOuterDefect_prodW_le`: if two weights each have inner/outer defect `≤ εᵢ Zᵢ` for **all**
events, their product has defect `≤ (ε₁ + ε₂) Z₁ Z₂` for all events of the pair, not only
product events (hybrid argument: decouple the first factor at each fixed second coordinate, then
the second at each fixed pair of first coordinates). Iterated: `innerOuterDefect_fourCurrent_le`.
No total-variation norm is needed; Thm 6.4's rectangle form suffices.

## 4. The reduction (proved)

`sumBoxMixing_of_singleCurrent`: `InfVol4SingleCurrentBoxMixing` (`ε`, Thm 6.4 with `t = s = 1`
for a source `x` with `|x - u|_∞ ≥ ρout`) and `InfVol4SourceBufferWeight` (`η'`, the weight of
the points `u` within `ρout` of a source) give sum box mixing with `δ = 4ε + η'`.
Headlines `adc_4d_infinite_volume_block_wick_of_wideAnnuli_singleCurrent` (#122's blocks) and
`adc_4d_infinite_volume_block_wick_of_trimmedAnnuli_singleCurrent` (top block dropped).

## The buffer zone and the trimmed blocks

#122's `InfVol4BadSourceWeight` cannot carry the buffer zone: its `Good` predicate sees only
`x₁, x₃, u`, and the buffer needs all four sources, so it is a separate Prop here. On #122's top
block `ρout` can be as large as `L`, and the share of the tree weight within `ρout` of a source
is heuristically `(ρout / L)²` (not machine-checked), so `η' → 0` is not expected there.
`ivGeoIndexTrim` drops the top block; on it `ρout^{m²} ≤ L` (`ivGeoOut_pow_le`).

## Named Props (each with a proved trivial value)

* `InfVol4ReRootedSumBoxMixing` (`δ ≡ 1`), `InfVol4SingleCurrentBoxMixing` (`ε ≡ 1`),
  `InfVol4SourceBufferWeight` (`η' ≡ 1`).

## What stays open

`ε → 0` is ADC Thm 6.4 for one current in the finite boxes `B_n`, uniformly in `n` eventually
and over the chosen blocks (ADC state it for `Z^d`; the finite-volume uniform form was not checked
against the text, arXiv being unreachable from this container). `η' → 0` on the trimmed blocks.

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235 (arXiv:1912.07973), §6.
-/

@[expose] public section

open Filter Finset
open scoped symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-! ## A. Abstract: product subadditivity of rectangle mixing -/

section Product

variable {Ω₁ Ω₂ α₁ α₂ β₁ β₂ : Type*}

/-- The product weight `w₁ ⊗ w₂`. -/
def prodW (w₁ : Ω₁ → ℝ) (w₂ : Ω₂ → ℝ) (p : Ω₁ × Ω₂) : ℝ := w₁ p.1 * w₂ p.2

lemma prodW_nonneg {w₁ : Ω₁ → ℝ} {w₂ : Ω₂ → ℝ} (h0₁ : ∀ a, 0 ≤ w₁ a) (h0₂ : ∀ b, 0 ≤ w₂ b)
    (p : Ω₁ × Ω₂) : 0 ≤ prodW w₁ w₂ p :=
  mul_nonneg (h0₁ p.1) (h0₂ p.2)

lemma summable_prodW {w₁ : Ω₁ → ℝ} {w₂ : Ω₂ → ℝ} (hw₁ : Summable w₁) (hw₂ : Summable w₂)
    (h0₁ : ∀ a, 0 ≤ w₁ a) (h0₂ : ∀ b, 0 ≤ w₂ b) : Summable (prodW w₁ w₂) :=
  Summable.mul_of_nonneg hw₁ hw₂ h0₁ h0₂

/-- **Fubini, first factor outside.** -/
lemma wInt_prodW_left {w₁ : Ω₁ → ℝ} {w₂ : Ω₂ → ℝ} (hw₁ : Summable w₁) (hw₂ : Summable w₂)
    (h0₁ : ∀ a, 0 ≤ w₁ a) (h0₂ : ∀ b, 0 ≤ w₂ b) {f : Ω₁ × Ω₂ → ℝ} {C : ℝ}
    (hf : ∀ p, |f p| ≤ C) :
    wInt (prodW w₁ w₂) f = ∑' a, w₁ a * wInt w₂ (fun b => f (a, b)) := by
  have hs : Summable fun p => prodW w₁ w₂ p * f p :=
    summable_mul_of_abs_le (summable_prodW hw₁ hw₂ h0₁ h0₂) (prodW_nonneg h0₁ h0₂) hf
  unfold wInt
  rw [hs.tsum_prod' fun a => hs.prod_factor a]
  refine tsum_congr fun a => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun b => by simp only [prodW]; ring

/-- **Fubini, second factor outside.** -/
lemma wInt_prodW_right {w₁ : Ω₁ → ℝ} {w₂ : Ω₂ → ℝ} (hw₁ : Summable w₁) (hw₂ : Summable w₂)
    (h0₁ : ∀ a, 0 ≤ w₁ a) (h0₂ : ∀ b, 0 ≤ w₂ b) {f : Ω₁ × Ω₂ → ℝ} {C : ℝ}
    (hf : ∀ p, |f p| ≤ C) :
    wInt (prodW w₁ w₂) f = ∑' b, w₂ b * wInt w₁ (fun a => f (a, b)) := by
  have h := wInt_prodW_left hw₂ hw₁ h0₂ h0₁ (f := fun p => f p.swap) fun p => hf p.swap
  simp only [Prod.swap_prod_mk] at h
  rw [← h]
  unfold wInt
  rw [← (Equiv.prodComm Ω₂ Ω₁).tsum_eq]
  refine tsum_congr fun p => ?_
  simp only [prodW, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  ring


lemma wInt_const_mul_eq (w : Ω₁ → ℝ) (c : ℝ) (g : Ω₁ → ℝ) :
    wInt w (fun a => c * g a) = c * wInt w g := by
  unfold wInt
  rw [← tsum_mul_left]
  exact tsum_congr fun a => by ring

lemma abs_mul_le_of_le {x y C D : ℝ} (hx : |x| ≤ C) (hy : |y| ≤ D) : |x * y| ≤ C * D := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- **Product functions factor.** -/
lemma wInt_prodW_mul {w₁ : Ω₁ → ℝ} {w₂ : Ω₂ → ℝ} (hw₁ : Summable w₁) (hw₂ : Summable w₂)
    (h0₁ : ∀ a, 0 ≤ w₁ a) (h0₂ : ∀ b, 0 ≤ w₂ b) {f : Ω₁ → ℝ} {g : Ω₂ → ℝ} {C D : ℝ}
    (hf : ∀ a, |f a| ≤ C) (hg : ∀ b, |g b| ≤ D) :
    wInt (prodW w₁ w₂) (fun p => f p.1 * g p.2) = wInt w₁ f * wInt w₂ g := by
  rw [wInt_prodW_left hw₁ hw₂ h0₁ h0₂ (C := C * D) fun p => abs_mul_le_of_le (hf p.1) (hg p.2)]
  simp_rw [wInt_const_mul_eq]
  unfold wInt
  rw [← tsum_mul_right]
  exact tsum_congr fun a => by ring

lemma wInt_one_prodW {w₁ : Ω₁ → ℝ} {w₂ : Ω₂ → ℝ} (hw₁ : Summable w₁) (hw₂ : Summable w₂)
    (h0₁ : ∀ a, 0 ≤ w₁ a) (h0₂ : ∀ b, 0 ≤ w₂ b) :
    wInt (prodW w₁ w₂) (fun _ => 1) = wInt w₁ (fun _ => 1) * wInt w₂ (fun _ => 1) := by
  have := wInt_prodW_mul hw₁ hw₂ h0₁ h0₂ (f := fun _ => (1 : ℝ)) (g := fun _ => (1 : ℝ))
    (C := 1) (D := 1) (fun _ => by norm_num) fun _ => by norm_num
  simpa using this

lemma ite_and_eq_mul (p q : Prop) [Decidable p] [Decidable q] :
    (if p ∧ q then (1 : ℝ) else 0) = (if p then 1 else 0) * (if q then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- `|wInt w f| ≤ C · Z` for `|f| ≤ C`. -/
lemma abs_wInt_le_mul {w : Ω₁ → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω) {f : Ω₁ → ℝ}
    {C : ℝ} (hf : ∀ ω, |f ω| ≤ C) : |wInt w f| ≤ C * wInt w (fun _ => 1) := by
  refine (abs_wInt_le hw hw0 hf).trans ?_
  rw [← wInt_const_mul_eq]
  refine wInt_mono hw0 (summable_mul_of_abs_le hw hw0 (C := C) fun ω => by rw [abs_abs]; exact hf ω)
    (summable_mul_of_abs_le hw hw0 (C := |C|) fun ω => by rw [mul_one]) fun ω => ?_
  simpa using hf ω

open Classical in
/-- **Product subadditivity of rectangle mixing (P35-C7a).** If the inner/outer defect of each
factor is at most `εᵢ Zᵢ` for all events, then that of the product weight `w₁ ⊗ w₂`, with the
inner (outer) data of the pair as the pair of inner (outer) data, is at most
`(ε₁ + ε₂) Z₁ Z₂` for all events (not only product events). This is the hybrid argument:
decouple the first factor at every fixed second coordinate, then the second at every fixed
pair of first coordinates. -/
theorem innerOuterDefect_prodW_le {w₁ : Ω₁ → ℝ} {w₂ : Ω₂ → ℝ} (hw₁ : Summable w₁)
    (hw₂ : Summable w₂) (h0₁ : ∀ a, 0 ≤ w₁ a) (h0₂ : ∀ b, 0 ≤ w₂ b)
    {ι₁ : Ω₁ → α₁} {o₁ : Ω₁ → β₁} {ι₂ : Ω₂ → α₂} {o₂ : Ω₂ → β₂} {ε₁ ε₂ : ℝ}
    (h₁ : ∀ A B, |innerOuterDefect w₁ ι₁ o₁ A B| ≤ ε₁ * wInt w₁ (fun _ => 1))
    (h₂ : ∀ A B, |innerOuterDefect w₂ ι₂ o₂ A B| ≤ ε₂ * wInt w₂ (fun _ => 1))
    (A : Set (α₁ × α₂)) (B : Set (β₁ × β₂)) :
    |innerOuterDefect (prodW w₁ w₂) (fun p => (ι₁ p.1, ι₂ p.2)) (fun p => (o₁ p.1, o₂ p.2))
        A B| ≤ (ε₁ + ε₂) * wInt (prodW w₁ w₂) (fun _ => 1) := by
  set Z₁ := wInt w₁ (fun _ => 1) with hZ₁def
  set Z₂ := wInt w₂ (fun _ => 1) with hZ₂def
  have hZ₁ : 0 ≤ Z₁ := wInt_nonneg h0₁ fun _ => zero_le_one
  have hZ₂ : 0 ≤ Z₂ := wInt_nonneg h0₂ fun _ => zero_le_one
  have hw₁₁ := summable_prodW hw₁ hw₁ h0₁ h0₁
  have h0₁₁ := prodW_nonneg h0₁ h0₁
  rw [wInt_one_prodW hw₁ hw₂ h0₁ h0₂]
  -- slices
  set Ab : Ω₂ → Set α₁ := fun b => {x | (x, ι₂ b) ∈ A}
  set Bb : Ω₂ → Set β₁ := fun b => {y | (y, o₂ b) ∈ B}
  set Aa : Ω₁ → Set α₂ := fun a => {x | (ι₁ a, x) ∈ A}
  set Ba : Ω₁ → Set β₂ := fun a => {y | (o₁ a, y) ∈ B}
  set P1A : Ω₂ → ℝ := fun b => wInt w₁ (fun a => if ι₁ a ∈ Ab b then 1 else 0)
  set P1B : Ω₂ → ℝ := fun b => wInt w₁ (fun a => if o₁ a ∈ Bb b then 1 else 0)
  set P2A : Ω₁ → ℝ := fun a => wInt w₂ (fun b => if ι₂ b ∈ Aa a then 1 else 0)
  set P2B : Ω₁ → ℝ := fun a => wInt w₂ (fun b => if o₂ b ∈ Ba a then 1 else 0)
  set D1 : Ω₂ → ℝ := fun b => innerOuterDefect w₁ ι₁ o₁ (Ab b) (Bb b)
  set D2 : Ω₁ × Ω₁ → ℝ := fun aa => innerOuterDefect w₂ ι₂ o₂ (Aa aa.1) (Ba aa.2)
  have hind1 : ∀ (P : Prop) [Decidable P], |(if P then (1 : ℝ) else 0)| ≤ 1 :=
    fun P _ => abs_ite_one_zero_le P
  have hP1A : ∀ b, |P1A b| ≤ Z₁ := fun b => (abs_wInt_le_mul hw₁ h0₁ fun a => hind1 _).trans
    (by rw [one_mul])
  have hP1B : ∀ b, |P1B b| ≤ Z₁ := fun b => (abs_wInt_le_mul hw₁ h0₁ fun a => hind1 _).trans
    (by rw [one_mul])
  have hP2A : ∀ a, |P2A a| ≤ Z₂ := fun a => (abs_wInt_le_mul hw₂ h0₂ fun b => hind1 _).trans
    (by rw [one_mul])
  have hP2B : ∀ a, |P2B a| ≤ Z₂ := fun a => (abs_wInt_le_mul hw₂ h0₂ fun b => hind1 _).trans
    (by rw [one_mul])
  have hD1 : ∀ b, |D1 b| ≤ ε₁ * Z₁ := fun b => h₁ _ _
  have hD2 : ∀ aa, |D2 aa| ≤ ε₂ * Z₂ := fun aa => h₂ _ _
  -- X through the second factor outside
  have hX : wInt (prodW w₁ w₂) (fun p => if (ι₁ p.1, ι₂ p.2) ∈ A ∧ (o₁ p.1, o₂ p.2) ∈ B
      then 1 else 0) = wInt w₂ (fun b => P1A b / Z₁ * P1B b) + wInt w₂ D1 := by
    rw [wInt_prodW_right hw₁ hw₂ h0₁ h0₂ (C := 1) fun p => hind1 _]
    rw [← wInt_add_eq (summable_mul_of_abs_le hw₂ h0₂ (C := Z₁ / Z₁ * Z₁) fun b => ?_)
      (summable_mul_of_abs_le hw₂ h0₂ hD1)]
    · change _ = ∑' b, w₂ b * _
      refine tsum_congr fun b => ?_
      congr 1
      simp only [D1, innerOuterDefect, P1A, P1B, Ab, Bb, Set.mem_ofPred_eq]
      ring
    · rw [abs_mul, abs_div, abs_of_nonneg hZ₁]
      exact mul_le_mul (div_le_div_of_nonneg_right (hP1A b) hZ₁) (hP1B b) (abs_nonneg _)
        (div_nonneg hZ₁ hZ₁)
  -- Y = Σ_b w₂ P1A P1B, through the pair of first coordinates outside
  have hY1 : wInt w₂ (fun b => P1A b * P1B b) =
      wInt (prodW (prodW w₁ w₁) w₂) (fun t => (if (ι₁ t.1.1, ι₂ t.2) ∈ A then (1 : ℝ) else 0) *
        (if (o₁ t.1.2, o₂ t.2) ∈ B then 1 else 0)) := by
    rw [wInt_prodW_right hw₁₁ hw₂ h0₁₁ h0₂ (C := 1 * 1) fun t =>
      abs_mul_le_of_le (hind1 _) (hind1 _)]
    unfold wInt
    refine tsum_congr fun b => ?_
    congr 1
    have := wInt_prodW_mul hw₁ hw₁ h0₁ h0₁ (C := 1) (D := 1)
      (f := fun a => if ι₁ a ∈ Ab b then (1 : ℝ) else 0)
      (g := fun a => if o₁ a ∈ Bb b then (1 : ℝ) else 0) (fun _ => hind1 _) fun _ => hind1 _
    exact this.symm
  have hY2 : wInt (prodW (prodW w₁ w₁) w₂) (fun t => (if (ι₁ t.1.1, ι₂ t.2) ∈ A then (1 : ℝ)
        else 0) * (if (o₁ t.1.2, o₂ t.2) ∈ B then 1 else 0)) =
      wInt (prodW w₁ w₁) (fun aa => P2A aa.1 / Z₂ * P2B aa.2) + wInt (prodW w₁ w₁) D2 := by
    rw [wInt_prodW_left hw₁₁ hw₂ h0₁₁ h0₂ (C := 1 * 1) fun t =>
      abs_mul_le_of_le (hind1 _) (hind1 _)]
    rw [← wInt_add_eq (summable_mul_of_abs_le hw₁₁ h0₁₁ (C := Z₂ / Z₂ * Z₂) fun aa => ?_)
      (summable_mul_of_abs_le hw₁₁ h0₁₁ hD2)]
    · change _ = ∑' aa, prodW w₁ w₁ aa * _
      refine tsum_congr fun aa => ?_
      congr 1
      simp only [D2, innerOuterDefect, P2A, P2B, Aa, Ba, Set.mem_ofPred_eq]
      simp_rw [← ite_and_eq_mul]
      ring
    · rw [abs_mul, abs_div, abs_of_nonneg hZ₂]
      exact mul_le_mul (div_le_div_of_nonneg_right (hP2A _) hZ₂) (hP2B _) (abs_nonneg _)
        (div_nonneg hZ₂ hZ₂)
  have hPA : wInt (prodW w₁ w₂) (fun p => if (ι₁ p.1, ι₂ p.2) ∈ A then 1 else 0) =
      wInt w₁ P2A := by
    rw [wInt_prodW_left hw₁ hw₂ h0₁ h0₂ (C := 1) fun p => hind1 _]
    rfl
  have hPB : wInt (prodW w₁ w₂) (fun p => if (o₁ p.1, o₂ p.2) ∈ B then 1 else 0) =
      wInt w₁ P2B := by
    rw [wInt_prodW_left hw₁ hw₂ h0₁ h0₂ (C := 1) fun p => hind1 _]
    rfl
  have hmain : wInt (prodW w₁ w₁) (fun aa => P2A aa.1 / Z₂ * P2B aa.2) =
      wInt w₁ P2A * wInt w₁ P2B / Z₂ := by
    have := wInt_prodW_mul hw₁ hw₁ h0₁ h0₁ (f := fun a => P2A a / Z₂) (g := P2B)
      (C := Z₂ / Z₂) (D := Z₂) (fun a => by
        rw [abs_div, abs_of_nonneg hZ₂]; exact div_le_div_of_nonneg_right (hP2A a) hZ₂) hP2B
    rw [this, show (fun a => P2A a / Z₂) = fun a => Z₂⁻¹ * P2A a from
      funext fun a => by ring, wInt_const_mul_eq]
    ring
  have hY : wInt w₂ (fun b => P1A b / Z₁ * P1B b) = wInt w₂ (fun b => P1A b * P1B b) / Z₁ := by
    rw [show (fun b => P1A b / Z₁ * P1B b) = fun b => Z₁⁻¹ * (P1A b * P1B b) from
      funext fun b => by ring, wInt_const_mul_eq]
    ring
  have hE1 : |wInt w₂ D1| ≤ ε₁ * Z₁ * Z₂ := abs_wInt_le_mul hw₂ h0₂ hD1
  have hE2 : |wInt (prodW w₁ w₁) D2| ≤ ε₂ * Z₂ * (Z₁ * Z₁) := by
    have := abs_wInt_le_mul hw₁₁ h0₁₁ hD2
    rwa [wInt_one_prodW hw₁ hw₁ h0₁ h0₁] at this
  have hE2' : |wInt (prodW w₁ w₁) D2 / Z₁| ≤ ε₂ * Z₂ * Z₁ := by
    rcases hZ₁.lt_or_eq with h | h
    · rw [abs_div, abs_of_pos h, div_le_iff₀ h]
      nlinarith
    · rw [← h, div_zero, abs_zero, mul_zero]
  unfold innerOuterDefect
  rw [wInt_one_prodW hw₁ hw₂ h0₁ h0₂, hX, hPA, hPB, hY, hY1, hY2, hmain]
  have key : (wInt w₁ P2A * wInt w₁ P2B / Z₂ + wInt (prodW w₁ w₁) D2) / Z₁ + wInt w₂ D1 -
      wInt w₁ P2A / (Z₁ * Z₂) * wInt w₁ P2B =
      wInt (prodW w₁ w₁) D2 / Z₁ + wInt w₂ D1 := by
    rw [add_div, div_div]
    ring
  rw [key]
  calc _ ≤ |wInt (prodW w₁ w₁) D2 / Z₁| + |wInt w₂ D1| := abs_add_le _ _
    _ ≤ _ := by nlinarith

/-- An event that only depends on data `d` is the preimage of its image. -/
lemma iff_mem_image_of_const {Ω δ : Type*} (d : Ω → δ) (P : Ω → Prop)
    (h : ∀ q q', d q = d q' → (P q ↔ P q')) (q : Ω) :
    P q ↔ d q ∈ {s | ∃ q', d q' = s ∧ P q'} :=
  ⟨fun hq => ⟨q, rfl, hq⟩, fun ⟨q', hq', hP⟩ => (h q' q hq').1 hP⟩

end Product


/-! ## B. Finite graphs: re-rooting turns sum events into an unconditioned product -/

section FiniteGraph

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The double-current weight `w_A(n) w_B(n')` of a pair `(n, n')` with sources `(A, B)`. -/
noncomputable def pairW (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V)
    (p : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) : ℝ :=
  (if Sharpness.sources G (ofEdgeFun G p.1) = A then weight G β J (ofEdgeFun G p.1) else 0) *
    (if Sharpness.sources G (ofEdgeFun G p.2) = B then weight G β J (ofEdgeFun G p.2) else 0)

/-- The summed current `n + n'` of a pair. -/
noncomputable def pairSum (p : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) : Sym2 V → ℕ :=
  fun e => ofEdgeFun G p.1 e + ofEdgeFun G p.2 e

/-- The two summed currents `(n₁ + n₁', n₂ + n₂')` of a four-current. -/
noncomputable def sumData (q : FourCurrentConfig G) : (Sym2 V → ℕ) × (Sym2 V → ℕ) :=
  (pairSum G q.1, pairSum G q.2)

lemma fourCurrentWeight_eq_prodW (β : ℝ) (J : Sym2 V → ℝ) (A₁ B₁ A₂ B₂ : Finset V) :
    fourCurrentWeight G β J A₁ B₁ A₂ B₂ = prodW (pairW G β J A₁ B₁) (pairW G β J A₂ B₂) := rfl

lemma pairW_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (A B : Finset V) (p : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) :
    0 ≤ pairW G β J A B p := by
  unfold pairW
  refine mul_nonneg ?_ ?_ <;>
    (split_ifs <;> first | exact weight_nonneg_of_ferro G hβ hJ _ | exact le_rfl)

open Classical in
lemma summable_pairW (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) :
    Summable (pairW G β J A B) :=
  (summable_doubleCurrentEvent G β J A B fun _ => True).congr fun p => by
    simp [pairW]

open Classical in
/-- **Switching with a parameter-free sum event:** for a pair with sources `(A, ∅)`,
`Z^{A,∅}[P(n + n'), x ↔ u] = Z^{A ∆ {x,u}, {x,u}}[P(n + n')]`. -/
lemma wInt_pairW_switch (β : ℝ) (J : Sym2 V → ℝ) (A : Finset V) (x u : V)
    (P : (Sym2 V → ℕ) → Prop) :
    wInt (pairW G β J A ∅) (fun p => if P (pairSum G p) ∧ CurrentConnected G (pairSum G p) x u
        then 1 else 0) =
      wInt (pairW G β J (A ∆ pairSrc x u) (pairSrc x u))
        (fun p => if P (pairSum G p) then 1 else 0) :=
  (doubleCurrentEventSum_switch_pairSrc G β J A x u P).symm

lemma ite_and_mul_ite (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] :
    (if a ∧ b then (1 : ℝ) else 0) * (if c then 1 else 0) =
      (if b then 1 else 0) * (if c ∧ a then 1 else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha, hb, hc]

lemma ite_mul_ite_eq_and (a c : Prop) [Decidable a] [Decidable c] :
    (if a then (1 : ℝ) else 0) * (if c then 1 else 0) =
      (if c ∧ a then 1 else 0) := by
  by_cases ha : a <;> by_cases hc : c <;> simp [ha, hc]

open Classical in
/-- **Re-rooting a sum event (P35-C7a, ADC §6 switching).** Conditioning both double currents
on `x₁ ↔ u` and `x₃ ↔ u` makes `u` a source of every current: for any event `Q` of the two
summed currents,
`Z^{A₁,∅,A₂,∅}[x₁ ↔ u, x₃ ↔ u, Q(n₁+n₁', n₂+n₂')] =`
`Z^{A₁∆x₁u, x₁u, A₂∆x₃u, x₃u}[Q(n₁+n₁', n₂+n₂')]`, an *unconditioned* four-current weight.
This is the planner's "conditioning cancels"; it holds for events of the sums only (switching
changes the individual currents). -/
theorem wInt_reRootedWeight_sumEvent {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ A₂ : Finset V) (x₁ x₃ u : V)
    (Q : (Sym2 V → ℕ) × (Sym2 V → ℕ) → Prop) :
    wInt (reRootedWeight G β J A₁ ∅ A₂ ∅ x₁ x₃ u) (fun q => if Q (sumData G q) then 1 else 0) =
      wInt (fourCurrentWeight G β J (A₁ ∆ pairSrc x₁ u) (pairSrc x₁ u) (A₂ ∆ pairSrc x₃ u)
        (pairSrc x₃ u)) (fun q => if Q (sumData G q) then 1 else 0) := by
  set w₁ := pairW G β J A₁ ∅
  set w₂ := pairW G β J A₂ ∅
  set v₁ := pairW G β J (A₁ ∆ pairSrc x₁ u) (pairSrc x₁ u)
  set v₂ := pairW G β J (A₂ ∆ pairSrc x₃ u) (pairSrc x₃ u)
  have s₁ := summable_pairW G β J A₁ ∅
  have s₂ := summable_pairW G β J A₂ ∅
  have t₁ := summable_pairW G β J (A₁ ∆ pairSrc x₁ u) (pairSrc x₁ u)
  have t₂ := summable_pairW G β J (A₂ ∆ pairSrc x₃ u) (pairSrc x₃ u)
  have n₁ := pairW_nonneg G hβ hJ A₁ ∅
  have n₂ := pairW_nonneg G hβ hJ A₂ ∅
  have m₁ := pairW_nonneg G hβ hJ (A₁ ∆ pairSrc x₁ u) (pairSrc x₁ u)
  have m₂ := pairW_nonneg G hβ hJ (A₂ ∆ pairSrc x₃ u) (pairSrc x₃ u)
  set c₁ := fun p => CurrentConnected G (pairSum G p) x₁ u
  set c₃ := fun p => CurrentConnected G (pairSum G p) x₃ u
  have hb : ∀ (a b : Prop) [Decidable a] [Decidable b],
      |(if a then (1 : ℝ) else 0) * (if b then 1 else 0)| ≤ 1 * 1 :=
    fun a b _ _ => abs_mul_le_of_le (abs_ite_one_zero_le _) (abs_ite_one_zero_le _)
  have e0 : wInt (reRootedWeight G β J A₁ ∅ A₂ ∅ x₁ x₃ u)
      (fun q => if Q (sumData G q) then 1 else 0) =
      wInt (prodW w₁ w₂) (fun q => (if c₁ q.1 ∧ c₃ q.2 then 1 else 0) *
        (if Q (sumData G q) then 1 else 0)) := by
    unfold wInt
    refine tsum_congr fun q => ?_
    simp only [reRootedWeight, w₁, w₂, c₁, c₃, ← fourCurrentWeight_eq_prodW]
    unfold pairSum
    rw [mul_assoc]
    congr
  rw [e0, wInt_prodW_right s₁ s₂ n₁ n₂ fun q => hb _ _]
  have e1 : ∀ p₂, w₂ p₂ * wInt w₁ (fun p₁ => (if c₁ p₁ ∧ c₃ p₂ then (1 : ℝ) else 0) *
      (if Q (sumData G (p₁, p₂)) then 1 else 0)) =
      w₂ p₂ * wInt v₁ (fun p₁ => (if c₃ p₂ then (1 : ℝ) else 0) *
        (if Q (sumData G (p₁, p₂)) then 1 else 0)) := by
    intro p₂
    congr 1
    simp_rw [ite_and_mul_ite, wInt_const_mul_eq]
    congr 1
    exact wInt_pairW_switch G β J A₁ x₁ u (fun m => Q (m, pairSum G p₂))
  refine (tsum_congr e1).trans ?_
  rw [← wInt_prodW_right t₁ s₂ m₁ n₂ (f := fun q => (if c₃ q.2 then (1 : ℝ) else 0) *
    (if Q (sumData G q) then 1 else 0)) fun q => hb _ _]
  rw [wInt_prodW_left t₁ s₂ m₁ n₂ fun q => hb _ _]
  have e2 : ∀ p₁, v₁ p₁ * wInt w₂ (fun p₂ => (if c₃ p₂ then (1 : ℝ) else 0) *
      (if Q (sumData G (p₁, p₂)) then 1 else 0)) =
      v₁ p₁ * wInt v₂ (fun p₂ => (if Q (sumData G (p₁, p₂)) then (1 : ℝ) else 0)) := by
    intro p₁
    congr 1
    simp_rw [ite_mul_ite_eq_and]
    exact wInt_pairW_switch G β J A₂ x₃ u (fun m => Q (pairSum G p₁, m))
  refine (tsum_congr e2).trans ?_
  rw [fourCurrentWeight_eq_prodW, wInt_prodW_left t₁ t₂ m₁ m₂ fun q => abs_ite_one_zero_le _]

open Classical in
lemma sumData_restrictConfig (P : Sym2 V → Prop) (q : FourCurrentConfig G) :
    sumData G (restrictConfig G P q) =
      ((fun e => if P e then (sumData G q).1 e else 0),
        (fun e => if P e then (sumData G q).2 e else 0)) := by
  unfold sumData pairSum restrictConfig ofEdgeFun
  refine Prod.ext (funext fun e => ?_) (funext fun e => ?_) <;> dsimp only <;>
    by_cases he : e ∈ G.edgeFinset <;> by_cases hp : P e <;> simp [he, hp]

/-- Sum data of a restriction to `P` is a function of the sum data of a restriction to any
larger `Q`. -/
lemma sumData_restrict_eq_of {P Q : Sym2 V → Prop} (hPQ : ∀ e, P e → Q e)
    {q q' : FourCurrentConfig G}
    (h : sumData G (restrictConfig G Q q) = sumData G (restrictConfig G Q q')) :
    sumData G (restrictConfig G P q) = sumData G (restrictConfig G P q') := by
  rw [← restrictConfig_restrictConfig G hPQ q, ← restrictConfig_restrictConfig G hPQ q',
    sumData_restrictConfig G P (restrictConfig G Q q),
    sumData_restrictConfig G P (restrictConfig G Q q'), h]

/-- The single-current weight `w(n) 1_{∂n = A}`. -/
noncomputable def singleW (β : ℝ) (J : Sym2 V → ℝ) (A : Finset V) (m : ↥G.edgeFinset → ℕ) : ℝ :=
  if Sharpness.sources G (ofEdgeFun G m) = A then weight G β J (ofEdgeFun G m) else 0

/-- A single current restricted to the edges satisfying `P`. -/
noncomputable def restrictCur (P : Sym2 V → Prop) [DecidablePred P] (m : ↥G.edgeFinset → ℕ) :
    ↥G.edgeFinset → ℕ :=
  fun e => if P e.1 then m e else 0

lemma pairW_eq_prodW (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) :
    pairW G β J A B = prodW (singleW G β J A) (singleW G β J B) := rfl

omit [DecidableEq V] in
open Classical in
lemma restrictConfig_eq (P : Sym2 V → Prop) :
    restrictConfig G P = fun q => ((restrictCur G P q.1.1, restrictCur G P q.1.2),
      (restrictCur G P q.2.1, restrictCur G P q.2.2)) := rfl

lemma singleW_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (A : Finset V) (m : ↥G.edgeFinset → ℕ) : 0 ≤ singleW G β J A m := by
  unfold singleW
  split_ifs
  · exact weight_nonneg_of_ferro G hβ hJ _
  · exact le_rfl

lemma summable_singleW (β : ℝ) (J : Sym2 V → ℝ) (A : Finset V) : Summable (singleW G β J A) :=
  (summable_norm_currentSum_summand G β J A).of_norm

omit [Fintype V] in
lemma pairSrc_symmDiff_pairSrc (x y u : V) : pairSrc x y ∆ pairSrc x u = pairSrc y u := by
  unfold pairSrc
  rw [symmDiff_comm ({x} : Finset V) {y}, symmDiff_assoc, symmDiff_symmDiff_cancel_left]

open Classical in
/-- Events of the sum data are invariant under any re-weighting that agrees on sum events. -/
lemma wInt_ind_eq_of_sumData {w w' : FourCurrentConfig G → ℝ}
    (hww : ∀ Q : (Sym2 V → ℕ) × (Sym2 V → ℕ) → Prop, wInt w (fun q => if Q (sumData G q)
      then (1 : ℝ) else 0) = wInt w' (fun q => if Q (sumData G q) then 1 else 0))
    (g : FourCurrentConfig G → Prop) [DecidablePred g]
    (hg : ∀ q q', sumData G q = sumData G q' → (g q ↔ g q')) :
    wInt w (fun q => if g q then (1 : ℝ) else 0) = wInt w' (fun q => if g q then 1 else 0) := by
  classical
  have hfun : (fun q => if g q then (1 : ℝ) else 0) =
      fun q => if sumData G q ∈ {s | ∃ q', sumData G q' = s ∧ g q'} then 1 else 0 :=
    funext fun q => if_congr (iff_mem_image_of_const (sumData G) g hg q) rfl rfl
  rw [hfun]
  exact hww _

lemma sumData_restrict_congr (P : Sym2 V → Prop) {q q' : FourCurrentConfig G}
    (h : sumData G q = sumData G q') :
    sumData G (restrictConfig G P q) = sumData G (restrictConfig G P q') := by
  classical
  rw [sumData_restrictConfig, sumData_restrictConfig, h]

open Classical in
/-- **The re-rooted defect of sum events is the switched defect (P35-C7a).** -/
theorem innerOuterDefect_reRooted_sum_eq {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ A₂ : Finset V) (x₁ x₃ u : V)
    (P P' : Sym2 V → Prop) (A B : Set ((Sym2 V → ℕ) × (Sym2 V → ℕ))) :
    innerOuterDefect (reRootedWeight G β J A₁ ∅ A₂ ∅ x₁ x₃ u)
        (fun q => sumData G (restrictConfig G P q)) (fun q => sumData G (restrictConfig G P' q))
        A B =
      innerOuterDefect (fourCurrentWeight G β J (A₁ ∆ pairSrc x₁ u) (pairSrc x₁ u)
          (A₂ ∆ pairSrc x₃ u) (pairSrc x₃ u))
        (fun q => sumData G (restrictConfig G P q)) (fun q => sumData G (restrictConfig G P' q))
        A B := by
  have hww := wInt_reRootedWeight_sumEvent G hβ hJ A₁ A₂ x₁ x₃ u
  have e1 := wInt_ind_eq_of_sumData G hww
    (fun q => sumData G (restrictConfig G P q) ∈ A ∧ sumData G (restrictConfig G P' q) ∈ B)
    fun q q' h => by rw [sumData_restrict_congr G P h, sumData_restrict_congr G P' h]
  have e2 := wInt_ind_eq_of_sumData G hww (fun q => sumData G (restrictConfig G P q) ∈ A)
    fun q q' h => by rw [sumData_restrict_congr G P h]
  have e3 := wInt_ind_eq_of_sumData G hww (fun q => sumData G (restrictConfig G P' q) ∈ B)
    fun q q' h => by rw [sumData_restrict_congr G P' h]
  have e4 := hww fun _ => True
  simp only [ite_true] at e4
  unfold innerOuterDefect
  rw [e1, e2, e3, e4]

open Classical in
/-- **Four-fold product subadditivity (P35-C7a).** If each of the four single-current weights
`w(n) 1_{∂n = Aᵢ}` has inner/outer defect at most `εᵢ Zᵢ` for the restrictions to `P` and `P'`,
then so does the four-current weight, with `ε₁ + ε₂ + ε₃ + ε₄`, for all events. -/
theorem innerOuterDefect_fourCurrent_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ : Finset V) (P P' : Sym2 V → Prop)
    {ε₁ ε₂ ε₃ ε₄ : ℝ}
    (h₁ : ∀ A B, |innerOuterDefect (singleW G β J A₁) (restrictCur G P) (restrictCur G P') A B| ≤
      ε₁ * wInt (singleW G β J A₁) (fun _ => 1))
    (h₂ : ∀ A B, |innerOuterDefect (singleW G β J B₁) (restrictCur G P) (restrictCur G P') A B| ≤
      ε₂ * wInt (singleW G β J B₁) (fun _ => 1))
    (h₃ : ∀ A B, |innerOuterDefect (singleW G β J A₂) (restrictCur G P) (restrictCur G P') A B| ≤
      ε₃ * wInt (singleW G β J A₂) (fun _ => 1))
    (h₄ : ∀ A B, |innerOuterDefect (singleW G β J B₂) (restrictCur G P) (restrictCur G P') A B| ≤
      ε₄ * wInt (singleW G β J B₂) (fun _ => 1))
    (A : Set (FourCurrentConfig G)) (B : Set (FourCurrentConfig G)) :
    |innerOuterDefect (fourCurrentWeight G β J A₁ B₁ A₂ B₂) (restrictConfig G P)
        (restrictConfig G P') A B| ≤
      (ε₁ + ε₂ + (ε₃ + ε₄)) * wInt (fourCurrentWeight G β J A₁ B₁ A₂ B₂) (fun _ => 1) := by
  have s := summable_singleW G β J
  have n := singleW_nonneg G hβ hJ
  have p₁ := innerOuterDefect_prodW_le (s A₁) (s B₁) (n A₁) (n B₁) h₁ h₂
  have p₂ := innerOuterDefect_prodW_le (s A₂) (s B₂) (n A₂) (n B₂) h₃ h₄
  have p := innerOuterDefect_prodW_le (summable_prodW (s A₁) (s B₁) (n A₁) (n B₁))
    (summable_prodW (s A₂) (s B₂) (n A₂) (n B₂)) (prodW_nonneg (n A₁) (n B₁))
    (prodW_nonneg (n A₂) (n B₂)) p₁ p₂ A B
  rw [restrictConfig_eq, restrictConfig_eq, fourCurrentWeight_eq_prodW, pairW_eq_prodW,
    pairW_eq_prodW]
  exact p

end FiniteGraph

/-! ## C. Infinite volume: box mixing for sum events -/

section InfiniteVolume

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-- Sum data of the currents inside `B(u, r)`. -/
noncomputable abbrev ivSumIn (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (r : ℕ)
    (q : FourCurrentConfig (graphS 4 (boxFinset 4 n))) :
    (Sym2 {v // v ∈ boxFinset 4 n} → ℕ) × (Sym2 {v // v ∈ boxFinset 4 n} → ℕ) :=
  sumData _ (restrictConfig _ (ivInnerEdge n u r) q)

/-- Sum data of the currents outside `B(u, r)`. -/
noncomputable abbrev ivSumOut (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (r : ℕ)
    (q : FourCurrentConfig (graphS 4 (boxFinset 4 n))) :
    (Sym2 {v // v ∈ boxFinset 4 n} → ℕ) × (Sym2 {v // v ∈ boxFinset 4 n} → ℕ) :=
  sumData _ (restrictConfig _ (ivOuterEdge n u r) q)

/-- **Named Prop (P35-C7a-S): box mixing for sum events.** #112's `InfVol4ReRootedBoxMixing`
restricted to inner and outer events of the two **summed** currents `n₁ + n₁'`, `n₂ + n₂'`.
Strictly weaker than #112's Prop (`sumBoxMixing_of_boxMixing`); `δ ≡ 1` is proved
(`sumBoxMixing_one`). -/
def InfVol4ReRootedSumBoxMixing (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (ρin ρout : ℕ → ℕ → ℕ)
    (δ : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ k ∈ S R,
      ∀ A B : {v // v ∈ boxFinset 4 n} →
        Set ((Sym2 {v // v ∈ boxFinset 4 n} → ℕ) × (Sym2 {v // v ∈ boxFinset 4 n} → ℕ)),
      ∑ u : {v // v ∈ boxFinset 4 n},
          |innerOuterDefect (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u)
            (ivSumIn n u (ρin R k)) (ivSumOut n u (ρout R k)) (A u) (B u)| ≤
        δ R * ivCard n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩

/-- #112's box mixing implies box mixing for sum events (take preimages). -/
theorem sumBoxMixing_of_boxMixing {L : ℕ → ℕ} {S : ℕ → Finset ℕ} {ρin ρout : ℕ → ℕ → ℕ}
    {δ : ℕ → ℝ} (h : InfVol4ReRootedBoxMixing L S ρin ρout δ) :
    InfVol4ReRootedSumBoxMixing L S ρin ρout δ := by
  filter_upwards [h] with R hR x₁ x₂ x₃ x₄ hsep
  filter_upwards [hR x₁ x₂ x₃ x₄ hsep] with n hn h₁ h₂ h₃ h₄ k hk A B
  exact hn h₁ h₂ h₃ h₄ k hk (fun u => sumData _ ⁻¹' A u) (fun u => sumData _ ⁻¹' B u)

/-- **Sanity:** sum box mixing holds with `δ ≡ 1`; its content is `δ → 0`. -/
theorem sumBoxMixing_one (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (ρin ρout : ℕ → ℕ → ℕ) :
    InfVol4ReRootedSumBoxMixing L S ρin ρout fun _ => 1 := by
  classical
  refine Eventually.of_forall fun R x₁ x₂ x₃ x₄ _ =>
    Eventually.of_forall fun n h₁ h₂ h₃ h₄ k _ A B => ?_
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  rw [one_mul]
  refine le_trans (Finset.sum_le_sum fun u _ => ?_)
    (sum_wInt_reRootedWeight_le G betaC_four_pos.le hJ _ _ _ _ _ _)
  have hw := summable_reRootedWeight G (Ising.betaC 4) (unitEdgeCoupling G)
    (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅ ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u
  have hw0 := reRootedWeight_nonneg G betaC_four_pos.le hJ (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩)
    ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅ ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u
  exact abs_innerOuterDefect_le hw hw0 _ _ _ _

/-- **Sum-localization at zero error:** at every chosen scale `k`, `Ev_k(u)` is a function of the
summed currents inside `B(u, ρin R k)`, and every `Ev_j(u)` at a larger chosen scale is a function
of the summed currents outside `B(u, ρout R k)`. -/
def IvEvSumLocal (S : ℕ → Finset ℕ) (Ev : IvEventFamily) (ρin ρout : ℕ → ℕ → ℕ) : Prop :=
  ∀ R n (x₁ x₃ u : {v // v ∈ boxFinset 4 n}), ∀ k ∈ S R,
    ∀ q q' : FourCurrentConfig (graphS 4 (boxFinset 4 n)),
      (ivSumIn n u (ρin R k) q = ivSumIn n u (ρin R k) q' →
          (Ev R n x₁ x₃ u k q ↔ Ev R n x₁ x₃ u k q')) ∧
        ∀ j ∈ S R, k < j → ivSumOut n u (ρout R k) q = ivSumOut n u (ρout R k) q' →
          (Ev R n x₁ x₃ u j q ↔ Ev R n x₁ x₃ u j q')

/-- **Outer mixing from sum box mixing (P35-C7a):** for a sum-local family, the sum box mixing
Prop with `δ` gives the outer-mixing Prop with `2δ` (#112's `outerMixingDefect_le_of_local`,
with the summed currents as the inner and outer data). -/
theorem evOuterMixing_of_sumBoxMixing {L : ℕ → ℕ} {S : ℕ → Finset ℕ} {Ev : IvEventFamily}
    {ρin ρout : ℕ → ℕ → ℕ} {δ : ℕ → ℝ} (hloc : IvEvSumLocal S Ev ρin ρout)
    (hM : InfVol4ReRootedSumBoxMixing L S ρin ρout δ) :
    InfVol4EvOuterMixing L S Ev fun R => 2 * δ R := by
  classical
  filter_upwards [hM] with R hMR x₁ x₂ x₃ x₄ hsep
  filter_upwards [hMR x₁ x₂ x₃ x₄ hsep] with n hMn h₁ h₂ h₃ h₄ k hk
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  set X₁ : {v // v ∈ boxFinset 4 n} := ⟨x₁.1, h₁⟩
  set X₃ : {v // v ∈ boxFinset 4 n} := ⟨x₃.1, h₃⟩
  set A := fun u : {v // v ∈ boxFinset 4 n} =>
    {s | ∃ q', ivSumIn n u (ρin R k) q' = s ∧ Ev R n X₁ X₃ u k q'}
  set B := fun (u : {v // v ∈ boxFinset 4 n}) (j : ℕ) =>
    {s | ∃ q', ivSumOut n u (ρout R k) q' = s ∧ Ev R n X₁ X₃ u j q'}
  have hloc' : ∀ u : {v // v ∈ boxFinset 4 n}, ∃ B₁ B₂,
      outerMixingDefect (ivRW n X₁ ⟨x₂.1, h₂⟩ X₃ ⟨x₄.1, h₄⟩ u) (Ev R n X₁ X₃ u) (S R) k ≤
        |innerOuterDefect (ivRW n X₁ ⟨x₂.1, h₂⟩ X₃ ⟨x₄.1, h₄⟩ u)
            (ivSumIn n u (ρin R k)) (ivSumOut n u (ρout R k)) (A u) B₁| +
          |innerOuterDefect (ivRW n X₁ ⟨x₂.1, h₂⟩ X₃ ⟨x₄.1, h₄⟩ u)
            (ivSumIn n u (ρin R k)) (ivSumOut n u (ρout R k)) (A u) B₂| := by
    intro u
    obtain ⟨B₁, B₂, hB⟩ := outerMixingDefect_le_of_local
      (summable_reRootedWeight G _ _ _ _ _ _ _ _ u)
      (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u) (Ev R n X₁ X₃ u) (S R) k
      (ivSumIn n u (ρin R k)) (ivSumOut n u (ρout R k)) (A u) (B u)
    refine ⟨B₁, B₂, hB.trans (le_of_eq ?_)⟩
    have ha : wSymmDiff (ivRW n X₁ ⟨x₂.1, h₂⟩ X₃ ⟨x₄.1, h₄⟩ u) (Ev R n X₁ X₃ u k)
        (fun q => ivSumIn n u (ρin R k) q ∈ A u) = 0 :=
      wSymmDiff_eq_zero_of_iff fun q => iff_mem_image_of_const _ _
        (fun q q' hqq => (hloc R n X₁ X₃ u k hk q q').1 hqq) q
    have hb : ∑ j ∈ (S R).filter (k < ·),
        wSymmDiff (ivRW n X₁ ⟨x₂.1, h₂⟩ X₃ ⟨x₄.1, h₄⟩ u) (Ev R n X₁ X₃ u j)
          (fun q => ivSumOut n u (ρout R k) q ∈ B u j) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        obtain ⟨hjS, hkj⟩ := Finset.mem_filter.1 hj
        exact wSymmDiff_eq_zero_of_iff fun q => iff_mem_image_of_const _ _
          (fun q q' hqq => (hloc R n X₁ X₃ u k hk q q').2 j hjS hkj hqq) q
    rw [ha, hb]
    ring
  choose B₁ B₂ hB using hloc'
  have m1 := hMn h₁ h₂ h₃ h₄ k hk A B₁
  have m2 := hMn h₁ h₂ h₃ h₄ k hk A B₂
  refine (Finset.sum_le_sum fun u _ => hB u).trans ?_
  rw [Finset.sum_add_distrib]
  linarith

/-- The wide shell count is a function of the summed currents on any edge set containing the
shell. -/
lemma ivWideShellCount_eq_of_sumData {n : ℕ} {u : {v // v ∈ boxFinset 4 n}} {B : Finset ℕ}
    {r₁ r₂ : ℕ} {P : Sym2 {v // v ∈ boxFinset 4 n} → Prop}
    (hP : ∀ e, ivShellEdge n u r₁ r₂ e → P e)
    {q q' : FourCurrentConfig (graphS 4 (boxFinset 4 n))}
    (h : sumData _ (restrictConfig _ P q) = sumData _ (restrictConfig _ P q')) :
    ivWideShellCount n u B r₁ r₂ q = ivWideShellCount n u B r₁ r₂ q' := by
  have hs := sumData_restrict_eq_of _ hP h
  have h1 := congrArg Prod.fst hs
  have h2 := congrArg Prod.snd hs
  simp only [sumData] at h1 h2
  unfold pairSum at h1 h2
  unfold ivWideShellCount
  rw [h1, h2]

/-- **The wide shell family is sum-local** under the same radius conditions as
`ivWideShellEv_local`. -/
theorem ivWideShellEv_sumLocal {T : ℕ → Finset ℕ} {b : ℕ → ℕ → Finset ℕ}
    {rlo rhi ρin ρout : ℕ → ℕ → ℕ} (hin : ∀ R, ∀ j ∈ T R, rhi R j ≤ ρin R j)
    (hout : ∀ R, ∀ j ∈ T R, ∀ j' ∈ T R, j < j' → ρout R j ≤ rlo R j') :
    IvEvSumLocal T (ivWideShellEv b rlo rhi) ρin ρout := by
  intro R n x₁ x₃ u j hj q q'
  refine ⟨fun hqq => ?_, fun j' hj' hjj' hqq => ?_⟩
  · simp only [ivWideShellEv]
    rw [ivWideShellCount_eq_of_sumData (ivShellEdge_inner (hin R j hj)) hqq]
  · simp only [ivWideShellEv]
    rw [ivWideShellCount_eq_of_sumData (ivShellEdge_outer (hout R j hj j' hj' hjj')) hqq]

/-- **The geometric shells are sum-local** at `ρin = ivGeoHi`, `ρout = ivGeoOut` (`m ≥ 1`). -/
theorem ivGeo_sumLocal {m : ℕ} (hm : 1 ≤ m) (T : ℕ → Finset ℕ) (b : ℕ → ℕ → Finset ℕ) :
    IvEvSumLocal T (ivWideShellEv b (fun _ j => ivGeoLo m j) fun _ j => ivGeoHi m j)
      (fun _ j => ivGeoHi m j) fun _ j => ivGeoOut m j := by
  refine ivWideShellEv_sumLocal (fun R j _ => le_rfl) fun R j _ j' _ hjj' => ?_
  unfold ivGeoOut ivGeoLo
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right hm (by omega))

/-! ### Product reduction to single-current box mixing -/

/-- The single-current weight with sources `{x, u}` in `B_n` at `β_c(4)`. -/
noncomputable abbrev ivSingleW (n : ℕ) (x u : {v // v ∈ boxFinset 4 n}) :
    (↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ) → ℝ :=
  singleW (graphS 4 (boxFinset 4 n)) (Ising.betaC 4) (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
    (pairSrc x u)

open Classical in
/-- **Named Prop (P35-C7a-T): single-current box mixing** (ADC 2021 Thm 6.4 for one current,
`t = s = 1`). Eventually in `R`, eventually in `n`, for every chosen block `j`, every `u` and
every source `x` with `|x - u|_∞ ≥ ρout R j`, and all events `A` of the current inside
`B(u, ρin R j)` and `B` of the current outside `B(u, ρout R j)`:
`|Z^{xu}[A, B] - Z^{xu}[A] Z^{xu}[B] / Z^{xu}| ≤ ε R · Z^{xu}`. `ε ≡ 1` is proved. -/
def InfVol4SingleCurrentBoxMixing (T : ℕ → Finset ℕ) (ρin ρout : ℕ → ℕ → ℕ) (ε : ℕ → ℝ) :
    Prop :=
  ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x : {v // v ∈ boxFinset 4 n},
    ρout R j ≤ supDist u.1 x.1 → ∀ A B : Set (↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ),
      |innerOuterDefect (ivSingleW n x u) (restrictCur _ (ivInnerEdge n u (ρin R j)))
          (restrictCur _ (ivOuterEdge n u (ρout R j))) A B| ≤
        ε R * wInt (ivSingleW n x u) (fun _ => 1)

/-- **Sanity:** single-current box mixing holds with `ε ≡ 1`; its content is `ε → 0`. -/
theorem singleCurrentBoxMixing_one (T : ℕ → Finset ℕ) (ρin ρout : ℕ → ℕ → ℕ) :
    InfVol4SingleCurrentBoxMixing T ρin ρout fun _ => 1 := by
  refine Eventually.of_forall fun R => Eventually.of_forall fun n j _ u x _ A B => ?_
  rw [one_mul]
  exact abs_innerOuterDefect_le (summable_singleW _ _ _ _) (singleW_nonneg _ betaC_four_pos.le
    (fun e _ => unitEdgeCoupling_nonneg _ e) _) _ _ _ _

open Classical in
/-- **Named Prop (P35-C7a-B): the buffer zone.** The re-rooted weight of the points `u` within
sup-distance `ρout R j` of one of the four sources, where single-current mixing is not
available: `Σ_{u near a source} Z_u[1] ≤ η' R · Z[#(C₁ ∩ C₂)]`. `η' ≡ 1` is proved. -/
def InfVol4SourceBufferWeight (L : ℕ → ℕ) (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ)
    (η' : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ j ∈ T R,
      ∑ u : {v // v ∈ boxFinset 4 n},
          (if ρout R j ≤ supDist u.1 x₁.1 ∧ ρout R j ≤ supDist u.1 x₂.1 ∧
              ρout R j ≤ supDist u.1 x₃.1 ∧ ρout R j ≤ supDist u.1 x₄.1 then 0 else
            wInt (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u) (fun _ => 1)) ≤
        η' R * ivCard n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩

/-- **Sanity:** the buffer weight Prop holds with `η' ≡ 1`; its content is `η' → 0`. -/
theorem sourceBufferWeight_one (L : ℕ → ℕ) (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) :
    InfVol4SourceBufferWeight L T ρout fun _ => 1 := by
  classical
  refine Eventually.of_forall fun R x₁ x₂ x₃ x₄ _ =>
    Eventually.of_forall fun n h₁ h₂ h₃ h₄ j _ => ?_
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  rw [one_mul]
  refine le_trans (Finset.sum_le_sum fun u _ => ?_)
    (sum_wInt_reRootedWeight_le G betaC_four_pos.le hJ _ _ _ _ _ _)
  split_ifs
  · exact wInt_nonneg (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u)
      fun _ => zero_le_one
  · exact le_rfl

/-- **Product reduction (P35-C7a):** single-current box mixing (`ε`, Thm 6.4 for one current)
and the buffer weight (`η'`) give box mixing for sum events with `δ = 4ε + η'`. Route: on a
point `u` far from all four sources, re-rooting turns the conditioned weight into the
unconditioned product of the four single currents with sources `{x₂,u}, {x₁,u}, {x₄,u}, {x₃,u}`
(`innerOuterDefect_reRooted_sum_eq`), whose defect is at most the sum of the four single
defects (`innerOuterDefect_fourCurrent_le`); near a source the defect is at most `Z_u[1]`. -/
theorem sumBoxMixing_of_singleCurrent {L : ℕ → ℕ} {T : ℕ → Finset ℕ} {ρin ρout : ℕ → ℕ → ℕ}
    {ε η' : ℕ → ℝ} (hε : ∀ R, 0 ≤ ε R) (hS : InfVol4SingleCurrentBoxMixing T ρin ρout ε)
    (hB : InfVol4SourceBufferWeight L T ρout η') :
    InfVol4ReRootedSumBoxMixing L T ρin ρout fun R => 4 * ε R + η' R := by
  classical
  filter_upwards [hS, hB] with R hSR hBR x₁ x₂ x₃ x₄ hsep
  filter_upwards [hSR, hBR x₁ x₂ x₃ x₄ hsep] with n hSn hBn h₁ h₂ h₃ h₄ k hk A B
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  set X₁ : {v // v ∈ boxFinset 4 n} := ⟨x₁.1, h₁⟩
  set X₂ : {v // v ∈ boxFinset 4 n} := ⟨x₂.1, h₂⟩
  set X₃ : {v // v ∈ boxFinset 4 n} := ⟨x₃.1, h₃⟩
  set X₄ : {v // v ∈ boxFinset 4 n} := ⟨x₄.1, h₄⟩
  set Z : {v // v ∈ boxFinset 4 n} → ℝ := fun u => wInt (ivRW n X₁ X₂ X₃ X₄ u) (fun _ => 1)
  have hZ0 : ∀ u, 0 ≤ Z u := fun u =>
    wInt_nonneg (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u) fun _ => zero_le_one
  have hpt : ∀ u : {v // v ∈ boxFinset 4 n},
      |innerOuterDefect (ivRW n X₁ X₂ X₃ X₄ u) (ivSumIn n u (ρin R k)) (ivSumOut n u (ρout R k))
        (A u) (B u)| ≤ 4 * ε R * Z u +
        (if ρout R k ≤ supDist u.1 x₁.1 ∧ ρout R k ≤ supDist u.1 x₂.1 ∧
            ρout R k ≤ supDist u.1 x₃.1 ∧ ρout R k ≤ supDist u.1 x₄.1 then 0 else Z u) := by
    intro u
    split_ifs with hfar
    · obtain ⟨f₁, f₂, f₃, f₄⟩ := hfar
      have hsw := innerOuterDefect_reRooted_sum_eq G betaC_four_pos.le hJ (pairSrc X₁ X₂)
        (pairSrc X₃ X₄) X₁ X₃ u (ivInnerEdge n u (ρin R k)) (ivOuterEdge n u (ρout R k)) (A u) (B u)
      rw [pairSrc_symmDiff_pairSrc, pairSrc_symmDiff_pairSrc] at hsw
      have hZ := wInt_reRootedWeight_sumEvent G betaC_four_pos.le hJ (pairSrc X₁ X₂)
        (pairSrc X₃ X₄) X₁ X₃ u fun _ => True
      simp only [ite_true] at hZ
      rw [pairSrc_symmDiff_pairSrc, pairSrc_symmDiff_pairSrc] at hZ
      have h4 := innerOuterDefect_fourCurrent_le G betaC_four_pos.le hJ (pairSrc X₂ u)
        (pairSrc X₁ u) (pairSrc X₄ u) (pairSrc X₃ u) (ivInnerEdge n u (ρin R k))
        (ivOuterEdge n u (ρout R k)) (hSn k hk u X₂ f₂) (hSn k hk u X₁ f₁) (hSn k hk u X₄ f₄)
        (hSn k hk u X₃ f₃) (sumData G ⁻¹' A u) (sumData G ⁻¹' B u)
      calc _ = _ := congrArg abs hsw
        _ ≤ _ := h4
        _ = 4 * ε R * Z u := by rw [← hZ]; ring
        _ = _ := by ring
    · have := abs_innerOuterDefect_le (w := ivRW n X₁ X₂ X₃ X₄ u)
        (summable_reRootedWeight G _ _ _ _ _ _ _ _ u)
        (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u)
        (ivSumIn n u (ρin R k)) (ivSumOut n u (ρout R k)) (A u) (B u)
      have h0 : 0 ≤ 4 * ε R * Z u := mul_nonneg (mul_nonneg (by norm_num) (hε R)) (hZ0 u)
      linarith
  have hsumZ : ∑ u, Z u ≤ ivCard n X₁ X₂ X₃ X₄ :=
    sum_wInt_reRootedWeight_le G betaC_four_pos.le hJ _ _ _ _ _ _
  have hbuf := hBn h₁ h₂ h₃ h₄ k hk
  calc _ ≤ ∑ u, (4 * ε R * Z u + (if ρout R k ≤ supDist u.1 x₁.1 ∧ ρout R k ≤ supDist u.1 x₂.1 ∧
          ρout R k ≤ supDist u.1 x₃.1 ∧ ρout R k ≤ supDist u.1 x₄.1 then 0 else Z u)) :=
        Finset.sum_le_sum fun u _ => hpt u
    _ = 4 * ε R * ∑ u, Z u + ∑ u, (if ρout R k ≤ supDist u.1 x₁.1 ∧
          ρout R k ≤ supDist u.1 x₂.1 ∧ ρout R k ≤ supDist u.1 x₃.1 ∧
          ρout R k ≤ supDist u.1 x₄.1 then 0 else Z u) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 4 * ε R * ivCard n X₁ X₂ X₃ X₄ + η' R * ivCard n X₁ X₂ X₃ X₄ := by
        gcongr
        exact mul_nonneg (by norm_num) (hε R)
    _ = _ := by ring

/-! ### Headlines -/

/-- **Headline (generic sum-local block family):** as #122's
`adc_4d_infinite_volume_block_wick_tendsto_zero_of_localBlockEv`, with #112's box mixing replaced
by box mixing for sum events only. -/
theorem adc_4d_infinite_volume_block_wick_of_sumLocalBlockEv
    {T : ℕ → Finset ℕ} {b : ℕ → ℕ → Finset ℕ}
    (hb : ∀ R, ∀ j ∈ T R, b R j ⊆ ivScaleSet (Nat.sqrt (Nat.sqrt R)))
    (hd : ∀ R, ((T R : Finset ℕ) : Set ℕ).PairwiseDisjoint (b R))
    (hTt : Tendsto (fun R => (T R).card) atTop atTop) {Ev : IvEventFamily}
    {ρin ρout : ℕ → ℕ → ℕ} (hloc : IvEvSumLocal T Ev ρin ρout) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) {η δ γ : ℕ → ℝ} (hη : ∀ R, 0 ≤ η R) (hδ : ∀ R, 0 ≤ δ R)
    (hγ : ∀ R, 0 ≤ γ R) (hηt : Tendsto η atTop (nhds 0)) (hδt : Tendsto δ atTop (nhds 0))
    (hγt : Tendsto γ atTop (nhds 0))
    (hhit : InfVol4EvHitDeficit (fun R => Nat.sqrt (Nat.sqrt R)) T Ev c₀ η)
    (hmix : InfVol4ReRootedSumBoxMixing (fun R => Nat.sqrt (Nat.sqrt R)) T ρin ρout δ)
    (hglue : InfVol4BlockGlue (fun R => Nat.sqrt (Nat.sqrt R)) T b Ev γ) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  obtain ⟨M, ε, hM, hMt, hε, hεt, hcl⟩ := exists_reRootedClustering_of_blockEv hb hd hTt hc₀
    hc₁ hη (fun R => mul_nonneg zero_le_two (hδ R)) hγ hηt (by simpa using hδt.const_mul 2) hγt
    hhit (evOuterMixing_of_sumBoxMixing hloc hmix) hglue
  exact adc_4d_infinite_volume_block_wick_tendsto_zero_of_reRooted hM hε hMt hεt hcl

/-- **Headline (geometric wide annuli, sum box mixing):** #122's
`adc_4d_infinite_volume_block_wick_of_wideAnnuli` with `InfVol4ReRootedBoxMixing` weakened to
`InfVol4ReRootedSumBoxMixing`. -/
theorem adc_4d_infinite_volume_block_wick_of_wideAnnuli_sumMixing
    {m : ℕ} (hm : 2 ≤ m) {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) {η δ γ : ℕ → ℝ}
    (hη : ∀ R, 0 ≤ η R) (hδ : ∀ R, 0 ≤ δ R) (hγ : ∀ R, 0 ≤ γ R)
    (hηt : Tendsto η atTop (nhds 0)) (hδt : Tendsto δ atTop (nhds 0))
    (hγt : Tendsto γ atTop (nhds 0))
    (hmom : InfVol4WideMomentRatio (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndex m (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) m j)
      (fun _ j => ivGeoLo m j) (fun _ j => ivGeoHi m j) c₀ η)
    (hmix : InfVol4ReRootedSumBoxMixing (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndex m (Nat.sqrt (Nat.sqrt R)))
      (fun _ j => ivGeoHi m j) (fun _ j => ivGeoOut m j) δ)
    (hglue : InfVol4BlockGlue (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndex m (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) m j)
      (ivWideShellEv (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) m j)
        (fun _ j => ivGeoLo m j) fun _ j => ivGeoHi m j) γ) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  have hL : Tendsto (fun R => Nat.sqrt (Nat.sqrt R)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_sqrt_atTop
  exact adc_4d_infinite_volume_block_wick_of_sumLocalBlockEv
    (fun R j _ => ivGeoBlock_subset _ _ _) (fun R => ivGeoBlock_disjoint (by omega) _ _)
    (tendsto_card_ivGeoIndex hm hL) (ivGeo_sumLocal (by omega) _ _) hc₀ hc₁
    (fun R => mul_nonneg hc₀.le (hη R)) hδ hγ (by simpa using hηt.const_mul c₀) hδt hγt
    (evHitDeficit_of_wideMomentRatio hc₀.le hmom) hmix hglue

/-- **Headline (P35-C7a, product reduction):** at `L R = ⌊R^{1/4}⌋`, `m ≥ 2`, on #122's
geometric wide annuli (`ρin = 4^{m^{2j+1}}`, `ρout = ρin^m`): the wide moment ratio at a constant
`0 < c₀ ≤ 1` (`η → 0`), the regular-source weight (`η' → 0`), **single-current** box mixing
(`ε → 0`, ADC Thm 6.4 for one current), the source buffer weight (`η'' → 0`) and the block glue
(`γ → 0`) give the 4D block-spin Wick limit and `m₂ → ∞`. -/
theorem adc_4d_infinite_volume_block_wick_of_wideAnnuli_singleCurrent
    {m : ℕ} (hm : 2 ≤ m) {Good : IvGoodPoint} {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    {η η' ε η'' γ : ℕ → ℝ} (hη : ∀ R, 0 ≤ η R) (hη' : ∀ R, 0 ≤ η' R) (hε : ∀ R, 0 ≤ ε R)
    (hη'' : ∀ R, 0 ≤ η'' R) (hγ : ∀ R, 0 ≤ γ R) (hηt : Tendsto η atTop (nhds 0))
    (hη't : Tendsto η' atTop (nhds 0)) (hεt : Tendsto ε atTop (nhds 0))
    (hη''t : Tendsto η'' atTop (nhds 0)) (hγt : Tendsto γ atTop (nhds 0))
    (hon : InfVol4WideMomentRatioOn (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndex m (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) m j)
      (fun _ j => ivGeoLo m j) (fun _ j => ivGeoHi m j) Good c₀ η)
    (hbad : InfVol4BadSourceWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndex m (Nat.sqrt (Nat.sqrt R))) Good η')
    (hsingle : InfVol4SingleCurrentBoxMixing (fun R => ivGeoIndex m (Nat.sqrt (Nat.sqrt R)))
      (fun _ j => ivGeoHi m j) (fun _ j => ivGeoOut m j) ε)
    (hbuf : InfVol4SourceBufferWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndex m (Nat.sqrt (Nat.sqrt R))) (fun _ j => ivGeoOut m j) η'')
    (hglue : InfVol4BlockGlue (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndex m (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) m j)
      (ivWideShellEv (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) m j)
        (fun _ j => ivGeoLo m j) fun _ j => ivGeoHi m j) γ) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_of_wideAnnuli_sumMixing hm hc₀ hc₁
    (fun R => add_nonneg (hη R) (hη' R))
    (fun R => add_nonneg (mul_nonneg (by norm_num) (hε R)) (hη'' R)) hγ
    (by simpa using hηt.add hη't) (by simpa using (hεt.const_mul 4).add hη''t) hγt
    (wideMomentRatio_of_on_of_bad hon hbad) (sumBoxMixing_of_singleCurrent hε hsingle hbuf) hglue

/-! ### Trimmed geometric blocks: the buffer zone stays below `L^{1/m²}` -/

/-- **Trimmed top half:** `T' = [⌊J/2⌋, J - 1)`, #122's index set without its top block. -/
noncomputable def ivGeoIndexTrim (m L : ℕ) : Finset ℕ :=
  Finset.Ico (ivGeoJ m L / 2) (ivGeoJ m L - 1)

lemma ivGeoIndexTrim_subset (m L : ℕ) : ivGeoIndexTrim m L ⊆ ivGeoIndex m L := by
  intro j hj
  simp only [ivGeoIndexTrim, ivGeoIndex, Finset.mem_Ico] at hj ⊢
  omega

/-- `#T' → ∞` for `m ≥ 2`. -/
theorem tendsto_card_ivGeoIndexTrim {m : ℕ} (hm : 2 ≤ m) {L : ℕ → ℕ}
    (hL : Tendsto L atTop atTop) :
    Tendsto (fun R => (ivGeoIndexTrim m (L R)).card) atTop atTop := by
  refine tendsto_atTop_mono (fun R => ?_)
    ((tendsto_sub_atTop_nat 1).comp (tendsto_ivGeoJ_half hm hL))
  simp only [Function.comp, ivGeoIndexTrim, Nat.card_Ico]
  omega

/-- **The outer mixing radius is at most `L^{1/m²}`** on the trimmed blocks:
`(4^{m^{2j+2}})^{m²} ≤ L`, so `ρout / L → 0` and the buffer zone `|u - xᵢ| < ρout` carries a
vanishing share of a tree weight spread at scale `≥ L` (heuristic `(ρout/L)²`, not proved here).
On #122's untrimmed top block `ρout` can be as large as `L`. -/
theorem ivGeoOut_pow_le {m : ℕ} (hm : 2 ≤ m) {L j : ℕ} (hL : 4 ≤ L)
    (hj : j ∈ ivGeoIndexTrim m L) : ivGeoOut m j ^ (m ^ 2) ≤ L := by
  have hjJ : j + 2 ≤ ivGeoJ m L := by
    simp only [ivGeoIndexTrim, Finset.mem_Ico] at hj
    omega
  have hlog : Nat.log 4 L ≠ 0 := by
    have : 1 ≤ Nat.log 4 L := Nat.le_log_of_pow_le (by norm_num) (by simpa using hL)
    omega
  have hexp : m ^ (2 * j + 2) * m ^ 2 ≤ Nat.log 4 L :=
    calc m ^ (2 * j + 2) * m ^ 2 = m ^ (2 * (j + 2)) := by rw [← pow_add]; ring_nf
      _ ≤ m ^ (2 * ivGeoJ m L) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (m ^ 2) ^ ivGeoJ m L := by rw [← pow_mul]
      _ ≤ Nat.log 4 L := Nat.pow_log_le_self _ hlog
  unfold ivGeoOut
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by norm_num) hexp).trans (Nat.pow_log_le_self 4 (by omega))

/-- **Headline (P35-C7a, product reduction on trimmed blocks):** as
`adc_4d_infinite_volume_block_wick_of_wideAnnuli_singleCurrent`, on the trimmed index set
`T' = [⌊J/2⌋, J - 1)` (where `ρout ≤ L^{1/m²}`, `ivGeoOut_pow_le`). -/
theorem adc_4d_infinite_volume_block_wick_of_trimmedAnnuli_singleCurrent
    {m : ℕ} (hm : 2 ≤ m) {Good : IvGoodPoint} {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    {η η' ε η'' γ : ℕ → ℝ} (hη : ∀ R, 0 ≤ η R) (hη' : ∀ R, 0 ≤ η' R) (hε : ∀ R, 0 ≤ ε R)
    (hη'' : ∀ R, 0 ≤ η'' R) (hγ : ∀ R, 0 ≤ γ R) (hηt : Tendsto η atTop (nhds 0))
    (hη't : Tendsto η' atTop (nhds 0)) (hεt : Tendsto ε atTop (nhds 0))
    (hη''t : Tendsto η'' atTop (nhds 0)) (hγt : Tendsto γ atTop (nhds 0))
    (hon : InfVol4WideMomentRatioOn (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim m (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) m j)
      (fun _ j => ivGeoLo m j) (fun _ j => ivGeoHi m j) Good c₀ η)
    (hbad : InfVol4BadSourceWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim m (Nat.sqrt (Nat.sqrt R))) Good η')
    (hsingle : InfVol4SingleCurrentBoxMixing (fun R => ivGeoIndexTrim m (Nat.sqrt (Nat.sqrt R)))
      (fun _ j => ivGeoHi m j) (fun _ j => ivGeoOut m j) ε)
    (hbuf : InfVol4SourceBufferWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim m (Nat.sqrt (Nat.sqrt R))) (fun _ j => ivGeoOut m j) η'')
    (hglue : InfVol4BlockGlue (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim m (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) m j)
      (ivWideShellEv (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) m j)
        (fun _ j => ivGeoLo m j) fun _ j => ivGeoHi m j) γ) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  have hL : Tendsto (fun R => Nat.sqrt (Nat.sqrt R)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_sqrt_atTop
  exact adc_4d_infinite_volume_block_wick_of_sumLocalBlockEv
    (fun R j _ => ivGeoBlock_subset _ _ _) (fun R => ivGeoBlock_disjoint (by omega) _ _)
    (tendsto_card_ivGeoIndexTrim hm hL) (ivGeo_sumLocal (by omega) _ _) hc₀ hc₁
    (fun R => mul_nonneg hc₀.le (add_nonneg (hη R) (hη' R)))
    (fun R => add_nonneg (mul_nonneg (by norm_num) (hε R)) (hη'' R)) hγ
    (by simpa using (hηt.add hη't).const_mul c₀) (by simpa using (hεt.const_mul 4).add hη''t)
    hγt (evHitDeficit_of_wideMomentRatio hc₀.le (wideMomentRatio_of_on_of_bad hon hbad))
    (sumBoxMixing_of_singleCurrent hε hsingle hbuf) hglue

end InfiniteVolume

end Triviality
end Ising
end StatMech
