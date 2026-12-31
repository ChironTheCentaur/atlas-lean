/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# Factor-by-factor comparison of the true and frozen box kernels (rung K2B-4c, step 3 combinator)

`BoxKernelRayBounds3D.ray_bounds_of_factor` needs, for the remainder
`E = |Δ|² (k^box − K) / M = (k^box − K) / Γ` (`M = |Δ|² Γ`, `Γ > 0` a Gaussian envelope),
the two bounds `|E| ≤ C x d w` and `‖DE‖ ≤ C x w` (`d = |Z − Y|`). Both kernels are products of
factors on each sheet (launch density, own-bend weight `W′`, conjugation `e^{−FΔ₀}`, the ratio
`(x(Z)/x(Y))^{r−2}`, the two launch tensors), so the comparison is a telescoping of products.

This module proves that telescoping once, with every factor bound a hypothesis:

* `abs_prod_sub_prod_le`: `|f_i| , |g_i| ≤ G_i` and `|f_i − g_i| ≤ η G_i` give
  `|∏ f − ∏ g| ≤ n η ∏ G` (`n` factors).
* `hasFDerivAt_prod_sub_prod`: with also `‖f_i′‖, ‖g_i′‖ ≤ L G_i` and `‖f_i′ − g_i′‖ ≤ η′ G_i`,
  the derivatives of the two products differ by at most `(n (n − 1) η L + n η′) ∏ G`.
* `quot_bounds`: the size and derivative of `(k − K)/Γ` from those of `k − K` and
  `‖DΓ‖ ≤ L Γ`.
* `factor_bounds` (headline, the step-3 combinator): per-factor RELATIVE errors
  `η ≤ C₀ x d`, `η L ≤ C₁ x`, `η′ ≤ C₂ x`, and the envelope ratio `∏ G ≤ B Γ w` give exactly
  the `hE`, `hDE` shapes of `ray_bounds_of_factor` with `C = n B max C₀ (n C₁ + C₂)`.
  `two_sheet` adds the two sheets (`s > 0` and `s < 0`) of `launchKernel` before the quotient.

The factor discharges themselves (each `|f_true − f_frozen| ≤ η G` from the box comparison
`BoxModelOwnBend3D.box_model_le` / `box_model_fderiv_le`) are NOT in this module; see
`HANDOFF_K2B4C_STEP3B.md`. The relative-error form is forced by the steep-endpoint point:
`λ = v₀/s` moves by `|δv|/s + |v₀||δs|/s²`, which is only `O(t|Δ|)` after the factor
`(1 + λ²)` is charged to the envelope `G` of `W′` (its Gaussian `e^{−Fλ²/(2κ)}` pays for it),
so `G` must be allowed to differ from the frozen factor itself.
-/

@[expose] public section

noncomputable section

open Finset

namespace MathlibExt.Analysis.Scattering.BoxKernelFactorCompare3D

variable {ι : Type*}

theorem abs_prod_le (s : Finset ι) {g G : ι → ℝ} (hg : ∀ i ∈ s, |g i| ≤ G i) :
    |∏ i ∈ s, g i| ≤ ∏ i ∈ s, G i := by
  rw [abs_prod]; exact prod_le_prod₀ (fun i _ => abs_nonneg _) hg

theorem prod_env_nonneg (s : Finset ι) {g G : ι → ℝ} (hg : ∀ i ∈ s, |g i| ≤ G i) :
    0 ≤ ∏ i ∈ s, G i :=
  prod_nonneg fun i hi => (abs_nonneg _).trans (hg i hi)

/-- **Size telescoping.** `|∏ f − ∏ g| ≤ n η ∏ G`. -/
theorem abs_prod_sub_prod_le (s : Finset ι) {f g G : ι → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hf : ∀ i ∈ s, |f i| ≤ G i) (hg : ∀ i ∈ s, |g i| ≤ G i)
    (hfg : ∀ i ∈ s, |f i - g i| ≤ η * G i) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ s.card * η * ∏ i ∈ s, G i := by
  classical
  revert hf hg hfg
  induction s using Finset.induction_on with
  | empty => intros; simp
  | insert a s ha ih =>
    intro hf hg hfg
    have hf' : ∀ i ∈ s, |f i| ≤ G i := fun i hi => hf i (mem_insert_of_mem hi)
    have hg' : ∀ i ∈ s, |g i| ≤ G i := fun i hi => hg i (mem_insert_of_mem hi)
    have hfg' : ∀ i ∈ s, |f i - g i| ≤ η * G i := fun i hi => hfg i (mem_insert_of_mem hi)
    have hfa := hf a (mem_insert_self a s)
    have hfga := hfg a (mem_insert_self a s)
    have hGa : 0 ≤ G a := (abs_nonneg _).trans hfa
    have hG := prod_env_nonneg s hg'
    have hqg := abs_prod_le s hg'
    have hih := ih hf' hg' hfg'
    rw [prod_insert ha, prod_insert ha, prod_insert ha, card_insert_of_notMem ha]
    have key : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i := by ring
    rw [key]
    calc _ ≤ |f a| * |∏ i ∈ s, f i - ∏ i ∈ s, g i| + |f a - g a| * |∏ i ∈ s, g i| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ G a * (s.card * η * ∏ i ∈ s, G i) + (η * G a) * ∏ i ∈ s, G i := by
          gcongr
      _ = _ := by push_cast; ring

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Derivative telescoping.** The products of `f` and of `g` have derivatives `P′`, `Q′` with
`‖P′‖, ‖Q′‖ ≤ n L ∏ G` and `‖P′ − Q′‖ ≤ (n (n − 1) η L + n η′) ∏ G`. -/
theorem hasFDerivAt_prod_sub_prod (s : Finset ι) {f g : ι → X → ℝ} {f' g' : ι → X →L[ℝ] ℝ}
    {p : X} {G : ι → ℝ} {η η' L : ℝ} (hη : 0 ≤ η)
    (hfd : ∀ i ∈ s, HasFDerivAt (f i) (f' i) p) (hgd : ∀ i ∈ s, HasFDerivAt (g i) (g' i) p)
    (hf : ∀ i ∈ s, |f i p| ≤ G i) (hg : ∀ i ∈ s, |g i p| ≤ G i)
    (hfg : ∀ i ∈ s, |f i p - g i p| ≤ η * G i)
    (hf' : ∀ i ∈ s, ‖f' i‖ ≤ L * G i) (hg' : ∀ i ∈ s, ‖g' i‖ ≤ L * G i)
    (hfg' : ∀ i ∈ s, ‖f' i - g' i‖ ≤ η' * G i) :
    ∃ P' Q' : X →L[ℝ] ℝ, HasFDerivAt (fun y => ∏ i ∈ s, f i y) P' p ∧
      HasFDerivAt (fun y => ∏ i ∈ s, g i y) Q' p ∧
      ‖P'‖ ≤ s.card * L * ∏ i ∈ s, G i ∧ ‖Q'‖ ≤ s.card * L * ∏ i ∈ s, G i ∧
      ‖P' - Q'‖ ≤ (s.card * (s.card - 1) * η * L + s.card * η') * ∏ i ∈ s, G i := by
  classical
  revert hfd hgd hf hg hfg hf' hg' hfg'
  induction s using Finset.induction_on with
  | empty =>
    intros
    refine ⟨0, 0, ?_, ?_, by simp, by simp, by simp⟩
    · simpa using hasFDerivAt_const (1 : ℝ) p
    · simpa using hasFDerivAt_const (1 : ℝ) p
  | insert a s ha ih =>
    intro hfd hgd hf hg hfg hf' hg' hfg'
    have hm : ∀ i ∈ s, i ∈ insert a s := fun i hi => mem_insert_of_mem hi
    have h0 := mem_insert_self a s
    obtain ⟨P', Q', hP, hQ, hPn, hQn, hPQ⟩ := ih (fun i hi => hfd i (hm i hi))
      (fun i hi => hgd i (hm i hi)) (fun i hi => hf i (hm i hi)) (fun i hi => hg i (hm i hi))
      (fun i hi => hfg i (hm i hi)) (fun i hi => hf' i (hm i hi)) (fun i hi => hg' i (hm i hi))
      (fun i hi => hfg' i (hm i hi))
    have hFs : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y :=
      funext fun y => prod_insert ha
    have hGs : (fun y => ∏ i ∈ insert a s, g i y) = fun y => g a y * ∏ i ∈ s, g i y :=
      funext fun y => prod_insert ha
    have hfs : ∀ i ∈ s, |f i p| ≤ G i := fun i hi => hf i (hm i hi)
    have hgs : ∀ i ∈ s, |g i p| ≤ G i := fun i hi => hg i (hm i hi)
    have hG := prod_env_nonneg s hgs
    have hGa : 0 ≤ G a := (abs_nonneg _).trans (hf a h0)
    have hqf := abs_prod_le s hfs
    have hqg := abs_prod_le s hgs
    have hsz := abs_prod_sub_prod_le s hη hfs hgs (fun i hi => hfg i (hm i hi))
    have hn : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    refine ⟨f a p • P' + (∏ i ∈ s, f i p) • f' a, g a p • Q' + (∏ i ∈ s, g i p) • g' a,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [hFs]; exact (hfd a h0).mul hP
    · rw [hGs]; exact (hgd a h0).mul hQ
    · rw [prod_insert ha, card_insert_of_notMem ha]
      calc _ ≤ ‖f a p • P'‖ + ‖(∏ i ∈ s, f i p) • f' a‖ := norm_add_le _ _
        _ = |f a p| * ‖P'‖ + |∏ i ∈ s, f i p| * ‖f' a‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ G a * (s.card * L * ∏ i ∈ s, G i) + (∏ i ∈ s, G i) * (L * G a) := by
            gcongr
            · exact hf a h0
            · exact hf' a h0
        _ = _ := by push_cast; ring
    · rw [prod_insert ha, card_insert_of_notMem ha]
      calc _ ≤ ‖g a p • Q'‖ + ‖(∏ i ∈ s, g i p) • g' a‖ := norm_add_le _ _
        _ = |g a p| * ‖Q'‖ + |∏ i ∈ s, g i p| * ‖g' a‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ G a * (s.card * L * ∏ i ∈ s, G i) + (∏ i ∈ s, G i) * (L * G a) := by
            gcongr
            · exact hg a h0
            · exact hg' a h0
        _ = _ := by push_cast; ring
    · rw [prod_insert ha, card_insert_of_notMem ha]
      have key : f a p • P' + (∏ i ∈ s, f i p) • f' a - (g a p • Q' + (∏ i ∈ s, g i p) • g' a) =
          f a p • (P' - Q') + (f a p - g a p) • Q' + (∏ i ∈ s, f i p) • (f' a - g' a) +
            (∏ i ∈ s, f i p - ∏ i ∈ s, g i p) • g' a := by
        module
      rw [key]
      calc _ ≤ ‖f a p • (P' - Q')‖ + ‖(f a p - g a p) • Q'‖ +
            ‖(∏ i ∈ s, f i p) • (f' a - g' a)‖ +
            ‖(∏ i ∈ s, f i p - ∏ i ∈ s, g i p) • g' a‖ :=
          (norm_add_le _ _).trans (by
            gcongr; exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _))
        _ = |f a p| * ‖P' - Q'‖ + |f a p - g a p| * ‖Q'‖ +
            |∏ i ∈ s, f i p| * ‖f' a - g' a‖ +
            |∏ i ∈ s, f i p - ∏ i ∈ s, g i p| * ‖g' a‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ G a * ((s.card * (s.card - 1) * η * L + s.card * η') * ∏ i ∈ s, G i) +
            (η * G a) * (s.card * L * ∏ i ∈ s, G i) +
            (∏ i ∈ s, G i) * (η' * G a) +
            (s.card * η * ∏ i ∈ s, G i) * (L * G a) := by
            gcongr
            · exact hf a h0
            · exact hfg a h0
            · exact hfg' a h0
            · exact hg' a h0
        _ = _ := by push_cast; ring

/-- **The quotient `(k − K)/Γ`.** From `|k − K| ≤ δ`, `‖k′ − K′‖ ≤ δ′` and `‖Γ′‖ ≤ L Γ`
(`Γ > 0` at `p`): `|E| ≤ δ/Γ` and `‖E′‖ ≤ (δ′ + δ L)/Γ`. -/
theorem quot_bounds {k K Γ : X → ℝ} {k' K' Γ' : X →L[ℝ] ℝ} {p : X} {δ δ' L : ℝ}
    (hk : HasFDerivAt k k' p) (hK : HasFDerivAt K K' p) (hΓ : HasFDerivAt Γ Γ' p)
    (hΓp : 0 < Γ p) (hδ : |k p - K p| ≤ δ) (hδ' : ‖k' - K'‖ ≤ δ') (hL : ‖Γ'‖ ≤ L * Γ p) :
    |(k p - K p) / Γ p| ≤ δ / Γ p ∧
    ∃ E' : X →L[ℝ] ℝ, HasFDerivAt (fun y => (k y - K y) / Γ y) E' p ∧
      ‖E'‖ ≤ (δ' + δ * L) / Γ p := by
  refine ⟨?_, ?_⟩
  · rw [abs_div, abs_of_pos hΓp]; gcongr
  have hinv : HasFDerivAt (fun y => (Γ y)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(Γ p ^ 2)⁻¹)).comp Γ') p :=
    (hasFDerivAt_inv hΓp.ne').comp p hΓ
  have hfun : (fun y => (k y - K y) / Γ y) = fun y => (k y - K y) * (Γ y)⁻¹ :=
    funext fun y => div_eq_mul_inv _ _
  refine ⟨(k p - K p) • (ContinuousLinearMap.toSpanSingleton ℝ (-(Γ p ^ 2)⁻¹)).comp Γ' +
    (Γ p)⁻¹ • (k' - K'), ?_, ?_⟩
  · rw [hfun]; exact (hk.sub hK).mul hinv
  have hc : ‖(ContinuousLinearMap.toSpanSingleton ℝ (-(Γ p ^ 2)⁻¹)).comp Γ'‖ ≤
      (Γ p ^ 2)⁻¹ * ‖Γ'‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [ContinuousLinearMap.norm_toSpanSingleton, norm_neg, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hδ
  calc _ ≤ |k p - K p| * ((Γ p ^ 2)⁻¹ * ‖Γ'‖) + (Γ p)⁻¹ * ‖k' - K'‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hΓp]
        gcongr
    _ ≤ δ * ((Γ p ^ 2)⁻¹ * (L * Γ p)) + (Γ p)⁻¹ * δ' := by gcongr
    _ = (δ' + δ * L) / Γ p := by field_simp; ring

/-- Size and derivative of the difference of two two-sheet kernels from those of each sheet. -/
theorem two_sheet {P₁ P₂ Q₁ Q₂ : X → ℝ} {P₁' P₂' Q₁' Q₂' : X →L[ℝ] ℝ} {p : X} {δ₁ δ₂ δ₁' δ₂' : ℝ}
    (hP₁ : HasFDerivAt P₁ P₁' p) (hP₂ : HasFDerivAt P₂ P₂' p)
    (hQ₁ : HasFDerivAt Q₁ Q₁' p) (hQ₂ : HasFDerivAt Q₂ Q₂' p)
    (h₁ : |P₁ p - Q₁ p| ≤ δ₁) (h₂ : |P₂ p - Q₂ p| ≤ δ₂)
    (h₁' : ‖P₁' - Q₁'‖ ≤ δ₁') (h₂' : ‖P₂' - Q₂'‖ ≤ δ₂') :
    HasFDerivAt (fun y => P₁ y + P₂ y) (P₁' + P₂') p ∧
    HasFDerivAt (fun y => Q₁ y + Q₂ y) (Q₁' + Q₂') p ∧
    |(P₁ p + P₂ p) - (Q₁ p + Q₂ p)| ≤ δ₁ + δ₂ ∧ ‖(P₁' + P₂') - (Q₁' + Q₂')‖ ≤ δ₁' + δ₂' := by
  refine ⟨hP₁.add hP₂, hQ₁.add hQ₂, ?_, ?_⟩
  · calc _ = |(P₁ p - Q₁ p) + (P₂ p - Q₂ p)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  · calc _ = ‖(P₁' - Q₁') + (P₂' - Q₂')‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h₁' h₂')

/-- The constant of `factor_bounds`. -/
def factorConst (n B C₀ C₁ C₂ : ℝ) : ℝ := n * B * max C₀ (n * C₁ + C₂)

/-- **Step-3 combinator (one sheet).** On `E3 × E3` (any normed space `X`, any distance `d`), let
the true and frozen kernels at `p` be the products `∏ f_i` and `∏ g_i` of `n = #s` factors, and
`Γ > 0` the envelope with `M = |Δ|² Γ`. If each factor obeys the relative bounds
`|f_i|, |g_i| ≤ G_i`, `|f_i − g_i| ≤ η G_i`, `‖f_i′‖, ‖g_i′‖ ≤ L G_i`, `‖f_i′ − g_i′‖ ≤ η′ G_i`,
with `‖Γ′‖ ≤ L Γ`, `η ≤ C₀ x d`, `η L ≤ C₁ x`, `η′ ≤ C₂ x` and `∏ G ≤ B Γ w`, then
`E = (∏ f − ∏ g)/Γ` satisfies `|E| ≤ C x d w` and `‖E′‖ ≤ C x w`,
`C = factorConst n B C₀ C₁ C₂`: the `hE`, `hDE` shapes of `ray_bounds_of_factor`. -/
theorem factor_bounds (s : Finset ι) {f g : ι → X → ℝ} {f' g' : ι → X →L[ℝ] ℝ}
    {Γ : X → ℝ} {Γ' : X →L[ℝ] ℝ} {p : X} {G : ι → ℝ} {η η' L B C₀ C₁ C₂ x d w : ℝ}
    (hη : 0 ≤ η) (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hx : 0 ≤ x) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (hfd : ∀ i ∈ s, HasFDerivAt (f i) (f' i) p) (hgd : ∀ i ∈ s, HasFDerivAt (g i) (g' i) p)
    (hΓ : HasFDerivAt Γ Γ' p) (hΓp : 0 < Γ p) (hΓ' : ‖Γ'‖ ≤ L * Γ p)
    (hf : ∀ i ∈ s, |f i p| ≤ G i) (hg : ∀ i ∈ s, |g i p| ≤ G i)
    (hfg : ∀ i ∈ s, |f i p - g i p| ≤ η * G i)
    (hf' : ∀ i ∈ s, ‖f' i‖ ≤ L * G i) (hg' : ∀ i ∈ s, ‖g' i‖ ≤ L * G i)
    (hfg' : ∀ i ∈ s, ‖f' i - g' i‖ ≤ η' * G i)
    (hη0 : η ≤ C₀ * x * d) (hη1 : η * L ≤ C₁ * x) (hη2 : η' ≤ C₂ * x)
    (henv : ∏ i ∈ s, G i ≤ B * Γ p * w) :
    |(∏ i ∈ s, f i p - ∏ i ∈ s, g i p) / Γ p| ≤
        factorConst s.card B C₀ C₁ C₂ * x * d * w ∧
    ∃ E' : X →L[ℝ] ℝ,
      HasFDerivAt (fun y => (∏ i ∈ s, f i y - ∏ i ∈ s, g i y) / Γ y) E' p ∧
      ‖E'‖ ≤ factorConst s.card B C₀ C₁ C₂ * x * w := by
  obtain ⟨P', Q', hP, hQ, -, -, hPQ⟩ :=
    hasFDerivAt_prod_sub_prod s hη hfd hgd hf hg hfg hf' hg' hfg'
  have hsz := abs_prod_sub_prod_le s hη hf hg hfg
  obtain ⟨hE, E', hE'd, hE'⟩ := quot_bounds hP hQ hΓ hΓp hsz hPQ hΓ'
  set n : ℝ := (s.card : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set PG := ∏ i ∈ s, G i
  have hPG : 0 ≤ PG := prod_env_nonneg s hg
  have hm0 : C₀ ≤ max C₀ (n * C₁ + C₂) := le_max_left _ _
  have hm1 : n * C₁ + C₂ ≤ max C₀ (n * C₁ + C₂) := le_max_right _ _
  have hPGΓ : PG / Γ p ≤ B * w := by rw [div_le_iff₀ hΓp]; linarith
  have hBw : 0 ≤ B * w := by positivity
  refine ⟨hE.trans ?_, E', hE'd, hE'.trans ?_⟩
  · calc n * η * PG / Γ p = n * η * (PG / Γ p) := by ring
      _ ≤ n * (C₀ * x * d) * (B * w) := by gcongr
      _ ≤ n * (max C₀ (n * C₁ + C₂) * x * d) * (B * w) := by gcongr
      _ = _ := by unfold factorConst; ring
  · -- (n (n-1) η L + n η') Π + n η Π L over Γ, = (n² η L + n η') Π / Γ
    have hnum : (n * (n - 1) * η * L + n * η') * PG + n * η * PG * L =
        (n * (n * (η * L)) + n * η') * PG := by ring
    calc ((n * (n - 1) * η * L + n * η') * PG + n * η * PG * L) / Γ p
        = (n * (n * (η * L)) + n * η') * (PG / Γ p) := by rw [hnum]; ring
      _ ≤ (n * (n * (C₁ * x)) + n * (C₂ * x)) * (B * w) := by gcongr
      _ = n * (n * C₁ + C₂) * x * (B * w) := by ring
      _ ≤ n * max C₀ (n * C₁ + C₂) * x * (B * w) := by gcongr
      _ = _ := by unfold factorConst; ring

end MathlibExt.Analysis.Scattering.BoxKernelFactorCompare3D
