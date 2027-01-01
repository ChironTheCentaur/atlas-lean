/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# A calculus of true-versus-frozen comparisons with derivatives (rung K2B-4c, step 3, part e)

Every amplitude factor of the launch kernel is a scalar expression in the launch coordinates
`(λ, s, cos θ, sin θ)` (and the bend `κ(θ)`), evaluated once at the true launch and once at the
frozen one. `factor_bounds` needs, per factor, the size of the frozen value and derivative and
the differences of values AND derivatives. This module packages that as one predicate and proves
it is closed under the operations the factors are built from, so each factor is discharged by
composition instead of by hand.

`Cmp f g f' g' p η η' B L`: `f, g` differentiable at `p` with derivatives `f', g'`,
`|f p − g p| ≤ η`, `‖f' − g'‖ ≤ η'`, `|g p| ≤ B`, `‖g'‖ ≤ L` (`g` = frozen, `f` = true).

* `Cmp.const`, `Cmp.add`, `Cmp.sub`, `Cmp.neg`, `Cmp.smul` (by a constant), `Cmp.mul`,
* `Cmp.comp` (outer scalar function `φ`, `C²` on the segment between the two values, with
  `|φ′| ≤ A₁`, `|φ″| ≤ A₂` there): `η ↦ A₁ η`, `η′ ↦ A₂ η (L + η′) + A₁ η′` (mean value),
* `Cmp.inv` (`|g p| ≥ m > 0`, `η ≤ m/2`): `η ↦ 2η/m²`, derivative from `Cmp.comp` with `x⁻¹`,
* `Cmp.exp`. (Powers are iterated `Cmp.mul`.)

The bounds `A₁, A₂` are supplied by the consumer, so an envelope (e.g. the Gaussian `e^{−cλ²/4}`
moved along the segment by `LaunchGaussDeriv3D.exp_shift_le`) enters through them.
-/

@[expose] public section

noncomputable section

open Real Set

namespace MathlibExt.Analysis.Scattering.LaunchCmpCalc3D

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The comparison predicate (`g` frozen, `f` true). -/
def Cmp (f g : X → ℝ) (f' g' : X →L[ℝ] ℝ) (p : X) (η η' B L : ℝ) : Prop :=
  HasFDerivAt f f' p ∧ HasFDerivAt g g' p ∧ |f p - g p| ≤ η ∧ ‖f' - g'‖ ≤ η' ∧
    |g p| ≤ B ∧ ‖g'‖ ≤ L

namespace Cmp

variable {f g f₂ g₂ : X → ℝ} {f' g' f₂' g₂' : X →L[ℝ] ℝ} {p : X}
  {η η' B L η₂ η₂' B₂ L₂ : ℝ}

theorem eta_nonneg (h : Cmp f g f' g' p η η' B L) : 0 ≤ η := (abs_nonneg _).trans h.2.2.1
theorem eta'_nonneg (h : Cmp f g f' g' p η η' B L) : 0 ≤ η' := (norm_nonneg _).trans h.2.2.2.1
theorem B_nonneg (h : Cmp f g f' g' p η η' B L) : 0 ≤ B := (abs_nonneg _).trans h.2.2.2.2.1
theorem L_nonneg (h : Cmp f g f' g' p η η' B L) : 0 ≤ L := (norm_nonneg _).trans h.2.2.2.2.2

/-- The true value is within `B + η`. -/
theorem abs_f_le (h : Cmp f g f' g' p η η' B L) : |f p| ≤ B + η := by
  calc |f p| = |g p + (f p - g p)| := by ring_nf
    _ ≤ |g p| + |f p - g p| := abs_add_le _ _
    _ ≤ B + η := add_le_add h.2.2.2.2.1 h.2.2.1

/-- The true derivative is within `L + η′`. -/
theorem norm_f'_le (h : Cmp f g f' g' p η η' B L) : ‖f'‖ ≤ L + η' := by
  calc ‖f'‖ = ‖g' + (f' - g')‖ := by congr 1; abel
    _ ≤ ‖g'‖ + ‖f' - g'‖ := norm_add_le _ _
    _ ≤ L + η' := add_le_add h.2.2.2.2.2 h.2.2.2.1

theorem const (c : ℝ) (p : X) :
    Cmp (fun _ => c) (fun _ => c) (0 : X →L[ℝ] ℝ) 0 p 0 0 |c| 0 :=
  ⟨hasFDerivAt_const c p, hasFDerivAt_const c p, by simp, by simp, le_rfl, by simp⟩

theorem add (h : Cmp f g f' g' p η η' B L) (h₂ : Cmp f₂ g₂ f₂' g₂' p η₂ η₂' B₂ L₂) :
    Cmp (fun y => f y + f₂ y) (fun y => g y + g₂ y) (f' + f₂') (g' + g₂') p
      (η + η₂) (η' + η₂') (B + B₂) (L + L₂) := by
  obtain ⟨hf, hg, h1, h2, h3, h4⟩ := h
  obtain ⟨hf₂, hg₂, h1₂, h2₂, h3₂, h4₂⟩ := h₂
  refine ⟨hf.add hf₂, hg.add hg₂, ?_, ?_, ?_, ?_⟩
  · calc _ = |(f p - g p) + (f₂ p - g₂ p)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h1₂)
  · calc _ = ‖(f' - g') + (f₂' - g₂')‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h2 h2₂)
  · exact (abs_add_le _ _).trans (add_le_add h3 h3₂)
  · exact (norm_add_le _ _).trans (add_le_add h4 h4₂)

theorem smul (h : Cmp f g f' g' p η η' B L) (c : ℝ) :
    Cmp (fun y => c * f y) (fun y => c * g y) (c • f') (c • g') p
      (|c| * η) (|c| * η') (|c| * B) (|c| * L) := by
  obtain ⟨hf, hg, h1, h2, h3, h4⟩ := h
  refine ⟨hf.const_mul c, hg.const_mul c, ?_, ?_, ?_, ?_⟩
  · rw [← mul_sub, abs_mul]; gcongr
  · rw [show c • f' - c • g' = c • (f' - g') by module, norm_smul, Real.norm_eq_abs]; gcongr
  · rw [abs_mul]; gcongr
  · rw [norm_smul, Real.norm_eq_abs]; gcongr

theorem neg (h : Cmp f g f' g' p η η' B L) :
    Cmp (fun y => -f y) (fun y => -g y) (-f') (-g') p η η' B L := by
  obtain ⟨hf, hg, h1, h2, h3, h4⟩ := h
  refine ⟨hf.neg, hg.neg, ?_, ?_, ?_, ?_⟩
  · rw [show -f p - -g p = -(f p - g p) by ring, abs_neg]; exact h1
  · rw [show -f' - -g' = -(f' - g') by abel, norm_neg]; exact h2
  · rw [abs_neg]; exact h3
  · rw [norm_neg]; exact h4

theorem sub (h : Cmp f g f' g' p η η' B L) (h₂ : Cmp f₂ g₂ f₂' g₂' p η₂ η₂' B₂ L₂) :
    Cmp (fun y => f y - f₂ y) (fun y => g y - g₂ y) (f' - f₂') (g' - g₂') p
      (η + η₂) (η' + η₂') (B + B₂) (L + L₂) := by
  have := h.add h₂.neg
  simpa [sub_eq_add_neg] using this

/-- **Product rule.** -/
theorem mul (h : Cmp f g f' g' p η η' B L) (h₂ : Cmp f₂ g₂ f₂' g₂' p η₂ η₂' B₂ L₂) :
    Cmp (fun y => f y * f₂ y) (fun y => g y * g₂ y) (f p • f₂' + f₂ p • f') (g p • g₂' + g₂ p • g')
      p (η * (B₂ + η₂) + B * η₂)
      (η * (L₂ + η₂') + B * η₂' + η₂ * (L + η') + B₂ * η') (B * B₂) (B * L₂ + B₂ * L) := by
  have hfa := h.abs_f_le; have hf₂a := h₂.abs_f_le
  have hfn := h.norm_f'_le; have hf₂n := h₂.norm_f'_le
  have e0 := h.eta_nonneg; have e0' := h.eta'_nonneg; have b0 := h.B_nonneg
  have e2 := h₂.eta_nonneg; have e2' := h₂.eta'_nonneg; have b2 := h₂.B_nonneg
  have l0 := h.L_nonneg; have l2 := h₂.L_nonneg
  obtain ⟨hf, hg, h1, h2, h3, h4⟩ := h
  obtain ⟨hf₂, hg₂, h1₂, h2₂, h3₂, h4₂⟩ := h₂
  refine ⟨hf.fun_mul hf₂, hg.fun_mul hg₂, ?_, ?_, ?_, ?_⟩
  · have key : f p * f₂ p - g p * g₂ p = (f p - g p) * f₂ p + g p * (f₂ p - g₂ p) := by ring
    rw [key]
    calc _ ≤ |f p - g p| * |f₂ p| + |g p| * |f₂ p - g₂ p| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      _ ≤ η * (B₂ + η₂) + B * η₂ := by gcongr
  · have key : (f p • f₂' + f₂ p • f') - (g p • g₂' + g₂ p • g') =
        (f p - g p) • f₂' + g p • (f₂' - g₂') + (f₂ p - g₂ p) • f' + g₂ p • (f' - g') := by
      module
    rw [key]
    calc _ ≤ ‖(f p - g p) • f₂'‖ + ‖g p • (f₂' - g₂')‖ + ‖(f₂ p - g₂ p) • f'‖ +
          ‖g₂ p • (f' - g')‖ := by
          refine (norm_add_le _ _).trans ?_
          refine add_le_add ?_ le_rfl
          refine (norm_add_le _ _).trans ?_
          exact add_le_add (norm_add_le _ _) le_rfl
      _ = |f p - g p| * ‖f₂'‖ + |g p| * ‖f₂' - g₂'‖ + |f₂ p - g₂ p| * ‖f'‖ +
          |g₂ p| * ‖f' - g'‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  · rw [abs_mul]; gcongr
  · calc _ ≤ ‖g p • g₂'‖ + ‖g₂ p • g'‖ := norm_add_le _ _
      _ = |g p| * ‖g₂'‖ + |g₂ p| * ‖g'‖ := by simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ _ := by gcongr

/-- **Composition with a scalar `C²` function** (mean value on the segment of the two values). -/
theorem comp (h : Cmp f g f' g' p η η' B L) {φ φ' φ'' : ℝ → ℝ} {A₁ A₂ B₀ : ℝ}
    (hφ : ∀ x ∈ uIcc (g p) (f p), HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ uIcc (g p) (f p), HasDerivAt φ' (φ'' x) x)
    (hA₁ : ∀ x ∈ uIcc (g p) (f p), |φ' x| ≤ A₁) (hA₂ : ∀ x ∈ uIcc (g p) (f p), |φ'' x| ≤ A₂)
    (hB₀ : |φ (g p)| ≤ B₀) :
    Cmp (fun y => φ (f y)) (fun y => φ (g y)) (φ' (f p) • f') (φ' (g p) • g') p
      (A₁ * η) (A₂ * η * (L + η') + A₁ * η') B₀ (A₁ * L) := by
  have hfn := h.norm_f'_le
  have e0' := h.eta'_nonneg; have l0 := h.L_nonneg; have e0 := h.eta_nonneg
  obtain ⟨hf, hg, h1, h2, h3, h4⟩ := h
  have hgm : g p ∈ uIcc (g p) (f p) := left_mem_uIcc
  have hfm : f p ∈ uIcc (g p) (f p) := right_mem_uIcc
  have hA0 : 0 ≤ A₁ := (abs_nonneg _).trans (hA₁ _ hgm)
  have hA20 : 0 ≤ A₂ := (abs_nonneg _).trans (hA₂ _ hgm)
  have mv1 : |φ (f p) - φ (g p)| ≤ A₁ * |f p - g p| := by
    have := (convex_uIcc (g p) (f p)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hφ x hx).hasDerivWithinAt) (fun x hx => by
        rw [Real.norm_eq_abs]; exact hA₁ x hx) hgm hfm
    simpa [Real.norm_eq_abs] using this
  have mv2 : |φ' (f p) - φ' (g p)| ≤ A₂ * |f p - g p| := by
    have := (convex_uIcc (g p) (f p)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hφ' x hx).hasDerivWithinAt) (fun x hx => by
        rw [Real.norm_eq_abs]; exact hA₂ x hx) hgm hfm
    simpa [Real.norm_eq_abs] using this
  refine ⟨(hφ _ hfm).comp_hasFDerivAt p hf, (hφ _ hgm).comp_hasFDerivAt p hg, ?_, ?_, hB₀, ?_⟩
  · exact mv1.trans (by gcongr)
  · have key : φ' (f p) • f' - φ' (g p) • g' =
        (φ' (f p) - φ' (g p)) • f' + φ' (g p) • (f' - g') := by module
    rw [key]
    calc _ ≤ |φ' (f p) - φ' (g p)| * ‖f'‖ + |φ' (g p)| * ‖f' - g'‖ := by
          refine (norm_add_le _ _).trans ?_
          simp only [norm_smul, Real.norm_eq_abs, le_refl]
      _ ≤ (A₂ * η) * (L + η') + A₁ * η' := by
          have hm2 : |φ' (f p) - φ' (g p)| ≤ A₂ * η := mv2.trans (by gcongr)
          exact add_le_add (mul_le_mul hm2 hfn (norm_nonneg _) (mul_nonneg hA20 e0))
            (mul_le_mul (hA₁ _ hgm) h2 (norm_nonneg _) hA0)
  · rw [norm_smul, Real.norm_eq_abs]; gcongr; exact hA₁ _ hgm

/-- **Exponential.** On the segment `|e^x| ≤ e^{max}`. -/
theorem exp (h : Cmp f g f' g' p η η' B L) :
    Cmp (fun y => rexp (f y)) (fun y => rexp (g y)) (rexp (f p) • f') (rexp (g p) • g') p
      (rexp (max (g p) (f p)) * η)
      (rexp (max (g p) (f p)) * η * (L + η') + rexp (max (g p) (f p)) * η')
      (rexp (g p)) (rexp (max (g p) (f p)) * L) := by
  have hle : ∀ x ∈ uIcc (g p) (f p), |rexp x| ≤ rexp (max (g p) (f p)) := fun x hx => by
    rw [abs_of_pos (exp_pos _)]
    refine exp_le_exp.2 ?_
    rw [mem_uIcc] at hx
    rcases hx with ⟨_, h⟩ | ⟨_, h⟩
    · exact h.trans (le_max_right _ _)
    · exact h.trans (le_max_left _ _)
  exact h.comp (φ := rexp) (φ' := rexp) (φ'' := rexp) (fun x _ => hasDerivAt_exp x)
    (fun x _ => hasDerivAt_exp x) hle hle (by rw [abs_of_pos (exp_pos _)])

/-- **Inverse away from zero.** With `m ≤ |g p|` and `η ≤ m/2`, both values stay `≥ m/2`. -/
theorem inv (h : Cmp f g f' g' p η η' B L) {m : ℝ} (hm : 0 < m) (hgm : m ≤ |g p|)
    (hη : η ≤ m / 2) :
    Cmp (fun y => (f y)⁻¹) (fun y => (g y)⁻¹) ((-(f p ^ 2)⁻¹) • f') ((-(g p ^ 2)⁻¹) • g') p
      (4 / m ^ 2 * η) (16 / m ^ 3 * η * (L + η') + 4 / m ^ 2 * η') (1 / m) (4 / m ^ 2 * L) := by
  have h1 := h.2.2.1
  -- every point of the segment has |x| ≥ m/2 and the sign of g p
  have hseg : ∀ x ∈ uIcc (g p) (f p), m / 2 ≤ |x| := by
    intro x hx
    have hx' := abs_sub_left_of_mem_uIcc hx
    have : |x - g p| ≤ η := hx'.trans (by simpa [abs_sub_comm] using h1)
    have := abs_sub_abs_le_abs_sub (g p) x
    rw [abs_sub_comm] at this
    linarith [abs_sub_comm x (g p)]
  have hne : ∀ x ∈ uIcc (g p) (f p), x ≠ 0 := fun x hx h0 => by
    have := hseg x hx; rw [h0, abs_zero] at this; linarith
  refine h.comp (φ := fun x => x⁻¹) (φ' := fun x => -(x ^ 2)⁻¹) (φ'' := fun x => 2 * (x ^ 3)⁻¹)
    (fun x hx => hasDerivAt_inv (hne x hx)) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) ?_
  · have hx0 := hne x hx
    have := ((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx0)).neg
    convert this using 1
    field_simp
    ring
  · have hs := hseg x hx
    rw [abs_neg, abs_inv, abs_pow]
    calc (|x| ^ 2)⁻¹ ≤ ((m / 2) ^ 2)⁻¹ := by gcongr
      _ = 4 / m ^ 2 := by field_simp; norm_num
  · have hs := hseg x hx
    rw [abs_mul, abs_two, abs_inv, abs_pow]
    calc 2 * (|x| ^ 3)⁻¹ ≤ 2 * ((m / 2) ^ 3)⁻¹ := by gcongr
      _ = 16 / m ^ 3 := by field_simp; norm_num
  · rw [abs_inv, inv_le_comm₀ (lt_of_lt_of_le hm hgm) (by positivity), one_div, inv_inv]
    exact hgm

end Cmp

end MathlibExt.Analysis.Scattering.LaunchCmpCalc3D
