/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchCmpCalc3D

/-!
# Relative comparisons against an envelope (rung K2B-4c, step 3, part f)

`BoxKernelFactorCompare3D.factor_bounds` takes, per amplitude factor `i`, RELATIVE bounds against
an envelope `G i`: `|f|, |g| ≤ G`, `|f − g| ≤ η G`, `‖f′‖, ‖g′‖ ≤ L G`, `‖f′ − g′‖ ≤ η′ G`.
`Rel f g f' g' p G η η' L` is exactly that list (plus differentiability), so a factor proved
`Rel` feeds `factor_bounds` field by field (`Rel.hf` … `Rel.hfg'`).

This is the `CmpLin` refactor suggested in HANDOFF_K2B4C_STEP3E, in the form the consumer needs:
the constants compose ADDITIVELY under products, instead of nesting.

* `Rel.of_cmp`: an absolute `Cmp` pair with `B, η, η′, L` is `Rel` against `G = B + η + 1`
  with the same `η, η′` and `L + η′` (relative = absolute once `G ≥ 1`).
* `Rel.mul`: `G₁G₂`, `η₁ + η₂`, `η₁L₂ + η₂′ + η₂L₁ + η₁′`, `L₁ + L₂`.
* `Rel.add` (same `η, η′, L`): `G₁ + G₂`. `Rel.mono`: enlarge every constant.
* `Rel.exp` (the Gaussian and the conjugation): from an absolute `Cmp` pair of the exponent,
  against `G = e^{max(g p, f p)}`: `η`, `η(L + η′) + η′`, `L + η′`. The envelope is the larger
  of the two exponentials, so the decay the factor carries is kept (REVIEW_1780 N1).
* `Rel.const_mul`.
-/

@[expose] public section

noncomputable section

open Real Set

open MathlibExt.Analysis.Scattering.LaunchCmpCalc3D (Cmp)

namespace MathlibExt.Analysis.Scattering.LaunchRelCalc3D

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Relative comparison of true `f` and frozen `g` against the envelope `G`. -/
def Rel (f g : X → ℝ) (f' g' : X →L[ℝ] ℝ) (p : X) (G η η' L : ℝ) : Prop :=
  HasFDerivAt f f' p ∧ HasFDerivAt g g' p ∧ |f p| ≤ G ∧ |g p| ≤ G ∧
    |f p - g p| ≤ η * G ∧ ‖f'‖ ≤ L * G ∧ ‖g'‖ ≤ L * G ∧ ‖f' - g'‖ ≤ η' * G

namespace Rel

variable {f g f₂ g₂ : X → ℝ} {f' g' f₂' g₂' : X →L[ℝ] ℝ} {p : X}
  {G η η' L G₂ η₂ η₂' L₂ : ℝ}

theorem hfd (h : Rel f g f' g' p G η η' L) : HasFDerivAt f f' p := h.1
theorem hgd (h : Rel f g f' g' p G η η' L) : HasFDerivAt g g' p := h.2.1
theorem hf (h : Rel f g f' g' p G η η' L) : |f p| ≤ G := h.2.2.1
theorem hg (h : Rel f g f' g' p G η η' L) : |g p| ≤ G := h.2.2.2.1
theorem hfg (h : Rel f g f' g' p G η η' L) : |f p - g p| ≤ η * G := h.2.2.2.2.1
theorem hf' (h : Rel f g f' g' p G η η' L) : ‖f'‖ ≤ L * G := h.2.2.2.2.2.1
theorem hg' (h : Rel f g f' g' p G η η' L) : ‖g'‖ ≤ L * G := h.2.2.2.2.2.2.1
theorem hfg' (h : Rel f g f' g' p G η η' L) : ‖f' - g'‖ ≤ η' * G := h.2.2.2.2.2.2.2

theorem G_nonneg (h : Rel f g f' g' p G η η' L) : 0 ≤ G := (abs_nonneg _).trans h.hf

/-- Enlarge the constants (the error constants must be nonnegative to survive a larger `G`). -/
theorem mono (h : Rel f g f' g' p G η η' L) {G₁ η₁ η₁' L₁ : ℝ} (hG : G ≤ G₁) (hη : η ≤ η₁)
    (hη' : η' ≤ η₁') (hL : L ≤ L₁) (hη0 : 0 ≤ η₁) (hη0' : 0 ≤ η₁') (hL0 : 0 ≤ L₁) :
    Rel f g f' g' p G₁ η₁ η₁' L₁ := by
  have hG0 := h.G_nonneg
  refine ⟨h.hfd, h.hgd, h.hf.trans hG, h.hg.trans hG, ?_, ?_, ?_, ?_⟩
  · exact h.hfg.trans (mul_le_mul hη hG hG0 hη0)
  · exact h.hf'.trans (mul_le_mul hL hG hG0 hL0)
  · exact h.hg'.trans (mul_le_mul hL hG hG0 hL0)
  · exact h.hfg'.trans (mul_le_mul hη' hG hG0 hη0')

/-- **From an absolute comparison**, against `G = B + η + 1`. -/
theorem of_cmp {B : ℝ} (h : Cmp f g f' g' p η η' B L) :
    Rel f g f' g' p (B + η + 1) η η' (L + η') := by
  have e0 := h.eta_nonneg; have e0' := h.eta'_nonneg; have b0 := h.B_nonneg
  have l0 := h.L_nonneg
  have hfa := h.abs_f_le; have hfn := h.norm_f'_le
  obtain ⟨hf, hg, h1, h2, h3, h4⟩ := h
  have hG1 : 1 ≤ B + η + 1 := by linarith
  refine ⟨hf, hg, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · exact h1.trans (le_mul_of_one_le_right e0 hG1)
  · exact hfn.trans (le_mul_of_one_le_right (by linarith) hG1)
  · exact h4.trans ((le_add_of_nonneg_right e0').trans (le_mul_of_one_le_right (by linarith) hG1))
  · exact h2.trans (le_mul_of_one_le_right e0' hG1)

/-- **Product.** The relative constants add. -/
theorem mul (h : Rel f g f' g' p G η η' L) (h₂ : Rel f₂ g₂ f₂' g₂' p G₂ η₂ η₂' L₂) :
    Rel (fun y => f y * f₂ y) (fun y => g y * g₂ y) (f p • f₂' + f₂ p • f')
      (g p • g₂' + g₂ p • g') p (G * G₂) (η + η₂) (η * L₂ + η₂' + η₂ * L + η') (L + L₂) := by
  have G0 := h.G_nonneg; have G20 := h₂.G_nonneg
  obtain ⟨hf, hg, a1, a2, a3, a4, a5, a6⟩ := h
  obtain ⟨hf₂, hg₂, b1, b2, b3, b4, b5, b6⟩ := h₂
  have n3 : 0 ≤ η * G := (abs_nonneg _).trans a3
  have n4 : 0 ≤ L * G := (norm_nonneg _).trans a4
  have n5 : 0 ≤ L₂ * G₂ := (norm_nonneg _).trans b4
  have n6 : 0 ≤ η₂ * G₂ := (abs_nonneg _).trans b3
  refine ⟨hf.fun_mul hf₂, hg.fun_mul hg₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_mul]; exact mul_le_mul a1 b1 (abs_nonneg _) G0
  · rw [abs_mul]; exact mul_le_mul a2 b2 (abs_nonneg _) G0
  · have key : f p * f₂ p - g p * g₂ p = (f p - g p) * f₂ p + g p * (f₂ p - g₂ p) := by ring
    rw [key]
    calc _ ≤ |f p - g p| * |f₂ p| + |g p| * |f₂ p - g₂ p| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      _ ≤ (η * G) * G₂ + G * (η₂ * G₂) := by gcongr
      _ = (η + η₂) * (G * G₂) := by ring
  · calc _ ≤ ‖f p • f₂'‖ + ‖f₂ p • f'‖ := norm_add_le _ _
      _ = |f p| * ‖f₂'‖ + |f₂ p| * ‖f'‖ := by simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ G * (L₂ * G₂) + G₂ * (L * G) := by gcongr
      _ = (L + L₂) * (G * G₂) := by ring
  · calc _ ≤ ‖g p • g₂'‖ + ‖g₂ p • g'‖ := norm_add_le _ _
      _ = |g p| * ‖g₂'‖ + |g₂ p| * ‖g'‖ := by simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ G * (L₂ * G₂) + G₂ * (L * G) := by gcongr
      _ = (L + L₂) * (G * G₂) := by ring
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
      _ ≤ (η * G) * (L₂ * G₂) + G * (η₂' * G₂) + (η₂ * G₂) * (L * G) + G₂ * (η' * G) := by
          gcongr
      _ = (η * L₂ + η₂' + η₂ * L + η') * (G * G₂) := by ring

/-- **Sum** with common relative constants (use `mono` first). -/
theorem add (h : Rel f g f' g' p G η η' L) (h₂ : Rel f₂ g₂ f₂' g₂' p G₂ η η' L) :
    Rel (fun y => f y + f₂ y) (fun y => g y + g₂ y) (f' + f₂') (g' + g₂') p (G + G₂) η η' L := by
  obtain ⟨hf, hg, a1, a2, a3, a4, a5, a6⟩ := h
  obtain ⟨hf₂, hg₂, b1, b2, b3, b4, b5, b6⟩ := h₂
  refine ⟨hf.add hf₂, hg.add hg₂, (abs_add_le _ _).trans (add_le_add a1 b1),
    (abs_add_le _ _).trans (add_le_add a2 b2), ?_, ?_, ?_, ?_⟩
  · calc _ = |(f p - g p) + (f₂ p - g₂ p)| := by ring_nf
      _ ≤ η * G + η * G₂ := (abs_add_le _ _).trans (add_le_add a3 b3)
      _ = η * (G + G₂) := by ring
  · calc _ ≤ L * G + L * G₂ := (norm_add_le _ _).trans (add_le_add a4 b4)
      _ = L * (G + G₂) := by ring
  · calc _ ≤ L * G + L * G₂ := (norm_add_le _ _).trans (add_le_add a5 b5)
      _ = L * (G + G₂) := by ring
  · calc _ = ‖(f' - g') + (f₂' - g₂')‖ := by congr 1; abel
      _ ≤ η' * G + η' * G₂ := (norm_add_le _ _).trans (add_le_add a6 b6)
      _ = η' * (G + G₂) := by ring

/-- Multiplication by a constant. -/
theorem const_mul (h : Rel f g f' g' p G η η' L) (c : ℝ) :
    Rel (fun y => c * f y) (fun y => c * g y) (c • f') (c • g') p (|c| * G) η η' L := by
  obtain ⟨hf, hg, a1, a2, a3, a4, a5, a6⟩ := h
  have hc := abs_nonneg c
  refine ⟨hf.const_mul c, hg.const_mul c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_mul]; gcongr
  · rw [abs_mul]; gcongr
  · rw [← mul_sub, abs_mul]
    calc |c| * |f p - g p| ≤ |c| * (η * G) := by gcongr
      _ = η * (|c| * G) := by ring
  · rw [norm_smul, Real.norm_eq_abs]
    calc |c| * ‖f'‖ ≤ |c| * (L * G) := by gcongr
      _ = L * (|c| * G) := by ring
  · rw [norm_smul, Real.norm_eq_abs]
    calc |c| * ‖g'‖ ≤ |c| * (L * G) := by gcongr
      _ = L * (|c| * G) := by ring
  · rw [show c • f' - c • g' = c • (f' - g') by module, norm_smul, Real.norm_eq_abs]
    calc |c| * ‖f' - g'‖ ≤ |c| * (η' * G) := by gcongr
      _ = η' * (|c| * G) := by ring

/-- `|e^u − e^v| ≤ e^{max u v} |u − v|` (mean value). -/
theorem abs_exp_sub_exp_le (u v : ℝ) : |rexp u - rexp v| ≤ rexp (max v u) * |u - v| := by
  have hle : ∀ x ∈ uIcc v u, ‖rexp x‖ ≤ rexp (max v u) := fun x hx => by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    refine exp_le_exp.2 ?_
    rw [mem_uIcc] at hx
    rcases hx with ⟨_, h⟩ | ⟨_, h⟩
    · exact h.trans (le_max_right _ _)
    · exact h.trans (le_max_left _ _)
  have := (convex_uIcc v u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) hle left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs] using this

/-- **Exponential of an absolute comparison**, against the larger exponential. -/
theorem exp {B : ℝ} (h : Cmp f g f' g' p η η' B L) :
    Rel (fun y => rexp (f y)) (fun y => rexp (g y)) (rexp (f p) • f') (rexp (g p) • g') p
      (rexp (max (g p) (f p))) η (η * (L + η') + η') (L + η') := by
  have e0 := h.eta_nonneg; have e0' := h.eta'_nonneg; have l0 := h.L_nonneg
  have hfn := h.norm_f'_le
  obtain ⟨hf, hg, h1, h2, h3, h4⟩ := h
  set G := rexp (max (g p) (f p))
  have hfG : rexp (f p) ≤ G := exp_le_exp.2 (le_max_right _ _)
  have hgG : rexp (g p) ≤ G := exp_le_exp.2 (le_max_left _ _)
  have G0 : 0 ≤ G := (exp_pos _).le
  have hd : |rexp (f p) - rexp (g p)| ≤ G * η :=
    (abs_exp_sub_exp_le _ _).trans (mul_le_mul_of_nonneg_left h1 G0)
  refine ⟨(hasDerivAt_exp _).comp_hasFDerivAt p hf, (hasDerivAt_exp _).comp_hasFDerivAt p hg,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_of_pos (exp_pos _)]; exact hfG
  · rw [abs_of_pos (exp_pos _)]; exact hgG
  · linarith
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    calc rexp (f p) * ‖f'‖ ≤ G * (L + η') := mul_le_mul hfG hfn (norm_nonneg _) G0
      _ = (L + η') * G := by ring
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    calc rexp (g p) * ‖g'‖ ≤ G * (L + η') :=
          mul_le_mul hgG (h4.trans (by linarith)) (norm_nonneg _) G0
      _ = (L + η') * G := by ring
  · have key : rexp (f p) • f' - rexp (g p) • g' =
        (rexp (f p) - rexp (g p)) • f' + rexp (g p) • (f' - g') := by module
    rw [key]
    calc _ ≤ |rexp (f p) - rexp (g p)| * ‖f'‖ + |rexp (g p)| * ‖f' - g'‖ := by
          refine (norm_add_le _ _).trans ?_
          simp only [norm_smul, Real.norm_eq_abs, le_refl]
      _ ≤ (G * η) * (L + η') + G * η' := by
          rw [abs_of_pos (exp_pos (g p))]
          exact add_le_add (mul_le_mul hd hfn (norm_nonneg _) (by positivity))
            (mul_le_mul hgG h2 (norm_nonneg _) G0)
      _ = (η * (L + η') + η') * G := by ring

end Rel

end MathlibExt.Analysis.Scattering.LaunchRelCalc3D
