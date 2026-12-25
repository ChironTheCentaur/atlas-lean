/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLemma33Strichartz3D

/-!
# Unbounded magnetic stability (Theorem A), rung MS2: the shell-gain interface

Rung MS2 of stability for the 3D magnetic Calderón problem in Haberman's unbounded class (real
`A`), Lemma U1(i) of `haberman-mag-stab-3d/PAPER_STEP.md` §3 Step 3: the bound
`τ ‖A_λ‖_{τ,U} ≤ C (1 + λ^{1 - 2a}) ‖A_λ‖₃` on **every** frame `U`, from a band Strichartz gain
`a > 1/4`.

This first piece fixes the interface the gain enters through:

* `HabShellGain a C`: Haberman's (12) with gain `(l/τ)^a`, i.e. for every `τ`, every frame and
  every `G` on the dyadic modulation shell `l/2 < m ≤ l` (`8 l ≤ τ`),
  `‖𝓕⁻ G‖₆⁶ ≤ C (l/τ)^{6a} ‖𝓕⁻ G‖⁶_{X^{1/2}_ζ}`. It has exactly the shape of AH81's
  `habLemma33_12`. MS1c (sharper slicing, `HabermanLemma33Sharp3D`) is to prove it for every
  `a < 1/3`.
* `habShellGain_five_twentyfourths`: the AH81 instance `a = 5/24`, `C = 16` (sanity twin: the
  interface is satisfiable, and by the existing theorem).
* `HabShellGain.mono`: smaller gains and larger constants follow.

Wording: the target theorem would be possibly new; this file proves no part of it beyond the
interface facts above.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D

open MeasureTheory Set FourierTransform
open scoped ENNReal

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- **The band Strichartz gain `a`** (Haberman 2018 (12), in the form of AH81's
`habLemma33_12`): on every dyadic modulation shell, `‖g‖₆⁶ ≤ C (l/τ)^{6a} ‖g‖⁶_{X^{1/2}_ζ}`, for
every `τ > 0`, every frame and every shell `l` with `8 l ≤ τ`. -/
def HabShellGain (a C : ℝ) : Prop :=
  ∀ (τ l : ℝ) (F : HabFrame) (G : R3 → ℂ), 0 < τ → 0 < l → 8 * l ≤ τ → Measurable G →
    Integrable G → MemLp G 2 →
    (∀ ξ, G ξ ≠ 0 → l / 2 < habMod τ F (freq ξ) ∧ habMod τ F (freq ξ) ≤ l) →
    eLpNorm (𝓕⁻ G) 6 volume ^ 6 ≤
      ENNReal.ofReal (C * (l / τ) ^ (6 * a)) * habXHat τ F (1 / 2) G ^ 3

/-- **AH81's instance**: `a = 5/24`, `C = 16` (`habLemma33_12`). -/
theorem habShellGain_five_twentyfourths : HabShellGain (5 / 24) 16 := by
  intro τ l F G hτ hl h8 hGm hG1 hG2 hGE
  have e : (6 : ℝ) * (5 / 24) = 5 / 4 := by norm_num
  rw [e]
  exact habLemma33_12 hτ hl h8 F hGm hG1 hG2 hGE

/-- A gain `a` gives every smaller gain `b ≤ a` (since `l/τ ≤ 1/8 < 1`) and every larger
constant. -/
theorem HabShellGain.mono {a b C D : ℝ} (h : HabShellGain a C) (hba : b ≤ a)
    (hCD : C ≤ D) (hC : 0 ≤ C) : HabShellGain b D := by
  intro τ l F G hτ hl h8 hGm hG1 hG2 hGE
  refine (h τ l F G hτ hl h8 hGm hG1 hG2 hGE).trans ?_
  have hx0 : 0 < l / τ := div_pos hl hτ
  have hx1 : l / τ ≤ 1 := by rw [div_le_one hτ]; linarith
  have key : C * (l / τ) ^ (6 * a) ≤ D * (l / τ) ^ (6 * b) := by
    have h1 : (l / τ) ^ (6 * a) ≤ (l / τ) ^ (6 * b) :=
      Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)
    have h2 : 0 ≤ (l / τ) ^ (6 * b) := Real.rpow_nonneg hx0.le _
    calc C * (l / τ) ^ (6 * a) ≤ C * (l / τ) ^ (6 * b) := mul_le_mul_of_nonneg_left h1 hC
      _ ≤ D * (l / τ) ^ (6 * b) := mul_le_mul_of_nonneg_right hCD h2
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal key) _

end MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
