/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticSrc3D

/-!
# Twisted CGO pairs (Theorem A, MS6a)

Haberman's tilde vectors `ζ̃ = ζ + i v` (`v` real, `|v| ≲ r`, H:l.1119-1122) change only the
imaginary part of `ζ`, so `e^{x·ζ̃} f = e^{x·ζ} (e^{i v·x} f)`. We therefore never leave the frame
`F = habFrameOf U`: the tilde CGO is the MS5 CGO at `F` with the twisted amplitude
`twist v a = e^{i v·x} a`. The bilinear named bound is then needed at `F` only (no Lemma 6.3
transfer); all `r`-dependence sits in the source bound for `twist v a` (`PAPER_STEP.md` (1a)).

Main results:
* `exists_magCGO_sol_src_unif`: MS5c with the constant independent of the amplitude (it depends
  only on `R₀`), and the realisation `Φ` chosen before the amplitude.
* `twistChar`, `twist`: `e^{i⟨x,v⟩}` and the twisted amplitude, a Schwartz map with the same
  support; `twistChar_mul`, `twistChar_fourier` (`v = −2π ξ` is Mathlib's Fourier kernel).
* `cgoU_mul_neg`: `e^{x·ζ} f₁ · e^{−x·ζ} f₂ = f₁ f₂`.
* `exists_magCGO_pair`: the CGO pair for Step 0 (`P₁` at `F`, `P₂.negA` at `F.neg`) with
  twisted amplitudes, sizes `‖ψⱼ‖ ≤ 2 C Sⱼ`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticTwist3D

open MeasureTheory Metric
open scoped SchwartzMap ENNReal ComplexConjugate InnerProductSpace
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticConjForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSolB3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrc3D

variable {P P₁ P₂ : MagPot} {R₀ : ℝ}

/-! ## Section 1: MS5c with an amplitude-free constant -/

/-- **MS5c, uniform in the amplitude.** One `C` (depending on the coefficients' support only)
and, at each frame with the bilinear bound, one realisation `Φ`, serve every amplitude `a`
vanishing off `closedBall 0 R₀`. -/
theorem exists_magCGO_sol_src_unif (hP : MagCoeff P R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (ε : ℝ), 0 ≤ ε → C * ε ≤ 1 / 2 →
      HabMagBilinSmall τ F P (ENNReal.ofReal (ε ^ 2)) →
      ∃ (Φ : HabXDotSp τ F → R3 → ℂ) (DΦ : R3 → HabXDotSp τ F → R3 → ℂ),
        HabRealise6 τ F Φ DΦ ∧
        ∀ a : 𝓢(R3, ℂ), (∀ x, R₀ < ‖x‖ → a x = 0) → ∀ S : ℝ, 0 ≤ S →
          HabMagSrcSmall τ F hP.magIntCoeff a (ENNReal.ofReal (S ^ 2)) →
          ∃ ψ : HabXDotSp τ F, ‖ψ‖ ≤ 2 * (C * S) ∧
            IsMagSolB P (cgoU τ F (cgoF Φ a ψ)) (cgoG τ F (cgoF Φ a ψ) (cgoDF DΦ a ψ)) := by
  obtain ⟨C1, hC1, hsol⟩ := exists_magCGO_sol hP
  obtain ⟨φ, hφ⟩ := exists_schwartz_one_on_ball R₀
  obtain ⟨C2, hC2, hC⟩ := exists_habDual_dot_of_local φ
  refine ⟨max C1 C2, le_max_of_le_left hC1, fun τ hτ F ε hε hCε hB => ?_⟩
  obtain ⟨Φ, DΦ, hR6, hall⟩ := hsol τ hτ F ε hε
    ((mul_le_mul_of_nonneg_right (le_max_left C1 C2) hε).trans hCε) hB
  refine ⟨Φ, DΦ, hR6, fun a ha S hS hs => ?_⟩
  obtain ⟨ℓ, hℓn, hℓ⟩ := hC τ hτ F (magSrc τ F hP.magIntCoeff a)
    (magSrc_local τ F hP ha hφ) S hS hs
  obtain ⟨ψ, hψn, hψ⟩ := hall a ℓ fun χ hχ => by rw [hℓ, conj_magSrc_conjTest τ F _ a hχ]
  refine ⟨ψ, hψn.trans ?_, hψ⟩
  gcongr
  exact hℓn.trans (mul_le_mul_of_nonneg_right (le_max_right C1 C2) hS)

/-! ## Section 2: the twist `e^{i⟨x,v⟩}` -/

/-- The character `x ↦ e^{i⟨x,v⟩}`. -/
def twistChar (v : R3) (x : R3) : ℂ := Complex.exp ((inner ℝ x v : ℝ) * Complex.I)

theorem hasTemperateGrowth_twistChar (v : R3) : (twistChar v).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_exp_mul_I.comp (Function.hasTemperateGrowth_inner_left v)

theorem norm_twistChar (v x : R3) : ‖twistChar v x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem twistChar_mul (v w x : R3) : twistChar v x * twistChar w x = twistChar (v + w) x := by
  simp only [twistChar, ← Complex.exp_add, inner_add_right, Complex.ofReal_add, add_mul]

theorem twistChar_zero (x : R3) : twistChar 0 x = 1 := by simp [twistChar]

/-- `v = −2π ξ` gives Mathlib's Fourier kernel `e^{−2πi⟨x,ξ⟩}` (`Real.fourierIntegral_eq'`). -/
theorem twistChar_fourier (ξ x : R3) :
    twistChar (-(2 * Real.pi) • ξ) x = Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) * Complex.I) := by
  simp only [twistChar, inner_smul_right, neg_mul]

/-- The twisted amplitude `e^{i⟨x,v⟩} a`. -/
def twist (v : R3) (a : 𝓢(R3, ℂ)) : 𝓢(R3, ℂ) := SchwartzMap.smulLeftCLM ℂ (twistChar v) a

theorem twist_apply (v : R3) (a : 𝓢(R3, ℂ)) (x : R3) : twist v a x = twistChar v x * a x := by
  simp [twist, hasTemperateGrowth_twistChar]

theorem twist_eq_zero {v : R3} {a : 𝓢(R3, ℂ)} {x : R3} (h : a x = 0) : twist v a x = 0 := by
  rw [twist_apply, h, mul_zero]

theorem twist_mul_twist (v w : R3) (a b : 𝓢(R3, ℂ)) (x : R3) :
    twist v a x * twist w b x = twistChar (v + w) x * (a x * b x) := by
  rw [twist_apply, twist_apply, ← twistChar_mul]; ring

/-! ## Section 3: products of CGO pairs and the pair theorem -/

/-- `e^{x·ζ} f₁ · e^{−x·ζ} f₂ = f₁ f₂`. -/
theorem cgoU_mul_neg (τ : ℝ) (F : HabFrame) (f₁ f₂ : R3 → ℂ) (x : R3) :
    cgoU τ F f₁ x * cgoU τ F.neg f₂ x = f₁ x * f₂ x := by
  simp only [cgoU]
  linear_combination (f₁ x * f₂ x) * habCGOExp_mul_neg τ F x

theorem magCoeff_negA (h : MagCoeff P R₀) : MagCoeff P.negA R₀ where
  A3 j := by
    have := (h.A3 j).neg
    simpa [MagPot.negA, Pi.neg_def] using this
  g3 := h.g3
  g0 := h.g0
  A0 j x hx := by simp [MagPot.negA, h.A0 j x hx]
  g00 := h.g00
  gj0 := h.gj0

/-- **MS6a: the twisted CGO pair.** For `P₁`, `P₂` with Theorem A coefficients there is `C` such
that at a frame `F` where `P₁` has the bilinear bound at `F` and `P₂.negA` at `F.neg`, for all
amplitudes `a₁, a₂` vanishing off `closedBall 0 R₀` and twists `v₁, v₂` with the named source bounds
for `twist vⱼ aⱼ`, there are `ψⱼ`, `‖ψⱼ‖ ≤ 2CSⱼ`, with `u₁ = e^{x·ζ}(e^{iv₁·x}a₁ + Φ₁ψ₁)` solving
`L_{P₁}` and `u₂ = e^{−x·ζ}(e^{iv₂·x}a₂ + Φ₂ψ₂)` solving `L_{P₂.negA}`, and
`u₁u₂ = (e^{iv₁·x}a₁ + Φ₁ψ₁)(e^{iv₂·x}a₂ + Φ₂ψ₂)`. -/
theorem exists_magCGO_pair (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (ε : ℝ), 0 ≤ ε → C * ε ≤ 1 / 2 →
      HabMagBilinSmall τ F P₁ (ENNReal.ofReal (ε ^ 2)) →
      HabMagBilinSmall τ F.neg P₂.negA (ENNReal.ofReal (ε ^ 2)) →
      ∃ (Φ₁ : HabXDotSp τ F → R3 → ℂ) (DΦ₁ : R3 → HabXDotSp τ F → R3 → ℂ)
        (Φ₂ : HabXDotSp τ F.neg → R3 → ℂ) (DΦ₂ : R3 → HabXDotSp τ F.neg → R3 → ℂ),
        HabRealise6 τ F Φ₁ DΦ₁ ∧ HabRealise6 τ F.neg Φ₂ DΦ₂ ∧
        ∀ (a₁ a₂ : 𝓢(R3, ℂ)), (∀ x, R₀ < ‖x‖ → a₁ x = 0) → (∀ x, R₀ < ‖x‖ → a₂ x = 0) →
        ∀ (v₁ v₂ : R3) (S₁ S₂ : ℝ), 0 ≤ S₁ → 0 ≤ S₂ →
          HabMagSrcSmall τ F hP₁.magIntCoeff (twist v₁ a₁) (ENNReal.ofReal (S₁ ^ 2)) →
          HabMagSrcSmall τ F.neg (magCoeff_negA hP₂).magIntCoeff (twist v₂ a₂)
            (ENNReal.ofReal (S₂ ^ 2)) →
          ∃ (ψ₁ : HabXDotSp τ F) (ψ₂ : HabXDotSp τ F.neg),
            ‖ψ₁‖ ≤ 2 * (C * S₁) ∧ ‖ψ₂‖ ≤ 2 * (C * S₂) ∧
            IsMagSolB P₁ (cgoU τ F (cgoF Φ₁ (twist v₁ a₁) ψ₁))
              (cgoG τ F (cgoF Φ₁ (twist v₁ a₁) ψ₁) (cgoDF DΦ₁ (twist v₁ a₁) ψ₁)) ∧
            IsMagSolB P₂.negA (cgoU τ F.neg (cgoF Φ₂ (twist v₂ a₂) ψ₂))
              (cgoG τ F.neg (cgoF Φ₂ (twist v₂ a₂) ψ₂) (cgoDF DΦ₂ (twist v₂ a₂) ψ₂)) ∧
            ∀ x, cgoU τ F (cgoF Φ₁ (twist v₁ a₁) ψ₁) x *
                cgoU τ F.neg (cgoF Φ₂ (twist v₂ a₂) ψ₂) x =
              (twist v₁ a₁ x + Φ₁ ψ₁ x) * (twist v₂ a₂ x + Φ₂ ψ₂ x) := by
  obtain ⟨C1, hC1, h1⟩ := exists_magCGO_sol_src_unif hP₁
  obtain ⟨C2, hC2, h2⟩ := exists_magCGO_sol_src_unif (magCoeff_negA hP₂)
  refine ⟨max C1 C2, le_max_of_le_left hC1, fun τ hτ F ε hε hCε hB₁ hB₂ => ?_⟩
  have hc1 : C1 * ε ≤ 1 / 2 := (mul_le_mul_of_nonneg_right (le_max_left C1 C2) hε).trans hCε
  have hc2 : C2 * ε ≤ 1 / 2 := (mul_le_mul_of_nonneg_right (le_max_right C1 C2) hε).trans hCε
  obtain ⟨Φ₁, DΦ₁, hR₁, hall₁⟩ := h1 τ hτ F ε hε hc1 hB₁
  obtain ⟨Φ₂, DΦ₂, hR₂, hall₂⟩ := h2 τ hτ F.neg ε hε hc2 hB₂
  refine ⟨Φ₁, DΦ₁, Φ₂, DΦ₂, hR₁, hR₂, fun a₁ a₂ ha₁ ha₂ v₁ v₂ S₁ S₂ hS₁ hS₂ hs₁ hs₂ => ?_⟩
  obtain ⟨ψ₁, hψ₁, hu₁⟩ := hall₁ (twist v₁ a₁) (fun x hx => twist_eq_zero (ha₁ x hx)) S₁ hS₁ hs₁
  obtain ⟨ψ₂, hψ₂, hu₂⟩ := hall₂ (twist v₂ a₂) (fun x hx => twist_eq_zero (ha₂ x hx)) S₂ hS₂ hs₂
  refine ⟨ψ₁, ψ₂, hψ₁.trans ?_, hψ₂.trans ?_, hu₁, hu₂, fun x => cgoU_mul_neg τ F _ _ x⟩
  · gcongr; exact le_max_left C1 C2
  · gcongr; exact le_max_right C1 C2

end MathlibExt.Analysis.Scattering.UnboundedMagneticTwist3D
