/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D

/-!
# Frame variation of the frozen normal symbol is a parameter variation (tensor rigidity, E_frame)

On a scattering box the frame at a point `Z` is `D(Z) = diag(a², a, a)` times the frame at the box
base, with `a = x / x_j`. The frame part of the freezing error (`E_frame`, route (ii-a) of
`herglotz-d1/T3_SCAT_DISPATCH.md`, 13:10Z) compares `|det D|⁻¹ K_p(D⁻¹ ·)`, whose symbol is
`a_p(Dᵀ ζ)`, with `K_{p_j}`. This file shows that the frame change is exactly a change of the
weight parameter `F ↦ F / a²` of `#1689`'s symbol, up to a fixed diagonal factor:

  `a_{F}^{w}(a² ξ, a e₁, a e₂) = a⁻² Λ_a a_{F/a²}^{w}(ξ, e₁, e₂) Λ_a`,
  `Λ_a = diag(a⁻², 1, 1, a⁻¹, a⁻¹, 1)`,

for any bend weight `w` (in particular `w = scatChiWeight F S χ` with the *original* `F`). So all
`Z`-dependence of the `E_frame` symbol goes through parameters, and no `ζ`-derivative of the symbol
is ever needed.

## Main results

* `zParam_frame`: `zParam F (a² ξ) = a² · zParam (F / a²) ξ`.
* `rayVec_frame`: the curved ray vector rescales by `frameDiag a`.
* `scatNormalMatSym_frame`: the identity above, entrywise.
* `symP`, `ParamSymbolBound`: the symbol as a function of the five parameters
  `q = (F_z, F_w, a₁, a₂, b)` (`F_z` in `z = F_z - iξ` and the Gaussian, `F_w` in the weight), and
  the named hypothesis that its parameter derivatives up to order `3` are `O(⟨ζ⟩⁻¹)` on a set `U`
  of parameters. That hypothesis is discharged in a separate rung (handoff
  `herglotz-d1/t3-scat-eframe/HANDOFF_SYMBOL.md`).
* `scatNormalMatSym_frame_symP`: the frame identity in `symP` form.

No mathematical novelty is claimed; the scaling is the one behind the scattering calculus of
R. Melrose and the local theorem of P. Stefanov, G. Uhlmann, A. Vasy (J. Anal. Math. 136 (2018)).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.FrameVariationSymbol3D

open Real MeasureTheory
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The diagonal tensor-frame factor `Λ_a = diag(a⁻², 1, 1, a⁻¹, a⁻¹, 1)`. -/
def frameDiag (a : ℝ) (i : Fin 6) : ℝ :=
  match i with
  | 0 => a⁻¹ ^ 2
  | 1 => 1
  | 2 => 1
  | 3 => a⁻¹
  | 4 => a⁻¹
  | 5 => 1

theorem zParam_frame {a : ℝ} (ha : a ≠ 0) (F ξ : ℝ) :
    zParam F (a ^ 2 * ξ) = ((a ^ 2 : ℝ) : ℂ) * zParam (F / a ^ 2) ξ := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hre : ((a : ℂ) ^ 2).re = a ^ 2 := by rw [← Complex.ofReal_pow]; rfl
  have him : ((a : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow]; rfl
  apply Complex.ext
  · simp [zParam, hre, him]
    field_simp
  · simp [zParam, hre, him]

theorem norm_zParam_frame {a : ℝ} (ha : a ≠ 0) (F ξ : ℝ) :
    ‖zParam F (a ^ 2 * ξ)‖ = a ^ 2 * ‖zParam (F / a ^ 2) ξ‖ := by
  rw [zParam_frame ha, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg a)]

/-- **The ray vector under the frame change.** -/
theorem rayVec_frame {a : ℝ} (ha : a ≠ 0) (F a₁ a₂ b ξ e₁ e₂ θ : ℝ) (i : Fin 6) :
    rayVec F a₁ a₂ b (a ^ 2 * ξ) (a * e₁) (a * e₂) θ i =
      ((frameDiag a i : ℝ) : ℂ) * rayVec (F / a ^ 2) a₁ a₂ b ξ e₁ e₂ θ i := by
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  simp only [rayVec]
  rw [zParam_frame ha]
  by_cases hz : zParam (F / a ^ 2) ξ = 0
  · fin_cases i <;> simp [frameDiag, hz]
  fin_cases i <;> simp [frameDiag] <;> field_simp

/-- **The frame identity, entrywise.** For any bend weight `w`,
`a_F(a² ξ, a e) = a⁻² Λ_a a_{F/a²}(ξ, e) Λ_a`. -/
theorem scatNormalMatSym_frame {a : ℝ} (ha : 0 < a) (F a₁ a₂ b ξ e₁ e₂ : ℝ) (w : ℝ → ℝ)
    (i j : Fin 6) :
    scatNormalMatSym F a₁ a₂ b (a ^ 2 * ξ) (a * e₁) (a * e₂) w i j =
      ((a⁻¹ ^ 2 * frameDiag a i * frameDiag a j : ℝ) : ℂ) *
        scatNormalMatSym (F / a ^ 2) a₁ a₂ b ξ e₁ e₂ w i j := by
  have ha0 : a ≠ 0 := ha.ne'
  unfold scatNormalMatSym
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [rayVec_frame ha0, rayVec_frame ha0, norm_zParam_frame ha0]
  have hexp : -(F * (a * e₁ * Real.cos θ + a * e₂ * Real.sin θ) ^ 2) /
        (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
          (a ^ 2 * ‖zParam (F / a ^ 2) ξ‖) ^ 2) =
      -(F / a ^ 2 * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
        (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam (F / a ^ 2) ξ‖ ^ 2) := by
    by_cases hk : bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) = 0
    · simp [hk]
    by_cases hn : ‖zParam (F / a ^ 2) ξ‖ = 0
    · simp [hn]
    field_simp
  rw [hexp, map_mul, Complex.conj_ofReal]
  push_cast
  field_simp

/-! ## The symbol as a function of five parameters, and the named bound -/

/-- `#1689`'s normal symbol entry as a function of the parameters
`q = (F_z, F_w, a₁, a₂, b)` and of `ζ = (ξ, e₁, e₂)`: `F_z` enters `z = F_z - iξ`, the Gaussian and
the ray vector, `F_w` only the weight `scatChiWeight F_w S χ`. -/
def symP (S : ℝ) (χ : ℝ → ℝ) (q : Fin 5 → ℝ) (ζ : E3) (i j : Fin 6) : ℂ :=
  scatNormalMatSym (q 0) (q 2) (q 3) (q 4) (ζ 0) (ζ 1) (ζ 2) (scatChiWeight (q 1) S χ) i j

/-- **Named hypothesis (discharged in a separate rung).** On the parameter set `U`, every entry of
the symbol is `C³` in the parameters and its parameter derivatives of order `k ≤ 3` are bounded by
`C / ⟨ζ⟩`, `⟨ζ⟩ = (1 + |ζ|²)^{1/2}`, uniformly in `ζ`. -/
def ParamSymbolBound (S : ℝ) (χ : ℝ → ℝ) (U : Set (Fin 5 → ℝ)) (C : ℝ) : Prop :=
  IsOpen U ∧ ∀ (ζ : E3) (i j : Fin 6),
    ContDiffOn ℝ 3 (fun q => symP S χ q ζ i j) U ∧
      ∀ q ∈ U, ∀ k : ℕ, k ≤ 3 →
        ‖iteratedFDeriv ℝ k (fun q => symP S χ q ζ i j) q‖ ≤ C / √(1 + ‖ζ‖ ^ 2)

/-- The parameter vector after a frame change:
`(F_z, F_w, a₁, a₂, b) ↦ (F_z / a², F_w, a₁, a₂, b)`. -/
def frameParam (a : ℝ) (q : Fin 5 → ℝ) : Fin 5 → ℝ :=
  fun k => if k = 0 then q 0 / a ^ 2 else q k

/-- The frame-scaled frequency `Dᵀ ζ = (a² ξ, a e₁, a e₂)`. -/
def frameFreq (a : ℝ) (ζ : E3) : E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![a ^ 2 * ζ 0, a * ζ 1, a * ζ 2]

theorem frameFreq_apply (a : ℝ) (ζ : E3) :
    frameFreq a ζ 0 = a ^ 2 * ζ 0 ∧ frameFreq a ζ 1 = a * ζ 1 ∧ frameFreq a ζ 2 = a * ζ 2 := by
  refine ⟨rfl, rfl, rfl⟩

/-- **The frame identity in `symP` form**: the `E_frame` symbol at a point with frame ratio `a`
and parameters `q` is `a⁻² Λ_a (symP (frameParam a q)) Λ_a`. -/
theorem symP_frame {a : ℝ} (ha : 0 < a) (S : ℝ) (χ : ℝ → ℝ) (q : Fin 5 → ℝ) (ζ : E3)
    (i j : Fin 6) :
    symP S χ q (frameFreq a ζ) i j =
      ((a⁻¹ ^ 2 * frameDiag a i * frameDiag a j : ℝ) : ℂ) * symP S χ (frameParam a q) ζ i j := by
  obtain ⟨h0, h1, h2⟩ := frameFreq_apply a ζ
  simp only [symP, frameParam]
  rw [h0, h1, h2]
  simp only [Fin.isValue, show ((1 : Fin 5) = 0) = False from by decide,
    show ((2 : Fin 5) = 0) = False from by decide, show ((3 : Fin 5) = 0) = False from by decide,
    show ((4 : Fin 5) = 0) = False from by decide, ite_false, ite_true]
  exact scatNormalMatSym_frame ha _ _ _ _ _ _ _ _ i j

/-- Control: the weight must keep the ORIGINAL `F`. Under the frame change the `z`-parameter moves
(`frameParam` changes coordinate `0`) but the weight parameter (coordinate `1`) does not. -/
theorem frameParam_weight (a : ℝ) (q : Fin 5 → ℝ) : frameParam a q 1 = q 1 := by
  simp [frameParam]

end MathlibExt.Analysis.Scattering.FrameVariationSymbol3D
