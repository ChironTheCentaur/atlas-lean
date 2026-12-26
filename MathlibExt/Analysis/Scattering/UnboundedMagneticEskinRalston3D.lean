/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D

/-!
# Eskin–Ralston's lemma in Haberman's form (Theorem A, MS6-K)

B. Haberman, arXiv:1512.01580, Lemma `undophase` (Eskin–Ralston 1995): for `e₁, e₂, k`
orthonormal-orthogonal, `A` smooth with compact support and `φ = ∂̄_e^{-1}(e·A)`,
`(e₁ + i e₂)·∫ A e^{-iφ} e^{ix·k} = (e₁ + i e₂)·∫ A e^{ix·k}`.

The analytic content is KU's smooth Prop. 3.3 (`integral_mul_exp_cauchyPhase`, Krupchyk–Uhlmann
rung M4c), which proves `∫ g e^{Ψ} e^{ix·ξ} = ∫ g e^{ix·ξ}` for `Ψ = cauchyPhase ζ₀ (−i g)`. This
file only rewrites it: `cauchyPhase ζ₀ (−i g) = −i · cauchyPhase ζ₀ g` (`cauchyPhase_const_mul`),
the frame `ζ₀ = U(e₁ + i e₂)` of MS7 (`rotFrameZ`), and `ξ = c · U e₃`. Published mathematics; this
is a formalization, not new mathematics.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D

open MeasureTheory
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D

theorem cauchyPhase_const_mul (ζ0 : Fin 3 → ℂ) (c : ℂ) (g : R3 → ℂ) (x : R3) :
    cauchyPhase ζ0 (fun y => c * g y) x = c * cauchyPhase ζ0 g x := by
  simp only [cauchyPhase, mul_div_assoc, integral_const_mul]
  ring

theorem isCRZeta_of_isUnitCR {ζ0 : Fin 3 → ℂ} (h : IsUnitCR ζ0) : IsCRZeta ζ0 1 :=
  ⟨one_pos, by rw [h.1, one_pow], by rw [h.2.1, one_pow], h.2.2⟩

/-- **Eskin–Ralston, general frame.** `∫ g e^{-iφ} e^{ix·ξ} = ∫ g e^{ix·ξ}` for
`φ = cauchyPhase ζ₀ g` (so `ζ₀·∇φ = g`), `ξ ⊥ Re ζ₀, Im ζ₀`, `g` smooth with compact support. -/
theorem integral_mul_exp_neg_I_cauchyPhase {ζ0 : Fin 3 → ℂ} (hζ : IsUnitCR ζ0) {ξ : R3}
    (hr : ∑ j, ξ j * (ζ0 j).re = 0) (hi : ∑ j, ξ j * (ζ0 j).im = 0) {g : R3 → ℂ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) :
    ∫ x, g x * Complex.exp (-Complex.I * cauchyPhase ζ0 g x) *
        Complex.exp (Complex.I * ∑ j, (ξ j : ℂ) * (x j : ℂ)) =
      ∫ x, g x * Complex.exp (Complex.I * ∑ j, (ξ j : ℂ) * (x j : ℂ)) := by
  rw [← integral_mul_exp_cauchyPhase (isCRZeta_of_isUnitCR hζ) hr hi hg hgc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [cauchyPhase_const_mul]

theorem inner_rotU_bv (U : Rot) (i j : Fin 3) :
    ∑ m, (rotU U (bv i) m) * (rotU U (bv j) m) = if i = j then 1 else 0 := by
  have h : inner ℝ (rotU U (bv j)) (rotU U (bv i)) = inner ℝ (bv j) (bv i) :=
    (rotU U).inner_map_map _ _
  rw [PiLp.inner_apply, bv, bv, EuclideanSpace.inner_single_left] at h
  simp only [RCLike.inner_apply, conj_trivial, map_one, one_mul] at h
  unfold bv
  rw [h]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij]

theorem isUnitCR_rotFrameZ (U : Rot) : IsUnitCR (rotFrameZ U) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [rotFrameZ, sq] using inner_rotU_bv U 0 0
  · simpa [rotFrameZ, sq] using inner_rotU_bv U 1 1
  · simpa [rotFrameZ] using inner_rotU_bv U 0 1

/-- **Eskin–Ralston in Haberman's frame** `ζ₀ = U(e₁ + i e₂)`, `ξ = c · U e₃` (`k = rUe₃`). -/
theorem integral_mul_exp_neg_I_cauchyPhase_rot (U : Rot) (c : ℝ) {g : R3 → ℂ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) :
    ∫ x, g x * Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) g x) *
        Complex.exp (Complex.I * ∑ j, ((c • rotU U (bv 2)) j : ℂ) * (x j : ℂ)) =
      ∫ x, g x * Complex.exp (Complex.I * ∑ j, ((c • rotU U (bv 2)) j : ℂ) * (x j : ℂ)) := by
  refine integral_mul_exp_neg_I_cauchyPhase (isUnitCR_rotFrameZ U) ?_ ?_ hg hgc
  · have h := inner_rotU_bv U 2 0
    simp only [rotFrameZ, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, zero_mul, one_mul, sub_zero, add_zero, PiLp.smul_apply,
      smul_eq_mul] at h ⊢
    simp only [mul_assoc, ← Finset.mul_sum, h]; norm_num
  · have h := inner_rotU_bv U 2 1
    simp only [rotFrameZ, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.ofReal_re, Complex.I_im, zero_mul, one_mul, zero_add, PiLp.smul_apply,
      smul_eq_mul] at h ⊢
    simp only [mul_assoc, ← Finset.mul_sum, h]; norm_num

end MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D
