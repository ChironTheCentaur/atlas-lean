/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcGrad3D

/-!
# The `ζ·A` piece and `Δ_ζ a`: the transport identity (assembly rung A2-3a)

Rung A2-3a of `haberman-mag-stab-3d/a2/HANDOFF_A2.md`. Wording: Theorem A is **possibly new**;
this file is algebra on one term of the source, it does not prove the theorem.

For ANY Schwartz amplitude `a` and any real low part `A^low` (no phase is chosen here):
* `transDefect τ F A^low a = ζ·∇a + i(ζ·A^low)a` (zero, after localization by `θ` with `χ = 1` on
  `tsupport θ`, for `a = χe^{-iφ}` with `ζ·∇φ = ζ·A^low`), `lapS a = Σₘ ∂ₘ∂ₘa`;
* `srcAzetaI_sub_delta` (pointwise): `ζ·A`-integrand `− conj(Δ_ζ a) w =`
  `2i conj ζ·(A − A^low) conj(a) w − conj(Δa) w − 2 conj(R) w` (`srcHighI` is the first term);
* `srcA_eq`: the whole `A`-part as `A²`-piece + Lemma aq pairing of `(0, −iA)` + Hölder rest +
  `τ(A − A^low)`-piece `− ∫ conj(Δa) w − 2∫ conj(R) w`, each integrable.
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D

open MeasureTheory Metric Filter LineDeriv
open scoped SchwartzMap ENNReal NNReal ComplexConjugate InnerProductSpace
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrc3D

/-- The transport defect `R = ζ·∇a + i (ζ·A^low) a` of an amplitude `a` against a real low part
`A^low`. For `a = χ e^{-iφ}` with `ζ·∇φ = ζ·A^low` it is the cutoff term `e^{-iφ} ζ·∇χ`. -/
def transDefect (τ : ℝ) (F : HabFrame) (Alow : Fin 3 → R3 → ℝ) (a : 𝓢(R3, ℂ)) (x : R3) : ℂ :=
  (∑ m, habZeta τ F m * (∂_{unitE m} a : 𝓢(R3, ℂ)) x) +
    Complex.I * (∑ m, habZeta τ F m * (Alow m x : ℂ)) * a x

/-- The plain Laplacian part `Σₘ ∂ₘ∂ₘ a`. -/
def lapS (a : 𝓢(R3, ℂ)) (x : R3) : ℂ := ∑ m, (∂_{unitE m} (∂_{unitE m} a) : 𝓢(R3, ℂ)) x

/-- **Transport identity.** For any amplitude `a` and real low part `A^low`, pointwise
`ζ·A`-integrand − `conj(Δ_ζ a) w` = `2i conj ζ·(A − A^low) conj(a) w − conj(Δa) w − 2 conj(R) w`. -/
theorem srcAzetaI_sub_delta (τ : ℝ) (F : HabFrame) (P : MagPot) (Alow : Fin 3 → R3 → ℝ)
    (a w : 𝓢(R3, ℂ)) (x : R3) :
    srcAzetaI τ F P w (schwartzConj a) x - conj (habDeltaZeta τ F a x) * w x =
      (∑ j, 2 * Complex.I * conj (habZeta τ F j) * ((P.A j x - Alow j x : ℝ) : ℂ) *
          (w x * conj (a x))) -
        conj (lapS a x) * w x - 2 * conj (transDefect τ F Alow a x) * w x := by
  rw [habDeltaZeta_apply_sum]
  simp only [srcAzetaI, transDefect, lapS, schwartzConj_apply, Fin.sum_univ_three, map_add,
    map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, Complex.ofReal_sub]
  ring

/-- The `τ(A − A^low)` integrand. -/
def srcHighI (τ : ℝ) (F : HabFrame) (P : MagPot) (Alow : Fin 3 → R3 → ℝ) (a w : 𝓢(R3, ℂ))
    (x : R3) : ℂ :=
  ∑ j, 2 * Complex.I * conj (habZeta τ F j) * ((P.A j x - Alow j x : ℝ) : ℂ) * (w x * conj (a x))

theorem integrable_lapS_mul (a w : 𝓢(R3, ℂ)) : Integrable fun x => conj (lapS a x) * w x := by
  have h : ∀ m, Integrable fun x => conj ((∂_{unitE m} (∂_{unitE m} a) : 𝓢(R3, ℂ)) x) * w x :=
    fun m => integrable_conj_mul _ w
  refine (integrable_finsetSum Finset.univ fun m _ => h m).congr (Eventually.of_forall fun x => ?_)
  simp only [lapS, map_sum, Finset.sum_mul]

theorem integrable_transDefect_mul (τ : ℝ) (F : HabFrame) {Alow : Fin 3 → R3 → ℝ}
    (hA : ∀ m, Integrable fun x => (Alow m x : ℂ)) (a w : 𝓢(R3, ℂ)) :
    Integrable fun x => conj (transDefect τ F Alow a x) * w x := by
  have h1 : ∀ m, Integrable fun x =>
      conj ((habZeta τ F m) * (∂_{unitE m} a : 𝓢(R3, ℂ)) x) * w x := fun m => by
    simpa [map_mul, mul_assoc] using
      (integrable_conj_mul (∂_{unitE m} a) w).const_mul (conj (habZeta τ F m))
  have h2 : ∀ m, Integrable fun x =>
      conj (Complex.I * (habZeta τ F m * (Alow m x : ℂ)) * a x) * w x := fun m => by
    have := (integrable_coeff_mul₂ (integrable_conj (hA m)) (schwartzConj a) w).const_mul
      (conj Complex.I * conj (habZeta τ F m))
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [map_mul, schwartzConj_apply]; ring
  refine ((integrable_finsetSum Finset.univ fun m _ => h1 m).add
    (integrable_finsetSum Finset.univ fun m _ => h2 m)).congr (Eventually.of_forall fun x => ?_)
  simp only [transDefect, Finset.mul_sum, map_add, map_sum, add_mul, Finset.sum_mul,
    Pi.add_apply]

/-- **The `A`-part, fully split.** `srcA = A²-piece + aq pairing of (0, −iA) + Hölder rest +
τ(A − A^low)-piece − ∫ conj(Δa) w − 2 ∫ conj(R) w`. -/
theorem srcA_eq (τ : ℝ) (F : HabFrame) {P : MagPot} (hP : MagIntCoeff P)
    {Alow : Fin 3 → R3 → ℝ} (hA : ∀ m, Integrable fun x => (Alow m x : ℂ)) (a w : 𝓢(R3, ℂ)) :
    srcA τ F P a w = (∫ x, srcA2I P w (schwartzConj a) x) +
      ((∫ x, srcQI (gradDatum P) w (schwartzConj a) x) +
        ∫ x, ∑ j, 2 * Complex.I * (P.A j x : ℂ) * sGrad (schwartzConj a) j x * w x) +
      ((∫ x, srcHighI τ F P Alow a w x) - (∫ x, conj (lapS a x) * w x) -
        2 * ∫ x, conj (transDefect τ F Alow a x) * w x) := by
  have hz := integrable_srcAzetaI τ F hP w (schwartzConj a)
  have hd := integrable_conj_mul (habDeltaZeta τ F a) w
  have hl := integrable_lapS_mul a w
  have ht := integrable_transDefect_mul τ F hA a w
  have hh : Integrable (srcHighI τ F P Alow a w) := by
    have e : srcHighI τ F P Alow a w = fun x => (srcAzetaI τ F P w (schwartzConj a) x -
        conj (habDeltaZeta τ F a x) * w x) + conj (lapS a x) * w x +
          2 * (conj (transDefect τ F Alow a x) * w x) := by
      funext x; rw [srcAzetaI_sub_delta τ F P Alow a w x]; simp only [srcHighI]; ring
    rw [e]; exact ((hz.sub hd).add hl).add (ht.const_mul 2)
  have e2 : (∫ x, srcAzetaI τ F P w (schwartzConj a) x) - ∫ x, conj (habDeltaZeta τ F a x) * w x =
      (∫ x, srcHighI τ F P Alow a w x) - (∫ x, conj (lapS a x) * w x) -
        2 * ∫ x, conj (transDefect τ F Alow a x) * w x := by
    rw [← integral_sub hz hd, ← integral_const_mul, ← integral_sub hh hl,
      ← integral_sub (f := fun x => srcHighI τ F P Alow a w x - conj (lapS a x) * w x)
        (hh.sub hl) (ht.const_mul 2)]
    congr 1; funext x; rw [srcAzetaI_sub_delta τ F P Alow a w x]; simp only [srcHighI]; ring
  rw [srcA, integral_srcAgradI_eq hP, add_sub_assoc, e2]

end MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
