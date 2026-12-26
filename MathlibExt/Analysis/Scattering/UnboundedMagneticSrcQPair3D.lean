/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcTransport3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D

/-!
# Bridge from the source's `q`-type pieces to the Lemma aq pairing `qPair` (assembly rung A2-3b-0)

Rung A2-3b-0 of `haberman-mag-stab-3d/a2/HANDOFF_A2.md`. Wording: Theorem A is **possibly new**;
this file is bookkeeping, it does not prove the theorem.

The frozen averaged Lemma aq (`habAqGood`, `ms4/aqgood/HABAQGOOD_STATEMENT.md`) bounds
`qPair g₀ g b v = ∫ g₀ b v̄ − Σⱼ ∫ gⱼ ∂ⱼ(b v̄)`. Here: for every potential `P` with integrable
coefficients and all Schwartz `a, w`,
* `srcQI_conj_eq` (pointwise): `conj (srcQI P w ā) = g₀ a w̄ − Σⱼ gⱼ ∂ⱼ(a w̄)`;
* `srcQ_eq_conj_qPair`: `srcQ P a w = conj (qPair P.g0 P.g a w)`, so
  `‖srcQ P a w‖ₑ = ‖qPair P.g0 P.g a w‖ₑ` (`eNorm_srcQ_eq`).
Applied to `gradDatum P` this turns the `A·∇` piece of A2-2 into a `qPair` term.
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D

open MeasureTheory LineDeriv
open scoped SchwartzMap ENNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D

variable {P : MagPot}

/-- Pointwise: `conj (srcQI P w ā) = g₀ a w̄ − Σⱼ gⱼ ∂ⱼ(a w̄)`. -/
theorem srcQI_conj_eq (P : MagPot) (a w : 𝓢(R3, ℂ)) (x : R3) :
    conj (srcQI P w (schwartzConj a) x) =
      P.g0 x * a x * conj (w x) - ∑ j, P.g j x * pd j (fun y => a y * conj (w y)) x := by
  simp only [srcQI, sGrad_schwartzConj, schwartzConj_apply, pd_mul_conj, map_add, map_sum,
    map_sub, map_neg, map_mul, Complex.conj_conj]
  simp only [Fin.sum_univ_three]
  change _ = _ - (P.g 0 x * ((∂_{unitE 0} a) x * conj (w x) + a x * conj ((∂_{unitE 0} w) x)) +
    P.g 1 x * ((∂_{unitE 1} a) x * conj (w x) + a x * conj ((∂_{unitE 1} w) x)) +
    P.g 2 x * ((∂_{unitE 2} a) x * conj (w x) + a x * conj ((∂_{unitE 2} w) x)))
  ring

theorem integrable_g_pd (hP : MagIntCoeff P) (a w : 𝓢(R3, ℂ)) (j : Fin 3) :
    Integrable fun x => P.g j x * pd j (fun y => a y * conj (w y)) x := by
  have h1 := integrable_coeff_mul₂ (hP.g j) (∂_{unitE j} a) (schwartzConj w)
  have h2 := integrable_coeff_mul₂ (hP.g j) a (schwartzConj (∂_{unitE j} w))
  refine (h1.add h2).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, pd_mul_conj, schwartzConj_apply]
  change _ = P.g j x * ((∂_{unitE j} a) x * conj (w x) + a x * conj ((∂_{unitE j} w) x))
  ring

/-- **Bridge to Lemma aq.** `srcQ P a w = conj (qPair P.g0 P.g a w)`. -/
theorem srcQ_eq_conj_qPair (hP : MagIntCoeff P) (a w : 𝓢(R3, ℂ)) :
    srcQ P a w = conj (qPair P.g0 P.g a w) := by
  have h0 : Integrable fun x => P.g0 x * a x * conj (w x) :=
    (integrable_coeff_mul₂ hP.g0 a (schwartzConj w)).congr
      (Filter.Eventually.of_forall fun x => by simp only [schwartzConj_apply]; ring)
  have hs : Integrable fun x => ∑ j, P.g j x * pd j (fun y => a y * conj (w y)) x :=
    integrable_finsetSum Finset.univ fun j _ => integrable_g_pd hP a w j
  have key : qPair P.g0 P.g a w = ∫ x, conj (srcQI P w (schwartzConj a) x) := by
    simp only [srcQI_conj_eq]
    rw [integral_sub h0 hs, integral_finsetSum Finset.univ fun j _ => integrable_g_pd hP a w j]
    rfl
  rw [key, integral_conj, Complex.conj_conj]; rfl

theorem eNorm_srcQ_eq (hP : MagIntCoeff P) (a w : 𝓢(R3, ℂ)) :
    ‖srcQ P a w‖ₑ = ‖qPair P.g0 P.g a w‖ₑ := by
  rw [srcQ_eq_conj_qPair hP, ← ofReal_norm, ← ofReal_norm, Complex.norm_conj]

end MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
