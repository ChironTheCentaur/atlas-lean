/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcHighSum3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcHighTail3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcTransport3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticDataTerm3D

/-!
# The `τ(A − A^low)` term of the source (assembly rung A2-3c-4)

Rung A2-3c of `haberman-mag-stab-3d/a2/HANDOFF_A2.md`. Wording: Theorem A is **possibly new**;
this file bounds one term of the source, it does not prove the theorem.

`A^low_j = Re(ψ P_{≤100T} A_j)` (`habAlow`, the form agreed with the A1 thread). For `ψ = 1` on the
support of `A`: `A − A^low = ψ (A − P_{≤M} A) + ψ (P_{≤M} − P_{≤100T}) A` for `M = 2^K·100T`, the
first part by Hölder (`tri_tail_le`), the second by the averaged Lemma aq (`habAqGood_high`).
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D

open MeasureTheory Real Set
open scoped SchwartzMap ENNReal FourierTransform ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D (tri dataNorm ampNorm)
open MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D (HabAqAmp)
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D (lpLow lpBump kerW)

/-- The low part `A^low_j = Re(ψ · P_{≤100T} A_j)`. -/
def habAlow (ψ : R3 → ℂ) (T : ℝ) (P : MagPot) (j : Fin 3) (x : R3) : ℝ :=
  (ψ x * lpLow (100 * T) (fun y => (P.A j y : ℂ)) x).re

theorem habAlow_cast {ψ : R3 → ℂ} (hψr : ∀ x, conj (ψ x) = ψ x) (T : ℝ) (P : MagPot) (j : Fin 3)
    (x : R3) :
    ((habAlow ψ T P j x : ℝ) : ℂ) = ψ x * lpLow (100 * T) (fun y => (P.A j y : ℂ)) x := by
  have h := conj_lpLow (100 * T) (A := fun y => (P.A j y : ℂ)) (fun y => Complex.conj_ofReal _) x
  rw [habAlow, ← Complex.conj_eq_iff_re, map_mul, hψr, h]

/-- **Splitting `A − A^low`.** -/
theorem sub_habAlow_eq {ψ : R3 → ℂ} (hψr : ∀ x, conj (ψ x) = ψ x) {P : MagPot} (j : Fin 3)
    (hψA : ∀ x, (P.A j x : ℂ) = ψ x * P.A j x) (T M : ℝ) (x : R3) :
    ((P.A j x - habAlow ψ T P j x : ℝ) : ℂ) =
      ψ x * ((P.A j x : ℂ) - lpLow M (fun y => (P.A j y : ℂ)) x) +
        ψ x * (lpLow M (fun y => (P.A j y : ℂ)) x -
          lpLow (100 * T) (fun y => (P.A j y : ℂ)) x) := by
  rw [Complex.ofReal_sub, habAlow_cast hψr]
  nth_rewrite 1 [hψA x]
  ring

/-- **The `τ(A − A^low)` integral as conjugated pairings.** -/
theorem integral_srcHighI_eq (τ : ℝ) (F : HabFrame) (P : MagPot) (Alow : Fin 3 → R3 → ℝ)
    (hD : ∀ j, Integrable fun x => ((P.A j x - Alow j x : ℝ) : ℂ)) (a w : 𝓢(R3, ℂ)) :
    ∫ x, srcHighI τ F P Alow a w x =
      ∑ j, 2 * Complex.I * conj (habZeta τ F j) *
        conj (tri (fun x => ((P.A j x - Alow j x : ℝ) : ℂ)) a w) := by
  have hb : ∀ x, ‖w x * conj (a x)‖ ≤ SchwartzMap.seminorm ℝ 0 0 w * SchwartzMap.seminorm ℝ 0 0 a :=
    fun x => by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (w.norm_le_seminorm ℝ x) (a.norm_le_seminorm ℝ x) (norm_nonneg _)
        (apply_nonneg _ _)
  have hI : ∀ j, Integrable fun x => ((P.A j x - Alow j x : ℝ) : ℂ) * (w x * conj (a x)) :=
    fun j => (hD j).mul_bdd (w.continuous.mul (Complex.continuous_conj.comp
      a.continuous)).aestronglyMeasurable (Filter.Eventually.of_forall hb)
  unfold srcHighI
  rw [integral_finsetSum _ fun j _ => (hI j).const_mul (2 * Complex.I * conj (habZeta τ F j))
    |>.congr (Filter.Eventually.of_forall fun x => by simp only; ring)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tri, ← integral_conj, ← integral_const_mul]
  congr 1; funext x
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
  ring
theorem tri_add_schwartz {f g : R3 → ℂ} (hf : Integrable f) (hg : Integrable g) (a v : 𝓢(R3, ℂ)) :
    tri (fun x => f x + g x) a v = tri f a v + tri g a v := by
  have hb : ∀ x, ‖a x * conj (v x)‖ ≤ SchwartzMap.seminorm ℝ 0 0 a * SchwartzMap.seminorm ℝ 0 0 v :=
    fun x => by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (a.norm_le_seminorm ℝ x) (v.norm_le_seminorm ℝ x) (norm_nonneg _)
        (apply_nonneg _ _)
  have hm : AEStronglyMeasurable (fun x => a x * conj (v x)) volume :=
    (a.continuous.mul (Complex.continuous_conj.comp v.continuous)).aestronglyMeasurable
  have hI : ∀ {h : R3 → ℂ}, Integrable h → Integrable fun x => h x * a x * conj (v x) :=
    fun {h} hh => (hh.mul_bdd hm (Filter.Eventually.of_forall hb)).congr
      (Filter.Eventually.of_forall fun x => by simp only; ring)
  unfold tri
  rw [← integral_add (hI hf) (hI hg)]
  congr 1; funext x; ring

theorem integrable_lpLow {N : ℝ} (hN : 0 < N) {A : R3 → ℂ} (hA : Integrable A) :
    Integrable (lpLow N A) := by
  rw [lpLow_eq_mcut]; exact integrable_mcut hN lpBump hA

theorem integrable_psi_mul {ψ : R3 → ℂ} (hψm : AEStronglyMeasurable ψ volume)
    (hψb : ∀ x, ‖ψ x‖ ≤ 1) {f : R3 → ℂ} (hf : Integrable f) : Integrable fun x => ψ x * f x :=
  hf.bdd_mul hψm (Filter.Eventually.of_forall hψb)

/-- **The `τ(A − A^low)` term, per block.** For `0 < t < 1`, `-1 < s ≤ 1` there are `C ≠ ⊤`,
`c > 0`, `T₀ ≥ 1` such that for every frame `F`, potential `P` with `A = ψA`, window `[T, 2T]`
(`T ≥ T₀`) and `η ≠ 0`, a measurable `Bad` of mass `≤ Σⱼ T · C T^{-c} (100T)⁻¹ slobNorm Aⱼ / η` has:
off `Bad` (chosen after `K`), for every amplitude `a` (`HabAqAmp 1`) and every `w`,
`‖∫ τ(A − A^low)‖ ≤ Σⱼ 4τ ((C τ^{-c} (100T)⁻¹ slobNorm Aⱼ + η) ampNorm a X^{1/2}
+ tailⱼ(2^K·100T))`. -/
theorem habSrcHigh_good {ψ : 𝓢(R3, ℂ)} (hψc : HasCompactSupport (ψ : R3 → ℂ))
    (hψ1 : tsupport (ψ : R3 → ℂ) ⊆ Metric.closedBall 0 1) (hψb : ∀ x, ‖ψ x‖ ≤ 1)
    (hψr : ∀ x, conj (ψ x) = ψ x) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {s : ℝ} (hs0 : -1 < s)
    (hs1 : s ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ (F : HabFrame) (P : MagPot), (∀ j, Integrable fun x => (P.A j x : ℂ)) →
      (∀ j, Measurable fun x => (P.A j x : ℂ)) → (∀ j x, (P.A j x : ℂ) = ψ x * P.A j x) →
      ∀ {T : ℝ}, T₀ ≤ T → ∀ {η : ℝ≥0∞}, η ≠ 0 → ∀ K : ℕ,
      ∃ Bad : Set (ℝ × Rot), MeasurableSet Bad ∧
        ((volume.restrict (Icc T (2 * T))).prod rotRho) Bad ≤
          ∑ j, ENNReal.ofReal T * (C * ENNReal.ofReal (T ^ (-c)) *
            (ENNReal.ofReal (100 * T)⁻¹ * slobNorm t fun x => (P.A j x : ℂ))) / η ∧
        ∀ τ ∈ Icc T (2 * T), ∀ U : Rot, (τ, U) ∉ Bad → ∀ a : 𝓢(R3, ℂ), HabAqAmp 1 a →
          ∀ w : 𝓢(R3, ℂ),
            ‖∫ x, srcHighI τ (F.map (rotU U)) P (habAlow ψ T P) a w x‖ₑ ≤
              ∑ j, ENNReal.ofReal (4 * τ) *
                ((C * ENNReal.ofReal (τ ^ (-c)) *
                    (ENNReal.ofReal (100 * T)⁻¹ * slobNorm t fun x => (P.A j x : ℂ)) + η) *
                  ampNorm τ a * habX τ (F.map (rotU U)) (1 / 2) w ^ (1 / 2 : ℝ) +
                kerW s (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ) *
                  ENNReal.ofReal (((2 : ℝ) ^ K * (100 * T)) ^ (-s)) *
                  slobD s (fun x => (P.A j x : ℂ)) ^ (1 / 3 : ℝ) * eLpNorm (⇑a) 6 volume *
                  ((ENNReal.ofReal τ)⁻¹ * habX τ (F.map (rotU U)) (1 / 2) w) ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, c, hc, T₀, hT₀, hq⟩ := habAqGood_high hψc hψ1 ht0 ht1
  refine ⟨C, hC, c, hc, T₀, hT₀, ?_⟩
  intro F P hAi hAm hψA T hT η hη K
  have hT0 : 0 < T := lt_of_lt_of_le one_pos (hT₀.trans hT)
  have hN : 0 < 100 * T := by positivity
  choose Bad hBm hBad hgood using fun j : Fin 3 => hq F hN K (hAi j) (hAm j) hT hη
  refine ⟨⋃ j, Bad j, MeasurableSet.iUnion hBm, (measure_iUnion_fintype_le _ _).trans ?_, ?_⟩
  · refine Finset.sum_le_sum fun j _ => ?_
    simpa using hBad j
  intro τ hτ U hU a ha w
  have hτ0 : 0 < τ := lt_of_lt_of_le hT0 hτ.1
  have hM : 0 < (2 : ℝ) ^ K * (100 * T) := by positivity
  set Aj : Fin 3 → R3 → ℂ := fun j x => (P.A j x : ℂ)
  have hψm : AEStronglyMeasurable (ψ : R3 → ℂ) volume := ψ.continuous.aestronglyMeasurable
  have hTail : ∀ j, Integrable fun x => ψ x * (Aj j x - lpLow ((2 : ℝ) ^ K * (100 * T)) (Aj j) x) :=
    fun j => integrable_psi_mul hψm hψb ((hAi j).sub (integrable_lpLow hM (hAi j)))
  have hHigh : ∀ j, Integrable fun x =>
      ψ x * (lpLow ((2 : ℝ) ^ K * (100 * T)) (Aj j) x - lpLow (100 * T) (Aj j) x) :=
    fun j => integrable_psi_mul hψm hψb ((integrable_lpLow hM (hAi j)).sub
      (integrable_lpLow hN (hAi j)))
  have hDe : ∀ j, (fun x => ((P.A j x - habAlow ψ T P j x : ℝ) : ℂ)) = fun x =>
      ψ x * (Aj j x - lpLow ((2 : ℝ) ^ K * (100 * T)) (Aj j) x) +
        ψ x * (lpLow ((2 : ℝ) ^ K * (100 * T)) (Aj j) x - lpLow (100 * T) (Aj j) x) :=
    fun j => funext fun x => sub_habAlow_eq hψr j (hψA j) T _ x
  have hD : ∀ j, Integrable fun x => ((P.A j x - habAlow ψ T P j x : ℝ) : ℂ) := fun j => by
    rw [hDe j]; exact (hTail j).add (hHigh j)
  rw [integral_srcHighI_eq τ _ P _ hD a w]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hz : ‖2 * Complex.I * conj (habZeta τ (F.map (rotU U)) j)‖ₑ ≤ ENNReal.ofReal (4 * τ) := by
    rw [← ofReal_norm, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_I, mul_one,
      Complex.norm_two]
    refine ENNReal.ofReal_le_ofReal ?_
    have := UnboundedMagneticDataTerm3D.norm_habZeta_le τ (F.map (rotU U)) j
    rw [abs_of_pos hτ0] at this
    linarith
  rw [eNorm_mul, ← ofReal_norm (conj _), Complex.norm_conj, ofReal_norm]
  gcongr
  rw [hDe j, tri_add_schwartz (hTail j) (hHigh j) a w]
  refine (eNorm_add_le _ _).trans ?_
  rw [add_comm]
  gcongr
  · have h := hgood j τ hτ U (fun h => hU (mem_iUnion.2 ⟨j, h⟩)) a ha w
    simpa using h
  · exact tri_tail_le hψm hψb hs0 hs1 hM (hAi j) a.continuous.aestronglyMeasurable hτ0 _ w

end MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
