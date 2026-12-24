/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TorusInversion
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Diagonal Fourier Identity behind the Contraction Rule `(contraction)`

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:two`: with `S(A,B,A',B')` the scalar separated moment (outer groups at offsets
`A,B`, middle labels at `A',B'`) and
`T_{a,b}(A,B) = ∫ E_a(A') E_b(B') S(A,B,A',B') dν(A') dν(B')`,
"Fourier inversion in the first two variables thus converges absolutely and uniformly, including
on the diagonal. It gives `∫ S(A',B',A',B') dν dν = ∑_{a,b} \hat T_{a,b}(a,b)`."

This file proves that identity, with the outer offsets `x = (A,B)` and the middle offsets
`y = (A',B')` each in `Fin k → ℝ` (`k = 4`), `ν = ρ(y) dy`, values in any complete normed
`ℂ`-space:

* `diag_hasSum`: `HasSum (fun n => torusCoeff (fun x => ∫ y, (ρ y * E_n(y)) • S x y) n)
  (∫ y, ρ y • S y y)`, where `E_n(y) = torusChar (-n) y = exp(iπ n·y/2)`;

under: `S` jointly continuous, every `S(·, y)` vanishing off `[-c,c]^k` (`c < 2`), `ρ` continuous
and vanishing off `[-c,c]^k`, and a summable bound `‖torusCoeff (S(·,y)) n‖ ≤ w n` uniform in `y`
(supplied by rung 2 `TorusFourierDecay` from uniform derivative bounds).
The pairing `i + p = a`, `j + q = b` of eq. `(contraction)` is the representative formula
(Lemma `slab`), a separate input.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.ContractionRule

open Complex MeasureTheory Set
open StatMech.Ising.Scaling.TorusFourierDecay StatMech.Ising.Scaling.TorusInversion

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem continuous_torusCoeff_param {S : (Fin k → ℝ) → (Fin k → ℝ) → E}
    (hS : Continuous (Function.uncurry S)) {c : ℝ} (hc : c < 2)
    (hsupp : ∀ y, Function.support (fun x => S x y) ⊆ cBox k c) (n : Fin k → ℤ) :
    Continuous (fun y => torusCoeff (fun x => S x y) n) := by
  have heq : (fun y => torusCoeff (fun x => S x y) n) =
      fun y => ((4 : ℝ) ^ k)⁻¹ • ∫ x in torusBox k, torusChar n x • S x y := by
    funext y
    exact torusCoeff_eq_setIntegral ((hsupp y).trans (subset_of_cBox hc)) n
  rw [heq]
  refine continuous_const.smul ?_
  refine continuous_parametric_integral_of_continuous (f := fun y x => torusChar n x • S x y)
    ?_ isCompact_Icc
  exact ((continuous_torusChar n).comp continuous_snd).smul (hS.comp continuous_swap)

/-- **Fourier inversion on the diagonal** (Qiu's contraction step). -/
theorem diag_hasSum {S : (Fin k → ℝ) → (Fin k → ℝ) → E} (hS : Continuous (Function.uncurry S))
    {c : ℝ} (hc : c < 2) (hsupp : ∀ y, Function.support (fun x => S x y) ⊆ cBox k c)
    {ρ : (Fin k → ℝ) → ℂ} (hρ : Continuous ρ) (hρs : Function.support ρ ⊆ cBox k c)
    {w : (Fin k → ℤ) → ℝ} (hw : Summable w)
    (hbound : ∀ y n, ‖torusCoeff (fun x => S x y) n‖ ≤ w n) :
    HasSum (fun n => torusCoeff (fun x => ∫ y, (ρ y * torusChar (-n) y) • S x y) n)
      (∫ y, ρ y • S y y) := by
  set G : (Fin k → ℤ) → (Fin k → ℝ) → E :=
    fun n y => ρ y • (torusChar (-n) y • torusCoeff (fun x => S x y) n) with hG
  have hρc : HasCompactSupport ρ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hρs
  -- pointwise inversion
  have hpt : ∀ y, HasSum (fun n => G n y) (ρ y • S y y) := by
    intro y
    by_cases hy : ρ y = 0
    · simp only [hG, hy, zero_smul]; exact hasSum_zero
    · have hyb : y ∈ cBox k c := hρs hy
      have hx : ∀ i, |y i| < 2 := fun i => by
        have h1 := hyb.1 i; have h2 := hyb.2 i
        simp only at h1 h2
        rw [abs_lt]; constructor <;> linarith
      have hsum : Summable (fun n => ‖torusCoeff (fun x => S x y) n‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hbound y) hw
      have hcont : Continuous (fun x => S x y) := hS.comp (Continuous.prodMk_left y)
      exact (hasSum_torusCoeff hcont hc (hsupp y) hsum hx).const_smul (ρ y)
  -- integrability of each term
  have hGc : ∀ n, Continuous (G n) := fun n =>
    hρ.smul ((continuous_torusChar (-n)).smul (continuous_torusCoeff_param hS hc hsupp n))
  have hGint : ∀ n, Integrable (G n) := fun n =>
    (hGc n).integrable_of_hasCompactSupport hρc.smul_right
  have hρint : Integrable (fun y => ‖ρ y‖) := (hρ.norm).integrable_of_hasCompactSupport hρc.norm
  have hnorm : ∀ n, ∫ y, ‖G n y‖ ≤ w n * ∫ y, ‖ρ y‖ := by
    intro n
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => norm_nonneg _)
      (hρint.const_mul _) (Filter.Eventually.of_forall fun y => ?_)
    simp only [hG, norm_smul, norm_torusChar, one_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hbound y n) (norm_nonneg _)
  have hsumint : Summable (fun n => ∫ y, ‖G n y‖) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun y => norm_nonneg _) hnorm
      (hw.mul_right _)
  have hmain := hasSum_integral_of_summable_integral_norm hGint hsumint
  have hlim : ∫ y, ∑' n, G n y = ∫ y, ρ y • S y y :=
    integral_congr_ae (Filter.Eventually.of_forall fun y => (hpt y).tsum_eq)
  rw [hlim] at hmain
  convert hmain using 1
  funext n
  -- Fubini
  have hprod : Integrable (Function.uncurry fun (y x : Fin k → ℝ) =>
      (ρ y * torusChar (-n) y * torusChar n x) • S x y) (volume.prod volume) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (((hρ.comp continuous_fst).mul ((continuous_torusChar (-n)).comp continuous_fst)).mul
        ((continuous_torusChar n).comp continuous_snd)).smul (hS.comp continuous_swap)
    · refine HasCompactSupport.of_support_subset_isCompact
        ((isCompact_Icc (a := (fun _ => -c : Fin k → ℝ)) (b := fun _ => c)).prod
          (isCompact_Icc (a := (fun _ => -c : Fin k → ℝ)) (b := fun _ => c)))
        (fun p hp => ?_)
      simp only [Function.uncurry, Function.mem_support, ne_eq, smul_eq_zero, mul_eq_zero,
        not_or] at hp
      exact ⟨hρs hp.1.1.1, hsupp p.1 hp.2⟩
  have hswap := integral_integral_swap hprod
  simp only [hG, torusCoeff]
  simp_rw [smul_comm (torusChar (-n) _) ((4 : ℝ) ^ k)⁻¹, smul_comm (ρ _) ((4 : ℝ) ^ k)⁻¹]
  rw [integral_smul]
  congr 1
  have hL : ∀ y, ρ y • torusChar (-n) y • ∫ x, torusChar n x • S x y =
      ∫ x, (ρ y * torusChar (-n) y * torusChar n x) • S x y := by
    intro y
    rw [← integral_smul, ← integral_smul]
    congr 1; funext x
    rw [smul_smul, smul_smul, mul_assoc]
  have hR : ∀ x, torusChar n x • ∫ y, (ρ y * torusChar (-n) y) • S x y =
      ∫ y, (ρ y * torusChar (-n) y * torusChar n x) • S x y := by
    intro x
    rw [← integral_smul]
    congr 1; funext y
    rw [smul_smul, mul_comm (torusChar n x)]
  simp_rw [hL, hR]
  exact hswap.symm

end StatMech.Ising.Scaling.ContractionRule
