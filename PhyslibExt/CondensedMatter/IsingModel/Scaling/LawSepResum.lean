/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RealAxisPairing
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TorusInversion

/-!
# Fourier Resummation of the Block Terms

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:odd`: summing the block terms over the two outer offset frequencies `p`, `q`
inverts the offset Fourier transform at the block's own planar position.

Rung SD3 (resummation half) of the separated-block identity (`SepBlockIdentity`, `LawQiuBlocks`).
The two outer offsets `A'`, `A''` are packed into one point of `ℝ⁴` (`quadPt`) and the two outer
frequencies into one index of `ℤ⁴` (`quadIdx`), so the double offset coefficient is the torus
coefficient `torusCoeff (F z)` of `TorusInversion` with `k = 4`.

* `quadIdx`, `quadPt`, `torusChar_neg_quadPt`: the packing; the diagonal character is the block
  phase, `torusChar (-n) (quadPt a a) = offsetChar (p + q) a` with `(p, q) = quadIdx n`;
* `hasSum_resum`: **the resummation** over a middle variable `z` (any measure space): if
  `μ` is integrable, the planar position `α z` of the block lies in the open fundamental square
  where `μ z ≠ 0`, every `F z` is continuous and supported in `[-c, c]⁴` (`c < 2`), and the torus
  coefficients of `F z` decay with the product weight uniformly in `z`, then
  `Σ_{p,q} ∫ μ(z) e_{p+q}(α z) F̂_z(p, q) = ∫ μ(z) F_z(α z, α z)`;
* `hasSum_resum_pair`: the same, summed over `(p, q) ∈ (ℤ × ℤ)²`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.SepBlock

open MeasureTheory Filter Topology Complex Set
open StatMech.Ising.Scaling.RealAxisPairing
open StatMech.Ising.Scaling.TorusFourierDecay StatMech.Ising.Scaling.TorusInversion
open scoped Real

/-! ## Packing two offsets into one torus point -/

/-- The index split `ℤ⁴ ≃ (ℤ × ℤ) × (ℤ × ℤ)`. -/
def quadIdx : (Fin 4 → ℤ) ≃ (ℤ × ℤ) × (ℤ × ℤ) where
  toFun n := ((n 0, n 1), (n 2, n 3))
  invFun pq := ![pq.1.1, pq.1.2, pq.2.1, pq.2.2]
  left_inv n := by funext i; fin_cases i <;> rfl
  right_inv pq := rfl

theorem quadIdx_apply (n : Fin 4 → ℤ) : quadIdx n = ((n 0, n 1), (n 2, n 3)) := rfl

theorem quadIdx_symm_apply (pq : (ℤ × ℤ) × (ℤ × ℤ)) :
    quadIdx.symm pq = ![pq.1.1, pq.1.2, pq.2.1, pq.2.2] := rfl

/-- The two offsets `A'`, `A''` as one point of `ℝ⁴`. -/
def quadPt (A' A'' : ℝ × ℝ) : Fin 4 → ℝ := ![A'.1, A'.2, A''.1, A''.2]

theorem continuous_quadPt : Continuous fun A : (ℝ × ℝ) × (ℝ × ℝ) => quadPt A.1 A.2 := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [quadPt, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val] <;> fun_prop

/-- **The diagonal character is the block phase**: `torusChar (-n) (quadPt a a) = e_{p+q}(a)`. -/
theorem torusChar_neg_quadPt (n : Fin 4 → ℤ) (a : ℝ × ℝ) :
    torusChar (-n) (quadPt a a) = offsetChar ((quadIdx n).1 + (quadIdx n).2) a := by
  rw [torusChar, offsetChar, quadIdx_apply]
  congr 1
  simp only [Fin.sum_univ_four, quadPt, Pi.neg_apply, Prod.fst_add,
    Prod.snd_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  push_cast
  ring

theorem quadPt_mem {a : ℝ × ℝ} (h1 : |a.1| < 2) (h2 : |a.2| < 2) : ∀ i, |quadPt a a i| < 2 := by
  intro i; fin_cases i <;> simpa [quadPt]

/-! ## The resummation -/

/-- The product weight of `ℤ⁴`. -/
noncomputable def quadWeight (n : Fin 4 → ℤ) : ℝ := (∏ i, (1 + |(n i : ℝ)|) ^ 2)⁻¹

theorem quadWeight_nonneg (n : Fin 4 → ℤ) : 0 ≤ quadWeight n := by
  unfold quadWeight; positivity

theorem summable_quadWeight : Summable quadWeight := summable_prodWeight 4

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}

/-- **Fourier resummation of the block terms** (rung SD3): with `F z` the doubly cut-off kernel of
the outer offsets at the middle variable `z` and `μ z` the middle amplitude, the sum over all
outer frequencies of `∫ μ(z) e_{p+q}(α z) F̂_z(p,q)` is `∫ μ(z) F_z(α z, α z)`. -/
theorem hasSum_resum {μ : Z → ℂ} (hμ : Integrable μ ν) {α : Z → ℝ × ℝ}
    (hαm : AEStronglyMeasurable α ν)
    (hα : ∀ z, μ z ≠ 0 → |(α z).1| < 2 ∧ |(α z).2| < 2)
    {F : Z → (Fin 4 → ℝ) → ℂ} (hF : ∀ z, μ z ≠ 0 → Continuous (F z)) {c : ℝ} (hc : c < 2)
    (hs : ∀ z, μ z ≠ 0 → Function.support (F z) ⊆ cBox 4 c) {C : ℝ}
    (hdec : ∀ z, μ z ≠ 0 → ∀ n, ‖torusCoeff (F z) n‖ ≤ C * quadWeight n)
    (hmeas : ∀ n, AEStronglyMeasurable (fun z => torusCoeff (F z) n) ν) :
    HasSum (fun n : Fin 4 → ℤ => ∫ z, μ z *
        (offsetChar ((quadIdx n).1 + (quadIdx n).2) (α z) * torusCoeff (F z) n) ∂ν)
      (∫ z, μ z * F z (quadPt (α z) (α z)) ∂ν) := by
  set f : (Fin 4 → ℤ) → Z → ℂ := fun n z =>
    μ z * (offsetChar ((quadIdx n).1 + (quadIdx n).2) (α z) * torusCoeff (F z) n) with hf
  have hbd : ∀ n z, ‖f n z‖ ≤ ‖μ z‖ * (C * quadWeight n) := by
    intro n z
    by_cases h0 : μ z = 0
    · simp [hf, h0]
    simp only [hf, norm_mul, norm_offsetChar, one_mul]
    exact mul_le_mul_of_nonneg_left (hdec z h0 n) (norm_nonneg _)
  have hfm : ∀ n, AEStronglyMeasurable (f n) ν := fun n =>
    hμ.1.mul (((continuous_offsetChar _).comp_aestronglyMeasurable hαm).mul (hmeas n))
  have hint : ∀ n, Integrable (f n) ν := fun n =>
    (hμ.norm.mul_const (C * quadWeight n)).mono' (hfm n) (Eventually.of_forall (hbd n))
  have hsum : Summable fun n => ∫ z, ‖f n z‖ ∂ν := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun z => norm_nonneg _)
      (fun n => ?_) ((summable_quadWeight.mul_left C).mul_left (∫ z, ‖μ z‖ ∂ν))
    calc ∫ z, ‖f n z‖ ∂ν ≤ ∫ z, ‖μ z‖ * (C * quadWeight n) ∂ν :=
          integral_mono (hint n).norm (hμ.norm.mul_const _) (hbd n)
      _ = (∫ z, ‖μ z‖ ∂ν) * (C * quadWeight n) := integral_mul_const _ _
  have h := hasSum_integral_of_summable_integral_norm hint hsum
  convert h using 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [hf]
  by_cases h0 : μ z = 0
  · simp [h0]
  rw [tsum_mul_left]
  congr 1
  have hinv := hasSum_torusCoeff_complex (hF z h0) hc (hs z h0)
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hdec z h0)
      (summable_quadWeight.mul_left C)) (quadPt_mem (hα z h0).1 (hα z h0).2)
  simp only [torusChar_neg_quadPt, smul_eq_mul] at hinv
  exact hinv.tsum_eq.symm

/-- **The resummation over pairs of outer frequencies** `(p, q)`: `hasSum_resum` reindexed by
`quadIdx`. -/
theorem hasSum_resum_pair {μ : Z → ℂ} (hμ : Integrable μ ν) {α : Z → ℝ × ℝ}
    (hαm : AEStronglyMeasurable α ν)
    (hα : ∀ z, μ z ≠ 0 → |(α z).1| < 2 ∧ |(α z).2| < 2)
    {F : Z → (Fin 4 → ℝ) → ℂ} (hF : ∀ z, μ z ≠ 0 → Continuous (F z)) {c : ℝ} (hc : c < 2)
    (hs : ∀ z, μ z ≠ 0 → Function.support (F z) ⊆ cBox 4 c) {C : ℝ}
    (hdec : ∀ z, μ z ≠ 0 → ∀ n, ‖torusCoeff (F z) n‖ ≤ C * quadWeight n)
    (hmeas : ∀ n, AEStronglyMeasurable (fun z => torusCoeff (F z) n) ν) :
    HasSum (fun pq : (ℤ × ℤ) × (ℤ × ℤ) => ∫ z, μ z *
        (offsetChar (pq.1 + pq.2) (α z) * torusCoeff (F z) (quadIdx.symm pq)) ∂ν)
      (∫ z, μ z * F z (quadPt (α z) (α z)) ∂ν) := by
  rw [← quadIdx.hasSum_iff]
  convert hasSum_resum hμ hαm hα hF hc hs hdec hmeas using 1
  funext n
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

end StatMech.Ising.Scaling.Law.SepBlock
