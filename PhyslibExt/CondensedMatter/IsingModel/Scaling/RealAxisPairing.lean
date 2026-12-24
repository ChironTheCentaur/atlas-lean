/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.OddOrderVectors
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TorusInversion
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The Real-Axis Identity of Eq. `(one)` (piece 2d-5E)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:odd`: "For real `|z| < a₀`, translate the whole configuration by the planar
vector `hA` and average over `A` against `ρ`. Stationarity leaves the answer unchanged. [...]
Fourier-expand both of them in `A` with the cutoffs above. The central insertion for indices
`p, q` is eq. `(block)` with `n = p + q`. Indeed the two phases are evaluated at the same central
position."

This file proves the Fourier half of that sentence and reduces input (iv) of `OddOrderVectors`
(`RealAxisPairing`) to the averaged representative formula alone:

* `offsetChar p A = e^{iπ p·A/2}`, the phase of eq. `(block)` at offset `A`;
* `hasSum_offsetCoeff`: Fourier inversion on the offset torus of period four for the
  coefficients `OddOrder.offsetCoeff` (from `TorusInversion.hasSum_torusCoeff`, `k = 2`,
  transported along `(Fin 2 → ℝ) ≃ ℝ × ℝ`);
* `blockOp ρ Dp n = ∫ ρ(A) e^{iπ n·A/2} Dp(A) dA`: the eq. `(block)` operator built from a bounded
  measurable family `Dp` of central insertions at offset `A`;
* `hasSum_pairing`: for absolutely summable families `Wm, Wp`,
  `∑_{p,q} B(Wm_p, blockOp (p+q) Wp_q) = ∫ ρ(A) B(∑_p e_p(A) Wm_p, Dp(A) ∑_q e_q(A) Wp_q) dA`
  (the two phases at the same central position give the index `p + q`);
* `SlabAverage` (named input, stationarity + Lemma `slab`):
  `Q(α + x) = ∫ ρ(A) B(W⁻(A,x), Dp(A) W⁺(A,x)) dA` on the real chart;
* `realAxisPairing_of_slabAverage`: `SlabAverage` + `OffsetFourierDecay` for both sides +
  continuity and support of the cutoff products ⟹ `OddOrder.RealAxisPairing` with
  `D = blockOp ρ Dp`;
* `eq_one_of_slabAverage`: `OddOrder.eq_one_of_move` with input (iv) replaced by `SlabAverage`.

**SUPERSEDED (2026-12-24), do not wire:** `blockOp`, `pairTerm`, `hasSum_pairing`, `SlabAverage`,
`CutoffReal`, `realAxisPairing_of_slabAverage` and `eq_one_of_slabAverage` assume a bounded
insertion `Dp(A)` at each single offset. The continuum middle label is unbounded and Qiu's bounded
action is the slab of the TRUNCATED block `B_{j,n} 1{|h² B_{j,n}| ≤ L}`, taken per block index (the
truncation is not linear, so it is not an offset average of point insertions) and removed as
`L → ∞`. The route is `TruncatedCharts.eq_one_of_truncations`. The offset Fourier inversion
(`offsetChar`, `hasSum_offsetCoeff`, `offsetCoeff_eq_torusCoeff`, `summable_offsetCoeff_of_decay`)
stays on the route.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.RealAxisPairing

open Complex Set Filter Topology MeasureTheory
open StatMech.Ising.Scaling.OddOrder StatMech.Ising.Scaling.AngleCharts
open StatMech.Ising.Scaling.TorusFourierDecay StatMech.Ising.Scaling.TorusInversion
open scoped Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### The phase of eq. `(block)` -/

/-- The phase `e^{iπ p·A/2}` at offset `A`. -/
noncomputable def offsetChar (p : ℤ × ℤ) (A : ℝ × ℝ) : ℂ :=
  Complex.exp ((π * I / 2) * ((p.1 : ℂ) * A.1 + (p.2 : ℂ) * A.2))

theorem norm_offsetChar (p : ℤ × ℤ) (A : ℝ × ℝ) : ‖offsetChar p A‖ = 1 := by
  rw [offsetChar, Complex.norm_exp]
  have : ((π * I / 2) * ((p.1 : ℂ) * A.1 + (p.2 : ℂ) * A.2)).re = 0 := by
    simp [mul_re, ofReal_re, ofReal_im, intCast_re, intCast_im]
  rw [this, Real.exp_zero]

theorem offsetChar_add (p q : ℤ × ℤ) (A : ℝ × ℝ) :
    offsetChar p A * offsetChar q A = offsetChar (p + q) A := by
  rw [offsetChar, offsetChar, offsetChar, ← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring

theorem continuous_offsetChar (p : ℤ × ℤ) : Continuous (offsetChar p) := by
  unfold offsetChar
  fun_prop

/-! ### Fourier inversion on the offset torus -/

/-- The coordinate change `(Fin 2 → ℝ) → ℝ × ℝ`. -/
noncomputable def toPair (x : Fin 2 → ℝ) : ℝ × ℝ := (x 0, x 1)

/-- The index change `(Fin 2 → ℤ) ≃ ℤ × ℤ`. -/
def idxEquiv : (Fin 2 → ℤ) ≃ ℤ × ℤ := finTwoArrowEquiv ℤ

theorem idxEquiv_fst (n : Fin 2 → ℤ) : (idxEquiv n).1 = n 0 := rfl

theorem idxEquiv_snd (n : Fin 2 → ℤ) : (idxEquiv n).2 = n 1 := rfl

theorem torusChar_eq (n : Fin 2 → ℤ) (x : Fin 2 → ℝ) :
    torusChar n x = Complex.exp (-(π * I / 2) *
      (((idxEquiv n).1 : ℂ) * (toPair x).1 + ((idxEquiv n).2 : ℂ) * (toPair x).2)) := by
  rw [torusChar]
  congr 1
  simp only [Fin.sum_univ_two, idxEquiv_fst, idxEquiv_snd, toPair]
  push_cast
  ring

theorem torusChar_neg_eq (n : Fin 2 → ℤ) (x : Fin 2 → ℝ) :
    torusChar (-n) x = offsetChar (idxEquiv n) (toPair x) := by
  rw [torusChar, offsetChar]
  congr 1
  simp only [Fin.sum_univ_two, idxEquiv_fst, idxEquiv_snd, toPair, Pi.neg_apply]
  push_cast
  ring

omit [CompleteSpace H] in
/-- The offset coefficients are the torus coefficients of the transported function. -/
theorem offsetCoeff_eq_torusCoeff {χ : ℝ × ℝ → ℝ} {W : ℝ × ℝ → ℂ → H} {z : ℂ} {c : ℝ}
    (hc : c < 2)
    (hs : Function.support (fun A => (χ A : ℂ) • W A z) ⊆ Icc (-c) c ×ˢ Icc (-c) c)
    (n : Fin 2 → ℤ) :
    offsetCoeff χ W (idxEquiv n) z =
      torusCoeff (fun x => (χ (toPair x) : ℂ) • W (toPair x) z) n := by
  set G : ℝ × ℝ → H := fun A => (χ A : ℂ) • W A z
  have hset : ∫ A in Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2,
      Complex.exp (-(π * I / 2) * (((idxEquiv n).1 : ℂ) * A.1 + ((idxEquiv n).2 : ℂ) * A.2)) •
        G A =
      ∫ A, Complex.exp (-(π * I / 2) *
        (((idxEquiv n).1 : ℂ) * A.1 + ((idxEquiv n).2 : ℂ) * A.2)) • G A := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun A hA => ?_
    have : G A = 0 := by
      by_contra h
      apply hA
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hs h
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    simp [this]
  have hmp := (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  have htr : ∫ x : Fin 2 → ℝ, torusChar n x • G (toPair x) =
      ∫ A, Complex.exp (-(π * I / 2) *
        (((idxEquiv n).1 : ℂ) * A.1 + ((idxEquiv n).2 : ℂ) * A.2)) • G A := by
    simp_rw [torusChar_eq]
    exact hmp.integral_comp'
      (fun A => Complex.exp (-(π * I / 2) *
        (((idxEquiv n).1 : ℂ) * A.1 + ((idxEquiv n).2 : ℂ) * A.2)) • G A)
  rw [offsetCoeff, torusCoeff]
  change ((1 : ℂ) / 16) • (∫ A in Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2, _ • G A) = _
  rw [hset, ← htr, ← Complex.coe_smul]
  norm_num
  rfl

/-- **Fourier inversion in the offset** (period four, normalized Haar measure): a continuous
cutoff product `χ(A) W(A,z)` vanishing off `[-c,c]²`, `c < 2`, with absolutely summable
coefficients is the sum of its Fourier series at every `A ∈ (-2,2)²`. -/
theorem hasSum_offsetCoeff {χ : ℝ × ℝ → ℝ} {W : ℝ × ℝ → ℂ → H} {z : ℂ} {c : ℝ} (hc : c < 2)
    (hcont : Continuous fun A => (χ A : ℂ) • W A z)
    (hs : Function.support (fun A => (χ A : ℂ) • W A z) ⊆ Icc (-c) c ×ˢ Icc (-c) c)
    (hsum : Summable fun p => ‖offsetCoeff χ W p z‖) {A : ℝ × ℝ} (hA1 : |A.1| < 2)
    (hA2 : |A.2| < 2) :
    HasSum (fun p => offsetChar p A • offsetCoeff χ W p z) ((χ A : ℂ) • W A z) := by
  set F : (Fin 2 → ℝ) → H := fun x => (χ (toPair x) : ℂ) • W (toPair x) z
  have hFc : Continuous F := hcont.comp (by unfold toPair; fun_prop)
  have hFs : Function.support F ⊆ cBox 2 c := by
    intro x hx
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hs hx
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp_all [toPair]
  have hFsum : Summable fun n => ‖torusCoeff F n‖ := by
    have := (idxEquiv.summable_iff (f := fun p => ‖offsetCoeff χ W p z‖)).2 hsum
    refine this.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [offsetCoeff_eq_torusCoeff hc hs n]
  let x : Fin 2 → ℝ := ![A.1, A.2]
  have hx : ∀ i, |x i| < 2 := by
    intro i; fin_cases i <;> simpa [x]
  have h := hasSum_torusCoeff hFc hc hFs hFsum hx
  have hxA : toPair x = A := by simp [toPair, x]
  have hFx : F x = (χ A : ℂ) • W A z := by simp only [F, hxA]
  rw [hFx] at h
  rw [← idxEquiv.hasSum_iff]
  refine h.congr_fun fun n => ?_
  simp only [Function.comp_apply]
  rw [torusChar_neg_eq, hxA, offsetCoeff_eq_torusCoeff hc hs n]

/-! ### The block operators and the diagonal pairing -/

/-- SUPERSEDED, not on the route (see the module note).
**The eq. `(block)` operator** at index `n`: the central insertion `Dp(A)` at offset `A`,
averaged against `ρ` with the phase `e^{iπ n·A/2}` (Bochner integral in `H →L[ℂ] H`). -/
noncomputable def blockOp (ρ : ℝ × ℝ → ℝ) (Dp : ℝ × ℝ → H →L[ℂ] H) (n : ℤ × ℤ) : H →L[ℂ] H :=
  ∫ A, ((ρ A : ℂ) * offsetChar n A) • Dp A

/-- The integrand of the pairing at indices `(p,q)`. -/
noncomputable def pairTerm (B : H →L[ℂ] H →L[ℂ] ℂ) (ρ : ℝ × ℝ → ℝ) (Dp : ℝ × ℝ → H →L[ℂ] H)
    (Wm Wp : ℤ × ℤ → H) (pq : (ℤ × ℤ) × (ℤ × ℤ)) (A : ℝ × ℝ) : ℂ :=
  B (Wm pq.1) ((((ρ A : ℂ) * offsetChar (pq.1 + pq.2) A) • Dp A) (Wp pq.2))

theorem norm_pairTerm_le (B : H →L[ℂ] H →L[ℂ] ℂ) (ρ : ℝ × ℝ → ℝ) {Dp : ℝ × ℝ → H →L[ℂ] H}
    {K : ℝ} (hK : ∀ A, ‖Dp A‖ ≤ K) (Wm Wp : ℤ × ℤ → H) (pq : (ℤ × ℤ) × (ℤ × ℤ))
    (A : ℝ × ℝ) :
    ‖pairTerm B ρ Dp Wm Wp pq A‖ ≤ ‖B‖ * K * (‖Wm pq.1‖ * ‖Wp pq.2‖) * |ρ A| := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK A)
  unfold pairTerm
  calc _ ≤ ‖B‖ * ‖Wm pq.1‖ * ‖(((ρ A : ℂ) * offsetChar (pq.1 + pq.2) A) • Dp A) (Wp pq.2)‖ :=
        B.le_opNorm₂ _ _
    _ ≤ ‖B‖ * ‖Wm pq.1‖ * (|ρ A| * K * ‖Wp pq.2‖) := by
        gcongr
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [norm_smul, norm_mul, norm_offsetChar, Complex.norm_real, Real.norm_eq_abs, mul_one]
        gcongr
        exact hK A
    _ = _ := by ring

/-- SUPERSEDED, not on the route (see the module note).
**The diagonal pairing** (Qiu: "the central insertion for indices `p, q` is eq. `(block)`
with `n = p + q`; indeed the two phases are evaluated at the same central position"). For
absolutely summable Fourier families `Wm, Wp`, an integrable weight `ρ` and a bounded
strongly measurable family `Dp` of central insertions, the paired sum converges absolutely to the
`ρ`-average of the pairing of the two Fourier series. -/
theorem hasSum_pairing (B : H →L[ℂ] H →L[ℂ] ℂ) {ρ : ℝ × ℝ → ℝ} (hρ : Integrable ρ)
    {Dp : ℝ × ℝ → H →L[ℂ] H} (hDm : AEStronglyMeasurable Dp) {K : ℝ} (hK : ∀ A, ‖Dp A‖ ≤ K)
    {Wm Wp : ℤ × ℤ → H} (hm : Summable fun p => ‖Wm p‖) (hp : Summable fun q => ‖Wp q‖) :
    HasSum (fun pq : (ℤ × ℤ) × (ℤ × ℤ) => B (Wm pq.1) (blockOp ρ Dp (pq.1 + pq.2) (Wp pq.2)))
      (∫ A, (ρ A : ℂ) * B (∑' p, offsetChar p A • Wm p) (Dp A (∑' q, offsetChar q A • Wp q))) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hprod : Summable fun pq : (ℤ × ℤ) × (ℤ × ℤ) => ‖Wm pq.1‖ * ‖Wp pq.2‖ :=
    hm.mul_of_nonneg hp (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  -- each coefficient family is integrable in the operator norm
  have hcoefInt : ∀ n : ℤ × ℤ, Integrable fun A => ((ρ A : ℂ) * offsetChar n A) • Dp A := by
    intro n
    have hc : Integrable fun A => (ρ A : ℂ) * offsetChar n A := by
      have h1 : Integrable fun A => (ρ A : ℂ) := hρ.ofReal
      refine h1.mul_bdd (c := 1) (continuous_offsetChar n).aestronglyMeasurable ?_
      exact Eventually.of_forall fun A => (norm_offsetChar n A).le
    exact hc.smul_of_top_left (memLp_top_of_bound hDm K (Eventually.of_forall hK))
  -- each term is integrable and integrates to the block pairing
  have hterm : ∀ pq, Integrable (pairTerm B ρ Dp Wm Wp pq) := by
    intro pq
    have hL : Integrable fun A => (((ρ A : ℂ) * offsetChar (pq.1 + pq.2) A) • Dp A) (Wp pq.2) :=
      (ContinuousLinearMap.apply ℂ H (Wp pq.2)).integrable_comp (hcoefInt _)
    exact (B (Wm pq.1)).integrable_comp hL
  have hint : ∀ pq, ∫ A, pairTerm B ρ Dp Wm Wp pq A =
      B (Wm pq.1) (blockOp ρ Dp (pq.1 + pq.2) (Wp pq.2)) := by
    intro pq
    unfold pairTerm blockOp
    have hL : Integrable fun A => (((ρ A : ℂ) * offsetChar (pq.1 + pq.2) A) • Dp A) (Wp pq.2) :=
      (ContinuousLinearMap.apply ℂ H (Wp pq.2)).integrable_comp (hcoefInt _)
    rw [ContinuousLinearMap.integral_apply (hcoefInt _), ← (B (Wm pq.1)).integral_comp_comm hL]
  -- the norms of the terms are summable after integration
  have hnorm : Summable fun pq => ∫ A, ‖pairTerm B ρ Dp Wm Wp pq A‖ := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun pq => ?_) ((hprod.mul_left (‖B‖ * K)).mul_right (∫ A, |ρ A|))
    calc ∫ A, ‖pairTerm B ρ Dp Wm Wp pq A‖
        ≤ ∫ A, ‖B‖ * K * (‖Wm pq.1‖ * ‖Wp pq.2‖) * |ρ A| :=
          integral_mono (hterm pq).norm (hρ.abs.const_mul _)
            (fun A => norm_pairTerm_le B ρ hK Wm Wp pq A)
      _ = ‖B‖ * K * (‖Wm pq.1‖ * ‖Wp pq.2‖) * ∫ A, |ρ A| := integral_const_mul _ _
      _ = _ := by ring
  have hswap := integral_tsum_of_summable_integral_norm hterm hnorm
  -- pointwise, the double sum is the pairing of the two Fourier series
  have hpt : ∀ A, ∑' pq, pairTerm B ρ Dp Wm Wp pq A =
      (ρ A : ℂ) * B (∑' p, offsetChar p A • Wm p) (Dp A (∑' q, offsetChar q A • Wp q)) := by
    intro A
    have hsm : Summable fun p => offsetChar p A • Wm p :=
      Summable.of_norm (by simpa [norm_smul, norm_offsetChar] using hm)
    have hsp : Summable fun q => offsetChar q A • Wp q :=
      Summable.of_norm (by simpa [norm_smul, norm_offsetChar] using hp)
    have hfib : ∀ pq, pairTerm B ρ Dp Wm Wp pq A =
        (ρ A : ℂ) * B (offsetChar pq.1 A • Wm pq.1) (Dp A (offsetChar pq.2 A • Wp pq.2)) := by
      intro pq
      simp only [pairTerm, smul_apply, map_smul, ← offsetChar_add,
        smul_eq_mul]
      ring
    have hsum2 : Summable fun pq => pairTerm B ρ Dp Wm Wp pq A :=
      Summable.of_norm_bounded ((hprod.mul_left (‖B‖ * K)).mul_right |ρ A|)
        (fun pq => norm_pairTerm_le B ρ hK Wm Wp pq A)
    rw [hsum2.tsum_prod]
    simp_rw [hfib]
    have hinner : ∀ p, ∑' q, (ρ A : ℂ) * B (offsetChar p A • Wm p)
        (Dp A (offsetChar q A • Wp q)) =
        (ρ A : ℂ) * B (offsetChar p A • Wm p) (Dp A (∑' q, offsetChar q A • Wp q)) := by
      intro p
      rw [tsum_mul_left]
      congr 1
      rw [← (B (offsetChar p A • Wm p)).map_tsum ((Dp A).summable hsp), (Dp A).map_tsum hsp]
    simp_rw [hinner]
    rw [tsum_mul_left]
    congr 1
    have := (B.flip (Dp A (∑' q, offsetChar q A • Wp q))).map_tsum hsm
    simp only [ContinuousLinearMap.flip_apply] at this
    exact this.symm
  have hsI : Summable fun pq => ∫ A, pairTerm B ρ Dp Wm Wp pq A :=
    Summable.of_norm_bounded hnorm (fun pq => norm_integral_le_integral_norm _)
  have hfin := hsI.hasSum
  rw [hswap, integral_congr_ae (Eventually.of_forall hpt)] at hfin
  simp_rw [hint] at hfin
  exact hfin

/-! ### Input (iv) from the averaged representative formula -/

/-- SUPERSEDED, not on the route (see the module note).
**Named input: stationarity + the representative formula of Lemma `slab`** (Qiu `sec:odd`:
"translate the whole configuration by the planar vector `hA` and average over `A` against `ρ`.
Stationarity leaves the answer unchanged. The left and right vectors at the slab edges are exactly
eq. `(move)`"). On the real chart the moment is the `ρ`-average over the offset of the pairing of
the two outer vectors across the central insertion at that offset. -/
def SlabAverage (Q : ℝ → ℂ) (α : ℝ) (B : H →L[ℂ] H →L[ℂ] ℂ) (ρ : ℝ × ℝ → ℝ)
    (Dp : ℝ × ℝ → H →L[ℂ] H) (Wm Wp : ℝ × ℝ → ℂ → H) (a₀ : ℝ) : Prop :=
  ∀ x ∈ Ioo (-a₀) a₀, Q (α + x) = ∫ A, (ρ A : ℂ) * B (Wm A x) (Dp A (Wp A x))

/-- Regularity of a cutoff product on the real chart: continuous in the offset and vanishing off
`[-c,c]²` (Qiu: "a smooth cutoff that equals one on `supp ρ`", "periodicity four, extending by
zero"). -/
def CutoffReal (χ : ℝ × ℝ → ℝ) (W : ℝ × ℝ → ℂ → H) (c a₀ : ℝ) : Prop :=
  ∀ x ∈ Ioo (-a₀) a₀, Continuous (fun A => (χ A : ℂ) • W A x) ∧
    Function.support (fun A => (χ A : ℂ) • W A x) ⊆ Icc (-c) c ×ˢ Icc (-c) c

omit [CompleteSpace H] in
/-- Absolute summability of the offset coefficients on the real chart, from input (ii). -/
theorem summable_offsetCoeff_of_decay {χ : ℝ × ℝ → ℝ} {W : ℝ × ℝ → ℂ → H} {a Y C : ℝ}
    (hd : OffsetFourierDecay χ W a Y C) (hY : 0 ≤ Y) {x : ℝ} (hx : |x| ≤ a) :
    Summable fun p => ‖offsetCoeff χ W p x‖ := by
  have hb : ∀ p, ‖offsetCoeff χ W p x‖ ≤ C * ((1 + (|(p.1 : ℝ)| + |(p.2 : ℝ)|)) ^ 4)⁻¹ :=
    fun p => (hd p).2 x (by simpa using hx) (by simpa using hY)
  have hC : 0 ≤ C := by
    have := hb 0
    simp only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero, abs_zero, add_zero, one_pow,
      inv_one, mul_one] at this
    exact (norm_nonneg _).trans this
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => (hb p).trans ?_)
    (summable_fourierWeight.mul_left C)
  exact mul_le_mul_of_nonneg_left (inv_pow_four_le_fourierWeight p) hC

/-- SUPERSEDED, not on the route (see the module note).
**Input (iv) of eq. `(one)`** (`OddOrder.RealAxisPairing`) from the averaged representative
formula: with `D = blockOp ρ Dp` (eq. `(block)`, `n = p + q`), Fourier inversion in the offset on
both sides and the diagonal pairing `hasSum_pairing`. -/
theorem realAxisPairing_of_slabAverage {Q : ℝ → ℂ} {α : ℝ} (B : H →L[ℂ] H →L[ℂ] ℂ)
    {ρ : ℝ × ℝ → ℝ} (hρ : Integrable ρ) (hρs : ∀ A, ρ A ≠ 0 → |A.1| < 2 ∧ |A.2| < 2)
    {χ : ℝ × ℝ → ℝ} (hχ : ∀ A, ρ A ≠ 0 → χ A = 1)
    {Dp : ℝ × ℝ → H →L[ℂ] H} (hDm : AEStronglyMeasurable Dp) {K : ℝ} (hK : ∀ A, ‖Dp A‖ ≤ K)
    {Wm Wp : ℝ × ℝ → ℂ → H} {a₀ a Y Cm Cp c : ℝ} (hc : c < 2) (ha₀ : a₀ ≤ a) (hY : 0 ≤ Y)
    (hcm : CutoffReal χ Wm c a₀) (hcp : CutoffReal χ Wp c a₀)
    (hdm : OffsetFourierDecay χ Wm a Y Cm) (hdp : OffsetFourierDecay χ Wp a Y Cp)
    (hav : SlabAverage Q α B ρ Dp Wm Wp a₀) :
    RealAxisPairing Q α B (blockOp ρ Dp) (offsetCoeff χ Wm) (offsetCoeff χ Wp) a₀ := by
  intro x hx
  have hxa : |x| ≤ a := (abs_lt.2 ⟨hx.1, hx.2⟩).le.trans ha₀
  have hsm := summable_offsetCoeff_of_decay hdm hY hxa
  have hsp := summable_offsetCoeff_of_decay hdp hY hxa
  rw [(hasSum_pairing B hρ hDm hK hsm hsp).tsum_eq, hav x hx]
  refine integral_congr_ae (Eventually.of_forall fun A => ?_)
  by_cases h0 : ρ A = 0
  · simp [h0]
  obtain ⟨h1, h2⟩ := hρs A h0
  have hinv : ∀ {W : ℝ × ℝ → ℂ → H}, CutoffReal χ W c a₀ →
      Summable (fun p => ‖offsetCoeff χ W p x‖) →
      ∑' p, offsetChar p A • offsetCoeff χ W p x = W A x := by
    intro W hcW hsW
    rw [(hasSum_offsetCoeff hc (hcW x hx).1 (hcW x hx).2 hsW h1 h2).tsum_eq, hχ A h0]
    simp
  simp only
  rw [hinv hcm hsm, hinv hcp hsp]

/-- SUPERSEDED, not on the route (see the module note).
**Eq. `(one)` with input (iv) discharged** (Qiu `sec:odd`): `OddOrder.eq_one_of_move` with the
slab actions `D α k = blockOp ρ (Dp α k)` of eq. `(block)` and the real-axis identity replaced by
the averaged representative formula `SlabAverage` (stationarity + Lemma `slab`), given the cutoff
regularity `CutoffReal` of both outer families. -/
theorem eq_one_of_slabAverage {Q : ℝ → ℂ} {μ a₀ K₀ : ℝ} (hμ : 0 < μ) (ha₀ : π / 8 < a₀)
    (ha₀μ : a₀ ≤ π / (2 * μ)) (hK : 1 ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ))))
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k) (hY₀ : Tendsto Y₀ atTop atTop)
    {N : ℕ → ℕ} (hN : ∀ k, K₀ * Real.exp (μ * Y₀ k) ≤ N k)
    {cs C : ℝ} (hcs : 0 < cs) (hC : 0 < C) {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    (hlog : Tendsto (fun k => Real.log (a k) / Y₀ k) atTop (𝓝 0)) {Cm C₀ C₁ : ℝ} (hCm : 0 < Cm)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (S : H →L[ℂ] H) (U : ℝ → H →L[ℂ] H) (Vm Vp : ℝ → ℂ → H) (χ : ℝ × ℝ → ℝ)
    (B : ℝ → H →L[ℂ] H →L[ℂ] ℂ) (hB : ∀ α, ‖B α‖ ≤ 1)
    {ρ : ℝ × ℝ → ℝ} (hρ : Integrable ρ) (hρs : ∀ A, ρ A ≠ 0 → |A.1| < 2 ∧ |A.2| < 2)
    (hχ : ∀ A, ρ A ≠ 0 → χ A = 1) {c : ℝ} (hc : c < 2)
    (Dp : ℝ → ℕ → ℝ × ℝ → H →L[ℂ] H) (hDm : ∀ α k, AEStronglyMeasurable (Dp α k))
    {Kd : ℝ} (hKd : ∀ α k A, ‖Dp α k A‖ ≤ Kd)
    (hdm : ∀ α k, OffsetFourierDecay χ (moveL S U (Vm α) (cs * Real.exp (-(μ * Y₀ k))))
      (π / (2 * μ)) (Y₀ k) Cm)
    (hdp : ∀ α k, OffsetFourierDecay χ (moveR S U (Vp α) (cs * Real.exp (-(μ * Y₀ k))))
      (π / (2 * μ)) (Y₀ k) C₀)
    (hcm : ∀ α k, CutoffReal χ (moveL S U (Vm α) (cs * Real.exp (-(μ * Y₀ k)))) c a₀)
    (hcp : ∀ α k, CutoffReal χ (moveR S U (Vp α) (cs * Real.exp (-(μ * Y₀ k)))) c a₀)
    (hcost : ∀ α k, CostRealInput (blockOp ρ (Dp α k))
      (offsetCoeff χ (moveR S U (Vp α) (cs * Real.exp (-(μ * Y₀ k))))) (π / (2 * μ)) (N k)
      (C * (cs * Real.exp (-(μ * Y₀ k))) ^ (-2 : ℤ) * a k) C₁)
    (hav : ∀ α ∈ frames, ∀ k, SlabAverage Q α (B α) ρ (Dp α k)
      (moveL S U (Vm α) (cs * Real.exp (-(μ * Y₀ k))))
      (moveR S U (Vp α) (cs * Real.exp (-(μ * Y₀ k)))) a₀) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y₀ k - 2 →
        ‖F θ‖ ≤ Real.exp ((2 * μ + ε k) * (Y₀ k - 2)) :=
  eq_one_of_move hμ ha₀ ha₀μ hK hY₀2 hY₀ hN hcs hC ha hlog hCm hC₀ hC₁ S U Vm Vp χ B hB
    (fun α k => blockOp ρ (Dp α k)) hdm hdp hcost
    (fun α hα k => realAxisPairing_of_slabAverage (B α) hρ hρs hχ (hDm α k) (hKd α k) hc ha₀μ
      (by linarith [hY₀2 k]) (hcm α k) (hcp α k) (hdm α k) (hdp α k) (hav α hα k))

end StatMech.Ising.Scaling.RealAxisPairing
