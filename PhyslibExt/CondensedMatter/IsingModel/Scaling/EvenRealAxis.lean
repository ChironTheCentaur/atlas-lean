/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.BlockInputs
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RealAxisPairing
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Real-Axis Identity of Eq. `(two)` (Qiu, piece 2d-6h)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, Section `sec:two`: "Let `S(A,B,A',B')` denote the scalar separated moment with central
positions `hA'` and `(t,v)+hB'` [...] Fourier inversion in the first two variables thus converges
absolutely and uniformly, including on the diagonal. It gives
`∫ S(A',B',A',B') dν(A') dν(B') = ∑_{a,b} T̂_{a,b}(a,b)`. [...] The bilinear pairing gives
`i + p = a` and `j + q = b`, proving `(contraction)` after summation." and "For each chart sum over
all dyadic `R` before changing charts. [...] The partition of unity gives the same `Q_g` on real
overlaps after summation."

This file proves the Fourier half of that paragraph, with two offsets `A, B` and the kernel
`K(A,B)` between them, and reduces the hypothesis `hreal` of `BlockInputs.eq_two_of_cost` to one
named input, the averaged two-offset representative formula summed over the dyadic scales.
* `kerChar n (A,B) = e^{iπ n·(A,B)/2}` on the offset torus `(ℝ²)²`, and
  `kerChar (p ⊕ q) (A,B) = e_p(A) e_q(B)` (`kerChar_append`).
* `hasSum_fourPairing` (the contraction rule): for absolutely summable families `u_i`, `w_j` and
  kernel coefficients `k_n`, an integrable weight `ρ` and bounded measurable central insertions
  `Dm(A)`, `Dp(B)`, with the block operators `blockOp ρ D n = ∫ ρ(A) e_n(A) D(A) dA` of
  eq. `(block)`:
  `∑_{i,j,p,q} 𝓑(Dm_{i+p} u_i, k_{p⊕q} Dp_{j+q} w_j)
     = ∫∫ ρ(A) ρ(B) 𝓑(Dm(A) ∑_i e_i(A) u_i, (∑_n kerChar_n k_n)(Dp(B) ∑_j e_j(B) w_j))`.
* `kernelInversion_of_torus`: torus coefficients of a continuous kernel supported in `[-c,c]⁴`,
  `c < 2`, with summable norms, resum to the kernel at every point of `(-2,2)⁴`.
* `EvenSlabAverage` (named input: stationarity, the change of variables `(correction)`,
  Lemma `slab` and the dyadic partition of unity): on the real chart
  `Q_g(α + x) = ∑_R ∫_{R/4}^{3R} ∫∫ ρ(A) ρ(B) 𝓑(Dm_R(A) W⁻_R(A,x), K_R(A,B;x,v) Dp_R(B) W⁺_R(B,x))`.
* `hreal_of_evenSlabAverage`: `EvenSlabAverage` + `OffsetFourierDecay` and `CutoffReal` for both
  outer families + the kernel resummation ⟹ the real-axis identity in the form of
  `BlockInputs.eq_two_of_cost`, with `D = blockOp ρ Dm`.
* `eq_two_of_evenSlabAverage` (headline): eq. `(two)` with the real-axis identity replaced by
  `EvenSlabAverage`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.EvenRealAxis

open Complex Set Filter Topology MeasureTheory
open StatMech.Ising.Scaling.KernelSum StatMech.Ising.Scaling.BlockCost
open StatMech.Ising.Scaling.BlockInputs StatMech.Ising.Scaling.SlabCost
open StatMech.Ising.Scaling.TorusFourierDecay StatMech.Ising.Scaling.TorusInversion
open StatMech.Ising.Scaling.OddOrder
open StatMech.Ising.Scaling.RealAxisPairing (offsetChar norm_offsetChar offsetChar_add
  continuous_offsetChar blockOp idxEquiv CutoffReal hasSum_offsetCoeff
  summable_offsetCoeff_of_decay)
open scoped Real

/-! ### The phase of the kernel -/

/-- A pair of offsets as a point of `ℝ⁴`. -/
noncomputable def toFin4 (P : (ℝ × ℝ) × (ℝ × ℝ)) : Fin 4 → ℝ := ![P.1.1, P.1.2, P.2.1, P.2.2]

/-- The phase `e^{iπ n·(A,B)/2}` of the kernel coefficient `K_n` at the offsets `(A,B)`. -/
noncomputable def kerChar (n : Fin 4 → ℤ) (P : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  torusChar (-n) (toFin4 P)

theorem norm_kerChar (n : Fin 4 → ℤ) (P : (ℝ × ℝ) × (ℝ × ℝ)) : ‖kerChar n P‖ = 1 :=
  norm_torusChar _ _

theorem idxEquiv_add (m n : Fin 2 → ℤ) : idxEquiv (m + n) = idxEquiv m + idxEquiv n := rfl

/-- The kernel phase of `p ⊕ q` splits into the phases of `p` at `A` and `q` at `B`. -/
theorem kerChar_append (p q : Fin 2 → ℤ) (P : (ℝ × ℝ) × (ℝ × ℝ)) :
    kerChar (Fin.append p q) P = offsetChar (idxEquiv p) P.1 * offsetChar (idxEquiv q) P.2 := by
  rw [kerChar, torusChar, offsetChar, offsetChar, ← Complex.exp_add]
  congr 1
  simp only [Fin.sum_univ_four, toFin4, Pi.neg_apply, idxEquiv, finTwoArrowEquiv]
  simp [Fin.append, Fin.addCases, Fin.castLT, Fin.subNat]
  ring

/-! ### The block operators -/

section Block

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem integrable_coef {ρ : ℝ × ℝ → ℝ} (hρ : Integrable ρ) {D : ℝ × ℝ → H →L[ℂ] H}
    (hD : AEStronglyMeasurable D) {Kd : ℝ} (hK : ∀ A, ‖D A‖ ≤ Kd) (n : ℤ × ℤ) :
    Integrable fun A => ((ρ A : ℂ) * offsetChar n A) • D A := by
  have hc : Integrable fun A => (ρ A : ℂ) * offsetChar n A := by
    refine hρ.ofReal.mul_bdd (c := 1) (continuous_offsetChar n).aestronglyMeasurable ?_
    exact Eventually.of_forall fun A => (norm_offsetChar n A).le
  exact hc.smul_of_top_left (memLp_top_of_bound hD Kd (Eventually.of_forall hK))

omit [CompleteSpace H] in
theorem integrable_coef_apply {ρ : ℝ × ℝ → ℝ} (hρ : Integrable ρ) {D : ℝ × ℝ → H →L[ℂ] H}
    (hD : AEStronglyMeasurable D) {Kd : ℝ} (hK : ∀ A, ‖D A‖ ≤ Kd) (n : ℤ × ℤ) (v : H) :
    Integrable fun A => ((ρ A : ℂ) * offsetChar n A) • D A v :=
  (ContinuousLinearMap.apply ℂ H v).integrable_comp (integrable_coef hρ hD hK n)

omit [CompleteSpace H] in
theorem blockOp_apply {ρ : ℝ × ℝ → ℝ} (hρ : Integrable ρ) {D : ℝ × ℝ → H →L[ℂ] H}
    (hD : AEStronglyMeasurable D) {Kd : ℝ} (hK : ∀ A, ‖D A‖ ≤ Kd) (n : ℤ × ℤ) (v : H) :
    blockOp ρ D n v = ∫ A, ((ρ A : ℂ) * offsetChar n A) • D A v := by
  rw [blockOp, ContinuousLinearMap.integral_apply (integrable_coef hρ hD hK n)]
  rfl


/-! ### The contraction rule -/

/-- The four-index term `𝓑(Dm_{i+p} u_i, k_{p⊕q} Dp_{j+q} w_j)` of eq. `(contraction)`, with
`x = ((i,j),(p,q))` as in `KernelSum.Idx`. -/
noncomputable def fourTerm (B : H →L[ℂ] H →L[ℂ] ℂ) (ρ : ℝ × ℝ → ℝ) (Dm Dp : ℝ × ℝ → H →L[ℂ] H)
    (u w : (Fin 2 → ℤ) → H) (k : (Fin 4 → ℤ) → H →L[ℂ] H) (x : Idx) : ℂ :=
  B (blockOp ρ Dm (idxEquiv (x.1.1 + x.2.1)) (u x.1.1))
    (k (Fin.append x.2.1 x.2.2) (blockOp ρ Dp (idxEquiv (x.1.2 + x.2.2)) (w x.1.2)))

/-- The integrand of `fourTerm` on the two offsets. -/
noncomputable def fourIntegrand (B : H →L[ℂ] H →L[ℂ] ℂ) (ρ : ℝ × ℝ → ℝ)
    (Dm Dp : ℝ × ℝ → H →L[ℂ] H) (u w : (Fin 2 → ℤ) → H) (k : (Fin 4 → ℤ) → H →L[ℂ] H) (x : Idx)
    (P : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  ((ρ P.1 : ℂ) * ρ P.2 * (offsetChar (idxEquiv x.1.1) P.1 * offsetChar (idxEquiv x.2.1) P.1 *
    (offsetChar (idxEquiv x.2.2) P.2 * offsetChar (idxEquiv x.1.2) P.2))) *
    B (Dm P.1 (u x.1.1)) (k (Fin.append x.2.1 x.2.2) (Dp P.2 (w x.1.2)))

variable {B : H →L[ℂ] H →L[ℂ] ℂ} {ρ : ℝ × ℝ → ℝ} {Dm Dp : ℝ × ℝ → H →L[ℂ] H}
  {u w : (Fin 2 → ℤ) → H} {k : (Fin 4 → ℤ) → H →L[ℂ] H} {Kd : ℝ}

omit [CompleteSpace H] in
theorem aesm_pairing (hDm : AEStronglyMeasurable Dm) (hDp : AEStronglyMeasurable Dp)
    (L : H →L[ℂ] H) (v v' : H) :
    AEStronglyMeasurable (fun P : (ℝ × ℝ) × (ℝ × ℝ) => B (Dm P.1 v) (L (Dp P.2 v')))
      (volume.prod volume) := by
  have h1 : AEStronglyMeasurable (fun P : (ℝ × ℝ) × (ℝ × ℝ) => Dm P.1 v) (volume.prod volume) :=
    ((ContinuousLinearMap.apply ℂ H v).continuous.comp_aestronglyMeasurable hDm).comp_fst
  have h2 : AEStronglyMeasurable (fun P : (ℝ × ℝ) × (ℝ × ℝ) => L (Dp P.2 v'))
      (volume.prod volume) :=
    (L.continuous.comp_aestronglyMeasurable
      ((ContinuousLinearMap.apply ℂ H v').continuous.comp_aestronglyMeasurable hDp)).comp_snd
  exact B.continuous₂.comp_aestronglyMeasurable₂ h1 h2

omit [CompleteSpace H] in
theorem norm_pairing_le (hKm : ∀ A, ‖Dm A‖ ≤ Kd) (hKp : ∀ A, ‖Dp A‖ ≤ Kd) (L : H →L[ℂ] H)
    (v v' : H) (P : (ℝ × ℝ) × (ℝ × ℝ)) :
    ‖B (Dm P.1 v) (L (Dp P.2 v'))‖ ≤ ‖B‖ * Kd ^ 2 * (‖v‖ * ‖L‖ * ‖v'‖) := by
  have hK0 : 0 ≤ Kd := (norm_nonneg _).trans (hKm 0)
  calc ‖B (Dm P.1 v) (L (Dp P.2 v'))‖ ≤ ‖B‖ * ‖Dm P.1 v‖ * ‖L (Dp P.2 v')‖ := B.le_opNorm₂ _ _
    _ ≤ ‖B‖ * (Kd * ‖v‖) * (‖L‖ * (Kd * ‖v'‖)) := by
        gcongr
        · exact ((Dm P.1).le_opNorm v).trans (by gcongr; exact hKm _)
        · refine (L.le_opNorm _).trans ?_
          gcongr
          exact ((Dp P.2).le_opNorm v').trans (by gcongr; exact hKp _)
    _ = _ := by ring

omit [CompleteSpace H] in
theorem integrable_rho_prod (hρ : Integrable ρ) :
    Integrable (fun P : (ℝ × ℝ) × (ℝ × ℝ) => (ρ P.1 : ℂ) * ρ P.2) (volume.prod volume) :=
  hρ.ofReal.mul_prod hρ.ofReal

omit [CompleteSpace H] in
theorem norm_fourIntegrand_le (hKm : ∀ A, ‖Dm A‖ ≤ Kd) (hKp : ∀ A, ‖Dp A‖ ≤ Kd) (x : Idx)
    (P : (ℝ × ℝ) × (ℝ × ℝ)) :
    ‖fourIntegrand B ρ Dm Dp u w k x P‖ ≤
      ‖B‖ * Kd ^ 2 * (‖u x.1.1‖ * ‖k (Fin.append x.2.1 x.2.2)‖ * ‖w x.1.2‖) *
        (|ρ P.1| * |ρ P.2|) := by
  unfold fourIntegrand
  rw [norm_mul]
  simp only [norm_mul, norm_offsetChar, Complex.norm_real, Real.norm_eq_abs, mul_one]
  rw [mul_comm]
  gcongr
  exact norm_pairing_le hKm hKp _ _ _ P

omit [CompleteSpace H] in
theorem integrable_fourIntegrand (hρ : Integrable ρ) (hDm : AEStronglyMeasurable Dm)
    (hDp : AEStronglyMeasurable Dp) (hKm : ∀ A, ‖Dm A‖ ≤ Kd) (hKp : ∀ A, ‖Dp A‖ ≤ Kd)
    (x : Idx) : Integrable (fourIntegrand B ρ Dm Dp u w k x) (volume.prod volume) := by
  unfold fourIntegrand
  refine Integrable.mul_bdd ?_ (aesm_pairing hDm hDp _ _ _)
    (Eventually.of_forall fun P => norm_pairing_le hKm hKp _ _ _ P)
  refine (integrable_rho_prod hρ).mul_bdd (c := 1) ?_ (Eventually.of_forall fun P => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    have := continuous_offsetChar
    fun_prop
  · simp [norm_offsetChar]

/-- Step 1: each term is the double integral of its integrand (the two block operators are
`ρ`-averages over independent offsets). -/
theorem integral_fourIntegrand (hρ : Integrable ρ) (hDm : AEStronglyMeasurable Dm)
    (hDp : AEStronglyMeasurable Dp) (hKm : ∀ A, ‖Dm A‖ ≤ Kd) (hKp : ∀ A, ‖Dp A‖ ≤ Kd)
    (x : Idx) :
    ∫ P, fourIntegrand B ρ Dm Dp u w k x P ∂(volume.prod volume) = fourTerm B ρ Dm Dp u w k x := by
  rw [integral_prod _ (integrable_fourIntegrand hρ hDm hDp hKm hKp x)]
  unfold fourTerm
  set n := Fin.append x.2.1 x.2.2
  rw [blockOp_apply hρ hDm hKm, blockOp_apply hρ hDp hKp,
    ← (k n).integral_comp_comm (integrable_coef_apply hρ hDp hKp _ _)]
  have hflip : ∀ (F : ℝ × ℝ → H), Integrable F → ∀ y : H, B (∫ A, F A) y = ∫ A, B (F A) y :=
    fun F hF y => by
      have := ((B.flip y).integral_comp_comm hF).symm
      simpa only [ContinuousLinearMap.flip_apply] using this
  rw [hflip _ (integrable_coef_apply hρ hDm hKm _ _)]
  refine integral_congr_ae (Eventually.of_forall fun A => ?_)
  beta_reduce
  rw [← (B _).integral_comp_comm ((k n).integrable_comp (integrable_coef_apply hρ hDp hKp _ _))]
  refine integral_congr_ae (Eventually.of_forall fun B' => ?_)
  beta_reduce
  simp only [fourIntegrand, map_smul, smul_apply, smul_eq_mul, idxEquiv_add,
    ← offsetChar_add]
  ring


/-- The value of the contraction rule: the double `ρ`-average of the pairing of the three
resummed Fourier series. -/
noncomputable def fourValue (B : H →L[ℂ] H →L[ℂ] ℂ) (ρ : ℝ × ℝ → ℝ) (Dm Dp : ℝ × ℝ → H →L[ℂ] H)
    (u w : (Fin 2 → ℤ) → H) (k : (Fin 4 → ℤ) → H →L[ℂ] H) (P : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  (ρ P.1 : ℂ) * ρ P.2 * B (Dm P.1 (∑' i, offsetChar (idxEquiv i) P.1 • u i))
    ((∑' n, kerChar n P • k n) (Dp P.2 (∑' j, offsetChar (idxEquiv j) P.2 • w j)))

theorem tsum_fourIntegrand (hKm : ∀ A, ‖Dm A‖ ≤ Kd) (hKp : ∀ A, ‖Dp A‖ ≤ Kd)
    (hu : Summable fun i => ‖u i‖) (hw : Summable fun j => ‖w j‖)
    (hk : Summable fun n => ‖k n‖) (P : (ℝ × ℝ) × (ℝ × ℝ)) :
    ∑' x, fourIntegrand B ρ Dm Dp u w k x P = fourValue B ρ Dm Dp u w k P := by
  set r : ℂ := (ρ P.1 : ℂ) * ρ P.2
  set eA : (Fin 2 → ℤ) → ℂ := fun i => offsetChar (idxEquiv i) P.1
  set eB : (Fin 2 → ℤ) → ℂ := fun j => offsetChar (idxEquiv j) P.2
  have heA : ∀ i, ‖eA i‖ = 1 := fun i => norm_offsetChar _ _
  have heB : ∀ j, ‖eB j‖ = 1 := fun j => norm_offsetChar _ _
  have hsu : Summable fun i => eA i • u i := Summable.of_norm (by simpa [norm_smul, heA] using hu)
  have hsw : Summable fun j => eB j • w j := Summable.of_norm (by simpa [norm_smul, heB] using hw)
  have hsk : Summable fun n => kerChar n P • k n :=
    Summable.of_norm (by simpa [norm_smul, norm_kerChar] using hk)
  set K : H →L[ℂ] H := ∑' n, kerChar n P • k n
  have hfib : ∀ x : Idx, fourIntegrand B ρ Dm Dp u w k x P = r * B (Dm P.1 (eA x.1.1 • u x.1.1))
      ((kerChar (Fin.append x.2.1 x.2.2) P • k (Fin.append x.2.1 x.2.2))
        (Dp P.2 (eB x.1.2 • w x.1.2))) := by
    intro x
    simp only [fourIntegrand, kerChar_append, map_smul, smul_apply, smul_eq_mul, r, eA, eB]
    ring
  -- summability on `Idx`
  have hkpq : Summable fun pq : (Fin 2 → ℤ) × (Fin 2 → ℤ) => ‖k (Fin.append pq.1 pq.2)‖ :=
    (Fin.appendEquiv 2 2).summable_iff.2 hk
  have huw : Summable fun ij : (Fin 2 → ℤ) × (Fin 2 → ℤ) => ‖u ij.1‖ * ‖w ij.2‖ :=
    hu.mul_of_nonneg hw (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hc : Summable fun x : Idx =>
      ‖u x.1.1‖ * ‖k (Fin.append x.2.1 x.2.2)‖ * ‖w x.1.2‖ := by
    have := huw.mul_of_nonneg hkpq (fun _ => by positivity) (fun _ => norm_nonneg _)
    exact this.congr fun x => by ring
  have hsum : Summable fun x => fourIntegrand B ρ Dm Dp u w k x P :=
    Summable.of_norm_bounded ((hc.mul_left (‖B‖ * Kd ^ 2)).mul_right (|ρ P.1| * |ρ P.2|))
      (fun x => (norm_fourIntegrand_le hKm hKp x P).trans_eq (by ring))
  rw [hsum.tsum_prod]
  simp_rw [hfib]
  -- the kernel sum
  have hinner : ∀ ij : (Fin 2 → ℤ) × (Fin 2 → ℤ),
      ∑' pq : (Fin 2 → ℤ) × (Fin 2 → ℤ), r * B (Dm P.1 (eA (ij, pq).1.1 • u (ij, pq).1.1))
        ((kerChar (Fin.append (ij, pq).2.1 (ij, pq).2.2) P •
          k (Fin.append (ij, pq).2.1 (ij, pq).2.2)) (Dp P.2 (eB (ij, pq).1.2 • w (ij, pq).1.2))) =
      r * B (Dm P.1 (eA ij.1 • u ij.1)) (K (Dp P.2 (eB ij.2 • w ij.2))) := by
    intro ij
    rw [tsum_mul_left]
    congr 1
    set Φ : (H →L[ℂ] H) →L[ℂ] ℂ := (B (Dm P.1 (eA ij.1 • u ij.1))).comp
      (ContinuousLinearMap.apply ℂ H (Dp P.2 (eB ij.2 • w ij.2)))
    have hs : Summable fun pq : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
        kerChar (Fin.append pq.1 pq.2) P • k (Fin.append pq.1 pq.2) :=
      (Fin.appendEquiv 2 2).summable_iff.2 hsk
    have hK : ∑' pq : (Fin 2 → ℤ) × (Fin 2 → ℤ),
        kerChar (Fin.append pq.1 pq.2) P • k (Fin.append pq.1 pq.2) = K :=
      (Fin.appendEquiv 2 2).tsum_eq (fun n => kerChar n P • k n)
    have := Φ.map_tsum hs
    rw [hK] at this
    exact this.symm
  simp_rw [hinner]
  -- the two outer sums
  have hsij : Summable fun ij : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
      r * B (Dm P.1 (eA ij.1 • u ij.1)) (K (Dp P.2 (eB ij.2 • w ij.2))) := by
    refine Summable.of_norm_bounded ((huw.mul_left (‖r‖ * (‖B‖ * Kd ^ 2 * ‖K‖)))) fun ij => ?_
    rw [norm_mul]
    have := norm_pairing_le (B := B) hKm hKp K (eA ij.1 • u ij.1) (eB ij.2 • w ij.2) P
    rw [norm_smul, norm_smul, heA, heB, one_mul, one_mul] at this
    calc ‖r‖ * ‖B (Dm P.1 (eA ij.1 • u ij.1)) (K (Dp P.2 (eB ij.2 • w ij.2)))‖
        ≤ ‖r‖ * (‖B‖ * Kd ^ 2 * (‖u ij.1‖ * ‖K‖ * ‖w ij.2‖)) := by gcongr
      _ = _ := by ring
  rw [hsij.tsum_prod]
  have hj : ∀ i, ∑' j, r * B (Dm P.1 (eA i • u i)) (K (Dp P.2 (eB j • w j))) =
      r * B (Dm P.1 (eA i • u i)) (K (Dp P.2 (∑' j, eB j • w j))) := by
    intro i
    rw [tsum_mul_left]
    congr 1
    exact (((B (Dm P.1 (eA i • u i))).comp (K.comp (Dp P.2))).map_tsum hsw).symm
  simp only
  simp_rw [hj]
  rw [tsum_mul_left]
  unfold fourValue
  congr 1
  have := ((B.flip (K (Dp P.2 (∑' j, eB j • w j)))).comp (Dm P.1)).map_tsum hsu
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] using this.symm


/-- **The contraction rule** (Qiu `sec:two`, eq. `(contraction)` after summation): for absolutely
summable families `u_i`, `w_j` (the offset coefficients of the outer vectors) and `k_n` (the kernel
coefficients), an integrable weight `ρ` and bounded strongly measurable central insertions
`Dm(A)`, `Dp(B)`, the four-index sum `∑_{i,j,p,q} 𝓑(Dm_{i+p} u_i, k_{p⊕q} Dp_{j+q} w_j)` with the
block operators of eq. `(block)` converges absolutely to the double `ρ`-average of the pairing of
the three resummed Fourier series ("the bilinear pairing gives `i + p = a` and `j + q = b`"). -/
theorem hasSum_fourPairing (hρ : Integrable ρ) (hDm : AEStronglyMeasurable Dm)
    (hDp : AEStronglyMeasurable Dp) (hKm : ∀ A, ‖Dm A‖ ≤ Kd) (hKp : ∀ A, ‖Dp A‖ ≤ Kd)
    (hu : Summable fun i => ‖u i‖) (hw : Summable fun j => ‖w j‖)
    (hk : Summable fun n => ‖k n‖) :
    HasSum (fourTerm B ρ Dm Dp u w k)
      (∫ P, fourValue B ρ Dm Dp u w k P ∂(volume.prod volume)) := by
  have hint := integrable_fourIntegrand (B := B) (u := u) (w := w) (k := k) hρ hDm hDp hKm hKp
  have hkpq : Summable fun pq : (Fin 2 → ℤ) × (Fin 2 → ℤ) => ‖k (Fin.append pq.1 pq.2)‖ :=
    (Fin.appendEquiv 2 2).summable_iff.2 hk
  have huw : Summable fun ij : (Fin 2 → ℤ) × (Fin 2 → ℤ) => ‖u ij.1‖ * ‖w ij.2‖ :=
    hu.mul_of_nonneg hw (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hc : Summable fun x : Idx =>
      ‖u x.1.1‖ * ‖k (Fin.append x.2.1 x.2.2)‖ * ‖w x.1.2‖ := by
    have := huw.mul_of_nonneg hkpq (fun _ => by positivity) (fun _ => norm_nonneg _)
    exact this.congr fun x => by ring
  have hρabs : Integrable (fun P : (ℝ × ℝ) × (ℝ × ℝ) => |ρ P.1| * |ρ P.2|)
      (volume.prod volume) := hρ.abs.mul_prod hρ.abs
  have hnorm : Summable fun x =>
      ∫ P, ‖fourIntegrand B ρ Dm Dp u w k x P‖ ∂(volume.prod volume) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun x => ?_) ((hc.mul_left (‖B‖ * Kd ^ 2)).mul_right
        (∫ P, |ρ P.1| * |ρ P.2| ∂(volume.prod volume)))
    calc ∫ P, ‖fourIntegrand B ρ Dm Dp u w k x P‖ ∂(volume.prod volume)
        ≤ ∫ P, ‖B‖ * Kd ^ 2 * (‖u x.1.1‖ * ‖k (Fin.append x.2.1 x.2.2)‖ * ‖w x.1.2‖) *
            (|ρ P.1| * |ρ P.2|) ∂(volume.prod volume) :=
          integral_mono (hint x).norm (hρabs.const_mul _)
            (fun P => norm_fourIntegrand_le hKm hKp x P)
      _ = _ := integral_const_mul _ _
  have hswap := integral_tsum_of_summable_integral_norm hint hnorm
  have hsI : Summable fun x => ∫ P, fourIntegrand B ρ Dm Dp u w k x P ∂(volume.prod volume) :=
    Summable.of_norm_bounded hnorm (fun x => norm_integral_le_integral_norm _)
  have hfin := hsI.hasSum
  rw [hswap, integral_congr_ae (Eventually.of_forall
    (tsum_fourIntegrand hKm hKp hu hw hk))] at hfin
  simp_rw [integral_fourIntegrand hρ hDm hDp hKm hKp] at hfin
  exact hfin


/-! ### Kernel resummation -/

/-- **Kernel resummation** at scale `R` on the real chart: at every real angle `x`, every `v` in the
range and every pair of offsets in the support of `ρ ⊗ ρ`, the kernel coefficients resum to the
kernel `Kf(x, v; A, B)` (Fourier inversion on the offset torus `(ℝ²)²`). -/
def KernelResum (ρ : ℝ × ℝ → ℝ) (K : (Fin 4 → ℤ) → ℂ → ℝ → H →L[ℂ] H)
    (Kf : ℝ → ℝ → (ℝ × ℝ) × (ℝ × ℝ) → H →L[ℂ] H) (R a₀ : ℝ) : Prop :=
  ∀ x ∈ Ioo (-a₀) a₀, ∀ v ∈ Icc (R / 4) (3 * R), ∀ P : (ℝ × ℝ) × (ℝ × ℝ), ρ P.1 ≠ 0 →
    ρ P.2 ≠ 0 → HasSum (fun n => kerChar n P • K n x v) (Kf x v P)

/-- **Kernel resummation from torus inversion** (`TorusInversion.hasSum_torusCoeff`, `k = 4`): if
the kernel coefficients are the torus coefficients of continuous operator-valued kernels supported
in `[-c,c]⁴`, `c < 2`, with summable norms, and `ρ` lives in `(-2,2)²`, then `KernelResum` holds
with `Kf(x, v; A, B) = F_{x,v}(A, B)`. -/
theorem kernelResum_of_torus {ρ : ℝ × ℝ → ℝ} (hρs : ∀ A, ρ A ≠ 0 → |A.1| < 2 ∧ |A.2| < 2)
    {K : (Fin 4 → ℤ) → ℂ → ℝ → H →L[ℂ] H} {F : ℝ → ℝ → (Fin 4 → ℝ) → H →L[ℂ] H} {R a₀ c : ℝ}
    (hc : c < 2) (hF : ∀ x ∈ Ioo (-a₀) a₀, ∀ v ∈ Icc (R / 4) (3 * R), Continuous (F x v) ∧
      Function.support (F x v) ⊆ cBox 4 c ∧ Summable (fun n => ‖torusCoeff (F x v) n‖) ∧
      ∀ n, K n x v = torusCoeff (F x v) n) :
    KernelResum ρ K (fun x v P => F x v (toFin4 P)) R a₀ := by
  intro x hx v hv P h1 h2
  obtain ⟨hFc, hFs, hFsum, hK⟩ := hF x hx v hv
  obtain ⟨a1, a2⟩ := hρs P.1 h1
  obtain ⟨b1, b2⟩ := hρs P.2 h2
  have hy : ∀ i, |toFin4 P i| < 2 := by
    intro i; fin_cases i <;> simpa [toFin4]
  have h := hasSum_torusCoeff hFc hc hFs hFsum hy
  simp only [kerChar, hK]
  exact h

/-! ### The real-axis identity of eq. `(two)` -/

/-- **Named input: the averaged two-offset representative, summed over the dyadic scales** (Qiu
`sec:two`: stationarity and the change of variables `(correction)` make "the real expression an
average of common translations of the desired configuration"; Lemma `slab` gives the
representatives; "the partition of unity gives the same `Q_g` on real overlaps after summation").
On the real chart `Q_g(α + x)` is the sum over `R = 2^j` of the `v`-integral over `[R/4, 3R]` of the
`ρ ⊗ ρ`-average of `𝓑(Dm_R(A) W⁻_R(A,x), K_R(x,v;A,B) Dp_R(B) W⁺_R(B,x))`. -/
def EvenSlabAverage (Q : ℝ → ℂ) (α : ℝ) (B : H →L[ℂ] H →L[ℂ] ℂ) (ρ : ℝ × ℝ → ℝ)
    (Dm Dp : ℤ → ℝ × ℝ → H →L[ℂ] H) (Wm Wp : ℤ → ℝ × ℝ → ℂ → H)
    (Kf : ℤ → ℝ → ℝ → (ℝ × ℝ) × (ℝ × ℝ) → H →L[ℂ] H) (a₀ : ℝ) : Prop :=
  ∀ x ∈ Ioo (-a₀) a₀, ∑' j : ℤ, ∫ v in Icc ((2 : ℝ) ^ j / 4) (3 * (2 : ℝ) ^ j),
    ∫ P, (ρ P.1 : ℂ) * ρ P.2 * B (Dm j P.1 (Wm j P.1 x)) (Kf j x v P (Dp j P.2 (Wp j P.2 x)))
      ∂(volume.prod volume) = Q (α + x)

theorem toPair_eq_idxEquiv (m : Fin 2 → ℤ) : toPair m = idxEquiv m := rfl

/-- Resummation of one outer family on the support of `ρ`. -/
theorem tsum_offsetCoeff_eq {ρ : ℝ × ℝ → ℝ} (hρs : ∀ A, ρ A ≠ 0 → |A.1| < 2 ∧ |A.2| < 2)
    {χ : ℝ × ℝ → ℝ} (hχ : ∀ A, ρ A ≠ 0 → χ A = 1) {W : ℝ × ℝ → ℂ → H} {c a₀ : ℝ}
    (hc : c < 2) (hcW : CutoffReal χ W c a₀) {x : ℝ} (hx : x ∈ Ioo (-a₀) a₀)
    (hs : Summable fun p => ‖offsetCoeff χ W p x‖) {A : ℝ × ℝ} (hA : ρ A ≠ 0) :
    ∑' i : Fin 2 → ℤ, offsetChar (idxEquiv i) A • offsetCoeff χ W (toPair i) x = W A x := by
  obtain ⟨h1, h2⟩ := hρs A hA
  have := idxEquiv.tsum_eq (fun p => offsetChar p A • offsetCoeff χ W p x)
  simp only [toPair_eq_idxEquiv]
  rw [this, (hasSum_offsetCoeff hc (hcW x hx).1 (hcW x hx).2 hs h1 h2).tsum_eq, hχ A hA]
  simp

/-- **The real-axis identity of eq. `(two)` at one scale**: on the real chart the block of
`BlockCost` with `D = blockOp ρ Dm` and offset coefficients of `W^∓` is the `v`-integral of the
`ρ ⊗ ρ`-average of the pairing of the outer vectors across the kernel (contraction rule +
resummation of all three Fourier series). -/
theorem blockFn_eq_average (B : H →L[ℂ] H →L[ℂ] ℂ) {ρ : ℝ × ℝ → ℝ} (hρ : Integrable ρ)
    (hρs : ∀ A, ρ A ≠ 0 → |A.1| < 2 ∧ |A.2| < 2) {χ : ℝ × ℝ → ℝ} (hχ : ∀ A, ρ A ≠ 0 → χ A = 1)
    {Dm Dp : ℝ × ℝ → H →L[ℂ] H} (hDm : AEStronglyMeasurable Dm) (hDp : AEStronglyMeasurable Dp)
    {Kd : ℝ} (hKm : ∀ A, ‖Dm A‖ ≤ Kd) (hKp : ∀ A, ‖Dp A‖ ≤ Kd)
    {Wm Wp : ℝ × ℝ → ℂ → H} {a₀ a Y Cm Cp c R : ℝ} (hc : c < 2) (ha₀ : a₀ ≤ a) (hY : 0 ≤ Y)
    (hcm : CutoffReal χ Wm c a₀) (hcp : CutoffReal χ Wp c a₀)
    (hdm : OffsetFourierDecay χ Wm a Y Cm) (hdp : OffsetFourierDecay χ Wp a Y Cp)
    {K : (Fin 4 → ℤ) → ℂ → ℝ → H →L[ℂ] H} {Kf : ℝ → ℝ → (ℝ × ℝ) × (ℝ × ℝ) → H →L[ℂ] H}
    (hKs : ∀ x ∈ Ioo (-a₀) a₀, ∀ v ∈ Icc (R / 4) (3 * R), Summable fun n => ‖K n x v‖)
    (hKr : KernelResum ρ K Kf R a₀) {x : ℝ} (hx : x ∈ Ioo (-a₀) a₀) :
    blockFn B (edge (blockOp ρ Dm) (offsetCoeff χ Wm)) (edge (blockOp ρ Dp) (offsetCoeff χ Wp)) K
      R x = ∫ v in Icc (R / 4) (3 * R), ∫ P, (ρ P.1 : ℂ) * ρ P.2 *
        B (Dm P.1 (Wm P.1 x)) (Kf x v P (Dp P.2 (Wp P.2 x))) ∂(volume.prod volume) := by
  have hxa : |x| ≤ a := (abs_lt.2 ⟨hx.1, hx.2⟩).le.trans ha₀
  have hsm := summable_offsetCoeff_of_decay hdm hY hxa
  have hsp := summable_offsetCoeff_of_decay hdp hY hxa
  have hsm' : Summable fun i : Fin 2 → ℤ => ‖offsetCoeff χ Wm (toPair i) x‖ :=
    idxEquiv.summable_iff.2 hsm
  have hsp' : Summable fun i : Fin 2 → ℤ => ‖offsetCoeff χ Wp (toPair i) x‖ :=
    idxEquiv.summable_iff.2 hsp
  unfold blockFn
  refine setIntegral_congr_fun measurableSet_Icc fun v hv => ?_
  have h := hasSum_fourPairing (B := B) (u := fun i => offsetCoeff χ Wm (toPair i) x)
    (w := fun i => offsetCoeff χ Wp (toPair i) x) (k := fun n => K n x v) hρ hDm hDp hKm hKp
    hsm' hsp' (hKs x hx v hv)
  refine h.tsum_eq.trans (integral_congr_ae (Eventually.of_forall fun P => ?_))
  by_cases h0 : ρ P.1 = 0 ∨ ρ P.2 = 0
  · rcases h0 with h0 | h0 <;> simp [fourValue, h0]
  push Not at h0
  simp only [fourValue]
  rw [tsum_offsetCoeff_eq hρs hχ hc hcm hx hsm h0.1, tsum_offsetCoeff_eq hρs hχ hc hcp hx hsp h0.2,
    (hKr x hx v hv P h0.1 h0.2).tsum_eq]

omit [CompleteSpace H] in
/-- Summability of the kernel coefficients from eq. `(kbound)` (`l > 4`). -/
theorem summable_kernel_of_kbound {K : (Fin 4 → ℤ) → ℂ → ℝ → H →L[ℂ] H} {C₄ G : ℝ} {l : ℕ}
    (hl : 4 < l) {z : ℂ} {v : ℝ}
    (hKb : ∀ n, ‖K n z v‖ ≤ C₄ / (1 + ∑ i, |(n i : ℝ)|) ^ l * G) :
    Summable fun n => ‖K n z v‖ := by
  have hs := summable_wN_rpow (d := 4) (t := l) (by exact_mod_cast hl)
  refine Summable.of_norm_bounded ((hs.mul_left C₄).mul_right G) fun n => ?_
  rw [norm_norm]
  refine (hKb n).trans_eq ?_
  rw [Real.rpow_neg (wN_pos n).le, Real.rpow_natCast, wN, div_eq_mul_inv]

end Block

/-! ### Eq. `(two)` with the real-axis identity from the averaged representative -/

section Headline

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Eq. `(two)` from `lem:cost` and the averaged representative** (Qiu `sec:two`): the
hypotheses of `BlockInputs.eq_two_of_cost` with the slab actions `D^∓ = blockOp ρ Dm^∓` of
eq. `(block)` (bounded measurable central insertions) and the offset coefficients of outer vectors
`W^∓` (input (ii) of eq. `(one)`, cutoff regularity `CutoffReal`), where the real-axis identity is
replaced by the named input `EvenSlabAverage` and the kernel resummation `KernelResum`. Then
`Q_g` is the restriction of an entire `F` with `|F(θ)| ≤ exp((4μ + o(1))Y)` on
`|Im θ| = Y = Y₀ - 2`. -/
theorem eq_two_of_evenSlabAverage {Q : ℝ → ℂ} {μ a₀ cs c C C₀ C₁ K₀ C₄ cχ : ℝ} {l : ℕ}
    (hμ : 1 ≤ μ) (ha₀ : π / 8 < a₀) (ha₀' : a₀ ≤ π / (2 * μ)) (hcs : 0 < cs) (hc : 0 < c)
    (hC : 0 < C) (hC₀ : 0 < C₀) (hC₄ : 0 < C₄) (hl : 4 < l)
    (hK : 1 ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ))))
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k) (hY₀ : Tendsto Y₀ atTop atTop)
    {N : ℕ → ℕ} (hNK : ∀ k, K₀ * Real.exp (μ * Y₀ k) ≤ N k)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (hlog : Tendsto (fun k => Real.log (a k) / Y₀ k) atTop (𝓝 0))
    (B : ℝ → H →L[ℂ] H →L[ℂ] ℂ) (hB : ∀ α, ‖B α‖ ≤ 1)
    {ρ : ℝ × ℝ → ℝ} (hρ : Integrable ρ) (hρs : ∀ A, ρ A ≠ 0 → |A.1| < 2 ∧ |A.2| < 2)
    {χ : ℝ × ℝ → ℝ} (hχ : ∀ A, ρ A ≠ 0 → χ A = 1) (hcχ : cχ < 2)
    (Dm Dp : ℝ → ℕ → ℤ → ℝ × ℝ → H →L[ℂ] H) (Kd : ℝ → ℕ → ℤ → ℝ)
    (hDm : ∀ α k j, AEStronglyMeasurable (Dm α k j))
    (hDp : ∀ α k j, AEStronglyMeasurable (Dp α k j))
    (hKm : ∀ α k j A, ‖Dm α k j A‖ ≤ Kd α k j) (hKp : ∀ α k j A, ‖Dp α k j A‖ ≤ Kd α k j)
    (Wm Wp : ℝ → ℕ → ℤ → ℝ × ℝ → ℂ → H)
    (hWm : ∀ α k j, OffsetFourierDecay χ (Wm α k j) (π / (2 * μ)) (Y₀ k) C₀)
    (hWp : ∀ α k j, OffsetFourierDecay χ (Wp α k j) (π / (2 * μ)) (Y₀ k) C₀)
    (hcutm : ∀ α k j, CutoffReal χ (Wm α k j) cχ a₀)
    (hcutp : ∀ α k j, CutoffReal χ (Wp α k j) cχ a₀)
    (hcm : ∀ α k j, CostRealInputW (blockOp ρ (Dm α k j)) (offsetCoeff χ (Wm α k j))
      (π / (2 * μ)) (N k) (costM C cs μ (Y₀ k) (a k) j) C₁)
    (hcp : ∀ α k j, CostRealInputW (blockOp ρ (Dp α k j)) (offsetCoeff χ (Wp α k j))
      (π / (2 * μ)) (N k) (costM C cs μ (Y₀ k) (a k) j) C₁)
    (K : ℝ → ℕ → ℤ → (Fin 4 → ℤ) → ℂ → ℝ → H →L[ℂ] H)
    (hKz : ∀ α k j n, ∀ v ∈ Icc ((2 : ℝ) ^ j / 4) (3 * (2 : ℝ) ^ j),
      DifferentiableOn ℂ (fun z => K α k j n z v) (rect a₀ (Y₀ k - 1)))
    (hKv : ∀ α k j n, ∀ z ∈ rect a₀ (Y₀ k - 1),
      ContinuousOn (K α k j n z) (Icc ((2 : ℝ) ^ j / 4) (3 * (2 : ℝ) ^ j)))
    (hKb : ∀ α k j n, ∀ z ∈ rect a₀ (Y₀ k - 1), ∀ v ∈ Icc ((2 : ℝ) ^ j / 4) (3 * (2 : ℝ) ^ j),
      ‖K α k j n z v‖ ≤ C₄ / (1 + ∑ i, |(n i : ℝ)|) ^ l *
        (((2 : ℝ) ^ j)⁻¹ * Real.exp (-c * (Real.log ((2 : ℝ) ^ j) - |z.im|) ^ 2)))
    (Kf : ℝ → ℕ → ℤ → ℝ → ℝ → (ℝ × ℝ) × (ℝ × ℝ) → H →L[ℂ] H)
    (hKr : ∀ α k j, KernelResum ρ (K α k j) (Kf α k j) ((2 : ℝ) ^ j) a₀)
    (hav : ∀ α ∈ frames, ∀ k, EvenSlabAverage Q α (B α) ρ (Dm α k) (Dp α k) (Wm α k) (Wp α k)
      (Kf α k) a₀) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y₀ k - 2 →
        ‖F θ‖ ≤ Real.exp ((4 * μ + ε k) * (Y₀ k - 2)) := by
  refine eq_two_of_cost hμ ha₀ ha₀' hcs hc hC hC₀ hC₄ hl hK hY₀2 hY₀ hNK ha hlog B hB
    (fun α k j => blockOp ρ (Dm α k j)) (fun α k j => blockOp ρ (Dp α k j))
    (fun α k j => offsetCoeff χ (Wm α k j)) (fun α k j => offsetCoeff χ (Wp α k j)) K
    (fun α k j => coeffDecay_of_offsetFourierDecay (hWm α k j))
    (fun α k j => coeffDecay_of_offsetFourierDecay (hWp α k j)) hcm hcp hKz hKv hKb ?_
  intro α hα k x hx
  rw [← hav α hα k x hx]
  refine tsum_congr fun j => ?_
  have hY : 0 ≤ Y₀ k := by linarith [hY₀2 k]
  have hKs : ∀ x ∈ Ioo (-a₀) a₀, ∀ v ∈ Icc ((2 : ℝ) ^ j / 4) (3 * (2 : ℝ) ^ j),
      Summable fun n => ‖K α k j n x v‖ := by
    intro x hx v hv
    have hxr : (x : ℂ) ∈ rect a₀ (Y₀ k - 1) := by
      simp only [rect, mem_reProdIm, mem_Ioo, ofReal_re, ofReal_im]
      exact ⟨hx, by linarith [hY₀2 k], by linarith [hY₀2 k]⟩
    exact summable_kernel_of_kbound hl fun n => hKb α k j n x hxr v hv
  exact blockFn_eq_average (B α) hρ hρs hχ (hDm α k j) (hDp α k j) (hKm α k j) (hKp α k j)
    hcχ ha₀' hY (hcutm α k j) (hcutp α k j) (hWm α k j) (hWp α k j) hKs (hKr α k j) hx

end Headline

end StatMech.Ising.Scaling.EvenRealAxis
