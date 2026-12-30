/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepBlockTerms
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepResum
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepCentre

/-!
# The Resummed Block Terms

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:odd`: "expand the translated outer tests in the smooth topology and use the
separated density"; summing over the outer frequencies puts the outer offsets at the planar
position of the block.

Rung SD3b of the separated-block identity (`SepBlockIdentity`, `LawQiuBlocks`): the sum over
`(p, q)` of the block terms `triForm (a p) (c q) (g (p + q))` is the integral over the middle
configuration `z` of the amplitude `μ z` against the doubly cut-off outer kernel read on the
diagonal `A' = A'' = α z`.

* `quadME`, `measurePreserving_quadME`: `(A', A'') ↦ quadPt A' A''` measure-preservingly;
* `iter_square_eq_torusCoeff`: the double offset coefficient of `SD2` is a torus coefficient on
  `ℝ⁴`;
* `torusCoeff_integral_swap`: torus coefficients pass through a bounded integral in `z`;
* `cutS`, `outerKernel`: the density cut to `sepBox` and the outer kernel at offsets `A', A''`;
  `norm_outerKernel_le`, `stronglyMeasurable_outerKernel`;
* `OuterKernelRegular`: **the remaining analytic input**: for every middle configuration, the
  cut-off kernel `x ↦ χ χ K(x, z)` is continuous and its torus coefficients decay with the
  product weight, uniformly in `z`;
* `hasSum_triForm_block`: **the resummed block terms** (rung SD3).

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.SepBlock

open MeasureTheory Filter Topology Complex Set
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.LawL4 StatMech.Ising.Scaling.SepDensity
open StatMech.Ising.Scaling.RealAxisPairing
open StatMech.Ising.Scaling.TorusFourierDecay StatMech.Ising.Scaling.TorusInversion
open scoped ENNReal Real

/-! ## The double offset coefficient as a torus coefficient -/

/-- `(A', A'') ↦ quadPt A' A''` as a measurable equivalence. -/
noncomputable def quadME : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ (Fin 4 → ℝ) :=
  (MeasurableEquiv.prodCongr MeasurableEquiv.finTwoArrow.symm
    MeasurableEquiv.finTwoArrow.symm).trans (appendME 2 2 ℝ)

theorem quadME_apply (A : (ℝ × ℝ) × (ℝ × ℝ)) : quadME A = quadPt A.1 A.2 := by
  rw [quadME, MeasurableEquiv.trans_apply, appendME_apply]
  funext i; fin_cases i <;> rfl

theorem measurePreserving_quadME : MeasurePreserving quadME volume volume :=
  (((volume_preserving_finTwoArrow ℝ).symm _).prod
    ((volume_preserving_finTwoArrow ℝ).symm _)).trans (measurePreserving_appendME 2 2)

/-- The offset phase `e_{-p}(A)` of `coeffE`. -/
noncomputable def offPhase (p : ℤ × ℤ) (A : ℝ × ℝ) : ℂ :=
  Complex.exp (-(π * I / 2) * ((p.1 : ℂ) * A.1 + (p.2 : ℂ) * A.2))

theorem norm_offPhase (p : ℤ × ℤ) (A : ℝ × ℝ) : ‖offPhase p A‖ = 1 := by
  rw [offPhase, Complex.norm_exp]
  have : (-(π * I / 2) * ((p.1 : ℂ) * A.1 + (p.2 : ℂ) * A.2)).re = 0 := by
    simp [mul_re, ofReal_re, ofReal_im, intCast_re, intCast_im]
  rw [this, Real.exp_zero]

theorem continuous_offPhase (p : ℤ × ℤ) : Continuous (offPhase p) := by
  unfold offPhase; fun_prop

theorem torusChar_quadPt (p q : ℤ × ℤ) (A' A'' : ℝ × ℝ) :
    torusChar (quadIdx.symm (p, q)) (quadPt A' A'') = offPhase p A' * offPhase q A'' := by
  rw [torusChar, offPhase, offPhase, ← Complex.exp_add, quadIdx_symm_apply]
  congr 1
  simp only [Fin.sum_univ_four, quadPt, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons]
  push_cast
  ring

/-- The function on `ℝ⁴` of a function of two offsets. -/
noncomputable def ofQuad (F : ℝ × ℝ → ℝ × ℝ → ℂ) (x : Fin 4 → ℝ) : ℂ := F (x 0, x 1) (x 2, x 3)

theorem ofQuad_quadPt (F : ℝ × ℝ → ℝ × ℝ → ℂ) (A' A'' : ℝ × ℝ) :
    ofQuad F (quadPt A' A'') = F A' A'' := rfl

theorem ofQuad_quadME (F : ℝ × ℝ → ℝ × ℝ → ℂ) (A : (ℝ × ℝ) × (ℝ × ℝ)) :
    ofQuad F (quadME A) = F A.1 A.2 := by rw [quadME_apply]; rfl

/-- **The double offset coefficient of `SD2` is a torus coefficient on `ℝ⁴`**: for `χ` supported
in `[-c, c]²` (`c < 2`) and `(A', A'') ↦ χ(A') χ(A'') J(A', A'')` continuous,
`(1/16) ∫ e_{-p} χ (1/16) ∫ e_{-q} χ J = torusCoeff (χ χ J) (p, q)`. -/
theorem iter_square_eq_torusCoeff {χ : ℝ × ℝ → ℝ} {c : ℝ} (hc : c < 2)
    (hχ : ∀ A, χ A ≠ 0 → A ∈ Icc (-c) c ×ˢ Icc (-c) c) {J : ℝ × ℝ → ℝ × ℝ → ℂ}
    (hJ : Continuous fun A : (ℝ × ℝ) × (ℝ × ℝ) => (χ A.1 : ℂ) * ((χ A.2 : ℂ) * J A.1 A.2))
    (p q : ℤ × ℤ) :
    ((1 : ℂ) / 16) * ∫ A' in Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2, offPhase p A' * ((χ A' : ℂ) *
        (((1 : ℂ) / 16) * ∫ A'' in Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2,
          offPhase q A'' * ((χ A'' : ℂ) * J A' A''))) =
      torusCoeff (ofQuad fun A' A'' => (χ A' : ℂ) * ((χ A'' : ℂ) * J A' A''))
        (quadIdx.symm (p, q)) := by
  set G : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun A => (χ A.1 : ℂ) * ((χ A.2 : ℂ) * J A.1 A.2) with hG
  set sq : Set (ℝ × ℝ) := Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2
  have hsq : ∀ A, χ A ≠ 0 → A ∈ sq := fun A h => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hχ A h
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  set Φ : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun A => offPhase p A.1 * offPhase q A.2 * G A with hΦ
  have hΦc : Continuous Φ :=
    (((continuous_offPhase p).comp continuous_fst).mul
      ((continuous_offPhase q).comp continuous_snd)).mul hJ
  have hΦs : ∀ A, Φ A ≠ 0 → A ∈ sq ×ˢ sq := by
    intro A hA
    have h1 : χ A.1 ≠ 0 := fun h => hA (by simp [hΦ, hG, h])
    have h2 : χ A.2 ≠ 0 := fun h => hA (by simp [hΦ, hG, h])
    exact ⟨hsq _ h1, hsq _ h2⟩
  have hsqc : IsCompact (sq ×ˢ sq) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  have hΦi : Integrable Φ := by
    refine hΦc.integrable_of_hasCompactSupport (hsqc.of_isClosed_subset (isClosed_tsupport Φ) ?_)
    exact closure_minimal (fun A hA => hΦs A hA) hsqc.isClosed
  -- the left side as an integral over `ℝ² × ℝ²`
  have hL : ((1 : ℂ) / 16) * ∫ A' in sq, offPhase p A' * ((χ A' : ℂ) *
        (((1 : ℂ) / 16) * ∫ A'' in sq, offPhase q A'' * ((χ A'' : ℂ) * J A' A''))) =
      ((1 : ℂ) / 256) * ∫ A, Φ A := by
    have hin : ∀ A', offPhase p A' * ((χ A' : ℂ) *
        (((1 : ℂ) / 16) * ∫ A'' in sq, offPhase q A'' * ((χ A'' : ℂ) * J A' A''))) =
        ((1 : ℂ) / 16) * ∫ A'', Φ (A', A'') := by
      intro A'
      have e : ∫ A'' in sq, offPhase q A'' * ((χ A'' : ℂ) * J A' A'') =
          ∫ A'', offPhase q A'' * ((χ A'' : ℂ) * J A' A'') := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun A'' hA'' => ?_
        have : χ A'' = 0 := by by_contra h; exact hA'' (hsq _ h)
        simp [this]
      rw [e, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_const_mul]
      congr 1; funext A''; simp only [hΦ, hG]; ring
    simp_rw [hin]
    rw [integral_const_mul, ← mul_assoc]
    have e2 : ∫ A' in sq, ∫ A'', Φ (A', A'') = ∫ A', ∫ A'', Φ (A', A'') := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun A' hA' => ?_
      refine integral_eq_zero_of_ae (Eventually.of_forall fun A'' => ?_)
      by_contra h
      exact hA' (hΦs _ h).1
    rw [e2, ← integral_prod _ hΦi]
    norm_num
    rfl
  rw [hL, torusCoeff, ← measurePreserving_quadME.integral_comp' (fun x => torusChar _ x • _)]
  simp only [ofQuad_quadME, smul_eq_mul]
  rw [Complex.real_smul, ← integral_const_mul]
  rw [← integral_const_mul]
  congr 1; funext A
  rw [quadME_apply, torusChar_quadPt]
  simp only [hΦ, hG]
  push_cast
  ring

/-! ## Torus coefficients through an integral -/

/-- **Torus coefficients pass through a bounded integral in `z`**. -/
theorem torusCoeff_integral_swap {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [SFinite ν]
    {w : Z → ℂ} (hw : Integrable w ν) {H : (Fin 4 → ℝ) → Z → ℂ}
    (hH : AEStronglyMeasurable (Function.uncurry H) (volume.prod ν)) {M c : ℝ}
    (hHb : ∀ x z, ‖H x z‖ ≤ M) (hHs : ∀ x z, H x z ≠ 0 → x ∈ cBox 4 c) (n : Fin 4 → ℤ) :
    torusCoeff (fun x => ∫ z, w z * H x z ∂ν) n = ∫ z, w z * torusCoeff (fun x => H x z) n ∂ν := by
  have hcb : MeasurableSet (cBox 4 c) := measurableSet_Icc
  have hcbf : volume (cBox 4 c) < ⊤ := isCompact_Icc.measure_lt_top
  set f : (Fin 4 → ℝ) → Z → ℂ := fun x z => torusChar n x * (w z * H x z) with hf
  have hfi : Integrable (Function.uncurry f) (volume.prod ν) := by
    have hg : Integrable (fun p : (Fin 4 → ℝ) × Z =>
        (cBox 4 c).indicator (fun _ => (M : ℂ)) p.1 * w p.2) (volume.prod ν) :=
      Integrable.mul_prod ((integrable_indicator_iff hcb).2 (integrableOn_const hcbf.ne)) hw
    refine hg.norm.mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact ((continuous_torusChar n).comp_aestronglyMeasurable
        measurable_fst.aestronglyMeasurable).mul ((hw.1.comp_snd).mul hH)
    · simp only [Function.uncurry, hf, norm_mul, norm_torusChar, one_mul]
      by_cases h0 : H p.1 p.2 = 0
      · simp only [h0, mul_zero, norm_zero]; positivity
      have hx := hHs _ _ h0
      rw [indicator_of_mem hx, mul_comm]
      have hM : 0 ≤ M := (norm_nonneg _).trans (hHb p.1 p.2)
      rw [Complex.norm_real, Real.norm_of_nonneg hM]
      exact mul_le_mul_of_nonneg_right (hHb _ _) (norm_nonneg _)
  rw [torusCoeff]
  have e1 : ∫ x, torusChar n x • ∫ z, w z * H x z ∂ν = ∫ x, ∫ z, f x z ∂ν := by
    congr 1; funext x; rw [smul_eq_mul, ← integral_const_mul]
  rw [e1, integral_integral_swap hfi, ← integral_smul]
  congr 1; funext z
  rw [torusCoeff, mul_smul_comm, ← integral_const_mul]
  congr 2; funext x
  simp only [hf, smul_eq_mul]; ring

/-! ## The outer kernel -/

variable {d : ℕ}

/-- The density cut to the compact separated piece `sepBox d k δ R` (zero elsewhere). -/
noncomputable def cutS {k : ℕ} (S : (Fin k → Fin d → ℝ) → ℝ) (δ R : ℝ) :
    (Fin k → Fin d → ℝ) → ℝ :=
  (sepBox d k δ R).indicator S

theorem measurable_cutS {k : ℕ} {S : (Fin k → Fin d → ℝ) → ℝ} (hS : ContinuousOn S (sepSet d k))
    {δ : ℝ} (hδ : 0 < δ) (R : ℝ) : Measurable (cutS S δ R) := by
  classical
  rw [cutS, ← Set.piecewise_eq_indicator]
  exact (hS.mono (sepBox_subset_sepSet hδ R)).measurable_piecewise continuousOn_const
    (isClosed_sepBox k δ R).measurableSet

theorem exists_bound_cutS {k : ℕ} {S : (Fin k → Fin d → ℝ) → ℝ} (hS : ContinuousOn S (sepSet d k))
    {δ : ℝ} (hδ : 0 < δ) (R : ℝ) : ∃ M, 0 ≤ M ∧ ∀ x, ‖cutS S δ R x‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound_sepBox hS hδ R
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ sepBox d k δ R
  · rw [cutS, indicator_of_mem hx]; exact (hM x hx).trans (le_max_left _ _)
  · rw [cutS, indicator_of_notMem hx, norm_zero]; exact le_max_right _ _

/-- On the support of a product of `δ`-separated tests in the cube `R`, the cut density is `S`. -/
theorem cutS_mul_prod {k : ℕ} (S : (Fin k → Fin d → ℝ) → ℝ) {δ R : ℝ} (hR : 0 ≤ R)
    {t : Fin k → (Fin d → ℝ) → ℝ} (ht : SepProdTest δ t) (hs : ∀ i, SupportedIn R (t i)) :
    (fun x => cutS S δ R x * ∏ i, t i (x i)) = fun x => S x * ∏ i, t i (x i) := by
  funext x
  by_cases h0 : ∏ i, t i (x i) = 0
  · simp [h0]
  rw [cutS, indicator_of_mem (mem_sepBox_of_prod_ne hR ht hs h0)]

/-- **The outer kernel** at offsets `A'`, `A''` and middle configuration `z`, with the cut
density. -/
noncomputable def outerKernel {k₁ k₂ k₃ : ℕ} (S : (Fin (k₁ + (k₂ + k₃)) → Fin d → ℝ) → ℝ)
    (δ R : ℝ) (Gm : ℝ × ℝ → Fin k₁ → (Fin d → ℝ) → ℝ) (Gp : ℝ × ℝ → Fin k₃ → (Fin d → ℝ) → ℝ)
    (A' A'' : ℝ × ℝ) (z : Fin k₂ → Fin d → ℝ) : ℝ :=
  sepKernel (cutS S δ R) (Gm A') (Gp A'') z

theorem measurable_outerKernel {k₁ k₂ k₃ : ℕ} {S : (Fin (k₁ + (k₂ + k₃)) → Fin d → ℝ) → ℝ}
    (hS : ContinuousOn S (sepSet d _)) {δ : ℝ} (hδ : 0 < δ) (R : ℝ)
    {Gm : ℝ × ℝ → Fin k₁ → (Fin d → ℝ) → ℝ} {Gp : ℝ × ℝ → Fin k₃ → (Fin d → ℝ) → ℝ}
    (hGm : ∀ i, Continuous fun p : (ℝ × ℝ) × (Fin d → ℝ) => Gm p.1 i p.2)
    (hGp : ∀ i, Continuous fun p : (ℝ × ℝ) × (Fin d → ℝ) => Gp p.1 i p.2) :
    Measurable fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin k₂ → Fin d → ℝ) =>
      outerKernel S δ R Gm Gp p.1.1 p.1.2 p.2 := by
  have hc : Measurable fun q : (((ℝ × ℝ) × (ℝ × ℝ)) × (Fin k₂ → Fin d → ℝ)) ×
      ((Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ)) =>
      Fin.append q.2.1 (Fin.append q.1.2 q.2.2) := by
    have h : Measurable fun q : (((ℝ × ℝ) × (ℝ × ℝ)) × (Fin k₂ → Fin d → ℝ)) ×
        ((Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ)) =>
        centreME k₁ k₂ k₃ (Fin d → ℝ) (q.1.2, q.2) :=
      (centreME k₁ k₂ k₃ (Fin d → ℝ)).measurable.comp (measurable_fst.snd.prodMk measurable_snd)
    simpa only [centreME_apply] using h
  have hm : ∀ i, Measurable fun q : (((ℝ × ℝ) × (ℝ × ℝ)) × (Fin k₂ → Fin d → ℝ)) ×
      ((Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ)) => Gm q.1.1.1 i (q.2.1 i) := fun i =>
    (hGm i).measurable.comp (measurable_fst.fst.fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd.fst))
  have hp : ∀ i, Measurable fun q : (((ℝ × ℝ) × (ℝ × ℝ)) × (Fin k₂ → Fin d → ℝ)) ×
      ((Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ)) => Gp q.1.1.2 i (q.2.2 i) := fun i =>
    (hGp i).measurable.comp (measurable_fst.fst.snd.prodMk
      ((measurable_pi_apply i).comp measurable_snd.snd))
  have hf : Measurable fun q : (((ℝ × ℝ) × (ℝ × ℝ)) × (Fin k₂ → Fin d → ℝ)) ×
      ((Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ)) =>
      cutS S δ R (Fin.append q.2.1 (Fin.append q.1.2 q.2.2)) *
        ((∏ i, Gm q.1.1.1 i (q.2.1 i)) * ∏ i, Gp q.1.1.2 i (q.2.2 i)) :=
    ((measurable_cutS hS hδ R).comp hc).mul
      ((Finset.measurable_prod _ fun i _ => hm i).mul (Finset.measurable_prod _ fun i _ => hp i))
  exact (hf.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ((Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ))))).measurable

theorem norm_prod_le_of_supp {k : ℕ} {t : Fin k → (Fin d → ℝ) → ℝ} {B R : ℝ} (hR : 0 ≤ R)
    (hB : ∀ i y, |t i y| ≤ B) (hs : ∀ i, SupportedIn R (t i)) (y : Fin k → Fin d → ℝ) :
    ‖∏ i, t i (y i)‖ ≤ (univ.pi fun _ => Metric.closedBall (0 : Fin d → ℝ) R).indicator
      (fun _ => B ^ k) y := by
  by_cases hy : y ∈ univ.pi fun _ => Metric.closedBall (0 : Fin d → ℝ) R
  · rw [indicator_of_mem hy, norm_prod]
    calc ∏ i, ‖t i (y i)‖ ≤ ∏ _i : Fin k, B := by
          gcongr with i; rw [Real.norm_eq_abs]; exact hB i _
      _ = B ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [indicator_of_notMem hy]
    have : ∃ i, ‖y i‖ > R := by
      by_contra h; simp only [gt_iff_lt, not_exists, not_lt] at h
      exact hy fun i _ => by rw [Metric.mem_closedBall, dist_zero_right]; exact h i
    obtain ⟨i, hi⟩ := this
    have h0 : t i (y i) = 0 := by
      by_contra h0
      exact absurd ((pi_norm_le_iff_of_nonneg hR).2 fun c => by
        rw [Real.norm_eq_abs]; exact hs i _ h0 c) (not_le.2 hi)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, norm_zero]

/-- The cube of a configuration group. -/
def cubeSet (k : ℕ) (R : ℝ) : Set (Fin k → Fin d → ℝ) :=
  univ.pi fun _ => Metric.closedBall (0 : Fin d → ℝ) R

theorem isCompact_cubeSet (k : ℕ) (R : ℝ) : IsCompact (cubeSet (d := d) k R) :=
  isCompact_univ_pi fun _ => isCompact_closedBall _ _

/-- **The outer kernel is bounded** at offsets whose tests are bounded by `B` and live in the
cube `R`. -/
theorem norm_outerKernel_le {k₁ k₂ k₃ : ℕ} {S : (Fin (k₁ + (k₂ + k₃)) → Fin d → ℝ) → ℝ}
    {δ R M B : ℝ} (hR : 0 ≤ R) (hM : ∀ x, ‖cutS S δ R x‖ ≤ M)
    {Gm : ℝ × ℝ → Fin k₁ → (Fin d → ℝ) → ℝ} {Gp : ℝ × ℝ → Fin k₃ → (Fin d → ℝ) → ℝ}
    {A' A'' : ℝ × ℝ} (hBm : ∀ i y, |Gm A' i y| ≤ B) (hsm : ∀ i, SupportedIn R (Gm A' i))
    (hBp : ∀ i y, |Gp A'' i y| ≤ B) (hsp : ∀ i, SupportedIn R (Gp A'' i))
    (z : Fin k₂ → Fin d → ℝ) :
    ‖outerKernel S δ R Gm Gp A' A'' z‖ ≤
      volume.real (cubeSet (d := d) k₁ R ×ˢ cubeSet (d := d) k₃ R) • (M * (B ^ k₁ * B ^ k₃)) := by
  set K := cubeSet (d := d) k₁ R ×ˢ cubeSet (d := d) k₃ R
  have hKm : MeasurableSet K :=
    ((isCompact_cubeSet k₁ R).isClosed.measurableSet).prod
      ((isCompact_cubeSet k₃ R).isClosed.measurableSet)
  have hKf : volume K < ⊤ :=
    ((isCompact_cubeSet k₁ R).prod (isCompact_cubeSet k₃ R)).measure_lt_top
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [← integral_indicator_const _ hKm]
  refine norm_integral_le_of_norm_le ((integrable_indicator_iff hKm).2 (integrableOn_const hKf.ne))
    (Eventually.of_forall fun y => ?_)
  have h1 : ‖∏ i, Gm A' i (y.1 i)‖ ≤ (cubeSet (d := d) k₁ R).indicator (fun _ => B ^ k₁) y.1 :=
    norm_prod_le_of_supp hR hBm hsm y.1
  have h3 : ‖∏ i, Gp A'' i (y.2 i)‖ ≤ (cubeSet (d := d) k₃ R).indicator (fun _ => B ^ k₃) y.2 :=
    norm_prod_le_of_supp hR hBp hsp y.2
  rw [norm_mul, norm_mul]
  by_cases hy : y ∈ K
  · rw [indicator_of_mem hy]
    rw [indicator_of_mem hy.1] at h1; rw [indicator_of_mem hy.2] at h3
    exact mul_le_mul (hM _) (mul_le_mul h1 h3 (norm_nonneg _) ((norm_nonneg _).trans h1))
      (by positivity) hM0
  · rw [indicator_of_notMem hy]
    rcases not_and_or.1 hy with h | h
    · rw [indicator_of_notMem h] at h1
      simp [le_antisymm h1 (norm_nonneg _)]
    · rw [indicator_of_notMem h] at h3
      simp [le_antisymm h3 (norm_nonneg _)]

/-! ## The remaining analytic input -/

/-- **Regularity of the outer kernel** (the analytic input of the resummation): at every middle
configuration with `μ z ≠ 0`, the doubly cut-off kernel `x ↦ χ(A') χ(A'') K(A', A'', z)` on `ℝ⁴`
is continuous and its torus coefficients decay with the product weight, uniformly in `z`.
Qiu: "the translated outer tests are smooth"; the offset derivatives fall on the tests. -/
def OuterKernelRegular {Z : Type*} (χ : ℝ × ℝ → ℝ) (K : ℝ × ℝ → ℝ × ℝ → Z → ℝ) (μ : Z → ℂ) :
    Prop :=
  ∃ C : ℝ, ∀ z, μ z ≠ 0 →
    Continuous (ofQuad fun A' A'' => (χ A' : ℂ) * ((χ A'' : ℂ) * (K A' A'' z : ℂ))) ∧
    ∀ n, ‖torusCoeff (ofQuad fun A' A'' => (χ A' : ℂ) * ((χ A'' : ℂ) * (K A' A'' z : ℂ))) n‖ ≤
      C * quadWeight n

/-! ## The resummed block terms -/

section Block

variable [MomentScales d]

variable {T : TestFamily d} {hd : 2 < d} {θ σ : ℕ → ℕ}
  (hΘ : MeasurePreserving (lawRefl θ) (isingLaw T hd : Measure (ℕ → ℝ)) (isingLaw T hd))
  (hτ : MeasurePreserving (lawRefl σ) (isingLaw T hd : Measure (ℕ → ℝ)) (isingLaw T hd))

omit [MomentScales d] in
theorem supportedIn_offsetTests {k₁ k₂ k₃ : ℕ} {Gm : ℝ × ℝ → Fin k₁ → (Fin d → ℝ) → ℝ}
    {Gb : Fin k₂ → (Fin d → ℝ) → ℝ} {Gp : ℝ × ℝ → Fin k₃ → (Fin d → ℝ) → ℝ} {R : ℝ}
    {A' A'' : ℝ × ℝ} (hm : ∀ i, SupportedIn R (Gm A' i)) (hb : ∀ i, SupportedIn R (Gb i))
    (hp : ∀ i, SupportedIn R (Gp A'' i)) : ∀ i, SupportedIn R (offsetTests Gm Gb Gp A' A'' i) := by
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i
  · simpa only [offsetTests, Fin.append_left] using hm i
  · simpa only [offsetTests, Fin.append_right, Fin.append_left] using hb i
  · simpa only [offsetTests, Fin.append_right] using hp i

include hΘ hτ in
/-- **The pointwise form as a kernel integral**: at fixed offsets, the form of represented outer
variables against a complex middle factor `g_re + i g_im` is the middle integral of the cut-off
outer kernel against the complex middle weight `w`. -/
theorem triForm_offset_eq {k₁ k₂ k₃ : ℕ} {Gm : ℝ × ℝ → Fin k₁ → (Fin d → ℝ) → ℝ}
    {Gp : ℝ × ℝ → Fin k₃ → (Fin d → ℝ) → ℝ} {Rm : Fin k₁ → ℕ} {Rb : Fin k₂ → ℕ}
    {Rp : Fin k₃ → ℕ} {u v : Lp ℂ 4 (isingLaw T hd : Measure (ℕ → ℝ))}
    {gre gim : Lp ℂ 2 (isingLaw T hd : Measure (ℕ → ℝ))} {Gre Gim : Fin k₂ → (Fin d → ℝ) → ℝ}
    {A' A'' : ℝ × ℝ} (am : MonoApprox T hd θ u (Gm A') Rm)
    (abre : MonoApprox T hd id gre Gre Rb) (abim : MonoApprox T hd id gim Gim Rb)
    (ap : MonoApprox T hd σ v (Gp A'') Rp)
    (hRm : ∀ i, 1 ≤ Rm i) (hRb : ∀ i, 1 ≤ Rb i) (hRp : ∀ i, 1 ≤ Rp i)
    {S : (Fin (k₁ + (k₂ + k₃)) → Fin d → ℝ) → ℝ} (hS : IsSepDensity hd _ S) {δ R : ℝ}
    (hδ : 0 < δ) (hR : 0 ≤ R)
    (hsre : SepProdTest δ (offsetTests Gm Gre Gp A' A''))
    (hsim : SepProdTest δ (offsetTests Gm Gim Gp A' A''))
    (hcm : ∀ i, SupportedIn R (Gm A' i)) (hcp : ∀ i, SupportedIn R (Gp A'' i))
    (hcb : ∀ i, SupportedIn R (Gre i) ∧ SupportedIn R (Gim i))
    {w : (Fin k₂ → Fin d → ℝ) → ℂ}
    (hw : ∀ z, ((∏ i, Gre i (z i) : ℝ) : ℂ) + Complex.I * ((∏ i, Gim i (z i) : ℝ) : ℂ) = w z) :
    triForm (lawRefl θ) (lawRefl σ) hΘ hτ u v (gre + Complex.I • gim) =
      ∫ z, w z * (outerKernel S δ R Gm Gp A' A'' z : ℂ) := by
  have hsr := supportedIn_offsetTests hcm (fun i => (hcb i).1) hcp
  have hsi := supportedIn_offsetTests hcm (fun i => (hcb i).2) hcp
  rw [map_add, map_smul, smul_eq_mul,
    triForm_eq_sep hΘ hτ am abre ap hRm hRb hRp hS hδ hsre,
    triForm_eq_sep hΘ hτ am abim ap hRm hRb hRp hS hδ hsim]
  have ir := integrable_sep hS.1 hδ hR hsre hsr
  have ii := integrable_sep hS.1 hδ hR hsim hsi
  have er := cutS_mul_prod S hR hsre hsr
  have ei := cutS_mul_prod S hR hsim hsi
  simp only [offsetTests] at er ei ir ii
  rw [← er] at ir ⊢; rw [← ei] at ii ⊢
  set Ψ : (Fin (k₁ + (k₂ + k₃)) → Fin d → ℝ) → ℂ := fun x =>
    (cutS S δ R x : ℂ) * (((∏ i, Fin.append (Gm A') (Fin.append Gre (Gp A'')) i (x i) : ℝ) : ℂ)
      + Complex.I * ((∏ i, Fin.append (Gm A') (Fin.append Gim (Gp A'')) i (x i) : ℝ) : ℂ))
    with hΨ
  have hΨi : Integrable Ψ := by
    have := ir.ofReal.add (ii.ofReal.const_mul Complex.I)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, hΨ, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul]; ring
  have e1 : ((∫ x, cutS S δ R x * ∏ i, Fin.append (Gm A') (Fin.append Gre (Gp A'')) i (x i)
      : ℝ) : ℂ) + Complex.I * ((∫ x, cutS S δ R x *
        ∏ i, Fin.append (Gm A') (Fin.append Gim (Gp A'')) i (x i) : ℝ) : ℂ) = ∫ x, Ψ x := by
    rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul,
      ← integral_add ir.ofReal (ii.ofReal.const_mul _)]
    congr 1; funext x; simp only [hΨ, Complex.ofReal_mul]; ring
  rw [e1, integral_centre_split hΨi]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [hΨ, prod_append3, outerKernel, sepKernel]
  rw [← integral_complex_ofReal, ← integral_const_mul]
  congr 1; funext y
  rw [← hw z]
  simp only [Complex.ofReal_mul]; ring

include hΘ hτ in
/-- **The resummed block terms** (rung SD3): for represented outer coefficients `a p`, `c q`
(`OffsetCoeffRep`, pointwise variables approximated through `θ`, `σ`), complex middle factors
`g n = g_re n + i g_im n` approximated with middle tests whose complex combination is
`μ(z) e_n(α z)`, a separated density `S`, separation and cube bounds at every pair of offsets in
the support of `χ`, and the regularity of the outer kernel, the block terms sum to the outer
kernel read on the diagonal at the block's planar position:
`Σ_{p,q} triForm (a p) (c q) (g (p + q)) = ∫ μ(z) χ(α z)² K(α z, α z, z) dz`. -/
theorem hasSum_triForm_block {χ : ℝ × ℝ → ℝ} (hχc : Continuous χ) {c : ℝ} (hc : c < 2)
    (hχs : ∀ A, χ A ≠ 0 → A ∈ Icc (-c) c ×ˢ Icc (-c) c)
    {a cc : ℤ × ℤ → Lp ℂ 4 (isingLaw T hd : Measure (ℕ → ℝ))} {k₁ k₂ k₃ : ℕ}
    {Gm0 : ℝ × ℝ → Fin k₁ → (Fin d → ℝ) → ℝ} {Gp0 : ℝ × ℝ → Fin k₃ → (Fin d → ℝ) → ℝ}
    {Rm0 : Fin k₁ → ℕ} {Rp0 : Fin k₃ → ℕ}
    (ra : OffsetCoeffRep T hd χ a Gm0 Rm0) (rc : OffsetCoeffRep T hd χ cc Gp0 Rp0)
    {Gm : ℝ × ℝ → Fin k₁ → (Fin d → ℝ) → ℝ} {Gp : ℝ × ℝ → Fin k₃ → (Fin d → ℝ) → ℝ}
    {Rm : Fin k₁ → ℕ} {Rp : Fin k₃ → ℕ}
    (am : ∀ A', χ A' ≠ 0 → MonoApprox T hd θ (ra.u A') (Gm A') Rm)
    (ap : ∀ A'', χ A'' ≠ 0 → MonoApprox T hd σ (rc.u A'') (Gp A'') Rp)
    {g gre gim : ℤ × ℤ → Lp ℂ 2 (isingLaw T hd : Measure (ℕ → ℝ))}
    (hg : ∀ n, g n = gre n + Complex.I • gim n)
    {Gre Gim : ℤ × ℤ → Fin k₂ → (Fin d → ℝ) → ℝ} {Rb : Fin k₂ → ℕ}
    (abre : ∀ n, MonoApprox T hd id (gre n) (Gre n) Rb)
    (abim : ∀ n, MonoApprox T hd id (gim n) (Gim n) Rb)
    (hRm : ∀ i, 1 ≤ Rm i) (hRb : ∀ i, 1 ≤ Rb i) (hRp : ∀ i, 1 ≤ Rp i)
    {S : (Fin (k₁ + (k₂ + k₃)) → Fin d → ℝ) → ℝ} (hS : IsSepDensity hd _ S) {δ R : ℝ}
    (hδ : 0 < δ) (hR : 0 ≤ R)
    (hsre : ∀ n A' A'', χ A' ≠ 0 → χ A'' ≠ 0 → SepProdTest δ (offsetTests Gm (Gre n) Gp A' A''))
    (hsim : ∀ n A' A'', χ A' ≠ 0 → χ A'' ≠ 0 → SepProdTest δ (offsetTests Gm (Gim n) Gp A' A''))
    (hcm : ∀ A', χ A' ≠ 0 → ∀ i, SupportedIn R (Gm A' i))
    (hcp : ∀ A'', χ A'' ≠ 0 → ∀ i, SupportedIn R (Gp A'' i))
    (hcb : ∀ n i, SupportedIn R (Gre n i) ∧ SupportedIn R (Gim n i)) {B : ℝ}
    (hBm : ∀ A', χ A' ≠ 0 → ∀ i y, |Gm A' i y| ≤ B)
    (hBp : ∀ A'', χ A'' ≠ 0 → ∀ i y, |Gp A'' i y| ≤ B)
    (hGm : ∀ i, Continuous fun p : (ℝ × ℝ) × (Fin d → ℝ) => Gm p.1 i p.2)
    (hGp : ∀ i, Continuous fun p : (ℝ × ℝ) × (Fin d → ℝ) => Gp p.1 i p.2)
    {μ : (Fin k₂ → Fin d → ℝ) → ℂ} (hμi : Integrable μ) {α : (Fin k₂ → Fin d → ℝ) → ℝ × ℝ}
    (hαm : Measurable α)
    (hμ : ∀ n z, ((∏ i, Gre n i (z i) : ℝ) : ℂ) + Complex.I * ((∏ i, Gim n i (z i) : ℝ) : ℂ) =
      μ z * offsetChar n (α z))
    (hα : ∀ z, μ z ≠ 0 → |(α z).1| < 2 ∧ |(α z).2| < 2)
    (hreg : OuterKernelRegular χ (outerKernel S δ R Gm Gp) μ) :
    HasSum (fun pq : (ℤ × ℤ) × (ℤ × ℤ) =>
        triForm (lawRefl θ) (lawRefl σ) hΘ hτ (a pq.1) (cc pq.2) (g (pq.1 + pq.2)))
      (∫ z, μ z * ((χ (α z) : ℂ) * ((χ (α z) : ℂ) *
        (outerKernel S δ R Gm Gp (α z) (α z) z : ℂ)))) := by
  classical
  have hKm := measurable_outerKernel (k₂ := k₂) hS.1 hδ R hGm hGp
  set K := outerKernel S δ R Gm Gp with hKdef
  set Φ := triForm (lawRefl θ) (lawRefl σ) hΘ hτ
  -- the pointwise identity: the form of the pointwise variables is the `z`-integral of the kernel
  set J : ℤ × ℤ → ℝ × ℝ → ℝ × ℝ → ℂ := fun n A' A'' =>
    ∫ z, μ z * (offsetChar n (α z) * (K A' A'' z : ℂ)) with hJ
  have hpt : ∀ n A' A'', ∀ h1 : χ A' ≠ 0, ∀ h2 : χ A'' ≠ 0,
      Φ (ra.u A') (rc.u A'') (g n) = J n A' A'' := by
    intro n A' A'' h1 h2
    rw [hg n, triForm_offset_eq hΘ hτ (am A' h1) (abre n) (abim n) (ap A'' h2) hRm hRb hRp hS hδ hR
      (hsre n A' A'' h1 h2) (hsim n A' A'' h1 h2) (hcm A' h1) (hcp A'' h2) (hcb n) (hμ n)]
    exact integral_congr_ae (Eventually.of_forall fun z => mul_assoc _ _ _)
  -- continuity of the cut-off pointwise forms
  have hcont : ∀ n, Continuous fun A : (ℝ × ℝ) × (ℝ × ℝ) =>
      (χ A.1 : ℂ) * ((χ A.2 : ℂ) * J n A.1 A.2) := by
    intro n
    have e : (fun A : (ℝ × ℝ) × (ℝ × ℝ) => (χ A.1 : ℂ) * ((χ A.2 : ℂ) * J n A.1 A.2)) =
        fun A => Φ ((χ A.1 : ℂ) • ra.u A.1) ((χ A.2 : ℂ) • rc.u A.2) (g n) := by
      funext A
      simp only [map_smul, smul_apply, smul_eq_mul]
      by_cases h1 : χ A.1 = 0
      · simp [h1]
      by_cases h2 : χ A.2 = 0
      · simp [h2]
      rw [hpt n A.1 A.2 h1 h2]; ring
    rw [e]
    exact ((Φ.continuous.comp (ra.cont.comp continuous_fst)).clm_apply
      (rc.cont.comp continuous_snd)).clm_apply continuous_const
  -- the cut-off kernel on `ℝ⁴` and its bounds
  obtain ⟨M, hM0, hM⟩ := exists_bound_cutS hS.1 hδ R
  obtain ⟨Bχ, hBχ⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-c) c ×ˢ Icc (-c) c)
    ).exists_bound_of_continuousOn hχc.continuousOn
  have hχb : ∀ A, ‖(χ A : ℂ)‖ ≤ max Bχ 0 := by
    intro A
    rw [Complex.norm_real]
    by_cases h : χ A = 0
    · rw [h, norm_zero]; exact le_max_right _ _
    · exact (hBχ A (hχs A h)).trans (le_max_left _ _)
  set KC := volume.real (cubeSet (d := d) k₁ R ×ˢ cubeSet (d := d) k₃ R) • (M * (B ^ k₁ * B ^ k₃))
  set H : (Fin 4 → ℝ) → (Fin k₂ → Fin d → ℝ) → ℂ := fun x z =>
    ofQuad (fun A' A'' => (χ A' : ℂ) * ((χ A'' : ℂ) * (K A' A'' z : ℂ))) x with hH
  have hq : Measurable fun x : Fin 4 → ℝ => ((x 0, x 1), (x 2, x 3)) := by fun_prop
  have hHm : Measurable (Function.uncurry H) := by
    have h1 : Measurable fun p : (Fin 4 → ℝ) × (Fin k₂ → Fin d → ℝ) =>
        K (p.1 0, p.1 1) (p.1 2, p.1 3) p.2 :=
      Measurable.comp (g := fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin k₂ → Fin d → ℝ) =>
        K p.1.1 p.1.2 p.2) (f := fun p : (Fin 4 → ℝ) × (Fin k₂ → Fin d → ℝ) =>
          (((p.1 0, p.1 1), (p.1 2, p.1 3)), p.2)) hKm
        ((hq.comp measurable_fst).prodMk measurable_snd)
    have hχ1 : Measurable fun p : (Fin 4 → ℝ) × (Fin k₂ → Fin d → ℝ) => χ (p.1 0, p.1 1) :=
      hχc.measurable.comp (by fun_prop)
    have hχ2 : Measurable fun p : (Fin 4 → ℝ) × (Fin k₂ → Fin d → ℝ) => χ (p.1 2, p.1 3) :=
      hχc.measurable.comp (by fun_prop)
    exact (Complex.measurable_ofReal.comp hχ1).mul
      ((Complex.measurable_ofReal.comp hχ2).mul (Complex.measurable_ofReal.comp h1))
  have hHm' : Measurable fun p : (Fin k₂ → Fin d → ℝ) × (Fin 4 → ℝ) => H p.2 p.1 :=
    hHm.comp measurable_swap
  have hHb : ∀ x z, ‖H x z‖ ≤ max Bχ 0 * (max Bχ 0 * max KC 0) := by
    intro x z
    have h0 : 0 ≤ max Bχ 0 * (max Bχ 0 * max KC 0) :=
      mul_nonneg (le_max_right _ _) (mul_nonneg (le_max_right _ _) (le_max_right _ _))
    simp only [hH, ofQuad, norm_mul]
    by_cases h1 : χ (x 0, x 1) = 0
    · simp only [h1, Complex.ofReal_zero, norm_zero, zero_mul]; exact h0
    by_cases h2 : χ (x 2, x 3) = 0
    · simp only [h2, Complex.ofReal_zero, norm_zero, zero_mul, mul_zero]; exact h0
    have hk := norm_outerKernel_le (S := S) (δ := δ) hR hM (hBm _ h1) (hcm _ h1) (hBp _ h2)
      (hcp _ h2) z
    have hk' : ‖((K (x 0, x 1) (x 2, x 3) z : ℝ) : ℂ)‖ ≤ max KC 0 := by
      rw [Complex.norm_real]; exact hk.trans (le_max_left _ _)
    exact mul_le_mul (hχb _) (mul_le_mul (hχb _) hk' (norm_nonneg _) (le_max_right _ _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (le_max_right _ _)
  have hHs : ∀ x z, H x z ≠ 0 → x ∈ cBox 4 c := by
    intro x z hx
    have h1 : χ (x 0, x 1) ≠ 0 := fun h => hx (by
      simp only [hH, ofQuad, h, Complex.ofReal_zero, zero_mul])
    have h2 : χ (x 2, x 3) ≠ 0 := fun h => hx (by
      simp only [hH, ofQuad, h, Complex.ofReal_zero, zero_mul, mul_zero])
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hχs _ h1
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hχs _ h2
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp_all
  -- each block term in the resummation form
  have hterm : ∀ pq : (ℤ × ℤ) × (ℤ × ℤ),
      Φ (a pq.1) (cc pq.2) (g (pq.1 + pq.2)) = ∫ z, μ z *
        (offsetChar (pq.1 + pq.2) (α z) * torusCoeff (fun x => H x z) (quadIdx.symm pq)) := by
    rintro ⟨p, q⟩
    set n := p + q
    rw [ra.triForm_coeff θ σ hΘ hτ rc (g n) p q]
    have hit := iter_square_eq_torusCoeff hc hχs (hcont n) p q
    simp only [offPhase] at hit
    have hcongr : ((1 : ℂ) / 16) * ∫ A' in Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2,
        Complex.exp (-(π * I / 2) * ((p.1 : ℂ) * A'.1 + (p.2 : ℂ) * A'.2)) * ((χ A' : ℂ) *
          (((1 : ℂ) / 16) * ∫ A'' in Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2,
            Complex.exp (-(π * I / 2) * ((q.1 : ℂ) * A''.1 + (q.2 : ℂ) * A''.2)) *
              ((χ A'' : ℂ) * Φ (ra.u A') (rc.u A'') (g n)))) =
        ((1 : ℂ) / 16) * ∫ A' in Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2,
        Complex.exp (-(π * I / 2) * ((p.1 : ℂ) * A'.1 + (p.2 : ℂ) * A'.2)) * ((χ A' : ℂ) *
          (((1 : ℂ) / 16) * ∫ A'' in Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2,
            Complex.exp (-(π * I / 2) * ((q.1 : ℂ) * A''.1 + (q.2 : ℂ) * A''.2)) *
              ((χ A'' : ℂ) * J n A' A''))) := by
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun A' => ?_)
      by_cases h1 : χ A' = 0
      · simp only [h1, Complex.ofReal_zero, zero_mul, mul_zero]
      simp only
      congr 3
      refine integral_congr_ae (Eventually.of_forall fun A'' => ?_)
      by_cases h2 : χ A'' = 0
      · simp only [h2, Complex.ofReal_zero, zero_mul, mul_zero]
      simp only
      rw [hpt n A' A'' h1 h2]
    rw [hcongr, hit]
    have hfun : (ofQuad fun A' A'' => (χ A' : ℂ) * ((χ A'' : ℂ) * J n A' A'')) =
        fun x => ∫ z, (μ z * offsetChar n (α z)) * H x z := by
      funext x
      simp only [ofQuad, hJ, hH]
      rw [← integral_const_mul, ← integral_const_mul]
      congr 1; funext z; ring
    have hw : Integrable fun z => μ z * offsetChar n (α z) := by
      refine hμi.norm.mono' (hμi.1.mul ((continuous_offsetChar n).comp_aestronglyMeasurable
        hαm.aestronglyMeasurable)) (Eventually.of_forall fun z => ?_)
      rw [norm_mul, norm_offsetChar, mul_one]
    rw [hfun, torusCoeff_integral_swap hw hHm.aestronglyMeasurable hHb hHs]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only; ring
  -- resum
  obtain ⟨C, hC⟩ := hreg
  have hmeas : ∀ m, AEStronglyMeasurable (fun z => torusCoeff (fun x => H x z) m) volume := by
    intro m
    have h : Measurable fun p : (Fin k₂ → Fin d → ℝ) × (Fin 4 → ℝ) =>
        torusChar m p.2 • H p.2 p.1 :=
      ((continuous_torusChar m).measurable.comp measurable_snd).smul hHm'
    exact ((h.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable
      ).const_smul _
  have hs : ∀ z, μ z ≠ 0 → Function.support (fun x => H x z) ⊆ cBox 4 c :=
    fun z _ x hx => hHs x z hx
  have h := hasSum_resum_pair hμi hαm.aestronglyMeasurable hα (F := fun z x => H x z)
    (fun z hz => (hC z hz).1) hc hs (fun z hz => (hC z hz).2) hmeas
  have e : (fun pq : (ℤ × ℤ) × (ℤ × ℤ) => Φ (a pq.1) (cc pq.2) (g (pq.1 + pq.2))) =
      fun pq => ∫ z, μ z * (offsetChar (pq.1 + pq.2) (α z) *
        torusCoeff (fun x => H x z) (quadIdx.symm pq)) := funext hterm
  rw [e]
  convert h using 2
  funext z
  simp only [hH, ofQuad_quadPt]

end Block

end StatMech.Ising.Scaling.Law.SepBlock
