/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepAct
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSuppModelBox
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSTangent

/-!
# The Transfer Semigroup and the Tangential Group on the Limit Law, Read on Moments

Rung TS3 of the two-block identity `TwoSepIdentity` (Z. Qiu, *Universal rotational invariance of
three-dimensional spin models*, arXiv:2612.26587, `angle.tex`, `sec:two`, eq. `(kernel)`): the
operator `P(s) U(v)` between the two slabs translates the right cluster of points.

The chart space of the moment limit carries the transfer semigroup `Q(s)`, `Qc(z)` and the
tangential group `U(v)` (`ContinuumOSShift`, `ContinuumOSCont`); it embeds isometrically into the
reflection space of the law by `J = chartToLawEₗᵢ` (`LawSuppModel`, supported-dense families). The
operators are carried over by `A ↦ J A J†`, which is multiplicative and does not increase norms.

* `carry J A`, `carry_comp`, `norm_carry_le`, `differentiableOn_carry`;
* `lawP F hT Fr z = J Qc(z) J†` (`differentiableOn_lawP`, `norm_lawP_le`) and
  `lawU F hT Fr v = J U(v) J†` (`norm_lawU_le`, `continuous_lawU_apply`): the data `Φ`, `U` of
  `qiuKernelU` with their hypotheses;
* `momentAct_lawP_lawU`: **`P(s) U(v)` acts on moments as the translation by `s n + v m`**;
* `momentAct_qiuKernelFn`: Qiu's kernel at a real angle acts as the translation by
  `gap x' n + v m` with the scalar `cutoff · b_x(u)`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.TwoSep

open MeasureTheory Filter Topology UniformSpace
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.LawSlab StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.LawL4
open StatMech.Ising.Scaling.TruncatedEvenLaw StatMech.Ising.Scaling.KernelDerivative
open StatMech.Ising.Scaling.KernelWiring
open scoped NNReal ComplexConjugate

/-! ## Carrying operators along an isometry -/

section Carry

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (J : H →ₗᵢ[ℂ] E)

/-- **An operator carried along an isometry**: `J A J†`. -/
noncomputable def carry (A : H →L[ℂ] H) : E →L[ℂ] E :=
  J.toContinuousLinearMap.comp (A.comp (ContinuousLinearMap.adjoint J.toContinuousLinearMap))

theorem adjoint_isometry_apply (x : H) :
    ContinuousLinearMap.adjoint J.toContinuousLinearMap (J x) = x := by
  refine ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact J.inner_map_map y x

theorem carry_apply (A : H →L[ℂ] H) (x : H) : carry J A (J x) = J (A x) := by
  simp only [carry, ContinuousLinearMap.comp_apply, adjoint_isometry_apply]
  rfl

theorem carry_comp (A B : H →L[ℂ] H) : (carry J A).comp (carry J B) = carry J (A.comp B) := by
  ext x
  change carry J A (J (B (ContinuousLinearMap.adjoint J.toContinuousLinearMap x))) = _
  rw [carry_apply]; rfl

theorem inner_carry_carry (A B : H →L[ℂ] H) (x y : H) :
    @inner ℂ _ _ (J x) ((carry J A).comp (carry J B) (J y)) = @inner ℂ _ _ x (A (B y)) := by
  rw [carry_comp, carry_apply, J.inner_map_map]; rfl

theorem norm_carry_le (A : H →L[ℂ] H) : ‖carry J A‖ ≤ ‖A‖ := by
  have h1 : ‖J.toContinuousLinearMap‖ ≤ 1 := J.norm_toContinuousLinearMap_le
  have h2 : ‖ContinuousLinearMap.adjoint J.toContinuousLinearMap‖ ≤ 1 := by
    rwa [LinearIsometryEquiv.norm_map]
  calc ‖carry J A‖ ≤ ‖J.toContinuousLinearMap‖ *
        (‖A‖ * ‖ContinuousLinearMap.adjoint J.toContinuousLinearMap‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖A‖ * 1) := by gcongr
    _ = ‖A‖ := by ring

theorem differentiableOn_carry {Φ : ℂ → H →L[ℂ] H} {D : Set ℂ} (h : DifferentiableOn ℂ Φ D) :
    DifferentiableOn ℂ (fun z => carry J (Φ z)) D :=
  (differentiableOn_const _).clm_comp (h.clm_comp (differentiableOn_const _))

theorem continuous_carry_apply {U : ℝ → H →L[ℂ] H} (h : ∀ w, Continuous fun v => U v w) (w : E) :
    Continuous fun v => carry J (U v) w :=
  J.continuous.comp (h _)

end Carry

/-! ## The semigroup and the tangential group on the law -/

section Law

variable {d : ℕ} {T : TestFamily d} [hd' : Fact (2 < d)] {c : ChartMirror d}
  (F : FamilyReflection T c.real) (hT : IsSuppDense T c.real) (Fr : ShiftFrame c.real)

/-- The chart space of the moment limit inside the reflection space of the law, in the `RS`
spelling. -/
noncomputable def chartJ [MomentScales d] :
    KernelHilbert (cKernel (isingMoment hd'.out) c.real) →ₗᵢ[ℂ] lawRS F :=
  chartToLawEₗᵢ F hT

/-- The reflection-positive semigroup of the Ising limit in the frame `Fr`. -/
noncomputable def isingSemi [MomentScales d]
    : RPSemigroup (KernelSpace (cKernel (isingMoment hd'.out) c.real)) :=
  osSemigroup' Fr _ hd'.out (tendsto_isingSubseq _) (isMomentLimit_isingMoment _)

/-- **Qiu's `P(z)` on the law**: the holomorphic transfer semigroup along the normal `Fr.n`. -/
noncomputable def lawP [MomentScales d] (z : ℂ) : lawRS F →L[ℂ] lawRS F :=
  carry (chartJ F hT) ((isingSemi (c := c) Fr).Qc z)

/-- **Qiu's `U(v)` on the law**: the tangential translations along `Fr.m`. -/
noncomputable def lawU [MomentScales d] (v : ℝ) : lawRS F →L[ℂ] lawRS F :=
  carry (chartJ F hT) (isingU Fr v)

theorem differentiableOn_lawP [MomentScales d] : DifferentiableOn ℂ (lawP F hT Fr) {z | 0 < z.re} :=
  differentiableOn_carry _ (isingSemi (c := c) Fr).differentiableOn_Qc

theorem norm_lawP_le [MomentScales d] {z : ℂ} (hz : 0 < z.re) : ‖lawP F hT Fr z‖ ≤ 1 :=
  (norm_carry_le _ _).trans ((isingSemi (c := c) Fr).norm_Qc_le hz)

theorem norm_lawU_le [MomentScales d] (v : ℝ) : ‖lawU F hT Fr v‖ ≤ 1 :=
  (norm_carry_le _ _).trans (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [one_mul]; exact (isingS_isingU_spec Fr).2.2.2 v w)

theorem continuous_lawU_apply [MomentScales d]
    (w : lawRS F) : Continuous fun v => lawU F hT Fr v w :=
  continuous_carry_apply _ (continuous_isingU_apply Fr) w

omit hd' in
/-- The admissible tests of a family monomial in the positive half. -/
theorem goodTests_mono {k : ℕ} {j : Fin k → ℕ} (hj : ∀ i, j i ∈ posIdx T c.real)
    (hs : ∀ i, SupportedIn (T.A (j i) : ℝ) (T.f (j i))) :
    GoodTests c.real fun i => T.f (j i) :=
  FamMono.goodTests (⟨k, j, hj⟩ : FamMono T c.real) hs

/-- The class of a family monomial is the image of its chart vector. -/
theorem halfCls_monoHalf [MomentScales d] {k : ℕ} {j : Fin k → ℕ} (hj : ∀ i, j i ∈ posIdx T c.real)
    (hs : ∀ i, SupportedIn (T.A (j i) : ℝ) (T.f (j i))) :
    halfCls F (monoHalf j hj) = chartJ F hT (hvec (CMono.of _ (goodTests_mono hj hs))) :=
  (chartToLawEₗᵢ_hvec_famTests F hT (⟨k, j, hj⟩ : FamMono T c.real) hs _).symm

/-- The classes of family monomials are real. -/
theorem lawPairRS_mono [MomentScales d] {k : ℕ} {j : Fin k → ℕ} (hj : ∀ i, j i ∈ posIdx T c.real)
    (y : lawRS F) :
    lawPairRS F (halfCls F (monoHalf j hj)) y =
      @inner ℂ (lawRS F) _ (halfCls F (monoHalf j hj)) y := by
  have h : conjOS (lawRefl F.θ) (measurePreserving_lawRefl hd'.out F) star_mem_halfV
      ((OSVec.mk (monoHalf j hj).1 (monoHalf j hj).2 :
        OSVec (reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd'.out F))
          (halfV (T := T) (posIdx T c.real) hd'.out)) : lawE F) =
      ((OSVec.mk (monoHalf j hj).1 (monoHalf j hj).2 :
        OSVec (reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd'.out F))
          (halfV (T := T) (posIdx T c.real) hd'.out)) : lawE F) := by
    rw [conjOS_coe]
    congr 1
    refine OSVec.ext' ?_
    refine Lp.ext ?_
    have h1 := (memLp_monoFun (T := T) hd'.out j).coeFn_toLp
    filter_upwards [Lp.coeFn_star ((memLp_monoFun (T := T) hd'.out j).toLp _), h1] with ω h2 h3
    change (star ((memLp_monoFun (T := T) hd'.out j).toLp _) : Lp ℂ 2 _) ω = _
    rw [h2, Pi.star_apply]
    change star ((memLp_monoFun (T := T) hd'.out j).toLp _ ω) =
      (memLp_monoFun (T := T) hd'.out j).toLp _ ω
    rw [h3]
    simp [monoFun]
  exact congrArg (fun x : lawE F => @inner ℂ (lawE F) _ x y) h

omit hd' in
/-- The time shift moves the tests of a basis vector. -/
theorem timeShift_kvec (M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ) (t : ℝ≥0)
    (a : CMono c.real) :
    timeShift Fr M t (KernelSpace.kvec a) =
      KernelSpace.kvec (CMono.shift ((t : ℝ) • Fr.n) (Fr.time_ok t) a) :=
  Finsupp.mapDomain_single

/-- **`P(t) U(v)` moves the tests of a chart vector by `t n + v m`.** -/
theorem Qc_isingU_hvec [MomentScales d] {t : ℝ≥0} (ht : 0 < t) (v : ℝ) (a : CMono c.real) :
    (isingSemi (c := c) Fr).Qc ((t : ℝ) : ℂ) (isingU Fr v (hvec a)) =
      hvec (CMono.shift ((t : ℝ) • Fr.n) (Fr.time_ok t)
        (CMono.shift (v • Fr.m) (Fr.tan_ok v) a)) := by
  rw [← (isingSemi (c := c) Fr).Q_eq_Qc t ht, isingU, tanU_hvec, hvec, RPSemigroup.Q_coe]
  exact congrArg (fun x : KernelSpace (cKernel (isingMoment hd'.out) c.real) =>
    (x : KernelHilbert (cKernel (isingMoment hd'.out) c.real)))
    (timeShift_kvec Fr (isingMoment hd'.out) t (CMono.shift (v • Fr.m) (Fr.tan_ok v) a))

/-- The pairing of two classes of family monomials around `P(t) U(v)`, as a kernel value. -/
theorem lawPairRS_lawP_lawU [MomentScales d]
    {t : ℝ≥0} (ht : 0 < t) (v : ℝ) {k₁ k₂ : ℕ} {j₁ : Fin k₁ → ℕ}
    {j₂ : Fin k₂ → ℕ} (h₁ : ∀ i, j₁ i ∈ posIdx T c.real) (h₂ : ∀ i, j₂ i ∈ posIdx T c.real)
    (hs₁ : ∀ i, SupportedIn (T.A (j₁ i) : ℝ) (T.f (j₁ i)))
    (hs₂ : ∀ i, SupportedIn (T.A (j₂ i) : ℝ) (T.f (j₂ i))) :
    lawPairRS F (halfCls F (monoHalf j₁ h₁))
      (((lawP F hT Fr (t : ℝ)).comp (lawU F hT Fr v)) (halfCls F (monoHalf j₂ h₂))) =
      (cKernel (isingMoment hd'.out) c.real (CMono.of _ (goodTests_mono h₁ hs₁))
        (CMono.shift ((t : ℝ) • Fr.n) (Fr.time_ok t)
          (CMono.shift (v • Fr.m) (Fr.tan_ok v) (CMono.of _ (goodTests_mono h₂ hs₂)))) : ℂ) := by
  rw [lawPairRS_mono, halfCls_monoHalf F hT h₁ hs₁, halfCls_monoHalf F hT h₂ hs₂]
  refine (inner_carry_carry (chartJ F hT) _ _ _ _).trans ?_
  rw [Qc_isingU_hvec Fr ht, inner_hvec]

/-- The kernel of a chart monomial and a translated one is the moment of the pair tests, in any
boxes in which these fit. -/
theorem cKernel_shift_eq_pairTests [MomentScales d] (t : ℝ≥0) (v : ℝ) {k₁ k₂ : ℕ}
    {f₁ : Fin k₁ → (Fin d → ℝ) → ℝ} {f₂ : Fin k₂ → (Fin d → ℝ) → ℝ} (h₁ : GoodTests c.real f₁)
    (h₂ : GoodTests c.real f₂) {R : Fin (k₁ + k₂) → ℕ} (hR : ∀ i, 1 ≤ R i)
    (hRs : ∀ i, SupportedIn (R i : ℝ)
      (pairTests c.real.τ f₁ f₂ ((t : ℝ) • Fr.n + v • Fr.m) i)) :
    cKernel (isingMoment hd'.out) c.real (CMono.of f₁ h₁)
        (CMono.shift ((t : ℝ) • Fr.n) (Fr.time_ok t)
          (CMono.shift (v • Fr.m) (Fr.tan_ok v) (CMono.of f₂ h₂))) =
      isingMoment hd'.out _ R (pairTests c.real.τ f₁ f₂ ((t : ℝ) • Fr.n + v • Fr.m)) := by
  have htests : pairTests c.real.τ f₁ f₂ ((t : ℝ) • Fr.n + v • Fr.m) =
      Fin.append (fun i => f₁ i ∘ c.real.τ)
        (fun i z => f₂ i (z - (t : ℝ) • Fr.n - v • Fr.m)) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [pairTests, Fin.append_left]; rfl
    · simp only [pairTests, Fin.append_right, sub_sub]
  rw [htests] at hRs ⊢
  exact isingMoment_box_eq hd'.out (cfg_one (CMono.of f₁ h₁) (CMono.shift _ (Fr.time_ok t)
    (CMono.shift _ (Fr.tan_ok v) (CMono.of f₂ h₂)))) hR (cfg_cont (CMono.of f₁ h₁)
    (CMono.shift _ (Fr.time_ok t) (CMono.shift _ (Fr.tan_ok v) (CMono.of f₂ h₂))))
    (cfg_supp Fr.τbox (CMono.of f₁ h₁) (CMono.shift _ (Fr.time_ok t)
    (CMono.shift _ (Fr.tan_ok v) (CMono.of f₂ h₂)))) hRs

/-- **The operator between the slabs acts on moments as a translation** (Qiu `sec:two`):
`𝓑([X_j], P(s) U(v) [X_k]) = M(f_j ∘ τ ++ f_k(· - (s n + v m)))`. -/
theorem momentAct_lawP_lawU [MomentScales d] {s : ℝ} (hs : 0 < s) (v : ℝ) :
    MomentAct F ((lawP F hT Fr s).comp (lawU F hT Fr v)) 1 (s • Fr.n + v • Fr.m) := by
  lift s to ℝ≥0 using hs.le
  intro k₁ k₂ j₁ j₂ h₁ h₂ hs₁ hs₂ R hR hRs
  rw [lawPairRS_lawP_lawU F hT Fr (NNReal.coe_pos.1 hs) v h₁ h₂ hs₁ hs₂, one_mul,
    cKernel_shift_eq_pairTests Fr s v _ _ hR hRs]

/-! ## Qiu's kernel at a real angle -/

/-- The gap between the slabs at the offsets `x'`: `t - 4h` with `t = u cot x - h(B_t - A_t)`. -/
noncomputable def gap (h x v : ℝ) (x' : Fin 4 → ℝ) : ℝ :=
  (v + corrU h x') * (Real.cos x / Real.sin x) - h * (x' 2 - x' 0) - 4 * h

/-- The scalar of Qiu's kernel at a real angle: cut-off times gaussian weight. -/
noncomputable def kerScal (χ : (Fin 4 → ℝ) → ℂ) (η : ℝ → ℂ) (σ m h R x v : ℝ) (x' : Fin 4 → ℝ) :
    ℂ :=
  cutoff χ η v h R x' * gaussLog ((2 * σ ^ 2)⁻¹) (Complex.log (Complex.sin x) + m)
    ((v + corrU h x' : ℝ) : ℂ)

theorem qiuKernelFn_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (Φ : ℂ → E)
    (χ : (Fin 4 → ℝ) → ℂ) (η : ℝ → ℂ) (σ m h R x v : ℝ) (x' : Fin 4 → ℝ) :
    qiuKernelFn Φ χ η σ m h R (x : ℂ) v x' =
      kerScal χ η σ m h R x v x' • Φ ((gap h x v x' : ℝ) : ℂ) := by
  rw [qiuKernelFn, kernelFn, kerScal, mul_smul]
  congr 3
  rw [corrS_apply, gap, corrU_apply]
  push_cast
  ring

variable {F}

theorem MomentAct.smul [MomentScales d] {W : lawRS F →L[ℂ] lawRS F} {κ : ℂ} {w : Fin d → ℝ}
    (h : MomentAct F W κ w) (a : ℂ) : MomentAct F (a • W) (a * κ) w := by
  intro k₁ k₂ j₁ j₂ h₁ h₂ hs₁ hs₂ R hR hRs
  rw [smul_apply, map_smul, h k₁ k₂ j₁ j₂ h₁ h₂ hs₁ hs₂ R hR hRs, smul_eq_mul, mul_assoc]

variable (F)

/-- **Qiu's kernel at a real angle acts on moments** (eq. `(kernel)`): the translation by
`gap n + v m`, with scalar `χ(A,B) η(u/R) b_x(u)`, as soon as the gap is positive where the
cut-off does not vanish. -/
theorem momentAct_qiuKernelFn [MomentScales d] (χ : (Fin 4 → ℝ) → ℂ) (η : ℝ → ℂ) (σ m h R x v : ℝ)
    (x' : Fin 4 → ℝ) (hgap : cutoff χ η v h R x' ≠ 0 → 0 < gap h x v x') :
    MomentAct F ((qiuKernelFn (lawP F hT Fr) χ η σ m h R (x : ℂ) v x').comp (lawU F hT Fr v))
      (kerScal χ η σ m h R x v x') (gap h x v x' • Fr.n + v • Fr.m) := by
  rw [qiuKernelFn_real, ContinuousLinearMap.smul_comp]
  by_cases h0 : cutoff χ η v h R x' = 0
  · intro k₁ k₂ j₁ j₂ h₁ h₂ hs₁ hs₂ R hR hRs
    simp [kerScal, h0]
  · simpa using (momentAct_lawP_lawU F hT Fr (hgap h0) v).smul (kerScal χ η σ m h R x v x')

end Law

end StatMech.Ising.Scaling.Law.TwoSep
