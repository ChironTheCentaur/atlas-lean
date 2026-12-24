/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawRealResum
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.OffsetFourierDecay

/-!
# `L⁴` Representatives of Offset Fourier Coefficients (rung R1 of the strip-vector bounds)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:odd`, `lem:cost`: the real-axis right coefficients `W_q(x)` of the chart pairing
need **local `L⁴` representatives** with `‖W_q(x)‖₄ ≤ C₁ w(q)`, `w = fourierWeight`. Qiu's route:
the moved outer vector at offset `A` is the class of a local variable `u(A)` (a product of smeared
fields), the offset coefficient is the Bochner integral `∫ e_{-q}(A) χ(A) u(A) dA` taken in `L⁴`,
and integration by parts in `A` gives the decay. This file is the abstract half of that route, with
no Ising input:

* `coeffE χ u i`: the offset coefficient of `offsetCoeff` (same normalisation and phase) for a map
  `u : ℝ² → E` into any complex normed space (`offsetCoeff_eq_coeffE`: they agree on inner product
  spaces), `coeffE_map` (commutes with continuous linear maps), `norm_coeffE_le` (the decay
  `‖coeffE χ u i‖ ≤ 4 M fourierWeight i` from `OffsetDerivs` of `χ u`), `hasSum_coeffE` (Fourier
  inversion, in any Banach space: this is the `hinvm`/`hinvp` shape of `LawRealResum`);
* `incl42 : Lp ℂ 4 μ →L[ℂ] Lp ℂ 2 μ` for a probability measure, `‖incl42‖ ≤ 1`;
* `clsL : V →L[ℂ] Completion (OSVec R V)`: the class map, `‖[a]‖ ≤ ‖a‖₂`;
* `exists_rep_offsetCoeff`: **the bridge** — if `χ(A) W(A,z)` is the class of the `L²` image of
  `χ(A) u(A)` with `u` continuous into `L⁴` and every `u(A)` (where `χ(A) ≠ 0`) in the closed
  submodule `V`, then every offset coefficient `offsetCoeff χ W q z` is the class of an `OSVec`
  whose vector is a.e. the `L⁴` coefficient `coeffE χ u q`, hence lies in `L⁴` with
  `eLpNorm _ 4 = ‖coeffE χ u q‖`;
* `hrep_of_derivs`: the `hrep` hypothesis of `LawPairing.cost_real_of_polar` (and the `hC`, `hC4`,
  `hv` hypotheses of `LawPairing.tendsto_pairing_of_offsetAverage`, same shape on either side) with
  `C₁ = 4 M`, from `OffsetDerivs` of `χ u` in `L⁴` bounded by `M` uniformly in the real height.

What stays open (rungs R2-R4 of `HANDOFF_L4REPS.md`): the concrete `u` (products of smeared fields
of rotated and shifted tests), its `OffsetDerivs` in `L⁴` (Hölder), and the identification of its
class with the transported model vector.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.LawL4

open Filter Topology UniformSpace MeasureTheory ENNReal Complex Set
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.ReflectionSemigroup.OSVec
open StatMech.Ising.Scaling.OddOrder StatMech.Ising.Scaling.AngleCharts
open StatMech.Ising.Scaling.OffsetFourierDecay StatMech.Ising.Scaling.RealAxisPairing
open StatMech.Ising.Scaling.TorusFourierDecay StatMech.Ising.Scaling.TorusInversion
open scoped NNReal Real

/-! ## Offset coefficients in a normed space -/

section Coeff

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- The offset Fourier coefficient of `χ(A) u(A)`, with the normalisation and phase of
`OddOrder.offsetCoeff`, for `u` valued in any complex normed space. -/
noncomputable def coeffE (χ : ℝ × ℝ → ℝ) (u : ℝ × ℝ → E) (i : ℤ × ℤ) : E :=
  ((1 : ℂ) / 16) • ∫ A in Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2,
    Complex.exp (-(π * I / 2) * ((i.1 : ℂ) * A.1 + (i.2 : ℂ) * A.2)) • ((χ A : ℂ) • u A)

/-- On an inner product space the two coefficients agree. -/
theorem offsetCoeff_eq_coeffE {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (χ : ℝ × ℝ → ℝ) (W : ℝ × ℝ → ℂ → H) (i : ℤ × ℤ) (z : ℂ) :
    offsetCoeff χ W i z = coeffE χ (fun A => W A z) i := rfl

theorem continuous_offsetPhase (i : ℤ × ℤ) :
    Continuous fun A : ℝ × ℝ =>
      Complex.exp (-(π * I / 2) * ((i.1 : ℂ) * A.1 + (i.2 : ℂ) * A.2)) := by
  fun_prop

theorem integrableOn_coeffE {χ : ℝ × ℝ → ℝ} {u : ℝ × ℝ → E}
    (hcont : Continuous fun A => (χ A : ℂ) • u A) (i : ℤ × ℤ) :
    IntegrableOn (fun A : ℝ × ℝ =>
      Complex.exp (-(π * I / 2) * ((i.1 : ℂ) * A.1 + (i.2 : ℂ) * A.2)) • ((χ A : ℂ) • u A))
      (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) :=
  ((continuous_offsetPhase i).smul hcont).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

/-- The coefficients commute with continuous linear maps. -/
theorem coeffE_map [CompleteSpace E] [CompleteSpace G] (J : E →L[ℂ] G) {χ : ℝ × ℝ → ℝ}
    {u : ℝ × ℝ → E} (hcont : Continuous fun A => (χ A : ℂ) • u A) (i : ℤ × ℤ) :
    coeffE χ (fun A => J (u A)) i = J (coeffE χ u i) := by
  simp only [coeffE, map_smul]
  rw [← J.integral_comp_comm (integrableOn_coeffE hcont i)]
  simp only [map_smul]

theorem coeffE_eq_squareCoeff (χ : ℝ × ℝ → ℝ) (u : ℝ × ℝ → E) (i : ℤ × ℤ) :
    coeffE χ u i = ((1 : ℂ) / 16) • squareCoeff (fun A => (χ A : ℂ) • u A) i := by
  rw [coeffE, squareCoeff, square]
  congr 2; ext A
  rw [phase, phase, ← Complex.exp_add]
  congr 2; ring

/-- **The decay** `‖coeffE χ u i‖ ≤ 4 M fourierWeight i` from the mixed `(2,2)` offset derivatives
of `χ u` (integration by parts in `A`, `OffsetFourierDecay.norm_squareCoeff_le`). -/
theorem norm_coeffE_le [CompleteSpace E] {χ : ℝ × ℝ → ℝ} {u : ℝ × ℝ → E}
    (d : OffsetDerivs fun A => (χ A : ℂ) • u A) {M : ℝ} (hM : d.Bound M) (i : ℤ × ℤ) :
    ‖coeffE χ u i‖ ≤ 4 * M * fourierWeight i := by
  rw [coeffE_eq_squareCoeff]; exact norm_squareCoeff_le d hM i

/-- The coefficients are the torus coefficients of the transported function (as
`RealAxisPairing.offsetCoeff_eq_torusCoeff`, for any normed space). -/
theorem coeffE_eq_torusCoeff {χ : ℝ × ℝ → ℝ} {u : ℝ × ℝ → E} {c : ℝ} (hc : c < 2)
    (hs : Function.support (fun A => (χ A : ℂ) • u A) ⊆ Icc (-c) c ×ˢ Icc (-c) c)
    (n : Fin 2 → ℤ) :
    coeffE χ u (idxEquiv n) = torusCoeff (fun x => (χ (toPair x) : ℂ) • u (toPair x)) n := by
  set g : ℝ × ℝ → E := fun A => (χ A : ℂ) • u A
  have hset : ∫ A in Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2,
      Complex.exp (-(π * I / 2) * (((idxEquiv n).1 : ℂ) * A.1 + ((idxEquiv n).2 : ℂ) * A.2)) •
        g A =
      ∫ A, Complex.exp (-(π * I / 2) *
        (((idxEquiv n).1 : ℂ) * A.1 + ((idxEquiv n).2 : ℂ) * A.2)) • g A := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun A hA => ?_
    have : g A = 0 := by
      by_contra h
      apply hA
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hs h
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    simp [this]
  have hmp := (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  have htr : ∫ x : Fin 2 → ℝ, torusChar n x • g (toPair x) =
      ∫ A, Complex.exp (-(π * I / 2) *
        (((idxEquiv n).1 : ℂ) * A.1 + ((idxEquiv n).2 : ℂ) * A.2)) • g A := by
    simp_rw [torusChar_eq]
    exact hmp.integral_comp'
      (fun A => Complex.exp (-(π * I / 2) *
        (((idxEquiv n).1 : ℂ) * A.1 + ((idxEquiv n).2 : ℂ) * A.2)) • g A)
  rw [coeffE, torusCoeff]
  change ((1 : ℂ) / 16) • (∫ A in Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2, _ • g A) = _
  rw [hset, ← htr, ← Complex.coe_smul]
  norm_num
  rfl

/-- **Fourier inversion in the offset, in any Banach space** (as
`RealAxisPairing.hasSum_offsetCoeff`): the shape of `hinvm`/`hinvp` in
`LawPairing.tendsto_pairing_of_offsetAverage` with `E = Lp ℂ 4 μ`. -/
theorem hasSum_coeffE [CompleteSpace E] {χ : ℝ × ℝ → ℝ} {u : ℝ × ℝ → E} {c : ℝ} (hc : c < 2)
    (hcont : Continuous fun A => (χ A : ℂ) • u A)
    (hs : Function.support (fun A => (χ A : ℂ) • u A) ⊆ Icc (-c) c ×ˢ Icc (-c) c)
    (hsum : Summable fun p => ‖coeffE χ u p‖) {A : ℝ × ℝ} (hA1 : |A.1| < 2) (hA2 : |A.2| < 2) :
    HasSum (fun p => offsetChar p A • coeffE χ u p) ((χ A : ℂ) • u A) := by
  set F : (Fin 2 → ℝ) → E := fun x => (χ (toPair x) : ℂ) • u (toPair x)
  have hFc : Continuous F := hcont.comp (by unfold toPair; fun_prop)
  have hFs : Function.support F ⊆ cBox 2 c := by
    intro x hx
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hs hx
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp_all [toPair]
  have hFsum : Summable fun n => ‖torusCoeff F n‖ := by
    have := (idxEquiv.summable_iff (f := fun p => ‖coeffE χ u p‖)).2 hsum
    refine this.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [coeffE_eq_torusCoeff hc hs n]
  let x : Fin 2 → ℝ := ![A.1, A.2]
  have hx : ∀ i, |x i| < 2 := by
    intro i; fin_cases i <;> simpa [x]
  have h := hasSum_torusCoeff hFc hc hFs hFsum hx
  have hxA : toPair x = A := by simp [toPair, x]
  have hFx : F x = (χ A : ℂ) • u A := by simp only [F, hxA]
  rw [hFx] at h
  rw [← idxEquiv.hasSum_iff]
  refine h.congr_fun fun n => ?_
  simp only [Function.comp_apply]
  rw [torusChar_neg_eq, hxA, coeffE_eq_torusCoeff hc hs n]

/-- Summability of the coefficient norms from the weighted bound. -/
theorem summable_norm_coeffE {χ : ℝ × ℝ → ℝ} {u : ℝ × ℝ → E} {C : ℝ}
    (h : ∀ p, ‖coeffE χ u p‖ ≤ C * fourierWeight p) : Summable fun p => ‖coeffE χ u p‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h (summable_fourierWeight.mul_left C)

end Coeff

/-! ## `L⁴` inside `L²` and the class map -/

section Incl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem eLpNorm_two_le_four {f : Ω → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ≤ eLpNorm f 4 μ := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := 4) (μ := μ) (by norm_num) hf
  rwa [measure_univ, ENNReal.one_rpow, mul_one] at h

theorem memLp_two_of_four (f : Lp ℂ 4 μ) : MemLp (f : Ω → ℂ) 2 μ :=
  (Lp.memLp f).mono_exponent (by norm_num)

/-- `L⁴ ⊆ L²` as a linear map (probability measure). -/
noncomputable def incl42ₗ : Lp ℂ 4 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := (memLp_two_of_four f).toLp f
  map_add' f g := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_two_of_four (f + g)), Lp.coeFn_add f g,
      Lp.coeFn_add ((memLp_two_of_four f).toLp f) ((memLp_two_of_four g).toLp g),
      MemLp.coeFn_toLp (memLp_two_of_four f), MemLp.coeFn_toLp (memLp_two_of_four g)]
      with ω h1 h2 h3 h4 h5
    rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5]
  map_smul' c f := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_two_of_four (c • f)), Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((memLp_two_of_four f).toLp f), MemLp.coeFn_toLp (memLp_two_of_four f)]
      with ω h1 h2 h3 h4
    rw [h1, h2, RingHom.id_apply, h3, Pi.smul_apply, Pi.smul_apply, h4]

theorem coeFn_incl42ₗ (f : Lp ℂ 4 μ) : (incl42ₗ f : Ω → ℂ) =ᵐ[μ] f :=
  MemLp.coeFn_toLp (memLp_two_of_four f)

theorem norm_incl42ₗ_le (f : Lp ℂ 4 μ) : ‖incl42ₗ f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_incl42ₗ f)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_two_le_four (Lp.aestronglyMeasurable f))

/-- **`L⁴ ⊆ L²`** as a continuous linear map of norm `≤ 1`. -/
noncomputable def incl42 : Lp ℂ 4 μ →L[ℂ] Lp ℂ 2 μ :=
  incl42ₗ.mkContinuous 1 norm_incl42ₗ_le

theorem coeFn_incl42 (f : Lp ℂ 4 μ) : (incl42 f : Ω → ℂ) =ᵐ[μ] f := coeFn_incl42ₗ f

/-- The `L⁴` norm of an `L⁴` element, as an `eLpNorm`. -/
theorem eLpNorm_incl42 (f : Lp ℂ 4 μ) :
    eLpNorm (incl42 f : Ω → ℂ) 4 μ = ENNReal.ofReal ‖f‖ := by
  rw [eLpNorm_congr_ae (coeFn_incl42 f), Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]

theorem memLp_incl42 (f : Lp ℂ 4 μ) : MemLp (incl42 f : Ω → ℂ) 4 μ :=
  (Lp.memLp f).ae_eq (coeFn_incl42 f).symm

end Incl

section Class

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {R : F →ₗᵢ[ℂ] F} {V : Submodule ℂ F} [Fact ((∀ x, R (R x) = x) ∧ IsRP R V)]

/-- The identification `V → OSVec R V` as a linear map. -/
def toOSₗ : V →ₗ[ℂ] OSVec R V where
  toFun a := OSVec.mk a.1 a.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem norm_toOSₗ_le (a : V) : ‖toOSₗ (R := R) a‖ ≤ 1 * ‖a‖ := by
  rw [one_mul]; exact OSVec.norm_le _

/-- **The class map** `V →L[ℂ] Completion (OSVec R V)`, `a ↦ [a]`, of norm `≤ 1`. -/
noncomputable def clsL : V →L[ℂ] Completion (OSVec R V) :=
  (Completion.toComplL : OSVec R V →L[ℂ] Completion (OSVec R V)).comp
    ((toOSₗ (R := R)).mkContinuous 1 norm_toOSₗ_le)

theorem clsL_apply (a : V) :
    clsL (R := R) a = ((OSVec.mk (R := R) a.1 a.2 : OSVec R V) : Completion (OSVec R V)) := rfl

end Class

/-! ## The bridge: offset coefficients of classes of `L⁴` variables -/

section Bridge

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {R : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ} {V : Submodule ℂ (Lp ℂ 2 μ)}
  [Fact ((∀ x, R (R x) = x) ∧ IsRP R V)]

/-- **The `L⁴` bridge.** Let `V` be closed, `u : ℝ² → L⁴` with `χ u` continuous, `u(A) ∈ V`
wherever `χ(A) ≠ 0`, and `W(A,z) = [u(A)]` there (on the square). Then the offset coefficient
`offsetCoeff χ W q z` is the class of a local vector which is a.e. the `L⁴` coefficient
`coeffE χ u q`; in particular it lies in `L⁴` with `eLpNorm _ 4 = ‖coeffE χ u q‖`. -/
theorem exists_rep_offsetCoeff (hV : IsClosed (V : Set (Lp ℂ 2 μ))) {χ : ℝ × ℝ → ℝ}
    {u : ℝ × ℝ → Lp ℂ 4 μ} (hcont : Continuous fun A => (χ A : ℂ) • u A)
    (hu : ∀ A, χ A ≠ 0 → incl42 (u A) ∈ V) {W : ℝ × ℝ → ℂ → Completion (OSVec R V)} {z : ℂ}
    (hW : ∀ A ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2, ∀ h : χ A ≠ 0,
      W A z = ((OSVec.mk (R := R) (incl42 (u A)) (hu A h) : OSVec R V) :
        Completion (OSVec R V)))
    (q : ℤ × ℤ) :
    ∃ Wq : OSVec R V, (Wq : Completion (OSVec R V)) = offsetCoeff χ W q z ∧
      (Wq.vec : Ω → ℂ) =ᵐ[μ] ((coeffE χ u q : Lp ℂ 4 μ) : Ω → ℂ) ∧ MemLp (Wq.vec : Ω → ℂ) 4 μ ∧
      eLpNorm (Wq.vec : Ω → ℂ) 4 μ = ENNReal.ofReal ‖coeffE χ u q‖ := by
  have : CompleteSpace V := hV.completeSpace_coe
  have hmem : ∀ A, incl42 ((χ A : ℂ) • u A) ∈ V := fun A => by
    by_cases h : χ A = 0
    · simp [h, V.zero_mem]
    · rw [map_smul]; exact V.smul_mem _ (hu A h)
  set g : ℝ × ℝ → V := fun A => ⟨incl42 ((χ A : ℂ) • u A), hmem A⟩ with hg
  have hgc : Continuous g := (incl42.continuous.comp hcont).subtype_mk _
  -- the class of `g A` is `χ(A) W(A,z)` on the square
  have hgW : ∀ A ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2,
      Complex.exp (-(π * I / 2) * ((q.1 : ℂ) * A.1 + (q.2 : ℂ) * A.2)) • ((χ A : ℂ) • W A z) =
      Complex.exp (-(π * I / 2) * ((q.1 : ℂ) * A.1 + (q.2 : ℂ) * A.2)) •
        (((1 : ℝ × ℝ → ℝ) A : ℂ) • clsL (R := R) (g A)) := by
    intro A hA
    congr 1
    simp only [Pi.one_apply, Complex.ofReal_one, one_smul]
    by_cases h : χ A = 0
    · rw [h, Complex.ofReal_zero, zero_smul]
      have : g A = 0 := Subtype.ext (by simp [hg, h])
      rw [this, map_zero]
    · rw [hW A hA h, clsL_apply]
      have : (OSVec.mk (R := R) (g A).1 (g A).2 : OSVec R V) =
          (χ A : ℂ) • OSVec.mk (R := R) (incl42 (u A)) (hu A h) :=
        OSVec.ext' (by
          change incl42 ((χ A : ℂ) • u A) = ((χ A : ℂ) • _ : OSVec R V).vec
          rw [OSVec.vec_smul, OSVec.vec_mk, map_smul])
      rw [this, Completion.coe_smul]
  have hcoef : offsetCoeff χ W q z = clsL (R := R) (coeffE 1 g q) := by
    rw [offsetCoeff_eq_coeffE, coeffE, setIntegral_congr_fun
      (measurableSet_Icc.prod measurableSet_Icc) hgW, ← coeffE,
      coeffE_map (clsL (R := R)) (by simpa using hgc)]
  -- the value of the `V`-coefficient
  have hval : ((coeffE 1 g q : V) : Lp ℂ 2 μ) = incl42 (coeffE χ u q) := by
    have h1 := coeffE_map (V.subtypeL) (χ := 1) (u := g) (by simpa using hgc) q
    have h2 := coeffE_map (incl42 (μ := μ)) (χ := χ) (u := u) hcont q
    calc ((coeffE 1 g q : V) : Lp ℂ 2 μ) = V.subtypeL (coeffE 1 g q) := rfl
      _ = coeffE 1 (fun A => V.subtypeL (g A)) q := h1.symm
      _ = coeffE χ (fun A => incl42 (u A)) q := by
        simp only [coeffE, Pi.one_apply, Complex.ofReal_one, one_smul, Submodule.subtypeL_apply,
          hg, map_smul]
      _ = incl42 (coeffE χ u q) := h2
  refine ⟨OSVec.mk (incl42 (coeffE χ u q)) (hval ▸ (coeffE 1 g q).2), ?_, ?_, ?_, ?_⟩
  · rw [hcoef, clsL_apply]
    congr 1
    exact OSVec.ext' hval.symm
  · exact coeFn_incl42 _
  · exact memLp_incl42 _
  · exact eLpNorm_incl42 _

/-- **`hrep` from offset derivatives** — the shape of `LawPairing.cost_real_of_polar`'s `hrep`
(and of `hC`, `hC4`, `hv` in `LawPairing.tendsto_pairing_of_offsetAverage`): given, for every real
height `x` in a set `S`, an `L⁴`-valued `u x` as in `exists_rep_offsetCoeff` whose cutoff product
has `OffsetDerivs` bounded by `M`, every coefficient `offsetCoeff χ W q x` has a local `L⁴`
representative with `‖·‖₄ ≤ 4 M fourierWeight q`, a.e. equal to the `L⁴` coefficient. -/
theorem hrep_of_derivs (hV : IsClosed (V : Set (Lp ℂ 2 μ))) {χ : ℝ × ℝ → ℝ} {S : Set ℝ}
    {u : ℝ → ℝ × ℝ → Lp ℂ 4 μ} (hu : ∀ x ∈ S, ∀ A, χ A ≠ 0 → incl42 (u x A) ∈ V)
    (D : ∀ x ∈ S, OffsetDerivs fun A => (χ A : ℂ) • u x A) {M : ℝ}
    (hM : ∀ x (hx : x ∈ S), (D x hx).Bound M)
    {W : ℝ × ℝ → ℂ → Completion (OSVec R V)}
    (hW : ∀ x (hx : x ∈ S), ∀ A ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2, ∀ h : χ A ≠ 0,
      W A x = ((OSVec.mk (R := R) (incl42 (u x A)) (hu x hx A h) : OSVec R V) :
        Completion (OSVec R V)))
    (q : ℤ × ℤ) (x : ℝ) (hx : x ∈ S) :
    ∃ Wq : OSVec R V, (Wq : Completion (OSVec R V)) = offsetCoeff χ W q x ∧
      (Wq.vec : Ω → ℂ) =ᵐ[μ] ((coeffE χ (u x) q : Lp ℂ 4 μ) : Ω → ℂ) ∧ MemLp (Wq.vec : Ω → ℂ) 4 μ ∧
      eLpNorm (Wq.vec : Ω → ℂ) 4 μ ≤ ENNReal.ofReal (4 * M * fourierWeight q) := by
  obtain ⟨Wq, h1, h2, h3, h4⟩ := exists_rep_offsetCoeff hV (D x hx).cont (hu x hx)
    (W := W) (z := (x : ℂ)) (hW x hx) q
  exact ⟨Wq, h1, h2, h3, h4.trans_le (ENNReal.ofReal_le_ofReal
    (norm_coeffE_le (D x hx) (hM x hx) q))⟩

end Bridge

end StatMech.Ising.Scaling.LawL4
