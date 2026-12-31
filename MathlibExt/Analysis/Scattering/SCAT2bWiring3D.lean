/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D
public import MathlibExt.Analysis.Scattering.ScatCommutatorBound3D
public import MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D

/-!
# Wiring SCAT-2b into the absorption rungs (tensor rigidity, rung W-A)

SCAT-2b (`ScatteringTensorFrozenKernel3D`) proves the frozen normal kernel `K_{ij}` decays like
`e^{-(F/4)|Δ|}|Δ|⁻²` with gradient `|Δ|⁻³`, has symbol `a_N(2πν)` with `|a_N(ζ)| ≤ C/⟨ζ⟩`, and
gives the two-sided `L² ↔ H¹_F` equivalences for `A_F` and for `N_frozen` on solenoidal fields.
This file discharges, from those exports, the hypotheses the absorption rungs named for it.

## Main results

* (a) `frozenKernel_frozenNormal`: every entry `(x, y) ↦ K_{ij}(y - x)` is in 4b′'s class
  `FrozenKernel` with rate `F/4` and one constant `A` for all admissible bends;
  `frozenNormal_commutator_bound`: so `scat_commutator_bound` holds for the true frozen kernel
  (replacing REVIEW_1685 G2's `K = 0` witness). Needed and proved here:
  `differentiableAt_frozenNormalKernel` (`Δ ≠ 0`; SCAT-2b exports only the axis case) and
  `measurable_frozenNormalKernel`.
* (b) `frozenEntry_l2_h1`: each entry operator `T_{ij} u = ∫ K_{ij}(y - x) u(y) dy` on `L²(ℝ³; ℂ)`
  has `‖T_{ij} u‖ ≤ ‖K_{ji}‖₁ ‖u‖` (Schur) and the weak bound `‖⟪∂ᵥψ, T_{ij} u⟫‖ ≤ C ‖v‖ ‖u‖ ‖ψ‖`
  against Schwartz `ψ`, with `C` uniform; `frozenEntry_h1`: hence
  `∫ (1 + π²|ξ|²) |𝓕(T_{ij} u)|² ≤ ‖T_{ij} u‖² + 3 C² ‖u‖² / 4`. Route: the transpose identity
  `transpose_entry_eq` (`K_{ij}(-Δ) = K_{ji}(Δ)`), `fourier_frozenNormalOp`, the entry bound
  `norm_scatNormalMatSym_le` from `scatNormalOpSym_upper_bound`, `|2π⟨ν, v⟩| ≤ ⟨2πν⟩ ‖v‖`, and
  Plancherel on `L¹ ∩ L²`.
* (c) `FrozenStarOp` and `frozenStarOp`: the frozen `(★op)` (two-sided `L² ↔ H¹_F` for `A_F`,
  and for `N_frozen` on solenoidal fields, uniform over bends) from `frozenFullOp_l2_h1_equiv`
  and `frozenNormalOp_solenoidal_equiv`.

## Conventions (checked against #1683 and #1679)

Basis of `Sym²` (`√2` off the diagonal), Mathlib's `𝓕` and `⟨ζ⟩ = √(F² + |2πν|²)` agree. The `H¹`
weights differ only by constants: SCAT-2b uses `F² + |2πν|²`, 4b′ uses `1 + π²|ξ|²`, 4d1a uses
`H1Ball` (`L²` and unweighted weak derivatives). All three are frozen, Lebesgue, box coordinates;
#1683's weighted `L2F` is moved to the chart in 4f (REVIEW_1685 G1).

## What is left to 4f

4d1a's `hK` asks `H1Ball` for real `u` and `C¹` test functions supported in a ball. (b) gives
the Schwartz-test weak form; the mollification to `C¹` tests is 4f's step, as 4d1a's own
documentation assigns it. `(★op)` is stated for Schwartz fields; the density step to `L²`
(REVIEW_1677) is 4f's too.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016)).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SCAT2bWiring3D

open Real MeasureTheory Set Filter FourierTransform
open scoped Topology SchwartzMap
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D

/-! ## Differentiability of the frozen kernel off the axis -/

lemma differentiableAt_kernelTensorVec {f g h : E3 → ℝ} {Δ : E3} (hf : DifferentiableAt ℝ f Δ)
    (hg : DifferentiableAt ℝ g Δ) (hh : DifferentiableAt ℝ h Δ) (i : Fin 6) :
    DifferentiableAt ℝ (fun Δ => kernelTensorVec (f Δ) (g Δ) (h Δ) i) Δ := by
  fin_cases i <;> simp only [kernelTensorVec] <;> fun_prop

/-- On the unit circle the bend is at least `κ_min`. -/
lemma bendForm_ge_of_unit {a₁ a₂ b κ_min κ_max w₁ w₂ : ℝ}
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (hw : w₁ ^ 2 + w₂ ^ 2 = 1) : κ_min ≤ bendForm a₁ a₂ b w₁ w₂ := by
  set z : ℂ := ⟨w₁, w₂⟩
  have hn : ‖z‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [z, hw]
  have hz : z ≠ 0 := by intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
  have hc : Real.cos (Complex.arg z) = w₁ := by rw [Complex.cos_arg hz, hn, div_one]
  have hs : Real.sin (Complex.arg z) = w₂ := by rw [Complex.sin_arg, hn, div_one]
  simpa [hc, hs] using (hbend (Complex.arg z)).1

/-- **The frozen kernel is differentiable away from `0`** (off the axis by the closed form, on
the punctured axis by `hasFDerivAt_frozenNormalKernel_axis`). -/
theorem differentiableAt_frozenNormalKernel
    {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (i j : Fin 6) {Δ : E3} (hΔ : Δ ≠ 0) :
    DifferentiableAt ℝ (frozenNormalKernel F a₁ a₂ b S χ i j) Δ := by
  by_cases haxis : Δ 1 ^ 2 + Δ 2 ^ 2 = 0
  · exact (hasFDerivAt_frozenNormalKernel_axis hF hκmin hS hbend hχ i j hΔ haxis).differentiableAt
  set rq : E3 → ℝ := fun Δ => Δ 1 ^ 2 + Δ 2 ^ 2
  set rr : E3 → ℝ := fun Δ => Real.sqrt (rq Δ)
  set w₁ : E3 → ℝ := fun Δ => Δ 1 / rr Δ
  set w₂ : E3 → ℝ := fun Δ => Δ 2 / rr Δ
  set κ : E3 → ℝ := fun Δ => bendForm a₁ a₂ b (w₁ Δ) (w₂ Δ)
  set u : E3 → ℝ := fun Δ => Δ 0 / rr Δ
  set G : E3 → ℝ := fun Δ =>
    (chiMoment F S χ (κ Δ) / (κ Δ * rq Δ)) *
      Real.exp (-F * (u Δ ^ 2 / (2 * κ Δ) + κ Δ * rq Δ / 2)) *
      kernelTensorVec (u Δ - κ Δ * rr Δ) (w₁ Δ) (w₂ Δ) i *
      kernelTensorVec (u Δ + κ Δ * rr Δ) (w₁ Δ) (w₂ Δ) j
  have hopen : IsOpen {Δ : E3 | Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0} :=
    isOpen_ne_fun (by fun_prop : Continuous fun Δ : E3 => Δ 1 ^ 2 + Δ 2 ^ 2) continuous_const
  have heq : frozenNormalKernel F a₁ a₂ b S χ i j =ᶠ[𝓝 Δ] G := by
    filter_upwards [hopen.mem_nhds haxis] with Δ' h'
    simp only [frozenNormalKernel, G, κ, w₁, w₂, u, rr, rq]
    rw [if_neg h']
  refine (DifferentiableAt.congr_of_eventuallyEq ?_ heq)
  have hrq0 : rq Δ ≠ 0 := haxis
  have hrq : 0 < rq Δ := lt_of_le_of_ne (by positivity) (Ne.symm hrq0)
  have hrr : 0 < rr Δ := Real.sqrt_pos.2 hrq
  have hdrq : DifferentiableAt ℝ rq Δ := by fun_prop
  have hdrr : DifferentiableAt ℝ rr Δ := hdrq.sqrt hrq0
  have hdw₁ : DifferentiableAt ℝ w₁ Δ := by
    have : DifferentiableAt ℝ (fun Δ : E3 => Δ 1) Δ := by fun_prop
    exact this.mul (hdrr.inv hrr.ne')
  have hdw₂ : DifferentiableAt ℝ w₂ Δ := by
    have : DifferentiableAt ℝ (fun Δ : E3 => Δ 2) Δ := by fun_prop
    exact this.mul (hdrr.inv hrr.ne')
  have hdu : DifferentiableAt ℝ u Δ := by
    have : DifferentiableAt ℝ (fun Δ : E3 => Δ 0) Δ := by fun_prop
    exact this.mul (hdrr.inv hrr.ne')
  have hdκ : DifferentiableAt ℝ κ Δ := by
    simp only [κ, bendForm]; fun_prop
  have hw : w₁ Δ ^ 2 + w₂ Δ ^ 2 = 1 := by
    simp only [w₁, w₂, div_pow, ← add_div, rr, Real.sq_sqrt hrq.le]; exact div_self hrq0
  have hκ : 0 < κ Δ := lt_of_lt_of_le hκmin (bendForm_ge_of_unit hbend hw)
  have hdχ : DifferentiableAt ℝ (fun Δ => chiMoment F S χ (κ Δ)) Δ :=
    (hasDerivAt_chiMoment hF hS hκ hχ).differentiableAt.comp Δ hdκ
  have hden : κ Δ * rq Δ ≠ 0 := (mul_pos hκ hrq).ne'
  have h2κ : 2 * κ Δ ≠ 0 := by positivity
  have hd1 : DifferentiableAt ℝ (fun Δ => chiMoment F S χ (κ Δ) / (κ Δ * rq Δ)) Δ :=
    hdχ.mul ((hdκ.mul hdrq).inv hden)
  have hd2 : DifferentiableAt ℝ (fun Δ => Real.exp (-F * (u Δ ^ 2 / (2 * κ Δ) +
      κ Δ * rq Δ / 2))) Δ := by
    have : DifferentiableAt ℝ (fun Δ => u Δ ^ 2 / (2 * κ Δ)) Δ :=
      (hdu.pow 2).mul ((hdκ.const_mul 2).inv h2κ)
    have h3 : DifferentiableAt ℝ (fun Δ => κ Δ * rq Δ / 2) Δ := by
      have := (hdκ.mul hdrq).mul_const (2 : ℝ)⁻¹
      simp only [div_eq_mul_inv]
      exact this
    exact ((this.add h3).const_mul (-F)).exp
  exact ((hd1.mul hd2).mul
    (differentiableAt_kernelTensorVec (hdu.sub (hdκ.mul hdrr)) hdw₁ hdw₂ i)).mul
    (differentiableAt_kernelTensorVec (hdu.add (hdκ.mul hdrr)) hdw₁ hdw₂ j)


lemma measurable_frozenNormalKernel
    {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (i j : Fin 6) :
    Measurable (frozenNormalKernel F a₁ a₂ b S χ i j) :=
  measurable_of_continuousOn_compl_singleton 0 fun _ hΔ =>
    (differentiableAt_frozenNormalKernel hF hκmin hS hbend hχ i j
      hΔ).continuousAt.continuousWithinAt

lemma frozenNormalKernel_zero (F a₁ a₂ b S : ℝ) (χ : ℝ → ℝ) (i j : Fin 6) :
    frozenNormalKernel F a₁ a₂ b S χ i j 0 = 0 := by
  simp [frozenNormalKernel]

/-! ## (a) The frozen normal kernel is in 4b′'s class `FrozenKernel` -/

open MathlibExt.Analysis.Scattering.ScatCommutatorBound3D (FrozenKernel)
open MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D (decayProf)

/-- The `(i, j)` entry of the frozen normal operator `(N u)_i(x) = Σ_j ∫ K_{ij}(y - x) u_j(y) dy`,
as a two-point kernel. -/
def frozenK2 (F a₁ a₂ b S : ℝ) (χ : ℝ → ℝ) (i j : Fin 6) (x y : E3) : ℂ :=
  ((frozenNormalKernel F a₁ a₂ b S χ i j (y - x) : ℝ) : ℂ)

/-- Its `x`-derivative, `-D K_{ij}(y - x)`. -/
def frozenK2' (F a₁ a₂ b S : ℝ) (χ : ℝ → ℝ) (i j : Fin 6) (x y : E3) : E3 →L[ℝ] ℂ :=
  -(Complex.ofRealCLM.comp (fderiv ℝ (frozenNormalKernel F a₁ a₂ b S χ i j) (y - x)))

lemma decayProf_two_eq {c : ℝ} {z : E3} :
    decayProf c 2 z = Real.exp (-c * ‖z‖) / ‖z‖ ^ 2 := by
  rw [decayProf, Real.rpow_neg (norm_nonneg _), show (2 : ℝ) = (2 : ℕ) by norm_num,
    Real.rpow_natCast, div_eq_mul_inv]

lemma decayProf_three_eq {c : ℝ} {z : E3} :
    decayProf c 3 z = Real.exp (-c * ‖z‖) / ‖z‖ ^ 3 := by
  rw [decayProf, Real.rpow_neg (norm_nonneg _), show (3 : ℝ) = (3 : ℕ) by norm_num,
    Real.rpow_natCast, div_eq_mul_inv]

/-- **(a)** Every entry of the frozen normal kernel lies in `FrozenKernel` with decay rate `F/4`
and one constant `A` uniform over the admissible bends: the SCAT-2 hypothesis of 4b′'s
`scat_commutator_bound` is discharged for the true frozen kernel (not only `K = 0`). -/
theorem frozenKernel_frozenNormal
    {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hS : 0 < S)
    {χ : ℝ → ℝ} (hχ : Continuous χ) :
    ∃ A > 0, ∀ (a₁ a₂ b : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      ∀ i j : Fin 6, FrozenKernel (frozenK2 F a₁ a₂ b S χ i j) (frozenK2' F a₁ a₂ b S χ i j)
        A (F / 4) := by
  obtain ⟨C₁, hC₁, h₁⟩ := abs_frozenNormalKernel_le hF hκmin hκle hS hχ
  obtain ⟨C₂, hC₂, h₂⟩ := norm_fderiv_frozenNormalKernel_le hF hκmin hκle hS hχ
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun a₁ a₂ b hbend i j => ?_⟩
  have hmK := measurable_frozenNormalKernel hF hκmin hS hbend hχ i j
  have hsub : Measurable fun p : E3 × E3 => p.2 - p.1 := measurable_snd.sub measurable_fst
  refine ⟨by positivity, (lt_max_of_lt_left hC₁).le, ?_, fun v => ?_, fun x y hxy => ?_,
    fun x y => ?_, fun x y hxy => ?_⟩
  · exact Complex.measurable_ofReal.comp (hmK.comp hsub)
  · have := (measurable_fderiv_apply_const ℝ (frozenNormalKernel F a₁ a₂ b S χ i j) v).comp hsub
    simpa [frozenK2', Function.comp_def] using Complex.measurable_ofReal.comp this
  · have hne : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
    have hK := (differentiableAt_frozenNormalKernel hF hκmin hS hbend hχ i j hne).hasFDerivAt
    have hl : HasFDerivAt (fun x : E3 => y - x) (-ContinuousLinearMap.id ℝ E3) x := by
      simpa using (hasFDerivAt_id x).const_sub y
    have := Complex.ofRealCLM.hasFDerivAt.comp x (hK.comp x hl)
    refine this.congr_fderiv ?_
    ext w
    simp [frozenK2']
  · by_cases hxy : x = y
    · subst hxy
      simp only [frozenK2, sub_self, frozenNormalKernel_zero, Complex.ofReal_zero, norm_zero]
      exact mul_nonneg (lt_max_of_lt_left hC₁).le (by unfold decayProf; positivity)
    · have hne : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
      rw [frozenK2, Complex.norm_real, Real.norm_eq_abs, decayProf_two_eq, norm_sub_rev x y]
      refine ((h₁ a₁ a₂ b hbend i j _ hne).trans_eq (mul_div_assoc _ _ _)).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hne : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
    rw [frozenK2', norm_neg, decayProf_three_eq, norm_sub_rev x y]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [Complex.ofRealCLM_norm, one_mul]
    refine ((h₂ a₁ a₂ b hbend i j _ hne).trans_eq (mul_div_assoc _ _ _)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

open MathlibExt.Analysis.Scattering.ScatCommutatorBound3D in
/-- **4b′ for the true frozen kernel**: on each box of rung 4a's partition, the commutator of the
cut-off with every entry of the frozen normal operator maps `L²` to `H¹` with norm `O(A/R)`, with
`A` uniform over admissible bends and decay rate `c = F/4`. Replaces the `K = 0` witness. -/
theorem frozenNormal_commutator_bound
    {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hS : 0 < S)
    {χ : ℝ → ℝ} (hχ : Continuous χ) :
    ∃ A > 0, ∃ Cg > 0, ∀ R : ℝ, 0 < R → ∀ j : MathlibExt.Analysis.Scattering.ScatBoxPartition3D.Idx,
      ∃ hφ : CutOff (MathlibExt.Analysis.Scattering.ScatBoxPartition3D.phiOf (4 * R / 3) j ∘
        boxMap (MathlibExt.Analysis.Scattering.ScatBoxPartition3D.baseOf (4 * R / 3) j)) 1 (Cg / R),
      ∀ (a₁ a₂ b : ℝ) (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) (i k : Fin 6),
      ∃ h : FrozenKernel (frozenK2 F a₁ a₂ b S χ i k) (frozenK2' F a₁ a₂ b S χ i k) A (F / 4),
      ∀ u : Lp (α := E3) ℂ 2,
        ‖h.comm hφ u‖ ≤ 2 * (4 * π / (F / 4) ^ 2) * (2 * (Cg / R) * A) * ‖u‖ := by
  obtain ⟨A, hA, hK⟩ := frozenKernel_frozenNormal hF hκmin hκle hS hχ
  obtain ⟨Cg, hCg, hb⟩ := scat_commutator_bound
  refine ⟨A, hA, Cg, hCg, fun R hR j => ?_⟩
  obtain ⟨hφ, hφb⟩ := hb R hR j
  exact ⟨hφ, fun a₁ a₂ b hbend i k => ⟨hK a₁ a₂ b hbend i k,
    fun u => (hφb _ _ _ _ (hK a₁ a₂ b hbend i k) u).1⟩⟩

/-! ## (c) The frozen `(★op)` statement -/

/-- The weighted `H¹_F` norm squared of the frozen full operator `A_F u = N_frozen u + d M div u`,
written through its symbol: `∫ (F² + |2πν|²) |𝓕(N u)(ν) + g(2πν) 𝓕u(ν)|² dν`. -/
def frozenFullH1Sq (F a₁ a₂ b S : ℝ) (χ : ℝ → ℝ) (u : Fin 6 → 𝓢(E3, ℂ)) : ℝ :=
  ∫ ν : E3,
    (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 + (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2) *
      normSq6 (fun i =>
        𝓕 (frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i) ν +
          scatGaugeOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
            (2 * Real.pi * ν 2) (fun k => 𝓕 (u k : E3 → ℂ) ν) i)

/-- **`(★op)` in the frozen model** (one box, frozen at its base point, Lebesgue measure in box
coordinates, Schwartz fields): two-sided `L² ↔ H¹_F` equivalence for `A_F`, and for `N_frozen`
alone on solenoidal fields, with constants uniform over the admissible bends. This is the input
4f consumes; moving it to the scattering chart and to `L²` is 4f's (REVIEW_1685 G1, REVIEW_1677
density step). -/
def FrozenStarOp (F κ_min κ_max S : ℝ) (χ : ℝ → ℝ) : Prop :=
  ∃ c > 0, ∃ C > 0, ∀ (a₁ a₂ b : ℝ),
    (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
    ∀ u : Fin 6 → 𝓢(E3, ℂ),
      (c ^ 2 * l2NormSq6 (fun i => u i) ≤ frozenFullH1Sq F a₁ a₂ b S χ u ∧
        frozenFullH1Sq F a₁ a₂ b S χ u ≤ C ^ 2 * l2NormSq6 (fun i => u i)) ∧
      ((∀ (j : Fin 3) (x : E3), divScatCurvedOp F a₁ a₂ b (fun i => u i) j x = 0) →
        c ^ 2 * l2NormSq6 (fun i => u i) ≤
          h1SobolevNormSq6 F (frozenNormalOp F a₁ a₂ b S χ (fun i => u i)) ∧
        h1SobolevNormSq6 F (frozenNormalOp F a₁ a₂ b S χ (fun i => u i)) ≤
          C ^ 2 * l2NormSq6 (fun i => u i))

/-- **(c)** The frozen `(★op)` holds, for every continuous cut-off `χ` with `∫ χ² > 0`. -/
theorem frozenStarOp
    {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hS : 0 < S)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχ_pos : 0 < ∫ lam in (-S)..S, χ lam ^ 2) :
    FrozenStarOp F κ_min κ_max S χ := by
  obtain ⟨c₁, hc₁, C₁, hC₁, h₁⟩ := frozenFullOp_l2_h1_equiv hF hκmin hκle hS hχ hχ_pos
  obtain ⟨c₂, hc₂, C₂, hC₂, h₂⟩ := frozenNormalOp_solenoidal_equiv hF hκmin hκle hS hχ hχ_pos
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, max C₁ C₂, lt_max_of_lt_left hC₁,
    fun a₁ a₂ b hbend u => ⟨?_, fun hdiv => ?_⟩⟩
  · have hl : 0 ≤ l2NormSq6 (fun i => u i) := by
      unfold l2NormSq6 normSq6; positivity
    have hc : min c₁ c₂ ^ 2 ≤ c₁ ^ 2 := pow_le_pow_left₀ (le_min hc₁.le hc₂.le) (min_le_left _ _) 2
    have hC : C₁ ^ 2 ≤ max C₁ C₂ ^ 2 := pow_le_pow_left₀ hC₁.le (le_max_left _ _) 2
    obtain ⟨h1, h2⟩ := h₁ a₁ a₂ b hbend u
    exact ⟨(mul_le_mul_of_nonneg_right hc hl).trans h1,
      h2.trans (mul_le_mul_of_nonneg_right hC hl)⟩
  · have hl : 0 ≤ l2NormSq6 (fun i => u i) := by
      unfold l2NormSq6 normSq6; positivity
    have hc : min c₁ c₂ ^ 2 ≤ c₂ ^ 2 := pow_le_pow_left₀ (le_min hc₁.le hc₂.le) (min_le_right _ _) 2
    have hC : C₂ ^ 2 ≤ max C₁ C₂ ^ 2 := pow_le_pow_left₀ hC₂.le (le_max_right _ _) 2
    obtain ⟨h1, h2⟩ := h₂ a₁ a₂ b hbend u hdiv
    exact ⟨(mul_le_mul_of_nonneg_right hc hl).trans h1,
      h2.trans (mul_le_mul_of_nonneg_right hC hl)⟩

/-! ## (b) Each frozen entry maps `L²` to `H¹` -/

section Entry

open MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D (SchurKernel formFun)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (norm_sq_L2)
open scoped ComplexInnerProductSpace ComplexConjugate
open SchwartzMap LineDeriv

variable {k : E3 → ℝ}

/-- The entry operator `u ↦ ∫ k(y - x) u(y) dy` as a Schur kernel. -/
def entrySchur (hm : Measurable k) (hk : Integrable fun z => k (-z)) :
    SchurKernel (fun x y => k (y - x)) (fun z => |k (-z)|) where
  meas := hm.comp (measurable_snd.sub measurable_fst)
  int := hk.abs
  le x y := by rw [neg_sub]

/-- Its transpose `w ↦ ∫ k(x - y) w(y) dy`. -/
def entrySchurT (hm : Measurable k) (hk : Integrable k) :
    SchurKernel (fun x y => k (x - y)) (fun z => |k z|) where
  meas := hm.comp (measurable_fst.sub measurable_snd)
  int := hk.abs
  le _ _ := le_rfl

theorem inner_entry_op (hm : Measurable k) (hk' : Integrable fun z => k (-z)) (hk : Integrable k)
    (u w : Lp (α := E3) ℂ 2) :
    ⟪(entrySchur hm hk').op u, w⟫ = ⟪u, (entrySchurT hm hk).op w⟫ := by
  rw [← inner_conj_symm u, SchurKernel.inner_op, SchurKernel.inner_op, ← integral_conj,
    ← integral_prod_swap]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [formFun, Prod.fst_swap, Prod.snd_swap, map_mul, Complex.conj_ofReal,
    Complex.conj_conj]
  ring

theorem entryT_op_ae (hm : Measurable k) (hk : Integrable k) (w : 𝓢(E3, ℂ)) :
    (entrySchurT hm hk).op (w.toLp 2) =ᵐ[volume]
      fun x => ∫ Δ, ((k (-Δ) : ℝ) : ℂ) * w (x + Δ) := by
  refine ((entrySchurT hm hk).op_ae _).trans (Eventually.of_forall fun x => ?_)
  have e1 : ∫ y : E3, ((k (x - y) : ℝ) : ℂ) * (w.toLp 2 : Lp (α := E3) ℂ 2) y =
      ∫ y : E3, ((k (x - y) : ℝ) : ℂ) * w y := by
    refine integral_congr_ae ?_
    filter_upwards [w.coeFn_toLp 2 volume] with y hy
    rw [hy]
  refine e1.trans ?_
  have := integral_add_left_eq_self (μ := (volume : Measure E3))
    (fun y : E3 => ((k (x - y) : ℝ) : ℂ) * w y) x
  simp only [sub_add_cancel_left] at this
  exact this.symm

/-- **The weak derivative pairing through the transpose**: if `H = ∫ k(-Δ) (∂ᵥψ)(· + Δ) dΔ`
has `∫ ‖H‖² ≤ B²`, then `‖⟪∂ᵥψ, T u⟫‖ ≤ B ‖u‖`. -/
theorem weak_entry_le (hm : Measurable k) (hk' : Integrable fun z => k (-z)) (hk : Integrable k)
    (u : Lp (α := E3) ℂ 2) (v : E3) (ψ : 𝓢(E3, ℂ)) {B : ℝ} (hB : 0 ≤ B)
    (hH : ∫ x, ‖∫ Δ, ((k (-Δ) : ℝ) : ℂ) * (∂_{v} ψ) (x + Δ)‖ ^ 2 ≤ B ^ 2) :
    ‖⟪(∂_{v} ψ).toLp 2, (entrySchur hm hk').op u⟫‖ ≤ B * ‖u‖ := by
  rw [norm_inner_symm, inner_entry_op hm hk' hk]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have e : ‖(entrySchurT hm hk).op ((∂_{v} ψ).toLp 2)‖ ^ 2 =
      ∫ x, ‖∫ Δ, ((k (-Δ) : ℝ) : ℂ) * (∂_{v} ψ) (x + Δ)‖ ^ 2 := by
    rw [norm_sq_L2]
    refine integral_congr_ae ?_
    filter_upwards [entryT_op_ae hm hk (∂_{v} ψ)] with x hx
    rw [hx]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hB two_ne_zero).1 (e ▸ hH)

/-- **Entry bound for the frozen symbol**: `|a_N(ζ)_{ji}| ≤ C / ⟨ζ⟩`, from the operator bound. -/
theorem norm_scatNormalMatSym_le
    {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hS : 0 < S)
    {χ : ℝ → ℝ} (hχ : Continuous χ) :
    ∃ C > 0, ∀ (a₁ a₂ b ξ e₁ e₂ : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      ∀ i j : Fin 6, ‖scatNormalMatSym F a₁ a₂ b ξ e₁ e₂ (scatChiWeight F S χ) j i‖ ≤
        C / Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2) := by
  obtain ⟨C, hC, h⟩ := scatNormalOpSym_upper_bound hF hκmin hκle hS hχ
  refine ⟨C, hC, fun a₁ a₂ b ξ e₁ e₂ hbend i j => ?_⟩
  have hu := h a₁ a₂ b ξ e₁ e₂ hbend (Pi.single i 1)
  have h1 : normSq6 (Pi.single i (1 : ℂ)) = 1 := by
    fin_cases i <;> simp [normSq6, Pi.single_apply]
  have hj : scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ (scatChiWeight F S χ) (Pi.single i 1) j =
      scatNormalMatSym F a₁ a₂ b ξ e₁ e₂ (scatChiWeight F S χ) j i := by
    simp [scatNormalOpSym, Pi.single_apply]
  have hle : ‖scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ (scatChiWeight F S χ) (Pi.single i 1) j‖ ^ 2 ≤
      normSq6 (scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ (scatChiWeight F S χ) (Pi.single i 1)) := by
    unfold normSq6
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      nlinarith [sq_nonneg ‖scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ (scatChiWeight F S χ)
        (Pi.single i 1) 0‖, sq_nonneg ‖scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ (scatChiWeight F S χ)
        (Pi.single i 1) 1‖, sq_nonneg ‖scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ (scatChiWeight F S χ)
        (Pi.single i 1) 2‖, sq_nonneg ‖scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ (scatChiWeight F S χ)
        (Pi.single i 1) 3‖, sq_nonneg ‖scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ (scatChiWeight F S χ)
        (Pi.single i 1) 4‖, sq_nonneg ‖scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ (scatChiWeight F S χ)
        (Pi.single i 1) 5‖]
  rw [h1, mul_one] at hu
  rw [← hj]
  have hpos : 0 ≤ C / Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2) := by positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hpos two_ne_zero).1 (hle.trans hu)

/-- The transpose of entry `(i, j)` applied to `w` is component `j` of `N_frozen` applied to
`w` placed in component `i` (by `K_{ij}(-Δ) = K_{ji}(Δ)`). -/
theorem transpose_entry_eq (F a₁ a₂ b S : ℝ) (χ : ℝ → ℝ) (i j : Fin 6) (w : 𝓢(E3, ℂ)) (x : E3) :
    ∫ Δ, ((frozenNormalKernel F a₁ a₂ b S χ i j (-Δ) : ℝ) : ℂ) * w (x + Δ) =
      frozenNormalOp F a₁ a₂ b S χ (fun l => ((Pi.single i w : Fin 6 → 𝓢(E3, ℂ)) l : E3 → ℂ))
        j x := by
  simp only [frozenNormalOp, frozenNormalKernel_neg]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hl
    simp [Pi.single_apply, hl]
  · simp

/-- **(b) The frozen entries map `L²` to `H¹`, uniformly over the bends.** For every entry
`T_{ij} u = ∫ K_{ij}(y - x) u(y) dy`: `‖T_{ij} u‖ ≤ (∫ |K_{ji}|) ‖u‖`, and against every Schwartz
`ψ`, `‖⟪∂ᵥψ, T_{ij} u⟫‖ ≤ C ‖v‖ ‖u‖ ‖ψ‖` (the weak form consumed by `wSq_le_of_weak`, which turns
it into the `H¹` bound). From `fourier_frozenNormalOp` and the symbol bound
`scatNormalOpSym_upper_bound` (`|a| ≤ C/⟨ζ⟩` and `|2π⟨ν, v⟩| ≤ ⟨ζ⟩ ‖v‖`), by Plancherel. -/
theorem frozenEntry_l2_h1
    {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hS : 0 < S)
    {χ : ℝ → ℝ} (hχ : Continuous χ) :
    ∃ C > 0, ∀ (a₁ a₂ b : ℝ) (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) (i j : Fin 6),
      let hT := entrySchur (measurable_frozenNormalKernel hF hκmin hS hbend hχ i j)
        ((integrable_frozenNormalKernel hF hκmin hS hbend hχ j i).congr
          (Eventually.of_forall fun z => (frozenNormalKernel_neg F a₁ a₂ b S χ i j z).symm))
      (∀ u : Lp (α := E3) ℂ 2,
        ‖hT.op u‖ ≤ (∫ z, |frozenNormalKernel F a₁ a₂ b S χ i j (-z)|) * ‖u‖) ∧
      ∀ (u : Lp (α := E3) ℂ 2) (v : E3) (ψ : 𝓢(E3, ℂ)),
        ‖⟪(∂_{v} ψ).toLp 2, hT.op u⟫‖ ≤ C * ‖v‖ * ‖u‖ * ‖ψ.toLp 2‖ := by
  obtain ⟨C, hC, hM⟩ := norm_scatNormalMatSym_le hF hκmin hκle hS hχ
  refine ⟨C, hC, fun a₁ a₂ b hbend i j => ⟨fun u => SchurKernel.norm_op_le _ u,
    fun u v ψ => ?_⟩⟩
  have hm := measurable_frozenNormalKernel hF hκmin hS hbend hχ i j
  have hk := integrable_frozenNormalKernel hF hκmin hS hbend hχ i j
  set w' : 𝓢(E3, ℂ) := ∂_{v} ψ
  set U : Fin 6 → 𝓢(E3, ℂ) := Pi.single i w'
  set H : E3 → ℂ := frozenNormalOp F a₁ a₂ b S χ (fun l => (U l : E3 → ℂ)) j
  have hH1 : Integrable H := integrable_frozenNormalOp hF hκmin hS hbend hχ U j
  have hHae : (entrySchurT hm hk).op (w'.toLp 2) =ᵐ[volume] H := by
    filter_upwards [entryT_op_ae hm hk w'] with x hx
    rw [hx]; exact transpose_entry_eq F a₁ a₂ b S χ i j w' x
  have hH2 : MemLp H 2 := (Lp.memLp _).ae_eq hHae
  have hFH : ∀ ν : E3, 𝓕 H ν = scatNormalMatSym F a₁ a₂ b (2 * Real.pi * ν 0)
      (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) (scatChiWeight F S χ) j i * 𝓕 (w' : E3 → ℂ) ν := by
    intro ν
    rw [fourier_frozenNormalOp hF hκmin hS hbend hχ U j ν, scatNormalOpSym,
      Finset.sum_eq_single i]
    · simp [U]
    · intro l _ hl
      simp only [U, Pi.single_apply, hl, if_false]
      rw [show ((0 : 𝓢(E3, ℂ)) : E3 → ℂ) = 0 from rfl, Real.fourier_eq]
      simp
    · simp
  have hFw : ∀ ν : E3, 𝓕 (w' : E3 → ℂ) ν =
      (2 * π * Complex.I) * ((inner ℝ ν v : ℝ) : ℂ) * 𝓕 (ψ : E3 → ℂ) ν := by
    intro ν
    have := congrArg (fun f : 𝓢(E3, ℂ) => f ν) (SchwartzMap.fourier_lineDerivOp_eq ψ v)
    have hg : (fun x : E3 => inner ℝ x v).HasTemperateGrowth :=
      ((innerSL ℝ).flip v).hasTemperateGrowth
    simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg] at this
    rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe, this]
    simp [smul_eq_mul, Complex.real_smul]; ring
  have hpt : ∀ ν : E3, ‖𝓕 H ν‖ ^ 2 ≤ (C * ‖v‖) ^ 2 * ‖𝓕 (ψ : E3 → ℂ) ν‖ ^ 2 := by
    intro ν
    set Z := Real.sqrt (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 + (2 * Real.pi * ν 1) ^ 2 +
      (2 * Real.pi * ν 2) ^ 2)
    have hZ : 2 * π * ‖ν‖ ≤ Z := by
      apply Real.le_sqrt_of_sq_le
      rw [EuclideanSpace.norm_eq, mul_pow, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg F]
    have hZp : 0 < Z := Real.sqrt_pos.2 (by positivity)
    have hMle := hM a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) hbend i j
    have hin : |inner ℝ ν v| ≤ ‖ν‖ * ‖v‖ := abs_real_inner_le_norm ν v
    have key : ‖𝓕 H ν‖ ≤ C * ‖v‖ * ‖𝓕 (ψ : E3 → ℂ) ν‖ := by
      rw [hFH, hFw, norm_mul, norm_mul, norm_mul]
      simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_ofNat, abs_of_pos pi_pos]
      calc _ = ‖scatNormalMatSym F a₁ a₂ b (2 * π * ν 0) (2 * π * ν 1) (2 * π * ν 2)
              (scatChiWeight F S χ) j i‖ * (2 * π * |inner ℝ ν v|) * ‖𝓕 (ψ : E3 → ℂ) ν‖ := by
            ring
        _ ≤ (C / Z) * (2 * π * (‖ν‖ * ‖v‖)) * ‖𝓕 (ψ : E3 → ℂ) ν‖ := by
            gcongr
        _ = C * ‖v‖ * ((2 * π * ‖ν‖) / Z) * ‖𝓕 (ψ : E3 → ℂ) ν‖ := by ring
        _ ≤ C * ‖v‖ * 1 * ‖𝓕 (ψ : E3 → ℂ) ν‖ := by
            gcongr
            exact (div_le_one hZp).2 hZ
        _ = _ := by ring
    have := pow_le_pow_left₀ (norm_nonneg _) key 2
    rw [mul_pow] at this
    exact this
  have hψ2 : Integrable fun ν => ‖𝓕 (ψ : E3 → ℂ) ν‖ ^ 2 := by
    have := ((𝓕 ψ).memLp 2 (μ := volume)).integrable_norm_pow two_ne_zero
    simpa [SchwartzMap.fourier_coe] using this
  have hB : ∫ x, ‖∫ Δ, ((frozenNormalKernel F a₁ a₂ b S χ i j (-Δ) : ℝ) : ℂ) * w' (x + Δ)‖ ^ 2 ≤
      (C * ‖v‖ * ‖ψ.toLp 2‖) ^ 2 := by
    have e1 : (fun x => ‖∫ Δ, ((frozenNormalKernel F a₁ a₂ b S χ i j (-Δ) : ℝ) : ℂ) *
        w' (x + Δ)‖ ^ 2) = fun x => ‖H x‖ ^ 2 := by
      funext x; rw [transpose_entry_eq]
    rw [e1, ← FourierPlancherelL1L2.integral_norm_sq_fourier_eq hH1 hH2]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
      (hψ2.const_mul _) (Eventually.of_forall hpt)).trans_eq ?_
    rw [integral_const_mul, FourierPlancherelL1L2.integral_norm_sq_fourier_eq ψ.integrable
      (ψ.memLp 2), mul_pow (C * ‖v‖) ‖ψ.toLp 2 (volume : Measure E3)‖ 2,
      norm_sq_L2 (ψ.toLp 2 (volume : Measure E3))]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ψ.coeFn_toLp 2 volume] with x hx
    rw [hx]
  have hk' : Integrable fun z => frozenNormalKernel F a₁ a₂ b S χ i j (-z) :=
    (integrable_frozenNormalKernel hF hκmin hS hbend hχ j i).congr
      (Eventually.of_forall fun z => (frozenNormalKernel_neg F a₁ a₂ b S χ i j z).symm)
  have key := weak_entry_le hm hk' hk u v ψ (by positivity) hB
  refine key.trans_eq ?_
  ring

open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (wSq WInt halfWeight) in
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D (wSq_le_of_weak ej) in
/-- **(b), `H¹` form** (the currency of 4b′):
`∫ (1 + π²|ξ|²) |𝓕(T_{ij} u)|² ≤ ‖T_{ij} u‖² + 3C²‖u‖²/4`
for every `u ∈ L²`, with `C` uniform over bends and entries. -/
theorem frozenEntry_h1
    {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hS : 0 < S)
    {χ : ℝ → ℝ} (hχ : Continuous χ) :
    ∃ C > 0, ∀ (a₁ a₂ b : ℝ) (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) (i j : Fin 6)
      (u : Lp (α := E3) ℂ 2),
      let hT := entrySchur (measurable_frozenNormalKernel hF hκmin hS hbend hχ i j)
        ((integrable_frozenNormalKernel hF hκmin hS hbend hχ j i).congr
          (Eventually.of_forall fun z => (frozenNormalKernel_neg F a₁ a₂ b S χ i j z).symm))
      WInt (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (hT.op u)) ∧
        wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (hT.op u)) ≤
          ‖hT.op u‖ ^ 2 + 3 * (C * ‖u‖) ^ 2 / 4 := by
  obtain ⟨C, hC, h⟩ := frozenEntry_l2_h1 hF hκmin hκle hS hχ
  refine ⟨C, hC, fun a₁ a₂ b hbend i j u => ?_⟩
  have hw := (h a₁ a₂ b hbend i j).2 u
  have := wSq_le_of_weak (lam := 1) zero_le_one (_ : Lp (α := E3) ℂ 2)
    (C := fun _ => C * ‖u‖) (fun _ => by positivity) (fun l ψ => by
      have := hw (ej l) ψ
      rwa [show ‖ej l‖ = 1 by simp [ej], mul_one] at this)
  refine ⟨this.1, this.2.trans_eq ?_⟩
  simp [Fin.sum_univ_three]

end Entry

end MathlibExt.Analysis.Scattering.SCAT2bWiring3D

end
