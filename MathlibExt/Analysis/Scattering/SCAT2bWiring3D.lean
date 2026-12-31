/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D
public import MathlibExt.Analysis.Scattering.ScatCommutatorBound3D

/-!
# Wiring SCAT-2b into the absorption rungs (tensor rigidity, rung W-A)

PARTIAL (being written).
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
    (differentiableAt_frozenNormalKernel hF hκmin hS hbend hχ i j hΔ).continuousAt.continuousWithinAt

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

end MathlibExt.Analysis.Scattering.SCAT2bWiring3D

end
