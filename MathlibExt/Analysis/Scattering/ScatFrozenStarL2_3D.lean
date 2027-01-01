/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SCAT2bWiring3D
public import MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
public import MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
public import Mathlib.Analysis.Fourier.LpSpace

/-!
# The frozen `(★op)` on `L²` (rung 4f, input `H-froz` of the assembly)

`FrozenStarOp` (rung W-A(c), `SCAT2bWiring3D`) is stated for Schwartz fields, through
`frozenFullH1Sq`, the weighted `H¹_F` norm of `A_F u` written with `𝓕 (N_frozen u)`. The 4f
assembly needs it for `φ_j u` with `u ∈ C_c¹`, i.e. on `L²`. This file defines the frozen
operator's `H¹_F` norm on all of `L²` through its symbol,

  `frozenFullH1SqL2 u = ∫ (F² + |2πν|²) |a_F(2πν) (𝓕₂ u)(ν)|² dν`   (as a lower integral),

proves the two-sided bound `c² ‖u‖² ≤ frozenFullH1SqL2 u ≤ C² ‖u‖²` for EVERY `u ∈ L²(ℝ³; ℂ⁶)`,
uniformly over the admissible bends (`frozenStarL2`), and shows that on Schwartz fields it is
`frozenFullH1Sq` (`frozenFullH1SqL2_toLp`), so it extends `FrozenStarOp`'s quantity. The proof
is pointwise in the frequency variable (`scatFullOpSym_lower_bound` / `_upper_bound`) plus
Plancherel, so no density argument is needed: `C_c¹ ⊂ L²` is covered directly.

## Main results

* `frozenFullH1SqL2`: the `H¹_F` norm squared of the frozen `A_F u`, `u ∈ L²`.
* `frozenStarL2`: the two-sided `L² ↔ H¹_F` bound on `L²` (constants uniform over bends).
* `frozenFullH1SqL2_toLp`: agreement with `frozenFullH1Sq` on Schwartz fields.

Not here: that the kernel form `∑_j ∫ K_{ij}(y - x) u_j(y) dy` of `N_frozen` on `L²` has symbol
`a_N` (for Schwartz fields this is `fourier_frozenNormalOp`; on `L²` it is 4e-op-F's
`fourier_op` argument applied to the normal entries).

As far as we know no mathematical novelty is claimed; the method follows P. Stefanov,
G. Uhlmann, A. Vasy (J. Anal. Math. 136 (2018), arXiv:1410.5145).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.ScatFrozenStarL2_3D

open Real MeasureTheory Set Filter FourierTransform
open scoped SchwartzMap ENNReal
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (norm_sq_L2)

local notation "L2" => Lp (α := E3) ℂ 2
local notation "𝓕₂" => Lp.fourierTransformₗᵢ E3 ℂ

/-- The `H¹_F` weight `F² + |2πν|²`, coordinatewise as in `frozenFullH1Sq`. -/
def wF (F : ℝ) (ν : E3) : ℝ :=
  F ^ 2 + (2 * Real.pi * ν 0) ^ 2 + (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2

lemma wF_pos {F : ℝ} (hF : 0 < F) (ν : E3) : 0 < wF F ν := by
  unfold wF; positivity

/-- The symbol of the frozen full operator applied to the Fourier transform of `u ∈ L²`. -/
def fullSymL2 (F a₁ a₂ b S : ℝ) (χ : ℝ → ℝ) (u : Fin 6 → L2) (ν : E3) : Fin 6 → ℂ :=
  scatFullOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
    (scatChiWeight F S χ) (fun k => (𝓕₂ (u k) : E3 → ℂ) ν)

/-- The lower integral `∫⁻ (F² + |2πν|²) |a_F(2πν) 𝓕₂u(ν)|²`. -/
def frozenFullH1LintL2 (F a₁ a₂ b S : ℝ) (χ : ℝ → ℝ) (u : Fin 6 → L2) : ℝ≥0∞ :=
  ∫⁻ ν : E3, ENNReal.ofReal (wF F ν * normSq6 (fullSymL2 F a₁ a₂ b S χ u ν))

/-- **The frozen `H¹_F` norm squared of `A_F u` for `u ∈ L²(ℝ³; ℂ⁶)`.** -/
def frozenFullH1SqL2 (F a₁ a₂ b S : ℝ) (χ : ℝ → ℝ) (u : Fin 6 → L2) : ℝ :=
  (frozenFullH1LintL2 F a₁ a₂ b S χ u).toReal

/-- `∑_k ‖u_k‖²`. -/
def l2SqL2 (u : Fin 6 → L2) : ℝ := ∑ k, ‖u k‖ ^ 2

lemma l2SqL2_nonneg (u : Fin 6 → L2) : 0 ≤ l2SqL2 u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma normSq6_eq_sum (v : Fin 6 → ℂ) : normSq6 v = ∑ k, ‖v k‖ ^ 2 := by
  unfold normSq6; simp [Fin.sum_univ_succ]; ring

/-- Plancherel, componentwise: `∫ |𝓕₂u(ν)|² = ∑_k ‖u_k‖²`. -/
lemma integral_normSq6_fourier (u : Fin 6 → L2) :
    Integrable (fun ν : E3 => normSq6 (fun k => (𝓕₂ (u k) : E3 → ℂ) ν)) ∧
    ∫ ν : E3, normSq6 (fun k => (𝓕₂ (u k) : E3 → ℂ) ν) = l2SqL2 u := by
  have hi : ∀ k, Integrable (fun ν : E3 => ‖(𝓕₂ (u k) : E3 → ℂ) ν‖ ^ 2) := fun k =>
    (Lp.memLp (𝓕₂ (u k))).integrable_norm_pow two_ne_zero
  simp only [normSq6_eq_sum]
  refine ⟨integrable_finsetSum _ fun k _ => hi k, ?_⟩
  rw [integral_finsetSum _ fun k _ => hi k]
  unfold l2SqL2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← norm_sq_L2, LinearIsometryEquiv.norm_map]

/-- **The frozen `(★op)` on `L²`.** One pair of constants for every admissible bend and every
`u ∈ L²(ℝ³; ℂ⁶)`: `c² ∑‖u_k‖² ≤ frozenFullH1SqL2 u ≤ C² ∑‖u_k‖²`. -/
theorem frozenStarL2
    {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hS : 0 < S)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχ_pos : 0 < ∫ lam in (-S)..S, χ lam ^ 2) :
    ∃ c > 0, ∃ C > 0, ∀ (a₁ a₂ b : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      ∀ u : Fin 6 → L2,
        frozenFullH1LintL2 F a₁ a₂ b S χ u ≠ ∞ ∧
        c ^ 2 * l2SqL2 u ≤ frozenFullH1SqL2 F a₁ a₂ b S χ u ∧
        frozenFullH1SqL2 F a₁ a₂ b S χ u ≤ C ^ 2 * l2SqL2 u := by
  obtain ⟨c, hc, hlo⟩ := scatFullOpSym_lower_bound hF hκmin hκle hS hχ hχ_pos
  obtain ⟨C, hC, hhi⟩ := scatFullOpSym_upper_bound hF hκmin hκle hS hχ
  refine ⟨c, hc, C, hC, fun a₁ a₂ b hbend u => ?_⟩
  set g : E3 → Fin 6 → ℂ := fun ν k => (𝓕₂ (u k) : E3 → ℂ) ν with hg
  obtain ⟨hint, hpl⟩ := integral_normSq6_fourier u
  -- pointwise two-sided bounds
  have hw : ∀ ν : E3, (Real.sqrt (wF F ν)) ^ 2 = wF F ν := fun ν =>
    Real.sq_sqrt (wF_pos hF ν).le
  have hpt_lo : ∀ ν : E3, c ^ 2 * normSq6 (g ν) ≤
      wF F ν * normSq6 (fullSymL2 F a₁ a₂ b S χ u ν) := by
    intro ν
    have h := hlo a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) hbend (g ν)
    have hwpos := wF_pos hF ν
    have e : (c / Real.sqrt (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 + (2 * Real.pi * ν 1) ^ 2 +
        (2 * Real.pi * ν 2) ^ 2)) ^ 2 = c ^ 2 / wF F ν := by
      rw [div_pow]; congr 1; exact hw ν
    rw [e] at h
    have := mul_le_mul_of_nonneg_left h hwpos.le
    rw [show wF F ν * (c ^ 2 / wF F ν * normSq6 (g ν)) = c ^ 2 * normSq6 (g ν) by
      field_simp] at this
    exact this
  have hpt_hi : ∀ ν : E3, wF F ν * normSq6 (fullSymL2 F a₁ a₂ b S χ u ν) ≤
      C ^ 2 * normSq6 (g ν) := by
    intro ν
    have h := hhi a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) hbend (g ν)
    have hwpos := wF_pos hF ν
    have e : (C / Real.sqrt (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 + (2 * Real.pi * ν 1) ^ 2 +
        (2 * Real.pi * ν 2) ^ 2)) ^ 2 = C ^ 2 / wF F ν := by
      rw [div_pow]; congr 1; exact hw ν
    rw [e] at h
    have := mul_le_mul_of_nonneg_left h hwpos.le
    rw [show wF F ν * (C ^ 2 / wF F ν * normSq6 (g ν)) = C ^ 2 * normSq6 (g ν) by
      field_simp] at this
    exact this
  -- lower integrals
  have hL : ∫⁻ ν : E3, ENNReal.ofReal (c ^ 2 * normSq6 (g ν)) =
      ENNReal.ofReal (c ^ 2 * l2SqL2 u) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
      (Eventually.of_forall fun ν => mul_nonneg (sq_nonneg _) (normSq6_nonneg _)),
      integral_const_mul, hpl]
  have hU : ∫⁻ ν : E3, ENNReal.ofReal (C ^ 2 * normSq6 (g ν)) =
      ENNReal.ofReal (C ^ 2 * l2SqL2 u) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
      (Eventually.of_forall fun ν => mul_nonneg (sq_nonneg _) (normSq6_nonneg _)),
      integral_const_mul, hpl]
  have hle_lo : ENNReal.ofReal (c ^ 2 * l2SqL2 u) ≤ frozenFullH1LintL2 F a₁ a₂ b S χ u := by
    rw [← hL]; exact lintegral_mono fun ν => ENNReal.ofReal_le_ofReal (hpt_lo ν)
  have hle_hi : frozenFullH1LintL2 F a₁ a₂ b S χ u ≤ ENNReal.ofReal (C ^ 2 * l2SqL2 u) := by
    rw [← hU]; exact lintegral_mono fun ν => ENNReal.ofReal_le_ofReal (hpt_hi ν)
  have hfin : frozenFullH1LintL2 F a₁ a₂ b S χ u ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_hi
  have hnn : ∀ K : ℝ, 0 ≤ K ^ 2 * l2SqL2 u := fun K => mul_nonneg (sq_nonneg _) (l2SqL2_nonneg u)
  refine ⟨hfin, ?_, ?_⟩
  · have := ENNReal.toReal_mono hfin hle_lo
    rwa [ENNReal.toReal_ofReal (hnn c)] at this
  · have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_hi
    rwa [ENNReal.toReal_ofReal (hnn C)] at this

/-! ## Agreement with `frozenFullH1Sq` on Schwartz fields -/

lemma continuous_zParam_coord' (F : ℝ) :
    Continuous (fun ν : E3 => zParam F (2 * Real.pi * ν 0)) := by
  have h : (fun ν : E3 => zParam F (2 * Real.pi * ν 0)) =
      fun ν => (F : ℂ) - ((2 * Real.pi * ν 0 : ℝ) : ℂ) * Complex.I := by
    funext ν; apply Complex.ext <;> simp [zParam]
  rw [h]
  fun_prop

/-- The integrand of `frozenFullH1Sq` is continuous (as in the proof of
`frozenFullOp_l2_h1_equiv`). -/
lemma continuous_frozenFullH1Sq_integrand
    {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) (u : Fin 6 → 𝓢(E3, ℂ)) :
    Continuous (fun ν : E3 =>
      (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 + (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2) *
        normSq6 (fun i =>
          𝓕 (frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i) ν +
            scatGaugeOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
              (2 * Real.pi * ν 2) (fun k => 𝓕 (u k : E3 → ℂ) ν) i)) := by
  have hFi : ∀ i : Fin 6, Continuous (fun ν : E3 =>
      𝓕 (frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i) ν) := fun i =>
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (integrable_frozenNormalOp hF hκmin hS hbend hχ_cont u i)
  have hGi : ∀ i : Fin 6, Continuous (fun ν : E3 =>
      scatGaugeOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
        (fun k => 𝓕 (u k : E3 → ℂ) ν) i) := fun i => by
    have hFu : ∀ k : Fin 6, Continuous (fun ν : E3 => 𝓕 (u k : E3 → ℂ) ν) :=
      fun k => (𝓕 (u k)).continuous
    have hzc : Continuous (fun ν : E3 => zParam F (2 * Real.pi * ν 0)) :=
      continuous_zParam_coord' F
    have hRne : ∀ ν : E3, Real.sqrt (‖zParam F (2 * Real.pi * ν 0)‖ ^ 2 +
        (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2) ^ 3 ≠ 0 := fun ν =>
      pow_ne_zero 3 (Real.sqrt_pos.2 (by
        have := norm_zParam_pos hF (2 * Real.pi * ν 0); positivity)).ne'
    have hdiv : ∀ j : Fin 3, Continuous (fun ν : E3 =>
        divScatCurved F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
          (fun k => 𝓕 (u k : E3 → ℂ) ν) j) := fun j => by
      fin_cases j <;> (unfold divScatCurved; dsimp only; fun_prop)
    have hd : Continuous (fun ν : E3 =>
        dScatCurved F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
          (divScatCurved F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
            (fun k => 𝓕 (u k : E3 → ℂ) ν)) i) := by
      fin_cases i <;> (unfold dScatCurved; dsimp only; fun_prop)
    unfold scatGaugeOpSym
    exact (Complex.continuous_ofReal.comp
      (continuous_const.div ((Real.continuous_sqrt.comp
        (((hzc.norm.pow 2).add (by fun_prop)).add (by fun_prop))).pow 3) hRne)).mul hd
  have h6 : Continuous (fun ν : E3 => normSq6 (fun i =>
      𝓕 (frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i) ν +
        scatGaugeOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
          (2 * Real.pi * ν 2) (fun k => 𝓕 (u k : E3 → ℂ) ν) i)) := by
    unfold normSq6
    exact ((((((hFi 0).add (hGi 0)).norm.pow 2).add (((hFi 1).add (hGi 1)).norm.pow 2)).add
      (((hFi 2).add (hGi 2)).norm.pow 2)).add (((hFi 3).add (hGi 3)).norm.pow 2)).add
      (((hFi 4).add (hGi 4)).norm.pow 2) |>.add (((hFi 5).add (hGi 5)).norm.pow 2)
  exact (by fun_prop : Continuous fun ν : E3 =>
    F ^ 2 + (2 * Real.pi * ν 0) ^ 2 + (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2).mul h6

/-- **Agreement on Schwartz fields:** `frozenFullH1SqL2` of the `L²` classes of a Schwartz field
is `frozenFullH1Sq`, the quantity of `FrozenStarOp`. So `frozenStarL2` extends `FrozenStarOp`'s
two-sided bound from `𝓢` to all of `L²` (in particular to `C_c¹` fields). -/
theorem frozenFullH1SqL2_toLp
    {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (u : Fin 6 → 𝓢(E3, ℂ)) :
    frozenFullH1SqL2 F a₁ a₂ b S χ (fun k => (u k).toLp 2) =
      SCAT2bWiring3D.frozenFullH1Sq F a₁ a₂ b S χ u := by
  -- the Fourier transforms agree a.e.
  have hae : ∀ k : Fin 6, ((𝓕₂ ((u k).toLp 2) : L2) : E3 → ℂ) =ᵐ[volume] 𝓕 (u k : E3 → ℂ) :=
    fun k => by
      have := FourierPlancherelL1L2.fourier_toLp_ae_eq (u k).integrable ((u k).memLp 2)
      exact this
  have hall : ∀ᵐ ν : E3, ∀ k : Fin 6,
      ((𝓕₂ ((u k).toLp 2) : L2) : E3 → ℂ) ν = 𝓕 (u k : E3 → ℂ) ν :=
    ae_all_iff.2 hae
  set G : E3 → ℝ := fun ν =>
    (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 + (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2) *
      normSq6 (fun i =>
        𝓕 (frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i) ν +
          scatGaugeOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
            (2 * Real.pi * ν 2) (fun k => 𝓕 (u k : E3 → ℂ) ν) i) with hG
  have hGnn : ∀ ν, 0 ≤ G ν := fun ν =>
    mul_nonneg (by positivity) (normSq6_nonneg _)
  have hint_eq : ∀ᵐ ν : E3,
      ENNReal.ofReal (wF F ν * normSq6 (fullSymL2 F a₁ a₂ b S χ (fun k => (u k).toLp 2) ν)) =
        ENNReal.ofReal (G ν) := by
    filter_upwards [hall] with ν hν
    congr 1
    simp only [hG, wF, fullSymL2]
    congr 1
    congr 1
    funext i
    have hv : (fun k => ((𝓕₂ ((u k).toLp 2) : L2) : E3 → ℂ) ν) =
        fun k => 𝓕 (u k : E3 → ℂ) ν := funext hν
    rw [hv, fourier_frozenNormalOp hF hκmin hS hbend hχ u i ν]
    rfl
  unfold frozenFullH1SqL2 frozenFullH1LintL2 SCAT2bWiring3D.frozenFullH1Sq
  rw [lintegral_congr_ae hint_eq, ← integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall hGnn)
    (continuous_frozenFullH1Sq_integrand hF hκmin hS hbend hχ u).aestronglyMeasurable]

/-- **`FrozenStarOp` from the `L²` statement:** the Schwartz bound follows by restriction. This
checks that `frozenStarL2` is a genuine extension (its constants serve on `𝓢`). -/
theorem frozenStarOp_of_L2
    {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hS : 0 < S)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχ_pos : 0 < ∫ lam in (-S)..S, χ lam ^ 2) :
    ∃ c > 0, ∃ C > 0, ∀ (a₁ a₂ b : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      ∀ u : Fin 6 → 𝓢(E3, ℂ),
        c ^ 2 * l2SqL2 (fun k => (u k).toLp 2) ≤ SCAT2bWiring3D.frozenFullH1Sq F a₁ a₂ b S χ u ∧
        SCAT2bWiring3D.frozenFullH1Sq F a₁ a₂ b S χ u ≤ C ^ 2 * l2SqL2 (fun k => (u k).toLp 2) := by
  obtain ⟨c, hc, C, hC, h⟩ := frozenStarL2 hF hκmin hκle hS hχ hχ_pos
  refine ⟨c, hc, C, hC, fun a₁ a₂ b hbend u => ?_⟩
  obtain ⟨-, h1, h2⟩ := h a₁ a₂ b hbend (fun k => (u k).toLp 2)
  rw [frozenFullH1SqL2_toLp hF hκmin hS hbend hχ u] at h1 h2
  exact ⟨h1, h2⟩

/-- **`H-froz` of the 4f assembly, in its exact shape:** with `C_* = 1/c` and
`f = √(frozenFullH1SqL2 u)`, `∑‖u_k‖² ≤ C_*² f²` for every `u ∈ L²` and every admissible bend. -/
theorem hfroz_shape
    {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hS : 0 < S)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχ_pos : 0 < ∫ lam in (-S)..S, χ lam ^ 2) :
    ∃ Cs > 0, ∀ (a₁ a₂ b : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      ∀ u : Fin 6 → L2,
        l2SqL2 u ≤ Cs ^ 2 * Real.sqrt (frozenFullH1SqL2 F a₁ a₂ b S χ u) ^ 2 := by
  obtain ⟨c, hc, C, -, h⟩ := frozenStarL2 hF hκmin hκle hS hχ hχ_pos
  refine ⟨1 / c, by positivity, fun a₁ a₂ b hbend u => ?_⟩
  obtain ⟨-, h1, -⟩ := h a₁ a₂ b hbend u
  have h0 : 0 ≤ frozenFullH1SqL2 F a₁ a₂ b S χ u := ENNReal.toReal_nonneg
  rw [Real.sq_sqrt h0, div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  linarith [mul_comm (l2SqL2 u) (c ^ 2)]

end MathlibExt.Analysis.Scattering.ScatFrozenStarL2_3D
