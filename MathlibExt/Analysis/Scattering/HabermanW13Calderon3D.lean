/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
public import MathlibExt.Analysis.Scattering.WeakGradZeroR3
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# Haberman's `W^{1,3}` Calderón theorem in `ℝ³`: wiring (AH93, CONDITIONAL)

**Everything named `…_conditional` here is CONDITIONAL.** It takes the unfinished pieces of
B. Haberman, *Uniqueness in Calderón's problem for conductivities with unbounded gradient*,
Forum Math. Sigma **3** (2015) e2 (arXiv:1410.2201), as named, documented hypotheses, and proves
the glue between them. Each hypothesis is swapped for a theorem when its piece lands.

## Critical path (read off the paper)

Haberman's proof of Thm 1.1 (`γ ∈ W^{1,3}`) uses only the second-order Schrödinger form, the
`Ẋ^{±1/2}_ζ` spaces, the `O(3) × [M, 2M]` averaging (Thm 5.3), Lemma 3.3 (`X^{1/2}_ζ ⊂ L⁶`, via
Stein–Tomas), Lemma 4.2, Lemma 6.1–6.3, Lemma 7.1 (Brown 2003) and Lemma 7.2 (Alessandrini).
All analytic pieces are on the AH81 line (`HabermanAveragedBourgain3D`, PR #1007). No Dirac system
(AH87) is used, and the `L^{6/5} → L⁶` resolvent (AH85) is weaker than Lemma 3.3, so neither is
on the critical path.

## The potential

With `a = ½ ∇ log γ` (in `L³`, compact support), Haberman's potential
`q = γ^{-1/2} Δ γ^{1/2} = ½ Δ log γ + ¼ |∇ log γ|² = div a + |a|²` lies only in `H^{-1}`. It is
read weakly: `⟨q_a, w⟩ = ∫ |a|² w - ∇w · a` (`habPotForm`), with Fourier sample `habPotHat`.

## Proved here (0 hypotheses)

* `habPotForm_planeWave`: `⟨q_a, e_k⟩ = habPotHat a k` (`e_k = e^{-2πi⟨x,k⟩}`);
  `continuous_habPotHat`: `k ↦ q̂_a(k)` is continuous for `a ∈ L¹`, `|a|² ∈ L¹`.
* `HabFrame.neg` (`ζ ↦ -ζ`, `habZeta_neg`) and `exists_habFrame_perp` (every `k` is orthogonal
  to some frame, so `k = 2r e₃` as in the last step of Thm 1.1).
* `exists_fixed_of_contraction`: the CGO step, `ψ = f + Tψ` solvable with
  `‖ψ‖ ≤ ‖f‖ / (1 - t)` once `‖T‖ ≤ t < 1` (Haberman's contraction with `T = Δ_ζ⁻¹ m_q`).
* `norm_le_of_cgo_identity`: the quadratic bound (31) from the CGO identity.
* `eq_of_approx_zero`: the limiting step (`U → I`, `τ → ∞`) as a continuity argument.
* `alessandrini_pointwise` and `ae_eq_of_alessandrini`: Lemma 7.2's core, `q₁ = q₂` on the
  test pair `w = g₁g₂ log(g₁/g₂)` forces `∇ log γ₁ = ∇ log γ₂` a.e.
* `habermanGoodFrames_zero`, `habermanCGOModel_self`: the hypotheses are satisfiable.

## Named hypotheses (the pieces)

* `HabermanGoodFrames` — Haberman Thm 5.3 + the `B_ε` selection before (30) (AH81 line).
* `HabermanCGOModel` — Lemma 7.1 (Brown) + Lemma 3.3/4.2/6.1–6.3: the CGO identity in a Banach
  model with constants uniform in `τ`.
* `HabermanAlessandriniBridge` — `q̂₁ = q̂₂ ⇒ q₁ = q₂` on the Alessandrini test pair (Fourier
  injectivity in `H^{-1}` + the `W^{1,3}` product rule).
* the final `a₁ =ᵐ a₂ ⇒ γ₁ =ᵐ γ₂` (zero weak gradient + known collar).

## Not done here

* The pointwise identity `γ^{-1/2}Δγ^{1/2} = div a + |a|²` for smooth `γ` is not proved; `q` is
  defined from `a`.
* No link yet to the weak `H¹` DtN predicate of the base branch: the data enter as an abstract
  `EqualData : Prop` through `HabermanCGOModel`. That instantiation lives in a non-Mathlib-only
  file, to keep this one building in seconds.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanW13Calderon3D

open MeasureTheory Real SchwartzMap Filter Topology
open scoped SchwartzMap ENNReal

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: the weak potential `q_a = div a + |a|²` and its Fourier samples -/

section Potential

/-- The weak form of Haberman's potential `q = div a + |a|²`, `a = ½ ∇ log γ`:
`⟨q_a, w⟩ = ∫ |a|² w - ∇w · a`. -/
def habPotForm (a : R3 → R3) (w : R3 → ℂ) : ℂ :=
  ∫ x, ((‖a x‖ ^ 2 : ℝ) : ℂ) * w x - fderiv ℝ w x (a x)

/-- The plane wave `e_k(x) = e^{-2πi⟨x,k⟩}` (Mathlib's Fourier convention). -/
def planeWave (k : R3) (x : R3) : ℂ :=
  Complex.exp (-(2 * π * Complex.I) * ((inner ℝ x k : ℝ) : ℂ))

/-- `q̂_a(k) = ∫ (|a|² + 2πi ⟨a, k⟩) e^{-2πi⟨x,k⟩}`. -/
def habPotHat (a : R3 → R3) (k : R3) : ℂ :=
  ∫ x, (((‖a x‖ ^ 2 : ℝ) : ℂ) + 2 * π * Complex.I * ((inner ℝ (a x) k : ℝ) : ℂ)) * planeWave k x

theorem hasFDerivAt_planeWave (k x : R3) :
    HasFDerivAt (planeWave k)
      (planeWave k x • ((-(2 * π * Complex.I)) •
        (Complex.ofRealCLM.comp (innerSL ℝ k)))) x := by
  have hlin : HasFDerivAt (fun y : R3 => -(2 * π * Complex.I) * ((inner ℝ y k : ℝ) : ℂ))
      ((-(2 * π * Complex.I)) • (Complex.ofRealCLM.comp (innerSL ℝ k))) x := by
    have h0 : HasFDerivAt (fun y : R3 => ((inner ℝ y k : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (innerSL ℝ k)) x := by
      have : (fun y : R3 => ((inner ℝ y k : ℝ) : ℂ)) =
          (Complex.ofRealCLM.comp (innerSL ℝ k)) := by
        funext y
        simp [real_inner_comm]
      rw [this]
      exact ContinuousLinearMap.hasFDerivAt _
    exact h0.const_mul _
  exact hlin.cexp

theorem fderiv_planeWave_apply (k x v : R3) :
    fderiv ℝ (planeWave k) x v =
      -(2 * π * Complex.I) * ((inner ℝ v k : ℝ) : ℂ) * planeWave k x := by
  rw [(hasFDerivAt_planeWave k x).fderiv]
  simp [real_inner_comm]
  ring

/-- Testing `q_a` against a plane wave gives the Fourier sample. -/
theorem habPotForm_planeWave (a : R3 → R3) (k : R3) :
    habPotForm a (planeWave k) = habPotHat a k := by
  unfold habPotForm habPotHat
  congr 1
  funext x
  rw [fderiv_planeWave_apply]
  ring

theorem norm_planeWave (k x : R3) : ‖planeWave k x‖ = 1 := by
  unfold planeWave
  rw [Complex.norm_exp]
  simp

theorem continuous_planeWave_left (x : R3) : Continuous fun k : R3 => planeWave k x := by
  unfold planeWave
  fun_prop

/-- `k ↦ q̂_a(k)` is continuous when `a` and `|a|²` are integrable (e.g. `a ∈ L³`, compact
support). -/
theorem continuous_habPotHat {a : R3 → R3} (ha : Integrable a)
    (ha2 : Integrable fun x => ‖a x‖ ^ 2) : Continuous (habPotHat a) := by
  rw [continuous_iff_continuousAt]
  intro k₀
  unfold habPotHat
  refine continuousAt_of_dominated (bound := fun x => ‖a x‖ ^ 2 + 2 * π * ‖a x‖ * (‖k₀‖ + 1))
    ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun k => ?_
    refine AEStronglyMeasurable.mul ?_ ?_
    · refine AEStronglyMeasurable.add ?_ ?_
      · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable ha2.1)
      · refine aestronglyMeasurable_const.mul ?_
        refine Complex.continuous_ofReal.comp_aestronglyMeasurable ?_
        exact (continuous_id.inner continuous_const).comp_aestronglyMeasurable ha.1
    · refine Continuous.aestronglyMeasurable ?_
      unfold planeWave
      fun_prop
  · have hball : ∀ᶠ k in 𝓝 k₀, ‖k‖ ≤ ‖k₀‖ + 1 := by
      have : ∀ᶠ k in 𝓝 k₀, dist k k₀ < 1 := Metric.ball_mem_nhds k₀ one_pos
      filter_upwards [this] with k hk
      have := norm_le_norm_add_norm_sub' k k₀
      rw [dist_eq_norm] at hk
      linarith [norm_sub_rev k k₀]
    filter_upwards [hball] with k hk
    refine Eventually.of_forall fun x => ?_
    rw [norm_mul, norm_planeWave, mul_one]
    refine (norm_add_le _ _).trans ?_
    gcongr
    · simp
    · have hn : ‖(2 * π * Complex.I * ((inner ℝ (a x) k : ℝ) : ℂ))‖ =
          2 * π * |inner ℝ (a x) k| := by
        simp [abs_of_pos Real.pi_pos]
      rw [hn]
      have h1 : |inner ℝ (a x) k| ≤ ‖a x‖ * (‖k₀‖ + 1) :=
        (abs_real_inner_le_norm _ _).trans (by gcongr)
      nlinarith [Real.pi_pos]
  · exact ha2.add ((ha.norm.const_mul (2 * π)).mul_const (‖k₀‖ + 1))
  · refine Eventually.of_forall fun x => ?_
    refine Continuous.continuousAt ?_
    refine Continuous.mul ?_ (continuous_planeWave_left x)
    fun_prop

end Potential

/-! ## Section 2: frames: `ζ ↦ -ζ` and frames orthogonal to a given `k` -/

section Frames

/-- The frame `(-e₁, -e₂)`, giving `-ζ`. Haberman uses `ζ₂ = -ζ₁`. -/
def _root_.MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.HabFrame.neg
    (F : HabFrame) : HabFrame where
  e1 := -F.e1
  e2 := -F.e2
  norm_e1 := by rw [norm_neg, F.norm_e1]
  norm_e2 := by rw [norm_neg, F.norm_e2]
  inner_e1_e2 := by rw [inner_neg_left, inner_neg_right, neg_neg, F.inner_e1_e2]

theorem habZeta_neg (τ : ℝ) (F : HabFrame) (j : Fin 3) :
    habZeta τ F.neg j = -habZeta τ F j := by
  simp only [habZeta, HabFrame.neg, PiLp.neg_apply]
  push_cast
  ring

/-- Every `k ∈ ℝ³` is orthogonal to some frame: `k = 2r e₃` as in the proof of Thm 1.1. -/
theorem exists_habFrame_perp (k : R3) :
    ∃ F : HabFrame, inner ℝ F.e1 k = 0 ∧ inner ℝ F.e2 k = 0 := by
  have hdim : 2 ≤ Module.finrank ℝ (ℝ ∙ k)ᗮ := by
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ k)
    have h1 : Module.finrank ℝ (ℝ ∙ k) ≤ 1 := by
      simpa using finrank_span_le_card ({k} : Set R3)
    simp only [finrank_euclideanSpace, Fintype.card_fin] at h
    omega
  let b := stdOrthonormalBasis ℝ (ℝ ∙ k)ᗮ
  let i0 : Fin (Module.finrank ℝ (ℝ ∙ k)ᗮ) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank ℝ (ℝ ∙ k)ᗮ) := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hmem : ∀ v : (ℝ ∙ k)ᗮ, inner ℝ (v : R3) k = 0 := by
    intro v
    have := v.2
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
    rw [real_inner_comm]
    exact this
  refine ⟨⟨(b i0 : R3), (b i1 : R3), ?_, ?_, ?_⟩, hmem _, hmem _⟩
  · rw [Submodule.norm_coe]; exact b.orthonormal.1 i0
  · rw [Submodule.norm_coe]; exact b.orthonormal.1 i1
  · rw [← Submodule.coe_inner]; exact b.orthonormal.2 hne

end Frames

/-! ## Section 3: the CGO step and the quadratic bound (31) -/

section CGO

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Haberman's contraction: if `‖T‖ ≤ t < 1` then `ψ = f + Tψ` has a solution with
`‖ψ‖ ≤ ‖f‖/(1-t)`. With `T = Δ_ζ⁻¹ m_q`, `f = Δ_ζ⁻¹ q` and `‖Δ_ζ⁻¹‖ = 1` this is the CGO
`(Δ_ζ - m_q) ψ = q`. -/
theorem exists_fixed_of_contraction [CompleteSpace E] (T : E →L[ℂ] E) (f : E) {t : ℝ}
    (hT : ‖T‖ ≤ t) (ht : t < 1) :
    ∃ ψ : E, ψ = f + T ψ ∧ ‖ψ‖ ≤ ‖f‖ / (1 - t) := by
  have ht0 : 0 ≤ t := (norm_nonneg _).trans hT
  set K : NNReal := ⟨t, ht0⟩
  have hK : K < 1 := by
    change (⟨t, ht0⟩ : NNReal) < 1
    exact_mod_cast ht
  have hlip : LipschitzWith K (fun ψ : E => f + T ψ) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub]
    exact (T.le_opNorm _).trans (by gcongr; exact hT)
  have hc : ContractingWith K (fun ψ : E => f + T ψ) := ⟨hK, hlip⟩
  have : Nonempty E := ⟨0⟩
  set ψ := ContractingWith.fixedPoint _ hc
  have hψ : f + T ψ = ψ := ContractingWith.fixedPoint_isFixedPt hc
  refine ⟨ψ, hψ.symm, ?_⟩
  rw [le_div_iff₀ (by linarith)]
  have h1 : ‖ψ‖ ≤ ‖f‖ + t * ‖ψ‖ := by
    calc ‖ψ‖ = ‖f + T ψ‖ := by rw [hψ]
      _ ≤ ‖f‖ + ‖T ψ‖ := norm_add_le _ _
      _ ≤ ‖f‖ + t * ‖ψ‖ := by
        gcongr
        exact (T.le_opNorm _).trans (by gcongr)
  nlinarith

/-- The quadratic bound behind Haberman's (31): from the CGO identity
`D + L₁ψ₁ + L₂ψ₂ + B ψ₁ ψ₂ = 0`, `|D| ≤ c‖ψ₁‖ + c‖ψ₂‖ + c‖ψ₁‖‖ψ₂‖`. -/
theorem norm_le_of_cgo_identity (L₁ L₂ : E →L[ℂ] ℂ) (B : E →L[ℂ] E →L[ℂ] ℂ) {c : ℝ}
    (h₁ : ‖L₁‖ ≤ c) (h₂ : ‖L₂‖ ≤ c) (hB : ‖B‖ ≤ c) (ψ₁ ψ₂ : E) (D : ℂ)
    (hid : D + L₁ ψ₁ + L₂ ψ₂ + B ψ₁ ψ₂ = 0) :
    ‖D‖ ≤ c * ‖ψ₁‖ + c * ‖ψ₂‖ + c * ‖ψ₁‖ * ‖ψ₂‖ := by
  have hD : D = -(L₁ ψ₁ + L₂ ψ₂ + B ψ₁ ψ₂) := by linear_combination hid
  rw [hD, norm_neg]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_
  · exact (L₁.le_opNorm _).trans (by gcongr)
  · exact (L₂.le_opNorm _).trans (by gcongr)
  · calc ‖B ψ₁ ψ₂‖ ≤ ‖B ψ₁‖ * ‖ψ₂‖ := (B ψ₁).le_opNorm _
      _ ≤ ‖B‖ * ‖ψ₁‖ * ‖ψ₂‖ := by gcongr; exact B.le_opNorm _
      _ ≤ c * ‖ψ₁‖ * ‖ψ₂‖ := by gcongr

/-- The CGO step and (31) together: with all norms `≤ s ≤ 1/2`, the Fourier difference is at
most `6 s²`. -/
theorem norm_le_of_cgo_model [CompleteSpace E] (T₁ T₂ : E →L[ℂ] E) (f₁ f₂ : E)
    (L₁ L₂ : E →L[ℂ] ℂ) (B : E →L[ℂ] E →L[ℂ] ℂ) (D : ℂ) {s : ℝ} (hs : s ≤ 1 / 2)
    (hT₁ : ‖T₁‖ ≤ s) (hT₂ : ‖T₂‖ ≤ s) (hf₁ : ‖f₁‖ ≤ s) (hf₂ : ‖f₂‖ ≤ s)
    (hL₁ : ‖L₁‖ ≤ s) (hL₂ : ‖L₂‖ ≤ s) (hB : ‖B‖ ≤ s)
    (hid : ∀ ψ₁ ψ₂ : E, ψ₁ = f₁ + T₁ ψ₁ → ψ₂ = f₂ + T₂ ψ₂ →
      D + L₁ ψ₁ + L₂ ψ₂ + B ψ₁ ψ₂ = 0) :
    ‖D‖ ≤ 6 * s ^ 2 := by
  have hs0 : 0 ≤ s := (norm_nonneg B).trans hB
  have hs1 : s < 1 := by linarith
  obtain ⟨ψ₁, hψ₁, hn₁⟩ := exists_fixed_of_contraction T₁ f₁ hT₁ hs1
  obtain ⟨ψ₂, hψ₂, hn₂⟩ := exists_fixed_of_contraction T₂ f₂ hT₂ hs1
  have hb : ∀ {f : E} {ψ : E}, ‖f‖ ≤ s → ‖ψ‖ ≤ ‖f‖ / (1 - s) → ‖ψ‖ ≤ 2 * s := by
    intro f ψ hf hψ
    refine hψ.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg f]
  have hb₁ := hb hf₁ hn₁
  have hb₂ := hb hf₂ hn₂
  have h := norm_le_of_cgo_identity L₁ L₂ B hL₁ hL₂ hB ψ₁ ψ₂ D (hid ψ₁ ψ₂ hψ₁ hψ₂)
  have hp₁ := norm_nonneg ψ₁
  have hp₂ := norm_nonneg ψ₂
  calc ‖D‖ ≤ s * ‖ψ₁‖ + s * ‖ψ₂‖ + s * ‖ψ₁‖ * ‖ψ₂‖ := h
    _ ≤ s * (2 * s) + s * (2 * s) + s * (2 * s) * (2 * s) := by gcongr
    _ ≤ 6 * s ^ 2 := by nlinarith

end CGO

/-! ## Section 4: the limiting step -/

/-- Haberman's last step: `q̂₁ - q̂₂` is continuous and arbitrarily small at points arbitrarily
close to every `k`, so it vanishes. -/
theorem eq_of_approx_zero {D : R3 → ℂ} (hD : Continuous D)
    (h : ∀ k : R3, ∀ ε > 0, ∀ η > 0, ∃ k', dist k' k < η ∧ ‖D k'‖ ≤ ε) : D = 0 := by
  funext k
  by_contra hne
  have hpos : 0 < ‖D k‖ := norm_pos_iff.mpr hne
  have hU : ∀ᶠ k' in 𝓝 k, ‖D k‖ / 2 < ‖D k'‖ :=
    (hD.norm.continuousAt).eventually (lt_mem_nhds (by linarith))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp hU
  obtain ⟨k', hk', hsmall⟩ := h k (‖D k‖ / 4) (by linarith) η hη
  have := hball hk'
  linarith

/-! ## Section 5: Lemma 7.2 (Alessandrini) core -/

section Alessandrini

/-- The real weak form with a supplied (weak) gradient `dw` of the test function `w`. -/
def habPotFormR (a : R3 → R3) (w : R3 → ℝ) (dw : R3 → R3) : ℝ :=
  ∫ x, ‖a x‖ ^ 2 * w x - inner ℝ (dw x) (a x)

/-- Pointwise algebra of Lemma 7.2: with `w = G h`, `∇w = G((a₁+a₂)h + (a₁-a₂))` (here
`G = g₁g₂`, `h = log g₁ - log g₂`, `a_i = ∇ log g_i`), the two integrands differ by
`-G |a₁ - a₂|²`. -/
theorem alessandrini_pointwise (a₁ a₂ : R3) (G h : ℝ) :
    (‖a₁‖ ^ 2 * (G * h) - inner ℝ (G • (h • (a₁ + a₂) + (a₁ - a₂))) a₁) -
      (‖a₂‖ ^ 2 * (G * h) - inner ℝ (G • (h • (a₁ + a₂) + (a₁ - a₂))) a₂) =
      -(G * ‖a₁ - a₂‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq a₁, ← real_inner_self_eq_norm_sq a₂,
    ← real_inner_self_eq_norm_sq (a₁ - a₂)]
  simp only [inner_add_left, inner_sub_left, inner_sub_right, real_inner_smul_left]
  rw [real_inner_comm a₁ a₂]
  ring

/-- **Lemma 7.2 core.** If `q_{a₁}` and `q_{a₂}` agree on the Alessandrini test pair, and
`G > 0`, then `a₁ = a₂` a.e. (i.e. `∇ log γ₁ = ∇ log γ₂`). -/
theorem ae_eq_of_alessandrini {a₁ a₂ : R3 → R3} {G h : R3 → ℝ} (hG : ∀ x, 0 < G x)
    (hi₁ : Integrable fun x => ‖a₁ x‖ ^ 2 * (G x * h x) -
      inner ℝ (G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) (a₁ x))
    (hi₂ : Integrable fun x => ‖a₂ x‖ ^ 2 * (G x * h x) -
      inner ℝ (G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) (a₂ x))
    (heq : habPotFormR a₁ (fun x => G x * h x)
        (fun x => G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) =
      habPotFormR a₂ (fun x => G x * h x)
        (fun x => G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x)))) :
    a₁ =ᵐ[volume] a₂ := by
  unfold habPotFormR at heq
  have h0 : ∫ x, G x * ‖a₁ x - a₂ x‖ ^ 2 = 0 := by
    have hsub := integral_sub hi₁ hi₂
    rw [heq, sub_self] at hsub
    have : (fun x => G x * ‖a₁ x - a₂ x‖ ^ 2) = fun x => -((‖a₁ x‖ ^ 2 * (G x * h x) -
        inner ℝ (G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) (a₁ x)) -
        (‖a₂ x‖ ^ 2 * (G x * h x) -
        inner ℝ (G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) (a₂ x))) := by
      funext x
      rw [alessandrini_pointwise, neg_neg]
    rw [this, integral_neg, hsub, neg_zero]
  have hint : Integrable fun x => G x * ‖a₁ x - a₂ x‖ ^ 2 := by
    have := (hi₁.sub hi₂).neg
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.neg_apply, Pi.sub_apply]
    rw [alessandrini_pointwise, neg_neg]
  have hnn : 0 ≤ᵐ[volume] fun x => G x * ‖a₁ x - a₂ x‖ ^ 2 :=
    Eventually.of_forall fun x => mul_nonneg (hG x).le (sq_nonneg _)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp h0
  filter_upwards [hz] with x hx
  have : ‖a₁ x - a₂ x‖ ^ 2 = 0 := by
    rcases mul_eq_zero.mp hx with h | h
    · exact absurd h (hG x).ne'
    · exact h
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

end Alessandrini

/-! ## Section 6: the named pieces -/

section Pieces

/-- `‖q_a‖²_{X^{-1/2}_{τ,F}} ≤ ε`, stated by duality against Schwartz functions. -/
def HabPotSmall (τ : ℝ) (F : HabFrame) (a : R3 → R3) (ε : ℝ≥0∞) : Prop :=
  ∀ u : 𝓢(R3, ℂ), ‖habPotForm a u‖ₑ ^ 2 ≤ ε * habX τ F (1 / 2) u

/-- `‖m_{q_a}‖² ≤ ε` as a bilinear bound (Haberman (22)): the pairing `∫ q u v` (no conjugate)
pairs `u ∈ X^{1/2}_ζ` with `v ∈ X^{1/2}_{-ζ}`, since `∫ f g = ∫ f̂(ξ) ĝ(-ξ)` and
`|p_ζ(-ξ)| = |p_{-ζ}(ξ)|`. -/
def HabMulSmall (τ : ℝ) (F : HabFrame) (a : R3 → R3) (ε : ℝ≥0∞) : Prop :=
  ∀ u v : 𝓢(R3, ℂ),
    ‖habPotForm a (fun x => u x * v x)‖ₑ ^ 2 ≤ ε * habX τ F (1 / 2) u * habX τ F.neg (1 / 2) v

/-- Both potentials are `ε`-small (norm and multiplier) at `ζ(τ,F)` and at `-ζ(τ,F)`: Haberman's
`F(τ,U)` before (29). -/
def HabSmallAt (τ : ℝ) (F : HabFrame) (a₁ a₂ : R3 → R3) (ε : ℝ) : Prop :=
  ∀ a, (a = a₁ ∨ a = a₂) → ∀ G, (G = F ∨ G = F.neg) →
    HabPotSmall τ G a (ENNReal.ofReal (ε ^ 2)) ∧ HabMulSmall τ G a (ENNReal.ofReal (ε ^ 2))

/-- **Piece (AH81 line): Haberman Thm 5.3 + the selection before (30).** For every frame, every
`ε, η > 0` and every `M₀`, some `τ ≥ M₀` and some rotation `U` within `η` of the identity make
both potentials `ε`-small at `±ζ(τ, U F)`. -/
structure HabermanGoodFrames (a₁ a₂ : R3 → R3) : Prop where
  good : ∀ (F : HabFrame) (ε η M₀ : ℝ), 0 < ε → 0 < η →
    ∃ τ, M₀ ≤ τ ∧ ∃ U : R3 ≃ₗᵢ[ℝ] R3, (∀ x, ‖U x - x‖ ≤ η * ‖x‖) ∧
      HabSmallAt τ (F.map U) a₁ a₂ ε

/-- **Piece: the CGO model (Lemma 7.1 of Brown 2003 + Lemmas 3.3, 4.2, 6.1–6.3).** For `k`
orthogonal to the frame with `‖k‖ ≤ ρ` and `4ρ + 1 ≤ τ`, smallness at `±ζ` yields a Banach model in which the
CGO equations are `ψ_j = f_j + T_j ψ_j` and the Alessandrini/Brown identity with the CGO solutions
`e^{x·ζ̃_j}(1 + ψ_j)` reads `q̂₁(k) - q̂₂(k) + L₁ψ₁ + L₂ψ₂ + Bψ₁ψ₂ = 0`; all norms are `≤ C ε` with
`C` uniform in `τ` and the frame. The fixed modulation `e^{-ix·k}` that moves `ζ₂ = -ζ₁` to
`ζ̃₂` (Haberman's Thm 1.1 proof, Lemma 6.3) is absorbed inside this piece, not in
`HabermanGoodFrames`. -/
structure HabermanCGOModel (a₁ a₂ : R3 → R3) : Prop where
  model : ∀ ρ : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ) (F : HabFrame) (k : R3) (ε : ℝ), 0 < ε →
    ‖k‖ ≤ ρ → 4 * ρ + 1 ≤ τ → inner ℝ F.e1 k = 0 → inner ℝ F.e2 k = 0 → HabSmallAt τ F a₁ a₂ ε →
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : CompleteSpace E)
      (T₁ T₂ : E →L[ℂ] E) (f₁ f₂ : E) (L₁ L₂ : E →L[ℂ] ℂ) (B : E →L[ℂ] E →L[ℂ] ℂ),
      ‖T₁‖ ≤ C * ε ∧ ‖T₂‖ ≤ C * ε ∧ ‖f₁‖ ≤ C * ε ∧ ‖f₂‖ ≤ C * ε ∧
      ‖L₁‖ ≤ C * ε ∧ ‖L₂‖ ≤ C * ε ∧ ‖B‖ ≤ C * ε ∧
      ∀ ψ₁ ψ₂ : E, ψ₁ = f₁ + T₁ ψ₁ → ψ₂ = f₂ + T₂ ψ₂ →
        habPotHat a₁ k - habPotHat a₂ k + L₁ ψ₁ + L₂ ψ₂ + B ψ₁ ψ₂ = 0

/-- **Piece: `q̂₁ = q̂₂ ⇒ q₁ = q₂` on the Alessandrini test pair** (Fourier injectivity in `H^{-1}`
and the `W^{1,3}` product/chain rule for `w = g₁g₂ log(g₁/g₂)`). -/
def HabermanAlessandriniBridge (a₁ a₂ : R3 → R3) (G h : R3 → ℝ) : Prop :=
  habPotHat a₁ = habPotHat a₂ →
    habPotFormR a₁ (fun x => G x * h x)
        (fun x => G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) =
      habPotFormR a₂ (fun x => G x * h x)
        (fun x => G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x)))

theorem habPotForm_zero (w : R3 → ℂ) : habPotForm 0 w = 0 := by
  simp [habPotForm]

/-- Satisfiability: the averaging piece holds for `γ = 1` (`a = 0`). -/
theorem habermanGoodFrames_zero : HabermanGoodFrames 0 0 := by
  refine ⟨fun F ε η M₀ _ hη => ⟨M₀, le_rfl, LinearIsometryEquiv.refl ℝ R3, ?_, ?_⟩⟩
  · intro x
    have : (LinearIsometryEquiv.refl ℝ R3) x = x := rfl
    rw [this, sub_self, norm_zero]
    positivity
  · intro a ha G _
    have : a = 0 := by rcases ha with h | h <;> exact h
    subst this
    refine ⟨fun u => ?_, fun u v => ?_⟩ <;> simp [habPotForm_zero]

/-- Satisfiability: the CGO piece holds whenever the two potentials coincide. -/
theorem habermanCGOModel_self (a : R3 → R3) : HabermanCGOModel a a := by
  refine ⟨fun ρ => ⟨0, le_rfl, fun τ F k ε hε _ _ _ _ _ => ?_⟩⟩
  refine ⟨ℂ, inferInstance, inferInstance, inferInstance, 0, 0, 0, 0, 0, 0, 0, ?_⟩
  simp only [zero_mul, norm_zero, le_refl, true_and]
  refine ⟨ContinuousLinearMap.opNorm_zero.le, ?_⟩
  intro ψ₁ ψ₂ _ _
  simp

end Pieces

/-! ## Section 7: the conditional capstones -/

/-- **CONDITIONAL (Haberman Thm 1.1, Fourier part).** From the averaging piece and the CGO
piece, `q̂₁ = q̂₂` everywhere. -/
theorem haberman_fourier_eq_conditional {a₁ a₂ : R3 → R3}
    (ha₁ : Integrable a₁) (ha₁' : Integrable fun x => ‖a₁ x‖ ^ 2)
    (ha₂ : Integrable a₂) (ha₂' : Integrable fun x => ‖a₂ x‖ ^ 2)
    (hG : HabermanGoodFrames a₁ a₂) (hM : HabermanCGOModel a₁ a₂) :
    habPotHat a₁ = habPotHat a₂ := by
  have hD : Continuous fun k => habPotHat a₁ k - habPotHat a₂ k :=
    (continuous_habPotHat ha₁ ha₁').sub (continuous_habPotHat ha₂ ha₂')
  have hz := eq_of_approx_zero hD ?_
  · funext k
    have := congrFun hz k
    simpa [sub_eq_zero] using this
  intro k ε hε η hη
  obtain ⟨F, hF1, hF2⟩ := exists_habFrame_perp k
  obtain ⟨C, hC, hmodel⟩ := hM.model (‖k‖ + 1)
  -- choose the smallness level
  set s : ℝ := min (1 / 2) (ε / 6) with hs_def
  have hs0 : 0 < s := lt_min (by norm_num) (by linarith)
  set ε₀ : ℝ := s / (C + 1) with hε₀
  have hε₀0 : 0 < ε₀ := div_pos hs0 (by linarith)
  have hCε : C * ε₀ ≤ s := by
    rw [hε₀, mul_div_assoc']
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨τ, hτ, U, hU, hsmall⟩ :=
    hG.good F ε₀ (η / (‖k‖ + 1)) (4 * (‖k‖ + 1) + 1) hε₀0 (div_pos hη (by positivity))
  refine ⟨U k, ?_, ?_⟩
  · rw [dist_eq_norm]
    calc ‖U k - k‖ ≤ η / (‖k‖ + 1) * ‖k‖ := hU k
      _ < η := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg k]
  · have hk1 : inner ℝ (F.map U).e1 (U k) = 0 := by
      simp only [HabFrame.map, LinearIsometryEquiv.inner_map_map, hF1]
    have hk2 : inner ℝ (F.map U).e2 (U k) = 0 := by
      simp only [HabFrame.map, LinearIsometryEquiv.inner_map_map, hF2]
    obtain ⟨E, i1, i2, i3, T₁, T₂, f₁, f₂, L₁, L₂, B, h1, h2, h3, h4, h5, h6, h7, hid⟩ :=
      hmodel τ (F.map U) (U k) ε₀ hε₀0 (by rw [LinearIsometryEquiv.norm_map]; linarith)
        (by linarith) hk1 hk2 hsmall
    have hs12 : s ≤ 1 / 2 := min_le_left _ _
    have hbound := norm_le_of_cgo_model T₁ T₂ f₁ f₂ L₁ L₂ B
      (habPotHat a₁ (U k) - habPotHat a₂ (U k)) hs12
      (h1.trans hCε) (h2.trans hCε) (h3.trans hCε) (h4.trans hCε)
      (h5.trans hCε) (h6.trans hCε) (h7.trans hCε) hid
    have hs6 : s ≤ ε / 6 := min_le_right _ _
    calc ‖habPotHat a₁ (U k) - habPotHat a₂ (U k)‖ ≤ 6 * s ^ 2 := hbound
      _ ≤ ε := by nlinarith

/-- **CONDITIONAL (Haberman Thm 1.1, `W^{1,3}` Calderón uniqueness in `ℝ³`).**

`a_i = ½∇ log γ_i` (`L³`, compact support, so `a_i, |a_i|² ∈ L¹`); `G = √(γ₁γ₂) > 0`,
`h = ½(log γ₁ - log γ₂)`. The data `EqualData` (equal weak `H¹` DtN maps) enter only through the
CGO piece. Pieces taken as hypotheses: `hG` (AH81 Thm 5.3), `hM` (Brown Lemma 7.1 + CGO
estimates), `hB` (Fourier injectivity in `H^{-1}`), `hlog` (zero weak gradient + known collar),
and the integrability side conditions of Lemma 7.2. Conclusion: `γ₁ = γ₂` a.e. -/
theorem haberman_w13_calderon_3D_conditional {EqualData : Prop} (hdata : EqualData)
    {γ₁ γ₂ : R3 → ℝ} {a₁ a₂ : R3 → R3} {G h : R3 → ℝ}
    (ha₁ : Integrable a₁) (ha₁' : Integrable fun x => ‖a₁ x‖ ^ 2)
    (ha₂ : Integrable a₂) (ha₂' : Integrable fun x => ‖a₂ x‖ ^ 2)
    (hGpos : ∀ x, 0 < G x)
    (hi₁ : Integrable fun x => ‖a₁ x‖ ^ 2 * (G x * h x) -
      inner ℝ (G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) (a₁ x))
    (hi₂ : Integrable fun x => ‖a₂ x‖ ^ 2 * (G x * h x) -
      inner ℝ (G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) (a₂ x))
    (hG : HabermanGoodFrames a₁ a₂) (hM : EqualData → HabermanCGOModel a₁ a₂)
    (hB : HabermanAlessandriniBridge a₁ a₂ G h)
    (hlog : a₁ =ᵐ[volume] a₂ → γ₁ =ᵐ[volume] γ₂) :
    γ₁ =ᵐ[volume] γ₂ :=
  hlog (ae_eq_of_alessandrini hGpos hi₁ hi₂
    (hB (haberman_fourier_eq_conditional ha₁ ha₁' ha₂ ha₂' hG (hM hdata))))

/-- **AH93 capstone, `hlog` discharged (CONDITIONAL).** As `haberman_w13_calderon_3D_conditional`,
with `γ_i = exp (2 f_i)` (so `f_i = ½ log γ_i`, integrable because `γ_i = 1` outside a ball) and
`a_i` the weak gradient of `f_i`. The step "equal gradients give equal conductivities" is now
proved (`WeakGradZeroR3.ae_eq_exp_of_hasWeakGrad`); the remaining named hypotheses are
`HabermanGoodFrames` (AH81 Thm 5.3), `HabermanCGOModel` and `HabermanAlessandriniBridge`. -/
theorem haberman_w13_calderon_3D_of_weakGrad_conditional {EqualData : Prop} (hdata : EqualData)
    {γ₁ γ₂ f₁ f₂ : R3 → ℝ} {a₁ a₂ : R3 → R3} {G h : R3 → ℝ}
    (hγ₁ : ∀ x, γ₁ x = Real.exp (2 * f₁ x)) (hγ₂ : ∀ x, γ₂ x = Real.exp (2 * f₂ x))
    (hf₁ : Integrable f₁) (hf₂ : Integrable f₂)
    (hw₁ : WeakGradZeroR3.HasWeakGrad f₁ a₁) (hw₂ : WeakGradZeroR3.HasWeakGrad f₂ a₂)
    (ha₁ : Integrable a₁) (ha₁' : Integrable fun x => ‖a₁ x‖ ^ 2)
    (ha₂ : Integrable a₂) (ha₂' : Integrable fun x => ‖a₂ x‖ ^ 2)
    (hGpos : ∀ x, 0 < G x)
    (hi₁ : Integrable fun x => ‖a₁ x‖ ^ 2 * (G x * h x) -
      inner ℝ (G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) (a₁ x))
    (hi₂ : Integrable fun x => ‖a₂ x‖ ^ 2 * (G x * h x) -
      inner ℝ (G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) (a₂ x))
    (hG : HabermanGoodFrames a₁ a₂) (hM : EqualData → HabermanCGOModel a₁ a₂)
    (hB : HabermanAlessandriniBridge a₁ a₂ G h) :
    γ₁ =ᵐ[volume] γ₂ :=
  haberman_w13_calderon_3D_conditional hdata ha₁ ha₁' ha₂ ha₂' hGpos hi₁ hi₂ hG hM hB
    (WeakGradZeroR3.ae_eq_exp_of_hasWeakGrad hγ₁ hγ₂ hf₁ hf₂ hw₁ hw₂)

section FourierBridge

/-! ### Piece 1, Fourier half: `q̂₁ = q̂₂ ⇒ ⟨q₁, φ⟩ = ⟨q₂, φ⟩` on Schwartz tests (proved)

`⟨q_a, 𝓕 χ⟩ = ∫ χ q̂_a` by Fubini, so equal `q̂` give equal forms on every Schwartz test. What
remains of `HabermanAlessandriniBridge` is the passage from Schwartz tests to the Alessandrini test
`w = g₁g₂ log(g₁/g₂)` (density in `W^{1,3}` plus the product/chain rule), named
`HabermanTestDensity`. -/

open scoped FourierTransform

theorem fourier_eq_planeWave (χ : R3 → ℂ) (x : R3) :
    𝓕 χ x = ∫ k, planeWave k x * χ k := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp only [smul_eq_mul, planeWave]
  rw [real_inner_comm x k]
  congr 2
  push_cast
  ring

theorem integrable_fourierSMulRight {χ : R3 → ℂ} (hχ : Integrable χ)
    (hkχ : Integrable fun k => ‖k‖ * ‖χ k‖) :
    Integrable (VectorFourier.fourierSMulRight (innerSL ℝ) χ) := by
  refine (hkχ.const_mul (2 * π)).mono' (hχ.aestronglyMeasurable.fourierSMulRight) ?_
  refine Eventually.of_forall fun k => ?_
  rw [VectorFourier.norm_fourierSMulRight, innerSL_apply_norm, mul_assoc]

theorem fderiv_fourier_apply {χ : R3 → ℂ} (hχ : Integrable χ)
    (hkχ : Integrable fun k => ‖k‖ * ‖χ k‖) (x v : R3) :
    fderiv ℝ (𝓕 χ) x v =
      ∫ k, (-(2 * π * Complex.I) * ((inner ℝ v k : ℝ) : ℂ)) * planeWave k x * χ k := by
  rw [Real.fderiv_fourier hχ hkχ,
    Real.fourier_continuousLinearMap_apply (integrable_fourierSMulRight hχ hkχ),
    fourier_eq_planeWave]
  congr 1; funext k
  rw [VectorFourier.fourierSMulRight_apply, innerSL_apply_apply, real_inner_comm]
  simp only [smul_eq_mul, Complex.real_smul]
  ring

theorem continuous_planeWave_uncurry : Continuous fun z : R3 × R3 => planeWave z.2 z.1 := by
  unfold planeWave
  fun_prop

/-- **Fourier side of the potential form.** For a Fourier-synthesised test `φ = 𝓕 χ`
(`χ` and `|k| χ` integrable), `⟨q_a, φ⟩ = ∫ χ(k) q̂_a(k) dk`. -/
theorem habPotForm_fourier {a : R3 → R3} (ha : Integrable a)
    (ha2 : Integrable fun x => ‖a x‖ ^ 2) {χ : R3 → ℂ} (hχ : Integrable χ)
    (hkχ : Integrable fun k => ‖k‖ * ‖χ k‖) :
    habPotForm a (𝓕 χ) = ∫ k, χ k * habPotHat a k := by
  set K : R3 → R3 → ℂ := fun x k =>
    (((‖a x‖ ^ 2 : ℝ) : ℂ) + 2 * π * Complex.I * ((inner ℝ (a x) k : ℝ) : ℂ)) *
      planeWave k x * χ k with hK
  have hKint : Integrable (Function.uncurry K) (volume.prod volume) := by
    have hb : Integrable (fun z : R3 × R3 =>
        ‖a z.1‖ ^ 2 * ‖χ z.2‖ + 2 * π * (‖a z.1‖ * (‖z.2‖ * ‖χ z.2‖)))
        (volume.prod volume) :=
      (ha2.mul_prod hχ.norm).add ((ha.norm.mul_prod hkχ).const_mul (2 * π))
    refine hb.mono' ?_ (Eventually.of_forall fun z => ?_)
    · have h1 : AEStronglyMeasurable (fun z : R3 × R3 => a z.1) (volume.prod volume) :=
        ha.aestronglyMeasurable.comp_fst
      have h2 : AEStronglyMeasurable (fun z : R3 × R3 => χ z.2) (volume.prod volume) :=
        hχ.aestronglyMeasurable.comp_snd
      have h3 : AEStronglyMeasurable (fun z : R3 × R3 => z.2) (volume.prod volume) :=
        continuous_snd.aestronglyMeasurable
      refine (((Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((h1.norm.pow 2))).add (aestronglyMeasurable_const.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable (h1.inner h3)))).mul
        continuous_planeWave_uncurry.aestronglyMeasurable).mul h2
    · simp only [Function.uncurry, hK, norm_mul, norm_planeWave, mul_one]
      calc ‖((‖a z.1‖ ^ 2 : ℝ) : ℂ) + 2 * π * Complex.I * ((inner ℝ (a z.1) z.2 : ℝ) : ℂ)‖ *
            ‖χ z.2‖
          ≤ (‖a z.1‖ ^ 2 + 2 * π * (‖a z.1‖ * ‖z.2‖)) * ‖χ z.2‖ := by
            gcongr
            refine (norm_add_le _ _).trans ?_
            gcongr
            · simp
            · simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
                mul_one, Real.norm_eq_abs, abs_of_pos pi_pos]
              gcongr
              exact abs_real_inner_le_norm _ _
        _ = _ := by ring
  have hpt : ∀ x, ((‖a x‖ ^ 2 : ℝ) : ℂ) * 𝓕 χ x - fderiv ℝ (𝓕 χ) x (a x) = ∫ k, K x k := by
    intro x
    have hi1 : Integrable fun k => planeWave k x * χ k :=
      hχ.bdd_mul (c := 1) (continuous_planeWave_left x).aestronglyMeasurable
        (Eventually.of_forall fun k => (norm_planeWave k x).le)
    have hi2 : Integrable fun k =>
        (-(2 * π * Complex.I) * ((inner ℝ (a x) k : ℝ) : ℂ)) * planeWave k x * χ k := by
      refine (hkχ.const_mul (2 * π * ‖a x‖)).mono' ?_ (Eventually.of_forall fun k => ?_)
      · refine ((aestronglyMeasurable_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)).aestronglyMeasurable).mul
          (continuous_planeWave_left x).aestronglyMeasurable).mul hχ.aestronglyMeasurable
      · simp only [norm_mul, norm_neg, norm_planeWave, mul_one, Complex.norm_ofNat,
          Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, abs_of_pos pi_pos]
        calc 2 * π * |inner ℝ (a x) k| * ‖χ k‖ ≤ 2 * π * (‖a x‖ * ‖k‖) * ‖χ k‖ := by
              gcongr; exact abs_real_inner_le_norm _ _
          _ = _ := by ring
    rw [fourier_eq_planeWave, fderiv_fourier_apply hχ hkχ, ← integral_const_mul,
      ← integral_sub (hi1.const_mul _) hi2]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only [hK]
    ring
  calc habPotForm a (𝓕 χ) = ∫ x, ∫ k, K x k := integral_congr_ae (Eventually.of_forall hpt)
    _ = ∫ k, ∫ x, K x k := integral_integral_swap hKint
    _ = ∫ k, χ k * habPotHat a k := by
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      simp only [hK, habPotHat]
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      ring

/-- **Fourier injectivity on synthesised tests.** Equal `q̂` give equal forms on every `𝓕 χ`. -/
theorem habPotForm_fourier_eq {a₁ a₂ : R3 → R3} (ha₁ : Integrable a₁)
    (ha₁' : Integrable fun x => ‖a₁ x‖ ^ 2) (ha₂ : Integrable a₂)
    (ha₂' : Integrable fun x => ‖a₂ x‖ ^ 2) (hq : habPotHat a₁ = habPotHat a₂)
    {χ : R3 → ℂ} (hχ : Integrable χ) (hkχ : Integrable fun k => ‖k‖ * ‖χ k‖) :
    habPotForm a₁ (𝓕 χ) = habPotForm a₂ (𝓕 χ) := by
  rw [habPotForm_fourier ha₁ ha₁' hχ hkχ, habPotForm_fourier ha₂ ha₂' hχ hkχ, hq]

/-- **Fourier injectivity on Schwartz tests.** `q̂₁ = q̂₂` gives `⟨q₁, φ⟩ = ⟨q₂, φ⟩` for every
Schwartz `φ` (write `φ = 𝓕 (𝓕⁻ φ)`). -/
theorem habPotForm_schwartz_eq {a₁ a₂ : R3 → R3} (ha₁ : Integrable a₁)
    (ha₁' : Integrable fun x => ‖a₁ x‖ ^ 2) (ha₂ : Integrable a₂)
    (ha₂' : Integrable fun x => ‖a₂ x‖ ^ 2) (hq : habPotHat a₁ = habPotHat a₂)
    (φ : SchwartzMap R3 ℂ) :
    habPotForm a₁ φ = habPotForm a₂ φ := by
  set χ : SchwartzMap R3 ℂ := 𝓕⁻ φ
  have hφ : (φ : R3 → ℂ) = 𝓕 (χ : R3 → ℂ) := by
    rw [← SchwartzMap.fourier_coe, FourierInvPair.fourier_fourierInv_eq]
  have hkχ : Integrable fun k => ‖k‖ * ‖χ k‖ := by
    simpa using χ.integrable_pow_mul volume 1
  rw [hφ]
  exact habPotForm_fourier_eq ha₁ ha₁' ha₂ ha₂' hq χ.integrable hkχ

/-- **Piece (remaining half of the bridge): density of Schwartz tests.** Equality of the two
forms on all Schwartz tests extends to the Alessandrini pair `(w, ∇w) = (G h, G((a₁+a₂)h +
(a₁-a₂)))`. In Haberman's setting `G = g₁ g₂`, `h = log g₁ - log g₂` are bounded, `∇w ∈ L³` with
compact support and `a_i ∈ L³`, and this is mollification plus Hölder. -/
def HabermanTestDensity (a₁ a₂ : R3 → R3) (G h : R3 → ℝ) : Prop :=
  (∀ φ : SchwartzMap R3 ℂ, habPotForm a₁ φ = habPotForm a₂ φ) →
    habPotFormR a₁ (fun x => G x * h x)
        (fun x => G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) =
      habPotFormR a₂ (fun x => G x * h x)
        (fun x => G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x)))

/-- The bridge follows from the density piece: its Fourier half is `habPotForm_schwartz_eq`. -/
theorem habermanAlessandriniBridge_of_density {a₁ a₂ : R3 → R3} {G h : R3 → ℝ}
    (ha₁ : Integrable a₁) (ha₁' : Integrable fun x => ‖a₁ x‖ ^ 2) (ha₂ : Integrable a₂)
    (ha₂' : Integrable fun x => ‖a₂ x‖ ^ 2) (hD : HabermanTestDensity a₁ a₂ G h) :
    HabermanAlessandriniBridge a₁ a₂ G h := fun hq =>
  hD (habPotForm_schwartz_eq ha₁ ha₁' ha₂ ha₂' hq)

/-- **AH93 capstone, pieces 1 (Fourier half) and 2 discharged (CONDITIONAL).** Remaining named
hypotheses: `HabermanGoodFrames` (AH81 Thm 5.3), `HabermanCGOModel` (Brown + CGO estimates) and
`HabermanTestDensity` (Schwartz tests to the Alessandrini test). -/
theorem haberman_w13_calderon_3D_of_density_conditional {EqualData : Prop} (hdata : EqualData)
    {γ₁ γ₂ f₁ f₂ : R3 → ℝ} {a₁ a₂ : R3 → R3} {G h : R3 → ℝ}
    (hγ₁ : ∀ x, γ₁ x = Real.exp (2 * f₁ x)) (hγ₂ : ∀ x, γ₂ x = Real.exp (2 * f₂ x))
    (hf₁ : Integrable f₁) (hf₂ : Integrable f₂)
    (hw₁ : WeakGradZeroR3.HasWeakGrad f₁ a₁) (hw₂ : WeakGradZeroR3.HasWeakGrad f₂ a₂)
    (ha₁ : Integrable a₁) (ha₁' : Integrable fun x => ‖a₁ x‖ ^ 2)
    (ha₂ : Integrable a₂) (ha₂' : Integrable fun x => ‖a₂ x‖ ^ 2)
    (hGpos : ∀ x, 0 < G x)
    (hi₁ : Integrable fun x => ‖a₁ x‖ ^ 2 * (G x * h x) -
      inner ℝ (G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) (a₁ x))
    (hi₂ : Integrable fun x => ‖a₂ x‖ ^ 2 * (G x * h x) -
      inner ℝ (G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) (a₂ x))
    (hG : HabermanGoodFrames a₁ a₂) (hM : EqualData → HabermanCGOModel a₁ a₂)
    (hD : HabermanTestDensity a₁ a₂ G h) :
    γ₁ =ᵐ[volume] γ₂ :=
  haberman_w13_calderon_3D_of_weakGrad_conditional hdata hγ₁ hγ₂ hf₁ hf₂ hw₁ hw₂
    ha₁ ha₁' ha₂ ha₂' hGpos hi₁ hi₂ hG hM
    (habermanAlessandriniBridge_of_density ha₁ ha₁' ha₂ ha₂' hD)

end FourierBridge

end MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
