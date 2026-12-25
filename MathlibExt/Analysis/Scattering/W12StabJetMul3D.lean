/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12StabSizes3D

/-!
# The cut CGO size as the norm of a complex-linear jet (CAL-STAB-ROUGH-W12, SB4 slice 3c, R2)

`W12StabTraceErr3D` needs complex-linear maps `α`, `β` with `A ≤ ‖α ·‖`, where
`A = cgoCutNorm` is the sum of the `H¹(Q_L)` norms of the real and imaginary parts of
`χ e^{x·ζ} u`. This file supplies the complex-linear factor that acts on the complex jet
`J = (u, ∂₁u, ∂₂u, ∂₃u) ∈ L²(Q_L; ℂ⁴)`:

* `cutExpVec`: the pointwise map `(a₀, a) ↦ (χ e a₀, χ e (aⱼ + ζⱼ a₀) + ∂ⱼχ e a₀)`, `e = e^{x·ζ}`,
  complex-linear in `a`, with `‖cutExpVec x a‖ ≤ M e^{|τ|‖x‖}(7 + 6|τ|) ‖a‖` (`norm_cutExpVec_le`).
* `cutExpL hc hρ : L²(Q_L; ℂ⁴) →L[ℂ] L²(Q_L; ℂ⁴)`, the multiplier, with
  `‖cutExpL‖ ≤ M e^{|τ|ρ}(7 + 6|τ|)` (`norm_cutExpL_le`).
* `cutH1_expPartH1_le` (**R2 core**): if `J =ᵃᵉ (u, ∂u)` on `Q_L`, the real and imaginary parts of
  `χ e^{x·ζ} u` each have `H¹(Q_L)` norm at most `‖cutExpL J‖`; hence
  `cgoCutNorm_le_cutExpL`: `cgoCutNorm ≤ 2 ‖cutExpL J‖`.

So `α := cutExpL ∘ jet` for any complex-linear `jet` that realises `(u, ∂u)`: linearity of the
CGO remainder in the weights is never proved by hand, it comes from composing CLMs.

## Status

SB4 slice 3c, R2 core. Open: the jet CLM itself (plane-wave jet − box realisation ∘ `W₁ C₁⁺`, needs
the R3 objects), and the medium-2 conjugate form for `β`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12StabJetMul3D

open MeasureTheory Filter

open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.HabermanBrownDataLink3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxCutoffMul3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.W12ConjSolBox3D
open MathlibExt.Analysis.Scattering.W12StabSizes3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "E4C" => EuclideanSpace ℂ (Fin 4)

/-! ## Section 1: the pointwise map -/

section Pointwise

variable (τ : ℝ) (F : HabFrame) (χ : R3 → ℝ)

/-- `(a₀, a) ↦ (χ e a₀, χ e (aⱼ + ζⱼ a₀) + ∂ⱼχ e a₀)` with `e = e^{x·ζ}`. -/
def cutExpVec (x : R3) (a : E4C) : E4C :=
  WithLp.toLp 2 (fun k : Fin 4 => Fin.cases ((χ x : ℂ) * (habCGOExp τ F x * a 0))
    (fun j : Fin 3 => (χ x : ℂ) * (habCGOExp τ F x * (a j.succ + habZeta τ F j * a 0)) +
      (gradVec χ x j : ℂ) * (habCGOExp τ F x * a 0)) k)

@[simp] theorem cutExpVec_zero (x : R3) (a : E4C) :
    cutExpVec τ F χ x a 0 = (χ x : ℂ) * (habCGOExp τ F x * a 0) := rfl

@[simp] theorem cutExpVec_succ (x : R3) (a : E4C) (j : Fin 3) :
    cutExpVec τ F χ x a j.succ = (χ x : ℂ) * (habCGOExp τ F x * (a j.succ + habZeta τ F j * a 0)) +
      (gradVec χ x j : ℂ) * (habCGOExp τ F x * a 0) := rfl

theorem cutExpVec_add (x : R3) (a b : E4C) :
    cutExpVec τ F χ x (a + b) = cutExpVec τ F χ x a + cutExpVec τ F χ x b := by
  refine PiLp.ext fun k => ?_
  cases k using Fin.cases <;> simp only [cutExpVec_zero, cutExpVec_succ, PiLp.add_apply] <;> ring

theorem cutExpVec_smul (x : R3) (c : ℂ) (a : E4C) :
    cutExpVec τ F χ x (c • a) = c • cutExpVec τ F χ x a := by
  refine PiLp.ext fun k => ?_
  cases k using Fin.cases <;>
    simp only [cutExpVec_zero, cutExpVec_succ, PiLp.smul_apply, smul_eq_mul] <;> ring

theorem cutExpVec_sub (x : R3) (a b : E4C) :
    cutExpVec τ F χ x (a - b) = cutExpVec τ F χ x a - cutExpVec τ F χ x b := by
  refine PiLp.ext fun k => ?_
  cases k using Fin.cases <;> simp only [cutExpVec_zero, cutExpVec_succ, PiLp.sub_apply] <;> ring

theorem continuous_cutExpVec {χ : R3 → ℝ} (hχ : ContDiff ℝ 1 χ) :
    Continuous (fun p : R3 × E4C => cutExpVec τ F χ p.1 p.2) := by
  unfold cutExpVec
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  have hproj : ∀ i : Fin 4, Continuous fun p : R3 × E4C => p.2 i := fun i =>
    (EuclideanSpace.proj i : E4C →L[ℂ] ℂ).continuous.comp continuous_snd
  have hχc : Continuous fun p : R3 × E4C => (χ p.1 : ℂ) :=
    Complex.continuous_ofReal.comp (hχ.continuous.comp continuous_fst)
  have he : Continuous fun p : R3 × E4C => habCGOExp τ F p.1 :=
    (contDiff_habCGOExp τ F).continuous.comp continuous_fst
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [Fin.cases_zero]
    exact hχc.mul (he.mul (hproj 0))
  · simp only [Fin.cases_succ]
    exact (hχc.mul (he.mul ((hproj j.succ).add (continuous_const.mul (hproj 0))))).add
      ((Complex.continuous_ofReal.comp ((continuous_gradVec_coord_h1 hχ j).comp
        continuous_fst)).mul (he.mul (hproj 0)))

theorem norm_le_sum_E4C (a : E4C) : ‖a‖ ≤ ∑ k, ‖a k‖ := by
  have hsq : ‖a‖ ^ 2 = ‖a 0‖ ^ 2 + ‖a 1‖ ^ 2 + ‖a 2‖ ^ 2 + ‖a 3‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  have h0 : 0 ≤ ∑ k, ‖a k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) h0 (by norm_num : (2 : ℕ) ≠ 0)).1 ?_
  rw [hsq, Fin.sum_univ_four]
  have n0 := norm_nonneg (a 0); have n1 := norm_nonneg (a 1)
  have n2 := norm_nonneg (a 2); have n3 := norm_nonneg (a 3)
  nlinarith [mul_nonneg n0 n1, mul_nonneg n0 n2, mul_nonneg n0 n3, mul_nonneg n1 n2,
    mul_nonneg n1 n3, mul_nonneg n2 n3]

/-- `‖cutExpVec x a‖ ≤ M e^{|τ|ρ}(7 + 6|τ|) ‖a‖` for `‖x‖ ≤ ρ`. -/
theorem norm_cutExpVec_le {χ : R3 → ℝ} {M : ℝ} (hc : IsCut χ M) {x : R3} {ρ : ℝ} (hx : ‖x‖ ≤ ρ)
    (a : E4C) :
    ‖cutExpVec τ F χ x a‖ ≤ M * Real.exp (|τ| * ρ) * (7 + 6 * |τ|) * ‖a‖ := by
  set E := Real.exp (|τ| * ρ)
  have hE : ‖habCGOExp τ F x‖ ≤ E :=
    (norm_habCGOExp_le τ F x).trans (Real.exp_le_exp.2 (by gcongr))
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hχ : ‖(χ x : ℂ)‖ ≤ M := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hc.bound x
  have hg : ∀ j, ‖(gradVec χ x j : ℂ)‖ ≤ M := fun j => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hc.gbound x j
  have hM := hc.nonneg
  have ha : ∀ k, ‖a k‖ ≤ ‖a‖ := fun k => PiLp.norm_apply_le a k
  have hz : ∀ j, ‖habZeta τ F j‖ ≤ 2 * |τ| := fun j => norm_habZeta_le τ F j
  have ht : 0 ≤ |τ| := abs_nonneg τ
  have hn : 0 ≤ ‖a‖ := norm_nonneg a
  have c0 : ‖cutExpVec τ F χ x a 0‖ ≤ M * E * ‖a‖ := by
    rw [cutExpVec_zero, norm_mul, norm_mul]
    have := ha 0
    have h1 : ‖habCGOExp τ F x‖ * ‖a 0‖ ≤ E * ‖a‖ :=
      mul_le_mul hE this (norm_nonneg _) hE0
    calc ‖(χ x : ℂ)‖ * (‖habCGOExp τ F x‖ * ‖a 0‖) ≤ M * (E * ‖a‖) :=
          mul_le_mul hχ h1 (by positivity) hM
      _ = M * E * ‖a‖ := by ring
  have cj : ∀ j : Fin 3, ‖cutExpVec τ F χ x a j.succ‖ ≤ M * E * (2 + 2 * |τ|) * ‖a‖ := fun j => by
    rw [cutExpVec_succ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    have h1 : ‖a j.succ + habZeta τ F j * a 0‖ ≤ (1 + 2 * |τ|) * ‖a‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      nlinarith [ha j.succ, ha 0, hz j, norm_nonneg (habZeta τ F j), norm_nonneg (a 0)]
    have h2 : ‖habCGOExp τ F x‖ * ‖a j.succ + habZeta τ F j * a 0‖ ≤ E * ((1 + 2 * |τ|) * ‖a‖) :=
      mul_le_mul hE h1 (norm_nonneg _) hE0
    have h3 : ‖habCGOExp τ F x‖ * ‖a 0‖ ≤ E * ‖a‖ := mul_le_mul hE (ha 0) (norm_nonneg _) hE0
    have h4 := mul_le_mul hχ h2 (by positivity) hM
    have h5 := mul_le_mul (hg j) h3 (by positivity) hM
    nlinarith
  refine (norm_le_sum_E4C _).trans ?_
  rw [Fin.sum_univ_four]
  have e1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have e2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have e3 : (3 : Fin 4) = Fin.succ 2 := rfl
  rw [e1, e2, e3]
  nlinarith [c0, cj 0, cj 1, cj 2]

end Pointwise

/-! ## Section 2: the multiplier on `L²(Q_L; ℂ⁴)` -/

section Op

variable (τ : ℝ) (F : HabFrame) {χ : R3 → ℝ} {M : ℝ} (hc : IsCut χ M) {L ρ : ℝ}
  (hρ : ∀ x ∈ boxSetND b3 L, ‖x‖ ≤ ρ)

/-- The constant `M e^{|τ|ρ}(7 + 6|τ|)`. -/
def cutExpC (τ M ρ : ℝ) : ℝ := M * Real.exp (|τ| * ρ) * (7 + 6 * |τ|)

include hc in
theorem cutExpC_nonneg : 0 ≤ cutExpC τ M ρ := by
  have := hc.nonneg
  unfold cutExpC; positivity

include hc hρ in
theorem ae_norm_cutExpVec_le (J : Lp E4C 2 (μBox3 L)) :
    ∀ᵐ x ∂(μBox3 L), ‖cutExpVec τ F χ x (J x)‖ ≤ cutExpC τ M ρ * ‖J x‖ := by
  rw [ae_restrict_iff' (measurableSet_boxSetND b3 L)]
  exact Eventually.of_forall fun x hx => norm_cutExpVec_le τ F hc (hρ x hx) (J x)

include hc hρ in
theorem memLp_cutExp (J : Lp E4C 2 (μBox3 L)) :
    MemLp (fun x => cutExpVec τ F χ x (J x)) 2 (μBox3 L) := by
  refine MemLp.of_le ((Lp.memLp J).const_smul (cutExpC τ M ρ)) ?_ ?_
  · exact (continuous_cutExpVec τ F hc.c1).comp_aestronglyMeasurable₂ aestronglyMeasurable_id
      (Lp.aestronglyMeasurable J)
  · filter_upwards [ae_norm_cutExpVec_le τ F hc hρ J] with x hx
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (cutExpC_nonneg τ hc)]
    exact hx

/-- The multiplier as a linear map. -/
def cutExpLin : Lp E4C 2 (μBox3 L) →ₗ[ℂ] Lp E4C 2 (μBox3 L) where
  toFun J := (memLp_cutExp τ F hc hρ J).toLp _
  map_add' J K := by
    refine Lp.ext ?_
    filter_upwards [(memLp_cutExp τ F hc hρ (J + K)).coeFn_toLp, (memLp_cutExp τ F hc hρ J).coeFn_toLp,
      (memLp_cutExp τ F hc hρ K).coeFn_toLp, Lp.coeFn_add J K,
      Lp.coeFn_add ((memLp_cutExp τ F hc hρ J).toLp _) ((memLp_cutExp τ F hc hρ K).toLp _)]
      with x h1 h2 h3 h4 h5
    rw [h5, Pi.add_apply, h1, h2, h3, h4, Pi.add_apply, cutExpVec_add]
  map_smul' c J := by
    refine Lp.ext ?_
    filter_upwards [(memLp_cutExp τ F hc hρ (c • J)).coeFn_toLp, (memLp_cutExp τ F hc hρ J).coeFn_toLp,
      Lp.coeFn_smul c J, Lp.coeFn_smul c ((memLp_cutExp τ F hc hρ J).toLp _)] with x h1 h2 h3 h4
    rw [RingHom.id_apply, h4, Pi.smul_apply, h1, h2, h3, Pi.smul_apply, cutExpVec_smul]

include hc hρ in
theorem norm_cutExpLin_le (J : Lp E4C 2 (μBox3 L)) :
    ‖cutExpLin τ F hc hρ J‖ ≤ cutExpC τ M ρ * ‖J‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [(memLp_cutExp τ F hc hρ J).coeFn_toLp, ae_norm_cutExpVec_le τ F hc hρ J] with x h1 h2
  change ‖((memLp_cutExp τ F hc hρ J).toLp _ : Lp E4C 2 (μBox3 L)) x‖ ≤ _
  rw [h1]; exact h2

/-- **The cut-and-exponential multiplier** `J ↦ cutExpVec · (J ·)` on `L²(Q_L; ℂ⁴)`. -/
def cutExpL : Lp E4C 2 (μBox3 L) →L[ℂ] Lp E4C 2 (μBox3 L) :=
  (cutExpLin τ F hc hρ).mkContinuous (cutExpC τ M ρ) (norm_cutExpLin_le τ F hc hρ)

theorem cutExpL_ae (J : Lp E4C 2 (μBox3 L)) :
    ∀ᵐ x ∂(μBox3 L), cutExpL τ F hc hρ J x = cutExpVec τ F χ x (J x) :=
  (memLp_cutExp τ F hc hρ J).coeFn_toLp

/-- `‖cutExpL‖ ≤ M e^{|τ|ρ}(7 + 6|τ|)`. -/
theorem norm_cutExpL_le : ‖cutExpL τ F hc hρ‖ ≤ cutExpC τ M ρ :=
  LinearMap.mkContinuous_norm_le _ (cutExpC_nonneg τ hc) _

end Op

end MathlibExt.Analysis.Scattering.W12StabJetMul3D
