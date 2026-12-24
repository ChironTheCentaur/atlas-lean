/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanBrownProduct3D
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Haberman `W^{1,3}` Calderón (AH93), Brown step P4: testing one solution with the other

Brown's identity (Haberman 2015 Lemma 7.1) tests the equation of one CGO solution `v₁` with the
other solution `v₂`, which is unbounded (`v₂ ∈ H¹_loc` only). The bounded weak tests of P3b
(`HabWeakSolR.apply_weak`) do not cover this, so the test is truncated: `S_k(t) = k arctan(t/k)`
is smooth, `|S_k t| ≤ |t|`, `|S_k t| ≤ kπ/2`, `0 < S_k' ≤ 1`, and `S_k → id`, `S_k' → 1`.

## Main results (0 hypotheses)

* `hasWeakGrad_smooth_mul`: `∇(χ f) = χ ∇f + f ∇χ` weakly for smooth `χ`.
* `hasWeakGrad_comp`: the weak chain rule `∇(S ∘ f) = S'(f) ∇f` for smooth `S` with `S, S'`
  bounded and `f, ∇f ∈ L²`.
* `HabWeakSolR.apply_unbounded`: the weak equation of `v` holds for the unbounded test `χ w`
  (`χ` smooth compactly supported, `w, ∇w ∈ L²_loc`), given `‖a‖² v w, ⟪∇v, a⟫ w ∈ L¹_loc`.
* `habBrownGap_eq_wronskian` (**Brown's identity, `ℝ³` form**): for a solution pair and
  compactly supported `a_i`, and any smooth compactly supported `χ` equal to `1` near
  `supp a₁ ∪ supp a₂`, `⟨q₁ - q₂, v₁v₂⟩ = -∫ (v₂ ⟪∇v₁, ∇χ⟫ - v₁ ⟪∇v₂, ∇χ⟫)`.
  The right side only sees the solutions on the collar where `∇χ ≠ 0`; it is where the
  Dirichlet-to-Neumann data enter.

## Interface (agreed with the CGO thread)

`HabBrownPairX` = `HabBrownPairL2` + the cross products `v₂ a₁, v₁ a₂ ∈ L²_loc` (these give the
local integrability of `‖a_i‖² v₁v₂`, `⟪∇v₁, a₁⟫ v₂`, `⟪∇v₂, a₂⟫ v₁`: `HabBrownPairX.locInt`);
`HabermanBrownIdentityX`, `HabermanCGOSolutionsX`, `habermanCGOModel_of_brownX`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D

open MeasureTheory Filter Topology Metric
open scoped ENNReal Convolution

open MathlibExt.Analysis.Scattering.HabermanTestDensity3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MathlibExt.Analysis.Scattering.HabermanBrownProduct3D
open MathlibExt.Analysis.Scattering.HabermanBrownCGO3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open Real

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: the Brown interface with cross products in `L²_loc` -/

section Interface

/-- `HabBrownPairL2` plus the cross products `v₂ a₁, v₁ a₂ ∈ L²_loc` (each solution times the
other potential's gradient field). These appear when one solution's equation is tested with
the other, or with `(g₁/g₂) v₂`; for Haberman's CGO solutions they follow from `v ∈ L⁶_loc`,
`a ∈ L³`. -/
def HabBrownPairX (a₁ a₂ : R3 → R3) (v₁ : R3 → ℝ) (dv₁ : R3 → R3) (v₂ : R3 → ℝ)
    (dv₂ : R3 → R3) : Prop :=
  HabBrownPairL2 a₁ a₂ v₁ dv₁ v₂ dv₂ ∧
    MemL2LocV (fun x => v₂ x • a₁ x) ∧ MemL2LocV (fun x => v₁ x • a₂ x)

/-- **Brown's identity on `HabBrownPairX` solution pairs.** -/
def HabermanBrownIdentityX (a₁ a₂ : R3 → R3) : Prop :=
  ∀ v₁ dv₁ v₂ dv₂, HabBrownPairX a₁ a₂ v₁ dv₁ v₂ dv₂ → habBrownGap a₁ a₂ v₁ dv₁ v₂ dv₂ = 0

/-- The `L²_loc` identity implies the `HabBrownPairX` one. -/
theorem habermanBrownIdentityX_of_L2 {a₁ a₂ : R3 → R3} (h : HabermanBrownIdentityL2 a₁ a₂) :
    HabermanBrownIdentityX a₁ a₂ := fun _ _ _ _ hp => h _ _ _ _ hp.1

/-- Complex form of the `HabBrownPairX` Brown identity. -/
theorem habBrownGapC_eq_zero_X {a₁ a₂ : R3 → R3} (hB : HabermanBrownIdentityX a₁ a₂)
    {v₁r v₁i v₂r v₂i : R3 → ℝ} {dv₁r dv₁i dv₂r dv₂i : R3 → R3}
    (h₁ : HabBrownPairX a₁ a₂ v₁r dv₁r v₂r dv₂r) (h₂ : HabBrownPairX a₁ a₂ v₁i dv₁i v₂i dv₂i)
    (h₃ : HabBrownPairX a₁ a₂ v₁r dv₁r v₂i dv₂i) (h₄ : HabBrownPairX a₁ a₂ v₁i dv₁i v₂r dv₂r) :
    habBrownGapC a₁ a₂ v₁r dv₁r v₁i dv₁i v₂r dv₂r v₂i dv₂i = 0 := by
  simp [habBrownGapC, hB _ _ _ _ h₁, hB _ _ _ _ h₂, hB _ _ _ _ h₃, hB _ _ _ _ h₄]

/-- **The CGO piece on `HabBrownPairX` solution pairs** (target of the CGO thread):
`HabermanCGOSolutionsL2` with every real solution pair in `HabBrownPairX`. -/
structure HabermanCGOSolutionsX (a₁ a₂ : R3 → R3) : Prop where
  sol : ∀ ρ : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ r ε : ℝ) (T : HabTriple) (hτ : 1 ≤ τ) (hr0 : 0 ≤ r)
    (hr : r ≤ τ), r ≤ ρ → 0 < ε →
    HabSmallAt τ (tildeFrame₁ T (by linarith) hr hr0) a₁ a₂ ε →
    HabSmallAt τ (tildeFrame₂ T (by linarith) hr hr0) a₁ a₂ ε →
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : CompleteSpace E)
      (T₁ T₂ : E →L[ℂ] E) (f₁ f₂ : E) (L₁ L₂ : E →L[ℂ] ℂ) (B : E →L[ℂ] E →L[ℂ] ℂ),
      ‖T₁‖ ≤ C * ε ∧ ‖T₂‖ ≤ C * ε ∧ ‖f₁‖ ≤ C * ε ∧ ‖f₂‖ ≤ C * ε ∧
      ‖L₁‖ ≤ C * ε ∧ ‖L₂‖ ≤ C * ε ∧ ‖B‖ ≤ C * ε ∧
      ∀ ψ₁ ψ₂ : E, ψ₁ = f₁ + T₁ ψ₁ → ψ₂ = f₂ + T₂ ψ₂ →
        ∃ (v₁r v₁i v₂r v₂i : R3 → ℝ) (dv₁r dv₁i dv₂r dv₂i : R3 → R3),
          HabBrownPairX a₁ a₂ v₁r dv₁r v₂r dv₂r ∧ HabBrownPairX a₁ a₂ v₁i dv₁i v₂i dv₂i ∧
          HabBrownPairX a₁ a₂ v₁r dv₁r v₂i dv₂i ∧ HabBrownPairX a₁ a₂ v₁i dv₁i v₂r dv₂r ∧
          habBrownGapC a₁ a₂ v₁r dv₁r v₁i dv₁i v₂r dv₂r v₂i dv₂i =
            habPotHat a₁ (-(r / π) • T.e3) - habPotHat a₂ (-(r / π) • T.e3) +
              L₁ ψ₁ + L₂ ψ₂ + B ψ₁ ψ₂

/-- The `HabBrownPairX` CGO piece gives the `L²_loc` one. -/
theorem habermanCGOSolutionsL2_of_X {a₁ a₂ : R3 → R3} (hS : HabermanCGOSolutionsX a₁ a₂) :
    HabermanCGOSolutionsL2 a₁ a₂ := by
  refine ⟨fun ρ => ?_⟩
  obtain ⟨C, hC, hsol⟩ := hS.sol ρ
  refine ⟨C, hC, fun τ r ε T hτ hr0 hr hrρ hε hs₁ hs₂ => ?_⟩
  obtain ⟨E, i1, i2, i3, T₁, T₂, f₁, f₂, L₁, L₂, B, h1, h2, h3, h4, h5, h6, h7, hid⟩ :=
    hsol τ r ε T hτ hr0 hr hrρ hε hs₁ hs₂
  refine ⟨E, i1, i2, i3, T₁, T₂, f₁, f₂, L₁, L₂, B, h1, h2, h3, h4, h5, h6, h7,
    fun ψ₁ ψ₂ hψ₁ hψ₂ => ?_⟩
  obtain ⟨v₁r, v₁i, v₂r, v₂i, dv₁r, dv₁i, dv₂r, dv₂i, p₁, p₂, p₃, p₄, hgap⟩ := hid ψ₁ ψ₂ hψ₁ hψ₂
  exact ⟨v₁r, v₁i, v₂r, v₂i, dv₁r, dv₁i, dv₂r, dv₂i, p₁.1, p₂.1, p₃.1, p₄.1, hgap⟩

/-- `HabermanCGOModel` from the `HabBrownPairX` Brown identity and CGO piece (proof as
`habermanCGOModel_of_brownL2`). -/
theorem habermanCGOModel_of_brownX {a₁ a₂ : R3 → R3} (hS : HabermanCGOSolutionsX a₁ a₂)
    (hB : HabermanBrownIdentityX a₁ a₂) : HabermanCGOModel a₁ a₂ := by
  refine ⟨fun ρ => ?_⟩
  obtain ⟨C, hC, hsol⟩ := hS.sol (π * ρ)
  refine ⟨C * (1 + 10 * (2 * (π * |ρ|))), by positivity,
    fun τ F k ε hε hk hτρ hk1 hk2 hsmall => ?_⟩
  have hρ0 : 0 ≤ ρ := (norm_nonneg k).trans hk
  have hτ1 : 1 ≤ τ := by linarith
  obtain ⟨T, hTF, hkT⟩ := exists_habTriple_of_perp F hk1 hk2
  subst hTF
  set r := π * ‖k‖ with hr_def
  have hr0 : 0 ≤ r := by positivity
  have hrρ : r ≤ π * ρ := by
    simp only [hr_def]; exact mul_le_mul_of_nonneg_left hk Real.pi_pos.le
  have hπ4 : π * ρ ≤ 4 * ρ := by nlinarith [Real.pi_le_four]
  have hrτ : r ≤ τ := by linarith
  obtain ⟨hs₁, hs₂⟩ := habSmallAt_tilde T hτ1 hrτ hr0 hsmall
  set ε' := ε * (1 + 10 * (2 * r))
  have hε' : 0 < ε' := by positivity
  obtain ⟨E, i1, i2, i3, T₁, T₂, f₁, f₂, L₁, L₂, B, h1, h2, h3, h4', h5, h6, h7, hid⟩ :=
    hsol τ r ε' T hτ1 hr0 hrτ hrρ hε' hs₁ hs₂
  have hCε : C * ε' ≤ C * (1 + 10 * (2 * (π * |ρ|))) * ε := by
    rw [abs_of_nonneg hρ0]
    have : ε' ≤ ε * (1 + 10 * (2 * (π * ρ))) := by
      simp only [ε']; nlinarith [hrρ, hε]
    nlinarith
  refine ⟨E, i1, i2, i3, T₁, T₂, f₁, f₂, L₁, L₂, B, h1.trans hCε, h2.trans hCε, h3.trans hCε,
    h4'.trans hCε, h5.trans hCε, h6.trans hCε, h7.trans hCε, fun ψ₁ ψ₂ hψ₁ hψ₂ => ?_⟩
  obtain ⟨v₁r, v₁i, v₂r, v₂i, dv₁r, dv₁i, dv₂r, dv₂i, p₁, p₂, p₃, p₄, hgap⟩ := hid ψ₁ ψ₂ hψ₁ hψ₂
  rw [habBrownGapC_eq_zero_X hB p₁ p₂ p₃ p₄, ← hkT] at hgap
  exact hgap.symm

end Interface

/-! ## Section 2: weak product with a smooth function, weak chain rule, truncations -/

section Chain

open ContinuousLinearMap

theorem inner_gradient_eq_fderiv (χ : R3 → ℝ) (x e : R3) :
    inner ℝ (gradient χ x) e = fderiv ℝ χ x e := InnerProductSpace.toDual_symm_apply

/-- **Weak product with a smooth function.** `∇(χ f) = χ ∇f + f ∇χ` weakly. -/
theorem hasWeakGrad_smooth_mul {χ f : R3 → ℝ} {df : R3 → R3}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hf : LocallyIntegrable f volume)
    (hdf : LocallyIntegrable df volume) (hfw : HasWeakGrad f df) :
    HasWeakGrad (fun x => χ x * f x) (fun x => χ x • df x + f x • gradient χ x) := by
  intro φ hφ hφc e
  have h := hfw (fun x => χ x * φ x) (hχ.mul hφ) hφc.mul_left e
  have hfd : ∀ x, fderiv ℝ (fun y => χ y * φ y) x e =
      χ x * fderiv ℝ φ x e + φ x * fderiv ℝ χ x e := by
    intro x
    rw [fderiv_fun_mul (hχ.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
  simp only [hfd] at h
  have hc1 := continuous_fderiv_apply hφ e
  have hc1c := hasCompactSupport_fderiv_apply hφc e
  have hc2 := continuous_fderiv_apply hχ e
  have hI1 : Integrable (fun x => (χ x * fderiv ℝ φ x e) • f x) volume :=
    hf.integrable_smul_left_of_hasCompactSupport (hχ.continuous.mul hc1) hc1c.mul_left
  have hI2 : Integrable (fun x => (φ x * fderiv ℝ χ x e) • f x) volume :=
    hf.integrable_smul_left_of_hasCompactSupport (hφ.continuous.mul hc2) hφc.mul_right
  have hsplit : ∫ x, f x * (χ x * fderiv ℝ φ x e + φ x * fderiv ℝ χ x e) =
      (∫ x, χ x * f x * fderiv ℝ φ x e) + ∫ x, f x * fderiv ℝ χ x e * φ x := by
    rw [← integral_add (hI1.congr (Eventually.of_forall fun x => by simp [smul_eq_mul]; ring))
      (hI2.congr (Eventually.of_forall fun x => by simp [smul_eq_mul]; ring))]
    congr 1; funext x; ring
  have hR : ∫ x, inner ℝ (χ x • df x + f x • gradient χ x) e * φ x =
      (∫ x, inner ℝ (df x) e * (χ x * φ x)) + ∫ x, f x * fderiv ℝ χ x e * φ x := by
    have hdfI : Integrable (fun x => inner ℝ ((χ x * φ x) • df x) e) volume :=
      (hdf.integrable_smul_left_of_hasCompactSupport
        (hχ.continuous.mul hφ.continuous) hφc.mul_left).inner_const e
    rw [← integral_add (hdfI.congr (Eventually.of_forall fun x => by
        simp [real_inner_smul_left]; ring))
      (hI2.congr (Eventually.of_forall fun x => by simp [smul_eq_mul]; ring))]
    congr 1; funext x
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_gradient_eq_fderiv]
    ring
  rw [hR]
  linarith

/-- **Weak chain rule.** For smooth `S` with `|S| ≤ M`, `|S'| ≤ 1`, and `f, ∇f ∈ L²`,
`∇(S ∘ f) = S'(f) ∇f` weakly. -/
theorem hasWeakGrad_comp {S : ℝ → ℝ} (hS : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S) {M : ℝ}
    (hSb : ∀ t, |S t| ≤ M) (hS' : ∀ t, |deriv S t| ≤ 1)
    {f : R3 → ℝ} {df : R3 → R3} (hf : MemLp f 2 volume) (hdf : MemLp df 2 volume)
    (hfw : HasWeakGrad f df) :
    HasWeakGrad (fun x => S (f x)) (fun x => deriv S (f x) • df x) := by
  intro φ hφ hφc e
  set m : ℕ → R3 → ℝ := fun n => molT (bumpSeq n) f with hm_def
  set G : ℕ → R3 → R3 := fun n => molG (bumpSeq n) df with hG_def
  have hfl : LocallyIntegrable f volume := hf.locallyIntegrable (by norm_num)
  have hdfl : LocallyIntegrable df volume := hdf.locallyIntegrable (by norm_num)
  have hmc : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (m n) := fun n => contDiff_molT _ hfl
  have hmd : ∀ n x, fderiv ℝ (m n) x e = inner ℝ (G n x) e := fun n x =>
    fderiv_molT_apply _ hfl hdfl hfw x e
  set h : ℕ → R3 → ℝ := fun n x => S (m n x) with hh_def
  have hhc : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (h n) := fun n => hS.comp (hmc n)
  have hhd : ∀ n x, fderiv ℝ (h n) x e = deriv S (m n x) * inner ℝ (G n x) e := by
    intro n x
    have h1 : HasFDerivAt (m n) (fderiv ℝ (m n) x) x :=
      ((hmc n).differentiable (by simp) x).hasFDerivAt
    have h2 : HasFDerivAt (h n) (deriv S (m n x) • fderiv ℝ (m n) x) x :=
      ((hS.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x h1
    rw [h2.fderiv, smul_apply, smul_eq_mul, hmd]
  have hφ1 := continuous_fderiv_apply hφ e
  have hφ1c := hasCompactSupport_fderiv_apply hφc e
  have hid : ∀ n, ∫ x, h n x * fderiv ℝ φ x e =
      -∫ x, inner ℝ (G n x) e * (deriv S (m n x) * φ x) := by
    intro n
    have hdc : Continuous fun x => fderiv ℝ (h n) x e := continuous_fderiv_apply (hhc n) e
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((hdc.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
      (((hhc n).continuous.mul hφ1).integrable_of_hasCompactSupport hφ1c.mul_left)
      (((hhc n).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
      (fun x _ => (hhc n).differentiable (by simp) x)
      (fun x _ => hφ.differentiable (by simp) x)]
    congr 2; funext x; rw [hhd]; ring
  have hae := ae_tendsto_molT hfl
  have hSc : Continuous S := hS.continuous
  have hS'c : Continuous (deriv S) := hS.continuous_deriv (by simp)
  have hL : Tendsto (fun n => ∫ x, h n x * fderiv ℝ φ x e) atTop
      (𝓝 (∫ x, S (f x) * fderiv ℝ φ x e)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => M * |fderiv ℝ φ x e|)
      (fun n => ((hhc n).continuous.mul hφ1).aestronglyMeasurable) ?_ (fun n => ?_) ?_
    · have hc1 : HasCompactSupport fun x => |fderiv ℝ φ x e| :=
        hφ1c.comp_left (g := fun t : ℝ => |t|) abs_zero
      exact (hφ1.abs.const_mul _).integrable_of_hasCompactSupport hc1.mul_left
    · refine Eventually.of_forall fun x => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hSb _) (abs_nonneg _)
    · filter_upwards [hae] with x hx
      exact ((hSc.tendsto _).comp hx).mul_const _
  have hφL : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hR := tendsto_integral_mul_of_L2
    (F := fun n x => inner ℝ (G n x) e) (f := fun x => inner ℝ (df x) e)
    (H := fun n x => deriv S (m n x) * φ x) (h := fun x => deriv S (f x) * φ x)
    (B := fun x => |φ x|)
    (fun n => ((continuous_molG hdfl n).inner continuous_const).aestronglyMeasurable)
    (memLp_inner_const hdf e) (tendsto_lintegral_inner_molG_sub hdf e)
    (fun n => ((hS'c.comp (hmc n).continuous).mul hφ.continuous).aestronglyMeasurable)
    hφL.abs
    (fun n => Eventually.of_forall fun x => by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hS' _))
    (by
      filter_upwards [hae] with x hx
      exact ((hS'c.tendsto _).comp hx).mul_const _)
  have hlim := tendsto_nhds_unique hL (hR.neg.congr fun n => (hid n).symm)
  rw [hlim]
  congr 2; funext x
  rw [real_inner_smul_left]; ring

/-- The truncations `S_k(t) = (k+1) arctan(t/(k+1))`. -/
def truncS (k : ℕ) (t : ℝ) : ℝ := ((k : ℝ) + 1) * arctan (t / ((k : ℝ) + 1))

theorem truncS_pos (k : ℕ) : (0 : ℝ) < (k : ℝ) + 1 := by positivity

theorem contDiff_truncS (k : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (truncS k) :=
  contDiff_const.mul (contDiff_arctan.comp (contDiff_id.div_const _))

theorem hasDerivAt_truncS (k : ℕ) (t : ℝ) :
    HasDerivAt (truncS k) (1 + (t / ((k : ℝ) + 1)) ^ 2)⁻¹ t := by
  have h1 : HasDerivAt (fun t : ℝ => t / ((k : ℝ) + 1)) (1 / ((k : ℝ) + 1)) t :=
    (hasDerivAt_id t).div_const _
  have h2 := ((hasDerivAt_arctan' (t / ((k : ℝ) + 1))).comp t h1).const_mul ((k : ℝ) + 1)
  exact h2.congr_deriv (by field_simp [(truncS_pos k).ne'])

theorem deriv_truncS (k : ℕ) (t : ℝ) :
    deriv (truncS k) t = (1 + (t / ((k : ℝ) + 1)) ^ 2)⁻¹ := (hasDerivAt_truncS k t).deriv

theorem abs_deriv_truncS_le (k : ℕ) (t : ℝ) : |deriv (truncS k) t| ≤ 1 := by
  rw [deriv_truncS, abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (t / ((k : ℝ) + 1))])

theorem abs_truncS_le (k : ℕ) (t : ℝ) : |truncS k t| ≤ |t| := by
  rw [truncS, abs_mul, abs_of_pos (truncS_pos k)]
  calc ((k : ℝ) + 1) * |arctan (t / ((k : ℝ) + 1))| ≤ ((k : ℝ) + 1) * |t / ((k : ℝ) + 1)| :=
        mul_le_mul_of_nonneg_left abs_arctan_le_abs (truncS_pos k).le
    _ = |t| := by rw [abs_div, abs_of_pos (truncS_pos k)]; field_simp

theorem abs_truncS_le_const (k : ℕ) (t : ℝ) : |truncS k t| ≤ ((k : ℝ) + 1) * (π / 2) := by
  rw [truncS, abs_mul, abs_of_pos (truncS_pos k)]
  refine mul_le_mul_of_nonneg_left ?_ (truncS_pos k).le
  rw [abs_le]
  exact ⟨(neg_pi_div_two_lt_arctan _).le, (arctan_lt_pi_div_two _).le⟩

theorem tendsto_deriv_truncS (t : ℝ) :
    Tendsto (fun k : ℕ => deriv (truncS k) t) atTop (𝓝 1) := by
  simp only [deriv_truncS]
  have h0 : Tendsto (fun k : ℕ => t / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using (tendsto_const_nhds (x := t)).div_atTop this
  have := ((h0.pow 2).const_add 1).inv₀ (by norm_num)
  simpa using this

theorem tendsto_truncS (t : ℝ) : Tendsto (fun k : ℕ => truncS k t) atTop (𝓝 t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [truncS]
  have h0 : Tendsto (fun k : ℕ => t / ((k : ℝ) + 1)) atTop (𝓝[≠] 0) := by
    have hk := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using (tendsto_const_nhds (x := t)).div_atTop hk,
      Eventually.of_forall fun k => ?_⟩
    exact div_ne_zero ht (truncS_pos k).ne'
  have hs := (hasDerivAt_arctan' (0 : ℝ)).tendsto_slope_zero
  have := (hs.comp h0).const_mul t
  simp only [zero_add, arctan_zero, sub_zero, smul_eq_mul, Function.comp_def] at this
  refine (this.congr fun k => ?_).trans (by simp)
  simp only [truncS]
  field_simp [(truncS_pos k).ne', ht]

end Chain

/-! ## Section 3: the weak equation tested with an unbounded function -/

section Unbounded

open ContinuousLinearMap

theorem continuous_gradient_of_contDiff {χ : R3 → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) : Continuous (gradient χ) :=
  (InnerProductSpace.toDual ℝ R3).symm.continuous.comp (hχ.continuous_fderiv (by simp))

theorem gradient_of_notMem_tsupport {χ : R3 → ℝ} {x : R3} (hx : x ∉ tsupport χ) :
    gradient χ x = 0 := by
  simp [gradient, fderiv_of_notMem_tsupport ℝ hx]

theorem hasCompactSupport_gradient {χ : R3 → ℝ} (hχc : HasCompactSupport χ) :
    HasCompactSupport (gradient χ) :=
  hχc.mono' fun x hx => by
    by_contra h; exact hx (gradient_of_notMem_tsupport h)

theorem gradient_eq_zero_of_eqOn_one {χ : R3 → ℝ} {U : Set R3} (hU : IsOpen U)
    (hχU : ∀ x ∈ U, χ x = 1) {x : R3} (hx : x ∈ U) : gradient χ x = 0 := by
  have h : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hχU y hy
  simp [gradient, h.fderiv_eq]

/-- `|⟪w, g⟫| ≤ ‖‖g‖ • w‖`, the bound that puts `⟪w, ∇χ⟫` in `L²` for `w ∈ L²_loc`. -/
theorem memLp_inner_gradient {w : R3 → R3} (hw : MemL2LocV w)
    (hwm : AEStronglyMeasurable w volume) {χ : R3 → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) :
    MemLp (fun x => inner ℝ (w x) (gradient χ x)) 2 volume := by
  have hg := continuous_gradient_of_contDiff hχ
  have hm := hw (fun x => ‖gradient χ x‖) hg.norm (hasCompactSupport_gradient hχc).norm
  refine hm.of_le (hwm.inner hg.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [norm_smul, norm_norm, Real.norm_eq_abs, mul_comm]
  exact abs_real_inner_le_norm _ _

/-- The pointwise algebra of the truncated test: the integrand of the weak equation with test
`χ s` and gradient `χ s' ∇W + s ∇χ` is `s' P + s Q`. -/
theorem brown_pointwise (dv dW g a : R3) (v χ s s' : ℝ) :
    inner ℝ dv (χ • (s' • dW) + s • g) +
      (‖a‖ ^ 2 * (v * (χ * s)) - inner ℝ ((χ * s) • dv + v • (χ • (s' • dW) + s • g)) a) =
    s' * (χ * (inner ℝ dv dW - inner ℝ (v • a) dW)) +
      s * (inner ℝ dv g + ‖a‖ ^ 2 * v * χ - χ * inner ℝ dv a - inner ℝ (v • a) g) := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm dW a, real_inner_comm g a]
  ring

theorem brown_pointwise_one (dv dW g a : R3) (v χ s : ℝ) :
    inner ℝ dv (χ • dW + s • g) +
      (‖a‖ ^ 2 * (v * (χ * s)) - inner ℝ ((χ * s) • dv + v • (χ • dW + s • g)) a) =
    (χ * (inner ℝ dv dW - inner ℝ (v • a) dW)) +
      s * (inner ℝ dv g + ‖a‖ ^ 2 * v * χ - χ * inner ℝ dv a - inner ℝ (v • a) g) := by
  simpa using brown_pointwise dv dW g a v χ s 1

/-- **The weak equation tested with `χ W`, `W, ∇W ∈ L²` (global form).** -/
theorem HabWeakSolR.apply_mul_global {a : R3 → R3} {v : R3 → ℝ} {dv : R3 → R3}
    (hs : HabWeakSolR a v dv) (hdv2 : MemL2LocV dv) (hva : MemL2LocV fun x => v x • a x)
    {χ : R3 → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    {W : R3 → ℝ} {dW : R3 → R3} (hW : MemLp W 2 volume) (hdW : MemLp dW 2 volume)
    (hWw : HasWeakGrad W dW)
    (hI1 : Integrable (fun x => W x * (‖a x‖ ^ 2 * v x * χ x)) volume)
    (hI2 : Integrable (fun x => W x * (χ x * inner ℝ (dv x) (a x))) volume) :
    Integrable (fun x => inner ℝ (dv x) (χ x • dW x + W x • gradient χ x) +
        (‖a x‖ ^ 2 * (v x * (χ x * W x)) -
          inner ℝ ((χ x * W x) • dv x + v x • (χ x • dW x + W x • gradient χ x)) (a x)))
      volume ∧
    ∫ x, (inner ℝ (dv x) (χ x • dW x + W x • gradient χ x) +
        (‖a x‖ ^ 2 * (v x * (χ x * W x)) -
          inner ℝ ((χ x * W x) • dv x + v x • (χ x • dW x + W x • gradient χ x)) (a x))) = 0 := by
  have hs' := hs
  obtain ⟨-, hdvl, -, -, haa, hdva, hval, -, -⟩ := hs'
  have hg := continuous_gradient_of_contDiff hχ
  have hgc := hasCompactSupport_gradient hχc
  obtain ⟨Mχ, hMχ⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  set P : R3 → ℝ := fun x => χ x * (inner ℝ (dv x) (dW x) - inner ℝ (v x • a x) (dW x))
  set Q : R3 → ℝ := fun x => inner ℝ (dv x) (gradient χ x) + ‖a x‖ ^ 2 * v x * χ x -
    χ x * inner ℝ (dv x) (a x) - inner ℝ (v x • a x) (gradient χ x)
  -- integrability of `P` and `W Q`
  have hA := hdv2 χ hχ.continuous hχc
  have hB := hva χ hχ.continuous hχc
  have hP : Integrable P volume := by
    refine ((integrable_inner_of_memLp hA hdW).sub (integrable_inner_of_memLp hB hdW)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [P, Pi.sub_apply, real_inner_smul_left]; ring
  have hQ1 := integrable_mul_of_memLp_two hW
    (memLp_inner_gradient hdv2 hdvl.aestronglyMeasurable hχ hχc)
  have hQ4 := integrable_mul_of_memLp_two hW
    (memLp_inner_gradient hva hval.aestronglyMeasurable hχ hχc)
  have hWQ : Integrable (fun x => W x * Q x) volume := by
    refine (((hQ1.add hI1).sub hI2).sub hQ4).congr (Eventually.of_forall fun x => ?_)
    simp only [Q, Pi.add_apply, Pi.sub_apply]; ring
  -- the truncated tests
  have hgL : MemLp (gradient χ) 2 volume := hg.memLp_of_hasCompactSupport hgc
  have hk : ∀ k : ℕ, ∫ x, (inner ℝ (dv x) (χ x • (deriv (truncS k) (W x) • dW x) +
        truncS k (W x) • gradient χ x) +
        (‖a x‖ ^ 2 * (v x * (χ x * truncS k (W x))) -
          inner ℝ ((χ x * truncS k (W x)) • dv x + v x • (χ x • (deriv (truncS k) (W x) • dW x) +
            truncS k (W x) • gradient χ x)) (a x))) = 0 := by
    intro k
    have hSm : AEStronglyMeasurable (fun x => truncS k (W x)) volume :=
      (contDiff_truncS k).continuous.comp_aestronglyMeasurable hW.aestronglyMeasurable
    have hSL : MemLp (fun x => truncS k (W x)) 2 volume :=
      hW.of_le hSm (Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs] using abs_truncS_le k (W x))
    have hdSm : AEStronglyMeasurable (fun x => deriv (truncS k) (W x) • dW x) volume :=
      (((contDiff_truncS k).continuous_deriv (by simp)).comp_aestronglyMeasurable
        hW.aestronglyMeasurable).smul hdW.aestronglyMeasurable
    have hdSL : MemLp (fun x => deriv (truncS k) (W x) • dW x) 2 volume :=
      hdW.of_le hdSm (Eventually.of_forall fun x => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_deriv_truncS_le k _))
    have hcw := hasWeakGrad_comp (contDiff_truncS k) (abs_truncS_le_const k)
      (abs_deriv_truncS_le k) hW hdW hWw
    have hpw := hasWeakGrad_smooth_mul hχ (hSL.locallyIntegrable (by norm_num))
      (hdSL.locallyIntegrable (by norm_num)) hcw
    have hφi : Integrable (fun x => χ x * truncS k (W x)) volume := by
      simpa [smul_eq_mul] using
        (hSL.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
          hχ.continuous hχc
    have hφb : ∀ x, |χ x * truncS k (W x)| ≤ Mχ * (((k : ℝ) + 1) * (π / 2)) := fun x => by
      rw [abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hMχ x) (abs_truncS_le_const k _)
        (abs_nonneg _) ((norm_nonneg _).trans (hMχ x))
    have hdφL : MemLp (fun x => χ x • (deriv (truncS k) (W x) • dW x) +
        truncS k (W x) • gradient χ x) 2 volume := by
      refine MemLp.add ?_ ?_
      · exact hdSL.of_le_mul (c := Mχ) (hχ.continuous.aestronglyMeasurable.smul hdSm)
          (Eventually.of_forall fun x => by
            rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hMχ x) (norm_nonneg _))
      · exact hgL.of_le_mul (c := ((k : ℝ) + 1) * (π / 2)) (hSm.smul hg.aestronglyMeasurable)
          (Eventually.of_forall fun x => by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (abs_truncS_le_const k _) (norm_nonneg _))
    have hdφc : HasCompactSupport (fun x => χ x • (deriv (truncS k) (W x) • dW x) +
        truncS k (W x) • gradient χ x) :=
      hχc.mono' fun x hx => by
        by_contra h
        apply hx
        simp [image_eq_zero_of_notMem_tsupport h, gradient_of_notMem_tsupport h]
    exact HabWeakSolR.apply_weak hs hdv2 hva hφi hφb hχc.mul_right hdφL hdφc hpw
  have hk' : ∀ k : ℕ, ∫ x, (deriv (truncS k) (W x) * P x + truncS k (W x) * Q x) = 0 :=
    fun k => by
      rw [← hk k]; congr 1; funext x; exact (brown_pointwise _ _ _ _ _ _ _ _).symm
  -- dominated convergence `k → ∞`
  have hQm : AEStronglyMeasurable Q volume :=
    (((hdvl.aestronglyMeasurable.inner hg.aestronglyMeasurable).add
      (haa.aestronglyMeasurable.mul hχ.continuous.aestronglyMeasurable)).sub
      (hχ.continuous.aestronglyMeasurable.mul hdva.aestronglyMeasurable)).sub
      (hval.aestronglyMeasurable.inner hg.aestronglyMeasurable)
  have hFm : ∀ k : ℕ, AEStronglyMeasurable
      (fun x => deriv (truncS k) (W x) * P x + truncS k (W x) * Q x) volume := fun k =>
    ((((contDiff_truncS k).continuous_deriv (by simp)).comp_aestronglyMeasurable
      hW.aestronglyMeasurable).mul hP.aestronglyMeasurable).add
      (((contDiff_truncS k).continuous.comp_aestronglyMeasurable hW.aestronglyMeasurable).mul hQm)
  have hbound : ∀ k : ℕ, ∀ᵐ x ∂volume,
      ‖deriv (truncS k) (W x) * P x + truncS k (W x) * Q x‖ ≤ |P x| + |W x * Q x| := fun k =>
    Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_deriv_truncS_le k _)
      · rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right (abs_truncS_le k _) (abs_nonneg _)
  have hlim : ∀ᵐ x ∂volume, Tendsto
      (fun k : ℕ => deriv (truncS k) (W x) * P x + truncS k (W x) * Q x) atTop
      (𝓝 (1 * P x + W x * Q x)) :=
    Eventually.of_forall fun x =>
      ((tendsto_deriv_truncS _).mul_const _).add ((tendsto_truncS _).mul_const _)
  have hT := tendsto_integral_of_dominated_convergence _ hFm (hP.abs.add hWQ.abs) hbound hlim
  have h0 : ∫ x, (P x + W x * Q x) = 0 := by
    have := tendsto_nhds_unique hT (tendsto_const_nhds.congr fun k => (hk' k).symm)
    simpa using this
  refine ⟨(hP.add hWQ).congr (Eventually.of_forall fun x =>
    (brown_pointwise_one _ _ _ _ _ _ _).symm), ?_⟩
  rw [← h0]; congr 1; funext x; exact brown_pointwise_one _ _ _ _ _ _ _

/-- A smooth compactly supported cutoff equal to `1` on an open neighbourhood of a compact set. -/
theorem exists_smooth_cutoff {K : Set R3} (hK : IsCompact K) :
    ∃ χ₀ : R3 → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₀ ∧ HasCompactSupport χ₀ ∧
      ∃ U : Set R3, IsOpen U ∧ K ⊆ U ∧ ∀ x ∈ U, χ₀ x = 1 := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : R3)
  let b : ContDiffBump (0 : R3) := ⟨max R 1 + 1, max R 1 + 2, by positivity, by linarith⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, ball 0 (max R 1 + 1), isOpen_ball, ?_,
    fun x hx => b.one_of_mem_closedBall (ball_subset_closedBall hx)⟩
  intro x hx
  have := hR hx
  rw [mem_closedBall] at this
  rw [mem_ball]
  linarith [le_max_left R 1]

/-- **The weak equation tested with the unbounded function `χ w`** (`χ` smooth compactly
supported; `w, ∇w ∈ L²_loc`; `‖a‖² v w, ⟪∇v, a⟫ w ∈ L¹_loc`). -/
theorem HabWeakSolR.apply_mul {a : R3 → R3} {v : R3 → ℝ} {dv : R3 → R3}
    (hs : HabWeakSolR a v dv) (hdv2 : MemL2LocV dv) (hva : MemL2LocV fun x => v x • a x)
    {χ : R3 → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    {w : R3 → ℝ} {dw : R3 → R3} (hwl : LocallyIntegrable w volume)
    (hdwl : LocallyIntegrable dw volume) (hw2 : MemL2Loc w) (hdw2 : MemL2LocV dw)
    (hww : HasWeakGrad w dw)
    (hI1 : LocallyIntegrable (fun x => ‖a x‖ ^ 2 * (v x * w x)) volume)
    (hI2 : LocallyIntegrable (fun x => inner ℝ (dv x) (a x) * w x) volume) :
    Integrable (fun x => inner ℝ (dv x) (χ x • dw x + w x • gradient χ x) +
        (‖a x‖ ^ 2 * (v x * (χ x * w x)) -
          inner ℝ ((χ x * w x) • dv x + v x • (χ x • dw x + w x • gradient χ x)) (a x)))
      volume ∧
    ∫ x, (inner ℝ (dv x) (χ x • dw x + w x • gradient χ x) +
        (‖a x‖ ^ 2 * (v x * (χ x * w x)) -
          inner ℝ ((χ x * w x) • dv x + v x • (χ x • dw x + w x • gradient χ x)) (a x))) = 0 := by
  obtain ⟨χ₀, hχ₀, hχ₀c, U, hU, hKU, hχ₀U⟩ := exists_smooth_cutoff hχc
  have hg₀ := continuous_gradient_of_contDiff hχ₀
  set W : R3 → ℝ := fun x => χ₀ x * w x with hW_def
  set dW : R3 → R3 := fun x => χ₀ x • dw x + w x • gradient χ₀ x with hdW_def
  have hWw : HasWeakGrad W dW := hasWeakGrad_smooth_mul hχ₀ hwl hdwl hww
  have hW : MemLp W 2 volume :=
    (hw2 χ₀ hχ₀.continuous hχ₀c).ae_eq (Eventually.of_forall fun x => mul_comm _ _)
  have hdW : MemLp dW 2 volume := by
    refine (hdw2 χ₀ hχ₀.continuous hχ₀c).add ?_
    have hm := hw2 (fun x => ‖gradient χ₀ x‖) hg₀.norm (hasCompactSupport_gradient hχ₀c).norm
    refine hm.of_le (hwl.aestronglyMeasurable.smul hg₀.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_smul, norm_mul, norm_norm]
  -- where `χ ≠ 0` or `∇χ ≠ 0`, `W = w` and `∇W = ∇w`
  have hcase : ∀ x, (W x = w x ∧ dW x = dw x) ∨ (χ x = 0 ∧ gradient χ x = 0) := by
    intro x
    by_cases hx : x ∈ tsupport χ
    · left
      have h1 := hχ₀U x (hKU hx)
      have h2 := gradient_eq_zero_of_eqOn_one hU hχ₀U (hKU hx)
      simp [W, dW, h1, h2]
    · exact Or.inr ⟨image_eq_zero_of_notMem_tsupport hx, gradient_of_notMem_tsupport hx⟩
  have hI1' : Integrable (fun x => W x * (‖a x‖ ^ 2 * v x * χ x)) volume := by
    refine (hI1.integrable_smul_left_of_hasCompactSupport hχ.continuous hχc).congr
      (Eventually.of_forall fun x => ?_)
    rcases hcase x with ⟨h1, -⟩ | ⟨h1, -⟩
    · simp only [smul_eq_mul, h1]; ring
    · simp [h1]
  have hI2' : Integrable (fun x => W x * (χ x * inner ℝ (dv x) (a x))) volume := by
    refine (hI2.integrable_smul_left_of_hasCompactSupport hχ.continuous hχc).congr
      (Eventually.of_forall fun x => ?_)
    rcases hcase x with ⟨h1, -⟩ | ⟨h1, -⟩
    · simp only [smul_eq_mul, h1]; ring
    · simp [h1]
  obtain ⟨hint, h0⟩ := HabWeakSolR.apply_mul_global hs hdv2 hva hχ hχc hW hdW hWw hI1' hI2'
  have hpt : ∀ x, inner ℝ (dv x) (χ x • dW x + W x • gradient χ x) +
        (‖a x‖ ^ 2 * (v x * (χ x * W x)) -
          inner ℝ ((χ x * W x) • dv x + v x • (χ x • dW x + W x • gradient χ x)) (a x)) =
      inner ℝ (dv x) (χ x • dw x + w x • gradient χ x) +
        (‖a x‖ ^ 2 * (v x * (χ x * w x)) -
          inner ℝ ((χ x * w x) • dv x + v x • (χ x • dw x + w x • gradient χ x)) (a x)) := by
    intro x
    rcases hcase x with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · simp [h1, h2]
  refine ⟨hint.congr (Eventually.of_forall hpt), ?_⟩
  rw [← h0]; congr 1; funext x; exact (hpt x).symm

end Unbounded

/-- Two `L²_loc` vector fields have a locally integrable inner product. -/
theorem locallyIntegrable_inner_of_memL2LocV {f g : R3 → R3} (hf : MemL2LocV f)
    (hg : MemL2LocV g) : LocallyIntegrable (fun x => inner ℝ (f x) (g x)) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨χ, hχ, hχc, hχK⟩ := exists_cutoff hK
  have h := (integrable_inner_of_memLp (hf χ hχ hχc) (hg χ hχ hχc)).integrableOn (s := K)
  refine h.congr_fun (fun x hx => ?_) hK.measurableSet
  simp only [hχK x hx, one_smul]

/-- The four local integrability facts used to test one solution with the other. -/
theorem HabBrownPairX.locInt {a₁ a₂ : R3 → R3} {v₁ v₂ : R3 → ℝ} {dv₁ dv₂ : R3 → R3}
    (hp : HabBrownPairX a₁ a₂ v₁ dv₁ v₂ dv₂) :
    LocallyIntegrable (fun x => ‖a₁ x‖ ^ 2 * (v₁ x * v₂ x)) volume ∧
    LocallyIntegrable (fun x => ‖a₂ x‖ ^ 2 * (v₁ x * v₂ x)) volume ∧
    LocallyIntegrable (fun x => inner ℝ (dv₁ x) (a₁ x) * v₂ x) volume ∧
    LocallyIntegrable (fun x => inner ℝ (dv₂ x) (a₂ x) * v₁ x) volume := by
  obtain ⟨⟨-, ⟨-, -, hdv₁2, hva₁⟩, ⟨-, -, hdv₂2, hva₂⟩⟩, hx₁, hx₂⟩ := hp
  refine ⟨(locallyIntegrable_inner_of_memL2LocV hva₁ hx₁).congr (Eventually.of_forall fun x => ?_),
    (locallyIntegrable_inner_of_memL2LocV hx₂ hva₂).congr (Eventually.of_forall fun x => ?_),
    (locallyIntegrable_inner_of_memL2LocV hdv₁2 hx₁).congr (Eventually.of_forall fun x => ?_),
    (locallyIntegrable_inner_of_memL2LocV hdv₂2 hx₂).congr (Eventually.of_forall fun x => ?_)⟩
  all_goals
    simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring

/-! ## Section 4: Brown's identity, `ℝ³` (Wronskian) form -/

section Wronskian

/-- The collar Wronskian `∫ (v₂ ⟪∇v₁, ∇χ⟫ - v₁ ⟪∇v₂, ∇χ⟫)`: it sees the solutions only where
`∇χ ≠ 0`. -/
def habWronskian (χ : R3 → ℝ) (v₁ : R3 → ℝ) (dv₁ : R3 → R3) (v₂ : R3 → ℝ) (dv₂ : R3 → R3) :
    ℝ :=
  ∫ x, (v₂ x * inner ℝ (dv₁ x) (gradient χ x) - v₁ x * inner ℝ (dv₂ x) (gradient χ x))

/-- Pointwise algebra: the difference of the two tested equations. -/
theorem brown_wronskian_pointwise (dv₁ dv₂ g a₁ a₂ : R3) (v₁ v₂ χ : ℝ) :
    (inner ℝ dv₁ (χ • dv₂ + v₂ • g) +
        (‖a₁‖ ^ 2 * (v₁ * (χ * v₂)) - inner ℝ ((χ * v₂) • dv₁ + v₁ • (χ • dv₂ + v₂ • g)) a₁)) -
      (inner ℝ dv₂ (χ • dv₁ + v₁ • g) +
        (‖a₂‖ ^ 2 * (v₂ * (χ * v₁)) - inner ℝ ((χ * v₁) • dv₂ + v₂ • (χ • dv₁ + v₁ • g)) a₂)) =
    v₂ * inner ℝ dv₁ g - v₁ * inner ℝ dv₂ g +
      ((‖a₁‖ ^ 2 - ‖a₂‖ ^ 2) * (χ * (v₁ * v₂)) -
        inner ℝ (χ • (v₁ • dv₂ + v₂ • dv₁) + (v₁ * v₂) • g) (a₁ - a₂)) := by
  simp only [inner_add_left, inner_add_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm dv₁ dv₂]
  ring

/-- **Brown's identity with a cutoff.** For a solution pair and any smooth compactly supported
`χ`, the tested equations of `v₁` (with `χ v₂`) and `v₂` (with `χ v₁`) subtract to
`Wronskian + ⟨q₁ - q₂, χ v₁ v₂⟩ = 0`. -/
theorem habBrown_cutoff_identity {a₁ a₂ : R3 → R3} {v₁ v₂ : R3 → ℝ} {dv₁ dv₂ : R3 → R3}
    (hp : HabBrownPairX a₁ a₂ v₁ dv₁ v₂ dv₂) {χ : R3 → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) :
    Integrable (fun x => v₂ x * inner ℝ (dv₁ x) (gradient χ x) -
        v₁ x * inner ℝ (dv₂ x) (gradient χ x) +
        ((‖a₁ x‖ ^ 2 - ‖a₂ x‖ ^ 2) * (χ x * (v₁ x * v₂ x)) -
          inner ℝ (χ x • (v₁ x • dv₂ x + v₂ x • dv₁ x) + (v₁ x * v₂ x) • gradient χ x)
            (a₁ x - a₂ x))) volume ∧
    ∫ x, (v₂ x * inner ℝ (dv₁ x) (gradient χ x) - v₁ x * inner ℝ (dv₂ x) (gradient χ x) +
        ((‖a₁ x‖ ^ 2 - ‖a₂ x‖ ^ 2) * (χ x * (v₁ x * v₂ x)) -
          inner ℝ (χ x • (v₁ x • dv₂ x + v₂ x • dv₁ x) + (v₁ x * v₂ x) • gradient χ x)
            (a₁ x - a₂ x))) = 0 := by
  obtain ⟨h1a, h2a, h1d, h2d⟩ := hp.locInt
  obtain ⟨⟨⟨hs₁, hs₂, -⟩, ⟨-, hv₁2, hdv₁2, hva₁⟩, ⟨-, hv₂2, hdv₂2, hva₂⟩⟩, -, -⟩ := hp
  have hw₁ : HasWeakGrad v₁ dv₁ := hs₁.2.2.2.2.2.2.2.1
  have hw₂ : HasWeakGrad v₂ dv₂ := hs₂.2.2.2.2.2.2.2.1
  obtain ⟨hJ1, hE1⟩ :=
    HabWeakSolR.apply_mul hs₁ hdv₁2 hva₁ hχ hχc hs₂.1 hs₂.2.1 hv₂2 hdv₂2 hw₂ h1a h1d
  obtain ⟨hJ2, hE2⟩ := HabWeakSolR.apply_mul hs₂ hdv₂2 hva₂ hχ hχc hs₁.1 hs₁.2.1 hv₁2 hdv₁2 hw₁
    (h2a.congr (Eventually.of_forall fun x => by ring)) h2d
  refine ⟨(hJ1.sub hJ2).congr (Eventually.of_forall fun x =>
    brown_wronskian_pointwise _ _ _ _ _ _ _ _), ?_⟩
  rw [← sub_zero (0 : ℝ)]
  nth_rewrite 1 [← hE1]
  rw [← hE2, ← integral_sub hJ1 hJ2]
  congr 1; funext x; exact (brown_wronskian_pointwise _ _ _ _ _ _ _ _).symm

/-- **Brown's identity, `ℝ³` form** (Haberman 2015 Lemma 7.1 without the data). If `χ = 1` on an
open set containing the supports of `a₁, a₂`, then `⟨q₁ - q₂, v₁v₂⟩` is minus the collar
Wronskian of `χ`. -/
theorem habBrownGap_eq_neg_wronskian {a₁ a₂ : R3 → R3} {v₁ v₂ : R3 → ℝ} {dv₁ dv₂ : R3 → R3}
    (hp : HabBrownPairX a₁ a₂ v₁ dv₁ v₂ dv₂) {χ : R3 → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) {U : Set R3}
    (hU : IsOpen U) (h₁ : tsupport a₁ ⊆ U) (h₂ : tsupport a₂ ⊆ U) (hχU : ∀ x ∈ U, χ x = 1) :
    habBrownGap a₁ a₂ v₁ dv₁ v₂ dv₂ = -habWronskian χ v₁ dv₁ v₂ dv₂ := by
  obtain ⟨hI, h0⟩ := habBrown_cutoff_identity hp hχ hχc
  have hA := hp.1.1.2.2 a₁ (Or.inl rfl)
  have hB := hp.1.1.2.2 a₂ (Or.inr rfl)
  have hK : ∀ x, (‖a₁ x‖ ^ 2 - ‖a₂ x‖ ^ 2) * (χ x * (v₁ x * v₂ x)) -
      inner ℝ (χ x • (v₁ x • dv₂ x + v₂ x • dv₁ x) + (v₁ x * v₂ x) • gradient χ x)
        (a₁ x - a₂ x) =
      (‖a₁ x‖ ^ 2 * (v₁ x * v₂ x) - inner ℝ (v₁ x • dv₂ x + v₂ x • dv₁ x) (a₁ x)) -
        (‖a₂ x‖ ^ 2 * (v₁ x * v₂ x) - inner ℝ (v₁ x • dv₂ x + v₂ x • dv₁ x) (a₂ x)) := by
    intro x
    by_cases hx : x ∈ U
    · rw [hχU x hx, gradient_eq_zero_of_eqOn_one hU hχU hx, inner_sub_right]
      simp only [one_smul, smul_zero, add_zero, one_mul]
      ring
    · have e1 : a₁ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (h₁ h)
      have e2 : a₂ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (h₂ h)
      simp [e1, e2]
  have hWr : Integrable (fun x => v₂ x * inner ℝ (dv₁ x) (gradient χ x) -
      v₁ x * inner ℝ (dv₂ x) (gradient χ x)) volume :=
    (hI.sub (hA.sub hB)).congr (Eventually.of_forall fun x => by
      simp only [Pi.sub_apply, hK x]; ring)
  have hAB : Integrable (fun x =>
      (‖a₁ x‖ ^ 2 * (v₁ x * v₂ x) - inner ℝ (v₁ x • dv₂ x + v₂ x • dv₁ x) (a₁ x)) -
        (‖a₂ x‖ ^ 2 * (v₁ x * v₂ x) - inner ℝ (v₁ x • dv₂ x + v₂ x • dv₁ x) (a₂ x))) volume :=
    hA.sub hB
  have hsplit := integral_add hWr hAB
  have hcongr : (∫ x, (v₂ x * inner ℝ (dv₁ x) (gradient χ x) -
      v₁ x * inner ℝ (dv₂ x) (gradient χ x) +
        ((‖a₁ x‖ ^ 2 - ‖a₂ x‖ ^ 2) * (χ x * (v₁ x * v₂ x)) -
          inner ℝ (χ x • (v₁ x • dv₂ x + v₂ x • dv₁ x) + (v₁ x * v₂ x) • gradient χ x)
            (a₁ x - a₂ x)))) =
      ∫ x, ((v₂ x * inner ℝ (dv₁ x) (gradient χ x) - v₁ x * inner ℝ (dv₂ x) (gradient χ x)) +
        ((‖a₁ x‖ ^ 2 * (v₁ x * v₂ x) - inner ℝ (v₁ x • dv₂ x + v₂ x • dv₁ x) (a₁ x)) -
          (‖a₂ x‖ ^ 2 * (v₁ x * v₂ x) - inner ℝ (v₁ x • dv₂ x + v₂ x • dv₁ x) (a₂ x)))) := by
    congr 1; funext x; rw [hK x]
  rw [hcongr, hsplit, integral_sub hA hB] at h0
  unfold habBrownGap habPotFormR habWronskian
  linarith

/-- Two different cutoffs give the same collar Wronskian. -/
theorem habWronskian_indep {a₁ a₂ : R3 → R3} {v₁ v₂ : R3 → ℝ} {dv₁ dv₂ : R3 → R3}
    (hp : HabBrownPairX a₁ a₂ v₁ dv₁ v₂ dv₂) {χ χ' : R3 → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχ' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ') (hχ'c : HasCompactSupport χ') {U U' : Set R3}
    (hU : IsOpen U) (h₁ : tsupport a₁ ⊆ U) (h₂ : tsupport a₂ ⊆ U) (hχU : ∀ x ∈ U, χ x = 1)
    (hU' : IsOpen U') (h₁' : tsupport a₁ ⊆ U') (h₂' : tsupport a₂ ⊆ U')
    (hχU' : ∀ x ∈ U', χ' x = 1) :
    habWronskian χ v₁ dv₁ v₂ dv₂ = habWronskian χ' v₁ dv₁ v₂ dv₂ := by
  have e1 := habBrownGap_eq_neg_wronskian hp hχ hχc hU h₁ h₂ hχU
  have e2 := habBrownGap_eq_neg_wronskian hp hχ' hχ'c hU' h₁' h₂' hχU'
  linarith

/-- **The data-side interface.** Some cutoff `χ`, equal to `1` near the supports of `a₁, a₂`, has
a vanishing collar Wronskian on every solution pair. This is what equal boundary data must give
(Brown's argument: replace `v₂` on the collar by the solution of the `a₁` problem with the same
data). -/
def HabermanCollarWronskianZero (a₁ a₂ : R3 → R3) : Prop :=
  ∃ χ : R3 → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ HasCompactSupport χ ∧
    ∃ U : Set R3, IsOpen U ∧ tsupport a₁ ⊆ U ∧ tsupport a₂ ⊆ U ∧ (∀ x ∈ U, χ x = 1) ∧
      ∀ v₁ dv₁ v₂ dv₂, HabBrownPairX a₁ a₂ v₁ dv₁ v₂ dv₂ → habWronskian χ v₁ dv₁ v₂ dv₂ = 0

/-- **P4 (data-free half): Brown's identity from the collar Wronskian.** -/
theorem habermanBrownIdentityX_of_wronskian {a₁ a₂ : R3 → R3}
    (h : HabermanCollarWronskianZero a₁ a₂) : HabermanBrownIdentityX a₁ a₂ := by
  obtain ⟨χ, hχ, hχc, U, hU, h₁, h₂, hχU, hW⟩ := h
  intro v₁ dv₁ v₂ dv₂ hp
  rw [habBrownGap_eq_neg_wronskian hp hχ hχc hU h₁ h₂ hχU, hW _ _ _ _ hp, neg_zero]

/-- Conversely, Brown's identity forces every admissible collar Wronskian to vanish, so
`HabermanCollarWronskianZero` is not stronger than what it is used for. -/
theorem habWronskian_eq_zero_of_brown {a₁ a₂ : R3 → R3} (hB : HabermanBrownIdentityX a₁ a₂)
    {v₁ v₂ : R3 → ℝ} {dv₁ dv₂ : R3 → R3} (hp : HabBrownPairX a₁ a₂ v₁ dv₁ v₂ dv₂)
    {χ : R3 → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    {U : Set R3} (hU : IsOpen U) (h₁ : tsupport a₁ ⊆ U) (h₂ : tsupport a₂ ⊆ U)
    (hχU : ∀ x ∈ U, χ x = 1) : habWronskian χ v₁ dv₁ v₂ dv₂ = 0 := by
  have := habBrownGap_eq_neg_wronskian hp hχ hχc hU h₁ h₂ hχU
  rw [hB _ _ _ _ hp] at this
  linarith

/-- `HabermanCGOModel` from the collar Wronskian and the `HabBrownPairX` CGO piece. -/
theorem habermanCGOModel_of_wronskian {a₁ a₂ : R3 → R3} (hS : HabermanCGOSolutionsX a₁ a₂)
    (hW : HabermanCollarWronskianZero a₁ a₂) : HabermanCGOModel a₁ a₂ :=
  habermanCGOModel_of_brownX hS (habermanBrownIdentityX_of_wronskian hW)

end Wronskian


end MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D
