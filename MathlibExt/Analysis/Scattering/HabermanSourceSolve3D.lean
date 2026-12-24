/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
public import MathlibExt.Analysis.Scattering.HabermanLocalSource3D

/-!
# An adjoint solution with a source and exponential decay (`a ∈ L³`)

For compactly supported `a ∈ L³`, a continuous compactly supported source `g`, and every pair
`(τ, F)` at which Haberman's multiplier bound is small, there is a solution of
`-Δw + q_a w = g` on `ℝ³` of the form `w = Re (e^{x·ζ} Ψ)`, `ζ = τ(e₁ - i e₂)`, with
`Ψ, ∇Ψ` bounded in `L²_loc` by `C τ` times the size of `e^{-x·ζ} g`, `C` independent of `(τ, F)`.
So if `⟪e₁, x⟫ ≥ m` on `supp g`, then `w` is at most `C τ e^{τ(⟪e₁, x⟫ - m)}` in `L²_loc`: it is
exponentially small below the level `m`. This is the dual form of the Carleman estimate used for
unique continuation; it only uses the contraction already built for the CGO solutions.

## Main results (0 hypotheses)

* `eLpNorm_realise_le`, `eLpNorm_realiseGrad_le`: `L²_loc` bounds uniform in `(τ, F)` for any
  realisation `HabRealise6`.
* `exists_habSource_solution`: the solution, as a `HabLocSol`, with its weighted bound.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanSourceSolve3D

open MeasureTheory Real Set Metric SchwartzMap FourierTransform Filter Topology LineDeriv
open scoped ENNReal NNReal SchwartzMap InnerProductSpace ComplexConjugate

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D
open MathlibExt.Analysis.Scattering.HabermanCGORealise3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.HabermanLocalSource3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: the function `e^{x·ζ} f` and its weak equation -/

section Src

variable {τ : ℝ} {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}

/-- `e^{x·ζ} f`. -/
def srcV (τ : ℝ) (F : HabFrame) (f : R3 → ℂ) (x : R3) : ℂ := habCGOExp τ F x * f x

/-- The coordinates of `∇(e^{x·ζ} f) = e^{x·ζ}(∇f + ζ f)`. -/
def srcDV (τ : ℝ) (F : HabFrame) (f : R3 → ℂ) (df : R3 → R3 → ℂ) (x : R3) (m : Fin 3) : ℂ :=
  habCGOExp τ F x * (df (unitE m) x + habZeta τ F m * f x)

/-- The conjugated source `e^{-x·ζ} g`. -/
def srcK (τ : ℝ) (F : HabFrame) (g : R3 → ℝ) (x : R3) : ℂ := (g x : ℂ) * (habCGOExp τ F x)⁻¹

/-- The weak gradient of `e^{x·ζ} Φψ`. -/
theorem srcV_weakGrad (hR : HabRealise6 τ F Φ DΦ) (ψ : HabXDotSp τ F) {φ : R3 → ℂ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) (m : Fin 3) :
    ∫ x, srcV τ F (Φ ψ) x * fderiv ℝ φ x (unitE m) =
      -∫ x, srcDV τ F (Φ ψ) (fun n => DΦ n ψ) x m * φ x := by
  set E := habCGOExp τ F
  set ζ := habZeta τ F m
  set χ : R3 → ℂ := fun y => E y * φ y with hχdef
  have hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ := contDiff_exp_mul hφ
  have hχc : HasCompactSupport χ := hφc.mul_left
  have hd : ∀ x, fderiv ℝ χ x (unitE m) = E x * (ζ * φ x + fderiv ℝ φ x (unitE m)) :=
    fun x => fderiv_exp_mul τ F (hφ.differentiable (by simp)) x m
  have hdc := continuous_fderiv_apply hχ (unitE m)
  have hdcs := hasCompactSupport_fderiv_apply hχc (unitE m)
  have hw := hR.2.2.2.2.1 ψ (unitE m) χ hχ hχc
  have i2 : Integrable fun x => fderiv ℝ χ x (unitE m) * Φ ψ x := intF hR ψ hdc hdcs
  have i4 : Integrable fun x => χ x * Φ ψ x := intF hR ψ hχ.continuous hχc
  have i5 : Integrable fun x => χ x * DΦ (unitE m) ψ x := intD hR ψ (unitE m) hχ.continuous hχc
  have eL : ∀ x, srcV τ F (Φ ψ) x * fderiv ℝ φ x (unitE m) =
      fderiv ℝ χ x (unitE m) * Φ ψ x - ζ * (χ x * Φ ψ x) := by
    intro x; rw [hd, srcV]; simp only [hχdef]; ring
  have eR : ∀ x, srcDV τ F (Φ ψ) (fun n => DΦ n ψ) x m * φ x =
      χ x * DΦ (unitE m) ψ x + ζ * (χ x * Φ ψ x) := by
    intro x; rw [srcDV]; simp only [hχdef]; ring
  rw [integral_congr_ae (Eventually.of_forall eL), integral_congr_ae (Eventually.of_forall eR),
    integral_sub i2 (i4.const_mul ζ), integral_add i5 (i4.const_mul ζ), integral_const_mul]
  have hw' : ∫ x, fderiv ℝ χ x (unitE m) * Φ ψ x = -∫ x, χ x * DΦ (unitE m) ψ x := by
    rw [integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _), hw,
      integral_congr_ae (Eventually.of_forall fun x => mul_comm (DΦ (unitE m) ψ x) (χ x))]
  rw [hw']
  ring

/-- The integrand of the weak form of `-ΔV + q_a V` for `V = e^{x·ζ} f`. -/
def srcIntegrand (τ : ℝ) (F : HabFrame) (a : R3 → R3) (f : R3 → ℂ) (df : R3 → R3 → ℂ)
    (φ : R3 → ℂ) (x : R3) : ℂ :=
  ∑ m, srcDV τ F f df x m * fderiv ℝ φ x (unitE m) +
    (((‖a x‖ ^ 2 : ℝ) : ℂ) * (srcV τ F f x * φ x) -
      ∑ m, (φ x * srcDV τ F f df x m + srcV τ F f x * fderiv ℝ φ x (unitE m)) *
        ((a x m : ℝ) : ℂ))

/-- **The complex weak equation with a source.** -/
theorem srcV_weakEq (hR : HabRealise6 τ F Φ DΦ) {a : R3 → R3} (ha : Integrable a)
    (ha2' : Integrable fun x => ‖a x‖ ^ 2) (ha3 : MemLp a 3 volume)
    {B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) = habPotForm a (fun x => u x * v x))
    (ψ : HabXDotSp τ F)
    {k : R3 → ℂ}
    (hψ : ∀ θ : 𝓢(R3, ℂ), ⟪habPhaseDot τ F ψ, habEmbedDot τ F θ⟫_ℂ =
      -(∫ x, conj (k x) * θ x) + B (habEmbedDot τ F θ) (habConjDot τ F ψ))
    {φ : R3 → ℂ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) :
    Integrable (srcIntegrand τ F a (Φ ψ) (fun n => DΦ n ψ) φ) ∧
      ∫ x, srcIntegrand τ F a (Φ ψ) (fun n => DΦ n ψ) φ x =
        ∫ x, k x * (habCGOExp τ F x * φ x) := by
  have ham : AEStronglyMeasurable a volume := ha.aestronglyMeasurable
  have ha2 : MemLp a 2 volume := (memLp_two_iff_integrable_sq_norm ham).mpr ha2'
  set E := habCGOExp τ F
  set χ : R3 → ℂ := fun y => E y * φ y with hχdef
  have hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ := contDiff_exp_mul hφ
  have hχc : HasCompactSupport χ := hφc.mul_left
  have hd : ∀ x m, fderiv ℝ χ x (unitE m) = E x * (habZeta τ F m * φ x + fderiv ℝ φ x (unitE m)) :=
    fun x m => fderiv_exp_mul τ F (hφ.differentiable (by simp)) x m
  have hdc := fun m => continuous_fderiv_apply hχ (unitE m)
  have hdcs := fun m => hasCompactSupport_fderiv_apply hχc (unitE m)
  -- the three identities and the fixed-point identity
  have hS := habS_identity hR hχ hχc ψ
  have hP := habP_identity hR ham ha2 ha3 hB hχ hχc ψ
  have hQ : conj (-(∫ x, conj (k x) * conjTest hχ hχc x)) = -∫ x, k x * χ x := by
    rw [map_neg, ← integral_conj]
    congr 2; funext x
    rw [conjTest_apply, map_mul, Complex.conj_conj, Complex.conj_conj]
  have hfix := congrArg conj (hψ (conjTest hχ hχc))
  rw [map_add, hS, hQ, hP] at hfix
  -- integrability of the pieces
  have iS : ∀ m, Integrable fun x =>
      (2 * habZeta τ F m * χ x - fderiv ℝ χ x (unitE m)) * DΦ (unitE m) ψ x :=
    fun m => intD hR ψ (unitE m) ((continuous_const.mul hχ.continuous).sub (hdc m))
      (hχc.mul_left.sub (hdcs m))
  have iW : ∀ m, Integrable fun x => habZeta τ F m *
      (fderiv ℝ χ x (unitE m) * Φ ψ x + χ x * DΦ (unitE m) ψ x) :=
    fun m => ((intF hR ψ (hdc m) (hdcs m)).add (intD hR ψ (unitE m) hχ.continuous hχc)).const_mul _
  have iP1 := (pair_L6 hR ham ha2 ha3 hχ.continuous hχc).2 ψ
  have iP2 : ∀ m, Integrable fun x => ((a x m : ℝ) : ℂ) * fderiv ℝ χ x (unitE m) * Φ ψ x :=
    fun m => (pair_coord hR ham ha2 (hdc m) (hdcs m) m).1.2 ψ
  have iP3 : ∀ m, Integrable fun x => ((a x m : ℝ) : ℂ) * χ x * DΦ (unitE m) ψ x :=
    fun m => ((pair_coord hR ham ha2 hχ.continuous hχc m).2 (unitE m)).2 ψ
  have iSs : Integrable fun x => ∑ m,
      (2 * habZeta τ F m * χ x - fderiv ℝ χ x (unitE m)) * DΦ (unitE m) ψ x :=
    integrable_finsetSum _ fun m _ => iS m
  have iWs : Integrable fun x => ∑ m, habZeta τ F m *
      (fderiv ℝ χ x (unitE m) * Φ ψ x + χ x * DΦ (unitE m) ψ x) :=
    integrable_finsetSum _ fun m _ => iW m
  have iP2s : Integrable fun x => ∑ m, ((a x m : ℝ) : ℂ) * fderiv ℝ χ x (unitE m) * Φ ψ x :=
    integrable_finsetSum _ fun m _ => iP2 m
  have iP3s : Integrable fun x => ∑ m, ((a x m : ℝ) : ℂ) * χ x * DΦ (unitE m) ψ x :=
    integrable_finsetSum _ fun m _ => iP3 m
  have iP : Integrable fun x => ((‖a x‖ ^ 2 : ℝ) : ℂ) * (χ x * Φ ψ x) -
      ∑ m, ((a x m : ℝ) : ℂ) * fderiv ℝ χ x (unitE m) * Φ ψ x -
      ∑ m, ((a x m : ℝ) : ℂ) * χ x * DΦ (unitE m) ψ x := (iP1.sub iP2s).sub iP3s
  -- the pointwise decomposition
  have hζ := sum_habZeta_sq τ F
  have hdec : ∀ x, srcIntegrand τ F a (Φ ψ) (fun n => DΦ n ψ) φ x =
      -(∑ m, (2 * habZeta τ F m * χ x - fderiv ℝ χ x (unitE m)) * DΦ (unitE m) ψ x) +
      ∑ m, habZeta τ F m * (fderiv ℝ χ x (unitE m) * Φ ψ x + χ x * DΦ (unitE m) ψ x) +
      (((‖a x‖ ^ 2 : ℝ) : ℂ) * (χ x * Φ ψ x) -
        ∑ m, ((a x m : ℝ) : ℂ) * fderiv ℝ χ x (unitE m) * Φ ψ x -
        ∑ m, ((a x m : ℝ) : ℂ) * χ x * DΦ (unitE m) ψ x) := by
    intro x
    have hχx : χ x = E x * φ x := rfl
    simp only [srcIntegrand, srcDV, srcV, hd, Fin.sum_univ_three] at hζ ⊢
    rw [hχx]
    linear_combination (-(E x * Φ ψ x * φ x)) * hζ
  have hint : Integrable (srcIntegrand τ F a (Φ ψ) (fun n => DΦ n ψ) φ) :=
    ((iSs.neg.add iWs).add iP).congr (Eventually.of_forall fun x => (hdec x).symm)
  refine ⟨hint, ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hdec)]
  have iSn : Integrable fun x => -(∑ m,
      (2 * habZeta τ F m * χ x - fderiv ℝ χ x (unitE m)) * DΦ (unitE m) ψ x) := iSs.neg
  have e1 := integral_add (iSn.add iWs) iP
  have e2 := integral_add iSn iWs
  have e5 := integral_sub (iP1.sub iP2s) iP3s
  have e6 := integral_sub iP1 iP2s
  simp only [Pi.add_apply, Pi.sub_apply] at e1 e2 e5 e6
  rw [e1, e2, e5, e6,
    integral_neg, integral_finsetSum _ fun m _ => iS m,
    integral_finsetSum _ fun m _ => iW m, integral_finsetSum _ fun m _ => iP2 m,
    integral_finsetSum _ fun m _ => iP3 m]
  have hw : ∀ m, ∫ x, habZeta τ F m *
      (fderiv ℝ χ x (unitE m) * Φ ψ x + χ x * DΦ (unitE m) ψ x) = 0 := fun m => by
    rw [integral_const_mul, integral_add (intF hR ψ (hdc m) (hdcs m))
      (intD hR ψ (unitE m) hχ.continuous hχc)]
    have h := hR.2.2.2.2.1 ψ (unitE m) χ hχ hχc
    rw [integral_congr_ae (Eventually.of_forall fun x => mul_comm (fderiv ℝ χ x (unitE m)) _), h,
      integral_congr_ae (Eventually.of_forall fun x => mul_comm (χ x) (DΦ (unitE m) ψ x))]
    ring
  simp only [hw, Finset.sum_const_zero, add_zero]
  rw [hfix]
  ring

variable (ℓ : ℂ →L[ℝ] ℝ)

/-- `ℓ v` for a real-linear `ℓ : ℂ → ℝ`. -/
def sPartV (τ : ℝ) (F : HabFrame) (f : R3 → ℂ) (x : R3) : ℝ := ℓ (srcV τ F f x)

/-- `ℓ ∇v`. -/
def sPartDV (τ : ℝ) (F : HabFrame) (f : R3 → ℂ) (df : R3 → R3 → ℂ) (x : R3) : R3 :=
  WithLp.toLp 2 fun m => ℓ (srcDV τ F f df x m)

theorem partDV_apply (f : R3 → ℂ) (df : R3 → R3 → ℂ) (x : R3) (m : Fin 3) :
    sPartDV ℓ τ F f df x m = ℓ (srcDV τ F f df x m) := rfl

/-- `χ v ∈ Lᵖ` (`p = 2` or `6`) for the complex `v = e^{x·ζ}(1+Φψ)` and complex compact cut-off. -/
theorem memLp_cut_srcV (hR : HabRealise6 τ F Φ DΦ) (ψ : HabXDotSp τ F) {c : R3 → ℂ}
    (hc : Continuous c) (hcs : HasCompactSupport c) :
    MemLp (fun x => c x * srcV τ F (Φ ψ) x) 2 volume ∧
      MemLp (fun x => c x * srcV τ F (Φ ψ) x) 6 volume := by
  have hcE : Continuous fun x => c x * habCGOExp τ F x := hc.mul (contDiff_habCGOExp τ F).continuous
  have hcEs : HasCompactSupport fun x => c x * habCGOExp τ F x := hcs.mul_right
  obtain ⟨L, hL⟩ := hR.2.2.1 _ hcE hcEs
  have h2 : MemLp (fun x => c x * habCGOExp τ F x * Φ ψ x) 2 volume :=
    (Lp.memLp (L ψ)).ae_eq (hL ψ)
  have h6 := hR.2.2.2.2.2 ψ _ hcE hcEs
  have e : (fun x => c x * srcV τ F (Φ ψ) x) =
      fun x => c x * habCGOExp τ F x * Φ ψ x := by
    funext x; rw [srcV]; ring
  rw [e]
  exact ⟨h2, h6⟩

/-- `χ ∂ₘ v ∈ L²`. -/
theorem memLp_cut_srcDV (hR : HabRealise6 τ F Φ DΦ) (ψ : HabXDotSp τ F) {c : R3 → ℂ}
    (hc : Continuous c) (hcs : HasCompactSupport c) (m : Fin 3) :
    MemLp (fun x => c x * srcDV τ F (Φ ψ) (fun n => DΦ n ψ) x m) 2 volume := by
  have hcE : Continuous fun x => c x * habCGOExp τ F x := hc.mul (contDiff_habCGOExp τ F).continuous
  have hcEs : HasCompactSupport fun x => c x * habCGOExp τ F x := hcs.mul_right
  obtain ⟨L, hL⟩ := hR.2.2.2.1 (unitE m) _ hcE hcEs
  have h2 : MemLp (fun x => c x * habCGOExp τ F x * DΦ (unitE m) ψ x) 2 volume :=
    (Lp.memLp (L ψ)).ae_eq (hL ψ)
  have hV := (memLp_cut_srcV hR ψ hc hcs).1
  have e : (fun x => c x * srcDV τ F (Φ ψ) (fun n => DΦ n ψ) x m) =
      fun x => c x * habCGOExp τ F x * DΦ (unitE m) ψ x +
        habZeta τ F m • (c x * srcV τ F (Φ ψ) x) := by
    funext x; rw [srcDV, srcV, smul_eq_mul]; ring
  rw [e]
  exact h2.add (hV.const_smul (habZeta τ F m))

/-- **`L²_loc` and `L⁶_loc` facts for `ℓ v`, `ℓ ∇v`** (real compact cut-offs, in the shapes of
`MemL2Loc` and `MemL2LocV`). -/
theorem sPart_memLp (hR : HabRealise6 τ F Φ DΦ) (ψ : HabXDotSp τ F) {χ : R3 → ℝ}
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) :
    MemLp (fun x => sPartV ℓ τ F (Φ ψ) x * χ x) 2 volume ∧
    MemLp (fun x => sPartV ℓ τ F (Φ ψ) x * χ x) 6 volume ∧
    MemLp (fun x => χ x • sPartDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ) x) 2 volume := by
  obtain ⟨h2, h6⟩ := memLp_cut_srcV hR ψ (Complex.continuous_ofReal.comp hχ)
    (hχc.comp_left Complex.ofReal_zero)
  have e : (fun x => sPartV ℓ τ F (Φ ψ) x * χ x) =
      fun x => ℓ (((χ x : ℝ) : ℂ) * srcV τ F (Φ ψ) x) := by
    funext x; rw [part_real_mul, sPartV, mul_comm]
  refine ⟨e ▸ memLp_part ℓ h2, e ▸ memLp_part ℓ h6, memLp_vec fun m => ?_⟩
  have hD := memLp_cut_srcDV hR ψ (Complex.continuous_ofReal.comp hχ)
    (hχc.comp_left Complex.ofReal_zero) m
  have e' : (fun x => (χ x • sPartDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ) x) m) =
      fun x => ℓ (((χ x : ℝ) : ℂ) * srcDV τ F (Φ ψ) (fun n => DΦ n ψ) x m) := by
    funext x; rw [part_real_mul, PiLp.smul_apply, partDV_apply, smul_eq_mul]
  rw [e']
  exact memLp_part ℓ hD

/-- The cross facts: `χ (ℓ v) b ∈ L²` for `b ∈ L³`. -/
theorem sPart_cross (hR : HabRealise6 τ F Φ DΦ) (ψ : HabXDotSp τ F) {b : R3 → R3}
    (hb : MemLp b 3 volume) {χ : R3 → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) :
    MemLp (fun x => χ x • (sPartV ℓ τ F (Φ ψ) x • b x)) 2 volume := by
  have h6 := (sPart_memLp ℓ hR ψ hχ hχc).2.1
  have := memLp_two_smul_of_six h6 hb
  have e : (fun x => χ x • (sPartV ℓ τ F (Φ ψ) x • b x)) =
      fun x => (sPartV ℓ τ F (Φ ψ) x * χ x) • b x := by
    funext x; rw [smul_smul, mul_comm]
  rw [e]; exact this

theorem intSrcV (hR : HabRealise6 τ F Φ DΦ) (ψ : HabXDotSp τ F) {c : R3 → ℂ} (hc : Continuous c)
    (hcs : HasCompactSupport c) : Integrable fun x => srcV τ F (Φ ψ) x * c x := by
  have hcE : Continuous fun x => c x * habCGOExp τ F x := hc.mul (contDiff_habCGOExp τ F).continuous
  have h1 := intF hR ψ hcE hcs.mul_right
  refine h1.congr (Eventually.of_forall fun x => ?_)
  simp only [srcV]; ring

theorem intSrcDV (hR : HabRealise6 τ F Φ DΦ) (ψ : HabXDotSp τ F) {c : R3 → ℂ} (hc : Continuous c)
    (hcs : HasCompactSupport c) (m : Fin 3) :
    Integrable fun x => srcDV τ F (Φ ψ) (fun n => DΦ n ψ) x m * c x := by
  have hcE : Continuous fun x => c x * habCGOExp τ F x := hc.mul (contDiff_habCGOExp τ F).continuous
  have h1 := intD hR ψ (unitE m) hcE hcs.mul_right
  have h2 := (intSrcV hR ψ hc hcs).const_mul (habZeta τ F m)
  refine (h1.add h2).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, srcDV, srcV]; ring

/-- The real weak gradient, coordinate `m`. -/
theorem sPart_weakGrad_coord (hR : HabRealise6 τ F Φ DΦ) (ψ : HabXDotSp τ F) {g : R3 → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hgc : HasCompactSupport g) (m : Fin 3) :
    Integrable (fun x => sPartV ℓ τ F (Φ ψ) x * fderiv ℝ g x (unitE m)) ∧
    Integrable (fun x => sPartDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ) x m * g x) ∧
    ∫ x, sPartV ℓ τ F (Φ ψ) x * fderiv ℝ g x (unitE m) =
      -∫ x, sPartDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ) x m * g x := by
  set φ : R3 → ℂ := fun y => (g y : ℂ) with hφdef
  have hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := Complex.ofRealCLM.contDiff.comp hg
  have hφc : HasCompactSupport φ := hgc.comp_left Complex.ofReal_zero
  have hdφ : ∀ x, fderiv ℝ φ x (unitE m) = ((fderiv ℝ g x (unitE m) : ℝ) : ℂ) := fun x => by
    rw [hφdef, fderiv_ofReal_comp (hg.differentiable (by simp) x)]; rfl
  have hw := srcV_weakGrad hR ψ hφ hφc m
  have i1 := intSrcV hR ψ (continuous_fderiv_apply hφ (unitE m))
    (hasCompactSupport_fderiv_apply hφc (unitE m))
  have i2 := intSrcDV hR ψ hφ.continuous hφc m
  have e1 : ∀ x, sPartV ℓ τ F (Φ ψ) x * fderiv ℝ g x (unitE m) =
      ℓ (srcV τ F (Φ ψ) x * fderiv ℝ φ x (unitE m)) := fun x => by
    rw [hdφ, part_mul_real]; rfl
  have e2 : ∀ x, sPartDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ) x m * g x =
      ℓ (srcDV τ F (Φ ψ) (fun n => DΦ n ψ) x m * φ x) := fun x => by
    rw [part_mul_real]; rfl
  refine ⟨(ℓ.integrable_comp i1).congr (Eventually.of_forall fun x => (e1 x).symm),
    (ℓ.integrable_comp i2).congr (Eventually.of_forall fun x => (e2 x).symm), ?_⟩
  rw [integral_congr_ae (Eventually.of_forall e1), integral_congr_ae (Eventually.of_forall e2),
    ℓ.integral_comp_comm i1, ℓ.integral_comp_comm i2, hw, map_neg]

/-- **The real weak gradient**: `ℓ ∇v` is the weak gradient of `ℓ v`. -/
theorem sPart_hasWeakGrad (hR : HabRealise6 τ F Φ DΦ) (ψ : HabXDotSp τ F) :
    WeakGradZeroR3.HasWeakGrad (sPartV ℓ τ F (Φ ψ)) (sPartDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ)) := by
  intro g hg hgc w
  have hc := fun m => sPart_weakGrad_coord ℓ hR ψ hg hgc m
  have eL : ∀ x, sPartV ℓ τ F (Φ ψ) x * fderiv ℝ g x w =
      ∑ m, w m * (sPartV ℓ τ F (Φ ψ) x * fderiv ℝ g x (unitE m)) := fun x => by
    rw [real_clm_apply_eq_sum (fderiv ℝ g x) w, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  have eR : ∀ x, inner ℝ (sPartDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ) x) w * g x =
      ∑ m, w m * (sPartDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ) x m * g x) := fun x => by
    rw [real_inner_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [integral_congr_ae (Eventually.of_forall eL), integral_congr_ae (Eventually.of_forall eR),
    integral_finsetSum _ fun m _ => (hc m).1.const_mul _,
    integral_finsetSum _ fun m _ => (hc m).2.1.const_mul _, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul, integral_const_mul, (hc m).2.2, mul_neg]

/-- **The real weak equation** for `ℓ v`, from the complex one. -/
theorem sPart_weakEq (hR : HabRealise6 τ F Φ DΦ) {a : R3 → R3} (ha : Integrable a)
    (ha2' : Integrable fun x => ‖a x‖ ^ 2) (ha3 : MemLp a 3 volume)
    {B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) = habPotForm a (fun x => u x * v x))
    (ψ : HabXDotSp τ F)
    {g : R3 → ℝ}
    (hψ : ∀ θ : 𝓢(R3, ℂ), ⟪habPhaseDot τ F ψ, habEmbedDot τ F θ⟫_ℂ =
      -(∫ x, conj (srcK τ F g x) * θ x) + B (habEmbedDot τ F θ) (habConjDot τ F ψ))
    {φ : R3 → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) :
    ∫ x, (inner ℝ (sPartDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ) x) (gradient φ x) +
      (‖a x‖ ^ 2 * (sPartV ℓ τ F (Φ ψ) x * φ x) -
        inner ℝ (φ x • sPartDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ) x +
          sPartV ℓ τ F (Φ ψ) x • gradient φ x) (a x))) = ℓ 1 * ∫ x, g x * φ x := by
  set φC : R3 → ℂ := fun y => (φ y : ℂ) with hφdef
  have hφC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φC := Complex.ofRealCLM.contDiff.comp hφ
  have hφCc : HasCompactSupport φC := hφc.comp_left Complex.ofReal_zero
  have hdφ : ∀ x m, fderiv ℝ φC x (unitE m) = ((fderiv ℝ φ x (unitE m) : ℝ) : ℂ) := fun x m => by
    rw [hφdef, fderiv_ofReal_comp (hφ.differentiable (by simp) x)]; rfl
  obtain ⟨hint, h0⟩ := srcV_weakEq hR ha ha2' ha3 hB ψ hψ hφC hφCc
  have e : ∀ x, (inner ℝ (sPartDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ) x) (gradient φ x) +
      (‖a x‖ ^ 2 * (sPartV ℓ τ F (Φ ψ) x * φ x) -
        inner ℝ (φ x • sPartDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ) x +
          sPartV ℓ τ F (Φ ψ) x • gradient φ x) (a x))) =
      ℓ (srcIntegrand τ F a (Φ ψ) (fun n => DΦ n ψ) φC x) := fun x => by
    simp only [srcIntegrand, hdφ]
    simp only [map_add, map_sub, part_mul_real, part_real_mul,
      real_inner_eq_sum, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gradient_apply_eq,
      partDV_apply, sPartV, hφdef, Fin.sum_univ_three]
  rw [integral_congr_ae (Eventually.of_forall e), ℓ.integral_comp_comm hint, h0]
  have e2 : ∀ x, srcK τ F g x * (habCGOExp τ F x * φC x) = ((g x * φ x : ℝ) : ℂ) := fun x => by
    have hne : habCGOExp τ F x ≠ 0 := by rw [habCGOExp_eq]; exact Complex.exp_ne_zero _
    simp only [srcK, hφdef, Complex.ofReal_mul]; field_simp
  rw [integral_congr_ae (Eventually.of_forall e2), integral_complex_ofReal]
  have := part_mul_real ℓ 1 (∫ x, g x * φ x)
  rwa [one_mul] at this

/-- **The real part of `e^{x·ζ} Φψ` is a local solution with source `g`.** -/
theorem habLocSol_of_identity (hR : HabRealise6 τ F Φ DΦ) {a : R3 → R3} (ha : Integrable a)
    (ha2' : Integrable fun x => ‖a x‖ ^ 2) (ha3 : MemLp a 3 volume)
    {B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) = habPotForm a (fun x => u x * v x))
    (ψ : HabXDotSp τ F) {g : R3 → ℝ} (hg : Continuous g)
    (hψ : ∀ θ : 𝓢(R3, ℂ), ⟪habPhaseDot τ F ψ, habEmbedDot τ F θ⟫_ℂ =
      -(∫ x, conj (srcK τ F g x) * θ x) + B (habEmbedDot τ F θ) (habConjDot τ F ψ)) :
    HabLocSol univ a g (sPartV Complex.reCLM τ F (Φ ψ))
      (sPartDV Complex.reCLM τ F (Φ ψ) (fun n => DΦ n ψ)) := by
  set ℓ : ℂ →L[ℝ] ℝ := Complex.reCLM with hℓ
  have ha2 : MemLp a 2 volume :=
    (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mpr ha2'
  have h12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have l1 : LocallyIntegrable (sPartV ℓ τ F (Φ ψ)) volume :=
    locInt_of_cut fun χ hχ hχc K hK h1 => by
    refine (integrableOn_of_memLp h12 (sPart_memLp ℓ hR ψ hχ hχc).1 hK).congr_fun
      (fun x hx => ?_) hK.measurableSet
    simp only [h1 x hx, mul_one]
  have l2 : LocallyIntegrable (sPartDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ)) volume :=
    locInt_of_cut fun χ hχ hχc K hK h1 => by
    refine (integrableOn_of_memLp h12 (sPart_memLp ℓ hR ψ hχ hχc).2.2 hK).congr_fun
      (fun x hx => ?_) hK.measurableSet
    simp only [h1 x hx, one_smul]
  have l5 : LocallyIntegrable (fun x => ‖a x‖ ^ 2 * sPartV ℓ τ F (Φ ψ) x) volume :=
    locInt_of_cut fun χ hχ hχc K hK h1 => by
    have h6 := (sPart_memLp ℓ hR ψ hχ hχc).2.1
    refine (integrable_inner_L2 ha2 (memLp_two_smul_of_six h6 ha3)).integrableOn.congr_fun
      (fun x hx => ?_) hK.measurableSet
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, h1 x hx, mul_one]
    ring
  have l6 : LocallyIntegrable
      (fun x => inner ℝ (sPartDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ) x) (a x)) volume :=
    locInt_of_cut fun χ hχ hχc K hK h1 => by
    refine (integrable_inner_L2 (sPart_memLp ℓ hR ψ hχ hχc).2.2 ha2).integrableOn.congr_fun
      (fun x hx => ?_) hK.measurableSet
    simp only [h1 x hx, one_smul]
  have l7 : LocallyIntegrable (fun x => sPartV ℓ τ F (Φ ψ) x • a x) volume :=
    locInt_of_cut fun χ hχ hχc K hK h1 => by
    have h6 := (sPart_memLp ℓ hR ψ hχ hχc).2.1
    refine (integrableOn_of_memLp h12 (memLp_two_smul_of_six h6 ha3) hK).congr_fun
      (fun x hx => ?_) hK.measurableSet
    simp only [h1 x hx, mul_one]
  refine ⟨l1, l2, fun χ hχ hχc => (sPart_memLp ℓ hR ψ hχ hχc).1,
    fun χ hχ hχc => (sPart_memLp ℓ hR ψ hχ hχc).2.2,
    fun χ hχ hχc => sPart_cross ℓ hR ψ ha3 hχ hχc, l5, l6, l7, hg.locallyIntegrable,
    sPart_hasWeakGrad ℓ hR ψ, fun φ hφ hφc _ => ?_⟩
  rw [sPart_weakEq ℓ hR ha ha2' ha3 hB ψ hψ hφ hφc]
  simp [hℓ]

end Src

/-! ## Section 2: bounds uniform in the frame -/

section Bounds

variable {τ : ℝ} {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}

theorem norm_habCGOExp (τ : ℝ) (F : HabFrame) (x : R3) :
    ‖habCGOExp τ F x‖ = Real.exp (τ * inner ℝ F.e1 x) := by
  rw [habCGOExp, Complex.norm_exp, real_inner_eq_sum]
  congr 1
  simp only [Fin.sum_univ_three, habZeta, Complex.add_re, Complex.mul_re, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.mul_im]
  ring

theorem norm_habZeta_le {τ : ℝ} (hτ : 0 ≤ τ) (F : HabFrame) (m : Fin 3) :
    ‖habZeta τ F m‖ ≤ 2 * τ := by
  have h1 : |F.e1 m| ≤ 1 := by
    have := norm_coord_le F.e1 m; rwa [F.norm_e1, Real.norm_eq_abs] at this
  have h2 : |F.e2 m| ≤ 1 := by
    have := norm_coord_le F.e2 m; rwa [F.norm_e2, Real.norm_eq_abs] at this
  rw [habZeta]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hτ]
  nlinarith

/-- **Uniform `L²_loc` bound of a realisation**: `‖ρ Φψ‖₂ ≤ C ‖ψ‖`, with `C` independent of
`(τ, F)`. -/
theorem eLpNorm_realise_le (ρ : 𝓢(R3, ℂ)) (hρ : HasCompactSupport ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (Φ : HabXDotSp τ F → R3 → ℂ)
      (DΦ : R3 → HabXDotSp τ F → R3 → ℂ), HabRealise6 τ F Φ DΦ → ∀ ψ,
        eLpNorm (fun x => ρ x * Φ ψ x) 2 volume ≤ ENNReal.ofReal (C * ‖ψ‖) := by
  obtain ⟨C, hC, h⟩ := exists_habRealise ρ
  refine ⟨C, hC, fun τ hτ F Φ DΦ hR ψ => ?_⟩
  obtain ⟨T, hT, hTu⟩ := h τ hτ F
  obtain ⟨L, hL⟩ := hR.2.2.1 ρ ρ.continuous hρ
  have hLT : L = T := by
    refine DFunLike.coe_injective ((denseRange_habEmbedDot τ F).equalizer L.continuous
      T.continuous (funext fun u => Lp.ext ?_))
    simp only [Function.comp_apply]
    rw [hTu]
    filter_upwards [hL (habEmbedDot τ F u), hR.1 u, (schwartzMul ρ u).coeFn_toLp 2 volume]
      with x h1 h2 h3
    rw [h1, h2, h3, schwartzMul_apply]
  rw [← eLpNorm_congr_ae (hL ψ), eLpNorm_Lp_two, hLT]
  exact ENNReal.ofReal_le_ofReal (T.le_of_opNorm_le hT ψ)

/-- **Uniform `L²_loc` bound of the realised gradient**: `‖ρ ∂ₘΦψ‖₂ ≤ C τ ‖ψ‖`. -/
theorem eLpNorm_realiseGrad_le (ρ : 𝓢(R3, ℂ)) (hρ : HasCompactSupport ρ) (m : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (Φ : HabXDotSp τ F → R3 → ℂ)
      (DΦ : R3 → HabXDotSp τ F → R3 → ℂ), HabRealise6 τ F Φ DΦ → ∀ ψ,
        eLpNorm (fun x => ρ x * DΦ (unitE m) ψ x) 2 volume ≤ ENNReal.ofReal (C * τ * ‖ψ‖) := by
  set ρ' : 𝓢(R3, ℂ) := ∂_{unitE m} ρ with hρ'
  have hρ'x : ∀ x, ρ' x = fderiv ℝ ρ x (unitE m) := fun x => lineDerivOp_apply_eq_fderiv _ _ _
  have hρ'c : HasCompactSupport ρ' := by
    have := hρ.fderiv_apply (𝕜 := ℝ) (unitE m)
    rwa [← funext hρ'x] at this
  obtain ⟨C₁, hC₁, h₁⟩ := exists_habRealiseGrad ρ
  obtain ⟨C₂, hC₂, h₂⟩ := eLpNorm_realise_le ρ' hρ'c
  refine ⟨16 * C₁ + 1 + C₂, by positivity, fun τ hτ F Φ DΦ hR ψ => ?_⟩
  obtain ⟨T, hT, hTu⟩ := h₁ τ hτ F (unitE m)
  obtain ⟨L, hL⟩ := hR.2.2.2.1 (unitE m) ρ ρ.continuous hρ
  obtain ⟨L', hL'⟩ := hR.2.2.1 ρ' ρ'.continuous hρ'c
  have hLT : L = T - L' := by
    refine DFunLike.coe_injective ((denseRange_habEmbedDot τ F).equalizer L.continuous
      (T - L').continuous (funext fun u => Lp.ext ?_))
    simp only [Function.comp_apply, sub_apply]
    rw [hTu]
    filter_upwards [hL (habEmbedDot τ F u), hL' (habEmbedDot τ F u), hR.1 u, hR.2.1 (unitE m) u,
      (∂_{unitE m} (schwartzMul ρ u) : 𝓢(R3, ℂ)).coeFn_toLp 2 volume,
      Lp.coeFn_sub ((∂_{unitE m} (schwartzMul ρ u) : 𝓢(R3, ℂ)).toLp 2 volume)
        (L' (habEmbedDot τ F u))] with x h1 h2 h3 h4 h5 h6
    have hf : (schwartzMul ρ u : R3 → ℂ) = fun y => ρ y * u y :=
      funext fun y => schwartzMul_apply ρ u y
    have hd : fderiv ℝ (fun y => ρ y * u y) x = ρ x • fderiv ℝ u x + u x • fderiv ℝ ρ x :=
      fderiv_mul (ρ.differentiable x) (u.differentiable x)
    rw [h6, Pi.sub_apply, h5, h1, h2, h3, h4, hρ'x, lineDerivOp_apply_eq_fderiv,
      lineDerivOp_apply_eq_fderiv, hf, hd]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hsq : Real.sqrt (16 * τ * ‖unitE m‖ ^ 2 * C₁) ≤ (16 * C₁ + 1) * τ := by
    rw [show ‖unitE m‖ = 1 by simp [unitE]]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg hC₁ (by linarith : (0 : ℝ) ≤ τ), mul_nonneg (mul_nonneg hC₁
      (by linarith : (0 : ℝ) ≤ τ)) (by linarith : (0 : ℝ) ≤ τ - 1), sq_nonneg (16 * C₁ * τ),
      sq_nonneg τ]
  have hL'n : ‖L' ψ‖ ≤ C₂ * ‖ψ‖ := by
    have h := h₂ τ hτ F Φ DΦ hR ψ
    rw [← eLpNorm_congr_ae (hL' ψ), eLpNorm_Lp_two] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  rw [← eLpNorm_congr_ae (hL ψ), eLpNorm_Lp_two, hLT]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [sub_apply]
  refine (norm_sub_le _ _).trans ((add_le_add (T.le_of_opNorm_le (hT.trans hsq) ψ) hL'n).trans ?_)
  have : C₂ * ‖ψ‖ ≤ C₂ * τ * ‖ψ‖ := by
    have := mul_nonneg hC₂ (norm_nonneg ψ); nlinarith
  nlinarith

/-- A smooth compactly supported complex bump equal to `1` on a ball. -/
theorem exists_schwartz_ball (R : ℝ) :
    ∃ ρ : 𝓢(R3, ℂ), HasCompactSupport ρ ∧ (∀ x, ‖x‖ ≤ R → ρ x = 1) := by
  let b : ContDiffBump (0 : R3) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  have hfc : HasCompactSupport fun x : R3 => ((b x : ℝ) : ℂ) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hfd : ContDiff ℝ (↑(⊤ : ℕ∞)) fun x : R3 => ((b x : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  refine ⟨hfc.toSchwartzMap hfd, hfc, fun x hx => ?_⟩
  change ((b x : ℝ) : ℂ) = 1
  rw [b.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff]; exact hx.trans ((le_abs_self R).trans (by simp [b]))),
    Complex.ofReal_one]

end Bounds

/-! ## Section 3: the solution -/

section Solve

/-- The abstract solution: for a source `k ∈ L²` with compact support the contraction gives `ψ`
with `‖ψ‖ ≤ C ‖k‖₂`, `C` independent of `(τ, F)`. -/
theorem exists_habSource_fixed {a : R3 → R3} (hac : HasCompactSupport a) (ha : Integrable a)
    (ha2 : Integrable fun x => ‖a x‖ ^ 2) (R : ℝ) :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ F : HabFrame,
      HabMulSmall τ F a (ENNReal.ofReal (ε ^ 2)) →
      ∀ (k : R3 → ℂ) (hk : MemLp k 2 volume), (∀ x, R < ‖x‖ → k x = 0) →
      ∃ (ψ : HabXDotSp τ F) (B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ),
        (∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
          habPotForm a (fun x => u x * v x)) ∧
        ‖ψ‖ ≤ C * ‖hk.toLp k‖ ∧
        ∀ θ : 𝓢(R3, ℂ), ⟪habPhaseDot τ F ψ, habEmbedDot τ F θ⟫_ℂ =
          -(∫ x, conj (k x) * θ x) + B (habEmbedDot τ F θ) (habConjDot τ F ψ) := by
  obtain ⟨C₂, hC₂, h₂⟩ := exists_habPotBilin_dot hac ha ha2
  obtain ⟨ρ, -, hρ1⟩ := exists_schwartz_ball R
  obtain ⟨C₁, hC₁, h₁⟩ := exists_habRealise ρ
  have hε : (0 : ℝ) < 1 / (2 * (C₂ + 1)) := by positivity
  refine ⟨2 * C₁, 1 / (2 * (C₂ + 1)), by positivity, hε, fun τ hτ F hm k hk hkR => ?_⟩
  obtain ⟨B, hB, hBu⟩ := h₂ τ hτ F _ hε.le hm
  obtain ⟨T, hT, hTu⟩ := h₁ τ hτ F
  have hS : ‖habSesqOfBilinP τ F B‖ ≤ 1 / 2 := by
    refine (norm_habSesqOfBilinP_le τ F B).trans (hB.trans ?_)
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set ℓ : StrongDual ℂ (HabXDotSp τ F) := -((innerSL ℂ (hk.toLp k)).comp T) with hℓ
  have hℓn : ‖ℓ‖ ≤ C₁ * ‖hk.toLp k‖ := by
    rw [hℓ, norm_neg]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm, mul_comm]
    exact mul_le_mul_of_nonneg_right hT (norm_nonneg _)
  obtain ⟨ψ, hψ, hψn⟩ := exists_habCGO_fixed_dot τ F hS ℓ
  refine ⟨ψ, B, hBu, hψn.trans (by linarith), fun θ => ?_⟩
  rw [habCGO_identityP_of_fixed τ F B ℓ ψ hψ]
  congr 1
  rw [hℓ, neg_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, hTu, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hk.coeFn_toLp, (schwartzMul ρ θ).coeFn_toLp 2 volume] with x h1 h2
  rw [h1, h2, schwartzMul_apply, RCLike.inner_apply']
  by_cases hx : ‖x‖ ≤ R
  · rw [hρ1 x hx, one_mul]
  · rw [hkR x (not_le.mp hx)]; simp

/-- **The adjoint solution with exponential decay.** Let `a ∈ L³` have compact support and let `g`
be continuous with support in the ball of radius `R`. There are `C, ε`, independent of `(τ, F)`,
such that at every `(τ, F)` with `τ ≥ 1` and multiplier bound `≤ ε`, and for every `m` with
`m ≤ ⟪e₁, x⟫` on `supp g`, the equation `-Δw + q_a w = g` has a weak solution on `ℝ³` with
`|w|, ‖∇w‖ ≤ e^{τ ⟪e₁, x⟫} h` on the ball of radius `R`, `‖h‖₂ ≤ C τ² e^{-τ m}`. -/
theorem exists_habSource_solution {a : R3 → R3} (hac : HasCompactSupport a) (ha : Integrable a)
    (ha2 : Integrable fun x => ‖a x‖ ^ 2) (ha3 : MemLp a 3 volume) (R : ℝ) {g : R3 → ℝ}
    (hg : Continuous g) (hgR : ∀ x, R < ‖x‖ → g x = 0) :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ F : HabFrame,
      HabMulSmall τ F a (ENNReal.ofReal (ε ^ 2)) →
      ∀ m : ℝ, (∀ x, g x ≠ 0 → m ≤ inner ℝ F.e1 x) →
      ∃ (w : R3 → ℝ) (dw : R3 → R3) (h : R3 → ℝ), HabLocSol univ a g w dw ∧
        AEStronglyMeasurable h volume ∧ (∀ x, 0 ≤ h x) ∧
        eLpNorm h 2 volume ≤ ENNReal.ofReal (C * τ ^ 2 * Real.exp (-(τ * m))) ∧
        ∀ x, ‖x‖ ≤ R → |w x| ≤ Real.exp (τ * inner ℝ F.e1 x) * h x ∧
          ‖dw x‖ ≤ Real.exp (τ * inner ℝ F.e1 x) * h x := by
  have hgc : HasCompactSupport g := HasCompactSupport.intro (isCompact_closedBall (0 : R3) R)
    fun x hx => hgR x (by simpa using hx)
  have hgL : MemLp g 2 volume := hg.memLp_of_hasCompactSupport hgc
  obtain ⟨C₀, ε, hC₀, hε, h₀⟩ := exists_habSource_fixed hac ha ha2 R
  obtain ⟨ρ, hρc, hρ1⟩ := exists_schwartz_ball R
  obtain ⟨C₁, hC₁, h₁⟩ := eLpNorm_realise_le ρ hρc
  choose C₂ hC₂ h₂ using eLpNorm_realiseGrad_le ρ hρc
  set G := ‖hgL.toLp g‖
  refine ⟨(7 * C₁ + ∑ m, C₂ m) * (C₀ * G), ε,
    mul_nonneg (add_nonneg (by positivity) (Finset.sum_nonneg fun m _ => hC₂ m)) (by positivity),
    hε, fun τ hτ F hm m hmg => ?_⟩
  have hτ0 : 0 ≤ τ := by linarith
  have hE0 : ∀ x, habCGOExp τ F x ≠ 0 := fun x => by
    rw [habCGOExp_eq]; exact Complex.exp_ne_zero _
  set k := srcK τ F g with hkdef
  have hkc : Continuous k := (Complex.continuous_ofReal.comp hg).mul
    ((contDiff_habCGOExp τ F).continuous.inv₀ hE0)
  have hkR : ∀ x, R < ‖x‖ → k x = 0 := fun x hx => by simp [hkdef, srcK, hgR x hx]
  have hkL : MemLp k 2 volume := hkc.memLp_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) fun x hx =>
      hkR x (by simpa using hx))
  have hkpt : ∀ x, ‖k x‖ ≤ Real.exp (-(τ * m)) * ‖g x‖ := fun x => by
    by_cases hx : g x = 0
    · simp [hkdef, srcK, hx]
    · rw [hkdef, srcK, norm_mul, norm_inv, norm_habCGOExp, ← Real.exp_neg, Complex.norm_real,
        mul_comm]
      gcongr
      exact hmg x hx
  have hkn : ‖hkL.toLp k‖ ≤ Real.exp (-(τ * m)) * G := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hkL.coeFn_toLp, hgL.coeFn_toLp] with x h1 h2
    rw [h1, h2]; exact hkpt x
  obtain ⟨ψ, B, hB, hψn, hψ⟩ := h₀ τ hτ F hm k hkL hkR
  obtain ⟨Φ, DΦ, hR⟩ := exists_habRealise6 hτ F
  set f₀ : R3 → ℂ := fun x => ρ x * Φ ψ x
  set f₁ : Fin 3 → R3 → ℂ := fun j x => ρ x * DΦ (unitE j) ψ x
  have hf₀ : MemLp f₀ 2 volume := by
    obtain ⟨L, hL⟩ := hR.2.2.1 ρ ρ.continuous hρc
    exact (Lp.memLp (L ψ)).ae_eq (hL ψ)
  have hf₁ : ∀ j, MemLp (f₁ j) 2 volume := fun j => by
    obtain ⟨L, hL⟩ := hR.2.2.2.1 (unitE j) ρ ρ.continuous hρc
    exact (Lp.memLp (L ψ)).ae_eq (hL ψ)
  set h : R3 → ℝ := fun x => (1 + 6 * τ) * ‖f₀ x‖ + ∑ j, ‖f₁ j x‖ with hh
  have hhm : AEStronglyMeasurable h volume :=
    (hf₀.aestronglyMeasurable.norm.const_mul _).add
      (Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hf₁ j).aestronglyMeasurable.norm)
  refine ⟨_, _, h, habLocSol_of_identity hR ha ha2 ha3 hB ψ hg hψ, hhm, fun x => by positivity,
    ?_, fun x hx => ?_⟩
  · have hψ' : ‖ψ‖ ≤ C₀ * G * Real.exp (-(τ * m)) := hψn.trans (by
      have := mul_le_mul_of_nonneg_left hkn hC₀; linarith)
    have hsum : eLpNorm (fun x => ∑ j, ‖f₁ j x‖) 2 volume ≤
        ENNReal.ofReal ((∑ j, C₂ j) * τ * ‖ψ‖) := by
      have h1 := eLpNorm_sum_le (μ := (volume : Measure R3)) (p := 2) (s := Finset.univ)
        (f := fun j x => ‖f₁ j x‖) (by norm_num)
      simp only [Finset.sum_fn] at h1
      refine h1.trans ?_
      rw [Finset.sum_mul, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hC₂ j) hτ0) (norm_nonneg _)]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [eLpNorm_norm _ (hf₁ j).aestronglyMeasurable]
      exact h₂ j τ hτ F Φ DΦ hR ψ
    have h0 : eLpNorm (fun x => (1 + 6 * τ) * ‖f₀ x‖) 2 volume ≤
        ENNReal.ofReal ((1 + 6 * τ) * (C₁ * ‖ψ‖)) := by
      have e : (fun x => (1 + 6 * τ) * ‖f₀ x‖) = (1 + 6 * τ) • fun x => ‖f₀ x‖ := rfl
      rw [e, eLpNorm_const_smul, eLpNorm_norm _ hf₀.aestronglyMeasurable,
        ENNReal.ofReal_mul (by positivity), Real.eNorm_eq_ofReal (by positivity)]
      gcongr
      exact h₁ τ hτ F Φ DΦ hR ψ
    refine (eLpNorm_add_le (by norm_num)).trans ((add_le_add h0 hsum).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity)
      (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun j _ => hC₂ j) hτ0) (norm_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    set D := ∑ j, C₂ j
    have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => hC₂ j
    have h3 : (1 + 6 * τ) * (C₁ * ‖ψ‖) + D * τ * ‖ψ‖ ≤ (7 * C₁ + D) * τ ^ 2 * ‖ψ‖ := by
      have hψ0 := norm_nonneg ψ
      have a1 : (1 + 6 * τ) * C₁ ≤ 7 * C₁ * τ ^ 2 := by nlinarith [mul_nonneg hC₁ hτ0]
      have a2 : D * τ ≤ D * τ ^ 2 := by nlinarith [mul_nonneg hD hτ0]
      nlinarith
    refine h3.trans ?_
    calc (7 * C₁ + D) * τ ^ 2 * ‖ψ‖
        ≤ (7 * C₁ + D) * τ ^ 2 * (C₀ * G * Real.exp (-(τ * m))) := by gcongr
      _ = _ := by ring
  · have e0 : f₀ x = Φ ψ x := by simp only [f₀]; rw [hρ1 x hx, one_mul]
    have e1 : ∀ j, f₁ j x = DΦ (unitE j) ψ x := fun j => by simp only [f₁]; rw [hρ1 x hx, one_mul]
    have hS : 0 ≤ ∑ j, ‖f₁ j x‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
    have hexp : 0 < Real.exp (τ * inner ℝ F.e1 x) := Real.exp_pos _
    constructor
    · calc |sPartV Complex.reCLM τ F (Φ ψ) x| ≤ ‖srcV τ F (Φ ψ) x‖ := Complex.abs_re_le_norm _
        _ = Real.exp (τ * inner ℝ F.e1 x) * ‖f₀ x‖ := by rw [srcV, norm_mul, norm_habCGOExp, e0]
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hexp.le
          have := norm_nonneg (f₀ x); simp only [hh]; nlinarith
    · have hc : ∀ j, ‖sPartDV Complex.reCLM τ F (Φ ψ) (fun n => DΦ n ψ) x j‖ ≤
          Real.exp (τ * inner ℝ F.e1 x) * (‖f₁ j x‖ + 2 * τ * ‖f₀ x‖) := fun j => by
        calc ‖sPartDV Complex.reCLM τ F (Φ ψ) (fun n => DΦ n ψ) x j‖
            ≤ ‖srcDV τ F (Φ ψ) (fun n => DΦ n ψ) x j‖ := Complex.abs_re_le_norm _
          _ ≤ _ := by
            rw [srcDV, norm_mul, norm_habCGOExp, e0, e1]
            gcongr
            refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (norm_habZeta_le hτ0 F j) (norm_nonneg _)
      have hv : ∀ y : R3, ‖y‖ ≤ ∑ j, ‖y j‖ := fun y => by
        conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        simp [norm_smul]
      refine (hv _).trans ((Finset.sum_le_sum fun j _ => hc j).trans ?_)
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hexp.le
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have := norm_nonneg (f₀ x); simp only [hh, nsmul_eq_mul]; push_cast; nlinarith

end Solve

end MathlibExt.Analysis.Scattering.HabermanSourceSolve3D
