/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatFrozenStarL2_3D
public import MathlibExt.Analysis.Scattering.GaugeOpLocal3D
public import MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D

/-!
# The frozen kernel operator on `L²` is its symbol; its far tail is exponentially small (rung 4f-C)

Two inputs of the 4f assembly (`ScatStarOpAssembly3D`, interface `INTERFACE_4F.md` v4).

**1. Kernel = symbol on `L²`.** `H-froz` is stated for `frozenFullH1SqL2`
(`ScatFrozenStarL2_3D`), the weighted `H¹_F` norm of `a_F(2πν) 𝓕₂ u` defined through the
symbol. `H-dec` is an identity between operators given by kernels. This file defines the frozen
KERNEL operator on `L²(ℝ³; ℂ⁶)`,

  `(fullOpL2 u)_i = Σ_j T_{ij} u_j + Σ_j G_{ij} u_j`,

with `T_{ij} u = ∫ K_{ij}(y - x) u(y) dy` the normal entries (`entryOp`, the operator of
`SCAT2bWiring3D.frozenEntry_l2_h1`) and `G_{ij}` the gauge entries (`GaugeOpLocal3D.gaugeOp`), and
proves `𝓕₂ (fullOpL2 u)_i = (fullSymL2 u)_i` a.e. (`fourier_fullOpL2_ae`), hence

  `frozenFullH1SqL2 u = kernelH1SqL2 F (fullOpL2 u)`        (`frozenFullH1SqL2_eq_kernel`)

for EVERY `u ∈ L²`: the two `fj` of `H-froz` and `H-dec` are one quantity. The normal-entry bridge
(`fourier_entryOp_ae`) is the analogue of 4e-op-F's `fourier_op` for the gauge entries; it is
obtained from `fourier_op` itself, through the convolution form `K_{ij}(y - x) = G(x - y)` with
`G(z) = K_{ij}(-z)` (`corrKer`) and `𝓕 G = a_N(2π·)_{ij}` (`fourier_corrKer`).

**2. The frozen-kernel tail (N4 of REVIEW_1701, v4 of the interface).** For a kernel of 4b′'s
`FrozenKernel` class (rate `c`), an input `v` vanishing off a set `B`, and a cut-off `ψ`
(`|ψ| ≤ M`, `|∇ψ| ≤ G`) vanishing on the `R`-neighbourhood of `B`, `R ≥ 1`:

  `‖ψ · T v‖²_{H¹} ≤ tailConst c M G A · e^{-c R} · ‖v‖²`          (`h1_tail_le`)

(`H¹` = 4b′'s `wSq (halfWeight 1)`). The route: `ψ · T v` is the operator of the cut kernel
`ψ(x) K(x, y) 1_B(y)` (`tail_op_eq`), which vanishes for `‖x - y‖ < R` and so lies in rung 4c's
class `CExpKernel` with constant `(M + G) A e^{-cR/2}` at rate `c/2` (`tail_cexp`). For the frozen
`A_F` (normal + gauge, rate `F/4`, constants uniform over the admissible bends) this is
`fullOp_tail_le`: `‖ψ (A_F v)_i‖²_{H¹} ≤ C e^{-FR/4} Σ_j ‖v_j‖²`, i.e. `C e^{-cFR}` with `c = 1/8`
in the norm. With `ψ = 1 - χ̃_j` (`χ̃_j = 1` on the `2R`-neighbourhood of box `j`, so `ψ` vanishes
on the `R`-neighbourhood) and `v = φ_j u` this is the tail N4 moves into `H-froz`.

As far as we know no mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann,
A. Vasy (J. Anal. Math. 136 (2018), arXiv:1410.5145).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D

open Real MeasureTheory Set Filter FourierTransform
open scoped SchwartzMap ENNReal ComplexInnerProductSpace Topology
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm normSq6 scatChiWeight)
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D
open MathlibExt.Analysis.Scattering.SCAT2bWiring3D (entrySchur frozenK2 frozenK2'
  frozenKernel_frozenNormal measurable_frozenNormalKernel)
open MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D (SchurKernel)
open MathlibExt.Analysis.Scattering.ScatCommutatorBound3D (FrozenKernel CutOff h1Const)
open MathlibExt.Analysis.Scattering.GaugeOpLocal3D (fourierMult cmulOp_ae fourier_op_ae gaugeOp
  fourier_gaugeOp_ae frozenKernel_gaugeKerMat_unif frozenKernel_mono gaugeA)
open MathlibExt.Analysis.Scattering.GaugeKernelFrozen3D (gaugeKerMat frozenKernel_gaugeKerMat)
open MathlibExt.Analysis.Scattering.ScatFrozenStarL2_3D
open MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D (CExpKernel decayProf decayProf_nonneg)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (mulOp memLp_mul wSq WInt halfWeight)
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D (wSq_le_of_weak ej)
open SchwartzMap LineDeriv

local notation "L2" => Lp (α := E3) ℂ 2
local notation "𝓕₂" => Lp.fourierTransformₗᵢ E3 ℂ

/-! ## Generalities on `L²` -/

/-- The function of a finite sum in `L²` is the sum of the functions, a.e. -/
theorem coeFn_finsetSum {ι : Type*} (s : Finset ι) (f : ι → L2) :
    ((∑ j ∈ s, f j : L2) : E3 → ℂ) =ᵐ[volume] fun x => ∑ j ∈ s, (f j : E3 → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E3)] with x hx
    simp only [Finset.sum_empty]
    exact hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ j ∈ s, f j), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

/-- Two frozen-class instances with the same kernel have the same operator. -/
theorem frozenKernel_op_congr {K₁ K₂ : E3 → E3 → ℂ} {K₁' K₂' : E3 → E3 → (E3 →L[ℝ] ℂ)}
    {A₁ A₂ c₁ c₂ : ℝ} (h₁ : FrozenKernel K₁ K₁' A₁ c₁) (h₂ : FrozenKernel K₂ K₂' A₂ c₂)
    (hK : ∀ x y, K₁ x y = K₂ x y) (u : L2) : h₁.op u = h₂.op u := by
  have hop₁ : h₁.op u = h₁.schurRe.op u + Complex.I • h₁.schurIm.op u := rfl
  have hop₂ : h₂.op u = h₂.schurRe.op u + Complex.I • h₂.schurIm.op u := rfl
  refine Lp.ext ?_
  rw [hop₁, hop₂]
  filter_upwards [h₁.schurRe.op_ae u, h₁.schurIm.op_ae u, h₂.schurRe.op_ae u, h₂.schurIm.op_ae u,
    Lp.coeFn_add (h₁.schurRe.op u) (Complex.I • h₁.schurIm.op u),
    Lp.coeFn_smul Complex.I (h₁.schurIm.op u),
    Lp.coeFn_add (h₂.schurRe.op u) (Complex.I • h₂.schurIm.op u),
    Lp.coeFn_smul Complex.I (h₂.schurIm.op u)] with x a1 a2 b1 b2 c1 c2 d1 d2
  rw [c1, Pi.add_apply, c2, Pi.smul_apply, a1, a2, d1, Pi.add_apply, d2, Pi.smul_apply, b1, b2]
  simp only [hK]

/-! ## 1. The normal entries: kernel operator = symbol on `L²` -/

section Normal

/-- Entry `(i, j)` of the normal kernel in convolution form: `G(z) = K_{ij}(-z)`, so that
`K_{ij}(y - x) = G(x - y)`. -/
def corrKer (F a₁ a₂ b S : ℝ) (χ : ℝ → ℝ) (i j : Fin 6) (z : E3) : ℂ :=
  ((frozenNormalKernel F a₁ a₂ b S χ i j (-z) : ℝ) : ℂ)

theorem frozenK2_eq_corrKer (F a₁ a₂ b S : ℝ) (χ : ℝ → ℝ) (i j : Fin 6) (x y : E3) :
    frozenK2 F a₁ a₂ b S χ i j x y = corrKer F a₁ a₂ b S χ i j (x - y) := by
  simp [frozenK2, corrKer, neg_sub]

theorem integrable_corrKer {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (i j : Fin 6) :
    Integrable (corrKer F a₁ a₂ b S χ i j) :=
  ((integrable_frozenNormalKernel hF hκmin hS hbend hχ j i).congr
    (Eventually.of_forall fun z => (frozenNormalKernel_neg F a₁ a₂ b S χ i j z).symm)).ofReal

/-- **`𝓕 G = a_N(2π·)_{ij}`**: the Fourier transform of the convolution-form kernel is the entry of
the frozen normal symbol (`fourier_frozenNormalKernel`, after `z ↦ -z`). -/
theorem fourier_corrKer {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (i j : Fin 6) (ν : E3) :
    𝓕 (corrKer F a₁ a₂ b S χ i j) ν =
      scatNormalMatSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
        (scatChiWeight F S χ) i j := by
  rw [Real.fourier_eq, ← fourier_frozenNormalKernel hF hκmin hS hbend hχ i j ν,
    ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun Δ => ?_)
  simp only [corrKer, neg_neg, inner_neg_left, Circle.smul_def, smul_eq_mul]
  ring

/-- **The normal entry operator** `T_{ij} u = ∫ K_{ij}(y - x) u(y) dy` on `L²(ℝ³; ℂ)`: literally the
operator `hT.op` of `SCAT2bWiring3D.frozenEntry_l2_h1` (so its `L² → H¹` bounds apply to it). -/
def entryOp {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (i j : Fin 6) : L2 →L[ℂ] L2 :=
  (entrySchur (measurable_frozenNormalKernel hF hκmin hS hbend hχ i j)
    ((integrable_frozenNormalKernel hF hκmin hS hbend hχ j i).congr
      (Eventually.of_forall fun z => (frozenNormalKernel_neg F a₁ a₂ b S χ i j z).symm))).op

theorem entryOp_ae {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (i j : Fin 6) (u : L2) :
    (entryOp hF hκmin hS hbend hχ i j u : E3 → ℂ) =ᵐ[volume]
      fun x => ∫ y, ((frozenNormalKernel F a₁ a₂ b S χ i j (y - x) : ℝ) : ℂ) * u y :=
  SchurKernel.op_ae _ u

/-- A frozen-class instance whose kernel is `K_{ij}(y - x)` has `entryOp` as its operator. -/
theorem frozenKernel_op_eq_entryOp {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (i j : Fin 6) {K : E3 → E3 → ℂ}
    {K' : E3 → E3 → (E3 →L[ℝ] ℂ)} {A c : ℝ} (h : FrozenKernel K K' A c)
    (hK : ∀ x y, K x y = frozenK2 F a₁ a₂ b S χ i j x y) (u : L2) :
    h.op u = entryOp hF hκmin hS hbend hχ i j u := by
  have hop : h.op u = h.schurRe.op u + Complex.I • h.schurIm.op u := rfl
  refine Lp.ext ?_
  rw [hop]
  filter_upwards [h.schurRe.op_ae u, h.schurIm.op_ae u,
    Lp.coeFn_add (h.schurRe.op u) (Complex.I • h.schurIm.op u),
    Lp.coeFn_smul Complex.I (h.schurIm.op u), entryOp_ae hF hκmin hS hbend hχ i j u] with
    x h1 h2 h3 h4 h5
  rw [h3, Pi.add_apply, h4, Pi.smul_apply, h1, h2, h5]
  simp [hK, frozenK2]

/-- **Kernel = symbol for one normal entry, on all of `L²`**:
`𝓕₂ (T_{ij} u)(ν) = a_N(2πν)_{ij} · 𝓕₂ u(ν)` a.e. -/
theorem fourier_entryOp_ae {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (i j : Fin 6) (u : L2) :
    ((𝓕₂ (entryOp hF hκmin hS hbend hχ i j u) : L2) : E3 → ℂ) =ᵐ[volume] fun ν =>
      scatNormalMatSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
        (scatChiWeight F S χ) i j * (𝓕₂ u : L2) ν := by
  have hκle : κ_min ≤ κ_max := (hbend 0).1.trans (hbend 0).2
  obtain ⟨A, -, hA⟩ := frozenKernel_frozenNormal hF hκmin hκle hS hχ
  have h0 := hA a₁ a₂ b hbend i j
  have e : (frozenK2 F a₁ a₂ b S χ i j) = fun x y => corrKer F a₁ a₂ b S χ i j (x - y) := by
    funext x y; exact frozenK2_eq_corrKer F a₁ a₂ b S χ i j x y
  have h1 : FrozenKernel (fun x y => corrKer F a₁ a₂ b S χ i j (x - y))
      (frozenK2' F a₁ a₂ b S χ i j) A (F / 4) := e ▸ h0
  rw [← frozenKernel_op_eq_entryOp hF hκmin hS hbend hχ i j h1
    (fun x y => (frozenK2_eq_corrKer F a₁ a₂ b S χ i j x y).symm) u]
  refine (fourier_op_ae h1 (integrable_corrKer hF hκmin hS hbend hχ i j) u).trans
    (Eventually.of_forall fun ν => ?_)
  simp only [fourier_corrKer hF hκmin hS hbend hχ i j ν]

/-- The frozen normal operator on `L²(ℝ³; ℂ⁶)`, by its kernel: `(N u)_i = Σ_j T_{ij} u_j`. -/
def normalOpL2 {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (u : Fin 6 → L2) (i : Fin 6) : L2 :=
  ∑ j, entryOp hF hκmin hS hbend hχ i j (u j)

/-- **The frozen full operator `A_F = N_F + A_G` on `L²(ℝ³; ℂ⁶)`, by its kernels**:
`(A_F u)_i = Σ_j T_{ij} u_j + Σ_j G_{ij} u_j`. -/
def fullOpL2 {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (u : Fin 6 → L2) (i : Fin 6) : L2 :=
  normalOpL2 hF hκmin hS hbend hχ u i + ∑ j, gaugeOp hF a₁ a₂ b i j (u j)

/-- **Kernel = symbol for the normal operator on `L²`**: a.e. in `ν`, for every `i`,
`𝓕₂ (N u)_i(ν) = (a_N(2πν) 𝓕₂u(ν))_i`. -/
theorem fourier_normalOpL2_ae {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (u : Fin 6 → L2) :
    ∀ᵐ ν ∂(volume : Measure E3), ∀ i,
      ((𝓕₂ (normalOpL2 hF hκmin hS hbend hχ u i) : L2) : E3 → ℂ) ν =
        scatNormalOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
          (scatChiWeight F S χ) (fun k => (𝓕₂ (u k) : E3 → ℂ) ν) i := by
  have hent : ∀ᵐ ν ∂(volume : Measure E3), ∀ i j,
      ((𝓕₂ (entryOp hF hκmin hS hbend hχ i j (u j)) : L2) : E3 → ℂ) ν =
        scatNormalMatSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
          (scatChiWeight F S χ) i j * (𝓕₂ (u j) : L2) ν :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => fourier_entryOp_ae hF hκmin hS hbend hχ i j (u j)
  have hsum : ∀ᵐ ν ∂(volume : Measure E3), ∀ i,
      ((𝓕₂ (normalOpL2 hF hκmin hS hbend hχ u i) : L2) : E3 → ℂ) ν =
        ∑ j, ((𝓕₂ (entryOp hF hκmin hS hbend hχ i j (u j)) : L2) : E3 → ℂ) ν :=
    ae_all_iff.2 fun i => by
      have := coeFn_finsetSum Finset.univ
        (fun j => (𝓕₂ (entryOp hF hκmin hS hbend hχ i j (u j)) : L2))
      unfold normalOpL2
      rw [map_sum]
      exact this
  filter_upwards [hent, hsum] with ν h1 h2 i
  rw [h2 i, scatNormalOpSym]
  exact Finset.sum_congr rfl fun j _ => h1 i j

/-- **Kernel = symbol for the full frozen operator on `L²`**: a.e. in `ν`, for every `i`,
`𝓕₂ (A_F u)_i(ν) = (a_F(2πν) 𝓕₂u(ν))_i = fullSymL2 u ν i`. -/
theorem fourier_fullOpL2_ae {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (u : Fin 6 → L2) :
    ∀ᵐ ν ∂(volume : Measure E3), ∀ i,
      ((𝓕₂ (fullOpL2 hF hκmin hS hbend hχ u i) : L2) : E3 → ℂ) ν =
        fullSymL2 F a₁ a₂ b S χ u ν i := by
  have hg : ∀ᵐ ν ∂(volume : Measure E3), ∀ i,
      ((𝓕₂ (∑ j, gaugeOp hF a₁ a₂ b i j (u j)) : L2) : E3 → ℂ) ν =
        ∑ j, ((𝓕₂ (gaugeOp hF a₁ a₂ b i j (u j)) : L2) : E3 → ℂ) ν :=
    ae_all_iff.2 fun i => by
      have e : 𝓕₂ (∑ j, gaugeOp hF a₁ a₂ b i j (u j)) = ∑ j, 𝓕₂ (gaugeOp hF a₁ a₂ b i j (u j)) :=
        map_sum _ _ _
      rw [e]
      exact coeFn_finsetSum Finset.univ (fun j => 𝓕₂ (gaugeOp hF a₁ a₂ b i j (u j)))
  have hadd : ∀ᵐ ν ∂(volume : Measure E3), ∀ i,
      ((𝓕₂ (fullOpL2 hF hκmin hS hbend hχ u i) : L2) : E3 → ℂ) ν =
        ((𝓕₂ (normalOpL2 hF hκmin hS hbend hχ u i) : L2) : E3 → ℂ) ν +
          ((𝓕₂ (∑ j, gaugeOp hF a₁ a₂ b i j (u j)) : L2) : E3 → ℂ) ν :=
    ae_all_iff.2 fun i => by
      unfold fullOpL2
      rw [map_add]
      exact Lp.coeFn_add _ _
  filter_upwards [hadd, hg, fourier_normalOpL2_ae hF hκmin hS hbend hχ u,
    fourier_gaugeOp_ae hF a₁ a₂ b u] with ν h1 h2 h3 h4 i
  rw [h1 i, h2 i, h3 i, h4 i]
  rfl

/-- The weighted `H¹_F` norm squared `∫ (F² + |2πν|²) |𝓕₂ w(ν)|²` of a field `w ∈ L²(ℝ³; ℂ⁶)`
(as the real part of a lower integral, the convention of `frozenFullH1SqL2`). -/
def kernelH1SqL2 (F : ℝ) (w : Fin 6 → L2) : ℝ :=
  (∫⁻ ν : E3, ENNReal.ofReal (wF F ν * normSq6 (fun i => (𝓕₂ (w i) : E3 → ℂ) ν))).toReal

/-- **Piece 1 of 4f-C (kernel = symbol on `L²`)**: for every `u ∈ L²(ℝ³; ℂ⁶)` and every admissible
bend, the symbol-defined `frozenFullH1SqL2 u` of `H-froz` is the `H¹_F` norm squared of the KERNEL
operator `fullOpL2 u` of `H-dec`. So `hfroz_shape` holds verbatim for the kernel operator
(`hfroz_kernel`). -/
theorem frozenFullH1SqL2_eq_kernel {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F)
    (hκmin : 0 < κ_min) (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (u : Fin 6 → L2) :
    frozenFullH1SqL2 F a₁ a₂ b S χ u = kernelH1SqL2 F (fullOpL2 hF hκmin hS hbend hχ u) := by
  unfold frozenFullH1SqL2 frozenFullH1LintL2 kernelH1SqL2
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [fourier_fullOpL2_ae hF hκmin hS hbend hχ u] with ν hν
  congr 2
  congr 1
  funext i
  exact (hν i).symm

/-- **`H-froz` for the kernel operator**: `∑‖u_k‖² ≤ C_*² · kernelH1SqL2 F (A_F u)` for every
`u ∈ L²` and every admissible bend, one `C_*` for all bends. -/
theorem hfroz_kernel
    {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hS : 0 < S)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχ_pos : 0 < ∫ lam in (-S)..S, χ lam ^ 2) :
    ∃ Cs > 0, ∀ (a₁ a₂ b : ℝ)
      (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) (u : Fin 6 → L2),
        l2SqL2 u ≤ Cs ^ 2 * kernelH1SqL2 F (fullOpL2 hF hκmin hS hbend hχ u) := by
  obtain ⟨Cs, hCs, h⟩ := hfroz_shape hF hκmin hκle hS hχ hχ_pos
  refine ⟨Cs, hCs, fun a₁ a₂ b hbend u => ?_⟩
  have h1 := h a₁ a₂ b hbend u
  have h0 : 0 ≤ frozenFullH1SqL2 F a₁ a₂ b S χ u := ENNReal.toReal_nonneg
  rw [Real.sq_sqrt h0, frozenFullH1SqL2_eq_kernel hF hκmin hS hbend hχ u] at h1
  exact h1

end Normal

/-! ## 2. The frozen-kernel tail (N4) -/

section Tail

/-- `1_B` as a real function. -/
def ind (B : Set E3) (y : E3) : ℝ := B.indicator (fun _ => (1 : ℝ)) y

theorem ind_of_mem {B : Set E3} {y : E3} (hy : y ∈ B) : ind B y = 1 := by
  simp [ind, hy]

theorem ind_of_not_mem {B : Set E3} {y : E3} (hy : y ∉ B) : ind B y = 0 := by
  simp [ind, hy]

theorem measurable_ind {B : Set E3} (hB : MeasurableSet B) : Measurable (ind B) :=
  measurable_const.indicator hB

/-- **Profile comparison off the `R`-ball**: for `‖z‖ ≥ R ≥ 1` and `q ≤ p`,
`e^{-c‖z‖}‖z‖^{-p} ≤ e^{-cR/2} · e^{-(c/2)‖z‖}‖z‖^{-q}`. -/
theorem decayProf_tail_le {c p q R : ℝ} (hc : 0 < c) (hR : 1 ≤ R) (hpq : q ≤ p) {z : E3}
    (hz : R ≤ ‖z‖) :
    decayProf c p z ≤ Real.exp (-(c * R) / 2) * decayProf (c / 2) q z := by
  unfold decayProf
  have h1 : 1 ≤ ‖z‖ := hR.trans hz
  have hexp : Real.exp (-c * ‖z‖) ≤ Real.exp (-(c * R) / 2) * Real.exp (-(c / 2) * ‖z‖) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [mul_le_mul_of_nonneg_left hz hc.le]
  have hpow : ‖z‖ ^ (-p) ≤ ‖z‖ ^ (-q) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  calc Real.exp (-c * ‖z‖) * ‖z‖ ^ (-p)
      ≤ (Real.exp (-(c * R) / 2) * Real.exp (-(c / 2) * ‖z‖)) * ‖z‖ ^ (-q) :=
        mul_le_mul hexp hpow (by positivity) (by positivity)
    _ = _ := by ring

/-- The cut kernel `ψ(x) K(x, y) 1_B(y)`. -/
def tailK (ψ : E3 → ℝ) (B : Set E3) (K : E3 → E3 → ℂ) (x y : E3) : ℂ :=
  ((ψ x * ind B y : ℝ) : ℂ) * K x y

/-- Its `x`-derivative (product rule). -/
def tailK' (ψ : E3 → ℝ) (B : Set E3) (K : E3 → E3 → ℂ) (K' : E3 → E3 → (E3 →L[ℝ] ℂ))
    (x y : E3) : E3 →L[ℝ] ℂ :=
  ((ψ x * ind B y : ℝ) : ℂ) • K' x y +
    K x y • Complex.ofRealCLM.comp (ind B y • fderiv ℝ ψ x)

/-- The `R`-neighbourhood of `B` is open. -/
theorem isOpen_nbhd (B : Set E3) (R : ℝ) :
    IsOpen (⋃ y ∈ B, Metric.ball y R) :=
  isOpen_biUnion fun _ _ => Metric.isOpen_ball

/-- A cut-off vanishing on the `R`-neighbourhood of `B` has zero derivative there. -/
theorem fderiv_eq_zero_of_near {ψ : E3 → ℝ} {B : Set E3} {R : ℝ}
    (hψ0 : ∀ x y, y ∈ B → ‖x - y‖ < R → ψ x = 0) {x y : E3} (hy : y ∈ B) (hxy : ‖x - y‖ < R) :
    fderiv ℝ ψ x = 0 := by
  have hx : x ∈ ⋃ y ∈ B, Metric.ball y R :=
    mem_biUnion hy (by rw [Metric.mem_ball, dist_eq_norm]; exact hxy)
  have hev : ψ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_nbhd B R).mem_nhds hx] with x' hx'
    obtain ⟨y', hy', hx''⟩ := mem_iUnion₂.1 hx'
    rw [Metric.mem_ball, dist_eq_norm] at hx''
    exact hψ0 x' y' hy' hx''
  rw [hev.fderiv_eq]
  simp

variable {K : E3 → E3 → ℂ} {K' : E3 → E3 → (E3 →L[ℝ] ℂ)} {A c : ℝ}

/-- **The cut kernel is in rung 4c's class**: for a frozen kernel (rate `c`), a cut-off `ψ`
(`|ψ| ≤ M`, `|∇ψ| ≤ G`) vanishing on the `R`-neighbourhood of `B`, and `R ≥ 1`, the kernel
`ψ(x) K(x, y) 1_B(y)` is a `CExpKernel` with constant `(M + G) A e^{-cR/2}` at rate `c/2`. -/
theorem tail_cexp (h : FrozenKernel K K' A c) {ψ : E3 → ℝ} {M G : ℝ} (hψ : CutOff ψ M G)
    {B : Set E3} (hB : MeasurableSet B) {R : ℝ} (hR : 1 ≤ R)
    (hψ0 : ∀ x y, y ∈ B → ‖x - y‖ < R → ψ x = 0) :
    CExpKernel (tailK ψ B K) (tailK' ψ B K K')
      ((M + G) * A * Real.exp (-(c * R) / 2)) (c / 2) where
  c_pos := half_pos h.c_pos
  A_nonneg := by
    have hM : 0 ≤ M := (abs_nonneg _).trans (hψ.bound 0)
    have := hψ.G_nonneg; have := h.A_nonneg; positivity
  meas := by
    unfold tailK
    exact (Complex.measurable_ofReal.comp ((hψ.measurable.comp measurable_fst).mul
      ((measurable_ind hB).comp measurable_snd))).mul h.meas
  meas' v := by
    simp only [tailK', add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    refine ((Complex.measurable_ofReal.comp ((hψ.measurable.comp measurable_fst).mul
      ((measurable_ind hB).comp measurable_snd))).mul (h.meas' v)).add (h.meas.mul ?_)
    exact Complex.measurable_ofReal.comp (((measurable_ind hB).comp measurable_snd).mul
      ((measurable_fderiv_apply_const ℝ ψ v).comp measurable_fst))
  deriv x y hxy := by
    have h1 : HasFDerivAt (fun x => ((ψ x * ind B y : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (ind B y • fderiv ℝ ψ x)) x := by
      have := (hψ.diff x).hasFDerivAt.mul_const (ind B y)
      exact Complex.ofRealCLM.hasFDerivAt.comp x this
    exact h1.mul (h.deriv x y hxy)
  le x y := by
    have hM : 0 ≤ M := (abs_nonneg _).trans (hψ.bound 0)
    have hG := hψ.G_nonneg
    have hA := h.A_nonneg
    have hrhs : 0 ≤ (M + G) * A * Real.exp (-(c * R) / 2) * decayProf (c / 2) 1 (x - y) := by
      have := decayProf_nonneg (c / 2) 1 (x - y); positivity
    by_cases hy : y ∈ B
    · by_cases hψx : ψ x = 0
      · simp [tailK, hψx, hrhs]
      · have hfar : R ≤ ‖x - y‖ := not_lt.1 fun hlt => hψx (hψ0 x y hy hlt)
        unfold tailK
        rw [ind_of_mem hy, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |ψ x| * ‖K x y‖ ≤ M * (A * decayProf c 2 (x - y)) :=
              mul_le_mul (hψ.bound x) (h.le x y) (norm_nonneg _) hM
          _ ≤ M * (A * (Real.exp (-(c * R) / 2) * decayProf (c / 2) 1 (x - y))) := by
              gcongr; exact decayProf_tail_le h.c_pos hR (by norm_num) hfar
          _ ≤ _ := by
              have := decayProf_nonneg (c / 2) 1 (x - y)
              have := Real.exp_pos (-(c * R) / 2)
              nlinarith [mul_nonneg (mul_nonneg hG hA)
                (mul_nonneg this.le (decayProf_nonneg (c / 2) 1 (x - y)))]
    · simp [tailK, ind_of_not_mem hy, hrhs]
  le' x y hxy := by
    have hM : 0 ≤ M := (abs_nonneg _).trans (hψ.bound 0)
    have hG := hψ.G_nonneg
    have hA := h.A_nonneg
    have hrhs : 0 ≤ (M + G) * A * Real.exp (-(c * R) / 2) * decayProf (c / 2) 2 (x - y) := by
      have := decayProf_nonneg (c / 2) 2 (x - y); positivity
    by_cases hy : y ∈ B
    · by_cases hnear : ‖x - y‖ < R
      · have h0 := hψ0 x y hy hnear
        have h1 := fderiv_eq_zero_of_near hψ0 hy hnear
        have hz : tailK' ψ B K K' x y = 0 := by
          ext v; simp [tailK', h0, h1]
        rw [hz, norm_zero]
        exact hrhs
      · have hfar : R ≤ ‖x - y‖ := not_lt.1 hnear
        unfold tailK'
        rw [ind_of_mem hy, mul_one, one_smul]
        have hc' : ‖Complex.ofRealCLM.comp (fderiv ℝ ψ x)‖ ≤ G :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
            rw [Complex.ofRealCLM_norm, one_mul]; exact hψ.grad x)
        have e3 := decayProf_tail_le h.c_pos hR (show (2 : ℝ) ≤ 3 by norm_num) hfar
        have e2 := decayProf_tail_le h.c_pos hR (show (2 : ℝ) ≤ 2 from le_rfl) hfar
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
        have hd3 := decayProf_nonneg c 3 (x - y)
        have hd2 := decayProf_nonneg c 2 (x - y)
        have hq := decayProf_nonneg (c / 2) 2 (x - y)
        have hex := (Real.exp_pos (-(c * R) / 2)).le
        calc |ψ x| * ‖K' x y‖ + ‖K x y‖ * ‖Complex.ofRealCLM.comp (fderiv ℝ ψ x)‖
            ≤ M * (A * decayProf c 3 (x - y)) + A * decayProf c 2 (x - y) * G :=
              add_le_add (mul_le_mul (hψ.bound x) (h.le' x y hxy) (norm_nonneg _) hM)
                (mul_le_mul (h.le x y) hc' (norm_nonneg _) (by positivity))
          _ ≤ M * (A * (Real.exp (-(c * R) / 2) * decayProf (c / 2) 2 (x - y))) +
                A * (Real.exp (-(c * R) / 2) * decayProf (c / 2) 2 (x - y)) * G := by
              gcongr
          _ = _ := by ring
    · have hz : tailK' ψ B K K' x y = 0 := by
        ext v; simp [tailK', ind_of_not_mem hy]
      rw [hz, norm_zero]
      exact hrhs

/-- **The cut operator is `ψ · T` on inputs vanishing off `B`.** -/
theorem tail_op_eq (h : FrozenKernel K K' A c) {ψ : E3 → ℝ} {M G : ℝ} (hψ : CutOff ψ M G)
    {B : Set E3} (hB : MeasurableSet B) {R : ℝ} (hR : 1 ≤ R)
    (hψ0 : ∀ x y, y ∈ B → ‖x - y‖ < R → ψ x = 0) {v : L2}
    (hv : ∀ᵐ y ∂(volume : Measure E3), y ∉ B → v y = 0) :
    (tail_cexp h hψ hB hR hψ0).op v = mulOp hψ.measurable hψ.bound (h.op v) := by
  have hop : h.op v = h.schurRe.op v + Complex.I • h.schurIm.op v := rfl
  refine Lp.ext ?_
  have hm : (mulOp hψ.measurable hψ.bound (h.op v) : E3 → ℂ) =ᵐ[volume]
      fun x => (ψ x : ℂ) * (h.op v) x := (memLp_mul hψ.measurable hψ.bound (h.op v)).coeFn_toLp
  rw [hop] at hm ⊢
  filter_upwards [(tail_cexp h hψ hB hR hψ0).op_ae v, hm, h.schurRe.op_ae v, h.schurIm.op_ae v,
    Lp.coeFn_add (h.schurRe.op v) (Complex.I • h.schurIm.op v),
    Lp.coeFn_smul Complex.I (h.schurIm.op v)] with x a1 a2 a3 a4 a5 a6
  rw [a1, a2, a5, Pi.add_apply, a6, Pi.smul_apply, a3, a4, smul_eq_mul]
  have key : ∀ g : E3 → E3 → ℝ,
      (∫ y, ((ψ x * ind B y * g x y : ℝ) : ℂ) * v y) =
        (ψ x : ℂ) * ∫ y, ((g x y : ℝ) : ℂ) * v y := by
    intro g
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hv] with y hy
    by_cases hyB : y ∈ B
    · rw [ind_of_mem hyB]; push_cast; ring
    · rw [hy hyB]; simp
  have hre : ∀ y, (tailK ψ B K x y).re = ψ x * ind B y * (K x y).re := fun y => by
    simp [tailK]
  have him : ∀ y, (tailK ψ B K x y).im = ψ x * ind B y * (K x y).im := fun y => by
    simp [tailK]
  simp only [hre, him]
  rw [key (fun x y => (K x y).re), key (fun x y => (K x y).im)]
  ring

/-- The constant of the tail bound: `h1Const (c/2) ((M + G) A)`. -/
def tailConst (c M G A : ℝ) : ℝ := h1Const (c / 2) ((M + G) * A)

theorem h1Const_mul (c B e : ℝ) : h1Const c (B * e) = h1Const c B * e ^ 2 := by
  unfold h1Const; ring

/-- **N4, one kernel**: `‖ψ · T v‖²_{H¹} ≤ tailConst c M G A · e^{-cR} · ‖v‖²` for a frozen kernel
of rate `c`, an input `v` vanishing off `B`, and a cut-off vanishing on the `R`-neighbourhood
of `B` (`R ≥ 1`). -/
theorem h1_tail_le (h : FrozenKernel K K' A c) {ψ : E3 → ℝ} {M G : ℝ} (hψ : CutOff ψ M G)
    {B : Set E3} (hB : MeasurableSet B) {R : ℝ} (hR : 1 ≤ R)
    (hψ0 : ∀ x y, y ∈ B → ‖x - y‖ < R → ψ x = 0) {v : L2}
    (hv : ∀ᵐ y ∂(volume : Measure E3), y ∉ B → v y = 0) :
    WInt (halfWeight 1) (𝓕₂ (mulOp hψ.measurable hψ.bound (h.op v))) ∧
      wSq (halfWeight 1) (𝓕₂ (mulOp hψ.measurable hψ.bound (h.op v))) ≤
        tailConst c M G A * Real.exp (-(c * R)) * ‖v‖ ^ 2 := by
  have ht := tail_cexp h hψ hB hR hψ0
  rw [← tail_op_eq h hψ hB hR hψ0 hv]
  obtain ⟨h1, h2⟩ := MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.cexp_h1_bound ht v
  refine ⟨h1, h2.trans_eq ?_⟩
  have he : Real.exp (-(c * R) / 2) ^ 2 = Real.exp (-(c * R)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have : (2 * (4 * π / (c / 2) ^ 2) * ((M + G) * A * Real.exp (-(c * R) / 2))) ^ 2 +
      3 * (2 * (4 * π / (c / 2)) * ((M + G) * A * Real.exp (-(c * R) / 2))) ^ 2 / 4 =
      h1Const (c / 2) ((M + G) * A * Real.exp (-(c * R) / 2)) := rfl
  rw [this, h1Const_mul, he, tailConst]

/-- Weak-derivative pairing bound for a finite sum of `CExpKernel` operators with common
constants: `‖⟪∂_j ψ, Σ_k T_k v_k⟫‖ ≤ 2 (4π/c) A (Σ_k ‖v_k‖) ‖ψ‖`. -/
theorem sum_cexp_weak {ι : Type*} (s : Finset ι) {Kf : ι → E3 → E3 → ℂ}
    {Kf' : ι → E3 → E3 → (E3 →L[ℝ] ℂ)} {A c : ℝ}
    (h : ∀ k, CExpKernel (Kf k) (Kf' k) A c) (v : ι → L2) (j : Fin 3) (ψ : 𝓢(E3, ℂ)) :
    ‖⟪(∂_{ej j} ψ).toLp 2, ∑ k ∈ s, (h k).op (v k)⟫‖ ≤
      2 * (4 * π / c) * A * (∑ k ∈ s, ‖v k‖) * ‖ψ.toLp 2‖ := by
  rw [inner_sum]
  refine (norm_sum_le _ _).trans ?_
  have hej : ‖ej j‖ = 1 := by simp [ej]
  refine (Finset.sum_le_sum fun k _ => (h k).weak_bound (ej j) (v k) ψ).trans_eq ?_
  rw [hej, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- `L²` bound for a finite sum of `CExpKernel` operators with common constants. -/
theorem sum_cexp_norm {ι : Type*} (s : Finset ι) {Kf : ι → E3 → E3 → ℂ}
    {Kf' : ι → E3 → E3 → (E3 →L[ℝ] ℂ)} {A c : ℝ}
    (h : ∀ k, CExpKernel (Kf k) (Kf' k) A c) (v : ι → L2) :
    ‖∑ k ∈ s, (h k).op (v k)‖ ≤ 2 * (4 * π / c ^ 2) * A * (∑ k ∈ s, ‖v k‖) :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => (h k).norm_op_le (v k)).trans_eq (by
    rw [Finset.mul_sum]))

/-- Scalar step of `h1_sum_cexp`: `‖g‖² + 3 (2 (4π/c) A S)² / 4 ≤ h1Const c A · S²` when
`‖g‖ ≤ 2 (4π/c²) A S`. -/
theorem h1_sum_scalar {c A S n : ℝ} (hn : 0 ≤ n) (h0 : n ≤ 2 * (4 * π / c ^ 2) * A * S) :
    n ^ 2 + 3 * (2 * (4 * π / c) * A * S) ^ 2 / 4 ≤ h1Const c A * S ^ 2 := by
  have h0' : n ^ 2 ≤ (2 * (4 * π / c ^ 2) * A * S) ^ 2 := pow_le_pow_left₀ hn h0 2
  unfold h1Const
  nlinarith

/-- `H¹` bound for a finite sum of `CExpKernel` operators with common constants:
`wSq (Σ_k T_k v_k) ≤ h1Const c A · (Σ_k ‖v_k‖)²`. -/
theorem h1_sum_cexp {ι : Type*} (s : Finset ι) {Kf : ι → E3 → E3 → ℂ}
    {Kf' : ι → E3 → E3 → (E3 →L[ℝ] ℂ)} {A c : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (h : ∀ k, CExpKernel (Kf k) (Kf' k) A c) (v : ι → L2) :
    WInt (halfWeight 1) (𝓕₂ (∑ k ∈ s, (h k).op (v k))) ∧
      wSq (halfWeight 1) (𝓕₂ (∑ k ∈ s, (h k).op (v k))) ≤ h1Const c A * (∑ k ∈ s, ‖v k‖) ^ 2 := by
  have hS0 : 0 ≤ ∑ k ∈ s, ‖v k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hC1 : 0 ≤ 2 * (4 * π / c) * A * (∑ k ∈ s, ‖v k‖) := by positivity
  have hW := wSq_le_of_weak zero_le_one (∑ k ∈ s, (h k).op (v k))
    (C := fun _ => 2 * (4 * π / c) * A * (∑ k ∈ s, ‖v k‖)) (fun _ => hC1)
    (sum_cexp_weak s h v)
  refine ⟨hW.1, hW.2.trans ?_⟩
  have hsc := h1_sum_scalar (norm_nonneg _) (sum_cexp_norm s h v)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul]
  linarith

/-- **N4 for the frozen `A_F` (normal + gauge), uniform over the bends**: for a cut-off `ψ`
(`|ψ| ≤ M`, `|∇ψ| ≤ G`) vanishing on the `R`-neighbourhood of `B` (`R ≥ 1`) and inputs `v_j`
vanishing off `B`, every component satisfies
`‖ψ (A_F v)_i‖²_{H¹} ≤ C (M + G)² e^{-FR/4} Σ_j ‖v_j‖²`, one `C` for all bends, `ψ`, `B`, `R`.
In the norm this is `√C (M + G) e^{-FR/8} ‖v‖`, the `C e^{-cFR}` of N4 with `c = 1/8`. -/
theorem fullOp_tail_le {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) (hS : 0 < S) {χ : ℝ → ℝ} (hχ : Continuous χ) :
    ∃ C > 0, ∀ (a₁ a₂ b : ℝ)
      (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
      {ψ : E3 → ℝ} {M G : ℝ} (hψ : CutOff ψ M G) {B : Set E3} (_hB : MeasurableSet B) {R : ℝ}
      (_hR : 1 ≤ R) (_hψ0 : ∀ x y, y ∈ B → ‖x - y‖ < R → ψ x = 0) (v : Fin 6 → L2)
      (_hv : ∀ j, ∀ᵐ y ∂(volume : Measure E3), y ∉ B → v j y = 0) (i : Fin 6),
      WInt (halfWeight 1)
          (𝓕₂ (mulOp hψ.measurable hψ.bound (fullOpL2 hF hκmin hS hbend hχ v i))) ∧
        wSq (halfWeight 1)
            (𝓕₂ (mulOp hψ.measurable hψ.bound (fullOpL2 hF hκmin hS hbend hχ v i))) ≤
          C * (M + G) ^ 2 * Real.exp (-(F / 4 * R)) * l2SqL2 v := by
  obtain ⟨AN, hAN, hNf⟩ := frozenKernel_frozenNormal hF hκmin hκle hS hχ
  set Am := max AN (gaugeA F κ_max) with hAm_def
  have hAm : 0 < Am := lt_max_of_lt_left hAN
  refine ⟨24 * h1Const (F / 4 / 2) Am, ?_,
    fun a₁ a₂ b hbend ψ M G hψ B hB R hR hψ0 v hv i => ?_⟩
  · unfold h1Const; have := pi_pos; positivity
  have hN : ∀ j, FrozenKernel (frozenK2 F a₁ a₂ b S χ i j) (frozenK2' F a₁ a₂ b S χ i j)
      Am (F / 4) :=
    fun j => frozenKernel_mono (hNf a₁ a₂ b hbend i j) (le_max_left _ _)
  have hG : ∀ j, FrozenKernel (fun x y => gaugeKerMat F a₁ a₂ b i j (x - y))
      (fun x y => fderiv ℝ (gaugeKerMat F a₁ a₂ b i j) (x - y)) Am (F / 4) :=
    fun j => frozenKernel_mono (frozenKernel_gaugeKerMat_unif hF hκmin hbend i j)
      (le_max_right _ _)
  let Kf : Fin 6 ⊕ Fin 6 → E3 → E3 → ℂ :=
    Sum.elim (fun j => tailK ψ B (frozenK2 F a₁ a₂ b S χ i j))
      (fun j => tailK ψ B (fun x y => gaugeKerMat F a₁ a₂ b i j (x - y)))
  let Kf' : Fin 6 ⊕ Fin 6 → E3 → E3 → (E3 →L[ℝ] ℂ) :=
    Sum.elim (fun j => tailK' ψ B (frozenK2 F a₁ a₂ b S χ i j) (frozenK2' F a₁ a₂ b S χ i j))
      (fun j => tailK' ψ B (fun x y => gaugeKerMat F a₁ a₂ b i j (x - y))
        (fun x y => fderiv ℝ (gaugeKerMat F a₁ a₂ b i j) (x - y)))
  have ht : ∀ k, CExpKernel (Kf k) (Kf' k) ((M + G) * Am * Real.exp (-(F / 4 * R) / 2))
      (F / 4 / 2) := by
    rintro (j | j)
    · exact tail_cexp (hN j) hψ hB hR hψ0
    · exact tail_cexp (hG j) hψ hB hR hψ0
  let w : Fin 6 ⊕ Fin 6 → L2 := Sum.elim v v
  have hid : mulOp hψ.measurable hψ.bound (fullOpL2 hF hκmin hS hbend hχ v i) =
      ∑ k, (ht k).op (w k) := by
    rw [Fintype.sum_sum_type]
    unfold fullOpL2 normalOpL2
    rw [map_add, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← frozenKernel_op_eq_entryOp hF hκmin hS hbend hχ i j (hN j) (fun _ _ => rfl)]
      exact (tail_op_eq (hN j) hψ hB hR hψ0 (hv j)).symm
    · refine Finset.sum_congr rfl fun j _ => ?_
      have e : gaugeOp hF a₁ a₂ b i j (v j) = (hG j).op (v j) :=
        frozenKernel_op_congr (frozenKernel_gaugeKerMat hF a₁ a₂ b i j) (hG j)
          (fun _ _ => rfl) (v j)
      rw [e]
      exact (tail_op_eq (hG j) hψ hB hR hψ0 (hv j)).symm
  obtain ⟨h1, h2⟩ := h1_sum_cexp Finset.univ (by positivity : (0 : ℝ) < F / 4 / 2)
    (by have := (ht (Sum.inl 0)).A_nonneg; exact this) ht w
  rw [hid]
  refine ⟨h1, h2.trans ?_⟩
  have hsw : ∑ k, ‖w k‖ = 2 * ∑ j, ‖v j‖ := by
    rw [Fintype.sum_sum_type]; simp only [w, Sum.elim_inl, Sum.elim_inr]; ring
  have hcs : (∑ j, ‖v j‖) ^ 2 ≤ 6 * l2SqL2 v := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin 6 => ‖v j‖)
    simpa [l2SqL2] using this
  have he : Real.exp (-(F / 4 * R) / 2) ^ 2 = Real.exp (-(F / 4 * R)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hc : h1Const (F / 4 / 2) ((M + G) * Am * Real.exp (-(F / 4 * R) / 2)) =
      h1Const (F / 4 / 2) Am * (M + G) ^ 2 * Real.exp (-(F / 4 * R)) := by
    rw [← he]; unfold h1Const; ring
  have hH : 0 ≤ h1Const (F / 4 / 2) Am * (M + G) ^ 2 * Real.exp (-(F / 4 * R)) := by
    unfold h1Const; positivity
  rw [hc, hsw]
  calc h1Const (F / 4 / 2) Am * (M + G) ^ 2 * Real.exp (-(F / 4 * R)) * (2 * ∑ j, ‖v j‖) ^ 2
      = h1Const (F / 4 / 2) Am * (M + G) ^ 2 * Real.exp (-(F / 4 * R)) * 4 *
          (∑ j, ‖v j‖) ^ 2 := by ring
    _ ≤ h1Const (F / 4 / 2) Am * (M + G) ^ 2 * Real.exp (-(F / 4 * R)) * 4 * (6 * l2SqL2 v) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = _ := by ring

/-! ### Per-pair form (interface v6, REVIEW_1704 Q3)

For a far pair `(i, k)`, the frozen kernel of box `i` (its own chart `X = 1/x`, a convolution) cut
to output `φ_i` and input box `k` is `tailK (φ_i) (B_k) K`. If the chart-`i` distance between
`supp φ_i` and `B_k` is at least `d ≥ 1` (for the `1/x` chart, `d = θ · dsc(i, k)`), the pair
kernel is a `CExpKernel` with constant `(M + G) A e^{-c d/2}` (`tail_cexp`). `pair_bounds` gives
the two pair-operator bounds of 4f-B2's `far_h1_sum` (`hT0`, `hT1`) at rate `c/2` in `d`;
`pair_bounds_comp` composes them with a transport / Jacobian operator `U` bounded by `b e^{p d}`
(box `k`'s own chart → box `i`'s), giving rate `c/2 - p`. -/

/-- **The two pair bounds** of `far_h1_sum`, with the prefactor `e^{-(c/2) d}`:
`‖T w‖ ≤ a₀ e^{-(c/2)d}‖w‖` and `|⟨∂ₘψ, T w⟩| ≤ a₁ e^{-(c/2)d}‖w‖‖ψ‖` for the cut operator
`T = (tail_cexp …).op`, `a₀ = 2(4π/(c/2)²)(M + G)A`, `a₁ = 2(4π/(c/2))(M + G)A`. -/
theorem pair_bounds (h : FrozenKernel K K' A c) {ψ : E3 → ℝ} {M G : ℝ} (hψ : CutOff ψ M G)
    {B : Set E3} (hB : MeasurableSet B) {d : ℝ} (hd : 1 ≤ d)
    (hψ0 : ∀ x y, y ∈ B → ‖x - y‖ < d → ψ x = 0) :
    (∀ w : L2, ‖(tail_cexp h hψ hB hd hψ0).op w‖ ≤
        (2 * (4 * π / (c / 2) ^ 2) * ((M + G) * A)) * Real.exp (-(c / 2) * d) * ‖w‖) ∧
      ∀ (m : Fin 3) (w : L2) (φ : 𝓢(E3, ℂ)),
        ‖⟪(∂_{ej m} φ).toLp 2, (tail_cexp h hψ hB hd hψ0).op w⟫‖ ≤
          (2 * (4 * π / (c / 2)) * ((M + G) * A)) * Real.exp (-(c / 2) * d) * ‖w‖ *
            ‖φ.toLp 2‖ := by
  have he : Real.exp (-(c * d) / 2) = Real.exp (-(c / 2) * d) := by congr 1; ring
  refine ⟨fun w => ?_, fun m w φ => ?_⟩
  · refine ((tail_cexp h hψ hB hd hψ0).norm_op_le w).trans_eq ?_
    rw [he]; ring
  · refine ((tail_cexp h hψ hB hd hψ0).weak_bound (ej m) w φ).trans_eq ?_
    rw [he, show ‖ej m‖ = 1 by simp [ej]]; ring

/-- **Pair bounds through a transport operator**: if `T` has the two pair bounds with prefactor
`e^{-κ d}` and `U` (box `k`'s chart → box `i`'s, Jacobian and weight ratio included) has
`‖U w‖ ≤ b e^{p d}‖w‖`, then `T ∘ U` has them with constants `a₀ b`, `a₁ b` and rate `κ - p`. -/
theorem pair_bounds_comp {T U : L2 →L[ℂ] L2} {a₀ a₁ b κ p d : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hT0 : ∀ w : L2, ‖T w‖ ≤ a₀ * Real.exp (-κ * d) * ‖w‖)
    (hT1 : ∀ (m : Fin 3) (w : L2) (φ : 𝓢(E3, ℂ)),
      ‖⟪(∂_{ej m} φ).toLp 2, T w⟫‖ ≤ a₁ * Real.exp (-κ * d) * ‖w‖ * ‖φ.toLp 2‖)
    (hU : ∀ w : L2, ‖U w‖ ≤ b * Real.exp (p * d) * ‖w‖) :
    (∀ w : L2, ‖T (U w)‖ ≤ (a₀ * b) * Real.exp (-(κ - p) * d) * ‖w‖) ∧
      ∀ (m : Fin 3) (w : L2) (φ : 𝓢(E3, ℂ)),
        ‖⟪(∂_{ej m} φ).toLp 2, T (U w)⟫‖ ≤
          (a₁ * b) * Real.exp (-(κ - p) * d) * ‖w‖ * ‖φ.toLp 2‖ := by
  have he : Real.exp (-κ * d) * Real.exp (p * d) = Real.exp (-(κ - p) * d) := by
    rw [← Real.exp_add]; congr 1; ring
  have hE := (Real.exp_pos (-κ * d)).le
  refine ⟨fun w => ?_, fun m w φ => ?_⟩
  · calc ‖T (U w)‖ ≤ a₀ * Real.exp (-κ * d) * ‖U w‖ := hT0 (U w)
      _ ≤ a₀ * Real.exp (-κ * d) * (b * Real.exp (p * d) * ‖w‖) :=
          mul_le_mul_of_nonneg_left (hU w) (by positivity)
      _ = (a₀ * b) * Real.exp (-(κ - p) * d) * ‖w‖ := by rw [← he]; ring
  · have hφ := norm_nonneg (φ.toLp 2 (volume : Measure E3))
    calc ‖⟪(∂_{ej m} φ).toLp 2, T (U w)⟫‖ ≤ a₁ * Real.exp (-κ * d) * ‖U w‖ * ‖φ.toLp 2‖ :=
          hT1 m (U w) φ
      _ ≤ a₁ * Real.exp (-κ * d) * (b * Real.exp (p * d) * ‖w‖) * ‖φ.toLp 2‖ := by
          gcongr; exact hU w
      _ = (a₁ * b) * Real.exp (-(κ - p) * d) * ‖w‖ * ‖φ.toLp 2‖ := by rw [← he]; ring

/-- **The chart separation from a pair distance**: if on `supp ψ × B` the chart distance is at
least `θ · D` (the `1/x` chart: `D = dsc(i, k)`, `θ` the band constant) and `θ D ≥ 1`, then `ψ`
vanishes within distance `θ D` of `B`, the hypothesis of `tail_cexp` / `pair_bounds` with
`d = θ D`; the prefactor `e^{-(c/2) θ D}` is `e^{-κ dsc(i, k)}` with `κ = cθ/2`. -/
theorem vanish_of_sep {ψ : E3 → ℝ} {B : Set E3} {θ D : ℝ}
    (hsep : ∀ x y, y ∈ B → ψ x ≠ 0 → θ * D ≤ ‖x - y‖) :
    ∀ x y, y ∈ B → ‖x - y‖ < θ * D → ψ x = 0 := fun x y hy hlt =>
  by_contra fun hψ => absurd (hsep x y hy hψ) (not_le.2 hlt)

end Tail

end MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D

end
