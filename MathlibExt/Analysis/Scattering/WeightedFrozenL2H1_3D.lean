/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.WeightedFrozenLambda3D
public import MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D
public import MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D
public import MathlibExt.Analysis.Scattering.WeightedKernelBounds3D

/-!
# From a kernel symbol bound to `L² → H¹` (nonlinear rigidity W3c-4)

W3c-3a (`WeightedFrozenLambda3D.norm_lamSym_le`) bounds the symbol of the launch-speed-weighted
frozen kernel by `C ε / ⟨ζ⟩`. This file turns a symbol bound into the operator bound, for ANY
integrable real convolution kernel, and instantiates it for `lamKernel`.

## Main results

* `fourier_conv`: for an integrable real kernel `k` and a Schwartz `w`,
  `𝓕(x ↦ ∫ k(Δ) w(x + Δ) dΔ)(ν) = kSym k ν · 𝓕 w (ν)`, `kSym k ν = ∫ k(Δ) e^{2πi⟨Δ, ν⟩} dΔ`.
* `kernelEntry_l2_h1` (abstract): if `‖kSym k ν‖ ≤ B / ⟨2πν⟩_F` for every `ν`, the operator
  `T u = ∫ k(y - x) u(y) dy` has `‖T u‖ ≤ ‖k‖₁ ‖u‖` and the weak bound
  `‖⟪∂ᵥψ, T u⟫‖ ≤ B ‖v‖ ‖u‖ ‖ψ‖` against Schwartz `ψ`; `kernelEntry_h1`: hence
  `∫ (1 + π²|ξ|²) |𝓕(T u)|² ≤ ‖T u‖² + 3 B² ‖u‖² / 4`.
* `lamEntry_l2_h1`, `lamEntry_h1`: the instance `k = lamKernel h i j`, with `B = C ε`, `C`
  uniform over bends, entries and weights (`|h|, |∂_λ h| ≤ ε (1 + λ²)^p`, W5b-4's form; `h`
  bounded, continuous and even).
* Column weights as a PARAMETER (planner RULINGS 32, 37, 38: the `u₂` weight may change):
  `fourier_matOp` (the `6 × 6` convolution operator acts on `𝓕 u` by its symbol matrix) and
  `integral_weighted_le_of_symbol`: ANY pointwise form bound `⟨ζ⟩ ‖Σ_j σ_ij(ν) a_j‖ ≤ B N(ν, a)`
  integrates to `∫ ⟨ζ⟩² |𝓕(T u)_i|² ≤ B² ∫ N(ν, 𝓕u(ν))²`. Nothing here fixes `N`.
* `multiplier_l2_h1` (RULING 38 (b), column 0 of the `s · m₁` remainder): a multiplier with
  `|g| ≤ ε ‖x - y‖`, `‖D_x g‖ ≤ ε G` on a frozen-type kernel gives an operator with
  `‖T u‖ ≤ O(ε) ‖u‖` and the weak `H¹` bound `O(ε)`, through W3c-1's `multiplier_cexpKernel` and
  rung 4c's `CExpKernel` bounds. The instance hypotheses for `g = s · m₁` (the chain rule
  launch → `Δ` with its `(1 + |u|)` factor absorbed by the `u`-Gaussian, `HANDOFF_W3C3.md`) are
  NOT discharged here. Columns 1-2 wait for the F1 verdicts (RULING 38).

The route and the five Schur helpers (`entrySchur` … `weak_entry_le`) follow
`SCAT2bWiring3D.frozenEntry_l2_h1` (atlas-lean #1708, branch `claude/project-thread-mc14me`, not
merged here). The helpers are restated verbatim under this namespace; deduplicate when both land.

Credit: method of Stefanov–Uhlmann–Vasy, Ann. of Math. 194 (2021). No novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.WeightedFrozenL2H1_3D

open Real MeasureTheory Set Filter FourierTransform
open scoped Topology SchwartzMap
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D
open MathlibExt.Analysis.Scattering.WeightedFrozenLambda3D
open MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D (SchurKernel formFun)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (norm_sq_L2)
open scoped ComplexInnerProductSpace ComplexConjugate
open SchwartzMap LineDeriv

/-! ## The symbol of a convolution kernel -/

/-- The symbol `∫ k(Δ) e^{2πi⟨Δ, ν⟩} dΔ` of a real kernel (the sign of `fourier_lamKernel`). -/
def kSym (k : E3 → ℝ) (ν : E3) : ℂ :=
  ∫ Δ : E3, ((k Δ : ℝ) : ℂ) * (Real.fourierChar (inner ℝ Δ ν) : ℂ)

/-- The frozen weight `⟨2πν⟩_F = √(F² + |2πν|²)`. -/
def zW (F : ℝ) (ν : E3) : ℝ :=
  Real.sqrt (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 + (2 * Real.pi * ν 1) ^ 2 +
    (2 * Real.pi * ν 2) ^ 2)

theorem zW_neg (F : ℝ) (ν : E3) : zW F (-ν) = zW F ν := by
  simp [zW, mul_neg]

theorem zW_pos {F : ℝ} (hF : 0 < F) (ν : E3) : 0 < zW F ν :=
  Real.sqrt_pos.2 (by positivity)

theorem two_pi_norm_le_zW (F : ℝ) (ν : E3) : 2 * π * ‖ν‖ ≤ zW F ν := by
  apply Real.le_sqrt_of_sq_le
  rw [EuclideanSpace.norm_eq, mul_pow, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg F]

/-- The reflected kernel has the reflected symbol. -/
theorem kSym_neg (k : E3 → ℝ) (ν : E3) : kSym (fun z => k (-z)) ν = kSym k (-ν) := by
  unfold kSym
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun Δ => ?_)
  simp [inner_neg_left, inner_neg_right]

/-- **The Fourier transform of a convolution with an integrable kernel.** -/
theorem fourier_conv {k : E3 → ℝ} (hk : Integrable k) (w : 𝓢(E3, ℂ)) (ν : E3) :
    𝓕 (fun x : E3 => ∫ Δ : E3, ((k Δ : ℝ) : ℂ) * w (x + Δ)) ν = kSym k ν * 𝓕 (w : E3 → ℂ) ν := by
  have hKc : Integrable (fun Δ : E3 => ((k Δ : ℝ) : ℂ)) := hk.ofReal
  have hbase : Integrable (fun q : E3 × E3 => ((k q.2 : ℝ) : ℂ) * w q.1) :=
    w.integrable.mul_prod hKc |>.congr (.of_forall fun _ => mul_comm _ _)
  have hmp : MeasurePreserving (fun p : E3 × E3 => (p.1 + p.2, p.2)) volume volume := by
    simpa only [Measure.volume_eq_prod] using
      measurePreserving_add_prod (volume : Measure E3) (volume : Measure E3)
  have hprod : Integrable (fun p : E3 × E3 => ((k p.2 : ℝ) : ℂ) * w (p.1 + p.2)) :=
    hmp.integrable_comp_of_integrable hbase
  have hchar_c : Continuous (fun p : E3 × E3 => Real.fourierChar (-inner ℝ p.1 ν)) :=
    Real.continuous_fourierChar.comp
      (continuous_inner.comp (continuous_fst.prodMk continuous_const)).neg
  have hprod_f : Integrable (fun p : E3 × E3 =>
      Real.fourierChar (-inner ℝ p.1 ν) • (((k p.2 : ℝ) : ℂ) * w (p.1 + p.2))) := by
    refine hprod.mono (hchar_c.aestronglyMeasurable.smul hprod.aestronglyMeasurable)
      (.of_forall fun p => ?_)
    rw [Circle.norm_smul]
  rw [Real.fourier_eq]
  have hpull : ∫ x : E3, Real.fourierChar (-inner ℝ x ν) •
      (∫ Δ : E3, ((k Δ : ℝ) : ℂ) * w (x + Δ)) =
      ∫ x : E3, ∫ Δ : E3, Real.fourierChar (-inner ℝ x ν) • (((k Δ : ℝ) : ℂ) * w (x + Δ)) := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Circle.smul_def, smul_eq_mul, integral_const_mul]
  rw [hpull, integral_integral_swap hprod_f]
  have hinner : ∀ Δ : E3,
      ∫ x : E3, Real.fourierChar (-inner ℝ x ν) • (((k Δ : ℝ) : ℂ) * w (x + Δ)) =
      (((k Δ : ℝ) : ℂ) * (Real.fourierChar (inner ℝ Δ ν) : ℂ)) * 𝓕 (w : E3 → ℂ) ν := by
    intro Δ
    have hshift := integral_add_right_eq_self (μ := (volume : Measure E3)) (fun y : E3 =>
      Real.fourierChar (-inner ℝ (y - Δ) ν) • (((k Δ : ℝ) : ℂ) * w y)) Δ
    simp only [add_sub_cancel_right] at hshift
    rw [hshift, Real.fourier_eq (w : E3 → ℂ) ν, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have hlin : -inner ℝ (y - Δ) ν = inner ℝ Δ ν + (-inner ℝ y ν) := by
      rw [inner_sub_left]; ring
    simp only [Circle.smul_def, smul_eq_mul, hlin, AddChar.map_add_eq_mul, Circle.coe_mul]
    ring
  simp_rw [hinner]
  rw [integral_mul_const]
  rfl

/-! ## Schur helpers (verbatim from `SCAT2bWiring3D`, #1708) -/

section Entry

variable {k : E3 → ℝ}

/-- The entry operator `u ↦ ∫ k(y - x) u(y) dy` as a Schur kernel. -/
theorem entrySchur (hm : Measurable k) (hk : Integrable fun z => k (-z)) :
    SchurKernel (fun x y => k (y - x)) (fun z => |k (-z)|) where
  meas := hm.comp (measurable_snd.sub measurable_fst)
  int := hk.abs
  le x y := by rw [neg_sub]

/-- Its transpose `w ↦ ∫ k(x - y) w(y) dy`. -/
theorem entrySchurT (hm : Measurable k) (hk : Integrable k) :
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

/-! ## The abstract bound -/

/-- **W3c-4, abstract.** An integrable, measurable real kernel whose symbol obeys
`‖kSym k ν‖ ≤ B / ⟨2πν⟩_F` gives an operator `T u = ∫ k(y - x) u(y) dy` bounded on `L²` (Schur)
with the weak `H¹` bound `‖⟪∂ᵥψ, T u⟫‖ ≤ B ‖v‖ ‖u‖ ‖ψ‖`. -/
theorem kernelEntry_l2_h1 {F B : ℝ} (hF : 0 < F) (hB : 0 ≤ B) (hm : Measurable k)
    (hk : Integrable k) (hsym : ∀ ν : E3, ‖kSym k ν‖ ≤ B / zW F ν) :
    let hT := entrySchur hm hk.comp_neg
    (∀ u : Lp (α := E3) ℂ 2, ‖hT.op u‖ ≤ (∫ z, |k (-z)|) * ‖u‖) ∧
      ∀ (u : Lp (α := E3) ℂ 2) (v : E3) (ψ : 𝓢(E3, ℂ)),
        ‖⟪(∂_{v} ψ).toLp 2, hT.op u⟫‖ ≤ B * ‖v‖ * ‖u‖ * ‖ψ.toLp 2‖ := by
  refine ⟨fun u => SchurKernel.norm_op_le _ u, fun u v ψ => ?_⟩
  have hk' : Integrable fun z => k (-z) := hk.comp_neg
  set w' : 𝓢(E3, ℂ) := ∂_{v} ψ
  set H : E3 → ℂ := fun x => ∫ Δ, ((k (-Δ) : ℝ) : ℂ) * w' (x + Δ)
  have hHae : (entrySchurT hm hk).op (w'.toLp 2) =ᵐ[volume] H := entryT_op_ae hm hk w'
  have hH2 : MemLp H 2 := (Lp.memLp _).ae_eq hHae
  have hH1 : Integrable H := by
    have hKc : Integrable (fun Δ : E3 => ((k (-Δ) : ℝ) : ℂ)) := hk'.ofReal
    have hbase : Integrable (fun q : E3 × E3 => ((k (-q.2) : ℝ) : ℂ) * w' q.1) :=
      w'.integrable.mul_prod hKc |>.congr (.of_forall fun _ => mul_comm _ _)
    have hmp : MeasurePreserving (fun p : E3 × E3 => (p.1 + p.2, p.2)) volume volume := by
      simpa only [Measure.volume_eq_prod] using
        measurePreserving_add_prod (volume : Measure E3) (volume : Measure E3)
    exact (hmp.integrable_comp_of_integrable hbase).integral_prod_left
  have hFH : ∀ ν : E3, 𝓕 H ν = kSym k (-ν) * 𝓕 (w' : E3 → ℂ) ν := by
    intro ν
    rw [← kSym_neg]
    exact fourier_conv hk' w' ν
  have hFw : ∀ ν : E3, 𝓕 (w' : E3 → ℂ) ν =
      (2 * π * Complex.I) * ((inner ℝ ν v : ℝ) : ℂ) * 𝓕 (ψ : E3 → ℂ) ν := by
    intro ν
    have := congrArg (fun f : 𝓢(E3, ℂ) => f ν) (SchwartzMap.fourier_lineDerivOp_eq ψ v)
    have hg : (fun x : E3 => inner ℝ x v).HasTemperateGrowth :=
      ((innerSL ℝ).flip v).hasTemperateGrowth
    simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg] at this
    rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe, this]
    simp [smul_eq_mul, Complex.real_smul]; ring
  have hpt : ∀ ν : E3, ‖𝓕 H ν‖ ^ 2 ≤ (B * ‖v‖) ^ 2 * ‖𝓕 (ψ : E3 → ℂ) ν‖ ^ 2 := by
    intro ν
    set Z := zW F ν
    have hZ : 2 * π * ‖ν‖ ≤ Z := two_pi_norm_le_zW F ν
    have hZp : 0 < Z := zW_pos hF ν
    have hMle : ‖kSym k (-ν)‖ ≤ B / Z := by
      have := hsym (-ν); rwa [zW_neg] at this
    have hin : |inner ℝ ν v| ≤ ‖ν‖ * ‖v‖ := abs_real_inner_le_norm ν v
    have key : ‖𝓕 H ν‖ ≤ B * ‖v‖ * ‖𝓕 (ψ : E3 → ℂ) ν‖ := by
      rw [hFH, hFw, norm_mul, norm_mul, norm_mul]
      simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_ofNat, abs_of_pos pi_pos]
      calc _ = ‖kSym k (-ν)‖ * (2 * π * |inner ℝ ν v|) * ‖𝓕 (ψ : E3 → ℂ) ν‖ := by ring
        _ ≤ (B / Z) * (2 * π * (‖ν‖ * ‖v‖)) * ‖𝓕 (ψ : E3 → ℂ) ν‖ := by gcongr
        _ = B * ‖v‖ * ((2 * π * ‖ν‖) / Z) * ‖𝓕 (ψ : E3 → ℂ) ν‖ := by ring
        _ ≤ B * ‖v‖ * 1 * ‖𝓕 (ψ : E3 → ℂ) ν‖ := by
            gcongr
            exact (div_le_one hZp).2 hZ
        _ = _ := by ring
    have := pow_le_pow_left₀ (norm_nonneg _) key 2
    rw [mul_pow] at this
    exact this
  have hψ2 : Integrable fun ν => ‖𝓕 (ψ : E3 → ℂ) ν‖ ^ 2 := by
    have := ((𝓕 ψ).memLp 2 (μ := volume)).integrable_norm_pow two_ne_zero
    simpa [SchwartzMap.fourier_coe] using this
  have hB2 : ∫ x, ‖H x‖ ^ 2 ≤ (B * ‖v‖ * ‖ψ.toLp 2‖) ^ 2 := by
    rw [← FourierPlancherelL1L2.integral_norm_sq_fourier_eq hH1 hH2]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
      (hψ2.const_mul _) (Eventually.of_forall hpt)).trans_eq ?_
    rw [integral_const_mul, FourierPlancherelL1L2.integral_norm_sq_fourier_eq ψ.integrable
      (ψ.memLp 2), mul_pow (B * ‖v‖) ‖ψ.toLp 2 (volume : Measure E3)‖ 2,
      norm_sq_L2 (ψ.toLp 2 (volume : Measure E3))]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ψ.coeFn_toLp 2 volume] with x hx
    rw [hx]
  have key := weak_entry_le hm hk' hk u v ψ (by positivity) hB2
  refine key.trans_eq ?_
  ring

open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (wSq WInt halfWeight) in
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D (wSq_le_of_weak ej) in
/-- **W3c-4, abstract, `H¹` form**: `∫ (1 + π²|ξ|²) |𝓕(T u)|² ≤ ‖T u‖² + 3 B² ‖u‖² / 4`. -/
theorem kernelEntry_h1 {F B : ℝ} (hF : 0 < F) (hB : 0 ≤ B) (hm : Measurable k)
    (hk : Integrable k) (hsym : ∀ ν : E3, ‖kSym k ν‖ ≤ B / zW F ν) (u : Lp (α := E3) ℂ 2) :
    let hT := entrySchur hm hk.comp_neg
    WInt (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (hT.op u)) ∧
      wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (hT.op u)) ≤
        ‖hT.op u‖ ^ 2 + 3 * (B * ‖u‖) ^ 2 / 4 := by
  have hw := (kernelEntry_l2_h1 hF hB hm hk hsym).2 u
  have := wSq_le_of_weak (lam := 1) zero_le_one (_ : Lp (α := E3) ℂ 2)
    (C := fun _ => B * ‖u‖) (fun _ => by positivity) (fun l ψ => by
      have := hw (ej l) ψ
      rwa [show ‖ej l‖ = 1 by simp [ej], mul_one] at this)
  refine ⟨this.1, this.2.trans_eq ?_⟩
  simp

end Entry

/-! ## The instance: the launch-speed-weighted frozen kernel -/

/-- `lamKernel` is measurable for a continuous weight. -/
theorem measurable_lamKernel {F κ_min a₁ a₂ b S : ℝ} (hκmin : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    {χ : ℝ → ℝ} (hχ : Continuous χ) {h : ℝ → ℝ → ℝ → ℝ}
    (hhc : Continuous fun p : ℝ × ℝ × ℝ => h p.1 p.2.1 p.2.2) (i j : Fin 6) :
    Measurable (lamKernel F a₁ a₂ b S χ h i j) :=
  (measurable_lamFactor hhc).mul (frozenNormalKernel_measurable hκmin hbend hχ i j)

/-- **The symbol bound of `lamKernel` in `kSym` form** (`fourier_lamKernel` +
`norm_lamSym_le_pow`). The weight is bounded (`|h| ≤ Mh`, used only for integrability) and small
in W5b-4's polynomial form `|h|, |∂_λ h| ≤ ε (1 + λ²)^p`. -/
theorem norm_kSym_lamKernel_le {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) (hS : 0 < S) {χ : ℝ → ℝ} (hχ : Continuous χ) (p : ℕ) :
    ∃ C > 0, ∀ (a₁ a₂ b : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      ∀ {h h' : ℝ → ℝ → ℝ → ℝ} {ε Mh : ℝ},
        (Continuous fun p : ℝ × ℝ × ℝ => h p.1 p.2.1 p.2.2) →
        (∀ w₁ w₂ l : ℝ, h (-w₁) (-w₂) (-l) = h w₁ w₂ l) →
        (∀ w₁ w₂ l : ℝ, HasDerivAt (h w₁ w₂) (h' w₁ w₂ l) l) →
        (∀ w₁ w₂ l : ℝ, |h w₁ w₂ l| ≤ Mh) →
        (∀ w₁ w₂ l : ℝ, |h w₁ w₂ l| ≤ ε * (1 + l ^ 2) ^ p) →
        (∀ w₁ w₂ l : ℝ, |h' w₁ w₂ l| ≤ ε * (1 + l ^ 2) ^ p) →
        ∀ (i j : Fin 6) (ν : E3),
          ‖kSym (lamKernel F a₁ a₂ b S χ h i j) ν‖ ≤ C * ε / zW F ν := by
  obtain ⟨C, hC, hsym⟩ := norm_lamSym_le_pow hF hκmin hκle hS hχ p
  refine ⟨C, hC, fun a₁ a₂ b hbend h h' ε Mh hhc hhe hd hMh hb hb' i j ν => ?_⟩
  have hMh0 : 0 ≤ Mh := (abs_nonneg _).trans (hMh 0 0 0)
  rw [kSym, fourier_lamKernel hF hκmin hS hbend hχ hhc hMh0 hMh hhe i j ν]
  exact hsym a₁ a₂ b _ _ _ hbend hd hb hb' i j

/-- **W3c-4 (headline).** Each entry of the launch-speed-weighted frozen operator,
`T u = ∫ h(ω, λ) K_{ij}(y - x) u(y) dy` with `|h|, |∂_λ h| ≤ ε (1 + λ²)^p` (and `h` bounded,
continuous, even), is bounded `L² → L²` (Schur) and satisfies the weak `H¹` bound
`‖⟪∂ᵥψ, T u⟫‖ ≤ C ε ‖v‖ ‖u‖ ‖ψ‖`, `C` uniform over bends, entries and weights (it depends on
`F`, `κ_min`, `κ_max`, `S`, `χ`, `p`). Uniform (column-0) form; for column weights see
`integral_weighted_le_of_symbol`. -/
theorem lamEntry_l2_h1 {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) (hS : 0 < S) {χ : ℝ → ℝ} (hχ : Continuous χ) (p : ℕ) :
    ∃ C > 0, ∀ (a₁ a₂ b : ℝ)
      (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
      {h h' : ℝ → ℝ → ℝ → ℝ} {ε Mh : ℝ}
      (hhc : Continuous fun p : ℝ × ℝ × ℝ => h p.1 p.2.1 p.2.2),
        (∀ w₁ w₂ l : ℝ, h (-w₁) (-w₂) (-l) = h w₁ w₂ l) →
        (∀ w₁ w₂ l : ℝ, HasDerivAt (h w₁ w₂) (h' w₁ w₂ l) l) →
        ∀ (hMh : ∀ w₁ w₂ l : ℝ, |h w₁ w₂ l| ≤ Mh),
        (∀ w₁ w₂ l : ℝ, |h w₁ w₂ l| ≤ ε * (1 + l ^ 2) ^ p) →
        (∀ w₁ w₂ l : ℝ, |h' w₁ w₂ l| ≤ ε * (1 + l ^ 2) ^ p) →
        ∀ i j : Fin 6,
          let hT := entrySchur (measurable_lamKernel hκmin (fun θ => (hbend θ).1) hχ hhc i j)
            (integrable_lamKernel hF hκmin hS hbend hχ hhc
              ((abs_nonneg _).trans (hMh 0 0 0)) hMh i j).comp_neg
          (∀ u : Lp (α := E3) ℂ 2,
            ‖hT.op u‖ ≤ (∫ z, |lamKernel F a₁ a₂ b S χ h i j (-z)|) * ‖u‖) ∧
          ∀ (u : Lp (α := E3) ℂ 2) (v : E3) (ψ : 𝓢(E3, ℂ)),
            ‖⟪(∂_{v} ψ).toLp 2, hT.op u⟫‖ ≤ C * ε * ‖v‖ * ‖u‖ * ‖ψ.toLp 2‖ := by
  obtain ⟨C, hC, hsym⟩ := norm_kSym_lamKernel_le hF hκmin hκle hS hχ p
  refine ⟨C, hC, fun a₁ a₂ b hbend h h' ε Mh hhc hhe hd hMh hb hb' i j => ?_⟩
  have hε : 0 ≤ ε := by simpa using (abs_nonneg _).trans (hb 0 0 0)
  exact kernelEntry_l2_h1 hF (by positivity)
    (measurable_lamKernel hκmin (fun θ => (hbend θ).1) hχ hhc i j)
    (integrable_lamKernel hF hκmin hS hbend hχ hhc ((abs_nonneg _).trans (hMh 0 0 0)) hMh i j)
    fun ν => hsym a₁ a₂ b hbend hhc hhe hd hMh hb hb' i j ν

open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (wSq WInt halfWeight) in
/-- **W3c-4, `H¹` form for `lamKernel`**:
`∫ (1 + π²|ξ|²) |𝓕(T u)|² ≤ ‖T u‖² + 3 (C ε ‖u‖)² / 4`. -/
theorem lamEntry_h1 {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) (hS : 0 < S) {χ : ℝ → ℝ} (hχ : Continuous χ) (p : ℕ) :
    ∃ C > 0, ∀ (a₁ a₂ b : ℝ)
      (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
      {h h' : ℝ → ℝ → ℝ → ℝ} {ε Mh : ℝ}
      (hhc : Continuous fun p : ℝ × ℝ × ℝ => h p.1 p.2.1 p.2.2),
        (∀ w₁ w₂ l : ℝ, h (-w₁) (-w₂) (-l) = h w₁ w₂ l) →
        (∀ w₁ w₂ l : ℝ, HasDerivAt (h w₁ w₂) (h' w₁ w₂ l) l) →
        ∀ (hMh : ∀ w₁ w₂ l : ℝ, |h w₁ w₂ l| ≤ Mh),
        (∀ w₁ w₂ l : ℝ, |h w₁ w₂ l| ≤ ε * (1 + l ^ 2) ^ p) →
        (∀ w₁ w₂ l : ℝ, |h' w₁ w₂ l| ≤ ε * (1 + l ^ 2) ^ p) →
        ∀ (i j : Fin 6) (u : Lp (α := E3) ℂ 2),
          let hT := entrySchur (measurable_lamKernel hκmin (fun θ => (hbend θ).1) hχ hhc i j)
            (integrable_lamKernel hF hκmin hS hbend hχ hhc
              ((abs_nonneg _).trans (hMh 0 0 0)) hMh i j).comp_neg
          WInt (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (hT.op u)) ∧
            wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (hT.op u)) ≤
              ‖hT.op u‖ ^ 2 + 3 * (C * ε * ‖u‖) ^ 2 / 4 := by
  obtain ⟨C, hC, hsym⟩ := norm_kSym_lamKernel_le hF hκmin hκle hS hχ p
  refine ⟨C, hC, fun a₁ a₂ b hbend h h' ε Mh hhc hhe hd hMh hb hb' i j u => ?_⟩
  have hε : 0 ≤ ε := by simpa using (abs_nonneg _).trans (hb 0 0 0)
  exact kernelEntry_h1 hF (by positivity)
    (measurable_lamKernel hκmin (fun θ => (hbend θ).1) hχ hhc i j)
    (integrable_lamKernel hF hκmin hS hbend hχ hhc ((abs_nonneg _).trans (hMh 0 0 0)) hMh i j)
    (fun ν => hsym a₁ a₂ b hbend hhc hhe hd hMh hb hb' i j ν) u

/-! ## Column weights as a parameter -/

/-- **The matrix operator acts on `𝓕 u` by its symbol matrix**: for integrable real kernels
`k i j` and Schwartz `u`, `𝓕(Σ_j ∫ k_ij(Δ) u_j(· + Δ))(ν) = Σ_j kSym k_ij ν · 𝓕 u_j(ν)`. -/
theorem fourier_matOp {k : Fin 6 → Fin 6 → E3 → ℝ} (hk : ∀ i j, Integrable (k i j))
    (u : Fin 6 → 𝓢(E3, ℂ)) (i : Fin 6) (ν : E3) :
    𝓕 (fun x : E3 => ∑ j, ∫ Δ : E3, ((k i j Δ : ℝ) : ℂ) * u j (x + Δ)) ν =
      ∑ j, kSym (k i j) ν * 𝓕 (u j : E3 → ℂ) ν := by
  have hint : ∀ j, Integrable (fun x : E3 => ∫ Δ : E3, ((k i j Δ : ℝ) : ℂ) * u j (x + Δ)) := by
    intro j
    have hbase : Integrable (fun q : E3 × E3 => ((k i j q.2 : ℝ) : ℂ) * u j q.1) :=
      (u j).integrable.mul_prod (hk i j).ofReal |>.congr (.of_forall fun _ => mul_comm _ _)
    have hmp : MeasurePreserving (fun p : E3 × E3 => (p.1 + p.2, p.2)) volume volume := by
      simpa only [Measure.volume_eq_prod] using
        measurePreserving_add_prod (volume : Measure E3) (volume : Measure E3)
    exact (hmp.integrable_comp_of_integrable hbase).integral_prod_left
  rw [Real.fourier_eq]
  simp_rw [Finset.smul_sum]
  rw [integral_finsetSum _ fun j _ => ?_]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← fourier_conv (hk i j) (u j) ν, Real.fourier_eq]
  · refine (hint j).mono
      ((Real.continuous_fourierChar.comp
        (continuous_inner.comp
          (continuous_id.prodMk continuous_const)).neg).aestronglyMeasurable.smul
        (hint j).aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [Circle.norm_smul]

/-- **Any pointwise form bound integrates.** If the symbol matrix `σ` obeys
`⟨ζ⟩ ‖Σ_j σ_ij(ν) a_j‖ ≤ B · N(ν, a)` for every `ν` and `a ∈ ℂ⁶` (`N` arbitrary: the column
weights, e.g. RULING 32's `(|a₀|² + ρ|a₁|² + ρ²|a₂|²)^{1/2}`, are NOT fixed here), then
`∫ ⟨ζ⟩² |𝓕(T u)_i|² ≤ B² ∫ N(ν, 𝓕 u(ν))²`. -/
theorem integral_weighted_le_of_symbol {k : Fin 6 → Fin 6 → E3 → ℝ}
    (hk : ∀ i j, Integrable (k i j)) {F B : ℝ} (N : E3 → (Fin 6 → ℂ) → ℝ)
    (hσ : ∀ (i : Fin 6) (ν : E3) (a : Fin 6 → ℂ),
      zW F ν * ‖∑ j, kSym (k i j) ν * a j‖ ≤ B * N ν a)
    (u : Fin 6 → 𝓢(E3, ℂ))
    (hN : Integrable fun ν => N ν (fun j => 𝓕 (u j : E3 → ℂ) ν) ^ 2) (i : Fin 6) :
    ∫ ν, zW F ν ^ 2 *
        ‖𝓕 (fun x : E3 => ∑ j, ∫ Δ : E3, ((k i j Δ : ℝ) : ℂ) * u j (x + Δ)) ν‖ ^ 2 ≤
      B ^ 2 * ∫ ν, N ν (fun j => 𝓕 (u j : E3 → ℂ) ν) ^ 2 := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
    (hN.const_mul _) (Eventually.of_forall fun ν => ?_)
  simp only [fourier_matOp hk u i ν]
  have h1 := hσ i ν (fun j => 𝓕 (u j : E3 → ℂ) ν)
  have h0 : 0 ≤ zW F ν * ‖∑ j, kSym (k i j) ν * 𝓕 (u j : E3 → ℂ) ν‖ := by
    have := Real.sqrt_nonneg (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 + (2 * Real.pi * ν 1) ^ 2 +
      (2 * Real.pi * ν 2) ^ 2)
    exact mul_nonneg this (norm_nonneg _)
  have := pow_le_pow_left₀ h0 h1 2
  rw [mul_pow, mul_pow] at this
  exact this

/-! ## Column 0 of the `s · m₁` remainder (RULING 38 (b)) -/

open MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D (CExpKernel decayProf) in
open MathlibExt.Analysis.Scattering.WeightedKernelBounds3D (multiplier_cexpKernel) in
/-- **The scalar `L² → H¹` bound of a first-order-vanishing multiplier** (column 0 of `s · m₁`):
with W3c-1's hypotheses (`|K| ≲ A e^{-c‖Δ‖}/‖Δ‖²`, `‖D K‖ ≲ A e^{-c‖Δ‖}/‖Δ‖³`, `|g| ≤ ε ‖x - y‖`,
`‖D_x g‖ ≤ ε G`) the operator of `g K` has `‖T u‖ ≤ 2 (4π/c²) ε A (1 + G) ‖u‖` and
`‖⟪∂ᵥψ, T u⟫‖ ≤ 2 (4π/c) ε A (1 + G) ‖v‖ ‖u‖ ‖ψ‖`. -/
theorem multiplier_l2_h1 {K g : E3 → E3 → ℂ} {K' g' : E3 → E3 → (E3 →L[ℝ] ℂ)}
    {A c ε G : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hKm : Measurable fun p : E3 × E3 => K p.1 p.2)
    (hKm' : ∀ v, Measurable fun p : E3 × E3 => K' p.1 p.2 v)
    (hKd : ∀ x y, x ≠ y → HasFDerivAt (fun x => K x y) (K' x y) x)
    (hK : ∀ x y, ‖K x y‖ ≤ A * decayProf c 2 (x - y))
    (hK' : ∀ x y, x ≠ y → ‖K' x y‖ ≤ A * decayProf c 3 (x - y))
    (hgm : Measurable fun p : E3 × E3 => g p.1 p.2)
    (hgm' : ∀ v, Measurable fun p : E3 × E3 => g' p.1 p.2 v)
    (hgd : ∀ x y, x ≠ y → HasFDerivAt (fun x => g x y) (g' x y) x)
    (hg : ∀ x y, ‖g x y‖ ≤ ε * ‖x - y‖)
    (hg' : ∀ x y, x ≠ y → ‖g' x y‖ ≤ ε * G) :
    let hT := multiplier_cexpKernel hc hA hε hG hKm hKm' hKd hK hK' hgm hgm' hgd hg hg'
    (∀ u : Lp (α := E3) ℂ 2, ‖hT.op u‖ ≤ 2 * (4 * π / c ^ 2) * (ε * A * (1 + G)) * ‖u‖) ∧
      ∀ (v : E3) (u : Lp (α := E3) ℂ 2) (ψ : 𝓢(E3, ℂ)),
        ‖⟪(∂_{v} ψ).toLp 2, hT.op u⟫‖ ≤
          2 * (4 * π / c) * (ε * A * (1 + G)) * ‖v‖ * ‖u‖ * ‖ψ.toLp 2‖ :=
  ⟨fun u => CExpKernel.norm_op_le _ u, fun v u ψ => CExpKernel.weak_bound _ v u ψ⟩

end MathlibExt.Analysis.Scattering.WeightedFrozenL2H1_3D

end
