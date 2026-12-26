/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGO3D
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Krupchyk–Uhlmann bounded magnetic Calderón in 3D: solvability (rung M3, part 2)

Krupchyk–Uhlmann (arXiv:1206.4727, Comm. Math. Phys. 327 (2014)), Proposition 2.3, turn the
Carleman estimate into solvability of the conjugated equation by Hahn–Banach. This file does the
same in the Caro–Rogers `X^{±1/2}_ζ` form used by rungs M2 and M3 part 1: from the adjoint estimate
`magCarleman_adjoint` it produces, for every conjugate-linear right side `F` with
`|F v| ≤ N ‖v‖_{X^{1/2}_ζ}` on tests supported in a ball, an `H¹(ℝ³)` function `r` with
`e^{x·ζ} L_{A,q} e^{-x·ζ} r = F` weakly on that ball (`kuWeak`, the weak form of rung M3 part 1),
`‖r‖_{L²} ≤ s^{-1/2} C N` and `‖∇r‖_{L²} ≤ 4 √s C N`. This is published mathematics; the file is
a formalization.

## Route (Hilbert space, no distributions)

* `J u = X_ζ(D)^{1/2} u` maps `𝓢` onto `𝓢 ⊆ L²` (`denseRange_xJ`), isometrically for
  `‖·‖_{X^{1/2}}`.
* The realisation maps `realU, realGⱼ : L² → L²` extend `J u ↦ u` and `J u ↦ ∂ⱼu`
  (`LinearMap.extendOfNorm`), using `‖u‖_{L²} ≤ s^{-1/2} ‖u‖_X` and
  `‖∂ⱼu‖_{L²} ≤ 4 √s ‖u‖_X` (`norm_freq_sq_le`: `|k|² ≤ 16 s X_ζ(k)` for `s ≥ 1`).
  `realU h` has weak gradient `realG h` on `ℝ³` (`realU_weakGrad`).
* For a test `v`, `kuL v : h ↦ kuWeak(realU h, realG h, v̄)` is continuous on `L²`
  (`kuWeak_eq_split`: integrals against fixed `L²` coefficients) and equals M2's pairing on
  `J(𝓢)` (`kuL_xJ`). Its Riesz vector `kuRep v` is linear in `v`, and the adjoint estimate reads
  `‖v‖_X ≤ C ‖kuRep v‖`.
* `exists_inner_rep` (Hahn–Banach + Riesz): `conj F v = ⟪h, kuRep v⟫` with `‖h‖ ≤ C N`; then
  `r = realU h`, `G = realG h`.

## Main results

* `exists_kuWeak_sol`: the solvability theorem.
* `hasWeakGradIn_of_global`, `testConj`, `conj_testConj`, `testConj_support`: the glue to the
  statement file's `HasWeakGradIn` and `IsTestIn` (tests `ψ` are `ψ = conj ∘ testConj`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D

open MeasureTheory Metric Real SchwartzMap FourierTransform LineDeriv ComplexConjugate
open scoped SchwartzMap InnerProductSpace
open MathlibExt.Analysis.Scattering.CaroRogersFourierMultiplier3D
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract
open MathlibExt.Analysis.Scattering.CaroRogersQFormBound3D
  (lineDeriv_ej_eq_fourierMultiplierCLM sq_apply_le_norm_sq)
open MathlibExt.Analysis.Scattering.CaroRogersNormalForm3D
  (hasTemperateGrowth_weight hasTemperateGrowth_crZetaSym imV inner_imV)
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCarleman3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGO3D

/-! ## Section 1: the weight `X_ζ` and the multipliers `X_ζ(D)^b` -/

section Weight

variable {ζ : Fin 3 → ℂ} {s : ℝ}

/-- The symbol `X_ζ(ξ)^b` of `X_ζ(D)^b`. -/
def xSym (ζ : Fin 3 → ℂ) (s b : ℝ) (ξ : R3) : ℂ := ((crXWeight ζ s ξ ^ b : ℝ) : ℂ)

theorem hasTemperateGrowth_xSym (hs : 0 < s) (b : ℝ) : (xSym ζ s b).HasTemperateGrowth :=
  hasTemperateGrowth_weight (hasTemperateGrowth_crZetaSym ζ) hs b

theorem le_crXWeight (ξ : R3) : s ≤ crXWeight ζ s ξ := by
  rw [crXWeight]
  exact Real.le_sqrt_of_sq_le (by linarith [Complex.normSq_nonneg (crZetaSym ζ ξ)])

theorem crXWeight_pos (hs : 0 < s) (ξ : R3) : 0 < crXWeight ζ s ξ :=
  lt_of_lt_of_le hs (le_crXWeight ξ)

/-- `|p_ζ(2πξ)| ≤ X_ζ(ξ)`. -/
theorem norm_crZetaSym_le (ξ : R3) : ‖crZetaSym ζ ξ‖ ≤ crXWeight ζ s ξ := by
  rw [crXWeight]
  refine Real.le_sqrt_of_sq_le ?_
  rw [Complex.sq_norm]
  linarith [sq_nonneg s]

/-- `X_ζ(D)^b`. -/
def xM (ζ : Fin 3 → ℂ) (s b : ℝ) : 𝓢(R3, ℂ) →L[ℂ] 𝓢(R3, ℂ) := fourierMultiplierCLM ℂ (xSym ζ s b)

theorem crX_eq_xM (b : ℝ) (u : 𝓢(R3, ℂ)) : crX ζ s b u = ‖(xM ζ s b u).toLp 2‖ := rfl

theorem xM_xM (hs : 0 < s) (a b : ℝ) (u : 𝓢(R3, ℂ)) :
    xM ζ s a (xM ζ s b u) = xM ζ s (a + b) u := by
  unfold xM
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply (hasTemperateGrowth_xSym hs a)
    (hasTemperateGrowth_xSym hs b)]
  congr 2
  funext ξ
  simp only [Pi.mul_apply, xSym, ← Complex.ofReal_mul,
    ← Real.rpow_add (crXWeight_pos hs ξ)]

@[simp] theorem xM_zero (u : 𝓢(R3, ℂ)) : xM ζ s 0 u = u := by
  have : xSym ζ s 0 = fun _ ↦ (1 : ℂ) := by funext ξ; simp [xSym]
  simp [xM, this]

theorem xM_neg_half_half (hs : 0 < s) (u : 𝓢(R3, ℂ)) :
    xM ζ s (-(1 / 2)) (xM ζ s (1 / 2) u) = u := by
  rw [xM_xM hs]; norm_num

theorem xM_half_neg_half (hs : 0 < s) (u : 𝓢(R3, ℂ)) :
    xM ζ s (1 / 2) (xM ζ s (-(1 / 2)) u) = u := by
  rw [xM_xM hs]; norm_num

/-- `‖u‖_{L²} ≤ s^{-1/2} ‖u‖_{X^{1/2}_ζ}` (`X_ζ ≥ s`). -/
theorem norm_toL2_le_crX (hs : 0 < s) (u : 𝓢(R3, ℂ)) :
    ‖u.toLp 2‖ ≤ s ^ (-(1 / 2) : ℝ) * crX ζ s (1 / 2) u := by
  conv_lhs => rw [← xM_neg_half_half (ζ := ζ) hs u]
  refine norm_fourierMultiplierCLM_toL2_le (hasTemperateGrowth_xSym hs _) (fun ξ ↦ ?_) _
  rw [xSym, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (crXWeight_pos (ζ := ζ) hs ξ).le _)]
  exact Real.rpow_le_rpow_of_nonpos hs (le_crXWeight ξ) (by norm_num)

/-- `‖2πξ‖² ≤ 16 s X_ζ(ξ)` for `s ≥ 1`: `X ≥ s` handles `|k| ≤ 4s`, and
`X ≥ Re p_ζ(k) = |k|² - 2 Im ζ·k ≥ |k|² - 2s|k|` handles `|k| ≥ 4s`. -/
theorem norm_freq_sq_le (hζ : IsCRZeta ζ s) (hs1 : 1 ≤ s) (ξ : R3) :
    ‖(2 * π) • ξ‖ ^ 2 ≤ 16 * s * crXWeight ζ s ξ := by
  set k : R3 := (2 * π) • ξ with hk
  set w := crXWeight ζ s ξ with hw
  have hws : s ≤ w := le_crXWeight ξ
  have hre : (crZetaSym ζ ξ).re = ‖k‖ ^ 2 - 2 * ⟪imV ζ, k⟫_ℝ := by
    rw [inner_imV]
    simp only [crZetaSym, hk, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
      Complex.I_re, Complex.im_ofNat, Complex.I_im, Complex.mul_im, Complex.re_sum,
      Complex.im_sum, Complex.ofReal_im, PiLp.smul_apply, smul_eq_mul]
    simp only [zero_mul, sub_zero, mul_zero, zero_add, add_zero, zero_sub, mul_one]
    rw [← sub_eq_add_neg]
  have hnim : ‖imV ζ‖ = s := by
    rw [EuclideanSpace.norm_eq]
    simp only [imV, Real.norm_eq_abs, sq_abs]
    rw [hζ.2.2.1, Real.sqrt_sq hζ.1.le]
  have hcs : |⟪imV ζ, k⟫_ℝ| ≤ s * ‖k‖ := by
    rw [← hnim]; exact abs_real_inner_le_norm _ _
  have hlow : ‖k‖ ^ 2 - 2 * s * ‖k‖ ≤ w := by
    have h1 := Complex.re_le_norm (crZetaSym ζ ξ)
    have h2 := norm_crZetaSym_le (s := s) (ζ := ζ) ξ
    have h3 := (abs_le.1 hcs).2
    rw [hre] at h1
    linarith
  set t := ‖k‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  rcases le_or_gt t (4 * s) with h | h
  · nlinarith
  · nlinarith

/-- **Derivative bound**: `‖∂ⱼu‖_{L²} ≤ 4 √s ‖u‖_{X^{1/2}_ζ}` for `s ≥ 1`. -/
theorem norm_pd_toL2_le_crX (hζ : IsCRZeta ζ s) (hs1 : 1 ≤ s) (j : Fin 3) (u : 𝓢(R3, ℂ)) :
    ‖(∂_{ej j} u).toLp 2‖ ≤ 4 * Real.sqrt s * crX ζ s (1 / 2) u := by
  have hs : 0 < s := by linarith
  have hg : (fun ξ : R3 ↦ (2 * π * Complex.I) * ((inner ℝ ξ (ej j) : ℝ) : ℂ) *
      xSym ζ s (-(1 / 2)) ξ).HasTemperateGrowth := by
    have := hasTemperateGrowth_xSym (ζ := ζ) hs (-(1 / 2))
    have := Function.hasTemperateGrowth_inner_left (ej j)
    fun_prop
  have hi : (fun ξ : R3 ↦ (2 * π * Complex.I) *
      ((inner ℝ ξ (ej j) : ℝ) : ℂ)).HasTemperateGrowth := by
    have := Function.hasTemperateGrowth_inner_left (ej j)
    fun_prop
  have he : ∂_{ej j} u = fourierMultiplierCLM ℂ
      (fun ξ ↦ (2 * π * Complex.I) * ((inner ℝ ξ (ej j) : ℝ) : ℂ) * xSym ζ s (-(1 / 2)) ξ)
      (xM ζ s (1 / 2) u) := by
    rw [xM, fourierMultiplierCLM_fourierMultiplierCLM_apply hg (hasTemperateGrowth_xSym hs _),
      lineDeriv_ej_eq_fourierMultiplierCLM]
    congr 2
    funext ξ
    simp only [Pi.mul_apply, xSym]
    have h1 : crXWeight ζ s ξ ^ (-(1 / 2) : ℝ) * crXWeight ζ s ξ ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add (crXWeight_pos hs ξ)]; norm_num
    rw [mul_assoc _ (((crXWeight ζ s ξ ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)), ← Complex.ofReal_mul, h1]
    simp
  rw [he, crX_eq_xM]
  refine norm_fourierMultiplierCLM_toL2_le hg (fun ξ ↦ ?_) _
  have hw := crXWeight_pos (ζ := ζ) hs ξ
  set w := crXWeight ζ s ξ with hwdef
  have hk : (2 * π) * inner ℝ ξ (ej j) = ((2 * π) • ξ) j := by
    simp [ej, EuclideanSpace.inner_single_right]
  have hsq : Real.sqrt w = w ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow w
  have hnorm : ‖(2 * π * Complex.I) * ((inner ℝ ξ (ej j) : ℝ) : ℂ) * xSym ζ s (-(1 / 2)) ξ‖ =
      |((2 * π) • ξ) j| * (Real.sqrt w)⁻¹ := by
    have h1 : ‖(2 * π * Complex.I) * ((inner ℝ ξ (ej j) : ℝ) : ℂ) * xSym ζ s (-(1 / 2)) ξ‖ =
        2 * π * |inner ℝ ξ (ej j)| * w ^ (-(1 / 2) : ℝ) := by
      have hp : (0 : ℝ) ≤ crXWeight ζ s ξ ^ (-2⁻¹ : ℝ) := Real.rpow_nonneg hw.le _
      simp [xSym, Complex.norm_I, abs_of_pos Real.pi_pos, abs_of_nonneg hp, hwdef]
    rw [h1, ← hk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), hsq,
      ← Real.rpow_neg hw.le]
  rw [hnorm, mul_inv_le_iff₀ (Real.sqrt_pos.2 hw)]
  have e : 4 * Real.sqrt s * Real.sqrt w = Real.sqrt (16 * s * w) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [e]
  refine Real.abs_le_sqrt ?_
  exact (sq_apply_le_norm_sq _ j).trans (norm_freq_sq_le hζ hs1 ξ)

end Weight

/-! ## Section 2: `X^{1/2}_ζ` inside `L²`, and the realisation of its completion -/

/-- `L²(ℝ³; ℂ)`. -/
abbrev L2 : Type := Lp ℂ 2 (volume : Measure R3)

section Realise

variable {ζ : Fin 3 → ℂ} {s : ℝ}

/-- `J u = X_ζ(D)^{1/2} u ∈ L²`, so `‖J u‖ = ‖u‖_{X^{1/2}_ζ}`. -/
def xJ (ζ : Fin 3 → ℂ) (s : ℝ) : 𝓢(R3, ℂ) →ₗ[ℂ] L2 :=
  ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure R3)).comp (xM ζ s (1 / 2))).toLinearMap

theorem xJ_apply (u : 𝓢(R3, ℂ)) : xJ ζ s u = (xM ζ s (1 / 2) u).toLp 2 := rfl

theorem norm_xJ (u : 𝓢(R3, ℂ)) : ‖xJ ζ s u‖ = crX ζ s (1 / 2) u := rfl

/-- `J` has dense range (it maps `𝓢` onto `𝓢 ⊆ L²`). -/
theorem denseRange_xJ (hs : 0 < s) : DenseRange (xJ ζ s) := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure R3)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  refine hd.mono ?_
  rintro _ ⟨w, rfl⟩
  exact ⟨xM ζ s (-(1 / 2)) w, by rw [xJ_apply, xM_half_neg_half hs]; rfl⟩

/-- `u ↦ u ∈ L²`. -/
def toL2 : 𝓢(R3, ℂ) →ₗ[ℂ] L2 := (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure R3)).toLinearMap

/-- `u ↦ ∂ⱼu ∈ L²`. -/
def dL2 (j : Fin 3) : 𝓢(R3, ℂ) →ₗ[ℂ] L2 :=
  ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure R3)).comp
    (lineDerivOpCLM ℂ 𝓢(R3, ℂ) (ej j))).toLinearMap

/-- The realisation `X^{1/2}_ζ → L²` of the completion (`J u ↦ u`). -/
def realU (ζ : Fin 3 → ℂ) (s : ℝ) : L2 →L[ℂ] L2 := toL2.extendOfNorm (xJ ζ s)

/-- The realisation of the gradient (`J u ↦ ∂ⱼu`). -/
def realG (ζ : Fin 3 → ℂ) (s : ℝ) (j : Fin 3) : L2 →L[ℂ] L2 := (dL2 j).extendOfNorm (xJ ζ s)

theorem toL2_bound (hs : 0 < s) (u : 𝓢(R3, ℂ)) :
    ‖toL2 u‖ ≤ s ^ (-(1 / 2) : ℝ) * ‖xJ ζ s u‖ := by
  rw [norm_xJ]; exact norm_toL2_le_crX hs u

theorem dL2_bound (hζ : IsCRZeta ζ s) (hs1 : 1 ≤ s) (j : Fin 3) (u : 𝓢(R3, ℂ)) :
    ‖dL2 j u‖ ≤ 4 * Real.sqrt s * ‖xJ ζ s u‖ := by
  rw [norm_xJ]; exact norm_pd_toL2_le_crX hζ hs1 j u

theorem realU_xJ (hs : 0 < s) (u : 𝓢(R3, ℂ)) : realU ζ s (xJ ζ s u) = u.toLp 2 :=
  LinearMap.extendOfNorm_eq (denseRange_xJ hs) ⟨_, toL2_bound hs⟩ u

theorem realG_xJ (hζ : IsCRZeta ζ s) (hs1 : 1 ≤ s) (j : Fin 3) (u : 𝓢(R3, ℂ)) :
    realG ζ s j (xJ ζ s u) = (∂_{ej j} u).toLp 2 :=
  LinearMap.extendOfNorm_eq (denseRange_xJ hζ.1) ⟨_, dL2_bound hζ hs1 j⟩ u

/-- `‖r‖_{L²} ≤ s^{-1/2} ‖h‖`. -/
theorem norm_realU_le (hs : 0 < s) (h : L2) : ‖realU ζ s h‖ ≤ s ^ (-(1 / 2) : ℝ) * ‖h‖ :=
  LinearMap.norm_extendOfNorm_apply_le (denseRange_xJ hs) _ (toL2_bound hs) h

/-- `‖∂ⱼr‖_{L²} ≤ 4 √s ‖h‖`. -/
theorem norm_realG_le (hζ : IsCRZeta ζ s) (hs1 : 1 ≤ s) (j : Fin 3) (h : L2) :
    ‖realG ζ s j h‖ ≤ 4 * Real.sqrt s * ‖h‖ :=
  LinearMap.norm_extendOfNorm_apply_le (denseRange_xJ hζ.1) _ (dL2_bound hζ hs1 j) h

end Realise

/-! ## Section 3: integration against a fixed `L²` function -/

section Pair

/-- `f ↦ ∫ f g` on `L²`, for `g ∈ L²`. -/
def pairL (g : R3 → ℂ) (hg : MemLp g 2 volume) : StrongDual ℂ L2 :=
  innerSL ℂ (hg.star.toLp (star g))

theorem pairL_apply (g : R3 → ℂ) (hg : MemLp g 2 volume) (f : L2) :
    pairL g hg f = ∫ x, f x * g x := by
  rw [pairL, innerSL_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hg.star] with x hx
  rw [hx]
  simp [mul_comm]

theorem pairL_toLp (g : R3 → ℂ) (hg : MemLp g 2 volume) (u : 𝓢(R3, ℂ)) :
    pairL g hg (u.toLp 2) = ∫ x, u x * g x := by
  rw [pairL_apply]
  refine integral_congr_ae ?_
  filter_upwards [u.coeFn_toLp 2 volume] with x hx
  rw [hx]

end Pair

/-! ## Section 4: the realised function has the realised weak gradient -/

section WeakGrad

variable {ζ : Fin 3 → ℂ} {s : ℝ}

/-- **`∇ r = G` weakly on `ℝ³`**: for every `h ∈ L²`, `r = realU h` and `Gⱼ = realGⱼ h` satisfy
`∫ r ∂ⱼφ = -∫ Gⱼ φ` for every smooth compactly supported `φ`. -/
theorem realU_weakGrad (hζ : IsCRZeta ζ s) (hs1 : 1 ≤ s) (h : L2) {φ : R3 → ℂ} (hφ : IsTest φ)
    (j : Fin 3) : ∫ x, realU ζ s h x * pd j φ x = -∫ x, realG ζ s j h x * φ x := by
  set φS : 𝓢(R3, ℂ) := hφ.2.toSchwartzMap hφ.1 with hφS
  have hc : ∀ x, φS x = φ x := fun _ ↦ rfl
  have hpd : pd j φ = fun x ↦ ∂_{ej j} φS x := funext fun x ↦ by
    rw [← pd_schwartz φS j x]; rfl
  have hp : MemLp (pd j φ) 2 volume := by rw [hpd]; exact (∂_{ej j} φS).memLp 2
  have hφ2 : MemLp φ 2 volume := (φS.memLp 2 volume).ae_eq (ae_of_all _ hc)
  have key : (fun h ↦ (pairL (pd j φ) hp).comp (realU ζ s) h) =
      fun h ↦ (-(pairL φ hφ2).comp (realG ζ s j)) h := by
    refine (denseRange_xJ (ζ := ζ) hζ.1).equalizer (by fun_prop) (by fun_prop) (funext fun u ↦ ?_)
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, neg_apply,
      realU_xJ hζ.1, realG_xJ hζ hs1, pairL_toLp]
    have := integral_bilinear_lineDerivOp_right_eq_neg_left (μ := volume) u φS
      (ContinuousLinearMap.mul ℝ ℂ) (ej j)
    simp only [ContinuousLinearMap.mul_apply'] at this
    rw [hpd, this]; rfl
  have := congrFun key h
  simpa [pairL_apply] using this

end WeakGrad

/-! ## Section 5: the conjugated weak form as integrals against `L²` coefficients -/

section Split

open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D (integrable_mul_of_memLp)

variable {ζ : Fin 3 → ℂ} {A : Fin 3 → R3 → ℂ} {q : R3 → ℂ}

/-- Coefficient of `Gⱼ` in `kuWeakDens`: `∂ⱼψ + 2ζⱼψ - iAⱼψ`. -/
def kuα (ζ : Fin 3 → ℂ) (A : Fin 3 → R3 → ℂ) (ψ : R3 → ℂ) (j : Fin 3) (x : R3) : ℂ :=
  pd j ψ x + 2 * ζ j * ψ x + -Complex.I * A j x * ψ x

/-- Coefficient of `u` in `kuWeakDens`: `∑ⱼ iAⱼ∂ⱼψ + (A·A + q + 2iA·ζ)ψ`. -/
def kuβ (ζ : Fin 3 → ℂ) (A : Fin 3 → R3 → ℂ) (q : R3 → ℂ) (ψ : R3 → ℂ) (x : R3) : ℂ :=
  (∑ j, Complex.I * A j x * pd j ψ x) + kuZero A q ζ x * ψ x

theorem kuWeakDens_eq_split (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (ψ : R3 → ℂ) (x : R3) :
    kuWeakDens ζ A q u G ψ x = (∑ j, G j x * kuα ζ A ψ j x) + u x * kuβ ζ A q ψ x := by
  simp only [kuWeakDens, kuα, kuβ, Fin.sum_univ_three]
  ring

theorem memLp_kuZero (hA : ∀ j, MemLp (A j) ⊤ volume) (hq : MemLp q ⊤ volume) :
    MemLp (kuZero A q ζ) ⊤ volume := by
  have e : kuZero A q ζ = (A 0 * A 0 + A 1 * A 1 + A 2 * A 2) + q +
      (2 * Complex.I) • (ζ 0 • A 0 + ζ 1 • A 1 + ζ 2 • A 2) := by
    funext x
    simp only [kuZero, Fin.sum_univ_three, Pi.add_apply, Pi.mul_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [e]
  have h1 : MemLp (A 0 * A 0 + A 1 * A 1 + A 2 * A 2 + q) ⊤ volume :=
    ((((hA 0).mul (hA 0)).add ((hA 1).mul (hA 1))).add ((hA 2).mul (hA 2))).add hq
  have h2 : MemLp (ζ 0 • A 0 + ζ 1 • A 1 + ζ 2 • A 2) ⊤ volume :=
    (((hA 0).const_smul (ζ 0)).add ((hA 1).const_smul (ζ 1))).add ((hA 2).const_smul (ζ 2))
  exact h1.add (h2.const_smul (2 * Complex.I))

theorem memLp_conj (v : 𝓢(R3, ℂ)) : MemLp (fun x ↦ conj (v x)) 2 volume :=
  (v.memLp 2 volume).star

theorem pd_conj_eq (v : 𝓢(R3, ℂ)) (j : Fin 3) :
    pd j (fun x ↦ conj (v x)) = fun x ↦ conj (∂_{ej j} v x) :=
  funext (pd_conj_schwartz v j)

theorem memLp_kuα (hA : ∀ j, MemLp (A j) ⊤ volume) (v : 𝓢(R3, ℂ)) (j : Fin 3) :
    MemLp (kuα ζ A (fun x ↦ conj (v x)) j) 2 volume := by
  have e : kuα ζ A (fun x ↦ conj (v x)) j = (fun x ↦ conj (∂_{ej j} v x)) +
      (2 * ζ j) • (fun x ↦ conj (v x)) + (-Complex.I) • (A j * fun x ↦ conj (v x)) := by
    funext x
    simp only [kuα, pd_conj_eq, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  rw [e]
  exact (((memLp_conj (∂_{ej j} v)).add ((memLp_conj v).const_smul (2 * ζ j))).add
    (((hA j).mul (memLp_conj v)).const_smul (-Complex.I)))

theorem memLp_kuβ (hA : ∀ j, MemLp (A j) ⊤ volume) (hq : MemLp q ⊤ volume) (v : 𝓢(R3, ℂ)) :
    MemLp (kuβ ζ A q (fun x ↦ conj (v x))) 2 volume := by
  have e : kuβ ζ A q (fun x ↦ conj (v x)) =
      Complex.I • (A 0 * (fun x ↦ conj (∂_{ej 0} v x)) + A 1 * (fun x ↦ conj (∂_{ej 1} v x)) +
        A 2 * (fun x ↦ conj (∂_{ej 2} v x))) + kuZero A q ζ * (fun x ↦ conj (v x)) := by
    funext x
    simp only [kuβ, pd_conj_eq, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, Pi.mul_apply,
      smul_eq_mul]
    ring
  rw [e]
  have m : ∀ j : Fin 3, MemLp (A j * fun x ↦ conj (∂_{ej j} v x)) 2 volume := fun j ↦
    (hA j).mul (memLp_conj (∂_{ej j} v))
  have h1 := (((m 0).add (m 1)).add (m 2)).const_smul Complex.I
  exact h1.add ((memLp_kuZero (ζ := ζ) hA hq).mul (memLp_conj v))

theorem integrable_kuWeakDens {u : R3 → ℂ} {G : Fin 3 → R3 → ℂ} {ψ : R3 → ℂ}
    (hu : MemLp u 2 volume) (hG : ∀ j, MemLp (G j) 2 volume)
    (hα : ∀ j, MemLp (kuα ζ A ψ j) 2 volume) (hβ : MemLp (kuβ ζ A q ψ) 2 volume) :
    Integrable (kuWeakDens ζ A q u G ψ) volume := by
  have e : kuWeakDens ζ A q u G ψ = fun x ↦ (∑ j, G j x * kuα ζ A ψ j x) + u x * kuβ ζ A q ψ x :=
    funext (kuWeakDens_eq_split u G ψ)
  rw [e]
  exact (integrable_finsetSum _ fun j _ ↦ integrable_mul_of_memLp (hG j) (hα j)).add
    (integrable_mul_of_memLp hu hβ)

/-- **The split**: `kuWeak ζ A q u G ψ = ∑ⱼ ∫ Gⱼ αⱼ + ∫ u β` for `u, Gⱼ, αⱼ, β ∈ L²`. -/
theorem kuWeak_eq_split {u : R3 → ℂ} {G : Fin 3 → R3 → ℂ} {ψ : R3 → ℂ}
    (hu : MemLp u 2 volume) (hG : ∀ j, MemLp (G j) 2 volume)
    (hα : ∀ j, MemLp (kuα ζ A ψ j) 2 volume) (hβ : MemLp (kuβ ζ A q ψ) 2 volume) :
    kuWeak ζ A q u G ψ = (∑ j, ∫ x, G j x * kuα ζ A ψ j x) + ∫ x, u x * kuβ ζ A q ψ x := by
  unfold kuWeak
  simp_rw [kuWeakDens_eq_split u G ψ]
  have hi : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      Integrable (fun x ↦ G j x * kuα ζ A ψ j x) volume := fun j _ ↦
    integrable_mul_of_memLp (hG j) (hα j)
  rw [integral_add (integrable_finsetSum _ hi) (integrable_mul_of_memLp hu hβ),
    integral_finsetSum _ hi]

/-- `kuWeak` is additive in `v` for `ψ = v̄`. -/
theorem kuWeak_conj_add {u : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (hA : ∀ j, MemLp (A j) ⊤ volume)
    (hq : MemLp q ⊤ volume) (hu : MemLp u 2 volume) (hG : ∀ j, MemLp (G j) 2 volume)
    (v w : 𝓢(R3, ℂ)) :
    kuWeak ζ A q u G (fun x ↦ conj ((v + w) x)) =
      kuWeak ζ A q u G (fun x ↦ conj (v x)) + kuWeak ζ A q u G (fun x ↦ conj (w x)) := by
  unfold kuWeak
  rw [← integral_add (integrable_kuWeakDens hu hG (memLp_kuα hA v) (memLp_kuβ hA hq v))
    (integrable_kuWeakDens hu hG (memLp_kuα hA w) (memLp_kuβ hA hq w))]
  congr 1
  funext x
  simp only [kuWeakDens, pd_conj_eq]
  simp only [add_apply, lineDerivOp_add, map_add, Fin.sum_univ_three]
  ring

/-- `kuWeak` is conjugate-homogeneous in `v` for `ψ = v̄`. -/
theorem kuWeak_conj_smul {u : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (c : ℂ) (v : 𝓢(R3, ℂ)) :
    kuWeak ζ A q u G (fun x ↦ conj ((c • v) x)) =
      conj c * kuWeak ζ A q u G (fun x ↦ conj (v x)) := by
  unfold kuWeak
  rw [← integral_const_mul]
  congr 1
  funext x
  simp only [kuWeakDens, pd_conj_eq]
  simp only [smul_apply, lineDerivOp_smul, smul_eq_mul, map_mul, Fin.sum_univ_three]
  ring

end Split

/-! ## Section 6: the adjoint functional `h ↦ kuWeak(realU h, realG h, v̄)` -/

section Functional

variable {ζ : Fin 3 → ℂ} {s : ℝ} {A : Fin 3 → R3 → ℂ} {q : R3 → ℂ}

/-- For a test `v`, the continuous functional on `L²` that is `P(·, v)` on `J(𝓢)`:
`h ↦ ∑ⱼ ∫ realGⱼ h · αⱼ + ∫ realU h · β` (`ψ = v̄`). -/
def kuL (ζ : Fin 3 → ℂ) (s : ℝ) (hA : ∀ j, MemLp (A j) ⊤ volume) (hq : MemLp q ⊤ volume)
    (v : 𝓢(R3, ℂ)) : StrongDual ℂ L2 :=
  (∑ j, (pairL _ (memLp_kuα (ζ := ζ) hA v j)).comp (realG ζ s j)) +
    (pairL _ (memLp_kuβ (ζ := ζ) hA hq v)).comp (realU ζ s)

theorem kuL_apply (hA : ∀ j, MemLp (A j) ⊤ volume) (hq : MemLp q ⊤ volume) (v : 𝓢(R3, ℂ))
    (h : L2) : kuL ζ s hA hq v h =
      kuWeak ζ A q (realU ζ s h) (fun j x ↦ realG ζ s j h x) (fun x ↦ conj (v x)) := by
  rw [kuWeak_eq_split (Lp.memLp _) (fun j ↦ Lp.memLp _) (memLp_kuα hA v) (memLp_kuβ hA hq v)]
  simp [kuL, pairL_apply]

/-- On `J(𝓢)` the functional is M2's pairing `⟨L_ζ u, v⟩ + magQ(-iA, iA, kuZero) u v`. -/
theorem kuL_xJ (hζ : IsCRZeta ζ s) (hs1 : 1 ≤ s) (hA : ∀ j, MemLp (A j) ⊤ volume)
    (hq : MemLp q ⊤ volume) (v u : 𝓢(R3, ℂ)) :
    kuL ζ s hA hq v (xJ ζ s u) =
      crPair (crZetaOp ζ u) v + magQ (kuDrift A) (kuDrift' A) (kuZero A q ζ) u v := by
  rw [← kuWeak_schwartz hA hq u v,
    kuWeak_eq_split (u.memLp 2 volume) (fun j ↦ (∂_{ej j} u).memLp 2 volume) (memLp_kuα hA v)
      (memLp_kuβ hA hq v)]
  simp [kuL, realU_xJ hζ.1, realG_xJ hζ hs1, pairL_toLp]

theorem kuL_add (hA : ∀ j, MemLp (A j) ⊤ volume) (hq : MemLp q ⊤ volume) (v w : 𝓢(R3, ℂ)) :
    kuL ζ s hA hq (v + w) = kuL ζ s hA hq v + kuL ζ s hA hq w := by
  ext h
  rw [add_apply, kuL_apply, kuL_apply, kuL_apply,
    kuWeak_conj_add hA hq (Lp.memLp _) (fun j ↦ Lp.memLp _)]

theorem kuL_smul (hA : ∀ j, MemLp (A j) ⊤ volume) (hq : MemLp q ⊤ volume) (c : ℂ)
    (v : 𝓢(R3, ℂ)) : kuL ζ s hA hq (c • v) = conj c • kuL ζ s hA hq v := by
  ext h
  rw [smul_apply, kuL_apply, kuL_apply, kuWeak_conj_smul, smul_eq_mul]

/-- The Riesz representative `g_v ∈ L²` of `kuL v`; linear in `v` (both `kuL` and Riesz are
conjugate-linear). -/
def kuRep (ζ : Fin 3 → ℂ) (s : ℝ) (hA : ∀ j, MemLp (A j) ⊤ volume) (hq : MemLp q ⊤ volume) :
    𝓢(R3, ℂ) →ₗ[ℂ] L2 where
  toFun v := (InnerProductSpace.toDual ℂ L2).symm (kuL ζ s hA hq v)
  map_add' v w := by rw [kuL_add, map_add]
  map_smul' c v := by
    rw [kuL_smul, LinearIsometryEquiv.map_smulₛₗ, RingHom.id_apply]
    simp

theorem inner_kuRep (hA : ∀ j, MemLp (A j) ⊤ volume) (hq : MemLp q ⊤ volume) (v : 𝓢(R3, ℂ))
    (h : L2) : ⟪kuRep ζ s hA hq v, h⟫_ℂ = kuL ζ s hA hq v h :=
  InnerProductSpace.toDual_symm_apply

end Functional

/-! ## Section 7: the Hilbert-space step (Hahn–Banach + Riesz) -/

section Hilbert

/-- If `|f v| ≤ K ‖g v‖` with `g` linear into a Hilbert space, then `f v = ⟪h, g v⟫` for some
`h` with `‖h‖ ≤ K`. -/
theorem exists_inner_rep {V H : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (g : V →ₗ[ℂ] H) (f : V →ₗ[ℂ] ℂ) {K : ℝ}
    (hK : 0 ≤ K) (hf : ∀ v, ‖f v‖ ≤ K * ‖g v‖) :
    ∃ h : H, ‖h‖ ≤ K ∧ ∀ v, f v = ⟪h, g v⟫_ℂ := by
  have hb : ∃ C, ∀ x, ‖f x‖ ≤ C * ‖g x‖ := ⟨K, hf⟩
  set f' := f.compLeftInverse g with hf'def
  have hf' : ∀ y : LinearMap.range g, ‖f' y‖ ≤ K * ‖y‖ := by
    rintro ⟨_, x, rfl⟩
    rw [LinearMap.compLeftInverse_apply_of_bdd _ _ hb x _ rfl]
    exact hf x
  obtain ⟨F, hF, hFn⟩ := exists_extension_norm_eq (LinearMap.range g) f'
  refine ⟨(InnerProductSpace.toDual ℂ H).symm F, ?_, fun v ↦ ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hFn]
    exact f'.opNorm_le_bound hK hf'
  · rw [InnerProductSpace.toDual_symm_apply]
    have := hF ⟨g v, v, rfl⟩
    rw [LinearMap.compLeftInverse_apply_of_bdd _ _ hb v _ rfl] at this
    exact this.symm

end Hilbert

/-! ## Section 8: solvability (KU Proposition 2.3, `X^{1/2}_ζ` form) -/

section Solve

/-- Schwartz functions vanishing off `closedBall 0 R`. -/
def suppSub (R : ℝ) : Submodule ℂ 𝓢(R3, ℂ) where
  carrier := {v | ∀ x : R3, R < ‖x‖ → v x = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun {v w} hv hw x hx ↦ by
    simp only [Set.mem_ofPred_eq] at hv hw
    rw [add_apply, hv x hx, hw x hx, add_zero]
  smul_mem' := fun c v hv x hx ↦ by
    simp only [Set.mem_ofPred_eq] at hv
    rw [smul_apply, hv x hx, smul_zero]

theorem norm_kuDrift_le {A : Fin 3 → R3 → ℂ} {a : ℝ} (hA : ∀ j x, ‖A j x‖ ≤ a) (j : Fin 3)
    (x : R3) : ‖kuDrift A j x‖ ≤ a := by
  rw [kuDrift, norm_mul, norm_neg, Complex.norm_I, one_mul]; exact hA j x

theorem norm_kuDrift'_le {A : Fin 3 → R3 → ℂ} {a : ℝ} (hA : ∀ j x, ‖A j x‖ ≤ a) (j : Fin 3)
    (x : R3) : ‖kuDrift' A j x‖ ≤ a := by
  rw [kuDrift', norm_mul, Complex.norm_I, one_mul]; exact hA j x

theorem norm_kuZero_le {ζ : Fin 3 → ℂ} {s : ℝ} (hζ : IsCRZeta ζ s) {A : Fin 3 → R3 → ℂ}
    {q : R3 → ℂ} {a Q₀ : ℝ} (ha : 0 ≤ a) (hA : ∀ j x, ‖A j x‖ ≤ a) (hq : ∀ x, ‖q x‖ ≤ Q₀)
    (x : R3) : ‖kuZero A q ζ x‖ ≤ 3 * a ^ 2 + Q₀ + 12 * a * s := by
  have h1 : ∀ j, ‖A j x ^ 2‖ ≤ a ^ 2 := fun j ↦ by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hA j x) 2
  have h2 : ∀ j, ‖A j x * ζ j‖ ≤ a * (2 * s) := fun j ↦ by
    rw [norm_mul]; exact mul_le_mul (hA j x) (norm_zeta_le hζ j) (norm_nonneg _) ha
  have s1 : ‖∑ j, A j x ^ 2‖ ≤ 3 * a ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_three]; linarith [h1 0, h1 1, h1 2]
  have s2 : ‖∑ j, A j x * ζ j‖ ≤ 3 * (a * (2 * s)) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_three]; linarith [h2 0, h2 1, h2 2]
  have s3 : ‖2 * Complex.I * ∑ j, A j x * ζ j‖ ≤ 2 * (3 * (a * (2 * s))) := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left s2 (by norm_num)
  unfold kuZero
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) s3).trans ?_
  linarith [hq x]

/-- **Solvability from the adjoint Carleman estimate** (KU Prop. 2.3, in the Caro–Rogers
`X^{±1/2}_ζ` form). For `R > 0`, `a, Q₀ ≥ 0` there are `C ≥ 0`, `S ≥ 1` such that: for every CGO
vector `ζ` of size `s ≥ S`, bounded complex `A` (`|Aⱼ| ≤ a`) and `q` (`|q| ≤ Q₀`), and every
conjugate-linear `F` with `|F v| ≤ N ‖v‖_{X^{1/2}_ζ}` on Schwartz `v` vanishing off
`closedBall 0 R`, there are `r, G₁, G₂, G₃ ∈ L²(ℝ³)` with
* `‖r‖_{L²} ≤ s^{-1/2} C N` and `‖Gⱼ‖_{L²} ≤ 4 √s C N`,
* `∇r = G` weakly on `ℝ³`,
* `kuWeak ζ A q r G v̄ = F v` for every such `v`
(i.e. `e^{x·ζ} L_{A,q} e^{-x·ζ} r = F` against tests in the ball). -/
theorem exists_kuWeak_sol (R a Q₀ : ℝ) (hR : 0 < R) (ha : 0 ≤ a) (hQ : 0 ≤ Q₀) :
    ∃ C S : ℝ, 0 ≤ C ∧ 1 ≤ S ∧ ∀ (ζ : Fin 3 → ℂ) (s : ℝ), S ≤ s → IsCRZeta ζ s →
      ∀ (A : Fin 3 → R3 → ℂ) (q : R3 → ℂ), (∀ j, MemLp (A j) ⊤ volume) → MemLp q ⊤ volume →
      (∀ j x, ‖A j x‖ ≤ a) → (∀ x, ‖q x‖ ≤ Q₀) →
      ∀ (F : 𝓢(R3, ℂ) →ₗ⋆[ℂ] ℂ) (N : ℝ), 0 ≤ N →
      (∀ v : 𝓢(R3, ℂ), (∀ x : R3, R < ‖x‖ → v x = 0) → ‖F v‖ ≤ N * crX ζ s (1 / 2) v) →
      ∃ (r : L2) (G : Fin 3 → L2),
        ‖r‖ ≤ s ^ (-(1 / 2) : ℝ) * (C * N) ∧ (∀ j, ‖G j‖ ≤ 4 * Real.sqrt s * (C * N)) ∧
        (∀ φ, IsTest φ → ∀ j, ∫ x, r x * pd j φ x = -∫ x, G j x * φ x) ∧
        ∀ v : 𝓢(R3, ℂ), (∀ x : R3, R < ‖x‖ → v x = 0) →
          kuWeak ζ A q r (fun j x ↦ G j x) (fun x ↦ conj (v x)) = F v := by
  obtain ⟨C, S, hest⟩ := magCarlemanTarget R a (3 * a ^ 2 + Q₀) (12 * a) hR ha (by positivity)
    (by positivity)
  refine ⟨C, max S 1, hest.1, le_max_right _ _, ?_⟩
  intro ζ s hs hζ A q hAm hqm hA hq F N hN0 hF
  have hsS : S ≤ s := le_trans (le_max_left _ _) hs
  have hs1 : 1 ≤ s := le_trans (le_max_right _ _) hs
  -- the Riesz representatives, restricted to the tests supported in the ball
  set g : suppSub R →ₗ[ℂ] L2 := (kuRep ζ s hAm hqm).comp (suppSub R).subtype with hg
  -- `F` made linear
  set f : suppSub R →ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ conj (F v)
      map_add' := fun v w ↦ by simp
      map_smul' := fun c v ↦ by simp } with hf
  -- the adjoint estimate: `‖v‖_X ≤ C ‖g v‖`
  have hadj : ∀ v : suppSub R, crX ζ s (1 / 2) v ≤ C * ‖g v‖ := by
    rintro ⟨v, hv⟩
    refine magCarleman_adjoint hest ζ s hsS hζ (kuDrift A) (kuDrift' A) (kuZero A q ζ)
      (norm_kuDrift_le hA) (norm_kuDrift'_le hA) (norm_kuZero_le hζ ha hA hq) v hv _
      fun u ↦ ?_
    rw [← kuL_xJ hζ hs1 hAm hqm v u, ← inner_kuRep, ← norm_xJ]
    exact norm_inner_le_norm _ _
  have hfb : ∀ v, ‖f v‖ ≤ (N * C) * ‖g v‖ := by
    intro v
    have h1 : ‖f v‖ = ‖F v‖ := by simp [hf]
    rw [h1, mul_assoc]
    exact (hF v v.2).trans (mul_le_mul_of_nonneg_left (hadj v) hN0)
  obtain ⟨h, hh, hrep⟩ := exists_inner_rep g f (by positivity [hest.1]) hfb
  refine ⟨realU ζ s h, fun j ↦ realG ζ s j h, ?_, fun j ↦ ?_, fun φ hφ j ↦ ?_, fun v hv ↦ ?_⟩
  · refine (norm_realU_le hζ.1 h).trans ?_
    rw [mul_comm C N]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  · refine (norm_realG_le hζ hs1 j h).trans ?_
    rw [mul_comm C N]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  · exact realU_weakGrad hζ hs1 h hφ j
  · have hv' : v ∈ suppSub R := hv
    have h1 := hrep ⟨v, hv'⟩
    have h2 : F v = conj (f ⟨v, hv'⟩) := by simp [hf]
    rw [h2, h1, inner_conj_symm]
    change _ = ⟪kuRep ζ s hAm hqm v, h⟫_ℂ
    rw [inner_kuRep, kuL_apply]

/-- A global weak gradient restricts to `H¹(ball 0 R')` in the statement file's sense. -/
theorem hasWeakGradIn_of_global {r : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (R' : ℝ)
    (hr : MemLp r 2 volume) (hG : ∀ j, MemLp (G j) 2 volume)
    (hw : ∀ φ, IsTest φ → ∀ j, ∫ x, r x * pd j φ x = -∫ x, G j x * φ x) :
    HasWeakGradIn R' r G :=
  ⟨hr.restrict _, fun j ↦ (hG j).restrict _, fun φ hφ j ↦ hw φ ⟨hφ.1, hφ.2.1⟩ j⟩

/-- The Schwartz function `ψ̄` of a smooth compactly supported `ψ` (so `ψ = conj ∘ ψ̄` is of the
form the solvability theorem tests against). -/
def testConj {ψ : R3 → ℂ} (hψ : IsTest ψ) : 𝓢(R3, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun x ↦ conj (ψ x))
    (hψ.2.comp_left (map_zero (starRingEnd ℂ)))
    (Complex.conjCLE.toContinuousLinearMap.contDiff.comp hψ.1)

theorem testConj_apply {ψ : R3 → ℂ} (hψ : IsTest ψ) (x : R3) : testConj hψ x = conj (ψ x) := rfl

theorem conj_testConj {ψ : R3 → ℂ} (hψ : IsTest ψ) :
    (fun x ↦ conj (testConj hψ x)) = ψ := by
  funext x; rw [testConj_apply, Complex.conj_conj]

theorem testConj_support {R : ℝ} {ψ : R3 → ℂ} (hψ : IsTest ψ)
    (hsub : tsupport ψ ⊆ ball (0 : R3) R) (x : R3) (hx : R < ‖x‖) : testConj hψ x = 0 := by
  have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
    have := hsub h
    rw [mem_ball_zero_iff] at this
    linarith
  rw [testConj_apply, h0, map_zero]

end Solve

end MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D
