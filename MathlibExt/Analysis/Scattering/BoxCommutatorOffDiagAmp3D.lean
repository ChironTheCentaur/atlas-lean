/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D
public import MathlibExt.Analysis.Scattering.LaunchFormL2Localization3D

/-!
# The box commutator of an order `−1` kernel is `O(1/M²)` in `H^{-1/2}` (BR-11g-4, first piece)

`LaunchFormL2Localization3D` (BR-11g-2) splits a form over a partition `Σ_j χ_j² = 1`. The
commutator `Comm` it leaves has the extra factor `boxDefect χ x y = Σ_j (χ_j x − χ_j y)² / 2`, which
vanishes to second order on the diagonal. BR-11g-2 bounds `Comm` only in `L²`, and that cannot be
absorbed by a coercivity in `H^{-1/2}`. This file gives the `H^{-1/2}` bound for kernels written as
`a(x, y) |x − y|⁻²`, by putting the commutator in the class of `OffDiagonalSchurL2Global3D` (#1550).

## Main results

* `KernelAmp a a' A₀ A₁ D`: the amplitude of an order `−1` kernel, with `|a| ≤ A₀`,
  `|x − y| |∂ₓ a| ≤ A₁` off the diagonal, and `a = 0` for `|x − y| ≥ D`.
* `hasFDerivAt_boxDefect`, `norm_sum_sub_smul_le`, `boxDefect_le_sq`: if `Σ_j (χ_j x − χ_j y)² ≤
  L² |x − y|²` and `Σ_j |Dχ_j|² ≤ G²`, then `boxDefect ≤ L² |x − y|² / 2` and
  `|∂ₓ boxDefect| ≤ L G |x − y|` (Cauchy-Schwarz over `j`).
* `offDiagAmplitude_boxAmp`: `boxDefect · a` is an `OffDiagAmplitude` with
  `C₀ = L² D A₀ / 2` and `C₁ = D (L G A₀ + L² A₁ / 2)`.
* `abs_re_inner_boxAmp_le`: through #1550's `abs_re_inner_le`, the operator with kernel
  `boxDefect · a |x − y|⁻²` has `|Re⟨R f, f⟩| ≤ C ∫ |𝓕 f|² / √(λ + π²|ξ|²)` for Schwartz `f`.
* `abs_re_inner_boxAmp_le_inv_sq` (headline): if `L, G ≤ K / M`, the constant is
  `4πD² (√λ D A₀ / 2 + 2 A₀ + A₁ / 2) K² / M²`. So it is `O(1/M²)`.

## What is not proved

* `launchOp` (#1545) is not written here as a kernel `a(x, y) |x − y|⁻²`. That needs:
  * the change of variables `ζ = t (A e_θ, s)` after `s = l + α t` (a double cover, Jacobian
    `t² |det A|`);
  * the regularity of its amplitude, including on the axis where these coordinates are singular;
  * a cut-off of its Gaussian tail, because `KernelAmp` asks `a = 0` for `|x − y| ≥ D`. The
    cut-off changes the operator, so the tail must be bounded separately; it cannot be dropped.
* So `boxComm` of BR-11g-2 is NOT identified with `⟨R u, u⟩`, and its `H^{-1/2}` bound is NOT
  proved. That step and the three above are released.
* The partition is a hypothesis. `hL` should follow from `hG` (with `L = G`), but that is not
  proved here.
* This module does not prove `LensCapCoercivity`. Elsewhere in the library it is proved for the
  Euclidean metric (`lensCapCoercivity_euclid` in `FlatCapCoercivity3D`).

## References

No mathematical novelty is claimed. Localization with a commutator of second order is standard,
e.g. the IMS formula (H. L. Cycon, R. G. Froese, W. Kirsch, B. Simon, *Schrödinger Operators*,
Springer 1987, Theorem 3.2). Schur test: G. B. Folland, *Introduction to Partial Differential
Equations*, 2nd ed., Chapter 0.
-/

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D
open MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D
open MathlibExt.Analysis.Scattering.LaunchFormL2Localization3D
open MeasureTheory Real
open scoped ComplexInnerProductSpace

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.BoxCommutatorOffDiagAmp3D

/-- An amplitude for kernels `a(x, y) |x − y|⁻²` of order `−1`: bounded, `C¹` off the diagonal
with `|∂ₓ a| ≤ A₁ / |x − y|`, and zero for `|x − y| ≥ D`. -/
structure KernelAmp (a : E3 → E3 → ℝ) (a' : E3 → E3 → (E3 →L[ℝ] ℝ)) (A₀ A₁ D : ℝ) : Prop where
  D_pos : 0 < D
  A₀_nonneg : 0 ≤ A₀
  A₁_nonneg : 0 ≤ A₁
  meas : Measurable fun p : E3 × E3 => a p.1 p.2
  meas' : ∀ v, Measurable fun p : E3 × E3 => a' p.1 p.2 v
  deriv : ∀ x y, x ≠ y → HasFDerivAt (fun x => a x y) (a' x y) x
  le : ∀ x y, |a x y| ≤ A₀
  le' : ∀ x y, x ≠ y → ‖x - y‖ * ‖a' x y‖ ≤ A₁
  supp : ∀ x y, D ≤ ‖x - y‖ → a x y = 0 ∧ a' x y = 0

variable {ι : Type*} [Fintype ι]

/-- The amplitude of the box commutator: `boxDefect χ x y · a(x, y)`. -/
def boxAmp (χ : ι → E3 → ℝ) (a : E3 → E3 → ℝ) (x y : E3) : ℝ := boxDefect χ x y * a x y

/-- Its `x`-derivative. -/
def boxAmp' (χ : ι → E3 → ℝ) (χ' : ι → E3 → (E3 →L[ℝ] ℝ)) (a : E3 → E3 → ℝ)
    (a' : E3 → E3 → (E3 →L[ℝ] ℝ)) (x y : E3) : E3 →L[ℝ] ℝ :=
  boxDefect χ x y • a' x y + a x y • ∑ j, (χ j x - χ j y) • χ' j x

theorem boxDefect_symm (χ : ι → E3 → ℝ) (x y : E3) : boxDefect χ x y = boxDefect χ y x := by
  simp only [boxDefect]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

theorem hasFDerivAt_boxDefect {χ : ι → E3 → ℝ} {χ' : ι → E3 → (E3 →L[ℝ] ℝ)}
    (hχd : ∀ j x, HasFDerivAt (χ j) (χ' j x) x) (x y : E3) :
    HasFDerivAt (fun x => boxDefect χ x y) (∑ j, (χ j x - χ j y) • χ' j x) x := by
  have h : HasFDerivAt (fun x => ∑ j, (χ j x - χ j y) ^ 2)
      (∑ j, (2 * (χ j x - χ j y)) • χ' j x) x := by
    refine HasFDerivAt.fun_sum fun j _ => ?_
    have := ((hχd j x).sub_const (χ j y)).pow 2
    convert this using 1
    simp
  have h2 := h.const_smul (1 / 2 : ℝ)
  have e1 : (fun x => boxDefect χ x y) = fun x => (1 / 2 : ℝ) • ∑ j, (χ j x - χ j y) ^ 2 := by
    funext x; simp only [boxDefect, smul_eq_mul]; ring
  have e2 : (∑ j, (χ j x - χ j y) • χ' j x) =
      (1 / 2 : ℝ) • ∑ j, (2 * (χ j x - χ j y)) • χ' j x := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul]; congr 1; ring
  rw [e1, e2]
  exact h2

variable {χ : ι → E3 → ℝ} {χ' : ι → E3 → (E3 →L[ℝ] ℝ)} {L G : ℝ}

theorem norm_sum_sub_smul_le (hL0 : 0 ≤ L) (hG0 : 0 ≤ G)
    (hL : ∀ x y, ∑ j, (χ j x - χ j y) ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2)
    (hG : ∀ x, ∑ j, ‖χ' j x‖ ^ 2 ≤ G ^ 2) (x y : E3) :
    ‖∑ j, (χ j x - χ j y) • χ' j x‖ ≤ L * ‖x - y‖ * G := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |χ j x - χ j y|)
    (fun j => ‖χ' j x‖)
  simp only [sq_abs] at hcs
  have h1 : (∑ j, |χ j x - χ j y| * ‖χ' j x‖) ^ 2 ≤ (L * ‖x - y‖ * G) ^ 2 := by
    refine hcs.trans ?_
    rw [mul_pow, mul_pow]
    exact mul_le_mul (by simpa [mul_pow] using hL x y) (hG x) (by positivity) (by positivity)
  exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun j _ => by positivity) (by positivity)
    two_ne_zero).1 h1

theorem boxDefect_le_sq (hL : ∀ x y, ∑ j, (χ j x - χ j y) ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2)
    (x y : E3) : boxDefect χ x y ≤ L ^ 2 * ‖x - y‖ ^ 2 / 2 := by
  unfold boxDefect; linarith [hL x y]

/-- **The box commutator of an order `−1` kernel vanishes to first order more.** If `a` is a
`KernelAmp` and the partition has `Σ_j (χ_j x − χ_j y)² ≤ L² |x − y|²` and `Σ_j |Dχ_j|² ≤ G²`, then
`boxDefect · a` is an `OffDiagAmplitude` (#1550) with `C₀ = L² D A₀ / 2` and
`C₁ = D (L G A₀ + L² A₁ / 2)`. -/
theorem offDiagAmplitude_boxAmp {a : E3 → E3 → ℝ} {a' : E3 → E3 → (E3 →L[ℝ] ℝ)} {A₀ A₁ D : ℝ}
    (ha : KernelAmp a a' A₀ A₁ D) (hχm : ∀ j, Measurable (χ j))
    (hχd : ∀ j x, HasFDerivAt (χ j) (χ' j x) x) (hχ'm : ∀ j v, Measurable fun x => χ' j x v)
    (hL0 : 0 ≤ L) (hG0 : 0 ≤ G) (hL : ∀ x y, ∑ j, (χ j x - χ j y) ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2)
    (hG : ∀ x, ∑ j, ‖χ' j x‖ ^ 2 ≤ G ^ 2) :
    OffDiagAmplitude (boxAmp χ a) (boxAmp' χ χ' a a') (L ^ 2 * D * A₀ / 2)
      (D * (L * G * A₀ + L ^ 2 * A₁ / 2)) D where
  D_pos := ha.D_pos
  C₀_nonneg := by have := ha.D_pos.le; have := ha.A₀_nonneg; positivity
  C₁_nonneg := by have := ha.D_pos.le; have := ha.A₀_nonneg; have := ha.A₁_nonneg; positivity
  meas := by
    have hb : Measurable fun p : E3 × E3 => boxDefect χ p.1 p.2 := by
      unfold boxDefect
      refine Measurable.div_const (Finset.measurable_sum _ fun j _ => ?_) _
      exact (((hχm j).comp measurable_fst).sub ((hχm j).comp measurable_snd)).pow_const 2
    exact hb.mul ha.meas
  meas' v := by
    have hb : Measurable fun p : E3 × E3 => boxDefect χ p.1 p.2 := by
      unfold boxDefect
      refine Measurable.div_const (Finset.measurable_sum _ fun j _ => ?_) _
      exact (((hχm j).comp measurable_fst).sub ((hχm j).comp measurable_snd)).pow_const 2
    have e : (fun p : E3 × E3 => boxAmp' χ χ' a a' p.1 p.2 v) = fun p =>
        boxDefect χ p.1 p.2 * a' p.1 p.2 v +
          a p.1 p.2 * ∑ j, (χ j p.1 - χ j p.2) * χ' j p.1 v := by
      funext p; simp [boxAmp']
    rw [e]
    refine (hb.mul (ha.meas' v)).add (ha.meas.mul (Finset.measurable_sum _ fun j _ => ?_))
    exact (((hχm j).comp measurable_fst).sub ((hχm j).comp measurable_snd)).mul
      ((hχ'm j v).comp measurable_fst)
  deriv x y hxy := by
    exact (hasFDerivAt_boxDefect hχd x y).fun_mul (ha.deriv x y hxy)
  le x y := by
    have hD := ha.D_pos
    have hb0 := boxDefect_nonneg (χ := χ) x y
    have hb1 := boxDefect_le_sq hL x y
    have hA := ha.le x y
    have hA0 := ha.A₀_nonneg
    rcases le_or_gt D ‖x - y‖ with hf | hn
    · rw [boxAmp, (ha.supp x y hf).1, mul_zero, abs_zero]; positivity
    · rw [boxAmp, abs_mul, abs_of_nonneg hb0]
      have hr := norm_nonneg (x - y)
      have h1 : ‖x - y‖ ^ 2 ≤ D * ‖x - y‖ := by nlinarith
      calc boxDefect χ x y * |a x y| ≤ L ^ 2 * ‖x - y‖ ^ 2 / 2 * A₀ :=
            mul_le_mul hb1 hA (abs_nonneg _) (by positivity)
        _ ≤ L ^ 2 * D * A₀ / 2 * ‖x - y‖ := by
            have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ L ^ 2 * A₀ / 2)
            nlinarith
  le' x y hxy := by
    have hD := ha.D_pos
    rcases le_or_gt D ‖x - y‖ with hf | hn
    · rw [boxAmp', (ha.supp x y hf).1, (ha.supp x y hf).2, smul_zero, zero_smul, add_zero,
        norm_zero]
      have := ha.A₀_nonneg; have := ha.A₁_nonneg; positivity
    · have hb0 := boxDefect_nonneg (χ := χ) x y
      have hb1 := boxDefect_le_sq hL x y
      have hS := norm_sum_sub_smul_le hL0 hG0 hL hG x y
      have hA := ha.le x y
      have hA' := ha.le' x y hxy
      have hr := norm_nonneg (x - y)
      have hA0 := ha.A₀_nonneg
      have hA1 := ha.A₁_nonneg
      rw [boxAmp']
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hb0, Real.norm_eq_abs]
      have k1 : boxDefect χ x y * ‖a' x y‖ ≤ L ^ 2 * ‖x - y‖ / 2 * A₁ := by
        calc boxDefect χ x y * ‖a' x y‖ ≤ L ^ 2 * ‖x - y‖ ^ 2 / 2 * ‖a' x y‖ :=
              mul_le_mul_of_nonneg_right hb1 (norm_nonneg _)
          _ = L ^ 2 * ‖x - y‖ / 2 * (‖x - y‖ * ‖a' x y‖) := by ring
          _ ≤ L ^ 2 * ‖x - y‖ / 2 * A₁ := mul_le_mul_of_nonneg_left hA' (by positivity)
      have k2 : |a x y| * ‖∑ j, (χ j x - χ j y) • χ' j x‖ ≤ A₀ * (L * ‖x - y‖ * G) :=
        mul_le_mul hA hS (norm_nonneg _) hA0
      have k3 : L ^ 2 * ‖x - y‖ / 2 * A₁ ≤ L ^ 2 * D / 2 * A₁ := by
        have := mul_le_mul_of_nonneg_left hn.le (by positivity : 0 ≤ L ^ 2 / 2 * A₁)
        nlinarith
      have k4 : A₀ * (L * ‖x - y‖ * G) ≤ A₀ * (L * D * G) := by
        have := mul_le_mul_of_nonneg_left hn.le (by positivity : 0 ≤ A₀ * L * G)
        nlinarith
      nlinarith
  supp x y h := by
    obtain ⟨h1, h2⟩ := ha.supp x y h
    refine ⟨by rw [boxAmp, h1, mul_zero], ?_⟩
    rw [boxAmp', h1, h2, smul_zero, zero_smul, add_zero]

theorem boxAmp_transpose (a : E3 → E3 → ℝ) :
    (fun x y => boxAmp χ a y x) = boxAmp χ (fun x y => a y x) := by
  funext x y; rw [boxAmp, boxAmp, boxDefect_symm]

/-- **Headline: the box commutator is `O(L² + L G)` in `H^{-1/2}`.** For a kernel `a(x, y)|x − y|⁻²`
whose amplitude `a` and its transpose are `KernelAmp`s, the operator with kernel
`boxDefect χ x y · a(x, y) |x − y|⁻²` satisfies, for every Schwartz `f`,
`|Re⟨R f, f⟩| ≤ 4πD √(λ (D C₀)² + 3 (C₁ + 2 C₀)² / 4) ∫ |𝓕 f|² / √(λ + π²|ξ|²)` with
`C₀ = L² D A₀ / 2` and `C₁ = D (L G A₀ + L² A₁ / 2)`. For boxes of size `M`, `L, G ~ 1/M`, so the
constant is `O(1/M²)`. -/
theorem abs_re_inner_boxAmp_le {a : E3 → E3 → ℝ} {a' a₂' : E3 → E3 → (E3 →L[ℝ] ℝ)}
    {A₀ A₁ D : ℝ} (ha : KernelAmp a a' A₀ A₁ D) (ha₂ : KernelAmp (fun x y => a y x) a₂' A₀ A₁ D)
    (hχm : ∀ j, Measurable (χ j)) (hχd : ∀ j x, HasFDerivAt (χ j) (χ' j x) x)
    (hχ'm : ∀ j v, Measurable fun x => χ' j x v) (hL0 : 0 ≤ L) (hG0 : 0 ≤ G)
    (hL : ∀ x y, ∑ j, (χ j x - χ j y) ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2)
    (hG : ∀ x, ∑ j, ‖χ' j x‖ ^ 2 ≤ G ^ 2) {lam : ℝ} (hlam : 0 < lam) (f : SchwartzMap E3 ℂ) :
    |(⟪(offDiagAmplitude_boxAmp ha hχm hχd hχ'm hL0 hG0 hL hG).op (f.toLp 2), f.toLp 2⟫).re| ≤
      4 * π * D * √(lam * (D * (L ^ 2 * D * A₀ / 2)) ^ 2 +
        3 * (D * (L * G * A₀ + L ^ 2 * A₁ / 2) + 2 * (L ^ 2 * D * A₀ / 2)) ^ 2 / 4) *
        ∫ ξ, ‖FourierTransform.fourier (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ := by
  have h₂ := offDiagAmplitude_boxAmp ha₂ hχm hχd hχ'm hL0 hG0 hL hG
  rw [← boxAmp_transpose] at h₂
  exact (offDiagAmplitude_boxAmp ha hχm hχd hχ'm hL0 hG0 hL hG).abs_re_inner_le h₂ hlam f

theorem sqrt_le_add {lam X Y : ℝ} (hlam : 0 ≤ lam) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    √(lam * X ^ 2 + 3 * Y ^ 2 / 4) ≤ √lam * X + Y := by
  rw [Real.sqrt_le_left (by positivity)]
  have := Real.sq_sqrt hlam
  nlinarith [Real.sqrt_nonneg lam, mul_nonneg (Real.sqrt_nonneg lam) (mul_nonneg hX hY)]

/-- **`O(1/M²)`.** If `L ≤ K / M` and `G ≤ K / M`, the box commutator satisfies
`|Re⟨R f, f⟩| ≤ (B K² / M²) ∫ |𝓕 f|² / √(λ + π²|ξ|²)` with
`B = 4πD² (√λ D A₀ / 2 + 2 A₀ + A₁ / 2)`, which does not depend on `M` or on the partition. -/
theorem abs_re_inner_boxAmp_le_inv_sq {a : E3 → E3 → ℝ} {a' a₂' : E3 → E3 → (E3 →L[ℝ] ℝ)}
    {A₀ A₁ D : ℝ} (ha : KernelAmp a a' A₀ A₁ D) (ha₂ : KernelAmp (fun x y => a y x) a₂' A₀ A₁ D)
    (hχm : ∀ j, Measurable (χ j)) (hχd : ∀ j x, HasFDerivAt (χ j) (χ' j x) x)
    (hχ'm : ∀ j v, Measurable fun x => χ' j x v) (hL0 : 0 ≤ L) (hG0 : 0 ≤ G)
    (hL : ∀ x y, ∑ j, (χ j x - χ j y) ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2)
    (hG : ∀ x, ∑ j, ‖χ' j x‖ ^ 2 ≤ G ^ 2) {K M : ℝ} (hLK : L ≤ K / M)
    (hGK : G ≤ K / M) {lam : ℝ} (hlam : 0 < lam) (f : SchwartzMap E3 ℂ) :
    |(⟪(offDiagAmplitude_boxAmp ha hχm hχd hχ'm hL0 hG0 hL hG).op (f.toLp 2), f.toLp 2⟫).re| ≤
      4 * π * D ^ 2 * (√lam * D * A₀ / 2 + 2 * A₀ + A₁ / 2) * K ^ 2 / M ^ 2 *
        ∫ ξ, ‖FourierTransform.fourier (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ := by
  refine (abs_re_inner_boxAmp_le ha ha₂ hχm hχd hχ'm hL0 hG0 hL hG hlam f).trans ?_
  have hD := ha.D_pos
  have hA0 := ha.A₀_nonneg
  have hA1 := ha.A₁_nonneg
  have hI : 0 ≤ ∫ ξ, ‖FourierTransform.fourier (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ :=
    integral_nonneg fun ξ => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  refine mul_le_mul_of_nonneg_right ?_ hI
  have hK : 0 ≤ K / M := hL0.trans hLK
  have hL2 : L ^ 2 ≤ (K / M) ^ 2 := pow_le_pow_left₀ hL0 hLK 2
  have hLG : L * G ≤ (K / M) ^ 2 := by rw [sq]; exact mul_le_mul hLK hGK hG0 hK
  have hs := sqrt_le_add hlam.le (X := D * (L ^ 2 * D * A₀ / 2))
    (Y := D * (L * G * A₀ + L ^ 2 * A₁ / 2) + 2 * (L ^ 2 * D * A₀ / 2)) (by positivity)
    (by positivity)
  have hsl := Real.sqrt_nonneg lam
  have e : (K / M) ^ 2 = K ^ 2 / M ^ 2 := div_pow K M 2
  calc 4 * π * D * √(lam * (D * (L ^ 2 * D * A₀ / 2)) ^ 2 +
        3 * (D * (L * G * A₀ + L ^ 2 * A₁ / 2) + 2 * (L ^ 2 * D * A₀ / 2)) ^ 2 / 4)
      ≤ 4 * π * D * (√lam * (D * (L ^ 2 * D * A₀ / 2)) +
        (D * (L * G * A₀ + L ^ 2 * A₁ / 2) + 2 * (L ^ 2 * D * A₀ / 2))) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 4 * π * D ^ 2 * ((√lam * D * A₀ / 2 + A₀) * L ^ 2 + A₀ * (L * G) + A₁ / 2 * L ^ 2) := by
        ring
    _ ≤ 4 * π * D ^ 2 * ((√lam * D * A₀ / 2 + A₀) * (K / M) ^ 2 + A₀ * (K / M) ^ 2 +
        A₁ / 2 * (K / M) ^ 2) := by
        gcongr
    _ = _ := by rw [e]; ring

end MathlibExt.Analysis.Scattering.BoxCommutatorOffDiagAmp3D
