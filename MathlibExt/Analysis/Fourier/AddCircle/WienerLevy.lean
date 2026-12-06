/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Fourier.AddCircle
public import MathlibExt.Analysis.Fourier.AddCircle.WienerOneOverF
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Wiener–Lévy theorem (analytic functional calculus on the Wiener algebra)

This file proves the Wiener–Lévy theorem (`wiener_levy_analytic_calculus`, Knill §226): if
`f : C(AddCircle T, ℂ)` has absolutely summable Fourier coefficients (`InWienerAlgebra f`) and
`φ : ℂ → ℂ` is analytic on an open neighborhood `U` of `Set.range f`, then `φ ∘ f` also has
absolutely summable Fourier coefficients.

## Proof outline

1. **Wiener norm submultiplicativity and local Neumann bound**: using
   `fourierCoeff_eq_of_hasSum_of_summable_norm`, we establish submultiplicativity of the `ℓ¹`
   Fourier norm `wienerNorm (u * v) ≤ wienerNorm u * wienerNorm v`. Combined with
   `wiener_inverse_closed` from `MathlibExt.Analysis.Fourier.AddCircle.WienerOneOverF`, a short
   geometric-series argument yields the local resolvent norm bound
   `wienerNorm ((z₁ - f)⁻¹) ≤ 2 * wienerNorm ((z₀ - f)⁻¹)` whenever
   `‖z₁ - z₀‖ * wienerNorm ((z₀ - f)⁻¹) ≤ 1 / 2`, hence uniform boundedness of
   `t ↦ wienerNorm ((γ t - f)⁻¹)` along any compact segment `γ([a, b])` disjoint from `range f`.
2. **Fubini closure under resolvent contour integrals**: swapping `fourierCoeff` and
   `intervalIntegral` via `MeasureTheory.integral_integral_swap` shows that for any continuous
   segment `γ : [a, b] → ℂ \ range f` and continuous weight `ψ`, the function
   `x ↦ ∫ t in a..b, ψ t * (γ t - f x)⁻¹` lies in `InWienerAlgebra`.
3. **Cauchy's integral formula on rectangles and square grids**: combining
   `Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable` applied to the
   removable-singularity quotient `(φ ζ - φ c) / (ζ - c)` with the explicit elementary evaluation
   `rectBoundaryIntegral (fun ζ => (ζ - c)⁻¹) = 2 * π * I` (via `Real.log` and `Real.arctan`)
   yields Cauchy's integral formula on any closed rectangle. Summing over a finite grid of small
   squares covering `range f` cancels all interior edges, leaving finitely many horizontal and
   vertical boundary segments disjoint from `range f`.
4. **Conclusion**: each boundary-segment integral lies in `InWienerAlgebra` by Step 2, so their
   finite linear combination `(2 * π * I)⁻¹ * ∑ ... = φ ∘ f` lies in `InWienerAlgebra`.

## References

* P. Lévy, *Sur la convergence absolue des séries de Fourier*, Compositio Math. 1 (1935), 1–14.
* N. Wiener, *Tauberian theorems*, Ann. of Math. 33 (1932), 1–100.
-/

@[expose] public section

namespace MathlibExt.Analysis.Fourier.AddCircle.WienerLevy

open _root_.AddCircle (haarAddCircle)
open Complex Filter Finset MeasureTheory Set Topology
open scoped Real Interval
open MathlibExt.Analysis.WienerOneOverFWanted.Analysis.WienerOneOverF

noncomputable section

/-! ### 1. Wiener norm submultiplicativity and local Neumann resolvent bound -/

section WienerAlgebraHelpers

variable {T : ℝ} [Fact (0 < T)]

/-- The `ℓ¹` Fourier norm `∑' n, ‖fourierCoeff f n‖` of a continuous function on `AddCircle T`. -/
def wienerNorm (f : C(AddCircle T, ℂ)) : ℝ :=
  ∑' n : ℤ, ‖fourierCoeff f n‖

theorem wienerNorm_nonneg (f : C(AddCircle T, ℂ)) : 0 ≤ wienerNorm f :=
  tsum_nonneg fun _ => norm_nonneg _

theorem inWienerAlgebra_iff_summable_norm (f : C(AddCircle T, ℂ)) :
    InWienerAlgebra f ↔ Summable (fun n : ℤ => ‖fourierCoeff f n‖) :=
  ⟨fun h => h.norm, fun h => h.of_norm⟩

theorem inWienerAlgebra_const (c : ℂ) :
    InWienerAlgebra (ContinuousMap.const (AddCircle T) c) := by
  refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
  have hn0 : n ≠ 0 := by simpa using hn
  change fourierCoeff (fun _ : AddCircle T => c) n = 0
  rw [fourierCoeff_const]
  simp [hn0]

theorem inWienerAlgebra_add {u v : C(AddCircle T, ℂ)}
    (hu : InWienerAlgebra u) (hv : InWienerAlgebra v) :
    InWienerAlgebra (u + v) := by
  have h : fourierCoeff (u + v) = fun n => fourierCoeff u n + fourierCoeff v n :=
    fourierCoeff.add (u.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (v.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
  rw [InWienerAlgebra, h]
  exact hu.add hv

theorem inWienerAlgebra_smul (c : ℂ) {u : C(AddCircle T, ℂ)} (hu : InWienerAlgebra u) :
    InWienerAlgebra (c • u) := by
  have h : fourierCoeff (c • u) = fun n => c * fourierCoeff u n := by
    ext n
    exact fourierCoeff.const_mul u c n
  rw [InWienerAlgebra, h]
  exact hu.mul_left c

theorem inWienerAlgebra_neg {u : C(AddCircle T, ℂ)} (hu : InWienerAlgebra u) :
    InWienerAlgebra (-u) := by
  have : -u = (-1 : ℂ) • u := by ext x; simp
  rw [this]
  exact inWienerAlgebra_smul (-1) hu

theorem inWienerAlgebra_sub {u v : C(AddCircle T, ℂ)}
    (hu : InWienerAlgebra u) (hv : InWienerAlgebra v) :
    InWienerAlgebra (u - v) := by
  rw [sub_eq_add_neg]
  exact inWienerAlgebra_add hu (inWienerAlgebra_neg hv)

theorem inWienerAlgebra_sum {ι : Type*} (s : Finset ι) (u : ι → C(AddCircle T, ℂ))
    (hu : ∀ i ∈ s, InWienerAlgebra (u i)) :
    InWienerAlgebra (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inWienerAlgebra_const (T := T) 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inWienerAlgebra_add (hu a (mem_insert_self a s))
      (ih fun i hi => hu i (mem_insert_of_mem hi))

theorem wienerNorm_add_le {u v : C(AddCircle T, ℂ)}
    (hu : InWienerAlgebra u) (hv : InWienerAlgebra v) :
    wienerNorm (u + v) ≤ wienerNorm u + wienerNorm v := by
  have h : ∀ n, fourierCoeff (u + v) n = fourierCoeff u n + fourierCoeff v n := fun n =>
    congrFun (fourierCoeff.add
      (u.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (v.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))) n
  calc wienerNorm (u + v)
      = ∑' n, ‖fourierCoeff u n + fourierCoeff v n‖ := tsum_congr fun n => by rw [h n]
    _ ≤ ∑' n, (‖fourierCoeff u n‖ + ‖fourierCoeff v n‖) :=
        Summable.tsum_le_tsum (fun n => norm_add_le _ _) (by
          simpa only [h] using (inWienerAlgebra_add hu hv).norm) (hu.norm.add hv.norm)
    _ = wienerNorm u + wienerNorm v := hu.norm.tsum_add hv.norm

theorem wienerNorm_smul (c : ℂ) (u : C(AddCircle T, ℂ)) :
    wienerNorm (c • u) = ‖c‖ * wienerNorm u := by
  have h : ∀ n, ‖fourierCoeff (c • u) n‖ = ‖c‖ * ‖fourierCoeff u n‖ := fun n => by
    rw [show fourierCoeff (c • u) n = c * fourierCoeff u n from fourierCoeff.const_mul u c n,
      norm_mul]
  simp only [wienerNorm, h, tsum_mul_left]

theorem wienerNorm_sum_le {ι : Type*} (s : Finset ι) (u : ι → C(AddCircle T, ℂ))
    (hu : ∀ i ∈ s, InWienerAlgebra (u i)) :
    wienerNorm (∑ i ∈ s, u i) ≤ ∑ i ∈ s, wienerNorm (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, wienerNorm]
    have h0 : ∀ n : ℤ, fourierCoeff (0 : AddCircle T → ℂ) n = 0 := fun n => by
      change fourierCoeff (fun _ : AddCircle T => (0 : ℂ)) n = 0
      rw [fourierCoeff_const]
      simp
    simp only [ContinuousMap.coe_zero, h0, norm_zero, tsum_zero, le_rfl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine (wienerNorm_add_le (hu a (mem_insert_self a s))
      (inWienerAlgebra_sum s u fun i hi => hu i (mem_insert_of_mem hi))).trans ?_
    gcongr
    exact ih fun i hi => hu i (mem_insert_of_mem hi)

theorem norm_apply_le_wienerNorm {u : C(AddCircle T, ℂ)} (hu : InWienerAlgebra u)
    (x : AddCircle T) : ‖u x‖ ≤ wienerNorm u := by
  have hpt := has_pointwise_sum_fourier_series_of_summable hu x
  have hnorm : Summable (fun n : ℤ => ‖fourierCoeff u n • fourier (T := T) n x‖) := by
    simpa [norm_smul] using hu.norm
  calc ‖u x‖ = ‖∑' n, fourierCoeff u n • fourier (T := T) n x‖ := by rw [hpt.tsum_eq]
    _ ≤ ∑' n, ‖fourierCoeff u n • fourier (T := T) n x‖ := norm_tsum_le_tsum_norm hnorm
    _ = wienerNorm u := tsum_congr fun n => by simp

private def addPairEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1 + p.2, p.1)
  invFun q := (q.2, q.1 - q.2)
  left_inv := fun ⟨a, b⟩ => Prod.ext rfl (by simp)
  right_inv := fun ⟨n, k⟩ => Prod.ext (by ring) rfl

theorem inWienerAlgebra_mul_and_norm_le {u v : C(AddCircle T, ℂ)}
    (hu : InWienerAlgebra u) (hv : InWienerAlgebra v) :
    InWienerAlgebra (u * v) ∧ wienerNorm (u * v) ≤ wienerNorm u * wienerNorm v := by
  let F : ℤ × ℤ → ℂ := fun p => fourierCoeff u p.1 * fourierCoeff v p.2
  have hF_norm : Summable (fun p : ℤ × ℤ => ‖F p‖) := by
    have hmul : Summable (fun p : ℤ × ℤ => ‖fourierCoeff u p.1‖ * ‖fourierCoeff v p.2‖) :=
      Summable.mul_of_nonneg hu.norm hv.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    exact hmul.congr fun p => (norm_mul _ _).symm
  have hG_norm : Summable (fun q : ℤ × ℤ => ‖F (addPairEquiv.symm q)‖) :=
    addPairEquiv.symm.summable_iff.2 hF_norm
  have hrow_norm : ∀ n : ℤ, Summable (fun k : ℤ => ‖F (addPairEquiv.symm (n, k))‖) :=
    fun n => hG_norm.comp_injective fun k₁ k₂ h => by simpa using h
  let c : ℤ → ℂ := fun n => ∑' k : ℤ, F (addPairEquiv.symm (n, k))
  have houter_norm : Summable (fun n : ℤ => ∑' k : ℤ, ‖F (addPairEquiv.symm (n, k))‖) :=
    (hG_norm.hasSum.prod_fiberwise fun n => (hrow_norm n).hasSum).summable
  have hc_le : ∀ n, ‖c n‖ ≤ ∑' k : ℤ, ‖F (addPairEquiv.symm (n, k))‖ := fun n =>
    norm_tsum_le_tsum_norm (hrow_norm n)
  have hc_norm : Summable (fun n : ℤ => ‖c n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hc_le houter_norm
  have hcoeff : fourierCoeff (u * v) = c := by
    refine fourierCoeff_eq_of_hasSum_of_summable_norm (fun x => ?_) hc_norm
    have hux := has_pointwise_sum_fourier_series_of_summable hu x
    have hvx := has_pointwise_sum_fourier_series_of_summable hv x
    have hprod_summ : Summable (fun p : ℤ × ℤ =>
        (fourierCoeff u p.1 • fourier (T := T) p.1 x) *
          (fourierCoeff v p.2 • fourier (T := T) p.2 x)) :=
      Summable.of_norm (hF_norm.congr fun p => by simp [F])
    have hprod : HasSum (fun p : ℤ × ℤ =>
        (fourierCoeff u p.1 • fourier (T := T) p.1 x) *
          (fourierCoeff v p.2 • fourier (T := T) p.2 x)) (u x * v x) :=
      hux.mul hvx hprod_summ
    have hprod' : HasSum (fun q : ℤ × ℤ =>
        fourier (T := T) q.1 x • F (addPairEquiv.symm q)) ((u * v) x) := by
      have h1 := addPairEquiv.symm.hasSum_iff.2 hprod
      refine h1.congr_fun fun ⟨n, k⟩ => ?_
      change fourier (T := T) n x * (fourierCoeff u k * fourierCoeff v (n - k)) =
        (fourierCoeff u k * fourier (T := T) k x) *
          (fourierCoeff v (n - k) * fourier (T := T) (n - k) x)
      have hadd : fourier (T := T) k x * fourier (T := T) (n - k) x = fourier (T := T) n x := by
        rw [← fourier_add, add_sub_cancel]
      calc fourier (T := T) n x * (fourierCoeff u k * fourierCoeff v (n - k))
          = (fourier (T := T) k x * fourier (T := T) (n - k) x) *
              (fourierCoeff u k * fourierCoeff v (n - k)) := by rw [hadd]
        _ = (fourierCoeff u k * fourier (T := T) k x) *
              (fourierCoeff v (n - k) * fourier (T := T) (n - k) x) := by ring
    have hinner : ∀ n : ℤ, HasSum (fun k : ℤ => fourier (T := T) n x • F (addPairEquiv.symm (n, k)))
        (fourier (T := T) n x • c n) := fun n =>
      ((hrow_norm n).of_norm.hasSum).const_smul (fourier (T := T) n x)
    exact hprod'.prod_fiberwise hinner
  refine ⟨by rw [InWienerAlgebra, hcoeff]; exact hc_norm.of_norm, ?_⟩
  rw [wienerNorm, hcoeff]
  have hprod_norm : HasSum (fun p : ℤ × ℤ => ‖fourierCoeff u p.1‖ * ‖fourierCoeff v p.2‖)
      (wienerNorm u * wienerNorm v) :=
    hu.norm.hasSum.mul hv.norm.hasSum
      (Summable.mul_of_nonneg hu.norm hv.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
  calc ∑' n, ‖c n‖
      ≤ ∑' n, ∑' k, ‖F (addPairEquiv.symm (n, k))‖ :=
        hc_norm.tsum_le_tsum hc_le houter_norm
    _ = ∑' q : ℤ × ℤ, ‖F (addPairEquiv.symm q)‖ := (hG_norm.tsum_prod' hrow_norm).symm
    _ = ∑' p : ℤ × ℤ, ‖F p‖ := addPairEquiv.symm.tsum_eq (fun p => ‖F p‖)
    _ = ∑' p : ℤ × ℤ, ‖fourierCoeff u p.1‖ * ‖fourierCoeff v p.2‖ :=
        tsum_congr fun p => norm_mul _ _
    _ = wienerNorm u * wienerNorm v := hprod_norm.tsum_eq

theorem inWienerAlgebra_pow_and_norm_le {u : C(AddCircle T, ℂ)} (hu : InWienerAlgebra u) :
    ∀ k : ℕ, InWienerAlgebra (u ^ (k + 1)) ∧ wienerNorm (u ^ (k + 1)) ≤ wienerNorm u ^ (k + 1)
  | 0 => by simp only [zero_add, pow_one]; exact ⟨hu, le_rfl⟩
  | k + 1 => by
    obtain ⟨ihm, ihn⟩ := inWienerAlgebra_pow_and_norm_le hu k
    have hpow : u ^ (k + 2) = u ^ (k + 1) * u := pow_succ u (k + 1)
    rw [hpow]
    obtain ⟨hm, hn⟩ := inWienerAlgebra_mul_and_norm_le ihm hu
    refine ⟨hm, hn.trans ?_⟩
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ihn (wienerNorm_nonneg u)

/-- **Local Neumann resolvent bound**: if `r₀ = (z₀ - f)⁻¹ ∈ A(𝕋)` and
`‖z₁ - z₀‖ * ‖r₀‖_A ≤ 1 / 2`, then `r₁ = (z₁ - f)⁻¹ ∈ A(𝕋)` with `‖r₁‖_A ≤ 2 * ‖r₀‖_A`. -/
theorem wienerNorm_inv_sub_le_two_mul {f r₀ r₁ : C(AddCircle T, ℂ)} (hr₀ : InWienerAlgebra r₀)
    {z₀ z₁ : ℂ} (hr₀_eq : ∀ x, r₀ x = (z₀ - f x)⁻¹) (hr₁_eq : ∀ x, r₁ x = (z₁ - f x)⁻¹)
    (hz₀_ne : ∀ x, z₀ - f x ≠ 0) (hz₁_ne : ∀ x, z₁ - f x ≠ 0)
    (hsmall : ‖z₁ - z₀‖ * wienerNorm r₀ ≤ 1 / 2) :
    InWienerAlgebra r₁ ∧ wienerNorm r₁ ≤ 2 * wienerNorm r₀ := by
  set δ : ℂ := z₁ - z₀
  let S : ℕ → C(AddCircle T, ℂ) := fun N =>
    ∑ k ∈ range N, ((-δ) ^ k) • (r₀ ^ (k + 1))
  have hS_wiener : ∀ N, InWienerAlgebra (S N) := fun N =>
    inWienerAlgebra_sum (range N) _ fun k _ =>
      inWienerAlgebra_smul _ (inWienerAlgebra_pow_and_norm_le hr₀ k).1
  have hS_norm : ∀ N, wienerNorm (S N) ≤ 2 * wienerNorm r₀ := by
    intro N
    calc wienerNorm (S N)
        ≤ ∑ k ∈ range N, wienerNorm (((-δ) ^ k) • (r₀ ^ (k + 1))) :=
          wienerNorm_sum_le (range N) _ fun k _ =>
            inWienerAlgebra_smul _ (inWienerAlgebra_pow_and_norm_le hr₀ k).1
      _ = ∑ k ∈ range N, ‖δ‖ ^ k * wienerNorm (r₀ ^ (k + 1)) := by
          refine sum_congr rfl fun k _ => ?_
          rw [wienerNorm_smul, norm_pow, norm_neg]
      _ ≤ ∑ k ∈ range N, ‖δ‖ ^ k * wienerNorm r₀ ^ (k + 1) :=
          sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (inWienerAlgebra_pow_and_norm_le hr₀ k).2 (by positivity)
      _ = wienerNorm r₀ * ∑ k ∈ range N, (‖δ‖ * wienerNorm r₀) ^ k := by
          rw [mul_sum]
          refine sum_congr rfl fun k _ => ?_
          rw [mul_pow, pow_succ]
          ring
      _ ≤ wienerNorm r₀ * ∑ k ∈ range N, ((1 : ℝ) / 2) ^ k := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (wienerNorm_nonneg r₀)
          exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg δ) (wienerNorm_nonneg r₀)) hsmall k
      _ ≤ wienerNorm r₀ * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (wienerNorm_nonneg r₀)
          rw [geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]
          have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ N := by positivity
          have heq : (((1 : ℝ) / 2) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * ((1 : ℝ) / 2) ^ N := by ring
          linarith
      _ = 2 * wienerNorm r₀ := mul_comm _ _
  have hS_unif : ∀ N x, ‖S N x - r₁ x‖ ≤ 2 * wienerNorm r₀ * ((1 : ℝ) / 2) ^ N := by
    intro N x
    set q : ℂ := -δ * r₀ x
    have hq_le : ‖q‖ ≤ 1 / 2 := by
      calc ‖q‖ = ‖δ‖ * ‖r₀ x‖ := by simp [q]
        _ ≤ ‖δ‖ * wienerNorm r₀ :=
            mul_le_mul_of_nonneg_left (norm_apply_le_wienerNorm hr₀ x) (norm_nonneg δ)
        _ ≤ 1 / 2 := hsmall
    have h1q_ge : (1 : ℝ) / 2 ≤ ‖1 - q‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) q
      rw [norm_one] at htri
      linarith
    have h1q_ne : (1 : ℂ) - q ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h1q_ge
      norm_num at h1q_ge
    have hq_ne : q ≠ 1 := fun h => h1q_ne (sub_eq_zero.mpr h.symm)
    have hgeom : ∑ k ∈ range N, q ^ k = (1 - q ^ N) / (1 - q) := by
      rw [geom_sum_eq hq_ne, div_eq_div_iff (sub_ne_zero.mpr hq_ne) h1q_ne]
      ring
    have hr1_eq' : r₁ x = r₀ x / (1 - q) := by
      rw [hr₁_eq x, hr₀_eq x, eq_div_iff h1q_ne]
      have h1q_val : 1 - q = (z₁ - f x) * (z₀ - f x)⁻¹ := by
        simp only [q, δ, hr₀_eq x]
        field_simp [hz₀_ne x]
        ring
      rw [h1q_val, ← mul_assoc, inv_mul_cancel₀ (hz₁_ne x), one_mul]
    have hSx : S N x = r₀ x * ∑ k ∈ range N, q ^ k := by
      simp only [S, ContinuousMap.coe_sum, ContinuousMap.coe_smul, ContinuousMap.coe_pow,
        Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [q, mul_pow, pow_succ]
      ring
    have hdiff : S N x - r₁ x = -(r₀ x * q ^ N) / (1 - q) := by
      rw [hSx, hr1_eq', hgeom]
      field_simp [h1q_ne]
      ring
    rw [hdiff, norm_div, norm_neg, norm_mul, norm_pow]
    calc ‖r₀ x‖ * ‖q‖ ^ N / ‖1 - q‖
        ≤ wienerNorm r₀ * ((1 : ℝ) / 2) ^ N / (1 / 2) := by
          refine div_le_div₀ (mul_nonneg (wienerNorm_nonneg r₀) (by positivity)) ?_
            (by norm_num) h1q_ge
          exact mul_le_mul (norm_apply_le_wienerNorm hr₀ x)
            (pow_le_pow_left₀ (norm_nonneg q) hq_le N) (by positivity) (wienerNorm_nonneg r₀)
      _ = 2 * wienerNorm r₀ * ((1 : ℝ) / 2) ^ N := by ring
  have hcoeff_tendsto : ∀ n : ℤ,
      Tendsto (fun N => ‖fourierCoeff (S N) n‖) atTop (𝓝 ‖fourierCoeff r₁ n‖) := by
    intro n
    have hlim : Tendsto (fun N => fourierCoeff (S N) n) atTop (𝓝 (fourierCoeff r₁ n)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hpow0 : Tendsto (fun N : ℕ => 2 * wienerNorm r₀ * ((1 : ℝ) / 2) ^ N) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 : ℝ) / 2 < 1)).const_mul (2 * wienerNorm r₀)
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 hpow0 ε hε)
      refine ⟨N₀, fun N hN => ?_⟩
      rw [dist_eq_norm]
      have hsub : fourierCoeff (S N) n - fourierCoeff r₁ n =
          fourierCoeff (fun x => S N x - r₁ x) n := by
        have h1 := congrFun (fourierCoeff.add
          ((S N).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
          ((-r₁).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))) n
        have hneg_fn : (⇑(-r₁) : AddCircle T → ℂ) = fun x => (-1 : ℂ) * r₁ x := by
          funext x; simp
        have hneg : fourierCoeff ⇑(-r₁) n = -fourierCoeff ⇑r₁ n := by
          rw [hneg_fn, fourierCoeff.const_mul r₁ (-1) n, neg_one_mul]
        have heq_fn : (⇑(S N) + ⇑(-r₁) : AddCircle T → ℂ) = fun x => S N x - r₁ x := by
          funext x; simp [sub_eq_add_neg]
        rw [heq_fn] at h1
        rw [h1, Pi.add_apply, hneg, sub_eq_add_neg]
      rw [hsub]
      have hle : ‖fourierCoeff (fun x => S N x - r₁ x) n‖ ≤
          2 * wienerNorm r₀ * ((1 : ℝ) / 2) ^ N := by
        calc ‖fourierCoeff (fun x => S N x - r₁ x) n‖
            = ‖∫ x : AddCircle T, fourier (-n) x • (S N x - r₁ x) ∂haarAddCircle‖ := rfl
          _ ≤ ∫ x : AddCircle T, ‖fourier (-n) x • (S N x - r₁ x)‖ ∂haarAddCircle :=
              norm_integral_le_integral_norm _
          _ = ∫ x : AddCircle T, ‖S N x - r₁ x‖ ∂haarAddCircle :=
              integral_congr_ae (Eventually.of_forall fun x => by simp)
          _ ≤ ∫ _x : AddCircle T, (2 * wienerNorm r₀ * ((1 : ℝ) / 2) ^ N) ∂haarAddCircle :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                (integrable_const _) (Eventually.of_forall fun x => hS_unif N x)
          _ = 2 * wienerNorm r₀ * ((1 : ℝ) / 2) ^ N := by simp
      have hlt : 2 * wienerNorm r₀ * ((1 : ℝ) / 2) ^ N < ε := by
        have := hN₀ N hN
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := wienerNorm_nonneg r₀; positivity)]
          at this
        exact this
      exact hle.trans_lt hlt
    exact hlim.norm
  have hfin_bound : ∀ F : Finset ℤ, ∑ n ∈ F, ‖fourierCoeff r₁ n‖ ≤ 2 * wienerNorm r₀ := by
    intro F
    have hsum_tendsto : Tendsto (fun N => ∑ n ∈ F, ‖fourierCoeff (S N) n‖) atTop
        (𝓝 (∑ n ∈ F, ‖fourierCoeff r₁ n‖)) :=
      tendsto_finsetSum F fun n _ => hcoeff_tendsto n
    refine le_of_tendsto hsum_tendsto (Eventually.of_forall fun N => ?_)
    exact ((hS_wiener N).norm.sum_le_tsum F (fun _ _ => norm_nonneg _)).trans (hS_norm N)
  have hr1_norm : Summable (fun n : ℤ => ‖fourierCoeff r₁ n‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) hfin_bound
  exact ⟨hr1_norm.of_norm, hr1_norm.tsum_le_of_sum_le hfin_bound⟩

/-- Uniform bound on `wienerNorm ((γ t - f)⁻¹)` along any compact interval `[a, b]` on which `γ`
avoids `Set.range f`. -/
theorem exists_bound_wienerNorm_inv_on_Icc {f : C(AddCircle T, ℂ)} (hf : InWienerAlgebra f)
    {a b : ℝ} {γ : ℝ → ℂ} (hγ : Continuous γ)
    (hne : ∀ t ∈ Icc a b, ∀ x : AddCircle T, γ t - f x ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b,
      ∀ g : C(AddCircle T, ℂ), (∀ x, g x = (γ t - f x)⁻¹) →
        InWienerAlgebra g ∧ wienerNorm g ≤ M := by
  have hloc : ∀ t ∈ Icc a b, ∃ U ∈ 𝓝 t, ∃ M : ℝ, 0 ≤ M ∧
      ∀ s ∈ U ∩ Icc a b, ∀ g : C(AddCircle T, ℂ), (∀ x, g x = (γ s - f x)⁻¹) →
        InWienerAlgebra g ∧ wienerNorm g ≤ M := by
    intro t ht
    have hsub : InWienerAlgebra (ContinuousMap.const (AddCircle T) (γ t) - f) :=
      inWienerAlgebra_sub (inWienerAlgebra_const (γ t)) hf
    obtain ⟨r₀, hr₀_eq, hr₀_mem⟩ := wiener_inverse_closed
      (ContinuousMap.const (AddCircle T) (γ t) - f) hsub (fun x => hne t ht x)
    set R : ℝ := wienerNorm r₀ + 1
    have hR_pos : 0 < R := by have := wienerNorm_nonneg r₀; linarith
    have hU : {s : ℝ | ‖γ s - γ t‖ < 1 / (2 * R)} ∈ 𝓝 t := by
      have hcont : Continuous fun s => ‖γ s - γ t‖ := (hγ.sub continuous_const).norm
      have h0lt : ‖γ t - γ t‖ < 1 / (2 * R) := by
        rw [sub_self, norm_zero]
        positivity
      exact hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds h0lt)
    refine ⟨{s : ℝ | ‖γ s - γ t‖ < 1 / (2 * R)}, hU, 2 * wienerNorm r₀,
      by have := wienerNorm_nonneg r₀; linarith, fun s ⟨hsU, hsIcc⟩ g hg => ?_⟩
    have hsmall : ‖γ s - γ t‖ * wienerNorm r₀ ≤ 1 / 2 := by
      have hlt : ‖γ s - γ t‖ < 1 / (2 * R) := hsU
      calc ‖γ s - γ t‖ * wienerNorm r₀
          ≤ (1 / (2 * R)) * R :=
            mul_le_mul hlt.le (by linarith) (wienerNorm_nonneg r₀) (by positivity)
        _ = 1 / 2 := by field_simp [hR_pos.ne']
    exact wienerNorm_inv_sub_le_two_mul hr₀_mem hr₀_eq hg (hne t ht) (hne s hsIcc) hsmall
  choose U hU M hM_nn hM using hloc
  have hcov : Icc a b ⊆ ⋃ t : Icc a b, interior (U t.1 t.2) := fun t ht =>
    mem_iUnion.2 ⟨⟨t, ht⟩, mem_interior_iff_mem_nhds.2 (hU t ht)⟩
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover (fun t : Icc a b => interior (U t.1 t.2))
    (fun _ => isOpen_interior) hcov
  refine ⟨∑ i ∈ s, M i.1 i.2, sum_nonneg fun i _ => hM_nn i.1 i.2, fun t ht g hg => ?_⟩
  obtain ⟨i, hi_s, hi_mem⟩ := mem_iUnion₂.1 (hs ht)
  obtain ⟨hg_mem, hg_le⟩ := hM i.1 i.2 t ⟨interior_subset hi_mem, ht⟩ g hg
  exact ⟨hg_mem, hg_le.trans (single_le_sum (fun j _ => hM_nn j.1 j.2) hi_s)⟩

/-! ### 2. Closure of the Wiener algebra under resolvent contour integrals -/

/-- A continuous parameter integral of `ψ t * (γ t - f x)⁻¹` over `[a, b]` (with `γ([a, b])`
disjoint from `range f`) defines a continuous function in `InWienerAlgebra`. -/
theorem inWienerAlgebra_intervalIntegral_inv_sub {f : C(AddCircle T, ℂ)} (hf : InWienerAlgebra f)
    {a b : ℝ} (hab : a ≤ b) {γ ψ : ℝ → ℂ} (hγ : Continuous γ) (hψ : Continuous ψ)
    (hne : ∀ t ∈ Icc a b, ∀ x : AddCircle T, γ t - f x ≠ 0) :
    ∃ h : C(AddCircle T, ℂ),
      (∀ x, h x = ∫ t in a..b, ψ t * (γ t - f x)⁻¹) ∧ InWienerAlgebra h := by
  let K : ℝ × AddCircle T → ℂ := fun p => ψ p.1 * (γ p.1 - f p.2)⁻¹
  have hK_cont : ContinuousOn K (Icc a b ×ˢ univ) := by
    refine (hψ.comp continuous_fst).continuousOn.mul ?_
    refine ContinuousOn.inv₀
      ((hγ.comp continuous_fst).sub (f.continuous.comp continuous_snd)).continuousOn ?_
    rintro ⟨t, x⟩ ⟨ht, -⟩
    exact hne t ht x
  have hh_cont : Continuous fun x : AddCircle T => ∫ t in a..b, ψ t * (γ t - f x)⁻¹ := by
    refine continuous_iff_continuousAt.2 fun x₀ => ?_
    have hcont_at : ∀ t ∈ Icc a b, ContinuousAt (fun p : ℝ × AddCircle T => K p) (t, x₀) := by
      intro t ht
      refine (hψ.comp continuous_fst).continuousAt.mul ?_
      refine ContinuousAt.inv₀
        ((hγ.comp continuous_fst).sub (f.continuous.comp continuous_snd)).continuousAt
        (hne t ht x₀)
    have hbd : ∃ C : ℝ, ∀ p ∈ Icc a b ×ˢ (univ : Set (AddCircle T)), ‖K p‖ ≤ C := by
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hK_cont
      exact ⟨C, hC⟩
    obtain ⟨C, hC⟩ := hbd
    have hlim : Tendsto (fun x => ∫ t in Ioc a b, K (t, x)) (𝓝 x₀)
        (𝓝 (∫ t in Ioc a b, K (t, x₀))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
        (integrableOn_const (by simp)) ?_
      · exact Eventually.of_forall fun x =>
          (hK_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun t ht => ⟨ht, trivial⟩)).aestronglyMeasurable measurableSet_Icc |>.mono_set
            Ioc_subset_Icc_self
      · refine Eventually.of_forall fun x => ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hC (t, x) ⟨Ioc_subset_Icc_self ht, trivial⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact (hcont_at t (Ioc_subset_Icc_self ht)).comp_of_eq
          (continuousAt_const.prodMk continuousAt_id) rfl
    simpa only [ContinuousAt, intervalIntegral.integral_of_le hab, K] using hlim
  let h : C(AddCircle T, ℂ) := ⟨fun x => ∫ t in a..b, ψ t * (γ t - f x)⁻¹, hh_cont⟩
  refine ⟨h, fun _ => rfl, ?_⟩
  obtain ⟨M, hM_nn, hM⟩ := exists_bound_wienerNorm_inv_on_Icc hf hγ hne
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hψ.continuousOn
  have hB_nn : 0 ≤ max B 0 := le_max_right B 0
  have hcoeff_eq : ∀ n : ℤ,
      fourierCoeff h n =
        ∫ t in Ioc a b, ψ t * fourierCoeff (fun x => (γ t - f x)⁻¹) n := by
    intro n
    have hF_int : Integrable (fun p : AddCircle T × ℝ =>
        fourier (T := T) (-n) p.1 • (ψ p.2 * (γ p.2 - f p.1)⁻¹))
        (Measure.prod haarAddCircle (volume.restrict (Ioc a b))) := by
      have hcont : ContinuousOn (fun p : AddCircle T × ℝ =>
          fourier (T := T) (-n) p.1 • (ψ p.2 * (γ p.2 - f p.1)⁻¹))
          ((Set.univ : Set (AddCircle T)) ×ˢ Icc a b) := by
        refine ((fourier (T := T) (-n)).continuous.comp continuous_fst).continuousOn.smul ?_
        exact hK_cont.comp continuous_swap.continuousOn (fun p hp => ⟨hp.2, hp.1⟩)
      obtain ⟨C, hC⟩ := (isCompact_univ.prod isCompact_Icc).exists_bound_of_continuousOn hcont
      have hmeas : AEStronglyMeasurable (fun p : AddCircle T × ℝ =>
          fourier (T := T) (-n) p.1 • (ψ p.2 * (γ p.2 - f p.1)⁻¹))
          (Measure.prod haarAddCircle (volume.restrict (Ioc a b))) := by
        have h1 := hcont.aestronglyMeasurable (μ := Measure.prod haarAddCircle volume)
          (MeasurableSet.univ.prod measurableSet_Icc)
        have hsub : Measure.prod haarAddCircle (volume.restrict (Ioc a b)) ≤
            (Measure.prod haarAddCircle volume).restrict
              ((Set.univ : Set (AddCircle T)) ×ˢ Icc a b) := by
          rw [← Measure.prod_restrict, Measure.restrict_univ]
          have hmono : (volume : Measure ℝ).restrict (Ioc a b) ≤
              (volume : Measure ℝ).restrict (Icc a b) :=
            Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl
          exact Measure.prod_mono (le_refl (haarAddCircle (T := T))) hmono
        exact h1.mono_measure hsub
      refine Integrable.of_bound hmeas C ?_
      have hmem : ∀ᵐ p ∂(Measure.prod haarAddCircle (volume.restrict (Ioc a b))),
          p ∈ (Set.univ : Set (AddCircle T)) ×ˢ Ioc a b := by
        rw [← Measure.restrict_univ (μ := haarAddCircle), Measure.prod_restrict]
        exact ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioc)
      filter_upwards [hmem] with p hp
      exact hC p ⟨hp.1, Ioc_subset_Icc_self hp.2⟩
    calc fourierCoeff h n
        = ∫ x : AddCircle T, fourier (T := T) (-n) x •
            (∫ t in Ioc a b, ψ t * (γ t - f x)⁻¹) ∂haarAddCircle := by
          simp only [fourierCoeff, h, ContinuousMap.coe_mk, intervalIntegral.integral_of_le hab]
      _ = ∫ x : AddCircle T, (∫ t in Ioc a b,
            fourier (T := T) (-n) x • (ψ t * (γ t - f x)⁻¹)) ∂haarAddCircle := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          exact (integral_smul _ _).symm
      _ = ∫ t in Ioc a b, ∫ x : AddCircle T,
            fourier (T := T) (-n) x • (ψ t * (γ t - f x)⁻¹) ∂haarAddCircle :=
          integral_integral_swap hF_int
      _ = ∫ t in Ioc a b, ψ t * fourierCoeff (fun x => (γ t - f x)⁻¹) n := by
          refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
          simp only [fourierCoeff]
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [smul_eq_mul]
          ring
  have hfin_bound : ∀ F : Finset ℤ,
      ∑ n ∈ F, ‖fourierCoeff h n‖ ≤ (b - a) * (max B 0 * M) := by
    intro F
    have hterm_int : ∀ n : ℤ,
        IntegrableOn (fun t => ‖ψ t * fourierCoeff (fun x => (γ t - f x)⁻¹) n‖) (Ioc a b) := by
      intro n
      have hfc_cont :
          ContinuousOn (fun t => fourierCoeff (fun x => (γ t - f x)⁻¹) n) (Icc a b) := by
        refine continuousOn_iff_continuous_domRestrict.2 ?_
        refine continuous_iff_continuousAt.2 fun t₀ => ?_
        have hdom : ∃ C : ℝ, ∀ p ∈ Icc a b ×ˢ (Set.univ : Set (AddCircle T)),
            ‖fourier (T := T) (-n) p.2 • (γ p.1 - f p.2)⁻¹‖ ≤ C := by
          have hc : ContinuousOn (fun p : ℝ × AddCircle T =>
              fourier (T := T) (-n) p.2 • (γ p.1 - f p.2)⁻¹)
              (Icc a b ×ˢ (Set.univ : Set (AddCircle T))) := by
            refine ((fourier (T := T) (-n)).continuous.comp continuous_snd).continuousOn.smul ?_
            refine ContinuousOn.inv₀
              ((hγ.comp continuous_fst).sub (f.continuous.comp continuous_snd)).continuousOn ?_
            rintro ⟨t, x⟩ ⟨ht, -⟩
            exact hne t ht x
          exact (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc
        obtain ⟨C, hC⟩ := hdom
        refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
          (integrable_const C) ?_
        · refine Eventually.of_forall fun t => ?_
          have hc : Continuous fun x : AddCircle T =>
              fourier (T := T) (-n) x • (γ t.1 - f x)⁻¹ :=
            (fourier (T := T) (-n)).continuous.smul
              ((continuous_const.sub f.continuous).inv₀ (hne t.1 t.2))
          exact hc.aestronglyMeasurable
        · exact Eventually.of_forall fun t =>
            Eventually.of_forall fun x => hC (t.1, x) ⟨t.2, trivial⟩
        · refine Eventually.of_forall fun x => ?_
          have hinv : Continuous fun t : Icc a b => (γ t.1 - f x)⁻¹ :=
            ((hγ.comp continuous_subtype_val).sub continuous_const).inv₀ fun t => hne t.1 t.2 x
          have hc : Continuous fun t : Icc a b =>
              fourier (T := T) (-n) x • (γ t.1 - f x)⁻¹ :=
            hinv.const_smul (fourier (T := T) (-n) x)
          exact hc.continuousAt
      have hmul_cont : ContinuousOn (fun t => ‖ψ t * fourierCoeff (fun x => (γ t - f x)⁻¹) n‖)
          (Icc a b) :=
        (hψ.continuousOn.mul hfc_cont).norm
      exact (hmul_cont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    calc ∑ n ∈ F, ‖fourierCoeff h n‖
        = ∑ n ∈ F, ‖∫ t in Ioc a b, ψ t * fourierCoeff (fun x => (γ t - f x)⁻¹) n‖ :=
          sum_congr rfl fun n _ => by rw [hcoeff_eq n]
      _ ≤ ∑ n ∈ F, ∫ t in Ioc a b, ‖ψ t * fourierCoeff (fun x => (γ t - f x)⁻¹) n‖ :=
          sum_le_sum fun n _ => norm_integral_le_integral_norm _
      _ = ∫ t in Ioc a b, ∑ n ∈ F, ‖ψ t * fourierCoeff (fun x => (γ t - f x)⁻¹) n‖ :=
          (integral_finsetSum F fun n _ => hterm_int n).symm
      _ ≤ ∫ _t in Ioc a b, (max B 0 * M) := by
          refine setIntegral_mono_on (integrable_finsetSum F fun n _ => hterm_int n)
            (integrableOn_const (by simp)) measurableSet_Ioc fun t ht => ?_
          have htIcc : t ∈ Icc a b := Ioc_subset_Icc_self ht
          let g_t : C(AddCircle T, ℂ) :=
            ⟨fun x => (γ t - f x)⁻¹, (continuous_const.sub f.continuous).inv₀ (hne t htIcc)⟩
          obtain ⟨hgt_mem, hgt_le⟩ := hM t htIcc g_t (fun _ => rfl)
          calc ∑ n ∈ F, ‖ψ t * fourierCoeff (fun x => (γ t - f x)⁻¹) n‖
              = ‖ψ t‖ * ∑ n ∈ F, ‖fourierCoeff g_t n‖ := by
                rw [mul_sum]
                exact sum_congr rfl fun n _ => norm_mul _ _
            _ ≤ max B 0 * wienerNorm g_t :=
                mul_le_mul ((hB t htIcc).trans (le_max_left B 0))
                  (hgt_mem.norm.sum_le_tsum F (fun _ _ => norm_nonneg _))
                  (sum_nonneg fun _ _ => norm_nonneg _) hB_nn
            _ ≤ max B 0 * M := mul_le_mul_of_nonneg_left hgt_le hB_nn
      _ = (b - a) * (max B 0 * M) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab]
  exact (summable_of_sum_le (fun _ => norm_nonneg _) hfin_bound).of_norm

end WienerAlgebraHelpers

/-! ### 3. Cauchy's integral formula on rectangles -/

/-- Counterclockwise boundary integral of `F : ℂ → ℂ` around the rectangle `[x₁, x₂] × [y₁, y₂]`. -/
def rectBoundaryIntegral (F : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) : ℂ :=
  (∫ x : ℝ in x₁..x₂, F (x + y₁ * I)) - (∫ x : ℝ in x₁..x₂, F (x + y₂ * I)) +
    I * (∫ y : ℝ in y₁..y₂, F (x₂ + y * I)) - I * (∫ y : ℝ in y₁..y₂, F (x₁ + y * I))

private lemma integral_inv_sub_horiz (x₁ x₂ a d : ℝ) (hd : d ≠ 0) :
    ∫ x : ℝ in x₁..x₂, (((x : ℂ) - a) + d * I)⁻¹ =
      ((1 / 2 * Real.log ((x₂ - a) ^ 2 + d ^ 2) : ℝ) : ℂ) -
        ((1 / 2 * Real.log ((x₁ - a) ^ 2 + d ^ 2) : ℝ) : ℂ) -
        I * (((Real.arctan ((x₂ - a) / d) : ℝ) : ℂ) - ((Real.arctan ((x₁ - a) / d) : ℝ) : ℂ)) := by
  let u : ℝ → ℝ := fun x => 1 / 2 * Real.log ((x - a) ^ 2 + d ^ 2)
  let v : ℝ → ℝ := fun x => -Real.arctan ((x - a) / d)
  let G : ℝ → ℂ := fun x => (u x : ℂ) + (v x : ℂ) * I
  have hpos : ∀ x : ℝ, 0 < (x - a) ^ 2 + d ^ 2 := fun x => by positivity
  have hderiv : ∀ x : ℝ, HasDerivAt G ((((x : ℂ) - a) + d * I)⁻¹) x := by
    intro x
    have hu : HasDerivAt u ((x - a) / ((x - a) ^ 2 + d ^ 2)) x := by
      have h1 : HasDerivAt (fun t => (t - a) ^ 2 + d ^ 2) (2 * (x - a)) x := by
        simpa using (((hasDerivAt_id x).sub_const a).pow 2).add_const (d ^ 2)
      have h2 := h1.log (hpos x).ne'
      convert h2.const_mul (1 / 2 : ℝ) using 1
      ring
    have hv : HasDerivAt v (-d / ((x - a) ^ 2 + d ^ 2)) x := by
      have h1 : HasDerivAt (fun t => (t - a) / d) (1 / d) x := by
        simpa using ((hasDerivAt_id x).sub_const a).div_const d
      have h2 := (h1.arctan).neg
      convert h2 using 1
      have hne : (x - a) ^ 2 + d ^ 2 ≠ 0 := (hpos x).ne'
      field_simp [hd, hne]
      ring
    have hG : HasDerivAt G
        (((x - a) / ((x - a) ^ 2 + d ^ 2) : ℝ) + ((-d / ((x - a) ^ 2 + d ^ 2) : ℝ) : ℂ) * I) x :=
      hu.ofReal_comp.add (hv.ofReal_comp.mul_const I)
    convert hG using 1
    have hdenom_ne : (((x : ℂ) - a) + d * I) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      exact hd (by simpa using him)
    have hsq_ne : ((x : ℂ) - a) ^ 2 + (d : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (hpos x).ne'
    apply inv_eq_of_mul_eq_one_right
    push_cast
    field_simp [hsq_ne]
    calc (((x : ℂ) - a) + d * I) * (((x : ℂ) - a) + -((d : ℂ) * I))
        = ((x : ℂ) - a) ^ 2 - (d : ℂ) ^ 2 * I ^ 2 := by ring
      _ = ((x : ℂ) - a) ^ 2 + (d : ℂ) ^ 2 := by rw [I_sq]; ring
  have hcont : Continuous fun x : ℝ => (((x : ℂ) - a) + d * I)⁻¹ := by
    refine Continuous.inv₀ (by fun_prop) fun x h0 => ?_
    have him := congrArg Complex.im h0
    exact hd (by simpa using him)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (hcont.intervalIntegrable x₁ x₂)]
  simp only [G, u, v, ofReal_neg]
  ring

private lemma integral_I_mul_inv_sub_vert (y₁ y₂ c b : ℝ) (hc : c ≠ 0) :
    I * ∫ y : ℝ in y₁..y₂, ((c : ℂ) + ((y : ℂ) - b) * I)⁻¹ =
      ((1 / 2 * Real.log (c ^ 2 + (y₂ - b) ^ 2) : ℝ) : ℂ) -
        ((1 / 2 * Real.log (c ^ 2 + (y₁ - b) ^ 2) : ℝ) : ℂ) +
        I * (((Real.arctan ((y₂ - b) / c) : ℝ) : ℂ) - ((Real.arctan ((y₁ - b) / c) : ℝ) : ℂ)) := by
  have hpull : I * ∫ y : ℝ in y₁..y₂, ((c : ℂ) + ((y : ℂ) - b) * I)⁻¹ =
      ∫ y : ℝ in y₁..y₂, I * ((c : ℂ) + ((y : ℂ) - b) * I)⁻¹ :=
    (intervalIntegral.integral_const_mul I _).symm
  rw [hpull]
  let u : ℝ → ℝ := fun y => 1 / 2 * Real.log (c ^ 2 + (y - b) ^ 2)
  let v : ℝ → ℝ := fun y => Real.arctan ((y - b) / c)
  let G : ℝ → ℂ := fun y => (u y : ℂ) + (v y : ℂ) * I
  have hpos : ∀ y : ℝ, 0 < c ^ 2 + (y - b) ^ 2 := fun y => by positivity
  have hderiv : ∀ y : ℝ, HasDerivAt G (I * ((c : ℂ) + ((y : ℂ) - b) * I)⁻¹) y := by
    intro y
    have hu : HasDerivAt u ((y - b) / (c ^ 2 + (y - b) ^ 2)) y := by
      have h1 : HasDerivAt (fun t => c ^ 2 + (t - b) ^ 2) (2 * (y - b)) y := by
        simpa using (((hasDerivAt_id y).sub_const b).pow 2).const_add (c ^ 2)
      have h2 := h1.log (hpos y).ne'
      convert h2.const_mul (1 / 2 : ℝ) using 1
      ring
    have hv : HasDerivAt v (c / (c ^ 2 + (y - b) ^ 2)) y := by
      have h1 : HasDerivAt (fun t => (t - b) / c) (1 / c) y := by
        simpa using ((hasDerivAt_id y).sub_const b).div_const c
      have h2 := h1.arctan
      convert h2 using 1
      have hne : c ^ 2 + (y - b) ^ 2 ≠ 0 := (hpos y).ne'
      field_simp [hc, hne]
    have hG : HasDerivAt G
        (((y - b) / (c ^ 2 + (y - b) ^ 2) : ℝ) + ((c / (c ^ 2 + (y - b) ^ 2) : ℝ) : ℂ) * I) y :=
      hu.ofReal_comp.add (hv.ofReal_comp.mul_const I)
    convert hG using 1
    have hdenom_ne : ((c : ℂ) + ((y : ℂ) - b) * I) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      exact hc (by simpa using hre)
    have hsq_ne : (c : ℂ) ^ 2 + ((y : ℂ) - b) ^ 2 ≠ 0 := by
      exact_mod_cast (hpos y).ne'
    rw [mul_inv_eq_iff_eq_mul₀ hdenom_ne]
    push_cast
    field_simp [hsq_ne]
    calc I * ((c : ℂ) ^ 2 + ((y : ℂ) - b) ^ 2)
        = ((y : ℂ) - b + (c : ℂ) * I) * ((c : ℂ) + ((y : ℂ) - b) * I) -
            (c : ℂ) * ((y : ℂ) - b) * (I ^ 2 + 1) := by ring
      _ = ((y : ℂ) - b + (c : ℂ) * I) * ((c : ℂ) + ((y : ℂ) - b) * I) := by rw [I_sq]; ring
      _ = ((y : ℂ) - b + I * (c : ℂ)) * ((c : ℂ) + I * ((y : ℂ) - b)) := by ring
  have hcont : Continuous fun y : ℝ => I * ((c : ℂ) + ((y : ℂ) - b) * I)⁻¹ := by
    refine continuous_const.mul (Continuous.inv₀ (by fun_prop) fun y h0 => ?_)
    have hre := congrArg Complex.re h0
    exact hc (by simpa using hre)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y)
    (hcont.intervalIntegrable y₁ y₂)]
  simp only [G, u, v]
  ring

/-- The counterclockwise boundary integral of `(ζ - c)⁻¹` around a rectangle containing `c` in its
open interior equals `2 * π * I`. -/
theorem rectBoundaryIntegral_sub_inv {x₁ x₂ y₁ y₂ : ℝ} {c : ℂ}
    (hx₁ : x₁ < c.re) (hx₂ : c.re < x₂) (hy₁ : y₁ < c.im) (hy₂ : c.im < y₂) :
    rectBoundaryIntegral (fun ζ => (ζ - c)⁻¹) x₁ x₂ y₁ y₂ = 2 * π * I := by
  set a := c.re
  set b := c.im
  have hc_eq : c = a + b * I := (Complex.re_add_im c).symm
  have hbot : ∫ x : ℝ in x₁..x₂, ((x : ℂ) + y₁ * I - c)⁻¹ =
      ∫ x : ℝ in x₁..x₂, (((x : ℂ) - a) + ((y₁ - b : ℝ) : ℂ) * I)⁻¹ := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    congr 1; rw [hc_eq]; push_cast; ring
  have htop : ∫ x : ℝ in x₁..x₂, ((x : ℂ) + y₂ * I - c)⁻¹ =
      ∫ x : ℝ in x₁..x₂, (((x : ℂ) - a) + ((y₂ - b : ℝ) : ℂ) * I)⁻¹ := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    congr 1; rw [hc_eq]; push_cast; ring
  have hright : ∫ y : ℝ in y₁..y₂, ((x₂ : ℂ) + y * I - c)⁻¹ =
      ∫ y : ℝ in y₁..y₂, (((x₂ - a : ℝ) : ℂ) + ((y : ℂ) - b) * I)⁻¹ := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    congr 1; rw [hc_eq]; push_cast; ring
  have hleft : ∫ y : ℝ in y₁..y₂, ((x₁ : ℂ) + y * I - c)⁻¹ =
      ∫ y : ℝ in y₁..y₂, (((x₁ - a : ℝ) : ℂ) + ((y : ℂ) - b) * I)⁻¹ := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    congr 1; rw [hc_eq]; push_cast; ring
  unfold rectBoundaryIntegral
  rw [hbot, htop, hright, hleft,
    integral_inv_sub_horiz x₁ x₂ a (y₁ - b) (sub_ne_zero.mpr hy₁.ne),
    integral_inv_sub_horiz x₁ x₂ a (y₂ - b) (sub_ne_zero.mpr hy₂.ne'),
    integral_I_mul_inv_sub_vert y₁ y₂ (x₂ - a) b (sub_ne_zero.mpr hx₂.ne'),
    integral_I_mul_inv_sub_vert y₁ y₂ (x₁ - a) b (sub_ne_zero.mpr hx₁.ne)]
  have hp1 : Real.arctan ((x₂ - a) / (b - y₁)) + Real.arctan ((b - y₁) / (x₂ - a)) = π / 2 := by
    have hpos : 0 < (x₂ - a) / (b - y₁) := div_pos (sub_pos.mpr hx₂) (sub_pos.mpr hy₁)
    have hinv : (b - y₁) / (x₂ - a) = ((x₂ - a) / (b - y₁))⁻¹ := (inv_div _ _).symm
    rw [hinv, Real.arctan_inv_of_pos hpos]; ring
  have hp2 : Real.arctan ((a - x₁) / (b - y₁)) + Real.arctan ((b - y₁) / (a - x₁)) = π / 2 := by
    have hpos : 0 < (a - x₁) / (b - y₁) := div_pos (sub_pos.mpr hx₁) (sub_pos.mpr hy₁)
    have hinv : (b - y₁) / (a - x₁) = ((a - x₁) / (b - y₁))⁻¹ := (inv_div _ _).symm
    rw [hinv, Real.arctan_inv_of_pos hpos]; ring
  have hp3 : Real.arctan ((x₂ - a) / (y₂ - b)) + Real.arctan ((y₂ - b) / (x₂ - a)) = π / 2 := by
    have hpos : 0 < (x₂ - a) / (y₂ - b) := div_pos (sub_pos.mpr hx₂) (sub_pos.mpr hy₂)
    have hinv : (y₂ - b) / (x₂ - a) = ((x₂ - a) / (y₂ - b))⁻¹ := (inv_div _ _).symm
    rw [hinv, Real.arctan_inv_of_pos hpos]; ring
  have hp4 : Real.arctan ((a - x₁) / (y₂ - b)) + Real.arctan ((y₂ - b) / (a - x₁)) = π / 2 := by
    have hpos : 0 < (a - x₁) / (y₂ - b) := div_pos (sub_pos.mpr hx₁) (sub_pos.mpr hy₂)
    have hinv : (y₂ - b) / (a - x₁) = ((a - x₁) / (y₂ - b))⁻¹ := (inv_div _ _).symm
    rw [hinv, Real.arctan_inv_of_pos hpos]; ring
  have harc :
      (-Real.arctan ((x₂ - a) / (y₁ - b)) + Real.arctan ((x₁ - a) / (y₁ - b))) +
      (Real.arctan ((x₂ - a) / (y₂ - b)) - Real.arctan ((x₁ - a) / (y₂ - b))) +
      (Real.arctan ((y₂ - b) / (x₂ - a)) - Real.arctan ((y₁ - b) / (x₂ - a))) +
      (-Real.arctan ((y₂ - b) / (x₁ - a)) + Real.arctan ((y₁ - b) / (x₁ - a))) = 2 * π := by
    have e1 : Real.arctan ((x₂ - a) / (y₁ - b)) = -Real.arctan ((x₂ - a) / (b - y₁)) := by
      rw [← Real.arctan_neg]; congr 1
      rw [← div_neg]; congr 1; ring
    have e2 : Real.arctan ((x₁ - a) / (y₁ - b)) = Real.arctan ((a - x₁) / (b - y₁)) := by
      congr 1
      rw [show x₁ - a = -(a - x₁) by ring, show y₁ - b = -(b - y₁) by ring, neg_div_neg_eq]
    have e3 : Real.arctan ((x₁ - a) / (y₂ - b)) = -Real.arctan ((a - x₁) / (y₂ - b)) := by
      rw [← Real.arctan_neg]; congr 1
      rw [← neg_div]; congr 1; ring
    have e4 : Real.arctan ((y₁ - b) / (x₂ - a)) = -Real.arctan ((b - y₁) / (x₂ - a)) := by
      rw [← Real.arctan_neg]; congr 1
      rw [← neg_div]; congr 1; ring
    have e5 : Real.arctan ((y₂ - b) / (x₁ - a)) = -Real.arctan ((y₂ - b) / (a - x₁)) := by
      rw [← Real.arctan_neg]; congr 1
      rw [← div_neg]; congr 1; ring
    have e6 : Real.arctan ((y₁ - b) / (x₁ - a)) = Real.arctan ((b - y₁) / (a - x₁)) := by
      congr 1
      rw [show y₁ - b = -(b - y₁) by ring, show x₁ - a = -(a - x₁) by ring, neg_div_neg_eq]
    rw [e1, e2, e3, e4, e5, e6]
    linarith
  have hlog_cancel :
      (1 / 2 * Real.log ((x₂ - a) ^ 2 + (y₁ - b) ^ 2) -
        1 / 2 * Real.log ((x₁ - a) ^ 2 + (y₁ - b) ^ 2)) -
      (1 / 2 * Real.log ((x₂ - a) ^ 2 + (y₂ - b) ^ 2) -
        1 / 2 * Real.log ((x₁ - a) ^ 2 + (y₂ - b) ^ 2)) +
      (1 / 2 * Real.log ((x₂ - a) ^ 2 + (y₂ - b) ^ 2) -
        1 / 2 * Real.log ((x₂ - a) ^ 2 + (y₁ - b) ^ 2)) -
      (1 / 2 * Real.log ((x₁ - a) ^ 2 + (y₂ - b) ^ 2) -
        1 / 2 * Real.log ((x₁ - a) ^ 2 + (y₁ - b) ^ 2)) = 0 := by ring
  calc
    (((1 / 2 * Real.log ((x₂ - a) ^ 2 + (y₁ - b) ^ 2) : ℝ) : ℂ) -
        ((1 / 2 * Real.log ((x₁ - a) ^ 2 + (y₁ - b) ^ 2) : ℝ) : ℂ) -
        I * (((Real.arctan ((x₂ - a) / (y₁ - b)) : ℝ) : ℂ) -
          ((Real.arctan ((x₁ - a) / (y₁ - b)) : ℝ) : ℂ))) -
      (((1 / 2 * Real.log ((x₂ - a) ^ 2 + (y₂ - b) ^ 2) : ℝ) : ℂ) -
        ((1 / 2 * Real.log ((x₁ - a) ^ 2 + (y₂ - b) ^ 2) : ℝ) : ℂ) -
        I * (((Real.arctan ((x₂ - a) / (y₂ - b)) : ℝ) : ℂ) -
          ((Real.arctan ((x₁ - a) / (y₂ - b)) : ℝ) : ℂ))) +
      (((1 / 2 * Real.log ((x₂ - a) ^ 2 + (y₂ - b) ^ 2) : ℝ) : ℂ) -
        ((1 / 2 * Real.log ((x₂ - a) ^ 2 + (y₁ - b) ^ 2) : ℝ) : ℂ) +
        I * (((Real.arctan ((y₂ - b) / (x₂ - a)) : ℝ) : ℂ) -
          ((Real.arctan ((y₁ - b) / (x₂ - a)) : ℝ) : ℂ))) -
      (((1 / 2 * Real.log ((x₁ - a) ^ 2 + (y₂ - b) ^ 2) : ℝ) : ℂ) -
        ((1 / 2 * Real.log ((x₁ - a) ^ 2 + (y₁ - b) ^ 2) : ℝ) : ℂ) +
        I * (((Real.arctan ((y₂ - b) / (x₁ - a)) : ℝ) : ℂ) -
          ((Real.arctan ((y₁ - b) / (x₁ - a)) : ℝ) : ℂ)))
      = ((((1 / 2 * Real.log ((x₂ - a) ^ 2 + (y₁ - b) ^ 2) -
            1 / 2 * Real.log ((x₁ - a) ^ 2 + (y₁ - b) ^ 2)) -
          (1 / 2 * Real.log ((x₂ - a) ^ 2 + (y₂ - b) ^ 2) -
            1 / 2 * Real.log ((x₁ - a) ^ 2 + (y₂ - b) ^ 2)) +
          (1 / 2 * Real.log ((x₂ - a) ^ 2 + (y₂ - b) ^ 2) -
            1 / 2 * Real.log ((x₂ - a) ^ 2 + (y₁ - b) ^ 2)) -
          (1 / 2 * Real.log ((x₁ - a) ^ 2 + (y₂ - b) ^ 2) -
            1 / 2 * Real.log ((x₁ - a) ^ 2 + (y₁ - b) ^ 2)) : ℝ) : ℂ)) +
        I * ((((-Real.arctan ((x₂ - a) / (y₁ - b)) + Real.arctan ((x₁ - a) / (y₁ - b))) +
          (Real.arctan ((x₂ - a) / (y₂ - b)) - Real.arctan ((x₁ - a) / (y₂ - b))) +
          (Real.arctan ((y₂ - b) / (x₂ - a)) - Real.arctan ((y₁ - b) / (x₂ - a))) +
          (-Real.arctan ((y₂ - b) / (x₁ - a)) + Real.arctan ((y₁ - b) / (x₁ - a))) : ℝ) : ℂ)) := by
        push_cast; ring
    _ = ((0 : ℝ) : ℂ) + I * ((2 * π : ℝ) : ℂ) := by rw [hlog_cancel, harc]
    _ = 2 * π * I := by push_cast; ring

/-- **Cauchy's integral formula on a closed rectangle**: if `φ` is complex-differentiable on an open
set containing `[x₁, x₂] × [y₁, y₂]` (`x₁ < x₂`, `y₁ < y₂`), then the boundary integral of
`φ ζ * (ζ - c)⁻¹` equals `2 * π * I * φ c` when `c` lies in the open interior, and `0` when `c`
lies outside the closed rectangle. -/
theorem rectBoundaryIntegral_mul_inv_sub_interior {φ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hφ : DifferentiableOn ℂ φ U) {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₁ < y₂)
    (hrect : Icc x₁ x₂ ×ℂ Icc y₁ y₂ ⊆ U) {c : ℂ}
    (hx₁ : x₁ < c.re) (hx₂ : c.re < x₂) (hy₁ : y₁ < c.im) (hy₂ : c.im < y₂) :
    rectBoundaryIntegral (fun ζ => φ ζ * (ζ - c)⁻¹) x₁ x₂ y₁ y₂ = 2 * π * I * φ c := by
  let z : ℂ := ⟨x₁, y₁⟩
  let w : ℂ := ⟨x₂, y₂⟩
  have hbox : [[z.re, w.re]] ×ℂ [[z.im, w.im]] = Icc x₁ x₂ ×ℂ Icc y₁ y₂ := by
    simp [z, w, uIcc_of_le hx.le, uIcc_of_le hy.le]
  have hc_mem : c ∈ U := hrect ⟨⟨hx₁.le, hx₂.le⟩, ⟨hy₁.le, hy₂.le⟩⟩
  have hφc : DifferentiableAt ℂ φ c := hφ.differentiableAt (hU.mem_nhds hc_mem)
  let g : ℂ → ℂ := fun ζ => if ζ = c then deriv φ c else (φ ζ - φ c) * (ζ - c)⁻¹
  have hg_cont : ContinuousOn g ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) := by
    rw [hbox]
    intro ζ hζ
    by_cases hζc : ζ = c
    · subst hζc
      have hlim : Tendsto (fun ξ => (φ ξ - φ ζ) * (ξ - ζ)⁻¹) (𝓝[≠] ζ) (𝓝 (deriv φ ζ)) := by
        have hs := hasDerivAt_iff_tendsto_slope.1 hφc.hasDerivAt
        refine hs.congr fun ξ => ?_
        simp only [slope_def_field, div_eq_mul_inv]
      have hg_at : ContinuousAt g ζ := by
        have hgz : g ζ = deriv φ ζ := by simp [g]
        rw [ContinuousAt, hgz, Metric.tendsto_nhds]
        intro ε hε
        have hmem : ∀ᶠ ξ in 𝓝[≠] ζ, dist ((φ ξ - φ ζ) * (ξ - ζ)⁻¹) (deriv φ ζ) < ε :=
          Metric.tendsto_nhds.1 hlim ε hε
        rw [eventually_nhdsWithin_iff] at hmem
        filter_upwards [hmem] with ξ hξ
        by_cases hξζ : ξ = ζ
        · subst hξζ; simp [g, hε]
        · have hgx : g ξ = (φ ξ - φ ζ) * (ξ - ζ)⁻¹ := ite_eq_right hξζ
          rw [hgx]
          exact hξ hξζ
      exact hg_at.continuousWithinAt
    · have hφζ : DifferentiableAt ℂ φ ζ := hφ.differentiableAt (hU.mem_nhds (hrect hζ))
      have hq : ContinuousAt (fun ξ => (φ ξ - φ c) * (ξ - c)⁻¹) ζ :=
        (hφζ.continuousAt.sub continuousAt_const).mul
          ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hζc))
      have heq : g =ᶠ[𝓝 ζ] fun ξ => (φ ξ - φ c) * (ξ - c)⁻¹ := by
        filter_upwards [isOpen_ne.mem_nhds hζc] with ξ hξ
        exact ite_eq_right hξ
      exact (hq.congr heq.symm).continuousWithinAt
  have hg_diff : ∀ ζ ∈ Ioo (min z.re w.re) (max z.re w.re) ×ℂ
      Ioo (min z.im w.im) (max z.im w.im) \ {c}, DifferentiableAt ℂ g ζ := by
    rintro ζ ⟨hζ, hζc⟩
    have hζ_ne : ζ ≠ c := by simpa using hζc
    have hζ_box : ζ ∈ Icc x₁ x₂ ×ℂ Icc y₁ y₂ := by
      simp only [z, w, min_eq_left hx.le, max_eq_right hx.le, min_eq_left hy.le,
        max_eq_right hy.le] at hζ
      exact ⟨Ioo_subset_Icc_self hζ.1, Ioo_subset_Icc_self hζ.2⟩
    have hφζ : DifferentiableAt ℂ φ ζ := hφ.differentiableAt (hU.mem_nhds (hrect hζ_box))
    have hq : DifferentiableAt ℂ (fun ξ => (φ ξ - φ c) * (ξ - c)⁻¹) ζ :=
      (hφζ.sub (differentiableAt_const _)).mul
        (((differentiableAt_id (x := ζ)).sub (differentiableAt_const c)).inv
          (sub_ne_zero.mpr hζ_ne))
    have heq : g =ᶠ[𝓝 ζ] fun ξ => (φ ξ - φ c) * (ξ - c)⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hζ_ne] with ξ hξ
      exact ite_eq_right hξ
    exact hq.congr_of_eventuallyEq heq
  have hg_zero : rectBoundaryIntegral g x₁ x₂ y₁ y₂ = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      g z w {c} (Set.countable_singleton c) hg_cont hg_diff
    simpa [rectBoundaryIntegral, z, w, smul_eq_mul] using h
  have hne_bot : ∀ x : ℝ, (x : ℂ) + y₁ * I ≠ c := fun x h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hne_top : ∀ x : ℝ, (x : ℂ) + y₂ * I ≠ c := fun x h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hne_right : ∀ y : ℝ, (x₂ : ℂ) + y * I ≠ c := fun y h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hne_left : ∀ y : ℝ, (x₁ : ℂ) + y * I ≠ c := fun y h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hsplit : rectBoundaryIntegral g x₁ x₂ y₁ y₂ =
      rectBoundaryIntegral (fun ζ => φ ζ * (ζ - c)⁻¹) x₁ x₂ y₁ y₂ -
        φ c * rectBoundaryIntegral (fun ζ => (ζ - c)⁻¹) x₁ x₂ y₁ y₂ := by
    have hcont_φ_bot : ContinuousOn (fun x : ℝ => φ (x + y₁ * I) * (x + y₁ * I - c)⁻¹)
        (uIcc x₁ x₂) := by
      rw [uIcc_of_le hx.le]
      refine (hφ.continuousOn.comp (by fun_prop) fun x hxI =>
        hrect ⟨by simpa using hxI, by simp [hy.le]⟩).mul ?_
      exact ((continuous_ofReal.add continuous_const).sub continuous_const).continuousOn.inv₀
        fun x _ => sub_ne_zero.mpr (hne_bot x)
    have hcont_inv_bot : ContinuousOn (fun x : ℝ => φ c * (x + y₁ * I - c)⁻¹) (uIcc x₁ x₂) :=
      continuousOn_const.mul
        (((continuous_ofReal.add continuous_const).sub continuous_const).continuousOn.inv₀
          fun x _ => sub_ne_zero.mpr (hne_bot x))
    have hcont_φ_top : ContinuousOn (fun x : ℝ => φ (x + y₂ * I) * (x + y₂ * I - c)⁻¹)
        (uIcc x₁ x₂) := by
      rw [uIcc_of_le hx.le]
      refine (hφ.continuousOn.comp (by fun_prop) fun x hxI =>
        hrect ⟨by simpa using hxI, by simp [hy.le]⟩).mul ?_
      exact ((continuous_ofReal.add continuous_const).sub continuous_const).continuousOn.inv₀
        fun x _ => sub_ne_zero.mpr (hne_top x)
    have hcont_inv_top : ContinuousOn (fun x : ℝ => φ c * (x + y₂ * I - c)⁻¹) (uIcc x₁ x₂) :=
      continuousOn_const.mul
        (((continuous_ofReal.add continuous_const).sub continuous_const).continuousOn.inv₀
          fun x _ => sub_ne_zero.mpr (hne_top x))
    have hcont_φ_right : ContinuousOn (fun y : ℝ => φ (x₂ + y * I) * (x₂ + y * I - c)⁻¹)
        (uIcc y₁ y₂) := by
      rw [uIcc_of_le hy.le]
      refine (hφ.continuousOn.comp (by fun_prop) fun y hyI =>
        hrect ⟨by simp [hx.le], by simpa using hyI⟩).mul ?_
      exact ((continuous_const.add (continuous_ofReal.mul continuous_const)).sub
        continuous_const).continuousOn.inv₀ fun y _ => sub_ne_zero.mpr (hne_right y)
    have hcont_inv_right : ContinuousOn (fun y : ℝ => φ c * (x₂ + y * I - c)⁻¹) (uIcc y₁ y₂) :=
      continuousOn_const.mul
        (((continuous_const.add (continuous_ofReal.mul continuous_const)).sub
          continuous_const).continuousOn.inv₀ fun y _ => sub_ne_zero.mpr (hne_right y))
    have hcont_φ_left : ContinuousOn (fun y : ℝ => φ (x₁ + y * I) * (x₁ + y * I - c)⁻¹)
        (uIcc y₁ y₂) := by
      rw [uIcc_of_le hy.le]
      refine (hφ.continuousOn.comp (by fun_prop) fun y hyI =>
        hrect ⟨by simp [hx.le], by simpa using hyI⟩).mul ?_
      exact ((continuous_const.add (continuous_ofReal.mul continuous_const)).sub
        continuous_const).continuousOn.inv₀ fun y _ => sub_ne_zero.mpr (hne_left y)
    have hcont_inv_left : ContinuousOn (fun y : ℝ => φ c * (x₁ + y * I - c)⁻¹) (uIcc y₁ y₂) :=
      continuousOn_const.mul
        (((continuous_const.add (continuous_ofReal.mul continuous_const)).sub
          continuous_const).continuousOn.inv₀ fun y _ => sub_ne_zero.mpr (hne_left y))
    have hb : ∫ x in x₁..x₂, g (x + y₁ * I) =
        (∫ x in x₁..x₂, φ (x + y₁ * I) * (x + y₁ * I - c)⁻¹) -
          φ c * ∫ x in x₁..x₂, (x + y₁ * I - c)⁻¹ := by
      have : ∫ x in x₁..x₂, g (x + y₁ * I) =
          ∫ x in x₁..x₂, (φ (x + y₁ * I) * (x + y₁ * I - c)⁻¹ - φ c * (x + y₁ * I - c)⁻¹) :=
        intervalIntegral.integral_congr fun x _ => by
          simp only [g, ite_eq_right (hne_bot x)]; ring
      rw [this, intervalIntegral.integral_sub hcont_φ_bot.intervalIntegrable
        hcont_inv_bot.intervalIntegrable, intervalIntegral.integral_const_mul]
    have ht : ∫ x in x₁..x₂, g (x + y₂ * I) =
        (∫ x in x₁..x₂, φ (x + y₂ * I) * (x + y₂ * I - c)⁻¹) -
          φ c * ∫ x in x₁..x₂, (x + y₂ * I - c)⁻¹ := by
      have : ∫ x in x₁..x₂, g (x + y₂ * I) =
          ∫ x in x₁..x₂, (φ (x + y₂ * I) * (x + y₂ * I - c)⁻¹ - φ c * (x + y₂ * I - c)⁻¹) :=
        intervalIntegral.integral_congr fun x _ => by
          simp only [g, ite_eq_right (hne_top x)]; ring
      rw [this, intervalIntegral.integral_sub hcont_φ_top.intervalIntegrable
        hcont_inv_top.intervalIntegrable, intervalIntegral.integral_const_mul]
    have hr : ∫ y in y₁..y₂, g (x₂ + y * I) =
        (∫ y in y₁..y₂, φ (x₂ + y * I) * (x₂ + y * I - c)⁻¹) -
          φ c * ∫ y in y₁..y₂, (x₂ + y * I - c)⁻¹ := by
      have : ∫ y in y₁..y₂, g (x₂ + y * I) =
          ∫ y in y₁..y₂, (φ (x₂ + y * I) * (x₂ + y * I - c)⁻¹ - φ c * (x₂ + y * I - c)⁻¹) :=
        intervalIntegral.integral_congr fun y _ => by
          simp only [g, ite_eq_right (hne_right y)]; ring
      rw [this, intervalIntegral.integral_sub hcont_φ_right.intervalIntegrable
        hcont_inv_right.intervalIntegrable, intervalIntegral.integral_const_mul]
    have hl : ∫ y in y₁..y₂, g (x₁ + y * I) =
        (∫ y in y₁..y₂, φ (x₁ + y * I) * (x₁ + y * I - c)⁻¹) -
          φ c * ∫ y in y₁..y₂, (x₁ + y * I - c)⁻¹ := by
      have : ∫ y in y₁..y₂, g (x₁ + y * I) =
          ∫ y in y₁..y₂, (φ (x₁ + y * I) * (x₁ + y * I - c)⁻¹ - φ c * (x₁ + y * I - c)⁻¹) :=
        intervalIntegral.integral_congr fun y _ => by
          simp only [g, ite_eq_right (hne_left y)]; ring
      rw [this, intervalIntegral.integral_sub hcont_φ_left.intervalIntegrable
        hcont_inv_left.intervalIntegrable, intervalIntegral.integral_const_mul]
    unfold rectBoundaryIntegral
    rw [hb, ht, hr, hl]
    ring
  rw [hsplit, rectBoundaryIntegral_sub_inv hx₁ hx₂ hy₁ hy₂, sub_eq_zero] at hg_zero
  rw [hg_zero, mul_comm]

theorem rectBoundaryIntegral_mul_inv_sub_exterior {φ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hφ : DifferentiableOn ℂ φ U) {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₁ < y₂)
    (hrect : Icc x₁ x₂ ×ℂ Icc y₁ y₂ ⊆ U) {c : ℂ} (hc : c ∉ Icc x₁ x₂ ×ℂ Icc y₁ y₂) :
    rectBoundaryIntegral (fun ζ => φ ζ * (ζ - c)⁻¹) x₁ x₂ y₁ y₂ = 0 := by
  let z : ℂ := ⟨x₁, y₁⟩
  let w : ℂ := ⟨x₂, y₂⟩
  have hbox : [[z.re, w.re]] ×ℂ [[z.im, w.im]] = Icc x₁ x₂ ×ℂ Icc y₁ y₂ := by
    simp [z, w, uIcc_of_le hx.le, uIcc_of_le hy.le]
  have hdiff : DifferentiableOn ℂ (fun ζ => φ ζ * (ζ - c)⁻¹)
      ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) := by
    rw [hbox]
    intro ζ hζ
    have hne : ζ ≠ c := fun h => hc (h ▸ hζ)
    exact ((hφ.differentiableAt (hU.mem_nhds (hrect hζ))).mul
      (((differentiableAt_id (x := ζ)).sub (differentiableAt_const c)).inv
        (sub_ne_zero.mpr hne))).differentiableWithinAt
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (fun ζ => φ ζ * (ζ - c)⁻¹) z w hdiff
  simpa [rectBoundaryIntegral, z, w, smul_eq_mul] using h

/-! ### 4. Square-grid Cauchy integral formula on open neighborhoods of compact sets -/

private lemma finset_sum_sub_shift {α β : Type*} [DecidableEq α] [AddCommGroup β]
    (S : Finset α) (σ : α → α) (hσ : Function.Injective σ) (h : α → β) :
    (∑ p ∈ S, h p) - (∑ p ∈ S, h (σ p)) =
      (∑ p ∈ S \ S.image σ, h p) - (∑ p ∈ S.image σ \ S, h p) := by
  set S' := S.image σ
  have h1 : ∑ p ∈ S, h (σ p) = ∑ q ∈ S', h q := (Finset.sum_image fun _ _ _ _ heq => hσ heq).symm
  rw [h1]
  have hA : ∑ p ∈ S, h p = (∑ p ∈ S \ S', h p) + ∑ p ∈ S ∩ S', h p := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S S'), Finset.sdiff_union_inter]
  have hB : ∑ q ∈ S', h q = (∑ q ∈ S' \ S, h q) + ∑ q ∈ S' ∩ S, h q := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S' S), Finset.sdiff_union_inter]
  rw [hA, hB, Finset.inter_comm S' S]
  abel

/-- **Square-grid Cauchy integral formula**: for a compact set `K ⊆ U` (`U` open in `ℂ`) and
`φ` analytic on `U`, there exist `δ > 0` and finite sets of horizontal and vertical grid segments
strictly disjoint from `K` (and inside `U`) whose Cauchy boundary integral reproduces `2πi · φ(z)`
for every `z ∈ K`. -/
theorem exists_grid_cauchy_formula {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ U) :
    ∃ (δ : ℝ) (Hpos Hneg Vpos Vneg : Finset (ℤ × ℤ)), 0 < δ ∧
      (∀ p ∈ Hpos ∪ Hneg, ∀ x ∈ Icc ((p.1 : ℝ) * δ) (((p.1 + 1 : ℤ) : ℝ) * δ),
        (x : ℂ) + (p.2 : ℝ) * δ * I ∈ U ∧ (x : ℂ) + (p.2 : ℝ) * δ * I ∉ K) ∧
      (∀ p ∈ Vpos ∪ Vneg, ∀ y ∈ Icc ((p.2 : ℝ) * δ) (((p.2 + 1 : ℤ) : ℝ) * δ),
        ((p.1 : ℝ) * δ : ℂ) + y * I ∈ U ∧ ((p.1 : ℝ) * δ : ℂ) + y * I ∉ K) ∧
      ∀ z ∈ K, 2 * π * I * φ z =
        (∑ p ∈ Hpos, ∫ x in (p.1 : ℝ) * δ..((p.1 + 1 : ℤ) : ℝ) * δ,
            φ (x + (p.2 : ℝ) * δ * I) * (x + (p.2 : ℝ) * δ * I - z)⁻¹) -
        (∑ p ∈ Hneg, ∫ x in (p.1 : ℝ) * δ..((p.1 + 1 : ℤ) : ℝ) * δ,
            φ (x + (p.2 : ℝ) * δ * I) * (x + (p.2 : ℝ) * δ * I - z)⁻¹) +
        (∑ p ∈ Vpos, I * ∫ y in (p.2 : ℝ) * δ..((p.2 + 1 : ℤ) : ℝ) * δ,
            φ ((p.1 : ℝ) * δ + y * I) * ((p.1 : ℝ) * δ + y * I - z)⁻¹) -
        (∑ p ∈ Vneg, I * ∫ y in (p.2 : ℝ) * δ..((p.2 + 1 : ℤ) : ℝ) * δ,
            φ ((p.1 : ℝ) * δ + y * I) * ((p.1 : ℝ) * δ + y * I - z)⁻¹) := by
  classical
  have hφ_diff : DifferentiableOn ℂ φ U := hφ.differentiableOn
  -- Obtain a positive radius `r` such that `ball z r ⊆ U` for all `z ∈ K`.
  have hr : ∃ r > 0, ∀ z ∈ K, Metric.ball z r ⊆ U := by
    by_cases hKne : K.Nonempty
    · obtain ⟨r, hr0, hrsub⟩ := hK.exists_thickening_subset_open hU hKU
      refine ⟨r, hr0, fun z hz w hw => hrsub ?_⟩
      rw [Metric.mem_thickening_iff]
      exact ⟨z, hz, by simpa [Metric.mem_ball] using hw⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, one_pos, fun z hz => by simp [hKne] at hz⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := hr
  set δ : ℝ := r / 10
  have hδ : 0 < δ := by positivity
  -- Bound `K` inside `[-R, R]^2`.
  obtain ⟨R, hR_pos, hK_bd⟩ : ∃ R > 0, ∀ z ∈ K, |z.re| ≤ R ∧ |z.im| ≤ R := by
    obtain ⟨C, hC⟩ := hK.isBounded.subset_closedBall 0
    refine ⟨max C 1, by positivity, fun z hz => ?_⟩
    have h1 : ‖z‖ ≤ max C 1 := (by simpa using hC hz : ‖z‖ ≤ C).trans (le_max_left _ _)
    exact ⟨(abs_re_le_norm z).trans h1, (abs_im_le_norm z).trans h1⟩
  set M : ℤ := Int.ceil ((R + 4 * δ) / δ) + 2
  have hM_nn : 0 ≤ M := by
    have : (0 : ℝ) < (R + 4 * δ) / δ := by positivity
    have : (0 : ℤ) ≤ Int.ceil ((R + 4 * δ) / δ) := Int.ceil_nonneg this.le
    omega
  let box : Finset (ℤ × ℤ) := (Finset.Icc (-M) M) ×ˢ (Finset.Icc (-M) M)
  let inGrid (p : ℤ × ℤ) : Prop :=
    ∃ z ∈ K, |z.re - ((p.1 : ℝ) + 1 / 2) * δ| ≤ 3 / 2 * δ ∧
      |z.im - ((p.2 : ℝ) + 1 / 2) * δ| ≤ 3 / 2 * δ
  let S : Finset (ℤ × ℤ) := box.filter inGrid
  have hmem_S_iff : ∀ p : ℤ × ℤ, p ∈ S ↔ inGrid p := by
    intro p
    simp only [S, Finset.mem_filter, and_iff_right_iff_imp]
    rintro ⟨z, hzK, hre, him⟩
    obtain ⟨hreK, himK⟩ := hK_bd z hzK
    have habs_p1 : |(p.1 : ℝ)| ≤ (R + 4 * δ) / δ := by
      have h1 : |(p.1 : ℝ) * δ| ≤ R + 2 * δ := by
        have h2 : |((p.1 : ℝ) + 1 / 2) * δ| ≤ R + 3 / 2 * δ := by
          have := abs_sub_abs_le_abs_sub (((p.1 : ℝ) + 1 / 2) * δ) z.re
          rw [abs_sub_comm] at this
          linarith
        have h3 : |(p.1 : ℝ) * δ - ((p.1 : ℝ) + 1 / 2) * δ| = 1 / 2 * δ := by
          rw [show (p.1 : ℝ) * δ - ((p.1 : ℝ) + 1 / 2) * δ = -(1 / 2 * δ) by ring, abs_neg,
            abs_of_pos (by positivity)]
        have := abs_sub_abs_le_abs_sub ((p.1 : ℝ) * δ) (((p.1 : ℝ) + 1 / 2) * δ)
        linarith
      rw [abs_mul, abs_of_pos hδ] at h1
      rw [le_div_iff₀ hδ]
      linarith
    have habs_p2 : |(p.2 : ℝ)| ≤ (R + 4 * δ) / δ := by
      have h1 : |(p.2 : ℝ) * δ| ≤ R + 2 * δ := by
        have h2 : |((p.2 : ℝ) + 1 / 2) * δ| ≤ R + 3 / 2 * δ := by
          have := abs_sub_abs_le_abs_sub (((p.2 : ℝ) + 1 / 2) * δ) z.im
          rw [abs_sub_comm] at this
          linarith
        have h3 : |(p.2 : ℝ) * δ - ((p.2 : ℝ) + 1 / 2) * δ| = 1 / 2 * δ := by
          rw [show (p.2 : ℝ) * δ - ((p.2 : ℝ) + 1 / 2) * δ = -(1 / 2 * δ) by ring, abs_neg,
            abs_of_pos (by positivity)]
        have := abs_sub_abs_le_abs_sub ((p.2 : ℝ) * δ) (((p.2 : ℝ) + 1 / 2) * δ)
        linarith
      rw [abs_mul, abs_of_pos hδ] at h1
      rw [le_div_iff₀ hδ]
      linarith
    have hM_ge : (R + 4 * δ) / δ ≤ (M : ℝ) := by
      have h1 : (R + 4 * δ) / δ ≤ (Int.ceil ((R + 4 * δ) / δ) : ℝ) := Int.le_ceil _
      have h2 : (Int.ceil ((R + 4 * δ) / δ) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (show Int.ceil ((R + 4 * δ) / δ) ≤ M by omega)
      exact h1.trans h2
    have hp1 : -M ≤ p.1 ∧ p.1 ≤ M := by
      have h' := abs_le.1 (habs_p1.trans hM_ge)
      exact ⟨by exact_mod_cast h'.1, by exact_mod_cast h'.2⟩
    have hp2 : -M ≤ p.2 ∧ p.2 ≤ M := by
      have h' := abs_le.1 (habs_p2.trans hM_ge)
      exact ⟨by exact_mod_cast h'.1, by exact_mod_cast h'.2⟩
    exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 hp1, Finset.mem_Icc.2 hp2⟩
  -- Every grid square `p ∈ S` is contained in `U`.
  have hQ_sub_U : ∀ p ∈ S,
      Icc ((p.1 : ℝ) * δ) (((p.1 + 1 : ℤ) : ℝ) * δ) ×ℂ
        Icc ((p.2 : ℝ) * δ) (((p.2 + 1 : ℤ) : ℝ) * δ) ⊆ U := by
    intro p hp ζ hζ
    obtain ⟨z, hzK, hre, him⟩ := (hmem_S_iff p).1 hp
    refine hr_sub z hzK ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hζre : |ζ.re - ((p.1 : ℝ) + 1 / 2) * δ| ≤ 1 / 2 * δ := by
      rw [abs_le]
      have h1 : (p.1 : ℝ) * δ ≤ ζ.re := hζ.1.1
      have h2 : ζ.re ≤ ((p.1 : ℝ) + 1) * δ := by
        simpa [Int.cast_add, Int.cast_one] using hζ.1.2
      constructor <;> linarith
    have hζim : |ζ.im - ((p.2 : ℝ) + 1 / 2) * δ| ≤ 1 / 2 * δ := by
      rw [abs_le]
      have h1 : (p.2 : ℝ) * δ ≤ ζ.im := hζ.2.1
      have h2 : ζ.im ≤ ((p.2 : ℝ) + 1) * δ := by
        simpa [Int.cast_add, Int.cast_one] using hζ.2.2
      constructor <;> linarith
    have hdre : |ζ.re - z.re| ≤ 2 * δ := by
      calc |ζ.re - z.re|
          = |(ζ.re - ((p.1 : ℝ) + 1 / 2) * δ) + (((p.1 : ℝ) + 1 / 2) * δ - z.re)| := by ring_nf
        _ ≤ |ζ.re - ((p.1 : ℝ) + 1 / 2) * δ| + |((p.1 : ℝ) + 1 / 2) * δ - z.re| := abs_add_le _ _
        _ = |ζ.re - ((p.1 : ℝ) + 1 / 2) * δ| + |z.re - ((p.1 : ℝ) + 1 / 2) * δ| := by
            rw [abs_sub_comm (((p.1 : ℝ) + 1 / 2) * δ) z.re]
        _ ≤ 1 / 2 * δ + 3 / 2 * δ := add_le_add hζre hre
        _ = 2 * δ := by ring
    have hdim : |ζ.im - z.im| ≤ 2 * δ := by
      calc |ζ.im - z.im|
          = |(ζ.im - ((p.2 : ℝ) + 1 / 2) * δ) + (((p.2 : ℝ) + 1 / 2) * δ - z.im)| := by ring_nf
        _ ≤ |ζ.im - ((p.2 : ℝ) + 1 / 2) * δ| + |((p.2 : ℝ) + 1 / 2) * δ - z.im| := abs_add_le _ _
        _ = |ζ.im - ((p.2 : ℝ) + 1 / 2) * δ| + |z.im - ((p.2 : ℝ) + 1 / 2) * δ| := by
            rw [abs_sub_comm (((p.2 : ℝ) + 1 / 2) * δ) z.im]
        _ ≤ 1 / 2 * δ + 3 / 2 * δ := add_le_add hζim him
        _ = 2 * δ := by ring
    have hnorm : ‖ζ - z‖ ≤ |ζ.re - z.re| + |ζ.im - z.im| := by
      simpa using Complex.norm_le_abs_re_add_abs_im (ζ - z)
    have : 4 * δ < r := by simp only [δ]; linarith
    linarith
  -- Define boundary edge sets.
  let shiftY : ℤ × ℤ → ℤ × ℤ := fun p => (p.1, p.2 + 1)
  let shiftX : ℤ × ℤ → ℤ × ℤ := fun p => (p.1 + 1, p.2)
  have hshiftY : Function.Injective shiftY := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
    simp only [shiftY, Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
  have hshiftX : Function.Injective shiftX := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
    simp only [shiftX, Prod.mk.injEq] at h; exact Prod.ext (by omega) h.2
  let Hpos : Finset (ℤ × ℤ) := S \ S.image shiftY
  let Hneg : Finset (ℤ × ℤ) := S.image shiftY \ S
  let Vpos : Finset (ℤ × ℤ) := S.image shiftX \ S
  let Vneg : Finset (ℤ × ℤ) := S \ S.image shiftX
  -- Every boundary edge lies in `U` and stays at `L∞`-distance `≥ δ / 2` from `K`.
  have hH_props : ∀ p ∈ Hpos ∪ Hneg, ∀ x ∈ Icc ((p.1 : ℝ) * δ) (((p.1 + 1 : ℤ) : ℝ) * δ),
      (x : ℂ) + (p.2 : ℝ) * δ * I ∈ U ∧
      ∀ z ∈ K, δ / 2 ≤ max |x - z.re| |(p.2 : ℝ) * δ - z.im| := by
    intro p hp x hx
    have hUmem : (x : ℂ) + (p.2 : ℝ) * δ * I ∈ U := by
      rcases Finset.mem_union.1 hp with hp1 | hp2
      · have hpS : p ∈ S := (Finset.mem_sdiff.1 hp1).1
        exact hQ_sub_U p hpS ⟨by simpa using hx, by
          simp [Int.cast_add, Int.cast_one]; linarith⟩
      · obtain ⟨q, hqS, hqp⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hp2).1
        have h1 : q.1 = p.1 := by simpa [shiftY] using congrArg Prod.fst hqp
        have h2 : q.2 + 1 = p.2 := by simpa [shiftY] using congrArg Prod.snd hqp
        refine hQ_sub_U q hqS ⟨by simpa [h1] using hx, ?_⟩
        have him : (((x : ℂ) + (p.2 : ℝ) * δ * I).im) = (p.2 : ℝ) * δ := by simp
        rw [Set.mem_preimage, Set.mem_Icc, him, ← h2]
        refine ⟨?_, le_rfl⟩
        push_cast
        linarith
    refine ⟨hUmem, fun z hzK => ?_⟩
    by_contra hlt
    push Not at hlt
    have hx_dist : |x - z.re| < δ / 2 := (le_max_left _ _).trans_lt hlt
    have hy_dist : |(p.2 : ℝ) * δ - z.im| < δ / 2 := (le_max_right _ _).trans_lt hlt
    have hx_mid : |x - ((p.1 : ℝ) + 1 / 2) * δ| ≤ 1 / 2 * δ := by
      rw [abs_le]
      have h2 : x ≤ ((p.1 : ℝ) + 1) * δ := by simpa [Int.cast_add, Int.cast_one] using hx.2
      constructor <;> linarith [hx.1]
    have hz_re : |z.re - ((p.1 : ℝ) + 1 / 2) * δ| ≤ 3 / 2 * δ := by
      have := abs_add_le (z.re - x) (x - ((p.1 : ℝ) + 1 / 2) * δ)
      rw [show z.re - x + (x - ((p.1 : ℝ) + 1 / 2) * δ) = z.re - ((p.1 : ℝ) + 1 / 2) * δ by ring,
        abs_sub_comm z.re x] at this
      linarith
    rcases Finset.mem_union.1 hp with hp1 | hp2
    · have hnot : (p.1, p.2 - 1) ∉ S := fun hmem =>
        (Finset.mem_sdiff.1 hp1).2 (Finset.mem_image.2 ⟨(p.1, p.2 - 1), hmem, by
          simp [shiftY]⟩)
      have hz_im : |z.im - (((p.2 - 1 : ℤ) : ℝ) + 1 / 2) * δ| ≤ 3 / 2 * δ := by
        have h1 : |z.im - (p.2 : ℝ) * δ| < δ / 2 := by rwa [abs_sub_comm]
        have h2 : |(p.2 : ℝ) * δ - (((p.2 - 1 : ℤ) : ℝ) + 1 / 2) * δ| = 1 / 2 * δ := by
          push_cast
          rw [show (p.2 : ℝ) * δ - ((p.2 : ℝ) - 1 + 1 / 2) * δ = 1 / 2 * δ by ring,
            abs_of_pos (by positivity)]
        have := abs_add_le (z.im - (p.2 : ℝ) * δ)
          ((p.2 : ℝ) * δ - (((p.2 - 1 : ℤ) : ℝ) + 1 / 2) * δ)
        rw [show z.im - (p.2 : ℝ) * δ + ((p.2 : ℝ) * δ - (((p.2 - 1 : ℤ) : ℝ) + 1 / 2) * δ) =
            z.im - (((p.2 - 1 : ℤ) : ℝ) + 1 / 2) * δ by ring] at this
        linarith
      exact hnot ((hmem_S_iff (p.1, p.2 - 1)).2 ⟨z, hzK, hz_re, hz_im⟩)
    · have hnot : p ∉ S := (Finset.mem_sdiff.1 hp2).2
      have hz_im : |z.im - ((p.2 : ℝ) + 1 / 2) * δ| ≤ 3 / 2 * δ := by
        have h1 : |z.im - (p.2 : ℝ) * δ| < δ / 2 := by rwa [abs_sub_comm]
        have h2 : |(p.2 : ℝ) * δ - ((p.2 : ℝ) + 1 / 2) * δ| = 1 / 2 * δ := by
          rw [show (p.2 : ℝ) * δ - ((p.2 : ℝ) + 1 / 2) * δ = -(1 / 2 * δ) by ring, abs_neg,
            abs_of_pos (by positivity)]
        have := abs_add_le (z.im - (p.2 : ℝ) * δ) ((p.2 : ℝ) * δ - ((p.2 : ℝ) + 1 / 2) * δ)
        rw [show z.im - (p.2 : ℝ) * δ + ((p.2 : ℝ) * δ - ((p.2 : ℝ) + 1 / 2) * δ) =
            z.im - ((p.2 : ℝ) + 1 / 2) * δ by ring] at this
        linarith
      exact hnot ((hmem_S_iff p).2 ⟨z, hzK, hz_re, hz_im⟩)
  have hV_props : ∀ p ∈ Vpos ∪ Vneg, ∀ y ∈ Icc ((p.2 : ℝ) * δ) (((p.2 + 1 : ℤ) : ℝ) * δ),
      ((p.1 : ℝ) * δ : ℂ) + y * I ∈ U ∧
      ∀ z ∈ K, δ / 2 ≤ max |(p.1 : ℝ) * δ - z.re| |y - z.im| := by
    intro p hp y hy
    have hUmem : ((p.1 : ℝ) * δ : ℂ) + y * I ∈ U := by
      rcases Finset.mem_union.1 hp with hp1 | hp2
      · obtain ⟨q, hqS, hqp⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hp1).1
        have h1 : q.1 + 1 = p.1 := by simpa [shiftX] using congrArg Prod.fst hqp
        have h2 : q.2 = p.2 := by simpa [shiftX] using congrArg Prod.snd hqp
        refine hQ_sub_U q hqS ⟨?_, by simpa [h2] using hy⟩
        have hre : ((((p.1 : ℝ) * δ : ℂ) + y * I).re) = (p.1 : ℝ) * δ := by simp
        rw [Set.mem_preimage, Set.mem_Icc, hre, ← h1]
        refine ⟨?_, le_rfl⟩
        push_cast
        linarith
      · have hpS : p ∈ S := (Finset.mem_sdiff.1 hp2).1
        exact hQ_sub_U p hpS ⟨by simp [Int.cast_add, Int.cast_one]; linarith, by simpa using hy⟩
    refine ⟨hUmem, fun z hzK => ?_⟩
    by_contra hlt
    push Not at hlt
    have hx_dist : |(p.1 : ℝ) * δ - z.re| < δ / 2 := (le_max_left _ _).trans_lt hlt
    have hy_dist : |y - z.im| < δ / 2 := (le_max_right _ _).trans_lt hlt
    have hy_mid : |y - ((p.2 : ℝ) + 1 / 2) * δ| ≤ 1 / 2 * δ := by
      rw [abs_le]
      have h2 : y ≤ ((p.2 : ℝ) + 1) * δ := by simpa [Int.cast_add, Int.cast_one] using hy.2
      constructor <;> linarith [hy.1]
    have hz_im : |z.im - ((p.2 : ℝ) + 1 / 2) * δ| ≤ 3 / 2 * δ := by
      have := abs_add_le (z.im - y) (y - ((p.2 : ℝ) + 1 / 2) * δ)
      rw [show z.im - y + (y - ((p.2 : ℝ) + 1 / 2) * δ) = z.im - ((p.2 : ℝ) + 1 / 2) * δ by ring,
        abs_sub_comm z.im y] at this
      linarith
    rcases Finset.mem_union.1 hp with hp1 | hp2
    · have hnot : p ∉ S := (Finset.mem_sdiff.1 hp1).2
      have hz_re : |z.re - ((p.1 : ℝ) + 1 / 2) * δ| ≤ 3 / 2 * δ := by
        have h1 : |z.re - (p.1 : ℝ) * δ| < δ / 2 := by rwa [abs_sub_comm]
        have h2 : |(p.1 : ℝ) * δ - ((p.1 : ℝ) + 1 / 2) * δ| = 1 / 2 * δ := by
          rw [show (p.1 : ℝ) * δ - ((p.1 : ℝ) + 1 / 2) * δ = -(1 / 2 * δ) by ring, abs_neg,
            abs_of_pos (by positivity)]
        have := abs_add_le (z.re - (p.1 : ℝ) * δ) ((p.1 : ℝ) * δ - ((p.1 : ℝ) + 1 / 2) * δ)
        rw [show z.re - (p.1 : ℝ) * δ + ((p.1 : ℝ) * δ - ((p.1 : ℝ) + 1 / 2) * δ) =
            z.re - ((p.1 : ℝ) + 1 / 2) * δ by ring] at this
        linarith
      exact hnot ((hmem_S_iff p).2 ⟨z, hzK, hz_re, hz_im⟩)
    · have hnot : (p.1 - 1, p.2) ∉ S := fun hmem =>
        (Finset.mem_sdiff.1 hp2).2 (Finset.mem_image.2 ⟨(p.1 - 1, p.2), hmem, by
          simp [shiftX]⟩)
      have hz_re : |z.re - (((p.1 - 1 : ℤ) : ℝ) + 1 / 2) * δ| ≤ 3 / 2 * δ := by
        have h1 : |z.re - (p.1 : ℝ) * δ| < δ / 2 := by rwa [abs_sub_comm]
        have h2 : |(p.1 : ℝ) * δ - (((p.1 - 1 : ℤ) : ℝ) + 1 / 2) * δ| = 1 / 2 * δ := by
          push_cast
          rw [show (p.1 : ℝ) * δ - ((p.1 : ℝ) - 1 + 1 / 2) * δ = 1 / 2 * δ by ring,
            abs_of_pos (by positivity)]
        have := abs_add_le (z.re - (p.1 : ℝ) * δ)
          ((p.1 : ℝ) * δ - (((p.1 - 1 : ℤ) : ℝ) + 1 / 2) * δ)
        rw [show z.re - (p.1 : ℝ) * δ + ((p.1 : ℝ) * δ - (((p.1 - 1 : ℤ) : ℝ) + 1 / 2) * δ) =
            z.re - (((p.1 - 1 : ℤ) : ℝ) + 1 / 2) * δ by ring] at this
        linarith
      exact hnot ((hmem_S_iff (p.1 - 1, p.2)).2 ⟨z, hzK, hz_re, hz_im⟩)
  refine ⟨δ, Hpos, Hneg, Vpos, Vneg, hδ, ?_, ?_, ?_⟩
  · intro p hp x hx
    obtain ⟨h1, h2⟩ := hH_props p hp x hx
    refine ⟨h1, fun hKmem => ?_⟩
    have := h2 _ hKmem
    simp at this
    linarith
  · intro p hp y hy
    obtain ⟨h1, h2⟩ := hV_props p hp y hy
    refine ⟨h1, fun hKmem => ?_⟩
    have := h2 _ hKmem
    simp at this
    linarith
  -- Prove the Cauchy identity for every `z ∈ K` by continuity from nearby non-grid points.
  let RHS : ℂ → ℂ := fun w =>
    (∑ p ∈ Hpos, ∫ x in (p.1 : ℝ) * δ..((p.1 + 1 : ℤ) : ℝ) * δ,
        φ (x + (p.2 : ℝ) * δ * I) * (x + (p.2 : ℝ) * δ * I - w)⁻¹) -
    (∑ p ∈ Hneg, ∫ x in (p.1 : ℝ) * δ..((p.1 + 1 : ℤ) : ℝ) * δ,
        φ (x + (p.2 : ℝ) * δ * I) * (x + (p.2 : ℝ) * δ * I - w)⁻¹) +
    (∑ p ∈ Vpos, I * ∫ y in (p.2 : ℝ) * δ..((p.2 + 1 : ℤ) : ℝ) * δ,
        φ ((p.1 : ℝ) * δ + y * I) * ((p.1 : ℝ) * δ + y * I - w)⁻¹) -
    (∑ p ∈ Vneg, I * ∫ y in (p.2 : ℝ) * δ..((p.2 + 1 : ℤ) : ℝ) * δ,
        φ ((p.1 : ℝ) * δ + y * I) * ((p.1 : ℝ) * δ + y * I - w)⁻¹)
  -- For any `w` off all grid lines that is within `δ / 4` of `z ∈ K`, `RHS w = 2πi φ w`.
  have hRHS_off_grid : ∀ z ∈ K, ∀ w : ℂ,
      |w.re - z.re| < δ / 4 → |w.im - z.im| < δ / 4 →
      (∀ i : ℤ, w.re ≠ (i : ℝ) * δ) → (∀ j : ℤ, w.im ≠ (j : ℝ) * δ) →
      2 * π * I * φ w = RHS w := by
    intro z hzK w hwre hwim hngre hngim
    set i₀ : ℤ := Int.floor (w.re / δ)
    set j₀ : ℤ := Int.floor (w.im / δ)
    have hi₀_lt : (i₀ : ℝ) * δ < w.re := by
      have hle : (i₀ : ℝ) * δ ≤ w.re := (le_div_iff₀ hδ).1 (Int.floor_le (w.re / δ))
      exact lt_of_le_of_ne hle (hngre i₀).symm
    have hi₀_gt : w.re < ((i₀ + 1 : ℤ) : ℝ) * δ := by
      have := (div_lt_iff₀ hδ).1 (Int.lt_floor_add_one (w.re / δ))
      simpa [Int.cast_add, Int.cast_one] using this
    have hj₀_lt : (j₀ : ℝ) * δ < w.im := by
      have hle : (j₀ : ℝ) * δ ≤ w.im := (le_div_iff₀ hδ).1 (Int.floor_le (w.im / δ))
      exact lt_of_le_of_ne hle (hngim j₀).symm
    have hj₀_gt : w.im < ((j₀ + 1 : ℤ) : ℝ) * δ := by
      have := (div_lt_iff₀ hδ).1 (Int.lt_floor_add_one (w.im / δ))
      simpa [Int.cast_add, Int.cast_one] using this
    have hp₀_mem : (i₀, j₀) ∈ S := by
      refine (hmem_S_iff (i₀, j₀)).2 ⟨z, hzK, ?_, ?_⟩
      · have h1 : |w.re - ((i₀ : ℝ) + 1 / 2) * δ| ≤ 1 / 2 * δ := by
          rw [abs_le]
          have hgt' : w.re < ((i₀ : ℝ) + 1) * δ := by
            simpa [Int.cast_add, Int.cast_one] using hi₀_gt
          constructor <;> linarith
        have := abs_add_le (z.re - w.re) (w.re - ((i₀ : ℝ) + 1 / 2) * δ)
        rw [show z.re - w.re + (w.re - ((i₀ : ℝ) + 1 / 2) * δ) =
            z.re - ((i₀ : ℝ) + 1 / 2) * δ by ring, abs_sub_comm z.re w.re] at this
        linarith
      · have h1 : |w.im - ((j₀ : ℝ) + 1 / 2) * δ| ≤ 1 / 2 * δ := by
          rw [abs_le]
          have hgt' : w.im < ((j₀ : ℝ) + 1) * δ := by
            simpa [Int.cast_add, Int.cast_one] using hj₀_gt
          constructor <;> linarith
        have := abs_add_le (z.im - w.im) (w.im - ((j₀ : ℝ) + 1 / 2) * δ)
        rw [show z.im - w.im + (w.im - ((j₀ : ℝ) + 1 / 2) * δ) =
            z.im - ((j₀ : ℝ) + 1 / 2) * δ by ring, abs_sub_comm z.im w.im] at this
        linarith
    have hsum_rect : ∑ p ∈ S, rectBoundaryIntegral (fun ζ => φ ζ * (ζ - w)⁻¹)
        ((p.1 : ℝ) * δ) (((p.1 + 1 : ℤ) : ℝ) * δ) ((p.2 : ℝ) * δ) (((p.2 + 1 : ℤ) : ℝ) * δ) =
        RHS w := by
      let H : ℤ × ℤ → ℂ := fun p =>
        ∫ x in (p.1 : ℝ) * δ..((p.1 + 1 : ℤ) : ℝ) * δ,
          φ (x + (p.2 : ℝ) * δ * I) * (x + (p.2 : ℝ) * δ * I - w)⁻¹
      let V : ℤ × ℤ → ℂ := fun p =>
        I * ∫ y in (p.2 : ℝ) * δ..((p.2 + 1 : ℤ) : ℝ) * δ,
          φ ((p.1 : ℝ) * δ + y * I) * ((p.1 : ℝ) * δ + y * I - w)⁻¹
      have hterm : ∀ p : ℤ × ℤ,
          rectBoundaryIntegral (fun ζ => φ ζ * (ζ - w)⁻¹)
            ((p.1 : ℝ) * δ) (((p.1 + 1 : ℤ) : ℝ) * δ) ((p.2 : ℝ) * δ) (((p.2 + 1 : ℤ) : ℝ) * δ) =
          (H p - H (shiftY p)) + (V (shiftX p) - V p) := fun p => by
        simp only [rectBoundaryIntegral, H, V, shiftY, shiftX, Complex.ofReal_mul]
        ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        finset_sum_sub_shift S shiftY hshiftY H]
      have hV := finset_sum_sub_shift S shiftX hshiftX V
      have hV' : (∑ p ∈ S, V (shiftX p)) - (∑ p ∈ S, V p) =
          (∑ p ∈ Vpos, V p) - (∑ p ∈ Vneg, V p) := by
        have := congrArg Neg.neg hV
        simpa [Vpos, Vneg, neg_sub] using this
      rw [hV']
      simp only [RHS, Hpos, Hneg, H, V]
      ring
    rw [← hsum_rect, Finset.sum_eq_single (i₀, j₀)]
    · exact (rectBoundaryIntegral_mul_inv_sub_interior hU hφ_diff
        (by push_cast; linarith) (by push_cast; linarith)
        (hQ_sub_U (i₀, j₀) hp₀_mem) hi₀_lt hi₀_gt hj₀_lt hj₀_gt).symm
    · intro p hp hne_p
      refine rectBoundaryIntegral_mul_inv_sub_exterior hU hφ_diff
        (by push_cast; linarith) (by push_cast; linarith) (hQ_sub_U p hp) ?_
      intro hw_in
      apply hne_p
      ext
      · have h1 : (p.1 : ℝ) * δ ≤ w.re := hw_in.1.1
        have h2 : w.re ≤ ((p.1 + 1 : ℤ) : ℝ) * δ := hw_in.1.2
        have hlt1 : (p.1 : ℝ) < (i₀ : ℝ) + 1 := by
          have : (p.1 : ℝ) * δ < ((i₀ : ℝ) + 1) * δ :=
            h1.trans_lt (by simpa [Int.cast_add, Int.cast_one] using hi₀_gt)
          exact (mul_lt_mul_iff_left₀ hδ).1 this
        have hlt2 : (i₀ : ℝ) < (p.1 : ℝ) + 1 := by
          have : (i₀ : ℝ) * δ < ((p.1 : ℝ) + 1) * δ :=
            hi₀_lt.trans_le (by simpa [Int.cast_add, Int.cast_one] using h2)
          exact (mul_lt_mul_iff_left₀ hδ).1 this
        have hi1 : p.1 < i₀ + 1 := by exact_mod_cast hlt1
        have hi2 : i₀ < p.1 + 1 := by exact_mod_cast hlt2
        omega
      · have h1 : (p.2 : ℝ) * δ ≤ w.im := hw_in.2.1
        have h2 : w.im ≤ ((p.2 + 1 : ℤ) : ℝ) * δ := hw_in.2.2
        have hlt1 : (p.2 : ℝ) < (j₀ : ℝ) + 1 := by
          have : (p.2 : ℝ) * δ < ((j₀ : ℝ) + 1) * δ :=
            h1.trans_lt (by simpa [Int.cast_add, Int.cast_one] using hj₀_gt)
          exact (mul_lt_mul_iff_left₀ hδ).1 this
        have hlt2 : (j₀ : ℝ) < (p.2 : ℝ) + 1 := by
          have : (j₀ : ℝ) * δ < ((p.2 : ℝ) + 1) * δ :=
            hj₀_lt.trans_le (by simpa [Int.cast_add, Int.cast_one] using h2)
          exact (mul_lt_mul_iff_left₀ hδ).1 this
        have hj1 : p.2 < j₀ + 1 := by exact_mod_cast hlt1
        have hj2 : j₀ < p.2 + 1 := by exact_mod_cast hlt2
        omega
    · intro hnot; exact absurd hp₀_mem hnot
  -- Conclude for every `z ∈ K` by continuity of both sides at `z`.
  intro z hzK
  have hRHS_cont : ContinuousAt RHS z := by
    have hcont_H : ∀ p ∈ Hpos ∪ Hneg,
        ContinuousAt (fun w => ∫ x in (p.1 : ℝ) * δ..((p.1 + 1 : ℤ) : ℝ) * δ,
          φ (x + (p.2 : ℝ) * δ * I) * (x + (p.2 : ℝ) * δ * I - w)⁻¹) z := by
      intro p hp
      have hab : (p.1 : ℝ) * δ ≤ ((p.1 + 1 : ℤ) : ℝ) * δ := by push_cast; linarith
      have hsep : ∀ x ∈ Icc ((p.1 : ℝ) * δ) (((p.1 + 1 : ℤ) : ℝ) * δ),
          ∀ w ∈ Metric.ball z (δ / 4), δ / 4 ≤ ‖(x : ℂ) + (p.2 : ℝ) * δ * I - w‖ := by
        intro x hx w hw
        have hge := (hH_props p hp x hx).2 z hzK
        have hw_norm : ‖w - z‖ < δ / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have hw_re : |w.re - z.re| < δ / 4 := (abs_re_le_norm (w - z)).trans_lt hw_norm
        have hw_im : |w.im - z.im| < δ / 4 := (abs_im_le_norm (w - z)).trans_lt hw_norm
        rcases le_max_iff.1 hge with h1 | h2
        · have hre : δ / 4 ≤ |x - w.re| := by
            have := abs_add_le (x - w.re) (w.re - z.re)
            rw [show x - w.re + (w.re - z.re) = x - z.re by ring] at this
            linarith
          exact hre.trans (by simpa using abs_re_le_norm ((x : ℂ) + (p.2 : ℝ) * δ * I - w))
        · have him : δ / 4 ≤ |(p.2 : ℝ) * δ - w.im| := by
            have := abs_add_le ((p.2 : ℝ) * δ - w.im) (w.im - z.im)
            rw [show (p.2 : ℝ) * δ - w.im + (w.im - z.im) = (p.2 : ℝ) * δ - z.im by ring] at this
            linarith
          exact him.trans (by simpa using abs_im_le_norm ((x : ℂ) + (p.2 : ℝ) * δ * I - w))
      have hφ_cont : ContinuousOn (fun x : ℝ => φ (x + (p.2 : ℝ) * δ * I))
          (Icc ((p.1 : ℝ) * δ) (((p.1 + 1 : ℤ) : ℝ) * δ)) :=
        hφ_diff.continuousOn.comp (by fun_prop) fun x hx => (hH_props p hp x hx).1
      obtain ⟨Cφ, hCφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
      have hlim : Tendsto (fun w => ∫ x in Ioc ((p.1 : ℝ) * δ) (((p.1 + 1 : ℤ) : ℝ) * δ),
          φ (x + (p.2 : ℝ) * δ * I) * (x + (p.2 : ℝ) * δ * I - w)⁻¹) (𝓝 z)
          (𝓝 (∫ x in Ioc ((p.1 : ℝ) * δ) (((p.1 + 1 : ℤ) : ℝ) * δ),
          φ (x + (p.2 : ℝ) * δ * I) * (x + (p.2 : ℝ) * δ * I - z)⁻¹)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun _ => max Cφ 0 * (4 / δ))
          ?_ ?_ (integrableOn_const (by simp)) ?_
        · filter_upwards [Metric.ball_mem_nhds z (by positivity : 0 < δ / 4)] with w hw
          have hcw : ContinuousOn (fun x : ℝ =>
              φ (x + (p.2 : ℝ) * δ * I) * (x + (p.2 : ℝ) * δ * I - w)⁻¹)
              (Icc ((p.1 : ℝ) * δ) (((p.1 + 1 : ℤ) : ℝ) * δ)) :=
            hφ_cont.mul (ContinuousOn.inv₀ (by fun_prop) fun x hx h0 => by
              have := hsep x hx w hw; rw [h0, norm_zero] at this; linarith)
          exact (hcw.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self
        · filter_upwards [Metric.ball_mem_nhds z (by positivity : 0 < δ / 4)] with w hw
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          have hxIcc := Ioc_subset_Icc_self hx
          rw [norm_mul, norm_inv]
          calc ‖φ (x + (p.2 : ℝ) * δ * I)‖ * ‖(x : ℂ) + (p.2 : ℝ) * δ * I - w‖⁻¹
              ≤ max Cφ 0 * (δ / 4)⁻¹ :=
                mul_le_mul ((hCφ x hxIcc).trans (le_max_left _ _))
                  (inv_anti₀ (by positivity) (hsep x hxIcc w hw)) (by positivity) (le_max_right _ _)
            _ = max Cφ 0 * (4 / δ) := by ring
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          have hne : (x : ℂ) + (p.2 : ℝ) * δ * I - z ≠ 0 := fun h0 => by
            have := hsep x (Ioc_subset_Icc_self hx) z (Metric.mem_ball_self (by positivity))
            rw [h0, norm_zero] at this; linarith
          exact continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).inv₀ hne)
      simpa only [ContinuousAt, intervalIntegral.integral_of_le hab] using hlim
    have hcont_V : ∀ p ∈ Vpos ∪ Vneg,
        ContinuousAt (fun w => I * ∫ y in (p.2 : ℝ) * δ..((p.2 + 1 : ℤ) : ℝ) * δ,
          φ ((p.1 : ℝ) * δ + y * I) * ((p.1 : ℝ) * δ + y * I - w)⁻¹) z := by
      intro p hp
      have hab : (p.2 : ℝ) * δ ≤ ((p.2 + 1 : ℤ) : ℝ) * δ := by push_cast; linarith
      have hsep : ∀ y ∈ Icc ((p.2 : ℝ) * δ) (((p.2 + 1 : ℤ) : ℝ) * δ),
          ∀ w ∈ Metric.ball z (δ / 4), δ / 4 ≤ ‖((p.1 : ℝ) * δ : ℂ) + y * I - w‖ := by
        intro y hy w hw
        have hge := (hV_props p hp y hy).2 z hzK
        have hw_norm : ‖w - z‖ < δ / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have hw_re : |w.re - z.re| < δ / 4 := (abs_re_le_norm (w - z)).trans_lt hw_norm
        have hw_im : |w.im - z.im| < δ / 4 := (abs_im_le_norm (w - z)).trans_lt hw_norm
        rcases le_max_iff.1 hge with h1 | h2
        · have hre : δ / 4 ≤ |(p.1 : ℝ) * δ - w.re| := by
            have := abs_add_le ((p.1 : ℝ) * δ - w.re) (w.re - z.re)
            rw [show (p.1 : ℝ) * δ - w.re + (w.re - z.re) = (p.1 : ℝ) * δ - z.re by ring] at this
            linarith
          exact hre.trans (by simpa using abs_re_le_norm (((p.1 : ℝ) * δ : ℂ) + y * I - w))
        · have him : δ / 4 ≤ |y - w.im| := by
            have := abs_add_le (y - w.im) (w.im - z.im)
            rw [show y - w.im + (w.im - z.im) = y - z.im by ring] at this
            linarith
          exact him.trans (by simpa using abs_im_le_norm (((p.1 : ℝ) * δ : ℂ) + y * I - w))
      have hφ_cont : ContinuousOn (fun y : ℝ => φ (((p.1 : ℝ) * δ : ℂ) + y * I))
          (Icc ((p.2 : ℝ) * δ) (((p.2 + 1 : ℤ) : ℝ) * δ)) :=
        hφ_diff.continuousOn.comp (by fun_prop) fun y hy => (hV_props p hp y hy).1
      obtain ⟨Cφ, hCφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
      refine continuousAt_const.mul ?_
      have hlim : Tendsto (fun w => ∫ y in Ioc ((p.2 : ℝ) * δ) (((p.2 + 1 : ℤ) : ℝ) * δ),
          φ (((p.1 : ℝ) * δ : ℂ) + y * I) * (((p.1 : ℝ) * δ : ℂ) + y * I - w)⁻¹) (𝓝 z)
          (𝓝 (∫ y in Ioc ((p.2 : ℝ) * δ) (((p.2 + 1 : ℤ) : ℝ) * δ),
          φ (((p.1 : ℝ) * δ : ℂ) + y * I) * (((p.1 : ℝ) * δ : ℂ) + y * I - z)⁻¹)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun _ => max Cφ 0 * (4 / δ))
          ?_ ?_ (integrableOn_const (by simp)) ?_
        · filter_upwards [Metric.ball_mem_nhds z (by positivity : 0 < δ / 4)] with w hw
          have hcw : ContinuousOn (fun y : ℝ =>
              φ (((p.1 : ℝ) * δ : ℂ) + y * I) * (((p.1 : ℝ) * δ : ℂ) + y * I - w)⁻¹)
              (Icc ((p.2 : ℝ) * δ) (((p.2 + 1 : ℤ) : ℝ) * δ)) :=
            hφ_cont.mul (ContinuousOn.inv₀ (by fun_prop) fun y hy h0 => by
              have := hsep y hy w hw; rw [h0, norm_zero] at this; linarith)
          exact (hcw.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self
        · filter_upwards [Metric.ball_mem_nhds z (by positivity : 0 < δ / 4)] with w hw
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          have hyIcc := Ioc_subset_Icc_self hy
          rw [norm_mul, norm_inv]
          calc ‖φ (((p.1 : ℝ) * δ : ℂ) + y * I)‖ * ‖((p.1 : ℝ) * δ : ℂ) + y * I - w‖⁻¹
              ≤ max Cφ 0 * (δ / 4)⁻¹ :=
                mul_le_mul ((hCφ y hyIcc).trans (le_max_left _ _))
                  (inv_anti₀ (by positivity) (hsep y hyIcc w hw)) (by positivity) (le_max_right _ _)
            _ = max Cφ 0 * (4 / δ) := by ring
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          have hne : ((p.1 : ℝ) * δ : ℂ) + y * I - z ≠ 0 := fun h0 => by
            have := hsep y (Ioc_subset_Icc_self hy) z (Metric.mem_ball_self (by positivity))
            rw [h0, norm_zero] at this; linarith
          exact continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).inv₀ hne)
      simpa only [ContinuousAt, intervalIntegral.integral_of_le hab] using hlim
    have h1 : ContinuousAt (fun w => ∑ p ∈ Hpos, ∫ x in (p.1 : ℝ) * δ..((p.1 + 1 : ℤ) : ℝ) * δ,
        φ (x + (p.2 : ℝ) * δ * I) * (x + (p.2 : ℝ) * δ * I - w)⁻¹) z :=
      tendsto_finsetSum Hpos fun p hp => hcont_H p (Finset.mem_union_left _ hp)
    have h2 : ContinuousAt (fun w => ∑ p ∈ Hneg, ∫ x in (p.1 : ℝ) * δ..((p.1 + 1 : ℤ) : ℝ) * δ,
        φ (x + (p.2 : ℝ) * δ * I) * (x + (p.2 : ℝ) * δ * I - w)⁻¹) z :=
      tendsto_finsetSum Hneg fun p hp => hcont_H p (Finset.mem_union_right _ hp)
    have h3 : ContinuousAt (fun w => ∑ p ∈ Vpos, I * ∫ y in (p.2 : ℝ) * δ..((p.2 + 1 : ℤ) : ℝ) * δ,
        φ (((p.1 : ℝ) * δ : ℂ) + y * I) * (((p.1 : ℝ) * δ : ℂ) + y * I - w)⁻¹) z :=
      tendsto_finsetSum Vpos fun p hp => hcont_V p (Finset.mem_union_left _ hp)
    have h4 : ContinuousAt (fun w => ∑ p ∈ Vneg, I * ∫ y in (p.2 : ℝ) * δ..((p.2 + 1 : ℤ) : ℝ) * δ,
        φ (((p.1 : ℝ) * δ : ℂ) + y * I) * (((p.1 : ℝ) * δ : ℂ) + y * I - w)⁻¹) z :=
      tendsto_finsetSum Vneg fun p hp => hcont_V p (Finset.mem_union_right _ hp)
    exact ((h1.sub h2).add h3).sub h4
  have hLHS_cont : ContinuousAt (fun w => 2 * π * I * φ w) z :=
    continuousAt_const.mul (hφ z (hKU hzK)).continuousAt
  -- Construct a sequence of non-grid points `w n → z` explicitly using `Int.floor`.
  have hex_off : ∀ (a η : ℝ), 0 < η → ∃ x : ℝ, |x - a| < η ∧ ∀ i : ℤ, x ≠ (i : ℝ) * δ := by
    intro a η hη
    set k : ℤ := Int.floor (a / δ)
    have hk_le : (k : ℝ) * δ ≤ a := (le_div_iff₀ hδ).1 (Int.floor_le (a / δ))
    have hk_gt : a < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hδ).1 (Int.lt_floor_add_one (a / δ))
    set step : ℝ := min (η / 2) ((((k : ℝ) + 1) * δ - a) / 2)
    have hstep_pos : 0 < step := lt_min (by positivity) (by linarith)
    refine ⟨a + step, ?_, fun i hi => ?_⟩
    · rw [add_sub_cancel_left, abs_of_pos hstep_pos]
      have : step ≤ η / 2 := min_le_left _ _
      linarith
    · have hx_gt : (k : ℝ) * δ < a + step := by linarith
      have hx_lt : a + step < ((k : ℝ) + 1) * δ := by
        have : step ≤ (((k : ℝ) + 1) * δ - a) / 2 := min_le_right _ _
        linarith
      rcases le_or_gt i k with hik | hik
      · have : (i : ℝ) * δ ≤ (k : ℝ) * δ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hik) hδ.le
        linarith
      · have hk1 : k + 1 ≤ i := hik
        have : ((k : ℝ) + 1) * δ ≤ (i : ℝ) * δ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk1) hδ.le
        linarith
  have hex_seq : ∀ n : ℕ, ∃ w : ℂ, |w.re - z.re| < min (δ / 4) (1 / ((n : ℝ) + 1)) ∧
      |w.im - z.im| < min (δ / 4) (1 / ((n : ℝ) + 1)) ∧
      (∀ i : ℤ, w.re ≠ (i : ℝ) * δ) ∧ (∀ j : ℤ, w.im ≠ (j : ℝ) * δ) := by
    intro n
    set η : ℝ := min (δ / 4) (1 / ((n : ℝ) + 1))
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    obtain ⟨x, hx, hng_x⟩ := hex_off z.re η hη
    obtain ⟨y, hy, hng_y⟩ := hex_off z.im η hη
    exact ⟨⟨x, y⟩, hx, hy, hng_x, hng_y⟩
  choose w hwre hwim hngre hngim using hex_seq
  have hw_tendsto : Tendsto w atTop (𝓝 z) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have h1 : |(w n).re - z.re| < 1 / ((n : ℝ) + 1) := (hwre n).trans_le (min_le_right _ _)
    have h2 : |(w n).im - z.im| < 1 / ((n : ℝ) + 1) := (hwim n).trans_le (min_le_right _ _)
    have hnorm : ‖w n - z‖ ≤ |(w n).re - z.re| + |(w n).im - z.im| := by
      simpa using Complex.norm_le_abs_re_add_abs_im (w n - z)
    have hsum2 : 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) = 2 / ((n : ℝ) + 1) := by ring
    have h3 : 2 / ((n : ℝ) + 1) < ε := by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hn1]
      have hN' : 2 / ε < (n : ℝ) + 1 := hN.trans (by exact_mod_cast (show N < n + 1 by omega))
      have := (div_lt_iff₀ hε).1 hN'
      linarith
    linarith
  have h1 : Tendsto (fun n => 2 * π * I * φ (w n)) atTop (𝓝 (2 * π * I * φ z)) :=
    hLHS_cont.tendsto.comp hw_tendsto
  have h2 : Tendsto (fun n => RHS (w n)) atTop (𝓝 (RHS z)) :=
    hRHS_cont.tendsto.comp hw_tendsto
  have heq : (fun n => 2 * π * I * φ (w n)) = fun n => RHS (w n) := funext fun n =>
    hRHS_off_grid z hzK (w n) ((hwre n).trans_le (min_le_left _ _))
      ((hwim n).trans_le (min_le_left _ _)) (hngre n) (hngim n)
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-! ### 5. The Wiener–Lévy theorem -/

variable {T : ℝ} [Fact (0 < T)]

/-- **Wiener–Lévy theorem.** Let `T > 0`, let `f : C(AddCircle T, ℂ)` lie in the Wiener algebra,
let `U ⊆ ℂ` be an open set containing `Set.range f`, and let `φ : ℂ → ℂ` be analytic at every point
of `U`. Then there is a continuous function `g : C(AddCircle T, ℂ)` with `g x = φ (f x)` for every
`x`, and `g` lies in the Wiener algebra.

Source: P. Lévy, *Sur la convergence absolue des séries de Fourier*, Compositio Math. 1 (1935),
1–14; N. Wiener, *Tauberian theorems*, Ann. of Math. 33 (1932), 1–100. -/
theorem wiener_levy_analytic_calculus (f : C(AddCircle T, ℂ))
    (φ : ℂ → ℂ) (U : Set ℂ) (hf : InWienerAlgebra f)
    (hU : IsOpen U) (hrange : range f ⊆ U)
    (hφ : AnalyticOnNhd ℂ φ U) :
    ∃ g : C(AddCircle T, ℂ),
      (∀ x, g x = φ (f x)) ∧ InWienerAlgebra g := by
  have hK : IsCompact (range f) := isCompact_range f.continuous
  obtain ⟨δ, Hpos, Hneg, Vpos, Vneg, hδ, hH, hV, hcauchy⟩ :=
    exists_grid_cauchy_formula hK hU hrange hφ
  have hφ_cont : ContinuousOn φ U := hφ.continuousOn
  have hH_mem : ∀ p ∈ Hpos ∪ Hneg, ∃ h : C(AddCircle T, ℂ),
      (∀ x, h x = ∫ t in (p.1 : ℝ) * δ..((p.1 + 1 : ℤ) : ℝ) * δ,
        φ (t + (p.2 : ℝ) * δ * I) * (t + (p.2 : ℝ) * δ * I - f x)⁻¹) ∧ InWienerAlgebra h := by
    intro p hp
    have hab : (p.1 : ℝ) * δ ≤ ((p.1 + 1 : ℤ) : ℝ) * δ := by push_cast; linarith
    -- Extend `φ` continuously outside `[p.1 * δ, (p.1 + 1) * δ]` by clamping `t` to the interval.
    let clamp : ℝ → ℝ := fun t => max ((p.1 : ℝ) * δ) (min t (((p.1 + 1 : ℤ) : ℝ) * δ))
    have hclamp_mem : ∀ t : ℝ, clamp t ∈ Icc ((p.1 : ℝ) * δ) (((p.1 + 1 : ℤ) : ℝ) * δ) := fun t =>
      ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
    have hclamp_eq : ∀ t ∈ Icc ((p.1 : ℝ) * δ) (((p.1 + 1 : ℤ) : ℝ) * δ), clamp t = t :=
      fun t ht => by
        change max ((p.1 : ℝ) * δ) (min t (((p.1 + 1 : ℤ) : ℝ) * δ)) = t
        rw [min_eq_left ht.2, max_eq_right ht.1]
    have hclamp_cont : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
    let ψ : ℝ → ℂ := fun t => φ (clamp t + (p.2 : ℝ) * δ * I)
    have hψ_cont : Continuous ψ :=
      hφ_cont.comp_continuous (by fun_prop) fun t => (hH p hp (clamp t) (hclamp_mem t)).1
    obtain ⟨h, hh_eq, hh_mem⟩ := inWienerAlgebra_intervalIntegral_inv_sub hf hab
      (γ := fun t : ℝ => (t : ℂ) + (p.2 : ℝ) * δ * I) (by fun_prop) hψ_cont
      (fun t ht x h0 => (hH p hp t ht).2 ⟨x, (sub_eq_zero.mp h0).symm⟩)
    refine ⟨h, fun x => (hh_eq x).trans (intervalIntegral.integral_congr fun t ht => ?_), hh_mem⟩
    rw [uIcc_of_le hab] at ht
    simp only [ψ, hclamp_eq t ht]
  have hV_mem : ∀ p ∈ Vpos ∪ Vneg, ∃ h : C(AddCircle T, ℂ),
      (∀ x, h x = ∫ t in (p.2 : ℝ) * δ..((p.2 + 1 : ℤ) : ℝ) * δ,
        (I * φ ((p.1 : ℝ) * δ + t * I)) * (((p.1 : ℝ) * δ : ℂ) + t * I - f x)⁻¹) ∧
      InWienerAlgebra h := by
    intro p hp
    have hab : (p.2 : ℝ) * δ ≤ ((p.2 + 1 : ℤ) : ℝ) * δ := by push_cast; linarith
    let clamp : ℝ → ℝ := fun t => max ((p.2 : ℝ) * δ) (min t (((p.2 + 1 : ℤ) : ℝ) * δ))
    have hclamp_mem : ∀ t : ℝ, clamp t ∈ Icc ((p.2 : ℝ) * δ) (((p.2 + 1 : ℤ) : ℝ) * δ) := fun t =>
      ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
    have hclamp_eq : ∀ t ∈ Icc ((p.2 : ℝ) * δ) (((p.2 + 1 : ℤ) : ℝ) * δ), clamp t = t :=
      fun t ht => by
        change max ((p.2 : ℝ) * δ) (min t (((p.2 + 1 : ℤ) : ℝ) * δ)) = t
        rw [min_eq_left ht.2, max_eq_right ht.1]
    have hclamp_cont : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
    let ψ : ℝ → ℂ := fun t => I * φ (((p.1 : ℝ) * δ : ℂ) + clamp t * I)
    have hψ_cont : Continuous ψ :=
      continuous_const.mul
        (hφ_cont.comp_continuous (by fun_prop) fun t => (hV p hp (clamp t) (hclamp_mem t)).1)
    obtain ⟨h, hh_eq, hh_mem⟩ := inWienerAlgebra_intervalIntegral_inv_sub hf hab
      (γ := fun t : ℝ => ((p.1 : ℝ) * δ : ℂ) + t * I) (by fun_prop) hψ_cont
      (fun t ht x h0 => (hV p hp t ht).2 ⟨x, (sub_eq_zero.mp h0).symm⟩)
    refine ⟨h, fun x => (hh_eq x).trans (intervalIntegral.integral_congr fun t ht => ?_), hh_mem⟩
    rw [uIcc_of_le hab] at ht
    simp only [ψ, hclamp_eq t ht]
  classical
  let gH : ℤ × ℤ → C(AddCircle T, ℂ) := fun p =>
    if hp : p ∈ Hpos ∪ Hneg then (hH_mem p hp).choose else 0
  let gV : ℤ × ℤ → C(AddCircle T, ℂ) := fun p =>
    if hp : p ∈ Vpos ∪ Vneg then (hV_mem p hp).choose else 0
  let g : C(AddCircle T, ℂ) :=
    ((2 * π * I : ℂ)⁻¹) •
      (((∑ p ∈ Hpos, gH p) - (∑ p ∈ Hneg, gH p)) +
        ((∑ p ∈ Vpos, gV p) - (∑ p ∈ Vneg, gV p)))
  have hg_mem : InWienerAlgebra g := by
    refine inWienerAlgebra_smul _ (inWienerAlgebra_add (inWienerAlgebra_sub ?_ ?_)
      (inWienerAlgebra_sub ?_ ?_))
    · exact inWienerAlgebra_sum Hpos gH fun p hp => by
        have hp' : p ∈ Hpos ∪ Hneg := Finset.mem_union_left _ hp
        simpa only [gH, dite_eq_left hp'] using (hH_mem p hp').choose_spec.2
    · exact inWienerAlgebra_sum Hneg gH fun p hp => by
        have hp' : p ∈ Hpos ∪ Hneg := Finset.mem_union_right _ hp
        simpa only [gH, dite_eq_left hp'] using (hH_mem p hp').choose_spec.2
    · exact inWienerAlgebra_sum Vpos gV fun p hp => by
        have hp' : p ∈ Vpos ∪ Vneg := Finset.mem_union_left _ hp
        simpa only [gV, dite_eq_left hp'] using (hV_mem p hp').choose_spec.2
    · exact inWienerAlgebra_sum Vneg gV fun p hp => by
        have hp' : p ∈ Vpos ∪ Vneg := Finset.mem_union_right _ hp
        simpa only [gV, dite_eq_left hp'] using (hV_mem p hp').choose_spec.2
  refine ⟨g, fun x => ?_, hg_mem⟩
  have hc := hcauchy (f x) ⟨x, rfl⟩
  have h2pi_ne : (2 * π * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hsum_eq :
      (((∑ p ∈ Hpos, gH p) - (∑ p ∈ Hneg, gH p)) +
        ((∑ p ∈ Vpos, gV p) - (∑ p ∈ Vneg, gV p))) x = 2 * π * I * φ (f x) := by
    rw [hc]
    simp only [ContinuousMap.coe_add, ContinuousMap.coe_sub, ContinuousMap.coe_sum,
      Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
    have hH1 : ∑ p ∈ Hpos, gH p x =
        ∑ p ∈ Hpos, ∫ t in (p.1 : ℝ) * δ..((p.1 + 1 : ℤ) : ℝ) * δ,
          φ (t + (p.2 : ℝ) * δ * I) * (t + (p.2 : ℝ) * δ * I - f x)⁻¹ :=
      sum_congr rfl fun p hp => by
        have hp' : p ∈ Hpos ∪ Hneg := Finset.mem_union_left _ hp
        simpa only [gH, dite_eq_left hp'] using (hH_mem p hp').choose_spec.1 x
    have hH2 : ∑ p ∈ Hneg, gH p x =
        ∑ p ∈ Hneg, ∫ t in (p.1 : ℝ) * δ..((p.1 + 1 : ℤ) : ℝ) * δ,
          φ (t + (p.2 : ℝ) * δ * I) * (t + (p.2 : ℝ) * δ * I - f x)⁻¹ :=
      sum_congr rfl fun p hp => by
        have hp' : p ∈ Hpos ∪ Hneg := Finset.mem_union_right _ hp
        simpa only [gH, dite_eq_left hp'] using (hH_mem p hp').choose_spec.1 x
    have hV1 : ∑ p ∈ Vpos, gV p x =
        ∑ p ∈ Vpos, I * ∫ t in (p.2 : ℝ) * δ..((p.2 + 1 : ℤ) : ℝ) * δ,
          φ (((p.1 : ℝ) * δ : ℂ) + t * I) * (((p.1 : ℝ) * δ : ℂ) + t * I - f x)⁻¹ :=
      sum_congr rfl fun p hp => by
        have hp' : p ∈ Vpos ∪ Vneg := Finset.mem_union_left _ hp
        have hspec := (hV_mem p hp').choose_spec.1 x
        simpa only [gV, dite_eq_left hp', mul_assoc,
          intervalIntegral.integral_const_mul] using hspec
    have hV2 : ∑ p ∈ Vneg, gV p x =
        ∑ p ∈ Vneg, I * ∫ t in (p.2 : ℝ) * δ..((p.2 + 1 : ℤ) : ℝ) * δ,
          φ (((p.1 : ℝ) * δ : ℂ) + t * I) * (((p.1 : ℝ) * δ : ℂ) + t * I - f x)⁻¹ :=
      sum_congr rfl fun p hp => by
        have hp' : p ∈ Vpos ∪ Vneg := Finset.mem_union_right _ hp
        have hspec := (hV_mem p hp').choose_spec.1 x
        simpa only [gV, dite_eq_left hp', mul_assoc,
          intervalIntegral.integral_const_mul] using hspec
    rw [hH1, hH2, hV1, hV2]
    ring
  change ((2 * π * I : ℂ)⁻¹) *
      (((∑ p ∈ Hpos, gH p) - (∑ p ∈ Hneg, gH p)) +
        ((∑ p ∈ Vpos, gV p) - (∑ p ∈ Vneg, gV p))) x = φ (f x)
  rw [hsum_eq, ← mul_assoc, inv_mul_cancel₀ h2pi_ne, one_mul]

end

end MathlibExt.Analysis.Fourier.AddCircle.WienerLevy
