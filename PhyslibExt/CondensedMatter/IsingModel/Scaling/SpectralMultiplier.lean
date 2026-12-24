/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The Spectral Multiplier `t^{2ℓ} (t - 1)^a` on a Positive Contraction

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:raw` (piece 3a of the lattice comparison): for the one-step transfer operator `S`
(`0 ≤ S ≤ 1`), `‖S^{2ℓ} (S - 1)^a‖ ≤ (C a / ℓ)^a`.

Here the constant is explicit: `sup_{0 ≤ t ≤ 1} t^{2ℓ} (1 - t)^a ≤ (a / (2ℓ))^a e^{-a}`.
The proof is elementary: `t ≤ e^{-(1-t)}` and `u ≤ e^{u - 1}` at `u = 2ℓ(1-t)/a`.

* `pow_mul_one_sub_pow_le`: the scalar bound on `[0, 1]`;
* `norm_pow_mul_sub_one_pow_le`: the operator bound in any C⋆-algebra with `0 ≤ S`, `‖S‖ ≤ 1`;
* `norm_pow_mul_sub_one_pow_le'`: the same with the weaker right side `(a / (2ℓ))^a`;
* `ContinuousLinearMap.norm_pow_mul_sub_one_pow_le`: the instance on `H →L[ℂ] H`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.SpectralMultiplier

open scoped ComplexOrder

/-- **Scalar bound**: `t^{2ℓ} (1 - t)^a ≤ (a / (2ℓ))^a e^{-a}` for `0 ≤ t ≤ 1`, `ℓ ≥ 1`. -/
theorem pow_mul_one_sub_pow_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (a l : ℕ) (hl : 1 ≤ l) :
    t ^ (2 * l) * (1 - t) ^ a ≤ ((a : ℝ) / (2 * l)) ^ a * Real.exp (-a) := by
  set s := 1 - t with hs
  have hs0 : 0 ≤ s := by linarith
  set L : ℝ := 2 * l with hL
  have hLpos : 0 < L := by rw [hL]; have : (1 : ℝ) ≤ l := by exact_mod_cast hl
                           linarith
  have ht : t ≤ Real.exp (-s) := by have := Real.add_one_le_exp (-s); linarith
  have h2 : t ^ (2 * l) ≤ Real.exp (-(L * s)) := by
    calc t ^ (2 * l) ≤ Real.exp (-s) ^ (2 * l) := pow_le_pow_left₀ h0 ht _
      _ = Real.exp (-(L * s)) := by
        rw [← Real.exp_nat_mul, hL]; push_cast; ring_nf
  have key : s ^ a * Real.exp (-(L * s)) ≤ ((a : ℝ) / L) ^ a * Real.exp (-a) := by
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      simp only [pow_zero, one_mul, Nat.cast_zero, neg_zero, Real.exp_zero, mul_one]
      exact Real.exp_le_one_iff.2 (by nlinarith)
    · have ha' : (0 : ℝ) < a := by exact_mod_cast ha
      set u : ℝ := L * s / a with hu
      have hu0 : 0 ≤ u := by positivity
      have hsu : s = (a / L) * u := by rw [hu]; field_simp
      have hu1 : u ^ a ≤ Real.exp (a * (u - 1)) := by
        calc u ^ a ≤ Real.exp (u - 1) ^ a := by
              exact pow_le_pow_left₀ hu0 (by have := Real.add_one_le_exp (u - 1); linarith) _
          _ = Real.exp (a * (u - 1)) := by rw [← Real.exp_nat_mul]
      have hexp : Real.exp (a * (u - 1)) * Real.exp (-(L * s)) = Real.exp (-a) := by
        rw [← Real.exp_add]; congr 1; rw [hu]; field_simp; ring
      calc s ^ a * Real.exp (-(L * s)) = ((a : ℝ) / L) ^ a * (u ^ a * Real.exp (-(L * s))) := by
            rw [hsu, mul_pow]; ring
        _ ≤ ((a : ℝ) / L) ^ a * (Real.exp (a * (u - 1)) * Real.exp (-(L * s))) := by
            gcongr
        _ = ((a : ℝ) / L) ^ a * Real.exp (-a) := by rw [hexp]
  calc t ^ (2 * l) * s ^ a ≤ Real.exp (-(L * s)) * s ^ a :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg hs0 _)
    _ = s ^ a * Real.exp (-(L * s)) := mul_comm _ _
    _ ≤ _ := key

/-- The weaker form `t^{2ℓ} (1 - t)^a ≤ (a / (2ℓ))^a`. -/
theorem pow_mul_one_sub_pow_le' {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (a l : ℕ) (hl : 1 ≤ l) :
    t ^ (2 * l) * (1 - t) ^ a ≤ ((a : ℝ) / (2 * l)) ^ a := by
  refine (pow_mul_one_sub_pow_le h0 h1 a l hl).trans ?_
  have : Real.exp (-(a : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
  have : 0 ≤ ((a : ℝ) / (2 * l)) ^ a := by positivity
  nlinarith

section Generic

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {S : A}

theorem mem_spectrum_unit (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) {w : ℂ} (hw : w ∈ spectrum ℂ S) :
    w = (w.re : ℂ) ∧ 0 ≤ w.re ∧ w.re ≤ 1 := by
  have hsa : IsSelfAdjoint S := IsSelfAdjoint.of_nonneg hS
  refine ⟨hsa.mem_spectrum_eq_re hw, ?_, ?_⟩
  · have h0 : (0 : ℂ) ≤ w := spectrum_nonneg_of_nonneg hS hw
    exact (Complex.nonneg_iff.1 h0).1
  · rcases subsingleton_or_nontrivial A with hA | hA
    · simp [spectrum.of_subsingleton] at hw
    · exact (Complex.re_le_norm w).trans ((spectrum.norm_le_norm_of_mem hw).trans hS1)

theorem cfc_pow_mul_sub_one_pow (hS : 0 ≤ S) (a l : ℕ) :
    cfc (fun x : ℂ => x ^ (2 * l) * (x - 1) ^ a) S = S ^ (2 * l) * (S - 1) ^ a := by
  have hsa : IsSelfAdjoint S := IsSelfAdjoint.of_nonneg hS
  rw [cfc_mul (fun x : ℂ => x ^ (2 * l)) (fun x : ℂ => (x - 1) ^ a) S,
    cfc_pow (fun x : ℂ => x) (2 * l) S, cfc_pow (fun x : ℂ => x - 1) a S,
    cfc_sub (fun x : ℂ => x) (fun _ : ℂ => (1 : ℂ)) S, cfc_id' ℂ S, cfc_const_one ℂ S]

/-- **Qiu `sec:raw`, spectral multiplier** (piece 3a): `‖S^{2ℓ} (S - 1)^a‖ ≤ (a / (2ℓ))^a e^{-a}`
for a positive contraction `S` of a C⋆-algebra and `ℓ ≥ 1`. -/
theorem norm_pow_mul_sub_one_pow_le (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) (a l : ℕ) (hl : 1 ≤ l) :
    ‖S ^ (2 * l) * (S - 1) ^ a‖ ≤ ((a : ℝ) / (2 * l)) ^ a * Real.exp (-a) := by
  rw [← cfc_pow_mul_sub_one_pow hS a l]
  refine norm_cfc_le (by positivity) (fun w hw => ?_)
  obtain ⟨hw, h0, h1⟩ := mem_spectrum_unit hS hS1 hw
  rw [hw, norm_mul, norm_pow, norm_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0,
    Real.norm_of_nonpos (by linarith), neg_sub]
  exact pow_mul_one_sub_pow_le h0 h1 a l hl

/-- The weaker form `‖S^{2ℓ} (S - 1)^a‖ ≤ (a / (2ℓ))^a`. -/
theorem norm_pow_mul_sub_one_pow_le' (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) (a l : ℕ) (hl : 1 ≤ l) :
    ‖S ^ (2 * l) * (S - 1) ^ a‖ ≤ ((a : ℝ) / (2 * l)) ^ a := by
  refine (norm_pow_mul_sub_one_pow_le hS hS1 a l hl).trans ?_
  have : Real.exp (-(a : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
  have : 0 ≤ ((a : ℝ) / (2 * l)) ^ a := by positivity
  nlinarith

end Generic

/-- **Operator instance**: the bound for a positive contraction `S` on a complex Hilbert space,
in the form used by `TransferStep.StepData.S`. -/
theorem _root_.ContinuousLinearMap.norm_pow_mul_sub_one_pow_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : H →L[ℂ] H} (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) (a l : ℕ) (hl : 1 ≤ l) :
    ‖S ^ (2 * l) * (S - 1) ^ a‖ ≤ ((a : ℝ) / (2 * l)) ^ a :=
  norm_pow_mul_sub_one_pow_le' hS hS1 a l hl

end StatMech.Ising.Scaling.SpectralMultiplier
