/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The almost Mathieu operator at rational frequency

For a rational frequency `α = p / q` with `q ≥ 1`, the almost Mathieu potential is `q`-periodic,
so the operator `H_{p / q, λ, θ}` commutes with the `q`-th power of the bilateral backward shift.
A Wronskian argument then shows that `H_{p / q, λ, θ}` has no eigenvalues on `ℓ²(ℤ, ℂ)`.

## Main results

* `almostMathieuPotential_add_rat` : `q`-periodicity of the potential at frequency `p / q`.
* `bilateralBackwardCLM_pow_apply`, `norm_bilateralBackwardCLM_pow_apply` : coordinates and
  norm of `B ^ m u`.
* `bilateralBackwardCLM_pow_comm_almostMathieuCLM_rat` : `B ^ q` commutes with `H_{p / q, λ, θ}`.
* `no_eigenvalue_almostMathieuCLM_rat` : `H_{p / q, λ, θ}` has empty point spectrum.
* `spectrum_almostMathieuCLM_rat_add_gcd` : the spectrum is invariant under the phase shift
  `θ ↦ θ + gcd(p, q) / q`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

open Filter Topology
open scoped ENNReal

open MathlibExt.Analysis.InnerProductSpace.BilateralShiftOperator

section Rational

/-- **Periodicity at rational frequency.** For `α = p / q` with `q ≥ 1`, the almost Mathieu
potential is `q`-periodic in the site index. -/
theorem almostMathieuPotential_add_rat (p : ℤ) {q : ℕ} (hq : 1 ≤ q) (coupling θ : ℝ) (n : ℤ) :
    almostMathieuPotential ((p : ℝ) / q) coupling θ (n + q) =
      almostMathieuPotential ((p : ℝ) / q) coupling θ n := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold almostMathieuPotential
  have harg : 2 * Real.pi * (θ + ((n + q : ℤ) : ℝ) * ((p : ℝ) / q)) =
      2 * Real.pi * (θ + (n : ℝ) * ((p : ℝ) / q)) + (p : ℤ) * (2 * Real.pi) := by
    push_cast
    field_simp
    ring
  rw [harg, Real.cos_add_int_mul_two_pi]

/-- Coordinates of a power of the bilateral backward shift: `(B ^ m u)(n) = u(n + m)`. -/
theorem bilateralBackwardCLM_pow_apply (m : ℕ) (u : EllTwo) (n : ℤ) :
    ((bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo) ^ m) u n = u (n + m) := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    change ((bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo) ^ m) (bilateralBackwardCLM u) n = _
    rw [ih, bilateralBackwardCLM_apply, bilateralBackwardFun_apply, Nat.cast_succ, add_assoc]

/-- Every power of the bilateral backward shift is an isometry. -/
theorem norm_bilateralBackwardCLM_pow_apply (m : ℕ) (u : EllTwo) :
    ‖((bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo) ^ m) u‖ = ‖u‖ := by
  induction m generalizing u with
  | zero => rw [pow_zero]; rfl
  | succ m ih =>
    rw [pow_succ]
    change ‖((bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo) ^ m) (bilateralBackwardCLM u)‖ = ‖u‖
    rw [ih, norm_bilateralBackwardCLM_apply]

/-- **Translation symmetry at rational frequency.** For `α = p / q` with `q ≥ 1`, the `q`-th power
of the bilateral backward shift commutes with `H_{p / q, λ, θ}`. -/
theorem bilateralBackwardCLM_pow_comm_almostMathieuCLM_rat (p : ℤ) {q : ℕ} (hq : 1 ≤ q)
    (coupling θ : ℝ) :
    (bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo) ^ q *
        almostMathieuCLM ((p : ℝ) / q) coupling θ =
      almostMathieuCLM ((p : ℝ) / q) coupling θ *
        (bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo) ^ q := by
  ext u n
  change ((bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo) ^ q)
      (almostMathieuCLM ((p : ℝ) / q) coupling θ u) n =
    almostMathieuCLM ((p : ℝ) / q) coupling θ
      (((bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo) ^ q) u) n
  have hV := almostMathieuPotential_add_rat p hq coupling θ n
  unfold almostMathieuPotential at hV
  rw [bilateralBackwardCLM_pow_apply, almostMathieuCLM_apply, almostMathieuCLM_apply,
    bilateralBackwardCLM_pow_apply, bilateralBackwardCLM_pow_apply,
    bilateralBackwardCLM_pow_apply, hV, add_right_comm n 1, sub_add_eq_add_sub]

private theorem tendsto_apply_comp_injective (u : EllTwo) {i : ℕ → ℤ}
    (hi : Function.Injective i) : Tendsto (fun m => u (i m)) atTop (𝓝 0) := by
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  have hs := (lp.memℓp u).summable hpos
  simp only [h2, Real.rpow_two] at hs
  have ht := (hs.comp_injective hi).tendsto_atTop_zero
  have hsq := (Real.continuous_sqrt.tendsto 0).comp ht
  rw [Real.sqrt_zero] at hsq
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine hsq.congr fun m => ?_
  simp only [Function.comp_apply]
  exact Real.sqrt_sq (norm_nonneg _)

private theorem wronskian_eq_zero_of_tendsto {a : ℤ → ℂ} {z : ℂ} {f g : ℤ → ℂ}
    (hf : ∀ n, f (n + 1) + f (n - 1) + a n * f n = z * f n)
    (hg : ∀ n, g (n + 1) + g (n - 1) + a n * g n = z * g n)
    (hf0 : ∀ k : ℤ, Tendsto (fun m : ℕ => f (k + m)) atTop (𝓝 0))
    (hg0 : ∀ k : ℤ, Tendsto (fun m : ℕ => g (k + m)) atTop (𝓝 0)) (k : ℤ) :
    f k * g (k + 1) - f (k + 1) * g k = 0 := by
  have hstep : ∀ n : ℤ, f n * g (n + 1) - f (n + 1) * g n =
      f (n - 1) * g (n - 1 + 1) - f (n - 1 + 1) * g (n - 1) := by
    intro n
    rw [sub_add_cancel]
    linear_combination f n * hg n - g n * hf n
  have hconst : ∀ m : ℕ, f (k + m) * g (k + m + 1) - f (k + m + 1) * g (k + m) =
      f k * g (k + 1) - f (k + 1) * g k := by
    intro m
    induction m with
    | zero => simp only [Nat.cast_zero, add_zero]
    | succ m ih =>
      have h := hstep (k + ((m + 1 : ℕ) : ℤ))
      have he : k + ((m + 1 : ℕ) : ℤ) - 1 = k + (m : ℤ) := by push_cast; ring
      rw [he] at h
      rw [h, ih]
  have hf1 : Tendsto (fun m : ℕ => f (k + m + 1)) atTop (𝓝 0) :=
    (hf0 (k + 1)).congr fun m => congrArg f (add_right_comm k 1 (m : ℤ))
  have hg1 : Tendsto (fun m : ℕ => g (k + m + 1)) atTop (𝓝 0) :=
    (hg0 (k + 1)).congr fun m => congrArg g (add_right_comm k 1 (m : ℤ))
  have hlim := ((hf0 k).mul hg1).sub (hf1.mul (hg0 k))
  rw [mul_zero, sub_zero] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds (hlim.congr hconst)

private theorem forall_eq_zero_of_eq_zero_of_eq_zero {a : ℤ → ℂ} {z : ℂ} {w : ℤ → ℂ}
    (hw : ∀ n, w (n + 1) + w (n - 1) + a n * w n = z * w n) {k : ℤ}
    (h0 : w k = 0) (h1 : w (k + 1) = 0) : ∀ n, w n = 0 := by
  have hfwd : ∀ m : ℕ, w (k + m) = 0 ∧ w (k + m + 1) = 0 := by
    intro m
    induction m with
    | zero => simp only [Nat.cast_zero, add_zero]; exact ⟨h0, h1⟩
    | succ m ih =>
      have hc : k + ((m + 1 : ℕ) : ℤ) = k + m + 1 := by push_cast; ring
      have hr := hw (k + m + 1)
      rw [add_sub_cancel_right] at hr
      rw [hc]
      exact ⟨ih.2, by linear_combination hr - ih.1 + (z - a (k + m + 1)) * ih.2⟩
  have hbwd : ∀ m : ℕ, w (k - m) = 0 ∧ w (k - m + 1) = 0 := by
    intro m
    induction m with
    | zero => simp only [Nat.cast_zero, sub_zero]; exact ⟨h0, h1⟩
    | succ m ih =>
      have hc : k - ((m + 1 : ℕ) : ℤ) = k - m - 1 := by push_cast; ring
      have hr := hw (k - m)
      rw [hc, sub_add_cancel]
      exact ⟨by linear_combination hr - ih.2 + (z - a (k - m)) * ih.1, ih.1⟩
  intro n
  rcases le_total k n with hkn | hnk
  · have he : k + (((n - k).toNat : ℕ) : ℤ) = n := by
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have h := (hfwd (n - k).toNat).1
    rwa [he] at h
  · have he : k - (((k - n).toNat : ℕ) : ℤ) = n := by
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have h := (hbwd (k - n).toNat).1
    rwa [he] at h

private theorem exists_eq_mul_of_wronskian_eq_zero {a : ℤ → ℂ} {z : ℂ} {f g : ℤ → ℂ}
    (hf : ∀ n, f (n + 1) + f (n - 1) + a n * f n = z * f n)
    (hg : ∀ n, g (n + 1) + g (n - 1) + a n * g n = z * g n) {k : ℤ} (hk : f k ≠ 0)
    (hW : f k * g (k + 1) - f (k + 1) * g k = 0) : ∃ c : ℂ, ∀ n, g n = c * f n := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, g k = c * f k := ⟨g k / f k, (div_mul_cancel₀ _ hk).symm⟩
  refine ⟨c, fun n => ?_⟩
  have h1 : f k * (g (k + 1) - c * f (k + 1)) = 0 := by
    linear_combination hW + f (k + 1) * hc
  have h := forall_eq_zero_of_eq_zero_of_eq_zero (a := a) (z := z)
    (w := fun n => g n - c * f n) (k := k)
    (fun n => by
      show g (n + 1) - c * f (n + 1) + (g (n - 1) - c * f (n - 1)) +
          a n * (g n - c * f n) = z * (g n - c * f n)
      linear_combination hg n - c * hf n)
    (show g k - c * f k = 0 by rw [hc, sub_self])
    (show g (k + 1) - c * f (k + 1) = 0 from (mul_eq_zero.mp h1).resolve_left hk) n
  exact sub_eq_zero.mp h

private theorem eq_zero_of_shift_eigen {a : ℤ → ℂ} {z : ℂ} {u v : EllTwo} {q : ℕ}
    (hq : 1 ≤ q) (hu : ∀ n, u (n + 1) + u (n - 1) + a n * u n = z * u n)
    (hv : ∀ n, v (n + 1) + v (n - 1) + a n * v n = z * v n)
    (hvu : ∀ n, v n = u (n + q)) (hnorm : ‖v‖ = ‖u‖) : u = 0 := by
  by_contra hne
  obtain ⟨k, hk⟩ : ∃ k : ℤ, u k ≠ 0 := by
    by_contra hall
    apply hne
    ext n
    simpa using not_exists.mp hall n
  have hdec : ∀ w : EllTwo, ∀ j : ℤ, Tendsto (fun m : ℕ => w (j + m)) atTop (𝓝 0) :=
    fun w j => tendsto_apply_comp_injective w ((add_right_injective j).comp Nat.cast_injective)
  have hW : u k * v (k + 1) - u (k + 1) * v k = 0 :=
    wronskian_eq_zero_of_tendsto (a := a) (z := z) (f := (u : ℤ → ℂ)) (g := (v : ℤ → ℂ))
      hu hv (hdec u) (hdec v) k
  obtain ⟨c, hc⟩ := exists_eq_mul_of_wronskian_eq_zero (a := a) (z := z)
    (f := (u : ℤ → ℂ)) (g := (v : ℤ → ℂ)) hu hv hk hW
  have hvc : v = c • u := by
    ext n
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    exact hc n
  have hcn : ‖c‖ = 1 := by
    rw [hvc, norm_smul] at hnorm
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hne) (hnorm.trans (one_mul _).symm)
  have hiter : ∀ m : ℕ, u (k + (m : ℤ) * q) = c ^ m * u k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have he : k + ((m + 1 : ℕ) : ℤ) * q = k + (m : ℤ) * q + q := by push_cast; ring
      rw [he, ← hvu, hc, ih]
      ring
  have hq0 : (q : ℤ) ≠ 0 := by omega
  have hinj : Function.Injective (fun m : ℕ => k + (m : ℤ) * q) := fun a b hab =>
    Nat.cast_injective (mul_right_cancel₀ hq0 (add_left_cancel hab))
  have hlim : Tendsto (fun m : ℕ => u (k + (m : ℤ) * q)) atTop (𝓝 0) :=
    tendsto_apply_comp_injective u hinj
  have hlim2 := hlim.norm
  rw [norm_zero] at hlim2
  have hlim3 : Tendsto (fun _ : ℕ => ‖u k‖) atTop (𝓝 0) := by
    refine hlim2.congr fun m => ?_
    change ‖u (k + (m : ℤ) * q)‖ = ‖u k‖
    rw [hiter, norm_mul, norm_pow, hcn, one_pow, one_mul]
  exact hk (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hlim3))

/-- **Absence of point spectrum at rational frequency.** For `α = p / q` with `q ≥ 1`, the almost
Mathieu operator `H_{p / q, λ, θ}` has no eigenvalues on `ℓ²(ℤ, ℂ)`: an eigenvector `u` is
mapped by `B ^ q` to an eigenvector of the same eigenvalue, the Wronskian of the two vanishes
by `ℓ²` decay, so `B ^ q u = c u` with `‖c‖ = 1`, which contradicts decay of `u`. -/
theorem no_eigenvalue_almostMathieuCLM_rat (p : ℤ) {q : ℕ} (hq : 1 ≤ q) (coupling θ : ℝ)
    (z : ℂ) (u : EllTwo) :
    almostMathieuCLM ((p : ℝ) / q) coupling θ u = z • u → u = 0 := by
  intro hu
  have hrec : ∀ w : EllTwo, almostMathieuCLM ((p : ℝ) / q) coupling θ w = z • w →
      ∀ n : ℤ, w (n + 1) + w (n - 1) +
        (almostMathieuPotential ((p : ℝ) / q) coupling θ n : ℂ) * w n = z * w n := by
    intro w hw n
    have h := congrArg (fun x : EllTwo => x n) hw
    simp only [almostMathieuCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h
    exact h
  have hHv : almostMathieuCLM ((p : ℝ) / q) coupling θ
        (((bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo) ^ q) u) =
      z • ((bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo) ^ q) u := by
    have h := congrArg (fun A : EllTwo →L[ℂ] EllTwo => A u)
      (bilateralBackwardCLM_pow_comm_almostMathieuCLM_rat p hq coupling θ)
    rw [← map_smul, ← hu]
    exact h.symm
  exact eq_zero_of_shift_eigen hq (hrec u hu) (hrec _ hHv)
    (bilateralBackwardCLM_pow_apply q u) (norm_bilateralBackwardCLM_pow_apply q u)

/-- **Phase shift by `gcd(p, q) / q`.** For `α = p / q` with `q ≥ 1`, the spectrum of
`H_{p / q, λ, θ}` is invariant under `θ ↦ θ + gcd(p, q) / q`, by Bézout's identity combined with
unitary shift covariance and integer periodicity in the phase. -/
theorem spectrum_almostMathieuCLM_rat_add_gcd (p : ℤ) {q : ℕ} (hq : 1 ≤ q) (coupling θ : ℝ) :
    spectrum ℂ (almostMathieuCLM ((p : ℝ) / q) coupling (θ + (Int.gcd p q : ℝ) / q)) =
      spectrum ℂ (almostMathieuCLM ((p : ℝ) / q) coupling θ) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbez := Int.gcd_eq_gcd_ab p q
  have hcast : (Int.gcd p q : ℝ) =
      (p : ℝ) * (Int.gcdA p q : ℝ) + (q : ℝ) * (Int.gcdB p q : ℝ) := by
    exact_mod_cast hbez
  have harg : θ + (Int.gcd p q : ℝ) / q =
      θ + ((Int.gcdA p q : ℤ) : ℝ) * ((p : ℝ) / q) + ((Int.gcdB p q : ℤ) : ℝ) := by
    rw [hcast]
    field_simp
    ring
  rw [harg, almostMathieuCLM_add_int, spectrum_almostMathieuCLM_shift_int]

end Rational

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
