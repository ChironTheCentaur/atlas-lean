/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBiContinuumCert

/-!
# `Δ = 1/2` Pole-Cancelled Isolated Block Certification (`P46-C2b-6`)

Extends `Bootstrap3DBiContinuumCert` with `Δ = 1/2` simple-pole-cancelled diagonal radial ODE
solvers and isolated `(ε, σ)` `Quad2` certification for rectangles whose boundary touches the
free-scalar unitarity bound `Δ_ε = 1/2` or `Δ_σ = 1/2` (such as `bot_b1` on `[0.5170, 0.5184] ×
[0.5000, 0.9000]` or `left_m*` boxes touching `Δ_σ = 1/2`):

- At `ℓ = 0`, `diagODER0 (Δ + 2) (diagODEC2 Δ 0) 0 = 2 * Δ * (Δ + 1) * (2 * Δ - 1)` has a simple
  zero at `Δ = 1/2`. Multiplying the `ℓ = 0` radial coefficients by `(2 * Δ - 1)` yields analytic
  sequences `evenDiagODECoeffHalfPole` and `oddRpDiagODECoeffHalfPole` that remain finite and
  well-conditioned all the way down to `Δ = 1/2`.
- Every `MixedCorrelator3DSolutionODE` satisfies strict `1/2 < de` (`Sol.epsBlock.hunit`) and
  `1/2 < ds` (`Sol.sigBlock.hunit`), so multiplying the isolated `2 × 2` quadratic form by
  `pE * pS > 0` preserves positivity with zero excision at `1/2`.
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

/-! ## A. Exact `Δ = 1/2` Pole-Cancelled Scalar Diagonal ODE Coefficients -/

section HalfPoleExact

/-- Scalar (`ℓ = 0`) even diagonal ODE coefficients multiplied by `(2 * Δ - 1)`, cancelling the
simple pole at `Δ = 1/2` (`k = 1`, level 2). -/
noncomputable def evenDiagODECoeffHalfPole (Δ : ℝ) : ℕ → ℝ
  | 0 => 2 * Δ - 1
  | 1 => -diagODER2 Δ (diagODEC2 Δ 0) 0 / (2 * Δ * (Δ + 1))
  | k + 2 =>
    let n : ℕ := 2 * (k + 2);
    let r : ℝ := Δ + (n : ℝ);
    let c2 : ℝ := diagODEC2 Δ 0;
    let t1 := diagODER2 (r - 2) c2 0 * evenDiagODECoeffHalfPole Δ (k + 1);
    let t2 := diagODER4 (r - 4) c2 0 * evenDiagODECoeffHalfPole Δ k;
    let t3 := if 3 ≤ k + 2 then diagODER6 (r - 6) c2 0 * evenDiagODECoeffHalfPole Δ (k - 1) else 0;
    (-(t1 + t2 + t3)) / diagODER0 r c2 0

theorem evenDiagODECoeffHalfPole_add_two (Δ : ℝ) (k : ℕ) :
    evenDiagODECoeffHalfPole Δ (k + 2) =
      (-(diagODER2 (Δ + ((2 * (k + 2) : ℕ) : ℝ) - 2) (diagODEC2 Δ 0) 0 *
            evenDiagODECoeffHalfPole Δ (k + 1) +
          diagODER4 (Δ + ((2 * (k + 2) : ℕ) : ℝ) - 4) (diagODEC2 Δ 0) 0 *
            evenDiagODECoeffHalfPole Δ k +
          if 3 ≤ k + 2 then
            diagODER6 (Δ + ((2 * (k + 2) : ℕ) : ℝ) - 6) (diagODEC2 Δ 0) 0 *
              evenDiagODECoeffHalfPole Δ (k - 1)
          else 0)) /
        diagODER0 (Δ + ((2 * (k + 2) : ℕ) : ℝ)) (diagODEC2 Δ 0) 0 := by
  rw [evenDiagODECoeffHalfPole]

theorem diagODER0_half_pivot_eq (Δ : ℝ) :
    diagODER0 (Δ + 2) (diagODEC2 Δ 0) 0 = 2 * Δ * (Δ + 1) * (2 * Δ - 1) := by
  unfold diagODER0 diagODEC2 casimir3d; push_cast; ring

theorem evenDiagODECoeffHalfPole_eq {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    ∀ k : ℕ, evenDiagODECoeffHalfPole Δ k = (2 * Δ - 1) * evenDiagODECoeff Δ 0 k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [evenDiagODECoeffHalfPole, evenDiagODECoeff]
    | 1 =>
      unfold evenDiagODECoeffHalfPole evenDiagODECoeff
      have hc4 : diagODEC4 Δ 0 = 0 := by unfold diagODEC4; simp
      have hc0 : evenDiagODECoeff Δ 0 0 = 1 := by unfold evenDiagODECoeff; rfl
      simp only [Nat.reduceAdd, Nat.cast_one, mul_one, add_sub_cancel_right, Nat.reduceLeDiff,
        ↓reduceIte, add_zero, hc4, hc0]
      have h1 : (2 : ℝ) * Δ - 1 ≠ 0 := by linarith
      have h2 : (2 : ℝ) * Δ * (Δ + 1) ≠ 0 := by nlinarith
      rw [diagODER0_half_pivot_eq Δ, ← mul_div_assoc, div_eq_div_iff h2 (mul_ne_zero h2 h1)]
      ring
    | m + 2 =>
      unfold evenDiagODECoeffHalfPole evenDiagODECoeff
      dsimp only
      have hm1 := ih (m + 1) (by omega)
      have hm0 := ih m (by omega)
      have hmp : 3 ≤ m + 2 → evenDiagODECoeffHalfPole Δ (m - 1) =
          (2 * Δ - 1) * evenDiagODECoeff Δ 0 (m - 1) := fun _ => ih (m - 1) (by omega)
      have hadd : m + 1 + 1 = m + 2 := rfl
      have hs1 : m + 1 - 1 = m := by omega
      have hs2 : m + 1 - 2 = m - 1 := by omega
      have hcast : ((2 * (m + 2) : ℕ) : ℝ) = 2 * ((m + 2 : ℕ) : ℝ) := by push_cast; ring
      have hc4 : diagODEC4 Δ 0 = 0 := by unfold diagODEC4; simp
      rw [hm1, hm0, hadd, hs1, hs2, hcast, hc4]
      simp only [show 2 ≤ m + 2 by omega, ↓reduceIte]
      split_ifs with h3
      · rw [hmp h3]; ring
      · ring

/-- Scalar (`ℓ = 0`) odd reflection-positive diagonal ODE coefficients multiplied by
`(2 * Δ - 1)`, cancelling the simple pole at `Δ = 1/2` (`n = 2`) and factoring out `(Δ - 1)^2`
at `n = 1` via `c_1 = -8 * P / Δ`. -/
noncomputable def oddRpDiagODECoeffHalfPole (Δ δ : ℝ) : ℕ → ℝ
  | 0 => 2 * Δ - 1
  | 1 => (2 * Δ - 1) * (-8 * (-(δ ^ 2 / 4)) / Δ)
  | 2 =>
    let P := -(δ ^ 2 / 4);
    let c1 := -8 * P / Δ;
    (-oddRpDiagODERHSFrom Δ 0 P 2 c1 1 0 0 0 0 0) / (2 * Δ * (Δ + 1))
  | n + 3 =>
    let rhs := oddRpDiagODERHSFrom Δ 0 (-(δ ^ 2 / 4)) (n + 3)
      (oddRpDiagODECoeffHalfPole Δ δ (n + 2))
      (oddRpDiagODECoeffHalfPole Δ δ (n + 1))
      (oddRpDiagODECoeffHalfPole Δ δ n)
      (oddRpDiagODECoeffHalfPole Δ δ (n - 1))
      (oddRpDiagODECoeffHalfPole Δ δ (n - 2))
      (oddRpDiagODECoeffHalfPole Δ δ (n - 3))
      (oddRpDiagODECoeffHalfPole Δ δ (n - 4));
    (-rhs) / diagODER0 (Δ + ((n + 3 : ℕ) : ℝ)) (diagODEC2 Δ 0) 0

theorem oddRpDiagODECoeffHalfPole_add_three (Δ δ : ℝ) (n : ℕ) :
    oddRpDiagODECoeffHalfPole Δ δ (n + 3) =
      -oddRpDiagODERHS Δ 0 (-(δ ^ 2 / 4)) (oddRpDiagODECoeffHalfPole Δ δ) (n + 3) /
        diagODER0 (Δ + ((n + 3 : ℕ) : ℝ)) (diagODEC2 Δ 0) (diagODEC4 Δ 0) := by
  unfold oddRpDiagODECoeffHalfPole oddRpDiagODERHS
  dsimp only
  have hc4 : diagODEC4 Δ 0 = 0 := by unfold diagODEC4; simp
  have h1 : n + 3 - 1 = n + 2 := by omega
  have h2 : n + 3 - 2 = n + 1 := by omega
  have h3 : n + 3 - 3 = n := by omega
  have h4 : n + 3 - 4 = n - 1 := by omega
  have h5 : n + 3 - 5 = n - 2 := by omega
  have h6 : n + 3 - 6 = n - 3 := by omega
  have h7 : n + 3 - 7 = n - 4 := by omega
  rw [hc4, h1, h2, h3, h4, h5, h6, h7]

theorem oddRpDiagODECoeff_one_zero {Δ : ℝ} (hΔ0 : Δ ≠ 0) (hΔ1 : Δ ≠ 1) (δ : ℝ) :
    oddRpDiagODECoeff Δ 0 δ 1 = -8 * (-(δ ^ 2 / 4)) / Δ := by
  rw [oddRpDiagODECoeff_succ Δ 0 δ 0]
  unfold oddRpDiagODERHS oddRpDiagODERHSFrom diagODER0 diagODEC2 diagODEC4 casimir3d
  dsimp only
  simp only [Nat.reduceAdd, Nat.cast_zero, Nat.cast_one, Nat.reduceSub, oddRpDiagODECoeff,
    Nat.reduceLeDiff, ↓reduceIte, add_zero, zero_mul, mul_one, add_sub_cancel_right]
  have hne : Δ - 1 ≠ 0 := sub_ne_zero.mpr hΔ1
  rw [div_eq_div_iff ?_ hΔ0]
  · ring
  · have hden : (Δ + 1) * Δ * (Δ + 1 - 2) * (Δ + 1 - 3) -
        2 * (Δ * (Δ - 3) / 2) * Δ * (Δ + 1 - 2) + (Δ - 1) * (Δ - 2) * 0 =
        2 * Δ * (Δ - 1) ^ 2 := by ring
    rw [hden]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hΔ0) (pow_ne_zero 2 hne)

theorem oddRpDiagODECoeffHalfPole_eq {Δ : ℝ} (h0 : 1 / 2 < Δ) (h1 : Δ < 1) (δ : ℝ) :
    ∀ n : ℕ, oddRpDiagODECoeffHalfPole Δ δ n = (2 * Δ - 1) * oddRpDiagODECoeff Δ 0 δ n := by
  have hΔ0 : Δ ≠ 0 := by linarith
  have hΔ1 : Δ ≠ 1 := by linarith
  have hp : 2 * Δ - 1 ≠ 0 := by linarith
  have h2d : 2 * Δ * (Δ + 1) ≠ 0 := by nlinarith
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [oddRpDiagODECoeffHalfPole, oddRpDiagODECoeff]
    | 1 =>
      unfold oddRpDiagODECoeffHalfPole
      rw [oddRpDiagODECoeff_one_zero hΔ0 hΔ1 δ]
    | 2 =>
      unfold oddRpDiagODECoeffHalfPole
      dsimp only
      rw [oddRpDiagODECoeff_succ Δ 0 δ 1]
      have h1e : oddRpDiagODECoeff Δ 0 δ 1 = -8 * (-(δ ^ 2 / 4)) / Δ :=
        oddRpDiagODECoeff_one_zero hΔ0 hΔ1 δ
      have hrhs : oddRpDiagODERHS Δ 0 (-(δ ^ 2 / 4)) (oddRpDiagODECoeff Δ 0 δ) 2 =
          oddRpDiagODERHSFrom Δ 0 (-(δ ^ 2 / 4)) 2 (-8 * (-(δ ^ 2 / 4)) / Δ) 1 0 0 0 0 0 := by
        unfold oddRpDiagODERHS oddRpDiagODERHSFrom
        dsimp only
        simp only [Nat.reduceSub, h1e, oddRpDiagODECoeff, Nat.reduceLeDiff, ↓reduceIte]
      have hc4 : diagODEC4 Δ 0 = 0 := by unfold diagODEC4; simp
      rw [show (1 + 1 : ℕ) = 2 by rfl, hrhs, hc4, Nat.cast_ofNat, diagODER0_half_pivot_eq Δ,
        ← mul_div_assoc, div_eq_div_iff h2d (mul_ne_zero h2d hp)]
      ring
    | m + 3 =>
      rw [oddRpDiagODECoeffHalfPole_add_three Δ δ m, oddRpDiagODECoeff_succ Δ 0 δ (m + 2)]
      have hcongr : oddRpDiagODERHS Δ 0 (-(δ ^ 2 / 4)) (oddRpDiagODECoeffHalfPole Δ δ) (m + 3) =
          oddRpDiagODERHS Δ 0 (-(δ ^ 2 / 4))
            (fun j => (2 * Δ - 1) * oddRpDiagODECoeff Δ 0 δ j) (m + 3) :=
        oddRpDiagODERHS_congr (by omega) (fun j hj => ih j hj)
      rw [hcongr, oddRpDiagODERHS_smul]
      ring

end HalfPoleExact

/-! ## B. `Quad2` Pole-Cancelled Diagonal ODE Solvers -/

section HalfPoleQuad2

private theorem diagODER0Quad2_mem_hp {S : ℕ} (hS : 0 < S) {hs he : ℝ} {hsI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    {rQ twoC2 c4 : Quad2} {rF c2F c4F : ℝ → ℝ → ℝ}
    (hr : rQ.Mem S hs he rF) (hc2 : twoC2.Mem S hs he (fun ts te => 2 * c2F ts te))
    (hc4 : c4.Mem S hs he c4F) :
    (diagODER0Quad2 S hsI heI rQ twoC2 c4).Mem S hs he
      (fun ts te => diagODER0 (rF ts te) (c2F ts te) (c4F ts te)) := by
  unfold diagODER0Quad2
  rw [Quad2.strict_eq]
  have h1 := Quad2.mem_sub hr (Quad2.mem_ofInt hS hs he 1)
  have h2 := Quad2.mem_sub hr (Quad2.mem_ofInt hS hs he 2)
  have h3 := Quad2.mem_sub hr (Quad2.mem_ofInt hS hs he 3)
  have h12 := Quad2.mem_mulF hS hhs hhe h1 h2
  have h03 := Quad2.mem_mulF hS hhs hhe hr h3
  have hm := Quad2.mem_add (Quad2.mem_sub (Quad2.mem_mulF hS hhs hhe h03 h12)
    (Quad2.mem_mulF hS hhs hhe hc2 h12)) hc4
  exact Eq.mpr (congrArg (Quad2.Mem S hs he _) (by ext ts te; unfold diagODER0; push_cast; ring)) hm

private theorem diagODER2Quad2_mem_hp {S : ℕ} (hS : 0 < S) {hs he : ℝ} {hsI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    {rQ twoC2 c4 : Quad2} {rF c2F c4F : ℝ → ℝ → ℝ}
    (hr : rQ.Mem S hs he rF) (hc2 : twoC2.Mem S hs he (fun ts te => 2 * c2F ts te))
    (hc4 : c4.Mem S hs he c4F) :
    (diagODER2Quad2 S hsI heI rQ twoC2 c4).Mem S hs he
      (fun ts te => diagODER2 (rF ts te) (c2F ts te) (c4F ts te)) := by
  unfold diagODER2Quad2
  rw [Quad2.strict_eq]
  have h1 := Quad2.mem_sub hr (Quad2.mem_ofInt hS hs he 1)
  have hu := Quad2.mem_mulF hS hhs hhe hr h1
  have ht1 := Quad2.mem_smulInt (-3)
    (Quad2.mem_mulF hS hhs hhe hu (Quad2.mem_add hu (Quad2.mem_ofInt hS hs he 2)))
  have ht2 := Quad2.mem_mulF hS hhs hhe hc2
    (Quad2.mem_add (Quad2.mem_smulInt 3 hu) (Quad2.mem_ofInt hS hs he 2))
  have hm := Quad2.mem_sub (Quad2.mem_add ht1 ht2) (Quad2.mem_smulInt 3 hc4)
  exact Eq.mpr (congrArg (Quad2.Mem S hs he _) (by ext ts te; unfold diagODER2; push_cast; ring)) hm

private theorem diagODEPivotQuad2_mem_hp {S : ℕ} (hS : 0 < S) {hs he : ℝ} {hsI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    {ΔQ : Quad2} {ΔFun : ℝ → ℝ → ℝ} (hΔ : ΔQ.Mem S hs he ΔFun) (ℓ n : ℕ) :
    (diagODEPivotQuad2 S hsI heI ΔQ ℓ n).Mem S hs he
      (fun ts te => diagODER0 (ΔFun ts te + (n : ℝ))
        (diagODEC2 (ΔFun ts te) ℓ) (diagODEC4 (ΔFun ts te) ℓ)) := by
  unfold diagODEPivotQuad2; simp only [Quad2.strict_eq]
  have hf2 := Quad2.mem_add (Quad2.mem_smulInt 2 hΔ) (Quad2.mem_ofInt hS hs he ((n : ℤ) - 3))
  have hf3 := Quad2.mem_add hΔ (Quad2.mem_ofInt hS hs he ((n : ℤ) - (ℓ : ℤ) - 2))
  have hf4 := Quad2.mem_add hΔ (Quad2.mem_ofInt hS hs he ((n : ℤ) + (ℓ : ℤ) - 1))
  have hall := Quad2.mem_smulInt (n : ℤ)
    (Quad2.mem_mulF hS hhs hhe (Quad2.mem_mulF hS hhs hhe hf2 hf3) hf4)
  exact Eq.mpr (congrArg (Quad2.Mem S hs he _)
    (by ext ts te; rw [diagODER0_eq_pivot]; push_cast; ring)) hall

private theorem oddRpDiagODERHSQuad2_mem_hp {S : ℕ} (hS : 0 < S) {hs he : ℝ}
    {hsI heI : SInterval} (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    {ΔQ twoC2 c4 PQ : Quad2} {ΔFun PFun : ℝ → ℝ → ℝ} {ℓ n : ℕ} (hn : 1 ≤ n)
    {acc : List Quad2} {cFun : ℝ → ℝ → ℕ → ℝ}
    (hΔ : ΔQ.Mem S hs he ΔFun)
    (hc2 : twoC2.Mem S hs he (fun ts te => 2 * diagODEC2 (ΔFun ts te) ℓ))
    (hc4 : c4.Mem S hs he (fun ts te => diagODEC4 (ΔFun ts te) ℓ))
    (hP : PQ.Mem S hs he PFun)
    (hacc : ∀ i < 7, i < n →
      (acc.getD i Quad2.zero).Mem S hs he (fun ts te => cFun ts te (n - 1 - i))) :
    (oddRpDiagODERHSQuad2 S hsI heI ΔQ twoC2 c4 PQ n acc).Mem S hs he
      (fun ts te => oddRpDiagODERHS (ΔFun ts te) ℓ (PFun ts te) (cFun ts te) n) := by
  unfold oddRpDiagODERHSQuad2 oddRpDiagODERHS oddRpDiagODERHSFrom
  simp only [Quad2.strict_eq]
  have hsh : ∀ k : ℤ, (ΔQ.add (Quad2.ofInt S ((n : ℤ) - k))).Mem S hs he
      (fun ts te => ΔFun ts te + (n : ℝ) - (k : ℝ)) := fun k => by
    have hm := Quad2.mem_add hΔ (Quad2.mem_ofInt hS hs he ((n : ℤ) - k))
    exact Eq.mpr (congrArg (Quad2.Mem S hs he _) (by ext ts te; push_cast; ring)) hm
  have hshNeg : ∀ k : ℤ, (ΔQ.add (Quad2.ofInt S ((n : ℤ) - k))).neg.Mem S hs he
      (fun ts te => -(ΔFun ts te + (n : ℝ) - (k : ℝ))) := fun k => Quad2.mem_neg (hsh k)
  have ht1 : (((diagODER0Quad2 S hsI heI (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 1))) twoC2 c4).neg.add
      ((PQ.smulInt 16).mulF S hsI heI
        (((ΔQ.add (Quad2.ofInt S ((n : ℤ) - 1))).sub (Quad2.ofInt S 1)).mulF S hsI heI
          ((ΔQ.add (Quad2.ofInt S ((n : ℤ) - 1))).sub (Quad2.ofInt S 1))))).mulF S hsI heI
      (acc.getD 0 Quad2.zero)).Mem S hs he
      (fun ts te => (-diagODER0 (ΔFun ts te + (n : ℝ) - 1) (diagODEC2 (ΔFun ts te) ℓ)
        (diagODEC4 (ΔFun ts te) ℓ) +
        16 * PFun ts te * (ΔFun ts te + (n : ℝ) - 1 - 1) ^ 2) * cFun ts te (n - 1)) := by
    have hr1 := hsh 1
    have hr1m1 := Quad2.mem_sub hr1 (Quad2.mem_ofInt hS hs he 1)
    have hc := Quad2.mem_add (Quad2.mem_neg (diagODER0Quad2_mem_hp hS hhs hhe hr1 hc2 hc4))
      (Quad2.mem_mulF hS hhs hhe (Quad2.mem_smulInt 16 hP)
        (Quad2.mem_mulF hS hhs hhe hr1m1 hr1m1))
    have hm := Quad2.mem_mulF hS hhs hhe hc (hacc 0 (by omega) (by omega))
    exact Eq.mpr (congrArg (Quad2.Mem S hs he _)
      (by ext ts te; simp only [Nat.sub_zero]; push_cast; ring)) hm
  have ht2 : (if 2 ≤ n then
      ((diagODER2Quad2 S hsI heI (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 2))) twoC2 c4).add
        ((PQ.smulInt 16).mulF S hsI heI
          (((ΔQ.add (Quad2.ofInt S ((n : ℤ) - 2))).mulF S hsI heI
            (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 2)))).sub (Quad2.ofInt S 1)))).mulF S hsI heI
        (acc.getD 1 Quad2.zero) else Quad2.zero).Mem S hs he
      (fun ts te => if 2 ≤ n then (diagODER2 (ΔFun ts te + (n : ℝ) - 2)
        (diagODEC2 (ΔFun ts te) ℓ) (diagODEC4 (ΔFun ts te) ℓ) +
        16 * PFun ts te * ((ΔFun ts te + (n : ℝ) - 2) ^ 2 - 1)) * cFun ts te (n - 2)
        else 0) := by
    split_ifs with h2
    · have hr2 := hsh 2
      have hsq := Quad2.mem_sub (Quad2.mem_mulF hS hhs hhe hr2 hr2) (Quad2.mem_ofInt hS hs he 1)
      have hc := Quad2.mem_add (diagODER2Quad2_mem_hp hS hhs hhe hr2 hc2 hc4)
        (Quad2.mem_mulF hS hhs hhe (Quad2.mem_smulInt 16 hP) hsq)
      have hm := Quad2.mem_mulF hS hhs hhe hc (hacc 1 (by omega) (by omega))
      exact Eq.mpr (congrArg (Quad2.Mem S hs he _)
        (by ext ts te; rw [show n - 1 - 1 = n - 2 by omega]; push_cast; ring)) hm
    · exact Quad2.mem_zero S hs he
  have ht3 : (if 3 ≤ n then
      ((diagODER2Quad2 S hsI heI (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 3))) twoC2 c4).neg.sub
        ((PQ.smulInt 32).mulF S hsI heI
          ((((ΔQ.add (Quad2.ofInt S ((n : ℤ) - 3))).mulF S hsI heI
            (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 3)))).sub
            (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 3)))).add (Quad2.ofInt S 2)))).mulF S hsI heI
        (acc.getD 2 Quad2.zero) else Quad2.zero).Mem S hs he
      (fun ts te => if 3 ≤ n then (-diagODER2 (ΔFun ts te + (n : ℝ) - 3)
        (diagODEC2 (ΔFun ts te) ℓ) (diagODEC4 (ΔFun ts te) ℓ) -
        32 * PFun ts te * ((ΔFun ts te + (n : ℝ) - 3) ^ 2 - (ΔFun ts te + (n : ℝ) - 3) + 2)) *
        cFun ts te (n - 3) else 0) := by
    split_ifs with h3
    · have hr3 := hsh 3
      have hq3 := Quad2.mem_add (Quad2.mem_sub (Quad2.mem_mulF hS hhs hhe hr3 hr3) hr3)
        (Quad2.mem_ofInt hS hs he 2)
      have hc := Quad2.mem_sub (Quad2.mem_neg (diagODER2Quad2_mem_hp hS hhs hhe hr3 hc2 hc4))
        (Quad2.mem_mulF hS hhs hhe (Quad2.mem_smulInt 32 hP) hq3)
      have hm := Quad2.mem_mulF hS hhs hhe hc (hacc 2 (by omega) (by omega))
      exact Eq.mpr (congrArg (Quad2.Mem S hs he _)
        (by ext ts te; rw [show n - 1 - 2 = n - 3 by omega]; push_cast; ring)) hm
    · exact Quad2.mem_zero S hs he
  have ht4 : (if 4 ≤ n then
      ((diagODER2Quad2 S hsI heI (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 4))).neg twoC2 c4).neg.sub
        ((PQ.smulInt 32).mulF S hsI heI
          ((((ΔQ.add (Quad2.ofInt S ((n : ℤ) - 4))).mulF S hsI heI
            (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 4)))).add
            (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 4)))).add (Quad2.ofInt S 2)))).mulF S hsI heI
        (acc.getD 3 Quad2.zero) else Quad2.zero).Mem S hs he
      (fun ts te => if 4 ≤ n then (diagODER4 (ΔFun ts te + (n : ℝ) - 4)
        (diagODEC2 (ΔFun ts te) ℓ) (diagODEC4 (ΔFun ts te) ℓ) -
        32 * PFun ts te * ((ΔFun ts te + (n : ℝ) - 4) ^ 2 + (ΔFun ts te + (n : ℝ) - 4) + 2)) *
        cFun ts te (n - 4) else 0) := by
    split_ifs with h4
    · have hr4 := hsh 4; have hr4n := hshNeg 4
      have hq4 := Quad2.mem_add (Quad2.mem_add (Quad2.mem_mulF hS hhs hhe hr4 hr4) hr4)
        (Quad2.mem_ofInt hS hs he 2)
      have hc := Quad2.mem_sub (Quad2.mem_neg (diagODER2Quad2_mem_hp hS hhs hhe hr4n hc2 hc4))
        (Quad2.mem_mulF hS hhs hhe (Quad2.mem_smulInt 32 hP) hq4)
      have hm := Quad2.mem_mulF hS hhs hhe hc (hacc 3 (by omega) (by omega))
      exact Eq.mpr (congrArg (Quad2.Mem S hs he _)
        (by ext ts te; rw [show n - 1 - 3 = n - 4 by omega]; unfold diagODER4; push_cast; ring)) hm
    · exact Quad2.mem_zero S hs he
  have ht5 : (if 5 ≤ n then
      ((diagODER2Quad2 S hsI heI (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 5))).neg twoC2 c4).add
        ((PQ.smulInt 16).mulF S hsI heI
          (((ΔQ.add (Quad2.ofInt S ((n : ℤ) - 5))).mulF S hsI heI
            (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 5)))).sub (Quad2.ofInt S 1)))).mulF S hsI heI
        (acc.getD 4 Quad2.zero) else Quad2.zero).Mem S hs he
      (fun ts te => if 5 ≤ n then (-diagODER4 (ΔFun ts te + (n : ℝ) - 5)
        (diagODEC2 (ΔFun ts te) ℓ) (diagODEC4 (ΔFun ts te) ℓ) +
        16 * PFun ts te * ((ΔFun ts te + (n : ℝ) - 5) ^ 2 - 1)) * cFun ts te (n - 5)
        else 0) := by
    split_ifs with h5
    · have hr5 := hsh 5; have hr5n := hshNeg 5
      have hsq := Quad2.mem_sub (Quad2.mem_mulF hS hhs hhe hr5 hr5) (Quad2.mem_ofInt hS hs he 1)
      have hc := Quad2.mem_add (diagODER2Quad2_mem_hp hS hhs hhe hr5n hc2 hc4)
        (Quad2.mem_mulF hS hhs hhe (Quad2.mem_smulInt 16 hP) hsq)
      have hm := Quad2.mem_mulF hS hhs hhe hc (hacc 4 (by omega) (by omega))
      exact Eq.mpr (congrArg (Quad2.Mem S hs he _)
        (by ext ts te; rw [show n - 1 - 4 = n - 5 by omega]; unfold diagODER4; push_cast; ring)) hm
    · exact Quad2.mem_zero S hs he
  have ht6 : (if 6 ≤ n then
      ((diagODER0Quad2 S hsI heI (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 6))).neg twoC2 c4).neg.add
        ((PQ.smulInt 16).mulF S hsI heI
          (((ΔQ.add (Quad2.ofInt S ((n : ℤ) - 6))).add (Quad2.ofInt S 1)).mulF S hsI heI
            ((ΔQ.add (Quad2.ofInt S ((n : ℤ) - 6))).add (Quad2.ofInt S 1))))).mulF S hsI heI
        (acc.getD 5 Quad2.zero) else Quad2.zero).Mem S hs he
      (fun ts te => if 6 ≤ n then (diagODER6 (ΔFun ts te + (n : ℝ) - 6)
        (diagODEC2 (ΔFun ts te) ℓ) (diagODEC4 (ΔFun ts te) ℓ) +
        16 * PFun ts te * (ΔFun ts te + (n : ℝ) - 6 + 1) ^ 2) * cFun ts te (n - 6)
        else 0) := by
    split_ifs with h6
    · have hr6 := hsh 6; have hr6n := hshNeg 6
      have hr6p1 := Quad2.mem_add hr6 (Quad2.mem_ofInt hS hs he 1)
      have hc := Quad2.mem_add (Quad2.mem_neg (diagODER0Quad2_mem_hp hS hhs hhe hr6n hc2 hc4))
        (Quad2.mem_mulF hS hhs hhe (Quad2.mem_smulInt 16 hP)
          (Quad2.mem_mulF hS hhs hhe hr6p1 hr6p1))
      have hm := Quad2.mem_mulF hS hhs hhe hc (hacc 5 (by omega) (by omega))
      exact Eq.mpr (congrArg (Quad2.Mem S hs he _)
        (by ext ts te; rw [show n - 1 - 5 = n - 6 by omega]; unfold diagODER6; push_cast; ring)) hm
    · exact Quad2.mem_zero S hs he
  have ht7 : (if 7 ≤ n then
      (diagODER0Quad2 S hsI heI (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 7))).neg twoC2 c4).mulF S hsI heI
        (acc.getD 6 Quad2.zero) else Quad2.zero).Mem S hs he
      (fun ts te => if 7 ≤ n then (-diagODER6 (ΔFun ts te + (n : ℝ) - 7)
        (diagODEC2 (ΔFun ts te) ℓ) (diagODEC4 (ΔFun ts te) ℓ)) * cFun ts te (n - 7)
        else 0) := by
    split_ifs with h7
    · have hr7n := hshNeg 7
      have hm := Quad2.mem_mulF hS hhs hhe (diagODER0Quad2_mem_hp hS hhs hhe hr7n hc2 hc4)
        (hacc 6 (by omega) (by omega))
      exact Eq.mpr (congrArg (Quad2.Mem S hs he _)
        (by ext ts te; rw [show n - 1 - 6 = n - 7 by omega]; unfold diagODER6; push_cast; ring)) hm
    · exact Quad2.mem_zero S hs he
  exact Quad2.mem_add (Quad2.mem_add (Quad2.mem_add (Quad2.mem_add (Quad2.mem_add
    (Quad2.mem_add ht1 ht2) ht3) ht4) ht5) ht6) ht7

/-- `Quad2` `Δ = 1/2` pole-cancelled scalar (`ℓ = 0`) even diagonal ODE solver (`O(K)` steps). -/
def evenDiagODECoeffsQuad2HalfPole (S : ℕ) (hsI heI : SInterval) (ΔQ twoC2 : Quad2)
    (K : ℕ) : List Quad2 × Bool :=
  match K with
  | 0 => ([], true)
  | 1 => ([(ΔQ.smulInt 2).sub (Quad2.ofInt S 1)], true)
  | K' + 2 =>
    ((ΔQ.smulInt 2).sub (Quad2.ofInt S 1)).strict fun u0 =>
    (diagODER2Quad2 S hsI heI ΔQ twoC2 Quad2.zero).strict fun rhs1 =>
    ((ΔQ.mulF S hsI heI (ΔQ.add (Quad2.ofInt S 1))).smulInt 2).strict fun piv1 =>
    match rhs1.neg.divF S hsI heI piv1 with
    | (u1, ok1) =>
      if ok1 then u1.strict fun u1' =>
        evenDiagODECoeffsQuad2_go S hsI heI ΔQ twoC2 Quad2.zero 0 (K' + 1) K' [u1', u0]
      else ([], false)

private theorem evenDiagODECoeffsQuad2_go_halfPole_mem {S : ℕ} (hS : 0 < S) {hs he : ℝ}
    {hsI heI : SInterval} (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    {ΔQ twoC2 : Quad2} {ΔFun : ℝ → ℝ → ℝ} (K' : ℕ)
    (hΔ : ΔQ.Mem S hs he ΔFun)
    (hc2 : twoC2.Mem S hs he (fun ts te => 2 * diagODEC2 (ΔFun ts te) 0)) :
    ∀ (rem : ℕ), rem ≤ K' → 2 ≤ K' - rem + 1 → ∀ (acc : List Quad2),
      acc.length = K' - rem + 1 →
      (∀ i < acc.length, (acc.getD i Quad2.zero).Mem S hs he
        (fun ts te => evenDiagODECoeffHalfPole (ΔFun ts te) (K' - rem - i))) →
      (evenDiagODECoeffsQuad2_go S hsI heI ΔQ twoC2 Quad2.zero 0 K' rem acc).2 = true →
      (evenDiagODECoeffsQuad2_go S hsI heI ΔQ twoC2 Quad2.zero 0 K' rem acc).1.length = K' + 1 ∧
      ∀ k ≤ K', ((evenDiagODECoeffsQuad2_go S hsI heI ΔQ twoC2 Quad2.zero 0 K' rem acc).1.getD k
        Quad2.zero).Mem S hs he (fun ts te => evenDiagODECoeffHalfPole (ΔFun ts te) k) := by
  have hc4 : Quad2.zero.Mem S hs he (fun ts te => diagODEC4 (ΔFun ts te) 0) :=
    Eq.mpr (congrArg (Quad2.Mem S hs he _) (by ext ts te; unfold diagODEC4; simp))
      (Quad2.mem_zero S hs he)
  intro rem
  induction rem with
  | zero =>
    intro _ _ acc hlen hmem _
    simp only [evenDiagODECoeffsQuad2_go, Nat.sub_zero] at hlen hmem ⊢
    refine ⟨by simp [hlen], fun k hk => ?_⟩
    have hlt : k < acc.reverse.length := by simp [hlen]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_reverse]
    have hi : acc.length - 1 - k < acc.length := by omega
    have h := hmem (acc.length - 1 - k) hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
    have hidx : K' - (acc.length - 1 - k) = k := by omega
    simpa [hidx] using h
  | succ rem ih =>
    intro hle hge acc hlen hmem hok
    have hcur2 : 2 ≤ K' - rem := by omega
    unfold evenDiagODECoeffsQuad2_go at hok ⊢
    dsimp only at hok ⊢
    set cur := K' - rem
    set n := 2 * cur
    have hr1 : (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 2))).Mem S hs he
        (fun ts te => ΔFun ts te + (n : ℝ) - 2) :=
      Eq.mpr (congrArg (Quad2.Mem S hs he _) (by ext ts te; push_cast; ring))
        (Quad2.mem_add hΔ (Quad2.mem_ofInt hS hs he ((n : ℤ) - 2)))
    have hr2n : (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 4))).neg.Mem S hs he
        (fun ts te => -(ΔFun ts te + (n : ℝ) - 4)) :=
      Quad2.mem_neg (Eq.mpr (congrArg (Quad2.Mem S hs he _) (by ext ts te; push_cast; ring))
        (Quad2.mem_add hΔ (Quad2.mem_ofInt hS hs he ((n : ℤ) - 4))))
    have hr3n : (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 6))).neg.Mem S hs he
        (fun ts te => -(ΔFun ts te + (n : ℝ) - 6)) :=
      Quad2.mem_neg (Eq.mpr (congrArg (Quad2.Mem S hs he _) (by ext ts te; push_cast; ring))
        (Quad2.mem_add hΔ (Quad2.mem_ofInt hS hs he ((n : ℤ) - 6))))
    have ha0 : (acc.getD 0 Quad2.zero).Mem S hs he
        (fun ts te => evenDiagODECoeffHalfPole (ΔFun ts te) (cur - 1)) := by
      have h := hmem 0 (by omega)
      have : K' - (rem + 1) - 0 = cur - 1 := by omega
      rwa [this] at h
    have ht1 := Quad2.mem_mulF hS hhs hhe (diagODER2Quad2_mem_hp hS hhs hhe hr1 hc2 hc4) ha0
    have ht2 : (if 2 ≤ cur then
        (diagODER2Quad2 S hsI heI (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 4))).neg twoC2
          Quad2.zero).neg.mulF S hsI heI (acc.getD 1 Quad2.zero) else Quad2.zero).Mem S hs he
        (fun ts te => diagODER4 (ΔFun ts te + (n : ℝ) - 4) (diagODEC2 (ΔFun ts te) 0) 0 *
          evenDiagODECoeffHalfPole (ΔFun ts te) (cur - 2)) := by
      simp only [hcur2, ↓reduceIte]
      have ha1 : (acc.getD 1 Quad2.zero).Mem S hs he
          (fun ts te => evenDiagODECoeffHalfPole (ΔFun ts te) (cur - 2)) := by
        have h := hmem 1 (by omega)
        have : K' - (rem + 1) - 1 = cur - 2 := by omega
        rwa [this] at h
      have hm := Quad2.mem_mulF hS hhs hhe
        (Quad2.mem_neg (diagODER2Quad2_mem_hp hS hhs hhe hr2n hc2 hc4)) ha1
      exact Eq.mpr (congrArg (Quad2.Mem S hs he _)
        (by ext ts te; unfold diagODER4 diagODEC4; simp)) hm
    have ht3 : (if 3 ≤ cur then
        (diagODER0Quad2 S hsI heI (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 6))).neg twoC2
          Quad2.zero).neg.mulF S hsI heI (acc.getD 2 Quad2.zero) else Quad2.zero).Mem S hs he
        (fun ts te => if 3 ≤ cur then
          diagODER6 (ΔFun ts te + (n : ℝ) - 6) (diagODEC2 (ΔFun ts te) 0) 0 *
            evenDiagODECoeffHalfPole (ΔFun ts te) (cur - 3) else 0) := by
      split_ifs with h3
      · have ha2 : (acc.getD 2 Quad2.zero).Mem S hs he
            (fun ts te => evenDiagODECoeffHalfPole (ΔFun ts te) (cur - 3)) := by
          have h := hmem 2 (by omega)
          have : K' - (rem + 1) - 2 = cur - 3 := by omega
          rwa [this] at h
        have hm := Quad2.mem_mulF hS hhs hhe
          (Quad2.mem_neg (diagODER0Quad2_mem_hp hS hhs hhe hr3n hc2 hc4)) ha2
        exact Eq.mpr (congrArg (Quad2.Mem S hs he _)
          (by ext ts te; unfold diagODER6 diagODEC4; simp)) hm
      · exact Quad2.mem_zero S hs he
    have hrhs := Quad2.mem_add (Quad2.mem_add ht1 ht2) ht3
    have hpiv := diagODEPivotQuad2_mem_hp hS hhs hhe hΔ 0 n
    set rhsQ := (((diagODER2Quad2 S hsI heI (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 2))) twoC2
      Quad2.zero).mulF S hsI heI (acc.getD 0 Quad2.zero)).add
      (if 2 ≤ cur then (diagODER2Quad2 S hsI heI
        (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 4))).neg twoC2 Quad2.zero).neg.mulF S hsI heI
        (acc.getD 1 Quad2.zero) else Quad2.zero)).add
      (if 3 ≤ cur then (diagODER0Quad2 S hsI heI
        (ΔQ.add (Quad2.ofInt S ((n : ℤ) - 6))).neg twoC2 Quad2.zero).neg.mulF S hsI heI
        (acc.getD 2 Quad2.zero) else Quad2.zero)
    cases hdiv : rhsQ.neg.divF S hsI heI (diagODEPivotQuad2 S hsI heI ΔQ 0 n) with
    | mk cn ok =>
      rw [hdiv] at hok
      dsimp only at hok ⊢
      cases ok
      · simp at hok
      · simp only [↓reduceIte, Quad2.strict_eq] at hok ⊢
        have hcn : cn.Mem S hs he (fun ts te => evenDiagODECoeffHalfPole (ΔFun ts te) cur) := by
          have hm := Quad2.mem_divF hS hhs hhe (Quad2.mem_neg hrhs) hpiv (by rw [hdiv])
          rw [hdiv] at hm
          obtain ⟨m, hm_eq⟩ : ∃ m, cur = m + 2 := ⟨cur - 2, by omega⟩
          exact Eq.mpr (congrArg (Quad2.Mem S hs he _) (by
            ext ts te
            dsimp only [n]
            rw [hm_eq, evenDiagODECoeffHalfPole_add_two]
            have hc4z : diagODEC4 (ΔFun ts te) 0 = 0 := by unfold diagODEC4; simp
            have hs1 : m + 2 - 1 = m + 1 := by omega
            have hs2 : m + 2 - 2 = m := by omega
            have hs3 : m + 2 - 3 = m - 1 := by omega
            rw [hc4z, hs1, hs2, hs3])) hm
        refine ih (by omega) (by omega) (cn :: acc) (by simp [hlen]; omega) ?_ hok
        intro i hi
        cases i with
        | zero => simpa [cur] using hcn
        | succ j =>
          have hj := hmem j (by simp at hi; omega)
          have hid : K' - (rem + 1) - j = K' - rem - (j + 1) := by omega
          rw [hid] at hj; simpa using hj

theorem evenDiagODECoeffsQuad2HalfPole_mem {S : ℕ} (hS : 0 < S) {hs he : ℝ} {hsI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    {ΔQ twoC2 : Quad2} {ΔFun : ℝ → ℝ → ℝ} (K : ℕ)
    (hΔ : ΔQ.Mem S hs he ΔFun)
    (hc2 : twoC2.Mem S hs he (fun ts te => 2 * diagODEC2 (ΔFun ts te) 0))
    (hok : (evenDiagODECoeffsQuad2HalfPole S hsI heI ΔQ twoC2 K).2 = true) :
    ∀ k < K, ((evenDiagODECoeffsQuad2HalfPole S hsI heI ΔQ twoC2 K).1.getD k Quad2.zero).Mem
      S hs he (fun ts te => evenDiagODECoeffHalfPole (ΔFun ts te) k) := by
  have hc4 : Quad2.zero.Mem S hs he (fun ts te => diagODEC4 (ΔFun ts te) 0) :=
    Eq.mpr (congrArg (Quad2.Mem S hs he _) (by ext ts te; unfold diagODEC4; simp))
      (Quad2.mem_zero S hs he)
  unfold evenDiagODECoeffsQuad2HalfPole at hok ⊢
  cases K with
  | zero => intro k hk; omega
  | succ K1 =>
    cases K1 with
    | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [List.getD_cons_zero]
      have hm := Quad2.mem_sub (Quad2.mem_smulInt 2 hΔ) (Quad2.mem_ofInt hS hs he 1)
      exact Eq.mpr (congrArg (Quad2.Mem S hs he _)
        (by ext ts te; unfold evenDiagODECoeffHalfPole; push_cast; ring)) hm
    | succ K' =>
      simp only [Quad2.strict_eq] at hok ⊢
      cases hd : (diagODER2Quad2 S hsI heI ΔQ twoC2 Quad2.zero).neg.divF S hsI heI
          ((ΔQ.mulF S hsI heI (ΔQ.add (Quad2.ofInt S 1))).smulInt 2) with
      | mk u1 ok1 =>
        rw [hd] at hok
        dsimp only at hok ⊢
        cases ok1
        · simp at hok
        · simp only [↓reduceIte] at hok ⊢
          have hu0 : ((ΔQ.smulInt 2).sub (Quad2.ofInt S 1)).Mem S hs he
              (fun ts te => evenDiagODECoeffHalfPole (ΔFun ts te) 0) :=
            Eq.mpr (congrArg (Quad2.Mem S hs he _)
              (by ext ts te; unfold evenDiagODECoeffHalfPole; push_cast; ring))
              (Quad2.mem_sub (Quad2.mem_smulInt 2 hΔ) (Quad2.mem_ofInt hS hs he 1))
          have hu1 : u1.Mem S hs he (fun ts te => evenDiagODECoeffHalfPole (ΔFun ts te) 1) := by
            have hnum := Quad2.mem_neg (diagODER2Quad2_mem_hp hS hhs hhe hΔ hc2 hc4)
            have hden := Quad2.mem_smulInt 2
              (Quad2.mem_mulF hS hhs hhe hΔ (Quad2.mem_add hΔ (Quad2.mem_ofInt hS hs he 1)))
            have hm := Quad2.mem_divF hS hhs hhe hnum hden (by rw [hd])
            rw [hd] at hm
            exact Eq.mpr (congrArg (Quad2.Mem S hs he _)
              (by ext ts te; unfold evenDiagODECoeffHalfPole diagODEC4; push_cast; simp; ring)) hm
          have h0 : ∀ i < ([u1, (ΔQ.smulInt 2).sub (Quad2.ofInt S 1)] : List Quad2).length,
              (([u1, (ΔQ.smulInt 2).sub (Quad2.ofInt S 1)] : List Quad2).getD i Quad2.zero).Mem
                S hs he (fun ts te => evenDiagODECoeffHalfPole (ΔFun ts te) (K' + 1 - K' - i)) := by
            intro i hi
            have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
            rcases hi2 with rfl | rfl
            · have : K' + 1 - K' - 0 = 1 := by omega
              rw [this]; simpa using hu1
            · have : K' + 1 - K' - 1 = 0 := by omega
              rw [this]; simpa using hu0
          have hres := evenDiagODECoeffsQuad2_go_halfPole_mem hS hhs hhe (K' + 1) hΔ hc2 K'
            (by omega) (by omega) _ (by simp) h0 hok
          intro k hk; exact hres.2 k (by omega)

/-- `Quad2` `Δ = 1/2` pole-cancelled scalar (`ℓ = 0`) odd reflection-positive diagonal ODE solver
(`O(K)` steps). -/
def oddRpDiagODECoeffsQuad2HalfPole (S : ℕ) (hsI heI : SInterval) (ΔQ twoC2 PQ : Quad2)
    (K : ℕ) : List Quad2 × Bool :=
  match K with
  | 0 => ([], true)
  | 1 => ([(ΔQ.smulInt 2).sub (Quad2.ofInt S 1)], true)
  | 2 =>
    ((ΔQ.smulInt 2).sub (Quad2.ofInt S 1)).strict fun u0 =>
    match (PQ.smulInt (-8)).divF S hsI heI ΔQ with
    | (c1, ok1) =>
      if ok1 then c1.strict fun c1 => ([u0, u0.mulF S hsI heI c1], true)
      else ([], false)
  | K' + 3 =>
    ((ΔQ.smulInt 2).sub (Quad2.ofInt S 1)).strict fun u0 =>
    match (PQ.smulInt (-8)).divF S hsI heI ΔQ with
    | (c1, ok1) =>
      if !ok1 then ([], false)
      else
        c1.strict fun c1 =>
        (u0.mulF S hsI heI c1).strict fun u1 =>
        (oddRpDiagODERHSQuad2 S hsI heI ΔQ twoC2 Quad2.zero PQ 2
          [c1, Quad2.ofInt S 1]).strict fun rhs2 =>
        ((ΔQ.mulF S hsI heI (ΔQ.add (Quad2.ofInt S 1))).smulInt 2).strict fun piv2 =>
        match rhs2.neg.divF S hsI heI piv2 with
        | (u2, ok2) =>
          if ok2 then u2.strict fun u2' =>
            oddRpDiagODECoeffsQuad2_go S hsI heI ΔQ twoC2 Quad2.zero PQ 0 (K' + 2) K' [u2', u1, u0]
          else ([], false)

private theorem oddRpDiagODECoeffsQuad2_go_halfPole_mem {S : ℕ} (hS : 0 < S) {hs he : ℝ}
    {hsI heI : SInterval} (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    {ΔQ twoC2 PQ : Quad2} {ΔFun δFun : ℝ → ℝ → ℝ} (K' : ℕ)
    (hΔ : ΔQ.Mem S hs he ΔFun)
    (hc2 : twoC2.Mem S hs he (fun ts te => 2 * diagODEC2 (ΔFun ts te) 0))
    (hP : PQ.Mem S hs he (fun ts te => -(δFun ts te ^ 2 / 4))) :
    ∀ (rem : ℕ), rem ≤ K' → 3 ≤ K' - rem + 1 → ∀ (acc : List Quad2),
      acc.length = K' - rem + 1 →
      (∀ i < acc.length, (acc.getD i Quad2.zero).Mem S hs he
        (fun ts te => oddRpDiagODECoeffHalfPole (ΔFun ts te) (δFun ts te) (K' - rem - i))) →
      (oddRpDiagODECoeffsQuad2_go S hsI heI ΔQ twoC2 Quad2.zero PQ 0 K' rem acc).2 = true →
      (oddRpDiagODECoeffsQuad2_go S hsI heI ΔQ twoC2 Quad2.zero PQ 0 K' rem acc).1.length =
        K' + 1 ∧
      ∀ k ≤ K', ((oddRpDiagODECoeffsQuad2_go S hsI heI ΔQ twoC2 Quad2.zero PQ 0 K' rem acc).1.getD k
        Quad2.zero).Mem S hs he (fun ts te => oddRpDiagODECoeffHalfPole (ΔFun ts te) (δFun ts te) k)
      := by
  have hc4 : Quad2.zero.Mem S hs he (fun ts te => diagODEC4 (ΔFun ts te) 0) :=
    Eq.mpr (congrArg (Quad2.Mem S hs he _) (by ext ts te; unfold diagODEC4; simp))
      (Quad2.mem_zero S hs he)
  intro rem
  induction rem with
  | zero =>
    intro _ _ acc hlen hmem _
    simp only [oddRpDiagODECoeffsQuad2_go, Nat.sub_zero] at hlen hmem ⊢
    refine ⟨by simp [hlen], fun k hk => ?_⟩
    have hlt : k < acc.reverse.length := by simp [hlen]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_reverse]
    have hi : acc.length - 1 - k < acc.length := by omega
    have h := hmem (acc.length - 1 - k) hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
    have hidx : K' - (acc.length - 1 - k) = k := by omega
    simpa [hidx] using h
  | succ rem ih =>
    intro hle hge acc hlen hmem hok
    have hn3 : 3 ≤ K' - rem := by omega
    unfold oddRpDiagODECoeffsQuad2_go at hok ⊢
    dsimp only at hok ⊢
    set n := K' - rem
    have hacc : ∀ i < 7, i < n →
        (acc.getD i Quad2.zero).Mem S hs he
          (fun ts te => oddRpDiagODECoeffHalfPole (ΔFun ts te) (δFun ts te) (n - 1 - i)) := by
      intro i _ hin
      have hi : i < acc.length := by omega
      have h := hmem i hi
      have : K' - (rem + 1) - i = n - 1 - i := by omega
      rwa [this] at h
    have hrhs := oddRpDiagODERHSQuad2_mem_hp hS hhs hhe (by omega : 1 ≤ n) hΔ hc2 hc4 hP hacc
    have hpiv := diagODEPivotQuad2_mem_hp hS hhs hhe hΔ 0 n
    cases hdiv : (oddRpDiagODERHSQuad2 S hsI heI ΔQ twoC2 Quad2.zero PQ n acc).neg.divF
        S hsI heI (diagODEPivotQuad2 S hsI heI ΔQ 0 n) with
    | mk cn ok =>
      rw [hdiv] at hok
      dsimp only at hok ⊢
      cases ok
      · simp at hok
      · simp only [↓reduceIte, Quad2.strict_eq] at hok ⊢
        have hcn : cn.Mem S hs he
            (fun ts te => oddRpDiagODECoeffHalfPole (ΔFun ts te) (δFun ts te) n) := by
          have hm := Quad2.mem_divF hS hhs hhe (Quad2.mem_neg hrhs) hpiv (by rw [hdiv])
          rw [hdiv] at hm
          obtain ⟨m, hm_eq⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
          exact Eq.mpr (congrArg (Quad2.Mem S hs he _)
            (by ext ts te; rw [hm_eq, oddRpDiagODECoeffHalfPole_add_three])) hm
        refine ih (by omega) (by omega) (cn :: acc) (by simp [hlen]; omega) ?_ hok
        intro i hi
        cases i with
        | zero => simpa [n] using hcn
        | succ j =>
          have hj := hmem j (by simp at hi; omega)
          have hid : K' - (rem + 1) - j = K' - rem - (j + 1) := by omega
          rw [hid] at hj; simpa using hj

theorem oddRpDiagODECoeffsQuad2HalfPole_mem {S : ℕ} (hS : 0 < S) {hs he : ℝ} {hsI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    {ΔQ twoC2 PQ : Quad2} {ΔFun δFun : ℝ → ℝ → ℝ} (K : ℕ)
    (hΔ : ΔQ.Mem S hs he ΔFun)
    (hc2 : twoC2.Mem S hs he (fun ts te => 2 * diagODEC2 (ΔFun ts te) 0))
    (hP : PQ.Mem S hs he (fun ts te => -(δFun ts te ^ 2 / 4)))
    (hok : (oddRpDiagODECoeffsQuad2HalfPole S hsI heI ΔQ twoC2 PQ K).2 = true) :
    ∀ k < K, ((oddRpDiagODECoeffsQuad2HalfPole S hsI heI ΔQ twoC2 PQ K).1.getD k Quad2.zero).Mem
      S hs he (fun ts te => oddRpDiagODECoeffHalfPole (ΔFun ts te) (δFun ts te) k) := by
  have hc4 : Quad2.zero.Mem S hs he (fun ts te => diagODEC4 (ΔFun ts te) 0) :=
    Eq.mpr (congrArg (Quad2.Mem S hs he _) (by ext ts te; unfold diagODEC4; simp))
      (Quad2.mem_zero S hs he)
  have hu0 : ((ΔQ.smulInt 2).sub (Quad2.ofInt S 1)).Mem S hs he
      (fun ts te => oddRpDiagODECoeffHalfPole (ΔFun ts te) (δFun ts te) 0) :=
    Eq.mpr (congrArg (Quad2.Mem S hs he _)
      (by ext ts te; unfold oddRpDiagODECoeffHalfPole; push_cast; ring))
      (Quad2.mem_sub (Quad2.mem_smulInt 2 hΔ) (Quad2.mem_ofInt hS hs he 1))
  unfold oddRpDiagODECoeffsQuad2HalfPole at hok ⊢
  cases K with
  | zero => intro k hk; omega
  | succ K1 =>
    cases K1 with
    | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simpa using hu0
    | succ K2 =>
      cases K2 with
      | zero =>
        simp only [Quad2.strict_eq] at hok ⊢
        cases hd1 : (PQ.smulInt (-8)).divF S hsI heI ΔQ with
        | mk c1 ok1 =>
          rw [hd1] at hok; dsimp only at hok ⊢
          cases ok1
          · simp at hok
          · simp only [↓reduceIte] at hok ⊢
            have hc1 : c1.Mem S hs he (fun ts te => -8 * (-(δFun ts te ^ 2 / 4)) / ΔFun ts te) := by
              have hm := Quad2.mem_divF hS hhs hhe (Quad2.mem_smulInt (-8) hP) hΔ (by rw [hd1])
              rw [hd1] at hm
              exact Eq.mpr (congrArg (Quad2.Mem S hs he _) (by ext ts te; push_cast; ring)) hm
            have hu1 : (((ΔQ.smulInt 2).sub (Quad2.ofInt S 1)).mulF S hsI heI c1).Mem S hs he
                (fun ts te => oddRpDiagODECoeffHalfPole (ΔFun ts te) (δFun ts te) 1) :=
              Eq.mpr (congrArg (Quad2.Mem S hs he _)
                (by ext ts te; unfold oddRpDiagODECoeffHalfPole; ring))
                (Quad2.mem_mulF hS hhs hhe hu0 hc1)
            intro k hk
            have hk2 : k = 0 ∨ k = 1 := by omega
            rcases hk2 with rfl | rfl
            · simpa using hu0
            · simpa using hu1
      | succ K' =>
        simp only [Quad2.strict_eq] at hok ⊢
        cases hd1 : (PQ.smulInt (-8)).divF S hsI heI ΔQ with
        | mk c1 ok1 =>
          rw [hd1] at hok; dsimp only at hok ⊢
          cases ok1
          · simp at hok
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
            have hc1 : c1.Mem S hs he (fun ts te => -8 * (-(δFun ts te ^ 2 / 4)) / ΔFun ts te) := by
              have hm := Quad2.mem_divF hS hhs hhe (Quad2.mem_smulInt (-8) hP) hΔ (by rw [hd1])
              rw [hd1] at hm
              exact Eq.mpr (congrArg (Quad2.Mem S hs he _) (by ext ts te; push_cast; ring)) hm
            have hu1 : (((ΔQ.smulInt 2).sub (Quad2.ofInt S 1)).mulF S hsI heI c1).Mem S hs he
                (fun ts te => oddRpDiagODECoeffHalfPole (ΔFun ts te) (δFun ts te) 1) :=
              Eq.mpr (congrArg (Quad2.Mem S hs he _)
                (by ext ts te; unfold oddRpDiagODECoeffHalfPole; ring))
                (Quad2.mem_mulF hS hhs hhe hu0 hc1)
            cases hd2 : (oddRpDiagODERHSQuad2 S hsI heI ΔQ twoC2 Quad2.zero PQ 2
                [c1, Quad2.ofInt S 1]).neg.divF S hsI heI
                ((ΔQ.mulF S hsI heI (ΔQ.add (Quad2.ofInt S 1))).smulInt 2) with
            | mk u2 ok2 =>
              rw [hd2] at hok; dsimp only at hok ⊢
              cases ok2
              · simp at hok
              · simp only [↓reduceIte] at hok ⊢
                let cSeq : ℝ → ℝ → ℕ → ℝ := fun ts te j =>
                  if j = 0 then 1 else -8 * (-(δFun ts te ^ 2 / 4)) / ΔFun ts te
                have hacc2 : ∀ i < 7, i < 2 →
                    (([c1, Quad2.ofInt S 1] : List Quad2).getD i Quad2.zero).Mem S hs he
                      (fun ts te => cSeq ts te (2 - 1 - i)) := by
                  intro i _ hi2
                  have : i = 0 ∨ i = 1 := by omega
                  rcases this with rfl | rfl
                  · simpa [cSeq] using hc1
                  · simpa [cSeq] using Quad2.mem_ofInt hS hs he 1
                have hrhs2 := oddRpDiagODERHSQuad2_mem_hp hS hhs hhe (by omega : 1 ≤ 2) hΔ hc2
                  hc4 hP hacc2
                have hpiv2 := Quad2.mem_smulInt 2
                  (Quad2.mem_mulF hS hhs hhe hΔ (Quad2.mem_add hΔ (Quad2.mem_ofInt hS hs he 1)))
                have hu2 : u2.Mem S hs he
                    (fun ts te => oddRpDiagODECoeffHalfPole (ΔFun ts te) (δFun ts te) 2) := by
                  have hm := Quad2.mem_divF hS hhs hhe (Quad2.mem_neg hrhs2) hpiv2 (by rw [hd2])
                  rw [hd2] at hm
                  exact Eq.mpr (congrArg (Quad2.Mem S hs he _) (by
                    ext ts te
                    unfold oddRpDiagODECoeffHalfPole oddRpDiagODERHS oddRpDiagODERHSFrom
                    simp only [Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte, cSeq]
                    push_cast; ring)) hm
                have h0 : ∀ i < ([u2, ((ΔQ.smulInt 2).sub (Quad2.ofInt S 1)).mulF S hsI heI c1,
                      (ΔQ.smulInt 2).sub (Quad2.ofInt S 1)] : List Quad2).length,
                    (([u2, ((ΔQ.smulInt 2).sub (Quad2.ofInt S 1)).mulF S hsI heI c1,
                      (ΔQ.smulInt 2).sub (Quad2.ofInt S 1)] : List Quad2).getD i Quad2.zero).Mem
                      S hs he (fun ts te =>
                        oddRpDiagODECoeffHalfPole (ΔFun ts te) (δFun ts te) (K' + 2 - K' - i)) := by
                  intro i hi
                  have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
                  rcases hi3 with rfl | rfl | rfl
                  · have : K' + 2 - K' - 0 = 2 := by omega
                    rw [this]; simpa using hu2
                  · have : K' + 2 - K' - 1 = 1 := by omega
                    rw [this]; simpa using hu1
                  · have : K' + 2 - K' - 2 = 0 := by omega
                    rw [this]; simpa using hu0
                have hres := oddRpDiagODECoeffsQuad2_go_halfPole_mem hS hhs hhe (K' + 2) hΔ hc2
                  hP K' (by omega) (by omega) _ (by simp) h0 hok
                intro k hk; exact hres.2 k (by omega)

end HalfPoleQuad2

/-! ## C. Pole-Cancelled Isolated `Quad2` Cell Checker & Master 2D-Rectangle Theorem -/

section HalfPoleIso

private theorem quad2_psd_hp {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hdet : 0 ≤ a * c - b ^ 2) (x y : ℝ) :
    0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · have hb : b = 0 := by nlinarith [sq_nonneg b]
    subst hb; nlinarith [sq_nonneg y]
  · have hmul : 0 ≤ a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) := by
      have hid : a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) =
          (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by ring
      rw [hid]; nlinarith [sq_nonneg (a * x + b * y), sq_nonneg y]
    exact nonneg_of_mul_nonneg_right hmul hpos

private theorem casimir3d_ge_cone_lo_hp {wStart p0N : ℤ} {Dw Dp : ℕ}
    (hDw : 0 < Dw) (hDp : 0 < Dp) (hp0 : 0 < p0N)
    (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    (Δ p : ℝ) (hp : (p0N : ℝ) / (Dp : ℝ) ≤ p) :
    2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ casimir3d Δ 0 := by
  have hDwR : (0 : ℝ) < (Dw : ℝ) := by exact_mod_cast hDw
  have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have h1 : 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 ≤ -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by
    exact_mod_cast hbound
  have h2' : 2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) / (Dp : ℝ)) ^ 2 ≤ -(9 / 4) := by
    have hpos : (0 : ℝ) < 4 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by positivity
    rw [← sub_nonpos]
    have heq : 2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) / (Dp : ℝ)) ^ 2 - (-(9 / 4)) =
        (8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 + 9 * (Dw : ℝ) * (Dp : ℝ) ^ 2) /
          (4 * (Dw : ℝ) * (Dp : ℝ) ^ 2) := by
      field_simp [hDwR.ne', hDpR.ne']; ring
    rw [heq]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
  have hw_nonpos : (wStart : ℝ) ≤ 0 := by
    have hp0R : (0 : ℝ) < (p0N : ℝ) := by exact_mod_cast hp0
    by_contra hpos; push Not at hpos
    have : (0 : ℝ) < 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 := by positivity
    have : -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 < 0 := by
      nlinarith [mul_pos hDwR (sq_pos_of_pos hDpR)]
    linarith
  have hsq : ((p0N : ℝ) / (Dp : ℝ)) ^ 2 ≤ p ^ 2 := by
    have h0 : 0 ≤ (p0N : ℝ) / (Dp : ℝ) := div_nonneg (by exact_mod_cast hp0.le) hDpR.le
    nlinarith
  have hmono : 2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤
      2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) / (Dp : ℝ)) ^ 2 :=
    mul_le_mul_of_nonpos_left hsq (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (div_nonpos_of_nonpos_of_nonneg hw_nonpos hDwR.le))
  have hmin : -(9 / 4 : ℝ) ≤ casimir3d Δ 0 := by
    unfold casimir3d; simp only [Nat.cast_zero]; nlinarith [sq_nonneg (Δ - 3 / 2)]
  linarith

private theorem exists_subgrid_idx_hp {lo hi x : ℝ} {n : ℕ} (hn : 0 < n)
    (h0 : lo ≤ x) (h1 : x ≤ hi) :
    ∃ i < n, lo + (i : ℝ) * (hi - lo) / (n : ℝ) ≤ x ∧
      x ≤ lo + ((i + 1 : ℕ) : ℝ) * (hi - lo) / (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  suffices ∀ k ≤ n, x ≤ lo + (k : ℝ) * (hi - lo) / (n : ℝ) → 0 < k →
      ∃ i < k, lo + (i : ℝ) * (hi - lo) / (n : ℝ) ≤ x ∧
        x ≤ lo + ((i + 1 : ℕ) : ℝ) * (hi - lo) / (n : ℝ) by
    refine this n le_rfl ?_ hn
    have : lo + (n : ℝ) * (hi - lo) / (n : ℝ) = hi := by field_simp [hnR.ne']; ring
    linarith
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ k ih =>
    intro hkn hx _
    by_cases hk0 : k = 0
    · subst hk0; exact ⟨0, Nat.zero_lt_one, by simpa using h0, hx⟩
    · by_cases hmid : x ≤ lo + (k : ℝ) * (hi - lo) / (n : ℝ)
      · obtain ⟨i, hik, ha, hb⟩ := ih (by omega) hmid (by omega)
        exact ⟨i, Nat.lt_succ_of_lt hik, ha, hb⟩
      · exact ⟨k, Nat.lt_succ_self k, le_of_not_ge hmid, hx⟩

/-- Single subgrid cell `Δ = 1/2` pole-cancelled isolated `2 × 2` PSD checker in `Quad2`.
Setting `poleEps = true` multiplies the isolated form by `2 * de - 1 > 0` (analytic down to
`de = 1/2`); setting `poleSig = true` multiplies by `2 * ds - 1 > 0` (analytic down to
`ds = 1/2`). -/
def checkIsoQuad2HalfPoleCell (S L M : ℕ) (sqrt2I : SInterval) (roots : List SInterval)
    (m11C3 m12C3 m22C3 : WPolyC3) (pPosQ2 pNegQ2 : WPolyQ2)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ)
    (csLo csHi ceLo ceHi : ℤ) (DrC : ℕ)
    (p0N : ℤ) (Dp Keps Ksig : ℕ) (poleEps poleSig : Bool) : Bool :=
  decide (0 < Dr) && decide (0 < DrC) && decide (0 < Dp) && decide (0 < p0N) &&
  decide (sLoN ≤ sHiN) && decide (eLoN ≤ eHiN) &&
  decide (csLo ≤ csHi) && decide (ceLo ≤ ceHi) &&
  decide (sLoN * (DrC : ℤ) ≤ csLo * (Dr : ℤ)) &&
  decide (csHi * (Dr : ℤ) ≤ sHiN * (DrC : ℤ)) &&
  decide (eLoN * (DrC : ℤ) ≤ ceLo * (Dr : ℤ)) &&
  decide (ceHi * (Dr : ℤ) ≤ eHiN * (DrC : ℤ)) &&
  decide (csHi < (DrC : ℤ)) &&
  decide (p0N * (DrC : ℤ) ≤ (ceLo + 2 * (Keps : ℤ) * (DrC : ℤ)) * (Dp : ℤ)) &&
  decide (p0N * (DrC : ℤ) ≤ (csLo + (Ksig : ℤ) * (DrC : ℤ)) * (Dp : ℤ)) &&
  match lnIsoBaseI S M roots with
  | (lnB, okLn) =>
    if !okLn then false
    else
      lnB.strict fun lnB =>
      (rectMidI S sLoN sHiN Dr).strict fun sMid =>
      (rectMidI S eLoN eHiN Dr).strict fun eMid =>
      (SInterval.ofRat S (sLoN + sHiN + eLoN + eHiN) (4 * Dr)).strict fun sigMid =>
      (rectMidI S csLo csHi DrC).strict fun sC =>
      (rectHalfI S csLo csHi DrC).strict fun hsC =>
      (rectMidI S ceLo ceHi DrC).strict fun eC =>
      (rectHalfI S ceLo ceHi DrC).strict fun heC =>
        let one := SInterval.ofInt S 1
        let half := one.divNat 2
        let z := SInterval.zero
        let dsQ : Quad2 := ⟨sC, one, z, z, z, z, z⟩
        let deQ : Quad2 := ⟨eC, z, one, z, z, z, z⟩
        let tsGlob : Quad2 := ⟨sC.sub sMid, one, z, z, z, z, z⟩
        let teGlob : Quad2 := ⟨eC.sub eMid, z, one, z, z, z, z⟩
        let tSigGlob : Quad2 := ⟨((sC.add eC).divNat 2).sub sigMid, half, half, z, z, z, z⟩
        dsQ.strict fun dsQ => deQ.strict fun deQ =>
        tsGlob.strict fun tsGlob => teGlob.strict fun teGlob => tSigGlob.strict fun tSigGlob =>
        (deQ.mulF S hsC heC (deQ.sub (Quad2.ofInt S 3))).strict fun cEpsQ =>
        (dsQ.mulF S hsC heC (dsQ.sub (Quad2.ofInt S 3))).strict fun cSigQ =>
        (deQ.sub dsQ).strict fun delQ =>
        (((delQ.mulF S hsC heC delQ).divNat 4).neg).strict fun PQ =>
        Quad2.strictList (Quad2.powListF S hsC heC cEpsQ (L / 2)) fun cPowsE =>
        Quad2.strictList (Quad2.powListF S hsC heC cSigQ (L / 2)) fun cPowsS =>
          let eRes := if poleEps then evenDiagODECoeffsQuad2HalfPole S hsC heC deQ cEpsQ Keps
            else evenDiagODECoeffsQuad2 S hsC heC deQ cEpsQ Quad2.zero 0 Keps
          let sRes := if poleSig then oddRpDiagODECoeffsQuad2HalfPole S hsC heC dsQ cSigQ PQ Ksig
            else oddRpDiagODECoeffsQuad2 S hsC heC dsQ cSigQ Quad2.zero PQ 0 Ksig
          match eRes, sRes, isoKappaQuad2 S M roots lnB csLo csHi ceLo ceHi DrC hsC heC with
          | (csE, okE), (csS, okS), (kapQ, okK) =>
            if !(okE && okS && okK) then false
            else
              Quad2.strictList csE fun csE => Quad2.strictList csS fun csS =>
              kapQ.strict fun kapQ =>
              ((SInterval.ofInt S 3).sub (sqrt2I.smulInt 2)).strict fun rhoI =>
              (rhoI.mulF S rhoI).strict fun rho2I =>
              SInterval.strictList (rho2I.powListF S Keps) fun rho2Pows =>
              SInterval.strictList (rhoI.powListF S Ksig) fun rhoPows =>
              (evalWPolyC3Quad2Head S L hsC heC tsGlob deQ cPowsE rho2Pows csE Keps
                m11C3).strict fun e11 =>
              (evalWPolyC3Quad2Head S L hsC heC tSigGlob deQ cPowsE rho2Pows csE Keps
                m12C3).strict fun e12 =>
              (evalWPolyC3Quad2Head S L hsC heC teGlob deQ cPowsE rho2Pows csE Keps
                m22C3).strict fun e22 =>
              (evalOddQ2Quad2Head S L hsC heC tsGlob teGlob dsQ cPowsS rhoPows csS
                Ksig pPosQ2 pNegQ2).strict fun sVal =>
              ((deQ.smulInt 2).sub (Quad2.ofInt S 1)).strict fun pEQ =>
              ((dsQ.smulInt 2).sub (Quad2.ofInt S 1)).strict fun pSQ =>
              (if poleSig then e11.mulF S hsC heC pSQ else e11).strict fun e11' =>
              (if poleSig then e12.mulF S hsC heC pSQ else e12).strict fun e12' =>
              (if poleSig then e22.mulF S hsC heC pSQ else e22).strict fun e22' =>
              (if poleEps then sVal.mulF S hsC heC pEQ else sVal).strict fun sVal' =>
              (e11'.add (sVal'.mulF S hsC heC kapQ)).strict fun a11 =>
              ((a11.mulF S hsC heC e22').sub (e12'.mulF S hsC heC e12')).strict fun detQ =>
                a11.isNonnegBern S hsC heC && e22'.isNonnegBern S hsC heC &&
                  detQ.isNonnegBern S hsC heC

/-- Uniform `nS × nE` subgrid wrapper for `checkIsoQuad2HalfPoleCell`. -/
def checkIsoQuad2HalfPoleSubGrid (S L M : ℕ) (sqrt2I : SInterval) (roots : List SInterval)
    (m11C3 m12C3 m22C3 : WPolyC3) (pPosQ2 pNegQ2 : WPolyQ2)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ)
    (p0N : ℤ) (Dp Keps Ksig nS nE : ℕ) (poleEps poleSig : Bool) : Bool :=
  decide (0 < nS) && decide (0 < nE) &&
  let DrC := Dr * nS * nE
  (List.range nS).all fun i =>
    let csLo := (sLoN * (nS : ℤ) + (i : ℤ) * (sHiN - sLoN)) * (nE : ℤ)
    let csHi := (sLoN * (nS : ℤ) + ((i + 1 : ℕ) : ℤ) * (sHiN - sLoN)) * (nE : ℤ)
    (List.range nE).all fun j =>
      let ceLo := (eLoN * (nE : ℤ) + (j : ℤ) * (eHiN - eLoN)) * (nS : ℤ)
      let ceHi := (eLoN * (nE : ℤ) + ((j + 1 : ℕ) : ℤ) * (eHiN - eLoN)) * (nS : ℤ)
      checkIsoQuad2HalfPoleCell S L M sqrt2I roots m11C3 m12C3 m22C3 pPosQ2 pNegQ2
        sLoN sHiN eLoN eHiN Dr csLo csHi ceLo ceHi DrC p0N Dp Keps Ksig poleEps poleSig

theorem checkIsoQuad2HalfPoleSubGrid_of_cells {S L M : ℕ} {sqrt2I : SInterval}
    {roots : List SInterval} {m11C3 m12C3 m22C3 : WPolyC3} {pPosQ2 pNegQ2 : WPolyQ2}
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} {p0N : ℤ} {Dp Keps Ksig nS nE : ℕ}
    {poleEps poleSig : Bool}
    (hnS : 0 < nS) (hnE : 0 < nE)
    (hcells : ∀ i < nS, ∀ j < nE,
      checkIsoQuad2HalfPoleCell S L M sqrt2I roots m11C3 m12C3 m22C3 pPosQ2 pNegQ2
        sLoN sHiN eLoN eHiN Dr
        ((sLoN * (nS : ℤ) + (i : ℤ) * (sHiN - sLoN)) * (nE : ℤ))
        ((sLoN * (nS : ℤ) + ((i + 1 : ℕ) : ℤ) * (sHiN - sLoN)) * (nE : ℤ))
        ((eLoN * (nE : ℤ) + (j : ℤ) * (eHiN - eLoN)) * (nS : ℤ))
        ((eLoN * (nE : ℤ) + ((j + 1 : ℕ) : ℤ) * (eHiN - eLoN)) * (nS : ℤ))
        (Dr * nS * nE) p0N Dp Keps Ksig poleEps poleSig = true) :
    checkIsoQuad2HalfPoleSubGrid S L M sqrt2I roots m11C3 m12C3 m22C3 pPosQ2 pNegQ2
      sLoN sHiN eLoN eHiN Dr p0N Dp Keps Ksig nS nE poleEps poleSig = true := by
  unfold checkIsoQuad2HalfPoleSubGrid
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  exact ⟨⟨hnS, hnE⟩, hcells⟩

/-- **Soundness of `checkIsoQuad2HalfPoleCell`:** every isolated `(ε, σ)` quadratic form on a
certified pole-cancelled `Quad2` subgrid cell (even touching `de = 1/2` or `ds = 1/2`) is
nonnegative. -/
theorem isoQuad2HalfPoleCell_nonneg.{u, v} {S L M : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {roots : List SInterval} (hroots : checkDyadicRoots S M sqrt2I roots = true)
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {m11C3 m12C3 m22C3 : WPolyC3} {pPosQ2 pNegQ2 : WPolyQ2}
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr)
    {csLo csHi ceLo ceHi : ℤ} {DrC : ℕ} (hDrC : 0 < DrC)
    {wStart p0N : ℤ} {Dw Dp Keps Ksig : ℕ} {poleEps poleSig : Bool}
    (hDw : 0 < Dw) (hDp : 0 < Dp) (hp0 : 0 < p0N)
    (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    (hcell : checkIsoQuad2HalfPoleCell S L M sqrt2I roots m11C3 m12C3 m22C3 pPosQ2 pNegQ2
      sLoN sHiN eLoN eHiN Dr csLo csHi ceLo ceHi DrC p0N Dp Keps Ksig poleEps poleSig = true)
    {ds de : ℝ}
    (hcs0 : (csLo : ℝ) / (DrC : ℝ) ≤ ds) (hcs1 : ds ≤ (csHi : ℝ) / (DrC : ℝ))
    (hce0 : (ceLo : ℝ) / (DrC : ℝ) ≤ de) (hce1 : de ≤ (ceHi : ℝ) / (DrC : ℝ))
    {f11 f12 f22 : ℝ → ℝ → ℝ → ℝ}
    (hm11 : WPolyC3Encloses S L (((sHiN - sLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)) m11C3 f11)
    (hm12 : WPolyC3Encloses S L
      (((sHiN - sLoN + (eHiN - eLoN) : ℤ) : ℝ) / ((4 * Dr : ℕ) : ℝ)) m12C3 f12)
    (hm22 : WPolyC3Encloses S L (((eHiN - eLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)) m22C3 f22)
    (hquad : ∀ C p x y,
      (Dα : ℝ) * evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y =
        f11 (ds - ((sLoN + sHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)) C p * x ^ 2 +
        2 * f12 ((ds + de) / 2 - ((sLoN + sHiN + eLoN + eHiN : ℤ) : ℝ) / ((4 * Dr : ℕ) : ℝ))
          C p * x * y +
        f22 (de - ((eLoN + eHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)) C p * y ^ 2)
    (hPos : WPolyQ2Encloses S L (((sHiN - sLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ))
      (((eHiN - eLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)) pPosQ2
      (fun ts te C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList)
        (((sLoN + sHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ) + ts)
        (((eLoN + eHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ) + te) C 1 p))
    (hNeg : WPolyQ2Encloses S L (((sHiN - sLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ))
      (((eHiN - eLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)) pNegQ2
      (fun ts te C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList)
        (((sLoN + sHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ) + ts)
        (((eLoN + eHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ) + te) C (-1) p))
    (hconeE : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      ∀ x y : ℝ, 0 ≤ evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y)
    (hconeO : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p ∧
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p)
    (Sol : MixedCorrelator3DSolutionODE.{u, v} L hL ds de) (x y : ℝ) :
    0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) (Sol.epsBlock.vec x y) +
      x ^ 2 * mixedPairL (mixedVecOfIntList L Dα αList) Sol.sigBlock.vec := by
  set α := mixedVecOfIntList L Dα αList
  have hde_gt : (1 : ℝ) / 2 < de := by
    rcases Sol.epsBlock.hunit with ⟨_, h⟩ | ⟨h2, _, _⟩
    · exact h
    · omega
  have hds_gt : (1 : ℝ) / 2 < ds := by
    rcases Sol.sigBlock.hunit with ⟨_, h⟩ | ⟨h1, _⟩
    · exact h
    · omega
  have hDr2 : 0 < 2 * Dr := by omega
  have hDr4 : 0 < 4 * Dr := by omega
  have hDrC2 : 0 < 2 * DrC := by omega
  have hDrR : (0 : ℝ) < (Dr : ℝ) := by exact_mod_cast hDr
  have hDrCR : (0 : ℝ) < (DrC : ℝ) := by exact_mod_cast hDrC
  have hDwR : (0 : ℝ) < (Dw : ℝ) := by exact_mod_cast hDw
  have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hDα_pos : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  unfold checkIsoQuad2HalfPoleCell at hcell
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell
  rcases hcell with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hsle⟩, hele⟩, hcsle⟩, hcele⟩,
    hsubS0⟩, hsubS1⟩, hsubE0⟩, hsubE1⟩, hs_lt⟩, hcutE⟩, hcutS⟩, hrest⟩
  cases hln : lnIsoBaseI S M roots with
  | mk lnB okLn =>
    rw [hln] at hrest
    cases okLn
    · simp at hrest
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        SInterval.strict_eq, SInterval.strictList_eq, Quad2.strict_eq, Quad2.strictList_eq] at hrest
      have hlnM : lnB.Mem S (Real.log isoBase) := by
        have hm := lnIsoBaseI_mem hS h2 hroots (by rw [hln])
        rwa [hln] at hm
      set s0 : ℝ := ((sLoN + sHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
      set hsG : ℝ := ((sHiN - sLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
      set e0 : ℝ := ((eLoN + eHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
      set heG : ℝ := ((eHiN - eLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
      set σ0 : ℝ := ((sLoN + sHiN + eLoN + eHiN : ℤ) : ℝ) / ((4 * Dr : ℕ) : ℝ)
      set hσG : ℝ := ((sHiN - sLoN + (eHiN - eLoN) : ℤ) : ℝ) / ((4 * Dr : ℕ) : ℝ)
      set s0C : ℝ := ((csLo + csHi : ℤ) : ℝ) / ((2 * DrC : ℕ) : ℝ)
      set hsC_R : ℝ := ((csHi - csLo : ℤ) : ℝ) / ((2 * DrC : ℕ) : ℝ)
      set e0C : ℝ := ((ceLo + ceHi : ℤ) : ℝ) / ((2 * DrC : ℕ) : ℝ)
      set heC_R : ℝ := ((ceHi - ceLo : ℤ) : ℝ) / ((2 * DrC : ℕ) : ℝ)
      have hhsC_nn : 0 ≤ hsC_R := div_nonneg (by exact_mod_cast (by omega : 0 ≤ csHi - csLo))
        (by positivity)
      have hheC_nn : 0 ≤ heC_R := div_nonneg (by exact_mod_cast (by omega : 0 ≤ ceHi - ceLo))
        (by positivity)
      set sMid := rectMidI S sLoN sHiN Dr
      set eMid := rectMidI S eLoN eHiN Dr
      set sigMid := SInterval.ofRat S (sLoN + sHiN + eLoN + eHiN) (4 * Dr)
      set sC := rectMidI S csLo csHi DrC
      set hsC := rectHalfI S csLo csHi DrC
      set eC := rectMidI S ceLo ceHi DrC
      set heC := rectHalfI S ceLo ceHi DrC
      have hsMidM : sMid.Mem S s0 := SInterval.mem_ofRat hS _ hDr2
      have heMidM : eMid.Mem S e0 := SInterval.mem_ofRat hS _ hDr2
      have hsigMidM : sigMid.Mem S σ0 := SInterval.mem_ofRat hS _ hDr4
      have hsCM : sC.Mem S s0C := SInterval.mem_ofRat hS _ hDrC2
      have hhsCM : hsC.Mem S hsC_R := SInterval.mem_ofRat hS _ hDrC2
      have heCM : eC.Mem S e0C := SInterval.mem_ofRat hS _ hDrC2
      have hheCM : heC.Mem S heC_R := SInterval.mem_ofRat hS _ hDrC2
      set dsQ : Quad2 := ⟨sC, SInterval.ofInt S 1, SInterval.zero, SInterval.zero,
        SInterval.zero, SInterval.zero, SInterval.zero⟩
      set deQ : Quad2 := ⟨eC, SInterval.zero, SInterval.ofInt S 1, SInterval.zero,
        SInterval.zero, SInterval.zero, SInterval.zero⟩
      set tsGlob : Quad2 := ⟨sC.sub sMid, SInterval.ofInt S 1, SInterval.zero, SInterval.zero,
        SInterval.zero, SInterval.zero, SInterval.zero⟩
      set teGlob : Quad2 := ⟨eC.sub eMid, SInterval.zero, SInterval.ofInt S 1, SInterval.zero,
        SInterval.zero, SInterval.zero, SInterval.zero⟩
      set tSigGlob : Quad2 := ⟨((sC.add eC).divNat 2).sub sigMid,
        (SInterval.ofInt S 1).divNat 2, (SInterval.ofInt S 1).divNat 2,
        SInterval.zero, SInterval.zero, SInterval.zero, SInterval.zero⟩
      have h1M : (SInterval.ofInt S 1).Mem S (1 : ℝ) := by simpa using SInterval.mem_ofInt hS 1
      have hdsQ : dsQ.Mem S hsC_R heC_R (fun ts _ => s0C + ts) :=
        ⟨s0C, 1, 0, 0, 0, 0, hsCM, h1M, SInterval.mem_zero S,
          SInterval.mem_zero S, SInterval.mem_zero S, SInterval.mem_zero S,
          fun ts te _ _ _ _ => by convert SInterval.mem_zero S using 1; ring⟩
      have hdeQ : deQ.Mem S hsC_R heC_R (fun _ te => e0C + te) :=
        ⟨e0C, 0, 1, 0, 0, 0, heCM, SInterval.mem_zero S, h1M,
          SInterval.mem_zero S, SInterval.mem_zero S, SInterval.mem_zero S,
          fun ts te _ _ _ _ => by convert SInterval.mem_zero S using 1; ring⟩
      have htsGlob : tsGlob.Mem S hsC_R heC_R (fun ts _ => (s0C + ts) - s0) :=
        ⟨s0C - s0, 1, 0, 0, 0, 0, SInterval.mem_sub hsCM hsMidM, h1M,
          SInterval.mem_zero S, SInterval.mem_zero S, SInterval.mem_zero S, SInterval.mem_zero S,
          fun ts te _ _ _ _ => by convert SInterval.mem_zero S using 1; ring⟩
      have hteGlob : teGlob.Mem S hsC_R heC_R (fun _ te => (e0C + te) - e0) :=
        ⟨e0C - e0, 0, 1, 0, 0, 0, SInterval.mem_sub heCM heMidM, SInterval.mem_zero S,
          h1M, SInterval.mem_zero S, SInterval.mem_zero S, SInterval.mem_zero S,
          fun ts te _ _ _ _ => by convert SInterval.mem_zero S using 1; ring⟩
      have hhalfM : ((SInterval.ofInt S 1).divNat 2).Mem S (1 / 2 : ℝ) := by
        simpa using SInterval.mem_divNat hS h1M (by decide : 0 < 2)
      have havgM : ((sC.add eC).divNat 2).Mem S ((s0C + e0C) / 2) := by
        simpa using SInterval.mem_divNat hS (SInterval.mem_add hsCM heCM) (by decide : 0 < 2)
      have htSigGlob : tSigGlob.Mem S hsC_R heC_R
          (fun ts te => ((s0C + ts) + (e0C + te)) / 2 - σ0) :=
        ⟨(s0C + e0C) / 2 - σ0, 1 / 2, 1 / 2, 0, 0, 0,
          SInterval.mem_sub havgM hsigMidM,
          hhalfM, hhalfM, SInterval.mem_zero S, SInterval.mem_zero S, SInterval.mem_zero S,
          fun ts te _ _ _ _ => by convert SInterval.mem_zero S using 1; ring⟩
      set cEpsQ := deQ.mulF S hsC heC (deQ.sub (Quad2.ofInt S 3))
      set cSigQ := dsQ.mulF S hsC heC (dsQ.sub (Quad2.ofInt S 3))
      set delQ := deQ.sub dsQ
      set PQ := ((delQ.mulF S hsC heC delQ).divNat 4).neg
      have hcEpsQ : cEpsQ.Mem S hsC_R heC_R (fun _ te => casimir3d (e0C + te) 0) :=
        Eq.mpr (congrArg (Quad2.Mem S hsC_R heC_R _)
          (by ext ts te; unfold casimir3d; simp only [Nat.cast_zero]; push_cast; ring))
          (Quad2.mem_mulF hS hhsCM hheCM hdeQ
            (Quad2.mem_sub hdeQ (Quad2.mem_ofInt hS hsC_R heC_R 3)))
      have hcSigQ : cSigQ.Mem S hsC_R heC_R (fun ts _ => casimir3d (s0C + ts) 0) :=
        Eq.mpr (congrArg (Quad2.Mem S hsC_R heC_R _)
          (by ext ts te; unfold casimir3d; simp only [Nat.cast_zero]; push_cast; ring))
          (Quad2.mem_mulF hS hhsCM hheCM hdsQ
            (Quad2.mem_sub hdsQ (Quad2.mem_ofInt hS hsC_R heC_R 3)))
      have hPQ : PQ.Mem S hsC_R heC_R (fun ts te => -(((e0C + te) - (s0C + ts)) ^ 2 / 4)) := by
        have hdel := Quad2.mem_sub hdeQ hdsQ
        have hm := Quad2.mem_neg (Quad2.mem_divNat hS
          (Quad2.mem_mulF hS hhsCM hheCM hdel hdel) (by decide : 0 < 4))
        exact Eq.mpr (congrArg (Quad2.Mem S hsC_R heC_R _) (by ext ts te; push_cast; ring)) hm
      have hc2E : cEpsQ.Mem S hsC_R heC_R (fun _ te => 2 * diagODEC2 (e0C + te) 0) :=
        Eq.mpr (congrArg (Quad2.Mem S hsC_R heC_R _)
          (by ext ts te; unfold diagODEC2 casimir3d; simp; ring)) hcEpsQ
      have hc2S : cSigQ.Mem S hsC_R heC_R (fun ts _ => 2 * diagODEC2 (s0C + ts) 0) :=
        Eq.mpr (congrArg (Quad2.Mem S hsC_R heC_R _)
          (by ext ts te; unfold diagODEC2 casimir3d; simp; ring)) hcSigQ
      have hc4E : Quad2.zero.Mem S hsC_R heC_R (fun _ te => diagODEC4 (e0C + te) 0) :=
        Eq.mpr (congrArg (Quad2.Mem S hsC_R heC_R _) (by ext ts te; unfold diagODEC4; simp))
          (Quad2.mem_zero S hsC_R heC_R)
      have hc4S : Quad2.zero.Mem S hsC_R heC_R (fun ts _ => diagODEC4 (s0C + ts) 0) :=
        Eq.mpr (congrArg (Quad2.Mem S hsC_R heC_R _) (by ext ts te; unfold diagODEC4; simp))
          (Quad2.mem_zero S hsC_R heC_R)
      cases hEode : (if poleEps then evenDiagODECoeffsQuad2HalfPole S hsC heC deQ cEpsQ Keps
          else evenDiagODECoeffsQuad2 S hsC heC deQ cEpsQ Quad2.zero 0 Keps) with
      | mk csE okE =>
        cases hSode : (if poleSig then oddRpDiagODECoeffsQuad2HalfPole S hsC heC dsQ cSigQ PQ Ksig
            else oddRpDiagODECoeffsQuad2 S hsC heC dsQ cSigQ Quad2.zero PQ 0 Ksig) with
        | mk csS okS =>
          cases hKap : isoKappaQuad2 S M roots lnB csLo csHi ceLo ceHi DrC hsC heC with
          | mk kapQ okK =>
            rw [hEode, hSode, hKap] at hrest
            cases okE <;> cases okS <;> cases okK <;>
              simp only [Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true,
                ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true] at hrest
            rcases hrest with ⟨⟨ha11_ok, he22_ok⟩, hdet_ok⟩
            let cEfn : ℝ → ℕ → ℝ := fun d k =>
              if poleEps then evenDiagODECoeffHalfPole d k else evenDiagODECoeff d 0 k
            let cSfn : ℝ → ℝ → ℕ → ℝ := fun d δ k =>
              if poleSig then oddRpDiagODECoeffHalfPole d δ k else oddRpDiagODECoeff d 0 δ k
            have hcsE_mem : ∀ k < Keps, (csE.getD k Quad2.zero).Mem S hsC_R heC_R
                (fun _ te => cEfn (e0C + te) k) := by
              cases hpE : poleEps
              · rw [hpE] at hEode; simp only [Bool.false_eq_true, ↓reduceIte] at hEode
                have hm := evenDiagODECoeffsQuad2_mem hS hhsCM hheCM 0 Keps hdeQ hc2E hc4E
                  (by rw [hEode])
                rw [hEode] at hm
                intro k hk; simp only [cEfn, hpE, Bool.false_eq_true, ↓reduceIte]; exact hm k hk
              · rw [hpE] at hEode; simp only [↓reduceIte] at hEode
                have hm := evenDiagODECoeffsQuad2HalfPole_mem hS hhsCM hheCM Keps hdeQ hc2E
                  (by rw [hEode])
                rw [hEode] at hm
                intro k hk; simp only [cEfn, hpE, ↓reduceIte]; exact hm k hk
            have hcsS_mem : ∀ k < Ksig, (csS.getD k Quad2.zero).Mem S hsC_R heC_R
                (fun ts te => cSfn (s0C + ts) ((e0C + te) - (s0C + ts)) k) := by
              cases hpS : poleSig
              · rw [hpS] at hSode; simp only [Bool.false_eq_true, ↓reduceIte] at hSode
                have hm := oddRpDiagODECoeffsQuad2_mem hS hhsCM hheCM 0 Ksig hdsQ hc2S hc4S hPQ
                  (by rw [hSode])
                rw [hSode] at hm
                intro k hk; simp only [cSfn, hpS, Bool.false_eq_true, ↓reduceIte]; exact hm k hk
              · rw [hpS] at hSode; simp only [↓reduceIte] at hSode
                have hm := oddRpDiagODECoeffsQuad2HalfPole_mem hS hhsCM hheCM Ksig hdsQ hc2S hPQ
                  (by rw [hSode])
                rw [hSode] at hm
                intro k hk; simp only [cSfn, hpS, ↓reduceIte]; exact hm k hk
            have hkap_mem : kapQ.Mem S hsC_R heC_R
                (fun ts te => (4 * rhoCoord (1 / 2)) ^ ((s0C + ts) - (e0C + te))) := by
              have hm := isoKappaQuad2_mem hS h2 hroots hlnM hDrC hhsCM hheCM (by rw [hKap])
              rw [hKap] at hm; exact hm
            have hrhoM : ((SInterval.ofInt S 3).sub (sqrt2I.smulInt 2)).Mem S
                (rhoCoord (1 / 2)) := by
              rw [rhoCoord_half_eq]
              simpa using SInterval.mem_sub (SInterval.mem_ofInt hS 3) (SInterval.mem_smulInt 2 h2)
            have hrho2M : (((SInterval.ofInt S 3).sub (sqrt2I.smulInt 2)).mulF S
                ((SInterval.ofInt S 3).sub (sqrt2I.smulInt 2))).Mem S (rhoCoord (1 / 2) ^ 2) := by
              have hm := SInterval.mem_mulF hS hrhoM hrhoM; convert hm using 1; ring
            have hrho2P := SInterval.powListF_spec hS hrho2M Keps
            have hrhoP := SInterval.powListF_spec hS hrhoM Ksig
            have hcPowsE := Quad2.powListF_spec hS hhsCM hheCM hcEpsQ (L / 2)
            have hcPowsS := Quad2.powListF_spec hS hhsCM hheCM hcSigQ (L / 2)
            have hsubS_lo : (sLoN : ℝ) / (Dr : ℝ) ≤ (csLo : ℝ) / (DrC : ℝ) := by
              rw [div_le_div_iff₀ hDrR hDrCR]; exact_mod_cast hsubS0
            have hsubS_hi : (csHi : ℝ) / (DrC : ℝ) ≤ (sHiN : ℝ) / (Dr : ℝ) := by
              rw [div_le_div_iff₀ hDrCR hDrR]; exact_mod_cast hsubS1
            have hsubE_lo : (eLoN : ℝ) / (Dr : ℝ) ≤ (ceLo : ℝ) / (DrC : ℝ) := by
              rw [div_le_div_iff₀ hDrR hDrCR]; exact_mod_cast hsubE0
            have hsubE_hi : (ceHi : ℝ) / (DrC : ℝ) ≤ (eHiN : ℝ) / (Dr : ℝ) := by
              rw [div_le_div_iff₀ hDrCR hDrR]; exact_mod_cast hsubE1
            have hs_lo_eq : s0 - hsG = (sLoN : ℝ) / (Dr : ℝ) := by
              simp only [s0, hsG, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
              field_simp [hDrR.ne']; ring
            have hs_hi_eq : s0 + hsG = (sHiN : ℝ) / (Dr : ℝ) := by
              simp only [s0, hsG, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
              field_simp [hDrR.ne']; ring
            have he_lo_eq : e0 - heG = (eLoN : ℝ) / (Dr : ℝ) := by
              simp only [e0, heG, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
              field_simp [hDrR.ne']; ring
            have he_hi_eq : e0 + heG = (eHiN : ℝ) / (Dr : ℝ) := by
              simp only [e0, heG, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
              field_simp [hDrR.ne']; ring
            have hcs_lo_eq : s0C - hsC_R = (csLo : ℝ) / (DrC : ℝ) := by
              simp only [s0C, hsC_R, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
              field_simp [hDrCR.ne']; ring
            have hcs_hi_eq : s0C + hsC_R = (csHi : ℝ) / (DrC : ℝ) := by
              simp only [s0C, hsC_R, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
              field_simp [hDrCR.ne']; ring
            have hce_lo_eq : e0C - heC_R = (ceLo : ℝ) / (DrC : ℝ) := by
              simp only [e0C, heC_R, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
              field_simp [hDrCR.ne']; ring
            have hce_hi_eq : e0C + heC_R = (ceHi : ℝ) / (DrC : ℝ) := by
              simp only [e0C, heC_R, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
              field_simp [hDrCR.ne']; ring
            have hts_bd : ∀ ts te, -hsC_R ≤ ts → ts ≤ hsC_R → -heC_R ≤ te → te ≤ heC_R →
                -hsG ≤ (s0C + ts) - s0 ∧ (s0C + ts) - s0 ≤ hsG := fun ts _ h1 h2 _ _ => by
              constructor <;> linarith
            have hte_bd : ∀ ts te, -hsC_R ≤ ts → ts ≤ hsC_R → -heC_R ≤ te → te ≤ heC_R →
                -heG ≤ (e0C + te) - e0 ∧ (e0C + te) - e0 ≤ heG := fun _ te _ _ h1 h2 => by
              constructor <;> linarith
            have htSig_bd : ∀ ts te, -hsC_R ≤ ts → ts ≤ hsC_R → -heC_R ≤ te → te ≤ heC_R →
                -hσG ≤ ((s0C + ts) + (e0C + te)) / 2 - σ0 ∧
                  ((s0C + ts) + (e0C + te)) / 2 - σ0 ≤ hσG := by
              intro ts te h1 h2 h3 h4
              have hσ_lo : σ0 - hσG = ((sLoN : ℝ) / (Dr : ℝ) + (eLoN : ℝ) / (Dr : ℝ)) / 2 := by
                simp only [σ0, hσG, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
                field_simp [hDrR.ne']; ring
              have hσ_hi : σ0 + hσG = ((sHiN : ℝ) / (Dr : ℝ) + (eHiN : ℝ) / (Dr : ℝ)) / 2 := by
                simp only [σ0, hσG, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
                field_simp [hDrR.ne']; ring
              constructor <;> linarith
            have he11M := evalWPolyC3Quad2Head_mem hS hhsCM hheCM htsGlob hdeQ hts_bd hcPowsE.2
              hrho2P.2 (by omega) hcsE_mem hm11
            have he12M := evalWPolyC3Quad2Head_mem hS hhsCM hheCM htSigGlob hdeQ htSig_bd hcPowsE.2
              hrho2P.2 (by omega) hcsE_mem hm12
            have he22M := evalWPolyC3Quad2Head_mem hS hhsCM hheCM hteGlob hdeQ hte_bd hcPowsE.2
              hrho2P.2 (by omega) hcsE_mem hm22
            have hsValM := evalOddQ2Quad2Head_mem hS hhsCM hheCM htsGlob hteGlob hdsQ
              hts_bd hte_bd hcPowsS.2 hrhoP.2 (by omega) hcsS_mem hPos hNeg
            have hpEQ : ((deQ.smulInt 2).sub (Quad2.ofInt S 1)).Mem S hsC_R heC_R
                (fun _ te => 2 * (e0C + te) - 1) :=
              Eq.mpr (congrArg (Quad2.Mem S hsC_R heC_R _) (by ext ts te; push_cast; ring))
                (Quad2.mem_sub (Quad2.mem_smulInt 2 hdeQ) (Quad2.mem_ofInt hS hsC_R heC_R 1))
            have hpSQ : ((dsQ.smulInt 2).sub (Quad2.ofInt S 1)).Mem S hsC_R heC_R
                (fun ts _ => 2 * (s0C + ts) - 1) :=
              Eq.mpr (congrArg (Quad2.Mem S hsC_R heC_R _) (by ext ts te; push_cast; ring))
                (Quad2.mem_sub (Quad2.mem_smulInt 2 hdsQ) (Quad2.mem_ofInt hS hsC_R heC_R 1))
            let pEfn : ℝ → ℝ := fun d => if poleEps then 2 * d - 1 else 1
            let pSfn : ℝ → ℝ := fun d => if poleSig then 2 * d - 1 else 1
            have he11M' : (if poleSig then
                (evalWPolyC3Quad2Head S L hsC heC tsGlob deQ
                  (Quad2.powListF S hsC heC cEpsQ (L / 2))
                  ((((SInterval.ofInt S 3).sub (sqrt2I.smulInt 2)).mulF S
                    ((SInterval.ofInt S 3).sub (sqrt2I.smulInt 2))).powListF S Keps)
                  csE Keps m11C3).mulF S hsC heC ((dsQ.smulInt 2).sub (Quad2.ofInt S 1))
                else evalWPolyC3Quad2Head S L hsC heC tsGlob deQ
                  (Quad2.powListF S hsC heC cEpsQ (L / 2))
                  ((((SInterval.ofInt S 3).sub (sqrt2I.smulInt 2)).mulF S
                    ((SInterval.ofInt S 3).sub (sqrt2I.smulInt 2))).powListF S Keps)
                  csE Keps m11C3).Mem S hsC_R heC_R
                (fun ts te => (∑ j ∈ Finset.range Keps, cEfn (e0C + te) j *
                  (rhoCoord (1 / 2) ^ 2) ^ j *
                  f11 ((s0C + ts) - s0) (casimir3d (e0C + te) 0) ((e0C + te) + 2 * (j : ℝ))) *
                  pSfn (s0C + ts)) := by
              cases hpS : poleSig
              · simp only [pSfn, hpS, Bool.false_eq_true, ↓reduceIte, mul_one]; exact he11M
              · simp only [pSfn, hpS, ↓reduceIte]; exact Quad2.mem_mulF hS hhsCM hheCM he11M hpSQ
            have he12M' : (if poleSig then
                (evalWPolyC3Quad2Head S L hsC heC tSigGlob deQ
                  (Quad2.powListF S hsC heC cEpsQ (L / 2))
                  ((((SInterval.ofInt S 3).sub (sqrt2I.smulInt 2)).mulF S
                    ((SInterval.ofInt S 3).sub (sqrt2I.smulInt 2))).powListF S Keps)
                  csE Keps m12C3).mulF S hsC heC ((dsQ.smulInt 2).sub (Quad2.ofInt S 1))
                else evalWPolyC3Quad2Head S L hsC heC tSigGlob deQ
                  (Quad2.powListF S hsC heC cEpsQ (L / 2))
                  ((((SInterval.ofInt S 3).sub (sqrt2I.smulInt 2)).mulF S
                    ((SInterval.ofInt S 3).sub (sqrt2I.smulInt 2))).powListF S Keps)
                  csE Keps m12C3).Mem S hsC_R heC_R
                (fun ts te => (∑ j ∈ Finset.range Keps, cEfn (e0C + te) j *
                  (rhoCoord (1 / 2) ^ 2) ^ j *
                  f12 (((s0C + ts) + (e0C + te)) / 2 - σ0) (casimir3d (e0C + te) 0)
                    ((e0C + te) + 2 * (j : ℝ))) * pSfn (s0C + ts)) := by
              cases hpS : poleSig
              · simp only [pSfn, hpS, Bool.false_eq_true, ↓reduceIte, mul_one]; exact he12M
              · simp only [pSfn, hpS, ↓reduceIte]; exact Quad2.mem_mulF hS hhsCM hheCM he12M hpSQ
            have he22M' : (if poleSig then
                (evalWPolyC3Quad2Head S L hsC heC teGlob deQ
                  (Quad2.powListF S hsC heC cEpsQ (L / 2))
                  ((((SInterval.ofInt S 3).sub (sqrt2I.smulInt 2)).mulF S
                    ((SInterval.ofInt S 3).sub (sqrt2I.smulInt 2))).powListF S Keps)
                  csE Keps m22C3).mulF S hsC heC ((dsQ.smulInt 2).sub (Quad2.ofInt S 1))
                else evalWPolyC3Quad2Head S L hsC heC teGlob deQ
                  (Quad2.powListF S hsC heC cEpsQ (L / 2))
                  ((((SInterval.ofInt S 3).sub (sqrt2I.smulInt 2)).mulF S
                    ((SInterval.ofInt S 3).sub (sqrt2I.smulInt 2))).powListF S Keps)
                  csE Keps m22C3).Mem S hsC_R heC_R
                (fun ts te => (∑ j ∈ Finset.range Keps, cEfn (e0C + te) j *
                  (rhoCoord (1 / 2) ^ 2) ^ j *
                  f22 ((e0C + te) - e0) (casimir3d (e0C + te) 0) ((e0C + te) + 2 * (j : ℝ))) *
                  pSfn (s0C + ts)) := by
              cases hpS : poleSig
              · simp only [pSfn, hpS, Bool.false_eq_true, ↓reduceIte, mul_one]; exact he22M
              · simp only [pSfn, hpS, ↓reduceIte]; exact Quad2.mem_mulF hS hhsCM hheCM he22M hpSQ
            have hsValM' : (if poleEps then
                (evalOddQ2Quad2Head S L hsC heC tsGlob teGlob dsQ
                  (Quad2.powListF S hsC heC cSigQ (L / 2))
                  (((SInterval.ofInt S 3).sub (sqrt2I.smulInt 2)).powListF S Ksig)
                  csS Ksig pPosQ2 pNegQ2).mulF S hsC heC ((deQ.smulInt 2).sub (Quad2.ofInt S 1))
                else evalOddQ2Quad2Head S L hsC heC tsGlob teGlob dsQ
                  (Quad2.powListF S hsC heC cSigQ (L / 2))
                  (((SInterval.ofInt S 3).sub (sqrt2I.smulInt 2)).powListF S Ksig)
                  csS Ksig pPosQ2 pNegQ2).Mem S hsC_R heC_R
                (fun ts te => (∑ j ∈ Finset.range Ksig,
                  cSfn (s0C + ts) ((e0C + te) - (s0C + ts)) j * rhoCoord (1 / 2) ^ j *
                    (if j % 2 = 0 then
                      (Dα : ℝ) * oddPsiL hL α (s0 + ((s0C + ts) - s0)) (e0 + ((e0C + te) - e0))
                        (casimir3d (s0C + ts) 0) 1 ((s0C + ts) + (j : ℝ))
                     else
                      (Dα : ℝ) * oddPsiL hL α (s0 + ((s0C + ts) - s0)) (e0 + ((e0C + te) - e0))
                        (casimir3d (s0C + ts) 0) (-1) ((s0C + ts) + (j : ℝ)))) *
                  pEfn (e0C + te)) := by
              cases hpE : poleEps
              · simp only [pEfn, hpE, Bool.false_eq_true, ↓reduceIte, mul_one]; exact hsValM
              · simp only [pEfn, hpE, ↓reduceIte]; exact Quad2.mem_mulF hS hhsCM hheCM hsValM hpEQ
            have ha11M := Quad2.mem_add he11M' (Quad2.mem_mulF hS hhsCM hheCM hsValM' hkap_mem)
            have hdetM := Quad2.mem_sub (Quad2.mem_mulF hS hhsCM hheCM ha11M he22M')
              (Quad2.mem_mulF hS hhsCM hheCM he12M' he12M')
            set ts0 : ℝ := ds - s0C
            set te0 : ℝ := de - e0C
            have hts0_lo : -hsC_R ≤ ts0 := by linarith
            have hts0_hi : ts0 ≤ hsC_R := by linarith
            have hte0_lo : -heC_R ≤ te0 := by linarith
            have hte0_hi : te0 ≤ heC_R := by linarith
            have ha11_nn := Quad2.nonneg_of_isNonnegBern hS hhsCM hheCM hhsC_nn hheC_nn
              ha11M ha11_ok hts0_lo hts0_hi hte0_lo hte0_hi
            have he22_nn := Quad2.nonneg_of_isNonnegBern hS hhsCM hheCM hhsC_nn hheC_nn
              he22M' he22_ok hts0_lo hts0_hi hte0_lo hte0_hi
            have hdet_nn := Quad2.nonneg_of_isNonnegBern hS hhsCM hheCM hhsC_nn hheC_nn
              hdetM hdet_ok hts0_lo hts0_hi hte0_lo hte0_hi
            have hs0_add : s0C + ts0 = ds := by ring
            have he0_add : e0C + te0 = de := by ring
            have hpsd := quad2_psd_hp ha11_nn he22_nn
              (by convert hdet_nn using 1; congr 1; exact sq _) x y
            simp only [hs0_add, he0_add, ← pow_mul] at hpsd
            clear ha11_ok he22_ok hdet_ok ha11_nn he22_nn hdet_nn ha11M hdetM he11M' he12M'
              he22M' hsValM' he11M he12M he22M hsValM hpEQ hpSQ hkap_mem hcsE_mem hcsS_mem hEode
              hSode hKap hcPowsE hcPowsS hrho2P hrhoP hrho2M hrhoM hts_bd hte_bd htSig_bd hcEpsQ
              hcSigQ hPQ hc2E hc2S hc4E hc4S htsGlob hteGlob htSigGlob hdsQ hdeQ hhalfM havgM h1M
              hsCM heCM hhsCM hheCM hsMidM heMidM hsigMidM hhsC_nn hheC_nn hlnM hln hts0_lo
              hts0_hi hte0_lo hte0_hi hs0_add he0_add hsubS_lo hsubS_hi hsubE_lo hsubE_hi
              hs_lo_eq hs_hi_eq he_lo_eq he_hi_eq hcs_lo_eq hcs_hi_eq hce_lo_eq hce_hi_eq h2
              hroots hm11 hm12 hm22 hPos hNeg cEpsQ cSigQ delQ PQ tsGlob teGlob tSigGlob dsQ deQ
              sMid eMid sigMid sC hsC eC heC csE csS kapQ lnB ts0 te0
            have hds_lt : ds < 1 := by
              have h1 : (csHi : ℝ) / (DrC : ℝ) < 1 :=
                (div_lt_one hDrCR).mpr (by exact_mod_cast hs_lt)
              linarith
            have hrho_pos : 0 < rhoCoord (1 / 2) := by
              have := four_rhoCoord_half_pos; linarith
            set fE : ℕ → ℝ := fun k =>
              Sol.epsBlock.F.levelSum (2 * k) * radialPow (de + 2 * (k : ℝ)) 0 *
                evenQuadL hL α ds de (casimir3d de 0) (de + 2 * (k : ℝ)) x y
            obtain ⟨hsfE, heqE⟩ := mixedPairL_tsum α
              (fun k => Sol.epsBlock.F.levelSum (2 * k) * radialPow (de + 2 * (k : ℝ)) 0)
              (fun k => evenTermVecL L hL ds de (casimir3d de 0) (de + 2 * (k : ℝ)) x y)
              (Sol.epsBlock.hsumm x y)
            set fS : ℕ → ℝ := fun k =>
              Sol.sigBlock.F.rpCoeff k * radialPow (ds + (k : ℝ)) 0 *
                oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + (k : ℝ))
            obtain ⟨hsfS, heqS⟩ := mixedPairL_tsum α
              (fun k => Sol.sigBlock.F.rpCoeff k * radialPow (ds + (k : ℝ)) 0)
              (fun k => oddTermVecL L hL ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + (k : ℝ)))
              Sol.sigBlock.hsumm
            rw [show mixedPairL α (Sol.epsBlock.vec x y) = ∑' k, fE k from heqE,
              show mixedPairL α Sol.sigBlock.vec = ∑' k, fS k from heqS,
              ← (show Summable fE from hsfE).sum_add_tsum_nat_add Keps,
              ← (show Summable fS from hsfS).sum_add_tsum_nat_add Ksig]
            have hC0_le := casimir3d_ge_cone_lo_hp hDw hDp hp0 hbound
            have htailE : 0 ≤ ∑' k, fE (k + Keps) := tsum_nonneg fun k => by
              refine mul_nonneg (mul_nonneg (Sol.epsBlock.hc_nonneg _) (radialPow_zero_pos _).le) ?_
              have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ de + 2 * ((k + Keps : ℕ) : ℝ) := by
                have hcutR : (p0N : ℝ) * (DrC : ℝ) ≤
                    ((ceLo : ℝ) + 2 * (Keps : ℝ) * (DrC : ℝ)) * (Dp : ℝ) := by exact_mod_cast hcutE
                have h1 : (ceLo : ℝ) ≤ de * (DrC : ℝ) := (div_le_iff₀ hDrCR).mp hce0
                have hkR : (Keps : ℝ) ≤ ((k + Keps : ℕ) : ℝ) := by
                  exact_mod_cast Nat.le_add_left Keps k
                have h2' : (Keps : ℝ) * (DrC : ℝ) ≤ ((k + Keps : ℕ) : ℝ) * (DrC : ℝ) :=
                  mul_le_mul_of_nonneg_right hkR hDrCR.le
                rw [div_le_iff₀ hDpR]
                have h3 : ((ceLo : ℝ) + 2 * (Keps : ℝ) * (DrC : ℝ)) * (Dp : ℝ) ≤
                    (de * (DrC : ℝ) + 2 * (((k + Keps : ℕ) : ℝ) * (DrC : ℝ))) * (Dp : ℝ) :=
                  mul_le_mul_of_nonneg_right (by linarith) hDpR.le
                have h4 : (p0N : ℝ) * (DrC : ℝ) ≤
                    ((de + 2 * ((k + Keps : ℕ) : ℝ)) * (Dp : ℝ)) * (DrC : ℝ) :=
                  le_trans hcutR (by convert h3 using 1; ring)
                exact le_of_mul_le_mul_right h4 hDrCR
              exact hconeE (casimir3d de 0) _ hp_ge (hC0_le de _ hp_ge)
                (by unfold casimir3d; simp only [Nat.cast_zero]
                    nlinarith [hde_gt, Nat.cast_nonneg (α := ℝ) (k + Keps)]) x y
            have htailS : 0 ≤ ∑' k, fS (k + Ksig) := tsum_nonneg fun k => by
              refine mul_nonneg (mul_nonneg (Sol.sigBlock.hc_nonneg _) (radialPow_zero_pos _).le) ?_
              have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ ds + ((k + Ksig : ℕ) : ℝ) := by
                have hcutR : (p0N : ℝ) * (DrC : ℝ) ≤
                    ((csLo : ℝ) + (Ksig : ℝ) * (DrC : ℝ)) * (Dp : ℝ) := by exact_mod_cast hcutS
                have h1 : (csLo : ℝ) ≤ ds * (DrC : ℝ) := (div_le_iff₀ hDrCR).mp hcs0
                have hkR : (Ksig : ℝ) ≤ ((k + Ksig : ℕ) : ℝ) := by
                  exact_mod_cast Nat.le_add_left Ksig k
                have h2' : (Ksig : ℝ) * (DrC : ℝ) ≤ ((k + Ksig : ℕ) : ℝ) * (DrC : ℝ) :=
                  mul_le_mul_of_nonneg_right hkR hDrCR.le
                rw [div_le_iff₀ hDpR]
                have h3 : ((csLo : ℝ) + (Ksig : ℝ) * (DrC : ℝ)) * (Dp : ℝ) ≤
                    (ds * (DrC : ℝ) + ((k + Ksig : ℕ) : ℝ) * (DrC : ℝ)) * (Dp : ℝ) :=
                  mul_le_mul_of_nonneg_right (by linarith) hDpR.le
                have h4 : (p0N : ℝ) * (DrC : ℝ) ≤
                    ((ds + ((k + Ksig : ℕ) : ℝ)) * (Dp : ℝ)) * (DrC : ℝ) :=
                  le_trans hcutR (by convert h3 using 1; ring)
                exact le_of_mul_le_mul_right h4 hDrCR
              have hc := hconeO (casimir3d ds 0) _ hp_ge (hC0_le ds _ hp_ge)
                (by unfold casimir3d; simp only [Nat.cast_zero]
                    nlinarith [hds_gt, Nat.cast_nonneg (α := ℝ) (k + Ksig)])
              rcases Nat.even_or_odd (0 + (k + Ksig)) with ⟨m, hm⟩ | ⟨m, hm⟩
              · rw [hm, show m + m = 2 * m by omega, pow_mul, neg_one_sq, one_pow]; exact hc.1
              · rw [hm, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]; exact hc.2
            have h4r_pos : 0 < 4 * rhoCoord (1 / 2) := four_rhoCoord_half_pos
            have hprefE : Sol.epsBlock.F.levelSum 0 * radialPow de 0 =
                (4 * rhoCoord (1 / 2)) ^ de := by
              rw [Sol.heps_norm]; unfold radialPow; simp only [add_zero]
              rw [Real.mul_rpow (by positivity) hrho_pos.le]
            have hprefS : Sol.sigBlock.F.rpCoeff 0 * radialPow ds 0 =
                (4 * rhoCoord (1 / 2)) ^ de * (4 * rhoCoord (1 / 2)) ^ (ds - de) := by
              rw [Sol.hsig_norm]; unfold radialPow; simp only [add_zero]
              rw [← Real.mul_rpow (by positivity) hrho_pos.le, ← Real.rpow_add h4r_pos,
                add_sub_cancel]
            have hratE := Sol.heps_ode.eq_mul_coeff
              (fun k hk => (evenDiagODEPivot_pos (Or.inl ⟨rfl, hde_gt⟩) hk).ne')
            have hratS := Sol.hsig_ode.eq_mul_coeff
              (fun n hn => oddDiagODEPivot_ne_zero_sig hds_gt hds_lt hn)
            have hheadE : ∑ k ∈ Finset.range Keps, fE k =
                (4 * rhoCoord (1 / 2)) ^ de * ∑ k ∈ Finset.range Keps,
                  evenDiagODECoeff de 0 k * rhoCoord (1 / 2) ^ (2 * k) *
                    evenQuadL hL α ds de (casimir3d de 0) (de + 2 * k) x y := by
              rw [← hprefE, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hpow : radialPow (de + 2 * k) 0 =
                  radialPow de 0 * rhoCoord (1 / 2) ^ (2 * k) := by
                simp only [radialPow, add_zero]
                rw [Real.rpow_add hrho_pos,
                  show (2 : ℝ) * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
                  Real.rpow_natCast]
              simp only [fE, hratE k, hpow]; ring
            have hheadS : ∑ k ∈ Finset.range Ksig, fS k =
                (4 * rhoCoord (1 / 2)) ^ de * ((4 * rhoCoord (1 / 2)) ^ (ds - de) *
                  ∑ k ∈ Finset.range Ksig,
                    oddRpDiagODECoeff ds 0 (de - ds) k * rhoCoord (1 / 2) ^ k *
                      oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k)) := by
              rw [← mul_assoc, ← hprefS, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hpow : radialPow (ds + k) 0 = radialPow ds 0 * rhoCoord (1 / 2) ^ k := by
                simp only [radialPow, add_zero]
                rw [Real.rpow_add hrho_pos, Real.rpow_natCast]
              simp only [fS, hratS k, hpow]; ring
            have hpE_pos : 0 < pEfn de := by
              dsimp only [pEfn]; split_ifs <;> linarith
            have hpS_pos : 0 < pSfn ds := by
              dsimp only [pSfn]; split_ifs <;> linarith
            have hscale_pos : 0 < (Dα : ℝ) * (pEfn de * pSfn ds) :=
              mul_pos hDα_pos (mul_pos hpE_pos hpS_pos)
            have hcE_eq : ∀ j, cEfn de j = pEfn de * evenDiagODECoeff de 0 j := fun j => by
              dsimp only [cEfn, pEfn]
              split_ifs
              · exact evenDiagODECoeffHalfPole_eq hde_gt j
              · ring
            have hcS_eq : ∀ j, cSfn ds (de - ds) j = pSfn ds * oddRpDiagODECoeff ds 0 (de - ds) j :=
              fun j => by
                dsimp only [cSfn, pSfn]
                split_ifs
                · exact oddRpDiagODECoeffHalfPole_eq hds_gt hds_lt (de - ds) j
                · ring
            have hhead_comb : 0 ≤ ((Dα : ℝ) * (pEfn de * pSfn ds)) * (∑ k ∈ Finset.range Keps,
                  evenDiagODECoeff de 0 k * rhoCoord (1 / 2) ^ (2 * k) *
                    evenQuadL hL α ds de (casimir3d de 0) (de + 2 * k) x y +
                x ^ 2 * ((4 * rhoCoord (1 / 2)) ^ (ds - de) * ∑ k ∈ Finset.range Ksig,
                  oddRpDiagODECoeff ds 0 (de - ds) k * rhoCoord (1 / 2) ^ k *
                    oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k))) := by
              have hE_sum : ((Dα : ℝ) * (pEfn de * pSfn ds)) * ∑ j ∈ Finset.range Keps,
                    evenDiagODECoeff de 0 j * rhoCoord (1 / 2) ^ (2 * j) *
                      evenQuadL hL α ds de (casimir3d de 0) (de + 2 * j) x y =
                  ((∑ j ∈ Finset.range Keps, cEfn de j * rhoCoord (1 / 2) ^ (2 * j) *
                    f11 (ds - s0) (casimir3d de 0) (de + 2 * j)) * pSfn ds) * x ^ 2 +
                  2 * ((∑ j ∈ Finset.range Keps, cEfn de j * rhoCoord (1 / 2) ^ (2 * j) *
                    f12 ((ds + de) / 2 - σ0) (casimir3d de 0) (de + 2 * j)) * pSfn ds) * x * y +
                  ((∑ j ∈ Finset.range Keps, cEfn de j * rhoCoord (1 / 2) ^ (2 * j) *
                    f22 (de - e0) (casimir3d de 0) (de + 2 * j)) * pSfn ds) * y ^ 2 := by
                rw [Finset.mul_sum]
                simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => ?_
                have hq := hquad (casimir3d de 0) (de + 2 * j) x y
                rw [hcE_eq j]
                calc ((Dα : ℝ) * (pEfn de * pSfn ds)) * (evenDiagODECoeff de 0 j *
                      rhoCoord (1 / 2) ^ (2 * j) *
                      evenQuadL hL α ds de (casimir3d de 0) (de + 2 * j) x y)
                    = (pEfn de * evenDiagODECoeff de 0 j) * rhoCoord (1 / 2) ^ (2 * j) * pSfn ds *
                      ((Dα : ℝ) * evenQuadL hL α ds de (casimir3d de 0) (de + 2 * j) x y) := by
                        ring
                  _ = (pEfn de * evenDiagODECoeff de 0 j) * rhoCoord (1 / 2) ^ (2 * j) * pSfn ds *
                      (f11 (ds - s0) (casimir3d de 0) (de + 2 * j) * x ^ 2 +
                        2 * f12 ((ds + de) / 2 - σ0) (casimir3d de 0) (de + 2 * j) * x * y +
                        f22 (de - e0) (casimir3d de 0) (de + 2 * j) * y ^ 2) := by rw [hq]
                  _ = _ := by ring
              have hS_sum : ((Dα : ℝ) * (pEfn de * pSfn ds)) * ∑ j ∈ Finset.range Ksig,
                    oddRpDiagODECoeff ds 0 (de - ds) j * rhoCoord (1 / 2) ^ j *
                      oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + j)) (ds + j) =
                  (∑ j ∈ Finset.range Ksig,
                    cSfn ds (de - ds) j * rhoCoord (1 / 2) ^ j *
                      (if j % 2 = 0 then
                        (Dα : ℝ) * oddPsiL hL α ds de (casimir3d ds 0) 1 (ds + j)
                       else
                        (Dα : ℝ) * oddPsiL hL α ds de (casimir3d ds 0) (-1) (ds + j))) *
                    pEfn de := by
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [hcS_eq j]
                rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
                · have hmod : j % 2 = 0 := by omega
                  have hneg : ((-1 : ℝ) ^ (2 * m)) = 1 := by rw [pow_mul]; norm_num
                  simp only [hmod, ↓reduceIte, zero_add]
                  rw [hm, show m + m = 2 * m by omega, hneg]; ring
                · have hmod : ¬ j % 2 = 0 := by omega
                  have hneg : ((-1 : ℝ) ^ (2 * m + 1)) = -1 := by
                    rw [pow_succ, pow_mul]; norm_num
                  simp only [hmod, ↓reduceIte, zero_add]
                  rw [hm, hneg]; ring
              have heq : ((Dα : ℝ) * (pEfn de * pSfn ds)) * (∑ k ∈ Finset.range Keps,
                    evenDiagODECoeff de 0 k * rhoCoord (1 / 2) ^ (2 * k) *
                      evenQuadL hL α ds de (casimir3d de 0) (de + 2 * k) x y +
                  x ^ 2 * ((4 * rhoCoord (1 / 2)) ^ (ds - de) * ∑ k ∈ Finset.range Ksig,
                    oddRpDiagODECoeff ds 0 (de - ds) k * rhoCoord (1 / 2) ^ k *
                      oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k))) =
                  (((∑ j ∈ Finset.range Keps, cEfn de j * rhoCoord (1 / 2) ^ (2 * j) *
                      f11 (ds - s0) (casimir3d de 0) (de + 2 * j)) * pSfn ds) +
                    ((∑ j ∈ Finset.range Ksig,
                      cSfn ds (de - ds) j * rhoCoord (1 / 2) ^ j *
                        (if j % 2 = 0 then
                          (Dα : ℝ) * oddPsiL hL α ds de (casimir3d ds 0) 1 (ds + j)
                         else
                          (Dα : ℝ) * oddPsiL hL α ds de (casimir3d ds 0) (-1) (ds + j))) *
                      pEfn de) * (4 * rhoCoord (1 / 2)) ^ (ds - de)) * x ^ 2 +
                  2 * ((∑ j ∈ Finset.range Keps, cEfn de j * rhoCoord (1 / 2) ^ (2 * j) *
                      f12 ((ds + de) / 2 - σ0) (casimir3d de 0) (de + 2 * j)) * pSfn ds) * x * y +
                  ((∑ j ∈ Finset.range Keps, cEfn de j * rhoCoord (1 / 2) ^ (2 * j) *
                      f22 (de - e0) (casimir3d de 0) (de + 2 * j)) * pSfn ds) * y ^ 2 := by
                rw [mul_add, hE_sum]
                have hS_mul : ((Dα : ℝ) * (pEfn de * pSfn ds)) *
                    (x ^ 2 * ((4 * rhoCoord (1 / 2)) ^ (ds - de) * ∑ j ∈ Finset.range Ksig,
                      oddRpDiagODECoeff ds 0 (de - ds) j * rhoCoord (1 / 2) ^ j *
                        oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + j)) (ds + j))) =
                    ((((Dα : ℝ) * (pEfn de * pSfn ds)) * ∑ j ∈ Finset.range Ksig,
                        oddRpDiagODECoeff ds 0 (de - ds) j * rhoCoord (1 / 2) ^ j *
                          oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + j)) (ds + j)) *
                      (4 * rhoCoord (1 / 2)) ^ (ds - de)) * x ^ 2 := by ring
                rw [hS_mul, hS_sum]; ring
              rw [heq]
              have hs_sub : s0 + (ds - s0) = ds := by ring
              have he_sub : e0 + (de - e0) = de := by ring
              simp only [hs_sub, he_sub] at hpsd
              exact hpsd
            have hhead_nn := nonneg_of_mul_nonneg_right hhead_comb hscale_pos
            have hhead_tot :
                0 ≤ ∑ k ∈ Finset.range Keps, fE k + x ^ 2 * ∑ k ∈ Finset.range Ksig, fS k := by
              rw [hheadE, hheadS]
              have : (4 * rhoCoord (1 / 2)) ^ de * (∑ k ∈ Finset.range Keps,
                    evenDiagODECoeff de 0 k * rhoCoord (1 / 2) ^ (2 * k) *
                      evenQuadL hL α ds de (casimir3d de 0) (de + 2 * k) x y +
                  x ^ 2 * ((4 * rhoCoord (1 / 2)) ^ (ds - de) * ∑ k ∈ Finset.range Ksig,
                    oddRpDiagODECoeff ds 0 (de - ds) k * rhoCoord (1 / 2) ^ k *
                      oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k))) =
                  (4 * rhoCoord (1 / 2)) ^ de * ∑ k ∈ Finset.range Keps,
                    evenDiagODECoeff de 0 k * rhoCoord (1 / 2) ^ (2 * k) *
                      evenQuadL hL α ds de (casimir3d de 0) (de + 2 * k) x y +
                  x ^ 2 * ((4 * rhoCoord (1 / 2)) ^ de * ((4 * rhoCoord (1 / 2)) ^ (ds - de) *
                    ∑ k ∈ Finset.range Ksig, oddRpDiagODECoeff ds 0 (de - ds) k *
                      rhoCoord (1 / 2) ^ k *
                      oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k))) := by ring
              rw [← this]
              exact mul_nonneg (Real.rpow_pos_of_pos h4r_pos de).le hhead_nn
            have htail_tot : 0 ≤ x ^ 2 * ∑' k, fS (k + Ksig) := mul_nonneg (sq_nonneg x) htailS
            have htot : (∑ k ∈ Finset.range Keps, fE k + ∑' k, fE (k + Keps)) +
                x ^ 2 * (∑ k ∈ Finset.range Ksig, fS k + ∑' k, fS (k + Ksig)) =
                (∑ k ∈ Finset.range Keps, fE k + x ^ 2 * ∑ k ∈ Finset.range Ksig, fS k) +
                  ∑' k, fE (k + Keps) + x ^ 2 * ∑' k, fS (k + Ksig) := by ring
            rw [htot]
            exact add_nonneg (add_nonneg hhead_tot htailE) htail_tot

/-- **Master Bi-Centered `Δ = 1/2` Pole-Cancelled 2D-Rectangle Exclusion Theorem:**
identical to `not_isingMixedODE_on_rect_bi_quad2`, except the isolated `(ε, σ)` subgrid uses
`checkIsoQuad2HalfPoleSubGrid` so rectangles whose boundary touches `Δ_ε = 1/2` or `Δ_σ = 1/2`
are certified unconditionally without excision. -/
theorem not_isingMixedODE_on_rect_bi_quad2_halfpole.{u, v} (S L M : ℕ) (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {roots : List SInterval} (hroots : checkDyadicRoots S M sqrt2I roots = true)
    (Dα : ℕ) (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    (eqTableW : List (List WPolyI))
    (pmTableC3 rpTableC3 : List (List WPolyC3))
    (m11C3 m12C3 m22C3 : WPolyC3) (pPosQ2 pNegQ2 : WPolyQ2)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) (hDr : 0 < Dr) (hsle : sLoN ≤ sHiN) (hele : eLoN ≤ eHiN)
    (wStart wEnd p0N : ℤ) (Dw Dp : ℕ) (ws : List ℤ)
    (hDw : 0 < Dw) (hDp : 0 < Dp) (hp0 : 0 < p0N)
    (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    (hwEnd : (wEnd : ℝ) / (Dw : ℝ) = 1)
    (hhead : ws.head? = some wStart) (hlast : ws.getLast? = some wEnd)
    (Keps Ksig nS nE : ℕ) (poleEps poleSig : Bool)
    (evenSpins : List (List EvenHeadBox)) (oddSpins : List (List OddHeadBox))
    (heqT : ∀ n m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m) ((eqTableW.getD n []).getD m WPolyI.zero)
        (fun C p => eqBlockTaylor C (fun k => radialPowTaylorRec k p) n m))
    (hpmT : ∀ n m, 2 * n + m ≤ L →
      WPolyC3Encloses S (2 * n + m)
        (((eHiN - eLoN + (sHiN - sLoN) : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ))
        ((pmTableC3.getD n []).getD m WPolyC3.zero)
        (fun tδ C p => pmBlockTaylor C
          ((((eLoN + eHiN - (sLoN + sHiN) : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)) + tδ)
          (fun k => radialPowTaylorRec k p) n m))
    (hrpT : ∀ n m, 2 * n + m ≤ L →
      WPolyC3Encloses S (2 * n + m)
        (((eHiN - eLoN + (sHiN - sLoN) : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ))
        ((rpTableC3.getD n []).getD m WPolyC3.zero)
        (fun tδ C p => rpBlockTaylor C
          ((((eLoN + eHiN - (sLoN + sHiN) : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)) + tδ)
          (fun k => radialPowTaylorRec k p) n m))
    (hmat : checkEvenMatC3 S L sLoN sHiN eLoN eHiN Dr αList eqTableW m11C3 m12C3 m22C3 = true)
    (hpsi : checkOddPsiQ2 S L sLoN sHiN eLoN eHiN Dr αList pmTableC3 rpTableC3 pPosQ2 pNegQ2 =
      true)
    (hconeE : allPsdConePartitionC3 S L (rectHalfI S sLoN sHiN Dr)
      (SInterval.ofRat S (sHiN - sLoN + (eHiN - eLoN)) (4 * Dr))
      (rectHalfI S eLoN eHiN Dr) m11C3 m12C3 m22C3 p0N Dw Dp ws = true)
    (hconePos : allNonnegConePartitionQ2 S L (rectHalfI S sLoN sHiN Dr)
      (rectHalfI S eLoN eHiN Dr) pPosQ2 p0N Dw Dp ws = true)
    (hconeNeg : allNonnegConePartitionQ2 S L (rectHalfI S sLoN sHiN Dr)
      (rectHalfI S eLoN eHiN Dr) pNegQ2 p0N Dw Dp ws = true)
    (hid : checkIdRectC3 S L αList sLoN sHiN eLoN eHiN Dr = true)
    (hiso : checkIsoQuad2HalfPoleSubGrid S L M sqrt2I roots m11C3 m12C3 m22C3 pPosQ2 pNegQ2
      sLoN sHiN eLoN eHiN Dr p0N Dp Keps Ksig nS nE poleEps poleSig = true)
    (hE : checkEvenContinuumBiQ2 S L sqrt2I m11C3 m12C3 m22C3 sLoN sHiN eLoN eHiN Dr
      p0N Dp evenSpins = true)
    (hO : checkOddContinuumBiQ2 S L sqrt2I pPosQ2 pNegQ2 sLoN sHiN eLoN eHiN Dr
      p0N Dp oddSpins = true)
    {ds de : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ)) :
    ¬ isingMixedODE.{u, v} L hL ds de := by
  rintro ⟨Sol⟩
  have hDr2 : 0 < 2 * Dr := by omega
  have hDr4 : 0 < 4 * Dr := by omega
  have hDrR : (0 : ℝ) < (Dr : ℝ) := by exact_mod_cast hDr
  have hDwR : (0 : ℝ) < (Dw : ℝ) := by exact_mod_cast hDw
  have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hp0R : (0 : ℝ) < (p0N : ℝ) := by exact_mod_cast hp0
  have hDαR : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  set s0 : ℝ := ((sLoN + sHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set hs : ℝ := ((sHiN - sLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set e0 : ℝ := ((eLoN + eHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set he : ℝ := ((eHiN - eLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ)
  set σ0 : ℝ := ((sLoN + sHiN + eLoN + eHiN : ℤ) : ℝ) / ((4 * Dr : ℕ) : ℝ)
  set hσ : ℝ := ((sHiN - sLoN + (eHiN - eLoN) : ℤ) : ℝ) / ((4 * Dr : ℕ) : ℝ)
  have hhs_nn : 0 ≤ hs := div_nonneg (by exact_mod_cast Int.sub_nonneg.mpr hsle) (by positivity)
  have hhe_nn : 0 ≤ he := div_nonneg (by exact_mod_cast Int.sub_nonneg.mpr hele) (by positivity)
  have hhsI : (rectHalfI S sLoN sHiN Dr).Mem S hs := SInterval.mem_ofRat hS _ hDr2
  have hheI : (rectHalfI S eLoN eHiN Dr).Mem S he := SInterval.mem_ofRat hS _ hDr2
  have hhσI : (SInterval.ofRat S (sHiN - sLoN + (eHiN - eLoN)) (4 * Dr)).Mem S hσ :=
    SInterval.mem_ofRat hS _ hDr4
  have hhσ_eq : hσ = (hs + he) / 2 := by
    simp only [hσ, hs, he, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hDrR.ne']; ring
  have hσ0_eq : (ds + de) / 2 - σ0 = ((ds - s0) + (de - e0)) / 2 := by
    simp only [σ0, s0, e0, Int.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hDrR.ne']; ring
  have hδs0 : -hs ≤ ds - s0 := by
    have : s0 - hs = (sLoN : ℝ) / (Dr : ℝ) := by
      simp only [s0, hs, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    linarith
  have hδs1 : ds - s0 ≤ hs := by
    have : s0 + hs = (sHiN : ℝ) / (Dr : ℝ) := by
      simp only [s0, hs, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    linarith
  have hδe0 : -he ≤ de - e0 := by
    have : e0 - he = (eLoN : ℝ) / (Dr : ℝ) := by
      simp only [e0, he, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    linarith
  have hδe1 : de - e0 ≤ he := by
    have : e0 + he = (eHiN : ℝ) / (Dr : ℝ) := by
      simp only [e0, he, Int.cast_add, Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDrR.ne']; ring
    linarith
  have hδσ0 : -hσ ≤ (ds + de) / 2 - σ0 := by rw [hhσ_eq, hσ0_eq]; linarith
  have hδσ1 : (ds + de) / 2 - σ0 ≤ hσ := by rw [hhσ_eq, hσ0_eq]; linarith
  obtain ⟨f11, f12, f22, hm11, hm12, hm22, hquad_all⟩ :=
    checkEvenMatC3_encloses hL hS hDα αList eqTableW heqT m11C3 m12C3 m22C3 hDr hmat
  have hquad := hquad_all ds de
  obtain ⟨hPos, hNeg⟩ := checkOddPsiQ2_encloses hL hS hDα αList hDr hpmT hrpT hpsi
  have hconeE_ext : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      ∀ x y : ℝ, 0 ≤ evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y := by
    intro C p hp hC0 hC1 x y
    have hp_pos : 0 < p := lt_of_lt_of_le (div_pos hp0R hDpR) hp
    have hC1' : C ≤ 2 * ((wEnd : ℝ) / (Dw : ℝ)) * p ^ 2 := by rw [hwEnd]; linarith
    have hnn := WPolyC3Encloses.quadForm_nonneg_on_cone_c3 hS hhsI hhσI hheI hm11 hm12 hm22
      hδs0 hδs1 hδσ0 hδσ1 hδe0 hδe1 wStart wEnd p0N Dw Dp ws hDw hDp hhead hlast hconeE
      hp hp_pos hC0 hC1' x y
    exact nonneg_of_mul_nonneg_right (by rw [hquad C p x y]; linarith) hDαR
  have hconeO_ext : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p ∧
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p := by
    intro C p hp hC0 hC1
    have hp_pos : 0 < p := lt_of_lt_of_le (div_pos hp0R hDpR) hp
    have hC1' : C ≤ 2 * ((wEnd : ℝ) / (Dw : ℝ)) * p ^ 2 := by rw [hwEnd]; linarith
    have hs_eq : ((sLoN + sHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ) + (ds - s0) = ds := by
      dsimp only [s0]; ring
    have he_eq : ((eLoN + eHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ) + (de - e0) = de := by
      dsimp only [e0]; ring
    have hp1 := hPos.nonneg_on_cone_q2 hS hhsI hheI hhs_nn hhe_nn hδs0 hδs1 hδe0 hδe1
      wStart wEnd p0N Dw Dp ws hDw hDp hhead hlast hconePos hp hp_pos hC0 hC1'
    have hm1 := hNeg.nonneg_on_cone_q2 hS hhsI hheI hhs_nn hhe_nn hδs0 hδs1 hδe0 hδe1
      wStart wEnd p0N Dw Dp ws hDw hDp hhead hlast hconeNeg hp hp_pos hC0 hC1'
    simp only [hs_eq, he_eq] at hp1 hm1
    exact ⟨nonneg_of_mul_nonneg_right hp1 hDαR, nonneg_of_mul_nonneg_right hm1 hDαR⟩
  have hw_nonpos : (wStart : ℝ) ≤ 0 := by
    have hbR : 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 ≤ -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by
      exact_mod_cast hbound
    by_contra hpos; push Not at hpos
    have h1 : (0 : ℝ) < 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 := by positivity
    have h2' : -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 < 0 := by
      nlinarith [mul_pos hDwR (sq_pos_of_pos hDpR)]
    linarith
  have hconeO_phys : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p → 0 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p ∧
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p := fun C p hp hC0 hC1 =>
    hconeO_ext C p hp (by
      have : 2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
            (div_nonpos_of_nonpos_of_nonneg hw_nonpos hDwR.le))
          (sq_nonneg p)
      linarith) hC1
  refine Sol.toMixedCorrelator3DSolutionL.exclusion (mixedVecOfIntList L Dα αList) ?_ ?_ ?_ ?_
  · exact mixedId_pos_of_checkIdRectC3 hL hS hDα αList hid hs0 hs1 he0 he1
  · intro x y
    unfold checkIsoQuad2HalfPoleSubGrid at hiso
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hiso
    rcases hiso with ⟨⟨hnS, hnE⟩, hcells⟩
    obtain ⟨i, hi, his0, his1⟩ := exists_subgrid_idx_hp hnS hs0 hs1
    obtain ⟨j, hj, hje0, hje1⟩ := exists_subgrid_idx_hp hnE he0 he1
    have hcell := hcells i hi j hj
    have hDr_sub : 0 < Dr * nS * nE := Nat.mul_pos (Nat.mul_pos hDr hnS) hnE
    have hnSR : (0 : ℝ) < (nS : ℝ) := by exact_mod_cast hnS
    have hnER : (0 : ℝ) < (nE : ℝ) := by exact_mod_cast hnE
    have hs0' : (((sLoN * (nS : ℤ) + (i : ℤ) * (sHiN - sLoN)) * (nE : ℤ) : ℤ) : ℝ) /
        ((Dr * nS * nE : ℕ) : ℝ) ≤ ds := by
      have : (((sLoN * (nS : ℤ) + (i : ℤ) * (sHiN - sLoN)) * (nE : ℤ) : ℤ) : ℝ) /
          ((Dr * nS * nE : ℕ) : ℝ) =
          (sLoN : ℝ) / (Dr : ℝ) + (i : ℝ) * ((sHiN : ℝ) / (Dr : ℝ) - (sLoN : ℝ) / (Dr : ℝ)) /
            (nS : ℝ) := by push_cast; field_simp [hDrR.ne', hnSR.ne', hnER.ne']
      linarith
    have hs1' : ds ≤ (((sLoN * (nS : ℤ) + ((i + 1 : ℕ) : ℤ) * (sHiN - sLoN)) * (nE : ℤ) : ℤ) : ℝ) /
        ((Dr * nS * nE : ℕ) : ℝ) := by
      have : (((sLoN * (nS : ℤ) + ((i + 1 : ℕ) : ℤ) * (sHiN - sLoN)) * (nE : ℤ) : ℤ) : ℝ) /
          ((Dr * nS * nE : ℕ) : ℝ) =
          (sLoN : ℝ) / (Dr : ℝ) + ((i + 1 : ℕ) : ℝ) *
            ((sHiN : ℝ) / (Dr : ℝ) - (sLoN : ℝ) / (Dr : ℝ)) / (nS : ℝ) := by
        push_cast; field_simp [hDrR.ne', hnSR.ne', hnER.ne']
      linarith
    have he0' : (((eLoN * (nE : ℤ) + (j : ℤ) * (eHiN - eLoN)) * (nS : ℤ) : ℤ) : ℝ) /
        ((Dr * nS * nE : ℕ) : ℝ) ≤ de := by
      have : (((eLoN * (nE : ℤ) + (j : ℤ) * (eHiN - eLoN)) * (nS : ℤ) : ℤ) : ℝ) /
          ((Dr * nS * nE : ℕ) : ℝ) =
          (eLoN : ℝ) / (Dr : ℝ) + (j : ℝ) * ((eHiN : ℝ) / (Dr : ℝ) - (eLoN : ℝ) / (Dr : ℝ)) /
            (nE : ℝ) := by push_cast; field_simp [hDrR.ne', hnSR.ne', hnER.ne']
      linarith
    have he1' : de ≤ (((eLoN * (nE : ℤ) + ((j + 1 : ℕ) : ℤ) * (eHiN - eLoN)) * (nS : ℤ) : ℤ) : ℝ) /
        ((Dr * nS * nE : ℕ) : ℝ) := by
      have : (((eLoN * (nE : ℤ) + ((j + 1 : ℕ) : ℤ) * (eHiN - eLoN)) * (nS : ℤ) : ℤ) : ℝ) /
          ((Dr * nS * nE : ℕ) : ℝ) =
          (eLoN : ℝ) / (Dr : ℝ) + ((j + 1 : ℕ) : ℝ) *
            ((eHiN : ℝ) / (Dr : ℝ) - (eLoN : ℝ) / (Dr : ℝ)) / (nE : ℝ) := by
        push_cast; field_simp [hDrR.ne', hnSR.ne', hnER.ne']
      linarith
    exact isoQuad2HalfPoleCell_nonneg hL hS h2 hroots hDα αList hDr hDr_sub hDw hDp hp0 hbound
      hcell hs0' hs1' he0' he1' hm11 hm12 hm22 hquad hPos hNeg hconeE_ext hconeO_ext Sol x y
  · intro i x y
    clear hmat hpsi hconeE hconePos hconeNeg hid hiso hO hquad_all
      heqT hpmT hrpT hPos hNeg hconeO_ext hconeO_phys hhead hlast hwEnd
    unfold checkEvenContinuumBiQ2 at hE
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hE
    rcases hE with ⟨hcut, hspins⟩
    have hev : Even (Sol.ℓE i) := by
      rcases (Sol.blockE i).hunit with ⟨h0, _⟩ | ⟨_, h, _⟩
      · rw [h0]; exact Even.zero
      · exact h
    obtain ⟨idx, hℓeq⟩ : ∃ idx, Sol.ℓE i = 2 * idx := by
      obtain ⟨m, hm⟩ := hev; exact ⟨m, by omega⟩
    by_cases hidx : idx < evenSpins.length
    · have hsp := hspins idx hidx
      rw [← hℓeq] at hsp
      let dMin : ℤ := if Sol.ℓE i = 0 then 3 else ((Sol.ℓE i + 1 : ℕ) : ℤ)
      have hΔ0 : (dMin : ℝ) / ((1 : ℕ) : ℝ) ≤ Sol.ΔE i := by
        dsimp only [dMin]; simp only [Nat.cast_one, div_one]
        split_ifs with h0
        · norm_cast; exact Sol.gapE i h0
        · rcases (Sol.blockE i).hunit with ⟨h0', _⟩ | ⟨_, _, hΔ⟩
          · exact absurd h0' h0
          · push_cast; exact hΔ
      have hm12' : WPolyC3Encloses S L ((hs + he) / 2) m12C3 f12 := by rwa [← hhσ_eq]
      exact evenSpinBoxesBiQ2_nonneg hL hS h2 hDα αList hhsI hheI hhs_nn hhe_nn hm11 hm12' hm22
        hδs0 hδs1 hδe0 hδe1 hσ0_eq hquad hDw hDp hp0 hbound hconeE_ext
        (evenSpins.getD idx []) dMin 1 (by decide) hsp hΔ0 (Sol.blockE i) (Sol.hE_ode i) x y
    · clear hspins hhsI hheI hhσI hm11 hm12 hm22 hδs0 hδs1 hδσ0 hδσ1 hδe0 hδe1
        hquad h2 hroots hDr hDr2 hDr4 hDrR hs0 hs1 he0 he1 hDαR
      have hcutR : (p0N : ℝ) ≤ ((2 * evenSpins.length + 1 : ℕ) : ℝ) * (Dp : ℝ) := by
        exact_mod_cast hcut
      have hℓ_ge : 2 * evenSpins.length ≤ Sol.ℓE i := by omega
      have hΔ_ge : ((2 * evenSpins.length + 1 : ℕ) : ℝ) ≤ Sol.ΔE i := by
        rcases (Sol.blockE i).hunit with ⟨h0, _⟩ | ⟨_, _, hΔ⟩
        · have : evenSpins.length = 0 := by omega
          have h3 := Sol.gapE i h0
          rw [this]; norm_num; linarith
        · have h1 : ((2 * evenSpins.length + 1 : ℕ) : ℝ) ≤ (Sol.ℓE i : ℝ) + 1 := by
            exact_mod_cast (show 2 * evenSpins.length + 1 ≤ Sol.ℓE i + 1 by omega)
          linarith
      have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Sol.ΔE i := by rw [div_le_iff₀ hDpR]; nlinarith
      refine (Sol.blockE i).pair_nonneg_of_diagODE (Sol.hE_ode i)
        (mixedVecOfIntList L Dα αList) 0 x y (by simp) ?_
      intro k _
      have hk_nn : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
      have hC0 : 0 ≤ casimir3d (Sol.ΔE i) (Sol.ℓE i) := by
        rcases (Sol.blockE i).hunit with ⟨h0, _⟩ | ⟨hℓ2, _, hΔ⟩
        · rw [h0]; unfold casimir3d; simp only [Nat.cast_zero]; nlinarith [Sol.gapE i h0]
        · have hℓR : (2 : ℝ) ≤ (Sol.ℓE i : ℝ) := by exact_mod_cast hℓ2
          unfold casimir3d; nlinarith
      have hC_lo : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Sol.ΔE i + 2 * (k : ℝ)) ^ 2 ≤
          casimir3d (Sol.ΔE i) (Sol.ℓE i) := by
        have hnp : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Sol.ΔE i + 2 * (k : ℝ)) ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
              (div_nonpos_of_nonpos_of_nonneg hw_nonpos hDwR.le))
            (sq_nonneg _)
        linarith
      have hC_hi : casimir3d (Sol.ΔE i) (Sol.ℓE i) ≤ 2 * (Sol.ΔE i + 2 * (k : ℝ)) ^ 2 := by
        rcases (Sol.blockE i).hunit with ⟨h0, _⟩ | ⟨hℓ2, _, hΔ⟩
        · rw [h0]; unfold casimir3d; simp only [Nat.cast_zero]; nlinarith [Sol.gapE i h0]
        · have hℓR : (2 : ℝ) ≤ (Sol.ℓE i : ℝ) := by exact_mod_cast hℓ2
          unfold casimir3d; nlinarith
      exact hconeE_ext (casimir3d (Sol.ΔE i) (Sol.ℓE i)) (Sol.ΔE i + 2 * (k : ℝ))
        (by linarith) hC_lo hC_hi x y
  · intro k
    exact oddContinuumBiQ2_nonneg hL hS h2 hDα αList hDr hsle hele hs0 hs1 he0 he1 hPos hNeg hDp
      oddSpins hO hconeO_phys (Sol.blockO k) (Sol.gapO k) (Sol.hO_ode k)

end HalfPoleIso

end Bootstrap3D
end Criticality
end Ising
end StatMech
