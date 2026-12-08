/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DFastKernelCert

/-!
# Exact Regular+Residue Free-Scalar Split Certifier near `(Δ_σ, Δ_ε) = (1/2, 1)` (`P46-C2b-7`)

At the 3D free-scalar point `(Δ_σ, Δ_ε) = (1/2, 1)`, the `1 / (2 Δ_σ - 1)` pole in the scalar
(`ℓ = 0`) odd reflection-positive diagonal ODE `oddRpDiagODECoeff ds 0 (de - ds) k` has residue
proportional to `2 * de ^ 2 * (de - 1) ^ 2`, which vanishes to second order at `de = 1` (decoupling
of the free-scalar null descendant `□ φ`). Consequently, multiplying the `(1, 1)` isolated entry by
`(2 Δ_σ - 1)` produces an exact zero at `(1/2, 1)`, which no `Quad2` interval remainder can certify
nonnegative on any rectangle containing `(1/2, 1)`.

Instead, we split the exact `ℓ = 0` odd ODE coefficients linearly into two completely regular
sequences (both nonsingular at `Δ_σ = 1/2` and `Δ_ε = 1`):

`oddRpDiagODECoeff ds 0 (de - ds) k`
`  = oddRpDiagODECoeffReg ds de k`
`    + (2 * de ^ 2 * (de - 1) ^ 2 / (2 * ds - 1)) * oddRpDiagODECoeffRes ds de k`.

Since `2 * de ^ 2 * (de - 1) ^ 2 / (2 * ds - 1) ≥ 0` identically for all `ds > 1/2` and all
`de : ℝ`, certifying the regular `2 × 2` isolated matrix `M^reg ⪰ 0` (`m11Reg ≥ 0`, `e22 ≥ 0`,
`m11Reg * e22 - e12 ^ 2 ≥ 0`) together with `sRes ≥ 0` yields `M_iso ⪰ 0` uniformly across
`(1/2, 1)` with strictly positive margins.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

section FreeScalarExact

/-- Exact regular numerator polynomial `R₂(ds, de)` in the `n = 2` Laurent decomposition of
`oddRpDiagODECoeff ds 0 (de - ds) 2` around `ds = 1/2`. -/
def freeScalarR2 (s e : ℝ) : ℝ :=
  2 * e ^ 2 * (e - 1) ^ 2 - 8 * s * e ^ 2 * (e - 1) +
    s ^ 2 * (12 * e ^ 2 - 8 * e + 1) + s ^ 3 * (3 - 8 * e) + 2 * s ^ 4

/-- Regular part of the scalar (`ℓ = 0`) odd reflection-positive diagonal ODE coefficients
(completely nonsingular at `ds = 1/2` and `de = 1`). -/
noncomputable def oddRpDiagODECoeffReg (ds de : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => -8 * (-((de - ds) ^ 2 / 4)) / ds
  | 2 => freeScalarR2 ds de / (ds * (ds + 1))
  | n + 3 =>
    let rhs := oddRpDiagODERHSFrom ds 0 (-((de - ds) ^ 2 / 4)) (n + 3)
      (oddRpDiagODECoeffReg ds de (n + 2))
      (oddRpDiagODECoeffReg ds de (n + 1))
      (oddRpDiagODECoeffReg ds de n)
      (oddRpDiagODECoeffReg ds de (n - 1))
      (oddRpDiagODECoeffReg ds de (n - 2))
      (oddRpDiagODECoeffReg ds de (n - 3))
      (oddRpDiagODECoeffReg ds de (n - 4));
    (-rhs) / diagODER0 (ds + ((n + 3 : ℕ) : ℝ)) (diagODEC2 ds 0) 0

/-- Pole-residue part of the scalar (`ℓ = 0`) odd reflection-positive diagonal ODE coefficients
(normalized by dividing out `2 * de ^ 2 * (de - 1) ^ 2 / (2 * ds - 1)`). -/
noncomputable def oddRpDiagODECoeffRes (ds de : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 1 / (ds * (ds + 1))
  | n + 3 =>
    let rhs := oddRpDiagODERHSFrom ds 0 (-((de - ds) ^ 2 / 4)) (n + 3)
      (oddRpDiagODECoeffRes ds de (n + 2))
      (oddRpDiagODECoeffRes ds de (n + 1))
      (oddRpDiagODECoeffRes ds de n)
      (oddRpDiagODECoeffRes ds de (n - 1))
      (oddRpDiagODECoeffRes ds de (n - 2))
      (oddRpDiagODECoeffRes ds de (n - 3))
      (oddRpDiagODECoeffRes ds de (n - 4));
    (-rhs) / diagODER0 (ds + ((n + 3 : ℕ) : ℝ)) (diagODEC2 ds 0) 0

private theorem oddRpDiagODECoeffReg_add_three (ds de : ℝ) (n : ℕ) :
    oddRpDiagODECoeffReg ds de (n + 3) =
      -oddRpDiagODERHS ds 0 (-((de - ds) ^ 2 / 4)) (oddRpDiagODECoeffReg ds de) (n + 3) /
        diagODER0 (ds + ((n + 3 : ℕ) : ℝ)) (diagODEC2 ds 0) (diagODEC4 ds 0) := by
  unfold oddRpDiagODECoeffReg oddRpDiagODERHS
  dsimp only
  have hc4 : diagODEC4 ds 0 = 0 := by unfold diagODEC4; simp
  have h1 : n + 3 - 1 = n + 2 := by omega
  have h2 : n + 3 - 2 = n + 1 := by omega
  have h3 : n + 3 - 3 = n := by omega
  have h4 : n + 3 - 4 = n - 1 := by omega
  have h5 : n + 3 - 5 = n - 2 := by omega
  have h6 : n + 3 - 6 = n - 3 := by omega
  have h7 : n + 3 - 7 = n - 4 := by omega
  rw [hc4, h1, h2, h3, h4, h5, h6, h7]

private theorem oddRpDiagODECoeffRes_add_three (ds de : ℝ) (n : ℕ) :
    oddRpDiagODECoeffRes ds de (n + 3) =
      -oddRpDiagODERHS ds 0 (-((de - ds) ^ 2 / 4)) (oddRpDiagODECoeffRes ds de) (n + 3) /
        diagODER0 (ds + ((n + 3 : ℕ) : ℝ)) (diagODEC2 ds 0) (diagODEC4 ds 0) := by
  unfold oddRpDiagODECoeffRes oddRpDiagODERHS
  dsimp only
  have hc4 : diagODEC4 ds 0 = 0 := by unfold diagODEC4; simp
  have h1 : n + 3 - 1 = n + 2 := by omega
  have h2 : n + 3 - 2 = n + 1 := by omega
  have h3 : n + 3 - 3 = n := by omega
  have h4 : n + 3 - 4 = n - 1 := by omega
  have h5 : n + 3 - 5 = n - 2 := by omega
  have h6 : n + 3 - 6 = n - 3 := by omega
  have h7 : n + 3 - 7 = n - 4 := by omega
  rw [hc4, h1, h2, h3, h4, h5, h6, h7]

private theorem oddRpDiagODERHS_add (Δ : ℝ) (ℓ : ℕ) (P : ℝ) (f g : ℕ → ℝ) (n : ℕ) :
    oddRpDiagODERHS Δ ℓ P (fun j => f j + g j) n =
      oddRpDiagODERHS Δ ℓ P f n + oddRpDiagODERHS Δ ℓ P g n := by
  unfold oddRpDiagODERHS oddRpDiagODERHSFrom
  dsimp only
  split_ifs <;> ring

/-- **Exact Free-Scalar Laurent Split:** for `1/2 < ds < 1`, every scalar odd diagonal ODE
coefficient equals its regular part plus `(2 de² (de - 1)² / (2 ds - 1))` times the normalized
residue sequence. -/
theorem oddRpDiagODECoeff_split {ds : ℝ} (h0 : 1 / 2 < ds) (h1 : ds < 1) (de : ℝ) :
    ∀ n : ℕ, oddRpDiagODECoeff ds 0 (de - ds) n =
      oddRpDiagODECoeffReg ds de n +
        (2 * de ^ 2 * (de - 1) ^ 2 / (2 * ds - 1)) * oddRpDiagODECoeffRes ds de n := by
  have hds0 : ds ≠ 0 := by linarith
  have hds1 : ds ≠ 1 := by linarith
  have hdsp1 : ds + 1 ≠ 0 := by linarith
  have hp : 2 * ds - 1 ≠ 0 := by linarith
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [oddRpDiagODECoeff, oddRpDiagODECoeffReg, oddRpDiagODECoeffRes]
    | 1 =>
      rw [oddRpDiagODECoeff_one_zero hds0 hds1 (de - ds)]
      simp [oddRpDiagODECoeffReg, oddRpDiagODECoeffRes]
    | 2 =>
      have hhp := oddRpDiagODECoeffHalfPole_eq h0 h1 (de - ds) 2
      have h2eq : oddRpDiagODECoeffHalfPole ds (de - ds) 2 =
          (2 * ds - 1) * oddRpDiagODECoeffReg ds de 2 +
            (2 * de ^ 2 * (de - 1) ^ 2) * oddRpDiagODECoeffRes ds de 2 := by
        unfold oddRpDiagODECoeffHalfPole oddRpDiagODECoeffReg oddRpDiagODECoeffRes
          oddRpDiagODERHSFrom diagODER0 diagODER2 diagODEC2 diagODEC4 casimir3d freeScalarR2
        dsimp only
        simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.reduceLeDiff, ↓reduceIte,
          mul_zero, zero_mul, add_zero, sub_zero]
        field_simp [hds0, hdsp1]
        ring
      have hmul : (2 * ds - 1) * oddRpDiagODECoeff ds 0 (de - ds) 2 =
          (2 * ds - 1) * (oddRpDiagODECoeffReg ds de 2 +
            (2 * de ^ 2 * (de - 1) ^ 2 / (2 * ds - 1)) * oddRpDiagODECoeffRes ds de 2) := by
        rw [← hhp, h2eq]
        field_simp [hp]
      exact mul_left_cancel₀ hp hmul
    | m + 3 =>
      rw [oddRpDiagODECoeff_succ ds 0 (de - ds) (m + 2),
        oddRpDiagODECoeffReg_add_three ds de m, oddRpDiagODECoeffRes_add_three ds de m]
      have hcongr : oddRpDiagODERHS ds 0 (-((de - ds) ^ 2 / 4))
            (oddRpDiagODECoeff ds 0 (de - ds)) (m + 3) =
          oddRpDiagODERHS ds 0 (-((de - ds) ^ 2 / 4))
            (fun j => oddRpDiagODECoeffReg ds de j +
              (2 * de ^ 2 * (de - 1) ^ 2 / (2 * ds - 1)) * oddRpDiagODECoeffRes ds de j)
            (m + 3) :=
        oddRpDiagODERHS_congr (by omega) (fun j hj => ih j hj)
      rw [hcongr, oddRpDiagODERHS_add, oddRpDiagODERHS_smul]
      ring

end FreeScalarExact

section FreeScalarQuad2

private theorem diagODER0Quad2_mem_fs {S : ℕ} (hS : 0 < S) {hs he : ℝ} {hsI heI : SInterval}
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

private theorem diagODER2Quad2_mem_fs {S : ℕ} (hS : 0 < S) {hs he : ℝ} {hsI heI : SInterval}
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

private theorem diagODEPivotQuad2_mem_fs {S : ℕ} (hS : 0 < S) {hs he : ℝ} {hsI heI : SInterval}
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

private theorem oddRpDiagODERHSQuad2_mem_fs {S : ℕ} (hS : 0 < S) {hs he : ℝ}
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
    have hc := Quad2.mem_add (Quad2.mem_neg (diagODER0Quad2_mem_fs hS hhs hhe hr1 hc2 hc4))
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
      have hc := Quad2.mem_add (diagODER2Quad2_mem_fs hS hhs hhe hr2 hc2 hc4)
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
      have hc := Quad2.mem_sub (Quad2.mem_neg (diagODER2Quad2_mem_fs hS hhs hhe hr3 hc2 hc4))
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
      have hc := Quad2.mem_sub (Quad2.mem_neg (diagODER2Quad2_mem_fs hS hhs hhe hr4n hc2 hc4))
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
      have hc := Quad2.mem_add (diagODER2Quad2_mem_fs hS hhs hhe hr5n hc2 hc4)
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
      have hc := Quad2.mem_add (Quad2.mem_neg (diagODER0Quad2_mem_fs hS hhs hhe hr6n hc2 hc4))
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
      have hm := Quad2.mem_mulF hS hhs hhe (diagODER0Quad2_mem_fs hS hhs hhe hr7n hc2 hc4)
        (hacc 6 (by omega) (by omega))
      exact Eq.mpr (congrArg (Quad2.Mem S hs he _)
        (by ext ts te; rw [show n - 1 - 6 = n - 7 by omega]; unfold diagODER6; push_cast; ring)) hm
    · exact Quad2.mem_zero S hs he
  exact Quad2.mem_add (Quad2.mem_add (Quad2.mem_add (Quad2.mem_add (Quad2.mem_add
    (Quad2.mem_add ht1 ht2) ht3) ht4) ht5) ht6) ht7

private theorem oddRpDiagODECoeffsQuad2_go_gen_mem {S : ℕ} (hS : 0 < S) {hs he : ℝ}
    {hsI heI : SInterval} (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    {ΔQ twoC2 PQ : Quad2} {ΔFun PFun : ℝ → ℝ → ℝ} {cFun : ℝ → ℝ → ℕ → ℝ} (K' : ℕ)
    (hΔ : ΔQ.Mem S hs he ΔFun)
    (hc2 : twoC2.Mem S hs he (fun ts te => 2 * diagODEC2 (ΔFun ts te) 0))
    (hP : PQ.Mem S hs he PFun)
    (hrec : ∀ ts te m, cFun ts te (m + 3) =
      -oddRpDiagODERHS (ΔFun ts te) 0 (PFun ts te) (cFun ts te) (m + 3) /
        diagODER0 (ΔFun ts te + ((m + 3 : ℕ) : ℝ))
          (diagODEC2 (ΔFun ts te) 0) (diagODEC4 (ΔFun ts te) 0)) :
    ∀ (rem : ℕ), rem ≤ K' → 3 ≤ K' - rem + 1 → ∀ (acc : List Quad2),
      acc.length = K' - rem + 1 →
      (∀ i < acc.length, (acc.getD i Quad2.zero).Mem S hs he
        (fun ts te => cFun ts te (K' - rem - i))) →
      (oddRpDiagODECoeffsQuad2_go S hsI heI ΔQ twoC2 Quad2.zero PQ 0 K' rem acc).2 = true →
      (oddRpDiagODECoeffsQuad2_go S hsI heI ΔQ twoC2 Quad2.zero PQ 0 K' rem acc).1.length =
        K' + 1 ∧
      ∀ k ≤ K', ((oddRpDiagODECoeffsQuad2_go S hsI heI ΔQ twoC2 Quad2.zero PQ 0 K' rem acc).1.getD
        k Quad2.zero).Mem S hs he (fun ts te => cFun ts te k) := by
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
        (acc.getD i Quad2.zero).Mem S hs he (fun ts te => cFun ts te (n - 1 - i)) := by
      intro i _ hin
      have hi : i < acc.length := by omega
      have h := hmem i hi
      have : K' - (rem + 1) - i = n - 1 - i := by omega
      rwa [this] at h
    have hrhs := oddRpDiagODERHSQuad2_mem_fs hS hhs hhe (by omega : 1 ≤ n) hΔ hc2 hc4 hP hacc
    have hpiv := diagODEPivotQuad2_mem_fs hS hhs hhe hΔ 0 n
    cases hdiv : (oddRpDiagODERHSQuad2 S hsI heI ΔQ twoC2 Quad2.zero PQ n acc).neg.divF
        S hsI heI (diagODEPivotQuad2 S hsI heI ΔQ 0 n) with
    | mk cn ok =>
      rw [hdiv] at hok
      dsimp only at hok ⊢
      cases ok
      · simp at hok
      · simp only [↓reduceIte, Quad2.strict_eq] at hok ⊢
        have hcn : cn.Mem S hs he (fun ts te => cFun ts te n) := by
          have hm := Quad2.mem_divF hS hhs hhe (Quad2.mem_neg hrhs) hpiv (by rw [hdiv])
          rw [hdiv] at hm
          obtain ⟨m, hm_eq⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
          exact Eq.mpr (congrArg (Quad2.Mem S hs he _)
            (by ext ts te; rw [hm_eq, hrec ts te m])) hm
        refine ih (by omega) (by omega) (cn :: acc) (by simp [hlen]; omega) ?_ hok
        intro i hi
        cases i with
        | zero => simpa [n] using hcn
        | succ j =>
          have hj := hmem j (by simp at hi; omega)
          have hid : K' - (rem + 1) - j = K' - rem - (j + 1) := by omega
          rw [hid] at hj; simpa using hj

/-- `Quad2` evaluation of `freeScalarR2`. -/
def freeScalarR2Quad2 (S : ℕ) (hsI heI : SInterval) (dsQ deQ : Quad2) : Quad2 :=
  (Quad2.ofInt S 1).strict fun one =>
  (deQ.mulF S hsI heI deQ).strict fun e2 =>
  (deQ.sub one).strict fun em1 =>
  (dsQ.mulF S hsI heI dsQ).strict fun s2 =>
  (s2.mulF S hsI heI dsQ).strict fun s3 =>
  (s2.mulF S hsI heI s2).strict fun s4 =>
  ((((((e2.mulF S hsI heI (em1.mulF S hsI heI em1)).smulInt 2).sub
      (((dsQ.mulF S hsI heI e2).mulF S hsI heI em1).smulInt 8)).add
      (s2.mulF S hsI heI (((e2.smulInt 12).sub (deQ.smulInt 8)).add one))).add
      (s3.mulF S hsI heI ((Quad2.ofInt S 3).sub (deQ.smulInt 8)))).add
      (s4.smulInt 2))

private theorem freeScalarR2Quad2_mem {S : ℕ} (hS : 0 < S) {hs he : ℝ} {hsI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    {dsQ deQ : Quad2} {sF eF : ℝ → ℝ → ℝ}
    (hsM : dsQ.Mem S hs he sF) (heM : deQ.Mem S hs he eF) :
    (freeScalarR2Quad2 S hsI heI dsQ deQ).Mem S hs he
      (fun ts te => freeScalarR2 (sF ts te) (eF ts te)) := by
  unfold freeScalarR2Quad2
  simp only [Quad2.strict_eq]
  have h1 := Quad2.mem_ofInt hS hs he 1
  have h3 := Quad2.mem_ofInt hS hs he 3
  have he2 := Quad2.mem_mulF hS hhs hhe heM heM
  have hem1 := Quad2.mem_sub heM h1
  have hs2 := Quad2.mem_mulF hS hhs hhe hsM hsM
  have hs3 := Quad2.mem_mulF hS hhs hhe hs2 hsM
  have hs4 := Quad2.mem_mulF hS hhs hhe hs2 hs2
  have t1 := Quad2.mem_smulInt 2
    (Quad2.mem_mulF hS hhs hhe he2 (Quad2.mem_mulF hS hhs hhe hem1 hem1))
  have t2 := Quad2.mem_smulInt 8
    (Quad2.mem_mulF hS hhs hhe (Quad2.mem_mulF hS hhs hhe hsM he2) hem1)
  have t3 := Quad2.mem_mulF hS hhs hhe hs2
    (Quad2.mem_add (Quad2.mem_sub (Quad2.mem_smulInt 12 he2) (Quad2.mem_smulInt 8 heM)) h1)
  have t4 := Quad2.mem_mulF hS hhs hhe hs3 (Quad2.mem_sub h3 (Quad2.mem_smulInt 8 heM))
  have t5 := Quad2.mem_smulInt 2 hs4
  have hm := Quad2.mem_add (Quad2.mem_add (Quad2.mem_add (Quad2.mem_sub t1 t2) t3) t4) t5
  exact Eq.mpr (congrArg (Quad2.Mem S hs he _)
    (by ext ts te; unfold freeScalarR2; push_cast; ring)) hm

/-- Regular-part `Quad2` solver for `oddRpDiagODECoeffReg`. -/
def oddRpDiagODECoeffsQuad2Reg (S : ℕ) (hsI heI : SInterval) (dsQ deQ twoC2 PQ : Quad2)
    (K : ℕ) : List Quad2 × Bool :=
  match K with
  | 0 => ([], true)
  | 1 => ([Quad2.ofInt S 1], true)
  | 2 =>
    match (PQ.smulInt (-8)).divF S hsI heI dsQ with
    | (c1, ok1) => if ok1 then ([Quad2.ofInt S 1, c1], true) else ([], false)
  | K' + 3 =>
    match (PQ.smulInt (-8)).divF S hsI heI dsQ with
    | (c1, ok1) =>
      if !ok1 then ([], false)
      else
        c1.strict fun c1 =>
        (dsQ.mulF S hsI heI (dsQ.add (Quad2.ofInt S 1))).strict fun ssp1 =>
        (freeScalarR2Quad2 S hsI heI dsQ deQ).strict fun r2Q =>
        match r2Q.divF S hsI heI ssp1 with
        | (c2, ok2) =>
          if ok2 then c2.strict fun c2' =>
            oddRpDiagODECoeffsQuad2_go S hsI heI dsQ twoC2 Quad2.zero PQ 0 (K' + 2) K'
              [c2', c1, Quad2.ofInt S 1]
          else ([], false)

/-- Residue-part `Quad2` solver for `oddRpDiagODECoeffRes`. -/
def oddRpDiagODECoeffsQuad2Res (S : ℕ) (hsI heI : SInterval) (dsQ twoC2 PQ : Quad2)
    (K : ℕ) : List Quad2 × Bool :=
  match K with
  | 0 => ([], true)
  | 1 => ([Quad2.zero], true)
  | 2 => ([Quad2.zero, Quad2.zero], true)
  | K' + 3 =>
    (dsQ.mulF S hsI heI (dsQ.add (Quad2.ofInt S 1))).strict fun ssp1 =>
    match (Quad2.ofInt S 1).divF S hsI heI ssp1 with
    | (c2, ok2) =>
      if ok2 then c2.strict fun c2' =>
        oddRpDiagODECoeffsQuad2_go S hsI heI dsQ twoC2 Quad2.zero PQ 0 (K' + 2) K'
          [c2', Quad2.zero, Quad2.zero]
      else ([], false)

theorem oddRpDiagODECoeffsQuad2Reg_mem {S : ℕ} (hS : 0 < S) {hs he : ℝ} {hsI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    {dsQ deQ twoC2 PQ : Quad2} {sF eF : ℝ → ℝ → ℝ} (K : ℕ)
    (hsM : dsQ.Mem S hs he sF) (heM : deQ.Mem S hs he eF)
    (hc2 : twoC2.Mem S hs he (fun ts te => 2 * diagODEC2 (sF ts te) 0))
    (hP : PQ.Mem S hs he (fun ts te => -((eF ts te - sF ts te) ^ 2 / 4)))
    (hok : (oddRpDiagODECoeffsQuad2Reg S hsI heI dsQ deQ twoC2 PQ K).2 = true) :
    ∀ k < K, ((oddRpDiagODECoeffsQuad2Reg S hsI heI dsQ deQ twoC2 PQ K).1.getD k Quad2.zero).Mem
      S hs he (fun ts te => oddRpDiagODECoeffReg (sF ts te) (eF ts te) k) := by
  unfold oddRpDiagODECoeffsQuad2Reg at hok ⊢
  cases K with
  | zero => intro k hk; omega
  | succ K1 =>
    cases K1 with
    | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simpa [oddRpDiagODECoeffReg] using Quad2.mem_ofInt hS hs he 1
    | succ K2 =>
      cases K2 with
      | zero =>
        dsimp only at hok ⊢
        cases hd1 : (PQ.smulInt (-8)).divF S hsI heI dsQ with
        | mk c1 ok1 =>
          rw [hd1] at hok
          dsimp only at hok ⊢
          cases ok1
          · simp at hok
          · simp only [↓reduceIte] at hok ⊢
            intro k hk
            have hc1 : c1.Mem S hs he
                (fun ts te => oddRpDiagODECoeffReg (sF ts te) (eF ts te) 1) := by
              have hm := Quad2.mem_divF hS hhs hhe (Quad2.mem_smulInt (-8) hP) hsM (by rw [hd1])
              rw [hd1] at hm
              exact Eq.mpr (congrArg (Quad2.Mem S hs he _)
                (by ext ts te; unfold oddRpDiagODECoeffReg; push_cast; ring)) hm
            have hk2 : k = 0 ∨ k = 1 := by omega
            rcases hk2 with rfl | rfl
            · simpa [oddRpDiagODECoeffReg] using Quad2.mem_ofInt hS hs he 1
            · simpa using hc1
      | succ K' =>
        dsimp only at hok ⊢
        cases hd1 : (PQ.smulInt (-8)).divF S hsI heI dsQ with
        | mk c1 ok1 =>
          rw [hd1] at hok
          dsimp only at hok ⊢
          cases ok1
          · simp at hok
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Quad2.strict_eq] at hok ⊢
            cases hd2 : (freeScalarR2Quad2 S hsI heI dsQ deQ).divF S hsI heI
                (dsQ.mulF S hsI heI (dsQ.add (Quad2.ofInt S 1))) with
            | mk c2 ok2 =>
              rw [hd2] at hok
              dsimp only at hok ⊢
              cases ok2
              · simp at hok
              · simp only [↓reduceIte] at hok ⊢
                have hc0 : (Quad2.ofInt S 1).Mem S hs he
                    (fun ts te => oddRpDiagODECoeffReg (sF ts te) (eF ts te) 0) := by
                  simpa [oddRpDiagODECoeffReg] using Quad2.mem_ofInt hS hs he 1
                have hc1 : c1.Mem S hs he
                    (fun ts te => oddRpDiagODECoeffReg (sF ts te) (eF ts te) 1) := by
                  have hm := Quad2.mem_divF hS hhs hhe (Quad2.mem_smulInt (-8) hP) hsM (by rw [hd1])
                  rw [hd1] at hm
                  exact Eq.mpr (congrArg (Quad2.Mem S hs he _)
                    (by ext ts te; unfold oddRpDiagODECoeffReg; push_cast; ring)) hm
                have hc2m : c2.Mem S hs he
                    (fun ts te => oddRpDiagODECoeffReg (sF ts te) (eF ts te) 2) := by
                  have hnum := freeScalarR2Quad2_mem hS hhs hhe hsM heM
                  have hden := Quad2.mem_mulF hS hhs hhe hsM
                    (Quad2.mem_add hsM (Quad2.mem_ofInt hS hs he 1))
                  have hm := Quad2.mem_divF hS hhs hhe hnum hden (by rw [hd2])
                  rw [hd2] at hm
                  exact Eq.mpr (congrArg (Quad2.Mem S hs he _)
                    (by ext ts te; unfold oddRpDiagODECoeffReg; push_cast; ring)) hm
                have h0 : ∀ i < ([c2, c1, Quad2.ofInt S 1] : List Quad2).length,
                    (([c2, c1, Quad2.ofInt S 1] : List Quad2).getD i Quad2.zero).Mem S hs he
                      (fun ts te => oddRpDiagODECoeffReg (sF ts te) (eF ts te)
                        (K' + 2 - K' - i)) := by
                  intro i hi
                  have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
                  rcases hi3 with rfl | rfl | rfl
                  · have : K' + 2 - K' - 0 = 2 := by omega
                    rw [this]; simpa using hc2m
                  · have : K' + 2 - K' - 1 = 1 := by omega
                    rw [this]; simpa using hc1
                  · have : K' + 2 - K' - 2 = 0 := by omega
                    rw [this]; simpa using hc0
                have hres := oddRpDiagODECoeffsQuad2_go_gen_mem hS hhs hhe (K' + 2) hsM hc2 hP
                  (fun ts te m => oddRpDiagODECoeffReg_add_three (sF ts te) (eF ts te) m)
                  K' (by omega) (by omega) _ (by simp) h0 hok
                intro k hk; exact hres.2 k (by omega)

theorem oddRpDiagODECoeffsQuad2Res_mem {S : ℕ} (hS : 0 < S) {hs he : ℝ} {hsI heI : SInterval}
    (hhs : hsI.Mem S hs) (hhe : heI.Mem S he)
    {dsQ twoC2 PQ : Quad2} {sF eF : ℝ → ℝ → ℝ} (K : ℕ)
    (hsM : dsQ.Mem S hs he sF)
    (hc2 : twoC2.Mem S hs he (fun ts te => 2 * diagODEC2 (sF ts te) 0))
    (hP : PQ.Mem S hs he (fun ts te => -((eF ts te - sF ts te) ^ 2 / 4)))
    (hok : (oddRpDiagODECoeffsQuad2Res S hsI heI dsQ twoC2 PQ K).2 = true) :
    ∀ k < K, ((oddRpDiagODECoeffsQuad2Res S hsI heI dsQ twoC2 PQ K).1.getD k Quad2.zero).Mem
      S hs he (fun ts te => oddRpDiagODECoeffRes (sF ts te) (eF ts te) k) := by
  unfold oddRpDiagODECoeffsQuad2Res at hok ⊢
  cases K with
  | zero => intro k hk; omega
  | succ K1 =>
    cases K1 with
    | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simpa [oddRpDiagODECoeffRes] using Quad2.mem_zero S hs he
    | succ K2 =>
      cases K2 with
      | zero =>
        intro k hk
        have hk2 : k = 0 ∨ k = 1 := by omega
        rcases hk2 with rfl | rfl
        · simpa [oddRpDiagODECoeffRes] using Quad2.mem_zero S hs he
        · simpa [oddRpDiagODECoeffRes] using Quad2.mem_zero S hs he
      | succ K' =>
        dsimp only at hok ⊢
        simp only [Quad2.strict_eq] at hok ⊢
        cases hd2 : (Quad2.ofInt S 1).divF S hsI heI
            (dsQ.mulF S hsI heI (dsQ.add (Quad2.ofInt S 1))) with
        | mk c2 ok2 =>
          rw [hd2] at hok
          dsimp only at hok ⊢
          cases ok2
          · simp at hok
          · simp only [↓reduceIte] at hok ⊢
            have hc0 : Quad2.zero.Mem S hs he
                (fun ts te => oddRpDiagODECoeffRes (sF ts te) (eF ts te) 0) := by
              simpa [oddRpDiagODECoeffRes] using Quad2.mem_zero S hs he
            have hc1 : Quad2.zero.Mem S hs he
                (fun ts te => oddRpDiagODECoeffRes (sF ts te) (eF ts te) 1) := by
              simpa [oddRpDiagODECoeffRes] using Quad2.mem_zero S hs he
            have hc2m : c2.Mem S hs he
                (fun ts te => oddRpDiagODECoeffRes (sF ts te) (eF ts te) 2) := by
              have hnum := Quad2.mem_ofInt hS hs he 1
              have hden := Quad2.mem_mulF hS hhs hhe hsM
                (Quad2.mem_add hsM (Quad2.mem_ofInt hS hs he 1))
              have hm := Quad2.mem_divF hS hhs hhe hnum hden (by rw [hd2])
              rw [hd2] at hm
              exact Eq.mpr (congrArg (Quad2.Mem S hs he _)
                (by ext ts te; unfold oddRpDiagODECoeffRes; push_cast; ring)) hm
            have h0 : ∀ i < ([c2, Quad2.zero, Quad2.zero] : List Quad2).length,
                (([c2, Quad2.zero, Quad2.zero] : List Quad2).getD i Quad2.zero).Mem S hs he
                  (fun ts te => oddRpDiagODECoeffRes (sF ts te) (eF ts te)
                    (K' + 2 - K' - i)) := by
              intro i hi
              have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
              rcases hi3 with rfl | rfl | rfl
              · have : K' + 2 - K' - 0 = 2 := by omega
                rw [this]; simpa using hc2m
              · have : K' + 2 - K' - 1 = 1 := by omega
                rw [this]; simpa using hc1
              · have : K' + 2 - K' - 2 = 0 := by omega
                rw [this]; simpa using hc0
            have hres := oddRpDiagODECoeffsQuad2_go_gen_mem hS hhs hhe (K' + 2) hsM hc2 hP
              (fun ts te m => oddRpDiagODECoeffRes_add_three (sF ts te) (eF ts te) m)
              K' (by omega) (by omega) _ (by simp) h0 hok
            intro k hk; exact hres.2 k (by omega)

end FreeScalarQuad2

section FreeScalarCert

private theorem quad2_psd_fs {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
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

private theorem casimir3d_ge_cone_lo_fs {wStart p0N : ℤ} {Dw Dp : ℕ}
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

private theorem exists_subgrid_idx_fs {lo hi x : ℝ} {n : ℕ} (hn : 0 < n)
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

/-- Regular+residue free-scalar split isolated `2 × 2` PSD checker in `Quad2`. -/
def checkIsoQuad2FreeScalarSplitCell (S L M : ℕ) (sqrt2I : SInterval) (roots : List SInterval)
    (m11C3 m12C3 m22C3 : WPolyC3) (pPosQ2 pNegQ2 : WPolyQ2)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ)
    (csLo csHi ceLo ceHi : ℤ) (DrC : ℕ)
    (p0N : ℤ) (Dp Keps Ksig : ℕ) : Bool :=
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
      ((SInterval.ofInt S 3).sub (sqrt2I.smulInt 2)).strict fun rhoI =>
      (rhoI.mulF S rhoI).strict fun rho2I =>
      SInterval.strictList (SInterval.powListF S rho2I Keps) fun rho2Pows =>
      SInterval.strictList (SInterval.powListF S rhoI Ksig) fun rhoPows =>
      (rectMidI S sLoN sHiN Dr).strict fun sMid =>
      (rectMidI S eLoN eHiN Dr).strict fun eMid =>
      (SInterval.ofRat S (sLoN + sHiN + eLoN + eHiN) (4 * Dr)).strict fun sigMid =>
      (rectMidI S csLo csHi DrC).strict fun sC =>
      (rectHalfI S csLo csHi DrC).strict fun hsC =>
      (rectMidI S ceLo ceHi DrC).strict fun eC =>
      (rectHalfI S ceLo ceHi DrC).strict fun heC =>
      (⟨sC, SInterval.ofInt S 1, SInterval.zero, SInterval.zero, SInterval.zero,
        SInterval.zero, SInterval.zero⟩ : Quad2).strict fun dsQ =>
      (⟨eC, SInterval.zero, SInterval.ofInt S 1, SInterval.zero, SInterval.zero,
        SInterval.zero, SInterval.zero⟩ : Quad2).strict fun deQ =>
      (⟨sC.sub sMid, SInterval.ofInt S 1, SInterval.zero, SInterval.zero, SInterval.zero,
        SInterval.zero, SInterval.zero⟩ : Quad2).strict fun tsGlob =>
      (⟨eC.sub eMid, SInterval.zero, SInterval.ofInt S 1, SInterval.zero, SInterval.zero,
        SInterval.zero, SInterval.zero⟩ : Quad2).strict fun teGlob =>
      (⟨((sC.add eC).divNat 2).sub sigMid, (SInterval.ofInt S 1).divNat 2,
        (SInterval.ofInt S 1).divNat 2, SInterval.zero, SInterval.zero, SInterval.zero,
        SInterval.zero⟩ : Quad2).strict fun tSigGlob =>
      (deQ.mulF S hsC heC (deQ.sub (Quad2.ofInt S 3))).strict fun cEpsQ =>
      (dsQ.mulF S hsC heC (dsQ.sub (Quad2.ofInt S 3))).strict fun cSigQ =>
      (deQ.sub dsQ).strict fun delQ =>
      (((delQ.mulF S hsC heC delQ).divNat 4).neg).strict fun PQ =>
      Quad2.strictList (Quad2.powListF S hsC heC cEpsQ (L / 2)) fun cPowsE =>
      Quad2.strictList (Quad2.powListF S hsC heC cSigQ (L / 2)) fun cPowsS =>
      match evenDiagODECoeffsQuad2 S hsC heC deQ cEpsQ Quad2.zero 0 Keps,
            oddRpDiagODECoeffsQuad2Reg S hsC heC dsQ deQ cSigQ PQ Ksig,
            oddRpDiagODECoeffsQuad2Res S hsC heC dsQ cSigQ PQ Ksig,
            isoKappaQuad2 S M roots lnB csLo csHi ceLo ceHi DrC hsC heC with
      | (csE, okE), (csReg, okReg), (csRes, okRes), (kapQ, okK) =>
        if !(okE && okReg && okRes && okK) then false
        else
          Quad2.strictList csE fun csE =>
          Quad2.strictList csReg fun csReg =>
          Quad2.strictList csRes fun csRes =>
          kapQ.strict fun kapQ =>
          (evalWPolyC3Quad2Head S L hsC heC tsGlob deQ cPowsE rho2Pows csE Keps
            m11C3).strict fun e11 =>
          (evalWPolyC3Quad2Head S L hsC heC tSigGlob deQ cPowsE rho2Pows csE Keps
            m12C3).strict fun e12 =>
          (evalWPolyC3Quad2Head S L hsC heC teGlob deQ cPowsE rho2Pows csE Keps
            m22C3).strict fun e22 =>
          (evalOddQ2Quad2Head S L hsC heC tsGlob teGlob dsQ cPowsS rhoPows csReg
            Ksig pPosQ2 pNegQ2).strict fun sReg =>
          (evalOddQ2Quad2Head S L hsC heC tsGlob teGlob dsQ cPowsS rhoPows csRes
            Ksig pPosQ2 pNegQ2).strict fun sRes =>
          (e11.add (sReg.mulF S hsC heC kapQ)).strict fun m11Reg =>
          ((m11Reg.mulF S hsC heC e22).sub (e12.mulF S hsC heC e12)).strict fun detReg =>
          m11Reg.isNonnegBern S hsC heC && e22.isNonnegBern S hsC heC &&
            detReg.isNonnegBern S hsC heC && sRes.isNonnegBern S hsC heC

/-- Uniform `nS × nE` subgrid wrapper for `checkIsoQuad2FreeScalarSplitCell`. -/
def checkIsoQuad2FreeScalarSplitSubGrid (S L M : ℕ) (sqrt2I : SInterval) (roots : List SInterval)
    (m11C3 m12C3 m22C3 : WPolyC3) (pPosQ2 pNegQ2 : WPolyQ2)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ)
    (p0N : ℤ) (Dp Keps Ksig nS nE : ℕ) : Bool :=
  decide (0 < nS) && decide (0 < nE) &&
  let DrC := Dr * nS * nE
  (List.range nS).all fun i =>
    let csLo := (sLoN * (nS : ℤ) + (i : ℤ) * (sHiN - sLoN)) * (nE : ℤ)
    let csHi := (sLoN * (nS : ℤ) + ((i + 1 : ℕ) : ℤ) * (sHiN - sLoN)) * (nE : ℤ)
    (List.range nE).all fun j =>
      let ceLo := (eLoN * (nE : ℤ) + (j : ℤ) * (eHiN - eLoN)) * (nS : ℤ)
      let ceHi := (eLoN * (nE : ℤ) + ((j + 1 : ℕ) : ℤ) * (eHiN - eLoN)) * (nS : ℤ)
      checkIsoQuad2FreeScalarSplitCell S L M sqrt2I roots m11C3 m12C3 m22C3 pPosQ2 pNegQ2
        sLoN sHiN eLoN eHiN Dr csLo csHi ceLo ceHi DrC p0N Dp Keps Ksig

theorem checkIsoQuad2FreeScalarSplitSubGrid_of_cells {S L M : ℕ} {sqrt2I : SInterval}
    {roots : List SInterval} {m11C3 m12C3 m22C3 : WPolyC3} {pPosQ2 pNegQ2 : WPolyQ2}
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} {p0N : ℤ} {Dp Keps Ksig nS nE : ℕ}
    (hnS : 0 < nS) (hnE : 0 < nE)
    (hcells : ∀ i < nS, ∀ j < nE,
      checkIsoQuad2FreeScalarSplitCell S L M sqrt2I roots m11C3 m12C3 m22C3 pPosQ2 pNegQ2
        sLoN sHiN eLoN eHiN Dr
        ((sLoN * (nS : ℤ) + (i : ℤ) * (sHiN - sLoN)) * (nE : ℤ))
        ((sLoN * (nS : ℤ) + ((i + 1 : ℕ) : ℤ) * (sHiN - sLoN)) * (nE : ℤ))
        ((eLoN * (nE : ℤ) + (j : ℤ) * (eHiN - eLoN)) * (nS : ℤ))
        ((eLoN * (nE : ℤ) + ((j + 1 : ℕ) : ℤ) * (eHiN - eLoN)) * (nS : ℤ))
        (Dr * nS * nE) p0N Dp Keps Ksig = true) :
    checkIsoQuad2FreeScalarSplitSubGrid S L M sqrt2I roots m11C3 m12C3 m22C3 pPosQ2 pNegQ2
      sLoN sHiN eLoN eHiN Dr p0N Dp Keps Ksig nS nE = true := by
  unfold checkIsoQuad2FreeScalarSplitSubGrid
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  exact ⟨⟨hnS, hnE⟩, hcells⟩

private theorem isoFreeScalarTailSum_nonneg.{u, v} {L : ℕ} (hL : Odd L)
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {csLo csHi ceLo : ℤ} {DrC : ℕ} (hDrC : 0 < DrC)
    {wStart p0N : ℤ} {Dw Dp Keps Ksig : ℕ}
    (hDw : 0 < Dw) (hDp : 0 < Dp) (hp0 : 0 < p0N)
    (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    (hs_lt : csHi < (DrC : ℤ))
    (hcutE : p0N * (DrC : ℤ) ≤ (ceLo + 2 * (Keps : ℤ) * (DrC : ℤ)) * (Dp : ℤ))
    (hcutS : p0N * (DrC : ℤ) ≤ (csLo + (Ksig : ℤ) * (DrC : ℤ)) * (Dp : ℤ))
    {s0 e0 σ0 ds de : ℝ}
    (hcs0 : (csLo : ℝ) / (DrC : ℝ) ≤ ds) (hcs1 : ds ≤ (csHi : ℝ) / (DrC : ℝ))
    (hce0 : (ceLo : ℝ) / (DrC : ℝ) ≤ de)
    {f11 f12 f22 : ℝ → ℝ → ℝ → ℝ}
    (hquad : ∀ C p x y,
      (Dα : ℝ) * evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y =
        f11 (ds - s0) C p * x ^ 2 + 2 * f12 ((ds + de) / 2 - σ0) C p * x * y +
        f22 (de - e0) C p * y ^ 2)
    (hconeE : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      ∀ x y : ℝ, 0 ≤ evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y)
    (hconeO : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p ∧
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p)
    (Sol : MixedCorrelator3DSolutionODE.{u, v} L hL ds de) (x y : ℝ)
    (hreg :
      0 ≤ (∑ j ∈ Finset.range Keps, evenDiagODECoeff de 0 j * rhoCoord (1 / 2) ^ (2 * j) *
            f11 (ds - s0) (casimir3d de 0) (de + 2 * j) +
          (∑ j ∈ Finset.range Ksig,
            oddRpDiagODECoeffReg ds de j * rhoCoord (1 / 2) ^ j *
              (if j % 2 = 0 then
                (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d ds 0) 1
                  (ds + j)
               else
                (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d ds 0) (-1)
                  (ds + j))) *
            (4 * rhoCoord (1 / 2)) ^ (ds - de)) * x ^ 2 +
        2 * (∑ j ∈ Finset.range Keps, evenDiagODECoeff de 0 j * rhoCoord (1 / 2) ^ (2 * j) *
            f12 ((ds + de) / 2 - σ0) (casimir3d de 0) (de + 2 * j)) * x * y +
        (∑ j ∈ Finset.range Keps, evenDiagODECoeff de 0 j * rhoCoord (1 / 2) ^ (2 * j) *
            f22 (de - e0) (casimir3d de 0) (de + 2 * j)) * y ^ 2)
    (hres :
      0 ≤ ∑ j ∈ Finset.range Ksig,
        oddRpDiagODECoeffRes ds de j * rhoCoord (1 / 2) ^ j *
          (if j % 2 = 0 then
            (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d ds 0) 1 (ds + j)
           else
            (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d ds 0) (-1)
              (ds + j))) :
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
  have hDrCR : (0 : ℝ) < (DrC : ℝ) := by exact_mod_cast hDrC
  have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hDα_pos : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  have hds_lt : ds < 1 := by
    have h1 : (csHi : ℝ) / (DrC : ℝ) < 1 := (div_lt_one hDrCR).mpr (by exact_mod_cast hs_lt)
    linarith
  have h4r_pos : 0 < 4 * rhoCoord (1 / 2) := four_rhoCoord_half_pos
  have hrho_pos : 0 < rhoCoord (1 / 2) := by linarith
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
  have hC0_le := casimir3d_ge_cone_lo_fs hDw hDp hp0 hbound
  have htailE : 0 ≤ ∑' k, fE (k + Keps) := tsum_nonneg fun k => by
    refine mul_nonneg (mul_nonneg (Sol.epsBlock.hc_nonneg _) (radialPow_zero_pos _).le) ?_
    have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ de + 2 * ((k + Keps : ℕ) : ℝ) := by
      have hcutR : (p0N : ℝ) * (DrC : ℝ) ≤
          ((ceLo : ℝ) + 2 * (Keps : ℝ) * (DrC : ℝ)) * (Dp : ℝ) := by exact_mod_cast hcutE
      have h1 : (ceLo : ℝ) ≤ de * (DrC : ℝ) := (div_le_iff₀ hDrCR).mp hce0
      have hkR : (Keps : ℝ) ≤ ((k + Keps : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left Keps k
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
      have hkR : (Ksig : ℝ) ≤ ((k + Ksig : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left Ksig k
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
  have hprefE : Sol.epsBlock.F.levelSum 0 * radialPow de 0 = (4 * rhoCoord (1 / 2)) ^ de := by
    rw [Sol.heps_norm]; unfold radialPow; simp only [add_zero]
    rw [Real.mul_rpow (by positivity) hrho_pos.le]
  have hprefS : Sol.sigBlock.F.rpCoeff 0 * radialPow ds 0 =
      (4 * rhoCoord (1 / 2)) ^ de * (4 * rhoCoord (1 / 2)) ^ (ds - de) := by
    rw [Sol.hsig_norm]; unfold radialPow; simp only [add_zero]
    rw [← Real.rpow_add h4r_pos, add_sub_cancel, Real.mul_rpow (by positivity) hrho_pos.le]
  have hratE : ∀ k, Sol.epsBlock.F.levelSum (2 * k) =
      Sol.epsBlock.F.levelSum 0 * evenDiagODECoeff de 0 k :=
    Sol.heps_ode.eq_mul_coeff (fun k hk => (evenDiagODEPivot_pos (Or.inl ⟨rfl, hde_gt⟩) hk).ne')
  have hratS : ∀ k, Sol.sigBlock.F.rpCoeff k =
      Sol.sigBlock.F.rpCoeff 0 * oddRpDiagODECoeff ds 0 (de - ds) k :=
    Sol.hsig_ode.eq_mul_coeff (fun n hn => by
      have hpiv := diagODER0_eq_pivot ds 0 n
      have hc4 : diagODEC4 ds 0 = 0 := by unfold diagODEC4; simp
      rw [hpiv]
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : 2 * ds + (n : ℝ) - 3 ≠ 0 := by
        rcases eq_or_lt_of_le (show 1 ≤ n from hn) with rfl | h2
        · push_cast; linarith
        · have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
          linarith
      have h2 : ds + (n : ℝ) - (0 : ℕ) - 2 ≠ 0 := by
        rcases eq_or_lt_of_le (show 1 ≤ n from hn) with rfl | h2
        · simp; linarith
        · have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
          simp; linarith
      have h3 : ds + (n : ℝ) + (0 : ℕ) - 1 ≠ 0 := by
        simp; linarith
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hnR.ne' h1) h2) h3)
  have hheadE : ∑ k ∈ Finset.range Keps, fE k =
      (4 * rhoCoord (1 / 2)) ^ de * ∑ k ∈ Finset.range Keps,
        evenDiagODECoeff de 0 k * rhoCoord (1 / 2) ^ (2 * k) *
          evenQuadL hL α ds de (casimir3d de 0) (de + 2 * k) x y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpow : radialPow (de + 2 * (k : ℝ)) 0 = radialPow de 0 * rhoCoord (1 / 2) ^ (2 * k) := by
      simp only [radialPow, add_zero]
      rw [Real.rpow_add hrho_pos, show (2 : ℝ) * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    dsimp only [fE]
    rw [hratE k, hpow, ← hprefE]; ring
  have hheadS : ∑ k ∈ Finset.range Ksig, fS k =
      (4 * rhoCoord (1 / 2)) ^ de * ((4 * rhoCoord (1 / 2)) ^ (ds - de) *
        ∑ k ∈ Finset.range Ksig, oddRpDiagODECoeff ds 0 (de - ds) k *
          rhoCoord (1 / 2) ^ k *
          oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpow : radialPow (ds + (k : ℝ)) 0 = radialPow ds 0 * rhoCoord (1 / 2) ^ k := by
      simp only [radialPow, add_zero]
      rw [Real.rpow_add hrho_pos, Real.rpow_natCast]
    dsimp only [fS]
    rw [hratS k, hpow]
    calc Sol.sigBlock.F.rpCoeff 0 * oddRpDiagODECoeff ds 0 (de - ds) k *
            (radialPow ds 0 * rhoCoord (1 / 2) ^ k) *
            oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k)
        = (Sol.sigBlock.F.rpCoeff 0 * radialPow ds 0) *
            (oddRpDiagODECoeff ds 0 (de - ds) k * rhoCoord (1 / 2) ^ k *
              oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k)) := by ring
      _ = _ := by rw [hprefS]; ring
  have hS_split : (Dα : ℝ) * ∑ j ∈ Finset.range Ksig,
        oddRpDiagODECoeff ds 0 (de - ds) j * rhoCoord (1 / 2) ^ j *
          oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + j)) (ds + j) =
      (∑ j ∈ Finset.range Ksig, oddRpDiagODECoeffReg ds de j * rhoCoord (1 / 2) ^ j *
        (if j % 2 = 0 then (Dα : ℝ) * oddPsiL hL α ds de (casimir3d ds 0) 1 (ds + j)
         else (Dα : ℝ) * oddPsiL hL α ds de (casimir3d ds 0) (-1) (ds + j))) +
      (2 * de ^ 2 * (de - 1) ^ 2 / (2 * ds - 1)) *
        (∑ j ∈ Finset.range Ksig, oddRpDiagODECoeffRes ds de j * rhoCoord (1 / 2) ^ j *
          (if j % 2 = 0 then (Dα : ℝ) * oddPsiL hL α ds de (casimir3d ds 0) 1 (ds + j)
           else (Dα : ℝ) * oddPsiL hL α ds de (casimir3d ds 0) (-1) (ds + j))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [oddRpDiagODECoeff_split hds_gt hds_lt de j]
    have hpar : ((-1 : ℝ) ^ (0 + j)) = if j % 2 = 0 then 1 else -1 := by
      simp only [Nat.zero_add]
      rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm : (m + m) % 2 = 0 := by omega
        rw [hm, show m + m = 2 * m by omega, pow_mul, neg_one_sq, one_pow]; simp
      · rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]; simp
    rw [hpar]
    split_ifs <;> ring
  have hE_sum : (Dα : ℝ) * ∑ j ∈ Finset.range Keps,
        evenDiagODECoeff de 0 j * rhoCoord (1 / 2) ^ (2 * j) *
          evenQuadL hL α ds de (casimir3d de 0) (de + 2 * j) x y =
      (∑ j ∈ Finset.range Keps, evenDiagODECoeff de 0 j * rhoCoord (1 / 2) ^ (2 * j) *
        f11 (ds - s0) (casimir3d de 0) (de + 2 * j)) * x ^ 2 +
      2 * (∑ j ∈ Finset.range Keps, evenDiagODECoeff de 0 j * rhoCoord (1 / 2) ^ (2 * j) *
        f12 ((ds + de) / 2 - σ0) (casimir3d de 0) (de + 2 * j)) * x * y +
      (∑ j ∈ Finset.range Keps, evenDiagODECoeff de 0 j * rhoCoord (1 / 2) ^ (2 * j) *
        f22 (de - e0) (casimir3d de 0) (de + 2 * j)) * y ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hq := hquad (casimir3d de 0) (de + 2 * j) x y
    calc (Dα : ℝ) * (evenDiagODECoeff de 0 j * rhoCoord (1 / 2) ^ (2 * j) *
            evenQuadL hL α ds de (casimir3d de 0) (de + 2 * j) x y)
        = evenDiagODECoeff de 0 j * rhoCoord (1 / 2) ^ (2 * j) *
            ((Dα : ℝ) * evenQuadL hL α ds de (casimir3d de 0) (de + 2 * j) x y) := by ring
      _ = _ := by rw [hq]; ring
  have hcoeff_nn : 0 ≤ 2 * de ^ 2 * (de - 1) ^ 2 / (2 * ds - 1) :=
    div_nonneg (by positivity) (by linarith)
  have hκ_nn : 0 ≤ (4 * rhoCoord (1 / 2)) ^ (ds - de) := (Real.rpow_pos_of_pos h4r_pos _).le
  have hhead_comb : 0 ≤ (Dα : ℝ) * (∑ k ∈ Finset.range Keps,
        evenDiagODECoeff de 0 k * rhoCoord (1 / 2) ^ (2 * k) *
          evenQuadL hL α ds de (casimir3d de 0) (de + 2 * k) x y +
      x ^ 2 * ((4 * rhoCoord (1 / 2)) ^ (ds - de) * ∑ k ∈ Finset.range Ksig,
        oddRpDiagODECoeff ds 0 (de - ds) k * rhoCoord (1 / 2) ^ k *
          oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k))) := by
    rw [mul_add, hE_sum]
    have hS_mul : (Dα : ℝ) * (x ^ 2 * ((4 * rhoCoord (1 / 2)) ^ (ds - de) *
          ∑ k ∈ Finset.range Ksig, oddRpDiagODECoeff ds 0 (de - ds) k *
            rhoCoord (1 / 2) ^ k *
            oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k))) =
        (((Dα : ℝ) * ∑ k ∈ Finset.range Ksig, oddRpDiagODECoeff ds 0 (de - ds) k *
            rhoCoord (1 / 2) ^ k *
            oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k)) *
          (4 * rhoCoord (1 / 2)) ^ (ds - de)) * x ^ 2 := by ring
    rw [hS_mul, hS_split]
    have hres_term : 0 ≤ (2 * de ^ 2 * (de - 1) ^ 2 / (2 * ds - 1)) *
        (∑ j ∈ Finset.range Ksig, oddRpDiagODECoeffRes ds de j * rhoCoord (1 / 2) ^ j *
          (if j % 2 = 0 then (Dα : ℝ) * oddPsiL hL α ds de (casimir3d ds 0) 1 (ds + j)
           else (Dα : ℝ) * oddPsiL hL α ds de (casimir3d ds 0) (-1) (ds + j))) *
        (4 * rhoCoord (1 / 2)) ^ (ds - de) * x ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg hcoeff_nn hres) hκ_nn) (sq_nonneg x)
    linarith
  have hhead_nn := nonneg_of_mul_nonneg_right hhead_comb hDα_pos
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

/-- **Soundness of `checkIsoQuad2FreeScalarSplitCell`:** every isolated `(ε, σ)` quadratic form on
a certified regular+residue free-scalar split `Quad2` subgrid cell is nonnegative. -/
theorem isoQuad2FreeScalarSplitCell_nonneg.{u, v} {S L M : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {roots : List SInterval} (hroots : checkDyadicRoots S M sqrt2I roots = true)
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {m11C3 m12C3 m22C3 : WPolyC3} {pPosQ2 pNegQ2 : WPolyQ2}
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr)
    {csLo csHi ceLo ceHi : ℤ} {DrC : ℕ} (hDrC : 0 < DrC)
    {wStart p0N : ℤ} {Dw Dp Keps Ksig : ℕ}
    (hDw : 0 < Dw) (hDp : 0 < Dp) (hp0 : 0 < p0N)
    (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    (hcell : checkIsoQuad2FreeScalarSplitCell S L M sqrt2I roots m11C3 m12C3 m22C3 pPosQ2 pNegQ2
      sLoN sHiN eLoN eHiN Dr csLo csHi ceLo ceHi DrC p0N Dp Keps Ksig = true)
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
  have hDr2 : 0 < 2 * Dr := by omega
  have hDr4 : 0 < 4 * Dr := by omega
  have hDrC2 : 0 < 2 * DrC := by omega
  have hDrR : (0 : ℝ) < (Dr : ℝ) := by exact_mod_cast hDr
  have hDrCR : (0 : ℝ) < (DrC : ℝ) := by exact_mod_cast hDrC
  unfold checkIsoQuad2FreeScalarSplitCell at hcell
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
      cases hEode : evenDiagODECoeffsQuad2 S hsC heC deQ cEpsQ Quad2.zero 0 Keps with
      | mk csE okE =>
        cases hRegode : oddRpDiagODECoeffsQuad2Reg S hsC heC dsQ deQ cSigQ PQ Ksig with
        | mk csReg okReg =>
          cases hResode : oddRpDiagODECoeffsQuad2Res S hsC heC dsQ cSigQ PQ Ksig with
          | mk csRes okRes =>
            cases hKap : isoKappaQuad2 S M roots lnB csLo csHi ceLo ceHi DrC hsC heC with
            | mk kapQ okK =>
              rw [hEode, hRegode, hResode, hKap] at hrest
              cases okE <;> cases okReg <;> cases okRes <;> cases okK <;>
                simp only [Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true,
                  ↓reduceIte, Bool.false_eq_true] at hrest
              simp only [Bool.and_eq_true] at hrest
              rcases hrest with ⟨⟨⟨hm11_ok, he22_ok⟩, hdet_ok⟩, hsRes_ok⟩
              have hcsE_mem : ∀ k < Keps, (csE.getD k Quad2.zero).Mem S hsC_R heC_R
                  (fun _ te => evenDiagODECoeff (e0C + te) 0 k) := by
                have hm := evenDiagODECoeffsQuad2_mem hS hhsCM hheCM 0 Keps hdeQ hc2E hc4E
                  (by rw [hEode])
                rw [hEode] at hm; exact hm
              have hcsReg_mem : ∀ k < Ksig, (csReg.getD k Quad2.zero).Mem S hsC_R heC_R
                  (fun ts te => oddRpDiagODECoeffReg (s0C + ts) (e0C + te) k) := by
                have hm := oddRpDiagODECoeffsQuad2Reg_mem hS hhsCM hheCM Ksig hdsQ hdeQ hc2S hPQ
                  (by rw [hRegode])
                rw [hRegode] at hm; exact hm
              have hcsRes_mem : ∀ k < Ksig, (csRes.getD k Quad2.zero).Mem S hsC_R heC_R
                  (fun ts te => oddRpDiagODECoeffRes (s0C + ts) (e0C + te) k) := by
                have hm := oddRpDiagODECoeffsQuad2Res_mem hS hhsCM hheCM Ksig hdsQ hc2S hPQ
                  (by rw [hResode])
                rw [hResode] at hm; exact hm
              have hkap_mem : kapQ.Mem S hsC_R heC_R
                  (fun ts te => (4 * rhoCoord (1 / 2)) ^ ((s0C + ts) - (e0C + te))) := by
                have hm := isoKappaQuad2_mem hS h2 hroots hlnM hDrC hhsCM hheCM (by rw [hKap])
                rw [hKap] at hm; exact hm
              have hrhoM : ((SInterval.ofInt S 3).sub (sqrt2I.smulInt 2)).Mem S
                  (rhoCoord (1 / 2)) := by
                rw [rhoCoord_half_eq]
                simpa using SInterval.mem_sub (SInterval.mem_ofInt hS 3)
                  (SInterval.mem_smulInt 2 h2)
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
              have he12M := evalWPolyC3Quad2Head_mem hS hhsCM hheCM htSigGlob hdeQ htSig_bd
                hcPowsE.2 hrho2P.2 (by omega) hcsE_mem hm12
              have he22M := evalWPolyC3Quad2Head_mem hS hhsCM hheCM hteGlob hdeQ hte_bd hcPowsE.2
                hrho2P.2 (by omega) hcsE_mem hm22
              have hsRegM := evalOddQ2Quad2Head_mem hS hhsCM hheCM htsGlob hteGlob hdsQ
                hts_bd hte_bd hcPowsS.2 hrhoP.2 (by omega) hcsReg_mem hPos hNeg
              have hsResM := evalOddQ2Quad2Head_mem hS hhsCM hheCM htsGlob hteGlob hdsQ
                hts_bd hte_bd hcPowsS.2 hrhoP.2 (by omega) hcsRes_mem hPos hNeg
              have hm11RegM := Quad2.mem_add he11M (Quad2.mem_mulF hS hhsCM hheCM hsRegM hkap_mem)
              have hdetRegM := Quad2.mem_sub (Quad2.mem_mulF hS hhsCM hheCM hm11RegM he22M)
                (Quad2.mem_mulF hS hhsCM hheCM he12M he12M)
              set ts0 : ℝ := ds - s0C
              set te0 : ℝ := de - e0C
              have hts0_lo : -hsC_R ≤ ts0 := by linarith
              have hts0_hi : ts0 ≤ hsC_R := by linarith
              have hte0_lo : -heC_R ≤ te0 := by linarith
              have hte0_hi : te0 ≤ heC_R := by linarith
              have hs0_add : s0C + ts0 = ds := by ring
              have he0_add : e0C + te0 = de := by ring
              have hm11_nn := Quad2.nonneg_of_isNonnegBern hS hhsCM hheCM hhsC_nn hheC_nn
                hm11RegM hm11_ok hts0_lo hts0_hi hte0_lo hte0_hi
              have he22_nn := Quad2.nonneg_of_isNonnegBern hS hhsCM hheCM hhsC_nn hheC_nn
                he22M he22_ok hts0_lo hts0_hi hte0_lo hte0_hi
              have hdet_nn := Quad2.nonneg_of_isNonnegBern hS hhsCM hheCM hhsC_nn hheC_nn
                hdetRegM hdet_ok hts0_lo hts0_hi hte0_lo hte0_hi
              have hsRes_nn := Quad2.nonneg_of_isNonnegBern hS hhsCM hheCM hhsC_nn hheC_nn
                hsResM hsRes_ok hts0_lo hts0_hi hte0_lo hte0_hi
              have hreg_psd := quad2_psd_fs hm11_nn he22_nn
                (by convert hdet_nn using 1; congr 1; exact sq _) x y
              have hs_sub : s0 + (ds - s0) = ds := by ring
              have he_sub : e0 + (de - e0) = de := by ring
              simp only [hs0_add, he0_add, hs_sub, he_sub, ← pow_mul] at hreg_psd hsRes_nn
              exact isoFreeScalarTailSum_nonneg hL hDα αList hDrC hDw hDp hp0 hbound
                hs_lt hcutE hcutS hcs0 hcs1 hce0 hquad hconeE hconeO Sol x y hreg_psd hsRes_nn

/-- **Master Fast Free-Scalar Split 2D-Rectangle Exclusion Theorem:**
certifies rectangles touching `Δ_σ = 1/2` across the 3D free-scalar point `(1/2, 1)` by splitting
the `ℓ = 0` odd ODE into regular + `(2 de² (de - 1)² / (2 ds - 1)) * residue` parts. -/
theorem not_isingMixedODE_on_rect_bi_fast_freescalar_split.{u, v} (S L M : ℕ) (hL : Odd L)
    (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {roots : List SInterval} (hroots : checkDyadicRoots S M sqrt2I roots = true)
    (Dα : ℕ) (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    (eqTableW : List (List WPolyI))
    (pmTableC3 rpTableC3 : List (List WPolyC3))
    (m11C3 m12C3 m22C3 : WPolyC3) (pPosQ2 pNegQ2 : WPolyQ2)
    (m11Col m12Col m22Col pPosCol pNegCol : WPolyI)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) (hDr : 0 < Dr) (hsle : sLoN ≤ sHiN) (hele : eLoN ≤ eHiN)
    (wStart wEnd p0N : ℤ) (Dw Dp : ℕ) (ws : List ℤ)
    (hDw : 0 < Dw) (hDp : 0 < Dp) (hp0 : 0 < p0N)
    (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    (hwEnd : (wEnd : ℝ) / (Dw : ℝ) = 1)
    (hhead : ws.head? = some wStart) (hlast : ws.getLast? = some wEnd)
    (Keps Ksig nS nE : ℕ)
    (evenSpins : List (List EvenFastBox)) (oddSpins : List (List OddFastBox))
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
    (hm11Col : WPolyI.checkEncloses L (m11C3.collapse S L (rectHalfI S sLoN sHiN Dr)) m11Col = true)
    (hm12Col : WPolyI.checkEncloses L
      (m12C3.collapse S L (SInterval.ofRat S (sHiN - sLoN + (eHiN - eLoN)) (4 * Dr))) m12Col =
      true)
    (hm22Col : WPolyI.checkEncloses L (m22C3.collapse S L (rectHalfI S eLoN eHiN Dr)) m22Col = true)
    (hpPosCol : WPolyI.checkEncloses L
      (pPosQ2.collapse S L (rectHalfI S sLoN sHiN Dr) (rectHalfI S eLoN eHiN Dr)) pPosCol = true)
    (hpNegCol : WPolyI.checkEncloses L
      (pNegQ2.collapse S L (rectHalfI S sLoN sHiN Dr) (rectHalfI S eLoN eHiN Dr)) pNegCol = true)
    (hconeE : allPsdConePartitionC3 S L (rectHalfI S sLoN sHiN Dr)
      (SInterval.ofRat S (sHiN - sLoN + (eHiN - eLoN)) (4 * Dr))
      (rectHalfI S eLoN eHiN Dr) m11C3 m12C3 m22C3 p0N Dw Dp ws = true)
    (hconePos : allNonnegConePartitionQ2 S L (rectHalfI S sLoN sHiN Dr)
      (rectHalfI S eLoN eHiN Dr) pPosQ2 p0N Dw Dp ws = true)
    (hconeNeg : allNonnegConePartitionQ2 S L (rectHalfI S sLoN sHiN Dr)
      (rectHalfI S eLoN eHiN Dr) pNegQ2 p0N Dw Dp ws = true)
    (hid : checkIdRectC3 S L αList sLoN sHiN eLoN eHiN Dr = true)
    (hiso : checkIsoQuad2FreeScalarSplitSubGrid S L M sqrt2I roots m11C3 m12C3 m22C3 pPosQ2 pNegQ2
      sLoN sHiN eLoN eHiN Dr p0N Dp Keps Ksig nS nE = true)
    (hE : checkEvenContinuumFast S L sqrt2I m11C3 m12C3 m22C3 m11Col m12Col m22Col
      sLoN sHiN eLoN eHiN Dr p0N Dp evenSpins = true)
    (hO : checkOddContinuumFast S L sqrt2I pPosQ2 pNegQ2 pPosCol pNegCol
      sLoN sHiN eLoN eHiN Dr p0N Dp oddSpins = true)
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
  have hm11C : WPolyEncloses S L m11Col (fun C p => f11 (ds - s0) C p) :=
    (hm11.collapse_encloses hS hhsI hδs0 hδs1).of_checkEncloses hS hm11Col
  have hm12C : WPolyEncloses S L m12Col (fun C p => f12 ((ds + de) / 2 - σ0) C p) :=
    (hm12.collapse_encloses hS hhσI hδσ0 hδσ1).of_checkEncloses hS hm12Col
  have hm22C : WPolyEncloses S L m22Col (fun C p => f22 (de - e0) C p) :=
    (hm22.collapse_encloses hS hheI hδe0 hδe1).of_checkEncloses hS hm22Col
  have hs_sub : ((sLoN + sHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ) + (ds - s0) = ds := by
    dsimp only [s0]; ring
  have he_sub : ((eLoN + eHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ) + (de - e0) = de := by
    dsimp only [e0]; ring
  have hPosC : WPolyEncloses S L pPosCol
      (fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p) := by
    have hc :=
      (hPos.collapse_encloses hS hhsI hheI hhs_nn hhe_nn hδs0 hδs1 hδe0 hδe1).of_checkEncloses
      hS hpPosCol
    simpa only [hs_sub, he_sub] using hc
  have hNegC : WPolyEncloses S L pNegCol
      (fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p) := by
    have hc :=
      (hNeg.collapse_encloses hS hhsI hheI hhs_nn hhe_nn hδs0 hδs1 hδe0 hδe1).of_checkEncloses
      hS hpNegCol
    simpa only [hs_sub, he_sub] using hc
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
    have hp1 := hPos.nonneg_on_cone_q2 hS hhsI hheI hhs_nn hhe_nn hδs0 hδs1 hδe0 hδe1
      wStart wEnd p0N Dw Dp ws hDw hDp hhead hlast hconePos hp hp_pos hC0 hC1'
    have hm1 := hNeg.nonneg_on_cone_q2 hS hhsI hheI hhs_nn hhe_nn hδs0 hδs1 hδe0 hδe1
      wStart wEnd p0N Dw Dp ws hDw hDp hhead hlast hconeNeg hp hp_pos hC0 hC1'
    simp only [hs_sub, he_sub] at hp1 hm1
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
    unfold checkIsoQuad2FreeScalarSplitSubGrid at hiso
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hiso
    rcases hiso with ⟨⟨hnS, hnE⟩, hcells⟩
    obtain ⟨i, hi, his0, his1⟩ := exists_subgrid_idx_fs hnS hs0 hs1
    obtain ⟨j, hj, hje0, hje1⟩ := exists_subgrid_idx_fs hnE he0 he1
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
    exact isoQuad2FreeScalarSplitCell_nonneg hL hS h2 hroots hDα αList hDr hDr_sub hDw hDp hp0
      hbound hcell hs0' hs1' he0' he1' hm11 hm12 hm22 hquad hPos hNeg hconeE_ext hconeO_ext Sol x y
  · intro i x y
    clear hmat hpsi hconeE hconePos hconeNeg hid hiso hO hquad_all
      heqT hpmT hrpT hPos hNeg hPosC hNegC hconeO_ext hconeO_phys hhead hlast hwEnd
      hm11Col hm12Col hm22Col hpPosCol hpNegCol
    unfold checkEvenContinuumFast at hE
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hE
    rcases hE with ⟨hcut, hspins⟩
    have hev : Even (Sol.ℓE i) := by
      rcases (Sol.blockE i).hunit with ⟨h0, _⟩ | ⟨_, h, _⟩
      · rw [h0]; exact Even.zero
      · exact h
    obtain ⟨idx, hℓeq⟩ : ∃ idx, Sol.ℓE i = 2 * idx := by obtain ⟨m, hm⟩ := hev; exact ⟨m, by omega⟩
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
      have hhσI' : (SInterval.ofRat S (sHiN - sLoN + (eHiN - eLoN)) (4 * Dr)).Mem S
          ((hs + he) / 2) := by rwa [← hhσ_eq]
      exact evenSpinBoxesBiFast_nonneg hL hS h2 hDα αList hhsI hhσI' hheI hhs_nn hhe_nn hm11 hm12'
        hm22 hδs0 hδs1 hδe0 hδe1 hσ0_eq hm11C hm12C hm22C hquad hDw hDp hp0 hbound hconeE_ext
        (evenSpins.getD idx []) dMin 1 (by decide) hsp hΔ0 (Sol.blockE i) (Sol.hE_ode i) x y
    · clear hspins hhsI hheI hhσI hm11 hm12 hm22 hm11C hm12C hm22C hδs0 hδs1 hδσ0 hδσ1 hδe0 hδe1
        hquad h2 hroots hDr hDr2 hDr4 hDrR hs0 hs1 he0 he1 hDαR
      have hcutR : (p0N : ℝ) ≤ ((2 * evenSpins.length + 1 : ℕ) : ℝ) * (Dp : ℝ) := by
        exact_mod_cast hcut
      have hΔ_ge : ((2 * evenSpins.length + 1 : ℕ) : ℝ) ≤ Sol.ΔE i := by
        rcases (Sol.blockE i).hunit with ⟨h0, _⟩ | ⟨_, _, hΔ⟩
        · have : evenSpins.length = 0 := by omega
          have h3 := Sol.gapE i h0; rw [this]; norm_num; linarith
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
    exact oddContinuumBiFast_nonneg hL hS h2 hDα αList hDr hsle hele hs0 hs1 he0 he1 hPos hNeg
      hPosC hNegC hDp oddSpins hO hconeO_phys (Sol.blockO k) (Sol.gapO k) (Sol.hO_ode k)

end FreeScalarCert

end Bootstrap3D
end Criticality
end Ising
end StatMech
