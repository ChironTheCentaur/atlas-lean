/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.GameTheory.MFGUniqueness.MaxPrinciple

/-!
# The Lasry–Lions energy identity at a fixed time

For `C²` functions `U₁, U₂, M₁, M₂` and a compactly supported `C²` cutoff `χ`, the integral of
`χ ∂ₜ((u₁ - u₂)(m₁ - m₂))`, with the time derivatives replaced by the right-hand sides of the
Hamilton–Jacobi and Fokker–Planck equations of `IsMFGClassicalSolution`, equals
`-∫ χ (m₁ - m₂)(F₁ - F₂) - ∫ χ (m₁ + m₂)/2 |∇(u₁ - u₂)|²` plus terms carrying a derivative of `χ`
(`integral_energyLHS_eq`). The proof writes the difference as a sum of partial derivatives of
compactly supported `C¹` functions, whose integrals vanish (`integral_pderiv_eq_zero`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open MathlibExt.Probability.FokkerPlanck

namespace MathlibExt.GameTheory.MFGUniqueness

variable {d : ℕ}

/-- The partial derivative is the derivative along the coordinate line. -/
theorem hasDerivAt_line {g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (i : Fin d)
    (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun r : ℝ => g (x + r • Pi.single i 1)) (pderiv i g x) 0 := by
  have hline : HasDerivAt (fun r : ℝ => x + r • (Pi.single i 1 : Fin d → ℝ))
      (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1 : Fin d → ℝ)).const_add x
  have := hg.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  exact this

theorem pderiv_eq_deriv_line {g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (i : Fin d)
    (hg : DifferentiableAt ℝ g x) :
    pderiv i g x = deriv (fun r : ℝ => g (x + r • Pi.single i 1)) 0 :=
  (hasDerivAt_line i hg).deriv.symm

/-- The integral of a partial derivative of a compactly supported `C¹` function vanishes. -/
theorem integral_pderiv_eq_zero {h : (Fin d → ℝ) → ℝ} (i : Fin d) (hh : ContDiff ℝ 1 h)
    (hc : HasCompactSupport h) : ∫ x, pderiv i h x = 0 := by
  have hcf : Continuous (fun x => fderiv ℝ h x (Pi.single i 1)) :=
    (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Fin d → ℝ => (1 : ℝ)) (g := h) (v := Pi.single i 1)
    (by simp) (by simpa using hcf.integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) (Pi.single i 1)))
    (by simpa using hh.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => differentiableAt_const _) (fun x _ => hh.differentiable one_ne_zero x)
  simpa [pderiv] using key


theorem contDiff_pderiv {f : (Fin d → ℝ) → ℝ} {n : ℕ} (i : Fin d) (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (pderiv i f) := by
  have : ContDiff ℝ n (fun y => fderiv ℝ f y) := hf.fderiv_right (by norm_cast)
  exact this.clm_apply contDiff_const

/-- The `i`-th component of the Fokker–Planck flux of `fokkerPlanckOp 1 (-∇U) M`. -/
theorem flux_neg_grad_apply (U M : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) (i : Fin d) :
    flux 1 (fun z => -grad U z) M y i = -(pderiv i U y * M y) - pderiv i M y := by
  simp [flux, grad]

/-- The right-hand side of the fixed-time energy identity: `-χ n (F₁ - F₂)` plus, for each `i`,
the Lasry–Lions term `-χ (m₁ + m₂)/2 (∂ᵢw)²` and the cutoff error terms. -/
noncomputable def energyRHS (χ U1 U2 M1 M2 F1 F2 : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  -(χ x * (M1 x - M2 x) * (F1 x - F2 x)) + ∑ i, (-(χ x * ((M1 x + M2 x) / 2) *
      (pderiv i U1 x - pderiv i U2 x) ^ 2) +
    (M1 x - M2 x) * (2 * pderiv i χ x * (pderiv i U1 x - pderiv i U2 x) +
      pderiv i (pderiv i χ) x * (U1 x - U2 x)) -
    pderiv i χ x * (U1 x - U2 x) * (pderiv i U1 x * M1 x - pderiv i U2 x * M2 x))

/-- The integrand `χ ∂ₜ((u₁ - u₂)(m₁ - m₂))` with the time derivatives replaced by the right-hand
sides of the Hamilton–Jacobi and Fokker–Planck equations. -/
noncomputable def energyLHS (χ U1 U2 M1 M2 F1 F2 : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  χ x * (((-divergence (grad U1) x + (∑ i, grad U1 x i ^ 2) / 2 - F1 x) -
      (-divergence (grad U2) x + (∑ i, grad U2 x i ^ 2) / 2 - F2 x)) * (M1 x - M2 x) +
    (U1 x - U2 x) * (fokkerPlanckOp 1 (fun y => -grad U1 y) M1 x -
      fokkerPlanckOp 1 (fun y => -grad U2 y) M2 x))

theorem sum_helper (χ n w f1 f2 : ℝ) (dd1 dd2 a b p1 p2 : Fin d → ℝ) :
    χ * (((-∑ i, dd1 i + (∑ i, a i ^ 2) / 2 - f1) - (-∑ i, dd2 i + (∑ i, b i ^ 2) / 2 - f2)) * n +
      w * (-∑ i, p1 i - -∑ i, p2 i)) =
    -(χ * n * (f1 - f2)) + ∑ i, (χ * ((-dd1 i + a i ^ 2 / 2) - (-dd2 i + b i ^ 2 / 2)) * n +
      χ * (w * (-p1 i + p2 i))) := by
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
  ring

/-- **Fixed-time energy identity** (integration by parts against a compactly supported cutoff;
Cardaliaguet, proof of Theorem 3.6). -/
theorem integral_energyLHS_eq (χ U1 U2 M1 M2 F1 F2 : (Fin d → ℝ) → ℝ)
    (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (hU1 : ContDiff ℝ 2 U1) (hU2 : ContDiff ℝ 2 U2) (hM1 : ContDiff ℝ 2 M1)
    (hM2 : ContDiff ℝ 2 M2) (hF1 : Continuous F1) (hF2 : Continuous F2) :
    ∫ x, energyLHS χ U1 U2 M1 M2 F1 F2 x = ∫ x, energyRHS χ U1 U2 M1 M2 F1 F2 x := by
  -- regularity of the atoms
  have d1 : ∀ {f : (Fin d → ℝ) → ℝ}, ContDiff ℝ 2 f → ∀ i, ContDiff ℝ 1 (pderiv i f) :=
    fun hf i => contDiff_pderiv (n := 1) i hf
  have c0 : ∀ {f : (Fin d → ℝ) → ℝ}, ContDiff ℝ 2 f → ∀ i, Continuous (pderiv i f) :=
    fun hf i => (d1 hf i).continuous
  have c00 : ∀ {f : (Fin d → ℝ) → ℝ}, ContDiff ℝ 2 f → ∀ i j,
      Continuous (pderiv j (pderiv i f)) :=
    fun hf i j => (contDiff_pderiv (n := 0) j (d1 hf i)).continuous
  have dd : ∀ {f : (Fin d → ℝ) → ℝ}, ContDiff ℝ 1 f → Differentiable ℝ f :=
    fun hf => hf.differentiable one_ne_zero
  -- the flux components
  set fl1 : Fin d → (Fin d → ℝ) → ℝ := fun i y => -(pderiv i U1 y * M1 y) - pderiv i M1 y
  set fl2 : Fin d → (Fin d → ℝ) → ℝ := fun i y => -(pderiv i U2 y * M2 y) - pderiv i M2 y
  have hfl1 : ∀ i, ContDiff ℝ 1 (fl1 i) := fun i =>
    ((d1 hU1 i).mul (hM1.of_le (by norm_num))).neg.sub (d1 hM1 i)
  have hfl2 : ∀ i, ContDiff ℝ 1 (fl2 i) := fun i =>
    ((d1 hU2 i).mul (hM2.of_le (by norm_num))).neg.sub (d1 hM2 i)
  have hFP1 : ∀ x, fokkerPlanckOp 1 (fun y => -grad U1 y) M1 x = -∑ i, pderiv i (fl1 i) x := by
    intro x
    simp only [fokkerPlanckOp, divergence]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    funext y
    exact flux_neg_grad_apply U1 M1 y i
  have hFP2 : ∀ x, fokkerPlanckOp 1 (fun y => -grad U2 y) M2 x = -∑ i, pderiv i (fl2 i) x := by
    intro x
    simp only [fokkerPlanckOp, divergence]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    funext y
    exact flux_neg_grad_apply U2 M2 y i
  -- the divergence-form correction
  set h : Fin d → (Fin d → ℝ) → ℝ := fun i y =>
    χ y * ((U1 y - U2 y) * (fl2 i y - fl1 i y) -
      (M1 y - M2 y) * (pderiv i U1 y - pderiv i U2 y)) -
    pderiv i χ y * ((U1 y - U2 y) * (M1 y - M2 y))
  have hh : ∀ i, ContDiff ℝ 1 (h i) := by
    intro i
    have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
    have hU11 : ContDiff ℝ 1 U1 := hU1.of_le (by norm_num)
    have hU21 : ContDiff ℝ 1 U2 := hU2.of_le (by norm_num)
    have hM11 : ContDiff ℝ 1 M1 := hM1.of_le (by norm_num)
    have hM21 : ContDiff ℝ 1 M2 := hM2.of_le (by norm_num)
    exact (hχ1.mul (((hU11.sub hU21).mul ((hfl2 i).sub (hfl1 i))).sub
      ((hM11.sub hM21).mul ((d1 hU1 i).sub (d1 hU2 i))))).sub
      ((d1 hχ i).mul ((hU11.sub hU21).mul (hM11.sub hM21)))
  have hhc : ∀ i, HasCompactSupport (h i) := by
    intro i
    have hDχc : HasCompactSupport (pderiv i χ) := hχc.fderiv_apply (𝕜 := ℝ) (Pi.single i 1)
    exact (hχc.mul_right).sub hDχc.mul_right
  -- the pointwise identity `LHS = RHS + ∑ ∂ᵢ hᵢ`
  have hpt : ∀ x, energyLHS χ U1 U2 M1 M2 F1 F2 x =
      energyRHS χ U1 U2 M1 M2 F1 F2 x + ∑ i, pderiv i (h i) x := by
    intro x
    have hDh : ∀ i, pderiv i (h i) x =
        pderiv i χ x * ((U1 x - U2 x) * (fl2 i x - fl1 i x) -
          (M1 x - M2 x) * (pderiv i U1 x - pderiv i U2 x)) +
        χ x * ((pderiv i U1 x - pderiv i U2 x) * (fl2 i x - fl1 i x) +
          (U1 x - U2 x) * (pderiv i (fl2 i) x - pderiv i (fl1 i) x) -
          ((pderiv i M1 x - pderiv i M2 x) * (pderiv i U1 x - pderiv i U2 x) +
            (M1 x - M2 x) * (pderiv i (pderiv i U1) x - pderiv i (pderiv i U2) x))) -
        (pderiv i (pderiv i χ) x * ((U1 x - U2 x) * (M1 x - M2 x)) +
          pderiv i χ x * ((pderiv i U1 x - pderiv i U2 x) * (M1 x - M2 x) +
            (U1 x - U2 x) * (pderiv i M1 x - pderiv i M2 x))) := by
      intro i
      have L := fun (g : (Fin d → ℝ) → ℝ) (hg : Differentiable ℝ g) => hasDerivAt_line i (hg x)
      have hχd := L χ (dd (hχ.of_le (by norm_num)))
      have hU1d := L U1 (dd (hU1.of_le (by norm_num)))
      have hU2d := L U2 (dd (hU2.of_le (by norm_num)))
      have hM1d := L M1 (dd (hM1.of_le (by norm_num)))
      have hM2d := L M2 (dd (hM2.of_le (by norm_num)))
      have hf1d := L (fl1 i) (dd (hfl1 i))
      have hf2d := L (fl2 i) (dd (hfl2 i))
      have hDU1d := L (pderiv i U1) (dd (d1 hU1 i))
      have hDU2d := L (pderiv i U2) (dd (d1 hU2 i))
      have hDχd := L (pderiv i χ) (dd (d1 hχ i))
      have key := (hχd.mul (((hU1d.sub hU2d).mul (hf2d.sub hf1d)).sub
        ((hM1d.sub hM2d).mul (hDU1d.sub hDU2d)))).sub
        (hDχd.mul ((hU1d.sub hU2d).mul (hM1d.sub hM2d)))
      rw [pderiv_eq_deriv_line i (dd (hh i) x)]
      exact (key.congr_deriv (by simp only [Pi.mul_apply, Pi.sub_apply, zero_smul, add_zero])).deriv
    have e1 : energyLHS χ U1 U2 M1 M2 F1 F2 x = -(χ x * (M1 x - M2 x) * (F1 x - F2 x)) +
        ∑ i, (χ x * ((-pderiv i (pderiv i U1) x + pderiv i U1 x ^ 2 / 2) -
          (-pderiv i (pderiv i U2) x + pderiv i U2 x ^ 2 / 2)) * (M1 x - M2 x) +
          χ x * ((U1 x - U2 x) * (-pderiv i (fl1 i) x + pderiv i (fl2 i) x))) := by
      rw [energyLHS, hFP1, hFP2]
      exact sum_helper _ _ _ _ _ _ _ _ _ _ _
    rw [e1, energyRHS, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hDh i]
    simp only [fl1, fl2]
    ring
  -- integrate
  have hQ : (fun x => energyLHS χ U1 U2 M1 M2 F1 F2 x) = fun x => χ x *
      (((-∑ i, pderiv i (pderiv i U1) x + (∑ i, pderiv i U1 x ^ 2) / 2 - F1 x) -
        (-∑ i, pderiv i (pderiv i U2) x + (∑ i, pderiv i U2 x ^ 2) / 2 - F2 x)) * (M1 x - M2 x) +
      (U1 x - U2 x) * (-∑ i, pderiv i (fl1 i) x - -∑ i, pderiv i (fl2 i) x)) := by
    funext x
    rw [energyLHS, hFP1, hFP2]
    rfl
  have hdd1 := c00 hU1
  have hdd2 := c00 hU2
  have hp1 := c0 hU1
  have hp2 := c0 hU2
  have hfl1c : ∀ i, Continuous (pderiv i (fl1 i)) := fun i =>
    (contDiff_pderiv (n := 0) i (by simpa using hfl1 i)).continuous
  have hfl2c : ∀ i, Continuous (pderiv i (fl2 i)) := fun i =>
    (contDiff_pderiv (n := 0) i (by simpa using hfl2 i)).continuous
  have hLc : Continuous (fun x => energyLHS χ U1 U2 M1 M2 F1 F2 x) := by
    rw [hQ]
    refine hχ.continuous.mul (Continuous.add (Continuous.mul (Continuous.sub ?_ ?_)
      ((hM1.continuous).sub hM2.continuous))
      ((hU1.continuous.sub hU2.continuous).mul (Continuous.sub ?_ ?_)))
    · exact ((continuous_finsetSum _ fun i _ => hdd1 i i).neg.add
        ((continuous_finsetSum _ fun i _ => (hp1 i).pow 2).div_const 2)).sub hF1
    · exact ((continuous_finsetSum _ fun i _ => hdd2 i i).neg.add
        ((continuous_finsetSum _ fun i _ => (hp2 i).pow 2).div_const 2)).sub hF2
    · exact (continuous_finsetSum _ fun i _ => hfl1c i).neg
    · exact (continuous_finsetSum _ fun i _ => hfl2c i).neg
  have hLcs : HasCompactSupport (fun x => energyLHS χ U1 U2 M1 M2 F1 F2 x) := by
    rw [hQ]
    exact hχc.mul_right
  have hL : Integrable (fun x => energyLHS χ U1 U2 M1 M2 F1 F2 x) :=
    hLc.integrable_of_hasCompactSupport hLcs
  have hDhint : ∀ i, Integrable (fun x => pderiv i (h i) x) := fun i =>
    (contDiff_pderiv (n := 0) i (by simpa using hh i)).continuous.integrable_of_hasCompactSupport
      ((hhc i).fderiv_apply (𝕜 := ℝ) (Pi.single i 1))
  have hR : (fun x => energyRHS χ U1 U2 M1 M2 F1 F2 x) =
      fun x => energyLHS χ U1 U2 M1 M2 F1 F2 x - ∑ i, pderiv i (h i) x := by
    funext x; rw [hpt x]; ring
  rw [hR, integral_sub hL (integrable_finsetSum _ fun i _ => hDhint i),
    integral_finsetSum _ fun i _ => hDhint i]
  rw [Finset.sum_eq_zero fun i _ => integral_pderiv_eq_zero i (hh i) (hhc i), sub_zero]

end MathlibExt.GameTheory.MFGUniqueness
