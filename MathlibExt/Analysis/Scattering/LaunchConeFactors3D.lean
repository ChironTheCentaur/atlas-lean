/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchConeCoord3D
public import MathlibExt.Analysis.Scattering.LaunchBendJoint3D

/-!
# Derivative sizes of the directions and the bend of the true launch on the cone
(rung K2B-4c, step 3, item 5, region A, third part; HANDOFF_K2B4C_STEP3Q step 1)

On the near-axis cone the true launch `U = jUv (Z, Δ)` is compared with nothing: each factor is
bounded by itself. With `Lu` a bound of `‖U′‖` (`LaunchConeCoord3D.norm_jUv'_le`: it grows like
`K‖Δ‖`, which is paid only because `‖Δ‖ ≲ |λ|` on region A, reviewer note N-hh) and `s = cylS U`:

* `cone_dir_deriv`: the tensor directions `U_i/s` (`i = 1, 2`) have value `≤ 1` and joint
  derivative `≤ (2/s)·Lu`.
* `cone_bend_deriv`: the bend `κ = bendForm(own(z(Z)); U₁/s, U₂/s)` with `Z`-dependent own
  coefficients has joint derivative `≤ 2K·(2/s)Lu + K′`, `K = |A₁| + 2|B| + |A₂|` at `z`,
  `K′ = 2M₃t/a` (the coefficient derivatives, as in `cmp_jointBend`). Proved by `cmp_bendVar`
  against ITSELF (both direction pairs are exact, `η = η′ = 0`), so no `δ ≤ s/2` is needed.

On the cone `1/s = |λ|/|U₀|`, so both sizes are polynomial in `λ` and `1/|Δ|`.

What this does NOT do: the weight, density and tensor derivatives, and the assembly of the
product derivative.
-/

@[expose] public section

noncomputable section

open Set Filter

open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA boxMapA)
open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D (cylS)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (ei ownA₁ ownA₂ ownB)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)
open MathlibExt.Analysis.Scattering.LaunchCoordDerivZ3D (dS)
open MathlibExt.Analysis.Scattering.LaunchBoxFeed3D (BoxHyp)
open MathlibExt.Analysis.Scattering.LaunchCoordJoint3D (jUv jUv' hasFDerivAt_jUv)
open MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D (dirD hasFDerivAt_dir abs_dir_le
  norm_dirD_le)
open MathlibExt.Analysis.Scattering.LaunchCmpCalc3D (Cmp)
open MathlibExt.Analysis.Scattering.LaunchBendJoint3D (cmp_bendVar norm_gamZ'_comp_le)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchConeFactors3D

variable {ψ : E3 × E3 → E3} {c Z Δ : E3} {a t M₂ M₃ : ℝ}

/-- **Directions on the cone:** value `≤ 1`, joint derivative `≤ (2/s)·Lu`, as an exact pair. -/
theorem cone_dir_deriv (h : BoxHyp ψ (boxMapA a t c Z) Δ a t M₂ M₃) {Lu : ℝ}
    (hLu : ‖jUv' ψ c a t (Z, Δ)‖ ≤ Lu) (hs : 0 < cylS (jUv ψ c a t (Z, Δ))) (i : Fin 3)
    (hi : i ≠ 0) :
    Cmp (fun y => jUv ψ c a t y i / cylS (jUv ψ c a t y))
      (fun y => jUv ψ c a t y i / cylS (jUv ψ c a t y))
      ((dirD (jUv ψ c a t (Z, Δ)) i).comp (jUv' ψ c a t (Z, Δ)))
      ((dirD (jUv ψ c a t (Z, Δ)) i).comp (jUv' ψ c a t (Z, Δ))) (Z, Δ) 0 0 1
      (2 / cylS (jUv ψ c a t (Z, Δ)) * Lu) := by
  have hd : HasFDerivAt (fun y => jUv ψ c a t y i / cylS (jUv ψ c a t y))
      ((dirD (jUv ψ c a t (Z, Δ)) i).comp (jUv' ψ c a t (Z, Δ))) (Z, Δ) :=
    (hasFDerivAt_dir hs i).comp (Z, Δ) (hasFDerivAt_jUv (p := (Z, Δ)) h.differentiableAt)
  refine ⟨hd, hd, by simp, by simp, abs_dir_le hs i hi, ?_⟩
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_mul (norm_dirD_le hs i hi) hLu (norm_nonneg _) (by positivity)

/-- **The bend on the cone:** joint derivative `≤ 2K·(2/s)Lu + 2M₃t/a`. -/
theorem cone_bend_deriv (h : BoxHyp ψ (boxMapA a t c Z) Δ a t M₂ M₃) {Lu : ℝ}
    (hLu : ‖jUv' ψ c a t (Z, Δ)‖ ≤ Lu) (hs : 0 < cylS (jUv ψ c a t (Z, Δ))) :
    let z := boxMapA a t c Z
    let U := jUv ψ c a t
    let A₁ := fun y : E3 × E3 => ownA₁ a ψ (boxMapA a t c y.1)
    let A₂ := fun y : E3 × E3 => ownA₂ a ψ (boxMapA a t c y.1)
    let B := fun y : E3 × E3 => ownB a ψ (boxMapA a t c y.1)
    let K := |ownA₁ a ψ z| + 2 * |ownB a ψ z| + |ownA₂ a ψ z|
    let K' := 2 * M₃ * t / a
    let Ld := 2 / cylS (U (Z, Δ)) * Lu
    ∃ f' : E3 × E3 →L[ℝ] ℝ,
      HasFDerivAt (fun y => bendForm (A₁ y) (A₂ y) (B y) (U y 1 / cylS (U y))
        (U y 2 / cylS (U y))) f' (Z, Δ) ∧ ‖f'‖ ≤ 2 * K * Ld + K' := by
  intro z U A₁ A₂ B K K' Ld
  have hpt0 : (z, z) + (0 : ℝ) • ((0 : E3), diagLin (boxScaleA a t) Δ) = (z, z) := by simp
  have hψ : ContDiffAt ℝ 3 ψ (z, z) := by
    have := h.hψ 0 ⟨le_rfl, zero_le_one⟩
    rwa [hpt0] at this
  have hM : ‖iteratedFDeriv ℝ 3 ψ (z, z)‖ ≤ M₃ := by
    have := h.hM₃ 0 ⟨le_rfl, zero_le_one⟩
    rwa [hpt0] at this
  have hz : HasFDerivAt (fun w : E3 × E3 => boxMapA a t c w.1)
      ((dS a t).comp (ContinuousLinearMap.fst ℝ E3 E3)) (Z, Δ) := by
    have := (((dS a t).comp (ContinuousLinearMap.fst ℝ E3 E3)).hasFDerivAt
      (x := ((Z, Δ) : E3 × E3))).const_add c
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp [boxMapA, dS]
  have d1 := ((LaunchJacDerivZF3D.hasFDerivAt_gamZ hψ (ei 1) (ei 1)).comp (Z, Δ) hz).const_mul
    (-(1 / (2 * a)))
  have d2 := ((LaunchJacDerivZF3D.hasFDerivAt_gamZ hψ (ei 2) (ei 2)).comp (Z, Δ) hz).const_mul
    (-(1 / (2 * a)))
  have d3 := ((((LaunchJacDerivZF3D.hasFDerivAt_gamZ hψ (ei 1) (ei 2)).comp (Z, Δ) hz).add
    ((LaunchJacDerivZF3D.hasFDerivAt_gamZ hψ (ei 2) (ei 1)).comp (Z, Δ) hz))).const_mul
    (-(1 / (4 * a)))
  obtain ⟨f', g', ηκ, ηκ', Bκ, Lκ, hC, -, -, -, b4⟩ :=
    cmp_bendVar (a₁ := A₁) (a₂ := A₂) (b := B) d1 d2 d3 (cone_dir_deriv h hLu hs 1 (by decide))
      (cone_dir_deriv h hLu hs 2 (by decide)) zero_le_one
  have ha := h.ha; have ht := h.ht; have hat := h.hat
  have hM0 : 0 ≤ M₃ := (norm_nonneg _).trans hM
  have e1 : ‖ei 1‖ = 1 := by simp [ei]
  have e2 : ‖ei 2‖ = 1 := by simp [ei]
  have n11 := norm_gamZ'_comp_le ha ht hat hM (ei 1) (ei 1)
  have n22 := norm_gamZ'_comp_le ha ht hat hM (ei 2) (ei 2)
  have n12 := norm_gamZ'_comp_le ha ht hat hM (ei 1) (ei 2)
  have n21 := norm_gamZ'_comp_le ha ht hat hM (ei 2) (ei 1)
  rw [e1] at n11 n12 n21; rw [e2] at n22 n12 n21
  have hK' : ‖(-(1 / (2 * a))) • ((LaunchJacDerivZF3D.gamZ' ψ (ei 1) (ei 1) z).comp
        ((dS a t).comp (ContinuousLinearMap.fst ℝ E3 E3)))‖ +
      2 * ‖(-(1 / (4 * a))) • ((LaunchJacDerivZF3D.gamZ' ψ (ei 1) (ei 2) z).comp
        ((dS a t).comp (ContinuousLinearMap.fst ℝ E3 E3)) +
        (LaunchJacDerivZF3D.gamZ' ψ (ei 2) (ei 1) z).comp
        ((dS a t).comp (ContinuousLinearMap.fst ℝ E3 E3)))‖ +
      ‖(-(1 / (2 * a))) • ((LaunchJacDerivZF3D.gamZ' ψ (ei 2) (ei 2) z).comp
        ((dS a t).comp (ContinuousLinearMap.fst ℝ E3 E3)))‖ ≤ K' := by
    rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_neg, abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * a)),
      abs_of_pos (by positivity : 0 < 1 / (4 * a))]
    have hsum := norm_add_le ((LaunchJacDerivZF3D.gamZ' ψ (ei 1) (ei 2) z).comp
        ((dS a t).comp (ContinuousLinearMap.fst ℝ E3 E3)))
      ((LaunchJacDerivZF3D.gamZ' ψ (ei 2) (ei 1) z).comp
        ((dS a t).comp (ContinuousLinearMap.fst ℝ E3 E3)))
    have q1 : 1 / (2 * a) * ‖(LaunchJacDerivZF3D.gamZ' ψ (ei 1) (ei 1) z).comp
        ((dS a t).comp (ContinuousLinearMap.fst ℝ E3 E3))‖ ≤ 1 / (2 * a) * (M₃ * t) := by
      gcongr; simpa using n11
    have q2 : 1 / (2 * a) * ‖(LaunchJacDerivZF3D.gamZ' ψ (ei 2) (ei 2) z).comp
        ((dS a t).comp (ContinuousLinearMap.fst ℝ E3 E3))‖ ≤ 1 / (2 * a) * (M₃ * t) := by
      gcongr; simpa using n22
    have q3 : 1 / (4 * a) * ‖(LaunchJacDerivZF3D.gamZ' ψ (ei 1) (ei 2) z).comp
        ((dS a t).comp (ContinuousLinearMap.fst ℝ E3 E3)) +
        (LaunchJacDerivZF3D.gamZ' ψ (ei 2) (ei 1) z).comp
        ((dS a t).comp (ContinuousLinearMap.fst ℝ E3 E3))‖ ≤ 1 / (4 * a) * (2 * (M₃ * t)) := by
      gcongr; refine hsum.trans ?_; simp only [mul_one] at n12 n21; linarith
    have : 1 / (2 * a) * (M₃ * t) + 2 * (1 / (4 * a) * (2 * (M₃ * t))) +
        1 / (2 * a) * (M₃ * t) = K' := by simp only [K']; field_simp; ring
    linarith
  exact ⟨g', hC.2.1, hC.2.2.2.2.2.trans (b4.trans (add_le_add le_rfl hK'))⟩

end MathlibExt.Analysis.Scattering.LaunchConeFactors3D
