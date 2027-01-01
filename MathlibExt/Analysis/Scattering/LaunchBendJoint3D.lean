/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchCoordJoint3D
public import MathlibExt.Analysis.Scattering.LaunchWeightAssembly3D

/-!
# The bend with `Z`-dependent coefficients as a joint comparison (K2B-4c, step 3, part p)

On `E3 × E3` the own bend coefficients `A₁, A₂, B` at `z(Z)` move with `Z`, so
`LaunchWeightAssembly3D.cmp_bend` (constant coefficients) does not apply. The coefficients are
the SAME functions on the true and frozen side, so they enter as exact pairs (`η = η′ = 0`).

* `Cmp.refl`: `f` against itself, with `0, 0, |f p|, ‖f′‖`.
* `cmp_bendVar` (generic `X`): for direction pairs with `η ≤ 1` and frozen values `≤ 1`, the bend
  `bendForm (a₁ y) (a₂ y) (b y) (c y) (s y)` is a `Cmp` pair with value error
  `≤ 3 (|a₁ p| + 2|b p| + |a₂ p|) η` (so the floor condition `ηκ ≤ m/2` of
  `rel_ownBendWeight` / `rel_weightConj` reads `3Kη ≤ m/2`).
* `cmp_jointBend`: the box instance on `E3 × E3` with the own coefficients at `z(Z)` and the joint
  direction pairs of `LaunchCoordJoint3D.joint_coord_cmps`.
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
open MathlibExt.Analysis.Scattering.LaunchCoordJoint3D (jUv jVv jUv' jVv' joint_coord_cmps)
open MathlibExt.Analysis.Scattering.LaunchCmpCalc3D (Cmp)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchBendJoint3D

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A function against itself. -/
theorem Cmp.refl {f : X → ℝ} {f' : X →L[ℝ] ℝ} {p : X} (h : HasFDerivAt f f' p) :
    Cmp f f f' f' p 0 0 |f p| ‖f'‖ :=
  ⟨h, h, by simp, by simp, le_rfl, le_rfl⟩

/-- **The bend with variable coefficients.** -/
theorem cmp_bendVar {a₁ a₂ b c₁ c₀ s₁ s₀ : X → ℝ} {a₁' a₂' b' c₁' c₀' s₁' s₀' : X →L[ℝ] ℝ}
    {p : X} {η η' L : ℝ} (ha₁ : HasFDerivAt a₁ a₁' p) (ha₂ : HasFDerivAt a₂ a₂' p)
    (hb : HasFDerivAt b b' p)
    (hc : Cmp c₁ c₀ c₁' c₀' p η η' 1 L) (hs : Cmp s₁ s₀ s₁' s₀' p η η' 1 L) (hη1 : η ≤ 1) :
    ∃ (f' g' : X →L[ℝ] ℝ) (ηκ ηκ' Bκ Lκ : ℝ),
      Cmp (fun y => bendForm (a₁ y) (a₂ y) (b y) (c₁ y) (s₁ y))
        (fun y => bendForm (a₁ y) (a₂ y) (b y) (c₀ y) (s₀ y)) f' g' p ηκ ηκ' Bκ Lκ ∧
      ηκ ≤ 3 * (|a₁ p| + 2 * |b p| + |a₂ p|) * η := by
  have e0 := hc.eta_nonneg
  have t1 := (Cmp.refl ha₁).mul (hc.mul hc)
  have t2 := ((Cmp.refl hb).mul (hc.mul hs)).smul 2
  have t3 := (Cmp.refl ha₂).mul (hs.mul hs)
  have hsum := (t1.add t2).add t3
  have e : ∀ (c s : X → ℝ), (fun y => bendForm (a₁ y) (a₂ y) (b y) (c y) (s y)) =
      fun y => a₁ y * (c y * c y) + 2 * (b y * (c y * s y)) + a₂ y * (s y * s y) := by
    intro c s; funext y; unfold bendForm; ring
  rw [e, e]
  refine ⟨_, _, _, _, _, _, hsum, ?_⟩
  have h3 : η * (1 + η) + 1 * η ≤ 3 * η := by nlinarith
  have A1 := abs_nonneg (a₁ p); have A2 := abs_nonneg (a₂ p); have Bb := abs_nonneg (b p)
  have k1 : |a₁ p| * (η * (1 + η) + 1 * η) ≤ |a₁ p| * (3 * η) := mul_le_mul_of_nonneg_left h3 A1
  have k2 : |b p| * (η * (1 + η) + 1 * η) ≤ |b p| * (3 * η) := mul_le_mul_of_nonneg_left h3 Bb
  have k3 : |a₂ p| * (η * (1 + η) + 1 * η) ≤ |a₂ p| * (3 * η) := mul_le_mul_of_nonneg_left h3 A2
  rw [abs_two]
  nlinarith

/-- **The box bend as a joint comparison on `E3 × E3`**, own coefficients at `z(Z)`. -/
theorem cmp_jointBend {ψ : E3 × E3 → E3} {c Z Δ : E3} {a t M₂ M₃ : ℝ}
    (h : BoxHyp ψ (boxMapA a t c Z) Δ a t M₂ M₃)
    (hG0 : ∀ k : E3, fderiv ℝ ψ (boxMapA a t c Z, boxMapA a t c Z) (k, k) = 0)
    (hG1 : ∀ k v : E3, fderiv ℝ (fderiv ℝ ψ) (boxMapA a t c Z, boxMapA a t c Z) (k, k)
      ((0 : E3), v) = 0)
    (hΔ : 0 < √(Δ 1 ^ 2 + Δ 2 ^ 2))
    (hsmall : t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3) ≤ √(Δ 1 ^ 2 + Δ 2 ^ 2) / 2)
    (hη1 : 4 * (t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3)) / √(Δ 1 ^ 2 + Δ 2 ^ 2) ≤ 1) :
    let z := boxMapA a t c Z
    let U := jUv ψ c a t
    let V := jVv ψ c a t
    let A₁ := fun y : E3 × E3 => ownA₁ a ψ (boxMapA a t c y.1)
    let A₂ := fun y : E3 × E3 => ownA₂ a ψ (boxMapA a t c y.1)
    let B := fun y : E3 × E3 => ownB a ψ (boxMapA a t c y.1)
    ∃ (f' g' : E3 × E3 →L[ℝ] ℝ) (ηκ ηκ' Bκ Lκ : ℝ),
      Cmp (fun y => bendForm (A₁ y) (A₂ y) (B y) (U y 1 / cylS (U y)) (U y 2 / cylS (U y)))
        (fun y => bendForm (A₁ y) (A₂ y) (B y) (V y 1 / cylS (V y)) (V y 2 / cylS (V y)))
        f' g' (Z, Δ) ηκ ηκ' Bκ Lκ ∧
      ηκ ≤ 3 * (|ownA₁ a ψ z| + 2 * |ownB a ψ z| + |ownA₂ a ψ z|) *
        (4 * (t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3)) / √(Δ 1 ^ 2 + Δ 2 ^ 2)) := by
  intro z U V A₁ A₂ B
  obtain ⟨-, -, hdir⟩ := joint_coord_cmps h hG0 hG1 hΔ hsmall
  have hpt0 : (z, z) + (0 : ℝ) • ((0 : E3), diagLin (boxScaleA a t) Δ) = (z, z) := by simp
  have hψ : ContDiffAt ℝ 3 ψ (z, z) := by
    have := h.hψ 0 ⟨le_rfl, zero_le_one⟩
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
  exact cmp_bendVar (a₁ := A₁) (a₂ := A₂) (b := B) d1 d2 d3 (hdir 1 (by decide))
    (hdir 2 (by decide)) hη1

end MathlibExt.Analysis.Scattering.LaunchBendJoint3D
