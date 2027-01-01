/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchShearJoint3D
public import MathlibExt.Analysis.Scattering.LaunchBoxFeed3D

/-!
# The launch phase's facts at a box point, in one structure (K2B-4c, step 3, part z)

Every joint factor comparison of step 3 (`LaunchJacJoint3D`, `LaunchCoordJoint3D`,
`LaunchBendJoint3D`, `LaunchShearJoint3D`) asks the same facts of the launch phase `ψ` at the launch
point `z = boxMapA a t c Z` of the box. They are properties of `ψ` (the chart's inverse exponential
map), not of the box family, so one owner discharges them together (coordinator, 02:38Z):

* `LaunchPsiFacts ψ c Z Δ a t M₂ M₃`:
  - `box : BoxHyp ψ z Δ a t M₂ M₃`: `0 < a`, `0 < t`, `a t ≤ 1`, `ψ(z, z) = 0`, `∂_yψ(z, z) = id`,
    `‖D²ψ(z, z)‖ ≤ M₂`, `ψ` is `C³` with `‖D³ψ‖ ≤ M₃` on the segment `(z, z) + r (0, diag(s)Δ)`;
  - `hG0 : Dψ(z, z)(k, k) = 0` and `hG1 : D²ψ(z, z)((k, k), (0, v)) = 0` (the diagonal identities:
    `ψ(x, x) = 0` for all `x`, differentiated once and twice along the diagonal).

* `cmp_jointDens_inv_sharp`: from the facts and the smallness `η G ≤ 1/2` of the sharp
  determinant (`rel_jointJac_det_sharp`), the inverse box-Jacobian determinant against `1` (NOT
  the density factor: `launchDens` carries the determinant itself, review 02:54Z; see
  `LaunchSheetFactors3D.sheet_density_rel`) as a `Cmp` pair on `E3 × E3`, every constant written
  out.
-/

@[expose] public section

noncomputable section

open Set

open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA boxMapA)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (ownA₁ ownA₂ ownB)
open MathlibExt.Analysis.Scattering.LaunchDensCompare3D (boxJacMat)
open MathlibExt.Analysis.Scattering.LaunchBoxFeed3D (BoxHyp)
open MathlibExt.Analysis.Scattering.LaunchJacJoint3D (cmp_jointJac_det_inv)
open MathlibExt.Analysis.Scattering.LaunchShearJoint3D (rel_jointJac_det_sharp)
open MathlibExt.Analysis.Scattering.LaunchCmpCalc3D (Cmp)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchPsiFacts3D

/-- **The launch phase's facts at the box point `z = boxMapA a t c Z`.** -/
structure LaunchPsiFacts (ψ : E3 × E3 → E3) (c Z Δ : E3) (a t M₂ M₃ : ℝ) : Prop where
  box : BoxHyp ψ (boxMapA a t c Z) Δ a t M₂ M₃
  hG0 : ∀ k : E3, fderiv ℝ ψ (boxMapA a t c Z, boxMapA a t c Z) (k, k) = 0
  hG1 : ∀ k v : E3, fderiv ℝ (fderiv ℝ ψ) (boxMapA a t c Z, boxMapA a t c Z) (k, k)
    ((0 : E3), v) = 0

/-- **The sharp inverse density factor** against `1` on `E3 × E3`. -/
theorem cmp_jointDens_inv_sharp {ψ : E3 × E3 → E3} {c Z Δ : E3} {a t M₂ M₃ : ℝ}
    (h : LaunchPsiFacts ψ c Z Δ a t M₂ M₃) :
    let z := boxMapA a t c Z
    let K := |ownA₁ a ψ z| + 2 * |ownB a ψ z| + |ownA₂ a ψ z|
    let ε₀ := t * (4 * M₂ * ‖Δ‖ + M₃ / a * ‖Δ‖ ^ 2)
    let ε₁ := t * (M₂ * ‖Δ‖ + M₃ * t * ‖Δ‖ ^ 2)
    let ε₀' := t * (4 * M₂ + M₃ / a * ‖Δ‖) + 5 * (M₃ / a) * t * ‖Δ‖
    let ε₁' := M₃ * t ^ 2 * ‖Δ‖ + t * (M₂ + M₃ * t * ‖Δ‖)
    let γ := 2 * K * ‖Δ‖
    let Lg := 2 * K + 4 * (M₃ / a) * t * ‖Δ‖
    let φ := ε₀ + 2 * γ * ε₁
    let φ' := ε₀' + 2 * (Lg * ε₁ + γ * ε₁')
    let G₁ := 1 + φ + 1
    let L₁ := 0 + φ'
    let G := 6 * (G₁ * G₁ * G₁)
    let η := φ + φ + φ
    let η' := (φ + φ) * L₁ + φ' + φ * (L₁ + L₁) + (φ * L₁ + φ' + φ * L₁ + φ')
    let L := L₁ + L₁ + L₁
    η * G ≤ 1 / 2 →
    ∃ f' : E3 × E3 →L[ℝ] ℝ,
      Cmp (fun p : E3 × E3 => ((boxJacMat ψ (boxMapA a t c p.1) a t p.2).det)⁻¹) (fun _ => 1)
        f' 0 (Z, Δ) (4 / 1 ^ 2 * (η * G))
        (16 / 1 ^ 3 * (η * G) * (L * G + η' * G) + 4 / 1 ^ 2 * (η' * G)) (1 / 1)
        (4 / 1 ^ 2 * (L * G)) := by
  intro z K ε₀ ε₁ ε₀' ε₁' γ Lg φ φ' G₁ L₁ G η η' L hsmall
  obtain ⟨D₁, D₀, r⟩ := rel_jointJac_det_sharp h.box.ha h.box.ht h.box.hat h.box.hψ1 h.hG1
    h.box.hM₂ h.box.hψ h.box.hM₃
  have hD₀ : D₀ = 0 := (r.hgd.unique (hasFDerivAt_const (1 : ℝ) (Z, Δ)))
  have hc := cmp_jointJac_det_inv r rfl hsmall
  have e : (fun _ : E3 × E3 => ((1 : ℝ))⁻¹) = fun _ => 1 := by funext; simp
  rw [e, hD₀, smul_zero] at hc
  exact ⟨_, hc⟩

end MathlibExt.Analysis.Scattering.LaunchPsiFacts3D
