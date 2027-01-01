/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchPsiFacts3D
public import MathlibExt.Analysis.Scattering.LaunchCoordJoint3D
public import MathlibExt.Analysis.Scattering.LaunchBendJoint3D
public import MathlibExt.Analysis.Scattering.LaunchWeightConj3D
public import MathlibExt.Analysis.Scattering.LaunchTensorJoint3D

/-!
# The kernel factors of one sheet at a general launch phase (K2B-4c, step 3, part aa)

The curved instances of `LaunchJointCurved3D` fed the joint coordinate, bend, weight and tensor
comparisons at one point with numbers. Here the same chain runs at a GENERAL launch phase `ψ`
under `LaunchPsiFacts` and the box smallness, every constant written out:

* `sheet_tensor_rel`: each entry of the launch tensor `kernelTensorVec (λ, ω₁, ω₂)` as a joint
  `Rel` pair, with the constants of `joint_coord_cmps` pushed through `rel_tensor_of_cmps`.

* `rel_abs_of_pos`, `sheet_density_rel`: the density factor. `launchDens` carries
  `|det ∂_yψ|` itself (`det e′(ψ y) = (det ∂_yψ)⁻¹` inside its `⁻¹`; review ruling 02:54Z), so the factor is
  `|det boxJac|` against `1`, from `rel_jointJac_det_sharp` once `η G < 1` (then `det > 0` at the
  point, and `|det| = det` nearby).

* `sheet_weightConj_rel`: the own-bend weight times the conjugation, `W′(κ, λ)·e^{−F(λ s + κ s²)}`,
  with the joint bend (`cmp_jointBend`) and the joint slope passed as both `λ` and `μ`
  (second review W1): `rel_weightConj`'s conclusion with the bend's constants bounded
  explicitly. Extra hypotheses: `4δ/s ≤ 1` and the bend floor `m ≤ |κ₀|`, `3K·4δ/s ≤ m/2`.

Box smallness (the hypotheses besides `LaunchPsiFacts`): `s = |Δ′| > 0` and
`δ = t (2M₂‖Δ‖² + M₃/(2a) ‖Δ‖³) ≤ s/2`.
-/

@[expose] public section

noncomputable section

open Set

open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxMapA)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (ownA₁ ownA₂ ownB)
open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D (cylS cylL)
open MathlibExt.Analysis.Scattering.LaunchCoordJoint3D (jUv jVv joint_coord_cmps)
open MathlibExt.Analysis.Scattering.LaunchTensorJoint3D (rel_tensor_of_cmps)
open MathlibExt.Analysis.Scattering.LaunchPsiFacts3D (LaunchPsiFacts)
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D (kernelTensorVec)
open MathlibExt.Analysis.Scattering.LaunchRelCalc3D (Rel)
open MathlibExt.Analysis.Scattering.LaunchDensCompare3D (boxJacMat)
open MathlibExt.Analysis.Scattering.LaunchBendJoint3D (cmp_jointBend)
open MathlibExt.Analysis.Scattering.LaunchWeightConj3D (rel_weightConj sumExp)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)
open MathlibExt.Analysis.Scattering.KernelToBox3D (ownBendWeight)
open Real
open MathlibExt.Analysis.Scattering.LaunchShearJoint3D (rel_jointJac_det_sharp)
open Filter Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchSheetFactors3D

/-- **The launch tensor entries at a general launch phase.** -/
theorem sheet_tensor_rel {ψ : E3 × E3 → E3} {c Z Δ : E3} {a t M₂ M₃ : ℝ}
    (h : LaunchPsiFacts ψ c Z Δ a t M₂ M₃) (hΔ : 0 < √(Δ 1 ^ 2 + Δ 2 ^ 2))
    (hsmall : t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3) ≤ √(Δ 1 ^ 2 + Δ 2 ^ 2) / 2)
    (i : Fin 6) :
    let z := boxMapA a t c Z
    let p : E3 × E3 := (Z, Δ)
    let U := jUv ψ c a t
    let V := jVv ψ c a t
    let δ := t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3)
    let δ' := t * (4 * M₂ * ‖Δ‖ + M₃ / a * ‖Δ‖ ^ 2) + 3 / 2 * (M₃ / a) * t * ‖Δ‖ ^ 2
    let L := 1 + 2 * (|ownA₁ a ψ z| + 2 * |ownB a ψ z| + |ownA₂ a ψ z|) * ‖Δ‖ +
      M₃ / (2 * a) * t * ‖Δ‖ ^ 2
    let s := √(Δ 1 ^ 2 + Δ 2 ^ 2)
    let l₀ := |cylL (V p)|
    -- slope `λ` and directions `ω₁, ω₂` (`joint_coord_cmps`)
    let ηl := 2 * (1 + l₀) * δ / s
    let ηl' := 32 * (1 + l₀) * δ / s ^ 2 * (L + δ') + (1 + l₀) / s * δ'
    let Ll := (1 + l₀) / s * L
    let ηd := 4 * δ / s
    let ηd' := 48 * δ / s ^ 2 * (L + δ') + 2 / s * δ'
    let Ld := 2 / s * L
    -- the tensor (`rel_tensor_of_cmps`)
    let η := ηl + ηd + ηd
    let η' := ηl' + ηd' + ηd'
    let G := (l₀ + 1 + 1) + η + 1
    let LT := (Ll + Ld + Ld) + η'
    ∃ D₁ D₀ : E3 × E3 →L[ℝ] ℝ,
      Rel (fun y => kernelTensorVec (cylL (U y)) (U y 1 / cylS (U y)) (U y 2 / cylS (U y)) i)
        (fun y => kernelTensorVec (cylL (V y)) (V y 1 / cylS (V y)) (V y 2 / cylS (V y)) i)
        D₁ D₀ p (2 * (G * G)) (η + η) (η * LT + η' + η * LT + η') (LT + LT) := by
  intro z p U V δ δ' L s l₀ ηl ηl' Ll ηd ηd' Ld η η' G LT
  obtain ⟨hl, -, hd⟩ := joint_coord_cmps h.box h.hG0 h.hG1 hΔ hsmall
  exact rel_tensor_of_cmps hl (hd 1 (by decide)) (hd 2 (by decide)) i

/-- A `Rel` pair whose true side is positive at the point passes to the absolute value. -/
theorem rel_abs_of_pos {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℝ}
    {f' g' : X →L[ℝ] ℝ} {p : X} {G η η' L : ℝ} (h : Rel f g f' g' p G η η' L) (hp : 0 < f p) :
    Rel (fun y => |f y|) g f' g' p G η η' L := by
  obtain ⟨hf, hg, h1, h2, h3, h4, h5, h6⟩ := h
  have hev : (fun y => |f y|) =ᶠ[𝓝 p] f := by
    filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hp)] with y hy
    exact abs_of_pos hy
  refine ⟨hf.congr_of_eventuallyEq hev, hg, ?_, h2, ?_, h4, h5, h6⟩
  · simpa [abs_of_pos hp] using h1
  · simpa [abs_of_pos hp] using h3

/-- **The density factor `|det ∂_yψ|` (box units) at a general launch phase**, against `1`. -/
theorem sheet_density_rel {ψ : E3 × E3 → E3} {c Z Δ : E3} {a t M₂ M₃ : ℝ}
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
    η * G < 1 →
    ∃ D₁ D₀ : E3 × E3 →L[ℝ] ℝ,
      Rel (fun p : E3 × E3 => |(boxJacMat ψ (boxMapA a t c p.1) a t p.2).det|) (fun _ => 1)
        D₁ D₀ (Z, Δ) G η η' L := by
  intro z K ε₀ ε₁ ε₀' ε₁' γ Lg φ φ' G₁ L₁ G η η' L hsmall
  obtain ⟨D₁, D₀, r⟩ := rel_jointJac_det_sharp h.box.ha h.box.ht h.box.hat h.box.hψ1 h.hG1
    h.box.hM₂ h.box.hψ h.box.hM₃
  have hv := r.hfg
  have hpos : 0 < (boxJacMat ψ (boxMapA a t c Z) a t Δ).det := by
    have := (abs_le.mp hv).1
    simp only at this
    linarith
  exact ⟨D₁, D₀, rel_abs_of_pos r hpos⟩

/-- **The own-bend weight times the conjugation at a general launch phase.** -/
theorem sheet_weightConj_rel {ψ : E3 × E3 → E3} {c Z Δ : E3} {a t M₂ M₃ : ℝ}
    (h : LaunchPsiFacts ψ c Z Δ a t M₂ M₃) (hΔ : 0 < √(Δ 1 ^ 2 + Δ 2 ^ 2))
    (hsmall : t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3) ≤ √(Δ 1 ^ 2 + Δ 2 ^ 2) / 2)
    (hη1 : 4 * (t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3)) / √(Δ 1 ^ 2 + Δ 2 ^ 2) ≤ 1)
    {F S χ₀ : ℝ} {χ : ℝ → ℝ} (hF : 0 ≤ F) (hS : 0 ≤ S)
    (hχc : Continuous χ) (hχ : ∀ l ∈ uIcc (-S) S, |χ l| ≤ χ₀) {m : ℝ} (hm : 0 < m)
    (hgm : m ≤ |bendForm (ownA₁ a ψ (boxMapA a t c Z)) (ownA₂ a ψ (boxMapA a t c Z))
      (ownB a ψ (boxMapA a t c Z)) (jVv ψ c a t (Z, Δ) 1 / cylS (jVv ψ c a t (Z, Δ)))
      (jVv ψ c a t (Z, Δ) 2 / cylS (jVv ψ c a t (Z, Δ)))|)
    (hfloor : 3 * (|ownA₁ a ψ (boxMapA a t c Z)| + 2 * |ownB a ψ (boxMapA a t c Z)| +
      |ownA₂ a ψ (boxMapA a t c Z)|) *
      (4 * (t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3)) / √(Δ 1 ^ 2 + Δ 2 ^ 2)) ≤ m / 2) :
    let z := boxMapA a t c Z
    let p : E3 × E3 := (Z, Δ)
    let U := jUv ψ c a t
    let V := jVv ψ c a t
    let A₁ := fun y : E3 × E3 => ownA₁ a ψ (boxMapA a t c y.1)
    let A₂ := fun y : E3 × E3 => ownA₂ a ψ (boxMapA a t c y.1)
    let B := fun y : E3 × E3 => ownB a ψ (boxMapA a t c y.1)
    let κ₁ := fun y => bendForm (A₁ y) (A₂ y) (B y) (U y 1 / cylS (U y)) (U y 2 / cylS (U y))
    let κ₀ := fun y => bendForm (A₁ y) (A₂ y) (B y) (V y 1 / cylS (V y)) (V y 2 / cylS (V y))
    let μ₁ := fun y => cylL (U y)
    let μ₀ := fun y => cylL (V y)
    let l₁ := fun y => cylL (U y)
    let l₀ := fun y => cylL (V y)
    let r₁ := fun y => cylS (U y)
    let r₀ := fun y => cylS (V y)
    -- the joint coordinates (`joint_coord_cmps`)
    let δ := t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3)
    let δ' := t * (4 * M₂ * ‖Δ‖ + M₃ / a * ‖Δ‖ ^ 2) + 3 / 2 * (M₃ / a) * t * ‖Δ‖ ^ 2
    let L := 1 + 2 * (|ownA₁ a ψ z| + 2 * |ownB a ψ z| + |ownA₂ a ψ z|) * ‖Δ‖ +
      M₃ / (2 * a) * t * ‖Δ‖ ^ 2
    let s := √(Δ 1 ^ 2 + Δ 2 ^ 2)
    let lam := |cylL (V p)|
    let ημ := 2 * (1 + lam) * δ / s
    let ημ' := 32 * (1 + lam) * δ / s ^ 2 * (L + δ') + (1 + lam) / s * δ'
    let Bμ := lam
    let Lμ := (1 + lam) / s * L
    let ηl := ημ
    let ηl' := ημ'
    let Bl := Bμ
    let Ll := Lμ
    let ηr := δ
    let ηr' := 8 * δ / s * (L + δ') + δ'
    let Br := s
    let Lr := L
    -- the joint bend (`cmp_jointBend`)
    let ηd := 4 * δ / s
    let ηd' := 48 * δ / s ^ 2 * (L + δ') + 2 / s * δ'
    let Ld := 2 / s * L
    let K := |ownA₁ a ψ z| + 2 * |ownB a ψ z| + |ownA₂ a ψ z|
    let K' := 2 * M₃ * t / a
    ∃ ηκ ηκ' Bκ Lκ : ℝ,
      ηκ ≤ 3 * K * ηd ∧ ηκ' ≤ 2 * K * (ηd * (Ld + ηd') + ηd') + 3 * K' * ηd ∧ Bκ ≤ K ∧
      Lκ ≤ 2 * K * Ld + K' ∧
        -- `u = 1/κ` (`Cmp.inv`)
        let ηu := 4 / m ^ 2 * ηκ
        let ηu' := 16 / m ^ 3 * ηκ * (Lκ + ηκ') + 4 / m ^ 2 * ηκ'
        let Bu := 1 / m
        let Lu := 4 / m ^ 2 * Lκ
        -- the summed exponent `E` (`cmp_weightConj_exp`)
        let ηq := ημ * (Bμ + ημ) + Bμ * ημ
        let ηq' := ημ * (Lμ + ημ') + Bμ * ημ' + ημ * (Lμ + ημ') + Bμ * ημ'
        let Bq := Bμ * Bμ
        let Lq := Bμ * Lμ + Bμ * Lμ
        let ηw := ηq * (Bu + ηu) + Bq * ηu
        let ηw' := ηq * (Lu + ηu') + Bq * ηu' + ηu * (Lq + ηq') + Bu * ηq'
        let Lw := Bq * Lu + Bu * Lq
        let ηa := ηl * (Br + ηr) + Bl * ηr
        let ηa' := ηl * (Lr + ηr') + Bl * ηr' + ηr * (Ll + ηl') + Br * ηl'
        let La := Bl * Lr + Br * Ll
        let η₂ := ηr * (Br + ηr) + Br * ηr
        let η₂' := ηr * (Lr + ηr') + Br * ηr' + ηr * (Lr + ηr') + Br * ηr'
        let B₂ := Br * Br
        let L₂ := Br * Lr + Br * Lr
        let ηb := ηκ * (B₂ + η₂) + Bκ * η₂
        let ηb' := ηκ * (L₂ + η₂') + Bκ * η₂' + η₂ * (Lκ + ηκ') + B₂ * ηκ'
        let Lb := Bκ * L₂ + B₂ * Lκ
        let ηE := |-(F / 2)| * ηw + |-F| * (ηa + ηb)
        let ηE' := |-(F / 2)| * ηw' + |-F| * (ηa' + ηb')
        let LE := |-(F / 2)| * Lw + |-F| * (La + Lb)
        -- the moment and the conjugation (`rel_weightConj_of_exp`)
        let A := F * S ^ 2 / 2
        let W := χ₀ ^ 2
        let c₁ := 2 * S * (W * A * rexp (A * (2 / m)))
        let c₂ := 2 * S * (W * A * A * rexp (A * (2 / m)))
        let η₁ := c₁ * ηu
        let η₁' := c₂ * ηu * (Lu + ηu') + c₁ * ηu'
        let L₁ := c₁ * Lu + η₁'
        let L₂' := Lu + ηu'
        let η₃' := ηE * (LE + ηE') + ηE'
        let L₃ := LE + ηE'
        let η₁₂' := η₁ * L₂' + ηu' + ηu * L₁ + η₁'
        ∃ (W₁' W₀' : E3 × E3 →L[ℝ] ℝ) (G : ℝ),
          Rel (fun y => ownBendWeight F S χ (κ₁ y) (μ₁ y) *
              rexp (-F * (l₁ y * r₁ y + κ₁ y * (r₁ y * r₁ y))))
            (fun y => ownBendWeight F S χ (κ₀ y) (μ₀ y) *
              rexp (-F * (l₀ y * r₀ y + κ₀ y * (r₀ y * r₀ y))))
            W₁' W₀' p G (η₁ + ηu + ηE) ((η₁ + ηu) * L₃ + η₃' + ηE * (L₁ + L₂') + η₁₂')
            (L₁ + L₂' + L₃) ∧
          G ≤ (2 * S * (χ₀ ^ 2 * rexp (F * S ^ 2 / 2 * (2 / m))) +
              2 * S * (χ₀ ^ 2 * (F * S ^ 2 / 2) * rexp (F * S ^ 2 / 2 * (2 / m))) *
                (4 / m ^ 2 * ηκ) + 1) *
            (|(1 / 2 : ℝ)| * (1 / m + 4 / m ^ 2 * ηκ + 1)) *
            (rexp (η₁ + ηu + ηE) * rexp (sumExp F (κ₀ p) (μ₀ p) (l₀ p) (r₀ p))) := by
  intro z p U V A₁ A₂ B κ₁ κ₀ μ₁ μ₀ l₁ l₀ r₁ r₀ δ δ' L s lam ημ ημ' Bμ Lμ ηl ηl' Bl Ll ηr ηr' Br Lr
    ηd ηd' Ld K K'
  obtain ⟨hl, hr, -⟩ := joint_coord_cmps h.box h.hG0 h.hG1 hΔ hsmall
  obtain ⟨κ₁', κ₀', ηκ, ηκ', Bκ, Lκ, hκ, b1, b2, b3, b4⟩ :=
    cmp_jointBend h.box h.hG0 h.hG1 hΔ hsmall hη1
  refine ⟨ηκ, ηκ', Bκ, Lκ, b1, b2, b3, b4, ?_⟩
  exact rel_weightConj hF hS hχc hχ hκ hl hl hr hm hgm (b1.trans hfloor)

end MathlibExt.Analysis.Scattering.LaunchSheetFactors3D
