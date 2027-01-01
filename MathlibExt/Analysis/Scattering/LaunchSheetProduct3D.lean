/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchSheetFactors3D
public import MathlibExt.Analysis.Scattering.LaunchFactorSum3D

/-!
# The product over one sheet's kernel factors (K2B-4c, step 3, part bb)

* `sheet_invS2_rel`: the `s*⁻²` of `launchDens` (`s* = cylS`) as a joint `Rel` pair, from the joint
  `s` comparison of `joint_coord_cmps` (`Cmp.inv` with floor `s`, then `Cmp.mul`).
* `sheetTrue`, `sheetFrozen`: the six factors of one sheet of the tensor kernel in box units:
  `|det ∂_yψ|`, `s*⁻²`, `W′(κ, λ)·e^{−F(λ s + κ s²)}`, the tensor entries `T_i`, `T_j`, and the
  ratio factor `Q` (a NAMED input: `(x(Z)/x(Y))^{r−2}` has no joint comparison yet; #1698's
  `weight_ge_neighbour` is a size bound only). `prod_sheetTrue`: their product, written out.
* `sheet_rels`: all six are joint `Rel` pairs under `LaunchPsiFacts`, the box smallness, the bend
  floor and the density smallness `η G < 1`; the constants are those of the factor lemmas, made
  nonnegative by `max · 0` (`rel_max_zero`, no change when they are already `≥ 0`).
* `sheet_factor_bounds` (headline): `factor_bounds_of_rels` over the six, i.e. the `hE`, `hDE`
  shapes of `ray_bounds_of_factor` for one sheet, once the summed relative errors satisfy
  `Σ η ≤ C₀ x d`, `(Σ η)(L_Γ + Σ L) ≤ C₁ x`, `Σ η′ ≤ C₂ x` and the envelope `∏ G ≤ B Γ w`.
  The conjugation's envelope carries `e^{η_E}` (`rel_weightConj`), so `B` is uniform only under
  `η_E ≤ 1`, i.e. `t ≤ t₀(F) ≲ F^{−5/3}` (allowed: `η` is chosen after `F`). That condition,
  the uniformity of `C₀, C₁, C₂` over the box (axis cone, region B) and the ratio factor are
  what the consumer still discharges.
-/

@[expose] public section

noncomputable section

open Set

open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxMapA)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (ownA₁ ownA₂ ownB)
open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D (cylS cylL)
open MathlibExt.Analysis.Scattering.LaunchCoordJoint3D (jUv jVv joint_coord_cmps)
open MathlibExt.Analysis.Scattering.LaunchBoxFeed3D (boxV_cylS)
open MathlibExt.Analysis.Scattering.LaunchPsiFacts3D (LaunchPsiFacts)
open MathlibExt.Analysis.Scattering.LaunchRelCalc3D (Rel)
open MathlibExt.Analysis.Scattering.LaunchDensCompare3D (boxJacMat)
open MathlibExt.Analysis.Scattering.LaunchSheetFactors3D (sheet_tensor_rel sheet_density_rel
  sheet_weightConj_rel)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)
open MathlibExt.Analysis.Scattering.KernelToBox3D (ownBendWeight)
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D (kernelTensorVec)
open MathlibExt.Analysis.Scattering.LaunchFactorSum3D (factor_bounds_of_rels)
open MathlibExt.Analysis.Scattering.BoxKernelFactorCompare3D (factorConst)
open Real Finset

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchSheetProduct3D

/-- **The `s*⁻²` factor of the launch density at a general launch phase.** -/
theorem sheet_invS2_rel {ψ : E3 × E3 → E3} {c Z Δ : E3} {a t M₂ M₃ : ℝ}
    (h : LaunchPsiFacts ψ c Z Δ a t M₂ M₃) (hΔ : 0 < √(Δ 1 ^ 2 + Δ 2 ^ 2))
    (hsmall : t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3) ≤ √(Δ 1 ^ 2 + Δ 2 ^ 2) / 2) :
    let z := boxMapA a t c Z
    let p : E3 × E3 := (Z, Δ)
    let U := jUv ψ c a t
    let V := jVv ψ c a t
    let δ := t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3)
    let δ' := t * (4 * M₂ * ‖Δ‖ + M₃ / a * ‖Δ‖ ^ 2) + 3 / 2 * (M₃ / a) * t * ‖Δ‖ ^ 2
    let L := 1 + 2 * (|ownA₁ a ψ z| + 2 * |ownB a ψ z| + |ownA₂ a ψ z|) * ‖Δ‖ +
      M₃ / (2 * a) * t * ‖Δ‖ ^ 2
    let s := √(Δ 1 ^ 2 + Δ 2 ^ 2)
    let ηs' := 8 * δ / s * (L + δ') + δ'
    let ηi := 4 / s ^ 2 * δ
    let ηi' := 16 / s ^ 3 * δ * (L + ηs') + 4 / s ^ 2 * ηs'
    let Bi := 1 / s
    let Li := 4 / s ^ 2 * L
    let η := ηi * (Bi + ηi) + Bi * ηi
    let η' := ηi * (Li + ηi') + Bi * ηi' + ηi * (Li + ηi') + Bi * ηi'
    let B := Bi * Bi
    let LB := Bi * Li + Bi * Li
    ∃ D₁ D₀ : E3 × E3 →L[ℝ] ℝ,
      Rel (fun y => (cylS (U y))⁻¹ * (cylS (U y))⁻¹) (fun y => (cylS (V y))⁻¹ * (cylS (V y))⁻¹)
        D₁ D₀ p (B + η + 1) η η' (LB + η') := by
  intro z p U V δ δ' L s ηs' ηi ηi' Bi Li η η' B LB
  obtain ⟨-, hs, -⟩ := joint_coord_cmps h.box h.hG0 h.hG1 hΔ hsmall
  have hsV : cylS (V p) = s := boxV_cylS ψ z a Δ
  have hi := hs.inv hΔ (by rw [hsV, abs_of_pos hΔ]) hsmall
  exact ⟨_, _, Rel.of_cmp (hi.mul hi)⟩

/-- A `Rel` pair with its constants made nonnegative (`max · 0`; unchanged when already `≥ 0`). -/
theorem rel_max_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℝ}
    {f' g' : X →L[ℝ] ℝ} {p : X} {G η η' L : ℝ} (h : Rel f g f' g' p G η η' L) :
    Rel f g f' g' p G (max η 0) (max η' 0) (max L 0) ∧ 0 ≤ max η 0 ∧ 0 ≤ max η' 0 ∧
      0 ≤ max L 0 :=
  ⟨h.mono le_rfl (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_right _ _)
    (le_max_right _ _) (le_max_right _ _), le_max_right _ _, le_max_right _ _, le_max_right _ _⟩

/-- The six true factors of one sheet (box units, joint variable `y = (Z, Δ)`). -/
def sheetTrue (ψ : E3 × E3 → E3) (c : E3) (a t F S : ℝ) (χ : ℝ → ℝ) (i j : Fin 6)
    (Q : E3 × E3 → ℝ) : Fin 6 → E3 × E3 → ℝ :=
  let U := jUv ψ c a t
  let κ := fun y : E3 × E3 => bendForm (ownA₁ a ψ (boxMapA a t c y.1))
    (ownA₂ a ψ (boxMapA a t c y.1)) (ownB a ψ (boxMapA a t c y.1))
    (U y 1 / cylS (U y)) (U y 2 / cylS (U y))
  ![fun y => |(boxJacMat ψ (boxMapA a t c y.1) a t y.2).det|,
    fun y => (cylS (U y))⁻¹ * (cylS (U y))⁻¹,
    fun y => ownBendWeight F S χ (κ y) (cylL (U y)) *
      rexp (-F * (cylL (U y) * cylS (U y) + κ y * (cylS (U y) * cylS (U y)))),
    fun y => kernelTensorVec (cylL (U y)) (U y 1 / cylS (U y)) (U y 2 / cylS (U y)) i,
    fun y => kernelTensorVec (cylL (U y)) (U y 1 / cylS (U y)) (U y 2 / cylS (U y)) j,
    Q]

/-- The six frozen factors of one sheet. -/
def sheetFrozen (ψ : E3 × E3 → E3) (c : E3) (a t F S : ℝ) (χ : ℝ → ℝ) (i j : Fin 6)
    (Q : E3 × E3 → ℝ) : Fin 6 → E3 × E3 → ℝ :=
  let V := jVv ψ c a t
  let κ := fun y : E3 × E3 => bendForm (ownA₁ a ψ (boxMapA a t c y.1))
    (ownA₂ a ψ (boxMapA a t c y.1)) (ownB a ψ (boxMapA a t c y.1))
    (V y 1 / cylS (V y)) (V y 2 / cylS (V y))
  ![fun _ => 1,
    fun y => (cylS (V y))⁻¹ * (cylS (V y))⁻¹,
    fun y => ownBendWeight F S χ (κ y) (cylL (V y)) *
      rexp (-F * (cylL (V y) * cylS (V y) + κ y * (cylS (V y) * cylS (V y)))),
    fun y => kernelTensorVec (cylL (V y)) (V y 1 / cylS (V y)) (V y 2 / cylS (V y)) i,
    fun y => kernelTensorVec (cylL (V y)) (V y 1 / cylS (V y)) (V y 2 / cylS (V y)) j,
    Q]

/-- The product of the six true factors, written out. -/
theorem prod_sheetTrue (ψ : E3 × E3 → E3) (c : E3) (a t F S : ℝ) (χ : ℝ → ℝ) (i j : Fin 6)
    (Q : E3 × E3 → ℝ) (y : E3 × E3) :
    ∏ k, sheetTrue ψ c a t F S χ i j Q k y =
      |(boxJacMat ψ (boxMapA a t c y.1) a t y.2).det| *
      ((cylS (jUv ψ c a t y))⁻¹ * (cylS (jUv ψ c a t y))⁻¹) *
      sheetTrue ψ c a t F S χ i j Q 2 y *
      kernelTensorVec (cylL (jUv ψ c a t y)) (jUv ψ c a t y 1 / cylS (jUv ψ c a t y))
        (jUv ψ c a t y 2 / cylS (jUv ψ c a t y)) i *
      kernelTensorVec (cylL (jUv ψ c a t y)) (jUv ψ c a t y 1 / cylS (jUv ψ c a t y))
        (jUv ψ c a t y 2 / cylS (jUv ψ c a t y)) j * Q y := by
  rw [Fin.prod_univ_six]
  rfl

/-- **All six factors of one sheet are joint `Rel` pairs.** -/
theorem sheet_rels {ψ : E3 × E3 → E3} {c Z Δ : E3} {a t M₂ M₃ : ℝ}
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
      (4 * (t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3)) / √(Δ 1 ^ 2 + Δ 2 ^ 2)) ≤ m / 2)
    (hdens : let z := boxMapA a t c Z
      let K := |ownA₁ a ψ z| + 2 * |ownB a ψ z| + |ownA₂ a ψ z|
      let ε₀ := t * (4 * M₂ * ‖Δ‖ + M₃ / a * ‖Δ‖ ^ 2)
      let ε₁ := t * (M₂ * ‖Δ‖ + M₃ * t * ‖Δ‖ ^ 2)
      let φ := ε₀ + 2 * (2 * K * ‖Δ‖) * ε₁
      (φ + φ + φ) * (6 * ((1 + φ + 1) * (1 + φ + 1) * (1 + φ + 1))) < 1)
    (i j : Fin 6) {Q₁ Q₀ : E3 × E3 → ℝ} {Q₁' Q₀' : E3 × E3 →L[ℝ] ℝ} {GQ ηQ ηQ' LQ : ℝ}
    (hQ : Rel Q₁ Q₀ Q₁' Q₀' (Z, Δ) GQ ηQ ηQ' LQ) :
    ∃ (f' g' : Fin 6 → E3 × E3 →L[ℝ] ℝ) (G η η' L : Fin 6 → ℝ),
      ∀ k, Rel (sheetTrue ψ c a t F S χ i j Q₁ k) (sheetFrozen ψ c a t F S χ i j Q₀ k)
        (f' k) (g' k) (Z, Δ) (G k) (η k) (η' k) (L k) ∧ 0 ≤ η k ∧ 0 ≤ η' k ∧ 0 ≤ L k := by
  obtain ⟨D₁, D₀, rD⟩ := sheet_density_rel h hdens
  obtain ⟨S₁, S₀, rS⟩ := sheet_invS2_rel h hΔ hsmall
  have hWC := sheet_weightConj_rel h hΔ hsmall hη1 hF hS hχc hχ hm hgm hfloor
  dsimp only at hWC
  obtain ⟨ηκ, ηκ', Bκ, Lκ, -, -, -, -, W₁, W₀, Gw, rW, -⟩ := hWC
  obtain ⟨Ti₁, Ti₀, rTi⟩ := sheet_tensor_rel h hΔ hsmall i
  obtain ⟨Tj₁, Tj₀, rTj⟩ := sheet_tensor_rel h hΔ hsmall j
  have hk : ∀ k, ∃ (f' g' : E3 × E3 →L[ℝ] ℝ) (G η η' L : ℝ),
      Rel (sheetTrue ψ c a t F S χ i j Q₁ k) (sheetFrozen ψ c a t F S χ i j Q₀ k) f' g' (Z, Δ)
        G η η' L ∧ 0 ≤ η ∧ 0 ≤ η' ∧ 0 ≤ L := by
    intro k
    fin_cases k
    · exact ⟨_, _, _, _, _, _, rel_max_zero rD⟩
    · exact ⟨_, _, _, _, _, _, rel_max_zero rS⟩
    · exact ⟨_, _, _, _, _, _, rel_max_zero rW⟩
    · exact ⟨_, _, _, _, _, _, rel_max_zero rTi⟩
    · exact ⟨_, _, _, _, _, _, rel_max_zero rTj⟩
    · exact ⟨_, _, _, _, _, _, rel_max_zero hQ⟩
  choose f' g' G η η' L hR using hk
  exact ⟨f', g', G, η, η', L, hR⟩

/-- **Headline: `factor_bounds` over one sheet's six factors.** -/
theorem sheet_factor_bounds {ψ : E3 × E3 → E3} {c Z Δ : E3} {a t F S : ℝ} {χ : ℝ → ℝ}
    {i j : Fin 6} {Q₁ Q₀ : E3 × E3 → ℝ} {f' g' : Fin 6 → E3 × E3 →L[ℝ] ℝ}
    {G η η' L : Fin 6 → ℝ}
    (hR : ∀ k, Rel (sheetTrue ψ c a t F S χ i j Q₁ k) (sheetFrozen ψ c a t F S χ i j Q₀ k)
      (f' k) (g' k) (Z, Δ) (G k) (η k) (η' k) (L k) ∧ 0 ≤ η k ∧ 0 ≤ η' k ∧ 0 ≤ L k)
    {Γ : E3 × E3 → ℝ} {Γ' : E3 × E3 →L[ℝ] ℝ} {LΓ B C₀ C₁ C₂ x d w : ℝ} (hLΓ : 0 ≤ LΓ)
    (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hx : 0 ≤ x) (hd : 0 ≤ d)
    (hw : 0 ≤ w) (hΓ : HasFDerivAt Γ Γ' (Z, Δ)) (hΓp : 0 < Γ (Z, Δ))
    (hΓ' : ‖Γ'‖ ≤ LΓ * Γ (Z, Δ))
    (hη0 : ∑ k, η k ≤ C₀ * x * d) (hη1 : (∑ k, η k) * (LΓ + ∑ k, L k) ≤ C₁ * x)
    (hη2 : ∑ k, η' k ≤ C₂ * x) (henv : ∏ k, G k ≤ B * Γ (Z, Δ) * w) :
    |(∏ k, sheetTrue ψ c a t F S χ i j Q₁ k (Z, Δ) -
        ∏ k, sheetFrozen ψ c a t F S χ i j Q₀ k (Z, Δ)) / Γ (Z, Δ)| ≤
        factorConst 6 B C₀ C₁ C₂ * x * d * w ∧
    ∃ E' : E3 × E3 →L[ℝ] ℝ,
      HasFDerivAt (fun y => (∏ k, sheetTrue ψ c a t F S χ i j Q₁ k y -
        ∏ k, sheetFrozen ψ c a t F S χ i j Q₀ k y) / Γ y) E' (Z, Δ) ∧
      ‖E'‖ ≤ factorConst 6 B C₀ C₁ C₂ * x * w := by
  have h := factor_bounds_of_rels (Finset.univ : Finset (Fin 6)) (fun k _ => (hR k).2.1)
    (fun k _ => (hR k).2.2.1) (fun k _ => (hR k).2.2.2) hLΓ hB hC₀ hC₁ hC₂ hx hd hw
    (fun k _ => (hR k).1) hΓ hΓp hΓ' hη0 hη1 hη2 henv
  simpa using h

end MathlibExt.Analysis.Scattering.LaunchSheetProduct3D
