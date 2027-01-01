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
* `sheet_factor_bounds` (headline): `factor_bounds_of_rels` over the six, i.e. the `hE`, `hDE`
  shapes of `ray_bounds_of_factor` for one sheet, once the summed relative errors satisfy
  `Σ η ≤ C₀ x d`, `(Σ η)(L_Γ + Σ L) ≤ C₁ x`, `Σ η′ ≤ C₂ x` and the envelope `∏ G ≤ B Γ w`.
* `sheet_factor_bounds_six`: the same with the six `Rel` pairs given one by one, so that each
  comes with the explicit constants of its factor lemma (`sheet_density_rel`, `sheet_invS2_rel`,
  `sheet_weightConj_rel`, `sheet_tensor_rel` for `i` and `j`, the ratio `Q`) and the sums are
  written out (second review of #1793 at e5efc70a3, S1: an earlier `sheet_rels` returned the
  constants as opaque witnesses, so no consumer could discharge the sums; it is removed).
* `weightEnv_le`: the conjugation's envelope carries `e^{η}` with `η = η₁ + η_u + η_E`; it is put
  into half of the frozen `s²` Gaussian, `e^{η}e^{E₀} ≤ e^{−(F/4)κs²}e^{−(F/(2κ))(λ+κs)²}` once
  `η ≤ Fκs²/4` (second review S2). An earlier doc here asked for `η_E ≤ 1` via `t ≲ F^{−5/3}`;
  that is false on the annulus (`η_E ~ F t (M₃/a)‖Δ‖⁴`), while `η ≤ Fκs²/4` holds uniformly in
  `F` for `t‖Δ‖² ≲ m/(K M₃/a)`. So `w` carries `e^{−(F/4)κ₀s²}` and the rate `c` of
  `ray_bounds_of_factor` halves.
Still the consumer's: the uniformity of `C₀, C₁, C₂, B` over the box (axis cone, region B), and
the ratio factor `Q` (a `Rel` lemma is owed).
-/

@[expose] public section

noncomputable section

open Set

open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxMapA)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (ownA₁ ownA₂ ownB)
open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D (cylS cylL)
open MathlibExt.Analysis.Scattering.LaunchCoordJoint3D (jUv jVv joint_coord_cmps)
open MathlibExt.Analysis.Scattering.LaunchWeightConj3D (sumExp sumExp_self)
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

/-- **The six factors with their own constants** (second review S1): `sheet_factor_bounds` with
the six `Rel` pairs given one by one, each with the constants its factor lemma states
(`sheet_density_rel`, `sheet_invS2_rel`, `sheet_weightConj_rel`, `sheet_tensor_rel` twice, and
the ratio `Q`), and the sum conditions written out. -/
theorem sheet_factor_bounds_six {ψ : E3 × E3 → E3} {c Z Δ : E3} {a t F S : ℝ} {χ : ℝ → ℝ}
    {i j : Fin 6} {Q₁ Q₀ : E3 × E3 → ℝ} {f₀ f₁ f₂ f₃ f₄ f₅ g₀ g₁ g₂ g₃ g₄ g₅ : E3 × E3 →L[ℝ] ℝ}
    {G₀ G₁ G₂ G₃ G₄ G₅ η₀ η₁ η₂ η₃ η₄ η₅ η₀' η₁' η₂' η₃' η₄' η₅' L₀ L₁ L₂ L₃ L₄ L₅ : ℝ}
    (h₀ : Rel (sheetTrue ψ c a t F S χ i j Q₁ 0) (sheetFrozen ψ c a t F S χ i j Q₀ 0) f₀ g₀
      (Z, Δ) G₀ η₀ η₀' L₀)
    (h₁ : Rel (sheetTrue ψ c a t F S χ i j Q₁ 1) (sheetFrozen ψ c a t F S χ i j Q₀ 1) f₁ g₁
      (Z, Δ) G₁ η₁ η₁' L₁)
    (h₂ : Rel (sheetTrue ψ c a t F S χ i j Q₁ 2) (sheetFrozen ψ c a t F S χ i j Q₀ 2) f₂ g₂
      (Z, Δ) G₂ η₂ η₂' L₂)
    (h₃ : Rel (sheetTrue ψ c a t F S χ i j Q₁ 3) (sheetFrozen ψ c a t F S χ i j Q₀ 3) f₃ g₃
      (Z, Δ) G₃ η₃ η₃' L₃)
    (h₄ : Rel (sheetTrue ψ c a t F S χ i j Q₁ 4) (sheetFrozen ψ c a t F S χ i j Q₀ 4) f₄ g₄
      (Z, Δ) G₄ η₄ η₄' L₄)
    (h₅ : Rel (sheetTrue ψ c a t F S χ i j Q₁ 5) (sheetFrozen ψ c a t F S χ i j Q₀ 5) f₅ g₅
      (Z, Δ) G₅ η₅ η₅' L₅)
    (hn₀ : 0 ≤ η₀ ∧ 0 ≤ η₀' ∧ 0 ≤ L₀) (hn₁ : 0 ≤ η₁ ∧ 0 ≤ η₁' ∧ 0 ≤ L₁)
    (hn₂ : 0 ≤ η₂ ∧ 0 ≤ η₂' ∧ 0 ≤ L₂) (hn₃ : 0 ≤ η₃ ∧ 0 ≤ η₃' ∧ 0 ≤ L₃)
    (hn₄ : 0 ≤ η₄ ∧ 0 ≤ η₄' ∧ 0 ≤ L₄) (hn₅ : 0 ≤ η₅ ∧ 0 ≤ η₅' ∧ 0 ≤ L₅)
    {Γ : E3 × E3 → ℝ} {Γ' : E3 × E3 →L[ℝ] ℝ} {LΓ B C₀ C₁ C₂ x d w : ℝ} (hLΓ : 0 ≤ LΓ)
    (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hx : 0 ≤ x) (hd : 0 ≤ d)
    (hw : 0 ≤ w) (hΓ : HasFDerivAt Γ Γ' (Z, Δ)) (hΓp : 0 < Γ (Z, Δ))
    (hΓ' : ‖Γ'‖ ≤ LΓ * Γ (Z, Δ))
    (hη0 : η₀ + η₁ + η₂ + η₃ + η₄ + η₅ ≤ C₀ * x * d)
    (hη1 : (η₀ + η₁ + η₂ + η₃ + η₄ + η₅) * (LΓ + (L₀ + L₁ + L₂ + L₃ + L₄ + L₅)) ≤ C₁ * x)
    (hη2 : η₀' + η₁' + η₂' + η₃' + η₄' + η₅' ≤ C₂ * x)
    (henv : G₀ * G₁ * G₂ * G₃ * G₄ * G₅ ≤ B * Γ (Z, Δ) * w) :
    |(∏ k, sheetTrue ψ c a t F S χ i j Q₁ k (Z, Δ) -
        ∏ k, sheetFrozen ψ c a t F S χ i j Q₀ k (Z, Δ)) / Γ (Z, Δ)| ≤
        factorConst 6 B C₀ C₁ C₂ * x * d * w ∧
    ∃ E' : E3 × E3 →L[ℝ] ℝ,
      HasFDerivAt (fun y => (∏ k, sheetTrue ψ c a t F S χ i j Q₁ k y -
        ∏ k, sheetFrozen ψ c a t F S χ i j Q₀ k y) / Γ y) E' (Z, Δ) ∧
      ‖E'‖ ≤ factorConst 6 B C₀ C₁ C₂ * x * w := by
  have hR : ∀ k, Rel (sheetTrue ψ c a t F S χ i j Q₁ k) (sheetFrozen ψ c a t F S χ i j Q₀ k)
      (![f₀, f₁, f₂, f₃, f₄, f₅] k) (![g₀, g₁, g₂, g₃, g₄, g₅] k) (Z, Δ)
      (![G₀, G₁, G₂, G₃, G₄, G₅] k) (![η₀, η₁, η₂, η₃, η₄, η₅] k)
      (![η₀', η₁', η₂', η₃', η₄', η₅'] k) (![L₀, L₁, L₂, L₃, L₄, L₅] k) ∧
      0 ≤ ![η₀, η₁, η₂, η₃, η₄, η₅] k ∧ 0 ≤ ![η₀', η₁', η₂', η₃', η₄', η₅'] k ∧
      0 ≤ ![L₀, L₁, L₂, L₃, L₄, L₅] k := by
    intro k
    fin_cases k
    exacts [⟨h₀, hn₀⟩, ⟨h₁, hn₁⟩, ⟨h₂, hn₂⟩, ⟨h₃, hn₃⟩, ⟨h₄, hn₄⟩, ⟨h₅, hn₅⟩]
  refine sheet_factor_bounds hR hLΓ hB hC₀ hC₁ hC₂ hx hd hw hΓ hΓp hΓ' ?_ ?_ ?_ ?_
  · simpa [Fin.sum_univ_six, add_assoc] using hη0
  · simpa [Fin.sum_univ_six, add_assoc] using hη1
  · simpa [Fin.sum_univ_six, add_assoc] using hη2
  · simpa [Fin.prod_univ_six, mul_assoc] using henv

/-- **The conjugation's envelope without `η_E ≤ 1`** (second review S2): the factor
`e^{η}` of the envelope goes into half of the frozen `s²` Gaussian. If `η ≤ F κ s²/4` then
`e^{η} e^{E₀} ≤ e^{−(F/4) κ s²} e^{−(F/(2κ))(λ + κ s)²}`, with `E₀ = sumExp F κ λ λ s` the
frozen summed exponent. The condition holds uniformly in `F` where `η ≲ F·(small)·s²`, which is
the form of `η₁ + η_u + η_E` in `sheet_weightConj_rel` off the axis cone. -/
theorem weightEnv_le {F κ η l r : ℝ} (hκ : 0 < κ) (hη : η ≤ F * κ * r ^ 2 / 4) :
    rexp η * rexp (sumExp F κ l l r) ≤
      rexp (-(F / 4 * κ * r ^ 2)) * rexp (-(F / (2 * κ) * (l + κ * r) ^ 2)) := by
  rw [← Real.exp_add, ← Real.exp_add, sumExp_self F hκ.ne' l r]
  apply Real.exp_le_exp.2
  have : F * (κ * r ^ 2 / 2) = F * κ * r ^ 2 / 2 := by ring
  have h2 : F * ((l + κ * r) ^ 2 / (2 * κ)) = F / (2 * κ) * (l + κ * r) ^ 2 := by ring
  nlinarith

end MathlibExt.Analysis.Scattering.LaunchSheetProduct3D
