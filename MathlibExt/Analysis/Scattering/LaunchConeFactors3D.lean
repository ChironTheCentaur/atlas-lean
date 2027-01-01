/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchConeCoord3D
public import MathlibExt.Analysis.Scattering.LaunchBendJoint3D
public import MathlibExt.Analysis.Scattering.LaunchWeightConj3D
public import MathlibExt.Analysis.Scattering.LaunchConeSheet3D
public import MathlibExt.Analysis.Scattering.LaunchTensorJoint3D

/-!
# Derivative sizes of the directions and the bend of the true launch on the cone
(rung K2B-4c, step 3, item 5, region A, third part; HANDOFF_K2B4C_STEP3Q step 1)

On the near-axis cone the true launch `U = jUv (Z, Δ)` is compared with nothing: each factor is
bounded by itself. With `Lu` a bound of `‖U′‖` (`LaunchConeCoord3D.norm_jUv'_le`: it grows like
`K‖Δ‖`, which is paid only because `‖Δ‖ ≲ |λ|` on region A, reviewer note N-hh) and `s = cylS U`:

* `cone_dir_deriv`: the tensor directions `U_i/s` (`i = 1, 2`) have value `≤ 1` and joint
  derivative `≤ (2/s)·Lu`.
* `cone_weight_deriv` (generic `X`): the weight `W′(κ, λ)e^{−F(λs + κs²)}` against itself
  (`rel_weightConj` with exact pairs): `|W| ≤ G`, `‖W′‖ ≤ L_W·G`, with `G` carrying
  `e^{sumExp F κ λ λ s}` (the Gaussian) and `L_W` polynomial in the input sizes, every constant
  explicit.
* `cone_weight_box`: `cone_weight_deriv` at the true box launch, fed with `cone_bend_deriv`,
  `cone_lam_deriv`, `cone_s_deriv` (bend floor `m ≤ |κ(U)|` a hypothesis).
* `cut_weight_deriv` (generic `X`): the weight times the cutoff `ψ(λ)²` (`|ψ| ≤ 1`,
  `|ψ′| ≤ Dψ`): same `G`, derivative `(L_W + 2DψLl)·G` (normal-operator ruling, #1805).
* `cone_tensor_box` (weight-free): the tensor factors `T_i(λ, U₁/s, U₂/s)` at the true box
  launch, `|T_i| ≤ 2G²`, `‖T_i′‖ ≤ 2L·2G²`, `G = |λ| + 3`, `L = (1 + |λ|)Lu/s + 4Lu/s`.
* `cone_bend_deriv`: the bend `κ = bendForm(own(z(Z)); U₁/s, U₂/s)` with `Z`-dependent own
  coefficients has joint derivative `≤ 2K·(2/s)Lu + K′`, `K = |A₁| + 2|B| + |A₂|` at `z`,
  `K′ = 2M₃t/a` (the coefficient derivatives, as in `cmp_jointBend`). Proved by `cmp_bendVar`
  against ITSELF (both direction pairs are exact, `η = η′ = 0`), so no `δ ≤ s/2` is needed.

On the cone `1/s = |λ|/|U₀|`, so both sizes are polynomial in `λ` and `1/|Δ|`.

What this does NOT do: the density derivative on the cone, and
the assembly of the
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
open MathlibExt.Analysis.Scattering.LaunchWeightConj3D (sumExp rel_weightConj)
open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D (cylL)
open MathlibExt.Analysis.Scattering.LaunchConeCoord3D (cone_s_deriv cone_lam_deriv)
open MathlibExt.Analysis.Scattering.LaunchConeSheet3D (abs_bendForm_unit_le)
open MathlibExt.Analysis.Scattering.LaunchTensorJoint3D (rel_tensor_of_cmps)
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D (kernelTensorVec)
open MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D (lD)
open MathlibExt.Analysis.Scattering.KernelToBox3D (ownBendWeight)
open Real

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

/-- **The weight factor on the cone, bounded by itself** (HANDOFF_K2B4C_STEP3Q step 2):
`rel_weightConj` with the true functions on BOTH sides (exact pairs, every `η = 0`). With
`|κ(p)| ≤ Bκ`, `‖κ′‖ ≤ Lκ`, `|λ(p)| ≤ Bl`, `‖λ′‖ ≤ Ll`, `|s(p)| ≤ Br`, `‖s′‖ ≤ Lr` and the
floor `0 < m ≤ |κ(p)|`, the weight `W = W′(κ, λ) e^{−F(λ s + κ s²)}` has
`|W(p)| ≤ G` and `‖W′‖ ≤ L_W · G`, with the explicit
`G = (2Sχ₀²e^{FS²/m} + 1)·(½)(1/m + 1)·e^{sumExp F κ λ λ s}` (the Gaussian stays in `G`) and
`L_W = c₁(4/m²)Lκ + (4/m²)Lκ + (F/2)(Bl²(4/m²)Lκ + (1/m)(2 Bl Ll))`
`+ F(Bl Lr + Br Ll + 2Bκ Br Lr + Br² Lκ)`,
`c₁ = 2S χ₀² (FS²/2) e^{FS²/m}`. -/
theorem cone_weight_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F S χ₀ : ℝ} {χ : ℝ → ℝ} (hF : 0 ≤ F) (hS : 0 ≤ S)
    (hχc : Continuous χ) (hχ : ∀ l ∈ Set.uIcc (-S) S, |χ l| ≤ χ₀)
    {κ l r : X → ℝ} {κ' l' r' : X →L[ℝ] ℝ} {p : X} {Bκ Lκ Bl Ll Br Lr m : ℝ}
    (hκd : HasFDerivAt κ κ' p) (hld : HasFDerivAt l l' p) (hrd : HasFDerivAt r r' p)
    (hBκ : |κ p| ≤ Bκ) (hLκ : ‖κ'‖ ≤ Lκ) (hBl : |l p| ≤ Bl) (hLl : ‖l'‖ ≤ Ll)
    (hBr : |r p| ≤ Br) (hLr : ‖r'‖ ≤ Lr) (hm : 0 < m) (hgm : m ≤ |κ p|) :
    let c₁ := 2 * S * (χ₀ ^ 2 * (F * S ^ 2 / 2) * rexp (F * S ^ 2 / 2 * (2 / m)))
    let LW := c₁ * (4 / m ^ 2 * Lκ) + 4 / m ^ 2 * Lκ +
      (F / 2 * (Bl * Bl * (4 / m ^ 2 * Lκ) + 1 / m * (Bl * Ll + Bl * Ll)) +
        F * (Bl * Lr + Br * Ll + (Bκ * (Br * Lr + Br * Lr) + Br * Br * Lκ)))
    let G := (2 * S * (χ₀ ^ 2 * rexp (F * S ^ 2 / 2 * (2 / m))) + 1) * (1 / 2 * (1 / m + 1)) *
      rexp (sumExp F (κ p) (l p) (l p) (r p))
    ∃ W' : X →L[ℝ] ℝ,
      HasFDerivAt (fun y => ownBendWeight F S χ (κ y) (l y) *
          rexp (-F * (l y * r y + κ y * (r y * r y)))) W' p ∧
        |ownBendWeight F S χ (κ p) (l p) * rexp (-F * (l p * r p + κ p * (r p * r p)))| ≤ G ∧
        ‖W'‖ ≤ LW * G := by
  intro c₁ LW G
  have cκ : Cmp κ κ κ' κ' p 0 0 Bκ Lκ := ⟨hκd, hκd, by simp, by simp, hBκ, hLκ⟩
  have cl : Cmp l l l' l' p 0 0 Bl Ll := ⟨hld, hld, by simp, by simp, hBl, hLl⟩
  have cr : Cmp r r r' r' p 0 0 Br Lr := ⟨hrd, hrd, by simp, by simp, hBr, hLr⟩
  obtain ⟨W₁', W₀', G₀, R, hG⟩ :=
    rel_weightConj hF hS hχc hχ cκ cl cl cr hm hgm (by positivity)
  have hF2 : |-(F / 2)| = F / 2 := by rw [abs_neg, abs_of_nonneg (by positivity)]
  have hF1 : |-F| = F := by rw [abs_neg, abs_of_nonneg hF]
  have hGG : G₀ ≤ G := hG.trans (le_of_eq (by
    simp only [G, mul_zero, zero_mul, add_zero, Real.exp_zero, one_mul, hF2, hF1,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]))
  have hG0 : 0 ≤ G₀ := (abs_nonneg _).trans R.2.2.1
  refine ⟨W₁', R.1, R.2.2.1.trans hGG, ?_⟩
  have h0κ : 0 ≤ Bκ := (abs_nonneg _).trans hBκ
  have h0l : 0 ≤ Bl := (abs_nonneg _).trans hBl
  have h0r : 0 ≤ Br := (abs_nonneg _).trans hBr
  have h1κ : 0 ≤ Lκ := (norm_nonneg _).trans hLκ
  have h1l : 0 ≤ Ll := (norm_nonneg _).trans hLl
  have h1r : 0 ≤ Lr := (norm_nonneg _).trans hLr
  have hLW : 0 ≤ LW := by positivity
  refine R.2.2.2.2.2.1.trans (mul_le_mul (le_of_eq ?_) hGG hG0 hLW)
  simp only [LW, c₁, mul_zero, zero_mul, add_zero, hF2, hF1]

/-- **The weight factor at the true box launch on the cone**: `cone_weight_deriv` fed with
`cone_bend_deriv` (κ), `cone_lam_deriv` (λ) and `cone_s_deriv` (s). With `Lu` bounding `‖U′‖`,
`s = s(U)`, `λ = λ(U)`, `K`, `K′` as in `cone_bend_deriv`, and a bend floor `0 < m ≤ |κ(U)|`:
`|W| ≤ G`, `‖W′‖ ≤ L_W G`, with the input sizes `Bκ = K`, `Lκ = 2K(2/s)Lu + K′`, `Bl = |λ|`,
`Ll = (1 + |λ|)/s · Lu`, `Br = s`, `Lr = Lu`. -/
theorem cone_weight_box (h : BoxHyp ψ (boxMapA a t c Z) Δ a t M₂ M₃) {Lu : ℝ}
    (hLu : ‖jUv' ψ c a t (Z, Δ)‖ ≤ Lu) (hs : 0 < cylS (jUv ψ c a t (Z, Δ)))
    {F S χ₀ m : ℝ} {χ : ℝ → ℝ} (hF : 0 ≤ F) (hS : 0 ≤ S) (hχc : Continuous χ)
    (hχ : ∀ l ∈ Set.uIcc (-S) S, |χ l| ≤ χ₀) (hm : 0 < m)
    (hgm : m ≤ |bendForm (ownA₁ a ψ (boxMapA a t c Z)) (ownA₂ a ψ (boxMapA a t c Z))
      (ownB a ψ (boxMapA a t c Z)) (jUv ψ c a t (Z, Δ) 1 / cylS (jUv ψ c a t (Z, Δ)))
      (jUv ψ c a t (Z, Δ) 2 / cylS (jUv ψ c a t (Z, Δ)))|) :
    let z := boxMapA a t c Z
    let U := jUv ψ c a t
    let κ := fun y : E3 × E3 => bendForm (ownA₁ a ψ (boxMapA a t c y.1))
      (ownA₂ a ψ (boxMapA a t c y.1)) (ownB a ψ (boxMapA a t c y.1))
      (U y 1 / cylS (U y)) (U y 2 / cylS (U y))
    let K := |ownA₁ a ψ z| + 2 * |ownB a ψ z| + |ownA₂ a ψ z|
    let s := cylS (U (Z, Δ))
    let lam := cylL (U (Z, Δ))
    let Bκ := K
    let Lκ := 2 * K * (2 / s * Lu) + 2 * M₃ * t / a
    let Bl := |lam|
    let Ll := (1 + |lam|) / s * Lu
    let Br := s
    let Lr := Lu
    let c₁ := 2 * S * (χ₀ ^ 2 * (F * S ^ 2 / 2) * rexp (F * S ^ 2 / 2 * (2 / m)))
    let LW := c₁ * (4 / m ^ 2 * Lκ) + 4 / m ^ 2 * Lκ +
      (F / 2 * (Bl * Bl * (4 / m ^ 2 * Lκ) + 1 / m * (Bl * Ll + Bl * Ll)) +
        F * (Bl * Lr + Br * Ll + (Bκ * (Br * Lr + Br * Lr) + Br * Br * Lκ)))
    let G := (2 * S * (χ₀ ^ 2 * rexp (F * S ^ 2 / 2 * (2 / m))) + 1) * (1 / 2 * (1 / m + 1)) *
      rexp (sumExp F (κ (Z, Δ)) lam lam s)
    ∃ W' : E3 × E3 →L[ℝ] ℝ,
      HasFDerivAt (fun y => ownBendWeight F S χ (κ y) (cylL (U y)) *
          rexp (-F * (cylL (U y) * cylS (U y) + κ y * (cylS (U y) * cylS (U y))))) W' (Z, Δ) ∧
        |ownBendWeight F S χ (κ (Z, Δ)) lam * rexp (-F * (lam * s + κ (Z, Δ) * (s * s)))| ≤ G ∧
        ‖W'‖ ≤ LW * G := by
  intro z U κ K s lam Bκ Lκ Bl Ll Br Lr c₁ LW G
  obtain ⟨fκ, hκd, hκn⟩ := cone_bend_deriv h hLu hs
  obtain ⟨hld, hln⟩ := cone_lam_deriv h hLu hs
  obtain ⟨hrd, hrn⟩ := cone_s_deriv h hLu hs
  have hBκ : |κ (Z, Δ)| ≤ Bκ := abs_bendForm_unit_le _ _ _ hs
  have hBr : |cylS (U (Z, Δ))| ≤ Br := (abs_of_pos hs).le
  exact cone_weight_deriv (κ := κ) (l := fun y => cylL (U y)) (r := fun y => cylS (U y))
    hF hS hχc hχ hκd hld hrd hBκ hκn le_rfl hln hBr hrn hm hgm

/-- **The tensor factors at the true box launch on the cone** (weight-free): `rel_tensor_of_cmps`
with exact pairs `λ(U)` (`cone_lam_deriv`) and the two directions (`cone_dir_deriv`). With
`G = |λ| + 1 + 1 + 1` and `L = (1 + |λ|)/s·Lu + 2·(2/s)Lu`: `|T_i| ≤ 2G²`, `‖T_i′‖ ≤ 2L·2G²`. -/
theorem cone_tensor_box (h : BoxHyp ψ (boxMapA a t c Z) Δ a t M₂ M₃) {Lu : ℝ}
    (hLu : ‖jUv' ψ c a t (Z, Δ)‖ ≤ Lu) (hs : 0 < cylS (jUv ψ c a t (Z, Δ))) (i : Fin 6) :
    let U := jUv ψ c a t
    let s := cylS (U (Z, Δ))
    let lam := cylL (U (Z, Δ))
    let G := |lam| + 1 + 1 + 1
    let L := (1 + |lam|) / s * Lu + 2 / s * Lu + 2 / s * Lu
    ∃ D : E3 × E3 →L[ℝ] ℝ,
      HasFDerivAt (fun y => kernelTensorVec (cylL (U y)) (U y 1 / cylS (U y))
        (U y 2 / cylS (U y)) i) D (Z, Δ) ∧
      |kernelTensorVec lam (U (Z, Δ) 1 / s) (U (Z, Δ) 2 / s) i| ≤ 2 * (G * G) ∧
      ‖D‖ ≤ (L + L) * (2 * (G * G)) := by
  intro U s lam G L
  obtain ⟨hld, hln⟩ := cone_lam_deriv h hLu hs
  have cl : Cmp (fun y => cylL (U y)) (fun y => cylL (U y))
      ((lD (U (Z, Δ))).comp (jUv' ψ c a t (Z, Δ)))
      ((lD (U (Z, Δ))).comp (jUv' ψ c a t (Z, Δ))) (Z, Δ) 0 0 |lam|
      ((1 + |lam|) / s * Lu) := ⟨hld, hld, by simp, by simp, le_rfl, hln⟩
  obtain ⟨D₁, D₀, R⟩ := rel_tensor_of_cmps cl (cone_dir_deriv h hLu hs 1 (by decide))
    (cone_dir_deriv h hLu hs 2 (by decide)) i
  simp only [add_zero, zero_mul] at R
  exact ⟨D₁, R.1, R.2.2.1, R.2.2.2.2.2.1⟩

/-- **The weight with the cutoff `ψ(λ)²`** (ruling end/nt/RULING_1805_NT_SECOND.md: the kernel rows
keep the Gaussian, the weight gains `ψ(μ)² ≤ 1` supported where `χ ≠ 0`). Generic in `X`: if the
weight `W` has `|W(p)| ≤ G`, `‖W′‖ ≤ L_W·G`, `ψ` is differentiable at `λ(p)` with `|ψ(λ p)| ≤ 1`,
`|ψ′(λ p)| ≤ Dψ`, and `‖λ′‖ ≤ Ll`, then `ψ(λ)²·W` has `|·| ≤ G` and
`‖·′‖ ≤ (L_W + 2 Dψ Ll)·G`. (The `Dψ` term sits where `ψ′ ≠ 0`, in the Gaussian's tail.) -/
theorem cut_weight_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {W l : X → ℝ} {W' l' : X →L[ℝ] ℝ} {p : X} {ψc : ℝ → ℝ} {ψ' G LW Dψ Ll : ℝ}
    (hW : HasFDerivAt W W' p) (hl : HasFDerivAt l l' p) (hψ : HasDerivAt ψc ψ' (l p))
    (hWG : |W p| ≤ G) (hW' : ‖W'‖ ≤ LW * G) (hψ1 : |ψc (l p)| ≤ 1) (hψ' : |ψ'| ≤ Dψ)
    (hLl : ‖l'‖ ≤ Ll) :
    ∃ f' : X →L[ℝ] ℝ,
      HasFDerivAt (fun y => ψc (l y) ^ 2 * W y) f' p ∧ |ψc (l p) ^ 2 * W p| ≤ G ∧
        ‖f'‖ ≤ (LW + 2 * Dψ * Ll) * G := by
  have hc : HasFDerivAt (fun y => ψc (l y)) (ψ' • l') p := hψ.comp_hasFDerivAt p hl
  have hsq := (hc.pow 2).mul hW
  refine ⟨_, hsq, ?_, ?_⟩
  · rw [abs_mul, abs_pow]
    have h1 : |ψc (l p)| ^ 2 ≤ 1 := by
      have := abs_nonneg (ψc (l p)); nlinarith
    calc |ψc (l p)| ^ 2 * |W p| ≤ 1 * |W p| := by gcongr
      _ ≤ G := by linarith
  · have hG0 : 0 ≤ G := (abs_nonneg _).trans hWG
    have hD0 : 0 ≤ Dψ := (abs_nonneg _).trans hψ'
    have hL0 : 0 ≤ Ll := (norm_nonneg _).trans hLl
    have hψ0 : 0 ≤ |ψc (l p)| := abs_nonneg _
    have hW0 : 0 ≤ |W p| := abs_nonneg _
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs, abs_pow, nsmul_eq_mul, Nat.cast_ofNat, abs_mul,
      Nat.add_one_sub_one, pow_one, abs_two]
    have hψ2 : |ψc (l p)| ^ 2 ≤ 1 := by nlinarith
    have e1 : |ψc (l p)| ^ 2 * ‖W'‖ ≤ LW * G :=
      (mul_le_of_le_one_left (norm_nonneg _) hψ2).trans hW'
    have h3 : |ψ'| * ‖l'‖ ≤ Dψ * Ll := mul_le_mul hψ' hLl (norm_nonneg _) hD0
    have e2 : |W p| * (2 * |ψc (l p)| * (|ψ'| * ‖l'‖)) ≤ G * (2 * 1 * (Dψ * Ll)) := by
      gcongr
    nlinarith

end MathlibExt.Analysis.Scattering.LaunchConeFactors3D
