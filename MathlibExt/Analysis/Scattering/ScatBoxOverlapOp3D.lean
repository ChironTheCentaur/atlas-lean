/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatBoxCoordChange3D
public import MathlibExt.Analysis.Scattering.ScatBoxQuantChange3D

/-!
# The box-overlap term of the box-wise gauge penalty in `H¹` (rung 4f-A, overlap, step 2)

The box-wise gauge part of `A_F` (BRIEF_4F 16:25Z) produces, for neighbouring boxes `j, k`, the
overlap term `ψ_k² (Op_k − Op_j)(φ_j u)`. Everything is written in box `j`'s coordinates:

* the outer and inner factors `d^s_F`, `(d^s_F)*` are the SAME geometric operators for both boxes,
  written in box `j`'s coordinates as 4e-op's `trueOp` coefficients `α`, `β` (any `ψ_k²` cut-off
  goes into `α`; `α` differentiable with bounded gradient, `β` bounded and measurable);
* only the middle multiplier differs: box `j`'s is `⟨D⟩⁻³`, box `k`'s is, by the conjugation
  identity of `ScatBoxCoordChange3D` (`boxMiddle_in_j`), the multiplier `⟨G D⟩⁻³` with
  `G = (A⁻¹)ᵀ` for the affine transition `x_k = A x_j + b`.

This file therefore states 4e-op's operator with a GENERAL middle symbol `c` (`trueOpM`), shows that
4e-op's `trueOp` is the case `c = ⟨ζ⟩⁻³` (`trueOp_eq_trueOpM`), that it is linear in `c`
(`trueOpM_sub`), and reruns `h1_trueOp_le` for any middle symbol with `|c| ≤ ε' ⟨ζ⟩⁻³`
(`h1_trueOpM_le`). With `c = ⟨G ζ⟩⁻³ − ⟨ζ⟩⁻³` and `‖G − 1‖ ≤ ε ≤ 1/4`, `ε' = 168 ε`
(`norm_cDiff_le`, from `ScatBoxQuantChange3D`), so the overlap term is `168 ε` times 4e-op's
bound (`h1_overlap_le`), and with `ε ≤ C_ε x_j R` it has the shape of the `hgauge` slot of
`ScatStarOpAssembly3D.star_op_assembly`, `(C_g / R + C_g x_j R) √N_j` (`overlap_gauge_shape`).

Nothing here depends on the chart: `G` is any linear map with `‖G − 1‖ ≤ ε` (the transition only has
to be affine for `boxMiddle_in_j`), and the `H¹` norm is 4e-op's (`halfWeight 1`).

As far as we know nothing here is new; the route is that of Stefanov–Uhlmann–Vasy, with our
box-wise choice of gauge penalty.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ScatBoxOverlapOp3D

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.GaugeOpTrue3D
open MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D (jw jw_pos F_le_jw continuous_jw)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (wSq WInt halfWeight)
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D (ej)
open MathlibExt.Analysis.Scattering.ScatBoxCoordChange3D (mOp mOp_apply fourier_mOp_ae compAff
  invT det_ne_zero_equiv mOp_compAff isBdd_comp_adjoint invT_comp_adjoint)
open MeasureTheory Real Filter FourierTransform LineDeriv
open scoped ComplexInnerProductSpace SchwartzMap

local notation "L2" => Lp (α := E3) ℂ 2 (volume : Measure E3)
local notation "𝓕₂" => Lp.fourierTransformₗᵢ E3 ℂ

/-! ## Step 1 in box `j`'s coordinates -/

/-- **Box `k`'s middle multiplier in box `j`'s coordinates.** If box `k`'s coordinates are
`x_k = A x_j + b` and `U g = g ∘ (A · + b)` pulls a box-`k` field back to box `j`, then
`U (m(D) g) = m((A⁻¹)ᵀ D) (U g)`: box `k`'s multiplier `m(D)` is the multiplier `m ∘ (A⁻¹)ᵀ` in
box `j`'s coordinates. -/
theorem boxMiddle_in_j {m : E3 → ℂ} (hm : IsBdd m) (A : E3 ≃L[ℝ] E3) (b : E3) (g : L2) :
    compAff (det_ne_zero_equiv A) b (mOp m g) =
      mOp (fun ν => m (invT A ν)) (compAff (det_ne_zero_equiv A) b g) := by
  have hm' : IsBdd fun ν => m (invT A ν) := by
    obtain ⟨hm1, K, hK⟩ := hm
    refine ⟨?_, K, fun ν => hK _⟩
    have := hm1.comp_quasiMeasurePreserving
      (ScatBoxCoordChange3D.qmp_aff (ScatBoxCoordChange3D.det_invT_ne_zero A) 0)
    have e : (fun ν => m (invT A ν)) = m ∘ ScatBoxCoordChange3D.aff (invT A) 0 := by
      funext ν; simp [ScatBoxCoordChange3D.aff]
    rw [e]; exact this
  rw [mOp_compAff hm' A b]
  congr 2
  congr 1
  funext ν
  have := congrArg (fun T : E3 →L[ℝ] E3 => T ν) (invT_comp_adjoint A)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_id', id_eq] at this
  rw [this]

/-! ## 4e-op's operator with a general middle symbol -/

/-- A middle symbol of relative size `ε'`: measurable, `|c| ≤ ε' ⟨ζ⟩⁻³`. -/
structure MidBound (F : ℝ) (c : E3 → ℂ) (ε' : ℝ) : Prop where
  meas : AEStronglyMeasurable c volume
  le : ∀ ν, ‖c ν‖ ≤ ε' * (jw F ν ^ 3)⁻¹

/-- `Π_{k ∈ K} (2πi ν_k) · c(ν)`. -/
def msymM (c : E3 → ℂ) (K : List (Fin 3)) (ν : E3) : ℂ :=
  (K.map fun k => 2 * π * Complex.I * ((ν k : ℝ) : ℂ)).prod * c ν

theorem msymM_cons (c : E3 → ℂ) (m : Fin 3) (K : List (Fin 3)) (ν : E3) :
    msymM c (m :: K) ν = 2 * π * Complex.I * ((ν m : ℝ) : ℂ) * msymM c K ν := by
  simp only [msymM, List.map_cons, List.prod_cons]; ring

/-- 4e-op's symbol is the case `c = ⟨ζ⟩⁻³`. -/
def jwInv (F : ℝ) (ν : E3) : ℂ := (((jw F ν ^ 3)⁻¹ : ℝ) : ℂ)

theorem msym_eq_msymM (F : ℝ) (K : List (Fin 3)) : msym F K = msymM (jwInv F) K := rfl

theorem norm_msymM_le {F : ℝ} (hF : 1 ≤ F) {c : E3 → ℂ} {ε' : ℝ} (hc : MidBound F c ε')
    {K : List (Fin 3)} {n : ℕ} (hK : K.length + n ≤ 3) (ν : E3) :
    ‖msymM c K ν‖ ≤ ε' * (1 / F) ^ n := by
  have hε' : 0 ≤ ε' := by
    have h1 := (norm_nonneg _).trans (hc.le ν)
    have h2 : 0 < (jw F ν ^ 3)⁻¹ := inv_pos.2 (pow_pos (jw_pos (by linarith) ν) 3)
    exact nonneg_of_mul_nonneg_left h1 h2
  have hj : F ≤ jw F ν := F_le_jw (by linarith) ν
  have hj1 : 1 ≤ jw F ν := hF.trans hj
  have hjp : 0 < jw F ν := by linarith
  rw [msymM, norm_mul]
  calc ‖(K.map fun k => 2 * π * Complex.I * ((ν k : ℝ) : ℂ)).prod‖ * ‖c ν‖
      ≤ jw F ν ^ K.length * (ε' * (jw F ν ^ 3)⁻¹) :=
        mul_le_mul (norm_prod_le ν K) (hc.le ν) (norm_nonneg _) (by positivity)
    _ ≤ jw F ν ^ (3 - n) * (ε' * (jw F ν ^ 3)⁻¹) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hj1 (by omega)) (by positivity)
    _ = ε' * (1 / jw F ν) ^ n := by
        have e : jw F ν ^ 3 = jw F ν ^ (3 - n) * jw F ν ^ n := by
          rw [← pow_add, show 3 - n + n = 3 by omega]
        rw [e, one_div_pow]
        field_simp
    _ ≤ ε' * (1 / F) ^ n := by
        gcongr

theorem aesm_msymM {c : E3 → ℂ} (hc : AEStronglyMeasurable c volume) (K : List (Fin 3)) :
    AEStronglyMeasurable (msymM c K) volume := by
  unfold msymM
  refine AEStronglyMeasurable.mul ?_ hc
  exact (continuous_list_prod K fun k _ => by fun_prop).aestronglyMeasurable

theorem isBdd_msymM {F : ℝ} (hF : 1 ≤ F) {c : E3 → ℂ} {ε' : ℝ} (hc : MidBound F c ε')
    {K : List (Fin 3)} (hK : K.length ≤ 3) : IsBdd (msymM c K) :=
  ⟨aesm_msymM hc.meas K, ε', fun ν => by simpa using norm_msymM_le hF hc (n := 0) (by omega) ν⟩

/-- The multiplier `msymM c K` on `L²`. -/
def pOpM (c : E3 → ℂ) (K : List (Fin 3)) : L2 →L[ℂ] L2 := mOp (msymM c K)

theorem pOp_eq_pOpM (F : ℝ) (K : List (Fin 3)) : pOp F K = pOpM (jwInv F) K := rfl

theorem fourier_pOpM_cons {F : ℝ} (hF : 1 ≤ F) {c : E3 → ℂ} {ε' : ℝ} (hc : MidBound F c ε')
    (m : Fin 3) {K : List (Fin 3)} (hK : K.length + 1 ≤ 3) (v : L2) :
    HasD m (pOpM c K v) (pOpM c (m :: K) v) := by
  unfold HasD
  filter_upwards [fourier_mOp_ae (isBdd_msymM hF hc (K := m :: K) (by simpa using hK)) v,
    fourier_mOp_ae (isBdd_msymM hF hc (K := K) (by omega)) v] with ν h1 h2
  rw [pOpM, pOpM, h1, h2, msymM_cons, mul_assoc]

theorem norm_pOpM_le {F : ℝ} (hF : 1 ≤ F) {c : E3 → ℂ} {ε' : ℝ} (hc : MidBound F c ε')
    {K : List (Fin 3)} {n : ℕ} (hK : K.length + n ≤ 3) (v : L2) :
    ‖pOpM c K v‖ ≤ ε' * (1 / F) ^ n * ‖v‖ := by
  rw [pOpM, mOp_apply, LinearIsometryEquiv.norm_map]
  have := norm_mulF_le (aesm_msymM hc.meas K) (norm_msymM_le hF hc hK) (𝓕₂ v)
  rwa [LinearIsometryEquiv.norm_map] at this

/-- Component `l` of `∂^K C δ^true u`, `C` the middle multiplier with symbol `c`. -/
def wvM (c : E3 → ℂ) (β : Option (Fin 3) → Fin 3 → Fin 6 → E3 → ℂ) (u : Fin 6 → L2)
    (K : List (Fin 3)) (l : Fin 3) : L2 :=
  ∑ j, ∑ o : Option (Fin 3), pOpM c (K ++ o.toList) (mulF (β o l j) (u j))

/-- Row `i` of `d^true C δ^true u` with a general middle multiplier `C = c(D)`. -/
def trueOpM (c : E3 → ℂ) (α : Option (Fin 3) → Fin 6 → Fin 3 → E3 → ℂ)
    (β : Option (Fin 3) → Fin 3 → Fin 6 → E3 → ℂ) (u : Fin 6 → L2) (i : Fin 6) : L2 :=
  ∑ l, ∑ o : Option (Fin 3), mulF (α o i l) (wvM c β u o.toList l)

/-- **4e-op's `trueOp` is the case `c = ⟨ζ⟩⁻³`.** -/
theorem trueOp_eq_trueOpM (F : ℝ) (α : Option (Fin 3) → Fin 6 → Fin 3 → E3 → ℂ)
    (β : Option (Fin 3) → Fin 3 → Fin 6 → E3 → ℂ) (u : Fin 6 → L2) (i : Fin 6) :
    trueOp F α β u i = trueOpM (jwInv F) α β u i := rfl

theorem hasD_wvM {F : ℝ} (hF : 1 ≤ F) {c : E3 → ℂ} {ε' : ℝ} (hc : MidBound F c ε')
    (β : Option (Fin 3) → Fin 3 → Fin 6 → E3 → ℂ) (u : Fin 6 → L2) (m : Fin 3)
    {K : List (Fin 3)} (hK : K.length ≤ 1) (l : Fin 3) :
    HasD m (wvM c β u K l) (wvM c β u (m :: K) l) := by
  unfold wvM
  refine hasD_sum _ fun j _ => hasD_sum _ fun o _ => ?_
  have : (K ++ o.toList).length + 1 ≤ 3 := by
    rcases o with _ | k <;> simp <;> omega
  exact fourier_pOpM_cons hF hc m this _

theorem norm_wvM_le {F : ℝ} (hF : 1 ≤ F) {c : E3 → ℂ} {ε' : ℝ} (hc : MidBound F c ε')
    {β : Option (Fin 3) → Fin 3 → Fin 6 → E3 → ℂ} {B : ℝ}
    (hβm : ∀ o l j, AEStronglyMeasurable (β o l j)) (hβ : ∀ o l j x, ‖β o l j x‖ ≤ B)
    (u : Fin 6 → L2) {K : List (Fin 3)} {n : ℕ} (hK : K.length + 1 + n ≤ 3) (l : Fin 3) :
    ‖wvM c β u K l‖ ≤ 4 * ε' * B * (1 / F) ^ n * ∑ j, ‖u j‖ := by
  have term : ∀ j (o : Option (Fin 3)),
      ‖pOpM c (K ++ o.toList) (mulF (β o l j) (u j))‖ ≤ ε' * (1 / F) ^ n * (B * ‖u j‖) := by
    intro j o
    have hl : (K ++ o.toList).length + n ≤ 3 := by
      rcases o with _ | k <;> simp <;> omega
    have hε' : 0 ≤ ε' * (1 / F) ^ n := by
      have := (norm_nonneg _).trans (norm_msymM_le hF hc hl 0)
      exact this
    exact (norm_pOpM_le hF hc hl _).trans
      (mul_le_mul_of_nonneg_left (norm_mulF_le (hβm o l j) (hβ o l j) _) hε')
  unfold wvM
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun o _ => term j o).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast; ring

/-- **The operator with a small middle symbol, in `H¹`.** If `|c| ≤ ε' ⟨ζ⟩⁻³`, the outer
coefficients are differentiable with `|α| ≤ K₀`, `‖∇α‖ ≤ K₁` and the inner ones are bounded by
`B`, then for `F ≥ 1`, `‖d^true c(D) δ^true u‖²_{H¹} ≤ (48 ε' B S)² (K₀² + 3 (K₀ + K₁/F)² / 4)`,
`S = Σ ‖u_j‖`. For `c = ⟨ζ⟩⁻³` (`ε' = 1`) this is 4e-op's `h1_trueOp_le`. -/
theorem h1_trueOpM_le {F : ℝ} (hF : 1 ≤ F) {c : E3 → ℂ} {ε' : ℝ} (hc : MidBound F c ε')
    {α : Option (Fin 3) → Fin 6 → Fin 3 → E3 → ℂ}
    {β : Option (Fin 3) → Fin 3 → Fin 6 → E3 → ℂ} {K₀ K₁ B : ℝ}
    (hα : ∀ o i l, Differentiable ℝ (α o i l)) (hα0 : ∀ o i l x, ‖α o i l x‖ ≤ K₀)
    (hα1 : ∀ o i l x, ‖fderiv ℝ (α o i l) x‖ ≤ K₁)
    (hβm : ∀ o l j, AEStronglyMeasurable (β o l j)) (hβ : ∀ o l j x, ‖β o l j x‖ ≤ B)
    (u : Fin 6 → L2) (i : Fin 6) :
    WInt (halfWeight 1) (𝓕₂ (trueOpM c α β u i)) ∧
      wSq (halfWeight 1) (𝓕₂ (trueOpM c α β u i)) ≤
        (48 * ε' * B * ∑ j, ‖u j‖) ^ 2 * (K₀ ^ 2 + 3 * (K₀ + K₁ * (1 / F)) ^ 2 / 4) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hβ none 0 0 0)
  have hK₀ : 0 ≤ K₀ := (norm_nonneg _).trans (hα0 none 0 0 0)
  have hK₁ : 0 ≤ K₁ := (norm_nonneg _).trans (hα1 none 0 0 0)
  have hε' : 0 ≤ ε' := by
    have := (norm_nonneg _).trans (norm_msymM_le hF hc (K := []) (n := 0) (by simp) 0)
    simpa using this
  have hS : 0 ≤ ∑ j, ‖u j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hlen : ∀ o : Option (Fin 3), o.toList.length ≤ 1 := fun o => by rcases o <;> simp
  have h0 : ‖trueOpM c α β u i‖ ≤ 48 * ε' * B * (∑ j, ‖u j‖) * K₀ := by
    unfold trueOpM
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun o _ => (norm_mulF_le (hα o i l).continuous.aestronglyMeasurable
        (hα0 o i l) _).trans (mul_le_mul_of_nonneg_left
          (norm_wvM_le hF hc hβm hβ u (n := 0) (by have := hlen o; omega) l) hK₀))).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
      nsmul_eq_mul, pow_zero, mul_one]
    push_cast; ring
  have hW : ∀ m (ψ : 𝓢(E3, ℂ)), ‖⟪(∂_{ej m} ψ).toLp 2, trueOpM c α β u i⟫‖ ≤
      48 * ε' * B * (∑ j, ‖u j‖) * (K₀ + K₁ * (1 / F)) * ‖ψ.toLp 2‖ := by
    intro m ψ
    unfold trueOpM
    refine (norm_inner_sum_le _ _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ => (norm_inner_sum_le _ _ _).trans
      (Finset.sum_le_sum fun o _ => (weak_mul_le (hα o i l) (hα0 o i l) (hα1 o i l) m
        (hasD_wvM hF hc β u m (hlen o) l) ψ).trans (mul_le_mul_of_nonneg_right (add_le_add
          (mul_le_mul_of_nonneg_left (norm_wvM_le hF hc hβm hβ u (n := 0)
            (by have := hlen o; simp; omega) l) hK₀)
          (mul_le_mul_of_nonneg_left (norm_wvM_le hF hc hβm hβ u (n := 1)
            (by have := hlen o; omega) l) hK₁)) (norm_nonneg _)))).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
      nsmul_eq_mul, pow_zero, pow_one, mul_one]
    push_cast; ring
  have h := h1_of_weak _ (by positivity) h0 hW
  refine ⟨h.1, h.2.trans_eq ?_⟩
  ring

/-! ## Linearity in the middle symbol -/

theorem mOp_sub {m₁ m₂ : E3 → ℂ} (h₁ : IsBdd m₁) (h₂ : IsBdd m₂) (v : L2) :
    mOp m₁ v - mOp m₂ v = mOp (fun ν => m₁ ν - m₂ ν) v := by
  obtain ⟨K₁, hK₁⟩ := h₁.2
  obtain ⟨K₂, hK₂⟩ := h₂.2
  have h₁₂ : IsBdd fun ν => m₁ ν - m₂ ν :=
    ⟨h₁.1.sub h₂.1, K₁ + K₂, fun ν => (norm_sub_le _ _).trans (add_le_add (hK₁ ν) (hK₂ ν))⟩
  apply (𝓕₂).injective
  refine Lp.ext ?_
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (𝓕₂ (mOp m₁ v)) (𝓕₂ (mOp m₂ v)), fourier_mOp_ae h₁ v,
    fourier_mOp_ae h₂ v, fourier_mOp_ae h₁₂ v] with ν e1 e2 e3 e4
  rw [e1, Pi.sub_apply, e2, e3, e4, sub_mul]

/-- **The difference of two box operators is the operator of the difference symbol.** -/
theorem trueOpM_sub {F : ℝ} (hF : 1 ≤ F) {c₁ c₂ : E3 → ℂ} {ε₁ ε₂ : ℝ} (h₁ : MidBound F c₁ ε₁)
    (h₂ : MidBound F c₂ ε₂) (α : Option (Fin 3) → Fin 6 → Fin 3 → E3 → ℂ)
    (hα : ∀ o i l, IsBdd (α o i l)) (β : Option (Fin 3) → Fin 3 → Fin 6 → E3 → ℂ)
    (u : Fin 6 → L2) (i : Fin 6) :
    trueOpM c₁ α β u i - trueOpM c₂ α β u i = trueOpM (fun ν => c₁ ν - c₂ ν) α β u i := by
  have hmul : ∀ (f : E3 → ℂ), IsBdd f → ∀ a b : L2, mulF f a - mulF f b = mulF f (a - b) :=
    fun f _ a b => (map_sub (mulF f) a b).symm
  have hp : ∀ (K : List (Fin 3)), K.length ≤ 3 → ∀ v : L2,
      pOpM c₁ K v - pOpM c₂ K v = pOpM (fun ν => c₁ ν - c₂ ν) K v := by
    intro K hK v
    rw [pOpM, pOpM, pOpM, mOp_sub (isBdd_msymM hF h₁ hK) (isBdd_msymM hF h₂ hK)]
    congr 2; funext ν; simp only [msymM]; ring
  have hw : ∀ (K : List (Fin 3)), K.length ≤ 1 → ∀ l,
      wvM c₁ β u K l - wvM c₂ β u K l = wvM (fun ν => c₁ ν - c₂ ν) β u K l := by
    intro K hK l
    unfold wvM
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun o _ => hp _ ?_ _
    rcases o with _ | k <;> simp <;> omega
  unfold trueOpM
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [hmul _ (hα o i l), hw _ (by rcases o <;> simp)]

/-! ## The difference symbol `⟨G ζ⟩⁻³ − ⟨ζ⟩⁻³` -/

/-- `⟨G ζ⟩⁻³ − ⟨ζ⟩⁻³`: box `k`'s middle symbol minus box `j`'s, in box `j`'s coordinates. -/
def cDiff (F : ℝ) (G : E3 →L[ℝ] E3) (ν : E3) : ℂ := jwInv F (G ν) - jwInv F ν

theorem jw_eq_quant (F : ℝ) (ν : E3) :
    jw F ν = ScatBoxQuantChange3D.jw F ((2 * π) • ν) := by
  have h1 := MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D.jw_sq F ν
  have h2 := ScatBoxQuantChange3D.jw_sq (F := F) ((2 * π) • ν)
  have hn : ‖(2 * π) • ν‖ ^ 2 = 4 * π ^ 2 * ‖ν‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; ring
  rw [hn] at h2
  have a : 0 ≤ jw F ν := Real.sqrt_nonneg _
  have b : 0 ≤ ScatBoxQuantChange3D.jw F ((2 * π) • ν) := Real.sqrt_nonneg _
  nlinarith [sq_nonneg (jw F ν - ScatBoxQuantChange3D.jw F ((2 * π) • ν)),
    sq_nonneg (jw F ν + ScatBoxQuantChange3D.jw F ((2 * π) • ν))]

/-- **The difference symbol is `168 ε` times `⟨ζ⟩⁻³`.** If `‖G − 1‖ ≤ ε ≤ 1/4` then
`|⟨G ζ⟩⁻³ − ⟨ζ⟩⁻³| ≤ 168 ε ⟨ζ⟩⁻³`. -/
theorem norm_cDiff_le {F : ℝ} (hF : 0 < F) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4)
    {G : E3 →L[ℝ] E3} (hG : ‖G - ContinuousLinearMap.id ℝ E3‖ ≤ ε) (ν : E3) :
    ‖cDiff F G ν‖ ≤ 168 * ε * (jw F ν ^ 3)⁻¹ := by
  have h := ScatBoxQuantChange3D.inv_jw_cube_linear_sub_le hF hε0 hε hG ((2 * π) • ν)
  rw [map_smul] at h
  rw [cDiff, jwInv, jwInv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    jw_eq_quant, jw_eq_quant]
  simpa [one_div] using h

theorem continuous_jwInv {F : ℝ} (hF : 0 < F) : Continuous (jwInv F) := by
  unfold jwInv
  refine Complex.continuous_ofReal.comp ?_
  exact ((continuous_jw F).pow 3).inv₀ fun ν => (pow_pos (jw_pos hF ν) 3).ne'

theorem midBound_jwInv {F : ℝ} (hF : 0 < F) : MidBound F (jwInv F) 1 :=
  ⟨(continuous_jwInv hF).aestronglyMeasurable, fun ν => by
    rw [jwInv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos
      (inv_pos.2 (pow_pos (jw_pos hF ν) 3)), one_mul]⟩

theorem midBound_cDiff {F : ℝ} (hF : 0 < F) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4)
    {G : E3 →L[ℝ] E3} (hG : ‖G - ContinuousLinearMap.id ℝ E3‖ ≤ ε) :
    MidBound F (cDiff F G) (168 * ε) :=
  ⟨((continuous_jwInv hF).comp G.continuous |>.sub (continuous_jwInv hF)).aestronglyMeasurable,
    norm_cDiff_le hF hε0 hε hG⟩

/-- Box `k`'s middle symbol in box `j`'s coordinates, `⟨G ζ⟩⁻³`, is a middle symbol of size
`1 + 168 ε` (so `trueOpM` with it is a bounded operator of 4e-op's kind). -/
theorem midBound_jwInv_comp {F : ℝ} (hF : 0 < F) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4)
    {G : E3 →L[ℝ] E3} (hG : ‖G - ContinuousLinearMap.id ℝ E3‖ ≤ ε) :
    MidBound F (fun ν => jwInv F (G ν)) (1 + 168 * ε) :=
  ⟨((continuous_jwInv hF).comp G.continuous).aestronglyMeasurable, fun ν => by
    have h1 := norm_cDiff_le hF hε0 hε hG ν
    have h2 := (midBound_jwInv hF).le ν
    have : jwInv F (G ν) = cDiff F G ν + jwInv F ν := by rw [cDiff]; ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    linarith⟩

/-! ## The overlap term in `H¹` -/

/-- **The overlap term in `H¹`.** In box `j`'s coordinates, box `k`'s operator
`d^true ⟨G D⟩⁻³ δ^true` minus box `j`'s `d^true ⟨D⟩⁻³ δ^true` (4e-op's `trueOp`), with the SAME
outer and inner coefficients, has `‖·‖²_{H¹} ≤ (48 · 168 ε · B S)² (K₀² + 3 (K₀ + K₁/F)²/4)`
whenever `‖G − 1‖ ≤ ε ≤ 1/4`. -/
theorem h1_overlap_le {F : ℝ} (hF : 1 ≤ F) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4)
    {G : E3 →L[ℝ] E3} (hG : ‖G - ContinuousLinearMap.id ℝ E3‖ ≤ ε)
    {α : Option (Fin 3) → Fin 6 → Fin 3 → E3 → ℂ}
    {β : Option (Fin 3) → Fin 3 → Fin 6 → E3 → ℂ} {K₀ K₁ B : ℝ}
    (hα : ∀ o i l, Differentiable ℝ (α o i l)) (hα0 : ∀ o i l x, ‖α o i l x‖ ≤ K₀)
    (hα1 : ∀ o i l x, ‖fderiv ℝ (α o i l) x‖ ≤ K₁)
    (hβm : ∀ o l j, AEStronglyMeasurable (β o l j)) (hβ : ∀ o l j x, ‖β o l j x‖ ≤ B)
    (u : Fin 6 → L2) (i : Fin 6) :
    WInt (halfWeight 1) (𝓕₂ (trueOpM (fun ν => jwInv F (G ν)) α β u i - trueOp F α β u i)) ∧
      wSq (halfWeight 1) (𝓕₂ (trueOpM (fun ν => jwInv F (G ν)) α β u i - trueOp F α β u i)) ≤
        (48 * (168 * ε) * B * ∑ j, ‖u j‖) ^ 2 * (K₀ ^ 2 + 3 * (K₀ + K₁ * (1 / F)) ^ 2 / 4) := by
  have hF0 : 0 < F := by linarith
  have hαb : ∀ o i l, IsBdd (α o i l) := fun o i l =>
    ⟨(hα o i l).continuous.aestronglyMeasurable, K₀, hα0 o i l⟩
  rw [trueOp_eq_trueOpM, trueOpM_sub hF (midBound_jwInv_comp hF0 hε0 hε hG) (midBound_jwInv hF0)
    α hαb β u i]
  exact h1_trueOpM_le hF (midBound_cDiff hF0 hε0 hε hG) hα hα0 hα1 hβm hβ u i

/-- `Σ_j ‖u_j‖ ≤ √6 · (Σ_j ‖u_j‖²)^{1/2}` (Cauchy–Schwarz over the six components). -/
theorem sum_norm_le_sqrt (u : Fin 6 → L2) :
    ∑ j, ‖u j‖ ≤ Real.sqrt 6 * Real.sqrt (∑ j, ‖u j‖ ^ 2) := by
  rw [← Real.sqrt_mul (by norm_num)]
  apply Real.le_sqrt_of_sq_le
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 6 => (1 : ℝ)) fun j => ‖u j‖
  simpa using this

/-- **The `hgauge` shape of `star_op_assembly`.** If the frame change between neighbouring boxes
is `‖G − 1‖ ≤ ε ≤ 1/4` with `ε ≤ C_ε x R`, and the input satisfies `Σ_j ‖u_j‖² ≤ N` (`u` = the
cut-off field `φ_j u`, `N = N_j`), then each row of the overlap term has
`‖·‖_{H¹} ≤ (C_g / R + C_g x R) √N` with
`C_g = 48 · 168 · C_ε · B · √6 · √(K₀² + 3 (K₀ + K₁/F)²/4)`, independent of `R`, `x` and `u`. -/
theorem overlap_gauge_shape {F : ℝ} (hF : 1 ≤ F) {ε Cε x R N : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 4) (hεx : ε ≤ Cε * x * R) (hCε : 0 ≤ Cε) (hR : 0 < R)
    {G : E3 →L[ℝ] E3} (hG : ‖G - ContinuousLinearMap.id ℝ E3‖ ≤ ε)
    {α : Option (Fin 3) → Fin 6 → Fin 3 → E3 → ℂ}
    {β : Option (Fin 3) → Fin 3 → Fin 6 → E3 → ℂ} {K₀ K₁ B : ℝ}
    (hα : ∀ o i l, Differentiable ℝ (α o i l)) (hα0 : ∀ o i l x, ‖α o i l x‖ ≤ K₀)
    (hα1 : ∀ o i l x, ‖fderiv ℝ (α o i l) x‖ ≤ K₁)
    (hβm : ∀ o l j, AEStronglyMeasurable (β o l j)) (hβ : ∀ o l j x, ‖β o l j x‖ ≤ B)
    (u : Fin 6 → L2) (hN : ∑ j, ‖u j‖ ^ 2 ≤ N) (i : Fin 6) :
    Real.sqrt (wSq (halfWeight 1)
        (𝓕₂ (trueOpM (fun ν => jwInv F (G ν)) α β u i - trueOp F α β u i))) ≤
      (48 * 168 * Cε * B * Real.sqrt 6 * Real.sqrt (K₀ ^ 2 + 3 * (K₀ + K₁ * (1 / F)) ^ 2 / 4) / R +
        48 * 168 * Cε * B * Real.sqrt 6 *
          Real.sqrt (K₀ ^ 2 + 3 * (K₀ + K₁ * (1 / F)) ^ 2 / 4) * x * R) * Real.sqrt N := by
  have h := (h1_overlap_le hF hε0 hε hG hα hα0 hα1 hβm hβ u i).2
  have hB : 0 ≤ B := (norm_nonneg _).trans (hβ none 0 0 0)
  have hS : 0 ≤ ∑ j, ‖u j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set Q := K₀ ^ 2 + 3 * (K₀ + K₁ * (1 / F)) ^ 2 / 4 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hεxR : 0 ≤ Cε * x * R := hε0.trans hεx
  have hN0 : 0 ≤ N := (Finset.sum_nonneg fun j _ => sq_nonneg ‖u j‖).trans hN
  have hSN : ∑ j, ‖u j‖ ≤ Real.sqrt 6 * Real.sqrt N :=
    (sum_norm_le_sqrt u).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hN) (by positivity))
  have h1 : Real.sqrt (wSq (halfWeight 1)
      (𝓕₂ (trueOpM (fun ν => jwInv F (G ν)) α β u i - trueOp F α β u i))) ≤
      48 * (168 * ε) * B * (∑ j, ‖u j‖) * Real.sqrt Q := by
    calc _ ≤ Real.sqrt ((48 * (168 * ε) * B * ∑ j, ‖u j‖) ^ 2 * Q) := Real.sqrt_le_sqrt h
      _ = 48 * (168 * ε) * B * (∑ j, ‖u j‖) * Real.sqrt Q := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  refine h1.trans ?_
  have hsq : 0 ≤ Real.sqrt Q := Real.sqrt_nonneg _
  have h6 : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg _
  have hsN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have step : 48 * (168 * ε) * B * (∑ j, ‖u j‖) * Real.sqrt Q ≤
      48 * 168 * (Cε * x * R) * B * (Real.sqrt 6 * Real.sqrt N) * Real.sqrt Q := by
    have a : 48 * (168 * ε) * B ≤ 48 * 168 * (Cε * x * R) * B := by nlinarith
    have b := mul_le_mul a hSN hS (by positivity)
    exact mul_le_mul_of_nonneg_right b hsq
  refine step.trans ?_
  have hC : 0 ≤ 48 * 168 * Cε * B * Real.sqrt 6 * Real.sqrt Q / R * Real.sqrt N := by
    have : 0 ≤ Cε := hCε
    positivity
  have e : (48 * 168 * Cε * B * Real.sqrt 6 * Real.sqrt Q / R +
      48 * 168 * Cε * B * Real.sqrt 6 * Real.sqrt Q * x * R) * Real.sqrt N =
      48 * 168 * Cε * B * Real.sqrt 6 * Real.sqrt Q / R * Real.sqrt N +
        48 * 168 * (Cε * x * R) * B * (Real.sqrt 6 * Real.sqrt N) * Real.sqrt Q := by ring
  rw [e]; linarith

end MathlibExt.Analysis.Scattering.ScatBoxOverlapOp3D
