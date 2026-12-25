/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovModeEstimate3D
public import MathlibExt.Analysis.Scattering.CurvedPestovPositiveCurvature3D

/-!
# Mode estimate under `α`-controlled curvature (TENSOR-TOMO-POS-3D, rung 2)

An analogue of Paternain–Salo–Uhlmann (Math. Ann. 2015, arXiv:1404.7009) Lemma 5.3, which is
stated for closed manifolds, for `n = 3` on a convex domain with boundary (`u = 0` over `∂Ω`),
in the cone coordinates of `CurvedPestovTensorTomography3D`. It replaces
`mode_estimate` (which assumes `K ≤ 0`) by a version for `α`-controlled curvature
(`AlphaControlledOn`, allowing `K > 0`).

For a degree-`k` mode `w` with `X w = A + B` (`A = X₊w`, `B = X₋w`), write `a = ‖A‖²`, `b = ‖B‖²`
(`wNormSq`), `H = ‖∇ₕw‖²`, `C = ∫ curvForm(∇ᵥw)` and `Q = ‖𝐗∇ᵥw‖²`. Then
* the mode Pestov identity `pestov_mode`: `(2k+2)a − 2kb − H + C = 0`;
* the square bound of `mode_estimate`: `H ≥ (k+2)/(k+1) a + (k−1)/k b`;
* `𝐗∇ᵥw = ∇ᵥA + ∇ᵥB − ∇ₕw` (`comm_vgrad_geoX`) and the vertical fluxes give
  `Q = H + (k+2)(k−1)(a + b)` (`normSq_covX_vgrad_mode`);
* `α`-control: `C ≤ (1 − α) Q`.
Eliminating `H`, `C`, `Q`: `Bα · b ≤ Aα · a` with
`Aα = k² + 3k − α k²(k+2)/(k+1)` and `Bα = α(k−1)(k+1)²/k − (k−2)(k+1)`, which is PSU's
`C_α² = Aα / Bα` for `n = 3`. `Bα > 0` iff `α > k(k−2)/((k−1)(k+1))`; at `α = 1`,
`Aα / Bα = psuConst k`.

## Main results
* `normSq_covX_vgrad_mode`: `Q = H + (k+2)(k−1)(a + b)`.
* `mode_estimate_alpha`: `Bα · ‖X₋w‖² ≤ Aα · ‖X₊w‖²` under `AlphaControlledOn μ Ω α`, `0 ≤ α ≤ 1`.
* `mode_estimate_alpha_div`: `‖X₋w‖² ≤ (Aα/Bα) ‖X₊w‖²` when `α > k(k−2)/((k−1)(k+1))`.
* `psuAlphaA_one`, `psuAlphaB_one`: at `α = 1` the constants are those of `mode_estimate`.

## Scope
PSU's Lemma 5.3 threshold `k(k−2)/((k−1)(k+1))` tends to `1` as `k → ∞`, so for a fixed `α < 1`
this estimate holds only for finitely many `k`. The AH84 telescoping assembly
(`degree_le_one_of_geoX_degree_two`, all `k ≥ 4`) therefore does NOT carry over to `α < 1`. PSU
prove tensor tomography under `α ≥ α_{m,n}` by the tail estimate of their Thm 9.1 / 10.1 / 11.8
instead; that is the next rung (`/mnt/project-files/tensor-tomo-pos-3d/PLAN.md`). For `m = 2`,
`n = 3`, the one mode estimate it needs is `k = 3`, threshold `3/8`, which the cap
(`α = 1/2`) meets.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

noncomputable section

open MeasureTheory Set

/-- PSU Lemma 5.3, `n = 3`: numerator `Aα = k² + 3k − α k²(k+2)/(k+1)`. -/
def psuAlphaA (k : ℕ) (α : ℝ) : ℝ := (k : ℝ) ^ 2 + 3 * k - α * ((k : ℝ) ^ 2 * (k + 2) / (k + 1))

/-- PSU Lemma 5.3, `n = 3`: denominator `Bα = α(k−1)(k+1)²/k − (k−2)(k+1)`. -/
def psuAlphaB (k : ℕ) (α : ℝ) : ℝ :=
  α * (((k : ℝ) - 1) * (k + 1) ^ 2 / k) - ((k : ℝ) - 2) * (k + 1)

lemma psuAlphaB_pos {k : ℕ} (hk : 2 ≤ k) {α : ℝ}
    (hα : (k : ℝ) * (k - 2) < α * (((k : ℝ) - 1) * (k + 1))) : 0 < psuAlphaB k α := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  unfold psuAlphaB
  have : α * (((k : ℝ) - 1) * (k + 1) ^ 2 / k) =
      (α * (((k : ℝ) - 1) * (k + 1))) * ((k + 1) / k) := by field_simp
  rw [this]
  have h1 : (k : ℝ) * (k - 2) * ((k + 1) / k) = ((k : ℝ) - 2) * (k + 1) := by field_simp
  have h2 : 0 < ((k : ℝ) + 1) / k := by positivity
  nlinarith [mul_lt_mul_of_pos_right hα h2]

lemma psuAlphaA_one (k : ℕ) (hk : 1 ≤ k) :
    psuAlphaA k 1 = 2 * k + 2 - ((k : ℝ) + 2) / (k + 1) := by
  have : (k : ℝ) + 1 ≠ 0 := by positivity
  unfold psuAlphaA; field_simp; ring

lemma psuAlphaB_one (k : ℕ) (hk : 1 ≤ k) :
    psuAlphaB k 1 = 2 * k + ((k : ℝ) - 1) / k := by
  have : (k : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                           positivity
  unfold psuAlphaB; field_simp; ring

/-- At `α = 1` (`K ≤ 0`) the ratio is `psuConst k`, the constant of `mode_estimate`. -/
lemma psuAlpha_one_ratio (k : ℕ) (hk : 1 ≤ k) :
    psuAlphaA k 1 = psuConst k * psuAlphaB k 1 := by
  have hkp : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : (k : ℝ) ≠ 0 := by positivity
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (2 : ℝ) * k - 1 ≠ 0 := fun h => by linarith
  rw [psuAlphaA_one k hk, psuAlphaB_one k hk, psuConst]
  field_simp
  ring

lemma wNormSq_eq (μ : Ed 3 → ℝ) (Ω : Set (Ed 3)) (G : Phase 3 → ℝ) : wNormSq μ Ω G =
    ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * (nsq p.2 * (G p * G p)) :=
  integral_congr_ae (Filter.Eventually.of_forall fun p => by simp only [sq]; ring)

lemma setIntegral_add_add {S : Set (Phase 3)} {f g h₁ h₂ : Phase 3 → ℝ}
    (hf : Integrable f (volume.restrict S)) (hg : Integrable g (volume.restrict S))
    (h1 : Integrable h₁ (volume.restrict S)) (h2 : Integrable h₂ (volume.restrict S)) (c d : ℝ) :
    ∫ p in S, (f p + g p + (c * h₁ p + d * h₂ p)) =
      (∫ p in S, f p) + (∫ p in S, g p) + (c * (∫ p in S, h₁ p) + d * ∫ p in S, h₂ p) := by
  rw [integral_add (f := fun p => f p + g p) (g := fun p => c * h₁ p + d * h₂ p) (hf.add hg)
    ((h1.const_mul c).add (h2.const_mul d)), integral_add hf hg,
    integral_add (f := fun p => c * h₁ p) (g := fun p => d * h₂ p) (h1.const_mul c)
    (h2.const_mul d), integral_const_mul, integral_const_mul]

lemma setIntegral_add_sub {S : Set (Phase 3)} {f g h₁ h₂ : Phase 3 → ℝ}
    (hf : Integrable f (volume.restrict S)) (hg : Integrable g (volume.restrict S))
    (h1 : Integrable h₁ (volume.restrict S)) (h2 : Integrable h₂ (volume.restrict S)) (c d : ℝ) :
    ∫ p in S, (f p + g p - (c * h₁ p + d * h₂ p)) =
      (∫ p in S, f p) + (∫ p in S, g p) - (c * (∫ p in S, h₁ p) + d * ∫ p in S, h₂ p) := by
  rw [integral_sub (f := fun p => f p + g p) (g := fun p => c * h₁ p + d * h₂ p) (hf.add hg)
    ((h1.const_mul c).add (h2.const_mul d)), integral_add hf hg,
    integral_add (f := fun p => c * h₁ p) (g := fun p => d * h₂ p) (h1.const_mul c)
    (h2.const_mul d), integral_const_mul, integral_const_mul]

lemma setIntegral_pestov_split {S : Set (Phase 3)} {f g h₁ h₂ : Phase 3 → ℝ}
    (hf : Integrable f (volume.restrict S)) (hg : Integrable g (volume.restrict S))
    (h1 : Integrable h₁ (volume.restrict S)) (h2 : Integrable h₂ (volume.restrict S)) (c d : ℝ) :
    ∫ p in S, (c * h₁ p - d * h₂ p - f p + g p) =
      c * (∫ p in S, h₁ p) - d * (∫ p in S, h₂ p) - (∫ p in S, f p) + ∫ p in S, g p := by
  rw [integral_add (f := fun p => c * h₁ p - d * h₂ p - f p) (g := g)
    (((h1.const_mul c).sub (h2.const_mul d)).sub hf) hg,
    integral_sub (f := fun p => c * h₁ p - d * h₂ p) (g := f)
    ((h1.const_mul c).sub (h2.const_mul d)) hf,
    integral_sub (f := fun p => c * h₁ p) (g := fun p => d * h₂ p) (h1.const_mul c)
    (h2.const_mul d), integral_const_mul, integral_const_mul]

lemma integrable_of_continuous_vanish (Ω : Set (Ed 3)) {K : Set (Phase 3)}
    (hK : IsCompact K) {f : Phase 3 → ℝ} (hf : Continuous f) (hv : ∀ p, p ∉ K → f p = 0) :
    Integrable f (volume.restrict (Ω ×ˢ univ)) :=
  (hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hK hv)).integrableOn

/-- **`‖𝐗∇ᵥw‖² = ‖∇ₕw‖² + (k+2)(k−1)(‖X₊w‖² + ‖X₋w‖²)`** for a degree-`k` mode (cone form). -/
theorem normSq_covX_vgrad_mode {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) (Ω : Set (Ed 3))
    {w : Phase 3 → ℝ} (hw : ContDiff ℝ 3 w) (hc : HasCompactSupport w) (k : ℕ) (hk : 1 ≤ k)
    (hwe : IsVertEigen ((k : ℝ) * (k + 1)) w)
    {A B : Phase 3 → ℝ} (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (hAc : HasCompactSupport A) (hBc : HasCompactSupport B)
    (hAe : IsVertEigen (((k : ℝ) + 1) * (k + 2)) A) (hBe : IsVertEigen (((k : ℝ) - 1) * k) B)
    (hsplit : ∀ p, geoX μ w p = A p + B p) :
    ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * ∑ i, covX μ (vgrad w) p i ^ 2 =
      (∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * ∑ i, hgrad μ w p i ^ 2) +
        ((k : ℝ) + 2) * (k - 1) * (wNormSq μ Ω A + wNormSq μ Ω B) := by
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  have hA1 : ContDiff ℝ 1 A := hA.of_le (by norm_num)
  have hB1 : ContDiff ℝ 1 B := hB.of_le (by norm_num)
  have hμ1 : Differentiable ℝ μ := hμ.differentiable (by norm_num)
  have hdμ := dμ_differentiable_of_contDiff hμ
  have hkp : (1 : ℝ) ≤ k := by exact_mod_cast hk
  -- `𝐗∇ᵥw = ∇ᵥA + ∇ᵥB − ∇ₕw`
  have hcov : ∀ p i, covX μ (vgrad w) p i = vgrad A p i + vgrad B p i - hgrad μ w p i := by
    intro p i
    have h1 := comm_vgrad_geoX hμ1 hdμ hw2 p i
    have hXfun : geoX μ w = fun p => A p + B p := funext hsplit
    rw [hXfun, vgrad_add ((hA.differentiable (by norm_num)) p)
      ((hB.differentiable (by norm_num)) p)] at h1
    linarith
  have Fa := setIntegral_vflux Ω hμ hA1 (contDiff_hgrad hμ hw2) hAc
  have Fb := setIntegral_vflux Ω hμ hB1 (contDiff_hgrad hμ hw2) hBc
  have Gaa := setIntegral_vflux Ω hμ hA1 (contDiff_vgrad hA) hAc
  have Gbb := setIntegral_vflux Ω hμ hB1 (contDiff_vgrad hB) hBc
  have Gab := setIntegral_vflux Ω hμ hA1 (contDiff_vgrad hB) hAc
  have O := integral_mode_orthogonal Ω hμ (a := ((k : ℝ) + 1) * (k + 2))
    (b := ((k : ℝ) - 1) * k) (by nlinarith) hA hB hAc hBc hAe hBe
  have IO := integrable_weighted_mul hμ Ω hA.continuous hB.continuous hAc
  have Iqa := integrable_weighted_mul hμ Ω hA.continuous hA.continuous hAc
  have Iqb := integrable_weighted_mul hμ Ω hB.continuous hB.continuous hBc
  -- integrability of `e^{3μ}|∇ₕw|²`
  have h3 : Continuous (fun p : Phase 3 => μ p.1) := (contDiff_mu_fst hμ).continuous
  have hE : Continuous (fun p : Phase 3 => Real.exp (3 * μ p.1)) :=
    Real.continuous_exp.comp (continuous_const.mul h3)
  have hH : ∀ i, Continuous (fun p => hgrad μ w p i) :=
    fun i => (contDiff_hgrad hμ hw2 i).continuous
  have IH : Integrable (fun p => Real.exp (3 * μ p.1) * ∑ i, hgrad μ w p i ^ 2)
      (volume.restrict (Ω ×ˢ univ)) := by
    refine integrable_of_continuous_vanish Ω hc.isCompact ?_ fun p hp => ?_
    · simp only [Fin.sum_univ_three]; exact hE.mul (by fun_prop)
    · simp [(geoX_vgrad_hgrad_eq_zero (μ := μ) hp).2.2]
  -- the zero-integral fluxes, combined
  obtain ⟨F, hF⟩ : ∃ F : Fin 6 → Phase 3 → ℝ, F = ![
    fun p => Real.exp (3 * μ p.1) *
      (∑ i, vgrad A p i * hgrad μ w p i + A p * divV (hgrad μ w) p),
    fun p => Real.exp (3 * μ p.1) *
      (∑ i, vgrad B p i * hgrad μ w p i + B p * divV (hgrad μ w) p),
    fun p => Real.exp (3 * μ p.1) * (∑ i, vgrad A p i * vgrad A p i + A p * divV (vgrad A) p),
    fun p => Real.exp (3 * μ p.1) * (∑ i, vgrad B p i * vgrad B p i + B p * divV (vgrad B) p),
    fun p => Real.exp (3 * μ p.1) * (∑ i, vgrad A p i * vgrad B p i + A p * divV (vgrad B) p),
    fun p => Real.exp (3 * μ p.1) * (nsq p.2 * (A p * B p))] := ⟨_, rfl⟩
  obtain ⟨c, hcc⟩ : ∃ c : Fin 6 → ℝ,
      c = ![-2, -2, 1, 1, 2, 2 * ((k : ℝ) ^ 2 - k - 3)] := ⟨_, rfl⟩
  have hFi : ∀ i, Integrable (F i) (volume.restrict (Ω ×ˢ univ)) := by
    intro i; rw [hF]; fin_cases i
    exacts [Fa.1, Fb.1, Gaa.1, Gbb.1, Gab.1, IO]
  have hF0 : ∀ i, ∫ p in Ω ×ˢ univ, F i p = 0 := by
    intro i; rw [hF]; fin_cases i
    exacts [Fa.2, Fb.2, Gaa.2, Gbb.2, Gab.2, O]
  obtain ⟨Z, hZ⟩ : ∃ Z : Phase 3 → ℝ, Z = fun p => ∑ i, c i * F i p := ⟨_, rfl⟩
  have hZi : Integrable Z (volume.restrict (Ω ×ˢ univ)) := by
    rw [hZ]; exact integrable_finsetSum _ fun i _ => (hFi i).const_mul _
  have hZ0 : ∫ p in Ω ×ˢ univ, Z p = 0 := by
    rw [hZ, integral_finsetSum _ fun i _ => (hFi i).const_mul _]
    exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, hF0 i, mul_zero]
  set κ : ℝ := ((k : ℝ) + 2) * (k - 1) with hκ
  have hpt : ∀ p, Real.exp (3 * μ p.1) * ∑ i, covX μ (vgrad w) p i ^ 2 =
      Real.exp (3 * μ p.1) * ∑ i, hgrad μ w p i ^ 2 + Z p +
        (κ * (Real.exp (3 * μ p.1) * (nsq p.2 * (A p * A p))) +
          κ * (Real.exp (3 * μ p.1) * (nsq p.2 * (B p * B p)))) := fun p => by
    rw [hZ, hF, hcc]
    simp only [Fin.sum_univ_six, Matrix.cons_val, Fin.isValue, hcov]
    rw [divV_hgrad_mode hμ hw k hwe hA hB hAe hBe hsplit p, hAe p, hBe p, hκ]
    simp only [Fin.sum_univ_three]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  refine (setIntegral_add_add IH hZi Iqa Iqb κ κ).trans ?_
  rw [hZ0, wNormSq_eq μ Ω A, wNormSq_eq μ Ω B]
  ring

/-- **PSU Lemma 5.3, `n = 3`, under `α`-controlled curvature** (cone form, with boundary).
Under the hypotheses of `pestov_mode`, `AlphaControlledOn μ Ω α` with `0 ≤ α ≤ 1`, and `k ≥ 1`:
`Bα · ‖X₋w‖² ≤ Aα · ‖X₊w‖²` (`psuAlphaB`, `psuAlphaA`). -/
theorem mode_estimate_alpha {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) {Ω : Set (Ed 3)}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) {α : ℝ} (hα0 : 0 ≤ α)
    (hαc : AlphaControlledOn μ Ω α)
    {w : Phase 3 → ℝ} (hw : ContDiff ℝ 3 w) (hc : HasCompactSupport w)
    (hb : ∀ x ∈ frontier Ω, ∀ ξ, w (x, ξ) = 0) (k : ℕ) (hk : 1 ≤ k)
    (hwe : IsVertEigen ((k : ℝ) * (k + 1)) w)
    {A B : Phase 3 → ℝ} (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (hAc : HasCompactSupport A) (hBc : HasCompactSupport B)
    (hAe : IsVertEigen (((k : ℝ) + 1) * (k + 2)) A) (hBe : IsVertEigen (((k : ℝ) - 1) * k) B)
    (hsplit : ∀ p, geoX μ w p = A p + B p) :
    psuAlphaB k α * wNormSq μ Ω B ≤ psuAlphaA k α * wNormSq μ Ω A := by
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  have hkp : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  set a := wNormSq μ Ω A with ha
  set b := wNormSq μ Ω B with hb'
  set H := ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * ∑ i, hgrad μ w p i ^ 2 with hH
  set C := ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * curvForm μ p.1 p.2 (vgrad w p) with hC
  set Q := ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * ∑ i, covX μ (vgrad w) p i ^ 2 with hQ
  -- integrability of the four pieces
  have h3 : Continuous (fun p : Phase 3 => μ p.1) := (contDiff_mu_fst hμ).continuous
  have hE : Continuous (fun p : Phase 3 => Real.exp (3 * μ p.1)) :=
    Real.continuous_exp.comp (continuous_const.mul h3)
  have h4 : ∀ i, Continuous (fun p : Phase 3 => p.2 i) :=
    fun i => (contDiff_snd_apply' i (n := 0)).continuous
  have hHc : ∀ i, Continuous (fun p => hgrad μ w p i) :=
    fun i => (contDiff_hgrad hμ hw2 i).continuous
  have hVc : ∀ j, Continuous (fun p => vgrad w p j) := fun j => (contDiff_vgrad hw2 j).continuous
  have van := fun p (hp : p ∉ tsupport w) => geoX_vgrad_hgrad_eq_zero (μ := μ) hp
  have IH : Integrable (fun p => Real.exp (3 * μ p.1) * ∑ i, hgrad μ w p i ^ 2)
      (volume.restrict (Ω ×ˢ univ)) := by
    refine integrable_of_continuous_vanish Ω hc.isCompact ?_ fun p hp => ?_
    · simp only [Fin.sum_univ_three]; exact hE.mul (by fun_prop)
    · simp [(van p hp).2.2]
  have IC : Integrable (fun p => Real.exp (3 * μ p.1) * curvForm μ p.1 p.2 (vgrad w p))
      (volume.restrict (Ω ×ˢ univ)) :=
    integrable_of_continuous_vanish Ω hc.isCompact
      (hE.mul (continuous_curvForm hμ hVc)) fun p hp => by
        have : vgrad w p = 0 := funext (van p hp).2.1
        simp [this, curvForm]
  have Iqa := integrable_weighted_mul hμ Ω hA.continuous hA.continuous hAc
  have Iqb := integrable_weighted_mul hμ Ω hB.continuous hB.continuous hBc
  -- (III) the mode Pestov identity: `(2k+2)a − 2kb − H + C = 0`
  have E0 := pestov_mode hμ hΩo hΩc hw hc hb k hwe hA hB hAc hBc hAe hBe hsplit
  have hE0 : (2 * k + 2) * a - 2 * k * b - H + C = 0 := by
    have hpt : ∀ p, Real.exp (3 * μ p.1) *
        ((2 * k + 2) * nsq p.2 * A p ^ 2 - 2 * k * nsq p.2 * B p ^ 2 -
          ∑ i, hgrad μ w p i ^ 2 + curvForm μ p.1 p.2 (vgrad w p)) =
        ((2 * k + 2) * (Real.exp (3 * μ p.1) * (nsq p.2 * (A p * A p))) -
          2 * k * (Real.exp (3 * μ p.1) * (nsq p.2 * (B p * B p))) -
          Real.exp (3 * μ p.1) * ∑ i, hgrad μ w p i ^ 2) +
          Real.exp (3 * μ p.1) * curvForm μ p.1 p.2 (vgrad w p) := fun p => by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      setIntegral_pestov_split IH IC Iqa Iqb] at E0
    rw [ha, hb', wNormSq_eq μ Ω A, wNormSq_eq μ Ω B]
    linarith
  -- (I) the square bound with the curvature put back: `∫ R = cA a − cB b + C`, `R ≥ 0`
  have hS : ((k : ℝ) + 2) / (k + 1) * a + ((k : ℝ) - 1) / k * b ≤ H := by
    have hA1 : ContDiff ℝ 1 A := hA.of_le (by norm_num)
    have hB1 : ContDiff ℝ 1 B := hB.of_le (by norm_num)
    have Fa := setIntegral_vflux Ω hμ hA1 (contDiff_hgrad hμ hw2) hAc
    have Fb := setIntegral_vflux Ω hμ hB1 (contDiff_hgrad hμ hw2) hBc
    have Gaa := setIntegral_vflux Ω hμ hA1 (contDiff_vgrad hA) hAc
    have Gbb := setIntegral_vflux Ω hμ hB1 (contDiff_vgrad hB) hBc
    have Gab := setIntegral_vflux Ω hμ hA1 (contDiff_vgrad hB) hAc
    have O := integral_mode_orthogonal Ω hμ (a := ((k : ℝ) + 1) * (k + 2))
      (b := ((k : ℝ) - 1) * k) (by nlinarith) hA hB hAc hBc hAe hBe
    have IO := integrable_weighted_mul hμ Ω hA.continuous hB.continuous hAc
    obtain ⟨α', hα'⟩ : ∃ α' : ℝ, α' = 1 / ((k : ℝ) + 1) := ⟨_, rfl⟩
    obtain ⟨β', hβ'⟩ : ∃ β' : ℝ, β' = -1 / (k : ℝ) := ⟨_, rfl⟩
    obtain ⟨F, hF⟩ : ∃ F : Fin 6 → Phase 3 → ℝ, F = ![
      fun p => Real.exp (3 * μ p.1) *
        (∑ i, vgrad A p i * hgrad μ w p i + A p * divV (hgrad μ w) p),
      fun p => Real.exp (3 * μ p.1) *
        (∑ i, vgrad B p i * hgrad μ w p i + B p * divV (hgrad μ w) p),
      fun p => Real.exp (3 * μ p.1) * (∑ i, vgrad A p i * vgrad A p i + A p * divV (vgrad A) p),
      fun p => Real.exp (3 * μ p.1) * (∑ i, vgrad B p i * vgrad B p i + B p * divV (vgrad B) p),
      fun p => Real.exp (3 * μ p.1) * (∑ i, vgrad A p i * vgrad B p i + A p * divV (vgrad B) p),
      fun p => Real.exp (3 * μ p.1) * (nsq p.2 * (A p * B p))] := ⟨_, rfl⟩
    obtain ⟨c, hcc⟩ : ∃ c : Fin 6 → ℝ,
        c = ![-2 * α', -2 * β', α' ^ 2, β' ^ 2, 2 * α' * β', 2 * ((k : ℝ) + 2) / k] :=
      ⟨_, rfl⟩
    have hFi : ∀ i, Integrable (F i) (volume.restrict (Ω ×ˢ univ)) := by
      intro i; rw [hF]; fin_cases i
      exacts [Fa.1, Fb.1, Gaa.1, Gbb.1, Gab.1, IO]
    have hF0 : ∀ i, ∫ p in Ω ×ˢ univ, F i p = 0 := by
      intro i; rw [hF]; fin_cases i
      exacts [Fa.2, Fb.2, Gaa.2, Gbb.2, Gab.2, O]
    obtain ⟨Z, hZ⟩ : ∃ Z : Phase 3 → ℝ, Z = fun p => ∑ i, c i * F i p := ⟨_, rfl⟩
    have hZi : Integrable Z (volume.restrict (Ω ×ˢ univ)) := by
      rw [hZ]; exact integrable_finsetSum _ fun i _ => (hFi i).const_mul _
    have hZ0 : ∫ p in Ω ×ˢ univ, Z p = 0 := by
      rw [hZ, integral_finsetSum _ fun i _ => (hFi i).const_mul _]
      exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, hF0 i, mul_zero]
    obtain ⟨R, hR⟩ : ∃ R : Phase 3 → ℝ, R = fun p => Real.exp (3 * μ p.1) *
      ∑ i, (hgrad μ w p i - α' * vgrad A p i - β' * vgrad B p i) ^ 2 := ⟨_, rfl⟩
    have hRnn : ∀ p, 0 ≤ R p := fun p => by
      rw [hR]; exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hpt : ∀ p, R p = Real.exp (3 * μ p.1) * ∑ i, hgrad μ w p i ^ 2 + Z p -
        (((k : ℝ) + 2) / (k + 1) * (Real.exp (3 * μ p.1) * (nsq p.2 * (A p * A p))) +
          ((k : ℝ) - 1) / k * (Real.exp (3 * μ p.1) * (nsq p.2 * (B p * B p)))) := fun p => by
      rw [hR, hZ, hF, hcc, hα', hβ']
      simp only [Fin.sum_univ_six, Matrix.cons_val, Fin.isValue]
      rw [divV_hgrad_mode hμ hw k hwe hA hB hAe hBe hsplit p, hAe p, hBe p]
      simp only [Fin.sum_univ_three]
      field_simp
      ring
    have hRi : ∫ p in Ω ×ˢ univ, R p =
        H - (((k : ℝ) + 2) / (k + 1) * a + ((k : ℝ) - 1) / k * b) := by
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
      refine (setIntegral_add_sub IH hZi Iqa Iqb _ _).trans ?_
      rw [hZ0, add_zero, ha, hb', wNormSq_eq μ Ω A, wNormSq_eq μ Ω B]
    have : 0 ≤ ∫ p in Ω ×ˢ univ, R p := integral_nonneg hRnn
    linarith
  -- (II) `Q = H + (k+2)(k−1)(a+b)`
  have hQ' := normSq_covX_vgrad_mode hμ Ω hw hc k hk hwe hA hB hAc hBc hAe hBe hsplit
  -- (IV) `α`-control on `Z = ∇ᵥ w`
  have hctl : C ≤ (1 - α) * Q := hαc _ (admissibleField_vgrad hw2 hc hb)
  -- eliminate
  have hAa : psuAlphaA k α = 2 * k + 2 + (1 - α) * (((k : ℝ) + 2) * (k - 1)) -
      α * (((k : ℝ) + 2) / (k + 1)) := by
    unfold psuAlphaA; field_simp; ring
  have hBb : psuAlphaB k α = 2 * k - (1 - α) * (((k : ℝ) + 2) * (k - 1)) +
      α * (((k : ℝ) - 1) / k) := by
    unfold psuAlphaB; field_simp; ring
  rw [hAa, hBb]
  have hSα := mul_le_mul_of_nonneg_left hS hα0
  nlinarith [hSα, hctl, hE0, hQ']

/-- **Mode estimate with the constant** `C_α² = Aα / Bα`, valid when
`α > k(k−2)/((k−1)(k+1))` (PSU Lemma 5.3, `n = 3`). -/
theorem mode_estimate_alpha_div {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) {Ω : Set (Ed 3)}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) {α : ℝ} (hα0 : 0 ≤ α)
    (hαc : AlphaControlledOn μ Ω α)
    {w : Phase 3 → ℝ} (hw : ContDiff ℝ 3 w) (hc : HasCompactSupport w)
    (hb : ∀ x ∈ frontier Ω, ∀ ξ, w (x, ξ) = 0) (k : ℕ) (hk : 2 ≤ k)
    (hthr : (k : ℝ) * (k - 2) < α * (((k : ℝ) - 1) * (k + 1)))
    (hwe : IsVertEigen ((k : ℝ) * (k + 1)) w)
    {A B : Phase 3 → ℝ} (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (hAc : HasCompactSupport A) (hBc : HasCompactSupport B)
    (hAe : IsVertEigen (((k : ℝ) + 1) * (k + 2)) A) (hBe : IsVertEigen (((k : ℝ) - 1) * k) B)
    (hsplit : ∀ p, geoX μ w p = A p + B p) :
    wNormSq μ Ω B ≤ psuAlphaA k α / psuAlphaB k α * wNormSq μ Ω A := by
  have hB0 := psuAlphaB_pos hk hthr
  have h := mode_estimate_alpha hμ hΩo hΩc hα0 hαc hw hc hb k (by omega) hwe hA hB hAc hBc hAe
    hBe hsplit
  rw [div_mul_eq_mul_div, le_div_iff₀ hB0]
  linarith

/-- The cap (`α = 1/2`) clears the `k = 3` threshold `3/8` (the mode PSU's `m = 2` argument
needs), but not `k = 4` (threshold `8/15`): Lemma 5.3 alone cannot give all modes. -/
lemma cap_threshold_three : ((3 : ℕ) : ℝ) * (3 - 2) < 1 / 2 * (((3 : ℕ) : ℝ) - 1) * (3 + 1) ∧
    ¬ (((4 : ℕ) : ℝ) * (4 - 2) < 1 / 2 * ((((4 : ℕ) : ℝ) - 1) * (4 + 1))) := by
  norm_num

end

end MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D
