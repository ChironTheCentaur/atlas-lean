/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Haberman's Lemma 5.2 on `ℝ³`: the rotation and `τ` average of `|p_ζ|⁻¹` (AH81, rung 2)

Second layer of B. Haberman, *Uniqueness in Calderón's problem for conductivities with unbounded
gradient*, Forum Math. Sigma **3** (2015) e2 (arXiv:1410.2201), on top of
`HabermanAveragedBourgain3D` (rung 1, same namespace).

Haberman averages `ζ(τ, U) = τ U(e₁ - i e₂)` over `U ∈ O(3)` (Haar) and `τ ∈ [M, 2M]`. With his
normalization (20), `∫_{O(n)} f(Uθ) dμ(U) = ⨍_{S^{n-1}} f`, and `p_{ζ(τ,U)}(k) = p_{ζ(τ)}(U⁻¹k)`
(`habSym_map`), the `U`-average of `|p_{ζ(τ,U)}(k)|⁻¹` is the normalized sphere average at
radius `‖k‖` of `|p_{ζ(τ)}|⁻¹` for any fixed frame. Here that sphere average is `sphAvg`, with
`sph = volume.toSphere` (total mass `4π`, `sph_univ`).

## Main results

* `habermanLemma52`: for `M > 0`, every frame and measurable `g` (playing `f̂`),
  `M⁻¹ ∫_M^{2M} ∫ ⨍_{S²} |p_{ζ(τ)}(‖2πξ‖ω)|⁻¹ dσ(ω) |g(ξ)|² dξ dτ
    ≤ 27648/(πM) ‖P_{<8M} g‖²_{Ḣ^{-1/2}} + 2 ‖P_{≥8M} g‖²_{Ḣ^{-1}}` (`habXdotAvg`,
  `hdotNegHalfLow`, `hdotNegOneHigh`). This is Lemma 5.2 with explicit constants. The split is
  at `‖2πξ‖ = 8M` (the high half is rung 1's `enorm_habSym_inv_le`); both halves are bounded,
  so every `ξ` is covered.
* `avg_sphAvg_habSym_inv_le_low`: the kernel bound behind it, `≤ 27648/(π M r)` for
  `0 < r ≤ 8M`; `avg_sphAvg_habSym_inv_le_high`: `≤ 2 r⁻²` for `r ≥ 8M`.
* `lintegral_closedBall_habSym_one_inv_le`: `∫_{‖k‖ ≤ ρ} |p₁(k)|⁻¹ dk ≤ 27648 ρ²` for
  `0 < ρ ≤ 8` (`τ = 1`, any frame).
* Tools: `lintegral_eq_sphere_radial` (polar coordinates `∫ H = ∫_{S²} ∫_0^∞ t² H(tω)`),
  `lintegral_Icc_inv_sq_comp_div` (the substitution `t = r/τ`), `box_lintegral_le` (Tonelli on
  `[-R,R]³`), `lintegral_Icc_abs_sub_rpow_neg` (`∫_{-R}^{R} |s-c|^{-α} ≤ 2(3R)^{1-α}/(1-α)`).

## Route

`p_τ(rω) = τ² p₁((r/τ)ω)`, so the substitution `t = r/τ` turns the `τ`-average at radius `r` into
`r⁻¹ ∫_{r/2M}^{r/M} |p₁(tω)|⁻¹ dt`; inserting `t²/a²` (`a = r/2M`) and integrating over `S²`
gives a ball integral of `|p₁|⁻¹`. In coordinates `y` with `y₀ = ⟨e₁,k⟩`, `y₂ = ⟨e₂,k⟩`,
`|p₁| ≥ max(|w|, 2|y₀|)` with `w = (y₂-1)² - (1 - y₀² - y₁²)`. For `ρ ≤ 1/2` use
`|p₁|⁻¹ ≤ |y₀|^{-1/2} |y₂ - s₁|^{-1/2}` (one root `s₁` of `w` nearby); for `ρ ≤ 8` use
`|p₁|⁻¹ ≤ |y₀|^{-2/3} |w|^{-1/3}` and `|w| ≥ min(|y₂ - s₁|, |y₂ - s₂|)²`, which is uniform in
the roots even when they merge.

## Scope (what is NOT proved here)

* The identity between the `O(3)` Haar average and `sphAvg` is not formalized: no Haar measure on
  `O(3)` is used. `sphAvg` is the sphere side of Haberman's (20); `habXdotAvg` is therefore the
  averaged `‖g‖²_{Ẋ^{-1/2}_ζ}` through that identity, not through a Haar integral.
* Lemma 3.3 (Stein–Tomas), Lemma 5.1, Theorem 5.3 and Theorem 1.1 are not attempted.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

open MeasureTheory Real Set
open scoped ENNReal

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem lintegral_Ioc_rpow_neg {α A : ℝ} (hα1 : α < 1) (hA : 0 < A) :
    ∫⁻ u in Ioc 0 A, ENNReal.ofReal u ^ (-α) = ENNReal.ofReal (A ^ (1 - α) / (1 - α)) := by
  have hcongr : ∀ᵐ u ∂(volume.restrict (Ioc 0 A)), ENNReal.ofReal u ^ (-α) =
      ENNReal.ofReal (u ^ (-α)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [ENNReal.ofReal_rpow_of_pos hu.1]
  rw [lintegral_congr_ae hcongr, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [← intervalIntegral.integral_of_le hA.le, integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith)]
    congr 1; ring_nf
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hA.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact Real.rpow_nonneg hu.1.le _

/-- `∫_{[-B,B]} |u|^{-α} ≤ 2 B^{1-α}/(1-α)`. -/
theorem lintegral_Icc_abs_rpow_neg {α B : ℝ} (hα1 : α < 1) (hB : 0 < B) :
    ∫⁻ u in Icc (-B) B, ENNReal.ofReal |u| ^ (-α) ≤
      2 * ENNReal.ofReal (B ^ (1 - α) / (1 - α)) := by
  have hsub : Icc (-B) B ⊆ (Neg.neg ⁻¹' Icc 0 B) ∪ Ioc 0 B := by
    intro u hu
    rcases le_or_gt u 0 with h | h
    · left; simp only [mem_preimage, mem_Icc]; constructor <;> linarith [hu.1]
    · right; exact ⟨h, hu.2⟩
  calc ∫⁻ u in Icc (-B) B, ENNReal.ofReal |u| ^ (-α)
      ≤ ∫⁻ u in (Neg.neg ⁻¹' Icc 0 B) ∪ Ioc 0 B, ENNReal.ofReal |u| ^ (-α) :=
        lintegral_mono_set hsub
    _ ≤ (∫⁻ u in Neg.neg ⁻¹' Icc 0 B, ENNReal.ofReal |u| ^ (-α)) +
          ∫⁻ u in Ioc 0 B, ENNReal.ofReal |u| ^ (-α) := lintegral_union_le _ _ _
    _ = 2 * ENNReal.ofReal (B ^ (1 - α) / (1 - α)) := by
        have h1 : ∫⁻ u in Neg.neg ⁻¹' Icc 0 B, ENNReal.ofReal |u| ^ (-α) =
            ∫⁻ u in Icc 0 B, ENNReal.ofReal |u| ^ (-α) := by
          have := MeasurePreserving.setLIntegral_comp_preimage_emb
            (Measure.measurePreserving_neg (volume : Measure ℝ))
            (MeasurableEquiv.neg ℝ).measurableEmbedding (fun u : ℝ ↦ ENNReal.ofReal |u| ^ (-α))
            (Icc 0 B)
          simpa only [abs_neg] using this
        have h2 : ∫⁻ u in Icc 0 B, ENNReal.ofReal |u| ^ (-α) =
            ∫⁻ u in Ioc 0 B, ENNReal.ofReal |u| ^ (-α) := setLIntegral_congr Ioc_ae_eq_Icc.symm
        have h3 : ∫⁻ u in Ioc 0 B, ENNReal.ofReal |u| ^ (-α) =
            ∫⁻ u in Ioc 0 B, ENNReal.ofReal u ^ (-α) :=
          setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by rw [abs_of_pos hu.1]
        rw [h1, h2, h3, lintegral_Ioc_rpow_neg hα1 hB, two_mul]

/-- Shifted: `∫_{[-R,R]} |s - c|^{-α} ds ≤ 2 (3R)^{1-α}/(1-α)` for every `c`. -/
theorem lintegral_Icc_abs_sub_rpow_neg {α R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hR : 0 < R) (c : ℝ) :
    ∫⁻ s in Icc (-R) R, ENNReal.ofReal |s - c| ^ (-α) ≤
      2 * ENNReal.ofReal ((3 * R) ^ (1 - α) / (1 - α)) := by
  rcases le_or_gt |c| (2 * R) with hc | hc
  · have hsub : Icc (-R) R ⊆ (fun s ↦ s - c) ⁻¹' Icc (-(3 * R)) (3 * R) := by
      intro s hs
      have := abs_le.mp hc
      simp only [mem_preimage, mem_Icc]; constructor <;> linarith [hs.1, hs.2]
    calc ∫⁻ s in Icc (-R) R, ENNReal.ofReal |s - c| ^ (-α)
        ≤ ∫⁻ s in (fun s ↦ s - c) ⁻¹' Icc (-(3 * R)) (3 * R), ENNReal.ofReal |s - c| ^ (-α) :=
          lintegral_mono_set hsub
      _ = ∫⁻ u in Icc (-(3 * R)) (3 * R), ENNReal.ofReal |u| ^ (-α) :=
          (measurePreserving_sub_right (volume : Measure ℝ) c).setLIntegral_comp_preimage_emb
            (MeasurableEquiv.subRight c).measurableEmbedding (fun u : ℝ ↦ ENNReal.ofReal |u| ^ (-α))
            (Icc (-(3 * R)) (3 * R))
      _ ≤ _ := lintegral_Icc_abs_rpow_neg hα1 (by linarith)
  · have hpt : ∀ s ∈ Icc (-R) R, ENNReal.ofReal |s - c| ^ (-α) ≤ ENNReal.ofReal R ^ (-α) := by
      intro s hs
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      refine ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow ?_ hα0.le)
      apply ENNReal.ofReal_le_ofReal
      have : R ≤ |s - c| := by
        rcases le_or_gt 0 c with h0 | h0
        · rw [abs_of_nonneg h0] at hc; rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.2]
        · rw [abs_of_neg h0] at hc; rw [abs_of_pos (by linarith [hs.1])]; linarith [hs.1]
      exact this
    calc ∫⁻ s in Icc (-R) R, ENNReal.ofReal |s - c| ^ (-α)
        ≤ ∫⁻ _ in Icc (-R) R, ENNReal.ofReal R ^ (-α) :=
          setLIntegral_mono measurable_const hpt
      _ = ENNReal.ofReal (R - -R) * ENNReal.ofReal R ^ (-α) := by
          rw [setLIntegral_const, Real.volume_Icc, mul_comm]
      _ = 2 * ENNReal.ofReal (R ^ (1 - α)) := by
          have e : R - -R = 2 * R := by ring
          rw [e, ENNReal.ofReal_rpow_of_pos hR, ENNReal.ofReal_mul (by norm_num), mul_assoc,
            ← ENNReal.ofReal_mul hR.le, ENNReal.ofReal_ofNat]
          congr 2
          rw [show 1 - α = 1 + -α by ring, Real.rpow_add hR, Real.rpow_one]
      _ ≤ 2 * ENNReal.ofReal ((3 * R) ^ (1 - α) / (1 - α)) := by
          gcongr
          rw [le_div_iff₀ (by linarith)]
          calc R ^ (1 - α) * (1 - α) ≤ R ^ (1 - α) * 1 := by
                gcongr; linarith
            _ ≤ (3 * R) ^ (1 - α) := by
                rw [mul_one]; exact Real.rpow_le_rpow hR.le (by linarith) (by linarith)

theorem box_lintegral_le {R : ℝ} (f : (Fin 3 → ℝ) → ℝ≥0∞) (φ : ℝ → ℝ≥0∞)
    (ψ : ℝ → ℝ → ℝ → ℝ≥0∞) {A B : ℝ≥0∞}
    (hf : ∀ y ∈ Set.pi univ (fun _ ↦ Icc (-R) R), f y ≤ φ (y 0) * ψ (y 0) (y 1) (y 2))
    (hφm : Measurable φ) (hφ : ∫⁻ x in Icc (-R) R, φ x ≤ A)
    (hψm : ∀ x z, Measurable (ψ x z))
    (hψ : ∀ x ∈ Icc (-R) R, ∀ z ∈ Icc (-R) R, ∫⁻ s in Icc (-R) R, ψ x z s ≤ B) :
    ∫⁻ y in Set.pi univ (fun _ ↦ Icc (-R) R), f y ≤ A * (ENNReal.ofReal (R - -R) * B) := by
  set I := Icc (-R) R
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  set e2 := MeasurableEquiv.finTwoArrow (α := ℝ)
  have he2 := volume_preserving_finTwoArrow ℝ
  have hev : ∀ x a b : ℝ, e.symm (x, e2.symm (a, b)) 0 = x ∧
      e.symm (x, e2.symm (a, b)) 1 = a ∧ e.symm (x, e2.symm (a, b)) 2 = b := by
    intro x a b
    refine ⟨?_, ?_, ?_⟩ <;> rfl
  rw [← lintegral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]
  rw [← he.symm.lintegral_comp_emb e.symm.measurableEmbedding]
  rw [show (volume : Measure (ℝ × (Fin 2 → ℝ))) = volume.prod volume from rfl]
  refine (lintegral_prod_le _).trans ?_
  have key : ∀ x, ∫⁻ v : Fin 2 → ℝ, (Set.pi univ fun _ ↦ I).indicator f (e.symm (x, v)) ≤
      I.indicator φ x * (ENNReal.ofReal (R - -R) * B) := by
    intro x
    rw [← he2.symm.lintegral_comp_emb e2.symm.measurableEmbedding]
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
    refine (lintegral_prod_le _).trans ?_
    by_cases hx : x ∈ I
    · have hpt : ∀ a b, (Set.pi univ fun _ ↦ I).indicator f (e.symm (x, e2.symm (a, b))) ≤
          I.indicator (fun _ ↦ φ x * I.indicator (ψ x a) b) a := by
        intro a b
        by_cases hm : e.symm (x, e2.symm (a, b)) ∈ Set.pi univ fun _ ↦ I
        · rw [indicator_of_mem hm]
          have ha : a ∈ I := by simpa [(hev x a b).2.1] using hm 1 (mem_univ _)
          have hb : b ∈ I := by simpa [(hev x a b).2.2] using hm 2 (mem_univ _)
          rw [indicator_of_mem ha, indicator_of_mem hb]
          have := hf _ hm
          rwa [(hev x a b).1, (hev x a b).2.1, (hev x a b).2.2] at this
        · rw [indicator_of_notMem hm]; exact zero_le
      have hin : ∀ a, ∫⁻ b, I.indicator (fun _ ↦ φ x * I.indicator (ψ x a) b) a ≤
          I.indicator (fun _ ↦ φ x * B) a := by
        intro a
        by_cases ha : a ∈ I
        · simp only [indicator_of_mem ha]
          rw [lintegral_const_mul _ ((hψm x a).indicator measurableSet_Icc),
            lintegral_indicator measurableSet_Icc]
          gcongr
          exact hψ x hx a ha
        · simp [indicator_of_notMem ha]
      calc ∫⁻ a, ∫⁻ b, (Set.pi univ fun _ ↦ I).indicator f (e.symm (x, e2.symm (a, b)))
          ≤ ∫⁻ a, I.indicator (fun _ ↦ φ x * B) a :=
            lintegral_mono fun a ↦ (lintegral_mono fun b ↦ hpt a b).trans (hin a)
        _ = I.indicator φ x * (ENNReal.ofReal (R - -R) * B) := by
            rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
              indicator_of_mem hx]; ring
    · rw [indicator_of_notMem hx, zero_mul]
      have h0 : ∀ a b, (Set.pi univ fun _ ↦ I).indicator f (e.symm (x, e2.symm (a, b))) = 0 := by
        intro a b
        refine indicator_of_notMem (fun hm ↦ hx ?_) _
        simpa [(hev x a b).1] using hm 0 (mem_univ _)
      refine (lintegral_mono fun a ↦ (lintegral_mono fun b ↦ (h0 a b).le)).trans ?_
      simp
  calc ∫⁻ x, ∫⁻ v, (Set.pi univ fun _ ↦ I).indicator f (e.symm (x, v))
      ≤ ∫⁻ x, I.indicator φ x * (ENNReal.ofReal (R - -R) * B) := lintegral_mono key
    _ = (∫⁻ x in I, φ x) * (ENNReal.ofReal (R - -R) * B) := by
        rw [lintegral_mul_const _ (hφm.indicator measurableSet_Icc),
          lintegral_indicator measurableSet_Icc]
    _ ≤ _ := by gcongr

/-- If `x, y ≤ n` then `n⁻¹ ≤ x^{-α} y^{-(1-α)}`. -/
theorem ofReal_inv_le_rpow_mul_rpow {n x y α : ℝ} (hx : 0 ≤ x) (hxn : x ≤ n)
    (hyn : y ≤ n) (hα0 : 0 < α) (hα1 : α < 1) :
    (ENNReal.ofReal n)⁻¹ ≤ ENNReal.ofReal x ^ (-α) * ENNReal.ofReal y ^ (-(1 - α)) := by
  rcases eq_or_lt_of_le (hx.trans hxn) with hn | hn
  · have hx0 : x = 0 := le_antisymm (hn ▸ hxn) hx
    rw [hx0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith), ENNReal.top_mul]
    · exact le_top
    · rw [ENNReal.rpow_neg]; simp [hα1.le]
  have hxt : ENNReal.ofReal x ^ α ≠ ⊤ := by simp [hα0.le]
  have hyt : ENNReal.ofReal y ^ (1 - α) ≠ ⊤ := by simp [hα1.le]
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ← ENNReal.mul_inv (Or.inr hyt) (Or.inl hxt)]
  refine ENNReal.inv_le_inv.mpr ?_
  have hn0 : ENNReal.ofReal n ≠ 0 := by simpa using hn
  calc ENNReal.ofReal x ^ α * ENNReal.ofReal y ^ (1 - α)
      ≤ ENNReal.ofReal n ^ α * ENNReal.ofReal n ^ (1 - α) := by
        gcongr
    _ = ENNReal.ofReal n := by
        rw [← ENNReal.rpow_add _ _ hn0 ENNReal.ofReal_ne_top]; simp

/-- `|(t-1)² - D| ≥ min(|t - (1-√D)|, |t - (1+√D)|)²`. -/
theorem abs_quad_ge_min_sq (D t : ℝ) :
    min |t - (1 - √D)| |t - (1 + √D)| ^ 2 ≤ |(t - 1) ^ 2 - D| := by
  rcases le_or_gt 0 D with hD | hD
  · have hs := Real.sq_sqrt hD
    have hfac : (t - 1) ^ 2 - D = (t - (1 - √D)) * (t - (1 + √D)) := by nlinarith
    rw [hfac, abs_mul, sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min (abs_nonneg _) (abs_nonneg _))
      (abs_nonneg _)
  · rw [Real.sqrt_eq_zero'.mpr hD.le]
    simp only [sub_zero, add_zero, min_self, sq_abs]
    rw [abs_of_pos (by nlinarith)]; linarith

/-- The `τ = 1` symbol in coordinates (`y 0 = ⟨e₁,k⟩`, `y 2 = ⟨e₂,k⟩`). -/
noncomputable def symStd (y : Fin 3 → ℝ) : ℂ :=
  ((-(y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) + 2 * y 2 : ℝ) : ℂ) + ((2 * y 0 : ℝ) : ℂ) * Complex.I

theorem norm_symStd_ge (y : Fin 3 → ℝ) :
    |(y 2 - 1) ^ 2 - (1 - y 0 ^ 2 - y 1 ^ 2)| ≤ ‖symStd y‖ ∧ |y 0| ≤ ‖symStd y‖ := by
  have h : ‖symStd y‖ ^ 2 = (-(y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) + 2 * y 2) ^ 2 + (2 * y 0) ^ 2 := by
    rw [symStd, Complex.sq_norm, Complex.normSq_add_mul_I]
  constructor
  · refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
    rw [h, sq_abs]; nlinarith [sq_nonneg (2 * y 0)]
  · refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
    rw [h, sq_abs]; nlinarith [sq_nonneg (-(y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) + 2 * y 2)]

theorem ofReal_abs_rpow_le_of_sq_le {m w : ℝ} (hm : 0 ≤ m) (h : m ^ 2 ≤ |w|) :
    ENNReal.ofReal |w| ^ (-(1 / 3 : ℝ)) ≤ ENNReal.ofReal m ^ (-(2 / 3 : ℝ)) := by
  have e : ENNReal.ofReal m ^ (-(2 / 3 : ℝ)) = ENNReal.ofReal (m ^ 2) ^ (-(1 / 3 : ℝ)) := by
    rw [ENNReal.ofReal_pow hm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rw [e, ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) (by norm_num))

/-- Medium box: `∫_{[-8,8]³} |p₁|⁻¹ ≤ 12 · 16 · 36`. -/
theorem lintegral_box8_symStd_inv_le :
    ∫⁻ y in Set.pi univ (fun _ ↦ Icc (-8 : ℝ) 8), (ENNReal.ofReal ‖symStd y‖)⁻¹ ≤
      ENNReal.ofReal 6912 := by
  set c1 : ℝ → ℝ → ℝ := fun x z ↦ 1 - √(1 - x ^ 2 - z ^ 2)
  set c2 : ℝ → ℝ → ℝ := fun x z ↦ 1 + √(1 - x ^ 2 - z ^ 2)
  have hb := box_lintegral_le (R := 8) (fun y ↦ (ENNReal.ofReal ‖symStd y‖)⁻¹)
    (fun x ↦ ENNReal.ofReal |x| ^ (-(2 / 3 : ℝ)))
    (fun x z s ↦ ENNReal.ofReal |s - c1 x z| ^ (-(2 / 3 : ℝ)) +
      ENNReal.ofReal |s - c2 x z| ^ (-(2 / 3 : ℝ)))
    (A := 2 * ENNReal.ofReal (8 ^ (1 - 2 / 3 : ℝ) / (1 - 2 / 3)))
    (B := 2 * ENNReal.ofReal ((3 * 8) ^ (1 - 2 / 3 : ℝ) / (1 - 2 / 3)) +
      2 * ENNReal.ofReal ((3 * 8) ^ (1 - 2 / 3 : ℝ) / (1 - 2 / 3)))
    ?_ (by fun_prop) (lintegral_Icc_abs_rpow_neg (by norm_num) (by norm_num))
    (fun x z ↦ by fun_prop) ?_
  · refine hb.trans ?_
    have h8 : (8 : ℝ) ^ (1 - 2 / 3 : ℝ) = 2 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    have h24 : ((3 : ℝ) * 8) ^ (1 - 2 / 3 : ℝ) ≤ 3 := by
      calc ((3 : ℝ) * 8) ^ (1 - 2 / 3 : ℝ) ≤ (3 ^ (3 : ℝ)) ^ (1 - 2 / 3 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        _ = 3 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    rw [h8]
    calc 2 * ENNReal.ofReal (2 / (1 - 2 / 3)) * (ENNReal.ofReal (8 - -8) *
          (2 * ENNReal.ofReal ((3 * 8) ^ (1 - 2 / 3 : ℝ) / (1 - 2 / 3)) +
            2 * ENNReal.ofReal ((3 * 8) ^ (1 - 2 / 3 : ℝ) / (1 - 2 / 3))))
        ≤ 2 * ENNReal.ofReal (2 / (1 - 2 / 3)) * (ENNReal.ofReal (8 - -8) *
          (2 * ENNReal.ofReal (3 / (1 - 2 / 3)) + 2 * ENNReal.ofReal (3 / (1 - 2 / 3)))) := by
          gcongr
      _ = ENNReal.ofReal 6912 := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
  · intro y _
    obtain ⟨hw, h0⟩ := norm_symStd_ge y
    have h1 := ofReal_inv_le_rpow_mul_rpow (abs_nonneg (y 0))
      h0 hw (α := 2 / 3) (by norm_num) (by norm_num)
    refine h1.trans ?_
    norm_num only at h1 ⊢
    gcongr
    have hq := abs_quad_ge_min_sq (1 - y 0 ^ 2 - y 1 ^ 2) (y 2)
    refine (ofReal_abs_rpow_le_of_sq_le (le_min (abs_nonneg _) (abs_nonneg _)) hq).trans ?_
    rcases min_choice |y 2 - (1 - √(1 - y 0 ^ 2 - y 1 ^ 2))| |y 2 - (1 + √(1 - y 0 ^ 2 - y 1 ^ 2))|
      with h | h <;> rw [h]
    · exact le_self_add
    · exact le_add_self
  · intro x _ z _
    rw [lintegral_add_left (by fun_prop)]
    gcongr <;> exact lintegral_Icc_abs_sub_rpow_neg (by norm_num) (by norm_num) (by norm_num) _

/-- Small box: for `ρ ≤ 1/2`, `∫_{[-ρ,ρ]³} |p₁|⁻¹ ≤ 56 ρ²`. -/
theorem lintegral_box_small_symStd_inv_le {ρ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) :
    ∫⁻ y in Set.pi univ (fun _ ↦ Icc (-ρ) ρ), (ENNReal.ofReal ‖symStd y‖)⁻¹ ≤
      ENNReal.ofReal (56 * ρ ^ 2) := by
  set c1 : ℝ → ℝ → ℝ := fun x z ↦ 1 - √(1 - x ^ 2 - z ^ 2)
  have hb := box_lintegral_le (R := ρ) (fun y ↦ (ENNReal.ofReal ‖symStd y‖)⁻¹)
    (fun x ↦ ENNReal.ofReal |x| ^ (-(1 / 2 : ℝ)))
    (fun x z s ↦ ENNReal.ofReal |s - c1 x z| ^ (-(1 - 1 / 2 : ℝ)))
    (A := 2 * ENNReal.ofReal (ρ ^ (1 - 1 / 2 : ℝ) / (1 - 1 / 2)))
    (B := 2 * ENNReal.ofReal ((3 * ρ) ^ (1 - (1 - 1 / 2) : ℝ) / (1 - (1 - 1 / 2))))
    ?_ (by fun_prop) (lintegral_Icc_abs_rpow_neg (by norm_num) hρ) (fun x z ↦ by fun_prop)
    (fun x _ z _ ↦ lintegral_Icc_abs_sub_rpow_neg (by norm_num) (by norm_num) hρ _)
  · refine hb.trans ?_
    have e1 : ρ ^ (1 - 1 / 2 : ℝ) = √ρ := by rw [Real.sqrt_eq_rpow]; norm_num
    have e2 : (3 * ρ) ^ (1 - (1 - 1 / 2) : ℝ) = √3 * √ρ := by
      rw [← Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow]; norm_num
    have hρ0 := hρ.le
    rw [e1, e2, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (by positivity)]
    · refine ENNReal.ofReal_le_ofReal ?_
      have hs := Real.sq_sqrt hρ.le
      have h3 : √3 ≤ 7 / 4 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hsp : 0 ≤ √ρ := Real.sqrt_nonneg _
      norm_num
      nlinarith [mul_nonneg (mul_nonneg hsp hsp) hρ.le]
  · intro y hy
    have hyi : ∀ i, |y i| ≤ 1 / 2 := fun i ↦ (abs_le.mpr (hy i (mem_univ _))).trans hρ2
    obtain ⟨hw, h0⟩ := norm_symStd_ge y
    set D := 1 - y 0 ^ 2 - y 1 ^ 2
    have hD : 1 / 4 ≤ D := by
      have a0 := sq_le_sq' (abs_le.mp (hyi 0)).1 (abs_le.mp (hyi 0)).2
      have a1 := sq_le_sq' (abs_le.mp (hyi 1)).1 (abs_le.mp (hyi 1)).2
      simp only [D]; nlinarith
    have hsD : 1 / 2 ≤ √D := Real.le_sqrt_of_sq_le (by linarith)
    have hsq := Real.sq_sqrt (show 0 ≤ D by linarith)
    have hc : |y 2 - c1 (y 0) (y 1)| ≤ |(y 2 - 1) ^ 2 - D| := by
      have hfac : (y 2 - 1) ^ 2 - D = (y 2 - (1 - √D)) * (y 2 - (1 + √D)) := by nlinarith
      have hy2 := (abs_le.mp (hyi 2)).2
      have hge : 1 ≤ |y 2 - (1 + √D)| := by
        rw [abs_of_neg (by linarith)]; linarith
      rw [hfac, abs_mul]
      exact le_mul_of_one_le_right (abs_nonneg _) hge
    exact ofReal_inv_le_rpow_mul_rpow (abs_nonneg _) h0 (hc.trans hw) (by norm_num) (by norm_num)

theorem HabFrame.exists_basis (F : HabFrame) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ R3, b 0 = F.e1 ∧ b 2 = F.e2 := by
  set v : Fin 3 → R3 := ![F.e1, F.e1, F.e2]
  have hv : Orthonormal ℝ (({0, 2} : Set (Fin 3)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [Set.domRestrict, v, F.norm_e1, F.norm_e2, F.inner_e1_e2,
        real_inner_comm F.e1 F.e2]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 0 (by simp), hb 2 (by simp)⟩


/-- Coordinates of `k` in an orthonormal basis, as a plain function `Fin 3 → ℝ`. -/
noncomputable def coordEquiv (b : OrthonormalBasis (Fin 3) ℝ R3) : R3 ≃ᵐ (Fin 3 → ℝ) :=
  b.measurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm

theorem coordEquiv_apply (b : OrthonormalBasis (Fin 3) ℝ R3) (k : R3) (i : Fin 3) :
    coordEquiv b k i = inner ℝ (b i) k := by
  simp [coordEquiv, OrthonormalBasis.measurableEquiv, b.repr_apply_apply]

theorem measurePreserving_coordEquiv (b : OrthonormalBasis (Fin 3) ℝ R3) :
    MeasurePreserving (coordEquiv b) :=
  b.measurePreserving_measurableEquiv.trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))

theorem norm_sq_eq_coord (b : OrthonormalBasis (Fin 3) ℝ R3) (k : R3) :
    ‖k‖ ^ 2 = coordEquiv b k 0 ^ 2 + coordEquiv b k 1 ^ 2 + coordEquiv b k 2 ^ 2 := by
  rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [coordEquiv_apply, b.repr_apply_apply]

theorem habSym_one_eq_symStd (F : HabFrame) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (h0 : b 0 = F.e1) (h2 : b 2 = F.e2) (k : R3) :
    habSym 1 F k = symStd (coordEquiv b k) := by
  rw [habSym, symStd, ← norm_sq_eq_coord, coordEquiv_apply, coordEquiv_apply, h0, h2]
  push_cast; ring

theorem abs_coord_le (b : OrthonormalBasis (Fin 3) ℝ R3) (k : R3) (i : Fin 3) :
    |coordEquiv b k i| ≤ ‖k‖ := by
  rw [coordEquiv_apply]
  have := abs_real_inner_le_norm (b i) k
  rwa [b.orthonormal.1 i, one_mul] at this

/-- The ball bound `∫_{‖k‖ ≤ ρ} |p₁(k)|⁻¹ dk ≤ 27648 ρ²` for `0 < ρ ≤ 8` (`τ = 1`). -/
theorem lintegral_closedBall_habSym_one_inv_le (F : HabFrame) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ8 : ρ ≤ 8) :
    ∫⁻ k in Metric.closedBall (0 : R3) ρ, (‖habSym 1 F k‖ₑ)⁻¹ ≤ ENNReal.ofReal (27648 * ρ ^ 2) := by
  obtain ⟨b, h0, h2⟩ := F.exists_basis
  have hbox : ∀ R, ρ ≤ R → ∫⁻ k in Metric.closedBall (0 : R3) ρ, (‖habSym 1 F k‖ₑ)⁻¹ ≤
      ∫⁻ y in Set.pi univ (fun _ ↦ Icc (-R) R), (ENNReal.ofReal ‖symStd y‖)⁻¹ := by
    intro R hR
    have hsub : Metric.closedBall (0 : R3) ρ ⊆
        coordEquiv b ⁻¹' Set.pi univ (fun _ ↦ Icc (-R) R) := by
      intro k hk i _
      have := (abs_coord_le b k i).trans ((mem_closedBall_zero_iff.mp hk).trans hR)
      exact abs_le.mp this
    calc ∫⁻ k in Metric.closedBall (0 : R3) ρ, (‖habSym 1 F k‖ₑ)⁻¹
        ≤ ∫⁻ k in coordEquiv b ⁻¹' Set.pi univ (fun _ ↦ Icc (-R) R),
            (ENNReal.ofReal ‖symStd (coordEquiv b k)‖)⁻¹ := by
          refine (lintegral_mono_set hsub).trans (le_of_eq ?_)
          refine setLIntegral_congr_fun (measurableSet_preimage (coordEquiv b).measurable
            (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)) fun k _ ↦ ?_
          rw [habSym_one_eq_symStd F b h0 h2, ofReal_norm]
      _ = _ := (measurePreserving_coordEquiv b).setLIntegral_comp_preimage_emb
            (coordEquiv b).measurableEmbedding (fun y ↦ (ENNReal.ofReal ‖symStd y‖)⁻¹)
            (Set.pi univ fun _ ↦ Icc (-R) R)
  rcases le_or_gt ρ (1 / 2) with hs | hs
  · exact (hbox ρ le_rfl).trans (lintegral_box_small_symStd_inv_le hρ hs |>.trans
      (ENNReal.ofReal_le_ofReal (by nlinarith)))
  · refine (hbox 8 hρ8).trans (lintegral_box8_symStd_inv_le.trans
      (ENNReal.ofReal_le_ofReal (by nlinarith)))


/-- The surface measure on `S² ⊂ ℝ³` (total mass `4π`). -/
noncomputable abbrev sph : Measure (Metric.sphere (0 : R3) 1) := (volume : Measure R3).toSphere

/-- Polar coordinates on `ℝ³`: `∫ H = ∫_{S²} ∫_0^∞ t² H(tω) dt dσ(ω)`, `σ = volume.toSphere`. -/
theorem lintegral_eq_sphere_radial (H : R3 → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ k, H k = ∫⁻ ω, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) * H (t • (ω : R3))) ∂sph := by
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure R3)
  rw [finrank_euclideanSpace_fin] at hmp
  have hc : MeasurableSet ({0}ᶜ : Set R3) := (measurableSet_singleton 0).compl
  calc ∫⁻ k, H k = ∫⁻ k in ({0}ᶜ : Set R3), H k := by
        rw [restrict_compl_singleton]
    _ = ∫⁻ x : ({0}ᶜ : Set R3), H x ∂((volume : Measure R3).comap (↑)) :=
        (lintegral_subtype_comap hc _).symm
    _ = ∫⁻ p, H ((homeomorphUnitSphereProd R3).symm p)
          ∂((volume : Measure R3).toSphere.prod (Measure.volumeIoiPow 2)) := by
        rw [← hmp.lintegral_comp_emb (homeomorphUnitSphereProd R3).measurableEmbedding]
        simp
    _ = ∫⁻ ω, (∫⁻ t, H ((t : ℝ) • (ω : R3)) ∂(Measure.volumeIoiPow 2)) ∂sph := by
        rw [lintegral_prod]
        · rfl
        · exact (hH.comp (by fun_prop)).aemeasurable
    _ = _ := by
        refine lintegral_congr fun ω ↦ ?_
        rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _
          (f := fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal ((r : ℝ) ^ 2)) (by fun_prop)
          (g := fun t : Ioi (0 : ℝ) ↦ H ((t : ℝ) • (ω : R3))) (hH.comp (by fun_prop))]
        exact lintegral_subtype_comap measurableSet_Ioi
          (fun t : ℝ ↦ ENNReal.ofReal (t ^ 2) * H (t • (ω : R3)))


theorem habSym_smul (τ : ℝ) (F : HabFrame) (k : R3) :
    habSym τ F (τ • k) = ((τ ^ 2 : ℝ) : ℂ) * habSym 1 F k := by
  rw [habSym, habSym, norm_smul, inner_smul_right, inner_smul_right, Real.norm_eq_abs, mul_pow,
    sq_abs]
  push_cast; ring

/-- The substitution `t = r/τ`: `∫_M^{2M} τ⁻² g(r/τ) dτ = r⁻¹ ∫_{r/2M}^{r/M} g`. -/
theorem lintegral_Icc_inv_sq_comp_div {M r : ℝ} (hM : 0 < M) (hr : 0 < r) (g : ℝ → ℝ≥0∞) :
    ∫⁻ τ in Icc M (2 * M), (ENNReal.ofReal (τ ^ 2))⁻¹ * g (r / τ) =
      (ENNReal.ofReal r)⁻¹ * ∫⁻ t in Icc (r / (2 * M)) (r / M), g t := by
  have himg : (fun τ ↦ r / τ) '' Icc M (2 * M) = Icc (r / (2 * M)) (r / M) := by
    ext t; constructor
    · rintro ⟨τ, ⟨h1, h2⟩, rfl⟩
      have hτ : 0 < τ := hM.trans_le h1
      exact ⟨div_le_div_of_nonneg_left hr.le hτ h2, div_le_div_of_nonneg_left hr.le hM h1⟩
    · rintro ⟨h1, h2⟩
      have ht : 0 < t := lt_of_lt_of_le (by positivity) h1
      refine ⟨r / t, ⟨?_, ?_⟩, by field_simp⟩
      · rw [le_div_iff₀ ht]; rw [le_div_iff₀ hM] at h2; linarith
      · rw [div_le_iff₀ ht]; rw [div_le_iff₀ (by positivity)] at h1; linarith
  have hderiv : ∀ τ ∈ Icc M (2 * M),
      HasDerivWithinAt (fun τ ↦ r / τ) (r * -(τ ^ 2)⁻¹) (Icc M (2 * M)) τ := by
    intro τ hτ
    have hτ0 : τ ≠ 0 := (hM.trans_le hτ.1).ne'
    have := ((hasDerivAt_inv hτ0).const_mul r).hasDerivWithinAt (s := Icc M (2 * M))
    simpa [div_eq_mul_inv] using this
  have hinj : InjOn (fun τ ↦ r / τ) (Icc M (2 * M)) := by
    intro a ha b hb hab
    have ha0 : 0 < a := hM.trans_le ha.1
    have hb0 : 0 < b := hM.trans_le hb.1
    simp only at hab
    field_simp at hab
    nlinarith
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc hderiv hinj g,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by simpa using hr))]
  refine setLIntegral_congr_fun measurableSet_Icc fun τ hτ ↦ ?_
  have hτ0 : 0 < τ := hM.trans_le hτ.1
  rw [show |r * -(τ ^ 2)⁻¹| = r / τ ^ 2 by
      rw [abs_mul, abs_neg, abs_of_pos hr, abs_of_pos (by positivity), div_eq_mul_inv],
    ENNReal.ofReal_div_of_pos (by positivity), ← mul_assoc]
  congr 1
  rw [ENNReal.div_eq_inv_mul, mul_comm (ENNReal.ofReal (τ ^ 2))⁻¹, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simpa using hr) ENNReal.ofReal_ne_top, one_mul]


/-- The normalized average over the sphere of radius `r`: `⨍_{S²} G(rω) dσ(ω)`. By Haberman's
normalization (20), `∫_{O(3)} f(Uθ) dμ(U) = ⨍_{S²} f`, this is the rotation average. -/
noncomputable def sphAvg (G : R3 → ℝ≥0∞) (r : ℝ) : ℝ≥0∞ :=
  (sph Set.univ)⁻¹ * ∫⁻ ω, G (r • (ω : R3)) ∂sph

theorem sph_univ : sph Set.univ = ENNReal.ofReal (4 * π) := by
  rw [sph, Measure.toSphere_apply_univ, finrank_euclideanSpace_fin,
    EuclideanSpace.volume_ball_fin_three]
  rw [ENNReal.ofReal_one, one_pow, one_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; push_cast; ring

theorem measurable_habSym_inv (F : HabFrame) :
    Measurable fun p : ℝ × R3 ↦ (‖habSym p.1 F p.2‖ₑ)⁻¹ := by
  have : Continuous fun p : ℝ × R3 ↦ habSym p.1 F p.2 := by unfold habSym; fun_prop
  exact this.measurable.eNorm.inv


theorem enorm_habSym_inv_smul {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (k : R3) :
    (‖habSym τ F (τ • k)‖ₑ)⁻¹ = (ENNReal.ofReal (τ ^ 2))⁻¹ * (‖habSym 1 F k‖ₑ)⁻¹ := by
  rw [habSym_smul, eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  exact ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
    (Or.inl ENNReal.ofReal_ne_top)

/-- **Haberman's Lemma 5.2, low frequencies (pointwise kernel).** For `0 < r ≤ 8M`,
`M⁻¹ ∫_M^{2M} ⨍_{S²} |p_{ζ(τ)}(rω)|⁻¹ dσ(ω) dτ ≤ 27648 / (π M r)`, for every frame. -/
theorem avg_sphAvg_habSym_inv_le_low (F : HabFrame) {M r : ℝ} (hM : 0 < M) (hr : 0 < r)
    (hr8 : r ≤ 8 * M) :
    (ENNReal.ofReal M)⁻¹ * ∫⁻ τ in Icc M (2 * M), sphAvg (fun k ↦ (‖habSym τ F k‖ₑ)⁻¹) r ≤
      ENNReal.ofReal (27648 / (π * M * r)) := by
  set a := r / (2 * M) with ha_def
  have ha : 0 < a := by positivity
  have h2a : r / M = 2 * a := by rw [ha_def]; field_simp
  have h2a8 : 2 * a ≤ 8 := by rw [← h2a, div_le_iff₀ hM]; linarith
  set g : Metric.sphere (0 : R3) 1 → ℝ → ℝ≥0∞ := fun ω t ↦ (‖habSym 1 F (t • (ω : R3))‖ₑ)⁻¹
  set H : R3 → ℝ≥0∞ := (Metric.closedBall (0 : R3) (2 * a)).indicator
    fun k ↦ (‖habSym 1 F k‖ₑ)⁻¹
  have hHm : Measurable H := ((measurable_habSym_inv F).comp
    (measurable_const.prodMk measurable_id)).indicator Metric.isClosed_closedBall.measurableSet
  have hσ0 : sph Set.univ ≠ 0 := by rw [sph_univ]; simp [Real.pi_pos]
  -- Step A: swap `τ` and `ω`
  have hA : ∫⁻ τ in Icc M (2 * M), sphAvg (fun k ↦ (‖habSym τ F k‖ₑ)⁻¹) r =
      (sph Set.univ)⁻¹ * ∫⁻ ω, (∫⁻ τ in Icc M (2 * M), (‖habSym τ F (r • (ω : R3))‖ₑ)⁻¹) ∂sph := by
    have hmeas : AEMeasurable (Function.uncurry fun (τ : ℝ) (ω : Metric.sphere (0 : R3) 1) ↦
        (‖habSym τ F (r • (ω : R3))‖ₑ)⁻¹) ((volume.restrict (Icc M (2 * M))).prod sph) := by
      have hc : Measurable fun p : ℝ × Metric.sphere (0 : R3) 1 ↦ (p.1, r • (p.2 : R3)) := by
        fun_prop
      exact ((measurable_habSym_inv F).comp hc).aemeasurable
    simp only [sphAvg]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hσ0), lintegral_lintegral_swap hmeas]
  -- Step B: substitution `t = r/τ`
  have hB : ∀ ω : Metric.sphere (0 : R3) 1,
      ∫⁻ τ in Icc M (2 * M), (‖habSym τ F (r • (ω : R3))‖ₑ)⁻¹ =
        (ENNReal.ofReal r)⁻¹ * ∫⁻ t in Icc a (2 * a), g ω t := by
    intro ω
    rw [← h2a, ← lintegral_Icc_inv_sq_comp_div hM hr (g ω)]
    refine setLIntegral_congr_fun measurableSet_Icc fun τ hτ ↦ ?_
    have hτ0 : 0 < τ := hM.trans_le hτ.1
    have : r • (ω : R3) = τ • ((r / τ) • (ω : R3)) := by
      rw [smul_smul, mul_div_cancel₀ _ hτ0.ne']
    rw [this, enorm_habSym_inv_smul hτ0]
  -- Step C: insert `t²/a²` and pass to the ball
  have hC : ∀ ω : Metric.sphere (0 : R3) 1, ∫⁻ t in Icc a (2 * a), g ω t ≤
      (ENNReal.ofReal (a ^ 2))⁻¹ *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) * H (t • (ω : R3)) := by
    intro ω
    have hne : (ENNReal.ofReal (a ^ 2))⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rw [← lintegral_const_mul' _ _ hne]
    refine le_trans ?_ (lintegral_mono_set
      (show Icc a (2 * a) ⊆ Ioi 0 from fun t ht ↦ mem_Ioi.mpr (ha.trans_le ht.1)))
    refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ha.le.trans ht.1
    have hmem : t • (ω : R3) ∈ Metric.closedBall (0 : R3) (2 * a) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0,
        norm_eq_of_mem_sphere ω, mul_one]; exact ht.2
    simp only [H, indicator_of_mem hmem, g]
    rw [← mul_assoc]
    refine le_mul_of_one_le_left zero_le ?_
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.one_le_ofReal.mpr ?_
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_left₀ ha.le ht.1 2
  -- Step D: polar coordinates and the ball bound
  have hD : ∫⁻ ω, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) * H (t • (ω : R3))) ∂sph ≤
      ENNReal.ofReal (27648 * (2 * a) ^ 2) := by
    rw [← lintegral_eq_sphere_radial H hHm, lintegral_indicator
      Metric.isClosed_closedBall.measurableSet]
    exact lintegral_closedBall_habSym_one_inv_le F (by positivity) h2a8
  -- combine
  have hr' : (ENNReal.ofReal r)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by simpa using hr)
  have ha' : (ENNReal.ofReal (a ^ 2))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  calc (ENNReal.ofReal M)⁻¹ * ∫⁻ τ in Icc M (2 * M), sphAvg (fun k ↦ (‖habSym τ F k‖ₑ)⁻¹) r
      = (ENNReal.ofReal M)⁻¹ * ((sph Set.univ)⁻¹ *
          ∫⁻ ω, (ENNReal.ofReal r)⁻¹ * (∫⁻ t in Icc a (2 * a), g ω t) ∂sph) := by
        rw [hA]; simp only [hB]
    _ ≤ (ENNReal.ofReal M)⁻¹ * ((sph Set.univ)⁻¹ * ((ENNReal.ofReal r)⁻¹ *
          ((ENNReal.ofReal (a ^ 2))⁻¹ * ENNReal.ofReal (27648 * (2 * a) ^ 2)))) := by
        gcongr
        rw [lintegral_const_mul' _ _ hr']
        gcongr
        calc ∫⁻ ω, (∫⁻ t in Icc a (2 * a), g ω t) ∂sph
            ≤ ∫⁻ ω, (ENNReal.ofReal (a ^ 2))⁻¹ *
                (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) * H (t • (ω : R3))) ∂sph :=
              lintegral_mono hC
          _ ≤ _ := by rw [lintegral_const_mul' _ _ ha']; gcongr
    _ = ENNReal.ofReal (27648 / (π * M * r)) := by
        rw [sph_univ, ← ENNReal.ofReal_inv_of_pos hM, ← ENNReal.ofReal_inv_of_pos (by positivity),
          ← ENNReal.ofReal_inv_of_pos hr, ← ENNReal.ofReal_inv_of_pos (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [ha_def]; field_simp; ring


/-- Lemma 5.2 kernel, high frequencies: for `8M ≤ r`,
`M⁻¹ ∫_M^{2M} ⨍_{S²} |p_{ζ(τ)}(rω)|⁻¹ dσ dτ ≤ 2 r⁻²`. -/
theorem avg_sphAvg_habSym_inv_le_high (F : HabFrame) {M r : ℝ} (hM : 0 < M) (hr : 8 * M ≤ r) :
    (ENNReal.ofReal M)⁻¹ * ∫⁻ τ in Icc M (2 * M), sphAvg (fun k ↦ (‖habSym τ F k‖ₑ)⁻¹) r ≤
      2 * (ENNReal.ofReal r ^ 2)⁻¹ := by
  have hr0 : 0 ≤ r := by linarith
  have hσ0 : sph Set.univ ≠ 0 := by rw [sph_univ]; simp [Real.pi_pos]
  have hσt : sph Set.univ ≠ ⊤ := by rw [sph_univ]; exact ENNReal.ofReal_ne_top
  have hpt : ∀ τ ∈ Icc M (2 * M), sphAvg (fun k ↦ (‖habSym τ F k‖ₑ)⁻¹) r ≤
      2 * (ENNReal.ofReal r ^ 2)⁻¹ := by
    intro τ hτ
    have hτ0 : 0 < τ := hM.trans_le hτ.1
    have hω : ∀ ω : Metric.sphere (0 : R3) 1, (‖habSym τ F (r • (ω : R3))‖ₑ)⁻¹ ≤
        2 * (ENNReal.ofReal r ^ 2)⁻¹ := by
      intro ω
      have hn : ‖r • (ω : R3)‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0, norm_eq_of_mem_sphere ω, mul_one]
      have := enorm_habSym_inv_le hτ0 F (k := r • (ω : R3)) (by rw [hn]; linarith [hτ.2])
      have h2 : ‖r • (ω : R3)‖ₑ = ENNReal.ofReal r := by rw [← ofReal_norm, hn]
      rwa [h2] at this
    calc sphAvg (fun k ↦ (‖habSym τ F k‖ₑ)⁻¹) r
        ≤ (sph Set.univ)⁻¹ * ∫⁻ _, 2 * (ENNReal.ofReal r ^ 2)⁻¹ ∂sph :=
          mul_le_mul' le_rfl (lintegral_mono hω)
      _ = 2 * (ENNReal.ofReal r ^ 2)⁻¹ := by
          rw [lintegral_const, mul_comm _ (sph Set.univ), ← mul_assoc,
            ENNReal.inv_mul_cancel hσ0 hσt, one_mul]
  calc (ENNReal.ofReal M)⁻¹ * ∫⁻ τ in Icc M (2 * M), sphAvg (fun k ↦ (‖habSym τ F k‖ₑ)⁻¹) r
      ≤ (ENNReal.ofReal M)⁻¹ * ∫⁻ _ in Icc M (2 * M), 2 * (ENNReal.ofReal r ^ 2)⁻¹ :=
        mul_le_mul' le_rfl (setLIntegral_mono measurable_const hpt)
    _ = 2 * (ENNReal.ofReal r ^ 2)⁻¹ := by
        rw [setLIntegral_const, Real.volume_Icc, show 2 * M - M = M by ring, mul_comm _
          (ENNReal.ofReal M), ← mul_assoc, ENNReal.inv_mul_cancel (by simpa using hM)
          ENNReal.ofReal_ne_top, one_mul]

/-- The low-frequency set `{ξ | ‖2πξ‖ < c}`. -/
def lowSet (c : ℝ) : Set R3 := {ξ | ‖freq ξ‖ < c}

/-- `‖P_{<c} g‖²_{Ḣ^{-1/2}}` on the Fourier side: `∫_{‖2πξ‖ < c} ‖2πξ‖⁻¹ |ĝ|²`. -/
noncomputable def hdotNegHalfLow (c : ℝ) (g : R3 → ℂ) : ℝ≥0∞ :=
  ∫⁻ ξ in lowSet c, (‖freq ξ‖ₑ)⁻¹ * ‖g ξ‖ₑ ^ 2

/-- Haberman's averaged `‖f‖²_{Ẋ^{-1/2}_ζ}` (Fourier side), averaged over `τ ∈ [M, 2M]` and over
rotations `U ∈ O(3)`, the latter written as the normalized sphere average of `|p_ζ|⁻¹`
(Haberman's (20)). -/
noncomputable def habXdotAvg (M : ℝ) (F : HabFrame) (g : R3 → ℂ) : ℝ≥0∞ :=
  (ENNReal.ofReal M)⁻¹ * ∫⁻ τ in Icc M (2 * M),
    ∫⁻ ξ, sphAvg (fun k ↦ (‖habSym τ F k‖ₑ)⁻¹) ‖freq ξ‖ * ‖g ξ‖ₑ ^ 2

theorem measurable_sphAvg_habSym (F : HabFrame) :
    Measurable fun p : ℝ × ℝ ↦ sphAvg (fun k ↦ (‖habSym p.1 F k‖ₑ)⁻¹) p.2 := by
  simp only [sphAvg]
  refine Measurable.const_mul ?_ _
  have hc : Measurable fun q : (ℝ × ℝ) × Metric.sphere (0 : R3) 1 ↦
      (q.1.1, q.1.2 • (q.2 : R3)) := by fun_prop
  exact ((measurable_habSym_inv F).comp hc).lintegral_prod_right'

/-- **Haberman's Lemma 5.2** (`n = 3`, Fourier side, explicit constants): for `M > 0` and every
`g`, `M⁻¹ ∫_M^{2M} ∫_{O(3)} ‖g‖²_{Ẋ^{-1/2}_{ζ(τ,U)}} dU dτ ≤
27648/(πM) ‖P_{<8M} g‖²_{Ḣ^{-1/2}} + 2 ‖P_{≥8M} g‖²_{Ḣ^{-1}}`. -/
theorem habermanLemma52 {M : ℝ} (hM : 0 < M) (F : HabFrame) {g : R3 → ℂ}
    (hg : Measurable g) :
    habXdotAvg M F g ≤ ENNReal.ofReal (27648 / (π * M)) * hdotNegHalfLow (8 * M) g +
      2 * hdotNegOneHigh (8 * M) g := by
  set c := ENNReal.ofReal (27648 / (π * M))
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hfm : Measurable fun ξ : R3 ↦ ‖freq ξ‖ := by unfold freq; fun_prop
  have hlow : MeasurableSet (lowSet (8 * M)) := measurableSet_lt hfm measurable_const
  have hhigh : MeasurableSet (highSet (8 * M)) := measurableSet_le measurable_const hfm
  have hK := measurable_sphAvg_habSym F
  have hmeas : AEMeasurable (Function.uncurry fun (τ : ℝ) (ξ : R3) ↦
      sphAvg (fun k ↦ (‖habSym τ F k‖ₑ)⁻¹) ‖freq ξ‖ * ‖g ξ‖ₑ ^ 2)
      ((volume.restrict (Icc M (2 * M))).prod volume) := by
    have h1 : Measurable fun p : ℝ × R3 ↦ (p.1, ‖freq p.2‖) := by unfold freq; fun_prop
    exact ((hK.comp h1).mul ((hg.comp measurable_snd).eNorm.pow_const 2)).aemeasurable
  -- pointwise kernel bound
  have hpt : ∀ ξ : R3, (ENNReal.ofReal M)⁻¹ * ∫⁻ τ in Icc M (2 * M),
      sphAvg (fun k ↦ (‖habSym τ F k‖ₑ)⁻¹) ‖freq ξ‖ * ‖g ξ‖ₑ ^ 2 ≤
      c * (lowSet (8 * M)).indicator (fun ξ ↦ (‖freq ξ‖ₑ)⁻¹ * ‖g ξ‖ₑ ^ 2) ξ +
        2 * (highSet (8 * M)).indicator (fun ξ ↦ (‖freq ξ‖ₑ ^ 2)⁻¹ * ‖g ξ‖ₑ ^ 2) ξ := by
    intro ξ
    have hKm : Measurable fun τ ↦ sphAvg (fun k ↦ (‖habSym τ F k‖ₑ)⁻¹) ‖freq ξ‖ :=
      hK.comp (f := fun τ : ℝ ↦ (τ, ‖freq ξ‖)) (by fun_prop)
    rw [lintegral_mul_const _ hKm, ← mul_assoc]
    by_cases hξ : ‖freq ξ‖ < 8 * M
    · have hl : ξ ∈ lowSet (8 * M) := hξ
      have hh : ξ ∉ highSet (8 * M) := fun h ↦ (not_le.mpr hξ) h
      rw [indicator_of_mem hl, indicator_of_notMem hh, mul_zero, add_zero, ← mul_assoc]
      rcases eq_or_lt_of_le (norm_nonneg (freq ξ)) with h0 | h0
      · have htop : c * (‖freq ξ‖ₑ)⁻¹ = ⊤ := by
          rw [← ofReal_norm, ← h0, ENNReal.ofReal_zero, ENNReal.inv_zero, ENNReal.mul_top hc0]
        by_cases hgξ : ‖g ξ‖ₑ = 0
        · simp [hgξ]
        · rw [htop, ENNReal.top_mul (pow_ne_zero 2 hgξ)]; exact le_top
      · refine mul_le_mul' ?_ le_rfl
        refine (avg_sphAvg_habSym_inv_le_low F hM h0 hξ.le).trans_eq ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_inv_of_pos h0, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp
    · have hh : ξ ∈ highSet (8 * M) := le_of_not_gt hξ
      have hl : ξ ∉ lowSet (8 * M) := hξ
      rw [indicator_of_mem hh, indicator_of_notMem hl, mul_zero, zero_add, ← mul_assoc]
      refine mul_le_mul' ?_ le_rfl
      have := avg_sphAvg_habSym_inv_le_high F hM (le_of_not_gt hξ)
      rw [ofReal_norm] at this
      exact this
  calc habXdotAvg M F g
      = ∫⁻ ξ, (ENNReal.ofReal M)⁻¹ * ∫⁻ τ in Icc M (2 * M),
          sphAvg (fun k ↦ (‖habSym τ F k‖ₑ)⁻¹) ‖freq ξ‖ * ‖g ξ‖ₑ ^ 2 := by
        rw [habXdotAvg, lintegral_lintegral_swap hmeas,
          lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by simpa using hM))]
    _ ≤ ∫⁻ ξ, (c * (lowSet (8 * M)).indicator (fun ξ ↦ (‖freq ξ‖ₑ)⁻¹ * ‖g ξ‖ₑ ^ 2) ξ +
          2 * (highSet (8 * M)).indicator (fun ξ ↦ (‖freq ξ‖ₑ ^ 2)⁻¹ * ‖g ξ‖ₑ ^ 2) ξ) :=
        lintegral_mono hpt
    _ = c * hdotNegHalfLow (8 * M) g + 2 * hdotNegOneHigh (8 * M) g := by
        have hm1 : Measurable fun ξ : R3 ↦ (‖freq ξ‖ₑ)⁻¹ * ‖g ξ‖ₑ ^ 2 := by
          have : Measurable fun ξ : R3 ↦ freq ξ := by unfold freq; fun_prop
          exact this.eNorm.inv.mul (hg.eNorm.pow_const 2)
        rw [lintegral_add_left ((hm1.indicator hlow).const_mul c), lintegral_const_mul _
          (hm1.indicator hlow), lintegral_const_mul _ (by
            have : Measurable fun ξ : R3 ↦ freq ξ := by unfold freq; fun_prop
            exact (((this.eNorm.pow_const 2).inv).mul (hg.eNorm.pow_const 2)).indicator hhigh),
          lintegral_indicator hlow, lintegral_indicator hhigh, hdotNegHalfLow, hdotNegOneHigh]

end MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
