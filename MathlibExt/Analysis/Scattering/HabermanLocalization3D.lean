/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
public import MathlibExt.Analysis.Scattering.HabermanLemma52Sphere3D

/-!
# The HT13 localization lemma (Haberman's Lemma 6.1) on `ℝ³` (AH93, CGO rung 2)

B. Haberman, *Uniqueness in Calderón's problem for conductivities with unbounded gradient*,
Forum Math. Sigma **3** (2015) e2, arXiv:1410.2201, Lemma 6.1 (from Haberman–Tataru 2013,
Lemma 2.2): multiplication by a Schwartz function maps `Ẋ^{1/2}_ζ` to `X^{1/2}_ζ`, uniformly in
`τ ≥ 1` and in the frame.

## Main results

* `habermanLemma61`: for every Schwartz `φ` there is `C` with
  `‖φ u‖²_{X^{1/2}_ζ} ≤ C ‖u‖²_{Ẋ^{1/2}_ζ}` for all `τ ≥ 1`, all frames and Schwartz `u`
  (Haberman's (26)).
* `lintegral_closedBall_habSym_one_inv_le_any`: `∫_{B(c,ρ)} |p₁|⁻¹ ≤ 3·10⁸ ρ²` for `0 < ρ ≤ 1`,
  EVERY centre `c` and frame (the AH81 rung-2 bound had centre `0` only).
* `lintegral_closedBall_habSym_inv_le`: `∫_{B(c,R)} |p_τ|⁻¹ ≤ 3·10⁸ R³/τ` (`τ, R ≥ 1`), and the
  same in `ξ` units (`lintegral_closedBall_habSym_freq_inv_le`).
* `norm_habSym_add_le`: `|p(k)| + τ ≤ 6 (1 + ‖k-l‖)² (|p(l)| + τ)` for `τ ≥ 1`.
* `fourier_mul_eq_integral`: `𝓕(φu) = 𝓕φ ⋆ 𝓕u` pointwise, for Schwartz functions.
* `lintegral_kernel_dyadic`, `sq_lintegral_mul_le`: the dyadic kernel bound and a weighted
  Cauchy–Schwarz inequality.

## Route

Small cubes in the coordinates of an orthonormal basis adapted to the frame (AH81's `symStd`):
far from the plane `⟨e₁,k⟩ = 0` the bound is trivial; otherwise either the circle `Σ` crosses
the cube transversally to `e₂` (two separated roots, case A), or the cube sits near the points
of `Σ` where its tangent is `e₂` and we integrate along the third axis instead (case B, basis
reindexed by the swap `1 ↔ 2`). The `|y₀|^{-1/2} |·|^{-1/2}` splitting is AH81's.

## Status

PARTIAL for the CGO rung. Done: (26). Not yet done: the dual form (25), Lemma 6.2 (the `m_q`
bound on `Ẋ^{1/2}`), and the extension of `B`, `ℓ` to the completion for
`HabermanCGOSolutions` (via `exists_habSesq_ext`, `exists_habDual_ext`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanLocalization3D

open MeasureTheory Real Set
open scoped ENNReal

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: boxes with any centre, in coordinates -/

section Boxes

/-- The cube of half-side `ρ` centred at `a`. -/
def cube (a : Fin 3 → ℝ) (ρ : ℝ) : Set (Fin 3 → ℝ) :=
  Set.pi univ fun i ↦ Icc (a i - ρ) (a i + ρ)

theorem measurableSet_cube (a : Fin 3 → ℝ) (ρ : ℝ) : MeasurableSet (cube a ρ) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- Translating a cube to the origin. -/
theorem lintegral_cube_eq (a : Fin 3 → ℝ) (ρ : ℝ) (f : (Fin 3 → ℝ) → ℝ≥0∞) :
    ∫⁻ y in cube a ρ, f y = ∫⁻ y in Set.pi univ (fun _ ↦ Icc (-ρ) ρ), f (y + a) := by
  have hpre : (fun y ↦ y + a) ⁻¹' cube a ρ = Set.pi univ (fun _ ↦ Icc (-ρ) ρ) := by
    ext y
    simp only [cube, mem_preimage, mem_pi, mem_univ, forall_const, mem_Icc, Pi.add_apply]
    constructor
    · intro h i; exact ⟨by linarith [(h i).1], by linarith [(h i).2]⟩
    · intro h i; exact ⟨by linarith [(h i).1], by linarith [(h i).2]⟩
  rw [← hpre]
  exact ((measurePreserving_add_right (volume : Measure (Fin 3 → ℝ)) a
    ).setLIntegral_comp_preimage_emb (MeasurableEquiv.addRight a).measurableEmbedding f
      (cube a ρ)).symm

theorem volume_cube (a : Fin 3 → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (cube a ρ) = ENNReal.ofReal (8 * ρ ^ 3) := by
  have : cube a ρ = Icc (fun i ↦ a i - ρ) (fun i ↦ a i + ρ) := by
    rw [cube, ← Set.pi_univ_Icc]
  rw [this, Real.volume_Icc_pi, Fin.prod_univ_three]
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by nlinarith)]
  congr 1; ring

/-- `(t/4)^{-1/2} = 2 t^{-1/2}`. -/
theorem ofReal_div_four_rpow (t : ℝ) (ht : 0 ≤ t) :
    ENNReal.ofReal (t / 4) ^ (-(1 / 2 : ℝ)) = 2 * ENNReal.ofReal t ^ (-(1 / 2 : ℝ)) := by
  rw [div_eq_mul_inv, ENNReal.ofReal_mul ht,
    ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, mul_comm]
  congr 1
  rw [ENNReal.ofReal_rpow_of_pos (by norm_num)]
  have : ((4 : ℝ)⁻¹) ^ (-(1 / 2 : ℝ)) = 2 := by
    rw [Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num), inv_inv,
      ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [this, ENNReal.ofReal_ofNat]

/-- The one-dimensional integral `∫_{[-ρ,ρ]} |s - c|^{-1/2} ≤ 4√3 √ρ`, as an `ofReal`. -/
theorem lintegral_Icc_abs_sub_rpow_half {ρ : ℝ} (hρ : 0 < ρ) (c : ℝ) :
    ∫⁻ s in Icc (-ρ) ρ, ENNReal.ofReal |s - c| ^ (-(1 / 2 : ℝ)) ≤
      ENNReal.ofReal (4 * √3 * √ρ) := by
  refine (lintegral_Icc_abs_sub_rpow_neg (by norm_num) (by norm_num) hρ c).trans (le_of_eq ?_)
  have e2 : (3 * ρ) ^ (1 - 1 / 2 : ℝ) = √3 * √ρ := by
    rw [← Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow]; norm_num
  rw [e2, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- The general product estimate on a cube with any centre. -/
theorem cube_lintegral_le {ρ : ℝ} (hρ : 0 < ρ) (a : Fin 3 → ℝ) (f : (Fin 3 → ℝ) → ℝ≥0∞)
    (ψ : ℝ → ℝ → ℝ → ℝ≥0∞) {K : ℝ}
    (hf : ∀ y ∈ cube a ρ, f y ≤ ENNReal.ofReal |y 0| ^ (-(1 / 2 : ℝ)) * ψ (y 0) (y 1) (y 2))
    (hψm : ∀ x z, Measurable (ψ x z))
    (hψ : ∀ x z, ∫⁻ s in Icc (-ρ) ρ, ψ x z (s + a 2) ≤ ENNReal.ofReal (K * √ρ)) :
    ∫⁻ y in cube a ρ, f y ≤ ENNReal.ofReal (8 * √3 * K * ρ ^ 2) := by
  rw [lintegral_cube_eq]
  have hb := box_lintegral_le (R := ρ) (fun y ↦ f (y + a))
    (fun x ↦ ENNReal.ofReal |x - -a 0| ^ (-(1 / 2 : ℝ)))
    (fun x z s ↦ ψ (x + a 0) (z + a 1) (s + a 2))
    (A := ENNReal.ofReal (4 * √3 * √ρ)) (B := ENNReal.ofReal (K * √ρ)) ?_ (by fun_prop)
    (lintegral_Icc_abs_sub_rpow_half hρ _)
    (fun x z ↦ (hψm _ _).comp (measurable_add_const _)) (fun x _ z _ ↦ hψ _ _)
  · refine hb.trans (le_of_eq ?_)
    have hs := Real.sq_sqrt hρ.le
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show ρ - -ρ = 2 * ρ by ring]
    linear_combination (8 * √3 * K * ρ) * hs
  · intro y hy
    have hya : y + a ∈ cube a ρ := by
      intro i _
      have := hy i (mem_univ _)
      simp only [Pi.add_apply, mem_Icc] at this ⊢
      constructor <;> linarith [this.1, this.2]
    have := hf _ hya
    simpa only [Pi.add_apply, sub_neg_eq_add] using this

end Boxes

/-! ## Section 2: the small-cube bound for `|p₁|⁻¹`, any centre -/

section SmallCube

/-- The `τ = 1` symbol in the coordinates of a basis with `b 0 = e₁`, `b 1 = e₂`. -/
noncomputable def symStdB (y : Fin 3 → ℝ) : ℂ :=
  ((-(y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) + 2 * y 1 : ℝ) : ℂ) + ((2 * y 0 : ℝ) : ℂ) * Complex.I

theorem norm_sq_symStd (y : Fin 3 → ℝ) :
    ‖symStd y‖ ^ 2 = (-(y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) + 2 * y 2) ^ 2 + (2 * y 0) ^ 2 := by
  rw [symStd, Complex.sq_norm, Complex.normSq_add_mul_I]

theorem norm_sq_symStdB (y : Fin 3 → ℝ) :
    ‖symStdB y‖ ^ 2 = (-(y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) + 2 * y 1) ^ 2 + (2 * y 0) ^ 2 := by
  rw [symStdB, Complex.sq_norm, Complex.normSq_add_mul_I]

theorem le_norm_of_sq {n w : ℝ} (h : w ^ 2 ≤ n ^ 2) (hn : 0 ≤ n) : |w| ≤ n :=
  abs_le_of_sq_le_sq' h hn |> fun h' ↦ abs_le.mpr h'

theorem abs_y0_le_symStd (y : Fin 3 → ℝ) : |y 0| ≤ ‖symStd y‖ :=
  le_norm_of_sq (by rw [norm_sq_symStd]; nlinarith [sq_nonneg (-(y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) +
    2 * y 2)]) (norm_nonneg _)

theorem abs_y0_le_symStdB (y : Fin 3 → ℝ) : |y 0| ≤ ‖symStdB y‖ :=
  le_norm_of_sq (by rw [norm_sq_symStdB]; nlinarith [sq_nonneg (-(y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) +
    2 * y 1)]) (norm_nonneg _)

/-- Far from the plane `y 0 = 0`: `∫_{cube} ≤ 8 ρ²`. -/
theorem lintegral_cube_far {ρ : ℝ} (hρ : 0 < ρ) (a : Fin 3 → ℝ) (g : (Fin 3 → ℝ) → ℂ)
    (hg : ∀ y, |y 0| ≤ ‖g y‖) (ha : 2 * ρ ≤ |a 0|) :
    ∫⁻ y in cube a ρ, (ENNReal.ofReal ‖g y‖)⁻¹ ≤ ENNReal.ofReal (8 * ρ ^ 2) := by
  have hpt : ∀ y ∈ cube a ρ, (ENNReal.ofReal ‖g y‖)⁻¹ ≤ (ENNReal.ofReal ρ)⁻¹ := by
    intro y hy
    refine ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal ((?_ : ρ ≤ |y 0|).trans (hg y)))
    have h := hy 0 (mem_univ _)
    rcases le_or_gt 0 (a 0) with h0 | h0
    · rw [abs_of_nonneg h0] at ha; rw [abs_of_pos (by linarith [h.1])]; linarith [h.1]
    · rw [abs_of_neg h0] at ha; rw [abs_of_neg (by linarith [h.2])]; linarith [h.2]
  refine (setLIntegral_mono measurable_const hpt).trans ?_
  rw [setLIntegral_const, volume_cube a hρ.le, ← ENNReal.ofReal_inv_of_pos hρ,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp

/-- Case A (the circle crosses the cube transversally to `y 2`). -/
theorem lintegral_cube_symStd_A {ρ : ℝ} (hρ : 0 < ρ) (hρ20 : ρ ≤ 1 / 20) (a : Fin 3 → ℝ)
    (ha0 : |a 0| < 2 * ρ) (ha1 : |a 1| ≤ 3 / 4) :
    ∫⁻ y in cube a ρ, (ENNReal.ofReal ‖symStd y‖)⁻¹ ≤
      ENNReal.ofReal (8 * √3 * (16 * √3) * ρ ^ 2) := by
  set c1 : ℝ → ℝ → ℝ := fun x z ↦ 1 - √(1 - x ^ 2 - z ^ 2)
  set c2 : ℝ → ℝ → ℝ := fun x z ↦ 1 + √(1 - x ^ 2 - z ^ 2)
  refine cube_lintegral_le hρ a _
    (fun x z s ↦ 2 * (ENNReal.ofReal |s - c1 x z| ^ (-(1 / 2 : ℝ)) +
      ENNReal.ofReal |s - c2 x z| ^ (-(1 / 2 : ℝ)))) ?_ (fun x z ↦ by fun_prop) ?_
  · intro y hy
    have h0 := hy 0 (mem_univ _)
    have h1 := hy 1 (mem_univ _)
    have hy0 : |y 0| ≤ 3 / 20 := by
      rw [abs_le]; have := abs_lt.mp ha0; constructor <;> linarith [h0.1, h0.2]
    have hy1 : |y 1| ≤ 4 / 5 := by
      rw [abs_le]; have := abs_le.mp ha1; constructor <;> linarith [h1.1, h1.2]
    set D := 1 - y 0 ^ 2 - y 1 ^ 2
    have hD : 1 / 4 ≤ D := by
      have a0 := sq_le_sq' (abs_le.mp hy0).1 (abs_le.mp hy0).2
      have a1 := sq_le_sq' (abs_le.mp hy1).1 (abs_le.mp hy1).2
      simp only [D]; nlinarith
    have hsD : 1 / 2 ≤ √D := Real.le_sqrt_of_sq_le (by linarith)
    have hsq := Real.sq_sqrt (show 0 ≤ D by linarith)
    set m := min |y 2 - c1 (y 0) (y 1)| |y 2 - c2 (y 0) (y 1)|
    have hm0 : 0 ≤ m := le_min (abs_nonneg _) (abs_nonneg _)
    have hmw : m / 4 ≤ ‖symStd y‖ := by
      have hw := (norm_symStd_ge y).1
      refine le_trans ?_ hw
      have hfac : (y 2 - 1) ^ 2 - D = (y 2 - (1 - √D)) * (y 2 - (1 + √D)) := by nlinarith
      rw [hfac, abs_mul]
      have hmax : 1 / 2 ≤ max |y 2 - (1 - √D)| |y 2 - (1 + √D)| := by
        by_contra hc
        push Not at hc
        have e1 := (abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hc))
        have e2 := (abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hc))
        linarith [e1.1, e2.2]
      rcases le_total |y 2 - (1 - √D)| |y 2 - (1 + √D)| with hle | hle
      · have hmin : m = |y 2 - (1 - √D)| := min_eq_left hle
        rw [max_eq_right hle] at hmax
        rw [hmin]; nlinarith [abs_nonneg (y 2 - (1 - √D))]
      · have hmin : m = |y 2 - (1 + √D)| := min_eq_right hle
        rw [max_eq_left hle] at hmax
        rw [hmin]; nlinarith [abs_nonneg (y 2 - (1 + √D))]
    have hk := ofReal_inv_le_rpow_mul_rpow (abs_nonneg (y 0)) (abs_y0_le_symStd y) hmw
      (α := 1 / 2) (by norm_num) (by norm_num)
    refine hk.trans ?_
    norm_num only at hk ⊢
    gcongr
    rw [ofReal_div_four_rpow m hm0]
    gcongr
    rcases min_choice |y 2 - c1 (y 0) (y 1)| |y 2 - c2 (y 0) (y 1)| with h | h <;>
      simp only [m, h]
    · exact le_self_add
    · exact le_add_self
  · intro x z
    rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop)]
    calc 2 * ((∫⁻ s in Icc (-ρ) ρ, ENNReal.ofReal |s + a 2 - c1 x z| ^ (-(1 / 2 : ℝ))) +
          ∫⁻ s in Icc (-ρ) ρ, ENNReal.ofReal |s + a 2 - c2 x z| ^ (-(1 / 2 : ℝ)))
        ≤ 2 * (ENNReal.ofReal (4 * √3 * √ρ) + ENNReal.ofReal (4 * √3 * √ρ)) := by
          gcongr
          · simpa only [show ∀ s, s + a 2 - c1 x z = s - (c1 x z - a 2) by intro s; ring] using
              lintegral_Icc_abs_sub_rpow_half hρ (c1 x z - a 2)
          · simpa only [show ∀ s, s + a 2 - c2 x z = s - (c2 x z - a 2) by intro s; ring] using
              lintegral_Icc_abs_sub_rpow_half hρ (c2 x z - a 2)
      _ = ENNReal.ofReal (16 * √3 * √ρ) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring

theorem abs_re_le_symStdB (y : Fin 3 → ℝ) :
    |y 2 ^ 2 - (1 - y 0 ^ 2 - (y 1 - 1) ^ 2)| ≤ ‖symStdB y‖ :=
  le_norm_of_sq (by rw [norm_sq_symStdB]; nlinarith [sq_nonneg (2 * y 0)]) (norm_nonneg _)

/-- The root on the same side as `t`: if `7/10 ≤ |t|` and `t` has the sign of `σ`, then
`|t - σ√D|/4 ≤ |t² - D|`. -/
theorem abs_sub_signed_sqrt_le {t D : ℝ} (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (ht : 7 / 10 ≤ σ * t) :
    |t - σ * √D| / 4 ≤ |t ^ 2 - D| := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hs0 := Real.sqrt_nonneg D
  -- reduce to `σ = 1` by `t ↦ σ t`
  set u := σ * t with hu
  have htu : t = σ * u := by rw [hu, ← mul_assoc, ← sq, hσ2, one_mul]
  have e1 : |t - σ * √D| = |u - √D| := by
    rw [htu, ← mul_sub, abs_mul]; rcases hσ with rfl | rfl <;> simp
  have e2 : t ^ 2 - D = u ^ 2 - D := by rw [htu, mul_pow, hσ2, one_mul]
  rw [e1, e2]
  rcases le_or_gt 0 D with hD | hD
  · have hsq := Real.sq_sqrt hD
    have hfac : u ^ 2 - D = (u - √D) * (u + √D) := by nlinarith
    rw [hfac, abs_mul, abs_of_pos (by linarith : 0 < u + √D)]
    nlinarith [abs_nonneg (u - √D)]
  · rw [Real.sqrt_eq_zero'.mpr hD.le, sub_zero, abs_of_pos (by linarith),
      abs_of_pos (by nlinarith)]
    nlinarith

/-- Case B (`y 2` near `±1`: integrate along `y 2`, where the circle is transversal). -/
theorem lintegral_cube_symStdB_B {ρ : ℝ} (hρ : 0 < ρ) (hρ20 : ρ ≤ 1 / 20) (a : Fin 3 → ℝ)
    (ha2 : 3 / 4 < |a 2|) :
    ∫⁻ y in cube a ρ, (ENNReal.ofReal ‖symStdB y‖)⁻¹ ≤
      ENNReal.ofReal (8 * √3 * (8 * √3) * ρ ^ 2) := by
  set σ : ℝ := if 0 ≤ a 2 then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by simp only [σ]; split_ifs <;> simp
  have hσa : 3 / 4 < σ * a 2 := by
    simp only [σ]; split_ifs with h
    · rw [abs_of_nonneg h] at ha2; linarith
    · rw [abs_of_neg (not_le.mp h)] at ha2; linarith
  set c : ℝ → ℝ → ℝ := fun x z ↦ σ * √(1 - x ^ 2 - (z - 1) ^ 2)
  refine cube_lintegral_le hρ a _
    (fun x z s ↦ 2 * ENNReal.ofReal |s - c x z| ^ (-(1 / 2 : ℝ))) ?_ (fun x z ↦ by fun_prop) ?_
  · intro y hy
    have h2 := hy 2 (mem_univ _)
    have hy2 : 7 / 10 ≤ σ * y 2 := by
      rcases hσ with h | h <;> rw [h] at hσa ⊢ <;> linarith [h2.1, h2.2]
    have hmw : |y 2 - c (y 0) (y 1)| / 4 ≤ ‖symStdB y‖ :=
      (abs_sub_signed_sqrt_le σ hσ hy2).trans (abs_re_le_symStdB y)
    have hk := ofReal_inv_le_rpow_mul_rpow (abs_nonneg (y 0)) (abs_y0_le_symStdB y) hmw
      (α := 1 / 2) (by norm_num) (by norm_num)
    refine hk.trans ?_
    norm_num only at hk ⊢
    gcongr
    rw [ofReal_div_four_rpow _ (abs_nonneg _)]
  · intro x z
    rw [lintegral_const_mul _ (by fun_prop)]
    calc 2 * ∫⁻ s in Icc (-ρ) ρ, ENNReal.ofReal |s + a 2 - c x z| ^ (-(1 / 2 : ℝ))
        ≤ 2 * ENNReal.ofReal (4 * √3 * √ρ) := by
          gcongr
          simpa only [show ∀ s, s + a 2 - c x z = s - (c x z - a 2) by intro s; ring] using
            lintegral_Icc_abs_sub_rpow_half hρ (c x z - a 2)
      _ = ENNReal.ofReal (8 * √3 * √ρ) := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring

end SmallCube

/-! ## Section 3: the ball bound on `ℝ³`, any centre, any frame -/

section Ball

theorem closedBall_subset_cube (b : OrthonormalBasis (Fin 3) ℝ R3) (c : R3) (ρ : ℝ) :
    Metric.closedBall c ρ ⊆ coordEquiv b ⁻¹' cube (coordEquiv b c) ρ := by
  intro k hk i _
  have h := abs_coord_le b (k - c) i
  rw [coordEquiv_apply, inner_sub_right, ← coordEquiv_apply, ← coordEquiv_apply] at h
  have h' := abs_le.mp (h.trans (mem_closedBall_iff_norm.mp hk))
  exact ⟨by linarith [h'.1], by linarith [h'.2]⟩

/-- Transfer a ball integral of `|p₁|⁻¹` to a cube in the coordinates of `b`. -/
theorem lintegral_closedBall_le_cube (F : HabFrame) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (g : (Fin 3 → ℝ) → ℂ) (hg : ∀ k, habSym 1 F k = g (coordEquiv b k)) (c : R3) (ρ : ℝ) :
    ∫⁻ k in Metric.closedBall c ρ, (‖habSym 1 F k‖ₑ)⁻¹ ≤
      ∫⁻ y in cube (coordEquiv b c) ρ, (ENNReal.ofReal ‖g y‖)⁻¹ := by
  calc ∫⁻ k in Metric.closedBall c ρ, (‖habSym 1 F k‖ₑ)⁻¹
      ≤ ∫⁻ k in coordEquiv b ⁻¹' cube (coordEquiv b c) ρ,
          (ENNReal.ofReal ‖g (coordEquiv b k)‖)⁻¹ := by
        refine (lintegral_mono_set (closedBall_subset_cube b c ρ)).trans (le_of_eq ?_)
        refine setLIntegral_congr_fun (measurableSet_preimage (coordEquiv b).measurable
          (measurableSet_cube _ _)) fun k _ ↦ ?_
        rw [hg, ofReal_norm]
    _ = _ := (measurePreserving_coordEquiv b).setLIntegral_comp_preimage_emb
          (coordEquiv b).measurableEmbedding (fun y ↦ (ENNReal.ofReal ‖g y‖)⁻¹) _

theorem habSym_one_eq_symStdB (F : HabFrame) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (h0 : b 0 = F.e1) (h1 : b 1 = F.e2) (k : R3) :
    habSym 1 F k = symStdB (coordEquiv b k) := by
  rw [habSym, symStdB, ← norm_sq_eq_coord, coordEquiv_apply, coordEquiv_apply, h0, h1]
  push_cast; ring

/-- **Ball bound, small radius.** For `0 < ρ ≤ 1/20`, every centre `c` and frame,
`∫_{B(c,ρ)} |p₁|⁻¹ ≤ 384 ρ²`. -/
theorem lintegral_closedBall_habSym_one_inv_le_small (F : HabFrame) (c : R3) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ20 : ρ ≤ 1 / 20) :
    ∫⁻ k in Metric.closedBall c ρ, (‖habSym 1 F k‖ₑ)⁻¹ ≤ ENNReal.ofReal (384 * ρ ^ 2) := by
  obtain ⟨b, h0, h2⟩ := F.exists_basis
  have h3 : (8 : ℝ) * √3 * (16 * √3) = 384 := by
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num); nlinarith
  have h3' : (8 : ℝ) * √3 * (8 * √3) = 192 := by
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num); nlinarith
  set a := coordEquiv b c
  rcases le_or_gt (2 * ρ) |a 0| with hfar | hnear
  · refine (lintegral_closedBall_le_cube F b symStd (habSym_one_eq_symStd F b h0 h2) c ρ).trans
      ((lintegral_cube_far hρ a symStd abs_y0_le_symStd hfar).trans
        (ENNReal.ofReal_le_ofReal (by nlinarith)))
  rcases le_or_gt |a 1| (3 / 4) with hA | hB
  · refine (lintegral_closedBall_le_cube F b symStd (habSym_one_eq_symStd F b h0 h2) c ρ).trans
      ((lintegral_cube_symStd_A hρ hρ20 a hnear hA).trans (le_of_eq (by rw [h3])))
  · set b' := b.reindex (Equiv.swap (1 : Fin 3) 2)
    have hb' : ∀ i, b' i = b (Equiv.swap (1 : Fin 3) 2 i) := fun i ↦ by
      simp [b', OrthonormalBasis.reindex_apply]
    have h0' : b' 0 = F.e1 := by
      rw [hb', Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; exact h0
    have h1' : b' 1 = F.e2 := by rw [hb', Equiv.swap_apply_left]; exact h2
    have ha2 : coordEquiv b' c 2 = a 1 := by
      simp only [a, coordEquiv_apply, hb']; simp
    refine (lintegral_closedBall_le_cube F b' symStdB (habSym_one_eq_symStdB F b' h0' h1') c
      ρ).trans ((lintegral_cube_symStdB_B hρ hρ20 _ (by rw [ha2]; exact hB)).trans
        (ENNReal.ofReal_le_ofReal (by rw [h3']; nlinarith)))

/-- **Ball bound, every centre.** For `0 < ρ ≤ 1`, every centre `c` and frame,
`∫_{B(c,ρ)} |p₁|⁻¹ ≤ 3·10⁸ ρ²`. -/
theorem lintegral_closedBall_habSym_one_inv_le_any (F : HabFrame) (c : R3) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∫⁻ k in Metric.closedBall c ρ, (‖habSym 1 F k‖ₑ)⁻¹ ≤
      ENNReal.ofReal (300000000 * ρ ^ 2) := by
  rcases le_or_gt ρ (1 / 20) with hs | hl
  · exact (lintegral_closedBall_habSym_one_inv_le_small F c hρ hs).trans
      (ENNReal.ofReal_le_ofReal (by nlinarith))
  rcases lt_or_ge ‖c‖ 4 with hc | hc
  · have hsub : Metric.closedBall c ρ ⊆ Metric.closedBall (0 : R3) 5 := by
      intro k hk
      rw [mem_closedBall_zero_iff]
      have := norm_le_norm_add_norm_sub' k c
      have := mem_closedBall_iff_norm.mp hk
      linarith
    refine (lintegral_mono_set hsub).trans ((lintegral_closedBall_habSym_one_inv_le F
      (by norm_num) (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_))
    nlinarith
  · have hpt : ∀ k ∈ Metric.closedBall c ρ, (‖habSym 1 F k‖ₑ)⁻¹ ≤ (ENNReal.ofReal 3)⁻¹ := by
      intro k hk
      have hk3 : 3 ≤ ‖k‖ := by
        have := norm_le_norm_add_norm_sub' c k
        have := mem_closedBall_iff_norm.mp hk
        rw [norm_sub_rev] at this; linarith
      have hre := abs_re_le_norm_habSym 1 F k
      have hi : inner ℝ F.e2 k ≤ ‖k‖ := by
        have := real_inner_le_norm F.e2 k
        rwa [F.norm_e2, one_mul] at this
      have h3 : 3 ≤ ‖habSym 1 F k‖ := by
        have := neg_abs_le (-‖k‖ ^ 2 + 2 * 1 * inner ℝ F.e2 k)
        nlinarith
      rw [← ofReal_norm]
      exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal h3)
    refine (setLIntegral_mono measurable_const hpt).trans ?_
    rw [setLIntegral_const, EuclideanSpace.volume_closedBall_fin_three,
      ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_pow hρ.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hπ := Real.pi_le_four
    have : ρ ^ 3 ≤ ρ ^ 2 := by nlinarith
    nlinarith [Real.pi_pos]

/-- Large radius, `τ = 1`: `∫_{B(c,ρ)} |p₁|⁻¹ ≤ 442370 ρ³` for `ρ ≥ 1`. -/
theorem lintegral_closedBall_habSym_one_inv_le_large (F : HabFrame) (c : R3) {ρ : ℝ}
    (hρ : 1 ≤ ρ) :
    ∫⁻ k in Metric.closedBall c ρ, (‖habSym 1 F k‖ₑ)⁻¹ ≤ ENNReal.ofReal (442370 * ρ ^ 3) := by
  set B := Metric.closedBall c ρ
  set B4 := Metric.closedBall (0 : R3) 4
  have hsplit : ∫⁻ k in B, (‖habSym 1 F k‖ₑ)⁻¹ ≤
      (∫⁻ k in B4, (‖habSym 1 F k‖ₑ)⁻¹) + ∫⁻ k in B \ B4, (‖habSym 1 F k‖ₑ)⁻¹ := by
    calc ∫⁻ k in B, (‖habSym 1 F k‖ₑ)⁻¹ ≤ ∫⁻ k in B4 ∪ B \ B4, (‖habSym 1 F k‖ₑ)⁻¹ :=
          lintegral_mono_set (by intro k hk; by_cases h : k ∈ B4 <;> simp [h, hk])
      _ ≤ _ := lintegral_union_le _ _ _
  have h1 := lintegral_closedBall_habSym_one_inv_le F (ρ := 4) (by norm_num) (by norm_num)
  have hpt : ∀ k ∈ B \ B4, (‖habSym 1 F k‖ₑ)⁻¹ ≤ (ENNReal.ofReal 8)⁻¹ := by
    intro k hk
    have hk4 : 4 ≤ ‖k‖ := by
      have := hk.2; rw [Metric.mem_closedBall, dist_zero_right, not_le] at this; linarith
    have := half_norm_sq_le_norm_habSym (τ := 1) (by norm_num) F (k := k) (by linarith)
    rw [← ofReal_norm]
    exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (by nlinarith))
  have h2 : ∫⁻ k in B \ B4, (‖habSym 1 F k‖ₑ)⁻¹ ≤ ENNReal.ofReal (2 * ρ ^ 3) := by
    refine (setLIntegral_mono measurable_const hpt).trans ?_
    rw [setLIntegral_const]
    refine (mul_le_mul_right (measure_mono sdiff_subset) _).trans ?_
    rw [EuclideanSpace.volume_closedBall_fin_three, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hπ := Real.pi_le_four
    nlinarith [Real.pi_pos, pow_pos (show (0 : ℝ) < ρ by linarith) 3]
  refine hsplit.trans ((add_le_add h1 h2).trans ?_)
  rw [← ENNReal.ofReal_add (by norm_num) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 1 ≤ ρ ^ 3 := one_le_pow₀ hρ
  nlinarith

/-- Scaling `k = τ k'`: `∫_{B(c,R)} |p_τ|⁻¹ = τ ∫_{B(c/τ, R/τ)} |p₁|⁻¹`. -/
theorem lintegral_closedBall_habSym_inv_eq_scale {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (c : R3)
    (R : ℝ) :
    ∫⁻ k in Metric.closedBall c R, (‖habSym τ F k‖ₑ)⁻¹ =
      ENNReal.ofReal τ * ∫⁻ k in Metric.closedBall (τ⁻¹ • c) (R / τ), (‖habSym 1 F k‖ₑ)⁻¹ := by
  set G : R3 → ℝ≥0∞ := (Metric.closedBall c R).indicator fun k ↦ (‖habSym τ F k‖ₑ)⁻¹
  have hGm : Measurable G := by
    refine Measurable.indicator ?_ Metric.isClosed_closedBall.measurableSet
    have : Continuous fun k : R3 ↦ habSym τ F k := by unfold habSym; fun_prop
    exact this.measurable.eNorm.inv
  have hmap := Measure.map_addHaar_smul (volume : Measure R3) (r := τ) hτ.ne'
  have hsm : Measurable fun k : R3 ↦ τ • k := measurable_const_smul τ
  have hcomp : ∫⁻ k, G (τ • k) = ENNReal.ofReal |(τ ^ 3)⁻¹| * ∫⁻ k, G k := by
    rw [← lintegral_map hGm hsm, hmap, finrank_euclideanSpace_fin, lintegral_smul_measure]
    simp only [abs_inv, smul_eq_mul]
  have hpt : ∀ k, G (τ • k) = (ENNReal.ofReal (τ ^ 2))⁻¹ *
      (Metric.closedBall (τ⁻¹ • c) (R / τ)).indicator (fun k ↦ (‖habSym 1 F k‖ₑ)⁻¹) k := by
    intro k
    have hmem : τ • k ∈ Metric.closedBall c R ↔ k ∈ Metric.closedBall (τ⁻¹ • c) (R / τ) := by
      rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_eq_norm, dist_eq_norm,
        le_div_iff₀ hτ]
      have : τ • k - c = τ • (k - τ⁻¹ • c) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hτ, mul_comm]
    by_cases h : k ∈ Metric.closedBall (τ⁻¹ • c) (R / τ)
    · rw [indicator_of_mem h, show G (τ • k) = (‖habSym τ F (τ • k)‖ₑ)⁻¹ from
        indicator_of_mem (hmem.mpr h) _, enorm_habSym_inv_smul hτ]
    · rw [indicator_of_notMem h, mul_zero]
      exact indicator_of_notMem (fun h' ↦ h (hmem.mp h')) _
  have hτ3 : ENNReal.ofReal |(τ ^ 3)⁻¹| ≠ 0 := by
    rw [abs_of_pos (by positivity)]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hτ3' : ENNReal.ofReal |(τ ^ 3)⁻¹| ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet,
    ← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
  change ∫⁻ k, G k = _
  have key : ∫⁻ k, G k = (ENNReal.ofReal |(τ ^ 3)⁻¹|)⁻¹ * ∫⁻ k, G (τ • k) := by
    rw [hcomp, ← mul_assoc, ENNReal.inv_mul_cancel hτ3 hτ3', one_mul]
  rw [key]
  simp_rw [hpt]
  rw [lintegral_const_mul _ ((Measurable.indicator (by
    have : Continuous fun k : R3 ↦ habSym 1 F k := by unfold habSym; fun_prop
    exact this.measurable.eNorm.inv) Metric.isClosed_closedBall.measurableSet)), ← mul_assoc]
  congr 1
  rw [abs_of_pos (by positivity), ENNReal.ofReal_inv_of_pos (by positivity), inv_inv,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- **Ball bound for `p_τ`.** For `τ ≥ 1`, `R ≥ 1`, every centre and frame,
`∫_{B(c,R)} |p_τ|⁻¹ ≤ 3·10⁸ R³ / τ` (Haberman's `∫_{B} |p_ζ|⁻¹ ≲ 1/τ` on unit balls). -/
theorem lintegral_closedBall_habSym_inv_le {τ : ℝ} (hτ : 1 ≤ τ) (F : HabFrame) (c : R3)
    {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ k in Metric.closedBall c R, (‖habSym τ F k‖ₑ)⁻¹ ≤
      ENNReal.ofReal (300000000 * R ^ 3 / τ) := by
  have hτ0 : 0 < τ := by linarith
  rw [lintegral_closedBall_habSym_inv_eq_scale hτ0]
  set ρ := R / τ
  have hρ0 : 0 < ρ := by positivity
  have hRτ : R = ρ * τ := by simp only [ρ]; field_simp
  rcases le_or_gt ρ 1 with h1 | h1
  · refine (mul_le_mul_right (lintegral_closedBall_habSym_one_inv_le_any F _ hρ0 h1) _).trans ?_
    rw [← ENNReal.ofReal_mul hτ0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hτ0, hRτ]
    have : ρ * τ ≥ 1 := by rw [← hRτ]; exact hR
    have hτ2 : τ ^ 2 ≤ τ ^ 3 := pow_le_pow_right₀ hτ (by norm_num)
    have : ρ ^ 2 * τ ^ 2 ≤ ρ ^ 3 * τ ^ 3 := by
      rw [← mul_pow, ← mul_pow]; exact pow_le_pow_right₀ this (by norm_num)
    nlinarith [sq_nonneg (ρ * τ), mul_pos hρ0 hτ0]
  · refine (mul_le_mul_right (lintegral_closedBall_habSym_one_inv_le_large F _ h1.le) _).trans ?_
    rw [← ENNReal.ofReal_mul hτ0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hτ0, hRτ]
    have hτ2 : τ ^ 2 ≤ τ ^ 4 := pow_le_pow_right₀ hτ (by norm_num)
    have hρ3 : 0 < ρ ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hτ2 hρ3.le]

end Ball

/-! ## Section 4: symbol comparison and the Fourier transform of a product -/

section Symbol

/-- **Symbol comparison** (Haberman–Tataru): for `τ ≥ 1`,
`|p(k)| + τ ≤ 6 (1 + ‖k - l‖)² (|p(l)| + τ)`. -/
theorem norm_habSym_add_le (F : HabFrame) {τ : ℝ} (hτ : 1 ≤ τ) (k l : R3) :
    ‖habSym τ F k‖ + τ ≤ 6 * (1 + ‖k - l‖) ^ 2 * (‖habSym τ F l‖ + τ) := by
  set d := ‖k - l‖
  have hd0 : 0 ≤ d := norm_nonneg _
  have hτ0 : 0 ≤ τ := by linarith
  -- `|p(k) - p(l)| ≤ |‖k‖² - ‖l‖²| + 4τ d`
  have hdiff : ‖habSym τ F k - habSym τ F l‖ ≤ |‖k‖ ^ 2 - ‖l‖ ^ 2| + 4 * τ * d := by
    have er : ∀ a b : ℝ, ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by intro a b; simp
    have ei : ∀ a b : ℝ, ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by intro a b; simp
    have hre : (habSym τ F k - habSym τ F l).re =
        -(‖k‖ ^ 2 - ‖l‖ ^ 2) + 2 * τ * inner ℝ F.e2 (k - l) := by
      rw [habSym, habSym, Complex.sub_re, er, er, inner_sub_right]; ring
    have him : (habSym τ F k - habSym τ F l).im = 2 * τ * inner ℝ F.e1 (k - l) := by
      rw [habSym, habSym, Complex.sub_im, ei, ei, inner_sub_right]; ring
    have h1 : |inner ℝ F.e1 (k - l)| ≤ d := by
      have := abs_real_inner_le_norm F.e1 (k - l); rwa [F.norm_e1, one_mul] at this
    have h2 : |inner ℝ F.e2 (k - l)| ≤ d := by
      have := abs_real_inner_le_norm F.e2 (k - l); rwa [F.norm_e2, one_mul] at this
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [hre, him]
    have a1 := abs_add_le (-(‖k‖ ^ 2 - ‖l‖ ^ 2)) (2 * τ * inner ℝ F.e2 (k - l))
    rw [abs_neg] at a1
    have a2 : |2 * τ * inner ℝ F.e2 (k - l)| ≤ 2 * τ * d := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have a3 : |2 * τ * inner ℝ F.e1 (k - l)| ≤ 2 * τ * d := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  -- `|‖k‖² - ‖l‖²| ≤ d (2‖l‖ + d)`
  have hsq : |‖k‖ ^ 2 - ‖l‖ ^ 2| ≤ d * (2 * ‖l‖ + d) := by
    have h := abs_norm_sub_norm_le k l
    have hk : ‖k‖ ≤ ‖l‖ + d := by have := norm_le_norm_add_norm_sub' k l; linarith
    rw [show ‖k‖ ^ 2 - ‖l‖ ^ 2 = (‖k‖ - ‖l‖) * (‖k‖ + ‖l‖) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ‖k‖ + ‖l‖)]
    exact mul_le_mul h (by linarith) (by positivity) hd0
  -- `2 d ‖l‖ ≤ d² + 2|p(l)| + 8τ d`
  have hl : 2 * d * ‖l‖ ≤ d ^ 2 + 2 * ‖habSym τ F l‖ + 8 * τ * d := by
    rcases le_or_gt (4 * τ) ‖l‖ with h | h
    · have := half_norm_sq_le_norm_habSym hτ0 F h
      nlinarith [sq_nonneg (d - ‖l‖)]
    · nlinarith [mul_le_mul_of_nonneg_left h.le hd0, norm_nonneg (habSym τ F l), sq_nonneg d]
  have htri := norm_le_norm_add_norm_sub' (habSym τ F k) (habSym τ F l)
  have hP0 := norm_nonneg (habSym τ F l)
  nlinarith [mul_nonneg hd0 hd0, mul_nonneg (mul_nonneg hd0 hd0) (by linarith : 0 ≤ τ - 1),
    mul_nonneg hd0 hP0, mul_nonneg (mul_nonneg hd0 hd0) hP0]

theorem norm_freq_sub (ξ η : R3) : ‖freq ξ - freq η‖ = 2 * π * ‖ξ - η‖ := by
  rw [freq, freq, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- The symbol comparison in `ξ` units. -/
theorem habW_le (F : HabFrame) {τ : ℝ} (hτ : 1 ≤ τ) (ξ η : R3) :
    ‖habSym τ F (freq ξ)‖ + τ ≤
      6 * (1 + 2 * π * ‖ξ - η‖) ^ 2 * (‖habSym τ F (freq η)‖ + τ) := by
  have := norm_habSym_add_le F hτ (freq ξ) (freq η)
  rwa [norm_freq_sub] at this

end Symbol

section FourierProduct

open FourierTransform SchwartzMap
open scoped SchwartzMap

/-- `𝓕(φ u)(ξ) = ∫ 𝓕φ(ξ - η) 𝓕u(η) dη` for Schwartz `φ`, `u`. -/
theorem fourier_mul_eq_integral (φ u v : 𝓢(R3, ℂ)) (hv : ∀ x, v x = φ x * u x) (ξ : R3) :
    (𝓕 v) ξ = ∫ η, (𝓕 φ) (ξ - η) * (𝓕 u) η := by
  have hφ : ∀ x, φ x = ∫ η, (𝐞 (inner ℝ η x) : ℂ) * (𝓕 φ) η := by
    intro x
    have h := congrArg (fun g : 𝓢(R3, ℂ) ↦ g x)
      (FourierPair.fourierInv_fourier_eq (E := 𝓢(R3, ℂ)) (F := 𝓢(R3, ℂ)) φ)
    rw [← h, fourierInv_coe, Real.fourierInv_eq]
    simp only [Circle.smul_def, smul_eq_mul]
  have hF : ∀ (w : 𝓢(R3, ℂ)) ζ, (𝓕 w) ζ = ∫ x, (𝐞 (-inner ℝ x ζ) : ℂ) * w x := by
    intro w ζ; rw [fourier_coe, Real.fourier_eq]; simp only [Circle.smul_def, smul_eq_mul]
  have hexp : ∀ a b : ℝ, (𝐞 a : ℂ) * (𝐞 b : ℂ) = (𝐞 (a + b) : ℂ) := by
    intro a b; rw [AddChar.map_add_eq_mul, Circle.coe_mul]
  set G : R3 → R3 → ℂ := fun x η ↦
    (𝐞 (-inner ℝ x ξ) : ℂ) * ((𝐞 (inner ℝ η x) : ℂ) * (𝓕 φ) η * u x)
  have hGint : Integrable (Function.uncurry G) ((volume : Measure R3).prod volume) := by
    have hb : Integrable (fun p : R3 × R3 ↦ ‖u p.1‖ * ‖(𝓕 φ) p.2‖)
        ((volume : Measure R3).prod volume) :=
      u.integrable.norm.mul_prod (𝓕 φ).integrable.norm
    refine hb.mono' ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
    · have : Continuous (Function.uncurry G) := by
        simp only [G, Function.uncurry_def]
        have h1 := Real.continuous_fourierChar
        fun_prop
      exact this.aestronglyMeasurable
    · obtain ⟨x, η⟩ := p
      simp only [G, Function.uncurry_apply_pair, norm_mul, Circle.norm_coe, one_mul]
      rw [mul_comm]
  calc (𝓕 v) ξ = ∫ x, (𝐞 (-inner ℝ x ξ) : ℂ) * (φ x * u x) := by
        rw [hF v]; simp only [hv]
    _ = ∫ x, ∫ η, G x η := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        simp only [G]
        rw [hφ x, ← integral_mul_const, ← integral_const_mul]
    _ = ∫ η, ∫ x, G x η := integral_integral_swap hGint
    _ = ∫ η, (𝓕 φ) η * (𝓕 u) (ξ - η) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
        simp only [G]
        rw [hF u, ← integral_const_mul]
        congr 1; ext x
        have : (𝐞 (-inner ℝ x ξ) : ℂ) * (𝐞 (inner ℝ η x) : ℂ) = (𝐞 (-inner ℝ x (ξ - η)) : ℂ) := by
          rw [hexp]; congr 2; rw [inner_sub_right, real_inner_comm η x]; ring
        rw [← this]; ring
    _ = ∫ η, (𝓕 φ) (ξ - η) * (𝓕 u) η := by
        have := integral_sub_left_eq_self (fun η ↦ (𝓕 φ) (ξ - η) * (𝓕 u) η) volume ξ
        simpa only [sub_sub_cancel] using this

end FourierProduct

/-! ## Section 5: weighted Cauchy–Schwarz and the dyadic kernel bound -/

section Kernel

/-- Weighted Cauchy–Schwarz: if `1 ≤ h w` a.e. then `(∫ a g)² ≤ (∫ a h)(∫ a w g²)`. -/
theorem sq_lintegral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (a g h w : α → ℝ≥0∞) (ha : AEMeasurable a μ) (hg : AEMeasurable g μ) (hh : AEMeasurable h μ)
    (hw : AEMeasurable w μ) (hhw : ∀ᵐ x ∂μ, 1 ≤ h x * w x) :
    (∫⁻ x, a x * g x ∂μ) ^ 2 ≤ (∫⁻ x, a x * h x ∂μ) * ∫⁻ x, a x * w x * g x ^ 2 ∂μ := by
  set F : α → ℝ≥0∞ := fun x ↦ (a x * h x) ^ (1 / 2 : ℝ)
  set G : α → ℝ≥0∞ := fun x ↦ (a x * w x * g x ^ 2) ^ (1 / 2 : ℝ)
  have hsq : ∀ y : ℝ≥0∞, (y ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = y := fun y ↦ by
    rw [← ENNReal.rpow_mul]; norm_num
  have hpt : ∀ᵐ x ∂μ, a x * g x ≤ F x * G x := by
    filter_upwards [hhw] with x hx
    simp only [F, G]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    have e : (a x * g x) = ((a x * g x) ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    rw [e]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    calc (a x * g x) ^ 2 = (a x * g x) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (a x * g x) ^ 2 * (h x * w x) := by gcongr
      _ = a x * h x * (a x * w x * g x ^ 2) := by ring
  have hF : AEMeasurable F μ := ((ha.mul hh).pow_const _)
  have hG : AEMeasurable G μ := (((ha.mul hw).mul (hg.pow_const 2)).pow_const _)
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hF hG
  simp only [F, G, hsq, Pi.mul_apply] at hH
  calc (∫⁻ x, a x * g x ∂μ) ^ 2 ≤ (∫⁻ x, F x * G x ∂μ) ^ 2 := by
        exact pow_le_pow_left₀ zero_le (lintegral_mono_ae hpt) 2
    _ ≤ ((∫⁻ x, a x * h x ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ x, a x * w x * g x ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

/-- Every `ζ` lies in a dyadic ball `‖ζ‖ ≤ 2^j` with `2^j ≤ 2(1 + ‖ζ‖)`. -/
theorem exists_dyadic (ζ : R3) : ∃ j : ℕ, ‖ζ‖ ≤ 2 ^ j ∧ (2 : ℝ) ^ j ≤ 2 * (1 + ‖ζ‖) := by
  have hex : ∃ j : ℕ, ‖ζ‖ ≤ 2 ^ j :=
    (pow_unbounded_of_one_lt ‖ζ‖ (by norm_num : (1 : ℝ) < 2)).imp fun _ h ↦ h.le
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]; simp; linarith [norm_nonneg ζ]
  · obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    have hmin := Nat.find_min hex (show i < Nat.find hex by omega)
    rw [hi, pow_succ]
    push Not at hmin
    linarith

/-- **Dyadic kernel bound.** If `A(ζ) ≤ M (1+‖ζ‖)⁻⁴` and `∫_{B(ξ,2^j)} f ≤ K 8^j` for every `j`,
then `∫ A(ξ - η) f(η) dη ≤ 32 M K`. -/
theorem lintegral_kernel_dyadic (A f : R3 → ℝ≥0∞) (hf : Measurable f) {M K : ℝ} (hM : 0 ≤ M)
    (hK : 0 ≤ K) (hA : ∀ ζ, A ζ ≤ ENNReal.ofReal (M / (1 + ‖ζ‖) ^ 4)) (ξ : R3)
    (hball : ∀ j : ℕ, ∫⁻ η in Metric.closedBall ξ (2 ^ j), f η ≤ ENNReal.ofReal (K * 8 ^ j)) :
    ∫⁻ η, A (ξ - η) * f η ≤ ENNReal.ofReal (32 * M * K) := by
  set c : ℕ → ℝ := fun j ↦ 16 * M * (1 / 16) ^ j
  have hpt : ∀ ζ, A ζ ≤ ∑' j, ENNReal.ofReal (c j) *
      (Metric.closedBall (0 : R3) (2 ^ j)).indicator 1 ζ := by
    intro ζ
    obtain ⟨j, hj1, hj2⟩ := exists_dyadic ζ
    refine (hA ζ).trans (le_trans ?_ (le_tsum _ j))
    rw [indicator_of_mem (by rwa [mem_closedBall_zero_iff]), Pi.one_apply, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 0 < 1 + ‖ζ‖ := by positivity
    have h2 : ((2 : ℝ) ^ j / 2) ^ 4 ≤ (1 + ‖ζ‖) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 4
    rw [div_le_iff₀ (by positivity)]
    simp only [c]
    have e : ((2 : ℝ) ^ j / 2) ^ 4 = 16 ^ j / 16 := by
      rw [div_pow, ← pow_mul, mul_comm j 4, pow_mul]; norm_num
    rw [e] at h2
    have e2 : (1 / 16 : ℝ) ^ j * 16 ^ j = 1 := by rw [← mul_pow]; norm_num
    have h16 : (0 : ℝ) ≤ (1 / 16) ^ j := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hM h16)]
  have hmeas : ∀ j, Measurable fun η ↦ ENNReal.ofReal (c j) *
      (Metric.closedBall (0 : R3) (2 ^ j)).indicator 1 (ξ - η) * f η := by
    intro j
    refine (measurable_const.mul ?_).mul hf
    exact (measurable_one.indicator Metric.isClosed_closedBall.measurableSet).comp
      (measurable_const.sub measurable_id)
  have hind : ∀ j η, (Metric.closedBall (0 : R3) (2 ^ j)).indicator 1 (ξ - η) * f η =
      (Metric.closedBall ξ (2 ^ j)).indicator f η := by
    intro j η
    by_cases h : η ∈ Metric.closedBall ξ (2 ^ j)
    · have h' : ξ - η ∈ Metric.closedBall (0 : R3) (2 ^ j) := by
        rw [mem_closedBall_zero_iff, norm_sub_rev, ← dist_eq_norm]; exact h
      rw [indicator_of_mem h', indicator_of_mem h, Pi.one_apply, one_mul]
    · have h' : ξ - η ∉ Metric.closedBall (0 : R3) (2 ^ j) := by
        rw [mem_closedBall_zero_iff, norm_sub_rev, ← dist_eq_norm]; exact h
      rw [indicator_of_notMem h', indicator_of_notMem h, zero_mul]
  calc ∫⁻ η, A (ξ - η) * f η
      ≤ ∫⁻ η, ∑' j, ENNReal.ofReal (c j) *
          (Metric.closedBall (0 : R3) (2 ^ j)).indicator 1 (ξ - η) * f η := by
        refine lintegral_mono fun η ↦ ?_
        refine (mul_le_mul_left (hpt _) _).trans (le_of_eq ?_)
        rw [ENNReal.tsum_mul_right]
    _ = ∑' j, ∫⁻ η, ENNReal.ofReal (c j) *
          (Metric.closedBall (0 : R3) (2 ^ j)).indicator 1 (ξ - η) * f η :=
        lintegral_tsum fun j ↦ (hmeas j).aemeasurable
    _ = ∑' j, ENNReal.ofReal (c j) * ∫⁻ η in Metric.closedBall ξ (2 ^ j), f η := by
        congr 1; ext j
        simp_rw [mul_assoc, hind]
        rw [lintegral_const_mul _ (hf.indicator Metric.isClosed_closedBall.measurableSet),
          lintegral_indicator Metric.isClosed_closedBall.measurableSet]
    _ ≤ ∑' j, ENNReal.ofReal (16 * M * K * (1 / 2) ^ j) := by
        refine tsum_le_tsum fun j ↦ ?_
        refine (mul_le_mul_right (hball j) _).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [c]
        have : (1 / 16 : ℝ) ^ j * 8 ^ j = (1 / 2) ^ j := by rw [← mul_pow]; norm_num
        linear_combination (16 * M * K) * this
    _ = ENNReal.ofReal (32 * M * K) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity)
          ((summable_geometric_two).mul_left _), tsum_mul_left, tsum_geometric_two]
        congr 1; ring

end Kernel

/-! ## Section 6: the ball bound in `ξ` units, and Schwartz decay -/

section FreqBall

/-- Scaling a ball integral: `∫_{B(c,R)} G = λ³ ∫_{B(c/λ,R/λ)} G(λ·)`. -/
theorem setLIntegral_closedBall_smul {l : ℝ} (hl : 0 < l) (G : R3 → ℝ≥0∞) (hG : Measurable G)
    (c : R3) (R : ℝ) :
    ∫⁻ k in Metric.closedBall c R, G k =
      ENNReal.ofReal (l ^ 3) * ∫⁻ k in Metric.closedBall (l⁻¹ • c) (R / l), G (l • k) := by
  set H : R3 → ℝ≥0∞ := (Metric.closedBall c R).indicator G
  have hHm : Measurable H := hG.indicator Metric.isClosed_closedBall.measurableSet
  have hmap := Measure.map_addHaar_smul (volume : Measure R3) (r := l) hl.ne'
  have hcomp : ∫⁻ k, H (l • k) = ENNReal.ofReal |(l ^ 3)⁻¹| * ∫⁻ k, H k := by
    rw [← lintegral_map hHm (measurable_const_smul l), hmap, finrank_euclideanSpace_fin,
      lintegral_smul_measure]
    simp only [abs_inv, smul_eq_mul]
  have hpt : ∀ k, H (l • k) =
      (Metric.closedBall (l⁻¹ • c) (R / l)).indicator (fun k ↦ G (l • k)) k := by
    intro k
    have hmem : l • k ∈ Metric.closedBall c R ↔ k ∈ Metric.closedBall (l⁻¹ • c) (R / l) := by
      rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_eq_norm, dist_eq_norm,
        le_div_iff₀ hl]
      have : l • k - c = l • (k - l⁻¹ • c) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hl, mul_comm]
    by_cases h : k ∈ Metric.closedBall (l⁻¹ • c) (R / l)
    · rw [indicator_of_mem h]; exact indicator_of_mem (hmem.mpr h) _
    · rw [indicator_of_notMem h]; exact indicator_of_notMem (fun h' ↦ h (hmem.mp h')) _
  have hl3 : ENNReal.ofReal |(l ^ 3)⁻¹| ≠ 0 := by
    rw [abs_of_pos (by positivity)]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet,
    ← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
  change ∫⁻ k, H k = _
  have key : ∫⁻ k, H k = (ENNReal.ofReal |(l ^ 3)⁻¹|)⁻¹ * ∫⁻ k, H (l • k) := by
    rw [hcomp, ← mul_assoc, ENNReal.inv_mul_cancel hl3 ENNReal.ofReal_ne_top, one_mul]
  rw [key]
  simp_rw [hpt]
  congr 1
  rw [abs_of_pos (by positivity), ENNReal.ofReal_inv_of_pos (by positivity), inv_inv]

theorem measurable_habSym_freq_inv (τ : ℝ) (F : HabFrame) :
    Measurable fun η : R3 ↦ (‖habSym τ F (freq η)‖ₑ)⁻¹ :=
  (HabermanCGOSpaces3D.continuous_habSym_freq τ F).measurable.eNorm.inv

/-- **Ball bound in `ξ` units.** For `τ ≥ 1`, `r ≥ 1`, every centre and frame,
`∫_{B(ξ,r)} |p_ζ(2πη)|⁻¹ dη ≤ 3·10⁸ r³/τ`. -/
theorem lintegral_closedBall_habSym_freq_inv_le {τ : ℝ} (hτ : 1 ≤ τ) (F : HabFrame) (ξ : R3)
    {r : ℝ} (hr : 1 ≤ r) :
    ∫⁻ η in Metric.closedBall ξ r, (‖habSym τ F (freq η)‖ₑ)⁻¹ ≤
      ENNReal.ofReal (300000000 * r ^ 3 / τ) := by
  set l : ℝ := 2 * π
  have hl : 0 < l := by positivity
  have hl1 : 1 ≤ l := by have := Real.two_le_pi; simp only [l]; linarith
  have hG : Measurable fun k : R3 ↦ (‖habSym τ F k‖ₑ)⁻¹ := by
    have : Continuous fun k : R3 ↦ habSym τ F k := by unfold habSym; fun_prop
    exact this.measurable.eNorm.inv
  have hs := setLIntegral_closedBall_smul hl _ hG (freq ξ) (l * r)
  have e1 : l⁻¹ • freq ξ = ξ := by rw [freq, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
  have e2 : l * r / l = r := by field_simp
  rw [e1, e2] at hs
  have hb := lintegral_closedBall_habSym_inv_le hτ F (freq ξ) (R := l * r) (by nlinarith)
  rw [hs] at hb
  have hl3 : ENNReal.ofReal (l ^ 3) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have : ∫⁻ η in Metric.closedBall ξ r, (‖habSym τ F (freq η)‖ₑ)⁻¹ =
      (ENNReal.ofReal (l ^ 3))⁻¹ *
        (ENNReal.ofReal (l ^ 3) * ∫⁻ η in Metric.closedBall ξ r, (‖habSym τ F (l • η)‖ₑ)⁻¹) := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel hl3 ENNReal.ofReal_ne_top, one_mul]; rfl
  rw [this]
  refine (mul_le_mul_right hb _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- The volume of a dyadic ball, `≤ 6 · 8^j`. -/
theorem lintegral_closedBall_one_le (ξ : R3) (j : ℕ) :
    ∫⁻ _ in Metric.closedBall ξ ((2 : ℝ) ^ j), (1 : ℝ≥0∞) ≤ ENNReal.ofReal (6 * 8 ^ j) := by
  rw [setLIntegral_const, one_mul, EuclideanSpace.volume_closedBall_fin_three,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : ((2 : ℝ) ^ j) ^ 3 = 8 ^ j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e]
  have hπ := Real.pi_le_four
  have : (0 : ℝ) < 8 ^ j := by positivity
  nlinarith

end FreqBall

section Decay

open SchwartzMap
open scoped SchwartzMap

/-- The `(1 + ‖ζ‖)⁶` bound of a Schwartz function. -/
def decayConst (ψ : 𝓢(R3, ℂ)) : ℝ :=
  2 ^ 6 * (Finset.Iic ((6 : ℕ), (0 : ℕ))).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) ψ

theorem decayConst_nonneg (ψ : 𝓢(R3, ℂ)) : 0 ≤ decayConst ψ := by
  unfold decayConst; positivity

theorem norm_le_decayConst6 (ψ : 𝓢(R3, ℂ)) (ζ : R3) :
    ‖ψ ζ‖ ≤ decayConst ψ / (1 + ‖ζ‖) ^ 6 := by
  have h := one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := ((6 : ℕ), (0 : ℕ))) (k := 6) (n := 0)
    le_rfl le_rfl ψ ζ
  rw [norm_iteratedFDeriv_zero] at h
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h

theorem norm_le_decayConst (ψ : 𝓢(R3, ℂ)) (ζ : R3) :
    ‖ψ ζ‖ ≤ decayConst ψ / (1 + ‖ζ‖) ^ 4 := by
  have h1 : 1 ≤ 1 + ‖ζ‖ := by linarith [norm_nonneg ζ]
  have h46 : (1 + ‖ζ‖) ^ 4 ≤ (1 + ‖ζ‖) ^ 6 := pow_le_pow_right₀ h1 (by norm_num)
  exact (norm_le_decayConst6 ψ ζ).trans
    (div_le_div_of_nonneg_left (decayConst_nonneg ψ) (by positivity) h46)

theorem enorm_le_decayConst (ψ : 𝓢(R3, ℂ)) (ζ : R3) :
    ‖ψ ζ‖ₑ ≤ ENNReal.ofReal (decayConst ψ / (1 + ‖ζ‖) ^ 4) := by
  rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (norm_le_decayConst ψ ζ)

theorem enorm_mul_weight_le_decayConst (ψ : 𝓢(R3, ℂ)) (ζ : R3) :
    ‖ψ ζ‖ₑ * ENNReal.ofReal (6 * (1 + 2 * π * ‖ζ‖) ^ 2) ≤
      ENNReal.ofReal (384 * decayConst ψ / (1 + ‖ζ‖) ^ 4) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := norm_le_decayConst6 ψ ζ
  have hπ := Real.pi_le_four
  have hz := norm_nonneg ζ
  have hw : (1 + 2 * π * ‖ζ‖) ^ 2 ≤ 64 * (1 + ‖ζ‖) ^ 2 := by
    have h8 : 1 + 2 * π * ‖ζ‖ ≤ 8 * (1 + ‖ζ‖) := by nlinarith [Real.pi_pos]
    have h0 : 0 ≤ 1 + 2 * π * ‖ζ‖ := by positivity
    nlinarith
  calc ‖ψ ζ‖ * (6 * (1 + 2 * π * ‖ζ‖) ^ 2) ≤ decayConst ψ / (1 + ‖ζ‖) ^ 6 * (6 * (64 *
        (1 + ‖ζ‖) ^ 2)) :=
          mul_le_mul h (by gcongr) (by positivity)
            (div_nonneg (decayConst_nonneg ψ) (by positivity))
    _ = 384 * decayConst ψ / (1 + ‖ζ‖) ^ 4 := by
        have : (0 : ℝ) < 1 + ‖ζ‖ := by positivity
        field_simp; ring

end Decay

/-! ## Section 7: Haberman's Lemma 6.1 -/

section Lemma61

open SchwartzMap FourierTransform
open scoped SchwartzMap

theorem enorm_habW_le (F : HabFrame) {τ : ℝ} (hτ : 1 ≤ τ) (ξ η : R3) :
    ‖habSym τ F (freq ξ)‖ₑ + ENNReal.ofReal τ ≤
      ENNReal.ofReal (6 * (1 + 2 * π * ‖ξ - η‖) ^ 2) *
        (‖habSym τ F (freq η)‖ₑ + ENNReal.ofReal τ) := by
  have hτ0 : 0 ≤ τ := by linarith
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) hτ0,
    ← ENNReal.ofReal_add (norm_nonneg _) hτ0, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (habW_le F hτ ξ η)

/-- The kernel constant: `(|p(ξ)| + τ) ∫ |φ̂(ξ-η)| |p(η)|⁻¹ dη ≤ Λ`, uniformly. -/
theorem habW_mul_lintegral_le (ψ : 𝓢(R3, ℂ)) (F : HabFrame) {τ : ℝ} (hτ : 1 ≤ τ) (ξ : R3) :
    (‖habSym τ F (freq ξ)‖ₑ + ENNReal.ofReal τ) *
        ∫⁻ η, ‖ψ (ξ - η)‖ₑ * (‖habSym τ F (freq η)‖ₑ)⁻¹ ≤
      ENNReal.ofReal (32 * (384 * decayConst ψ) * (6 + 300000000)) := by
  have hτ0 : 0 < τ := by linarith
  set S := decayConst ψ
  have hS := decayConst_nonneg ψ
  set a' : R3 → ℝ≥0∞ := fun ζ ↦ ‖ψ ζ‖ₑ * ENNReal.ofReal (6 * (1 + 2 * π * ‖ζ‖) ^ 2)
  have hψm : Measurable fun ζ ↦ ‖ψ ζ‖ₑ := ψ.continuous.measurable.eNorm
  have ha'm : Measurable a' := hψm.mul (by fun_prop)
  have hPm := measurable_habSym_freq_inv τ F
  have hA : ∀ ζ, a' ζ ≤ ENNReal.ofReal (384 * S / (1 + ‖ζ‖) ^ 4) :=
    enorm_mul_weight_le_decayConst ψ
  have hk1 := lintegral_kernel_dyadic a' (fun _ ↦ 1) measurable_const (by positivity)
    (by norm_num : (0 : ℝ) ≤ 6) hA ξ (lintegral_closedBall_one_le ξ)
  have hk2 := lintegral_kernel_dyadic a' (fun η ↦ (‖habSym τ F (freq η)‖ₑ)⁻¹) hPm
    (by positivity) (by positivity : (0 : ℝ) ≤ 300000000 / τ) hA ξ (fun j ↦ by
      refine (lintegral_closedBall_habSym_freq_inv_le hτ F ξ (one_le_pow₀ (by norm_num))).trans
        (le_of_eq ?_)
      congr 1
      rw [← pow_mul, mul_comm j 3, pow_mul]; norm_num; ring)
  rw [← lintegral_const_mul' _ _ (ENNReal.add_ne_top.mpr ⟨eNorm_ne_top, ENNReal.ofReal_ne_top⟩)]
  calc ∫⁻ η, (‖habSym τ F (freq ξ)‖ₑ + ENNReal.ofReal τ) *
          (‖ψ (ξ - η)‖ₑ * (‖habSym τ F (freq η)‖ₑ)⁻¹)
      ≤ ∫⁻ η, a' (ξ - η) * 1 + ENNReal.ofReal τ * (a' (ξ - η) * (‖habSym τ F (freq η)‖ₑ)⁻¹) := by
        refine lintegral_mono fun η ↦ ?_
        have hW := enorm_habW_le F hτ ξ η
        have hinv : (‖habSym τ F (freq η)‖ₑ + ENNReal.ofReal τ) * (‖habSym τ F (freq η)‖ₑ)⁻¹ ≤
            1 + ENNReal.ofReal τ * (‖habSym τ F (freq η)‖ₑ)⁻¹ := by
          rw [add_mul]; gcongr; exact ENNReal.mul_inv_le_one _
        calc (‖habSym τ F (freq ξ)‖ₑ + ENNReal.ofReal τ) *
              (‖ψ (ξ - η)‖ₑ * (‖habSym τ F (freq η)‖ₑ)⁻¹)
            ≤ ENNReal.ofReal (6 * (1 + 2 * π * ‖ξ - η‖) ^ 2) *
                (‖habSym τ F (freq η)‖ₑ + ENNReal.ofReal τ) *
                (‖ψ (ξ - η)‖ₑ * (‖habSym τ F (freq η)‖ₑ)⁻¹) := by gcongr
          _ = a' (ξ - η) * ((‖habSym τ F (freq η)‖ₑ + ENNReal.ofReal τ) *
                (‖habSym τ F (freq η)‖ₑ)⁻¹) := by simp only [a']; ring
          _ ≤ a' (ξ - η) * (1 + ENNReal.ofReal τ * (‖habSym τ F (freq η)‖ₑ)⁻¹) := by gcongr
          _ = _ := by ring
    _ = (∫⁻ η, a' (ξ - η) * 1) +
          ENNReal.ofReal τ * ∫⁻ η, a' (ξ - η) * (‖habSym τ F (freq η)‖ₑ)⁻¹ := by
        have m1 : Measurable fun η ↦ a' (ξ - η) * 1 :=
          (ha'm.comp (measurable_const.sub measurable_id)).mul measurable_const
        rw [lintegral_add_left m1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (32 * (384 * S) * 6) +
          ENNReal.ofReal τ * ENNReal.ofReal (32 * (384 * S) * (300000000 / τ)) := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul hτ0.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        field_simp

/-- **Haberman's Lemma 6.1 (26) (Haberman–Tataru 2013, Lemma 2.2).** Multiplication by a
Schwartz function `φ` is bounded from `Ẋ^{1/2}_ζ` to `X^{1/2}_ζ`, uniformly in `τ ≥ 1` and the
frame: `‖φ u‖²_{X^{1/2}_ζ} ≤ C_φ ‖u‖²_{Ẋ^{1/2}_ζ}`. -/
theorem habermanLemma61 (φ : 𝓢(R3, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (u v : 𝓢(R3, ℂ)),
      (∀ x, v x = φ x * u x) → habX τ F (1 / 2) v ≤ ENNReal.ofReal C * habXdot τ F (1 / 2) u := by
  set ψ : 𝓢(R3, ℂ) := 𝓕 φ
  set S := decayConst ψ
  have hS := decayConst_nonneg ψ
  set Λ : ℝ := 32 * (384 * S) * (6 + 300000000)
  refine ⟨Λ * (32 * S * 6), by positivity, fun τ hτ F u v hv ↦ ?_⟩
  have hτ0 : 0 ≤ τ := by linarith
  set a : R3 → ℝ≥0∞ := fun ζ ↦ ‖ψ ζ‖ₑ
  set g : R3 → ℝ≥0∞ := fun η ↦ ‖(𝓕 u) η‖ₑ
  set P : R3 → ℝ≥0∞ := fun η ↦ ‖habSym τ F (freq η)‖ₑ
  have ham : Measurable a := ψ.continuous.measurable.eNorm
  have hgm : Measurable g := (𝓕 u).continuous.measurable.eNorm
  have hPm : Measurable P := (HabermanCGOSpaces3D.continuous_habSym_freq τ F).measurable.eNorm
  have hsub : ∀ ξ : R3, Measurable fun η : R3 ↦ ξ - η := fun ξ ↦ measurable_const.sub measurable_id
  -- step 1: `|v̂(ξ)| ≤ ∫ a(ξ-η) g(η)`
  have h1 : ∀ ξ, ‖(𝓕 v) ξ‖ₑ ≤ ∫⁻ η, a (ξ - η) * g η := by
    intro ξ
    rw [fourier_mul_eq_integral φ u v hv]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    congr 1; ext η; rw [eNorm_mul]
  -- `P ≠ 0` almost everywhere
  have hP0 : ∀ᵐ η ∂(volume : Measure R3), 1 ≤ (P η)⁻¹ * P η := by
    have hnull := volume_habSym_freq_eq_zero hτ0 F
    have : ∀ᵐ η ∂(volume : Measure R3), habSym τ F (freq η) ≠ 0 := by
      rw [ae_iff]; simpa using hnull
    filter_upwards [this] with η hη
    rw [ENNReal.inv_mul_cancel (by simpa [P] using hη) eNorm_ne_top]
  -- step 2: the pointwise bound
  have h2 : ∀ ξ, (P ξ + ENNReal.ofReal τ) ^ (2 * (1 / 2 : ℝ)) * ‖(𝓕 v) ξ‖ₑ ^ (2 : ℕ) ≤
      ENNReal.ofReal Λ * ∫⁻ η, a (ξ - η) * P η * g η ^ 2 := by
    intro ξ
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
    have hCS := sq_lintegral_mul_le (μ := volume) (fun η ↦ a (ξ - η)) g (fun η ↦ (P η)⁻¹) P
      (ham.comp (hsub ξ)).aemeasurable hgm.aemeasurable hPm.inv.aemeasurable hPm.aemeasurable hP0
    calc (P ξ + ENNReal.ofReal τ) * ‖(𝓕 v) ξ‖ₑ ^ 2
        ≤ (P ξ + ENNReal.ofReal τ) * (∫⁻ η, a (ξ - η) * g η) ^ 2 := by gcongr; exact h1 ξ
      _ ≤ (P ξ + ENNReal.ofReal τ) * ((∫⁻ η, a (ξ - η) * (P η)⁻¹) *
            ∫⁻ η, a (ξ - η) * P η * g η ^ 2) := by gcongr
      _ = ((P ξ + ENNReal.ofReal τ) * ∫⁻ η, a (ξ - η) * (P η)⁻¹) *
            ∫⁻ η, a (ξ - η) * P η * g η ^ 2 := by ring
      _ ≤ ENNReal.ofReal Λ * ∫⁻ η, a (ξ - η) * P η * g η ^ 2 := by
          gcongr; exact habW_mul_lintegral_le ψ F hτ ξ
  -- step 3: `∫ a ≤ 32 · S · 6`
  have ha1 : ∀ η, ∫⁻ ξ, a (ξ - η) ≤ ENNReal.ofReal (32 * S * 6) := by
    intro η
    rw [lintegral_sub_right_eq_self a η, ← lintegral_sub_left_eq_self a 0]
    have := lintegral_kernel_dyadic a (fun _ ↦ 1) measurable_const hS (by norm_num : (0 : ℝ) ≤ 6)
      (enorm_le_decayConst ψ) 0 (lintegral_closedBall_one_le 0)
    simpa only [mul_one] using this
  -- step 4: integrate in `ξ` and swap
  have hmeas2 : Measurable (Function.uncurry fun ξ η : R3 ↦ a (ξ - η) * P η * g η ^ 2) := by
    refine ((ham.comp (measurable_fst.sub measurable_snd)).mul (hPm.comp measurable_snd)).mul
      ((hgm.comp measurable_snd).pow_const 2)
  calc habX τ F (1 / 2) v
      = ∫⁻ ξ, (P ξ + ENNReal.ofReal τ) ^ (2 * (1 / 2 : ℝ)) * ‖(𝓕 v) ξ‖ₑ ^ (2 : ℕ) := rfl
    _ ≤ ∫⁻ ξ, ENNReal.ofReal Λ * ∫⁻ η, a (ξ - η) * P η * g η ^ 2 := lintegral_mono h2
    _ = ENNReal.ofReal Λ * ∫⁻ η, ∫⁻ ξ, a (ξ - η) * P η * g η ^ 2 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_lintegral_swap hmeas2.aemeasurable]
    _ = ENNReal.ofReal Λ * ∫⁻ η, (∫⁻ ξ, a (ξ - η)) * (P η * g η ^ 2) := by
        congr 1; refine lintegral_congr fun η ↦ ?_
        rw [← lintegral_mul_const' _ _ (ENNReal.mul_ne_top eNorm_ne_top
          (ENNReal.pow_ne_top eNorm_ne_top))]
        congr 1; ext ξ; ring
    _ ≤ ENNReal.ofReal Λ * ∫⁻ η, ENNReal.ofReal (32 * S * 6) * (P η * g η ^ 2) := by
        gcongr with η; exact ha1 η
    _ = ENNReal.ofReal (Λ * (32 * S * 6)) * habXdot τ F (1 / 2) u := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [habXdot, habXdotHat, P, g]
        rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]
        simp only [ENNReal.rpow_one]

end Lemma61

end MathlibExt.Analysis.Scattering.HabermanLocalization3D
