/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# Weighted box kernel in factor form (rung W3b, part b1)

`#1746`'s `ray_bounds_of_factor` (`BoxKernelRayBounds3D`) turns the own-point factor form
`g = M · E` of a box kernel numerator into the inputs of the operator bridge. It needs four
bounds: two on the envelope `M`, and `|E| ≤ C x d w`, `‖DE‖ ≤ C x w` on the remainder `E`
(`d = |Z - Y|`, `w` a weight absorbed by `M`'s Gaussian).

For a weighted kernel, the true sheet carries the weight `w(q)` read at the true launch and the
frozen model carries `w(q_f)` read at the frozen launch. With `m = w(q_f) - c` the frozen weight
minus its split constant (W2's `launchKernel_weight_split`), `δw = w(q) - w(q_f)` the deviation
of `#1767`'s `sheet_weight_bridge`, `K̂ = |Δ|² K / M` the normalized frozen kernel and `E` the
unweighted remainder, the weighted remainder is

  `E_w = m · E + δw · (K̂ + E)`

since `w k − w_f K = w_f (k − K) + δw k` and `k = K + (k − K)`.

* `weightedRem_bounds` (headline): from `|m| ≤ ε (1 + σ_m)`, `‖Dm‖ ≤ ε (1 + σ_m)(1 + d⁻¹)`
  (`σ_m` the growth of the frozen weight, e.g. `(1 + λ_f²)²`), `|K̂| ≤ C ρ`,
  `‖DK̂‖ ≤ C ρ (1 + d⁻¹)`, `|E| ≤ C x d ρ`, `‖DE‖ ≤ C x ρ` and the δw bounds
  `SheetWeightFullBounds δw σ x` (`|δw| ≤ σ x d`, `‖Dδw‖ ≤ σ x`, `σ` a growth factor such as
  W5b-4's `C₀ (1 + L²)²`), it gives `E_w` in exactly the form `ray_bounds_of_factor` takes
  (`hEs`, `hE`, `hDE`), with weight `(1 + d)(1 + σ_m)(1 + σ) ρ`, constant `2 ε C + 3 C`. So the
  weighted remainder is still `O(x)`, linear in `x`.
* `weightedRem_diag_zero` and `weightedRem_m_zero`: sanity identities.
* the Gaussian `M` must absorb the weight `(1 + d)(1 + σ_m)(1 + σ) ρ`: that is `hM`, `hDM` of
  `ray_bounds_of_factor`, stated with this weight by its user.

## Named inputs (not proved here)

`SheetWeightFullBounds` is the input of parts b2 and b3 of `w3/w3c4/STATUS_W3C4.md`:
(b2) `#1767` bounds only `D_Δ δw` at fixed own point, while `fderiv` here is the full gradient on
`E3 × E3` (the `Z`-derivative is owed; priced by the launch-map owner);
(b3) `#1767` holds for `|Δ| ≤ R` outside the steep cone, while `SheetWeightFullBounds` asks for
every off-diagonal pair (a cut-off plus W3a's size bound on the rest).

No column weight enters: `ρ` is the polynomial weight of `ray_bounds_of_factor`, not one of the
`ρ^{k/2}` column weights of W3c-3b, so this part holds whatever column 1's weight turns out to be.
The bound is per sheet; the two sheets of `launchKernel` are added afterwards.
-/

@[expose] public section

noncomputable section

open Real Set

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.WeightedBoxFactor3D

/-- The weighted remainder `E_w = m · E + δw · (K̂ + E)` of one sheet. -/
def weightedRem (m δw Kh E : E3 × E3 → ℝ) (p : E3 × E3) : ℝ :=
  m p * E p + δw p * (Kh p + E p)

/-- **Named input of W3b parts b2 + b3.** The weight deviation `δw` between the true and the
frozen sheet, as a function of the pair `p = (Z, Y)`, is `C¹` off the diagonal with
`|δw p| ≤ σ(p) t |Z − Y|` and FULL gradient `‖Dδw p‖ ≤ σ(p) t` on `E3 × E3`, for every
off-diagonal pair. `σ` is a growth factor, e.g. W5b-4's `C₀ (1 + L²)²` with `L` the true box
launch slope at `p` (absorbed later by `M`'s Gaussian).
FAR REGION (b3): beyond `|Δ| ≤ R`, `σ` must also grow in `d`, `σ = C₀ (1 + L²)² (1 + d)^k`, and
`ray_bounds_of_factor`'s `hM`, `hDM` must absorb `(1 + d)^{k+1}` through `M`'s exponential decay.
A uniform `σ = C` is NOT reachable there: a size-only bound on `δw` gives `σ ~ 1/x`, which is not
uniform in the height (review F2, `REVIEW_1773.md`).
`#1767`'s `sheet_weight_bridge` gives the size and the `Δ`-derivative only for `|Δ| ≤ R`
outside the steep cone. -/
structure SheetWeightFullBounds (δw σ : E3 × E3 → ℝ) (t : ℝ) : Prop where
  smooth : ∀ p : E3 × E3, p.1 ≠ p.2 → ContDiffAt ℝ 1 δw p
  size : ∀ p : E3 × E3, p.1 ≠ p.2 → |δw p| ≤ σ p * t * ‖p.1 - p.2‖
  deriv : ∀ p : E3 × E3, p.1 ≠ p.2 → ‖fderiv ℝ δw p‖ ≤ σ p * t

theorem weightedRem_diag_zero (m δw Kh E : E3 × E3 → ℝ) (p : E3 × E3) (hm : m p = 0)
    (hδ : δw p = 0) : weightedRem m δw Kh E p = 0 := by
  simp [weightedRem, hm, hδ]

/-- With no deviation the weighted remainder is the frozen weight times the remainder. -/
theorem weightedRem_m_zero (m Kh E : E3 × E3 → ℝ) :
    weightedRem m (fun _ => 0) Kh E = fun p => m p * E p := by
  funext p; simp [weightedRem]

theorem hasFDerivAt_weightedRem {m δw Kh E : E3 × E3 → ℝ} {p : E3 × E3}
    (hm : DifferentiableAt ℝ m p) (hδ : DifferentiableAt ℝ δw p)
    (hK : DifferentiableAt ℝ Kh p) (hE : DifferentiableAt ℝ E p) :
    HasFDerivAt (weightedRem m δw Kh E)
      (m p • fderiv ℝ E p + E p • fderiv ℝ m p +
        (δw p • (fderiv ℝ Kh p + fderiv ℝ E p) + (Kh p + E p) • fderiv ℝ δw p)) p := by
  have h := (hm.hasFDerivAt.mul hE.hasFDerivAt).add
    (hδ.hasFDerivAt.mul (hK.hasFDerivAt.add hE.hasFDerivAt))
  exact h

/-- **W3b part b1: the weighted remainder in `ray_bounds_of_factor`'s form.** Per sheet, with
`d = |Z − Y|` and `ρ ≥ 0` the polynomial weight: if `|m| ≤ ε (1 + σ_m)`,
`‖Dm‖ ≤ ε (1 + σ_m)(1 + d⁻¹)`,
`|K̂| ≤ C ρ`, `‖DK̂‖ ≤ C ρ (1 + d⁻¹)`, `|E| ≤ C x d ρ`, `‖DE‖ ≤ C x ρ` (`0 ≤ x ≤ 1`) and the
named input `SheetWeightFullBounds δw σ x` (growth factor `σ ≥ 0`), then
`E_w = m E + δw (K̂ + E)` is `C¹` off the diagonal with `|E_w| ≤ C' x d w'` and
`‖DE_w‖ ≤ C' x w'`, where `w' = (1 + d)(1 + σ_m)(1 + σ) ρ` and `C' = 2 ε C + 3 C`: the hypotheses
`hEs`, `hE`, `hDE` of `ray_bounds_of_factor`, with a weight the Gaussian absorbs when `σ` grows
polynomially. -/
theorem weightedRem_bounds {m δw Kh E ρ : E3 × E3 → ℝ} {ε C x : ℝ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hρ : ∀ p : E3 × E3, 0 ≤ ρ p)
    (hms : ∀ p : E3 × E3, p.1 ≠ p.2 → ContDiffAt ℝ 1 m p)
    (hKs : ∀ p : E3 × E3, p.1 ≠ p.2 → ContDiffAt ℝ 1 Kh p)
    (hEs : ∀ p : E3 × E3, p.1 ≠ p.2 → ContDiffAt ℝ 1 E p)
    {σm : E3 × E3 → ℝ} (hσm : ∀ p : E3 × E3, 0 ≤ σm p)
    (hm : ∀ p : E3 × E3, p.1 ≠ p.2 → |m p| ≤ ε * (1 + σm p))
    (hDm : ∀ p : E3 × E3, p.1 ≠ p.2 →
      ‖fderiv ℝ m p‖ ≤ ε * (1 + σm p) * (1 + ‖p.1 - p.2‖⁻¹))
    (hK : ∀ p : E3 × E3, p.1 ≠ p.2 → |Kh p| ≤ C * ρ p)
    (hDK : ∀ p : E3 × E3, p.1 ≠ p.2 →
      ‖fderiv ℝ Kh p‖ ≤ C * ρ p * (1 + ‖p.1 - p.2‖⁻¹))
    (hE : ∀ p : E3 × E3, p.1 ≠ p.2 → |E p| ≤ C * x * ‖p.1 - p.2‖ * ρ p)
    (hDE : ∀ p : E3 × E3, p.1 ≠ p.2 → ‖fderiv ℝ E p‖ ≤ C * x * ρ p)
    {σ : E3 × E3 → ℝ} (hσ : ∀ p : E3 × E3, 0 ≤ σ p) (hδ : SheetWeightFullBounds δw σ x) :
    (∀ p : E3 × E3, p.1 ≠ p.2 → ContDiffAt ℝ 1 (weightedRem m δw Kh E) p) ∧
    (∀ p : E3 × E3, p.1 ≠ p.2 → |weightedRem m δw Kh E p| ≤
      (2 * ε * C + 3 * C) * x * ‖p.1 - p.2‖ * ((1 + ‖p.1 - p.2‖) * (1 + σm p) * (1 + σ p) * ρ p)) ∧
    (∀ p : E3 × E3, p.1 ≠ p.2 → ‖fderiv ℝ (weightedRem m δw Kh E) p‖ ≤
      (2 * ε * C + 3 * C) * x * ((1 + ‖p.1 - p.2‖) * (1 + σm p) * (1 + σ p) * ρ p)) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · exact ((hms p hp).mul (hEs p hp)).add ((hδ.smooth p hp).mul ((hKs p hp).add (hEs p hp)))
  · set d := ‖p.1 - p.2‖
    have hd : 0 ≤ d := norm_nonneg _
    have hr := hρ p
    have hs := hσ p
    have e1 := hm p hp
    have e2 := hE p hp
    have e3 := hδ.size p hp
    have e4 := hK p hp
    set e := ε * (1 + σm p) with he_def
    clear_value e
    have he : 0 ≤ e := by rw [he_def]; exact mul_nonneg hε (by linarith [hσm p])
    have hKE : |Kh p + E p| ≤ C * ρ p + C * x * d * ρ p :=
      (abs_add_le _ _).trans (add_le_add e4 e2)
    have hxd : x * d ≤ d := by nlinarith
    have hA : 0 ≤ x * d * ρ p := by positivity
    calc |weightedRem m δw Kh E p| ≤ |m p| * |E p| + |δw p| * |Kh p + E p| := by
          unfold weightedRem; rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ e * (C * x * d * ρ p) + (σ p * x * d) * (C * ρ p + C * x * d * ρ p) := by
          gcongr
      _ = x * d * ρ p * (e * C + C * σ p + C * σ p * (x * d)) := by ring
      _ ≤ x * d * ρ p * ((2 * e * C + 3 * C) * ((1 + d) * (1 + σ p))) := by
          gcongr
          have h1 : C * σ p * (x * d) ≤ C * σ p * d := by gcongr
          nlinarith [mul_nonneg he hC, mul_nonneg hC hs, mul_nonneg (mul_nonneg hC hs) hd,
            mul_nonneg (mul_nonneg he hC) hd, mul_nonneg (mul_nonneg he hC) hs,
            mul_nonneg (mul_nonneg (mul_nonneg he hC) hs) hd, mul_nonneg hC hd,
            mul_nonneg (mul_nonneg hC hs) hd]
      _ ≤ x * d * ρ p * ((2 * ε * C + 3 * C) * (1 + σm p) * ((1 + d) * (1 + σ p))) := by
          gcongr
          have h5 : (2 * ε * C + 3 * C) * (1 + σm p) = 2 * e * C + 3 * C + 3 * (C * σm p) := by
            rw [he_def]; ring
          rw [h5]; linarith [mul_nonneg hC (hσm p)]
      _ = _ := by ring
  · set d := ‖p.1 - p.2‖
    have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hp)
    have hd : 0 ≤ d := hd0.le
    have hr := hρ p
    have hs := hσ p
    have hdi : d * d⁻¹ = 1 := mul_inv_cancel₀ hd0.ne'
    have hD := (hasFDerivAt_weightedRem ((hms p hp).differentiableAt (by norm_num))
      ((hδ.smooth p hp).differentiableAt (by norm_num))
      ((hKs p hp).differentiableAt (by norm_num))
      ((hEs p hp).differentiableAt (by norm_num))).fderiv
    rw [hD]
    have e1 := hm p hp
    have e2 := hE p hp
    have e3 := hδ.size p hp
    have e4 := hK p hp
    have f1 := hDm p hp
    have f2 := hDE p hp
    have f3 := hδ.deriv p hp
    have f4 := hDK p hp
    set e := ε * (1 + σm p) with he_def
    clear_value e
    have he : 0 ≤ e := by rw [he_def]; exact mul_nonneg hε (by linarith [hσm p])
    have hKE : |Kh p + E p| ≤ C * ρ p + C * x * d * ρ p :=
      (abs_add_le _ _).trans (add_le_add e4 e2)
    have hDKE : ‖fderiv ℝ Kh p + fderiv ℝ E p‖ ≤ C * ρ p * (1 + d⁻¹) + C * x * ρ p :=
      (norm_add_le _ _).trans (add_le_add f4 f2)
    have t1 : ‖m p • fderiv ℝ E p‖ ≤ e * (C * x * ρ p) := by
      rw [norm_smul, Real.norm_eq_abs]; gcongr
    have t2 : ‖E p • fderiv ℝ m p‖ ≤ e * C * x * ρ p * (d + 1) := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |E p| * ‖fderiv ℝ m p‖ ≤ (C * x * d * ρ p) * (e * (1 + d⁻¹)) := by gcongr
        _ = e * C * x * ρ p * (d + d * d⁻¹) := by ring
        _ = _ := by rw [hdi]
    have t3 : ‖δw p • (fderiv ℝ Kh p + fderiv ℝ E p)‖ ≤
        C * σ p * x * ρ p * (d + 1) + C * σ p * x * ρ p * (x * d) := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |δw p| * ‖fderiv ℝ Kh p + fderiv ℝ E p‖
          ≤ (σ p * x * d) * (C * ρ p * (1 + d⁻¹) + C * x * ρ p) := by gcongr
        _ = C * σ p * x * ρ p * (d + d * d⁻¹) + C * σ p * x * ρ p * (x * d) := by ring
        _ = _ := by rw [hdi]
    have t4 : ‖(Kh p + E p) • fderiv ℝ δw p‖ ≤
        C * σ p * x * ρ p + C * σ p * x * ρ p * (x * d) := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |Kh p + E p| * ‖fderiv ℝ δw p‖ ≤ (C * ρ p + C * x * d * ρ p) * (σ p * x) := by
            gcongr
        _ = _ := by ring
    have hxd : x * d ≤ d := by nlinarith
    have hA : 0 ≤ C * σ p * x * ρ p := by positivity
    have hB : 0 ≤ e * C * x * ρ p := mul_nonneg (mul_nonneg (mul_nonneg he hC) hx0) hr
    have hxr : 0 ≤ C * x * ρ p := by positivity
    calc _ ≤ ‖m p • fderiv ℝ E p + E p • fderiv ℝ m p‖ +
          ‖δw p • (fderiv ℝ Kh p + fderiv ℝ E p) + (Kh p + E p) • fderiv ℝ δw p‖ :=
          norm_add_le _ _
      _ ≤ (‖m p • fderiv ℝ E p‖ + ‖E p • fderiv ℝ m p‖) +
          (‖δw p • (fderiv ℝ Kh p + fderiv ℝ E p)‖ + ‖(Kh p + E p) • fderiv ℝ δw p‖) :=
          add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ ≤ (e * (C * x * ρ p) + e * C * x * ρ p * (d + 1)) +
          ((C * σ p * x * ρ p * (d + 1) + C * σ p * x * ρ p * (x * d)) +
            (C * σ p * x * ρ p + C * σ p * x * ρ p * (x * d))) := by gcongr
      _ ≤ (e * (C * x * ρ p) + e * C * x * ρ p * (d + 1)) +
          ((C * σ p * x * ρ p * (d + 1) + C * σ p * x * ρ p * d) +
            (C * σ p * x * ρ p + C * σ p * x * ρ p * d)) := by gcongr
      _ ≤ (2 * e * C + 3 * C) * x * ((1 + d) * (1 + σ p) * ρ p) := by
          have : (e * (C * x * ρ p) + e * C * x * ρ p * (d + 1)) +
              ((C * σ p * x * ρ p * (d + 1) + C * σ p * x * ρ p * d) +
                (C * σ p * x * ρ p + C * σ p * x * ρ p * d)) =
              e * C * x * ρ p * (2 + d) + C * σ p * x * ρ p * (2 + 3 * d) := by ring
          rw [this]
          nlinarith [mul_nonneg hB hd, mul_nonneg hA hd, mul_nonneg hB hs,
            mul_nonneg (mul_nonneg hB hs) hd, mul_nonneg hxr hd, mul_nonneg hxr hs,
            mul_nonneg (mul_nonneg hxr hs) hd]
      _ ≤ _ := by
          have h3 : 0 ≤ x * ((1 + d) * (1 + σ p) * ρ p) := by positivity
          have h4 : 2 * e * C + 3 * C ≤ (2 * ε * C + 3 * C) * (1 + σm p) := by
            have h5 : (2 * ε * C + 3 * C) * (1 + σm p) = 2 * e * C + 3 * C + 3 * (C * σm p) := by
              rw [he_def]; ring
            rw [h5]; linarith [mul_nonneg hC (hσm p)]
          calc (2 * e * C + 3 * C) * x * ((1 + d) * (1 + σ p) * ρ p)
              = (2 * e * C + 3 * C) * (x * ((1 + d) * (1 + σ p) * ρ p)) := by ring
            _ ≤ (2 * ε * C + 3 * C) * (1 + σm p) * (x * ((1 + d) * (1 + σ p) * ρ p)) := by
                gcongr
            _ = _ := by ring

end MathlibExt.Analysis.Scattering.WeightedBoxFactor3D
