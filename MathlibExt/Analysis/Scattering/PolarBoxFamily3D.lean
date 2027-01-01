/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PolarBoxCover3D

/-!
# The polar box family of a chart (tensor rigidity box family, parts 3-4 and the bend floor)

`PolarBoxClass3D.chr_box_class` bounds the Christoffel symbols on every box from bounds on the
metric `G` over `Ψ₀(refSet)`, the image of a REFERENCE set under the `η = 0` chart. The class
(`TensorChartClass3D.ChartClass.Mem`) only bounds `G` on its collar `Ucol`, which contains the ball
`B(x₀, xext)`. This file supplies the link:

* `norm_uhat_sub_e0_le`: `‖û(w) − e₀‖ ≤ |y(w)|`.
* `norm_Ψ_sub_x₀_le`: `‖Ψ w − x₀‖ ≤ |x(w) − η| + (1 + d) r |y(w)|` (any `η`).
* `Ψ_refSet_subset_ball`: `Ψ₀(refSet r d η₀ X Ymax) ⊆ B(x₀, xext)` once
  `max η₀ X + 2 rhi Ymax < xext`.

No mathematical novelty is claimed.
-/

@[expose] public section

noncomputable section

/-- Instance search does not reach the norm on `E3 →L E3 →L ℝ` on its own (as in
`PolarBoxClass3D`). -/
noncomputable local instance instNACGBilPBF :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
  inferInstance

noncomputable local instance instNSBilPBF :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
  inferInstance

namespace MathlibExt.Analysis.Scattering.PolarBoxFamily3D

open Real
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (xc ρc Ψ s₀ x₀ uhat e uhat_apply
  lift_apply_zero norm_uhat ρc_eq)
open MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D (ynorm)
open MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D (refSet)

variable {O : E3 ≃ₗᵢ[ℝ] E3} {r d η : ℝ}

/-- `‖û(w) − e₀‖ ≤ |y(w)|`: `‖û − e₀‖² = 2(1 − (1 + |y|²)^{-1/2}) ≤ |y|²`. -/
theorem norm_uhat_sub_e0_le (w : E3) : ‖uhat w - e 0‖ ≤ ynorm w := by
  set Y := w 1 ^ 2 + w 2 ^ 2
  set q := √(1 + w 1 ^ 2 + w 2 ^ 2)
  have hq1 : 1 ≤ q := by rw [Real.one_le_sqrt]; nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]
  have hq2 : q ^ 2 = 1 + Y := by
    rw [Real.sq_sqrt (by positivity)]; ring
  have hu0 : uhat w 0 = q⁻¹ := by rw [uhat_apply, lift_apply_zero, mul_one]
  have hin : inner ℝ (uhat w) (e 0) = q⁻¹ := by
    rw [e, EuclideanSpace.inner_single_right]; simp [hu0]
  have he : ‖e 0‖ = 1 := by simp [e]
  have hsq : ‖uhat w - e 0‖ ^ 2 = 2 * (1 - q⁻¹) := by
    rw [norm_sub_sq_real, norm_uhat, he, hin]; ring
  have hle : 2 * (1 - q⁻¹) ≤ Y := by
    have : 1 - q⁻¹ = (q - 1) / q := by field_simp
    rw [this]
    have hq0 : 0 < q := by linarith
    rw [← mul_div_assoc, div_le_iff₀ hq0]
    have hY : Y = q ^ 2 - 1 := by linarith
    have e3 : Y * q - 2 * (q - 1) = (q - 1) * ((q + 1) * q - 2) := by rw [hY]; ring
    have h4 : 0 ≤ (q - 1) * ((q + 1) * q - 2) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  have hy : ynorm w ^ 2 = Y := by
    unfold ynorm; rw [Real.sq_sqrt (by positivity)]
  have h2 : ‖uhat w - e 0‖ ^ 2 ≤ ynorm w ^ 2 := by rw [hsq, hy]; exact hle
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1 h2

/-- **The chart stays near the pole**: `‖Ψ w − x₀‖ ≤ |x(w) − η| + (1 + d) r |y(w)|`, any `η`. -/
theorem norm_Ψ_sub_x₀_le (hr : 0 ≤ r) (hd : 0 ≤ d) (w : E3) :
    ‖Ψ O r d η w - x₀ O r‖ ≤ |xc r d η w - η| + (1 + d) * r * ynorm w := by
  have e1 : Ψ O r d η w - x₀ O r =
      O ((ρc r d η w - (1 + d) * r) • uhat w + ((1 + d) * r) • (uhat w - e 0)) := by
    simp only [Ψ, x₀, map_add, map_smul, map_sub]
    rw [sub_smul, smul_sub]
    module
  rw [e1, O.norm_map]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_uhat, mul_one,
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (1 + d) * r)]
  have hρ : ρc r d η w - (1 + d) * r = xc r d η w - η := by
    rw [ρc_eq]; simp only [s₀]; ring
  rw [hρ, Real.norm_eq_abs]
  gcongr
  exact norm_uhat_sub_e0_le w

/-- **The reference set lands in the collar ball**: `Ψ₀(refSet r d η₀ X Ymax) ⊆ B(x₀, xext)`
whenever `η₀ + X + 2 r Ymax < xext` (`d ≤ 1`). -/
theorem Ψ_refSet_subset_ball {η₀ X Ymax xext : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hη0 : 0 ≤ η₀) (hX : 0 ≤ X) (_hY : 0 ≤ Ymax) (hsmall : η₀ + X + 2 * r * Ymax < xext)
    {w : E3} (hw : w ∈ refSet r d η₀ X Ymax) :
    Ψ O r d 0 w ∈ Metric.ball (x₀ O r) xext := by
  obtain ⟨h1, h2, h3⟩ := hw
  rw [Metric.mem_ball, dist_eq_norm]
  refine lt_of_le_of_lt (norm_Ψ_sub_x₀_le (O := O) (η := 0) hr hd w) ?_
  rw [sub_zero]
  have hx : |xc r d 0 w| ≤ η₀ + X := by rw [abs_le]; constructor <;> linarith
  have hy : (1 + d) * r * ynorm w ≤ 2 * r * Ymax := by
    have : (1 + d) * r ≤ 2 * r := by nlinarith
    exact mul_le_mul this h3 (Real.sqrt_nonneg _) (by positivity)
  linarith

/-! ## Class constants for the Christoffel bounds (part 3) -/

section ChrClass

open MathlibExt.Analysis.Scattering.LocalInjectivity3D (ChartClass ChartAt)
open MathlibExt.Analysis.Scattering.BendPositivity3D (placeSig)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (chr pullMetric)

variable (K : ChartClass)

/-- The class lateral constant `σ_K = placeSig`. -/
def chrSig : ℝ := placeSig K.rlo K.rhi K.dlo K.l₂

/-- The linear part of the reference-set extent. -/
def chrA : ℝ := 1 + 3 / 2 * (1 + K.l₂) + 2 * K.rhi * (1 + K.l₂)

/-- **The reference height** `η₀ = min(1, rlo/2, (xext / (2(A + 2 rhi √σ)))²)`: every cap with
`η ≤ η₀` has its boxes' reference set inside the collar ball `B(x₀, xext)`. -/
def etaChr : ℝ :=
  min 1 (min (K.rlo / 2) ((K.xext / (2 * (chrA K + 2 * K.rhi * √(chrSig K)))) ^ 2))

/-- The reference height bound `X = (3/2)(1 + l₂) η₀` (covers `(3/2) x_j`). -/
def chrX : ℝ := 3 / 2 * (1 + K.l₂) * etaChr K

/-- The reference lateral bound `Y = √(σ η₀) + (1 + l₂) η₀` (covers `|y_j| + √2 x_j L`). -/
def chrY : ℝ := √(chrSig K * etaChr K) + (1 + K.l₂) * etaChr K

variable {K}

lemma chrSig_nonneg : 0 ≤ chrSig K := by
  unfold chrSig placeSig
  have := K.rlo_pos; have := K.dlo_pos; have := K.l₂_pos
  have : 0 ≤ K.rhi := K.rlo_pos.le.trans K.rlo_le
  positivity

lemma chrA_pos : 0 < chrA K := by
  unfold chrA; have := K.l₂_pos; have : 0 ≤ K.rhi := K.rlo_pos.le.trans K.rlo_le
  positivity

lemma etaChr_pos : 0 < etaChr K := by
  unfold etaChr
  have := K.xext_pos; have := chrA_pos (K := K); have := chrSig_nonneg (K := K)
  have : 0 ≤ K.rhi := K.rlo_pos.le.trans K.rlo_le
  refine lt_min one_pos (lt_min (by linarith [K.rlo_pos]) (by positivity))

lemma etaChr_le_one : etaChr K ≤ 1 := min_le_left _ _

lemma etaChr_le_half : etaChr K ≤ K.rlo / 2 := (min_le_right _ _).trans (min_le_left _ _)

lemma etaChr_lt : etaChr K < (1 + K.dlo) * K.rlo := by
  have := etaChr_le_half (K := K); have := K.rlo_pos; have := K.dlo_pos
  nlinarith

lemma chrX_nonneg : 0 ≤ chrX K := by
  unfold chrX; have := etaChr_pos (K := K); have := K.l₂_pos; positivity

lemma chrY_nonneg : 0 ≤ chrY K := by
  unfold chrY; have := etaChr_pos (K := K); have := K.l₂_pos; positivity

/-- **The reference set fits the collar ball**: `η₀ + X + 2 rhi Y < xext`. -/
theorem refSet_small : etaChr K + chrX K + 2 * K.rhi * chrY K < K.xext := by
  set e := etaChr K
  set σ := chrSig K
  set A := chrA K
  have he := etaChr_pos (K := K)
  have he1 : e ≤ 1 := etaChr_le_one
  have hσ := chrSig_nonneg (K := K)
  have hA := chrA_pos (K := K)
  have hrhi : 0 ≤ K.rhi := K.rlo_pos.le.trans K.rlo_le
  have hx := K.xext_pos
  set q := K.xext / (2 * (A + 2 * K.rhi * √σ))
  have hq : 0 ≤ q := by positivity
  have heq : e ≤ q ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hse : √e ≤ q := by
    rw [show q = √(q ^ 2) from (Real.sqrt_sq hq).symm]; exact Real.sqrt_le_sqrt heq
  have hee : e ≤ √e := by
    have h := Real.sqrt_le_sqrt (show e ^ 2 ≤ e by nlinarith)
    rwa [Real.sqrt_sq he.le] at h
  have hsum : e + chrX K + 2 * K.rhi * chrY K = A * e + 2 * K.rhi * √σ * √e := by
    simp only [chrX, chrY, A, chrA, e, σ]
    rw [Real.sqrt_mul hσ]; ring
  rw [hsum]
  have hB : 0 < A + 2 * K.rhi * √σ := by positivity
  have hq2 : (A + 2 * K.rhi * √σ) * q = K.xext / 2 := by
    simp only [q]; field_simp
  calc A * e + 2 * K.rhi * √σ * √e ≤ A * √e + 2 * K.rhi * √σ * √e := by gcongr
    _ = (A + 2 * K.rhi * √σ) * √e := by ring
    _ ≤ (A + 2 * K.rhi * √σ) * q := by gcongr
    _ < K.xext := by rw [hq2]; linarith

end ChrClass

/-! ## The class Christoffel constants `X0K`, `X1K` -/

section ChrConst

open MathlibExt.Analysis.Scattering.LocalInjectivity3D (ChartClass ChartAt)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (chr pullMetric Form3D)
open MathlibExt.Analysis.Scattering.CollarChristoffelBounds3D (chr_bounds_class)

variable (K : ChartClass)

/-- CC1's class chart constants `D₁, D₂, D₃, σ` at the reference parameters
`(rlo, rhi, dlo, dhi, η₀, X, Y)` of `K`. -/
lemma chrData : ∃ D1 D2 D3 σ : ℝ, 0 ≤ D1 ∧ 0 ≤ D2 ∧ 0 ≤ D3 ∧ 0 < σ ∧
      ∀ {B cG : ℝ}, 0 ≤ B → 0 < cG →
      ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r d : ℝ), r ∈ Set.Icc K.rlo K.rhi → d ∈ Set.Icc K.dlo K.dhi →
      ∀ G : Form3D, ContDiff ℝ 3 G → (∀ z, IsCoercive (G z)) →
        (∀ w ∈ refSet r d (etaChr K) (chrX K) (chrY K), ∀ x y,
          |G (Ψ O r d 0 w) x y| ≤ B * ‖x‖ * ‖y‖) →
        (∀ w ∈ refSet r d (etaChr K) (chrX K) (chrY K), ∀ v x y,
          |fderiv ℝ G (Ψ O r d 0 w) v x y| ≤ B * ‖v‖ * ‖x‖ * ‖y‖) →
        (∀ w ∈ refSet r d (etaChr K) (chrX K) (chrY K), ∀ v' v x y,
          |fderiv ℝ (fderiv ℝ G) (Ψ O r d 0 w) v' v x y| ≤ B * ‖v'‖ * ‖v‖ * ‖x‖ * ‖y‖) →
        (∀ w ∈ refSet r d (etaChr K) (chrX K) (chrY K), ∀ x,
          cG * ‖x‖ ^ 2 ≤ G (Ψ O r d 0 w) x x) →
        ∀ η, 0 ≤ η → η ≤ etaChr K → ∀ w : E3, 0 ≤ xc r d η w → xc r d η w ≤ chrX K →
          ynorm w ≤ chrY K → ∀ m i j,
          |chr (pullMetric O r d η G) w m i j| ≤
            MathlibExt.Analysis.Scattering.CollarChristoffelBounds3D.X0 B cG D1 D2 σ ∧
          ‖fderiv ℝ (fun z => chr (pullMetric O r d η G) z m i j) w‖ ≤
            MathlibExt.Analysis.Scattering.CollarChristoffelBounds3D.X1 B cG D1 D2 D3 σ :=
  chr_bounds_class (rhi := K.rhi) (dhi := K.dhi) K.rlo_pos K.dlo_pos.le etaChr_pos.le etaChr_lt
    chrX_nonneg

/-- **The class Christoffel constant `X0K`** (N3, REVIEW_1783_FAMILY F1): one number per class. -/
def X0K : ℝ :=
  MathlibExt.Analysis.Scattering.CollarChristoffelBounds3D.X0 K.B K.cG (chrData K).choose
    (chrData K).choose_spec.choose (chrData K).choose_spec.choose_spec.choose_spec.choose

/-- **The class constant `X1K`**. -/
def X1K : ℝ :=
  MathlibExt.Analysis.Scattering.CollarChristoffelBounds3D.X1 K.B K.cG (chrData K).choose
    (chrData K).choose_spec.choose (chrData K).choose_spec.choose_spec.choose
    (chrData K).choose_spec.choose_spec.choose_spec.choose

variable {K}

/-- **The class Christoffel bounds at a chart** (part 3): for a chart of the class with
`η ≤ η₀ = etaChr K`, at every point with `0 ≤ x ≤ X`, `|y| ≤ Y`, `|Γ| ≤ X0K` and `‖DΓ‖ ≤ X1K`. -/
theorem chr_pt_class (c : ChartAt K) (hη : c.η ≤ etaChr K) :
    ∀ w : E3, 0 ≤ xc c.rr c.d c.η w → xc c.rr c.d c.η w ≤ chrX K → ynorm w ≤ chrY K →
      ∀ m i j, |chr (pullMetric c.O c.rr c.d c.η c.G) w m i j| ≤ X0K K ∧
        ‖fderiv ℝ (fun z => chr (pullMetric c.O c.rr c.d c.η c.G) z m i j) w‖ ≤ X1K K := by
  obtain ⟨_, _, _, _, h⟩ := (chrData K).choose_spec.choose_spec.choose_spec.choose_spec
  have hm := c.mem
  have hr0 : 0 ≤ c.rr := hm.rr_pos.le
  have hd0 : 0 ≤ c.d := hm.d_pos.le
  have hball : ∀ w ∈ refSet c.rr c.d (etaChr K) (chrX K) (chrY K),
      Ψ c.O c.rr c.d 0 w ∈ c.Ucol := fun w hw =>
    hm.collar_ball (Ψ_refSet_subset_ball hr0 hd0 hm.d_le_one etaChr_pos.le chrX_nonneg
      chrY_nonneg (lt_of_le_of_lt (by
        have : 2 * c.rr * chrY K ≤ 2 * K.rhi * chrY K :=
          mul_le_mul_of_nonneg_right (by linarith [hm.rr_mem.2]) chrY_nonneg
        linarith) refSet_small) hw)
  have hG0 : ∀ w ∈ refSet c.rr c.d (etaChr K) (chrX K) (chrY K), ∀ x y,
      |c.G (Ψ c.O c.rr c.d 0 w) x y| ≤ K.B * ‖x‖ * ‖y‖ := by
    intro w hw x y
    have hB := hm.c4 _ (hball w hw) 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero] at hB
    rw [← Real.norm_eq_abs]
    calc ‖c.G (Ψ c.O c.rr c.d 0 w) x y‖ ≤ ‖c.G (Ψ c.O c.rr c.d 0 w) x‖ * ‖y‖ :=
          (c.G _ x).le_opNorm y
      _ ≤ ‖c.G (Ψ c.O c.rr c.d 0 w)‖ * ‖x‖ * ‖y‖ := by
          gcongr; exact (c.G _).le_opNorm x
      _ ≤ K.B * ‖x‖ * ‖y‖ := by gcongr
  have hG1 : ∀ w ∈ refSet c.rr c.d (etaChr K) (chrX K) (chrY K), ∀ v x y,
      |fderiv ℝ c.G (Ψ c.O c.rr c.d 0 w) v x y| ≤ K.B * ‖v‖ * ‖x‖ * ‖y‖ := by
    intro w hw v x y
    have hB := hm.c4 _ (hball w hw) 1 (by norm_num)
    rw [norm_iteratedFDeriv_one] at hB
    rw [← Real.norm_eq_abs]
    generalize Ψ c.O c.rr c.d 0 w = z at hB ⊢
    calc ‖fderiv ℝ c.G z v x y‖ ≤ ‖fderiv ℝ c.G z v x‖ * ‖y‖ := (fderiv ℝ c.G z v x).le_opNorm y
      _ ≤ ‖fderiv ℝ c.G z v‖ * ‖x‖ * ‖y‖ := by
          gcongr; exact (fderiv ℝ c.G z v).le_opNorm x
      _ ≤ ‖fderiv ℝ c.G z‖ * ‖v‖ * ‖x‖ * ‖y‖ := by
          gcongr; exact (fderiv ℝ c.G z).le_opNorm v
      _ ≤ K.B * ‖v‖ * ‖x‖ * ‖y‖ := by gcongr
  have hG2 : ∀ w ∈ refSet c.rr c.d (etaChr K) (chrX K) (chrY K), ∀ v' v x y,
      |fderiv ℝ (fderiv ℝ c.G) (Ψ c.O c.rr c.d 0 w) v' v x y| ≤
        K.B * ‖v'‖ * ‖v‖ * ‖x‖ * ‖y‖ := by
    intro w hw v' v x y
    have hB := hm.c4 _ (hball w hw) 2 (by norm_num)
    generalize Ψ c.O c.rr c.d 0 w = z at hB ⊢
    have e2 : fderiv ℝ (fderiv ℝ c.G) z v' v = iteratedFDeriv ℝ 2 c.G z ![v', v] := by
      rw [iteratedFDeriv_two_apply]; rfl
    rw [← Real.norm_eq_abs, e2]
    calc ‖iteratedFDeriv ℝ 2 c.G z ![v', v] x y‖ ≤ ‖iteratedFDeriv ℝ 2 c.G z ![v', v] x‖ * ‖y‖ :=
          (iteratedFDeriv ℝ 2 c.G z ![v', v] x).le_opNorm y
      _ ≤ ‖iteratedFDeriv ℝ 2 c.G z ![v', v]‖ * ‖x‖ * ‖y‖ := by
          gcongr; exact (iteratedFDeriv ℝ 2 c.G z ![v', v]).le_opNorm x
      _ ≤ ‖iteratedFDeriv ℝ 2 c.G z‖ * (∏ i, ‖(![v', v] : Fin 2 → E3) i‖) * ‖x‖ * ‖y‖ := by
          gcongr; exact (iteratedFDeriv ℝ 2 c.G z).le_opNorm _
      _ ≤ K.B * ‖v'‖ * ‖v‖ * ‖x‖ * ‖y‖ := by
          rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          have : 0 ≤ ‖v'‖ * ‖v‖ := by positivity
          calc ‖iteratedFDeriv ℝ 2 c.G z‖ * (‖v'‖ * ‖v‖) * ‖x‖ * ‖y‖
              ≤ K.B * (‖v'‖ * ‖v‖) * ‖x‖ * ‖y‖ := by gcongr
            _ = K.B * ‖v'‖ * ‖v‖ * ‖x‖ * ‖y‖ := by ring
  have hGc : ∀ w ∈ refSet c.rr c.d (etaChr K) (chrX K) (chrY K), ∀ x,
      K.cG * ‖x‖ ^ 2 ≤ c.G (Ψ c.O c.rr c.d 0 w) x x := fun w hw x =>
    hm.coercive _ (hball w hw) x
  have key := h K.B_nonneg K.cG_pos c.O c.rr c.d hm.rr_mem hm.d_mem c.G
    (hm.smooth.of_le (by norm_num)) hm.metric.coercive hG0 hG1 hG2 hGc c.η c.η_pos.le hη
  exact key

end ChrConst

/-! ## The assembled family (part 4) -/

section Family

open MeasureTheory
open MathlibExt.Analysis.Scattering.LocalInjectivity3D (ChartClass ChartAt)
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (Sym6)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (chr pullMetric Form3D region)
open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D (polarBox boxSet BoxScalar PolarBoxData
  a1C a2C bC)
open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.PolarBoxData (ofPointwise)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (wSq halfWeight)
open MathlibExt.Analysis.Scattering.BoxDataTransport3D (sT)
open MathlibExt.Analysis.Scattering.BoxChainPolar3D (PolarBoxFamily polarAff polarAff_map
  s_eq_of_place)
open MathlibExt.Analysis.Scattering.BendPositivity3D (budK1 budK2 placeP placeSig etaY
  etaChClass bumpBox contDiff_bumpBox abs_bumpBox_le exists_fderiv_bumpBox_le
  mem_boxSet_of_bumpBox_ne bumpBox_eq_one polarBox_mem_region_class xc_le_of_region
  ρc_le_of_region abs_add_abs_sq_le)
open MathlibExt.Analysis.Scattering.PolarBoxOne3D (phi0 psi0 phi0_mul_psi0 famUnit famUnit_pos
  famUnit_le_lat famUnit_le_eighth)
open MathlibExt.Analysis.Scattering.PolarBoxCover3D (rowT ctrOf xc_ctrOf rowT_pos
  exists_ctr_cover ctr_level_class ovlFinset ovlNum card_ovlFinset_le mem_ovlFinset
  lat_sum_sq_le_class)

/-- Component `i` of an `L²` `Sym6` field, as an `L²` scalar. -/
def comp (i : Fin 6) : Lp Sym6 2 (volume : Measure E3) →L[ℂ] Lp ℂ 2 (volume : Measure E3) :=
  (EuclideanSpace.proj (𝕜 := ℂ) i).compLpL 2 volume

/-- **N1: the box-coordinate `H¹` norm** (the weight `h1LocErr_of_lower` bounds, `λ = 1`). -/
def boxH1 (v : Lp Sym6 2 (volume : Measure E3)) : ℝ :=
  √(∑ i, wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ (comp i v)))

variable (K : ChartClass)

/-- **The box unit** of the family (H2, pinned): `famUnit λ_w l₂`. -/
def famL : ℝ := famUnit K.lw K.l₂

lemma famL_pos : 0 < famL K := famUnit_pos K.lw_pos K.l₂_pos.le

/-- The class gradient bound of the inner bump `φ₀`. -/
def GφK : ℝ := (exists_fderiv_bumpBox_le (a := famL K / 2) (b := 3 * famL K / 4)
  (by have := famL_pos K; positivity) (by have := famL_pos K; linarith)).choose

/-- The class gradient bound of the outer bump `ψ₀`. -/
def GψK : ℝ := (exists_fderiv_bumpBox_le (a := 3 * famL K / 4) (b := famL K)
  (by have := famL_pos K; positivity) (by have := famL_pos K; linarith)).choose

/-- The placement budget constants at the class (`T = 1 + l₂`, `P = placeP`, `R = rlo/2`). -/
def famK1 : ℝ := budK1 (1 + K.l₂) (famL K) (placeP K.rhi K.l₂) (K.rlo / 2)
def famK2 : ℝ := budK2 (1 + K.l₂) (famL K) (placeP K.rhi K.l₂) (K.rlo / 2)
/-- The room `ε/2 = rlo λ_w / 12`. -/
def famEps : ℝ := K.rlo * K.lw / 6 / 2

/-- **The placement smallness** (REVIEW_1783_FAMILY F2): `η K₁ ≤ ε/2`, `K₂² σ η ≤ (ε/2)²`,
`4 (1 + l₂) η L ≤ 1` and `λ_w η ≤ rlo`, each as an explicit `η` threshold. F-free. -/
def etaPlace : ℝ :=
  min (min (famEps K / (famK1 K + 1))
      (famEps K ^ 2 / (famK2 K ^ 2 * placeSig K.rlo K.rhi K.dlo K.l₂ + 1)))
    (min (1 / (4 * (1 + K.l₂) * famL K + 1)) (K.rlo / (K.lw + 1)))

/-- **The family's height threshold** (F-free, REVIEW_1783_FAMILY F2). -/
def famEta : ℝ :=
  min (min K.ηbar (etaChClass K.toChartClass))
    (min (min (etaY K.rlo K.dlo K.l₂) (K.rlo / 2)) (min (etaPlace K) (etaChr K)))

/-- The coefficient bound `A = (3/2) placeP X0K` (K2B `ε₀ = m/(32 A)`). -/
def famA : ℝ := 3 / 2 * (placeP K.rhi K.l₂ * X0K K)

variable {K}

lemma le_of_le_div_add_one {η a b : ℝ} (hη : 0 ≤ η) (hb : 0 ≤ b) (h : η ≤ a / (b + 1)) :
    η * b ≤ a := by
  have h' := (le_div_iff₀ (by linarith : 0 < b + 1)).1 h
  nlinarith

/-- What `η ≤ famEta K` gives. -/
theorem famEta_facts {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ famEta K) :
    η * famK1 K ≤ famEps K ∧
    famK2 K ^ 2 * (placeSig K.rlo K.rhi K.dlo K.l₂ * η) ≤ famEps K ^ 2 ∧
    4 * ((1 + K.l₂) * η) * famL K ≤ 1 ∧ K.lw * η ≤ K.rlo ∧
    η ≤ etaY K.rlo K.dlo K.l₂ ∧ η ≤ K.rlo / 2 ∧ η ≤ etaChr K := by
  have hl := K.l₂_pos
  have hL := famL_pos K
  have hσ : 0 ≤ placeSig K.rlo K.rhi K.dlo K.l₂ := chrSig_nonneg (K := K)
  have hP : η ≤ etaPlace K :=
    hη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hK1 : 0 ≤ famK1 K := by
    unfold famK1 budK1 placeP
    have : 0 ≤ K.rhi := K.rlo_pos.le.trans K.rlo_le
    have := K.rlo_pos
    positivity
  refine ⟨le_of_le_div_add_one hη0 hK1
      (hP.trans ((min_le_left _ _).trans (min_le_left _ _))), ?_, ?_, ?_,
    hη.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
    hη.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))),
    hη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  · have := le_of_le_div_add_one hη0 (by positivity)
      (hP.trans ((min_le_left _ _).trans (min_le_right _ _)))
    nlinarith
  · have := le_of_le_div_add_one hη0 (by positivity)
      (hP.trans ((min_le_right _ _).trans (min_le_left _ _)))
    nlinarith
  · have := le_of_le_div_add_one hη0 K.lw_pos.le
      (hP.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith

/-- **Non-vacuity of the height threshold**: under the class's `D` ceiling (the hypothesis
`etaChClass` needs), `famEta K > 0`, so `c.η ≤ famEta K` is satisfiable. -/
theorem famEta_pos (hK : MathlibExt.Analysis.Scattering.BendPositivity3D.DCeiling
    K.toChartClass) : 0 < famEta K := by
  have hl := K.l₂_pos
  have hL := famL_pos K
  have hr := K.rlo_pos
  have hw := K.lw_pos
  have hσ : 0 ≤ placeSig K.rlo K.rhi K.dlo K.l₂ := chrSig_nonneg (K := K)
  have hK1 : 0 ≤ famK1 K := by
    unfold famK1 budK1 placeP
    have : 0 ≤ K.rhi := K.rlo_pos.le.trans K.rlo_le
    positivity
  have hE : 0 < famEps K := by unfold famEps; positivity
  have hP : 0 < etaPlace K := by
    unfold etaPlace
    refine lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  exact lt_min (lt_min K.ηbar_pos
      (MathlibExt.Analysis.Scattering.BendPositivity3D.etaChClass_pos hK))
    (lt_min (lt_min (MathlibExt.Analysis.Scattering.BendPositivity3D.etaY_pos hr K.dlo_pos hl.le)
      (by positivity)) (lt_min hP (etaChr_pos (K := K))))

/-- The set the family must cover (RULING_LATERAL 00:27Z): `U_lat ∩ {x ≤ δ}`. -/
def famSet (c : ChartAt K) (δ : ℝ) : Set E3 :=
  {w | w ∈ c.ch.region ∧ ‖Ψ c.O c.rr c.d c.η w‖ < c.rr + (K.l₂ - K.lw / 3) * c.η ∧
    xc c.rr c.d c.η w ≤ δ}

/-- **What the consumers need of the family** (REVIEW_1783_FAMILY F1: every constant is a class
def, fixed before the chart). The bend floor is a separate theorem (`exists_family_bend`): it
needs the shell foliation. -/
structure FamilyFacts {c : ChartAt K} {F : ℝ} (P : PolarBoxFamily c F) (δ : ℝ) : Prop where
  countable : Countable P.ι
  covers : ∀ w ∈ famSet c δ, ∃ j, (P.box j).χ w = 1
  overlap : ∀ w, {j | P.ψ₀ ((P.box j).B.inv w) ≠ 0}.ncard ≤ ovlNum
  overlap_fin : ∀ w, {j | P.ψ₀ ((P.box j).B.inv w) ≠ 0}.Finite
  x_small : ∀ j, xc c.rr c.d c.η (P.ctr j) ≤ 2 * δ
  L_eq : P.L = famL K
  unit_le : P.L ≤ K.lw / (3 * (1 + K.l₂))
  q_eq : P.q = K.r - 2
  h1_pin : ∀ j v, P.h1L2 j v = boxH1 v
  X0_eq : P.X0 = X0K K
  X1_eq : P.X1 = X1K K
  Gφ_eq : P.Gφ = GφK K
  Gψ_eq : P.Gψ = GψK K
  coef_le : ∀ j, |a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (P.ctr j)| +
    |a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (P.ctr j)| +
    |bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (P.ctr j)| ≤ famA K

/-- The grid indices the family keeps: centre in the region at level `< r + (l₂ − λ/6) η`
(`U_lat⁺`) and height `≤ 2δ`. -/
def Good (c : ChartAt K) (δ : ℝ) (k : ℕ × ℤ × ℤ) : Prop :=
  ctrOf c.rr c.d c.η (famL K) k ∈ region c.O c.rr c.d c.η (K.l₂ * c.η) ∧
    ‖Ψ c.O c.rr c.d c.η (ctrOf c.rr c.d c.η (famL K) k)‖ <
      c.rr + K.l₂ * c.η - K.lw * c.η / 6 ∧
    xc c.rr c.d c.η (ctrOf c.rr c.d c.η (famL K) k) ≤ 2 * δ

lemma Good.row_pos {c : ChartAt K} {δ : ℝ} {k : ℕ × ℤ × ℤ} (hk : Good c δ k) : 0 < k.1 := by
  rcases Nat.eq_zero_or_pos k.1 with h | h
  · exfalso
    have h0 : rowT (famL K) k.1 = 0 := by simp [rowT, h]
    have := hk.1.1
    rw [xc_ctrOf c.s₀_pos k (by rw [h0])] at this
    linarith
  · exact h

lemma Good.xc_eq {c : ChartAt K} {δ : ℝ} {k : ℕ × ℤ × ℤ} (hk : Good c δ k) :
    xc c.rr c.d c.η (ctrOf c.rr c.d c.η (famL K) k) = rowT (famL K) k.1 :=
  xc_ctrOf c.s₀_pos k (rowT_pos (famL_pos K) hk.row_pos).le

lemma Good.boxScalar {c : ChartAt K} {δ : ℝ} (hη : c.η ≤ famEta K) {k : ℕ × ℤ × ℤ}
    (hk : Good c δ k) :
    BoxScalar (ρc c.rr c.d c.η (ctrOf c.rr c.d c.η (famL K) k))
      (xc c.rr c.d c.η (ctrOf c.rr c.d c.η (famL K) k)) (famL K) := by
  have hf := famEta_facts c.η_pos.le hη
  have hx := xc_le_of_region (O := c.O) c.mem.rr_pos.le c.mem.d_pos.le c.s₀_pos hk.1
  refine ⟨hk.1.1, ?_, (famL_pos K).le, ?_⟩
  · rw [ρc_eq]; linarith [c.s₀_pos]
  · have : 4 * xc c.rr c.d c.η (ctrOf c.rr c.d c.η (famL K) k) * famL K ≤
        4 * ((1 + K.l₂) * c.η) * famL K := by
      have := famL_pos K
      gcongr; linarith
    linarith [hf.2.2.1]

end Family

section FamilyMain

open MeasureTheory
open MathlibExt.Analysis.Scattering.LocalInjectivity3D (ChartClass ChartAt)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (chr pullMetric Form3D region)
open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D (polarBox boxSet BoxScalar PolarBoxData)
open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.PolarBoxData (ofPointwise)
open MathlibExt.Analysis.Scattering.BoxDataTransport3D (sT AffBox)
open MathlibExt.Analysis.Scattering.BoxChainPolar3D (PolarBoxFamily polarAff polarAff_map
  s_eq_of_place)
open MathlibExt.Analysis.Scattering.BendPositivity3D (placeP placeSig contDiff_bumpBox
  exists_fderiv_bumpBox_le abs_bumpBox_le mem_boxSet_of_bumpBox_ne bumpBox_eq_one
  polarBox_mem_region_class
  xc_le_of_region ρc_le_of_region abs_add_abs_sq_le coef_le)
open MathlibExt.Analysis.Scattering.PolarBoxOne3D (phi0 psi0 phi0_mul_psi0 famUnit_le_lat)
open MathlibExt.Analysis.Scattering.PolarBoxCover3D (rowT ctrOf xc_ctrOf rowT_pos
  exists_ctr_cover ctr_level_class ovlFinset ovlNum card_ovlFinset_le mem_ovlFinset
  lat_sum_sq_le_class)

variable {K : ChartClass}

lemma GφK_spec : ∀ Z, ‖fderiv ℝ (phi0 (famL_pos K)) Z‖ ≤ GφK K :=
  (exists_fderiv_bumpBox_le (a := famL K / 2) (b := 3 * famL K / 4)
    (by have := famL_pos K; positivity) (by have := famL_pos K; linarith)).choose_spec

lemma GψK_spec : ∀ Z, ‖fderiv ℝ (psi0 (famL_pos K)) Z‖ ≤ GψK K :=
  (exists_fderiv_bumpBox_le (a := 3 * famL K / 4) (b := famL K)
    (by have := famL_pos K; positivity) (by have := famL_pos K; linarith)).choose_spec

/-- Placement of every kept box (`polarBox_mem_region_class` at the class constants). -/
theorem Good.place {c : ChartAt K} {δ : ℝ} (hη : c.η ≤ famEta K) {k : ℕ × ℤ × ℤ}
    (hk : Good c δ k) :
    ∀ Z ∈ boxSet (famL K), polarBox c.rr c.d c.η (ctrOf c.rr c.d c.η (famL K) k) Z ∈
      c.ch.region := by
  have hf := famEta_facts c.η_pos.le hη
  have hm := c.mem
  intro Z hZ
  exact polarBox_mem_region_class K.rlo_pos hm.rr_mem.1 hm.rr_mem.2 K.dlo_pos hm.d_mem.1
    hm.d_le_one K.l₂_pos.le K.lw_pos.le (famL_pos K).le c.η_pos.le hf.2.2.2.2.1
    hf.2.2.2.2.2.1 (by nlinarith [hf.2.2.2.1, hm.rr_mem.1, K.lw_pos, K.rlo_pos])
    hf.2.2.1 hf.1 hf.2.1
    hk.1 hk.2.1 hZ

/-- The lateral size of a kept centre: `|y_c| ≤ √(σ η)`. -/
lemma ynorm_le_of_region {c : ChartAt K} (hη : c.η ≤ famEta K) {w : E3}
    (hw : w ∈ region c.O c.rr c.d c.η (K.l₂ * c.η)) :
    ynorm w ≤ √(chrSig K * c.η) := by
  have hf := famEta_facts c.η_pos.le hη
  have hm := c.mem
  have hS := lat_sum_sq_le_class (O := c.O) K.rlo_pos hm.rr_mem.1 hm.rr_mem.2 K.dlo_pos
    hm.d_mem.1 hm.d_le_one K.l₂_pos.le c.η_pos.le hf.2.2.2.2.1 hf.2.2.2.2.2.1 hw
  have h1 : ynorm w ≤ |w 1| + |w 2| := by
    unfold ynorm
    rw [show |w 1| + |w 2| = √((|w 1| + |w 2|) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_abs (w 1), sq_abs (w 2), abs_nonneg (w 1), abs_nonneg (w 2)]
  refine h1.trans (Real.le_sqrt_of_sq_le ?_)
  simpa [chrSig] using hS

/-- The `PolarBoxData` of every kept box, with the CLASS constants `X0K, X1K, GφK, GψK`. -/
theorem Good.data {c : ChartAt K} {δ : ℝ} (hη : c.η ≤ famEta K) {k : ℕ × ℤ × ℤ}
    (hk : Good c δ k) :
    PolarBoxData c.O c.rr c.d c.η c.G (ctrOf c.rr c.d c.η (famL K) k) (famL K) (K.r - 2)
      ((polarAff (hk.boxScalar hη)).jac ^ (1 / 2 : ℝ)) (X0K K) (X1K K) (GφK K) (GψK K)
      (sT c.ch K.r (polarAff (hk.boxScalar hη))) (phi0 (famL_pos K)) (psi0 (famL_pos K)) := by
  have hf := famEta_facts c.η_pos.le hη
  have hb := hk.boxScalar hη
  have hx := xc_le_of_region (O := c.O) c.mem.rr_pos.le c.mem.d_pos.le c.s₀_pos hk.1
  have hηc : c.η ≤ etaChr K := hf.2.2.2.2.2.2
  have hL := famL_pos K
  have hL8 : famL K ≤ 1 / 8 := MathlibExt.Analysis.Scattering.PolarBoxOne3D.famUnit_le_eighth _ _
  refine ofPointwise hb (Real.rpow_pos_of_pos (polarAff hb).jac_pos _).ne'
    (s_eq_of_place hb (hk.place hη)) (X := chrX K) (Ymax := chrY K) ?_ ?_
    (chr_pt_class c hηc)
    ((contDiff_bumpBox _ _).of_le (by simp)) (abs_bumpBox_le _ _)
    GφK_spec ((contDiff_bumpBox _ _).of_le (by simp)) (abs_bumpBox_le _ _)
    GψK_spec (fun Z h => mem_boxSet_of_bumpBox_ne _ _ h) (phi0_mul_psi0 hL)
  · unfold chrX
    have : xc c.rr c.d c.η (ctrOf c.rr c.d c.η (famL K) k) ≤ (1 + K.l₂) * etaChr K := by
      have := K.l₂_pos
      nlinarith
    linarith
  · have hy := ynorm_le_of_region hη hk.1
    have hy2 : √(chrSig K * c.η) ≤ √(chrSig K * etaChr K) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hηc chrSig_nonneg)
    have hs2 : √2 ≤ 2 := by
      rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hxp := hk.1.1
    have h3 : √2 * xc c.rr c.d c.η (ctrOf c.rr c.d c.η (famL K) k) * famL K ≤
        (1 + K.l₂) * etaChr K := by
      have hx' : xc c.rr c.d c.η (ctrOf c.rr c.d c.η (famL K) k) ≤ (1 + K.l₂) * etaChr K := by
        have := K.l₂_pos; nlinarith
      have h0 : 0 ≤ √2 := Real.sqrt_nonneg _
      calc √2 * xc c.rr c.d c.η (ctrOf c.rr c.d c.η (famL K) k) * famL K
          ≤ 2 * ((1 + K.l₂) * etaChr K) * (1 / 8) := by
            apply mul_le_mul (mul_le_mul hs2 hx' hxp.le (by norm_num)) hL8 hL.le (by
              have := K.l₂_pos; have := etaChr_pos (K := K); positivity)
        _ ≤ (1 + K.l₂) * etaChr K := by
            have := K.l₂_pos; have := etaChr_pos (K := K); nlinarith
    unfold chrY
    linarith

end FamilyMain

section Exists

open MathlibExt.Analysis.Scattering.LocalInjectivity3D (ChartClass ChartAt)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (region)
open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D (polarBox boxSet)
open MathlibExt.Analysis.Scattering.BoxDataTransport3D (AffBox)
open MathlibExt.Analysis.Scattering.BoxChainPolar3D (PolarBoxFamily polarAff polarAff_map)
open MathlibExt.Analysis.Scattering.BendPositivity3D (placeP contDiff_bumpBox
  mem_boxSet_of_bumpBox_ne bumpBox_eq_one ρc_le_of_region coef_le xc_le_of_region)
open MathlibExt.Analysis.Scattering.PolarBoxOne3D (phi0 psi0 famUnit_le_lat)
open MathlibExt.Analysis.Scattering.PolarBoxCover3D (rowT ctrOf xc_ctrOf rowT_pos exists_ctr_cover
  ctr_level_class
  ovlFinset ovlNum card_ovlFinset_le mem_ovlFinset)

variable {K : ChartClass}

/-- **The concrete polar box family of a chart** (parts 1-4 assembled): kept grid centres,
`L = famL K`, `q = K.r − 2`, class constants `X0K, X1K, GφK, GψK`, `h1 = boxH1`. -/
@[reducible] def family (c : ChartAt K) (hη : c.η ≤ famEta K) (F : ℝ) (hF : 0 < F) (δ : ℝ) :
    PolarBoxFamily c F where
  ι := {k : ℕ × ℤ × ℤ // Good c δ k}
  hF := hF
  φ₀ := phi0 (famL_pos K)
  ψ₀ := psi0 (famL_pos K)
  hφ₀ := contDiff_bumpBox _ _
  L := famL K
  q := K.r - 2
  σ j := (polarAff (j.2.boxScalar hη)).jac ^ (1 / 2 : ℝ)
  X0 := X0K K
  X1 := X1K K
  Gφ := GφK K
  Gψ := GψK K
  ctr j := ctrOf c.rr c.d c.η (famL K) j.1
  hb j := j.2.boxScalar hη
  place j := j.2.place hη
  data j := j.2.data hη
  h1L2 _ v := boxH1 v
  h1L2_nonneg _ _ := Real.sqrt_nonneg _

/-- The inner bump of a kept box is `1` on its inner box. -/
theorem family_χ_eq_one {c : ChartAt K} (hη : c.η ≤ famEta K) (F : ℝ) (hF0 : 0 < F) {δ : ℝ}
    {k : ℕ × ℤ × ℤ} (hk : Good c δ k) {Z : E3} (hZ : Z ∈ boxSet (famL K / 2)) :
    ((family c hη F hF0 δ).box (Subtype.mk k hk)).χ
      (polarBox c.rr c.d c.η (ctrOf c.rr c.d c.η (famL K) k) Z) = 1 := by
  have h := MathlibExt.Analysis.Scattering.BoxChainPolar3D.PolarBoxFamily.box_map
    (family c hη F hF0 δ) (Subtype.mk k hk)
  rw [MathlibExt.Analysis.Scattering.BoxChainPolar3D.PolarBoxFamily.box_χ]
  have e : ((family c hη F hF0 δ).box (Subtype.mk k hk)).B.inv
      (polarBox c.rr c.d c.η (ctrOf c.rr c.d c.η (famL K) k) Z) = Z := by
    have h' : polarBox c.rr c.d c.η (ctrOf c.rr c.d c.η (famL K) k) Z =
        ((family c hη F hF0 δ).box (Subtype.mk k hk)).B.map Z := by rw [h]
    rw [h']; exact AffBox.inv_map _ Z
  rw [e]
  exact bumpBox_eq_one _ _ hZ

/-- **The family target** (HANDOFF_FAMILY, with REVIEW_1783_FAMILY F1/F2): for every chart of the
class with `η ≤ famEta K` (F-free), every `F ≥ 1` and `δ > 0`, the concrete family has all the
facts the consumers read, with class constants. -/
theorem family_facts (c : ChartAt K) (hη : c.η ≤ famEta K) (F : ℝ) (hF : 1 ≤ F) (δ : ℝ)
    (hδ : 0 < δ) : FamilyFacts (family c hη F (one_pos.trans_le hF) δ) δ := by
  have hF0 : 0 < F := one_pos.trans_le hF
  have hf := famEta_facts c.η_pos.le hη
  have hm := c.mem
  have hs := c.s₀_pos
  have hL := famL_pos K
  set P := family c hη F hF0 δ with hP
  -- the inverse of a box map undoes it
  have hinv : ∀ (j : P.ι) (Z : E3), (P.box j).B.inv (polarBox c.rr c.d c.η (P.ctr j) Z) = Z := by
    intro j Z
    rw [← MathlibExt.Analysis.Scattering.BoxChainPolar3D.PolarBoxFamily.box_map P j]
    exact AffBox.inv_map _ Z
  have hmapinv : ∀ (j : P.ι) (w : E3),
      polarBox c.rr c.d c.η (P.ctr j) ((P.box j).B.inv w) = w := by
    intro j w
    rw [← MathlibExt.Analysis.Scattering.BoxChainPolar3D.PolarBoxFamily.box_map P j]
    exact AffBox.map_inv' _ w
  refine
    { countable := by
        change Countable {k : ℕ × ℤ × ℤ // Good c δ k}; infer_instance
      covers := ?_
      overlap := ?_
      overlap_fin := ?_
      x_small := fun j => j.2.2.2
      L_eq := rfl
      unit_le := famUnit_le_lat _ _
      q_eq := rfl
      h1_pin := fun _ _ => rfl
      X0_eq := rfl
      X1_eq := rfl
      Gφ_eq := rfl
      Gψ_eq := rfl
      coef_le := ?_ }
  · -- the cover
    rintro w ⟨hw, hlev, hxδ⟩
    have hx0 : 0 < xc c.rr c.d c.η w := hw.1
    have hxw := xc_le_of_region (O := c.O) hm.rr_pos.le hm.d_pos.le hs hw
    have hxL : xc c.rr c.d c.η w * famL K ≤ 4 := by nlinarith [hf.2.2.1]
    obtain ⟨k, hk0, htx, -, Z, hZ, hwZ⟩ := exists_ctr_cover hs hL hx0 hxL
    have hxc := xc_ctrOf hs k (rowT_pos hL hk0).le
    have hZL : Z ∈ boxSet (famL K) := fun i => (hZ i).trans (by linarith)
    have hlev' : ‖Ψ c.O c.rr c.d c.η w‖ < c.rr + K.l₂ * c.η - K.lw * c.η / 3 := by linarith
    have ht : 0 < xc c.rr c.d c.η (ctrOf c.rr c.d c.η (famL K) k) := by
      rw [hxc]; exact rowT_pos hL hk0
    have htx' : xc c.rr c.d c.η (ctrOf c.rr c.d c.η (famL K) k) ≤ xc c.rr c.d c.η w := by
      rw [hxc]; exact htx
    obtain ⟨hlc, hrc⟩ := ctr_level_class (O := c.O) K.rlo_pos hm.rr_mem.1 hm.rr_mem.2 K.dlo_pos
      hm.d_mem.1 hm.d_le_one K.l₂_pos.le K.lw_pos.le
      (by linarith [K.lateral_room, K.lt_pos, K.lw_pos]) hL.le c.η_pos.le hf.2.2.2.2.1
      hf.2.2.2.2.2.1 hf.2.2.1 hf.1 hf.2.1 hwZ hw hlev' ht htx' hZL
    have hgood : Good c δ k := ⟨hrc, hlc, by rw [hxc]; linarith⟩
    refine ⟨Subtype.mk k hgood, ?_⟩
    rw [← hwZ]
    exact family_χ_eq_one hη F hF0 hgood hZ
  · -- the overlap count
    intro w
    have hsub : Subtype.val '' {j : P.ι | P.ψ₀ ((P.box j).B.inv w) ≠ 0} ⊆
        ↑(ovlFinset (famL K) (xc c.rr c.d c.η w) w) := by
      rintro _ ⟨j, hj, rfl⟩
      have hZ : (P.box j).B.inv w ∈ boxSet (famL K) := mem_boxSet_of_bumpBox_ne _ _ hj
      have hb := j.2.boxScalar hη
      have hsmall := hb.small
      rw [j.2.xc_eq] at hsmall
      exact mem_ovlFinset hs hL j.2.row_pos hsmall hZ (hmapinv j w)
    have hinj : Set.InjOn (Subtype.val : {k // Good c δ k} → ℕ × ℤ × ℤ)
        {j : P.ι | P.ψ₀ ((P.box j).B.inv w) ≠ 0} :=
      Subtype.val_injective.injOn
    rw [← Set.InjOn.ncard_image hinj]
    calc (Subtype.val '' {j : P.ι | P.ψ₀ ((P.box j).B.inv w) ≠ 0}).ncard
        ≤ (↑(ovlFinset (famL K) (xc c.rr c.d c.η w) w) : Set (ℕ × ℤ × ℤ)).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (ovlFinset (famL K) (xc c.rr c.d c.η w) w).card := Set.ncard_coe_finset _
      _ ≤ ovlNum := card_ovlFinset_le _ _ _
  · intro w
    have hsub : Subtype.val '' {j : P.ι | P.ψ₀ ((P.box j).B.inv w) ≠ 0} ⊆
        ↑(ovlFinset (famL K) (xc c.rr c.d c.η w) w) := by
      rintro _ ⟨j, hj, rfl⟩
      have hZ : (P.box j).B.inv w ∈ boxSet (famL K) := mem_boxSet_of_bumpBox_ne _ _ hj
      have hb := j.2.boxScalar hη
      have hsmall := hb.small
      rw [j.2.xc_eq] at hsmall
      exact mem_ovlFinset hs hL j.2.row_pos hsmall hZ (hmapinv j w)
    exact Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub)
      Subtype.val_injective.injOn
  · -- the coefficient bound
    intro j
    have h := coef_le (P.data j) hs
    have hρ : ρc c.rr c.d c.η (P.ctr j) ≤ c.rr + K.l₂ * c.η + c.d * c.rr :=
      ρc_le_of_region (O := c.O) hm.rr_pos.le hm.d_pos.le hs j.2.1
    have hX0 : 0 ≤ X0K K := by
      have := (P.data j).chr0 0 (MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.zero_mem_boxSet
        hL.le) 0 0 0
      exact (abs_nonneg _).trans this
    have hρP : ρc c.rr c.d c.η (P.ctr j) ≤ placeP K.rhi K.l₂ := by
      unfold placeP
      have hd1 := hm.d_le_one
      have hr := hm.rr_mem.2
      have hr0 := hm.rr_pos
      have hηr : c.η ≤ c.rr := by linarith [hf.2.2.2.2.2.1, hm.rr_mem.1, K.rlo_pos]
      have hl := K.l₂_pos
      have h1 := mul_le_mul_of_nonneg_left (hηr.trans hr) hl.le
      have h2 := mul_le_mul hd1 hr hr0.le zero_le_one
      linarith
    unfold famA
    calc _ ≤ 3 / 2 * (ρc c.rr c.d c.η (P.ctr j) * X0K K) := h
      _ ≤ 3 / 2 * (placeP K.rhi K.l₂ * X0K K) := by gcongr

/-- The family target (HANDOFF_FAMILY): the concrete family with all its facts. -/
theorem exists_family (c : ChartAt K) (hη : c.η ≤ famEta K) (F : ℝ) (hF : 1 ≤ F) (δ : ℝ)
    (hδ : 0 < δ) : ∃ P : PolarBoxFamily c F, FamilyFacts P δ :=
  ⟨_, family_facts c hη F hF δ hδ⟩

end Exists

/-! ## The bend floor (K2B W′, HANDOFF_FAMILY step 6)

For a chart with the shell foliation `x̃ = ‖·‖`, under the class's `D` ceiling, every region point
below `famEta K` has bend `≥ famM K = rlo² g / 16` (`g` the ceiling gap), for every direction `θ`:
`class_bend_floor` (the class constant `≤ kappaBend`) composed with `bend_lower` (the bend tie). -/

section Bend

open MathlibExt.Analysis.Scattering.LocalInjectivity3D (ChartClass ChartAt)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (pullMetric region xc_eq norm_x₀)
open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D (a1C a2C bC)
open MathlibExt.Analysis.Scattering.BoxChainPolar3D (PolarBoxFamily)

variable {K : ChartClass}

open MathlibExt.Analysis.Scattering.BendPositivity3D (DCeiling ceilGap kappaBend bend_lower
  hconv_of_mem class_bend_floor class_bend_inputs cap_bounds cGammaClass)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)

variable (K) in
/-- **The bend floor constant** `famM K = rlo² (κ_min c_G − dhi/((1+dhi) rlo)) / 16`. -/
def famM : ℝ := K.rlo ^ 2 * ceilGap (K.κmin * K.cG) K.rlo K.dhi / 16

theorem famM_pos (hK : DCeiling K.toChartClass) : 0 < famM K := by
  unfold famM ceilGap
  have := K.rlo_pos
  have : 0 < K.κmin * K.cG - K.dhi / ((1 + K.dhi) * K.rlo) := sub_pos.2 hK
  positivity

/-- **The bend floor at a region point** (shell foliation, `D` ceiling, `η ≤ famEta K`). -/
theorem bend_floor_at (c : ChartAt K) (hxt : c.xt = fun z : E3 => ‖z‖)
    (hK : DCeiling K.toChartClass) (hη : c.η ≤ famEta K) {w : E3}
    (hw : w ∈ region c.O c.rr c.d c.η (K.l₂ * c.η)) (θ : ℝ) :
    famM K ≤ bendForm (a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) w)
      (a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) w)
      (bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) w) (Real.cos θ) (Real.sin θ) := by
  have hm : K.Mem c.O c.rr c.d c.G c.Ucol (fun z : E3 => ‖z‖) := hxt ▸ c.mem
  have hf := famEta_facts c.η_pos.le hη
  have hηb : c.η ≤ K.ηbar := hη.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hηc : c.η ≤ MathlibExt.Analysis.Scattering.BendPositivity3D.etaChClass K.toChartClass :=
    hη.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hηI : c.η ∈ Set.Ioc 0 K.ηbar := ⟨c.η_pos, hηb⟩
  have hr := hm.rr_mem.1
  have hηr : c.η < c.rr := by linarith [hf.2.2.2.2.2.1, K.rlo_pos]
  have hη0 : 0 ≤ c.η := c.η_pos.le
  have hη₂ : 0 ≤ K.l₂ * c.η := mul_nonneg K.l₂_pos.le hη0
  obtain ⟨hC, hΓ, -, hM⟩ := class_bend_inputs hm hηI hw hK hηc
  have hz : Ψ c.O c.rr c.d c.η w ∈ c.Ucol := hm.mem_of_region hηI hw
  have hz0 : Ψ c.O c.rr c.d c.η w ≠ 0 := by
    have hr0 : 0 < c.rr := lt_of_le_of_lt hη0 hηr
    have hp : ‖c.d • x₀ c.O c.rr‖ = c.d * c.rr := by
      simp only [norm_smul, norm_x₀ (O := c.O) hr0.le, Real.norm_of_nonneg hm.d_pos.le]
    have hxc := xc_eq (O := c.O) c.s₀_pos w
    exact (cap_bounds hm.d_pos hηr hη0 hη₂ hp (by linarith [hw.1]) hw.2.le).1
  have hlow := bend_lower c.s₀_pos c.mem.metric hw hm.d_pos hηr hη0 hη₂
    (mul_pos K.κmin_pos K.cG_pos).le hC (hconv_of_mem hm hz hz0) hΓ hM.le θ
  exact (class_bend_floor hm hηI hw hK hηc hf.2.2.2.2.1 c.s₀_pos).trans hlow

/-- **The bend floor at every centre of the family** (REVIEW_1783_FAMILY N3). -/
theorem family_bend_floor (c : ChartAt K) (hxt : c.xt = fun z : E3 => ‖z‖)
    (hK : DCeiling K.toChartClass) (hη : c.η ≤ famEta K) (F : ℝ) (hF : 0 < F) (δ : ℝ)
    (j : (family c hη F hF δ).ι) (θ : ℝ) :
    famM K ≤ bendForm
      (a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) ((family c hη F hF δ).ctr j))
      (a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) ((family c hη F hF δ).ctr j))
      (bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) ((family c hη F hF δ).ctr j))
      (Real.cos θ) (Real.sin θ) :=
  bend_floor_at c hxt hK hη j.2.1 θ

/-- **The family target with the bend floor**: for a chart with the shell foliation, under the
`D` ceiling, the family has all its facts and bend `≥ famM K > 0` at every centre. -/
theorem exists_family_bend (c : ChartAt K) (hxt : c.xt = fun z : E3 => ‖z‖)
    (hK : DCeiling K.toChartClass) (hη : c.η ≤ famEta K) (F : ℝ) (hF : 1 ≤ F) (δ : ℝ)
    (hδ : 0 < δ) : ∃ P : PolarBoxFamily c F, FamilyFacts P δ ∧ ∀ j θ,
      famM K ≤ bendForm (a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (P.ctr j))
        (a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (P.ctr j))
        (bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (P.ctr j)) (Real.cos θ) (Real.sin θ) :=
  ⟨_, family_facts c hη F hF δ hδ, family_bend_floor c hxt hK hη F _ δ⟩

end Bend

end MathlibExt.Analysis.Scattering.PolarBoxFamily3D
