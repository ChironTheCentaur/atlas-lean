/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.ScatKornGlobal3D
public import MathlibExt.Analysis.Scattering.ScatBoxPartition3D

/-!
# Korn's inequality on the polar cap collar from 4a's partition (3c-glob follow-ups)

Follow-ups to `ScatKornGlobal3D` from its review (REVIEW_1679 Part 7, notes N1 and N2).

* N1, `polar_Γs_uniform`: on #1686's polar cap chart the symmetrized connection coefficients are
  bounded on the whole region, up to `x = 0`, by one chart constant. The chart's `Γ` is the frame
  expansion of an ordinary smooth metric's Levi-Civita connection, smooth across `x = 0`, so the
  only thing to show is that the region is bounded: `polar_uhat0_gt` bounds the angular variable
  `y` when `(r + η₂)² < s₀² + d² r²` (true for the witness chart, `witness_hc`).
* `polar_box_korn_unif`: `polar_box_korn` with that chart constant in place of a `G` per box.
* N2 and the 4a feed, `polar_korn_partition`: Korn's inequality for a field supported in the
  collar `x ≤ ξ`, `136 R ξ ≤ 1`, summed over 4a's partition `phiOf (4R/3)` pulled back by
  `toModel w = (x(w), w₁, w₂)` (`scat_korn_glob_loc`). Only the finitely many boxes meeting
  `supp v` are used (`finite_boxes_meeting`); the overlap is `63` (4a); the frame derivatives of
  the cutoffs are `≤ Bc/R` with `Bc` absolute (`fderiv_comp_toModel_frame`: `V₀ = x² ∂ₓ`,
  `Vᵢ = x ∂_{yᵢ}`); the relative error of the frozen frame is `4/34`; and the weight's oscillation
  on a box is `polarΛ q`, independent of the box. The constant is uniform in `v` and `ξ`.
  On the factor: `scatBox (xⱼ, yⱼ) (2R)` has relative width `2R xⱼ` (not `R xⱼ`), and a box meeting
  `supp v` has `xⱼ ≤ 2ξ`, so `δ = 1/34` holds for `xⱼ ≤ 1/(68R)`, that is `ξ ≤ 1/(136R)`.
* `witness_korn_partition`: the statement on #1686's witness chart, where `(r + η₂)² < s₀² + d² r²`
  holds (`witness_hc`).

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145), Lemma 4.5, and G. Uhlmann, A. Vasy (Invent. Math. 205
(2016))
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.ScatKorn3D
open MathlibExt.Analysis.Scattering.ScatKornGlobal3D
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (xc ρc s₀ polarCapChart ρc_eq ρc_pos
  Form3D uhat lift x₀ norm_x₀ norm_Ψ_add Ψ norm_uhat uhat_apply sqrt_one_add_pos
  mem_Icc_of_mem_region)

namespace MathlibExt.Analysis.Scattering.ScatKornPolarFeed3D

variable {O : E3 ≃ₗᵢ[ℝ] E3} {rr d η η₂ : ℝ} {Gm : Form3D} {hs : 0 < s₀ rr d η}
  {hGm : ThinCapDefs3D.SmoothMetric Gm}

/-! ### N1: the connection coefficients are bounded on the whole region -/

/-- The constant `c' = (s₀² + d² r² − (r + η₂)²) / (2 d r (r + η₂ + d r))`. -/
def cAng (rr d η η₂ : ℝ) : ℝ :=
  (s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2 - (rr + η₂) ^ 2) / (2 * d * rr * (rr + η₂ + d * rr))

theorem cAng_pos (hd : 0 < d) (hr : 0 < rr) (hη₂ : 0 ≤ η₂)
    (hc : (rr + η₂) ^ 2 < s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2) : 0 < cAng rr d η η₂ := by
  unfold cAng
  apply div_pos (by linarith)
  positivity

/-- **The angular coordinate is bounded on the region**: the first component of `û(y)` stays
above `c' > 0`. -/
theorem polar_uhat0_gt (hs : 0 < s₀ rr d η) (hd : 0 < d) (hr : 0 < rr) (hη₂ : 0 ≤ η₂)
    (hc : (rr + η₂) ^ 2 < s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2) {w : E3}
    (hw : w ∈ PolarCapScatChart3D.region O rr d η η₂) : cAng rr d η η₂ < uhat w 0 := by
  obtain ⟨hx, hn⟩ := hw
  set ρ := ρc rr d η w with hρdef
  set u := uhat w 0 with hudef
  have hρ0 : 0 < ρ := ρc_pos hs w
  have hρs : s₀ rr d η ≤ ρ := by rw [hρdef, ρc_eq]; linarith
  have hx0 : ‖x₀ O rr‖ = rr := norm_x₀ hr.le
  have hρmax : ρ < rr + η₂ + d * rr := by
    have h1 := norm_Ψ_add (O := O) hs w
    have h2 : ‖Ψ O rr d η w + d • x₀ O rr‖ ≤ ‖Ψ O rr d η w‖ + d * rr := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, hx0, Real.norm_of_nonneg hd.le]
    linarith
  have hin : inner ℝ (uhat w) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = u := by
    simp [EuclideanSpace.inner_single_right, hudef]
  have hkey : ‖Ψ O rr d η w‖ ^ 2 = ρ ^ 2 - 2 * (ρ * (d * (rr * u))) + d ^ 2 * rr ^ 2 := by
    have e : Ψ O rr d η w = ρ • O (uhat w) - d • x₀ O rr := by
      simp only [Ψ, hρdef]; abel
    rw [e, norm_sub_sq_real, norm_smul, O.norm_map, norm_uhat, norm_smul, hx0,
      Real.norm_of_nonneg hρ0.le, Real.norm_of_nonneg hd.le, real_inner_smul_left,
      real_inner_smul_right, x₀, real_inner_smul_right, O.inner_map_map]
    rw [show PolarCapScatChart3D.e 0 = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) from rfl, hin]
    ring
  have hsq : ‖Ψ O rr d η w‖ ^ 2 < (rr + η₂) ^ 2 :=
    pow_lt_pow_left₀ hn (norm_nonneg _) two_ne_zero
  have hρ2 : s₀ rr d η ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hs.le hρs 2
  have hmain : s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2 - (rr + η₂) ^ 2 < 2 * (ρ * (d * (rr * u))) := by
    linarith
  have hu : 0 < u := by
    by_contra h; push Not at h
    have : ρ * (d * (rr * u)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hρ0.le (mul_nonpos_of_nonneg_of_nonpos hd.le
        (mul_nonpos_of_nonneg_of_nonpos hr.le h))
    linarith
  unfold cAng
  rw [div_lt_iff₀ (by positivity)]
  have : ρ * (d * (rr * u)) ≤ (rr + η₂ + d * rr) * (d * (rr * u)) :=
    mul_le_mul_of_nonneg_right hρmax.le (by positivity)
  nlinarith

/-- **The region is bounded** (under `(r + η₂)² < s₀² + d² r²`). -/
theorem polar_region_bounded (hs : 0 < s₀ rr d η) (hd : 0 < d) (hr : 0 < rr) (hη₂ : 0 ≤ η₂)
    (hc : (rr + η₂) ^ 2 < s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2) : ∃ M, ∀ w ∈
      PolarCapScatChart3D.region O rr d η η₂, ‖w‖ ≤ M := by
  set L := Real.log ((rr + η₂ + ‖d • x₀ O rr‖) / s₀ rr d η)
  set c := cAng rr d η η₂
  have hc0 : 0 < c := cAng_pos hd hr hη₂ hc
  refine ⟨√(L ^ 2 + c⁻¹ ^ 2), fun w hw => ?_⟩
  have hu := polar_uhat0_gt (O := O) hs hd hr hη₂ hc hw
  have hS := sqrt_one_add_pos w
  have hu' : uhat w 0 = (√(1 + w 1 ^ 2 + w 2 ^ 2))⁻¹ := by
    rw [uhat_apply]; simp [lift, PolarCapScatChart3D.e_apply]
  rw [hu'] at hu
  have h1 : √(1 + w 1 ^ 2 + w 2 ^ 2) < c⁻¹ := (lt_inv_comm₀ hc0 hS).1 hu
  have h2 : 1 + w 1 ^ 2 + w 2 ^ 2 < c⁻¹ ^ 2 := (Real.sqrt_lt' (inv_pos.2 hc0)).1 h1
  obtain ⟨h00, h0L⟩ := mem_Icc_of_mem_region (O := O) (η₂ := η₂) hs hw
  have h3 : w 0 ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ h00 h0L 2
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  linarith

/-- **N1: one bound for `Γs` on the whole region of the polar cap chart**, including `x → 0`. -/
theorem polar_Γs_uniform (hs : 0 < s₀ rr d η) (hd : 0 < d) (hr : 0 < rr) (hη₂ : 0 ≤ η₂)
    (hc : (rr + η₂) ^ 2 < s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2) : ∃ Gb, ∀ w ∈
      (polarCapChart O rr d η η₂ Gm hs hGm).region, ∀ k i j,
        |(polarCapChart O rr d η η₂ Gm hs hGm).Γs w k i j| ≤ Gb := by
  obtain ⟨M, hM⟩ := polar_region_bounded (O := O) hs hd hr hη₂ hc
  obtain ⟨Gb, hG⟩ := exists_Γs_bound (polarCapChart O rr d η η₂ Gm hs hGm)
    (isCompact_closedBall (0 : E3) M)
  exact ⟨Gb, fun w hw => hG w (mem_closedBall_zero_iff.2 (hM w hw))⟩

/-- The witness chart (`r = d = 1`, `η = η₂ = 1/10`, `s₀ = 19/10`) satisfies the condition. -/
theorem witness_hc : ((1 : ℝ) + 1 / 10) ^ 2 < s₀ 1 1 (1 / 10) ^ 2 + 1 ^ 2 * 1 ^ 2 := by
  simp only [s₀]; norm_num

/-- **Korn on a polar box with the chart constant `G`** (N1 applied to `polar_box_korn`): one
`Gb`, chosen before the box, serves every compact box with `|x − xⱼ| ≤ δ xⱼ`, `δ ≤ 1/34`. -/
theorem polar_box_korn_unif (hs : 0 < s₀ rr d η) (hd : 0 < d) (hr : 0 < rr) (hη₂ : 0 ≤ η₂)
    (hc : (rr + η₂) ^ 2 < s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2) (F q : ℝ) : ∃ Gb, ∀ S : Set E3,
    S ⊆ (polarCapChart O rr d η η₂ Gm hs hGm).region → ∀ xj δ : ℝ, 0 < xj → 0 ≤ δ →
    δ ≤ 1 / 34 → (∀ w ∈ S, |xc rr d η w - xj| ≤ δ * xj) →
    ∀ v : E3 → Vec3C, ContDiff ℝ 2 v → HasCompactSupport v → tsupport v ⊆ S →
      ∫ z, (polarCapChart O rr d η η₂ Gm hs hGm).weight q z *
          frob ((polarCapChart O rr d η η₂ Gm hs hGm).frameD v z) ≤
        36 * (max (((1 + δ) * xj) ^ (2 * q - 4)) (((1 - δ) * xj) ^ (2 * q - 4)) /
          min (((1 - δ) * xj) ^ (2 * q - 4)) (((1 + δ) * xj) ^ (2 * q - 4))) *
        ((∫ z, (polarCapChart O rr d η η₂ Gm hs hGm).weight q z *
            ‖(polarCapChart O rr d η η₂ Gm hs hGm).dsF F v z‖ ^ 2) +
          9 * (|F| + 3 * Gb) ^ 2 * ∫ z, (polarCapChart O rr d η η₂ Gm hs hGm).weight q z *
            ‖v z‖ ^ 2) := by
  set P := polarCapChart O rr d η η₂ Gm hs hGm
  obtain ⟨Gb, hG⟩ := polar_Γs_uniform (Gm := Gm) (hGm := hGm) (O := O) hs hd hr hη₂ hc
  refine ⟨Gb, fun S hSr xj δ hxj hδ0 hδ hx v hv hvc hvS => ?_⟩
  have hA : 0 < (1 - δ) * xj := mul_pos (by linarith) hxj
  have hxw : ∀ w ∈ S, (1 - δ) * xj ≤ xc rr d η w ∧ xc rr d η w ≤ (1 + δ) * xj := fun w hw => by
    have := abs_le.1 (hx w hw); constructor <;> nlinarith
  have hmin : 0 < min (((1 - δ) * xj) ^ (2 * q - 4)) (((1 + δ) * xj) ^ (2 * q - 4)) :=
    lt_min (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos (by nlinarith) _)
  refine (scat_korn_box P hSr (a := aj (s₀ rr d η) xj) (θ := θj (s₀ rr d η) xj) (κ := 4 * δ)
    (span_aj hs hxj) (fun w hw i l => polar_hfr hxj (by linarith) (hx w hw) i l)
    (by nlinarith) (fun w hw i => polar_hφ F (hSr hw).1.ne' i) (fun w hw => hG w (hSr hw)) hmin
    (fun w hw => ?_) hv hvc hvS).trans_eq (by rw [max_comm])
  obtain ⟨h1, h2⟩ := hxw w hw
  exact rpow_between hA h1 h2

/-! ### N2: 4a's box partition on the polar collar -/

open MathlibExt.Analysis.Scattering.ScatBoxPartition3D (scatBox baseOf phiOf Idx xk wk boxBase
  three_le_idx tsupport_boxFun_subset scatBox_subset_band xk_pos wk_pos contDiff_boxFun
  encard_boxes_le hasSum_phiOf_sq norm_scatGrad_boxFun_le exists_deriv_bump_le scatGrad
  index_near_of_mem_box)

variable (rr d η) in
/-- The model coordinates of a polar point, `toModel w = (x(w), w₁, w₂)`: 4a's boxes live in
these coordinates. -/
def toModel (w : E3) : E3 :=
  w + (xc rr d η w - w 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

theorem toModel_apply (w : E3) (i : Fin 3) :
    toModel rr d η w i = if i = 0 then xc rr d η w else w i := by
  simp only [toModel, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  split_ifs with h <;> simp [h]

theorem contDiff_toModel {n : WithTop ℕ∞} : ContDiff ℝ n (toModel rr d η) :=
  contDiff_id.add (((PolarCapScatChart3D.contDiff_xc).sub
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).smul contDiff_const)

theorem fderiv_toModel (w h : E3) : fderiv ℝ (toModel rr d η) w h =
    h + (ρc rr d η w * h 0 - h 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  have hx : HasFDerivAt (xc rr d η) (fderiv ℝ (xc rr d η) w) w :=
    ((PolarCapScatChart3D.contDiff_xc (n := 1)).differentiable one_ne_zero w).hasFDerivAt
  have hT := (hasFDerivAt_id w).add ((hx.sub (EuclideanSpace.proj (𝕜 := ℝ)
    (0 : Fin 3)).hasFDerivAt).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
  rw [show toModel rr d η = (id + fun y => (xc rr d η - ⇑(EuclideanSpace.proj (𝕜 := ℝ)
    (0 : Fin 3))) y • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) from rfl, hT.fderiv]
  simp [PolarCapScatChart3D.fderiv_xc]

/-- **The polar frame on a pulled-back function**: `V₀(φ ∘ toModel) = x² ∂₀φ` and
`Vᵢ(φ ∘ toModel) = x ∂ᵢφ` (`i = 1, 2`). -/
theorem fderiv_comp_toModel_frame {φ : E3 → ℝ} (hφ : Differentiable ℝ φ) (w : E3) (i : Fin 3) :
    fderiv ℝ (fun z => φ (toModel rr d η z)) w
        ((polarCapChart O rr d η η₂ Gm hs hGm).frame w i) =
      (if i = 0 then xc rr d η w ^ 2 else xc rr d η w) *
        fderiv ℝ φ (toModel rr d η w) (EuclideanSpace.single i 1) := by
  rw [show (fun z => φ (toModel rr d η z)) = φ ∘ toModel rr d η from rfl,
    fderiv_comp w (hφ _) ((contDiff_toModel (n := 1)).differentiable one_ne_zero w),
    ContinuousLinearMap.comp_apply, fderiv_toModel]
  have hρ := (ρc_pos hs w).ne'
  change fderiv ℝ φ (toModel rr d η w) (PolarCapScatChart3D.scale rr d η w i •
      EuclideanSpace.single i 1 + (ρc rr d η w * (PolarCapScatChart3D.scale rr d η w i •
      (EuclideanSpace.single i (1 : ℝ) : E3)) 0 - (PolarCapScatChart3D.scale rr d η w i •
      (EuclideanSpace.single i (1 : ℝ) : E3)) 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = _
  by_cases hi : i = 0
  · subst hi
    simp only [PolarCapScatChart3D.scale, ↓reduceIte, PiLp.smul_apply, PiLp.single_apply,
      smul_eq_mul, mul_one]
    rw [← add_smul, map_smul, smul_eq_mul]
    congr 1
    field_simp; ring
  · simp only [PolarCapScatChart3D.scale, hi, ↓reduceIte, PiLp.smul_apply, PiLp.single_apply,
      Ne.symm hi, smul_eq_mul, mul_zero, sub_zero, zero_smul, add_zero, map_smul]

/-- The constant `Λ = max/min` of `(1 ± 1/34)^{2q-4}`: the weight's oscillation on a box. -/
def polarΛ (q : ℝ) : ℝ :=
  max ((1 + 1 / 34 : ℝ) ^ (2 * q - 4)) ((1 - 1 / 34 : ℝ) ^ (2 * q - 4)) /
    min ((1 - 1 / 34 : ℝ) ^ (2 * q - 4)) ((1 + 1 / 34 : ℝ) ^ (2 * q - 4))

theorem polarΛ_nonneg (q : ℝ) : 0 ≤ polarΛ q := by
  unfold polarΛ
  apply div_nonneg
  · exact (Real.rpow_nonneg (by norm_num) _).trans (le_max_left _ _)
  · exact le_min (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _)

/-- Only finitely many of 4a's boxes meet a compact set on which `x ≥ a > 0` and `|y| ≤ Y`. -/
theorem finite_boxes_meeting {L : ℝ} (hL : 0 < L) {K : Set E3} {a Y : ℝ} (ha : 0 < a)
    (hK : ∀ z ∈ K, a ≤ z 0 ∧ |z 1| ≤ Y ∧ |z 2| ≤ Y) :
    {j : Idx | ∃ z ∈ K, z ∈ scatBox (baseOf L j) (3 * L / 2)}.Finite := by
  set N0 : ℕ := ⌈1 / (L * a)⌉₊ + 3
  set M : ℤ := ⌈(Y + 1) * (2 * ((N0 : ℝ) + 3) / 3) + 1⌉
  refine (Finset.finite_toSet ((Finset.range (N0 + 1)) ×ˢ ((Finset.Icc (-M) M) ×ˢ
    (Finset.Icc (-M) M)) : Finset Idx)).subset ?_
  rintro ⟨n, m₁, m₂⟩ ⟨z, hzK, hz⟩
  obtain ⟨hza, hz1, hz2⟩ := hK z hzK
  have hk := three_le_idx (n, m₁, m₂)
  obtain ⟨h0, h1, h2⟩ := index_near_of_mem_box hL hk hz
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hk0 : (0 : ℝ) < (n : ℝ) + 3 := by linarith
  -- the normal index
  have hzp : 0 < z 0 := ha.trans_le hza
  have hinv : 1 / (L * z 0) ≤ 1 / (L * a) :=
    one_div_le_one_div_of_le (mul_pos hL ha) (mul_le_mul_of_nonneg_left hza hL.le)
  have hnle : (n : ℝ) ≤ N0 := by
    have := (abs_le.1 h0).1
    have hc := Nat.le_ceil (1 / (L * a))
    simp only [N0]; push_cast; linarith
  have hn : n < N0 + 1 := by exact_mod_cast (show (n : ℝ) < N0 + 1 by linarith)
  -- the tangential indices
  have hw : wk L ((n : ℝ) + 3) = 3 / (2 * ((n : ℝ) + 3)) := by
    simp only [wk, xk]; field_simp
  have hwpos : 0 < wk L ((n : ℝ) + 3) := wk_pos hL hk
  have hYn : |z 1| / wk L ((n : ℝ) + 3) ≤ (Y + 1) * (2 * ((N0 : ℝ) + 3) / 3) ∧
      |z 2| / wk L ((n : ℝ) + 3) ≤ (Y + 1) * (2 * ((N0 : ℝ) + 3) / 3) := by
    rw [hw]
    have hY0 : 0 ≤ Y := (abs_nonneg _).trans hz1
    constructor <;> rw [div_div_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 3)] <;>
      nlinarith [abs_nonneg (z 1), abs_nonneg (z 2)]
  have hm : ∀ m : ℤ, |z 1 / wk L ((n : ℝ) + 3) - m| ≤ 1 ∨ |z 2 / wk L ((n : ℝ) + 3) - m| ≤ 1 →
      (|z 1| / wk L ((n : ℝ) + 3) ≤ (Y + 1) * (2 * ((N0 : ℝ) + 3) / 3) ∧
       |z 2| / wk L ((n : ℝ) + 3) ≤ (Y + 1) * (2 * ((N0 : ℝ) + 3) / 3)) →
      m ∈ Finset.Icc (-M) M := by
    intro m hm' hY
    have hM := Int.le_ceil ((Y + 1) * (2 * ((N0 : ℝ) + 3) / 3) + 1)
    have hmR : |(m : ℝ)| ≤ (M : ℝ) := by
      rcases hm' with h | h
      · have := abs_sub_abs_le_abs_sub (m : ℝ) (z 1 / wk L ((n : ℝ) + 3))
        rw [abs_sub_comm, abs_div, abs_of_pos hwpos] at this
        linarith [hY.1]
      · have := abs_sub_abs_le_abs_sub (m : ℝ) (z 2 / wk L ((n : ℝ) + 3))
        rw [abs_sub_comm, abs_div, abs_of_pos hwpos] at this
        linarith [hY.2]
    have := abs_le.1 hmR
    rw [Finset.mem_Icc]; exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  simp only [Finset.coe_product, Finset.coe_range, Finset.coe_Icc, Set.mem_prod, Set.mem_Iio,
    Set.mem_Icc]
  refine ⟨hn, ?_, ?_⟩
  · simpa using hm m₁ (Or.inl h1) hYn
  · simpa using hm m₂ (Or.inr h2) hYn

open Classical in
/-- **Korn on the polar collar, summed over 4a's partition (3c-glob fed with rung 4a).** Fix the
scattering size `R ≥ 1`. There are a chart constant `Gb` (N1) and an absolute constant `Bc` such
that for every `C²` field `v` with compact support in the region of #1686's polar cap chart and
`x ≤ ξ` on its support, `136 R ξ ≤ 1`,
`∫ ρ |∇_V v|² ≤ 4C ∫ ρ |dsF v|² + (2C (9 (|F| + 3 Gb)² + 6·63 (Bc/R)²) + 6·63 (Bc/R)²) ∫ ρ |v|²`,
`C = 36 Λ`, `Λ = polarΛ q` (the weight's oscillation on one box). The cutoffs are 4a's
`phiOf (4R/3)` pulled back by `toModel`; only the finitely many boxes meeting `supp v` are used.

On N2: a box `scatBox (xⱼ, yⱼ) (2R)` has relative `x`-width `2R xⱼ`, and a box meeting `supp v`
has `xⱼ ≤ 2ξ` (4a's band `xⱼ/2 ≤ x`), so `δ = 1/34` needs `xⱼ ≤ 1/(68R)` and `ξ ≤ 1/(136R)`. -/
theorem polar_korn_partition (hs : 0 < s₀ rr d η) (hd : 0 < d) (hr : 0 < rr) (hη₂ : 0 ≤ η₂)
    (hc : (rr + η₂) ^ 2 < s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2) (F q R : ℝ) (hR : 1 ≤ R) :
    ∃ Gb Bc : ℝ, 0 < Bc ∧ ∀ ξ : ℝ, 136 * R * ξ ≤ 1 → ∀ v : E3 → Vec3C, ContDiff ℝ 2 v →
      HasCompactSupport v → tsupport v ⊆ (polarCapChart O rr d η η₂ Gm hs hGm).region →
      (∀ z ∈ tsupport v, xc rr d η z ≤ ξ) →
      ∫ z, (polarCapChart O rr d η η₂ Gm hs hGm).weight q z *
          frob ((polarCapChart O rr d η η₂ Gm hs hGm).frameD v z) ≤
        4 * (36 * polarΛ q) * (∫ z, (polarCapChart O rr d η η₂ Gm hs hGm).weight q z *
          ‖(polarCapChart O rr d η η₂ Gm hs hGm).dsF F v z‖ ^ 2) +
        (2 * (36 * polarΛ q) * (9 * (|F| + 3 * Gb) ^ 2 + 6 * 63 * (Bc / R) ^ 2) +
          6 * 63 * (Bc / R) ^ 2) * ∫ z, (polarCapChart O rr d η η₂ Gm hs hGm).weight q z *
            ‖v z‖ ^ 2 := by
  set P := polarCapChart O rr d η η₂ Gm hs hGm
  obtain ⟨Gb, hG⟩ := polar_Γs_uniform (Gm := Gm) (hGm := hGm) (O := O) hs hd hr hη₂ hc
  obtain ⟨Cb, hCb, hC⟩ := exists_deriv_bump_le
  refine ⟨Gb, 28 / 3 * Cb, by positivity, fun ξ hξ v hv hvc hvr hvξ => ?_⟩
  have hR0 : 0 < R := by linarith
  set L := 4 * R / 3 with hLdef
  have hL : 0 < L := by positivity
  set K := tsupport v with hKdef
  have hKc : IsCompact K := hvc
  set φt : Idx → E3 → ℝ := fun j z => phiOf L j (toModel rr d η z) with hφt
  have hcont : Continuous (toModel rr d η) := (contDiff_toModel (n := 0)).continuous
  have hxcK : ∀ z ∈ K, 0 < xc rr d η z := fun z hz => (hvr hz).1
  have hmodel0 : ∀ z, toModel rr d η z 0 = xc rr d η z := fun z => by simp [toModel_apply]
  -- the box through a point of a cutoff's support
  have hbox : ∀ j z, z ∈ tsupport (φt j) →
      toModel rr d η z ∈ scatBox (baseOf L j) (3 * L / 2) := fun j z hz =>
    tsupport_boxFun_subset hL (three_le_idx j) _ _ (tsupport_comp_subset_preimage _ hcont hz)
  have hband : ∀ j z, z ∈ tsupport (φt j) →
      xk L ((j.1 : ℝ) + 3) / 2 ≤ xc rr d η z ∧ xc rr d η z ≤ 2 * xk L ((j.1 : ℝ) + 3) :=
    fun j z hz => by
      have := scatBox_subset_band hL (three_le_idx j) _ _ (hbox j z hz)
      rwa [hmodel0] at this
  -- the finite family of boxes meeting `supp v`
  obtain ⟨a, ha, haK⟩ := hKc.exists_forall_le'
    (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous.continuousOn (a := 0) hxcK
  obtain ⟨Y, hY⟩ : ∃ Y, ∀ z ∈ K, ‖z‖ ≤ Y := hKc.isBounded.exists_norm_le
  have hcomp : ∀ (z : E3) (i : Fin 3), |z i| ≤ ‖z‖ := fun z i => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
  have hAfin : {j : Idx | ∃ z ∈ toModel rr d η '' K,
      z ∈ scatBox (baseOf L j) (3 * L / 2)}.Finite := by
    refine finite_boxes_meeting hL ha (Y := Y) ?_
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨by rw [hmodel0]; exact haK z hz, ?_, ?_⟩
    · rw [toModel_apply]
      simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
      exact (hcomp z 1).trans (hY z hz)
    · rw [toModel_apply]
      simp only [show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]
      exact (hcomp z 2).trans (hY z hz)
  set s := hAfin.toFinset with hsdef
  have hmemt : ∀ j z, z ∈ tsupport (φt j) → z ∈ K → j ∈ s := fun j z hzt hz => by
    rw [hsdef, Set.Finite.mem_toFinset]; exact ⟨_, ⟨z, hz, rfl⟩, hbox j z hzt⟩
  have hmem : ∀ j z, z ∈ K → φt j z ≠ 0 → j ∈ s := fun j z hz hne =>
    hmemt j z (subset_tsupport _ (Function.mem_support.2 hne)) hz
  -- the relative `x`-width of a box meeting `supp v` is at most `1/34`
  have hrel : ∀ j z, z ∈ tsupport (φt j) → z ∈ K →
      |xc rr d η z - xk L ((j.1 : ℝ) + 3)| ≤ 1 / 34 * xk L ((j.1 : ℝ) + 3) := by
    intro j z hzt hz
    have hxj := xk_pos hL (three_le_idx j)
    obtain ⟨hb1, -⟩ := hband j z hzt
    have hb : |xc rr d η z - xk L ((j.1 : ℝ) + 3)| ≤ 3 * L / 2 * xk L ((j.1 : ℝ) + 3) ^ 2 := by
      have := (hbox j z hzt).1
      rw [hmodel0] at this
      exact this
    have hxjξ : xk L ((j.1 : ℝ) + 3) ≤ 2 * ξ := by linarith [hvξ z hz]
    have h2R : 2 * R * xk L ((j.1 : ℝ) + 3) ≤ 1 / 34 := by
      nlinarith [mul_le_mul_of_nonneg_left hxjξ hR0.le]
    refine hb.trans ?_
    have e : 3 * L / 2 * xk L ((j.1 : ℝ) + 3) ^ 2 =
        (2 * R * xk L ((j.1 : ℝ) + 3)) * xk L ((j.1 : ℝ) + 3) := by rw [hLdef]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h2R hxj.le
  have h := scat_korn_glob_loc P s φt (fun j => aj (s₀ rr d η) (xk L ((j.1 : ℝ) + 3)))
    (fun j => θj (s₀ rr d η) (xk L ((j.1 : ℝ) + 3)))
    (fun j => min (((1 - 1 / 34) * xk L ((j.1 : ℝ) + 3)) ^ (2 * q - 4))
      (((1 + 1 / 34) * xk L ((j.1 : ℝ) + 3)) ^ (2 * q - 4)))
    (κ := 4 * (1 / 34)) (Φ := |F|) (G := Gb) (Λ := polarΛ q) (B := 28 / 3 * Cb / R) (F := F)
    (r := q) (N := 63) hv hvc hvr
    (fun j _ => (contDiff_boxFun hL (three_le_idx j) _ _).comp contDiff_toModel)
    (fun z hz => by
      have hx0 := hxcK z hz
      have h3 : 3 ≤ 1 / (L * toModel rr d η z 0) := by
        rw [hmodel0, le_div_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left (hvξ z hz) hR0.le
        rw [hLdef]; nlinarith
      refine (hasSum_sum_of_ne_finset_zero fun j hj => ?_).unique (hasSum_phiOf_sq hL h3)
      have h0 : φt j z = 0 := by
        by_contra hne; exact hj (hmem j z hz hne)
      change φt j z ^ 2 = 0
      rw [h0]; ring)
    (fun j _ z i => by
      by_cases hz : z ∈ tsupport (φt j)
      · have hdiff : Differentiable ℝ (phiOf L j) :=
          (contDiff_boxFun hL (three_le_idx j) _ _).differentiable two_ne_zero
        rw [fderiv_comp_toModel_frame (O := O) (η₂ := η₂) (Gm := Gm) (hs := hs) (hGm := hGm)
          hdiff z i]
        have hxj := xk_pos hL (three_le_idx j)
        obtain ⟨hb1, hb2⟩ := hband j z hz
        have hg := norm_scatGrad_boxFun_le hL (three_le_idx j) hC j.2.1 j.2.2 (toModel rr d η z)
        have hgi := (PiLp.norm_apply_le (scatGrad (boxBase L ((j.1 : ℝ) + 3) j.2.1 j.2.2)
          (phiOf L j) (toModel rr d η z)) i).trans hg
        have hval : (scatGrad (boxBase L ((j.1 : ℝ) + 3) j.2.1 j.2.2) (phiOf L j)
            (toModel rr d η z)) i = (if i = 0 then xk L ((j.1 : ℝ) + 3) ^ 2 else
              xk L ((j.1 : ℝ) + 3)) * fderiv ℝ (phiOf L j) (toModel rr d η z)
                (EuclideanSpace.single i 1) := by
          fin_cases i <;> simp [scatGrad, boxBase]
        rw [hval, Real.norm_eq_abs, abs_mul] at hgi
        set D := |fderiv ℝ (phiOf L j) (toModel rr d η z) (EuclideanSpace.single i 1)|
        have hD : 0 ≤ D := abs_nonneg _
        have hc4 : |(if i = 0 then xc rr d η z ^ 2 else xc rr d η z)| ≤
            4 * |(if i = 0 then xk L ((j.1 : ℝ) + 3) ^ 2 else xk L ((j.1 : ℝ) + 3))| := by
          have hx0 : 0 < xc rr d η z := by linarith
          split_ifs
          · rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]; nlinarith
          · rw [abs_of_pos hx0, abs_of_pos hxj]; linarith
        rw [abs_mul]
        calc _ ≤ 4 * |(if i = 0 then xk L ((j.1 : ℝ) + 3) ^ 2 else xk L ((j.1 : ℝ) + 3))| * D :=
              mul_le_mul_of_nonneg_right hc4 hD
          _ ≤ 4 * (28 / 9 * Cb / L) := by rw [mul_assoc]; linarith
          _ = 28 / 3 * Cb / R := by rw [hLdef]; field_simp; ring
      · rw [fderiv_of_notMem_tsupport ℝ hz]
        simp only [zero_apply, abs_zero]
        positivity)
    (fun z => by
      have hsub : ((s.filter fun j => z ∈ tsupport (φt j) : Finset Idx) : Set Idx) ⊆
          {j | toModel rr d η z ∈ scatBox (baseOf L j) (3 * L / 2)} := fun j hj =>
        hbox j z (Finset.mem_filter.1 hj).2
      have := (Set.encard_le_encard hsub).trans (encard_boxes_le hL (toModel rr d η z))
      rw [Set.encard_coe_eq_coe_finsetCard] at this
      exact_mod_cast this)
    (fun j _ => span_aj hs (xk_pos hL (three_le_idx j)))
    (fun j _ z hz i l => polar_hfr (xk_pos hL (three_le_idx j)) (by norm_num)
      (hrel j z hz.1 hz.2) i l)
    (by norm_num)
    (fun z hz i => polar_hφ F (hxcK z hz).ne' i)
    (fun z hz => hG z (hvr hz))
    (polarΛ_nonneg q)
    (fun j _ => lt_min (Real.rpow_pos_of_pos (mul_pos (by norm_num) (xk_pos hL (three_le_idx j))) _)
      (Real.rpow_pos_of_pos (mul_pos (by norm_num) (xk_pos hL (three_le_idx j))) _))
    (fun j _ z hz => by
      have hxj := xk_pos hL (three_le_idx j)
      have hr' := abs_le.1 (hrel j z hz.1 hz.2)
      have hA : 0 < (1 - 1 / 34) * xk L ((j.1 : ℝ) + 3) := mul_pos (by norm_num) hxj
      obtain ⟨h1, h2⟩ := rpow_between (p := 2 * q - 4) hA (by linarith) (by linarith :
        xc rr d η z ≤ (1 + 1 / 34) * xk L ((j.1 : ℝ) + 3))
      change min _ _ ≤ xc rr d η z ^ (2 * q - 4) ∧ xc rr d η z ^ (2 * q - 4) ≤ _
      refine ⟨h1, h2.trans (le_of_eq ?_)⟩
      have ht := Real.rpow_pos_of_pos hxj (2 * q - 4)
      have hα := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 34) (2 * q - 4)
      have hβ := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 34) (2 * q - 4)
      have hm : 0 < min ((1 - 1 / 34 : ℝ) ^ (2 * q - 4)) ((1 + 1 / 34 : ℝ) ^ (2 * q - 4)) :=
        lt_min hα hβ
      rw [Real.mul_rpow (by norm_num) hxj.le, Real.mul_rpow (by norm_num) hxj.le,
        ← min_mul_of_nonneg _ _ ht.le, ← max_mul_of_nonneg _ _ ht.le, polarΛ,
        max_comm ((1 + 1 / 34 : ℝ) ^ (2 * q - 4))]
      field_simp)
  rw [Nat.cast_ofNat] at h
  exact h

/-- **`polar_korn_partition` on the witness chart** of #1686 (`r = d = 1`, `η = η₂ = 1/10`),
at `R = 1`: the chart conditions hold there. -/
theorem witness_korn_partition (F q : ℝ) : ∃ Gb Bc : ℝ, 0 < Bc ∧ ∀ ξ : ℝ, 136 * 1 * ξ ≤ 1 →
    ∀ v : E3 → Vec3C, ContDiff ℝ 2 v → HasCompactSupport v →
      tsupport v ⊆ PolarCapScatChart3D.witnessChart.region →
      (∀ z ∈ tsupport v, xc 1 1 (1 / 10) z ≤ ξ) →
      ∫ z, PolarCapScatChart3D.witnessChart.weight q z *
          frob (PolarCapScatChart3D.witnessChart.frameD v z) ≤
        4 * (36 * polarΛ q) * (∫ z, PolarCapScatChart3D.witnessChart.weight q z *
          ‖PolarCapScatChart3D.witnessChart.dsF F v z‖ ^ 2) +
        (2 * (36 * polarΛ q) * (9 * (|F| + 3 * Gb) ^ 2 + 6 * 63 * (Bc / 1) ^ 2) +
          6 * 63 * (Bc / 1) ^ 2) * ∫ z, PolarCapScatChart3D.witnessChart.weight q z *
            ‖v z‖ ^ 2 :=
  polar_korn_partition (O := LinearIsometryEquiv.refl ℝ E3) (Gm := fun _ => innerSL ℝ)
    (hGm := PolarCapScatChart3D.smoothMetric_euclid) PolarCapScatChart3D.s₀_witness one_pos
    one_pos (by norm_num) witness_hc F q 1 le_rfl

end MathlibExt.Analysis.Scattering.ScatKornPolarFeed3D
