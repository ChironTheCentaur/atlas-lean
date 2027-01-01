/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BendFloorCore3D
public import MathlibExt.Analysis.Scattering.BendPositivity3D
public import MathlibExt.Analysis.Scattering.TrueFamA3Chart3D

/-!
# The bend floor along a `G`-geodesic on every chart of the class (5d step 6, hbend′)

Row `0` of the frame geodesic equation on a polar cap chart (`ch.Γ = Γp`) is, exactly,

`vel₀′ = 2 bendForm(a1C, a2C, bC)(v₁, v₂) − (2x − x²/ρ + (x²/ρ) C₀₀) v₀² − x (C₀₁ + C₁₀) v₀ v₁
  − x (C₀₂ + C₂₀) v₀ v₂`,  `C = chr⁰` of `g = Ψ^* G` (`accel_eq`).

The first term is #1783's centre bend form, `≥ kappaBend · |μ|²` (`bendForm_ge_kappaBend`: from
`bend_ge` and `norm_fderiv_Ψ_tan_ge`), and on a class chart `kappaBend ≥ kClass K =
rlo² · ceilGap / 16` (`class_bend_floor`). The other terms are `O(x)‖v‖²` with the constant
`2 + 3 X0` (`BendFloorCore3D.accel_ge`). So:

* `vel0_floor_at` (pointwise, the reviewer's form): at a region point, if `v₀² ≤ Λχ²`,
  `v₁² + v₂² ≥ m` and `(1 + l₂) η (2 + 3 X0)(m + Λχ²) ≤ kClass K · m`, then
  `−Σ Γ⁰ᵢⱼ vᵢ vⱼ ≥ kClass K · m`.
* `bend_floor_class` (along a curve, the `hbend` of `TrueFamA3Chart3D.xc_floor_of_bend`): for a
  launch with `|λ| ≤ Λχ` of a family geodesic on the region, the approach phase
  `{−Λχ ≤ vel₀ ≤ 0}` in the region (named hypothesis `hreg`) with tangential frame speed `≥ m`
  there (named hypothesis `hspeed`), `vel₀′ ≥ kClass K · m` wherever `vel₀ < 0`. The barrier
  `BendFloorCore3D.approach_floor` shows `vel₀ ≥ min(λ, 0) ≥ −Λχ` first, so `v₀² ≤ Λχ²` is not
  assumed.

Named hypotheses (not proved here): `hX` (the Christoffel row `chr⁰` of `Ψ^* G` is bounded by `X0`
on the region), `hreg` (approach phase inside the region; the no-reentry window #1774 is the
other route), `hspeed` (the tangential frame speed floor on the approach phase).
`κ = kClass K · m`; with the reviewer's normalisation `m = E − Λχ²`.

No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

open Set Filter Topology

noncomputable section

namespace MathlibExt.Analysis.Scattering.BendFloorChart3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (Γp diagCoef coef chr pullMetric xc ρc s₀
  region Ψ Form3D ρc_pos ρc_eq x₀ norm_x₀ xc_eq)
open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D (a1C a2C bC tanVec tanVec_apply
  chr_symm_pull)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)
open MathlibExt.Analysis.Scattering.BendPositivity3D
open MathlibExt.Analysis.Scattering.BendFloorCore3D
open MathlibExt.Analysis.Scattering.LocalInjectivity3D

section Row

variable {r d η : ℝ}

/-- **Row `0` of the frame geodesic equation**, exactly: `−Σᵢⱼ Γp⁰ᵢⱼ vᵢ vⱼ = accel …`. -/
theorem accel_eq (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (w v : E3)
    (hsym : chr g w 0 1 2 = chr g w 0 2 1) :
    -∑ i, ∑ j, Γp r d η g w 0 i j * v i * v j =
      accel (xc r d η w) (ρc r d η w) (fun i j => chr g w 0 i j)
        (bendForm (a1C r d η g w) (a2C r d η g w) (bC r d η g w) (v 1) (v 2)) (fun i => v i) := by
  simp only [Fin.sum_univ_three, Γp, diagCoef, coef, accel, bendForm, a1C, a2C, bC]
  norm_num
  rw [hsym]
  ring

end Row

section Bend

variable {O : E3 ≃ₗᵢ[ℝ] E3} {r d η η₂ : ℝ} {G : Form3D}

/-- **The bend form on any tangential vector**: `bendForm(w₁, w₂) ≥ kappaBend · (w₁² + w₂²)`. -/
theorem bendForm_ge_kappaBend (hs : 0 < s₀ r d η)
    (hG : MathlibExt.Analysis.Scattering.ThinCapDefs3D.SmoothMetric G)
    {c : E3} (hc : c ∈ region O r d η η₂) (hd : 0 < d) (hηr : η < r) (hη : 0 ≤ η) (hη₂ : 0 ≤ η₂)
    {κ CΓ : ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ CΓ)
    (hconv : ∀ u, inner ℝ (Ψ O r d η c) u = 0 →
      κ * ‖u‖ ^ 2 ≤ MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass.hessG G
        (fun x : E3 => ‖x‖) (Ψ O r d η c) u u)
    (hΓ : ∀ a b, ‖MathlibExt.Analysis.Scattering.HessPullback3D.gammaV G (Ψ O r d η c) a b‖ ≤
      CΓ * ‖a‖ * ‖b‖)
    (hM : 0 ≤ margin κ CΓ r d η η₂) (w₁ w₂ : ℝ) :
    kappaBend κ CΓ r d η η₂ c * (w₁ ^ 2 + w₂ ^ 2) ≤
      bendForm (a1C r d η (pullMetric O r d η G) c) (a2C r d η (pullMetric O r d η G) c)
        (bC r d η (pullMetric O r d η G) c) w₁ w₂ := by
  refine le_trans ?_ (bend_ge hs hG hc hd hηr hη hη₂ hκ hC hconv hΓ w₁ w₂)
  have hD := norm_fderiv_Ψ_tan_ge (O := O) (r := r) (d := d) (η := η) c (tanVec w₁ w₂)
  simp only [tanVec_apply] at hD
  norm_num at hD
  have hS : 0 < (1 + c 1 ^ 2 + c 2 ^ 2) ^ 2 := by positivity
  have hq : ρc r d η c ^ 2 / (1 + c 1 ^ 2 + c 2 ^ 2) ^ 2 * (w₁ ^ 2 + w₂ ^ 2) ≤
      ‖fderiv ℝ (Ψ O r d η) c (tanVec w₁ w₂)‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hS]; linarith
  have := mul_le_mul_of_nonneg_right hq hM
  simp only [kappaBend]
  nlinarith

/-- `η < r` on a class chart with `η ≤ etaY` (`etaY ≤ rlo/4`). -/
lemma eta_lt_r {K : MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass} {Ucol : Set E3}
    {xt : E3 → ℝ} (hm : K.Mem O r d G Ucol xt) (hηY : η ≤ etaY K.rlo K.dlo K.l₂) :
    η < r := by
  have h1 : η ≤ K.rlo / 4 := hηY.trans (min_le_left _ _)
  have h2 := K.rlo_pos
  have h3 := hm.rr_mem.1
  linarith

/-- The class bend constant `kClass K = rlo² · ceilGap / 16` (`class_bend_floor`). -/
def kClass (K : MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass) : ℝ :=
  K.rlo ^ 2 * ceilGap (K.κmin * K.cG) K.rlo K.dhi / 16

lemma kClass_pos {K : MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass}
    (hK : DCeiling K) : 0 < kClass K := by
  have h1 : 0 < ceilGap (K.κmin * K.cG) K.rlo K.dhi := sub_pos.2 hK
  have h2 := K.rlo_pos
  unfold kClass; positivity

/-- The convexity of the shell spheres `‖·‖ = const` on the collar, in the form of the class's
`Mem.convex` field for the foliation `x̃ = ‖·‖` (the witnesses' own `xt` are `‖·‖²` or
`shellXt`, so this is asked separately; for `ShellBumpWitness3D` it is `bump_conv`). -/
def ShellConvex (K : MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass) (G : Form3D)
    (Ucol : Set E3) : Prop :=
  ∀ z ∈ Ucol, ∀ u, fderiv ℝ (fun y : E3 => ‖y‖) z u = 0 →
    K.κmin * ‖fderiv ℝ (fun y : E3 => ‖y‖) z‖ * G z u u ≤
      MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass.hessG G (fun y : E3 => ‖y‖)
        z u u

/-- **Transfer to the shell foliation** (REVIEW_1799 N1): if the membership's own foliation
`xt` equals `‖·‖` near every collar point (e.g. `shellXt R = ‖·‖` on `‖z‖ < R`), then its
`Mem.convex` field is `ShellConvex`: the gradient and the Hessian are local. -/
theorem shellConvex_of_eventuallyEq
    {K : MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass} {Ucol : Set E3}
    {xt : E3 → ℝ} (hm : K.Mem O r d G Ucol xt)
    (hxt : ∀ z ∈ Ucol, xt =ᶠ[𝓝 z] fun y : E3 => ‖y‖) : ShellConvex K G Ucol := by
  intro z hz u hu
  have h0 := hxt z hz
  have h1 : fderiv ℝ xt z = fderiv ℝ (fun y : E3 => ‖y‖) z := h0.fderiv_eq
  have h2 : (fun y => fderiv ℝ xt y u) =ᶠ[𝓝 z] fun y => fderiv ℝ (fun y : E3 => ‖y‖) y u :=
    (h0.fderiv (𝕜 := ℝ)).mono fun y hy => by simp only [hy]
  have hH : MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass.hessG G xt z u u =
      MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass.hessG G (fun y : E3 => ‖y‖)
        z u u := by
    simp only [MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass.hessG, h2.fderiv_eq,
      h1]
  have hc := hm.convex z hz u (by rw [h1]; exact hu)
  rw [h1, hH] at hc
  exact hc

/-- `hconv_of_mem` for any foliation `xt` of the membership, from `ShellConvex`. -/
theorem hconv_of_shellConvex {K : MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass}
    {Ucol : Set E3} {xt : E3 → ℝ} (hm : K.Mem O r d G Ucol xt) (hcv : ShellConvex K G Ucol)
    {z : E3} (hz : z ∈ Ucol) (hz0 : z ≠ 0) (u : E3) (hu : inner ℝ z u = 0) :
    K.κmin * K.cG * ‖u‖ ^ 2 ≤
      MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass.hessG G (fun x : E3 => ‖x‖)
        z u u := by
  have hfd := (hasFDerivAt_norm' hz0).fderiv
  have h0 : fderiv ℝ (fun x : E3 => ‖x‖) z u = 0 := by
    rw [hfd]; simp [innerSL_apply_apply, hu]
  have h1 : ‖fderiv ℝ (fun x : E3 => ‖x‖) z‖ = 1 := by
    rw [hfd, norm_smul, innerSL_apply_norm, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)]
  have hc := hcv z hz u h0
  rw [h1, mul_one] at hc
  have hcoer := hm.coercive z hz u
  have := mul_le_mul_of_nonneg_left hcoer K.κmin_pos.le
  linarith

/-- `class_bend_inputs` for any foliation `xt` of the membership (its proof never reads `xt`). -/
theorem class_bend_inputs' {K : MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass}
    {Ucol : Set E3} {xt : E3 → ℝ} (hm : K.Mem O r d G Ucol xt) (hη : η ∈ Set.Ioc 0 K.ηbar)
    {c : E3} (hc : c ∈ region O r d η (K.l₂ * η)) (hK : DCeiling K) (hηc : η ≤ etaChClass K) :
    0 ≤ cGammaClass K ∧
    (∀ a b, ‖MathlibExt.Analysis.Scattering.HessPullback3D.gammaV G (Ψ O r d η c) a b‖ ≤
      cGammaClass K * ‖a‖ * ‖b‖) ∧
    ceilGap (K.κmin * K.cG) K.rlo K.dhi / 2 ≤
      margin (K.κmin * K.cG) (cGammaClass K) r d η (K.l₂ * η) ∧
    0 < margin (K.κmin * K.cG) (cGammaClass K) r d η (K.l₂ * η) := by
  have hC : 0 ≤ cGammaClass K := by
    unfold cGammaClass; have := K.B_nonneg; have := K.cG_pos; positivity
  have hz : Ψ O r d η c ∈ Ucol := hm.mem_of_region hη hc
  have hκ := mul_pos K.κmin_pos K.cG_pos
  have hd0 : 0 ≤ d := (K.dlo_pos.trans_le hm.d_mem.1).le
  have hge := margin_ge_of_le_etaCh hκ hC K.rlo_pos hm.rr_mem.1 hd0 hm.d_mem.2 K.l₂_pos.le hK
    hη.1.le hηc
  exact ⟨hC, fun a b => norm_gammaV_le_class hm hz a b, hge,
    lt_of_lt_of_le (half_pos (sub_pos.2 hK)) hge⟩

/-- `class_bend_floor` for any foliation `xt` of the membership. -/
theorem class_bend_floor' {K : MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass}
    {Ucol : Set E3} {xt : E3 → ℝ} (hm : K.Mem O r d G Ucol xt) (hη : η ∈ Set.Ioc 0 K.ηbar)
    {c : E3} (hc : c ∈ region O r d η (K.l₂ * η)) (hK : DCeiling K) (hηc : η ≤ etaChClass K)
    (hηY : η ≤ etaY K.rlo K.dlo K.l₂) (hs : 0 < s₀ r d η) :
    kClass K ≤ kappaBend (K.κmin * K.cG) (cGammaClass K) r d η (K.l₂ * η) c := by
  obtain ⟨-, -, hge, hpos⟩ := class_bend_inputs' hm hη hc hK hηc
  have hr := hm.rr_mem.1
  have hd := hm.d_mem
  have hd1 : d ≤ 1 := hd.2.trans K.dhi_le_one
  have hfl := kappaBend_ge_floor K.rlo_pos hr K.dlo_pos hd.1 hd1 K.l₂_pos.le hη.1.le hηY hs hc
    hpos.le (κ := K.κmin * K.cG) (CΓ := cGammaClass K)
  have hdr : η ≤ d * r := by
    have e2 : η ≤ K.dlo * K.rlo / (2 * (3 + 2 * K.l₂ + K.l₂ ^ 2)) := hηY.trans (min_le_right _ _)
    have hl := K.l₂_pos.le
    have h6 : K.dlo * K.rlo / (2 * (3 + 2 * K.l₂ + K.l₂ ^ 2)) ≤ K.dlo * K.rlo := by
      apply div_le_self (by have := K.dlo_pos; have := K.rlo_pos; positivity)
      nlinarith
    have : K.dlo * K.rlo ≤ d * r := mul_le_mul hd.1 hr K.rlo_pos.le (K.dlo_pos.le.trans hd.1)
    linarith
  have hS : K.rlo ≤ s₀ r d η := by
    change K.rlo ≤ (1 + d) * r - η; nlinarith
  have hS2 : K.rlo ^ 2 ≤ s₀ r d η ^ 2 := pow_le_pow_left₀ K.rlo_pos.le hS 2
  have hM2 : ceilGap (K.κmin * K.cG) K.rlo K.dhi / 2 ≤
      margin (K.κmin * K.cG) (cGammaClass K) r d η (K.l₂ * η) := hge
  have hg0 : 0 ≤ ceilGap (K.κmin * K.cG) K.rlo K.dhi := (sub_pos.2 hK).le
  unfold kClass
  calc K.rlo ^ 2 * ceilGap (K.κmin * K.cG) K.rlo K.dhi / 16
      = K.rlo ^ 2 * (ceilGap (K.κmin * K.cG) K.rlo K.dhi / 2) / 8 := by ring
    _ ≤ s₀ r d η ^ 2 * margin (K.κmin * K.cG) (cGammaClass K) r d η (K.l₂ * η) / 8 := by
        gcongr
    _ ≤ _ := hfl

/-- **The class bend floor on tangential vectors**: on a class chart with the shell foliation,
at a region point, `bendForm(w₁, w₂) ≥ kClass K · (w₁² + w₂²)` (class constants only). -/
theorem bendForm_ge_class {K : MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass}
    {Ucol : Set E3} {xt : E3 → ℝ} (hm : K.Mem O r d G Ucol xt) (hcv : ShellConvex K G Ucol)
    (hη : η ∈ Ioc 0 K.ηbar)
    {c : E3} (hc : c ∈ region O r d η (K.l₂ * η)) (hK : DCeiling K) (hηc : η ≤ etaChClass K)
    (hηY : η ≤ etaY K.rlo K.dlo K.l₂) (hs : 0 < s₀ r d η) (w₁ w₂ : ℝ) :
    kClass K * (w₁ ^ 2 + w₂ ^ 2) ≤
      bendForm (a1C r d η (pullMetric O r d η G) c) (a2C r d η (pullMetric O r d η G) c)
        (bC r d η (pullMetric O r d η G) c) w₁ w₂ := by
  obtain ⟨hC, hΓ, -, hMpos⟩ := class_bend_inputs' hm hη hc hK hηc
  have hκ0 : 0 ≤ K.κmin * K.cG := (mul_pos K.κmin_pos K.cG_pos).le
  have hη0 : 0 ≤ η := hη.1.le
  have hη₂ : 0 ≤ K.l₂ * η := mul_nonneg K.l₂_pos.le hη0
  have hηr := eta_lt_r hm hηY
  have hz : Ψ O r d η c ∈ Ucol := hm.mem_of_region hη hc
  have hz0 : Ψ O r d η c ≠ 0 := by
    have hr0 : 0 < r := lt_of_le_of_lt hη0 hηr
    have hp : ‖d • x₀ O r‖ = d * r := by
      simp only [norm_smul, norm_x₀ (O := O) hr0.le, Real.norm_of_nonneg hm.d_pos.le]
    have hxc := xc_eq (O := O) hs c
    exact (cap_bounds hm.d_pos hηr hη0 hη₂ hp (by linarith [hc.1]) hc.2.le).1
  have hb := bendForm_ge_kappaBend hs hm.metric hc hm.d_pos hηr hη0 hη₂ hκ0 hC
    (hconv_of_shellConvex hm hcv hz hz0) hΓ hMpos.le w₁ w₂
  have hfl := class_bend_floor' hm hη hc hK hηc hηY hs
  have hμ : 0 ≤ w₁ ^ 2 + w₂ ^ 2 := by positivity
  have : kClass K * (w₁ ^ 2 + w₂ ^ 2) ≤
      kappaBend (K.κmin * K.cG) (cGammaClass K) r d η (K.l₂ * η) c * (w₁ ^ 2 + w₂ ^ 2) :=
    mul_le_mul_of_nonneg_right hfl hμ
  linarith

end Bend

section Chart

/-- The normal row of the frame geodesic equation on a chart: `a = −Σᵢⱼ Γ⁰ᵢⱼ(γ) vᵢ vⱼ`. -/
def vel0Rate {K : ChartClass} (c : ChartAt K) (fam : CurveFamily c.ch) (z : E3) (lam θ t : ℝ) :
    ℝ :=
  -∑ i, ∑ j, c.ch.Γ (fam.γ z lam θ t) 0 i j * fam.vel z lam θ t i * fam.vel z lam θ t j

/-- The smallness of the height for the floor: `(1 + l₂) η (2 + 3 X0)(m + Λχ²) ≤ kClass K · m`. -/
def BendSmall {K : ChartClass} (c : ChartAt K) (X0 m : ℝ) : Prop :=
  (1 + K.l₂) * c.η * errC X0 * (m + K.Λχ ^ 2) ≤ kClass K.toChartClass * m

/-- The class inputs of the floor on a chart: the convexity of the shell spheres on the collar
(`ShellConvex`, the `Mem.convex` field for `x̃ = ‖·‖`; the chart's own membership `c.mem` gives
everything else), and the class height thresholds. -/
structure BendInputs {K : ChartClass} (c : ChartAt K) : Prop where
  shell_convex : ShellConvex K.toChartClass c.G c.Ucol
  η_mem : c.η ∈ Ioc 0 K.ηbar
  ceiling : DCeiling K.toChartClass
  η_ch : c.η ≤ etaChClass K.toChartClass
  η_Y : c.η ≤ etaY K.rlo K.dlo K.l₂

/-- **The pointwise bend floor** (reviewer's form): at a region point `w`, a frame velocity `v`
with `v₀² ≤ Λχ²` and `v₁² + v₂² ≥ m` has `−Σ Γ⁰ᵢⱼ vᵢ vⱼ ≥ kClass K · m` once `BendSmall`. -/
theorem vel0_floor_at {K : ChartClass} (c : ChartAt K) (hI : BendInputs c) {X0 m : ℝ}
    (hm0 : 0 < m)
    (hX : ∀ w ∈ c.ch.region, ∀ i j, |chr (pullMetric c.O c.rr c.d c.η c.G) w 0 i j| ≤ X0)
    (hsmall : BendSmall c X0 m) {w v : E3} (hw : w ∈ c.ch.region)
    (hv0 : v 0 ^ 2 ≤ K.Λχ ^ 2) (hμ : m ≤ v 1 ^ 2 + v 2 ^ 2) :
    kClass K.toChartClass * m ≤ -∑ i, ∑ j, c.ch.Γ w 0 i j * v i * v j := by
  have hmem := c.mem
  have hw' : w ∈ region c.O c.rr c.d c.η (K.l₂ * c.η) := hw
  have hsym := chr_symm_pull (O := c.O) (r := c.rr) (d := c.d) (η := c.η) (G := c.G)
    hmem.metric w 0 1 2
  change kClass K.toChartClass * m ≤
    -∑ i, ∑ j, Γp c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) w 0 i j * v i * v j
  rw [accel_eq _ w v hsym]
  have hx0 : 0 < xc c.rr c.d c.η w := hw'.1
  have hxρ : xc c.rr c.d c.η w ≤ ρc c.rr c.d c.η w := by
    rw [ρc_eq]; linarith [c.s₀_pos]
  have hxle : xc c.rr c.d c.η w ≤ (1 + K.l₂) * c.η := by
    have := xc_le_of_region (O := c.O) (hmem.rr_pos.le) hmem.d_pos.le c.s₀_pos hw'
    linarith
  have hX0 : 0 ≤ X0 := (abs_nonneg _).trans (hX w hw 0 0)
  have hsm : xc c.rr c.d c.η w * errC X0 * (m + K.Λχ ^ 2) ≤ kClass K.toChartClass * m := by
    refine le_trans ?_ hsmall
    have hE : 0 ≤ errC X0 * (m + K.Λχ ^ 2) :=
      mul_nonneg (errC_pos hX0).le (by positivity)
    have := mul_le_mul_of_nonneg_right hxle hE
    simp only [mul_assoc] at this ⊢
    linarith
  exact accel_floor hx0.le hxρ (fun i j => hX w hw i j)
    (bendForm_ge_class hmem hI.shell_convex hI.η_mem hw' hI.ceiling hI.η_ch hI.η_Y c.s₀_pos
      (v 1) (v 2)) hm0 hμ hv0 hsm

/-- **The bend floor along a family geodesic (hbend′)**: for a launch `(z, λ, θ)` with
`|λ| ≤ Λχ` of a family geodesic on the region, if the approach phase `{−Λχ ≤ vel₀ ≤ 0}` of
`[0, T]` lies in the region (`hreg`) with tangential frame speed `≥ m` (`hspeed`), then
`vel₀ ≥ −Λχ` and `vel₀′ = vel0Rate ≥ kClass K · m` wherever `vel₀ ≤ 0` on `[0, T]`. -/
theorem bend_floor_class {K : ChartClass} (c : ChartAt K) (hI : BendInputs c) {X0 m : ℝ}
    (hm0 : 0 < m)
    (hX : ∀ w ∈ c.ch.region, ∀ i j, |chr (pullMetric c.O c.rr c.d c.η c.G) w 0 i j| ≤ X0)
    (hsmall : BendSmall c X0 m) (fam : CurveFamily c.ch) {S : Set ℝ}
    (hgeo : IsGeodesicOn fam S c.ch.region) {z : E3} {lam θ T : ℝ} (hS : lam ∈ S)
    (hlaunch : fam.vel z lam θ 0 0 = lam) (hlam : |lam| ≤ K.Λχ)
    (hreg : ∀ t ∈ Icc 0 T, -K.Λχ ≤ fam.vel z lam θ t 0 → fam.vel z lam θ t 0 ≤ 0 →
      fam.γ z lam θ t ∈ c.ch.region)
    (hspeed : ∀ t ∈ Icc 0 T, -K.Λχ ≤ fam.vel z lam θ t 0 → fam.vel z lam θ t 0 ≤ 0 →
      m ≤ fam.vel z lam θ t 1 ^ 2 + fam.vel z lam θ t 2 ^ 2) :
    ∀ t ∈ Icc 0 T, fam.vel z lam θ t 0 ≤ 0 →
      -K.Λχ ≤ fam.vel z lam θ t 0 ∧ kClass K.toChartClass * m ≤ vel0Rate c fam z lam θ t := by
  have hcont : Continuous fun s => fam.vel z lam θ s 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp (hgeo z lam θ hS).1
  have hder : ∀ t ∈ Icc 0 T, -K.Λχ ≤ fam.vel z lam θ t 0 → fam.vel z lam θ t 0 ≤ 0 →
      HasDerivAt (fun s => fam.vel z lam θ s 0) (vel0Rate c fam z lam θ t) t := by
    intro t ht h1 h2
    have h := (hgeo z lam θ hS).2 t (hreg t ht h1 h2)
    set D : E3 := WithLp.toLp 2 fun k => -∑ i, ∑ j, c.ch.Γ (fam.γ z lam θ t) k i j *
      fam.vel z lam θ t i * fam.vel z lam θ t j with hD
    have hp : HasDerivAt (fun s => fam.vel z lam θ s 0) (D 0) t := by
      have := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t h
      simpa [Function.comp_def] using this
    have hD0 : D 0 = vel0Rate c fam z lam θ t := by simp [hD, vel0Rate]
    rwa [hD0] at hp
  have hfl : ∀ t ∈ Icc 0 T, -K.Λχ ≤ fam.vel z lam θ t 0 → fam.vel z lam θ t 0 ≤ 0 →
      kClass K.toChartClass * m ≤ vel0Rate c fam z lam θ t := by
    intro t ht h1 h2
    have hv0 : fam.vel z lam θ t 0 ^ 2 ≤ K.Λχ ^ 2 := by nlinarith
    exact vel0_floor_at c hI hm0 hX hsmall (hreg t ht h1 h2) hv0 (hspeed t ht h1 h2)
  exact approach_floor (mul_pos (kClass_pos hI.ceiling) hm0) hcont hder hfl
    (by simpa [hlaunch] using hlam)

/-- **A3 on every class chart** (`xc_floor_of_bend` with the floor above): a kept launch stays at
height `≥ floorC (x z) (kClass K · m) Λχ` on `[0, T]`. The derivative of `vel₀` on all of
`[0, T]` (`hvel`, asked by `xc_floor_of_bend`) stays a hypothesis: the geodesic equation gives it
only on region times. -/
theorem xc_floor_class {K : ChartClass} (c : ChartAt K) (hI : BendInputs c) {X0 m : ℝ}
    (hm0 : 0 < m)
    (hX : ∀ w ∈ c.ch.region, ∀ i j, |chr (pullMetric c.O c.rr c.d c.η c.G) w 0 i j| ≤ X0)
    (hsmall : BendSmall c X0 m) (fam : CurveFamily c.ch) {S : Set ℝ}
    (hgeo : IsGeodesicOn fam S c.ch.region) {z : E3} {lam θ T : ℝ} (hS : lam ∈ S)
    (hlaunch : fam.vel z lam θ 0 0 = lam) (hlam : |lam| ≤ K.Λχ)
    (hx0 : 0 < xc c.rr c.d c.η z)
    (hreg : ∀ t ∈ Icc 0 T, -K.Λχ ≤ fam.vel z lam θ t 0 → fam.vel z lam θ t 0 ≤ 0 →
      fam.γ z lam θ t ∈ c.ch.region)
    (hspeed : ∀ t ∈ Icc 0 T, -K.Λχ ≤ fam.vel z lam θ t 0 → fam.vel z lam θ t 0 ≤ 0 →
      m ≤ fam.vel z lam θ t 1 ^ 2 + fam.vel z lam θ t 2 ^ 2)
    (hvel : ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s => fam.vel z lam θ s 0) (vel0Rate c fam z lam θ t) t) :
    ∀ t ∈ Icc 0 T, TrueFamA3Core3D.floorC (xc c.rr c.d c.η z) (kClass K.toChartClass * m) K.Λχ ≤
      xc c.rr c.d c.η (fam.γ z lam θ t) := by
  have hb := bend_floor_class c hI hm0 hX hsmall fam hgeo hS hlaunch hlam hreg hspeed
  exact TrueFamA3Chart3D.xc_floor_of_bend c fam (mul_pos (kClass_pos hI.ceiling) hm0) hlaunch
    hlam hx0 hvel (fun t ht hneg => (hb t ht hneg.le).2)

/-- The height ceiling of the floor: `BendSmall` holds for `η ≤ etaBend K X0 m`. -/
def etaBend (K : ChartClass) (X0 m : ℝ) : ℝ :=
  kClass K.toChartClass * m / ((1 + K.l₂) * errC X0 * (m + K.Λχ ^ 2))

lemma etaBend_pos {K : ChartClass} (hK : DCeiling K.toChartClass) {X0 m : ℝ} (hX0 : 0 ≤ X0)
    (hm : 0 < m) : 0 < etaBend K X0 m := by
  have h1 := kClass_pos hK
  have h2 := errC_pos hX0
  have h3 := K.l₂_pos
  unfold etaBend; positivity

lemma bendSmall_of_le {K : ChartClass} (c : ChartAt K) {X0 m : ℝ} (hX0 : 0 ≤ X0) (hm : 0 < m)
    (h : c.η ≤ etaBend K X0 m) : BendSmall c X0 m := by
  have hD : 0 < (1 + K.l₂) * errC X0 * (m + K.Λχ ^ 2) := by
    have := errC_pos hX0; have := K.l₂_pos; positivity
  have := mul_le_mul_of_nonneg_right h hD.le
  unfold etaBend at this
  rw [div_mul_cancel₀ _ hD.ne'] at this
  unfold BendSmall
  calc (1 + K.l₂) * c.η * errC X0 * (m + K.Λχ ^ 2)
      = c.η * ((1 + K.l₂) * errC X0 * (m + K.Λχ ^ 2)) := by ring
    _ ≤ _ := this

/-- **The class thresholds are met below a positive height** (class constants only): for
`0 < η ≤ min (η̄, η_ch, η_Y, η_bend)`, every chart at height `η` with `ShellConvex` has
`BendInputs` and `BendSmall`. -/
theorem bendInputs_of_le {K : ChartClass} (c : ChartAt K)
    (hcv : ShellConvex K.toChartClass c.G c.Ucol) (hK : DCeiling K.toChartClass)
    {X0 m : ℝ} (hX0 : 0 ≤ X0) (hm : 0 < m)
    (h : c.η ≤ min (min K.ηbar (etaChClass K.toChartClass))
      (min (etaY K.rlo K.dlo K.l₂) (etaBend K X0 m))) :
    BendInputs c ∧ BendSmall c X0 m := by
  refine ⟨⟨hcv, ⟨c.η_pos, ?_⟩, hK, ?_, ?_⟩, bendSmall_of_le c hX0 hm ?_⟩
  · exact h.trans ((min_le_left _ _).trans (min_le_left _ _))
  · exact h.trans ((min_le_left _ _).trans (min_le_right _ _))
  · exact h.trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact h.trans ((min_le_right _ _).trans (min_le_right _ _))

/-- The common height ceiling is positive under the d-ceiling. -/
lemma bendCeiling_pos {K : ChartClass} (hK : DCeiling K.toChartClass) {X0 m : ℝ} (hX0 : 0 ≤ X0)
    (hm : 0 < m) :
    0 < min (min K.ηbar (etaChClass K.toChartClass))
      (min (etaY K.rlo K.dlo K.l₂) (etaBend K X0 m)) :=
  lt_min (lt_min K.ηbar_pos (etaChClass_pos hK))
    (lt_min (etaY_pos K.rlo_pos K.dlo_pos K.l₂_pos.le) (etaBend_pos hK hX0 hm))

end Chart

end MathlibExt.Analysis.Scattering.BendFloorChart3D
