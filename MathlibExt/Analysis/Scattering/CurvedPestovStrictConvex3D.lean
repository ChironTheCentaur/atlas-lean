/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedTensorTomographyGauge3D

/-!
# Non-trapping from a strictly convex function on `closure Ω` (AH84, last geometric input)

Rung 4b (`CurvedPestovNoReturn3D`) proved `NoReturn` and `OneSidedAtBoundary` from a convex
foliation `Ω = {h < 0}`, but `NonTrappingOn` only from a *quantitative* hypothesis
(`nonTrappingOn_of_uniform`). The bare foliation does not give non-trapping: it constrains
`(h ∘ γ)''` only at critical points with `h ≥ 0`, i.e. on and outside `∂Ω`, so a metric can trap a
geodesic inside `Ω` (a photon sphere) without violating it.

Here we assume instead that `h` is **strictly convex along the cut-off geodesic flow over
`closure Ω`**:

  `q.1 ∈ closure Ω, E(q) ∈ band  ⟹  (h ∘ γ)''(q) > 0`

(`StrictlyConvexOver`; no critical-point guard). Since `closure Ω` is compact (`Ω` bounded) the
set of band points over it is compact, so `(h ∘ γ)''` has a positive minimum `c` there,
`(h ∘ γ)'` is bounded by some `B` and `h` by some `M`; a large `T` then makes
`nonTrappingOn_of_uniform` apply.

## Main results
* `isCompact_bandOver`: band points over a compact set form a compact set.
* `exists_nonTrappingOn_of_strictlyConvexOver`: `∃ T ≥ 0, NonTrappingOn hμ hR Ω T`.
* `NonTrappingOn.mono`: non-trapping by `T` gives non-trapping by every `T' ≥ T`.
* `exists_eq_symDeriv_of_xray_tensor_strictlyConvex`: the assembled curved 2-tensor tomography
  theorem (`f = dˢW`, `W = 0` on `∂Ω`) with `NonTrappingOn` replaced by `StrictlyConvexOver` and
  the X-ray hypothesis stated without a time window: `∀ᶠ T in atTop, XRayVanishes … T …`
  (the window integrals over `[-T, T]` vanish for all large `T`).
* Witnesses: `strictlyConvexOver_flat` (`μ = 0`) and `strictlyConvexOver_tilt` (`μ = ε x₀`,
  `K ≤ 0`), each with the ball `Ω = ball 0 ρ` and `h = |x|² − ρ²`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D

open Real Metric Set Filter Topology
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.CurvedPestovFlowSolution3D (band NonTrappingOn XRayVanishes
  energyBump_eq_one_of_mem)
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D (foliationRate ConvexFoliation
  nonTrappingOn_of_uniform ballDefining contDiff_ballDefining ball_eq_ballDefining cutoffFactor
  cutoffFactor_le_one foliationRate_ball fderiv_foliationRate_ball inner_accel tilt contDiff_tilt
  fderiv_tilt abs_apply_le_norm exp_third_le)
open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D (curvForm)
open MathlibExt.Analysis.Scattering.CurvedTensorTomographyWiring3D (tensorDatum)
open MathlibExt.Analysis.Scattering.CurvedTensorTomographyGauge3D (symDeriv
  exists_eq_symDeriv_of_xray_tensor_fibreProj)

noncomputable section

local notation "P3" => ConformalGeodesicFlow3D.Phase 3
local notation "E3" => ConformalGeodesicFlow3D.Ed 3

variable {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

/-- `h` is **strictly convex along the cut-off geodesic flow over `S`**: at every band point over
`S`, `(h ∘ γ)'' > 0` (stated as the derivative of `foliationRate = (h ∘ γ)'` along the field). -/
def StrictlyConvexOver (μ : E3 → ℝ) {R : ℝ} (hR : 0 < R) (h : E3 → ℝ) (S : Set E3) : Prop :=
  ∀ q : P3, q.1 ∈ S → conformalEnergy μ q ∈ band →
    0 < fderiv ℝ (foliationRate μ hR h) q (cutoffField μ hR q)

/-- The band points over `S`. -/
def bandOver (μ : E3 → ℝ) (S : Set E3) : Set P3 :=
  {q | q.1 ∈ S ∧ conformalEnergy μ q ∈ band}

lemma continuous_conformalEnergy' (hμc : Continuous μ) : Continuous (conformalEnergy μ) := by
  unfold conformalEnergy
  exact (Real.continuous_exp.comp (continuous_const.mul (hμc.comp continuous_fst))).mul
    ((continuous_norm.comp continuous_snd).pow 2)

/-- Band points over a compact set form a compact set. -/
theorem isCompact_bandOver (hμc : Continuous μ) {S : Set E3} (hS : IsCompact S) :
    IsCompact (bandOver μ S) := by
  obtain ⟨m, hm⟩ := hS.bddBelow_image hμc.continuousOn
  have hcl : IsClosed (bandOver μ S) :=
    (hS.isClosed.preimage continuous_fst).inter
      (isClosed_Icc.preimage (continuous_conformalEnergy' hμc))
  refine (hS.prod (isCompact_closedBall (0 : E3) (2 * Real.exp (-m)))).of_isClosed_subset hcl ?_
  rintro q ⟨hq1, hqE⟩
  refine ⟨hq1, ?_⟩
  have hmx : m ≤ μ q.1 := hm (mem_image_of_mem μ hq1)
  have he : Real.exp (2 * m) ≤ Real.exp (2 * μ q.1) := Real.exp_le_exp.mpr (by linarith)
  have hE2 : Real.exp (2 * μ q.1) * ‖q.2‖ ^ 2 ≤ 5 / 4 := hqE.2
  have h1 : Real.exp (-m) ^ 2 * Real.exp (2 * m) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (2 * m) := Real.exp_pos _
  have hn : Real.exp (2 * m) * ‖q.2‖ ^ 2 ≤ 5 / 4 :=
    (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans hE2
  simp only [mem_closedBall, dist_zero_right]
  by_contra hc
  push Not at hc
  have : (2 * Real.exp (-m)) ^ 2 < ‖q.2‖ ^ 2 :=
    pow_lt_pow_left₀ hc (by positivity) two_ne_zero
  nlinarith [mul_lt_mul_of_pos_left this hpos]

include hμ in
lemma contDiff_foliationRate {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) :
    ContDiff ℝ 1 (foliationRate μ hR h) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ h) := hh.fderiv_right (by norm_num)
  have hW : ContDiff ℝ 1 (cutoffField μ hR) := (contDiff_cutoffField hμ hR).of_le (by simp)
  exact (hd.comp contDiff_fst).clm_apply (contDiff_fst.comp hW)

/-- `NonTrappingOn` is monotone in the time `T`. -/
theorem NonTrappingOn.mono {Ω : Set E3} {T T' : ℝ} (hNT : NonTrappingOn hμ hR Ω T)
    (hTT : T ≤ T') : NonTrappingOn hμ hR Ω T' := fun p hp hE => by
  obtain ⟨s, hs, hout⟩ := hNT p hp hE
  exact ⟨s, ⟨hs.1, hs.2.trans hTT⟩, hout⟩

include hμ in
/-- **Non-trapping from strict convexity over `closure Ω`**: for `Ω = {h < 0}` bounded and `h`
strictly convex along the flow over `closure Ω`, every band trajectory starting over `closure Ω`
leaves it within a uniform time `T`. -/
theorem exists_nonTrappingOn_of_strictlyConvexOver {h : E3 → ℝ} (hh : ContDiff ℝ 2 h)
    {Ω : Set E3} (hΩ : Ω = {x | h x < 0}) (hΩb : Bornology.IsBounded Ω)
    (hsc : StrictlyConvexOver μ hR h (closure Ω)) :
    ∃ T, 0 ≤ T ∧ NonTrappingOn hμ hR Ω T := by
  have hK : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hKb : IsCompact (bandOver μ (closure Ω)) := isCompact_bandOver hμ.continuous hK
  have hFR := contDiff_foliationRate hμ hR hh
  have hWc : Continuous (cutoffField μ hR) := (contDiff_cutoffField hμ hR).continuous
  have hacc_c : Continuous fun q => fderiv ℝ (foliationRate μ hR h) q (cutoffField μ hR q) :=
    (hFR.continuous_fderiv one_ne_zero).clm_apply hWc
  -- uniform positive lower bound `c` for `(h ∘ γ)''`
  obtain ⟨c, hc0, hc⟩ := hKb.exists_forall_le' hacc_c.continuousOn (a := 0)
    (fun q hq => hsc q hq.1 hq.2)
  -- bound `B` for `(h ∘ γ)'`
  obtain ⟨B, hB⟩ := hKb.exists_bound_of_continuousOn hFR.continuous.continuousOn
  -- lower bound `-M` for `h` over `closure Ω`
  obtain ⟨m, hm⟩ := hK.bddBelow_image hh.continuous.continuousOn
  set M := |m|
  set T := max 1 (2 * (|B| + M + 1) / c)
  have hT1 : 1 ≤ T := le_max_left _ _
  have hTc : 2 * (|B| + M + 1) / c ≤ T := le_max_right _ _
  have hcT : |B| + M + 1 ≤ c * T / 2 := by
    rw [div_le_iff₀ hc0] at hTc; linarith
  refine ⟨T, by linarith, nonTrappingOn_of_uniform hμ hR hh hΩ (B := |B|) (M := M) (c := c)
    (by linarith) (fun q hq hE => hc q ⟨hq, hE⟩) (fun q hq hE => ?_) (fun x hx => ?_) ?_⟩
  · have := hB q ⟨hq, hE⟩
    rw [Real.norm_eq_abs] at this
    linarith [neg_abs_le (foliationRate μ hR h q), le_abs_self B]
  · have := hm (mem_image_of_mem h hx)
    linarith [neg_abs_le m]
  · have hM0 : 0 ≤ M := abs_nonneg m
    have hB0 : 0 ≤ |B| := abs_nonneg B
    have : (|B| + M + 1) * T ≤ c * T ^ 2 / 2 := by
      have := mul_le_mul_of_nonneg_right hcT (by linarith : (0 : ℝ) ≤ T); nlinarith
    nlinarith

include hμ in
/-- **Curved 3D 2-tensor tomography from strict convexity** (rungs 4, 4b, 5, E2, W, 6 and the
non-trapping step). `Ω = {h < 0}` bounded and convex, `Ω ⊆ closedBall 0 R`; `h` a convex foliation
outside `Ω` and strictly convex along the flow over `closure Ω`; `K ≤ 0`. If the geodesic ray
transform of the symmetric `C³` tensor `f` (supported in `Ω`, energy cut-off `φ`, `φ(s²) ≠ 0`)
vanishes, i.e. its window integrals over `[-T, T]` vanish for all large `T`, then `f = dˢW` on `Ω`
for a `C³` covector `W` with `W = 0` on `∂Ω`. No time `T` and no `NonTrappingOn` hypothesis. -/
theorem exists_eq_symDeriv_of_xray_tensor_strictlyConvex
    (hK : ∀ x ξ (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 → curvForm μ x ξ Y ≤ 0)
    {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (hfol : ConvexFoliation μ hR h)
    {Ω : Set E3} (hΩ : Ω = {x | h x < 0}) (hΩc : Convex ℝ Ω) (hΩR : Ω ⊆ closedBall 0 R)
    (hsc : StrictlyConvexOver μ hR h (closure Ω))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ) {a b : ℝ} (ha : 3 / 4 ≤ a) (hb : b ≤ 5 / 4)
    (hφE : ∀ t, φ t ≠ 0 → t ∈ Icc a b) {s : ℝ} (hs : 0 < s) (hφs : φ (s ^ 2) ≠ 0)
    {f : Fin 3 → Fin 3 → E3 → ℝ} (hf : ∀ i j, ContDiff ℝ 3 (f i j))
    (hfs : ∀ i j x, f i j x = f j i x) (hfΩ : ∀ i j x, f i j x ≠ 0 → x ∈ Ω)
    (hI : ∀ᶠ T in atTop, XRayVanishes hμ hR Ω T (tensorDatum μ φ f)) :
    ∃ W : Fin 3 → E3 → ℝ, (∀ k, ContDiff ℝ 3 (W k)) ∧ (∀ k, ∀ x ∈ frontier Ω, W k x = 0) ∧
      ∀ x ∈ Ω, ∀ i j, f i j x = symDeriv μ W i j x := by
  obtain ⟨T₀, hT₀, hNT⟩ := exists_nonTrappingOn_of_strictlyConvexOver hμ hR hh hΩ
    (isBounded_closedBall.subset hΩR) hsc
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hI
  set T := max T₀ T₁
  exact exists_eq_symDeriv_of_xray_tensor_fibreProj hμ hK hR hh hfol hΩ hΩc hΩR
    (hT₀.trans (le_max_left _ _)) (NonTrappingOn.mono hμ hR hNT (le_max_left _ _)) hφ ha hb hφE
    hs hφs hf hfs hfΩ (hT₁ T (le_max_right _ _))

/-! ### Witnesses: the ball, flat and tilted metric -/

lemma cutoffFactor_eq_one {ρ : ℝ} (hρR : ρ ≤ R) (q : P3) (hq : q.1 ∈ closedBall 0 ρ)
    (hE : conformalEnergy μ q ∈ band) : cutoffFactor hR μ q = 1 := by
  have h1 : spaceBump hR q.1 = 1 := (spaceBump hR).one_of_mem_closedBall (by
    simp only [spaceBump, mem_closedBall, dist_zero_right] at hq ⊢; linarith)
  simp [cutoffFactor, h1, energyBump_eq_one_of_mem hE]

lemma fderiv_cutoffFactor_eq_zero {ρ : ℝ} (hρR : ρ ≤ R) (q : P3) (hq : q.1 ∈ closedBall 0 ρ)
    (hE : conformalEnergy μ q ∈ band) : fderiv ℝ (cutoffFactor hR μ) q = 0 :=
  IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun q' => by
    rw [cutoffFactor_eq_one hR hρR q hq hE]; exact cutoffFactor_le_one hR q')

include hμ in
/-- On the ball, over `closedBall 0 ρ` and the band, `(h ∘ γ)'' = 2|v|² + 2⟨x, accel⟩` for
`h = |x|² − ρ²`. -/
lemma accel_ball {ρ : ℝ} (hρR : ρ ≤ R) (q : P3) (hq : q.1 ∈ closedBall 0 ρ)
    (hE : conformalEnergy μ q ∈ band) :
    fderiv ℝ (foliationRate μ hR (ballDefining ρ)) q (cutoffField μ hR q) =
      2 * (‖q.2‖ ^ 2 * (1 + fderiv ℝ μ q.1 q.1) - 2 * fderiv ℝ μ q.1 q.2 * inner ℝ q.1 q.2) := by
  rw [fderiv_foliationRate_ball hμ, fderiv_cutoffFactor_eq_zero hR hρR q hq hE,
    cutoffFactor_eq_one hR hρR q hq hE]
  have hWe : cutoffField μ hR q = cutoffFactor hR μ q • conformalSpray μ q := rfl
  rw [hWe, cutoffFactor_eq_one hR hρR q hq hE, one_smul, inner_accel]
  simp only [zero_apply, zero_mul, one_mul, zero_add, conformalSpray,
    real_inner_self_eq_norm_sq]
  ring

/-- **Flat witness**: `μ = 0`, `h = |x|² − ρ²` is strictly convex along the flow over
`closedBall 0 ρ` (`(h ∘ γ)'' = 2|v|² > 0` on the band). -/
theorem strictlyConvexOver_flat {ρ : ℝ} (hρR : ρ ≤ R) :
    StrictlyConvexOver (fun _ : E3 => (0 : ℝ)) hR (ballDefining ρ) (closedBall 0 ρ) := by
  intro q hq hE
  rw [accel_ball ConformalGeodesicFlow3D.contDiff_zero_fun hR hρR q hq hE]
  have hE' : 3 / 4 ≤ ‖q.2‖ ^ 2 := by simpa [conformalEnergy] using hE.1
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, add_zero, mul_one]
  linarith

/-- **Curved witness** (`K ≤ 0`): `μ = ε x₀` with `0 ≤ ε`, `ε (R + 1) ≤ 1/6`; `h = |x|² − ρ²` is
strictly convex along the flow over `closedBall 0 ρ`, `ρ ≤ R`. -/
theorem strictlyConvexOver_tilt {ε : ℝ} (hε : 0 ≤ ε) (hεR : ε * (R + 1) ≤ 1 / 6) {ρ : ℝ}
    (hρR : ρ ≤ R) :
    StrictlyConvexOver (tilt ε) hR (ballDefining ρ) (closedBall 0 ρ) := by
  intro q hq hE
  rw [accel_ball (contDiff_tilt ε) hR hρR q hq hE]
  simp only [fderiv_tilt]
  have hx : ‖q.1‖ ≤ ρ := by simpa using hq
  have hs : |ε * q.1 0| ≤ 1 / 6 := by
    rw [abs_mul, abs_of_nonneg hε]
    have := abs_apply_le_norm q.1
    have : ε * |q.1 0| ≤ ε * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) hε
    linarith
  have hs' := abs_le.mp hs
  have hup : Real.exp (2 * tilt ε q.1) ≤ 3 / 2 :=
    (Real.exp_le_exp.mpr (by simp only [tilt]; linarith)).trans exp_third_le
  have hv1 : 1 / 2 ≤ ‖q.2‖ ^ 2 := by
    have := hE.1; simp only [conformalEnergy] at this; nlinarith [sq_nonneg ‖q.2‖]
  have hxv' : |inner ℝ q.1 q.2| ≤ ρ * ‖q.2‖ :=
    (abs_real_inner_le_norm q.1 q.2).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hεv : |ε * q.2 0| ≤ ε * ‖q.2‖ := by
    rw [abs_mul, abs_of_nonneg hε]; exact mul_le_mul_of_nonneg_left (abs_apply_le_norm q.2) hε
  have hprod : |ε * q.2 0 * inner ℝ q.1 q.2| ≤ (ε * ‖q.2‖) * (ρ * ‖q.2‖) := by
    rw [abs_mul]; exact mul_le_mul hεv hxv' (abs_nonneg _) (by positivity)
  have h4 : ε * ρ ≤ 1 / 6 := by nlinarith [mul_le_mul_of_nonneg_left hρR hε]
  have h5 : (ε * ‖q.2‖) * (ρ * ‖q.2‖) ≤ ‖q.2‖ ^ 2 / 6 := by
    have := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖q.2‖); nlinarith
  have h3 : ‖q.2‖ ^ 2 * (5 / 6) ≤ ‖q.2‖ ^ 2 * (1 + ε * q.1 0) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have h6 := le_abs_self (ε * q.2 0 * inner ℝ q.1 q.2)
  nlinarith

/-- **The tilt instance with no time window**: `μ = ε x₀` (`K ≤ 0`), `Ω = ball 0 ρ`, `ρ ≤ R`;
only the data hypotheses on `f` remain, and the X-ray hypothesis is window-free. -/
theorem exists_eq_symDeriv_of_xray_tensor_tilt_strictlyConvex {ε : ℝ}
    (hε : 0 ≤ ε) (hεR : ε * (R + 1) ≤ 1 / 6) {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ) {a b : ℝ} (ha : 3 / 4 ≤ a) (hb : b ≤ 5 / 4)
    (hφE : ∀ t, φ t ≠ 0 → t ∈ Icc a b) {s : ℝ} (hs : 0 < s) (hφs : φ (s ^ 2) ≠ 0)
    {f : Fin 3 → Fin 3 → E3 → ℝ} (hf : ∀ i j, ContDiff ℝ 3 (f i j))
    (hfs : ∀ i j x, f i j x = f j i x) (hfΩ : ∀ i j x, f i j x ≠ 0 → x ∈ ball (0 : E3) ρ)
    (hI : ∀ᶠ T in atTop,
      XRayVanishes (contDiff_tilt ε) hR (ball (0 : E3) ρ) T (tensorDatum (tilt ε) φ f)) :
    ∃ W : Fin 3 → E3 → ℝ, (∀ k, ContDiff ℝ 3 (W k)) ∧
      (∀ k, ∀ x ∈ frontier (ball (0 : E3) ρ), W k x = 0) ∧
      ∀ x ∈ ball (0 : E3) ρ, ∀ i j, f i j x = symDeriv (tilt ε) W i j x :=
  exists_eq_symDeriv_of_xray_tensor_strictlyConvex (contDiff_tilt ε) hR
    (CurvedPestovNoReturn3D.curvForm_tilt_nonpos ε) (contDiff_ballDefining ρ)
    (CurvedPestovNoReturn3D.convexFoliation_tilt hR hε hεR ρ) (ball_eq_ballDefining hρ)
    (convex_ball 0 ρ) (ball_subset_closedBall.trans (closedBall_subset_closedBall hρR))
    (by rw [closure_ball 0 hρ.ne']; exact strictlyConvexOver_tilt hR hε hεR hρR)
    hφ ha hb hφE hs hφs hf hfs hfΩ hI

end

end MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D
