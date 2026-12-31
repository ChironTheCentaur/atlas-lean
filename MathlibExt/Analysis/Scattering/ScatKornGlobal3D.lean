/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.ScatKorn3D
public import MathlibExt.Analysis.Scattering.PolarCapScatChart3D

/-!
# Korn's inequality summed over boxes (rung 3c-glob)

Rung 3c gives Korn's inequality on one box (`scat_korn`, SUV Lemma 4.5 in box form). This file
removes its integrability hypotheses, sums it over a partition, and proves the box hypotheses on
the polar cap chart of #1686 (`PolarCapScatChart3D`), where the frame really moves.

Main results:
* `scat_korn_box`: `scat_korn_rel` (relative frame freezing `|θₗ(Vᵢ − aᵢ)| ≤ κ`, in
  `ScatKorn3D`) with no integrability hypotheses: for a `C²` field with compact support in the
  region, both right-hand integrals are finite (`integrable_dsF`, `integrable_norm`).
* `scat_korn_glob` (3c-glob): for `C²` cutoffs `φⱼ` with `Σ φⱼ² = 1` on `supp v`,
  `|Vᵢ φⱼ| ≤ B` and at most `N` supports through any point, and boxes satisfying the box
  hypotheses uniformly,
  `∫ ρ |∇_V v|² ≤ 4C ∫ ρ |dsF v|² + (2C (K + 6NB²) + 6NB²) ∫ ρ |v|²`, `C = 36 ρmax/ρmin`,
  `K = 9 (Φ + 3G)²`. The partition commutator goes into the `|v|` term, linearly in `N`.
* `polar_box_korn` (U2): on the polar cap chart, a compact box in the region with
  `|x − xⱼ| ≤ δ xⱼ`, `δ ≤ 1/34`, satisfies the box hypotheses with the frame frozen at
  `aⱼ = (xⱼ²/(s₀ + xⱼ), xⱼ, xⱼ)` (relative error `κ = 4δ`, `polar_hfr`), `Φ = |F|`
  (`V₀(F/x) = −F`, `polar_hφ`), the weight between its values at `(1 ∓ δ) xⱼ`, and `G` from
  compactness (`exists_Γs_bound`).
* `witness_box`, `witness_box_korn`: on #1686's witness chart, a compact box around
  `(log (20/19), 0, 0)` with nonempty interior on which the frame takes two different values,
  and Korn's inequality on it with `κ = 4/34 > 0`.

On U1 (the box scale): with relative freezing the smallness condition is `δ ≤ 1/34` for the
relative variation of `x` on a box, not a small scattering size. A scattering box of size `R`
at `xⱼ` (4a's `scatBox`) has `δ = R xⱼ`, so 4a's boxes with `R ≥ 1` qualify in a collar
`x ≤ 1/(34 R)`. Feeding 4a's countable partition into `scat_korn_glob` (the finitely many boxes
meeting `supp v`, pulled back by `w ↦ (x(w), y)`) is not done here.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145), Lemma 4.5, and G. Uhlmann, A. Vasy (Invent. Math. 205
(2016))
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ComplexConjugate
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.ScatKorn3D

namespace MathlibExt.Analysis.Scattering.ScatKornGlobal3D

variable (ch : ScatChart)

/-! ### Integrability: the right-hand side of `scat_korn` is always finite -/

/-- A function continuous on the region and vanishing off a compact subset of it is
integrable. -/
theorem integrable_of_continuousOn {K : Set E3} (hK : IsCompact K) (hKr : K ⊆ ch.region)
    {g : E3 → ℝ} (hg : ContinuousOn g ch.region) (h0 : ∀ z ∉ K, g z = 0) : Integrable g := by
  have hc : Continuous g := continuous_iff_continuousAt.2 fun z => by
    by_cases hz : z ∈ ch.region
    · exact hg.continuousAt (ch.isOpen_region.mem_nhds hz)
    · have h : ∀ᶠ y in 𝓝 z, g y = 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hz (hKr h)] with y hy
        exact h0 y hy
      exact (continuousAt_const (y := (0 : ℝ))).congr (h.mono fun y hy => hy.symm)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hK h0)

theorem continuous_frameD {v : E3 → Vec3C} (hv : ContDiff ℝ 1 v) (i j : Fin 3) :
    Continuous fun z => ch.frameD v z i j :=
  ((contDiff_comps hv j).continuous_fderiv one_ne_zero).clm_apply
    (ch.contDiff_frame i).continuous

theorem continuousOn_lowerM (F : ℝ) {v : E3 → Vec3C} (hv : Continuous v) (i j : Fin 3) :
    ContinuousOn (fun z => lowerM ch F v z i j) ch.region := by
  have hd : ContinuousOn (fun z => fderiv ℝ (fun y => F / ch.x y) z) ch.region :=
    (ch.contDiffOn_div_x F).continuousOn_fderiv_of_isOpen ch.isOpen_region (by norm_num)
  have hφ : ∀ i, ContinuousOn
      (fun z => ((fderiv ℝ (fun y => F / ch.x y) z (ch.frame z i) : ℝ) : ℂ)) ch.region :=
    fun i => Complex.continuous_ofReal.comp_continuousOn
      (hd.clm_apply (ch.contDiff_frame i).continuous.continuousOn)
  have hvk : ∀ k, Continuous fun z => v z k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℂ) k).continuous.comp hv
  have hΓ : ∀ k, Continuous fun z => ((ch.Γs z k i j : ℝ) : ℂ) := fun k =>
    Complex.continuous_ofReal.comp ((((ch.contDiff_Γ k i j).continuous).add
      (ch.contDiff_Γ k j i).continuous).div_const 2)
  exact ((((hφ i).mul (hvk j).continuousOn).add ((hφ j).mul (hvk i).continuousOn)).div_const
    2).sub (continuousOn_finsetSum _ fun k _ => (hΓ k).continuousOn.mul (hvk k).continuousOn)

theorem continuousOn_frob {s : Set E3} {T : E3 → Fin 3 → Fin 3 → ℂ}
    (h : ∀ i j, ContinuousOn (fun z => T z i j) s) : ContinuousOn (fun z => frob (T z)) s := by
  simp only [frob]
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    ((h i j).norm).pow 2

theorem frameD_eq_zero {v : E3 → Vec3C} {z : E3} (hz : z ∉ tsupport v) : ch.frameD v z = 0 := by
  funext i j
  have := fderiv_comps_eq_zero hz j
  simp only [ScatChart.frameD]
  change fderiv ℝ (comps v j) z (ch.frame z i) = 0
  rw [this]; rfl

theorem integrable_dsF (F r : ℝ) {v : E3 → Vec3C} (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) (hvr : tsupport v ⊆ ch.region) :
    Integrable fun z => ch.weight r z * ‖ch.dsF F v z‖ ^ 2 := by
  set T := fun z i j => symD (ch.frameD v z) i j + lowerM ch F v z i j
  have hT : ∀ z i j, T z i j = T z j i := fun z i j => by
    simp only [T, symD, lowerM_symm ch F v z i j]; ring
  have heq : EqOn (fun z => ch.weight r z * frob (T z))
      (fun z => ch.weight r z * ‖ch.dsF F v z‖ ^ 2) ch.region := fun z hz => by
    change _ = _ * ‖ch.dsF F v z‖ ^ 2
    rw [dsF_eq ch F hv hz]
    exact congrArg _ (norm_toSym6_sq (hT z)).symm
  refine integrable_of_continuousOn ch hvc hvr ?_ fun z hz => by
    simp [ch.dsF_eq_zero_of_notMem F hz]
  refine ContinuousOn.congr ?_ heq.symm
  refine (ch.contDiffOn_weight r).continuousOn.mul (continuousOn_frob fun i j => ?_)
  exact (((continuous_frameD ch hv i j).add (continuous_frameD ch hv j i)).div_const
    2).continuousOn.add (continuousOn_lowerM ch F hv.continuous i j)

theorem integrable_norm (r : ℝ) {v : E3 → Vec3C} (hv : Continuous v)
    (hvc : HasCompactSupport v) (hvr : tsupport v ⊆ ch.region) :
    Integrable fun z => ch.weight r z * ‖v z‖ ^ 2 :=
  integrable_of_continuousOn ch hvc hvr
    ((ch.contDiffOn_weight r).continuousOn.mul (hv.norm.pow 2).continuousOn)
    fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]

theorem integrable_frameD (r : ℝ) {v : E3 → Vec3C} (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) (hvr : tsupport v ⊆ ch.region) :
    Integrable fun z => ch.weight r z * frob (ch.frameD v z) :=
  integrable_of_continuousOn ch hvc hvr
    ((ch.contDiffOn_weight r).continuousOn.mul
      (continuousOn_frob fun i j => (continuous_frameD ch hv i j).continuousOn))
    fun z hz => by simp [frameD_eq_zero ch hz, frob]

/-- **`scat_korn_rel` without integrability hypotheses**: for a `C²` field with compact support
in the box, both right-hand integrals are finite. -/
theorem scat_korn_box {a : Fin 3 → E3} {θ : Fin 3 → (E3 →L[ℝ] ℝ)} {κ Φ G ρmin ρmax F r : ℝ}
    {S : Set E3} (hSr : S ⊆ ch.region)
    (hspan : ∀ b, b = ∑ i, θ i b • a i)
    (hfr : ∀ z ∈ S, ∀ i l, |θ l (ch.frame z i - a i)| ≤ κ) (hη : 9 * κ ^ 2 ≤ 1 / 8)
    (hφ : ∀ z ∈ S, ∀ i, |fderiv ℝ (fun y => F / ch.x y) z (ch.frame z i)| ≤ Φ)
    (hG : ∀ z ∈ S, ∀ k i j, |ch.Γs z k i j| ≤ G)
    (hρ0 : 0 < ρmin) (hρ : ∀ z ∈ S, ρmin ≤ ch.weight r z ∧ ch.weight r z ≤ ρmax)
    {v : E3 → Vec3C} (hv : ContDiff ℝ 2 v) (hvc : HasCompactSupport v) (hvS : tsupport v ⊆ S) :
    ∫ z, ch.weight r z * frob (ch.frameD v z) ≤
      36 * (ρmax / ρmin) * ((∫ z, ch.weight r z * ‖ch.dsF F v z‖ ^ 2) +
        9 * (Φ + 3 * G) ^ 2 * ∫ z, ch.weight r z * ‖v z‖ ^ 2) :=
  scat_korn_rel ch hSr hspan hfr hη hφ hG hρ0 hρ hv hvc hvS
    (integrable_dsF ch F r (hv.of_le (by norm_num)) hvc (hvS.trans hSr))
    (integrable_norm ch r hv.continuous hvc (hvS.trans hSr))

/-! ### The product rule for a cutoff -/

theorem frameD_smul {φ : E3 → ℝ} (hφ : Differentiable ℝ φ) {v : E3 → Vec3C}
    (hv : Differentiable ℝ v) (z : E3) (i k : Fin 3) :
    ch.frameD (fun y => φ y • v y) z i k = (φ z : ℂ) * ch.frameD v z i k +
      ((fderiv ℝ φ z (ch.frame z i) : ℝ) : ℂ) * v z k := by
  have hvk : DifferentiableAt ℝ (fun y => v y k) z :=
    (((EuclideanSpace.proj (𝕜 := ℂ) k : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).differentiable.comp
      hv) z
  have he := (Complex.ofRealCLM.hasFDerivAt (x := φ z)).comp z (hφ z).hasFDerivAt
  have hprod := he.mul hvk.hasFDerivAt
  have hfun : (fun y => (φ y • v y : Vec3C) k) = (Complex.ofRealCLM ∘ φ) * fun y => v y k := by
    funext y; simp [Complex.real_smul]
  simp only [ScatChart.frameD]
  rw [hfun, hprod.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul]
  ring

theorem lowerM_smul (F : ℝ) (φ : E3 → ℝ) (v : E3 → Vec3C) (z : E3) (i j : Fin 3) :
    lowerM ch F (fun y => φ y • v y) z i j = (φ z : ℂ) * lowerM ch F v z i j := by
  simp only [lowerM, PiLp.smul_apply, Complex.real_smul, mul_sub, Finset.mul_sum]
  ring_nf

theorem frob_smul (c : ℂ) (T : Fin 3 → Fin 3 → ℂ) :
    frob (fun i j => c * T i j) = ‖c‖ ^ 2 * frob T := by
  simp [frob, mul_pow, Finset.mul_sum]

/-- The commutator `E_{ik} = Vᵢ(φ) v_k` of the cutoff. -/
def commE (φ : E3 → ℝ) (v : E3 → Vec3C) (z : E3) (i k : Fin 3) : ℂ :=
  ((fderiv ℝ φ z (ch.frame z i) : ℝ) : ℂ) * v z k

theorem frob_commE_le {φ : E3 → ℝ} {v : E3 → Vec3C} {z : E3} {B : ℝ}
    (hB : ∀ i, |fderiv ℝ φ z (ch.frame z i)| ≤ B) :
    frob (commE ch φ v z) ≤ 3 * B ^ 2 * ‖v z‖ ^ 2 := by
  have hv : ‖v z‖ ^ 2 = ∑ k, ‖v z k‖ ^ 2 := EuclideanSpace.norm_sq_eq _
  have hi : ∀ i, ‖((fderiv ℝ φ z (ch.frame z i) : ℝ) : ℂ)‖ ^ 2 ≤ B ^ 2 := fun i => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact sq_le_sq' (neg_le_of_abs_le (hB i)) (le_of_abs_le (hB i))
  simp only [frob, commE, norm_mul, mul_pow, ← Finset.mul_sum, ← hv]
  calc ∑ i, ‖((fderiv ℝ φ z (ch.frame z i) : ℝ) : ℂ)‖ ^ 2 * ‖v z‖ ^ 2
      ≤ ∑ _i : Fin 3, B ^ 2 * ‖v z‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hi i) (sq_nonneg _)
    _ = _ := by simp; ring

theorem commE_eq_zero {φ : E3 → ℝ} {v : E3 → Vec3C} {z : E3} (hz : z ∉ tsupport φ) :
    commE ch φ v z = 0 := by
  have : φ =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hz
  funext i k
  simp [commE, this.fderiv_eq]

open Classical in
/-- The localized `dsF`: `|dsF(φv)|² ≤ 2φ²|dsF v|² + 6B²|v|²` where `φ` is not locally `0`. -/
theorem norm_dsF_smul_le (F : ℝ) {φ : E3 → ℝ} (hφ : ContDiff ℝ 1 φ) {v : E3 → Vec3C}
    (hv : ContDiff ℝ 1 v) {z : E3} (hz : z ∈ ch.region) {B : ℝ}
    (hB : ∀ i, |fderiv ℝ φ z (ch.frame z i)| ≤ B) :
    ‖ch.dsF F (fun y => φ y • v y) z‖ ^ 2 ≤ 2 * φ z ^ 2 * ‖ch.dsF F v z‖ ^ 2 +
      (if z ∈ tsupport φ then 6 * B ^ 2 * ‖v z‖ ^ 2 else 0) := by
  by_cases hzφ : z ∈ tsupport φ
  swap
  · have : z ∉ tsupport fun y => φ y • v y := fun h => hzφ (tsupport_smul_subset_left _ _ h)
    rw [ch.dsF_eq_zero_of_notMem F this]
    simp only [hzφ, ↓reduceIte, norm_zero, add_zero]
    rw [image_eq_zero_of_notMem_tsupport hzφ]; simp
  simp only [hzφ, ↓reduceIte]
  have hφd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hvd : Differentiable ℝ v := hv.differentiable one_ne_zero
  have huv : ContDiff ℝ 1 fun y => φ y • v y := hφ.smul hv
  set T := fun i j => symD (ch.frameD v z) i j + lowerM ch F v z i j
  set E := commE ch φ v z
  have hT : ∀ i j, T i j = T j i := fun i j => by
    simp only [T, symD, lowerM_symm ch F v z i j]; ring
  have hU : (fun i j => symD (ch.frameD (fun y => φ y • v y) z) i j +
      lowerM ch F (fun y => φ y • v y) z i j) = fun i j => (φ z : ℂ) * T i j + symD E i j := by
    funext i j
    simp only [symD, frameD_smul ch hφd hvd, lowerM_smul, T, E, commE]
    ring
  have hUs : ∀ i j, ((φ z : ℂ) * T i j + symD E i j) = ((φ z : ℂ) * T j i + symD E j i) :=
    fun i j => by rw [hT i j]; simp only [symD]; ring
  rw [dsF_eq ch F huv hz, hU, norm_toSym6_sq hUs, dsF_eq ch F hv hz, norm_toSym6_sq hT]
  have h1 := frob_add_le (fun i j => (φ z : ℂ) * T i j) (symD E)
  have h2 := frob_symD_le E
  have h3 := frob_commE_le ch (v := v) hB
  rw [frob_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
  linarith

open Classical in
/-- The localized frame gradient: `φ²|∇_V v|² ≤ 2|∇_V(φv)|² + 6B²|v|²` where `φ` is not
locally `0`. -/
theorem frob_frameD_smul_le {φ : E3 → ℝ} (hφ : ContDiff ℝ 1 φ) {v : E3 → Vec3C}
    (hv : ContDiff ℝ 1 v) (z : E3) {B : ℝ} (hB : ∀ i, |fderiv ℝ φ z (ch.frame z i)| ≤ B) :
    φ z ^ 2 * frob (ch.frameD v z) ≤ 2 * frob (ch.frameD (fun y => φ y • v y) z) +
      (if z ∈ tsupport φ then 6 * B ^ 2 * ‖v z‖ ^ 2 else 0) := by
  by_cases hzφ : z ∈ tsupport φ
  swap
  · rw [image_eq_zero_of_notMem_tsupport hzφ]
    simp only [hzφ, ↓reduceIte]
    have := frob_nonneg (ch.frameD (fun y => φ y • v y) z)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero]
    linarith
  simp only [hzφ, ↓reduceIte]
  have hφd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hvd : Differentiable ℝ v := hv.differentiable one_ne_zero
  have heq : (fun i k => (φ z : ℂ) * ch.frameD v z i k) = fun i k =>
      ch.frameD (fun y => φ y • v y) z i k + -commE ch φ v z i k := by
    funext i k; rw [frameD_smul ch hφd hvd]; simp only [commE]; ring
  have h1 := frob_add_le (ch.frameD (fun y => φ y • v y) z) fun i k => -commE ch φ v z i k
  rw [← heq, frob_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, frob_neg] at h1
  have h3 := frob_commE_le ch (v := v) hB
  linarith

/-! ### The sum over boxes -/

open Classical in
/-- **Korn's inequality summed over boxes, per-box weight bounds.** As `scat_korn_glob`, but the
weight bounds are per box: on `tsupport φⱼ ∩ supp v`, `ρloⱼ ≤ ρ ≤ Λ ρloⱼ`. With `C = 36 Λ`,
`∫ ρ |∇_V v|² ≤ 4C ∫ ρ |dsF v|² + (2C (K + 6NB²) + 6NB²) ∫ ρ |v|²`. Only the ratio `Λ` enters, so
the constant does not see how far apart the boxes are in `x`. -/
theorem scat_korn_glob_loc {ι : Type*} (s : Finset ι) (φ : ι → E3 → ℝ) (a : ι → Fin 3 → E3)
    (θ : ι → Fin 3 → (E3 →L[ℝ] ℝ)) (ρlo : ι → ℝ) {κ Φ G Λ B F r : ℝ} {N : ℕ}
    {v : E3 → Vec3C} (hv : ContDiff ℝ 2 v) (hvc : HasCompactSupport v)
    (hvr : tsupport v ⊆ ch.region)
    (hφ : ∀ j ∈ s, ContDiff ℝ 2 (φ j))
    (hsq : ∀ z ∈ tsupport v, ∑ j ∈ s, φ j z ^ 2 = 1)
    (hB : ∀ j ∈ s, ∀ z i, |fderiv ℝ (φ j) z (ch.frame z i)| ≤ B)
    (hN : ∀ z, (s.filter fun j => z ∈ tsupport (φ j)).card ≤ N)
    (hspan : ∀ j ∈ s, ∀ b, b = ∑ i, θ j i b • a j i)
    (hfr : ∀ j ∈ s, ∀ z ∈ tsupport (φ j) ∩ tsupport v, ∀ i l,
      |θ j l (ch.frame z i - a j i)| ≤ κ)
    (hη : 9 * κ ^ 2 ≤ 1 / 8)
    (hΦ : ∀ z ∈ tsupport v, ∀ i, |fderiv ℝ (fun y => F / ch.x y) z (ch.frame z i)| ≤ Φ)
    (hG : ∀ z ∈ tsupport v, ∀ k i j, |ch.Γs z k i j| ≤ G)
    (hΛ : 0 ≤ Λ) (hρlo : ∀ j ∈ s, 0 < ρlo j)
    (hρ : ∀ j ∈ s, ∀ z ∈ tsupport (φ j) ∩ tsupport v,
      ρlo j ≤ ch.weight r z ∧ ch.weight r z ≤ Λ * ρlo j) :
    ∫ z, ch.weight r z * frob (ch.frameD v z) ≤
      4 * (36 * Λ) * (∫ z, ch.weight r z * ‖ch.dsF F v z‖ ^ 2) +
      (2 * (36 * Λ) * (9 * (Φ + 3 * G) ^ 2 + 6 * N * B ^ 2) + 6 * N * B ^ 2) *
        ∫ z, ch.weight r z * ‖v z‖ ^ 2 := by
  set ρ := ch.weight r
  set C := 36 * Λ with hC
  set K := 9 * (Φ + 3 * G) ^ 2 with hK
  set u : ι → E3 → Vec3C := fun j y => φ j y • v y with hu
  have hC0 : 0 ≤ C := by positivity
  have hK0 : 0 ≤ K := by positivity
  have hNB : 0 ≤ 6 * (N : ℝ) * B ^ 2 := by positivity
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hu2 : ∀ j ∈ s, ContDiff ℝ 2 (u j) := fun j hj => (hφ j hj).smul hv
  have hu1 : ∀ j ∈ s, ContDiff ℝ 1 (u j) := fun j hj => (hu2 j hj).of_le (by norm_num)
  have huc : ∀ j, HasCompactSupport (u j) := fun j =>
    HasCompactSupport.intro hvc fun z hz => by simp [hu, image_eq_zero_of_notMem_tsupport hz]
  have hus : ∀ j, tsupport (u j) ⊆ tsupport (φ j) ∩ tsupport v := fun j =>
    subset_inter (tsupport_smul_subset_left _ _) (tsupport_smul_subset_right _ _)
  have hur : ∀ j, tsupport (u j) ⊆ ch.region := fun j =>
    (hus j).trans (inter_subset_right.trans hvr)
  have hρz : ∀ z ∈ tsupport v, 0 ≤ ρ z := fun z hz =>
    Real.rpow_nonneg (ch.x_pos z (hvr hz)).le _
  have hvz : ∀ z ∉ tsupport v, v z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have huz : ∀ j, ∀ z ∉ tsupport v, z ∉ tsupport (u j) := fun j z hz h => hz ((hus j h).2)
  have hcount : ∀ z (c : ℝ), 0 ≤ c →
      ∑ j ∈ s, (if z ∈ tsupport (φ j) then c else 0) ≤ N * c := by
    intro z c hc
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN z) hc
  -- Korn on each box
  have hkorn : ∀ j ∈ s, ∫ z, ρ z * frob (ch.frameD (u j) z) ≤
      C * ((∫ z, ρ z * ‖ch.dsF F (u j) z‖ ^ 2) + K * ∫ z, ρ z * ‖u j z‖ ^ 2) := fun j hj => by
    have h := scat_korn_box ch (S := tsupport (φ j) ∩ tsupport v) (inter_subset_right.trans hvr)
      (hspan j hj) (hfr j hj) hη (fun z hz => hΦ z hz.2) (fun z hz => hG z hz.2) (hρlo j hj)
      (hρ j hj) (hu2 j hj) (huc j) (hus j)
    rwa [mul_div_assoc, div_self (hρlo j hj).ne', mul_one] at h
  -- integrability
  have iF : ∀ j ∈ s, Integrable fun z => ρ z * frob (ch.frameD (u j) z) := fun j hj =>
    integrable_frameD ch r (hu1 j hj) (huc j) (hur j)
  have iD : ∀ j ∈ s, Integrable fun z => ρ z * ‖ch.dsF F (u j) z‖ ^ 2 := fun j hj =>
    integrable_dsF ch F r (hu1 j hj) (huc j) (hur j)
  have iU : ∀ j ∈ s, Integrable fun z => ρ z * ‖u j z‖ ^ 2 := fun j hj =>
    integrable_norm ch r (hu1 j hj).continuous (huc j) (hur j)
  have iDv : Integrable fun z => ρ z * ‖ch.dsF F v z‖ ^ 2 := integrable_dsF ch F r hv1 hvc hvr
  have iV : Integrable fun z => ρ z * ‖v z‖ ^ 2 := integrable_norm ch r hv.continuous hvc hvr
  -- step 1: the frame gradient by the localized ones
  have p1 : ∀ z, ρ z * frob (ch.frameD v z) ≤ ∑ j ∈ s, 2 * (ρ z * frob (ch.frameD (u j) z)) +
      6 * N * B ^ 2 * (ρ z * ‖v z‖ ^ 2) := by
    intro z
    by_cases hz : z ∈ tsupport v
    · have e : frob (ch.frameD v z) = ∑ j ∈ s, φ j z ^ 2 * frob (ch.frameD v z) := by
        rw [← Finset.sum_mul, hsq z hz, one_mul]
      have h1 : frob (ch.frameD v z) ≤ ∑ j ∈ s, (2 * frob (ch.frameD (u j) z) +
          (if z ∈ tsupport (φ j) then 6 * B ^ 2 * ‖v z‖ ^ 2 else 0)) := by
        rw [e]
        exact Finset.sum_le_sum fun j hj =>
          frob_frameD_smul_le ch ((hφ j hj).of_le (by norm_num)) hv1 z (hB j hj z)
      rw [Finset.sum_add_distrib] at h1
      have h2 := hcount z (6 * B ^ 2 * ‖v z‖ ^ 2) (by positivity)
      have h3 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl h2)) (hρz z hz)
      calc _ ≤ _ := h3
        _ = _ := by rw [mul_add, Finset.mul_sum]; congr 1
                    · exact Finset.sum_congr rfl fun j _ => by ring
                    · ring
    · have h0 : ∀ j, ch.frameD (u j) z = 0 := fun j => frameD_eq_zero ch (huz j z hz)
      simp [frameD_eq_zero ch hz, h0, hvz z hz, frob]
  have p1nn : ∀ z, 0 ≤ ρ z * frob (ch.frameD v z) := fun z => by
    by_cases hz : z ∈ tsupport v
    · exact mul_nonneg (hρz z hz) (frob_nonneg _)
    · simp [frameD_eq_zero ch hz, frob]
  have iR1 : Integrable fun z => ∑ j ∈ s, 2 * (ρ z * frob (ch.frameD (u j) z)) +
      6 * N * B ^ 2 * (ρ z * ‖v z‖ ^ 2) :=
    (integrable_finsetSum _ fun j hj => (iF j hj).const_mul 2).add
      (iV.const_mul (6 * N * B ^ 2))
  have s1 := integral_mono_of_nonneg (Eventually.of_forall p1nn) iR1 (Eventually.of_forall p1)
  rw [integral_add (integrable_finsetSum _ fun j hj => (iF j hj).const_mul 2)
    (iV.const_mul (6 * N * B ^ 2)),
    integral_finsetSum _ fun j hj => (iF j hj).const_mul 2, integral_const_mul] at s1
  simp only [integral_const_mul] at s1
  -- step 2: the localized `dsF` and `v`
  have p2 : ∀ z, ∑ j ∈ s, ρ z * ‖ch.dsF F (u j) z‖ ^ 2 ≤
      2 * (ρ z * ‖ch.dsF F v z‖ ^ 2) + 6 * N * B ^ 2 * (ρ z * ‖v z‖ ^ 2) := by
    intro z
    by_cases hz : z ∈ tsupport v
    · have h1 : ∑ j ∈ s, ‖ch.dsF F (u j) z‖ ^ 2 ≤ ∑ j ∈ s, (2 * φ j z ^ 2 * ‖ch.dsF F v z‖ ^ 2 +
          (if z ∈ tsupport (φ j) then 6 * B ^ 2 * ‖v z‖ ^ 2 else 0)) :=
        Finset.sum_le_sum fun j hj =>
          norm_dsF_smul_le ch F ((hφ j hj).of_le (by norm_num)) hv1 (hvr hz) (hB j hj z)
      rw [Finset.sum_add_distrib] at h1
      have e : ∑ j ∈ s, 2 * φ j z ^ 2 * ‖ch.dsF F v z‖ ^ 2 = 2 * ‖ch.dsF F v z‖ ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hsq z hz]; ring
      rw [e] at h1
      have h2 := hcount z (6 * B ^ 2 * ‖v z‖ ^ 2) (by positivity)
      have h3 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl h2)) (hρz z hz)
      rw [← Finset.mul_sum]
      calc _ ≤ _ := h3
        _ = _ := by ring
    · have h0 : ∀ j, ch.dsF F (u j) z = 0 := fun j => ch.dsF_eq_zero_of_notMem F (huz j z hz)
      simp [h0, ch.dsF_eq_zero_of_notMem F hz, hvz z hz]
  have p3 : ∀ z, ∑ j ∈ s, ρ z * ‖u j z‖ ^ 2 = ρ z * ‖v z‖ ^ 2 := by
    intro z
    by_cases hz : z ∈ tsupport v
    · have e : ∀ j, ‖u j z‖ ^ 2 = φ j z ^ 2 * ‖v z‖ ^ 2 := fun j => by
        simp only [hu, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      simp only [e, ← Finset.mul_sum, ← Finset.sum_mul, hsq z hz, one_mul]
    · simp [hu, hvz z hz]
  have s2 : ∫ z, ∑ j ∈ s, ρ z * ‖ch.dsF F (u j) z‖ ^ 2 ≤
      2 * (∫ z, ρ z * ‖ch.dsF F v z‖ ^ 2) + 6 * N * B ^ 2 * ∫ z, ρ z * ‖v z‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (iDv.const_mul _)
      (iV.const_mul _)]
    exact integral_mono (integrable_finsetSum _ iD) ((iDv.const_mul _).add (iV.const_mul _)) p2
  have s3 : ∫ z, ∑ j ∈ s, ρ z * ‖u j z‖ ^ 2 = ∫ z, ρ z * ‖v z‖ ^ 2 :=
    integral_congr_ae (Eventually.of_forall p3)
  rw [integral_finsetSum _ iD] at s2
  rw [integral_finsetSum _ iU] at s3
  have hsum : ∑ j ∈ s, ∫ z, ρ z * frob (ch.frameD (u j) z) ≤
      C * ((∑ j ∈ s, ∫ z, ρ z * ‖ch.dsF F (u j) z‖ ^ 2) +
        K * ∑ j ∈ s, ∫ z, ρ z * ‖u j z‖ ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => (hkorn j hj).trans_eq (by ring)
  rw [s3] at hsum
  have := mul_le_mul_of_nonneg_left (add_le_add_right s2 (K * ∫ z, ρ z * ‖v z‖ ^ 2)) hC0
  rw [← Finset.mul_sum] at s1
  have h4 : ∑ j ∈ s, ∫ z, ρ z * frob (ch.frameD (u j) z) ≤ C * ((2 * (∫ z, ρ z *
      ‖ch.dsF F v z‖ ^ 2) + 6 * N * B ^ 2 * ∫ z, ρ z * ‖v z‖ ^ 2) +
        K * ∫ z, ρ z * ‖v z‖ ^ 2) := by
    refine hsum.trans ?_
    rw [add_comm (∑ j ∈ s, _), add_comm _ (K * _)]
    exact this
  calc _ ≤ _ := s1
    _ ≤ 2 * (C * ((2 * (∫ z, ρ z * ‖ch.dsF F v z‖ ^ 2) + 6 * N * B ^ 2 *
        ∫ z, ρ z * ‖v z‖ ^ 2) + K * ∫ z, ρ z * ‖v z‖ ^ 2)) +
          6 * N * B ^ 2 * ∫ z, ρ z * ‖v z‖ ^ 2 := by linarith
    _ = _ := by ring

open Classical in
/-- **Korn's inequality summed over boxes (rung 3c-glob).** Let `φⱼ` (`j ∈ s`) be `C²` cutoffs
with `Σⱼ φⱼ² = 1` on `supp v`, frame derivatives `|Vᵢ φⱼ| ≤ B`, and at most `N` of the supports
`tsupport φⱼ` through any point. If every box `tsupport φⱼ ∩ supp v` satisfies the hypotheses of
`scat_korn_box` with the same `κ, Φ, G, ρmin, ρmax` (the frozen frame `aⱼ` may change with `j`),
then with `C = 36 ρmax/ρmin` and `K = 9 (Φ + 3G)²`,
`∫ ρ |∇_V v|² ≤ 4C ∫ ρ |dsF v|² + (2C (K + 6NB²) + 6NB²) ∫ ρ |v|²`.
The partition commutator `Vᵢ(φⱼ) vₖ` goes into the `|v|` term, linearly in `N`. -/
theorem scat_korn_glob {ι : Type*} (s : Finset ι) (φ : ι → E3 → ℝ) (a : ι → Fin 3 → E3)
    (θ : ι → Fin 3 → (E3 →L[ℝ] ℝ)) {κ Φ G ρmin ρmax B F r : ℝ} {N : ℕ}
    {v : E3 → Vec3C} (hv : ContDiff ℝ 2 v) (hvc : HasCompactSupport v)
    (hvr : tsupport v ⊆ ch.region)
    (hφ : ∀ j ∈ s, ContDiff ℝ 2 (φ j))
    (hsq : ∀ z ∈ tsupport v, ∑ j ∈ s, φ j z ^ 2 = 1)
    (hB : ∀ j ∈ s, ∀ z i, |fderiv ℝ (φ j) z (ch.frame z i)| ≤ B)
    (hN : ∀ z, (s.filter fun j => z ∈ tsupport (φ j)).card ≤ N)
    (hspan : ∀ j ∈ s, ∀ b, b = ∑ i, θ j i b • a j i)
    (hfr : ∀ j ∈ s, ∀ z ∈ tsupport (φ j) ∩ tsupport v, ∀ i l,
      |θ j l (ch.frame z i - a j i)| ≤ κ)
    (hη : 9 * κ ^ 2 ≤ 1 / 8)
    (hΦ : ∀ z ∈ tsupport v, ∀ i, |fderiv ℝ (fun y => F / ch.x y) z (ch.frame z i)| ≤ Φ)
    (hG : ∀ z ∈ tsupport v, ∀ k i j, |ch.Γs z k i j| ≤ G)
    (hρ0 : 0 < ρmin) (hρle : ρmin ≤ ρmax)
    (hρ : ∀ z ∈ tsupport v, ρmin ≤ ch.weight r z ∧ ch.weight r z ≤ ρmax) :
    ∫ z, ch.weight r z * frob (ch.frameD v z) ≤
      4 * (36 * (ρmax / ρmin)) * (∫ z, ch.weight r z * ‖ch.dsF F v z‖ ^ 2) +
      (2 * (36 * (ρmax / ρmin)) * (9 * (Φ + 3 * G) ^ 2 + 6 * N * B ^ 2) + 6 * N * B ^ 2) *
        ∫ z, ch.weight r z * ‖v z‖ ^ 2 :=
  scat_korn_glob_loc ch s φ a θ (fun _ => ρmin) hv hvc hvr hφ hsq hB hN hspan hfr hη hΦ hG
    (div_nonneg (hρ0.le.trans hρle) hρ0.le) (fun _ _ => hρ0) fun _ _ z hz =>
      ⟨(hρ z hz.2).1, by rw [div_mul_cancel₀ _ hρ0.ne']; exact (hρ z hz.2).2⟩

/-! ### `G` from compactness -/

/-- On a compact set the symmetrized connection coefficients are bounded. -/
theorem exists_Γs_bound {S : Set E3} (hS : IsCompact S) :
    ∃ G, ∀ z ∈ S, ∀ k i j, |ch.Γs z k i j| ≤ G := by
  have hc : ∀ k i j, Continuous fun z => |ch.Γs z k i j| := fun k i j =>
    ((((ch.contDiff_Γ k i j).continuous).add (ch.contDiff_Γ k j i).continuous).div_const 2).abs
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (f := fun z => ∑ k, ∑ i, ∑ j,
    |ch.Γs z k i j|) (continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => hc k i j).continuousOn
  refine ⟨C, fun z hz k i j => ?_⟩
  have h := hC z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
  refine le_trans ?_ h
  refine le_trans ?_ (Finset.single_le_sum (fun k _ => by positivity) (Finset.mem_univ k))
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => by positivity) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j => |ch.Γs z k i j|) (fun j _ => abs_nonneg _)
    (Finset.mem_univ j)

/-! ### The box hypotheses on the polar cap chart (#1686) -/

section Polar

open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (xc ρc s₀ scale polarCapChart ρc_eq
  fderiv_xc ρc_pos contDiff_xc Form3D witnessChart witness_mem_region)

/-- The frozen frame scales at `x = xⱼ`: `(xⱼ²/(s₀ + xⱼ), xⱼ, xⱼ)`. -/
def sj (s xj : ℝ) (i : Fin 3) : ℝ := if i = 0 then xj ^ 2 / (s + xj) else xj

/-- The frozen frame `aᵢ = sⱼᵢ eᵢ`. -/
def aj (s xj : ℝ) (i : Fin 3) : E3 := sj s xj i • EuclideanSpace.single i 1

/-- Its coframe `θₗ = sⱼₗ⁻¹ e*ₗ`. -/
def θj (s xj : ℝ) (l : Fin 3) : E3 →L[ℝ] ℝ :=
  (sj s xj l)⁻¹ • (EuclideanSpace.proj l : E3 →L[ℝ] ℝ)

theorem sj_pos {s xj : ℝ} (hs : 0 < s) (hxj : 0 < xj) (i : Fin 3) : 0 < sj s xj i := by
  unfold sj; split_ifs <;> positivity

theorem span_aj {s xj : ℝ} (hs : 0 < s) (hxj : 0 < xj) (b : E3) :
    b = ∑ i, θj s xj i b • aj s xj i := by
  have h := fun i => (sj_pos hs hxj i).ne'
  ext k
  fin_cases k <;> simp [θj, aj, Fin.sum_univ_three] <;> field_simp [h]

/-- The relative variation of `x ↦ x²/(s + x)`: `≤ 4δ` when `|x − y| ≤ δ y`, `δ ≤ 1/2`. -/
theorem ratio_le {s x y δ : ℝ} (hs : 0 < s) (hy : 0 < y) (hδ : δ ≤ 1 / 2)
    (hxy : |x - y| ≤ δ * y) :
    |x ^ 2 / (s + x) - y ^ 2 / (s + y)| ≤ 4 * δ * (y ^ 2 / (s + y)) := by
  have hab := abs_le.1 hxy
  have hδ0 : 0 ≤ δ := by
    by_contra h; push Not at h; nlinarith [abs_nonneg (x - y)]
  have hx : y / 2 ≤ x := by nlinarith
  have hx0 : 0 < x := by linarith
  have h1 : 0 < s + x := by linarith
  have h2 : 0 < s + y := by linarith
  rw [div_sub_div _ _ h1.ne' h2.ne', abs_div, abs_of_pos (mul_pos h1 h2), div_le_iff₀
    (mul_pos h1 h2)]
  have e : x ^ 2 * (s + y) - (s + x) * y ^ 2 = (x - y) * (x * y + s * x + s * y) := by ring
  have hR : 4 * δ * (y ^ 2 / (s + y)) * ((s + x) * (s + y)) = 4 * δ * y ^ 2 * (s + x) := by
    field_simp
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < x * y + s * x + s * y), hR]
  have h3 : |x - y| * (x * y + s * x + s * y) ≤ δ * y * (x * y + s * x + s * y) :=
    mul_le_mul_of_nonneg_right hxy (by positivity)
  have h4 : x ≤ 3 * y := by nlinarith
  have h5 : x * y + s * x + s * y ≤ 4 * y * (s + x) := by
    nlinarith [mul_le_mul_of_nonneg_left h4 hs.le, mul_pos hx0 hy]
  have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hδ0 hy.le)
  linarith

variable {O : E3 ≃ₗᵢ[ℝ] E3} {rr d η η₂ : ℝ} {Gm : Form3D} {hs : 0 < s₀ rr d η}
  {hGm : ThinCapDefs3D.SmoothMetric Gm}

/-- `θₗ(Vᵢ − aᵢ)` on the polar chart: `(sᵢ(w) − sⱼᵢ)/sⱼᵢ` on the diagonal, `0` off it. -/
theorem θj_frame_sub (xj : ℝ) (w : E3) (i l : Fin 3) :
    θj (s₀ rr d η) xj l ((polarCapChart O rr d η η₂ Gm hs hGm).frame w i - aj (s₀ rr d η) xj i) =
      if l = i then (scale rr d η w i - sj (s₀ rr d η) xj i) / sj (s₀ rr d η) xj i else 0 := by
  change (sj (s₀ rr d η) xj l)⁻¹ * (scale rr d η w i • EuclideanSpace.single i 1 -
    aj (s₀ rr d η) xj i : E3) l = _
  simp only [aj, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  by_cases h : l = i
  · subst h; simp; ring
  · simp [h]

/-- **Relative frame freezing on a polar box.** If `|x − xⱼ| ≤ δ xⱼ` with `δ ≤ 1/2`, the frame
is frozen at `aⱼ` with relative error `4δ`. -/
theorem polar_hfr {xj δ : ℝ} (hxj : 0 < xj) (hδ : δ ≤ 1 / 2) {w : E3}
    (hx : |xc rr d η w - xj| ≤ δ * xj) (i l : Fin 3) :
    |θj (s₀ rr d η) xj l ((polarCapChart O rr d η η₂ Gm hs hGm).frame w i -
      aj (s₀ rr d η) xj i)| ≤ 4 * δ := by
  have hδ0 : 0 ≤ δ := by
    by_contra h; push Not at h; nlinarith [abs_nonneg (xc rr d η w - xj)]
  rw [θj_frame_sub]
  by_cases hli : l = i
  swap
  · simp only [hli, ↓reduceIte, abs_zero]; positivity
  simp only [hli, ↓reduceIte]
  have hsj := sj_pos hs hxj i
  rw [abs_div, abs_of_pos hsj, div_le_iff₀ hsj]
  by_cases hi : i = 0
  · subst hi
    simp only [sj, scale, ↓reduceIte, ρc_eq]
    exact ratio_le hs hxj hδ hx
  · simp only [sj, scale, hi, ↓reduceIte]
    nlinarith

/-- `Vᵢ(F/x) = -F` for `i = 0` and `0` otherwise on the polar chart, so `Φ = |F|`. -/
theorem polar_hφ (F : ℝ) {w : E3} (hw : xc rr d η w ≠ 0) (i : Fin 3) :
    |fderiv ℝ (fun y => F / (polarCapChart O rr d η η₂ Gm hs hGm).x y) w
      ((polarCapChart O rr d η η₂ Gm hs hGm).frame w i)| ≤ |F| := by
  have hd := (hasDerivAt_const (w 0) F).div (PolarCapScatChart3D.hasDerivAt_xf (r := rr)
    (d := d) (η := η) (w 0)) hw
  have e := PolarCapScatChart3D.fderiv_comp_zero hd
    (scale rr d η w i • EuclideanSpace.single i 1)
  change |fderiv ℝ (fun y : E3 => F / (s₀ rr d η * (rexp (y 0) - 1))) w
    (scale rr d η w i • EuclideanSpace.single i 1)| ≤ |F|
  rw [show (fun y : E3 => F / (s₀ rr d η * (rexp (y 0) - 1))) = fun y : E3 =>
    ((fun _ : ℝ => F) / fun t : ℝ => s₀ rr d η * (rexp t - 1)) (y 0) from rfl, e]
  have hρ := (ρc_pos hs w).ne'
  have hx' : s₀ rr d η * (rexp (w 0) - 1) ≠ 0 := hw
  by_cases hi : i = 0
  · subst hi
    simp only [scale, ↓reduceIte, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_one]
    have hρ' : s₀ rr d η * rexp (w 0) ≠ 0 := hρ
    rw [show (0 * (s₀ rr d η * (rexp (w 0) - 1)) - F * (s₀ rr d η * rexp (w 0))) /
        (s₀ rr d η * (rexp (w 0) - 1)) ^ 2 * (xc rr d η w ^ 2 / ρc rr d η w) = -F by
      have h1 : rexp (w 0) - 1 ≠ 0 := (mul_ne_zero_iff.1 hx').2
      have h2 : s₀ rr d η ≠ 0 := hs.ne'
      simp only [xc, ρc]; field_simp; ring]
    simp
  · simp [Ne.symm hi]

/-- The weight is between its values at the ends of `[(1-δ)xⱼ, (1+δ)xⱼ]`. -/
theorem rpow_between {A t B p : ℝ} (hA : 0 < A) (hAt : A ≤ t) (htB : t ≤ B) :
    min (A ^ p) (B ^ p) ≤ t ^ p ∧ t ^ p ≤ max (A ^ p) (B ^ p) := by
  rcases le_total 0 p with hp | hp
  · exact ⟨min_le_left _ _ |>.trans (Real.rpow_le_rpow hA.le hAt hp),
      (Real.rpow_le_rpow (hA.le.trans hAt) htB hp).trans (le_max_right _ _)⟩
  · exact ⟨min_le_right _ _ |>.trans (Real.rpow_le_rpow_of_nonpos (hA.trans_le hAt) htB hp),
      (Real.rpow_le_rpow_of_nonpos hA hAt hp).trans (le_max_left _ _)⟩

/-- **Korn on a box of the polar cap chart (3c-glob, U2).** Let `S` be a compact subset of
the region on which `|x − xⱼ| ≤ δ xⱼ` with `δ ≤ 1/34`. Then the box hypotheses of `scat_korn_rel`
hold with the frozen frame `aⱼ` (relative error `κ = 4δ`, `9κ² ≤ 1/8`), `Φ = |F|`, the weight
bounds at `(1 ∓ δ) xⱼ`, and some `G` (compactness), so Korn's inequality holds on `S`. -/
theorem polar_box_korn {S : Set E3} (hSc : IsCompact S)
    (hSr : S ⊆ (polarCapChart O rr d η η₂ Gm hs hGm).region) {xj δ : ℝ} (hxj : 0 < xj)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 34) (hx : ∀ w ∈ S, |xc rr d η w - xj| ≤ δ * xj) (F q : ℝ) :
    ∃ G, ∀ v : E3 → Vec3C, ContDiff ℝ 2 v → HasCompactSupport v → tsupport v ⊆ S →
      ∫ z, (polarCapChart O rr d η η₂ Gm hs hGm).weight q z *
          frob ((polarCapChart O rr d η η₂ Gm hs hGm).frameD v z) ≤
        36 * (max (((1 + δ) * xj) ^ (2 * q - 4)) (((1 - δ) * xj) ^ (2 * q - 4)) /
          min (((1 - δ) * xj) ^ (2 * q - 4)) (((1 + δ) * xj) ^ (2 * q - 4))) *
        ((∫ z, (polarCapChart O rr d η η₂ Gm hs hGm).weight q z *
            ‖(polarCapChart O rr d η η₂ Gm hs hGm).dsF F v z‖ ^ 2) +
          9 * (|F| + 3 * G) ^ 2 * ∫ z, (polarCapChart O rr d η η₂ Gm hs hGm).weight q z *
            ‖v z‖ ^ 2) := by
  set P := polarCapChart O rr d η η₂ Gm hs hGm
  obtain ⟨G, hG⟩ := exists_Γs_bound P hSc
  refine ⟨G, fun v hv hvc hvS => ?_⟩
  have hA : 0 < (1 - δ) * xj := mul_pos (by linarith) hxj
  have hxw : ∀ w ∈ S, (1 - δ) * xj ≤ xc rr d η w ∧ xc rr d η w ≤ (1 + δ) * xj := fun w hw => by
    have := abs_le.1 (hx w hw); constructor <;> nlinarith
  have hmin : 0 < min (((1 - δ) * xj) ^ (2 * q - 4)) (((1 + δ) * xj) ^ (2 * q - 4)) :=
    lt_min (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos (by nlinarith) _)
  refine (scat_korn_box P hSr (a := aj (s₀ rr d η) xj) (θ := θj (s₀ rr d η) xj) (κ := 4 * δ)
    (span_aj hs hxj) (fun w hw i l => polar_hfr hxj (by linarith) (hx w hw) i l)
    (by nlinarith) (fun w hw i => polar_hφ F (hSr hw).1.ne' i) hG hmin
    (fun w hw => ?_) hv hvc hvS).trans_eq (by rw [max_comm])
  obtain ⟨h1, h2⟩ := hxw w hw
  exact rpow_between hA h1 h2

/-- The base point `(log (20/19), 0, 0)` of `witnessChart` (`x = 1/10`, `Ψ w = e₀`). -/
def wStar : E3 := !₂[Real.log (20 / 19), 0, 0]

theorem xc_wStar : xc 1 1 (1 / 10) wStar = 1 / 10 := by
  have hexp : rexp (wStar 0) = 20 / 19 := by
    simp [wStar, Real.exp_log (by norm_num : (0 : ℝ) < 20 / 19)]
  simp only [xc, hexp, s₀]; norm_num

/-- **A box with a moving frame (U2 instance).** On the witness chart of #1686 there is a
compact box `S` in the region, containing `wStar` with a neighbourhood of it, on which
`|x − 1/10| ≤ (1/34)(1/10)` and the frame takes two different values. -/
theorem witness_box : ∃ S : Set E3, IsCompact S ∧ S ⊆ witnessChart.region ∧
    (∃ U, IsOpen U ∧ wStar ∈ U ∧ U ⊆ S) ∧
    (∃ w ∈ S, witnessChart.frame w 1 ≠ witnessChart.frame wStar 1) ∧
    ∀ w ∈ S, |xc 1 1 (1 / 10) w - 1 / 10| ≤ 1 / 34 * (1 / 10) := by
  have hmem : wStar ∈ witnessChart.region := witness_mem_region
  obtain ⟨t, ht, hball⟩ := Metric.isOpen_iff.1 witnessChart.isOpen_region wStar hmem
  have hxc : Continuous (xc 1 1 (1 / 10)) := (contDiff_xc (n := 0)).continuous
  set S := Metric.closedBall wStar (t / 2) ∩ {w | |xc 1 1 (1 / 10) w - 1 / 10| ≤ 1 / 34 * (1 / 10)}
  refine ⟨S, (isCompact_closedBall _ _).inter_right
    (isClosed_le ((hxc.sub continuous_const).abs) continuous_const), ?_, ?_, ?_, fun w hw => hw.2⟩
  · exact fun w hw => hball (Metric.closedBall_subset_ball (by linarith) hw.1)
  · refine ⟨Metric.ball wStar (t / 2) ∩ {w | |xc 1 1 (1 / 10) w - 1 / 10| < 1 / 34 * (1 / 10)},
      Metric.isOpen_ball.inter (isOpen_lt ((hxc.sub continuous_const).abs) continuous_const),
      ⟨Metric.mem_ball_self (by linarith), by change |_ - _| < _; rw [xc_wStar]; norm_num⟩,
      fun w hw => ⟨Metric.ball_subset_closedBall hw.1, by
        have h : |xc 1 1 (1 / 10) w - 1 / 10| < 1 / 34 * (1 / 10) := hw.2
        exact h.le⟩⟩
  · set τ := min (t / 4) (Real.log (1 + 1 / 1000))
    have hτ0 : 0 < τ := lt_min (by linarith) (Real.log_pos (by norm_num))
    have hτ1 : rexp τ ≤ 1 + 1 / 1000 := by
      calc rexp τ ≤ rexp (Real.log (1 + 1 / 1000)) := Real.exp_le_exp.2 (min_le_right _ _)
        _ = _ := Real.exp_log (by norm_num)
    have hτ2 : 1 < rexp τ := Real.one_lt_exp_iff.2 hτ0
    set w := wStar + τ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    have hw0 : xc 1 1 (1 / 10) w = 2 * rexp τ - 19 / 10 := by
      have : rexp (w 0) = 20 / 19 * rexp τ := by
        simp [w, wStar, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 20 / 19)]
      simp only [xc, this, s₀]; ring
    refine ⟨w, ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      simp only [w, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hτ0,
        PiLp.norm_single, norm_one, mul_one]
      linarith [show τ ≤ t / 4 from min_le_left _ _]
    · change |xc 1 1 (1 / 10) w - 1 / 10| ≤ _
      rw [hw0, abs_le]; constructor <;> linarith
    · intro h
      have := congrArg (fun u : E3 => u 1) h
      simp only [PolarCapScatChart3D.polarCapChart, PolarCapScatChart3D.frame, scale,
        one_ne_zero, ↓reduceIte, PiLp.smul_apply, PolarCapScatChart3D.e,
        PiLp.single_apply, smul_eq_mul, mul_one] at this
      rw [hw0, xc_wStar] at this
      linarith

/-- **Korn on the witness box**, with the frame frozen at relative error `κ = 4/34 > 0`. -/
theorem witness_box_korn (F q : ℝ) : ∃ S : Set E3, (∃ U, IsOpen U ∧ wStar ∈ U ∧ U ⊆ S) ∧
    (∃ w ∈ S, witnessChart.frame w 1 ≠ witnessChart.frame wStar 1) ∧ ∃ G,
    ∀ v : E3 → Vec3C, ContDiff ℝ 2 v → HasCompactSupport v → tsupport v ⊆ S →
      ∫ z, witnessChart.weight q z * frob (witnessChart.frameD v z) ≤
        36 * (max (((1 + 1 / 34) * (1 / 10)) ^ (2 * q - 4))
            (((1 - 1 / 34) * (1 / 10)) ^ (2 * q - 4)) /
          min (((1 - 1 / 34) * (1 / 10)) ^ (2 * q - 4))
            (((1 + 1 / 34) * (1 / 10)) ^ (2 * q - 4))) *
        ((∫ z, witnessChart.weight q z * ‖witnessChart.dsF F v z‖ ^ 2) +
          9 * (|F| + 3 * G) ^ 2 * ∫ z, witnessChart.weight q z * ‖v z‖ ^ 2) := by
  obtain ⟨S, hSc, hSr, hU, hmove, hx⟩ := witness_box
  exact ⟨S, hU, hmove, polar_box_korn hSc hSr (by norm_num) (by norm_num) le_rfl hx F q⟩

end Polar

end MathlibExt.Analysis.Scattering.ScatKornGlobal3D
