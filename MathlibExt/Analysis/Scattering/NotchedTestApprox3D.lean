/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D

/-!
# Interior Cutoff Approximation of Tests Vanishing on `∂Q_L` (`AH88N` rung 1b, box half)

`H¹₀` on a general domain (the notched cube of `AH91`, built by `AH94`) is the closure of `C²`
functions with **compact support** in the domain. The slab tests of `AH88W`
(`front_slab_vanish_of_patch_normal_zero`) only **vanish on `∂Q_L`**. To feed them to a weak
solution on the notched cube one needs: a `C²` function vanishing on `∂Q_L` is an `H¹(Q_L)` limit
of `C²` functions supported in a compact subcube.

`exists_interiorCutoff_approx`: for `φ ∈ C²` vanishing on `∂Q_L` and every `δ > 0` there is a
`C²` cutoff `θ`, vanishing where some `|x i| ≥ L/2 - η` (`η > 0`), with
`‖embH1 (θ φ) - embH1 φ‖ ≤ δ` in `H1Box3 L`.

## Route

`θ(x) = ∏ᵢ e_ε(x i)` with a one-dimensional `smoothTransition` edge cutoff `e_ε`, equal to `1`
on `[-L/2 + 2ε/3, L/2 - 2ε/3]` and `0` within `ε/3` of `±L/2`, with `|e_ε'| ≤ 6K/ε`. The
difference `θφ - φ` vanishes, with its gradient, off the layer `{∃ i, L/2 - ε < |x i|}`. On the
layer: `|θ - 1| ≤ 1`, and `|φ(x)| ≤ M (L/2 - |x i|)` by the mean value theorem along axis `i` to
the face (where `φ = 0`), so `|φ ∂ᵢθ| ≤ M ε · 6K/ε = 6KM`. Hence `|jet4 (θφ - φ)| ≤ D` on the
layer, `D` independent of `ε`, and the layer has measure `≤ 6 ε L²`.

## Honest scope

* Box half only. The transfer to `H¹₀` of the notched cube (restriction to `Ω`, and `θφ` compactly
  supported in `Ω` when `φ` also vanishes near the notch) uses `AH94`'s definitions and lives next
  to them.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.NotchedTestApprox3D

open scoped RealInnerProductSpace ENNReal
open MeasureTheory Filter Topology Real
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D

/-! ## Section 1: The one-dimensional edge cutoff -/

section EdgeCut

/-- One-dimensional edge cutoff: `1` on `[-L/2 + 2ε/3, L/2 - 2ε/3]`, `0` within `ε/3` of `±L/2`. -/
noncomputable def edgeCut (L ε t : ℝ) : ℝ :=
  smoothTransition ((t + L / 2 - ε / 3) * (3 / ε)) *
    smoothTransition ((L / 2 - ε / 3 - t) * (3 / ε))

lemma contDiff_edgeCut (L ε : ℝ) {n : ℕ∞} : ContDiff ℝ n (edgeCut L ε) := by
  unfold edgeCut
  have ha : ContDiff ℝ n (fun t : ℝ => (t + L / 2 - ε / 3) * (3 / ε)) :=
    ((contDiff_id.add contDiff_const).sub contDiff_const).mul contDiff_const
  have hb : ContDiff ℝ n (fun t : ℝ => (L / 2 - ε / 3 - t) * (3 / ε)) :=
    (contDiff_const.sub contDiff_id).mul contDiff_const
  exact (smoothTransition.contDiff.comp ha).mul (smoothTransition.contDiff.comp hb)

lemma edgeCut_nonneg (L ε t : ℝ) : 0 ≤ edgeCut L ε t :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

lemma edgeCut_le_one (L ε t : ℝ) : edgeCut L ε t ≤ 1 :=
  by
    unfold edgeCut
    nlinarith [smoothTransition.le_one ((t + L / 2 - ε / 3) * (3 / ε)),
      smoothTransition.nonneg ((t + L / 2 - ε / 3) * (3 / ε)),
      smoothTransition.le_one ((L / 2 - ε / 3 - t) * (3 / ε)),
      smoothTransition.nonneg ((L / 2 - ε / 3 - t) * (3 / ε))]

lemma edgeCut_eq_zero {L ε t : ℝ} (hε : 0 < ε) (ht : L / 2 - ε / 3 ≤ |t|) :
    edgeCut L ε t = 0 := by
  have h3 : 0 < 3 / ε := by positivity
  unfold edgeCut
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at ht
    rw [smoothTransition.zero_of_nonpos (x := (L / 2 - ε / 3 - t) * (3 / ε)) (by nlinarith),
      mul_zero]
  · rw [abs_of_nonpos h] at ht
    rw [smoothTransition.zero_of_nonpos (x := (t + L / 2 - ε / 3) * (3 / ε)) (by nlinarith),
      zero_mul]

lemma edgeCut_eq_one {L ε t : ℝ} (hε : 0 < ε) (ht : |t| ≤ L / 2 - 2 * ε / 3) :
    edgeCut L ε t = 1 := by
  have h3 : ε / 3 * (3 / ε) = 1 := by field_simp
  have h3p : 0 < 3 / ε := by positivity
  have ht' := abs_le.mp ht
  unfold edgeCut
  rw [smoothTransition.one_of_one_le (by nlinarith), smoothTransition.one_of_one_le (by nlinarith),
    mul_one]

/-- A uniform bound for the derivative of `smoothTransition`. -/
lemma exists_bound_deriv_smoothTransition :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, |deriv smoothTransition y| ≤ K := by
  have hc : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun y => ?_⟩
  by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
  · exact (Real.norm_eq_abs _ ▸ hK y hy).trans (le_max_left _ _)
  · rcases not_and_or.mp hy with hy | hy
    · push Not at hy
      have hev : smoothTransition =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hy) fun z hz =>
          smoothTransition.zero_of_nonpos (le_of_lt hz)
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
    · push Not at hy
      have hev : smoothTransition =ᶠ[𝓝 y] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hy) fun z hz =>
          smoothTransition.one_of_one_le (le_of_lt hz)
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _

lemma abs_deriv_edgeCut_le {L ε K : ℝ} (hε : 0 < ε)
    (hK : ∀ y : ℝ, |deriv smoothTransition y| ≤ K) (t : ℝ) :
    |deriv (edgeCut L ε) t| ≤ 6 * K / ε := by
  have hs : ∀ y : ℝ, HasDerivAt smoothTransition (deriv smoothTransition y) y := fun y =>
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero y).hasDerivAt
  have ha : HasDerivAt (fun t : ℝ => (t + L / 2 - ε / 3) * (3 / ε)) (1 * (3 / ε)) t :=
    (((hasDerivAt_id t).add_const (L / 2)).sub_const (ε / 3)).mul_const (3 / ε)
  have hb : HasDerivAt (fun t : ℝ => (L / 2 - ε / 3 - t) * (3 / ε)) (-1 * (3 / ε)) t :=
    ((hasDerivAt_id t).const_sub (L / 2 - ε / 3)).mul_const (3 / ε)
  have hd := ((hs _).comp t ha).mul ((hs _).comp t hb)
  have hd' : HasDerivAt (edgeCut L ε) _ t := hd
  rw [hd'.deriv]
  have h3 : 0 < 3 / ε := by positivity
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  set a := deriv smoothTransition ((t + L / 2 - ε / 3) * (3 / ε))
  set b := deriv smoothTransition ((L / 2 - ε / 3 - t) * (3 / ε))
  set sa := smoothTransition ((t + L / 2 - ε / 3) * (3 / ε))
  set sb := smoothTransition ((L / 2 - ε / 3 - t) * (3 / ε))
  have hsa0 : 0 ≤ sa := smoothTransition.nonneg _
  have hsa1 : sa ≤ 1 := smoothTransition.le_one _
  have hsb0 : 0 ≤ sb := smoothTransition.nonneg _
  have hsb1 : sb ≤ 1 := smoothTransition.le_one _
  have hab : |a| ≤ K := hK _
  have hbb : |b| ≤ K := hK _
  simp only [Function.comp_apply]
  calc |a * (1 * (3 / ε)) * sb + sa * (b * (-1 * (3 / ε)))|
      ≤ |a * (1 * (3 / ε)) * sb| + |sa * (b * (-1 * (3 / ε)))| := abs_add_le _ _
    _ = |a| * (3 / ε) * sb + sa * (|b| * (3 / ε)) := by
        simp only [abs_mul, abs_of_nonneg hsb0, abs_of_nonneg hsa0, one_mul,
          neg_one_mul, abs_neg, abs_of_pos h3]
    _ ≤ K * (3 / ε) * 1 + 1 * (K * (3 / ε)) := by gcongr
    _ = 6 * K / ε := by ring

lemma deriv_edgeCut_eq_zero {L ε t : ℝ} (hε : 0 < ε) (ht : |t| < L / 2 - 2 * ε / 3) :
    deriv (edgeCut L ε) t = 0 := by
  have hopen : IsOpen {s : ℝ | |s| < L / 2 - 2 * ε / 3} :=
    isOpen_lt continuous_abs continuous_const
  have hev : edgeCut L ε =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
    Filter.eventually_of_mem (hopen.mem_nhds ht) fun s hs => edgeCut_eq_one hε (le_of_lt hs)
  rw [hev.deriv_eq, deriv_const]

end EdgeCut

/-! ## Section 2: The three-dimensional interior cutoff -/

section InteriorCut

/-- Interior cutoff `θ(x) = ∏ᵢ e_ε(x i)` on `Q_L`. -/
noncomputable def interiorCut (L ε : ℝ) (x : R3) : ℝ :=
  ∏ i : Fin 3, edgeCut L ε (x i)

lemma contDiff_interiorCut (L ε : ℝ) {n : ℕ∞} : ContDiff ℝ n (interiorCut L ε) := by
  have heq : interiorCut L ε = fun x : R3 =>
      edgeCut L ε (x 0) * edgeCut L ε (x 1) * edgeCut L ε (x 2) := by
    funext x; unfold interiorCut; rw [Fin.prod_univ_three]
  rw [heq]
  have h0 := (contDiff_edgeCut L ε (n := n)).comp
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h1 := (contDiff_edgeCut L ε (n := n)).comp
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 := (contDiff_edgeCut L ε (n := n)).comp
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  exact (h0.mul h1).mul h2

lemma interiorCut_nonneg (L ε : ℝ) (x : R3) : 0 ≤ interiorCut L ε x :=
  Finset.prod_nonneg fun i _ => edgeCut_nonneg L ε (x i)

lemma interiorCut_le_one (L ε : ℝ) (x : R3) : interiorCut L ε x ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => edgeCut_nonneg L ε (x i)) fun i _ => edgeCut_le_one L ε (x i)

lemma interiorCut_eq_zero {L ε : ℝ} (hε : 0 < ε) {x : R3} {i : Fin 3}
    (hx : L / 2 - ε / 3 ≤ |x i|) : interiorCut L ε x = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (edgeCut_eq_zero hε hx)

lemma gradVec_interiorCut (L ε : ℝ) (x : R3) (j : Fin 3) :
    gradVec (interiorCut L ε) x j =
      deriv (edgeCut L ε) (x j) * ∏ i ∈ Finset.univ.erase j, edgeCut L ε (x i) := by
  have hline : HasDerivAt (fun t : ℝ => interiorCut L ε (x + t • EuclideanSpace.single j (1 : ℝ)))
      (gradVec (interiorCut L ε) x j) 0 := by
    have hl : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
    have hfd : HasFDerivAt (interiorCut L ε) (fderiv ℝ (interiorCut L ε) x)
        (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
      rw [zero_smul, add_zero]
      exact ((contDiff_interiorCut L ε (n := 1)).differentiable one_ne_zero x).hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hl
  have hfun : (fun t : ℝ => interiorCut L ε (x + t • EuclideanSpace.single j (1 : ℝ))) =
      fun t => edgeCut L ε (x j + t) * ∏ i ∈ Finset.univ.erase j, edgeCut L ε (x i) := by
    funext t; unfold interiorCut
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · congr 1
      change (x + t • EuclideanSpace.single j (1 : ℝ)) j = x j + t
      simp [PiLp.add_apply, PiLp.smul_apply]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      congr 1
      change (x + t • EuclideanSpace.single j (1 : ℝ)) i = x i
      simp [PiLp.add_apply, PiLp.smul_apply, hij]
  have hd2 : HasDerivAt (fun t : ℝ => edgeCut L ε (x j + t) *
        ∏ i ∈ Finset.univ.erase j, edgeCut L ε (x i))
      (deriv (edgeCut L ε) (x j) * ∏ i ∈ Finset.univ.erase j, edgeCut L ε (x i)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => edgeCut L ε (x j + t)) (deriv (edgeCut L ε) (x j)) 0 := by
      have hshift : HasDerivAt (fun t : ℝ => x j + t) 1 (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (x j)
      have hm : HasDerivAt (edgeCut L ε) (deriv (edgeCut L ε) (x j)) (x j + 0) := by
        rw [add_zero]
        exact ((contDiff_edgeCut L ε (n := 1)).differentiable one_ne_zero (x j)).hasDerivAt
      exact (hm.comp (0 : ℝ) hshift).congr_deriv (mul_one _)
    exact h1.mul_const _
  rw [hfun] at hline
  exact hline.unique hd2

lemma abs_gradVec_interiorCut_le {L ε K : ℝ} (hε : 0 < ε)
    (hK : ∀ y : ℝ, |deriv smoothTransition y| ≤ K) (x : R3) (j : Fin 3) :
    |gradVec (interiorCut L ε) x j| ≤ 6 * K / ε := by
  rw [gradVec_interiorCut, abs_mul]
  have hp0 : 0 ≤ ∏ i ∈ Finset.univ.erase j, edgeCut L ε (x i) :=
    Finset.prod_nonneg fun i _ => edgeCut_nonneg L ε (x i)
  have hp1 : ∏ i ∈ Finset.univ.erase j, edgeCut L ε (x i) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => edgeCut_nonneg L ε (x i)) fun i _ => edgeCut_le_one L ε (x i)
  rw [abs_of_nonneg hp0]
  calc |deriv (edgeCut L ε) (x j)| * ∏ i ∈ Finset.univ.erase j, edgeCut L ε (x i)
      ≤ (6 * K / ε) * 1 :=
        mul_le_mul (abs_deriv_edgeCut_le (L := L) hε hK (x j)) hp1 hp0
          ((abs_nonneg _).trans (abs_deriv_edgeCut_le (L := L) hε hK (x j)))
    _ = 6 * K / ε := mul_one _

lemma gradVec_interiorCut_eq_zero {L ε : ℝ} (hε : 0 < ε) {x : R3} {j : Fin 3}
    (hx : |x j| < L / 2 - 2 * ε / 3) : gradVec (interiorCut L ε) x j = 0 := by
  rw [gradVec_interiorCut, deriv_edgeCut_eq_zero hε hx, zero_mul]

/-- `θ = 1` near every point all of whose coordinates are at least `ε` inside. -/
lemma interiorCut_eventuallyEq_one {L ε : ℝ} (hε : 0 < ε) {x : R3}
    (hx : ∀ i : Fin 3, |x i| ≤ L / 2 - ε) :
    interiorCut L ε =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
  have hopen : IsOpen {z : R3 | ∀ i : Fin 3, |z i| < L / 2 - 2 * ε / 3} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs) continuous_const
  have hmem : x ∈ {z : R3 | ∀ i : Fin 3, |z i| < L / 2 - 2 * ε / 3} := fun i => by
    have := hx i; linarith
  exact Filter.eventually_of_mem (hopen.mem_nhds hmem) fun z hz =>
    Finset.prod_eq_one fun i _ => edgeCut_eq_one hε (le_of_lt (hz i))

end InteriorCut

/-! ## Section 3: Pointwise estimates on the layer -/

section Estimates

/-- Gradient of a product, componentwise. -/
lemma gradVec_mul_nt {a b : R3 → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (x : R3) (j : Fin 3) :
    gradVec (fun z => a z * b z) x j = a x * gradVec b x j + gradVec a x j * b x := by
  unfold gradVec
  have h1 := (ha.differentiable one_ne_zero x).hasFDerivAt
  have h2 := (hb.differentiable one_ne_zero x).hasFDerivAt
  have hm : HasFDerivAt (fun z => a z * b z) (a x • fderiv ℝ b x + b x • fderiv ℝ a x) x :=
    h1.mul h2
  rw [hm.fderiv]
  change a x * fderiv ℝ b x (EuclideanSpace.single j 1) +
    b x * fderiv ℝ a x (EuclideanSpace.single j 1) = _
  ring

lemma coord_eq_inner (x : R3) (k : Fin 3) : x k = ⟪b3 k, x⟫ := by
  simp [b3, EuclideanSpace.inner_single_left]

/-- Moving `x` along axis `i` to coordinate `t` gives the face point `boxPoint b3 i t y`. -/
lemma add_smul_single_eq_boxPoint (x : R3) (i : Fin 3) (t : ℝ) :
    x + (t - x i) • EuclideanSpace.single i (1 : ℝ) =
      boxPoint b3 i t (fun k => x (i.succAbove k)) := by
  ext k
  rw [coord_eq_inner (boxPoint b3 i t _) k]
  refine Fin.succAboveCases i ?_ ?_ k
  · rw [boxPoint_inner_same]
    simp [PiLp.add_apply, PiLp.smul_apply]
  · intro m
    rw [boxPoint_inner_succAbove]
    simp [PiLp.add_apply, PiLp.smul_apply, Fin.succAbove_ne i m]

lemma coord_mem_Ioc_of_mem_box {L : ℝ} {x : R3} (hx : x ∈ boxSetND b3 L) (k : Fin 3) :
    x k ∈ Set.Ioc (-L / 2) (L / 2) := by
  rw [coord_eq_inner x k]; exact hx k

lemma norm_le_of_coords {L : ℝ} (hL : 0 < L) {z : R3}
    (hz : ∀ k : Fin 3, |z k| ≤ L / 2) : ‖z‖ ≤ 2 * L := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have h0 := sq_le_sq' (abs_le.mp (hz 0)).1 (abs_le.mp (hz 0)).2
  have h1 := sq_le_sq' (abs_le.mp (hz 1)).1 (abs_le.mp (hz 1)).2
  have h2 := sq_le_sq' (abs_le.mp (hz 2)).1 (abs_le.mp (hz 2)).2
  rw [Real.sqrt_le_left (by positivity)]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith

/-- **Distance-to-face bound.** If `φ ∈ C¹` vanishes on `∂Q_L` and `|∂ᵢ φ| ≤ M` on the ball
`‖z‖ ≤ 2L`, then `|φ(x)| ≤ M (L/2 - |x i|)` on `Q_L`. -/
lemma abs_le_of_vanishesBoxBdryR {L M : ℝ} (hL : 0 < L) {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hb : VanishesBoxBdryR L φ)
    (hM : ∀ z : R3, ‖z‖ ≤ 2 * L → ∀ i : Fin 3, |gradVec φ z i| ≤ M)
    {x : R3} (hx : x ∈ boxSetND b3 L) (i : Fin 3) :
    |φ x| ≤ M * (L / 2 - |x i|) := by
  have hxk := coord_mem_Ioc_of_mem_box hx
  have hy : (fun k => x (i.succAbove k)) ∈ boxCube 2 L := fun k _ => hxk (i.succAbove k)
  -- `g t = φ (x + (t - x i) • eᵢ)`.
  let g : ℝ → ℝ := fun t => φ (x + (t - x i) • EuclideanSpace.single i (1 : ℝ))
  have hg : ∀ t, HasDerivAt g
      (gradVec φ (x + (t - x i) • EuclideanSpace.single i (1 : ℝ)) i) t := fun t => by
    have hl : HasDerivAt (fun t : ℝ => x + (t - x i) • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) t := by
      simpa using (((hasDerivAt_id t).sub_const (x i)).smul_const
        (EuclideanSpace.single i (1 : ℝ))).const_add x
    exact ((hφ.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t hl
  have hgx : g (x i) = φ x := by simp [g]
  have hpt : ∀ t, |t| ≤ L / 2 → ∀ s, s ∈ Set.uIcc (x i) t →
      ‖x + (s - x i) • EuclideanSpace.single i (1 : ℝ)‖ ≤ 2 * L := fun t ht s hs => by
    refine norm_le_of_coords hL fun k => ?_
    by_cases hk : k = i
    · subst hk
      have hxs : |x k| ≤ L / 2 := abs_le.mpr ⟨by linarith [(hxk k).1], (hxk k).2⟩
      have hval : (x + (s - x k) • EuclideanSpace.single k (1 : ℝ)) k = s := by
        simp [PiLp.add_apply, PiLp.smul_apply]
      rw [hval]
      rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact abs_le.mpr ⟨by linarith [(abs_le.mp hxs).1, (abs_le.mp ht).1],
          by linarith [(abs_le.mp hxs).2, (abs_le.mp ht).2]⟩
    · have hval : (x + (s - x i) • EuclideanSpace.single i (1 : ℝ)) k = x k := by
        simp [PiLp.add_apply, PiLp.smul_apply, hk]
      rw [hval]
      exact abs_le.mpr ⟨by linarith [(hxk k).1], (hxk k).2⟩
  -- Mean value inequality on `[x i, t]` to the face `t = ±L/2`.
  have hmvt : ∀ t, |t| ≤ L / 2 → g t = 0 → |φ x| ≤ M * |t - x i| := fun t ht hgt => by
    have hbound : ∀ s ∈ Set.uIcc (x i) t, ‖deriv g s‖ ≤ M := fun s hs => by
      rw [(hg s).deriv, Real.norm_eq_abs]; exact hM _ (hpt t ht s hs) i
    have hdiff : ∀ s ∈ Set.uIcc (x i) t, DifferentiableAt ℝ g s := fun s _ =>
      (hg s).differentiableAt
    have h := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound (convex_uIcc (x i) t)
      Set.left_mem_uIcc Set.right_mem_uIcc
    rw [hgt, hgx, zero_sub, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs] at h
    exact h
  rcases le_total 0 (x i) with hpos | hneg
  · have hgt : g (L / 2) = 0 := by
      change φ (x + (L / 2 - x i) • EuclideanSpace.single i (1 : ℝ)) = 0
      rw [add_smul_single_eq_boxPoint]; exact (hb i _ hy).1
    have h := hmvt (L / 2) (by rw [abs_le]; constructor <;> linarith) hgt
    rw [abs_of_nonneg hpos]
    rwa [abs_of_nonneg (by linarith [(hxk i).2] : 0 ≤ L / 2 - x i)] at h
  · have hgt : g (-L / 2) = 0 := by
      change φ (x + (-L / 2 - x i) • EuclideanSpace.single i (1 : ℝ)) = 0
      rw [add_smul_single_eq_boxPoint]; exact (hb i _ hy).2
    have h := hmvt (-L / 2) (by rw [abs_le]; constructor <;> linarith) hgt
    rw [abs_of_nonpos hneg]
    rw [abs_of_neg (by linarith [(hxk i).1] : -L / 2 - x i < 0)] at h
    convert h using 2; ring

end Estimates

/-! ## Section 4: The approximation theorem -/

section Approx

lemma volume_layer_le {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) (i : Fin 3) :
    μBox3 L {x : R3 | L / 2 - ε < |x i|} ≤ ENNReal.ofReal (2 * ε * L ^ 2) := by
  have hmeas : MeasurableSet {x : R3 | L / 2 - ε < |x i|} :=
    measurableSet_lt measurable_const
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs.measurable)
  rw [Measure.restrict_apply hmeas]
  -- Pull back to coordinates.
  have hmp := measurePreserving_boxCoordEquiv b3 (d := 3)
  let T : Set ℝ := Set.Ioo (-L / 2) (-L / 2 + ε) ∪ Set.Ioc (L / 2 - ε) (L / 2)
  let P : Set (Fin 3 → ℝ) :=
    Set.univ.pi fun k => if k = i then T else Set.Ioc (-L / 2) (L / 2)
  have hsub : boxCoordEquiv b3 ⁻¹' ({x : R3 | L / 2 - ε < |x i|} ∩ boxSetND b3 L) ⊆ P := by
    intro c hc
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq] at hc
    obtain ⟨hlay, hbox⟩ := hc
    have hck : ∀ k, c k ∈ Set.Ioc (-L / 2) (L / 2) := fun k => by
      have := hbox k; rwa [boxCoordEquiv_inner] at this
    have hci : boxCoordEquiv b3 c i = c i := by
      rw [coord_eq_inner, boxCoordEquiv_inner]
    rw [hci] at hlay
    intro k _
    by_cases hk : k = i
    · subst hk; simp only [ite_true]
      rcases le_total 0 (c k) with h | h
      · rw [abs_of_nonneg h] at hlay; exact Or.inr ⟨hlay, (hck k).2⟩
      · rw [abs_of_nonpos h] at hlay; exact Or.inl ⟨(hck k).1, by linarith⟩
    · simp only [hk, ite_false]; exact hck k
  have hTvol : volume T ≤ ENNReal.ofReal (2 * ε) := by
    calc volume T ≤ volume (Set.Ioo (-L / 2) (-L / 2 + ε)) + volume (Set.Ioc (L / 2 - ε) (L / 2)) :=
          measure_union_le _ _
      _ = ENNReal.ofReal ε + ENNReal.ofReal ε := by
          rw [Real.volume_Ioo, Real.volume_Ioc]; congr 1 <;> congr 1 <;> ring
      _ = ENNReal.ofReal (2 * ε) := by
          rw [← ENNReal.ofReal_add hε.le hε.le]; congr 1; ring
  calc volume ({x : R3 | L / 2 - ε < |x i|} ∩ boxSetND b3 L)
      = volume (boxCoordEquiv b3 ⁻¹' ({x : R3 | L / 2 - ε < |x i|} ∩ boxSetND b3 L)) :=
        (hmp.measure_preimage (hmeas.inter (measurableSet_boxSetND b3 L)).nullMeasurableSet).symm
    _ ≤ volume P := measure_mono hsub
    _ = ∏ k : Fin 3, volume (if k = i then T else Set.Ioc (-L / 2) (L / 2)) := volume_pi_pi _
    _ ≤ ∏ k : Fin 3, (if k = i then ENNReal.ofReal (2 * ε) else ENNReal.ofReal L) := by
        refine Finset.prod_le_prod fun k _ => ?_
        by_cases hk : k = i
        · simp only [hk, ite_true]; exact hTvol
        · simp only [hk, ite_false, Real.volume_Ioc]; exact le_of_eq (by congr 1; ring)
    _ = ENNReal.ofReal (2 * ε * L ^ 2) := by
        rw [Fin.prod_univ_three]
        fin_cases i <;>
        · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ite_true,
            Fin.reduceEq, ite_false]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring

/-- **`AH88N` rung 1b (box half).** A `C²` function vanishing on `∂Q_L` is an `H¹(Q_L)` limit of
`C²` functions vanishing on a neighbourhood of `∂Q_L`: for every `δ > 0` there is a smooth
`θ`, `0` wherever some `|x i| ≥ L/2 - η`, with `‖embH1 (θ φ) - embH1 φ‖ ≤ δ`. -/
theorem exists_interiorCutoff_approx {L : ℝ} (hL : 0 < L) {φ : R3 → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hb : VanishesBoxBdryR L φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (θ : R3 → ℝ) (hθ : ContDiff ℝ 2 θ) (η : ℝ), 0 < η ∧
      (∀ x : R3, (∃ i : Fin 3, L / 2 - η ≤ |x i|) → θ x = 0) ∧
      ‖embH1 L hL (fun x => θ x * φ x) ((hθ.mul hφ).of_le (by norm_num)) -
          embH1 L hL φ (hφ.of_le (by norm_num))‖ ≤ δ := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  obtain ⟨K, hK0, hK⟩ := exists_bound_deriv_smoothTransition
  -- Bounds for `φ` and `∇φ` on the ball `‖z‖ ≤ 2L`.
  have hcont_g : ∀ i : Fin 3, Continuous fun z => gradVec φ z i := fun i =>
    continuous_gradVec_coord_h1 hφ1 i
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : R3) (2 * L)).exists_bound_of_continuousOn
    hφ.continuous.continuousOn
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : R3) (2 * L)).exists_bound_of_continuousOn
    (continuous_pi fun i => hcont_g i).continuousOn
  have hM1' : ∀ z : R3, ‖z‖ ≤ 2 * L → ∀ i : Fin 3, |gradVec φ z i| ≤ max M1 0 := fun z hz i =>
    ((norm_le_pi_norm (fun k => gradVec φ z k) i).trans
      (hM1 z (by simpa using hz))).trans (le_max_left _ _)
  set M := max M1 0
  have hM : 0 ≤ M := le_max_right _ _
  set N0 := max M0 0
  have hN0 : 0 ≤ N0 := le_max_right _ _
  -- The pointwise bound `D`, independent of `ε`.
  set D : ℝ := N0 + 3 * (M + 6 * K * M)
  have hD : 0 ≤ D := by positivity
  -- Choose `ε` with `D² · 6 ε L² ≤ δ²`.
  set ε : ℝ := min (L / 4) (δ ^ 2 / ((D + 1) ^ 2 * (6 * L ^ 2)))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεL : ε ≤ L / 4 := min_le_left _ _
  have hεδ : ε ≤ δ ^ 2 / ((D + 1) ^ 2 * (6 * L ^ 2)) := min_le_right _ _
  refine ⟨interiorCut L ε, contDiff_interiorCut L ε, ε / 3, by positivity,
    fun x ⟨i, hi⟩ => interiorCut_eq_zero hε hi, ?_⟩
  have hθ1 : ContDiff ℝ 1 (interiorCut L ε) := contDiff_interiorCut L ε
  let v : R3 → ℝ := fun x => (interiorCut L ε x - 1) * φ x
  have hv1 : ContDiff ℝ 1 v := (hθ1.sub contDiff_const).mul hφ1
  have hdiff_eq : embH1 L hL (fun x => interiorCut L ε x * φ x)
        (((contDiff_interiorCut L ε).mul hφ).of_le (by norm_num)) -
      embH1 L hL φ hφ1 = embH1 L hL v hv1 := by
    rw [← embH1_sub hL]
    congr 1
    funext x; simp only [Pi.sub_apply, v]; ring
  rw [hdiff_eq]
  -- Layer and pointwise bound.
  let lay : Set R3 := {x : R3 | ∃ i : Fin 3, L / 2 - ε < |x i|}
  have hlay_meas : MeasurableSet lay := by
    have : lay = ⋃ i : Fin 3, {x : R3 | L / 2 - ε < |x i|} := by ext x; simp [lay]
    rw [this]
    exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs.measurable)
  have hpt : ∀ x ∈ boxSetND b3 L, ‖jet4 v x‖ ≤ lay.indicator (fun _ => D) x := by
    intro x hx
    have hxk := coord_mem_Ioc_of_mem_box hx
    by_cases hxl : x ∈ lay
    · rw [Set.indicator_of_mem hxl]
      have hxb : ‖x‖ ≤ 2 * L := norm_le_of_coords hL fun k =>
        abs_le.mpr ⟨by linarith [(hxk k).1], (hxk k).2⟩
      have hφx : |φ x| ≤ N0 := by
        have := hM0 x (by simpa using hxb); rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
      have hθ0 := interiorCut_nonneg L ε x
      have hθ1' := interiorCut_le_one L ε x
      have hθm : |interiorCut L ε x - 1| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      -- Gradient components.
      have hgrad : ∀ j : Fin 3, |gradVec v x j| ≤ M + 6 * K * M := fun j => by
        have hgv : gradVec v x j = (interiorCut L ε x - 1) * gradVec φ x j +
            gradVec (interiorCut L ε) x j * φ x := by
          have := gradVec_mul_nt (a := fun z => interiorCut L ε z - 1)
            (hθ1.sub contDiff_const) hφ1 x j
          rw [show gradVec (fun z => interiorCut L ε z - 1) x j =
              gradVec (interiorCut L ε) x j by
            unfold gradVec
            rw [fderiv_sub_const]] at this
          exact this
        rw [hgv]
        have hφg : |gradVec φ x j| ≤ M := hM1' x hxb j
        have hcross : |gradVec (interiorCut L ε) x j * φ x| ≤ 6 * K * M := by
          by_cases hj : |x j| < L / 2 - 2 * ε / 3
          · rw [gradVec_interiorCut_eq_zero hε hj, zero_mul, abs_zero]; positivity
          · push Not at hj
            have hφd := abs_le_of_vanishesBoxBdryR hL hφ1 hb hM1' hx j
            have hdist : L / 2 - |x j| ≤ ε := by linarith
            rw [abs_mul]
            calc |gradVec (interiorCut L ε) x j| * |φ x|
                ≤ (6 * K / ε) * (M * ε) := by
                  refine mul_le_mul (abs_gradVec_interiorCut_le hε hK x j)
                    (hφd.trans (mul_le_mul_of_nonneg_left hdist hM)) (abs_nonneg _)
                    (by positivity)
              _ = 6 * K * M := by field_simp
        calc |(interiorCut L ε x - 1) * gradVec φ x j + gradVec (interiorCut L ε) x j * φ x|
            ≤ |(interiorCut L ε x - 1) * gradVec φ x j| +
                |gradVec (interiorCut L ε) x j * φ x| := abs_add_le _ _
          _ ≤ 1 * M + 6 * K * M := by
              rw [abs_mul]; gcongr
          _ = M + 6 * K * M := by ring
      -- `‖jet4 v x‖ ≤ |v x| + Σ |∂ⱼ v x|`.
      have hvx : |v x| ≤ N0 := by
        simp only [v, abs_mul]
        calc |interiorCut L ε x - 1| * |φ x| ≤ 1 * N0 := by gcongr
          _ = N0 := one_mul _
      have hjet : ‖jet4 v x‖ ≤ |v x| + (|gradVec v x 0| + |gradVec v x 1| + |gradVec v x 2|) := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
        simp only [jet4, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
        have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
        have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
        have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
        simp only [h1, h2, h3, Fin.cases_zero, Fin.cases_succ]
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [abs_nonneg (v x), abs_nonneg (gradVec v x 0), abs_nonneg (gradVec v x 1),
          abs_nonneg (gradVec v x 2), sq_abs (v x), sq_abs (gradVec v x 0),
          sq_abs (gradVec v x 1), sq_abs (gradVec v x 2)]
      calc ‖jet4 v x‖ ≤ |v x| + (|gradVec v x 0| + |gradVec v x 1| + |gradVec v x 2|) := hjet
        _ ≤ N0 + ((M + 6 * K * M) + (M + 6 * K * M) + (M + 6 * K * M)) := by
            gcongr
            · exact hgrad 0
            · exact hgrad 1
            · exact hgrad 2
        _ = D := by ring
    · rw [Set.indicator_of_notMem hxl]
      have hin : ∀ i : Fin 3, |x i| ≤ L / 2 - ε := fun i => by
        by_contra h; push Not at h; exact hxl ⟨i, h⟩
      have hev : v =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [interiorCut_eventuallyEq_one hε hin] with z hz
        simp only [v, hz, sub_self, zero_mul]
      have hv0 : v x = 0 := hev.eq_of_nhds
      have hg0 : ∀ j : Fin 3, gradVec v x j = 0 := fun j => by
        unfold gradVec; rw [hev.fderiv_eq]; simp
      have hjet0 : jet4 v x = 0 := by
        ext k
        cases k using Fin.cases with
        | zero => simp [jet4, hv0]
        | succ j => simp [jet4, hg0 j]
      rw [hjet0, norm_zero]
  -- Integrate the bound.
  have hnorm_le : ‖embH1 L hL v hv1‖ ≤ D * (μBox3 L lay).toReal ^ (1 / 2 : ℝ) := by
    change ‖(memLp_two_μBox3_of_continuous L (continuous_jet4 hv1)).toLp (jet4 v)‖ ≤ _
    rw [Lp.norm_toLp]
    have hle : eLpNorm (jet4 v) 2 (μBox3 L) ≤ eLpNorm (lay.indicator fun _ => D) 2 (μBox3 L) := by
      refine eLpNorm_mono_ae (continuous_jet4 hv1).aestronglyMeasurable ?_
      rw [ae_restrict_iff' (measurableSet_boxSetND b3 L)]
      refine Eventually.of_forall fun x hx => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => hD) x)]
      exact hpt x hx
    rw [eLpNorm_indicator_const hlay_meas.nullMeasurableSet (by norm_num) (by norm_num)] at hle
    have hfin : μBox3 L lay ≠ ∞ := measure_ne_top _ _
    calc (eLpNorm (jet4 v) 2 (μBox3 L)).toReal
        ≤ (‖D‖ₑ * μBox3 L lay ^ (1 / (2 : ℝ≥0∞).toReal)).toReal :=
          ENNReal.toReal_mono (by
            refine ENNReal.mul_ne_top ENNReal.coe_ne_top ?_
            exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin) hle
      _ = D * (μBox3 L lay).toReal ^ (1 / 2 : ℝ) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_rpow, eNorm_eq_nnNorm, ENNReal.coe_toReal,
            coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg hD]
          norm_num
  -- Measure of the layer.
  have hlay_le : (μBox3 L lay).toReal ≤ 3 * (2 * ε * L ^ 2) := by
    have hU : lay = ⋃ i : Fin 3, {x : R3 | L / 2 - ε < |x i|} := by ext x; simp [lay]
    have hle : μBox3 L lay ≤ ∑ i : Fin 3, μBox3 L {x : R3 | L / 2 - ε < |x i|} := by
      rw [hU]; exact measure_iUnion_fintype_le _ _
    have hle2 : μBox3 L lay ≤ ENNReal.ofReal (3 * (2 * ε * L ^ 2)) := by
      refine hle.trans ?_
      rw [Fin.sum_univ_three]
      calc μBox3 L {x : R3 | L / 2 - ε < |x 0|} + μBox3 L {x : R3 | L / 2 - ε < |x 1|} +
            μBox3 L {x : R3 | L / 2 - ε < |x 2|}
          ≤ ENNReal.ofReal (2 * ε * L ^ 2) + ENNReal.ofReal (2 * ε * L ^ 2) +
            ENNReal.ofReal (2 * ε * L ^ 2) := by
            gcongr <;> exact volume_layer_le hL hε _
        _ = ENNReal.ofReal (3 * (2 * ε * L ^ 2)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle2
  -- Conclude.
  have hm0 : 0 ≤ (μBox3 L lay).toReal := ENNReal.toReal_nonneg
  have hsq : D ^ 2 * (μBox3 L lay).toReal ≤ δ ^ 2 := by
    have h6 : 0 < 6 * L ^ 2 := by positivity
    have hD1 : D ^ 2 ≤ (D + 1) ^ 2 := by nlinarith
    calc D ^ 2 * (μBox3 L lay).toReal ≤ (D + 1) ^ 2 * (6 * L ^ 2 * ε) := by
          gcongr
          linarith
      _ ≤ (D + 1) ^ 2 * (6 * L ^ 2 * (δ ^ 2 / ((D + 1) ^ 2 * (6 * L ^ 2)))) := by gcongr
      _ = δ ^ 2 := by field_simp
  refine hnorm_le.trans ?_
  rw [← Real.sqrt_eq_rpow]
  calc D * Real.sqrt (μBox3 L lay).toReal = Real.sqrt (D ^ 2 * (μBox3 L lay).toReal) := by
        rw [Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD]
    _ ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = δ := Real.sqrt_sq hδ.le

end Approx

end MathlibExt.Analysis.Scattering.NotchedTestApprox3D
