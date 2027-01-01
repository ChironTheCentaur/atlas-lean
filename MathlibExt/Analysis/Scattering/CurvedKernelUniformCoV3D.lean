/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedRayIntegralToKernelCoV3D

/-!
# The curved ray integral as a kernel integral, uniformly on a compact set and on both sheets (B1)

`CurvedRayIntegralToKernelCoV3D` proves, near one rest point `z₀` and for one sheet `t > 0`,
`∫_{S²} ∫_0^ρ W(z, ω, t) f(exp_z(t ω)) dt dω = ∫_{exp_z(B_ρ)} K_W(z, y) f(y) dy` with the explicit
kernel `K_W(z, y) = W(z, ψ/|ψ|, |ψ|) / (|ψ|² det D_w exp_z(ψ))`, `ψ = ψ(z, y)` (`curvedKernel`).
This file makes the radius, the inverse and its quadratic bound uniform on a compact set of base
points, makes the inverse jointly measurable, and adds the sheet `t < 0`:

* `exists_uniform_inverse`: for a compact `K` of rest points there are one radius `ρ > 0`, one
  jointly measurable `ψ` and one constant `Cq` with, for `z ∈ K`, `|w| < ρ`: `(z, w)` in the
  family's domain, `det D_w exp_z(w) > 0`, `ψ(z, exp_z w) = w` and
  `|w − (exp_z w − z)| ≤ Cq |exp_z w − z|²`. The local inverses of main are patched along a finite
  subcover (`patch`, `measurable_patch`, `patch_eq`).
* `integral_sphere_neg`: the antipodal flip `ω ↦ −ω` of the launch sphere, from polar
  coordinates on a symmetric ball.
* `Wrev`, `integral_sphere_ray_neg_eq_curvedKernel`: the sheet `t < 0` folded onto `t > 0`:
  `∫_{S²} ∫_0^ρ W(z, ω, −t) f(exp_z(−t ω)) = ∫_{exp_z(B_ρ)} K_{Wrev W} f`, `Wrev W(z, ω, t) =
  W(z, −ω, −t)`; with the sheet `t > 0`, `normalKernelCoV`.
* `scatWeight`, `integral_scatTime`: curves in scattering time `s = t_E / x(z)` carry the weight
  `x(z)⁻¹ a(z, ω, t_E / x(z))`.

## Scope

`W` and `f` are only bounded and measurable: the identity needs nothing more, and the split
constants of `exists_curvedKernel_split` are not used for the true weight (they are not uniform as
`x → 0` in Euclidean time; the box-chart analysis reads the split in scattering variables). The
chart is the Euclidean chart of the extended metric; the pull-back to box charts is KernelToBox's.
Interface: `herglotz-d1/t3-a2/B1_INTERFACE.md`.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016)).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Filter Topology
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D
open MathlibExt.Analysis.Scattering.CurvedRayIntegralToKernelCoV3D
open MathlibExt.Analysis.ODE.FlowContDiffDependence
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D

namespace MathlibExt.Analysis.Scattering.CurvedKernelUniformCoV3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open scoped Classical in
/-- First match along a list: `A i` selects `f i`, else the rest, else `d`. -/
noncomputable def patch {ι X Y : Type*} (A : ι → Set X) (f : ι → X → Y) (d : X → Y) (l : List ι) :
    X → Y :=
  l.foldr (fun i acc => (A i).piecewise (f i) acc) d

theorem measurable_patch {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {A : ι → Set X} {f : ι → X → Y} {d : X → Y} (hA : ∀ i, MeasurableSet (A i))
    (hf : ∀ i, Measurable (f i)) (hd : Measurable d) (l : List ι) :
    Measurable (patch A f d l) := by
  induction l with
  | nil => exact hd
  | cons i l ih =>
    simp only [patch, List.foldr_cons] at ih ⊢
    exact (hf i).piecewise (hA i) ih

theorem patch_eq {ι X Y : Type*} {A : ι → Set X} {f : ι → X → Y} {d : X → Y} {x : X} {v : Y}
    (l : List ι) (hex : ∃ i ∈ l, x ∈ A i) (hall : ∀ i ∈ l, x ∈ A i → f i x = v) :
    patch A f d l x = v := by
  induction l with
  | nil => simp at hex
  | cons i l ih =>
    simp only [patch, List.foldr_cons]
    by_cases hi : x ∈ A i
    · simp only [Set.piecewise, hi, ite_true]; exact hall i (by simp) hi
    · simp only [Set.piecewise, hi, ite_false]
      obtain ⟨j, hj, hxj⟩ := hex
      have hj' : j ∈ l := by
        rcases List.mem_cons.1 hj with rfl | h
        · exact absurd hxj hi
        · exact h
      exact ih ⟨j, hj', hxj⟩ fun k hk => hall k (List.mem_cons_of_mem _ hk)


variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {φ : E3 × E3 → ℝ → E3 × E3}
variable {Ω : Set E3} {C S : Set (E3 × E3)} {δ T : ℝ} {P : Set (E3 × E3)}

/-- The local facts behind the change of variables near a rest point, with main's local inverse. -/
theorem exists_local_inverse (hF : IsGeodesicFamily g Ω C S δ T φ P) {z₀ : E3}
    (hz : (z₀, (0 : E3)) ∈ P) :
    ∃ r > 0, ∃ V : Set (E3 × E3), IsOpen V ∧ ∃ ψ : E3 × E3 → E3, ContinuousOn ψ V ∧
      ∃ Cq ≥ 0, (∀ p ∈ V, ‖ψ p - (p.2 - p.1)‖ ≤ Cq * ‖p.2 - p.1‖ ^ 2) ∧
      ∀ z ∈ ball z₀ r, ∀ w ∈ ball (0 : E3) r, (z, w) ∈ P ∧ 1 / 2 < expJac g φ (z, w) ∧
        (z, expMap g φ (z, w)) ∈ V ∧ ψ (z, expMap g φ (z, w)) = w := by
  obtain ⟨V, hVo, -, ψ, Cq, -, -, hCq, -, -, hψ, hψV, hinv, -⟩ :=
    exists_curvedKernel_split (W := fun _ => (0 : ℝ)) hF hz (fun _ _ => contDiffAt_const)
  have hpos : ∀ᶠ p in 𝓝 (z₀, (0 : E3)), 1 / 2 < expJac g φ p := by
    have h := (contDiffAt_expJac hF hz).continuousAt
    exact h.eventually (lt_mem_nhds (by rw [expJac_zero hF hz]; norm_num))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (hinv.and (hpos.and (hF.isOpen_P.mem_nhds hz)))
  refine ⟨r, hr, V, hVo, ψ, hψ.continuousOn, Cq, hCq, fun p hp => (hψV p hp).2.2,
    fun z hz' w hw => ?_⟩
  have hmem : (z, w) ∈ ball (z₀, (0 : E3)) r := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hz', by simpa using hw⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hball hmem
  exact ⟨h4, h3, h1, h2⟩

/-- **One radius, one measurable inverse, one constant on a compact set** (B1). -/
theorem exists_uniform_inverse (hF : IsGeodesicFamily g Ω C S δ T φ P) {K : Set E3}
    (hK : IsCompact K) (hKP : ∀ z ∈ K, (z, (0 : E3)) ∈ P) :
    ∃ U : Set E3, IsOpen U ∧ K ⊆ U ∧ ∃ ρ > 0, ∃ ψ : E3 × E3 → E3, ∃ Cq ≥ 0, Measurable ψ ∧
      ∀ z ∈ U, ∀ w ∈ ball (0 : E3) ρ,
        (z, w) ∈ P ∧ 1 / 2 < expJac g φ (z, w) ∧ ψ (z, expMap g φ (z, w)) = w ∧
          ‖w - (expMap g φ (z, w) - z)‖ ≤ Cq * ‖expMap g φ (z, w) - z‖ ^ 2 := by
  classical
  choose! r hr V hV ψl hψl Cq hCq hbd hgood using
    fun z (hz : z ∈ K) => exists_local_inverse hF (hKP z hz)
  obtain ⟨t, hcov⟩ := hK.elim_nhds_subcover' (fun z _ => ball z (r z / 2))
    (fun z hz => ball_mem_nhds z (half_pos (hr z hz)))
  by_cases ht : t.Nonempty
  swap
  · refine ⟨∅, isOpen_empty, fun z hz => ?_, 1, one_pos, fun _ => 0, 0, le_rfl,
      measurable_const, fun z hz => absurd hz (notMem_empty z)⟩
    rw [Finset.not_nonempty_iff_eq_empty] at ht
    have := hcov hz
    simp [ht] at this
  obtain ⟨i₀, -, hi₀⟩ := t.exists_min_image (fun i : K => r i / 2) ht
  set A : K → Set (E3 × E3) := fun i => (ball (i : E3) (r i / 2) ×ˢ univ) ∩ V i
  set f : K → E3 × E3 → E3 := fun i => (V i).piecewise (ψl i) 0
  have hA : ∀ i, MeasurableSet (A i) := fun i =>
    (measurableSet_ball.prod MeasurableSet.univ).inter (hV i i.2).measurableSet
  have hf : ∀ i, Measurable (f i) := fun i =>
    (hψl i i.2).measurable_piecewise continuousOn_const (hV i i.2).measurableSet
  refine ⟨⋃ i ∈ t, ball (i : E3) (r i / 2), isOpen_biUnion fun _ _ => isOpen_ball, hcov,
    r i₀ / 2, half_pos (hr _ i₀.2), patch A f 0 t.toList,
    ∑ i ∈ t, Cq i, Finset.sum_nonneg fun i _ => hCq i i.2,
    measurable_patch hA hf measurable_const _, fun z hz w hw => ?_⟩
  obtain ⟨i, hit, hzi⟩ := mem_iUnion₂.1 hz
  have hw' : ∀ j ∈ t, w ∈ ball (0 : E3) (r j) := fun j hj =>
    ball_subset_ball ((hi₀ j hj).trans (half_le_self (hr _ j.2).le)) hw
  have hzr : ∀ j : K, z ∈ ball (j : E3) (r j / 2) → z ∈ ball (j : E3) (r j) := fun j hj =>
    ball_subset_ball (half_le_self (hr _ j.2).le) hj
  obtain ⟨hP, hJ, hVi, -⟩ := hgood i i.2 z (hzr i hzi) w (hw' i hit)
  have hpatch : patch A f 0 t.toList (z, expMap g φ (z, w)) = w := by
    refine patch_eq _ ⟨i, Finset.mem_toList.2 hit, ⟨⟨hzi, mem_univ _⟩, hVi⟩⟩ fun j hj hAj => ?_
    have hj' := Finset.mem_toList.1 hj
    obtain ⟨-, -, hVj, hinvj⟩ := hgood j j.2 z (hzr j hAj.1.1) w (hw' j hj')
    simp only [f, Set.piecewise_eq_of_mem _ _ _ hVj, hinvj]
  refine ⟨hP, hJ, hpatch, ?_⟩
  have hb := hbd i i.2 _ hVi
  simp only [hgood i i.2 z (hzr i hzi) w (hw' i hit) |>.2.2.2] at hb
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact Finset.single_le_sum (f := fun j : K => Cq j) (fun j _ => hCq j j.2) hit

/-- **The antipodal flip on the launch sphere**, from polar coordinates on a symmetric ball. -/
theorem integral_sphere_neg {k : E3 → ℝ} {ρ M : ℝ}
    (hkm : AEStronglyMeasurable k (volume.restrict (ball (0 : E3) ρ)))
    (hM : ∀ w ∈ ball (0 : E3) ρ, |k w| ≤ M) :
    ∫ ω : sphere (0 : E3) 1, (∫ t in Ioo 0 ρ, k (t • -(ω : E3))) ∂(volume : Measure E3).toSphere =
      ∫ ω : sphere (0 : E3) 1, (∫ t in Ioo 0 ρ, k (t • (ω : E3)))
        ∂(volume : Measure E3).toSphere := by
  have hM' : ∀ w ∈ ball (0 : E3) ρ, |k (-w)| ≤ M := fun w hw => hM _ (by simpa using hw)
  have hpre : Neg.neg ⁻¹' ball (0 : E3) ρ = ball (0 : E3) ρ := by ext w; simp
  have hmp : MeasurePreserving (Neg.neg : E3 → E3) (volume.restrict (ball (0 : E3) ρ))
      (volume.restrict (ball (0 : E3) ρ)) := by
    have := (Measure.measurePreserving_neg (volume : Measure E3)).restrict_preimage
      (s := ball (0 : E3) ρ) measurableSet_ball
    rwa [hpre] at this
  have h1 := integral_ball_eq_integral_sphere_Ioo (k := fun w => k (-w))
    (hkm.comp_measurePreserving hmp) hM'
  have h2 := integral_ball_eq_integral_sphere_Ioo hkm hM
  simp only [smul_neg] at h1 ⊢
  rw [← h1, ← h2]
  have hs : ∀ w : E3, (ball (0 : E3) ρ).indicator (fun w => k w / ‖w‖ ^ 2) (-w) =
      (ball (0 : E3) ρ).indicator (fun w => k (-w) / ‖w‖ ^ 2) w := fun w => by
    by_cases hw : w ∈ ball (0 : E3) ρ
    · have : -w ∈ ball (0 : E3) ρ := by simpa using hw
      simp [indicator_of_mem hw, indicator_of_mem this]
    · have : -w ∉ ball (0 : E3) ρ := by simpa using hw
      simp [indicator_of_notMem hw, indicator_of_notMem this]
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  rw [← integral_neg_eq_self (fun w => (ball (0 : E3) ρ).indicator (fun w => k w / ‖w‖ ^ 2) w)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w => (hs w).symm)


/-- The sheet `t < 0` read on `t > 0`: `Wrev W (z, ω, t) = W (z, -ω, -t)`. -/
def Wrev (W : E3 × E3 × ℝ → ℝ) (p : E3 × E3 × ℝ) : ℝ := W (p.1, -p.2.1, -p.2.2)

lemma measurable_Wrev {W : E3 × E3 × ℝ → ℝ} (hW : Measurable W) : Measurable (Wrev W) :=
  hW.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).neg.prodMk
    (measurable_snd.comp measurable_snd).neg))

/-- **The sheet `t < 0`** as a kernel integral with the folded weight `Wrev W`. -/
theorem integral_sphere_ray_neg_eq_curvedKernel {W : E3 × E3 × ℝ → ℝ} {ψ : E3 × E3 → E3}
    {f : E3 → ℝ} {z : E3} {ρ B m : ℝ}
    (hd : ∀ w ∈ ball (0 : E3) ρ, DifferentiableAt ℝ (fun w => expMap g φ (z, w)) w)
    (hJ : ∀ w ∈ ball (0 : E3) ρ, 0 < expJac g φ (z, w))
    (hinv : ∀ w ∈ ball (0 : E3) ρ, ψ (z, expMap g φ (z, w)) = w)
    (hWm : Measurable W) (hWb : ∀ x, |W x| ≤ B) (hfm : Measurable f) (hfb : ∀ y, |f y| ≤ m) :
    ∫ ω : sphere (0 : E3) 1,
        (∫ t in Ioo 0 ρ, W (z, (ω : E3), -t) * f (expMap g φ (z, (-t) • (ω : E3))))
        ∂(volume : Measure E3).toSphere =
      ∫ y in (fun w => expMap g φ (z, w)) '' ball (0 : E3) ρ,
        curvedKernel g φ (Wrev W) ψ (z, y) * f y := by
  set k : E3 → ℝ := fun v => Wrev W (z, ‖v‖⁻¹ • v, ‖v‖) * f (expMap g φ (z, v)) with hk
  have hcont : ContinuousOn (fun w => expMap g φ (z, w)) (ball (0 : E3) ρ) := fun w hw =>
    (hd w hw).continuousAt.continuousWithinAt
  have hkm : AEStronglyMeasurable k (volume.restrict (ball (0 : E3) ρ)) := by
    have h1 : Measurable fun v : E3 => Wrev W (z, ‖v‖⁻¹ • v, ‖v‖) :=
      (measurable_Wrev hWm).comp (by fun_prop)
    exact (h1.aemeasurable.mul (hfm.comp_aemeasurable
      (hcont.aemeasurable measurableSet_ball))).aestronglyMeasurable
  have hkb : ∀ w ∈ ball (0 : E3) ρ, |k w| ≤ B * m := fun w _ => by
    rw [hk, abs_mul]
    exact mul_le_mul (hWb _) (hfb _) (abs_nonneg _) ((abs_nonneg _).trans (hWb 0))
  have hunit : ∀ (ω : sphere (0 : E3) 1) (t : ℝ), 0 < t →
      ‖t • (ω : E3)‖ = t ∧ ‖t • (ω : E3)‖⁻¹ • (t • (ω : E3)) = (ω : E3) := fun ω t ht => by
    have hω : ‖(ω : E3)‖ = 1 := by simp
    have hn : ‖t • (ω : E3)‖ = t := by rw [norm_smul, hω, mul_one, Real.norm_of_nonneg ht.le]
    exact ⟨hn, by rw [hn, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]⟩
  have hL : ∀ ω : sphere (0 : E3) 1, (∫ t in Ioo 0 ρ, W (z, (ω : E3), -t) *
      f (expMap g φ (z, (-t) • (ω : E3)))) = ∫ t in Ioo 0 ρ, k (t • -(ω : E3)) := fun ω =>
    setIntegral_congr_fun measurableSet_Ioo fun t ht => by
      have hω : ‖(ω : E3)‖ = 1 := by simp
      have hn : ‖-(t • (ω : E3))‖ = t := by
        rw [norm_neg, norm_smul, hω, mul_one, Real.norm_of_nonneg ht.1.le]
      simp only [hk, Wrev, smul_neg, neg_smul, neg_neg, smul_smul, hn,
        inv_mul_cancel₀ ht.1.ne', one_smul]
  have hR : ∀ ω : sphere (0 : E3) 1, (∫ t in Ioo 0 ρ, k (t • (ω : E3))) =
      ∫ t in Ioo 0 ρ, Wrev W (z, (ω : E3), t) * f (expMap g φ (z, t • (ω : E3))) := fun ω =>
    setIntegral_congr_fun measurableSet_Ioo fun t ht => by
      obtain ⟨h1, h2⟩ := hunit ω t ht.1
      simp only [hk]
      rw [h2, h1]
  simp_rw [hL]
  rw [integral_sphere_neg hkm hkb]
  simp_rw [hR]
  exact integral_sphere_ray_eq_curvedKernel hd hJ hinv (measurable_Wrev hWm)
    (fun x => hWb _) hfm hfb


/-- **NormalKernelCoV** (B1): one radius `ρ`, one measurable inverse `ψ` with a uniform quadratic
bound, on an open neighbourhood `U` of a compact set of rest points; for every `z ∈ U` both sheets
of the curved ray integral are kernel integrals with the explicit kernels `K_W` and `K_{Wrev W}`
(`curvedKernel`). -/
theorem normalKernelCoV (hF : IsGeodesicFamily g Ω C S δ T φ P) {K : Set E3}
    (hK : IsCompact K) (hKP : ∀ z ∈ K, (z, (0 : E3)) ∈ P) :
    ∃ U : Set E3, IsOpen U ∧ K ⊆ U ∧ ∃ ρ > 0, ∃ ψ : E3 × E3 → E3, ∃ Cq ≥ 0, Measurable ψ ∧
      ∀ z ∈ U,
        (∀ w ∈ ball (0 : E3) ρ, (z, w) ∈ P ∧ 1 / 2 < expJac g φ (z, w) ∧
          ψ (z, expMap g φ (z, w)) = w ∧
          ‖w - (expMap g φ (z, w) - z)‖ ≤ Cq * ‖expMap g φ (z, w) - z‖ ^ 2) ∧
        ∀ W : E3 × E3 × ℝ → ℝ, Measurable W → (∃ B, ∀ x, |W x| ≤ B) →
        ∀ f : E3 → ℝ, Measurable f → (∃ m, ∀ y, |f y| ≤ m) →
          (∫ ω : sphere (0 : E3) 1,
              (∫ t in Ioo 0 ρ, W (z, (ω : E3), t) * f (expMap g φ (z, t • (ω : E3))))
            ∂(volume : Measure E3).toSphere =
            ∫ y in (fun w => expMap g φ (z, w)) '' ball (0 : E3) ρ,
              curvedKernel g φ W ψ (z, y) * f y) ∧
          (∫ ω : sphere (0 : E3) 1,
              (∫ t in Ioo 0 ρ, W (z, (ω : E3), -t) * f (expMap g φ (z, (-t) • (ω : E3))))
            ∂(volume : Measure E3).toSphere =
            ∫ y in (fun w => expMap g φ (z, w)) '' ball (0 : E3) ρ,
              curvedKernel g φ (Wrev W) ψ (z, y) * f y) := by
  obtain ⟨U, hU, hKU, ρ, hρ, ψ, Cq, hCq, hψm, hgood⟩ := exists_uniform_inverse hF hK hKP
  refine ⟨U, hU, hKU, ρ, hρ, ψ, Cq, hCq, hψm, fun z hz => ⟨hgood z hz, ?_⟩⟩
  intro W hWm ⟨B, hWb⟩ f hfm ⟨m, hfb⟩
  have hd : ∀ w ∈ ball (0 : E3) ρ, DifferentiableAt ℝ (fun w => expMap g φ (z, w)) w :=
    fun w hw => (hasFDerivAt_expMap_snd hF (p := (z, w)) (hgood z hz w hw).1).differentiableAt
  have hJ := fun w hw => (by linarith [(hgood z hz w hw).2.1] : 0 < expJac g φ (z, w))
  have hinv := fun w hw => (hgood z hz w hw).2.2.1
  exact ⟨integral_sphere_ray_eq_curvedKernel hd hJ hinv hWm hWb hfm hfb,
    integral_sphere_ray_neg_eq_curvedKernel hd hJ hinv hWm hWb hfm hfb⟩

/-- A uniform bound on `Dψ` over a compact set inside the open set where `ψ` is `C²`. -/
theorem bound1 {ψ : E3 × E3 → E3} {V₀ Bc : Set (E3 × E3)} (hψ0 : ContDiffOn ℝ 2 ψ V₀)
    (hV₀o : IsOpen V₀) (hBc : Bc ⊆ V₀) (hK : IsCompact Bc) :
    ∃ M, ∀ p ∈ Bc, ‖fderiv ℝ ψ p‖ ≤ M :=
  hK.exists_bound_of_continuousOn ((hψ0.continuousOn_fderiv_of_isOpen hV₀o (by norm_num)).mono hBc)

/-- A uniform bound on `D²ψ`, as `bound1`. -/
theorem bound2 {ψ : E3 × E3 → E3} {V₀ Bc : Set (E3 × E3)} (hψ0 : ContDiffOn ℝ 2 ψ V₀)
    (hV₀o : IsOpen V₀) (hBc : Bc ⊆ V₀) (hK : IsCompact Bc) :
    ∃ M, ∀ p ∈ Bc, ‖fderiv ℝ (fderiv ℝ ψ) p‖ ≤ M := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ ψ) V₀ := hψ0.fderiv_of_isOpen hV₀o (by norm_num)
  have h2 := h1.continuousOn_fderiv_of_isOpen hV₀o le_rfl
  exact hK.exists_bound_of_continuousOn (h2.mono hBc)

/-- Local `C²` inverse with bounds near a rest point,
on `N ε = {(z, y) : |z − z₀| < ε, |y − z| < ε}`. -/
theorem exists_local_C2 (hF : IsGeodesicFamily g Ω C S δ T φ P) {z₀ : E3}
    (hz : (z₀, (0 : E3)) ∈ P) :
    ∃ ε > 0, ∃ η > 0, η ≤ ε ∧ ∃ ψ : E3 × E3 → E3, ∃ M ≥ 0,
      (∀ p : E3 × E3, p.1 ∈ ball z₀ ε → p.2 ∈ ball p.1 ε →
        ContDiffAt ℝ 2 ψ p ∧ ‖fderiv ℝ ψ p‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ ψ) p‖ ≤ M ∧
        (p.1, ψ p) ∈ P ∧ expMap g φ (p.1, ψ p) = p.2 ∧
        ‖ψ p - (p.2 - p.1)‖ ≤ M * ‖p.2 - p.1‖ ^ 2 ∧ ‖ψ p‖ ≤ 2 * ‖p.2 - p.1‖) ∧
      M * ε ≤ 1 / 2 ∧
      ∀ z ∈ ball z₀ η, ∀ w ∈ ball (0 : E3) η,
        expMap g φ (z, w) ∈ ball z ε ∧ ψ (z, expMap g φ (z, w)) = w ∧
          1 / 2 < expJac g φ (z, w) := by
  obtain ⟨V, hV, ψ, Cq, hCq, hψ, hψV, U, hU, hUinv⟩ := hF.exists_expInv hz
  obtain ⟨V₀, hV₀sub, hV₀o, hV₀m⟩ := _root_.mem_nhds_iff.1 hV
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.isOpen_iff.1 hV₀o _ hV₀m
  -- bounds on a compact ball inside V₀
  set Bc := closedBall ((z₀, z₀) : E3 × E3) (ε₀ / 2)
  have hBc : Bc ⊆ V₀ := (closedBall_subset_ball (half_lt_self hε₀)).trans hball₀
  have hψ0 : ContDiffOn ℝ 2 ψ V₀ := hψ.mono hV₀sub
  obtain ⟨M₁, hM₁⟩ := bound1 hψ0 hV₀o hBc (isCompact_closedBall _ _)
  obtain ⟨M₂, hM₂⟩ := bound2 hψ0 hV₀o hBc (isCompact_closedBall _ _)
  set M := max (max M₁ M₂) Cq + 0 with hM
  have hM0 : 0 ≤ M := by simp only [hM, add_zero]; exact hCq.trans (le_max_right _ _)
  set ε := min (ε₀ / 4) (1 / (2 * M + 2)) with hε
  have hεpos : 0 < ε := lt_min (by positivity) (by positivity)
  have hMε : M * ε ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (2 * M + 2) := min_le_right _ _
    calc M * ε ≤ M * (1 / (2 * M + 2)) := mul_le_mul_of_nonneg_left h1 hM0
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have hNsub : ∀ p : E3 × E3, p.1 ∈ ball z₀ ε → p.2 ∈ ball p.1 ε → p ∈ Bc := fun p h1 h2 => by
    rw [mem_closedBall, Prod.dist_eq, max_le_iff]
    have hε4 : ε ≤ ε₀ / 4 := min_le_left _ _
    have a1 : dist p.1 z₀ < ε := h1
    have a2 : dist p.2 p.1 < ε := h2
    exact ⟨by linarith, by linarith [dist_triangle p.2 p.1 z₀]⟩
  -- the launch neighbourhood
  have hc : ContinuousAt (fun q : E3 × E3 => dist (expMap g φ q) q.1) (z₀, 0) :=
    ((hF.contDiffAt_expPair hz).continuousAt.snd).dist continuousAt_fst
  have hval : dist (expMap g φ (z₀, 0)) z₀ = 0 := by
    have := hF.expPair_zero hz
    have h2 : expMap g φ (z₀, 0) = z₀ := congrArg Prod.snd this
    simp [h2]
  have hev : ∀ᶠ q in 𝓝 ((z₀, (0 : E3)) : E3 × E3), dist (expMap g φ q) q.1 < ε :=
    hc.eventually (gt_mem_nhds (by change dist (expMap g φ (z₀, 0)) z₀ < ε; rw [hval]; exact hεpos))
  have hpos : ∀ᶠ q in 𝓝 ((z₀, (0 : E3)) : E3 × E3), 1 / 2 < expJac g φ q := by
    have h := (contDiffAt_expJac hF hz).continuousAt
    exact h.eventually (lt_mem_nhds (by rw [expJac_zero hF hz]; norm_num))
  obtain ⟨η₀, hη₀, hηball⟩ := Metric.mem_nhds_iff.1
    (hev.and ((show ∀ᶠ q in 𝓝 ((z₀, (0 : E3)) : E3 × E3), q ∈ U from hU).and hpos))
  set η := min η₀ ε
  have hη : 0 < η := lt_min hη₀ hεpos
  refine ⟨ε, hεpos, η, hη, min_le_right _ _, ψ, M, hM0, fun p h1 h2 => ?_, hMε,
    fun z hz' w hw => ?_⟩
  · have hpB := hNsub p h1 h2
    have hpV : p ∈ V₀ := hBc hpB
    obtain ⟨hP, hexp, hq, h2b⟩ := hψV p (hV₀sub hpV)
    refine ⟨hψ0.contDiffAt (hV₀o.mem_nhds hpV), (hM₁ p hpB).trans ?_, (hM₂ p hpB).trans ?_,
      hP, hexp, hq.trans ?_, h2b⟩
    · simp only [hM, add_zero]; exact (le_max_left _ _).trans (le_max_left _ _)
    · simp only [hM, add_zero]; exact (le_max_right _ _).trans (le_max_left _ _)
    · exact mul_le_mul_of_nonneg_right (by simp only [hM, add_zero]; exact le_max_right _ _)
        (by positivity)
  · have hq : (z, w) ∈ ball ((z₀, (0 : E3)) : E3 × E3) η₀ := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le hz' (min_le_left _ _),
        by simpa using lt_of_lt_of_le (mem_ball.1 hw) (min_le_left _ _)⟩
    obtain ⟨hd, hUq, hJq⟩ := hηball hq
    exact ⟨hd, (hUinv _ hUq).2, hJq⟩


/-- **S1: one `C²` inverse with uniform bounds** on `D = {(z, y) : z ∈ U, |y − z| < ρ₁}`,
`U ⊇ K` open,
also a left inverse of `w ↦ exp_z w` on `|w| < ρ₁ / 2`. -/
theorem exists_uniform_C2 (hF : IsGeodesicFamily g Ω C S δ T φ P) {K : Set E3}
    (hK : IsCompact K) (hKP : ∀ z ∈ K, (z, (0 : E3)) ∈ P) :
    ∃ U : Set E3, IsOpen U ∧ K ⊆ U ∧ ∃ ρ₁ > 0, ∃ ψ : E3 × E3 → E3, ∃ M ≥ 0, Measurable ψ ∧
      (∀ p : E3 × E3, p.1 ∈ U → p.2 ∈ ball p.1 ρ₁ →
        ContDiffAt ℝ 2 ψ p ∧ ‖fderiv ℝ ψ p‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ ψ) p‖ ≤ M ∧
        (p.1, ψ p) ∈ P ∧ expMap g φ (p.1, ψ p) = p.2 ∧
        ‖ψ p - (p.2 - p.1)‖ ≤ M * ‖p.2 - p.1‖ ^ 2 ∧ ‖ψ p‖ ≤ 2 * ‖p.2 - p.1‖) ∧
      ∀ z ∈ U, ∀ w ∈ ball (0 : E3) (ρ₁ / 2), (z, w) ∈ P ∧ 1 / 2 < expJac g φ (z, w) ∧
        expMap g φ (z, w) ∈ ball z ρ₁ ∧ ψ (z, expMap g φ (z, w)) = w := by
  classical
  choose! ε hε η hη hηε ψl M hM hN hMε hL using
    fun z (hz : z ∈ K) => exists_local_C2 hF (hKP z hz)
  obtain ⟨t, hcov⟩ := hK.elim_nhds_subcover' (fun z _ => ball z (η z / 2))
    (fun z hz => ball_mem_nhds z (half_pos (hη z hz)))
  by_cases ht : t.Nonempty
  swap
  · refine ⟨∅, isOpen_empty, fun z hz => ?_, 1, one_pos, fun _ => 0, 0, le_rfl,
      measurable_const, fun p hp => absurd hp (notMem_empty _),
      fun z hz => absurd hz (notMem_empty z)⟩
    rw [Finset.not_nonempty_iff_eq_empty] at ht
    have := hcov hz
    simp [ht] at this
  obtain ⟨i₀, -, hi₀⟩ := t.exists_min_image (fun i : K => η i / 4) ht
  set ρ₁ := η i₀ / 4
  have hρ₁ : 0 < ρ₁ := by have := hη _ i₀.2; positivity
  have hρle : ∀ i ∈ t, ρ₁ ≤ η i / 4 := fun i hi => hi₀ i hi
  set U : Set E3 := ⋃ i ∈ t, ball (i : E3) (η i / 2)
  set A : K → Set (E3 × E3) := fun i =>
    {p | p.1 ∈ ball (i : E3) (η i / 2) ∧ p.2 ∈ ball p.1 (min ρ₁ (η i / 4))}
  have hAo : ∀ i, IsOpen (A i) := fun i =>
    (isOpen_ball.preimage continuous_fst).inter
      (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const)
  -- A i lies in the good neighbourhood of i
  have hAN : ∀ i : K, ∀ p ∈ A i, p.1 ∈ ball (i : E3) (ε i) ∧ p.2 ∈ ball p.1 (ε i) := by
    intro i p hp
    have h1 : η i / 2 ≤ ε i := (half_le_self (hη _ i.2).le).trans (hηε _ i.2)
    have h2 : min ρ₁ (η i / 4) ≤ ε i := (min_le_right _ _).trans
      ((div_le_self (hη _ i.2).le (by norm_num)).trans (hηε _ i.2))
    exact ⟨ball_subset_ball h1 hp.1, ball_subset_ball h2 hp.2⟩
  -- two local inverses agree on the overlap
  have hagree : ∀ i ∈ t, ∀ j ∈ t, ∀ p ∈ A i, p ∈ A j → ψl j p = ψl i p := by
    intro i hi j hj p hpi hpj
    obtain ⟨-, -, -, -, hexpj, -, h2j⟩ := hN j j.2 p (hAN j p hpj).1 (hAN j p hpj).2
    have hz : p.1 ∈ ball (i : E3) (η i) := ball_subset_ball (half_le_self (hη _ i.2).le) hpi.1
    have hsmall : ‖p.2 - p.1‖ < ρ₁ := by
      have := hpi.2; rw [mem_ball, dist_eq_norm] at this; exact this.trans_le (min_le_left _ _)
    have hw : ψl j p ∈ ball (0 : E3) (η i) := by
      rw [mem_ball_zero_iff]
      have := hρle i hi
      have := hη _ i.2
      linarith
    have := (hL i i.2 p.1 hz _ hw).2.1
    rw [hexpj] at this
    exact this.symm.trans (by rfl)
  set f : K → E3 × E3 → E3 := fun i => (A i).piecewise (ψl i) 0
  have hfc : ∀ i : K, ContinuousOn (ψl i) (A i) := fun i p hp =>
    (hN i i.2 p (hAN i p hp).1 (hAN i p hp).2).1.continuousAt.continuousWithinAt
  have hfm : ∀ i, Measurable (f i) := fun i =>
    (hfc i).measurable_piecewise continuousOn_const (hAo i).measurableSet
  set ψ := patch A f 0 t.toList
  -- on A i (i ∈ t), ψ is ψl i
  have hDA : ∀ i ∈ t, ∀ q ∈ A i, ψ q = ψl i q := by
    intro i hi q hq
    refine patch_eq _ ⟨i, Finset.mem_toList.2 hi, hq⟩ fun j hj hqj => ?_
    simp only [f, Set.piecewise_eq_of_mem _ _ _ hqj]
    exact hagree i hi j (Finset.mem_toList.1 hj) q hq hqj
  have hcover : ∀ p : E3 × E3, p.1 ∈ U → p.2 ∈ ball p.1 ρ₁ → ∃ i ∈ t, p ∈ A i := by
    intro p h1 h2
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 h1
    exact ⟨i, hi, hzi, by rwa [min_eq_left (hρle i hi)]⟩
  refine ⟨U, isOpen_biUnion fun _ _ => isOpen_ball, hcov, ρ₁, hρ₁, ψ, ∑ i ∈ t, M i,
    Finset.sum_nonneg fun i _ => hM i i.2, measurable_patch (fun i => (hAo i).measurableSet) hfm
      measurable_const _, fun p h1 h2 => ?_, fun z hz w hw => ?_⟩
  · obtain ⟨i, hi, hpi⟩ := hcover p h1 h2
    have heq : ψ =ᶠ[𝓝 p] ψl i :=
      Filter.eventually_of_mem ((hAo i).mem_nhds hpi) fun q hq => hDA i hi q hq
    obtain ⟨hc, hd1, hd2, hP, hexp, hq, h2b⟩ := hN i i.2 p (hAN i p hpi).1 (hAN i p hpi).2
    have hMi : M i ≤ ∑ j ∈ t, M j := Finset.single_le_sum (f := fun j : K => M j)
      (fun j _ => hM j j.2) hi
    rw [hDA i hi p hpi]
    refine ⟨hc.congr_of_eventuallyEq heq, ?_, ?_, hP, hexp, hq.trans ?_, h2b⟩
    · rw [heq.fderiv_eq]; exact hd1.trans hMi
    · rw [heq.fderiv.fderiv_eq]; exact hd2.trans hMi
    · exact mul_le_mul_of_nonneg_right hMi (by positivity)
  · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hz
    have hz' : z ∈ ball (i : E3) (η i) := ball_subset_ball (half_le_self (hη _ i.2).le) hzi
    have hwη : w ∈ ball (0 : E3) (η i) := by
      have := hρle i hi; have := hη _ i.2
      exact ball_subset_ball (by linarith) hw
    obtain ⟨hyε, hinv, hJ⟩ := hL i i.2 z hz' w hwη
    set y := expMap g φ (z, w)
    -- |y − z| ≤ 2 |w| from the quadratic bound and M ε ≤ 1/2
    have hzε : z ∈ ball (i : E3) (ε i) := ball_subset_ball (hηε _ i.2) hz'
    obtain ⟨-, -, -, hP, -, hq, -⟩ := hN i i.2 (z, y) hzε hyε
    simp only [hinv] at hq hP
    have hyz : ‖y - z‖ ≤ 2 * ‖w‖ := by
      have hlt : ‖y - z‖ < ε i := by simpa [dist_eq_norm] using hyε
      have h1 : ‖y - z‖ ≤ ‖w‖ + ‖w - (y - z)‖ := by
        have := norm_sub_le w (w - (y - z)); simpa using this
      have h2 : M i * ‖y - z‖ ^ 2 ≤ (1 / 2) * ‖y - z‖ := by
        have := hMε i i.2
        nlinarith [norm_nonneg (y - z), hM i i.2]
      linarith
    have hyρ : y ∈ ball z ρ₁ := by
      rw [mem_ball, dist_eq_norm]
      have : ‖w‖ < ρ₁ / 2 := by simpa using hw
      linarith
    refine ⟨hP, hJ, hyρ, ?_⟩
    obtain ⟨j, hj, hpj⟩ := hcover (z, y) hz hyρ
    rw [hDA j hj _ hpj]
    have hzj : z ∈ ball (j : E3) (η j) := ball_subset_ball (half_le_self (hη _ j.2).le) hpj.1
    have hwj : w ∈ ball (0 : E3) (η j) := by
      have := hρle j hj; have := hη _ j.2
      exact ball_subset_ball (by linarith) hw
    exact (hL j j.2 z hzj w hwj).2.1

/-- On `D`, the second-slot derivative of `ψ` is `I` up to `M ‖y − z‖`. -/
theorem dy_sub_id {ψ : E3 × E3 → E3} {U : Set E3} {ρ M : ℝ}
    (h : ∀ p : E3 × E3, p.1 ∈ U → p.2 ∈ ball p.1 ρ →
      ContDiffAt ℝ 2 ψ p ∧ ‖fderiv ℝ (fderiv ℝ ψ) p‖ ≤ M ∧
        ‖ψ p - (p.2 - p.1)‖ ≤ M * ‖p.2 - p.1‖ ^ 2)
    {z : E3} (hz : z ∈ U) {y : E3} (hy : y ∈ ball z ρ) :
    ‖(fderiv ℝ ψ (z, y)).comp (ContinuousLinearMap.inr ℝ E3 E3) - ContinuousLinearMap.id ℝ E3‖
      ≤ M * ‖y - z‖ := by
  have hρ : 0 < ρ := pos_of_mem_ball hy
  have hzz : z ∈ ball z ρ := mem_ball_self hρ
  obtain ⟨hc0, -, hq0⟩ := h (z, z) hz hzz
  have hM : 0 ≤ M := (norm_nonneg (fderiv ℝ (fderiv ℝ ψ) (z, z))).trans (h (z, z) hz hzz).2.1
  have hψ0 : ψ (z, z) = 0 := by simpa using hq0
  -- y ↦ ψ (z, y) has derivative I at z
  have hid : HasFDerivAt (fun y => ψ (z, y)) (ContinuousLinearMap.id ℝ E3) z := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hb : ∀ᶠ y' in 𝓝 z, y' ∈ ball z (min ρ (c / (M + 1))) :=
      ball_mem_nhds z (lt_min hρ (div_pos hc (add_pos_of_nonneg_of_pos hM one_pos)))
    filter_upwards [hb] with y' hy'
    have h1 : ‖y' - z‖ < ρ := by
      have := hy'; rw [mem_ball, dist_eq_norm] at this; exact this.trans_le (min_le_left _ _)
    have h2 : ‖y' - z‖ ≤ c / (M + 1) := by
      have := hy'; rw [mem_ball, dist_eq_norm] at this; exact this.le.trans (min_le_right _ _)
    have hq := (h (z, y') hz (by rw [mem_ball, dist_eq_norm]; exact h1)).2.2
    simp only [hψ0, sub_zero, ContinuousLinearMap.id_apply] at hq ⊢
    have h3 : M * ‖y' - z‖ ≤ c := by
      have := (mul_le_mul_of_nonneg_left h2 hM)
      have : M * (c / (M + 1)) ≤ c := by
        rw [mul_div_assoc']; rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
    calc ‖ψ (z, y') - (y' - z)‖ ≤ M * ‖y' - z‖ ^ 2 := hq
      _ = (M * ‖y' - z‖) * ‖y' - z‖ := by ring
      _ ≤ c * ‖y' - z‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  have hcomp : HasFDerivAt (fun y => ψ (z, y))
      ((fderiv ℝ ψ (z, z)).comp (ContinuousLinearMap.inr ℝ E3 E3)) z :=
    (hc0.differentiableAt (by norm_num)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right z z)
  have hI := hcomp.unique hid
  -- mean value on y ↦ fderiv ψ (z, y)
  have hmv : ‖fderiv ℝ ψ (z, y) - fderiv ℝ ψ (z, z)‖ ≤ M * ‖y - z‖ := by
    refine (convex_ball z ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun y => fderiv ℝ ψ (z, y))
      (f' := fun y => (fderiv ℝ (fderiv ℝ ψ) (z, y)).comp (ContinuousLinearMap.inr ℝ E3 E3))
      (fun y' hy' => ?_) (fun y' hy' => ?_) hzz hy
    · obtain ⟨hc, -⟩ := h (z, y') hz hy'
      have h1 : ContDiffAt ℝ 1 (fderiv ℝ ψ) (z, y') := hc.fderiv_right (by norm_num)
      exact ((h1.differentiableAt (by norm_num)).hasFDerivAt.comp y'
        (hasFDerivAt_prodMk_right z y')).hasFDerivWithinAt
    · calc _ ≤ ‖fderiv ℝ (fderiv ℝ ψ) (z, y')‖ * ‖ContinuousLinearMap.inr ℝ E3 E3‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ M * 1 := mul_le_mul (h (z, y') hz hy').2.1
            (ContinuousLinearMap.norm_inr_le_one ℝ E3 E3) (norm_nonneg _) hM
        _ = M := mul_one M
  rw [← hI, ← ContinuousLinearMap.sub_comp]
  calc _ ≤ ‖fderiv ℝ ψ (z, y) - fderiv ℝ ψ (z, z)‖ * ‖ContinuousLinearMap.inr ℝ E3 E3‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (M * ‖y - z‖) * 1 := mul_le_mul hmv (ContinuousLinearMap.norm_inr_le_one ℝ E3 E3)
        (norm_nonneg _) (by positivity)
    _ = M * ‖y - z‖ := mul_one _

/-- **NormalKernelCoV with `C²` bounds** (B1 + S1): one open `U ⊇ K`, one radius `ρ₁`, one
measurable `ψ` and one constant `M`. On `D = {(z, y) : z ∈ U, ‖y − z‖ < ρ₁}` the inverse `ψ` is
`C²` with `‖Dψ‖, ‖D²ψ‖ ≤ M`, `‖∂_y ψ − I‖ ≤ M ‖y − z‖`, `ψ` inverts `exp_z`,
and `‖ψ‖ ≤ 2 ‖y − z‖`; on
`|w| < ρ₁ / 2`, `ψ` is a left inverse of `exp_z`, `expJac > 1/2`, and both sheets of the ray
integral are kernel integrals with the same `ψ`. -/
theorem normalKernelCoV_C2 (hF : IsGeodesicFamily g Ω C S δ T φ P) {K : Set E3}
    (hK : IsCompact K) (hKP : ∀ z ∈ K, (z, (0 : E3)) ∈ P) :
    ∃ U : Set E3, IsOpen U ∧ K ⊆ U ∧ ∃ ρ₁ > 0, ∃ ψ : E3 × E3 → E3, ∃ M ≥ 0, Measurable ψ ∧
      (∀ p : E3 × E3, p.1 ∈ U → p.2 ∈ ball p.1 ρ₁ →
        ContDiffAt ℝ 2 ψ p ∧ ‖fderiv ℝ ψ p‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ ψ) p‖ ≤ M ∧
        ‖(fderiv ℝ ψ p).comp (ContinuousLinearMap.inr ℝ E3 E3) - ContinuousLinearMap.id ℝ E3‖
          ≤ M * ‖p.2 - p.1‖ ∧
        (p.1, ψ p) ∈ P ∧ expMap g φ (p.1, ψ p) = p.2 ∧
        ‖ψ p - (p.2 - p.1)‖ ≤ M * ‖p.2 - p.1‖ ^ 2 ∧ ‖ψ p‖ ≤ 2 * ‖p.2 - p.1‖) ∧
      ∀ z ∈ U,
        (∀ w ∈ ball (0 : E3) (ρ₁ / 2), (z, w) ∈ P ∧
          DifferentiableAt ℝ (fun w => expMap g φ (z, w)) w ∧ 1 / 2 < expJac g φ (z, w) ∧
          expMap g φ (z, w) ∈ ball z ρ₁ ∧ ψ (z, expMap g φ (z, w)) = w) ∧
        ∀ W : E3 × E3 × ℝ → ℝ, Measurable W → (∃ B, ∀ x, |W x| ≤ B) →
        ∀ f : E3 → ℝ, Measurable f → (∃ m, ∀ y, |f y| ≤ m) →
          (∫ ω : sphere (0 : E3) 1,
              (∫ t in Ioo 0 (ρ₁ / 2), W (z, (ω : E3), t) * f (expMap g φ (z, t • (ω : E3))))
            ∂(volume : Measure E3).toSphere =
            ∫ y in (fun w => expMap g φ (z, w)) '' ball (0 : E3) (ρ₁ / 2),
              curvedKernel g φ W ψ (z, y) * f y) ∧
          (∫ ω : sphere (0 : E3) 1,
              (∫ t in Ioo 0 (ρ₁ / 2),
                W (z, (ω : E3), -t) * f (expMap g φ (z, (-t) • (ω : E3))))
            ∂(volume : Measure E3).toSphere =
            ∫ y in (fun w => expMap g φ (z, w)) '' ball (0 : E3) (ρ₁ / 2),
              curvedKernel g φ (Wrev W) ψ (z, y) * f y) := by
  obtain ⟨U, hU, hKU, ρ₁, hρ₁, ψ, M, hM, hψm, hD, hL⟩ := exists_uniform_C2 hF hK hKP
  refine ⟨U, hU, hKU, ρ₁, hρ₁, ψ, M, hM, hψm, fun p h1 h2 => ?_, fun z hz => ⟨fun w hw =>
    ⟨(hL z hz w hw).1, (hasFDerivAt_expMap_snd hF (p := (z, w)) (hL z hz w hw).1).differentiableAt,
      (hL z hz w hw).2⟩, ?_⟩⟩
  · obtain ⟨hc, hd1, hd2, hP, hexp, hq, h2b⟩ := hD p h1 h2
    have hdy := dy_sub_id (ψ := ψ) (U := U) (ρ := ρ₁) (M := M)
      (fun q hq1 hq2 => ⟨(hD q hq1 hq2).1, (hD q hq1 hq2).2.2.1, (hD q hq1 hq2).2.2.2.2.2.1⟩)
      h1 h2
    exact ⟨hc, hd1, hd2, hdy, hP, hexp, hq, h2b⟩
  intro W hWm ⟨B, hWb⟩ f hfm ⟨m, hfb⟩
  have hd : ∀ w ∈ ball (0 : E3) (ρ₁ / 2),
      DifferentiableAt ℝ (fun w => expMap g φ (z, w)) w :=
    fun w hw => (hasFDerivAt_expMap_snd hF (p := (z, w)) (hL z hz w hw).1).differentiableAt
  have hJ := fun w hw => (by linarith [(hL z hz w hw).2.1] : 0 < expJac g φ (z, w))
  have hinv := fun w hw => (hL z hz w hw).2.2.2
  exact ⟨integral_sphere_ray_eq_curvedKernel hd hJ hinv hWm hWb hfm hfb,
    integral_sphere_ray_neg_eq_curvedKernel hd hJ hinv hWm hWb hfm hfb⟩

/-- **Joint measurability of the kernel** (L3): on an open set `D` where `ψ` is continuous and lands
in `P`, the kernel `curvedKernel g φ W ψ`, cut off to `D`, is measurable in `(z, y)`. -/
theorem measurable_indicator_curvedKernel (hF : IsGeodesicFamily g Ω C S δ T φ P)
    {W : E3 × E3 × ℝ → ℝ} (hW : Measurable W) {ψ : E3 × E3 → E3} (hψm : Measurable ψ)
    {D : Set (E3 × E3)} (hD : IsOpen D) (hψc : ContinuousOn ψ D)
    (hP : ∀ p ∈ D, (p.1, ψ p) ∈ P) :
    Measurable (D.indicator (curvedKernel g φ W ψ)) := by
  classical
  set J : E3 × E3 → ℝ := fun p => expJac g φ (p.1, ψ p)
  have hJc : ContinuousOn J D := fun p hp =>
    ContinuousAt.comp_continuousWithinAt (g := expJac g φ) (f := fun q : E3 × E3 => (q.1, ψ q))
      (contDiffAt_expJac hF (hP p hp)).continuousAt
      (continuousWithinAt_fst.prodMk (hψc p hp))
  have hJm : Measurable (D.piecewise J 1) :=
    hJc.measurable_piecewise continuousOn_const hD.measurableSet
  have hN : Measurable fun p : E3 × E3 => W (p.1, ‖ψ p‖⁻¹ • ψ p, ‖ψ p‖) :=
    hW.comp (measurable_fst.prodMk (((hψm.norm).inv.smul hψm).prodMk hψm.norm))
  have heq : D.indicator (curvedKernel g φ W ψ) = D.indicator
      (fun p => W (p.1, ‖ψ p‖⁻¹ • ψ p, ‖ψ p‖) / (‖ψ p‖ ^ 2 * D.piecewise J 1 p)) := by
    refine indicator_congr fun p hp => ?_
    simp only [curvedKernel, Set.piecewise_eq_of_mem _ _ _ hp, J]
  rw [heq]
  exact (hN.div ((hψm.norm.pow_const 2).mul hJm)).indicator hD.measurableSet

/-- **Geodesic homogeneity** (L1): rescaling the launch velocity by `c`, `|c| ≤ 1`, rescales time.
`φ (z, c v) t = (γ (c t), c γ' (c t))` with `(γ, γ') = φ (z, v)`. -/
theorem flow_smul (hF : IsGeodesicFamily g Ω C S δ T φ P) {z v : E3} {c : ℝ} (hc : |c| ≤ 1)
    (hv : (z, v) ∈ P) (hcv : (z, c • v) ∈ P) {t : ℝ} (ht : t ∈ Ioo (-T) T) :
    φ (z, c • v) t = ((φ (z, v) (c * t)).1, c • (φ (z, v) (c * t)).2) := by
  set Φ := φ (z, v)
  set G := φ (z, c • v)
  set f : ℝ → E3 × E3 := fun s => ((Φ (c * s)).1, c • (Φ (c * s)).2) with hfdef
  set b := (|t| + T) / 2
  have hT : 0 < T := by linarith [hF.one_lt]
  have htT : |t| < T := abs_lt.2 ⟨by linarith [ht.1], ht.2⟩
  have hbT : b < T := by simp only [b]; linarith
  have htb : t ∈ Ioo (-b) b := by
    have := abs_lt.1 (show |t| < b by simp only [b]; linarith); exact ⟨this.1, this.2⟩
  have hsub : ∀ s ∈ Icc (-b) b, s ∈ Ioo (-T) T := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcs : ∀ s ∈ Ioo (-T) T, c * s ∈ Ioo (-T) T := fun s hs => by
    have h1 : |c * s| < T := by
      rw [abs_mul]
      calc |c| * |s| ≤ 1 * |s| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
        _ = |s| := one_mul _
        _ < T := abs_lt.2 ⟨by linarith [hs.1], hs.2⟩
    exact ⟨(abs_lt.1 h1).1, (abs_lt.1 h1).2⟩
  -- f solves the geodesic equation
  set L : E3 × E3 →L[ℝ] E3 × E3 :=
    (ContinuousLinearMap.fst ℝ E3 E3).prod (c • ContinuousLinearMap.snd ℝ E3 E3)
  have hfL : f = fun s => L (Φ (c * s)) := by
    funext s; simp [hfdef, L]
  have hfd : ∀ s ∈ Ioo (-T) T, HasDerivAt f (geodesicField g (metricDeriv g) (f s)) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => Φ (c * s))
        (c • geodesicField g (metricDeriv g) (Φ (c * s))) s := by
      have := (hF.deriv _ hv (c * s) (hcs s hs)).scomp s ((hasDerivAt_id s).const_mul c)
      simp only [mul_one] at this
      exact this
    have h2 := L.hasFDerivAt.comp_hasDerivAt s h1
    rw [hfL]
    convert h2 using 1
    · rfl
    have hW : (Φ (c * s)).1 ∈ Ω := (hF.C_subset (hF.mem_C hv (hcs s hs))).1
    have hLq : ∀ q : E3 × E3, L q = (q.1, c • q.2) := fun q => rfl
    simp only [hLq]
    simp only [geodesicField, Prod.smul_fst, Prod.smul_snd, christoffel_smul (hF.coercive _ hW),
      smul_smul, pow_two]
  have hGd : ∀ s ∈ Ioo (-T) T, HasDerivAt G (geodesicField g (metricDeriv g) (G s)) s :=
    fun s hs => hF.deriv _ hcv s hs
  -- a compact set carrying both curves, with a Lipschitz field on it
  have hfc : ContinuousOn f (Icc (-b) b) := fun s hs =>
    (hfd s (hsub s hs)).continuousAt.continuousWithinAt
  have hGc : ContinuousOn G (Icc (-b) b) := fun s hs =>
    (hGd s (hsub s hs)).continuousAt.continuousWithinAt
  set K := G '' Icc (-b) b ∪ f '' Icc (-b) b
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn hGc).union
    (isCompact_Icc.image_of_continuousOn hfc)
  have hKU : K ⊆ Ω ×ˢ (univ : Set E3) := by
    rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact hF.C_subset (hF.mem_C hcv (hsub s hs))
    · exact ⟨(hF.C_subset (hF.mem_C hv (hcs s (hsub s hs)))).1, mem_univ _⟩
  have hUo : IsOpen (Ω ×ˢ (univ : Set E3)) := hF.isOpen_W.prod isOpen_univ
  obtain ⟨δ', hδ', hδU⟩ := hK.exists_cthickening_subset_open hUo hKU
  obtain ⟨Lf, M, M2, h⟩ := exists_isC2FieldOn_of_contDiffOn hUo
    (contDiffOn_geodesicField hF.isOpen_W hF.contDiffOn_g hF.coercive) (hK.cthickening) hδU hδ'
    (S := K) fun x hx => closedBall_subset_cthickening hx δ'
  have heq : f 0 = G 0 := by
    simp only [hfdef, mul_zero, Φ, G, hF.init _ hv, hF.init _ hcv]
  have := ODE_solution_unique_of_mem_Ioo (v := fun _ => geodesicField g (metricDeriv g))
    (s := fun _ => K) (fun _ _ => h.c1.lip) (show (0 : ℝ) ∈ Ioo (-b) b from
      ⟨by simp only [b]; linarith [abs_nonneg t, hT], by simp only [b]; linarith [abs_nonneg t]⟩)
    (fun s hs => ⟨hfd s (hsub s (Ioo_subset_Icc_self hs)),
      Or.inr ⟨s, Ioo_subset_Icc_self hs, rfl⟩⟩)
    (fun s hs => ⟨hGd s (hsub s (Ioo_subset_Icc_self hs)),
      Or.inl ⟨s, Ioo_subset_Icc_self hs, rfl⟩⟩) heq htb
  exact this.symm

/-- **Homogeneity of `exp`**: for `0 ≤ c ≤ 1`, `exp_z (c v)` is the geodesic of `(z, v)` at
time `c`. -/
theorem expMap_smul (hF : IsGeodesicFamily g Ω C S δ T φ P) {z v : E3} {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hv : (z, v) ∈ P) (hcv : (z, c • v) ∈ P) :
    expMap g φ (z, c • v) = (φ (z, v) c).1 := by
  rw [← hF.flow_one hcv, flow_smul hF (abs_le.2 ⟨by linarith, hc1⟩) hv hcv
    (hF.Icc_subset ⟨zero_le_one, le_rfl⟩), mul_one]

/-- **FrameAffineFreeze** (scalar core): if `u > 0` and `|u'| ≤ A u²` on `[0, t]`, then
`|u 0 / u t − 1| ≤ A t u 0`. With `u = x ∘ γ` this is the `1 + O(x t)` gap between the base-point
rescale `x(z)` and the frame scale `x(γ t)` along a curve whose `x`-velocity is `O(x²)`. -/
theorem frameAffineFreeze {u u' : ℝ → ℝ} {A t : ℝ} (ht : 0 ≤ t)
    (hpos : ∀ s ∈ Icc 0 t, 0 < u s) (hd : ∀ s ∈ Icc 0 t, HasDerivAt u (u' s) s)
    (hb : ∀ s ∈ Icc 0 t, |u' s| ≤ A * u s ^ 2) :
    |u 0 / u t - 1| ≤ A * t * u 0 := by
  have hw : ∀ s ∈ Icc 0 t, HasDerivWithinAt (fun s => (u s)⁻¹) (-(u' s) / u s ^ 2) (Icc 0 t) s :=
    fun s hs => by
      have := ((hd s hs).inv (hpos s hs).ne').hasDerivWithinAt (s := Icc 0 t)
      rw [neg_div] at this ⊢
      exact this
  have hwb : ∀ s ∈ Ico 0 t, ‖-(u' s) / u s ^ 2‖ ≤ A := fun s hs => by
    have hs' := Ico_subset_Icc_self hs
    have hu := pow_pos (hpos s hs') 2
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hu, div_le_iff₀ hu]
    exact hb s hs'
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hw hwb t ⟨ht, le_rfl⟩
  rw [Real.norm_eq_abs, sub_zero] at hmv
  have h0 := hpos 0 ⟨le_rfl, ht⟩
  have ht' := hpos t ⟨ht, le_rfl⟩
  have heq : u 0 / u t - 1 = u 0 * ((u t)⁻¹ - (u 0)⁻¹) := by
    field_simp
  rw [heq, abs_mul, abs_of_pos h0]
  calc u 0 * |(u t)⁻¹ - (u 0)⁻¹| ≤ u 0 * (A * t) := mul_le_mul_of_nonneg_left hmv h0.le
    _ = A * t * u 0 := by ring

/-- Curves in scattering time `s = t_E / x(z)`: the weight on Euclidean time. -/
def scatWeight (x : E3 → ℝ) (a : E3 × E3 × ℝ → ℝ) (p : E3 × E3 × ℝ) : ℝ :=
  (x p.1)⁻¹ * a (p.1, p.2.1, p.2.2 / x p.1)

/-- **Scattering time to Euclidean time**: for `x z > 0`,
`∫_0^{ρ/x(z)} a(z, ω, s) F(x(z) s) ds = ∫_0^ρ scatWeight x a (z, ω, t) F(t) dt`. -/
theorem integral_scatTime {x : E3 → ℝ} {z ω : E3} (hx : 0 < x z) (a : E3 × E3 × ℝ → ℝ)
    (F : ℝ → ℝ) (ρ : ℝ) :
    ∫ s in (0 : ℝ)..ρ / x z, a (z, ω, s) * F (x z * s) =
      ∫ t in (0 : ℝ)..ρ, scatWeight x a (z, ω, t) * F t := by
  have hx0 : x z ≠ 0 := hx.ne'
  have h := intervalIntegral.integral_comp_mul_left
    (fun t => a (z, ω, t / x z) * F t) hx0 (a := 0) (b := ρ / x z)
  simp only [mul_zero, mul_div_cancel₀ _ hx0, mul_div_cancel_left₀ _ hx0] at h
  rw [h, smul_eq_mul, ← intervalIntegral.integral_const_mul]
  simp only [scatWeight, mul_assoc]

end MathlibExt.Analysis.Scattering.CurvedKernelUniformCoV3D
