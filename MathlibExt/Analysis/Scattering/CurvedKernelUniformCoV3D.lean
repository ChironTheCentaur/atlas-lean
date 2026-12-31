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
      ∀ z ∈ ball z₀ r, ∀ w ∈ ball (0 : E3) r, (z, w) ∈ P ∧ 0 < expJac g φ (z, w) ∧
        (z, expMap g φ (z, w)) ∈ V ∧ ψ (z, expMap g φ (z, w)) = w := by
  obtain ⟨V, hVo, -, ψ, Cq, -, -, hCq, -, -, hψ, hψV, hinv, -⟩ :=
    exists_curvedKernel_split (W := fun _ => (0 : ℝ)) hF hz (fun _ _ => contDiffAt_const)
  have hpos : ∀ᶠ p in 𝓝 (z₀, (0 : E3)), 0 < expJac g φ p := by
    have h := (contDiffAt_expJac hF hz).continuousAt
    exact h.eventually (lt_mem_nhds (by rw [expJac_zero hF hz]; exact one_pos))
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
        (z, w) ∈ P ∧ 0 < expJac g φ (z, w) ∧ ψ (z, expMap g φ (z, w)) = w ∧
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
        (∀ w ∈ ball (0 : E3) ρ, (z, w) ∈ P ∧ 0 < expJac g φ (z, w) ∧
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
  have hJ := fun w hw => (hgood z hz w hw).2.1
  have hinv := fun w hw => (hgood z hz w hw).2.2.1
  exact ⟨integral_sphere_ray_eq_curvedKernel hd hJ hinv hWm hWb hfm hfb,
    integral_sphere_ray_neg_eq_curvedKernel hd hJ hinv hWm hWb hfm hfb⟩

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
