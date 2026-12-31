/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Geodesic Taylor form and the exponential map near the zero section (BR-11a-2, rung 1)

For a `C³` coercive metric `g`, `BR-11a-1` (`GeodesicFlowC2Dependence3D`) shows that a geodesic
family `φ (x, v) t = (γ t, γ' t)` depends `C²` on `((x, v), t)`. This file turns that into the
local geometry the curved X-ray kernel needs.

## Main definitions

* `hadamardG A q t = ∫₀¹ (1 - s) A q (s t) ds`, and `geodesicG g φ = hadamardG (sprayAlong g φ)`,
  with `sprayAlong g φ q s = Γ(γ_q s, γ_q' s)`.
* `IsGeodesicFamily g W C S δ T φ P`: the hypotheses of `contDiffOn_geodesic_flow`, bundled,
  plus `T > 1`.
* `expMap g φ (z, w) = z + w + expG g φ (z, w)` with `expG g φ p = geodesicG g φ p 1`: the
  time-one position, and `expPair g φ (z, w) = (z, exp_z w)`.

## Main results

* `taylor_two`, `integral_remainder_eq`, `contDiffOn_hadamardG`: second-order Taylor formula with
  Hadamard remainder; the remainder coefficient of a `Cⁿ` family is `Cⁿ`.
* `geodesic_taylor`, `contDiffOn_geodesicG`: `γ_{(x, v)}(t) = x + t v + t² G((x, v), t)` with `G`
  `C²` on `P × (-T, T)`.
* `christoffel_smul`, `exists_christoffel_sq_bound`: the spray is quadratic in the velocity,
  `‖Γ(x, v)‖ ≤ B ‖v‖²` over a compact set of base points.
* `IsGeodesicFamily.flow_zero` (rest points stay put, by uniqueness), `dist_flow_le` (Gronwall).
* `IsGeodesicFamily.exists_expG_bound`, `hasFDerivAt_expG_zero`: `‖expG (z, w)‖ ≤ c ‖w‖²`, so
  `expPair` has derivative `(a, b) ↦ (a, a + b)` on the zero section.
* `IsGeodesicFamily.exists_expPair_inverse`: `expPair` is a local `C²` diffeomorphism from a
  neighbourhood of `(z₀, 0)` onto a neighbourhood of `(z₀, z₀)` (inverse function theorem).
* `IsGeodesicFamily.exists_expInv`: the inverse `ψ` near the diagonal is `C²`, with
  `‖ψ (z, y) - (y - z)‖ ≤ C ‖y - z‖²` and `‖ψ (z, y)‖ ≤ 2 ‖y - z‖`; it is also a left inverse,
  `ψ (z, exp_z w) = w` for `(z, w)` near `(z₀, 0)` (injectivity for small launch velocities only).

## Not in this file

* The Jacobian expansion and the kernel split `b(z, ω) |z - y|⁻² + c_diag(z, y) |z - y|⁻²`
  (`BR-11a-2` rung 2).
* The integral identity from the curved ray form to the kernel form (released).
* Uniformity in `z₀`: every statement is local at one base point; compactness covers.
* Symmetry of `g` is not assumed; only for symmetric `g` is this the Riemannian exponential map.

## References

* M. do Carmo, *Riemannian Geometry*, Birkhäuser 1992, Chapter 3 (the exponential map).
* P. Hartman, *Ordinary Differential Equations*, 2nd ed., SIAM 2002, Chapter V.
-/

@[expose] public section

open Set Metric Filter Topology intervalIntegral
open scoped NNReal
open MathlibExt.Analysis.ODE.FlowContDiffDependence
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D

namespace MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

section Taylor

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Second-order Taylor formula with integral remainder. -/
lemma taylor_two {γ γ' A : ℝ → E} {T t : ℝ} (ht : t ∈ Ioo (-T) T)
    (hγ : ∀ s ∈ Ioo (-T) T, HasDerivAt γ (γ' s) s)
    (hγ' : ∀ s ∈ Ioo (-T) T, HasDerivAt γ' (A s) s)
    (hA : ContinuousOn A (Ioo (-T) T)) :
    γ t = γ 0 + t • γ' 0 + ∫ u in (0:ℝ)..t, (t - u) • A u := by
  have hT : 0 < T := by linarith [ht.1, ht.2]
  have hsub : uIcc 0 t ⊆ Ioo (-T) T := by
    intro u hu
    rcases le_total 0 t with h | h
    · rw [uIcc_of_le h] at hu; exact ⟨by linarith [hu.1], by linarith [hu.2, ht.2]⟩
    · rw [uIcc_of_ge h] at hu; exact ⟨by linarith [hu.1, ht.1], by linarith [hu.2]⟩
  have hd : ∀ u ∈ uIcc 0 t, HasDerivAt (fun u => γ u + (t - u) • γ' u) ((t - u) • A u) u := by
    intro u hu
    have h1 := hγ u (hsub hu)
    have h2 := ((hasDerivAt_id u).const_sub t).smul (hγ' u (hsub hu))
    convert h1.add h2 using 1
    · rfl
    · simp only [id, neg_one_smul]; abel
  have hint : IntervalIntegrable (fun u => (t - u) • A u) MeasureTheory.volume 0 t :=
    ((continuousOn_const.sub continuousOn_id).smul (hA.mono hsub)).intervalIntegrable
  rw [integral_eq_sub_of_hasDerivAt hd hint]
  simp

omit [CompleteSpace E] in
/-- The remainder in Hadamard form: `∫₀ᵗ (t - u) A u = t² ∫₀¹ (1 - s) A (s t)`. -/
lemma integral_remainder_eq (A : ℝ → E) (t : ℝ) :
    ∫ u in (0:ℝ)..t, (t - u) • A u = (t ^ 2) • ∫ s in (0:ℝ)..1, (1 - s) • A (s * t) := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (f := fun u : ℝ => (t - u) • A u) t
  simp only [mul_zero, mul_one] at h
  rw [← h, pow_two, mul_smul]
  congr 1
  rw [← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr (fun s _ => ?_)
  simp only [smul_smul, mul_comm s t]
  congr 1; ring

/-- The Hadamard quotient of a family. -/
noncomputable def hadamardG (A : H → ℝ → E) (q : H) (t : ℝ) : E :=
  ∫ s in (0:ℝ)..1, (1 - s) • A q (s * t)

omit [CompleteSpace E] in
lemma contDiffOn_hadamardG {A : H → ℝ → E} {P : Set H} (hP : IsOpen P) {T : ℝ} {n : ℕ∞}
    (hA : ContDiffOn ℝ n (fun z : H × ℝ => A z.1 z.2) (P ×ˢ Ioo (-T) T)) :
    ContDiffOn ℝ n (fun z : H × ℝ => hadamardG A z.1 z.2) (P ×ˢ Ioo (-T) T) := by
  have hopen : IsOpen (P ×ˢ Ioo (-T) T) := hP.prod isOpen_Ioo
  refine ContDiffOn.parametric_intervalIntegral (μ := MeasureTheory.volume)
    (f := fun z s => (1 - s) • A z.1 (s * z.2))
    hopen ?_
  have hmap : ContDiffOn ℝ n (fun w : (H × ℝ) × ℝ => (w.1.1, w.2 * w.1.2))
      ((P ×ˢ Ioo (-T) T) ×ˢ uIcc 0 1) := by fun_prop
  have hmaps : MapsTo (fun w : (H × ℝ) × ℝ => (w.1.1, w.2 * w.1.2))
      ((P ×ˢ Ioo (-T) T) ×ˢ uIcc 0 1) (P ×ˢ Ioo (-T) T) := by
    rintro ⟨⟨q, t⟩, s⟩ ⟨⟨hq, ht⟩, hs⟩
    rw [uIcc_of_le zero_le_one] at hs
    refine ⟨hq, ?_⟩
    have habs : |s * t| ≤ |t| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_of_nonneg hs.1]; exact hs.2)
    have := abs_lt.2 ⟨ht.1, ht.2⟩
    exact abs_lt.1 (habs.trans_lt this)
  exact ((contDiffOn_const.sub contDiffOn_snd).smul (hA.comp hmap hmaps))

end Taylor

section Geodesic

/-- The spray along the family: `A q s = Γ(γ_q s, γ_q' s)`. -/
noncomputable def sprayAlong (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (φ : E3 × E3 → ℝ → E3 × E3)
    (q : E3 × E3) (s : ℝ) : E3 :=
  christoffel g (metricDeriv g) (φ q s).1 (φ q s).2

/-- The quadratic Taylor coefficient `G` of the geodesic family: `γ = x + t v + t² G`. -/
noncomputable def geodesicG (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (φ : E3 × E3 → ℝ → E3 × E3) :
    E3 × E3 → ℝ → E3 :=
  hadamardG (sprayAlong g φ)

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3} {C S : Set (E3 × E3)} {δ T : ℝ}
  {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

/-- The spray along a `C²` geodesic family is `C²` in `(launch, time)`. -/
lemma contDiffOn_sprayAlong (hW : IsOpen W) (hg : ContDiffOn ℝ 3 g W)
    (hcoer : ∀ x ∈ W, IsCoercive (g x)) (hC : IsCompact C) (hCW : C ⊆ W ×ˢ univ) (hδ : 0 < δ)
    (hSC : ∀ z ∈ S, closedBall z δ ⊆ C) (hP : IsOpen P) (h0 : ∀ q ∈ P, φ q 0 = q)
    (hd : ∀ q ∈ P, ∀ s ∈ Ioo (-T) T,
      HasDerivAt (φ q) (geodesicField g (metricDeriv g) (φ q s)) s)
    (hS : ∀ q ∈ P, ∀ s ∈ Ioo (-T) T, φ q s ∈ S) :
    ContDiffOn ℝ 2 (fun z : (E3 × E3) × ℝ => sprayAlong g φ z.1 z.2) (P ×ˢ Ioo (-T) T) := by
  have hflow := contDiffOn_geodesic_flow hW hg hcoer hC hCW hδ hSC hP h0 hd hS
  have hfield := contDiffOn_geodesicField hW hg hcoer
  have hmaps : MapsTo (fun z : (E3 × E3) × ℝ => φ z.1 z.2) (P ×ˢ Ioo (-T) T) (W ×ˢ univ) :=
    fun z hz => hCW (hSC _ (hS _ hz.1 _ hz.2) (mem_closedBall_self hδ.le))
  exact contDiffOn_snd.comp (hfield.comp hflow hmaps) (mapsTo_univ _ _) |>.congr fun _ _ => rfl

/-- **Taylor form of the geodesic family.** `γ_{(x, v)}(t) = x + t v + t² G((x, v), t)`. -/
theorem geodesic_taylor (hW : IsOpen W) (hg : ContDiffOn ℝ 3 g W)
    (hcoer : ∀ x ∈ W, IsCoercive (g x)) (hC : IsCompact C) (hCW : C ⊆ W ×ˢ univ) (hδ : 0 < δ)
    (hSC : ∀ z ∈ S, closedBall z δ ⊆ C) (hP : IsOpen P) (h0 : ∀ q ∈ P, φ q 0 = q)
    (hd : ∀ q ∈ P, ∀ s ∈ Ioo (-T) T,
      HasDerivAt (φ q) (geodesicField g (metricDeriv g) (φ q s)) s)
    (hS : ∀ q ∈ P, ∀ s ∈ Ioo (-T) T, φ q s ∈ S) {q : E3 × E3} (hq : q ∈ P) {t : ℝ}
    (ht : t ∈ Ioo (-T) T) :
    (φ q t).1 = q.1 + t • q.2 + (t ^ 2) • geodesicG g φ q t := by
  have hA := contDiffOn_sprayAlong hW hg hcoer hC hCW hδ hSC hP h0 hd hS
  have hAc : ContinuousOn (sprayAlong g φ q) (Ioo (-T) T) := by
    have := hA.continuousOn.comp (Continuous.continuousOn (f := fun s : ℝ => (q, s))
      (by fun_prop)) (fun s hs => ⟨hq, hs⟩)
    exact this
  have h1 : ∀ s ∈ Ioo (-T) T, HasDerivAt (fun s => (φ q s).1) (φ q s).2 s :=
    fun s hs => (hd q hq s hs).fst
  have h2 : ∀ s ∈ Ioo (-T) T, HasDerivAt (fun s => (φ q s).2) (sprayAlong g φ q s) s :=
    fun s hs => (hd q hq s hs).snd
  rw [taylor_two ht h1 h2 hAc, integral_remainder_eq, h0 q hq]
  rfl

/-- **The Taylor coefficient is `C²`** in `(launch, time)`. -/
theorem contDiffOn_geodesicG (hW : IsOpen W) (hg : ContDiffOn ℝ 3 g W)
    (hcoer : ∀ x ∈ W, IsCoercive (g x)) (hC : IsCompact C) (hCW : C ⊆ W ×ˢ univ) (hδ : 0 < δ)
    (hSC : ∀ z ∈ S, closedBall z δ ⊆ C) (hP : IsOpen P) (h0 : ∀ q ∈ P, φ q 0 = q)
    (hd : ∀ q ∈ P, ∀ s ∈ Ioo (-T) T,
      HasDerivAt (φ q) (geodesicField g (metricDeriv g) (φ q s)) s)
    (hS : ∀ q ∈ P, ∀ s ∈ Ioo (-T) T, φ q s ∈ S) :
    ContDiffOn ℝ 2 (fun z : (E3 × E3) × ℝ => geodesicG g φ z.1 z.2) (P ×ˢ Ioo (-T) T) :=
  contDiffOn_hadamardG hP (contDiffOn_sprayAlong hW hg hcoer hC hCW hδ hSC hP h0 hd hS)


/-! ### The exponential map near the zero section -/

/-- The Koszul functional is quadratic in the velocity. -/
lemma koszulLin_smul (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (x v : E3) (c : ℝ) :
    koszulLin g x (c • v) = (c ^ 2) • koszulLin g x v := by
  ext w
  simp only [koszulLin, sub_apply, smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.apply_apply, map_smul,
    smul_eq_mul]
  ring

/-- **The spray is quadratic in the velocity**: `Γ(x, c v) = c² Γ(x, v)`. -/
lemma christoffel_smul {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {x : E3} (hx : IsCoercive (g x))
    (v : E3) (c : ℝ) :
    christoffel g (metricDeriv g) x (c • v) = (c ^ 2) • christoffel g (metricDeriv g) x v := by
  rw [christoffel_metricDeriv_eq hx, christoffel_metricDeriv_eq hx, koszulLin_smul, map_smul,
    smul_neg]

lemma christoffel_zero {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {x : E3} (hx : IsCoercive (g x)) :
    christoffel g (metricDeriv g) x 0 = 0 := by
  have h := christoffel_smul hx 0 0
  simpa using h

/-- **Quadratic bound for the spray** on a compact set of base points. -/
lemma exists_christoffel_sq_bound {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W K : Set E3} (hW : IsOpen W)
    (hg : ContDiffOn ℝ 3 g W) (hcoer : ∀ x ∈ W, IsCoercive (g x)) (hK : IsCompact K)
    (hKW : K ⊆ W) :
    ∃ B, 0 ≤ B ∧ ∀ x ∈ K, ∀ v, ‖christoffel g (metricDeriv g) x v‖ ≤ B * ‖v‖ ^ 2 := by
  have hc := (contDiffOn_christoffel hW hg hcoer).continuousOn.mono
    (prod_mono hKW (subset_univ (closedBall (0 : E3) 1)))
  obtain ⟨B, hB⟩ := (hK.prod (isCompact_closedBall (0 : E3) 1)).exists_bound_of_continuousOn hc
  refine ⟨max B 0, le_max_right _ _, fun x hx v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp [christoffel_zero (hcoer x (hKW hx))]
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  set u := ‖v‖⁻¹ • v
  have hu : u ∈ closedBall (0 : E3) 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hn.ne']
  have hvu : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hn.ne']
  have h1 := hB (x, u) ⟨hx, hu⟩
  rw [hvu, christoffel_smul (hcoer x (hKW hx)), norm_smul, norm_pow, Real.norm_eq_abs,
    abs_of_pos hn]
  have hu1 : ‖u‖ ≤ 1 := by simpa using hu
  calc ‖v‖ ^ 2 * ‖christoffel g (metricDeriv g) x u‖ ≤ ‖v‖ ^ 2 * max B 0 :=
        mul_le_mul_of_nonneg_left (h1.trans (le_max_left _ _)) (by positivity)
    _ = max B 0 * ‖‖v‖ • u‖ ^ 2 := by rw [← hvu]; ring


/-- The standing hypotheses on a geodesic family: `g` `C³` and coercive on the open `W`; `φ q` a
phase curve of the geodesic field on `(-T, T)` from `q`, for `q` in the open `P`, with values in
`S`, whose `δ`-balls lie in the compact `C ⊆ W × E3`; and `T > 1` (the exponential map is the
time-one map). -/
structure IsGeodesicFamily (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (W : Set E3) (C S : Set (E3 × E3))
    (δ T : ℝ) (φ : E3 × E3 → ℝ → E3 × E3) (P : Set (E3 × E3)) : Prop where
  isOpen_W : IsOpen W
  contDiffOn_g : ContDiffOn ℝ 3 g W
  coercive : ∀ x ∈ W, IsCoercive (g x)
  isCompact_C : IsCompact C
  C_subset : C ⊆ W ×ˢ univ
  δ_pos : 0 < δ
  ball_subset : ∀ z ∈ S, closedBall z δ ⊆ C
  isOpen_P : IsOpen P
  init : ∀ q ∈ P, φ q 0 = q
  deriv : ∀ q ∈ P, ∀ s ∈ Ioo (-T) T,
    HasDerivAt (φ q) (geodesicField g (metricDeriv g) (φ q s)) s
  mem : ∀ q ∈ P, ∀ s ∈ Ioo (-T) T, φ q s ∈ S
  one_lt : 1 < T

namespace IsGeodesicFamily

variable (hF : IsGeodesicFamily g W C S δ T φ P)
include hF

lemma mem_C {q : E3 × E3} (hq : q ∈ P) {s : ℝ} (hs : s ∈ Ioo (-T) T) : φ q s ∈ C :=
  hF.ball_subset _ (hF.mem q hq s hs) (mem_closedBall_self hF.δ_pos.le)

lemma zero_mem : (0 : ℝ) ∈ Ioo (-T) T := ⟨by linarith [hF.one_lt], by linarith [hF.one_lt]⟩

lemma Icc_subset : Icc (0 : ℝ) 1 ⊆ Ioo (-T) T :=
  fun s hs => ⟨by linarith [hs.1, hF.one_lt], by linarith [hs.2, hF.one_lt]⟩

lemma mem_self {q : E3 × E3} (hq : q ∈ P) : q ∈ S := by
  simpa [hF.init q hq] using hF.mem q hq 0 hF.zero_mem

/-- The geodesic field is Lipschitz on `S`. -/
lemma exists_lipschitz : ∃ Lf : ℝ≥0, LipschitzOnWith Lf (geodesicField g (metricDeriv g)) S := by
  obtain ⟨Lf, M, M2, h⟩ := exists_isC2FieldOn_of_contDiffOn (hF.isOpen_W.prod isOpen_univ)
    (contDiffOn_geodesicField hF.isOpen_W hF.contDiffOn_g hF.coercive) hF.isCompact_C
    hF.C_subset hF.δ_pos hF.ball_subset
  exact ⟨Lf, h.c1.lip⟩

/-- **Rest points.** Launched with zero velocity, the geodesic stays put. -/
lemma flow_zero {z : E3} (hz : (z, (0 : E3)) ∈ P) {t : ℝ} (ht : t ∈ Ioo (-T) T) :
    φ (z, 0) t = (z, 0) := by
  obtain ⟨Lf, hL⟩ := hF.exists_lipschitz
  have hzS := hF.mem_self hz
  have hzW : z ∈ W := (hF.C_subset (hF.ball_subset _ hzS (mem_closedBall_self hF.δ_pos.le))).1
  have hfield : geodesicField g (metricDeriv g) (z, 0) = 0 := by
    simp [geodesicField, christoffel_zero (hF.coercive z hzW)]
  refine ODE_solution_unique_of_mem_Ioo (v := fun _ => geodesicField g (metricDeriv g))
    (s := fun _ => S) (fun _ _ => hL) hF.zero_mem
    (fun s hs => ⟨hF.deriv _ hz s hs, hF.mem _ hz s hs⟩)
    (fun s _ => ⟨by rw [hfield]; exact hasDerivAt_const s _, hzS⟩) (hF.init _ hz) ht

/-- **Gronwall** on `[0, 1]`. -/
lemma dist_flow_le {Lf : ℝ≥0} (hL : LipschitzOnWith Lf (geodesicField g (metricDeriv g)) S)
    {q q' : E3 × E3} (hq : q ∈ P) (hq' : q' ∈ P) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    dist (φ q s) (φ q' s) ≤ dist q q' * Real.exp (Lf * s) := by
  have hc : ∀ p ∈ P, ContinuousOn (φ p) (Icc 0 1) := fun p hp t ht =>
    (hF.deriv p hp t (hF.Icc_subset ht)).continuousAt.continuousWithinAt
  have hd : ∀ p ∈ P, ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (φ p)
      (geodesicField g (metricDeriv g) (φ p t)) (Ici t) t := fun p hp t ht =>
    (hF.deriv p hp t (hF.Icc_subset (Ico_subset_Icc_self ht))).hasDerivWithinAt
  have hm : ∀ p ∈ P, ∀ t ∈ Ico (0 : ℝ) 1, φ p t ∈ S := fun p hp t ht =>
    hF.mem p hp t (hF.Icc_subset (Ico_subset_Icc_self ht))
  have := dist_le_of_trajectories_ODE_of_mem (v := fun _ => geodesicField g (metricDeriv g))
    (s := fun _ => S) (K := Lf) (fun _ _ => hL) (hc q hq) (hd q hq) (hm q hq) (hc q' hq')
    (hd q' hq') (hm q' hq') (by rw [hF.init q hq, hF.init q' hq']) s hs
  simpa using this

end IsGeodesicFamily


/-- The quadratic part of the exponential map: `expG (z, w) = G((z, w), 1)`. -/
noncomputable def expG (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (φ : E3 × E3 → ℝ → E3 × E3)
    (p : E3 × E3) : E3 :=
  geodesicG g φ p 1

/-- The exponential map `exp_z w = z + w + expG (z, w)` (the time-one position). -/
noncomputable def expMap (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (φ : E3 × E3 → ℝ → E3 × E3)
    (p : E3 × E3) : E3 :=
  p.1 + p.2 + expG g φ p

/-- The pair map `(z, w) ↦ (z, exp_z w)`. -/
noncomputable def expPair (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (φ : E3 × E3 → ℝ → E3 × E3)
    (p : E3 × E3) : E3 × E3 :=
  (p.1, expMap g φ p)

/-- The derivative of `expPair` on the zero section, `(a, b) ↦ (a, a + b)`, as an equivalence. -/
noncomputable def shearEquiv : (E3 × E3) ≃L[ℝ] (E3 × E3) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ E3 E3).prod
      (ContinuousLinearMap.fst ℝ E3 E3 + ContinuousLinearMap.snd ℝ E3 E3))
    ((ContinuousLinearMap.fst ℝ E3 E3).prod
      (ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3))
    (fun p => by simp) (fun p => by simp)

lemma shearEquiv_apply (p : E3 × E3) : shearEquiv p = (p.1, p.1 + p.2) := rfl

namespace IsGeodesicFamily

variable (hF : IsGeodesicFamily g W C S δ T φ P)
include hF

/-- The time-one position is the exponential map. -/
lemma flow_one {q : E3 × E3} (hq : q ∈ P) : (φ q 1).1 = expMap g φ q := by
  rw [geodesic_taylor hF.isOpen_W hF.contDiffOn_g hF.coercive hF.isCompact_C hF.C_subset
    hF.δ_pos hF.ball_subset hF.isOpen_P hF.init hF.deriv hF.mem hq
    (hF.Icc_subset ⟨zero_le_one, le_rfl⟩)]
  simp [expMap, expG]

lemma contDiffOn_expG : ContDiffOn ℝ 2 (expG g φ) P := by
  have h := contDiffOn_geodesicG hF.isOpen_W hF.contDiffOn_g hF.coercive hF.isCompact_C
    hF.C_subset hF.δ_pos hF.ball_subset hF.isOpen_P hF.init hF.deriv hF.mem
  have hm : ContDiffOn ℝ 2 (fun p : E3 × E3 => (p, (1 : ℝ))) P :=
    contDiffOn_id.prodMk contDiffOn_const
  have h2 := ContDiffOn.comp (g := fun z : (E3 × E3) × ℝ => geodesicG g φ z.1 z.2) h hm
    (fun p hp => ⟨hp, hF.Icc_subset ⟨zero_le_one, le_rfl⟩⟩)
  exact h2

/-- **`expG` is quadratic in the velocity**: `‖expG (z, w)‖ ≤ c ‖w‖²`. -/
lemma exists_expG_bound :
    ∃ c, 0 ≤ c ∧ ∀ z w : E3, (z, w) ∈ P → (z, (0 : E3)) ∈ P → ‖expG g φ (z, w)‖ ≤ c * ‖w‖ ^ 2 := by
  obtain ⟨Lf, hL⟩ := hF.exists_lipschitz
  have hK : IsCompact (Prod.fst '' C) := hF.isCompact_C.image continuous_fst
  have hKW : Prod.fst '' C ⊆ W := by
    rintro _ ⟨p, hp, rfl⟩; exact (hF.C_subset hp).1
  obtain ⟨B, hB0, hB⟩ := exists_christoffel_sq_bound hF.isOpen_W hF.contDiffOn_g hF.coercive hK
    hKW
  refine ⟨B * Real.exp Lf ^ 2, by positivity, fun z w hzw hz0 => ?_⟩
  have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖(1 - s) • sprayAlong g φ (z, w) (s * 1)‖ ≤
      B * Real.exp Lf ^ 2 * ‖w‖ ^ 2 := by
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    have hsI : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
    rw [mul_one, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
    have hd := hF.dist_flow_le hL hzw hz0 hsI
    rw [hF.flow_zero hz0 (hF.Icc_subset hsI)] at hd
    have hdist : dist (z, w) (z, (0 : E3)) = ‖w‖ := by
      simp [dist_eq_norm]
    rw [hdist] at hd
    have hv : ‖(φ (z, w) s).2‖ ≤ ‖w‖ * Real.exp Lf := by
      have h1 : ‖(φ (z, w) s).2‖ ≤ dist (φ (z, w) s) (z, 0) := by
        calc ‖(φ (z, w) s).2‖ = ‖(φ (z, w) s - (z, 0)).2‖ := by simp
          _ ≤ ‖φ (z, w) s - (z, 0)‖ := norm_snd_le _
          _ = dist (φ (z, w) s) (z, 0) := (dist_eq_norm _ _).symm
      refine h1.trans (hd.trans ?_)
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_of_le_one_right Lf.coe_nonneg hsI.2)) (norm_nonneg _)
    have hA := hB _ ⟨φ (z, w) s, hF.mem_C hzw (hF.Icc_subset hsI), rfl⟩ (φ (z, w) s).2
    calc (1 - s) * ‖sprayAlong g φ (z, w) s‖ ≤ 1 * ‖sprayAlong g φ (z, w) s‖ := by
          gcongr; linarith [hs.1]
      _ ≤ B * ‖(φ (z, w) s).2‖ ^ 2 := by rw [one_mul]; exact hA
      _ ≤ B * (‖w‖ * Real.exp Lf) ^ 2 := by gcongr
      _ = B * Real.exp Lf ^ 2 * ‖w‖ ^ 2 := by ring
  have := norm_integral_le_of_norm_le_const hpt
  simpa [expG, geodesicG, hadamardG] using this

/-- **`expG` has zero derivative on the zero section.** -/
lemma hasFDerivAt_expG_zero {z₀ : E3} (hz : (z₀, (0 : E3)) ∈ P) :
    HasFDerivAt (expG g φ) (0 : E3 × E3 →L[ℝ] E3) (z₀, 0) := by
  obtain ⟨c, hc0, hc⟩ := hF.exists_expG_bound
  obtain ⟨ε, hε, hεP⟩ := Metric.isOpen_iff.1 hF.isOpen_P _ hz
  have h00 : expG g φ (z₀, 0) = 0 := by
    have := hc z₀ 0 hz hz; simpa using this
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.2 fun k hk => ?_
  have hball : ball (0 : E3 × E3) (min ε (k / (c + 1))) ∈ 𝓝 (0 : E3 × E3) :=
    ball_mem_nhds _ (lt_min hε (by positivity))
  filter_upwards [hball] with h hh
  rw [mem_ball_zero_iff] at hh
  have hh1 : ‖h‖ < ε := hh.trans_le (min_le_left _ _)
  have hh2 : ‖h‖ < k / (c + 1) := hh.trans_le (min_le_right _ _)
  have e : (z₀, (0 : E3)) + h = (z₀ + h.1, h.2) := by ext <;> simp
  have hp : (z₀ + h.1, h.2) ∈ P := e ▸ hεP (by simpa [dist_eq_norm] using hh1)
  have hp0 : ((z₀ + h.1), (0 : E3)) ∈ P := hεP (by
    rw [mem_ball, Prod.dist_eq]
    simp only [dist_self_add_left, dist_self, norm_nonneg, sup_of_le_left]
    exact lt_of_le_of_lt (norm_fst_le h) hh1)
  have hb := hc (z₀ + h.1) h.2 hp hp0
  have hsnd : ‖h.2‖ ≤ ‖h‖ := norm_snd_le h
  simp only [h00, sub_zero, zero_apply]
  rw [e]
  calc ‖expG g φ (z₀ + h.1, h.2)‖ ≤ c * ‖h.2‖ ^ 2 := hb
    _ ≤ c * ‖h‖ ^ 2 := by gcongr
    _ ≤ (c + 1) * ‖h‖ * ‖h‖ := by nlinarith [norm_nonneg h]
    _ ≤ k * ‖h‖ := by
        gcongr
        rw [lt_div_iff₀ (by positivity)] at hh2
        linarith

lemma contDiffAt_expPair {p : E3 × E3} (hp : p ∈ P) : ContDiffAt ℝ 2 (expPair g φ) p := by
  have hG := (hF.contDiffOn_expG).contDiffAt (hF.isOpen_P.mem_nhds hp)
  exact contDiffAt_fst.prodMk ((contDiffAt_fst.add contDiffAt_snd).add hG)

lemma hasFDerivAt_expPair_zero {z₀ : E3} (hz : (z₀, (0 : E3)) ∈ P) :
    HasFDerivAt (expPair g φ) ((shearEquiv : (E3 × E3) ≃L[ℝ] (E3 × E3)) : E3 × E3 →L[ℝ] E3 × E3)
      (z₀, 0) := by
  have h := (hasFDerivAt_fst (p := (z₀, (0 : E3)))).prodMk
    ((hasFDerivAt_fst.add hasFDerivAt_snd).add (hF.hasFDerivAt_expG_zero hz))
  have h' : HasFDerivAt (expPair g φ) _ (z₀, (0 : E3)) := h
  refine h'.congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
  simp [shearEquiv_apply]

/-- **The exponential map is a local `C²` diffeomorphism near the zero section.** Around each
`(z₀, 0) ∈ P` there are neighbourhoods `U ∋ (z₀, 0)` (inside `P`) and `V ∋ (z₀, z₀)` and a `C²`
map `ψ : V → U` inverting `(z, w) ↦ (z, exp_z w)` on both sides. -/
theorem exists_expPair_inverse {z₀ : E3} (hz : (z₀, (0 : E3)) ∈ P) :
    ∃ U ∈ 𝓝 (z₀, (0 : E3)), ∃ V ∈ 𝓝 (z₀, z₀), ∃ ψ : E3 × E3 → E3 × E3,
      U ⊆ P ∧ ContDiffOn ℝ 2 ψ V ∧ MapsTo ψ V U ∧ MapsTo (expPair g φ) U V ∧
      (∀ y ∈ V, expPair g φ (ψ y) = y) ∧ (∀ p ∈ U, ψ (expPair g φ p) = p) := by
  have hc := hF.contDiffAt_expPair hz
  have hd := hF.hasFDerivAt_expPair_zero hz
  set e := hc.toOpenPartialHomeomorph (expPair g φ) hd (by norm_num)
  have he : (e : E3 × E3 → E3 × E3) = expPair g φ := rfl
  have hsrc : (z₀, (0 : E3)) ∈ e.source := hc.mem_toOpenPartialHomeomorph_source hd _
  have hval : expPair g φ (z₀, 0) = (z₀, z₀) := by
    have h0 : expG g φ (z₀, 0) = 0 := by
      have := (hF.hasFDerivAt_expG_zero hz)
      obtain ⟨c, -, hc'⟩ := hF.exists_expG_bound
      simpa using hc' z₀ 0 hz hz
    simp [expPair, expMap, h0]
  have htgt : (z₀, z₀) ∈ e.target := by
    rw [← hval]; exact hc.image_mem_toOpenPartialHomeomorph_target hd _
  have hsymm : ContDiffAt ℝ 2 e.symm (z₀, z₀) := by
    have h := hc.to_localInverse hd (by norm_num)
    rw [hval] at h
    exact h
  obtain ⟨u, hu, hu2⟩ := hsymm.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨u', hu'sub, hu'open, hu'mem⟩ := _root_.mem_nhds_iff.1 hu
  have hsz : e.symm (z₀, z₀) = (z₀, 0) := by
    rw [← hval, ← he]; exact e.left_inv hsrc
  set U := e.source ∩ e ⁻¹' u' ∩ P
  set V := e.target ∩ u' ∩ e.symm ⁻¹' P
  have hUopen : IsOpen U :=
    (e.continuousOn.isOpen_inter_preimage e.open_source hu'open).inter hF.isOpen_P
  have hVopen : IsOpen V := by
    have h := e.continuousOn_symm.isOpen_inter_preimage e.open_target hF.isOpen_P
    have h2 : V = (e.target ∩ e.symm ⁻¹' P) ∩ u' := by
      ext y; simp only [V, mem_inter_iff, mem_preimage]; tauto
    rw [h2]; exact h.inter hu'open
  refine ⟨U, hUopen.mem_nhds ⟨⟨hsrc, by simpa [he, hval] using hu'mem⟩, hz⟩, V,
    hVopen.mem_nhds ⟨⟨htgt, hu'mem⟩, by simp [hsz, hz]⟩, e.symm, inter_subset_right,
    hu2.mono (fun y hy => hu'sub hy.1.2), fun y hy => ⟨⟨e.map_target hy.1.1, ?_⟩, hy.2⟩,
    fun p hp => ⟨⟨e.map_source hp.1.1, hp.1.2⟩, ?_⟩,
    fun y hy => e.right_inv hy.1.1, fun p hp => e.left_inv hp.1.1⟩
  · simp only [mem_preimage, e.right_inv hy.1.1]; exact hy.1.2
  · simp only [mem_preimage]; rw [← he, e.left_inv hp.1.1]; exact hp.2


lemma expPair_zero {z₀ : E3} (hz : (z₀, (0 : E3)) ∈ P) : expPair g φ (z₀, 0) = (z₀, z₀) := by
  obtain ⟨c, -, hc⟩ := hF.exists_expG_bound
  have h0 : expG g φ (z₀, 0) = 0 := by simpa using hc z₀ 0 hz hz
  simp [expPair, expMap, h0]

/-- **The inverse exponential map near the diagonal.** Around `(z₀, z₀)` there is a `C²` map
`ψ` with `exp_z (ψ (z, y)) = y`, and the defect from the flat inverse is quadratic:
`‖ψ (z, y) - (y - z)‖ ≤ C ‖y - z‖²`, `‖ψ (z, y)‖ ≤ 2 ‖y - z‖`. It is also a left inverse on a
neighbourhood `U` of `(z₀, 0)`: `ψ (z, exp_z w) = w`, so `exp_z` is injective on small launch
velocities (uniqueness is local only). -/
theorem exists_expInv {z₀ : E3} (hz : (z₀, (0 : E3)) ∈ P) :
    ∃ V ∈ 𝓝 (z₀, z₀), ∃ ψ : E3 × E3 → E3, ∃ Cq, 0 ≤ Cq ∧ ContDiffOn ℝ 2 ψ V ∧
      (∀ y ∈ V, (y.1, ψ y) ∈ P ∧ expMap g φ (y.1, ψ y) = y.2 ∧
        ‖ψ y - (y.2 - y.1)‖ ≤ Cq * ‖y.2 - y.1‖ ^ 2 ∧ ‖ψ y‖ ≤ 2 * ‖y.2 - y.1‖) ∧
      ∃ U ∈ 𝓝 (z₀, (0 : E3)), ∀ p ∈ U, (p.1, expMap g φ p) ∈ V ∧ ψ (p.1, expMap g φ p) = p.2 := by
  obtain ⟨U, hU, V, hV, Ψ, hUP, hΨ, hΨUV, -, hinv, hlinv⟩ := hF.exists_expPair_inverse hz
  obtain ⟨c, hc0, hc⟩ := hF.exists_expG_bound
  obtain ⟨V₀, hV₀sub, hV₀open, hV₀mem⟩ := _root_.mem_nhds_iff.1 hV
  have hΨz : Ψ (z₀, z₀) = (z₀, 0) := by
    rw [← hF.expPair_zero hz]; exact hlinv _ (mem_of_mem_nhds hU)
  have hΨc : ContinuousAt (fun y => ‖(Ψ y).2‖) (z₀, z₀) :=
    ((hΨ.continuousOn.continuousAt hV).snd).norm
  have hε : (0 : ℝ) < 1 / (2 * c + 1) := by positivity
  have h1 : ∀ᶠ y in 𝓝 (z₀, z₀), ‖(Ψ y).2‖ < 1 / (2 * c + 1) := by
    have h0 : ‖(Ψ (z₀, z₀)).2‖ < 1 / (2 * c + 1) := by simpa [hΨz] using hε
    exact hΨc.eventually (gt_mem_nhds h0)
  have h2 : ∀ᶠ y in 𝓝 (z₀, z₀), (y.1, (0 : E3)) ∈ P := by
    have hcont : Continuous fun y : E3 × E3 => (y.1, (0 : E3)) := by fun_prop
    exact hcont.continuousAt.preimage_mem_nhds (hF.isOpen_P.mem_nhds hz)
  set V' := {y | y ∈ V₀ ∧ ‖(Ψ y).2‖ < 1 / (2 * c + 1) ∧ (y.1, (0 : E3)) ∈ P}
  have hV' : V' ∈ 𝓝 (z₀, z₀) :=
    Filter.inter_mem (hV₀open.mem_nhds hV₀mem) (Filter.inter_mem h1 h2)
  refine ⟨V', hV', fun y => (Ψ y).2, 4 * c, by positivity,
    (contDiffOn_snd.comp hΨ (mapsTo_univ _ _) |>.mono fun y hy => hV₀sub hy.1), ?_, ?_⟩
  swap
  · have hc : ContinuousAt (expPair g φ) (z₀, 0) :=
      (hF.contDiffAt_expPair hz).continuousAt
    have hpre : expPair g φ ⁻¹' V' ∈ 𝓝 (z₀, (0 : E3)) :=
      hc.preimage_mem_nhds (by rw [hF.expPair_zero hz]; exact hV')
    refine ⟨U ∩ expPair g φ ⁻¹' V', Filter.inter_mem hU hpre, fun p hp => ⟨hp.2, ?_⟩⟩
    have h := hlinv p hp.1
    have : (p.1, expMap g φ p) = expPair g φ p := rfl
    rw [this]; exact congrArg Prod.snd h
  intro y hy
  have hyV := hV₀sub hy.1
  have he := hinv y hyV
  have hfst : (Ψ y).1 = y.1 := by
    have := congrArg Prod.fst he; simpa [expPair] using this
  have hsnd : expMap g φ (Ψ y) = y.2 := by
    have := congrArg Prod.snd he; simpa [expPair] using this
  have hΨy : Ψ y = (y.1, (Ψ y).2) := by ext <;> simp [hfst]
  have hP' : (y.1, (Ψ y).2) ∈ P := hΨy ▸ hUP (hΨUV hyV)
  have hexp : expMap g φ (y.1, (Ψ y).2) = y.2 := hΨy ▸ hsnd
  have hb := hc y.1 (Ψ y).2 hP' hy.2.2
  set w := (Ψ y).2
  have hdef : w - (y.2 - y.1) = -expG g φ (y.1, w) := by
    rw [← hexp]; simp only [expMap]; abel
  have hR : ‖w - (y.2 - y.1)‖ ≤ c * ‖w‖ ^ 2 := by rw [hdef, norm_neg]; exact hb
  have hcw : c * ‖w‖ ≤ 1 / 2 := by
    have hw := hy.2.1
    rw [lt_div_iff₀ (by positivity)] at hw
    nlinarith [norm_nonneg w]
  have hw2 : ‖w‖ ≤ 2 * ‖y.2 - y.1‖ := by
    have : ‖w‖ ≤ ‖y.2 - y.1‖ + ‖w - (y.2 - y.1)‖ := by
      have := norm_add_le (y.2 - y.1) (w - (y.2 - y.1)); simpa using this
    nlinarith [norm_nonneg w]
  refine ⟨hP', hexp, ?_, hw2⟩
  calc ‖w - (y.2 - y.1)‖ ≤ c * ‖w‖ ^ 2 := hR
    _ ≤ c * (2 * ‖y.2 - y.1‖) ^ 2 := by gcongr
    _ = 4 * c * ‖y.2 - y.1‖ ^ 2 := by ring

end IsGeodesicFamily

end Geodesic

end MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
