/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# unitFam step 2: the global flow of a globally Lipschitz, bounded vector field

RULING_UNITFAM step 2. For an autonomous vector field `F : X → X` on a real Banach space that is
`LipschitzWith K` and bounded by `C`, there is a global flow `φ : ℝ → X → X`
(`exists_isGlobalFlow`), built from Picard–Lindelöf on every `[-n, n]` and glued by uniqueness.
Every global flow has:

* `IsGlobalFlow.unique`: it is the only one (so the flow law `φ (s + t) = φ s ∘ φ t` holds);
* `IsGlobalFlow.dist_le`: `dist (φ t x) (φ t y) ≤ exp (K |t|) · dist x y` (Grönwall);
* `IsGlobalFlow.dist_time_le`: `dist (φ t x) (φ s x) ≤ C |t - s|`;
* `IsGlobalFlow.continuous_uncurry`, `measurable_uncurry`: it is jointly continuous, so measurable;
* `IsGlobalFlow.leftInverse`: `φ (-t)` inverts `φ t`.

Nothing here is specific to geodesics: the truncated spray of the unit-speed family is one such
`F` (`TruncatedSpray3D`). Constants are explicit: `K`, `C` and `T` only.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.UnitFamFlow3D

open Set Filter Topology Metric Real
open scoped NNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **A global flow** of the autonomous field `F`: `φ 0 = id` and `t ↦ φ t x` is an integral
curve of `F` for all time. -/
structure IsGlobalFlow (F : X → X) (φ : ℝ → X → X) : Prop where
  zero : ∀ x, φ 0 x = x
  hasDerivAt : ∀ x t, HasDerivAt (fun s => φ s x) (F (φ t x)) t

variable {F : X → X} {K C : ℝ≥0}

/-- Uniqueness of integral curves of a Lipschitz autonomous field, through one time. -/
theorem curve_unique (hF : LipschitzWith K F) {f g : ℝ → X} {t₀ : ℝ}
    (hf : ∀ t, HasDerivAt f (F (f t)) t) (hg : ∀ t, HasDerivAt g (F (g t)) t)
    (h : f t₀ = g t₀) : f = g :=
  ODE_solution_unique_univ (v := fun _ => F) (s := fun _ => univ) (K := K)
    (fun _ => hF.lipschitzOnWith) (fun t => ⟨hf t, trivial⟩) (fun t => ⟨hg t, trivial⟩) h

/-- The Grönwall constant `exp (K |t|)` as an `ℝ≥0`. -/
def expK (K : ℝ≥0) (t : ℝ) : ℝ≥0 := ⟨exp (K * |t|), (exp_pos _).le⟩

@[simp] lemma coe_expK (K : ℝ≥0) (t : ℝ) : (expK K t : ℝ) = exp (K * |t|) := rfl

lemma expK_neg (K : ℝ≥0) (t : ℝ) : expK K (-t) = expK K t := by
  ext; simp [abs_neg]

lemma expK_mono (K : ℝ≥0) {t T : ℝ} (h : |t| ≤ T) : expK K t ≤ expK K T := by
  rw [← NNReal.coe_le_coe, coe_expK, coe_expK]
  exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (h.trans (le_abs_self T)) K.2)

namespace IsGlobalFlow

variable {φ ψ : ℝ → X → X}

/-- **A global flow is unique.** -/
theorem unique (hF : LipschitzWith K F) (hφ : IsGlobalFlow F φ) (hψ : IsGlobalFlow F ψ) :
    φ = ψ := by
  funext t x
  have := curve_unique hF (hφ.hasDerivAt x) (hψ.hasDerivAt x) (t₀ := 0)
    (by rw [hφ.zero, hψ.zero])
  exact congrFun this t

/-- **The flow law** `φ (s + t) x = φ s (φ t x)`. -/
theorem add (hF : LipschitzWith K F) (hφ : IsGlobalFlow F φ) (s t : ℝ) (x : X) :
    φ (s + t) x = φ s (φ t x) := by
  have h1 : ∀ r, HasDerivAt (fun r => φ (r + t) x) (F (φ (r + t) x)) r := fun r => by
    simpa using (hφ.hasDerivAt x (r + t)).comp_add_const r t
  have := curve_unique hF h1 (hφ.hasDerivAt (φ t x)) (t₀ := 0) (by simp [hφ.zero])
  exact congrFun this s

/-- `φ (-t)` is a left inverse of `φ t`. -/
theorem leftInverse (hF : LipschitzWith K F) (hφ : IsGlobalFlow F φ) (t : ℝ) :
    Function.LeftInverse (φ (-t)) (φ t) := fun x => by
  rw [← hφ.add hF, neg_add_cancel, hφ.zero]

/-- `φ t` is a bijection. -/
theorem bijective (hF : LipschitzWith K F) (hφ : IsGlobalFlow F φ) (t : ℝ) :
    Function.Bijective (φ t) := by
  refine ⟨(hφ.leftInverse hF t).injective, fun y => ⟨φ (-t) y, ?_⟩⟩
  simpa using hφ.leftInverse hF (-t) y

/-- **Speed bound**: `dist (φ t x) (φ s x) ≤ C |t - s|`. -/
theorem dist_time_le (hC : ∀ p, ‖F p‖ ≤ C) (hφ : IsGlobalFlow F φ) (x : X) (s t : ℝ) :
    dist (φ t x) (φ s x) ≤ C * |t - s| := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun r => φ r x) (f' := fun r => F (φ r x)) (C := C) (a := min s t) (b := max s t)
    (fun r _ => (hφ.hasDerivAt x r).hasDerivWithinAt) (fun r _ => hC _) (max s t)
    (right_mem_Icc.2 min_le_max)
  rw [dist_eq_norm]
  rcases le_total s t with hst | hst
  · simpa [max_eq_right hst, min_eq_left hst, abs_of_nonneg (sub_nonneg.2 hst)] using h
  · rw [← norm_neg, neg_sub]
    simpa [max_eq_left hst, min_eq_right hst, abs_of_nonpos (sub_nonpos.2 hst), neg_sub] using h

/-- Forward Grönwall: `dist (φ t x) (φ t y) ≤ dist x y · exp (K t)` for `t ≥ 0`. -/
theorem dist_le_of_nonneg (hF : LipschitzWith K F) (hφ : IsGlobalFlow F φ) (x y : X) {t : ℝ}
    (ht : 0 ≤ t) : dist (φ t x) (φ t y) ≤ dist x y * exp (K * t) := by
  have h := dist_le_of_trajectories_ODE (v := fun _ => F) (K := K) (a := 0) (b := t)
    (f := fun r => φ r x) (g := fun r => φ r y) (δ := dist x y) (fun _ => hF)
    (HasDerivAt.continuousOn fun r _ => hφ.hasDerivAt x r)
    (fun r _ => (hφ.hasDerivAt x r).hasDerivWithinAt)
    (HasDerivAt.continuousOn fun r _ => hφ.hasDerivAt y r)
    (fun r _ => (hφ.hasDerivAt y r).hasDerivWithinAt) (by simp [hφ.zero]) t ⟨ht, le_rfl⟩
  simpa using h

/-- The time-reversed flow `φ (-t)` is a global flow of `-F`. -/
theorem neg (hφ : IsGlobalFlow F φ) : IsGlobalFlow (-F) fun t => φ (-t) where
  zero x := by simp [hφ.zero]
  hasDerivAt x t := by
    have := (hφ.hasDerivAt x (-t)).scomp t (hasDerivAt_neg t)
    simpa [Function.comp_def] using this

/-- **Grönwall, both directions**: `dist (φ t x) (φ t y) ≤ exp (K |t|) · dist x y`. -/
theorem dist_le (hF : LipschitzWith K F) (hφ : IsGlobalFlow F φ) (x y : X) (t : ℝ) :
    dist (φ t x) (φ t y) ≤ exp (K * |t|) * dist x y := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, mul_comm]; exact hφ.dist_le_of_nonneg hF x y ht
  · have h := hφ.neg.dist_le_of_nonneg (K := K) (by simpa using hF.neg) x y (neg_nonneg.2 ht)
    rw [abs_of_nonpos ht, mul_comm]; simpa using h

/-- `φ t` is Lipschitz with constant `expK K t = exp (K |t|)`. -/
theorem lipschitzWith (hF : LipschitzWith K F) (hφ : IsGlobalFlow F φ) (t : ℝ) :
    LipschitzWith (expK K t) (φ t) :=
  LipschitzWith.of_dist_le_mul fun x y => hφ.dist_le hF x y t

/-- **Joint continuity** of `(t, x) ↦ φ t x`. -/
theorem continuous_uncurry (hF : LipschitzWith K F) (hC : ∀ p, ‖F p‖ ≤ C)
    (hφ : IsGlobalFlow F φ) : Continuous fun p : ℝ × X => φ p.1 p.2 := by
  rw [Metric.continuous_iff]
  rintro ⟨t, x⟩ ε hε
  set A := exp (K * (|t| + 1))
  have hA : 0 < A := exp_pos _
  refine ⟨min 1 (ε / (2 * (A + C + 1))), by positivity, ?_⟩
  rintro ⟨s, y⟩ h
  have hd := lt_min_iff.1 h
  have hs : dist s t < min 1 (ε / (2 * (A + C + 1))) := lt_of_le_of_lt (le_max_left _ _) h
  have hy : dist y x < min 1 (ε / (2 * (A + C + 1))) := lt_of_le_of_lt (le_max_right _ _) h
  have hs1 : |s| ≤ |t| + 1 := by
    have := (lt_min_iff.1 hs).1; rw [Real.dist_eq] at this
    have := abs_sub_abs_le_abs_sub s t; linarith
  have h1 : dist (φ s y) (φ s x) ≤ A * dist y x := by
    refine (hφ.dist_le hF y x s).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_left hs1 K.2)
  have h2 : dist (φ s x) (φ t x) ≤ C * dist s t := by
    rw [Real.dist_eq]; exact hφ.dist_time_le hC x t s
  have e2 : (A + C + 1) * (ε / (2 * (A + C + 1))) = ε / 2 := by field_simp
  calc dist (φ s y) (φ t x) ≤ dist (φ s y) (φ s x) + dist (φ s x) (φ t x) := dist_triangle _ _ _
    _ ≤ A * dist y x + C * dist s t := add_le_add h1 h2
    _ ≤ (A + C + 1) * (ε / (2 * (A + C + 1))) := by
        set δ := ε / (2 * (A + C + 1))
        have hδ : 0 ≤ δ := by positivity
        have a1 : A * dist y x ≤ A * δ :=
          mul_le_mul_of_nonneg_left (lt_min_iff.1 hy).2.le hA.le
        have a2 : (C : ℝ) * dist s t ≤ C * δ :=
          mul_le_mul_of_nonneg_left (lt_min_iff.1 hs).2.le C.2
        nlinarith
    _ < ε := by rw [e2]; linarith

/-- **Joint measurability** of the flow. -/
theorem measurable_uncurry [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (hF : LipschitzWith K F) (hC : ∀ p, ‖F p‖ ≤ C) (hφ : IsGlobalFlow F φ) :
    Measurable fun p : ℝ × X => φ p.1 p.2 :=
  (hφ.continuous_uncurry hF hC).measurable

end IsGlobalFlow

/-! ## Existence -/

variable [CompleteSpace X]

omit [NormedSpace ℝ X] [CompleteSpace X] in
/-- Picard–Lindelöf on `[-n, n]` from `x`, for the bounded Lipschitz field. -/
theorem isPicardLindelof_Icc (hF : LipschitzWith K F) (hC : ∀ p, ‖F p‖ ≤ C) (x : X) (n : ℕ) :
    IsPicardLindelof (fun _ => F) (tmin := -(n : ℝ)) (tmax := n)
      ⟨0, by simp, by simp⟩ x ⟨C * n, by positivity⟩ 0 C K where
  lipschitzOnWith _ _ := hF.lipschitzOnWith
  continuousOn _ _ := continuousOn_const
  norm_le _ _ p _ := hC p
  mul_max_le := by simp; exact le_rfl

/-- The Picard–Lindelöf curve on `[-n, n]`. -/
def plCurve (hF : LipschitzWith K F) (hC : ∀ p, ‖F p‖ ≤ C) (x : X) (n : ℕ) : ℝ → X :=
  Classical.choose (IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀ (isPicardLindelof_Icc hF hC x n))

lemma plCurve_zero (hF : LipschitzWith K F) (hC : ∀ p, ‖F p‖ ≤ C) (x : X) (n : ℕ) :
    plCurve hF hC x n 0 = x :=
  (Classical.choose_spec
    (IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀ (isPicardLindelof_Icc hF hC x n))).1

lemma plCurve_hasDerivAt (hF : LipschitzWith K F) (hC : ∀ p, ‖F p‖ ≤ C) (x : X) (n : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (-(n : ℝ)) n) :
    HasDerivAt (plCurve hF hC x n) (F (plCurve hF hC x n t)) t :=
  ((Classical.choose_spec (IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    (isPicardLindelof_Icc hF hC x n))).2 t (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

lemma plCurve_eq (hF : LipschitzWith K F) (hC : ∀ p, ‖F p‖ ≤ C) (x : X) {n m : ℕ} (hnm : n ≤ m)
    {t : ℝ} (ht : t ∈ Ioo (-(n : ℝ)) n) : plCurve hF hC x n t = plCurve hF hC x m t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at ht
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have h0 : (0 : ℝ) ∈ Ioo (-(n : ℝ)) n := ⟨by simp [hn], by simp [hn]⟩
  refine ODE_solution_unique_of_mem_Ioo (v := fun _ => F) (s := fun _ => univ) (K := K)
    (fun _ _ => hF.lipschitzOnWith) h0 (fun r hr => ⟨plCurve_hasDerivAt hF hC x n hr, trivial⟩)
    (fun r hr => ⟨plCurve_hasDerivAt hF hC x m ⟨by linarith [hr.1], by linarith [hr.2]⟩, trivial⟩)
    (by rw [plCurve_zero, plCurve_zero]) ht

/-- **The global flow**: `φ t x` is the Picard–Lindelöf curve on `[-N, N]`, `N = ⌈|t|⌉₊ + 1`. -/
def flow (hF : LipschitzWith K F) (hC : ∀ p, ‖F p‖ ≤ C) (t : ℝ) (x : X) : X :=
  plCurve hF hC x (⌈|t|⌉₊ + 1) t

lemma mem_Ioo_ceil (t : ℝ) : t ∈ Ioo (-((⌈|t|⌉₊ + 1 : ℕ) : ℝ)) (⌈|t|⌉₊ + 1 : ℕ) := by
  have := Nat.le_ceil |t|; push_cast
  constructor <;> [linarith [neg_abs_le t]; linarith [le_abs_self t]]

/-- **Existence of the global flow** (RULING_UNITFAM step 2). -/
theorem isGlobalFlow_flow (hF : LipschitzWith K F) (hC : ∀ p, ‖F p‖ ≤ C) :
    IsGlobalFlow F (flow hF hC) where
  zero x := by simp [flow, plCurve_zero]
  hasDerivAt x t := by
    set N := ⌈|t|⌉₊ + 1
    have ht := mem_Ioo_ceil t
    have hev : (fun s => flow hF hC s x) =ᶠ[𝓝 t] plCurve hF hC x N := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      rcases le_total N (⌈|s|⌉₊ + 1) with h | h
      · exact (plCurve_eq hF hC x h hs).symm
      · exact plCurve_eq hF hC x h (mem_Ioo_ceil s)
    have := plCurve_hasDerivAt hF hC x N ht
    rw [show flow hF hC t x = plCurve hF hC x N t from rfl]
    exact this.congr_of_eventuallyEq hev

theorem exists_isGlobalFlow (hF : LipschitzWith K F) (hC : ∀ p, ‖F p‖ ≤ C) :
    ∃ φ : ℝ → X → X, IsGlobalFlow F φ :=
  ⟨_, isGlobalFlow_flow hF hC⟩

/-! ## Lipschitz images in finite dimension (RULING_UNITFAM step 4, first half) -/

section Image

open MeasureTheory
open scoped ENNReal

variable (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- The constant of the Lipschitz image bound: `(‖e‖ ‖e⁻¹‖) ^ d` for the linear equivalence
`e : Y ≃L (Fin d → ℝ)`, `d = finrank Y` (through which `μH[d] = volume`). -/
def imageConst : ℝ≥0 :=
  (‖(ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := Y) (F := Fin (Module.finrank ℝ Y) → ℝ)
      (by simp) : Y →L[ℝ] (Fin (Module.finrank ℝ Y) → ℝ))‖₊ *
    ‖((ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := Y) (F := Fin (Module.finrank ℝ Y) → ℝ)
      (by simp)).symm : (Fin (Module.finrank ℝ Y) → ℝ) →L[ℝ] Y)‖₊) ^ Module.finrank ℝ Y

/-- **A `L`-Lipschitz map enlarges any add-Haar measure by at most `imageConst · L ^ d`**
(`LipschitzWith.hausdorffMeasure_image_le` and `hausdorffMeasure_pi_real` through a linear
equivalence with `Fin d → ℝ`; the Haar scalar cancels). -/
theorem measure_image_le (μ : Measure Y) [μ.IsAddHaarMeasure] {L : ℝ≥0} {f : Y → Y}
    (hf : LipschitzWith L f) (s : Set Y) :
    μ (f '' s) ≤ (imageConst Y : ℝ≥0∞) * (L : ℝ≥0∞) ^ Module.finrank ℝ Y * μ s := by
  set d := Module.finrank ℝ Y
  set e := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := Y) (F := Fin d → ℝ) (by simp [d])
  set eM := e.toHomeomorph.toMeasurableEquiv
  set μ' := μ.map eM
  have hμ' : μ' = μ.map e := rfl
  have : μ'.IsAddHaarMeasure := by rw [hμ']; exact e.isAddHaarMeasure_map μ
  have hsmul := Measure.isAddLeftInvariant_eq_smul μ' (volume : Measure (Fin d → ℝ))
  set E1 : Y →L[ℝ] (Fin d → ℝ) := (e : Y →L[ℝ] (Fin d → ℝ))
  set E2 : (Fin d → ℝ) →L[ℝ] Y := (e.symm : (Fin d → ℝ) →L[ℝ] Y)
  have l1 := E1.lipschitzWith
  have l2 := E2.lipschitzWith
  have hg := l1.comp (hf.comp l2)
  set g : (Fin d → ℝ) → (Fin d → ℝ) := ⇑E1 ∘ f ∘ ⇑E2
  have himg : eM '' (f '' s) = g '' (eM '' s) := by
    ext y; simp [g, eM, E1, E2, Set.mem_image]
  have hpre : ∀ A : Set Y, eM ⁻¹' (eM '' A) = A := fun A => eM.preimage_image A
  have key : ∀ A : Set Y, μ A = μ' (eM '' A) := fun A => by
    rw [MeasurableEquiv.map_apply, hpre]
  have hH : ∀ B, μ' B = Measure.addHaarScalarFactor μ' volume * μH[(Fintype.card (Fin d) : ℝ)] B :=
    fun B => by
      rw [hausdorffMeasure_pi_real]; conv_lhs => rw [hsmul]
      rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [key, key s, himg, hH, hH]
  have h1 := hg.hausdorffMeasure_image_le (d := (Fintype.card (Fin d) : ℝ)) (by positivity)
    (eM '' s)
  rw [Fintype.card_fin, ENNReal.rpow_natCast] at h1
  simp only [Fintype.card_fin] at *
  calc _ ≤ (Measure.addHaarScalarFactor μ' volume : ℝ≥0∞) *
        ((↑(‖E1‖₊ * (L * ‖E2‖₊)) : ℝ≥0∞) ^ d *
          μH[(d : ℝ)] (eM '' s)) := by gcongr
    _ = _ := by
      simp only [imageConst, ENNReal.coe_pow, ENNReal.coe_mul, mul_pow]
      change _ = ((‖E1‖₊ : ℝ≥0∞) ^ d * (‖E2‖₊ : ℝ≥0∞) ^ d) * _ * _
      ring

end Image

/-! ## The launch-time density of a flow on `E × E` (RULING_UNITFAM step 4) -/

section Density

open MeasureTheory
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : E × E → E × E} {φ : ℝ → E × E → E × E} {K : ℝ≥0}

/-- **Density bound without Liouville** (RULING_UNITFAM step 4): launches `ν = vol|_B` on an
invariant set `B` whose velocities are bounded by `r`; the position at time `t` has density at
most `imageConst · exp (K |t|) ^ d · vol (closedBall 0 r)` (`d = finrank (E × E)`), for any add-Haar
`μ` on `E`. -/
theorem map_fst_flow_le (μ : Measure E) [μ.IsAddHaarMeasure] [SFinite μ]
    (hF : LipschitzWith K F) (hφ : IsGlobalFlow F φ) {B : Set (E × E)}
    (hinv : ∀ t, MapsTo (φ t) B B) {r : ℝ} (hBr : ∀ p ∈ B, ‖p.2‖ ≤ r) (t : ℝ) :
    ((μ.prod μ).restrict B).map (fun p => (φ t p).1) ≤
      ((imageConst (E × E) : ℝ≥0∞) * (expK K t : ℝ≥0∞) ^ Module.finrank ℝ (E × E) *
        μ (Metric.closedBall 0 r)) • μ := by
  have hmeas : Measurable fun p : E × E => (φ t p).1 :=
    measurable_fst.comp (hφ.lipschitzWith hF t).continuous.measurable
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.map_apply hmeas hA, Measure.restrict_apply (hmeas hA), smul_apply,
    smul_eq_mul]
  set S := B ∩ Prod.fst ⁻¹' A
  have hsub : (fun p : E × E => (φ t p).1) ⁻¹' A ∩ B ⊆ φ (-t) '' S := by
    rintro p ⟨hpA, hpB⟩
    exact ⟨φ t p, ⟨hinv t hpB, hpA⟩, hφ.leftInverse hF t p⟩
  have hS : S ⊆ A ×ˢ Metric.closedBall 0 r := fun p hp =>
    ⟨hp.2, by simpa using hBr p hp.1⟩
  calc (μ.prod μ) ((fun p : E × E => (φ t p).1) ⁻¹' A ∩ B)
      ≤ (μ.prod μ) (φ (-t) '' S) := measure_mono hsub
    _ ≤ (imageConst (E × E) : ℝ≥0∞) * (expK K (-t) : ℝ≥0∞) ^ Module.finrank ℝ (E × E) *
          (μ.prod μ) S := measure_image_le (E × E) (μ.prod μ) (hφ.lipschitzWith hF (-t)) S
    _ ≤ (imageConst (E × E) : ℝ≥0∞) * (expK K t : ℝ≥0∞) ^ Module.finrank ℝ (E × E) *
          (μ A * μ (Metric.closedBall 0 r)) := by
        rw [expK_neg]; gcongr
        exact (measure_mono hS).trans_eq (Measure.prod_prod _ _)
    _ = _ := by ring

end Density

end MathlibExt.Analysis.Scattering.UnitFamFlow3D
