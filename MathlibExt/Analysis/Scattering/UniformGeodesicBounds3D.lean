/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Class-uniform geodesic bounds and a quantitative exponential chart (rungs U1, U2)

For a metric `g` with derivative field `Dg` whose bounds on a set `K` are the CLASS CONSTANTS
`c₀` (coercivity), `M` (sup of `Dg`), `Lg` (Lipschitz constant of `g`) and `L` (Lipschitz constant
of `Dg`, i.e. the `D²G` bound), every geodesic phase curve launched at `z` with `‖w‖ ≤ ρ` obeys
bounds whose constants are functions of `(c₀, M, Lg, L)` only, never of `g`.

## Main definitions

* `GeodesicClassBounds g Dg R K c₀ M Lg L`: the class bounds on `K ⊆ closedBall 0 R`.
* `IsGeodesicPhaseCurve g Dg p q`: `p 0 = q` and `p' = (v, Γ(x, v))` on `[0, 1]`.
* `sprayConst`, `sprayLip`, `remLip`, `remCoef`, `uRadius`: explicit constants.

## Main results

* `confine` (U1a): the curve stays in `closedBall z (8ρ) × closedBall 0 (8ρ)` on `[0, 1]`
  (barrier argument, `image_norm_le_of_norm_deriv_right_lt_deriv_boundary`).
* `rem_lip` (U1b): for two such curves,
  `‖(p 1).1 - (q 1).1 - (w - w')‖ ≤ remLip c₀ M Lg L ρ * ‖w - w'‖` (Grönwall on the difference
  minus the free flow), and `remLip ρ ≤ remCoef * ρ` for `ρ ≤ 1/8`.
* `exp_chart` (U2): with `ρ₀ = uRadius c₀ M Lg L`, `w ↦ (φ w 1).1` approximates `id` with constant
  `1/2` on `closedBall 0 ρ₀` (`ApproximatesLinearOn`), is injective there, its image contains
  `closedBall z (ρ₀/2)`, it has an inverse there, and
  `‖w - (exp_z w - z)‖ ≤ 4 remCoef ‖exp_z w - z‖²` (the quadratic bound of `CoVAt`).
* `uniform_exp_chart`: the same with the quantifiers in the order the loop needs: `ρ₀` and the
  constants are chosen BEFORE the metric.

No `D²` bound of the exponential map is used: the quadratic remainder comes from the Lipschitz
bound of `exp_z - z - id` (planner ruling, `br-nl/u12/ORDERS.md`).

No mathematical novelty is claimed: standard ODE comparison and the quantitative inverse function
theorem (Mathlib's `ApproximatesLinearOn`), as in P. Hartman, *Ordinary Differential Equations*,
Ch. V, and P. Stefanov, G. Uhlmann, A. Vasy, Ann. of Math. 194 (2021), arXiv:1702.03638.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open scoped NNReal
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D

namespace MathlibExt.Analysis.Scattering.UniformGeodesicBounds3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The class bounds on `K`: coercivity `c₀`, `|Dg| ≤ M`, `g` is `Lg`-Lipschitz and `Dg` is
`L`-Lipschitz (the `D²G` bound). `Dg` is the derivative of `g` on `closedBall 0 R ⊇ K`. -/
structure GeodesicClassBounds (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ)
    (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (R : ℝ) (K : Set E3) (c₀ M Lg L : ℝ) : Prop where
  R_pos : 0 < R
  hasFDeriv : ∀ x ∈ closedBall (0 : E3) R, ∀ a b : E3,
    HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (closedBall 0 R) x
  K_sub : K ⊆ closedBall (0 : E3) R
  c₀_pos : 0 < c₀
  M_nonneg : 0 ≤ M
  Lg_nonneg : 0 ≤ Lg
  L_nonneg : 0 ≤ L
  coercive : ∀ x ∈ K, ∀ w : E3, c₀ * ‖w‖ ^ 2 ≤ g x w w
  lip_g : ∀ x ∈ K, ∀ y ∈ K, ‖g x - g y‖ ≤ Lg * ‖x - y‖
  bound_Dg : ∀ x ∈ K, ∀ u v w : E3, |Dg x u v w| ≤ M * ‖u‖ * ‖v‖ * ‖w‖
  lip_Dg : ∀ x ∈ K, ∀ y ∈ K, ∀ u v w : E3,
    |Dg x u v w - Dg y u v w| ≤ L * ‖x - y‖ * ‖u‖ * ‖v‖ * ‖w‖

/-- A geodesic phase curve on `[0, 1]` launched at `q`. -/
def IsGeodesicPhaseCurve (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (p : ℝ → E3 × E3) (q : E3 × E3) : Prop :=
  p 0 = q ∧ ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt p (geodesicField g Dg (p t)) (Icc 0 1) t

/-- `‖Γ(x, v)‖ ≤ sprayConst c₀ M * ‖v‖²`. -/
def sprayConst (c₀ M : ℝ) : ℝ := 3 / 2 * M / c₀

/-- Lipschitz constant of the Christoffel acceleration on `K × closedBall 0 V`
(`dist_christoffel_le`). -/
def sprayLip (c₀ M Lg L V : ℝ) : ℝ :=
  ((3 / 2 * L * V ^ 2 + 3 * M * V) + Lg * ((3 / 2) * M * V ^ 2 / c₀)) / c₀

/-- Lipschitz constant of `w ↦ exp_z w - z - w` on `closedBall 0 ρ`. -/
def remLip (c₀ M Lg L ρ : ℝ) : ℝ :=
  sprayLip c₀ M Lg L (8 * ρ) * Real.exp (1 + sprayLip c₀ M Lg L (8 * ρ))

/-- `sprayLip c₀ M Lg L (8 ρ) ≤ sprayCoef * ρ` for `ρ ≤ 1/8`. -/
def sprayCoef (c₀ M Lg L : ℝ) : ℝ :=
  8 * ((3 / 2 * L + 3 * M) + Lg * ((3 / 2) * M / c₀)) / c₀

/-- `remLip c₀ M Lg L ρ ≤ remCoef * ρ` for `ρ ≤ 1/8`. -/
def remCoef (c₀ M Lg L : ℝ) : ℝ :=
  sprayCoef c₀ M Lg L * Real.exp (1 + sprayCoef c₀ M Lg L)

/-- The uniform chart radius: a function of the class constants only. -/
def uRadius (c₀ M Lg L : ℝ) : ℝ :=
  min (1 / 8) (min (1 / (8 * sprayConst c₀ M + 1)) (1 / (2 * remCoef c₀ M Lg L + 1)))

section Constants

variable {c₀ M Lg L : ℝ}

lemma sprayConst_nonneg (hc₀ : 0 < c₀) (hM : 0 ≤ M) : 0 ≤ sprayConst c₀ M := by
  unfold sprayConst; positivity

lemma sprayLip_nonneg (hc₀ : 0 < c₀) (hM : 0 ≤ M) (hLg : 0 ≤ Lg) (hL : 0 ≤ L) {V : ℝ}
    (hV : 0 ≤ V) : 0 ≤ sprayLip c₀ M Lg L V := by
  unfold sprayLip; positivity

lemma sprayCoef_nonneg (hc₀ : 0 < c₀) (hM : 0 ≤ M) (hLg : 0 ≤ Lg) (hL : 0 ≤ L) :
    0 ≤ sprayCoef c₀ M Lg L := by
  unfold sprayCoef; positivity

lemma remCoef_nonneg (hc₀ : 0 < c₀) (hM : 0 ≤ M) (hLg : 0 ≤ Lg) (hL : 0 ≤ L) :
    0 ≤ remCoef c₀ M Lg L := by
  unfold remCoef; have := sprayCoef_nonneg hc₀ hM hLg hL; positivity

lemma sprayLip_le (hc₀ : 0 < c₀) (hM : 0 ≤ M) (hLg : 0 ≤ Lg) (hL : 0 ≤ L) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 8) : sprayLip c₀ M Lg L (8 * ρ) ≤ sprayCoef c₀ M Lg L * ρ := by
  unfold sprayLip sprayCoef
  have hV : (8 * ρ) ^ 2 ≤ 8 * ρ := by nlinarith
  have h1 : 3 / 2 * L * (8 * ρ) ^ 2 ≤ 3 / 2 * L * (8 * ρ) := by gcongr
  have h2 : (3 / 2) * M * (8 * ρ) ^ 2 / c₀ ≤ (3 / 2) * M * (8 * ρ) / c₀ := by gcongr
  have h3 : Lg * ((3 / 2) * M * (8 * ρ) ^ 2 / c₀) ≤ Lg * ((3 / 2) * M * (8 * ρ) / c₀) := by
    gcongr
  have h4 : Lg * ((3 / 2) * M * (8 * ρ) / c₀) = 8 * ρ * (Lg * ((3 / 2) * M / c₀)) := by
    field_simp
  have hnum : (3 / 2 * L * (8 * ρ) ^ 2 + 3 * M * (8 * ρ)) +
      Lg * ((3 / 2) * M * (8 * ρ) ^ 2 / c₀) ≤
      8 * ((3 / 2 * L + 3 * M) + Lg * ((3 / 2) * M / c₀)) * ρ := by nlinarith
  calc _ ≤ (8 * ((3 / 2 * L + 3 * M) + Lg * ((3 / 2) * M / c₀)) * ρ) / c₀ :=
        div_le_div_of_nonneg_right hnum hc₀.le
    _ = _ := by ring

lemma remLip_le (hc₀ : 0 < c₀) (hM : 0 ≤ M) (hLg : 0 ≤ Lg) (hL : 0 ≤ L) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 8) : remLip c₀ M Lg L ρ ≤ remCoef c₀ M Lg L * ρ := by
  unfold remLip remCoef
  have hs := sprayLip_le hc₀ hM hLg hL hρ0 hρ
  have hs0 := sprayLip_nonneg hc₀ hM hLg hL (V := 8 * ρ) (by positivity)
  have hc := sprayCoef_nonneg hc₀ hM hLg hL
  have hs1 : sprayLip c₀ M Lg L (8 * ρ) ≤ sprayCoef c₀ M Lg L := by nlinarith
  have he : Real.exp (1 + sprayLip c₀ M Lg L (8 * ρ)) ≤ Real.exp (1 + sprayCoef c₀ M Lg L) :=
    Real.exp_le_exp.2 (by linarith)
  calc sprayLip c₀ M Lg L (8 * ρ) * Real.exp (1 + sprayLip c₀ M Lg L (8 * ρ))
      ≤ (sprayCoef c₀ M Lg L * ρ) * Real.exp (1 + sprayCoef c₀ M Lg L) :=
        mul_le_mul hs he (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

lemma uRadius_pos (hc₀ : 0 < c₀) (hM : 0 ≤ M) (hLg : 0 ≤ Lg) (hL : 0 ≤ L) :
    0 < uRadius c₀ M Lg L := by
  have h1 := sprayConst_nonneg hc₀ hM
  have h2 := remCoef_nonneg hc₀ hM hLg hL
  unfold uRadius
  refine lt_min (by norm_num) (lt_min ?_ ?_) <;> positivity

lemma uRadius_le_eighth : uRadius c₀ M Lg L ≤ 1 / 8 := min_le_left _ _

/-- Below `uRadius`, the confinement condition `8 m ρ ≤ 1` holds. -/
lemma sprayConst_mul_le (hc₀ : 0 < c₀) (hM : 0 ≤ M) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ uRadius c₀ M Lg L) : 8 * sprayConst c₀ M * ρ ≤ 1 := by
  have hm := sprayConst_nonneg hc₀ hM
  have h : ρ ≤ 1 / (8 * sprayConst c₀ M + 1) :=
    hρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  rw [le_div_iff₀ (by positivity)] at h
  nlinarith

/-- Below `uRadius`, the remainder constant is at most `1/2`. -/
lemma remLip_le_half (hc₀ : 0 < c₀) (hM : 0 ≤ M) (hLg : 0 ≤ Lg) (hL : 0 ≤ L) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ uRadius c₀ M Lg L) : remLip c₀ M Lg L ρ ≤ 1 / 2 := by
  have hr := remCoef_nonneg hc₀ hM hLg hL
  have h1 := remLip_le hc₀ hM hLg hL hρ0 (hρ.trans uRadius_le_eighth)
  have h : ρ ≤ 1 / (2 * remCoef c₀ M Lg L + 1) :=
    hρ.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at h
  nlinarith

end Constants

section Flow

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {R : ℝ} {K : Set E3}
  {c₀ M Lg L : ℝ}

lemma exp_two_lt_eight : Real.exp 2 < 8 := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith

/-- The quadratic spray bound on `K`. -/
lemma norm_christoffel_le_class (hB : GeodesicClassBounds g Dg R K c₀ M Lg L) {x : E3}
    (hx : x ∈ K) (v : E3) : ‖christoffel g Dg x v‖ ≤ sprayConst c₀ M * ‖v‖ ^ 2 := by
  have h := norm_christoffel_le hB.R_pos hB.hasFDeriv hB.c₀_pos hB.M_nonneg hB.bound_Dg
    (hB.K_sub hx) hx (hB.coercive x hx) v
  calc _ ≤ (3 / 2) * M * ‖v‖ ^ 2 / c₀ := h
    _ = _ := by unfold sprayConst; ring

/-- Right derivatives on `[0, 1)` from derivatives within `[0, 1]`. -/
lemma hasDerivWithinAt_Ici {f : ℝ → E3 × E3} {f' : E3 × E3} {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (h : HasDerivWithinAt f f' (Icc 0 1) x) : HasDerivWithinAt f f' (Ici x) x :=
  h.mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE hx.2)
    (Icc_subset_Icc_left hx.1))

lemma IsGeodesicPhaseCurve.continuousOn {p : ℝ → E3 × E3} {q : E3 × E3}
    (hp : IsGeodesicPhaseCurve g Dg p q) : ContinuousOn p (Icc 0 1) :=
  fun t ht => (hp.2 t ht).continuousWithinAt

/-- **U1a, confinement.** A geodesic phase curve launched at `(z, w)`, `‖w‖ ≤ ρ`, with
`8 m ρ ≤ 1` and `closedBall z (8ρ) ⊆ K`, stays in `closedBall z (8ρ) × closedBall 0 (8ρ)` on
`[0, 1]`. Barrier `ρ e^{2t}` for `(x - z, v)` in the max norm. -/
theorem confine (hB : GeodesicClassBounds g Dg R K c₀ M Lg L) {z w : E3} {ρ : ℝ} (hρ : 0 < ρ)
    (hρm : 8 * sprayConst c₀ M * ρ ≤ 1) (hK : closedBall z (8 * ρ) ⊆ K) (hw : ‖w‖ ≤ ρ)
    {p : ℝ → E3 × E3} (hp : IsGeodesicPhaseCurve g Dg p (z, w)) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖(p t).1 - z‖ ≤ 8 * ρ ∧ ‖(p t).2‖ ≤ 8 * ρ := by
  have hm := sprayConst_nonneg hB.c₀_pos hB.M_nonneg
  have hBnd : ∀ t ∈ Icc (0 : ℝ) 1, ρ * Real.exp (2 * t) ≤ 8 * ρ := fun t ht => by
    have : Real.exp (2 * t) ≤ Real.exp 2 := Real.exp_le_exp.2 (by linarith [ht.2])
    nlinarith [exp_two_lt_eight]
  have key : ∀ ⦃t⦄, t ∈ Icc (0 : ℝ) 1 → ‖p t - (z, 0)‖ ≤ ρ * Real.exp (2 * t) := by
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary
      (f := fun t => p t - (z, 0)) (f' := fun t => geodesicField g Dg (p t))
      (B' := fun t => 2 * (ρ * Real.exp (2 * t)))
      (hp.continuousOn.sub continuousOn_const)
      (fun x hx => hasDerivWithinAt_Ici hx
        ((hp.2 x (Ico_subset_Icc_self hx)).sub_const (z, 0))) ?_ ?_ ?_
    · rw [hp.1]; simp [Prod.norm_def, hw]
    · intro x
      have h := (((hasDerivAt_id x).const_mul (2 : ℝ)).exp).const_mul ρ
      simp only [id_eq, mul_one] at h
      convert h using 1
      ring
    · intro x hx hnorm
      have hx' := Ico_subset_Icc_self hx
      have hpos : 0 < ρ * Real.exp (2 * x) := by positivity
      set b := ρ * Real.exp (2 * x)
      have h12 : ‖(p x).1 - z‖ ≤ b ∧ ‖(p x).2‖ ≤ b := by
        have h := hnorm.le
        simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_zero] at h
        exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
      have hxK : (p x).1 ∈ K := hK (by
        rw [mem_closedBall, dist_eq_norm]; exact h12.1.trans (hBnd x hx'))
      have hΓ := norm_christoffel_le_class hB hxK (p x).2
      have hb8 := hBnd x hx'
      have hΓb : ‖christoffel g Dg (p x).1 (p x).2‖ ≤ b := by
        have h2 : ‖(p x).2‖ ^ 2 ≤ b * b := by
          have := norm_nonneg (p x).2; nlinarith [h12.2]
        have h3 : sprayConst c₀ M * b ≤ 1 := by nlinarith
        calc _ ≤ sprayConst c₀ M * ‖(p x).2‖ ^ 2 := hΓ
          _ ≤ sprayConst c₀ M * (b * b) := by gcongr
          _ = (sprayConst c₀ M * b) * b := by ring
          _ ≤ 1 * b := by gcongr
          _ = b := one_mul b
      simp only [geodesicField, Prod.norm_def]
      exact lt_of_le_of_lt (max_le h12.2 hΓb) (by linarith)
  intro t ht
  have h := (key ht).trans (hBnd t ht)
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_zero] at h
  exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

/-- The rest curve `t ↦ (z, 0)` is a geodesic phase curve for `z ∈ K`. -/
lemma isGeodesicPhaseCurve_rest (hB : GeodesicClassBounds g Dg R K c₀ M Lg L) {z : E3}
    (hz : z ∈ K) : IsGeodesicPhaseCurve g Dg (fun _ => (z, (0 : E3))) (z, 0) := by
  refine ⟨rfl, fun t _ => ?_⟩
  have h0 : christoffel g Dg z 0 = 0 := by
    have := norm_christoffel_le_class hB hz 0
    simpa using this
  have : geodesicField g Dg (z, (0 : E3)) = 0 := by simp [geodesicField, h0]
  rw [this]
  exact hasDerivWithinAt_const t _ _

/-- **U1b, remainder Lipschitz bound.** Two geodesic phase curves from `(z, w)` and `(z, w')`,
`‖w‖, ‖w'‖ ≤ ρ`: `‖(p 1).1 - (q 1).1 - (w - w')‖ ≤ remLip c₀ M Lg L ρ * ‖w - w'‖`. Grönwall
for `e t = p t - q t - (t (w - w'), w - w')`. -/
theorem rem_lip (hB : GeodesicClassBounds g Dg R K c₀ M Lg L) {z w w' : E3} {ρ : ℝ}
    (hρ : 0 < ρ) (hρm : 8 * sprayConst c₀ M * ρ ≤ 1) (hK : closedBall z (8 * ρ) ⊆ K)
    (hw : ‖w‖ ≤ ρ) (hw' : ‖w'‖ ≤ ρ) {p q : ℝ → E3 × E3}
    (hp : IsGeodesicPhaseCurve g Dg p (z, w)) (hq : IsGeodesicPhaseCurve g Dg q (z, w')) :
    ‖(p 1).1 - (q 1).1 - (w - w')‖ ≤ remLip c₀ M Lg L ρ * ‖w - w'‖ := by
  set δ := w - w' with hδ
  set Λ := sprayLip c₀ M Lg L (8 * ρ) with hΛ
  have hΛ0 : 0 ≤ Λ := sprayLip_nonneg hB.c₀_pos hB.M_nonneg hB.Lg_nonneg hB.L_nonneg
    (by positivity)
  have hcp := confine hB hρ hρm hK hw hp
  have hcq := confine hB hρ hρm hK hw' hq
  have hmem : ∀ {r : ℝ → E3 × E3}, (∀ t ∈ Icc (0 : ℝ) 1, ‖(r t).1 - z‖ ≤ 8 * ρ ∧
      ‖(r t).2‖ ≤ 8 * ρ) → ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ K ×ˢ closedBall (0 : E3) (8 * ρ) :=
    fun h t ht => ⟨hK (by rw [mem_closedBall, dist_eq_norm]; exact (h t ht).1),
      mem_closedBall_zero_iff.2 (h t ht).2⟩
  let lin : ℝ → E3 × E3 := fun t => (t • δ, δ)
  have hlin : ∀ t, HasDerivAt lin (δ, 0) t := fun t => by
    have := ((hasDerivAt_id t).smul_const δ).prodMk (hasDerivAt_const t δ)
    simpa using this
  let e : ℝ → E3 × E3 := fun t => p t - q t - lin t
  let e' : ℝ → E3 × E3 := fun t =>
    geodesicField g Dg (p t) - geodesicField g Dg (q t) - (δ, 0)
  have he0 : ‖e 0‖ ≤ 0 := by
    simp [e, lin, hp.1, hq.1, hδ]
  have hcont : ContinuousOn e (Icc 0 1) :=
    (hp.continuousOn.sub hq.continuousOn).sub
      (continuous_id.smul continuous_const |>.prodMk continuous_const).continuousOn
  have hder : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivWithinAt e (e' x) (Ici x) x := fun x hx =>
    ((hasDerivWithinAt_Ici hx (hp.2 x (Ico_subset_Icc_self hx))).sub
      (hasDerivWithinAt_Ici hx (hq.2 x (Ico_subset_Icc_self hx)))).sub
      (hlin x).hasDerivWithinAt
  have hbound : ∀ x ∈ Ico (0 : ℝ) 1, ‖e' x‖ ≤ (1 + Λ) * ‖e x‖ + Λ * ‖δ‖ := by
    intro x hx
    have hx' := Ico_subset_Icc_self hx
    have hΓ := dist_christoffel_le hB.R_pos hB.hasFDeriv hB.K_sub hB.c₀_pos hB.coercive
      hB.Lg_nonneg hB.M_nonneg hB.L_nonneg hB.lip_g hB.bound_Dg hB.lip_Dg
      (hmem hcp x hx') (hmem hcq x hx')
    have hlx : ‖lin x‖ ≤ ‖δ‖ := by
      simp only [lin, Prod.norm_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg hx'.1]
      exact max_le (mul_le_of_le_one_left (norm_nonneg _) hx'.2) le_rfl
    have hpq : dist (p x) (q x) ≤ ‖e x‖ + ‖δ‖ := by
      rw [dist_eq_norm]
      have : p x - q x = e x + lin x := by simp [e]
      rw [this]; exact (norm_add_le _ _).trans (by linarith)
    have h2 : ‖(e x).2‖ ≤ ‖e x‖ := norm_snd_le _
    have hfst : (e' x).1 = (e x).2 := by
      simp [e', e, lin, geodesicField]
    have hsnd : (e' x).2 = christoffel g Dg (p x).1 (p x).2 - christoffel g Dg (q x).1 (q x).2 :=
      by simp [e', geodesicField]
    rw [Prod.norm_def, hfst, hsnd, ← dist_eq_norm]
    refine max_le ?_ ?_
    · nlinarith [norm_nonneg (e x), norm_nonneg δ]
    · calc _ ≤ Λ * dist (p x) (q x) := hΓ
        _ ≤ Λ * (‖e x‖ + ‖δ‖) := by gcongr
        _ ≤ _ := by nlinarith [norm_nonneg (e x), norm_nonneg δ]
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hcont hder he0 hbound 1
    ⟨zero_le_one, le_rfl⟩
  have hK1 : (1 + Λ) ≠ 0 := by linarith
  rw [gronwallBound_of_K_ne_0 hK1] at hg
  simp only [zero_mul, zero_add, sub_zero, mul_one] at hg
  have hexp : 0 < Real.exp (1 + Λ) := Real.exp_pos _
  have hfrac : Λ * ‖δ‖ / (1 + Λ) * (Real.exp (1 + Λ) - 1) ≤ Λ * ‖δ‖ * Real.exp (1 + Λ) := by
    have h1 : Λ * ‖δ‖ / (1 + Λ) ≤ Λ * ‖δ‖ :=
      div_le_self (by positivity) (by linarith)
    have h2 : Real.exp (1 + Λ) - 1 ≤ Real.exp (1 + Λ) := by linarith
    calc _ ≤ Λ * ‖δ‖ * (Real.exp (1 + Λ) - 1) := by
          gcongr; linarith [Real.add_one_le_exp (1 + Λ)]
      _ ≤ _ := by gcongr
  have h1 : (p 1).1 - (q 1).1 - δ = (e 1).1 := by simp [e, lin]
  rw [h1]
  calc ‖(e 1).1‖ ≤ ‖e 1‖ := norm_fst_le _
    _ ≤ _ := hg
    _ ≤ Λ * ‖δ‖ * Real.exp (1 + Λ) := hfrac
    _ = remLip c₀ M Lg L ρ * ‖δ‖ := by simp only [remLip, hΛ]; ring

/-- **U1, the exponential remainder.** `‖(p 1).1 - z - w‖ ≤ remLip c₀ M Lg L ρ * ‖w‖`. -/
theorem exp_rem_le (hB : GeodesicClassBounds g Dg R K c₀ M Lg L) {z w : E3} {ρ : ℝ}
    (hρ : 0 < ρ) (hρm : 8 * sprayConst c₀ M * ρ ≤ 1) (hK : closedBall z (8 * ρ) ⊆ K)
    (hw : ‖w‖ ≤ ρ) {p : ℝ → E3 × E3} (hp : IsGeodesicPhaseCurve g Dg p (z, w)) :
    ‖(p 1).1 - z - w‖ ≤ remLip c₀ M Lg L ρ * ‖w‖ := by
  have hz : z ∈ K := hK (mem_closedBall_self (by positivity))
  have := rem_lip hB hρ hρm hK hw (by simpa using hρ.le) hp (isGeodesicPhaseCurve_rest hB hz)
  simpa using this

end Flow

section Chart

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {R : ℝ} {K : Set E3}
  {c₀ M Lg L : ℝ}

/-- **U2, the quantitative exponential chart.** With `ρ₀ = uRadius c₀ M Lg L`, for every family
`φ w` of geodesic phase curves launched at `(z, w)`, `‖w‖ ≤ ρ₀`, and `closedBall z (8ρ₀) ⊆ K`,
`E w = (φ w 1).1` approximates the identity with constant `1/2` on `closedBall 0 ρ₀`, is
injective there, maps onto `closedBall z (ρ₀/2)`, has a left inverse `ψ` that maps that ball back
into `closedBall 0 ρ₀`, and satisfies the quadratic bounds of the change of variables. -/
theorem exp_chart (hB : GeodesicClassBounds g Dg R K c₀ M Lg L) {z : E3}
    (hK : closedBall z (8 * uRadius c₀ M Lg L) ⊆ K) {φ : E3 → ℝ → E3 × E3}
    (hφ : ∀ w ∈ closedBall (0 : E3) (uRadius c₀ M Lg L),
      IsGeodesicPhaseCurve g Dg (φ w) (z, w)) :
    ApproximatesLinearOn (fun w => (φ w 1).1) (ContinuousLinearEquiv.refl ℝ E3 : E3 →L[ℝ] E3)
        (closedBall 0 (uRadius c₀ M Lg L)) 2⁻¹ ∧
      InjOn (fun w => (φ w 1).1) (closedBall 0 (uRadius c₀ M Lg L)) ∧
      closedBall z (uRadius c₀ M Lg L / 2) ⊆
        (fun w => (φ w 1).1) '' closedBall 0 (uRadius c₀ M Lg L) ∧
      (∃ ψ : E3 → E3, (∀ w ∈ closedBall (0 : E3) (uRadius c₀ M Lg L), ψ (φ w 1).1 = w) ∧
        ∀ y ∈ closedBall z (uRadius c₀ M Lg L / 2),
          ψ y ∈ closedBall (0 : E3) (uRadius c₀ M Lg L) ∧ (φ (ψ y) 1).1 = y) ∧
      ∀ w ∈ closedBall (0 : E3) (uRadius c₀ M Lg L),
        ‖(φ w 1).1 - z - w‖ ≤ remCoef c₀ M Lg L * ‖w‖ ^ 2 ∧
        ‖w‖ ≤ 2 * ‖(φ w 1).1 - z‖ ∧
        ‖w - ((φ w 1).1 - z)‖ ≤ 4 * remCoef c₀ M Lg L * ‖(φ w 1).1 - z‖ ^ 2 := by
  set ρ₀ := uRadius c₀ M Lg L with hρ₀
  have hc₀ := hB.c₀_pos
  have hM := hB.M_nonneg
  have hLg := hB.Lg_nonneg
  have hL := hB.L_nonneg
  have hρ0 : 0 < ρ₀ := uRadius_pos hc₀ hM hLg hL
  have hρm : 8 * sprayConst c₀ M * ρ₀ ≤ 1 := sprayConst_mul_le hc₀ hM hρ0.le le_rfl
  have hhalf : remLip c₀ M Lg L ρ₀ ≤ 1 / 2 := remLip_le_half hc₀ hM hLg hL hρ0.le le_rfl
  have hr0 := remCoef_nonneg hc₀ hM hLg hL
  set E : E3 → E3 := fun w => (φ w 1).1 with hE
  have hnorm : ∀ w ∈ closedBall (0 : E3) ρ₀, ‖w‖ ≤ ρ₀ := fun w hw => mem_closedBall_zero_iff.1 hw
  -- the approximation
  have happrox : ∀ w ∈ closedBall (0 : E3) ρ₀, ∀ w' ∈ closedBall (0 : E3) ρ₀,
      ‖E w - E w' - (w - w')‖ ≤ 1 / 2 * ‖w - w'‖ := fun w hw w' hw' =>
    (rem_lip hB hρ0 hρm hK (hnorm w hw) (hnorm w' hw') (hφ w hw) (hφ w' hw')).trans
      (mul_le_mul_of_nonneg_right hhalf (norm_nonneg _))
  have hA : ApproximatesLinearOn E (ContinuousLinearEquiv.refl ℝ E3 : E3 →L[ℝ] E3)
      (closedBall 0 ρ₀) 2⁻¹ := fun w hw w' hw' => by
    have := happrox w hw w' hw'
    simpa [one_div] using this
  -- `E 0 = z`
  have hz : z ∈ K := hK (mem_closedBall_self (by positivity))
  have h0mem : (0 : E3) ∈ closedBall (0 : E3) ρ₀ := mem_closedBall_self hρ0.le
  have hE0 : E 0 = z := by
    have := rem_lip hB hρ0 hρm hK (by simpa using hρ0.le) (by simpa using hρ0.le)
      (hφ 0 h0mem) (isGeodesicPhaseCurve_rest hB hz)
    simpa [E, sub_eq_zero] using this
  -- injectivity
  have hinj : InjOn E (closedBall 0 ρ₀) := fun w hw w' hw' heq => by
    have := happrox w hw w' hw'
    rw [heq, sub_self, zero_sub, norm_neg] at this
    have h0 : ‖w - w'‖ = 0 := by nlinarith [norm_nonneg (w - w')]
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  -- surjectivity onto `closedBall z (ρ₀ / 2)`
  have hsurj : closedBall z (ρ₀ / 2) ⊆ E '' closedBall 0 ρ₀ := by
    have hs := hA.surjOn_closedBall_of_nonlinearRightInverse
      (ContinuousLinearEquiv.refl ℝ E3).toNonlinearRightInverse hρ0.le subset_rfl
    rw [hE0] at hs
    refine fun y hy => hs (closedBall_subset_closedBall ?_ hy)
    have hN : ((ContinuousLinearEquiv.refl ℝ E3).toNonlinearRightInverse.nnNorm : ℝ) ≤ 1 := by
      change ‖((ContinuousLinearEquiv.refl ℝ E3).symm : E3 →L[ℝ] E3)‖ ≤ 1
      simp
    have hNpos : (0 : ℝ) ≤ ((ContinuousLinearEquiv.refl ℝ E3).toNonlinearRightInverse.nnNorm :
      ℝ) := NNReal.coe_nonneg _
    have hinv : 1 ≤ ((ContinuousLinearEquiv.refl ℝ E3).toNonlinearRightInverse.nnNorm :
        ℝ)⁻¹ := by
      rcases hNpos.eq_or_lt with h | h
      · rw [← h, inv_zero]
        -- `‖id‖ = 0` is impossible on a nontrivial space, but `0⁻¹ = 0` must be excluded
        exfalso
        have : (1 : ℝ) ≤ ‖(ContinuousLinearMap.id ℝ E3)‖ := by
          have := ContinuousLinearMap.norm_id (𝕜 := ℝ) (E := E3); rw [this]
        have h' : ‖((ContinuousLinearEquiv.refl ℝ E3).symm : E3 →L[ℝ] E3)‖ = 0 := h.symm
        simp at h'
      · exact one_le_inv₀ h |>.2 hN
    push_cast
    nlinarith
  -- the inverse
  have hψ : ∃ ψ : E3 → E3, (∀ w ∈ closedBall (0 : E3) ρ₀, ψ (E w) = w) ∧
      ∀ y ∈ closedBall z (ρ₀ / 2), ψ y ∈ closedBall (0 : E3) ρ₀ ∧ E (ψ y) = y := by
    refine ⟨Function.invFunOn E (closedBall 0 ρ₀), fun w hw => hinj.leftInvOn_invFunOn hw,
      fun y hy => ?_⟩
    obtain ⟨a, ha, hay⟩ := hsurj hy
    exact ⟨Function.invFunOn_mem ⟨a, ha, hay⟩, Function.invFunOn_eq ⟨a, ha, hay⟩⟩
  -- quadratic bounds
  have hquad : ∀ w ∈ closedBall (0 : E3) ρ₀, ‖E w - z - w‖ ≤ remCoef c₀ M Lg L * ‖w‖ ^ 2 := by
    intro w hw
    rcases (norm_nonneg w).eq_or_lt with h | h
    · have hw0 : w = 0 := norm_eq_zero.1 h.symm
      subst hw0; simp [hE0]
    · have hwρ := hnorm w hw
      have hK' : closedBall z (8 * ‖w‖) ⊆ K :=
        (closedBall_subset_closedBall (by linarith)).trans hK
      have hm' : 8 * sprayConst c₀ M * ‖w‖ ≤ 1 := sprayConst_mul_le hc₀ hM h.le hwρ
      have h1 := exp_rem_le hB h hm' hK' le_rfl (hφ w hw)
      have h2 := remLip_le hc₀ hM hLg hL h.le (hwρ.trans uRadius_le_eighth)
      calc _ ≤ remLip c₀ M Lg L ‖w‖ * ‖w‖ := h1
        _ ≤ (remCoef c₀ M Lg L * ‖w‖) * ‖w‖ := by gcongr
        _ = _ := by ring
  refine ⟨hA, hinj, hsurj, hψ, fun w hw => ?_⟩
  have hq := hquad w hw
  have hlin : ‖E w - z - w‖ ≤ 1 / 2 * ‖w‖ :=
    (exp_rem_le hB hρ0 hρm hK (hnorm w hw) (hφ w hw)).trans
      (mul_le_mul_of_nonneg_right hhalf (norm_nonneg _))
  have h2 : ‖w‖ ≤ 2 * ‖E w - z‖ := by
    have : ‖w‖ ≤ ‖E w - z‖ + ‖E w - z - w‖ := by
      have := norm_sub_le (E w - z) (E w - z - w)
      simpa using this
    linarith
  refine ⟨hq, h2, ?_⟩
  rw [show w - (E w - z) = -(E w - z - w) by abel, norm_neg]
  calc _ ≤ remCoef c₀ M Lg L * ‖w‖ ^ 2 := hq
    _ ≤ remCoef c₀ M Lg L * (2 * ‖E w - z‖) ^ 2 := by gcongr
    _ = _ := by ring

/-- **U2, quantifier order for the loop.** The radius `ρ₀` and the constants `C₁`, `Cq` are chosen
from the class constants `(c₀, M, Lg, L)` BEFORE the metric: one choice serves every metric of the
class, every base point and every geodesic family. -/
theorem uniform_exp_chart {c₀ M Lg L : ℝ} (hc₀ : 0 < c₀) (hM : 0 ≤ M) (hLg : 0 ≤ Lg)
    (hL : 0 ≤ L) :
    ∃ ρ₀ > 0, ∃ C₁ ≥ 0, ∃ Cq ≥ 0, ∀ (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ)
      (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (R : ℝ) (K : Set E3),
      GeodesicClassBounds g Dg R K c₀ M Lg L → ∀ z : E3, closedBall z (8 * ρ₀) ⊆ K →
      ∀ φ : E3 → ℝ → E3 × E3,
        (∀ w ∈ closedBall (0 : E3) ρ₀, IsGeodesicPhaseCurve g Dg (φ w) (z, w)) →
        ApproximatesLinearOn (fun w => (φ w 1).1)
          (ContinuousLinearEquiv.refl ℝ E3 : E3 →L[ℝ] E3) (closedBall 0 ρ₀) 2⁻¹ ∧
        InjOn (fun w => (φ w 1).1) (closedBall 0 ρ₀) ∧
        closedBall z (ρ₀ / 2) ⊆ (fun w => (φ w 1).1) '' closedBall 0 ρ₀ ∧
        ∀ w ∈ closedBall (0 : E3) ρ₀, ‖(φ w 1).1 - z - w‖ ≤ C₁ * ‖w‖ ^ 2 ∧
          ‖w - ((φ w 1).1 - z)‖ ≤ Cq * ‖(φ w 1).1 - z‖ ^ 2 := by
  refine ⟨uRadius c₀ M Lg L, uRadius_pos hc₀ hM hLg hL, remCoef c₀ M Lg L,
    remCoef_nonneg hc₀ hM hLg hL, 4 * remCoef c₀ M Lg L,
    by have := remCoef_nonneg hc₀ hM hLg hL; positivity,
    fun g Dg R K hB z hK φ hφ => ?_⟩
  obtain ⟨h1, h2, h3, -, h5⟩ := exp_chart hB hK hφ
  exact ⟨h1, h2, h3, fun w hw => ⟨(h5 w hw).1, (h5 w hw).2.2⟩⟩

end Chart

end MathlibExt.Analysis.Scattering.UniformGeodesicBounds3D
