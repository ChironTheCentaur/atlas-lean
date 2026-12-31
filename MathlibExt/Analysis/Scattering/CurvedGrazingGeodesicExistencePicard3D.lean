/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import MathlibExt.Analysis.Scattering.NonRadialGrazingJetRigidity3D

/-!
# Existence of curved grazing geodesics in a non-radial 3D shell (`NC-16`, `BR-5`)

This file proves that grazing geodesics EXIST for a non-radial metric on an outer shell, and
records that their two exit times are in general DIFFERENT.

## Main results

* `exists_twoSided_grazing_geodesic_3D` (headline): for a metric `g` on `closedBall 0 R` that is
  symmetric, continuous, differentiable in `x` (derivative `Dg`), coercive and bounded
  (`c₀ ‖w‖² ≤ g x w w ≤ C_g ‖w‖²`), with `|Dg| ≤ M`, `g` and `Dg` Lipschitz in `x` on
  `outerShell3D r₀ R`, and `(3 / (2 c₀)) M R < 1` (the convexity condition of `NC-5`), every
  `g`-unit vector `v₀` tangent at `x₀` (`⟪x₀, v₀⟫ = 0`, `r₀ < ‖x₀‖ < R`) launches a geodesic
  `IsTwoSidedGrazingGeodesic3D`: it stays in the shell, exits `S²_R` forward at `tp > 0` and
  backward at `-tm < 0`, and is strictly inside the ball in between.
* `IsTwoSidedGrazingGeodesic3D.toSymmetric` (bridge): when `tm = tp` this is `NC-5`'s
  `IsNonRadialGrazingGeodesic3D`.
* `exists_twoSided_grazing_geodesic_euclidean_3D`: non-vacuity, Euclidean metric.

## Why two exit times

`IsNonRadialGrazingGeodesic3D` requires exit at `±τ` with ONE `τ`. For a radial metric the
geodesic is symmetric and that holds; for a non-radial metric the forward and backward exit times
differ in general (a tilt `g = (1 + a x₁) I` gives `L (1 ± a L / 2)` to first order, a paper
estimate, not formalized here). So the existence statement is made for the two-sided structure;
the symmetric structure follows only under equal exit times.

## Route

1. Christoffel acceleration `Γ(x, v)` by Lax–Milgram (`IsCoercive.continuousLinearEquivOfBilin`),
   with `g x (Γ x v) w = -K_g(x, v)(w)`; linearity of the Koszul form in `w` from uniqueness of the
   derivative on the closed ball; `Γ` is quadratic in `v` and Lipschitz on `shell × closedBall 0 V`.
2. The field `(x, v) ↦ (v, Γ(x, v))` is extended from `shell × closedBall 0 V` to a globally
   Lipschitz, globally bounded field (`LipschitzOnWith.extend_pi` plus a coordinate clamp), and
   Mathlib's Picard–Lindelöf (`IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀`)
   gives a solution on `Icc (-T) T`.
3. While the solution is in `shell × closedBall 0 V` it is a geodesic: speed is conserved
   (`speed_const_of_flow`, the product-chain pattern of `NC-5`'s `speed_const` on a general
   interval), so `‖γ'‖ < V`; and `‖γ‖²` is uniformly convex (`norm_sq_ge_of_flow`,
   `‖γ t‖² ≥ ‖γ 0‖² + κ t²`), so the curve never comes inside `‖x₀‖` and must reach `S²_R`
   before `T`. The first hitting time of the bad set is the exit (`exists_first_exit_of_flow`).
4. The backward exit is the forward exit of the time-reversed curve `(γ(-t), -γ'(-t))`, using
   that `Γ` is even in `v`.

## Not claimed

Standard ODE existence and geodesic convexity (e.g. do Carmo, *Riemannian Geometry*, Ch. 3);
no new mathematics. The `C²` regularity enters only as the named Lipschitz hypotheses `hg_lip` and
`hDg_lip`. Uniqueness of the geodesic and smooth dependence on `(x₀, v₀)` are not proved here.
A formal counterpart was searched for only in the ChironTheCentaur repositories.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped NNReal
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonRadialGrazingJetRigidity3D

namespace MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

section Part1

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Coordinatewise clamp to `[-M, M]` is `1`-Lipschitz in the sup norm. -/
lemma lipschitzWith_clamp {ι : Type*} [Fintype ι] (M : ℝ) :
    LipschitzWith 1 (fun y : ι → ℝ => fun i => max (min (y i) M) (-M)) := by
  refine LipschitzWith.of_dist_le_mul fun y z => ?_
  simp only [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  refine le_trans ?_ (dist_le_pi_dist y z i)
  simp only [Real.dist_eq]
  exact (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans
    (by simp))

/-- **Bounded globally Lipschitz extension.** A field Lipschitz and bounded on `S` agrees on `S`
with a globally Lipschitz, globally bounded field. -/
theorem exists_lipschitz_bounded_extension {F : P → P} {S : Set P} {K : ℝ≥0} {M₀ : ℝ}
    (hF : LipschitzOnWith K F S) (hM : ∀ p ∈ S, ‖F p‖ ≤ M₀) :
    ∃ G : P → P, EqOn F G S ∧ (∃ K' : ℝ≥0, LipschitzWith K' G) ∧ ∃ M' : ℝ, ∀ p, ‖G p‖ ≤ M' := by
  let ι : Type _ := Module.Basis.ofVectorSpaceIndex ℝ P
  let A := (Module.Basis.ofVectorSpace ℝ P).equivFun.toContinuousLinearEquiv
  have LA : LipschitzWith ‖A.toContinuousLinearMap‖₊ A := A.lipschitzWith
  obtain ⟨g, hg, gs⟩ := (LA.comp_lipschitzOnWith hF).extend_pi
  set M : ℝ := ‖A.toContinuousLinearMap‖ * max M₀ 0
  let c : (ι → ℝ) → (ι → ℝ) := fun y i => max (min (y i) M) (-M)
  refine ⟨fun p => A.symm (c (g p)), fun p hp => ?_, ?_, ?_⟩
  · have hAF : ‖A (F p)‖ ≤ M :=
      (A.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((hM p hp).trans (le_max_left _ _)) (norm_nonneg _))
    have hc : c (g p) = A (F p) := by
      rw [← gs hp]
      funext i
      have hi := (norm_le_pi_norm (A (F p)) i).trans hAF
      rw [Real.norm_eq_abs, abs_le] at hi
      simp only [Function.comp, c]
      rw [min_eq_left hi.2, max_eq_left hi.1]
    simp only [hc, ContinuousLinearEquiv.symm_apply_apply]
  · exact ⟨_, (A.symm.lipschitzWith.comp (lipschitzWith_clamp M)).comp hg⟩
  · refine ⟨‖A.symm.toContinuousLinearMap‖ * M, fun p => ?_⟩
    refine (A.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have hM0 : 0 ≤ M := by positivity
    refine (pi_norm_le_iff_of_nonneg hM0).2 fun i => ?_
    simp only [c, Real.norm_eq_abs, abs_le]
    constructor
    · exact le_max_right _ _
    · exact max_le (min_le_right _ _) (by linarith)

omit [FiniteDimensional ℝ P] in
/-- **Global Picard–Lindelöf** for an autonomous field that is globally Lipschitz and bounded:
a solution exists on every `Icc (-T) T`. -/
theorem exists_solution_Icc_of_lipschitz_bounded [CompleteSpace P] {G : P → P} {K : ℝ≥0}
    {M : ℝ} (hG : LipschitzWith K G) (hM : ∀ p, ‖G p‖ ≤ M) (p₀ : P) {T : ℝ} (hT : 0 ≤ T) :
    ∃ α : ℝ → P, α 0 = p₀ ∧
      ∀ t ∈ Icc (-T) T, HasDerivWithinAt α (G (α t)) (Icc (-T) T) t := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM p₀)
  let L : ℝ≥0 := ⟨M, hM0⟩
  let a : ℝ≥0 := ⟨M * T, mul_nonneg hM0 hT⟩
  have hf : IsPicardLindelof (fun _ => G) (tmin := -T) (tmax := T)
      ⟨0, by constructor <;> linarith⟩ p₀ a 0 L K :=
    { lipschitzOnWith := fun _ _ => hG.lipschitzOnWith
      continuousOn := fun _ _ => continuousOn_const
      norm_le := fun _ _ x _ => hM x
      mul_max_le := by
        change M * max (T - 0) (0 - -T) ≤ M * T - 0
        rw [max_eq_left (by linarith)]; simp }
  exact hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀


end Part1

section Part2


open Classical in
/-- The Lax–Milgram solution `a` of `B a w = ℓ w` for all `w` (`0` if `B` is not coercive). -/
noncomputable def solveLM (B : E3 →L[ℝ] E3 →L[ℝ] ℝ) (ℓ : E3 →L[ℝ] ℝ) : E3 :=
  if h : IsCoercive B then
    h.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ E3).symm ℓ)
  else 0

/-- The defining identity `B (solveLM B ℓ) w = ℓ w` for coercive `B` (Lax–Milgram). -/
theorem solveLM_spec {B : E3 →L[ℝ] E3 →L[ℝ] ℝ} (hB : IsCoercive B) (ℓ : E3 →L[ℝ] ℝ) (w : E3) :
    B (solveLM B ℓ) w = ℓ w := by
  simp only [solveLM, hB, ↓reduceDIte]
  rw [← hB.continuousLinearEquivOfBilin_apply,
    ContinuousLinearEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply]

/-- A lower bound `c₀ ‖w‖² ≤ B w w` with `c₀ > 0` gives coercivity. -/
theorem isCoercive_of_lower {B : E3 →L[ℝ] E3 →L[ℝ] ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (h : ∀ w, c₀ * ‖w‖ ^ 2 ≤ B w w) : IsCoercive B :=
  ⟨c₀, hc₀, fun w => by simpa [sq, mul_assoc] using h w⟩

/-- A priori bound: `‖u‖ ≤ ‖ℓ‖ / c₀`. -/
theorem norm_le_of_coercive_solution {B : E3 →L[ℝ] E3 →L[ℝ] ℝ} {ℓ : E3 →L[ℝ] ℝ} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (h : ∀ w, c₀ * ‖w‖ ^ 2 ≤ B w w) {u : E3} (hu : ∀ w, B u w = ℓ w) :
    ‖u‖ ≤ ‖ℓ‖ / c₀ := by
  rw [le_div_iff₀ hc₀]
  rcases eq_or_lt_of_le (norm_nonneg u) with h0 | hpos
  · rw [← h0, zero_mul]; exact norm_nonneg _
  have h1 : c₀ * ‖u‖ ^ 2 ≤ ‖ℓ‖ * ‖u‖ :=
    (h u).trans ((hu u).symm ▸ (le_abs_self _).trans (by simpa using ℓ.le_opNorm u))
  nlinarith

/-- **Lipschitz dependence of the Lax–Milgram solution.** -/
theorem dist_solution_le {Q : Type*} [PseudoMetricSpace Q] {B : Q → E3 →L[ℝ] E3 →L[ℝ] ℝ}
    {ℓ : Q → E3 →L[ℝ] ℝ} {u : Q → E3} {S : Set Q} {c₀ LB Lℓ U : ℝ} (hc₀ : 0 < c₀)
    (hco : ∀ p ∈ S, ∀ w, c₀ * ‖w‖ ^ 2 ≤ B p w w) (hsol : ∀ p ∈ S, ∀ w, B p (u p) w = ℓ p w)
    (hBl : ∀ p ∈ S, ∀ q ∈ S, ‖B p - B q‖ ≤ LB * dist p q)
    (hℓl : ∀ p ∈ S, ∀ q ∈ S, ‖ℓ p - ℓ q‖ ≤ Lℓ * dist p q) (hU : ∀ p ∈ S, ‖u p‖ ≤ U)
    {p q : Q} (hp : p ∈ S) (hq : q ∈ S) :
    dist (u p) (u q) ≤ (Lℓ + LB * U) / c₀ * dist p q := by
  set d := u p - u q
  rw [dist_eq_norm]
  have key : c₀ * ‖d‖ ^ 2 ≤ (ℓ p - ℓ q) d - (B p - B q) (u q) d := by
    have e : B p d d = (ℓ p - ℓ q) d - (B p - B q) (u q) d := by
      simp only [d, map_sub, sub_apply, hsol p hp, hsol q hq]; ring
    exact e ▸ hco p hp d
  have hA : (ℓ p - ℓ q) d ≤ Lℓ * dist p q * ‖d‖ :=
    (le_abs_self _).trans ((show |(ℓ p - ℓ q) d| ≤ ‖ℓ p - ℓ q‖ * ‖d‖ by
      simpa using (ℓ p - ℓ q).le_opNorm d)
      |>.trans (mul_le_mul_of_nonneg_right (hℓl p hp q hq) (norm_nonneg _)))
  have hB : -((B p - B q) (u q) d) ≤ LB * dist p q * U * ‖d‖ := by
    refine (neg_le_abs _).trans ?_
    have := ((B p - B q) (u q)).le_opNorm d
    have h2 := (B p - B q).le_opNorm (u q)
    rw [Real.norm_eq_abs] at this
    calc |(B p - B q) (u q) d| ≤ ‖(B p - B q) (u q)‖ * ‖d‖ := this
      _ ≤ (‖B p - B q‖ * ‖u q‖) * ‖d‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ ≤ (LB * dist p q * U) * ‖d‖ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (hBl p hp q hq) (hU q hq)
            (norm_nonneg _) ?_) (norm_nonneg _)
          exact (ContinuousLinearMap.opNorm_nonneg _).trans (hBl p hp q hq)
  rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
  rcases eq_or_lt_of_le (norm_nonneg d) with h0 | hpos
  · rw [← h0]; have := (ContinuousLinearMap.opNorm_nonneg _).trans (hBl p hp q hq)
    have := (ContinuousLinearMap.opNorm_nonneg _).trans (hℓl p hp q hq)
    have hUn : 0 ≤ U := (norm_nonneg _).trans (hU p hp)
    have : 0 ≤ (Lℓ + LB * U) * dist p q := by
      rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist p q) with hd | hd
      · rw [← hd, mul_zero]
      · have h1 : 0 ≤ Lℓ := nonneg_of_mul_nonneg_left (by linarith) hd
        have h2 : 0 ≤ LB := nonneg_of_mul_nonneg_left (by linarith) hd
        positivity
    nlinarith
  have : c₀ * ‖d‖ ^ 2 ≤ (Lℓ + LB * U) * dist p q * ‖d‖ := by nlinarith
  nlinarith


end Part2

section Part3


variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {R : ℝ}

/-- Closed balls of positive radius have unique derivatives. -/
lemma uniqueDiffWithinAt_closedBall (hR : 0 < R) {x : E3} (hx : x ∈ closedBall (0 : E3) R) :
    UniqueDiffWithinAt ℝ (closedBall (0 : E3) R) x :=
  uniqueDiffOn_convex (convex_closedBall 0 R)
    (by rw [interior_closedBall _ hR.ne']; exact ⟨0, mem_ball_self hR⟩) x hx

/-- `Dg x a b` is additive in `b` (uniqueness of the derivative on the closed ball). -/
lemma Dg_add_right (hR : 0 < R)
    (hg_d : ∀ x ∈ closedBall (0 : E3) R, ∀ a b : E3,
      HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (closedBall 0 R) x)
    {x : E3} (hx : x ∈ closedBall (0 : E3) R) (a b c : E3) :
    Dg x a (b + c) = Dg x a b + Dg x a c := by
  refine (uniqueDiffWithinAt_closedBall hR hx).eq (hg_d x hx a (b + c)) ?_
  exact ((hg_d x hx a b).add (hg_d x hx a c)).congr (fun y _ => by simp) (by simp)

/-- `Dg x a b` is homogeneous in `b`. -/
lemma Dg_smul_right (hR : 0 < R)
    (hg_d : ∀ x ∈ closedBall (0 : E3) R, ∀ a b : E3,
      HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (closedBall 0 R) x)
    {x : E3} (hx : x ∈ closedBall (0 : E3) R) (a b : E3) (s : ℝ) :
    Dg x a (s • b) = s • Dg x a b := by
  refine (uniqueDiffWithinAt_closedBall hR hx).eq (hg_d x hx a (s • b)) ?_
  exact ((hg_d x hx a b).const_mul s).congr (fun y _ => by simp) (by simp)

/-- `Dg x a b` is additive in `a`. -/
lemma Dg_add_left (hR : 0 < R)
    (hg_d : ∀ x ∈ closedBall (0 : E3) R, ∀ a b : E3,
      HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (closedBall 0 R) x)
    {x : E3} (hx : x ∈ closedBall (0 : E3) R) (a a' b : E3) :
    Dg x (a + a') b = Dg x a b + Dg x a' b := by
  refine (uniqueDiffWithinAt_closedBall hR hx).eq (hg_d x hx (a + a') b) ?_
  exact ((hg_d x hx a b).add (hg_d x hx a' b)).congr (fun y _ => by simp) (by simp)

/-- `Dg x a b` respects subtraction in `a`. -/
lemma Dg_sub_left (hR : 0 < R)
    (hg_d : ∀ x ∈ closedBall (0 : E3) R, ∀ a b : E3,
      HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (closedBall 0 R) x)
    {x : E3} (hx : x ∈ closedBall (0 : E3) R) (a a' b : E3) :
    Dg x (a - a') b = Dg x a b - Dg x a' b := by
  rw [eq_sub_iff_add_eq, ← Dg_add_left hR hg_d hx, sub_add_cancel]

/-- `Dg x a b` respects subtraction in `b`. -/
lemma Dg_sub_right (hR : 0 < R)
    (hg_d : ∀ x ∈ closedBall (0 : E3) R, ∀ a b : E3,
      HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (closedBall 0 R) x)
    {x : E3} (hx : x ∈ closedBall (0 : E3) R) (a b b' : E3) :
    Dg x a (b - b') = Dg x a b - Dg x a b' := by
  rw [eq_sub_iff_add_eq, ← Dg_add_right hR hg_d hx, sub_add_cancel]

/-- The Koszul form is linear in `w` on the closed ball. -/
lemma isLinearMap_koszulForm (hR : 0 < R)
    (hg_d : ∀ x ∈ closedBall (0 : E3) R, ∀ a b : E3,
      HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (closedBall 0 R) x)
    {x : E3} (hx : x ∈ closedBall (0 : E3) R) (v : E3) :
    IsLinearMap ℝ (koszulForm Dg x v) := by
  refine ⟨fun w w' => ?_, fun s w => ?_⟩
  · simp only [koszulForm, Dg_add_right hR hg_d hx, add_apply, map_add]; ring
  · simp only [koszulForm, Dg_smul_right hR hg_d hx, smul_apply, map_smul,
      smul_eq_mul]; ring

open Classical in
/-- The Koszul form as a continuous linear functional (`0` where it is not linear). -/
noncomputable def koszulCLM (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (x v : E3) : E3 →L[ℝ] ℝ :=
  if h : IsLinearMap ℝ (koszulForm Dg x v) then
    LinearMap.toContinuousLinearMap (IsLinearMap.mk' _ h)
  else 0

/-- Where the Koszul form is linear, `koszulCLM` evaluates to it. -/
lemma koszulCLM_apply {x v : E3} (h : IsLinearMap ℝ (koszulForm Dg x v)) (w : E3) :
    koszulCLM Dg x v w = koszulForm Dg x v w := by
  simp only [koszulCLM, h, ↓reduceDIte]; rfl


end Part3

section Part4


variable {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {K : Set E3} {M L V : ℝ}

/-- Bound for the Koszul form from the multilinear bound on `Dg`. -/
lemma abs_koszulForm_le (hM : ∀ x ∈ K, ∀ u v w : E3, |Dg x u v w| ≤ M * ‖u‖ * ‖v‖ * ‖w‖)
    {x : E3} (hx : x ∈ K) (v w : E3) :
    |koszulForm Dg x v w| ≤ (3 / 2) * M * ‖v‖ ^ 2 * ‖w‖ := by
  have h1 := hM x hx v w v
  have h2 := hM x hx v v w
  have hM0 : 0 ≤ M * ‖v‖ * ‖w‖ * ‖v‖ := (abs_nonneg _).trans h1
  unfold koszulForm
  calc |Dg x v w v - 1 / 2 * Dg x v v w| ≤ |Dg x v w v| + 1 / 2 * |Dg x v v w| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ M * ‖v‖ * ‖w‖ * ‖v‖ + 1 / 2 * (M * ‖v‖ * ‖v‖ * ‖w‖) := by gcongr
    _ = (3 / 2) * M * ‖v‖ ^ 2 * ‖w‖ := by ring

/-- Lipschitz estimate for the Koszul form in `(x, v)` on `K × closedBall 0 V`. -/
lemma abs_koszulForm_sub_le
    (hsl : ∀ x ∈ K, ∀ a a' b : E3, Dg x (a - a') b = Dg x a b - Dg x a' b)
    (hsr : ∀ x ∈ K, ∀ a b b' : E3, Dg x a (b - b') = Dg x a b - Dg x a b')
    (hM : ∀ x ∈ K, ∀ u v w : E3, |Dg x u v w| ≤ M * ‖u‖ * ‖v‖ * ‖w‖)
    (hL : ∀ x ∈ K, ∀ y ∈ K, ∀ u v w : E3,
      |Dg x u v w - Dg y u v w| ≤ L * ‖x - y‖ * ‖u‖ * ‖v‖ * ‖w‖)
    (hM0 : 0 ≤ M) (hLn : 0 ≤ L)
    {x y v v' : E3} (hx : x ∈ K) (hy : y ∈ K) (hv : ‖v‖ ≤ V) (hv' : ‖v'‖ ≤ V) (w : E3) :
    |koszulForm Dg x v w - koszulForm Dg y v' w| ≤
      ((3 / 2) * L * V ^ 2 * ‖x - y‖ + 3 * M * V * ‖v - v'‖) * ‖w‖ := by
  have hV : 0 ≤ V := (norm_nonneg _).trans hv
  have hL0 : 0 ≤ L * ‖x - y‖ := by positivity
  set δx := ‖x - y‖; set δv := ‖v - v'‖
  have hA := hL x hx y hy v w v
  have hB := hL x hx y hy v v w
  have eC : Dg y v w v - Dg y v' w v' = Dg y (v - v') w v + Dg y v' w (v - v') := by
    rw [hsl y hy, map_sub, sub_apply]; ring
  have eD : Dg y v v w - Dg y v' v' w = Dg y (v - v') v w + Dg y v' (v - v') w := by
    rw [hsl y hy, hsr y hy, sub_apply, sub_apply]; ring
  have hC1 := hM y hy (v - v') w v
  have hC2 := hM y hy v' w (v - v')
  have hD1 := hM y hy (v - v') v w
  have hD2 := hM y hy v' (v - v') w
  have e : koszulForm Dg x v w - koszulForm Dg y v' w =
      (Dg x v w v - Dg y v w v) - 1 / 2 * (Dg x v v w - Dg y v v w)
        + (Dg y (v - v') w v + Dg y v' w (v - v'))
        - 1 / 2 * (Dg y (v - v') v w + Dg y v' (v - v') w) := by
    rw [← eC, ← eD]; unfold koszulForm; ring
  rw [e]
  have hw := norm_nonneg w
  have hvn := norm_nonneg v
  have hv'n := norm_nonneg v'
  have hδv := norm_nonneg (v - v')
  -- bound each piece
  have b1 : |Dg x v w v - Dg y v w v| ≤ L * δx * V * ‖w‖ * V := by
    refine hA.trans ?_; gcongr
  have b2 : |Dg x v v w - Dg y v v w| ≤ L * δx * V * V * ‖w‖ := by
    refine hB.trans ?_; gcongr
  have b3 : |Dg y (v - v') w v| ≤ M * δv * ‖w‖ * V := by
    refine hC1.trans ?_; gcongr
  have b4 : |Dg y v' w (v - v')| ≤ M * V * ‖w‖ * δv := by
    refine hC2.trans ?_; gcongr
  have b5 : |Dg y (v - v') v w| ≤ M * δv * V * ‖w‖ := by
    refine hD1.trans ?_; gcongr
  have b6 : |Dg y v' (v - v') w| ≤ M * V * δv * ‖w‖ := by
    refine hD2.trans ?_; gcongr
  have c1 := abs_le.1 b1
  have c2 := abs_le.1 b2
  have c3 := abs_le.1 b3
  have c4 := abs_le.1 b4
  have c5 := abs_le.1 b5
  have c6 := abs_le.1 b6
  rw [abs_le]
  constructor <;> nlinarith


end Part4

section Part5


/-- The Christoffel acceleration `Γ(x, v)`: the solution `a` of `g x a w = -K_g(x, v)(w)`. -/
noncomputable def christoffel (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (x v : E3) : E3 :=
  solveLM (g x) (-koszulCLM Dg x v)

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {R c₀ : ℝ}
  {K : Set E3}

/-- **Christoffel identity** `g x (Γ x v) w + K_g(x, v)(w) = 0` where `g x` is coercive. -/
theorem christoffel_spec (hR : 0 < R)
    (hg_d : ∀ x ∈ closedBall (0 : E3) R, ∀ a b : E3,
      HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (closedBall 0 R) x)
    (hc₀ : 0 < c₀) {x : E3} (hx : x ∈ closedBall (0 : E3) R)
    (hco : ∀ w, c₀ * ‖w‖ ^ 2 ≤ g x w w) (v w : E3) :
    g x (christoffel g Dg x v) w + koszulForm Dg x v w = 0 := by
  rw [christoffel, solveLM_spec (isCoercive_of_lower hc₀ hco), neg_apply,
    koszulCLM_apply (isLinearMap_koszulForm hR hg_d hx v)]
  ring

/-- **Quadratic bound** `‖Γ(x, v)‖ ≤ (3/2) M ‖v‖² / c₀`. -/
theorem norm_christoffel_le (hR : 0 < R)
    (hg_d : ∀ x ∈ closedBall (0 : E3) R, ∀ a b : E3,
      HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (closedBall 0 R) x)
    (hc₀ : 0 < c₀) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ K, ∀ u v w : E3, |Dg x u v w| ≤ M * ‖u‖ * ‖v‖ * ‖w‖)
    {x : E3} (hx : x ∈ closedBall (0 : E3) R) (hxK : x ∈ K)
    (hco : ∀ w, c₀ * ‖w‖ ^ 2 ≤ g x w w) (v : E3) :
    ‖christoffel g Dg x v‖ ≤ (3 / 2) * M * ‖v‖ ^ 2 / c₀ := by
  have hlin := isLinearMap_koszulForm hR hg_d hx v
  refine (norm_le_of_coercive_solution hc₀ hco (ℓ := -koszulCLM Dg x v)
    (fun w => solveLM_spec (isCoercive_of_lower hc₀ hco) _ w)).trans ?_
  gcongr
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [neg_apply, norm_neg, koszulCLM_apply hlin, Real.norm_eq_abs]
  exact abs_koszulForm_le hM hxK v w

/-- **Lipschitz dependence of the Christoffel acceleration** on `K × closedBall 0 V`. -/
theorem dist_christoffel_le (hR : 0 < R)
    (hg_d : ∀ x ∈ closedBall (0 : E3) R, ∀ a b : E3,
      HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (closedBall 0 R) x)
    (hK : K ⊆ closedBall (0 : E3) R) (hc₀ : 0 < c₀)
    (hco : ∀ x ∈ K, ∀ w, c₀ * ‖w‖ ^ 2 ≤ g x w w)
    {Lg M L V : ℝ} (hLg : 0 ≤ Lg) (hM0 : 0 ≤ M) (hLn : 0 ≤ L)
    (hg_lip : ∀ x ∈ K, ∀ y ∈ K, ‖g x - g y‖ ≤ Lg * ‖x - y‖)
    (hM : ∀ x ∈ K, ∀ u v w : E3, |Dg x u v w| ≤ M * ‖u‖ * ‖v‖ * ‖w‖)
    (hL : ∀ x ∈ K, ∀ y ∈ K, ∀ u v w : E3,
      |Dg x u v w - Dg y u v w| ≤ L * ‖x - y‖ * ‖u‖ * ‖v‖ * ‖w‖)
    {p q : E3 × E3} (hp : p ∈ K ×ˢ closedBall (0 : E3) V) (hq : q ∈ K ×ˢ closedBall (0 : E3) V) :
    dist (christoffel g Dg p.1 p.2) (christoffel g Dg q.1 q.2) ≤
      ((3 / 2 * L * V ^ 2 + 3 * M * V) + Lg * ((3 / 2) * M * V ^ 2 / c₀)) / c₀ * dist p q := by
  have hsl : ∀ x ∈ K, ∀ a a' b : E3, Dg x (a - a') b = Dg x a b - Dg x a' b :=
    fun x hx => Dg_sub_left hR hg_d (hK hx)
  have hsr : ∀ x ∈ K, ∀ a b b' : E3, Dg x a (b - b') = Dg x a b - Dg x a b' :=
    fun x hx => Dg_sub_right hR hg_d (hK hx)
  have hV : 0 ≤ V := (norm_nonneg _).trans (mem_closedBall_zero_iff.1 hp.2)
  refine dist_solution_le (B := fun p : E3 × E3 => g p.1)
    (ℓ := fun p : E3 × E3 => -koszulCLM Dg p.1 p.2)
    (u := fun p : E3 × E3 => christoffel g Dg p.1 p.2) (S := K ×ˢ closedBall (0 : E3) V)
    hc₀ (fun p hp => hco p.1 hp.1)
    (fun p hp w => solveLM_spec (isCoercive_of_lower hc₀ (hco p.1 hp.1)) _ w)
    (fun p hp q hq => ?_) (fun p hp q hq => ?_) (fun p hp => ?_) hp hq
  · exact (hg_lip _ hp.1 _ hq.1).trans (mul_le_mul_of_nonneg_left
      (by rw [← dist_eq_norm]; exact (Prod.dist_eq (x := p) (y := q) ▸ le_max_left _ _)) hLg)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    rw [sub_apply, neg_apply,
      neg_apply, koszulCLM_apply (isLinearMap_koszulForm hR hg_d (hK hp.1) _),
      koszulCLM_apply (isLinearMap_koszulForm hR hg_d (hK hq.1) _), Real.norm_eq_abs,
      show -koszulForm Dg p.1 p.2 w - -koszulForm Dg q.1 q.2 w =
        -(koszulForm Dg p.1 p.2 w - koszulForm Dg q.1 q.2 w) by ring, abs_neg]
    refine (abs_koszulForm_sub_le hsl hsr hM hL hM0 hLn hp.1 hq.1
      (mem_closedBall_zero_iff.1 hp.2) (mem_closedBall_zero_iff.1 hq.2) w).trans ?_
    have h1 : ‖p.1 - q.1‖ ≤ dist p q := by
      rw [← dist_eq_norm]; exact (Prod.dist_eq (x := p) (y := q) ▸ le_max_left _ _)
    have h2 : ‖p.2 - q.2‖ ≤ dist p q := by
      rw [← dist_eq_norm]; exact (Prod.dist_eq (x := p) (y := q) ▸ le_max_right _ _)
    have hw := norm_nonneg w
    have : (3 / 2) * L * V ^ 2 * ‖p.1 - q.1‖ + 3 * M * V * ‖p.2 - q.2‖ ≤
        (3 / 2 * L * V ^ 2 + 3 * M * V) * dist p q := by
      have a1 : 0 ≤ (3 / 2) * L * V ^ 2 := by positivity
      have a2 : 0 ≤ 3 * M * V := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 a1, mul_le_mul_of_nonneg_left h2 a2]
    exact mul_le_mul_of_nonneg_right this hw
  · refine (norm_christoffel_le hR hg_d hc₀ hM0 hM (hK hp.1) hp.1 (hco p.1 hp.1) p.2).trans ?_
    have := mem_closedBall_zero_iff.1 hp.2
    gcongr


end Part5

section Part6


variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {R : ℝ}

/-- Product-chain rule for `t ↦ g (γ t) (u t) (u t)` within any set `s` (pattern of
`IsNonRadialGrazingGeodesic3D.speed_const`, generalized from `Icc (-τ) τ`). -/
theorem hasDerivWithinAt_speed {s : Set ℝ} {γ γ' u u' : ℝ → E3} {t : ℝ} (ht : t ∈ s)
    (hg_c : ContinuousOn g (closedBall 0 R))
    (hg_d : ∀ x ∈ closedBall (0 : E3) R, ∀ a b : E3,
      HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (closedBall 0 R) x)
    (hmaps : MapsTo γ s (closedBall 0 R))
    (hγ : HasDerivWithinAt γ (γ' t) s t) (hu : HasDerivWithinAt u (u' t) s t) :
    HasDerivWithinAt (fun r => g (γ r) (u r) (u r))
      (Dg (γ t) (u t) (u t) (γ' t) + g (γ t) (u' t) (u t) + g (γ t) (u t) (u' t)) s t := by
  have h1 : HasDerivWithinAt (fun r => g (γ r) (u t) (u t))
      (Dg (γ t) (u t) (u t) (γ' t)) s t :=
    (hg_d (γ t) (hmaps ht) (u t) (u t)).comp_hasDerivWithinAt t hγ hmaps
  have hg_cont : ContinuousWithinAt (fun r => g (γ r)) s t :=
    (hg_c (γ t) (hmaps ht)).comp hγ.continuousWithinAt hmaps
  have hu_cont : ContinuousWithinAt u s t := hu.continuousWithinAt
  have hsub : 𝓝[s \ {t}] t ≤ 𝓝[s] t := nhdsWithin_mono t Set.sdiff_subset
  have hsl := hasDerivWithinAt_iff_tendsto_slope.1 hu
  have h2 : Tendsto (fun r => (r - t)⁻¹ * g (γ r) (u r - u t) (u t))
      (𝓝[s \ {t}] t) (𝓝 (g (γ t) (u' t) (u t))) := by
    have hgu : Tendsto (fun r => g (γ r) (slope u t r) (u t))
        (𝓝[s \ {t}] t) (𝓝 (g (γ t) (u' t) (u t))) := by
      have h1_t : Tendsto (fun r => g (γ r) (slope u t r))
          (𝓝[s \ {t}] t) (𝓝 (g (γ t) (u' t))) :=
        ((isBoundedBilinearMap_apply (𝕜 := ℝ) (F := E3 →L[ℝ] ℝ)).continuous.tendsto _).comp
          ((hg_cont.tendsto.mono_left hsub).prodMk_nhds hsl)
      exact ((isBoundedBilinearMap_apply (𝕜 := ℝ) (F := ℝ)).continuous.tendsto _).comp
        (h1_t.prodMk_nhds tendsto_const_nhds)
    refine hgu.congr fun r => ?_
    simp [slope_def_module, map_smul, smul_eq_mul]
  have h3 : Tendsto (fun r => (r - t)⁻¹ * g (γ r) (u r) (u r - u t))
      (𝓝[s \ {t}] t) (𝓝 (g (γ t) (u t) (u' t))) := by
    have hgw : Tendsto (fun r => g (γ r) (u r) (slope u t r))
        (𝓝[s \ {t}] t) (𝓝 (g (γ t) (u t) (u' t))) := by
      have h1_t : Tendsto (fun r => g (γ r) (u r)) (𝓝[s \ {t}] t) (𝓝 (g (γ t) (u t))) :=
        ((isBoundedBilinearMap_apply (𝕜 := ℝ) (F := E3 →L[ℝ] ℝ)).continuous.tendsto _).comp
          ((hg_cont.tendsto.mono_left hsub).prodMk_nhds (hu_cont.tendsto.mono_left hsub))
      exact ((isBoundedBilinearMap_apply (𝕜 := ℝ) (F := ℝ)).continuous.tendsto _).comp
        (h1_t.prodMk_nhds hsl)
    refine hgw.congr fun r => ?_
    simp [slope_def_module, map_smul, smul_eq_mul]
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine (((hasDerivWithinAt_iff_tendsto_slope.1 h1).add h2).add h3).congr fun r => ?_
  simp only [slope_def_field, map_sub, sub_apply]; ring

section Flow

variable {Γ : E3 → E3 → E3} {r₀ c₀ C_g M b : ℝ} {γ γ' : ℝ → E3}

/-- **Speed conservation** along a solution of `γ'' = Γ(γ, γ')` staying in the shell. -/
theorem speed_const_of_flow
    (hg_symm : ∀ x ∈ closedBall (0 : E3) R, ∀ u w : E3, g x u w = g x w u)
    (hg_c : ContinuousOn g (closedBall 0 R))
    (hg_d : ∀ x ∈ closedBall (0 : E3) R, ∀ a b : E3,
      HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (closedBall 0 R) x)
    (hΓ : ∀ x ∈ outerShell3D r₀ R, ∀ v w : E3, g x (Γ x v) w + koszulForm Dg x v w = 0)
    (hin : ∀ t ∈ Icc 0 b, γ t ∈ outerShell3D r₀ R)
    (hγ : ∀ t ∈ Icc 0 b, HasDerivWithinAt γ (γ' t) (Icc 0 b) t)
    (hγ' : ∀ t ∈ Icc 0 b, HasDerivWithinAt γ' (Γ (γ t) (γ' t)) (Icc 0 b) t) :
    ∀ t ∈ Icc 0 b, g (γ t) (γ' t) (γ' t) = g (γ 0) (γ' 0) (γ' 0) := by
  have hmaps : MapsTo γ (Icc 0 b) (closedBall 0 R) := fun s hs => by
    simpa [mem_closedBall, dist_zero_right] using (hin s hs).2
  have hd0 : ∀ t ∈ Icc 0 b,
      HasDerivWithinAt (fun s => g (γ s) (γ' s) (γ' s)) 0 (Icc 0 b) t := by
    intro t ht
    have hd := hasDerivWithinAt_speed (u' := fun s => Γ (γ s) (γ' s)) ht hg_c hg_d hmaps
      (hγ t ht) (hγ' t ht)
    have hz : Dg (γ t) (γ' t) (γ' t) (γ' t) + g (γ t) (Γ (γ t) (γ' t)) (γ' t) +
        g (γ t) (γ' t) (Γ (γ t) (γ' t)) = 0 := by
      have h := hΓ _ (hin t ht) (γ' t) (γ' t)
      rw [hg_symm _ (hmaps ht) (γ' t) (Γ (γ t) (γ' t))]
      simp only [koszulForm] at h
      linarith
    rwa [hz] at hd
  intro t ht
  have hc : ContinuousOn (fun s => g (γ s) (γ' s) (γ' s)) (Icc 0 b) :=
    fun s hs => (hd0 s hs).continuousWithinAt
  exact constant_of_has_deriv_right_zero hc (fun s hs =>
    ((hd0 s (Ico_subset_Icc_self hs)).mono (Icc_subset_Icc hs.1 le_rfl)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE hs.2)) t ht

/-- **Radial convexity** along a unit-speed flow line in the shell starting with
`⟪γ 0, γ' 0⟫ ≥ 0`: `‖γ t‖² ≥ ‖γ 0‖² + κ t²`, `κ = (1 - (3 / (2 c₀)) M R) / C_g`. -/
theorem norm_sq_ge_of_flow (hc₀ : 0 < c₀) (hCg : 0 < C_g)
    (hconv : (3 / (2 * c₀)) * M * R < 1)
    (hg_symm : ∀ x ∈ closedBall (0 : E3) R, ∀ u w : E3, g x u w = g x w u)
    (hg_c : ContinuousOn g (closedBall 0 R))
    (hg_d : ∀ x ∈ closedBall (0 : E3) R, ∀ a b : E3,
      HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (closedBall 0 R) x)
    (hg_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : E3, g x w w ≤ C_g * ‖w‖ ^ 2)
    (hΓ : ∀ x ∈ outerShell3D r₀ R, ∀ v w : E3, g x (Γ x v) w + koszulForm Dg x v w = 0)
    (hΓ_bd : ∀ x ∈ outerShell3D r₀ R, ∀ v : E3, ‖Γ x v‖ ≤ (3 / 2) * M * ‖v‖ ^ 2 / c₀)
    (hin : ∀ t ∈ Icc 0 b, γ t ∈ outerShell3D r₀ R)
    (hγ : ∀ t ∈ Icc 0 b, HasDerivWithinAt γ (γ' t) (Icc 0 b) t)
    (hγ' : ∀ t ∈ Icc 0 b, HasDerivWithinAt γ' (Γ (γ t) (γ' t)) (Icc 0 b) t)
    (hunit : g (γ 0) (γ' 0) (γ' 0) = 1) (htan : 0 ≤ inner ℝ (γ 0) (γ' 0)) :
    ∀ t ∈ Icc 0 b, ‖γ 0‖ ^ 2 + (1 - (3 / (2 * c₀)) * M * R) / C_g * t ^ 2 ≤ ‖γ t‖ ^ 2 := by
  set κ := (1 - (3 / (2 * c₀)) * M * R) / C_g with hκ
  have hspeed := speed_const_of_flow hg_symm hg_c hg_d hΓ hin hγ hγ'
  -- lower bound for the second derivative of `‖γ‖² / 2`
  have hφ'' : ∀ t ∈ Icc 0 b, κ ≤ inner ℝ (γ t) (Γ (γ t) (γ' t)) + inner ℝ (γ' t) (γ' t) := by
    intro t ht
    have hx := hin t ht
    have h1 : g (γ t) (γ' t) (γ' t) = 1 := (hspeed t ht).trans hunit
    have hlow : 1 / C_g ≤ ‖γ' t‖ ^ 2 := by
      rw [div_le_iff₀ hCg]; have := hg_hi _ hx (γ' t); linarith
    have hR : ‖γ t‖ ≤ R := hx.2
    have hΓt := hΓ_bd _ hx (γ' t)
    have hci : -(‖γ t‖ * ‖Γ (γ t) (γ' t)‖) ≤ inner ℝ (γ t) (Γ (γ t) (γ' t)) :=
      neg_le_of_abs_le (abs_real_inner_le_norm _ _)
    rw [real_inner_self_eq_norm_sq]
    have hq : (3 / (2 * c₀)) * M * R * ‖γ' t‖ ^ 2 ≥ ‖γ t‖ * ‖Γ (γ t) (γ' t)‖ := by
      calc ‖γ t‖ * ‖Γ (γ t) (γ' t)‖ ≤ R * ((3 / 2) * M * ‖γ' t‖ ^ 2 / c₀) :=
            mul_le_mul hR hΓt (norm_nonneg _) ((norm_nonneg _).trans hR)
        _ = (3 / (2 * c₀)) * M * R * ‖γ' t‖ ^ 2 := by field_simp
    have h1q : 0 ≤ 1 - (3 / (2 * c₀)) * M * R := by linarith
    calc κ = (1 - (3 / (2 * c₀)) * M * R) * (1 / C_g) := by rw [hκ]; ring
      _ ≤ (1 - (3 / (2 * c₀)) * M * R) * ‖γ' t‖ ^ 2 := mul_le_mul_of_nonneg_left hlow h1q
      _ ≤ _ := by nlinarith
  -- `ψ = ⟪γ, γ'⟫ ≥ κ t`
  have hψd : ∀ t ∈ Icc 0 b, HasDerivWithinAt (fun s => inner ℝ (γ s) (γ' s))
      (inner ℝ (γ t) (Γ (γ t) (γ' t)) + inner ℝ (γ' t) (γ' t)) (Icc 0 b) t :=
    fun t ht => (hγ t ht).inner ℝ (hγ' t ht)
  have right : ∀ {f : ℝ → ℝ} {f' : ℝ → ℝ}, (∀ t ∈ Icc 0 b, HasDerivWithinAt f (f' t) (Icc 0 b) t) →
      ∀ x ∈ Ico 0 b, HasDerivWithinAt f (f' x) (Ici x) x := fun hd x hx =>
    ((hd x (Ico_subset_Icc_self hx)).mono (Icc_subset_Icc hx.1 le_rfl)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE hx.2)
  have hψ : ∀ t ∈ Icc 0 b, κ * t ≤ inner ℝ (γ t) (γ' t) := by
    have := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := b)
      (f := fun t => inner ℝ (γ 0) (γ' 0) + κ * t) (f' := fun _ => κ)
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      (fun x _ => ((hasDerivAt_id x).const_mul κ |>.const_add _).hasDerivWithinAt |>.congr_deriv
        (by ring))
      (B := fun s => inner ℝ (γ s) (γ' s)) (by norm_num)
      (fun s hs => (hψd s hs).continuousWithinAt) (right hψd) (fun x hx => hφ'' x
        (Ico_subset_Icc_self hx))
    intro t ht; have := this ht; linarith
  -- `‖γ‖² ≥ ‖γ 0‖² + κ t²`
  have hnd : ∀ t ∈ Icc 0 b, HasDerivWithinAt (fun s => ‖γ s‖ ^ 2)
      (2 * inner ℝ (γ t) (γ' t)) (Icc 0 b) t := fun t ht => (hγ t ht).norm_sq
  have := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := b)
    (f := fun t => ‖γ 0‖ ^ 2 + κ * t ^ 2) (f' := fun t => 2 * κ * t)
    (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow 2)))
    (fun x _ => (((hasDerivAt_pow 2 x).const_mul κ).const_add _).hasDerivWithinAt |>.congr_deriv
      (by simp; ring))
    (B := fun s => ‖γ s‖ ^ 2) (by norm_num) (fun s hs => (hnd s hs).continuousWithinAt) (right hnd)
    (fun x hx => by have := hψ x (Ico_subset_Icc_self hx); linarith)
  exact fun t ht => this ht

/-- **First exit through the outer sphere.** A unit-speed flow line of `γ'' = Γ(γ, γ')`
(the flow equation is only required while `(γ, γ')` lies in `shell × closedBall 0 V`) that
starts strictly inside the shell with `⟪γ 0, γ' 0⟫ ≥ 0` reaches `‖γ‖ = R` at a first time
`t₁ ∈ (0, T]`, staying in the shell (outside the sphere of radius `‖γ 0‖`) until then. -/
theorem exists_first_exit_of_flow {T V : ℝ} (hT0 : 0 ≤ T) (hc₀ : 0 < c₀) (hCg : 0 < C_g)
    (hconv : (3 / (2 * c₀)) * M * R < 1)
    (hg_symm : ∀ x ∈ closedBall (0 : E3) R, ∀ u w : E3, g x u w = g x w u)
    (hg_c : ContinuousOn g (closedBall 0 R))
    (hg_d : ∀ x ∈ closedBall (0 : E3) R, ∀ a b : E3,
      HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (closedBall 0 R) x)
    (hg_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : E3, c₀ * ‖w‖ ^ 2 ≤ g x w w)
    (hg_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : E3, g x w w ≤ C_g * ‖w‖ ^ 2)
    (hΓ : ∀ x ∈ outerShell3D r₀ R, ∀ v w : E3, g x (Γ x v) w + koszulForm Dg x v w = 0)
    (hΓ_bd : ∀ x ∈ outerShell3D r₀ R, ∀ v : E3, ‖Γ x v‖ ≤ (3 / 2) * M * ‖v‖ ^ 2 / c₀)
    (hV0 : 0 ≤ V) (hV : 1 < c₀ * V ^ 2)
    (hTlong : R ^ 2 < (1 - (3 / (2 * c₀)) * M * R) / C_g * T ^ 2)
    (hcγ : ContinuousOn γ (Icc 0 T)) (hcγ' : ContinuousOn γ' (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, γ t ∈ outerShell3D r₀ R → ‖γ' t‖ ≤ V →
      HasDerivWithinAt γ (γ' t) (Icc 0 T) t ∧
        HasDerivWithinAt γ' (Γ (γ t) (γ' t)) (Icc 0 T) t)
    (h0 : r₀ < ‖γ 0‖ ∧ ‖γ 0‖ < R) (hunit : g (γ 0) (γ' 0) (γ' 0) = 1)
    (htan : 0 ≤ inner ℝ (γ 0) (γ' 0)) :
    ∃ t₁ ∈ Ioc 0 T, (∀ t ∈ Icc 0 t₁, γ t ∈ outerShell3D r₀ R ∧ ‖γ' t‖ ≤ V ∧ ‖γ 0‖ ≤ ‖γ t‖) ∧
      ‖γ t₁‖ = R ∧ ∀ t ∈ Ico 0 t₁, ‖γ t‖ < R := by
  set κ := (1 - (3 / (2 * c₀)) * M * R) / C_g with hκ
  -- consequences of being good on `Icc 0 b`
  have good : ∀ b ∈ Icc 0 T, (∀ t ∈ Icc 0 b, γ t ∈ outerShell3D r₀ R ∧ ‖γ' t‖ ≤ V) →
      ∀ t ∈ Icc 0 b, ‖γ' t‖ < V ∧ ‖γ 0‖ ^ 2 + κ * t ^ 2 ≤ ‖γ t‖ ^ 2 := by
    intro b hb hG
    have hsub : Icc 0 b ⊆ Icc 0 T := Icc_subset_Icc le_rfl hb.2
    have hγd : ∀ t ∈ Icc 0 b, HasDerivWithinAt γ (γ' t) (Icc 0 b) t := fun t ht =>
      ((hd t (hsub ht) (hG t ht).1 (hG t ht).2).1).mono hsub
    have hγ'd : ∀ t ∈ Icc 0 b, HasDerivWithinAt γ' (Γ (γ t) (γ' t)) (Icc 0 b) t := fun t ht =>
      ((hd t (hsub ht) (hG t ht).1 (hG t ht).2).2).mono hsub
    have hin : ∀ t ∈ Icc 0 b, γ t ∈ outerShell3D r₀ R := fun t ht => (hG t ht).1
    have hsp := speed_const_of_flow hg_symm hg_c hg_d hΓ hin hγd hγ'd
    have hcv := norm_sq_ge_of_flow hc₀ hCg hconv hg_symm hg_c hg_d hg_hi hΓ hΓ_bd hin
      hγd hγ'd hunit htan
    intro t ht
    refine ⟨?_, hcv t ht⟩
    have h1 := hg_lo _ (hin t ht) (γ' t)
    rw [hsp t ht, hunit] at h1
    have : ‖γ' t‖ ^ 2 < V ^ 2 := by
      by_contra hcon; have hcon := not_lt.1 hcon; nlinarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hV0 two_ne_zero).1 this
  -- the bad set
  set Z : Set (E3 × E3) := {z | R ≤ ‖z.1‖ ∨ V ≤ ‖z.2‖ ∨ ‖z.1‖ ≤ r₀} with hZ
  have hZc : IsClosed Z := by
    refine (isClosed_le continuous_const (continuous_norm.comp continuous_fst)).union
      ((isClosed_le continuous_const (continuous_norm.comp continuous_snd)).union
        (isClosed_le (continuous_norm.comp continuous_fst) continuous_const))
  set q : ℝ → E3 × E3 := fun t => (γ t, γ' t)
  have hq : ContinuousOn q (Icc 0 T) := hcγ.prodMk hcγ'
  set H := Icc 0 T ∩ q ⁻¹' Z with hH
  have hHc : IsClosed H := hq.preimage_isClosed_of_isClosed isClosed_Icc hZc
  have h0H : (0 : ℝ) ∉ H := by
    rintro ⟨-, hz⟩
    have hv0 : ‖γ' 0‖ < V := by
      have h1 := hg_lo _ ⟨h0.1.le, h0.2.le⟩ (γ' 0)
      rw [hunit] at h1
      have : ‖γ' 0‖ ^ 2 < V ^ 2 := by by_contra hcon; have hcon := not_lt.1 hcon; nlinarith
      exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hV0 two_ne_zero).1 this
    rcases hz with h | h | h
    · exact absurd h (not_le.2 h0.2)
    · exact absurd h (not_le.2 hv0)
    · exact absurd h (not_le.2 h0.1)
  have hκ0 : 0 < κ := div_pos (by linarith) hCg
  -- if `H` is empty we contradict `hTlong`
  rcases H.eq_empty_or_nonempty with hE | hne
  · exfalso
    have hall : ∀ t ∈ Icc 0 T, γ t ∈ outerShell3D r₀ R ∧ ‖γ' t‖ ≤ V ∧ ‖γ t‖ < R := by
      intro t ht
      have : t ∉ H := hE ▸ notMem_empty t
      simp only [hH, mem_inter_iff, mem_preimage, hZ, mem_ofPred_eq, not_and, not_or,
        not_le] at this
      obtain ⟨h1, h2, h3⟩ := this ht
      exact ⟨⟨h3.le, h1.le⟩, h2.le, h1⟩
    have := (good T ⟨hT0, le_rfl⟩ (fun t ht => ⟨(hall t ht).1, (hall t ht).2.1⟩) T
      ⟨hT0, le_rfl⟩).2
    have hRT := (hall T ⟨hT0, le_rfl⟩).2.2
    have : ‖γ T‖ ^ 2 < R ^ 2 := by
      have := norm_nonneg (γ T); nlinarith
    nlinarith [sq_nonneg ‖γ 0‖]
  -- first hitting time
  have hbdd : BddBelow H := ⟨0, fun t ht => ht.1.1⟩
  set t₁ := sInf H with ht₁
  have ht₁H : t₁ ∈ H := hHc.csInf_mem hne hbdd
  have ht₁0 : 0 < t₁ := by
    rcases (ht₁H.1.1).lt_or_eq with h | h
    · exact h
    · exact absurd (h ▸ ht₁H) h0H
  have hbefore : ∀ t ∈ Ico 0 t₁, γ t ∈ outerShell3D r₀ R ∧ ‖γ' t‖ ≤ V ∧ ‖γ t‖ < R := by
    intro t ht
    have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.le.trans ht₁H.1.2⟩
    have hnot : t ∉ H := fun h => absurd (csInf_le hbdd h) (not_le.2 ht.2)
    simp only [hH, mem_inter_iff, mem_preimage, hZ, mem_ofPred_eq, not_and, not_or,
      not_le] at hnot
    obtain ⟨h1, h2, h3⟩ := hnot htT
    exact ⟨⟨h3.le, h1.le⟩, h2.le, h1⟩
  -- closedness gives the endpoint
  set Sg : Set (E3 × E3) := {z | r₀ ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ V}
  have hSg : IsClosed Sg :=
    (isClosed_le continuous_const (continuous_norm.comp continuous_fst)).inter
      ((isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
        (isClosed_le (continuous_norm.comp continuous_snd) continuous_const))
  have hend : q t₁ ∈ Sg := by
    have hcw : ContinuousWithinAt q (Ico 0 t₁) t₁ :=
      (hq t₁ ht₁H.1).mono (fun t ht => ⟨ht.1, ht.2.le.trans ht₁H.1.2⟩)
    have hcl : t₁ ∈ closure (Ico 0 t₁) := by
      rw [closure_Ico ht₁0.ne]; exact ⟨ht₁0.le, le_rfl⟩
    have := hcw.mem_closure_image hcl
    refine hSg.closure_subset_iff.2 ?_ this
    rintro _ ⟨t, ht, rfl⟩
    have := hbefore t ht
    exact ⟨this.1.1, this.1.2, this.2.1⟩
  have hG : ∀ t ∈ Icc 0 t₁, γ t ∈ outerShell3D r₀ R ∧ ‖γ' t‖ ≤ V := by
    intro t ht
    rcases ht.2.lt_or_eq with h | h
    · have := hbefore t ⟨ht.1, h⟩; exact ⟨this.1, this.2.1⟩
    · rw [h]; exact ⟨⟨hend.1, hend.2.1⟩, hend.2.2⟩
  have hgood := good t₁ ht₁H.1 hG
  refine ⟨t₁, ⟨ht₁0, ht₁H.1.2⟩, fun t ht => ⟨(hG t ht).1, (hG t ht).2, ?_⟩, ?_,
    fun t ht => (hbefore t ht).2.2⟩
  · have h2 := (hgood t ht).2
    have : ‖γ 0‖ ^ 2 ≤ ‖γ t‖ ^ 2 := by nlinarith [sq_nonneg t]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  · have hz := ht₁H.2
    have hv := (hgood t₁ ⟨ht₁0.le, le_rfl⟩).1
    have hr := (hgood t₁ ⟨ht₁0.le, le_rfl⟩).2
    rcases hz with h | h | h
    · exact le_antisymm hend.2.1 h
    · exact absurd h (not_le.2 hv)
    · exfalso
      have : ‖γ 0‖ ^ 2 ≤ ‖γ t₁‖ ^ 2 := by nlinarith [sq_nonneg t₁]
      have := (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
      linarith [h0.1]

end Flow


end Part6

section Part7


variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {R c₀ : ℝ}

/-- The Koszul form is even in `v`. -/
lemma koszulForm_neg {x : E3}
    (hsl : ∀ a a' b : E3, Dg x (a - a') b = Dg x a b - Dg x a' b)
    (hsr : ∀ a b b' : E3, Dg x a (b - b') = Dg x a b - Dg x a b') (v w : E3) :
    koszulForm Dg x (-v) w = koszulForm Dg x v w := by
  have h0 : ∀ b, Dg x 0 b = 0 := fun b => by
    have := hsl 0 0 b; rw [sub_self, sub_self] at this; exact this
  have hn : ∀ b, Dg x (-v) b = -Dg x v b := fun b => by
    have := hsl 0 v b; rwa [zero_sub, h0, zero_sub] at this
  have h0' : ∀ a, Dg x a 0 = 0 := fun a => by
    have := hsr a 0 0; rw [sub_self, sub_self] at this; exact this
  have hn' : ∀ a, Dg x a (-v) = -Dg x a v := fun a => by
    have := hsr a 0 v; rwa [zero_sub, h0', zero_sub] at this
  simp only [koszulForm, hn, hn', neg_apply, map_neg]; ring

/-- Uniqueness for a coercive form: `g x a = g x b` forces `a = b`. -/
lemma eq_of_coercive {x a b : E3} (hc₀ : 0 < c₀) (hco : ∀ w, c₀ * ‖w‖ ^ 2 ≤ g x w w)
    (h : ∀ w, g x a w = g x b w) : a = b := by
  have := hco (a - b)
  have e : g x (a - b) (a - b) = 0 := by
    rw [(g x).map_sub a b, sub_apply, h, sub_self]
  rw [e] at this
  have : ‖a - b‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (a - b)]))


/-- A non-radial `g`-geodesic on `Icc (-tm) tp` (`0 < tm, tp`) in `outerShell3D r₀ R`, tangent at
`t = 0` to the sphere of radius `‖γ 0‖`, exiting `S²_R` FORWARD at `tp` and BACKWARD at `-tm`,
strictly inside the ball in between. The exit times may differ. -/
structure IsTwoSidedGrazingGeodesic3D (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ)
    (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (γ γ' γ'' : ℝ → E3) (r₀ R tm tp : ℝ) : Prop where
  htm : 0 < tm
  htp : 0 < tp
  in_shell : ∀ t ∈ Icc (-tm) tp, γ t ∈ outerShell3D r₀ R
  hasDeriv_γ : ∀ t ∈ Icc (-tm) tp, HasDerivWithinAt γ (γ' t) (Icc (-tm) tp) t
  hasDeriv_γ' : ∀ t ∈ Icc (-tm) tp, HasDerivWithinAt γ' (γ'' t) (Icc (-tm) tp) t
  cont_γ' : ContinuousOn γ' (Icc (-tm) tp)
  cont_γ'' : ContinuousOn γ'' (Icc (-tm) tp)
  ode : ∀ t ∈ Icc (-tm) tp, ∀ w : E3, g (γ t) (γ'' t) w + koszulForm Dg (γ t) (γ' t) w = 0
  tan_zero : inner ℝ (γ 0) (γ' 0) = 0
  bdry_pos : ‖γ tp‖ = R
  bdry_neg : ‖γ (-tm)‖ = R
  interior : ∀ t ∈ Ioo (-tm) tp, ‖γ t‖ < R

/-- **Bridge:** with EQUAL exit times the two-sided geodesic is a
`IsNonRadialGrazingGeodesic3D` (the symmetric structure of `NC-5`). -/
theorem IsTwoSidedGrazingGeodesic3D.toSymmetric {γ γ' γ'' : ℝ → E3} {r₀ τ : ℝ}
    (h : IsTwoSidedGrazingGeodesic3D g Dg γ γ' γ'' r₀ R τ τ) :
    IsNonRadialGrazingGeodesic3D g Dg γ γ' γ'' r₀ R τ :=
  { hτ := h.htp, in_shell := h.in_shell, hasDeriv_γ := h.hasDeriv_γ,
    hasDeriv_γ' := h.hasDeriv_γ', cont_γ' := h.cont_γ', cont_γ'' := h.cont_γ'', ode := h.ode,
    tan_zero := h.tan_zero, bdry_pos := h.bdry_pos, bdry_neg := h.bdry_neg }

/-- Components of the derivative of a curve in `E3 × E3`. -/
lemma hasDerivWithinAt_prod_parts {α : ℝ → E3 × E3} {a b : E3} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt α (a, b) s t) :
    HasDerivWithinAt (fun r => (α r).1) a s t ∧ HasDerivWithinAt (fun r => (α r).2) b s t :=
  ⟨(hasFDerivAt_fst (p := α t) (𝕜 := ℝ)).comp_hasDerivWithinAt t h,
   (hasFDerivAt_snd (p := α t) (𝕜 := ℝ)).comp_hasDerivWithinAt t h⟩


/-- **Existence of two-sided grazing geodesics (Picard–Lindelöf).** For a non-radial `C¹` SPD
metric on `outerShell3D r₀ R` that is Lipschitz with a Lipschitz derivative there, and the convexity
condition `(3 / (2 c₀)) M R < 1` of `NC-5`, every unit tangent vector `v₀` at a point `x₀` with
`r₀ < ‖x₀‖ < R` and `⟪x₀, v₀⟫ = 0` launches a geodesic that stays in the shell and exits `S²_R`
forward at some `tp > 0` and backward at some `-tm < 0`. -/
theorem exists_twoSided_grazing_geodesic_3D {r₀ C_g M Lg L : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀)
    (hCg : 0 < C_g) (hM0 : 0 ≤ M) (hLg : 0 ≤ Lg) (hL0 : 0 ≤ L)
    (hconv : (3 / (2 * c₀)) * M * R < 1)
    (hg_symm : ∀ x ∈ closedBall (0 : E3) R, ∀ u w : E3, g x u w = g x w u)
    (hg_c : ContinuousOn g (closedBall 0 R))
    (hg_d : ∀ x ∈ closedBall (0 : E3) R, ∀ a b : E3,
      HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (closedBall 0 R) x)
    (hg_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : E3, c₀ * ‖w‖ ^ 2 ≤ g x w w)
    (hg_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : E3, g x w w ≤ C_g * ‖w‖ ^ 2)
    (hDg_bd : ∀ x ∈ outerShell3D r₀ R, ∀ u v w : E3, |Dg x u v w| ≤ M * ‖u‖ * ‖v‖ * ‖w‖)
    (hg_lip : ∀ x ∈ outerShell3D r₀ R, ∀ y ∈ outerShell3D r₀ R, ‖g x - g y‖ ≤ Lg * ‖x - y‖)
    (hDg_lip : ∀ x ∈ outerShell3D r₀ R, ∀ y ∈ outerShell3D r₀ R, ∀ u v w : E3,
      |Dg x u v w - Dg y u v w| ≤ L * ‖x - y‖ * ‖u‖ * ‖v‖ * ‖w‖)
    {x₀ v₀ : E3} (h0 : r₀ < ‖x₀‖ ∧ ‖x₀‖ < R) (htan : inner ℝ x₀ v₀ = 0)
    (hunit : g x₀ v₀ v₀ = 1) :
    ∃ (γ γ' γ'' : ℝ → E3) (tm tp : ℝ), IsTwoSidedGrazingGeodesic3D g Dg γ γ' γ'' r₀ R tm tp ∧
      γ 0 = x₀ ∧ γ' 0 = v₀ := by
  set K := outerShell3D r₀ R with hKdef
  have hK : K ⊆ closedBall (0 : E3) R := fun x hx => mem_closedBall_zero_iff.2 hx.2
  set Γ := christoffel g Dg with hΓdef
  have hΓ : ∀ x ∈ K, ∀ v w : E3, g x (Γ x v) w + koszulForm Dg x v w = 0 := fun x hx v w =>
    christoffel_spec hR hg_d hc₀ (hK hx) (hg_lo x hx) v w
  have hΓ_bd : ∀ x ∈ K, ∀ v : E3, ‖Γ x v‖ ≤ (3 / 2) * M * ‖v‖ ^ 2 / c₀ := fun x hx v =>
    norm_christoffel_le hR hg_d hc₀ hM0 hDg_bd (hK hx) hx (hg_lo x hx) v
  have hsl : ∀ x ∈ K, ∀ a a' b : E3, Dg x (a - a') b = Dg x a b - Dg x a' b :=
    fun x hx => Dg_sub_left hR hg_d (hK hx)
  have hsr : ∀ x ∈ K, ∀ a b b' : E3, Dg x a (b - b') = Dg x a b - Dg x a b' :=
    fun x hx => Dg_sub_right hR hg_d (hK hx)
  have hΓneg : ∀ x ∈ K, ∀ v : E3, Γ x (-v) = Γ x v := fun x hx v =>
    eq_of_coercive hc₀ (hg_lo x hx) fun w => by
      have h1 := hΓ x hx (-v) w
      have h2 := hΓ x hx v w
      rw [koszulForm_neg (hsl x hx) (hsr x hx)] at h1
      linarith
  -- the speed cap and the field
  set V := Real.sqrt (2 / c₀) with hVdef
  have hV0 : 0 ≤ V := Real.sqrt_nonneg _
  have hV : 1 < c₀ * V ^ 2 := by
    rw [hVdef, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hc₀.ne']; norm_num
  set S : Set (E3 × E3) := K ×ˢ closedBall (0 : E3) V with hSdef
  set F : E3 × E3 → E3 × E3 := fun p => (p.2, Γ p.1 p.2) with hFdef
  set LΓ := ((3 / 2 * L * V ^ 2 + 3 * M * V) + Lg * ((3 / 2) * M * V ^ 2 / c₀)) / c₀
  have hLΓ : 0 ≤ LΓ := by positivity
  have hΓl : ∀ p ∈ S, ∀ q ∈ S, dist (Γ p.1 p.2) (Γ q.1 q.2) ≤ LΓ * dist p q :=
    fun p hp q hq => dist_christoffel_le hR hg_d hK hc₀ hg_lo hLg hM0 hL0 hg_lip hDg_bd hDg_lip
      hp hq
  have hFl : LipschitzOnWith (Real.toNNReal (max 1 LΓ)) F S := by
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
    rw [Real.coe_toNNReal _ (le_max_of_le_left zero_le_one), Prod.dist_eq]
    refine max_le ?_ ?_
    · exact (Prod.dist_eq (x := p) (y := q) ▸ le_max_right _ _ : dist p.2 q.2 ≤ dist p q).trans
        (le_mul_of_one_le_left dist_nonneg (le_max_left _ _))
    · exact (hΓl p hp q hq).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  have hFb : ∀ p ∈ S, ‖F p‖ ≤ max V ((3 / 2) * M * V ^ 2 / c₀) := by
    intro p hp
    have hv := mem_closedBall_zero_iff.1 hp.2
    refine (norm_prod_le_iff.2 ⟨hv.trans (le_max_left _ _), ?_⟩)
    refine (hΓ_bd p.1 hp.1 p.2).trans ((?_ : _ ≤ (3 / 2) * M * V ^ 2 / c₀).trans
      (le_max_right _ _))
    gcongr
  obtain ⟨G, hGF, ⟨KG, hGl⟩, ⟨MG, hGb⟩⟩ := exists_lipschitz_bounded_extension hFl hFb
  -- the time horizon
  set κ := (1 - (3 / (2 * c₀)) * M * R) / C_g with hκ
  have hκ0 : 0 < κ := div_pos (by linarith) hCg
  set T := (R + 1) / Real.sqrt κ with hTdef
  have hT0 : 0 ≤ T := by positivity
  have hTlong : R ^ 2 < κ * T ^ 2 := by
    rw [hTdef, div_pow, Real.sq_sqrt hκ0.le, mul_div_cancel₀ _ hκ0.ne']; nlinarith
  obtain ⟨α, hα0, hαd⟩ := exists_solution_Icc_of_lipschitz_bounded hGl hGb (x₀, v₀) hT0
  have hαc : ContinuousOn α (Icc (-T) T) := fun t ht => (hαd t ht).continuousWithinAt
  have hαF : ∀ t ∈ Icc (-T) T, α t ∈ S → HasDerivWithinAt α (F (α t)) (Icc (-T) T) t :=
    fun t ht hS => (hGF hS) ▸ hαd t ht
  have hsubF : Icc (0 : ℝ) T ⊆ Icc (-T) T := Icc_subset_Icc (by linarith) le_rfl
  have hmemS : ∀ {x v : E3}, x ∈ K → ‖v‖ ≤ V → (x, v) ∈ S := fun hx hv =>
    ⟨hx, mem_closedBall_zero_iff.2 hv⟩
  -- forward exit
  obtain ⟨tp, htpT, hfG, hfR, hfin⟩ := exists_first_exit_of_flow (Γ := Γ) (γ := fun t => (α t).1)
    (γ' := fun t => (α t).2) (T := T) (V := V) hT0 hc₀ hCg hconv hg_symm hg_c hg_d hg_lo hg_hi
    hΓ hΓ_bd hV0 hV hTlong
    (fun t ht => (continuous_fst.continuousAt.comp_continuousWithinAt (hαc t (hsubF ht))).mono
      hsubF)
    (fun t ht => (continuous_snd.continuousAt.comp_continuousWithinAt (hαc t (hsubF ht))).mono
      hsubF)
    (fun t ht hx hv => hasDerivWithinAt_prod_parts
      ((hαF t (hsubF ht) (hmemS hx hv)).mono hsubF))
    (by simpa [hα0] using h0) (by simpa [hα0] using hunit) (by simp [hα0, htan])
  -- backward exit, by time reversal
  have hnegmap : MapsTo (fun t : ℝ => -t) (Icc (0 : ℝ) T) (Icc (-T) T) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hβd : ∀ t ∈ Icc (0 : ℝ) T, α (-t) ∈ S →
      HasDerivWithinAt (fun r => α (-r)) (-(F (α (-t)))) (Icc 0 T) t := by
    intro t ht hS
    have h1 := (hαF (-t) (hnegmap ht) hS).scomp t (hasDerivWithinAt_neg (x := t) (s := Icc 0 T))
      hnegmap
    rw [show (fun r => α (-r)) = α ∘ Neg.neg from rfl,
      show -(F (α (-t))) = (-1 : ℝ) • F (α (-t)) by simp]
    exact h1
  obtain ⟨tm, htmT, hbG, hbR, hbin⟩ := exists_first_exit_of_flow (Γ := Γ)
    (γ := fun t => (α (-t)).1) (γ' := fun t => -(α (-t)).2) (T := T) (V := V) hT0 hc₀ hCg
    hconv hg_symm hg_c hg_d hg_lo hg_hi hΓ hΓ_bd hV0 hV hTlong
    (fun t ht => continuous_fst.continuousAt.comp_continuousWithinAt
      ((hαc (-t) (hnegmap ht)).comp (continuous_neg.continuousWithinAt) hnegmap))
    (fun t ht => (continuous_snd.neg).continuousAt.comp_continuousWithinAt
      ((hαc (-t) (hnegmap ht)).comp (continuous_neg.continuousWithinAt) hnegmap))
    (fun t ht hx hv => by
      have hS : α (-t) ∈ S := hmemS hx (by simpa using hv)
      obtain ⟨d1, d2⟩ := hasDerivWithinAt_prod_parts (hβd t ht hS)
      refine ⟨d1, ?_⟩
      have := d2.neg
      simp only [neg_neg, hFdef] at this
      rw [hΓneg _ hx]
      exact this)
    (by simpa [hα0] using h0) (by simpa [hα0] using hunit) (by simp [hα0, htan])
  -- assemble
  have hI : Icc (-tm) tp ⊆ Icc (-T) T := Icc_subset_Icc (by linarith [htmT.2]) htpT.2
  have hinS : ∀ t ∈ Icc (-tm) tp, α t ∈ S := by
    intro t ht
    rcases le_or_gt 0 t with h | h
    · obtain ⟨h1, h2, -⟩ := hfG t ⟨h, ht.2⟩; exact hmemS h1 h2
    · obtain ⟨h1, h2, -⟩ := hbG (-t) ⟨by linarith, by linarith [ht.1]⟩
      simp only [neg_neg, norm_neg] at h1 h2
      exact hmemS h1 h2
  have hd : ∀ t ∈ Icc (-tm) tp, HasDerivWithinAt α (F (α t)) (Icc (-tm) tp) t :=
    fun t ht => (hαF t (hI ht) (hinS t ht)).mono hI
  have hΓc : ContinuousOn (fun p : E3 × E3 => Γ p.1 p.2) S := by
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal LΓ) fun p hp q hq => ?_).continuousOn
    rw [Real.coe_toNNReal _ hLΓ]; exact hΓl p hp q hq
  refine ⟨fun t => (α t).1, fun t => (α t).2, fun t => Γ (α t).1 (α t).2, tm, tp,
    { htm := htmT.1, htp := htpT.1
      in_shell := fun t ht => (hinS t ht).1
      hasDeriv_γ := fun t ht => (hasDerivWithinAt_prod_parts (hd t ht)).1
      hasDeriv_γ' := fun t ht => (hasDerivWithinAt_prod_parts (hd t ht)).2
      cont_γ' := fun t ht => (hasDerivWithinAt_prod_parts (hd t ht)).2.continuousWithinAt
      cont_γ'' := hΓc.comp (hαc.mono hI) hinS
      ode := fun t ht w => hΓ _ (hinS t ht).1 _ w
      tan_zero := by simp [hα0, htan]
      bdry_pos := hfR
      bdry_neg := hbR
      interior := fun t ht => by
        rcases le_or_gt 0 t with h | h
        · exact hfin t ⟨h, ht.2⟩
        · have := hbin (-t) ⟨by linarith, by linarith [ht.1]⟩
          simpa only [neg_neg] using this }, by simp [hα0], by simp [hα0]⟩


/-- **Non-vacuity smoke test**: for the Euclidean metric on `outerShell3D (1/4) 1`, the
tangent data `x₀ = (1/2) e₀`, `v₀ = e₁` launches a two-sided grazing geodesic. -/
theorem exists_twoSided_grazing_geodesic_euclidean_3D :
    ∃ (γ γ' γ'' : ℝ → E3) (tm tp : ℝ),
      IsTwoSidedGrazingGeodesic3D (fun _ => innerSL ℝ) (fun _ _ _ => 0) γ γ' γ'' (1 / 4) 1 tm tp ∧
        γ 0 = EuclideanSpace.single 0 (1 / 2) ∧ γ' 0 = EuclideanSpace.single 1 1 := by
  refine exists_twoSided_grazing_geodesic_3D (R := 1) (c₀ := 1) (C_g := 1) (M := 0) (Lg := 0)
    (L := 0) one_pos one_pos one_pos le_rfl le_rfl le_rfl (by norm_num)
    (fun _ _ u w => by rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_comm])
    continuousOn_const
    (fun _ _ _ _ => hasFDerivWithinAt_const _ _ _)
    (fun _ _ w => by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul])
    (fun _ _ w => by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul])
    (fun _ _ _ _ _ => by simp)
    (fun _ _ _ _ => by
      rw [zero_mul]; exact ContinuousLinearMap.opNorm_le_bound _ le_rfl fun x => by simp)
    (fun _ _ _ _ _ _ _ => by simp)
    ⟨?_, ?_⟩ ?_ ?_
  · rw [PiLp.norm_single]; norm_num
  · rw [PiLp.norm_single]; norm_num
  · rw [EuclideanSpace.inner_single_left]; simp
  · rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]; simp

end Part7

end MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
