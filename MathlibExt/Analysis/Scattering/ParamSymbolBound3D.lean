/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FrameVariationSymbol3D
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Parameter derivatives of the frozen normal symbol are `O(⟨ζ⟩⁻¹)` (tensor rigidity, E_frame)

This file discharges the named hypothesis `ParamSymbolBound` of
`MathlibExt.Analysis.Scattering.FrameVariationSymbol3D` on the parameter set of the handoff
`herglotz-d1/t3-scat-eframe/HANDOFF_SYMBOL.md`:

  `paramSet F_lo F_hi κ_min κ_max = {q | F_lo < q 0 < F_hi, F_lo < q 1 < F_hi,`
  `  ∀ θ, κ_min < bendForm (q 2) (q 3) (q 4) (cos θ) (sin θ) < κ_max}`.

For `0 < S`, `χ` continuous, `0 < F_lo` and `0 < κ_min ≤ κ_max`, every parameter derivative of
order `≤ 3` of `q ↦ symP S χ q ζ i j` is bounded by `C / √(1 + ‖ζ‖²)` on that set, with `C`
independent of `ζ`, `i`, `j` and `q`.

## Route

* `symP = ∫_{(0, 2π]} W · R`, with `W` the bend weight (no `ζ`) and `R` the Gaussian times the two
  ray vectors. Derivatives pass under the integral (`norm_iteratedFDeriv_setIntegral_le`).
* Leibniz splits `W · R`. `W` is `C³` in `(F_w, κ)` (`contDiff_chiPsi`) and bounded with its
  derivatives by compactness (`Wc_deriv_bound`).
* `R` is real-analytic in `q`, so its derivatives are symmetric, and polarization (`polar_le`,
  constant `6` for order `≤ 3`) reduces them to derivatives along one line. Along a line, `R` is the
  restriction of an explicit holomorphic function `Rext` on a disc of radius `2ρ`,
  `ρ = min (F_lo / 32) (κ_min / 64)`; one-variable Cauchy estimates (`norm_iteratedFDeriv_diag_le`)
  and the sup bound `norm_Rext_le` give, at each direction `θ`, a majorant
  `(1 / ‖z‖) exp (-(F / 8κ_max) (p_θ / ‖z‖)²)` times a constant (`RrS_deriv_le`).
* The θ-integral of that majorant is `≤ C / √(F² + |ζ|²)` (the lemma
  `integral_exp_neg_linear_sq_le`, copied with its two helpers from the private lemmas of
  `ScatteringTensorFrozenKernel3D`, #1689).

## Main results

* `paramSet`, `isOpen_paramSet`, `convex_paramSet`.
* `exists_paramSymbolBound`: `∃ C, ParamSymbolBound S χ (paramSet F_lo F_hi κ_min κ_max) C`.

The method (complexify in the parameters, then Cauchy estimates and a Gaussian
integral over directions) is the standard one behind the scattering calculus used by P. Stefanov,
G. Uhlmann and A. Vasy, *Local and global boundary rigidity and the geodesic X-ray transform in
the normal gauge*, J. Anal. Math. 136 (2018). No mathematical novelty is claimed; as far as we
know this is the first machine-checked form of this symbol estimate.
-/

@[expose] public section

open Real MeasureTheory Metric
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D
open MathlibExt.Analysis.Scattering.FrameVariationSymbol3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ParamSymbolBound3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

abbrev P5 := Fin 5 → ℝ

section Generic

variable {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Iterated derivative of `f` composed with an affine map, for `f` smooth on an open set. -/
theorem iteratedFDeriv_comp_affine {f : E → F} {O : Set E} (hO : IsOpen O) {n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f O) (L : G →L[ℝ] E) (a : E) {x : G} (hx : L x + a ∈ O) {i : ℕ}
    (hi : (i : WithTop ℕ∞) ≤ n) :
    iteratedFDeriv ℝ i (fun y => f (L y + a)) x =
      (iteratedFDeriv ℝ i f (L x + a)).compContinuousLinearMap (fun _ => L) := by
  set f' : E → F := fun y => f (y + a) with hf'def
  have hO' : IsOpen ((fun y => y + a) ⁻¹' O) := hO.preimage (continuous_id.add continuous_const)
  have hf' : ContDiffOn ℝ n f' ((fun y => y + a) ⁻¹' O) :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn (fun y hy => hy)
  have hO'' : IsOpen (L ⁻¹' ((fun y => y + a) ⁻¹' O)) := hO'.preimage L.continuous
  have key := L.iteratedFDerivWithin_comp_right hf' hO'.uniqueDiffOn hO''.uniqueDiffOn
    (x := x) hx hi
  rw [iteratedFDerivWithin_of_isOpen i hO'' hx, iteratedFDerivWithin_of_isOpen i hO' hx] at key
  have h2 : iteratedFDeriv ℝ i f' (L x) = iteratedFDeriv ℝ i f (L x + a) :=
    iteratedFDeriv_comp_add_right i a (L x)
  rw [h2] at key
  exact key

/-- The diagonal value of the `k`-th derivative is the `k`-th derivative along the line. -/
theorem iteratedFDeriv_diag_eq_line {f : E → F} {O : Set E} (hO : IsOpen O) {n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f O) {q : E} (hq : q ∈ O) (v : E) {k : ℕ}
    (hk : (k : WithTop ℕ∞) ≤ n) :
    iteratedFDeriv ℝ k f q (fun _ => v) = iteratedDeriv k (fun t : ℝ => f (t • v + q)) 0 := by
  set L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hL : ∀ t : ℝ, L t = t • v := fun t => rfl
  have hx : L 0 + q ∈ O := by simpa [hL] using hq
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have := iteratedFDeriv_comp_affine hO hf L q hx hk
  simp only [hL] at this
  rw [this]
  simp [hL]

/-- Real and complex iterated derivatives agree for the restriction of a holomorphic function. -/
theorem iteratedDeriv_ofReal_eq {φ : ℂ → ℂ} {h : ℝ → ℂ} {r : ℝ}
    (hφ : DifferentiableOn ℂ φ (ball 0 r)) (hh : ∀ t : ℝ, |t| < r → h t = φ t) (k : ℕ) :
    ∀ t : ℝ, |t| < r → iteratedDeriv k h t = iteratedDeriv k φ t := by
  have han : AnalyticOnNhd ℂ φ (ball 0 r) := hφ.analyticOnNhd isOpen_ball
  induction k with
  | zero => intro t ht; simpa using hh t ht
  | succ k ih =>
    intro t ht
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : iteratedDeriv k h =ᶠ[nhds t] fun s : ℝ => iteratedDeriv k φ (s : ℂ) := by
      have hopen : IsOpen {s : ℝ | |s| < r} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds ht] with s hs using ih s hs
    rw [hev.deriv_eq]
    have hmem : (t : ℂ) ∈ ball (0 : ℂ) r := by simpa [mem_ball_zero_iff, Complex.norm_real] using ht
    have hd : DifferentiableAt ℂ (iteratedDeriv k φ) (t : ℂ) := by
      rw [iteratedDeriv_eq_iterate]
      exact ((han.iterated_deriv k) _ hmem).differentiableAt
    exact hd.hasDerivAt.comp_ofReal.deriv

/-- Diagonal Cauchy estimate along a line, from a holomorphic extension of the line restriction. -/
theorem norm_iteratedFDeriv_diag_le {f : E → ℂ} {O : Set E} (hO : IsOpen O) {n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f O) {q : E} (hq : q ∈ O) (v : E) {k : ℕ}
    (hk : (k : WithTop ℕ∞) ≤ n) {φ : ℂ → ℂ} {ρ M : ℝ} (hρ : 0 < ρ)
    (hφ : DifferentiableOn ℂ φ (ball 0 (2 * ρ)))
    (hagree : ∀ t : ℝ, |t| < 2 * ρ → f (t • v + q) = φ t)
    (hM : ∀ τ ∈ sphere (0 : ℂ) ρ, ‖φ τ‖ ≤ M) :
    ‖iteratedFDeriv ℝ k f q (fun _ => v)‖ ≤ k.factorial * M / ρ ^ k := by
  rw [iteratedFDeriv_diag_eq_line hO hf hq v hk,
    iteratedDeriv_ofReal_eq hφ hagree k 0 (by simp; linarith)]
  have hdcc : DiffContOnCl ℂ φ (ball (0 : ℂ) ρ) :=
    hφ.diffContOnCl_ball (closedBall_subset_ball (by linarith))
  simpa using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hρ hdcc hM

/-- Scaling: a unit bound for a multilinear map gives the operator-norm bound. -/
theorem opNorm_le_of_unit {k : ℕ} (A : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℂ)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ m : Fin k → E, (∀ i, ‖m i‖ ≤ 1) → ‖A m‖ ≤ c) : ‖A‖ ≤ c := by
  refine A.opNorm_le_bound hc fun m => ?_
  by_cases hz : ∃ i, m i = 0
  · obtain ⟨i, hi⟩ := hz
    rw [A.map_coord_zero i hi, norm_zero]
    exact mul_nonneg hc (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  push Not at hz
  set u : Fin k → E := fun i => ‖m i‖⁻¹ • m i
  have hu : ∀ i, ‖u i‖ ≤ 1 := fun i => by
    simp only [u, norm_smul, norm_inv, norm_norm]
    rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 (hz i))]
  have hm : m = fun i => ‖m i‖ • u i := by
    funext i; simp only [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hz i)), one_smul]
  have : A m = (∏ i, ‖m i‖) • A u := by
    conv_lhs => rw [hm]
    exact A.map_smul_univ _ _
  rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ =>
    norm_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (h u hu) (Finset.prod_nonneg fun _ _ => norm_nonneg _)

/-- A unit diagonal bound is homogeneous. -/
theorem diag_homog {k : ℕ} (A : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℂ) {B : ℝ}
    (h : ∀ v : E, ‖v‖ ≤ 1 → ‖A (fun _ => v)‖ ≤ B) (v : E) :
    ‖A (fun _ => v)‖ ≤ B * ‖v‖ ^ k := by
  by_cases hv : v = 0
  · subst hv
    cases k with
    | zero => simpa using h 0 (by simp)
    | succ k =>
      rw [A.map_coord_zero 0 rfl]; simp
  set u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ ≤ 1 := by
    simp only [u, norm_smul, norm_inv, norm_norm]
    rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  have hvu : (fun _ : Fin k => v) = fun _ => ‖v‖ • u := by
    funext _; simp only [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]
  rw [hvu, A.map_smul_univ, norm_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right (h u hu) (by positivity)

/-- Polarization for a symmetric biadditive, homogeneous function. -/
theorem bilin_polar {T : E → E → ℂ} (hadd : ∀ a b c, T (a + b) c = T a c + T b c)
    (hsub : ∀ a b c, T (a - b) c = T a c - T b c) (hsmul : ∀ (r : ℝ) a b, T (r • a) b = r * T a b)
    (hsymm : ∀ a b, T a b = T b a) {B : ℝ}
    (hB : ∀ x, ‖x‖ ≤ 1 → ‖T x x‖ ≤ B) {u v : E} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖T u v‖ ≤ 2 * B := by
  have hadd' : ∀ a b c, T c (a + b) = T c a + T c b := fun a b c => by
    rw [hsymm, hadd, hsymm a, hsymm b]
  have hsub' : ∀ a b c, T c (a - b) = T c a - T c b := fun a b c => by
    rw [hsymm, hsub, hsymm a, hsymm b]
  have hsmul' : ∀ (r : ℝ) a b, T a (r • b) = r * T a b := fun r a b => by
    rw [hsymm, hsmul, hsymm]
  have hid : T (u + v) (u + v) - T (u - v) (u - v) = 4 * T u v := by
    rw [hadd, hadd', hadd', hsub, hsub', hsub', hsymm v u]; ring
  have hhalf : ∀ z : E, T z z = 4 * T ((1 / 2 : ℝ) • z) ((1 / 2 : ℝ) • z) := fun z => by
    rw [hsmul, hsmul']; push_cast; ring
  have h1 : ‖(1 / 2 : ℝ) • (u + v)‖ ≤ 1 := by
    rw [norm_smul]; have := norm_add_le u v; norm_num; linarith
  have h2 : ‖(1 / 2 : ℝ) • (u - v)‖ ≤ 1 := by
    rw [norm_smul]; have := norm_sub_le u v; norm_num; linarith
  have h4 : ‖(4 : ℂ) * T u v‖ ≤ 8 * B := by
    rw [← hid, hhalf (u + v), hhalf (u - v), ← mul_sub, norm_mul]
    have e1 := hB _ h1
    have e2 := hB _ h2
    have h3 := norm_sub_le (T ((1 / 2 : ℝ) • (u + v)) ((1 / 2 : ℝ) • (u + v)))
      (T ((1 / 2 : ℝ) • (u - v)) ((1 / 2 : ℝ) • (u - v)))
    have h44 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [h44]
    linarith
  rw [norm_mul] at h4
  have h44 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h44] at h4
  linarith

section Polar

variable (A : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℂ)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma v3 (a b c : E) (x : E) :
    (Function.update ![a, b, c] 0 x = ![x, b, c]) ∧ (Function.update ![a, b, c] 1 x = ![a, x, c]) ∧
      (Function.update ![a, b, c] 2 x = ![a, b, x]) := by
  refine ⟨?_, ?_, ?_⟩ <;> (funext i; fin_cases i <;> simp)

private lemma add0 (a b c d : E) : A ![a + b, c, d] = A ![a, c, d] + A ![b, c, d] := by
  have := A.map_update_add ![a, c, d] 0 a b
  simpa [(v3 a c d _).1] using this
private lemma add1 (a b c d : E) : A ![c, a + b, d] = A ![c, a, d] + A ![c, b, d] := by
  have := A.map_update_add ![c, a, d] 1 a b
  simpa [(v3 c a d _).2.1] using this
private lemma add2 (a b c d : E) : A ![c, d, a + b] = A ![c, d, a] + A ![c, d, b] := by
  have := A.map_update_add ![c, d, a] 2 a b
  simpa [(v3 c d a _).2.2] using this
private lemma sub0 (a b c d : E) : A ![a - b, c, d] = A ![a, c, d] - A ![b, c, d] := by
  have := A.map_update_sub ![a, c, d] 0 a b
  simpa [(v3 a c d _).1] using this
private lemma sub1 (a b c d : E) : A ![c, a - b, d] = A ![c, a, d] - A ![c, b, d] := by
  have := A.map_update_sub ![c, a, d] 1 a b
  simpa [(v3 c a d _).2.1] using this
private lemma sub2 (a b c d : E) : A ![c, d, a - b] = A ![c, d, a] - A ![c, d, b] := by
  have := A.map_update_sub ![c, d, a] 2 a b
  simpa [(v3 c d a _).2.2] using this
private lemma smul0 (r : ℝ) (a c d : E) : A ![r • a, c, d] = r * A ![a, c, d] := by
  have := A.map_update_smul ![a, c, d] 0 r a
  simpa [(v3 a c d _).1, Complex.real_smul] using this
private lemma smul1 (r : ℝ) (a c d : E) : A ![c, r • a, d] = r * A ![c, a, d] := by
  have := A.map_update_smul ![c, a, d] 1 r a
  simpa [(v3 c a d _).2.1, Complex.real_smul] using this
private lemma smul2 (r : ℝ) (a c d : E) : A ![c, d, r • a] = r * A ![c, d, a] := by
  have := A.map_update_smul ![c, d, a] 2 r a
  simpa [(v3 c d a _).2.2, Complex.real_smul] using this

private lemma perm3 (hsym : ∀ (m : Fin 3 → E) (σ : Equiv.Perm (Fin 3)), A (m ∘ σ) = A m)
    (a b c : E) : A ![b, a, c] = A ![a, b, c] ∧ A ![a, c, b] = A ![a, b, c] ∧
      A ![c, b, a] = A ![a, b, c] := by
  refine ⟨?_, ?_, ?_⟩
  · have := hsym ![a, b, c] (Equiv.swap 0 1)
    rw [← this]; congr 1; funext i; fin_cases i <;> rfl
  · have := hsym ![a, b, c] (Equiv.swap 1 2)
    rw [← this]; congr 1; funext i; fin_cases i <;> rfl
  · have := hsym ![a, b, c] (Equiv.swap 0 2)
    rw [← this]; congr 1; funext i; fin_cases i <;> rfl

theorem polar3 (hsym : ∀ (m : Fin 3 → E) (σ : Equiv.Perm (Fin 3)), A (m ∘ σ) = A m) {B : ℝ}
    (hB : ∀ v : E, ‖v‖ ≤ 1 → ‖A (fun _ => v)‖ ≤ B) : ‖A‖ ≤ 6 * B := by
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 (by simp))
  have hP : ∀ v : E, ‖v‖ ≤ 1 → ‖A ![v, v, v]‖ ≤ B := fun v hv => by
    have : (![v, v, v] : Fin 3 → E) = fun _ => v := by funext i; fin_cases i <;> rfl
    rw [this]; exact hB v hv
  -- step 1: `A[x,x,y]` from cubes
  have hxxy : ∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖A ![x, x, y]‖ ≤ 3 * B := by
    intro x y hx hy
    have p1 := fun a b c => (perm3 A hsym a b c).1
    have p2 := fun a b c => (perm3 A hsym a b c).2.1
    have p3 := fun a b c => (perm3 A hsym a b c).2.2
    have hid : A ![x + y, x + y, x + y] - A ![x - y, x - y, x - y] - 2 * A ![y, y, y] =
        6 * A ![x, x, y] := by
      simp only [add0, add1, add2, sub0, sub1, sub2]
      rw [p2 x x y, p3 x x y, p1 x y y, p3 x y y]
      ring
    have hcube : ∀ z : E,
        A ![z, z, z] = 8 * A ![(1 / 2 : ℝ) • z, (1 / 2 : ℝ) • z, (1 / 2 : ℝ) • z] :=
      fun z => by rw [smul0, smul1, smul2]; push_cast; ring
    have h1 : ‖(1 / 2 : ℝ) • (x + y)‖ ≤ 1 := by
      rw [norm_smul]; have := norm_add_le x y; norm_num; linarith
    have h2 : ‖(1 / 2 : ℝ) • (x - y)‖ ≤ 1 := by
      rw [norm_smul]; have := norm_sub_le x y; norm_num; linarith
    have e1 := hP _ h1
    have e2 := hP _ h2
    have e3 := hP _ hy
    have h6 : ‖(6 : ℂ) * A ![x, x, y]‖ ≤ 18 * B := by
      rw [← hid, hcube (x + y), hcube (x - y)]
      calc ‖8 * A ![(1 / 2 : ℝ) • (x + y), (1 / 2 : ℝ) • (x + y), (1 / 2 : ℝ) • (x + y)] -
            8 * A ![(1 / 2 : ℝ) • (x - y), (1 / 2 : ℝ) • (x - y), (1 / 2 : ℝ) • (x - y)] -
            2 * A ![y, y, y]‖
          ≤ ‖(8 : ℂ)‖ * ‖A ![(1 / 2 : ℝ) • (x + y), (1 / 2 : ℝ) • (x + y), (1 / 2 : ℝ) • (x + y)]‖
            + ‖(8 : ℂ)‖ * ‖A ![(1 / 2 : ℝ) • (x - y), (1 / 2 : ℝ) • (x - y), (1 / 2 : ℝ) • (x - y)]‖
            + ‖(2 : ℂ)‖ * ‖A ![y, y, y]‖ := by
            refine (norm_sub_le _ _).trans ?_
            rw [← norm_mul, ← norm_mul, ← norm_mul]
            gcongr
            exact norm_sub_le _ _
        _ ≤ 8 * B + 8 * B + 2 * B := by
            have n8 : ‖(8 : ℂ)‖ = 8 := by norm_num
            have n2 : ‖(2 : ℂ)‖ = 2 := by norm_num
            rw [n8, n2]; nlinarith
        _ = 18 * B := by ring
    rw [norm_mul] at h6
    have n6 : ‖(6 : ℂ)‖ = 6 := by norm_num
    rw [n6] at h6
    linarith
  -- step 2: bilinear slices
  have hslice : ∀ u v w : E, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → ‖A ![u, v, w]‖ ≤ 6 * B := by
    intro u v w hu hv hw
    have := bilin_polar (T := fun a b => A ![a, b, w]) (fun a b c => add0 A a b c w)
      (fun a b c => sub0 A a b c w) (fun r a b => smul0 A r a b w)
      (fun a b => ((perm3 A hsym a b w).1).symm) (B := 3 * B)
      (fun x hx => hxxy x w hx hw) hu hv
    simpa [mul_assoc] using this.trans (by linarith)
  refine opNorm_le_of_unit A (by linarith) fun m hm => ?_
  have : m = ![m 0, m 1, m 2] := by funext i; fin_cases i <;> rfl
  rw [this]
  exact hslice _ _ _ (hm 0) (hm 1) (hm 2)

end Polar

/-- Polarization, all orders `k ≤ 3`. -/
theorem polar_le {k : ℕ} (hk : k ≤ 3) (A : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℂ)
    (hsym : ∀ (m : Fin k → E) (σ : Equiv.Perm (Fin k)), A (m ∘ σ) = A m) {B : ℝ}
    (hB : ∀ v : E, ‖v‖ ≤ 1 → ‖A (fun _ => v)‖ ≤ B) : ‖A‖ ≤ 6 * B := by
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 (by simp))
  interval_cases k
  · refine opNorm_le_of_unit A (by linarith) fun m _ => ?_
    have : m = fun _ => 0 := Subsingleton.elim _ _
    rw [this]; exact (hB 0 (by simp)).trans (by linarith)
  · refine opNorm_le_of_unit A (by linarith) fun m hm => ?_
    have : m = fun _ => m 0 := by funext i; rw [Fin.fin_one_eq_zero i]
    rw [this]; exact (hB _ (hm 0)).trans (by linarith)
  · refine opNorm_le_of_unit A (by linarith) fun m hm => ?_
    have hm2 : m = ![m 0, m 1] := by funext i; fin_cases i <;> rfl
    have v2 : ∀ (a b x : E), Function.update ![a, b] 0 x = ![x, b] ∧
        Function.update ![a, b] 1 x = ![a, x] := fun a b x =>
      ⟨by funext i; fin_cases i <;> simp, by funext i; fin_cases i <;> simp⟩
    have := bilin_polar (T := fun a b => A ![a, b])
      (fun a b c => by simpa [(v2 a c _).1] using A.map_update_add ![a, c] 0 a b)
      (fun a b c => by simpa [(v2 a c _).1] using A.map_update_sub ![a, c] 0 a b)
      (fun r a b => by
        simpa [(v2 a b _).1, Complex.real_smul] using A.map_update_smul ![a, b] 0 r a)
      (fun a b => by
        have := hsym ![a, b] (Equiv.swap 0 1)
        rw [← this]; congr 1; funext i; fin_cases i <;> rfl)
      (B := B) (fun x hx => by
        have : (![x, x] : Fin 2 → E) = fun _ => x := by funext i; fin_cases i <;> rfl
        simpa [this] using hB x hx) (hm 0) (hm 1)
    rw [hm2]; exact this.trans (by linarith)
  · exact polar3 A hsym hB



/-- Parametric integrals: the `k`-th derivative is bounded by the integral of a bound for the
`k`-th parameter derivative of the integrand. -/
theorem norm_iteratedFDeriv_setIntegral_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] {U : Set H} (hU : IsOpen U) {G : H → ℝ → ℂ}
    (hG : ContDiffOn ℝ 3 G.uncurry (U ×ˢ Set.univ)) {a b : ℝ} {q : H} (hq : q ∈ U) {k : ℕ}
    (hk : k ≤ 3) {Bd : ℝ → ℝ} (hBd : IntegrableOn Bd (Set.Ioc a b))
    (hbd : ∀ θ, ‖iteratedFDeriv ℝ k (fun x => G x θ) q‖ ≤ Bd θ) :
    ‖iteratedFDeriv ℝ k (fun x => ∫ θ in Set.Ioc a b, G x θ) q‖ ≤ ∫ θ in Set.Ioc a b, Bd θ := by
  have hUU : IsOpen (U ×ˢ (Set.univ : Set ℝ)) := hU.prod isOpen_univ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU q hq
  set r := ε / 2
  have hr : 0 < r := by positivity
  have hcb : closedBall q r ⊆ U := (closedBall_subset_ball (by simp only [r]; linarith)).trans hball
  set p := ftaylorSeriesWithin ℝ G.uncurry (U ×ˢ Set.univ)
  have hp : HasFTaylorSeriesUpToOn 3 G.uncurry p (U ×ˢ Set.univ) :=
    hG.ftaylorSeriesWithin hUU.uniqueDiffOn
  have hK : IsCompact (closedBall q r ×ˢ Set.Icc a b) :=
    (isCompact_closedBall q r).prod isCompact_Icc
  have hKsub : closedBall q r ×ˢ Set.Icc a b ⊆ U ×ˢ Set.univ :=
    Set.prod_mono hcb (Set.subset_univ _)
  have hcont : ContinuousOn (fun z => ∑ i ∈ Finset.range 4, ‖p z i‖) (U ×ˢ Set.univ) := by
    refine continuousOn_finsetSum _ fun i hi => ?_
    have hi3 : (i : WithTop ℕ∞) ≤ 3 := by
      have := Finset.mem_range.1 hi; exact_mod_cast Nat.lt_succ_iff.1 this
    exact (hG.continuousOn_iteratedFDerivWithin hi3 hUU.uniqueDiffOn).norm
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn (hcont.mono hKsub)
  have hbound : ∀ x ∈ ball q r, ∀ θ ∈ Set.Ioc a b, ∀ i : ℕ, (i : WithTop ℕ∞) ≤ 3 →
      ‖p (x, θ) i‖ ≤ C0 := by
    intro x hx θ hθ i hi
    have hmem : (x, θ) ∈ closedBall q r ×ˢ Set.Icc a b :=
      ⟨ball_subset_closedBall hx, Set.Ioc_subset_Icc_self hθ⟩
    have h1 := hC0 _ hmem
    have hi3 : i ≤ 3 := by exact_mod_cast hi
    have hi' : i ∈ Finset.range 4 := Finset.mem_range.2 (by omega)
    have h2 : ‖p (x, θ) i‖ ≤ ∑ j ∈ Finset.range 4, ‖p (x, θ) j‖ :=
      Finset.single_le_sum (f := fun j => ‖p (x, θ) j‖) (fun _ _ => norm_nonneg _) hi'
    have h3 : ∑ j ∈ Finset.range 4, ‖p (x, θ) j‖ ≤ C0 := (Real.le_norm_self _).trans h1
    linarith
  have hT := hasFTaylorSeriesUpToOn_setIntegral_of_le_const (μ := volume) (C := fun _ => C0)
    isOpen_ball (t := Set.Ioc a b) (F := G)
    (TopologicalSpace.IsSeparable.of_separableSpace _) measurableSet_Ioc
    (by simp [Real.volume_Ioc]) (hp.mono (Set.prod_mono (ball_subset_closedBall.trans hcb)
      (Set.subset_univ _))) hbound
  have hqb : q ∈ ball q r := mem_ball_self hr
  have heq := (hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k) (by exact_mod_cast hk)
    isOpen_ball.uniqueDiffOn hqb).symm
  rw [iteratedFDerivWithin_of_isOpen k isOpen_ball hqb] at heq
  rw [heq]
  have hsec : ∀ θ, (p (q, θ) k).compContinuousLinearMap
      (fun _ => ContinuousLinearMap.inl ℝ H ℝ) = iteratedFDeriv ℝ k (fun x => G x θ) q := by
    intro θ
    have hmem : (q, θ) ∈ U ×ˢ (Set.univ : Set ℝ) := ⟨hq, Set.mem_univ _⟩
    have h1 : p (q, θ) k = iteratedFDeriv ℝ k G.uncurry (q, θ) :=
      iteratedFDerivWithin_of_isOpen k hUU hmem
    have h2 := iteratedFDeriv_comp_affine hUU hG (ContinuousLinearMap.inl ℝ H ℝ) ((0 : H), θ)
      (x := q) (by simpa using hmem) (i := k) (by exact_mod_cast hk)
    simp only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] at h2
    rw [h1, ← h2]
    rfl
  simp_rw [hsec]
  exact norm_integral_le_of_norm_le hBd (Filter.Eventually.of_forall fun θ => hbd θ)

end Generic


@[fun_prop] theorem contDiff_ofReal' {n : WithTop ℕ∞} : ContDiff ℝ n (fun x : ℝ => (x : ℂ)) :=
  Complex.ofRealCLM.contDiff
@[fun_prop] theorem contDiffAt_ofReal' {n : WithTop ℕ∞} {x : ℝ} :
    ContDiffAt ℝ n (fun x : ℝ => (x : ℂ)) x :=
  Complex.ofRealCLM.contDiff.contDiffAt

/-- The ray vector with complex `z`, `κ`, `p`, inverses written as `⁻¹` (`s = ±i`). -/
def rayVecC (s z κ p : ℂ) (w₁ w₂ : ℝ) (i : Fin 6) : ℂ :=
  match i with
  | 0 => -(p * z⁻¹) ^ 2 + 2 * κ * z⁻¹
  | 1 => ((w₁ ^ 2 : ℝ) : ℂ)
  | 2 => ((w₂ ^ 2 : ℝ) : ℂ)
  | 3 => ((Real.sqrt 2 : ℝ) : ℂ) * ((w₁ : ℂ) * (s * p * z⁻¹))
  | 4 => ((Real.sqrt 2 : ℝ) : ℂ) * ((w₂ : ℂ) * (s * p * z⁻¹))
  | 5 => ((Real.sqrt 2 : ℝ) : ℂ) * ((w₁ * w₂ : ℝ) : ℂ)

lemma zParam_eq (F ξ : ℝ) : zParam F ξ = (F : ℂ) - (ξ : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [zParam]

lemma norm_zParam_eq (F ξ : ℝ) : ‖zParam F ξ‖ = Real.sqrt (F ^ 2 + ξ ^ 2) := by
  rw [← norm_sq_zParam, Real.sqrt_sq (norm_nonneg _)]

lemma rayVec_eq (F a₁ a₂ b ξ e₁ e₂ θ : ℝ) (i : Fin 6) :
    rayVec F a₁ a₂ b ξ e₁ e₂ θ i = rayVecC Complex.I ((F : ℂ) - (ξ : ℂ) * Complex.I)
      ((bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) : ℝ) : ℂ)
      ((e₁ * Real.cos θ + e₂ * Real.sin θ : ℝ) : ℂ) (Real.cos θ) (Real.sin θ) i := by
  rw [← zParam_eq]; fin_cases i <;> simp [rayVec, rayVecC, div_eq_mul_inv, mul_assoc]

lemma conj_rayVecC (z : ℂ) (κ p w₁ w₂ : ℝ) (i : Fin 6) :
    starRingEnd ℂ (rayVecC Complex.I z κ p w₁ w₂ i) =
      rayVecC (-Complex.I) (starRingEnd ℂ z) κ p w₁ w₂ i := by
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
  fin_cases i <;> simp [rayVecC, map_inv₀, h2]

/-- The bend form in direction `θ` as a continuous linear functional of the parameters. -/
def bendL (θ : ℝ) : P5 →L[ℝ] ℝ :=
  (Real.cos θ ^ 2) • ContinuousLinearMap.proj 2 + (2 * Real.cos θ * Real.sin θ) •
    ContinuousLinearMap.proj 4 + (Real.sin θ ^ 2) • ContinuousLinearMap.proj 3

lemma bendL_apply (θ : ℝ) (q : P5) :
    bendL θ q = bendForm (q 2) (q 3) (q 4) (Real.cos θ) (Real.sin θ) := by
  simp [bendL, bendForm]; ring

lemma abs_bendL_le (θ : ℝ) (v : P5) : |bendL θ v| ≤ 2 * ‖v‖ := by
  have h2 := norm_le_pi_norm v 2
  have h3 := norm_le_pi_norm v 3
  have h4 := norm_le_pi_norm v 4
  rw [Real.norm_eq_abs] at h2 h3 h4
  have hcs := Real.cos_sq_add_sin_sq θ
  have hcs2 : |2 * Real.cos θ * Real.sin θ| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (Real.cos θ + Real.sin θ),
      sq_nonneg (Real.cos θ - Real.sin θ)]
  simp only [bendL, add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  calc |Real.cos θ ^ 2 * v 2 + 2 * Real.cos θ * Real.sin θ * v 4 + Real.sin θ ^ 2 * v 3|
      ≤ Real.cos θ ^ 2 * |v 2| + |2 * Real.cos θ * Real.sin θ| * |v 4| +
          Real.sin θ ^ 2 * |v 3| := by
        refine (abs_add_le _ _).trans ?_
        refine add_le_add ((abs_add_le _ _).trans ?_) ?_
        · rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
        · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    _ ≤ Real.cos θ ^ 2 * ‖v‖ + 1 * ‖v‖ + Real.sin θ ^ 2 * ‖v‖ := by
        gcongr
    _ = 2 * ‖v‖ := by rw [show Real.cos θ ^ 2 * ‖v‖ + 1 * ‖v‖ + Real.sin θ ^ 2 * ‖v‖ =
          (Real.cos θ ^ 2 + Real.sin θ ^ 2 + 1) * ‖v‖ by ring, hcs]; ring

lemma norm_bendL_le (θ : ℝ) : ‖bendL θ‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by
    rw [Real.norm_eq_abs]; exact abs_bendL_le θ v

/-- The ζ-dependent part of the integrand of `symP`. -/
def Rr (ζ : E3) (i j : Fin 6) (q : P5) (θ : ℝ) : ℂ :=
  ((1 / ‖zParam (q 0) (ζ 0)‖ *
      Real.exp (-(q 0 * (ζ 1 * Real.cos θ + ζ 2 * Real.sin θ) ^ 2) /
        (2 * bendForm (q 2) (q 3) (q 4) (Real.cos θ) (Real.sin θ) *
          ‖zParam (q 0) (ζ 0)‖ ^ 2)) : ℝ) : ℂ) *
    starRingEnd ℂ (rayVec (q 0) (q 2) (q 3) (q 4) (ζ 0) (ζ 1) (ζ 2) θ i) *
    rayVec (q 0) (q 2) (q 3) (q 4) (ζ 0) (ζ 1) (ζ 2) θ j

/-- The weight part of the integrand of `symP` (independent of `ζ`). -/
def Wc (S : ℝ) (χ : ℝ → ℝ) (q : P5) (θ : ℝ) : ℂ :=
  (scatChiWeight (q 1) S χ (bendForm (q 2) (q 3) (q 4) (Real.cos θ) (Real.sin θ)) : ℂ)

lemma symP_eq (S : ℝ) (χ : ℝ → ℝ) (q : P5) (ζ : E3) (i j : Fin 6) :
    symP S χ q ζ i j = ∫ θ in Set.Ioc 0 (2 * π), Wc S χ q θ * Rr ζ i j q θ := by
  rw [symP, scatNormalMatSym, intervalIntegral.integral_of_le (by positivity)]
  congr 1; funext θ; simp only [Wc, Rr]; push_cast; ring

/-- `Rr` in a form built from smooth operations. -/
def RrS (ζ : E3) (i j : Fin 6) (q : P5) (θ : ℝ) : ℂ :=
  ((1 / Real.sqrt (q 0 ^ 2 + ζ 0 ^ 2) *
      Real.exp (-(q 0 * (ζ 1 * Real.cos θ + ζ 2 * Real.sin θ) ^ 2) /
        (2 * bendL θ q * (q 0 ^ 2 + ζ 0 ^ 2))) : ℝ) : ℂ) *
    rayVecC (-Complex.I) ((q 0 : ℂ) + (ζ 0 : ℂ) * Complex.I) ((bendL θ q : ℝ) : ℂ)
      ((ζ 1 * Real.cos θ + ζ 2 * Real.sin θ : ℝ) : ℂ) (Real.cos θ) (Real.sin θ) i *
    rayVecC Complex.I ((q 0 : ℂ) - (ζ 0 : ℂ) * Complex.I) ((bendL θ q : ℝ) : ℂ)
      ((ζ 1 * Real.cos θ + ζ 2 * Real.sin θ : ℝ) : ℂ) (Real.cos θ) (Real.sin θ) j

lemma Rr_eq_RrS (ζ : E3) (i j : Fin 6) : Rr ζ i j = RrS ζ i j := by
  funext q θ
  simp only [Rr, RrS, rayVec_eq, conj_rayVecC, norm_zParam_eq, bendL_apply]
  rw [Real.sq_sqrt (by positivity)]
  congr 3
  simp [map_sub, Complex.conj_ofReal]

lemma contDiffAt_rayVecC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    (s : ℂ) {z κ p : E → ℂ} {w₁ w₂ : E → ℝ} {x : E} (hz : ContDiffAt ℝ n z x)
    (hκ : ContDiffAt ℝ n κ x) (hp : ContDiffAt ℝ n p x) (hw₁ : ContDiffAt ℝ n w₁ x)
    (hw₂ : ContDiffAt ℝ n w₂ x) (hz0 : z x ≠ 0) (i : Fin 6) :
    ContDiffAt ℝ n (fun y => rayVecC s (z y) (κ y) (p y) (w₁ y) (w₂ y) i) x := by
  fin_cases i <;> simp only [rayVecC] <;> fun_prop (disch := assumption)

lemma ne_zero_of_re_pos {z : ℂ} (h : 0 < z.re) : z ≠ 0 := fun h0 => by simp [h0] at h

lemma contDiffAt_RrS (ζ : E3) (i j : Fin 6) {n : WithTop ℕ∞} {x : P5 × ℝ} (hF : 0 < x.1 0)
    (hκ : bendL x.2 x.1 ≠ 0) :
    ContDiffAt ℝ n (fun y : P5 × ℝ => RrS ζ i j y.1 y.2) x := by
  have hD : x.1 0 ^ 2 + ζ 0 ^ 2 ≠ 0 := by positivity
  have hsq : Real.sqrt (x.1 0 ^ 2 + ζ 0 ^ 2) ≠ 0 := by positivity
  have hden : 2 * bendL x.2 x.1 * (x.1 0 ^ 2 + ζ 0 ^ 2) ≠ 0 := by positivity
  have hz1 : ((x.1 0 : ℂ) + (ζ 0 : ℂ) * Complex.I) ≠ 0 := ne_zero_of_re_pos (by simpa using hF)
  have hz2 : ((x.1 0 : ℂ) - (ζ 0 : ℂ) * Complex.I) ≠ 0 := ne_zero_of_re_pos (by simpa using hF)
  have hbL : ContDiffAt ℝ n (fun y : P5 × ℝ => bendL y.2 y.1) x := by
    simp only [bendL, add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    fun_prop
  have h0 : ContDiffAt ℝ n (fun y : P5 × ℝ => y.1 0) x := by fun_prop
  have hθ : ContDiffAt ℝ n (fun y : P5 × ℝ => y.2) x := by fun_prop
  unfold RrS
  refine ContDiffAt.mul (ContDiffAt.mul ?_ ?_) ?_
  · have : ContDiffAt ℝ n (fun y : P5 × ℝ => (1 / Real.sqrt (y.1 0 ^ 2 + ζ 0 ^ 2) *
      Real.exp (-(y.1 0 * (ζ 1 * Real.cos y.2 + ζ 2 * Real.sin y.2) ^ 2) /
        (2 * bendL y.2 y.1 * (y.1 0 ^ 2 + ζ 0 ^ 2))))) x := by
      fun_prop (disch := assumption)
    exact contDiffAt_ofReal'.comp x this
  · exact contDiffAt_rayVecC (z := fun y : P5 × ℝ => (y.1 0 : ℂ) + (ζ 0 : ℂ) * Complex.I)
      (κ := fun y : P5 × ℝ => ((bendL y.2 y.1 : ℝ) : ℂ))
      (p := fun y : P5 × ℝ => ((ζ 1 * Real.cos y.2 + ζ 2 * Real.sin y.2 : ℝ) : ℂ))
      (w₁ := fun y : P5 × ℝ => Real.cos y.2) (w₂ := fun y : P5 × ℝ => Real.sin y.2) _
      (by fun_prop) (contDiffAt_ofReal'.comp x hbL) (by fun_prop) (by fun_prop)
      (by fun_prop) hz1 i
  · exact contDiffAt_rayVecC (z := fun y : P5 × ℝ => (y.1 0 : ℂ) - (ζ 0 : ℂ) * Complex.I)
      (κ := fun y : P5 × ℝ => ((bendL y.2 y.1 : ℝ) : ℂ))
      (p := fun y : P5 × ℝ => ((ζ 1 * Real.cos y.2 + ζ 2 * Real.sin y.2 : ℝ) : ℂ))
      (w₁ := fun y : P5 × ℝ => Real.cos y.2) (w₂ := fun y : P5 × ℝ => Real.sin y.2) _
      (by fun_prop) (contDiffAt_ofReal'.comp x hbL) (by fun_prop) (by fun_prop)
      (by fun_prop) hz2 j

/-! ## The holomorphic extension along a line -/

section Ext

variable (F v0 κq κv ξ : ℝ)

def Fc (τ : ℂ) : ℂ := (F : ℂ) + τ * (v0 : ℂ)
def κc (τ : ℂ) : ℂ := (κq : ℂ) + τ * (κv : ℂ)
def Dc (τ : ℂ) : ℂ := Fc F v0 τ ^ 2 + (ξ : ℂ) ^ 2

variable {F v0 κq κv ξ}

/-- The elementary estimates on the small polydisc around a real point. -/
lemma ext_estimates (hF : 0 < F) (_hκ : 0 < κq) {τ : ℂ} (h1 : ‖τ‖ * |v0| ≤ F / 16)
    (h2 : ‖τ‖ * |κv| ≤ κq / 16) :
    ‖Fc F v0 τ - F‖ ≤ F / 16 ∧ ‖κc κq κv τ - κq‖ ≤ κq / 16 ∧
      ‖Dc F v0 ξ τ - ((F ^ 2 + ξ ^ 2 : ℝ) : ℂ)‖ ≤ 3 / 16 * (F ^ 2 + ξ ^ 2) ∧
      13 / 16 * (F ^ 2 + ξ ^ 2) ≤ (Dc F v0 ξ τ).re ∧
      13 / 16 * (F ^ 2 + ξ ^ 2) ≤ ‖Dc F v0 ξ τ‖ ∧
      15 / 16 * Real.sqrt (F ^ 2 + ξ ^ 2) ≤ ‖Fc F v0 τ + (ξ : ℂ) * Complex.I‖ ∧
      15 / 16 * Real.sqrt (F ^ 2 + ξ ^ 2) ≤ ‖Fc F v0 τ - (ξ : ℂ) * Complex.I‖ := by
  have hFd : ‖Fc F v0 τ - F‖ ≤ F / 16 := by
    simp only [Fc, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact h1
  have hκd : ‖κc κq κv τ - κq‖ ≤ κq / 16 := by
    simp only [κc, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact h2
  have hN : F ^ 2 ≤ F ^ 2 + ξ ^ 2 := by nlinarith [sq_nonneg ξ]
  have hDd : ‖Dc F v0 ξ τ - ((F ^ 2 + ξ ^ 2 : ℝ) : ℂ)‖ ≤ 3 / 16 * (F ^ 2 + ξ ^ 2) := by
    have heq : Dc F v0 ξ τ - ((F ^ 2 + ξ ^ 2 : ℝ) : ℂ) =
        (Fc F v0 τ - F) * ((Fc F v0 τ - F) + 2 * F) := by
      simp only [Dc]; push_cast; ring
    rw [heq, norm_mul]
    have hs : ‖(Fc F v0 τ - F) + 2 * (F : ℂ)‖ ≤ F / 16 + 2 * F := by
      refine (norm_add_le _ _).trans ?_
      have : ‖(2 : ℂ) * (F : ℂ)‖ = 2 * F := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hF]; norm_num
      rw [this]; linarith
    calc ‖Fc F v0 τ - F‖ * ‖(Fc F v0 τ - F) + 2 * (F : ℂ)‖ ≤ (F / 16) * (F / 16 + 2 * F) :=
          mul_le_mul hFd hs (norm_nonneg _) (by positivity)
      _ ≤ 3 / 16 * (F ^ 2 + ξ ^ 2) := by nlinarith
  have hre : 13 / 16 * (F ^ 2 + ξ ^ 2) ≤ (Dc F v0 ξ τ).re := by
    have := Complex.abs_re_le_norm (Dc F v0 ξ τ - ((F ^ 2 + ξ ^ 2 : ℝ) : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at this
    have := (abs_le.1 (this.trans hDd)).1
    linarith
  have hnorm : 13 / 16 * (F ^ 2 + ξ ^ 2) ≤ ‖Dc F v0 ξ τ‖ := hre.trans (Complex.re_le_norm _)
  have hsq : F ≤ Real.sqrt (F ^ 2 + ξ ^ 2) := by
    have := Real.sqrt_le_sqrt hN
    rwa [Real.sqrt_sq hF.le] at this
  have hplus : 15 / 16 * Real.sqrt (F ^ 2 + ξ ^ 2) ≤ ‖Fc F v0 τ + (ξ : ℂ) * Complex.I‖ := by
    have h0 : ‖(F : ℂ) + (ξ : ℂ) * Complex.I‖ = Real.sqrt (F ^ 2 + ξ ^ 2) :=
      Complex.norm_add_mul_I F ξ
    have := norm_sub_norm_le ((F : ℂ) + (ξ : ℂ) * Complex.I) (Fc F v0 τ + (ξ : ℂ) * Complex.I)
    rw [h0, show (F : ℂ) + (ξ : ℂ) * Complex.I - (Fc F v0 τ + (ξ : ℂ) * Complex.I) =
      -(Fc F v0 τ - F) by ring, norm_neg] at this
    linarith
  have hminus : 15 / 16 * Real.sqrt (F ^ 2 + ξ ^ 2) ≤ ‖Fc F v0 τ - (ξ : ℂ) * Complex.I‖ := by
    have h0 : ‖(F : ℂ) + ((-ξ : ℝ) : ℂ) * Complex.I‖ = Real.sqrt (F ^ 2 + ξ ^ 2) := by
      rw [Complex.norm_add_mul_I]; ring_nf
    have := norm_sub_norm_le ((F : ℂ) + ((-ξ : ℝ) : ℂ) * Complex.I)
      (Fc F v0 τ - (ξ : ℂ) * Complex.I)
    rw [h0, show (F : ℂ) + ((-ξ : ℝ) : ℂ) * Complex.I - (Fc F v0 τ - (ξ : ℂ) * Complex.I) =
      -(Fc F v0 τ - F) by push_cast; ring, norm_neg] at this
    linarith
  exact ⟨hFd, hκd, hDd, hre, hnorm, hplus, hminus⟩

/-- The real part of the Gaussian rate stays at least half of its real value. -/
lemma re_rate_ge (hF : 0 < F) (hκ : 0 < κq) {τ : ℂ} (h1 : ‖τ‖ * |v0| ≤ F / 16)
    (h2 : ‖τ‖ * |κv| ≤ κq / 16) :
    F / (2 * κq * (F ^ 2 + ξ ^ 2)) ≤
      (Fc F v0 τ * (κc κq κv τ * Dc F v0 ξ τ)⁻¹).re := by
  obtain ⟨hFd, hκd, hDd, hre, hnorm, -, -⟩ := ext_estimates (ξ := ξ) hF hκ h1 h2
  set N2 : ℝ := F ^ 2 + ξ ^ 2
  have hN2 : 0 < N2 := by positivity
  set A : ℂ := Fc F v0 τ / F
  set B : ℂ := κc κq κv τ / κq
  set C : ℂ := Dc F v0 ξ τ / N2
  have hFc : (F : ℂ) ≠ 0 := by exact_mod_cast hF.ne'
  have hκc : (κq : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have hNc : (N2 : ℂ) ≠ 0 := by exact_mod_cast hN2.ne'
  have hA : ‖A - 1‖ ≤ 1 / 16 := by
    have : A - 1 = (Fc F v0 τ - F) / F := by simp only [A]; field_simp
    rw [this, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hF, div_le_iff₀ hF]
    linarith
  have hB : ‖B - 1‖ ≤ 1 / 16 := by
    have : B - 1 = (κc κq κv τ - κq) / κq := by simp only [B]; field_simp
    rw [this, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ, div_le_iff₀ hκ]
    linarith
  have hC : ‖C - 1‖ ≤ 3 / 16 := by
    have : C - 1 = (Dc F v0 ξ τ - (N2 : ℂ)) / N2 := by simp only [C]; field_simp
    rw [this, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN2, div_le_iff₀ hN2]
    simpa [N2] using hDd
  have hBn : 15 / 16 ≤ ‖B‖ := by
    have := norm_sub_norm_le (1 : ℂ) B
    rw [norm_one, norm_sub_rev] at this; linarith
  have hCn : 13 / 16 ≤ ‖C‖ := by
    have := norm_sub_norm_le (1 : ℂ) C
    rw [norm_one, norm_sub_rev] at this; linarith
  have hBC0 : B * C ≠ 0 := by
    intro h; have := congrArg norm h; rw [norm_mul, norm_zero] at this; nlinarith
  have hnum : ‖A - B * C‖ ≤ 83 / 256 := by
    have : A - B * C = (A - 1) - (B - 1) - (C - 1) - (B - 1) * (C - 1) := by ring
    rw [this]
    calc ‖(A - 1) - (B - 1) - (C - 1) - (B - 1) * (C - 1)‖
        ≤ ‖A - 1‖ + ‖B - 1‖ + ‖C - 1‖ + ‖B - 1‖ * ‖C - 1‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [← norm_mul]
          gcongr
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
      _ ≤ 1 / 16 + 1 / 16 + 3 / 16 + 1 / 16 * (3 / 16) := by
          gcongr
      _ = 83 / 256 := by norm_num
  have hratio : ‖A / (B * C) - 1‖ ≤ 1 / 2 := by
    rw [div_sub_one hBC0, norm_div, norm_mul]
    have hpos : 0 < ‖B‖ * ‖C‖ := mul_pos (by linarith) (by linarith)
    rw [div_le_iff₀ hpos]
    nlinarith
  have hre' : 1 / 2 ≤ (A / (B * C)).re := by
    have := Complex.abs_re_le_norm (A / (B * C) - 1)
    rw [Complex.sub_re, Complex.one_re] at this
    linarith [(abs_le.1 (this.trans hratio)).1]
  have hw : Fc F v0 τ * (κc κq κv τ * Dc F v0 ξ τ)⁻¹ =
      ((F / (κq * N2) : ℝ) : ℂ) * (A / (B * C)) := by
    simp only [A, B, C]; push_cast; field_simp
  rw [hw, Complex.re_ofReal_mul]
  have hw0 : 0 < F / (κq * N2) := by positivity
  calc F / (2 * κq * N2) = F / (κq * N2) * (1 / 2) := by field_simp
    _ ≤ F / (κq * N2) * (A / (B * C)).re := mul_le_mul_of_nonneg_left hre' hw0.le

variable (F v0 κq κv ξ) in
/-- The holomorphic extension of `t ↦ RrS (t • v + q) θ` (data as real numbers). -/
def Rext (p c s : ℝ) (i j : Fin 6) (τ : ℂ) : ℂ :=
  Dc F v0 ξ τ ^ (((-(1 / 2) : ℝ)) : ℂ) *
    Complex.exp (-(Fc F v0 τ * (p : ℂ) ^ 2) * (2 * κc κq κv τ * Dc F v0 ξ τ)⁻¹) *
    rayVecC (-Complex.I) (Fc F v0 τ + (ξ : ℂ) * Complex.I) (κc κq κv τ) p c s i *
    rayVecC Complex.I (Fc F v0 τ - (ξ : ℂ) * Complex.I) (κc κq κv τ) p c s j

lemma norm_rayVecC_le {s z κ p : ℂ} {w₁ w₂ : ℝ} (hs : ‖s‖ = 1) (hw₁ : |w₁| ≤ 1)
    (hw₂ : |w₂| ≤ 1) (i : Fin 6) :
    ‖rayVecC s z κ p w₁ w₂ i‖ ≤ 2 + 2 * ‖p * z⁻¹‖ + ‖p * z⁻¹‖ ^ 2 + 2 * ‖κ * z⁻¹‖ := by
  have hs2 : Real.sqrt 2 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hX := norm_nonneg (p * z⁻¹)
  have hY := norm_nonneg (κ * z⁻¹)
  have hw1 : w₁ ^ 2 ≤ 1 := by nlinarith [abs_nonneg w₁, sq_abs w₁]
  have hw2 : w₂ ^ 2 ≤ 1 := by nlinarith [abs_nonneg w₂, sq_abs w₂]
  fin_cases i <;> simp only [rayVecC]
  · calc ‖-(p * z⁻¹) ^ 2 + 2 * κ * z⁻¹‖ ≤ ‖p * z⁻¹‖ ^ 2 + 2 * ‖κ * z⁻¹‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_neg, norm_pow, mul_assoc, norm_mul]; norm_num
      _ ≤ _ := by nlinarith
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith
  · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hs0, show s * p * z⁻¹ = s * (p * z⁻¹) by ring, norm_mul, hs]
    have : |w₁| * (1 * ‖p * z⁻¹‖) ≤ ‖p * z⁻¹‖ := by nlinarith [abs_nonneg w₁]
    nlinarith
  · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hs0, show s * p * z⁻¹ = s * (p * z⁻¹) by ring, norm_mul, hs]
    have : |w₂| * (1 * ‖p * z⁻¹‖) ≤ ‖p * z⁻¹‖ := by nlinarith [abs_nonneg w₂]
    nlinarith
  · rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hs0, abs_mul]
    have : |w₁| * |w₂| ≤ 1 := by nlinarith [abs_nonneg w₁, abs_nonneg w₂]
    nlinarith

lemma differentiableAt_Rext (p c s : ℝ) (i j : Fin 6) (hF : 0 < F) (hκ : 0 < κq) {τ : ℂ}
    (h1 : ‖τ‖ * |v0| ≤ F / 16) (h2 : ‖τ‖ * |κv| ≤ κq / 16) :
    DifferentiableAt ℂ (Rext F v0 κq κv ξ p c s i j) τ := by
  obtain ⟨-, hκd, -, hre, -, hplus, hminus⟩ := ext_estimates (ξ := ξ) hF hκ h1 h2
  have hN : 0 < Real.sqrt (F ^ 2 + ξ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hslit : Dc F v0 ξ τ ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (Or.inl (by nlinarith [sq_nonneg ξ]))
  have hD0 : Dc F v0 ξ τ ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hκ0 : κc κq κv τ ≠ 0 := by
    intro h; rw [h, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hκ] at hκd; linarith
  have hp0 : Fc F v0 τ + (ξ : ℂ) * Complex.I ≠ 0 := by
    intro h; rw [h, norm_zero] at hplus; linarith
  have hm0 : Fc F v0 τ - (ξ : ℂ) * Complex.I ≠ 0 := by
    intro h; rw [h, norm_zero] at hminus; linarith
  have h2κD : 2 * κc κq κv τ * Dc F v0 ξ τ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hκ0) hD0
  have hFc : Differentiable ℂ (Fc F v0) := by unfold Fc; fun_prop
  have hκc : Differentiable ℂ (κc κq κv) := by unfold κc; fun_prop
  have hDc : Differentiable ℂ (Dc F v0 ξ) := by unfold Dc; fun_prop
  unfold Rext
  have hr : ∀ (sg : ℂ) (zf : ℂ → ℂ), DifferentiableAt ℂ zf τ → zf τ ≠ 0 → ∀ k : Fin 6,
      DifferentiableAt ℂ (fun τ => rayVecC sg (zf τ) (κc κq κv τ) p c s k) τ := by
    intro sg zf hzf hz0 k
    fin_cases k <;> simp only [rayVecC] <;> fun_prop (disch := assumption)
  refine DifferentiableAt.mul (DifferentiableAt.mul (DifferentiableAt.mul ?_ ?_)
    (hr _ (fun τ => Fc F v0 τ + (ξ : ℂ) * Complex.I) ((hFc τ).add_const _) hp0 i))
    (hr _ (fun τ => Fc F v0 τ - (ξ : ℂ) * Complex.I) ((hFc τ).sub_const _) hm0 j)
  · exact (hDc τ).cpow_const hslit
  · have hFc' := hFc τ
    have hκc' := hκc τ
    have hDc' := hDc τ
    fun_prop (disch := assumption)

lemma norm_Rext_le (p c s : ℝ) (i j : Fin 6) (hF : 0 < F) (hκ : 0 < κq) {τ : ℂ}
    (h1 : ‖τ‖ * |v0| ≤ F / 16) (h2 : ‖τ‖ * |κv| ≤ κq / 16) (hc : |c| ≤ 1) (hs : |s| ≤ 1) :
    ‖Rext F v0 κq κv ξ p c s i j τ‖ ≤
      (2 / Real.sqrt (F ^ 2 + ξ ^ 2)) *
        Real.exp (-(F * p ^ 2) / (4 * κq * (F ^ 2 + ξ ^ 2))) *
        (2 + 4 * (|p| / Real.sqrt (F ^ 2 + ξ ^ 2)) +
          4 * (|p| / Real.sqrt (F ^ 2 + ξ ^ 2)) ^ 2 + 4 * κq / F) ^ 2 := by
  obtain ⟨-, hκd, -, hre, hnorm, hplus, hminus⟩ := ext_estimates (ξ := ξ) hF hκ h1 h2
  set N2 : ℝ := F ^ 2 + ξ ^ 2
  set N : ℝ := Real.sqrt N2
  have hN2 : 0 < N2 := by positivity
  have hN : 0 < N := Real.sqrt_pos.2 hN2
  have hNsq : N ^ 2 = N2 := Real.sq_sqrt hN2.le
  have hFN : F ≤ N := by
    have := Real.sqrt_le_sqrt (show F ^ 2 ≤ N2 by simp only [N2]; nlinarith [sq_nonneg ξ])
    rwa [Real.sqrt_sq hF.le] at this
  set T : ℝ := |p| / N
  -- the power factor
  have hpow : ‖Dc F v0 ξ τ ^ (((-(1 / 2) : ℝ)) : ℂ)‖ ≤ 2 / N := by
    rw [Complex.norm_cpow_real]
    have hD : (N / 2) ^ 2 ≤ ‖Dc F v0 ξ τ‖ := by nlinarith
    have hDpos : 0 < ‖Dc F v0 ξ τ‖ := lt_of_lt_of_le (by positivity) hD
    rw [Real.rpow_neg hDpos.le, ← Real.sqrt_eq_rpow]
    have hs : N / 2 ≤ Real.sqrt ‖Dc F v0 ξ τ‖ := by
      have := Real.sqrt_le_sqrt hD
      rwa [Real.sqrt_sq (by positivity)] at this
    rw [show 2 / N = (N / 2)⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) hs
  -- the Gaussian factor
  have hexp : ‖Complex.exp (-(Fc F v0 τ * (p : ℂ) ^ 2) * (2 * κc κq κv τ * Dc F v0 ξ τ)⁻¹)‖ ≤
      Real.exp (-(F * p ^ 2) / (4 * κq * N2)) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    have hE : -(Fc F v0 τ * (p : ℂ) ^ 2) * (2 * κc κq κv τ * Dc F v0 ξ τ)⁻¹ =
        ((-(p ^ 2 / 2) : ℝ) : ℂ) * (Fc F v0 τ * (κc κq κv τ * Dc F v0 ξ τ)⁻¹) := by
      push_cast; rw [mul_assoc (2 : ℂ), mul_inv]; ring
    rw [hE, Complex.re_ofReal_mul]
    have hr := re_rate_ge (ξ := ξ) hF hκ h1 h2
    have hp2 : 0 ≤ p ^ 2 / 2 := by positivity
    calc -(p ^ 2 / 2) * (Fc F v0 τ * (κc κq κv τ * Dc F v0 ξ τ)⁻¹).re
        ≤ -(p ^ 2 / 2) * (F / (2 * κq * N2)) := by nlinarith
      _ = -(F * p ^ 2) / (4 * κq * N2) := by field_simp; ring
  -- the ray vector factors
  have hκn : ‖κc κq κv τ‖ ≤ 17 / 16 * κq := by
    have := norm_le_norm_add_norm_sub' (κc κq κv τ) (κq : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ] at this; linarith
  have hray : ∀ (sg zz : ℂ) (k : Fin 6), ‖sg‖ = 1 → 15 / 16 * N ≤ ‖zz‖ →
      ‖rayVecC sg zz (κc κq κv τ) p c s k‖ ≤ 2 + 4 * T + 4 * T ^ 2 + 4 * κq / F := by
    intro sg zz k hsg hzz
    have hzpos : 0 < ‖zz‖ := lt_of_lt_of_le (by positivity) hzz
    have hX : ‖(p : ℂ) * zz⁻¹‖ ≤ 2 * T := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, ← div_eq_mul_inv,
        div_le_iff₀ hzpos]
      simp only [T]
      rw [show 2 * (|p| / N) * ‖zz‖ = |p| * (2 * ‖zz‖ / N) by ring]
      have : 1 ≤ 2 * ‖zz‖ / N := by rw [le_div_iff₀ hN]; linarith
      nlinarith [abs_nonneg p]
    have hY : ‖κc κq κv τ * zz⁻¹‖ ≤ 2 * κq / F := by
      rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_le_iff₀ hzpos,
        div_mul_eq_mul_div, le_div_iff₀ hF]
      nlinarith
    refine (norm_rayVecC_le hsg hc hs k).trans ?_
    have hX0 := norm_nonneg ((p : ℂ) * zz⁻¹)
    have hT0 : 0 ≤ T := by positivity
    have hXX := mul_le_mul hX hX hX0 (by positivity)
    have e1 : 2 * (2 * κq / F) = 4 * κq / F := by ring
    have e2 : ‖(p : ℂ) * zz⁻¹‖ ^ 2 = ‖(p : ℂ) * zz⁻¹‖ * ‖(p : ℂ) * zz⁻¹‖ := sq _
    nlinarith
  have hr1 := hray (-Complex.I) _ i (by simp) hplus
  have hr2 := hray Complex.I _ j (by simp) hminus
  unfold Rext
  rw [norm_mul, norm_mul, norm_mul]
  have hK0 : 0 ≤ 2 + 4 * T + 4 * T ^ 2 + 4 * κq / F := by positivity
  calc ‖Dc F v0 ξ τ ^ (((-(1 / 2) : ℝ)) : ℂ)‖ *
        ‖Complex.exp (-(Fc F v0 τ * (p : ℂ) ^ 2) * (2 * κc κq κv τ * Dc F v0 ξ τ)⁻¹)‖ *
        ‖rayVecC (-Complex.I) (Fc F v0 τ + (ξ : ℂ) * Complex.I) (κc κq κv τ) p c s i‖ *
        ‖rayVecC Complex.I (Fc F v0 τ - (ξ : ℂ) * Complex.I) (κc κq κv τ) p c s j‖
      ≤ (2 / N) * Real.exp (-(F * p ^ 2) / (4 * κq * N2)) *
          (2 + 4 * T + 4 * T ^ 2 + 4 * κq / F) * (2 + 4 * T + 4 * T ^ 2 + 4 * κq / F) := by
        gcongr
    _ = _ := by ring

variable (F v0 κq κv ξ) in
/-- On the real axis the extension is the line restriction of `RrS`. -/
lemma Rext_ofReal (ζ : E3) (i j : Fin 6) (q v : P5) (θ t : ℝ) :
    Rext (q 0) (v 0) (bendL θ q) (bendL θ v) (ζ 0) (ζ 1 * Real.cos θ + ζ 2 * Real.sin θ)
      (Real.cos θ) (Real.sin θ) i j (t : ℂ) = RrS ζ i j (t • v + q) θ := by
  have hq0 : (t • v + q) 0 = t * v 0 + q 0 := by simp
  have hbL : bendL θ (t • v + q) = t * bendL θ v + bendL θ q := by
    rw [map_add, map_smul, smul_eq_mul]
  have hF : Fc (q 0) (v 0) (t : ℂ) = ((t * v 0 + q 0 : ℝ) : ℂ) := by
    simp only [Fc]; push_cast; ring
  have hk : κc (bendL θ q) (bendL θ v) (t : ℂ) = ((t * bendL θ v + bendL θ q : ℝ) : ℂ) := by
    simp only [κc]; push_cast; ring
  have hD : Dc (q 0) (v 0) (ζ 0) (t : ℂ) = (((t * v 0 + q 0) ^ 2 + ζ 0 ^ 2 : ℝ) : ℂ) := by
    simp only [Dc, hF]; push_cast; ring
  have hX : 0 ≤ (t * v 0 + q 0) ^ 2 + ζ 0 ^ 2 := by positivity
  unfold Rext RrS
  rw [hq0, hbL, hF, hk, hD, ← Complex.ofReal_cpow hX, Real.rpow_neg hX, ← Real.sqrt_eq_rpow]
  congr 2
  simp only [one_div, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_inv]
  push_cast
  ring_nf

end Ext

/-! ## The weight: smoothness and a compactness bound -/

section Weight

variable (S : ℝ) (χ : ℝ → ℝ)

/-- `Ψ(s) = ∫_{-S}^{S} χ(λ)² e^{s λ²} dλ`, so that `scatChiWeight F S χ κ = (π/κ) Ψ(F/(2κ))`. -/
def chiPsi (s : ℝ) : ℝ := ∫ lam in Set.Ioc (-S) S, χ lam ^ 2 * Real.exp (s * lam ^ 2)

variable {S χ}

lemma scatChiWeight_eq_chiPsi (hS : 0 ≤ S) (F κ : ℝ) :
    scatChiWeight F S χ κ = (π / κ) * chiPsi S χ (F / (2 * κ)) := by
  rw [scatChiWeight, chiPsi, intervalIntegral.integral_of_le (by linarith)]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun lam _ => ?_
  congr 2; ring

lemma contDiff_chiPsi (hχ : Continuous χ) : ContDiff ℝ 3 (chiPsi S χ) := by
  set f : ℝ → NNReal := fun lam => Real.toNNReal (χ lam ^ 2)
  have hfm : Measurable f := (hχ.pow 2).measurable.real_toNNReal
  set μ : Measure ℝ := volume.withDensity (fun x => (f x : ENNReal))
  have heq : chiPsi S χ = fun s => ∫ lam in Set.Ioc (-S) S, Real.exp (s * lam ^ 2) ∂μ := by
    funext s
    rw [chiPsi, setIntegral_withDensity_eq_setIntegral_smul hfm _ measurableSet_Ioc]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun lam _ => ?_
    simp only [f, NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _), smul_eq_mul]
  rw [heq, ← contDiffOn_univ]
  have hfin : μ (Set.Ioc (-S) S) ≠ ⊤ := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -S) (b := S)).exists_bound_of_continuousOn
      ((hχ.pow 2).continuousOn)
    rw [withDensity_apply _ measurableSet_Ioc]
    refine ne_of_lt (lt_of_le_of_lt (setLIntegral_mono (g := fun _ => ENNReal.ofReal M)
      measurable_const fun lam hlam => ?_) ?_)
    · have h1 := hM lam (Set.Ioc_subset_Icc_self hlam)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h1
      simp only [f]
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal h1
    · rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)
  exact ContDiffOn.parametric_integral isOpen_univ (isCompact_Icc (a := -S) (b := S))
    Set.Ioc_subset_Icc_self (by fun_prop) hfin

variable (S χ) in
/-- The weight as a function of `(F_w, κ)`. -/
def Wfun (x : ℝ × ℝ) : ℂ := (((π / x.2) * chiPsi S χ (x.1 / (2 * x.2)) : ℝ) : ℂ)

/-- The linear map `q ↦ (q 1, κ_θ(q))`. -/
def wMap (θ : ℝ) : P5 →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.proj 1).prod (bendL θ)

lemma norm_wMap_le (θ : ℝ) : ‖wMap θ‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by
    simp only [wMap, ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply,
      Prod.norm_def]
    refine max_le ?_ ?_
    · have := norm_le_pi_norm v 1; linarith [norm_nonneg v]
    · rw [Real.norm_eq_abs]; exact abs_bendL_le θ v

lemma Wc_eq (hS : 0 ≤ S) (q : P5) (θ : ℝ) : Wc S χ q θ = Wfun S χ (wMap θ q) := by
  simp only [Wc, Wfun, wMap, ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply,
    bendL_apply, scatChiWeight_eq_chiPsi hS]

lemma contDiffOn_Wfun (hχ : Continuous χ) :
    ContDiffOn ℝ 3 (Wfun S χ) {x : ℝ × ℝ | 0 < x.2} := by
  intro x hx
  have hx0 : x.2 ≠ 0 := ne_of_gt hx
  have hΨ := contDiff_chiPsi (S := S) hχ
  have : ContDiffAt ℝ 3 (Wfun S χ) x := by
    unfold Wfun
    have h1 : ContDiffAt ℝ 3 (fun y : ℝ × ℝ => chiPsi S χ (y.1 / (2 * y.2))) x :=
      hΨ.contDiffAt.comp x (by fun_prop (disch := positivity))
    have h2 : ContDiffAt ℝ 3 (fun y : ℝ × ℝ => π / y.2) x := by
      fun_prop (disch := assumption)
    exact contDiffAt_ofReal'.comp x (h2.mul h1)
  exact this.contDiffWithinAt

lemma isOpen_pos2 : IsOpen {x : ℝ × ℝ | 0 < x.2} := isOpen_lt continuous_const continuous_snd

/-- Uniform bound for the parameter derivatives of the weight factor. -/
lemma Wc_deriv_bound (hS : 0 ≤ S) (hχ : Continuous χ) {Flo Fhi κmin κmax : ℝ}
    (hκmin : 0 < κmin) : ∃ MW : ℝ, 0 ≤ MW ∧ ∀ (θ : ℝ) (q : P5), Flo ≤ q 1 → q 1 ≤ Fhi →
      κmin ≤ bendL θ q → bendL θ q ≤ κmax → ∀ i : ℕ, i ≤ 3 →
        ‖iteratedFDeriv ℝ i (fun y => Wc S χ y θ) q‖ ≤ MW := by
  set O : Set (ℝ × ℝ) := {x : ℝ × ℝ | 0 < x.2}
  have hO : IsOpen O := isOpen_pos2
  have hW := contDiffOn_Wfun (S := S) hχ
  set K : Set (ℝ × ℝ) := Set.Icc Flo Fhi ×ˢ Set.Icc κmin κmax
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKO : K ⊆ O := fun x hx => lt_of_lt_of_le hκmin hx.2.1
  have hcont : ContinuousOn (fun x => ∑ i ∈ Finset.range 4,
      ‖iteratedFDerivWithin ℝ i (Wfun S χ) O x‖) O := by
    refine continuousOn_finsetSum _ fun i hi => ?_
    have hi3 : (i : WithTop ℕ∞) ≤ 3 := by
      have := Finset.mem_range.1 hi; exact_mod_cast Nat.lt_succ_iff.1 this
    exact (hW.continuousOn_iteratedFDerivWithin hi3 hO.uniqueDiffOn).norm
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn (hcont.mono hKO)
  refine ⟨8 * max C0 0, by positivity, fun θ q h1 h2 h3 h4 i hi => ?_⟩
  have hmem : wMap θ q + 0 ∈ O := by
    simp only [add_zero, O, Set.mem_ofPred_eq, wMap, ContinuousLinearMap.prod_apply]
    exact lt_of_lt_of_le hκmin h3
  have hfun : (fun y => Wc S χ y θ) = fun y => Wfun S χ (wMap θ y + 0) := by
    funext y; rw [add_zero, Wc_eq hS]
  rw [hfun, iteratedFDeriv_comp_affine hO hW (wMap θ) 0 hmem (by exact_mod_cast hi), add_zero]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hKmem : wMap θ q ∈ K := by
    simp only [K, wMap, ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply]
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have hb := hC0 _ hKmem
  have hi' : i ∈ Finset.range 4 := Finset.mem_range.2 (by omega)
  have hsingle : ‖iteratedFDerivWithin ℝ i (Wfun S χ) O (wMap θ q)‖ ≤ C0 := by
    have h5 := Finset.single_le_sum (f := fun j => ‖iteratedFDerivWithin ℝ j (Wfun S χ) O
      (wMap θ q)‖) (fun _ _ => norm_nonneg _) hi'
    have h6 := (Real.le_norm_self _).trans hb
    exact h5.trans h6
  rw [← iteratedFDerivWithin_of_isOpen i hO (by simpa using hmem)]
  have hA : ∏ _j : Fin i, ‖wMap θ‖ ≤ 8 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc ‖wMap θ‖ ^ i ≤ 2 ^ i := pow_le_pow_left₀ (norm_nonneg _) (norm_wMap_le θ) i
      _ ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hi
      _ = 8 := by norm_num
  have hmax : C0 ≤ max C0 0 := le_max_left _ _
  calc ‖iteratedFDerivWithin ℝ i (Wfun S χ) O (wMap θ q)‖ * ∏ _j : Fin i, ‖wMap θ‖
      ≤ max C0 0 * 8 := mul_le_mul (hsingle.trans hmax) hA (Finset.prod_nonneg fun _ _ =>
        norm_nonneg _) (le_max_right _ _)
    _ = 8 * max C0 0 := by ring

end Weight

/-! ## The θ-integral bound (copied verbatim from the private lemmas of
`ScatteringTensorFrozenKernel3D`, #1689; only `private` is dropped) -/

section Copied

open Set Filter Topology

lemma le_of_sq_le_sq_nonneg' {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  abs_le_of_sq_le_sq' h hb |>.2

lemma pow_le_exp_mul (n : ℕ) {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    x ^ n ≤ ((n : ℝ) / a) ^ n * Real.exp (a * x) := by
  cases n with
  | zero => simp [Real.one_le_exp (mul_nonneg ha.le hx)]
  | succ k =>
    have hn : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have h1 : a * x / (k + 1 : ℕ) ≤ Real.exp (a * x / (k + 1 : ℕ)) := by
      linarith [Real.add_one_le_exp (a * x / (k + 1 : ℕ))]
    have hpow : (a * x / (k + 1 : ℕ)) ^ (k + 1) ≤ Real.exp (a * x / (k + 1 : ℕ)) ^ (k + 1) :=
      pow_le_pow_left₀ (by positivity) h1 (k + 1)
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn.ne'] at hpow
    have halg : (a * x / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) =
        x ^ (k + 1) / (((k + 1 : ℕ) : ℝ) / a) ^ (k + 1) := by
      rw [← div_pow]; congr 1; field_simp [ha.ne', hn.ne']
    rw [halg, div_le_iff₀ (pow_pos (div_pos hn ha) _)] at hpow
    linarith [hpow]

lemma integral_exp_neg_sin_sq_le {b : ℝ} (hb : 0 < b) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (-(b * Real.sin θ ^ 2)) ≤
      2 * Real.pi ^ (3 / 2 : ℝ) / Real.sqrt b := by
  have hcont : Continuous (fun θ : ℝ => Real.exp (-(b * Real.sin θ ^ 2))) := by fun_prop
  have hi : ∀ u v : ℝ, IntervalIntegrable
      (fun θ : ℝ => Real.exp (-(b * Real.sin θ ^ 2))) volume u v :=
    fun u v => hcont.intervalIntegrable u v
  have hq1 : ∫ θ in (Real.pi / 2)..Real.pi, Real.exp (-(b * Real.sin θ ^ 2)) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-(b * Real.sin θ ^ 2)) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ => Real.exp (-(b * Real.sin θ ^ 2))) Real.pi (a := 0) (b := Real.pi / 2)
    have hsub : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [sub_zero, hsub] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [Real.sin_pi_sub]
  have hhalf : ∫ θ in Real.pi..(2 * Real.pi), Real.exp (-(b * Real.sin θ ^ 2)) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-(b * Real.sin θ ^ 2)) := by
    have h := intervalIntegral.integral_comp_add_right
      (fun θ : ℝ => Real.exp (-(b * Real.sin θ ^ 2))) Real.pi (a := 0) (b := Real.pi)
    rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [Real.sin_add_pi, neg_sq]
  have hsplit : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (-(b * Real.sin θ ^ 2)) =
      4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-(b * Real.sin θ ^ 2)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hi 0 Real.pi) (hi Real.pi (2 * Real.pi)),
      hhalf, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (Real.pi / 2))
        (hi (Real.pi / 2) Real.pi), hq1]
    ring
  rw [hsplit]
  set c : ℝ := 4 * b / Real.pi ^ 2
  have hc_pos : 0 < c := by positivity
  have hjordan : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-(b * Real.sin θ ^ 2)) ≤
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-(c * θ ^ 2)) := by
    refine intervalIntegral.integral_mono_on (by positivity) (hi 0 (Real.pi / 2))
      ((by fun_prop : Continuous fun θ : ℝ => Real.exp (-(c * θ ^ 2))).intervalIntegrable _ _)
      fun θ hθ => ?_
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have hsin := Real.mul_le_sin hθ.1 hθ.2
    have hsq : (2 / Real.pi * θ) ^ 2 ≤ Real.sin θ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by positivity) hθ.1) hsin 2
    have hc_eq : c * θ ^ 2 = b * (2 / Real.pi * θ) ^ 2 := by
      dsimp only [c]; ring
    rw [hc_eq]
    exact mul_le_mul_of_nonneg_left hsq hb.le
  have hgauss_le : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-(c * θ ^ 2)) ≤
      (1 / 2) * Real.sqrt (Real.pi / c) := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    have hG := integral_gaussian c
    have hintG : Integrable (fun x : ℝ => Real.exp (-c * x ^ 2)) :=
      integrable_exp_neg_mul_sq hc_pos
    have hIoi_eq : ∫ x in Ioi (0 : ℝ), Real.exp (-c * x ^ 2) =
        (1 / 2) * ∫ x : ℝ, Real.exp (-c * x ^ 2) := by
      have hneg : ∫ x in Iic (0 : ℝ), Real.exp (-c * x ^ 2) =
          ∫ x in Ioi (0 : ℝ), Real.exp (-c * x ^ 2) := by
        have := integral_comp_neg_Ioi (0 : ℝ) (fun x : ℝ => Real.exp (-c * x ^ 2))
        simp only [neg_zero, neg_sq] at this
        exact this.symm
      have hsum : (∫ x in Iic (0 : ℝ), Real.exp (-c * x ^ 2)) +
          (∫ x in Ioi (0 : ℝ), Real.exp (-c * x ^ 2)) = ∫ x : ℝ, Real.exp (-c * x ^ 2) := by
        rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hintG.integrableOn hintG.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
      linarith
    have hsub : ∫ x in Ioc (0 : ℝ) (Real.pi / 2), Real.exp (-(c * x ^ 2)) ≤
        ∫ x in Ioi (0 : ℝ), Real.exp (-c * x ^ 2) := by
      have hcongr : ∫ x in Ioc (0 : ℝ) (Real.pi / 2), Real.exp (-(c * x ^ 2)) =
          ∫ x in Ioc (0 : ℝ) (Real.pi / 2), Real.exp (-c * x ^ 2) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_; ring_nf
      rw [hcongr]
      exact setIntegral_mono_set hintG.integrableOn (.of_forall fun _ => (Real.exp_pos _).le)
        (ae_of_all _ fun x hx => hx.1)
    linarith [hsub, hIoi_eq, hG]
  have hsqrt_eq : 4 * ((1 / 2) * Real.sqrt (Real.pi / c)) =
      Real.pi ^ (3 / 2 : ℝ) / Real.sqrt b := by
    have hrew : Real.pi / c = Real.pi ^ 3 / (4 * b) := by
      dsimp only [c]; field_simp [Real.pi_ne_zero, hb.ne']
    have hs4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hrew, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hs4]
    have hpi3 : Real.sqrt (Real.pi ^ 3) = Real.pi ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast Real.pi 3, ← Real.rpow_mul Real.pi_pos.le]
      norm_num
    rw [hpi3]
    field_simp [Real.sqrt_ne_zero'.2 hb]
    ring
  have hpi_nn : 0 ≤ Real.pi ^ (3 / 2 : ℝ) / Real.sqrt b := by positivity
  have h2 : Real.pi ^ (3 / 2 : ℝ) / Real.sqrt b ≤ 2 * Real.pi ^ (3 / 2 : ℝ) / Real.sqrt b := by
    rw [mul_div_assoc]; linarith [hpi_nn]
  linarith [hsplit, hjordan, hgauss_le, hsqrt_eq, h2]

lemma integral_exp_neg_linear_sq_le {F κ_max ξ e₁ e₂ : ℝ}
    (hF : 0 < F) (hκmax : 0 < κ_max) :
    (1 / ‖zParam F ξ‖) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (-(F / (4 * κ_max)) *
          ((e₁ * Real.cos θ + e₂ * Real.sin θ) / ‖zParam F ξ‖) ^ 2) ≤
      (2 * Real.sqrt 2 * (Real.pi + Real.pi ^ (3 / 2 : ℝ) / Real.sqrt (F / (4 * κ_max)))) /
        Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2) := by
  set zN : ℝ := ‖zParam F ξ‖
  set e : ℝ := Real.sqrt (e₁ ^ 2 + e₂ ^ 2)
  set R : ℝ := Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)
  set a : ℝ := F / (4 * κ_max)
  have hzN_pos : 0 < zN := norm_zParam_pos hF ξ
  have ha_pos : 0 < a := by positivity
  have hR_pos : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hR_sq : R ^ 2 = zN ^ 2 + e ^ 2 := by
    dsimp only [R, zN, e]
    rw [Real.sq_sqrt (by positivity), norm_sq_zParam, Real.sq_sqrt (by positivity)]
    ring
  by_cases he : e ≤ zN
  · have hR_le : R ≤ Real.sqrt 2 * zN := by
      have hsq : R ^ 2 ≤ (Real.sqrt 2 * zN) ^ 2 := by
        rw [hR_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        nlinarith [Real.sqrt_nonneg (e₁ ^ 2 + e₂ ^ 2)]
      exact le_of_sq_le_sq_nonneg' (by positivity) hsq
    have hinv : 1 / zN ≤ Real.sqrt 2 / R := by
      rw [div_le_div_iff₀ hzN_pos hR_pos]; linarith
    have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / zN) ^ 2) ≤ 2 * Real.pi := by
      calc ∫ θ in (0 : ℝ)..(2 * Real.pi),
              Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / zN) ^ 2)
          ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) := by
            refine intervalIntegral.integral_mono_on (by positivity)
              ((by fun_prop : Continuous fun θ : ℝ =>
                Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / zN) ^ 2)).intervalIntegrable
                _ _) (intervalIntegrable_const) fun θ _ => ?_
            exact Real.exp_le_one_iff.2
              (by nlinarith [sq_nonneg ((e₁ * Real.cos θ + e₂ * Real.sin θ) / zN)])
        _ = 2 * Real.pi := by simp
    calc (1 / zN) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / zN) ^ 2)
        ≤ (Real.sqrt 2 / R) * (2 * Real.pi) :=
          mul_le_mul hinv hint_le
            (intervalIntegral.integral_nonneg (by positivity) fun _ _ => (Real.exp_pos _).le)
            (by positivity)
      _ = 2 * Real.sqrt 2 * Real.pi / R := by ring
      _ ≤ 2 * Real.sqrt 2 * (Real.pi + Real.pi ^ (3 / 2 : ℝ) / Real.sqrt a) / R := by
          refine div_le_div_of_nonneg_right ?_ hR_pos.le
          have hpos : 0 ≤ Real.pi ^ (3 / 2 : ℝ) / Real.sqrt a := by positivity
          nlinarith [Real.sqrt_nonneg 2]
  · push Not at he
    have he_pos : 0 < e := lt_trans hzN_pos he
    have hR_le : R ≤ Real.sqrt 2 * e := by
      have hsq : R ^ 2 ≤ (Real.sqrt 2 * e) ^ 2 := by
        rw [hR_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        nlinarith [hzN_pos]
      exact le_of_sq_le_sq_nonneg' (by positivity) hsq
    have hinv : 1 / e ≤ Real.sqrt 2 / R := by
      rw [div_le_div_iff₀ he_pos hR_pos]; linarith
    set ζ : ℂ := ⟨e₁, e₂⟩
    have hζ_norm : ‖ζ‖ = e := by
      rw [Complex.norm_def, Complex.normSq_apply]; dsimp only [ζ, e]; congr 1; ring
    set φ : ℝ := Complex.arg ζ
    have he1 : e₁ = e * Real.cos φ := by
      have h := Complex.cos_arg (show ζ ≠ 0 by intro h; rw [h, norm_zero] at hζ_norm; linarith)
      rw [hζ_norm] at h
      have hre : ζ.re = e₁ := rfl
      rw [hre] at h
      linarith [(eq_div_iff he_pos.ne').1 h]
    have he2 : e₂ = e * Real.sin φ := by
      have h := Complex.sin_arg ζ
      rw [hζ_norm] at h
      have him : ζ.im = e₂ := rfl
      rw [him] at h
      linarith [(eq_div_iff he_pos.ne').1 h]
    set b : ℝ := a * (e / zN) ^ 2
    have hb_pos : 0 < b := by positivity
    have hper : Function.Periodic (fun θ : ℝ =>
        Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / zN) ^ 2)) (2 * Real.pi) := by
      intro θ
      simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / zN) ^ 2) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (-(b * Real.sin θ ^ 2)) := by
      have h1 := hper.intervalIntegral_add_eq (φ + Real.pi / 2) 0
      rw [zero_add] at h1
      have h2 := intervalIntegral.integral_comp_add_right
        (fun θ : ℝ => Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / zN) ^ 2))
        (φ + Real.pi / 2) (a := 0) (b := 2 * Real.pi)
      rw [zero_add, add_comm (2 * Real.pi) (φ + Real.pi / 2)] at h2
      rw [← h1, ← h2]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hlin : e₁ * Real.cos (θ + (φ + Real.pi / 2)) +
          e₂ * Real.sin (θ + (φ + Real.pi / 2)) = -e * Real.sin θ := by
        rw [he1, he2]
        have hc : Real.cos (θ + (φ + Real.pi / 2)) =
            Real.cos (θ + Real.pi / 2) * Real.cos φ - Real.sin (θ + Real.pi / 2) * Real.sin φ := by
          rw [show θ + (φ + Real.pi / 2) = (θ + Real.pi / 2) + φ by ring, Real.cos_add]
        have hs : Real.sin (θ + (φ + Real.pi / 2)) =
            Real.sin (θ + Real.pi / 2) * Real.cos φ + Real.cos (θ + Real.pi / 2) * Real.sin φ := by
          rw [show θ + (φ + Real.pi / 2) = (θ + Real.pi / 2) + φ by ring, Real.sin_add]
        rw [hc, hs, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
        have hcs := Real.cos_sq_add_sin_sq φ
        linear_combination -e * Real.sin θ * hcs
      rw [hlin]
      congr 1
      dsimp only [b]
      ring
    rw [hshift]
    have hbd := integral_exp_neg_sin_sq_le hb_pos
    have hsqrt_b : Real.sqrt b = Real.sqrt a * (e / zN) := by
      dsimp only [b]
      rw [Real.sqrt_mul ha_pos.le, Real.sqrt_sq (by positivity)]
    have hcancel : (1 / zN) * (2 * Real.pi ^ (3 / 2 : ℝ) / Real.sqrt b) =
        (2 * Real.pi ^ (3 / 2 : ℝ) / Real.sqrt a) * (1 / e) := by
      rw [hsqrt_b]
      field_simp [hzN_pos.ne', he_pos.ne', (Real.sqrt_pos.2 ha_pos).ne']
    calc (1 / zN) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (-(b * Real.sin θ ^ 2))
        ≤ (1 / zN) * (2 * Real.pi ^ (3 / 2 : ℝ) / Real.sqrt b) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = (2 * Real.pi ^ (3 / 2 : ℝ) / Real.sqrt a) * (1 / e) := hcancel
      _ ≤ (2 * Real.pi ^ (3 / 2 : ℝ) / Real.sqrt a) * (Real.sqrt 2 / R) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 2 * Real.sqrt 2 * (Real.pi ^ (3 / 2 : ℝ) / Real.sqrt a) / R := by ring
      _ ≤ 2 * Real.sqrt 2 * (Real.pi + Real.pi ^ (3 / 2 : ℝ) / Real.sqrt a) / R := by
          refine div_le_div_of_nonneg_right ?_ hR_pos.le
          nlinarith [Real.pi_pos, Real.sqrt_nonneg 2]


end Copied

/-! ## Per-direction bound for the ζ-dependent factor -/

lemma gauss_poly_le {a a0 x K1 : ℝ} (ha0 : 0 < a0) (ha : a0 ≤ a) (hx : 0 ≤ x) (_hK1 : 0 ≤ K1) :
    (4 + K1 + 6 * x) ^ 2 * Real.exp (-(a * x)) ≤
      (2 * (4 + K1) ^ 2 + 72 * (4 / a0) ^ 2) * Real.exp (-(a / 2 * x)) := by
  have hsq : (4 + K1 + 6 * x) ^ 2 ≤ 2 * (4 + K1) ^ 2 + 72 * x ^ 2 := by
    nlinarith [sq_nonneg (4 + K1 - 6 * x)]
  have hpow := pow_le_exp_mul 2 (a := a0 / 2) (by positivity) hx
  have hpow' : x ^ 2 ≤ (4 / a0) ^ 2 * Real.exp (a0 / 2 * x) := by
    have : ((2 : ℕ) : ℝ) / (a0 / 2) = 4 / a0 := by field_simp; norm_num
    rwa [this] at hpow
  have he1 : Real.exp (-(a * x)) ≤ Real.exp (-(a / 2 * x)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have he2 : Real.exp (a0 / 2 * x) * Real.exp (-(a * x)) ≤ Real.exp (-(a / 2 * x)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have hE := Real.exp_pos (-(a * x))
  calc (4 + K1 + 6 * x) ^ 2 * Real.exp (-(a * x))
      ≤ (2 * (4 + K1) ^ 2 + 72 * x ^ 2) * Real.exp (-(a * x)) := by gcongr
    _ ≤ 2 * (4 + K1) ^ 2 * Real.exp (-(a / 2 * x)) +
          72 * ((4 / a0) ^ 2 * (Real.exp (a0 / 2 * x) * Real.exp (-(a * x)))) := by
        nlinarith [mul_le_mul_of_nonneg_right hpow' hE.le]
    _ ≤ 2 * (4 + K1) ^ 2 * Real.exp (-(a / 2 * x)) +
          72 * ((4 / a0) ^ 2 * Real.exp (-(a / 2 * x))) := by gcongr
    _ = _ := by ring

/-- The polydisc radius. -/
def rad (Flo κmin : ℝ) : ℝ := min (Flo / 32) (κmin / 64)

/-- The constant of the per-direction majorant. -/
def Kw (Flo κmax : ℝ) : ℝ :=
  2 * (2 * (4 + 4 * κmax / Flo) ^ 2 + 72 * (4 / (Flo / (4 * κmax))) ^ 2)

/-- The per-direction majorant (the integrand of the #1689 θ-integral lemma). -/
def Mθ (κmax F ξ p : ℝ) : ℝ :=
  1 / ‖zParam F ξ‖ * Real.exp (-(F / (4 * (2 * κmax))) * (p / ‖zParam F ξ‖) ^ 2)

lemma Mraw_le {Flo κmax F ξ p κq : ℝ} (hFlo : 0 < Flo) (hF : Flo ≤ F) (hκ : 0 < κq)
    (hκq : κq ≤ κmax) :
    (2 / Real.sqrt (F ^ 2 + ξ ^ 2)) * Real.exp (-(F * p ^ 2) / (4 * κq * (F ^ 2 + ξ ^ 2))) *
        (2 + 4 * (|p| / Real.sqrt (F ^ 2 + ξ ^ 2)) +
          4 * (|p| / Real.sqrt (F ^ 2 + ξ ^ 2)) ^ 2 + 4 * κq / F) ^ 2 ≤
      Kw Flo κmax * Mθ κmax F ξ p := by
  have hF0 : 0 < F := lt_of_lt_of_le hFlo hF
  have hκmax : 0 < κmax := lt_of_lt_of_le hκ hκq
  set N := Real.sqrt (F ^ 2 + ξ ^ 2)
  have hN : 0 < N := Real.sqrt_pos.2 (by positivity)
  have hNz : ‖zParam F ξ‖ = N := norm_zParam_eq F ξ
  set T := |p| / N
  have hT0 : 0 ≤ T := by positivity
  have hT2 : T ^ 2 = (p / N) ^ 2 := by simp only [T, div_pow, sq_abs]
  set K1 := 4 * κmax / Flo
  have hK1 : 0 ≤ K1 := by positivity
  have hpoly : 2 + 4 * T + 4 * T ^ 2 + 4 * κq / F ≤ 4 + K1 + 6 * T ^ 2 := by
    have h1 : 4 * κq / F ≤ K1 := by
      simp only [K1]; rw [div_le_div_iff₀ hF0 hFlo]; nlinarith
    nlinarith [sq_nonneg (T - 1)]
  have hpoly2 : (2 + 4 * T + 4 * T ^ 2 + 4 * κq / F) ^ 2 ≤ (4 + K1 + 6 * T ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hpoly 2
  set a := F / (4 * κmax)
  have hexp : Real.exp (-(F * p ^ 2) / (4 * κq * (F ^ 2 + ξ ^ 2))) ≤ Real.exp (-(a * T ^ 2)) := by
    apply Real.exp_le_exp.2
    have hN2 : N ^ 2 = F ^ 2 + ξ ^ 2 := Real.sq_sqrt (by positivity)
    rw [hT2, div_pow, hN2]
    simp only [a]
    rw [neg_div, neg_le_neg_iff]
    have hD : 0 < F ^ 2 + ξ ^ 2 := by positivity
    rw [show F / (4 * κmax) * (p ^ 2 / (F ^ 2 + ξ ^ 2)) = F * p ^ 2 / (4 * κmax * (F ^ 2 + ξ ^ 2))
      by field_simp]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have ha0 : 0 < Flo / (4 * κmax) := by positivity
  have ha : Flo / (4 * κmax) ≤ a := by simp only [a]; gcongr
  have hg := gauss_poly_le ha0 ha (sq_nonneg T) hK1
  unfold Kw Mθ
  rw [hNz, ← hT2]
  have hexp' : -(F / (4 * (2 * κmax))) * T ^ 2 = -(a / 2 * T ^ 2) := by simp only [a]; ring
  rw [hexp']
  calc 2 / N * Real.exp (-(F * p ^ 2) / (4 * κq * (F ^ 2 + ξ ^ 2))) *
        (2 + 4 * T + 4 * T ^ 2 + 4 * κq / F) ^ 2
      ≤ 2 / N * Real.exp (-(a * T ^ 2)) * (4 + K1 + 6 * T ^ 2) ^ 2 := by gcongr
    _ = 2 / N * ((4 + K1 + 6 * T ^ 2) ^ 2 * Real.exp (-(a * T ^ 2))) := by ring
    _ ≤ 2 / N * ((2 * (4 + K1) ^ 2 + 72 * (4 / (Flo / (4 * κmax))) ^ 2) *
          Real.exp (-(a / 2 * T ^ 2))) := by gcongr
    _ = _ := by simp only [K1]; ring

lemma contDiffAt_RrS_sec (ζ : E3) (i j : Fin 6) (θ : ℝ) {n : WithTop ℕ∞} {q : P5}
    (hF : 0 < q 0) (hκ : bendL θ q ≠ 0) :
    ContDiffAt ℝ n (fun y => RrS ζ i j y θ) q := by
  have h := contDiffAt_RrS ζ i j (n := n) (x := (q, θ)) hF hκ
  have hm : ContDiffAt ℝ n (fun y : P5 => (y, θ)) q := contDiffAt_id.prodMk contDiffAt_const
  exact h.comp q hm

lemma rad_pos {Flo κmin : ℝ} (hFlo : 0 < Flo) (hκmin : 0 < κmin) : 0 < rad Flo κmin :=
  lt_min (by positivity) (by positivity)

/-- Every derivative of order `k ≤ 3` of the ζ-dependent factor in `q`, at one direction `θ`. -/
lemma RrS_deriv_le (ζ : E3) (i j : Fin 6) (θ : ℝ) {Flo κmin κmax : ℝ} (hFlo : 0 < Flo)
    (hκmin : 0 < κmin) {q : P5} (hq0 : Flo ≤ q 0) (hqk : κmin ≤ bendL θ q)
    (hqK : bendL θ q ≤ κmax) {k : ℕ} (hk : k ≤ 3) :
    ‖iteratedFDeriv ℝ k (fun y => RrS ζ i j y θ) q‖ ≤
      6 * (k.factorial * (Kw Flo κmax * Mθ κmax (q 0) (ζ 0) (ζ 1 * Real.cos θ + ζ 2 * Real.sin θ))
        / rad Flo κmin ^ k) := by
  have hρ := rad_pos hFlo hκmin
  have hρ1 : rad Flo κmin ≤ Flo / 32 := min_le_left _ _
  have hρ2 : rad Flo κmin ≤ κmin / 64 := min_le_right _ _
  have hF : 0 < q 0 := lt_of_lt_of_le hFlo hq0
  have hκ : 0 < bendL θ q := lt_of_lt_of_le hκmin hqk
  apply polar_le hk
  · intro m σ
    exact (contDiffAt_RrS_sec ζ i j θ (n := ⊤) hF hκ.ne').iteratedFDeriv_comp_perm m σ
  · intro v hv
    set O : Set P5 := {y | 0 < y 0 ∧ 0 < bendL θ y}
    have hO : IsOpen O := (isOpen_lt (continuous_const (y := (0:ℝ))) (continuous_apply 0)).inter
      (isOpen_lt (continuous_const (y := (0:ℝ))) (bendL θ).continuous)
    have hfO : ContDiffOn ℝ 3 (fun y => RrS ζ i j y θ) O := fun y hy =>
      (contDiffAt_RrS_sec ζ i j θ hy.1 hy.2.ne').contDiffWithinAt
    have hv0 : |v 0| ≤ 1 := by
      have := norm_le_pi_norm v 0
      rw [Real.norm_eq_abs] at this; linarith
    have hκv : |bendL θ v| ≤ 2 := by have := abs_bendL_le θ v; nlinarith
    have hsmall : ∀ τ : ℂ, ‖τ‖ ≤ 2 * rad Flo κmin →
        ‖τ‖ * |v 0| ≤ q 0 / 16 ∧ ‖τ‖ * |bendL θ v| ≤ bendL θ q / 16 := by
      intro τ hτ
      constructor
      · calc ‖τ‖ * |v 0| ≤ (2 * rad Flo κmin) * 1 :=
              mul_le_mul hτ hv0 (abs_nonneg _) (by positivity)
          _ ≤ q 0 / 16 := by linarith
      · calc ‖τ‖ * |bendL θ v| ≤ (2 * rad Flo κmin) * 2 :=
              mul_le_mul hτ hκv (abs_nonneg _) (by positivity)
          _ ≤ bendL θ q / 16 := by linarith
    refine norm_iteratedFDeriv_diag_le hO hfO ⟨hF, hκ⟩ v (k := k) (by exact_mod_cast hk) hρ
      (φ := Rext (q 0) (v 0) (bendL θ q) (bendL θ v) (ζ 0) (ζ 1 * Real.cos θ + ζ 2 * Real.sin θ)
        (Real.cos θ) (Real.sin θ) i j) ?_ (fun t _ => (Rext_ofReal ζ i j q v θ t).symm) ?_
    · intro τ hτ
      have hτ' : ‖τ‖ ≤ 2 * rad Flo κmin := by
        rw [mem_ball_zero_iff] at hτ; exact hτ.le
      exact (differentiableAt_Rext _ _ _ i j hF hκ (hsmall τ hτ').1
        (hsmall τ hτ').2).differentiableWithinAt
    · intro τ hτ
      have hτ' : ‖τ‖ ≤ 2 * rad Flo κmin := by
        rw [mem_sphere_zero_iff_norm] at hτ; rw [hτ]; linarith
      exact (norm_Rext_le _ _ _ i j hF hκ (hsmall τ hτ').1 (hsmall τ hτ').2
        (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)).trans (Mraw_le hFlo hq0 hκ hqK)

lemma contDiffOn_Wc {S : ℝ} {χ : ℝ → ℝ} (hS : 0 ≤ S) (hχ : Continuous χ) (θ : ℝ) :
    ContDiffOn ℝ 3 (fun y => Wc S χ y θ) {y : P5 | 0 < bendL θ y} := by
  have hfun : (fun y => Wc S χ y θ) = fun y => Wfun S χ (wMap θ y) := by
    funext y; rw [Wc_eq hS]
  rw [hfun]
  exact (contDiffOn_Wfun (S := S) hχ).comp (wMap θ).contDiff.contDiffOn
    (fun y hy => by simpa [wMap] using hy)

lemma Kw_nonneg {Flo κmax : ℝ} (hFlo : 0 < Flo) (hκmax : 0 < κmax) : 0 ≤ Kw Flo κmax := by
  unfold Kw; positivity

lemma Mθ_nonneg (κmax F ξ p : ℝ) : 0 ≤ Mθ κmax F ξ p := by
  unfold Mθ; positivity

/-- The ζ-dependent factor, every order `≤ 3`, with a common radius `≤ 1`. -/
lemma RrS_deriv_le' (ζ : E3) (i j : Fin 6) (θ : ℝ) {Flo κmin κmax : ℝ} (hFlo : 0 < Flo)
    (hκmin : 0 < κmin) {q : P5} (hq0 : Flo ≤ q 0) (hqk : κmin ≤ bendL θ q)
    (hqK : bendL θ q ≤ κmax) {k : ℕ} (hk : k ≤ 3) :
    ‖iteratedFDeriv ℝ k (fun y => RrS ζ i j y θ) q‖ ≤
      36 * (Kw Flo κmax * Mθ κmax (q 0) (ζ 0) (ζ 1 * Real.cos θ + ζ 2 * Real.sin θ))
        / min (rad Flo κmin) 1 ^ 3 := by
  have hκmax : 0 < κmax := by linarith
  have h := RrS_deriv_le ζ i j θ hFlo hκmin hq0 hqk hqK hk
  set KM := Kw Flo κmax * Mθ κmax (q 0) (ζ 0) (ζ 1 * Real.cos θ + ζ 2 * Real.sin θ)
  have hKM : 0 ≤ KM := mul_nonneg (Kw_nonneg hFlo hκmax) (Mθ_nonneg _ _ _ _)
  have hρ := rad_pos hFlo hκmin
  set ρ' := min (rad Flo κmin) 1
  have hρ' : 0 < ρ' := lt_min hρ one_pos
  have hρ'1 : ρ' ≤ 1 := min_le_right _ _
  have hρρ : ρ' ≤ rad Flo κmin := min_le_left _ _
  have hfac : (k.factorial : ℝ) ≤ 6 := by
    interval_cases k <;> norm_num [Nat.factorial]
  have hpow : ρ' ^ 3 ≤ rad Flo κmin ^ k :=
    (pow_le_pow_of_le_one hρ'.le hρ'1 hk).trans (pow_le_pow_left₀ hρ'.le hρρ k)
  refine h.trans ?_
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have : 6 * (↑k.factorial * KM) * ρ' ^ 3 ≤ 36 * KM * rad Flo κmin ^ k := by
    have h1 : (k.factorial : ℝ) * KM ≤ 6 * KM := mul_le_mul_of_nonneg_right hfac hKM
    have h2 : 0 ≤ (k.factorial : ℝ) * KM := by positivity
    calc 6 * (↑k.factorial * KM) * ρ' ^ 3 ≤ 6 * (6 * KM) * rad Flo κmin ^ k := by gcongr
      _ = 36 * KM * rad Flo κmin ^ k := by ring
  linarith

/-- The majorant of the `q`-derivatives of the integrand, at one direction. -/
def Bθ (Flo κmin κmax MW : ℝ) (ζ : E3) (F θ : ℝ) : ℝ :=
  8 * MW * (36 * (Kw Flo κmax * Mθ κmax F (ζ 0) (ζ 1 * Real.cos θ + ζ 2 * Real.sin θ))
    / min (rad Flo κmin) 1 ^ 3)

lemma G_deriv_le {S : ℝ} {χ : ℝ → ℝ} (hS : 0 ≤ S) (hχ : Continuous χ) (ζ : E3) (i j : Fin 6)
    (θ : ℝ) {Flo Fhi κmin κmax MW : ℝ} (hFlo : 0 < Flo) (hκmin : 0 < κmin) (hMW0 : 0 ≤ MW)
    (hMW : ∀ (q : P5), Flo ≤ q 1 → q 1 ≤ Fhi → κmin ≤ bendL θ q → bendL θ q ≤ κmax →
      ∀ i : ℕ, i ≤ 3 → ‖iteratedFDeriv ℝ i (fun y => Wc S χ y θ) q‖ ≤ MW)
    {q : P5} (hq0 : Flo ≤ q 0) (hq1 : Flo ≤ q 1) (hq1' : q 1 ≤ Fhi) (hqk : κmin ≤ bendL θ q)
    (hqK : bendL θ q ≤ κmax) {k : ℕ} (hk : k ≤ 3) :
    ‖iteratedFDeriv ℝ k (fun y => Wc S χ y θ * Rr ζ i j y θ) q‖ ≤
      Bθ Flo κmin κmax MW ζ (q 0) θ := by
  rw [Rr_eq_RrS]
  have hκmax : 0 < κmax := by linarith
  set O : Set P5 := {y | 0 < y 0 ∧ 0 < bendL θ y}
  have hO : IsOpen O := (isOpen_lt (continuous_const (y := (0:ℝ))) (continuous_apply 0)).inter
    (isOpen_lt (continuous_const (y := (0:ℝ))) (bendL θ).continuous)
  have hqO : q ∈ O := ⟨by linarith, by linarith⟩
  have hW : ContDiffOn ℝ 3 (fun y => Wc S χ y θ) O :=
    (contDiffOn_Wc hS hχ θ).mono fun y hy => hy.2
  have hR : ContDiffOn ℝ 3 (fun y => RrS ζ i j y θ) O := fun y hy =>
    (contDiffAt_RrS_sec ζ i j θ hy.1 hy.2.ne').contDiffWithinAt
  rw [← iteratedFDerivWithin_of_isOpen k hO hqO]
  refine (norm_iteratedFDerivWithin_mul_le hW hR hO.uniqueDiffOn hqO
    (by exact_mod_cast hk)).trans ?_
  set R0 := 36 * (Kw Flo κmax * Mθ κmax (q 0) (ζ 0) (ζ 1 * Real.cos θ + ζ 2 * Real.sin θ))
    / min (rad Flo κmin) 1 ^ 3
  have hR0 : 0 ≤ R0 := by
    have := mul_nonneg (Kw_nonneg hFlo hκmax) (Mθ_nonneg κmax (q 0) (ζ 0)
      (ζ 1 * Real.cos θ + ζ 2 * Real.sin θ))
    have := rad_pos hFlo hκmin
    have : 0 < min (rad Flo κmin) 1 := lt_min this one_pos
    positivity
  have hterm : ∀ m ∈ Finset.range (k + 1),
      (k.choose m : ℝ) * ‖iteratedFDerivWithin ℝ m (fun y => Wc S χ y θ) O q‖ *
        ‖iteratedFDerivWithin ℝ (k - m) (fun y => RrS ζ i j y θ) O q‖ ≤
          (k.choose m : ℝ) * (MW * R0) := by
    intro m hm
    have hm' : m ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    rw [iteratedFDerivWithin_of_isOpen m hO hqO, iteratedFDerivWithin_of_isOpen (k - m) hO hqO]
    have h1 := hMW q hq1 hq1' hqk hqK m (by omega)
    have h2 := RrS_deriv_le' ζ i j θ hFlo hκmin hq0 hqk hqK (k := k - m) (by omega)
    rw [mul_assoc]
    gcongr
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsum : (∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ)) ≤ 8 := by
    have : (∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ)) = 2 ^ k := by
      exact_mod_cast Nat.sum_range_choose k
    rw [this]
    calc (2 : ℝ) ^ k ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hk
      _ = 8 := by norm_num
  unfold Bθ
  calc (∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ)) * (MW * R0) ≤ 8 * (MW * R0) := by
        gcongr
    _ = _ := by ring

/-! ## The parameter set -/

/-- The parameter set of the handoff: frequencies in `(F_lo, F_hi)`, bending form pinched
between `κ_min` and `κ_max` in every direction. -/
def paramSet (Flo Fhi κmin κmax : ℝ) : Set P5 :=
  {q | Flo < q 0 ∧ q 0 < Fhi ∧ Flo < q 1 ∧ q 1 < Fhi ∧
    ∀ θ : ℝ, κmin < bendForm (q 2) (q 3) (q 4) (Real.cos θ) (Real.sin θ) ∧
      bendForm (q 2) (q 3) (q 4) (Real.cos θ) (Real.sin θ) < κmax}

lemma bendL_periodic (θ : ℝ) (q : P5) :
    bendL (θ - (⌊θ / (2 * π)⌋ : ℤ) * (2 * π)) q = bendL θ q := by
  rw [bendL_apply, bendL_apply, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]

lemma reduce_mem_Icc (θ : ℝ) :
    θ - (⌊θ / (2 * π)⌋ : ℤ) * (2 * π) ∈ Set.Icc 0 (2 * π) := by
  have hπ : 0 < 2 * π := by positivity
  have h1 := Int.floor_le (θ / (2 * π))
  have h2 := Int.lt_floor_add_one (θ / (2 * π))
  have e : θ = θ / (2 * π) * (2 * π) := by field_simp
  constructor
  · nlinarith
  · nlinarith

lemma continuous_bendL_joint : Continuous fun x : P5 × ℝ => bendL x.2 x.1 := by
  have : (fun x : P5 × ℝ => bendL x.2 x.1) = fun x =>
      bendForm (x.1 2) (x.1 3) (x.1 4) (Real.cos x.2) (Real.sin x.2) := by
    funext x; exact bendL_apply _ _
  rw [this]; unfold bendForm; fun_prop

lemma isOpen_paramSet (Flo Fhi κmin κmax : ℝ) : IsOpen (paramSet Flo Fhi κmin κmax) := by
  have hset : paramSet Flo Fhi κmin κmax =
      {q : P5 | Flo < q 0} ∩ {q | q 0 < Fhi} ∩ {q | Flo < q 1} ∩ {q | q 1 < Fhi} ∩
        {q | ∀ θ : ℝ, κmin < bendL θ q ∧ bendL θ q < κmax} := by
    ext q; simp only [paramSet, bendL_apply, Set.mem_ofPred_eq, Set.mem_inter_iff, and_assoc]
  rw [hset]
  refine (((((isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt (continuous_apply 0) continuous_const)).inter
    (isOpen_lt continuous_const (continuous_apply 1))).inter
    (isOpen_lt (continuous_apply 1) continuous_const))).inter ?_
  rw [isOpen_iff_mem_nhds]
  intro q0 hq0
  have hK : IsCompact (Set.Icc (0 : ℝ) (2 * π)) := isCompact_Icc
  have hev : ∀ᶠ q in nhds q0, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π),
      κmin < bendL θ q ∧ bendL θ q < κmax := by
    refine hK.eventually_forall_of_forall_eventually fun θ _ => ?_
    have hopen : IsOpen {x : P5 × ℝ | κmin < bendL x.2 x.1 ∧ bendL x.2 x.1 < κmax} :=
      (isOpen_lt continuous_const continuous_bendL_joint).inter
        (isOpen_lt continuous_bendL_joint continuous_const)
    exact hopen.mem_nhds (hq0 θ)
  filter_upwards [hev] with q hq θ
  rw [← bendL_periodic θ q]
  exact hq _ (reduce_mem_Icc θ)

/-! ## Joint smoothness of the integrand -/

lemma contDiff_bendL_joint : ContDiff ℝ ⊤ (fun x : P5 × ℝ => bendL x.2 x.1) := by
  have : (fun x : P5 × ℝ => bendL x.2 x.1) = fun x =>
      bendForm (x.1 2) (x.1 3) (x.1 4) (Real.cos x.2) (Real.sin x.2) := by
    funext x; exact bendL_apply _ _
  rw [this]; unfold bendForm; fun_prop

lemma contDiffOn_G {S : ℝ} {χ : ℝ → ℝ} (hS : 0 ≤ S) (hχ : Continuous χ) (ζ : E3) (i j : Fin 6)
    {U : Set P5} (hU : ∀ q ∈ U, 0 < q 0 ∧ ∀ θ, 0 < bendL θ q) {k : Set ℝ} :
    ContDiffOn ℝ 3 (Function.uncurry fun x θ => Wc S χ x θ * Rr ζ i j x θ) (U ×ˢ k) := by
  intro x hx
  obtain ⟨h0, hb⟩ := hU x.1 hx.1
  apply ContDiffAt.contDiffWithinAt
  have hR := contDiffAt_RrS ζ i j (n := 3) (x := x) h0 (hb x.2).ne'
  have hWm : ContDiffAt ℝ 3 (fun y : P5 × ℝ => Wfun S χ (y.1 1, bendL y.2 y.1)) x := by
    have hin : (x.1 1, bendL x.2 x.1) ∈ {z : ℝ × ℝ | 0 < z.2} := hb x.2
    have h1 := (contDiffOn_Wfun (S := S) hχ).contDiffAt (isOpen_pos2.mem_nhds hin)
    have ha : ContDiff ℝ 3 (fun y : P5 × ℝ => y.1 1) := by fun_prop
    have hb : ContDiff ℝ 3 (fun y : P5 × ℝ => bendL y.2 y.1) := contDiff_bendL_joint.of_le le_top
    have h2 : ContDiffAt ℝ 3 (fun y : P5 × ℝ => (y.1 1, bendL y.2 y.1)) x :=
      (ha.prodMk hb).contDiffAt
    exact ContDiffAt.comp (g := Wfun S χ) x h1 h2
  have hfun : Function.uncurry (fun x θ => Wc S χ x θ * Rr ζ i j x θ) =
      fun y : P5 × ℝ => Wfun S χ (y.1 1, bendL y.2 y.1) * RrS ζ i j y.1 y.2 := by
    funext y
    change Wc S χ y.1 y.2 * Rr ζ i j y.1 y.2 = _
    rw [Rr_eq_RrS, Wc_eq hS]
    rfl
  rw [hfun]; exact hWm.mul hR

lemma paramSet_pos {Flo Fhi κmin κmax : ℝ} (hFlo : 0 < Flo) (hκmin : 0 < κmin) :
    ∀ q ∈ paramSet Flo Fhi κmin κmax, 0 < q 0 ∧ ∀ θ, 0 < bendL θ q := by
  intro q hq
  refine ⟨by linarith [hq.1], fun θ => ?_⟩
  rw [bendL_apply]; linarith [(hq.2.2.2.2 θ).1]

/-! ## The ξ-weight -/

lemma norm_sq_E3 (ζ : E3) : ‖ζ‖ ^ 2 = ζ 0 ^ 2 + ζ 1 ^ 2 + ζ 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

lemma sqrt_weight_le {Flo F : ℝ} (hFlo : 0 < Flo) (hF : Flo ≤ F) (ζ : E3) :
    min Flo 1 * Real.sqrt (1 + ‖ζ‖ ^ 2) ≤
      Real.sqrt (F ^ 2 + ζ 0 ^ 2 + ζ 1 ^ 2 + ζ 2 ^ 2) := by
  set m := min Flo 1
  have hm0 : 0 < m := lt_min hFlo one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  have hmF : m ≤ F := (min_le_left _ _).trans hF
  rw [← Real.sqrt_sq hm0.le, ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [norm_sq_E3]
  have h1 : m ^ 2 ≤ F ^ 2 := pow_le_pow_left₀ hm0.le hmF 2
  have h2 : m ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (ζ 0), sq_nonneg (ζ 1), sq_nonneg (ζ 2)]

/-! ## The integral bound -/

/-- The θ-integral constant, uniform over `F ≥ F_lo`. -/
def Aθ (Flo κmax : ℝ) : ℝ :=
  2 * Real.sqrt 2 * (π + π ^ (3 / 2 : ℝ) / Real.sqrt (Flo / (4 * (2 * κmax))))

lemma integral_Mθ_le {Flo κmax F : ℝ} (hFlo : 0 < Flo) (hF : Flo ≤ F) (hκmax : 0 < κmax)
    (ζ : E3) :
    ∫ θ in Set.Ioc 0 (2 * π), Mθ κmax F (ζ 0) (ζ 1 * Real.cos θ + ζ 2 * Real.sin θ) ≤
      Aθ Flo κmax / (min Flo 1 * Real.sqrt (1 + ‖ζ‖ ^ 2)) := by
  have hF0 : 0 < F := lt_of_lt_of_le hFlo hF
  rw [← intervalIntegral.integral_of_le (by positivity)]
  unfold Mθ
  rw [intervalIntegral.integral_const_mul]
  refine (integral_exp_neg_linear_sq_le (κ_max := 2 * κmax) (e₁ := ζ 1) (e₂ := ζ 2)
    (ξ := ζ 0) hF0 (by positivity)).trans ?_
  have hm0 : 0 < min Flo 1 * Real.sqrt (1 + ‖ζ‖ ^ 2) :=
    mul_pos (lt_min hFlo one_pos) (Real.sqrt_pos.2 (by positivity))
  have hnum : 2 * Real.sqrt 2 * (π + π ^ (3 / 2 : ℝ) / Real.sqrt (F / (4 * (2 * κmax)))) ≤
      Aθ Flo κmax := by
    unfold Aθ
    have hs1 : 0 < Real.sqrt (Flo / (4 * (2 * κmax))) := Real.sqrt_pos.2 (by positivity)
    have hs2 : Real.sqrt (Flo / (4 * (2 * κmax))) ≤ Real.sqrt (F / (4 * (2 * κmax))) :=
      Real.sqrt_le_sqrt (by gcongr)
    gcongr
  have hnum0 : 0 ≤ Aθ Flo κmax := by unfold Aθ; positivity
  calc 2 * Real.sqrt 2 * (π + π ^ (3 / 2 : ℝ) / Real.sqrt (F / (4 * (2 * κmax)))) /
        Real.sqrt (F ^ 2 + ζ 0 ^ 2 + ζ 1 ^ 2 + ζ 2 ^ 2)
      ≤ Aθ Flo κmax / Real.sqrt (F ^ 2 + ζ 0 ^ 2 + ζ 1 ^ 2 + ζ 2 ^ 2) := by
        gcongr
    _ ≤ Aθ Flo κmax / (min Flo 1 * Real.sqrt (1 + ‖ζ‖ ^ 2)) :=
        div_le_div_of_nonneg_left hnum0 hm0 (sqrt_weight_le hFlo hF ζ)

/-- **The parameter-derivative symbol bound** on the handoff's parameter set. -/
theorem exists_paramSymbolBound {S : ℝ} {χ : ℝ → ℝ} (hS : 0 < S) (hχ : Continuous χ)
    {Flo Fhi κmin κmax : ℝ} (hFlo : 0 < Flo) (hκmin : 0 < κmin) (hκ : κmin ≤ κmax) :
    ∃ C, ParamSymbolBound S χ (paramSet Flo Fhi κmin κmax) C := by
  have hκmax : 0 < κmax := lt_of_lt_of_le hκmin hκ
  obtain ⟨MW, hMW0, hMW⟩ := Wc_deriv_bound (S := S) (χ := χ) hS.le hχ (Flo := Flo) (Fhi := Fhi)
    (κmin := κmin) (κmax := κmax) hκmin
  set ρ' := min (rad Flo κmin) 1
  set c := 8 * MW * 36 * Kw Flo κmax / ρ' ^ 3
  have hρ' : 0 < ρ' := lt_min (rad_pos hFlo hκmin) one_pos
  have hc : 0 ≤ c := by
    have := Kw_nonneg hFlo hκmax; positivity
  refine ⟨c * (Aθ Flo κmax / min Flo 1), isOpen_paramSet _ _ _ _, fun ζ i j => ⟨?_, ?_⟩⟩
  · have hfun : (fun q => symP S χ q ζ i j) =
        fun x => ∫ θ in Set.Ioc 0 (2 * π), Wc S χ x θ * Rr ζ i j x θ := by
      funext q; exact symP_eq S χ q ζ i j
    rw [hfun]
    exact ContDiffOn.parametric_integral (isOpen_paramSet _ _ _ _)
      (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)) Set.Ioc_subset_Icc_self
      (contDiffOn_G hS.le hχ ζ i j (paramSet_pos hFlo hκmin)) (by simp [ENNReal.mul_eq_top])
  · intro q hq k hk
    have hfun : (fun q => symP S χ q ζ i j) =
        fun x => ∫ θ in Set.Ioc 0 (2 * π), Wc S χ x θ * Rr ζ i j x θ := by
      funext q; exact symP_eq S χ q ζ i j
    rw [hfun]
    have hq0 : Flo ≤ q 0 := hq.1.le
    have hint : IntegrableOn (fun θ => Bθ Flo κmin κmax MW ζ (q 0) θ) (Set.Ioc 0 (2 * π)) := by
      apply Continuous.integrableOn_Ioc
      unfold Bθ Mθ; fun_prop
    refine (norm_iteratedFDeriv_setIntegral_le (isOpen_paramSet _ _ _ _)
      (contDiffOn_G hS.le hχ ζ i j (paramSet_pos hFlo hκmin)) hq hk hint fun θ => ?_).trans ?_
    · have hb := hq.2.2.2.2 θ
      rw [← bendL_apply] at hb
      exact G_deriv_le hS.le hχ ζ i j θ hFlo hκmin hMW0 (hMW θ) hq0 hq.2.2.1.le hq.2.2.2.1.le
        hb.1.le hb.2.le hk
    · have hBθ : (fun θ => Bθ Flo κmin κmax MW ζ (q 0) θ) =
          fun θ => c * Mθ κmax (q 0) (ζ 0) (ζ 1 * Real.cos θ + ζ 2 * Real.sin θ) := by
        funext θ; unfold Bθ; simp only [c]; ring
      rw [hBθ, integral_const_mul]
      have hm : 0 < min Flo 1 := lt_min hFlo one_pos
      have hw : 0 < Real.sqrt (1 + ‖ζ‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
      calc c * ∫ θ in Set.Ioc 0 (2 * π), Mθ κmax (q 0) (ζ 0) (ζ 1 * Real.cos θ + ζ 2 * Real.sin θ)
          ≤ c * (Aθ Flo κmax / (min Flo 1 * Real.sqrt (1 + ‖ζ‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left (integral_Mθ_le hFlo hq0 hκmax ζ) hc
        _ = c * (Aθ Flo κmax / min Flo 1) / Real.sqrt (1 + ‖ζ‖ ^ 2) := by
            field_simp

/-! ## Convexity of the parameter set -/

/-- The parameter set is convex (each condition is affine in `q`). -/
theorem convex_paramSet (Flo Fhi κmin κmax : ℝ) : Convex ℝ (paramSet Flo Fhi κmin κmax) := by
  intro x hx y hy a b ha hb hab
  have hlin : ∀ θ : ℝ, bendForm ((a • x + b • y) 2) ((a • x + b • y) 3) ((a • x + b • y) 4)
      (Real.cos θ) (Real.sin θ) = a * bendForm (x 2) (x 3) (x 4) (Real.cos θ) (Real.sin θ) +
        b * bendForm (y 2) (y 3) (y 4) (Real.cos θ) (Real.sin θ) := by
    intro θ; simp only [bendForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hc : ∀ (u v lo : ℝ), lo < u → lo < v → lo < a * u + b * v := by
    intro u v lo hu hv
    rcases ha.eq_or_lt with h | h
    · subst h; rw [zero_add] at hab; subst hab; simpa using hv
    · have e : lo = a * lo + b * lo := by rw [← add_mul, hab, one_mul]
      nlinarith [mul_pos h (sub_pos.2 hu), mul_nonneg hb (sub_pos.2 hv).le]
  have hc' : ∀ (u v hi : ℝ), u < hi → v < hi → a * u + b * v < hi := by
    intro u v hi hu hv
    rcases ha.eq_or_lt with h | h
    · subst h; rw [zero_add] at hab; subst hab; simpa using hv
    · have e : hi = a * hi + b * hi := by rw [← add_mul, hab, one_mul]
      nlinarith [mul_pos h (sub_pos.2 hu), mul_nonneg hb (sub_pos.2 hv).le]
  simp only [paramSet, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  refine ⟨hc _ _ _ hx.1 hy.1, hc' _ _ _ hx.2.1 hy.2.1, hc _ _ _ hx.2.2.1 hy.2.2.1,
    hc' _ _ _ hx.2.2.2.1 hy.2.2.2.1, fun θ => ?_⟩
  have e := hlin θ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
  rw [e]
  exact ⟨hc _ _ _ (hx.2.2.2.2 θ).1 (hy.2.2.2.2 θ).1, hc' _ _ _ (hx.2.2.2.2 θ).2 (hy.2.2.2.2 θ).2⟩

end MathlibExt.Analysis.Scattering.ParamSymbolBound3D
