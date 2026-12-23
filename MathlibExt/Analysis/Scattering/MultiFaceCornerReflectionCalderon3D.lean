/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsakovPartialDataCalderon3D
public import MathlibExt.Analysis.Scattering.KSUSingleFaceCalderon3D

/-!
# Multi-Face Corner Reflection and KSU Pole Symmetry for 3D Calderón (AH75)

Geometric reflection layer for the Kenig–Salo (2013) hybrid partial-data Calderón problem on the
cube `Q_L = [-L/2, L/2]³`, with the unmeasured flat faces `{x j = -L/2}` reflected away.

## Architecture

1. **Section 1 — Coordinate reflections across `{x j = -L/2}`.** `reflNeg j L`, the fold
   `negFold L t = |t + L/2| - L/2`, and the even reflection `evenReflNeg j L γ`, conjugated to
   `AH67`'s `evenReflect0` by the coordinate isometry `swapNeg j`. `contDiff_evenReflNeg`: the
   even reflection is `C²` when `∂_j γ = 0` on `{x j = -L/2}`.
2. **Section 2 — 2-face wedge and 3-face corner even reflections.** `wedgeReflect L γ`
   (faces `{x 1 = -L/2}`, `{x 2 = -L/2}`) and `cornerReflect L γ` (all three faces
   `{x j = -L/2}`): `C²` (`contDiff_wedgeReflect`, `contDiff_cornerReflect`), invariant under
   every reflection of the group, equal to `γ` on the original octant side, bounds preserved, and
   `cornerReflect L γ - 1` supported in the closed cube `|x j + L/2| ≤ L - δ` of the doubled
   corner cube `[-3L/2, L/2]³` when `γ = 1` within `δ` of the three measured faces
   (`HasMeasuredFacesCollar`; ZERO collar on the three unmeasured faces).
3. **Section 3 — Odd test functions and 3-face local DtN data.** `cornerOdd L φ` vanishes on all
   three unmeasured faces, so it is an admissible Dirichlet input and Neumann test for the
   3-face local data `HasEqualWeakH1CornerFaceDtN`.
4. **Section 4 — Corner-peaked witness.** `cornerPeakedCond L c` is `C²`, `1 + c` at the corner
   `(-L/2, -L/2, -L/2)` (on all three unmeasured faces), has `∂_j γ = 0` on each `{x j = -L/2}`,
   equals `1` within `L/2` of the measured faces, and its corner reflection is `C²`.
5. **Section 5 — Linear-phase obstruction.** For a linear CGO phase `e^{τ⟪ω, x⟫}`, the
   reflected cross term carries the real exponent `τ ω j (2 x j + L)`; a direction fixed by both
   wedge reflections lies on the edge axis, and one fixed by all three corner reflections is `0`.
   This is why `AH67`'s Isakov argument does not extend to two or three orthogonal faces.
6. **Section 6 — KSU pole symmetry (`AH75b`).** The pole `wedgePole a L = (a, -L/2, -L/2)`
   lies on both reflection planes; `‖x - x_*‖`, the KSU logarithmic weight `-log ‖x - x_*‖`, and
   `AH70`'s smoothed weight `ksuPhi` (shifted so its pole is `x_*`) are invariant under
   `reflNeg 1 L` and `reflNeg 2 L`. On the cube, `{x 0 = L/2}` is the only front face for
   `x_*`, the faces `{x 0 = -L/2}`, `{x 1 = L/2}`, `{x 2 = L/2}` are back faces, and the reflection
   faces are tangent (`(x - x_*) · ν = 0`). The wedge-reflected conductivity on the doubled box
   `[-L/2, L/2] × [-3L/2, L/2]²` is `C²`, symmetric, and `= 1` near its outer boundary.

## Honest scope

Proved here: the reflection geometry, `C²` regularity, symmetry, support, odd test functions, the
pole symmetry, and the witness. NOT proved here:
* **3-face corner Calderón uniqueness** from 3-face local data. The Isakov route of `AH67` needs a
  CGO real direction fixed by every reflection (Section 5 shows none exists for the corner, and
  only the edge axis for the wedge), so the corner case needs the KSU logarithmic weight with the
  reflection-symmetric pole of Section 6, i.e. the Kenig–Salo hybrid Carleman argument (`AH77`).
* **The weak `H¹` DtN lift** to the doubled box `[-L/2, L/2] × [-3L/2, L/2]²`: the project's
  `H1Box3` framework is built on centered cubes only, and the lift needs restriction and
  reflection operators on `H1Box3` that do not exist yet.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D

open MeasureTheory Filter Topology Real
open scoped BigOperators RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.IsakovPartialDataCalderon3D
open MathlibExt.Analysis.Scattering.KSUSingleFaceCalderon3D

/-! ## Section 1: Coordinate Reflections Across `{x j = -L/2}` -/

section CoordinateReflection

lemma b3_apply' (j k : Fin 3) : (b3 j) k = if k = j then 1 else 0 := by
  simp [b3, EuclideanSpace.basisFun_apply]

lemma b3_apply_ne {j k : Fin 3} (h : k ≠ j) : (b3 j) k = 0 := by
  rw [b3_apply', ite_eq_right h]

lemma b3_apply_self (j : Fin 3) : (b3 j) j = 1 := by
  rw [b3_apply', ite_eq_left rfl]

/-- Reflection across the hyperplane `{x j = -L/2}`: `x j ↦ -L - x j`. -/
def reflNeg (j : Fin 3) (L : ℝ) (x : R3) : R3 :=
  WithLp.toLp 2 fun k => if k = j then -L - x k else x k

lemma reflNeg_apply (j : Fin 3) (L : ℝ) (x : R3) (k : Fin 3) :
    reflNeg j L x k = if k = j then -L - x k else x k := rfl

lemma reflNeg_apply_self (j : Fin 3) (L : ℝ) (x : R3) : reflNeg j L x j = -L - x j := by
  rw [reflNeg_apply, ite_eq_left rfl]

lemma reflNeg_apply_ne {j k : Fin 3} (h : k ≠ j) (L : ℝ) (x : R3) : reflNeg j L x k = x k := by
  rw [reflNeg_apply, ite_eq_right h]

lemma reflNeg_involutive (j : Fin 3) (L : ℝ) (x : R3) : reflNeg j L (reflNeg j L x) = x := by
  ext k
  by_cases hk : k = j
  · subst hk; rw [reflNeg_apply_self, reflNeg_apply_self]; ring
  · rw [reflNeg_apply_ne hk, reflNeg_apply_ne hk]

lemma reflNeg_eq_self {j : Fin 3} {L : ℝ} {x : R3} (hx : x j = -L / 2) : reflNeg j L x = x := by
  ext k
  by_cases hk : k = j
  · subst hk; rw [reflNeg_apply_self, hx]; ring
  · rw [reflNeg_apply_ne hk]

lemma reflNeg_comm (j k : Fin 3) (L : ℝ) (x : R3) :
    reflNeg j L (reflNeg k L x) = reflNeg k L (reflNeg j L x) := by
  ext i
  by_cases hij : i = j <;> by_cases hik : i = k
  · subst hij; subst hik; rfl
  · subst hij; rw [reflNeg_apply_self, reflNeg_apply_ne hik, reflNeg_apply_ne hik,
      reflNeg_apply_self]
  · subst hik; rw [reflNeg_apply_ne hij, reflNeg_apply_self, reflNeg_apply_self,
      reflNeg_apply_ne hij]
  · rw [reflNeg_apply_ne hij, reflNeg_apply_ne hik, reflNeg_apply_ne hik, reflNeg_apply_ne hij]

lemma reflNeg_eq_sub (j : Fin 3) (L : ℝ) (x : R3) :
    reflNeg j L x = x - (2 * x j + L) • b3 j := by
  ext k
  rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hk : k = j
  · subst hk; rw [reflNeg_apply_self, b3_apply_self]; ring
  · rw [reflNeg_apply_ne hk, b3_apply_ne hk]; ring

lemma contDiff_reflNeg (j : Fin 3) (L : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (reflNeg j L) := by
  have hproj : ContDiff ℝ n (fun x : R3 => x j) := (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have h : ContDiff ℝ n (fun x : R3 => x - (2 * x j + L) • b3 j) :=
    contDiff_id.sub ((((contDiff_const (c := (2 : ℝ))).mul hproj).add
      (contDiff_const (c := L))).smul (contDiff_const (c := b3 j)))
  rw [show reflNeg j L = fun x => x - (2 * x j + L) • b3 j from funext (reflNeg_eq_sub j L)]
  exact h

/-- The reflection across `{x j = -L/2}` preserves distances to every point of that plane. -/
lemma norm_reflNeg_sub {j : Fin 3} {L : ℝ} {p : R3} (hp : p j = -L / 2) (x : R3) :
    ‖reflNeg j L x - p‖ = ‖x - p‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PiLp.sub_apply, PiLp.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  by_cases hk : k = j
  · subst hk; rw [reflNeg_apply_self, hp]; ring
  · rw [reflNeg_apply_ne hk]

/-- The 1D fold `t ↦ |t + L/2| - L/2` onto `[-L/2, ∞)`. -/
def negFold (L t : ℝ) : ℝ := if -L / 2 ≤ t then t else -L - t

lemma negFold_eq_abs (L t : ℝ) : negFold L t = |t + L / 2| - L / 2 := by
  unfold negFold
  split_ifs with h
  · rw [abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_neg (by linarith)]; ring

lemma negFold_ge (L t : ℝ) : -L / 2 ≤ negFold L t := by
  rw [negFold_eq_abs]; linarith [abs_nonneg (t + L / 2)]

lemma negFold_of_ge {L t : ℝ} (h : -L / 2 ≤ t) : negFold L t = t := by
  unfold negFold; rw [ite_eq_left h]

lemma negFold_reflect (L t : ℝ) : negFold L (-L - t) = negFold L t := by
  rw [negFold_eq_abs, negFold_eq_abs, show -L - t + L / 2 = -(t + L / 2) by ring, abs_neg]

/-- Even reflection of `γ` across `{x j = -L/2}`: keeps `γ` on `{x j ≥ -L/2}` (the cube side). -/
def evenReflNeg (j : Fin 3) (L : ℝ) (γ : R3 → ℝ) (x : R3) : ℝ :=
  if -L / 2 ≤ x j then γ x else γ (reflNeg j L x)

/-- Coordinatewise fold in the `j` coordinate. -/
def foldNeg (j : Fin 3) (L : ℝ) (x : R3) : R3 :=
  WithLp.toLp 2 fun k => if k = j then negFold L (x k) else x k

lemma evenReflNeg_eq_fold (j : Fin 3) (L : ℝ) (γ : R3 → ℝ) (x : R3) :
    evenReflNeg j L γ x = γ (foldNeg j L x) := by
  unfold evenReflNeg
  split_ifs with h
  · congr 1
    ext k
    change x k = if k = j then negFold L (x k) else x k
    by_cases hk : k = j
    · subst hk; rw [ite_eq_left rfl, negFold_of_ge h]
    · rw [ite_eq_right hk]
  · congr 1
    ext k
    change (if k = j then -L - x k else x k) = if k = j then negFold L (x k) else x k
    by_cases hk : k = j
    · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl]; unfold negFold; rw [ite_eq_right h]
    · rw [ite_eq_right hk, ite_eq_right hk]

lemma evenReflNeg_of_ge {j : Fin 3} {L : ℝ} {γ : R3 → ℝ} {x : R3} (h : -L / 2 ≤ x j) :
    evenReflNeg j L γ x = γ x := by
  unfold evenReflNeg; rw [ite_eq_left h]

lemma evenReflNeg_reflNeg (j : Fin 3) (L : ℝ) (γ : R3 → ℝ) (x : R3) :
    evenReflNeg j L γ (reflNeg j L x) = evenReflNeg j L γ x := by
  rw [evenReflNeg_eq_fold, evenReflNeg_eq_fold]
  congr 1
  ext k
  change (if k = j then negFold L (reflNeg j L x k) else reflNeg j L x k) =
    if k = j then negFold L (x k) else x k
  by_cases hk : k = j
  · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl, reflNeg_apply_self, negFold_reflect]
  · rw [ite_eq_right hk, ite_eq_right hk, reflNeg_apply_ne hk]

/-- For `k ≠ j`, the even reflection in `j` commutes with the reflection in `k`. -/
lemma evenReflNeg_reflNeg_ne {j k : Fin 3} (hkj : k ≠ j) (L : ℝ) (γ : R3 → ℝ) (x : R3) :
    evenReflNeg j L γ (reflNeg k L x) = evenReflNeg j L (fun z => γ (reflNeg k L z)) x := by
  unfold evenReflNeg
  rw [reflNeg_apply_ne hkj.symm, reflNeg_comm]

/-- A function invariant under `reflNeg k L` stays invariant after even reflection in `j ≠ k`. -/
lemma evenReflNeg_invariant_of_ne {j k : Fin 3} (hkj : k ≠ j) {L : ℝ} {γ : R3 → ℝ}
    (hγ : ∀ z, γ (reflNeg k L z) = γ z) (x : R3) :
    evenReflNeg j L γ (reflNeg k L x) = evenReflNeg j L γ x := by
  rw [evenReflNeg_reflNeg_ne hkj, funext hγ]

lemma evenReflNeg_bounds {j : Fin 3} {L c_min C_max : ℝ} {γ : R3 → ℝ}
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) (x : R3) :
    c_min ≤ evenReflNeg j L γ x ∧ evenReflNeg j L γ x ≤ C_max := by
  rw [evenReflNeg_eq_fold]; exact hbnd _

/-- Coordinate isometry `x ↦ -(x ∘ swap 0 j)`, carrying `{x j ≥ -L/2}` to `{x 0 ≤ L/2}`. -/
def swapNegLM (j : Fin 3) : R3 →ₗ[ℝ] R3 where
  toFun x := WithLp.toLp 2 fun k => -x (Equiv.swap 0 j k)
  map_add' x y := by ext k; simp only [PiLp.add_apply]; ring
  map_smul' c x := by ext k; simp only [PiLp.smul_apply, smul_eq_mul,
    RingHom.id_apply]; ring

/-- `swapNegLM j` as a continuous linear map. -/
def swapNeg (j : Fin 3) : R3 →L[ℝ] R3 := LinearMap.toContinuousLinearMap (swapNegLM j)

lemma swapNeg_apply (j : Fin 3) (x : R3) (k : Fin 3) :
    swapNeg j x k = -x (Equiv.swap 0 j k) := rfl

lemma swapNeg_swapNeg (j : Fin 3) (x : R3) : swapNeg j (swapNeg j x) = x := by
  ext k; rw [swapNeg_apply, swapNeg_apply, Equiv.swap_apply_self, neg_neg]

lemma swapNeg_apply_zero (j : Fin 3) (x : R3) : swapNeg j x 0 = -x j := by
  rw [swapNeg_apply, Equiv.swap_apply_left]

lemma swapNeg_apply_self (j : Fin 3) (x : R3) : swapNeg j x j = -x 0 := by
  rw [swapNeg_apply, Equiv.swap_apply_right]

lemma swapNeg_b3_zero (j : Fin 3) : swapNeg j (b3 0) = -(b3 j) := by
  ext k
  rw [swapNeg_apply, PiLp.neg_apply, b3_apply', b3_apply']
  have hiff : Equiv.swap 0 j k = 0 ↔ k = j := by
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  by_cases hk : k = j
  · rw [ite_eq_left (hiff.mpr hk), ite_eq_left hk]
  · rw [ite_eq_right (fun h => hk (hiff.mp h)), ite_eq_right hk]

private lemma reflect0_apply_ne (L : ℝ) (x : R3) {i : Fin 3} (hi : i ≠ 0) :
    reflect0 L x i = x i := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact absurd rfl hi
  · exact reflect0_apply_1 L x
  · exact reflect0_apply_2 L x

lemma swapNeg_reflect0_swapNeg (j : Fin 3) (L : ℝ) (x : R3) :
    swapNeg j (reflect0 L (swapNeg j x)) = reflNeg j L x := by
  ext k
  rw [swapNeg_apply]
  by_cases hk : k = j
  · subst hk
    rw [Equiv.swap_apply_right, reflect0_apply_0, swapNeg_apply_zero, reflNeg_apply_self]; ring
  · have hi : Equiv.swap 0 j k ≠ 0 := by
      intro h; exact hk ((Equiv.swap_apply_eq_iff.mp h).trans (Equiv.swap_apply_left 0 j))
    rw [reflect0_apply_ne L _ hi, swapNeg_apply, Equiv.swap_apply_self, neg_neg,
      reflNeg_apply_ne hk]

/-- Conjugation of `evenReflNeg j` to `AH67`'s `evenReflect0` across `{x 0 = L/2}`. -/
lemma evenReflNeg_eq_conj (j : Fin 3) (L : ℝ) (γ : R3 → ℝ) :
    evenReflNeg j L γ = fun x => evenReflect0 L (fun z => γ (swapNeg j z)) (swapNeg j x) := by
  funext x
  unfold evenReflNeg
  have h0 := swapNeg_apply_zero j x
  split_ifs with hx
  · rw [evenReflect0_of_le (by rw [h0]; linarith), swapNeg_swapNeg]
  · rw [evenReflect0_of_ge (by rw [h0]; linarith), swapNeg_reflect0_swapNeg]

/-- **`C²` even reflection across `{x j = -L/2}`:** if `γ` is `C²` and `∂_j γ = 0` on the whole
hyperplane `{x j = -L/2}` (values and tangential derivatives there arbitrary), the even
reflection `evenReflNeg j L γ` is `C²` on `ℝ³`. -/
theorem contDiff_evenReflNeg {j : Fin 3} {L : ℝ} {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hnd : ∀ x : R3, x j = -L / 2 → fderiv ℝ γ x (b3 j) = 0) :
    ContDiff ℝ 2 (evenReflNeg j L γ) := by
  rw [evenReflNeg_eq_conj]
  have hF : ContDiff ℝ 2 (fun z => γ (swapNeg j z)) := hγ.comp (swapNeg j).contDiff
  refine (contDiff_evenReflect0 hF fun y => ?_).comp (swapNeg j).contDiff
  set p := boxPoint b3 0 (L / 2) y
  have hp0 : p 0 = L / 2 := (boxPoint_0_apply (L / 2) y).1
  have hfd : fderiv ℝ (fun z => γ (swapNeg j z)) p =
      (fderiv ℝ γ (swapNeg j p)).comp (swapNeg j) := by
    change fderiv ℝ (γ ∘ swapNeg j) p = _
    rw [fderiv_comp p (hγ.differentiable (by norm_num) _) (swapNeg j).differentiableAt,
      ContinuousLinearMap.fderiv]
  have hpj : swapNeg j p j = -L / 2 := by rw [swapNeg_apply_self, hp0]; ring
  rw [hfd, ContinuousLinearMap.comp_apply, swapNeg_b3_zero, map_neg, hnd _ hpj, neg_zero]

/-- Directional derivative as the derivative along a line. -/
lemma fderiv_apply_eq_deriv_line {f : R3 → ℝ} {x : R3} (v : R3) (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ f x v = deriv (fun t : ℝ => f (x + t • v)) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  exact h.deriv.symm

/-- Even reflection in `j` preserves vanishing of the `k`-derivative on `{x k = c}`, `k ≠ j`:
moving along `b3 k` never changes the `j`-side. -/
theorem fderiv_evenReflNeg_tangent {j k : Fin 3} (hkj : k ≠ j) {L c : ℝ} {γ : R3 → ℝ}
    (hγ : Differentiable ℝ γ) (hd : Differentiable ℝ (evenReflNeg j L γ))
    (hnd : ∀ x : R3, x k = c → fderiv ℝ γ x (b3 k) = 0) :
    ∀ x : R3, x k = c → fderiv ℝ (evenReflNeg j L γ) x (b3 k) = 0 := by
  intro x hx
  rw [fderiv_apply_eq_deriv_line _ (hd x)]
  have hline_j : ∀ t : ℝ, (x + t • b3 k) j = x j := fun t => by
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b3_apply_ne hkj.symm, mul_zero, add_zero]
  by_cases hxj : -L / 2 ≤ x j
  · have heq : (fun t : ℝ => evenReflNeg j L γ (x + t • b3 k)) = fun t => γ (x + t • b3 k) :=
      funext fun t => evenReflNeg_of_ge (by rw [hline_j]; exact hxj)
    rw [heq, ← fderiv_apply_eq_deriv_line _ (hγ x)]; exact hnd x hx
  · have hR : ∀ t : ℝ, reflNeg j L (x + t • b3 k) = reflNeg j L x + t • b3 k := fun t => by
      ext i
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      by_cases hi : i = j
      · subst hi
        rw [reflNeg_apply_self, reflNeg_apply_self, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          b3_apply_ne hkj.symm]; ring
      · rw [reflNeg_apply_ne hi, reflNeg_apply_ne hi, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
    have heq : (fun t : ℝ => evenReflNeg j L γ (x + t • b3 k)) =
        fun t => γ (reflNeg j L x + t • b3 k) := funext fun t => by
      unfold evenReflNeg; rw [ite_eq_right (by rw [hline_j]; exact hxj), hR]
    rw [heq, ← fderiv_apply_eq_deriv_line _ (hγ _)]
    exact hnd _ (by rw [reflNeg_apply_ne hkj]; exact hx)

end CoordinateReflection

/-! ## Section 2: 2-Face Wedge and 3-Face Corner Even Reflections -/

section WedgeAndCorner

/-- **2-face orthogonal wedge even reflection** across `{x 1 = -L/2}` and `{x 2 = -L/2}`. -/
def wedgeReflect (L : ℝ) (γ : R3 → ℝ) : R3 → ℝ :=
  evenReflNeg 1 L (evenReflNeg 2 L γ)

/-- **3-face orthogonal corner even reflection** across `{x 0 = -L/2}`, `{x 1 = -L/2}`,
`{x 2 = -L/2}`. -/
def cornerReflect (L : ℝ) (γ : R3 → ℝ) : R3 → ℝ :=
  evenReflNeg 0 L (evenReflNeg 1 L (evenReflNeg 2 L γ))

/-- The corner fold `x ↦ (|x j + L/2| - L/2)_j` onto the octant `{x j ≥ -L/2}`. -/
def cornerFold (L : ℝ) (x : R3) : R3 := WithLp.toLp 2 fun k => negFold L (x k)

/-- The wedge fold (coordinates `1` and `2` only). -/
def wedgeFold (L : ℝ) (x : R3) : R3 :=
  WithLp.toLp 2 fun k => if k = 0 then x k else negFold L (x k)

lemma cornerReflect_eq_fold (L : ℝ) (γ : R3 → ℝ) (x : R3) :
    cornerReflect L γ x = γ (cornerFold L x) := by
  unfold cornerReflect
  rw [evenReflNeg_eq_fold, evenReflNeg_eq_fold, evenReflNeg_eq_fold]
  congr 1
  ext k
  change (if k = 2 then negFold L (foldNeg 1 L (foldNeg 0 L x) k) else
    foldNeg 1 L (foldNeg 0 L x) k) = negFold L (x k)
  change (if k = 2 then negFold L (if k = 1 then negFold L (foldNeg 0 L x k) else
    foldNeg 0 L x k) else (if k = 1 then negFold L (foldNeg 0 L x k) else foldNeg 0 L x k)) =
      negFold L (x k)
  change (if k = 2 then negFold L (if k = 1 then negFold L (if k = 0 then negFold L (x k) else
    x k) else (if k = 0 then negFold L (x k) else x k)) else (if k = 1 then negFold L
      (if k = 0 then negFold L (x k) else x k) else (if k = 0 then negFold L (x k) else x k))) =
      negFold L (x k)
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> simp

lemma wedgeReflect_eq_fold (L : ℝ) (γ : R3 → ℝ) (x : R3) :
    wedgeReflect L γ x = γ (wedgeFold L x) := by
  unfold wedgeReflect
  rw [evenReflNeg_eq_fold, evenReflNeg_eq_fold]
  congr 1
  ext k
  change (if k = 2 then negFold L (if k = 1 then negFold L (x k) else x k) else
    (if k = 1 then negFold L (x k) else x k)) = if k = 0 then x k else negFold L (x k)
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> simp

lemma cornerFold_apply (L : ℝ) (x : R3) (k : Fin 3) : cornerFold L x k = negFold L (x k) := rfl

lemma wedgeFold_apply_zero (L : ℝ) (x : R3) : wedgeFold L x 0 = x 0 := rfl

lemma wedgeFold_apply_ne {k : Fin 3} (hk : k ≠ 0) (L : ℝ) (x : R3) :
    wedgeFold L x k = negFold L (x k) := by
  change (if k = 0 then x k else negFold L (x k)) = _; rw [ite_eq_right hk]

lemma cornerFold_reflNeg (j : Fin 3) (L : ℝ) (x : R3) :
    cornerFold L (reflNeg j L x) = cornerFold L x := by
  ext k
  rw [cornerFold_apply, cornerFold_apply]
  by_cases hk : k = j
  · subst hk; rw [reflNeg_apply_self, negFold_reflect]
  · rw [reflNeg_apply_ne hk]

lemma cornerFold_of_mem {L : ℝ} {x : R3} (hx : ∀ j, -L / 2 ≤ x j) : cornerFold L x = x := by
  ext k; rw [cornerFold_apply, negFold_of_ge (hx k)]

/-- Corner reflection is invariant under each of the three face reflections. -/
theorem cornerReflect_reflNeg (j : Fin 3) (L : ℝ) (γ : R3 → ℝ) (x : R3) :
    cornerReflect L γ (reflNeg j L x) = cornerReflect L γ x := by
  rw [cornerReflect_eq_fold, cornerReflect_eq_fold, cornerFold_reflNeg]

/-- Wedge reflection is invariant under both wedge face reflections. -/
theorem wedgeReflect_reflNeg {j : Fin 3} (hj : j ≠ 0) (L : ℝ) (γ : R3 → ℝ) (x : R3) :
    wedgeReflect L γ (reflNeg j L x) = wedgeReflect L γ x := by
  rw [wedgeReflect_eq_fold, wedgeReflect_eq_fold]
  congr 1
  ext k
  by_cases hk0 : k = 0
  · subst hk0; rw [wedgeFold_apply_zero, wedgeFold_apply_zero, reflNeg_apply_ne hj.symm]
  · rw [wedgeFold_apply_ne hk0, wedgeFold_apply_ne hk0]
    by_cases hk : k = j
    · subst hk; rw [reflNeg_apply_self, negFold_reflect]
    · rw [reflNeg_apply_ne hk]

/-- Corner reflection equals `γ` on the octant side `{x j ≥ -L/2, ∀ j}` (containing `Q_L`). -/
theorem cornerReflect_of_mem {L : ℝ} {γ : R3 → ℝ} {x : R3} (hx : ∀ j, -L / 2 ≤ x j) :
    cornerReflect L γ x = γ x := by
  rw [cornerReflect_eq_fold, cornerFold_of_mem hx]

/-- Wedge reflection equals `γ` on `{x 1 ≥ -L/2, x 2 ≥ -L/2}` (containing `Q_L`). -/
theorem wedgeReflect_of_mem {L : ℝ} {γ : R3 → ℝ} {x : R3} (h1 : -L / 2 ≤ x 1)
    (h2 : -L / 2 ≤ x 2) : wedgeReflect L γ x = γ x := by
  unfold wedgeReflect; rw [evenReflNeg_of_ge h1, evenReflNeg_of_ge h2]

theorem cornerReflect_bounds {L c_min C_max : ℝ} {γ : R3 → ℝ}
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) (x : R3) :
    c_min ≤ cornerReflect L γ x ∧ cornerReflect L γ x ≤ C_max := by
  rw [cornerReflect_eq_fold]; exact hbnd _

theorem wedgeReflect_bounds {L c_min C_max : ℝ} {γ : R3 → ℝ}
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) (x : R3) :
    c_min ≤ wedgeReflect L γ x ∧ wedgeReflect L γ x ≤ C_max := by
  rw [wedgeReflect_eq_fold]; exact hbnd _

/-- **`C²` 2-face wedge reflection** from `∂₁ γ = 0` on `{x 1 = -L/2}` and `∂₂ γ = 0` on
`{x 2 = -L/2}`. -/
theorem contDiff_wedgeReflect {L : ℝ} {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hnd₁ : ∀ x : R3, x 1 = -L / 2 → fderiv ℝ γ x (b3 1) = 0)
    (hnd₂ : ∀ x : R3, x 2 = -L / 2 → fderiv ℝ γ x (b3 2) = 0) :
    ContDiff ℝ 2 (wedgeReflect L γ) := by
  have hI : ContDiff ℝ 2 (evenReflNeg 2 L γ) := contDiff_evenReflNeg hγ hnd₂
  exact contDiff_evenReflNeg hI (fderiv_evenReflNeg_tangent (by decide)
    (hγ.differentiable (by norm_num)) (hI.differentiable (by norm_num)) hnd₁)

/-- **`C²` 3-face corner reflection** from `∂_j γ = 0` on each `{x j = -L/2}`: ZERO collar and
arbitrary unknown values of `γ` on all three unmeasured faces. -/
theorem contDiff_cornerReflect {L : ℝ} {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hnd : ∀ (j : Fin 3) (x : R3), x j = -L / 2 → fderiv ℝ γ x (b3 j) = 0) :
    ContDiff ℝ 2 (cornerReflect L γ) := by
  have hd : Differentiable ℝ γ := hγ.differentiable (by norm_num)
  have hI2 : ContDiff ℝ 2 (evenReflNeg 2 L γ) := contDiff_evenReflNeg hγ (hnd 2)
  have hd2 : Differentiable ℝ (evenReflNeg 2 L γ) := hI2.differentiable (by norm_num)
  have hI1 : ContDiff ℝ 2 (evenReflNeg 1 L (evenReflNeg 2 L γ)) :=
    contDiff_evenReflNeg hI2 (fderiv_evenReflNeg_tangent (by decide) hd hd2 (hnd 1))
  have hd1 : Differentiable ℝ (evenReflNeg 1 L (evenReflNeg 2 L γ)) :=
    hI1.differentiable (by norm_num)
  exact contDiff_evenReflNeg hI1 (fderiv_evenReflNeg_tangent (by decide) hd2 hd1
    (fderiv_evenReflNeg_tangent (by decide) hd hd2 (hnd 0)))

/-- **Measured-faces collar, ZERO collar on the unmeasured faces:** on the octant side
`{x j ≥ -L/2}`, `γ = 1` within `δ` of the three measured faces `{x j = L/2}` and beyond them,
and is unconstrained near and ON the three unmeasured faces `{x j = -L/2}`. -/
def HasMeasuredFacesCollar (L δ : ℝ) (γ : R3 → ℝ) : Prop :=
  ∀ x : R3, (∀ j, -L / 2 ≤ x j) → (∃ j, L / 2 - δ ≤ x j) → γ x = 1

theorem cornerReflect_eq_one_of_far {L δ : ℝ} {γ : R3 → ℝ} (hcol : HasMeasuredFacesCollar L δ γ)
    {x : R3} (hx : ∃ j, L - δ ≤ |x j + L / 2|) : cornerReflect L γ x = 1 := by
  rw [cornerReflect_eq_fold]
  refine hcol _ (fun j => by rw [cornerFold_apply]; exact negFold_ge L _) ?_
  obtain ⟨j, hj⟩ := hx
  exact ⟨j, by rw [cornerFold_apply, negFold_eq_abs]; linarith⟩

/-- The closed sub-cube `{|x j + L/2| ≤ r, ∀ j}` of the doubled corner cube `[-3L/2, L/2]³`. -/
def cornerSubCube (L r : ℝ) : Set R3 := {x : R3 | ∀ j : Fin 3, |x j + L / 2| ≤ r}

theorem isClosed_cornerSubCube (L r : ℝ) : IsClosed (cornerSubCube L r) := by
  have h : cornerSubCube L r = ⋂ j : Fin 3, {x : R3 | |x j + L / 2| ≤ r} := by
    ext x; simp [cornerSubCube]
  rw [h]
  exact isClosed_iInter fun j => isClosed_le
    (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.add continuous_const).abs) continuous_const

/-- **Compact reflected perturbation:** with the measured-faces collar, `cornerReflect L γ - 1`
is supported in the closed cube `|x j + L/2| ≤ L - δ`, strictly inside the doubled corner cube
`[-3L/2, L/2]³` (half-side `L`). -/
theorem tsupport_cornerReflect_sub_one_subset {L δ : ℝ} {γ : R3 → ℝ}
    (hcol : HasMeasuredFacesCollar L δ γ) :
    tsupport (fun x => cornerReflect L γ x - 1) ⊆ cornerSubCube L (L - δ) := by
  refine closure_minimal (fun x hx => ?_) (isClosed_cornerSubCube L (L - δ))
  by_contra hnot
  apply hx
  simp only [cornerSubCube, Set.mem_ofPred_eq, not_forall, not_le] at hnot
  obtain ⟨j, hj⟩ := hnot
  change cornerReflect L γ x - 1 = 0
  rw [cornerReflect_eq_one_of_far hcol ⟨j, hj.le⟩, sub_self]

/-- Wedge collar: on `{x 1, x 2 ≥ -L/2}`, `γ = 1` within `δ` of `{x 0 = ±L/2}`, `{x 1 = L/2}`,
`{x 2 = L/2}` and beyond, unconstrained near and ON `{x 1 = -L/2}` and `{x 2 = -L/2}`. -/
def HasWedgeCollar (L δ : ℝ) (γ : R3 → ℝ) : Prop :=
  ∀ x : R3, -L / 2 ≤ x 1 → -L / 2 ≤ x 2 →
    (L / 2 - δ ≤ |x 0| ∨ L / 2 - δ ≤ x 1 ∨ L / 2 - δ ≤ x 2) → γ x = 1

/-- The closed sub-box `|x 0| ≤ r₀`, `|x 1 + L/2| ≤ r`, `|x 2 + L/2| ≤ r` of the doubled wedge box
`[-L/2, L/2] × [-3L/2, L/2]²`. -/
def wedgeSubBox (L r₀ r : ℝ) : Set R3 :=
  {x : R3 | |x 0| ≤ r₀ ∧ |x 1 + L / 2| ≤ r ∧ |x 2 + L / 2| ≤ r}

theorem isClosed_wedgeSubBox (L r₀ r : ℝ) : IsClosed (wedgeSubBox L r₀ r) := by
  have hc : ∀ j : Fin 3, Continuous fun x : R3 => x j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  exact (isClosed_le (hc 0).abs continuous_const).inter
    ((isClosed_le ((hc 1).add continuous_const).abs continuous_const).inter
      (isClosed_le ((hc 2).add continuous_const).abs continuous_const))

/-- With the wedge collar, `wedgeReflect L γ - 1` is supported strictly inside the doubled box
`[-L/2, L/2] × [-3L/2, L/2]²`. -/
theorem tsupport_wedgeReflect_sub_one_subset {L δ : ℝ} {γ : R3 → ℝ} (hcol : HasWedgeCollar L δ γ) :
    tsupport (fun x => wedgeReflect L γ x - 1) ⊆ wedgeSubBox L (L / 2 - δ) (L - δ) := by
  refine closure_minimal (fun x hx => ?_) (isClosed_wedgeSubBox L _ _)
  by_contra hnot
  apply hx
  have h1 := negFold_ge L (x 1)
  have h2 := negFold_ge L (x 2)
  have hval : wedgeReflect L γ x = 1 := by
    rw [wedgeReflect_eq_fold]
    refine hcol _ (by rw [wedgeFold_apply_ne (by decide)]; exact h1)
      (by rw [wedgeFold_apply_ne (by decide)]; exact h2) ?_
    rw [wedgeFold_apply_zero, wedgeFold_apply_ne (by decide), wedgeFold_apply_ne (by decide),
      negFold_eq_abs, negFold_eq_abs]
    simp only [wedgeSubBox, Set.mem_ofPred_eq, not_and_or, not_le] at hnot
    rcases hnot with h | h | h
    · left; linarith
    · right; left; linarith
    · right; right; linarith
  change wedgeReflect L γ x - 1 = 0
  rw [hval, sub_self]

end WedgeAndCorner

/-! ## Section 3: Odd Test Functions and 3-Face Local DtN Data -/

section OddTestsAndCornerData

/-- Odd reflection of a test function across `{x j = -L/2}`. -/
def oddReflNeg (j : Fin 3) (L : ℝ) (φ : R3 → ℝ) (x : R3) : ℝ := φ x - φ (reflNeg j L x)

/-- Corner-odd test function: odd under all three face reflections. -/
def cornerOdd (L : ℝ) (φ : R3 → ℝ) : R3 → ℝ :=
  oddReflNeg 0 L (oddReflNeg 1 L (oddReflNeg 2 L φ))

lemma contDiff_oddReflNeg {j : Fin 3} {L : ℝ} {φ : R3 → ℝ} {n : WithTop ℕ∞}
    (hφ : ContDiff ℝ n φ) : ContDiff ℝ n (oddReflNeg j L φ) :=
  hφ.sub (hφ.comp (contDiff_reflNeg j L))

lemma contDiff_cornerOdd {L : ℝ} {φ : R3 → ℝ} {n : WithTop ℕ∞} (hφ : ContDiff ℝ n φ) :
    ContDiff ℝ n (cornerOdd L φ) :=
  contDiff_oddReflNeg (contDiff_oddReflNeg (contDiff_oddReflNeg hφ))

lemma oddReflNeg_eq_zero_of_self {j : Fin 3} {L : ℝ} {φ : R3 → ℝ} {x : R3} (hx : x j = -L / 2) :
    oddReflNeg j L φ x = 0 := by
  unfold oddReflNeg; rw [reflNeg_eq_self hx, sub_self]

lemma oddReflNeg_eq_zero_of_ne {j k : Fin 3} (hkj : k ≠ j) {L c : ℝ} {φ : R3 → ℝ}
    (hφ : ∀ z : R3, z k = c → φ z = 0) {x : R3} (hx : x k = c) : oddReflNeg j L φ x = 0 := by
  unfold oddReflNeg
  rw [hφ x hx, hφ _ (by rw [reflNeg_apply_ne hkj]; exact hx), sub_self]

/-- **Corner-odd tests vanish on all three unmeasured faces.** -/
theorem cornerOdd_eq_zero (L : ℝ) (φ : R3 → ℝ) (j : Fin 3) {x : R3} (hx : x j = -L / 2) :
    cornerOdd L φ x = 0 := by
  unfold cornerOdd
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · exact oddReflNeg_eq_zero_of_self hx
  · exact oddReflNeg_eq_zero_of_ne (by decide) (fun z hz => oddReflNeg_eq_zero_of_self hz) hx
  · exact oddReflNeg_eq_zero_of_ne (by decide) (fun z hz => oddReflNeg_eq_zero_of_ne
      (by decide) (fun w hw => oddReflNeg_eq_zero_of_self hw) hz) hx

lemma boxPoint_apply_self (j : Fin 3) (t : ℝ) (y : Fin 2 → ℝ) : boxPoint b3 j t y j = t := by
  have h := boxPoint_inner_same b3 j t y
  rwa [show ⟪b3 j, boxPoint b3 j t y⟫ = boxPoint b3 j t y j by
    simp [b3, EuclideanSpace.inner_single_left]] at h

/-- `g` vanishes on the three unmeasured faces `{x j = -L/2}` of `Q_L`. -/
def VanishesNegFaces3 (L : ℝ) (g : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), (∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2)) →
    g (boxPoint b3 j (-L / 2) y) = 0

/-- **3-face (50%-boundary) local partial-data weak `H¹(Q_L)` DtN equality:** equal pairings for
every `C²` Dirichlet input `g` and Neumann test `φ` both vanishing on the three unmeasured faces
`{x j = -L/2}`; only the three faces `{x j = +L/2}` are measured. -/
def HasEqualWeakH1CornerFaceDtN {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max) : Prop :=
  ∀ (g φ : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hφ : ContDiff ℝ 2 φ),
    VanishesNegFaces3 L g → VanishesNegFaces3 L φ →
    weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hbnd₁)
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL φ (hφ.of_le (by norm_num))) =
    weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hbnd₂)
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL φ (hφ.of_le (by norm_num)))

theorem vanishesNegFaces3_cornerOdd (L : ℝ) (φ : R3 → ℝ) : VanishesNegFaces3 L (cornerOdd L φ) :=
  fun j y _ => cornerOdd_eq_zero L φ j (boxPoint_apply_self j _ y)

/-- **Corner-odd functions are admissible 3-face data:** equal 3-face local DtN data give equal
pairings on every pair of corner-odd `C²` inputs. -/
theorem weakAnisoDtNPairing_cornerOdd_eq {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hdtn : HasEqualWeakH1CornerFaceDtN hL hc_min hγ₁ hγ₂ hbnd₁ hbnd₂)
    {g φ : R3 → ℝ} (hg : ContDiff ℝ 2 g) (hφ : ContDiff ℝ 2 φ) :
    weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hbnd₁)
      (embH1 L hL (cornerOdd L g) ((contDiff_cornerOdd hg).of_le (by norm_num)))
      (embH1 L hL (cornerOdd L φ) ((contDiff_cornerOdd hφ).of_le (by norm_num))) =
    weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hbnd₂)
      (embH1 L hL (cornerOdd L g) ((contDiff_cornerOdd hg).of_le (by norm_num)))
      (embH1 L hL (cornerOdd L φ) ((contDiff_cornerOdd hφ).of_le (by norm_num))) :=
  hdtn _ _ (contDiff_cornerOdd hg) (contDiff_cornerOdd hφ) (vanishesNegFaces3_cornerOdd L g)
    (vanishesNegFaces3_cornerOdd L φ)

end OddTestsAndCornerData

/-! ## Section 4: Corner-Peaked Witness (`γ ≠ 1` on All Three Unmeasured Faces) -/

section CornerPeakedWitness

/-- `C²` conductivity peaked at the corner `(-L/2, -L/2, -L/2)`:
`1 + c ∏_j b(x j + L/2)` with `AH67`'s `C²` bump `b = isakovBump1D (L/2)`. -/
def cornerPeakedCond (L c : ℝ) (x : R3) : ℝ :=
  1 + c * (isakovBump1D (L / 2) (x 0 + L / 2) * isakovBump1D (L / 2) (x 1 + L / 2) *
    isakovBump1D (L / 2) (x 2 + L / 2))

/-- The corner point `(-L/2, -L/2, -L/2)`, lying on all three unmeasured faces. -/
def negCorner (L : ℝ) : R3 := mk3 (-L / 2) (-L / 2) (-L / 2)

theorem contDiff_cornerPeakedCond {L : ℝ} (hL : 0 < L) (c : ℝ) :
    ContDiff ℝ 2 (cornerPeakedCond L c) := by
  have hb := contDiff_isakovBump1D (half_pos hL)
  have hc : ∀ j : Fin 3, ContDiff ℝ 2 fun x : R3 => isakovBump1D (L / 2) (x j + L / 2) :=
    fun j => hb.comp ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.add contDiff_const)
  exact contDiff_const.add (contDiff_const.mul (((hc 0).mul (hc 1)).mul (hc 2)))

theorem cornerPeakedCond_bounds {L c : ℝ} (hL : 0 < L) (hc : 0 < c) (x : R3) :
    1 ≤ cornerPeakedCond L c x ∧ cornerPeakedCond L c x ≤ 1 + c := by
  have hb := fun t => isakovBump1D_bounds (r := L / 2) (t := t) (half_pos hL)
  obtain ⟨h0, h0'⟩ := hb (x 0 + L / 2)
  obtain ⟨h1, h1'⟩ := hb (x 1 + L / 2)
  obtain ⟨h2, h2'⟩ := hb (x 2 + L / 2)
  have hp : 0 ≤ isakovBump1D (L / 2) (x 0 + L / 2) * isakovBump1D (L / 2) (x 1 + L / 2) *
      isakovBump1D (L / 2) (x 2 + L / 2) := by positivity
  have hp' : isakovBump1D (L / 2) (x 0 + L / 2) * isakovBump1D (L / 2) (x 1 + L / 2) *
      isakovBump1D (L / 2) (x 2 + L / 2) ≤ 1 := by
    exact (mul_le_mul (mul_le_mul h0' h1' h1 zero_le_one) h2' h2 (by norm_num)).trans
      (by norm_num)
  unfold cornerPeakedCond
  constructor <;> nlinarith

theorem cornerPeakedCond_negCorner {L : ℝ} (hL : 0 < L) (c : ℝ) :
    cornerPeakedCond L c (negCorner L) = 1 + c := by
  unfold cornerPeakedCond negCorner
  simp only [mk3_0, mk3_1, mk3_2, show -L / 2 + L / 2 = 0 by ring,
    isakovBump1D_zero (half_pos hL)]
  ring

theorem negCorner_apply (L : ℝ) (j : Fin 3) : negCorner L j = -L / 2 := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> rfl

theorem cornerPeakedCond_collar {L : ℝ} (hL : 0 < L) (c : ℝ) :
    HasMeasuredFacesCollar L (L / 2) (cornerPeakedCond L c) := by
  intro x _ ⟨j, hj⟩
  have hz : isakovBump1D (L / 2) (x j + L / 2) = 0 :=
    isakovBump1D_eq_zero_of_ge (by rw [abs_of_nonneg (by linarith)]; linarith)
  unfold cornerPeakedCond
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> rw [hz] <;> ring

private lemma hasDerivAt_bump_shift {L : ℝ} (hL : 0 < L) :
    HasDerivAt (fun t : ℝ => isakovBump1D (L / 2) t) 0 0 := by
  have h := ((contDiff_isakovBump1D (half_pos hL)).differentiable (by norm_num) 0).hasDerivAt
  rwa [deriv_isakovBump1D_zero (half_pos hL)] at h

/-- **Zero normal derivative on each unmeasured face:** `∂_j γ = 0` on `{x j = -L/2}`. -/
theorem cornerPeakedCond_normal_deriv {L : ℝ} (hL : 0 < L) (c : ℝ) (j : Fin 3) (x : R3)
    (hx : x j = -L / 2) : fderiv ℝ (cornerPeakedCond L c) x (b3 j) = 0 := by
  rw [fderiv_apply_eq_deriv_line _
    ((contDiff_cornerPeakedCond hL c).differentiable (by norm_num) x)]
  have hcoord : ∀ (t : ℝ) (k : Fin 3), (x + t • b3 j) k + L / 2 =
      if k = j then t else x k + L / 2 := fun t k => by
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b3_apply']
    split_ifs with h
    · subst h; rw [hx]; ring
    · ring
  have hB := hasDerivAt_bump_shift hL
  set B := isakovBump1D (L / 2)
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · have heq : (fun t : ℝ => cornerPeakedCond L c (x + t • b3 0)) =
        fun t => 1 + c * (B t * B (x 1 + L / 2) * B (x 2 + L / 2)) := funext fun t => by
      unfold cornerPeakedCond; rw [hcoord, hcoord, hcoord]; simp [B]
    rw [heq]
    have h := ((hB.mul_const (B (x 1 + L / 2))).mul_const (B (x 2 + L / 2))).const_mul c
      |>.const_add 1
    rw [h.deriv]; ring
  · have heq : (fun t : ℝ => cornerPeakedCond L c (x + t • b3 1)) =
        fun t => 1 + c * (B (x 0 + L / 2) * B t * B (x 2 + L / 2)) := funext fun t => by
      unfold cornerPeakedCond; rw [hcoord, hcoord, hcoord]; simp [B]
    rw [heq]
    have h := ((hB.const_mul (B (x 0 + L / 2))).mul_const (B (x 2 + L / 2))).const_mul c
      |>.const_add 1
    rw [h.deriv]; ring
  · have heq : (fun t : ℝ => cornerPeakedCond L c (x + t • b3 2)) =
        fun t => 1 + c * (B (x 0 + L / 2) * B (x 1 + L / 2) * B t) := funext fun t => by
      unfold cornerPeakedCond; rw [hcoord, hcoord, hcoord]; simp [B]
    rw [heq]
    have h := (hB.const_mul (B (x 0 + L / 2) * B (x 1 + L / 2))).const_mul c |>.const_add 1
    rw [h.deriv]; ring

/-- **Corner-peaked witness:** `C²`, `1 ≤ γ ≤ 1 + c`, `γ = 1 + c ≠ 1` at the corner lying on all
three unmeasured faces, `∂_j γ = 0` on each `{x j = -L/2}`, the measured-faces collar with
`δ = L/2`, and a `C²` corner reflection whose perturbation is supported in the closed cube
`|x j + L/2| ≤ L/2` inside `[-3L/2, L/2]³`. -/
theorem corner_peaked_witness {L c : ℝ} (hL : 0 < L) (hc : 0 < c) :
    let γ := cornerPeakedCond L c
    ContDiff ℝ 2 γ ∧ (∀ x, 1 ≤ γ x ∧ γ x ≤ 1 + c) ∧
    (∀ j : Fin 3, negCorner L j = -L / 2) ∧ γ (negCorner L) ≠ 1 ∧
    (∀ (j : Fin 3) (x : R3), x j = -L / 2 → fderiv ℝ γ x (b3 j) = 0) ∧
    HasMeasuredFacesCollar L (L / 2) γ ∧ ContDiff ℝ 2 (cornerReflect L γ) ∧
    tsupport (fun x => cornerReflect L γ x - 1) ⊆ cornerSubCube L (L - L / 2) := by
  refine ⟨contDiff_cornerPeakedCond hL c, cornerPeakedCond_bounds hL hc, negCorner_apply L,
    by rw [cornerPeakedCond_negCorner hL]; linarith, cornerPeakedCond_normal_deriv hL c,
    cornerPeakedCond_collar hL c,
    contDiff_cornerReflect (contDiff_cornerPeakedCond hL c) (cornerPeakedCond_normal_deriv hL c),
    tsupport_cornerReflect_sub_one_subset (cornerPeakedCond_collar hL c)⟩

end CornerPeakedWitness

/-! ## Section 5: Linear-Phase Obstruction for Multi-Face Isakov Reflection -/

section LinearPhaseObstruction

/-- **Reflected cross-term exponent:** for the linear phase `⟪ω, ·⟫`,
`⟪ω, x⟫ - ⟪ω, reflNeg j L x⟫ = ω j (2 x j + L)`. In Isakov's 4-term product this is the real
exponent (times `τ`) left in the cross term; it is bounded in `τ` only if `ω j = 0`. -/
theorem inner_sub_inner_reflNeg (ω : R3) (j : Fin 3) (L : ℝ) (x : R3) :
    ⟪ω, x⟫ - ⟪ω, reflNeg j L x⟫ = ω j * (2 * x j + L) := by
  rw [← inner_sub_right, reflNeg_eq_sub, sub_sub_cancel, real_inner_smul_right,
    show ⟪ω, b3 j⟫ = ω j by simp [b3, EuclideanSpace.inner_single_right]]
  ring

/-- **Wedge obstruction:** a CGO direction whose cross terms stay bounded under both wedge
reflections (`ω 1 = ω 2 = 0`) is a multiple of the edge axis `b3 0`. -/
theorem wedge_bounded_direction_on_edge {ω : R3}
    (h : ∀ (j : Fin 3), j ≠ 0 → ∀ (L : ℝ) (x : R3), ⟪ω, x⟫ - ⟪ω, reflNeg j L x⟫ = 0) :
    ω = ω 0 • b3 0 := by
  have hz : ∀ j : Fin 3, j ≠ 0 → ω j = 0 := fun j hj => by
    have h1 := h j hj 0 (b3 j)
    rw [inner_sub_inner_reflNeg, b3_apply_self] at h1
    linarith
  ext k
  rw [PiLp.smul_apply, smul_eq_mul, b3_apply']
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right hk, hz k hk, mul_zero]

/-- **Corner obstruction:** no nonzero CGO direction keeps all three corner cross terms bounded,
so `AH67`'s linear-phase Isakov argument cannot treat three orthogonal unmeasured faces. -/
theorem corner_bounded_direction_eq_zero {ω : R3}
    (h : ∀ (j : Fin 3) (L : ℝ) (x : R3), ⟪ω, x⟫ - ⟪ω, reflNeg j L x⟫ = 0) : ω = 0 := by
  ext k
  have h1 := h k 0 (b3 k)
  rw [inner_sub_inner_reflNeg, b3_apply_self] at h1
  rw [PiLp.zero_apply]; linarith

/-- In the wedge case the CGO frequency `ξ = Im ζ₁ + Im ζ₂` must be orthogonal to the edge axis
(`ξ 0 = 0`), so Isakov's argument only reaches the plane `{ξ 0 = 0}` of Fourier space. -/
theorem wedge_frequency_on_plane {ω A₁ A₂ : R3} (hω : ω = ω 0 • b3 0) (hω0 : ω 0 ≠ 0)
    (h₁ : ⟪ω, A₁⟫ = 0) (h₂ : ⟪ω, A₂⟫ = 0) : (A₁ + A₂) 0 = 0 := by
  have hin : ∀ A : R3, ⟪ω, A⟫ = ω 0 * A 0 := fun A => by
    conv_lhs => rw [hω]
    rw [real_inner_smul_left, show ⟪b3 0, A⟫ = A 0 by simp [b3, EuclideanSpace.inner_single_left]]
  rw [hin] at h₁ h₂
  rw [PiLp.add_apply]
  have e1 : A₁ 0 = 0 := (mul_eq_zero.mp h₁).resolve_left hω0
  have e2 : A₂ 0 = 0 := (mul_eq_zero.mp h₂).resolve_left hω0
  rw [e1, e2, add_zero]

end LinearPhaseObstruction

/-! ## Section 6: Kenig–Salo `ℤ/2 × ℤ/2` KSU Pole Symmetry (`AH75b`) -/

section KSUPoleSymmetry

/-- The 2-face-symmetric shifted KSU pole `x_* = (a, -L/2, -L/2)`, on both reflection planes. -/
def wedgePole (a L : ℝ) : R3 := mk3 a (-L / 2) (-L / 2)

lemma wedgePole_apply_1 (a L : ℝ) : wedgePole a L 1 = -L / 2 := rfl
lemma wedgePole_apply_2 (a L : ℝ) : wedgePole a L 2 = -L / 2 := rfl

/-- `|x - x_*|` is invariant under both wedge reflections. -/
theorem norm_reflNeg_sub_wedgePole {j : Fin 3} (hj : j ≠ 0) (a L : ℝ) (x : R3) :
    ‖reflNeg j L x - wedgePole a L‖ = ‖x - wedgePole a L‖ := by
  refine norm_reflNeg_sub ?_ x
  rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
  · exact wedgePole_apply_1 a L
  · exact wedgePole_apply_2 a L

/-- `|x - x_*|²` is invariant under both wedge reflections. -/
theorem norm_sq_reflNeg_sub_wedgePole {j : Fin 3} (hj : j ≠ 0) (a L : ℝ) (x : R3) :
    ‖reflNeg j L x - wedgePole a L‖ ^ 2 = ‖x - wedgePole a L‖ ^ 2 := by
  rw [norm_reflNeg_sub_wedgePole hj]

/-- The KSU logarithmic Carleman weight `-log |x - x_*|`. -/
def ksuWedgeLogWeight (a L : ℝ) (x : R3) : ℝ := -Real.log ‖x - wedgePole a L‖

/-- **Exact invariance of the KSU logarithmic weight** under `R₁` and `R₂`. -/
theorem ksuWedgeLogWeight_reflNeg {j : Fin 3} (hj : j ≠ 0) (a L : ℝ) (x : R3) :
    ksuWedgeLogWeight a L (reflNeg j L x) = ksuWedgeLogWeight a L x := by
  unfold ksuWedgeLogWeight; rw [norm_reflNeg_sub_wedgePole hj]

/-- Invariance under the composite `R₁ R₂` (the whole `ℤ/2 × ℤ/2` group). -/
theorem ksuWedgeLogWeight_reflNeg_both (a L : ℝ) (x : R3) :
    ksuWedgeLogWeight a L (reflNeg 1 L (reflNeg 2 L x)) = ksuWedgeLogWeight a L x := by
  rw [ksuWedgeLogWeight_reflNeg (by decide), ksuWedgeLogWeight_reflNeg (by decide)]

/-- Shift `(0, L/2, L/2)` taking `x_* = (a, -L/2, -L/2)` to `AH70`'s pole `(a, 0, 0)`. -/
def wedgeShift (L : ℝ) : R3 := mk3 0 (L / 2) (L / 2)

theorem wedgePole_add_wedgeShift (a L : ℝ) : wedgePole a L + wedgeShift L = mk3 a 0 0 := by
  ext k
  rw [PiLp.add_apply]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
    simp [wedgePole, wedgeShift] <;> ring

/-- **`AH70`'s smoothed squared distance, shifted to the pole `x_*`, is wedge-invariant.** -/
theorem ksuRSq_reflNeg_add_wedgeShift {a m : ℝ} (hm : 0 < m) (hma : m < a) {j : Fin 3}
    (hj : j ≠ 0) (L : ℝ) (x : R3) :
    ksuRSq hm hma (reflNeg j L x + wedgeShift L) = ksuRSq hm hma (x + wedgeShift L) := by
  unfold ksuRSq ksuNegY0
  simp only [PiLp.add_apply]
  rw [reflNeg_apply_ne (show (0 : Fin 3) ≠ j from fun h => hj h.symm)]
  rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
  · rw [reflNeg_apply_self, reflNeg_apply_ne (by decide)]
    simp [wedgeShift]; ring
  · rw [reflNeg_apply_self, reflNeg_apply_ne (by decide)]
    simp [wedgeShift]; ring

/-- **`AH70`'s smoothed KSU weight `φ_σ`, shifted to the pole `x_*`, is wedge-invariant.** -/
theorem ksuPhi_reflNeg_add_wedgeShift {a m : ℝ} (hm : 0 < m) (hma : m < a) (σ α : ℝ)
    {j : Fin 3} (hj : j ≠ 0) (L : ℝ) (x : R3) :
    ksuPhi hm hma σ α (reflNeg j L x + wedgeShift L) = ksuPhi hm hma σ α (x + wedgeShift L) := by
  unfold ksuPhi ksuLogR; rw [ksuRSq_reflNeg_add_wedgeShift hm hma hj]

/-- **The pole is outside the closed cube:** `|x - x_*| ≥ a - L/2 > 0` on `Q_L` when `a > L/2`. -/
theorem wedgePole_dist_ge {a L : ℝ} {x : R3} (hx : ∀ j : Fin 3, |x j| ≤ L / 2) :
    a - L / 2 ≤ ‖x - wedgePole a L‖ := by
  have h := PiLp.norm_apply_le (x - wedgePole a L) 0
  rw [PiLp.sub_apply, show wedgePole a L 0 = a from rfl, Real.norm_eq_abs] at h
  have h0 := (abs_le.mp (hx 0)).2
  calc a - L / 2 ≤ |x 0 - a| := by rw [abs_sub_comm]; exact (le_abs_self _).trans' (by linarith)
    _ ≤ _ := h

/-- **KSU face geometry for the wedge pole:** `{x 0 = L/2}` is the only front face
(`(x - x_*) · ν < 0`); `{x 0 = -L/2}`, `{x 1 = L/2}`, `{x 2 = L/2}` are back faces
(`(x - x_*) · ν > 0`); the reflection faces `{x 1 = -L/2}`, `{x 2 = -L/2}` are tangent
(`(x - x_*) · ν = 0`), which is exactly why they can be reflected away. -/
theorem wedgePole_face_signs {a L : ℝ} (hL : 0 < L) (ha : L / 2 < a) (x : R3) :
    (x 0 = L / 2 → (x - wedgePole a L) 0 < 0) ∧
    (x 0 = -L / 2 → 0 < -(x - wedgePole a L) 0) ∧
    (x 1 = L / 2 → 0 < (x - wedgePole a L) 1) ∧
    (x 2 = L / 2 → 0 < (x - wedgePole a L) 2) ∧
    (x 1 = -L / 2 → (x - wedgePole a L) 1 = 0) ∧
    (x 2 = -L / 2 → (x - wedgePole a L) 2 = 0) := by
  simp only [PiLp.sub_apply, show wedgePole a L 0 = a from rfl, wedgePole_apply_1,
    wedgePole_apply_2]
  refine ⟨fun h => by rw [h]; linarith, fun h => by rw [h]; linarith, fun h => by rw [h]; linarith,
    fun h => by rw [h]; linarith, fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩

/-- **Doubled-box conductivity lift (`AH75b`, conductivity level):** with `∂₁ γ = 0` on
`{x 1 = -L/2}`, `∂₂ γ = 0` on `{x 2 = -L/2}` (zero collar there) and the wedge collar on the
other four faces, `wedgeReflect L γ` is `C²`, equals `γ` on `Q_L`, is invariant under `R₁` and
`R₂`, keeps the bounds, and `wedgeReflect L γ - 1` is supported strictly inside the doubled box
`[-L/2, L/2] × [-3L/2, L/2]²`. -/
theorem wedge_doubled_box_lift {L δ c_min C_max : ℝ} {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hnd₁ : ∀ x : R3, x 1 = -L / 2 → fderiv ℝ γ x (b3 1) = 0)
    (hnd₂ : ∀ x : R3, x 2 = -L / 2 → fderiv ℝ γ x (b3 2) = 0)
    (hcol : HasWedgeCollar L δ γ) :
    ContDiff ℝ 2 (wedgeReflect L γ) ∧
    (∀ x : R3, -L / 2 ≤ x 1 → -L / 2 ≤ x 2 → wedgeReflect L γ x = γ x) ∧
    (∀ x : R3, wedgeReflect L γ (reflNeg 1 L x) = wedgeReflect L γ x) ∧
    (∀ x : R3, wedgeReflect L γ (reflNeg 2 L x) = wedgeReflect L γ x) ∧
    (∀ x, c_min ≤ wedgeReflect L γ x ∧ wedgeReflect L γ x ≤ C_max) ∧
    tsupport (fun x => wedgeReflect L γ x - 1) ⊆ wedgeSubBox L (L / 2 - δ) (L - δ) :=
  ⟨contDiff_wedgeReflect hγ hnd₁ hnd₂, fun _ h1 h2 => wedgeReflect_of_mem h1 h2,
    wedgeReflect_reflNeg (by decide) L γ, wedgeReflect_reflNeg (by decide) L γ,
    wedgeReflect_bounds hbnd, tsupport_wedgeReflect_sub_one_subset hcol⟩

end KSUPoleSymmetry

/-! ## Capstone -/

/-- **AH75 capstone (reflection layer):** `C²` 2-face and 3-face even reflections with zero collar
on the reflected faces, compact reflected perturbation, corner-odd admissible data, the
corner-peaked witness, the linear-phase corner obstruction, and the exact `ℤ/2 × ℤ/2` invariance of
the shifted KSU pole, its logarithmic weight and `AH70`'s smoothed weight. -/
theorem multiface_corner_reflection_capstone :
    (∀ {L : ℝ} {γ : R3 → ℝ}, ContDiff ℝ 2 γ →
      (∀ (j : Fin 3) (x : R3), x j = -L / 2 → fderiv ℝ γ x (b3 j) = 0) →
      ContDiff ℝ 2 (cornerReflect L γ) ∧
      (∀ (j : Fin 3) (x : R3), cornerReflect L γ (reflNeg j L x) = cornerReflect L γ x) ∧
      (∀ x : R3, (∀ j, -L / 2 ≤ x j) → cornerReflect L γ x = γ x)) ∧
    (∀ {L δ : ℝ} {γ : R3 → ℝ}, HasMeasuredFacesCollar L δ γ →
      tsupport (fun x => cornerReflect L γ x - 1) ⊆ cornerSubCube L (L - δ)) ∧
    (∀ {L : ℝ} {γ : R3 → ℝ}, ContDiff ℝ 2 γ →
      (∀ x : R3, x 1 = -L / 2 → fderiv ℝ γ x (b3 1) = 0) →
      (∀ x : R3, x 2 = -L / 2 → fderiv ℝ γ x (b3 2) = 0) →
      ContDiff ℝ 2 (wedgeReflect L γ)) ∧
    (∀ (L : ℝ) (φ : R3 → ℝ), VanishesNegFaces3 L (cornerOdd L φ)) ∧
    (∀ {ω : R3}, (∀ (j : Fin 3) (L : ℝ) (x : R3), ⟪ω, x⟫ - ⟪ω, reflNeg j L x⟫ = 0) → ω = 0) ∧
    (∀ (a L : ℝ) (j : Fin 3), j ≠ 0 → ∀ x : R3,
      ksuWedgeLogWeight a L (reflNeg j L x) = ksuWedgeLogWeight a L x) ∧
    (∀ {a m : ℝ} (hm : 0 < m) (hma : m < a) (σ α L : ℝ) (j : Fin 3), j ≠ 0 → ∀ x : R3,
      ksuPhi hm hma σ α (reflNeg j L x + wedgeShift L) = ksuPhi hm hma σ α (x + wedgeShift L)) :=
  ⟨fun hγ hnd => ⟨contDiff_cornerReflect hγ hnd, fun j x => cornerReflect_reflNeg j _ _ x,
      fun _ hx => cornerReflect_of_mem hx⟩,
    fun hcol => tsupport_cornerReflect_sub_one_subset hcol,
    fun hγ h1 h2 => contDiff_wedgeReflect hγ h1 h2,
    vanishesNegFaces3_cornerOdd,
    fun h => corner_bounded_direction_eq_zero h,
    fun a L _ hj x => ksuWedgeLogWeight_reflNeg hj a L x,
    fun hm hma σ α L _ hj x => ksuPhi_reflNeg_add_wedgeShift hm hma σ α hj L x⟩

end MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D
