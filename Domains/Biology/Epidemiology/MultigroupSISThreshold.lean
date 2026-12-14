/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.LevinsNetwork
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import MathlibExt.Analysis.ODE.RectangularInvariant
import MathlibExt.Analysis.ODE.LaSalle
import MathlibExt.LinearAlgebra.Matrix.PerronFrobenius
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# The Lajmanovich–Yorke threshold for the multigroup SIS model

This file proves the global well-posedness and sharp threshold dynamics of the multigroup SIS /
network Levins system `I' = LevinsNetwork.field C e I`, where
`(LevinsNetwork.field C e p) i = (1 - p i) * (C *ᵥ p) i - e i * p i` on `[0, 1]^ι`:

* `exists_unique_solution`: global forward existence, box invariance, and uniqueness on `[0, ∞)`
  for every initial state `I₀ ∈ [0, 1]^ι`.
* `tendsto_zero_of_persistenceNumber_le_one`: when `C` is irreducible (or `ι` is a subsingleton)
  and `R₀ = LevinsNetwork.persistenceNumber C e ≤ 1` (including the critical threshold `R₀ = 1`),
  every solution starting in `[0, 1]^ι` tends to `0`.
* `exists_endemic_of_one_lt_persistenceNumber`: when `C` is irreducible and `R₀ > 1`, there is a
  unique equilibrium `E ∈ (0, 1)^ι`, and every solution starting in `[0, 1]^ι \ {0}` tends to `E`.

## Implementation

* Global existence and uniqueness follow from `exists_forward_solution_in_Icc`,
  `LevinsNetwork.IsSolution.mem_Icc`, and `ODE_solution_unique_of_mem_Icc_right`.
* Strict positivity (`pos_of_ne_zero_of_isIrreducible`) propagates along directed paths in
  `C.toQuiver`: once a coordinate is positive, exponential lower bounds keep it positive; if a
  neighbor `j` with `C i j > 0` is positive on `(0, ∞)` then `i` cannot vanish on `[0, t]` since
  its derivative at `t / 2` would be strictly positive.
* At the critical threshold `R₀ = 1` with `C` irreducible, the left Perron–Frobenius eigenvector
  `w > 0` of `K_ij = C_ji / e_i` has eigenvalue `r = R₀ = 1`, giving the linear Lyapunov function
  `V(p) = ∑ j, w j * p j` with `V'(p) = -∑ j, w j * p j * (C *ᵥ p) j ≤ 0`. Strict positivity rules
  out any nonzero forward-invariant trajectory in `{V' = 0}`, and
  `MathlibExt.Analysis.ODE.tendsto_of_lasalle` yields global extinction.
* Above the threshold `R₀ > 1`, the right Perron–Frobenius eigenvector of `C * (diagonal e)⁻¹`
  constructs a sub-fixed point `p₀ ≤ T p₀` of the monotone map `T p i = (C p)_i / (e_i + (C p)_i)`,
  whose iterates converge upward to an endemic equilibrium `E ∈ (0, 1)^ι`. Uniqueness follows by
  comparing the maximum coordinate ratio `α = max_i (E'_i / E_i)`. Global attraction follows from
  Kamke–Müller cooperative monotonicity of the flow (`le_of_le_initial`, proved by applying
  `MetaMathlibExt.orthant_invariant_of_boundary_nonneg` to `(p, q - p, 1 - q)`), which sandwiches
  `I (t + 1)` between a monotonically increasing solution from `c • E` and a monotonically
  decreasing solution from `1`, both converging to the unique equilibrium `E`.

## References

* A. Lajmanovich and J. A. Yorke, "A deterministic model for gonorrhea in a nonhomogeneous
  population", Math. Biosci. 28 (1976) 221–236.
* H. W. Hethcote and J. A. Yorke, *Gonorrhea Transmission Dynamics and Control*, Lecture Notes in
  Biomathematics 56, Springer (1984), Section 3.1, Theorem 3.1.
-/

@[expose] public section

open Real Filter Set Matrix
open scoped Topology ENNReal NNReal

namespace Domains.Biology.Epidemiology.MultigroupSISThreshold

open MathlibExt.Biology.Ecology
open MathlibExt.Analysis.ODE

variable {ι : Type*} [Fintype ι]

/-! ### Section 1: Regularity, global existence, and uniqueness -/

private lemma contDiff_field (C : Matrix ι ι ℝ) (e : ι → ℝ) :
    ContDiff ℝ 1 (LevinsNetwork.field C e) := by
  refine contDiff_pi.2 fun i => ?_
  simp only [LevinsNetwork.field, Matrix.mulVec, dotProduct]
  fun_prop

private lemma exists_lipschitzOnWith_field_box (C : Matrix ι ι ℝ) (e : ι → ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (LevinsNetwork.field C e) (Icc (0 : ι → ℝ) (fun _ => 1)) :=
  LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
    (contDiff_field C e).locallyLipschitz.locallyLipschitzOn

private lemma mulVec_nonneg_of_nonneg {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (i : ι) : 0 ≤ (C *ᵥ p) i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hC i j) (hp j)

private lemma field_inward_box {C : Matrix ι ι ℝ} {e : ι → ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (he : ∀ i, 0 ≤ e i)
    {y : ι → ℝ} (hy : y ∈ Icc (0 : ι → ℝ) (fun _ => 1)) (i : ι) :
    (y i = 0 → 0 ≤ LevinsNetwork.field C e y i) ∧
      (y i = 1 → LevinsNetwork.field C e y i ≤ 0) := by
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · simp only [LevinsNetwork.field, h0, sub_zero, one_mul, mul_zero]
    exact mulVec_nonneg_of_nonneg hC hy.1 i
  · simp only [LevinsNetwork.field, h1, sub_self, zero_mul, mul_one, zero_sub]
    exact neg_nonpos.mpr (he i)

/-- **Global existence and uniqueness** on `[0, ∞)` for the multigroup SIS / network Levins system
with initial data in `[0, 1]^ι`. -/
theorem exists_unique_solution (C : Matrix ι ι ℝ) (e : ι → ℝ)
    (hC : ∀ i j, 0 ≤ C i j) (he : ∀ i, 0 < e i)
    (I₀ : ι → ℝ) (hI₀ : ∀ i, I₀ i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ I : ℝ → ι → ℝ, I 0 = I₀ ∧ LevinsNetwork.IsSolution C e I ∧
      (∀ t, 0 ≤ t → ∀ i, I t i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ J : ℝ → ι → ℝ, J 0 = I₀ → LevinsNetwork.IsSolution C e J → ∀ t, 0 ≤ t → J t = I t := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_field_box C e
  have hlo : (0 : ι → ℝ) ≤ fun _ => 1 := fun _ => zero_le_one
  have hI₀' : I₀ ∈ Icc (0 : ι → ℝ) (fun _ => 1) := ⟨fun i => (hI₀ i).1, fun i => (hI₀ i).2⟩
  obtain ⟨I, hI0, hIbox, hIderiv⟩ := exists_forward_solution_in_Icc hlo hK
    (fun y hy i => field_inward_box hC (fun j => (he j).le) hy i) 0 hI₀'
  have hIsol : LevinsNetwork.IsSolution C e I := ⟨fun t ht => hIderiv t ht⟩
  refine ⟨I, hI0, hIsol, fun t ht i => ⟨(hIbox t ht).1 i, (hIbox t ht).2 i⟩, ?_⟩
  intro J hJ0 hJsol t ht
  have hJbox : ∀ s, 0 ≤ s → J s ∈ Icc (0 : ι → ℝ) (fun _ => 1) := fun s hs =>
    ⟨fun i => (hJsol.mem_Icc hC (fun j => (he j).le) (by rwa [hJ0]) hs i).1,
      fun i => (hJsol.mem_Icc hC (fun j => (he j).le) (by rwa [hJ0]) hs i).2⟩
  have hJcont : ContinuousOn J (Icc 0 t) :=
    fun s hs => (hJsol.hasDerivAt s hs.1).continuousAt.continuousWithinAt
  have hIcont : ContinuousOn I (Icc 0 t) :=
    fun s hs => (hIsol.hasDerivAt s hs.1).continuousAt.continuousWithinAt
  have heq : EqOn J I (Icc 0 t) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ => LevinsNetwork.field C e)
      (s := fun _ => Icc (0 : ι → ℝ) (fun _ => 1)) (fun _ _ => hK)
      hJcont (fun s hs => (hJsol.hasDerivAt s hs.1).hasDerivWithinAt) (fun s hs => hJbox s hs.1)
      hIcont (fun s hs => (hIsol.hasDerivAt s hs.1).hasDerivWithinAt) (fun s hs => hIbox s hs.1)
      (hJ0.trans hI0.symm)
  exact heq ⟨ht, le_rfl⟩

/-! ### Section 2: Strict positivity along irreducible networks -/

private lemma exp_lower_bound_of_integralCurve {C : Matrix ι ι ℝ} {e : ι → ℝ}
    (hC : ∀ i j, 0 ≤ C i j) {φ : ℝ → ι → ℝ}
    (hφ : IsIntegralCurveOn φ (fun _ => LevinsNetwork.field C e) (Ici 0))
    (hbox : ∀ t, 0 ≤ t → φ t ∈ Icc (0 : ι → ℝ) (fun _ => 1))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (i : ι) :
    φ s i * exp (-(e i * (t - s))) ≤ φ t i := by
  have hcont : ContinuousOn (fun u => φ u i * exp (e i * u)) (Ici s) := by
    refine ContinuousOn.mul ?_ (by fun_prop : Continuous fun u : ℝ => exp (e i * u)).continuousOn
    intro u hu
    have hcu := (hφ u (hs.trans hu)).continuousWithinAt
    exact ((continuous_apply i).continuousAt.comp_continuousWithinAt hcu).mono
      (Ici_subset_Ici.mpr hs)
  have hmono : MonotoneOn (fun u => φ u i * exp (e i * u)) (Ici s) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici s)
      (f' := fun u => (1 - φ u i) * (C *ᵥ φ u) i * exp (e i * u)) hcont ?_ ?_
    · intro u hu
      rw [interior_Ici] at hu
      have hu0 : 0 < u := lt_of_le_of_lt hs hu
      have hdφ : HasDerivAt φ (LevinsNetwork.field C e (φ u)) u :=
        (hφ u hu0.le).hasDerivAt (Ici_mem_nhds hu0)
      have hdi : HasDerivAt (fun r => φ r i) (LevinsNetwork.field C e (φ u) i) u :=
        hasDerivAt_pi.mp hdφ i
      have hde : HasDerivAt (fun r => exp (e i * r)) (e i * exp (e i * u)) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul (e i)).exp
      refine ((hdi.mul hde).congr_deriv ?_).hasDerivWithinAt
      simp only [LevinsNetwork.field]
      ring
    · intro u hu
      rw [interior_Ici] at hu
      have hu0 : 0 ≤ u := hs.trans hu.le
      have h1 : 0 ≤ 1 - φ u i := sub_nonneg.mpr ((hbox u hu0).2 i)
      have h2 : 0 ≤ (C *ᵥ φ u) i := mulVec_nonneg_of_nonneg hC (hbox u hu0).1 i
      exact mul_nonneg (mul_nonneg h1 h2) (exp_pos _).le
  have hle : φ s i * exp (e i * s) ≤ φ t i * exp (e i * t) := hmono self_mem_Ici hst hst
  calc φ s i * exp (-(e i * (t - s)))
      = φ s i * exp (e i * s) * exp (-(e i * t)) := by
        rw [mul_assoc, ← exp_add]; congr 2; ring
    _ ≤ φ t i * exp (e i * t) * exp (-(e i * t)) :=
        mul_le_mul_of_nonneg_right hle (exp_pos _).le
    _ = φ t i := by rw [mul_assoc, ← exp_add]; simp

private lemma pos_of_edge_of_integralCurve {C : Matrix ι ι ℝ} {e : ι → ℝ}
    (hC : ∀ i j, 0 ≤ C i j) {φ : ℝ → ι → ℝ}
    (hφ : IsIntegralCurveOn φ (fun _ => LevinsNetwork.field C e) (Ici 0))
    (hbox : ∀ t, 0 ≤ t → φ t ∈ Icc (0 : ι → ℝ) (fun _ => 1))
    {i j : ι} (hCij : 0 < C i j) (hj : ∀ t, 0 < t → 0 < φ t j) :
    ∀ t, 0 < t → 0 < φ t i := by
  intro t ht
  by_contra hle
  push Not at hle
  have hti0 : φ t i = 0 := le_antisymm hle ((hbox t ht.le).1 i)
  have hzero : ∀ s ∈ Icc (0 : ℝ) t, φ s i = 0 := by
    intro s hs
    by_contra hne
    have hpos : 0 < φ s i := lt_of_le_of_ne ((hbox s hs.1).1 i) (Ne.symm hne)
    have hlt := lt_of_lt_of_le (mul_pos hpos (exp_pos _))
      (exp_lower_bound_of_integralCurve hC hφ hbox hs.1 hs.2 i)
    linarith
  set s₀ : ℝ := t / 2
  have hs₀_pos : 0 < s₀ := half_pos ht
  have hs₀_lt : s₀ < t := half_lt_self ht
  have hd_ode : HasDerivAt (fun r => φ r i) (LevinsNetwork.field C e (φ s₀) i) s₀ :=
    hasDerivAt_pi.mp ((hφ s₀ hs₀_pos.le).hasDerivAt (Ici_mem_nhds hs₀_pos)) i
  have hd_zero : HasDerivAt (fun r => φ r i) 0 s₀ := by
    have hev : (fun r => φ r i) =ᶠ[𝓝 s₀] fun _ => (0 : ℝ) :=
      Filter.mem_of_superset (Icc_mem_nhds hs₀_pos hs₀_lt) fun r hr => hzero r hr
    exact (hasDerivAt_const s₀ (0 : ℝ)).congr_of_eventuallyEq hev
  have hf0 : LevinsNetwork.field C e (φ s₀) i = 0 := hd_ode.unique hd_zero
  have hs₀_i : φ s₀ i = 0 := hzero s₀ ⟨hs₀_pos.le, hs₀_lt.le⟩
  have hCp_pos : 0 < (C *ᵥ φ s₀) i := by
    have hterm : 0 < C i j * φ s₀ j := mul_pos hCij (hj s₀ hs₀_pos)
    have hle_sum : C i j * φ s₀ j ≤ ∑ k, C i k * φ s₀ k :=
      Finset.single_le_sum (f := fun k => C i k * φ s₀ k)
        (fun k _ => mul_nonneg (hC i k) ((hbox s₀ hs₀_pos.le).1 k)) (Finset.mem_univ j)
    exact lt_of_lt_of_le hterm hle_sum
  simp only [LevinsNetwork.field, hs₀_i, sub_zero, one_mul, mul_zero] at hf0
  linarith

private lemma pos_of_ne_zero_of_isIrreducible {C : Matrix ι ι ℝ} {e : ι → ℝ}
    (hirr : C.IsIrreducible) {φ : ℝ → ι → ℝ}
    (hφ : IsIntegralCurveOn φ (fun _ => LevinsNetwork.field C e) (Ici 0))
    (hbox : ∀ t, 0 ≤ t → φ t ∈ Icc (0 : ι → ℝ) (fun _ => 1))
    (hne : φ 0 ≠ 0) :
    ∀ t, 0 < t → ∀ i, 0 < φ t i := by
  have hpos0 : ∃ j₀, 0 < φ 0 j₀ := by
    by_contra h
    push Not at h
    exact hne (funext fun j => le_antisymm (h j) ((hbox 0 le_rfl).1 j))
  obtain ⟨j₀, hj₀⟩ := hpos0
  have hj₀_all : ∀ t, 0 < t → 0 < φ t j₀ := fun t ht =>
    lt_of_lt_of_le (mul_pos hj₀ (exp_pos _))
      (exp_lower_bound_of_integralCurve hirr.nonneg hφ hbox le_rfl ht.le j₀)
  have hpath : ∀ {a b : ι}, @Quiver.Path ι (Matrix.toQuiver C) a b →
      (∀ t, 0 < t → 0 < φ t b) → (∀ t, 0 < t → 0 < φ t a) := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons b c q eedge ih =>
      intro hc
      exact ih (pos_of_edge_of_integralCurve hirr.nonneg hφ hbox eedge.down hc)
  intro t ht i
  let : Quiver ι := Matrix.toQuiver C
  obtain ⟨p, _⟩ := hirr.connected i j₀
  exact hpath p hj₀_all t ht

/-! ### Section 3: Critical and subcritical extinction (`R₀ ≤ 1`) -/

private lemma inv_diagonal_pos [DecidableEq ι] {e : ι → ℝ} (he : ∀ i, 0 < e i) :
    (diagonal e)⁻¹ = diagonal fun i => (e i)⁻¹ := by
  refine inv_eq_right_inv ?_
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; exact mul_inv_cancel₀ (he i).ne'

omit [Fintype ι] in
private lemma isIrreducible_of_pos_iff {A B : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    (hB : ∀ i j, 0 ≤ B i j) (h : ∀ i j, 0 < B i j ↔ 0 < A i j) : B.IsIrreducible := by
  have hq : Matrix.toQuiver B = Matrix.toQuiver A := by simp only [Matrix.toQuiver, h]
  exact ⟨hB, hq ▸ hA.connected⟩

private lemma exists_perron_left_eq_persistenceNumber [DecidableEq ι] [Nonempty ι]
    {C : Matrix ι ι ℝ} {e : ι → ℝ} (hirr : C.IsIrreducible) (he : ∀ i, 0 < e i) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧
      ∀ i, ∑ j, w j * C j i = LevinsNetwork.persistenceNumber C e * e i * w i := by
  set K : Matrix ι ι ℝ := Matrix.of fun i j => C j i / e i with hK_def
  have hK : K.IsIrreducible :=
    isIrreducible_of_pos_iff hirr.transpose
      (fun i j => div_nonneg (hirr.nonneg j i) (he i).le)
      (fun i j => by simp [K, div_pos_iff_of_pos_right (he i)])
  obtain ⟨r, w, hr, hw, hKw, hbound⟩ := hK.perron_frobenius
  have hKT : C * (diagonal e)⁻¹ = Kᵀ := by
    rw [inv_diagonal_pos he]
    ext i j
    simp [K, mul_diagonal, div_eq_mul_inv]
  have hR_le : LevinsNetwork.persistenceNumber C e ≤ r := by
    unfold LevinsNetwork.persistenceNumber MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
    refine ENNReal.toReal_le_of_le_ofReal hr.le ?_
    refine iSup₂_le fun μ hμ => ?_
    rw [quasispectrum_eq_spectrum_union_zero, Set.mem_union, Set.mem_singleton_iff] at hμ
    rcases hμ with hμ | rfl
    · rw [hKT, transpose_map, spectrum_transpose, spectrum.mem_iff, isUnit_iff_isUnit_det,
        isUnit_iff_ne_zero, not_not, Algebra.algebraMap_eq_smul_one] at hμ
      have h1 : ‖μ‖₊ ≤ r.toNNReal := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.le]
        exact hbound μ hμ
      exact ENNReal.coe_le_coe.2 h1
    · simp
  have hr_le : r ≤ LevinsNetwork.persistenceNumber C e := by
    have hr_spec : (r : ℂ) ∈ spectrum ℂ ((C * (diagonal e)⁻¹).map (algebraMap ℝ ℂ)) := by
      rw [hKT, transpose_map, spectrum_transpose, spectrum.mem_iff, isUnit_iff_isUnit_det,
        isUnit_iff_ne_zero, not_not, Algebra.algebraMap_eq_smul_one]
      refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun i => (w i : ℂ), ?_, ?_⟩
      · obtain ⟨i₀⟩ := ‹Nonempty ι›
        intro h0
        have := congrFun h0 i₀
        exact (hw i₀).ne' (Complex.ofReal_eq_zero.mp this)
      · funext i
        have h1 : ∑ j, K i j * w j = r * w i := by
          simpa [Matrix.mulVec, dotProduct] using congrFun hKw i
        have hsum : ∑ j, algebraMap ℝ ℂ (K i j) * (w j : ℂ) = ((∑ j, K i j * w j : ℝ) : ℂ) := by
          simp
        simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.map_apply, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib, smul_eq_mul, mul_ite,
          mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [hsum, h1]
        push_cast; ring
    have hfin : spectralRadius ℂ ((C * (diagonal e)⁻¹).map (algebraMap ℝ ℂ)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := r)) ?_
      refine iSup₂_le fun μ hμ => ?_
      rw [quasispectrum_eq_spectrum_union_zero, Set.mem_union, Set.mem_singleton_iff] at hμ
      rcases hμ with hμ | rfl
      · rw [hKT, transpose_map, spectrum_transpose, spectrum.mem_iff, isUnit_iff_isUnit_det,
          isUnit_iff_ne_zero, not_not, Algebra.algebraMap_eq_smul_one] at hμ
        exact ENNReal.coe_le_coe.2 (by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.le]; exact hbound μ hμ)
      · simp
    have hle_enn : ENNReal.ofReal r ≤
        spectralRadius ℂ ((C * (diagonal e)⁻¹).map (algebraMap ℝ ℂ)) := by
      have h1 : (‖(r : ℂ)‖₊ : ℝ≥0∞) ≤
          spectralRadius ℂ ((C * (diagonal e)⁻¹).map (algebraMap ℝ ℂ)) :=
        le_iSup₂_of_le (r : ℂ)
          (by rw [quasispectrum_eq_spectrum_union_zero]; exact Or.inl hr_spec) le_rfl
      have h2 : ENNReal.ofReal r = (‖(r : ℂ)‖₊ : ℝ≥0∞) := by
        rw [ENNReal.ofReal, ENNReal.coe_inj]
        ext; simp [Real.coe_toNNReal _ hr.le, abs_of_pos hr]
      rwa [h2]
    unfold LevinsNetwork.persistenceNumber MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle_enn
  have hreq : r = LevinsNetwork.persistenceNumber C e := le_antisymm hr_le hR_le
  refine ⟨w, hw, fun i => ?_⟩
  have h1 := congrFun hKw i
  simp only [mulVec, dotProduct, hK_def, of_apply, Pi.smul_apply, smul_eq_mul] at h1
  have h2 : ∑ j, C j i / e i * w j = (∑ j, w j * C j i) / e i := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2, div_eq_iff (he i).ne'] at h1
  rw [h1, ← hreq]
  ring

/-- **Lajmanovich–Yorke theorem, die-out (`R₀ ≤ 1`)**: when `C` is irreducible (or `ι` is a
subsingleton) and `R₀ ≤ 1`, every solution starting in `[0, 1]^ι` tends to `0`. -/
theorem tendsto_zero_of_persistenceNumber_le_one [DecidableEq ι] [Nonempty ι] (C : Matrix ι ι ℝ)
    (e : ι → ℝ) (hC : ∀ i j, 0 ≤ C i j) (hirr : C.IsIrreducible ∨ Subsingleton ι)
    (he : ∀ i, 0 < e i)
    (hR : LevinsNetwork.persistenceNumber C e ≤ 1) (I : ℝ → ι → ℝ)
    (hI : LevinsNetwork.IsSolution C e I) (hI₀ : ∀ i, I 0 i ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto I atTop (𝓝 0) := by
  rcases hirr with hirr | hsub
  · rcases lt_or_eq_of_le hR with hlt | heq
    · exact LevinsNetwork.tendsto_zero_of_lt_one hC he hlt hI hI₀
    · obtain ⟨w, hw, hcol⟩ := exists_perron_left_eq_persistenceNumber hirr he
      have hcol1 : ∀ i, ∑ j, w j * C j i = e i * w i := fun i => by
        simpa [heq] using hcol i
      let Kbox : Set (ι → ℝ) := Icc (0 : ι → ℝ) (fun _ => 1)
      let L : (ι → ℝ) →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun p => ∑ j, w j * p j
            map_add' := fun p q => by simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun c p => by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring }
      have hL_field : ∀ p : ι → ℝ,
          L (LevinsNetwork.field C e p) = -(∑ j, w j * p j * (C *ᵥ p) j) := by
        intro p
        have hswap : ∑ j, w j * (C *ᵥ p) j = ∑ k, w k * (e k * p k) := by
          calc ∑ j, w j * (C *ᵥ p) j
              = ∑ k, p k * ∑ j, w j * C j k := by
                simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
            _ = ∑ k, w k * (e k * p k) :=
                Finset.sum_congr rfl fun k _ => by rw [hcol1 k]; ring
        have hlin : L (LevinsNetwork.field C e p) =
            (∑ j, w j * (C *ᵥ p) j) - (∑ j, w j * (e j * p j)) -
              ∑ j, w j * p j * (C *ᵥ p) j := by
          simp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
            LevinsNetwork.field, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [hlin, hswap, sub_self, zero_sub]
      have hdV : ∀ p ∈ Kbox, L (LevinsNetwork.field C e p) ≤ 0 := fun p hp => by
        rw [hL_field p, neg_nonpos]
        exact Finset.sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (hw j).le (hp.1 j)) (mulVec_nonneg_of_nonneg hC hp.1 j)
      have hM : largestForwardInvariantSubset (LevinsNetwork.field C e)
          {p | p ∈ Kbox ∧ L (LevinsNetwork.field C e p) = 0} ⊆ {0} := by
        intro p₀ hp₀
        rw [Set.mem_singleton_iff]
        by_contra hne
        obtain ⟨φ, hφ_ic, hφ0, hφM⟩ :=
          isForwardInvariant_largestForwardInvariantSubset p₀ hp₀
        have hφbox : ∀ t, 0 ≤ t → φ t ∈ Kbox := fun t ht =>
          (largestForwardInvariantSubset_subset (hφM t ht)).1
        have hpos1 : ∀ i, 0 < φ 1 i :=
          pos_of_ne_zero_of_isIrreducible hirr hφ_ic hφbox (by rwa [hφ0]) 1 one_pos
        obtain ⟨i₀⟩ := ‹Nonempty ι›
        have hCp1 : 0 < (C *ᵥ φ 1) i₀ := by
          let : Quiver ι := Matrix.toQuiver C
          obtain ⟨p, hp_pos⟩ := hirr.connected i₀ i₀
          cases p with
          | nil => exact (lt_irrefl 0 hp_pos).elim
          | @cons b _ q eedge =>
            clear hp_pos
            -- Extract first edge out of `i₀` along `q.cons eedge`.
            have hex : ∃ j, 0 < C i₀ j := by
              suffices ∀ {x y : ι} (r : Quiver.Path x y), 0 < r.length → ∃ j, 0 < C x j from
                this (q.cons eedge) (by simp)
              intro x y r
              induction r with
              | nil => intro h; simp at h
              | @cons u v r' e' ihr =>
                intro _
                cases r' with
                | nil => exact ⟨v, e'.down⟩
                | cons _ _ => exact ihr (by simp)
            obtain ⟨j, hCij⟩ := hex
            exact lt_of_lt_of_le (mul_pos hCij (hpos1 j))
              (Finset.single_le_sum (f := fun k => C i₀ k * φ 1 k)
                (fun k _ => mul_nonneg (hC i₀ k) (hpos1 k).le) (Finset.mem_univ j))
        have hsum_pos : 0 < ∑ j, w j * φ 1 j * (C *ᵥ φ 1) j :=
          Finset.sum_pos'
            (fun j _ => mul_nonneg (mul_nonneg (hw j).le (hpos1 j).le)
              (mulVec_nonneg_of_nonneg hC (fun k => (hpos1 k).le) j))
            ⟨i₀, Finset.mem_univ _, mul_pos (mul_pos (hw i₀) (hpos1 i₀)) hCp1⟩
        have hL0 : L (LevinsNetwork.field C e (φ 1)) = 0 :=
          (largestForwardInvariantSubset_subset (hφM 1 zero_le_one)).2
        rw [hL_field] at hL0
        linarith
      obtain ⟨Klip, hKlip⟩ := exists_lipschitzOnWith_field_box C e
      have hinv : IsForwardInvariant (LevinsNetwork.field C e) Kbox := by
        intro x hx
        obtain ⟨J, hJ0, hJsol, hJbox, _⟩ :=
          exists_unique_solution C e hC he x (fun i => ⟨hx.1 i, hx.2 i⟩)
        exact ⟨J, fun t ht => (hJsol.hasDerivAt t ht).hasDerivWithinAt, hJ0,
          fun t ht => ⟨fun i => (hJbox t ht i).1, fun i => (hJbox t ht i).2⟩⟩
      have hI_ic : IsIntegralCurveOn I (fun _ => LevinsNetwork.field C e) (Ici 0) :=
        fun t ht => (hI.hasDerivAt t ht).hasDerivWithinAt
      have hI_K : ∀ t, 0 ≤ t → I t ∈ Kbox := fun t ht =>
        ⟨fun i => (hI.mem_Icc hC (fun j => (he j).le) hI₀ ht i).1,
          fun i => (hI.mem_Icc hC (fun j => (he j).le) hI₀ ht i).2⟩
      exact tendsto_of_lasalle isCompact_Icc hKlip hinv hI_ic hI_K
        (fun x _ => L.hasFDerivAt) hdV hM
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have huniv : (Finset.univ : Finset ι) = {i₀} := by
      ext j; simp [Subsingleton.elim j i₀]
    have he_eq : e = fun _ => e i₀ := funext fun i => by rw [Subsingleton.elim i i₀]
    have hrow : ∀ i, ∑ j, C i j = C i₀ i₀ := fun i => by
      rw [huniv, Finset.sum_singleton, Subsingleton.elim i i₀]
    have hR_eq : LevinsNetwork.persistenceNumber C e = C i₀ i₀ / e i₀ := by
      rw [he_eq]
      exact LevinsNetwork.persistenceNumber_of_rowSum hC hrow (he i₀)
    have hcle : C i₀ i₀ ≤ e i₀ := by
      rw [hR_eq, div_le_one (he i₀)] at hR
      exact hR
    have hsol1 : LevinsMetapopulation.IsSolution (C i₀ i₀) (e i₀) (fun t => I t i₀) := by
      refine ⟨fun t ht => ?_⟩
      have hd := hasDerivAt_pi.mp (hI.hasDerivAt t ht) i₀
      refine hd.congr_deriv ?_
      simp only [LevinsNetwork.field, LevinsMetapopulation.balance, Matrix.mulVec, dotProduct,
        huniv, Finset.sum_singleton]
      ring
    have htend : Tendsto (fun t => I t i₀) atTop (𝓝 0) :=
      hsol1.tendsto_zero (hC i₀ i₀) (he i₀) hcle (hI₀ i₀).1
    refine tendsto_pi_nhds.mpr fun i => ?_
    simpa [Subsingleton.elim i i₀] using htend

/-! ### Section 4: Cooperative comparison and endemic equilibrium (`R₀ > 1`) -/

private def compField (C : Matrix ι ι ℝ) (e : ι → ℝ)
    (z : ι ⊕ (ι ⊕ ι) → ℝ) : ι ⊕ (ι ⊕ ι) → ℝ :=
  Sum.elim
    (fun i => (z (Sum.inr (Sum.inl i)) + z (Sum.inr (Sum.inr i))) *
        (∑ j, C i j * z (Sum.inl j)) - e i * z (Sum.inl i))
    (Sum.elim
      (fun i => z (Sum.inr (Sum.inr i)) * (∑ j, C i j * z (Sum.inr (Sum.inl j))) -
        z (Sum.inr (Sum.inl i)) * ((∑ j, C i j * z (Sum.inl j)) + e i))
      (fun i => e i * (z (Sum.inl i) + z (Sum.inr (Sum.inl i))) -
        z (Sum.inr (Sum.inr i)) *
          (∑ j, C i j * (z (Sum.inl j) + z (Sum.inr (Sum.inl j))))))

private lemma contDiff_compField (C : Matrix ι ι ℝ) (e : ι → ℝ) :
    ContDiff ℝ 1 (compField C e) := by
  refine contDiff_pi.2 fun k => ?_
  rcases k with i | (i | i)
  · simp only [compField, Sum.elim_inl]; fun_prop
  · simp only [compField, Sum.elim_inr, Sum.elim_inl]; fun_prop
  · simp only [compField, Sum.elim_inr, Sum.elim_inr]; fun_prop

/-- **Kamke–Müller cooperative comparison**: if two solutions `p, q` starting in `[0, 1]^ι` satisfy
`p 0 ≤ q 0`, then `p t ≤ q t` for all `t ≥ 0`. -/
private lemma le_of_le_initial {C : Matrix ι ι ℝ} {e : ι → ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (he : ∀ i, 0 ≤ e i)
    {p q : ℝ → ι → ℝ} (hp : LevinsNetwork.IsSolution C e p) (hq : LevinsNetwork.IsSolution C e q)
    (hp0 : ∀ i, p 0 i ∈ Icc 0 1) (hq0 : ∀ i, q 0 i ∈ Icc 0 1) (hpq : ∀ i, p 0 i ≤ q 0 i)
    {t : ℝ} (ht : 0 ≤ t) (i : ι) : p t i ≤ q t i := by
  let z : ℝ → ι ⊕ (ι ⊕ ι) → ℝ := fun s =>
    Sum.elim (p s) (Sum.elim (fun j => q s j - p s j) (fun j => 1 - q s j))
  have hz : ∀ s ∈ Ici (0 : ℝ), HasDerivAt z (compField C e (z s)) s := by
    intro s hs
    refine hasDerivAt_pi.2 fun k => ?_
    have hps := fun j => hasDerivAt_pi.1 (hp.hasDerivAt s hs) j
    have hqs := fun j => hasDerivAt_pi.1 (hq.hasDerivAt s hs) j
    rcases k with j | (j | j)
    · refine (hps j).congr_deriv ?_
      simp only [z, compField, Sum.elim_inl, Sum.elim_inr, LevinsNetwork.field,
        Matrix.mulVec, dotProduct]
      ring
    · refine ((hqs j).sub (hps j)).congr_deriv ?_
      simp only [z, compField, Sum.elim_inl, Sum.elim_inr, LevinsNetwork.field,
        Matrix.mulVec, dotProduct]
      have hsub : ∑ l, C j l * (q s l - p s l) =
          (∑ l, C j l * q s l) - ∑ l, C j l * p s l := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hsub]
      ring
    · refine ((hqs j).const_sub 1).congr_deriv ?_
      simp only [z, compField, Sum.elim_inl, Sum.elim_inr, LevinsNetwork.field,
        Matrix.mulVec, dotProduct]
      have hadd : ∑ l, C j l * (p s l + (q s l - p s l)) = ∑ l, C j l * q s l :=
        Finset.sum_congr rfl fun l _ => by ring
      rw [hadd]
      ring
  have hbd : ∀ y : ι ⊕ (ι ⊕ ι) → ℝ, (∀ k, 0 ≤ y k) → ∀ k, y k = 0 → 0 ≤ compField C e y k := by
    intro y hy k hk
    rcases k with j | (j | j)
    · simp only [compField, Sum.elim_inl, hk, mul_zero, sub_zero]
      exact mul_nonneg (add_nonneg (hy _) (hy _))
        (Finset.sum_nonneg fun l _ => mul_nonneg (hC j l) (hy _))
    · simp only [compField, Sum.elim_inr, Sum.elim_inl, hk, zero_mul, sub_zero]
      exact mul_nonneg (hy _) (Finset.sum_nonneg fun l _ => mul_nonneg (hC j l) (hy _))
    · simp only [compField, Sum.elim_inr, hk, zero_mul, sub_zero]
      exact mul_nonneg (he j) (add_nonneg (hy _) (hy _))
  have hz0 : ∀ k, 0 ≤ z 0 k := by
    intro k
    rcases k with j | (j | j)
    · exact (hp0 j).1
    · exact sub_nonneg.mpr (hpq j)
    · exact sub_nonneg.mpr (hq0 j).2
  have hinv := MetaMathlibExt.orthant_invariant_of_boundary_nonneg
    (contDiff_compField C e).locallyLipschitz hbd (convex_Ici 0) hz self_mem_Ici hz0 t ht ht
  exact sub_nonneg.mp (hinv (Sum.inr (Sum.inl i)))

private lemma isSolution_shift {C : Matrix ι ι ℝ} {e : ι → ℝ} {p : ℝ → ι → ℝ}
    (hp : LevinsNetwork.IsSolution C e p) {δ : ℝ} (hδ : 0 ≤ δ) :
    LevinsNetwork.IsSolution C e (fun t => p (t + δ)) := by
  refine ⟨fun t ht => hasDerivAt_pi.mpr fun i => ?_⟩
  have h1 : HasDerivAt (fun s : ℝ => s + δ) 1 t := by
    simpa using (hasDerivAt_id t).add_const δ
  have h2 := (hasDerivAt_pi.mp (hp.hasDerivAt (t + δ) (by linarith)) i).comp t h1
  simpa [Function.comp_def] using h2

private lemma isSolution_const_of_field_zero {C : Matrix ι ι ℝ} {e : ι → ℝ} {E : ι → ℝ}
    (hE : LevinsNetwork.field C e E = 0) :
    LevinsNetwork.IsSolution C e (fun _ => E) :=
  ⟨fun t _ => by rw [hE]; exact hasDerivAt_const t E⟩

private lemma field_eq_zero_of_tendsto {C : Matrix ι ι ℝ} {e : ι → ℝ} {p : ℝ → ι → ℝ}
    (hp : LevinsNetwork.IsSolution C e p) {L : ι → ℝ} (hlim : Tendsto p atTop (𝓝 L)) :
    LevinsNetwork.field C e L = 0 := by
  funext i
  by_contra hne
  have hf_cont : Continuous (fun q => LevinsNetwork.field C e q i) :=
    (continuous_apply i).comp (contDiff_field C e).continuous
  have hf_lim : Tendsto (fun t => LevinsNetwork.field C e (p t) i) atTop
      (𝓝 (LevinsNetwork.field C e L i)) :=
    (hf_cont.continuousAt.tendsto).comp hlim
  have hdiff_lim : Tendsto (fun n : ℕ => p ((n : ℝ) + 1) i - p (n : ℝ) i) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => p ((n : ℝ) + 1) i) atTop (𝓝 (L i)) :=
      ((tendsto_pi_nhds.mp hlim i).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have h2 : Tendsto (fun n : ℕ => p (n : ℝ) i) atTop (𝓝 (L i)) :=
      (tendsto_pi_nhds.mp hlim i).comp tendsto_natCast_atTop_atTop
    simpa using h1.sub h2
  -- By the mean value theorem, `p(n+1)_i - p(n)_i = field_i(p(c_n))` for some `c_n ∈ (n, n+1)`.
  have hmvt : ∀ n : ℕ, ∃ c ∈ Ioo (n : ℝ) ((n : ℝ) + 1),
      LevinsNetwork.field C e (p c) i = p ((n : ℝ) + 1) i - p (n : ℝ) i := by
    intro n
    have hlt : (n : ℝ) < (n : ℝ) + 1 := by linarith
    have hcont_on : ContinuousOn (fun t => p t i) (Icc (n : ℝ) ((n : ℝ) + 1)) := fun t ht =>
      (hasDerivAt_pi.mp (hp.hasDerivAt t ((Nat.cast_nonneg n).trans ht.1))
        i).continuousAt.continuousWithinAt
    have hderiv_on : ∀ t ∈ Ioo (n : ℝ) ((n : ℝ) + 1),
        HasDerivAt (fun s => p s i) (LevinsNetwork.field C e (p t) i) t := fun t ht =>
      hasDerivAt_pi.mp (hp.hasDerivAt t ((Nat.cast_nonneg n).trans ht.1.le)) i
    obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope (fun t => p t i)
      (fun t => LevinsNetwork.field C e (p t) i) hlt hcont_on hderiv_on
    exact ⟨c, hc, by simpa using heq⟩
  choose c hc_mem hc_eq using hmvt
  have hc_top : Tendsto c atTop atTop :=
    tendsto_atTop_mono (fun n => (hc_mem n).1.le) tendsto_natCast_atTop_atTop
  have hlim1 : Tendsto (fun n : ℕ => LevinsNetwork.field C e (p (c n)) i) atTop
      (𝓝 (LevinsNetwork.field C e L i)) := hf_lim.comp hc_top
  have hlim2 : Tendsto (fun n : ℕ => LevinsNetwork.field C e (p (c n)) i) atTop (𝓝 0) := by
    simpa only [hc_eq] using hdiff_lim
  exact hne (tendsto_nhds_unique hlim1 hlim2)

private lemma exists_endemic_equilibrium [DecidableEq ι] [Nonempty ι] {C : Matrix ι ι ℝ}
    {e : ι → ℝ} (hirr : C.IsIrreducible) (he : ∀ i, 0 < e i)
    (hR : 1 < LevinsNetwork.persistenceNumber C e) :
    ∃ E : ι → ℝ, (∀ i, E i ∈ Ioo (0 : ℝ) 1) ∧ LevinsNetwork.field C e E = 0 := by
  set A : Matrix ι ι ℝ := C * (diagonal e)⁻¹ with hA_def
  have hAe : ∀ i j, A i j = C i j / e j := fun i j => by
    rw [hA_def, inv_diagonal_pos he, mul_diagonal, div_eq_mul_inv]
  have hA : A.IsIrreducible :=
    isIrreducible_of_pos_iff hirr
      (fun i j => by rw [hAe]; exact div_nonneg (hirr.nonneg i j) (he j).le)
      (fun i j => by rw [hAe, div_pos_iff_of_pos_right (he j)])
  obtain ⟨r, u, hr, hu, hAu, hbound⟩ := hA.perron_frobenius
  have hR_le : LevinsNetwork.persistenceNumber C e ≤ r := by
    unfold LevinsNetwork.persistenceNumber MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
    refine ENNReal.toReal_le_of_le_ofReal hr.le ?_
    refine iSup₂_le fun μ hμ => ?_
    rw [quasispectrum_eq_spectrum_union_zero, Set.mem_union, Set.mem_singleton_iff] at hμ
    rcases hμ with hμ | rfl
    · rw [← hA_def, spectrum.mem_iff, isUnit_iff_isUnit_det,
        isUnit_iff_ne_zero, not_not, Algebra.algebraMap_eq_smul_one] at hμ
      exact ENNReal.coe_le_coe.2 (by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.le]; exact hbound μ hμ)
    · simp
  have hr_gt1 : 1 < r := lt_of_lt_of_le hR hR_le
  -- Set `v i = u i / e i > 0`, so `(C *ᵥ v) i = r * e i * v i`.
  let v : ι → ℝ := fun i => u i / e i
  have hv_pos : ∀ i, 0 < v i := fun i => div_pos (hu i) (he i)
  have hCv : ∀ i, (C *ᵥ v) i = r * e i * v i := fun i => by
    have h1 := congrFun hAu i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    have h2 : ∑ j, C i j * v j = ∑ j, A i j * u j :=
      Finset.sum_congr rfl fun j _ => by simp only [v, hAe]; ring
    rw [h2, h1]
    simp only [v]
    field_simp [(he i).ne']
  -- Choose `ε > 0` so `p₀ = ε • v` satisfies `p₀ i ≤ 1 - r⁻¹ < 1`.
  obtain ⟨iₘ, hiₘ⟩ := Finite.exists_max v
  have hvₘ_pos : 0 < v iₘ := hv_pos iₘ
  set ε : ℝ := (1 - r⁻¹) / v iₘ
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hr_gt1)) hvₘ_pos
  let p₀ : ι → ℝ := fun i => ε * v i
  have hp₀_pos : ∀ i, 0 < p₀ i := fun i => mul_pos hε_pos (hv_pos i)
  have hp₀_le : ∀ i, p₀ i ≤ 1 - r⁻¹ := fun i => by
    calc p₀ i = (1 - r⁻¹) / v iₘ * v i := rfl
      _ ≤ (1 - r⁻¹) / v iₘ * v iₘ :=
          mul_le_mul_of_nonneg_left (hiₘ i) hε_pos.le
      _ = 1 - r⁻¹ := div_mul_cancel₀ _ hvₘ_pos.ne'
  -- Monotone operator `T p i = (C p)_i / (e_i + (C p)_i)`.
  let T : (ι → ℝ) → ι → ℝ := fun p i => (C *ᵥ p) i / (e i + (C *ᵥ p) i)
  have hT_mono : ∀ {p q : ι → ℝ}, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ q i) → ∀ i, T p i ≤ T q i := by
    intro p q hp hpq i
    have hCp : 0 ≤ (C *ᵥ p) i := mulVec_nonneg_of_nonneg hirr.nonneg hp i
    have hCq : (C *ᵥ p) i ≤ (C *ᵥ q) i :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpq j) (hirr.nonneg i j)
    have hd1 : 0 < e i + (C *ᵥ p) i := by linarith [he i]
    have hd2 : 0 < e i + (C *ᵥ q) i := by linarith [he i]
    rw [div_le_div_iff₀ hd1 hd2]
    nlinarith [he i]
  have hT_lt1 : ∀ {p : ι → ℝ}, (∀ i, 0 ≤ p i) → ∀ i, T p i < 1 := by
    intro p hp i
    have hCp : 0 ≤ (C *ᵥ p) i := mulVec_nonneg_of_nonneg hirr.nonneg hp i
    exact (div_lt_one (by linarith [he i])).mpr (by linarith [he i])
  have hp₀_sub : ∀ i, p₀ i ≤ T p₀ i := fun i => by
    have hCp₀ : (C *ᵥ p₀) i = r * e i * p₀ i := by
      have : C *ᵥ p₀ = ε • (C *ᵥ v) := by
        ext j; simp only [p₀, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [congrFun this i, Pi.smul_apply, smul_eq_mul, hCv i]
      simp only [p₀]; ring
    simp only [T, hCp₀]
    have hden : 0 < e i + r * e i * p₀ i := by
      have := mul_pos (mul_pos hr (he i)) (hp₀_pos i); linarith [he i]
    rw [le_div_iff₀ hden]
    have h1 : r * p₀ i ≤ r - 1 := by
      have := mul_le_mul_of_nonneg_left (hp₀_le i) hr.le
      rw [mul_sub, mul_one, mul_inv_cancel₀ hr.ne'] at this
      exact this
    nlinarith [mul_pos (he i) (hp₀_pos i)]
  -- Iterate `x n = T^[n] p₀`.
  let x : ℕ → ι → ℝ := fun n => T^[n] p₀
  have hx_succ : ∀ n, x (n + 1) = T (x n) := fun n => Function.iterate_succ_apply' T n p₀
  have hx_nonneg : ∀ n i, 0 ≤ x n i := by
    intro n
    induction n with
    | zero => exact fun i => (hp₀_pos i).le
    | succ n ih =>
      intro i
      rw [hx_succ n]
      have hCp := mulVec_nonneg_of_nonneg hirr.nonneg ih i
      exact div_nonneg hCp (by linarith [he i])
  have hx_step : ∀ n i, x n i ≤ x (n + 1) i := by
    intro n
    induction n with
    | zero => exact hp₀_sub
    | succ n ih =>
      intro i
      rw [hx_succ n, hx_succ (n + 1)]
      exact hT_mono (hx_nonneg n) ih i
  have hx_mono : ∀ i, Monotone (fun n => x n i) := fun i =>
    monotone_nat_of_le_succ fun n => hx_step n i
  have hx_le1 : ∀ n i, x n i ≤ 1 := by
    intro n i
    cases n with
    | zero => change p₀ i ≤ 1; linarith [hp₀_le i, inv_pos.mpr hr]
    | succ n => rw [hx_succ n]; exact (hT_lt1 (hx_nonneg n) i).le
  let E : ι → ℝ := fun i => ⨆ n, x n i
  have hx_lim : Tendsto x atTop (𝓝 E) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    exact tendsto_atTop_ciSup (hx_mono i) ⟨1, Set.forall_mem_range.mpr fun n => hx_le1 n i⟩
  have hE_pos : ∀ i, 0 < E i := fun i =>
    lt_of_lt_of_le (hp₀_pos i)
      (le_ciSup (f := fun n => x n i) ⟨1, Set.forall_mem_range.mpr fun n => hx_le1 n i⟩ 0)
  have hT_cont : ContinuousAt T E := by
    refine continuousAt_pi.mpr fun i => ?_
    have hnum : ContinuousAt (fun p : ι → ℝ => (C *ᵥ p) i) E :=
      (by simp only [Matrix.mulVec, dotProduct]; fun_prop :
        Continuous fun p : ι → ℝ => (C *ᵥ p) i).continuousAt
    have hden : ContinuousAt (fun p : ι → ℝ => e i + (C *ᵥ p) i) E :=
      continuousAt_const.add hnum
    have hne0 : e i + (C *ᵥ E) i ≠ 0 :=
      (by linarith [he i, mulVec_nonneg_of_nonneg hirr.nonneg (fun j => (hE_pos j).le) i] :
        0 < e i + (C *ᵥ E) i).ne'
    exact hnum.div hden hne0
  have hTE_lim : Tendsto (fun n => T (x n)) atTop (𝓝 (T E)) := hT_cont.tendsto.comp hx_lim
  have hTE_lim2 : Tendsto (fun n => T (x n)) atTop (𝓝 E) := by
    have : (fun n => T (x n)) = fun n => x (n + 1) := funext fun n => (hx_succ n).symm
    rw [this]
    exact hx_lim.comp (tendsto_add_atTop_nat 1)
  have hTE : T E = E := tendsto_nhds_unique hTE_lim hTE_lim2
  have hE_lt1 : ∀ i, E i < 1 := fun i => by
    rw [← congrFun hTE i]
    exact hT_lt1 (fun j => (hE_pos j).le) i
  refine ⟨E, fun i => ⟨hE_pos i, hE_lt1 i⟩, funext fun i => ?_⟩
  have hEi : (C *ᵥ E) i / (e i + (C *ᵥ E) i) = E i := congrFun hTE i
  have hden : 0 < e i + (C *ᵥ E) i := by
    linarith [he i, mulVec_nonneg_of_nonneg hirr.nonneg (fun j => (hE_pos j).le) i]
  rw [div_eq_iff hden.ne'] at hEi
  simp only [LevinsNetwork.field, Pi.zero_apply]
  linarith

private lemma endemic_le_of_field_zero [Nonempty ι] {C : Matrix ι ι ℝ} {e : ι → ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (he : ∀ i, 0 < e i) {E E' : ι → ℝ}
    (hE : ∀ i, E i ∈ Ioo (0 : ℝ) 1) (hE0 : LevinsNetwork.field C e E = 0)
    (hE' : ∀ i, E' i ∈ Ioo (0 : ℝ) 1) (hE'0 : LevinsNetwork.field C e E' = 0) :
    ∀ i, E' i ≤ E i := by
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => E' i / E i
  set α : ℝ := E' i₀ / E i₀
  by_contra hnot
  push Not at hnot
  obtain ⟨i₁, hi₁⟩ := hnot
  have hα_gt1 : 1 < α :=
    lt_of_lt_of_le ((one_lt_div (hE i₁).1).mpr hi₁) (hi₀ i₁)
  have hle_α : ∀ j, E' j ≤ α * E j := fun j =>
    (div_le_iff₀ (hE j).1).mp (hi₀ j)
  have hEq_i₀ : E' i₀ = α * E i₀ := (div_eq_iff (hE i₀).1.ne').mp rfl
  have hC_le : (C *ᵥ E') i₀ ≤ α * (C *ᵥ E) i₀ := by
    calc (C *ᵥ E') i₀ = ∑ j, C i₀ j * E' j := rfl
      _ ≤ ∑ j, C i₀ j * (α * E j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle_α j) (hC i₀ j)
      _ = α * (C *ᵥ E) i₀ := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  have hE_eq : (1 - E i₀) * (C *ᵥ E) i₀ = e i₀ * E i₀ := by
    have := congrFun hE0 i₀; simp only [LevinsNetwork.field, Pi.zero_apply] at this; linarith
  have hE'_eq : (1 - E' i₀) * (C *ᵥ E') i₀ = e i₀ * E' i₀ := by
    have := congrFun hE'0 i₀; simp only [LevinsNetwork.field, Pi.zero_apply] at this; linarith
  have hCE_pos : 0 < (C *ᵥ E) i₀ := by
    have hprod : 0 < (1 - E i₀) * (C *ᵥ E) i₀ := by rw [hE_eq]; exact mul_pos (he i₀) (hE i₀).1
    exact pos_of_mul_pos_right hprod (sub_pos.mpr (hE i₀).2).le
  have h1_lt : 1 - E' i₀ < 1 - E i₀ := by
    have : E i₀ < α * E i₀ := lt_mul_of_one_lt_left (hE i₀).1 hα_gt1
    linarith
  have h1_pos : 0 < 1 - E' i₀ := sub_pos.mpr (hE' i₀).2
  have hstrict : (1 - E' i₀) * (C *ᵥ E') i₀ < α * ((1 - E i₀) * (C *ᵥ E) i₀) := by
    calc (1 - E' i₀) * (C *ᵥ E') i₀
        ≤ (1 - E' i₀) * (α * (C *ᵥ E) i₀) := mul_le_mul_of_nonneg_left hC_le h1_pos.le
      _ < (1 - E i₀) * (α * (C *ᵥ E) i₀) :=
          mul_lt_mul_of_pos_right h1_lt (mul_pos (by linarith) hCE_pos)
      _ = α * ((1 - E i₀) * (C *ᵥ E) i₀) := by ring
  rw [hE'_eq, hE_eq, hEq_i₀] at hstrict
  linarith

private lemma monotone_of_field_pos {C : Matrix ι ι ℝ} {e : ι → ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (he : ∀ i, 0 ≤ e i) {p : ℝ → ι → ℝ}
    (hp : LevinsNetwork.IsSolution C e p) (hp0 : ∀ i, p 0 i ∈ Icc 0 1)
    (hfpos : ∀ i, 0 < LevinsNetwork.field C e (p 0) i) :
    ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ i, p s i ≤ p t i := by
  have hev_i : ∀ i, ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), p 0 i ≤ p δ i := by
    intro i
    have hd := hasDerivAt_pi.mp (hp.hasDerivAt 0 le_rfl) i
    have hslope := hd.tendsto_slope_zero_right.eventually (lt_mem_nhds (hfpos i))
    filter_upwards [hslope, self_mem_nhdsWithin] with δ hδ hδpos
    simp only [zero_add, smul_eq_mul] at hδ
    have hsub : 0 < p δ i - p 0 i := pos_of_mul_pos_right hδ (inv_pos.mpr hδpos).le
    linarith
  have hev_all : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), ∀ i, p 0 i ≤ p δ i :=
    Filter.eventually_all.mpr hev_i
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_all
  obtain ⟨r, hr_pos, hr⟩ := hev_all
  have hstep : ∀ {u δ : ℝ}, 0 ≤ u → 0 ≤ δ → δ < r → ∀ i, p u i ≤ p (u + δ) i := by
    intro u δ hu hδ hδr i
    rcases eq_or_lt_of_le hδ with rfl | hδpos
    · simp
    · have h0le : ∀ j, p 0 j ≤ p δ j := by
        refine hr ?_ hδpos
        rw [Real.dist_eq, sub_zero, abs_of_pos hδpos]
        exact hδr
      exact le_of_le_initial hC he hp (isSolution_shift hp hδpos.le) hp0
        (fun j => by simpa using hp.mem_Icc hC he hp0 hδpos.le j)
        (fun j => by simpa using h0le j) hu i
  intro s t hs hst
  obtain ⟨N, hN⟩ := exists_nat_gt ((t - s) / r)
  have hN_pos : 0 < (N + 1 : ℕ) := Nat.succ_pos N
  set δ : ℝ := (t - s) / ((N + 1 : ℕ) : ℝ)
  have hδ_nonneg : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hst) (Nat.cast_nonneg _)
  have hδ_lt : δ < r := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    have h1 : t - s < r * (N : ℝ) := by
      have := (div_lt_iff₀ hr_pos).mp hN; linarith
    have h2 : r * (N : ℝ) < r * ((N + 1 : ℕ) : ℝ) := by
      push_cast; nlinarith
    linarith
  have hind : ∀ k : ℕ, ∀ i, p s i ≤ p (s + (k : ℝ) * δ) i := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      have h1 := ih i
      have h2 := hstep (by positivity : 0 ≤ s + (k : ℝ) * δ) hδ_nonneg hδ_lt i
      have heq : s + ((k + 1 : ℕ) : ℝ) * δ = s + (k : ℝ) * δ + δ := by push_cast; ring
      rw [heq]
      exact h1.trans h2
  have hfinal : s + ((N + 1 : ℕ) : ℝ) * δ = t := by
    simp only [δ]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN_pos.ne')]
    ring
  intro i
  simpa only [hfinal] using hind (N + 1) i

private lemma antitone_of_field_neg {C : Matrix ι ι ℝ} {e : ι → ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (he : ∀ i, 0 ≤ e i) {p : ℝ → ι → ℝ}
    (hp : LevinsNetwork.IsSolution C e p) (hp0 : ∀ i, p 0 i ∈ Icc 0 1)
    (hfneg : ∀ i, LevinsNetwork.field C e (p 0) i < 0) :
    ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ i, p t i ≤ p s i := by
  have hev_i : ∀ i, ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), p δ i ≤ p 0 i := by
    intro i
    have hd := hasDerivAt_pi.mp (hp.hasDerivAt 0 le_rfl) i
    have hslope := hd.tendsto_slope_zero_right.eventually (gt_mem_nhds (hfneg i))
    filter_upwards [hslope, self_mem_nhdsWithin] with δ hδ hδpos
    simp only [zero_add, smul_eq_mul] at hδ
    have hsub : p δ i - p 0 i < 0 :=
      ((mul_neg_iff.mp hδ).resolve_right fun h => by linarith [inv_pos.mpr hδpos]).2
    linarith
  have hev_all : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), ∀ i, p δ i ≤ p 0 i :=
    Filter.eventually_all.mpr hev_i
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_all
  obtain ⟨r, hr_pos, hr⟩ := hev_all
  have hstep : ∀ {u δ : ℝ}, 0 ≤ u → 0 ≤ δ → δ < r → ∀ i, p (u + δ) i ≤ p u i := by
    intro u δ hu hδ hδr i
    rcases eq_or_lt_of_le hδ with rfl | hδpos
    · simp
    · have hle0 : ∀ j, p δ j ≤ p 0 j := by
        refine hr ?_ hδpos
        rw [Real.dist_eq, sub_zero, abs_of_pos hδpos]
        exact hδr
      exact le_of_le_initial hC he (isSolution_shift hp hδpos.le) hp
        (fun j => by simpa using hp.mem_Icc hC he hp0 hδpos.le j) hp0
        (fun j => by simpa using hle0 j) hu i
  intro s t hs hst
  obtain ⟨N, hN⟩ := exists_nat_gt ((t - s) / r)
  have hN_pos : 0 < (N + 1 : ℕ) := Nat.succ_pos N
  set δ : ℝ := (t - s) / ((N + 1 : ℕ) : ℝ)
  have hδ_nonneg : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hst) (Nat.cast_nonneg _)
  have hδ_lt : δ < r := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    have h1 : t - s < r * (N : ℝ) := by
      have := (div_lt_iff₀ hr_pos).mp hN; linarith
    have h2 : r * (N : ℝ) < r * ((N + 1 : ℕ) : ℝ) := by
      push_cast; nlinarith
    linarith
  have hind : ∀ k : ℕ, ∀ i, p (s + (k : ℝ) * δ) i ≤ p s i := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      have h1 := ih i
      have h2 := hstep (by positivity : 0 ≤ s + (k : ℝ) * δ) hδ_nonneg hδ_lt i
      have heq : s + ((k + 1 : ℕ) : ℝ) * δ = s + (k : ℝ) * δ + δ := by push_cast; ring
      rw [heq]
      exact h2.trans h1
  have hfinal : s + ((N + 1 : ℕ) : ℝ) * δ = t := by
    simp only [δ]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN_pos.ne')]
    ring
  intro i
  simpa only [hfinal] using hind (N + 1) i

/-- **Lajmanovich–Yorke theorem, endemic case (`R₀ > 1`)**: when `C` is irreducible and `R₀ > 1`,
there is a unique equilibrium `E ∈ (0, 1)^ι`, and every solution starting in `[0, 1]^ι \ {0}`
tends to `E`. -/
theorem exists_endemic_of_one_lt_persistenceNumber [DecidableEq ι] [Nonempty ι]
    (C : Matrix ι ι ℝ) (e : ι → ℝ) (hirr : C.IsIrreducible) (he : ∀ i, 0 < e i)
    (hR : 1 < LevinsNetwork.persistenceNumber C e) :
    ∃ E : ι → ℝ, (∀ i, E i ∈ Set.Ioo (0 : ℝ) 1) ∧ LevinsNetwork.field C e E = 0 ∧
      (∀ E' : ι → ℝ, (∀ i, E' i ∈ Set.Ioo (0 : ℝ) 1) → LevinsNetwork.field C e E' = 0 →
        E' = E) ∧
      ∀ I : ℝ → ι → ℝ, LevinsNetwork.IsSolution C e I → (∀ i, I 0 i ∈ Set.Icc (0 : ℝ) 1) →
        I 0 ≠ 0 → Tendsto I atTop (𝓝 E) := by
  obtain ⟨E, hE_mem, hE_zero⟩ := exists_endemic_equilibrium hirr he hR
  have huniq : ∀ E' : ι → ℝ, (∀ i, E' i ∈ Ioo (0 : ℝ) 1) →
      LevinsNetwork.field C e E' = 0 → E' = E := fun E' hE' hE'0 =>
    funext fun i => le_antisymm
      (endemic_le_of_field_zero hirr.nonneg he hE_mem hE_zero hE' hE'0 i)
      (endemic_le_of_field_zero hirr.nonneg he hE' hE'0 hE_mem hE_zero i)
  refine ⟨E, hE_mem, hE_zero, huniq, fun I hI hI₀ hne => ?_⟩
  have hI_ic : IsIntegralCurveOn I (fun _ => LevinsNetwork.field C e) (Ici 0) :=
    fun t ht => (hI.hasDerivAt t ht).hasDerivWithinAt
  have hI_box : ∀ t, 0 ≤ t → I t ∈ Icc (0 : ι → ℝ) (fun _ => 1) := fun t ht =>
    ⟨fun i => (hI.mem_Icc hirr.nonneg (fun j => (he j).le) hI₀ ht i).1,
      fun i => (hI.mem_Icc hirr.nonneg (fun j => (he j).le) hI₀ ht i).2⟩
  have hI1_pos : ∀ i, 0 < I 1 i := pos_of_ne_zero_of_isIrreducible hirr hI_ic hI_box hne 1 one_pos
  -- Choose `c ∈ (0, 1)` such that `c * E i ≤ I 1 i` for all `i`.
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => I 1 i / E i
  set c : ℝ := min (1 / 2) (I 1 i₀ / E i₀)
  have hc_pos : 0 < c := lt_min (by norm_num) (div_pos (hI1_pos i₀) (hE_mem i₀).1)
  have hc_lt1 : c < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hcE_le_I1 : ∀ i, c * E i ≤ I 1 i := fun i => by
    have h1 : c ≤ I 1 i / E i := (min_le_right _ _).trans (hi₀ i)
    exact (le_div_iff₀ (hE_mem i).1).mp h1
  -- Build lower solution `Ilow` from `c • E` and upper solution `Ihigh` from `1`.
  obtain ⟨Ilow, hIlow0, hIlow_sol, hIlow_box, _⟩ :=
    exists_unique_solution C e hirr.nonneg he (fun i => c * E i) fun i =>
      ⟨mul_nonneg hc_pos.le (hE_mem i).1.le, by nlinarith [(hE_mem i).1, (hE_mem i).2]⟩
  obtain ⟨Ihigh, hIhigh0, hIhigh_sol, hIhigh_box, _⟩ :=
    exists_unique_solution C e hirr.nonneg he (fun _ => 1) fun _ => ⟨zero_le_one, le_rfl⟩
  have hE_sol : LevinsNetwork.IsSolution C e (fun _ => E) := isSolution_const_of_field_zero hE_zero
  have hE_Icc : ∀ i, E i ∈ Icc (0 : ℝ) 1 := fun i => ⟨(hE_mem i).1.le, (hE_mem i).2.le⟩
  have hI1_sol : LevinsNetwork.IsSolution C e (fun t => I (t + 1)) :=
    isSolution_shift hI zero_le_one
  have hI1_Icc : ∀ i, I (0 + 1) i ∈ Icc (0 : ℝ) 1 := fun i => by
    simpa using hI.mem_Icc hirr.nonneg (fun j => (he j).le) hI₀ zero_le_one i
  -- Sandwich: `Ilow t ≤ I (t + 1) ≤ Ihigh t` and `Ilow t ≤ E ≤ Ihigh t` for all `t ≥ 0`.
  have hlow_le_I1 : ∀ t, 0 ≤ t → ∀ i, Ilow t i ≤ I (t + 1) i := fun t ht i =>
    le_of_le_initial hirr.nonneg (fun j => (he j).le) hIlow_sol hI1_sol
      (fun j => hIlow_box 0 le_rfl j) hI1_Icc
      (fun j => by simpa [hIlow0] using hcE_le_I1 j) ht i
  have hI1_le_high : ∀ t, 0 ≤ t → ∀ i, I (t + 1) i ≤ Ihigh t i := fun t ht i =>
    le_of_le_initial hirr.nonneg (fun j => (he j).le) hI1_sol hIhigh_sol
      hI1_Icc (fun j => hIhigh_box 0 le_rfl j)
      (fun j => by simpa [hIhigh0] using (hI1_Icc j).2) ht i
  have hlow_le_E : ∀ t, 0 ≤ t → ∀ i, Ilow t i ≤ E i := fun t ht i =>
    le_of_le_initial hirr.nonneg (fun j => (he j).le) hIlow_sol hE_sol
      (fun j => hIlow_box 0 le_rfl j) hE_Icc
      (fun j => by rw [hIlow0]; nlinarith [(hE_mem j).1]) ht i
  have hE_le_high : ∀ t, 0 ≤ t → ∀ i, E i ≤ Ihigh t i := fun t ht i =>
    le_of_le_initial hirr.nonneg (fun j => (he j).le) hE_sol hIhigh_sol
      hE_Icc (fun j => hIhigh_box 0 le_rfl j)
      (fun j => by rw [hIhigh0]; exact (hE_mem j).2.le) ht i
  -- `Ilow` is monotone increasing on `[0, ∞)`, hence converges to `E`.
  have hlow_fpos : ∀ i, 0 < LevinsNetwork.field C e (Ilow 0) i := fun i => by
    rw [hIlow0]
    have hE_eq : (1 - E i) * (C *ᵥ E) i = e i * E i := by
      have := congrFun hE_zero i; simp only [LevinsNetwork.field, Pi.zero_apply] at this; linarith
    have hCE_pos : 0 < (C *ᵥ E) i := by
      have hprod : 0 < (1 - E i) * (C *ᵥ E) i := by rw [hE_eq]; exact mul_pos (he i) (hE_mem i).1
      exact pos_of_mul_pos_right hprod (sub_pos.mpr (hE_mem i).2).le
    have hC_smul : (C *ᵥ fun j => c * E j) i = c * (C *ᵥ E) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [LevinsNetwork.field, hC_smul]
    have hrew : (1 - c * E i) * (c * (C *ᵥ E) i) - e i * (c * E i) =
        c * (1 - c) * E i * (C *ᵥ E) i := by nlinarith [hE_eq]
    rw [hrew]
    have h1mc : 0 < 1 - c := sub_pos.mpr hc_lt1
    have hEi : 0 < E i := (hE_mem i).1
    positivity
  have hlow_mono : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ i, Ilow s i ≤ Ilow t i :=
    monotone_of_field_pos hirr.nonneg (fun j => (he j).le) hIlow_sol
      (fun j => hIlow_box 0 le_rfl j) hlow_fpos
  have hlow_lim : Tendsto Ilow atTop (𝓝 E) := by
    let L : ι → ℝ := fun i => ⨆ t : {t : ℝ // 0 ≤ t}, Ilow t.1 i
    have hL_lim : Tendsto Ilow atTop (𝓝 L) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      have hbdd : BddAbove (Set.range fun t : {t : ℝ // 0 ≤ t} => Ilow t.1 i) :=
        ⟨E i, Set.forall_mem_range.mpr fun t => hlow_le_E t.1 t.2 i⟩
      have h1 : Tendsto (fun t : {t : ℝ // 0 ≤ t} => Ilow t.1 i) atTop (𝓝 (L i)) :=
        tendsto_atTop_ciSup (fun a b hab => hlow_mono a.2 hab i) hbdd
      rw [Metric.tendsto_atTop] at h1 ⊢
      intro ε hε
      obtain ⟨⟨T, hT0⟩, hT⟩ := h1 ε hε
      exact ⟨T, fun t ht => hT ⟨t, hT0.trans ht⟩ ht⟩
    have hL_zero : LevinsNetwork.field C e L = 0 := field_eq_zero_of_tendsto hIlow_sol hL_lim
    have hL_mem : ∀ i, L i ∈ Ioo (0 : ℝ) 1 := fun i => by
      have hbdd : BddAbove (Set.range fun t : {t : ℝ // 0 ≤ t} => Ilow t.1 i) :=
        ⟨E i, Set.forall_mem_range.mpr fun t => hlow_le_E t.1 t.2 i⟩
      have hlo : c * E i ≤ L i := by
        simpa [hIlow0] using le_ciSup hbdd ⟨0, le_rfl⟩
      have hhi : L i ≤ E i := ciSup_le fun t => hlow_le_E t.1 t.2 i
      exact ⟨lt_of_lt_of_le (mul_pos hc_pos (hE_mem i).1) hlo, lt_of_le_of_lt hhi (hE_mem i).2⟩
    rwa [huniq L hL_mem hL_zero] at hL_lim
  -- `Ihigh` is antitone on `[0, ∞)`, hence converges to `E`.
  have hhigh_fneg : ∀ i, LevinsNetwork.field C e (Ihigh 0) i < 0 := fun i => by
    rw [hIhigh0]
    simp only [LevinsNetwork.field, sub_self, zero_mul, mul_one, zero_sub]
    exact neg_lt_zero.mpr (he i)
  have hhigh_anti : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ i, Ihigh t i ≤ Ihigh s i :=
    antitone_of_field_neg hirr.nonneg (fun j => (he j).le) hIhigh_sol
      (fun j => hIhigh_box 0 le_rfl j) hhigh_fneg
  have hhigh_lim : Tendsto Ihigh atTop (𝓝 E) := by
    let U : ι → ℝ := fun i => ⨅ t : {t : ℝ // 0 ≤ t}, Ihigh t.1 i
    have hU_lim : Tendsto Ihigh atTop (𝓝 U) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      have hbdd : BddBelow (Set.range fun t : {t : ℝ // 0 ≤ t} => Ihigh t.1 i) :=
        ⟨E i, Set.forall_mem_range.mpr fun t => hE_le_high t.1 t.2 i⟩
      have h1 : Tendsto (fun t : {t : ℝ // 0 ≤ t} => Ihigh t.1 i) atTop (𝓝 (U i)) :=
        tendsto_atTop_ciInf (fun a b hab => hhigh_anti a.2 hab i) hbdd
      rw [Metric.tendsto_atTop] at h1 ⊢
      intro ε hε
      obtain ⟨⟨T, hT0⟩, hT⟩ := h1 ε hε
      exact ⟨T, fun t ht => hT ⟨t, hT0.trans ht⟩ ht⟩
    have hU_zero : LevinsNetwork.field C e U = 0 := field_eq_zero_of_tendsto hIhigh_sol hU_lim
    have hU_mem : ∀ i, U i ∈ Ioo (0 : ℝ) 1 := fun i => by
      have hbdd : BddBelow (Set.range fun t : {t : ℝ // 0 ≤ t} => Ihigh t.1 i) :=
        ⟨E i, Set.forall_mem_range.mpr fun t => hE_le_high t.1 t.2 i⟩
      have hlo : E i ≤ U i := le_ciInf fun t => hE_le_high t.1 t.2 i
      have hhi : U i ≤ 1 := by simpa [hIhigh0] using ciInf_le hbdd ⟨0, le_rfl⟩
      have hne1 : U i ≠ 1 := fun h1 => by
        have h0 := congrFun hU_zero i
        simp only [LevinsNetwork.field, h1, sub_self, zero_mul, mul_one, zero_sub,
          Pi.zero_apply] at h0
        linarith [he i]
      exact ⟨lt_of_lt_of_le (hE_mem i).1 hlo, lt_of_le_of_ne hhi hne1⟩
    rwa [huniq U hU_mem hU_zero] at hU_lim
  -- Squeeze `I (t + 1)` between `Ilow t` and `Ihigh t`, then shift back.
  have hI_shift_lim : Tendsto (fun t => I (t + 1)) atTop (𝓝 E) := by
    refine tendsto_pi_nhds.mpr fun i =>
      tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (tendsto_pi_nhds.mp hlow_lim i) (tendsto_pi_nhds.mp hhigh_lim i) ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht using hlow_le_I1 t ht i
    · filter_upwards [eventually_ge_atTop 0] with t ht using hI1_le_high t ht i
  have hcomp := hI_shift_lim.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  simpa [Function.comp_def] using hcomp

end Domains.Biology.Epidemiology.MultigroupSISThreshold
