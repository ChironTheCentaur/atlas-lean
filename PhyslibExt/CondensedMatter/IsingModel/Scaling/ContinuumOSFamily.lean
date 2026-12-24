/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSTangent
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.GramStrip

/-!
# Smooth Families of Chart Vectors (rung M4c, part b2)

Rung M4c(b2) of the operator model for `ShiftOrbitTests.eq_one_of_tests` (Z. Qiu, *Universal
rotational invariance of three-dimensional spin models*, arXiv:2612.26587, `angle.tex`,
`lem:wide`): the chart vectors `V_F(x) = [R_x F]` are smooth in the angle.

The proof does not use the rotation group: it only needs a **test tower**, a family of test
tuples `f_j^{(n)}(s, ·)` in which each order is the `s`-derivative of the previous one, all
admissible (`GoodT`, common radius) and jointly continuous in `(s, z)`.

* `hasDerivAt_hvec_of_moduli`: the core of `hasDerivAt_tanU_hvec_zero` (slot telescoping
  through `mix`, `norm_hvec_le`, `norm_hvec_mix_sub_le`) for **any** family of tests whose
  difference quotients converge uniformly, not only translates;
* `TestTower`, `towerVec T a s = [(f_j^{(a_j)}(s, ·))_j]`;
* `hasDerivAt_towerVec`: `d/ds towerVec T a = ∑_i towerVec T (a + e_i)` (Leibniz over slots);
* `contDiff_towerVec`: `towerVec T a` is `C^∞`;
* `stripData_towerVec`: with a Gram kernel `g(x + y)` on `(-r, r)²` (the rotation-invariance
  input, a hypothesis here) the derivative data is `StripData` (via `stripData_of_gram`).

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Transfer

open Finset Filter Topology UniformSpace Set
open StatMech.Lattice StatMech.ConfigSpace StatMech.Ising StatMech.Ising.Triviality
open StatMech.Ising.Criticality StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.ReflectionSemigroup
open StatMech.Ising.Scaling.OddOrder StatMech.Ising.Scaling.MirrorSum
open scoped ComplexConjugate NNReal ContDiff

variable {d : ℕ} {R : SiteReflection d} {ρ : RealReflection R}
variable {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ}
variable [Fact (IsPSDKernel (cKernel M ρ))]

/-! ## The derivative law for a family of tests with uniform moduli -/

/-- **Derivative law for an abstract family of tests**: if the tests `fam t` have uniformly
converging difference quotients `-g` at `t = 0`, then `t ↦ [fam t]` has derivative
`-∑_i [fam 0 with slot i = g_i]` at `0`. (The proof is that of `hasDerivAt_tanU_hvec_zero`.) -/
theorem hasDerivAt_hvec_of_moduli (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) (F : ShiftFrame ρ) {k B : ℕ} {fam : ℝ → Fin k → (Fin d → ℝ) → ℝ}
    {g : Fin k → (Fin d → ℝ) → ℝ} (hfam : ∀ t j, GoodT ρ B (fam t j)) (hg : ∀ j, GoodT ρ B (g j))
    {Cf : ℝ} (hCf0 : 0 ≤ Cf) (hCfam : ∀ t : ℝ, |t| ≤ 1 → ∀ j z, |fam t j z| ≤ Cf)
    (hmodfam : ∀ ε > 0, ∃ δ > 0, ∀ j z (t : ℝ), |t| < δ → |fam t j z - fam 0 j z| ≤ ε)
    (hmodq : ∀ ε > 0, ∃ δ > 0, ∀ j z (t : ℝ), t ≠ 0 → |t| < δ →
      |t⁻¹ * (fam t j z - fam 0 j z) + g j z| ≤ ε) :
    HasDerivAt (fun t => hvec (K := cKernel M ρ) (CMono.of (fam t) (GoodT.tests (hfam t))))
      (-∑ i, hvec (K := cKernel M ρ) (CMono.of _ (GoodT.tests (GoodT.update (hfam 0) i (hg i)))))
      0 := by
  set f := fam 0 with hfdef
  have hf : ∀ j, GoodT ρ B (f j) := hfam 0
  set B' := B
  have hf' : ∀ j, GoodT ρ B' (f j) := hf
  have hg' : ∀ j, GoodT ρ B' (g j) := hg
  have hft : ∀ t : ℝ, |t| ≤ 1 → ∀ j, GoodT ρ B' (fam t j) := fun t _ j => hfam t j
  have hCf : ∀ j z, |f j z| ≤ Cf := hCfam 0 (by simp)
  obtain ⟨Cg, hCg0, hCg⟩ := GoodT.exists_bound hg
  set Mb : ℝ := 2 * Cf + 2 * Cg + 1
  have hMb0 : 0 ≤ Mb := by positivity
  set L := momentLipConst d (k + k) (fun _ => B' + 1) Mb
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set η : ℝ := ε / (2 * ((k : ℝ) * (k + 1) + 1))
  have hη : 0 < η := by positivity
  set ε' : ℝ := min 1 (η ^ 2 / (|L| + 1))
  have hε' : 0 < ε' := lt_min one_pos (by positivity)
  have hε'1 : ε' ≤ 1 := min_le_left _ _
  have hsq : Real.sqrt (L * ε') ≤ η := by
    have h1 : L * ε' ≤ η ^ 2 := by
      calc L * ε' ≤ (|L| + 1) * ε' := mul_le_mul_of_nonneg_right (by linarith [le_abs_self L])
            hε'.le
        _ ≤ (|L| + 1) * (η ^ 2 / (|L| + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = η ^ 2 := by field_simp
    calc Real.sqrt (L * ε') ≤ Real.sqrt (η ^ 2) := Real.sqrt_le_sqrt h1
      _ = η := Real.sqrt_sq hη.le
  obtain ⟨δf, hδf, hmodf⟩ := hmodfam ε' hε'
  obtain ⟨δq, hδq, hmodq⟩ := hmodq ε' hε'
  refine ⟨min 1 (min δf δq), lt_min one_pos (lt_min hδf hδq), fun t ht htδ => ?_⟩
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
  rw [dist_zero_right, Real.norm_eq_abs] at htδ
  have ht1 : |t| ≤ 1 := (htδ.trans_le (min_le_left _ _)).le
  have htf : |t| < δf := htδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htq : |t| < δq := htδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set ft := fam t
  have hft' := hft t ht1
  -- the slope as a telescoping sum
  set u : ℕ → KernelHilbert (cKernel M ρ) := fun n =>
    hvec (CMono.of _ (GoodT.tests (GoodT.mix hf' hft' n)))
  have huk : u k = hvec (CMono.of ft (GoodT.tests hft')) :=
    hvec_of_congr (mix_k f ft) _ _
  have hu0 : u 0 = hvec (CMono.of f (GoodT.tests hf)) :=
    hvec_of_congr (mix_zero f ft) _ _
  have htel : hvec (CMono.of ft (GoodT.tests hft')) - hvec (CMono.of f (GoodT.tests hf)) =
      ∑ i : Fin k, hvec (K := cKernel M ρ) (CMono.of _ (GoodT.tests (GoodT.update
        (GoodT.mix hf' hft' i) i ((hft' i).sub (hf' i))))) := by
    rw [← huk, ← hu0, ← Finset.sum_range_sub, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact hvec_mix_succ hφ hM F hf' hft' i
  simp only [zero_add]
  rw [htel, dist_eq_norm, sub_neg_eq_add, Finset.smul_sum, ← Finset.sum_add_distrib]
  -- per-slot bound
  have hslot : ∀ i : Fin k,
      ‖t⁻¹ • hvec (K := cKernel M ρ) (CMono.of _ (GoodT.tests (GoodT.update
        (GoodT.mix hf' hft' i) i ((hft' i).sub (hf' i))))) +
        hvec (CMono.of _ (GoodT.tests (GoodT.update hf i (hg i))))‖ ≤ η + k * η := by
    intro i
    set q := t⁻¹ • (ft i - f i) + g i
    have hq : GoodT ρ B' q := (((hft' i).sub (hf' i)).smul _).add (hg' i)
    have e1 : t⁻¹ • hvec (K := cKernel M ρ) (CMono.of _ (GoodT.tests (GoodT.update
        (GoodT.mix hf' hft' i) i ((hft' i).sub (hf' i))))) =
        hvec (CMono.of _ (GoodT.tests (GoodT.update (GoodT.mix hf' hft' i) i hq))) -
          hvec (CMono.of _ (GoodT.tests (GoodT.update (GoodT.mix hf' hft' i) i (hg' i)))) := by
      rw [hvec_update_add hφ hM F (GoodT.mix hf' hft' i) i (((hft' i).sub (hf' i)).smul _)
        (hg' i), hvec_update_smul hφ hM F (GoodT.mix hf' hft' i) i ((hft' i).sub (hf' i)),
        add_sub_cancel_right, Complex.coe_smul]
    have e2 : hvec (K := cKernel M ρ) (CMono.of _ (GoodT.tests (GoodT.update hf i (hg i)))) =
        hvec (CMono.of _ (GoodT.tests (GoodT.mix (GoodT.update hf' i (hg' i))
          (GoodT.update hft' i (hg' i)) 0))) :=
      hvec_of_congr (mix_zero _ _).symm _ _
    have e3 : hvec (K := cKernel M ρ) (CMono.of _ (GoodT.tests (GoodT.update
        (GoodT.mix hf' hft' i) i (hg' i)))) =
        hvec (CMono.of _ (GoodT.tests (GoodT.mix (GoodT.update hf' i (hg' i))
          (GoodT.update hft' i (hg' i)) i))) :=
      hvec_of_congr (mix_update f ft i (g i)).symm _ _
    rw [e1, e2, e3, sub_add_eq_add_sub, add_sub_assoc]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · -- the difference-quotient remainder
      refine (norm_hvec_le hd hφ hM F (GoodT.update (GoodT.mix hf' hft' i) i hq) i hε' hMb0
        (fun j z => ?_) (fun z => ?_)).trans hsq
      · rcases eq_or_ne j i with rfl | hj
        · simp only [Function.update_self]
          have := hmodq j z t ht htq
          have hg1 := hCg j z
          simp only [q, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          calc |t⁻¹ * (ft j z - f j z) + g j z| ≤ ε' := this
            _ ≤ Mb := by simp only [Mb]; linarith
        · rw [Function.update_of_ne hj]
          simp only [mix]
          split_ifs
          · have := hCfam t ht1 j z
            simp only [Mb]; linarith
          · have := hCf j z
            simp only [Mb]; linarith
      · simp only [Function.update_self, q, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul]
        exact hmodq i z t ht htq
    · -- switching the other slots
      rw [norm_sub_rev]
      have hmix := norm_hvec_mix_sub_le hd hφ hM F (GoodT.update hf' i (hg' i))
        (GoodT.update hft' i (hg' i)) hε' hMb0 (fun j z => ?_) (fun j z => ?_) (fun j z => ?_)
        (fun j z => ?_) i i.isLt.le
      · refine hmix.trans ?_
        have hik : ((i : ℕ) : ℝ) ≤ k := by exact_mod_cast i.isLt.le
        calc ((i : ℕ) : ℝ) * Real.sqrt (L * ε') ≤ k * η :=
              mul_le_mul hik hsq (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
          _ = k * η := rfl
      · rcases eq_or_ne j i with rfl | hj
        · simp only [Function.update_self]; have := hCg j z; simp only [Mb]; linarith
        · rw [Function.update_of_ne hj]; have := hCf j z; simp only [Mb]; linarith
      · rcases eq_or_ne j i with rfl | hj
        · simp only [Function.update_self]; have := hCg j z; simp only [Mb]; linarith
        · rw [Function.update_of_ne hj]; have := hCfam t ht1 j z
          simp only [Mb]; linarith
      · rcases eq_or_ne j i with rfl | hj
        · simp only [Function.update_self, sub_self, abs_zero]; exact hMb0
        · rw [Function.update_of_ne hj, Function.update_of_ne hj]
          have := hmodf j z t htf
          simp only [Mb]; linarith
      · rcases eq_or_ne j i with rfl | hj
        · simp only [Function.update_self, sub_self, abs_zero]; exact hε'.le
        · rw [Function.update_of_ne hj, Function.update_of_ne hj]
          exact hmodf j z t htf
  calc ‖∑ i : Fin k, (t⁻¹ • hvec (K := cKernel M ρ) (CMono.of _ (GoodT.tests (GoodT.update
        (GoodT.mix hf' hft' i) i ((hft' i).sub (hf' i))))) +
        hvec (CMono.of _ (GoodT.tests (GoodT.update hf i (hg i)))))‖
      ≤ ∑ i : Fin k, (η + k * η) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hslot i)
    _ = k * (k + 1) * η := by simp; ring
    _ < ε := by
        have hk : (0 : ℝ) ≤ k * (k + 1) := by positivity
        have : (k : ℝ) * (k + 1) * η = ε * ((k * (k + 1)) / (2 * (k * (k + 1) + 1))) := by
          simp only [η]; ring
        rw [this]
        have h2 : (k : ℝ) * (k + 1) / (2 * (k * (k + 1) + 1)) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        nlinarith


/-! ## Test towers -/

/-- Finitely many `δ`-conditions hold together. -/
theorem exists_delta_all {k : ℕ} {P : Fin k → ℝ → Prop}
    (h : ∀ j, ∃ δ > 0, ∀ t : ℝ, |t| < δ → P j t) : ∃ δ > 0, ∀ j (t : ℝ), |t| < δ → P j t := by
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, P j t := eventually_all.2 fun j => by
    obtain ⟨δ, hδ, h⟩ := h j
    exact Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun t ht => h t (by simpa [Real.dist_eq] using ht)⟩
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨δ, hδ, fun j t ht => h (by simpa [Real.dist_eq] using ht) j⟩

/-- A **test tower**: slot `j`, order `n`, parameter `s`. Each order is the `s`-derivative of
the previous one; all are admissible with a common radius and jointly continuous. -/
structure TestTower (ρ : RealReflection R) (B k : ℕ) where
  f : Fin k → ℕ → ℝ → (Fin d → ℝ) → ℝ
  good : ∀ j n s, GoodT ρ B (f j n s)
  cont : ∀ j n, Continuous (fun p : ℝ × (Fin d → ℝ) => f j n p.1 p.2)
  deriv : ∀ j n z s, HasDerivAt (fun s => f j n s z) (f j (n + 1) s z) s

variable (M) in
/-- The chart vector of the tower at orders `a` and parameter `s`. -/
noncomputable def towerVec {B k : ℕ} (T : TestTower ρ B k) (a : Fin k → ℕ) (s : ℝ) :
    KernelHilbert (cKernel M ρ) :=
  hvec (CMono.of (fun j => T.f j (a j) s) (GoodT.tests fun j => T.good j (a j) s))

omit [Fact (IsPSDKernel (cKernel M ρ))] in
/-- A jointly continuous test family, supported in a fixed cube, is uniformly continuous in the
parameter and bounded near `s₀`. -/
theorem TestTower.modulus {B k : ℕ} (T : TestTower ρ B k) (j : Fin k) (n : ℕ) (s₀ : ℝ) :
    (∀ ε > 0, ∃ δ > 0, ∀ z (t : ℝ), |t| < δ → |T.f j n (s₀ + t) z - T.f j n s₀ z| ≤ ε) ∧
      ∃ C, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ z, |T.f j n (s₀ + t) z| ≤ C := by
  set K : Set (ℝ × (Fin d → ℝ)) :=
    Icc (s₀ - 1) (s₀ + 1) ×ˢ (Set.pi Set.univ fun _ : Fin d => Set.Icc (-(B : ℝ)) B)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_cube (B : ℝ))
  have hc := T.cont j n
  have hin : ∀ z (t : ℝ), |t| ≤ 1 → T.f j n (s₀ + t) z ≠ 0 → ((s₀ + t, z) : ℝ × _) ∈ K := by
    intro z t ht hz
    refine ⟨⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩, ?_⟩
    exact mem_cube_of_abs_le ((T.good j n (s₀ + t)).supp z hz)
  constructor
  · intro ε hε
    obtain ⟨δ, hδ, hδε⟩ :=
      Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hc.continuousOn) ε hε
    refine ⟨min δ 1, lt_min hδ one_pos, fun z t ht => ?_⟩
    have ht1 : |t| ≤ 1 := (ht.trans_le (min_le_right _ _)).le
    by_cases hz : (∀ i, |z i| ≤ B)
    · have hz' : z ∈ Set.pi Set.univ fun _ : Fin d => Set.Icc (-(B : ℝ)) B :=
        mem_cube_of_abs_le hz
      have h1 : ((s₀ + t, z) : ℝ × _) ∈ K :=
        ⟨⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩, hz'⟩
      have h0 : ((s₀, z) : ℝ × _) ∈ K := ⟨⟨by linarith, by linarith⟩, hz'⟩
      have hd : dist ((s₀ + t, z) : ℝ × (Fin d → ℝ)) (s₀, z) < δ := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left, max_eq_left (abs_nonneg _)]
        exact ht.trans_le (min_le_left _ _)
      have := hδε _ h1 _ h0 hd
      rw [Real.dist_eq] at this
      exact this.le
    · push Not at hz
      obtain ⟨i, hi⟩ := hz
      have e1 : T.f j n (s₀ + t) z = 0 := by
        by_contra h; exact absurd ((T.good j n _).supp z h i) (not_le.2 hi)
      have e2 : T.f j n s₀ z = 0 := by
        by_contra h; exact absurd ((T.good j n _).supp z h i) (not_le.2 hi)
      rw [e1, e2, sub_zero, abs_zero]; exact hε.le
  · obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨|C|, abs_nonneg _, fun t ht z => ?_⟩
    by_cases hz : T.f j n (s₀ + t) z = 0
    · rw [hz, abs_zero]; exact abs_nonneg _
    · have := hC _ (hin z t ht hz)
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_abs_self _)

omit [Fact (IsPSDKernel (cKernel M ρ))] in
/-- Uniform convergence of the difference quotients of a tower. -/
theorem TestTower.diffQuot {B k : ℕ} (T : TestTower ρ B k) (j : Fin k) (n : ℕ) (s₀ : ℝ) :
    ∀ ε > 0, ∃ δ > 0, ∀ z (t : ℝ), t ≠ 0 → |t| < δ →
      |t⁻¹ * (T.f j n (s₀ + t) z - T.f j n s₀ z) + (-1 : ℝ) * T.f j (n + 1) s₀ z| ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := (T.modulus j (n + 1) s₀).1 ε hε
  refine ⟨δ, hδ, fun z t ht htδ => ?_⟩
  set φ : ℝ → ℝ := fun τ => T.f j n (s₀ + τ) z - τ * T.f j (n + 1) s₀ z
  have hder : ∀ τ, HasDerivAt φ (T.f j (n + 1) (s₀ + τ) z - 1 * T.f j (n + 1) s₀ z) τ := by
    intro τ
    have h1 : HasDerivAt (fun τ : ℝ => T.f j n (s₀ + τ) z) (T.f j (n + 1) (s₀ + τ) z) τ := by
      have := (T.deriv j n z (s₀ + τ)).comp τ ((hasDerivAt_id τ).const_add s₀)
      rw [mul_one] at this
      exact this
    exact h1.sub ((hasDerivAt_id τ).mul_const _)
  have hb : ∀ τ ∈ Metric.ball (0 : ℝ) δ,
      ‖T.f j (n + 1) (s₀ + τ) z - 1 * T.f j (n + 1) s₀ z‖ ≤ ε := by
    intro τ hτ
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hτ
    rw [Real.norm_eq_abs, one_mul]
    exact hmod z τ hτ
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun τ _ => (hder τ).hasDerivWithinAt) hb (convex_ball 0 δ) (Metric.mem_ball_self hδ)
    (show t ∈ Metric.ball (0 : ℝ) δ by rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs])
  simp only [φ, Real.norm_eq_abs, sub_zero, zero_mul, add_zero] at hmvt
  have ht0 : 0 < |t| := abs_pos.2 ht
  have e : t⁻¹ * (T.f j n (s₀ + t) z - T.f j n s₀ z) + (-1 : ℝ) * T.f j (n + 1) s₀ z =
      t⁻¹ * (T.f j n (s₀ + t) z - t * T.f j (n + 1) s₀ z - T.f j n s₀ z) := by
    field_simp
    ring
  rw [e, abs_mul, abs_inv]
  calc |t|⁻¹ * |T.f j n (s₀ + t) z - t * T.f j (n + 1) s₀ z - T.f j n s₀ z| ≤ |t|⁻¹ * (ε * |t|) :=
        mul_le_mul_of_nonneg_left hmvt (inv_nonneg.2 ht0.le)
    _ = ε := by field_simp

/-- **The derivative law for a tower** (Leibniz over the slots):
`d/ds towerVec T a = ∑_i towerVec T (a + e_i)`. -/
theorem hasDerivAt_towerVec (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) (F : ShiftFrame ρ) {B k : ℕ} (T : TestTower ρ B k)
    (a : Fin k → ℕ) (s₀ : ℝ) :
    HasDerivAt (towerVec M T a)
      (∑ i, towerVec M T (Function.update a i (a i + 1)) s₀) s₀ := by
  set fam : ℝ → Fin k → (Fin d → ℝ) → ℝ := fun t j => T.f j (a j) (s₀ + t)
  have hfam : ∀ t j, GoodT ρ B (fam t j) := fun t j => T.good j (a j) (s₀ + t)
  set g : Fin k → (Fin d → ℝ) → ℝ := fun j => (-1 : ℝ) • T.f j (a j + 1) s₀
  have hg : ∀ j, GoodT ρ B (g j) := fun j => (T.good j (a j + 1) s₀).smul (-1)
  choose Cj hCj0 hCj using fun j => (T.modulus j (a j) s₀).2
  have hCf : ∀ t : ℝ, |t| ≤ 1 → ∀ j z, |fam t j z| ≤ ∑ j, Cj j := fun t ht j z =>
    (hCj j t ht z).trans (single_le_sum (f := Cj) (fun j _ => hCj0 j) (mem_univ j))
  have hmodf : ∀ ε > 0, ∃ δ > 0, ∀ j z (t : ℝ), |t| < δ → |fam t j z - fam 0 j z| ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := exists_delta_all (P := fun j t => ∀ z, |fam t j z - fam 0 j z| ≤ ε)
      fun j => by
        obtain ⟨δ, hδ, h⟩ := (T.modulus j (a j) s₀).1 ε hε
        exact ⟨δ, hδ, fun t ht z => by simpa [fam] using h z t ht⟩
    exact ⟨δ, hδ, fun j z t ht => h j t ht z⟩
  have hmodq : ∀ ε > 0, ∃ δ > 0, ∀ j z (t : ℝ), t ≠ 0 → |t| < δ →
      |t⁻¹ * (fam t j z - fam 0 j z) + g j z| ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := exists_delta_all
      (P := fun j t => t ≠ 0 → ∀ z, |t⁻¹ * (fam t j z - fam 0 j z) + g j z| ≤ ε)
      fun j => by
        obtain ⟨δ, hδ, h⟩ := T.diffQuot j (a j) s₀ ε hε
        exact ⟨δ, hδ, fun t ht ht0 z => by simpa [fam, g] using h z t ht0 ht⟩
    exact ⟨δ, hδ, fun j z t ht0 ht => h j t ht ht0 z⟩
  have h0 := hasDerivAt_hvec_of_moduli hd hφ hM F hfam hg
    (Finset.sum_nonneg fun j _ => hCj0 j) hCf hmodf hmodq
  -- rewrite the derivative
  have hslot : ∀ i,
      hvec (K := cKernel M ρ) (CMono.of _ (GoodT.tests (GoodT.update (hfam 0) i (hg i)))) =
      -towerVec M T (Function.update a i (a i + 1)) s₀ := by
    intro i
    rw [hvec_update_smul hφ hM F (hfam 0) i (T.good i (a i + 1) s₀) (-1)]
    have e : Function.update (fam 0) i (T.f i (a i + 1) s₀) =
        fun j => T.f j (Function.update a i (a i + 1) j) s₀ := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]; simp [fam]
    rw [hvec_of_congr e _ (GoodT.tests fun j => T.good j (Function.update a i (a i + 1) j) s₀)]
    simp [towerVec]
  simp only [hslot, Finset.sum_neg_distrib, neg_neg] at h0
  have h1 := (show HasDerivAt _ _ (s₀ - s₀) by rw [sub_self]; exact h0).comp_sub_const s₀ s₀
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [towerVec, fam, add_sub_cancel]

/-- **Chart vectors of a tower are smooth.** -/
theorem contDiff_towerVec (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) (F : ShiftFrame ρ) {B k : ℕ} (T : TestTower ρ B k)
    (a : Fin k → ℕ) : ContDiff ℝ ∞ (towerVec M T a) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing a with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun s =>
      (hasDerivAt_towerVec hd hφ hM F T a s).continuousAt)
  | succ n ih =>
    have hderiv : deriv (towerVec M T a) =
        fun s => ∑ i, towerVec M T (Function.update a i (a i + 1)) s := by
      funext s; exact (hasDerivAt_towerVec hd hφ hM F T a s).deriv
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiff_succ_iff_deriv]
    refine ⟨fun s => (hasDerivAt_towerVec hd hφ hM F T a s).differentiableAt,
      fun h => absurd h (by simp), ?_⟩
    rw [hderiv]
    exact ContDiff.sum fun i _ => ih _

/-- Chart vectors of a tower are bounded on bounded parameter sets. -/
theorem exists_norm_towerVec_le (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) (F : ShiftFrame ρ) {B k : ℕ} (T : TestTower ρ B k)
    (a : Fin k → ℕ) (r : ℝ) : ∃ C, ∀ t, |t| < r → ‖towerVec M T a t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn
    (contDiff_towerVec hd hφ hM F T a).continuous.continuousOn
  exact ⟨C, fun t ht => hC t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩⟩

/-- **Strip data for the chart vectors of a tower** (M4c(b1) + (b2)): if the Gram kernel of
`s ↦ towerVec T 0 s` has the form `g(x + y)` on `(-r, r)²` (the rotation-invariance input), the
derivative data is `StripData C (r/4) (r/2)` for some `C`. -/
theorem stripData_towerVec (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) (F : ShiftFrame ρ) {B k : ℕ} (T : TestTower ρ B k)
    {r : ℝ} (hr : 0 < r) {g : ℝ → ℂ}
    (hG : ∀ x y : ℝ, |x| < r → |y| < r →
      @inner ℂ _ _ (towerVec M T 0 x) (towerVec M T 0 y) = g (x + y)) :
    ∃ C, WideStrip.StripData C (r / 4) (r / 2)
      (fun x n => iteratedDeriv n (towerVec M T 0) x) := by
  obtain ⟨C, hC⟩ := exists_norm_towerVec_le hd hφ hM F T 0 r
  exact ⟨C, WideStrip.stripData_of_gram (contDiff_towerVec hd hφ hM F T 0) hr hG hC⟩

end StatMech.Ising.Scaling.Transfer
