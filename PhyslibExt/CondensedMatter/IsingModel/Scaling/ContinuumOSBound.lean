/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSShift

/-!
# Translation-Uniform Bounds on the OS Space of the Continuum Ising Field

Rung M2b of the operator model for `ShiftOrbitTests.eq_one_of_tests`: the `bounded` input of the
reflection-positive semigroup (`osSemigroup`). Every orbit of the time shift is bounded, uniformly
in the time.

* `IsMomentLimit.abs_le`: a mixed moment of `k` fields is bounded by single-field moments,
  `|M_k(g)| ≤ 1 + k + ∑_i M_{2k}(g_i, …, g_i)` (crude AM-GM at every lattice scale, passed to the
  limit).
* `IsMomentLimit.slot_translate`: the single-field moments are invariant under real translations.
* `abs_cKernel_shift_le`: the reflection kernel of two monomials translated by arbitrary `v, v'`
  is bounded by a constant `cBound` of the untranslated monomials.
* `timeShift_bounded`: `‖T_t x‖ ≤ C x` for every `t ≥ 0` (and `tanShift_bounded` likewise).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Transfer

open Finset MeasureTheory Filter Topology UniformSpace
open StatMech.Lattice StatMech.ConfigSpace StatMech.Ising StatMech.Ising.Triviality
open StatMech.Ising.Criticality StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.ReflectionSemigroup
open scoped ComplexConjugate NNReal

variable {d : ℕ}

/-! ## Mixed moments from single-field moments -/

lemma abs_pow_le_one_add_pow_two_mul (x : ℝ) (k : ℕ) : |x| ^ k ≤ 1 + x ^ (2 * k) := by
  have hw : 0 ≤ |x| ^ k := pow_nonneg (abs_nonneg _) _
  have h2 : (|x| ^ k) ^ 2 = x ^ (2 * k) := by
    rw [← pow_mul, mul_comm, pow_mul, pow_mul, sq_abs]
  nlinarith [sq_nonneg (|x| ^ k - 1)]

/-- Pointwise: `|∏_i X_i| ≤ 1 + ∑_i (1 + X_i^{2k})`. -/
lemma abs_prod_le_sum {k : ℕ} (X : Fin k → ℝ) :
    |∏ i, X i| ≤ 1 + ∑ i, (1 + X i ^ (2 * k)) := by
  rw [Finset.abs_prod]
  refine (prod_le_one_add_sum_pow (fun i => |X i|) fun _ => abs_nonneg _).trans ?_
  gcongr with i
  exact abs_pow_le_one_add_pow_two_mul _ _

/-- **Mixed moments are bounded by single-field moments**, in the limit. -/
theorem IsMomentLimit.abs_le {φ : ℕ → ℕ}
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} (hM : IsMomentLimit d φ M)
    {k : ℕ} (A : Fin k → ℕ) (g : Fin k → (Fin d → ℝ) → ℝ) (hA : ∀ i, 1 ≤ A i)
    (hg : ∀ i, Continuous (g i)) :
    |M k A g| ≤ 1 + k + ∑ i, M (2 * k) (fun _ => A i) (fun _ => g i) := by
  have h0 := (hM k A g hg hA).abs
  have hs : Tendsto (fun m => 1 + (k : ℝ) + ∑ i, ∫ ω, ∏ _j : Fin (2 * k),
      latticeField d (A i) (φ m) (g i) ω ∂(critFree d)) atTop
      (𝓝 (1 + k + ∑ i, M (2 * k) (fun _ => A i) (fun _ => g i))) :=
    tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ =>
      hM (2 * k) (fun _ => A i) (fun _ => g i) (fun _ => hg i) (fun _ => hA i))
  refine le_of_tendsto_of_tendsto' h0 hs fun m => ?_
  set X : Fin k → ConfigSpace (Site d) → ℝ := fun i ω => latticeField d (A i) (φ m) (g i) ω
  have hX : ∀ i, Continuous (X i) := fun i => continuous_latticeField _ _ _
  have hint : ∀ i, Integrable (fun ω => X i ω ^ (2 * k)) (critFree d) := fun i =>
    integrable_of_continuous ((hX i).pow _)
  calc |∫ ω, ∏ i, X i ω ∂(critFree d)|
      ≤ ∫ ω, |∏ i, X i ω| ∂(critFree d) := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (1 + ∑ i, (1 + X i ω ^ (2 * k))) ∂(critFree d) := by
        refine integral_mono (integrable_of_continuous
          (continuous_finsetProd _ fun i _ => hX i).abs)
          (integrable_of_continuous (continuous_const.add (continuous_finsetSum _ fun i _ =>
            continuous_const.add ((hX i).pow _)))) fun ω => abs_prod_le_sum _
    _ = 1 + k + ∑ i, ∫ ω, X i ω ^ (2 * k) ∂(critFree d) := by
        have e : (fun ω => 1 + ∑ i, (1 + X i ω ^ (2 * k))) =
            fun ω => (1 + k : ℝ) + ∑ i, X i ω ^ (2 * k) := by
          funext ω
          rw [Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          ring
        rw [e, integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => hint i),
          integral_finsetSum _ fun i _ => hint i, integral_const]
        simp
    _ = 1 + k + ∑ i, ∫ ω, ∏ _j : Fin (2 * k), X i ω ∂(critFree d) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Single-field moments are translation invariant.** -/
theorem IsMomentLimit.slot_translate (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} (hM : IsMomentLimit d φ M)
    (m : ℕ) {B B' : ℕ} (hB : 1 ≤ B) (hB' : 1 ≤ B') {h : (Fin d → ℝ) → ℝ} (hc : Continuous h)
    (hs : SupportedIn (B : ℝ) h) (y : Fin d → ℝ) (hs' : SupportedIn (B' : ℝ) (fun z => h (z - y))) :
    M m (fun _ => B') (fun _ z => h (z - y)) = M m (fun _ => B) (fun _ => h) :=
  hM.translate_box hd hφ (fun _ => B) (fun _ => B') (fun _ => hB) (fun _ => hB') (fun _ => h)
    (fun _ => hc) (fun _ => hs) y (fun _ => hs')

/-! ## The kernel of translated monomials -/

variable {R : SiteReflection d} {ρ : RealReflection R}

/-- The translation-uniform bound of the reflection kernel of two monomials. -/
noncomputable def cBound (M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ)
    (a b : CMono ρ) : ℝ :=
  1 + (a.k + b.k : ℕ) + ∑ i, M (2 * (a.k + b.k))
    (fun _ => Fin.append (fun _ : Fin a.k => a.box) (fun _ : Fin b.k => b.box) i)
    (fun _ => Fin.append (fun i => a.f i ∘ ρ.τ) b.f i)

/-- **The reflection kernel of two translated monomials is bounded uniformly in the
translations.** -/
theorem abs_cKernel_shift_le (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} (hM : IsMomentLimit d φ M)
    (F : ShiftFrame ρ) (a b : CMono ρ) {v v' : Fin d → ℝ}
    (hv : ∀ z, 0 ≤ ρ.L z → 0 ≤ ρ.L (z + v)) (hv' : ∀ z, 0 ≤ ρ.L z → 0 ≤ ρ.L (z + v')) :
    |cKernel M ρ (CMono.shift v hv a) (CMono.shift v' hv' b)| ≤ cBound M a b := by
  set a' := CMono.shift v hv a
  set b' := CMono.shift v' hv' b
  set AL : Fin (a.k + b.k) → ℕ :=
    Fin.append (fun _ : Fin a'.k => a'.box) (fun _ : Fin b'.k => b'.box)
  set TL : Fin (a.k + b.k) → (Fin d → ℝ) → ℝ :=
    Fin.append (fun i z => a.f i (ρ.τ z - v)) (fun i z => b.f i (z - v'))
  set A0 : Fin (a.k + b.k) → ℕ := Fin.append (fun _ : Fin a.k => a.box) (fun _ : Fin b.k => b.box)
  set H : Fin (a.k + b.k) → (Fin d → ℝ) → ℝ := Fin.append (fun i => a.f i ∘ ρ.τ) b.f
  have slot : ∀ i, M (2 * (a.k + b.k)) (fun _ => AL i) (fun _ => TL i) =
      M (2 * (a.k + b.k)) (fun _ => A0 i) (fun _ => H i) := by
    intro i
    obtain ⟨y, hy⟩ : ∃ y, TL i = fun z => H i (z - y) := by
      refine Fin.addCases (fun i => ⟨ρ.τ v, ?_⟩) (fun i => ⟨v', ?_⟩) i
      · funext z
        simp only [TL, H, Fin.append_left, Function.comp_apply]
        rw [F.τsub, F.τinv]
      · funext z
        simp only [TL, H, Fin.append_right]
    have hsL : SupportedIn (AL i : ℝ) (TL i) := cfg_supp F.τbox a' b' i
    rw [hy] at hsL ⊢
    exact hM.slot_translate hd hφ _ (cfg_one a b i) (cfg_one a' b' i) (cfg_cont a b i)
      (cfg_supp F.τbox a b i) y hsL
  change |M (a.k + b.k) AL TL| ≤ _
  refine (hM.abs_le AL TL (cfg_one a' b') (cfg_cont a' b')).trans (le_of_eq ?_)
  unfold cBound
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun i _ => slot i

/-! ## Bounded orbits -/

namespace KernelSpace

variable {ι : Type*} {K : ι → ι → ℝ}

lemma norm_form_le (C : ι → ι → ℝ) (hC : ∀ a b, |K a b| ≤ C a b) (x y : ι →₀ ℂ) :
    ‖form K x y‖ ≤ ∑ a ∈ x.support, ∑ b ∈ y.support, ‖x a‖ * ‖y b‖ * C a b := by
  unfold form Finsupp.sum
  refine norm_sum_le_of_le _ fun a _ => norm_sum_le_of_le _ fun b _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hC a b) (by positivity)

end KernelSpace

open KernelSpace

variable (F : ShiftFrame ρ) (M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ)
  [Fact (IsPSDKernel (cKernel M ρ))]

/-- The orbit bound: `‖x‖_C = 1 + ∑_{a,b} |x_a| |x_b| C(a, b)`. -/
noncomputable def orbitBound (x : KernelSpace (cKernel M ρ)) : ℝ :=
  1 + ∑ a ∈ x.coeff.support, ∑ b ∈ x.coeff.support, ‖x.coeff a‖ * ‖x.coeff b‖ * cBound M a b

lemma norm_le_of_sq_le {w B : ℝ} (h : w ^ 2 ≤ B) : w ≤ 1 + B := by
  nlinarith [sq_nonneg (w - 1)]

/-- **Every orbit of the time shift is bounded**, uniformly in the time (rung M2b). -/
theorem timeShift_bounded (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) (x : KernelSpace (cKernel M ρ)) (t : ℝ≥0) :
    ‖timeShift F M t x‖ ≤ orbitBound M x := by
  refine norm_le_of_sq_le ?_
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), timeShift, inner_reindex_reindex]
  exact (Complex.re_le_norm _).trans (norm_form_le _ (fun a b =>
    abs_cKernel_shift_le hd hφ hM F a b _ _) _ _)

/-- Every orbit of the tangential shift is bounded (it is in fact isometric). -/
theorem tanShift_bounded (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) (x : KernelSpace (cKernel M ρ)) (y : ℝ) :
    ‖tanShift F M y x‖ ≤ orbitBound M x := by
  refine norm_le_of_sq_le ?_
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), tanShift, inner_reindex_reindex]
  exact (Complex.re_le_norm _).trans (norm_form_le _ (fun a b =>
    abs_cKernel_shift_le hd hφ hM F a b _ _) _ _)

end StatMech.Ising.Scaling.Transfer
