/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.PSeries
public import MathlibExt.Analysis.Fourier.RadialSchwartzInterpPrelim

/-!
# Functional-analytic reduction for CKMRV radial Fourier interpolation

This module establishes the dimension-general functional-analytic infrastructure for
Cohn–Kumar–Miller–Radchenko–Viazovska radial Fourier interpolation (`CKMRV n k₀`):

1. **Rapidly decreasing sequence algebra and polynomial-weight summability:**
   `RapidlyDecreasing` is closed under addition, subtraction, and scalar multiplication, and
   any rapidly decreasing sequence `c : Set.Ici k₀ → ℂ` satisfies
   `Summable (fun k => (k.1 : ℝ) ^ N * ‖c k‖)` for every `N : ℕ`.
2. **Schwartz-space series with polynomial seminorm growth (`schwartzSeries`):**
   Given `g : Set.Ici k₀ → 𝓢(E, ℂ)` whose Schwartz seminorms grow at most polynomially in `k`
   (`PolySeminormGrowth g`), and a rapidly decreasing coefficient sequence `c`, the series
   `∑' k, c k • g k` converges in the Schwartz topology (`hasSum_schwartzSeries`) to a Schwartz
   function `schwartzSeries g hg c hc : 𝓢(E, ℂ)`. It preserves radiality, commutes with
   `FourierTransform.fourierCLM`, and commutes with radial differentiation along `realIncl`.
3. **Fourier `±1` eigenfunction decomposition on `RadialSchwartz n`:**
   Because radial functions are even, `fourierCLM` is an involution on `RadialSchwartz n`,
   splitting every radial Schwartz function into `+1` and `-1` Fourier eigenfunctions
   `radialEvenPart f` and `radialOddPart f`.
4. **Abstract interpolation basis reduction (`EigenInterpBasis`):**
   Given `+1` and `-1` radial Schwartz interpolation bases `Bpos : EigenInterpBasis n k₀ 1` and
   `Bneg : EigenInterpBasis n k₀ (-1)` with polynomial Schwartz seminorm growth, the forward
   sampling map `forwardMap n k₀` is automatically **surjective**
   (`surjective_forwardMap_of_eigen_bases`), and for every `x : EuclideanSpace ℝ (Fin n)` the
   interpolation remainder `f ↦ f x - (reconstruct f) x` extends to a **continuous linear
   functional** `interpRemainderCLM Bpos Bneg x : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] ℂ`.
   Consequently, `CKMRV n k₀` reduces directly to showing that `interpRemainderCLM Bpos Bneg x`
   vanishes on every `f : RadialSchwartz n`.
-/

@[expose] public section

open Filter Topology
open scoped FourierTransform SchwartzMap

namespace MathlibExt.Analysis.Fourier.CKMRVInterpReduction

open MathlibExt.Analysis.Fourier.RadialSchwartzInterpPrelim

/-! ### Section 1: Rapidly decreasing sequences and polynomial-weight summability -/

section RapidlyDecreasing

variable {k₀ : ℕ}

/-- Linear combinations of rapidly decreasing sequences are rapidly decreasing. -/
theorem rapidlyDecreasing_add {a b : Set.Ici k₀ → ℂ}
    (ha : RapidlyDecreasing a) (hb : RapidlyDecreasing b) :
    RapidlyDecreasing (fun k => a k + b k) := by
  intro m
  have hsum : Tendsto (fun k : Set.Ici k₀ =>
      (k.1 : ℝ) ^ m * ‖a k‖ + (k.1 : ℝ) ^ m * ‖b k‖) atTop (𝓝 0) := by
    simpa using (ha m).add (hb m)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun k => by positivity) (Eventually.of_forall fun k => ?_)
  calc (k.1 : ℝ) ^ m * ‖a k + b k‖
      ≤ (k.1 : ℝ) ^ m * (‖a k‖ + ‖b k‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ = (k.1 : ℝ) ^ m * ‖a k‖ + (k.1 : ℝ) ^ m * ‖b k‖ := by ring

/-- Scalar multiples of rapidly decreasing sequences are rapidly decreasing. -/
theorem rapidlyDecreasing_smul (c : ℂ) {a : Set.Ici k₀ → ℂ} (ha : RapidlyDecreasing a) :
    RapidlyDecreasing (fun k => c * a k) := by
  intro m
  have h := (ha m).const_mul ‖c‖
  simp only [mul_zero] at h
  refine h.congr fun k => ?_
  rw [norm_mul]; ring

/-- Differences of rapidly decreasing sequences are rapidly decreasing. -/
theorem rapidlyDecreasing_sub {a b : Set.Ici k₀ → ℂ}
    (ha : RapidlyDecreasing a) (hb : RapidlyDecreasing b) :
    RapidlyDecreasing (fun k => a k - b k) := by
  simpa [sub_eq_add_neg] using rapidlyDecreasing_add ha (rapidlyDecreasing_smul (-1) hb)

/-- Every rapidly decreasing sequence is bounded under any polynomial weight. -/
theorem rapidlyDecreasing_exists_bound {a : Set.Ici k₀ → ℂ} (ha : RapidlyDecreasing a) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Set.Ici k₀, (k.1 : ℝ) ^ m * ‖a k‖ ≤ C := by
  have hev : ∀ᶠ k : Set.Ici k₀ in atTop, (k.1 : ℝ) ^ m * ‖a k‖ < 1 := by
    have h := (ha m).eventually (Iio_mem_nhds zero_lt_one)
    simpa using h
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  let s : Finset (Set.Ici k₀) :=
    (Finset.range (K.1 + 1)).preimage Subtype.val Subtype.val_injective.injOn
  have hKmem : K ∈ s := Finset.mem_preimage.mpr (Finset.mem_range.mpr (Nat.lt_succ_self _))
  let M : ℝ := s.sup' ⟨K, hKmem⟩ (fun k => (k.1 : ℝ) ^ m * ‖a k‖)
  refine ⟨max 1 M, le_trans zero_le_one (le_max_left _ _), fun k => ?_⟩
  by_cases hk : K ≤ k
  · exact le_trans (hK k hk).le (le_max_left _ _)
  · have hmem : k ∈ s :=
      Finset.mem_preimage.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_lt (not_le.mp hk)))
    exact le_trans (Finset.le_sup' (fun j : Set.Ici k₀ => (j.1 : ℝ) ^ m * ‖a j‖) hmem)
      (le_max_right _ _)

/-- A rapidly decreasing sequence multiplied by any polynomial power `(k : ℝ)^N` is summable. -/
theorem rapidlyDecreasing_summable_pow_mul {a : Set.Ici k₀ → ℂ}
    (ha : RapidlyDecreasing a) (N : ℕ) :
    Summable (fun k : Set.Ici k₀ => (k.1 : ℝ) ^ N * ‖a k‖) := by
  obtain ⟨C, hC, hbound⟩ := rapidlyDecreasing_exists_bound ha (N + 2)
  have hinv_nat : Summable (fun n : ℕ => C * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left C
  have hinv : Summable (fun k : Set.Ici k₀ => C * (1 / (k.1 : ℝ) ^ 2)) :=
    hinv_nat.comp_injective Subtype.val_injective
  let s0 : Finset (Set.Ici k₀) :=
    ({0} : Finset ℕ).preimage Subtype.val Subtype.val_injective.injOn
  have hzero_sum : Summable
      (fun k : Set.Ici k₀ => if k.1 = 0 then (k.1 : ℝ) ^ N * ‖a k‖ else 0) :=
    summable_of_ne_finset_zero (s := s0) fun k hk => by
      have hne : k.1 ≠ 0 := by simpa [s0] using hk
      simp [hne]
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hinv.add hzero_sum)
  by_cases hk0 : k.1 = 0
  · simp only [hk0, ↓reduceIte, Nat.cast_zero, zero_pow two_ne_zero, div_zero, mul_zero, zero_add,
      le_refl]
  · have hkpos : (0 : ℝ) < (k.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    have hle : (k.1 : ℝ) ^ N * ‖a k‖ ≤ C * (1 / (k.1 : ℝ) ^ 2) := by
      have h1 := hbound k
      have h2 : (k.1 : ℝ) ^ (N + 2) = (k.1 : ℝ) ^ N * (k.1 : ℝ) ^ 2 := by ring
      rw [h2, mul_assoc, mul_comm ((k.1 : ℝ) ^ 2) ‖a k‖, ← mul_assoc] at h1
      have hsq : (0 : ℝ) < (k.1 : ℝ) ^ 2 := by positivity
      calc (k.1 : ℝ) ^ N * ‖a k‖
          = ((k.1 : ℝ) ^ N * ‖a k‖ * (k.1 : ℝ) ^ 2) * (1 / (k.1 : ℝ) ^ 2) := by
            field_simp
        _ ≤ C * (1 / (k.1 : ℝ) ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
    simpa [hk0] using hle

/-- A rapidly decreasing sequence is absolutely summable. -/
theorem rapidlyDecreasing_summable_norm {a : Set.Ici k₀ → ℂ} (ha : RapidlyDecreasing a) :
    Summable (fun k : Set.Ici k₀ => ‖a k‖) := by
  simpa using rapidlyDecreasing_summable_pow_mul ha 0

end RapidlyDecreasing

/-! ### Section 2: Schwartz-space infinite series with polynomial seminorm growth -/

section SchwartzSeries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k₀ : ℕ}

/-- Helper: `iteratedFDeriv` norm of a complex scalar multiple of a Schwartz function. -/
private lemma norm_iteratedFDeriv_const_mul (c : ℂ) (g : 𝓢(E, ℂ)) (q : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ q (fun y : E => c * g y) x‖ = ‖c‖ * ‖iteratedFDeriv ℝ q g x‖ := by
  have h := iteratedFDeriv_const_smul_apply' (f := (g : E → ℂ)) (i := q) (x := x) (a := c)
    (g.smooth'.contDiffAt.of_le (mod_cast le_top))
  simpa only [smul_eq_mul, norm_smul] using congrArg norm h

/-- Helper: `tsum` of an indicator over a finite set equals the `Finset.sum`. -/
private lemma tsum_ite_mem_eq_sum {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    [TopologicalSpace M] (s : Finset α) (f : α → M) :
    (∑' k : α, if k ∈ s then f k else 0) = ∑ k ∈ s, f k := by
  rw [tsum_eq_sum (s := s) (fun k hk => by simp [hk])]
  exact Finset.sum_congr rfl fun k hk => by simp [hk]

/-- Real and complex Schwartz seminorms agree on `𝓢(E, ℂ)`. -/
theorem seminorm_real_eq_complex (p q : ℕ) (f : 𝓢(E, ℂ)) :
    SchwartzMap.seminorm ℝ p q f = SchwartzMap.seminorm ℂ p q f :=
  le_antisymm
    (f.seminorm_le_bound ℝ p q (apply_nonneg _ _) (f.le_seminorm ℂ p q))
    (f.seminorm_le_bound ℂ p q (apply_nonneg _ _) (f.le_seminorm ℝ p q))

/-- A family of Schwartz functions indexed by `k ≥ k₀` has polynomial seminorm growth if every
Schwartz seminorm `(p, q)` is bounded by `C * (k : ℝ)^N` for some `C ≥ 0` and `N : ℕ`. -/
def PolySeminormGrowth (g : Set.Ici k₀ → 𝓢(E, ℂ)) : Prop :=
  ∀ p q : ℕ, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
    ∀ k : Set.Ici k₀, SchwartzMap.seminorm ℝ p q (g k) ≤ C * (k.1 : ℝ) ^ N

/-- Summability of `‖c k‖ * seminorm p q (g k)` for rapidly decreasing `c` and polynomial
seminorm growth `g`. -/
theorem PolySeminormGrowth.summable_mul_seminorm {g : Set.Ici k₀ → 𝓢(E, ℂ)}
    (hg : PolySeminormGrowth g) {c : Set.Ici k₀ → ℂ} (hc : RapidlyDecreasing c) (p q : ℕ) :
    Summable (fun k : Set.Ici k₀ => ‖c k‖ * SchwartzMap.seminorm ℝ p q (g k)) := by
  obtain ⟨C, N, hC, hbound⟩ := hg p q
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (apply_nonneg _ _))
    (fun k => ?_) ((rapidlyDecreasing_summable_pow_mul hc N).mul_left C)
  calc ‖c k‖ * SchwartzMap.seminorm ℝ p q (g k)
      ≤ ‖c k‖ * (C * (k.1 : ℝ) ^ N) := mul_le_mul_of_nonneg_left (hbound k) (norm_nonneg _)
    _ = C * ((k.1 : ℝ) ^ N * ‖c k‖) := by ring

/-- The Schwartz function `x ↦ ∑' k, c k * g k x` associated to a polynomial-growth family `g`
and a rapidly decreasing coefficient sequence `c`. -/
noncomputable def schwartzSeries (g : Set.Ici k₀ → 𝓢(E, ℂ)) (hg : PolySeminormGrowth g)
    (c : Set.Ici k₀ → ℂ) (hc : RapidlyDecreasing c) : 𝓢(E, ℂ) where
  toFun x := ∑' k : Set.Ici k₀, c k * g k x
  smooth' := by
    refine contDiff_tsum (v := fun q k => ‖c k‖ * SchwartzMap.seminorm ℝ 0 q (g k))
      (fun k => contDiff_const.mul (g k).smooth')
      (fun q _ => hg.summable_mul_seminorm hc 0 q)
      (fun q k x _ => ?_)
    change ‖iteratedFDeriv ℝ q (fun y => c k * g k y) x‖ ≤ _
    rw [norm_iteratedFDeriv_const_mul]
    exact mul_le_mul_of_nonneg_left ((g k).norm_iteratedFDeriv_le_seminorm ℝ q x) (norm_nonneg _)
  decay' p q := by
    refine ⟨∑' k : Set.Ici k₀, ‖c k‖ * SchwartzMap.seminorm ℝ p q (g k), fun x => ?_⟩
    have hiter : iteratedFDeriv ℝ q (fun y : E => ∑' k : Set.Ici k₀, c k * g k y) x =
        ∑' k : Set.Ici k₀, iteratedFDeriv ℝ q (fun y : E => c k * g k y) x :=
      iteratedFDeriv_tsum_apply (N := (⊤ : ℕ∞))
        (v := fun m k => ‖c k‖ * SchwartzMap.seminorm ℝ 0 m (g k))
        (fun k => contDiff_const.mul (g k).smooth')
        (fun m _ => hg.summable_mul_seminorm hc 0 m)
        (fun m k y _ => by
          change ‖iteratedFDeriv ℝ m (fun z => c k * g k z) y‖ ≤ _
          rw [norm_iteratedFDeriv_const_mul]
          exact mul_le_mul_of_nonneg_left
            ((g k).norm_iteratedFDeriv_le_seminorm ℝ m y) (norm_nonneg _))
        le_top x
    rw [hiter]
    have hsum0 : Summable (fun k : Set.Ici k₀ =>
        ‖iteratedFDeriv ℝ q (fun y : E => c k * g k y) x‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        (hg.summable_mul_seminorm hc 0 q)
      rw [norm_iteratedFDeriv_const_mul]
      exact mul_le_mul_of_nonneg_left
        ((g k).norm_iteratedFDeriv_le_seminorm ℝ q x) (norm_nonneg _)
    calc ‖x‖ ^ p * ‖∑' k : Set.Ici k₀, iteratedFDeriv ℝ q (fun y : E => c k * g k y) x‖
        ≤ ‖x‖ ^ p * ∑' k : Set.Ici k₀, ‖iteratedFDeriv ℝ q (fun y : E => c k * g k y) x‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum0) (by positivity)
      _ = ∑' k : Set.Ici k₀, ‖x‖ ^ p * ‖iteratedFDeriv ℝ q (fun y : E => c k * g k y) x‖ :=
          (tsum_mul_left).symm
      _ ≤ ∑' k : Set.Ici k₀, ‖c k‖ * SchwartzMap.seminorm ℝ p q (g k) := by
          refine Summable.tsum_le_tsum (fun k => ?_) (hsum0.mul_left _)
            (hg.summable_mul_seminorm hc p q)
          rw [norm_iteratedFDeriv_const_mul]
          calc ‖x‖ ^ p * (‖c k‖ * ‖iteratedFDeriv ℝ q (g k) x‖)
              = ‖c k‖ * (‖x‖ ^ p * ‖iteratedFDeriv ℝ q (g k) x‖) := by ring
            _ ≤ ‖c k‖ * SchwartzMap.seminorm ℝ p q (g k) :=
              mul_le_mul_of_nonneg_left ((g k).le_seminorm ℝ p q x) (norm_nonneg _)

@[simp]
theorem schwartzSeries_apply (g : Set.Ici k₀ → 𝓢(E, ℂ)) (hg : PolySeminormGrowth g)
    (c : Set.Ici k₀ → ℂ) (hc : RapidlyDecreasing c) (x : E) :
    schwartzSeries g hg c hc x = ∑' k : Set.Ici k₀, c k * g k x :=
  rfl

/-- Termwise seminorm bound on `schwartzSeries`. -/
theorem seminorm_schwartzSeries_le (g : Set.Ici k₀ → 𝓢(E, ℂ)) (hg : PolySeminormGrowth g)
    (c : Set.Ici k₀ → ℂ) (hc : RapidlyDecreasing c) (p q : ℕ) :
    SchwartzMap.seminorm ℝ p q (schwartzSeries g hg c hc) ≤
      ∑' k : Set.Ici k₀, ‖c k‖ * SchwartzMap.seminorm ℝ p q (g k) := by
  refine SchwartzMap.seminorm_le_bound ℝ p q _
    (tsum_nonneg fun k => mul_nonneg (norm_nonneg _) (apply_nonneg _ _)) fun x => ?_
  have hiter : iteratedFDeriv ℝ q (schwartzSeries g hg c hc) x =
      ∑' k : Set.Ici k₀, iteratedFDeriv ℝ q (fun y : E => c k * g k y) x :=
    iteratedFDeriv_tsum_apply (N := (⊤ : ℕ∞))
      (v := fun m k => ‖c k‖ * SchwartzMap.seminorm ℝ 0 m (g k))
      (fun k => contDiff_const.mul (g k).smooth')
      (fun m _ => hg.summable_mul_seminorm hc 0 m)
      (fun m k y _ => by
        change ‖iteratedFDeriv ℝ m (fun z => c k * g k z) y‖ ≤ _
        rw [norm_iteratedFDeriv_const_mul]
        exact mul_le_mul_of_nonneg_left
          ((g k).norm_iteratedFDeriv_le_seminorm ℝ m y) (norm_nonneg _))
      le_top x
  rw [hiter]
  have hsum0 : Summable (fun k : Set.Ici k₀ =>
      ‖iteratedFDeriv ℝ q (fun y : E => c k * g k y) x‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (hg.summable_mul_seminorm hc 0 q)
    rw [norm_iteratedFDeriv_const_mul]
    exact mul_le_mul_of_nonneg_left ((g k).norm_iteratedFDeriv_le_seminorm ℝ q x) (norm_nonneg _)
  calc ‖x‖ ^ p * ‖∑' k : Set.Ici k₀, iteratedFDeriv ℝ q (fun y : E => c k * g k y) x‖
      ≤ ‖x‖ ^ p * ∑' k : Set.Ici k₀, ‖iteratedFDeriv ℝ q (fun y : E => c k * g k y) x‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum0) (by positivity)
    _ = ∑' k : Set.Ici k₀, ‖x‖ ^ p * ‖iteratedFDeriv ℝ q (fun y : E => c k * g k y) x‖ :=
        (tsum_mul_left).symm
    _ ≤ ∑' k : Set.Ici k₀, ‖c k‖ * SchwartzMap.seminorm ℝ p q (g k) := by
        refine Summable.tsum_le_tsum (fun k => ?_) (hsum0.mul_left _)
          (hg.summable_mul_seminorm hc p q)
        rw [norm_iteratedFDeriv_const_mul]
        calc ‖x‖ ^ p * (‖c k‖ * ‖iteratedFDeriv ℝ q (g k) x‖)
            = ‖c k‖ * (‖x‖ ^ p * ‖iteratedFDeriv ℝ q (g k) x‖) := by ring
          _ ≤ ‖c k‖ * SchwartzMap.seminorm ℝ p q (g k) :=
            mul_le_mul_of_nonneg_left ((g k).le_seminorm ℝ p q x) (norm_nonneg _)

/-- Convergence of `∑' k, c k • g k = schwartzSeries g hg c hc` in the Schwartz topology. -/
theorem hasSum_schwartzSeries (g : Set.Ici k₀ → 𝓢(E, ℂ)) (hg : PolySeminormGrowth g)
    (c : Set.Ici k₀ → ℂ) (hc : RapidlyDecreasing c) :
    HasSum (fun k : Set.Ici k₀ => c k • g k) (schwartzSeries g hg c hc) := by
  rw [HasSum, (schwartz_withSeminorms ℝ E ℂ).tendsto_nhds]
  intro ⟨p, q⟩ ε hε
  have hsum : Summable (fun k : Set.Ici k₀ => ‖c k‖ * SchwartzMap.seminorm ℝ p q (g k)) :=
    hg.summable_mul_seminorm hc p q
  set T := ∑' k : Set.Ici k₀, ‖c k‖ * SchwartzMap.seminorm ℝ p q (g k)
  have htend : Tendsto (fun s : Finset (Set.Ici k₀) =>
      T - ∑ k ∈ s, ‖c k‖ * SchwartzMap.seminorm ℝ p q (g k)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := T)).sub hsum.hasSum
    simpa [T] using h
  filter_upwards [htend.eventually (Iio_mem_nhds hε)] with s hs
  let tail : Set.Ici k₀ → ℂ := fun k => if k ∈ s then 0 else -c k
  have htail : RapidlyDecreasing tail := by
    intro m
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hc m)
      (Eventually.of_forall fun k => by positivity) (Eventually.of_forall fun k => ?_)
    by_cases hk : k ∈ s
    · simp only [tail, hk, ↓reduceIte, norm_zero, mul_zero]; positivity
    · simp [tail, hk]
  have heq : (∑ k ∈ s, c k • g k) - schwartzSeries g hg c hc = schwartzSeries g hg tail htail := by
    ext x
    simp only [sub_apply, sum_apply, smul_apply, smul_eq_mul, schwartzSeries_apply]
    have hxs : Summable (fun k : Set.Ici k₀ => c k * g k x) := by
      refine Summable.of_norm_bounded (hg.summable_mul_seminorm hc 0 0) fun k => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((g k).norm_le_seminorm ℝ x) (norm_nonneg _)
    have hfin : Summable (fun k : Set.Ici k₀ => if k ∈ s then c k * g k x else 0) :=
      summable_of_ne_finset_zero (s := s) fun k hk => by simp [hk]
    have htsum_eq : ∑' k : Set.Ici k₀, tail k * g k x =
        (∑' k : Set.Ici k₀, -(c k * g k x)) + ∑ k ∈ s, c k * g k x := by
      have h1 : ∀ k : Set.Ici k₀, tail k * g k x =
          -(c k * g k x) + (if k ∈ s then c k * g k x else 0) := by
        intro k; by_cases hk : k ∈ s <;> simp [tail, hk]
      simp_rw [h1]
      rw [Summable.tsum_add hxs.neg hfin, tsum_ite_mem_eq_sum]
    rw [htsum_eq, tsum_neg]; ring
  have hle : SchwartzMap.seminorm ℝ p q ((∑ k ∈ s, c k • g k) - schwartzSeries g hg c hc) ≤
      T - ∑ k ∈ s, ‖c k‖ * SchwartzMap.seminorm ℝ p q (g k) := by
    rw [heq]
    refine (seminorm_schwartzSeries_le g hg tail htail p q).trans ?_
    have h1 : ∀ k : Set.Ici k₀, ‖tail k‖ * SchwartzMap.seminorm ℝ p q (g k) =
        ‖c k‖ * SchwartzMap.seminorm ℝ p q (g k) -
          (if k ∈ s then ‖c k‖ * SchwartzMap.seminorm ℝ p q (g k) else 0) := by
      intro k; by_cases hk : k ∈ s <;> simp [tail, hk]
    simp_rw [h1]
    have hfin : Summable (fun k : Set.Ici k₀ =>
        if k ∈ s then ‖c k‖ * SchwartzMap.seminorm ℝ p q (g k) else 0) :=
      summable_of_ne_finset_zero (s := s) fun k hk => by simp [hk]
    rw [Summable.tsum_sub hsum hfin, tsum_ite_mem_eq_sum]
  exact lt_of_le_of_lt hle hs

/-- A Schwartz series of radial functions is radial. -/
theorem schwartzSeries_radial (g : Set.Ici k₀ → 𝓢(E, ℂ)) (hg : PolySeminormGrowth g)
    (hrad : ∀ k, Radial (g k)) (c : Set.Ici k₀ → ℂ) (hc : RapidlyDecreasing c) :
    Radial (schwartzSeries g hg c hc) := by
  intro x y hxy
  simp only [schwartzSeries_apply]
  congr 1
  ext k
  rw [hrad k x y hxy]

/-- A Schwartz series of Fourier `ε`-eigenfunctions is a Fourier `ε`-eigenfunction. -/
theorem fourierCLM_schwartzSeries_of_eigen {n : ℕ}
    (g : Set.Ici k₀ → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (hg : PolySeminormGrowth g)
    (ε : ℂ) (heig : ∀ k, FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (g k) =
      ε • g k)
    (c : Set.Ici k₀ → ℂ) (hc : RapidlyDecreasing c) :
    FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (schwartzSeries g hg c hc) =
      ε • schwartzSeries g hg c hc := by
  have h1 := (hasSum_schwartzSeries g hg c hc).map
    (FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)))
    (FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ))).continuous
  have h2 := (hasSum_schwartzSeries g hg c hc).const_smul ε
  change HasSum (fun k : Set.Ici k₀ =>
      FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (c k • g k)) _ at h1
  have hfun : (fun k : Set.Ici k₀ =>
      FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (c k • g k)) =
      (fun k : Set.Ici k₀ => ε • (c k • g k)) := by
    ext k x
    rw [map_smul, heig k, smul_comm]
  rw [hfun] at h1
  exact h1.unique h2

/-- Radial differentiation along `realIncl` commutes with `schwartzSeries`. -/
theorem deriv_comp_realIncl_schwartzSeries {n : ℕ} [NeZero n]
    (g : Set.Ici k₀ → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (hg : PolySeminormGrowth g)
    (c : Set.Ici k₀ → ℂ) (hc : RapidlyDecreasing c) (r : ℝ) :
    deriv ((schwartzSeries g hg c hc) ∘ realIncl) r =
      ∑' k : Set.Ici k₀, c k * deriv ((g k) ∘ realIncl) r := by
  have hcomp : ((schwartzSeries g hg c hc) ∘ realIncl) =
      fun s : ℝ => ∑' k : Set.Ici k₀, c k * g k (realIncl s) := rfl
  rw [hcomp]
  have hdiff : ∀ k : Set.Ici k₀, Differentiable ℝ (fun s : ℝ => c k * g k (realIncl s)) := fun k =>
    (differentiable_const _).mul
      (((g k).differentiable).comp (fun s => (hasDerivAt_realIncl s).differentiableAt))
  have hbound : ∀ k : Set.Ici k₀, ∀ s : ℝ,
      ‖deriv (fun t : ℝ => c k * g k (realIncl t)) s‖ ≤
        ‖c k‖ * SchwartzMap.seminorm ℝ 0 1 (g k) := by
    intro k s
    have hd : deriv (fun t : ℝ => c k * g k (realIncl t)) s =
        c k * deriv ((g k) ∘ realIncl) s :=
      deriv_const_mul (c k)
        (((g k).differentiableAt).comp s (hasDerivAt_realIncl s).differentiableAt)
    rw [hd, norm_mul, deriv_comp_realIncl]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖fderiv ℝ (g k) (realIncl s) (realIncl 1)‖
        ≤ ‖fderiv ℝ (g k) (realIncl s)‖ * ‖(realIncl 1 : EuclideanSpace ℝ (Fin n))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 1 (g k) (realIncl s)‖ := by
          rw [norm_realIncl, abs_one, mul_one, norm_iteratedFDeriv_one]
      _ ≤ SchwartzMap.seminorm ℝ 0 1 (g k) :=
          (g k).norm_iteratedFDeriv_le_seminorm ℝ 1 (realIncl s)
  have h0 : Summable (fun k : Set.Ici k₀ => c k * g k (realIncl r)) := by
    refine Summable.of_norm_bounded (hg.summable_mul_seminorm hc 0 0) fun k => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((g k).norm_le_seminorm ℝ (realIncl r)) (norm_nonneg _)
  rw [deriv_tsum_apply (hg.summable_mul_seminorm hc 0 1) hdiff hbound h0 r]
  congr 1
  ext k
  exact deriv_const_mul (c k)
    (((g k).differentiableAt).comp r (hasDerivAt_realIncl r).differentiableAt)

end SchwartzSeries

/-! ### Section 3: Fourier `±1` eigenfunction decomposition on `RadialSchwartz n` -/

section EigenDecomposition

variable {n : ℕ}

/-- On a radial Schwartz function, the Fourier transform is an involution: `𝓕 (𝓕 f) = f`. -/
theorem fourierCLM_fourierCLM_of_radial (f : RadialSchwartz n) :
    FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ))
      (FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) f.1) = f.1 := by
  ext x
  change (𝓕 (𝓕 f.1)) x = f.1 x
  have h1 : (𝓕 (𝓕 f.1)) x = (𝓕⁻ (𝓕 f.1)) (-x) := by
    rw [SchwartzMap.fourierInv_apply_eq]
    simp
  rw [h1, FourierTransform.fourierInv_fourier_eq]
  exact f.2 (-x) x (norm_neg x)

/-- The `+1` Fourier eigenfunction component `(f + f̂) / 2` of a radial Schwartz function. -/
noncomputable def radialEvenPart (f : RadialSchwartz n) : RadialSchwartz n :=
  ⟨(1 / 2 : ℂ) • (f.1 + FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) f.1),
    fun x y hxy => by
      simp only [smul_apply, add_apply, smul_eq_mul]
      rw [f.2 x y hxy, f.2.fourier x y hxy]⟩

/-- The `-1` Fourier eigenfunction component `(f - f̂) / 2` of a radial Schwartz function. -/
noncomputable def radialOddPart (f : RadialSchwartz n) : RadialSchwartz n :=
  ⟨(1 / 2 : ℂ) • (f.1 - FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) f.1),
    fun x y hxy => by
      simp only [smul_apply, sub_apply, smul_eq_mul]
      rw [f.2 x y hxy, f.2.fourier x y hxy]⟩

/-- `radialEvenPart f` is a `+1` Fourier eigenfunction. -/
theorem fourier_radialEvenPart (f : RadialSchwartz n) :
    FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (radialEvenPart f).1 =
      (radialEvenPart f).1 := by
  simp only [radialEvenPart, map_smul, map_add, fourierCLM_fourierCLM_of_radial, add_comm]

/-- `radialOddPart f` is a `-1` Fourier eigenfunction. -/
theorem fourier_radialOddPart (f : RadialSchwartz n) :
    FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (radialOddPart f).1 =
      -(radialOddPart f).1 := by
  simp only [radialOddPart, map_smul, map_sub, fourierCLM_fourierCLM_of_radial]
  ext x
  simp only [smul_apply, sub_apply, neg_apply, smul_eq_mul]
  ring

/-- Decomposition `f = f₊ + f₋` into `+1` and `-1` Fourier eigenfunctions. -/
theorem radialEvenPart_add_radialOddPart (f : RadialSchwartz n) :
    (radialEvenPart f).1 + (radialOddPart f).1 = f.1 := by
  ext x
  simp only [radialEvenPart, radialOddPart, add_apply, sub_apply, smul_apply, smul_eq_mul]
  ring

end EigenDecomposition

/-! ### Section 4: Abstract interpolation basis and reduction of `CKMRV n k₀` -/

section EigenInterpBasis

/-- A radial Schwartz Fourier `ε`-eigenfunction interpolation basis at radii `√(2k)` (`k ≥ k₀`),
with polynomial growth of all Schwartz seminorms. -/
structure EigenInterpBasis (n k₀ : ℕ) [NeZero n] (ε : ℂ) where
  /-- Value basis functions `a_k` satisfying `a_k(√(2m) e₁) = δ_{km}`, `a_k'(√(2m)) = 0`. -/
  a : Set.Ici k₀ → RadialSchwartz n
  /-- Derivative basis functions `b_k` satisfying `b_k(√(2m) e₁) = 0`, `b_k'(√(2m)) = δ_{km}`. -/
  b : Set.Ici k₀ → RadialSchwartz n
  /-- Each `a_k` is a Fourier `ε`-eigenfunction. -/
  fourier_a : ∀ k, FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (a k).1 =
    ε • (a k).1
  /-- Each `b_k` is a Fourier `ε`-eigenfunction. -/
  fourier_b : ∀ k, FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (b k).1 =
    ε • (b k).1
  /-- Value interpolation property of `a_k`. -/
  a_eval : ∀ k m : Set.Ici k₀,
    (a k).1 (realIncl (Real.sqrt (2 * (m.1 : ℝ)))) = if k = m then 1 else 0
  /-- Derivative vanishing of `a_k`. -/
  a_deriv : ∀ k m : Set.Ici k₀,
    deriv ((a k).1 ∘ realIncl) (Real.sqrt (2 * (m.1 : ℝ))) = 0
  /-- Value vanishing of `b_k`. -/
  b_eval : ∀ k m : Set.Ici k₀,
    (b k).1 (realIncl (Real.sqrt (2 * (m.1 : ℝ)))) = 0
  /-- Derivative interpolation property of `b_k`. -/
  b_deriv : ∀ k m : Set.Ici k₀,
    deriv ((b k).1 ∘ realIncl) (Real.sqrt (2 * (m.1 : ℝ))) = if k = m then 1 else 0
  /-- Polynomial Schwartz seminorm growth of `a_k`. -/
  poly_a : PolySeminormGrowth (fun k => (a k).1)
  /-- Polynomial Schwartz seminorm growth of `b_k`. -/
  poly_b : PolySeminormGrowth (fun k => (b k).1)

namespace EigenInterpBasis

variable {n k₀ : ℕ} [NeZero n] {ε : ℂ}

/-- Reconstruct a radial Schwartz `ε`-eigenfunction from rapidly decreasing values `u` and
radial derivatives `v`. -/
noncomputable def reconstruct (B : EigenInterpBasis n k₀ ε)
    (u v : Set.Ici k₀ → ℂ) (hu : RapidlyDecreasing u) (hv : RapidlyDecreasing v) :
    RadialSchwartz n :=
  ⟨schwartzSeries (fun k => (B.a k).1) B.poly_a u hu +
      schwartzSeries (fun k => (B.b k).1) B.poly_b v hv,
    fun x y hxy => by
      simp only [add_apply]
      rw [schwartzSeries_radial _ B.poly_a (fun k => (B.a k).2) u hu x y hxy,
        schwartzSeries_radial _ B.poly_b (fun k => (B.b k).2) v hv x y hxy]⟩

theorem reconstruct_apply (B : EigenInterpBasis n k₀ ε)
    (u v : Set.Ici k₀ → ℂ) (hu : RapidlyDecreasing u) (hv : RapidlyDecreasing v)
    (x : EuclideanSpace ℝ (Fin n)) :
    (B.reconstruct u v hu hv).1 x =
      (∑' k : Set.Ici k₀, u k * (B.a k).1 x) + ∑' k : Set.Ici k₀, v k * (B.b k).1 x :=
  rfl

/-- `B.reconstruct u v` is a Fourier `ε`-eigenfunction. -/
theorem fourier_reconstruct (B : EigenInterpBasis n k₀ ε)
    (u v : Set.Ici k₀ → ℂ) (hu : RapidlyDecreasing u) (hv : RapidlyDecreasing v) :
    FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (B.reconstruct u v hu hv).1 =
      ε • (B.reconstruct u v hu hv).1 := by
  simp only [reconstruct, map_add, smul_add]
  rw [fourierCLM_schwartzSeries_of_eigen _ B.poly_a ε B.fourier_a u hu,
    fourierCLM_schwartzSeries_of_eigen _ B.poly_b ε B.fourier_b v hv]

/-- `B.reconstruct u v` attains the prescribed values `u m` at `√(2m) e₁`. -/
theorem reconstruct_eval (B : EigenInterpBasis n k₀ ε)
    (u v : Set.Ici k₀ → ℂ) (hu : RapidlyDecreasing u) (hv : RapidlyDecreasing v)
    (m : Set.Ici k₀) :
    (B.reconstruct u v hu hv).1 (realIncl (Real.sqrt (2 * (m.1 : ℝ)))) = u m := by
  rw [reconstruct_apply]
  have ha : (∑' k : Set.Ici k₀, u k * (B.a k).1 (realIncl (Real.sqrt (2 * (m.1 : ℝ))))) = u m := by
    simp_rw [B.a_eval _ m, mul_ite, mul_one, mul_zero, tsum_ite_eq]
  have hb : (∑' k : Set.Ici k₀, v k * (B.b k).1 (realIncl (Real.sqrt (2 * (m.1 : ℝ))))) = 0 := by
    simp_rw [B.b_eval _ m, mul_zero, tsum_zero]
  rw [ha, hb, add_zero]

/-- `B.reconstruct u v` attains the prescribed radial derivatives `v m` at `√(2m)`. -/
theorem reconstruct_deriv (B : EigenInterpBasis n k₀ ε)
    (u v : Set.Ici k₀ → ℂ) (hu : RapidlyDecreasing u) (hv : RapidlyDecreasing v)
    (m : Set.Ici k₀) :
    deriv ((B.reconstruct u v hu hv).1 ∘ realIncl) (Real.sqrt (2 * (m.1 : ℝ))) = v m := by
  let S₁ := schwartzSeries (fun k => (B.a k).1) B.poly_a u hu
  let S₂ := schwartzSeries (fun k => (B.b k).1) B.poly_b v hv
  have hcomp : ((B.reconstruct u v hu hv).1 ∘ realIncl) = (S₁ ∘ realIncl) + (S₂ ∘ realIncl) := rfl
  rw [hcomp, deriv_add
    (S₁.differentiableAt.comp _ (hasDerivAt_realIncl _).differentiableAt)
    (S₂.differentiableAt.comp _ (hasDerivAt_realIncl _).differentiableAt)]
  rw [deriv_comp_realIncl_schwartzSeries _ B.poly_a u hu,
    deriv_comp_realIncl_schwartzSeries _ B.poly_b v hv]
  have ha : (∑' k : Set.Ici k₀, u k * deriv ((B.a k).1 ∘ realIncl) (Real.sqrt (2 * (m.1 : ℝ)))) =
      0 := by
    simp_rw [B.a_deriv _ m, mul_zero, tsum_zero]
  have hb : (∑' k : Set.Ici k₀, v k * deriv ((B.b k).1 ∘ realIncl) (Real.sqrt (2 * (m.1 : ℝ)))) =
      v m := by
    simp_rw [B.b_deriv _ m, mul_ite, mul_one, mul_zero, tsum_ite_eq]
  rw [ha, hb, zero_add]

end EigenInterpBasis

variable {n k₀ : ℕ} [NeZero n]

/-- Reconstruct a radial Schwartz function from arbitrary rapidly decreasing sample data using
`+1` and `-1` Fourier eigenfunction interpolation bases. -/
noncomputable def reconstructFromSamples
    (Bpos : EigenInterpBasis n k₀ 1) (Bneg : EigenInterpBasis n k₀ (-1))
    (s : RapidSampleData k₀) : RadialSchwartz n :=
  let uPos : Set.Ici k₀ → ℂ := fun k => (1 / 2 : ℂ) * (s.1 (k, 0) + s.1 (k, 1))
  let vPos : Set.Ici k₀ → ℂ := fun k => (1 / 2 : ℂ) * (s.1 (k, 2) + s.1 (k, 3))
  let uNeg : Set.Ici k₀ → ℂ := fun k => (1 / 2 : ℂ) * (s.1 (k, 0) - s.1 (k, 1))
  let vNeg : Set.Ici k₀ → ℂ := fun k => (1 / 2 : ℂ) * (s.1 (k, 2) - s.1 (k, 3))
  have huPos : RapidlyDecreasing uPos :=
    rapidlyDecreasing_smul _ (rapidlyDecreasing_add (s.2 0) (s.2 1))
  have hvPos : RapidlyDecreasing vPos :=
    rapidlyDecreasing_smul _ (rapidlyDecreasing_add (s.2 2) (s.2 3))
  have huNeg : RapidlyDecreasing uNeg :=
    rapidlyDecreasing_smul _ (rapidlyDecreasing_sub (s.2 0) (s.2 1))
  have hvNeg : RapidlyDecreasing vNeg :=
    rapidlyDecreasing_smul _ (rapidlyDecreasing_sub (s.2 2) (s.2 3))
  let fPos := Bpos.reconstruct uPos vPos huPos hvPos
  let fNeg := Bneg.reconstruct uNeg vNeg huNeg hvNeg
  ⟨fPos.1 + fNeg.1, fun x y hxy => by
    simp only [add_apply]
    rw [fPos.2 x y hxy, fNeg.2 x y hxy]⟩

/-- **Right inverse property:** `forwardMap n k₀ (reconstructFromSamples Bpos Bneg s) = s`. -/
theorem forwardMap_reconstructFromSamples
    (Bpos : EigenInterpBasis n k₀ 1) (Bneg : EigenInterpBasis n k₀ (-1))
    (s : RapidSampleData k₀) :
    forwardMap n k₀ (reconstructFromSamples Bpos Bneg s) = s := by
  ext ⟨m, j⟩
  let uPos : Set.Ici k₀ → ℂ := fun k => (1 / 2 : ℂ) * (s.1 (k, 0) + s.1 (k, 1))
  let vPos : Set.Ici k₀ → ℂ := fun k => (1 / 2 : ℂ) * (s.1 (k, 2) + s.1 (k, 3))
  let uNeg : Set.Ici k₀ → ℂ := fun k => (1 / 2 : ℂ) * (s.1 (k, 0) - s.1 (k, 1))
  let vNeg : Set.Ici k₀ → ℂ := fun k => (1 / 2 : ℂ) * (s.1 (k, 2) - s.1 (k, 3))
  have huPos : RapidlyDecreasing uPos :=
    rapidlyDecreasing_smul _ (rapidlyDecreasing_add (s.2 0) (s.2 1))
  have hvPos : RapidlyDecreasing vPos :=
    rapidlyDecreasing_smul _ (rapidlyDecreasing_add (s.2 2) (s.2 3))
  have huNeg : RapidlyDecreasing uNeg :=
    rapidlyDecreasing_smul _ (rapidlyDecreasing_sub (s.2 0) (s.2 1))
  have hvNeg : RapidlyDecreasing vNeg :=
    rapidlyDecreasing_smul _ (rapidlyDecreasing_sub (s.2 2) (s.2 3))
  let fPos := Bpos.reconstruct uPos vPos huPos hvPos
  let fNeg := Bneg.reconstruct uNeg vNeg huNeg hvNeg
  have hfhat : FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ))
      (reconstructFromSamples Bpos Bneg s).1 = fPos.1 - fNeg.1 := by
    change FourierTransform.fourierCLM ℂ _ (fPos.1 + fNeg.1) = fPos.1 - fNeg.1
    rw [map_add, Bpos.fourier_reconstruct, Bneg.fourier_reconstruct, one_smul, neg_one_smul,
      sub_eq_add_neg]
  have hdPos : DifferentiableAt ℝ (fPos.1 ∘ realIncl) (Real.sqrt (2 * (m.1 : ℝ))) :=
    fPos.1.differentiableAt.comp _ (hasDerivAt_realIncl _).differentiableAt
  have hdNeg : DifferentiableAt ℝ (fNeg.1 ∘ realIncl) (Real.sqrt (2 * (m.1 : ℝ))) :=
    fNeg.1.differentiableAt.comp _ (hasDerivAt_realIncl _).differentiableAt
  simp only [forwardMap_apply_coe, coeffs, Function.uncurry_apply_pair]
  fin_cases j
  · change fPos.1 (realIncl (Real.sqrt (2 * (m.1 : ℝ)))) +
        fNeg.1 (realIncl (Real.sqrt (2 * (m.1 : ℝ)))) = s.1 (m, 0)
    rw [Bpos.reconstruct_eval, Bneg.reconstruct_eval]
    simp only [uPos, uNeg]; ring
  · rw [hfhat]
    change fPos.1 (realIncl (Real.sqrt (2 * (m.1 : ℝ)))) -
        fNeg.1 (realIncl (Real.sqrt (2 * (m.1 : ℝ)))) = s.1 (m, 1)
    rw [Bpos.reconstruct_eval, Bneg.reconstruct_eval]
    simp only [uPos, uNeg]; ring
  · change deriv ((fPos.1 ∘ realIncl) + (fNeg.1 ∘ realIncl)) (Real.sqrt (2 * (m.1 : ℝ))) =
        s.1 (m, 2)
    rw [deriv_add hdPos hdNeg, Bpos.reconstruct_deriv, Bneg.reconstruct_deriv]
    simp only [vPos, vNeg]; ring
  · rw [hfhat]
    change deriv ((fPos.1 ∘ realIncl) - (fNeg.1 ∘ realIncl)) (Real.sqrt (2 * (m.1 : ℝ))) =
        s.1 (m, 3)
    rw [deriv_sub hdPos hdNeg, Bpos.reconstruct_deriv, Bneg.reconstruct_deriv]
    simp only [vPos, vNeg]; ring

/-- **Surjectivity of the CKMRV forward map** from `+1` and `-1` eigenfunction bases. -/
theorem surjective_forwardMap_of_eigen_bases
    (Bpos : EigenInterpBasis n k₀ 1) (Bneg : EigenInterpBasis n k₀ (-1)) :
    Function.Surjective (forwardMap n k₀) :=
  fun s => ⟨reconstructFromSamples Bpos Bneg s, forwardMap_reconstructFromSamples Bpos Bneg s⟩

/-- **CKMRV reduction to pointwise reproduction:** given `+1` and `-1` eigenfunction bases,
if every radial Schwartz function `f` agrees pointwise with its reconstructed series, then
`CKMRV n k₀` holds. -/
theorem ckmrv_of_eigen_bases_and_reproduction
    (Bpos : EigenInterpBasis n k₀ 1) (Bneg : EigenInterpBasis n k₀ (-1))
    (hrep : ∀ (f : RadialSchwartz n) (x : EuclideanSpace ℝ (Fin n)),
      f.1 x = (reconstructFromSamples Bpos Bneg (forwardMap n k₀ f)).1 x) :
    CKMRV n k₀ := by
  rw [ckmrv_iff_bijective_forwardMap]
  refine ⟨fun f g hfg => ?_, surjective_forwardMap_of_eigen_bases Bpos Bneg⟩
  apply Subtype.ext
  ext x
  rw [hrep f x, hrep g x, hfg]

/-! ### Section 5: Continuity of the interpolation remainder functional -/

/-- Uniform seminorm bound on the sample values `f(√(2k) e₁)` in terms of a single Schwartz
seminorm `(2m, 0)`. -/
theorem norm_eval_realIncl_sqrt_le (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (m : ℕ) (k : Set.Ici k₀) :
    (2 * (k.1 : ℝ)) ^ m * ‖f (realIncl (Real.sqrt (2 * (k.1 : ℝ))))‖ ≤
      SchwartzMap.seminorm ℝ (2 * m) 0 f := by
  have h := f.le_seminorm ℝ (2 * m) 0 (realIncl (Real.sqrt (2 * (k.1 : ℝ))))
  rwa [norm_iteratedFDeriv_zero, norm_realIncl_sqrt_pow] at h

/-- Uniform seminorm bound on the radial derivatives `deriv (f ∘ realIncl) (√(2k))` in terms of
a single Schwartz seminorm `(2m, 1)`. -/
theorem norm_deriv_realIncl_sqrt_le (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (m : ℕ) (k : Set.Ici k₀) :
    (2 * (k.1 : ℝ)) ^ m * ‖deriv (f ∘ realIncl) (Real.sqrt (2 * (k.1 : ℝ)))‖ ≤
      SchwartzMap.seminorm ℝ (2 * m) 1 f := by
  have h := f.le_seminorm ℝ (2 * m) 1 (realIncl (Real.sqrt (2 * (k.1 : ℝ))))
  rw [norm_iteratedFDeriv_one, norm_realIncl_sqrt_pow] at h
  have hle : ‖deriv (f ∘ realIncl) (Real.sqrt (2 * (k.1 : ℝ)))‖ ≤
      ‖fderiv ℝ f (realIncl (Real.sqrt (2 * (k.1 : ℝ))))‖ := by
    rw [deriv_comp_realIncl]
    refine ((fderiv ℝ f _).le_opNorm _).trans ?_
    rw [norm_realIncl, abs_one, mul_one]
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans h

/-- Continuous linear functional `f ↦ ∑' k, eval_k(f) * w k` on `𝓢(ℝⁿ, ℂ)` for a polynomially
growing weight sequence `w : Set.Ici k₀ → ℂ`, where `eval_k` is evaluation at `√(2k) e₁`
(`isDeriv = false`) or radial derivative at `√(2k)` (`isDeriv = true`). -/
noncomputable def sampleSeriesCLM (w : Set.Ici k₀ → ℂ)
    (hw : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ k : Set.Ici k₀, ‖w k‖ ≤ C * (k.1 : ℝ) ^ N)
    (isDeriv : Bool) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] ℂ := by
  let evalF : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) → Set.Ici k₀ → ℂ := fun f k =>
    if isDeriv then deriv (f ∘ realIncl) (Real.sqrt (2 * (k.1 : ℝ)))
    else f (realIncl (Real.sqrt (2 * (k.1 : ℝ))))
  have heval_add : ∀ f g k, evalF (f + g) k = evalF f k + evalF g k := by
    intro f g k
    cases isDeriv
    · rfl
    · simp only [evalF, ↓reduceIte]
      exact deriv_add
        (f.differentiableAt.comp _ (hasDerivAt_realIncl _).differentiableAt)
        (g.differentiableAt.comp _ (hasDerivAt_realIncl _).differentiableAt)
  have heval_smul : ∀ (c : ℂ) f k, evalF (c • f) k = c * evalF f k := by
    intro c f k
    cases isDeriv
    · rfl
    · simp only [evalF, ↓reduceIte]
      exact deriv_const_mul c
        (f.differentiableAt.comp _ (hasDerivAt_realIncl _).differentiableAt)
  have hsumm : ∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      Summable (fun k : Set.Ici k₀ => evalF f k * w k) := by
    intro f
    obtain ⟨C, N, hC, hwb⟩ := hw
    have hr : RapidlyDecreasing (evalF f) := by
      cases isDeriv
      · exact rapidlyDecreasing_apply f
      · exact rapidlyDecreasing_deriv f
    refine Summable.of_norm_bounded
      ((rapidlyDecreasing_summable_pow_mul hr N).mul_left C) fun k => ?_
    rw [norm_mul]
    calc ‖evalF f k‖ * ‖w k‖
        ≤ ‖evalF f k‖ * (C * (k.1 : ℝ) ^ N) := mul_le_mul_of_nonneg_left (hwb k) (norm_nonneg _)
      _ = C * ((k.1 : ℝ) ^ N * ‖evalF f k‖) := by ring
  refine SchwartzMap.mkCLMtoNormedSpace (𝕜 := ℂ) (σ := RingHom.id ℂ)
    (fun f => ∑' k : Set.Ici k₀, evalF f k * w k)
    (fun f g => by
      simp_rw [heval_add, add_mul]
      exact Summable.tsum_add (hsumm f) (hsumm g))
    (fun c f => by
      simp_rw [heval_smul, mul_assoc, RingHom.id_apply, smul_eq_mul]
      exact tsum_mul_left)
    ?_
  obtain ⟨C, N, hC, hwb⟩ := hw
  let q : ℕ := if isDeriv then 1 else 0
  let s : Finset (ℕ × ℕ) := {(0, q), (2 * (N + 2), q)}
  have hinv : Summable (fun k : Set.Ici k₀ => (1 : ℝ) / (k.1 : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Subtype.val_injective
  let K : ℝ := C * (1 + ∑' k : Set.Ici k₀, (1 : ℝ) / (k.1 : ℝ) ^ 2)
  refine ⟨s, K, mul_nonneg hC (add_nonneg zero_le_one (tsum_nonneg fun _ => by positivity)),
    fun f => ?_⟩
  have hle_sup0 : SchwartzMap.seminorm ℂ 0 q f ≤
      s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ) f := by
    have hmem : (0, q) ∈ s := by simp [s]
    exact Seminorm.le_def.mp
      (Finset.le_sup (f := schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ) hmem) f
  have hle_supN : SchwartzMap.seminorm ℂ (2 * (N + 2)) q f ≤
      s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ) f := by
    have hmem : (2 * (N + 2), q) ∈ s := by simp [s]
    exact Seminorm.le_def.mp
      (Finset.le_sup (f := schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ) hmem) f
  set M := s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ) f
  have hM0 : 0 ≤ M := apply_nonneg _ _
  have hpt : ∀ k : Set.Ici k₀,
      ‖evalF f k * w k‖ ≤
        (if k.1 = 0 then C * M else C * M * (1 / (k.1 : ℝ) ^ 2)) := by
    intro k
    rw [norm_mul]
    by_cases hk0 : k.1 = 0
    · simp only [hk0, ↓reduceIte]
      have hw0 : ‖w k‖ ≤ C := by
        have h1 := hwb k
        rw [hk0, Nat.cast_zero] at h1
        cases N with
        | zero => simpa using h1
        | succ m =>
          simp only [zero_pow (Nat.succ_ne_zero m), mul_zero] at h1
          exact le_trans h1 hC
      have he0 : ‖evalF f k‖ ≤ M := by
        have h1 : ‖evalF f k‖ ≤ SchwartzMap.seminorm ℝ 0 q f := by
          cases isDeriv
          · simpa [evalF, q] using norm_eval_realIncl_sqrt_le f 0 k
          · simpa [evalF, q] using norm_deriv_realIncl_sqrt_le f 0 k
        rw [seminorm_real_eq_complex] at h1
        exact h1.trans hle_sup0
      calc ‖evalF f k‖ * ‖w k‖ ≤ M * C := mul_le_mul he0 hw0 (norm_nonneg _) hM0
        _ = C * M := mul_comm M C
    · simp only [hk0, ↓reduceIte]
      have hkpos : (0 : ℝ) < (k.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have heN : (2 * (k.1 : ℝ)) ^ (N + 2) * ‖evalF f k‖ ≤ M := by
        have h1 : (2 * (k.1 : ℝ)) ^ (N + 2) * ‖evalF f k‖ ≤
            SchwartzMap.seminorm ℝ (2 * (N + 2)) q f := by
          cases isDeriv
          · simpa [evalF, q] using norm_eval_realIncl_sqrt_le f (N + 2) k
          · simpa [evalF, q] using norm_deriv_realIncl_sqrt_le f (N + 2) k
        rw [seminorm_real_eq_complex] at h1
        exact h1.trans hle_supN
      have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (N + 2) := one_le_pow₀ (by norm_num)
      have hkN : (k.1 : ℝ) ^ (N + 2) * ‖evalF f k‖ ≤ M := by
        calc (k.1 : ℝ) ^ (N + 2) * ‖evalF f k‖
            ≤ (2 : ℝ) ^ (N + 2) * ((k.1 : ℝ) ^ (N + 2) * ‖evalF f k‖) :=
              le_mul_of_one_le_left (by positivity) h2pow
          _ = (2 * (k.1 : ℝ)) ^ (N + 2) * ‖evalF f k‖ := by rw [mul_pow]; ring
          _ ≤ M := heN
      have hdiv : (k.1 : ℝ) ^ N * ‖evalF f k‖ ≤ M * (1 / (k.1 : ℝ) ^ 2) := by
        have hsq : (0 : ℝ) < (k.1 : ℝ) ^ 2 := by positivity
        calc (k.1 : ℝ) ^ N * ‖evalF f k‖
            = ((k.1 : ℝ) ^ (N + 2) * ‖evalF f k‖) * (1 / (k.1 : ℝ) ^ 2) := by
              rw [pow_add]; field_simp
          _ ≤ M * (1 / (k.1 : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hkN (by positivity)
      calc ‖evalF f k‖ * ‖w k‖
          ≤ ‖evalF f k‖ * (C * (k.1 : ℝ) ^ N) := mul_le_mul_of_nonneg_left (hwb k) (norm_nonneg _)
        _ = C * ((k.1 : ℝ) ^ N * ‖evalF f k‖) := by ring
        _ ≤ C * (M * (1 / (k.1 : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hdiv hC
        _ = C * M * (1 / (k.1 : ℝ) ^ 2) := by ring
  let s0 : Finset (Set.Ici k₀) :=
    ({0} : Finset ℕ).preimage Subtype.val Subtype.val_injective.injOn
  have hzero_sum : Summable (fun k : Set.Ici k₀ => if k.1 = 0 then C * M else (0 : ℝ)) :=
    summable_of_ne_finset_zero (s := s0) fun k hk => by
      have hne : k.1 ≠ 0 := by simpa [s0] using hk
      simp [hne]
  have hsum_maj : Summable (fun k : Set.Ici k₀ =>
      (if k.1 = 0 then C * M else (0 : ℝ)) + C * M * (1 / (k.1 : ℝ) ^ 2)) :=
    hzero_sum.add (hinv.mul_left (C * M))
  have hnorm_sum : Summable (fun k : Set.Ici k₀ => ‖evalF f k * w k‖) :=
    (hsumm f).norm
  calc ‖∑' k : Set.Ici k₀, evalF f k * w k‖
      ≤ ∑' k : Set.Ici k₀, ‖evalF f k * w k‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : Set.Ici k₀,
          ((if k.1 = 0 then C * M else (0 : ℝ)) + C * M * (1 / (k.1 : ℝ) ^ 2)) := by
        refine Summable.tsum_le_tsum (fun k => ?_) hnorm_sum hsum_maj
        refine (hpt k).trans ?_
        by_cases hk0 : k.1 = 0
        · simp [hk0]
        · simp [hk0]
    _ = (∑' k : Set.Ici k₀, if k.1 = 0 then C * M else (0 : ℝ)) +
          C * M * ∑' k : Set.Ici k₀, (1 : ℝ) / (k.1 : ℝ) ^ 2 := by
        rw [Summable.tsum_add hzero_sum (hinv.mul_left (C * M)), tsum_mul_left]
    _ ≤ C * M + C * M * ∑' k : Set.Ici k₀, (1 : ℝ) / (k.1 : ℝ) ^ 2 := by
        gcongr
        by_cases h0 : k₀ = 0
        · let z : Set.Ici k₀ := ⟨0, Nat.le_of_eq h0⟩
          have heq : (fun k : Set.Ici k₀ => if k.1 = 0 then C * M else (0 : ℝ)) =
              fun k => if k = z then C * M else 0 := by
            ext k; by_cases hk : k = z
            · simp [hk, z]
            · have hne : k.1 ≠ 0 := fun h => hk (Subtype.ext h)
              simp [hk, hne]
          rw [heq, tsum_ite_eq]
        · have hzero : ∀ k : Set.Ici k₀, (if k.1 = 0 then C * M else (0 : ℝ)) = 0 := by
            intro k
            have hne : k.1 ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero h0) k.2)
            simp [hne]
          simp_rw [hzero, tsum_zero]
          positivity
    _ = K * M := by simp only [K]; ring

theorem sampleSeriesCLM_apply (w : Set.Ici k₀ → ℂ)
    (hw : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ k : Set.Ici k₀, ‖w k‖ ≤ C * (k.1 : ℝ) ^ N)
    (isDeriv : Bool) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    sampleSeriesCLM (n := n) w hw isDeriv f =
      ∑' k : Set.Ici k₀,
        (if isDeriv then deriv (f ∘ realIncl) (Real.sqrt (2 * (k.1 : ℝ)))
          else f (realIncl (Real.sqrt (2 * (k.1 : ℝ))))) * w k :=
  rfl

/-- For any fixed `x ∈ ℝⁿ`, the interpolation remainder
`f ↦ f x - (reconstructFromSamples Bpos Bneg (forwardMap f)) x` extends to a continuous linear
functional `𝓢(ℝⁿ, ℂ) →L[ℂ] ℂ`. -/
noncomputable def interpRemainderCLM
    (Bpos : EigenInterpBasis n k₀ 1) (Bneg : EigenInterpBasis n k₀ (-1))
    (x : EuclideanSpace ℝ (Fin n)) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] ℂ := by
  have hpoly_pt : ∀ (g : Set.Ici k₀ → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
      PolySeminormGrowth g →
      ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ k : Set.Ici k₀, ‖g k x‖ ≤ C * (k.1 : ℝ) ^ N := by
    intro g hg
    obtain ⟨C, N, hC, hb⟩ := hg 0 0
    exact ⟨C, N, hC, fun k => ((g k).norm_le_seminorm ℝ x).trans (hb k)⟩
  let evalAtX : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] ℂ :=
    SchwartzMap.mkCLMtoNormedSpace (𝕜 := ℂ) (σ := RingHom.id ℂ)
      (fun f => f x) (fun _ _ => rfl) (fun _ _ => rfl)
      ⟨{(0, 0)}, 1, zero_le_one, fun f => by
        rw [one_mul, Finset.sup_singleton]
        exact f.norm_le_seminorm ℂ x⟩
  let F := FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ))
  let L_aPos := sampleSeriesCLM (n := n) (fun k => (Bpos.a k).1 x) (hpoly_pt _ Bpos.poly_a) false
  let L_bPos := sampleSeriesCLM (n := n) (fun k => (Bpos.b k).1 x) (hpoly_pt _ Bpos.poly_b) true
  let L_aNeg := sampleSeriesCLM (n := n) (fun k => (Bneg.a k).1 x) (hpoly_pt _ Bneg.poly_a) false
  let L_bNeg := sampleSeriesCLM (n := n) (fun k => (Bneg.b k).1 x) (hpoly_pt _ Bneg.poly_b) true
  let I := ContinuousLinearMap.id ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ))
  exact evalAtX -
    ((1 / 2 : ℂ) • (L_aPos.comp (I + F) + L_bPos.comp (I + F)) +
      (1 / 2 : ℂ) • (L_aNeg.comp (I - F) + L_bNeg.comp (I - F)))

/-- `interpRemainderCLM Bpos Bneg x f` equals `f x - (reconstructFromSamples ... f) x`. -/
theorem interpRemainderCLM_apply
    (Bpos : EigenInterpBasis n k₀ 1) (Bneg : EigenInterpBasis n k₀ (-1))
    (x : EuclideanSpace ℝ (Fin n)) (f : RadialSchwartz n) :
    interpRemainderCLM Bpos Bneg x f.1 =
      f.1 x - (reconstructFromSamples Bpos Bneg (forwardMap n k₀ f)).1 x := by
  have hsum_add : ∀ (w : Set.Ici k₀ → ℂ)
      (hw : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ k : Set.Ici k₀, ‖w k‖ ≤ C * (k.1 : ℝ) ^ N)
      (isD : Bool) (c : ℂ) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
      c * sampleSeriesCLM (n := n) w hw isD g =
        ∑' k : Set.Ici k₀,
          (c * (if isD then deriv (g ∘ realIncl) (Real.sqrt (2 * (k.1 : ℝ)))
            else g (realIncl (Real.sqrt (2 * (k.1 : ℝ)))))) * w k := by
    intro w hw isD c g
    rw [sampleSeriesCLM_apply, ← tsum_mul_left]
    congr 1; ext k; ring
  have hadd_deriv : ∀ r : ℝ,
      deriv ((f.1 + FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) f.1) ∘
          realIncl) r =
        deriv (f.1 ∘ realIncl) r +
          deriv ((FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) f.1) ∘
            realIncl) r := fun r =>
    deriv_add
      (f.1.differentiableAt.comp r (hasDerivAt_realIncl r).differentiableAt)
      ((FourierTransform.fourierCLM ℂ _ f.1).differentiableAt.comp r
        (hasDerivAt_realIncl r).differentiableAt)
  have hsub_deriv : ∀ r : ℝ,
      deriv ((f.1 - FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) f.1) ∘
          realIncl) r =
        deriv (f.1 ∘ realIncl) r -
          deriv ((FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) f.1) ∘
            realIncl) r := fun r =>
    deriv_sub
      (f.1.differentiableAt.comp r (hasDerivAt_realIncl r).differentiableAt)
      ((FourierTransform.fourierCLM ℂ _ f.1).differentiableAt.comp r
        (hasDerivAt_realIncl r).differentiableAt)
  unfold interpRemainderCLM
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  change f.1 x - ((1 / 2 : ℂ) * (_ + _) + (1 / 2 : ℂ) * (_ + _)) = _
  rw [mul_add, mul_add, hsum_add, hsum_add, hsum_add, hsum_add]
  simp only [Bool.false_eq_true, ↓reduceIte, add_apply, sub_apply, hadd_deriv, hsub_deriv]
  rfl

/-- **CKMRV reduction to continuous-functional vanishing:** if `interpRemainderCLM Bpos Bneg x`
vanishes on every radial Schwartz function `f`, then `CKMRV n k₀` holds. -/
theorem ckmrv_of_eigen_bases_and_remainder_zero
    (Bpos : EigenInterpBasis n k₀ 1) (Bneg : EigenInterpBasis n k₀ (-1))
    (hzero : ∀ (x : EuclideanSpace ℝ (Fin n)) (f : RadialSchwartz n),
      interpRemainderCLM Bpos Bneg x f.1 = 0) :
    CKMRV n k₀ := by
  refine ckmrv_of_eigen_bases_and_reproduction Bpos Bneg fun f x => ?_
  have h := hzero x f
  rw [interpRemainderCLM_apply] at h
  exact sub_eq_zero.mp h

end EigenInterpBasis

end MathlibExt.Analysis.Fourier.CKMRVInterpReduction
