/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Cohn–Elkies linear programming upper bound and lattice packing lower bound

This module proves two fundamental general-dimension theorems for unit-sphere packings in
`ℝᵈ` (`d ≥ 1`):

1. **Cohn–Elkies linear programming upper bound** (`optimalPackingDensity_le_of_cohnElkies`,
   Cohn–Elkies, Ann. of Math. 157 (2003), Theorem 3.1): if `f : 𝓢(ℝᵈ, ℝ)` satisfies
   `f(0) = f̂(0) = 1`, `f(x) ≤ 0` for `‖x‖ ≥ r` (`r > 0`), and `f̂(ξ) ∈ [0, ∞)` everywhere, then
   every unit-sphere packing `X ⊆ ℝᵈ` (not necessarily periodic) has upper density at most
   `(r / 2)ᵈ · vol(B₁(0))`, and hence `optimalPackingDensity d ≤ (r / 2)ᵈ · vol(B₁(0))`.
   The proof avoids periodization and Poisson summation entirely by expanding the nonnegative
   integral `∫ f̂(ξ) ‖∑_{x ∈ X ∩ B_R} e^{-2πi⟨(r/2)x, ξ⟩} - c ∫_{B_R} e^{-2πi⟨(r/2)y, ξ⟩} dy‖² dξ`.

2. **General lattice packing lower bound** (`optimalPackingDensity_ge_of_lattice`): if
   `b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))` spans a lattice whose nonzero vectors all
   have Euclidean norm at least `2`, then the lattice is a unit-sphere packing of density at least
   `vol(B₁(0)) / |det b|`.

The packing definitions (`E`, `IsPacking`, `coveredFraction`, `density`, `optimalPackingDensity`)
match `WantedExt.Geometry.KeplerConjectureWanted` verbatim so `WantedExt` modules connect by `rfl`.
-/

@[expose] public section

open Complex Real Filter Topology MeasureTheory Metric Set
open scoped ENNReal FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace MathlibExt.Geometry.CohnElkiesBound

/-- `d`-dimensional real Euclidean space `ℝᵈ`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A set `X ⊆ ℝᵈ` is a unit-sphere packing if the open unit balls centred at distinct points
of `X` are pairwise disjoint. -/
def IsPacking {d : ℕ} (X : Set (E d)) : Prop :=
  X.Pairwise (fun x y => Disjoint (Metric.ball x 1) (Metric.ball y 1))

/-- The fraction of the open ball `B_R(0)` covered by the open unit balls centred at `X`. -/
def coveredFraction {d : ℕ} (X : Set (E d)) (R : ℝ) : ℝ :=
  (volume ((⋃ x ∈ X, Metric.ball x 1) ∩ Metric.ball (0 : E d) R)).toReal /
    (volume (Metric.ball (0 : E d) R)).toReal

/-- Upper density of a unit-sphere packing `X ⊆ ℝᵈ` as `R → ∞`. -/
def density {d : ℕ} (X : Set (E d)) : ℝ :=
  Filter.limsup (coveredFraction X) Filter.atTop

/-- Optimal sphere-packing density `Δ(d)` in `ℝᵈ`: supremum of `density X` over all packings `X`. -/
def optimalPackingDensity (d : ℕ) : ℝ :=
  sSup {δ : ℝ | ∃ X : Set (E d), IsPacking X ∧ density X = δ}

/-- A real Schwartz test function for the Cohn–Elkies linear programming bound at radius `r`:
`f(0) = f̂(0) = 1`, `f(x) ≤ 0` for `‖x‖ ≥ r`, and `f̂(ξ)` is real and nonnegative everywhere. -/
def IsCohnElkiesTestFunction {d : ℕ} (r : ℝ) (f : 𝓢(E d, ℝ)) : Prop :=
  f 0 = 1 ∧ 𝓕 (fun x => (f x : ℂ)) 0 = 1 ∧ (∀ x, r ≤ ‖x‖ → f x ≤ 0) ∧
    ∀ ξ, (𝓕 (fun x => (f x : ℂ)) ξ).im = 0 ∧ 0 ≤ (𝓕 (fun x => (f x : ℂ)) ξ).re

/-! ### Section 1: Basic packing geometry and finite-ball counting bounds -/

section PackingBasics

variable {d : ℕ}

/-- Distinct centres in a unit-sphere packing are separated by Euclidean distance at least `2`. -/
theorem two_le_norm_sub_of_isPacking {X : Set (E d)} (hX : IsPacking X)
    {x y : E d} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) : (2 : ℝ) ≤ ‖x - y‖ := by
  by_contra hlt
  push Not at hlt
  let m : E d := (2 : ℝ)⁻¹ • (x + y)
  have hmx : m ∈ Metric.ball x 1 := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : m - x = (2 : ℝ)⁻¹ • (y - x) := by
      simp only [m]
      module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), norm_sub_rev]
    linarith
  have hmy : m ∈ Metric.ball y 1 := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : m - y = (2 : ℝ)⁻¹ • (x - y) := by
      simp only [m]
      module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    linarith
  exact Set.disjoint_left.mp (hX hx hy hxy) hmx hmy

/-- Conversely, centres separated by distance at least `2` form a unit-sphere packing. -/
theorem isPacking_of_two_le_norm_sub {X : Set (E d)}
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (2 : ℝ) ≤ ‖x - y‖) : IsPacking X := by
  intro x hx y hy hxy
  rw [Set.disjoint_left]
  intro z hzx hzy
  rw [Metric.mem_ball, dist_eq_norm] at hzx hzy
  have h2 := hsep x hx y hy hxy
  have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (x - z) (z - y)
  rw [norm_sub_rev x z] at htri
  linarith

/-- Volume of an open ball of positive radius `R > 0` scales as `Rᵈ` times the unit ball volume. -/
theorem volume_ball_toReal_eq_pow_mul {x : E d} {R : ℝ} (hR : 0 < R) :
    (volume (Metric.ball x R)).toReal = R ^ d * (volume (Metric.ball (0 : E d) 1)).toReal := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsub : Subsingleton (E 0) := inferInstance
    have h1 : Metric.ball x R = Set.univ :=
      Set.eq_univ_of_forall fun y => by
        rw [Metric.mem_ball, Subsingleton.elim y x, dist_self]; exact hR
    have h2 : Metric.ball (0 : E 0) 1 = Set.univ :=
      Set.eq_univ_of_forall fun y => by
        rw [Metric.mem_ball, Subsingleton.elim y 0, dist_self]; norm_num
    simp [h1, h2]
  · have : Nontrivial (E d) := by
      refine ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, ?_⟩
      intro h
      have := congrArg (fun v : E d => v ⟨0, hd⟩) h
      simp at this
    have hfin : Module.finrank ℝ (E d) = d := finrank_euclideanSpace_fin
    have hvR := InnerProductSpace.volume_ball x R
    have hv1 := InnerProductSpace.volume_ball (0 : E d) 1
    rw [hfin] at hvR hv1
    rw [hvR, hv1, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le]

/-- Unit ball volume in `ℝᵈ` is strictly positive. -/
theorem volume_unitBall_toReal_pos (d : ℕ) :
    0 < (volume (Metric.ball (0 : E d) 1)).toReal :=
  ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume (0 : E d) one_pos))
    measure_ball_ne_top

/-- Volume of the unit ball in even dimension `2k` equals `πᵏ / k!`. -/
theorem volume_unitBall_toReal_even (k : ℕ) (hk : 0 < k) :
    (volume (Metric.ball (0 : E (2 * k)) 1)).toReal = Real.pi ^ k / (k.factorial : ℝ) := by
  have hd : 0 < 2 * k := by omega
  have : Nontrivial (E (2 * k)) := by
    refine ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, ?_⟩
    intro h
    have := congrArg (fun v : E (2 * k) => v ⟨0, hd⟩) h
    simp at this
  have hfin : Module.finrank ℝ (E (2 * k)) = 2 * k := finrank_euclideanSpace_fin
  rw [InnerProductSpace.volume_ball_of_dim_even hfin (0 : E (2 * k)) 1,
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]

/-- Covered fraction is always nonnegative. -/
theorem coveredFraction_nonneg (X : Set (E d)) (R : ℝ) : 0 ≤ coveredFraction X R :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Covered fraction never exceeds `1`. -/
theorem coveredFraction_le_one (X : Set (E d)) (R : ℝ) : coveredFraction X R ≤ 1 := by
  unfold coveredFraction
  rcases le_or_gt R 0 with hR | hR
  · simp [Metric.ball_eq_empty.mpr hR]
  · have hpos : 0 < (volume (Metric.ball (0 : E d) R)).toReal :=
      ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume _ hR)) measure_ball_ne_top
    rw [div_le_one hpos]
    exact ENNReal.toReal_mono measure_ball_ne_top (measure_mono Set.inter_subset_right)

/-- `coveredFraction X` is bounded above by `1` at `atTop`. -/
theorem isBoundedUnder_coveredFraction (X : Set (E d)) :
    IsBoundedUnder (· ≤ ·) atTop (coveredFraction X) :=
  ⟨1, eventually_map.mpr (Eventually.of_forall fun R => coveredFraction_le_one X R)⟩

/-- `coveredFraction X` is bounded below by `0` (hence cobounded) at `atTop`. -/
theorem isCoboundedUnder_coveredFraction (X : Set (E d)) :
    IsCoboundedUnder (· ≤ ·) atTop (coveredFraction X) :=
  isCoboundedUnder_le_of_le atTop (coveredFraction_nonneg X)

/-- Every packing has density at most `1`. -/
theorem density_le_one (X : Set (E d)) : density X ≤ 1 :=
  limsup_le_of_le (isCoboundedUnder_coveredFraction X)
    (Eventually.of_forall fun R => coveredFraction_le_one X R)

/-- Every packing has nonnegative density. -/
theorem density_nonneg (X : Set (E d)) : 0 ≤ density X :=
  le_limsup_of_le (isBoundedUnder_coveredFraction X) fun _ hb => by
    obtain ⟨R, hR⟩ := hb.exists
    exact (coveredFraction_nonneg X R).trans hR

/-- The set of achievable packing densities is bounded above by `1`. -/
theorem bddAbove_packingDensities (d : ℕ) :
    BddAbove {δ : ℝ | ∃ X : Set (E d), IsPacking X ∧ density X = δ} :=
  ⟨1, by rintro δ ⟨X, -, rfl⟩; exact density_le_one X⟩

/-- The set of achievable packing densities is nonempty (witnessed by `∅`). -/
theorem nonempty_packingDensities (d : ℕ) :
    ({δ : ℝ | ∃ X : Set (E d), IsPacking X ∧ density X = δ}).Nonempty :=
  ⟨density (∅ : Set (E d)), ∅, Set.pairwise_empty _, rfl⟩

/-- Any subset of a unit-sphere packing inside a bounded ball is finite. -/
theorem finite_inter_ball_of_isPacking {X : Set (E d)} (hX : IsPacking X) (R : ℝ) :
    (X ∩ Metric.ball (0 : E d) R).Finite := by
  by_contra hinf
  have hinf' : (X ∩ Metric.ball (0 : E d) R).Infinite := hinf
  let emb := hinf'.natEmbedding
  let s : ℕ → Set (E d) := fun n => Metric.ball (emb n : E d) 1
  have hdisj : Pairwise (Function.onFun Disjoint s) := by
    intro i j hij
    exact hX (emb i).2.1 (emb j).2.1 (fun h => hij (emb.injective (Subtype.ext h)))
  have hsub : (⋃ n, s n) ⊆ Metric.ball (0 : E d) (max R 0 + 1) := by
    refine Set.iUnion_subset fun n z hz => ?_
    rw [Metric.mem_ball, dist_zero_right]
    have hfn : ‖(emb n : E d)‖ < R := by
      simpa [Metric.mem_ball, dist_zero_right] using (emb n).2.2
    have hzf : ‖z - (emb n : E d)‖ < 1 := by simpa [s, Metric.mem_ball, dist_eq_norm] using hz
    calc ‖z‖ = ‖(z - (emb n : E d)) + (emb n : E d)‖ := by abel_nf
      _ ≤ ‖z - (emb n : E d)‖ + ‖(emb n : E d)‖ := norm_add_le _ _
      _ < 1 + R := add_lt_add hzf hfn
      _ ≤ max R 0 + 1 := by linarith [le_max_left R 0]
  have hmeas_union : volume (⋃ n, s n) = ∑' n : ℕ, volume (s n) :=
    measure_iUnion hdisj fun _ => measurableSet_ball
  have hconst : ∀ n : ℕ, volume (s n) = volume (Metric.ball (0 : E d) 1) := fun n =>
    Measure.addHaar_ball_center volume (emb n : E d) 1
  have hpos : volume (Metric.ball (0 : E d) 1) ≠ 0 :=
    ne_of_gt (Metric.measure_ball_pos volume (0 : E d) one_pos)
  have htop : (∑' _ : ℕ, volume (Metric.ball (0 : E d) 1)) = ⊤ :=
    ENNReal.tsum_const_eq_top_of_ne_zero hpos
  have hle : volume (⋃ n, s n) ≤ volume (Metric.ball (0 : E d) (max R 0 + 1)) :=
    measure_mono hsub
  rw [hmeas_union] at hle
  simp_rw [hconst, htop] at hle
  exact measure_ball_ne_top (top_le_iff.mp hle)

/-- For any finite subset `S ⊆ X` of a packing whose unit balls lie inside a measurable set `A`
of finite measure, `(#S : ℝ) * vol(B₁) ≤ vol(A)`. -/
lemma card_mul_unitBall_le_of_subset {X : Set (E d)} (hX : IsPacking X)
    (S : Finset (E d)) (hSX : (S : Set (E d)) ⊆ X) {A : Set (E d)} (hA : volume A ≠ ⊤)
    (hsub : ∀ x ∈ S, Metric.ball x 1 ⊆ A) :
    (S.card : ℝ) * (volume (Metric.ball (0 : E d) 1)).toReal ≤ (volume A).toReal := by
  have hdisj : (S : Set (E d)).PairwiseDisjoint (fun x => Metric.ball x 1) := by
    intro x hx y hy hxy
    exact hX (hSX hx) (hSX hy) hxy
  have hbi : volume (⋃ x ∈ S, Metric.ball x 1) = ∑ x ∈ S, volume (Metric.ball x 1) :=
    measure_biUnion_finset hdisj fun _ _ => measurableSet_ball
  have hsum : (∑ x ∈ S, volume (Metric.ball x 1)) =
      (S.card : ℝ≥0∞) * volume (Metric.ball (0 : E d) 1) := by
    simp [Measure.addHaar_ball_center volume _ 1]
  have hle : (S.card : ℝ≥0∞) * volume (Metric.ball (0 : E d) 1) ≤ volume A := by
    rw [← hsum, ← hbi]
    exact measure_mono (Set.iUnion₂_subset hsub)
  have htoReal := ENNReal.toReal_mono hA hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at htoReal

/-- Counting bound on `X ∩ B_R(0)`: `#(X ∩ B_R(0)) ≤ (R + 1)ᵈ` for `R ≥ 0`. -/
theorem card_inter_ball_le {X : Set (E d)} (hX : IsPacking X) {R : ℝ} (hR : 0 ≤ R)
    (S : Finset (E d)) (hS : (S : Set (E d)) = X ∩ Metric.ball (0 : E d) R) :
    (S.card : ℝ) ≤ (R + 1) ^ d := by
  have hSX : (S : Set (E d)) ⊆ X := hS ▸ Set.inter_subset_left
  have hsub : ∀ x ∈ S, Metric.ball x 1 ⊆ Metric.ball (0 : E d) (R + 1) := by
    intro x hx z hz
    have hxB : x ∈ Metric.ball (0 : E d) R := (hS ▸ Finset.mem_coe.mpr hx).2
    rw [Metric.mem_ball, dist_zero_right] at hxB ⊢
    rw [Metric.mem_ball, dist_eq_norm] at hz
    calc ‖z‖ = ‖(z - x) + x‖ := by abel_nf
      _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
      _ < 1 + R := add_lt_add hz hxB
      _ = R + 1 := add_comm _ _
  have hle := card_mul_unitBall_le_of_subset hX S hSX measure_ball_ne_top hsub
  rw [volume_ball_toReal_eq_pow_mul (by linarith : (0 : ℝ) < R + 1)] at hle
  exact le_of_mul_le_mul_right hle (volume_unitBall_toReal_pos d)

/-- Boundary shell counting bound: the number of centres in `(X ∩ B_R(0)) \ B_{R - M}(0)` is at
most `(R + 1)ᵈ - (R - M - 1)ᵈ` for `M + 1 < R`. -/
theorem card_shell_le {X : Set (E d)} (hX : IsPacking X) {R M : ℝ}
    (hM : 0 ≤ M) (hRM : M + 1 < R)
    (S : Finset (E d)) (hS : (S : Set (E d)) = X ∩ Metric.ball (0 : E d) R)
    (S_shell : Finset (E d))
    (hShell : ∀ x, x ∈ S_shell ↔ x ∈ S ∧ R - M ≤ ‖x‖) :
    (S_shell.card : ℝ) ≤ (R + 1) ^ d - (R - M - 1) ^ d := by
  let A : Set (E d) := Metric.ball (0 : E d) (R + 1) \ Metric.ball (0 : E d) (R - M - 1)
  have hSX : (S_shell : Set (E d)) ⊆ X := fun x hx =>
    (hS ▸ Finset.mem_coe.mpr ((hShell x).mp (Finset.mem_coe.mp hx)).1).1
  have hA_fin : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_ne_top (measure_mono Set.sdiff_subset)
  have hsub : ∀ x ∈ S_shell, Metric.ball x 1 ⊆ A := by
    intro x hx z hz
    have ⟨hxS, hx_ge⟩ := (hShell x).mp hx
    have hx_mem : x ∈ X ∩ Metric.ball (0 : E d) R := hS ▸ Finset.mem_coe.mpr hxS
    have hxB : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx_mem.2
    have hzx : ‖z - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      calc ‖z‖ = ‖(z - x) + x‖ := by abel_nf
        _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
        _ < 1 + R := add_lt_add hzx hxB
        _ = R + 1 := add_comm _ _
    · rw [Metric.mem_ball, dist_zero_right, not_lt]
      have htri : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
        simpa [sub_add_cancel] using norm_add_le (x - z) z
      rw [norm_sub_rev] at htri
      linarith
  have hle := card_mul_unitBall_le_of_subset hX S_shell hSX hA_fin hsub
  have hsub_ball : Metric.ball (0 : E d) (R - M - 1) ⊆ Metric.ball (0 : E d) (R + 1) :=
    Metric.ball_subset_ball (by linarith)
  have hvolA : (volume A).toReal =
      ((R + 1) ^ d - (R - M - 1) ^ d) * (volume (Metric.ball (0 : E d) 1)).toReal := by
    rw [measure_sdiff hsub_ball measurableSet_ball.nullMeasurableSet measure_ball_ne_top,
      ENNReal.toReal_sub_of_le (measure_mono hsub_ball) measure_ball_ne_top,
      volume_ball_toReal_eq_pow_mul (by linarith : (0 : ℝ) < R + 1),
      volume_ball_toReal_eq_pow_mul (by linarith : (0 : ℝ) < R - M - 1), sub_mul]
  rw [hvolA] at hle
  exact le_of_mul_le_mul_right hle (volume_unitBall_toReal_pos d)

/-- `coveredFraction X R` is bounded by `#(X ∩ B_{R+1}(0)) * vol(B₁) / vol(B_R)`. -/
theorem coveredFraction_le_card_div {X : Set (E d)} {R : ℝ}
    (S : Finset (E d)) (hS : (S : Set (E d)) = X ∩ Metric.ball (0 : E d) (R + 1)) :
    coveredFraction X R ≤
      (S.card : ℝ) * (volume (Metric.ball (0 : E d) 1)).toReal /
        (volume (Metric.ball (0 : E d) R)).toReal := by
  unfold coveredFraction
  gcongr
  have hsub : (⋃ x ∈ X, Metric.ball x 1) ∩ Metric.ball (0 : E d) R ⊆
      ⋃ x ∈ S, Metric.ball x 1 := by
    rintro z ⟨hzU, hzR⟩
    rw [Set.mem_iUnion₂] at hzU ⊢
    obtain ⟨x, hxX, hzx⟩ := hzU
    refine ⟨x, ?_, hzx⟩
    have hx_mem : x ∈ X ∩ Metric.ball (0 : E d) (R + 1) := by
      refine ⟨hxX, ?_⟩
      rw [Metric.mem_ball, dist_zero_right] at hzR ⊢
      rw [Metric.mem_ball, dist_eq_norm] at hzx
      calc ‖x‖ = ‖(x - z) + z‖ := by abel_nf
        _ ≤ ‖x - z‖ + ‖z‖ := norm_add_le _ _
        _ < 1 + R := by rw [norm_sub_rev]; exact add_lt_add hzx hzR
        _ = R + 1 := add_comm _ _
    exact Finset.mem_coe.mp (hS.symm ▸ hx_mem)
  have hmeas : volume ((⋃ x ∈ X, Metric.ball x 1) ∩ Metric.ball (0 : E d) R) ≤
      (S.card : ℝ≥0∞) * volume (Metric.ball (0 : E d) 1) := by
    calc volume ((⋃ x ∈ X, Metric.ball x 1) ∩ Metric.ball (0 : E d) R)
        ≤ volume (⋃ x ∈ S, Metric.ball x 1) := measure_mono hsub
      _ ≤ ∑ x ∈ S, volume (Metric.ball x 1) := measure_biUnion_finset_le S _
      _ = (S.card : ℝ≥0∞) * volume (Metric.ball (0 : E d) 1) := by
          simp [Measure.addHaar_ball_center volume _ 1]
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_ne_top) hmeas
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at htoReal

end PackingBasics

/-! ### Section 2: Cohn–Elkies linear programming upper bound -/

section CohnElkiesUpper

variable {d : ℕ}

/-- Complex-valued lift of a real Schwartz function. -/
private def liftComplex (f : 𝓢(E d, ℝ)) : 𝓢(E d, ℂ) :=
  f.postcompCLM Complex.ofRealCLM

private lemma liftComplex_apply (f : 𝓢(E d, ℝ)) (x : E d) :
    liftComplex f x = (f x : ℂ) := rfl

private lemma integrable_fourier_liftComplex (f : 𝓢(E d, ℝ)) :
    Integrable (𝓕 (fun x : E d => (f x : ℂ))) := by
  let fC : 𝓢(E d, ℂ) := liftComplex f
  have hfC_eq : (fC : E d → ℂ) = fun x => (f x : ℂ) := rfl
  rw [← hfC_eq, ← SchwartzMap.fourier_coe fC]
  exact (𝓕 fC).integrable

/-- Fourier inversion for a real Schwartz function with real Fourier transform:
`(f u : ℂ) = ∫ ξ, cexp (↑(2 * π * ⟪ξ, u⟫) * I) * ((f̂ ξ).re : ℂ)`. -/
private lemma real_eq_fourierInv_re {f : 𝓢(E d, ℝ)}
    (hf_im : ∀ ξ, (𝓕 (fun x => (f x : ℂ)) ξ).im = 0) (u : E d) :
    (f u : ℂ) = ∫ ξ : E d,
      Complex.exp ((↑(2 * π * ⟪ξ, u⟫) : ℂ) * I) * ((𝓕 (fun x => (f x : ℂ)) ξ).re : ℂ) := by
  let fC : 𝓢(E d, ℂ) := liftComplex f
  have hinv : 𝓕⁻ (𝓕 (fC : E d → ℂ)) u = fC u := by
    have h := Continuous.fourierInv_fourier_eq fC.continuous fC.integrable
      (integrable_fourier_liftComplex f)
    exact congrFun h u
  rw [← liftComplex_apply f u, ← hinv, Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  have hreal : 𝓕 (fC : E d → ℂ) ξ = ((𝓕 (fun x => (f x : ℂ)) ξ).re : ℂ) := by
    apply Complex.ext
    · rfl
    · exact hf_im ξ
  rw [smul_eq_mul, hreal]

/-- The real part of the Fourier transform of a real Schwartz function is integrable. -/
private lemma integrable_fourier_re (f : 𝓢(E d, ℝ)) :
    Integrable (fun ξ : E d => (𝓕 (fun x => (f x : ℂ)) ξ).re) :=
  (integrable_fourier_liftComplex f).re

/-- Uniform bound on a Schwartz function `f : 𝓢(E d, ℝ)`. -/
private lemma exists_bound_schwartz (f : 𝓢(E d, ℝ)) : ∃ C : ℝ, ∀ x : E d, ‖f x‖ ≤ C := by
  obtain ⟨C, -, hC⟩ := f.decay 0 0
  exact ⟨C, fun x => by simpa [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hC x⟩

/-- Scaled shift integral of `f` over a ball `B_R(0)`:
`∫_{B_R(0)} f(a • (y - x)) dy = a⁻¹ ^ d * ∫_{w ∈ a • (B_R(0) - x)} f(w) dw`. -/
private lemma integral_ball_scaled_sub (f : 𝓢(E d, ℝ)) {a : ℝ} (ha : 0 < a)
    (R : ℝ) (x : E d) :
    (∫ y in Metric.ball (0 : E d) R, f (a • (y - x))) =
      a⁻¹ ^ d * ∫ w in {w : E d | x + a⁻¹ • w ∈ Metric.ball (0 : E d) R}, f w := by
  have hfin : Module.finrank ℝ (E d) = d := finrank_euclideanSpace_fin
  let U : Set (E d) := {w : E d | x + a⁻¹ • w ∈ Metric.ball (0 : E d) R}
  let ind : E d → ℝ := U.indicator f
  have h1 : (∫ y in Metric.ball (0 : E d) R, f (a • (y - x))) =
      ∫ y : E d, ind (a • (y - x)) := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [ind]
    have hmem : a • (y - x) ∈ U ↔ y ∈ Metric.ball (0 : E d) R := by
      change x + a⁻¹ • (a • (y - x)) ∈ Metric.ball (0 : E d) R ↔ y ∈ Metric.ball (0 : E d) R
      rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul, add_sub_cancel]
    by_cases hy : y ∈ Metric.ball (0 : E d) R
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hmem.mpr hy)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt hmem.mp hy)]
  rw [h1, integral_sub_right_eq_self (fun y => ind (a • y)) x,
    Measure.integral_comp_smul_of_nonneg volume ind a (hR := ha.le),
    hfin, inv_pow, smul_eq_mul]
  congr 1
  have hmeas : MeasurableSet U := measurableSet_ball.preimage (by fun_prop)
  exact integral_indicator hmeas

/-- Integral of `f` over all of `ℝᵈ` equals `(𝓕 f 0).re = 1`. -/
private lemma integral_eq_one_of_fourier_zero {f : 𝓢(E d, ℝ)}
    (hf0 : 𝓕 (fun x => (f x : ℂ)) 0 = 1) : (∫ w : E d, f w) = 1 := by
  have h : (∫ w : E d, (f w : ℂ)) = 1 := by
    simpa [Real.fourier_eq] using hf0
  have hcomm : (∫ w : E d, (f w : ℂ)) = ((∫ w : E d, f w : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm f.integrable
  rw [h] at hcomm
  exact Complex.ofReal_injective hcomm.symm

/-- Tail approximation of `∫_{B_R(0)} f(a • (y - x)) dy`:
* For interior points `‖x‖ < R - M`, error from `a⁻¹ ^ d` is at most
  `a⁻¹ ^ d * ∫_{‖w‖ ≥ a M} |f w|`.
* For arbitrary `x`, error from `a⁻¹ ^ d` is at most `2 * a⁻¹ ^ d * ∫ |f w|`. -/
private lemma abs_integral_ball_scaled_sub_le (f : 𝓢(E d, ℝ))
    (hf0 : 𝓕 (fun x => (f x : ℂ)) 0 = 1) {a : ℝ} (R M : ℝ) (ha : 0 < a)
    (x : E d) :
    (‖x‖ < R - M →
      |(∫ y in Metric.ball (0 : E d) R, f (a • (y - x))) - a⁻¹ ^ d| ≤
        a⁻¹ ^ d * ∫ w in {w : E d | a * M ≤ ‖w‖}, |f w|) ∧
    |(∫ y in Metric.ball (0 : E d) R, f (a • (y - x))) - a⁻¹ ^ d| ≤
      2 * a⁻¹ ^ d * ∫ w : E d, |f w| := by
  have hint_f : Integrable f := f.integrable
  have hint_abs : Integrable (fun w : E d => |f w|) := hint_f.norm
  have htot : (∫ w : E d, f w) = 1 := integral_eq_one_of_fourier_zero hf0
  let U : Set (E d) := {w : E d | x + a⁻¹ • w ∈ Metric.ball (0 : E d) R}
  have hU_meas : MeasurableSet U := measurableSet_ball.preimage (by fun_prop)
  have hdiff : (∫ w in U, f w) - 1 = -(∫ w in Uᶜ, f w) := by
    have hadd := integral_add_compl hU_meas hint_f
    rw [htot] at hadd
    linarith
  have hrew : (∫ y in Metric.ball (0 : E d) R, f (a • (y - x))) - a⁻¹ ^ d =
      -(a⁻¹ ^ d * ∫ w in Uᶜ, f w) := by
    rw [integral_ball_scaled_sub f ha R x]
    have : a⁻¹ ^ d * (∫ w in U, f w) - a⁻¹ ^ d = a⁻¹ ^ d * ((∫ w in U, f w) - 1) := by ring
    rw [this, hdiff]
    ring
  have ha_pow : 0 ≤ a⁻¹ ^ d := pow_nonneg (inv_nonneg.mpr ha.le) d
  constructor
  · intro hx
    rw [hrew, abs_neg, abs_mul, abs_of_nonneg ha_pow]
    gcongr
    have hsub : Uᶜ ⊆ {w : E d | a * M ≤ ‖w‖} := by
      intro w hw
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right, not_lt] at hw
      rw [Set.mem_ofPred_eq]
      have htri : R ≤ ‖x‖ + a⁻¹ * ‖w‖ := by
        calc R ≤ ‖x + a⁻¹ • w‖ := hw
          _ ≤ ‖x‖ + ‖a⁻¹ • w‖ := norm_add_le _ _
          _ = ‖x‖ + a⁻¹ * ‖w‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
      have h1 : M < a⁻¹ * ‖w‖ := by linarith
      have h2 := mul_lt_mul_of_pos_left h1 ha
      rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at h2
      exact h2.le
    calc |∫ w in Uᶜ, f w|
        ≤ ∫ w in Uᶜ, |f w| := abs_integral_le_integral_abs
      _ ≤ ∫ w in {w : E d | a * M ≤ ‖w‖}, |f w| :=
          integral_mono_measure (Measure.restrict_mono hsub le_rfl)
            (Eventually.of_forall fun _ => abs_nonneg _) hint_abs.integrableOn
  · rw [hrew, abs_neg, abs_mul, abs_of_nonneg ha_pow]
    calc a⁻¹ ^ d * |∫ w in Uᶜ, f w|
        ≤ a⁻¹ ^ d * ∫ w in Uᶜ, |f w| :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs ha_pow
      _ ≤ a⁻¹ ^ d * ∫ w : E d, |f w| :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hint_abs (Eventually.of_forall fun _ => abs_nonneg _)) ha_pow
      _ ≤ 2 * a⁻¹ ^ d * ∫ w : E d, |f w| := by
          have : 0 ≤ a⁻¹ ^ d * ∫ w : E d, |f w| :=
            mul_nonneg ha_pow (integral_nonneg fun _ => abs_nonneg _)
          linarith

/-- Core nonnegative quadratic-form identity for a finite packing subset `S` and ball `B_R(0)`:
`0 ≤ N - 2 c ∑_{x ∈ S} ∫_{B_R} f(a(y-x)) dy + c² ∫_{B_R} ∫_{B_R} f(a(y-x)) dy dx`. -/
private lemma quadratic_form_nonneg {X : Set (E d)} (hX : IsPacking X)
    {r : ℝ} (hr : 0 < r) {f : 𝓢(E d, ℝ)} (hf : IsCohnElkiesTestFunction r f)
    (R : ℝ) (S : Finset (E d)) (hSX : (S : Set (E d)) ⊆ X) (c : ℝ) :
    0 ≤ (S.card : ℝ) -
      2 * c * (∑ x ∈ S, ∫ y in Metric.ball (0 : E d) R, f ((r / 2) • (y - x))) +
      c ^ 2 * ∫ x in Metric.ball (0 : E d) R,
        ∫ y in Metric.ball (0 : E d) R, f ((r / 2) • (y - x)) := by
  set a : ℝ := r / 2 with ha_def
  have ha : 0 < a := by positivity
  let h : E d → ℝ := fun ξ => (𝓕 (fun x => (f x : ℂ)) ξ).re
  have hh_nn : ∀ ξ, 0 ≤ h ξ := fun ξ => (hf.2.2.2 ξ).2
  have hh_int : Integrable h := integrable_fourier_re f
  have hf_im : ∀ ξ, (𝓕 (fun x => (f x : ℂ)) ξ).im = 0 := fun ξ => (hf.2.2.2 ξ).1
  let e : E d → E d → ℂ := fun u ξ => Complex.exp ((↑(-2 * π * ⟪ξ, a • u⟫) : ℂ) * I)
  have he_norm : ∀ u ξ, ‖e u ξ‖ = 1 := fun u ξ => Complex.norm_exp_ofReal_mul_I _
  have he_mul_conj : ∀ x y ξ, e x ξ * starRingEnd ℂ (e y ξ) =
      Complex.exp ((↑(2 * π * ⟪ξ, a • (y - x)⟫) : ℂ) * I) := by
    intro x y ξ
    simp only [e, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_add]
    congr 1
    rw [smul_sub, inner_sub_right]
    push_cast
    ring
  have hker_norm : ∀ (u ξ : E d),
      ‖Complex.exp ((↑(2 * π * ⟪ξ, u⟫) : ℂ) * I) * (h ξ : ℂ)‖ = h ξ := fun u ξ => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hh_nn ξ)]
  have hker_re_le : ∀ (u ξ : E d),
      |(Complex.exp ((↑(2 * π * ⟪ξ, u⟫) : ℂ) * I) * (h ξ : ℂ)).re| ≤ h ξ := fun u ξ =>
    (Complex.abs_re_le_norm _).trans_eq (hker_norm u ξ)
  have hker_int : ∀ u : E d,
      Integrable (fun ξ : E d => Complex.exp ((↑(2 * π * ⟪ξ, u⟫) : ℂ) * I) * (h ξ : ℂ)) :=
    fun u => hh_int.mono'
      ((by fun_prop : Continuous fun ξ : E d =>
          Complex.exp ((↑(2 * π * ⟪ξ, u⟫) : ℂ) * I)).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hh_int.aestronglyMeasurable))
      (Eventually.of_forall fun ξ => (hker_norm u ξ).le)
  have hker_re_int : ∀ u : E d,
      Integrable (fun ξ : E d => (Complex.exp ((↑(2 * π * ⟪ξ, u⟫) : ℂ) * I) * (h ξ : ℂ)).re) :=
    fun u => (hker_int u).re
  have hker_eval : ∀ u : E d,
      (∫ ξ : E d, (Complex.exp ((↑(2 * π * ⟪ξ, u⟫) : ℂ) * I) * (h ξ : ℂ)).re) = f u := by
    intro u
    have hcomm : (∫ ξ : E d,
        (Complex.exp ((↑(2 * π * ⟪ξ, u⟫) : ℂ) * I) * (h ξ : ℂ)).re) =
        (∫ ξ : E d, Complex.exp ((↑(2 * π * ⟪ξ, u⟫) : ℂ) * I) * (h ξ : ℂ)).re :=
      Complex.reCLM.integral_comp_comm (hker_int u)
    have hre := congrArg Complex.re (real_eq_fourierInv_re hf_im u)
    exact hcomm.trans hre.symm
  let A : E d → ℂ := fun ξ => ∑ x ∈ S, e x ξ
  let B : E d → ℂ := fun ξ => ∫ y in Metric.ball (0 : E d) R, e y ξ
  -- Nonnegativity of ∫ h(ξ) * ‖A(ξ) - c * B(ξ)‖² dξ
  have hQ_nn : 0 ≤ ∫ ξ : E d, h ξ * ‖A ξ - (c : ℂ) * B ξ‖ ^ 2 :=
    integral_nonneg fun ξ => mul_nonneg (hh_nn ξ) (sq_nonneg _)
  have hA_bound : ∀ ξ, ‖A ξ‖ ≤ (S.card : ℝ) := fun ξ => by
    calc ‖∑ x ∈ S, e x ξ‖ ≤ ∑ x ∈ S, ‖e x ξ‖ := norm_sum_le _ _
      _ = (S.card : ℝ) := by simp [he_norm]
  have hB_bound : ∀ ξ, ‖B ξ‖ ≤ (volume (Metric.ball (0 : E d) R)).toReal := fun ξ => by
    calc ‖∫ y in Metric.ball (0 : E d) R, e y ξ‖
        ≤ ∫ y in Metric.ball (0 : E d) R, ‖e y ξ‖ := norm_integral_le_integral_norm _
      _ = (volume (Metric.ball (0 : E d) R)).toReal := by
          simp [he_norm, Measure.real_def]
  have hA_cont : Continuous A := by
    change Continuous fun ξ => ∑ x ∈ S, e x ξ
    fun_prop
  have hB_cont : Continuous B := by
    refine continuous_of_dominated (bound := fun _ : E d => (1 : ℝ)) ?_ ?_ ?_ ?_
    · exact fun ξ => (by fun_prop : Continuous fun y => e y ξ).aestronglyMeasurable
    · exact fun ξ => Eventually.of_forall fun y => by rw [he_norm]
    · exact integrableOn_const (hs := measure_ball_ne_top)
    · exact Eventually.of_forall fun y => by fun_prop
  have hT1_int : Integrable (fun ξ => h ξ * ‖A ξ‖ ^ 2) :=
    (hh_int.mul_const ((S.card : ℝ) ^ 2)).mono'
      (hh_int.aestronglyMeasurable.mul (hA_cont.aestronglyMeasurable.norm.pow 2))
      (Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hh_nn ξ) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hA_bound ξ) 2) (hh_nn ξ))
  have hT2_int : Integrable (fun ξ => h ξ * (A ξ * starRingEnd ℂ (B ξ)).re) := by
    let V : ℝ := (volume (Metric.ball (0 : E d) R)).toReal
    refine (hh_int.mul_const ((S.card : ℝ) * V)).mono'
      (hh_int.aestronglyMeasurable.mul
        ((hA_cont.mul (Complex.continuous_conj.comp hB_cont)).aestronglyMeasurable.re))
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_nn ξ)]
    refine mul_le_mul_of_nonneg_left ?_ (hh_nn ξ)
    calc |(A ξ * starRingEnd ℂ (B ξ)).re|
        ≤ ‖A ξ * starRingEnd ℂ (B ξ)‖ := Complex.abs_re_le_norm _
      _ = ‖A ξ‖ * ‖B ξ‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ (S.card : ℝ) * V :=
          mul_le_mul (hA_bound ξ) (hB_bound ξ) (norm_nonneg _) (Nat.cast_nonneg _)
  have hT3_int : Integrable (fun ξ => h ξ * ‖B ξ‖ ^ 2) := by
    let V : ℝ := (volume (Metric.ball (0 : E d) R)).toReal
    refine (hh_int.mul_const (V ^ 2)).mono'
      (hh_int.aestronglyMeasurable.mul (hB_cont.aestronglyMeasurable.norm.pow 2))
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hh_nn ξ) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB_bound ξ) 2) (hh_nn ξ)
  -- Expand ‖A - c B‖² = ‖A‖² - 2 c Re(A * conj B) + c² ‖B‖²
  have hQ_expand :
      (∫ ξ : E d, h ξ * ‖A ξ - (c : ℂ) * B ξ‖ ^ 2) =
        (∫ ξ : E d, h ξ * ‖A ξ‖ ^ 2) -
        2 * c * (∫ ξ : E d, h ξ * (A ξ * starRingEnd ℂ (B ξ)).re) +
        c ^ 2 * (∫ ξ : E d, h ξ * ‖B ξ‖ ^ 2) := by
    have hpt : ∀ ξ, h ξ * ‖A ξ - (c : ℂ) * B ξ‖ ^ 2 =
        h ξ * ‖A ξ‖ ^ 2 - 2 * c * (h ξ * (A ξ * starRingEnd ℂ (B ξ)).re) +
        c ^ 2 * (h ξ * ‖B ξ‖ ^ 2) := by
      intro ξ
      have hsq : ‖A ξ - (c : ℂ) * B ξ‖ ^ 2 =
          ‖A ξ‖ ^ 2 - 2 * c * (A ξ * starRingEnd ℂ (B ξ)).re + c ^ 2 * ‖B ξ‖ ^ 2 := by
        have h1 : (‖A ξ - (c : ℂ) * B ξ‖ ^ 2 : ℝ) =
            Complex.normSq (A ξ - (c : ℂ) * B ξ) := (Complex.normSq_eq_norm_sq _).symm
        rw [h1, Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_ofReal,
          Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
        have hmul : (A ξ * starRingEnd ℂ ((c : ℂ) * B ξ)).re =
            c * (A ξ * starRingEnd ℂ (B ξ)).re := by
          rw [map_mul, Complex.conj_ofReal]
          have : A ξ * ((c : ℂ) * starRingEnd ℂ (B ξ)) =
              (c : ℂ) * (A ξ * starRingEnd ℂ (B ξ)) := by ring
          rw [this, Complex.re_ofReal_mul]
        rw [hmul]
        ring
      rw [hsq]; ring
    simp_rw [hpt]
    have hsub_int : Integrable (fun ξ =>
        h ξ * ‖A ξ‖ ^ 2 - 2 * c * (h ξ * (A ξ * starRingEnd ℂ (B ξ)).re)) :=
      hT1_int.sub (hT2_int.const_mul (2 * c))
    rw [integral_add hsub_int (hT3_int.const_mul (c ^ 2)),
      integral_sub hT1_int (hT2_int.const_mul (2 * c)),
      integral_const_mul, integral_const_mul]
  -- Evaluate Term 1: ∫ h(ξ) ‖A(ξ)‖² dξ = ∑_{x, y ∈ S} f(a (y - x)) ≤ S.card
  have hTerm1 : (∫ ξ : E d, h ξ * ‖A ξ‖ ^ 2) ≤ (S.card : ℝ) := by
    have hpt : ∀ ξ, h ξ * ‖A ξ‖ ^ 2 =
        ∑ x ∈ S, ∑ y ∈ S,
          (Complex.exp ((↑(2 * π * ⟪ξ, a • (y - x)⟫) : ℂ) * I) * (h ξ : ℂ)).re := by
      intro ξ
      have hsq : (‖A ξ‖ ^ 2 : ℝ) = (A ξ * starRingEnd ℂ (A ξ)).re := by
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hsq, ← Complex.re_ofReal_mul]
      have hmul : (h ξ : ℂ) * (A ξ * starRingEnd ℂ (A ξ)) =
          ∑ x ∈ S, ∑ y ∈ S, Complex.exp ((↑(2 * π * ⟪ξ, a • (y - x)⟫) : ℂ) * I) * (h ξ : ℂ) := by
        calc (h ξ : ℂ) * (A ξ * starRingEnd ℂ (A ξ))
            = (h ξ : ℂ) * ((∑ x ∈ S, e x ξ) * ∑ y ∈ S, starRingEnd ℂ (e y ξ)) := by
                simp only [A, map_sum]
          _ = ∑ x ∈ S, (h ξ : ℂ) * (e x ξ * ∑ y ∈ S, starRingEnd ℂ (e y ξ)) := by
                rw [Finset.sum_mul, Finset.mul_sum]
          _ = ∑ x ∈ S, ∑ y ∈ S, (h ξ : ℂ) * (e x ξ * starRingEnd ℂ (e y ξ)) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
          _ = ∑ x ∈ S, ∑ y ∈ S,
                Complex.exp ((↑(2 * π * ⟪ξ, a • (y - x)⟫) : ℂ) * I) * (h ξ : ℂ) := by
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
                rw [he_mul_conj x y ξ, mul_comm]
      rw [hmul, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => Complex.re_sum _ _
    simp_rw [hpt]
    rw [integral_finsetSum S fun x _ =>
      integrable_finsetSum S fun y _ => hker_re_int (a • (y - x))]
    have hsum_eq : (∑ x ∈ S, ∫ ξ : E d,
        ∑ y ∈ S, (Complex.exp ((↑(2 * π * ⟪ξ, a • (y - x)⟫) : ℂ) * I) * (h ξ : ℂ)).re) =
        ∑ x ∈ S, ∑ y ∈ S, f (a • (y - x)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_finsetSum S fun y _ => hker_re_int (a • (y - x))]
      refine Finset.sum_congr rfl fun y _ => hker_eval (a • (y - x))
    rw [hsum_eq]
    calc (∑ x ∈ S, ∑ y ∈ S, f (a • (y - x)))
        ≤ ∑ x ∈ S, ∑ y ∈ S, (if y = x then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
          split_ifs with hxy
          · subst hxy; simp [hf.1]
          · apply hf.2.2.1
            have h2 := two_le_norm_sub_of_isPacking hX (hSX hy) (hSX hx) hxy
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
            nlinarith
      _ = (S.card : ℝ) := by simp
  -- Evaluate Term 2: ∫ h(ξ) Re(A(ξ) conj B(ξ)) dξ = ∑_{x ∈ S} ∫_{B_R} f(a (y - x)) dy
  have hTerm2 : (∫ ξ : E d, h ξ * (A ξ * starRingEnd ℂ (B ξ)).re) =
      ∑ x ∈ S, ∫ y in Metric.ball (0 : E d) R, f (a • (y - x)) := by
    let μR : Measure (E d) := volume.restrict (Metric.ball (0 : E d) R)
    have : IsFiniteMeasure μR := ⟨by simp [μR, measure_ball_lt_top]⟩
    have hpt : ∀ ξ, h ξ * (A ξ * starRingEnd ℂ (B ξ)).re =
        ∑ x ∈ S, ∫ y, (Complex.exp ((↑(2 * π * ⟪ξ, a • (y - x)⟫) : ℂ) * I) * (h ξ : ℂ)).re ∂μR := by
      intro ξ
      have hBconj : starRingEnd ℂ (B ξ) = ∫ y, starRingEnd ℂ (e y ξ) ∂μR := by
        simpa [B, μR] using (integral_conj (μ := μR) (f := fun y => e y ξ)).symm
      rw [← Complex.re_ofReal_mul]
      have hmul : (h ξ : ℂ) * (A ξ * starRingEnd ℂ (B ξ)) =
          ∑ x ∈ S, ∫ y, Complex.exp ((↑(2 * π * ⟪ξ, a • (y - x)⟫) : ℂ) * I) * (h ξ : ℂ) ∂μR := by
        simp only [A, hBconj, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hstep : (h ξ : ℂ) * (e x ξ * ∫ y, starRingEnd ℂ (e y ξ) ∂μR) =
            ((h ξ : ℂ) * e x ξ) * ∫ y, starRingEnd ℂ (e y ξ) ∂μR := by ring
        rw [hstep, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [mul_assoc, he_mul_conj x y ξ, mul_comm]
      rw [hmul, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hint_y : Integrable (fun y : E d =>
          Complex.exp ((↑(2 * π * ⟪ξ, a • (y - x)⟫) : ℂ) * I) * (h ξ : ℂ)) μR :=
        (integrable_const (h ξ)).mono'
          ((by fun_prop : Continuous fun y : E d =>
            Complex.exp ((↑(2 * π * ⟪ξ, a • (y - x)⟫) : ℂ) * I) * (h ξ : ℂ)).aestronglyMeasurable)
          (Eventually.of_forall fun y => (hker_norm (a • (y - x)) ξ).le)
      exact (Complex.reCLM.integral_comp_comm hint_y).symm
    simp_rw [hpt]
    have hprod_int : ∀ x : E d,
        Integrable (Function.uncurry fun (ξ y : E d) =>
          (Complex.exp ((↑(2 * π * ⟪ξ, a • (y - x)⟫) : ℂ) * I) * (h ξ : ℂ)).re)
          (volume.prod μR) := by
      intro x
      have hdom : Integrable (fun p : E d × E d => h p.1 * (1 : ℝ)) (volume.prod μR) :=
        hh_int.mul_prod (integrable_const (1 : ℝ))
      refine hdom.mono' ?_ (Eventually.of_forall fun p => ?_)
      · exact (((by fun_prop : Continuous fun p : E d × E d =>
          Complex.exp ((↑(2 * π * ⟪p.1, a • (p.2 - x)⟫) : ℂ) * I)).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable
            (hh_int.aestronglyMeasurable.comp_fst))).re)
      · rw [Real.norm_eq_abs, mul_one]
        exact hker_re_le (a • (p.2 - x)) p.1
    rw [integral_finsetSum S fun x _ => by
      simpa only [Function.uncurry] using (hprod_int x).integral_prod_left]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_integral_swap (hprod_int x)]
    refine integral_congr_ae (Eventually.of_forall fun y => hker_eval (a • (y - x)))
  -- Evaluate Term 3: ∫ h(ξ) ‖B(ξ)‖² dξ = ∫_{B_R} ∫_{B_R} f(a (y - x)) dy dx
  have hTerm3 : (∫ ξ : E d, h ξ * ‖B ξ‖ ^ 2) =
      ∫ x in Metric.ball (0 : E d) R,
        ∫ y in Metric.ball (0 : E d) R, f (a • (y - x)) := by
    let μR : Measure (E d) := volume.restrict (Metric.ball (0 : E d) R)
    have : IsFiniteMeasure μR := ⟨by simp [μR, measure_ball_lt_top]⟩
    have hpt : ∀ ξ, h ξ * ‖B ξ‖ ^ 2 =
        ∫ x, (∫ y,
          (Complex.exp ((↑(2 * π * ⟪ξ, a • (y - x)⟫) : ℂ) * I) * (h ξ : ℂ)).re ∂μR) ∂μR := by
      intro ξ
      have hsq : (‖B ξ‖ ^ 2 : ℝ) = (B ξ * starRingEnd ℂ (B ξ)).re := by
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hsq, ← Complex.re_ofReal_mul]
      have hBconj : starRingEnd ℂ (B ξ) = ∫ y, starRingEnd ℂ (e y ξ) ∂μR := by
        simpa [B, μR] using (integral_conj (μ := μR) (f := fun y => e y ξ)).symm
      have hmul : (h ξ : ℂ) * (B ξ * starRingEnd ℂ (B ξ)) =
          ∫ x, (∫ y, Complex.exp ((↑(2 * π * ⟪ξ, a • (y - x)⟫) : ℂ) * I) * (h ξ : ℂ) ∂μR) ∂μR := by
        rw [show B ξ = ∫ x, e x ξ ∂μR from rfl, hBconj, ← integral_mul_const,
          ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        have hstep : (h ξ : ℂ) * (e x ξ * ∫ y, starRingEnd ℂ (e y ξ) ∂μR) =
            ((h ξ : ℂ) * e x ξ) * ∫ y, starRingEnd ℂ (e y ξ) ∂μR := by ring
        rw [hstep, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [mul_assoc, he_mul_conj x y ξ, mul_comm]
      rw [hmul]
      have hinner : ∀ x : E d, Integrable (fun y : E d =>
          Complex.exp ((↑(2 * π * ⟪ξ, a • (y - x)⟫) : ℂ) * I) * (h ξ : ℂ)) μR := fun x =>
        (integrable_const (h ξ)).mono'
          ((by fun_prop : Continuous fun y : E d =>
            Complex.exp ((↑(2 * π * ⟪ξ, a • (y - x)⟫) : ℂ) * I) * (h ξ : ℂ)).aestronglyMeasurable)
          (Eventually.of_forall fun y => (hker_norm (a • (y - x)) ξ).le)
      have houter : Integrable (fun x : E d =>
          ∫ y, Complex.exp ((↑(2 * π * ⟪ξ, a • (y - x)⟫) : ℂ) * I) * (h ξ : ℂ) ∂μR) μR := by
        have hprod_c : Integrable (Function.uncurry fun x y : E d =>
            Complex.exp ((↑(2 * π * ⟪ξ, a • (y - x)⟫) : ℂ) * I) * (h ξ : ℂ)) (μR.prod μR) :=
          (integrable_const (h ξ)).mono'
            ((by fun_prop : Continuous fun p : E d × E d =>
              Complex.exp ((↑(2 * π * ⟪ξ, a • (p.2 - p.1)⟫) : ℂ) * I) *
                (h ξ : ℂ)).aestronglyMeasurable)
            (Eventually.of_forall fun p => (hker_norm (a • (p.2 - p.1)) ξ).le)
        exact hprod_c.integral_prod_left
      have hcomm1 : (∫ x, (∫ y, Complex.exp ((↑(2 * π * ⟪ξ, a • (y - x)⟫) : ℂ) * I) *
          (h ξ : ℂ) ∂μR) ∂μR).re =
          ∫ x, (∫ y, Complex.exp ((↑(2 * π * ⟪ξ, a • (y - x)⟫) : ℂ) * I) *
            (h ξ : ℂ) ∂μR).re ∂μR :=
        (Complex.reCLM.integral_comp_comm houter).symm
      rw [hcomm1]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      exact (Complex.reCLM.integral_comp_comm (hinner x)).symm
    simp_rw [hpt]
    have htriple : Integrable (Function.uncurry fun (ξ : E d) (p : E d × E d) =>
        (Complex.exp ((↑(2 * π * ⟪ξ, a • (p.2 - p.1)⟫) : ℂ) * I) * (h ξ : ℂ)).re)
        (volume.prod (μR.prod μR)) := by
      have hdom : Integrable (fun q : E d × (E d × E d) => h q.1 * (1 : ℝ))
          (volume.prod (μR.prod μR)) :=
        hh_int.mul_prod (integrable_const (1 : ℝ))
      refine hdom.mono' ?_ (Eventually.of_forall fun q => ?_)
      · exact (((by fun_prop : Continuous fun q : E d × (E d × E d) =>
          Complex.exp ((↑(2 * π * ⟪q.1, a • (q.2.2 - q.2.1)⟫) : ℂ) * I)).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable
            (hh_int.aestronglyMeasurable.comp_fst))).re)
      · rw [Real.norm_eq_abs, mul_one]
        exact hker_re_le (a • (q.2.2 - q.2.1)) q.1
    have hswap := integral_integral_swap htriple
    have hlhs : (∫ ξ : E d, ∫ x, (∫ y,
        (Complex.exp ((↑(2 * π * ⟪ξ, a • (y - x)⟫) : ℂ) * I) * (h ξ : ℂ)).re ∂μR) ∂μR) =
        ∫ ξ : E d, ∫ p : E d × E d,
          (Complex.exp ((↑(2 * π * ⟪ξ, a • (p.2 - p.1)⟫) : ℂ) * I) *
            (h ξ : ℂ)).re ∂(μR.prod μR) := by
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      have hp_int : Integrable (fun p : E d × E d =>
          (Complex.exp ((↑(2 * π * ⟪ξ, a • (p.2 - p.1)⟫) : ℂ) * I) * (h ξ : ℂ)).re)
          (μR.prod μR) :=
        (integrable_const (h ξ)).mono'
          (((by fun_prop : Continuous fun p : E d × E d =>
            Complex.exp ((↑(2 * π * ⟪ξ, a • (p.2 - p.1)⟫) : ℂ) * I) *
              (h ξ : ℂ)).aestronglyMeasurable).re)
          (Eventually.of_forall fun p => by
            rw [Real.norm_eq_abs]
            exact hker_re_le (a • (p.2 - p.1)) ξ)
      exact (integral_prod _ hp_int).symm
    rw [hlhs, hswap]
    have hfin_int : Integrable (fun p : E d × E d => f (a • (p.2 - p.1))) (μR.prod μR) := by
      obtain ⟨C, hC⟩ := exists_bound_schwartz f
      refine (integrable_const (max C 0)).mono'
        (f.continuous.comp (by fun_prop : Continuous fun p : E d × E d =>
          a • (p.2 - p.1))).aestronglyMeasurable
        (Eventually.of_forall fun p => (hC (a • (p.2 - p.1))).trans (le_max_left C 0))
    rw [← integral_prod _ hfin_int]
    refine integral_congr_ae (Eventually.of_forall fun p => hker_eval (a • (p.2 - p.1)))
  rw [hQ_expand, hTerm2, hTerm3] at hQ_nn
  linarith

/-- Tail integral of `|f|` outside radius `t` tends to `0` as `t → ∞`. -/
private lemma tendsto_tail_integral_abs (f : 𝓢(E d, ℝ)) :
    Tendsto (fun t : ℝ => ∫ w in {w : E d | t ≤ ‖w‖}, |f w|) atTop (𝓝 0) := by
  have hint : Integrable (fun w : E d => |f w|) := f.integrable.norm
  have h0 : (∫ w : E d, (0 : ℝ)) = 0 := integral_zero _ _
  have hrew : (fun t : ℝ => ∫ w in {w : E d | t ≤ ‖w‖}, |f w|) =
      fun t : ℝ => ∫ w : E d, ({w : E d | t ≤ ‖w‖}).indicator (fun w => |f w|) w := by
    ext t
    exact (integral_indicator (isClosed_le continuous_const continuous_norm).measurableSet).symm
  rw [hrew, ← h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun w => |f w|) ?_ ?_ hint ?_
  · refine Eventually.of_forall fun t => ?_
    exact hint.aestronglyMeasurable.indicator
      (isClosed_le continuous_const continuous_norm).measurableSet
  · refine Eventually.of_forall fun t => Eventually.of_forall fun w => ?_
    by_cases hw : w ∈ {w : E d | t ≤ ‖w‖}
    · rw [Real.norm_eq_abs, Set.indicator_of_mem hw, abs_abs]
    · rw [Real.norm_eq_abs, Set.indicator_of_notMem hw, abs_zero]; exact abs_nonneg _
  · refine Eventually.of_forall fun w => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ‖w‖] with t ht
    have hnot : w ∉ {w : E d | t ≤ ‖w‖} := by
      rw [Set.mem_ofPred_eq, not_le]; exact ht
    rw [Set.indicator_of_notMem hnot]

/-- Asymptotic centre-density upper bound from a Cohn–Elkies test function:
for every `η > 0`, eventually `#(X ∩ B_R(0)) / vol(B_R(0)) ≤ (r / 2)ᵈ * (1 + η)`. -/
private lemma eventually_card_div_vol_le {X : Set (E d)} (hX : IsPacking X)
    {r : ℝ} (hr : 0 < r) {f : 𝓢(E d, ℝ)} (hf : IsCohnElkiesTestFunction r f)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop,
      ∀ (S : Finset (E d)), (S : Set (E d)) = X ∩ Metric.ball (0 : E d) R →
        (S.card : ℝ) / (volume (Metric.ball (0 : E d) R)).toReal ≤ (r / 2) ^ d * (1 + η) := by
  set a : ℝ := r / 2 with ha_def
  have ha : 0 < a := by positivity
  have ha_inv_pos : 0 < a⁻¹ ^ d := pow_pos (inv_pos.mpr ha) d
  have hV1_pos : 0 < (volume (Metric.ball (0 : E d) 1)).toReal := volume_unitBall_toReal_pos d
  let C_f : ℝ := ∫ w : E d, |f w|
  have hCf_nn : 0 ≤ C_f := integral_nonneg fun _ => abs_nonneg _
  let c_max : ℝ := 2 ^ d / (volume (Metric.ball (0 : E d) 1)).toReal
  have hcmax_pos : 0 < c_max := by positivity
  -- Pick M > 0 so that 3 * c_max * a⁻¹^d * tail(a * M) ≤ η / 2
  have htail_lim : Tendsto (fun M : ℝ => 3 * c_max * a⁻¹ ^ d *
      ∫ w in {w : E d | a * M ≤ ‖w‖}, |f w|) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun M : ℝ => ∫ w in {w : E d | a * M ≤ ‖w‖}, |f w|) atTop (𝓝 0) :=
      (tendsto_tail_integral_abs f).comp (tendsto_id.const_mul_atTop ha)
    simpa using hcomp.const_mul (3 * c_max * a⁻¹ ^ d)
  obtain ⟨M₀, hM₀⟩ :=
    (htail_lim.eventually (gt_mem_nhds (by positivity : 0 < η / 2))).exists_forall_of_atTop
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hM_eps : 3 * c_max * a⁻¹ ^ d * ∫ w in {w : E d | a * M ≤ ‖w‖}, |f w| ≤ η / 2 :=
    (hM₀ M (le_max_left _ _)).le
  set eps : ℝ := ∫ w in {w : E d | a * M ≤ ‖w‖}, |f w|
  -- Boundary ratio terms vanish as R → ∞
  have hlim1 : Tendsto (fun R : ℝ => ((R + 1) ^ d - (R - M - 1) ^ d) / R ^ d) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => (1 + 1 / R) ^ d - (1 - (M + 1) / R) ^ d) atTop (𝓝 0) := by
      have ha1 : Tendsto (fun R : ℝ => (1 : ℝ) + 1 / R) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
      have ha2 : Tendsto (fun R : ℝ => (1 : ℝ) - (M + 1) / R) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      simpa using (ha1.pow d).sub (ha2.pow d)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hR0 : R ≠ 0 := hR.ne'
    rw [show (1 : ℝ) + 1 / R = (R + 1) / R by field_simp,
      show (1 : ℝ) - (M + 1) / R = (R - M - 1) / R by field_simp; ring,
      div_pow, div_pow, sub_div]
  have hlim2 : Tendsto (fun R : ℝ => (R ^ d - (R - M) ^ d) / R ^ d) atTop (𝓝 0) := by
    have h2 : Tendsto (fun R : ℝ => (1 : ℝ) - (1 - M / R) ^ d) atTop (𝓝 0) := by
      have ha2 : Tendsto (fun R : ℝ => (1 : ℝ) - M / R) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (ha2.pow d)
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hR0 : R ≠ 0 := hR.ne'
    rw [show (1 : ℝ) - M / R = (R - M) / R by field_simp, div_pow,
      sub_div, div_self (pow_ne_zero d hR0)]
  let bnd : ℝ → ℝ := fun R =>
    2 * a⁻¹ ^ d * C_f *
      (2 * (((R + 1) ^ d - (R - M - 1) ^ d) / R ^ d) / (volume (Metric.ball (0 : E d) 1)).toReal +
        c_max * ((R ^ d - (R - M) ^ d) / R ^ d))
  have hbnd_lim : Tendsto bnd atTop (𝓝 0) := by
    have ht1 := (hlim1.const_mul 2).div_const (volume (Metric.ball (0 : E d) 1)).toReal
    have ht2 := hlim2.const_mul c_max
    simpa [bnd] using (ht1.add ht2).const_mul (2 * a⁻¹ ^ d * C_f)
  filter_upwards [eventually_gt_atTop (M + 1),
    hbnd_lim.eventually (gt_mem_nhds (by positivity : 0 < η / 2))] with R hR_gt hbnd_lt
  intro S hS
  have hR_pos : 0 < R := by linarith
  have hR1 : (1 : ℝ) ≤ R := by linarith
  let V_R : ℝ := (volume (Metric.ball (0 : E d) R)).toReal
  have hVR_eq : V_R = R ^ d * (volume (Metric.ball (0 : E d) 1)).toReal :=
    volume_ball_toReal_eq_pow_mul hR_pos
  have hVR_pos : 0 < V_R := by rw [hVR_eq]; positivity
  set c : ℝ := (S.card : ℝ) / V_R with hc_def
  rcases eq_or_lt_of_le (div_nonneg (Nat.cast_nonneg (α := ℝ) S.card) hVR_pos.le) with hc0 | hc_pos
  · rw [← hc_def] at hc0
    rw [← hc0]
    positivity
  rw [← hc_def] at hc_pos
  -- Uniform upper bound c ≤ c_max (since R ≥ 1 ⇒ (R+1)/R ≤ 2)
  have hc_le_max : c ≤ c_max := by
    have hcard := card_inter_ball_le hX hR_pos.le S hS
    have hR2 : R + 1 ≤ 2 * R := by linarith
    have hpow : (R + 1) ^ d ≤ (2 * R) ^ d := pow_le_pow_left₀ (by linarith) hR2 d
    rw [mul_pow] at hpow
    have h1 : (S.card : ℝ) ≤ 2 ^ d * R ^ d := hcard.trans hpow
    change (S.card : ℝ) / V_R ≤ 2 ^ d / (volume (Metric.ball (0 : E d) 1)).toReal
    rw [hVR_eq, div_le_div_iff₀ (by positivity) hV1_pos]
    nlinarith
  -- Apply the quadratic-form nonnegativity inequality
  have hQ := quadratic_form_nonneg hX hr hf R S (hS ▸ Set.inter_subset_left) c
  -- Partition S into interior (‖x‖ < R - M) and shell (R - M ≤ ‖x‖)
  classical
  let S_shell : Finset (E d) := S.filter (fun x => R - M ≤ ‖x‖)
  have hShell_card := card_shell_le hX hM_pos.le hR_gt S hS S_shell
    (fun x => by simp [S_shell])
  -- Lower bound on Term 2 sum
  have hSum_ge :
      (S.card : ℝ) * a⁻¹ ^ d - (S.card : ℝ) * (a⁻¹ ^ d * eps) -
        (S_shell.card : ℝ) * (2 * a⁻¹ ^ d * C_f) ≤
      ∑ x ∈ S, ∫ y in Metric.ball (0 : E d) R, f (a • (y - x)) := by
    have hpt : ∀ x ∈ S,
        a⁻¹ ^ d - (if R - M ≤ ‖x‖ then 2 * a⁻¹ ^ d * C_f else a⁻¹ ^ d * eps) ≤
          ∫ y in Metric.ball (0 : E d) R, f (a • (y - x)) := by
      intro x _
      have ⟨hint_x, hall_x⟩ := abs_integral_ball_scaled_sub_le f hf.2.1 R M ha x
      split_ifs with hx
      · linarith [(abs_le.mp hall_x).1]
      · linarith [(abs_le.mp (hint_x (not_le.mp hx))).1]
    have h1 := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (∑ x ∈ S, if R - M ≤ ‖x‖ then 2 * a⁻¹ ^ d * C_f else a⁻¹ ^ d * eps) ≤
        (S.card : ℝ) * (a⁻¹ ^ d * eps) + (S_shell.card : ℝ) * (2 * a⁻¹ ^ d * C_f) := by
      have heps_nn : 0 ≤ a⁻¹ ^ d * eps :=
        mul_nonneg ha_inv_pos.le (integral_nonneg fun _ => abs_nonneg _)
      have hcf_nn : 0 ≤ 2 * a⁻¹ ^ d * C_f := by positivity
      calc (∑ x ∈ S, if R - M ≤ ‖x‖ then 2 * a⁻¹ ^ d * C_f else a⁻¹ ^ d * eps)
          ≤ ∑ x ∈ S, (a⁻¹ ^ d * eps + if R - M ≤ ‖x‖ then 2 * a⁻¹ ^ d * C_f else 0) := by
            refine Finset.sum_le_sum fun x _ => ?_
            split_ifs <;> linarith
        _ = (S.card : ℝ) * (a⁻¹ ^ d * eps) + (S_shell.card : ℝ) * (2 * a⁻¹ ^ d * C_f) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
              Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    linarith
  -- Upper bound on Term 3 double integral
  have hDbl_le :
      (∫ x in Metric.ball (0 : E d) R,
        ∫ y in Metric.ball (0 : E d) R, f (a • (y - x))) ≤
      V_R * a⁻¹ ^ d + V_R * (a⁻¹ ^ d * eps) +
        (volume (Metric.ball (0 : E d) R \ Metric.ball (0 : E d) (R - M))).toReal *
          (2 * a⁻¹ ^ d * C_f) := by
    let g_in : E d → ℝ := fun x => ∫ y in Metric.ball (0 : E d) R, f (a • (y - x))
    let g_up : E d → ℝ := fun x =>
      a⁻¹ ^ d + a⁻¹ ^ d * eps +
        Set.indicator (Metric.ball (0 : E d) R \ Metric.ball (0 : E d) (R - M))
          (fun _ => 2 * a⁻¹ ^ d * C_f) x
    have hg_in_int : IntegrableOn g_in (Metric.ball (0 : E d) R) := by
      refine (integrableOn_const (C := a⁻¹ ^ d * C_f) (hs := measure_ball_ne_top)).mono' ?_ ?_
      · have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E d) R)) :=
          ⟨by simp [measure_ball_lt_top]⟩
        obtain ⟨C, hC⟩ := exists_bound_schwartz f
        have hprod : Integrable (Function.uncurry fun x y : E d => f (a • (y - x)))
            ((volume.restrict (Metric.ball (0 : E d) R)).prod
              (volume.restrict (Metric.ball (0 : E d) R))) :=
          (integrable_const (max C 0)).mono'
            (f.continuous.comp (by fun_prop : Continuous fun p : E d × E d =>
              a • (p.2 - p.1))).aestronglyMeasurable
            (Eventually.of_forall fun p =>
              (hC (a • (p.2 - p.1))).trans (le_max_left C 0))
        exact hprod.integral_prod_left.aestronglyMeasurable
      · refine Eventually.of_forall fun x => ?_
        have hg_eq : g_in x = ∫ y in Metric.ball (0 : E d) R, f (a • (y - x)) := rfl
        rw [Real.norm_eq_abs, hg_eq, integral_ball_scaled_sub f ha R x, abs_mul,
          abs_of_pos ha_inv_pos]
        gcongr
        calc |∫ w in {w : E d | x + a⁻¹ • w ∈ Metric.ball (0 : E d) R}, f w|
            ≤ ∫ w in {w : E d | x + a⁻¹ • w ∈ Metric.ball (0 : E d) R}, |f w| :=
              abs_integral_le_integral_abs
          _ ≤ C_f := setIntegral_le_integral f.integrable.norm
              (Eventually.of_forall fun _ => abs_nonneg _)
    have hdiff_meas : MeasurableSet (Metric.ball (0 : E d) R \ Metric.ball (0 : E d) (R - M)) :=
      measurableSet_ball.diff measurableSet_ball
    have hg_up_int : IntegrableOn g_up (Metric.ball (0 : E d) R) :=
      (integrableOn_const (hs := measure_ball_ne_top)).add
        ((integrableOn_const (hs := measure_ball_ne_top)).indicator hdiff_meas)
    have hle_pt : ∀ x ∈ Metric.ball (0 : E d) R, g_in x ≤ g_up x := by
      intro x hxR
      have ⟨hint_x, hall_x⟩ := abs_integral_ball_scaled_sub_le f hf.2.1 R M ha x
      have heps_nn : 0 ≤ a⁻¹ ^ d * eps :=
        mul_nonneg ha_inv_pos.le (integral_nonneg fun _ => abs_nonneg _)
      by_cases hxM : ‖x‖ < R - M
      · have hnot : x ∉ Metric.ball (0 : E d) R \ Metric.ball (0 : E d) (R - M) := fun h =>
          h.2 (by simpa [Metric.mem_ball, dist_zero_right] using hxM)
        simp only [g_up, Set.indicator_of_notMem hnot, add_zero]
        linarith [(abs_le.mp (hint_x hxM)).2]
      · have hmem : x ∈ Metric.ball (0 : E d) R \ Metric.ball (0 : E d) (R - M) :=
          ⟨hxR, by simpa [Metric.mem_ball, dist_zero_right] using hxM⟩
        simp only [g_up, Set.indicator_of_mem hmem]
        linarith [(abs_le.mp hall_x).2]
    calc (∫ x in Metric.ball (0 : E d) R, g_in x)
        ≤ ∫ x in Metric.ball (0 : E d) R, g_up x :=
          setIntegral_mono_on hg_in_int hg_up_int measurableSet_ball hle_pt
      _ = V_R * a⁻¹ ^ d + V_R * (a⁻¹ ^ d * eps) +
            (volume (Metric.ball (0 : E d) R \ Metric.ball (0 : E d) (R - M))).toReal *
              (2 * a⁻¹ ^ d * C_f) := by
          have hind : (∫ x in Metric.ball (0 : E d) R,
              Set.indicator (Metric.ball (0 : E d) R \ Metric.ball (0 : E d) (R - M))
                (fun _ => 2 * a⁻¹ ^ d * C_f) x) =
              (volume (Metric.ball (0 : E d) R \ Metric.ball (0 : E d) (R - M))).toReal *
                (2 * a⁻¹ ^ d * C_f) := by
            rw [setIntegral_indicator hdiff_meas, Set.inter_eq_right.mpr Set.sdiff_subset,
              setIntegral_const, smul_eq_mul, Measure.real_def]
          rw [integral_add (integrableOn_const (hs := measure_ball_ne_top))
              ((integrableOn_const (hs := measure_ball_ne_top)).indicator hdiff_meas),
            setIntegral_const, smul_eq_mul, Measure.real_def, hind]
          ring
  -- Compute the annulus volume ratio
  have hann_vol :
      (volume (Metric.ball (0 : E d) R \ Metric.ball (0 : E d) (R - M))).toReal / V_R =
        (R ^ d - (R - M) ^ d) / R ^ d := by
    have hsub_m : Metric.ball (0 : E d) (R - M) ⊆ Metric.ball (0 : E d) R :=
      Metric.ball_subset_ball (by linarith)
    rw [measure_sdiff hsub_m measurableSet_ball.nullMeasurableSet measure_ball_ne_top,
      ENNReal.toReal_sub_of_le (measure_mono hsub_m) measure_ball_ne_top,
      volume_ball_toReal_eq_pow_mul hR_pos,
      volume_ball_toReal_eq_pow_mul (by linarith : (0 : ℝ) < R - M),
      ← sub_mul, hVR_eq, mul_div_mul_right _ _ hV1_pos.ne']
  -- Combine hQ, hSum_ge, hDbl_le and divide by V_R * c > 0
  have hN_eq : (S.card : ℝ) = c * V_R := (div_eq_iff hVR_pos.ne').mp hc_def.symm
  let W_ann : ℝ := (volume (Metric.ball (0 : E d) R \ Metric.ball (0 : E d) (R - M))).toReal
  have hcomb :
      0 ≤ c * V_R * (1 - c * a⁻¹ ^ d + 3 * c * a⁻¹ ^ d * eps) +
        2 * a⁻¹ ^ d * C_f * c * (2 * (S_shell.card : ℝ) + c * W_ann) := by
    have h1 : 2 * c * ((S.card : ℝ) * a⁻¹ ^ d - (S.card : ℝ) * (a⁻¹ ^ d * eps) -
        (S_shell.card : ℝ) * (2 * a⁻¹ ^ d * C_f)) ≤
        2 * c * ∑ x ∈ S, ∫ y in Metric.ball (0 : E d) R, f (a • (y - x)) :=
      mul_le_mul_of_nonneg_left hSum_ge (by linarith)
    have h2 : c ^ 2 * (∫ x in Metric.ball (0 : E d) R,
        ∫ y in Metric.ball (0 : E d) R, f (a • (y - x))) ≤
        c ^ 2 * (V_R * a⁻¹ ^ d + V_R * (a⁻¹ ^ d * eps) + W_ann * (2 * a⁻¹ ^ d * C_f)) :=
      mul_le_mul_of_nonneg_left hDbl_le (sq_nonneg c)
    rw [hN_eq] at hQ h1
    nlinarith
  have hcVR_pos : 0 < c * V_R := mul_pos hc_pos hVR_pos
  have hdiv :
      c * a⁻¹ ^ d ≤ 1 + 3 * c * a⁻¹ ^ d * eps +
        2 * a⁻¹ ^ d * C_f * (2 * ((S_shell.card : ℝ) / V_R) + c * (W_ann / V_R)) := by
    have hcancel :
        c * V_R * (2 * a⁻¹ ^ d * C_f * (2 * ((S_shell.card : ℝ) / V_R) + c * (W_ann / V_R))) =
          2 * a⁻¹ ^ d * C_f * c * (2 * (S_shell.card : ℝ) + c * W_ann) := by
      have hV0 : V_R ≠ 0 := hVR_pos.ne'
      calc c * V_R * (2 * a⁻¹ ^ d * C_f * (2 * ((S_shell.card : ℝ) / V_R) + c * (W_ann / V_R)))
          = 2 * a⁻¹ ^ d * C_f * c * (2 * (V_R * ((S_shell.card : ℝ) / V_R)) +
              c * (V_R * (W_ann / V_R))) := by ring
        _ = 2 * a⁻¹ ^ d * C_f * c * (2 * (S_shell.card : ℝ) + c * W_ann) := by
            rw [mul_div_cancel₀ _ hV0, mul_div_cancel₀ _ hV0]
    have hstep :
        c * V_R * (c * a⁻¹ ^ d) ≤
          c * V_R * (1 + 3 * c * a⁻¹ ^ d * eps +
            2 * a⁻¹ ^ d * C_f * (2 * ((S_shell.card : ℝ) / V_R) + c * (W_ann / V_R))) := by
      linarith
    exact le_of_mul_le_mul_left hstep hcVR_pos
  have hterm_eps : 3 * c * a⁻¹ ^ d * eps ≤ η / 2 := by
    have heps_nn : 0 ≤ eps := integral_nonneg fun _ => abs_nonneg _
    have h1 : 3 * c * a⁻¹ ^ d * eps ≤ 3 * c_max * a⁻¹ ^ d * eps := by
      nlinarith [mul_nonneg ha_inv_pos.le heps_nn]
    exact h1.trans hM_eps
  have hterm_bnd :
      2 * a⁻¹ ^ d * C_f * (2 * ((S_shell.card : ℝ) / V_R) + c * (W_ann / V_R)) ≤ η / 2 := by
    have hshell_div : (S_shell.card : ℝ) / V_R ≤
        (((R + 1) ^ d - (R - M - 1) ^ d) / R ^ d) / (volume (Metric.ball (0 : E d) 1)).toReal := by
      rw [hVR_eq, div_div, div_le_div_iff_of_pos_right (by positivity)]
      exact hShell_card
    have hann_nn : 0 ≤ (R ^ d - (R - M) ^ d) / R ^ d := by
      refine div_nonneg (sub_nonneg.mpr ?_) (pow_nonneg hR_pos.le d)
      exact pow_le_pow_left₀ (by linarith) (by linarith) d
    have h2 : 2 * ((S_shell.card : ℝ) / V_R) + c * (W_ann / V_R) ≤
        2 * (((R + 1) ^ d - (R - M - 1) ^ d) / R ^ d) / (volume (Metric.ball (0 : E d) 1)).toReal +
          c_max * ((R ^ d - (R - M) ^ d) / R ^ d) := by
      rw [show W_ann / V_R = (R ^ d - (R - M) ^ d) / R ^ d from hann_vol]
      have h2a : 2 * ((S_shell.card : ℝ) / V_R) ≤
          2 * (((R + 1) ^ d - (R - M - 1) ^ d) / R ^ d) /
            (volume (Metric.ball (0 : E d) 1)).toReal := by
        calc 2 * ((S_shell.card : ℝ) / V_R)
            ≤ 2 * ((((R + 1) ^ d - (R - M - 1) ^ d) / R ^ d) /
                (volume (Metric.ball (0 : E d) 1)).toReal) := by gcongr
          _ = _ := by ring
      have h2b : c * ((R ^ d - (R - M) ^ d) / R ^ d) ≤
          c_max * ((R ^ d - (R - M) ^ d) / R ^ d) := by gcongr
      linarith
    have h3 : 2 * a⁻¹ ^ d * C_f * (2 * ((S_shell.card : ℝ) / V_R) + c * (W_ann / V_R)) ≤
        bnd R := mul_le_mul_of_nonneg_left h2 (by positivity)
    exact h3.trans hbnd_lt.le
  have hc_final : c * a⁻¹ ^ d ≤ 1 + η := by linarith
  have ha_pow_pos : 0 < a ^ d := pow_pos ha d
  calc c = c * a⁻¹ ^ d * a ^ d := by
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ ha.ne', one_pow, mul_one]
    _ ≤ (1 + η) * a ^ d := by gcongr
    _ = a ^ d * (1 + η) := mul_comm _ _

/-- **Cohn–Elkies density upper bound for an individual packing.**
If `f : 𝓢(ℝᵈ, ℝ)` satisfies `IsCohnElkiesTestFunction r f` with `r > 0`, then every unit-sphere
packing `X ⊆ ℝᵈ` has density at most `(r / 2)ᵈ · vol(B₁(0))`. -/
theorem density_le_of_cohnElkies {X : Set (E d)} (hX : IsPacking X)
    {r : ℝ} (hr : 0 < r) {f : 𝓢(E d, ℝ)} (hf : IsCohnElkiesTestFunction r f) :
    density X ≤ (r / 2) ^ d * (volume (Metric.ball (0 : E d) 1)).toReal := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hV1_pos : 0 < (volume (Metric.ball (0 : E d) 1)).toReal := volume_unitBall_toReal_pos d
  have hbase_pos : 0 < (r / 2) ^ d * (volume (Metric.ball (0 : E d) 1)).toReal := by positivity
  let η : ℝ := min (ε / (3 * ((r / 2) ^ d * (volume (Metric.ball (0 : E d) 1)).toReal))) 1
  have hη : 0 < η := lt_min (by positivity) one_pos
  have hev_card : ∀ᶠ R : ℝ in atTop,
      ∀ (S : Finset (E d)), (S : Set (E d)) = X ∩ Metric.ball (0 : E d) (R + 1) →
        (S.card : ℝ) / (volume (Metric.ball (0 : E d) (R + 1))).toReal ≤ (r / 2) ^ d * (1 + η) :=
    (tendsto_id.atTop_add tendsto_const_nhds).eventually (eventually_card_div_vol_le hX hr hf hη)
  have hratio_lim : Tendsto (fun R : ℝ => ((R + 1) / R) ^ d) atTop (𝓝 1) := by
    have h1 : Tendsto (fun R : ℝ => (1 : ℝ) + 1 / R) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    simpa using (h1.pow d).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      congr 1
      field_simp [hR.ne'])
  have hev_ratio := hratio_lim.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + η))
  refine limsup_le_of_le (isCoboundedUnder_coveredFraction X) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hev_card, hev_ratio] with R hR hcard hrat
  have hfin := finite_inter_ball_of_isPacking hX (R + 1)
  let S : Finset (E d) := hfin.toFinset
  have hS : (S : Set (E d)) = X ∩ Metric.ball (0 : E d) (R + 1) := hfin.coe_toFinset
  have hcf := coveredFraction_le_card_div S hS
  have hcd := hcard S hS
  have hV1 : (volume (Metric.ball (0 : E d) (R + 1))).toReal =
      ((R + 1) / R) ^ d * (volume (Metric.ball (0 : E d) R)).toReal := by
    rw [volume_ball_toReal_eq_pow_mul (by linarith : (0 : ℝ) < R + 1),
      volume_ball_toReal_eq_pow_mul hR, div_pow]
    field_simp [(pow_pos hR d).ne']
  have hVR_pos : 0 < (volume (Metric.ball (0 : E d) R)).toReal := by
    rw [volume_ball_toReal_eq_pow_mul hR]; positivity
  have hstep : (S.card : ℝ) / (volume (Metric.ball (0 : E d) R)).toReal =
      ((S.card : ℝ) / (volume (Metric.ball (0 : E d) (R + 1))).toReal) * ((R + 1) / R) ^ d := by
    rw [hV1]
    field_simp [hVR_pos.ne', (pow_pos (div_pos (by linarith) hR) d).ne']
  have hprod_le : (1 + η) * (1 + η) ≤ 1 + 3 * η := by
    have hη1 : η ≤ 1 := min_le_right _ _
    nlinarith
  have hηε : 3 * η * ((r / 2) ^ d * (volume (Metric.ball (0 : E d) 1)).toReal) ≤ ε := by
    have hη2 : η ≤ ε / (3 * ((r / 2) ^ d * (volume (Metric.ball (0 : E d) 1)).toReal)) :=
      min_le_left _ _
    calc 3 * η * ((r / 2) ^ d * (volume (Metric.ball (0 : E d) 1)).toReal)
        = η * (3 * ((r / 2) ^ d * (volume (Metric.ball (0 : E d) 1)).toReal)) := by ring
      _ ≤ (ε / (3 * ((r / 2) ^ d * (volume (Metric.ball (0 : E d) 1)).toReal))) *
            (3 * ((r / 2) ^ d * (volume (Metric.ball (0 : E d) 1)).toReal)) := by gcongr
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hrat_le : ((R + 1) / R) ^ d ≤ 1 + η := hrat.le
  calc coveredFraction X R
      ≤ (S.card : ℝ) / (volume (Metric.ball (0 : E d) R)).toReal *
          (volume (Metric.ball (0 : E d) 1)).toReal := by
        simpa [mul_div_right_comm] using hcf
    _ = ((S.card : ℝ) / (volume (Metric.ball (0 : E d) (R + 1))).toReal) *
          ((R + 1) / R) ^ d * (volume (Metric.ball (0 : E d) 1)).toReal := by rw [hstep]
    _ ≤ ((r / 2) ^ d * (1 + η)) * (1 + η) * (volume (Metric.ball (0 : E d) 1)).toReal := by
        gcongr
    _ = (r / 2) ^ d * (volume (Metric.ball (0 : E d) 1)).toReal * ((1 + η) * (1 + η)) := by ring
    _ ≤ (r / 2) ^ d * (volume (Metric.ball (0 : E d) 1)).toReal * (1 + 3 * η) := by gcongr
    _ = (r / 2) ^ d * (volume (Metric.ball (0 : E d) 1)).toReal +
          3 * η * ((r / 2) ^ d * (volume (Metric.ball (0 : E d) 1)).toReal) := by ring
    _ ≤ (r / 2) ^ d * (volume (Metric.ball (0 : E d) 1)).toReal + ε := by linarith

/-- **Cohn–Elkies Linear Programming Bound (Cohn–Elkies 2003, Theorem 3.1).**
For every dimension `d` and radius `r > 0`, the existence of a Cohn–Elkies test function
`f : 𝓢(ℝᵈ, ℝ)` implies `optimalPackingDensity d ≤ (r / 2)ᵈ · vol(B₁(0))`. -/
theorem optimalPackingDensity_le_of_cohnElkies {r : ℝ} (hr : 0 < r)
    {f : 𝓢(E d, ℝ)} (hf : IsCohnElkiesTestFunction r f) :
    optimalPackingDensity d ≤ (r / 2) ^ d * (volume (Metric.ball (0 : E d) 1)).toReal := by
  refine csSup_le (nonempty_packingDensities d) ?_
  rintro δ ⟨X, hX, rfl⟩
  exact density_le_of_cohnElkies hX hr hf

/-- Even-dimension specialization of the Cohn–Elkies linear programming upper bound:
`optimalPackingDensity (2 * k) ≤ (r / 2)^(2 * k) * (π^k / k!)` for `k ≥ 1`. -/
theorem optimalPackingDensity_le_of_cohnElkies_even {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : 0 < r)
    {f : 𝓢(E (2 * k), ℝ)} (hf : IsCohnElkiesTestFunction r f) :
    optimalPackingDensity (2 * k) ≤ (r / 2) ^ (2 * k) * (Real.pi ^ k / (k.factorial : ℝ)) := by
  simpa [volume_unitBall_toReal_even k hk] using optimalPackingDensity_le_of_cohnElkies hr hf

end CohnElkiesUpper

/-! ### Section 3: General lattice packing lower bound -/

section LatticeLower

variable {d : ℕ}

/-- Volume of the standard Euclidean fundamental cube `[0, 1)ᵈ` in `ℝᵈ` equals `1`. -/
theorem volume_fundamentalDomain_stdBasis (d : ℕ) :
    volume (ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin d) ℝ).toBasis) = 1 := by
  rw [show ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin d) ℝ).toBasis =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin d))) by
        ext x
        simp [ZSpan.mem_fundamentalDomain, EuclideanSpace.basisFun_toBasis]]
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (ZSpan.fundamentalDomain_measurableSet _).nullMeasurableSet,
    ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
  simp [Real.volume_Ico]

/-- Volume of `ZSpan.fundamentalDomain b` in `ℝᵈ` equals `|det b|` with respect to the standard
orthonormal basis. -/
theorem volume_fundamentalDomain_euclidean (b : Module.Basis (Fin d) ℝ (E d)) :
    volume (ZSpan.fundamentalDomain b) =
      ENNReal.ofReal |(EuclideanSpace.basisFun (Fin d) ℝ).toBasis.det b| := by
  rw [ZSpan.measure_fundamentalDomain b volume (EuclideanSpace.basisFun (Fin d) ℝ).toBasis,
    volume_fundamentalDomain_stdBasis, mul_one]

/-- A lattice `span ℤ (range b)` whose nonzero vectors have norm at least `2` is a unit-sphere
packing. -/
theorem isPacking_of_lattice_min_norm (b : Module.Basis (Fin d) ℝ (E d))
    (hmin : ∀ v ∈ Submodule.span ℤ (Set.range b), v ≠ 0 → (2 : ℝ) ≤ ‖v‖) :
    IsPacking (Submodule.span ℤ (Set.range b) : Set (E d)) := by
  refine isPacking_of_two_le_norm_sub fun x hx y hy hxy => ?_
  exact hmin (x - y) (Submodule.sub_mem _ hx hy) (sub_ne_zero.mpr hxy)

/-- **Lattice packing density lower bound.**
If `b : Basis (Fin d) ℝ (ℝᵈ)` spans a lattice whose nonzero vectors all have Euclidean norm
at least `2`, then the lattice has packing density at least `vol(B₁(0)) / |det b|`. -/
theorem density_lattice_ge (b : Module.Basis (Fin d) ℝ (E d))
    (hmin : ∀ v ∈ Submodule.span ℤ (Set.range b), v ≠ 0 → (2 : ℝ) ≤ ‖v‖) :
    (volume (Metric.ball (0 : E d) 1)).toReal /
        |(EuclideanSpace.basisFun (Fin d) ℝ).toBasis.det b| ≤
      density (Submodule.span ℤ (Set.range b) : Set (E d)) := by
  let L : Submodule ℤ (E d) := Submodule.span ℤ (Set.range b)
  let F : Set (E d) := ZSpan.fundamentalDomain b
  have hPack : IsPacking (L : Set (E d)) := isPacking_of_lattice_min_norm b hmin
  let b₀ : Module.Basis (Fin d) ℝ (E d) := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let D : ℝ := |b₀.det b|
  have hD_ne : b₀.det b ≠ 0 := by
    rw [Module.Basis.det_apply]
    intro h0
    have hmul : (b₀.toMatrix b * b.toMatrix b₀).det = 1 := by
      rw [b₀.toMatrix_mul_toMatrix_flip b, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at hmul
    exact zero_ne_one hmul
  have hD_pos : 0 < D := abs_pos.mpr hD_ne
  have hvolF : volume F = ENNReal.ofReal D := volume_fundamentalDomain_euclidean b
  -- Bound the norm on F by K = ∑ i, ‖b i‖
  let K : ℝ := ∑ i : Fin d, ‖b i‖
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hF_bound : ∀ z ∈ F, ‖z‖ ≤ K := by
    intro z hz
    have hrep := (b.sum_repr z).symm
    rw [hrep]
    calc ‖∑ i : Fin d, b.repr z i • b i‖
        ≤ ∑ i : Fin d, ‖b.repr z i • b i‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, |b.repr z i| * ‖b i‖ := by simp [norm_smul]
      _ ≤ ∑ i : Fin d, 1 * ‖b i‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi := (ZSpan.mem_fundamentalDomain b).mp hz i
          have habs : |b.repr z i| ≤ 1 := abs_le.mpr ⟨by linarith [hi.1], hi.2.le⟩
          exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)
      _ = K := by simp [K]
  -- Lower bound coveredFraction L R for R > K + 1
  have hcf_ge : ∀ R : ℝ, K + 1 < R →
      ((R - K - 1) / R) ^ d * ((volume (Metric.ball (0 : E d) 1)).toReal / D) ≤
        coveredFraction (L : Set (E d)) R := by
    intro R hR
    have hR_pos : 0 < R := by linarith
    have hfin := finite_inter_ball_of_isPacking hPack (R - 1)
    let S : Finset (E d) := hfin.toFinset
    have hS : (S : Set (E d)) = (L : Set (E d)) ∩ Metric.ball (0 : E d) (R - 1) :=
      hfin.coe_toFinset
    -- Step 1: ⋃_{v ∈ S} (v + F) covers B_{R - K - 1}(0)
    have hcov : Metric.ball (0 : E d) (R - K - 1) ⊆ ⋃ v ∈ S, (fun z => v + z) '' F := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      let v : E d := (ZSpan.floor b x : E d)
      let z : E d := ZSpan.fract b x
      have hvL : v ∈ L := (ZSpan.floor b x).2
      have hzF : z ∈ F := ZSpan.fract_mem_fundamentalDomain b x
      have hvz : v + z = x := by simp [v, z, ZSpan.fract]
      have hv_norm : ‖v‖ < R - 1 := by
        have hzK := hF_bound z hzF
        have htri : ‖v‖ = ‖x - z‖ := by rw [← hvz, add_sub_cancel_right]
        rw [htri]
        calc ‖x - z‖ ≤ ‖x‖ + ‖z‖ := norm_sub_le _ _
          _ < (R - K - 1) + K := add_lt_add_of_lt_of_le hx hzK
          _ = R - 1 := by ring
      have hvS : v ∈ S := Finset.mem_coe.mp (hS.symm ▸ ⟨hvL, by
        simpa [Metric.mem_ball, dist_zero_right] using hv_norm⟩)
      exact Set.mem_biUnion hvS ⟨z, hzF, hvz⟩
    -- Step 2: vol(B_{R-K-1}) ≤ #S * D
    have hcard_ge : (volume (Metric.ball (0 : E d) (R - K - 1))).toReal ≤ (S.card : ℝ) * D := by
      have hmeas : volume (Metric.ball (0 : E d) (R - K - 1)) ≤
          (S.card : ℝ≥0∞) * ENNReal.ofReal D := by
        calc volume (Metric.ball (0 : E d) (R - K - 1))
            ≤ volume (⋃ v ∈ S, (fun z => v + z) '' F) := measure_mono hcov
          _ ≤ ∑ v ∈ S, volume ((fun z => v + z) '' F) := measure_biUnion_finset_le S _
          _ = ∑ _ ∈ S, volume F := by
              refine Finset.sum_congr rfl fun v _ => ?_
              simp [Set.image_add_left]
          _ = (S.card : ℝ≥0∞) * ENNReal.ofReal D := by simp [hvolF]
      have hto := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) hmeas
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hD_pos.le] at hto
    -- Step 3: For v ∈ S, B_1(v) ⊆ (⋃_{x ∈ L} B_1(x)) ∩ B_R(0) and pairwise disjoint
    have hdisj : (S : Set (E d)).PairwiseDisjoint (fun v => Metric.ball v 1) := by
      intro x hx y hy hxy
      exact hPack (hS ▸ hx).1 (hS ▸ hy).1 hxy
    have hballs_sub : (⋃ v ∈ S, Metric.ball v 1) ⊆
        (⋃ x ∈ (L : Set (E d)), Metric.ball x 1) ∩ Metric.ball (0 : E d) R := by
      refine Set.iUnion₂_subset fun v hv => ?_
      have hv_mem : v ∈ (L : Set (E d)) ∩ Metric.ball (0 : E d) (R - 1) :=
        hS ▸ Finset.mem_coe.mpr hv
      refine Set.subset_inter
        (Set.subset_biUnion_of_mem (u := fun x => Metric.ball x 1) hv_mem.1) ?_
      intro z hz
      have hvB : ‖v‖ < R - 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hv_mem.2
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hz
      calc ‖z‖ = ‖(z - v) + v‖ := by abel_nf
        _ ≤ ‖z - v‖ + ‖v‖ := norm_add_le _ _
        _ < 1 + (R - 1) := add_lt_add hz hvB
        _ = R := by ring
    have hvol_cov : (S.card : ℝ) * (volume (Metric.ball (0 : E d) 1)).toReal ≤
        (volume ((⋃ x ∈ (L : Set (E d)), Metric.ball x 1) ∩ Metric.ball (0 : E d) R)).toReal := by
      have hbi : volume (⋃ v ∈ S, Metric.ball v 1) =
          (S.card : ℝ≥0∞) * volume (Metric.ball (0 : E d) 1) := by
        rw [measure_biUnion_finset hdisj fun _ _ => measurableSet_ball]
        simp [Measure.addHaar_ball_center volume _ 1]
      have hfin_cov :
          volume ((⋃ x ∈ (L : Set (E d)), Metric.ball x 1) ∩ Metric.ball (0 : E d) R) ≠ ⊤ :=
        ne_top_of_le_ne_top measure_ball_ne_top (measure_mono Set.inter_subset_right)
      have hto := ENNReal.toReal_mono hfin_cov (hbi ▸ measure_mono hballs_sub)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hto
    -- Step 4: Combine into coveredFraction L R
    unfold coveredFraction
    have hV1_pos : 0 < (volume (Metric.ball (0 : E d) 1)).toReal := volume_unitBall_toReal_pos d
    have hVR_pos : 0 < (volume (Metric.ball (0 : E d) R)).toReal := by
      rw [volume_ball_toReal_eq_pow_mul hR_pos]; positivity
    have hcard_div : (volume (Metric.ball (0 : E d) (R - K - 1))).toReal / D ≤ (S.card : ℝ) :=
      (div_le_iff₀ hD_pos).mpr hcard_ge
    calc ((R - K - 1) / R) ^ d * ((volume (Metric.ball (0 : E d) 1)).toReal / D)
        = (volume (Metric.ball (0 : E d) (R - K - 1))).toReal / D *
            (volume (Metric.ball (0 : E d) 1)).toReal /
            (volume (Metric.ball (0 : E d) R)).toReal := by
          rw [volume_ball_toReal_eq_pow_mul (by linarith : (0 : ℝ) < R - K - 1),
            volume_ball_toReal_eq_pow_mul hR_pos, div_pow]
          field_simp [hD_pos.ne', hV1_pos.ne', (pow_pos hR_pos d).ne']
      _ ≤ (S.card : ℝ) * (volume (Metric.ball (0 : E d) 1)).toReal /
            (volume (Metric.ball (0 : E d) R)).toReal := by gcongr
      _ ≤ (volume ((⋃ x ∈ (L : Set (E d)), Metric.ball x 1) ∩ Metric.ball (0 : E d) R)).toReal /
            (volume (Metric.ball (0 : E d) R)).toReal := by gcongr
  -- Take R → ∞ via le_limsup_of_le
  have hlim : Tendsto (fun R : ℝ =>
      ((R - K - 1) / R) ^ d * ((volume (Metric.ball (0 : E d) 1)).toReal / D))
      atTop (𝓝 ((volume (Metric.ball (0 : E d) 1)).toReal / D)) := by
    have h1 : Tendsto (fun R : ℝ => (1 : ℝ) - (K + 1) / R) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    have h2 : Tendsto (fun R : ℝ => ((R - K - 1) / R) ^ d) atTop (𝓝 1) := by
      simpa using (h1.pow d).congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        congr 1
        field_simp [hR.ne']
        ring)
    simpa using h2.mul_const ((volume (Metric.ball (0 : E d) 1)).toReal / D)
  refine le_limsup_of_le (isBoundedUnder_coveredFraction (L : Set (E d))) fun b hb => ?_
  have hle_ev : ∀ᶠ R : ℝ in atTop,
      ((R - K - 1) / R) ^ d * ((volume (Metric.ball (0 : E d) 1)).toReal / D) ≤ b := by
    filter_upwards [eventually_gt_atTop (K + 1), hb] with R hR hRb
    exact (hcf_ge R hR).trans hRb
  exact le_of_tendsto hlim hle_ev

/-- **Optimal sphere-packing density lower bound from a lattice basis.**
Any `ℝ`-basis `b` of `ℝᵈ` whose `ℤ`-span has minimal nonzero Euclidean norm at least `2` gives
`vol(B₁(0)) / |det b| ≤ optimalPackingDensity d`. -/
theorem optimalPackingDensity_ge_of_lattice (b : Module.Basis (Fin d) ℝ (E d))
    (hmin : ∀ v ∈ Submodule.span ℤ (Set.range b), v ≠ 0 → (2 : ℝ) ≤ ‖v‖) :
    (volume (Metric.ball (0 : E d) 1)).toReal /
        |(EuclideanSpace.basisFun (Fin d) ℝ).toBasis.det b| ≤
      optimalPackingDensity d := by
  refine (density_lattice_ge b hmin).trans ?_
  exact le_csSup (bddAbove_packingDensities d)
    ⟨(Submodule.span ℤ (Set.range b) : Set (E d)), isPacking_of_lattice_min_norm b hmin, rfl⟩

/-- Even-dimension specialization of the lattice packing lower bound:
`(π^k / k!) / |det b| ≤ optimalPackingDensity (2 * k)` for `k ≥ 1`. -/
theorem optimalPackingDensity_ge_of_lattice_even {k : ℕ} (hk : 0 < k)
    (b : Module.Basis (Fin (2 * k)) ℝ (E (2 * k)))
    (hmin : ∀ v ∈ Submodule.span ℤ (Set.range b), v ≠ 0 → (2 : ℝ) ≤ ‖v‖) :
    (Real.pi ^ k / (k.factorial : ℝ)) /
        |(EuclideanSpace.basisFun (Fin (2 * k)) ℝ).toBasis.det b| ≤
      optimalPackingDensity (2 * k) := by
  simpa [volume_unitBall_toReal_even k hk] using optimalPackingDensity_ge_of_lattice b hmin

end LatticeLower

end MathlibExt.Geometry.CohnElkiesBound
