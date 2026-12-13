/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCCoverAndClusterCrossings

/-!
# Per-exterior ball mixing by Paley–Zygmund (P35-C21c)

Wave 33 packet P35-C21c, on #161 (`ADCCoverAndClusterCrossings`). Core 3b of the ADC triviality
programme is #158's named Prop `InfVol4BallInterMixing2`: for most exterior pairs `a` of the ball
`B(u, r_{i+1})`, the crossing clusters of the two interior currents meet in the buffer
`[r_i, r_{i+1})` with weight `≥ c₁ Z_a`. This file attacks it through the intersection count of
a window `W`,

  `N_W(b₁, b₂) = #{v ∈ W : v is on a crossing cluster of b₁ and on one of b₂}`.

## A. Paley–Zygmund for an event (any weight)

* `wInt_paley_zygmund_event`: if `N > 0` forces `E`, then `Z[N]² ≤ Z[E] · Z[N²]`.
* `wInt_event_lower_of_moments`: `m Z ≤ Z[N]` and `Z[N²] ≤ K m² Z` give `Z / K ≤ Z[E]`.
* `pz_mass_forced`: for an integer count the same two bounds force `1 ≤ K m` whenever `Z > 0`.
  So the window mean `m` cannot go to `0`: on fixed `[t, t⁴)` sub-annuli whose bubble tends to
  `0` (the planner's `log log` example) the moment form is unsatisfiable, and the window must be
  chosen with mass `≥ 1/K`. Section D builds such windows.

## B. The intersection count (any finite graph)

* `interCount`, `bufCrossInter_of_interCount_pos`: `N_W > 0` is a witness of `BufCrossInter`.
* `interCount_sq_eq`: `N_W² = Σ_{v,w ∈ W} 1[v, w ∈ X(b₁)] 1[v, w ∈ X(b₂)]`.
* `inPairW2_eq_prodW`: given the exterior pair, the interior pair weight is a product of two
  single-current weights (sources `∂a₁ ∆ A`, `∂a₂ ∆ B`), so
  `Z_a[N_W] = Σ_v Z¹[v ∈ X] Z²[v ∈ X]` (`wInt_inPairW2_interCount`) and
  `Z_a[N_W²] = Σ_{v,w} Z¹[v, w ∈ X] Z²[v, w ∈ X]` (`wInt_inPairW2_interCount_sq`).
  The two currents do not interact inside the ball once the exterior is fixed.

## C. The mixing Prop from moments (0 Props beyond the named moment inputs)

* Named Prop `InfVol4BallPZMoments2`: the first and second moment of `N_W` on a good set
  `MixGood` of exteriors, `m Z_a ≤ Z_a[N_W]` and `Z_a[N_W²] ≤ K m² Z_a`, with bad weight `δ_mix`.
* `ballInterMixing2_of_pzMoments`: it gives `InfVol4BallInterMixing2` with `c₁ = 1/K`, `ε₁ = 0`.
* Named Prop `InfVol4BallCrossVertUniform`: the minimal single-current input. For every exterior
  current and far source, one-point crossing weights are `≥ g(v) Z` and two-point crossing weights
  `≤ h(v, w) Z`, uniformly in the boundary sources. `pzMoments2_of_crossVertUniform`: with
  `m = Σ_W g²` and `Σ_{W²} h² ≤ K m²` it gives the moment Prop with `MixGood = all`, `δ_mix = 0`.
* `adc_4d_block_wick_two_branch_summed5_of_pzMoments`: #161's headline with the mixing input
  replaced by the moment Prop.

## D. Adaptive bubble windows

* `pzWinHi t`: the least `w > t²` with `B([t², w)) ≥ 1` (it exists when `G ∉ ℓ²`);
  `pzSubNext t = pzWinHi(t)⁴ + 1`. `pzSubNext_spec`: the window `[t², pzWinHi t)` lies inside
  `[t², t_{i+1}^{1/4})`, carries bubble `≥ 1`, and `t_{i+1} ≥ t⁴ + 1`.

## Numerics before Lean (`num/mix.c`, handoff folder)

Exact enumeration on polar balls (centre `u`, `RM` rings of `L` angles, sources `{u} ∪ S` with
`S` any odd subset of the outer ring): for every pair `(S₁, S₂)` the law of the crossing masks
was computed exactly. Over 20 configurations (5 geometries, `β ∈ {0.15, 0.3, 0.6, 1.0}`),
`PZ ≤ P[N_W > 0] ≤ P[Inter]` held for every source pair, and the planted wrong second moment
`E[N²]/2` violated `PZ ≤ P[N_W > 0]` on every pair. The worst source pair for `P[Inter]` was
always a pair of single sources; a multi-source `S` had one-point crossing probability between the
smallest and the largest of its singletons (`min p_S / min_s p_s ≥ 1.0019` on every row).

## What is not proved

* `InfVol4BallPZMoments2` / `InfVol4BallCrossVertUniform` themselves (Core 3b).
* Core 3a, `InfVol4InterClusterTwoCrossings2`: numerics only (handoff), no Lean here.
-/

@[expose] public section

open Filter Finset Topology
open scoped symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Sharpness.FluxEdgeCopy
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-! ## A. Paley–Zygmund for an event -/

section PZ

variable {Ω : Type*}

/-- **Paley–Zygmund for an event:** if `N > 0` forces `E`, then `Z[N]² ≤ Z[E] · Z[N²]`. -/
theorem wInt_paley_zygmund_event {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    {N : Ω → ℝ} {C : ℝ} (hN0 : ∀ ω, 0 ≤ N ω) (hNC : ∀ ω, N ω ≤ C) (E : Ω → Prop)
    [DecidablePred E] (hE : ∀ ω, 0 < N ω → E ω) :
    wInt w N ^ 2 ≤ wInt w (fun ω => if E ω then 1 else 0) * wInt w (fun ω => N ω ^ 2) := by
  have hb0 : ∀ ω, |(if 0 < N ω then (1 : ℝ) else 0)| ≤ 1 := fun ω => by split_ifs <;> simp
  have hbE : ∀ ω, |(if E ω then (1 : ℝ) else 0)| ≤ 1 := fun ω => by split_ifs <;> simp
  have hb1 : ∀ ω, |N ω| ≤ |C| := fun ω => by
    rw [abs_of_nonneg (hN0 ω)]; exact (hNC ω).trans (le_abs_self C)
  have hb2 : ∀ ω, |N ω ^ 2| ≤ C ^ 2 := fun ω => by
    rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hN0 ω) (hNC ω) 2
  have hs0 := summable_mul_of_abs_le hw hw0 hb0
  have hsE := summable_mul_of_abs_le hw hw0 hbE
  have hs1 := summable_mul_of_abs_le hw hw0 hb1
  have hs2 := summable_mul_of_abs_le hw hw0 hb2
  have hpz := tsum_paley_zygmund_mul hw0 hN0 hs0 hs1 hs2
  have hle : ∑' ω, w ω * (if 0 < N ω then (1 : ℝ) else 0) ≤
      ∑' ω, w ω * (if E ω then (1 : ℝ) else 0) := by
    refine hs0.tsum_le_tsum (fun ω => ?_) hsE
    refine mul_le_mul_of_nonneg_left ?_ (hw0 ω)
    by_cases h : 0 < N ω
    · simp [h, hE ω h]
    · simp only [h, ↓reduceIte]; split_ifs <;> norm_num
  have hM2 : 0 ≤ ∑' ω, w ω * N ω ^ 2 := tsum_nonneg fun ω => mul_nonneg (hw0 ω) (sq_nonneg _)
  unfold wInt
  exact hpz.trans (mul_le_mul_of_nonneg_right hle hM2)

/-- **The event bound from two moments:** `m Z ≤ Z[N]` and `Z[N²] ≤ K m² Z` give
`Z / K ≤ Z[E]`. -/
theorem wInt_event_lower_of_moments {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    {N : Ω → ℝ} {C : ℝ} (hN0 : ∀ ω, 0 ≤ N ω) (hNC : ∀ ω, N ω ≤ C) (E : Ω → Prop)
    [DecidablePred E] (hE : ∀ ω, 0 < N ω → E ω) {m K : ℝ} (hm : 0 < m) (hK : 0 < K)
    (h1 : m * wInt w (fun _ => 1) ≤ wInt w N)
    (h2 : wInt w (fun ω => N ω ^ 2) ≤ K * m ^ 2 * wInt w (fun _ => 1)) :
    (1 / K) * wInt w (fun _ => 1) ≤ wInt w (fun ω => if E ω then 1 else 0) := by
  set Z := wInt w (fun _ => 1)
  set P := wInt w (fun ω => if E ω then 1 else 0)
  have hZ0 : 0 ≤ Z := tsum_nonneg fun ω => mul_nonneg (hw0 ω) zero_le_one
  have hP0 : 0 ≤ P :=
    tsum_nonneg fun ω => mul_nonneg (hw0 ω) (by dsimp only; split_ifs <;> norm_num)
  have hpz := wInt_paley_zygmund_event hw hw0 hN0 hNC E hE
  have hmZ : 0 ≤ m * Z := mul_nonneg hm.le hZ0
  have hsq : (m * Z) ^ 2 ≤ wInt w N ^ 2 := pow_le_pow_left₀ hmZ h1 2
  have hkey : (m * Z) ^ 2 ≤ P * (K * m ^ 2 * Z) :=
    hsq.trans (hpz.trans (mul_le_mul_of_nonneg_left h2 hP0))
  rcases hZ0.eq_or_lt with hZ | hZ
  · rw [← hZ, mul_zero]; exact hP0
  · have hm2Z : 0 < m ^ 2 * Z := mul_pos (pow_pos hm 2) hZ
    have h3 : m ^ 2 * Z * Z ≤ m ^ 2 * Z * (K * P) := by nlinarith
    have h4 : Z ≤ K * P := le_of_mul_le_mul_left h3 hm2Z
    rw [one_div, inv_mul_le_iff₀ hK]
    exact h4

/-- **The window mass is forced (0 Props):** for an integer count, `m Z ≤ Z[N]` and
`Z[N²] ≤ K m² Z` with `Z > 0` force `1 ≤ K m`, since `N ≤ N²`. -/
theorem pz_mass_forced {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    {N : Ω → ℕ} {C : ℕ} (hNC : ∀ ω, N ω ≤ C) {m K : ℝ} (hm : 0 < m)
    (h1 : m * wInt w (fun _ => 1) ≤ wInt w (fun ω => (N ω : ℝ)))
    (h2 : wInt w (fun ω => (N ω : ℝ) ^ 2) ≤ K * m ^ 2 * wInt w (fun _ => 1))
    (hZ : 0 < wInt w (fun _ => 1)) : 1 ≤ K * m := by
  have hb1 : ∀ ω, |(N ω : ℝ)| ≤ C := fun ω => by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hNC ω
  have hb2 : ∀ ω, |(N ω : ℝ) ^ 2| ≤ (C : ℝ) ^ 2 := fun ω => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hNC ω) 2
  have hs1 := summable_mul_of_abs_le hw hw0 hb1
  have hs2 := summable_mul_of_abs_le hw hw0 hb2
  have hNN : wInt w (fun ω => (N ω : ℝ)) ≤ wInt w (fun ω => (N ω : ℝ) ^ 2) := by
    refine hs1.tsum_le_tsum (fun ω => mul_le_mul_of_nonneg_left ?_ (hw0 ω)) hs2
    have : N ω ≤ N ω ^ 2 := by
      rcases Nat.eq_zero_or_pos (N ω) with h | h
      · simp [h]
      · rw [sq]; exact Nat.le_mul_of_pos_left _ h
    dsimp only
    exact_mod_cast this
  have hmZ : 0 < m * wInt w (fun _ => 1) := mul_pos hm hZ
  have h3 : m * wInt w (fun _ => 1) * 1 ≤ m * wInt w (fun _ => 1) * (K * m) := by
    nlinarith [h1.trans (hNN.trans h2)]
  exact le_of_mul_le_mul_left h3 hmZ

end PZ

/-! ## B. The intersection count and the product structure (any finite graph) -/

section Count

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- **The window intersection count** `N_W(m₁, m₂)`: the vertices of `W` on a buffer crossing
cluster of `m₁` and on one of `m₂`. -/
noncomputable def interCount (Pin Pext : Sym2 V → Prop) [DecidablePred Pin]
    [DecidablePred Pext] (W : Finset V) (m₁ m₂ : ↥G.edgeFinset → ℕ) : ℕ :=
  (W.filter fun v => BufCrossVert G Pin Pext m₁ v ∧ BufCrossVert G Pin Pext m₂ v).card

lemma interCount_le_card (Pin Pext : Sym2 V → Prop) [DecidablePred Pin] [DecidablePred Pext]
    (W : Finset V) (m₁ m₂ : ↥G.edgeFinset → ℕ) : interCount G Pin Pext W m₁ m₂ ≤ W.card := by
  classical
  unfold interCount
  exact card_filter_le _ _

/-- **`N_W > 0` witnesses the intersection event** (deterministic). -/
theorem bufCrossInter_of_interCount_pos {Pin Pext : Sym2 V → Prop} [DecidablePred Pin]
    [DecidablePred Pext] {W : Finset V} {m₁ m₂ : ↥G.edgeFinset → ℕ}
    (h : 0 < interCount G Pin Pext W m₁ m₂) : BufCrossInter G Pin Pext m₁ m₂ := by
  classical
  unfold interCount at h
  obtain ⟨v, hv⟩ := card_pos.1 h
  exact ⟨v, (mem_filter.1 hv).2⟩

open Classical in
/-- `N_W = Σ_{v ∈ W} 1[v ∈ X(m₁)] 1[v ∈ X(m₂)]`. -/
lemma interCount_eq_sum (Pin Pext : Sym2 V → Prop) [DecidablePred Pin] [DecidablePred Pext]
    (W : Finset V) (m₁ m₂ : ↥G.edgeFinset → ℕ) :
    (interCount G Pin Pext W m₁ m₂ : ℝ) = ∑ v ∈ W,
      (if BufCrossVert G Pin Pext m₁ v then (1 : ℝ) else 0) *
        (if BufCrossVert G Pin Pext m₂ v then (1 : ℝ) else 0) := by
  unfold interCount
  rw [natCast_card_filter]
  refine sum_congr rfl fun v _ => ?_
  split_ifs <;> simp_all

open Classical in
/-- **`N_W²` as a two-point sum:** `N_W² = Σ_{v,w ∈ W} 1[v, w ∈ X(m₁)] 1[v, w ∈ X(m₂)]`. -/
lemma interCount_sq_eq (Pin Pext : Sym2 V → Prop) [DecidablePred Pin] [DecidablePred Pext]
    (W : Finset V) (m₁ m₂ : ↥G.edgeFinset → ℕ) :
    (interCount G Pin Pext W m₁ m₂ : ℝ) ^ 2 = ∑ p ∈ W ×ˢ W,
      (if BufCrossVert G Pin Pext m₁ p.1 ∧ BufCrossVert G Pin Pext m₁ p.2 then (1 : ℝ) else 0) *
        (if BufCrossVert G Pin Pext m₂ p.1 ∧ BufCrossVert G Pin Pext m₂ p.2 then (1 : ℝ)
          else 0) := by
  rw [interCount_eq_sum, sq, sum_mul_sum, ← sum_product']
  refine sum_congr rfl fun p _ => ?_
  split_ifs <;> simp_all

/-- The interior single-current weight with sources `A` on the edges off `Q`. -/
noncomputable def inSingleW (β : ℝ) (J : Sym2 V → ℝ) (Q : Sym2 V → Prop) (A : Finset V)
    (c : CurOn G (fun e => ¬ Q e)) : ℝ :=
  singleW G β J A c.1

lemma summable_inSingleW (β : ℝ) (J : Sym2 V → ℝ) (Q : Sym2 V → Prop) (A : Finset V) :
    Summable (inSingleW G β J Q A) :=
  (summable_singleW G β J A).comp_injective Subtype.val_injective

lemma inSingleW_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (Q : Sym2 V → Prop) (A : Finset V) (c) :
    0 ≤ inSingleW G β J Q A c :=
  singleW_nonneg G hβ hJ A c.1

/-- **Given the exterior, the interior pair weight is a product** of two single-current weights
with sources `∂a₁ ∆ A` and `∂a₂ ∆ B`. -/
lemma inPairW2_eq_prodW (β : ℝ) (J : Sym2 V → ℝ) (Q : Sym2 V → Prop) (A B : Finset V)
    (a : CurOn G Q × CurOn G Q) :
    inPairW2 G β J Q A B a =
      prodW (inSingleW G β J Q (Sharpness.sources G (ofEdgeFun G a.1.1) ∆ A))
        (inSingleW G β J Q (Sharpness.sources G (ofEdgeFun G a.2.1) ∆ B)) := by
  funext b
  rfl

open Classical in
/-- **First moment factorizes:** `Z_a[N_W] = Σ_{v ∈ W} Z¹_a[v ∈ X] Z²_a[v ∈ X]`. -/
theorem wInt_inPairW2_interCount {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (Q : Sym2 V → Prop) (A B : Finset V)
    (a : CurOn G Q × CurOn G Q) (Pin Pext : Sym2 V → Prop) [DecidablePred Pin]
    [DecidablePred Pext] (W : Finset V) :
    wInt (inPairW2 G β J Q A B a)
        (fun b => (interCount G Pin Pext W b.1.1 b.2.1 : ℝ)) =
      ∑ v ∈ W, wInt (inSingleW G β J Q (Sharpness.sources G (ofEdgeFun G a.1.1) ∆ A))
          (fun c => if BufCrossVert G Pin Pext c.1 v then 1 else 0) *
        wInt (inSingleW G β J Q (Sharpness.sources G (ofEdgeFun G a.2.1) ∆ B))
          (fun c => if BufCrossVert G Pin Pext c.1 v then 1 else 0) := by
  set w₁ := inSingleW G β J Q (Sharpness.sources G (ofEdgeFun G a.1.1) ∆ A)
  set w₂ := inSingleW G β J Q (Sharpness.sources G (ofEdgeFun G a.2.1) ∆ B)
  have h₁ := summable_inSingleW G β J Q (Sharpness.sources G (ofEdgeFun G a.1.1) ∆ A)
  have h₂ := summable_inSingleW G β J Q (Sharpness.sources G (ofEdgeFun G a.2.1) ∆ B)
  have h0₁ := inSingleW_nonneg G hβ hJ Q (Sharpness.sources G (ofEdgeFun G a.1.1) ∆ A)
  have h0₂ := inSingleW_nonneg G hβ hJ Q (Sharpness.sources G (ofEdgeFun G a.2.1) ∆ B)
  have hb : ∀ (P : Prop) [Decidable P], |(if P then (1 : ℝ) else 0)| ≤ 1 := fun P _ => by
    split_ifs <;> simp
  rw [inPairW2_eq_prodW]
  simp_rw [interCount_eq_sum]
  have hsum : ∀ v ∈ W, Summable fun p : CurOn G (fun e => ¬ Q e) × CurOn G (fun e => ¬ Q e) =>
      prodW w₁ w₂ p * ((if BufCrossVert G Pin Pext p.1.1 v then (1 : ℝ) else 0) *
        (if BufCrossVert G Pin Pext p.2.1 v then (1 : ℝ) else 0)) := fun v _ =>
    summable_mul_of_abs_le (summable_prodW h₁ h₂ h0₁ h0₂)
      (prodW_nonneg h0₁ h0₂) (C := 1) fun p => by
        rw [abs_mul]
        exact (mul_le_mul (hb _) (hb _) (abs_nonneg _) zero_le_one).trans (by norm_num)
  unfold wInt
  simp_rw [mul_sum]
  rw [Summable.tsum_finsetSum hsum]
  refine sum_congr rfl fun v _ => ?_
  have := wInt_prodW_mul h₁ h₂ h0₁ h0₂
    (f := fun c => if BufCrossVert G Pin Pext c.1 v then (1 : ℝ) else 0)
    (g := fun c => if BufCrossVert G Pin Pext c.1 v then (1 : ℝ) else 0) (fun _ => hb _)
    (fun _ => hb _)
  unfold wInt at this
  exact this

open Classical in
/-- **Second moment factorizes:**
`Z_a[N_W²] = Σ_{v,w ∈ W} Z¹_a[v, w ∈ X] Z²_a[v, w ∈ X]`. -/
theorem wInt_inPairW2_interCount_sq {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (Q : Sym2 V → Prop) (A B : Finset V)
    (a : CurOn G Q × CurOn G Q) (Pin Pext : Sym2 V → Prop) [DecidablePred Pin]
    [DecidablePred Pext] (W : Finset V) :
    wInt (inPairW2 G β J Q A B a)
        (fun b => (interCount G Pin Pext W b.1.1 b.2.1 : ℝ) ^ 2) =
      ∑ p ∈ W ×ˢ W, wInt (inSingleW G β J Q (Sharpness.sources G (ofEdgeFun G a.1.1) ∆ A))
          (fun c => if BufCrossVert G Pin Pext c.1 p.1 ∧ BufCrossVert G Pin Pext c.1 p.2
            then 1 else 0) *
        wInt (inSingleW G β J Q (Sharpness.sources G (ofEdgeFun G a.2.1) ∆ B))
          (fun c => if BufCrossVert G Pin Pext c.1 p.1 ∧ BufCrossVert G Pin Pext c.1 p.2
            then 1 else 0) := by
  set w₁ := inSingleW G β J Q (Sharpness.sources G (ofEdgeFun G a.1.1) ∆ A)
  set w₂ := inSingleW G β J Q (Sharpness.sources G (ofEdgeFun G a.2.1) ∆ B)
  have h₁ := summable_inSingleW G β J Q (Sharpness.sources G (ofEdgeFun G a.1.1) ∆ A)
  have h₂ := summable_inSingleW G β J Q (Sharpness.sources G (ofEdgeFun G a.2.1) ∆ B)
  have h0₁ := inSingleW_nonneg G hβ hJ Q (Sharpness.sources G (ofEdgeFun G a.1.1) ∆ A)
  have h0₂ := inSingleW_nonneg G hβ hJ Q (Sharpness.sources G (ofEdgeFun G a.2.1) ∆ B)
  have hb : ∀ (P : Prop) [Decidable P], |(if P then (1 : ℝ) else 0)| ≤ 1 := fun P _ => by
    split_ifs <;> simp
  rw [inPairW2_eq_prodW]
  simp_rw [interCount_sq_eq]
  have hsum : ∀ p ∈ W ×ˢ W,
      Summable fun q : CurOn G (fun e => ¬ Q e) × CurOn G (fun e => ¬ Q e) =>
        prodW w₁ w₂ q *
          ((if BufCrossVert G Pin Pext q.1.1 p.1 ∧ BufCrossVert G Pin Pext q.1.1 p.2 then (1 : ℝ)
            else 0) *
          (if BufCrossVert G Pin Pext q.2.1 p.1 ∧ BufCrossVert G Pin Pext q.2.1 p.2 then (1 : ℝ)
            else 0)) := fun p _ =>
    summable_mul_of_abs_le (summable_prodW h₁ h₂ h0₁ h0₂)
      (prodW_nonneg h0₁ h0₂) (C := 1) fun q => by
        rw [abs_mul]
        exact (mul_le_mul (hb _) (hb _) (abs_nonneg _) zero_le_one).trans (by norm_num)
  unfold wInt
  simp_rw [mul_sum]
  rw [Summable.tsum_finsetSum hsum]
  refine sum_congr rfl fun p _ => ?_
  have := wInt_prodW_mul h₁ h₂ h0₁ h0₂
    (f := fun c => if BufCrossVert G Pin Pext c.1 p.1 ∧ BufCrossVert G Pin Pext c.1 p.2
      then (1 : ℝ) else 0)
    (g := fun c => if BufCrossVert G Pin Pext c.1 p.1 ∧ BufCrossVert G Pin Pext c.1 p.2
      then (1 : ℝ) else 0) (fun _ => hb _) (fun _ => hb _)
  unfold wInt at this
  exact this

open Classical in
/-- **Two moments from single-current bounds (0 Props, any finite graph).** If each interior
current puts `v ∈ W` on a crossing cluster with weight `≥ g(v) Z^l` and `v, w ∈ W` with weight
`≤ h(v, w) Z^l`, then `m Z_a ≤ Z_a[N_W]` and `Z_a[N_W²] ≤ K m² Z_a` whenever `m ≤ Σ_W g²` and
`Σ_{W²} h² ≤ K m²`. -/
theorem inPairW2_moments_of_single {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (Q : Sym2 V → Prop) (A B : Finset V)
    (a : CurOn G Q × CurOn G Q) (Pin Pext : Sym2 V → Prop) [DecidablePred Pin]
    [DecidablePred Pext] (W : Finset V) {g : V → ℝ} {h : V → V → ℝ} {m K : ℝ}
    (hg : ∀ v, 0 ≤ g v)
    (hl₁ : ∀ v ∈ W, g v * wInt (inSingleW G β J Q (Sharpness.sources G (ofEdgeFun G a.1.1) ∆ A))
      (fun _ => 1) ≤ wInt (inSingleW G β J Q (Sharpness.sources G (ofEdgeFun G a.1.1) ∆ A))
        (fun c => if BufCrossVert G Pin Pext c.1 v then 1 else 0))
    (hl₂ : ∀ v ∈ W, g v * wInt (inSingleW G β J Q (Sharpness.sources G (ofEdgeFun G a.2.1) ∆ B))
      (fun _ => 1) ≤ wInt (inSingleW G β J Q (Sharpness.sources G (ofEdgeFun G a.2.1) ∆ B))
        (fun c => if BufCrossVert G Pin Pext c.1 v then 1 else 0))
    (hu₁ : ∀ p ∈ W ×ˢ W,
      wInt (inSingleW G β J Q (Sharpness.sources G (ofEdgeFun G a.1.1) ∆ A))
          (fun c => if BufCrossVert G Pin Pext c.1 p.1 ∧ BufCrossVert G Pin Pext c.1 p.2
            then 1 else 0) ≤
        h p.1 p.2 * wInt (inSingleW G β J Q (Sharpness.sources G (ofEdgeFun G a.1.1) ∆ A))
          (fun _ => 1))
    (hu₂ : ∀ p ∈ W ×ˢ W,
      wInt (inSingleW G β J Q (Sharpness.sources G (ofEdgeFun G a.2.1) ∆ B))
          (fun c => if BufCrossVert G Pin Pext c.1 p.1 ∧ BufCrossVert G Pin Pext c.1 p.2
            then 1 else 0) ≤
        h p.1 p.2 * wInt (inSingleW G β J Q (Sharpness.sources G (ofEdgeFun G a.2.1) ∆ B))
          (fun _ => 1))
    (hmg : m ≤ ∑ v ∈ W, g v ^ 2) (hhK : ∑ p ∈ W ×ˢ W, h p.1 p.2 ^ 2 ≤ K * m ^ 2) :
    m * wInt (inPairW2 G β J Q A B a) (fun _ => 1) ≤
        wInt (inPairW2 G β J Q A B a) (fun b => (interCount G Pin Pext W b.1.1 b.2.1 : ℝ)) ∧
      wInt (inPairW2 G β J Q A B a) (fun b => (interCount G Pin Pext W b.1.1 b.2.1 : ℝ) ^ 2) ≤
        K * m ^ 2 * wInt (inPairW2 G β J Q A B a) (fun _ => 1) := by
  set w₁ := inSingleW G β J Q (Sharpness.sources G (ofEdgeFun G a.1.1) ∆ A)
  set w₂ := inSingleW G β J Q (Sharpness.sources G (ofEdgeFun G a.2.1) ∆ B)
  have hs₁ := summable_inSingleW G β J Q (Sharpness.sources G (ofEdgeFun G a.1.1) ∆ A)
  have hs₂ := summable_inSingleW G β J Q (Sharpness.sources G (ofEdgeFun G a.2.1) ∆ B)
  have h0₁ := inSingleW_nonneg G hβ hJ Q (Sharpness.sources G (ofEdgeFun G a.1.1) ∆ A)
  have h0₂ := inSingleW_nonneg G hβ hJ Q (Sharpness.sources G (ofEdgeFun G a.2.1) ∆ B)
  have hZ : wInt (inPairW2 G β J Q A B a) (fun _ => 1) =
      wInt w₁ (fun _ => 1) * wInt w₂ (fun _ => 1) := by
    rw [inPairW2_eq_prodW]
    exact wInt_one_prodW hs₁ hs₂ h0₁ h0₂
  have hZ₁ : 0 ≤ wInt w₁ (fun _ => 1) := tsum_nonneg fun c => mul_nonneg (h0₁ c) zero_le_one
  have hZ₂ : 0 ≤ wInt w₂ (fun _ => 1) := tsum_nonneg fun c => mul_nonneg (h0₂ c) zero_le_one
  have hev : ∀ (w : CurOn G (fun e => ¬ Q e) → ℝ), (∀ c, 0 ≤ w c) →
      ∀ (P : CurOn G (fun e => ¬ Q e) → Prop) [DecidablePred P],
        0 ≤ wInt w (fun c => if P c then (1 : ℝ) else 0) := fun w hw P _ =>
    tsum_nonneg fun c => mul_nonneg (hw c) (by dsimp only; split_ifs <;> norm_num)
  constructor
  · rw [wInt_inPairW2_interCount G hβ hJ Q A B a Pin Pext W, hZ]
    calc m * (wInt w₁ (fun _ => 1) * wInt w₂ (fun _ => 1))
        ≤ (∑ v ∈ W, g v ^ 2) * (wInt w₁ (fun _ => 1) * wInt w₂ (fun _ => 1)) :=
          mul_le_mul_of_nonneg_right hmg (mul_nonneg hZ₁ hZ₂)
      _ = ∑ v ∈ W, (g v * wInt w₁ (fun _ => 1)) * (g v * wInt w₂ (fun _ => 1)) := by
          rw [sum_mul]; exact sum_congr rfl fun v _ => by ring
      _ ≤ _ := sum_le_sum fun v hv =>
          mul_le_mul (hl₁ v hv) (hl₂ v hv) (mul_nonneg (hg v) hZ₂) (hev _ h0₁ _)
  · rw [wInt_inPairW2_interCount_sq G hβ hJ Q A B a Pin Pext W, hZ]
    calc _ ≤ ∑ p ∈ W ×ˢ W, (h p.1 p.2 * wInt w₁ (fun _ => 1)) *
            (h p.1 p.2 * wInt w₂ (fun _ => 1)) := sum_le_sum fun p hp =>
          mul_le_mul (hu₁ p hp) (hu₂ p hp) (hev _ h0₂ _) ((hev _ h0₁ _).trans (hu₁ p hp))
      _ = (∑ p ∈ W ×ˢ W, h p.1 p.2 ^ 2) * (wInt w₁ (fun _ => 1) * wInt w₂ (fun _ => 1)) := by
          rw [sum_mul]; exact sum_congr rfl fun p _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hhK (mul_nonneg hZ₁ hZ₂)

end Count

/-! ## C. The mixing Prop from two moments (box `B_n`, `β_c(4)`) -/

section Mixing

open Classical in
/-- The window `W = {v : lo ≤ ‖v - u‖_∞ < hi}` of the box `B_n`. -/
noncomputable abbrev ivWindow (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (lo hi : ℕ) :
    Finset {v // v ∈ boxFinset 4 n} :=
  Finset.univ.filter fun v => lo ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < hi

open Classical in
/-- The window intersection count of the buffer `[ρin, ρout)` of `B(u, ρout)`. -/
noncomputable abbrev ivInterCount (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (ρin ρout lo hi : ℕ)
    (m₁ m₂ : ↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ) : ℕ :=
  interCount (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u ρin)
    (fun e => ¬ ivInnerEdge n u ρout e) (ivWindow n u lo hi) m₁ m₂

open Classical in
/-- **Named Prop (P35-C21c): two moments of the window count on good exteriors.** On every
chosen block and sub-annulus there is a set `MixGood` of exterior pairs of `B(u, r_{i+1})` with
`m Z_a ≤ Z_a[N_W]` and `Z_a[N_W²] ≤ K m² Z_a`, `W = [wlo, whi)`; the other exterior pairs carry
`≤ δ_mix · Z^{x₁u}[1] Z^{x₂u}[1]`. -/
def InfVol4BallPZMoments2 (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (r wlo whi : ℕ → ℕ → ℕ → ℕ) (m : ℕ → ℕ → ℝ) (K : ℝ) (δm : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x₁ x₂ : {v // v ∈ boxFinset 4 n},
    ρout R j ≤ supDist u.1 x₁.1 → ρout R j ≤ supDist u.1 x₂.1 → ∀ i < M R,
      ∃ MixGood : IvExtPair n u (r R j (i + 1)) → Prop,
        (∀ a, MixGood a →
          m R i * wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a) (fun _ => 1) ≤
              wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a) (fun b =>
                (ivInterCount n u (r R j i) (r R j (i + 1)) (wlo R j i) (whi R j i)
                  b.1.1 b.2.1 : ℝ)) ∧
          wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a) (fun b =>
              (ivInterCount n u (r R j i) (r R j (i + 1)) (wlo R j i) (whi R j i)
                b.1.1 b.2.1 : ℝ) ^ 2) ≤
            K * m R i ^ 2 * wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a) (fun _ => 1)) ∧
        ∑' a, ivExtW n u (r R j (i + 1)) a * (if MixGood a then 0 else 1) *
            wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a) (fun _ => 1) ≤
          δm R i * (wInt (ivSingleW n x₁ u) (fun _ => 1) * wInt (ivSingleW n x₂ u) (fun _ => 1))

open Classical in
/-- **Per-exterior Paley–Zygmund (0 Props).** Two moments of the window count on one exterior
give `Z_a / K ≤ Z_a[BufCrossInter]`. -/
theorem ivBallInter2_lower_of_moments (n : ℕ) (x₁ x₂ u : {v // v ∈ boxFinset 4 n})
    (ρin ρout lo hi : ℕ) (a : IvExtPair n u ρout) {m K : ℝ} (hm : 0 < m) (hK : 0 < K)
    (h1 : m * wInt (ivBallW2 n x₁ x₂ u ρout a) (fun _ => 1) ≤
      wInt (ivBallW2 n x₁ x₂ u ρout a) (fun b => (ivInterCount n u ρin ρout lo hi b.1.1 b.2.1 : ℝ)))
    (h2 : wInt (ivBallW2 n x₁ x₂ u ρout a)
        (fun b => (ivInterCount n u ρin ρout lo hi b.1.1 b.2.1 : ℝ) ^ 2) ≤
      K * m ^ 2 * wInt (ivBallW2 n x₁ x₂ u ρout a) (fun _ => 1)) :
    (1 / K) * wInt (ivBallW2 n x₁ x₂ u ρout a) (fun _ => 1) ≤
      ivBallInter2 n x₁ x₂ u ρin ρout a := by
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hw := summable_inPairW2 G (Ising.betaC 4) (unitEdgeCoupling G)
    (fun e => ¬ ivInnerEdge n u ρout e) (pairSrc x₁ u) (pairSrc x₂ u) a
  have hw0 := inPairW2_nonneg G betaC_four_pos.le hJ (fun e => ¬ ivInnerEdge n u ρout e)
    (pairSrc x₁ u) (pairSrc x₂ u) a
  have hN0 : ∀ b : CurOn G (fun e => ¬ ¬ ivInnerEdge n u ρout e) ×
      CurOn G (fun e => ¬ ¬ ivInnerEdge n u ρout e),
      0 ≤ (ivInterCount n u ρin ρout lo hi b.1.1 b.2.1 : ℝ) := fun _ => Nat.cast_nonneg _
  have hNC : ∀ b : CurOn G (fun e => ¬ ¬ ivInnerEdge n u ρout e) ×
      CurOn G (fun e => ¬ ¬ ivInnerEdge n u ρout e),
      (ivInterCount n u ρin ρout lo hi b.1.1 b.2.1 : ℝ) ≤ (ivWindow n u lo hi).card :=
    fun b => by exact_mod_cast interCount_le_card G _ _ _ _ _
  have := wInt_event_lower_of_moments hw hw0 hN0 hNC
    (fun b => BufCrossInter G (ivInnerEdge n u ρin) (fun e => ¬ ivInnerEdge n u ρout e)
      b.1.1 b.2.1)
    (fun b hb => bufCrossInter_of_interCount_pos G (Nat.cast_pos.1 hb)) hm hK h1 h2
  exact this

open Classical in
/-- **Core 3b from two moments (0 Props beyond the moment Prop):**
`InfVol4BallPZMoments2` gives `InfVol4BallInterMixing2` with `c₁ = 1/K` and `ε₁ = 0`. -/
theorem ballInterMixing2_of_pzMoments {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ}
    {r wlo whi : ℕ → ℕ → ℕ → ℕ} {m : ℕ → ℕ → ℝ} {K : ℝ} {δm : ℕ → ℕ → ℝ}
    (hm : ∀ R i, 0 < m R i) (hK : 0 < K)
    (h : InfVol4BallPZMoments2 T ρout M r wlo whi m K δm) :
    InfVol4BallInterMixing2 T ρout M r (1 / K) (fun _ _ => 0) δm := by
  filter_upwards [h] with R hR
  filter_upwards [hR] with n hn j hj u x₁ x₂ h₁ h₂ i hi
  obtain ⟨MixGood, hG, hB⟩ := hn j hj u x₁ x₂ h₁ h₂ i hi
  refine ⟨MixGood, fun a ha => ?_, hB⟩
  rw [zero_mul, add_zero]
  exact ivBallInter2_lower_of_moments n x₁ x₂ u _ _ _ _ a (hm R i) hK (hG a ha).1 (hG a ha).2

open Classical in
/-- **One source from two sources (0 Props):** at `x₁ = x₂` the two-source mixing Prop specializes
to the one-source `InfVol4BallInterMixing`. -/
private theorem ballInterMixing_of_two {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ}
    {r : ℕ → ℕ → ℕ → ℕ} {c₁ : ℝ} {ε₁ δm : ℕ → ℕ → ℝ}
    (h : InfVol4BallInterMixing2 T ρout M r c₁ ε₁ δm) :
    InfVol4BallInterMixing T ρout M r c₁ ε₁ δm := by
  filter_upwards [h] with R hR
  filter_upwards [hR] with n hn j hj u x hux i hi
  obtain ⟨MixGood, hG, hB⟩ := hn j hj u x x hux hux i hi
  refine ⟨MixGood, fun a ha => hG a ha, ?_⟩
  rw [sq]
  exact hB

open Classical in
/-- **The window mass is forced (0 Props).** If one exterior pair with `Z_a > 0` satisfies the
two moment bounds, then `1 ≤ K m`: the window must carry intersection mass `≥ 1/K`. -/
theorem ivPZ_mass_forced (n : ℕ) (x₁ x₂ u : {v // v ∈ boxFinset 4 n}) (ρin ρout lo hi : ℕ)
    (a : IvExtPair n u ρout) {m K : ℝ} (hm : 0 < m)
    (h1 : m * wInt (ivBallW2 n x₁ x₂ u ρout a) (fun _ => 1) ≤
      wInt (ivBallW2 n x₁ x₂ u ρout a) (fun b => (ivInterCount n u ρin ρout lo hi b.1.1 b.2.1 : ℝ)))
    (h2 : wInt (ivBallW2 n x₁ x₂ u ρout a)
        (fun b => (ivInterCount n u ρin ρout lo hi b.1.1 b.2.1 : ℝ) ^ 2) ≤
      K * m ^ 2 * wInt (ivBallW2 n x₁ x₂ u ρout a) (fun _ => 1))
    (hZ : 0 < wInt (ivBallW2 n x₁ x₂ u ρout a) (fun _ => 1)) : 1 ≤ K * m := by
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  exact pz_mass_forced
    (summable_inPairW2 G (Ising.betaC 4) (unitEdgeCoupling G)
      (fun e => ¬ ivInnerEdge n u ρout e) (pairSrc x₁ u) (pairSrc x₂ u) a)
    (inPairW2_nonneg G betaC_four_pos.le hJ (fun e => ¬ ivInnerEdge n u ρout e)
      (pairSrc x₁ u) (pairSrc x₂ u) a)
    (N := fun b => ivInterCount n u ρin ρout lo hi b.1.1 b.2.1)
    (fun _ => interCount_le_card G _ _ _ _ _) hm h1 h2 hZ

/-- The interior single-current weight of `B(u, ρ)` with sources `∂a₁ ∆ {x, u}`. -/
noncomputable abbrev ivInSingleW (n : ℕ) (x u : {v // v ∈ boxFinset 4 n}) (ρ : ℕ)
    (a₁ : CurOn (graphS 4 (boxFinset 4 n)) (fun e => ¬ ivInnerEdge n u ρ e)) :=
  inSingleW (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
    (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (fun e => ¬ ivInnerEdge n u ρ e)
    (Sharpness.sources (graphS 4 (boxFinset 4 n)) (ofEdgeFun (graphS 4 (boxFinset 4 n)) a₁.1) ∆
      pairSrc x u)

open Classical in
/-- **Named Prop (P35-C21c): uniform one- and two-point crossing bounds for one current.** For
every exterior current `a₁` and far source `x`, the interior current with sources `∂a₁ ∆ {x, u}`
puts `v ∈ W` on a crossing cluster with weight `≥ g(v) Z`, and `v, w ∈ W` together with weight
`≤ h(v, w) Z`. The boundary sources enter only through `Z`, which is the boundary-source
comparison isolated by this packet. -/
def InfVol4BallCrossVertUniform (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (r wlo whi : ℕ → ℕ → ℕ → ℕ)
    (g : ℕ → ℕ → (n : ℕ) → {v // v ∈ boxFinset 4 n} → {v // v ∈ boxFinset 4 n} → ℝ)
    (h : ℕ → ℕ → (n : ℕ) → {v // v ∈ boxFinset 4 n} → {v // v ∈ boxFinset 4 n} →
      {v // v ∈ boxFinset 4 n} → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x : {v // v ∈ boxFinset 4 n},
    ρout R j ≤ supDist u.1 x.1 → ∀ i < M R,
      ∀ a₁ : CurOn (graphS 4 (boxFinset 4 n)) (fun e => ¬ ivInnerEdge n u (r R j (i + 1)) e),
        (∀ v ∈ ivWindow n u (wlo R j i) (whi R j i),
          g R i n u v * wInt (ivInSingleW n x u (r R j (i + 1)) a₁) (fun _ => 1) ≤
            wInt (ivInSingleW n x u (r R j (i + 1)) a₁) (fun c =>
              if BufCrossVert (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r R j i))
                (fun e => ¬ ivInnerEdge n u (r R j (i + 1)) e) c.1 v then 1 else 0)) ∧
        (∀ p ∈ ivWindow n u (wlo R j i) (whi R j i) ×ˢ ivWindow n u (wlo R j i) (whi R j i),
          wInt (ivInSingleW n x u (r R j (i + 1)) a₁) (fun c =>
              if BufCrossVert (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r R j i))
                  (fun e => ¬ ivInnerEdge n u (r R j (i + 1)) e) c.1 p.1 ∧
                BufCrossVert (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r R j i))
                  (fun e => ¬ ivInnerEdge n u (r R j (i + 1)) e) c.1 p.2 then 1 else 0) ≤
            h R i n u p.1 p.2 * wInt (ivInSingleW n x u (r R j (i + 1)) a₁) (fun _ => 1))

open Classical in
/-- **The moment Prop from uniform single-current bounds (0 Props, `MixGood` = all, `δ_mix = 0`).**
With `m ≤ Σ_W g²` and `Σ_{W²} h² ≤ K m²` on every scale, the product structure of the interior
pair weight turns the single-current bounds into the two moments of `N_W`. -/
theorem pzMoments2_of_crossVertUniform {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ}
    {r wlo whi : ℕ → ℕ → ℕ → ℕ}
    {g : ℕ → ℕ → (n : ℕ) → {v // v ∈ boxFinset 4 n} → {v // v ∈ boxFinset 4 n} → ℝ}
    {h : ℕ → ℕ → (n : ℕ) → {v // v ∈ boxFinset 4 n} → {v // v ∈ boxFinset 4 n} →
      {v // v ∈ boxFinset 4 n} → ℝ} {m : ℕ → ℕ → ℝ} {K : ℝ}
    (hg : ∀ R i n u v, 0 ≤ g R i n u v)
    (hmg : ∀ R j i n u, m R i ≤ ∑ v ∈ ivWindow n u (wlo R j i) (whi R j i), g R i n u v ^ 2)
    (hhK : ∀ R j i n u, ∑ p ∈ ivWindow n u (wlo R j i) (whi R j i) ×ˢ
      ivWindow n u (wlo R j i) (whi R j i), h R i n u p.1 p.2 ^ 2 ≤ K * m R i ^ 2)
    (hU : InfVol4BallCrossVertUniform T ρout M r wlo whi g h) :
    InfVol4BallPZMoments2 T ρout M r wlo whi m K (fun _ _ => 0) := by
  filter_upwards [hU] with R hR
  filter_upwards [hR] with n hn j hj u x₁ x₂ h₁ h₂ i hi
  have hJ : ∀ e ∈ (graphS 4 (boxFinset 4 n)).edgeFinset,
      0 ≤ unitEdgeCoupling (graphS 4 (boxFinset 4 n)) e := fun e _ =>
    unitEdgeCoupling_nonneg _ e
  refine ⟨fun _ => True, fun a _ => ?_, ?_⟩
  · obtain ⟨hl₁, hu₁⟩ := hn j hj u x₁ h₁ i hi a.1
    obtain ⟨hl₂, hu₂⟩ := hn j hj u x₂ h₂ i hi a.2
    exact inPairW2_moments_of_single (graphS 4 (boxFinset 4 n)) betaC_four_pos.le hJ _ _ _ a _ _
      _ (hg R i n u) hl₁ hl₂ hu₁ hu₂ (hmg R j i n u) (hhK R j i n u)
  · simp only [↓reduceIte, mul_zero, zero_mul, tsum_zero, le_refl]

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

open Classical in
/-- **Two-branch block-summed theorem from the window moments (P35-C21c).** #161's
`adc_4d_block_wick_two_branch_summed5_of_interCluster` with `InfVol4BallInterMixing` replaced by
`InfVol4BallPZMoments2` on any windows (`c₁ = 1/K`, `ε₁ = 0`). By `ivPZ_mass_forced` the
moment Prop can only hold on windows of intersection mass `≥ 1/K`; on the fixed `adSubR`
sub-annuli this needs the bubble of the chosen window to stay bounded below (Section D). -/
theorem adc_4d_block_wick_two_branch_summed5_of_pzMoments
    {Good : IvGoodPoint5} {c C K C₀ : ℝ} (hc : 0 < c) (hC : 0 < C) (hK : 1 ≤ K)
    (hC₀ : 0 ≤ C₀) (hIR : Box4IR C₀)
    {ηL ηU η' : ℕ → ℝ} (hηL : ∀ R, 0 ≤ ηL R) (hηU : ∀ R, 0 ≤ ηU R)
    (hη' : ∀ R, 0 ≤ η' R)
    (hηLt : Tendsto ηL atTop (𝓝 0)) (hηUt : Tendsto ηU atTop (𝓝 0))
    (hη't : Tendsto η' atTop (𝓝 0))
    (δm θD' κ τ : ℕ → ℕ → ℝ) (hδm : ∀ R i, 0 ≤ δm R i)
    (hθD' : ∀ R i, 0 ≤ θD' R i) (hκ0 : ∀ R i, 0 ≤ κ R i) (hτ : ∀ R i, 0 < τ R i)
    (hsumt : Tendsto (fun R => ∑ i ∈ range (adSubM R),
      (1 / K * (δm R i + (θD' R i + κ R i) / τ R i) + (0 + τ R i))) atTop (𝓝 0))
    (hr : ∀ᶠ R in atTop, ∀ j ∈ adT R, ∀ i < adSubM R,
      1 ≤ adSubR j i ∧ adSubR j i + 1 < adSubR j (i + 1))
    (hκ : ∀ᶠ R in atTop, ∀ j ∈ adT R, ∀ i < adSubM R,
      offClusterK C₀ (adSubR j i) (adSubR j (i + 1)) ≤ κ R i)
    (hlow : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4WideFirstMomentLower5 adL adT (fun R j => adBlock (adL R) j)
        (fun _ j => adRlo j) (fun _ j => adRhi j) Good (fun _ j => adBub j) c ηL)
    (hup : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4WideSecondMomentUpper5 adL adT (fun R j => adBlock (adL R) j)
        (fun _ j => adRlo j) (fun _ j => adRhi j) Good (fun _ j => adBub j) C ηU)
    (hbad : ¬ (Summable fun z : Site 4 => Gc z ^ 2) → InfVol4BlockBadWeight5 adL Good η')
    {wlo whi : ℕ → ℕ → ℕ → ℕ} {m : ℕ → ℕ → ℝ} (hm : ∀ R i, 0 < m R i)
    (hpz : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallPZMoments2 adT (fun _ j => adOut j) adSubM (fun _ j i => adSubR j i)
        wlo whi m K δm)
    (hcl : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4InterClusterTwoCrossings2 adT (fun _ j => adOut j) adSubM
        (fun _ j i => adSubR j i) θD') :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  exact adc_4d_block_wick_two_branch_summed5_of_interCluster hc hC (one_div_pos.2 hK0)
    ((div_le_one hK0).2 hK) hC₀ hIR hηL hηU hη' hηLt hηUt hη't δm (fun _ _ => 0) θD' κ τ hδm
    (fun _ _ => le_rfl) hθD' hκ0 hτ hsumt hr hκ hlow hup hbad
    (fun hS => ballInterMixing_of_two (ballInterMixing2_of_pzMoments hm hK0 (hpz hS))) hcl

end Mixing

/-! ## D. Adaptive bubble windows -/

section Windows

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

open Classical in
/-- **The window end after `t`:** the least `w > t²` with `B([t², w)) ≥ 1`, i.e.
`B(w - 1) ≥ B(t² - 1) + 1`; `t² + 1` if there is none (never when `G ∉ ℓ²`). -/
noncomputable def pzWinHi (t : ℕ) : ℕ :=
  if h : ∃ w, t ^ 2 < w ∧ ivBubble4 (t ^ 2 - 1) + 1 ≤ ivBubble4 (w - 1) then Nat.find h
  else t ^ 2 + 1

/-- The next sub-annulus radius `t_{i+1} = pzWinHi(t_i)⁴ + 1`. -/
noncomputable def pzSubNext (t : ℕ) : ℕ := pzWinHi t ^ 4 + 1

/-- The adaptive sub-annulus radii from `t₀`. -/
noncomputable def pzSub (t₀ : ℕ) : ℕ → ℕ
  | 0 => t₀
  | i + 1 => pzSubNext (pzSub t₀ i)

/-- The window bubble `B([t², pzWinHi t)) = B(pzWinHi t - 1) - B(t² - 1)`. -/
noncomputable def pzBub (t : ℕ) : ℝ := ivBubble4 (pzWinHi t - 1) - ivBubble4 (t ^ 2 - 1)

lemma lt_pzWinHi (t : ℕ) : t ^ 2 < pzWinHi t := by
  unfold pzWinHi
  split_ifs with h
  · exact (Nat.find_spec h).1
  · omega

/-- On the infinite-bubble branch a window of bubble `≥ 1` exists after every `t`. -/
lemma exists_pzWin (hS : ¬ Summable fun z : Site 4 => Gc z ^ 2) (t : ℕ) :
    ∃ w, t ^ 2 < w ∧ ivBubble4 (t ^ 2 - 1) + 1 ≤ ivBubble4 (w - 1) := by
  have h1 : Tendsto (fun w : ℕ => w - 1) atTop atTop := tendsto_sub_atTop_nat 1
  have hev := ((tendsto_ivBubble4_of_not_summable hS).comp h1).eventually_ge_atTop
    (ivBubble4 (t ^ 2 - 1) + 1)
  obtain ⟨w, hw⟩ := (hev.and (eventually_gt_atTop (t ^ 2))).exists
  exact ⟨w, hw.2, hw.1⟩

/-- **The window bubble is `≥ 1`** when `G ∉ ℓ²`. -/
lemma one_le_pzBub (hS : ¬ Summable fun z : Site 4 => Gc z ^ 2) (t : ℕ) : 1 ≤ pzBub t := by
  have h := exists_pzWin hS t
  unfold pzBub pzWinHi
  split_ifs
  have := (Nat.find_spec h).2
  linarith

/-- **The adaptive step (0 Props):** the window `[t², pzWinHi t)` sits inside
`[t², t_{i+1}^{1/4})`, and `t_{i+1} ≥ t⁴ + 1`. -/
theorem pzSubNext_spec (t : ℕ) :
    t ^ 2 < pzWinHi t ∧ pzWinHi t ^ 4 < pzSubNext t ∧ t ^ 4 + 1 ≤ pzSubNext t := by
  have h := lt_pzWinHi t
  refine ⟨h, by unfold pzSubNext; omega, ?_⟩
  have ht : t ≤ pzWinHi t := by
    have : t ≤ t ^ 2 := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · simp [h0]
      · rw [sq]; exact Nat.le_mul_of_pos_left _ h0
    omega
  unfold pzSubNext
  have := Nat.pow_le_pow_left ht 4
  omega

/-- The adaptive radii grow at least like `t ↦ t⁴ + 1`. -/
lemma pzSub_succ_ge (t₀ i : ℕ) : pzSub t₀ i ^ 4 + 1 ≤ pzSub t₀ (i + 1) :=
  (pzSubNext_spec (pzSub t₀ i)).2.2

/-- On the infinite-bubble branch every adaptive window has bubble `≥ 1`. -/
lemma one_le_pzBub_sub (hS : ¬ Summable fun z : Site 4 => Gc z ^ 2) (t₀ i : ℕ) :
    1 ≤ pzBub (pzSub t₀ i) :=
  one_le_pzBub hS _

end Windows

end Triviality
end Ising
end StatMech
