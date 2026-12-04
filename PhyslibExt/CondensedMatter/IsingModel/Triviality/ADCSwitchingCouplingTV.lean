/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBoxMixingProductReduction

/-!
# Subgraph switching coupling and the joint TV bound for one current (P35-C8a)

The engine of ADC 2021 §6.2: on a finite ferromagnetic graph, a switching that only touches the
edges of a sub-region couples two single-current measures, and its failure event bounds their
total-variation distance. Everything here is a finite-graph identity on edge copies; no limit is
taken.

## 1. Subgraph switching coupling (proved)

Split the edges into `E_in` (the predicate `Pin`) and `E_out = E \ E_in`. Hold the inner
restriction of the first current fixed and apply the switching involution `K ↦ K ∆ T` on the
copies of the summed current over `E_out`, where `T ⊆ (n₁ + n₂)|_{E_out}` has sources
`B₁ ∆ B₂`. `switchingCoupling_TV`: for every inner event `F`,
`|Z^{A∆B₁}[n|_in ∈ F] Z^{A∆B₂} - Z^{A∆B₁} Z^{A∆B₂}[n|_in ∈ F]|`
`≤ Z^{A∆B₁, A∆B₂}[(n₁ + n₂)|_{E_out} ∉ ℱ_{B₁∆B₂}]`,
i.e. after dividing by `Z^{A∆B₁} Z^{A∆B₂}`,
`‖P^{A∆B₁}|_in - P^{A∆B₂}|_in‖_TV ≤ P^{A∆B₁,A∆B₂}[(n₁ + n₂)|_{E_out} ∉ ℱ_{B₁∆B₂}]`.

## 2. Three-region joint TV bound (proved)

For disjoint edge predicates `Pin`, `Pext` (the buffer is the rest), `jointTV_threeRegion`: for
every joint event `K` of `(n|_in, n|_ext)`,
`|Z^A[K(n|_in, n|_ext)] Z^A - Z^{A,A}[K(n₁|_in, n₂|_ext)]|`
`≤ Z^{A,A}[(n₁ + n₂)|_buf ∉ ℱ_{∂((n₁+n₂)|_ext)}]`.
The second term is the product `P^A|_in ⊗ P^A|_ext`. The proof is the planner's conditioning on
the exterior currents done copy by copy: for a fixed summed current `m`, swapping the exterior
copies of the two currents (`S ↦ S ∆ X_ext`) and switching on the buffer (`∆ T`, `∂T = ∂m_ext`)
is one involution `S ↦ S ∆ (X_ext ∆ T)` that fixes the sources and the inner part of `n₁` and
exchanges the exterior parts of `n₁` and `n₂`.
Rectangle form: `abs_innerOuterDefect_singleW_mul_le`; it plugs into P35-C7a's single-current
Prop: `singleCurrentBoxMixing_of_bufferSwitch` derives `InfVol4SingleCurrentBoxMixing` from the
new named Prop `InfVol4SingleCurrentBufferSwitch` (the buffer switching failure probability).

## 3. Connectivity criterion (proved)

`subSrcOn_of_even_components`: `m|_P ∈ ℱ_C` when every cluster of `m|_P` meets `C` in an even
number of points; `subSrcOn_of_connected` is the case of `C` inside one cluster with `#C` even.
Proof: pair two points of `C` in one cluster by a path sub-current and take symmetric differences
of copy sets (sub-currents with sources `C₁`, `C₂` give one with sources `C₁ ∆ C₂`).

## Named Props

* `InfVol4SingleCurrentBufferSwitch` (`ε`; `ε ≡ 1` proved, `bufferSwitch_one`).

## What stays open

`ε → 0`: in the box `B_n` at `β_c(4)`, the probability under `P^{xu} ⊗ P^{xu}` that the buffer
part of `n₁ + n₂` fails to carry a sub-current with sources `∂((n₁ + n₂)|_ext)`, uniformly in `n`
and over the chosen blocks. Part 3 reduces it to cluster parities in the buffer; ADC prove the
`ℤ^d` analogue in §6 (not checked against the text here; arXiv is unreachable from the cloud).

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235 (arXiv:1912.07973), §6.
-/

@[expose] public section

open Filter Finset
open scoped symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Sharpness.FluxEdgeCopy
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-! ## A. Weighted sums -/

section WInt

variable {Ω : Type*}

lemma abs_wInt_le_wInt {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω) {f h : Ω → ℝ}
    {c : ℝ} (hf : ∀ ω, |f ω| ≤ h ω) (hh : ∀ ω, |h ω| ≤ c) : |wInt w f| ≤ wInt w h := by
  have hfc : ∀ ω, |f ω| ≤ c := fun ω => (hf ω).trans ((le_abs_self _).trans (hh ω))
  have s1 := summable_mul_of_abs_le hw hw0 hfc
  have s2 := summable_mul_of_abs_le hw hw0 hh
  unfold wInt
  rw [abs_le]
  constructor
  · rw [← tsum_neg]
    refine Summable.tsum_le_tsum (fun ω => ?_) s2.neg s1
    have := abs_le.1 (hf ω)
    nlinarith [hw0 ω]
  · refine Summable.tsum_le_tsum (fun ω => ?_) s1 s2
    have := abs_le.1 (hf ω)
    nlinarith [hw0 ω]

end WInt

lemma abs_sub_div_mul_mul_le {X P Q Z b : ℝ} (hZ : 0 ≤ Z) (hb : 0 ≤ b)
    (h : |X * Z - P * Q| ≤ b) : |X - P / Z * Q| * Z ≤ b := by
  rcases hZ.lt_or_eq with hZ | rfl
  · have : (X - P / Z * Q) * Z = X * Z - P * Q := by field_simp
    calc |X - P / Z * Q| * Z = |(X - P / Z * Q) * Z| := by rw [abs_mul, abs_of_pos hZ]
      _ = |X * Z - P * Q| := by rw [this]
      _ ≤ b := h
  · simpa using hb

/-! ## B. Edge copies: shifts and complements -/

section Copies

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The copy-level indicator `1[∂S = S₁] 1[∂(univ \ S) = S₂]` of a split `S` of the copies of
`m` into the two currents. -/
noncomputable def copySplitInd (m : ↥G.edgeFinset → ℕ) (S₁ S₂ : Finset V)
    (S : Finset (Copy G m)) : ℝ :=
  (if RandomCurrent.sources (endsM G m) S = S₁ then 1 else 0) *
    (if RandomCurrent.sources (endsM G m) (univ \ S) = S₂ then 1 else 0)

lemma univ_sdiff_symmDiff {α : Type*} [Fintype α] [DecidableEq α] (S D : Finset α) :
    univ \ (S ∆ D) = (univ \ S) ∆ D := by
  ext x
  by_cases hS : x ∈ S <;> by_cases hD : x ∈ D <;>
    simp [hS, hD, Finset.mem_sdiff, Finset.mem_symmDiff]

omit [Fintype V] in
lemma symmDiff_right_cancel_iff (a b X : Finset V) : a ∆ X = b ∆ X ↔ a = b :=
  ⟨fun h => by simpa only [symmDiff_symmDiff_cancel_right] using congrArg (· ∆ X) h,
    fun h => h ▸ rfl⟩

/-- **Shift by a fixed copy set.** `S ↦ S ∆ D` is an involution of the splits; it moves both
source sets by `∂D`. -/
theorem sum_copySplitInd_shift (m : ↥G.edgeFinset → ℕ) (S₁ S₂ : Finset V)
    (D : Finset (Copy G m)) (h : Finset (Copy G m) → ℝ) :
    ∑ S, copySplitInd G m S₁ S₂ S * h S =
      ∑ S, copySplitInd G m (S₁ ∆ RandomCurrent.sources (endsM G m) D)
        (S₂ ∆ RandomCurrent.sources (endsM G m) D) S * h (S ∆ D) := by
  have hinv : Function.Involutive fun S : Finset (Copy G m) => S ∆ D := by
    intro S; exact symmDiff_symmDiff_cancel_right D S
  symm
  rw [← Equiv.sum_comp (hinv.toPerm _)]
  refine sum_congr rfl fun S _ => ?_
  simp only [Function.Involutive.coe_toPerm, symmDiff_symmDiff_cancel_right]
  unfold copySplitInd
  rw [univ_sdiff_symmDiff, RandomCurrent.sources_symmDiff, RandomCurrent.sources_symmDiff]
  simp only [symmDiff_right_cancel_iff]

/-- **Complement.** Exchanging the two currents of a split. -/
theorem sum_copySplitInd_compl (m : ↥G.edgeFinset → ℕ) (S₁ S₂ : Finset V)
    (h : Finset (Copy G m) → ℝ) :
    ∑ S, copySplitInd G m S₁ S₂ S * h S = ∑ S, copySplitInd G m S₂ S₁ S * h (univ \ S) := by
  have hinv : Function.Involutive fun S : Finset (Copy G m) => univ \ S := by
    intro S; exact Finset.sdiff_sdiff_eq_self (subset_univ S)
  refine Fintype.sum_bijective (fun S => univ \ S) hinv.bijective _ _ fun S => ?_
  simp only [copySplitInd, Finset.sdiff_sdiff_eq_self (subset_univ S)]
  ring

lemma profileFlux_symmDiff_of_not_mem (m : ↥G.edgeFinset → ℕ) (S D : Finset (Copy G m))
    (e : ↥G.edgeFinset) (hD : ∀ i ∈ D, i.1 ≠ e) :
    profileFlux G m (S ∆ D) e = profileFlux G m S e := by
  unfold profileFlux
  congr 1
  ext i
  simp only [mem_filter, mem_symmDiff]
  have := hD i
  tauto

lemma profileFlux_symmDiff_of_fiber (m : ↥G.edgeFinset → ℕ) (S D : Finset (Copy G m))
    (e : ↥G.edgeFinset) (hD : ∀ i : Copy G m, i.1 = e → i ∈ D) :
    profileFlux G m (S ∆ D) e = profileFlux G m (univ \ S) e := by
  unfold profileFlux
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_univ, true_and]
  have := hD i
  tauto

/-- Shifting by copies outside `P` does not change the restriction to `P`. -/
lemma restrictCur_profileFlux_symmDiff (m : ↥G.edgeFinset → ℕ) (S D : Finset (Copy G m))
    (P : Sym2 V → Prop) [DecidablePred P] (hD : ∀ i ∈ D, ¬ P i.1.1) :
    restrictCur G P (profileFlux G m (S ∆ D)) = restrictCur G P (profileFlux G m S) := by
  funext e
  unfold restrictCur
  split_ifs with hP
  · exact profileFlux_symmDiff_of_not_mem G m S D e fun i hi hie =>
      hD i hi (by rw [hie]; exact hP)
  · rfl

lemma profileFlux_add_compl (m : ↥G.edgeFinset → ℕ) (S : Finset (Copy G m)) :
    (fun e => profileFlux G m S e + profileFlux G m (univ \ S) e) = m := by
  funext e
  show profileFlux G m S e + profileFlux G m (univ \ S) e = m e
  have h2 : profileFlux G m (univ \ S) e = m e - profileFlux G m S e :=
    congrFun (profileFlux_compl G m S) e
  have h3 : profileFlux G m S e ≤ m e := profileFlux_le G m S e
  omega

lemma profileFlux_filter (m : ↥G.edgeFinset → ℕ) (P : Sym2 V → Prop) [DecidablePred P] :
    profileFlux G m (univ.filter fun i : Copy G m => P i.1.1) = restrictCur G P m := by
  funext e
  unfold restrictCur
  split_ifs with hP
  · rw [← fiber_card G m e]
    unfold profileFlux
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [h]; exact hP, h⟩
  · unfold profileFlux
    rw [card_eq_zero, filter_eq_empty_iff]
    intro i hi hie
    simp only [mem_filter, mem_univ, true_and] at hi
    exact hP (by rw [← hie]; exact hi)

/-! ## C. The event `ℱ_C` on a set of edges -/

/-- **`m|_P ∈ ℱ_C`**: some sub-current of `m` supported on the edges `P` has sources `C`. -/
def SubSrcOn (P : Sym2 V → Prop) [DecidablePred P] (C : Finset V)
    (m : ↥G.edgeFinset → ℕ) : Prop :=
  ∃ k : ↥G.edgeFinset → ℕ, k ≤ restrictCur G P m ∧ Sharpness.sources G (ofEdgeFun G k) = C

omit [DecidableEq V] in
lemma restrictCur_le (P : Sym2 V → Prop) [DecidablePred P] (m : ↥G.edgeFinset → ℕ) :
    restrictCur G P m ≤ m := fun e => by
  simp only [restrictCur]; split_ifs <;> omega

/-- A witness of `ℱ_C` on `P` as a set of copies on `P`. -/
lemma exists_copySet_of_subSrcOn {P : Sym2 V → Prop} [DecidablePred P] {C : Finset V}
    {m : ↥G.edgeFinset → ℕ} (h : SubSrcOn G P C m) :
    ∃ T : Finset (Copy G m), (∀ i ∈ T, P i.1.1) ∧
      RandomCurrent.sources (endsM G m) T = C := by
  obtain ⟨k, hk, hC⟩ := h
  have hkm : k ≤ m := fun e => (hk e).trans (restrictCur_le G P m e)
  refine ⟨univ.filter (fun i : Copy G m => i.2.val < k i.1), ?_, ?_⟩
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    by_contra hP
    have h1 := hk i.1
    simp only [restrictCur, hP, ite_false] at h1
    omega
  · rw [FluxEdgeCopy.sources_eq, profileFlux_surj G m k hkm, hC]

/-! ## D. Pair weights as sums over copy splits -/

/-- The summed current `n₁ + n₂` of a pair, on edges. -/
def pairSumE (p : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) : ↥G.edgeFinset → ℕ :=
  fun e => p.1 e + p.2 e

lemma pairW_split_eq (β : ℝ) (J : Sym2 V → ℝ) (S₁ S₂ : Finset V) (m : ↥G.edgeFinset → ℕ)
    (K : {p : ↥G.edgeFinset → ℕ // p ≤ m}) (x : ℝ) :
    pairW G β J S₁ S₂ (K.1, fun e => m e - K.1 e) * x =
      (∏ e : ↥G.edgeFinset, (m e).choose (K.1 e)) •
        ((if Sharpness.sources G (ofEdgeFun G K.1) = S₁ then (1 : ℝ) else 0) *
          (if Sharpness.sources G (ofEdgeFun G (fun e => m e - K.1 e)) = S₂ then 1 else 0) *
          weight G β J (ofEdgeFun G m) * x) := by
  rw [nsmul_eq_mul, Nat.cast_prod]
  unfold pairW
  by_cases hA : Sharpness.sources G (ofEdgeFun G K.1) = S₁ <;>
    by_cases hB : Sharpness.sources G (ofEdgeFun G (fun e => m e - K.1 e)) = S₂
  · simp only [hA, hB, ite_true]
    rw [weight_split_eq_binom G β J m K.1 K.2]
    rw [show (∏ e ∈ G.edgeFinset, (Nat.choose ((ofEdgeFun G m) e) ((ofEdgeFun G K.1) e) : ℝ))
          = (∏ e : ↥G.edgeFinset, ((m e).choose (K.1 e) : ℝ)) from by
        rw [← Finset.prod_attach G.edgeFinset
          (fun e => (Nat.choose ((ofEdgeFun G m) e) ((ofEdgeFun G K.1) e) : ℝ))]
        refine Finset.prod_congr rfl (fun e _ => ?_)
        unfold ofEdgeFun; rw [dite_eq_left e.2, dite_eq_left e.2]]
    ring
  · simp [hA, hB]
  · simp [hA, hB]
  · simp [hA, hB]

/-- **Copy form of a pair integral.** For a bounded observable `g` of the two currents,
`Z^{S₁,S₂}[g(n₁, n₂)] = Σ_m w(m) Σ_{S ⊆ copies(m)} 1[∂S = S₁, ∂Sᶜ = S₂] g(S, Sᶜ)`. -/
theorem wInt_pairW_eq_copy {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (S₁ S₂ : Finset V)
    (g : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) → ℝ) {c : ℝ} (hg : ∀ a b, |g a b| ≤ c) :
    wInt (pairW G β J S₁ S₂) (fun p => g p.1 p.2) =
      ∑' m : ↥G.edgeFinset → ℕ, (∑ S : Finset (Copy G m), copySplitInd G m S₁ S₂ S *
        g (profileFlux G m S) (profileFlux G m (univ \ S))) * weight G β J (ofEdgeFun G m) := by
  classical
  have hs : Summable fun p : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
      pairW G β J S₁ S₂ p * g p.1 p.2 :=
    summable_mul_of_abs_le (summable_pairW G β J S₁ S₂) (pairW_nonneg G hβ hJ S₁ S₂)
      fun p => hg p.1 p.2
  have h1 := (pairEquivSigma (E := ↥G.edgeFinset)).symm.tsum_eq
    (fun p => pairW G β J S₁ S₂ p * g p.1 p.2)
  have hs' := ((pairEquivSigma (E := ↥G.edgeFinset)).symm.summable_iff
    (f := fun p => pairW G β J S₁ S₂ p * g p.1 p.2)).2 hs
  rw [Function.comp_def] at hs'
  unfold wInt
  rw [← h1, Summable.tsum_sigma' (fun _ => (hasSum_fintype _).summable) hs']
  refine tsum_congr fun m => ?_
  rw [tsum_fintype]
  simp only [pairEquivSigma, Equiv.coe_fn_symm_mk]
  rw [Finset.sum_congr rfl fun K _ => pairW_split_eq G β J S₁ S₂ m K _]
  rw [flux_edgecopy_bridge G m (fun k =>
    (if Sharpness.sources G (ofEdgeFun G k) = S₁ then (1 : ℝ) else 0) *
      (if Sharpness.sources G (ofEdgeFun G (fun e => m e - k e)) = S₂ then 1 else 0) *
      weight G β J (ofEdgeFun G m) * g k (fun e => m e - k e))]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← profileFlux_compl G m S]
  unfold copySplitInd
  rw [FluxEdgeCopy.sources_eq, FluxEdgeCopy.sources_eq]
  ring

/-- **Generic coupling bound.** If two bounded observables have equal copy sums on every summed
current `m` with `Good m`, their pair integrals differ by at most the weight of `¬ Good`. -/
theorem abs_wInt_pairW_sub_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (S₁ S₂ : Finset V)
    (f₁ f₂ : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) → ℝ)
    (hf₁ : ∀ a b, 0 ≤ f₁ a b ∧ f₁ a b ≤ 1) (hf₂ : ∀ a b, 0 ≤ f₂ a b ∧ f₂ a b ≤ 1)
    (Good : (↥G.edgeFinset → ℕ) → Prop) [DecidablePred Good]
    (hcopy : ∀ m, Good m →
      ∑ S : Finset (Copy G m), copySplitInd G m S₁ S₂ S *
          f₁ (profileFlux G m S) (profileFlux G m (univ \ S)) =
        ∑ S : Finset (Copy G m), copySplitInd G m S₁ S₂ S *
          f₂ (profileFlux G m S) (profileFlux G m (univ \ S))) :
    |wInt (pairW G β J S₁ S₂) (fun p => f₁ p.1 p.2) -
        wInt (pairW G β J S₁ S₂) (fun p => f₂ p.1 p.2)| ≤
      wInt (pairW G β J S₁ S₂) (fun p => if Good (pairSumE G p) then 0 else 1) := by
  set w := pairW G β J S₁ S₂
  have hw := summable_pairW G β J S₁ S₂
  have hw0 := pairW_nonneg G hβ hJ S₁ S₂
  have hb₁ : ∀ a b, |f₁ a b| ≤ 1 := fun a b =>
    abs_le.2 ⟨by linarith [(hf₁ a b).1], (hf₁ a b).2⟩
  have hb₂ : ∀ a b, |f₂ a b| ≤ 1 := fun a b =>
    abs_le.2 ⟨by linarith [(hf₂ a b).1], (hf₂ a b).2⟩
  -- the good part vanishes
  set g : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) → ℝ := fun a b =>
    (f₁ a b - f₂ a b) * (if Good (pairSumE G (a, b)) then 1 else 0) with hgdef
  have hgb : ∀ a b, |g a b| ≤ 1 := fun a b => by
    have := hf₁ a b; have := hf₂ a b
    simp only [hgdef]
    split_ifs
    · rw [mul_one, abs_le]; constructor <;> linarith
    · simp
  have hgood : wInt w (fun p => g p.1 p.2) = 0 := by
    rw [wInt_pairW_eq_copy G hβ hJ S₁ S₂ g hgb]
    refine (tsum_congr fun m => ?_).trans tsum_zero
    have hsum : ∀ S : Finset (Copy G m),
        pairSumE G (profileFlux G m S, profileFlux G m (univ \ S)) = m := fun S =>
      profileFlux_add_compl G m S
    by_cases hm : Good m
    · simp only [hgdef, hsum, hm, ite_true, mul_one, mul_sub, Finset.sum_sub_distrib,
        hcopy m hm, sub_self, zero_mul]
    · simp only [hgdef, hsum, hm, ite_false, mul_zero, Finset.sum_const_zero, zero_mul]
  have s₁ := summable_mul_of_abs_le hw hw0 (f := fun p => f₁ p.1 p.2) fun p => hb₁ p.1 p.2
  have s₂ := summable_mul_of_abs_le hw hw0 (f := fun p => f₂ p.1 p.2) fun p => hb₂ p.1 p.2
  have hd : ∀ p : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ), |f₁ p.1 p.2 - f₂ p.1 p.2| ≤ 1 :=
    fun p => by
      have := hf₁ p.1 p.2; have := hf₂ p.1 p.2
      rw [abs_le]; constructor <;> linarith
  have s₃ := summable_mul_of_abs_le hw hw0 hd
  have s₄ := summable_mul_of_abs_le hw hw0 (f := fun p => g p.1 p.2) fun p => hgb p.1 p.2
  have hsplit : wInt w (fun p => f₁ p.1 p.2) - wInt w (fun p => f₂ p.1 p.2) =
      wInt w (fun p => (f₁ p.1 p.2 - f₂ p.1 p.2) *
        (if Good (pairSumE G p) then 0 else 1)) := by
    rw [← wInt_sub_eq s₁ s₂]
    have : wInt w (fun p => (f₁ p.1 p.2 - f₂ p.1 p.2) * (if Good (pairSumE G p) then 0 else 1)) =
        wInt w (fun p => (f₁ p.1 p.2 - f₂ p.1 p.2) - g p.1 p.2) := by
      congr 1
      funext p
      simp only [hgdef]
      split_ifs <;> ring
    rw [this, wInt_sub_eq s₃ s₄, hgood, sub_zero]
  rw [hsplit]
  refine abs_wInt_le_wInt hw hw0 (c := 1) (fun p => ?_) (fun p => ?_)
  · split_ifs
    · simp
    · rw [mul_one]; exact hd p
  · split_ifs <;> simp

/-! ## E. Part 1: subgraph switching coupling -/

/-- **Copy form of the coupling.** On a summed current `m` whose `E_out` part carries a
sub-current with sources `B₁ ∆ B₂`, the inner restriction of the first current has the same
copy sum as that of the second. -/
theorem copy_innerSwap (m : ↥G.edgeFinset → ℕ) (Pin : Sym2 V → Prop) [DecidablePred Pin]
    (A B₁ B₂ : Finset V) (hsub : SubSrcOn G (fun e => ¬ Pin e) (B₁ ∆ B₂) m)
    (f : (↥G.edgeFinset → ℕ) → ℝ) :
    ∑ S : Finset (Copy G m), copySplitInd G m (A ∆ B₁) (A ∆ B₂) S *
        f (restrictCur G Pin (profileFlux G m S)) =
      ∑ S : Finset (Copy G m), copySplitInd G m (A ∆ B₁) (A ∆ B₂) S *
        f (restrictCur G Pin (profileFlux G m (univ \ S))) := by
  obtain ⟨T, hTout, hTsrc⟩ := exists_copySet_of_subSrcOn G hsub
  rw [sum_copySplitInd_shift G m _ _ T, hTsrc]
  have h1 : A ∆ B₁ ∆ (B₁ ∆ B₂) = A ∆ B₂ := by
    rw [symmDiff_assoc, ← symmDiff_assoc B₁, symmDiff_self, bot_symmDiff]
  have h2 : A ∆ B₂ ∆ (B₁ ∆ B₂) = A ∆ B₁ := by
    rw [symmDiff_comm B₁ B₂, symmDiff_assoc, ← symmDiff_assoc B₂, symmDiff_self, bot_symmDiff]
  rw [h1, h2, sum_copySplitInd_compl G m]
  refine sum_congr rfl fun S _ => ?_
  rw [restrictCur_profileFlux_symmDiff G m (univ \ S) T Pin hTout]

open Classical in
/-- **Subgraph switching coupling (P35-C8a part 1).** For sources `A ∆ B₁`, `A ∆ B₂` and any
event `F` of the restriction to the inner edges `Pin`,
`|Z^{A∆B₁}[n|_in ∈ F] Z^{A∆B₂} - Z^{A∆B₁} Z^{A∆B₂}[n|_in ∈ F]|`
`≤ Z^{A∆B₁, A∆B₂}[(n₁ + n₂)|_out ∉ ℱ_{B₁∆B₂}]`. Divided by `Z^{A∆B₁} Z^{A∆B₂}` this is the
total-variation bound `‖P^{A∆B₁}|_in - P^{A∆B₂}|_in‖ ≤ P^{A∆B₁,A∆B₂}[(n₁+n₂)|_out ∉ ℱ_{B₁∆B₂}]`
(`F` is arbitrary). -/
theorem switchingCoupling_TV {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (Pin : Sym2 V → Prop) [DecidablePred Pin]
    (A B₁ B₂ : Finset V) (F : Set (↥G.edgeFinset → ℕ)) :
    |wInt (singleW G β J (A ∆ B₁)) (fun n => if restrictCur G Pin n ∈ F then 1 else 0) *
          wInt (singleW G β J (A ∆ B₂)) (fun _ => 1) -
        wInt (singleW G β J (A ∆ B₁)) (fun _ => 1) *
          wInt (singleW G β J (A ∆ B₂)) (fun n => if restrictCur G Pin n ∈ F then 1 else 0)| ≤
      wInt (pairW G β J (A ∆ B₁) (A ∆ B₂))
        (fun p => if SubSrcOn G (fun e => ¬ Pin e) (B₁ ∆ B₂) (pairSumE G p) then 0 else 1) := by
  classical
  have hs := fun S => summable_singleW G β J S
  have h0 := fun S => singleW_nonneg G hβ hJ S
  have hi : ∀ n : ↥G.edgeFinset → ℕ, |(if restrictCur G Pin n ∈ F then (1 : ℝ) else 0)| ≤ 1 :=
    fun n => abs_ite_one_zero_le _
  have h1 : ∀ _n : ↥G.edgeFinset → ℕ, |(1 : ℝ)| ≤ 1 := fun _ => by simp
  rw [← wInt_prodW_mul (hs _) (hs _) (h0 _) (h0 _) hi h1,
    ← wInt_prodW_mul (hs _) (hs _) (h0 _) (h0 _) h1 hi, ← pairW_eq_prodW]
  have := abs_wInt_pairW_sub_le G hβ hJ (A ∆ B₁) (A ∆ B₂)
    (fun a _ => (if restrictCur G Pin a ∈ F then 1 else 0) * 1)
    (fun _ b => 1 * (if restrictCur G Pin b ∈ F then 1 else 0))
    (fun a _ => by split_ifs <;> norm_num) (fun _ b => by split_ifs <;> norm_num)
    (SubSrcOn G (fun e => ¬ Pin e) (B₁ ∆ B₂)) fun m hm => by
      simp only [mul_one, one_mul]
      exact copy_innerSwap G m Pin A B₁ B₂ hm (fun a => if a ∈ F then 1 else 0)
  exact this

/-! ## F. Part 2: the three-region joint TV bound -/

/-- **Copy form of the three-region coupling.** If the buffer part of `m` carries a sub-current
with sources `∂(m|_ext)`, the copy sum of `K(n₁|_in, n₁|_ext)` equals that of
`K(n₁|_in, n₂|_ext)` (both currents with sources `A`). One involution does it:
`S ↦ S ∆ (X_ext ∆ T)` with `X_ext` all exterior copies and `T` the buffer witness. -/
theorem copy_extSwap (m : ↥G.edgeFinset → ℕ) (Pin Pext : Sym2 V → Prop) [DecidablePred Pin]
    [DecidablePred Pext] (hdisj : ∀ e, ¬ (Pin e ∧ Pext e)) (A : Finset V)
    (hsub : SubSrcOn G (fun e => ¬ Pin e ∧ ¬ Pext e)
      (Sharpness.sources G (ofEdgeFun G (restrictCur G Pext m))) m)
    (k : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) → ℝ) :
    ∑ S : Finset (Copy G m), copySplitInd G m A A S *
        k (restrictCur G Pin (profileFlux G m S)) (restrictCur G Pext (profileFlux G m S)) =
      ∑ S : Finset (Copy G m), copySplitInd G m A A S *
        k (restrictCur G Pin (profileFlux G m S))
          (restrictCur G Pext (profileFlux G m (univ \ S))) := by
  obtain ⟨T, hTbuf, hTsrc⟩ := exists_copySet_of_subSrcOn G hsub
  set X : Finset (Copy G m) := univ.filter fun i : Copy G m => Pext i.1.1 with hX
  have hXsrc : RandomCurrent.sources (endsM G m) X =
      Sharpness.sources G (ofEdgeFun G (restrictCur G Pext m)) := by
    rw [FluxEdgeCopy.sources_eq, hX, profileFlux_filter]
  have hD : RandomCurrent.sources (endsM G m) (X ∆ T) = ∅ := by
    rw [RandomCurrent.sources_symmDiff, hXsrc, hTsrc, symmDiff_self]; rfl
  have hA : A ∆ (∅ : Finset V) = A := by simp
  rw [sum_copySplitInd_shift G m A A (X ∆ T), hD, hA]
  refine sum_congr rfl fun S _ => ?_
  congr 2
  · refine restrictCur_profileFlux_symmDiff G m S (X ∆ T) Pin fun i hi => ?_
    rcases mem_symmDiff.1 hi with ⟨hiX, _⟩ | ⟨hiT, _⟩
    · simp only [hX, mem_filter, mem_univ, true_and] at hiX
      exact fun hP => hdisj _ ⟨hP, hiX⟩
    · exact (hTbuf i hiT).1
  · funext e
    unfold restrictCur
    split_ifs with hP
    · refine profileFlux_symmDiff_of_fiber G m S (X ∆ T) e fun i hie => ?_
      have hiX : i ∈ X := by
        simp only [hX, mem_filter, mem_univ, true_and]; rw [hie]; exact hP
      have hiT : i ∉ T := fun h => (hTbuf i h).2 (by rw [hie]; exact hP)
      exact mem_symmDiff.2 (Or.inl ⟨hiX, hiT⟩)
    · rfl

open Classical in
/-- **Three-region joint TV bound (P35-C8a part 2).** For disjoint inner and exterior edge sets
(the buffer is the rest) and any joint event `K` of the inner and exterior restrictions,
`|Z^A[K(n|_in, n|_ext)] Z^A - Z^{A,A}[K(n₁|_in, n₂|_ext)]|`
`≤ Z^{A,A}[(n₁ + n₂)|_buf ∉ ℱ_{∂((n₁+n₂)|_ext)}]`.
The subtracted term is `Z^A ⊗ Z^A` of the product event, i.e. `(P^A|_in ⊗ P^A|_ext)(K)`. -/
theorem jointTV_threeRegion {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (Pin Pext : Sym2 V → Prop) [DecidablePred Pin]
    [DecidablePred Pext] (hdisj : ∀ e, ¬ (Pin e ∧ Pext e)) (A : Finset V)
    (K : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) → Prop) :
    |wInt (singleW G β J A)
          (fun n => if K (restrictCur G Pin n) (restrictCur G Pext n) then 1 else 0) *
          wInt (singleW G β J A) (fun _ => 1) -
        wInt (pairW G β J A A)
          (fun p => if K (restrictCur G Pin p.1) (restrictCur G Pext p.2) then 1 else 0)| ≤
      wInt (pairW G β J A A) (fun p => if SubSrcOn G (fun e => ¬ Pin e ∧ ¬ Pext e)
          (Sharpness.sources G (ofEdgeFun G (restrictCur G Pext (pairSumE G p))))
          (pairSumE G p) then 0 else 1) := by
  classical
  have hs := summable_singleW G β J A
  have h0 := singleW_nonneg G hβ hJ A
  have hi : ∀ n : ↥G.edgeFinset → ℕ,
      |(if K (restrictCur G Pin n) (restrictCur G Pext n) then (1 : ℝ) else 0)| ≤ 1 :=
    fun n => abs_ite_one_zero_le _
  have h1 : ∀ _n : ↥G.edgeFinset → ℕ, |(1 : ℝ)| ≤ 1 := fun _ => by simp
  rw [← wInt_prodW_mul hs hs h0 h0 hi h1, ← pairW_eq_prodW]
  have := abs_wInt_pairW_sub_le G hβ hJ A A
    (fun a _ => (if K (restrictCur G Pin a) (restrictCur G Pext a) then 1 else 0) * 1)
    (fun a b => if K (restrictCur G Pin a) (restrictCur G Pext b) then 1 else 0)
    (fun a _ => by split_ifs <;> norm_num) (fun a b => by split_ifs <;> norm_num)
    (fun m => SubSrcOn G (fun e => ¬ Pin e ∧ ¬ Pext e)
      (Sharpness.sources G (ofEdgeFun G (restrictCur G Pext m))) m) fun m hm => by
      simp only [mul_one]
      exact copy_extSwap G m Pin Pext hdisj A hm
        (fun a b => if K a b then 1 else 0)
  exact this

open Classical in
/-- **Rectangle form.** The inner/outer defect of one current, times its partition function, is
at most the buffer switching failure weight. -/
theorem abs_innerOuterDefect_singleW_mul_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (Pin Pext : Sym2 V → Prop) [DecidablePred Pin]
    [DecidablePred Pext] (hdisj : ∀ e, ¬ (Pin e ∧ Pext e)) (A : Finset V)
    (F B : Set (↥G.edgeFinset → ℕ)) :
    |innerOuterDefect (singleW G β J A) (restrictCur G Pin) (restrictCur G Pext) F B| *
        wInt (singleW G β J A) (fun _ => 1) ≤
      wInt (pairW G β J A A) (fun p => if SubSrcOn G (fun e => ¬ Pin e ∧ ¬ Pext e)
          (Sharpness.sources G (ofEdgeFun G (restrictCur G Pext (pairSumE G p))))
          (pairSumE G p) then 0 else 1) := by
  classical
  have hs := summable_singleW G β J A
  have h0 := singleW_nonneg G hβ hJ A
  have hbad0 : 0 ≤ wInt (pairW G β J A A) (fun p => if SubSrcOn G (fun e => ¬ Pin e ∧ ¬ Pext e)
      (Sharpness.sources G (ofEdgeFun G (restrictCur G Pext (pairSumE G p))))
      (pairSumE G p) then 0 else 1) :=
    wInt_nonneg (pairW_nonneg G hβ hJ A A) fun p => by split_ifs <;> norm_num
  have hT := jointTV_threeRegion G hβ hJ Pin Pext hdisj A (fun a b => a ∈ F ∧ b ∈ B)
  have hprod : wInt (pairW G β J A A)
      (fun p => if restrictCur G Pin p.1 ∈ F ∧ restrictCur G Pext p.2 ∈ B then 1 else 0) =
      wInt (singleW G β J A) (fun n => if restrictCur G Pin n ∈ F then 1 else 0) *
        wInt (singleW G β J A) (fun n => if restrictCur G Pext n ∈ B then 1 else 0) := by
    rw [pairW_eq_prodW, ← wInt_prodW_mul hs hs h0 h0 (fun n => abs_ite_one_zero_le _)
      (fun n => abs_ite_one_zero_le _)]
    congr 1; funext p; rw [ite_and_eq_mul]
  have hT' : |wInt (singleW G β J A)
        (fun n => if restrictCur G Pin n ∈ F ∧ restrictCur G Pext n ∈ B then 1 else 0) *
        wInt (singleW G β J A) (fun _ => 1) -
      wInt (singleW G β J A) (fun n => if restrictCur G Pin n ∈ F then 1 else 0) *
        wInt (singleW G β J A) (fun n => if restrictCur G Pext n ∈ B then 1 else 0)| ≤
      wInt (pairW G β J A A) (fun p => if SubSrcOn G (fun e => ¬ Pin e ∧ ¬ Pext e)
        (Sharpness.sources G (ofEdgeFun G (restrictCur G Pext (pairSumE G p))))
        (pairSumE G p) then 0 else 1) := by
    rw [← hprod]; convert hT
  unfold innerOuterDefect
  exact abs_sub_div_mul_mul_le (wInt_nonneg h0 fun _ => zero_le_one) hbad0 (by convert hT' using 3)

/-! ## G. Part 3: the connectivity criterion -/

omit [Fintype V] [DecidableEq V] in
lemma connK_trans {ι : Type*} (ends : ι → Sym2 V) (K : Finset ι) {a b c : V}
    (h₁ : RandomCurrent.connK ends K a b) (h₂ : RandomCurrent.connK ends K b c) :
    RandomCurrent.connK ends K a c :=
  Relation.ReflTransGen.trans h₁ h₂

open Classical in
/-- **Copy form of the criterion.** If every cluster of the copies of `m` meets `C` evenly, some
copy set has sources `C`. -/
theorem exists_copy_sources_of_even (m : ↥G.edgeFinset → ℕ) (C : Finset V)
    (h : ∀ x ∈ C, Even (C.filter fun y => RandomCurrent.connK (endsM G m) univ x y).card) :
    ∃ Q : Finset (Copy G m), RandomCurrent.sources (endsM G m) Q = C := by
  classical
  induction hn : C.card using Nat.strong_induction_on generalizing C with
  | _ n ih =>
  rcases C.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · exact ⟨∅, by ext x; simp [RandomCurrent.degK]⟩
  set conn := RandomCurrent.connK (endsM G m) univ
  have hcc : c ∈ C.filter fun y => conn c y := mem_filter.2 ⟨hc, Relation.ReflTransGen.refl⟩
  have hcard : 1 < #(C.filter fun y => conn c y) := by
    obtain ⟨r, hr⟩ := h c hc
    have := card_pos.2 ⟨c, hcc⟩
    omega
  obtain ⟨c', hc'F, hne⟩ := exists_mem_ne hcard c
  obtain ⟨hc', hcc'⟩ := mem_filter.1 hc'F
  obtain ⟨P, -, hP⟩ := RandomCurrent.exists_conn_set (endsM G m) univ hcc' hne.symm
  set C' := C \ {c, c'} with hC'
  have hsub : ({c, c'} : Finset V) ⊆ C := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  have hpair : #({c, c'} : Finset V) = 2 := card_pair hne.symm
  have hlt : C'.card < n := by
    have := card_le_card hsub
    rw [hpair] at this
    rw [hC', card_sdiff_of_subset hsub, hpair]; omega
  have hC'even : ∀ x ∈ C', Even (C'.filter fun y => conn x y).card := by
    intro x hx
    have hxC : x ∈ C := (Finset.mem_sdiff.1 hx).1
    by_cases hxc : conn x c
    · have hxc' : conn x c' := connK_trans _ _ hxc hcc'
      have hsub' : ({c, c'} : Finset V) ⊆ C.filter fun y => conn x y := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact mem_filter.2 ⟨hc, hxc⟩
        · exact mem_filter.2 ⟨hc', hxc'⟩
      have heq : C'.filter (fun y => conn x y) = (C.filter fun y => conn x y) \ {c, c'} := by
        ext y; simp only [hC', mem_filter, Finset.mem_sdiff]; tauto
      rw [heq, card_sdiff_of_subset hsub', hpair]
      obtain ⟨r, hr⟩ := h x hxC
      have := card_le_card hsub'
      rw [hpair] at this
      exact ⟨r - 1, by omega⟩
    · have hxc' : ¬ conn x c' := fun h' =>
        hxc (connK_trans _ _ h' (RandomCurrent.connK_symm _ _ hcc'))
      have heq : C'.filter (fun y => conn x y) = C.filter fun y => conn x y := by
        ext y
        simp only [hC', mem_filter, Finset.mem_sdiff, mem_insert, mem_singleton]
        constructor
        · exact fun h' => ⟨h'.1.1, h'.2⟩
        · rintro ⟨hy, hxy⟩
          refine ⟨⟨hy, ?_⟩, hxy⟩
          rintro (rfl | rfl)
          · exact hxc hxy
          · exact hxc' hxy
      rw [heq]; exact h x hxC
  obtain ⟨Q', hQ'⟩ := ih _ hlt C' hC'even rfl
  refine ⟨Q' ∆ P, ?_⟩
  rw [RandomCurrent.sources_symmDiff, hQ', hP]
  ext y
  simp only [hC', mem_symmDiff, Finset.mem_sdiff]
  have := @hsub y
  tauto

open Classical in
/-- **Connectivity criterion (P35-C8a part 3).** `m|_P ∈ ℱ_C` whenever every cluster of `m|_P`
meets `C` in an even number of points. -/
theorem subSrcOn_of_even_components (P : Sym2 V → Prop) [DecidablePred P] (C : Finset V)
    (m : ↥G.edgeFinset → ℕ)
    (h : ∀ x ∈ C, Even (C.filter fun y =>
      CurrentConnected G (ofEdgeFun G (restrictCur G P m)) x y).card) :
    SubSrcOn G P C m := by
  classical
  obtain ⟨Q, hQ⟩ := exists_copy_sources_of_even G (restrictCur G P m) C fun x hx => by
    simp_rw [connK_univ_iff]; exact h x hx
  exact ⟨profileFlux G _ Q, profileFlux_le G _ Q, by rw [← FluxEdgeCopy.sources_eq, hQ]⟩

open Classical in
/-- **One cluster.** If all of `C` lies in one cluster of `m|_P` and `#C` is even, then
`m|_P ∈ ℱ_C`. -/
theorem subSrcOn_of_connected (P : Sym2 V → Prop) [DecidablePred P] (C : Finset V)
    (m : ↥G.edgeFinset → ℕ) (hC : Even C.card)
    (hconn : ∀ x ∈ C, ∀ y ∈ C, CurrentConnected G (ofEdgeFun G (restrictCur G P m)) x y) :
    SubSrcOn G P C m := by
  refine subSrcOn_of_even_components G P C m fun x hx => ?_
  rw [filter_true_of_mem fun y hy => hconn x hx y hy]
  exact hC

end Copies

/-! ## H. Plug-in for P35-C7a: single-current box mixing from buffer switching -/

open Classical in
/-- **Named Prop (P35-C8a-T): buffer switching.** Eventually in `R` and `n`, for every chosen
block `j`, every `u` and every source `x` with `|x - u|_∞ ≥ ρout R j`, the weight under
`Z^{xu} ⊗ Z^{xu}` of the event that the buffer part of `n₁ + n₂` (edges neither inside
`B(u, ρin)` nor outside `B(u, ρout)`) carries no sub-current with sources `∂((n₁ + n₂)|_ext)`
is at most `ε R (Z^{xu})²`. `ε ≡ 1` is proved (`bufferSwitch_one`). -/
def InfVol4SingleCurrentBufferSwitch (T : ℕ → Finset ℕ) (ρin ρout : ℕ → ℕ → ℕ) (ε : ℕ → ℝ) :
    Prop :=
  ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x : {v // v ∈ boxFinset 4 n},
    ρout R j ≤ supDist u.1 x.1 →
      wInt (pairW (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc x u) (pairSrc x u))
        (fun p => if SubSrcOn (graphS 4 (boxFinset 4 n)) (fun e => ¬ ivInnerEdge n u (ρin R j) e ∧
            ¬ ivOuterEdge n u (ρout R j) e)
          (Sharpness.sources (graphS 4 (boxFinset 4 n)) (ofEdgeFun (graphS 4 (boxFinset 4 n))
            (restrictCur (graphS 4 (boxFinset 4 n)) (ivOuterEdge n u (ρout R j))
              (pairSumE (graphS 4 (boxFinset 4 n)) p))))
          (pairSumE (graphS 4 (boxFinset 4 n)) p) then 0 else 1) ≤
        ε R * wInt (ivSingleW n x u) (fun _ => 1) ^ 2

/-- The inner and outer edge sets of `B(u, ρin) ⊆ B(u, ρout)` are disjoint. -/
lemma ivInner_ivOuter_disjoint {n : ℕ} (u : {v // v ∈ boxFinset 4 n}) {r s : ℕ} (hrs : r ≤ s)
    (e : Sym2 {v // v ∈ boxFinset 4 n}) : ¬ (ivInnerEdge n u r e ∧ ivOuterEdge n u s e) := by
  rintro ⟨h₁, h₂⟩
  induction e using Sym2.ind with
  | _ a b =>
    have := h₁ a (Sym2.mem_mk_left a b)
    have := h₂ a (Sym2.mem_mk_left a b)
    omega

/-- **Sanity:** buffer switching holds with `ε ≡ 1`; its content is `ε → 0`. -/
theorem bufferSwitch_one (T : ℕ → Finset ℕ) (ρin ρout : ℕ → ℕ → ℕ) :
    InfVol4SingleCurrentBufferSwitch T ρin ρout fun _ => 1 := by
  classical
  refine Eventually.of_forall fun R => Eventually.of_forall fun n j _ u x _ => ?_
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hβ := betaC_four_pos.le
  have hs := summable_singleW G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x u)
  have h0 := singleW_nonneg G hβ hJ (pairSrc x u)
  rw [one_mul, sq, ← wInt_one_prodW hs hs h0 h0, ← pairW_eq_prodW]
  refine wInt_mono (pairW_nonneg G hβ hJ _ _)
    (summable_mul_of_abs_le (summable_pairW G _ _ _ _) (pairW_nonneg G hβ hJ _ _) (C := 1)
      fun p => by split_ifs <;> simp)
    (summable_mul_of_abs_le (summable_pairW G _ _ _ _) (pairW_nonneg G hβ hJ _ _) (C := 1)
      fun _ => by simp) fun p => by split_ifs <;> norm_num

/-- **Reduction (P35-C8a → P35-C7a):** buffer switching with `ε` gives
`InfVol4SingleCurrentBoxMixing` with the same `ε` (`abs_innerOuterDefect_singleW_mul_le`). -/
theorem singleCurrentBoxMixing_of_bufferSwitch {T : ℕ → Finset ℕ} {ρin ρout : ℕ → ℕ → ℕ}
    {ε : ℕ → ℝ} (hρ : ∀ R j, ρin R j ≤ ρout R j)
    (h : InfVol4SingleCurrentBufferSwitch T ρin ρout ε) :
    InfVol4SingleCurrentBoxMixing T ρin ρout ε := by
  classical
  filter_upwards [h] with R hR
  filter_upwards [hR] with n hn j hj u x hux A B
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hβ := betaC_four_pos.le
  have hkey := abs_innerOuterDefect_singleW_mul_le G hβ hJ (ivInnerEdge n u (ρin R j))
    (ivOuterEdge n u (ρout R j)) (ivInner_ivOuter_disjoint u (hρ R j)) (pairSrc x u) A B
  have hbad := hn j hj u x hux
  have h0 := singleW_nonneg G hβ hJ (pairSrc x u)
  set Z := wInt (ivSingleW n x u) (fun _ => 1)
  have hZ0 : 0 ≤ Z := wInt_nonneg h0 fun _ => zero_le_one
  rcases hZ0.lt_or_eq with hZ | hZ
  · have : |innerOuterDefect (ivSingleW n x u) (restrictCur _ (ivInnerEdge n u (ρin R j)))
        (restrictCur _ (ivOuterEdge n u (ρout R j))) A B| * Z ≤ ε R * Z * Z := by
      calc _ ≤ _ := hkey
        _ ≤ ε R * Z ^ 2 := hbad
        _ = ε R * Z * Z := by ring
    exact le_of_mul_le_mul_right this hZ
  · have := abs_innerOuterDefect_le (summable_singleW G _ _ _) h0
      (restrictCur _ (ivInnerEdge n u (ρin R j))) (restrictCur _ (ivOuterEdge n u (ρout R j))) A B
    rw [← hZ, mul_zero]
    exact this.trans_eq hZ.symm

end Triviality
end Ising
end StatMech
