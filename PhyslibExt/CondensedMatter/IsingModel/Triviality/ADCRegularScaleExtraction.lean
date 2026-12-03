/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCSeparatedQuadrupleFullRate

/-!
# Regular Scales and Box Doubling for the Critical `d = 4` Ising Model

The 4D critical-box CLTs of `ADCSeparatedQuadrupleCLT` and `ADCSeparatedQuadrupleFullRate`
assume the box-doubling regularity

`hdbl : ∀ᶠ R, ∑_{z ∈ B_{4R}} G(z) ≤ C_dbl ∑_{z ∈ B_R} ⟨σ₀ σ_z⟩_{B_R}`,

with `G = freePhysTwoPoint 4 β_c(4)` the infinite-volume two-point function and `⟨·⟩_{B_R}` the
free-boundary state on the box `B_R`. This module splits `hdbl` into two halves and proves the
first one.

1. **Infinite-volume doubling (proved, no hypothesis).** The Messager–Miracle-Solé parity
   monotonicity `G(…, a + 2, …) ≤ G(…, a, …)` (for `a ≥ 0`) together with the sign symmetries of
   `G` gives `G(z) ≤ G(ψ z)` for the coordinatewise contraction
   `ψ(n) = 2 ⌊|n| / 16⌋ + (|n| mod 2)`, which maps `B_{4R}` into `B_R` (for `R ≥ 2`) and is at
   most `32⁴`-to-one. Hence `∑_{B_{4R}} G ≤ 32⁴ ∑_{B_R} G` (`ising4d_critical_ball_doubling`).
2. **Infinite-volume versus free-boundary comparison (named Prop).** `Box4FreeBCComparison`
   asks for `∑_{B_R} G ≤ C ∑_{B_R} ⟨σ₀ σ_z⟩_{B_R}` for all large `R`.

`hdbl_iff_box4FreeBCComparison` shows that `hdbl` (for some `C_dbl > 0`) is *equivalent* to
`Box4FreeBCComparison`, so after part 1 the comparison is exactly what `hdbl` still asks for.
The infrared bound and Simon's lower bound only give `c R ≤ ∑_{B_R} ⟨σ₀ σ_z⟩_{B_R}` and
`∑_{B_R} G ≤ C R²`, which do not close it.

3. **Regular-scale extraction (proved, no hypothesis).** For the free-boundary box susceptibility
   `f(R) = ∑_{B_R} ⟨σ₀ σ_z⟩_{B_R}`, which is nondecreasing in `R` (Griffiths), at least half of
   the scales `4ᵏ`, up to a fixed number, are regular: `f(4^{k+1}) ≤ 256 f(4ᵏ)`
   (`box4_free_regular_scales`). The proof is the pigeonhole bound
   `A^{#irregular scales below N} u₀ ≤ u_N` of `regular_scale_pigeonhole`, with
   `f(1) ≥ c` (Simon) and `f(R) ≤ C R²` (infrared bound).

## Main results

* `ising4d_critical_ball_doubling`: `∑_{B_{4R}} G ≤ 32⁴ ∑_{B_R} G` for every `R ≥ 2`.
* `hdbl_of_box4FreeBCComparison`, `box4FreeBCComparison_of_hdbl`,
  `hdbl_iff_box4FreeBCComparison`.
* `adc_4d_critical_box_gaussian_clt_of_separated_multiplicity_full_rate_of_freeBC`: the
  full-rate CLT of `ADCSeparatedQuadrupleFullRate` with `hdbl` replaced by
  `Box4FreeBCComparison`.
* `regular_scale_pigeonhole`, `box4_free_susc_mono`, `box4_free_regular_scales`.

## References

- A. Messager and S. Miracle-Solé, *Correlation functions and boundary conditions in the Ising
  ferromagnet*, J. Stat. Phys. 17 (1977), 245–262.
- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴₄ models*, Ann. of Math. 194 (2021), 163–235, Section 5 (regular scales).
-/

@[expose] public section

open Filter Finset
open scoped BigOperators

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared

variable {β : ℝ}

/-! ## A. Parity monotonicity in every coordinate -/

section Parity

/-- Iterating a two-step decrease: if `f (a + 2) ≤ f a` for `a ≥ 0`, then `f a ≤ f a'` whenever
`0 ≤ a' ≤ a` and `a - a'` is even. -/
lemma rse_iterate_step (f : ℤ → ℝ) (hstep : ∀ a : ℤ, 0 ≤ a → f (a + 2) ≤ f a)
    {a a' : ℤ} (ha' : 0 ≤ a') (hle : a' ≤ a) (hpar : 2 ∣ a - a') : f a ≤ f a' := by
  obtain ⟨k, hk⟩ := hpar
  have hk0 : 0 ≤ k := by omega
  lift k to ℕ using hk0
  have hiter : ∀ j : ℕ, f (a' + 2 * j) ≤ f a' := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h := hstep (a' + 2 * j) (by positivity)
      have he : a' + 2 * j + 2 = a' + 2 * ((j + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [he] at h
      exact h.trans ih
  have ha : a = a' + 2 * (k : ℤ) := by omega
  rw [ha]
  exact hiter k

/-- `G(a + 2, b, c, e) ≤ G(a, b, c, e)` for `a ≥ 0`. -/
lemma freePhysTwoPoint4_step0 (hβ : 0 ≤ β) (a b c e : ℤ) (ha : 0 ≤ a) :
    freePhysTwoPoint 4 β ![a + 2, b, c, e] ≤ freePhysTwoPoint 4 β ![a, b, c, e] := by
  rw [freePhysTwoPoint4_swap01 hβ b (a + 2) c e, freePhysTwoPoint4_swap01 hβ b a c e]
  exact freePhysTwoPoint4_step1 hβ b a c e ha

/-- **Parity monotonicity.** For nonnegative coordinates, `G(a, b, c, e) ≤ G(a', b', c', e')`
whenever each primed coordinate is nonnegative, at most the unprimed one, and of the same
parity. -/
theorem freePhysTwoPoint4_le_of_parity_le (hβ : 0 ≤ β) {a b c e a' b' c' e' : ℤ}
    (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hc' : 0 ≤ c') (he' : 0 ≤ e')
    (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) (he : e' ≤ e)
    (pa : 2 ∣ a - a') (pb : 2 ∣ b - b') (pc : 2 ∣ c - c') (pe : 2 ∣ e - e') :
    freePhysTwoPoint 4 β ![a, b, c, e] ≤ freePhysTwoPoint 4 β ![a', b', c', e'] := by
  have h0 : freePhysTwoPoint 4 β ![a, b, c, e] ≤ freePhysTwoPoint 4 β ![a', b, c, e] :=
    rse_iterate_step (fun t => freePhysTwoPoint 4 β ![t, b, c, e])
      (fun t ht => freePhysTwoPoint4_step0 hβ t b c e ht) ha' ha pa
  have h1 : freePhysTwoPoint 4 β ![a', b, c, e] ≤ freePhysTwoPoint 4 β ![a', b', c, e] :=
    rse_iterate_step (fun t => freePhysTwoPoint 4 β ![a', t, c, e])
      (fun t ht => freePhysTwoPoint4_step1 hβ a' t c e ht) hb' hb pb
  have h2 : freePhysTwoPoint 4 β ![a', b', c, e] ≤ freePhysTwoPoint 4 β ![a', b', c', e] :=
    rse_iterate_step (fun t => freePhysTwoPoint 4 β ![a', b', t, e])
      (fun t ht => freePhysTwoPoint4_step2 hβ a' b' t e ht) hc' hc pc
  have h3 : freePhysTwoPoint 4 β ![a', b', c', e] ≤ freePhysTwoPoint 4 β ![a', b', c', e'] :=
    rse_iterate_step (fun t => freePhysTwoPoint 4 β ![a', b', c', t])
      (fun t ht => freePhysTwoPoint4_step3 hβ a' b' c' t ht) he' he pe
  exact h0.trans (h1.trans (h2.trans h3))

end Parity

/-! ## B. The contraction `ψ` and the infinite-volume doubling bound -/

section Doubling

/-- The one-coordinate contraction `ψ(n) = 2 ⌊|n| / 16⌋ + (|n| mod 2)`. -/
def rseContract (n : ℤ) : ℤ :=
  2 * ((n.natAbs / 16 : ℕ) : ℤ) + ((n.natAbs % 2 : ℕ) : ℤ)

lemma rseContract_nonneg (n : ℤ) : 0 ≤ rseContract n := by
  unfold rseContract; positivity

lemma rseContract_le (n : ℤ) : rseContract n ≤ (n.natAbs : ℤ) := by
  unfold rseContract; omega

lemma rseContract_dvd (n : ℤ) : 2 ∣ (n.natAbs : ℤ) - rseContract n := by
  unfold rseContract
  refine ⟨((n.natAbs / 2 : ℕ) : ℤ) - ((n.natAbs / 16 : ℕ) : ℤ), ?_⟩
  omega

lemma rseContract_natAbs_le {n : ℤ} {R : ℕ} (hR : 2 ≤ R) (hn : n.natAbs ≤ 4 * R) :
    (rseContract n).natAbs ≤ R := by
  unfold rseContract
  omega

/-- The coordinatewise contraction `ψ` on `ℤ⁴`. -/
def rseMap (z : Site 4) : Site 4 := fun i => rseContract (z i)

lemma site4_eq_vec (z : Site 4) : z = ![z 0, z 1, z 2, z 3] := by
  funext i; fin_cases i <;> rfl

/-- `G(z) ≤ G(ψ z)` for every `z ∈ ℤ⁴`. -/
theorem freePhysTwoPoint4_le_rseMap (hβ : 0 ≤ β) (z : Site 4) :
    freePhysTwoPoint 4 β z ≤ freePhysTwoPoint 4 β (rseMap z) := by
  have hz := site4_eq_vec z
  have hψ : rseMap z =
      ![rseContract (z 0), rseContract (z 1), rseContract (z 2), rseContract (z 3)] := by
    funext i; fin_cases i <;> rfl
  rw [hψ, show freePhysTwoPoint 4 β z = freePhysTwoPoint 4 β ![z 0, z 1, z 2, z 3] by
    rw [← hz], freePhysTwoPoint4_abs hβ]
  simp only [Int.abs_eq_natAbs]
  exact freePhysTwoPoint4_le_of_parity_le hβ (rseContract_nonneg _) (rseContract_nonneg _)
    (rseContract_nonneg _) (rseContract_nonneg _) (rseContract_le _) (rseContract_le _)
    (rseContract_le _) (rseContract_le _) (rseContract_dvd _) (rseContract_dvd _)
    (rseContract_dvd _) (rseContract_dvd _)

/-- The tag recording what `ψ` forgets in one coordinate: the sign and `|n| mod 16`. -/
def rseTag (n : ℤ) : Bool × Fin 16 :=
  (decide (n < 0), ⟨n.natAbs % 16, Nat.mod_lt _ (by norm_num)⟩)

lemma rseContract_tag_injective {x y : ℤ} (hψ : rseContract x = rseContract y)
    (ht : rseTag x = rseTag y) : x = y := by
  unfold rseContract at hψ
  unfold rseTag at ht
  simp only [Prod.mk.injEq, Fin.mk.injEq, decide_eq_decide] at ht
  obtain ⟨hs, hm⟩ := ht
  have hab : x.natAbs = y.natAbs := by omega
  rcases Int.natAbs_eq x with hx | hx <;> rcases Int.natAbs_eq y with hy | hy <;> omega

/-- The encoding `z ↦ (ψ z, tags of z)` is injective. -/
lemma rseEnc_injective :
    Function.Injective (fun z : Site 4 => (rseMap z, fun i => rseTag (z i))) := by
  intro z w h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  funext i
  exact rseContract_tag_injective (congrFun h1 i) (congrFun h2 i)

lemma rseMap_mem_boxFinset {R : ℕ} (hR : 2 ≤ R) {z : Site 4} (hz : z ∈ boxFinset 4 (4 * R)) :
    rseMap z ∈ boxFinset 4 R := by
  rw [mem_boxFinset] at hz ⊢
  intro i
  exact rseContract_natAbs_le hR (hz i)

/-- **Infinite-volume box doubling at every scale (unconditional).** For every `β ≥ 0` and every
`R ≥ 2`, `∑_{z ∈ B_{4R}} G_β(z) ≤ 32⁴ ∑_{z ∈ B_R} G_β(z)` in `d = 4`. -/
theorem freePhysTwoPoint4_ball_doubling (hβ : 0 ≤ β) {R : ℕ} (hR : 2 ≤ R) :
    ∑ z ∈ boxFinset 4 (4 * R), freePhysTwoPoint 4 β z ≤
      (32 : ℝ) ^ 4 * ∑ z ∈ boxFinset 4 R, freePhysTwoPoint 4 β z := by
  classical
  let enc : Site 4 → Site 4 × (Fin 4 → Bool × Fin 16) := fun z =>
    (rseMap z, fun i => rseTag (z i))
  have hinj : Set.InjOn enc (boxFinset 4 (4 * R) : Set (Site 4)) :=
    fun z _ w _ h => rseEnc_injective h
  calc ∑ z ∈ boxFinset 4 (4 * R), freePhysTwoPoint 4 β z
      ≤ ∑ z ∈ boxFinset 4 (4 * R), freePhysTwoPoint 4 β (enc z).1 :=
        Finset.sum_le_sum fun z _ => freePhysTwoPoint4_le_rseMap hβ z
    _ = ∑ p ∈ (boxFinset 4 (4 * R)).image enc, freePhysTwoPoint 4 β p.1 :=
        (Finset.sum_image (f := fun p => freePhysTwoPoint 4 β p.1) hinj).symm
    _ ≤ ∑ p ∈ boxFinset 4 R ×ˢ (Finset.univ : Finset (Fin 4 → Bool × Fin 16)),
          freePhysTwoPoint 4 β p.1 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => freePhysTwoPoint_nonneg hβ _
        intro p hp
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_product.mpr ⟨rseMap_mem_boxFinset hR hz, Finset.mem_univ _⟩
    _ = (32 : ℝ) ^ 4 * ∑ z ∈ boxFinset 4 R, freePhysTwoPoint 4 β z := by
        rw [Finset.sum_product]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
        rw [Finset.mul_sum]
        norm_num

/-- The critical case: `∑_{B_{4R}} G_{β_c(4)} ≤ 32⁴ ∑_{B_R} G_{β_c(4)}` for every `R ≥ 2`. -/
theorem ising4d_critical_ball_doubling {R : ℕ} (hR : 2 ≤ R) :
    ∑ z ∈ boxFinset 4 (4 * R), freePhysTwoPoint 4 (Ising.betaC 4) z ≤
      (32 : ℝ) ^ 4 * ∑ z ∈ boxFinset 4 R, freePhysTwoPoint 4 (Ising.betaC 4) z :=
  freePhysTwoPoint4_ball_doubling betaC_four_pos.le hR

end Doubling

/-! ## C. `hdbl` is equivalent to the infinite-volume / free-boundary comparison -/

section Comparison

/-- **Named Prop (open here): infinite-volume versus free-boundary box comparison at `β_c(4)`.**
For some `C > 0` and all large `R`, the infinite-volume ball susceptibility on `B_R` is at most
`C` times the free-boundary box susceptibility `∑_{z ∈ B_R} ⟨σ₀ σ_z⟩_{B_R}`. -/
def Box4FreeBCComparison : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop,
    ∑ z ∈ boxFinset 4 R, freePhysTwoPoint 4 (Ising.betaC 4) z ≤
      C * ∑ z ∈ boxFinset 4 R, corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z

/-- `Box4FreeBCComparison` implies the box-doubling hypothesis `hdbl`, with
`C_dbl = 32⁴ C`. -/
theorem hdbl_of_box4FreeBCComparison (h : Box4FreeBCComparison) :
    ∃ C_dbl : ℝ, 0 < C_dbl ∧ ∀ᶠ R : ℕ in atTop,
      ∑ z ∈ boxFinset 4 (4 * R), freePhysTwoPoint 4 (Ising.betaC 4) z ≤
        C_dbl * ∑ z ∈ boxFinset 4 R, corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z := by
  obtain ⟨C, hC, hcmp⟩ := h
  refine ⟨(32 : ℝ) ^ 4 * C, by positivity, ?_⟩
  filter_upwards [hcmp, eventually_ge_atTop 2] with R hR hR2
  calc ∑ z ∈ boxFinset 4 (4 * R), freePhysTwoPoint 4 (Ising.betaC 4) z
      ≤ (32 : ℝ) ^ 4 * ∑ z ∈ boxFinset 4 R, freePhysTwoPoint 4 (Ising.betaC 4) z :=
        ising4d_critical_ball_doubling hR2
    _ ≤ (32 : ℝ) ^ 4 * (C *
          ∑ z ∈ boxFinset 4 R, corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z) :=
        mul_le_mul_of_nonneg_left hR (by positivity)
    _ = (32 : ℝ) ^ 4 * C *
          ∑ z ∈ boxFinset 4 R, corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z := by ring

/-- Conversely, `hdbl` implies `Box4FreeBCComparison` with the same constant. -/
theorem box4FreeBCComparison_of_hdbl {C_dbl : ℝ} (hCdbl : 0 < C_dbl)
    (hdbl : ∀ᶠ R : ℕ in atTop,
      ∑ z ∈ boxFinset 4 (4 * R), freePhysTwoPoint 4 (Ising.betaC 4) z ≤
        C_dbl * ∑ z ∈ boxFinset 4 R, corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z) :
    Box4FreeBCComparison := by
  refine ⟨C_dbl, hCdbl, ?_⟩
  filter_upwards [hdbl] with R hR
  refine le_trans ?_ hR
  exact Finset.sum_le_sum_of_subset_of_nonneg (boxFinset_mono (by omega))
    fun z _ _ => freePhysTwoPoint_nonneg betaC_four_pos.le z

/-- **`hdbl` is exactly the infinite-volume / free-boundary comparison.** -/
theorem hdbl_iff_box4FreeBCComparison :
    (∃ C_dbl : ℝ, 0 < C_dbl ∧ ∀ᶠ R : ℕ in atTop,
      ∑ z ∈ boxFinset 4 (4 * R), freePhysTwoPoint 4 (Ising.betaC 4) z ≤
        C_dbl * ∑ z ∈ boxFinset 4 R, corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z) ↔
      Box4FreeBCComparison :=
  ⟨fun ⟨_, hC, h⟩ => box4FreeBCComparison_of_hdbl hC h, hdbl_of_box4FreeBCComparison⟩

/-- **4D critical-box Gaussian CLT at the full rate, with `hdbl` replaced by
`Box4FreeBCComparison`.** Same conclusion as
`adc_4d_critical_box_gaussian_clt_of_separated_multiplicity_full_rate`; the doubling half of
`hdbl` is supplied by `ising4d_critical_ball_doubling`. -/
theorem adc_4d_critical_box_gaussian_clt_of_separated_multiplicity_full_rate_of_freeBC
    (hcmp : Box4FreeBCComparison)
    (L : ℕ → ℕ) (hL : Tendsto (fun R : ℕ => (L R : ℝ) / R) atTop (nhds 0))
    (M : ℕ → ℝ) (hM_atTop : Tendsto M atTop atTop)
    (hmult : ∀ᶠ R : ℕ in atTop,
      let G := graphS 4 (boxFinset 4 (2 * R))
      ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
        Separated4 (fun a b => supDist a.1 b.1) (L R) x₁ x₂ x₃ x₄ →
          M R * fourCurrentClusterIntersectSum G (Ising.betaC 4) (unitEdgeCoupling G)
              (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ ≤
            fourCurrentIntersectionCardSum G (Ising.betaC 4) (unitEdgeCoupling G)
              (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃) :
    Tendsto
      (fun R : ℕ =>
        let G := graphS 4 (boxFinset 4 (2 * R))
        let m2 := isingExpectation G (Ising.betaC 4) 0
          (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 2)
        let m4 := isingExpectation G (Ising.betaC 4) 0
          (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 4)
        (3 * m2 ^ 2 - m4) / m2 ^ 2)
      atTop (nhds 0) ∧
    ∀ t : ℝ, Tendsto
      (fun R : ℕ =>
        let G := graphS 4 (boxFinset 4 (2 * R))
        let m2 := isingExpectation G (Ising.betaC 4) 0
          (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 2)
        totalSpinCharFun G (Ising.betaC 4) (t / Real.sqrt m2))
      atTop (nhds (Real.exp (-t ^ 2 / 2))) := by
  obtain ⟨C_dbl, hC, hdbl⟩ := hdbl_of_box4FreeBCComparison hcmp
  exact adc_4d_critical_box_gaussian_clt_of_separated_multiplicity_full_rate hC hdbl L hL M
    hM_atTop hmult

end Comparison

/-! ## D. Regular-scale extraction -/

section RegularScales

/-- **Pigeonhole for regular scales.** If `u` is nondecreasing, then for every `A ≥ 0` and `N`,
`A ^ #{k < N : A u_k < u_{k+1}} · u₀ ≤ u_N`. -/
theorem regular_scale_pigeonhole (u : ℕ → ℝ) (hmono : ∀ k, u k ≤ u (k + 1))
    {A : ℝ} (hA : 0 ≤ A) (N : ℕ) :
    A ^ ((Finset.range N).filter (fun k => A * u k < u (k + 1))).card * u 0 ≤ u N := by
  classical
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hnot : N ∉ (Finset.range N).filter (fun k => A * u k < u (k + 1)) := by simp
    split_ifs with hbad
    · rw [Finset.card_insert_of_notMem hnot, pow_succ]
      calc A ^ ((Finset.range N).filter (fun k => A * u k < u (k + 1))).card * A * u 0
          = A * (A ^ ((Finset.range N).filter (fun k => A * u k < u (k + 1))).card * u 0) := by
            ring
        _ ≤ A * u N := mul_le_mul_of_nonneg_left ih hA
        _ ≤ u (N + 1) := hbad.le
    · exact ih.trans (hmono N)

/-- The free-boundary box susceptibility `f(R) = ∑_{z ∈ B_R} ⟨σ₀ σ_z⟩_{B_R}` is nondecreasing
in `R` for every `β ≥ 0` (Griffiths). -/
theorem box4_free_susc_mono (hβ : 0 ≤ β) (R : ℕ) :
    ∑ z ∈ boxFinset 4 R, corrOriginInner 4 β (boxFinset 4 R) z ≤
      ∑ z ∈ boxFinset 4 (R + 1), corrOriginInner 4 β (boxFinset 4 (R + 1)) z := by
  have hsub : boxFinset 4 R ⊆ boxFinset 4 (R + 1) := boxFinset_mono (by omega)
  calc ∑ z ∈ boxFinset 4 R, corrOriginInner 4 β (boxFinset 4 R) z
      ≤ ∑ z ∈ boxFinset 4 R, corrOriginInner 4 β (boxFinset 4 (R + 1)) z := by
        refine Finset.sum_le_sum fun z hz => ?_
        unfold corrOriginInner
        rw [dite_eq_left (origin_mem_boxFinset 4 R), dite_eq_left hz,
          dite_eq_left (origin_mem_boxFinset 4 (R + 1)), dite_eq_left (hsub hz)]
        exact freeCorr_mono_subset hβ hsub ⟨_, origin_mem_boxFinset 4 R⟩ ⟨z, hz⟩
    _ ≤ ∑ z ∈ boxFinset 4 (R + 1), corrOriginInner 4 β (boxFinset 4 (R + 1)) z :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun z _ _ => corrOriginInner_nonneg 4 hβ _ z

/-- **Regular-scale extraction for the critical free-boundary box susceptibility (`d = 4`).**
There is `N₀` such that for every `N`, at most `(N + N₀) / 2` of the scales `k < N` are
irregular, i.e. have `f(4^{k+1}) > 256 f(4ᵏ)`, where `f(R) = ∑_{z ∈ B_R} ⟨σ₀ σ_z⟩_{B_R}` at
`β_c(4)`. -/
theorem box4_free_regular_scales :
    ∃ N₀ : ℕ, ∀ N : ℕ,
      2 * ((Finset.range N).filter (fun k =>
          256 * ∑ z ∈ boxFinset 4 (4 ^ k),
              corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 (4 ^ k)) z <
            ∑ z ∈ boxFinset 4 (4 ^ (k + 1)),
              corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 (4 ^ (k + 1))) z)).card ≤
        N + N₀ := by
  classical
  set f : ℕ → ℝ := fun R =>
    ∑ z ∈ boxFinset 4 R, corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z with hf
  set u : ℕ → ℝ := fun k => f (4 ^ k) with hu
  have hβc := betaC_four_pos
  have fmono : Monotone f := monotone_nat_of_le_succ fun R => box4_free_susc_mono hβc.le R
  have hmono : ∀ k, u k ≤ u (k + 1) := fun k =>
    fmono (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
  -- lower bound at the first scale (Simon)
  set c : ℝ := (1 + 1) / (2 * 4 * Real.tanh (Ising.betaC 4)) with hc
  have htanh : 0 < Real.tanh (Ising.betaC 4) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hβc) (Real.cosh_pos _)
  have hcpos : 0 < c := by rw [hc]; positivity
  have hu0 : c ≤ u 0 := by
    rw [hc]
    simpa [hu, hf] using (critical_ising_ball_susceptibility_ge (d := 4) (by omega) 1).1
  -- upper bound (infrared)
  obtain ⟨C0, hC0, hball⟩ := critical_ising_ball_susceptibility_le_dim_ge_three (d := 4) (by omega)
  set K : ℝ := C0 / Ising.betaC 4 * 9 with hK
  have hKpos : 0 < K := by rw [hK]; positivity
  have huN : ∀ N : ℕ, u N ≤ K * 16 ^ N := by
    intro N
    have h1 := (critical_ising_ball_susceptibility_ge (d := 4) (by omega) (4 ^ N)).2
    have h2 := hball (4 ^ N)
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    have h3 : ((2 * (4 ^ N : ℕ) + 1 : ℕ) : ℝ) ^ 2 ≤ 9 * 16 ^ N := by
      push_cast
      have : (16 : ℝ) ^ N = ((4 : ℝ) ^ N) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [this]; nlinarith
    have h2' : ∑ z ∈ boxFinset 4 (4 ^ N), freePhysTwoPoint 4 (Ising.betaC 4) z ≤
        C0 / Ising.betaC 4 * (9 * 16 ^ N) := by
      refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact_mod_cast h3
    calc u N ≤ ∑ z ∈ boxFinset 4 (4 ^ N), freePhysTwoPoint 4 (Ising.betaC 4) z := h1
      _ ≤ C0 / Ising.betaC 4 * (9 * 16 ^ N) := h2'
      _ = K * 16 ^ N := by rw [hK]; ring
  obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt (K / c) (by norm_num : (1 : ℝ) < 16)
  refine ⟨N₀, fun N => ?_⟩
  set j := ((Finset.range N).filter (fun k => 256 * u k < u (k + 1))).card with hj
  have hpig := regular_scale_pigeonhole u hmono
    (by norm_num : (0 : ℝ) ≤ 256) N
  rw [← hj] at hpig
  have hA : (256 : ℝ) ^ j * c ≤ K * 16 ^ N :=
    (mul_le_mul_of_nonneg_left hu0 (by positivity)).trans (hpig.trans (huN N))
  have hlt : (16 : ℝ) ^ (2 * j) < (16 : ℝ) ^ (N + N₀) := by
    have e1 : (16 : ℝ) ^ (2 * j) = (256 : ℝ) ^ j := by rw [pow_mul]; norm_num
    have hKc : K < (16 : ℝ) ^ N₀ * c := by rwa [div_lt_iff₀ hcpos] at hN₀
    rw [e1, pow_add]
    have : (256 : ℝ) ^ j * c < (16 : ℝ) ^ N * (16 ^ N₀ * c) :=
      hA.trans_lt (by
        rw [mul_comm K]
        exact mul_lt_mul_of_pos_left hKc (by positivity))
    have hc' : (256 : ℝ) ^ j * c < (16 ^ N * 16 ^ N₀) * c := by linarith
    exact lt_of_mul_lt_mul_right hc' hcpos.le
  have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 16)).mp hlt
  simpa [hj, hu, hf] using this.le

/-- At a regular scale `R` (`f(4R) ≤ 256 f(R)`), the box-doubling inequality at `R` follows from
the comparison at the single scale `4R`. -/
theorem hdbl_at_regular_scale {R : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hreg : ∑ z ∈ boxFinset 4 (4 * R),
        corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 (4 * R)) z ≤
      256 * ∑ z ∈ boxFinset 4 R, corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z)
    (hcmp : ∑ z ∈ boxFinset 4 (4 * R), freePhysTwoPoint 4 (Ising.betaC 4) z ≤
      C * ∑ z ∈ boxFinset 4 (4 * R),
        corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 (4 * R)) z) :
    ∑ z ∈ boxFinset 4 (4 * R), freePhysTwoPoint 4 (Ising.betaC 4) z ≤
      256 * C * ∑ z ∈ boxFinset 4 R, corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z := by
  calc _ ≤ _ := hcmp
    _ ≤ C * (256 *
          ∑ z ∈ boxFinset 4 R, corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z) :=
        mul_le_mul_of_nonneg_left hreg hC
    _ = _ := by ring

end RegularScales

end Triviality
end Ising
end StatMech
