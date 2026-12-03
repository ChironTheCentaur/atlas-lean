/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.IsingMeanFieldNuDelta
public import PhyslibExt.CondensedMatter.IsingModel.GHSLebowitz
public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.GHSInequality
public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.MeanfieldIsingIntegrated

/-!
# `δ ≥ 3` for the lattice Ising model at criticality, without hypotheses

For the nearest-neighbour Ising model on `ℤ^d`, `d ≥ 2`, let `M(h) = M(β_c, h)` be the
infinite-volume magnetization at the critical point in a field `h > 0` (`sctInfiniteFieldMag`,
the limit of the free-boundary origin magnetizations in the boxes `Λ_n`).

## i. Overview

Three finite-volume inequalities hold in every box `Λ_n` at `(β_c, h)`, with `m_n` the origin
magnetization, `χ_n = ∑_x Cov(σ_0, σ_x)`, `c_n ≤ 1` the box ratio constant and `ε_n` the
boundary covariance error of `MeanfieldIsingFinite`:

* the Duminil-Copin–Tassion mean-field inequality, at `β_c` itself because `φ_{β_c}(S) ≥ 1` for
  every finite `S ∋ 0` (continuity of `φ` in `β`):
  `c_n ((1 - m_n²)/β - ε_n) ≤ m_n ∂_β m_n`;
* the GHS inequality summed over the edges of `Λ_n` (degree `≤ 2d`), with every site
  magnetization of `Λ_n` at most `M(h)` (translate into `Λ_{2n}`):
  `∂_β m_n ≤ (2d M(h) + h) χ_n`;
* GHS concavity in the field: `β χ_n = ∂_h m_n ≤ m_n / h`.

Together: `c_n (1 - m_n² - β ε_n) ≤ (2d M(h) + h) m_n² / h`. As `n → ∞`, `c_n → 1`, `ε_n → 0`
and `m_n → M(h)`, so

  `h (1 - M(h)²) ≤ 2d M(h)³ + h M(h)²`   for every `h > 0`

(`ising_critical_field_inequality_integrated`). No derivative of `M`, in `β` or in `h`, is taken in
infinite volume. If `M(h) ≤ 1/2` this gives `h ≤ 4d M(h)³`; if `M(h) > 1/2` the same holds for
`h ≤ 1` trivially. Hence `M(β_c, h) ≥ (h / 4d)^{1/3}` for `0 < h ≤ 1`: the critical exponent
`δ` (`M(β_c, h) ≈ h^{1/δ}`) satisfies `δ ≥ 3` (`ising_delta_ge_three`).

This discharges the conclusion of `ising_delta_ge_three_of_fieldInequality`
(`IsingMeanFieldNuDelta`) unconditionally. The named Prop `IsingCriticalFieldInequality` itself
(the differential form, with differentiability of `M`) is not proved and is no longer needed.

## ii. Key results

- `icd_bondEnergy_le` : `∑_e Cov(σ_o, σ_e) ≤ k C χ` on a finite graph of degree `≤ k` whose site
  magnetizations are `≤ C` (GHS)
- `icd_phiIsing_ge_one_at_betaC` : `φ_{β_c}(S) ≥ 1` for every finite `S ∋ 0`
- `icd_box_inequality` : the box inequality `c_n (1 - m_n² - β ε_n) ≤ (2d M + h) m_n² / h`
- `ising_critical_field_inequality_integrated` : `h (1 - M²) ≤ 2d M³ + h M²` at `β_c`, `h > 0`
- `ising_delta_ge_three` : `h ≤ 4d M(β_c, h)³` for `0 < h ≤ 1`
- `ising_delta_ge_three_Ioo` : the form `∃ c > 0, ∀ h ∈ (0, h₀), c h ≤ M³` of
  `ising_delta_ge_three_of_fieldInequality`, with no hypothesis

## iii. Table of contents

- A. Finite graphs: the GHS bound on the bond-energy susceptibility
- B. `φ` at the critical point
- C. The box inequality
- D. The infinite-volume limit and `δ ≥ 3`

## iv. References

- M. Aizenman, D. J. Barsky, R. Fernández, "The phase transition in a general class of Ising-type
  models is sharp", J. Stat. Phys. 47 (1987) 343–374
- M. Aizenman, R. Fernández, "On the critical behavior of the magnetization in high-dimensional
  Ising models", J. Stat. Phys. 44 (1986) 393–454
- R. B. Griffiths, C. A. Hurst, S. Sherman, "Concavity of magnetization of an Ising ferromagnet in
  a positive external field", J. Math. Phys. 11 (1970) 790–795
- H. Duminil-Copin, V. Tassion, "A new proof of the sharpness of the phase transition for Bernoulli
  percolation and the Ising model", Comm. Math. Phys. 343 (2016) 725–745
-/

@[expose] public section

open Filter Topology Set Finset
open scoped BigOperators

namespace StatMech
namespace Ising
namespace Criticality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Triviality

/-! ## A. Finite graphs: the GHS bound on the bond-energy susceptibility -/

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `Cov(σ_o, σ_x) ≥ 0` for `β, h ≥ 0`, including `x = o`. -/
lemma icd_cov2_nonneg {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h) (o x : V) :
    0 ≤ cov2 G β h o x := by
  by_cases hox : o = x
  · subst hox
    have h1 : isingExpectation G β h (fun s => spin s o * spin s o) = 1 :=
      expectation_spin_mul_self G β h o
    have h0 := expectation_spin_nonneg G β h hβ hh o
    have hle := expectation_spin_le_one G β h o
    unfold cov2
    rw [h1]
    nlinarith
  · exact cov2_nonneg G β h hβ hh o x hox

/-- The susceptibility `χ(o) = ∑_x Cov(σ_o, σ_x)` is nonnegative for `β, h ≥ 0`. -/
lemma icd_susceptibility_nonneg {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h) (o : V) :
    0 ≤ susceptibility G β h o :=
  Finset.sum_nonneg fun x _ => icd_cov2_nonneg G hβ hh o x

omit [DecidableEq V] in
/-- Edge sums of `g x + g y` are degree-weighted vertex sums, bounded by `k ∑ g` when every
degree is at most `k`. -/
lemma icd_edgeSum_le {g : V → ℝ} (hg : ∀ x, 0 ≤ g x) {k : ℝ}
    (hdeg : ∀ x, (G.degree x : ℝ) ≤ k) :
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun x y => g x + g y, fun _ _ => add_comm _ _⟩ e ≤
      k * ∑ x, g x := by
  classical
  have hpt : ∀ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun x y => g x + g y, fun _ _ => add_comm _ _⟩ e =
        ∑ x, if x ∈ e then g x else 0 := by
    intro e he
    induction e with
    | h a b =>
      have hab : a ≠ b := G.ne_of_adj (by simpa using he)
      rw [← Finset.sum_filter]
      have hf : (Finset.univ.filter fun x => x ∈ s(a, b)) = {a, b} := by
        ext x; simp
      rw [hf, Finset.sum_pair hab]
      rfl
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  have hcount : ∀ x, (∑ e ∈ G.edgeFinset, if x ∈ e then g x else 0) =
      (G.degree x : ℝ) * g x := by
    intro x
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← G.incidenceFinset_eq_filter,
      G.card_incidenceFinset_eq_degree]
  rw [Finset.sum_congr rfl fun x _ => hcount x, Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hdeg x) (hg x)

/-- **GHS bound on the bond-energy susceptibility.** On a finite graph of maximal degree `≤ k`
whose site magnetizations are all `≤ C`, `∑_{xy ∈ E} Cov(σ_o, σ_xσ_y) ≤ k C χ(o)` for
`β, h ≥ 0`. -/
lemma icd_bondEnergy_le {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h) (o : V) {k C : ℝ} (hC : 0 ≤ C)
    (hdeg : ∀ x, (G.degree x : ℝ) ≤ k) (hmag : ∀ x, onePt G β h x ≤ C) :
    bondEnergySusceptibility G β h o ≤ k * C * susceptibility G β h o := by
  have hghs := bondEnergy_le_ghsSum G β h o (ghsL_threePoint G β h hβ hh o)
  have hcov := icd_cov2_nonneg G hβ hh o
  have hpt : ∀ e ∈ G.edgeFinset, ghsBoundSym G β h o e ≤
      C * Sym2.lift ⟨fun x y => cov2 G β h o x + cov2 G β h o y,
        fun _ _ => add_comm _ _⟩ e := by
    intro e _
    induction e with
    | h x y =>
      rw [ghsBoundSym_mk]
      change _ ≤ C * (cov2 G β h o x + cov2 G β h o y)
      have h1 := mul_le_mul_of_nonneg_left (hmag y) (hcov x)
      have h2 := mul_le_mul_of_nonneg_left (hmag x) (hcov y)
      nlinarith
  calc bondEnergySusceptibility G β h o
      ≤ ∑ e ∈ G.edgeFinset, ghsBoundSym G β h o e := hghs
    _ ≤ ∑ e ∈ G.edgeFinset, C * Sym2.lift ⟨fun x y => cov2 G β h o x + cov2 G β h o y,
          fun _ _ => add_comm _ _⟩ e := Finset.sum_le_sum hpt
    _ = C * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun x y => cov2 G β h o x + cov2 G β h o y,
          fun _ _ => add_comm _ _⟩ e := by rw [Finset.mul_sum]
    _ ≤ C * (k * ∑ x, cov2 G β h o x) :=
        mul_le_mul_of_nonneg_left (icd_edgeSum_le G hcov hdeg) hC
    _ = k * C * susceptibility G β h o := by unfold susceptibility; ring

/-- The field derivative of the magnetization is `β χ(o)`, and GHS concavity bounds it by
`⟨σ_o⟩ / h`: `β h χ(o) ≤ ⟨σ_o⟩` for `β ≥ 0`, `h > 0`. -/
lemma icd_susceptibility_le_mag {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 < h) (o : V) :
    β * h * susceptibility G β h o ≤ isingExpectation G β h (fun s => spin s o) := by
  obtain ⟨heq, -⟩ := ghs_susceptibility_le_inv_field G β h hβ hh o
  have hle := (ghs_susceptibility_bound G β h hh o (ghs_magnetization_concaveOn G β hβ o)).1
  have hs : deriv (fun t => isingExpectation G β t (fun s => spin s o)) h =
      β * susceptibility G β h o := by
    rw [heq]; rfl
  rw [hs, le_div_iff₀ hh] at hle
  linarith

end FiniteGraph

/-! ## B. `φ` at the critical point -/

section Phi

/-- `β ↦ φ_β(S)` is continuous. -/
lemma icd_continuous_phiIsing (d : ℕ) (S : Finset (Site d)) :
    Continuous (fun β => phiIsing d β S) := by
  classical
  have htanh : Continuous Real.tanh := by
    have : Real.tanh = fun x => Real.sinh x / Real.cosh x := by
      funext x; exact Real.tanh_eq_sinh_div_cosh x
    rw [this]
    exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'
  unfold phiIsing
  refine htanh.mul (continuous_finsetSum _ fun e _ => ?_)
  by_cases h0 : Percolation.origin d ∈ S
  · by_cases hx : e.1 ∈ S
    · have hf : (fun β => corrOriginInner d β S e.1) =
          fun β => freeCorr d β S ⟨Percolation.origin d, h0⟩ ⟨e.1, hx⟩ := by
        funext β; simp [corrOriginInner, h0, hx]
      rw [hf]
      by_cases hab : (⟨Percolation.origin d, h0⟩ : {v // v ∈ S}) = ⟨e.1, hx⟩
      · have hg : (fun β => freeCorr d β S ⟨Percolation.origin d, h0⟩ ⟨e.1, hx⟩) =
            fun _ => (1 : ℝ) := by
          funext β; simp [freeCorr, hab]
        rw [hg]
        exact continuous_const
      · have hg : (fun β => freeCorr d β S ⟨Percolation.origin d, h0⟩ ⟨e.1, hx⟩) =
            fun β => isingExpectation (graphS d S) β 0
              (spinProd {(⟨Percolation.origin d, h0⟩ : {v // v ∈ S}), ⟨e.1, hx⟩}) := by
          funext β; simp [freeCorr, hab]
        rw [hg]
        exact continuous_isingExpectation_beta _ _ _
    · have hf : (fun β => corrOriginInner d β S e.1) = fun _ => (0 : ℝ) := by
        funext β; simp [corrOriginInner, hx]
      rw [hf]
      exact continuous_const
  · have hf : (fun β => corrOriginInner d β S e.1) = fun _ => (0 : ℝ) := by
      funext β; simp [corrOriginInner, h0]
    rw [hf]
    exact continuous_const

/-- **`φ_{β_c}(S) ≥ 1`** for every finite `S ∋ 0` (`d ≥ 2`): otherwise, by continuity, `φ_β(S) < 1`
slightly above `β_c = β̃_c`, contradicting the definition of `β̃_c` as a supremum. -/
lemma icd_phiIsing_ge_one_at_betaC {d : ℕ} (hd : 2 ≤ d) :
    ∀ S : Finset (Site d), Percolation.origin d ∈ S → 1 ≤ phiIsing d (Ising.betaC d) S := by
  intro S hS
  by_contra hlt
  push Not at hlt
  have hev := (icd_continuous_phiIsing d S).continuousAt.eventually (gt_mem_nhds hlt)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set y := Ising.betaC d + ε / 2 with hy
  have hdist : dist y (Ising.betaC d) < ε := by
    rw [Real.dist_eq, hy, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith
  have hφ : phiIsing d y S < 1 := hball hdist
  have hβc := isr_betaC_pos hd
  have hmem : y ∈ tildeBetaCIsingSet d := ⟨by positivity, S, hS, hφ⟩
  have hle : y ≤ tildeBetaCIsing d := le_csSup (tildeBetaCIsingSet_bddAbove hd) hmem
  rw [← isr_betaC_eq_tilde hd] at hle
  linarith

end Phi

/-! ## C. The box inequality -/

section Box

variable {d : ℕ}

/-- Degrees in the box graph `Λ_n` are at most `2d`. -/
lemma icd_sctBoxGraph_degree_le (d n : ℕ) (u : sctBox d n) :
    ((sctBoxGraph d n).degree u : ℝ) ≤ 2 * d := by
  classical
  have hinj : Set.InjOn (fun w : sctBox d n => w.1)
      ↑((sctBoxGraph d n).neighborFinset u) := fun a _ b _ h => Subtype.ext h
  have hsub : Finset.image (fun w : sctBox d n => w.1) ((sctBoxGraph d n).neighborFinset u) ⊆
      (hypercubicLattice d).neighborFinset u.1 := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    simpa [sctBoxGraph] using hw
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.card_neighborFinset_eq_degree, degree_eq d u.1] at h1
  exact_mod_cast h1

/-- Every box magnetization is at most the infinite-volume magnetization:
`⟨σ_x⟩_{Λ_n} ≤ ⟨σ_0⟩_{Λ_{2n}} ≤ M`. -/
lemma icd_boxMag_le_infinite {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h) (n : ℕ) (x : sctBox d n) :
    sctBoxMag d β h n x ≤ sctInfiniteFieldMag d β h := by
  refine (sctBoxMag_le_double d β h hβ hh n x).trans ?_
  unfold sctInfiniteFieldMag
  refine le_ciSup ⟨1, ?_⟩ (2 * n)
  rintro _ ⟨k, rfl⟩
  exact sctOriginMag_le_one d β h k

/-- The `β`-derivative of the box origin magnetization is the bond-energy susceptibility plus
`h` times the susceptibility. -/
lemma icd_originMagBetaDeriv_eq (n : ℕ) (β h : ℝ) :
    sctOriginMagBetaDeriv d n h β =
      bondEnergySusceptibility (sctBoxGraph d n) β h (sctBoxOrigin d n) +
        h * susceptibility (sctBoxGraph d n) β h (sctBoxOrigin d n) := by
  rw [← deriv_magnetization_beta_eq (sctBoxGraph d n) β h (sctBoxOrigin d n)]
  exact ((hasDerivAt_sctOriginMag_beta d n h β).deriv).symm

/-- **The box inequality** at any `β > 0` with `φ_β(S) ≥ 1` for all `S ∋ 0` (in particular at
`β_c`), field `h > 0`, `n ≥ 1`:
`c_n (1 - m_n² - β ε_n) ≤ (2d M(h) + h) m_n² / h`, with `M(h)` the infinite-volume
magnetization. -/
lemma icd_box_inequality {β h : ℝ} (hβ : 0 < β) (hh : 0 < h)
    (hphi : ∀ S : Finset (Site d), Percolation.origin d ∈ S → 1 ≤ phiIsing d β S) {n : ℕ}
    (hn : 1 ≤ n) :
    sctLatticeC d β h n *
        ((1 - sctOriginMag d β h n ^ 2) - β * sctBoundaryCovarianceError d β h n) ≤
      (2 * d * sctInfiniteFieldMag d β h + h) * sctOriginMag d β h n ^ 2 / h := by
  set G := sctBoxGraph d n
  set o := sctBoxOrigin d n
  set m := sctOriginMag d β h n with hm
  set M := sctInfiniteFieldMag d β h with hM
  set c := sctLatticeC d β h n
  set ε := sctBoundaryCovarianceError d β h n
  set χ := susceptibility G β h o with hχ
  set B := bondEnergySusceptibility G β h o
  have hfin := sct_finite_meanfield_inequality_concrete (d := d) β h 1 hn hβ hh hphi
  rw [deriv_sctOriginMag_sq_beta, sctOriginMagSqBetaDeriv, icd_originMagBetaDeriv_eq] at hfin
  have hm0 : 0 ≤ m := (sctOriginMag_pos d β h hβ hh n).le
  have hM0 : 0 ≤ M := sctInfiniteFieldMag_nonneg d β h hβ.le hh.le
  have hχ0 : 0 ≤ χ := icd_susceptibility_nonneg G hβ.le hh.le o
  have hc0 : 0 ≤ c := sctLatticeC_nonneg β h hβ hh
  have hB : B ≤ (2 * d) * M * χ :=
    icd_bondEnergy_le G hβ.le hh.le o hM0 (icd_sctBoxGraph_degree_le d n)
      (fun x => icd_boxMag_le_infinite hβ.le hh.le n x)
  have hχm : β * h * χ ≤ m := icd_susceptibility_le_mag G hβ.le hh o
  -- `c ((1 - m²)/β - ε) ≤ m (B + h χ) ≤ m (2d M + h) χ`
  have h1 : c * ((1 / β) * (1 * (1 - m ^ 2)) - ε) ≤ m * ((2 * d * M + h) * χ) := by
    have hBh : B + h * χ ≤ (2 * d * M + h) * χ := by nlinarith
    have := mul_le_mul_of_nonneg_left hBh hm0
    nlinarith
  -- multiply by `β`, then use `β χ ≤ m / h`
  have h2 : c * ((1 - m ^ 2) - β * ε) ≤ m * ((2 * d * M + h) * (β * χ)) := by
    have e : c * ((1 - m ^ 2) - β * ε) = β * (c * ((1 / β) * (1 * (1 - m ^ 2)) - ε)) := by
      field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left h1 hβ.le
    nlinarith
  have h3 : m * ((2 * d * M + h) * (β * χ)) ≤ (2 * d * M + h) * m ^ 2 / h := by
    rw [le_div_iff₀ hh]
    have hK : 0 ≤ 2 * d * M + h := by positivity
    have := mul_le_mul_of_nonneg_left hχm (mul_nonneg hm0 hK)
    nlinarith
  exact h2.trans h3

end Box

/-! ## D. The infinite-volume limit and `δ ≥ 3` -/

section Delta

variable {d : ℕ}

/-- **Integrated critical field inequality** (`d ≥ 2`, no hypotheses): at `β_c` and every field
`h > 0`, `h (1 - M²) ≤ 2d M³ + h M²` for the infinite-volume magnetization `M = M(β_c, h)`. -/
theorem ising_critical_field_inequality_integrated (hd : 2 ≤ d) {h : ℝ} (hh : 0 < h) :
    h * (1 - sctInfiniteFieldMag d (Ising.betaC d) h ^ 2) ≤
      2 * d * sctInfiniteFieldMag d (Ising.betaC d) h ^ 3 +
        h * sctInfiniteFieldMag d (Ising.betaC d) h ^ 2 := by
  set β := Ising.betaC d
  have hβ : 0 < β := isr_betaC_pos hd
  set M := sctInfiniteFieldMag d β h with hM
  have hphi := icd_phiIsing_ge_one_at_betaC hd
  have hmag : Tendsto (sctOriginMag d β h) atTop (𝓝 M) :=
    sctOriginMag_tendsto_iSup d β h hβ.le hh.le
  have hc := sctLatticeC_tendsto_one d β h hβ hh
  have he := sctBoundaryCovarianceError_tendsto_zero d β h hβ hh
  have hL : Tendsto (fun n => sctLatticeC d β h n *
      ((1 - sctOriginMag d β h n ^ 2) - β * sctBoundaryCovarianceError d β h n))
      atTop (𝓝 (1 * ((1 - M ^ 2) - β * 0))) :=
    hc.mul ((tendsto_const_nhds.sub (hmag.pow 2)).sub (tendsto_const_nhds.mul he))
  have hR : Tendsto (fun n => (2 * d * M + h) * sctOriginMag d β h n ^ 2 / h)
      atTop (𝓝 ((2 * d * M + h) * M ^ 2 / h)) :=
    (tendsto_const_nhds.mul (hmag.pow 2)).div_const h
  have hlim := le_of_tendsto_of_tendsto hL hR
    (eventually_atTop.2 ⟨1, fun n hn => icd_box_inequality hβ hh hphi hn⟩)
  rw [le_div_iff₀ hh] at hlim
  nlinarith

/-- **`δ ≥ 3` at criticality** (`d ≥ 2`, no hypotheses): `h ≤ 4d M(β_c, h)³` for `0 < h ≤ 1`,
i.e. `M(β_c, h) ≥ (h / 4d)^{1/3}`. -/
theorem ising_delta_ge_three (hd : 2 ≤ d) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    h ≤ 4 * d * sctInfiniteFieldMag d (Ising.betaC d) h ^ 3 := by
  have hβ : 0 ≤ Ising.betaC d := (isr_betaC_pos hd).le
  have hM0 := sctInfiniteFieldMag_nonneg d (Ising.betaC d) h hβ hh.le
  have hineq := ising_critical_field_inequality_integrated hd hh
  set M := sctInfiniteFieldMag d (Ising.betaC d) h
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  by_cases hsmall : M ≤ 1 / 2
  · have hM2 : M ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith
  · push Not at hsmall
    have hM3 : 1 / 8 < M ^ 3 := by
      have := pow_lt_pow_left₀ hsmall (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)
      norm_num at this ⊢; linarith
    nlinarith

/-- **`δ ≥ 3`, unconditional, in the form of `ising_delta_ge_three_of_fieldInequality`:** for
every `h₀ > 0` there is `c > 0` with `c h ≤ M(β_c, h)³` on `(0, h₀)`. Here
`c = min(1/(4d), 1/(4d h₀))`. -/
theorem ising_delta_ge_three_Ioo (hd : 2 ≤ d) {h₀ : ℝ} (hh₀ : 0 < h₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ h ∈ Ioo 0 h₀, c * h ≤ sctInfiniteFieldMag d (Ising.betaC d) h ^ 3 := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨min (1 / (4 * d)) (1 / (4 * d * h₀)), by positivity, fun h hh => ?_⟩
  have hβ : 0 ≤ Ising.betaC d := (isr_betaC_pos hd).le
  set M := sctInfiniteFieldMag d (Ising.betaC d) h
  have h4d : (0 : ℝ) < 4 * d := by positivity
  by_cases h1 : h ≤ 1
  · have key := ising_delta_ge_three hd hh.1 h1
    calc min (1 / (4 * (d : ℝ))) (1 / (4 * d * h₀)) * h ≤ 1 / (4 * d) * h :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hh.1.le
      _ ≤ M ^ 3 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h4d]; linarith
  · push Not at h1
    -- at `h = 1` the bound gives `M(1)³ ≥ 1/(4d)`; `M` is monotone in `h`
    have key := ising_delta_ge_three hd one_pos le_rfl
    have hmono : sctInfiniteFieldMag d (Ising.betaC d) 1 ≤ M :=
      sctInfiniteFieldMag_monotone_field d _ hβ (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
        (by simp only [Set.mem_Ici]; linarith) h1.le
    have hM10 := sctInfiniteFieldMag_nonneg d (Ising.betaC d) 1 hβ zero_le_one
    have hcube : sctInfiniteFieldMag d (Ising.betaC d) 1 ^ 3 ≤ M ^ 3 :=
      pow_le_pow_left₀ hM10 hmono 3
    calc min (1 / (4 * (d : ℝ))) (1 / (4 * d * h₀)) * h ≤ 1 / (4 * d * h₀) * h :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hh.1.le
      _ ≤ 1 / (4 * d * h₀) * h₀ := mul_le_mul_of_nonneg_left hh.2.le (by positivity)
      _ = 1 / (4 * d) := by field_simp
      _ ≤ sctInfiniteFieldMag d (Ising.betaC d) 1 ^ 3 := by
          rw [div_le_iff₀ h4d]; simpa [mul_comm] using key
      _ ≤ M ^ 3 := hcube

end Delta

end Criticality
end Ising
end StatMech
