/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.AizenmanNewmanTriangle
public import MathlibExt.Probability.CorrelationInequalities.InfiniteHarris
public import Mathlib.Analysis.Subadditive

/-!
# Mass, correlation length and the exponents `ν` and `η` of bond percolation

Near `p_c`, the two-point function `τ_p(0, x) = ℙ_p(0 ↔ x)` of Bernoulli bond percolation on `ℤ^d`
is described by a correlation length `ξ(p) ≈ (p_c - p)^{-ν}` (exponential decay at rate `1/ξ`
below `p_c`) and, at `p_c`, a power law `τ_{p_c}(0, x) ≈ ‖x‖^{-(d-2+η)}`. Fisher's relation
links them to `γ`: `γ = (2 - η) ν`. This file proves what can be proved for every `d` from the
inputs already in the library: Harris, Duminil-Copin–Tassion sharpness (`p̃_c = p_c`) and the
unconditional `γ ≥ 1` bound `χ(p) ≥ (2d (p_c - p))⁻¹` (`tri_chi_ge`).

## i. Results

* **A. The mass.** `τ(0, m e_1) τ(0, n e_1) ≤ τ(0, (m+n) e_1)` (Harris + translation invariance),
  so `m(p) = inf_n -log τ_p(0, n e_1)/n` is also the limit (Fekete, `tne_tendsto_mass`),
  `τ_p(0, n e_1) ≤ e^{-m(p) n}` (`tne_conn_axis_le_exp`), `m` is antitone, and `m(p) > 0` for
  `0 < p < p_c` (`tne_mass_pos`).
* **B. `η ≤ 1` (Simon–Lieb).** `φ_{p_c}(Λ_n) ≥ 1` for every box (`tne_one_le_phi_pc`), so the sphere
  sums satisfy `∑_{‖x‖_∞ = n} τ_{p_c}(0, x) ≥ 1/(2d)` (`tne_shell_sum_ge`). A power law
  `τ_{p_c}(0, x) ≤ A ‖x‖_∞^{-(d-2+η)}` therefore forces `η ≤ 1` (`tne_eta_le_one`), for `d ≥ 2`.
  The bound `η ≥ 2 - d` asked for by the packet only uses `τ ≤ 1` (`tne_eta_ge_two_sub_d`).
* **C. `ν ≥ 1/d`.** If the one-arm probability decays at rate `c`, `ℙ_p(0 ↔ ∂Λ_n) ≤ C e^{-cn}`,
  then `τ_p(0, x) ≤ e^{-c ‖x‖_∞}` with no constant, in every direction
  (`tne_conn_le_exp_of_decay`, via `τ(0, x)^k ≤ τ(0, k x)`), hence `χ(p) ≤ K_d c^{-d}`
  (`tne_chi_le_of_decay`) and, with `γ ≥ 1`, `c^d ≤ 2d K_d (p_c - p)` (`tne_decayRate_pow_le`):
  the one-arm correlation length has `ξ(p) ≥ c' (p_c - p)^{-1/d}`. The axis mass is at least every
  such rate (`tne_le_mass_of_decay`).
* **D. Fisher's inequality.** A scaling bound `χ ≤ A ξ^{2-η}` together with
  `ξ ≤ B (p_c - p)^{-ν}` forces `(2 - η) ν ≥ 1` (`tne_fisher`).
* **E. `ν ≥ 1/2`.** The mean-field bound is the named proposition `tne_MeanFieldCorrLength d`
  (rate `≤ K (p_c - p)^{1/2}`). It is proved for `d = 2` (`tne_meanFieldCorrLength_two`, from C).
  For `d ≥ 3` it is **not proved here**.

## ii. Comparison of the `ν` lower bounds

| bound | dimensions | source |
| --- | --- | --- |
| `ν ≥ 1/d` | every `d ≥ 2` | this file, `tne_decayRate_le_rpow` |
| `ν ≥ 2/d` | every `d` | Chayes–Chayes–Fisher–Spencer 1986 (finite-size length), not formalised |
| `ν = 1/2` | high `d` | Hara 1990, Hara–Slade 1990 (lace expansion), not formalised |

So the `ν` bound here is weaker than the published `2/d` in every `d ≥ 3` and equal to the
mean-field value only in `d = 2`. The packet's "Lieb–Simon `m(p) ≤ C (p_c - p)^{1/2}`" names the
wrong inequality: the Simon–Lieb inequality bounds the mass from **below**; the `ν ≥ 1/2`
direction is section E.

## iii. References

- J. T. Chayes, L. Chayes, D. S. Fisher, T. Spencer, *Finite-size scaling and correlation lengths
  for disordered systems*, Phys. Rev. Lett. 57 (1986) 2999–3002
- H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for
  Bernoulli percolation and the Ising model*, Comm. Math. Phys. 343 (2016) 725–745
- G. Grimmett, *Percolation*, 2nd ed., Springer (1999), Chapter 6
- T. Hara, *Mean-field critical behaviour for correlation length for percolation in high
  dimensions*, Probab. Theory Related Fields 86 (1990) 337–385
- B. Simon, *Correlation inequalities and the decay of correlations in ferromagnets*,
  Comm. Math. Phys. 77 (1980) 111–126; E. H. Lieb, *A refinement of Simon's correlation
  inequality*, Comm. Math. Phys. 77 (1980) 127–135
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace StatMech

namespace Percolation

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. Harris for connections and the mass on the axis -/

/-- **Box connections converge, from any base point.** `ℙ_p(o ↔ x inside Λ_n) → ℙ_p(o ↔ x)`. -/
theorem tne_tendsto_within (p : ℝ≥0) (hp : p ≤ 1) (o x : Site d) :
    Tendsto (fun n => (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (withinConnEvent d (boxFinset d n : Set (Site d)) o x)) atTop
      (𝓝 ((bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        {ω | Connected d ω o x})) := by
  set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  set s : ℕ → Set (ConfigSpace (Sym2 (Site d))) :=
    fun n => withinConnEvent d (boxFinset d n : Set (Site d)) o x
  have hmono : Monotone s := fun m n hmn => by
    simp only [s, tbr_coe_boxFinset]
    exact tbr_withinConnEvent_mono (show box d m ⊆ box d n from fun y hy i => (hy i).trans hmn) _ _
  have hU : (⋃ n, s n) = {ω | Connected d ω o x} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, s, tbr_coe_boxFinset]
    exact ⟨fun ⟨_, _, _, hc⟩ => ConnectedWithin.connected hc, tbr_exists_box⟩
  have h := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hU] at h
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h

/-- **Harris for connections.** `τ(o, x) τ(x, z) ≤ τ(o, z)`: the events `{o ↔ x}` and `{x ↔ z}`
are increasing, and together they force `{o ↔ z}`. Proved inside boxes (finite Harris) and then
in the limit. -/
theorem tne_conn_mul_le (p : ℝ) (o x z : Site d) :
    tri_conn d p o x * tri_conn d p x z ≤ tri_conn d p o z := by
  classical
  unfold tri_conn
  split_ifs with hp
  · set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p.toNNReal hp
    have hstage : ∀ n, μ.real (withinConnEvent d (boxFinset d n : Set (Site d)) o x) *
        μ.real (withinConnEvent d (boxFinset d n : Set (Site d)) x z) ≤
          μ.real {ω | Connected d ω o z} := by
      intro n
      refine (ih_harris_of_finite_dependsOn hp (edgesWithinFinset (boxFinset d n))
        (withinConnEvent_dependsOn _ _ _) (withinConnEvent_dependsOn _ _ _)
        (isIncreasing_withinConnEvent _ _ _) (isIncreasing_withinConnEvent _ _ _)).trans ?_
      refine measureReal_mono fun ω ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩ => ?_
      exact (ConnectedWithin.connected h1).trans (ConnectedWithin.connected h2)
    exact le_of_tendsto' ((tne_tendsto_within _ hp o x).mul (tne_tendsto_within _ hp x z)) hstage
  · simp

/-- The site `n e_1` on the first coordinate axis. -/
def tne_axis (hd : 0 < d) (n : ℕ) : Site d := coordShift (origin d) ⟨0, hd⟩ (n : ℤ)

theorem tne_axis_add (hd : 0 < d) (m n : ℕ) :
    tne_axis hd (m + n) = tne_axis hd m + tne_axis hd n := by
  funext j
  by_cases hj : j = ⟨0, hd⟩
  · subst hj; simp [tne_axis, coordShift, origin]
  · simp [tne_axis, coordShift, origin, Function.update_of_ne hj]

/-- **Supermultiplicativity on the axis.** `τ(0, m e_1) τ(0, n e_1) ≤ τ(0, (m + n) e_1)`. -/
theorem tne_axis_supermul (hd : 0 < d) (p : ℝ) (m n : ℕ) :
    tri_conn d p (origin d) (tne_axis hd m) * tri_conn d p (origin d) (tne_axis hd n) ≤
      tri_conn d p (origin d) (tne_axis hd (m + n)) := by
  have h := tne_conn_mul_le p (origin d) (tne_axis hd m) (tne_axis hd m + tne_axis hd n)
  rwa [tbr_conn_sub p (tne_axis hd m + tne_axis hd n) (tne_axis hd m), add_sub_cancel_left,
    ← tne_axis_add] at h

/-- **One open edge.** `τ_p(0, e_1) ≥ p` for `0 ≤ p ≤ 1`. -/
theorem tne_conn_axis_one_ge (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ≤ tri_conn d p (origin d) (tne_axis hd 1) := by
  have hp' : p.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  rw [tri_conn_of_le_one hp1]
  have hprob := coord_true_prob (E := Sym2 (Site d)) p.toNNReal hp'
    s(origin d, tne_axis hd 1)
  rw [Real.coe_toNNReal p hp0] at hprob
  refine (le_of_eq hprob.symm).trans (measureReal_mono fun ω hω => ?_)
  have hadj : (openSubgraph d ω).Adj (origin d) (tne_axis hd 1) := by
    rw [openSubgraph_adj]
    exact ⟨by simpa [tne_axis, stepSign] using adj_coordShift (origin d) ⟨0, hd⟩ true, hω⟩
  exact hadj.reachable

/-- **Power lower bound on the axis.** `τ_p(0, n e_1) ≥ p^n`. -/
theorem tne_conn_axis_ge_pow (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    p ^ n ≤ tri_conn d p (origin d) (tne_axis hd n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    have : tne_axis hd 0 = origin d := by
      simp only [tne_axis, coordShift, Nat.cast_zero, add_zero, Function.update_eq_self]
    rw [this, tri_conn_self hp1]
  | succ n ih =>
    rw [pow_succ]
    exact (mul_le_mul ih (tne_conn_axis_one_ge hd hp0 hp1) hp0
      (tri_conn_nonneg _ _ _ _)).trans (tne_axis_supermul hd p n 1)

theorem tne_conn_axis_pos (hd : 0 < d) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    0 < tri_conn d p (origin d) (tne_axis hd n) :=
  (pow_pos hp0 n).trans_le (tne_conn_axis_ge_pow hd hp0.le hp1 n)

/-- The cost sequence `a_n = -log τ_p(0, n e_1)`. -/
noncomputable def tne_cost (hd : 0 < d) (p : ℝ) (n : ℕ) : ℝ :=
  -Real.log (tri_conn d p (origin d) (tne_axis hd n))

theorem tne_cost_nonneg (hd : 0 < d) (p : ℝ) (n : ℕ) : 0 ≤ tne_cost hd p n := by
  unfold tne_cost
  rw [neg_nonneg]
  exact Real.log_nonpos (tri_conn_nonneg _ _ _ _) (anT_conn_le_one _ _ _)

/-- **The cost is subadditive** (for `0 < p ≤ 1`). -/
theorem tne_cost_subadditive (hd : 0 < d) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Subadditive (tne_cost hd p) := by
  intro m n
  unfold tne_cost
  have h := tne_axis_supermul hd p m n
  have hm := tne_conn_axis_pos hd hp0 hp1 m
  have hn := tne_conn_axis_pos hd hp0 hp1 n
  have hlog := Real.log_le_log (mul_pos hm hn) h
  rw [Real.log_mul hm.ne' hn.ne'] at hlog
  linarith

theorem tne_cost_bddBelow (hd : 0 < d) (p : ℝ) :
    BddBelow (Set.range fun n => tne_cost hd p n / n) :=
  ⟨0, by rintro _ ⟨j, rfl⟩; exact div_nonneg (tne_cost_nonneg hd p j) j.cast_nonneg⟩

/-- **The mass** `m(p) = inf_{n ≥ 1} -log τ_p(0, n e_1) / n` (the inverse correlation length,
measured along a coordinate axis). -/
noncomputable def tne_mass (hd : 0 < d) (p : ℝ) : ℝ :=
  ⨅ n : ℕ, tne_cost hd p (n + 1) / ((n + 1 : ℕ) : ℝ)

theorem tne_mass_nonneg (hd : 0 < d) (p : ℝ) : 0 ≤ tne_mass hd p :=
  le_ciInf fun _ => div_nonneg (tne_cost_nonneg hd p _) (Nat.cast_nonneg _)

theorem tne_mass_le (hd : 0 < d) (p : ℝ) {n : ℕ} (hn : n ≠ 0) :
    tne_mass hd p ≤ tne_cost hd p n / n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hb : BddBelow (Set.range fun n : ℕ => tne_cost hd p (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact div_nonneg (tne_cost_nonneg hd p _) (Nat.cast_nonneg _)
  exact ciInf_le hb k

/-- **The a priori bound.** `τ_p(0, n e_1) ≤ e^{-m(p) n}` for every `n` and `0 < p ≤ 1`. -/
theorem tne_conn_axis_le_exp (hd : 0 < d) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    tri_conn d p (origin d) (tne_axis hd n) ≤ Real.exp (-(tne_mass hd p * n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero]; exact anT_conn_le_one _ _ _
  have hle := tne_mass_le hd p hn.ne'
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hnpos] at hle
  have hpos := tne_conn_axis_pos hd hp0 hp1 n
  rw [← Real.exp_log hpos]
  refine Real.exp_le_exp.mpr ?_
  unfold tne_cost at hle
  linarith

/-- **Fekete.** `-log τ_p(0, n e_1) / n → m(p)` (for `0 < p ≤ 1`). -/
theorem tne_tendsto_mass (hd : 0 < d) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Tendsto (fun n : ℕ => tne_cost hd p n / n) atTop (𝓝 (tne_mass hd p)) := by
  have hS := tne_cost_subadditive hd hp0 hp1
  have hlim := hS.tendsto_lim (tne_cost_bddBelow hd p)
  suffices heq : hS.lim = tne_mass hd p by rwa [← heq]
  refine le_antisymm (le_ciInf fun n => hS.lim_le_div (tne_cost_bddBelow hd p)
    (Nat.succ_ne_zero n)) ?_
  refine ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
  exact tne_mass_le hd p (by omega)

/-- **The mass is antitone in `p`**: connections only get likelier. -/
theorem tne_mass_antitone (hd : 0 < d) {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    tne_mass hd q ≤ tne_mass hd p := by
  refine le_ciInf fun n => (tne_mass_le hd q (Nat.succ_ne_zero n)).trans ?_
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  unfold tne_cost
  rw [neg_le_neg_iff]
  exact Real.log_le_log (tne_conn_axis_pos hd hp0 (hpq.trans hq1) _)
    (tri_conn_mono hpq hq1 _ _)

/-! ## B. Simon–Lieb at `p_c` and the exponent `η` -/

/-- **`φ_{p_c}(Λ_n) ≥ 1` for every box** (`d ≥ 2`). If `φ_{p_c}(Λ_n) < 1`, continuity of
`q ↦ φ_q(Λ_n)` gives `φ_q(Λ_n) < 1` for some `q ∈ (p_c, 1)`, so `q ≤ p̃_c = p_c`
(Duminil-Copin–Tassion), a contradiction. -/
theorem tne_one_le_phi_pc (hd : 2 ≤ d) (n : ℕ) :
    1 ≤ phi d (pc d) pc_le_one (boxFinset d n) := by
  by_contra hlt
  rw [not_le] at hlt
  have hpc1 : (pc d : ℝ) < 1 := by exact_mod_cast (pc_nontrivial_elementary hd).2
  have hpos : (0 : ℝ) < pc d := by exact_mod_cast (pc_nontrivial_elementary hd).1
  have hpcI : tri_clamp (pc d) = ⟨pc d, pc_le_one⟩ :=
    Subtype.ext (by simp [tri_clamp, Real.toNNReal_coe, pc_le_one])
  have hG : Continuous fun t => phi d (tri_clamp t).1 (tri_clamp t).2 (boxFinset d n) :=
    (tri_continuous_phi (boxFinset d n)).comp tri_continuous_clamp
  have hev : ∀ᶠ t in 𝓝 (pc d : ℝ),
      phi d (tri_clamp t).1 (tri_clamp t).2 (boxFinset d n) < 1 := by
    have hn' : phi d (tri_clamp (pc d : ℝ)).1 (tri_clamp (pc d : ℝ)).2 (boxFinset d n) < 1 := by
      rw [hpcI]; exact hlt
    exact (hG.continuousAt (x := (pc d : ℝ))).eventually (gt_mem_nhds hn')
  obtain ⟨t, ht1, ht2⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi (pc d : ℝ)))).and
    (Ioo_mem_nhdsGT hpc1)).exists
  have ht' : t.toNNReal ≤ 1 := by rw [Real.toNNReal_le_one]; exact ht2.2.le
  rw [tri_clamp_of_le_one ht'] at ht1
  have hmem : t.toNNReal ∈ tildePcSet d :=
    ⟨ht', boxFinset d n, (mem_boxFinset).mpr fun i => by simp [origin], ht1⟩
  have hbdd : BddAbove (tildePcSet d) := ⟨1, fun q hq => hq.1⟩
  have hle : t.toNNReal ≤ tildePc d := le_csSup hbdd hmem
  rw [(sharp_phase_transition (by omega : 0 < d)).1] at hle
  have : t ≤ pc d := by
    have h0 : 0 ≤ t := hpos.le.trans ht2.1.le
    rw [← Real.coe_toNNReal t h0]; exact_mod_cast hle
  linarith [ht2.1]

/-- The sphere `{x : ‖x‖_∞ = n}` of the box `Λ_n`. -/
noncomputable def tne_shell (d n : ℕ) : Finset (Site d) :=
  (boxFinset d n).filter fun x => supNorm x = n

/-- The inner endpoint of a boundary edge of `Λ_n` lies on the sphere `‖x‖_∞ = n`. -/
theorem tne_mem_shell_of_boundary {n : ℕ} {x : Site d} (hx : x ∈ boxFinset d n) (i : Fin d)
    (b : Bool) (hout : coordShift x i (stepSign b) ∉ boxFinset d n) : x ∈ tne_shell d n := by
  refine Finset.mem_filter.mpr ⟨hx, le_antisymm (supNorm_le_iff.mpr (mem_boxFinset.mp hx)) ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  apply hout
  have hxb : x ∈ box d (n - 1) := supNorm_le_iff.mp (by omega)
  refine mem_boxFinset.mpr (mem_box.mpr fun j => ?_)
  have hj := mem_box.mp hxb j
  by_cases hji : j = i
  · subst hji
    simp only [coordShift, Function.update_self]
    cases b <;> simp only [stepSign] <;> omega
  · simp only [coordShift, Function.update_of_ne hji]; omega

/-- Each sphere site carries at most `2d` boundary edges:
`∑_{(x,y) ∈ ∂Λ_n} g(x) ≤ 2d ∑_{‖x‖_∞ = n} g(x)` for `g ≥ 0`. -/
theorem tne_sum_boundary_le (n : ℕ) (g : Site d → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ e ∈ boundaryEdges d (boxFinset d n), g e.1 ≤ 2 * d * ∑ x ∈ tne_shell d n, g x := by
  classical
  unfold boundaryEdges
  refine (Finset.sum_image_le_of_nonneg fun _ _ => hg _).trans ?_
  have hsub : ((boxFinset d n ×ˢ (Finset.univ : Finset (Fin d)) ×ˢ
      (Finset.univ : Finset Bool)).filter
        fun t => coordShift t.1 t.2.1 (stepSign t.2.2) ∉ boxFinset d n) ⊆
      tne_shell d n ×ˢ (Finset.univ : Finset (Fin d)) ×ˢ (Finset.univ : Finset Bool) := by
    intro t ht
    obtain ⟨hmem, hout⟩ := Finset.mem_filter.mp ht
    have h1 := (Finset.mem_product.mp hmem).1
    exact Finset.mem_product.mpr ⟨tne_mem_shell_of_boundary h1 _ _ hout,
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg _).trans (le_of_eq ?_)
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  push_cast; ring

/-- **Simon–Lieb at `p_c`.** For `d ≥ 2` and every `n`, the connection probabilities to the sphere
`‖x‖_∞ = n` sum to at least `1/(2d)`: `∑_{‖x‖_∞ = n} τ_{p_c}(0, x) ≥ 1/(2d)`. -/
theorem tne_shell_sum_ge (hd : 2 ≤ d) (n : ℕ) :
    1 / (2 * d) ≤ ∑ x ∈ tne_shell d n, tri_conn d (pc d) (origin d) x := by
  have hd0 : (0 : ℝ) < 2 * d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hφ := tne_one_le_phi_pc hd n
  have hpc1 : (pc d : ℝ) ≤ 1 := tri_pc_le_one d
  have hp' : ((pc d : ℝ)).toNNReal ≤ 1 := by rw [Real.toNNReal_coe]; exact pc_le_one
  have hcw : ∀ x, connWithinProb d (pc d) pc_le_one (boxFinset d n) x ≤
      tri_conn d (pc d) (origin d) x := by
    intro x
    have h := tri_connWithinProb_le_conn hpc1 hp' (boxFinset d n) x
    simpa only [Real.toNNReal_coe] using h
  have hsum : phi d (pc d) pc_le_one (boxFinset d n) ≤
      2 * d * ∑ x ∈ tne_shell d n, tri_conn d (pc d) (origin d) x := by
    unfold phi
    calc (pc d : ℝ) * ∑ e ∈ boundaryEdges d (boxFinset d n),
          connWithinProb d (pc d) pc_le_one (boxFinset d n) e.1
        ≤ 1 * ∑ e ∈ boundaryEdges d (boxFinset d n), tri_conn d (pc d) (origin d) e.1 := by
          refine mul_le_mul hpc1 (Finset.sum_le_sum fun e _ => hcw e.1)
            (Finset.sum_nonneg fun e _ => connWithinProb_nonneg _ _ _ _ _) zero_le_one
      _ ≤ _ := by
          rw [one_mul]
          exact tne_sum_boundary_le n _ fun x => tri_conn_nonneg _ _ _ _
  rw [div_le_iff₀' hd0]
  linarith

/-- **Size of the sphere.** `|{‖x‖_∞ = n}| ≤ 2d (2n + 1)^{d - 1}`. -/
theorem tne_card_shell_le (hd : 0 < d) (n : ℕ) :
    ((tne_shell d n).card : ℝ) ≤ 2 * d * (2 * n + 1) ^ (d - 1) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : (tne_shell d 0).card ≤ (boxFinset d 0).card := Finset.card_filter_le _ _
    rw [card_boxFinset] at h1
    simp only [mul_zero, zero_add, one_pow, Nat.cast_zero] at h1 ⊢
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have : ((tne_shell d 0).card : ℝ) ≤ 1 := by exact_mod_cast h1
    linarith
  have hsub : tne_shell d n ⊆ boxFinset d n \ boxFinset d (n - 1) := by
    intro x hx
    obtain ⟨hxb, hxn⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_sdiff.mpr ⟨hxb, fun h => ?_⟩
    have := supNorm_le_iff.mpr (mem_boxFinset.mp h)
    omega
  have hss : boxFinset d (n - 1) ⊆ boxFinset d n := fun x hx =>
    mem_boxFinset.mpr (mem_box.mpr fun j => (mem_box.mp (mem_boxFinset.mp hx) j).trans
      (Nat.sub_le n 1))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hss, card_boxFinset, card_boxFinset] at hc
  have hle : (2 * (n - 1) + 1) ^ d ≤ (2 * n + 1) ^ d :=
    Nat.pow_le_pow_left (by omega) d
  have hcR : ((tne_shell d n).card : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) ^ d -
      ((2 * (n - 1) + 1 : ℕ) : ℝ) ^ d := by
    have := (Nat.cast_le (α := ℝ)).mpr hc
    rw [Nat.cast_sub hle] at this
    push_cast at this ⊢
    exact this
  refine hcR.trans ?_
  set x : ℝ := ((2 * n + 1 : ℕ) : ℝ)
  set y : ℝ := ((2 * (n - 1) + 1 : ℕ) : ℝ)
  have hy0 : 0 ≤ y := Nat.cast_nonneg _
  have hyx : y ≤ x := by
    simp only [x, y]; exact_mod_cast (show 2 * (n - 1) + 1 ≤ 2 * n + 1 by omega)
  have hxy : x - y = 2 := by
    simp only [x, y]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast; ring
  rw [← geom_sum₂_mul, hxy]
  have hterm : ∀ i ∈ Finset.range d, x ^ i * y ^ (d - 1 - i) ≤ x ^ (d - 1) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    calc x ^ i * y ^ (d - 1 - i) ≤ x ^ i * x ^ (d - 1 - i) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hyx _) (pow_nonneg (hy0.trans hyx) _)
      _ = x ^ (d - 1) := by rw [← pow_add]; congr 1; omega
  have hs := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  have hxe : x = 2 * (n : ℝ) + 1 := by simp [x]
  rw [← hxe]
  nlinarith

/-- **`η ≤ 1` (Simon–Lieb).** For `d ≥ 2`: if `τ_{p_c}(0, x) ≤ A ‖x‖_∞^{-(d-2+η)}` for every
`x ≠ 0`, then `η ≤ 1`. The sphere sums are at least `1/(2d)` (`tne_shell_sum_ge`) but the bound
makes them `O(n^{1-η})`. -/
theorem tne_eta_le_one (hd : 2 ≤ d) {A η : ℝ}
    (hτ : ∀ x : Site d, 1 ≤ supNorm x →
      tri_conn d (pc d) (origin d) x ≤ A * (supNorm x : ℝ) ^ (-((d : ℝ) - 2 + η))) :
    η ≤ 1 := by
  by_contra hη
  rw [not_le] at hη
  have hd0 : (0 : ℝ) < 2 * d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set K : ℝ := 2 * d * 3 ^ (d - 1) * |A|
  have hbound : ∀ n : ℕ, 1 ≤ n → 1 / (2 * d) ≤ K * (n : ℝ) ^ (1 - η) := by
    intro n hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hs := tne_shell_sum_ge hd n
    have hpt : ∀ x ∈ tne_shell d n, tri_conn d (pc d) (origin d) x ≤
        |A| * (n : ℝ) ^ (-((d : ℝ) - 2 + η)) := by
      intro x hx
      have hxn := (Finset.mem_filter.mp hx).2
      refine (hτ x (by omega)).trans ?_
      rw [hxn]
      exact mul_le_mul_of_nonneg_right (le_abs_self A) (Real.rpow_nonneg hn0.le _)
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard := tne_card_shell_le (d := d) (by omega) n
    have h3 : (2 * (n : ℝ) + 1) ^ (d - 1) ≤ (3 * n) ^ (d - 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hr0 : 0 ≤ |A| * (n : ℝ) ^ (-((d : ℝ) - 2 + η)) :=
      mul_nonneg (abs_nonneg A) (Real.rpow_nonneg hn0.le _)
    have hpow : (3 * (n : ℝ)) ^ (d - 1) * (n : ℝ) ^ (-((d : ℝ) - 2 + η)) =
        3 ^ (d - 1) * (n : ℝ) ^ (1 - η) := by
      rw [mul_pow, mul_assoc, ← Real.rpow_natCast (n : ℝ) (d - 1), ← Real.rpow_add hn0]
      congr 2
      rw [Nat.cast_sub (by omega)]
      push_cast; ring
    calc (1 : ℝ) / (2 * d) ≤ ∑ x ∈ tne_shell d n, tri_conn d (pc d) (origin d) x := hs
      _ ≤ ((tne_shell d n).card : ℝ) * (|A| * (n : ℝ) ^ (-((d : ℝ) - 2 + η))) := hsum
      _ ≤ 2 * d * (3 * (n : ℝ)) ^ (d - 1) * (|A| * (n : ℝ) ^ (-((d : ℝ) - 2 + η))) := by
          refine mul_le_mul_of_nonneg_right (hcard.trans ?_) hr0
          exact mul_le_mul_of_nonneg_left h3 hd0.le
      _ = K * (n : ℝ) ^ (1 - η) := by
          rw [show 2 * d * (3 * (n : ℝ)) ^ (d - 1) * (|A| * (n : ℝ) ^ (-((d : ℝ) - 2 + η))) =
            2 * d * |A| * ((3 * (n : ℝ)) ^ (d - 1) * (n : ℝ) ^ (-((d : ℝ) - 2 + η))) by ring,
            hpow]
          ring
  have hlim : Tendsto (fun n : ℕ => K * (n : ℝ) ^ (1 - η)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < η - 1 by linarith)).comp
      tendsto_natCast_atTop_atTop
    have h' : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - η)) atTop (𝓝 0) := by
      refine h.congr fun n => ?_
      simp only [Function.comp_apply, neg_sub]
    simpa using h'.const_mul K
  have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * d) by positivity))
  obtain ⟨n, hn⟩ := (hev.and (eventually_ge_atTop 1)).exists
  linarith [hbound n hn.2, hn.1]

/-- **`η ≥ 2 - d`, as the packet states it.** If `τ_p(0, x) ≥ c ‖x‖_∞^{-(d-2+η)}` with `c > 0` on
the axis, then `η ≥ 2 - d`. This only uses `τ ≤ 1`; the bound with content is `η ≤ 1`
(`tne_eta_le_one`). -/
theorem tne_eta_ge_two_sub_d (hd : 0 < d) {p c η : ℝ} (hc : 0 < c)
    (hτ : ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-((d : ℝ) - 2 + η)) ≤ tri_conn d p (origin d) (tne_axis hd n)) :
    2 - (d : ℝ) ≤ η := by
  by_contra hη
  rw [not_le] at hη
  have hlim : Tendsto (fun n : ℕ => c * (n : ℝ) ^ (-((d : ℝ) - 2 + η))) atTop atTop := by
    have h := (tendsto_rpow_atTop (show 0 < -((d : ℝ) - 2 + η) by linarith)).comp
      tendsto_natCast_atTop_atTop
    exact h.const_mul_atTop hc
  obtain ⟨n, hn⟩ := ((hlim.eventually (eventually_gt_atTop 1)).and
    (eventually_ge_atTop 1)).exists
  linarith [hτ n hn.2, anT_conn_le_one p (origin d) (tne_axis hd n), hn.1]

/-! ## C. Exponential decay in every direction and `ν ≥ 1/d` -/

/-- **Harris along a ray.** `τ(0, x)^k ≤ τ(0, k x)`. -/
theorem tne_conn_pow_le_smul {p : ℝ} (hp1 : p ≤ 1) (x : Site d) (k : ℕ) :
    tri_conn d p (origin d) x ^ k ≤ tri_conn d p (origin d) ((k : ℤ) • x) := by
  induction k with
  | zero =>
    have h0 : ((0 : ℕ) : ℤ) • x = origin d := by funext j; simp [origin]
    rw [pow_zero, h0, tri_conn_self hp1]
  | succ k ih =>
    have hk : ((k + 1 : ℕ) : ℤ) • x = (k : ℤ) • x + x := by push_cast; rw [add_smul, one_smul]
    have hsh : tri_conn d p ((k : ℤ) • x) ((k : ℤ) • x + x) = tri_conn d p (origin d) x := by
      have h := anT_conn_add_add p (origin d) x ((k : ℤ) • x)
      have h0 : origin d + (k : ℤ) • x = (k : ℤ) • x := by funext j; simp [origin]
      rwa [h0, add_comm x] at h
    rw [pow_succ, hk]
    calc tri_conn d p (origin d) x ^ k * tri_conn d p (origin d) x
        ≤ tri_conn d p (origin d) ((k : ℤ) • x) *
            tri_conn d p ((k : ℤ) • x) ((k : ℤ) • x + x) := by
          rw [hsh]
          exact mul_le_mul_of_nonneg_right ih (tri_conn_nonneg _ _ _ _)
      _ ≤ _ := tne_conn_mul_le p _ _ _

theorem tne_supNorm_smul_ge (x : Site d) (k : ℕ) :
    k * supNorm x ≤ supNorm ((k : ℤ) • x) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [supNorm]
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ hne fun i => (x i).natAbs
  have h : (((k : ℤ) • x) i).natAbs = k * supNorm x := by
    simp only [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
    unfold supNorm; rw [hi]
  rw [← h]
  exact Finset.le_sup (f := fun j => (((k : ℤ) • x) j).natAbs) (Finset.mem_univ i)

/-- **One-arm decay gives decay in every direction.** If the one-arm probability decays like
`ℙ_p(0 ↔ ∂Λ_n) ≤ C e^{-c n}`, then `τ_p(0, x) ≤ e^{-c ‖x‖_∞}` for every `x`, with no constant:
`τ(0, x)^k ≤ τ(0, k x) ≤ C e^{-c k ‖x‖_∞}` for every `k`. -/
theorem tne_conn_le_exp_of_decay (hd : 0 < d) {p : ℝ} (hp1 : p ≤ 1) (hp' : p.toNNReal ≤ 1)
    {c C : ℝ} (hdec : ∀ n, crossProb d p.toNNReal hp' n ≤ C * Real.exp (-c * n)) (x : Site d) :
    tri_conn d p (origin d) x ≤ Real.exp (-c * supNorm x) := by
  rcases Nat.eq_zero_or_pos (supNorm x) with h0 | hN
  · rw [h0, Nat.cast_zero, mul_zero, Real.exp_zero]; exact anT_conn_le_one _ _ _
  by_contra hcon
  rw [not_le] at hcon
  set N := supNorm x
  set τ := tri_conn d p (origin d) x
  have hτ0 : 0 ≤ τ := tri_conn_nonneg _ _ _ _
  set r := τ * Real.exp (c * N)
  have hr : 1 < r := by
    have := mul_lt_mul_of_pos_right hcon (Real.exp_pos (c * N))
    rwa [← Real.exp_add, show -c * N + c * N = 0 by ring, Real.exp_zero] at this
  have hkC : ∀ k : ℕ, 1 ≤ k → r ^ k ≤ C := by
    intro k hk1
    have hkN : 1 ≤ k * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have h1 := tne_conn_pow_le_smul hp1 x k
    have h2 : tri_conn d p (origin d) ((k : ℤ) • x) ≤ crossProb d p.toNNReal hp' (k * N) := by
      rw [tri_conn_of_le_one hp1]
      refine (connProb_le_crossProb hd p.toNNReal hp' ?_).trans ?_
      · exact hkN.trans (tne_supNorm_smul_ge x k)
      · exact crossProb_antitone d _ hp' (tne_supNorm_smul_ge x k)
    have h3 := (h1.trans h2).trans (hdec (k * N))
    have hexp : Real.exp (c * N) ^ k = Real.exp (c * ((k * N : ℕ) : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc r ^ k = τ ^ k * Real.exp (c * ((k * N : ℕ) : ℝ)) := by rw [mul_pow, hexp]
      _ ≤ C * Real.exp (-c * ((k * N : ℕ) : ℝ)) * Real.exp (c * ((k * N : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = C := by rw [mul_assoc, ← Real.exp_add, show -c * ((k * N : ℕ) : ℝ) +
            c * ((k * N : ℕ) : ℝ) = 0 by ring, Real.exp_zero, mul_one]
  obtain ⟨k, hk1, hk2⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hr).eventually
    (eventually_gt_atTop C)).and (eventually_ge_atTop 1)).exists
  linarith [hkC k hk2]

/-- `t^k ≤ (k/a)^k e^{a t}` for `a > 0`, `t ≥ 0` (from `u ≤ e^u`). -/
theorem tne_pow_le_exp (k : ℕ) {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    t ^ k ≤ (k / a) ^ k * Real.exp (a * t) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, one_mul]; exact Real.one_le_exp (by positivity)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set u := a * t / k
  have hu0 : 0 ≤ u := by positivity
  have hu : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have ht' : t = k / a * u := by simp only [u]; field_simp
  have hpow : u ^ k ≤ Real.exp (a * t) := by
    calc u ^ k ≤ Real.exp u ^ k := pow_le_pow_left₀ hu0 hu k
      _ = Real.exp (a * t) := by rw [← Real.exp_nat_mul]; congr 1; simp only [u]; field_simp
  rw [ht', mul_pow]
  rw [ht'] at hpow
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- The geometric sum `∑_{n < M} e^{-(c/2) n} ≤ 3/c` for `0 < c ≤ 1`. -/
theorem tne_geom_sum_le {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (M : ℕ) :
    ∑ n ∈ Finset.range M, Real.exp (-(c / 2) * n) ≤ 3 / c := by
  set r := Real.exp (-(c / 2))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hterm : ∀ n : ℕ, Real.exp (-(c / 2) * n) = r ^ n := fun n => by
    rw [← Real.exp_nat_mul]; ring_nf
  simp_rw [hterm]
  refine ((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _
    fun n _ => pow_nonneg hr0 n).trans ?_
  rw [tsum_geometric_of_lt_one hr0 hr1]
  have hexp : (1 + c / 2) * r ≤ 1 := by
    have h := Real.add_one_le_exp (c / 2)
    have : Real.exp (c / 2) * r = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (c / 2)]
  have hpos : 0 < 1 - r := by linarith
  rw [inv_le_iff_one_le_mul₀ hpos]
  have : c / 3 ≤ 1 - r := by nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
  nlinarith

/-- The constant `K_d = 12 d (4 (d - 1))^{d - 1}` of the box sum. -/
noncomputable def tne_K (d : ℕ) : ℝ := 12 * d * (4 * ((d - 1 : ℕ) : ℝ)) ^ (d - 1)

theorem tne_K_nonneg (d : ℕ) : 0 ≤ tne_K d := by unfold tne_K; positivity

/-- **The exponential lattice sum.** `∑_{x ∈ Λ_N} e^{-c ‖x‖_∞} ≤ K_d / c^d` for `0 < c ≤ 1`. -/
theorem tne_sum_box_exp_le (hd : 0 < d) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (N : ℕ) :
    ∑ x ∈ boxFinset d N, Real.exp (-c * supNorm x) ≤ tne_K d / c ^ d := by
  classical
  have hmaps : ∀ x ∈ boxFinset d N, supNorm x ∈ Finset.range (N + 1) := fun x hx =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (supNorm_le_iff.mpr (mem_boxFinset.mp hx)))
  rw [← Finset.sum_fiberwise_of_maps_to' hmaps (fun n : ℕ => Real.exp (-c * n))]
  set k := d - 1
  have hdk : d = k + 1 := by omega
  have hfib : ∀ n ∈ Finset.range (N + 1),
      ∑ x ∈ boxFinset d N with supNorm x = n, Real.exp (-c * n) ≤
        4 * d * (4 * k / c) ^ k * Real.exp (-(c / 2) * n) := by
    intro n _
    rw [Finset.sum_const, nsmul_eq_mul]
    have hsub : (boxFinset d N).filter (fun x => supNorm x = n) ⊆ tne_shell d n := by
      intro x hx
      obtain ⟨-, hxn⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨mem_boxFinset.mpr (supNorm_le_iff.mp hxn.le), hxn⟩
    have hcard : (((boxFinset d N).filter (fun x => supNorm x = n)).card : ℝ) ≤
        2 * d * (2 * n + 1) ^ k :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (tne_card_shell_le hd n)
    have hpw := tne_pow_le_exp k (a := c / 4) (t := 2 * n + 1) (by positivity) (by positivity)
    have hk4 : ((k : ℝ) / (c / 4)) = 4 * k / c := by field_simp
    rw [hk4] at hpw
    have he : Real.exp (c / 4 * (2 * n + 1)) * Real.exp (-c * n) ≤
        2 * Real.exp (-(c / 2) * n) := by
      rw [← Real.exp_add, show c / 4 * (2 * n + 1) + -c * n = c / 4 + -(c / 2) * n by ring,
        Real.exp_add]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have h1 := Real.add_one_le_exp (-(c / 4))
      have h2 : Real.exp (c / 4) * Real.exp (-(c / 4)) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (c / 4)]
    calc (((boxFinset d N).filter (fun x => supNorm x = n)).card : ℝ) * Real.exp (-c * n)
        ≤ 2 * d * (2 * n + 1) ^ k * Real.exp (-c * n) :=
          mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      _ ≤ 2 * d * ((4 * k / c) ^ k * Real.exp (c / 4 * (2 * n + 1))) * Real.exp (-c * n) := by
          gcongr
      _ = 2 * d * (4 * k / c) ^ k * (Real.exp (c / 4 * (2 * n + 1)) * Real.exp (-c * n)) := by
          ring
      _ ≤ 2 * d * (4 * k / c) ^ k * (2 * Real.exp (-(c / 2) * n)) := by gcongr
      _ = 4 * d * (4 * k / c) ^ k * Real.exp (-(c / 2) * n) := by ring
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [← Finset.mul_sum]
  have hg := tne_geom_sum_le hc0 hc1 (N + 1)
  calc 4 * d * (4 * k / c) ^ k * ∑ n ∈ Finset.range (N + 1), Real.exp (-(c / 2) * n)
      ≤ 4 * d * (4 * k / c) ^ k * (3 / c) := by gcongr
    _ = tne_K d / c ^ d := by
        unfold tne_K
        rw [hdk, show k + 1 - 1 = k by omega, div_pow, pow_succ]
        field_simp
        ring

/-- **`χ ≤ K_d / c^d` from one-arm decay at rate `c ∈ (0, 1]`.** -/
theorem tne_chi_le_of_decay (hd : 0 < d) {p : ℝ} (hp : p < pc d)
    (hp' : p.toNNReal ≤ 1) {c C : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hdec : ∀ n, crossProb d p.toNNReal hp' n ≤ C * Real.exp (-c * n)) :
    tri_chi d p ≤ tne_K d / c ^ d := by
  classical
  have hp1 : p ≤ 1 := hp.le.trans (tri_pc_le_one d)
  refine Real.tsum_le_of_sum_le (fun x => tri_conn_nonneg _ _ _ _) fun u => ?_
  set N := u.sup supNorm
  have hu : u ⊆ boxFinset d N := fun x hx =>
    mem_boxFinset.mpr (supNorm_le_iff.mp (Finset.le_sup (f := supNorm) hx))
  calc ∑ x ∈ u, tri_conn d p (origin d) x
      ≤ ∑ x ∈ boxFinset d N, tri_conn d p (origin d) x :=
        Finset.sum_le_sum_of_subset_of_nonneg hu fun _ _ _ => tri_conn_nonneg _ _ _ _
    _ ≤ ∑ x ∈ boxFinset d N, Real.exp (-c * supNorm x) :=
        Finset.sum_le_sum fun x _ => tne_conn_le_exp_of_decay hd hp1 hp' hdec x
    _ ≤ tne_K d / c ^ d := tne_sum_box_exp_le hd hc0 hc1 N

/-- **`ν ≥ 1/d` for the one-arm correlation length.** For `d ≥ 2` and `0 ≤ p < p_c`, every rate
`c ∈ (0, 1]` with `ℙ_p(0 ↔ ∂Λ_n) ≤ C e^{-c n}` satisfies `c^d ≤ 2d K_d (p_c - p)`. With the
correlation length `ξ_p = 1/c`, this is `ξ_p ≥ (2d K_d (p_c - p))^{-1/d}`. It combines
`χ ≤ K_d c^{-d}` with the unconditional `χ(p) ≥ (2d (p_c - p))⁻¹` of `tri_chi_ge`. -/
theorem tne_decayRate_pow_le (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d)
    (hp' : p.toNNReal ≤ 1) {c C : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hdec : ∀ n, crossProb d p.toNNReal hp' n ≤ C * Real.exp (-c * n)) :
    c ^ d ≤ 2 * d * tne_K d * ((pc d : ℝ) - p) := by
  have hd0 : 0 < d := by omega
  have hlow := tri_chi_ge hd0 (tri_russoBKBound hd0) (tri_chiBlowsUp hd) hp0 hp
  have hup := tne_chi_le_of_decay hd0 hp hp' hc0 hc1 hdec
  have hA : (0 : ℝ) < 2 * d * ((pc d : ℝ) - p) := by
    have : (0 : ℝ) < d := by exact_mod_cast hd0
    have : (0 : ℝ) < (pc d : ℝ) - p := by linarith
    positivity
  have h := hlow.trans hup
  rw [le_div_iff₀ (pow_pos hc0 d), inv_mul_le_iff₀ hA] at h
  linarith

/-- **`ν ≥ 1/d`, root form.** Under the hypotheses of `tne_decayRate_pow_le`,
`c ≤ (2d K_d (p_c - p))^{1/d}`. -/
theorem tne_decayRate_le_rpow (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d)
    (hp' : p.toNNReal ≤ 1) {c C : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hdec : ∀ n, crossProb d p.toNNReal hp' n ≤ C * Real.exp (-c * n)) :
    c ≤ (2 * d * tne_K d * ((pc d : ℝ) - p)) ^ ((d : ℝ)⁻¹) := by
  have h := tne_decayRate_pow_le hd hp0 hp hp' hc0 hc1 hdec
  have hd0 : d ≠ 0 := by omega
  calc c = (c ^ d) ^ ((d : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hc0.le hd0).symm
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hc0.le d) h (by positivity)

/-- **One-arm decay bounds the axis mass from below.** If `ℙ_p(0 ↔ ∂Λ_n) ≤ C e^{-c n}`, then
`c ≤ m(p)` (for `0 < p ≤ 1`). -/
theorem tne_le_mass_of_decay (hd : 0 < d) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hp' : p.toNNReal ≤ 1) {c C : ℝ}
    (hdec : ∀ n, crossProb d p.toNNReal hp' n ≤ C * Real.exp (-c * n)) :
    c ≤ tne_mass hd p := by
  have hax : ∀ n : ℕ, n ≤ supNorm (tne_axis hd n) := fun n => by
    have h := Finset.le_sup (f := fun i => ((tne_axis hd n) i).natAbs)
      (Finset.mem_univ (⟨0, hd⟩ : Fin d))
    unfold supNorm
    simpa [tne_axis, coordShift, origin] using h
  have hle : ∀ n : ℕ, 1 ≤ n →
      tri_conn d p (origin d) (tne_axis hd n) ≤ C * Real.exp (-c * n) := by
    intro n hn
    rw [tri_conn_of_le_one hp1]
    exact ((connProb_le_crossProb hd p.toNNReal hp' (hn.trans (hax n))).trans
      (crossProb_antitone d _ hp' (hax n))).trans (hdec n)
  have hC : 0 < C := by
    have h := (tne_conn_axis_pos hd hp0 hp1 1).trans_le (hle 1 le_rfl)
    exact pos_of_mul_pos_left h (Real.exp_pos _).le
  have hcost : ∀ n : ℕ, 1 ≤ n → c - Real.log C / n ≤ tne_cost hd p n / n := by
    intro n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hpos := tne_conn_axis_pos hd hp0 hp1 n
    have hlog := Real.log_le_log hpos (hle n hn)
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hnR]
    unfold tne_cost
    nlinarith
  have hlim : Tendsto (fun n : ℕ => c - Real.log C / n) atTop (𝓝 c) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (Real.log C)).const_sub c
    simpa using this
  exact le_of_tendsto_of_tendsto hlim (tne_tendsto_mass hd hp0 hp1)
    (eventually_atTop.mpr ⟨1, hcost⟩)

/-- **The mass is positive below `p_c`** (sharpness, Duminil-Copin–Tassion). -/
theorem tne_mass_pos (hd : 0 < d) {p : ℝ} (hp0 : 0 < p) (hp : p < pc d) :
    0 < tne_mass hd p := by
  have hp1 : p ≤ 1 := hp.le.trans (tri_pc_le_one d)
  have hp' : p.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  have hlt : p.toNNReal < pc d := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal p hp0.le]; exact hp
  obtain ⟨c, hc, C, -, hdec⟩ := crossProb_exp_decay_of_lt_pc hd hp' hlt
  exact hc.trans_le (tne_le_mass_of_decay hd hp0 hp1 hp' hdec)

/-! ## D. The Fisher relation `γ = (2 - η) ν`: the inequality half -/

theorem tne_tendsto_sub_nhdsGT (b : ℝ) :
    Tendsto (fun p : ℝ => b - p) (𝓝[<] b) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have : Tendsto (fun p : ℝ => b - p) (𝓝 b) (𝓝 (b - b)) :=
      (continuous_const.sub continuous_id).tendsto b
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact sub_pos.mpr (Set.mem_Iio.mp hp)

/-- **Fisher's inequality `(2 - η) ν ≥ 1`.** For `d ≥ 2`: if a correlation length `ξ` satisfies
the scaling bound `χ(p) ≤ A ξ(p)^{2-η}` (with `η ≤ 2`) and `ξ(p) ≤ B (p_c - p)^{-ν}` as
`p ↑ p_c`, then `(2 - η) ν ≥ 1`. The input is the unconditional `χ(p) ≥ (2d (p_c - p))⁻¹`
(`γ ≥ 1`); with `γ` in place of `1` this is the inequality half of Fisher's relation
`γ = (2 - η) ν`. -/
theorem tne_fisher (hd : 2 ≤ d) {A B η ν : ℝ} (hη : η ≤ 2) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ξ : ℝ → ℝ)
    (hscal : ∀ᶠ p in 𝓝[<] (pc d : ℝ), tri_chi d p ≤ A * ξ p ^ (2 - η))
    (hξ : ∀ᶠ p in 𝓝[<] (pc d : ℝ), 0 ≤ ξ p ∧ ξ p ≤ B * ((pc d : ℝ) - p) ^ (-ν)) :
    1 ≤ (2 - η) * ν := by
  by_contra hlt
  rw [not_le] at hlt
  have hd0 : 0 < d := by omega
  set M : ℝ := 2 * d * (A * B ^ (2 - η))
  have hpc0 : (0 : ℝ) < pc d := by exact_mod_cast (pc_nontrivial_elementary hd).1
  have hlow : ∀ᶠ p in 𝓝[<] (pc d : ℝ), (2 * d * ((pc d : ℝ) - p))⁻¹ ≤ tri_chi d p := by
    filter_upwards [Ioo_mem_nhdsLT hpc0] with p hp
    exact tri_chi_ge hd0 (tri_russoBKBound hd0) (tri_chiBlowsUp hd) hp.1.le hp.2
  have hbig : ∀ᶠ p in 𝓝[<] (pc d : ℝ), M < ((pc d : ℝ) - p) ^ ((2 - η) * ν - 1) :=
    ((tendsto_rpow_neg_nhdsGT_zero (by linarith)).comp (tne_tendsto_sub_nhdsGT _)).eventually
      (eventually_gt_atTop M)
  obtain ⟨p, ⟨hl, hs, ⟨hξ0, hξB⟩, hb⟩, hp⟩ := ((hlow.and (hscal.and (hξ.and hbig))).and
    self_mem_nhdsWithin).exists
  set t := (pc d : ℝ) - p
  have ht : 0 < t := sub_pos.mpr hp
  have h2η : 0 ≤ 2 - η := by linarith
  have hξpow : ξ p ^ (2 - η) ≤ (B * t ^ (-ν)) ^ (2 - η) :=
    Real.rpow_le_rpow hξ0 hξB h2η
  rw [Real.mul_rpow hB (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le] at hξpow
  have hchain : (2 * d * t)⁻¹ ≤ A * (B ^ (2 - η) * t ^ (-ν * (2 - η))) :=
    hl.trans (hs.trans (mul_le_mul_of_nonneg_left hξpow hA))
  have hA' : (2 * d * t)⁻¹ ≤ (A * B ^ (2 - η)) * t ^ (-ν * (2 - η)) := by linarith
  have hmul : 1 ≤ M * (t ^ (-ν * (2 - η)) * t) := by
    have h := mul_le_mul_of_nonneg_left hA' (show (0 : ℝ) ≤ 2 * d * t by positivity)
    rw [mul_inv_cancel₀ (by positivity)] at h
    linarith
  have hexp : t ^ (-ν * (2 - η)) * t = (t ^ ((2 - η) * ν - 1))⁻¹ := by
    rw [← Real.rpow_neg ht.le, show -((2 - η) * ν - 1) = -ν * (2 - η) + 1 by ring,
      Real.rpow_add ht, Real.rpow_one]
  rw [hexp] at hmul
  have hpos : 0 < t ^ ((2 - η) * ν - 1) := Real.rpow_pos_of_pos ht _
  rw [← div_eq_mul_inv, le_div_iff₀ hpos, one_mul] at hmul
  linarith

/-! ## E. The mean-field bound `ν ≥ 1/2`, as a proposition -/

/-- **The mean-field correlation length bound** (`ν ≥ 1/2`): near `p_c`, every one-arm decay rate
`c ∈ (0, 1]` satisfies `c ≤ K (p_c - p)^{1/2}`. In `d = 2` it follows from `ν ≥ 1/d`
(`tne_meanFieldCorrLength_two`). For `d ≥ 3` it is **not proved here**; `tne_decayRate_le_rpow`
gives only the exponent `1/d`. -/
def tne_MeanFieldCorrLength (d : ℕ) : Prop :=
  ∃ K : ℝ, ∀ p : ℝ, 0 ≤ p → p < pc d → ∀ (hp' : p.toNNReal ≤ 1) (c C : ℝ), 0 < c → c ≤ 1 →
    (∀ n, crossProb d p.toNNReal hp' n ≤ C * Real.exp (-c * n)) →
      c ≤ K * ((pc d : ℝ) - p) ^ (1 / 2 : ℝ)

/-- **`ν ≥ 1/2` in `d = 2`** (`ν ≥ 1/d` at `d = 2`). -/
theorem tne_meanFieldCorrLength_two : tne_MeanFieldCorrLength 2 := by
  refine ⟨(2 * 2 * tne_K 2) ^ (1 / 2 : ℝ), fun p hp0 hp hp' c C hc0 hc1 hdec => ?_⟩
  have h := tne_decayRate_le_rpow le_rfl hp0 hp hp' hc0 hc1 hdec
  have ht : (0 : ℝ) ≤ (pc 2 : ℝ) - p := by linarith
  rw [Real.mul_rpow (by have := tne_K_nonneg 2; positivity) ht] at h
  simpa using h

end Percolation

end StatMech
