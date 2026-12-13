/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.AizenmanNewmanTriangle

/-!
# Tests for `MathlibExt.Probability.Percolation.AizenmanNewmanTriangle`

* `χ` is continuous below `p_c` on `ℤ³`, and the neighbour triangle is monotone.
* On `ℤ⁷`, the one-step lower bound and `W(p_c) < 14` give the Aizenman–Newman theorem and
  `γ = 1`.
* The integrated lower bound instantiates on a toy function.
* Box susceptibilities are monotone in `t` and `n`; the box inequality gives the one-step bound
  and, with `W(p_c) < 2d`, `γ = 1`.
* The per-edge pivotal and tree-graph bounds give the box inequality; `τ` is symmetric.
* Both inputs are proved, so on `ℤ⁷` the Aizenman–Newman theorem and `γ = 1` follow from
  `W(p_c) < 14` alone; the tree-graph bound instantiates on `ℤ³`.
* Truncation: on `ℤ³` a far open triangle `∇_{p_c}(L e_i) < 1` alone gives the Aizenman–Newman
  theorem and `γ = 1`; with the open triangle condition, the triangle condition gives both; finite
  energy and the truncated box inequality instantiate.
-/

@[expose] public section

open Set Filter Topology StatMech StatMech.Percolation StatMech.Lattice
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.Percolation.AizenmanNewmanTriangle

/-- `χ` is continuous on `[0, q]` for `q < p_c` on `ℤ³`. -/
example {q : ℝ} (hq : q < pc 3) : ContinuousOn (tri_chi 3) (Icc 0 q) :=
  anT_continuousOn_chi (by norm_num) le_rfl hq

/-- The neighbour triangle is nondecreasing on `ℤ²`. -/
example : anT_nbrTriangle 2 (1 / 4) ≤ anT_nbrTriangle 2 (1 / 2) :=
  anT_nbrTriangle_mono (by norm_num) (by norm_num)

/-- The perturbative Aizenman–Newman theorem on `ℤ⁷`. -/
example (hI : anT_IncrementLowerBound 7) (hW : anT_nbrTriangle 7 (pc 7) < 2 * 7) :
    tri_AizenmanNewmanTheorem 7 :=
  anT_aizenmanNewmanTheorem_of_small (by norm_num) hI (by exact_mod_cast hW)

/-- `γ = 1` on `ℤ⁷` from the one-step lower bound and a small neighbour triangle. -/
example (hI : anT_IncrementLowerBound 7) (hW : anT_nbrTriangle 7 (pc 7) < 2 * 7) :
    Tendsto (fun p => Real.log (tri_chi 7 p) / Real.log (1 / ((pc 7 : ℝ) - p)))
      (𝓝[<] (pc 7 : ℝ)) (𝓝 1) :=
  anT_gamma_eq_one_of_small (by norm_num) hI (by exact_mod_cast hW)

/-- The Dini comparison on `f(t) = 1 / (1 - t)`, which satisfies `f' = f²` on `[0, 1)`. -/
example {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q < 1)
    (hinc : ∀ p q : ℝ, 0 ≤ p → p ≤ q → q < 1 →
      (q - p) * (1 * (1 - p)⁻¹ ^ 2 - 0 * (1 - q)⁻¹ ^ 2) ≤ (1 - q)⁻¹ - (1 - p)⁻¹) :
    (1 - 0) * (q - p) ≤ ((1 - p)⁻¹)⁻¹ - ((1 - q)⁻¹)⁻¹ :=
  anT_le_inv_sub_inv_of_increment (f := fun t => (1 - t)⁻¹)
    (fun _ ht => inv_pos.mpr (sub_pos.mpr ht.2))
    (fun _ _ _ hq => (continuousOn_const.sub continuousOn_id).inv₀ fun _ ht =>
      (sub_pos.mpr (ht.2.trans_lt hq)).ne')
    hinc hp hpq hq

/-- `χ_n` on `ℤ²` grows with the box. -/
example : tbr_chiBox 2 3 (1 / 4) ≤ tbr_chiBox 2 5 (1 / 4) :=
  anT_chiBox_mono (by norm_num) (by norm_num) (by norm_num)

/-- `χ_n` on `ℤ²` grows with `t`. -/
example : tbr_chiBox 2 3 (1 / 4) ≤ tbr_chiBox 2 3 (1 / 2) :=
  anT_chiBox_monotoneOn 3 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)

/-- The box inequality gives the one-step lower bound on `ℤ³`. -/
example (hB : anT_BoxDerivLowerBound 3) : anT_IncrementLowerBound 3 :=
  anT_incrementLowerBound_of_box (by norm_num) hB

/-- `γ = 1` on `ℤ⁷` from the box inequality and a small neighbour triangle. -/
example (hB : anT_BoxDerivLowerBound 7) (hW : anT_nbrTriangle 7 (pc 7) < 2 * 7) :
    Tendsto (fun p => Real.log (tri_chi 7 p) / Real.log (1 / ((pc 7 : ℝ) - p)))
      (𝓝[<] (pc 7 : ℝ)) (𝓝 1) :=
  anT_gamma_eq_one_of_box (by norm_num) hB (by exact_mod_cast hW)

/-- The per-edge pivotal and tree-graph bounds give the box inequality on `ℤ⁴`. -/
example (hP : anT_PivotalLowerBound 4) (hT : anT_TreeGraphBound 4) : anT_BoxDerivLowerBound 4 :=
  anT_boxDerivLowerBound_of (by norm_num) hP hT

/-- `γ = 1` on `ℤ⁷` from the two named inputs and a small neighbour triangle. -/
example (hP : anT_PivotalLowerBound 7) (hT : anT_TreeGraphBound 7)
    (hW : anT_nbrTriangle 7 (pc 7) < 2 * 7) :
    Tendsto (fun p => Real.log (tri_chi 7 p) / Real.log (1 / ((pc 7 : ℝ) - p)))
      (𝓝[<] (pc 7 : ℝ)) (𝓝 1) :=
  anT_gamma_eq_one_of_pivotal_treeGraph (by norm_num) hP hT (by exact_mod_cast hW)

/-- Connection probabilities on `ℤ²` are symmetric. -/
example (x y : Site 2) : tri_conn 2 (1 / 3) x y = tri_conn 2 (1 / 3) y x :=
  anT_conn_comm _ x y

/-- `χ_1 ≤ χ` of a shifted site inside `Λ_3`, at `t = 1/4` on `ℤ²`. -/
example (v : Site 2) (hv : v ∈ box 2 2) (ht' : (1 / 4 : ℝ).toNNReal ≤ 1) :
    tbr_chiBox 2 1 (1 / 4) ≤ ∑ x ∈ boxFinset 2 3,
      (bernoulliProductMeasure (E := Sym2 (Site 2)) (1 / 4 : ℝ).toNNReal ht').real
        (withinConnEvent 2 (boxFinset 2 3 : Set (Site 2)) v x) :=
  anT_chiBox_le_shift (by norm_num) ht' (by norm_num) hv

/-- On `ℤ⁷`, `W(p_c) < 14` alone gives the Aizenman–Newman theorem. -/
example (hW : anT_nbrTriangle 7 (pc 7) < 2 * 7) : tri_AizenmanNewmanTheorem 7 :=
  anT_aizenmanNewmanTheorem (by norm_num) (by exact_mod_cast hW)

/-- On `ℤ⁷`, `W(p_c) < 14` alone gives `γ = 1`. -/
example (hW : anT_nbrTriangle 7 (pc 7) < 2 * 7) :
    Tendsto (fun p => Real.log (tri_chi 7 p) / Real.log (1 / ((pc 7 : ℝ) - p)))
      (𝓝[<] (pc 7 : ℝ)) (𝓝 1) :=
  anT_gamma_eq_one (by norm_num) (by exact_mod_cast hW)

/-- The tree-graph bound on `ℤ³` at `t = 1/2`. -/
example (ht' : (1 / 2 : ℝ).toNNReal ≤ 1) (u y : Site 3) :
    ENNReal.ofReal ((bernoulliProductMeasure (E := Sym2 (Site 3)) (1 / 2 : ℝ).toNNReal ht').real
        ({ω | Connected 3 ω (origin 3) u} ∩ {ω | Connected 3 ω (origin 3) y})) ≤
      ∑' z : Site 3, ENNReal.ofReal (tri_conn 3 (1 / 2) (origin 3) z) *
        ENNReal.ofReal (tri_conn 3 (1 / 2) z u) * ENNReal.ofReal (tri_conn 3 (1 / 2) z y) :=
  anT_treeGraphBound _ ht' u y

/-- The one-step lower bound holds on `ℤ²`. -/
example : anT_IncrementLowerBound 2 := anT_incrementLowerBound (by norm_num)

/-- Finite energy: forcing three edges open on `ℤ²` costs at most `(1/2)³`. -/
example (ht : (1 / 2 : ℝ≥0) ≤ 1) (G T : Finset (Sym2 (Site 2)))
    (A : Set (ConfigSpace (Sym2 (Site 2))))
    (hA : _root_.DependsOn (A.indicator (fun _ => (1 : ℝ))) (T : Set (Sym2 (Site 2)))) :
    ((1 / 2 : ℝ≥0) : ℝ) ^ G.card *
        (bernoulliProductMeasure (E := Sym2 (Site 2)) (1 / 2) ht).real
          {ω | anT_forceOpen G ω ∈ A} ≤
      (bernoulliProductMeasure (E := Sym2 (Site 2)) (1 / 2) ht).real A :=
  anT_forceOpen_finiteEnergy _ ht G T A hA

/-- The truncated box inequality on `ℤ³` with a bridge of length `5` along `e_0`. -/
example {t w : ℝ} (ht0 : 0 ≤ t) (htc : t < pc 3) (hw0 : 0 ≤ w)
    (hW : anT_openTriangle 3 t (coordShift (origin 3) 0 5) ≤ ENNReal.ofReal w) :
    t ^ 5 * (tbr_chiBox 3 2 t * tbr_chiBox 3 (10 - 2 - 5) t - w * tri_chi 3 t ^ 2) ≤
      5 * anT_chiBoxDeriv 3 10 t := by
  exact_mod_cast anT_truncBoxDeriv (d := 3) (by norm_num) ht0 htc hw0 0 (L := 5) (by norm_num) hW
    (n := 10) (k := 2) (by norm_num)

/-- On `ℤ³`, one far open triangle below `1` gives the Aizenman–Newman theorem. -/
example (hF : anT_FarOpenTriangleSmall 3) : tri_AizenmanNewmanTheorem 3 :=
  anT_aizenmanNewmanTheorem_of_far (by norm_num) hF

/-- On `ℤ³`, one far open triangle below `1` alone gives `γ = 1`. -/
example (hF : anT_FarOpenTriangleSmall 3) :
    Tendsto (fun p => Real.log (tri_chi 3 p) / Real.log (1 / ((pc 3 : ℝ) - p)))
      (𝓝[<] (pc 3 : ℝ)) (𝓝 1) :=
  anT_gamma_eq_one_of_far (by norm_num) hF

/-- On `ℤ³`, the triangle condition and the open triangle condition give `γ = 1`. -/
example (hF : anT_FarOpenTriangle 3) (hT : tri_TriangleCondition 3) :
    Tendsto (fun p => Real.log (tri_chi 3 p) / Real.log (1 / ((pc 3 : ℝ) - p)))
      (𝓝[<] (pc 3 : ℝ)) (𝓝 1) :=
  anT_gamma_eq_one_of_triangle (by norm_num) hF hT

/-- On `ℤ⁷`, the open triangle condition turns the triangle condition into the Aizenman–Newman
theorem. -/
example (hF : anT_FarOpenTriangle 7) : tri_AizenmanNewmanTheorem 7 :=
  anT_aizenmanNewmanTheorem_of_farOpenTriangle (by norm_num) hF

/-- On `ℤ³`, the open triangle condition holds. -/
example : anT_FarOpenTriangle 3 := anT_farOpenTriangle (by norm_num)

/-- On `ℤ⁷`, the triangle condition alone gives the Aizenman–Newman theorem. -/
example : tri_AizenmanNewmanTheorem 7 := anT_aizenmanNewmanTheorem_uncond (by norm_num)

/-- On `ℤ³`, the triangle condition alone gives `γ = 1`. -/
example (hT : tri_TriangleCondition 3) :
    Tendsto (fun p => Real.log (tri_chi 3 p) / Real.log (1 / ((pc 3 : ℝ) - p)))
      (𝓝[<] (pc 3 : ℝ)) (𝓝 1) :=
  anT_gamma_eq_one_of_triangleCondition (by norm_num) hT

end MathlibExtTest.Probability.Percolation.AizenmanNewmanTriangle
