/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCSeparatedQuadrupleCLT
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising4DPointwiseIR

/-!
# 4D Critical-Box CLT on Separated Quadruples at the Full Rate `L_R = o(R)`

`ADCSeparatedQuadrupleCLT` proves the 4D critical-box Gaussian CLT from conditional intersection
multiplicity on quadruples whose six pairwise sup-distances are `≥ L_R`, with `L_R² / R → 0`.
Its near-diagonal estimate uses only that `⟨σ σ⟩ ≤ 1`, so each `L`-ball costs its cardinality
`(2L+1)⁴`. `Ising4DPointwiseIR` proves the pointwise critical bound
`⟨σ_x σ_u⟩_{S, β_c(4)} ≤ C / ‖u - x‖_∞²`, uniformly in the finite set `S`. This module uses it
twice.

1. **The `hIR` hypothesis of `adc_4d_hmult_not_of_pointwise_ir` is discharged**
   (`adc_4d_hmult_not`): with no hypothesis, the all-quadruple multi-scale multiplicity
   hypothesis of `adc_4d_critical_box_gaussian_clt_of_multiscale_multiplicity` fails for every
   `M → ∞`.
2. **Weighted ball bound** (`box4_critical_ball_twoPt_le`, every finite `S ⊆ ℤ⁴`): every
   sup-ball of radius `L` carries two-point mass at most `K_b (2L+1)²` from any vertex `u`,
   instead of the trivial `(2L+1)⁴`. Points within distance `L` of `u` are summed by the IR ball
   bound, and the rest have `⟨σ_x σ_u⟩ ≤ C / (L+1)²`.
3. **Full-rate CLT** (`adc_4d_critical_box_gaussian_clt_of_separated_multiplicity_full_rate`):
   the same conclusion as in `ADCSeparatedQuadrupleCLT` under `L_R / R → 0` only. The
   near-diagonal ratio is bounded by `K_b · 192 C_dbl² (16 C_0 / β_c) · (2L+1)² / (2R+1)²`.
   `sqrt_scale_full_rate` and `sqrt_scale_not_old_rate` show that `L_R = ⌊√R⌋` is covered here
   and not by the `L_R² / R → 0` hypothesis.

## Scope note

The separated-quadruple multiplicity hypothesis (`M_R → ∞`, Aizenman–Duminil-Copin 2021) and
box-doubling regularity `hdbl` remain hypotheses, exactly as in `ADCSeparatedQuadrupleCLT`. What
changes is the admissible separation scale: any `L_R = o(R)` (a vanishing fraction of the box)
instead of `L_R = o(√R)`.

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235.
- M. Aizenman, *Geometric analysis of φ⁴ fields and Ising models*, Comm. Math. Phys. 86 (1982),
  1–48.
-/

@[expose] public section

open Finset Filter

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Ising StatMech.Sharpness

/-! ## A. The Diagonal Obstruction, Unconditionally -/

section Obstruction

open StatMech.Lattice StatMech.Percolation StatMech.Ising.Infrared

/-- **The diagonal obstruction with no hypothesis.** The pointwise critical IR bound of
`Ising4DPointwiseIR` discharges `hIR` in `adc_4d_hmult_not_of_pointwise_ir`: the multi-scale
multiplicity hypothesis `hmult` of `adc_4d_critical_box_gaussian_clt_of_multiscale_multiplicity`
fails for every `M → ∞`. -/
theorem adc_4d_hmult_not (M : ℕ → ℝ) (hM_atTop : Tendsto M atTop atTop) :
    ¬ ∀ᶠ R : ℕ in atTop,
      let G := graphS 4 (boxFinset 4 (2 * R))
      ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
        ∃ (K : ℕ) (A : Fin K → Finset {v // v ∈ boxFinset 4 (2 * R)}) (δ : Fin K → ℝ),
          (Set.univ : Set (Fin K)).PairwiseDisjoint A ∧
          M R ≤ ∑ j : Fin K, δ j ∧
          ∀ j : Fin K,
            δ j * fourCurrentClusterIntersectSum G (Ising.betaC 4) (unitEdgeCoupling G)
                (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ ≤
              fourCurrentAnnulusIntersectCardSum G (Ising.betaC 4) (unitEdgeCoupling G)
                (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ (A j) x₁ x₃ := by
  obtain ⟨C, hC, hIR⟩ := ising4d_critical_box_pointwise_ir_eventually
  exact adc_4d_hmult_not_of_pointwise_ir hC hIR M hM_atTop

end Obstruction

/-! ## B. Near-Diagonal Sums with a Weighted Ball Bound -/

section Near

variable {V : Type*} [Fintype V]

private lemma swap12_fr (F : V → V → V → V → ℝ) :
    (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, F a b c d) =
      ∑ b : V, ∑ a : V, ∑ c : V, ∑ d : V, F a b c d := Finset.sum_comm

private lemma swap23_fr (F : V → V → V → V → ℝ) :
    (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, F a b c d) =
      ∑ a : V, ∑ c : V, ∑ b : V, ∑ d : V, F a b c d :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma swap34_fr (F : V → V → V → V → ℝ) :
    (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, F a b c d) =
      ∑ a : V, ∑ b : V, ∑ d : V, ∑ c : V, F a b c d :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Canonical factorization of a 4-fold sum with a pair kernel on the first two slots. -/
private lemma sum4_pair12_fr (h : V → V → ℝ) (g : V → ℝ) :
    (∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V, h x₁ x₂ * g x₃ * g x₄) =
      (∑ a : V, ∑ b : V, h a b) * (∑ x : V, g x) ^ 2 := by
  have hin : ∀ a b : V, (∑ x₃ : V, ∑ x₄ : V, h a b * g x₃ * g x₄) =
      h a b * (∑ x : V, g x) ^ 2 := by
    intro a b
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₃ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₄ _ => ?_
    ring
  simp_rw [hin, ← Finset.sum_mul]

/-- The weighted pair-kernel bound `∑_a ∑_b 1_{ρ(a,b) < L} g a g b ≤ nb ∑ g`, when every
`ρ`-ball of radius `L` carries `g`-mass at most `nb`. -/
private lemma pair_ball_sum_le (ρ : V → V → ℕ) (L : ℕ) {nb : ℝ} {g : V → ℝ}
    (hg0 : ∀ x, 0 ≤ g x)
    (hrow : ∀ a, ∑ b ∈ Finset.univ.filter (fun b => ρ a b < L), g b ≤ nb) :
    (∑ a : V, ∑ b : V, if ρ a b < L then g a * g b else 0) ≤ nb * ∑ x : V, g x := by
  calc (∑ a : V, ∑ b : V, if ρ a b < L then g a * g b else 0)
      = ∑ a : V, g a * ∑ b ∈ Finset.univ.filter (fun b => ρ a b < L), g b :=
        Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_filter, Finset.mul_sum]
    _ ≤ ∑ a : V, g a * nb :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hrow a) (hg0 a)
    _ = nb * ∑ x : V, g x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **Near-diagonal quadruple sum for one vertex `u`, weighted ball form:**
if every `ρ`-ball of radius `L` carries `g`-mass at most `nb`, then
`∑_{x not separated} ∏_i g(x_i) ≤ 6 nb (∑ g)³`. -/
theorem near_quadruple_sum_le_of_ball (ρ : V → V → ℕ) (L : ℕ) {nb : ℝ} {g : V → ℝ}
    (hg0 : ∀ x, 0 ≤ g x)
    (hrow : ∀ a, ∑ b ∈ Finset.univ.filter (fun b => ρ a b < L), g b ≤ nb) :
    (∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V,
      if Separated4 ρ L x₁ x₂ x₃ x₄ then 0 else g x₁ * g x₂ * g x₃ * g x₄) ≤
      6 * nb * (∑ x : V, g x) ^ 3 := by
  set h : V → V → ℝ := fun a b => if ρ a b < L then g a * g b else 0
  set s := ∑ x : V, g x
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun x _ => hg0 x
  have hH : (∑ a : V, ∑ b : V, h a b) ≤ nb * s := pair_ball_sum_le ρ L hg0 hrow
  -- pointwise: the non-separated indicator is at most the sum of the six pair indicators
  have hpt : ∀ x₁ x₂ x₃ x₄ : V,
      (if Separated4 ρ L x₁ x₂ x₃ x₄ then 0 else g x₁ * g x₂ * g x₃ * g x₄) ≤
        h x₁ x₂ * g x₃ * g x₄ + h x₁ x₃ * g x₂ * g x₄ + h x₁ x₄ * g x₂ * g x₃ +
        h x₂ x₃ * g x₁ * g x₄ + h x₂ x₄ * g x₁ * g x₃ + h x₃ x₄ * g x₁ * g x₂ := by
    intro x₁ x₂ x₃ x₄
    have h1 := hg0 x₁; have h2 := hg0 x₂; have h3 := hg0 x₃; have h4 := hg0 x₄
    have hP : ∀ a b c d : V, 0 ≤ h a b * g c * g d := fun a b c d => by
      simp only [h]; split_ifs
      · have := hg0 a; have := hg0 b; have := hg0 c; have := hg0 d; positivity
      · simp
    have hall := add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (hP x₁ x₂ x₃ x₄) (hP x₁ x₃ x₂ x₄)) (hP x₁ x₄ x₂ x₃)) (hP x₂ x₃ x₁ x₄))
      (hP x₂ x₄ x₁ x₃)) (hP x₃ x₄ x₁ x₂)
    by_cases hS : Separated4 ρ L x₁ x₂ x₃ x₄
    · simp only [hS, ↓reduceIte]; exact hall
    · simp only [hS, ↓reduceIte]
      unfold Separated4 at hS
      have hcases : ρ x₁ x₂ < L ∨ ρ x₁ x₃ < L ∨ ρ x₁ x₄ < L ∨ ρ x₂ x₃ < L ∨
          ρ x₂ x₄ < L ∨ ρ x₃ x₄ < L := by omega
      rcases hcases with hc | hc | hc | hc | hc | hc
      · have : h x₁ x₂ * g x₃ * g x₄ = g x₁ * g x₂ * g x₃ * g x₄ := by simp only [h, hc, ↓reduceIte]
        linarith [hP x₁ x₃ x₂ x₄, hP x₁ x₄ x₂ x₃, hP x₂ x₃ x₁ x₄, hP x₂ x₄ x₁ x₃,
          hP x₃ x₄ x₁ x₂]
      · have : h x₁ x₃ * g x₂ * g x₄ = g x₁ * g x₂ * g x₃ * g x₄ := by
          simp only [h, hc, ↓reduceIte]; ring
        linarith [hP x₁ x₂ x₃ x₄, hP x₁ x₄ x₂ x₃, hP x₂ x₃ x₁ x₄, hP x₂ x₄ x₁ x₃,
          hP x₃ x₄ x₁ x₂]
      · have : h x₁ x₄ * g x₂ * g x₃ = g x₁ * g x₂ * g x₃ * g x₄ := by
          simp only [h, hc, ↓reduceIte]; ring
        linarith [hP x₁ x₂ x₃ x₄, hP x₁ x₃ x₂ x₄, hP x₂ x₃ x₁ x₄, hP x₂ x₄ x₁ x₃,
          hP x₃ x₄ x₁ x₂]
      · have : h x₂ x₃ * g x₁ * g x₄ = g x₁ * g x₂ * g x₃ * g x₄ := by
          simp only [h, hc, ↓reduceIte]; ring
        linarith [hP x₁ x₂ x₃ x₄, hP x₁ x₃ x₂ x₄, hP x₁ x₄ x₂ x₃, hP x₂ x₄ x₁ x₃,
          hP x₃ x₄ x₁ x₂]
      · have : h x₂ x₄ * g x₁ * g x₃ = g x₁ * g x₂ * g x₃ * g x₄ := by
          simp only [h, hc, ↓reduceIte]; ring
        linarith [hP x₁ x₂ x₃ x₄, hP x₁ x₃ x₂ x₄, hP x₁ x₄ x₂ x₃, hP x₂ x₃ x₁ x₄,
          hP x₃ x₄ x₁ x₂]
      · have : h x₃ x₄ * g x₁ * g x₂ = g x₁ * g x₂ * g x₃ * g x₄ := by
          simp only [h, hc, ↓reduceIte]; ring
        linarith [hP x₁ x₂ x₃ x₄, hP x₁ x₃ x₂ x₄, hP x₁ x₄ x₂ x₃, hP x₂ x₃ x₁ x₄,
          hP x₂ x₄ x₁ x₃]
  -- each of the six pair sums factorizes to the canonical form
  have e12 := sum4_pair12_fr h g
  have e13 : (∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V, h x₁ x₃ * g x₂ * g x₄) =
      (∑ a : V, ∑ b : V, h a b) * s ^ 2 :=
    (swap23_fr fun a b c d => h a c * g b * g d).trans e12
  have e14 : (∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V, h x₁ x₄ * g x₂ * g x₃) =
      (∑ a : V, ∑ b : V, h a b) * s ^ 2 :=
    ((swap34_fr fun a b c d => h a d * g b * g c).trans
      (swap23_fr fun a b d c => h a d * g b * g c)).trans e12
  have e23 : (∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V, h x₂ x₃ * g x₁ * g x₄) =
      (∑ a : V, ∑ b : V, h a b) * s ^ 2 :=
    ((swap12_fr fun a b c d => h b c * g a * g d).trans
      (swap23_fr fun b a c d => h b c * g a * g d)).trans e12
  have e24 : (∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V, h x₂ x₄ * g x₁ * g x₃) =
      (∑ a : V, ∑ b : V, h a b) * s ^ 2 :=
    (((swap12_fr fun a b c d => h b d * g a * g c).trans
      (swap34_fr fun b a c d => h b d * g a * g c)).trans
      (swap23_fr fun b a d c => h b d * g a * g c)).trans e12
  have e34 : (∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V, h x₃ x₄ * g x₁ * g x₂) =
      (∑ a : V, ∑ b : V, h a b) * s ^ 2 :=
    ((((swap23_fr fun a b c d => h c d * g a * g b).trans
      (swap12_fr fun a c b d => h c d * g a * g b)).trans
      (swap34_fr fun c a b d => h c d * g a * g b)).trans
      (swap23_fr fun c a d b => h c d * g a * g b)).trans e12
  calc (∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V,
        if Separated4 ρ L x₁ x₂ x₃ x₄ then 0 else g x₁ * g x₂ * g x₃ * g x₄)
      ≤ ∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V,
          (h x₁ x₂ * g x₃ * g x₄ + h x₁ x₃ * g x₂ * g x₄ + h x₁ x₄ * g x₂ * g x₃ +
            h x₂ x₃ * g x₁ * g x₄ + h x₂ x₄ * g x₁ * g x₃ + h x₃ x₄ * g x₁ * g x₂) :=
        Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ =>
          Finset.sum_le_sum fun x₃ _ => Finset.sum_le_sum fun x₄ _ => hpt x₁ x₂ x₃ x₄
    _ = 6 * ((∑ a : V, ∑ b : V, h a b) * s ^ 2) := by
        simp only [Finset.sum_add_distrib]
        rw [e12, e13, e14, e23, e24, e34]
        ring
    _ ≤ 6 * ((nb * s) * s ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH (sq_nonneg s)) (by norm_num)
    _ = 6 * nb * s ^ 3 := by ring

private lemma sum4_sum_comm_fr (F : V → V → V → V → V → ℝ) :
    (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ u : V, F a b c d u) =
      ∑ u : V, ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, F a b c d u := by
  calc (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ u : V, F a b c d u)
      = ∑ a : V, ∑ b : V, ∑ c : V, ∑ u : V, ∑ d : V, F a b c d u :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a : V, ∑ b : V, ∑ u : V, ∑ c : V, ∑ d : V, F a b c d u :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a : V, ∑ u : V, ∑ b : V, ∑ c : V, ∑ d : V, F a b c d u :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

end Near

section NearTree

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Near-diagonal tree sum, weighted ball form (unconditional):** if every `ρ`-ball of radius
`L` carries two-point mass at most `nb` from every vertex `u`, the tree diagrams of the
non-separated quadruples sum to at most `6 nb ∑_u χ_u³`, `χ_u = ∑_x ⟨σ_x σ_u⟩`. -/
theorem nearTreeSum_le_of_ball {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (ρ : V → V → ℕ) (L : ℕ) {nb : ℝ}
    (hrow : ∀ u a : V, ∑ b ∈ Finset.univ.filter (fun b => ρ a b < L), twoPt G β J b u ≤ nb) :
    (∑ x₁ : V, ∑ x₂ : V, ∑ x₃ : V, ∑ x₄ : V,
      if Separated4 ρ L x₁ x₂ x₃ x₄ then 0 else treeDiagram G β J x₁ x₂ x₃ x₄) ≤
      6 * nb * ∑ u : V, (∑ x : V, twoPt G β J x u) ^ 3 := by
  have hite : ∀ x₁ x₂ x₃ x₄ : V,
      (if Separated4 ρ L x₁ x₂ x₃ x₄ then 0 else treeDiagram G β J x₁ x₂ x₃ x₄) =
        ∑ u : V, (if Separated4 ρ L x₁ x₂ x₃ x₄ then 0 else
          twoPt G β J x₁ u * twoPt G β J x₂ u * twoPt G β J x₃ u * twoPt G β J x₄ u) := by
    intro x₁ x₂ x₃ x₄
    unfold treeDiagram
    split_ifs <;> simp
  simp_rw [hite]
  rw [sum4_sum_comm_fr (fun x₁ x₂ x₃ x₄ u => if Separated4 ρ L x₁ x₂ x₃ x₄ then 0 else
    twoPt G β J x₁ u * twoPt G β J x₂ u * twoPt G β J x₃ u * twoPt G β J x₄ u), Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  exact near_quadruple_sum_le_of_ball ρ L (g := fun x => twoPt G β J x u)
    (fun x => twoPt_nonneg_of_ferro G hβ hJ x u) (hrow u)

end NearTree

/-! ## C. 4D Critical Boxes at the Full Rate -/

section Box4

open StatMech.Lattice StatMech.Percolation StatMech.Ising.Infrared

/-- Box facts at `β_c(4)` (the same estimates as in
`adc_4d_critical_box_gaussian_clt_of_multiscale_multiplicity`): `β_R > 0`, the second-moment
lower bound `(2R+1)⁴ β_R ≤ ⟨M²⟩`, the row bound `∑_x ⟨σ_x σ_u⟩ ≤ α`, and the IR bound on `α`. -/
private lemma box4_critical_facts_fr {C0 : ℝ} (hC0pos : 0 < C0)
    (hball : ∀ R : ℕ, ∑ z ∈ boxFinset 4 R, freePhysTwoPoint 4 (Ising.betaC 4) z ≤
      C0 / Ising.betaC 4 * ((2 * R + 1 : ℝ) ^ 2))
    (hβc_pos : 0 < Ising.betaC 4) (R : ℕ) :
    0 < ∑ z ∈ boxFinset 4 R, corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z ∧
    ((2 * R + 1 : ℝ) ^ 4) *
        (∑ z ∈ boxFinset 4 R, corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z) ≤
      isingExpectation (graphS 4 (boxFinset 4 (2 * R))) (Ising.betaC 4) 0
        (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 2) ∧
    (∀ u : {v // v ∈ boxFinset 4 (2 * R)},
      ∑ x : {v // v ∈ boxFinset 4 (2 * R)},
        twoPt (graphS 4 (boxFinset 4 (2 * R))) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 (2 * R)))) x u ≤
        ∑ z ∈ boxFinset 4 (4 * R), freePhysTwoPoint 4 (Ising.betaC 4) z) ∧
    0 ≤ ∑ z ∈ boxFinset 4 (4 * R), freePhysTwoPoint 4 (Ising.betaC 4) z ∧
    ∑ z ∈ boxFinset 4 (4 * R), freePhysTwoPoint 4 (Ising.betaC 4) z ≤
      (16 * C0 / Ising.betaC 4) * ((2 * R + 1 : ℝ) ^ 2) := by
  let G := graphS 4 (boxFinset 4 (2 * R))
  set m2 := isingExpectation G (Ising.betaC 4) 0
    (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 2)
  set α := ∑ z ∈ boxFinset 4 (4 * R), freePhysTwoPoint 4 (Ising.betaC 4) z
  set βR := ∑ z ∈ boxFinset 4 R, corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z
  have hβR_pos : 0 < βR := by
    have hge := critical_ising_ball_susceptibility_ge (d := 4) (by omega) R
    have hpos : 0 < ((R : ℝ) + 1) / ((2 * (4 : ℕ) : ℝ) * Real.tanh (Ising.betaC 4)) := by
      have ht : 0 < Real.tanh (Ising.betaC 4) := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (Real.sinh_pos_iff.mpr hβc_pos) (Real.cosh_pos _)
      positivity
    exact lt_of_lt_of_le hpos hge.1
  have hm2_ge : ((2 * R + 1 : ℝ) ^ 4) * βR ≤ m2 := by
    have hm2_eq : m2 = ∑ a : {v // v ∈ boxFinset 4 (2 * R)},
        ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
          freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a b :=
      freeBox_totalSpin_secondMoment_eq_sum_freeCorr 4 (boxFinset 4 (2 * R)) (Ising.betaC 4)
    rw [hm2_eq]
    have hsub : boxFinset 4 R ⊆ boxFinset 4 (2 * R) := boxFinset_mono (by omega)
    have hinner : ∀ a : {v // v ∈ boxFinset 4 (2 * R)}, a.1 ∈ boxFinset 4 R →
        βR ≤ ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
          freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a b := by
      intro a ha
      have hbox : (boxFinset 4 R).image (fun z => z + a.1) ⊆ boxFinset 4 (2 * R) := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
        exact add_mem_boxFinset_two_mul hz ha
      have htrans : ∀ (z : Site 4) (hz : z ∈ boxFinset 4 R),
          corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z ≤
            freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a
              ⟨z + a.1, hbox (Finset.mem_image_of_mem _ hz)⟩ := by
        intro z hz
        unfold corrOriginInner
        rw [dite_eq_left (origin_mem_boxFinset 4 R), dite_eq_left hz,
          ← freeCorr_translate (Ising.betaC 4) (boxFinset 4 R) a.1
            ⟨Percolation.origin 4, origin_mem_boxFinset 4 R⟩ ⟨z, hz⟩]
        have hsub_tr : (boxFinset 4 R).image (fun w => w + a.1) ⊆ boxFinset 4 (2 * R) := hbox
        have h1 := freeCorr_mono_subset hβc_pos.le hsub_tr
          ⟨Percolation.origin 4 + a.1, Finset.mem_image_of_mem _ (origin_mem_boxFinset 4 R)⟩
          ⟨z + a.1, Finset.mem_image_of_mem _ hz⟩
        have h0a : (⟨Percolation.origin 4 + a.1,
            hsub_tr (Finset.mem_image_of_mem _ (origin_mem_boxFinset 4 R))⟩ :
              {v // v ∈ boxFinset 4 (2 * R)}) = a := by
          apply Subtype.ext; ext i; simp [Percolation.origin]
        simpa only [h0a] using h1
      let f : {z // z ∈ boxFinset 4 R} → {v // v ∈ boxFinset 4 (2 * R)} :=
        fun z => ⟨z.1 + a.1, hbox (Finset.mem_image_of_mem _ z.2)⟩
      have hfinj : Function.Injective f := fun z₁ z₂ heq =>
        Subtype.ext (add_right_cancel
          (congrArg (Subtype.val : {v // v ∈ boxFinset 4 (2 * R)} → Site 4) heq))
      calc βR = ∑ z : {z // z ∈ boxFinset 4 R},
              corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z.1 := by
            rw [Finset.sum_coe_sort (boxFinset 4 R)]
        _ ≤ ∑ z : {z // z ∈ boxFinset 4 R},
              freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a (f z) :=
            Finset.sum_le_sum fun z _ => htrans z.1 z.2
        _ = ∑ b ∈ Finset.univ.image f,
              freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a b :=
            (Finset.sum_image (f := fun b =>
              freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a b)
              (fun x _ y _ hxy => hfinj hxy)).symm
        _ ≤ ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
              freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a b :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ =>
              freeCorr_nonneg 4 hβc_pos.le _ _ _
    let incl : {v // v ∈ boxFinset 4 R} → {v // v ∈ boxFinset 4 (2 * R)} :=
      fun a => ⟨a.1, hsub a.2⟩
    have hinj : Function.Injective incl := fun a₁ a₂ heq =>
      Subtype.ext (congrArg (Subtype.val : {v // v ∈ boxFinset 4 (2 * R)} → Site 4) heq)
    calc ((2 * R + 1 : ℝ) ^ 4) * βR
        = ((boxFinset 4 R).card : ℝ) * βR := by rw [boxFinset_card, Nat.cast_pow]; push_cast; rfl
      _ = ∑ _a : {v // v ∈ boxFinset 4 R}, βR := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ ∑ a : {v // v ∈ boxFinset 4 R},
            ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
              freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) (incl a) b :=
          Finset.sum_le_sum fun a _ => hinner (incl a) a.2
      _ = ∑ a ∈ Finset.univ.image incl,
            ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
              freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a b :=
          (Finset.sum_image (f := fun a => ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
            freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a b)
            (fun x _ y _ hxy => hinj hxy)).symm
      _ ≤ ∑ a : {v // v ∈ boxFinset 4 (2 * R)},
            ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
              freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a b :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ =>
            Finset.sum_nonneg fun b _ => freeCorr_nonneg 4 hβc_pos.le _ _ _
  have hrow_le_α : ∀ u : {v // v ∈ boxFinset 4 (2 * R)},
      ∑ x : {v // v ∈ boxFinset 4 (2 * R)},
        twoPt G (Ising.betaC 4) (unitEdgeCoupling G) x u ≤ α := by
    intro u
    dsimp only [G]
    simp_rw [twoPt_graphS_unitEdge_eq_freeCorr]
    have hsub : (Finset.univ : Finset {v // v ∈ boxFinset 4 (2 * R)}).image
        (fun x => u.1 - x.1) ⊆ boxFinset 4 (4 * R) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
      simpa [show 2 * (2 * R) = 4 * R by omega] using sub_mem_boxFinset_two_mul x.2 u.2
    have hphys_nn : ∀ z : Site 4, 0 ≤ freePhysTwoPoint 4 (Ising.betaC 4) z := by
      intro z
      let n : ℕ := Finset.univ.sup fun i : Fin 4 => (z i).natAbs
      have hzn : z ∈ boxFinset 4 n := by
        rw [mem_boxFinset]
        intro i
        exact Finset.le_sup (f := fun j : Fin 4 => (z j).natAbs) (Finset.mem_univ i)
      have hle := freeCorr_le_freePhysTwoPoint_sub hβc_pos.le (boxFinset 4 n)
        ⟨Percolation.origin 4, origin_mem_boxFinset 4 n⟩ ⟨z, hzn⟩
      have hzsub : z - Percolation.origin 4 = z := by
        ext i; simp [Percolation.origin]
      rw [hzsub] at hle
      exact (freeCorr_nonneg 4 hβc_pos.le (boxFinset 4 n) _ _).trans hle
    calc ∑ x : {v // v ∈ boxFinset 4 (2 * R)},
            freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) x u
        ≤ ∑ x : {v // v ∈ boxFinset 4 (2 * R)},
            freePhysTwoPoint 4 (Ising.betaC 4) (u.1 - x.1) :=
          Finset.sum_le_sum fun x _ =>
            freeCorr_le_freePhysTwoPoint_sub hβc_pos.le (boxFinset 4 (2 * R)) x u
      _ = ∑ z ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 (2 * R)}).image
            (fun x => u.1 - x.1), freePhysTwoPoint 4 (Ising.betaC 4) z := by
          rw [Finset.sum_image (f := fun z => freePhysTwoPoint 4 (Ising.betaC 4) z)]
          intro x₁ _ x₂ _ heq
          exact Subtype.ext (sub_right_inj.mp heq)
      _ ≤ α := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hphys_nn z
  have hα_nn : 0 ≤ α := by
    have h0 := hrow_le_α ⟨Percolation.origin 4, origin_mem_boxFinset 4 (2 * R)⟩
    have hnn : 0 ≤ ∑ x : {v // v ∈ boxFinset 4 (2 * R)},
        twoPt G (Ising.betaC 4) (unitEdgeCoupling G) x
          ⟨Percolation.origin 4, origin_mem_boxFinset 4 (2 * R)⟩ :=
      Finset.sum_nonneg fun x _ => by
        dsimp only [G]; rw [twoPt_graphS_unitEdge_eq_freeCorr]
        exact freeCorr_nonneg 4 hβc_pos.le _ _ _
    exact hnn.trans h0
  have hα_ir : α ≤ (16 * C0 / Ising.betaC 4) * ((2 * R + 1 : ℝ) ^ 2) := by
    have h1 := hball (4 * R)
    push_cast at h1
    have h8R : (2 * (4 * (R : ℝ)) + 1 : ℝ) ^ 2 ≤ 16 * ((2 * (R : ℝ) + 1 : ℝ) ^ 2) := by
      have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
      nlinarith
    calc α ≤ C0 / Ising.betaC 4 * ((2 * (4 * (R : ℝ)) + 1 : ℝ) ^ 2) := h1
      _ ≤ C0 / Ising.betaC 4 * (16 * ((2 * (R : ℝ) + 1 : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left h8R (by positivity)
      _ = (16 * C0 / Ising.betaC 4) * ((2 * R + 1 : ℝ) ^ 2) := by ring
  exact ⟨hβR_pos, hm2_ge, hrow_le_α, hα_nn, hα_ir⟩

/-- **Weighted ball bound at `β_c(4)` (unconditional, every finite `S ⊆ ℤ⁴`):** every sup-ball of
radius `L` carries two-point mass at most `K_b (2L+1)²` from any vertex `u`, with `K_b`
independent of `S`, `L`, the centre and `u`. -/
theorem box4_critical_ball_twoPt_le :
    ∃ Kb : ℝ, 0 < Kb ∧ ∀ (S : Finset (Site 4)) (L : ℕ) (a u : {v // v ∈ S}),
      ∑ b ∈ Finset.univ.filter (fun b : {v // v ∈ S} => supDist a.1 b.1 < L),
          twoPt (graphS 4 S) (Ising.betaC 4) (unitEdgeCoupling (graphS 4 S)) b u ≤
        Kb * (2 * L + 1 : ℝ) ^ 2 := by
  obtain ⟨C0, hC0pos, hball⟩ :=
    critical_ising_ball_susceptibility_le_dim_ge_three (d := 4) (by omega)
  obtain ⟨C, hC, hir⟩ := ising4d_critical_box_pointwise_ir
  have hβc_pos : 0 < Ising.betaC 4 := by
    rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le (by omega : 2 ≤ 4),
      isingFK_betaC_eq_tildeBetaCIsing (by omega : 2 ≤ 4)]
    exact tildeBetaCIsing_pos (by omega : 2 ≤ 4)
  have hphys_nn : ∀ z : Site 4, 0 ≤ freePhysTwoPoint 4 (Ising.betaC 4) z := by
    intro z
    let n : ℕ := Finset.univ.sup fun i : Fin 4 => (z i).natAbs
    have hzn : z ∈ boxFinset 4 n := by
      rw [mem_boxFinset]
      intro i
      exact Finset.le_sup (f := fun j : Fin 4 => (z j).natAbs) (Finset.mem_univ i)
    have hle := freeCorr_le_freePhysTwoPoint_sub hβc_pos.le (boxFinset 4 n)
      ⟨Percolation.origin 4, origin_mem_boxFinset 4 n⟩ ⟨z, hzn⟩
    have hzsub : z - Percolation.origin 4 = z := by
      ext i; simp [Percolation.origin]
    rw [hzsub] at hle
    exact (freeCorr_nonneg 4 hβc_pos.le (boxFinset 4 n) _ _).trans hle
  refine ⟨C0 / Ising.betaC 4 + 4 * C, by positivity, fun S L a u => ?_⟩
  set G := graphS 4 S
  set g : {v // v ∈ S} → ℝ := fun b => twoPt G (Ising.betaC 4) (unitEdgeCoupling G) b u
  set T := Finset.univ.filter (fun b : {v // v ∈ S} => supDist a.1 b.1 < L)
  have hg0 : ∀ b, 0 ≤ g b := fun b =>
    twoPt_nonneg_of_ferro G hβc_pos.le (fun e _ => unitEdgeCoupling_nonneg G e) b u
  have hgphys : ∀ b, g b ≤ freePhysTwoPoint 4 (Ising.betaC 4) (u.1 - b.1) := fun b => by
    simp only [g, G]
    rw [twoPt_graphS_unitEdge_eq_freeCorr]
    exact freeCorr_le_freePhysTwoPoint_sub hβc_pos.le S b u
  rw [← Finset.sum_filter_add_sum_filter_not T (fun b => supDist b.1 u.1 ≤ L)]
  -- part 1: points within distance `L` of `u`, by the IR ball bound
  have hA : ∑ b ∈ T.filter (fun b => supDist b.1 u.1 ≤ L), g b ≤
      C0 / Ising.betaC 4 * (2 * L + 1 : ℝ) ^ 2 := by
    have hsub : (T.filter (fun b => supDist b.1 u.1 ≤ L)).image (fun b => u.1 - b.1) ⊆
        boxFinset 4 L := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩
      have hbL := (Finset.mem_filter.mp hb).2
      rw [mem_boxFinset]
      intro i
      have hi : (u.1 i - b.1 i).natAbs ≤ supDist b.1 u.1 :=
        Finset.le_sup (f := fun i => (u.1 i - b.1 i).natAbs) (Finset.mem_univ i)
      simpa using hi.trans hbL
    calc ∑ b ∈ T.filter (fun b => supDist b.1 u.1 ≤ L), g b
        ≤ ∑ b ∈ T.filter (fun b => supDist b.1 u.1 ≤ L),
            freePhysTwoPoint 4 (Ising.betaC 4) (u.1 - b.1) :=
          Finset.sum_le_sum fun b _ => hgphys b
      _ = ∑ z ∈ (T.filter (fun b => supDist b.1 u.1 ≤ L)).image (fun b => u.1 - b.1),
            freePhysTwoPoint 4 (Ising.betaC 4) z := by
          rw [Finset.sum_image (f := fun z => freePhysTwoPoint 4 (Ising.betaC 4) z)]
          intro x₁ _ x₂ _ heq
          exact Subtype.ext (sub_right_inj.mp heq)
      _ ≤ ∑ z ∈ boxFinset 4 L, freePhysTwoPoint 4 (Ising.betaC 4) z :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hphys_nn z
      _ ≤ C0 / Ising.betaC 4 * (2 * L + 1 : ℝ) ^ 2 := hball L
  -- part 2: points farther than `L` from `u`, by the pointwise bound
  have hfar : ∀ b ∈ T.filter (fun b => ¬ supDist b.1 u.1 ≤ L), g b ≤ C / ((L : ℝ) + 1) ^ 2 := by
    intro b hb
    have hbL : L + 1 ≤ supDist b.1 u.1 := by
      have := (Finset.mem_filter.mp hb).2; omega
    have hne : u ≠ b := by
      intro h
      rw [h, supDist_eq_zero_iff.mpr rfl] at hbL
      omega
    have h1 : g b ≤ C / (supDist b.1 u.1 : ℝ) ^ 2 := hir S b u hne
    have hcast : (L : ℝ) + 1 ≤ (supDist b.1 u.1 : ℝ) := by exact_mod_cast hbL
    refine h1.trans (div_le_div_of_nonneg_left hC.le (by positivity) ?_)
    exact pow_le_pow_left₀ (by positivity) hcast 2
  have hcard : ((T.filter (fun b => ¬ supDist b.1 u.1 ≤ L)).card : ℝ) ≤ (2 * L + 1 : ℝ) ^ 4 := by
    have h1 : ((T.filter (fun b => ¬ supDist b.1 u.1 ≤ L)).card : ℝ) ≤ (T.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le T _
    exact h1.trans (box_supDist_ball_card_le S L a)
  have hB : ∑ b ∈ T.filter (fun b => ¬ supDist b.1 u.1 ≤ L), g b ≤
      4 * C * (2 * L + 1 : ℝ) ^ 2 := by
    have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have hsq : (2 * L + 1 : ℝ) ^ 2 ≤ 4 * ((L : ℝ) + 1) ^ 2 := by nlinarith
    calc ∑ b ∈ T.filter (fun b => ¬ supDist b.1 u.1 ≤ L), g b
        ≤ ((T.filter (fun b => ¬ supDist b.1 u.1 ≤ L)).card : ℝ) * (C / ((L : ℝ) + 1) ^ 2) := by
          have := Finset.sum_le_card_nsmul _ _ _ hfar
          simpa [nsmul_eq_mul] using this
      _ ≤ (2 * L + 1 : ℝ) ^ 4 * (C / ((L : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C * (2 * L + 1 : ℝ) ^ 2 * ((2 * L + 1 : ℝ) ^ 2 / ((L : ℝ) + 1) ^ 2) := by
          field_simp
      _ ≤ C * (2 * L + 1 : ℝ) ^ 2 * 4 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_iff₀ (by positivity)]
          exact hsq
      _ = 4 * C * (2 * L + 1 : ℝ) ^ 2 := by ring
  calc ∑ b ∈ T.filter (fun b => supDist b.1 u.1 ≤ L), g b +
        ∑ b ∈ T.filter (fun b => ¬ supDist b.1 u.1 ≤ L), g b
      ≤ C0 / Ising.betaC 4 * (2 * L + 1 : ℝ) ^ 2 + 4 * C * (2 * L + 1 : ℝ) ^ 2 :=
        add_le_add hA hB
    _ = (C0 / Ising.betaC 4 + 4 * C) * (2 * L + 1 : ℝ) ^ 2 := by ring

/-- The full rate: `L_R / R → 0` implies `(2 L_R + 1)² / (2R+1)² → 0`. -/
lemma full_rate_tendsto_zero (L : ℕ → ℕ)
    (hL : Tendsto (fun R : ℕ => (L R : ℝ) / R) atTop (nhds 0)) :
    Tendsto (fun R : ℕ => (2 * (L R : ℝ) + 1) ^ 2 / (2 * R + 1) ^ 2) atTop (nhds 0) := by
  set q : ℕ → ℝ := fun R => (L R : ℝ) / R + 1 / (2 * R + 1)
  have hq : Tendsto q atTop (nhds 0) := by
    have h1 : Tendsto (fun R : ℕ => (1 : ℝ) / (2 * R + 1)) atTop (nhds 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact tendsto_atTop_add_const_right _ 1
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    simpa [q] using hL.add h1
  have hq2 : Tendsto (fun R => q R ^ 2) atTop (nhds 0) := by simpa using hq.pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq2 ?_ ?_
  · exact Eventually.of_forall fun R => by positivity
  · filter_upwards [eventually_ge_atTop 1] with R hR
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    set l : ℝ := (L R : ℝ)
    have hl : 0 ≤ l := Nat.cast_nonneg _
    have hden : (0 : ℝ) < 2 * R + 1 := by positivity
    have hRpos : (0 : ℝ) < R := by linarith
    have hle : (2 * l + 1) / (2 * R + 1) ≤ q R := by
      simp only [q]
      rw [div_le_iff₀ hden]
      have e1 : l / R * (2 * R + 1) = 2 * l + l / R := by
        field_simp
      have e2 : 1 / (2 * (R : ℝ) + 1) * (2 * R + 1) = 1 := by field_simp
      rw [add_mul, e1, e2]
      have : 0 ≤ l / R := by positivity
      linarith
    calc (2 * l + 1) ^ 2 / (2 * (R : ℝ) + 1) ^ 2 = ((2 * l + 1) / (2 * R + 1)) ^ 2 := by
          rw [div_pow]
      _ ≤ q R ^ 2 := pow_le_pow_left₀ (by positivity) hle 2

/-- `L_R = ⌊√R⌋` satisfies the full-rate hypothesis `L_R / R → 0`. -/
lemma sqrt_scale_full_rate : Tendsto (fun R : ℕ => (Nat.sqrt R : ℝ) / R) atTop (nhds 0) := by
  have hlim : Tendsto (fun R : ℕ => (1 : ℝ) / Real.sqrt R) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun R => by positivity
  · filter_upwards [eventually_ge_atTop 1] with R hR
    have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
    have hs2 : ((Nat.sqrt R : ℝ)) ^ 2 ≤ (R : ℝ) := by
      have := Nat.sqrt_le' R
      exact_mod_cast this
    have hs : (Nat.sqrt R : ℝ) ≤ Real.sqrt R := by
      simpa using Real.abs_le_sqrt hs2
    have hsq : Real.sqrt (R : ℝ) * Real.sqrt R = R := Real.mul_self_sqrt hRpos.le
    have hsqpos : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.mpr hRpos
    calc (Nat.sqrt R : ℝ) / R ≤ Real.sqrt R / R := div_le_div_of_nonneg_right hs hRpos.le
      _ = 1 / Real.sqrt R := by
          rw [div_eq_div_iff hRpos.ne' hsqpos.ne', one_mul]
          exact hsq

/-- `L_R = ⌊√R⌋` does **not** satisfy the hypothesis `L_R² / R → 0` of
`adc_4d_critical_box_gaussian_clt_of_separated_multiplicity`: the ratio stays `≥ 1/4`. -/
lemma sqrt_scale_not_old_rate :
    ¬ Tendsto (fun R : ℕ => (Nat.sqrt R : ℝ) ^ 2 / R) atTop (nhds 0) := by
  intro h
  have hsmall := h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨R, hRs, hR1⟩ := (hsmall.and (eventually_ge_atTop 1)).exists
  have hspos : 0 < Nat.sqrt R := Nat.sqrt_pos.mpr (by omega)
  have hlt : R < (Nat.sqrt R + 1) ^ 2 := Nat.lt_succ_sqrt' R
  have hle4 : R ≤ 4 * Nat.sqrt R ^ 2 := by nlinarith
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR1
  have hle4' : (R : ℝ) ≤ 4 * (Nat.sqrt R : ℝ) ^ 2 := by exact_mod_cast hle4
  rw [div_lt_iff₀ hRpos] at hRs
  linarith

/-- **4D critical-box Gaussian CLT at the full rate `L_R = o(R)`:** at `β = β_c(4)` on `B_{2R}`,
under box-doubling regularity, a separation scale `L_R` with `L_R / R → 0`, and conditional
intersection multiplicity `M_R → ∞` on every quadruple whose six pairwise sup-distances are
`≥ L_R`, the normalized 4th cumulant of the total spin tends to `0` and the rescaled total spin
converges in characteristic function to `N(0, 1)`. -/
theorem adc_4d_critical_box_gaussian_clt_of_separated_multiplicity_full_rate
    {C_dbl : ℝ} (hCdbl : 0 < C_dbl)
    (hdbl : ∀ᶠ R : ℕ in atTop,
      ∑ z ∈ boxFinset 4 (4 * R), freePhysTwoPoint 4 (Ising.betaC 4) z ≤
        C_dbl * ∑ z ∈ boxFinset 4 R, corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z)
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
  obtain ⟨C0, hC0pos, hball⟩ :=
    critical_ising_ball_susceptibility_le_dim_ge_three (d := 4) (by omega)
  obtain ⟨Kb, hKb, hballpt⟩ := box4_critical_ball_twoPt_le
  have hβc_pos : 0 < Ising.betaC 4 := by
    rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le (by omega : 2 ≤ 4),
      isingFK_betaC_eq_tildeBetaCIsing (by omega : 2 ≤ 4)]
    exact tildeBetaCIsing_pos (by omega : 2 ≤ 4)
  have hne : ∀ R : ℕ, Nonempty {v // v ∈ boxFinset 4 (2 * R)} := fun R =>
    ⟨⟨Percolation.origin 4, origin_mem_boxFinset 4 (2 * R)⟩⟩
  set K1 : ℝ := 16 * C0 / Ising.betaC 4
  have hK1 : 0 < K1 := by positivity
  set C_tree : ℝ := 16 * C_dbl ^ 2 * K1 ^ 2
  set C_near : ℝ := 192 * C_dbl ^ 2 * K1
  have hm2_atTop : Tendsto
      (fun R : ℕ => isingExpectation (graphS 4 (boxFinset 4 (2 * R))) (Ising.betaC 4) 0
        (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 2))
      atTop atTop := by
    have hden_pos : 0 < (2 * (4 : ℕ) : ℝ) * Real.tanh (Ising.betaC 4) := by
      have ht : 0 < Real.tanh (Ising.betaC 4) := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (Real.sinh_pos_iff.mpr hβc_pos) (Real.cosh_pos _)
      positivity
    have hlin : Tendsto
        (fun R : ℕ => ((R : ℝ) + 1) / ((2 * (4 : ℕ) : ℝ) * Real.tanh (Ising.betaC 4)))
        atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const hden_pos
    refine tendsto_atTop_mono (fun R => ?_) hlin
    have h1 : (1 : ℝ) ≤ (2 * R + 1 : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    have hge : ((R : ℝ) + 1) / ((2 * (4 : ℕ) : ℝ) * Real.tanh (Ising.betaC 4)) ≤
        ((2 * R + 1 : ℝ) ^ 4 * ((R : ℝ) + 1)) / ((2 * (4 : ℕ) : ℝ) * Real.tanh (Ising.betaC 4)) :=
      div_le_div_of_nonneg_right
        (by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (R : ℝ) + 1))
        hden_pos.le
    exact hge.trans (critical_ising_box_secondMoment_ge (d := 4) (by omega) R)
  have hrate := full_rate_tendsto_zero L hL
  have hMpos : ∀ᶠ R in atTop, 0 < M R :=
    (tendsto_atTop.mp hM_atTop 1).mono fun _ hn => by linarith
  -- the per-`R` cumulant bound
  have hbound : ∀ᶠ R : ℕ in atTop,
      let G := graphS 4 (boxFinset 4 (2 * R))
      let m2 := isingExpectation G (Ising.betaC 4) 0
        (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 2)
      let m4 := isingExpectation G (Ising.betaC 4) 0
        (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 4)
      0 ≤ (3 * m2 ^ 2 - m4) / m2 ^ 2 ∧
      (3 * m2 ^ 2 - m4) / m2 ^ 2 ≤
        2 * C_tree / M R + Kb * C_near * ((2 * (L R : ℝ) + 1) ^ 2 / (2 * R + 1) ^ 2) := by
    filter_upwards [hdbl, hmult, hMpos] with R hR hmR hMR
    dsimp only
    let G := graphS 4 (boxFinset 4 (2 * R))
    set m2 := isingExpectation G (Ising.betaC 4) 0
      (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 2)
    set m4 := isingExpectation G (Ising.betaC 4) 0
      (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 4)
    set α := ∑ z ∈ boxFinset 4 (4 * R), freePhysTwoPoint 4 (Ising.betaC 4) z
    set βR := ∑ z ∈ boxFinset 4 R, corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z
    obtain ⟨hβR_pos, hm2_ge, hrow, hα_nn, hα_ir⟩ :=
      box4_critical_facts_fr hC0pos hball hβc_pos R
    set χ : {v // v ∈ boxFinset 4 (2 * R)} → ℝ := fun u =>
      ∑ x : {v // v ∈ boxFinset 4 (2 * R)},
        twoPt G (Ising.betaC 4) (unitEdgeCoupling G) x u
    have hχ0 : ∀ u, 0 ≤ χ u := fun u => Finset.sum_nonneg fun x _ =>
      twoPt_nonneg_of_ferro G hβc_pos.le (fun e _ => unitEdgeCoupling_nonneg G e) x u
    -- split bound
    have hsplit := block_spin_fourth_cumulant_le_adc_split G hβc_pos.le
      (fun e _ => unitEdgeCoupling_nonneg G e) (f := fun _ => (1 : ℝ))
      (fun _ => zero_le_one) hMR (Separated4 (fun a b => supDist a.1 b.1) (L R)) hmR
    simp only [one_mul, ← isingExpectation_eq_expectationObsJ_unitEdge] at hsplit
    have hnear := nearTreeSum_le_of_ball G hβc_pos.le (fun e _ => unitEdgeCoupling_nonneg G e)
      (fun a b => supDist a.1 b.1) (L R) (fun u a => hballpt (boxFinset 4 (2 * R)) (L R) a u)
    -- box-size and α bounds
    set N : ℝ := ((boxFinset 4 (2 * R)).card : ℝ)
    have hN : N ≤ 16 * (2 * R + 1 : ℝ) ^ 4 := by
      simp only [N]
      rw [boxFinset_card, Nat.cast_pow]; push_cast
      calc (2 * (2 * (R : ℝ)) + 1 : ℝ) ^ 4
          ≤ (2 * (2 * (R : ℝ) + 1 : ℝ)) ^ 4 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 4
        _ = 16 * ((2 * (R : ℝ) + 1 : ℝ) ^ 4) := by ring
    have hα_dbl : α ≤ C_dbl * βR := hR
    have hα2 : α ^ 2 ≤ C_dbl ^ 2 * βR ^ 2 := by
      calc α ^ 2 ≤ (C_dbl * βR) ^ 2 := pow_le_pow_left₀ hα_nn hα_dbl 2
        _ = C_dbl ^ 2 * βR ^ 2 := mul_pow _ _ _
    have hT : ∑ u, χ u ^ 4 ≤ C_tree * (((2 * R + 1 : ℝ) ^ 4) * βR) ^ 2 := by
      have hsum : ∑ u, χ u ^ 4 ≤ N * α ^ 4 := by
        calc ∑ u, χ u ^ 4 ≤ ∑ _u : {v // v ∈ boxFinset 4 (2 * R)}, α ^ 4 :=
              Finset.sum_le_sum fun u _ => pow_le_pow_left₀ (hχ0 u) (hrow u) 4
          _ = N * α ^ 4 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have hαK : α ^ 2 ≤ K1 ^ 2 * (2 * R + 1 : ℝ) ^ 4 := by
        calc α ^ 2 ≤ (K1 * (2 * R + 1 : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ hα_nn hα_ir 2
          _ = K1 ^ 2 * (2 * R + 1 : ℝ) ^ 4 := by ring
      have hα4 : α ^ 4 ≤ (C_dbl ^ 2 * βR ^ 2) * (K1 ^ 2 * (2 * R + 1 : ℝ) ^ 4) := by
        calc α ^ 4 = α ^ 2 * α ^ 2 := by ring
          _ ≤ _ := mul_le_mul hα2 hαK (sq_nonneg α) (by positivity)
      calc ∑ u, χ u ^ 4 ≤ N * α ^ 4 := hsum
        _ ≤ (16 * (2 * R + 1 : ℝ) ^ 4) *
              ((C_dbl ^ 2 * βR ^ 2) * (K1 ^ 2 * (2 * R + 1 : ℝ) ^ 4)) :=
            mul_le_mul hN hα4 (pow_nonneg hα_nn 4) (by positivity)
        _ = C_tree * (((2 * R + 1 : ℝ) ^ 4) * βR) ^ 2 := by simp only [C_tree]; ring
    have hNear : ∑ u, χ u ^ 3 ≤
        (C_near / 12) / (2 * R + 1 : ℝ) ^ 2 * (((2 * R + 1 : ℝ) ^ 4) * βR) ^ 2 := by
      have hsum : ∑ u, χ u ^ 3 ≤ N * α ^ 3 := by
        calc ∑ u, χ u ^ 3 ≤ ∑ _u : {v // v ∈ boxFinset 4 (2 * R)}, α ^ 3 :=
              Finset.sum_le_sum fun u _ => pow_le_pow_left₀ (hχ0 u) (hrow u) 3
          _ = N * α ^ 3 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have hα3 : α ^ 3 ≤ (C_dbl ^ 2 * βR ^ 2) * (K1 * (2 * R + 1 : ℝ) ^ 2) := by
        calc α ^ 3 = α ^ 2 * α := by ring
          _ ≤ _ := mul_le_mul hα2 hα_ir hα_nn (by positivity)
      have hRne : (2 * R + 1 : ℝ) ≠ 0 := by positivity
      calc ∑ u, χ u ^ 3 ≤ N * α ^ 3 := hsum
        _ ≤ (16 * (2 * R + 1 : ℝ) ^ 4) *
              ((C_dbl ^ 2 * βR ^ 2) * (K1 * (2 * R + 1 : ℝ) ^ 2)) :=
            mul_le_mul hN hα3 (pow_nonneg hα_nn 3) (by positivity)
        _ = (C_near / 12) / (2 * R + 1 : ℝ) ^ 2 * (((2 * R + 1 : ℝ) ^ 4) * βR) ^ 2 := by
            simp only [C_near]; field_simp; ring
    have hlow_pos : 0 < ((2 * R + 1 : ℝ) ^ 4) * βR := by positivity
    have hm2pos : 0 < m2 := lt_of_lt_of_le hlow_pos hm2_ge
    have hsq_ge : (((2 * R + 1 : ℝ) ^ 4) * βR) ^ 2 ≤ m2 ^ 2 :=
      pow_le_pow_left₀ hlow_pos.le hm2_ge 2
    refine ⟨div_nonneg hsplit.1 (sq_nonneg _), ?_⟩
    rw [div_le_iff₀ (pow_pos hm2pos 2)]
    have hsplit2 := hsplit.2
    have hnear' : (∑ x₁ : {v // v ∈ boxFinset 4 (2 * R)}, ∑ x₂ : {v // v ∈ boxFinset 4 (2 * R)},
        ∑ x₃ : {v // v ∈ boxFinset 4 (2 * R)}, ∑ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
          if Separated4 (fun a b : {v // v ∈ boxFinset 4 (2 * R)} => supDist a.1 b.1) (L R)
            x₁ x₂ x₃ x₄ then 0 else
          treeDiagram G (Ising.betaC 4) (unitEdgeCoupling G) x₁ x₂ x₃ x₄) ≤
        6 * (Kb * (2 * (L R : ℝ) + 1) ^ 2) *
          ((C_near / 12) / (2 * R + 1 : ℝ) ^ 2 * m2 ^ 2) := by
      refine hnear.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact hNear.trans (mul_le_mul_of_nonneg_left hsq_ge (by positivity))
    have hT' : ∑ u, χ u ^ 4 ≤ C_tree * m2 ^ 2 :=
      hT.trans (mul_le_mul_of_nonneg_left hsq_ge (by positivity))
    have hMinv : 0 ≤ 2 / M R := div_nonneg (by norm_num) hMR.le
    calc 3 * m2 ^ 2 - m4
        ≤ 2 / M R * ∑ u, χ u ^ 4 + 2 * (6 * (Kb * (2 * (L R : ℝ) + 1) ^ 2) *
            ((C_near / 12) / (2 * R + 1 : ℝ) ^ 2 * m2 ^ 2)) := by
          refine hsplit2.trans ?_
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hnear' (by norm_num))
      _ ≤ 2 / M R * (C_tree * m2 ^ 2) + 2 * (6 * (Kb * (2 * (L R : ℝ) + 1) ^ 2) *
            ((C_near / 12) / (2 * R + 1 : ℝ) ^ 2 * m2 ^ 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left hT' hMinv) le_rfl
      _ = (2 * C_tree / M R + Kb * C_near * ((2 * (L R : ℝ) + 1) ^ 2 / (2 * R + 1) ^ 2)) *
            m2 ^ 2 := by ring
  have hcum_zero : Tendsto
      (fun R : ℕ =>
        let G := graphS 4 (boxFinset 4 (2 * R))
        let m2 := isingExpectation G (Ising.betaC 4) 0
          (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 2)
        let m4 := isingExpectation G (Ising.betaC 4) 0
          (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 4)
        (3 * m2 ^ 2 - m4) / m2 ^ 2)
      atTop (nhds 0) := by
    have hup : Tendsto (fun R : ℕ =>
        2 * C_tree / M R + Kb * C_near * ((2 * (L R : ℝ) + 1) ^ 2 / (2 * R + 1) ^ 2))
        atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.div_atTop hM_atTop).add (hrate.const_mul (Kb * C_near))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hbound] with R hR
      exact hR.1
    · filter_upwards [hbound] with R hR
      exact hR.2
  exact ⟨hcum_zero, fun t =>
    newman_leeYang_gaussian_clt_of_cumulant_tendsto_zero
      (fun R => {v // v ∈ boxFinset 4 (2 * R)}) (fun R => graphS 4 (boxFinset 4 (2 * R)))
      (fun _ => Ising.betaC 4) (fun _ => hβc_pos.le) hm2_atTop hcum_zero t⟩

/-- **Disjoint-annulus form** of
`adc_4d_critical_box_gaussian_clt_of_separated_multiplicity_full_rate` (`L_R / R → 0`). -/
theorem adc_4d_critical_box_gaussian_clt_of_separated_annulus_multiplicity_full_rate
    {C_dbl : ℝ} (hCdbl : 0 < C_dbl)
    (hdbl : ∀ᶠ R : ℕ in atTop,
      ∑ z ∈ boxFinset 4 (4 * R), freePhysTwoPoint 4 (Ising.betaC 4) z ≤
        C_dbl * ∑ z ∈ boxFinset 4 R, corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z)
    (L : ℕ → ℕ) (hL : Tendsto (fun R : ℕ => (L R : ℝ) / R) atTop (nhds 0))
    (M : ℕ → ℝ) (hM_atTop : Tendsto M atTop atTop)
    (hmult : ∀ᶠ R : ℕ in atTop,
      let G := graphS 4 (boxFinset 4 (2 * R))
      ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
        Separated4 (fun a b => supDist a.1 b.1) (L R) x₁ x₂ x₃ x₄ →
        ∃ (K : ℕ) (A : Fin K → Finset {v // v ∈ boxFinset 4 (2 * R)}) (δ : Fin K → ℝ),
          (Set.univ : Set (Fin K)).PairwiseDisjoint A ∧
          M R ≤ ∑ j : Fin K, δ j ∧
          ∀ j : Fin K,
            δ j * fourCurrentClusterIntersectSum G (Ising.betaC 4) (unitEdgeCoupling G)
                (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ ≤
              fourCurrentAnnulusIntersectCardSum G (Ising.betaC 4) (unitEdgeCoupling G)
                (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ (A j) x₁ x₃) :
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
  have hβc_pos : 0 < Ising.betaC 4 := by
    rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le (by omega : 2 ≤ 4),
      isingFK_betaC_eq_tildeBetaCIsing (by omega : 2 ≤ 4)]
    exact tildeBetaCIsing_pos (by omega : 2 ≤ 4)
  refine adc_4d_critical_box_gaussian_clt_of_separated_multiplicity_full_rate hCdbl hdbl L hL M
    hM_atTop ?_
  filter_upwards [hmult] with R hR
  dsimp only at hR ⊢
  intro x₁ x₂ x₃ x₄ hsep
  obtain ⟨K, A, δ, hdisj, hMle, hscale⟩ := hR x₁ x₂ x₃ x₄ hsep
  exact multiplicity_of_disjoint_annuli (graphS 4 (boxFinset 4 (2 * R))) hβc_pos.le
    (fun e _ => unitEdgeCoupling_nonneg _ e) x₁ x₂ x₃ x₄ A δ hdisj hMle hscale

end Box4

end Triviality
end Ising
end StatMech
