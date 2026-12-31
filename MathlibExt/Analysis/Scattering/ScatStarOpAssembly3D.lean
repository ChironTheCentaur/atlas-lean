/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Operator-level absorption for the scattering tensor rigidity estimate (rung 4f-A)

This file assembles the coercivity estimate `(★op)` of the tensor rigidity line,

  `‖u‖²_{L2F} ≤ C · ‖A_F u‖²_{H¹_box}`,   `A_F = B_F* B_F + d^s_F ⟨D⟩⁻³ (d^s_F)*`,

from per-box inputs, by the absorption step of the local theorem of Stefanov–Uhlmann–Vasy.
For a box `j` of rung 4a's partition at scale `R`,

  `A_{F,j}(φ_j u) = φ_j A_F u − Comm_j u − Freeze^N_j u − Freeze^G_j u − OffDiag_j u`,

and the frozen operator of each box is coercive (`FrozenStarOp`, rung W-A(c)). Summing the squares
over boxes with bounded overlap and absorbing the small terms for `R ≥ R₀` and `x_j R ≤ 1/R₀`
gives the estimate.

The core works on real numbers per box: every input enters as one inequality between squared
norms, so the parts 4f-B (off-diagonal), 4f-C (conversions, density) and 4f-D (normal freezing)
discharge their hypotheses on their own branches and are joined by term application. The shapes
are fixed in `herglotz-d1/t3-scat-4f/INTERFACE_4F.md`.

## Main results

* `NormalFreeze`: the normal-part freezing error, the one named hypothesis left to 4f-D, of the
  exact shape `‖Freeze^N_j u‖ ≤ (C/R + C x_j R) ‖u‖_{L²(nbrs j)}`.
* `absorb_core`: the absorption step for an abstract smallness parameter `θ ≤ 1/2`.
* `absorbR0`: the explicit threshold `R₀ = 4 C_* (2 √M (C_c + C_n + C_g) + C_o) + 1`.
* `star_op_assembly`: `(★op)` with explicit constant `6 C_*² (1 + C_φ/R²)` for `R ≥ R₀` and
  `x_j R ≤ 1/R₀` on every box; `star_op_assembly_delta`: the same with `0 ≤ x_j ≤ δ₀ = 1/(R R₀)`.
* Controls: `absorb_fails_without_comm` and `absorb_fails_below_threshold` show the absorption
  cannot hold without the commutator bound, or for `R` below the threshold.

As far as we know no mathematical novelty is claimed; the method is that of P. Stefanov,
G. Uhlmann, A. Vasy (J. Anal. Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy
(Invent. Math. 205 (2016)).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.ScatStarOpAssembly3D

open Finset Real

/-! ## The named hypothesis -/

/-- **The normal-part freezing error** (rung 4d1a coefficient part + 4d1b′ curve shape + 4d0 +
the frame error of route (ii-a), owed to 4f-D). For every box `j`,
`‖Freeze^N_j u‖_{H¹_j} ≤ (C/R + C x_j R) ‖u‖_{L²(nbrs j)}`, written with squared neighbour norm
`N j = ‖u‖²_{L²(nbrs j)}`, box base points `x j`, and `n j = ‖Freeze^N_j u‖_{H¹_j}`. -/
def NormalFreeze {ι : Type*} (s : Finset ι) (C R : ℝ) (x N n : ι → ℝ) : Prop :=
  ∀ j ∈ s, n j ≤ (C / R + C * x j * R) * Real.sqrt (N j)

/-! ## Elementary inequalities -/

lemma sq_add3_le (p q r : ℝ) : (p + q + r) ^ 2 ≤ 3 * (p ^ 2 + q ^ 2 + r ^ 2) := by
  nlinarith [sq_nonneg (p - q), sq_nonneg (q - r), sq_nonneg (p - r)]

/-! ## The absorption core -/

/-- **Absorption core.** Per-box inputs in squared-norm form; `θ` is the smallness of the local
error terms (relative to `‖u‖²_{L²(nbrs j)}`) and `εo²` that of the summed off-diagonal term.
If `3 C_*² (M θ + εo²) ≤ 1/2`, then `U ≤ 6 C_*² (1 + C_φ/R²) A`. -/
theorem absorb_core {ι : Type*} (s : Finset ι)
    {U A M Cs Cφ R θ εo : ℝ} {Uj Nj fj aj ej oj : ι → ℝ}
    (hU0 : 0 ≤ U) (hθ : 0 ≤ θ)
    (hf0 : ∀ j ∈ s, 0 ≤ fj j)
    (hpou : U ≤ ∑ j ∈ s, Uj j)
    (hovl : ∑ j ∈ s, Nj j ≤ M * U)
    (hfroz : ∀ j ∈ s, Uj j ≤ Cs ^ 2 * fj j ^ 2)
    (hdec : ∀ j ∈ s, fj j ≤ aj j + ej j + oj j)
    (hloc : ∀ j ∈ s, ej j ^ 2 ≤ θ * Nj j)
    (hoff : ∑ j ∈ s, oj j ^ 2 ≤ εo ^ 2 * U)
    (hout : ∑ j ∈ s, aj j ^ 2 ≤ (1 + Cφ / R ^ 2) * A)
    (hsmall : 3 * Cs ^ 2 * (M * θ + εo ^ 2) ≤ 1 / 2) :
    U ≤ 6 * Cs ^ 2 * (1 + Cφ / R ^ 2) * A := by
  have hCs : 0 ≤ Cs ^ 2 := sq_nonneg _
  -- frozen + triangle, box by box
  have hbox : ∀ j ∈ s, Uj j ≤ 3 * Cs ^ 2 * (aj j ^ 2 + θ * Nj j + oj j ^ 2) := by
    intro j hj
    have h1 : fj j ^ 2 ≤ (aj j + ej j + oj j) ^ 2 :=
      pow_le_pow_left₀ (hf0 j hj) (hdec j hj) 2
    have h2 := sq_add3_le (aj j) (ej j) (oj j)
    have h3 := hloc j hj
    calc Uj j ≤ Cs ^ 2 * fj j ^ 2 := hfroz j hj
      _ ≤ Cs ^ 2 * (3 * (aj j ^ 2 + ej j ^ 2 + oj j ^ 2)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hCs
      _ ≤ 3 * Cs ^ 2 * (aj j ^ 2 + θ * Nj j + oj j ^ 2) := by nlinarith
  have hsum : U ≤ 3 * Cs ^ 2 *
      ((∑ j ∈ s, aj j ^ 2) + θ * (∑ j ∈ s, Nj j) + ∑ j ∈ s, oj j ^ 2) := by
    calc U ≤ ∑ j ∈ s, Uj j := hpou
      _ ≤ ∑ j ∈ s, 3 * Cs ^ 2 * (aj j ^ 2 + θ * Nj j + oj j ^ 2) := sum_le_sum hbox
      _ = _ := by
          rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum]
  have hθN : θ * (∑ j ∈ s, Nj j) ≤ θ * (M * U) := mul_le_mul_of_nonneg_left hovl hθ
  have hA : 3 * Cs ^ 2 * (∑ j ∈ s, aj j ^ 2) ≤ 3 * Cs ^ 2 * ((1 + Cφ / R ^ 2) * A) :=
    mul_le_mul_of_nonneg_left hout (by positivity)
  have hrest : 3 * Cs ^ 2 * (θ * (∑ j ∈ s, Nj j) + ∑ j ∈ s, oj j ^ 2) ≤
      (3 * Cs ^ 2 * (M * θ + εo ^ 2)) * U := by
    have : θ * (∑ j ∈ s, Nj j) + ∑ j ∈ s, oj j ^ 2 ≤ (M * θ + εo ^ 2) * U := by
      nlinarith [hθN, hoff]
    calc 3 * Cs ^ 2 * (θ * (∑ j ∈ s, Nj j) + ∑ j ∈ s, oj j ^ 2)
        ≤ 3 * Cs ^ 2 * ((M * θ + εo ^ 2) * U) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hhalf : (3 * Cs ^ 2 * (M * θ + εo ^ 2)) * U ≤ 1 / 2 * U :=
    mul_le_mul_of_nonneg_right hsmall hU0
  nlinarith [hsum, hA, hrest, hhalf]

/-! ## The explicit threshold -/

/-- The scale threshold `R₀ = 4 C_* (2 √M (C_c + C_n + C_g) + C_o) + 1`. -/
def absorbR0 (Cs M Cc Cn Cg Co : ℝ) : ℝ :=
  4 * Cs * (2 * Real.sqrt M * (Cc + Cn + Cg) + Co) + 1

lemma absorbR0_pos {Cs M Cc Cn Cg Co : ℝ} (hCs : 0 ≤ Cs) (hK : 0 ≤ Cc + Cn + Cg)
    (hCo : 0 ≤ Co) : 0 < absorbR0 Cs M Cc Cn Cg Co := by
  unfold absorbR0; have := Real.sqrt_nonneg M; positivity

/-- The smallness condition of `absorb_core` holds at the explicit threshold. -/
lemma small_of_R0 {Cs M K Co R₀ : ℝ} (hCs : 0 ≤ Cs) (hM : 0 ≤ M) (hK : 0 ≤ K) (hCo : 0 ≤ Co)
    (hR₀ : 4 * Cs * (2 * Real.sqrt M * K + Co) ≤ R₀) (hR₀0 : 0 < R₀) :
    3 * Cs ^ 2 * (M * (2 * K / R₀) ^ 2 + (Co / R₀) ^ 2) ≤ 1 / 2 := by
  have hsM : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM
  have hs0 := Real.sqrt_nonneg M
  have hL : 0 ≤ 4 * Cs * (2 * Real.sqrt M * K + Co) := by positivity
  have hsq : (4 * Cs * (2 * Real.sqrt M * K + Co)) ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ hL hR₀ 2
  have hP : 16 * Cs ^ 2 * (4 * M * K ^ 2 + Co ^ 2) ≤ (4 * Cs * (2 * Real.sqrt M * K + Co)) ^ 2 := by
    have : (4 * Cs * (2 * Real.sqrt M * K + Co)) ^ 2 =
        16 * Cs ^ 2 * (4 * Real.sqrt M ^ 2 * K ^ 2 + 4 * Real.sqrt M * K * Co + Co ^ 2) := by ring
    rw [this, hsM]
    have : 0 ≤ 16 * Cs ^ 2 * (4 * Real.sqrt M * K * Co) := by positivity
    nlinarith
  have hR2 : 0 < R₀ ^ 2 := by positivity
  have heq : 3 * Cs ^ 2 * (M * (2 * K / R₀) ^ 2 + (Co / R₀) ^ 2) =
      3 * Cs ^ 2 * (4 * M * K ^ 2 + Co ^ 2) / R₀ ^ 2 := by
    field_simp; ring
  rw [heq, div_le_iff₀ hR2]
  have : 0 ≤ Cs ^ 2 * (4 * M * K ^ 2 + Co ^ 2) := by positivity
  nlinarith

/-- **`(★op)` assembled** from per-box inputs. Boxes `j ∈ s` (those meeting `tsupport u`), scale
`R`, base points `x j ≥ 0`. Hypotheses, in the shapes of `INTERFACE_4F.md`:
* `hpou`, `hovl`: partition of unity and bounded overlap (4f-C, measure conversion);
* `hfroz`: the frozen coercivity `‖φ_j u‖² ≤ C_*² ‖A_{F,j}(φ_j u)‖²` (`FrozenStarOp`, via 4f-C);
* `hdec`: the triangle inequality on `A_{F,j}(φ_j u) = φ_j A_F u − Comm_j − Freeze^N_j −
  Freeze^G_j − OffDiag_j`;
* `hcomm`, `hgauge`: near parts of the commutator (4b′) and of the gauge freezing (4e-op), 4f-B;
* `hnormal`: the named `NormalFreeze` (4f-D);
* `hoff`: the summed off-diagonal remainder `Σ ‖OffDiag_j u‖² ≤ C_o² ‖u‖²/R²` (4f-B);
* `hout`: the outer `H¹` IMS bound `Σ ‖φ_j A_F u‖² ≤ (1 + C_φ/R²) ‖A_F u‖²` (4f-C).
Then for `R ≥ R₀` and `x_j R ≤ 1/R₀`, `‖u‖² ≤ 6 C_*² (1 + C_φ/R²) ‖A_F u‖²`. -/
theorem star_op_assembly {ι : Type*} (s : Finset ι)
    {U A M Cs Cφ R Cc Cn Cg Co : ℝ} {x Uj Nj fj aj cj nj gj oj : ι → ℝ}
    (hU0 : 0 ≤ U) (hM : 0 ≤ M) (hCs : 0 ≤ Cs) (hCc : 0 ≤ Cc) (hCn : 0 ≤ Cn) (hCg : 0 ≤ Cg)
    (hCo : 0 ≤ Co)
    (hN0 : ∀ j ∈ s, 0 ≤ Nj j) (hf0 : ∀ j ∈ s, 0 ≤ fj j) (hc0 : ∀ j ∈ s, 0 ≤ cj j)
    (hn0 : ∀ j ∈ s, 0 ≤ nj j) (hg0 : ∀ j ∈ s, 0 ≤ gj j) (hx0 : ∀ j ∈ s, 0 ≤ x j)
    (hpou : U ≤ ∑ j ∈ s, Uj j)
    (hovl : ∑ j ∈ s, Nj j ≤ M * U)
    (hfroz : ∀ j ∈ s, Uj j ≤ Cs ^ 2 * fj j ^ 2)
    (hdec : ∀ j ∈ s, fj j ≤ aj j + cj j + nj j + gj j + oj j)
    (hcomm : ∀ j ∈ s, cj j ≤ Cc / R * Real.sqrt (Nj j))
    (hnormal : NormalFreeze s Cn R x Nj nj)
    (hgauge : ∀ j ∈ s, gj j ≤ (Cg / R + Cg * x j * R) * Real.sqrt (Nj j))
    (hoff : ∑ j ∈ s, oj j ^ 2 ≤ Co ^ 2 * U / R ^ 2)
    (hout : ∑ j ∈ s, aj j ^ 2 ≤ (1 + Cφ / R ^ 2) * A)
    (hR : absorbR0 Cs M Cc Cn Cg Co ≤ R)
    (hxR : ∀ j ∈ s, x j * R ≤ 1 / absorbR0 Cs M Cc Cn Cg Co) :
    U ≤ 6 * Cs ^ 2 * (1 + Cφ / R ^ 2) * A := by
  set R₀ := absorbR0 Cs M Cc Cn Cg Co with hR₀def
  set K := Cc + Cn + Cg with hKdef
  have hK : 0 ≤ K := by positivity
  have hR₀ : 0 < R₀ := absorbR0_pos hCs hK hCo
  have hRpos : 0 < R := hR₀.trans_le hR
  have hinvR : 1 / R ≤ 1 / R₀ := one_div_le_one_div_of_le hR₀ hR
  refine absorb_core s (θ := (2 * K / R₀) ^ 2) (εo := Co / R₀) (ej := fun j => cj j + nj j + gj j)
    hU0 (sq_nonneg _) hf0 hpou hovl hfroz
    (fun j hj => by have := hdec j hj; linarith) (fun j hj => ?_) ?_ hout ?_
  · -- the local terms
    have hs := Real.sqrt_nonneg (Nj j)
    have hxj : 0 ≤ x j * R := mul_nonneg (hx0 j hj) hRpos.le
    have hc := hcomm j hj
    have hn := hnormal j hj
    have hg := hgauge j hj
    have hfac : 1 / R + x j * R ≤ 2 / R₀ := by
      have := hxR j hj; have e : (2 : ℝ) / R₀ = 1 / R₀ + 1 / R₀ := by ring
      rw [e]; linarith
    have hsum : cj j + nj j + gj j ≤ K * (1 / R + x j * R) * Real.sqrt (Nj j) := by
      have e1 : Cc / R = Cc * (1 / R) := by ring
      have e2 : Cn / R + Cn * x j * R = Cn * (1 / R + x j * R) := by ring
      have e3 : Cg / R + Cg * x j * R = Cg * (1 / R + x j * R) := by ring
      rw [e2] at hn; rw [e3] at hg; rw [e1] at hc
      have hc' : Cc * (1 / R) * Real.sqrt (Nj j) ≤ Cc * (1 / R + x j * R) * Real.sqrt (Nj j) := by
        apply mul_le_mul_of_nonneg_right _ hs
        exact mul_le_mul_of_nonneg_left (by linarith) hCc
      rw [hKdef]; nlinarith
    have hle : cj j + nj j + gj j ≤ 2 * K / R₀ * Real.sqrt (Nj j) := by
      refine hsum.trans ?_
      have : K * (1 / R + x j * R) ≤ 2 * K / R₀ := by
        calc K * (1 / R + x j * R) ≤ K * (2 / R₀) := mul_le_mul_of_nonneg_left hfac hK
          _ = 2 * K / R₀ := by ring
      exact mul_le_mul_of_nonneg_right this hs
    have h0 : 0 ≤ cj j + nj j + gj j := by
      linarith [hc0 j hj, hn0 j hj, hg0 j hj]
    calc (cj j + nj j + gj j) ^ 2 ≤ (2 * K / R₀ * Real.sqrt (Nj j)) ^ 2 :=
          pow_le_pow_left₀ h0 hle 2
      _ = (2 * K / R₀) ^ 2 * Nj j := by rw [mul_pow, Real.sq_sqrt (hN0 j hj)]
  · -- the off-diagonal term
    refine hoff.trans ?_
    have : Co ^ 2 / R ^ 2 ≤ Co ^ 2 / R₀ ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ hR₀.le hR 2)
    calc Co ^ 2 * U / R ^ 2 = Co ^ 2 / R ^ 2 * U := by ring
      _ ≤ Co ^ 2 / R₀ ^ 2 * U := mul_le_mul_of_nonneg_right this hU0
      _ = (Co / R₀) ^ 2 * U := by rw [div_pow]
  · exact small_of_R0 hCs hM hK hCo (by rw [hR₀def, absorbR0]; linarith) hR₀

/-- `(★op)` with the collar condition `0 ≤ x_j ≤ δ₀ = 1/(R R₀)` in place of `x_j R ≤ 1/R₀`. -/
theorem star_op_assembly_delta {ι : Type*} (s : Finset ι)
    {U A M Cs Cφ R Cc Cn Cg Co : ℝ} {x Uj Nj fj aj cj nj gj oj : ι → ℝ}
    (hU0 : 0 ≤ U) (hM : 0 ≤ M) (hCs : 0 ≤ Cs) (hCc : 0 ≤ Cc) (hCn : 0 ≤ Cn) (hCg : 0 ≤ Cg)
    (hCo : 0 ≤ Co)
    (hN0 : ∀ j ∈ s, 0 ≤ Nj j) (hf0 : ∀ j ∈ s, 0 ≤ fj j) (hc0 : ∀ j ∈ s, 0 ≤ cj j)
    (hn0 : ∀ j ∈ s, 0 ≤ nj j) (hg0 : ∀ j ∈ s, 0 ≤ gj j) (hx0 : ∀ j ∈ s, 0 ≤ x j)
    (hpou : U ≤ ∑ j ∈ s, Uj j)
    (hovl : ∑ j ∈ s, Nj j ≤ M * U)
    (hfroz : ∀ j ∈ s, Uj j ≤ Cs ^ 2 * fj j ^ 2)
    (hdec : ∀ j ∈ s, fj j ≤ aj j + cj j + nj j + gj j + oj j)
    (hcomm : ∀ j ∈ s, cj j ≤ Cc / R * Real.sqrt (Nj j))
    (hnormal : NormalFreeze s Cn R x Nj nj)
    (hgauge : ∀ j ∈ s, gj j ≤ (Cg / R + Cg * x j * R) * Real.sqrt (Nj j))
    (hoff : ∑ j ∈ s, oj j ^ 2 ≤ Co ^ 2 * U / R ^ 2)
    (hout : ∑ j ∈ s, aj j ^ 2 ≤ (1 + Cφ / R ^ 2) * A)
    (hR : absorbR0 Cs M Cc Cn Cg Co ≤ R)
    (hδ : ∀ j ∈ s, x j ≤ 1 / (R * absorbR0 Cs M Cc Cn Cg Co)) :
    U ≤ 6 * Cs ^ 2 * (1 + Cφ / R ^ 2) * A := by
  have hR₀ : 0 < absorbR0 Cs M Cc Cn Cg Co := absorbR0_pos hCs (by positivity) hCo
  have hRpos : 0 < R := hR₀.trans_le hR
  refine star_op_assembly s hU0 hM hCs hCc hCn hCg hCo hN0 hf0 hc0 hn0 hg0 hx0 hpou hovl hfroz
    hdec hcomm hnormal hgauge hoff hout hR (fun j hj => ?_)
  have := mul_le_mul_of_nonneg_right (hδ j hj) hRpos.le
  calc x j * R ≤ 1 / (R * absorbR0 Cs M Cc Cn Cg Co) * R := this
    _ = 1 / absorbR0 Cs M Cc Cn Cg Co := by field_simp

/-! ## Controls: the absorption needs its smallness -/

/-- **Control (commutator).** Without a bound on the commutator term, the assembly fails: one box,
`C_* = 1`, every other term zero, and a commutator of size `‖u‖` give `‖u‖² = 1` while
`‖A_F u‖ = 0`. -/
theorem absorb_fails_without_comm :
    ¬ ∀ (U A Uj fj aj cj : ℝ), 0 ≤ U → 0 ≤ fj → U ≤ Uj → Uj ≤ 1 ^ 2 * fj ^ 2 →
      fj ≤ aj + cj → aj ^ 2 ≤ A → U ≤ 6 * 1 ^ 2 * A := by
  intro h
  have := h 1 0 1 1 0 1 zero_le_one zero_le_one le_rfl (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- **Control (threshold).** The commutator bound `‖Comm_j u‖ ≤ (C_c/R)‖u‖` alone, for `R` below
the threshold (here `C_c = R = 1`), does not give the estimate: the same one-box configuration
satisfies it with equality. -/
theorem absorb_fails_below_threshold :
    ∃ (U A Uj fj aj cj Cc R N : ℝ), 0 ≤ U ∧ U ≤ Uj ∧ Uj ≤ 1 ^ 2 * fj ^ 2 ∧ fj ≤ aj + cj ∧
      cj ≤ Cc / R * Real.sqrt N ∧ N ≤ 1 * U ∧ aj ^ 2 ≤ A ∧
      R < absorbR0 1 1 Cc 0 0 0 ∧ ¬ U ≤ 6 * 1 ^ 2 * A := by
  refine ⟨1, 0, 1, 1, 0, 1, 1, 1, 1, zero_le_one, le_rfl, by norm_num, by norm_num,
    by simp, by norm_num, by norm_num, ?_, by norm_num⟩
  unfold absorbR0; norm_num

end MathlibExt.Analysis.Scattering.ScatStarOpAssembly3D
