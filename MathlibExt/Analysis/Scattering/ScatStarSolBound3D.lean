/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatStarOpAssembly3D
public import MathlibExt.Analysis.Scattering.ScatStarSolBoxNorms3D
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# The solenoidal bound (★sol′) from its native per-box inputs (rung 4f-D wrapper)

Rung 4f-A's `absorb_core_sol` proves the absorption step of the solenoidal estimate of
Stefanov–Uhlmann–Vasy for abstract smallness parameters `θ, θ_d, ε_o`. This file derives those
parameters from the inputs in the shapes their rungs prove them (INTERFACE_4F.md ruling 6.4):

* the commutator `‖[φ_j, N] u‖ ≤ (C_c/R) ‖u‖_{nbrs j}` (4b′);
* `NormalFreeze` (4f-D near part, named until 4d0/E_frame land);
* the single-box tail `‖(1 − χ̃_j) N_{p_j}(φ_j u)‖ ≤ (C_t/R) ‖φ_j u‖` (#1708; only `≤ C_t/R` of
  its `e^{−cτR}` is used);
* the far part `Σ_j ‖far_j‖² ≤ C_o² ‖u‖²/R²` (4f-B2, `far_h1_sum`, named until 4d0 lands);
* H-div `h_j ≤ ‖φ_j δ_F u‖_{(H¹_{F,j})*} + b⁰_j + b¹_j` with `HZero` (zeroth order) and `HFirst`
  (first order) from the Hodge rung, named until it lands;
* the overlap `Σ_j ‖u‖²_{nbrs j} ≤ M ‖u‖²` (`M = N(τ) Λ Λ′`).

The threshold is explicit, `R₀′ = C_*(5 √M (K + K_d) + 3 C_o) + 1` with `K = C_c + C_n + C_t` and
`K_d = G + C_z + C₁ + C₁ τ`, and the collar condition is `0 ≤ x_j ≤ 1/(R R₀′)`.

## Main results

* `absorb_sol_assembly`: the Finset (finitely many boxes) wrapper of `absorb_core_sol`,
  `‖u‖² ≤ 6 C_*² (K_out ‖N u‖²_{H¹_box} + ‖δ_F u‖²_{H⁻¹_box})`.
* `absorb_core_sol_tsum`: the same absorption over an arbitrary (infinite) cover, with
  `ℝ≥0∞`-valued sums.
* `starSolBoundOn_of_boxes`: the operator statement `StarSolBoundOn` (BRIEF_5D's `StarSolBound`,
  ruling 6.1 norms) with `C = √6 C_*`, from the native per-box inputs `SolBoxInputs`.
* Controls: `sol_small_fails_below_threshold`, `sol_assembly_fails_below_threshold` (a one-box cover
  with `R < R₀′` meets every other hypothesis and the conclusion fails).

As far as we know no mathematical novelty is claimed; the method is that of P. Stefanov,
G. Uhlmann, A. Vasy (J. Anal. Math. 136 (2018), arXiv:1410.5145).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.ScatStarSolBound3D

open Finset Real
open MathlibExt.Analysis.Scattering.ScatStarOpAssembly3D
open MathlibExt.Analysis.Scattering.ScatStarSolBoxNorms3D
open scoped ENNReal

/-! ## Named hypotheses (exact shapes of the rungs that will discharge them) -/

/-- **H-zero, per box** (Hodge rung, ruling 6.2 / BRIEF_HODGE): the zeroth-order part `b⁰_j` of
`δ_j(φ_j u)` (the terms `∇φ_j ⌟ u` and `ι(∇ log ρ)(φ_j u)`, via `‖c w‖_{(H¹_F)*} ≤ ‖c‖∞ ‖w‖ / F`)
is `≤ (G/(R F)) ‖u‖_{nbrs j} + (C_z x_j / F) ‖φ_j u‖`. -/
def HZero {ι : Type*} (G Cz R F : ℝ) (x Nj Uj b0 : ι → ℝ) : Prop :=
  ∀ j, b0 j ≤ G / (R * F) * Real.sqrt (Nj j) + Cz * x j / F * Real.sqrt (Uj j)

/-- **H-first, per box** (Hodge rung, BRIEF_HODGE 19:05Z): the first-order part
`‖(δ_j − δ_true^{Leb})(φ_j u)‖_{(H¹_{F,j})*} ≤ (C₁/R + C₁ τ x_j R) ‖φ_j u‖`. -/
def HFirst {ι : Type*} (C1 τ R : ℝ) (x Uj b1 : ι → ℝ) : Prop :=
  ∀ j, b1 j ≤ (C1 / R + C1 * τ * x j * R) * Real.sqrt (Uj j)

/-- `NormalFreeze` for every box of an arbitrary cover (the shape of `NormalFreeze` on every
finite sub-cover, `normalFreezeAll_iff`). -/
def NormalFreezeAll {ι : Type*} (C R : ℝ) (x N n : ι → ℝ) : Prop :=
  ∀ j, n j ≤ (C / R + C * x j * R) * Real.sqrt (N j)

lemma normalFreezeAll_iff {ι : Type*} (C R : ℝ) (x N n : ι → ℝ) :
    NormalFreezeAll C R x N n ↔ ∀ s : Finset ι, NormalFreeze s C R x N n :=
  ⟨fun h _ j _ => h j, fun h j => h {j} j (Finset.mem_singleton_self j)⟩

/-! ## The threshold and the smallness -/

/-- The threshold `R₀′ = C_*(5 √M (K + K_d) + 3 C_o) + 1`. -/
def solR0 (Cs M K Kd Co : ℝ) : ℝ := Cs * (5 * Real.sqrt M * (K + Kd) + 3 * Co) + 1

lemma one_le_solR0 {Cs M K Kd Co : ℝ} (hCs : 0 ≤ Cs) (hK : 0 ≤ K) (hKd : 0 ≤ Kd) (hCo : 0 ≤ Co) :
    1 ≤ solR0 Cs M K Kd Co := by
  unfold solR0
  have : 0 ≤ Cs * (5 * Real.sqrt M * (K + Kd) + 3 * Co) := by positivity
  linarith

/-- The smallness `hsmall` of `absorb_core_sol` at `θ = (2K/R₀)²`, `θ_d = (K_d/R₀)²`,
`ε_o = C_o/R₀`, for `R₀ ≥ C_*(5 √M (K + K_d) + 3 C_o)`. -/
lemma sol_small {Cs M K Kd Co R₀ : ℝ} (hCs : 0 ≤ Cs) (hM : 0 ≤ M) (hK : 0 ≤ K) (hKd : 0 ≤ Kd)
    (hCo : 0 ≤ Co) (hR₀ : Cs * (5 * Real.sqrt M * (K + Kd) + 3 * Co) ≤ R₀) (hR₀0 : 0 < R₀) :
    Cs ^ 2 * ((3 * (2 * K / R₀) ^ 2 + 2 * (Kd / R₀) ^ 2) * M + 3 * (Co / R₀) ^ 2) ≤ 1 / 2 := by
  set a := Real.sqrt M with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg M
  have hMa : M = a ^ 2 := (Real.sq_sqrt hM).symm
  set P := Cs * (5 * a * (K + Kd) + 3 * Co) with hP
  have hP0 : 0 ≤ P := by positivity
  have hP2 : P ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ hP0 hR₀ 2
  have hrest : 0 ≤ Cs ^ 2 * ((K ^ 2 + 50 * K * Kd + 21 * Kd ^ 2) * a ^ 2 +
      30 * a * (K + Kd) * Co + 3 * Co ^ 2) := by positivity
  have e : P ^ 2 = 2 * (Cs ^ 2 * ((12 * K ^ 2 + 2 * Kd ^ 2) * a ^ 2 + 3 * Co ^ 2)) +
      Cs ^ 2 * ((K ^ 2 + 50 * K * Kd + 21 * Kd ^ 2) * a ^ 2 +
      30 * a * (K + Kd) * Co + 3 * Co ^ 2) := by rw [hP]; ring
  have hL : Cs ^ 2 * ((3 * (2 * K / R₀) ^ 2 + 2 * (Kd / R₀) ^ 2) * M + 3 * (Co / R₀) ^ 2) =
      Cs ^ 2 * ((12 * K ^ 2 + 2 * Kd ^ 2) * a ^ 2 + 3 * Co ^ 2) / R₀ ^ 2 := by
    rw [hMa]; field_simp; ring
  rw [hL, div_le_iff₀ (by positivity)]
  nlinarith [hP2, hrest, e]

/-! ## Per-box: the native local terms are small -/

lemma sq_le_of_le_mul_sqrt {e k N : ℝ} (he : 0 ≤ e) (_hk : 0 ≤ k) (hN : 0 ≤ N)
    (h : e ≤ k * Real.sqrt N) : e ^ 2 ≤ k ^ 2 * N := by
  have := pow_le_pow_left₀ he h 2
  rwa [mul_pow, Real.sq_sqrt hN] at this

/-- The commutator, `NormalFreeze` and the tail are `≤ (2K/R₀) ‖u‖_{nbrs j}` with
`K = C_c + C_n + C_t`, and the two H-div remainders are `≤ (K_d/R₀) ‖u‖_{nbrs j}` with
`K_d = G + C_z + C₁ + C₁ τ`. -/
lemma native_local {R₀ R F x Nj Uj Cc Cn Ct G Cz C1 τ c n t b0 b1 : ℝ}
    (hR₀ : 1 ≤ R₀) (hR : R₀ ≤ R) (hF : 1 ≤ F) (hx0 : 0 ≤ x) (hxR : x * R ≤ 1 / R₀)
    (hCc : 0 ≤ Cc) (hCn : 0 ≤ Cn) (hCt : 0 ≤ Ct) (hG : 0 ≤ G) (hCz : 0 ≤ Cz) (hC1 : 0 ≤ C1)
    (hτ : 0 ≤ τ) (_hU0 : 0 ≤ Uj) (hUN : Uj ≤ Nj)
    (hc : c ≤ Cc / R * Real.sqrt Nj) (hn : n ≤ (Cn / R + Cn * x * R) * Real.sqrt Nj)
    (ht : t ≤ Ct / R * Real.sqrt Uj)
    (hb0 : b0 ≤ G / (R * F) * Real.sqrt Nj + Cz * x / F * Real.sqrt Uj)
    (hb1 : b1 ≤ (C1 / R + C1 * τ * x * R) * Real.sqrt Uj) :
    c + n + t ≤ 2 * (Cc + Cn + Ct) / R₀ * Real.sqrt Nj ∧
      b0 + b1 ≤ (G + Cz + C1 + C1 * τ) / R₀ * Real.sqrt Nj := by
  have hR₀0 : 0 < R₀ := by linarith
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  set s := Real.sqrt Nj
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsU : Real.sqrt Uj ≤ s := Real.sqrt_le_sqrt hUN
  have hsU0 : 0 ≤ Real.sqrt Uj := Real.sqrt_nonneg _
  have dR : ∀ {a : ℝ}, 0 ≤ a → a / R ≤ a / R₀ := fun ha => div_le_div_of_nonneg_left ha hR₀0 hR
  have hxR' : ∀ {a : ℝ}, 0 ≤ a → a * x * R ≤ a / R₀ := by
    intro a ha
    have := mul_le_mul_of_nonneg_left hxR ha
    calc a * x * R = a * (x * R) := by ring
      _ ≤ a * (1 / R₀) := this
      _ = a / R₀ := by ring
  have hxF : ∀ {a : ℝ}, 0 ≤ a → a * x / F ≤ a / R₀ := by
    intro a ha
    calc a * x / F ≤ a * x := div_le_self (by positivity) hF
      _ ≤ a * x * R := le_mul_of_one_le_right (by positivity) hR1
      _ ≤ a / R₀ := hxR' ha
  have hGF : G / (R * F) ≤ G / R₀ :=
    div_le_div_of_nonneg_left hG hR₀0 (by nlinarith)
  constructor
  · have h1 : c ≤ Cc / R₀ * s := hc.trans (mul_le_mul_of_nonneg_right (dR hCc) hs0)
    have h2 : n ≤ (Cn / R₀ + Cn / R₀) * s :=
      hn.trans (mul_le_mul_of_nonneg_right (add_le_add (dR hCn) (hxR' hCn)) hs0)
    have h3 : t ≤ Ct / R₀ * s :=
      ht.trans ((mul_le_mul_of_nonneg_right (dR hCt) hsU0).trans
        (mul_le_mul_of_nonneg_left hsU (by positivity)))
    have e : 2 * (Cc + Cn + Ct) / R₀ * s =
        Cc / R₀ * s + (Cn / R₀ + Cn / R₀) * s + Ct / R₀ * s + (Cc + Ct) / R₀ * s := by ring
    have : 0 ≤ (Cc + Ct) / R₀ * s := by positivity
    linarith
  · have h1 : b0 ≤ G / R₀ * s + Cz / R₀ * s :=
      hb0.trans (add_le_add (mul_le_mul_of_nonneg_right hGF hs0)
        ((mul_le_mul_of_nonneg_right (hxF hCz) hsU0).trans
          (mul_le_mul_of_nonneg_left hsU (by positivity))))
    have hτ1 : C1 * τ * x * R ≤ C1 * τ / R₀ := hxR' (mul_nonneg hC1 hτ)
    have h2 : b1 ≤ (C1 / R₀ + C1 * τ / R₀) * s :=
      hb1.trans ((mul_le_mul_of_nonneg_right (add_le_add (dR hC1) hτ1) hsU0).trans
        (mul_le_mul_of_nonneg_left hsU (by positivity)))
    have e : (G + Cz + C1 + C1 * τ) / R₀ * s =
        G / R₀ * s + Cz / R₀ * s + (C1 / R₀ + C1 * τ / R₀) * s := by ring
    linarith

/-! ## The Finset wrapper -/

/-- **`absorb_sol_assembly`** (the sol twin of `star_op_assembly_delta`): (★sol′) on a finite cover
`s` from the native inputs, with the explicit threshold `R ≥ R₀′ = solR0` and the collar condition
`0 ≤ x_j ≤ 1/(R R₀′)`. Conclusion `U ≤ 6 C_*² (K_out A + D)`, `A = ‖N u‖²_{H¹_box}`,
`D = ‖δ_F u‖²_{H⁻¹_box}`. -/
theorem absorb_sol_assembly {ι : Type*} (s : Finset ι)
    {U A D M Cs Kout R F Cc Cn Ct Co G Cz C1 τ : ℝ}
    {x Uj Nj fj hj aj cj nj tj oj dj b0 b1 : ι → ℝ}
    (hU0 : 0 ≤ U) (hM : 0 ≤ M) (hCs : 0 ≤ Cs) (hF : 1 ≤ F)
    (hCc : 0 ≤ Cc) (hCn : 0 ≤ Cn) (hCt : 0 ≤ Ct) (hCo : 0 ≤ Co)
    (hG : 0 ≤ G) (hCz : 0 ≤ Cz) (hC1 : 0 ≤ C1) (hτ : 0 ≤ τ)
    (hUj0 : ∀ j ∈ s, 0 ≤ Uj j) (hUN : ∀ j ∈ s, Uj j ≤ Nj j)
    (hf0 : ∀ j ∈ s, 0 ≤ fj j) (hh0 : ∀ j ∈ s, 0 ≤ hj j)
    (hc0 : ∀ j ∈ s, 0 ≤ cj j) (hn0 : ∀ j ∈ s, 0 ≤ nj j) (ht0 : ∀ j ∈ s, 0 ≤ tj j)
    (hb00 : ∀ j ∈ s, 0 ≤ b0 j) (hb10 : ∀ j ∈ s, 0 ≤ b1 j)
    (hpou : U ≤ ∑ j ∈ s, Uj j)
    (hovl : ∑ j ∈ s, Nj j ≤ M * U)
    (hfroz : ∀ j ∈ s, Uj j ≤ Cs ^ 2 * (fj j ^ 2 + hj j ^ 2))
    (hdec : ∀ j ∈ s, fj j ≤ aj j + cj j + nj j + tj j + oj j)
    (hcomm : ∀ j ∈ s, cj j ≤ Cc / R * Real.sqrt (Nj j))
    (hnormal : NormalFreeze s Cn R x Nj nj)
    (htail : ∀ j ∈ s, tj j ≤ Ct / R * Real.sqrt (Uj j))
    (hoff : ∑ j ∈ s, oj j ^ 2 ≤ Co ^ 2 * U / R ^ 2)
    (hout : ∑ j ∈ s, aj j ^ 2 ≤ Kout * A)
    (hdiv : ∀ j ∈ s, hj j ≤ dj j + b0 j + b1 j)
    (hzero : ∀ j ∈ s, b0 j ≤ G / (R * F) * Real.sqrt (Nj j) + Cz * x j / F * Real.sqrt (Uj j))
    (hfirst : ∀ j ∈ s, b1 j ≤ (C1 / R + C1 * τ * x j * R) * Real.sqrt (Uj j))
    (hD : ∑ j ∈ s, dj j ^ 2 ≤ D)
    (hR : solR0 Cs M (Cc + Cn + Ct) (G + Cz + C1 + C1 * τ) Co ≤ R)
    (hx0 : ∀ j ∈ s, 0 ≤ x j)
    (hδ : ∀ j ∈ s, x j ≤ 1 / (R * solR0 Cs M (Cc + Cn + Ct) (G + Cz + C1 + C1 * τ) Co)) :
    U ≤ 6 * Cs ^ 2 * (Kout * A + D) := by
  set K := Cc + Cn + Ct
  set Kd := G + Cz + C1 + C1 * τ
  set R₀ := solR0 Cs M K Kd Co with hR₀def
  have hK : 0 ≤ K := by positivity
  have hKd : 0 ≤ Kd := by positivity
  have hR₀1 : 1 ≤ R₀ := one_le_solR0 hCs hK hKd hCo
  have hR₀0 : 0 < R₀ := by linarith
  have hRpos : 0 < R := by linarith
  have hxR : ∀ j ∈ s, x j * R ≤ 1 / R₀ := by
    intro j hj
    have h := hδ j hj
    rw [le_div_iff₀ (by positivity)] at h
    rw [le_div_iff₀ hR₀0]
    have e : x j * R * R₀ = x j * (R * R₀) := by ring
    linarith
  have hloc := fun j hj => native_local hR₀1 hR hF (hx0 j hj) (hxR j hj) hCc hCn hCt hG hCz hC1 hτ
    (hUj0 j hj) (hUN j hj) (hcomm j hj) (hnormal j hj) (htail j hj) (hzero j hj) (hfirst j hj)
  have hN0 : ∀ j ∈ s, 0 ≤ Nj j := fun j hj => (hUj0 j hj).trans (hUN j hj)
  refine absorb_core_sol s (θ := (2 * K / R₀) ^ 2) (θd := (Kd / R₀) ^ 2) (εo := Co / R₀)
    (ej := fun j => cj j + nj j + tj j) (bj := fun j => b0 j + b1 j) (oj := oj)
    hU0 (sq_nonneg _) (sq_nonneg _) hf0 hh0 hpou hovl hfroz ?_ ?_ ?_ hout ?_ ?_ hD ?_
  · intro j hj; have := hdec j hj; linarith
  · intro j hj
    exact sq_le_of_le_mul_sqrt (by linarith [hc0 j hj, hn0 j hj, ht0 j hj]) (by positivity)
      (hN0 j hj) (hloc j hj).1
  · calc ∑ j ∈ s, oj j ^ 2 ≤ Co ^ 2 * U / R ^ 2 := hoff
      _ ≤ Co ^ 2 * U / R₀ ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ hR₀0.le hR 2)
      _ = (Co / R₀) ^ 2 * U := by ring
  · intro j hj; have := hdiv j hj; linarith
  · intro j hj
    exact sq_le_of_le_mul_sqrt (by linarith [hb00 j hj, hb10 j hj]) (by positivity)
      (hN0 j hj) (hloc j hj).2
  · exact sol_small hCs hM hK hKd hCo (by rw [hR₀def, solR0]; linarith) hR₀0

/-! ## The absorption over an arbitrary cover (`ℝ≥0∞` sums) -/

lemma ofReal_box_le {Uj Cs a o d N c : ℝ} (hc : 0 ≤ c)
    (h : Uj ≤ Cs ^ 2 * (3 * a ^ 2 + 3 * o ^ 2 + 2 * d ^ 2 + c * N)) (hN : 0 ≤ N) :
    ENNReal.ofReal Uj ≤ ENNReal.ofReal (Cs ^ 2) * (3 * ENNReal.ofReal (a ^ 2) +
      3 * ENNReal.ofReal (o ^ 2) + 2 * ENNReal.ofReal (d ^ 2) +
      ENNReal.ofReal c * ENNReal.ofReal N) := by
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_mul (sq_nonneg _)]
  gcongr
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul hc]
  norm_num

/-- **`absorb_core_sol` over an arbitrary cover**, with `ℝ≥0∞`-valued sums (no summability
hypotheses; an infinite right-hand side makes the conclusion trivially true). -/
theorem absorb_core_sol_tsum {ι : Type*}
    {U M Cs Kout θ θd εo : ℝ} {A D : ℝ≥0∞} {Uj Nj fj hj aj ej oj dj bj : ι → ℝ}
    (hU0 : 0 ≤ U) (hθ : 0 ≤ θ) (hθd : 0 ≤ θd) (hM : 0 ≤ M)
    (hf0 : ∀ j, 0 ≤ fj j) (hh0 : ∀ j, 0 ≤ hj j) (hN0 : ∀ j, 0 ≤ Nj j)
    (hpou : ENNReal.ofReal U ≤ ∑' j, ENNReal.ofReal (Uj j))
    (hovl : ∑' j, ENNReal.ofReal (Nj j) ≤ ENNReal.ofReal (M * U))
    (hfroz : ∀ j, Uj j ≤ Cs ^ 2 * (fj j ^ 2 + hj j ^ 2))
    (hdec : ∀ j, fj j ≤ aj j + ej j + oj j)
    (hloc : ∀ j, ej j ^ 2 ≤ θ * Nj j)
    (hoff : ∑' j, ENNReal.ofReal (oj j ^ 2) ≤ ENNReal.ofReal (εo ^ 2 * U))
    (hout : ∑' j, ENNReal.ofReal (aj j ^ 2) ≤ ENNReal.ofReal Kout * A)
    (hdiv : ∀ j, hj j ≤ dj j + bj j)
    (hdivloc : ∀ j, bj j ^ 2 ≤ θd * Nj j)
    (hD : ∑' j, ENNReal.ofReal (dj j ^ 2) ≤ D)
    (hsmall : Cs ^ 2 * ((3 * θ + 2 * θd) * M + 3 * εo ^ 2) ≤ 1 / 2) :
    ENNReal.ofReal U ≤ ENNReal.ofReal (6 * Cs ^ 2) * (ENNReal.ofReal Kout * A + D) := by
  set c := 3 * θ + 2 * θd with hcdef
  have hc : 0 ≤ c := by positivity
  have hbox : ∀ j, Uj j ≤ Cs ^ 2 * (3 * aj j ^ 2 + 3 * oj j ^ 2 + 2 * dj j ^ 2 + c * Nj j) := by
    intro j
    have h1 : fj j ^ 2 ≤ (aj j + ej j + oj j) ^ 2 := pow_le_pow_left₀ (hf0 j) (hdec j) 2
    have h2 := sq_add3_le (aj j) (ej j) (oj j)
    have h3 : hj j ^ 2 ≤ (dj j + bj j) ^ 2 := pow_le_pow_left₀ (hh0 j) (hdiv j) 2
    have h4 := sq_add2_le (dj j) (bj j)
    have := hloc j; have := hdivloc j
    have hin : fj j ^ 2 + hj j ^ 2 ≤ 3 * aj j ^ 2 + 3 * oj j ^ 2 + 2 * dj j ^ 2 + c * Nj j := by
      rw [hcdef]; nlinarith
    exact (hfroz j).trans (mul_le_mul_of_nonneg_left hin (sq_nonneg _))
  have hsum : ENNReal.ofReal U ≤ ENNReal.ofReal (Cs ^ 2) *
      (3 * (ENNReal.ofReal Kout * A) + 3 * ENNReal.ofReal (εo ^ 2 * U) + 2 * D +
        ENNReal.ofReal c * ENNReal.ofReal (M * U)) := by
    refine hpou.trans ?_
    calc ∑' j, ENNReal.ofReal (Uj j)
        ≤ ∑' j, ENNReal.ofReal (Cs ^ 2) * (3 * ENNReal.ofReal (aj j ^ 2) +
          3 * ENNReal.ofReal (oj j ^ 2) + 2 * ENNReal.ofReal (dj j ^ 2) +
          ENNReal.ofReal c * ENNReal.ofReal (Nj j)) :=
          tsum_le_tsum fun j => ofReal_box_le hc (hbox j) (hN0 j)
      _ = ENNReal.ofReal (Cs ^ 2) * (3 * ∑' j, ENNReal.ofReal (aj j ^ 2) +
          3 * ∑' j, ENNReal.ofReal (oj j ^ 2) + 2 * ∑' j, ENNReal.ofReal (dj j ^ 2) +
          ENNReal.ofReal c * ∑' j, ENNReal.ofReal (Nj j)) := by
          rw [ENNReal.tsum_mul_left, tsum_add, tsum_add, tsum_add,
            ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
            ENNReal.tsum_mul_left]
      _ ≤ _ := by gcongr
  -- the real part `r ≤ U/2`
  set X := ENNReal.ofReal (Cs ^ 2) * (3 * (ENNReal.ofReal Kout * A) + 2 * D) with hX
  have hr : ENNReal.ofReal (Cs ^ 2) * (3 * ENNReal.ofReal (εo ^ 2 * U) +
      ENNReal.ofReal c * ENNReal.ofReal (M * U)) ≤ ENNReal.ofReal (U / 2) := by
    have e : ENNReal.ofReal (Cs ^ 2 * (3 * (εo ^ 2 * U) + c * (M * U))) =
        ENNReal.ofReal (Cs ^ 2) * (3 * ENNReal.ofReal (εo ^ 2 * U) +
          ENNReal.ofReal c * ENNReal.ofReal (M * U)) := by
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_mul hc]
      norm_num
    rw [← e]
    apply ENNReal.ofReal_le_ofReal
    have : Cs ^ 2 * (3 * (εo ^ 2 * U) + c * (M * U)) =
        (Cs ^ 2 * ((3 * θ + 2 * θd) * M + 3 * εo ^ 2)) * U := by rw [hcdef]; ring
    rw [this]; nlinarith
  have hsplit : ENNReal.ofReal U ≤ X + ENNReal.ofReal (U / 2) := by
    refine hsum.trans (le_of_eq_of_le ?_ (add_le_add le_rfl hr))
    rw [hX]; ring
  have hhalf : ENNReal.ofReal U = ENNReal.ofReal (U / 2) + ENNReal.ofReal (U / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have h1 : ENNReal.ofReal (U / 2) ≤ X := by
    rw [hhalf, add_comm X] at hsplit
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 hsplit
  calc ENNReal.ofReal U = 2 * ENNReal.ofReal (U / 2) := by rw [hhalf, two_mul]
    _ ≤ 2 * X := by gcongr
    _ = ENNReal.ofReal (Cs ^ 2) * (6 * (ENNReal.ofReal Kout * A) + 4 * D) := by rw [hX]; ring
    _ ≤ ENNReal.ofReal (Cs ^ 2) * (6 * (ENNReal.ofReal Kout * A) + 6 * D) := by
        gcongr; norm_num
    _ = ENNReal.ofReal (6 * Cs ^ 2) * (ENNReal.ofReal Kout * A + D) := by
        rw [ENNReal.ofReal_mul (by norm_num)]; norm_num; ring

/-! ## The operator statement -/

/-- **The native per-box inputs of (★sol′) for one field `u`** (INTERFACE_4F ruling 6.4), over an
arbitrary cover, in the box norms `B` (ruling 6.1). `Uj j = ‖φ_j u‖²`, `Nj j = ‖u‖²_{nbrs j}`; the
right-hand sides `‖φ_j N u‖_{H¹_{F,j}}` and `‖φ_j δ_F u‖_{(H¹_{F,j})*}` are read off `B`, so the box
norms of `StarSolBoundOn` are the ones the per-box inputs bound. -/
structure SolBoxInputs {ι V W : Type*} (B : BoxNorms ι V W) (nrm : V → ℝ) (N : V → V)
    (δF : V → W) (M Cs R F Cc Cn Ct Co G Cz C1 τ : ℝ) (x : ι → ℝ) (u : V)
    (Uj Nj fj hj cj nj tj oj b0 b1 : ι → ℝ) : Prop where
  Uj_nonneg : ∀ j, 0 ≤ Uj j
  Uj_le_Nj : ∀ j, Uj j ≤ Nj j
  fj_nonneg : ∀ j, 0 ≤ fj j
  hj_nonneg : ∀ j, 0 ≤ hj j
  cj_nonneg : ∀ j, 0 ≤ cj j
  nj_nonneg : ∀ j, 0 ≤ nj j
  tj_nonneg : ∀ j, 0 ≤ tj j
  b0_nonneg : ∀ j, 0 ≤ b0 j
  b1_nonneg : ∀ j, 0 ≤ b1 j
  /-- H-pou: `Σφ_j² = 1` on `supp u`, with the measure ratio. -/
  pou : ENNReal.ofReal (nrm u ^ 2) ≤ ∑' j, ENNReal.ofReal (Uj j)
  /-- H-ovl, the overlap lemma, `M = N(τ) Λ Λ′`. -/
  ovl : ∑' j, ENNReal.ofReal (Nj j) ≤ ENNReal.ofReal (M * nrm u ^ 2)
  /-- H-froz (Hodge H3 + #1689 `frozenNormalOp_solenoidal_equiv` + W-A(b)):
  `‖φ_j u‖² ≤ C_*²(‖N_{p_j}(φ_j u)‖² + ‖δ_j(φ_j u)‖²_{(H¹_{F,j})*})`. -/
  froz : ∀ j, Uj j ≤ Cs ^ 2 * (fj j ^ 2 + hj j ^ 2)
  /-- The decomposition `N_{p_j}(φ_j u) = φ_j N u − [φ_j, N]u − Freeze^N_j − tail_j − far_j`. -/
  dec : ∀ j, fj j ≤ B.h1 j (B.cut j (N u)) + cj j + nj j + tj j + oj j
  /-- 4b′. -/
  comm : ∀ j, cj j ≤ Cc / R * Real.sqrt (Nj j)
  /-- 4f-D near part (named). -/
  normal : NormalFreezeAll Cn R x Nj nj
  /-- #1708's single-box tail. -/
  tail : ∀ j, tj j ≤ Ct / R * Real.sqrt (Uj j)
  /-- 4f-B2 far part (`far_h1_sum`, named via `TrueNormalKernelDecay`). -/
  far : ∑' j, ENNReal.ofReal (oj j ^ 2) ≤ ENNReal.ofReal (Co ^ 2 * nrm u ^ 2 / R ^ 2)
  /-- H-div (ruling 4 item 2). -/
  div : ∀ j, hj j ≤ B.hm1 j (B.cutW j (δF u)) + b0 j + b1 j
  zero : HZero G Cz R F x Nj Uj b0
  first : HFirst C1 τ R x Uj b1

/-- **The operator-level (★sol′)**: `StarSolBoundOn` with `C = √6 C_*` from the native per-box
inputs, for `R ≥ R₀′` and `0 ≤ x_j ≤ 1/(R R₀′)` on every box. -/
theorem starSolBoundOn_of_boxes {ι V W : Type*} (B : BoxNorms ι V W) (nrm : V → ℝ) (N : V → V)
    (δF : V → W) (adm : ℝ → Set V) (δ₀ : ℝ) {M Cs R F Cc Cn Ct Co G Cz C1 τ : ℝ} (x : ι → ℝ)
    (hM : 0 ≤ M) (hCs : 0 ≤ Cs) (hF : 1 ≤ F)
    (hCc : 0 ≤ Cc) (hCn : 0 ≤ Cn) (hCt : 0 ≤ Ct) (hCo : 0 ≤ Co)
    (hG : 0 ≤ G) (hCz : 0 ≤ Cz) (hC1 : 0 ≤ C1) (hτ : 0 ≤ τ)
    (hnrm : ∀ u, 0 ≤ nrm u)
    (hR : solR0 Cs M (Cc + Cn + Ct) (G + Cz + C1 + C1 * τ) Co ≤ R)
    (hx0 : ∀ j, 0 ≤ x j)
    (hδ : ∀ j, x j ≤ 1 / (R * solR0 Cs M (Cc + Cn + Ct) (G + Cz + C1 + C1 * τ) Co))
    (hin : ∀ u ∈ adm δ₀, ∃ Uj Nj fj hj cj nj tj oj b0 b1 : ι → ℝ,
      SolBoxInputs B nrm N δF M Cs R F Cc Cn Ct Co G Cz C1 τ x u Uj Nj fj hj cj nj tj oj b0 b1) :
    StarSolBoundOn B nrm N δF adm (Real.sqrt 6 * Cs) δ₀ := by
  intro u hu
  obtain ⟨Uj, Nj, fj, hj, cj, nj, tj, oj, b0, b1, I⟩ := hin u hu
  set K := Cc + Cn + Ct
  set Kd := G + Cz + C1 + C1 * τ
  set R₀ := solR0 Cs M K Kd Co with hR₀def
  have hK : 0 ≤ K := by positivity
  have hKd : 0 ≤ Kd := by positivity
  have hR₀1 : 1 ≤ R₀ := one_le_solR0 hCs hK hKd hCo
  have hR₀0 : 0 < R₀ := by linarith
  have hRpos : 0 < R := by linarith
  have hxR : ∀ j, x j * R ≤ 1 / R₀ := by
    intro j
    have h := hδ j
    rw [le_div_iff₀ (by positivity)] at h
    rw [le_div_iff₀ hR₀0]
    have e : x j * R * R₀ = x j * (R * R₀) := by ring
    linarith
  have hloc := fun j => native_local hR₀1 hR hF (hx0 j) (hxR j) hCc hCn hCt hG hCz hC1 hτ
    (I.Uj_nonneg j) (I.Uj_le_Nj j) (I.comm j) (I.normal j) (I.tail j) (I.zero j) (I.first j)
  have hN0 : ∀ j, 0 ≤ Nj j := fun j => (I.Uj_nonneg j).trans (I.Uj_le_Nj j)
  set U := nrm u ^ 2
  have hU0 : 0 ≤ U := sq_nonneg _
  have core := absorb_core_sol_tsum (U := U) (M := M) (Cs := Cs) (Kout := 1)
    (θ := (2 * K / R₀) ^ 2) (θd := (Kd / R₀) ^ 2) (εo := Co / R₀)
    (A := B.h1BoxSq (N u)) (D := B.hm1BoxSq (δF u))
    (aj := fun j => B.h1 j (B.cut j (N u))) (ej := fun j => cj j + nj j + tj j)
    (dj := fun j => B.hm1 j (B.cutW j (δF u))) (bj := fun j => b0 j + b1 j)
    hU0 (sq_nonneg _) (sq_nonneg _) hM I.fj_nonneg I.hj_nonneg hN0 I.pou I.ovl I.froz
    (fun j => by have := I.dec j; linarith)
    (fun j => sq_le_of_le_mul_sqrt (by linarith [I.cj_nonneg j, I.nj_nonneg j, I.tj_nonneg j])
      (by positivity) (hN0 j) (hloc j).1)
    (I.far.trans (ENNReal.ofReal_le_ofReal (by
      calc Co ^ 2 * U / R ^ 2 ≤ Co ^ 2 * U / R₀ ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_left₀ hR₀0.le hR 2)
        _ = (Co / R₀) ^ 2 * U := by ring)))
    (by
      rw [ENNReal.ofReal_one, one_mul, BoxNorms.h1BoxSq]
      exact le_of_eq (tsum_congr fun j => by
        rw [ENNReal.ofReal_pow (B.h1_nonneg _ _)]))
    (fun j => by have := I.div j; linarith)
    (fun j => sq_le_of_le_mul_sqrt (by linarith [I.b0_nonneg j, I.b1_nonneg j])
      (by positivity) (hN0 j) (hloc j).2)
    (by
      rw [BoxNorms.hm1BoxSq]
      exact le_of_eq (tsum_congr fun j => by
        rw [ENNReal.ofReal_pow (B.hm1_nonneg _ _)]))
    (sol_small hCs hM hK hKd hCo (by rw [hR₀def, solR0]; linarith) hR₀0)
  rw [ENNReal.ofReal_one, one_mul] at core
  -- take square roots
  have hsq : ENNReal.ofReal (nrm u) = ENNReal.ofReal U ^ (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hU0 (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (hnrm u)]
  have hC : ENNReal.ofReal (6 * Cs ^ 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt 6 * Cs) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq hCs]
  rw [hsq]
  calc ENNReal.ofReal U ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal (6 * Cs ^ 2) * (B.h1BoxSq (N u) + B.hm1BoxSq (δF u))) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow core (by norm_num)
    _ = ENNReal.ofReal (6 * Cs ^ 2) ^ (1 / 2 : ℝ) *
        (B.h1BoxSq (N u) + B.hm1BoxSq (δF u)) ^ (1 / 2 : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    _ ≤ ENNReal.ofReal (Real.sqrt 6 * Cs) * (B.h1Box (N u) + B.hm1Box (δF u)) := by
        rw [hC]; gcongr
        exact ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)

/-! ## Controls: the threshold is needed -/

/-- **Control (smallness below the threshold).** At `C_* = M = K = 1`, `K_d = C_o = 0` the threshold
is `R₀′ = 6`, and at `R₀ = 1 < 6` the smallness `hsmall` fails. -/
theorem sol_small_fails_below_threshold :
    (1 : ℝ) < solR0 1 1 1 0 0 ∧
      ¬ ((1 : ℝ) ^ 2 * ((3 * (2 * 1 / 1) ^ 2 + 2 * (0 / 1) ^ 2) * 1 + 3 * (0 / 1) ^ 2)
        ≤ 1 / 2) := by
  refine ⟨?_, by norm_num⟩
  unfold solR0; norm_num

/-- **Control (the planted `R`).** A one-box cover with `R = 1 < R₀′ = 6` (`C_* = M = C_c = 1`)
meets every hypothesis of `absorb_sol_assembly` except `hR`: the commutator is `‖u‖` itself, and the
conclusion `U ≤ 6 C_*² (K_out A + D)` fails (`U = 1`, `A = D = 0`). -/
theorem sol_assembly_fails_below_threshold :
    let U : ℝ := 1; let A : ℝ := 0; let D : ℝ := 0; let R : ℝ := 1
    R < solR0 1 1 (1 + 0 + 0) (0 + 0 + 0 + 0 * 0) 0 ∧
      -- hpou, hovl (M = 1), hfroz (C_* = 1), hdec, hcomm (C_c = 1), hout, hD, collar x = 0
      U ≤ 1 ∧ (1 : ℝ) ≤ 1 * U ∧ (1 : ℝ) ≤ 1 ^ 2 * (1 ^ 2 + 0 ^ 2) ∧
      (1 : ℝ) ≤ 0 + 1 + 0 + 0 + 0 ∧ (1 : ℝ) ≤ 1 / R * Real.sqrt 1 ∧
      (0 : ℝ) ^ 2 ≤ 1 * A ∧ (0 : ℝ) ^ 2 ≤ D ∧
      ¬ U ≤ 6 * 1 ^ 2 * (1 * A + D) := by
  intro U A D R
  refine ⟨?_, le_rfl, by norm_num, by norm_num, by norm_num, by simp [R], by norm_num [A],
    by norm_num [D], by norm_num [U, A, D]⟩
  unfold solR0; norm_num [R]

end MathlibExt.Analysis.Scattering.ScatStarSolBound3D
