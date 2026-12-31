/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatBoxPartition3D

/-!
# Whitney box Schur test at the scattering scale (tensor rigidity, rung 4g)

Built on the box partition of rung 4a (`ScatBoxPartition3D`).

## Main results

* `schur_sq`, `whitney_schur`: the discrete Schur test, and its operator form for
  `v i = ∑ⱼ T i j (w j)` with `‖T i j (w j)‖ ≤ A K i j ‖w j‖`; each `v i` may lie in its own normed
  space (the `H¹` norm of box `i`).
* `dscB`, `dsc`: the scattering distance `|1/x - 1/x'| + |y - y'|₁ / max x x'` between box bases
  and between points.
* `counting_bound`, `counting_bound_col`: for `c > 0` and `R ≥ 1`, the rows and columns of
  `e^{-c · dsc(i, j)}` over 4a's boxes sum to at most `C_W(c) = countConst c`, independent of `R`
  and `δ`. Control: `not_summable_counting_zero` (at `c = 0` a row is not summable).
* `phiOf_sub_le`: `|φ_j z - φ_j z'| ≤ (C/L) · dsc(z, z')`.
* `scatBoxPartition_explicit`: 4a's concrete family with all of the above at scale `R`.
* `whitney_box_schur`: `∑ᵢ ‖φ_i T u‖² ≤ (C_W(c) A)² ‖u‖²` from
  `‖φ_i T φ_j‖ ≤ A e^{-c · dsc(i, j)}`, in the abstract form above (the decomposition and
  `∑ ‖φ_j u‖² = ‖u‖²` are hypotheses).

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016)).
-/

@[expose] public section

noncomputable section

open Set Real MathlibExt.Analysis.Scattering.ScatBoxPartition3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.WhitneyBoxSchur3D

/-! ## The discrete Schur test -/

/-- **Discrete Schur test.** If `0 ≤ b i ≤ ∑ⱼ K i j * a j` with a nonnegative kernel whose row and
column sums are at most `C`, then `∑ᵢ (b i)² ≤ C² ∑ⱼ (a j)²`. -/
theorem schur_sq {ι κ : Type*} {K : ι → κ → ℝ} {a : κ → ℝ} {b : ι → ℝ} {C : ℝ} (hC : 0 < C)
    (hK : ∀ i j, 0 ≤ K i j) (hb : ∀ i, 0 ≤ b i)
    (hrow : ∀ i, Summable (K i) ∧ ∑' j, K i j ≤ C)
    (hcol : ∀ j, Summable (fun i => K i j) ∧ ∑' i, K i j ≤ C)
    (ha2 : Summable fun j => a j ^ 2)
    (hKa : ∀ i, Summable fun j => K i j * a j)
    (hba : ∀ i, b i ≤ ∑' j, K i j * a j) :
    Summable (fun i => b i ^ 2) ∧ ∑' i, b i ^ 2 ≤ C ^ 2 * ∑' j, a j ^ 2 := by
  set S := ∑' j, a j ^ 2
  have hS0 : 0 ≤ S := tsum_nonneg fun j => sq_nonneg _
  have haS : ∀ j, a j ^ 2 ≤ S := fun j =>
    ha2.le_tsum j fun k _ => sq_nonneg _
  have hfin : ∀ s : Finset ι, ∑ i ∈ s, b i ^ 2 ≤ C ^ 2 * S := by
    intro s
    set X := ∑ i ∈ s, b i ^ 2
    -- the two summable pieces
    have h1 : ∀ i, Summable fun j => K i j * a j ^ 2 := fun i =>
      ((hrow i).1.mul_right S).of_nonneg_of_le (fun j => mul_nonneg (hK i j) (sq_nonneg _))
        fun j => mul_le_mul_of_nonneg_left (haS j) (hK i j)
    have hcolS : ∀ j, ∑ i ∈ s, K i j ≤ C := fun j =>
      ((hcol j).1.sum_le_tsum s fun i _ => hK i j).trans (hcol j).2
    have h2 : Summable fun j => a j ^ 2 * ∑ i ∈ s, K i j :=
      (ha2.mul_right C).of_nonneg_of_le
        (fun j => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => hK i j))
        fun j => mul_le_mul_of_nonneg_left (hcolS j) (sq_nonneg _)
    -- X ≤ ∑ᵢ bᵢ ∑ⱼ K a = ∑ⱼ ∑ᵢ bᵢ K a
    have e1 : X ≤ ∑ i ∈ s, b i * ∑' j, K i j * a j :=
      Finset.sum_le_sum fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_left (hba i) (hb i)
    have e2 : ∑ i ∈ s, b i * ∑' j, K i j * a j = ∑' j, ∑ i ∈ s, b i * (K i j * a j) := by
      rw [Summable.tsum_finsetSum fun i _ => (hKa i).mul_left (b i)]
      exact Finset.sum_congr rfl fun i _ => ((hKa i).tsum_mul_left (b i)).symm
    -- AM-GM: b K a ≤ K (C a² / 2 + b² / (2C))
    have amgm : ∀ i j, b i * (K i j * a j) ≤
        C / 2 * (K i j * a j ^ 2) + 1 / (2 * C) * (b i ^ 2 * K i j) := by
      intro i j
      have : 0 ≤ K i j * (C * a j - b i) ^ 2 := mul_nonneg (hK i j) (sq_nonneg _)
      have e : C / 2 * (K i j * a j ^ 2) + 1 / (2 * C) * (b i ^ 2 * K i j) - b i * (K i j * a j)
          = K i j * (C * a j - b i) ^ 2 / (2 * C) := by field_simp; ring
      have : 0 ≤ K i j * (C * a j - b i) ^ 2 / (2 * C) := by positivity
      linarith
    have hsumA : Summable fun j => ∑ i ∈ s, C / 2 * (K i j * a j ^ 2) :=
      summable_sum fun i _ => (h1 i).mul_left _
    have hsumB : Summable fun j => ∑ i ∈ s, 1 / (2 * C) * (b i ^ 2 * K i j) :=
      summable_sum fun i _ => ((hrow i).1.mul_left _).mul_left _
    have hsumL : Summable fun j => ∑ i ∈ s, b i * (K i j * a j) :=
      summable_sum fun i _ => (hKa i).mul_left _
    have e3 : ∑' j, ∑ i ∈ s, b i * (K i j * a j) ≤
        ∑' j, (∑ i ∈ s, C / 2 * (K i j * a j ^ 2) + ∑ i ∈ s, 1 / (2 * C) * (b i ^ 2 * K i j)) :=
      Summable.tsum_le_tsum (fun j => by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ => amgm i j)
        hsumL (hsumA.add hsumB)
    have eA : ∑' j, ∑ i ∈ s, C / 2 * (K i j * a j ^ 2) ≤ C / 2 * (C * S) := by
      have : ∀ j, ∑ i ∈ s, C / 2 * (K i j * a j ^ 2) = C / 2 * (a j ^ 2 * ∑ i ∈ s, K i j) := by
        intro j; rw [← Finset.mul_sum, Finset.mul_sum (s := s) (f := fun i => K i j) (a j ^ 2)]
        congr 1; exact Finset.sum_congr rfl fun i _ => by ring
      simp_rw [this]
      rw [tsum_mul_left]
      gcongr
      calc ∑' j, a j ^ 2 * ∑ i ∈ s, K i j ≤ ∑' j, a j ^ 2 * C :=
            Summable.tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left (hcolS j) (sq_nonneg _))
              h2 (ha2.mul_right C)
        _ = C * S := by rw [tsum_mul_right, mul_comm]
    have eB : ∑' j, ∑ i ∈ s, 1 / (2 * C) * (b i ^ 2 * K i j) ≤ X / 2 := by
      rw [Summable.tsum_finsetSum fun i _ => ((hrow i).1.mul_left _).mul_left _]
      calc ∑ i ∈ s, ∑' j, 1 / (2 * C) * (b i ^ 2 * K i j)
          = ∑ i ∈ s, 1 / (2 * C) * (b i ^ 2 * ∑' j, K i j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [tsum_mul_left, tsum_mul_left]
        _ ≤ ∑ i ∈ s, 1 / (2 * C) * (b i ^ 2 * C) := by
            gcongr with i hi; exact (hrow i).2
        _ = X / 2 := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun i _ => by field_simp
    rw [Summable.tsum_add hsumA hsumB] at e3
    nlinarith
  refine ⟨summable_of_sum_le (fun i => sq_nonneg _) hfin, ?_⟩
  exact Summable.tsum_le_of_sum_le (summable_of_sum_le (fun i => sq_nonneg _) hfin) hfin


/-! ## The operator form -/

/-- **Whitney box Schur test.** Let `w j` (the pieces `φ_j u`) have square norms summing to `S`
(`= ‖u‖²` for a partition `∑ φ_j² = 1`), and let `v i = ∑ⱼ T i j (w j)` (the decomposition
`φ_i T u = ∑ⱼ (φ_i T φ_j)(φ_j u)`), each `T i j` bounded by `A · K i j` with `K` nonnegative and row
and column sums at most `C`. Then `∑ᵢ ‖v i‖² ≤ (C A)² S`. Each `v i` may live in its own normed
space (for instance `H¹` with the norm of box `i`). -/
theorem whitney_schur {ι κ E : Type*} {G : ι → Type*} [NormedAddCommGroup E]
    [∀ i, NormedAddCommGroup (G i)]
    (T : ∀ i, κ → E → G i) (w : κ → E) (v : ∀ i, G i) {K : ι → κ → ℝ} {A C S : ℝ}
    (hA : 0 ≤ A) (hC : 0 < C) (hK : ∀ i j, 0 ≤ K i j)
    (hrow : ∀ i, Summable (K i) ∧ ∑' j, K i j ≤ C)
    (hcol : ∀ j, Summable (fun i => K i j) ∧ ∑' i, K i j ≤ C)
    (hw : HasSum (fun j => ‖w j‖ ^ 2) S)
    (hKw : ∀ i, Summable fun j => K i j * ‖w j‖)
    (hT : ∀ i j, ‖T i j (w j)‖ ≤ A * K i j * ‖w j‖)
    (hdec : ∀ i, HasSum (fun j => T i j (w j)) (v i)) :
    Summable (fun i => ‖v i‖ ^ 2) ∧ ∑' i, ‖v i‖ ^ 2 ≤ (C * A) ^ 2 * S := by
  rcases hA.eq_or_lt with h0 | hA'
  · -- `A = 0`: every `v i` vanishes
    have hv : ∀ i, v i = 0 := fun i => by
      have : ∀ j, T i j (w j) = 0 := fun j => norm_le_zero_iff.1 (by simpa [← h0] using hT i j)
      have h := hdec i
      simp only [this] at h
      exact h.unique hasSum_zero
    simp only [hv, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, tsum_zero,
      ← h0, mul_zero]
    exact ⟨summable_zero, by simp⟩
  have hb : ∀ i, ‖v i‖ ≤ ∑' j, (A * K i j) * ‖w j‖ := by
    intro i
    have hs : Summable fun j => (A * K i j) * ‖w j‖ := by
      simpa [mul_assoc] using (hKw i).mul_left A
    have hn : Summable fun j => ‖T i j (w j)‖ :=
      hs.of_nonneg_of_le (fun j => norm_nonneg _) (hT i)
    rw [← (hdec i).tsum_eq]
    exact (norm_tsum_le_tsum_norm hn).trans (Summable.tsum_le_tsum (hT i) hn hs)
  have hrow' : ∀ i, Summable (fun j => A * K i j) ∧ ∑' j, A * K i j ≤ C * A := fun i =>
    ⟨(hrow i).1.mul_left A, by rw [tsum_mul_left, mul_comm C]; exact
      mul_le_mul_of_nonneg_left (hrow i).2 hA⟩
  have hcol' : ∀ j, Summable (fun i => A * K i j) ∧ ∑' i, A * K i j ≤ C * A := fun j =>
    ⟨(hcol j).1.mul_left A, by rw [tsum_mul_left, mul_comm C]; exact
      mul_le_mul_of_nonneg_left (hcol j).2 hA⟩
  have h := schur_sq (K := fun i j => A * K i j) (a := fun j => ‖w j‖) (b := fun i => ‖v i‖)
    (mul_pos hC hA') (fun i j => mul_nonneg hA (hK i j)) (fun i => norm_nonneg _) hrow' hcol'
    hw.summable (fun i => by simpa [mul_assoc] using (hKw i).mul_left A) hb
  rw [hw.tsum_eq] at h
  exact h


/-! ## Exponential sums over a lattice -/

theorem geom_exp_le {b : ℝ} (hb : 0 < b) :
    Summable (fun n : ℕ => exp (-b * n)) ∧ ∑' n : ℕ, exp (-b * n) ≤ 1 + 1 / b := by
  have hr0 : 0 ≤ exp (-b) := (exp_pos _).le
  have hr1 : exp (-b) < 1 := exp_lt_one_iff.2 (by linarith)
  have e : (fun n : ℕ => exp (-b * n)) = fun n : ℕ => exp (-b) ^ n := by
    funext n; rw [← exp_nat_mul]; ring_nf
  rw [e]
  refine ⟨summable_geometric_of_lt_one hr0 hr1, ?_⟩
  rw [tsum_geometric_of_lt_one hr0 hr1]
  have h1 : 1 + b ≤ exp b := by linarith [add_one_le_exp b]
  have hpos : 0 < 1 - exp (-b) := by linarith
  rw [← one_div, div_le_iff₀ hpos]
  have h2 : exp (-b) ≤ 1 / (1 + b) := by
    have hee : exp (-b) * exp b = 1 := by rw [← exp_add]; simp
    rw [le_div_iff₀ (by linarith)]; nlinarith [mul_le_mul_of_nonneg_left h1 hr0]
  have h3 : exp (-b) * (1 + b) ≤ 1 := by rwa [le_div_iff₀ (by linarith)] at h2
  have e2 : (1 + 1 / b) * (1 - exp (-b)) = ((1 + b) - exp (-b) * (1 + b)) / b := by
    field_simp; ring
  rw [e2, le_div_iff₀ hb]; linarith

/-- `∑_{m ∈ ℤ} e^{-b |m - s|} ≤ 2 + 2/b`. -/
theorem int_exp_abs_le {b : ℝ} (hb : 0 < b) (s : ℝ) :
    Summable (fun m : ℤ => exp (-b * |m - s|)) ∧ ∑' m : ℤ, exp (-b * |m - s|) ≤ 2 + 2 / b := by
  obtain ⟨hg, hgle⟩ := geom_exp_le hb
  set t := ⌈s⌉
  let f : ℤ → ℝ := fun p => exp (-b * |((t + p : ℤ) : ℝ) - s|)
  have hp : ∀ n : ℕ, f n ≤ exp (-b * n) := by
    intro n; simp only [f]
    apply exp_le_exp.2
    have : (n : ℝ) ≤ |((t + (n : ℤ) : ℤ) : ℝ) - s| := by
      rw [abs_of_nonneg] <;> push_cast <;> linarith [Int.le_ceil s]
    nlinarith
  have hn : ∀ n : ℕ, f (-(n + 1)) ≤ exp (-b * n) := by
    intro n; simp only [f]
    apply exp_le_exp.2
    have : (n : ℝ) ≤ |((t + -((n : ℤ) + 1) : ℤ) : ℝ) - s| := by
      rw [abs_of_neg] <;> push_cast <;> linarith [Int.ceil_lt_add_one s]
    nlinarith
  have f0 : ∀ p, 0 ≤ f p := fun p => (exp_pos _).le
  have s1 : Summable fun n : ℕ => f n := hg.of_nonneg_of_le (fun n => f0 _) hp
  have s2 : Summable fun n : ℕ => f (-(n + 1)) := hg.of_nonneg_of_le (fun n => f0 _) hn
  have hf : Summable f := Summable.of_nat_of_neg_add_one s1 s2
  have eq : (fun m : ℤ => exp (-b * |m - s|)) = f ∘ (Equiv.addLeft t).symm := by
    funext m; simp [f]
  rw [eq]
  refine ⟨(Equiv.summable_iff _).2 hf, ?_⟩
  change ∑' m, f ((Equiv.addLeft t).symm m) ≤ _
  rw [Equiv.tsum_eq, tsum_of_nat_of_neg_add_one s1 s2]
  have a1 := Summable.tsum_le_tsum hp s1 hg
  have a2 := Summable.tsum_le_tsum hn s2 hg
  have : 2 + 2 / b = 2 * (1 + 1 / b) := by ring
  linarith


theorem summable_exp_mul_sq {γ : ℝ} (hγ : 0 < γ) (A B : ℝ) :
    Summable fun n : ℕ => exp (-γ * n) * (A + B * n) ^ 2 := by
  have h0 := summable_pow_mul_exp_neg_nat_mul 0 hγ
  have h1 := summable_pow_mul_exp_neg_nat_mul 1 hγ
  have h2 := summable_pow_mul_exp_neg_nat_mul 2 hγ
  have := ((h0.mul_left (A ^ 2)).add (h1.mul_left (2 * A * B))).add (h2.mul_left (B ^ 2))
  refine this.congr fun n => ?_
  simp only [pow_zero, pow_one, one_mul]; ring

/-- The counting term `e^{-(4c/3)|m|} (2 + (1 + |m|)/c)²`. -/
def cwTerm (c : ℝ) (m : ℤ) : ℝ := exp (-(4 * c / 3) * |(m : ℝ)|) * (2 + (1 + |(m : ℝ)|) / c) ^ 2

/-- The counting constant `C_W(c) = ∑_{m ∈ ℤ} e^{-(4c/3)|m|} (2 + (1 + |m|)/c)²`. -/
def countConst (c : ℝ) : ℝ := ∑' m : ℤ, cwTerm c m

theorem cwTerm_nonneg (c : ℝ) (m : ℤ) : 0 ≤ cwTerm c m :=
  mul_nonneg (exp_pos _).le (sq_nonneg _)

theorem summable_cwTerm {c : ℝ} (hc : 0 < c) : Summable (cwTerm c) := by
  have hγ : 0 < 4 * c / 3 := by positivity
  have hS := summable_exp_mul_sq hγ (2 + 2 / c) (1 / c)
  have hA : ∀ n : ℕ, 2 + (1 + n) / c ≤ 2 + 2 / c + 1 / c * n := by
    intro n; rw [add_div, one_div_mul_eq_div]
    have : (1 : ℝ) / c ≤ 2 / c := div_le_div_of_nonneg_right (by norm_num) hc.le
    linarith
  have hA' : ∀ n : ℕ, 0 ≤ 2 + (1 + n) / c := fun n => by positivity
  refine Summable.of_nat_of_neg_add_one (hS.of_nonneg_of_le (fun n => cwTerm_nonneg _ _)
    fun n => ?_) (hS.of_nonneg_of_le (fun n => cwTerm_nonneg _ _) fun n => ?_)
  · have habs : |(((n : ℤ) : ℝ))| = n := by simp
    simp only [cwTerm, habs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hA' n) (hA n) 2) (exp_pos _).le
  · have habs : |((-((n : ℤ) + 1) : ℤ) : ℝ)| = n + 1 := by
      push_cast
      rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) n])]; ring
    simp only [cwTerm, habs]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have he : exp (-(4 * c / 3) * (n + 1)) ≤ exp (-(4 * c / 3) * n) :=
      exp_le_exp.2 (by nlinarith)
    have hq : 2 + (1 + (n + 1)) / c ≤ 2 + 2 / c + 1 / c * n := by
      have : (1 + (n + 1)) / c = 1 / c * n + 2 / c := by field_simp; ring
      rw [this]; linarith
    have hq0 : 0 ≤ 2 + (1 + ((n : ℝ) + 1)) / c := by positivity
    exact mul_le_mul he (pow_le_pow_left₀ hq0 hq 2) (sq_nonneg _) (exp_pos _).le


/-! ## The scattering distance between box bases -/

/-- The scattering distance between bases `(x, y)` and `(x', y')`:
`|1/x - 1/x'| + (|y₁ - y₁'| + |y₂ - y₂'|) / max x x'`. -/
def dscB (b b' : ℝ × (Fin 2 → ℝ)) : ℝ :=
  |1 / b.1 - 1 / b'.1| + (|b.2 0 - b'.2 0| + |b.2 1 - b'.2 1|) / max b.1 b'.1

theorem dscB_comm (b b' : ℝ × (Fin 2 → ℝ)) : dscB b b' = dscB b' b := by
  simp only [dscB, abs_sub_comm, max_comm]

theorem wk_eq {L k : ℝ} (hL : 0 < L) (hk : 0 < k) : wk L k = 3 / (2 * k) := by
  unfold wk xk; field_simp

theorem one_div_max_xk {L k k' : ℝ} (hL : 0 < L) (hk : 0 < k) (hk' : 0 < k') :
    1 / max (xk L k) (xk L k') = L * min k k' := by
  unfold xk
  rcases le_total k k' with h | h
  · rw [min_eq_left h, max_eq_left (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left h hL.le))]
    field_simp
  · rw [min_eq_right h, max_eq_right (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left h hL.le))]
    field_simp

/-- The kernel factors into a normal term and two tangential lattice terms. -/
theorem exp_dscB_eq {L c : ℝ} (hL : 0 < L) (i j : Idx) :
    exp (-c * dscB (baseOf L i) (baseOf L j)) =
      exp (-(c * L) * |((i.1 : ℝ) + 3) - ((j.1 : ℝ) + 3)|) *
      (exp (-(c * L * min ((i.1 : ℝ) + 3) ((j.1 : ℝ) + 3) * wk L ((j.1 : ℝ) + 3)) *
          |(j.2.1 : ℝ) - (i.2.1 : ℝ) * wk L ((i.1 : ℝ) + 3) / wk L ((j.1 : ℝ) + 3)|) *
        exp (-(c * L * min ((i.1 : ℝ) + 3) ((j.1 : ℝ) + 3) * wk L ((j.1 : ℝ) + 3)) *
          |(j.2.2 : ℝ) - (i.2.2 : ℝ) * wk L ((i.1 : ℝ) + 3) / wk L ((j.1 : ℝ) + 3)|)) := by
  set k := (i.1 : ℝ) + 3
  set k' := (j.1 : ℝ) + 3
  have hk : 0 < k := by linarith [three_le_idx i]
  have hk' : 0 < k' := by linarith [three_le_idx j]
  have hw' := wk_pos hL (three_le_idx j)
  have hx : 1 / xk L k = L * k := by unfold xk; rw [one_div_one_div]
  have hx' : 1 / xk L k' = L * k' := by unfold xk; rw [one_div_one_div]
  have hy : ∀ (m m' : ℤ), |(m : ℝ) * wk L k - m' * wk L k'| =
      wk L k' * |(m' : ℝ) - m * wk L k / wk L k'| := by
    intro m m'
    rw [← abs_of_pos hw', ← abs_mul, abs_of_pos hw', abs_sub_comm]
    congr 1; field_simp
  rw [← exp_add, ← exp_add]
  congr 1
  simp only [dscB, baseOf, boxBase, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [div_eq_mul_one_div _ (max _ _), one_div_max_xk hL hk hk', hx, hx', hy, hy]
  rw [show L * k - L * k' = L * (k - k') by ring, abs_mul, abs_of_pos hL]
  ring


/-- The two-dimensional tangential sum. -/
theorem hasSum_exp_abs_mul {b : ℝ} (hb : 0 < b) (s₁ s₂ : ℝ) :
    ∃ t, HasSum (fun m : ℤ × ℤ => exp (-b * |(m.1 : ℝ) - s₁|) * exp (-b * |(m.2 : ℝ) - s₂|)) t ∧
      t ≤ (2 + 2 / b) ^ 2 := by
  obtain ⟨h1, h1le⟩ := int_exp_abs_le hb s₁
  obtain ⟨h2, h2le⟩ := int_exp_abs_le hb s₂
  have hn : ∀ s : ℝ, Summable fun m : ℤ => ‖exp (-b * |(m : ℝ) - s|)‖ := fun s =>
    (int_exp_abs_le hb s).1.congr fun m => by rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  have h := HasSum.mul (f := fun m : ℤ => exp (-b * |(m : ℝ) - s₁|))
    (g := fun m : ℤ => exp (-b * |(m : ℝ) - s₂|)) h1.hasSum h2.hasSum
    (summable_mul_of_summable_norm (hn s₁) (hn s₂))
  refine ⟨_, h, ?_⟩
  have p1 : 0 ≤ ∑' m : ℤ, exp (-b * |(m : ℝ) - s₁|) := tsum_nonneg fun m => (exp_pos _).le
  have p2 : 0 ≤ ∑' m : ℤ, exp (-b * |(m : ℝ) - s₂|) := tsum_nonneg fun m => (exp_pos _).le
  rw [sq]; exact mul_le_mul h1le h2le p2 (by positivity)

/-- **Counting bound.** For `c > 0` and `L ≥ 4/3` (that is `R ≥ 1`), every row of the kernel
`e^{-c · dsc(i, j)}` between the bases of 4a's boxes is summable with sum at most `C_W(c)`, a
constant depending on `c` only. -/
theorem counting_bound {c L : ℝ} (hc : 0 < c) (hL : 4 / 3 ≤ L) (i : Idx) :
    Summable (fun j : Idx => exp (-c * dscB (baseOf L i) (baseOf L j))) ∧
      ∑' j : Idx, exp (-c * dscB (baseOf L i) (baseOf L j)) ≤ countConst c := by
  have hL0 : 0 < L := by linarith
  set k := (i.1 : ℝ) + 3
  have hk : 3 ≤ k := three_le_idx i
  -- the per-normal-index data
  let bOf : ℕ → ℝ := fun n => c * L * min k ((n : ℝ) + 3) * wk L ((n : ℝ) + 3)
  have hb : ∀ n : ℕ, 0 < bOf n := fun n => by
    have := wk_pos hL0 (three_le_idx (n, 0, 0))
    have : 0 < min k ((n : ℝ) + 3) := lt_min (by linarith) (by positivity)
    positivity
  let E : ℕ → ℝ := fun n => exp (-(c * L) * |k - ((n : ℝ) + 3)|)
  let F : Idx → ℝ := fun j => exp (-c * dscB (baseOf L i) (baseOf L j))
  have hF : ∀ j : Idx, F j = E j.1 * (exp (-bOf j.1 * |(j.2.1 : ℝ) - (i.2.1 : ℝ) * wk L k /
      wk L ((j.1 : ℝ) + 3)|) * exp (-bOf j.1 * |(j.2.2 : ℝ) - (i.2.2 : ℝ) * wk L k /
      wk L ((j.1 : ℝ) + 3)|)) := fun j => exp_dscB_eq hL0 i j
  -- the fibres
  have hfib : ∀ n : ℕ, ∃ t, HasSum (fun m : ℤ × ℤ => F (n, m)) t ∧
      t ≤ E n * (2 + 2 / bOf n) ^ 2 := by
    intro n
    obtain ⟨t, ht, htle⟩ := hasSum_exp_abs_mul (hb n) ((i.2.1 : ℝ) * wk L k / wk L ((n : ℝ) + 3))
      ((i.2.2 : ℝ) * wk L k / wk L ((n : ℝ) + 3))
    refine ⟨E n * t, ?_, mul_le_mul_of_nonneg_left htle (exp_pos _).le⟩
    have := ht.mul_left (E n)
    refine this.congr_fun fun m => ?_
    rw [hF]
  -- `2/b ≤ (1 + d)/c`
  have hbd : ∀ n : ℕ, 2 / bOf n ≤ (1 + |k - ((n : ℝ) + 3)|) / c := by
    intro n
    set k' := (n : ℝ) + 3
    have hk' : 3 ≤ k' := three_le_idx (n, 0, 0)
    have hm : 0 < min k k' := lt_min (by linarith) (by linarith)
    have hb' : bOf n = 3 * c * L * min k k' / (2 * k') := by
      simp only [bOf, k']; rw [wk_eq hL0 (by linarith)]; field_simp
    rw [hb', div_le_div_iff₀ (by positivity) hc]
    have hkm : k' ≤ min k k' * (1 + |k - k'|) := by
      rcases le_total k k' with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; nlinarith
      · rw [min_eq_right h]; nlinarith [abs_nonneg (k - k')]
    have h4 : 2 * (2 * k') ≤ 3 * L * (min k k' * (1 + |k - k'|)) := by nlinarith
    have e : (1 + |k - k'|) * (3 * c * L * min k k' / (2 * k')) =
        c * (3 * L * (min k k' * (1 + |k - k'|))) / (2 * k') := by ring
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith
  -- the fibre sums are bounded by the counting terms
  have hcw : ∀ n : ℕ, E n * (2 + 2 / bOf n) ^ 2 ≤ cwTerm c ((n : ℤ) - i.1) := by
    intro n
    have hd : |((((n : ℤ) - (i.1 : ℤ)) : ℤ) : ℝ)| = |k - ((n : ℝ) + 3)| := by
      push_cast; rw [abs_sub_comm]; congr 1; simp only [k]; ring
    simp only [cwTerm, hd, E]
    apply mul_le_mul
    · apply exp_le_exp.2
      have := abs_nonneg (k - ((n : ℝ) + 3))
      nlinarith [mul_nonneg (mul_nonneg hc.le (sub_nonneg.2 hL)) this]
    · exact pow_le_pow_left₀ (by have := hb n; positivity) (by linarith [hbd n]) 2
    · exact sq_nonneg _
    · exact (exp_pos _).le
  choose t ht htle using hfib
  have hF0 : 0 ≤ F := fun j => (exp_pos _).le
  have hinj : Function.Injective fun n : ℕ => (n : ℤ) - i.1 := fun a b h => by
    simp only at h; omega
  have hsumt : Summable t :=
    ((summable_cwTerm hc).comp_injective hinj).of_nonneg_of_le
      (fun n => (ht n).nonneg fun m => hF0 _) fun n => (htle n).trans (hcw n)
  have hFs : Summable F := by
    rw [summable_prod_of_nonneg hF0]
    exact ⟨fun n => (ht n).summable, hsumt.congr fun n => ((ht n).tsum_eq).symm⟩
  refine ⟨hFs, ?_⟩
  change ∑' j, F j ≤ _
  rw [hFs.tsum_prod' fun n => (ht n).summable]
  calc ∑' n, ∑' m, F (n, m) = ∑' n, t n := tsum_congr fun n => (ht n).tsum_eq
    _ ≤ countConst c := Summable.tsum_le_tsum_of_inj _ hinj (fun m _ => cwTerm_nonneg c m)
        (fun n => (htle n).trans (hcw n)) hsumt (summable_cwTerm hc)

/-- The column sums are the row sums, by symmetry of `dscB`. -/
theorem counting_bound_col {c L : ℝ} (hc : 0 < c) (hL : 4 / 3 ≤ L) (j : Idx) :
    Summable (fun i : Idx => exp (-c * dscB (baseOf L i) (baseOf L j))) ∧
      ∑' i : Idx, exp (-c * dscB (baseOf L i) (baseOf L j)) ≤ countConst c := by
  simp_rw [dscB_comm _ (baseOf L j)]
  exact counting_bound hc hL j

/-- **Control**: at `c = 0` the counting bound fails, the row is not even summable. -/
theorem not_summable_counting_zero (L : ℝ) (i : Idx) :
    ¬ Summable (fun j : Idx => exp (-0 * dscB (baseOf L i) (baseOf L j))) := by
  simp only [neg_zero, zero_mul, exp_zero]
  intro h
  have := h.tendsto_cofinite_zero
  rw [tendsto_const_nhds_iff] at this
  exact one_ne_zero this


/-! ## Lipschitz bound in the scattering distance -/

/-- The scattering distance between points with `x > 0`:
`|1/x - 1/x'| + (|y₁ - y₁'| + |y₂ - y₂'|) / max x x'`. -/
def dsc (z z' : E3) : ℝ :=
  |1 / z 0 - 1 / z' 0| + (|z 1 - z' 1| + |z 2 - z' 2|) / max (z 0) (z' 0)

theorem bump_lipschitz {C : ℝ} (hC : ∀ t, |deriv bump t| ≤ C) (a b : ℝ) :
    |bump a - bump b| ≤ C * |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := bump) (s := univ)
    (fun x _ => (contDiff_bump (n := 1)).differentiable one_ne_zero x)
    (fun x _ => by rw [Real.norm_eq_abs]; exact hC x) convex_univ (mem_univ b) (mem_univ a)
  simpa [Real.norm_eq_abs] using h

theorem abs_mul3_sub_le {A B C A' B' C' : ℝ} (hB : |B| ≤ 1) (hC : |C| ≤ 1) (hB' : |B'| ≤ 1) :
    |A * B * C - A' * B' * C'| ≤ |A - A'| + |A'| * (|B - B'| + |C - C'|) := by
  have e : A * B * C - A' * B' * C' = (A - A') * (B * C) + A' * ((B - B') * C + B' * (C - C')) := by
    ring
  rw [e]
  have hBC : |B * C| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul hB hC (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have h2 : |(B - B') * C + B' * (C - C')| ≤ |B - B'| + |C - C'| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := abs_nonneg (B - B'); have := abs_nonneg (C - C')
    nlinarith [abs_nonneg C, abs_nonneg B']
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (A - A'), abs_mul A']
  exact add_le_add ((mul_le_mul_of_nonneg_left hBC (abs_nonneg _)).trans_eq (mul_one _))
    (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))

/-- One-sided form: the tangential difference measured at the second point. -/
theorem phiOf_sub_le_aux {L C : ℝ} (hL : 0 < L) (hC : ∀ t, |deriv bump t| ≤ C) (hC0 : 0 ≤ C)
    (j : Idx) {z z' : E3} (hz : 0 < z 0) (hz' : 0 < z' 0) :
    |phiOf L j z - phiOf L j z'| ≤
      C / L * (|1 / z 0 - 1 / z' 0| + (|z 1 - z' 1| + |z 2 - z' 2|) / z' 0) := by
  set k := (j.1 : ℝ) + 3
  have hk := three_le_idx j
  have hw := wk_pos hL hk
  simp only [phiOf, boxFun]
  refine (abs_mul3_sub_le (abs_yf_le _ _ _) (abs_yf_le _ _ _) (abs_yf_le _ _ _)).trans ?_
  have hA : |xf L k (z 0) - xf L k (z' 0)| ≤ C / L * |1 / z 0 - 1 / z' 0| := by
    refine (bump_lipschitz hC _ _).trans (le_of_eq ?_)
    rw [show 1 / (L * z 0) - k - (1 / (L * z' 0) - k) = (1 / z 0 - 1 / z' 0) / L by
      field_simp; ring, abs_div, abs_of_pos hL]; ring
  have hy : ∀ (m : ℤ) (a b : ℝ), |yf (wk L k) m a - yf (wk L k) m b| ≤ C / wk L k * |a - b| := by
    intro m a b
    refine (bump_lipschitz hC _ _).trans (le_of_eq ?_)
    rw [show a / wk L k - m - (b / wk L k - m) = (a - b) / wk L k by ring, abs_div,
      abs_of_pos hw]; ring
  have hy1 := hy j.2.1 (z 1) (z' 1)
  have hy2 := hy j.2.2 (z 2) (z' 2)
  have hdy0 : 0 ≤ |z 1 - z' 1| + |z 2 - z' 2| := by positivity
  have hrest : |xf L k (z' 0)| * (|yf (wk L k) j.2.1 (z 1) - yf (wk L k) j.2.1 (z' 1)| +
      |yf (wk L k) j.2.2 (z 2) - yf (wk L k) j.2.2 (z' 2)|) ≤
      C / L * ((|z 1 - z' 1| + |z 2 - z' 2|) / z' 0) := by
    by_cases h0 : xf L k (z' 0) = 0
    · rw [h0, abs_zero, zero_mul]; positivity
    obtain ⟨-, -, hhi⟩ := xf_ne_zero hL hk h0
    -- `1/w = 2k/3 ≤ k - 1 < 1/(L z₀')`
    have hwk : C / wk L k ≤ C / L * (1 / z' 0) := by
      rw [wk_eq hL (by linarith)]
      have h1 : L * (k - 1) < 1 / z' 0 := by
        rw [lt_div_iff₀ hz']; rw [lt_div_iff₀ (by nlinarith)] at hhi; linarith
      have h2 : 2 * k / 3 ≤ k - 1 := by linarith
      have key : 2 * k / 3 ≤ (1 / z' 0) / L := by
        rw [le_div_iff₀ hL]; nlinarith
      calc C / (3 / (2 * k)) = 2 * k / 3 * C := by field_simp
        _ ≤ (1 / z' 0) / L * C := mul_le_mul_of_nonneg_right key hC0
        _ = C / L * (1 / z' 0) := by ring
    calc |xf L k (z' 0)| * (|yf (wk L k) j.2.1 (z 1) - yf (wk L k) j.2.1 (z' 1)| +
          |yf (wk L k) j.2.2 (z 2) - yf (wk L k) j.2.2 (z' 2)|)
        ≤ 1 * (C / wk L k * |z 1 - z' 1| + C / wk L k * |z 2 - z' 2|) :=
          mul_le_mul (abs_xf_le _ _ _) (add_le_add hy1 hy2) (by positivity) zero_le_one
      _ = C / wk L k * (|z 1 - z' 1| + |z 2 - z' 2|) := by ring
      _ ≤ C / L * (1 / z' 0) * (|z 1 - z' 1| + |z 2 - z' 2|) :=
          mul_le_mul_of_nonneg_right hwk hdy0
      _ = C / L * ((|z 1 - z' 1| + |z 2 - z' 2|) / z' 0) := by ring
  calc _ ≤ C / L * |1 / z 0 - 1 / z' 0| + C / L * ((|z 1 - z' 1| + |z 2 - z' 2|) / z' 0) :=
        add_le_add hA hrest
    _ = _ := by ring

/-- **Lipschitz bound in the scattering distance**: `|φ_j z - φ_j z'| ≤ (C/L) dsc(z, z')`. -/
theorem phiOf_sub_le {L C : ℝ} (hL : 0 < L) (hC : ∀ t, |deriv bump t| ≤ C) (hC0 : 0 ≤ C)
    (j : Idx) {z z' : E3} (hz : 0 < z 0) (hz' : 0 < z' 0) :
    |phiOf L j z - phiOf L j z'| ≤ C / L * dsc z z' := by
  have h1 := phiOf_sub_le_aux hL hC hC0 j hz hz'
  have h2 := phiOf_sub_le_aux hL hC hC0 j hz' hz
  rw [abs_sub_comm] at h2
  simp only [abs_sub_comm (z' 1), abs_sub_comm (z' 2),
    abs_sub_comm (1 / z' 0)] at h2
  unfold dsc
  rcases le_total (z 0) (z' 0) with h | h
  · rw [max_eq_right h]; exact h1
  · rw [max_eq_left h]; exact h2


/-! ## 4a's family in explicit form, and the box Schur test on it -/

/-- **4a, explicit.** At `L = 4R/3` the family `phiOf L`, `baseOf L` of rung 4a has: `C²`
functions; squares summing to `1` on `0 < x < δ`; supports in the boxes of size `2R`; at most `63`
boxes through a point; scaled gradients `≤ C/R`; the Lipschitz bound `≤ (C/R) dsc`; and, for every
`c > 0`, row and column sums of `e^{-c · dsc(i, j)}` at most `C_W(c)`, independent of `R ≥ 1` and
`δ`. -/
theorem scatBoxPartition_explicit : ∃ C : ℝ, 0 < C ∧ ∀ R δ : ℝ, 1 ≤ R → δ * R ≤ 1 / 4 →
    (∀ j, ContDiff ℝ 2 (phiOf (4 * R / 3) j)) ∧
    (∀ z : E3, 0 < z 0 → z 0 < δ → HasSum (fun j => phiOf (4 * R / 3) j z ^ 2) 1) ∧
    (∀ j, tsupport (phiOf (4 * R / 3) j) ⊆ scatBox (baseOf (4 * R / 3) j) (2 * R)) ∧
    (∀ z : E3, {j | z ∈ scatBox (baseOf (4 * R / 3) j) (2 * R)}.encard ≤ 63) ∧
    (∀ j z, ‖scatGrad (baseOf (4 * R / 3) j) (phiOf (4 * R / 3) j) z‖ ≤ C / R) ∧
    (∀ j (z z' : E3), 0 < z 0 → 0 < z' 0 →
      |phiOf (4 * R / 3) j z - phiOf (4 * R / 3) j z'| ≤ C / R * dsc z z') ∧
    (∀ c, 0 < c → ∀ i, (Summable (fun j => exp (-c * dscB (baseOf (4 * R / 3) i)
        (baseOf (4 * R / 3) j))) ∧
      ∑' j, exp (-c * dscB (baseOf (4 * R / 3) i) (baseOf (4 * R / 3) j)) ≤ countConst c) ∧
      (Summable (fun j => exp (-c * dscB (baseOf (4 * R / 3) j) (baseOf (4 * R / 3) i))) ∧
      ∑' j, exp (-c * dscB (baseOf (4 * R / 3) j) (baseOf (4 * R / 3) i)) ≤ countConst c)) := by
  obtain ⟨Cb, hCb, hC⟩ := exists_deriv_bump_le
  refine ⟨7 / 3 * Cb, by positivity, fun R δ hR hδ => ?_⟩
  set L := 4 * R / 3 with hLdef
  have hL : 0 < L := by positivity
  have hL43 : 4 / 3 ≤ L := by rw [hLdef]; linarith
  have h2R : 2 * R = 3 * L / 2 := by rw [hLdef]; ring
  refine ⟨fun j => contDiff_boxFun hL (three_le_idx j) _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz hzδ
    apply hasSum_phiOf_sq hL
    rw [le_div_iff₀ (by positivity)]
    have : L * z 0 ≤ L * δ := mul_le_mul_of_nonneg_left hzδ.le hL.le
    rw [hLdef] at this ⊢
    nlinarith
  · intro j; rw [h2R]; exact tsupport_boxFun_subset hL (three_le_idx j) _ _
  · intro z; rw [h2R]; exact encard_boxes_le hL z
  · intro j z
    refine (norm_scatGrad_boxFun_le hL (three_le_idx j) hC _ _ z).trans (le_of_eq ?_)
    rw [hLdef]; field_simp; ring
  · intro j z z' hz hz'
    refine (phiOf_sub_le hL hC hCb.le j hz hz').trans ?_
    apply mul_le_mul_of_nonneg_right _ (by unfold dsc; positivity)
    rw [hLdef, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · intro c hc i
    exact ⟨counting_bound hc hL43 i, counting_bound_col hc hL43 i⟩

/-- **Rung 4g: the Whitney box Schur test.** For `R ≥ 1` and `c > 0`, let `w j` be the pieces
`φ_j u` with `∑ ‖w j‖² = S`, and `v i = ∑ⱼ T i j (w j)` (that is `φ_i T u = ∑ⱼ (φ_i T φ_j)(φ_j u)`)
with `‖T i j (w j)‖ ≤ A e^{-c · dsc(i, j)} ‖w j‖`, `dsc` the scattering distance between the
bases of 4a's boxes. Then `∑ᵢ ‖v i‖² ≤ (C_W(c) A)² S`, with `C_W(c)` depending on `c` only. -/
theorem whitney_box_schur {E : Type*} {G : Idx → Type*} [NormedAddCommGroup E]
    [∀ i, NormedAddCommGroup (G i)] {R c A S : ℝ} (hR : 1 ≤ R) (hc : 0 < c) (hA : 0 ≤ A)
    (T : ∀ i, Idx → E → G i) (w : Idx → E) (v : ∀ i, G i)
    (hw : HasSum (fun j => ‖w j‖ ^ 2) S)
    (hT : ∀ i j, ‖T i j (w j)‖ ≤
      A * exp (-c * dscB (baseOf (4 * R / 3) i) (baseOf (4 * R / 3) j)) * ‖w j‖)
    (hdec : ∀ i, HasSum (fun j => T i j (w j)) (v i)) :
    Summable (fun i => ‖v i‖ ^ 2) ∧ ∑' i, ‖v i‖ ^ 2 ≤ (countConst c * A) ^ 2 * S := by
  set L := 4 * R / 3
  have hL43 : 4 / 3 ≤ L := by simp only [L]; linarith
  set K : Idx → Idx → ℝ := fun i j => exp (-c * dscB (baseOf L i) (baseOf L j))
  have hK : ∀ i j, 0 ≤ K i j := fun i j => (exp_pos _).le
  have hrow := fun i => counting_bound hc hL43 i
  have hcol := fun j => counting_bound_col hc hL43 j
  have hCW : 0 < countConst c := by
    have h := (hrow (0, 0, 0)).1
    have hpos : 0 < ∑' j : Idx, K (0, 0, 0) j :=
      h.tsum_pos (fun j => hK _ _) (0, 0, 0) (exp_pos _)
    exact hpos.trans_le (hrow (0, 0, 0)).2
  have hS : ∀ j, ‖w j‖ ^ 2 ≤ S := fun j => hw.summable.le_tsum j (fun k _ => sq_nonneg _) |>.trans
    hw.tsum_eq.le
  have hKw : ∀ i, Summable fun j => K i j * ‖w j‖ := by
    intro i
    refine (((hrow i).1.mul_right ((1 + S) / 2))).of_nonneg_of_le
      (fun j => mul_nonneg (hK i j) (norm_nonneg _)) fun j => ?_
    apply mul_le_mul_of_nonneg_left _ (hK i j)
    nlinarith [sq_nonneg (‖w j‖ - 1), hS j]
  exact whitney_schur T w v hA hCW hK hrow hcol hw hKw hT hdec

end MathlibExt.Analysis.Scattering.WhitneyBoxSchur3D
