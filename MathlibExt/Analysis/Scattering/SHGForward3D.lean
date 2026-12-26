/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KerrMaxwellPropF3D
public import MathlibExt.Analysis.Scattering.SHGMaxwellStability3D

/-!
# Second-harmonic Maxwell, forward problem (rung R1): data, maps and the frozen interface

Rung R1 of the SHG line (`diffraction-tomography/shg/LEAN_PLAN.md`). This first part fixes the
**interface** that rungs R2 (uniqueness of small solutions) and R3 (Green identity, expansion,
polarization) build against:

* `SFwdData`: the wave number `k` with the two gaps (`1/8` at `k²`, `1/2` at `4k² = (2k)²`), the
  cutoff `chi`, the ω-data `V`, and the coefficients `a` (of `χ`) and `ao` (of `χo`).
* `LinvG`: the multiplier `L⁻¹` for a general gap `g` (Kerr's `LinvV` hard-codes `g = 1/2`),
  with bound `ckG g k = 4/g + 3/k²` (`= ck k` at `g = 1/2`).
* `U1`, `U2`, `F1`, `F2`, `PhiS` on `VC × VC`.
* `SRep`: what the coefficients represent on the box, as Kerr's `KRep`.
* The statements still to be proved in R1 are the named `Prop`s `NormPhiSSubLeStmt`,
  `ExistsSFwdDataStmt`, `Fn2F1EqStmt`, `Fn2F2EqStmt`; R1 replaces each by a theorem of the same
  name without the `Stmt` suffix and exactly this statement.

Kerr files are imported, never edited.
-/

@[expose] public section

noncomputable section

open Set Real
open scoped ComplexConjugate BigOperators

namespace MathlibExt.Analysis.Scattering.SHGForward3D

open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.KerrMaxwellForward3D
open MathlibExt.Analysis.Scattering.SHGMaxwellStability3D

/-! ### `L⁻¹` with a general gap -/

/-- `c(g, k) = 4/g + 3/k²`: column-sum bound of `Linv k n` when `||n|² − k²| ≥ g`. -/
def ckG (g k : ℝ) : ℝ := 4 / g + 3 / k ^ 2

lemma ckG_half (k : ℝ) : ckG (1 / 2) k = ck k := by unfold ckG ck; norm_num

lemma ckG_pos {g : ℝ} (hg : 0 < g) (k : ℝ) : 0 < ckG g k := by unfold ckG; positivity

lemma abs_LinvG_le {g k : ℝ} (hg0 : 0 < g) {n : Z3} (hg : g ≤ |sqn n - k ^ 2|) (l m : Fin 3) :
    |Linv k n l m| ≤ (if l = m then 1 / g else 0) + (1 / g + 1 / k ^ 2) := by
  have hα : |(sqn n - k ^ 2)⁻¹| ≤ 1 / g := by
    rw [abs_inv, one_div]
    exact inv_anti₀ hg0 hg
  have hβ : |-(k ^ 2)⁻¹ - (sqn n - k ^ 2)⁻¹| ≤ 1 / g + 1 / k ^ 2 := by
    calc |-(k ^ 2)⁻¹ - (sqn n - k ^ 2)⁻¹| ≤ |-(k ^ 2)⁻¹| + |(sqn n - k ^ 2)⁻¹| := abs_sub _ _
      _ ≤ 1 / k ^ 2 + 1 / g := by
          gcongr
          rw [abs_neg, abs_inv, abs_of_nonneg (sq_nonneg k), one_div]
      _ = 1 / g + 1 / k ^ 2 := by ring
  unfold Linv
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs
    · exact hα
    · simp
  · rw [abs_mul]
    calc |-(k ^ 2)⁻¹ - (sqn n - k ^ 2)⁻¹| * |(n l : ℝ) * n m / sqn n|
        ≤ (1 / g + 1 / k ^ 2) * 1 :=
          mul_le_mul hβ (abs_div_sqn_le n l m) (abs_nonneg _) (by positivity)
      _ = 1 / g + 1 / k ^ 2 := mul_one _

lemma abs_LinvG_le' {g k : ℝ} (hg0 : 0 < g) {n : Z3} (hg : g ≤ |sqn n - k ^ 2|) (l m : Fin 3) :
    |Linv k n l m| ≤ ckG g k := by
  refine (abs_LinvG_le hg0 hg l m).trans ?_
  have h1 : 0 ≤ 1 / k ^ 2 := by positivity
  have h2 : 0 ≤ 1 / g := by positivity
  have e1 : 4 / g = 4 * (1 / g) := by ring
  have e2 : 3 / k ^ 2 = 3 * (1 / k ^ 2) := by ring
  unfold ckG; rw [e1, e2]; split_ifs <;> linarith

lemma sum_abs_LinvG_le {g k : ℝ} (hg0 : 0 < g) {n : Z3} (hg : g ≤ |sqn n - k ^ 2|) (m : Fin 3) :
    ∑ l, |Linv k n l m| ≤ ckG g k := by
  calc ∑ l, |Linv k n l m| ≤ ∑ l, ((if l = m then 1 / g else 0) + (1 / g + 1 / k ^ 2)) :=
        Finset.sum_le_sum fun l _ => abs_LinvG_le hg0 hg l m
    _ = ckG g k := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ m]
        simp [ckG]; ring

/-- A wave number with a gap `g` from the PEC spectrum. -/
structure GapK where
  k : ℝ
  g : ℝ
  hk : 0 < k
  hg0 : 0 < g
  hgap : ∀ n : Z3, g ≤ |sqn n - k ^ 2|

lemma norm_LinvG_term_le (G : GapK) (x : VC) (l : Fin 3) (n : Z3) :
    ‖∑ m, (Linv G.k n l m : ℂ) * x m n‖ ≤ ckG G.g G.k * ∑ m, ‖x m n‖ := by
  calc ‖∑ m, (Linv G.k n l m : ℂ) * x m n‖ ≤ ∑ m, ‖(Linv G.k n l m : ℂ) * x m n‖ :=
        norm_sum_le _ _
    _ ≤ ∑ m, ckG G.g G.k * ‖x m n‖ := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_LinvG_le' G.hg0 (G.hgap n) l m) (norm_nonneg _)
    _ = ckG G.g G.k * ∑ m, ‖x m n‖ := by rw [Finset.mul_sum]

/-- The multiplier `(L⁻¹ x)ₗ(n) = Σₘ Linv(n)ₗₘ xₘ(n)` at a gapped wave number. -/
def LinvG (G : GapK) (x : VC) : VC :=
  WithLp.toLp 1 fun l => L1.mk (fun n => ∑ m, (Linv G.k n l m : ℂ) * x m n)
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_LinvG_term_le G x l)
      ((summable_sum_norm x).mul_left _))

lemma LinvG_apply (G : GapK) (x : VC) (l : Fin 3) (n : Z3) :
    LinvG G x l n = ∑ m, (Linv G.k n l m : ℂ) * x m n := rfl

/-! ### The data and the forward map -/

/-- The data of the two-channel contraction. `k² ∈ Z + odd/8` gives both gaps. -/
structure SFwdData where
  k : ℝ
  hk : 0 < k
  hgap1 : ∀ n : Z3, 1 / 8 ≤ |sqn n - k ^ 2|
  hgap2 : ∀ n : Z3, 1 / 2 ≤ |sqn n - (2 * k) ^ 2|
  chi : L1 Z3
  V : VC
  /-- coefficients of `χ` (2ω source) -/
  a : Fin 3 → Fin 3 → Fin 3 → L1 Z3
  /-- coefficients of `χo` (ω source) -/
  ao : Fin 3 → Fin 3 → Fin 3 → L1 Z3

variable (d : SFwdData)

/-- The ω channel, gap `1/8`. -/
def G1 : GapK := ⟨d.k, 1 / 8, d.hk, by norm_num, d.hgap1⟩

/-- The 2ω channel, wave number `2k`, gap `1/2`. -/
def G2 : GapK := ⟨2 * d.k, 1 / 2, by have := d.hk; positivity, by norm_num, d.hgap2⟩

/-- `χu₁ = χv + χ·a₁`. -/
def U1 (a₁ : VC) : VC := WithLp.toLp 1 fun j => d.V j + cvw2 d.chi (a₁ j)

/-- `χu₂ = χ·a₂` (zero 2ω data). -/
def U2 (a₂ : VC) : VC := WithLp.toLp 1 fun j => cvw2 d.chi (a₂ j)

/-- The ω source `2 χo(ū₁, u₂)`. -/
def F1 (a₁ a₂ : VC) : VC :=
  WithLp.toLp 1 fun i => (2 : ℂ) • ∑ j, ∑ l,
    cvw2 (d.ao i j l) (cvw2 (conjL (U1 d a₁ j)) (U2 d a₂ l))

/-- The 2ω source `χ(u₁, u₁)`. -/
def F2 (a₁ : VC) : VC :=
  WithLp.toLp 1 fun i => ∑ j, ∑ l, cvw2 (d.a i j l) (cvw2 (U1 d a₁ j) (U1 d a₁ l))

/-- `Φ(a₁, a₂) = (L_k⁻¹ RV F1, L_{2k}⁻¹ RV F2)`: the equations are `∇×∇×w − k²w = F`, so the sign
is `+` (Kerr's term sits on the left, hence its `−`). -/
def PhiS (p : VC × VC) : VC × VC :=
  (LinvG (G1 d) (RV (F1 d p.1 p.2)), LinvG (G2 d) (RV (F2 d p.1)))

/-- The constant of the Lipschitz bound. -/
def cPhiS : ℝ := 96 * (ckG (1 / 8) d.k + ckG (1 / 2) (2 * d.k))

/-- Representation of the data on `[−π, π]³` (as Kerr's `KRep`): every tensor entry vanishes
off `K`, the coefficient series sum to the entries on the box, the cutoff series is `1` on `K`
and the data series is `v` on `K`. -/
structure SRep (aK : ℝ) (χ χo : Tens) (v : VF) (d : SFwdData) : Prop where
  zero : ∀ i j l x, x ∉ cubeK aK → χ i j l x = 0
  zero_o : ∀ i j l x, x ∉ cubeK aK → χo i j l x = 0
  a_rep : ∀ i j l, ∀ x ∈ boxB, fn2 (d.a i j l) x = χ i j l x
  ao_rep : ∀ i j l, ∀ x ∈ boxB, fn2 (d.ao i j l) x = χo i j l x
  chi_one : ∀ x ∈ cubeK aK, fn2 d.chi x = 1
  V_rep : ∀ x ∈ cubeK aK, ∀ j, fn2 (d.V j) x = v x j

/-! ### The R1 statements (to be proved in R1 under the same names without `Stmt`) -/

/-- Lipschitz bound of `Φ` on the `s`-ball of the fields. -/
def NormPhiSSubLeStmt : Prop :=
  ∀ (d : SFwdData) {Λ cχ s : ℝ}, (∀ i j l, ‖d.a i j l‖ ≤ Λ) → (∀ i j l, ‖d.ao i j l‖ ≤ Λ) →
    ‖d.chi‖ ≤ cχ → ∀ p q : VC × VC,
    ‖U1 d p.1‖ ≤ s → ‖U2 d p.2‖ ≤ s → ‖U1 d q.1‖ ≤ s → ‖U2 d q.2‖ ≤ s →
      ‖PhiS d p - PhiS d q‖ ≤ cPhiS d * Λ * cχ * s * ‖p - q‖

/-- On the box, the ω source of the series is `2 χo(ū₁, u₂)` at `u₁ = v + w₁`, `u₂ = w₂`. -/
def Fn2F1EqStmt : Prop :=
  ∀ {aK : ℝ} {χ χo : Tens} {v : VF} {d : SFwdData}, SRep aK χ χo v d → ∀ (a₁ a₂ : VC) (i : Fin 3),
    ∀ z ∈ boxB, fn2 (F1 d a₁ a₂ i) z =
      (2 : ℂ) * tAct χo z (fun j => conj (v z j + wfunK a₁ z j)) (wfunK a₂ z) i

/-- On the box, the 2ω source of the series is `χ(u₁, u₁)` at `u₁ = v + w₁`. -/
def Fn2F2EqStmt : Prop :=
  ∀ {aK : ℝ} {χ χo : Tens} {v : VF} {d : SFwdData}, SRep aK χ χo v d → ∀ (a₁ : VC) (i : Fin 3),
    ∀ z ∈ boxB, fn2 (F2 d a₁ i) z = tAct χ z (v z + wfunK a₁ z) (v z + wfunK a₁ z) i

/-- The data of the contraction for tensors in `SClass a M`, `8k²` odd and `C⁴` data, with
Kerr's sizes `chiSizeK`, `dataSizeK` and `16 C_W |M|` for every coefficient. -/
def ExistsSFwdDataStmt : Prop :=
  ∀ {a M : ℝ}, 0 < a → a < π / 2 → ∀ {χ χo : Tens}, SClass a M χ → SClass a M χo →
    ∀ {k : ℝ}, 0 < k → (∃ m : ℤ, 8 * k ^ 2 = 2 * m + 1) → ∀ {v : VF}, ContDiff ℝ 4 v →
    ∃ d : SFwdData, d.k = k ∧ SRep a χ χo v d ∧ ‖d.chi‖ ≤ chiSizeK a ∧ ‖d.V‖ ≤ dataSizeK a v ∧
      (∀ i j l, ‖d.a i j l‖ ≤ 16 * CW * |M|) ∧ (∀ i j l, ‖d.ao i j l‖ ≤ 16 * CW * |M|)

/-! ## R1 proofs -/

section bounds

theorem norm_LinvG_le (G : GapK) (x : VC) : ‖LinvG G x‖ ≤ ckG G.g G.k * ‖x‖ := by
  have hrow : ∀ l, Summable fun n => ‖LinvG G x l n‖ := fun l => L1.summable _
  have hcol : ∀ m, Summable fun n => ‖x m n‖ := fun m => L1.summable _
  have key : ∀ n, ∑ l, ‖LinvG G x l n‖ ≤ ckG G.g G.k * ∑ m, ‖x m n‖ := by
    intro n
    calc ∑ l, ‖LinvG G x l n‖ ≤ ∑ l, ∑ m, |Linv G.k n l m| * ‖x m n‖ := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [LinvG_apply]
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          congr 1 with m
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = ∑ m, (∑ l, |Linv G.k n l m|) * ‖x m n‖ := by
          rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
      _ ≤ ∑ m, ckG G.g G.k * ‖x m n‖ :=
          Finset.sum_le_sum fun m _ =>
            mul_le_mul_of_nonneg_right (sum_abs_LinvG_le G.hg0 (G.hgap n) m) (norm_nonneg _)
      _ = ckG G.g G.k * ∑ m, ‖x m n‖ := by rw [Finset.mul_sum]
  rw [norm_VC, norm_VC]
  simp_rw [L1.norm_eq]
  rw [← Summable.tsum_finsetSum (fun l _ => hrow l), ← Summable.tsum_finsetSum (fun m _ => hcol m),
    ← tsum_mul_left]
  exact Summable.tsum_le_tsum key (summable_sum fun l _ => hrow l)
    ((summable_sum fun m _ => hcol m).mul_left _)

lemma LinvG_sub (G : GapK) (x y : VC) : LinvG G (x - y) = LinvG G x - LinvG G y := by
  ext1 l; ext n
  simp only [LinvG_apply, PiLp.sub_apply, lp.coeFn_sub, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib]

/-- The coefficientwise bilinear form `B(c; X, Y)ᵢ = Σⱼₗ cᵢⱼₗ Xⱼ Yₗ`. -/
def Bil (c : Fin 3 → Fin 3 → Fin 3 → L1 Z3) (X Y : VC) : VC :=
  WithLp.toLp 1 fun i => ∑ j, ∑ l, cvw2 (c i j l) (cvw2 (X j) (Y l))

lemma Bil_apply (c : Fin 3 → Fin 3 → Fin 3 → L1 Z3) (X Y : VC) (i : Fin 3) :
    Bil c X Y i = ∑ j, ∑ l, cvw2 (c i j l) (cvw2 (X j) (Y l)) := rfl

lemma Bil_sub_left (c : Fin 3 → Fin 3 → Fin 3 → L1 Z3) (X X' Y : VC) :
    Bil c (X - X') Y = Bil c X Y - Bil c X' Y := by
  ext1 i
  simp only [Bil_apply, PiLp.sub_apply, cvw2_sub_left, cvw2_sub_right, Finset.sum_sub_distrib]

lemma Bil_sub_right (c : Fin 3 → Fin 3 → Fin 3 → L1 Z3) (X Y Y' : VC) :
    Bil c X (Y - Y') = Bil c X Y - Bil c X Y' := by
  ext1 i
  simp only [Bil_apply, PiLp.sub_apply, cvw2_sub_right, Finset.sum_sub_distrib]

lemma norm_Bil_le {c : Fin 3 → Fin 3 → Fin 3 → L1 Z3} {Λ : ℝ} (hc : ∀ i j l, ‖c i j l‖ ≤ Λ)
    (X Y : VC) : ‖Bil c X Y‖ ≤ 3 * Λ * ‖X‖ * ‖Y‖ := by
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hc 0 0 0)
  have hi : ∀ i, ‖Bil c X Y i‖ ≤ Λ * ‖X‖ * ‖Y‖ := by
    intro i
    rw [Bil_apply]
    calc ‖∑ j, ∑ l, cvw2 (c i j l) (cvw2 (X j) (Y l))‖
        ≤ ∑ j, ∑ l, ‖cvw2 (c i j l) (cvw2 (X j) (Y l))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
      _ ≤ ∑ j, ∑ l, Λ * (‖X j‖ * ‖Y l‖) := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
          refine (norm_cvw2_le _ _).trans ?_
          exact mul_le_mul (hc i j l) (norm_cvw2_le _ _) (norm_nonneg _) hΛ
      _ = Λ * ‖X‖ * ‖Y‖ := by
          rw [norm_VC, norm_VC, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
          simp_rw [Finset.mul_sum]
  rw [norm_VC]
  calc ∑ i, ‖Bil c X Y i‖ ≤ ∑ _i : Fin 3, Λ * ‖X‖ * ‖Y‖ := Finset.sum_le_sum fun i _ => hi i
    _ = 3 * Λ * ‖X‖ * ‖Y‖ := by simp; ring

/-- Componentwise conjugation of the coefficient vector. -/
def conjV (X : VC) : VC := WithLp.toLp 1 fun j => conjL (X j)

lemma norm_conjV (X : VC) : ‖conjV X‖ = ‖X‖ := by
  rw [norm_VC, norm_VC]
  exact Finset.sum_congr rfl fun j _ => norm_conjL (X j)

lemma conjV_sub (X Y : VC) : conjV (X - Y) = conjV X - conjV Y := by
  ext1 j
  simp only [conjV, PiLp.sub_apply, conjL_sub]

lemma F1_eq (a₁ a₂ : VC) : F1 d a₁ a₂ = (2 : ℂ) • Bil d.ao (conjV (U1 d a₁)) (U2 d a₂) := by
  ext1 i
  rfl

lemma F2_eq (a₁ : VC) : F2 d a₁ = Bil d.a (U1 d a₁) (U1 d a₁) := by
  ext1 i
  rfl

lemma norm_U1_sub_le {cχ : ℝ} (hχ : ‖d.chi‖ ≤ cχ) (a b : VC) :
    ‖U1 d a - U1 d b‖ ≤ cχ * ‖a - b‖ := by
  rw [norm_VC, norm_VC, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [PiLp.sub_apply]
  change ‖(d.V j + cvw2 d.chi (a j)) - (d.V j + cvw2 d.chi (b j))‖ ≤ _
  rw [add_sub_add_left_eq_sub, ← cvw2_sub_right]
  exact (norm_cvw2_le _ _).trans (mul_le_mul_of_nonneg_right hχ (norm_nonneg _))

lemma norm_U2_sub_le {cχ : ℝ} (hχ : ‖d.chi‖ ≤ cχ) (a b : VC) :
    ‖U2 d a - U2 d b‖ ≤ cχ * ‖a - b‖ := by
  rw [norm_VC, norm_VC, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [PiLp.sub_apply]
  change ‖cvw2 d.chi (a j) - cvw2 d.chi (b j)‖ ≤ _
  rw [← cvw2_sub_right]
  exact (norm_cvw2_le _ _).trans (mul_le_mul_of_nonneg_right hχ (norm_nonneg _))

end bounds

theorem norm_PhiS_sub_le : NormPhiSSubLeStmt := by
  intro d Λ cχ s ha hao hχ p q hp1 hp2 hq1 hq2
  have hs : 0 ≤ s := (norm_nonneg _).trans hp1
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (ha 0 0 0)
  have hc : 0 ≤ cχ := (norm_nonneg _).trans hχ
  have hpq1 : ‖p.1 - q.1‖ ≤ ‖p - q‖ := by
    rw [← Prod.fst_sub]; exact norm_fst_le _
  have hpq2 : ‖p.2 - q.2‖ ≤ ‖p - q‖ := by
    rw [← Prod.snd_sub]; exact norm_snd_le _
  have hn := norm_nonneg (p - q)
  have c1 := ckG_pos (g := 1 / 8) (by norm_num) d.k
  have c2 := ckG_pos (g := 1 / 2) (by norm_num) (2 * d.k)
  -- channel 1
  have hF1 : ‖F1 d p.1 p.2 - F1 d q.1 q.2‖ ≤ 12 * Λ * cχ * s * ‖p - q‖ := by
    rw [F1_eq, F1_eq, ← smul_sub, norm_smul]
    have e : Bil d.ao (conjV (U1 d p.1)) (U2 d p.2) - Bil d.ao (conjV (U1 d q.1)) (U2 d q.2) =
        Bil d.ao (conjV (U1 d p.1 - U1 d q.1)) (U2 d p.2) +
          Bil d.ao (conjV (U1 d q.1)) (U2 d p.2 - U2 d q.2) := by
      rw [conjV_sub, Bil_sub_left, Bil_sub_right]; abel
    rw [e]
    have h1 := norm_Bil_le hao (conjV (U1 d p.1 - U1 d q.1)) (U2 d p.2)
    have h2 := norm_Bil_le hao (conjV (U1 d q.1)) (U2 d p.2 - U2 d q.2)
    rw [norm_conjV] at h1 h2
    have d1 := (norm_U1_sub_le d hχ p.1 q.1).trans (mul_le_mul_of_nonneg_left hpq1 hc)
    have d2 := (norm_U2_sub_le d hχ p.2 q.2).trans (mul_le_mul_of_nonneg_left hpq2 hc)
    have : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [this]
    calc 2 * ‖Bil d.ao (conjV (U1 d p.1 - U1 d q.1)) (U2 d p.2) +
          Bil d.ao (conjV (U1 d q.1)) (U2 d p.2 - U2 d q.2)‖
        ≤ 2 * (3 * Λ * ‖U1 d p.1 - U1 d q.1‖ * ‖U2 d p.2‖ +
            3 * Λ * ‖U1 d q.1‖ * ‖U2 d p.2 - U2 d q.2‖) := by
          gcongr
          exact (norm_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ 2 * (3 * Λ * (cχ * ‖p - q‖) * s + 3 * Λ * s * (cχ * ‖p - q‖)) := by
          gcongr
      _ = 12 * Λ * cχ * s * ‖p - q‖ := by ring
  -- channel 2
  have hF2 : ‖F2 d p.1 - F2 d q.1‖ ≤ 6 * Λ * cχ * s * ‖p - q‖ := by
    rw [F2_eq, F2_eq]
    have e : Bil d.a (U1 d p.1) (U1 d p.1) - Bil d.a (U1 d q.1) (U1 d q.1) =
        Bil d.a (U1 d p.1 - U1 d q.1) (U1 d p.1) + Bil d.a (U1 d q.1) (U1 d p.1 - U1 d q.1) := by
      rw [Bil_sub_left, Bil_sub_right]; abel
    rw [e]
    have h1 := norm_Bil_le ha (U1 d p.1 - U1 d q.1) (U1 d p.1)
    have h2 := norm_Bil_le ha (U1 d q.1) (U1 d p.1 - U1 d q.1)
    have d1 := (norm_U1_sub_le d hχ p.1 q.1).trans (mul_le_mul_of_nonneg_left hpq1 hc)
    calc ‖Bil d.a (U1 d p.1 - U1 d q.1) (U1 d p.1) + Bil d.a (U1 d q.1) (U1 d p.1 - U1 d q.1)‖
        ≤ 3 * Λ * ‖U1 d p.1 - U1 d q.1‖ * ‖U1 d p.1‖ +
            3 * Λ * ‖U1 d q.1‖ * ‖U1 d p.1 - U1 d q.1‖ := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ 3 * Λ * (cχ * ‖p - q‖) * s + 3 * Λ * s * (cχ * ‖p - q‖) := by gcongr
      _ = 6 * Λ * cχ * s * ‖p - q‖ := by ring
  have hX : ‖(PhiS d p - PhiS d q).1‖ ≤ cPhiS d * Λ * cχ * s * ‖p - q‖ := by
    rw [Prod.fst_sub]
    change ‖LinvG (G1 d) (RV (F1 d p.1 p.2)) - LinvG (G1 d) (RV (F1 d q.1 q.2))‖ ≤ _
    rw [← LinvG_sub, ← RV_sub]
    refine (norm_LinvG_le _ _).trans ?_
    change ckG (1 / 8) d.k * _ ≤ _
    calc ckG (1 / 8) d.k * ‖RV (F1 d p.1 p.2 - F1 d q.1 q.2)‖
        ≤ ckG (1 / 8) d.k * (8 * (12 * Λ * cχ * s * ‖p - q‖)) := by
          gcongr
          exact (norm_RV_le _).trans (by gcongr)
      _ ≤ cPhiS d * Λ * cχ * s * ‖p - q‖ := by
          unfold cPhiS
          have : 0 ≤ Λ * cχ * s * ‖p - q‖ := by positivity
          nlinarith
  have hY : ‖(PhiS d p - PhiS d q).2‖ ≤ cPhiS d * Λ * cχ * s * ‖p - q‖ := by
    rw [Prod.snd_sub]
    change ‖LinvG (G2 d) (RV (F2 d p.1)) - LinvG (G2 d) (RV (F2 d q.1))‖ ≤ _
    rw [← LinvG_sub, ← RV_sub]
    refine (norm_LinvG_le _ _).trans ?_
    change ckG (1 / 2) (2 * d.k) * _ ≤ _
    calc ckG (1 / 2) (2 * d.k) * ‖RV (F2 d p.1 - F2 d q.1)‖
        ≤ ckG (1 / 2) (2 * d.k) * (8 * (6 * Λ * cχ * s * ‖p - q‖)) := by
          gcongr
          exact (norm_RV_le _).trans (by gcongr)
      _ ≤ cPhiS d * Λ * cχ * s * ‖p - q‖ := by
          unfold cPhiS
          have : 0 ≤ Λ * cχ * s * ‖p - q‖ := by positivity
          nlinarith
  rw [Prod.norm_def]
  exact max_le hX hY

/-! ### The link to the fields on the box -/

section link

lemma fn2_zero' (z : R3) : fn2 (0 : L1 Z3) z = 0 := by
  have h := fn2_smul 0 (0 : L1 Z3) z
  rwa [zero_smul, zero_mul] at h

lemma fn2_sum {ι : Type*} (t : Finset ι) (f : ι → L1 Z3) (z : R3) :
    fn2 (∑ i ∈ t, f i) z = ∑ i ∈ t, fn2 (f i) z := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [fn2_zero']
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, fn2_add, ih]

lemma fn2_U1 (a : VC) (j : Fin 3) (z : R3) :
    fn2 (U1 d a j) z = fn2 (d.V j) z + fn2 d.chi z * wfunK a z j := by
  change fn2 (d.V j + cvw2 d.chi (a j)) z = _
  rw [fn2_add, fn2_cvw2]; rfl

lemma fn2_U2 (a : VC) (j : Fin 3) (z : R3) :
    fn2 (U2 d a j) z = fn2 d.chi z * wfunK a z j := by
  change fn2 (cvw2 d.chi (a j)) z = _
  rw [fn2_cvw2]; rfl

lemma fn2_F2 (a₁ : VC) (i : Fin 3) (z : R3) :
    fn2 (F2 d a₁ i) z =
      ∑ j, ∑ l, fn2 (d.a i j l) z * (fn2 (U1 d a₁ j) z * fn2 (U1 d a₁ l) z) := by
  change fn2 (∑ j, ∑ l, cvw2 (d.a i j l) (cvw2 (U1 d a₁ j) (U1 d a₁ l))) z = _
  rw [fn2_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fn2_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fn2_cvw2, fn2_cvw2]

lemma fn2_F1 (a₁ a₂ : VC) (i : Fin 3) (z : R3) :
    fn2 (F1 d a₁ a₂ i) z = (2 : ℂ) *
      ∑ j, ∑ l, fn2 (d.ao i j l) z * (conj (fn2 (U1 d a₁ j) z) * fn2 (U2 d a₂ l) z) := by
  change fn2 ((2 : ℂ) • ∑ j, ∑ l, cvw2 (d.ao i j l) (cvw2 (conjL (U1 d a₁ j)) (U2 d a₂ l))) z = _
  rw [fn2_smul, fn2_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fn2_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fn2_cvw2, fn2_cvw2, fn2_conjL]

end link

theorem fn2_F2_eq : Fn2F2EqStmt := by
  intro aK χ χo v d hr a₁ i z hz
  rw [fn2_F2]
  simp only [tAct]
  by_cases hK : z ∈ cubeK aK
  · have hu : ∀ j, fn2 (U1 d a₁ j) z = (v z + wfunK a₁ z) j := fun j => by
      rw [fn2_U1, hr.V_rep z hK, hr.chi_one z hK, one_mul]; rfl
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hu, hu, hr.a_rep i j l z hz]; ring
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hr.a_rep i j l z hz, hr.zero i j l z hK]; simp

theorem fn2_F1_eq : Fn2F1EqStmt := by
  intro aK χ χo v d hr a₁ a₂ i z hz
  rw [fn2_F1]
  simp only [tAct]
  congr 1
  by_cases hK : z ∈ cubeK aK
  · have hu : ∀ j, fn2 (U1 d a₁ j) z = v z j + wfunK a₁ z j := fun j => by
      rw [fn2_U1, hr.V_rep z hK, hr.chi_one z hK, one_mul]
    have hw : ∀ j, fn2 (U2 d a₂ j) z = wfunK a₂ z j := fun j => by
      rw [fn2_U2, hr.chi_one z hK, one_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hu, hw, hr.ao_rep i j l z hz]; ring
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hr.ao_rep i j l z hz, hr.zero_o i j l z hK]; simp

/-! ### The data -/

/-- **Gap at `k²`.** If `8k²` is odd, then `||n|² − k²| ≥ 1/8`. -/
lemma eighth_le_abs_sqn_sub {k : ℝ} (hk : ∃ m : ℤ, 8 * k ^ 2 = 2 * m + 1) (n : Z3) :
    1 / 8 ≤ |sqn n - k ^ 2| := by
  obtain ⟨m, hm⟩ := hk
  obtain ⟨z, hz⟩ : ∃ z : ℤ, sqn n = z := ⟨∑ i, n i ^ 2, by simp [sqn]⟩
  have hw : (8 * z - 2 * m - 1 : ℤ) ≠ 0 := by omega
  have h1 : (1 : ℝ) ≤ |((8 * z - 2 * m - 1 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hw
  have e : ((8 * z - 2 * m - 1 : ℤ) : ℝ) = 8 * (sqn n - k ^ 2) := by
    push_cast; rw [hz]; linarith
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h1
  linarith

theorem exists_sFwdData : ExistsSFwdDataStmt := by
  intro a M ha ha2 χ χo hχ hχo k hk hk8 v hv
  have ha' : 0 < a / 2 := by linarith
  obtain ⟨cχ, hχrep, hχn⟩ := exists_wienerRepW2 ha' (contDiff_chiB ha ha2 (n := 4))
    (tsupport_chiB ha ha2)
  have hA : ∀ i j l, ∃ b : L1 Z3, (∀ x ∈ boxB, fn2 b x = χ i j l x) ∧ ‖b‖ ≤ 16 * CW * |M| :=
    fun i j l => by
      obtain ⟨b, hb, hbn⟩ := exists_wienerRepW2 ha (hχ.1 i j l).1 (hχ.1 i j l).2.1
      exact ⟨b, hb, hbn.trans (wSize2_le_of_kClass (hχ.1 i j l))⟩
  have hAo : ∀ i j l, ∃ b : L1 Z3, (∀ x ∈ boxB, fn2 b x = χo i j l x) ∧ ‖b‖ ≤ 16 * CW * |M| :=
    fun i j l => by
      obtain ⟨b, hb, hbn⟩ := exists_wienerRepW2 ha (hχo.1 i j l).1 (hχo.1 i j l).2.1
      exact ⟨b, hb, hbn.trans (wSize2_le_of_kClass (hχo.1 i j l))⟩
  choose A hArep hAn using hA
  choose Ao hAorep hAon using hAo
  have hVw : ∀ j, ∃ b : L1 Z3, (∀ x ∈ boxB, fn2 b x = ((chiB a x : ℂ) * v x j)) ∧
      ‖b‖ ≤ wSize2 (dRe a v j) + wSize2 (dIm a v j) := fun j => by
    have e1 : (fun x => ((chiB a x : ℂ) * v x j).re) = dRe a v j := by
      funext x; simp [dRe]
    have e2 : (fun x => ((chiB a x : ℂ) * v x j).im) = dIm a v j := by
      funext x; simp [dIm]
    have c1 : ContDiff ℝ 4 (dRe a v j) := (contDiff_chiB ha ha2).mul (contDiff_re_comp hv j)
    have c2 : ContDiff ℝ 4 (dIm a v j) := (contDiff_chiB ha ha2).mul (contDiff_im_comp hv j)
    have h := exists_wienerRepW2C ha' (g := fun x => (chiB a x : ℂ) * v x j)
      (by rw [e1]; exact c1) (by rw [e2]; exact c2)
      (by rw [e1]; exact tsupport_chi_mul_subset ha ha2 _)
      (by rw [e2]; exact tsupport_chi_mul_subset ha ha2 _)
    rw [e1, e2] at h
    exact h
  choose V hVrep hVn using hVw
  have hKB : cubeK a ⊆ boxB := cubeK_subset_boxB ha.le
  refine ⟨⟨k, hk, eighth_le_abs_sqn_sub hk8, half_le_abs_sqn_sub (twoK_half hk8), cχ,
    WithLp.toLp 1 V, A, Ao⟩, rfl, ?_, hχn, ?_, hAn, hAon⟩
  · exact
      { zero := fun i j l x hx =>
          image_eq_zero_of_notMem_tsupport fun h => hx ((hχ.1 i j l).2.1 h)
        zero_o := fun i j l x hx =>
          image_eq_zero_of_notMem_tsupport fun h => hx ((hχo.1 i j l).2.1 h)
        a_rep := hArep
        ao_rep := hAorep
        chi_one := fun x hx => by
          change fn2 cχ x = 1
          rw [hχrep x (hKB hx), chiB_one ha ha2 hx]; simp
        V_rep := fun x hx j => by
          change fn2 (V j) x = v x j
          rw [hVrep j x (hKB hx), chiB_one ha ha2 hx]; simp }
  · rw [norm_VC]
    exact Finset.sum_le_sum fun j _ => hVn j

/-! ### The fixed point -/

section fixedS

theorem isPEC_LinvG (G : GapK) {x : VC} (hx : IsPEC x) : IsPEC (LinvG G x) := by
  intro l t n
  simp only [LinvG_apply, hx _ t n, Linv_flipE, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  push_cast
  rw [← sg_sg_sgnEx l m t]
  ring

theorem isPEC_PhiS_fst (p : VC × VC) : IsPEC (PhiS d p).1 := isPEC_LinvG _ (isPEC_RV _)

theorem isPEC_PhiS_snd (p : VC × VC) : IsPEC (PhiS d p).2 := isPEC_LinvG _ (isPEC_RV _)

lemma norm_U1_le {cχ m : ℝ} (hχ : ‖d.chi‖ ≤ cχ) (hV : ‖d.V‖ ≤ m) (a : VC) :
    ‖U1 d a‖ ≤ m + cχ * ‖a‖ := by
  rw [norm_VC]
  calc ∑ j, ‖U1 d a j‖ ≤ ∑ j, (‖d.V j‖ + cχ * ‖a j‖) := by
        refine Finset.sum_le_sum fun j _ => ?_
        change ‖d.V j + cvw2 d.chi (a j)‖ ≤ _
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        exact (norm_cvw2_le _ _).trans (mul_le_mul_of_nonneg_right hχ (norm_nonneg _))
    _ = ‖d.V‖ + cχ * ‖a‖ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, norm_VC, norm_VC]
    _ ≤ m + cχ * ‖a‖ := by linarith

lemma norm_U2_le {cχ : ℝ} (hχ : ‖d.chi‖ ≤ cχ) (a : VC) : ‖U2 d a‖ ≤ cχ * ‖a‖ := by
  have h := norm_U2_sub_le d hχ a 0
  have e : U2 d 0 = 0 := by
    ext1 j; change cvw2 d.chi ((0 : VC) j) = 0
    rw [show (0 : VC) j = 0 from rfl]
    have := cvw2_sub_right d.chi 0 0
    simpa using this
  rwa [e, sub_zero, sub_zero] at h

/-- The ball sizes: `r₂ = 96 c(1/2, 2k) Λ m²` for the 2ω correction and
`r₁ = 96 c(1/8, k) Λ cχ m r₂`
for the ω correction (one order higher in `m`). -/
def r2S (Λ m : ℝ) : ℝ := 96 * ckG (1 / 2) (2 * d.k) * Λ * m ^ 2

def r1S (Λ cχ m : ℝ) : ℝ := 96 * ckG (1 / 8) d.k * Λ * cχ * m * r2S d Λ m

/-- **Prop. F_S (i), coefficient form.** If `‖χ̂_cut‖ ≤ cχ`, `‖V̂‖ ≤ m`, every coefficient is
`≤ Λ` and `cPhiS Λ cχ m ≤ 1/4`, then `Φ` has a fixed point with `‖a₁‖ ≤ r₁`, `‖a₂‖ ≤ r₂`. -/
theorem exists_fixedPoint_PhiS {cχ m Λ : ℝ} (hχ : ‖d.chi‖ ≤ cχ) (hV : ‖d.V‖ ≤ m)
    (ha : ∀ i j l, ‖d.a i j l‖ ≤ Λ) (hao : ∀ i j l, ‖d.ao i j l‖ ≤ Λ)
    (hsmall : cPhiS d * Λ * cχ * m ≤ 1 / 4) :
    ∃ p : VC × VC, ‖p.1‖ ≤ r1S d Λ cχ m ∧ ‖p.2‖ ≤ r2S d Λ m ∧ PhiS d p = p := by
  have hc0 : 0 ≤ cχ := (norm_nonneg _).trans hχ
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hV
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (ha 0 0 0)
  have c1 := ckG_pos (g := 1 / 8) (by norm_num) d.k
  have c2 := ckG_pos (g := 1 / 2) (by norm_num) (2 * d.k)
  set r₂ := r2S d Λ m with hr₂
  set r₁ := r1S d Λ cχ m with hr₁
  have hr₂0 : 0 ≤ r₂ := by rw [hr₂, r2S]; positivity
  have hr₁0 : 0 ≤ r₁ := by rw [hr₁, r1S]; positivity
  have hcP : cPhiS d = 96 * (ckG (1 / 8) d.k + ckG (1 / 2) (2 * d.k)) := rfl
  have hA1 : 96 * ckG (1 / 8) d.k * Λ * cχ * m ≤ 1 / 4 := by
    have : 0 ≤ 96 * ckG (1 / 2) (2 * d.k) * Λ * cχ * m := by positivity
    nlinarith
  have hA2 : 96 * ckG (1 / 2) (2 * d.k) * Λ * cχ * m ≤ 1 / 4 := by
    have : 0 ≤ 96 * ckG (1 / 8) d.k * Λ * cχ * m := by positivity
    nlinarith
  have hcr₂ : cχ * r₂ ≤ m / 4 := by
    have : cχ * r₂ = (96 * ckG (1 / 2) (2 * d.k) * Λ * cχ * m) * m := by rw [hr₂, r2S]; ring
    rw [this]; nlinarith
  have hcr₁ : cχ * r₁ ≤ m / 4 := by
    have : cχ * r₁ = (96 * ckG (1 / 8) d.k * Λ * cχ * m) * (cχ * r₂) := by
      rw [hr₁, r1S, hr₂]; ring
    rw [this]
    calc (96 * ckG (1 / 8) d.k * Λ * cχ * m) * (cχ * r₂) ≤ (1 / 4) * (m / 4) := by
          apply mul_le_mul hA1 hcr₂ (by positivity) (by norm_num)
      _ ≤ m / 4 := by nlinarith
  set S : Set (VC × VC) := {p | ‖p.1‖ ≤ r₁ ∧ ‖p.2‖ ≤ r₂} with hS
  have hSc : IsClosed S :=
    (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
      (isClosed_le (continuous_norm.comp continuous_snd) continuous_const)
  have hU1 : ∀ p ∈ S, ‖U1 d p.1‖ ≤ 2 * m := fun p hp =>
    (norm_U1_le d hχ hV p.1).trans (by nlinarith [hp.1, mul_le_mul_of_nonneg_left hp.1 hc0])
  have hU2 : ∀ p ∈ S, ‖U2 d p.2‖ ≤ cχ * r₂ := fun p hp =>
    (norm_U2_le d hχ p.2).trans (mul_le_mul_of_nonneg_left hp.2 hc0)
  have hU2' : ∀ p ∈ S, ‖U2 d p.2‖ ≤ 2 * m := fun p hp => (hU2 p hp).trans (by linarith)
  have hmaps : Set.MapsTo (PhiS d) S S := by
    intro p hp
    refine ⟨?_, ?_⟩
    · change ‖LinvG (G1 d) (RV (F1 d p.1 p.2))‖ ≤ r₁
      refine (norm_LinvG_le _ _).trans ?_
      change ckG (1 / 8) d.k * _ ≤ _
      have hF : ‖F1 d p.1 p.2‖ ≤ 6 * Λ * (2 * m) * (cχ * r₂) := by
        rw [F1_eq, norm_smul]
        have h := norm_Bil_le hao (conjV (U1 d p.1)) (U2 d p.2)
        rw [norm_conjV] at h
        have : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [this]
        calc 2 * ‖Bil d.ao (conjV (U1 d p.1)) (U2 d p.2)‖
            ≤ 2 * (3 * Λ * ‖U1 d p.1‖ * ‖U2 d p.2‖) := by gcongr
          _ ≤ 2 * (3 * Λ * (2 * m) * (cχ * r₂)) := by
              gcongr
              · exact hU1 p hp
              · exact hU2 p hp
          _ = 6 * Λ * (2 * m) * (cχ * r₂) := by ring
      calc ckG (1 / 8) d.k * ‖RV (F1 d p.1 p.2)‖
          ≤ ckG (1 / 8) d.k * (8 * (6 * Λ * (2 * m) * (cχ * r₂))) := by
            gcongr; exact (norm_RV_le _).trans (by gcongr)
        _ = r₁ := by rw [hr₁, r1S, ← hr₂]; ring
    · change ‖LinvG (G2 d) (RV (F2 d p.1))‖ ≤ r₂
      refine (norm_LinvG_le _ _).trans ?_
      change ckG (1 / 2) (2 * d.k) * _ ≤ _
      have hF : ‖F2 d p.1‖ ≤ 3 * Λ * (2 * m) * (2 * m) := by
        rw [F2_eq]
        refine (norm_Bil_le ha _ _).trans ?_
        gcongr
        · exact hU1 p hp
        · exact hU1 p hp
      calc ckG (1 / 2) (2 * d.k) * ‖RV (F2 d p.1)‖
          ≤ ckG (1 / 2) (2 * d.k) * (8 * (3 * Λ * (2 * m) * (2 * m))) := by
            gcongr; exact (norm_RV_le _).trans (by gcongr)
        _ = r₂ := by rw [hr₂, r2S]; ring
  have hK : cPhiS d * Λ * cχ * (2 * m) ≤ 1 / 2 := by linarith
  have hcon : ContractingWith (1 / 2 : NNReal) (hmaps.restrict (PhiS d) S S) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simp only [Set.MapsTo.val_restrict_apply, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    calc ‖PhiS d x - PhiS d y‖ ≤ cPhiS d * Λ * cχ * (2 * m) * ‖(x : VC × VC) - y‖ :=
          norm_PhiS_sub_le d ha hao hχ x y (hU1 x x.2) (hU2' x x.2) (hU1 y y.2) (hU2' y y.2)
      _ ≤ 1 / 2 * ‖(x : VC × VC) - y‖ := by gcongr
  have h0 : ((0 : VC × VC)) ∈ S := ⟨by simpa using hr₁0, by simpa using hr₂0⟩
  obtain ⟨p, hpS, hfix, -⟩ := hcon.exists_fixedPoint' hSc.isComplete hmaps h0 (edist_ne_top _ _)
  exact ⟨p, hpS.1, hpS.2, hfix⟩

end fixedS

/-! ### From the fixed point to a small solution -/

section link2

lemma gap_neG (G : GapK) (n : Z3) : sqn n - G.k ^ 2 ≠ 0 := by
  intro h
  have := G.hgap n
  rw [h, abs_zero] at this
  linarith [G.hg0]

lemma Lsym_mul_Linv_CG (G : GapK) (n : Z3) (l p : Fin 3) :
    ∑ m, (Lsym G.k n l m : ℂ) * (Linv G.k n m p : ℂ) = if l = p then 1 else 0 := by
  have h := congrArg (fun r : ℝ => (r : ℂ)) (Lsym_mul_Linv G.hk.ne' (gap_neG G n) l p)
  norm_num at h
  rw [h]
  split_ifs <;> simp

lemma Lsym_sum_of_LinvG (G : GapK) {a x : VC} (h : a = LinvG G x) (n : Z3) (l : Fin 3) :
    ∑ m, (Lsym G.k n l m : ℂ) * uw2 (a m) n = uw2 (x l) n := by
  have hm : ∀ m, a m n = ∑ p, (Linv G.k n m p : ℂ) * x p n := fun m => by
    rw [h, LinvG_apply]
  simp only [uw2_apply, hm]
  have h0 := Lsym_mul_Linv_CG G n l 0
  have h1 := Lsym_mul_Linv_CG G n l 1
  have h2 := Lsym_mul_Linv_CG G n l 2
  simp only [Fin.sum_univ_three] at h0 h1 h2 ⊢
  have hw : (wt2 n : ℂ) ≠ 0 := by exact_mod_cast (wt2_pos n).ne'
  field_simp
  fin_cases l <;> simp at h0 h1 h2 ⊢ <;>
    linear_combination (x 0 n) * h0 + (x 1 n) * h1 + (x 2 n) * h2

/-- `(∇×∇×w − k²w)ₗ = Fₗ` on `Q` for `w` with coefficients `L⁻¹ RV F`, when `Fₗ` vanishes
off `K`. -/
theorem curl_of_LinvG (G : GapK) {a F : VC} (h : a = LinvG G (RV F)) {aK : ℝ} (haK : 0 < aK)
    (l : Fin 3) (hF : ∀ x ∈ boxB, x ∉ cubeK aK → fn2 (F l) x = 0) {z : R3} (hz : z ∈ cubeQ) :
    curlG (curlG (wfunK a)) z l - ((G.k ^ 2 : ℝ) : ℂ) * wfunK a z l = fn2 (F l) z := by
  rw [curlG_curlG_wfunK]
  simp_rw [Lsym_sum_of_LinvG G h]
  rw [← fn2, RV_apply, fn2_Rm_of_vanish haK l _ hF hz]

lemma tAct_eq_zero_of {χ : Tens} {x : R3} (h : ∀ i j l, χ i j l x = 0) (A B : Fin 3 → ℂ) :
    tAct χ x A B = 0 := by
  funext i; simp [tAct, h]

end link2

/-- **Prop. F_S, conditional on the representation.** A fixed point of `Φ` gives a small solution
`u₁ = v + w₁`, `u₂ = w₂` of the second-harmonic system with the sharp sizes
`‖u₁ − v‖_{W²,𝒫} ≤ r₁ = O(m³)` and `‖u₂‖_{W²,𝒫} ≤ r₂ = O(m²)`. -/
theorem exists_isSmallSolS_of_rep {aK : ℝ} (haK : 0 < aK) {χ χo : Tens} {v : VF} {d : SFwdData}
    (hr : SRep aK χ χo v d) (hv : IsMaxData d.k v) {cχ m Λ : ℝ}
    (hχ : ‖d.chi‖ ≤ cχ) (hV : ‖d.V‖ ≤ m)
    (ha : ∀ i j l, ‖d.a i j l‖ ≤ Λ) (hao : ∀ i j l, ‖d.ao i j l‖ ≤ Λ)
    (hsmall : cPhiS d * Λ * cχ * m ≤ 1 / 4) :
    ∃ u₁ u₂ : VF, IsSmallSolS χ χo d.k (max (r1S d Λ cχ m) (r2S d Λ m)) v u₁ u₂ ∧
      W2PNormLe (fun x => u₁ x - v x) (r1S d Λ cχ m) ∧ W2PNormLe u₂ (r2S d Λ m) := by
  obtain ⟨p, hp1, hp2, hfix⟩ := exists_fixedPoint_PhiS d hχ hV ha hao hsmall
  have hfix1 : p.1 = LinvG (G1 d) (RV (F1 d p.1 p.2)) := by
    conv_lhs => rw [← hfix]
    rfl
  have hfix2 : p.2 = LinvG (G2 d) (RV (F2 d p.1)) := by
    conv_lhs => rw [← hfix]
    rfl
  have hpec1 : IsPEC p.1 := hfix1 ▸ isPEC_LinvG _ (isPEC_RV _)
  have hpec2 : IsPEC p.2 := hfix2 ▸ isPEC_LinvG _ (isPEC_RV _)
  set w₁ := wfunK p.1
  set w₂ := wfunK p.2
  have hF1 : ∀ l, ∀ x ∈ boxB, x ∉ cubeK aK → fn2 (F1 d p.1 p.2 l) x = 0 := fun l x hx hK => by
    rw [fn2_F1_eq hr p.1 p.2 l x hx, tAct_eq_zero_of (fun i j l => hr.zero_o i j l x hK)]
    simp
  have hF2 : ∀ l, ∀ x ∈ boxB, x ∉ cubeK aK → fn2 (F2 d p.1 l) x = 0 := fun l x hx hK => by
    rw [fn2_F2_eq hr p.1 l x hx, tAct_eq_zero_of (fun i j l => hr.zero i j l x hK)]
    rfl
  have e1 : (fun x => (v + w₁) x - v x) = w₁ := by funext x; simp
  refine ⟨v + w₁, w₂, ⟨((hv.1.of_le (by norm_num)).add (contDiff_wfunK _)).contDiffOn,
    (contDiff_wfunK _).contDiffOn, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro z hz
    rw [curlW_curlW_eq _ hz, curlG_curlG_add (hv.1.of_le (by norm_num)) (contDiff_wfunK _)]
    funext l
    have h1 := congrFun (hv.2 z) l
    have h2 := curl_of_LinvG (G1 d) hfix1 haK l (hF1 l) hz
    rw [fn2_F1_eq hr p.1 p.2 l z (mem_boxB_of_mem_cubeQ hz)] at h2
    change curlG (curlG w₁) z l - ((d.k ^ 2 : ℝ) : ℂ) * w₁ z l = _ at h2
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination h1 + h2
  · intro z hz
    rw [curlW_curlW_eq _ hz]
    funext l
    have h2 := curl_of_LinvG (G2 d) hfix2 haK l (hF2 l) hz
    rw [fn2_F2_eq hr p.1 l z (mem_boxB_of_mem_cubeQ hz)] at h2
    change curlG (curlG w₂) z l - (((2 * d.k) ^ 2 : ℝ) : ℂ) * w₂ z l = _ at h2
    have e : (((2 * d.k) ^ 2 : ℝ) : ℂ) = ((4 * d.k ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e] at h2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
    rw [h2]; rfl
  · intro x _ i hi j hij
    refine ⟨?_, wfunK_eq_zero_of_face hpec2 hij hi⟩
    simp [w₁, wfunK_eq_zero_of_face hpec1 hij hi]
  · rw [e1]; exact w2PNormLe_mono (w2PNormLe_wfunK hpec1) (hp1.trans (le_max_left _ _))
  · exact w2PNormLe_mono (w2PNormLe_wfunK hpec2) (hp2.trans (le_max_right _ _))
  · rw [e1]; exact w2PNormLe_mono (w2PNormLe_wfunK hpec1) hp1
  · exact w2PNormLe_mono (w2PNormLe_wfunK hpec2) hp2

/-! ### Prop. F_S, Wiener form -/

/-- `cPhiS`, `r₁`, `r₂` as functions of the wave number. -/
def cPhiK (k : ℝ) : ℝ := 96 * (ckG (1 / 8) k + ckG (1 / 2) (2 * k))

def r2K (k Λ m : ℝ) : ℝ := 96 * ckG (1 / 2) (2 * k) * Λ * m ^ 2

def r1K (k Λ cχ m : ℝ) : ℝ := 96 * ckG (1 / 8) k * Λ * cχ * m * r2K k Λ m

/-- **Prop. F_S (forward problem), Wiener form.** For `χ, χo ∈ SClass a M`, `8k²` odd and `C⁴`
Maxwell data `v` with `cPhiK k · 16 C_W |M| · C_χ · m(v) ≤ 1/4`, there is a small solution with
`‖u₁ − v‖ ≤ r₁ = O(m(v)³)` and `‖u₂‖ ≤ r₂ = O(m(v)²)`. -/
theorem exists_isSmallSolS_wiener {a M : ℝ} (ha : 0 < a) (ha2 : a < π / 2) {χ χo : Tens}
    (hχ : SClass a M χ) (hχo : SClass a M χo) {k : ℝ} (hk : 0 < k)
    (hk8 : ∃ m : ℤ, 8 * k ^ 2 = 2 * m + 1) {v : VF} (hv : IsMaxData k v)
    (hsmall : cPhiK k * (16 * CW * |M|) * chiSizeK a * dataSizeK a v ≤ 1 / 4) :
    ∃ u₁ u₂ : VF,
      IsSmallSolS χ χo k (max (r1K k (16 * CW * |M|) (chiSizeK a) (dataSizeK a v))
        (r2K k (16 * CW * |M|) (dataSizeK a v))) v u₁ u₂ ∧
      W2PNormLe (fun x => u₁ x - v x) (r1K k (16 * CW * |M|) (chiSizeK a) (dataSizeK a v)) ∧
      W2PNormLe u₂ (r2K k (16 * CW * |M|) (dataSizeK a v)) := by
  obtain ⟨d, rfl, hr, hχn, hVn, han, haon⟩ := exists_sFwdData ha ha2 hχ hχo hk hk8 hv.1
  exact exists_isSmallSolS_of_rep ha hr hv hχn hVn han haon hsmall

/-- **Existence with sizes for `C⁴` data** (the body of R2's `SExistSize a M k r C`, shg/r23/
INTERFACE.md): there are `r > 0` and `C ≥ 0` such that for `‖v‖_{C⁴(Q̄)} ≤ ρ ≤ r` there is a
small solution with `‖u₁ − v‖, ‖u₂‖ ≤ Cρ²` and `‖u₁ − v‖ ≤ Cρ³`. -/
theorem exists_sExistSize {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {k : ℝ} (hk : 0 < k)
    (hk8 : ∃ m : ℤ, 8 * k ^ 2 = 2 * m + 1) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ r →
        ∀ χ χo : Tens, SClass a M χ → SClass a M χo → ∀ v : VF, IsMaxData k v → C4LeV v ρ →
          ∃ u₁ u₂ : VF, IsSmallSolS χ χo k (C * ρ ^ 2) v u₁ u₂ ∧
            W2PNormLe (fun x => u₁ x - v x) (C * ρ ^ 3) := by
  obtain ⟨Cd, hCd0, hCd⟩ := exists_dataSizeK_le ha ha2
  set Λ := 16 * CW * |M| with hΛ
  set cχ := chiSizeK a with hcχ
  have hΛ0 : 0 ≤ Λ := by have := CW_nonneg; positivity
  have hc0 : 0 ≤ cχ := wSize2_nonneg _
  have c1 := ckG_pos (g := 1 / 8) (by norm_num) k
  have c2 := ckG_pos (g := 1 / 2) (by norm_num) (2 * k)
  have hP : 0 ≤ cPhiK k := by unfold cPhiK; positivity
  set L := cPhiK k * Λ * cχ with hL
  have hL0 : 0 ≤ L := by positivity
  set r := min 1 (1 / (4 * (L * Cd + 1))) with hr
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hr2 : r ≤ 1 / (4 * (L * Cd + 1)) := min_le_right _ _
  set A := 96 * ckG (1 / 2) (2 * k) * Λ with hA
  set B := 96 * ckG (1 / 8) k * Λ * cχ with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  refine ⟨r, A * Cd ^ 2 + B * Cd * (A * Cd ^ 2), hr0, by positivity, ?_⟩
  intro ρ hρ hρr χ χo hχ hχo v hv hvρ
  have hm := hCd v ρ hv.1 hvρ
  have hm0 : 0 ≤ dataSizeK a v :=
    Finset.sum_nonneg fun _ _ => add_nonneg (wSize2_nonneg _) (wSize2_nonneg _)
  have hρ1 : ρ ≤ 1 := hρr.trans hr1
  have hsm : cPhiK k * Λ * cχ * dataSizeK a v ≤ 1 / 4 := by
    have h1 : L * dataSizeK a v ≤ L * (Cd * ρ) := mul_le_mul_of_nonneg_left hm hL0
    have h2 : L * (Cd * ρ) ≤ (L * Cd + 1) * r := by
      have : L * Cd * ρ ≤ L * Cd * r := mul_le_mul_of_nonneg_left hρr (by positivity)
      nlinarith
    have h3 : (L * Cd + 1) * r ≤ 1 / 4 := by
      have hpos : 0 < 4 * (L * Cd + 1) := by positivity
      calc (L * Cd + 1) * r ≤ (L * Cd + 1) * (1 / (4 * (L * Cd + 1))) :=
            mul_le_mul_of_nonneg_left hr2 (by positivity)
        _ = 1 / 4 := by field_simp
    have : cPhiK k * Λ * cχ * dataSizeK a v = L * dataSizeK a v := by rw [hL]
    linarith
  obtain ⟨u₁, u₂, hS, h1, h2⟩ := exists_isSmallSolS_wiener ha ha2 hχ hχo hk hk8 hv hsm
  have hr2K : r2K k Λ (dataSizeK a v) ≤ A * Cd ^ 2 * ρ ^ 2 := by
    have : r2K k Λ (dataSizeK a v) = A * dataSizeK a v ^ 2 := by rw [r2K, hA]
    rw [this]
    calc A * dataSizeK a v ^ 2 ≤ A * (Cd * ρ) ^ 2 := by gcongr
      _ = A * Cd ^ 2 * ρ ^ 2 := by ring
  have hr1K : r1K k Λ cχ (dataSizeK a v) ≤ B * Cd * (A * Cd ^ 2) * ρ ^ 3 := by
    have : r1K k Λ cχ (dataSizeK a v) = B * dataSizeK a v * r2K k Λ (dataSizeK a v) := by
      rw [r1K, hB]
    rw [this]
    calc B * dataSizeK a v * r2K k Λ (dataSizeK a v) ≤ B * (Cd * ρ) * (A * Cd ^ 2 * ρ ^ 2) := by
          have : 0 ≤ r2K k Λ (dataSizeK a v) := by rw [r2K]; positivity
          gcongr
      _ = B * Cd * (A * Cd ^ 2) * ρ ^ 3 := by ring
  have hp3 : ρ ^ 3 ≤ ρ ^ 2 := by
    have : ρ ^ 3 = ρ ^ 2 * ρ := by ring
    rw [this]; exact mul_le_of_le_one_right (by positivity) hρ1
  have hX : B * Cd * (A * Cd ^ 2) * ρ ^ 3 ≤ (A * Cd ^ 2 + B * Cd * (A * Cd ^ 2)) * ρ ^ 3 := by
    have : 0 ≤ A * Cd ^ 2 * ρ ^ 3 := by positivity
    nlinarith
  have hY : (A * Cd ^ 2 + B * Cd * (A * Cd ^ 2)) * ρ ^ 3 ≤
      (A * Cd ^ 2 + B * Cd * (A * Cd ^ 2)) * ρ ^ 2 :=
    mul_le_mul_of_nonneg_left hp3 (by positivity)
  have hZ : A * Cd ^ 2 * ρ ^ 2 ≤ (A * Cd ^ 2 + B * Cd * (A * Cd ^ 2)) * ρ ^ 2 := by
    have : 0 ≤ B * Cd * (A * Cd ^ 2) * ρ ^ 2 := by positivity
    nlinarith
  have b1 : W2PNormLe (fun x => u₁ x - v x) ((A * Cd ^ 2 + B * Cd * (A * Cd ^ 2)) * ρ ^ 3) :=
    w2PNormLe_mono h1 (hr1K.trans hX)
  refine ⟨u₁, u₂, ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1,
    w2PNormLe_mono b1 hY, w2PNormLe_mono h2 (hr2K.trans hZ)⟩, b1⟩

end MathlibExt.Analysis.Scattering.SHGForward3D
