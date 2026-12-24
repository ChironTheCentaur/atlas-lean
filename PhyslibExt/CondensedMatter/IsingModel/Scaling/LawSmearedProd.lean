/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSmearedField

/-!
# Products of Smeared Fields in `Lᵖ`

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:odd`: the moved outer vector is the class of a *product* of smeared fields, a
local `L⁴` variable. Every smeared field has all moments, so products are handled by Hölder with
equal exponents (`‖f g‖_r ≤ ‖f‖_{2r} ‖g‖_{2r}`), by induction on the number of factors:

* `AllLp μ f`, `AllLpConv μ F f`: membership in, and convergence in, every `Lᵖ`, `p ∈ ℕ`;
* `allLp_prod`, `allLpConv_prod`: finite products preserve both;
* `allLpConv_smeared`: the family coordinates `x_{j_n}` converge to the smeared field in every
  `Lᵖ`, at rate `K A p 2^{-n}`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.LawL4

open Filter Topology MeasureTheory Set
open scoped ENNReal

/-! ## Hölder with equal exponents -/

section Holder

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

theorem holderTriple_two_mul (r : ℕ) (hr : 1 ≤ r) :
    ENNReal.HolderTriple ((2 * r : ℕ) : ℝ≥0∞) ((2 * r : ℕ) : ℝ≥0∞) (r : ℝ≥0∞) where
  inv_add_inv_eq_inv := by
    have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- **Hölder with equal exponents**: `‖f g‖_r ≤ ‖f‖_{2r} ‖g‖_{2r}`. -/
theorem eLpNorm_mul_le_two {r : ℕ} (hr : 1 ≤ r) (f g : α → ℝ) :
    eLpNorm (fun x => f x * g x) r μ ≤
      eLpNorm f ((2 * r : ℕ) : ℝ≥0∞) μ * eLpNorm g ((2 * r : ℕ) : ℝ≥0∞) μ := by
  haveI := holderTriple_two_mul r hr
  have hr0 : (0 : ℝ≥0∞) < r := by exact_mod_cast (by omega : 0 < r)
  have h := eLpNorm_smul_le_mul_eLpNorm_of_pos (μ := μ) (φ := f) (f := g)
    (p := ((2 * r : ℕ) : ℝ≥0∞)) (q := ((2 * r : ℕ) : ℝ≥0∞)) (r := (r : ℝ≥0∞)) hr0
  exact h

/-- Every natural moment is finite. -/
def AllLp (f : α → ℝ) : Prop := ∀ q : ℕ, MemLp f q μ

/-- Convergence in every natural `Lᵖ`, `p ≥ 1`. -/
def AllLpConv (F : ℕ → α → ℝ) (f : α → ℝ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → Tendsto (fun n => eLpNorm (fun x => F n x - f x) q μ) atTop (𝓝 0)

variable {μ}

theorem AllLp.aestronglyMeasurable {f : α → ℝ} (hf : AllLp μ f) : AEStronglyMeasurable f μ :=
  (hf 1).aestronglyMeasurable

theorem AllLp.mul {f g : α → ℝ} (hf : AllLp μ f) (hg : AllLp μ g) :
    AllLp μ fun x => f x * g x := by
  intro q
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [Nat.cast_zero]
    exact memLp_zero_iff_aestronglyMeasurable.2
      (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  refine memLp_iff.2 ((eLpNorm_mul_le_two μ hq f g).trans_lt ?_)
  exact ENNReal.mul_lt_top (memLp_iff.1 (hf _)) (memLp_iff.1 (hg _))

theorem allLp_one [IsFiniteMeasure μ] : AllLp μ fun _ : α => (1 : ℝ) := fun _ => memLp_const 1

/-- The `ENNReal` limit used twice below. -/
theorem tendsto_bound {X Y : ℕ → ℝ≥0∞} {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞)
    (hX : Tendsto X atTop (𝓝 0)) (hY : Tendsto Y atTop (𝓝 0)) :
    Tendsto (fun n => X n * (Y n + b) + a * Y n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => X n * (Y n + b)) atTop (𝓝 (0 * (0 + b))) :=
    ENNReal.Tendsto.mul hX (Or.inr (by simpa using hb)) (hY.add tendsto_const_nhds)
      (Or.inr ENNReal.zero_ne_top)
  have h2 : Tendsto (fun n => a * Y n) atTop (𝓝 (a * 0)) :=
    ENNReal.Tendsto.const_mul hY (Or.inr ha)
  simpa using h1.add h2

/-- **Two factors**: convergence in every `Lᵖ` is preserved by products. -/
theorem AllLpConv.mul {F G : ℕ → α → ℝ} {f g : α → ℝ} (hf : AllLp μ f) (hg : AllLp μ g)
    (hG : ∀ n, AllLp μ (G n)) (hFf : AllLpConv μ F f) (hGg : AllLpConv μ G g) :
    AllLpConv μ (fun n x => F n x * G n x) (fun x => f x * g x) := by
  intro q hq
  have h2q : 1 ≤ 2 * q := by omega
  set X : ℕ → ℝ≥0∞ := fun n => eLpNorm (fun x => F n x - f x) ((2 * q : ℕ) : ℝ≥0∞) μ
  set Y : ℕ → ℝ≥0∞ := fun n => eLpNorm (fun x => G n x - g x) ((2 * q : ℕ) : ℝ≥0∞) μ
  have hq1 : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast hq
  have hbd : ∀ n, eLpNorm (fun x => F n x * G n x - f x * g x) q μ ≤
      X n * (Y n + eLpNorm g ((2 * q : ℕ) : ℝ≥0∞) μ) +
        eLpNorm f ((2 * q : ℕ) : ℝ≥0∞) μ * Y n := by
    intro n
    have he : (fun x => F n x * G n x - f x * g x) =
        (fun x => (F n x - f x) * G n x) + fun x => f x * (G n x - g x) := by
      funext x; simp only [Pi.add_apply]; ring
    rw [he]
    refine (eLpNorm_add_le hq1).trans (add_le_add ?_ ?_)
    · refine (eLpNorm_mul_le_two μ hq _ _).trans (mul_le_mul_right ?_ _)
      have hsplit : G n = (fun x => G n x - g x) + g := by funext x; simp
      calc eLpNorm (G n) ((2 * q : ℕ) : ℝ≥0∞) μ
          = eLpNorm ((fun x => G n x - g x) + g) ((2 * q : ℕ) : ℝ≥0∞) μ := by rw [← hsplit]
        _ ≤ Y n + eLpNorm g ((2 * q : ℕ) : ℝ≥0∞) μ :=
            eLpNorm_add_le (by exact_mod_cast h2q)
    · exact eLpNorm_mul_le_two μ hq _ _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_bound (memLp_iff.1 (hf _)).ne (memLp_iff.1 (hg _)).ne (hFf _ h2q) (hGg _ h2q))
    (fun n => bot_le) hbd

/-- **Finite products** preserve membership in every `Lᵖ`. -/
theorem allLp_prod [IsFiniteMeasure μ] {m : ℕ} {f : Fin m → α → ℝ} (hf : ∀ i, AllLp μ (f i)) :
    AllLp μ fun x => ∏ i, f i x := by
  induction m with
  | zero => simpa using (allLp_one (μ := μ))
  | succ m ih =>
    simp only [Fin.prod_univ_succ]
    exact (hf 0).mul (ih fun i => hf i.succ)

/-- **Finite products** preserve convergence in every `Lᵖ`. -/
theorem allLpConv_prod [IsFiniteMeasure μ] {m : ℕ} {F : ℕ → Fin m → α → ℝ} {f : Fin m → α → ℝ}
    (hf : ∀ i, AllLp μ (f i)) (hF : ∀ n i, AllLp μ (F n i))
    (hFf : ∀ i, AllLpConv μ (fun n => F n i) (f i)) :
    AllLpConv μ (fun n x => ∏ i, F n i x) fun x => ∏ i, f i x := by
  induction m with
  | zero => intro q _; simp
  | succ m ih =>
    simp only [Fin.prod_univ_succ]
    exact AllLpConv.mul (hf 0) (allLp_prod fun i => hf i.succ)
      (fun n => allLp_prod fun i => hF n i.succ) (hFf 0)
      (ih (fun i => hf i.succ) (fun n i => hF n i.succ) fun i => hFf i.succ)

end Holder

/-! ## Smeared fields and their products on the limit law -/

section Field

open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.LawPairing
open StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection

variable {d : ℕ} {T : TestFamily d} {hd : 2 < d} {Rs : SiteReflection d} {ρ : RealReflection Rs}

/-- **A supported-dense test family**: every continuous test supported in `[-A, A]^d` and in the
closed positive half is a uniform limit (on all of `ℝ^d`) of family tests of box radius `A` that are
supported in their box and in the positive half. -/
def IsSuppDense (T : TestFamily d) (ρ : RealReflection Rs) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∀ g : (Fin d → ℝ) → ℝ, Continuous g → (∀ z, g z ≠ 0 → 0 ≤ ρ.L z) →
    SupportedIn (A : ℝ) g → ∀ ε : ℝ, 0 < ε → ∃ j, T.A j = A ∧
      (∀ z, T.f j z ≠ 0 → 0 ≤ ρ.L z) ∧ SupportedIn (A : ℝ) (T.f j) ∧ ∀ z, |T.f j z - g z| ≤ ε

variable (T hd) in
theorem allLp_eval (j : ℕ) : AllLp (isingLaw T hd : Measure (ℕ → ℝ)) fun x : ℕ → ℝ => x j :=
  memLp_eval T hd j

theorem allLp_smeared (hT : T.IsBoxDense ρ) {A : ℕ} (hA : 1 ≤ A) {g : (Fin d → ℝ) → ℝ}
    (hg : Continuous g) (hs : ∀ z, g z ≠ 0 → 0 ≤ ρ.L z) :
    AllLp (isingLaw T hd : Measure (ℕ → ℝ)) (smeared hT hA hg hs) :=
  memLp_smeared hT hA hg hs

/-- **Any approximating index sequence converges to the smeared field in every `Lᵖ`.** -/
theorem allLpConv_smeared (hT : T.IsBoxDense ρ) {A : ℕ} (hA : 1 ≤ A) {g : (Fin d → ℝ) → ℝ}
    (hg : Continuous g) (hs : ∀ z, g z ≠ 0 → 0 ≤ ρ.L z) {j : ℕ → ℕ} (hjA : ∀ n, T.A (j n) = A)
    {ε : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hj : ∀ n, ∀ z ∈ Law.cube d A, |T.f (j n) z - g z| ≤ ε n) :
    AllLpConv (isingLaw T hd : Measure (ℕ → ℝ)) (fun n x => x (j n)) (smeared hT hA hg hs) := by
  intro q hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h := fun n =>
    ENNReal.ofReal (momK d A q * ε n)) ?_ (fun n => bot_le)
    (fun n => eLpNorm_sub_smeared_le hT hA hg hs (hjA n) (hε0 n) (hj n) hq)
  have := (ENNReal.continuous_ofReal.tendsto _).comp (hε.const_mul (momK d A q))
  simpa [Function.comp_def] using this

/-- The product `∏ X(g_i)` of smeared fields. -/
noncomputable def smearedProd (hT : T.IsBoxDense ρ) {k : ℕ} {A : Fin k → ℕ} (hA : ∀ i, 1 ≤ A i)
    {g : Fin k → (Fin d → ℝ) → ℝ} (hg : ∀ i, Continuous (g i))
    (hs : ∀ i z, g i z ≠ 0 → 0 ≤ ρ.L z) (x : ℕ → ℝ) : ℝ :=
  ∏ i, smeared hT (hA i) (hg i) (hs i) x

theorem allLp_smearedProd (hT : T.IsBoxDense ρ) {k : ℕ} {A : Fin k → ℕ} (hA : ∀ i, 1 ≤ A i)
    {g : Fin k → (Fin d → ℝ) → ℝ} (hg : ∀ i, Continuous (g i))
    (hs : ∀ i z, g i z ≠ 0 → 0 ≤ ρ.L z) :
    AllLp (isingLaw T hd : Measure (ℕ → ℝ)) (smearedProd hT hA hg hs) :=
  allLp_prod fun i => allLp_smeared hT (hA i) (hg i) (hs i)

/-- The complex `L⁴` class of the product of smeared fields. -/
noncomputable def smearedProdL4 (hT : T.IsBoxDense ρ) {k : ℕ} {A : Fin k → ℕ}
    (hA : ∀ i, 1 ≤ A i) {g : Fin k → (Fin d → ℝ) → ℝ} (hg : ∀ i, Continuous (g i))
    (hs : ∀ i z, g i z ≠ 0 → 0 ≤ ρ.L z) : Lp ℂ 4 (isingLaw T hd : Measure (ℕ → ℝ)) :=
  ((allLp_smearedProd hT hA hg hs 4).ofReal (K := ℂ)).toLp _

theorem coeFn_smearedProdL4 (hT : T.IsBoxDense ρ) {k : ℕ} {A : Fin k → ℕ}
    (hA : ∀ i, 1 ≤ A i) {g : Fin k → (Fin d → ℝ) → ℝ} (hg : ∀ i, Continuous (g i))
    (hs : ∀ i z, g i z ≠ 0 → 0 ≤ ρ.L z) :
    (smearedProdL4 (hd := hd) hT hA hg hs : (ℕ → ℝ) → ℂ) =ᵐ[(isingLaw T hd : Measure (ℕ → ℝ))]
      fun x => (smearedProd hT hA hg hs x : ℂ) :=
  MemLp.coeFn_toLp ((allLp_smearedProd hT hA hg hs 4).ofReal (K := ℂ))

variable (T hd) in
theorem memLp_monoFun_four {k : ℕ} (j : Fin k → ℕ) :
    MemLp (monoFun j) 4 (isingLaw T hd : Measure (ℕ → ℝ)) :=
  (allLp_prod (μ := (isingLaw T hd : Measure (ℕ → ℝ))) (f := fun i x => x (j i))
    (fun i => allLp_eval T hd (j i)) 4).ofReal (K := ℂ)

/-- **The product of smeared fields is approximated by family monomials** (`MonoApprox`), for a
supported-dense family: tests `g_i` supported in their boxes `A_i` and in the positive half. -/
theorem exists_monoApprox_smearedProd (hT : T.IsBoxDense ρ) (hTs : IsSuppDense T ρ) {k : ℕ}
    {A : Fin k → ℕ} (hA : ∀ i, 1 ≤ A i) {g : Fin k → (Fin d → ℝ) → ℝ}
    (hg : ∀ i, Continuous (g i)) (hs : ∀ i z, g i z ≠ 0 → 0 ≤ ρ.L z)
    (hsupp : ∀ i, SupportedIn (A i : ℝ) (g i)) {M : ℝ} (hM : ∀ i z, |g i z| ≤ M) :
    Nonempty (MonoApprox T hd id (smearedProdL4 hT hA hg hs) g A) := by
  have hch : ∀ i n, ∃ j, T.A j = A i ∧ (∀ z, T.f j z ≠ 0 → 0 ≤ ρ.L z) ∧
      SupportedIn (A i : ℝ) (T.f j) ∧ ∀ z, |T.f j z - g i z| ≤ (1 / 2 : ℝ) ^ n := fun i n =>
    hTs (A i) (hA i) (g i) (hg i) (hs i) (hsupp i) _ (by positivity)
  choose j hjA hjs hjsupp hjε using hch
  set J : ℕ → Fin k → ℕ := fun n i => j i n
  have hconv : AllLpConv (isingLaw T hd : Measure (ℕ → ℝ)) (fun n x => ∏ i, x (J n i))
      (smearedProd hT hA hg hs) :=
    allLpConv_prod (fun i => allLp_smeared hT (hA i) (hg i) (hs i))
      (fun n i => allLp_eval T hd (J n i))
      (fun i => allLpConv_smeared hT (hA i) (hg i) (hs i) (hjA i) (fun n => by positivity)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        (fun n z _ => hjε i n z))
  refine ⟨{
    j := J
    v := fun n => (memLp_monoFun_four T hd (J n)).toLp _
    hv := fun n => MemLp.coeFn_toLp _
    lim := ?_
    supp_own := fun n i => by simp only [id, J, hjA i n]; exact hjsupp i n
    supp_R := fun n i => hjsupp i n
    Mb := M + 1
    bound := fun n i z => by
      have h1 := hjε i n z
      have h2 := hM i z
      have h3 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have := abs_sub_abs_le_abs_sub (T.f (j i n) z) (g i z)
      simp only [id, J]
      linarith
    unif := fun ε hε => ?_ }⟩
  · rw [smearedProdL4, Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    refine (hconv 4 (by norm_num)).congr fun n => ?_
    refine eLpNorm_congr_norm_ae
      (((allLp_prod fun i => allLp_eval T hd (J n i)).aestronglyMeasurable).sub
        (allLp_smearedProd hT hA hg hs).aestronglyMeasurable)
      ((memLp_monoFun_four T hd (J n)).aestronglyMeasurable.sub
        ((allLp_smearedProd hT hA hg hs 4).ofReal (K := ℂ)).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, monoFun, smearedProd]
    erw [← Complex.ofReal_sub, Complex.norm_real]
    simp
  · obtain ⟨N, hN⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).eventually (gt_mem_nhds hε) |>.exists_forall_of_atTop
    filter_upwards [eventually_ge_atTop N] with n hn i z
    simp only [id, J]
    exact (hjε i n z).trans (hN n hn).le

end Field

end StatMech.Ising.Scaling.LawL4
