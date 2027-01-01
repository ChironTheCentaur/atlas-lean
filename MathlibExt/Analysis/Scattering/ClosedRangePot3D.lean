/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatPoincare3D
public import MathlibExt.Analysis.Scattering.PotentialsDensity3D

/-!
# Closed range of the conjugated symmetric gradient (tensor rigidity, rung 3d)

Let `ch` be a scattering chart. Its test one-forms are the fields of `ScatChart.IsTestField`
(smooth, compact support inside the region): the SAME class from which `ScatChart.potSpace` is
built. `graph F r` is the set of pairs `([v], [dsF v])` in `L2F1 r × L2F r`, `v` a test one-form;
it is a submodule (`dsF` is linear, `dsF_add_smul`). `Dom F r` is its closure, the closure of the
test one-forms in the graph norm.

Assume the scattering Poincaré estimate (rung 3b) on test one-forms,
`∫ ‖v‖² dμ_r ≤ C² ∫ ‖dsF v‖² dμ_r` (`PoincareHyp`). Then:

* `dom_bound`: `‖a‖ ≤ C ‖b‖` for every `(a, b) ∈ Dom`;
* `potSpace_eq_map` (headline): `potSpace F r = snd '' Dom`, i.e. the closed extension of `dsF`
  to `Dom` has range exactly `potSpace`, and this range is closed (`isClosed_range_sndD`);
* `Q`: a continuous linear map `potSpace → L2F1` with `(Q p, p) ∈ Dom` and `‖Q p‖ ≤ C ‖p‖`
  (`Q_mem`, `norm_Q_le`, `Q_unique`), so the potential projection is `P_pot = dsF ∘ Q`
  (`potProj_eq_dsF_Q`);
* `solProj_eq`: `solProj = id - P_pot` (the `μ_r`-orthogonal projection off the potentials);
* `solProj_weak`, `solProj_weak_dom`: `δ_F (solProj f) = 0` weakly, where `δ_F` is the
  `μ_r`-adjoint of the true `dsF`: `∫ ⟪dsF v, solProj f⟫ dμ_r = 0` for every test one-form `v`;
  `solProj_weak_adj`: for a `C¹` representative `u` this is `∫ ⟪v, dsFAdj u⟫ dμ_r = 0`.

On #1686's polar cap chart, `polar_closed_range` gives all of this with `C = 10 / F` for every
`F ≥ F₀` (3b's `polar_scat_poincare`).

**The gradient bound (REVIEW_OPEN_1740 F2).** Rung 3c-glob (`polar_korn_partition`) holds only
where 4a's boxes cover: `x ≤ ξ` on the support, `136 R ξ ≤ 1`. `polar_grad_bound` combines it
with 3b: for test one-forms with `x ≤ ξ` on their support,
`∫ ρ |∇_V v|² ≤ K ∫ ρ |dsF v|²`, with
`K = 4·36Λ + (2·36Λ (9(F + 3G)² + 378 (B/R)²) + 378 (B/R)²)·100/F²`.
`polar_grad_cauchy` is the same bound for differences, so the frame gradient extends continuously
to the graph-norm closure of those fields, with norm `≤ √K ‖p‖`; when the whole region lies in
`{x ≤ ξ}` (`Ω₂ ⊆ {x < 1/(136 R)}`) that closure is `Dom`.

**Controls.** `potSpace_eq_map` uses `PoincareHyp` (dropping it breaks the proof; see the gate),
and `ScatPoincare3D.poincare_fails_at_zero` shows that the hypothesis is not automatic (it fails
at `F = 0`). `closedRange_needs_bound` is the abstract mechanism; `diag_not_closed` is the planted
operator: on `ℓ²` the diagonal multiplier `x ↦ (x_n / (n + 1))` has a closed graph but a range
that is not closed, so closedness genuinely comes from the lower bound.

No mathematical novelty is claimed. The closed-range argument follows P. Stefanov, G. Uhlmann,
A. Vasy (J. Anal. Math. 136 (2018), arXiv:1410.5145, §3–4) and G. Uhlmann, A. Vasy (Invent. Math.
205 (2016)).
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real ComplexConjugate
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace MathlibExt.Analysis.Scattering.ClosedRangePot3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D

/-! ## The abstract mechanism: a lower bound on a closed graph gives a closed range -/

section Abstract

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- The second projection restricted to a submodule of `X × Y`. -/
def sndOn (D : Submodule ℂ (X × Y)) : D →L[ℂ] Y :=
  (ContinuousLinearMap.snd ℂ X Y).comp D.subtypeL

omit [CompleteSpace X] [CompleteSpace Y] in
lemma sndOn_apply (D : Submodule ℂ (X × Y)) (x : D) : sndOn D x = (x : X × Y).2 := rfl

/-- **Closed range from a lower bound.** If `D ⊆ X × Y` is closed and `‖a‖ ≤ C ‖b‖` on `D`, the
second projection of `D` is closed. -/
theorem closedRange_needs_bound (D : Submodule ℂ (X × Y)) (hD : IsClosed (D : Set (X × Y)))
    {C : ℝ} (hb : ∀ x ∈ D, ‖x.1‖ ≤ C * ‖x.2‖) : IsClosed (Set.range (sndOn D)) := by
  have : CompleteSpace D := hD.completeSpace_coe
  have hK : ∀ x : D, ‖x‖ ≤ (max C 1).toNNReal * ‖sndOn D x‖ := fun x => by
    rw [Real.coe_toNNReal _ (le_max_of_le_right zero_le_one), sndOn_apply]
    change ‖(x : X × Y)‖ ≤ _
    rw [Prod.norm_def]
    have h2 := norm_nonneg (x : X × Y).2
    refine max_le ((hb x x.2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h2)) ?_
    exact le_mul_of_one_le_left h2 (le_max_right _ _)
  exact ((sndOn D).antilipschitz_of_bound hK).isClosed_range (sndOn D).uniformContinuous

omit [CompleteSpace X] [CompleteSpace Y] in
/-- The range of `sndOn D` is the image of `D` under the second projection. -/
lemma range_sndOn (D : Submodule ℂ (X × Y)) :
    Set.range (sndOn D) = (D.map (LinearMap.snd ℂ X Y) : Set Y) := by
  ext y
  simp only [Set.mem_range, SetLike.mem_coe, Submodule.mem_map, sndOn_apply, LinearMap.snd_apply,
    Subtype.exists, exists_prop]

end Abstract

/-! ## The planted operator: a bounded multiplier whose range is not closed -/

section Planted

/-- The diagonal multiplier `x ↦ (x_n / (n + 1))` on sequences. -/
def diagFun (x : ℕ → ℂ) (n : ℕ) : ℂ := x n / ((n : ℂ) + 1)

lemma natSucc_ne_zero (n : ℕ) : ((n : ℂ) + 1) ≠ 0 := by
  rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring]
  exact_mod_cast Nat.succ_ne_zero n

lemma norm_natSucc (n : ℕ) : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
  rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- The multiplier is bounded (norm `≤ 1`), so its graph is closed. -/
lemma norm_diagFun_le (x : ℕ → ℂ) (n : ℕ) : ‖diagFun x n‖ ≤ ‖x n‖ := by
  rw [diagFun, norm_div, norm_natSucc]
  exact div_le_self (norm_nonneg _) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])

/-- The target vector `(1 / (n + 1))`. -/
def harm (n : ℕ) : ℂ := 1 / ((n : ℂ) + 1)

lemma summable_harm_sq : Summable fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
  have := (Real.summable_one_div_nat_pow.2 one_lt_two).comp_injective Nat.succ_injective
  simpa [Function.comp_def, Nat.cast_succ] using this

lemma norm_harm_sq (n : ℕ) : ‖harm n‖ ^ 2 = 1 / ((n : ℝ) + 1) ^ 2 := by
  rw [harm, norm_div, norm_one, norm_natSucc, div_pow, one_pow]

/-- The truncation `1_{n < M}`. -/
def trunc (M n : ℕ) : ℂ := if n < M then 1 else 0

lemma memℓp_trunc (M : ℕ) : Memℓp (trunc M) 2 := by
  refine memℓp_gen (summable_of_ne_finset_zero (s := Finset.range M) fun n hn => ?_)
  have : ¬ n < M := by simpa using hn
  simp [trunc, this]

/-- **The planted control (non-closed range).** `harm` is not `diagFun x` for any `x ∈ ℓ²` (it
would be the constant `1`), but it is an `ℓ²`-limit of `diagFun` of the truncations. So the range
of the bounded multiplier `diagFun` on `ℓ²` is not closed: without a lower bound
`‖x‖ ≤ C ‖diagFun x‖`, closedness fails, which is why `closedRange_needs_bound` needs one. -/
theorem diag_not_closed :
    (¬ ∃ x : ℕ → ℂ, Memℓp x 2 ∧ diagFun x = harm) ∧
    ∀ ε > 0, ∃ M : ℕ, ∑' n, ‖diagFun (trunc M) n - harm n‖ ^ 2 < ε := by
  refine ⟨fun ⟨x, hm, hx⟩ => ?_, fun ε hε => ?_⟩
  · have h1 : ∀ n, x n = 1 := fun n => by
      have := congrFun hx n
      simp only [diagFun, harm] at this
      rwa [div_left_inj₀ (natSucc_ne_zero n)] at this
    have hs := hm.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simp only [h1, norm_one, Real.one_rpow] at hs
    exact one_ne_zero ((summable_const_iff _).1 hs)
  · set f : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) ^ 2
    have hterm : ∀ M n, ‖diagFun (trunc M) n - harm n‖ ^ 2 = if n < M then 0 else f n := by
      intro M n
      by_cases h : n < M
      · simp [trunc, h, diagFun, harm]
      · simp only [trunc, h, ite_false, diagFun, zero_div, zero_sub, norm_neg, norm_harm_sq, f]
    obtain ⟨M, hM⟩ := ((tendsto_sum_nat_add f).eventually (gt_mem_nhds hε)).exists_forall_of_atTop
    refine ⟨M, ?_⟩
    have hg : Summable fun n => if n < M then (0 : ℝ) else f n :=
      summable_harm_sq.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
        fun n => by split_ifs <;> first | exact le_rfl | positivity
    have hsplit := hg.sum_add_tsum_nat_add M
    have h0 : ∑ i ∈ Finset.range M, (if i < M then (0 : ℝ) else f i) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [Finset.mem_range.1 hi]
    have hshift : ∀ k, (if k + M < M then (0 : ℝ) else f (k + M)) = f (k + M) := fun k => by simp
    simp only [hterm]
    rw [← hsplit, h0, zero_add]
    simp only [hshift]
    exact hM M le_rfl

end Planted


/-! ## Linearity of `dsF` on test one-forms -/

variable (ch : ScatChart)

lemma toSym6_add_smul (T₁ T₂ : Fin 3 → Fin 3 → ℂ) (c : ℂ) :
    toSym6 (fun i j => T₁ i j + c * T₂ i j) = toSym6 T₁ + c • toSym6 T₂ := by
  refine PiLp.ext fun k => ?_
  simp only [toSym6, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma isTestField_zero : ch.IsTestField 0 :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

lemma isTestField_add_smul {v u : E3 → Vec3C} (hv : ch.IsTestField v) (hu : ch.IsTestField u)
    (c : ℂ) : ch.IsTestField (v + c • u) := by
  refine ⟨hv.1.add (hu.1.const_smul c), hv.2.1.add (hu.2.1.smul_left (f := fun _ => c)), ?_⟩
  refine (tsupport_add v (c • u)).trans (union_subset hv.2.2 ?_)
  exact (tsupport_smul_subset_right (fun _ => c) u).trans hu.2.2

/-- **`dsF` is linear on test one-forms** (pointwise, everywhere). -/
theorem dsF_add_smul (F : ℝ) {v u : E3 → Vec3C} (hv : ch.IsTestField v) (hu : ch.IsTestField u)
    (c : ℂ) (z : E3) : ch.dsF F (v + c • u) z = ch.dsF F v z + c • ch.dsF F u z := by
  set e : E3 → ℂ := fun y => ((rexp (F / ch.x y) : ℝ) : ℂ) with he
  have hd : ∀ k, (fun y => (e y • (v + c • u) y : Vec3C) k) =
      fun y => (e y • v y : Vec3C) k + c * (e y • u y : Vec3C) k := fun k => by
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_add, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  have dv : ∀ k, Differentiable ℝ fun y => (e y • v y : Vec3C) k := fun k =>
    (ch.contDiff_conjField F hv k).differentiable one_ne_zero
  have du : ∀ k, Differentiable ℝ fun y => (e y • u y : Vec3C) k := fun k =>
    (ch.contDiff_conjField F hu k).differentiable one_ne_zero
  have hfd : ∀ i j, ch.frameD (fun y => e y • (v + c • u) y) z i j =
      ch.frameD (fun y => e y • v y) z i j + c * ch.frameD (fun y => e y • u y) z i j := by
    intro i j
    simp only [ScatChart.frameD]
    have hh : HasFDerivAt (fun y => (e y • v y : Vec3C) j + c * (e y • u y : Vec3C) j)
        (fderiv ℝ (fun y => (e y • v y : Vec3C) j) z +
          c • fderiv ℝ (fun y => (e y • u y : Vec3C) j) z) z :=
      (dv j z).hasFDerivAt.add ((du j z).hasFDerivAt.const_mul c)
    rw [hd j, hh.fderiv]
    simp
  have hw : ∀ k, (e z • (v + c • u) z : Vec3C) k =
      (e z • v z : Vec3C) k + c * (e z • u z : Vec3C) k :=
    fun k => congrFun (hd k) z
  have hsym : ch.dsym (fun y => e y • (v + c • u) y) z = fun i j =>
      ch.dsym (fun y => e y • v y) z i j + c * ch.dsym (fun y => e y • u y) z i j := by
    funext i j
    simp only [ScatChart.dsym, hfd, hw, Fin.sum_univ_three]
    ring
  change ((rexp (-F / ch.x z) : ℝ) : ℂ) • toSym6 (ch.dsym (fun y => e y • (v + c • u) y) z) =
    ((rexp (-F / ch.x z) : ℝ) : ℂ) • toSym6 (ch.dsym (fun y => e y • v y) z) +
      c • (((rexp (-F / ch.x z) : ℝ) : ℂ) • toSym6 (ch.dsym (fun y => e y • u y) z))
  rw [hsym, toSym6_add_smul, smul_add, smul_comm]

lemma dsF_zero (F : ℝ) (z : E3) : ch.dsF F 0 z = 0 :=
  ch.dsF_eq_zero_of_notMem F (by simp)

/-! ## The graph of `dsF` and its closure `Dom` -/

/-- `‖f‖² = ∫ ‖f z‖²` in `L²`. -/
lemma norm_sq_eq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {μ : Measure E3} (f : Lp E 2 μ) : ‖f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  exact integral_congr_ae (Eventually.of_forall fun z => inner_self_eq_norm_sq (𝕜 := ℂ) _)

/-- A test one-form is square integrable for `μ_r`. -/
lemma memLp_test {r : ℝ} {v : E3 → Vec3C} (hv : ch.IsTestField v) : MemLp v 2 (ch.measureF r) := by
  have hc : Continuous v := hv.1.continuous
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  exact ScatPoincare3D.test_integrable hv r (hc.norm.pow 2).continuousOn fun z hz => by
    simp [image_eq_zero_of_notMem_tsupport hz]

/-- The pairs `([v], [dsF v])`, `v` a test one-form (the class of `potSpace`). -/
def graph (F r : ℝ) : Submodule ℂ (ch.L2F1 r × ch.L2F r) where
  carrier := {x | ∃ v, ch.IsTestField v ∧ (x.1 : E3 → Vec3C) =ᵐ[ch.measureF r] v ∧
    (x.2 : E3 → Sym6) =ᵐ[ch.measureF r] ch.dsF F v}
  zero_mem' := ⟨0, (isTestField_zero ch), Lp.coeFn_zero _ _ _,
    (Lp.coeFn_zero _ _ _).trans (Eventually.of_forall fun z => (dsF_zero ch F z).symm)⟩
  add_mem' := by
    rintro x y ⟨v, hv, h1, h2⟩ ⟨u, hu, k1, k2⟩
    refine ⟨v + (1 : ℂ) • u, isTestField_add_smul ch hv hu 1, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add x.1 y.1, h1, k1] with z hz a b
      rw [Prod.fst_add, hz, Pi.add_apply, a, b]
      simp
    · filter_upwards [Lp.coeFn_add x.2 y.2, h2, k2] with z hz a b
      rw [dsF_add_smul ch F hv hu 1 z, one_smul, Prod.snd_add, hz, Pi.add_apply, a, b]
  smul_mem' := by
    rintro c x ⟨v, hv, h1, h2⟩
    refine ⟨0 + c • v, isTestField_add_smul ch (isTestField_zero ch) hv c, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul c x.1, h1] with z hz a
      rw [Prod.smul_fst, hz, Pi.smul_apply, a]
      simp
    · filter_upwards [Lp.coeFn_smul c x.2, h2] with z hz a
      rw [dsF_add_smul ch F (isTestField_zero ch) hv c z, dsF_zero, zero_add, Prod.smul_snd, hz,
        Pi.smul_apply, a]

/-- **`Dom`**: the graph-norm closure of the test one-forms, as pairs `(v, dsF v)`. -/
def Dom (F r : ℝ) : Submodule ℂ (ch.L2F1 r × ch.L2F r) := (graph ch F r).topologicalClosure

lemma graph_le_dom (F r : ℝ) : graph ch F r ≤ Dom ch F r := Submodule.le_topologicalClosure _

lemma isClosed_dom (F r : ℝ) : IsClosed (Dom ch F r : Set (ch.L2F1 r × ch.L2F r)) :=
  Submodule.isClosed_topologicalClosure _

/-- The scattering Poincaré estimate (rung 3b) with constant `C`, on test one-forms. -/
def PoincareHyp (F r C : ℝ) : Prop :=
  ∀ v, ch.IsTestField v →
    ∫ z, ‖v z‖ ^ 2 ∂ch.measureF r ≤ C ^ 2 * ∫ z, ‖ch.dsF F v z‖ ^ 2 ∂ch.measureF r

variable {ch} {F r C : ℝ}

theorem graph_bound (hC : 0 ≤ C) (hP : PoincareHyp ch F r C) {x : ch.L2F1 r × ch.L2F r}
    (hx : x ∈ graph ch F r) : ‖x.1‖ ≤ C * ‖x.2‖ := by
  obtain ⟨v, hv, h1, h2⟩ := hx
  have e1 : ‖x.1‖ ^ 2 = ∫ z, ‖v z‖ ^ 2 ∂ch.measureF r := by
    rw [norm_sq_eq_integral]; exact integral_congr_ae (h1.mono fun z hz => by simp [hz])
  have e2 : ‖x.2‖ ^ 2 = ∫ z, ‖ch.dsF F v z‖ ^ 2 ∂ch.measureF r := by
    rw [norm_sq_eq_integral]; exact integral_congr_ae (h2.mono fun z hz => by simp [hz])
  have : ‖x.1‖ ^ 2 ≤ (C * ‖x.2‖) ^ 2 := by rw [mul_pow, e1, e2]; exact hP v hv
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this

/-- **The Poincaré bound passes to `Dom`**: `‖a‖ ≤ C ‖b‖` for `(a, b) ∈ Dom`. -/
theorem dom_bound (hC : 0 ≤ C) (hP : PoincareHyp ch F r C) {x : ch.L2F1 r × ch.L2F r}
    (hx : x ∈ Dom ch F r) : ‖x.1‖ ≤ C * ‖x.2‖ := by
  have hcl : IsClosed {x : ch.L2F1 r × ch.L2F r | ‖x.1‖ ≤ C * ‖x.2‖} :=
    isClosed_le continuous_fst.norm (continuous_const.mul continuous_snd.norm)
  have : (Dom ch F r : Set (ch.L2F1 r × ch.L2F r)) ⊆
      {x : ch.L2F1 r × ch.L2F r | ‖x.1‖ ≤ C * ‖x.2‖} := by
    rw [Dom, Submodule.topologicalClosure_coe]
    exact closure_minimal (fun x hx => graph_bound hC hP hx) hcl
  exact this hx

/-- An element of `Dom` with zero `dsF` part is zero. -/
theorem dom_fst_eq_zero (hC : 0 ≤ C) (hP : PoincareHyp ch F r C) {x : ch.L2F1 r × ch.L2F r}
    (hx : x ∈ Dom ch F r) (h0 : x.2 = 0) : x.1 = 0 := by
  have := dom_bound hC hP hx
  rw [h0, norm_zero, mul_zero] at this
  exact norm_le_zero_iff.1 this

/-- **Closed range**: the closed extension of `dsF` to `Dom` has closed range. -/
theorem isClosed_range_sndD (hC : 0 ≤ C) (hP : PoincareHyp ch F r C) :
    IsClosed (Set.range (sndOn (Dom ch F r))) :=
  closedRange_needs_bound _ (isClosed_dom ch F r) fun _ hx => dom_bound hC hP hx

/-- **Rung 3d, headline: `potSpace = dsF '' Dom`.** Under the Poincaré estimate, the potentials
are exactly the `dsF`-parts of `Dom`, the graph-norm closure of the SAME test class that defines
`potSpace`. -/
theorem potSpace_eq_map (hC : 0 ≤ C) (hP : PoincareHyp ch F r C) :
    ch.potSpace F r = (Dom ch F r).map (LinearMap.snd ℂ (ch.L2F1 r) (ch.L2F r)) := by
  refine le_antisymm ?_ ?_
  · refine Submodule.topologicalClosure_minimal _ ?_ ?_
    · refine Submodule.span_le.2 ?_
      rintro f ⟨v, hv, hf⟩
      refine ⟨((memLp_test ch (r := r) hv).toLp v, f),
        graph_le_dom ch F r ⟨v, hv, (memLp_test ch (r := r) hv).coeFn_toLp, hf⟩,
        rfl⟩
    · rw [← range_sndOn]; exact isClosed_range_sndD hC hP
  · rw [Submodule.map_le_iff_le_comap]
    refine Submodule.topologicalClosure_minimal _ ?_ ?_
    · rintro x ⟨v, hv, -, h2⟩
      exact (Submodule.span ℂ _).le_topologicalClosure (Submodule.subset_span ⟨v, hv, h2⟩)
    · exact (Submodule.isClosed_topologicalClosure _).preimage continuous_snd

theorem snd_mem_potSpace (hC : 0 ≤ C) (hP : PoincareHyp ch F r C) {x : ch.L2F1 r × ch.L2F r}
    (hx : x ∈ Dom ch F r) : x.2 ∈ ch.potSpace F r := by
  rw [potSpace_eq_map hC hP]; exact ⟨x, hx, rfl⟩

lemma injective_sndOn (hC : 0 ≤ C) (hP : PoincareHyp ch F r C) :
    Function.Injective (sndOn (Dom ch F r)) := by
  intro a b hab
  have hab' : (a : ch.L2F1 r × ch.L2F r).2 = (b : ch.L2F1 r × ch.L2F r).2 := hab
  have h0 := dom_fst_eq_zero hC hP ((Dom ch F r).sub_mem a.2 b.2)
    (by rw [Prod.snd_sub, hab', sub_self])
  rw [Prod.fst_sub, sub_eq_zero] at h0
  exact Subtype.ext (Prod.ext h0 hab')

lemma range_eq_potSpace (hC : 0 ≤ C) (hP : PoincareHyp ch F r C) :
    LinearMap.range (sndOn (Dom ch F r) : Dom ch F r →ₗ[ℂ] ch.L2F r) = ch.potSpace F r := by
  apply SetLike.coe_injective
  rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe, range_sndOn, ← potSpace_eq_map hC hP]

/-- The linear map `Q : potSpace → L2F1`: the one-form part of the unique `(a, p) ∈ Dom`. -/
def Qlin (hC : 0 ≤ C) (hP : PoincareHyp ch F r C) : ch.potSpace F r →ₗ[ℂ] ch.L2F1 r :=
  ((LinearMap.fst ℂ _ _).comp (Dom ch F r).subtype).comp
    (((LinearEquiv.ofInjective _ (injective_sndOn hC hP)).symm.toLinearMap).comp
      (LinearEquiv.ofEq _ _ (range_eq_potSpace hC hP).symm).toLinearMap)

lemma Qlin_spec (hC : 0 ≤ C) (hP : PoincareHyp ch F r C) (p : ch.potSpace F r) :
    ∃ x : Dom ch F r, (x : ch.L2F1 r × ch.L2F r).2 = p ∧
      (x : ch.L2F1 r × ch.L2F r).1 = Qlin hC hP p := by
  set e := LinearEquiv.ofInjective _ (injective_sndOn hC hP)
  set p' := LinearEquiv.ofEq _ _ (range_eq_potSpace hC hP).symm p
  refine ⟨e.symm p', ?_, rfl⟩
  have h1 := congrArg Subtype.val (e.apply_symm_apply p')
  rw [LinearEquiv.ofInjective_apply] at h1
  rw [← sndOn_apply]
  exact h1.trans rfl

lemma norm_Qlin_le (hC : 0 ≤ C) (hP : PoincareHyp ch F r C) (p : ch.potSpace F r) :
    ‖Qlin hC hP p‖ ≤ C * ‖p‖ := by
  obtain ⟨x, h2, h1⟩ := Qlin_spec hC hP p
  rw [← h1]
  calc ‖(x : ch.L2F1 r × ch.L2F r).1‖ ≤ C * ‖(x : ch.L2F1 r × ch.L2F r).2‖ := dom_bound hC hP x.2
    _ = C * ‖p‖ := by rw [h2]; rfl

/-- **`Q`**: `potSpace → L2F1`, continuous, `‖Q p‖ ≤ C ‖p‖` (`C = 10 / F` from 3b). -/
def Q (hC : 0 ≤ C) (hP : PoincareHyp ch F r C) : ch.potSpace F r →L[ℂ] ch.L2F1 r :=
  (Qlin hC hP).mkContinuous C (norm_Qlin_le hC hP)

theorem norm_Q_le (hC : 0 ≤ C) (hP : PoincareHyp ch F r C) (p : ch.potSpace F r) :
    ‖Q hC hP p‖ ≤ C * ‖p‖ := norm_Qlin_le hC hP p

/-- `(Q p, p) ∈ Dom`: `p = dsF (Q p)` for the closed extension of `dsF`. -/
theorem Q_mem (hC : 0 ≤ C) (hP : PoincareHyp ch F r C) (p : ch.potSpace F r) :
    (Q hC hP p, (p : ch.L2F r)) ∈ Dom ch F r := by
  obtain ⟨x, h2, h1⟩ := Qlin_spec hC hP p
  have : (Q hC hP p, (p : ch.L2F r)) = (x : ch.L2F1 r × ch.L2F r) := Prod.ext h1.symm h2.symm
  rw [this]; exact x.2

/-- `Q p` is the only `a` with `(a, p) ∈ Dom`. -/
theorem Q_unique (hC : 0 ≤ C) (hP : PoincareHyp ch F r C) (p : ch.potSpace F r)
    {a : ch.L2F1 r} (ha : (a, (p : ch.L2F r)) ∈ Dom ch F r) : a = Q hC hP p := by
  have hd := (Dom ch F r).sub_mem ha (Q_mem hC hP p)
  have := dom_fst_eq_zero hC hP hd (by simp)
  simpa [sub_eq_zero] using this

/-! ## The projections -/

instance potSpace_complete (ch : ScatChart) (F r : ℝ) : CompleteSpace (ch.potSpace F r) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

instance (ch : ScatChart) (F r : ℝ) : (ch.potSpace F r).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- The `μ_r`-orthogonal projection onto the potentials. -/
def potProj (ch : ScatChart) (F r : ℝ) : ch.L2F r →L[ℂ] ch.L2F r := (ch.potSpace F r).starProjection

/-- **`P_pot = dsF ∘ Q`**: `(Q (P_pot f), P_pot f) ∈ Dom`, with `‖Q (P_pot f)‖ ≤ C ‖f‖`. -/
theorem potProj_eq_dsF_Q (hC : 0 ≤ C) (hP : PoincareHyp ch F r C) (f : ch.L2F r) :
    let p : ch.potSpace F r := ⟨potProj ch F r f, Submodule.starProjection_apply_mem _ f⟩
    (Q hC hP p, potProj ch F r f) ∈ Dom ch F r ∧ ‖Q hC hP p‖ ≤ C * ‖f‖ := by
  intro p
  refine ⟨Q_mem hC hP p, (norm_Q_le hC hP p).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Submodule.norm_starProjection_apply_le _ f) hC

/-- **`solProj = I - P_pot`.** -/
theorem solProj_eq (f : ch.L2F r) : ch.solProj F r f = f - potProj ch F r f := by
  simp [ScatChart.solProj, potProj, Submodule.starProjection_orthogonal]

/-- **`δ_F (solProj f) = 0` weakly**, against the TRUE `dsF`: `∫ ⟪dsF v, solProj f⟫ dμ_r = 0` for
every test one-form `v`. -/
theorem solProj_weak (f : ch.L2F r) {v : E3 → Vec3C} (hv : ch.IsTestField v) :
    ∫ z, ⟪ch.dsF F v z, (ch.solProj F r f : E3 → Sym6) z⟫_ℂ ∂ch.measureF r = 0 := by
  have hm := PotentialsDensity3D.memLp_dsF ch F r (ScatPoincare3D.test_contDiff_one hv) hv.2.1
    hv.2.2
  have h0 := ch.inner_solProj_dsF F r f (hm.toLp _) hv (MemLp.coeFn_toLp hm)
  rw [L2.inner_def] at h0
  calc ∫ z, ⟪ch.dsF F v z, (ch.solProj F r f : E3 → Sym6) z⟫_ℂ ∂ch.measureF r
      = ∫ z, conj ⟪(ch.solProj F r f : E3 → Sym6) z, (hm.toLp (ch.dsF F v) : E3 → Sym6) z⟫_ℂ
          ∂ch.measureF r := by
        refine integral_congr_ae ((MemLp.coeFn_toLp hm).mono fun z hz => ?_)
        simp only [hz, inner_conj_symm]
    _ = 0 := by rw [integral_conj, h0, map_zero]

/-- The same orthogonality against every `dsF`-part of `Dom`. -/
theorem solProj_weak_dom (hC : 0 ≤ C) (hP : PoincareHyp ch F r C) (f : ch.L2F r)
    {x : ch.L2F1 r × ch.L2F r} (hx : x ∈ Dom ch F r) : ⟪ch.solProj F r f, x.2⟫_ℂ = 0 :=
  ch.inner_solProj_pot F r f (snd_mem_potSpace hC hP hx)

/-- **`δ_F` is the `μ_r`-adjoint of the true `dsF`**: for a `C¹` representative `u` of
`solProj f`, `∫ ⟪v, dsFAdj u⟫ dμ_r = 0` for every test one-form `v`. -/
theorem solProj_weak_adj (f : ch.L2F r) {u : E3 → Sym6} (hu : ContDiff ℝ 1 u)
    (hfu : (ch.solProj F r f : E3 → Sym6) =ᵐ[ch.measureF r] u) {v : E3 → Vec3C}
    (hv : ch.IsTestField v) : ∫ z, ⟪v z, ch.dsFAdj F r u z⟫_ℂ ∂ch.measureF r = 0 := by
  rw [← ch.inner_dsF_dsFAdj F r hv hu, ← solProj_weak (F := F) f hv]
  exact integral_congr_ae (hfu.mono fun z hz => by simp only [hz])

/-! ## On #1686's polar cap chart: `C = 10 / F` -/

section Polar

open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (xc s₀ polarCapChart Form3D)
open MathlibExt.Analysis.Scattering.ScatKornPolarFeed3D (polarΛ polar_korn_partition)
open MathlibExt.Analysis.Scattering.ScatKorn3D (frob)

variable {O : E3 ≃ₗᵢ[ℝ] E3} {rr d η η₂ : ℝ} {Gm : Form3D} {hs : 0 < s₀ rr d η}
  {hGm : ThinCapDefs3D.SmoothMetric Gm}

/-- **Rung 3d on the polar cap chart.** Under #1686's `hc` there is `F₀ > 0` such that for every
`F ≥ F₀` the Poincaré hypothesis holds with `C = 10 / F`; so `potSpace = dsF '' Dom`, and
`Q` has `‖Q p‖ ≤ (10 / F) ‖p‖`. -/
theorem polar_closed_range (hd : 0 < d) (hr : 0 < rr) (hη₂ : 0 ≤ η₂)
    (hc : (rr + η₂) ^ 2 < s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2) (r : ℝ) :
    ∃ F₀ > 0, ∀ F ≥ F₀, 0 < F ∧ PoincareHyp (polarCapChart O rr d η η₂ Gm hs hGm) F r (10 / F) ∧
      (polarCapChart O rr d η η₂ Gm hs hGm).potSpace F r =
        (Dom (polarCapChart O rr d η η₂ Gm hs hGm) F r).map (LinearMap.snd ℂ _ _) := by
  obtain ⟨F₀, hF₀, hP⟩ := ScatPoincare3D.polar_scat_poincare (O := O) (Gm := Gm) (hGm := hGm)
    hs hd hr hη₂ hc r
  refine ⟨F₀, hF₀, fun F hF => ?_⟩
  have hFp : 0 < F := hF₀.trans_le hF
  have hP' : PoincareHyp (polarCapChart O rr d η η₂ Gm hs hGm) F r (10 / F) := fun v hv => by
    rw [div_pow, show (10 : ℝ) ^ 2 = 100 by norm_num]; exact hP F hF v hv
  exact ⟨hFp, hP', potSpace_eq_map (by positivity) hP'⟩

/-- **The gradient bound (3c-glob + 3b, REVIEW_OPEN_1740 F2).** For `F ≥ F₀` (3b) and `R ≥ 1`
there are `G, B` (3c-glob) such that every test one-form with `x ≤ ξ` on its support,
`136 R ξ ≤ 1` (where 4a's boxes cover), has `∫ ρ |∇_V v|² ≤ K ∫ ρ |dsF v|²`. -/
theorem polar_grad_bound (hd : 0 < d) (hr : 0 < rr) (hη₂ : 0 ≤ η₂)
    (hc : (rr + η₂) ^ 2 < s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2) (r : ℝ) :
    ∃ F₀ > 0, ∀ F ≥ F₀, ∀ R ≥ 1, ∃ Gb Bc : ℝ, 0 < Bc ∧ ∀ ξ : ℝ, 136 * R * ξ ≤ 1 →
      ∀ v : E3 → Vec3C, (polarCapChart O rr d η η₂ Gm hs hGm).IsTestField v →
      (∀ z ∈ tsupport v, xc rr d η z ≤ ξ) →
      ∫ z, (polarCapChart O rr d η η₂ Gm hs hGm).weight r z *
          frob ((polarCapChart O rr d η η₂ Gm hs hGm).frameD v z) ≤
        (4 * (36 * polarΛ r) + (2 * (36 * polarΛ r) * (9 * (|F| + 3 * Gb) ^ 2 +
          6 * 63 * (Bc / R) ^ 2) + 6 * 63 * (Bc / R) ^ 2) * (100 / F ^ 2)) *
        ∫ z, (polarCapChart O rr d η η₂ Gm hs hGm).weight r z *
          ‖(polarCapChart O rr d η η₂ Gm hs hGm).dsF F v z‖ ^ 2 := by
  set P := polarCapChart O rr d η η₂ Gm hs hGm
  obtain ⟨F₀, hF₀, hP⟩ := ScatPoincare3D.polar_scat_poincare (O := O) (Gm := Gm) (hGm := hGm)
    hs hd hr hη₂ hc r
  refine ⟨F₀, hF₀, fun F hF R hR => ?_⟩
  obtain ⟨Gb, Bc, hBc, hK⟩ := polar_korn_partition (O := O) (Gm := Gm) (hGm := hGm)
    hs hd hr hη₂ hc F r R hR
  refine ⟨Gb, Bc, hBc, fun ξ hξ v hv hvξ => ?_⟩
  have hk := hK ξ hξ v (hv.1.of_le (by norm_cast)) hv.2.1 hv.2.2 hvξ
  have hp := hP F hF v hv
  rw [ScatPoincare3D.integral_measureF_real P r fun z hz => by
      simp [ScatPoincare3D.test_eq_zero hv hz],
    ScatPoincare3D.integral_measureF_real P r fun z hz => by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, norm_eq_zero]
      exact P.dsF_eq_zero_of_notMem_region F hv hz] at hp
  set A := 4 * (36 * polarΛ r)
  set B := 2 * (36 * polarΛ r) * (9 * (|F| + 3 * Gb) ^ 2 + 6 * 63 * (Bc / R) ^ 2) +
    6 * 63 * (Bc / R) ^ 2
  have hB : 0 ≤ B := by
    have := ScatKornPolarFeed3D.polarΛ_nonneg r
    positivity
  calc _ ≤ A * (∫ z, P.weight r z * ‖P.dsF F v z‖ ^ 2) + B * ∫ z, P.weight r z * ‖v z‖ ^ 2 := hk
    _ ≤ A * (∫ z, P.weight r z * ‖P.dsF F v z‖ ^ 2) +
        B * (100 / F ^ 2 * ∫ z, P.weight r z * ‖P.dsF F v z‖ ^ 2) := by gcongr
    _ = _ := by ring

/-- **The gradient bound for differences**: the frame gradient is Lipschitz in the graph norm on
test one-forms with `x ≤ ξ` on their support, so it extends to their graph-norm closure. -/
theorem polar_grad_cauchy (hd : 0 < d) (hr : 0 < rr) (hη₂ : 0 ≤ η₂)
    (hc : (rr + η₂) ^ 2 < s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2) (r : ℝ) :
    ∃ F₀ > 0, ∀ F ≥ F₀, ∀ R ≥ 1, ∃ K : ℝ, ∀ ξ : ℝ, 136 * R * ξ ≤ 1 →
      ∀ v w : E3 → Vec3C, (polarCapChart O rr d η η₂ Gm hs hGm).IsTestField v →
      (polarCapChart O rr d η η₂ Gm hs hGm).IsTestField w →
      (∀ z ∈ tsupport v, xc rr d η z ≤ ξ) → (∀ z ∈ tsupport w, xc rr d η z ≤ ξ) →
      ∫ z, (polarCapChart O rr d η η₂ Gm hs hGm).weight r z *
          frob ((polarCapChart O rr d η η₂ Gm hs hGm).frameD (v + (-1 : ℂ) • w) z) ≤
        K * ∫ z, (polarCapChart O rr d η η₂ Gm hs hGm).weight r z *
          ‖(polarCapChart O rr d η η₂ Gm hs hGm).dsF F v z -
            (polarCapChart O rr d η η₂ Gm hs hGm).dsF F w z‖ ^ 2 := by
  set P := polarCapChart O rr d η η₂ Gm hs hGm
  obtain ⟨F₀, hF₀, hG⟩ := polar_grad_bound (O := O) (Gm := Gm) (hGm := hGm) (hs := hs)
    hd hr hη₂ hc r
  refine ⟨F₀, hF₀, fun F hF R hR => ?_⟩
  obtain ⟨Gb, Bc, -, hK⟩ := hG F hF R hR
  refine ⟨4 * (36 * polarΛ r) + (2 * (36 * polarΛ r) * (9 * (|F| + 3 * Gb) ^ 2 +
    6 * 63 * (Bc / R) ^ 2) + 6 * 63 * (Bc / R) ^ 2) * (100 / F ^ 2),
    fun ξ hξ v w hv hw hvξ hwξ => ?_⟩
  have hvw := isTestField_add_smul P hv hw (-1)
  have hsupp : ∀ z ∈ tsupport (v + (-1 : ℂ) • w), xc rr d η z ≤ ξ := fun z hz => by
    rcases (tsupport_add v _ hz) with h | h
    · exact hvξ z h
    · exact hwξ z (tsupport_smul_subset_right (fun _ => (-1 : ℂ)) w h)
  refine (hK ξ hξ _ hvw hsupp).trans_eq ?_
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [dsF_add_smul P F hv hw (-1) z, neg_one_smul, ← sub_eq_add_neg]

/-! ### The frame gradient on all of `Dom` (REVIEW_1712: the extension lemma) -/

/-- The frame gradient as a vector in `ℂ^(3×3)`: `‖gradVec v z‖² = frob (frameD v z)`. -/
def gradVec (ch : ScatChart) (v : E3 → Vec3C) (z : E3) : EuclideanSpace ℂ (Fin 3 × Fin 3) :=
  WithLp.toLp 2 fun p => ch.frameD v z p.1 p.2

lemma norm_gradVec_sq (ch : ScatChart) (v : E3 → Vec3C) (z : E3) :
    ‖gradVec ch v z‖ ^ 2 = frob (ch.frameD v z) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl

/-- `frameD` is linear on test one-forms. -/
lemma frameD_add_smul (ch : ScatChart) {v u : E3 → Vec3C} (hv : ch.IsTestField v)
    (hu : ch.IsTestField u) (c : ℂ) (z : E3) (i j : Fin 3) :
    ch.frameD (v + c • u) z i j = ch.frameD v z i j + c * ch.frameD u z i j := by
  have dv : Differentiable ℝ fun y => v y j :=
    (ScatPoincare3D.test_comp hv j).1.differentiable one_ne_zero
  have du : Differentiable ℝ fun y => u y j :=
    (ScatPoincare3D.test_comp hu j).1.differentiable one_ne_zero
  have hh : HasFDerivAt (fun y => v y j + c * u y j)
      (fderiv ℝ (fun y => v y j) z + c • fderiv ℝ (fun y => u y j) z) z :=
    (dv z).hasFDerivAt.add ((du z).hasFDerivAt.const_mul c)
  have hfun : (fun y => (v + c • u) y j) = fun y => v y j + c * u y j := by
    funext y; simp [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply]
  simp only [ScatChart.frameD]
  rw [hfun, hh.fderiv]
  simp

lemma gradVec_add_smul (ch : ScatChart) {v u : E3 → Vec3C} (hv : ch.IsTestField v)
    (hu : ch.IsTestField u) (c : ℂ) (z : E3) :
    gradVec ch (v + c • u) z = gradVec ch v z + c • gradVec ch u z := by
  refine PiLp.ext fun p => ?_
  simp only [gradVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact frameD_add_smul ch hv hu c z p.1 p.2

lemma gradVec_eq_zero_of_notMem (ch : ScatChart) {v : E3 → Vec3C} {z : E3} (hz : z ∉ tsupport v) :
    gradVec ch v z = 0 := by
  refine PiLp.ext fun p => ?_
  simp [gradVec, ScatKornGlobal3D.frameD_eq_zero ch hz]

/-- The frame gradient of a test one-form is square integrable for `μ_r`. -/
lemma memLp_gradVec (ch : ScatChart) {r : ℝ} {v : E3 → Vec3C} (hv : ch.IsTestField v) :
    MemLp (gradVec ch v) 2 (ch.measureF r) := by
  have hc : Continuous (gradVec ch v) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => ?_)
    exact ScatKornGlobal3D.continuous_frameD ch (ScatPoincare3D.test_contDiff_one hv) p.1 p.2
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  exact ScatPoincare3D.test_integrable hv r (hc.norm.pow 2).continuousOn fun z hz => by
    simp [gradVec_eq_zero_of_notMem ch hz]

/-- `g` is a frame gradient of `x ∈ Dom`: the limit of the gradients of test one-forms whose graph
pairs converge to `x`. -/
def IsDomGrad (ch : ScatChart) (F r : ℝ) (x : ch.L2F1 r × ch.L2F r)
    (g : Lp (EuclideanSpace ℂ (Fin 3 × Fin 3)) 2 (ch.measureF r)) : Prop :=
  ∃ (xs : ℕ → ch.L2F1 r × ch.L2F r) (vs : ℕ → E3 → Vec3C)
    (gs : ℕ → Lp (EuclideanSpace ℂ (Fin 3 × Fin 3)) 2 (ch.measureF r)),
    (∀ n, ch.IsTestField (vs n) ∧ ((xs n).1 : E3 → Vec3C) =ᵐ[ch.measureF r] vs n ∧
      ((xs n).2 : E3 → Sym6) =ᵐ[ch.measureF r] ch.dsF F (vs n) ∧
      (gs n : E3 → EuclideanSpace ℂ (Fin 3 × Fin 3)) =ᵐ[ch.measureF r] gradVec ch (vs n)) ∧
    Tendsto xs atTop (𝓝 x) ∧ Tendsto gs atTop (𝓝 g)

/-- If `‖a n - a m‖ ≤ c ‖b n - b m‖` and `b` converges, then `a` is Cauchy. -/
lemma cauchySeq_of_le {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    {a : ℕ → E} {b : ℕ → G} {c : ℝ} (hc : 0 ≤ c) (h : ∀ n m, ‖a n - a m‖ ≤ c * ‖b n - b m‖)
    {y : G} (hb : Tendsto b atTop (𝓝 y)) : CauchySeq a := by
  have hbc := hb.cauchySeq
  rw [Metric.cauchySeq_iff] at hbc ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hbc (ε / (c + 1)) (by positivity)
  refine ⟨N, fun n hn m hm => ?_⟩
  rw [dist_eq_norm]
  have h1 := hN n hn m hm
  rw [dist_eq_norm] at h1
  calc ‖a n - a m‖ ≤ c * ‖b n - b m‖ := h n m
    _ ≤ (c + 1) * ‖b n - b m‖ := by gcongr; linarith
    _ < (c + 1) * (ε / (c + 1)) := by gcongr
    _ = ε := by field_simp

/-- **The frame gradient on all of `Dom`** (REVIEW_1712's owed lemma). On the polar chart, for
`F ≥ F₀` and `R ≥ 1` there is `K ≥ 0` such that, if the whole region lies in `{x ≤ ξ}` with
`136 R ξ ≤ 1` (e.g. `R = 1` and region top `≤ 1/136`), every `x ∈ Dom` has a frame gradient
`g` (`IsDomGrad`), it is unique, and `‖g‖ ≤ √K ‖dsF-part of x‖`. So `Dom ⊆ {∇_V v ∈ L²(μ_r)}`
with `‖∇_V v‖² ≤ K ‖dsF v‖²`. -/
theorem polar_dom_grad (hd : 0 < d) (hr : 0 < rr) (hη₂ : 0 ≤ η₂)
    (hc : (rr + η₂) ^ 2 < s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2) (r : ℝ) :
    ∃ F₀ > 0, ∀ F ≥ F₀, ∀ R ≥ 1, ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ : ℝ, 136 * R * ξ ≤ 1 →
      (∀ z ∈ (polarCapChart O rr d η η₂ Gm hs hGm).region, xc rr d η z ≤ ξ) →
      ∀ x ∈ Dom (polarCapChart O rr d η η₂ Gm hs hGm) F r,
        (∃ g, IsDomGrad (polarCapChart O rr d η η₂ Gm hs hGm) F r x g ∧ ‖g‖ ≤ √K * ‖x.2‖) ∧
        ∀ g g', IsDomGrad (polarCapChart O rr d η η₂ Gm hs hGm) F r x g →
          IsDomGrad (polarCapChart O rr d η η₂ Gm hs hGm) F r x g' → g = g' := by
  set P := polarCapChart O rr d η η₂ Gm hs hGm
  obtain ⟨F₀, hF₀, hG⟩ := polar_grad_cauchy (O := O) (Gm := Gm) (hGm := hGm) (hs := hs)
    hd hr hη₂ hc r
  refine ⟨F₀, hF₀, fun F hF R hR => ?_⟩
  obtain ⟨K, hK⟩ := hG F hF R hR
  -- `K ≥ 0` is not part of `polar_grad_cauchy`; use `max K 0`
  refine ⟨max K 0, le_max_right _ _, fun ξ hξ hreg => ?_⟩
  have hsupp : ∀ v, P.IsTestField v → ∀ z ∈ tsupport v, xc rr d η z ≤ ξ :=
    fun v hv z hz => hreg z (hv.2.2 hz)
  -- the pair bound on classes
  have pair : ∀ v w, P.IsTestField v → P.IsTestField w →
      ∀ (g g' : Lp (EuclideanSpace ℂ (Fin 3 × Fin 3)) 2 (P.measureF r)) (p p' : P.L2F r),
      (g : E3 → _) =ᵐ[P.measureF r] gradVec P v → (g' : E3 → _) =ᵐ[P.measureF r] gradVec P w →
      (p : E3 → Sym6) =ᵐ[P.measureF r] P.dsF F v → (p' : E3 → Sym6) =ᵐ[P.measureF r] P.dsF F w →
      ‖g - g'‖ ≤ √(max K 0) * ‖p - p'‖ := by
    intro v w hv hw g g' p p' hg hg' hp hp'
    have hvw := isTestField_add_smul P hv hw (-1)
    have eg : ‖g - g'‖ ^ 2 = ∫ z, P.weight r z * frob (P.frameD (v + (-1 : ℂ) • w) z) := by
      rw [norm_sq_eq_integral, ← ScatPoincare3D.integral_measureF_real P r fun z hz => by
        rw [← norm_gradVec_sq, gradVec_eq_zero_of_notMem P fun h => hz (hvw.2.2 h)]; simp]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub g g', hg, hg'] with z h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, ← norm_gradVec_sq, gradVec_add_smul P hv hw, neg_one_smul,
        ← sub_eq_add_neg]
    have ep : ‖p - p'‖ ^ 2 = ∫ z, P.weight r z * ‖P.dsF F v z - P.dsF F w z‖ ^ 2 := by
      rw [norm_sq_eq_integral, ← ScatPoincare3D.integral_measureF_real P r fun z hz => by
        rw [P.dsF_eq_zero_of_notMem_region F hv hz, P.dsF_eq_zero_of_notMem_region F hw hz]
        simp]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub p p', hp, hp'] with z h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hb := hK ξ hξ v w hv hw (hsupp v hv) (hsupp w hw)
    have hsq : ‖g - g'‖ ^ 2 ≤ (√(max K 0) * ‖p - p'‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_max_right _ _), eg]
      refine hb.trans ?_
      rw [← ep]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  -- the zero field
  have h0g : ((0 : Lp (EuclideanSpace ℂ (Fin 3 × Fin 3)) 2 (P.measureF r)) : E3 → _)
      =ᵐ[P.measureF r] gradVec P 0 :=
    (Lp.coeFn_zero _ _ _).trans (Eventually.of_forall fun z =>
      (gradVec_eq_zero_of_notMem P (by simp)).symm)
  have h0p : ((0 : P.L2F r) : E3 → Sym6) =ᵐ[P.measureF r] P.dsF F 0 :=
    (Lp.coeFn_zero _ _ _).trans (Eventually.of_forall fun z => (dsF_zero P F z).symm)
  intro x hx
  constructor
  · have hxc : x ∈ closure (graph P F r : Set (P.L2F1 r × P.L2F r)) := by
      rw [← Submodule.topologicalClosure_coe]; exact hx
    obtain ⟨xs, hxs, hlim⟩ := mem_closure_iff_seq_limit.1 hxc
    choose vs hvs h1 h2 using hxs
    set gs := fun n => (memLp_gradVec P (r := r) (hvs n)).toLp _
    have hgs : ∀ n, (gs n : E3 → _) =ᵐ[P.measureF r] gradVec P (vs n) := fun n =>
      (memLp_gradVec P (hvs n)).coeFn_toLp
    have hcs : CauchySeq gs :=
      cauchySeq_of_le (Real.sqrt_nonneg _) (fun n m => pair _ _ (hvs n) (hvs m) _ _ _ _
        (hgs n) (hgs m) (h2 n) (h2 m)) ((continuous_snd.tendsto x).comp hlim)
    obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcs
    refine ⟨g, ⟨xs, vs, gs, fun n => ⟨hvs n, h1 n, h2 n, hgs n⟩, hlim, hg⟩, ?_⟩
    have hbn : ∀ n, ‖gs n‖ ≤ √(max K 0) * ‖(xs n).2‖ := fun n => by
      simpa using pair _ _ (hvs n) (isTestField_zero P) _ _ _ _ (hgs n) h0g (h2 n) h0p
    exact le_of_tendsto_of_tendsto' hg.norm
      ((((continuous_snd.tendsto x).comp hlim).norm).const_mul _) hbn
  · rintro g g' ⟨xs, vs, gs, hs1, hx1, hg1⟩ ⟨xs', vs', gs', hs2, hx2, hg2⟩
    have hdiff : Tendsto (fun n => gs n - gs' n) atTop (𝓝 (g - g')) := hg1.sub hg2
    have hsnd : Tendsto (fun n => (xs n).2 - (xs' n).2) atTop (𝓝 (x.2 - x.2)) :=
      ((continuous_snd.tendsto x).comp hx1).sub ((continuous_snd.tendsto x).comp hx2)
    rw [sub_self] at hsnd
    have hb : ∀ n, ‖gs n - gs' n‖ ≤ √(max K 0) * ‖(xs n).2 - (xs' n).2‖ := fun n =>
      pair _ _ (hs1 n).1 (hs2 n).1 _ _ _ _ (hs1 n).2.2.2 (hs2 n).2.2.2 (hs1 n).2.2.1
        (hs2 n).2.2.1
    have hle : ‖g - g'‖ ≤ √(max K 0) * ‖(0 : P.L2F r)‖ :=
      le_of_tendsto_of_tendsto' hdiff.norm (hsnd.norm.const_mul _) hb
    rw [norm_zero, mul_zero] at hle
    exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)

end Polar


end MathlibExt.Analysis.Scattering.ClosedRangePot3D
