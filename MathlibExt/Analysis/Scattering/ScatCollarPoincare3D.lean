/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatConeFTC3D
public import MathlibExt.Analysis.Scattering.ScatTensorDefs3D

/-!
# The uniform collar Poincaré estimate (tensor rigidity, rung 5b, part 2)

PARTIAL. Done so far: the abstract assembly (2a), the chart identity along frame lines (2b) and the
segment geometry (2c). Not yet done: `CollarGeom` and `collar_poincare` itself (2d).

* `cone_l2_two`: the `L²` contracting FTC of `ScatConeFTC3D` with segments that start in a set
  `S₁` and land in a set `S₂`.
* `collar_assembly`: finitely many directions, a selection with `‖V‖² ≤ C_lin Σ_k 1_{A_k} |W_k|²`,
  `|W_k|² ≤ C_w ‖V‖²`, `|H_k|² ≤ 2 G² + 2 C_acc² ‖V‖²` and `V = 0` on `S₂ \ A`. If
  `C_lin N (a C_w + 2 b C_acc²) ≤ 1/2`, then `∫_A ‖V‖² ≤ 4 C_lin N b ∫_{S₂} G²`.
* `hasDerivAt_comp_along` (review point B1): along a curve with `c' = X_d(c)`,
  `d/ds ⟨v, d⟩ = (dsF v)(d, d) + F γ_x ⟨v, d⟩ + Σ d_i d_j Γs_{kij} v_k`, with
  `γ_x = V_d x / x²` (`gammaX`). So the weight is `b = F γ_x`, and the connection term is a source.
  `contr_dsF` is the pointwise identity behind it.
* `level_along_segment` (review point B2): if `Φ` is 1-Lipschitz along the segment, `‖Hess Φ‖ ≤ 2/Φ`
  (plus the acceleration `C_a`) on `{Φ ≥ t₀/2}`, `⟨∇Φ, γ̇⟩ ≥ s` at the start, `t₀ ≥ 8L/s` and
  `C_a L ≤ s/8`, then `⟨∇Φ, γ̇⟩ ≥ s/2` and `Φ ≥ Φ(p)` along the whole segment.
  `half_of_deriv_bound` gives `γ_x ≥ s/2` along the segment in the same way.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016)).
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal NNReal

namespace MathlibExt.Analysis.Scattering.ScatCollarPoincare3D

open MathlibExt.Analysis.Scattering.ScatConeFTC3D

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The pointwise squared contracting FTC, in the `ℝ≥0∞` form used by the `L²` lemmas. -/
theorem pointwise_enorm_of_ode {w h b : ℝ → ℂ} {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (hb : Continuous b) (hbκ : ∀ s ∈ Icc (0 : ℝ) L, κ ≤ (b s).re) (hw : ContinuousOn w (Icc 0 L))
    (hh : ContinuousOn h (Icc 0 L)) (hd : ∀ s ∈ Ioo (0 : ℝ) L, HasDerivAt w (h s + b s * w s) s) :
    ‖w 0‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * Real.exp (-(2 * κ * L))) * ‖w L‖ₑ ^ 2 +
      ENNReal.ofReal (2 / κ) *
        ∫⁻ s in Ioc (0 : ℝ) L, ENNReal.ofReal (Real.exp (-(κ * s))) * ‖h s‖ₑ ^ 2 := by
  have hr := cone_ftc_sq hκ hL hb hbκ hw hh hd
  have hint : IntegrableOn (fun s => Real.exp (-(κ * s)) * ‖h s‖ ^ 2) (Ioc 0 L) :=
    (((continuous_exp_neg_mul κ).continuousOn.mul (hh.norm.pow 2)).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hlin : ∫⁻ s in Ioc (0 : ℝ) L, ENNReal.ofReal (Real.exp (-(κ * s))) * ‖h s‖ₑ ^ 2 =
      ENNReal.ofReal (∫ s in (0 : ℝ)..L, Real.exp (-(κ * s)) * ‖h s‖ ^ 2) := by
    rw [intervalIntegral.integral_of_le hL, ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun s => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    congr 1; funext s
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hlin, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)]
  · exact ENNReal.ofReal_le_ofReal hr
  · exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hL fun s _ =>
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _))

/-- **`L²` contracting FTC, two sets.** Segments `s ↦ T s p` start at `p ∈ S₁`; the shift bound
`∫⁻_{S₁} g ∘ T s ≤ J ∫⁻_{S₂} g` says where they land. -/
theorem cone_l2_two [SFinite μ] {S₁ S₂ : Set X} (hS₁ : MeasurableSet S₁) {T : ℝ → X → X}
    (hT : Measurable fun q : ℝ × X => T q.1 q.2) {W H : X → ℂ} (hW : Measurable W)
    (hH : Measurable H) {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L) {J : ℝ≥0∞}
    (hJ : ∀ s ∈ Icc (0 : ℝ) L, ∀ g : X → ℝ≥0∞, Measurable g →
      ∫⁻ p in S₁, g (T s p) ∂μ ≤ J * ∫⁻ p in S₂, g p ∂μ)
    (hpt : ∀ p ∈ S₁, ‖W p‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * Real.exp (-(2 * κ * L))) * ‖W (T L p)‖ₑ ^ 2 +
      ENNReal.ofReal (2 / κ) *
        ∫⁻ s in Ioc (0 : ℝ) L, ENNReal.ofReal (Real.exp (-(κ * s))) * ‖H (T s p)‖ₑ ^ 2) :
    ∫⁻ p in S₁, ‖W p‖ₑ ^ 2 ∂μ ≤
      J * ENNReal.ofReal (2 * Real.exp (-(2 * κ * L))) * ∫⁻ p in S₂, ‖W p‖ₑ ^ 2 ∂μ +
        J * ENNReal.ofReal (2 / κ ^ 2) * ∫⁻ p in S₂, ‖H p‖ₑ ^ 2 ∂μ := by
  have hTs : ∀ s, Measurable (T s) := fun s => hT.comp (measurable_const.prodMk measurable_id)
  have hW2 : Measurable fun p => ‖W p‖ₑ ^ 2 := hW.eNorm.pow_const 2
  have hH2 : Measurable fun p => ‖H p‖ₑ ^ 2 := hH.eNorm.pow_const 2
  set a := ENNReal.ofReal (2 * Real.exp (-(2 * κ * L)))
  set c := ENNReal.ofReal (2 / κ)
  set e : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (-(κ * s)))
  have he : Measurable e := ENNReal.measurable_ofReal.comp (continuous_exp_neg_mul κ).measurable
  have hjoint : Measurable fun q : X × ℝ => e q.2 * ‖H (T q.2 q.1)‖ₑ ^ 2 :=
    (he.comp measurable_snd).mul (hH2.comp (hT.comp measurable_swap))
  calc ∫⁻ p in S₁, ‖W p‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ p in S₁, (a * ‖W (T L p)‖ₑ ^ 2 +
          c * ∫⁻ s in Ioc (0 : ℝ) L, e s * ‖H (T s p)‖ₑ ^ 2) ∂μ := setLIntegral_mono' hS₁ hpt
    _ = a * ∫⁻ p in S₁, ‖W (T L p)‖ₑ ^ 2 ∂μ +
          c * ∫⁻ p in S₁, (∫⁻ s in Ioc (0 : ℝ) L, e s * ‖H (T s p)‖ₑ ^ 2) ∂μ := by
        have hWT : Measurable fun p => ‖W (T L p)‖ₑ ^ 2 := hW2.comp (hTs L)
        rw [lintegral_add_left (hWT.const_mul a), lintegral_const_mul a hWT,
          lintegral_const_mul c hjoint.lintegral_prod_right']
    _ = a * ∫⁻ p in S₁, ‖W (T L p)‖ₑ ^ 2 ∂μ +
          c * ∫⁻ s in Ioc (0 : ℝ) L, (∫⁻ p in S₁, e s * ‖H (T s p)‖ₑ ^ 2 ∂μ) := by
        rw [lintegral_lintegral_swap hjoint.aemeasurable]
    _ ≤ a * (J * ∫⁻ p in S₂, ‖W p‖ₑ ^ 2 ∂μ) +
          c * ∫⁻ s in Ioc (0 : ℝ) L, e s * (J * ∫⁻ p in S₂, ‖H p‖ₑ ^ 2 ∂μ) := by
        gcongr a * ?_ + c * ?_
        · exact hJ L ⟨hL, le_rfl⟩ _ hW2
        · refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
          have hHT : Measurable fun p => ‖H (T s p)‖ₑ ^ 2 := hH2.comp (hTs s)
          rw [lintegral_const_mul _ hHT]
          gcongr
          exact hJ s ⟨hs.1.le, hs.2⟩ _ hH2
    _ ≤ a * (J * ∫⁻ p in S₂, ‖W p‖ₑ ^ 2 ∂μ) +
          c * (ENNReal.ofReal (1 / κ) * (J * ∫⁻ p in S₂, ‖H p‖ₑ ^ 2 ∂μ)) := by
        gcongr
        rw [lintegral_mul_const _ he]
        gcongr
        rw [← ofReal_integral_eq_lintegral_ofReal, ← intervalIntegral.integral_of_le hL]
        · exact ENNReal.ofReal_le_ofReal (integral_exp_neg_le hκ)
        · exact (continuous_exp_neg_mul κ).integrableOn_Icc.mono_set Ioc_subset_Icc_self
        · exact Filter.Eventually.of_forall fun s => (Real.exp_pos _).le
    _ = J * a * ∫⁻ p in S₂, ‖W p‖ₑ ^ 2 ∂μ +
          J * ENNReal.ofReal (2 / κ ^ 2) * ∫⁻ p in S₂, ‖H p‖ₑ ^ 2 ∂μ := by
        have hc : c * ENNReal.ofReal (1 / κ) = ENNReal.ofReal (2 / κ ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
        rw [← hc]; ring

/-- **The abstract assembly.** `A ⊆ S₂`; on `A` the field `V` is controlled by finitely many
scalar components `W k` on selected sets `Ak k`; each component obeys an `L²` cone bound from
`Ak k` into `S₂` (as `cone_l2_two` gives, with `a = J·2e^{-2κL}`, `b = J·2/κ²`); the source
`H k` is bounded by `G` (the contracted `dsF v`) and `C_acc ‖V‖` (the connection terms); and
`V = 0` on `S₂ \ A`. If the coefficient is at most `1/2`, then
`∫_A ‖V‖² ≤ 4 C_lin N b ∫_{S₂} G²`. -/
theorem collar_assembly {ι : Type*} [Fintype ι] {A S₂ : Set X} (hA : MeasurableSet A)
    (hS₂ : MeasurableSet S₂) (hAS : A ⊆ S₂) {Ak : ι → Set X} (hAk : ∀ k, MeasurableSet (Ak k))
    {E : Type*} [NormedAddCommGroup E] {V : X → E} {W H : ι → X → ℂ} {G : X → ℝ≥0∞}
    (hW : ∀ k, Measurable (W k)) (hV : Measurable fun p => ‖V p‖ₑ) (hG : Measurable G)
    {a b Clin Cacc : ℝ≥0∞}
    (hk : ∀ k, ∫⁻ p in Ak k, ‖W k p‖ₑ ^ 2 ∂μ ≤
      a * ∫⁻ p in S₂, ‖W k p‖ₑ ^ 2 ∂μ + b * ∫⁻ p in S₂, ‖H k p‖ₑ ^ 2 ∂μ)
    (hsel : ∀ p ∈ A, ‖V p‖ₑ ^ 2 ≤ Clin * ∑ k, (Ak k).indicator (fun p => ‖W k p‖ₑ ^ 2) p)
    {Cw : ℝ≥0∞} (hWV : ∀ k, ∀ p ∈ S₂, ‖W k p‖ₑ ^ 2 ≤ Cw * ‖V p‖ₑ ^ 2)
    (hHG : ∀ k, ∀ p ∈ S₂, ‖H k p‖ₑ ^ 2 ≤ 2 * G p ^ 2 + 2 * Cacc ^ 2 * ‖V p‖ₑ ^ 2)
    (hV0 : ∀ p ∈ S₂ \ A, V p = 0)
    (hsmall : Clin * Fintype.card ι * (a * Cw + 2 * b * Cacc ^ 2) ≤ 2⁻¹)
    (hfin : ∫⁻ p in A, ‖V p‖ₑ ^ 2 ∂μ ≠ ∞) :
    ∫⁻ p in A, ‖V p‖ₑ ^ 2 ∂μ ≤ 2 * (Clin * Fintype.card ι * (2 * b) * ∫⁻ p in S₂, G p ^ 2 ∂μ) := by
  set Q := ∫⁻ p in A, ‖V p‖ₑ ^ 2 ∂μ
  set Γ := ∫⁻ p in S₂, G p ^ 2 ∂μ
  -- `V` vanishes off `A` inside `S₂`, so its `S₂`-integral is its `A`-integral
  have hQ : ∫⁻ p in S₂, ‖V p‖ₑ ^ 2 ∂μ = Q := by
    rw [← lintegral_inter_add_sdiff _ S₂ hA, inter_eq_right.2 hAS]
    rw [setLIntegral_congr_fun (hS₂.diff hA) (g := fun _ => 0) fun p hp => by simp [hV0 p hp]]
    simp only [lintegral_const, zero_mul, add_zero]
    rfl
  have hWk : ∀ k, ∫⁻ p in S₂, ‖W k p‖ₑ ^ 2 ∂μ ≤ Cw * Q := fun k => by
    rw [← hQ, ← lintegral_const_mul _ (hV.pow_const 2)]
    exact setLIntegral_mono' hS₂ fun p hp => hWV k p hp
  have hHk : ∀ k, ∫⁻ p in S₂, ‖H k p‖ₑ ^ 2 ∂μ ≤ 2 * Γ + 2 * Cacc ^ 2 * Q := fun k => by
    calc ∫⁻ p in S₂, ‖H k p‖ₑ ^ 2 ∂μ ≤ ∫⁻ p in S₂, (2 * G p ^ 2 + 2 * Cacc ^ 2 * ‖V p‖ₑ ^ 2) ∂μ :=
          setLIntegral_mono' hS₂ (hHG k)
      _ = ∫⁻ p in S₂, 2 * G p ^ 2 ∂μ + ∫⁻ p in S₂, 2 * Cacc ^ 2 * ‖V p‖ₑ ^ 2 ∂μ :=
          lintegral_add_left ((hG.pow_const 2).const_mul 2) _
      _ = 2 * Γ + 2 * Cacc ^ 2 * Q := by
          rw [lintegral_const_mul _ (hG.pow_const 2), lintegral_const_mul _ (hV.pow_const 2), hQ]
  have hsum : Q ≤ Clin * ∑ k, ∫⁻ p in Ak k, ‖W k p‖ₑ ^ 2 ∂μ := by
    calc Q ≤ ∫⁻ p in A, Clin * ∑ k, (Ak k).indicator (fun p => ‖W k p‖ₑ ^ 2) p ∂μ :=
          setLIntegral_mono' hA hsel
      _ ≤ ∫⁻ p, Clin * ∑ k, (Ak k).indicator (fun p => ‖W k p‖ₑ ^ 2) p ∂μ :=
          setLIntegral_le_lintegral _ _
      _ = Clin * ∑ k, ∫⁻ p in Ak k, ‖W k p‖ₑ ^ 2 ∂μ := by
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun k _ =>
            ((hW k).eNorm.pow_const 2).indicator (hAk k)), lintegral_finsetSum _ fun k _ =>
            ((hW k).eNorm.pow_const 2).indicator (hAk k)]
          congr 1
          exact Finset.sum_congr rfl fun k _ => lintegral_indicator (hAk k) _
  have hmain : Q ≤ Clin * Fintype.card ι * (a * Cw + 2 * b * Cacc ^ 2) * Q +
      Clin * Fintype.card ι * (2 * b) * Γ := by
    calc Q ≤ Clin * ∑ k, ∫⁻ p in Ak k, ‖W k p‖ₑ ^ 2 ∂μ := hsum
      _ ≤ Clin * ∑ _k : ι, (a * (Cw * Q) + b * (2 * Γ + 2 * Cacc ^ 2 * Q)) := by
          gcongr with k
          exact (hk k).trans (by gcongr; exacts [hWk k, hHk k])
      _ = Clin * Fintype.card ι * (a * Cw + 2 * b * Cacc ^ 2) * Q +
          Clin * Fintype.card ι * (2 * b) * Γ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  exact absorb hfin hsmall hmain

/-! ## 2b: the derivative of a frame component along a frame line -/

section Chart

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D

variable (ch : ScatChart)

/-- The frame vector field with frame components `d`. -/
noncomputable def frameVec (d : Fin 3 → ℝ) (z : E3) : E3 := ∑ i, d i • ch.frame z i

/-- The frame component `⟨v, d⟩ = Σ_j d_j v_j` of a one-form. -/
def comp (v : E3 → Vec3C) (d : Fin 3 → ℝ) (z : E3) : ℂ := ∑ j, (d j : ℂ) * v z j

/-- The contraction `u(d, d)` of a symmetric tensor. -/
noncomputable def contr (u : Sym6) (d : Fin 3 → ℝ) : ℂ :=
  ∑ i, ∑ j, ((d i * d j : ℝ) : ℂ) * unsym u i j

/-- `γ_x = -V_d(1/x) = V_d x / x²`, the `x`-component of the direction in scattering units. -/
noncomputable def gammaX (d : Fin 3 → ℝ) (z : E3) : ℝ :=
  fderiv ℝ ch.x z (frameVec ch d z) / ch.x z ^ 2

/-- The connection term `Σ_{ijk} d_i d_j Γs_{kij} v_k`. -/
noncomputable def accTerm (v : E3 → Vec3C) (d : Fin 3 → ℝ) (z : E3) : ℂ :=
  ∑ i, ∑ j, ∑ k, ((d i * d j * ch.Γs z k i j : ℝ) : ℂ) * v z k

theorem unsym_toSym6 (T : Fin 3 → Fin 3 → ℂ) (hT : ∀ i j, T i j = T j i) (i j : Fin 3) :
    unsym (toSym6 T) i j = T i j := by
  have h2' : ((√2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  fin_cases i <;> fin_cases j <;>
    simp [unsym, toSym6, symIdx, symCoef, hT 1 0, hT 2 0, hT 2 1, h2']

theorem unsym_smul (c : ℂ) (u : Sym6) (i j : Fin 3) : unsym (c • u) i j = c * unsym u i j := by
  fin_cases i <;> fin_cases j <;> simp [unsym, mul_div_assoc]

variable {ch} in
theorem hasFDerivAt_x {z : E3} (hz : z ∈ ch.region) : HasFDerivAt ch.x (fderiv ℝ ch.x z) z :=
  ((ch.contDiffOn_x.differentiableOn (by norm_num)).differentiableAt
    (ch.isOpen_region.mem_nhds hz)).hasFDerivAt

/-- The frame derivative of the conjugated field `e^{F/x} v`. -/
theorem frameD_expMul (F : ℝ) {v : E3 → Vec3C} {z : E3} (hz : z ∈ ch.region)
    (hv : DifferentiableAt ℝ v z) (i j : Fin 3) :
    ch.frameD (fun z => (rexp (F / ch.x z) : ℂ) • v z) z i j =
      (rexp (F / ch.x z) : ℂ) * (ch.frameD v z i j +
        ((F * -(fderiv ℝ ch.x z (ch.frame z i)) / ch.x z ^ 2 : ℝ) : ℂ) * v z j) := by
  have hx := hasFDerivAt_x hz
  have hx0 : ch.x z ≠ 0 := (ch.x_pos z hz).ne'
  have hvj : HasFDerivAt (fun z => v z j)
      (((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).comp (fderiv ℝ v z)) z :=
    ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt.comp z hv.hasFDerivAt
  have hprod := (Complex.ofRealCLM.hasFDerivAt.comp z
    ((((hasFDerivAt_inv hx0).comp z hx).const_mul F).exp)).mul hvj
  have hfun : (fun y => ((rexp (F / ch.x y) : ℂ) • v y : Vec3C) j) =
      fun y => (Complex.ofRealCLM (rexp (F * (ch.x y)⁻¹))) * v y j := by
    funext y; simp [div_eq_mul_inv]
  have hp' : HasFDerivAt (fun y => Complex.ofRealCLM (rexp (F * (ch.x y)⁻¹)) * v y j) _ z := hprod
  simp only [ScatChart.frameD]
  rw [hfun, hp'.fderiv, hvj.fderiv]
  simp
  field_simp

theorem frameD_eq_fderiv {v : E3 → Vec3C} {z : E3} (hv : DifferentiableAt ℝ v z) (i j : Fin 3) :
    ch.frameD v z i j = fderiv ℝ v z (ch.frame z i) j := by
  have hvj : HasFDerivAt (fun z => v z j)
      (((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).comp (fderiv ℝ v z)) z :=
    ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt.comp z hv.hasFDerivAt
  simp only [ScatChart.frameD, hvj.fderiv]
  rfl

/-- **The contracted conjugated symmetric gradient.**
`(dsF v)(d, d) = Σ d_i d_j V_i v_j − F γ_x ⟨v, d⟩ − Σ d_i d_j Γs_{kij} v_k`. -/
theorem contr_dsF (F : ℝ) {v : E3 → Vec3C} {z : E3} (hz : z ∈ ch.region)
    (hv : DifferentiableAt ℝ v z) (d : Fin 3 → ℝ) :
    contr (ch.dsF F v z) d = (∑ i, ∑ j, ((d i * d j : ℝ) : ℂ) * ch.frameD v z i j) -
      ((F * gammaX ch d z : ℝ) : ℂ) * comp v d z - accTerm ch v d z := by
  have hsym : ∀ i j, ch.dsym (fun z => (rexp (F / ch.x z) : ℂ) • v z) z i j =
      ch.dsym (fun z => (rexp (F / ch.x z) : ℂ) • v z) z j i := fun i j => by
    simp only [ScatChart.dsym, ScatChart.Γs]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun k _ => by rw [add_comm (ch.Γ z k i j)]
  have hx0 : ch.x z ≠ 0 := (ch.x_pos z hz).ne'
  have hexp : (rexp (-F / ch.x z) : ℂ) = (rexp (F / ch.x z) : ℂ)⁻¹ := by
    rw [neg_div, Real.exp_neg]; push_cast; rfl
  have he0 : (rexp (F / ch.x z) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have hfx : fderiv ℝ ch.x z (frameVec ch d z) = ∑ i, d i * fderiv ℝ ch.x z (ch.frame z i) := by
    simp [frameVec, map_sum, map_smul]
  simp only [contr, ScatChart.dsF, unsym_smul, unsym_toSym6 _ hsym, ScatChart.dsym,
    frameD_expMul ch F hz hv, gammaX, hfx, comp, accTerm, ScatChart.Γs, hexp, Fin.sum_univ_three]
  generalize (rexp (F / ch.x z) : ℂ) = E at *
  have hx0' : (ch.x z : ℂ) ≠ 0 := by exact_mod_cast hx0
  simp only [PiLp.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- **The frame component along a frame line (review point B1).** If `c' = X_d(c)`, then
`d/ds ⟨v, d⟩(c s) = (dsF v)(d, d) + F γ_x ⟨v, d⟩ + Σ d_i d_j Γs_{kij} v_k`: the conjugation weight
is `b = F γ_x` and the connection term goes into the source. -/
theorem hasDerivAt_comp_along (F : ℝ) {v : E3 → Vec3C} {d : Fin 3 → ℝ} {c : ℝ → E3} {s : ℝ}
    (hc : HasDerivAt c (frameVec ch d (c s)) s) (hz : c s ∈ ch.region)
    (hv : DifferentiableAt ℝ v (c s)) :
    HasDerivAt (fun t => comp v d (c t))
      (contr (ch.dsF F v (c s)) d + ((F * gammaX ch d (c s) : ℝ) : ℂ) * comp v d (c s) +
        accTerm ch v d (c s)) s := by
  set Lc : Vec3C →L[ℝ] ℂ :=
    ∑ j, (d j : ℂ) • ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ)
  have hL : ∀ w : Vec3C, Lc w = ∑ j, (d j : ℂ) * w j := fun w => by
    simp [Lc]
  have hcomp : (fun t => comp v d (c t)) = fun t => Lc (v (c t)) := by
    funext t; rw [hL]; rfl
  have hder := (Lc.hasFDerivAt.comp (c s) hv.hasFDerivAt).comp_hasDerivAt s hc
  rw [hcomp, contr_dsF ch F hz hv d]
  convert hder using 1
  · rfl
  rw [ContinuousLinearMap.comp_apply, hL]
  simp only [frameVec, frameD_eq_fderiv ch hv, Fin.sum_univ_three, map_add, map_smul,
    PiLp.add_apply, PiLp.smul_apply, Complex.real_smul]
  push_cast
  ring

end Chart

/-! ## 2c: segments keep the cone and the level set (review point B2) -/

/-- A function that starts at `≥ s` and moves at rate `≤ K` with `K L ≤ s/2` stays `≥ s/2` on
`[0, L]`. -/
theorem half_of_deriv_bound {g g' : ℝ → ℝ} {s K L : ℝ}
    (hg : ∀ σ ∈ Icc (0 : ℝ) L, HasDerivWithinAt g (g' σ) (Icc 0 L) σ)
    (hK : ∀ σ ∈ Icc (0 : ℝ) L, |g' σ| ≤ K) (h0 : s ≤ g 0) (hKL : K * L ≤ s / 2) :
    ∀ σ ∈ Icc (0 : ℝ) L, s / 2 ≤ g σ := by
  intro σ hσ
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hg
    (fun τ hτ => by simpa [Real.norm_eq_abs] using hK τ (Ico_subset_Icc_self hτ)) σ hσ
  rw [Real.norm_eq_abs, sub_zero] at h
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 ⟨le_rfl, hσ.1.trans hσ.2⟩)
  have : K * σ ≤ K * L := mul_le_mul_of_nonneg_left hσ.2 hK0
  have := (abs_le.1 h).1
  linarith

/-- **The level of `Φ` along a segment (B2).** Let `φ = Φ ∘ c` on `[0, L]`, with `φ' = ⟨∇Φ, ċ⟩`.
Assume `φ'(0) ≥ s`, the Lipschitz bound `|φ σ − φ 0| ≤ σ` (`Φ` 1-Lipschitz, speed `≤ 1`), the
Hessian bound `|φ''| ≤ 2/φ + C_a` wherever `φ ≥ t₀/2` (`C_a` from the acceleration of the line), and
`t₀ ≥ 8L/s`, `C_a L ≤ s/8`, `φ 0 ≥ t₀`, `0 < s ≤ 1`, `L > 0`. Then `φ' ≥ s/2` and `φ ≥ φ 0`
on `[0, L]`. -/
theorem level_along_segment {φ φ' φ'' : ℝ → ℝ} {s L t₀ Ca : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hL : 0 < L) (ht₀ : 8 * L / s ≤ t₀) (hCaL : Ca * L ≤ s / 8)
    (hφ : ∀ σ ∈ Icc (0 : ℝ) L, HasDerivWithinAt φ (φ' σ) (Icc 0 L) σ)
    (hφ' : ∀ σ ∈ Icc (0 : ℝ) L, HasDerivWithinAt φ' (φ'' σ) (Icc 0 L) σ)
    (h0 : t₀ ≤ φ 0) (hd0 : s ≤ φ' 0) (hlip : ∀ σ ∈ Icc (0 : ℝ) L, |φ σ - φ 0| ≤ σ)
    (hhess : ∀ σ ∈ Icc (0 : ℝ) L, t₀ / 2 ≤ φ σ → |φ'' σ| ≤ 2 / φ σ + Ca) :
    ∀ σ ∈ Icc (0 : ℝ) L, s / 2 ≤ φ' σ ∧ φ 0 ≤ φ σ := by
  have h8 : 8 * L ≤ t₀ * s := by rwa [div_le_iff₀ hs] at ht₀
  have ht₀ : 0 < t₀ := by nlinarith
  -- along the whole segment `φ ≥ 7 t₀ / 8`
  have hlow : ∀ σ ∈ Icc (0 : ℝ) L, 7 * t₀ / 8 ≤ φ σ := fun σ hσ => by
    have := (abs_le.1 (hlip σ hσ)).1
    have : L ≤ t₀ / 8 := by nlinarith [mul_le_mul_of_nonneg_left hs1 (le_of_lt ht₀)]
    linarith [hσ.2]
  set K := 16 / (7 * t₀) + Ca
  have hK : ∀ σ ∈ Icc (0 : ℝ) L, |φ'' σ| ≤ K := fun σ hσ => by
    have hφσ := hlow σ hσ
    refine (hhess σ hσ (by linarith)).trans ?_
    have : 2 / φ σ ≤ 16 / (7 * t₀) := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith
    linarith
  have hKL : K * L ≤ s / 2 := by
    have : 16 / (7 * t₀) * L ≤ 2 * s / 7 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    simp only [K, add_mul]; linarith
  have hd := half_of_deriv_bound hφ' hK hd0 hKL
  have hmono : MonotoneOn φ (Icc 0 L) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := φ') (convex_Icc 0 L)
      (fun σ hσ => (hφ σ hσ).continuousWithinAt) (fun σ hσ => ?_) (fun σ hσ => ?_)
    · rw [interior_Icc] at hσ ⊢
      exact (hφ σ (Ioo_subset_Icc_self hσ)).mono Ioo_subset_Icc_self
    · rw [interior_Icc] at hσ
      linarith [hd σ (Ioo_subset_Icc_self hσ)]
  exact fun σ hσ => ⟨hd σ hσ, hmono ⟨le_rfl, hL.le⟩ hσ hσ.1⟩

/-! ## 2d: bounds on the frame components -/

section Bounds

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D

theorem norm_unsym_le (u : Sym6) (i j : Fin 3) : ‖unsym u i j‖ ≤ ‖u‖ := by
  have h2 : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have hk : ∀ k, ‖u k‖ ≤ ‖u‖ := fun k => PiLp.norm_apply_le u k
  have hd : ∀ k, ‖u k / ((√2 : ℝ) : ℂ)‖ ≤ ‖u‖ := fun k => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_self (norm_nonneg _) h2).trans (hk k)
  have hd' : ∀ k, ‖u k‖ / |√2| ≤ ‖u‖ := fun k => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_self (norm_nonneg _) h2).trans (hk k)
  fin_cases i <;> fin_cases j <;> simp [unsym, hk, hd']

/-- `|u(d, d)| ≤ 9 ‖u‖` for frame components `|d_i| ≤ 1`. -/
theorem norm_contr_le (u : Sym6) {d : Fin 3 → ℝ} (hd : ∀ i, |d i| ≤ 1) :
    ‖contr u d‖ ≤ 9 * ‖u‖ := by
  have hterm : ∀ i j, ‖((d i * d j : ℝ) : ℂ) * unsym u i j‖ ≤ ‖u‖ := fun i j => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have : |d i| * |d j| ≤ 1 := by
      nlinarith [hd i, hd j, abs_nonneg (d i), abs_nonneg (d j)]
    nlinarith [norm_unsym_le u i j, norm_nonneg u, norm_nonneg (unsym u i j),
      mul_nonneg (abs_nonneg (d i)) (abs_nonneg (d j))]
  calc ‖contr u d‖ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖((d i * d j : ℝ) : ℂ) * unsym u i j‖ := by
        unfold contr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ‖u‖ := by gcongr with i _ j _; exact hterm i j
    _ = 9 * ‖u‖ := by simp; ring

/-- `|⟨v, d⟩| ≤ 3 ‖v‖` for `|d_i| ≤ 1`. -/
theorem norm_comp_le (v : E3 → Vec3C) {d : Fin 3 → ℝ} (hd : ∀ i, |d i| ≤ 1) (z : E3) :
    ‖comp v d z‖ ≤ 3 * ‖v z‖ := by
  have hterm : ∀ j, ‖(d j : ℂ) * v z j‖ ≤ ‖v z‖ := fun j => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [hd j, PiLp.norm_apply_le (v z) j, abs_nonneg (d j), norm_nonneg (v z j)]
  calc ‖comp v d z‖ ≤ ∑ j : Fin 3, ‖(d j : ℂ) * v z j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3, ‖v z‖ := by gcongr with j _; exact hterm j
    _ = 3 * ‖v z‖ := by simp

/-- `|Σ d_i d_j Γs_{kij} v_k| ≤ 27 Γ_B ‖v‖` for `|d_i| ≤ 1` and `|Γs| ≤ Γ_B`. -/
theorem norm_accTerm_le (ch : ScatChart) (v : E3 → Vec3C) {d : Fin 3 → ℝ} (hd : ∀ i, |d i| ≤ 1)
    {z : E3} {ΓB : ℝ} (hΓ : ∀ k i j, |ch.Γs z k i j| ≤ ΓB) :
    ‖accTerm ch v d z‖ ≤ 27 * ΓB * ‖v z‖ := by
  have hterm : ∀ i j k, ‖((d i * d j * ch.Γs z k i j : ℝ) : ℂ) * v z k‖ ≤ ΓB * ‖v z‖ :=
    fun i j k => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |d i| * |d j| ≤ 1 := by
        nlinarith [hd i, hd j, abs_nonneg (d i), abs_nonneg (d j)]
      have hΓ0 : 0 ≤ ΓB := (abs_nonneg _).trans (hΓ k i j)
      have h2 : |d i| * |d j| * |ch.Γs z k i j| ≤ ΓB := by
        nlinarith [hΓ k i j, abs_nonneg (ch.Γs z k i j), mul_nonneg (abs_nonneg (d i))
          (abs_nonneg (d j))]
      exact mul_le_mul h2 (PiLp.norm_apply_le (v z) k) (norm_nonneg _) hΓ0
  calc ‖accTerm ch v d z‖
      ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ‖((d i * d j * ch.Γs z k i j : ℝ) : ℂ) * v z k‖ := by
        unfold accTerm
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ∑ _k : Fin 3, ΓB * ‖v z‖ := by
        gcongr with i _ j _ k _; exact hterm i j k
    _ = 27 * ΓB * ‖v z‖ := by simp; ring

end Bounds

/-! ## 2d: continuity on the region -/

section Cont

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D

variable (ch : ScatChart)

theorem continuousOn_frameD {u : E3 → Vec3C} (hu : ContDiffOn ℝ 1 u ch.region) (i j : Fin 3) :
    ContinuousOn (fun z => ch.frameD u z i j) ch.region := by
  have huj : ContDiffOn ℝ 1 (fun z => u z j) ch.region :=
    ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn hu
  have hf := huj.continuousOn_fderiv_of_isOpen ch.isOpen_region le_rfl
  exact hf.clm_apply ((ch.contDiff_frame i).continuous.continuousOn)

theorem continuousOn_Γs (k i j : Fin 3) : ContinuousOn (fun z => ch.Γs z k i j) ch.region :=
  (((ch.contDiff_Γ k i j).continuous.add (ch.contDiff_Γ k j i).continuous).div_const 2).continuousOn

theorem continuousOn_dsym {u : E3 → Vec3C} (hu : ContDiffOn ℝ 1 u ch.region) (i j : Fin 3) :
    ContinuousOn (fun z => ch.dsym u z i j) ch.region := by
  simp only [ScatChart.dsym]
  refine (((continuousOn_frameD ch hu i j).add (continuousOn_frameD ch hu j i)).div_const 2).sub
    (continuousOn_finsetSum _ fun k _ => ?_)
  exact (Complex.continuous_ofReal.comp_continuousOn (continuousOn_Γs ch k i j)).mul
    ((PiLp.continuous_apply 2 _ k).comp_continuousOn hu.continuousOn)

theorem continuous_toSym6 : Continuous toSym6 := by
  unfold toSym6
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k =>
    continuous_const.mul ((continuous_apply _).comp (continuous_apply _)))

theorem continuousOn_dsF (F : ℝ) {v : E3 → Vec3C} (hv : ContDiff ℝ 1 v) :
    ContinuousOn (ch.dsF F v) ch.region := by
  have hu : ContDiffOn ℝ 1 (fun z => ((rexp (F / ch.x z) : ℝ) : ℂ) • v z) ch.region :=
    ((ch.contDiffOn_expC F).of_le (by norm_num)).smul hv.contDiffOn
  have hT : ContinuousOn
      (fun z => toSym6 (ch.dsym (fun z => ((rexp (F / ch.x z) : ℝ) : ℂ) • v z) z))
      ch.region := by
    unfold toSym6
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun k => ?_)
    exact continuousOn_const.mul (continuousOn_dsym ch hu _ _)
  have he : ContinuousOn (fun z => ((rexp (-F / ch.x z) : ℝ) : ℂ)) ch.region :=
    (ch.contDiffOn_expC (-F)).continuousOn
  exact he.smul hT

theorem continuousOn_gammaX (d : Fin 3 → ℝ) : ContinuousOn (gammaX ch d) ch.region := by
  have hx := ch.contDiffOn_x
  have hf := hx.continuousOn_fderiv_of_isOpen ch.isOpen_region (by norm_num)
  have hV : Continuous (frameVec ch d) := by
    unfold frameVec
    exact continuous_finsetSum _ fun i _ =>
      (continuous_const (y := d i)).smul (ch.contDiff_frame i).continuous
  refine (hf.clm_apply hV.continuousOn).div (hx.continuousOn.pow 2) fun z hz => ?_
  exact pow_ne_zero _ (ch.x_pos z hz).ne'

end Cont

/-! ## 2d: measurability and continuity of the pieces -/

section Meas

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D

theorem continuous_unsym (i j : Fin 3) : Continuous fun u : Sym6 => unsym u i j := by
  have hk : ∀ k : Fin 6, Continuous fun u : Sym6 => u k := fun k => PiLp.continuous_apply 2 _ k
  fin_cases i <;> fin_cases j <;>
    simp only [unsym, Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val] <;>
    first | exact hk _ | exact (hk _).div_const _

theorem continuous_contr (d : Fin 3 → ℝ) : Continuous fun u : Sym6 => contr u d := by
  unfold contr
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_unsym i j)

variable (ch : ScatChart)

theorem measurable_frameD {F : ℝ} {v : E3 → Vec3C} (i j : Fin 3) :
    Measurable fun z => ch.frameD (fun z => ((rexp (F / ch.x z) : ℝ) : ℂ) • v z) z i j := by
  simp only [ScatChart.frameD]
  have hf := measurable_fderiv ℝ (fun z => (((rexp (F / ch.x z) : ℝ) : ℂ) • v z) j)
  have hfr : Measurable fun z => ch.frame z i := (ch.contDiff_frame i).continuous.measurable
  exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E3) (F := ℂ)).continuous.measurable.comp
    (hf.prodMk hfr)

theorem measurable_dsF (hx : Measurable ch.x) (F : ℝ) {v : E3 → Vec3C} (hv : Continuous v) :
    Measurable (ch.dsF F v) := by
  have hΓ : ∀ k i j, Measurable fun z => ch.Γs z k i j := fun k i j =>
    (((ch.contDiff_Γ k i j).continuous.add (ch.contDiff_Γ k j i).continuous).div_const
      2).measurable
  have hdsym : ∀ i j, Measurable fun z =>
      ch.dsym (fun z => ((rexp (F / ch.x z) : ℝ) : ℂ) • v z) z i j := fun i j => by
    simp only [ScatChart.dsym]
    refine (((measurable_frameD ch i j).add
      (measurable_frameD ch j i)).div_const 2).sub
      (Finset.measurable_sum _ fun k _ => ?_)
    refine (Complex.measurable_ofReal.comp (hΓ k i j)).mul ?_
    have : Measurable fun z => ((rexp (F / ch.x z) : ℝ) : ℂ) • v z :=
      (Complex.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.div hx))).smul
        hv.measurable
    exact (PiLp.continuous_apply 2 _ k).measurable.comp this
  have hT : Measurable fun z =>
      toSym6 (ch.dsym (fun z => ((rexp (F / ch.x z) : ℝ) : ℂ) • v z) z) := by
    unfold toSym6
    exact (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun k =>
      measurable_const.mul (hdsym _ _))
  exact (Complex.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_const.div hx))).smul hT

end Meas

/-! ## 2d: the collar geometry and the collar Poincaré estimate -/

section Collar

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D

/-- **The collar geometry**, as data and hypotheses (each to be discharged for a concrete chart by a
later rung; none of them mentions `v` or `F`).
* `A` is `𝒞 ∩ {Φ ≥ t}` and `S₂ ⊇ A` is `A ∪ Ω₂ᶜ`, where the fields vanish off `A`.
* `dir k`, `k : ι`, is a finite list of frame directions with `|dir k i| ≤ 1`; `Ak k` is the
  set where direction `k` is selected, and `select` is the uniform invertibility (constant `Clin`)
  of `w ↦ (⟨w, dir k⟩)_{k selected}`.
* `T k s p` is the flow of the frame field `X_{dir k}` (`flow`), jointly measurable, `T k 0 = id`;
  segments of length `L` from `Ak k` stay in the region (`inRegion`), and the pushforward of the
  measure from `Ak k` is at most `J` times the measure on `S₂` (`push`: shift invariance of
  `{Φ ≥ t}` plus the Jacobian bound; `level_along_segment` is the lemma behind the invariance).
* `cone ≤ γ_x` along the segments (`half_of_deriv_bound` gives it from the start value).
* `|Γs| ≤ ΓB` on `S₂`, and `x` is measurable. -/
structure CollarGeom (ch : ScatChart) (r : ℝ) where
  ι : Type
  [fin : Fintype ι]
  dir : ι → Fin 3 → ℝ
  dir_le : ∀ k i, |dir k i| ≤ 1
  A : Set E3
  S₂ : Set E3
  measurableSet_A : MeasurableSet A
  measurableSet_S₂ : MeasurableSet S₂
  A_subset : A ⊆ S₂
  Ak : ι → Set E3
  measurableSet_Ak : ∀ k, MeasurableSet (Ak k)
  Clin : ℝ≥0∞
  select : ∀ p ∈ A, ∀ w : Vec3C,
    ‖w‖ₑ ^ 2 ≤ Clin * ∑ k, (Ak k).indicator (fun _ => ‖∑ j, (dir k j : ℂ) * w j‖ₑ ^ 2) p
  L : ℝ
  L_pos : 0 < L
  T : ι → ℝ → E3 → E3
  measurable_T : ∀ k, Measurable fun q : ℝ × E3 => T k q.1 q.2
  T_zero : ∀ k p, T k 0 p = p
  flow : ∀ k, ∀ p ∈ Ak k, ∀ s ∈ Icc (0 : ℝ) L,
    HasDerivAt (fun s => T k s p) (frameVec ch (dir k) (T k s p)) s
  inRegion : ∀ k, ∀ p ∈ Ak k, ∀ s ∈ Icc (0 : ℝ) L, T k s p ∈ ch.region
  J : ℝ≥0∞
  push : ∀ k, ∀ s ∈ Icc (0 : ℝ) L, ∀ g : E3 → ℝ≥0∞, Measurable g →
    ∫⁻ p in Ak k, g (T k s p) ∂ch.measureF r ≤ J * ∫⁻ p in S₂, g p ∂ch.measureF r
  cone : ℝ
  cone_pos : 0 < cone
  cone_le : ∀ k, ∀ p ∈ Ak k, ∀ s ∈ Icc (0 : ℝ) L, cone ≤ gammaX ch (dir k) (T k s p)
  ΓB : ℝ
  Γs_le : ∀ z ∈ S₂, ∀ k i j, |ch.Γs z k i j| ≤ ΓB
  measurable_x : Measurable ch.x

attribute [instance] CollarGeom.fin

variable {ch : ScatChart} {r : ℝ}

theorem continuous_comp {v : E3 → Vec3C} (hv : Continuous v) (d : Fin 3 → ℝ) :
    Continuous (comp v d) := by
  unfold comp
  exact continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((PiLp.continuous_apply 2 _ j).comp hv)

theorem continuous_accTerm {v : E3 → Vec3C} (hv : Continuous v) (d : Fin 3 → ℝ) :
    Continuous (accTerm ch v d) := by
  unfold accTerm
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun k _ => ?_
  refine (Complex.continuous_ofReal.comp (continuous_const.mul ?_)).mul
    ((PiLp.continuous_apply 2 _ k).comp hv)
  exact ((ch.contDiff_Γ k i j).continuous.add (ch.contDiff_Γ k j i).continuous).div_const 2

theorem sq_bound_aux {h u c w : ℝ} (h0 : 0 ≤ h) (hu : 0 ≤ u) (hc : 0 ≤ c) (hw : 0 ≤ w)
    (hh : h ≤ 9 * u + c * w) :
    ENNReal.ofReal h ^ 2 ≤
      2 * (9 * ENNReal.ofReal u) ^ 2 + 2 * ENNReal.ofReal c ^ 2 * ENNReal.ofReal w ^ 2 := by
  have e : ENNReal.ofReal (2 * (9 * u) ^ 2 + 2 * c ^ 2 * w ^ 2) =
      2 * (9 * ENNReal.ofReal u) ^ 2 + 2 * ENNReal.ofReal c ^ 2 * ENNReal.ofReal w ^ 2 := by
    rw [ENNReal.ofReal_add (show 0 ≤ 2 * (9 * u) ^ 2 by positivity)
        (show 0 ≤ 2 * c ^ 2 * w ^ 2 by positivity),
      ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num),
      ENNReal.ofReal_mul (show 0 ≤ 2 * c ^ 2 by positivity),
      ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num),
      ENNReal.ofReal_pow (show 0 ≤ 9 * u by positivity), ENNReal.ofReal_pow hc,
      ENNReal.ofReal_pow hw, ENNReal.ofReal_mul (show (0 : ℝ) ≤ 9 by norm_num)]
    norm_num
  rw [← e, ← ENNReal.ofReal_pow h0]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (9 * u - c * w), mul_nonneg hc hw])

/-- The source along direction `k`: `(dsF v)(d, d)` plus the connection term. -/
noncomputable def src (ch : ScatChart) (F : ℝ) (v : E3 → Vec3C) (d : Fin 3 → ℝ) (z : E3) : ℂ :=
  contr (ch.dsF F v z) d + accTerm ch v d z

/-- **The uniform collar Poincaré estimate (lemma 5b), for `C¹` fields.** Let `v` be a `C¹`
one-form vanishing on `S₂ \ A` (beyond `Σ₂`), with `∫_A ‖v‖² < ∞`. Write `κ = F · cone`. If
`C_lin N (9 J·2e^{-2κL} + 2 J (2/κ²) (27 Γ_B)²) ≤ 1/2`, then
`∫_A ‖v‖² ≤ 2 C_lin N · 2 J (2/κ²) ∫_{S₂} (9 ‖dsF v‖)²`.
The constant does not involve `t`, `δ`, `W` or the slab: those enter only through the sets `A`,
`S₂` of `CollarGeom`. -/
theorem collar_poincare (G : CollarGeom ch r) {F : ℝ} (hF : 0 < F) {v : E3 → Vec3C}
    (hv : ContDiff ℝ 1 v) (hv0 : ∀ p ∈ G.S₂ \ G.A, v p = 0)
    (hfin : ∫⁻ p in G.A, ‖v p‖ₑ ^ 2 ∂ch.measureF r ≠ ∞)
    (hsmall : G.Clin * Fintype.card G.ι *
      ((G.J * ENNReal.ofReal (2 * Real.exp (-(2 * (F * G.cone) * G.L)))) * 9 +
        2 * (G.J * ENNReal.ofReal (2 / (F * G.cone) ^ 2)) * ENNReal.ofReal (27 * G.ΓB) ^ 2) ≤ 2⁻¹) :
    ∫⁻ p in G.A, ‖v p‖ₑ ^ 2 ∂ch.measureF r ≤
      2 * (G.Clin * Fintype.card G.ι * (2 * (G.J * ENNReal.ofReal (2 / (F * G.cone) ^ 2))) *
        ∫⁻ p in G.S₂, (9 * ‖ch.dsF F v p‖ₑ) ^ 2 ∂ch.measureF r) := by
  set μ := ch.measureF r
  have : SFinite μ := by simp only [μ, ScatChart.measureF]; infer_instance
  have hκ : 0 < F * G.cone := mul_pos hF G.cone_pos
  have hL := G.L_pos
  have hvc := hv.continuous
  have hdsFm := measurable_dsF ch G.measurable_x F hvc
  have hsrcm : ∀ k, Measurable (src ch F v (G.dir k)) := fun k =>
    ((continuous_contr (G.dir k)).measurable.comp hdsFm).add
      (continuous_accTerm hvc (G.dir k)).measurable
  have hcm : ∀ k, Measurable (comp v (G.dir k)) := fun k => (continuous_comp hvc _).measurable
  -- the pointwise cone bound along each segment
  have hpt : ∀ k, ∀ p ∈ G.Ak k, ‖comp v (G.dir k) p‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * Real.exp (-(2 * (F * G.cone) * G.L))) *
        ‖comp v (G.dir k) (G.T k G.L p)‖ₑ ^ 2 + ENNReal.ofReal (2 / (F * G.cone)) *
        ∫⁻ s in Ioc (0 : ℝ) G.L, ENNReal.ofReal (Real.exp (-((F * G.cone) * s))) *
          ‖src ch F v (G.dir k) (G.T k s p)‖ₑ ^ 2 := by
    intro k p hp
    set d := G.dir k
    have hcT : ContinuousOn (fun s => G.T k s p) (Icc 0 G.L) := fun s hs =>
      (G.flow k p hp s hs).continuousAt.continuousWithinAt
    have hmaps : MapsTo (fun s => G.T k s p) (Icc 0 G.L) ch.region := fun s hs =>
      G.inRegion k p hp s hs
    have hgc : ContinuousOn (fun σ => gammaX ch d (G.T k σ p)) (Icc 0 G.L) :=
      (continuousOn_gammaX ch d).comp hcT hmaps
    set b : ℝ → ℂ := fun s => ((F * gammaX ch d (G.T k (projIcc 0 G.L hL.le s) p) : ℝ) : ℂ)
    have hb : Continuous b := by
      have : Continuous fun s => gammaX ch d (G.T k (projIcc 0 G.L hL.le s) p) :=
        hgc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
          fun s => (projIcc 0 G.L hL.le s).2
      exact Complex.continuous_ofReal.comp (continuous_const.mul this)
    have hpr : ∀ s ∈ Icc (0 : ℝ) G.L, ((projIcc 0 G.L hL.le s : Icc 0 G.L) : ℝ) = s :=
      fun s hs => by rw [projIcc_of_mem _ hs]
    have hbκ : ∀ s ∈ Icc (0 : ℝ) G.L, F * G.cone ≤ (b s).re := fun s hs => by
      simp only [b, Complex.ofReal_re, hpr s hs]
      exact mul_le_mul_of_nonneg_left (G.cone_le k p hp s hs) hF.le
    have hw : ContinuousOn (fun s => comp v d (G.T k s p)) (Icc 0 G.L) :=
      (continuous_comp hvc d).comp_continuousOn hcT
    have hh : ContinuousOn (fun s => src ch F v d (G.T k s p)) (Icc 0 G.L) := by
      have : ContinuousOn (src ch F v d) ch.region :=
        ((continuous_contr d).comp_continuousOn (continuousOn_dsF ch F hv)).add
          (continuous_accTerm hvc d).continuousOn
      exact this.comp hcT hmaps
    have hd : ∀ s ∈ Ioo (0 : ℝ) G.L, HasDerivAt (fun s => comp v d (G.T k s p))
        (src ch F v d (G.T k s p) + b s * comp v d (G.T k s p)) s := fun s hs => by
      have hs' := Ioo_subset_Icc_self hs
      have hder := hasDerivAt_comp_along ch F (G.flow k p hp s hs') (G.inRegion k p hp s hs')
        ((hv.differentiable one_ne_zero) _)
      convert hder using 1
      simp only [src, b, hpr s hs']
      ring
    have := pointwise_enorm_of_ode hκ hL.le hb hbκ hw hh hd
    simpa only [G.T_zero] using this
  -- the `L²` bound for each direction
  have hk : ∀ k, ∫⁻ p in G.Ak k, ‖comp v (G.dir k) p‖ₑ ^ 2 ∂μ ≤
      (G.J * ENNReal.ofReal (2 * Real.exp (-(2 * (F * G.cone) * G.L)))) *
        ∫⁻ p in G.S₂, ‖comp v (G.dir k) p‖ₑ ^ 2 ∂μ +
      (G.J * ENNReal.ofReal (2 / (F * G.cone) ^ 2)) *
        ∫⁻ p in G.S₂, ‖src ch F v (G.dir k) p‖ₑ ^ 2 ∂μ := fun k =>
    cone_l2_two (G.measurableSet_Ak k) (G.measurable_T k) (hcm k) (hsrcm k) hκ hL.le (G.push k)
      (hpt k)
  have hΓ0 : ∀ p ∈ G.S₂, 0 ≤ G.ΓB := fun p hp => (abs_nonneg _).trans (G.Γs_le p hp 0 0 0)
  refine collar_assembly (μ := μ) G.measurableSet_A G.measurableSet_S₂ G.A_subset
    G.measurableSet_Ak (V := v) (W := fun k => comp v (G.dir k))
    (H := fun k => src ch F v (G.dir k)) (G := fun p => 9 * ‖ch.dsF F v p‖ₑ) hcm
    hvc.measurable.eNorm (measurable_const.mul hdsFm.eNorm) hk ?_ (Cw := 9) ?_
    (Cacc := ENNReal.ofReal (27 * G.ΓB)) ?_ hv0 hsmall hfin
  · intro p hp
    refine (G.select p hp (v p)).trans_eq ?_
    congr 1
  · intro k p _
    have h3 := norm_comp_le v (G.dir_le k) p
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), show (9 : ℝ≥0∞) = ENNReal.ofReal 9 by simp,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg (comp v (G.dir k) p)])
  · intro k p hp
    have hc := norm_contr_le (ch.dsF F v p) (G.dir_le k)
    have ha := norm_accTerm_le ch v (G.dir_le k) (G.Γs_le p hp)
    have hH : ‖src ch F v (G.dir k) p‖ ≤ 9 * ‖ch.dsF F v p‖ + 27 * G.ΓB * ‖v p‖ :=
      (norm_add_le _ _).trans (add_le_add hc ha)
    have h0 : 0 ≤ 27 * G.ΓB := by linarith [hΓ0 p hp]
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm]
    exact sq_bound_aux (norm_nonneg _) (norm_nonneg _) h0 (norm_nonneg _) hH

end Collar

end MathlibExt.Analysis.Scattering.ScatCollarPoincare3D
