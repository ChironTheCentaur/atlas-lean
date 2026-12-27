/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanAvgSlab3D
public import MathlibExt.Analysis.Scattering.HabermanLemma52Sphere3D
public import MathlibExt.Analysis.Scattering.HabermanLemma33Strichartz3D

/-!
# MS4 Q3a: two-band area on the sphere (the geometric core of (qavg) at `p = 2`)

`σ{ω ∈ S² : |⟨ω, u₁⟩| ≤ a, |⟨ω, u₂⟩ − κ| ≤ b} ≤ 48 a b` for orthonormal `u₁, u₂` and
`0 ≤ κ ≤ 1/2`. Haberman's modulation condition `habMod τ F k ≤ ν` at `|k| ≤ τ/4` puts
`ω = k/|k|` (in the rotated frame) in such a set with `a ≍ b ≍ ν/|k|`, which gives (qavg) at
`p = 2` for `λ ≪ τ` without the `τ`-average.
Proof: polar formula, and for fixed `y₀, y₂` the map `y₁ ↦ y₁ − κ|y|` has slope `≥ 1 − κ ≥ 1/2`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace MathlibExt.Analysis.Scattering.HabermanAvgInterp3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The Euclidean norm in coordinates. -/
def eNorm3 (y : Fin 3 → ℝ) : ℝ := √(y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)

theorem abs_eNorm3_sub_le {y y' : Fin 3 → ℝ} (h0 : y 0 = y' 0) (h2 : y 2 = y' 2) :
    |eNorm3 y - eNorm3 y'| ≤ |y 1 - y' 1| := by
  unfold eNorm3
  rw [h0, h2]
  set s := y' 0 ^ 2 + y' 2 ^ 2
  have hs : 0 ≤ s := by positivity
  have e1 : y' 0 ^ 2 + y 1 ^ 2 + y' 2 ^ 2 = s + y 1 ^ 2 := by ring
  have e2 : y' 0 ^ 2 + y' 1 ^ 2 + y' 2 ^ 2 = s + y' 1 ^ 2 := by ring
  rw [e1, e2]
  -- `t ↦ √(s + t²)` is the norm of `(√s, t)`, so 1-Lipschitz
  set p := √(s + y 1 ^ 2)
  set q := √(s + y' 1 ^ 2)
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hp2 : p ^ 2 = s + y 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hq2 : q ^ 2 = s + y' 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hpy : |y 1| ≤ p := Real.abs_le_sqrt (by nlinarith)
  have hqy : |y' 1| ≤ q := Real.abs_le_sqrt (by nlinarith)
  rw [abs_le]
  constructor <;> nlinarith [abs_le.1 hpy, abs_le.1 hqy, abs_nonneg (y 1 - y' 1),
    le_abs_self (y 1 - y' 1), neg_abs_le (y 1 - y' 1), sq_nonneg (p - q), sq_nonneg (p + q)]

/-- The coordinate box-with-a-tilted-band. -/
def twoBandC (a b κ : ℝ) : Set (Fin 3 → ℝ) :=
  {y | |y 0| ≤ a ∧ |y 2| ≤ 1 ∧ |y 1 - κ * eNorm3 y| ≤ b}

theorem continuous_eNorm3 : Continuous eNorm3 := by
  unfold eNorm3; fun_prop

theorem measurableSet_twoBandC (a b κ : ℝ) : MeasurableSet (twoBandC a b κ) := by
  have h1 : Continuous fun y : Fin 3 → ℝ => |y 1 - κ * eNorm3 y| :=
    ((continuous_apply 1).sub (continuous_const.mul continuous_eNorm3)).abs
  exact ((isClosed_le (continuous_apply 0).abs continuous_const).inter
    ((isClosed_le (continuous_apply 2).abs continuous_const).inter
      (isClosed_le h1 continuous_const))).measurableSet

/-- The fibre in `y₁` has length `≤ 2b/(1−κ) ≤ 4b`. -/
theorem fibre_sub_le {a b κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2) {y y' : Fin 3 → ℝ}
    (hy : y ∈ twoBandC a b κ) (hy' : y' ∈ twoBandC a b κ) (h0 : y 0 = y' 0) (h2 : y 2 = y' 2) :
    |y 1 - y' 1| ≤ 4 * b := by
  have hN := abs_eNorm3_sub_le h0 h2
  have h1 := hy.2.2
  have h1' := hy'.2.2
  have hk : |κ * eNorm3 y - κ * eNorm3 y'| ≤ κ * |y 1 - y' 1| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hκ0]; exact mul_le_mul_of_nonneg_left hN hκ0
  have htri : |y 1 - y' 1| ≤ |y 1 - κ * eNorm3 y| + |y' 1 - κ * eNorm3 y'| +
      |κ * eNorm3 y - κ * eNorm3 y'| := by
    have := abs_sub_le (y 1 - κ * eNorm3 y) (y' 1 - κ * eNorm3 y') 0
    have e : y 1 - y' 1 = (y 1 - κ * eNorm3 y) - (y' 1 - κ * eNorm3 y') +
      (κ * eNorm3 y - κ * eNorm3 y') := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  nlinarith [abs_nonneg (y 1 - y' 1)]

theorem piFinSuccAbove_symm_apply (t : ℝ) (z : Fin 2 → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1).symm (t, z) 0 = z 0 ∧
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1).symm (t, z) 1 = t ∧
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1).symm (t, z) 2 = z 1 := by
  refine ⟨rfl, rfl, rfl⟩

/-- `vol(twoBandC a b κ) ≤ 16 a b`. -/
theorem volume_twoBandC_le {a b κ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2) :
    volume (twoBandC a b κ) ≤ ENNReal.ofReal (16 * a * b) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1
  have hmp : MeasurePreserving e.symm ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ)))
      volume := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 1).symm
  have hT := measurableSet_twoBandC a b κ
  have hT' : MeasurableSet (e.symm ⁻¹' twoBandC a b κ) := e.symm.measurable hT
  set box : Set (Fin 2 → ℝ) := Set.pi univ fun i => Icc (-![a, 1] i) (![a, 1] i)
  have hbox : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hfib : ∀ z : Fin 2 → ℝ, volume ((fun t => (t, z)) ⁻¹' (e.symm ⁻¹' twoBandC a b κ)) ≤
      box.indicator (fun _ => ENNReal.ofReal (4 * b)) z := by
    intro z
    by_cases hz : z ∈ box
    · rw [indicator_of_mem hz]
      refine (Real.volume_le_diam _).trans (Metric.ediam_le fun t ht t' ht' => ?_)
      simp only [mem_preimage] at ht ht'
      obtain ⟨p0, p1, p2⟩ := piFinSuccAbove_symm_apply t z
      obtain ⟨q0, q1, q2⟩ := piFinSuccAbove_symm_apply t' z
      have := fibre_sub_le hκ0 hκ ht ht' (by rw [p0, q0]) (by rw [p2, q2])
      rw [p1, q1] at this
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal this
    · rw [indicator_of_notMem hz]
      refine le_of_eq (measure_eq_zero_iff_ae_notMem.2 ?_) |>.trans le_rfl
      refine Filter.Eventually.of_forall fun t ht => hz ?_
      simp only [mem_preimage] at ht
      obtain ⟨p0, -, p2⟩ := piFinSuccAbove_symm_apply t z
      simp only [box, mem_pi, mem_univ, true_implies, mem_Icc, ← abs_le]
      intro i
      fin_cases i
      · have h := ht.1; rw [p0] at h; simpa using h
      · have h := ht.2.1; rw [p2] at h; simpa using h
  calc volume (twoBandC a b κ)
      = ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) (e.symm ⁻¹' twoBandC a b κ) :=
        (hmp.measure_preimage hT.nullMeasurableSet).symm
    _ = ∫⁻ z, volume ((fun t => (t, z)) ⁻¹' (e.symm ⁻¹' twoBandC a b κ)) :=
        Measure.prod_apply_symm hT'
    _ ≤ ∫⁻ z, box.indicator (fun _ => ENNReal.ofReal (4 * b)) z := lintegral_mono hfib
    _ = ENNReal.ofReal (4 * b) * volume box := lintegral_indicator_const hbox _
    _ = ENNReal.ofReal (16 * a * b) := by
        rw [volume_pi_pi, Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Icc]
        rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith)]
        congr 1; ring

theorem eNorm3_coordEquiv (b : OrthonormalBasis (Fin 3) ℝ R3) (x : R3) :
    eNorm3 (coordEquiv b x) = ‖x‖ := by
  have h := b.repr.norm_map x
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  rw [eNorm3, ← h]
  simp only [coordEquiv_apply, b.repr_apply_apply]

theorem exists_basis_two {u₁ u₂ : R3} (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) (h12 : inner ℝ u₁ u₂ = 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ R3, b 0 = u₁ ∧ b 1 = u₂ := by
  set v : Fin 3 → R3 := ![u₁, u₂, u₂]
  have hv : Orthonormal ℝ (({0, 1} : Set (Fin 3)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    have h21 : inner ℝ u₂ u₁ = 0 := by rw [real_inner_comm]; exact h12
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [Set.domRestrict, v, h1, h2, h12, h21]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 0 (by simp), hb 1 (by simp)⟩

theorem measurableSet_twoBand (u₁ u₂ : R3) (a b κ : ℝ) :
    MeasurableSet {ω : Metric.sphere (0 : R3) 1 |
      |inner ℝ (ω : R3) u₁| ≤ a ∧ |inner ℝ (ω : R3) u₂ - κ| ≤ b} := by
  have c1 : Continuous fun ω : Metric.sphere (0 : R3) 1 => |inner ℝ (ω : R3) u₁| :=
    (continuous_subtype_val.inner continuous_const).abs
  have c2 : Continuous fun ω : Metric.sphere (0 : R3) 1 => |inner ℝ (ω : R3) u₂ - κ| :=
    ((continuous_subtype_val.inner continuous_const).sub continuous_const).abs
  exact ((isClosed_le c1 continuous_const).inter (isClosed_le c2 continuous_const)).measurableSet

/-- **Two-band area**: `σ{ω ∈ S² : |⟨ω,u₁⟩| ≤ a, |⟨ω,u₂⟩ − κ| ≤ b} ≤ 48 a b` for orthonormal
`u₁, u₂`
and `0 ≤ κ ≤ 1/2`. -/
theorem sph_twoBand_le {u₁ u₂ : R3} (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) (h12 : inner ℝ u₁ u₂ = 0)
    {a b κ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2) :
    sph {ω : Metric.sphere (0 : R3) 1 |
      |inner ℝ (ω : R3) u₁| ≤ a ∧ |inner ℝ (ω : R3) u₂ - κ| ≤ b} ≤ ENNReal.ofReal (48 * a * b) := by
  set B := {ω : Metric.sphere (0 : R3) 1 |
      |inner ℝ (ω : R3) u₁| ≤ a ∧ |inner ℝ (ω : R3) u₂ - κ| ≤ b} with hB
  obtain ⟨β, hb0, hb1⟩ := exists_basis_two h1 h2 h12
  rw [sph, Measure.toSphere_apply' _ (measurableSet_twoBand u₁ u₂ a b κ),
    finrank_euclideanSpace_fin]
  have hsub : Ioo (0 : ℝ) 1 • ((↑) '' B) ⊆ coordEquiv β ⁻¹' twoBandC a b κ := by
    rintro x ⟨r, hr, y, ⟨ω, hω, rfl⟩, rfl⟩
    simp only [hB, mem_ofPred_eq] at hω
    have hn : ‖(ω : R3)‖ = 1 := by simp
    have hxn : ‖r • (ω : R3)‖ = r := by rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hr.1.le]
    simp only [mem_preimage, twoBandC, mem_ofPred_eq, eNorm3_coordEquiv, hxn, coordEquiv_apply,
      hb0, hb1]
    refine ⟨?_, ?_, ?_⟩
    · rw [real_inner_comm, real_inner_smul_left, abs_mul, abs_of_pos hr.1]
      calc r * |inner ℝ (ω : R3) u₁| ≤ 1 * a := mul_le_mul hr.2.le hω.1 (abs_nonneg _) zero_le_one
        _ = a := one_mul a
    · have := abs_coord_le β (r • (ω : R3)) 2
      rw [coordEquiv_apply, hxn] at this
      linarith [hr.2]
    · rw [real_inner_comm, real_inner_smul_left, show r * inner ℝ (ω : R3) u₂ - κ * r =
        r * (inner ℝ (ω : R3) u₂ - κ) by ring, abs_mul, abs_of_pos hr.1]
      calc r * |inner ℝ (ω : R3) u₂ - κ| ≤ 1 * b :=
            mul_le_mul hr.2.le hω.2 (abs_nonneg _) zero_le_one
        _ = b := one_mul b
  calc ((3 : ℕ) : ℝ≥0∞) * volume (Ioo (0 : ℝ) 1 • (Subtype.val '' B : Set R3))
      ≤ 3 * ENNReal.ofReal (16 * a * b) := by
        push_cast; gcongr
        calc volume (Ioo (0 : ℝ) 1 • (Subtype.val '' B : Set R3))
            ≤ volume (coordEquiv β ⁻¹' twoBandC a b κ) := measure_mono hsub
          _ = volume (twoBandC a b κ) := (measurePreserving_coordEquiv β).measure_preimage
              (measurableSet_twoBandC a b κ).nullMeasurableSet
          _ ≤ _ := volume_twoBandC_le ha hb hκ0 hκ
    _ = ENNReal.ofReal (48 * a * b) := by
        rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring

/-- Low modulation at `k = r ω` (`r ≤ τ/4`, `ν ≤ τ`) puts `ω` in a two-band set of widths
`ν/r` and `2ν/r`, the second band centred at `κ = r/(2τ) ≤ 1/8`. -/
theorem habMod_twoBand (F : HabFrame) {τ ν r : ℝ} (hτ : 0 < τ) (hr : 0 < r) (hν0 : 0 ≤ ν)
    (hντ : ν ≤ τ) {ω : R3} (hω : ‖ω‖ = 1) (h : habMod τ F (r • ω) ≤ ν) :
    |inner ℝ ω F.e1| ≤ ν / r ∧ |inner ℝ ω F.e2 - r / (2 * τ)| ≤ 2 * ν / r := by
  have hA := (le_max_left _ _).trans h
  have hB := (le_max_right _ _).trans h
  set w1 := inner ℝ ω F.e1
  set w2 := inner ℝ ω F.e2
  have hi1 : inner ℝ F.e1 (r • ω) = r * w1 := by rw [inner_smul_right, real_inner_comm]
  rw [hi1, abs_mul, abs_of_pos hr] at hA
  have hw1 : |w1| ≤ ν / r := by rw [le_div_iff₀ hr]; linarith
  refine ⟨hw1, ?_⟩
  have hP : perpSq F.e1 (r • ω - τ • F.e2) = r ^ 2 - 2 * r * τ * w2 + τ ^ 2 - r ^ 2 * w1 ^ 2 := by
    have e12 : inner ℝ F.e1 (τ • F.e2) = 0 := by rw [inner_smul_right, F.inner_e1_e2, mul_zero]
    have e1w : inner ℝ F.e1 ω = w1 := real_inner_comm _ _
    rw [perpSq, norm_sub_sq_real, inner_sub_right, e12, hi1,
      norm_smul, norm_smul, hω, F.norm_e2, real_inner_smul_left,
      Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [w2, mul_one, sub_zero, sq_abs, inner_smul_right]
    ring
  have hP0 : 0 ≤ perpSq F.e1 (r • ω - τ • F.e2) := perpSq_nonneg F.norm_e1 _
  set q := √(perpSq F.e1 (r • ω - τ • F.e2))
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = r ^ 2 - 2 * r * τ * w2 + τ ^ 2 - r ^ 2 * w1 ^ 2 := by
    rw [Real.sq_sqrt hP0, hP]
  -- `|q² − τ²| ≤ ν (2τ + ν) ≤ 3τν`
  have hqt := abs_le.1 hB
  have hsq : |q ^ 2 - τ ^ 2| ≤ 3 * τ * ν := by
    rw [show q ^ 2 - τ ^ 2 = (q - τ) * (q + τ) by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ q + τ)]
    calc |q - τ| * (q + τ) ≤ ν * (2 * τ + ν) :=
          mul_le_mul hB (by linarith) (by linarith) hν0
      _ ≤ 3 * τ * ν := by nlinarith
  have hw1sq : r ^ 2 * w1 ^ 2 ≤ τ * ν := by
    have : (r * |w1|) ^ 2 ≤ ν ^ 2 := pow_le_pow_left₀ (by positivity) (by
      rw [le_div_iff₀ hr] at hw1; linarith) 2
    rw [mul_pow, sq_abs] at this
    nlinarith
  rw [hq2] at hsq
  have key : |2 * r * τ * (w2 - r / (2 * τ))| ≤ 4 * τ * ν := by
    have e : 2 * r * τ * (w2 - r / (2 * τ)) =
        -((r ^ 2 - 2 * r * τ * w2 + τ ^ 2 - r ^ 2 * w1 ^ 2) - τ ^ 2) - r ^ 2 * w1 ^ 2 := by
      field_simp; ring
    rw [e]
    have h0 : 0 ≤ r ^ 2 * w1 ^ 2 := by positivity
    rw [abs_le] at hsq ⊢; constructor <;> linarith [hsq.1, hsq.2]
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * r * τ)] at key
  rw [le_div_iff₀ hr]
  nlinarith [abs_nonneg (w2 - r / (2 * τ))]

/-- **Q3a, geometric core of (qavg) at `p = 2`**: for `r ≤ τ/4` and `ν ≤ τ`, the directions `ω` with
`habMod τ F (r ω) ≤ ν` have sphere measure `≤ 96 (ν/r)²`. -/
theorem sph_habMod_le (F : HabFrame) {τ ν r : ℝ} (hτ : 0 < τ) (hr : 0 < r) (hrτ : r ≤ τ / 4)
    (hν0 : 0 ≤ ν) (hντ : ν ≤ τ) :
    sph {ω : Metric.sphere (0 : R3) 1 | habMod τ F (r • (ω : R3)) ≤ ν} ≤
      ENNReal.ofReal (96 * (ν / r) ^ 2) := by
  have hsub : {ω : Metric.sphere (0 : R3) 1 | habMod τ F (r • (ω : R3)) ≤ ν} ⊆
      {ω : Metric.sphere (0 : R3) 1 |
        |inner ℝ (ω : R3) F.e1| ≤ ν / r ∧ |inner ℝ (ω : R3) F.e2 - r / (2 * τ)| ≤ 2 * ν / r} :=
    fun ω hω => habMod_twoBand F hτ hr hν0 hντ (by simp) hω
  refine (measure_mono hsub).trans ((sph_twoBand_le F.norm_e1 F.norm_e2 F.inner_e1_e2
    (by positivity) (by positivity) (by positivity) ?_).trans (le_of_eq ?_))
  · rw [div_le_iff₀ (by positivity)]; linarith
  · congr 1; ring

end MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
