/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SepShrinkEven

/-!
# Shrinking the smeared even-order line function to points (rung E5b, part 2) and `extBand`

From band-form `evenQ` for every two-centre configuration (#1202, `AngularPinned`) and the
uniform bound `EvenQBounded`:

* `evenQr_shift_eq_zero`: the step-`1` shift identity of `θ ↦ Q_r(θ)` at every `r > 0` (Gaussian
  concentration in `u = log r`, part 1).
* `evenShift_eq_zero_of_base`: the shift identity of the separated density at every point of the
  base set (first centre on the axis, second centre at `r e_i` plus an axis vector, distinct axis
  parts, outer groups in the narrow sectors), by concentrating tents.
* `evenU`: a nonempty open set (translates and rotations of the base set) on which the shift
  identity holds; `extBand_pinned`: the `extBand` field of `PinnedInputs`, exactly as stated in
  #1202, with `EvenQBounded` as a named hypothesis.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.SepExtension

open Set Filter Topology MeasureTheory Metric Complex
open StatMech.Ising.Scaling.SepDensity StatMech.Ising.Scaling.Transfer
open StatMech.Ising.Scaling.Law.SepBlock StatMech.Ising.Scaling.AngularInduction
open StatMech.Ising.Scaling.LatticeReflection

variable {d : ℕ}

/-! ## The shift identity of `r ↦ Q_r` -/

/-- The step-`1` shift combination `F(θ+3) - c F(θ+2) + c F(θ+1) - F(θ)`, `c = 1 + 2 cos 4`. -/
noncomputable def shift1 (F : ℝ → ℝ) (θ : ℝ) : ℝ :=
  F (θ + 3 * 1) - shiftCoeff 1 * F (θ + 2 * 1) + shiftCoeff 1 * F (θ + 1) - F θ

theorem continuous_evenQr_exp [MomentScales d] {hd : 2 < d} {S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ}
    (hS : ∀ n, IsSepDensity hd n (S n)) {i j : Fin d} (hij : i ≠ j) (m : ℕ)
    (c : TwoConfig d m i j) (θ : ℝ) :
    Continuous fun u => evenQr hij S m c (Real.exp u) θ :=
  (continuousOn_evenQr hS hij m c θ).comp_continuous Real.continuous_exp fun u => Real.exp_pos u

/-- **The shift identity of `r ↦ Q_r(θ)`**: if `evenQ` has band form for every two-centre
configuration and `Q_r` is bounded in `r`, then `Q_r` satisfies the step-`1` shift identity at
every `r > 0`. -/
theorem evenQr_shift_eq_zero [MomentScales d] {hd : 2 < d} {S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ}
    (hS : ∀ n, IsSepDensity hd n (S n)) {i j : Fin d} (hij : i ≠ j) (hB : EvenQBounded hij S)
    (m : ℕ) (hband : ∀ c : TwoConfig d m i j, ∃ c0 c4 cm4 : ℂ, ∀ x : ℝ,
      evenQ hij S m c x = c0 + c4 * exp (4 * I * x) + cm4 * exp (-4 * I * x))
    (c : TwoConfig d m i j) (θ : ℝ) {r : ℝ} (hr : 0 < r) :
    shift1 (fun t => evenQr hij S m c r t) θ = 0 := by
  set κ := shiftCoeff 1 with hκ
  set h : ℝ → ℝ := fun u => shift1 (fun t => evenQr hij S m c (Real.exp u) t) θ with hh
  have hcont := continuous_evenQr_exp hS hij m c
  have hc : Continuous h := by
    simp only [hh, shift1]
    exact (((hcont _).sub (continuous_const.mul (hcont _))).add
      (continuous_const.mul (hcont _))).sub (hcont _)
  obtain ⟨C3, hC3⟩ := hB m c (θ + 3 * 1)
  obtain ⟨C2, hC2⟩ := hB m c (θ + 2 * 1)
  obtain ⟨C1, hC1⟩ := hB m c (θ + 1)
  obtain ⟨C0, hC0⟩ := hB m c θ
  have hbd : ∀ u, ‖h u‖ ≤ C3 + |κ| * C2 + |κ| * C1 + C0 := by
    intro u
    have e := Real.exp_pos u
    have h3 := hC3 _ e
    have h2 := hC2 _ e
    have h1 := hC1 _ e
    have h0 := hC0 _ e
    rw [Real.norm_eq_abs] at h3 h2 h1 h0 ⊢
    have k2 : |κ * evenQr hij S m c (Real.exp u) (θ + 2 * 1)| ≤ |κ| * C2 := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    have k1 : |κ * evenQr hij S m c (Real.exp u) (θ + 1)| ≤ |κ| * C1 := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have a3 := abs_le.1 h3
    have a0 := abs_le.1 h0
    have b2 := abs_le.1 k2
    have b1 := abs_le.1 k1
    simp only [hh, shift1]
    rw [abs_le]
    constructor <;> linarith [a3.1, a3.2, a0.1, a0.2, b2.1, b2.2, b1.1, b1.2]
  have hint : ∀ (μ : ℝ) (v : NNReal), v ≠ 0 →
      ∫ u, h u ∂(ProbabilityTheory.gaussianReal μ v) = 0 := by
    intro μ v hv
    have hI : ∀ t, Integrable (fun u => evenQr hij S m c (Real.exp u) t)
        (ProbabilityTheory.gaussianReal μ v) := fun t => by
      obtain ⟨C, hC⟩ := hB m c t
      exact Integrable.of_bound (hcont t).aestronglyMeasurable C
        (Eventually.of_forall fun u => hC _ (Real.exp_pos u))
    let c' : TwoConfig d m i j := { c with mean := μ, var := v, var_ne := hv }
    obtain ⟨c0, c4, cm4, hb⟩ := hband c'
    have hsh := shift_of_band c0 c4 cm4 θ 1
    simp only at hsh
    rw [← hb, ← hb, ← hb, ← hb] at hsh
    simp only [evenQ_eq_gaussian] at hsh
    have hsh' : (∫ u, evenQr hij S m c (Real.exp u) (θ + 3 * 1)
        ∂(ProbabilityTheory.gaussianReal μ v)) -
        κ * (∫ u, evenQr hij S m c (Real.exp u) (θ + 2 * 1) ∂(ProbabilityTheory.gaussianReal μ v)) +
        κ * (∫ u, evenQr hij S m c (Real.exp u) (θ + 1) ∂(ProbabilityTheory.gaussianReal μ v)) -
        (∫ u, evenQr hij S m c (Real.exp u) θ ∂(ProbabilityTheory.gaussianReal μ v)) = 0 := by
      exact_mod_cast hsh
    have e : ∫ u, h u ∂(ProbabilityTheory.gaussianReal μ v) =
        (∫ u, evenQr hij S m c (Real.exp u) (θ + 3 * 1) ∂(ProbabilityTheory.gaussianReal μ v)) -
        κ * (∫ u, evenQr hij S m c (Real.exp u) (θ + 2 * 1) ∂(ProbabilityTheory.gaussianReal μ v)) +
        κ * (∫ u, evenQr hij S m c (Real.exp u) (θ + 1) ∂(ProbabilityTheory.gaussianReal μ v)) -
        (∫ u, evenQr hij S m c (Real.exp u) θ ∂(ProbabilityTheory.gaussianReal μ v)) := by
      simp only [hh, shift1]
      rw [integral_sub, integral_add, integral_sub, integral_const_mul, integral_const_mul]
      · exact hI _
      · exact (hI _).const_mul _
      · exact (hI _).sub ((hI _).const_mul _)
      · exact (hI _).const_mul _
      · exact ((hI _).sub ((hI _).const_mul _)).add ((hI _).const_mul _)
      · exact hI _
    rw [e]; exact hsh'
  have := eq_zero_of_gaussian hc hbd hint (Real.log r)
  simp only [hh, Real.exp_log hr] at this
  exact this

/-! ## The shift combination of the density -/

/-- The step-`1` shift combination of a density along the rotations of the plane `(i, j)`, in the
form of `bandSep_of_density`. -/
noncomputable def evenShift {i j : Fin d} (hij : i ≠ j) {n : ℕ} (S' : (Fin n → Fin d → ℝ) → ℝ)
    (θ : ℝ) (y : Fin n → Fin d → ℝ) : ℝ :=
  S' (slotRot hij (θ + 3 * 1) y) - shiftCoeff 1 * S' (slotRot hij (θ + 2 * 1) y) +
    shiftCoeff 1 * S' (slotRot hij (θ + 1) y) - S' (slotRot hij θ y)

theorem continuous_slotRot {i j : Fin d} (hij : i ≠ j) {n : ℕ} (θ : ℝ) :
    Continuous (slotRot (k := n) hij θ) :=
  (continuous_slotRot_joint hij).comp (continuous_const.prodMk continuous_id)

theorem continuousOn_evenShift {i j : Fin d} (hij : i ≠ j) {n : ℕ}
    {S' : (Fin n → Fin d → ℝ) → ℝ} (hS : ContinuousOn S' (sepSet d n)) (θ : ℝ) :
    ContinuousOn (evenShift hij S' θ) (sepSet d n) := by
  have h : ∀ t, ContinuousOn (fun y => S' (slotRot hij t y)) (sepSet d n) := fun t =>
    hS.comp (continuous_slotRot hij t).continuousOn fun y hy => slotRot_mem_sepSet hij t hy
  exact (((h _).sub (continuousOn_const.mul (h _))).add (continuousOn_const.mul (h _))).sub (h _)

theorem evenShift_slotRot {i j : Fin d} (hij : i ≠ j) {n : ℕ} (S' : (Fin n → Fin d → ℝ) → ℝ)
    (θ φ : ℝ) (z : Fin n → Fin d → ℝ) :
    evenShift hij S' θ (slotRot hij φ z) = evenShift hij S' (θ + φ) z := by
  simp only [evenShift, slotRot_add]
  rw [show θ + 3 * 1 + φ = θ + φ + 3 * 1 by ring, show θ + 2 * 1 + φ = θ + φ + 2 * 1 by ring,
    show θ + 1 + φ = θ + φ + 1 by ring]

theorem evenShift_translate [MomentScales d] {hd : 2 < d} {n : ℕ} {S' : (Fin n → Fin d → ℝ) → ℝ}
    (hS : IsSepDensity hd n S') {i j : Fin d} (hij : i ≠ j) (θ : ℝ) (p : Fin d → ℝ)
    {y : Fin n → Fin d → ℝ} (hy : y ∈ sepSet d n) :
    evenShift hij S' θ (fun l => y l + p) = evenShift hij S' θ y := by
  have h : ∀ t, S' (slotRot hij t (fun l => y l + p)) = S' (slotRot hij t y) := fun t => by
    have e : slotRot hij t (fun l => y l + p) =
        fun l => slotRot hij t y l + (coordRot hij).rot t p := by
      funext l; simp only [slotRot]; rw [rot_add_vec hij]
    rw [e, hS.translate _ (slotRot_mem_sepSet hij t hy)]
  simp only [evenShift, h]

/-- The integrand of `Q_r` at angle `θ` is integrable. -/
theorem integrable_twoIntegrand [MomentScales d]
    {hd : 2 < d} {S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ}
    (hS : ∀ n, IsSepDensity hd n (S n)) {i j : Fin d} (hij : i ≠ j) {m : ℕ}
    (c : TwoConfig d m i j) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    Integrable fun x => S _ (slotRot hij θ (twoΨ hij m r x)) * twoProd hij c x := by
  have hΨ : Continuous (twoΨ hij m r) :=
    (continuous_twoΨ hij m).comp (Continuous.prodMk_right r)
  have hc : ContinuousOn (fun x => S _ (slotRot hij θ (twoΨ hij m r x)) * twoProd hij c x)
      (twoBox hij c) :=
    ((hS _).1.comp ((continuous_slotRot hij θ).comp hΨ).continuousOn fun x hx =>
      slotRot_mem_sepSet hij θ (twoΨ_mem_sepSet_of_box hij c hr hx)).mul
      (continuous_twoProd hij c).continuousOn
  refine (hc.integrableOn_compact (isCompact_twoBox hij c)).integrable_of_forall_notMem_eq_zero
    fun x hx => ?_
  simp [twoProd_eq_zero hij c hx]

/-- The shift combination of `Q_r` as one integral against the test product. -/
theorem integral_evenShift [MomentScales d] {hd : 2 < d} {S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ}
    (hS : ∀ n, IsSepDensity hd n (S n)) {i j : Fin d} (hij : i ≠ j) {m : ℕ}
    (c : TwoConfig d m i j) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ∫ x, evenShift hij (S _) θ (twoΨ hij m r x) * twoProd hij c x =
      -shift1 (fun t => evenQr hij S m c r t) (-θ - 3 * 1) := by
  have hI := fun t => integrable_twoIntegrand hS hij c hr t
  have e : (fun x => evenShift hij (S _) θ (twoΨ hij m r x) * twoProd hij c x) = fun x =>
      (S _ (slotRot hij (θ + 3 * 1) (twoΨ hij m r x)) * twoProd hij c x -
        shiftCoeff 1 * (S _ (slotRot hij (θ + 2 * 1) (twoΨ hij m r x)) * twoProd hij c x)) +
        shiftCoeff 1 * (S _ (slotRot hij (θ + 1) (twoΨ hij m r x)) * twoProd hij c x) -
        S _ (slotRot hij θ (twoΨ hij m r x)) * twoProd hij c x := by
    funext x; simp only [evenShift]; ring
  rw [e, integral_sub, integral_add, integral_sub, integral_const_mul, integral_const_mul]
  rotate_left
  · exact hI _
  · exact (hI _).const_mul _
  · exact (hI _).sub ((hI _).const_mul _)
  · exact (hI _).const_mul _
  · exact ((hI _).sub ((hI _).const_mul _)).add ((hI _).const_mul _)
  · exact hI _
  simp only [shift1, evenQr_eq_integral]
  have a3 : -(-θ - 3 * 1 + 3 * 1) = θ := by ring
  have a2 : -(-θ - 3 * 1 + 2 * 1) = θ + 1 := by ring
  have a1 : -(-θ - 3 * 1 + 1) = θ + 2 * 1 := by ring
  have a0 : -(-θ - 3 * 1) = θ + 3 * 1 := by ring
  rw [a3, a2, a1, a0]
  ring

/-! ## The base set and the pointwise shift identity -/

theorem dist_axisPart_le (i j : Fin d) (a b : Fin d → ℝ) :
    dist (axisPart i j a) (axisPart i j b) ≤ dist a b := by
  refine (dist_pi_le_iff dist_nonneg).2 fun l => ?_
  simp only [axisPart]
  split_ifs
  · simp
  · exact dist_le_pi_dist a b l

theorem axisPart_sub_single {i j : Fin d} (z : Fin d → ℝ) (r : ℝ) :
    axisPart i j (z - r • Pi.single i 1) = axisPart i j z := by
  funext l
  simp only [axisPart, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h1
  · rfl
  · have : l ≠ i := fun e => h1 (Or.inl e)
    simp [this]

/-- **The even base set**: the first centre on the axis, the second centre at `r e_i` plus an
axis vector (`r > 0`), distinct axis parts, the first group in the negative sector and the second
group, seen from `r e_i`, in the positive sector. -/
def evenBase {i j : Fin d} (_hij : i ≠ j) (m : ℕ) : Set (Fin (m + (2 + m)) → Fin d → ℝ) :=
  {y | y ∈ sepSet d _ ∧ y (centreIdx₁ m) i = 0 ∧ y (centreIdx₁ m) j = 0 ∧
    y (centreIdx₂ m) j = 0 ∧ 0 < y (centreIdx₂ m) i ∧
    axisPart i j (y (centreIdx₁ m)) ≠ axisPart i j (y (centreIdx₂ m)) ∧
    (∀ a : Fin m, y (Fin.castAdd (2 + m) a) ∈ negSector i j) ∧
    (∀ a : Fin m, y (Fin.natAdd m (Fin.natAdd 2 a)) -
      y (centreIdx₂ m) i • (Pi.single i 1 : Fin d → ℝ) ∈ posSector i j)}

/-- The preimage of a base point under `Ψ_r`. -/
noncomputable def evenPre (i : Fin d) (m : ℕ) (r : ℝ) (y : Fin (m + (2 + m)) → Fin d → ℝ) :
    Fin (m + (2 + m)) → Fin d → ℝ :=
  Function.update (fun l => y l - evenInd m l • (r • (Pi.single i 1 : Fin d → ℝ))) (centreIdx₂ m)
    (y (centreIdx₂ m) - r • Pi.single i 1)

section evenPre
variable (i : Fin d) {m : ℕ} (r : ℝ) (y : Fin (m + (2 + m)) → Fin d → ℝ)

@[simp] theorem evenPre_gm (a : Fin m) :
    evenPre i m r y (Fin.castAdd (2 + m) a) = y (Fin.castAdd (2 + m) a) := by
  simp [evenPre, Function.update_of_ne (gm_ne_c₂ a)]
@[simp] theorem evenPre_c₁ : evenPre i m r y (centreIdx₁ m) = y (centreIdx₁ m) := by
  simp [evenPre, Function.update_of_ne (c₁_ne_c₂ m)]
@[simp] theorem evenPre_c₂ :
    evenPre i m r y (centreIdx₂ m) = y (centreIdx₂ m) - r • Pi.single i 1 := by
  simp [evenPre]
@[simp] theorem evenPre_gp (a : Fin m) : evenPre i m r y (Fin.natAdd m (Fin.natAdd 2 a)) =
    y (Fin.natAdd m (Fin.natAdd 2 a)) - r • Pi.single i 1 := by
  simp [evenPre, Function.update_of_ne (gp_ne_c₂ a)]

end evenPre

theorem twoΨ_evenPre {i j : Fin d} (hij : i ≠ j) {m : ℕ} {y : Fin (m + (2 + m)) → Fin d → ℝ}
    (h1i : y (centreIdx₁ m) i = 0) (h1j : y (centreIdx₁ m) j = 0) (h2j : y (centreIdx₂ m) j = 0) :
    twoΨ hij m (y (centreIdx₂ m) i) (evenPre i m (y (centreIdx₂ m) i) y) = y := by
  funext l
  rcases two_cases l with ⟨a, rfl⟩ | rfl | rfl | ⟨a, rfl⟩
  · simp
  · rw [twoΨ_c₁, evenPre_c₁, coordFrame_perp_of_axis hij h1i h1j]
  · rw [twoΨ_c₂, evenPre_c₂, coordFrame_perp hij]
    funext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hki, h2j]
      · simp [hki, hkj]
  · simp

/-- **Shrinking to points (even order)**: band-form `evenQ` and `EvenQBounded` give the shift
identity of the separated density at every point of the base set. -/
theorem evenShift_eq_zero_of_base [MomentScales d]
    {hd : 2 < d} {S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ}
    (hS : ∀ n, IsSepDensity hd n (S n)) {i j : Fin d} (hij : i ≠ j) (hB : EvenQBounded hij S)
    (m : ℕ) (hband : ∀ c : TwoConfig d m i j, ∃ c0 c4 cm4 : ℂ, ∀ x : ℝ,
      evenQ hij S m c x = c0 + c4 * exp (4 * I * x) + cm4 * exp (-4 * I * x))
    (θ : ℝ) {Y : Fin (m + (2 + m)) → Fin d → ℝ} (hY : Y ∈ evenBase hij m) :
    evenShift hij (S _) θ Y = 0 := by
  obtain ⟨hsep, h1i, h1j, h2j, h2i, hax, hneg, hpos⟩ := hY
  set r₀ := Y (centreIdx₂ m) i with hr₀
  set X₀ := evenPre i m r₀ Y with hX₀
  have hΨ : twoΨ hij m r₀ X₀ = Y := twoΨ_evenPre hij h1i h1j h2j
  have hΨc : Continuous (twoΨ hij m r₀) :=
    (continuous_twoΨ hij m).comp (Continuous.prodMk_right r₀)
  set V : Set (Fin (m + (2 + m)) → Fin d → ℝ) := twoΨ hij m r₀ ⁻¹' sepSet d _ with hV
  have hVo : IsOpen V := sepSet_isOpen.preimage hΨc
  have hg : ContinuousOn (fun x => evenShift hij (S _) θ (twoΨ hij m r₀ x)) V :=
    (continuousOn_evenShift hij (hS _).1 θ).comp hΨc.continuousOn fun x hx => hx
  have hX₀V : X₀ ∈ V := by simp only [hV, mem_preimage, hΨ]; exact hsep
  have key := eq_zero_of_pos_tests hVo hg hX₀V ?_
  · simpa only [hΨ] using key
  intro ε hε _
  have hsepm : Pairwise fun a b : Fin m =>
      X₀ (Fin.castAdd (2 + m) a) ≠ X₀ (Fin.castAdd (2 + m) b) := by
    intro a b hab h
    simp only [hX₀, evenPre_gm] at h
    exact hsep (fun e => hab (Fin.castAdd_injective _ _ e)) h
  have hsepp : Pairwise fun a b : Fin m =>
      X₀ (Fin.natAdd m (Fin.natAdd 2 a)) ≠ X₀ (Fin.natAdd m (Fin.natAdd 2 b)) := by
    intro a b hab h
    simp only [hX₀, evenPre_gp] at h
    exact hsep (fun e => hab (Fin.natAdd_injective _ _ (Fin.natAdd_injective _ _ e)))
      (sub_left_inj.1 h)
  set δ := dist (axisPart i j (X₀ (centreIdx₁ m))) (axisPart i j (X₀ (centreIdx₂ m))) with hδ
  have hδ0 : 0 < δ := by
    refine dist_pos.2 ?_
    simp only [hX₀, evenPre_c₁, evenPre_c₂, axisPart_sub_single]
    exact hax
  have hneg' : ∀ a, X₀ (Fin.castAdd (2 + m) a) ∈ negSector i j := fun a => by
    simp only [hX₀, evenPre_gm]; exact hneg a
  have hpos' : ∀ a, X₀ (Fin.natAdd m (Fin.natAdd 2 a)) ∈ posSector i j := fun a => by
    simp only [hX₀, evenPre_gp]; exact hpos a
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s < ε ∧ s < 1 ∧ 2 * s < δ ∧
      (∀ a, closedBall (X₀ (Fin.castAdd (2 + m) a)) s ⊆ negSector i j) ∧
      (∀ a, closedBall (X₀ (Fin.natAdd m (Fin.natAdd 2 a))) s ⊆ posSector i j) ∧
      (∀ a b, a ≠ b → s + s < dist (X₀ (Fin.castAdd (2 + m) a)) (X₀ (Fin.castAdd (2 + m) b))) ∧
      (∀ a b, a ≠ b → s + s < dist (X₀ (Fin.natAdd m (Fin.natAdd 2 a)))
        (X₀ (Fin.natAdd m (Fin.natAdd 2 b)))) := by
    refine eventually_pos.and (((eventually_mul_lt 1 hε).mono fun r h => by simpa using h).and
      (((eventually_mul_lt 1 one_pos).mono fun r h => by simpa using h).and
      ((eventually_mul_lt 2 hδ0).and
      ((Filter.eventually_all.2 fun a => eventually_closedBall_subset (isOpen_negSector i j)
        (hneg' a)).and ((Filter.eventually_all.2 fun a => eventually_closedBall_subset
        (isOpen_posSector i j) (hpos' a)).and ((eventually_sep hsepm).and (eventually_sep hsepp)))))))
  obtain ⟨s, hs0, hsε, hs1, hsδ, hbm, hbp, hdm, hdp⟩ := hev.exists
  have hperp : Disjoint (axisPart i j '' tsupport (tent (X₀ (centreIdx₁ m)) s))
      (axisPart i j '' tsupport (tent (X₀ (centreIdx₂ m)) s)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, he⟩
    have d1 := mem_closedBall.1 (tsupport_tent_subset _ _ hz₁)
    have d2 := mem_closedBall.1 (tsupport_tent_subset _ _ hz₂)
    have l1 := dist_axisPart_le i j z₁ (X₀ (centreIdx₁ m))
    have l2 := dist_axisPart_le i j z₂ (X₀ (centreIdx₂ m))
    rw [he] at l2
    have := dist_triangle (axisPart i j (X₀ (centreIdx₁ m))) (axisPart i j z₁)
      (axisPart i j (X₀ (centreIdx₂ m)))
    rw [dist_comm] at l1
    linarith
  let c : TwoConfig d m i j :=
    { gm := tentGroup _ (fun a => X₀ (Fin.castAdd (2 + m) a)) s hbm hdm
      gp := tentGroup _ (fun a => X₀ (Fin.natAdd m (Fin.natAdd 2 a))) s hbp hdp
      ρ := planarTent s, ρ_cont := continuous_planarTent s
      ρ_cpt := hasCompactSupport_planarTent s, ρ_sub := planarTent_sub hs1
      fm := tent (X₀ (centreIdx₁ m)) s, fp := tent (X₀ (centreIdx₂ m)) s
      fm_cont := continuous_tent _ _, fp_cont := continuous_tent _ _
      fm_cpt := hasCompactSupport_tent _ _, fp_cpt := hasCompactSupport_tent _ _
      f_perp := hperp
      mean := 0, var := 1, var_ne := one_ne_zero }
  set P := AngularInduction.coordFrame hij with hP
  have hLY : ∀ z : Fin d → ℝ, z i = 0 → z j = 0 → planarTent s (P.L z, P.Y z) = max 0 s := by
    intro z hzi hzj
    have hL : P.L z = 0 := by simpa [hP, AngularInduction.coordFrame] using hzi
    have hY' : P.Y z = 0 := by simpa [hP, AngularInduction.coordFrame] using hzj
    rw [hL, hY']
    simp only [planarTent, Prod.mk_zero_zero, dist_self, sub_zero]
  have hfac : ∀ l (z : Fin d → ℝ),
      twoTests P c.gm.g c.gp.g c.ρ c.fm c.fp 0 l z ≠ 0 → dist z (X₀ l) < s := by
    intro l z hz
    rcases two_cases l with ⟨a, rfl⟩ | rfl | rfl | ⟨a, rfl⟩
    · rw [twoTests_gm] at hz; exact stent_ne_zero_iff.1 hz
    · rw [twoTests_c₁] at hz; exact tent_ne_zero_iff.1 (right_ne_zero_of_mul hz)
    · rw [twoTests_c₂] at hz; exact tent_ne_zero_iff.1 (right_ne_zero_of_mul hz)
    · rw [hP, twoTests_zero_gp] at hz; exact stent_ne_zero_iff.1 hz
  have hfac0 : ∀ l, 0 < twoTests P c.gm.g c.gp.g c.ρ c.fm c.fp 0 l (X₀ l) := by
    intro l
    rcases two_cases l with ⟨a, rfl⟩ | rfl | rfl | ⟨a, rfl⟩
    · rw [twoTests_gm]; simp only [c, tentGroup]; exact stent_self_pos _ hs0
    · rw [twoTests_c₁]
      simp only [c, tent_self]
      rw [hLY _ (by simpa [hX₀] using h1i) (by simpa [hX₀] using h1j)]
      exact mul_pos (lt_max_of_lt_right hs0) (lt_max_of_lt_right hs0)
    · rw [twoTests_c₂]
      simp only [c, tent_self]
      rw [hLY _ (by simp [hX₀, hr₀]) (by simp [hX₀, h2j, Ne.symm hij])]
      exact mul_pos (lt_max_of_lt_right hs0) (lt_max_of_lt_right hs0)
    · rw [hP, twoTests_zero_gp]; simp only [c, tentGroup]
      exact stent_self_pos _ hs0
  have hfac_nn : ∀ l z, 0 ≤ twoTests P c.gm.g c.gp.g c.ρ c.fm c.fp 0 l z := by
    intro l z
    rcases two_cases l with ⟨a, rfl⟩ | rfl | rfl | ⟨a, rfl⟩
    · rw [twoTests_gm]; exact stent_nonneg _ _ _
    · rw [twoTests_c₁]; exact mul_nonneg (le_max_left _ _) (tent_nonneg _ _ _)
    · rw [twoTests_c₂]; exact mul_nonneg (le_max_left _ _) (tent_nonneg _ _ _)
    · rw [hP, twoTests_zero_gp]; exact stent_nonneg _ _ _
  have hTX : 0 < twoProd hij c X₀ := Finset.prod_pos fun l _ => hfac0 l
  have hTs : tsupport (twoProd hij c) ⊆ closedBall X₀ s := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    refine ball_subset_closedBall ((mem_ball.2 ((dist_pi_lt_iff hs0).2 fun l => ?_)))
    exact hfac l (x l) fun h0 => hx (Finset.prod_eq_zero (Finset.mem_univ l) h0)
  refine ⟨twoProd hij c, continuous_twoProd hij c,
    fun x => Finset.prod_nonneg fun l _ => hfac_nn l (x l), hTX,
    hTs.trans (closedBall_subset_closedBall hsε.le), ?_⟩
  rw [integral_evenShift hS hij c (by simpa [hr₀] using h2i) θ,
    evenQr_shift_eq_zero hS hij hB m hband c _ (by simpa [hr₀] using h2i), neg_zero]

/-! ## The even open set -/

/-- The `l`-th coordinate of the offset of the second centre from the first. -/
noncomputable def offC (l : Fin d) {m : ℕ} (y : Fin (m + (2 + m)) → Fin d → ℝ) : ℝ :=
  y (centreIdx₂ m) l - y (centreIdx₁ m) l

theorem continuous_offC (l : Fin d) (m : ℕ) :
    Continuous fun y : Fin (m + (2 + m)) → Fin d → ℝ => offC l y := by
  unfold offC; fun_prop

/-- The angle of the planar offset (for `offC i y > 0`). -/
noncomputable def evenφ (i j : Fin d) {m : ℕ} (y : Fin (m + (2 + m)) → Fin d → ℝ) : ℝ :=
  Real.arctan (offC j y / offC i y)

/-- Translate the first centre to the axis, then rotate the planar offset onto `e_i`. -/
noncomputable def evenZ {i j : Fin d} (hij : i ≠ j) (m : ℕ) (y : Fin (m + (2 + m)) → Fin d → ℝ) :
    Fin (m + (2 + m)) → Fin d → ℝ :=
  slotRot hij (evenφ i j y) (fun l => y l + -planarPart hij (y (centreIdx₁ m)))

/-- The open conditions of the base set. -/
def evenW (i j : Fin d) (m : ℕ) : Set (Fin (m + (2 + m)) → Fin d → ℝ) :=
  {z | axisPart i j (z (centreIdx₁ m)) ≠ axisPart i j (z (centreIdx₂ m))} ∩
    ((⋂ a : Fin m, {z | z (Fin.castAdd (2 + m) a) ∈ negSector i j}) ∩
    ⋂ a : Fin m, {z | z (Fin.natAdd m (Fin.natAdd 2 a)) -
      z (centreIdx₂ m) i • (Pi.single i 1 : Fin d → ℝ) ∈ posSector i j})

/-- **The even open set**: separated configurations with `offC i > 0` whose normal form `evenZ`
satisfies the open conditions of the base set. -/
noncomputable def evenU {i j : Fin d} (hij : i ≠ j) (m : ℕ) : Set (Fin (m + (2 + m)) → Fin d → ℝ) :=
  sepSet d _ ∩ ({y | 0 < offC i y} ∩ evenZ hij m ⁻¹' evenW i j m)

theorem continuous_axisPart (i j : Fin d) : Continuous (axisPart i j) := by
  refine continuous_pi fun l => ?_
  simp only [axisPart]
  split_ifs
  · exact continuous_const
  · exact continuous_apply l

theorem isOpen_evenW (i j : Fin d) (m : ℕ) : IsOpen (evenW i j m) := by
  have h1 : Continuous fun z : Fin (m + (2 + m)) → Fin d → ℝ => axisPart i j (z (centreIdx₁ m)) :=
    (continuous_axisPart i j).comp (continuous_apply _)
  have h2 : Continuous fun z : Fin (m + (2 + m)) → Fin d → ℝ => axisPart i j (z (centreIdx₂ m)) :=
    (continuous_axisPart i j).comp (continuous_apply _)
  refine (isOpen_ne_fun h1 h2).inter
    ((isOpen_iInter_of_finite fun a : Fin m => ?_).inter
      (isOpen_iInter_of_finite fun a : Fin m => ?_))
  · exact (isOpen_negSector i j).preimage (continuous_apply _)
  · have hc : Continuous fun z : Fin (m + (2 + m)) → Fin d → ℝ =>
        z (Fin.natAdd m (Fin.natAdd 2 a)) - z (centreIdx₂ m) i • (Pi.single i 1 : Fin d → ℝ) := by
      fun_prop
    exact (isOpen_posSector i j).preimage hc

theorem continuousOn_evenZ {i j : Fin d} (hij : i ≠ j) (m : ℕ) :
    ContinuousOn (evenZ hij m) {y | 0 < offC i y} := by
  have hq : ContinuousOn (fun y : Fin (m + (2 + m)) → Fin d → ℝ => offC j y / offC i y)
      {y | 0 < offC i y} :=
    (continuous_offC j m).continuousOn.div (continuous_offC i m).continuousOn
      fun y hy => ne_of_gt hy
  have hφ : ContinuousOn (fun y : Fin (m + (2 + m)) → Fin d → ℝ => evenφ i j y)
      {y | 0 < offC i y} := by
    unfold evenφ; exact Real.continuous_arctan.comp_continuousOn hq
  have hT : Continuous fun y : Fin (m + (2 + m)) → Fin d → ℝ =>
      fun l => y l + -planarPart hij (y (centreIdx₁ m)) :=
    continuous_pi fun l => (continuous_apply l).add
      ((continuous_planarPart hij).comp (continuous_apply _)).neg
  have hJ := continuous_slotRot_joint (k := m + (2 + m)) hij
  have := hJ.comp_continuousOn (hφ.prodMk hT.continuousOn)
  unfold evenZ
  exact this

theorem isOpen_evenU {i j : Fin d} (hij : i ≠ j) (m : ℕ) : IsOpen (evenU hij m) :=
  sepSet_isOpen.inter ((continuousOn_evenZ hij m).isOpen_inter_preimage
    (isOpen_lt continuous_const (continuous_offC i m)) (isOpen_evenW i j m))

theorem evenU_subset {i j : Fin d} (hij : i ≠ j) (m : ℕ) : evenU hij m ⊆ sepSet d _ :=
  fun _ hy => hy.1

/-- The normal form lies in the base set. -/
theorem evenZ_mem_base {i j : Fin d} (hij : i ≠ j) {m : ℕ} {y : Fin (m + (2 + m)) → Fin d → ℝ}
    (hy : y ∈ evenU hij m) : evenZ hij m y ∈ evenBase hij m := by
  obtain ⟨hsep, hoff, hW⟩ := hy
  have hoff' : 0 < offC i y := hoff
  obtain ⟨hax, hneg, hpos⟩ := hW
  have hneg := mem_iInter.1 hneg
  have hpos := mem_iInter.1 hpos
  set φ := evenφ i j y with hφ
  set w := y (centreIdx₂ m) + -planarPart hij (y (centreIdx₁ m)) with hw
  have hwi : w i = offC i y := by
    simp [hw, offC, planarPart, coordFrame_perp_i hij]; ring
  have hwj : w j = offC j y := by
    simp [hw, offC, planarPart, coordFrame_perp_j hij]; ring
  have hc1 : evenZ hij m y (centreIdx₁ m) =
      (AngularInduction.coordFrame hij).perp (y (centreIdx₁ m)) := by
    simp only [evenZ, slotRot]
    rw [show y (centreIdx₁ m) + -planarPart hij (y (centreIdx₁ m)) =
      (AngularInduction.coordFrame hij).perp (y (centreIdx₁ m)) by simp [planarPart], rot_perp]
  have hc2 : evenZ hij m y (centreIdx₂ m) = (coordRot hij).rot φ w := rfl
  -- the rotation of the offset
  set a := offC i y
  set b := offC j y
  have hcos : 0 < Real.cos φ := Real.cos_arctan_pos _
  have hsin : Real.sin φ = b / a * Real.cos φ := by
    rw [hφ, evenφ, Real.sin_arctan, Real.cos_arctan, mul_one_div]
  have hrot : ∀ z : Fin d → ℝ, (coordRot hij).rot φ z i = Real.cos φ * z i + Real.sin φ * z j ∧
      (coordRot hij).rot φ z j = -Real.sin φ * z i + Real.cos φ * z j := by
    intro z
    show planeRot i j (-φ) z i = _ ∧ planeRot i j (-φ) z j = _
    refine ⟨?_, ?_⟩ <;> simp [planeRot, Ne.symm hij, Real.cos_neg, Real.sin_neg]
  have hZ2j : evenZ hij m y (centreIdx₂ m) j = 0 := by
    rw [hc2, (hrot w).2, hwi, hwj, hsin]
    field_simp
    ring
  have hZ2i : 0 < evenZ hij m y (centreIdx₂ m) i := by
    rw [hc2, (hrot w).1, hwi, hwj, hsin]
    have : Real.cos φ * a + b / a * Real.cos φ * b = Real.cos φ * (a + b ^ 2 / a) := by ring
    rw [this]
    exact mul_pos hcos (add_pos_of_pos_of_nonneg hoff' (div_nonneg (sq_nonneg b) hoff'.le))
  refine ⟨?_, ?_, ?_, hZ2j, hZ2i, hax, hneg, hpos⟩
  · refine slotRot_mem_sepSet hij φ fun a b hab h => hsep hab (add_right_cancel h)
  · rw [hc1]; exact coordFrame_perp_i hij _
  · rw [hc1]; exact coordFrame_perp_j hij _

/-- **The shift identity on the even open set.** -/
theorem evenShift_on_evenU [MomentScales d] {hd : 2 < d} {S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ}
    (hS : ∀ n, IsSepDensity hd n (S n)) {i j : Fin d} (hij : i ≠ j) (hB : EvenQBounded hij S)
    (m : ℕ) (hband : ∀ c : TwoConfig d m i j, ∃ c0 c4 cm4 : ℂ, ∀ x : ℝ,
      evenQ hij S m c x = c0 + c4 * exp (4 * I * x) + cm4 * exp (-4 * I * x))
    (θ : ℝ) {y : Fin (m + (2 + m)) → Fin d → ℝ} (hy : y ∈ evenU hij m) :
    evenShift hij (S _) θ y = 0 := by
  have hZ := evenZ_mem_base hij hy
  set p := planarPart hij (y (centreIdx₁ m)) with hp
  set y' : Fin (m + (2 + m)) → Fin d → ℝ := fun l => y l + -p with hy'
  have hy's : y' ∈ sepSet d _ := fun a b hab h => hy.1 hab (add_right_cancel h)
  have hZy : y' = slotRot hij (-evenφ i j y) (evenZ hij m y) := by
    rw [evenZ, slotRot_add, neg_add_cancel, slotRot_zero]
  have hyy : y = fun l => y' l + p := by funext l; simp [hy']
  calc evenShift hij (S _) θ y = evenShift hij (S _) θ (fun l => y' l + p) := congrArg _ hyy
    _ = evenShift hij (S _) θ y' := evenShift_translate (hS _) hij θ p hy's
    _ = 0 := by
      rw [hZy, evenShift_slotRot]
      exact evenShift_eq_zero_of_base hS hij hB m hband _ hZ

/-- The even witness: the axis points `(l - m) e_i`, with a third axis vector `e_k` added at the
second centre (so the two centres have distinct axis parts). -/
noncomputable def evenWit (i k : Fin d) (m : ℕ) : Fin (m + (2 + m)) → Fin d → ℝ :=
  fun l => (((l : ℕ) : ℝ) - m) • (Pi.single i 1 : Fin d → ℝ) +
    if l = centreIdx₂ m then (Pi.single k 1 : Fin d → ℝ) else 0

theorem exists_third_axis (hd : 2 < d) (i j : Fin d) : ∃ k : Fin d, k ≠ i ∧ k ≠ j := by
  by_contra h
  push_neg at h
  have hsub : (Finset.univ : Finset (Fin d)) ⊆ {i, j} := fun x _ => by
    by_cases hx : x = i
    · simp [hx]
    · simp [h x hx]
  have h1 := Finset.card_le_card hsub
  have h2 : ({i, j} : Finset (Fin d)).card ≤ 2 := Finset.card_le_two
  rw [Finset.card_univ, Fintype.card_fin] at h1
  omega

theorem evenU_nonempty (hd : 2 < d) {i j : Fin d} (hij : i ≠ j) (m : ℕ) :
    (evenU hij m).Nonempty := by
  obtain ⟨k, hki, hkj⟩ := exists_third_axis hd i j
  set Y := evenWit i k m with hY
  have hY1 : Y (centreIdx₁ m) = 0 := by simp [hY, evenWit, val_centreIdx₁, c₁_ne_c₂]
  have hY2 : Y (centreIdx₂ m) = Pi.single i 1 + Pi.single k 1 := by
    simp [hY, evenWit, val_centreIdx₂]
  have hYm : ∀ a : Fin m, Y (Fin.castAdd (2 + m) a) = (((a : ℕ) : ℝ) - m) • Pi.single i 1 :=
    fun a => by simp [hY, evenWit, gm_ne_c₂ a]
  have hYp : ∀ a : Fin m, Y (Fin.natAdd m (Fin.natAdd 2 a)) =
      (((a : ℕ) : ℝ) + 2) • Pi.single i 1 := fun a => by
    simp only [hY, evenWit, if_neg (gp_ne_c₂ a), add_zero, Fin.coe_natAdd]
    congr 1; push_cast; ring
  have hZ : evenZ hij m Y = Y := by
    have hφ : evenφ i j Y = 0 := by
      simp [evenφ, offC, hY1, hY2, Ne.symm hij, Ne.symm hkj]
    have hp : planarPart hij (Y (centreIdx₁ m)) = 0 := by
      rw [hY1]; simp [planarPart, coordFrame_perp]
    simp only [evenZ, hφ, hp, neg_zero, add_zero, slotRot_zero]
  refine ⟨Y, fun a b hab h => hab ?_, ?_, ?_⟩
  · have := congrFun h i
    simp only [hY, evenWit, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    have e : ∀ l : Fin (m + (2 + m)), (if l = centreIdx₂ m then (Pi.single k 1 : Fin d → ℝ) else 0) i = 0 :=
      fun l => by split_ifs <;> simp [Ne.symm hki]
    rw [e, e] at this
    simp only [Pi.single_eq_same, mul_one, add_zero] at this
    exact Fin.ext (by exact_mod_cast (sub_left_inj.1 this))
  · show 0 < offC i Y
    simp [offC, hY1, hY2, Ne.symm hki]
  · show evenZ hij m Y ∈ evenW i j m
    rw [hZ]
    refine ⟨?_, mem_iInter.2 fun a => ?_, mem_iInter.2 fun a => ?_⟩
    · show axisPart i j (Y (centreIdx₁ m)) ≠ axisPart i j (Y (centreIdx₂ m))
      rw [hY1, hY2]
      intro h
      have := congrFun h k
      simp [axisPart, hki, hkj, Ne.symm hki] at this
    · show Y (Fin.castAdd (2 + m) a) ∈ negSector i j
      rw [hYm]
      have ha : ((a : ℕ) : ℝ) < m := by exact_mod_cast a.isLt
      refine ⟨by simpa using ha, ?_⟩
      simp [Ne.symm hij]
      have := tanδ_pos; nlinarith
    · show Y (Fin.natAdd m (Fin.natAdd 2 a)) - Y (centreIdx₂ m) i • Pi.single i 1 ∈ posSector i j
      rw [hYp, hY2]
      have ha : (0 : ℝ) ≤ ((a : ℕ) : ℝ) := Nat.cast_nonneg _
      refine ⟨by simp [Ne.symm hki]; linarith, ?_⟩
      simp [Ne.symm hij, Ne.symm hki]
      have := tanδ_pos; nlinarith

/-- **`extBand` of the pinned inputs** (#1202 @ 810a8df4f9), exactly as stated there, from the
real analyticity of the separated densities on `sepSet` (`han`) and the uniform bound
`EvenQBounded` (named hypothesis). -/
theorem extBand_pinned [MomentScales d] (hd : 2 < d) (S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ)
    (hS : ∀ n, IsSepDensity hd n (S n)) (han : ∀ n, AnalyticOnNhd ℝ (S n) (sepSet d n))
    {i j : Fin d} (hij : i ≠ j) (hB : EvenQBounded hij S) :
    ∀ m : ℕ, (∀ c : TwoConfig d m i j, ∃ c0 c4 cm4 : ℂ, ∀ x : ℝ,
      evenQ hij S m c x = c0 + c4 * exp (4 * I * x) + cm4 * exp (-4 * I * x)) →
      BandSep (isingMoment hd) (coordRot hij) (2 * m + 2) := by
  intro m hband
  rw [show 2 * m + 2 = m + (2 + m) by omega]
  refine bandSep_of_density (hS _) hij fun θ x hx => ?_
  have key := bandShift_of_analytic (by omega) (han _) (fun t => rotCLM (i := i) (j := j) t)
    (fun t => rotCLM_injective hij t) θ 1 (isOpen_evenU hij m) (evenU_nonempty hd hij m)
    (evenU_subset hij m) (fun y hy => by
      simp only [diagCLM_rotCLM hij]
      exact evenShift_on_evenU hS hij hB m hband θ hy) x hx
  simpa only [diagCLM_rotCLM hij] using key

end StatMech.Ising.Scaling.SepExtension
