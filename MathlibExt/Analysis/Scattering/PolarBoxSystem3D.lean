/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PolarBoxFamily3D
public import MathlibExt.Analysis.Scattering.HeadlineInputReductions3D

/-!
# The concrete box system and input 5 (`HZeroBoxes`) of the tensor rigidity headline

Rows `Bx` and `hZero` of `t3-scat-4f/end/REMAINING_INPUTS.md` (table 1a).

* **`Bx K δ : BoxSystem K`.** For a chart `c` with `c.η ≤ famEta K` and a weight `F ≥ 1`, the box
  data of the concrete polar box family of #1796 (`PolarBoxFamily3D.family c _ F _ (δ F)`), through
  `PolarBoxFamily.toBoxFamily` (#1768) and `BoxFamily.toBoxData` (#1748, `compat` proved). Off
  that range (a chart that is too tall, or `F < 1`) it is the empty box system. The height cut
  `δ : ℝ → ℝ` is a parameter: the consumer picks `δ = δ_F(K, F)` before the family
  (REVIEW_1796 O1), so it may depend on `K` and `F` but not on the chart.
  `Bx_eq` unfolds the first branch and `Bx_facts` gives all of `family_facts` on it (cover of
  `famSet c (δ F)`, overlap `≤ ovlNum = 2673`, the class constants, the box reach
  `L ≤ λ_w/(3(1+l₂))`).
* **`hZeroBoxes_Bx : HZeroBoxes K (Bx K δ)`**, with `F₀ = 1`, any `η₁` (we take `1`) and
  `Λ = ovlNum = 2673`. Per box `a_j = ‖χ_j T_j h‖_{L²}`:
  - per-box H-zero: `‖(one h)_j‖ = ‖emb (𝓕 (χ_j T_j h))‖ ≤ a_j / F` (`norm_emb_le` and
    Plancherel `Lp.norm_fourier_eq`);
  - overlap: `Σ_j a_j² = ∫ (Σ_j χ_j²) |h|² dμ_r ≤ 2673 ‖h‖²`. The measure comparison of `μ_r`
    with box `j`'s Lebesgue measure is EXACT here: the transport weight
    `s_j² = |det L_j| dens_r ∘ Φ_j` is built into `T_j` (`lintegral_sT_sq`), so no density ratio
    (and no class constant besides `2673`) enters `Λ`. Pointwise
    `Σ_j χ_j² ≤ #{j : ψ₀ ∘ Φ_j⁻¹ ≠ 0} ≤ 2673`, since `|χ_j| ≤ 1` and `φ₀ ψ₀ = φ₀`.
  `Λ` depends on nothing (not on `K`, `c`, `F`, `δ`). REVIEW_1796's caveat stands for consumers:
  `Λ ∋ 2673` must be absorbed by `F` or `δ`, never by a fixed smallness.

The hypotheses `DCeiling` etc. of `famEta_pos` are not needed for `hZero` (on an empty box system
the bound is trivial); they are what makes the first branch of `Bx` non-empty, and the gate
checks that branch (`Bx_eq`, `famEta_pos`).

No mathematical novelty is claimed.
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.PolarBoxSystem3D

open Real MeasureTheory
open scoped ENNReal FourierTransform
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (E3)
open MathlibExt.Analysis.Scattering.ScatStarSolBoxNorms3D (BoxNorms)
open MathlibExt.Analysis.Scattering.LocalInjectivity3D (ChartClass ChartAt BoxData BoxSystem)
open MathlibExt.Analysis.Scattering.BoxDataTransport3D (BoxFamily trCut trCut_ae sT sT_nonneg
  measurable_sT lintegral_sT_sq norm_emb_le)
open MathlibExt.Analysis.Scattering.BoxChainPolar3D (PolarBoxFamily)
open MathlibExt.Analysis.Scattering.PolarBoxFamily3D (famEta family family_facts FamilyFacts)
open MathlibExt.Analysis.Scattering.PolarBoxCover3D (ovlNum)
open MathlibExt.Analysis.Scattering.HeadlineInputReductions3D (HZeroBoxes)

/-! ## 1. The empty box data -/

section Empty

variable {K : ChartClass}

/-- The empty box system of a chart: no boxes, `W = Unit`. -/
def emptyBoxData (c : ChartAt K) (F : ℝ) : BoxData c F where
  ι := Empty
  W := Unit
  B :=
    { cut := fun j => j.elim
      cutW := fun j => j.elim
      h1 := fun j => j.elim
      hm1 := fun j => j.elim
      h1_nonneg := fun j => j.elim
      hm1_nonneg := fun j => j.elim }
  div _ := ()
  one _ := ()
  compat _ _ _ := rfl

end Empty

/-! ## 2. `Bx` -/

section Bx

variable (K : ChartClass)

/-- **The concrete box system** (row `Bx`): the #1796 polar box family at height cut `δ F`,
as `BoxData`, for charts with `c.η ≤ famEta K` and weights `F ≥ 1`; empty otherwise. -/
def Bx (δ : ℝ → ℝ) : BoxSystem K := fun c F =>
  if h : c.η ≤ famEta K ∧ 1 ≤ F then
    (family c h.1 F (one_pos.trans_le h.2) (δ F)).toBoxFamily.toBoxData
  else emptyBoxData c F

variable {K}

theorem Bx_eq (δ : ℝ → ℝ) {c : ChartAt K} {F : ℝ} (hη : c.η ≤ famEta K) (hF : 1 ≤ F) :
    Bx K δ c F = (family c hη F (one_pos.trans_le hF) (δ F)).toBoxFamily.toBoxData := by
  unfold Bx; split_ifs with h
  · rfl
  · exact absurd ⟨hη, hF⟩ h

theorem Bx_of_not (δ : ℝ → ℝ) {c : ChartAt K} {F : ℝ} (h : ¬ (c.η ≤ famEta K ∧ 1 ≤ F)) :
    Bx K δ c F = emptyBoxData c F := by
  unfold Bx; split_ifs
  rfl

/-- **The family facts on `Bx`'s family** (`family_facts`): cover of `famSet c (δ F)`, overlap
`≤ ovlNum`, `x_j ≤ 2 δ F`, the pins and the box reach, for `δ F > 0`. -/
theorem Bx_facts (δ : ℝ → ℝ) {c : ChartAt K} {F : ℝ} (hη : c.η ≤ famEta K) (hF : 1 ≤ F)
    (hδ : 0 < δ F) : FamilyFacts (family c hη F (one_pos.trans_le hF) (δ F)) (δ F) :=
  family_facts c hη F hF (δ F) hδ

end Bx

/-! ## 3. Per-box H-zero and the overlap sum on any transported box family -/

section Family

variable {K : ChartClass} {c : ChartAt K} {F : ℝ} (Y : BoxFamily c F)

/-- The per-box weight `a_j = ‖χ_j T_j h‖_{L²}`. -/
def boxA (j : Y.ι) (h : c.ch.L2F1 K.r) : ℝ :=
  ‖trCut c.ch K.r (Y.X j).B (Y.X j).smooth.continuous.measurable (Y.X j).le_one h‖

/-- **Per-box H-zero**: `‖(one h)_j‖_{Hm1F} ≤ a_j / F`. -/
theorem hm1_one_le (j : Y.ι) (h : c.ch.L2F1 K.r) :
    Y.toBoxData.B.hm1 j (Y.toBoxData.B.cutW j (Y.toBoxData.one h)) ≤ boxA Y j h / F := by
  change ‖Y.O j h‖ ≤ _
  unfold BoxFamily.O
  refine (norm_emb_le Y.hF _).trans (le_of_eq ?_)
  rw [MeasureTheory.Lp.norm_fourier_eq, boxA, one_div_mul_eq_div]

/-- `‖g‖² = ∫ ‖g‖ₑ²` for `g ∈ L²`, in `ℝ≥0∞`. -/
lemma ofReal_norm_sq_Lp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (g : Lp E 2 μ) :
    ENNReal.ofReal ‖g‖ ^ 2 = ∫⁻ x, ‖(g : α → E) x‖ₑ ^ 2 ∂μ := by
  rw [ofReal_norm, Lp.eNorm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (Lp.aestronglyMeasurable g)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- One box's square: `a_j² = ∫ χ_j² ‖h‖ₑ² dμ_r` (the exact change of variables). -/
theorem boxA_sq (j : Y.ι) (h : c.ch.L2F1 K.r) :
    ENNReal.ofReal (boxA Y j h) ^ 2 =
      ∫⁻ z, ENNReal.ofReal ((Y.X j).χ z ^ 2) * ‖(h : E3 → _) z‖ₑ ^ 2 ∂c.ch.measureF K.r := by
  have hχm : Measurable (Y.X j).χ := (Y.X j).smooth.continuous.measurable
  have hhm : Measurable fun z => ‖(h : E3 → _) z‖ₑ ^ 2 :=
    (Lp.stronglyMeasurable h).measurable.eNorm.pow_const 2
  have hg : Measurable fun z => ENNReal.ofReal ((Y.X j).χ z ^ 2) * ‖(h : E3 → _) z‖ₑ ^ 2 :=
    (hχm.pow_const 2).ennreal_ofReal.mul hhm
  rw [boxA, ofReal_norm_sq_Lp, ← lintegral_sT_sq c.ch K.r (Y.X j).B _ hg]
  refine lintegral_congr_ae ?_
  filter_upwards [trCut_ae c.ch K.r (Y.X j).B hχm (Y.X j).le_one h] with Z hZ
  rw [hZ, eNorm_smul, mul_pow, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
    mul_comm (ENNReal.ofReal _) (ENNReal.ofReal _), mul_assoc]

/-- **The overlap sum**: if `Σ_j χ_j² ≤ N` pointwise, then `Σ_j a_j² ≤ N ‖h‖²`. -/
theorem tsum_boxA_sq_le [Countable Y.ι] {N : ℝ≥0∞}
    (hN : ∀ z, ∑' j, ENNReal.ofReal ((Y.X j).χ z ^ 2) ≤ N) (h : c.ch.L2F1 K.r) :
    ∑' j, ENNReal.ofReal (boxA Y j h) ^ 2 ≤ N * ENNReal.ofReal ‖h‖ ^ 2 := by
  have hhm : Measurable fun z => ‖(h : E3 → _) z‖ₑ ^ 2 :=
    (Lp.stronglyMeasurable h).measurable.eNorm.pow_const 2
  have hg : ∀ j, Measurable fun z =>
      ENNReal.ofReal ((Y.X j).χ z ^ 2) * ‖(h : E3 → _) z‖ₑ ^ 2 := fun j =>
    ((Y.X j).smooth.continuous.measurable.pow_const 2).ennreal_ofReal.mul hhm
  simp_rw [boxA_sq Y _ h]
  rw [← lintegral_tsum fun j => (hg j).aemeasurable]
  simp_rw [ENNReal.tsum_mul_right]
  rw [ofReal_norm_sq_Lp, ← lintegral_const_mul _ hhm]
  exact lintegral_mono fun z => mul_le_mul_left (hN z) _

end Family

/-! ## 4. The pointwise overlap of the concrete family -/

section Overlap

variable {K : ChartClass}

/-- **Pointwise overlap** of the concrete family: `Σ_j χ_j(z)² ≤ ovlNum` at every point. -/
theorem tsum_chi_sq_le {c : ChartAt K} (hη : c.η ≤ famEta K) {F : ℝ} (hF : 1 ≤ F) {δ : ℝ}
    (hδ : 0 < δ) (z : E3) :
    ∑' j, ENNReal.ofReal
      (((family c hη F (one_pos.trans_le hF) δ).toBoxFamily.X j).χ z ^ 2) ≤ (ovlNum : ℝ≥0∞) := by
  classical
  set P := family c hη F (one_pos.trans_le hF) δ with hP
  have hfa := family_facts c hη F hF δ hδ
  set S := {j | P.ψ₀ ((P.box j).B.inv z) ≠ 0} with hS
  have hfin : S.Finite := hfa.overlap_fin z
  -- off `S` the term vanishes
  change ∑' j : P.ι, ENNReal.ofReal ((P.box j).χ z ^ 2) ≤ _
  have hsupp : ∀ j ∉ hfin.toFinset,
      ENNReal.ofReal ((P.box j).χ z ^ 2) = 0 := by
    intro j hj
    have hj' : P.ψ₀ ((P.box j).B.inv z) = 0 := by
      simpa [S, hfin.mem_toFinset] using hj
    have hφ : (P.box j).χ z = 0 := by
      rw [MathlibExt.Analysis.Scattering.BoxChainPolar3D.PolarBoxFamily.box_χ]
      have e := MathlibExt.Analysis.Scattering.PolarBoxOne3D.phi0_mul_psi0
        (MathlibExt.Analysis.Scattering.PolarBoxFamily3D.famL_pos K) ((P.box j).B.inv z)
      change P.φ₀ _ * P.ψ₀ _ = P.φ₀ _ at e
      rw [hj', mul_zero] at e
      exact e.symm
    rw [hφ]; simp
  rw [tsum_eq_sum hsupp]
  calc ∑ j ∈ hfin.toFinset, ENNReal.ofReal ((P.box j).χ z ^ 2)
      ≤ ∑ _j ∈ hfin.toFinset, (1 : ℝ≥0∞) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) ((P.box j).le_one z)
    _ = (hfin.toFinset.card : ℝ≥0∞) := by simp
    _ ≤ (ovlNum : ℝ≥0∞) := by
        have h1 : hfin.toFinset.card = S.ncard := (Set.ncard_eq_toFinset_card S hfin).symm
        exact_mod_cast h1 ▸ hfa.overlap z

end Overlap

/-! ## 5. Input 5 on `Bx` -/

section HZero

variable (K : ChartClass)

/-- **`HZeroBoxes K (Bx K δ)`** (row `hZero`), for every height cut `δ` with `δ F > 0`,
`F₀ = 1`, `η₁ = 1`, `Λ = ovlNum = 2673`. -/
theorem hZeroBoxes_Bx (δ : ℝ → ℝ) (hδ : ∀ F, 1 ≤ F → 0 < δ F) : HZeroBoxes K (Bx K δ) := by
  refine ⟨1, one_pos, fun F hF => ⟨1, one_pos, (ovlNum : ℝ), Nat.cast_nonneg _, fun c _ h => ?_⟩⟩
  by_cases hc : c.η ≤ famEta K ∧ 1 ≤ F
  · rw [Bx_eq δ hc.1 hc.2]
    set Y := (family c hc.1 F (one_pos.trans_le hc.2) (δ F)).toBoxFamily
    have : Countable Y.ι := (family_facts c hc.1 F hc.2 (δ F) (hδ F hF)).countable
    refine ⟨(boxA Y · h), fun j => hm1_one_le Y j h, ?_⟩
    have := tsum_boxA_sq_le Y (N := (ovlNum : ℝ≥0∞))
      (tsum_chi_sq_le hc.1 hc.2 (hδ F hF)) h
    rw [ENNReal.ofReal_natCast]
    exact this
  · rw [Bx_of_not δ hc]
    have : IsEmpty (emptyBoxData c F).ι := (inferInstance : IsEmpty Empty)
    exact ⟨fun j => j.elim, fun j => j.elim, by rw [tsum_empty]; exact bot_le⟩

/-- Input 5 itself (`hZero_of_boxes`). -/
theorem hZero_Bx (δ : ℝ → ℝ) (hδ : ∀ F, 1 ≤ F → 0 < δ F) :
    MathlibExt.Analysis.Scattering.LocalInjectivity3D.HZero K (Bx K δ) :=
  MathlibExt.Analysis.Scattering.HeadlineInputReductions3D.hZero_of_boxes (hZeroBoxes_Bx K δ hδ)

end HZero

end MathlibExt.Analysis.Scattering.PolarBoxSystem3D
