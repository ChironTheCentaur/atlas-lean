/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

import MathlibExt.Analysis.Scattering.CapCoverComplete3D
import MathlibExt.Analysis.Scattering.PolarBoxLargeScale3D
import MathlibExt.Analysis.Scattering.NormalCutBoxCompare3D
import MathlibExt.Analysis.Scattering.ScatStarSolBound3D
import MathlibExt.Analysis.Scattering.NormalUpperBound3D

/-!
# Unconditional 3D Curved Symmetric 2-Tensor s-Injectivity (`RungOpenComplete3D`, P3-D)

Closes the final single-class scattering obligation
`∀ K, CurvedClassData K → Nonempty (SingleClassRung K)` of `CapCoverComplete3D` and yields the
100% unconditional curved 3D global symmetric 2-tensor rigidity theorem
(`global_tensor_rigidity_curved_unconditional`) for every smooth curved `C⁴` convex shell metric.

## Components assembled

1. **4× Dilated Box Overlap (`ovlNum4 = 140481`)**: `mem_ovlFinset4` and `tsum_nj_le_ovl4` prove
   that the `4 R` neighborhood boxes `nbrSet c R j = Φ_j(boxSet (4 R))` of `PolarBoxLargeScale3D`
   have universal finite pointwise overlap `≤ 140481` (completely independent of `R`, `F`, `c`, `K`)
   whenever `16 * x_j * R ≤ 1`.
2. **Exact Partition-of-Unity and `2673` Overlap on `BxR`**: `pou_familyR` (`‖u‖² ≤ Σ_j U_j` on
   `admSet c c.Ulat δ`) and `ovlU_familyR` (`Σ_j U_j ≤ 2673 ‖u‖²` on all `u ∈ L2F 0`).
3. **Large-`R` Divergence Split (`div_zero_first_BxR`)**: combines
   `DivCutSplit3D.norm_frozenDiv_cut_le`, `DivCutSplit3D.norm_Zop_le`,
   `DivL2Extension3D.norm_errOpL_le`,
   and `sqrt_errConst_le` directly on the neighborhood-restricted box field
   `w_j = T_j (1_{nbr_j} u)`, obtaining `R`- and `F`-independent constants `G_div`, `C1_div`
   (`Cz = 0`, `τ = 1`) for `HZero` and `HFirst`.
4. **Absorption & Upper Bound (`starSol_of_curvedClassData`, `normalUpper_of_curvedClassData`)**:
   selects `Rof F = max 4 (solR0 ...)` and `δof F = min (1 / (32 R)) (1 / (2 R R₀))`, invokes
   `ScatStarSolBound3D.starSolBoundOn_of_boxes` and `NormalUpperBound3D.normal_upper_assembly`, and
   wires `SingleClassRung K` into `CapCoverComplete3D.global_tensor_rigidity_of_singleClass`.

No mathematical novelty is claimed; this completes the formalization of Stefanov–Uhlmann–Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145).
-/

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.RungOpenComplete3D

open Real Set MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 Sym6 Vec3C CurveFamily ScatChart)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (Form3D xc ρc Ψ pullMetric region s₀)
open MathlibExt.Analysis.Scattering.LocalInjectivity3D (ChartClass ChartAt BoxSystem NormalOps
  TrueFam admSet StarSolBound NormalUpperBound HZero)
open MathlibExt.Analysis.Scattering.ScatStarSolBoxNorms3D (BoxNorms StarSolBoundOn
  NormalUpperBoundOn)
open MathlibExt.Analysis.Scattering.BoxDataTransport3D (AffBox BoxFamily tr trCut trCut_ae
  tr_ae sT lintegral_sT_sq inner_Dop_tr_tst eq_zero_of_inner_tst isTestField_testOf testOf
  physTest tst)
open MathlibExt.Analysis.Scattering.BoxChainPolar3D (PolarBoxFamily polarAff polarAff_map
  polarCut cutA cutA1 mulCut mulCut_ae)
open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D (polarBox boxSet a1C a2C bC gammaδ gamma1)
open MathlibExt.Analysis.Scattering.BendPositivity3D (placeP ρc_le_of_region xc_le_of_region
  polarBox_lat abs_ρc_polarBox_sub_le xc_polarBox_mem)
open MathlibExt.Analysis.Scattering.PolarBoxCover3D (rowT rowT_pos ctrOf xc_ctrOf ρc_ctrOf
  ctrOf_one ctrOf_two ovlNum)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (ρc_eq)
open MathlibExt.Analysis.Scattering.PolarBoxFamily3D (boxH1 X0K X1K famA famSet)
open MathlibExt.Analysis.Scattering.PolarBoxSystem3D (ofReal_norm_sq_Lp)
open MathlibExt.Analysis.Scattering.PolarBoxLargeScale3D (GφUnit GφUnit_nonneg GψUnit
  GψUnit_nonneg phiScale contDiff_phiScale abs_phiScale_le etaLarge etaLarge_pos familyR
  familyR_facts tsum_chi_sq_le_R BxR BxR_eq hZero_BxR)
open MathlibExt.Analysis.Scattering.NormalCutGlobalSchur3D (fderiv_phiScale_le mem_boxSet_of_phiScale_ne)
open MathlibExt.Analysis.Scattering.DivL2Extension3D (Hm1F cutL cutL_toL2 norm_errOpL_le
  sqrt_errConst_le frozenDivL)
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (L2S)
open MathlibExt.Analysis.Scattering.DivCutSplit3D (CutData norm_frozenDiv_cut_le norm_Zop_le)
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (Admissible)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)
open MathlibExt.Analysis.Scattering.ScatCutKernelFourier3D (cutEps cutEps_pos)
open MathlibExt.Analysis.Scattering.ScatCutOpL23D (cutNormalOpL2 cutNormalOp_boxH1_le
  cutNormalOp_hFroz_L2 cutNormalOpL2_commutator_boxH1_le WIntS6 boxH1_add_le boxH1_sub_le
  boxH1_neg)
open MathlibExt.Analysis.Scattering.ScatStarSolBound3D (solR0 one_le_solR0 SolBoxInputs
  starSolBoundOn_of_boxes NormalFreezeAll normalFreezeAll_iff)
open MathlibExt.Analysis.Scattering.NormalUpperBound3D (normal_upper_assembly)
open MathlibExt.Analysis.Scattering.HeadlineInputReductions3D (h1Box_le_of_finite)
open MathlibExt.Analysis.Scattering.CapCoverTrueFam3D (MetricTrueFamData)
open MathlibExt.Analysis.Scattering.CapCoverComplete3D (CurvedClassData SingleClassRung
  global_tensor_rigidity_of_singleClass)
open MathlibExt.Analysis.Scattering.NormalOpPsiCut3D (ntPsi GoodNormal)
open MathlibExt.Analysis.Scattering.NormalCutFlowKernel3D (famMD famMD_pos etaBend etaBend_pos
  ownBendAt bend_floor_of_data wtPsi)
open MathlibExt.Analysis.Scattering.NormalCutGlobalSchur3D (nbrSet mulInd mulInd_ae
  normalKernelCoVAE_ntPsi)
open MathlibExt.Analysis.Scattering.NormalCutBoxCompare3D (exists_normal_box_package)

/-! ## Section 1: Universal `4×` Dilated Box Overlap (`ovlNum4 = 140481`) -/

section Overlap4

/-- Candidate grid indices of `4 L`-dilated boxes `Φ_k(boxSet (4 L))` containing `w` at height `x`:
rows `⌈4 / (L x) - 64⌉₊ .. + 128`, lateral indices `⌈n w_i - 16⌉ .. + 32`. -/
def ovlFinset4 (L x : ℝ) (w : E3) : Finset (ℕ × ℤ × ℤ) :=
  (Finset.Icc ⌈4 / (L * x) - 64⌉₊ (⌈4 / (L * x) - 64⌉₊ + 128)).biUnion fun n =>
    ({n} : Finset ℕ) ×ˢ (Finset.Icc ⌈(n : ℝ) * w 1 - 16⌉ (⌈(n : ℝ) * w 1 - 16⌉ + 32) ×ˢ
      Finset.Icc ⌈(n : ℝ) * w 2 - 16⌉ (⌈(n : ℝ) * w 2 - 16⌉ + 32))

/-- Universal overlap constant of the `4×` dilated grid: `129 · 33 · 33 = 140481`. -/
def ovlNum4 : ℕ := 140481

theorem card_ovlFinset4_le (L x : ℝ) (w : E3) : (ovlFinset4 L x w).card ≤ ovlNum4 := by
  unfold ovlFinset4 ovlNum4
  refine (Finset.card_biUnion_le).trans ?_
  have hrow : ∀ n ∈ Finset.Icc ⌈4 / (L * x) - 64⌉₊ (⌈4 / (L * x) - 64⌉₊ + 128),
      (({n} : Finset ℕ) ×ˢ (Finset.Icc ⌈(n : ℝ) * w 1 - 16⌉ (⌈(n : ℝ) * w 1 - 16⌉ + 32) ×ˢ
        Finset.Icc ⌈(n : ℝ) * w 2 - 16⌉ (⌈(n : ℝ) * w 2 - 16⌉ + 32))).card = 1089 := by
    intro n _
    have h33 : ∀ a : ℤ, (a - 16 + 32 + 1 - (a - 16)).toNat = 33 := fun a => by omega
    simp [Finset.card_product, Int.card_Icc, h33]
  rw [Finset.sum_congr rfl hrow]
  simp [Nat.card_Icc]
  omega

/-- Every grid index `k` whose `4 L`-dilated box `Φ_k(boxSet (4 L))` contains `w` (with
`16 * rowT L k.1 * L ≤ 1`) lies in `ovlFinset4 L (xc w) w`. -/
theorem mem_ovlFinset4 {r d η L : ℝ} (hs : 0 < s₀ r d η) (hL : 0 < L) {w Z : E3}
    {k : ℕ × ℤ × ℤ} (hk : 0 < k.1) (hsmall : 16 * rowT L k.1 * L ≤ 1)
    (hZ : Z ∈ boxSet (4 * L)) (hwZ : polarBox r d η (ctrOf r d η L k) Z = w) :
    k ∈ ovlFinset4 L (xc r d η w) w := by
  obtain ⟨n, m₁, m₂⟩ := k
  simp only at hk hsmall
  set t := rowT L n
  set c := ctrOf r d η L (n, m₁, m₂)
  have ht : 0 < t := rowT_pos hL hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hk
  have hxc : xc r d η c = t := xc_ctrOf hs _ ht.le
  have hρ0 : ρc r d η c = s₀ r d η + t := ρc_ctrOf hs _ ht.le
  have htρ : xc r d η c < ρc r d η c := by rw [hxc, hρ0]; linarith
  have hsm4 : 4 * xc r d η c * (4 * L) ≤ 1 := by rw [hxc]; linarith
  have hρ := abs_ρc_polarBox_sub_le hs (hxc ▸ ht) htρ (by positivity) hsm4 hZ
  have hmem := xc_polarBox_mem hs (hxc ▸ ht) htρ (by positivity) hsm4 hZ
  rw [hwZ, hxc] at hmem hρ
  set x := xc r d η w
  have hx : 0 < x := by linarith [hmem.1]
  have hxt : |x - t| ≤ 2 * (t ^ 2 * (4 * L)) := by
    have : x - t = ρc r d η w - ρc r d η c := by rw [ρc_eq, ρc_eq, hxc]; ring
    rw [this]; exact hρ
  have hn_eq : (n : ℝ) = 4 / (L * t) := by simp only [t]; unfold rowT; field_simp
  have hrow : |(n : ℝ) - 4 / (L * x)| ≤ 64 := by
    have e : (n : ℝ) - 4 / (L * x) = 4 / L * ((x - t) / (x * t)) := by
      rw [hn_eq]; field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / L), abs_div,
      abs_of_pos (by positivity : 0 < x * t), mul_div_assoc', div_le_iff₀ (by positivity)]
    have h1 : 4 / L * |x - t| ≤ 4 / L * (2 * (t ^ 2 * (4 * L))) :=
      mul_le_mul_of_nonneg_left hxt (by positivity)
    have h2 : 4 / L * (2 * (t ^ 2 * (4 * L))) = 32 * t * t := by field_simp; ring
    nlinarith [hmem.1]
  have hlat : ∀ (i : Fin 3) (m : ℤ), i ≠ 0 → c i = (m : ℝ) / n →
      |(n : ℝ) * w i - m| ≤ 16 := by
    intro i m hi hci
    have hwi : w i = c i + t * Z i := by
      rw [← hwZ, polarBox_lat c Z i hi, hxc]
    rw [hwi, hci]
    have e : (n : ℝ) * ((m : ℝ) / n + t * Z i) - m = (n : ℝ) * t * Z i := by field_simp; ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n * t)]
    have hnt : (n : ℝ) * t = 4 / L := by rw [hn_eq]; field_simp
    rw [hnt, mul_comm, ← le_div_iff₀ (by positivity : (0 : ℝ) < 4 / L)]
    calc |Z i| ≤ 4 * L := hZ i
      _ = 16 / (4 / L) := by field_simp; norm_num
  have h1 := hlat 1 m₁ (by decide) (ctrOf_one L _)
  have h2 := hlat 2 m₂ (by decide) (ctrOf_two L _)
  have hN0 : ⌈4 / (L * x) - 64⌉₊ ≤ n := Nat.ceil_le.2 (by linarith [(abs_le.1 hrow).1])
  have hN1 : n ≤ ⌈4 / (L * x) - 64⌉₊ + 128 := by
    have := Nat.le_ceil (4 / (L * x) - 64)
    have : (n : ℝ) ≤ (⌈4 / (L * x) - 64⌉₊ : ℝ) + 128 := by linarith [(abs_le.1 hrow).2]
    exact_mod_cast this
  have hM : ∀ (a : ℝ) (m : ℤ), |a - m| ≤ 16 → ⌈a - 16⌉ ≤ m ∧ m ≤ ⌈a - 16⌉ + 32 := by
    intro a m h
    refine ⟨Int.ceil_le.2 (by linarith [(abs_le.1 h).2]), ?_⟩
    have := Int.le_ceil (a - 16)
    have : (m : ℝ) ≤ (⌈a - 16⌉ : ℝ) + 32 := by linarith [(abs_le.1 h).1]
    exact_mod_cast this
  unfold ovlFinset4
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_product, Finset.mem_singleton]
  exact ⟨n, ⟨hN0, hN1⟩, rfl, hM _ _ h1, hM _ _ h2⟩

variable {K : ChartClass}

/-- Pointwise overlap `≤ 140481` for the `4 R` neighborhood sets `nbrSet` of `familyR`. -/
theorem tsum_ind_nbrSet_le {c : ChartAt K} {R : ℝ} (hR : 0 < R) (hη : c.η ≤ etaLarge K R)
    {F : ℝ} (hF : 1 ≤ F) {δ : ℝ} (hδR : 32 * δ * R ≤ 1) (z : E3) :
    let P := familyR c hR hη F (one_pos.trans_le hF) δ
    ∑' j : P.ι, (nbrSet c R (P.box j).B).indicator (fun _ => (1 : ℝ≥0∞)) z ≤
      (ovlNum4 : ℝ≥0∞) := by
  classical
  intro P
  set S : Set P.ι := {j : P.ι | z ∈ nbrSet c R (P.box j).B} with hS
  have hsub : Subtype.val '' S ⊆ ↑(ovlFinset4 R (xc c.rr c.d c.η z) z) := by
    rintro _ ⟨j, hj, rfl⟩
    obtain ⟨Z, hZ, hmap⟩ := hj
    rw [P.box_map j] at hmap
    have hxj : xc c.rr c.d c.η (P.ctr j) ≤ 2 * δ := j.2.2.2
    have hrow_eq : rowT R j.1.1 = xc c.rr c.d c.η (P.ctr j) := (j.2.xc_eq hR).symm
    have hsm : 16 * rowT R j.1.1 * R ≤ 1 := by
      rw [hrow_eq]; nlinarith
    exact mem_ovlFinset4 c.s₀_pos hR j.2.row_pos hsm hZ hmap
  have hfin : S.Finite :=
    Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) Subtype.val_injective.injOn
  have hsupp : ∀ j ∉ hfin.toFinset,
      (nbrSet c R (P.box j).B).indicator (fun _ => (1 : ℝ≥0∞)) z = 0 := by
    intro j hj
    have : z ∉ nbrSet c R (P.box j).B := by simpa [S, hfin.mem_toFinset] using hj
    simp [Set.indicator_of_notMem this]
  rw [tsum_eq_sum hsupp]
  calc ∑ j ∈ hfin.toFinset, (nbrSet c R (P.box j).B).indicator (fun _ => (1 : ℝ≥0∞)) z
      ≤ ∑ _j ∈ hfin.toFinset, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun j _ => by by_cases hz : z ∈ nbrSet c R (P.box j).B <;> simp [hz]
    _ = (hfin.toFinset.card : ℝ≥0∞) := by simp
    _ = (S.ncard : ℝ≥0∞) := by rw [Set.ncard_eq_toFinset_card S hfin]
    _ = ((Subtype.val '' S).ncard : ℝ≥0∞) := by
        rw [Set.InjOn.ncard_image Subtype.val_injective.injOn]
    _ ≤ ((ovlFinset4 R (xc c.rr c.d c.η z) z).card : ℝ≥0∞) := by
        exact_mod_cast (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq
          (Set.ncard_coe_finset _)
    _ ≤ (ovlNum4 : ℝ≥0∞) := by exact_mod_cast card_ovlFinset4_le _ _ _

/-- `L²` overlap sum for the `4 R` neighborhood energies `Nj j = ‖tr (mulInd (nbrSet j) u)‖²`. -/
theorem tsum_nj_le_ovl4 {c : ChartAt K} {R : ℝ} (hR : 0 < R) (hη : c.η ≤ etaLarge K R)
    {F : ℝ} (hF : 1 ≤ F) {δ : ℝ} (hδ : 0 < δ) (hδR : 32 * δ * R ≤ 1) (u : c.ch.L2F K.r) :
    let P := familyR c hR hη F (one_pos.trans_le hF) δ
    ∑' j : P.ι, ENNReal.ofReal (‖tr c.ch K.r (P.box j).B
        (mulInd (nbrSet c R (P.box j).B) u)‖ ^ 2) ≤
      ENNReal.ofReal ((ovlNum4 : ℝ) * ‖u‖ ^ 2) := by
  intro P
  haveI : Countable P.ι := (familyR_facts c hR hη F hF δ hδ).countable
  have hum : Measurable fun z => ‖(u : E3 → Sym6) z‖ₑ ^ 2 :=
    (Lp.stronglyMeasurable u).measurable.eNorm.pow_const 2
  have hmeas : ∀ j : P.ι, MeasurableSet (nbrSet c R (P.box j).B) := fun j =>
    NormalCutGlobalSchur3D.measurableSet_nbrSet c hR.le (P.box j).B
  have hterm : ∀ j : P.ι,
      ENNReal.ofReal (‖tr c.ch K.r (P.box j).B (mulInd (nbrSet c R (P.box j).B) u)‖ ^ 2) =
        ∫⁻ z, (nbrSet c R (P.box j).B).indicator (fun _ => (1 : ℝ≥0∞)) z *
          ‖(u : E3 → Sym6) z‖ₑ ^ 2 ∂c.ch.measureF K.r := by
    intro j
    rw [ENNReal.ofReal_pow (norm_nonneg _), (tr c.ch K.r (P.box j).B).norm_map,
      ofReal_norm_sq_Lp]
    refine lintegral_congr_ae ?_
    filter_upwards [mulInd_ae (nbrSet c R (P.box j).B) u (hmeas j)] with z hz
    rw [hz]
    by_cases hm : z ∈ nbrSet c R (P.box j).B <;> simp [hm]
  simp_rw [hterm]
  rw [← lintegral_tsum (f := fun j z => (nbrSet c R (P.box j).B).indicator
    (fun _ => (1 : ℝ≥0∞)) z * ‖(u : E3 → Sym6) z‖ₑ ^ 2)
    fun j => ((measurable_const.indicator (hmeas j)).mul hum).aemeasurable]
  simp_rw [ENNReal.tsum_mul_right]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_sq_Lp, ← lintegral_const_mul _ hum]
  exact lintegral_mono fun z =>
    mul_le_mul_left (tsum_ind_nbrSet_le hR hη hF hδR z) _

end Overlap4

/-! ## Section 2: Partition of Unity (`pou`) and `2673` Inner Overlap (`ovlU`) -/

section PouAndOvlU

variable {K : ChartClass}

/-- Per-box inner energy equals `∫ χ_j² ‖u‖² dμ_r`. -/
lemma ofReal_Uj_eq {c : ChartAt K} {R : ℝ} (hR : 0 < R) (hη : c.η ≤ etaLarge K R)
    {F : ℝ} (hF : 1 ≤ F) {δ : ℝ}
    (j : (familyR c hR hη F (one_pos.trans_le hF) δ).ι) (u : c.ch.L2F K.r) :
    let P := familyR c hR hη F (one_pos.trans_le hF) δ
    ENNReal.ofReal (‖tr c.ch K.r (P.box j).B (P.toBoxFamily.cut j u)‖ ^ 2) =
      ∫⁻ z, ENNReal.ofReal ((P.box j).χ z ^ 2) * ‖(u : E3 → Sym6) z‖ₑ ^ 2 ∂c.ch.measureF K.r := by
  intro P
  rw [ENNReal.ofReal_pow (norm_nonneg _), (tr c.ch K.r (P.box j).B).norm_map, ofReal_norm_sq_Lp]
  refine lintegral_congr_ae ?_
  filter_upwards [P.cut_ae j u] with z hz
  rw [hz, eNorm_smul, mul_pow, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Partition-of-unity lower bound (`pou`)** on `admSet c c.Ulat δ`: `‖u‖² ≤ Σ_j U_j`. -/
theorem pou_familyR {c : ChartAt K} {R : ℝ} (hR : 0 < R) (hη : c.η ≤ etaLarge K R)
    {F : ℝ} (hF : 1 ≤ F) {δ : ℝ} (hδ : 0 < δ) {u : c.ch.L2F K.r}
    (hu : u ∈ admSet c c.Ulat δ) :
    let P := familyR c hR hη F (one_pos.trans_le hF) δ
    ENNReal.ofReal (‖u‖ ^ 2) ≤
      ∑' j : P.ι, ENNReal.ofReal (‖tr c.ch K.r (P.box j).B (P.toBoxFamily.cut j u)‖ ^ 2) := by
  intro P
  have hfa := familyR_facts c hR hη F hF δ hδ
  haveI : Countable P.ι := hfa.countable
  have hum : Measurable fun z => ‖(u : E3 → Sym6) z‖ₑ ^ 2 :=
    (Lp.stronglyMeasurable u).measurable.eNorm.pow_const 2
  have hmeas : ∀ j : P.ι, Measurable fun z =>
      ENNReal.ofReal ((P.box j).χ z ^ 2) * ‖(u : E3 → Sym6) z‖ₑ ^ 2 := fun j =>
    (((P.box j).smooth.continuous.measurable.pow_const 2).ennreal_ofReal).mul hum
  have hU : ∀ j : P.ι,
      ENNReal.ofReal (‖tr c.ch K.r (P.box j).B (P.toBoxFamily.cut j u)‖ ^ 2) =
        ∫⁻ z, ENNReal.ofReal ((P.box j).χ z ^ 2) * ‖(u : E3 → Sym6) z‖ₑ ^ 2 ∂c.ch.measureF K.r :=
    fun j => ofReal_Uj_eq hR hη hF j u
  simp_rw [hU]
  rw [← lintegral_tsum fun j => (hmeas j).aemeasurable]
  simp_rw [ENNReal.tsum_mul_right]
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_sq_Lp]
  refine lintegral_mono_ae ?_
  filter_upwards [hu] with z hz
  by_cases hzu : (u : E3 → Sym6) z = 0
  · simp [hzu]
  · have hmem : z ∈ famSet c δ := by
      by_contra hnot
      exact hzu (hz fun h => hnot ⟨h.2.1, h.2.2, h.1.le⟩)
    obtain ⟨j₀, hj₀⟩ := hfa.covers z hmem
    have h1 : (1 : ℝ≥0∞) ≤ ∑' j : P.ι, ENNReal.ofReal ((P.box j).χ z ^ 2) := by
      have hterm : ENNReal.ofReal ((P.box j₀).χ z ^ 2) = 1 := by rw [hj₀]; simp
      exact hterm ▸ ENNReal.le_tsum
        (f := fun j : P.ι => ENNReal.ofReal ((P.box j).χ z ^ 2)) j₀
    simpa [one_mul] using mul_le_mul_left h1 (‖(u : E3 → Sym6) z‖ₑ ^ 2)

/-- **`2673` inner overlap upper bound (`ovlU`)** on ALL `u ∈ L2F K.r`: `Σ_j U_j ≤ 2673 ‖u‖²`. -/
theorem ovlU_familyR {c : ChartAt K} {R : ℝ} (hR : 0 < R) (hη : c.η ≤ etaLarge K R)
    {F : ℝ} (hF : 1 ≤ F) {δ : ℝ} (hδ : 0 < δ) (u : c.ch.L2F K.r) :
    let P := familyR c hR hη F (one_pos.trans_le hF) δ
    ∑' j : P.ι, ENNReal.ofReal (‖tr c.ch K.r (P.box j).B (P.toBoxFamily.cut j u)‖ ^ 2) ≤
      ENNReal.ofReal ((ovlNum : ℝ) * ‖u‖ ^ 2) := by
  intro P
  haveI : Countable P.ι := (familyR_facts c hR hη F hF δ hδ).countable
  have hum : Measurable fun z => ‖(u : E3 → Sym6) z‖ₑ ^ 2 :=
    (Lp.stronglyMeasurable u).measurable.eNorm.pow_const 2
  have hmeas : ∀ j : P.ι, Measurable fun z =>
      ENNReal.ofReal ((P.box j).χ z ^ 2) * ‖(u : E3 → Sym6) z‖ₑ ^ 2 := fun j =>
    (((P.box j).smooth.continuous.measurable.pow_const 2).ennreal_ofReal).mul hum
  have hU : ∀ j : P.ι,
      ENNReal.ofReal (‖tr c.ch K.r (P.box j).B (P.toBoxFamily.cut j u)‖ ^ 2) =
        ∫⁻ z, ENNReal.ofReal ((P.box j).χ z ^ 2) * ‖(u : E3 → Sym6) z‖ₑ ^ 2 ∂c.ch.measureF K.r :=
    fun j => ofReal_Uj_eq hR hη hF j u
  simp_rw [hU]
  rw [← lintegral_tsum fun j => (hmeas j).aemeasurable]
  simp_rw [ENNReal.tsum_mul_right]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_sq_Lp, ← lintegral_const_mul _ hum]
  exact lintegral_mono fun z =>
    mul_le_mul_left (tsum_chi_sq_le_R hR hη hF hδ z) _

/-- `Uj j ≤ Nj j`: cutting by `χ_j` (supported inside `Φ_j(boxSet R) ⊆ nbrSet j`) has energy
at most the `4 R` neighborhood energy. -/
theorem Uj_le_Nj {c : ChartAt K} {R : ℝ} (hR : 0 < R) (hη : c.η ≤ etaLarge K R)
    {F : ℝ} (hF : 1 ≤ F) {δ : ℝ}
    (j : (familyR c hR hη F (one_pos.trans_le hF) δ).ι) (u : c.ch.L2F K.r) :
    let P := familyR c hR hη F (one_pos.trans_le hF) δ
    ‖tr c.ch K.r (P.box j).B (P.toBoxFamily.cut j u)‖ ^ 2 ≤
      ‖tr c.ch K.r (P.box j).B (mulInd (nbrSet c R (P.box j).B) u)‖ ^ 2 := by
  intro P
  rw [(tr c.ch K.r (P.box j).B).norm_map, (tr c.ch K.r (P.box j).B).norm_map]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  refine MeasureTheory.Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [P.cut_ae j u, mulInd_ae (nbrSet c R (P.box j).B) u
      (NormalCutGlobalSchur3D.measurableSet_nbrSet c hR.le _)] with z hz1 hz2
  rw [hz1, hz2]
  by_cases hχ : (P.box j).χ z = 0
  · simp [hχ]
  · have hZ : ((P.box j).B.inv z) ∈ boxSet R := mem_boxSet_of_phiScale_ne hR hχ
    have hZ4 : ((P.box j).B.inv z) ∈ boxSet (4 * R) := fun i => (hZ i).trans (by linarith)
    have hmem : z ∈ nbrSet c R (P.box j).B := ⟨(P.box j).B.inv z, hZ4, (P.box j).B.map_inv' z⟩
    rw [Set.indicator_of_mem hmem, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ((P.box j).le_one z)

end PouAndOvlU

/-! ## Section 3: Large-`R` Divergence Split (`div`, `HZero`, `HFirst`) on `BxR` -/

section DivSplit

variable {K : ChartClass}

/-- **`Dop (tr u) = Dop (tr (mulInd (nbrSet j) u))`** by duality (`eq_zero_of_inner_tst`):
every test one-form `testOf θ` is supported inside `tsupport χ_j ⊆ nbrSet j`, where `u` and
`mulInd (nbrSet j) u` agree a.e. -/
theorem Dop_tr_eq_Dop_nbr {c : ChartAt K} {R : ℝ} (hR : 0 < R) (hη : c.η ≤ etaLarge K R)
    {F : ℝ} (hF : 1 ≤ F) {δ : ℝ}
    (j : (familyR c hR hη F (one_pos.trans_le hF) δ).ι) (u : c.ch.L2F K.r) :
    let P := familyR c hR hη F (one_pos.trans_le hF) δ
    let Y := P.toBoxFamily
    (Y.B j).Dop (one_pos.trans_le hF) (Y.a₁ j) (Y.a₂ j) (Y.b j) (tr c.ch K.r (P.box j).B u) =
      (Y.B j).Dop (one_pos.trans_le hF) (Y.a₁ j) (Y.a₂ j) (Y.b j)
        (tr c.ch K.r (P.box j).B (mulInd (nbrSet c R (P.box j).B) u)) := by
  intro P Y
  have hF0 : 0 < F := one_pos.trans_le hF
  apply sub_eq_zero.1
  rw [← map_sub, ← map_sub]
  refine eq_zero_of_inner_tst hF0 fun θ hc hd => ?_
  have hpair := inner_Dop_tr_tst K.r (P.box j)
    (PolarCapScatChart3D.contDiff_xc (r := c.rr) (d := c.d) (η := c.η)).contDiffOn
    (Y.B j) hF0 (Y.a₁ j) (Y.a₂ j) (Y.b j) θ hc hd (Y.chain j θ hc hd)
    (u - mulInd (nbrSet c R (P.box j).B) u)
  rw [hpair]
  refine integral_eq_zero_of_ae ?_
  have hsupp : tsupport (testOf K.r (P.box j) hF0 θ hc hd) ⊆ nbrSet c R (P.box j).B := by
    intro z hz
    have hχ : z ∈ tsupport (P.box j).χ :=
      BoxDataTransport3D.tsupport_testOf_subset K.r (P.box j) hF0 θ hc hd hz
    have hχ' : z ∈ tsupport (phiScale R ∘ (P.box j).B.inv) := by
      have e : (P.box j).χ = phiScale R ∘ (P.box j).B.inv := funext fun z => P.box_χ j z
      rwa [e] at hχ
    have hinv : ((P.box j).B.inv z) ∈ tsupport (phiScale R) :=
      tsupport_comp_subset_preimage (phiScale R) ((P.box j).B.contDiff_inv (n := 0)).continuous hχ'
    have hbox : ((P.box j).B.inv z) ∈ boxSet R :=
      closure_minimal (fun Z hZ => mem_boxSet_of_phiScale_ne hR hZ)
        (PolarBoxDeviation3D.isClosed_boxSet R) hinv
    exact ⟨(P.box j).B.inv z, fun i => (hbox i).trans (by linarith), (P.box j).B.map_inv' z⟩
  filter_upwards [Lp.coeFn_sub u (mulInd (nbrSet c R (P.box j).B) u),
    mulInd_ae (nbrSet c R (P.box j).B) u
      (NormalCutGlobalSchur3D.measurableSet_nbrSet c hR.le _)] with z hsub hind
  rw [hsub, Pi.sub_apply, hind]
  by_cases hm : z ∈ nbrSet c R (P.box j).B
  · simp [Set.indicator_of_mem hm]
  · have hnot : z ∉ tsupport (testOf K.r (P.box j) hF0 θ hc hd) := fun h => hm (hsupp h)
    have hds0 : c.ch.dsF F (testOf K.r (P.box j) hF0 θ hc hd) z = 0 :=
      c.ch.dsF_eq_zero_of_notMem F hnot
    simp [hds0]

/-- Class-uniform, `R`- and `F`-independent coefficient constants for `polarCut` on `familyR`. -/
def CA_div (K : ChartClass) : ℝ :=
  √2 * (16 + (4 + 3 * placeP K.rhi K.l₂) * (X0K K + X1K K) + 6 * placeP K.rhi K.l₂ * X0K K)

def CA1_div (K : ChartClass) : ℝ :=
  √2 * (9 + 5 * placeP K.rhi K.l₂ + GψUnit * (16 + (4 + 3 * placeP K.rhi K.l₂) * (X0K K + X1K K) +
    6 * placeP K.rhi K.l₂ * X0K K) + (5 + 5 * placeP K.rhi K.l₂) * (X0K K + X1K K))

def G_div (K : ChartClass) : ℝ := 18 * (1 + CA_div K) * GφUnit

def C1_div (K : ChartClass) : ℝ := √3 * (19 * CA_div K + 27 * CA1_div K)

lemma X0_nonneg_of {B cG D1 D2 σ : ℝ} (hB : 0 ≤ B) (hc : 0 < cG) (h1 : 0 ≤ D1)
    (h2 : 0 ≤ D2) : 0 ≤ CollarChristoffelBounds3D.X0 B cG D1 D2 σ := by
  unfold CollarChristoffelBounds3D.X0; positivity

lemma X1_nonneg_of {B cG D1 D2 D3 σ : ℝ} (hB : 0 ≤ B) (hc : 0 < cG) (h1 : 0 ≤ D1)
    (h2 : 0 ≤ D2) (h3 : 0 ≤ D3) : 0 ≤ CollarChristoffelBounds3D.X1 B cG D1 D2 D3 σ := by
  unfold CollarChristoffelBounds3D.X1; positivity

lemma X0K_nonneg' (K : ChartClass) : 0 ≤ PolarBoxFamily3D.X0K K := by
  have h := (PolarBoxFamily3D.chrData K).choose_spec.choose_spec.choose_spec.choose_spec
  exact X0_nonneg_of K.B_nonneg K.cG_pos h.1 h.2.1

lemma X1K_nonneg' (K : ChartClass) : 0 ≤ PolarBoxFamily3D.X1K K := by
  have h := (PolarBoxFamily3D.chrData K).choose_spec.choose_spec.choose_spec.choose_spec
  exact X1_nonneg_of K.B_nonneg K.cG_pos h.1 h.2.1 h.2.2.1

lemma CA_div_nonneg (K : ChartClass) : 0 ≤ CA_div K := by
  have hP : 0 ≤ placeP K.rhi K.l₂ := by
    unfold placeP; have := K.rlo_pos.trans_le K.rlo_le; have := K.l₂_pos; positivity
  have hX0 : 0 ≤ X0K K := X0K_nonneg' K
  have hX1 : 0 ≤ X1K K := X1K_nonneg' K
  unfold CA_div; positivity

lemma CA1_div_nonneg (K : ChartClass) : 0 ≤ CA1_div K := by
  have hP : 0 ≤ placeP K.rhi K.l₂ := by
    unfold placeP; have := K.rlo_pos.trans_le K.rlo_le; have := K.l₂_pos; positivity
  have hX0 : 0 ≤ X0K K := X0K_nonneg' K
  have hX1 : 0 ≤ X1K K := X1K_nonneg' K
  have hGψ := GψUnit_nonneg
  unfold CA1_div; positivity

lemma G_div_nonneg (K : ChartClass) : 0 ≤ G_div K := by
  have := CA_div_nonneg K; have := GφUnit_nonneg; unfold G_div; positivity

lemma C1_div_nonneg (K : ChartClass) : 0 ≤ C1_div K := by
  have := CA_div_nonneg K; have := CA1_div_nonneg K; unfold C1_div; positivity

/-- **`div`, `HZero`, `HFirst` on `BxR` directly from `norm_frozenDiv_cut_le`, `norm_Zop_le`,
and `norm_errOpL_le` + `sqrt_errConst_le`** (with `Cz = 0`, `τ = 1`, and `R`-independent
constants `G_div K`, `C1_div K`). -/
theorem div_zero_first_BxR (hr : K.r = 0) {c : ChartAt K} {R : ℝ} (hR1 : 1 ≤ R)
    (hη : c.η ≤ etaLarge K R) {F : ℝ} (hF : 1 ≤ F) {δ : ℝ} (hδ : 0 < δ)
    (hδR : 32 * δ * R ≤ 1) {κ_max : ℝ} (hκ : famA K ≤ κ_max) (hFκ : 12 * κ_max ≤ F)
    (u : c.ch.L2F K.r) :
    let hR : 0 < R := lt_of_lt_of_le one_pos hR1
    let hF0 : 0 < F := lt_of_lt_of_le one_pos hF
    let P := familyR c hR hη F hF0 δ
    let Y := P.toBoxFamily
    let x : P.ι → ℝ := fun j => xc c.rr c.d c.η (P.ctr j)
    let w : P.ι → L2S := fun j => tr c.ch K.r (P.box j).B (mulInd (nbrSet c R (P.box j).B) u)
    let Uj : P.ι → ℝ := fun j => ‖tr c.ch K.r (P.box j).B (Y.cut j u)‖ ^ 2
    let Nj : P.ι → ℝ := fun j => ‖w j‖ ^ 2
    let hp : ∀ j : P.ι, Admissible κ_max F (Y.a₁ j) (Y.a₂ j) (Y.b j) := fun j => by
      have hcoef : |Y.a₁ j| + |Y.a₂ j| + |Y.b j| ≤ famA K := (familyR_facts c hR hη F hF δ hδ).coef_le j
      have hκ0 : 0 ≤ κ_max := by
        have := abs_nonneg (Y.a₁ j); have := abs_nonneg (Y.a₂ j); have := abs_nonneg (Y.b j)
        linarith
      exact ⟨hκ0, by linarith [abs_nonneg (Y.a₂ j), abs_nonneg (Y.b j)],
        by linarith [abs_nonneg (Y.a₁ j), abs_nonneg (Y.b j)],
        by linarith [abs_nonneg (Y.a₁ j), abs_nonneg (Y.a₂ j)], hFκ, hF0⟩
    let hj : P.ι → ℝ := fun j => ‖frozenDivL (hp j) (tr c.ch K.r (P.box j).B (Y.cut j u))‖
    let b0 : P.ι → ℝ := fun j => ‖(Y.B j).Zop hF0 (w j)‖
    let b1 : P.ι → ℝ := fun j => ‖(Y.B j).Fop hF0 (w j)‖
    (∀ j : P.ι, hj j ≤ Y.toBoxData.B.hm1 j (Y.toBoxData.B.cutW j (Y.toBoxData.div u)) +
        b0 j + b1 j) ∧
    ScatStarSolBound3D.HZero (G_div K) 0 R F x Nj Uj b0 ∧
    ScatStarSolBound3D.HFirst (C1_div K) 1 R x Uj b1 := by
  intro hR hF0 P Y x w Uj Nj hp hj b0 b1
  have hcut : ∀ j : P.ι, tr c.ch K.r (P.box j).B (Y.cut j u) =
      cutL (Y.B j).φ (Y.B j).contDiff1 (Y.B j).le_one (w j) :=
    fun j => NormalCutGlobalSchur3D.tr_cut_eq_cutL_nbr hR hη hF j u
  have hAB : ∀ j : P.ι, (Y.B j).A ≤ CA_div K * x j * R ∧ (Y.B j).A₁ ≤ CA1_div K * x j ∧
      (Y.B j).A₂ ≤ (CA_div K + 3 * CA1_div K) * x j * R := by
    intro j
    have hxj0 : 0 < x j := by dsimp only [x]; rw [j.2.xc_eq hR]; exact rowT_pos hR j.2.row_pos
    have hxjR : x j * R ≤ 1 := by have := j.2.2.2; nlinarith
    have hxj1 : x j ≤ 1 := by nlinarith
    have hρ : ρc c.rr c.d c.η (P.ctr j) ≤ placeP K.rhi K.l₂ := by
      have hm := c.mem
      have hρ1 := ρc_le_of_region (O := c.O) hm.rr_pos.le hm.d_pos.le c.s₀_pos j.2.1
      have hηr : c.η ≤ c.rr := by
        have hf := PolarBoxLargeScale3D.etaLarge_facts hR c.η_pos.le hη
        linarith [hf.2.2.2.2.2.2.1, hm.rr_mem.1, K.rlo_pos]
      unfold placeP
      nlinarith [hm.rr_mem.2, hm.d_le_one, hm.rr_pos, K.l₂_pos]
    have hq : |P.q| = 2 := by change |K.r - 2| = 2; rw [hr]; norm_num
    have hA : (Y.B j).A ≤ CA_div K * x j * R := by
      change cutA (ρc c.rr c.d c.η (P.ctr j)) (x j) R P.q (X0K K) (X1K K) ≤ _
      unfold cutA gammaδ CA_div
      rw [hq]
      have hX0 := X0K_nonneg' K
      have hX1 := X1K_nonneg' K
      have hρ0 := (PolarCapScatChart3D.ρc_pos c.s₀_pos (P.ctr j)).le
      have hP0 : 0 ≤ placeP K.rhi K.l₂ := hρ0.trans hρ
      set P' := placeP K.rhi K.l₂
      set ρ := ρc c.rr c.d c.η (P.ctr j)
      set X0 := X0K K
      set X1 := X1K K
      set t := x j
      have hxR : 0 ≤ t * R := mul_nonneg hxj0.le hR.le
      have t2 : t ≤ t * R := by nlinarith
      have t3 : t * X0 ≤ X0 := mul_le_of_le_one_left hX0 hxj1
      have t3' : 2 * t * R * (t * X0) ≤ 2 * (t * R) * X0 := by nlinarith
      have t4 : 2 * t * R * (ρ * X1) ≤ 2 * (t * R) * (P' * X1) := by
        have := mul_le_mul_of_nonneg_right hρ hX1; nlinarith
      have t5 : t * X0 ≤ t * R * X0 := by nlinarith
      have hn1 : 0 ≤ t * R * X0 := mul_nonneg hxR hX0
      have hn2 : 0 ≤ t * R * X1 := mul_nonneg hxR hX1
      have hn3 : 0 ≤ t * R * (P' * X0) := mul_nonneg hxR (mul_nonneg hP0 hX0)
      have hn4 : 0 ≤ t * R * (P' * X1) := mul_nonneg hxR (mul_nonneg hP0 hX1)
      have key : 10 * t * R + 3 / 2 * 2 * t + (2 * t * R * (t * X0 + ρ * X1) +
          3 / 2 * t * (2 + X0)) ≤ (16 + (4 + 3 * P') * (X0 + X1) + 6 * P' * X0) * t * R := by
        linarith
      calc √2 * (10 * t * R + 3 / 2 * 2 * t + (2 * t * R * (t * X0 + ρ * X1) +
          3 / 2 * t * (2 + X0))) ≤ √2 * ((16 + (4 + 3 * P') * (X0 + X1) + 6 * P' * X0) * t * R) :=
            mul_le_mul_of_nonneg_left key (Real.sqrt_nonneg 2)
        _ = _ := by ring
    have hA1 : (Y.B j).A₁ ≤ CA1_div K * x j := by
      change cutA1 (ρc c.rr c.d c.η (P.ctr j)) (x j) R P.q (X0K K) (X1K K) (GψUnit / R) ≤ _
      unfold cutA1 gamma1 gammaδ CA1_div
      rw [hq]
      have hX0 := X0K_nonneg' K
      have hX1 := X1K_nonneg' K
      have hρ0 := (PolarCapScatChart3D.ρc_pos c.s₀_pos (P.ctr j)).le
      have hGψ := GψUnit_nonneg
      have hP0 : 0 ≤ placeP K.rhi K.l₂ := hρ0.trans hρ
      set P' := placeP K.rhi K.l₂
      set ρ := ρc c.rr c.d c.η (P.ctr j)
      set X0 := X0K K
      set X1 := X1K K
      set t := x j
      set g := GψUnit
      have hgR : g / R ≤ g := div_le_self hGψ hR1
      have hgR0 : 0 ≤ g / R := div_nonneg hGψ hR.le
      have e1 : g / R * (10 * t * R) = 10 * g * t := by field_simp
      have e2 : g / R * (2 * t * R * (t * X0 + ρ * X1)) = 2 * g * t * (t * X0 + ρ * X1) := by
        field_simp
      have s1 : g / R * (3 / 2 * 2 * t) ≤ 3 * g * t := by nlinarith
      have s2 : g / R * (3 / 2 * t * (2 + X0)) ≤ 3 / 2 * g * t * (2 + X0) := by
        have : 0 ≤ 3 / 2 * t * (2 + X0) := by positivity
        nlinarith
      have s3 : t * t ≤ t := by nlinarith
      have s4 : t * X0 ≤ X0 := mul_le_of_le_one_left hX0 hxj1
      have s5 : ρ * X1 ≤ P' * X1 := mul_le_mul_of_nonneg_right hρ hX1
      have s6 : ρ * X0 ≤ P' * X0 := mul_le_mul_of_nonneg_right hρ hX0
      have hgt : 0 ≤ g * t := mul_nonneg hGψ hxj0.le
      have s7 : g * t * (t * X0) ≤ g * t * X0 := mul_le_mul_of_nonneg_left s4 hgt
      have s8 : g * t * (ρ * X1) ≤ g * t * (P' * X1) := mul_le_mul_of_nonneg_left s5 hgt
      have s9 : t * ρ ≤ t * P' := mul_le_mul_of_nonneg_left hρ hxj0.le
      have s10 : t * (ρ * X0) ≤ t * (P' * X0) := mul_le_mul_of_nonneg_left s6 hxj0.le
      have s11 : t * (ρ * X1) ≤ t * (P' * X1) := mul_le_mul_of_nonneg_left s5 hxj0.le
      have n1 : 0 ≤ t * X0 := mul_nonneg hxj0.le hX0
      have n2 : 0 ≤ t * X1 := mul_nonneg hxj0.le hX1
      have n3 : 0 ≤ t * (P' * X0) := mul_nonneg hxj0.le (mul_nonneg hP0 hX0)
      have n4 : 0 ≤ t * (P' * X1) := mul_nonneg hxj0.le (mul_nonneg hP0 hX1)
      have n5 : 0 ≤ g * t * X0 := mul_nonneg hgt hX0
      have n6 : 0 ≤ g * t * X1 := mul_nonneg hgt hX1
      have n7 : 0 ≤ g * t * (P' * X0) := mul_nonneg hgt (mul_nonneg hP0 hX0)
      have n8 : 0 ≤ g * t * (P' * X1) := mul_nonneg hgt (mul_nonneg hP0 hX1)
      have n9 : 0 ≤ t * P' := mul_nonneg hxj0.le hP0
      have key : 6 * t + g / R * (10 * t * R) + (3 / 2 * 2 * t ^ 2 + g / R * (3 / 2 * 2 * t)) +
          (3 / 2 * ρ * t * (3 + 3 * X0 + 2 * X1) +
            g / R * (2 * t * R * (t * X0 + ρ * X1) + 3 / 2 * t * (2 + X0))) ≤
          (9 + 5 * P' + g * (16 + (4 + 3 * P') * (X0 + X1) + 6 * P' * X0) +
            (5 + 5 * P') * (X0 + X1)) * t := by
        rw [e1, mul_add (g / R), e2]
        linarith
      calc _ ≤ √2 * ((9 + 5 * P' + g * (16 + (4 + 3 * P') * (X0 + X1) + 6 * P' * X0) +
            (5 + 5 * P') * (X0 + X1)) * t) := mul_le_mul_of_nonneg_left key (Real.sqrt_nonneg 2)
        _ = _ := by ring
    have hA2 : (Y.B j).A₂ ≤ (CA_div K + 3 * CA1_div K) * x j * R := by
      change (Y.B j).A + 3 * (Y.B j).A₁ ≤ _
      have := CA1_div_nonneg K
      nlinarith [hA, hA1, mul_nonneg hxj0.le (by linarith : (0 : ℝ) ≤ R - 1)]
    exact ⟨hA, hA1, hA2⟩
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
  · have h := norm_frozenDiv_cut_le (hp j) (Y.B j) (w j)
    rw [← hcut j] at h
    have hD := Dop_tr_eq_Dop_nbr hR hη hF j u
    change ‖frozenDivL (hp j) (tr c.ch K.r (P.box j).B (Y.cut j u))‖ ≤
      ‖(Y.B j).Dop hF0 (Y.a₁ j) (Y.a₂ j) (Y.b j) (tr c.ch K.r (P.box j).B u)‖ + b0 j + b1 j
    rw [hD]; exact h
  · have hZ := norm_Zop_le hF0 (Y.B j) (w j)
    have hxj0 : 0 < x j := by dsimp only [x]; rw [j.2.xc_eq hR]; exact rowT_pos hR j.2.row_pos
    have hxjR : x j * R ≤ 1 := by have := j.2.2.2; nlinarith
    have hAle : (Y.B j).A ≤ CA_div K := by
      have := (hAB j).1; have := CA_div_nonneg K; nlinarith
    have hG1 : (Y.B j).G1 = GφUnit / R := rfl
    rw [hG1] at hZ
    simp only [zero_mul, zero_div, add_zero, b0, Nj, Real.sqrt_sq (norm_nonneg (w j))]
    refine hZ.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    unfold G_div
    rw [show 18 * (1 + CA_div K) * GφUnit / (R * F) =
      18 * ((1 + CA_div K) * (GφUnit / R)) / F by field_simp]
    gcongr
    exact div_nonneg GφUnit_nonneg hR.le
  · have hFop : b1 j ≤ √(DivL2Extension3D.errConst F (Y.B j).A (Y.B j).A₁ (Y.B j).A₂) *
        ‖tr c.ch K.r (P.box j).B (Y.cut j u)‖ := by
      have h := norm_errOpL_le hF0 (Y.B j).hc (Y.B j).hd (Y.B j).h₀ (Y.B j).h₁ (Y.B j).h₂
        (cutL (Y.B j).φ (Y.B j).contDiff1 (Y.B j).le_one (w j))
      nth_rw 2 [← hcut j] at h
      dsimp only [b1]; exact h
    have hsq := sqrt_errConst_le hF0 (Y.B j).A_nonneg ((abs_nonneg _).trans ((Y.B j).h₁ 0 0 0 0)) ((abs_nonneg _).trans ((Y.B j).h₂ 0 0 0))
    have hxj0 : 0 < x j := by dsimp only [x]; rw [j.2.xc_eq hR]; exact rowT_pos hR j.2.row_pos
    have hA1_div : (Y.B j).A₁ / F ≤ CA1_div K * x j * R := by
      have h1 : (Y.B j).A₁ / F ≤ (Y.B j).A₁ := div_le_self ((abs_nonneg _).trans ((Y.B j).h₁ 0 0 0 0)) hF
      have h2 := (hAB j).2.1
      have := CA1_div_nonneg K
      nlinarith [mul_nonneg hxj0.le (by linarith : (0 : ℝ) ≤ R - 1)]
    have hA2_div : (Y.B j).A₂ / F ≤ (CA_div K + 3 * CA1_div K) * x j * R :=
      (div_le_self ((abs_nonneg _).trans ((Y.B j).h₂ 0 0 0)) hF).trans (hAB j).2.2
    have hcoeff : √(DivL2Extension3D.errConst F (Y.B j).A (Y.B j).A₁ (Y.B j).A₂) ≤
        C1_div K / R + C1_div K * 1 * x j * R := by
      have h1 : √3 * (15 * (Y.B j).A + 15 * (Y.B j).A₁ / F + 4 * (Y.B j).A₂ / F) ≤
          C1_div K * 1 * x j * R := by
        have h3 : 0 ≤ √3 := Real.sqrt_nonneg 3
        have hin : 15 * (Y.B j).A + 15 * (Y.B j).A₁ / F + 4 * (Y.B j).A₂ / F ≤
            (19 * CA_div K + 27 * CA1_div K) * 1 * x j * R := by
          have e3 : 15 * (Y.B j).A₁ / F = 15 * ((Y.B j).A₁ / F) := by ring
          have e4 : 4 * (Y.B j).A₂ / F = 4 * ((Y.B j).A₂ / F) := by ring
          rw [e3, e4]; nlinarith [(hAB j).1, hA1_div, hA2_div]
        calc _ ≤ √3 * ((19 * CA_div K + 27 * CA1_div K) * 1 * x j * R) :=
              mul_le_mul_of_nonneg_left hin h3
          _ = _ := by unfold C1_div; ring
      have h2 : 0 ≤ C1_div K / R := div_nonneg (C1_div_nonneg K) hR.le
      linarith [hsq.trans h1]
    simp only [Uj, Real.sqrt_sq (norm_nonneg _)]
    exact hFop.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))

end DivSplit

/-! ## Section 4: `SingleClassRung K` and Unconditional Global Tensor Rigidity -/

section MainClosure

set_option maxHeartbeats 1000000 in
/-- **Construct `SingleClassRung K` for EVERY `ChartClass K` carrying `CurvedClassData K`.** -/
theorem singleClassRung_of_curvedClassData (K : ChartClass) (hdata : CurvedClassData K) :
    Nonempty (SingleClassRung K) := by
  rcases hdata with ⟨hr, hχ, _hΛ, D, hDR⟩
  set κ_min : ℝ := famMD D
  set κ_max : ℝ := max (famMD D) (famA K)
  have hκmin : 0 < κ_min := famMD_pos D
  have hκle : κ_min ≤ κ_max := le_max_left _ _
  have hκA : famA K ≤ κ_max := le_max_right _ _
  -- Frozen solenoidal coercivity threshold `F₀ ≥ max 1 (12 * κ_max)` and `Cs(F)`
  obtain ⟨F₀, hF₀_ge, hFroz_all⟩ := cutNormalOp_hFroz_L2 hκmin hκle cutEps_pos
  have hF₀1 : 1 ≤ F₀ := (le_max_left 1 (12 * κ_max)).trans hF₀_ge
  -- Per-`F` (R-independent) constants for `F ≥ F₀`
  let CsOf : ℝ → ℝ := fun F =>
    if hF : F₀ ≤ F then (hFroz_all F hF).choose else 1
  let CfOf : ℝ → ℝ := fun F =>
    if hF : 1 ≤ F then (cutNormalOp_boxH1_le hF hκmin hκle cutEps_pos).choose else 1
  let CcommOf : ℝ → ℝ := fun F =>
    if hF : 1 ≤ F then (cutNormalOpL2_commutator_boxH1_le hF hκmin hκle cutEps_pos).choose else 1
  let CcOf : ℝ → ℝ := fun F => CcommOf F * GφUnit
  let CnOf : ℝ → ℝ := fun F =>
    if hF : 1 ≤ F then (exists_normal_box_package hr hχ D hDR hF).choose else 1
  let CoOf : ℝ → ℝ := fun F =>
    if hF : 1 ≤ F then (exists_normal_box_package hr hχ D hDR hF).choose_spec.2.choose else 1
  let R0Of : ℝ → ℝ := fun F =>
    solR0 (CsOf F) (ovlNum4 : ℝ) (CcOf F + CnOf F + 0)
      (G_div K + 0 + C1_div K + C1_div K * 1) (CoOf F)
  let Rof : ℝ → ℝ := fun F => if F₀ ≤ F then max 4 (R0Of F) else 4
  let δof : ℝ → ℝ := fun F =>
    if F₀ ≤ F then min (1 / (32 * Rof F)) (1 / (2 * Rof F * R0Of F)) else 1
  have hRof_ge4 : ∀ F, 4 ≤ Rof F := fun F => by
    dsimp only [Rof]; split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hRof_pos : ∀ F, 0 < Rof F := fun F => lt_of_lt_of_le (by norm_num) (hRof_ge4 F)
  have hCs_pos : ∀ F, F₀ ≤ F → 0 < CsOf F := fun F hF => by
    dsimp only [CsOf]; rw [dite_eq_left hF]; exact (hFroz_all F hF).choose_spec.1
  have hCc_nonneg : ∀ F, 1 ≤ F → 0 ≤ CcOf F := fun F hF => by
    dsimp only [CcOf, CcommOf]; rw [dite_eq_left hF]
    exact mul_nonneg (cutNormalOpL2_commutator_boxH1_le hF hκmin hκle cutEps_pos).choose_spec.1.le
      GφUnit_nonneg
  have hCn_nonneg : ∀ F, 1 ≤ F → 0 ≤ CnOf F := fun F hF => by
    dsimp only [CnOf]; rw [dite_eq_left hF]
    exact (exists_normal_box_package hr hχ D hDR hF).choose_spec.1
  have hCo_nonneg : ∀ F, 1 ≤ F → 0 ≤ CoOf F := fun F hF => by
    dsimp only [CoOf]; rw [dite_eq_left hF]
    exact (exists_normal_box_package hr hχ D hDR hF).choose_spec.2.choose_spec.1
  have hR0_ge1 : ∀ F, F₀ ≤ F → 1 ≤ R0Of F := fun F hF => by
    have hF1 : 1 ≤ F := hF₀1.trans hF
    exact one_le_solR0 (hCs_pos F hF).le (by linarith [hCc_nonneg F hF1, hCn_nonneg F hF1])
      (by linarith [G_div_nonneg K, C1_div_nonneg K]) (hCo_nonneg F hF1)
  have hδof_pos : ∀ F, 0 < δof F := fun F => by
    dsimp only [δof]; split_ifs with hF
    · have hR0 := hRof_pos F
      have h1 := hR0_ge1 F hF
      exact lt_min (by positivity) (by positivity)
    · exact one_pos
  -- Assemble all four fields of `SingleClassRung K`
  let Bx : BoxSystem K := BxR K Rof δof
  let Nt : NormalOps K := ntPsi K (wtPsi K)
  have hhZero : HZero K Bx := hZero_BxR Rof δof (fun F _ => hδof_pos F)
  have hCoVAE := normalKernelCoVAE_ntPsi hχ
  -- Common per-(F, c, fam) box setup for both `StarSolBound` and `NormalUpperBound`
  have hStar : StarSolBound K Bx Nt := by
    refine ⟨F₀, fun F hF => ?_⟩
    have hF1 : 1 ≤ F := hF₀1.trans hF
    have hF0 : 0 < F := one_pos.trans_le hF1
    have hFκ : 12 * κ_max ≤ F := ((le_max_right 1 (12 * κ_max)).trans hF₀_ge).trans hF
    have hR4 : 4 ≤ Rof F := hRof_ge4 F
    have hR1 : 1 ≤ Rof F := (by norm_num : (1 : ℝ) ≤ 4).trans hR4
    have hR0 : 0 < Rof F := hRof_pos F
    have hR_sol : R0Of F ≤ Rof F := by dsimp only [Rof]; rw [if_pos hF]; exact le_max_right _ _
    have hδ0 : 0 < δof F := hδof_pos F
    have hδR32 : 32 * δof F * Rof F ≤ 1 := by
      have h1 : δof F ≤ 1 / (32 * Rof F) := by
        dsimp only [δof]; rw [if_pos hF]; exact min_le_left _ _
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 32 * Rof F)).1 h1
      linarith
    have hδ_sol : 2 * δof F ≤ 1 / (Rof F * R0Of F) := by
      have h1 : δof F ≤ 1 / (2 * Rof F * R0Of F) := by
        dsimp only [δof]; rw [if_pos hF]; exact min_le_right _ _
      have hR01 := hR0_ge1 F hF
      rw [le_div_iff₀ (by positivity)] at h1 ⊢
      linarith
    obtain ⟨η_pkg, hη_pkg_pos, hη_pkg_le, hpkg⟩ :=
      (exists_normal_box_package hr hχ D hDR hF1).choose_spec.2.choose_spec.2 (Rof F) hR4
    refine ⟨min η_pkg (etaBend D), lt_min hη_pkg_pos (etaBend_pos D),
      Real.sqrt 6 * CsOf F, δof F, hδ0, fun c hcη fam hfam => ?_⟩
    have hη_pkg : c.η ≤ η_pkg := hcη.trans (min_le_left _ _)
    have hη_bend : c.η ≤ etaBend D := hcη.trans (min_le_right _ _)
    have hη_large : c.η ≤ etaLarge K (Rof F) := hη_pkg.trans hη_pkg_le
    dsimp only [Bx]
    rw [BxR_eq Rof δof hR0 hη_large hF1]
    let P := familyR c hR0 hη_large F hF0 (δof F)
    let Y := P.toBoxFamily
    have hfa := familyR_facts c hR0 hη_large F hF1 (δof F) hδ0
    let x : P.ι → ℝ := fun j => xc c.rr c.d c.η (P.ctr j)
    refine starSolBoundOn_of_boxes Y.toBoxData.B (fun u => ‖u‖) (Nt c F fam) Y.toBoxData.div
      (admSet c c.Ulat) (δof F) (M := (ovlNum4 : ℝ)) (Cs := CsOf F) (R := Rof F) (F := F)
      (Cc := CcOf F) (Cn := CnOf F) (Ct := 0) (Co := CoOf F) (G := G_div K) (Cz := 0)
      (C1 := C1_div K) (τ := 1) x (Nat.cast_nonneg _) (hCs_pos F hF).le hF1
      (hCc_nonneg F hF1) (hCn_nonneg F hF1) le_rfl (hCo_nonneg F hF1)
      (G_div_nonneg K) le_rfl (C1_div_nonneg K) zero_le_one (fun _ => norm_nonneg _)
      hR_sol (fun j => (by dsimp only [x]; rw [j.2.xc_eq hR0]; exact (rowT_pos hR0 j.2.row_pos).le))
      (fun j => (hfa.x_small j).trans hδ_sol) fun u hu => ?_
    -- Assemble all per-box fields of `SolBoxInputs` for `u`
    have hbend : ∀ j : P.ι, ∀ θ : ℝ,
        κ_min ≤ bendForm (Y.a₁ j) (Y.a₂ j) (Y.b j) (Real.cos θ) (Real.sin θ) ∧
        bendForm (Y.a₁ j) (Y.a₂ j) (Y.b j) (Real.cos θ) (Real.sin θ) ≤ κ_max := by
      intro j θ
      refine ⟨bend_floor_of_data D c hη_bend j.2.1 θ, ?_⟩
      have hcoef : |Y.a₁ j| + |Y.a₂ j| + |Y.b j| ≤ famA K := hfa.coef_le j
      unfold bendForm
      have h1 : |Real.cos θ ^ 2| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
      have h2 : |Real.sin θ ^ 2| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ)
      have h3 : |2 * Real.cos θ * Real.sin θ| ≤ 1 := by
        have : 2 * Real.cos θ * Real.sin θ = Real.sin (2 * θ) := by
          rw [Real.sin_two_mul]; ring
        rw [this]; exact Real.abs_sin_le_one _
      calc Y.a₁ j * Real.cos θ ^ 2 + 2 * Y.b j * Real.cos θ * Real.sin θ + Y.a₂ j * Real.sin θ ^ 2
          ≤ |Y.a₁ j| * 1 + |Y.b j| * 1 + |Y.a₂ j| * 1 := by
            have hcs := Real.abs_cos_le_one θ
            have hsn := Real.abs_sin_le_one θ
            have ha := le_abs_self (Y.a₁ j * Real.cos θ ^ 2)
            have hb := le_abs_self (Y.b j * (2 * Real.cos θ * Real.sin θ))
            have hc := le_abs_self (Y.a₂ j * Real.sin θ ^ 2)
            rw [abs_mul] at ha hb hc
            nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (Y.a₁ j)),
              mul_le_mul_of_nonneg_left h3 (abs_nonneg (Y.b j)),
              mul_le_mul_of_nonneg_left h2 (abs_nonneg (Y.a₂ j))]
        _ ≤ famA K := by linarith
        _ ≤ κ_max := hκA
    have hp : ∀ j : P.ι, Admissible κ_max F (Y.a₁ j) (Y.a₂ j) (Y.b j) := fun j => by
      have hcoef : |Y.a₁ j| + |Y.a₂ j| + |Y.b j| ≤ famA K := hfa.coef_le j
      exact ⟨(hκmin.trans_le hκle).le,
        by linarith [abs_nonneg (Y.a₂ j), abs_nonneg (Y.b j)],
        by linarith [abs_nonneg (Y.a₁ j), abs_nonneg (Y.b j)],
        by linarith [abs_nonneg (Y.a₁ j), abs_nonneg (Y.a₂ j)], hFκ, hF0⟩
    let w : P.ι → L2S := fun j => tr c.ch K.r (P.box j).B (mulInd (nbrSet c (Rof F) (P.box j).B) u)
    let vCut : P.ι → L2S := fun j => tr c.ch K.r (P.box j).B (Y.cut j u)
    let Ncut : ∀ j : P.ι, L2S →L[ℂ] L2S := fun j =>
      cutNormalOpL2 hF1 hκmin hκle cutEps_pos (hbend j)
    let Uj : P.ι → ℝ := fun j => ‖vCut j‖ ^ 2
    let Nj : P.ι → ℝ := fun j => ‖w j‖ ^ 2
    let fj : P.ι → ℝ := fun j => boxH1 (Ncut j (vCut j))
    let hj : P.ι → ℝ := fun j => ‖frozenDivL (hp j) (vCut j)‖
    let cj : P.ι → ℝ := fun j =>
      boxH1 (cutL (Y.B j).φ (Y.B j).contDiff1 (Y.B j).le_one (Ncut j (w j)) -
        Ncut j (vCut j))
    let uNear : P.ι → c.ch.L2F K.r := fun j => mulInd (nbrSet c (Rof F) (P.box j).B) u
    let uFar : P.ι → c.ch.L2F K.r := fun j => u - uNear j
    let nj : P.ι → ℝ := fun j =>
      boxH1 (cutL (Y.B j).φ (Y.B j).contDiff1 (Y.B j).le_one (Ncut j (w j)) -
        tr c.ch K.r (P.box j).B (Y.cut j (Nt c F fam (uNear j))))
    let oj : P.ι → ℝ := fun j =>
      boxH1 (tr c.ch K.r (P.box j).B (Y.cut j (Nt c F fam (uFar j))))
    let b0 : P.ι → ℝ := fun j => ‖(Y.B j).Zop hF0 (w j)‖
    let b1 : P.ι → ℝ := fun j => ‖(Y.B j).Fop hF0 (w j)‖
    have hdiv := div_zero_first_BxR hr hR1 hη_large hF1 hδ0 hδR32 hκA hFκ u
    obtain ⟨_, hWInt, hNear_bnd, hFar_bnd⟩ := hpkg c hη_pkg fam hfam (δof F) hδ0 hδR32 u
    have hcut_eq : ∀ j : P.ι, vCut j = cutL (Y.B j).φ (Y.B j).contDiff1 (Y.B j).le_one (w j) :=
      fun j => NormalCutGlobalSchur3D.tr_cut_eq_cutL_nbr hR0 hη_large hF1 j u
    refine ⟨Uj, Nj, fj, hj, cj, nj, fun _ => 0, oj, b0, b1,
      { Uj_nonneg := fun _ => sq_nonneg _
        Uj_le_Nj := fun j => Uj_le_Nj hR0 hη_large hF1 j u
        fj_nonneg := fun _ => Real.sqrt_nonneg _
        hj_nonneg := fun _ => norm_nonneg _
        cj_nonneg := fun _ => Real.sqrt_nonneg _
        nj_nonneg := fun _ => Real.sqrt_nonneg _
        tj_nonneg := fun _ => le_rfl
        b0_nonneg := fun _ => norm_nonneg _
        b1_nonneg := fun _ => norm_nonneg _
        pou := pou_familyR hR0 hη_large hF1 hδ0 hu
        ovl := tsum_nj_le_ovl4 hR0 hη_large hF1 hδ0 hδR32 u
        froz := fun j => by
          have hfr := (hFroz_all F hF).choose_spec.2 (Y.a₁ j) (Y.a₂ j) (Y.b j)
            (hbend j) (hp j) (vCut j)
          have hCsEq : CsOf F = (hFroz_all F hF).choose := by
            dsimp only [CsOf]; rw [dite_eq_left hF]
          rw [hCsEq]; exact hfr
        dec := fun j => by
          obtain ⟨hW1, hW2, hW3, hW4, hW5⟩ := hWInt j (hbend j)
          have hsplit_u : tr c.ch K.r (P.box j).B (Y.cut j (Nt c F fam u)) =
              tr c.ch K.r (P.box j).B (Y.cut j (Nt c F fam (uNear j))) +
                tr c.ch K.r (P.box j).B (Y.cut j (Nt c F fam (uFar j))) := by
            have hu_eq : u = uNear j + uFar j := by simp [uFar]
            conv_lhs => rw [hu_eq, map_add]
            exact NormalCutGlobalSchur3D.tr_cut_add hR0 hη_large hF1 j _ _
          have hid : Ncut j (vCut j) =
              tr c.ch K.r (P.box j).B (Y.cut j (Nt c F fam u)) -
                tr c.ch K.r (P.box j).B (Y.cut j (Nt c F fam (uFar j))) +
                (cutL (Y.B j).φ (Y.B j).contDiff1 (Y.B j).le_one (Ncut j (w j)) -
                  tr c.ch K.r (P.box j).B (Y.cut j (Nt c F fam (uNear j)))) -
                (cutL (Y.B j).φ (Y.B j).contDiff1 (Y.B j).le_one (Ncut j (w j)) -
                  Ncut j (vCut j)) := by
            rw [hsplit_u]; abel
          have htri1 := boxH1_sub_le ((hW2.sub hW4).add (hW5.sub hW3)) (hW5.sub hW1)
          have htri2 := boxH1_add_le (hW2.sub hW4) (hW5.sub hW3)
          have htri3 := boxH1_sub_le hW2 hW4
          change boxH1 (Ncut j (vCut j)) ≤
            boxH1 (tr c.ch K.r (P.box j).B (Y.cut j (Nt c F fam u))) + cj j + nj j + 0 + oj j
          rw [hid]
          linarith
        comm := fun j => by
          have hcm := (cutNormalOpL2_commutator_boxH1_le hF1 hκmin hκle cutEps_pos).choose_spec.2
            (Y.a₁ j) (Y.a₂ j) (Y.b j) (hbend j) (Y.B j).contDiff1 (Y.B j).le_one
            (fun Z => fderiv_phiScale_le hR0 Z) (w j)
          have hCcEq : CcOf F / Rof F =
              (cutNormalOpL2_commutator_boxH1_le hF1 hκmin hκle cutEps_pos).choose *
                (GφUnit / Rof F) := by
            dsimp only [CcOf, CcommOf]; rw [dite_eq_left hF1]; ring
          rw [← hcut_eq j] at hcm
          simpa only [cj, Nj, Real.sqrt_sq (norm_nonneg (w j)), hCcEq] using hcm
        normal := fun j => by
          have hCnEq : CnOf F = (exists_normal_box_package hr hχ D hDR hF1).choose := by
            dsimp only [CnOf]; rw [dite_eq_left hF1]
          rw [hCnEq]
          simpa only [nj, Nj, Real.sqrt_sq (norm_nonneg (w j))] using hNear_bnd j (hbend j)
        tail := fun _ => by simp
        far := by
          have hCoEq : CoOf F =
              (exists_normal_box_package hr hχ D hDR hF1).choose_spec.2.choose := by
            dsimp only [CoOf]; rw [dite_eq_left hF1]
          rw [tsum_eq_iSup_sum]
          refine iSup_le fun s => ?_
          rw [hCoEq]
          refine le_of_eq_of_le
            (ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg (oj j)).symm ?_
          exact ENNReal.ofReal_le_ofReal (hFar_bnd s)
        div := hdiv.1
        zero := hdiv.2.1
        first := hdiv.2.2 }⟩
  have hUpper : NormalUpperBound K Bx Nt := by
    refine ⟨F₀, fun F hF => ?_⟩
    have hF1 : 1 ≤ F := hF₀1.trans hF
    have hF0 : 0 < F := one_pos.trans_le hF1
    have hR4 : 4 ≤ Rof F := hRof_ge4 F
    have hR1 : 1 ≤ Rof F := (by norm_num : (1 : ℝ) ≤ 4).trans hR4
    have hR0 : 0 < Rof F := hRof_pos F
    have hδ0 : 0 < δof F := hδof_pos F
    have hδR32 : 32 * δof F * Rof F ≤ 1 := by
      have h1 : δof F ≤ 1 / (32 * Rof F) := by
        dsimp only [δof]; rw [if_pos hF]; exact min_le_left _ _
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 32 * Rof F)).1 h1
      linarith
    obtain ⟨η_pkg, hη_pkg_pos, hη_pkg_le, hpkg⟩ :=
      (exists_normal_box_package hr hχ D hDR hF1).choose_spec.2.choose_spec.2 (Rof F) hR4
    have hCf_pos : 0 < CfOf F := by
      dsimp only [CfOf]; rw [dite_eq_left hF1]
      exact (cutNormalOp_boxH1_le hF1 hκmin hκle cutEps_pos).choose_spec.1
    let Cfar : ℝ := CoOf F / Rof F
    let CU : ℝ := Real.sqrt (5 * (2 * (CfOf F + CcOf F + 2 * CnOf F) ^ 2 *
      ((ovlNum : ℝ) + (ovlNum4 : ℝ)) + Cfar ^ 2))
    refine ⟨min η_pkg (etaBend D), lt_min hη_pkg_pos (etaBend_pos D), CU,
      fun c hcη fam hfam u => ?_⟩
    have hη_pkg : c.η ≤ η_pkg := hcη.trans (min_le_left _ _)
    have hη_bend : c.η ≤ etaBend D := hcη.trans (min_le_right _ _)
    have hη_large : c.η ≤ etaLarge K (Rof F) := hη_pkg.trans hη_pkg_le
    dsimp only [Bx]
    rw [BxR_eq Rof δof hR0 hη_large hF1]
    let P := familyR c hR0 hη_large F hF0 (δof F)
    let Y := P.toBoxFamily
    have hfa := familyR_facts c hR0 hη_large F hF1 (δof F) hδ0
    refine h1Box_le_of_finite Y.toBoxData.B (Real.sqrt_nonneg _) (norm_nonneg u) fun s => ?_
    have hbend : ∀ j : P.ι, ∀ θ : ℝ,
        κ_min ≤ bendForm (Y.a₁ j) (Y.a₂ j) (Y.b j) (Real.cos θ) (Real.sin θ) ∧
        bendForm (Y.a₁ j) (Y.a₂ j) (Y.b j) (Real.cos θ) (Real.sin θ) ≤ κ_max := by
      intro j θ
      refine ⟨bend_floor_of_data D c hη_bend j.2.1 θ, ?_⟩
      have hcoef : |Y.a₁ j| + |Y.a₂ j| + |Y.b j| ≤ famA K := hfa.coef_le j
      unfold bendForm
      have h1 : |Real.cos θ ^ 2| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
      have h2 : |Real.sin θ ^ 2| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ)
      have h3 : |2 * Real.cos θ * Real.sin θ| ≤ 1 := by
        have : 2 * Real.cos θ * Real.sin θ = Real.sin (2 * θ) := by
          rw [Real.sin_two_mul]; ring
        rw [this]; exact Real.abs_sin_le_one _
      calc Y.a₁ j * Real.cos θ ^ 2 + 2 * Y.b j * Real.cos θ * Real.sin θ + Y.a₂ j * Real.sin θ ^ 2
          ≤ |Y.a₁ j| * 1 + |Y.b j| * 1 + |Y.a₂ j| * 1 := by
            have ha := le_abs_self (Y.a₁ j * Real.cos θ ^ 2)
            have hb := le_abs_self (Y.b j * (2 * Real.cos θ * Real.sin θ))
            have hc := le_abs_self (Y.a₂ j * Real.sin θ ^ 2)
            rw [abs_mul] at ha hb hc
            nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (Y.a₁ j)),
              mul_le_mul_of_nonneg_left h3 (abs_nonneg (Y.b j)),
              mul_le_mul_of_nonneg_left h2 (abs_nonneg (Y.a₂ j))]
        _ ≤ famA K := by linarith
        _ ≤ κ_max := hκA
    obtain ⟨_, hWInt, hNear_bnd, hFar_bnd⟩ := hpkg c hη_pkg fam hfam (δof F) hδ0 hδR32 u
    let w : P.ι → L2S := fun j => tr c.ch K.r (P.box j).B (mulInd (nbrSet c (Rof F) (P.box j).B) u)
    let vCut : P.ι → L2S := fun j => tr c.ch K.r (P.box j).B (Y.cut j u)
    let Ncut : ∀ j : P.ι, L2S →L[ℂ] L2S := fun j =>
      cutNormalOpL2 hF1 hκmin hκle cutEps_pos (hbend j)
    let uNear : P.ι → c.ch.L2F K.r := fun j => mulInd (nbrSet c (Rof F) (P.box j).B) u
    let uFar : P.ι → c.ch.L2F K.r := fun j => u - uNear j
    have hcut_eq : ∀ j : P.ι, vCut j = cutL (Y.B j).φ (Y.B j).contDiff1 (Y.B j).le_one (w j) :=
      fun j => NormalCutGlobalSchur3D.tr_cut_eq_cutL_nbr hR0 hη_large hF1 j u
    have hCU_sq : CU ^ 2 = 5 * (2 * (CfOf F + CcOf F + 2 * CnOf F) ^ 2 *
        ((ovlNum : ℝ) + (ovlNum4 : ℝ)) + Cfar ^ 2) :=
      Real.sq_sqrt (by positivity)
    rw [hCU_sq]
    have hovlU_fin : ∑ j ∈ s, ‖vCut j‖ ^ 2 ≤ (ovlNum : ℝ) * ‖u‖ ^ 2 := by
      have h1 := ovlU_familyR hR0 hη_large hF1 hδ0 u
      have h2 : ENNReal.ofReal (∑ j ∈ s, ‖vCut j‖ ^ 2) ≤
          ENNReal.ofReal ((ovlNum : ℝ) * ‖u‖ ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _]
        exact (ENNReal.sum_le_tsum s).trans h1
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
    have hovlN_fin : ∑ j ∈ s, ‖w j‖ ^ 2 ≤ (ovlNum4 : ℝ) * ‖u‖ ^ 2 := by
      have h1 := tsum_nj_le_ovl4 hR0 hη_large hF1 hδ0 hδR32 u
      have h2 : ENNReal.ofReal (∑ j ∈ s, ‖w j‖ ^ 2) ≤
          ENNReal.ofReal ((ovlNum4 : ℝ) * ‖u‖ ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _]
        exact (ENNReal.sum_le_tsum s).trans h1
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
    refine normal_upper_assembly s (U := ‖u‖ ^ 2) (Λ := (ovlNum : ℝ)) (M := (ovlNum4 : ℝ))
      (R := Rof F) (Cf := CfOf F) (Cc := CcOf F) (Cn := CnOf F) (Cfar := Cfar)
      (x := fun j => xc c.rr c.d c.η (P.ctr j)) (Uj := fun j => ‖vCut j‖ ^ 2)
      (Nj := fun j => ‖w j‖ ^ 2)
      (vj := fun j => Y.toBoxData.B.h1 j (Y.toBoxData.B.cut j (Nt c F fam u)))
      (fj := fun j => boxH1 (Ncut j (vCut j)))
      (tj := fun _ => 0)
      (cj := fun j => boxH1 (cutL (Y.B j).φ (Y.B j).contDiff1 (Y.B j).le_one (Ncut j (w j)) -
        Ncut j (vCut j)))
      (nj := fun j => boxH1 (cutL (Y.B j).φ (Y.B j).contDiff1 (Y.B j).le_one (Ncut j (w j)) -
        tr c.ch K.r (P.box j).B (Y.cut j (Nt c F fam (uNear j)))))
      (rj := fun j => boxH1 (tr c.ch K.r (P.box j).B (Y.cut j (Nt c F fam (uFar j)))))
      hCf_pos.le (hCc_nonneg F hF1) (hCn_nonneg F hF1) hR1
      (fun j _ => by rw [j.2.xc_eq hR0]; exact (rowT_pos hR0 j.2.row_pos).le)
      (fun j _ => by have := hfa.x_small j; nlinarith)
      (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
      (fun j _ => Y.toBoxData.B.h1_nonneg j _) (fun _ _ => Real.sqrt_nonneg _)
      (fun _ _ => le_rfl) (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
      (fun j _ => by
        obtain ⟨hW1, _, hW3, hW4, hW5⟩ := hWInt j (hbend j)
        have hsplit_u : tr c.ch K.r (P.box j).B (Y.cut j (Nt c F fam u)) =
            Ncut j (vCut j) +
              (cutL (Y.B j).φ (Y.B j).contDiff1 (Y.B j).le_one (Ncut j (w j)) - Ncut j (vCut j)) -
              (cutL (Y.B j).φ (Y.B j).contDiff1 (Y.B j).le_one (Ncut j (w j)) -
                tr c.ch K.r (P.box j).B (Y.cut j (Nt c F fam (uNear j)))) +
              tr c.ch K.r (P.box j).B (Y.cut j (Nt c F fam (uFar j))) := by
          have hu_eq : u = uNear j + uFar j := by simp [uFar]
          have hadd := NormalCutGlobalSchur3D.tr_cut_add hR0 hη_large hF1 j
            (Nt c F fam (uNear j)) (Nt c F fam (uFar j))
          conv_lhs => rw [hu_eq, map_add, hadd]
          abel
        change boxH1 (tr c.ch K.r (P.box j).B (Y.cut j (Nt c F fam u))) ≤ _
        rw [hsplit_u]
        have h1 := boxH1_add_le ((hW1.add (hW5.sub hW1)).sub (hW5.sub hW3)) hW4
        have h2 := boxH1_sub_le (hW1.add (hW5.sub hW1)) (hW5.sub hW3)
        have h3 := boxH1_add_le hW1 (hW5.sub hW1)
        linarith)
      (fun j _ => by
        have h := (cutNormalOp_boxH1_le hF1 hκmin hκle cutEps_pos).choose_spec.2
          (Y.a₁ j) (Y.a₂ j) (Y.b j) (hbend j) (vCut j)
        have hCfEq : CfOf F = (cutNormalOp_boxH1_le hF1 hκmin hκle cutEps_pos).choose := by
          dsimp only [CfOf]; rw [dite_eq_left hF1]
        simpa only [Real.sqrt_sq (norm_nonneg (vCut j)), hCfEq] using h)
      (fun j _ => by positivity)
      (fun j _ => by
        have hcm := (cutNormalOpL2_commutator_boxH1_le hF1 hκmin hκle cutEps_pos).choose_spec.2
          (Y.a₁ j) (Y.a₂ j) (Y.b j) (hbend j) (Y.B j).contDiff1 (Y.B j).le_one
          (fun Z => fderiv_phiScale_le hR0 Z) (w j)
        have hCcEq : CcOf F / Rof F =
            (cutNormalOpL2_commutator_boxH1_le hF1 hκmin hκle cutEps_pos).choose *
              (GφUnit / Rof F) := by
          dsimp only [CcOf, CcommOf]; rw [dite_eq_left hF1]; ring
        rw [← hcut_eq j] at hcm
        simpa only [Real.sqrt_sq (norm_nonneg (w j)), hCcEq] using hcm)
      (fun j _ => by
        have hCnEq : CnOf F = (exists_normal_box_package hr hχ D hDR hF1).choose := by
          dsimp only [CnOf]; rw [dite_eq_left hF1]
        rw [hCnEq]
        simpa only [Real.sqrt_sq (norm_nonneg (w j))] using hNear_bnd j (hbend j))
      (by
        have hCoEq : CoOf F =
            (exists_normal_box_package hr hχ D hDR hF1).choose_spec.2.choose := by
          dsimp only [CoOf]; rw [dite_eq_left hF1]
        have hfar := hFar_bnd s
        rw [← hCoEq] at hfar
        calc _ ≤ CoOf F ^ 2 * ‖u‖ ^ 2 / Rof F ^ 2 := hfar
          _ = Cfar ^ 2 * ‖u‖ ^ 2 := by simp only [Cfar]; ring)
      hovlU_fin hovlN_fin
  exact ⟨{
    Bx := Bx
    Nt := Nt
    hZero := hhZero
    starSol := hStar
    normalUpper := hUpper
    kernelCoVAE := hCoVAE
  }⟩

/-- **UNCONDITIONAL CURVED 3D GLOBAL SYMMETRIC 2-TENSOR RIGIDITY (SUV 2018):**
For EVERY smooth `C⁴` curved Riemannian metric `g` on the shell `{τlo ≤ ‖z‖ ≤ R₀ + ε}` with
strictly convex Euclidean spheres, EVERY `L²` symmetric 2-tensor `f` supported in `Mset ⊆ B̄(0, R₀)`
whose geodesic X-ray transform vanishes on all geodesics of `g` (`NullG`) is a potential tensor
`f = d^s_g w` a.e. on `{r₀ ≤ ‖z‖ ≤ R₀}` for a vector field `w` vanishing outside `Mset`.
Zero remaining hypotheses, zero `sorry`, standard axioms only. -/
theorem global_tensor_rigidity_curved_unconditional {g : Form3D} {R₀ ε c τlo r₀ : ℝ}
    (hτ : 0 < τlo) (hR : τlo ≤ R₀) (hε : 0 < ε) (hc : 0 < c)
    (hsym : ∀ x u w, g x u w = g x w u)
    (hg : MetricChordFlowOfMetric3D.MetricNearShell g 0 (R₀ + 3 * ε) c 4)
    (hconv : ShellConvexExtension3D.SpheresConvexOn g τlo (R₀ + ε)) (hr₀ : τlo < r₀)
    {f : E3 → Sym6} {Mset : Set E3} (hM : Mset ⊆ Metric.closedBall 0 R₀)
    (hMband : {z : E3 | τlo ≤ ‖z‖ ∧ ‖z‖ < R₀} ⊆ Mset)
    (hreg : GlobalTensorRigidity3D.ShellReg Mset f) (hsupp : ∀ z, z ∉ Mset → f z = 0)
    (hdata : ShellGlobalChart3D.NullG (R₀ + ε / 4) g f) :
    ∃ R > R₀ + 3 * ε, ∃ w : E3 → UCOnTau3D.EField,
      GlobalTensorRigidity3D.shellBdry Mset (Metric.ball 0 R) w ∧
      ∀ᵐ z ∂volume, r₀ ≤ ‖z‖ ∧ ‖z‖ ≤ R₀ → f z = GlobalTensorRigidity3D.dsE g w z :=
  global_tensor_rigidity_of_singleClass hτ hR hε hc hsym hg hconv hr₀ hM hMband hreg hsupp hdata
    singleClassRung_of_curvedClassData

end MainClosure

end MathlibExt.Analysis.Scattering.RungOpenComplete3D
