/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12StabPairingErr3D

/-!
# Explicit sizes of the cut CGO solutions (CAL-STAB-ROUGH-W12, rung SB4, slice 3a)

The error of `W12StabPairingErr3D` is `δ · A · B` with `A, B` the `H¹(Q_L)` norms of the cut CGO
solutions `χ e^{x·ζ} u` (`cgoCutNorm`). This file makes them explicit (paper
`PAPER_STABILITY.md` §4.5, Q7, items (a) and (b)).

* `cutH1_zero`, `norm_cutH1_le`: `‖χ U‖_{H¹} ≤ 4 M ‖U‖_{H¹}` for a cutoff with `|χ|, |∇χ| ≤ M`.
* `norm_le_of_mem_box`: points of `Q_L` have `‖x‖ ≤ 3L/2`.
* `norm_habCGOExp_le`: `|e^{x·ζ}| ≤ e^{|τ| ‖x‖}`; `norm_habZeta_le`: `|ζ_m| ≤ 2|τ|`.
* `norm_expPartH1_le`: for `‖x‖ ≤ ρ` on `Q_L`,
  `‖ℓ(e^{x·ζ} u)‖_{H¹(Q)} ≤ ‖ℓ‖ e^{|τ|ρ} ((1 + 6|τ|) ‖u‖_{L²(Q)} + Σ_m ‖∂_m u‖_{L²(Q)})`.
* `cgoCutNorm_le` (**headline**): the size of the realised CGO solution of `(z, g)`:
  `A ≤ 8 M e^{|τ|ρ} ((1 + 6|τ|) ‖u‖_{L²(Q)} + Σ_m ‖∂_m u‖_{L²(Q)})`, `u = φ_g - Φ(𝒜 z)`.

The constants are cruder than the paper's (`√(2 + 4τ²)` there, `1 + 6|τ|` and `3L/2` here); the
exponential rate `e^{|τ|ρ}` is the one that matters and is kept.

## Status

SB4 slice 3a. Open: the trace-norm bound of the compressed error (needs a Hilbert–Schmidt bound
for `g ↦ W₁ C₁⁺ g` into the `H¹(Q)` jet).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12StabSizes3D

open MeasureTheory Filter

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanBrownDataLink3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxCutoffMul3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.HabermanW13DtNLink3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.W12MollifiedIdentity3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12RealiseSol3D
open MathlibExt.Analysis.Scattering.W12BoxConjSol3D
open MathlibExt.Analysis.Scattering.W12ConjSolBox3D
open MathlibExt.Analysis.Scattering.W12ComplexPairing3D
open MathlibExt.Analysis.Scattering.W12AdjointFrame3D
open MathlibExt.Analysis.Scattering.W12PairingExpand3D
open MathlibExt.Analysis.Scattering.W12PairingTerms3D
open MathlibExt.Analysis.Scattering.W12PairingOps3D
open MathlibExt.Analysis.Scattering.W12PairingIdentity3D
open MathlibExt.Analysis.Scattering.W12StabDataError3D

open MathlibExt.Analysis.Scattering.HabermanBrownProduct3D
open MathlibExt.Analysis.Scattering.W12StabPairingErr3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

/-! ## Section 1: the cutoff -/

section Cut

variable {L : ℝ} {χ : R3 → ℝ} {M : ℝ}

theorem cutH1_zero (hc : IsCut χ M) : cutH1 hc (0 : H1Box3 L) = 0 := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [cutH1_ae hc (0 : H1Box3 L),
    Lp.coeFn_zero (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)] with x h1 h2
  rw [h1, Submodule.coe_zero, h2]
  refine PiLp.ext fun k => ?_
  cases k using Fin.cases <;> simp [cutVec]

/-- **(a)** `‖χ U‖_{H¹(Q)} ≤ 4 M ‖U‖_{H¹(Q)}`. -/
theorem norm_cutH1_le (hc : IsCut χ M) (U : H1Box3 L) : ‖cutH1 hc U‖ ≤ 4 * M * ‖U‖ := by
  have h := dist_cutH1_le hc U 0
  rwa [cutH1_zero, dist_zero_right, dist_zero_right] at h

end Cut

/-! ## Section 2: pointwise sizes -/

/-- Points of the cube `Q_L` have norm at most `3L/2`. -/
theorem norm_le_of_mem_box {L : ℝ} {x : R3} (hx : x ∈ boxSetND b3 L) : ‖x‖ ≤ 3 * L / 2 := by
  have hs := b3.sum_repr' x
  calc ‖x‖ = ‖∑ j, inner ℝ (b3 j) x • b3 j‖ := by rw [hs]
    _ ≤ ∑ j, ‖inner ℝ (b3 j) x • b3 j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3, L / 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul, b3.orthonormal.1 j, mul_one, Real.norm_eq_abs]
        have h := hx j
        exact abs_le.2 ⟨by linarith [h.1], h.2⟩
    _ = 3 * L / 2 := by simp; ring

/-- `|e^{x·ζ}| = e^{τ ⟨e₁, x⟩} ≤ e^{|τ| ‖x‖}`. -/
theorem norm_habCGOExp_le (τ : ℝ) (F : HabFrame) (x : R3) :
    ‖habCGOExp τ F x‖ ≤ Real.exp (|τ| * ‖x‖) := by
  rw [habCGOExp, Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have hre : (∑ j, habZeta τ F j * (x j : ℂ)).re = τ * inner ℝ F.e1 x := by
    rw [Complex.re_sum, real_inner_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [habZeta, Complex.mul_re]
    ring
  rw [hre]
  calc τ * inner ℝ F.e1 x ≤ |τ * inner ℝ F.e1 x| := le_abs_self _
    _ = |τ| * |inner ℝ F.e1 x| := abs_mul _ _
    _ ≤ |τ| * ‖x‖ := by
        gcongr
        exact (abs_real_inner_le_norm _ _).trans (by rw [F.norm_e1, one_mul])

/-- `|ζ_m| ≤ 2|τ|`. -/
theorem norm_habZeta_le (τ : ℝ) (F : HabFrame) (m : Fin 3) : ‖habZeta τ F m‖ ≤ 2 * |τ| := by
  have h1 : |F.e1 m| ≤ 1 := by
    have := PiLp.norm_apply_le F.e1 m; rwa [F.norm_e1, Real.norm_eq_abs] at this
  have h2 : |F.e2 m| ≤ 1 := by
    have := PiLp.norm_apply_le F.e2 m; rwa [F.norm_e2, Real.norm_eq_abs] at this
  rw [habZeta]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_mul]
  nlinarith [abs_nonneg τ]

theorem norm_R3_le_sum (y : R3) : ‖y‖ ≤ ∑ m, |y m| := by
  have hsq : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
  have h0 : 0 ≤ ∑ m, |y m| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) h0 (by norm_num : (2 : ℕ) ≠ 0)).1 ?_
  rw [hsq, Fin.sum_univ_three]
  nlinarith [abs_nonneg (y 0), abs_nonneg (y 1), abs_nonneg (y 2), sq_abs (y 0), sq_abs (y 1),
    sq_abs (y 2), mul_nonneg (abs_nonneg (y 0)) (abs_nonneg (y 1)),
    mul_nonneg (abs_nonneg (y 0)) (abs_nonneg (y 2)), mul_nonneg (abs_nonneg (y 1)) (abs_nonneg (y 2))]

/-! ## Section 3: the `H¹(Q)` norm of `ℓ(e^{x·ζ} u)` -/

section Exp

variable {τ : ℝ} {F : HabFrame} (ℓ : ℂ →L[ℝ] ℝ)

theorem memLp_box_of_cl2Loc {L : ℝ} {u : R3 → ℂ} (hu : CL2Loc u) : MemLp u 2 (μBox3 L) := by
  obtain ⟨χ, hχ, hχc, hχK⟩ := exists_cutoff (isCompact_closedBox3 L)
  have h := hu (fun x => (χ x : ℂ)) (Complex.continuous_ofReal.comp hχ)
    (hχc.comp_left Complex.ofReal_zero)
  refine (h.restrict (boxSetND b3 L)).ae_eq ?_
  rw [EventuallyEq, ae_restrict_iff' (measurableSet_boxSetND b3 L)]
  exact Eventually.of_forall fun x hx => by
    simp [hχK x (boxSetND_subset_closedBox3 L hx)]

/-- Pointwise: `‖jet(ℓ(e u))(x)‖ ≤ ‖ℓ‖ |e^{x·ζ}| ((1 + Σ|ζ_m|)|u| + Σ|∂_m u|)`. -/
theorem norm_jet_exp_le {u : R3 → ℂ} {du : Fin 3 → R3 → ℂ} (x : R3) :
    ‖jetW (fun y => ℓ (habCGOExp τ F y * u y)) (partGrad ℓ (expGrad τ F u du)) x‖ ≤
      ‖ℓ‖ * Real.exp (|τ| * ‖x‖) * ((1 + 6 * |τ|) * ‖u x‖ + ∑ m, ‖du m x‖) := by
  have hE := norm_habCGOExp_le τ F x
  have hℓ : ∀ z : ℂ, |ℓ z| ≤ ‖ℓ‖ * ‖z‖ := fun z => by
    rw [← Real.norm_eq_abs]; exact ℓ.le_opNorm z
  have hEn : 0 ≤ ‖habCGOExp τ F x‖ := norm_nonneg _
  have hℓn : 0 ≤ ‖ℓ‖ := norm_nonneg _
  have hux : 0 ≤ ‖u x‖ := norm_nonneg _
  refine (norm_jetW_le _ _ x).trans ?_
  have h0 : |ℓ (habCGOExp τ F x * u x)| ≤ ‖ℓ‖ * Real.exp (|τ| * ‖x‖) * ‖u x‖ := by
    refine (hℓ _).trans ?_
    rw [norm_mul, ← mul_assoc]
    gcongr
  have hm : ∀ m, |ℓ (expGrad τ F u du m x)| ≤
      ‖ℓ‖ * Real.exp (|τ| * ‖x‖) * (‖du m x‖ + 2 * |τ| * ‖u x‖) := fun m => by
    refine (hℓ _).trans ?_
    rw [expGrad, norm_mul, ← mul_assoc]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    gcongr
    exact norm_habZeta_le τ F m
  have hg : ‖partGrad ℓ (expGrad τ F u du) x‖ ≤
      ∑ m, ‖ℓ‖ * Real.exp (|τ| * ‖x‖) * (‖du m x‖ + 2 * |τ| * ‖u x‖) :=
    (norm_R3_le_sum _).trans (Finset.sum_le_sum fun m _ => by rw [partGrad_apply]; exact hm m)
  have hsum : ∑ m, ‖ℓ‖ * Real.exp (|τ| * ‖x‖) * (‖du m x‖ + 2 * |τ| * ‖u x‖) =
      ‖ℓ‖ * Real.exp (|τ| * ‖x‖) * (6 * |τ| * ‖u x‖ + ∑ m, ‖du m x‖) := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]; ring
  rw [hsum] at hg
  calc |ℓ (habCGOExp τ F x * u x)| + ‖partGrad ℓ (expGrad τ F u du) x‖
      ≤ ‖ℓ‖ * Real.exp (|τ| * ‖x‖) * ‖u x‖ +
        ‖ℓ‖ * Real.exp (|τ| * ‖x‖) * (6 * |τ| * ‖u x‖ + ∑ m, ‖du m x‖) := add_le_add h0 hg
    _ = _ := by ring

/-- **(b)** For `‖x‖ ≤ ρ` on `Q_L`:
`‖ℓ(e^{x·ζ} u)‖_{H¹(Q)} ≤ ‖ℓ‖ e^{|τ|ρ} ((1 + 6|τ|) ‖u‖_{L²(Q)} + Σ_m ‖∂_m u‖_{L²(Q)})`. -/
theorem norm_expPartH1_le {L : ℝ} (hL : 0 < L) {u : R3 → ℂ} {du : Fin 3 → R3 → ℂ}
    (hu : CL2Loc u) (hdu : ∀ m, CL2Loc (du m)) (hw : CWeakGrad u du) {ρ : ℝ}
    (hρ : ∀ x ∈ boxSetND b3 L, ‖x‖ ≤ ρ) :
    ‖expPartH1 (τ := τ) (F := F) ℓ hL hu hdu hw‖ ≤
      ‖ℓ‖ * Real.exp (|τ| * ρ) * ((1 + 6 * |τ|) * (eLpNorm u 2 (μBox3 L)).toReal +
        ∑ m, (eLpNorm (du m) 2 (μBox3 L)).toReal) := by
  set K := ‖ℓ‖ * Real.exp (|τ| * ρ)
  have hK : 0 ≤ K := by positivity
  have hA : 0 ≤ 1 + 6 * |τ| := by positivity
  have mu := memLp_box_of_cl2Loc (L := L) hu
  have mdu := fun m => memLp_box_of_cl2Loc (L := L) (hdu m)
  -- the majorant
  set G : R3 → ℝ := fun x => K * ((1 + 6 * |τ|) * ‖u x‖ + ∑ m, ‖du m x‖) with hGdef
  have hpt : ∀ᵐ x ∂(μBox3 L), ‖jetW (fun y => ℓ (habCGOExp τ F y * u y))
      (partGrad ℓ (expGrad τ F u du)) x‖ ≤ G x := by
    rw [ae_restrict_iff' (measurableSet_boxSetND b3 L)]
    refine Eventually.of_forall fun x hx => (norm_jet_exp_le ℓ x).trans ?_
    have hn : 0 ≤ (1 + 6 * |τ|) * ‖u x‖ + ∑ m, ‖du m x‖ :=
      add_nonneg (mul_nonneg hA (norm_nonneg _)) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    simp only [hGdef, K]
    gcongr
    exact hρ x hx
  have hmem := memLp_jetW (L := L) (memL2Loc_part ℓ (cl2Loc_exp (τ := τ) (F := F) hu))
    (memL2LocV_part ℓ (cl2Loc_expGrad (τ := τ) (F := F) hu hdu))
    (ℓ.continuous.comp_aestronglyMeasurable
      (cl2Loc_exp (τ := τ) (F := F) hu).locInt.aestronglyMeasurable)
    (aestronglyMeasurable_partGrad ℓ fun m =>
      (cl2Loc_expGrad (τ := τ) (F := F) hu hdu m).locInt.aestronglyMeasurable)
  have hnorm : ‖expPartH1 (τ := τ) (F := F) ℓ hL hu hdu hw‖ =
      (eLpNorm (jetW (fun y => ℓ (habCGOExp τ F y * u y)) (partGrad ℓ (expGrad τ F u du))) 2
        (μBox3 L)).toReal := by
    rw [← Submodule.norm_coe]
    exact Lp.norm_toLp _ hmem
  -- `eLpNorm G` in terms of the pieces
  have hGle : eLpNorm G 2 (μBox3 L) ≤ ENNReal.ofReal K *
      (ENNReal.ofReal (1 + 6 * |τ|) * eLpNorm u 2 (μBox3 L) + ∑ m, eLpNorm (du m) 2 (μBox3 L)) := by
    have e1 : G = K • ((1 + 6 * |τ|) • (fun x => ‖u x‖) + ∑ m, fun x => ‖du m x‖) := by
      funext x; simp [hGdef, Finset.sum_apply]
    rw [e1, eLpNorm_const_smul, Real.eNorm_eq_ofReal hK]
    gcongr
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hA, eLpNorm_norm _ mu.aestronglyMeasurable]
    gcongr
    refine (eLpNorm_sum_le (by norm_num)).trans_eq ?_
    exact Finset.sum_congr rfl fun m _ => eLpNorm_norm _ (mdu m).aestronglyMeasurable
  have hfin : ENNReal.ofReal K *
      (ENNReal.ofReal (1 + 6 * |τ|) * eLpNorm u 2 (μBox3 L) + ∑ m, eLpNorm (du m) 2 (μBox3 L)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top mu.eLpNorm_lt_top.ne,
        (ENNReal.sum_lt_top.2 fun m _ => (mdu m).eLpNorm_lt_top).ne⟩)
  rw [hnorm]
  calc (eLpNorm (jetW (fun y => ℓ (habCGOExp τ F y * u y)) (partGrad ℓ (expGrad τ F u du))) 2
        (μBox3 L)).toReal
      ≤ (ENNReal.ofReal K * (ENNReal.ofReal (1 + 6 * |τ|) * eLpNorm u 2 (μBox3 L) +
          ∑ m, eLpNorm (du m) 2 (μBox3 L))).toReal :=
        ENNReal.toReal_mono hfin ((eLpNorm_mono_ae_real hmem.aestronglyMeasurable hpt).trans hGle)
    _ = K * ((1 + 6 * |τ|) * (eLpNorm u 2 (μBox3 L)).toReal +
          ∑ m, (eLpNorm (du m) 2 (μBox3 L)).toReal) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_add
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top mu.eLpNorm_lt_top.ne)
          (ENNReal.sum_lt_top.2 fun m _ => (mdu m).eLpNorm_lt_top).ne,
          ENNReal.toReal_mul, ENNReal.toReal_sum fun m _ => (mdu m).eLpNorm_lt_top.ne,
          ENNReal.toReal_ofReal hK, ENNReal.toReal_ofReal hA]

end Exp

/-! ## Section 4: the size of the realised cut CGO solution -/

section Real

variable {τ : ℝ} (hτ : τ ≠ 0) {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ}
  {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}

/-- **Headline (SB4 slice 3a).** With `u = φ_g - Φ(𝒜 z)` the realised CGO remainder and
`‖x‖ ≤ ρ` on `Q_L`, `A(z, g) ≤ 8 M e^{|τ|ρ} ((1 + 6|τ|) ‖u‖_{L²(Q)} + Σ_m ‖∂_m u‖_{L²(Q)})`. -/
theorem cgoCutNorm_le (hR : HabRealise6 τ F Φ DΦ) {e3 : R3} (he3 : ‖e3‖ = 1) {L : ℝ}
    (hL : 0 < L) {χ : R3 → ℝ} {M : ℝ} (hc : IsCut χ M) (z : L2) (g : Weights) {ρ : ℝ}
    (hρ : ∀ x ∈ boxSetND b3 L, ‖x‖ ≤ ρ) :
    cgoCutNorm hτ hR he3 hL hc z g ≤ 8 * M * Real.exp (|τ| * ρ) *
      ((1 + 6 * |τ|) * (eLpNorm (fun y => planeFun (circleFreq τ F e3) circleMeasure g y -
          Φ (opA hτ F z) y) 2 (μBox3 L)).toReal +
        ∑ m, (eLpNorm (fun y => fderiv ℝ (planeFun (circleFreq τ F e3) circleMeasure g) y (unitE m) -
          DΦ (unitE m) (opA hτ F z) y) 2 (μBox3 L)).toReal) := by
  have hp := fixed_pieces hτ hR he3 z g
  have hr := norm_expPartH1_le (τ := τ) (F := F) Complex.reCLM hL hp.1 hp.2.1 hp.2.2 hρ
  have hi := norm_expPartH1_le (τ := τ) (F := F) Complex.imCLM hL hp.1 hp.2.1 hp.2.2 hρ
  rw [Complex.reCLM_norm, one_mul] at hr
  rw [Complex.imCLM_norm, one_mul] at hi
  have cr := norm_cutH1_le hc (expPartH1 (τ := τ) (F := F) Complex.reCLM hL hp.1 hp.2.1 hp.2.2)
  have ci := norm_cutH1_le hc (expPartH1 (τ := τ) (F := F) Complex.imCLM hL hp.1 hp.2.1 hp.2.2)
  have hM : 0 ≤ 4 * M := by linarith [hc.nonneg]
  unfold cgoCutNorm
  nlinarith [mul_le_mul_of_nonneg_left hr hM, mul_le_mul_of_nonneg_left hi hM]

end Real

end MathlibExt.Analysis.Scattering.W12StabSizes3D
