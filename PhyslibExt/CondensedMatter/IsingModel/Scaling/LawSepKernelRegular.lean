/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepBlockResum
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SepAnalytic
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Regularity of the Outer Kernel

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:odd`: "the translated outer tests are smooth"; the offsets of the outer tests
only translate them, so after the change of variables `y ↦ y - τ(A)` every offset derivative
falls on the separated density, which is real analytic (`SepAnalytic.analyticOnNhd_S`).

This discharges `OuterKernelRegular` (`LawSepBlockResum`), the analytic input of the resummed
block terms `hasSum_triForm_block`, for any middle group `k₂`:

* `exists_bump_sepBox`, `contDiff_mul_of_tsupport`: a smooth compactly supported cut of a density
  that is `C⁸` on the separated configurations, equal to it on `sepBox`;
* `kerConv`, `contDiff_kerConv`: the translated kernel is a convolution with a parameter, jointly
  `C^n` in the middle configuration and the shift (`contDiffOn_convolution_right_with_param`);
* `outerKernelRegular_of_translate`: **the outer kernel is regular** when the outer tests are
  translates `G A i y = G0 i (y + τ A)` of continuous profiles by `C⁸` shifts, the cutoff `χ` is
  `C⁸` and supported in `[-c, c]²` with `c < 2`, the density is `C⁸` on `sepSet`, and the
  configurations on which the tests live are in `sepBox δ R`; no smoothness of the tests is used;
* `mem_sepBox_of_block`, `outerKernelRegular_of_block`: the last condition from the hypotheses of
  `hasSum_triForm_block` themselves;
* `IsSepDensity.eqOn`, `contDiffOn_of_isSepDensity`: every separated density of the critical
  3D Ising limit is `C^n` on `sepSet` (uniqueness of the density, then `analyticOnNhd_S`).

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

-- `MomentScales 3` is a parameter (which scales); a global instance would fix one choice
set_option linter.concreteInstances false

namespace StatMech.Ising.Scaling.Law.SepBlock

open MeasureTheory Filter Topology Complex Set Metric
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.SepDensity StatMech.Ising.Scaling.RealAxisPairing
open StatMech.Ising.Scaling.TorusFourierDecay StatMech.Ising.Scaling.TorusInversion
open scoped ENNReal Real

variable {d : ℕ}

/-! ## A smooth cut of the density -/

/-- A smooth compactly supported function, `1` on `sepBox d k δ R`, supported in `sepSet d k`. -/
theorem exists_bump_sepBox (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∃ ψ : (Fin k → Fin d → ℝ) → ℝ, ContDiff ℝ 8 ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ sepSet d k ∧ ∀ x ∈ sepBox d k δ R, ψ x = 1 := by
  have hK := isCompact_sepBox (d := d) k δ R
  obtain ⟨ε, hε, hsub⟩ := hK.exists_cthickening_subset_open sepSet_isOpen
    (sepBox_subset_sepSet hδ R)
  obtain ⟨ψ, hψ, -, hsupp, h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := 8)
    (isOpen_thickening (δ := ε) (E := sepBox d k δ R)) (isClosed_sepBox k δ R)
    (self_subset_thickening hε _)
  have hts : tsupport ψ ⊆ cthickening ε (sepBox d k δ R) := by
    rw [tsupport, hsupp]; exact closure_thickening_subset_cthickening ε _
  exact ⟨ψ, hψ, hK.cthickening.of_isClosed_subset (isClosed_tsupport ψ) hts, hts.trans hsub,
    fun x hx => (h1 x).1 hx⟩

/-- A density that is `C^n` on the separated configurations, cut by a smooth function supported
there, is `C^n` everywhere. -/
theorem contDiff_mul_of_tsupport {k : ℕ} {n : WithTop ℕ∞} {S ψ : (Fin k → Fin d → ℝ) → ℝ}
    (hS : ContDiffOn ℝ n S (sepSet d k)) (hψ : ContDiff ℝ n ψ) (hsub : tsupport ψ ⊆ sepSet d k) :
    ContDiff ℝ n fun x => ψ x * S x := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ sepSet d k
  · exact hψ.contDiffAt.mul (hS.contDiffAt (sepSet_isOpen.mem_nhds hx))
  · have h0 : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hsub h)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h0] with y hy
    simp only [Pi.zero_apply] at hy
    simp [hy]

/-! ## Configurations -/

/-- The configuration `X.1 ++ z ++ X.2` of the outer points `X` around the middle group `z`. -/
def cfg {k₁ k₂ k₃ : ℕ} (z : Fin k₂ → Fin d → ℝ)
    (X : (Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ)) : Fin (k₁ + (k₂ + k₃)) → Fin d → ℝ :=
  Fin.append X.1 (Fin.append z X.2)

/-- The outer points of a configuration. -/
def outerPart {k₁ k₂ k₃ : ℕ} (y : Fin (k₁ + (k₂ + k₃)) → Fin d → ℝ) :
    (Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ) :=
  (fun i => y (Fin.castAdd _ i), fun i => y (Fin.natAdd k₁ (Fin.natAdd k₂ i)))

/-- The middle points of a configuration. -/
def midPart {k₁ k₂ k₃ : ℕ} (y : Fin (k₁ + (k₂ + k₃)) → Fin d → ℝ) : Fin k₂ → Fin d → ℝ :=
  fun i => y (Fin.natAdd k₁ (Fin.castAdd k₃ i))

theorem outerPart_cfg {k₁ k₂ k₃ : ℕ} (z : Fin k₂ → Fin d → ℝ)
    (X : (Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ)) : outerPart (k₂ := k₂) (cfg z X) = X := by
  simp [outerPart, cfg]

theorem midPart_cfg {k₁ k₂ k₃ : ℕ} (z : Fin k₂ → Fin d → ℝ)
    (X : (Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ)) :
    midPart (k₁ := k₁) (k₃ := k₃) (cfg z X) = z := by
  unfold midPart cfg; funext i; simp

theorem continuous_outerPart {k₁ k₂ k₃ : ℕ} :
    Continuous (outerPart (d := d) (k₁ := k₁) (k₂ := k₂) (k₃ := k₃)) :=
  (continuous_pi fun _ => continuous_apply _).prodMk (continuous_pi fun _ => continuous_apply _)

theorem continuous_midPart {k₁ k₂ k₃ : ℕ} :
    Continuous (midPart (d := d) (k₁ := k₁) (k₂ := k₂) (k₃ := k₃)) :=
  continuous_pi fun _ => continuous_apply _

theorem contDiff_cfg {k₁ k₂ k₃ : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n fun p : (Fin k₂ → Fin d → ℝ) × ((Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ)) =>
      cfg p.1 p.2 := by
  refine contDiff_pi.2 fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => Fin.addCases (fun j => ?_) (fun j => ?_) j) i
  · simp only [cfg, Fin.append_left]
    exact (contDiff_apply ℝ (fun _ => Fin d → ℝ) j).comp (contDiff_fst.comp contDiff_snd)
  · simp only [cfg, Fin.append_right, Fin.append_left]
    exact (contDiff_apply ℝ (fun _ => Fin d → ℝ) j).comp contDiff_fst
  · simp only [cfg, Fin.append_right]
    exact (contDiff_apply ℝ (fun _ => Fin d → ℝ) j).comp (contDiff_snd.comp contDiff_snd)

/-! ## The translated kernel as a convolution with a parameter -/

/-- The translated kernel: `kerConv Φ0 Sψ z v = ∫ X, Φ0 X * Sψ (cfg z (X - v))`, written as the
convolution of the outer profile `Φ0` with `w ↦ Sψ (cfg z (-w))`. -/
noncomputable def kerConv {k₁ k₂ k₃ : ℕ} (Φ0 : (Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ) → ℝ)
    (Sψ : (Fin (k₁ + (k₂ + k₃)) → Fin d → ℝ) → ℝ) (z : Fin k₂ → Fin d → ℝ)
    (v : (Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ)) : ℝ :=
  convolution Φ0 (fun w => Sψ (cfg z (-w))) (ContinuousLinearMap.lsmul ℝ ℝ) volume v

theorem kerConv_eq {k₁ k₂ k₃ : ℕ} (Φ0 : (Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ) → ℝ)
    (Sψ : (Fin (k₁ + (k₂ + k₃)) → Fin d → ℝ) → ℝ) (z : Fin k₂ → Fin d → ℝ)
    (v : (Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ)) :
    kerConv Φ0 Sψ z v = ∫ X, Φ0 X * Sψ (cfg z (X - v)) := by
  rw [kerConv, convolution_def]
  congr 1; funext t
  simp [neg_sub]

/-- **The translated kernel is jointly smooth** in the middle configuration and the shift. -/
theorem contDiff_kerConv {k₁ k₂ k₃ : ℕ} {n : ℕ∞}
    {Φ0 : (Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ) → ℝ} (hΦ : Continuous Φ0)
    {Sψ : (Fin (k₁ + (k₂ + k₃)) → Fin d → ℝ) → ℝ} (hS : ContDiff ℝ n Sψ)
    (hSc : HasCompactSupport Sψ) :
    ContDiff ℝ n fun q : (Fin k₂ → Fin d → ℝ) × ((Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ)) =>
      kerConv Φ0 Sψ q.1 q.2 := by
  have : IsFiniteMeasureOnCompacts
      (volume : Measure ((Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ))) := by
    change IsFiniteMeasureOnCompacts ((volume : Measure (Fin k₁ → Fin d → ℝ)).prod
      (volume : Measure (Fin k₃ → Fin d → ℝ)))
    infer_instance
  set k := (fun y => -outerPart (k₂ := k₂) y) '' tsupport Sψ
  have hk : IsCompact k := hSc.image continuous_outerPart.neg
  have hgs : ∀ (p : Fin k₂ → Fin d → ℝ) (w : (Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ)),
      p ∈ univ → w ∉ k → Sψ (cfg p (-w)) = 0 := by
    intro p w _ hw
    by_contra h
    exact hw ⟨cfg p (-w), subset_tsupport _ h, by simp [outerPart_cfg]⟩
  have hg : ContDiff ℝ n fun q : (Fin k₂ → Fin d → ℝ) ×
      ((Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ)) => Sψ (cfg q.1 (-q.2)) :=
    hS.comp (contDiff_cfg.comp (contDiff_fst.prodMk contDiff_snd.neg))
  have h := contDiffOn_convolution_right_with_param (μ := volume) (f := Φ0)
    (ContinuousLinearMap.lsmul ℝ ℝ) (g := fun z w => Sψ (cfg z (-w))) isOpen_univ hk hgs
    hΦ.locallyIntegrable hg.contDiffOn
  rw [univ_prod_univ, contDiffOn_univ] at h
  exact h

/-- Where the translated kernel is nonzero, the middle configuration is the middle of a point of
`tsupport Sψ`. -/
theorem mem_of_kerConv_ne {k₁ k₂ k₃ : ℕ} {Φ0 : (Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ) → ℝ}
    {Sψ : (Fin (k₁ + (k₂ + k₃)) → Fin d → ℝ) → ℝ} {z : Fin k₂ → Fin d → ℝ}
    {v : (Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ)} (h : kerConv Φ0 Sψ z v ≠ 0) :
    z ∈ midPart (k₁ := k₁) (k₃ := k₃) '' tsupport Sψ := by
  rw [kerConv_eq] at h
  by_contra hz
  apply h
  have : ∀ X, Φ0 X * Sψ (cfg z (X - v)) = 0 := by
    intro X
    by_contra hX
    exact hz ⟨cfg z (X - v), subset_tsupport _ (right_ne_zero_of_mul hX), midPart_cfg _ _⟩
  simp [this]

/-! ## The shift of the torus coordinates -/

/-- The shift of the outer points at the torus point `x = (A', A'')`: every left point moves by
`τm A'`, every right point by `τp A''`. -/
noncomputable def quadShift {k₁ k₃ : ℕ} (τm τp : ℝ × ℝ → Fin d → ℝ) (x : Fin 4 → ℝ) :
    (Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ) :=
  (fun _ => τm (x 0, x 1), fun _ => τp (x 2, x 3))

theorem contDiff_pair (n : WithTop ℕ∞) (a b : Fin 4) :
    ContDiff ℝ n fun x : Fin 4 → ℝ => (x a, x b) :=
  (contDiff_apply ℝ (fun _ => ℝ) a).prodMk (contDiff_apply ℝ (fun _ => ℝ) b)

theorem contDiff_quadShift {k₁ k₃ : ℕ} {n : WithTop ℕ∞} {τm τp : ℝ × ℝ → Fin d → ℝ}
    (hτm : ContDiff ℝ n τm) (hτp : ContDiff ℝ n τp) :
    ContDiff ℝ n (quadShift (k₁ := k₁) (k₃ := k₃) τm τp) :=
  (contDiff_pi.2 fun _ => hτm.comp (contDiff_pair n 0 1)).prodMk
    (contDiff_pi.2 fun _ => hτp.comp (contDiff_pair n 2 3))

/-! ## Uniform torus decay from a jointly smooth compactly supported function -/

/-- **Uniform product-weight decay of torus coefficients**: if `G : P × ℝ⁴ → ℂ` is jointly `C⁸`,
has compact support, and vanishes unless its torus coordinate lies in `torusBox 4`, then every slice
`x ↦ G (p, x)` is continuous and its torus coefficients are `≤ C · quadWeight n`, with one `C` for
all parameters `p`. (Usable for any parameter space: one block's middle configuration here, or two
blocks' configurations and a tangential offset.) -/
theorem torusCoeff_bound_of_joint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Gc : P × (Fin 4 → ℝ) → ℂ} (hGcd : ContDiff ℝ 8 Gc) (hGcs : HasCompactSupport Gc)
    (hbox : ∀ p, Gc p ≠ 0 → p.2 ∈ torusBox 4) :
    ∃ C : ℝ, ∀ z, Continuous (fun x => Gc (z, x)) ∧
      ∀ n, ‖torusCoeff (fun x => Gc (z, x)) n‖ ≤ C * quadWeight n := by
  obtain ⟨M₀, hM₀⟩ := hGcd.continuous.bounded_above_of_compact_support hGcs
  obtain ⟨M, hM⟩ := (hGcd.continuous_iteratedFDeriv (m := 4 * 2) (by norm_num)
    ).bounded_above_of_compact_support (hGcs.iteratedFDeriv (4 * 2))
  refine ⟨max 1 (2 * (4 + 1) / π) ^ (4 * 2) * max M₀ M, fun z => ?_⟩
  set L : (Fin 4 → ℝ) →L[ℝ] P × (Fin 4 → ℝ) := ContinuousLinearMap.inr ℝ _ _ with hL
  have hfun : (fun x => Gc (z, x)) = (fun q => Gc ((z, 0) + q)) ∘ L := by
    funext x; simp [hL]
  have hGz : ContDiff ℝ 8 fun q => Gc ((z, 0) + q) := hGcd.comp (contDiff_const.add contDiff_id)
  have hGz' : ContDiff ℝ ((4 * 2 : ℕ) : WithTop ℕ∞) fun x => Gc (z, x) := by
    rw [hfun]; exact (hGz.comp L.contDiff).of_le (by norm_num)
  refine ⟨hGcd.continuous.comp (continuous_const.prodMk continuous_id), fun n => ?_⟩
  have hLn : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    simp [hL]
  have hdz : ∀ x, ‖iteratedFDeriv ℝ (4 * 2) (fun x => Gc (z, x)) x‖ ≤ M := by
    intro x
    rw [hfun, L.iteratedFDeriv_comp_right hGz x (by norm_num), iteratedFDeriv_comp_add_left]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hp : ∏ _i : Fin (4 * 2), ‖L‖ ≤ 1 := by
      rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) hLn
    calc ‖iteratedFDeriv ℝ (4 * 2) Gc ((z, 0) + L x)‖ * ∏ _i : Fin (4 * 2), ‖L‖
        ≤ ‖iteratedFDeriv ℝ (4 * 2) Gc ((z, 0) + L x)‖ * 1 :=
          mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ ≤ M := by rw [mul_one]; exact hM _
  have hsz : Function.support (fun x => Gc (z, x)) ⊆ torusBox 4 := fun x hx => hbox (z, x) hx
  have hb := norm_torusCoeff_le_prod 2 hGz' hsz (fun x => hM₀ _) hdz n
  rw [quadWeight, ← div_eq_mul_inv]
  simpa using hb

/-! ## Regularity of the outer kernel -/

/-- **The outer kernel is regular** (`OuterKernelRegular`, the analytic input of
`hasSum_triForm_block`), for any middle group `k₂`: the outer tests are translates
`Gm A i y = G0m i (y + τm A)`, `Gp A i y = G0p i (y + τp A)` of continuous profiles by `C⁸`
shifts, the cutoff `χ` is `C⁸` and supported in `[-c, c]²` (`c < 2`), the density is `C⁸` on the
separated configurations, and at offsets in the support of `χ` and middle configurations with
`μ z ≠ 0`, every configuration on which the outer tests are nonzero lies in `sepBox δ R`.
After the change of variables `y ↦ y - τ(A)` the offsets only enter the density, so no smoothness
of the tests is needed. -/
theorem outerKernelRegular_of_translate {k₁ k₂ k₃ : ℕ} {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ 8 χ)
    {c : ℝ} (hc : c < 2) (hχs : ∀ A, χ A ≠ 0 → A ∈ Icc (-c) c ×ˢ Icc (-c) c)
    {S : (Fin (k₁ + (k₂ + k₃)) → Fin d → ℝ) → ℝ} (hS : ContDiffOn ℝ 8 S (sepSet d _))
    {δ R : ℝ} (hδ : 0 < δ)
    {G0m : Fin k₁ → (Fin d → ℝ) → ℝ} {G0p : Fin k₃ → (Fin d → ℝ) → ℝ}
    (hG0m : ∀ i, Continuous (G0m i)) (hG0p : ∀ i, Continuous (G0p i))
    {τm τp : ℝ × ℝ → Fin d → ℝ} (hτm : ContDiff ℝ 8 τm) (hτp : ContDiff ℝ 8 τp)
    {Gm : ℝ × ℝ → Fin k₁ → (Fin d → ℝ) → ℝ} {Gp : ℝ × ℝ → Fin k₃ → (Fin d → ℝ) → ℝ}
    (hGm : ∀ A i y, Gm A i y = G0m i (y + τm A)) (hGp : ∀ A i y, Gp A i y = G0p i (y + τp A))
    {μ : (Fin k₂ → Fin d → ℝ) → ℂ}
    (hsep : ∀ A' A'', χ A' ≠ 0 → χ A'' ≠ 0 → ∀ z, μ z ≠ 0 → ∀ x y,
      (∀ i, Gm A' i (x i) ≠ 0) → (∀ i, Gp A'' i (y i) ≠ 0) →
        Fin.append x (Fin.append z y) ∈ sepBox d _ δ R) :
    OuterKernelRegular χ (outerKernel S δ R Gm Gp) μ := by
  classical
  have : (volume : Measure ((Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ))).IsAddRightInvariant :=
    Measure.prod.instIsAddRightInvariant
  -- the smooth cut of the density
  obtain ⟨ψ, hψ, hψc, hψs, hψ1⟩ := exists_bump_sepBox (d := d) (k₁ + (k₂ + k₃)) hδ R
  set Sψ : (Fin (k₁ + (k₂ + k₃)) → Fin d → ℝ) → ℝ := fun x => ψ x * S x with hSψ
  have hSψd : ContDiff ℝ 8 Sψ := contDiff_mul_of_tsupport hS hψ hψs
  have hSψc : HasCompactSupport Sψ := hψc.mul_right
  -- the outer profile
  set Φ0 : (Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ) → ℝ :=
    fun X => (∏ i, G0m i (X.1 i)) * ∏ i, G0p i (X.2 i) with hΦ0
  have hΦc : Continuous Φ0 :=
    (continuous_finsetProd _ fun i _ =>
        (hG0m i).comp ((continuous_apply i).comp continuous_fst)).mul
      (continuous_finsetProd _ fun i _ =>
        (hG0p i).comp ((continuous_apply i).comp continuous_snd))
  set T : (Fin 4 → ℝ) → (Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ) := quadShift τm τp with hT
  -- the joint function of the middle configuration and the torus point
  set Gc : (Fin k₂ → Fin d → ℝ) × (Fin 4 → ℝ) → ℂ := fun p =>
    (χ (p.2 0, p.2 1) : ℂ) * ((χ (p.2 2, p.2 3) : ℂ) * (kerConv Φ0 Sψ p.1 (T p.2) : ℂ)) with hGc
  have hsnd : ContDiff ℝ 8 (Prod.snd : (Fin k₂ → Fin d → ℝ) × (Fin 4 → ℝ) → Fin 4 → ℝ) :=
    contDiff_snd
  have hfst : ContDiff ℝ 8 (Prod.fst : (Fin k₂ → Fin d → ℝ) × (Fin 4 → ℝ) → Fin k₂ → Fin d → ℝ) :=
    contDiff_fst
  have hGcd : ContDiff ℝ 8 Gc := by
    have h1 : ContDiff ℝ 8 fun p : (Fin k₂ → Fin d → ℝ) × (Fin 4 → ℝ) =>
        ((χ (p.2 0, p.2 1) : ℝ) : ℂ) := by
      have := ofRealCLM.contDiff.comp (hχ.comp ((contDiff_pair 8 0 1).comp hsnd))
      simpa [Function.comp_def] using this
    have h2 : ContDiff ℝ 8 fun p : (Fin k₂ → Fin d → ℝ) × (Fin 4 → ℝ) =>
        ((χ (p.2 2, p.2 3) : ℝ) : ℂ) := by
      have := ofRealCLM.contDiff.comp (hχ.comp ((contDiff_pair 8 2 3).comp hsnd))
      simpa [Function.comp_def] using this
    have hK : ContDiff ℝ 8 fun q : (Fin k₂ → Fin d → ℝ) ×
        ((Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ)) => kerConv Φ0 Sψ q.1 q.2 :=
      contDiff_kerConv (n := 8) hΦc hSψd hSψc
    have h3 : ContDiff ℝ 8 fun p : (Fin k₂ → Fin d → ℝ) × (Fin 4 → ℝ) =>
        ((kerConv Φ0 Sψ p.1 (T p.2) : ℝ) : ℂ) := by
      have := ofRealCLM.contDiff.comp
        (hK.comp (hfst.prodMk ((contDiff_quadShift hτm hτp).comp hsnd)))
      simpa [Function.comp_def] using this
    exact h1.mul (h2.mul h3)
  -- the joint function has compact support
  have hbox : ∀ x : Fin 4 → ℝ, χ (x 0, x 1) ≠ 0 → χ (x 2, x 3) ≠ 0 → x ∈ cBox 4 c := by
    intro x h1 h2
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hχs _ h1
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hχs _ h2
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp_all
  have hGcs : HasCompactSupport Gc := by
    refine HasCompactSupport.intro
      (((hSψc.image (continuous_midPart (k₁ := k₁) (k₃ := k₃))).prod
        (isCompact_Icc : IsCompact (cBox 4 c)))) fun p hp => ?_
    by_contra h
    have h1 : χ (p.2 0, p.2 1) ≠ 0 := fun h0 => h (by simp [hGc, h0])
    have h2 : χ (p.2 2, p.2 3) ≠ 0 := fun h0 => h (by simp [hGc, h0])
    have h3 : kerConv Φ0 Sψ p.1 (T p.2) ≠ 0 := fun h0 => h (by simp [hGc, h0])
    exact hp ⟨mem_of_kerConv_ne h3, hbox _ h1 h2⟩
  -- on the middle configurations that matter, the cut-off kernel is the joint function
  have heq : ∀ z, μ z ≠ 0 → (ofQuad fun A' A'' => (χ A' : ℂ) * ((χ A'' : ℂ) *
      (outerKernel S δ R Gm Gp A' A'' z : ℂ))) = fun x => Gc (z, x) := by
    intro z hz
    funext x
    simp only [ofQuad, hGc]
    by_cases h1 : χ (x 0, x 1) = 0
    · simp [h1]
    by_cases h2 : χ (x 2, x 3) = 0
    · simp [h2]
    congr 3
    rw [kerConv_eq, outerKernel, sepKernel]
    have htr := integral_sub_right_eq_self (μ := volume)
      (fun y : (Fin k₁ → Fin d → ℝ) × (Fin k₃ → Fin d → ℝ) =>
        cutS S δ R (Fin.append y.1 (Fin.append z y.2)) *
          ((∏ i, Gm (x 0, x 1) i (y.1 i)) * ∏ i, Gp (x 2, x 3) i (y.2 i))) (T x)
    rw [← htr]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    have hm : ∀ i, Gm (x 0, x 1) i ((X - T x).1 i) = G0m i (X.1 i) := fun i => by
      rw [hGm]; simp [hT, quadShift]
    have hp : ∀ i, Gp (x 2, x 3) i ((X - T x).2 i) = G0p i (X.2 i) := fun i => by
      rw [hGp]; simp [hT, quadShift]
    simp only [hm, hp]
    by_cases hX : Φ0 X = 0
    · have : (∏ i, G0m i (X.1 i)) * ∏ i, G0p i (X.2 i) = 0 := hX
      rw [this, hX]; ring
    have hX' : (∏ i, G0m i (X.1 i)) * ∏ i, G0p i (X.2 i) ≠ 0 := hX
    have hxm : ∀ i, Gm (x 0, x 1) i ((X - T x).1 i) ≠ 0 := fun i => by
      rw [hm]; exact Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hX') i (Finset.mem_univ i)
    have hxp : ∀ i, Gp (x 2, x 3) i ((X - T x).2 i) ≠ 0 := fun i => by
      rw [hp]; exact Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hX') i (Finset.mem_univ i)
    have hmem := hsep _ _ h1 h2 z hz _ _ hxm hxp
    have e1 : cutS S δ R (Fin.append (X - T x).1 (Fin.append z (X - T x).2)) =
        S (cfg z (X - T x)) := by
      rw [cutS, indicator_of_mem hmem]; rfl
    have e2 : Sψ (cfg z (X - T x)) = S (cfg z (X - T x)) := by
      simp only [hSψ]; rw [hψ1 (cfg z (X - T x)) hmem, one_mul]
    rw [e1, e2]
    simp only [hΦ0]
    ring
  -- the uniform torus coefficient bound
  have hbox4 : ∀ p : (Fin k₂ → Fin d → ℝ) × (Fin 4 → ℝ), Gc p ≠ 0 → p.2 ∈ torusBox 4 := by
    intro p hp
    have h1 : χ (p.2 0, p.2 1) ≠ 0 := fun h0 => hp (by simp [hGc, h0])
    have h2 : χ (p.2 2, p.2 3) ≠ 0 := fun h0 => hp (by simp [hGc, h0])
    obtain ⟨hl, hu⟩ := hbox p.2 h1 h2
    exact ⟨fun i => le_trans (by linarith) (hl i), fun i => (hu i).trans (by linarith)⟩
  obtain ⟨C, hC⟩ := torusCoeff_bound_of_joint hGcd hGcs hbox4
  exact ⟨C, fun z hz => by rw [heq z hz]; exact hC z⟩

/-! ## The separation from the hypotheses of the resummation -/

/-- **The separation condition of `outerKernelRegular_of_translate`** follows from the separation,
cube and middle-test hypotheses of `hasSum_triForm_block`. -/
theorem mem_sepBox_of_block {k₁ k₂ k₃ : ℕ} {χ : ℝ × ℝ → ℝ}
    {Gm : ℝ × ℝ → Fin k₁ → (Fin d → ℝ) → ℝ} {Gp : ℝ × ℝ → Fin k₃ → (Fin d → ℝ) → ℝ}
    {Gre Gim : ℤ × ℤ → Fin k₂ → (Fin d → ℝ) → ℝ} {δ R : ℝ} (hR : 0 ≤ R)
    (hsre : ∀ n A' A'', χ A' ≠ 0 → χ A'' ≠ 0 → SepProdTest δ (offsetTests Gm (Gre n) Gp A' A''))
    (hsim : ∀ n A' A'', χ A' ≠ 0 → χ A'' ≠ 0 → SepProdTest δ (offsetTests Gm (Gim n) Gp A' A''))
    (hcm : ∀ A', χ A' ≠ 0 → ∀ i, SupportedIn R (Gm A' i))
    (hcp : ∀ A'', χ A'' ≠ 0 → ∀ i, SupportedIn R (Gp A'' i))
    (hcb : ∀ n i, SupportedIn R (Gre n i) ∧ SupportedIn R (Gim n i))
    {μ : (Fin k₂ → Fin d → ℝ) → ℂ} {α : (Fin k₂ → Fin d → ℝ) → ℝ × ℝ}
    (hμ : ∀ n z, ((∏ i, Gre n i (z i) : ℝ) : ℂ) + Complex.I * ((∏ i, Gim n i (z i) : ℝ) : ℂ) =
      μ z * offsetChar n (α z)) :
    ∀ A' A'', χ A' ≠ 0 → χ A'' ≠ 0 → ∀ z, μ z ≠ 0 → ∀ x y,
      (∀ i, Gm A' i (x i) ≠ 0) → (∀ i, Gp A'' i (y i) ≠ 0) →
        Fin.append x (Fin.append z y) ∈ sepBox d _ δ R := by
  intro A' A'' h1 h2 z hz x y hx hy
  have hm : ∏ i, Gm A' i (x i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hx i
  have hp : ∏ i, Gp A'' i (y i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hy i
  have hne : ((∏ i, Gre 0 i (z i) : ℝ) : ℂ) + Complex.I * ((∏ i, Gim 0 i (z i) : ℝ) : ℂ) ≠ 0 := by
    rw [hμ 0 z]
    refine mul_ne_zero hz ?_
    rw [← norm_ne_zero_iff, norm_offsetChar]; exact one_ne_zero
  by_cases hre : ∏ i, Gre 0 i (z i) = 0
  · have him : ∏ i, Gim 0 i (z i) ≠ 0 := by
      intro h; apply hne; simp [hre, h]
    refine mem_sepBox_of_prod_ne hR (hsim 0 A' A'' h1 h2)
      (supportedIn_offsetTests (hcm A' h1) (fun i => (hcb 0 i).2) (hcp A'' h2)) ?_
    simp only [offsetTests]; rw [prod_append3]; exact mul_ne_zero hm (mul_ne_zero him hp)
  · refine mem_sepBox_of_prod_ne hR (hsre 0 A' A'' h1 h2)
      (supportedIn_offsetTests (hcm A' h1) (fun i => (hcb 0 i).1) (hcp A'' h2)) ?_
    simp only [offsetTests]; rw [prod_append3]; exact mul_ne_zero hm (mul_ne_zero hre hp)

/-- **`OuterKernelRegular` from the hypotheses of `hasSum_triForm_block`** plus the translate
form of the outer tests, a `C⁸` cutoff and a `C⁸` density: the `hreg` argument of
`hasSum_triForm_block`. -/
theorem outerKernelRegular_of_block {k₁ k₂ k₃ : ℕ} {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ 8 χ)
    {c : ℝ} (hc : c < 2) (hχs : ∀ A, χ A ≠ 0 → A ∈ Icc (-c) c ×ˢ Icc (-c) c)
    {S : (Fin (k₁ + (k₂ + k₃)) → Fin d → ℝ) → ℝ} (hS : ContDiffOn ℝ 8 S (sepSet d _))
    {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    {G0m : Fin k₁ → (Fin d → ℝ) → ℝ} {G0p : Fin k₃ → (Fin d → ℝ) → ℝ}
    (hG0m : ∀ i, Continuous (G0m i)) (hG0p : ∀ i, Continuous (G0p i))
    {τm τp : ℝ × ℝ → Fin d → ℝ} (hτm : ContDiff ℝ 8 τm) (hτp : ContDiff ℝ 8 τp)
    {Gm : ℝ × ℝ → Fin k₁ → (Fin d → ℝ) → ℝ} {Gp : ℝ × ℝ → Fin k₃ → (Fin d → ℝ) → ℝ}
    (hGm : ∀ A i y, Gm A i y = G0m i (y + τm A)) (hGp : ∀ A i y, Gp A i y = G0p i (y + τp A))
    {Gre Gim : ℤ × ℤ → Fin k₂ → (Fin d → ℝ) → ℝ}
    (hsre : ∀ n A' A'', χ A' ≠ 0 → χ A'' ≠ 0 → SepProdTest δ (offsetTests Gm (Gre n) Gp A' A''))
    (hsim : ∀ n A' A'', χ A' ≠ 0 → χ A'' ≠ 0 → SepProdTest δ (offsetTests Gm (Gim n) Gp A' A''))
    (hcm : ∀ A', χ A' ≠ 0 → ∀ i, SupportedIn R (Gm A' i))
    (hcp : ∀ A'', χ A'' ≠ 0 → ∀ i, SupportedIn R (Gp A'' i))
    (hcb : ∀ n i, SupportedIn R (Gre n i) ∧ SupportedIn R (Gim n i))
    {μ : (Fin k₂ → Fin d → ℝ) → ℂ} {α : (Fin k₂ → Fin d → ℝ) → ℝ × ℝ}
    (hμ : ∀ n z, ((∏ i, Gre n i (z i) : ℝ) : ℂ) + Complex.I * ((∏ i, Gim n i (z i) : ℝ) : ℂ) =
      μ z * offsetChar n (α z)) :
    OuterKernelRegular χ (outerKernel S δ R Gm Gp) μ :=
  outerKernelRegular_of_translate hχ hc hχs hS hδ hG0m hG0p hτm hτp hGm hGp
    (mem_sepBox_of_block hR hsre hsim hcm hcp hcb hμ)

/-! ## Smoothness of every separated density of the 3D Ising limit -/

/-- **Uniqueness of the separated density** on the separated configurations. -/
theorem IsSepDensity.eqOn [MomentScales d] {hd : 2 < d} {k : ℕ} {S S' : (Fin k → Fin d → ℝ) → ℝ}
    (hS : IsSepDensity hd k S) (hS' : IsSepDensity hd k S') : EqOn S S' (sepSet d k) := by
  intro x hx
  have key := eq_zero_of_integral_tents (g := fun x => S x - S' x) (hS.1.sub hS'.1) ?_ hx
  · exact sub_eq_zero.1 key
  intro x₀ _ r hr hclU hsep
  have hsepT := sepTests_tent hsep
  have hA1 : ∀ i, 1 ≤ ⌈‖x₀ i‖ + r⌉₊ + 1 := fun _ => by omega
  have h1 := hS.2 r hr _ hA1 _ hsepT fun i => tent_supportedIn (x₀ i)
  have h2 := hS'.2 r hr _ hA1 _ hsepT fun i => tent_supportedIn (x₀ i)
  have hsuppT : tsupport (tentProd x₀ r) ⊆ closedBall x₀ r := tsupport_tentProd_subset x₀ hr
  have hI1 : Integrable fun x => S x * tentProd x₀ r x :=
    integrable_of_tsupport sepSet_isOpen (hS.1.mul (continuous_tentProd x₀ r).continuousOn)
      (isCompact_closedBall x₀ r) hclU (tsupport_mul_subset_right.trans hsuppT)
  have hI2 : Integrable fun x => S' x * tentProd x₀ r x :=
    integrable_of_tsupport sepSet_isOpen (hS'.1.mul (continuous_tentProd x₀ r).continuousOn)
      (isCompact_closedBall x₀ r) hclU (tsupport_mul_subset_right.trans hsuppT)
  have e : (fun x => (S x - S' x) * tentProd x₀ r x) =
      fun x => S x * tentProd x₀ r x - S' x * tentProd x₀ r x := by
    funext x; ring
  rw [e, integral_sub hI1 hI2]
  simp only [tentProd] at h1 h2 ⊢
  rw [← h1, ← h2, sub_self]

/-- **Every separated density of the critical 3D Ising limit is smooth** on the separated
configurations: it agrees there with the real analytic `SepDensity.S` (#1213). -/
theorem contDiffOn_of_isSepDensity [MomentScales 3] {k : ℕ} {S : (Fin k → Fin 3 → ℝ) → ℝ}
    (hS : IsSepDensity (by norm_num : 2 < 3) k S) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n S (sepSet 3 k) := by
  have hS0 : IsSepDensity (by norm_num : 2 < 3) k (SepDensity.S (by norm_num : 2 < 3) k) :=
    ⟨SepDensity.continuousOn_S _ (CutDecay.rawDiffBound_holds k),
      fun _ hδ _ hA _ ht hs => SepDensity.sepRep _ (CutDecay.rawDiffBound_holds k) hδ hA ht hs⟩
  have ha := (SepAnalytic.analyticOnNhd_S k).congr sepSet_isOpen (hS0.eqOn hS)
  exact ha.contDiffOn sepSet_isOpen.uniqueDiffOn

end StatMech.Ising.Scaling.Law.SepBlock
