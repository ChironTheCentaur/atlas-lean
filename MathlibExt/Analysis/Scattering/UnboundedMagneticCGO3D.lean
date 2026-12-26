/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSolB3D

/-!
# Magnetic CGO solutions, per frame (Theorem A, MS5b-2)

B. Haberman, arXiv:1512.01580, proof of Theorem 1.1, `(cgosolution)`: `u = e^{x·ζ}(a + ψ)` with
`L_{A,q,ζ} ψ = -L_{A,q,ζ} a` solved by contraction in `Ẋ^{1/2}_ζ`.

Main result `exists_magCGO_sol`: at one frame `F` where the bilinear smallness
`HabMagBilinSmall τ F P ε²` holds with `Cε ≤ 1/2`, every Schwartz amplitude `a` and every source
functional `ℓ` (named input: `conj ℓ(ι conj χ) = ∫ magConj(a, χ) − ∫ (Δ_ζ a) χ`, built in MS5c)
give `ψ ∈ Ẋ^{1/2}_ζ` with `‖ψ‖ ≤ 2‖ℓ‖` and a weak solution `u = e^{x·ζ}(a + Φψ)` of MS0's
`IsMagSolB`. Route: identity P by density (`magP_identity`), the fixed point
(`habCGO_identityP_of_fixed`), the conjugated equation (`magCGO_conj_eq`), undoing the
conjugation (`integral_magIntegrand_cgo`, MS5a-0's `magIntegrand_conj`) and MS5b-1's
`isMagSolB_of_smooth`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D

open MeasureTheory Metric Filter LineDeriv
open scoped SchwartzMap ENNReal NNReal ComplexConjugate InnerProductSpace
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticConjForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothTests3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSolB3D

/-! ## Section 1: coefficient classes -/

section Coeff

/-- `f ∈ Lᵖ` for `p ≤ q` when `f ∈ L^q` vanishes off `closedBall 0 R`. -/
theorem memLp_of_vanish {f : R3 → ℂ} {p q : ℝ≥0∞} {R : ℝ} (hf : MemLp f q volume)
    (hpq : p ≤ q) (h0 : ∀ x, R < ‖x‖ → f x = 0) : MemLp f p volume := by
  set K := closedBall (0 : R3) R
  have hK : (closedBall (0 : R3) R).indicator f = f := by
    funext x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, h0 x (by simpa [K] using hx)]
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have h1 : MemLp f p (volume.restrict K) := (hf.restrict K).mono_exponent hpq
  rw [← hK]
  exact (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).mpr h1

theorem hasCompactSupport_of_vanish {f : R3 → ℂ} {R : ℝ} (h0 : ∀ x, R < ‖x‖ → f x = 0) :
    HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) fun x hx => h0 x (by
    simpa [mem_closedBall, dist_zero_right, not_le] using hx)

/-- The coefficients of Theorem A after the gauge: `A, g ∈ L³`, `g₀ ∈ L^{3/2}`, all vanishing
off `closedBall 0 R₀`. -/
structure MagCoeff (P : MagPot) (R₀ : ℝ) : Prop where
  A3 : ∀ j, MemLp (fun x => (P.A j x : ℂ)) 3 volume
  g3 : ∀ j, MemLp (P.g j) 3 volume
  g0 : MemLp P.g0 (3 / 2) volume
  A0 : ∀ j x, R₀ < ‖x‖ → P.A j x = 0
  g00 : ∀ x, R₀ < ‖x‖ → P.g0 x = 0
  gj0 : ∀ j x, R₀ < ‖x‖ → P.g j x = 0

variable {P : MagPot} {R₀ : ℝ}

theorem MagCoeff.A0' (h : MagCoeff P R₀) (j : Fin 3) (x : R3) (hx : R₀ < ‖x‖) :
    (P.A j x : ℂ) = 0 := by rw [h.A0 j x hx, Complex.ofReal_zero]

theorem MagCoeff.memLp_A (h : MagCoeff P R₀) {p : ℝ≥0∞} (hp : p ≤ 3) (j : Fin 3) :
    MemLp (fun x => (P.A j x : ℂ)) p volume :=
  memLp_of_vanish (h.A3 j) hp (h.A0' j)

theorem MagCoeff.memLp_g (h : MagCoeff P R₀) {p : ℝ≥0∞} (hp : p ≤ 3) (j : Fin 3) :
    MemLp (P.g j) p volume :=
  memLp_of_vanish (h.g3 j) hp (h.gj0 j)

theorem MagCoeff.memLp_g0 (h : MagCoeff P R₀) {p : ℝ≥0∞} (hp : p ≤ 3 / 2) :
    MemLp P.g0 p volume :=
  memLp_of_vanish h.g0 hp h.g00

instance holderTriple_3_3_32 : ENNReal.HolderTriple 3 3 (3 / 2) := by
  have := holderTriple_of_inv (p := 3) (q := 3) (r := 3 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by rw [← NNReal.coe_inj]; push_cast; norm_num)
  rw [show ((3 / 2 : ℝ≥0) : ℝ≥0∞) = 3 / 2 by rw [ENNReal.coe_div (by norm_num)]; norm_num] at this
  exact_mod_cast this

theorem MagCoeff.memLp_A2 (h : MagCoeff P R₀) {p : ℝ≥0∞} (hp : p ≤ 3 / 2) (j : Fin 3) :
    MemLp (fun x => (P.A j x : ℂ) ^ 2) p volume := by
  refine memLp_of_vanish (q := 3 / 2) (R := R₀) ?_ hp fun x hx => by rw [h.A0' j x hx]; ring
  exact ((h.A3 j).fun_mul (h.A3 j)).ae_eq (Eventually.of_forall fun x => (sq _).symm)

theorem le_three_of_le_three_halves {p : ℝ≥0∞} (hp : p ≤ 3 / 2) : p ≤ 3 :=
  hp.trans (by
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
    norm_num)

/-- The `L¹` class of MS5a follows. -/
theorem MagCoeff.magIntCoeff (h : MagCoeff P R₀) : MagIntCoeff P :=
  ⟨fun j => memLp_one_iff_integrable.mp (h.memLp_A (by norm_num) j),
    fun j => memLp_one_iff_integrable.mp (h.memLp_A2 (by
      rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num) j),
    memLp_one_iff_integrable.mp (h.memLp_g0 (by
      rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num)),
    fun j => memLp_one_iff_integrable.mp (h.memLp_g (by norm_num) j)⟩

end Coeff

/-! ## Section 2: the `L^{6/5}` pairing of the realised `Φψ` -/

section Pair

variable {τ : ℝ} {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}

/-- **The `L^{6/5}` pairing.** `ψ ↦ ∫ k Φψ` is continuous with integrable integrands, for
`k ∈ L^{6/5}` with compact support (Hölder `L^{6/5} · L⁶`). -/
theorem pair_65 (hR : HabRealise6 τ F Φ DΦ) {k : R3 → ℂ} (hk : MemLp k (6 / 5) volume)
    (hks : HasCompactSupport k) :
    (Continuous fun ψ => ∫ x, k x * Φ ψ x) ∧ ∀ ψ, Integrable fun x => k x * Φ ψ x := by
  obtain ⟨η, hη, hηc, hkη⟩ := exists_cutoff_one hks
  obtain ⟨c₀, hc₀, hb⟩ := eLpNorm_six_le_of_realise hR hη.continuous hηc
  obtain ⟨L, hL⟩ := hR.2.2.1 η hη.continuous hηc
  have hm : ∀ ψ, AEStronglyMeasurable (fun x => η x * Φ ψ x) volume :=
    fun ψ => (Lp.aestronglyMeasurable (L ψ)).congr (hL ψ)
  have he : ∀ ψ, (fun x => k x * Φ ψ x) = fun x => k x * (η x * Φ ψ x) := fun ψ => by
    funext x
    rw [← mul_assoc, hkη x]
  have hbd : ∀ ψ, eLpNorm (fun x => k x * Φ ψ x) 1 volume ≤
      eLpNorm k (6 / 5) volume * ENNReal.ofReal (c₀ * ‖ψ‖) := by
    intro ψ
    rw [he ψ]
    have h2 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 6 / 5) (q := 6) (r := 1)
      (μ := volume) (fun r s : ℂ => r * s) 1 continuous_mul hk.aestronglyMeasurable (hm ψ)
      (Eventually.of_forall fun x => by simp) (hpqr := holderTriple_65_6)
    simp only [ENNReal.coe_one, one_mul] at h2
    exact h2.trans (by gcongr; exact hb ψ)
  have hint : ∀ ψ, Integrable fun x => k x * Φ ψ x := by
    intro ψ
    have hlt : eLpNorm (fun x => k x * Φ ψ x) 1 volume < ∞ :=
      (hbd ψ).trans_lt (ENNReal.mul_lt_top hk.eLpNorm_lt_top ENNReal.ofReal_lt_top)
    exact memLp_one_iff_integrable.mp hlt
  refine ⟨?_, hint⟩
  set A : ℝ := (eLpNorm k (6 / 5) volume).toReal
  refine continuous_of_sub_bound _ (fun ψ ψ' => ?_) (A * c₀) (fun ψ => ?_)
  · rw [← integral_sub (hint ψ') (hint ψ)]
    refine integral_congr_ae ?_
    filter_upwards [ae_cut_sub hL ψ ψ'] with x hx
    have h1 : k x * Φ (ψ' - ψ) x = k x * (η x * Φ (ψ' - ψ) x) := congrFun (he (ψ' - ψ)) x
    have h2 : k x * Φ ψ' x = k x * (η x * Φ ψ' x) := congrFun (he ψ') x
    have h3 : k x * Φ ψ x = k x * (η x * Φ ψ x) := congrFun (he ψ) x
    rw [h1, h2, h3, hx]; ring
  · have e1 := (eNorm_integral_le_lintegral_eNorm (fun x => k x * Φ ψ x)).trans
      ((eLpNorm_one_eq_lintegral_eNorm (hint ψ).aestronglyMeasurable).symm.le.trans (hbd ψ))
    rw [← ofReal_norm] at e1
    rw [← ENNReal.ofReal_toReal hk.eLpNorm_lt_top.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      at e1
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp e1
    calc _ ≤ _ := this
      _ = A * c₀ * ‖ψ‖ := by ring

end Pair

/-! ## Section 3: the conjugated form against a fixed test, continuous in `ψ` -/

section ConjPair

variable {τ : ℝ} {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
variable {P : MagPot} {R₀ : ℝ}

/-- The coefficient of `f` in `magConjIntegrand f Df χ ∇χ`, `j`-th term. -/
def cK1 (τ : ℝ) (F : HabFrame) (P : MagPot) (χ : R3 → ℂ) (j : Fin 3) (x : R3) : ℂ :=
  Complex.I * (P.A j x : ℂ) * pd j χ x - 2 * Complex.I * habZeta τ F j * (P.A j x : ℂ) * χ x +
    (P.A j x : ℂ) ^ 2 * χ x - P.g j x * pd j χ x

/-- The coefficient of `Dⱼf`. -/
def cK2 (P : MagPot) (χ : R3 → ℂ) (j : Fin 3) (x : R3) : ℂ :=
  -((Complex.I * (P.A j x : ℂ) + P.g j x) * χ x)

theorem magConjIntegrand_split (τ : ℝ) (F : HabFrame) (P : MagPot) (f : R3 → ℂ)
    (Df : Fin 3 → R3 → ℂ) (χ : R3 → ℂ) (x : R3) :
    magConjIntegrand τ F P f Df χ (fun j => pd j χ) x =
      (∑ j, (cK1 τ F P χ j x * f x + cK2 P χ j x * Df j x)) + P.g0 x * χ x * f x := by
  simp only [magConjIntegrand, cK1, cK2, Fin.sum_univ_three]
  ring

theorem memLp_mul_cont {f c : R3 → ℂ} {p : ℝ≥0∞} (hf : MemLp f p volume) (hc : Continuous c)
    (hcs : HasCompactSupport c) : MemLp (fun x => f x * c x) p volume :=
  hf.fun_mul (hc.memLp_top_of_hasCompactSupport hcs volume)

theorem six_fifths_le_three : (6 / 5 : ℝ≥0∞) ≤ 3 := by
  rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]; norm_num

theorem six_fifths_le_three_halves : (6 / 5 : ℝ≥0∞) ≤ 3 / 2 := by
  have h : ((6 / 5 : ℝ≥0) : ℝ≥0∞) ≤ ((3 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]; push_cast; norm_num
  rwa [ENNReal.coe_div (by norm_num), ENNReal.coe_div (by norm_num)] at h

/-- A function built from `χ` and `∇χ` pointwise vanishes off `tsupport χ`. -/
theorem hasCompactSupport_of_test {χ : R3 → ℂ} (hc : HasCompactSupport χ) {k : R3 → ℂ}
    (hk : ∀ x, χ x = 0 → (∀ j, pd j χ x = 0) → k x = 0) : HasCompactSupport k :=
  HasCompactSupport.intro hc.isCompact fun x hx =>
    hk x (image_eq_zero_of_notMem_tsupport hx) fun j => by
      simp [pd, fderiv_of_notMem_tsupport ℝ hx]

theorem memLp_cK1 (hP : MagCoeff P R₀) {χ : R3 → ℂ} (hχ : IsTest χ) (j : Fin 3) :
    MemLp (cK1 τ F P χ j) (6 / 5) volume ∧ HasCompactSupport (cK1 τ F P χ j) := by
  obtain ⟨hs, hc⟩ := hχ
  have hs' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ := hs
  have hd := continuous_fderiv_apply hs' (unitE j)
  have hdc := hasCompactSupport_fderiv_apply hc (unitE j)
  have hA := hP.memLp_A six_fifths_le_three j
  have h1 := memLp_mul_cont (hA.const_mul Complex.I) hd hdc
  have h2 := memLp_mul_cont (hA.const_mul (2 * Complex.I * habZeta τ F j)) hs'.continuous hc
  have h3 := memLp_mul_cont (hP.memLp_A2 six_fifths_le_three_halves j) hs'.continuous hc
  have h4 := memLp_mul_cont (hP.memLp_g six_fifths_le_three j) hd hdc
  refine ⟨(((h1.sub h2).add h3).sub h4).ae_eq (Eventually.of_forall fun x => ?_),
    hasCompactSupport_of_test hc fun x h0 hd0 => by simp [cK1, h0, hd0]⟩
  simp only [cK1, pd, unitE, Pi.add_apply, Pi.sub_apply]

theorem memLp_cK2 (hP : MagCoeff P R₀) {χ : R3 → ℂ} (hχ : IsTest χ) (j : Fin 3) :
    MemLp (cK2 P χ j) 2 volume ∧ HasCompactSupport (cK2 P χ j) := by
  obtain ⟨hs, hc⟩ := hχ
  have hs' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ := hs
  have h1 := memLp_mul_cont (((hP.memLp_A (p := 2) (by norm_num) j).const_mul Complex.I).add
    (hP.memLp_g (p := 2) (by norm_num) j)) hs'.continuous hc
  exact ⟨h1.neg.ae_eq (Eventually.of_forall fun x => by simp [cK2]),
    hasCompactSupport_of_test hc fun x h0 _ => by simp [cK2, h0]⟩

theorem memLp_cK0 (hP : MagCoeff P R₀) {χ : R3 → ℂ} (hχ : IsTest χ) :
    MemLp (fun x => P.g0 x * χ x) (6 / 5) volume ∧ HasCompactSupport fun x => P.g0 x * χ x :=
  ⟨memLp_mul_cont (hP.memLp_g0 six_fifths_le_three_halves) hχ.1.continuous hχ.2,
    hχ.2.mul_left⟩

/-- **`ψ ↦ ∫ magConjIntegrand(Φψ, DΦψ, χ, ∇χ)` is continuous**, with integrable integrands. -/
theorem pair_magConj (hR : HabRealise6 τ F Φ DΦ) (hP : MagCoeff P R₀) {χ : R3 → ℂ}
    (hχ : IsTest χ) :
    (Continuous fun ψ => ∫ x, magConjIntegrand τ F P (Φ ψ) (fun j => DΦ (unitE j) ψ) χ
      (fun j => pd j χ) x) ∧
    ∀ ψ, Integrable fun x => magConjIntegrand τ F P (Φ ψ) (fun j => DΦ (unitE j) ψ) χ
      (fun j => pd j χ) x := by
  have P1 := fun j => pair_65 hR (memLp_cK1 (τ := τ) (F := F) hP hχ j).1
    (memLp_cK1 (τ := τ) (F := F) hP hχ j).2
  have P2 := fun j => pair_L2 (hR.2.2.2.1 (unitE j)) (memLp_cK2 hP hχ j).1 (memLp_cK2 hP hχ j).2
  have P0 := pair_65 hR (memLp_cK0 hP hχ).1 (memLp_cK0 hP hχ).2
  have I1 : ∀ ψ j, Integrable fun x => cK1 τ F P χ j x * Φ ψ x +
      cK2 P χ j x * DΦ (unitE j) ψ x := fun ψ j => ((P1 j).2 ψ).add ((P2 j).2 ψ)
  have I2 : ∀ ψ, Integrable fun x => ∑ j, (cK1 τ F P χ j x * Φ ψ x +
      cK2 P χ j x * DΦ (unitE j) ψ x) := fun ψ => integrable_finsetSum _ fun j _ => I1 ψ j
  have hint : ∀ ψ, Integrable fun x => magConjIntegrand τ F P (Φ ψ) (fun j => DΦ (unitE j) ψ) χ
      (fun j => pd j χ) x := fun ψ => by
    simp only [magConjIntegrand_split]
    exact (I2 ψ).add (P0.2 ψ)
  have heq : (fun ψ => ∫ x, magConjIntegrand τ F P (Φ ψ) (fun j => DΦ (unitE j) ψ) χ
      (fun j => pd j χ) x) = fun ψ => (∑ j, ((∫ x, cK1 τ F P χ j x * Φ ψ x) +
        ∫ x, cK2 P χ j x * DΦ (unitE j) ψ x)) + ∫ x, P.g0 x * χ x * Φ ψ x := by
    funext ψ
    simp only [magConjIntegrand_split]
    rw [integral_add (I2 ψ) (P0.2 ψ), integral_finsetSum _ fun j _ => I1 ψ j]
    congr 1
    exact Finset.sum_congr rfl fun j _ => integral_add ((P1 j).2 ψ) ((P2 j).2 ψ)
  refine ⟨?_, hint⟩
  rw [heq]
  exact (continuous_finsetSum _ fun j _ => (P1 j).1.add (P2 j).1).add P0.1

end ConjPair

/-! ## Section 4: the bilinear identity on the completion (density) -/

section Ident

variable {τ : ℝ} {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
variable {P : MagPot} {R₀ : ℝ}

theorem fderiv_conj_apply {f : R3 → ℂ} (hf : Differentiable ℝ f) (x v : R3) :
    fderiv ℝ (fun y => conj (f y)) x v = conj (fderiv ℝ f x v) := by
  have hd : fderiv ℝ (fun y => conj (f y)) x =
      (Complex.conjCLE.toContinuousLinearMap).comp (fderiv ℝ f x) :=
    ((Complex.conjCLE.toContinuousLinearMap).hasFDerivAt.comp x (hf x).hasFDerivAt).fderiv
  rw [hd]; rfl

theorem sGrad_conjTest {χ : R3 → ℂ} (hχ : IsTest χ) (j : Fin 3) (x : R3) :
    sGrad (conjTest hχ.1 hχ.2) j x = conj (pd j χ x) := by
  rw [sGrad, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have : ((conjTest hχ.1 hχ.2 : 𝓢(R3, ℂ)) : R3 → ℂ) = fun y => conj (χ y) := by
    funext y; exact conjTest_apply hχ.1 hχ.2 y
  rw [this, fderiv_conj_apply (hχ.1.differentiable (by simp))]; rfl

theorem sGrad_schwartzConj (u : 𝓢(R3, ℂ)) (j : Fin 3) (x : R3) :
    sGrad (schwartzConj u) j x = conj ((∂_{unitE j} u : 𝓢(R3, ℂ)) x) := by
  rw [sGrad, SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have : ((schwartzConj u : 𝓢(R3, ℂ)) : R3 → ℂ) = fun y => conj (u y) := by
    funext y; exact schwartzConj_apply u y
  rw [this, fderiv_conj_apply u.differentiable]

/-- **Identity P (magnetic).** `conj B(ι(conj χ), Jψ) = ∫ magConjIntegrand(Φψ, DΦψ, χ, ∇χ)` for
every `ψ ∈ Ẋ^{1/2}_ζ`: the Schwartz case by the conjugation bridge, then density. -/
theorem magP_identity (hR : HabRealise6 τ F Φ DΦ) (hP : MagCoeff P R₀)
    {B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
      ∫ x, magBilinIntegrand τ F P u (sGrad u) v (sGrad v) x)
    {χ : R3 → ℂ} (hχ : IsTest χ) (ψ : HabXDotSp τ F) :
    conj (B (habEmbedDot τ F (conjTest hχ.1 hχ.2)) (habConjDot τ F ψ)) =
      ∫ x, magConjIntegrand τ F P (Φ ψ) (fun j => DΦ (unitE j) ψ) χ (fun j => pd j χ) x := by
  have PC := pair_magConj (τ := τ) (F := F) hR hP hχ
  have hG : Continuous fun ψ : HabXDotSp τ F =>
      conj (B (habEmbedDot τ F (conjTest hχ.1 hχ.2)) (habConjDot τ F ψ)) :=
    Complex.continuous_conj.comp ((B _).continuous.comp (habConjDot τ F).continuous)
  have := (denseRange_habEmbedDot τ F).equalizer hG PC.1 (funext fun u => ?_)
  · exact congrFun this ψ
  simp only [Function.comp_apply]
  rw [habConjDot_habEmbedDot, hB, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [hR.1 u, hR.2.1 (unitE 0) u, hR.2.1 (unitE 1) u, hR.2.1 (unitE 2) u]
    with x h0 h1 h2 h3
  have hb := congrArg conj (conj_magConjIntegrand τ F P u (sGrad u) χ (fun j => pd j χ) x)
  rw [Complex.conj_conj] at hb
  have e1 : (fun j y => conj (sGrad u j y)) = sGrad (schwartzConj u) := by
    funext j y; rw [sGrad_schwartzConj]
  have e2 : (fun j y => conj (pd j χ y)) = sGrad (conjTest hχ.1 hχ.2) := by
    funext j y; rw [sGrad_conjTest hχ]
  have e3 : (fun y => conj (u y)) = ⇑(schwartzConj u) := by
    funext y; rw [schwartzConj_apply]
  have e4 : (fun y => conj (χ y)) = ⇑(conjTest hχ.1 hχ.2) := by
    funext y; rw [conjTest_apply]
  rw [e1, e2, e3, e4] at hb
  rw [← hb]
  simp only [magConjIntegrand, Fin.sum_univ_three, h0, h1, h2, h3, sGrad]

end Ident

/-! ## Section 5: the leading part in weak form -/

section Lead

/-- **Weak leading part.** If `∫ f ∂ⱼχ = -∫ Dⱼf χ` and the pairings are integrable, then
`∫ Σⱼ (Dⱼf + ζⱼ f)(∂ⱼχ − ζⱼ χ) = Σⱼ ∫ (∂ⱼχ − 2ζⱼ χ) Dⱼf`. -/
theorem integral_magLead_weak (τ : ℝ) (F : HabFrame) {f : R3 → ℂ} {Df : Fin 3 → R3 → ℂ}
    {χ : R3 → ℂ}
    (hf : ∀ c : R3 → ℂ, Continuous c → HasCompactSupport c → Integrable fun x => c x * f x)
    (hDf : ∀ j (c : R3 → ℂ), Continuous c → HasCompactSupport c →
      Integrable fun x => c x * Df j x)
    (hχ : IsTest χ) (hw : ∀ j, ∫ x, f x * pd j χ x = -∫ x, Df j x * χ x) :
    Integrable (fun x => magLeadIntegrand τ F f Df χ (fun j => pd j χ) x) ∧
    ∫ x, magLeadIntegrand τ F f Df χ (fun j => pd j χ) x =
      ∑ j, ∫ x, (pd j χ x - 2 * habZeta τ F j * χ x) * Df j x := by
  obtain ⟨hs, hc⟩ := hχ
  have hs' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ := hs
  have hd := fun j => continuous_fderiv_apply hs' (unitE j)
  have hdc := fun j => hasCompactSupport_fderiv_apply hc (unitE j)
  have hpt : ∀ x, magLeadIntegrand τ F f Df χ (fun j => pd j χ) x =
      (∑ j, (pd j χ x - 2 * habZeta τ F j * χ x) * Df j x) +
        ∑ j, habZeta τ F j * (pd j χ x * f x + χ x * Df j x) -
        (∑ j, habZeta τ F j ^ 2) * (χ x * f x) := by
    intro x
    simp only [magLeadIntegrand, Fin.sum_univ_three]
    ring
  simp only [sum_habZeta_sq, zero_mul, sub_zero] at hpt
  have i1 : ∀ j, Integrable fun x => (pd j χ x - 2 * habZeta τ F j * χ x) * Df j x := fun j =>
    hDf j _ ((hd j).sub (continuous_const.mul hs'.continuous))
      ((hdc j).sub hc.mul_left)
  have i2a : ∀ j, Integrable fun x => pd j χ x * f x := fun j => hf _ (hd j) (hdc j)
  have i2b : ∀ j, Integrable fun x => χ x * Df j x := fun j => hDf j _ hs'.continuous hc
  have i2 : ∀ j, Integrable fun x => habZeta τ F j * (pd j χ x * f x + χ x * Df j x) := fun j =>
    ((i2a j).add (i2b j)).const_mul _
  refine ⟨((integrable_finsetSum _ fun j _ => i1 j).add
    (integrable_finsetSum _ fun j _ => i2 j)).congr
      (Eventually.of_forall fun x => (hpt x).symm), ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hpt),
    integral_add (integrable_finsetSum _ fun j _ => i1 j) (integrable_finsetSum _ fun j _ => i2 j),
    integral_finsetSum _ fun j _ => i1 j, integral_finsetSum _ fun j _ => i2 j]
  have h0 : ∀ j, ∫ x, habZeta τ F j * (pd j χ x * f x + χ x * Df j x) = 0 := fun j => by
    rw [integral_const_mul, integral_add (i2a j) (i2b j)]
    have e1 : ∫ x, pd j χ x * f x = ∫ x, f x * pd j χ x :=
      integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    have e2 : ∫ x, χ x * Df j x = ∫ x, Df j x * χ x :=
      integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    rw [e1, e2, hw j]; ring
  simp only [h0, Finset.sum_const_zero, add_zero]

end Lead

/-! ## Section 6: the conjugated CGO equation -/

section Eqn

variable {τ : ℝ} {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
variable {P : MagPot} {R₀ : ℝ}

theorem pd_schwartz (a : 𝓢(R3, ℂ)) (j : Fin 3) (x : R3) :
    pd j a x = (∂_{unitE j} a : 𝓢(R3, ℂ)) x := by
  rw [pd, SchwartzMap.lineDerivOp_apply_eq_fderiv]; rfl

/-- The weak leading part for `Φ ψ`. -/
theorem integral_magLead_Phi (hR : HabRealise6 τ F Φ DΦ) {χ : R3 → ℂ} (hχ : IsTest χ)
    (ψ : HabXDotSp τ F) :
    Integrable (fun x => magLeadIntegrand τ F (Φ ψ) (fun j => DΦ (unitE j) ψ) χ
      (fun j => pd j χ) x) ∧
    ∫ x, magLeadIntegrand τ F (Φ ψ) (fun j => DΦ (unitE j) ψ) χ (fun j => pd j χ) x =
      ∑ j, ∫ x, (pd j χ x - 2 * habZeta τ F j * χ x) * DΦ (unitE j) ψ x := by
  refine integral_magLead_weak τ F (fun c hc hcs => ?_) (fun j c hc hcs => ?_) hχ fun j => ?_
  · exact (pair_L2 hR.2.2.1 (hc.memLp_of_hasCompactSupport hcs) hcs).2 ψ
  · exact (pair_L2 (hR.2.2.2.1 (unitE j)) (hc.memLp_of_hasCompactSupport hcs) hcs).2 ψ
  · exact hR.2.2.2.2.1 ψ (unitE j) χ hχ.1 hχ.2

/-- **The conjugated CGO equation.** With the source functional `ℓ` as named input and `ψ` the
fixed point, `f = a + Φψ` solves `∫ (lead + conj)(f, χ) = 0` for every test `χ`. -/
theorem magCGO_conj_eq (hR : HabRealise6 τ F Φ DΦ) (hP : MagCoeff P R₀)
    {B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
      ∫ x, magBilinIntegrand τ F P u (sGrad u) v (sGrad v) x)
    (a : 𝓢(R3, ℂ)) (ℓ : StrongDual ℂ (HabXDotSp τ F))
    (hℓ : ∀ (χ : R3 → ℂ) (hχ : IsTest χ), conj (ℓ (habEmbedDot τ F (conjTest hχ.1 hχ.2))) =
      (∫ x, magConjIntegrand τ F P a (fun j => pd j a) χ (fun j => pd j χ) x) -
        ∫ x, habDeltaZeta τ F a x * χ x)
    (ψ : HabXDotSp τ F)
    (hψ : ψ = habCGOSrcDot τ F ℓ + habCGOOpDot τ F (habSesqOfBilinP τ F B) ψ)
    {χ : R3 → ℂ} (hχ : IsTest χ) :
    ∫ x, (magLeadIntegrand τ F (fun y => a y + Φ ψ y)
        (fun j y => pd j a y + DΦ (unitE j) ψ y) χ (fun j => pd j χ) x +
      magConjIntegrand τ F P (fun y => a y + Φ ψ y)
        (fun j y => pd j a y + DΦ (unitE j) ψ y) χ (fun j => pd j χ) x) = 0 := by
  -- the four pieces
  set La := fun x => magLeadIntegrand τ F a (fun j => pd j a) χ (fun j => pd j χ) x
  set Ca := fun x => magConjIntegrand τ F P a (fun j => pd j a) χ (fun j => pd j χ) x
  set Lf := fun x => magLeadIntegrand τ F (Φ ψ) (fun j => DΦ (unitE j) ψ) χ (fun j => pd j χ) x
  set Cf := fun x => magConjIntegrand τ F P (Φ ψ) (fun j => DΦ (unitE j) ψ) χ (fun j => pd j χ) x
  have hpt : ∀ x, magLeadIntegrand τ F (fun y => a y + Φ ψ y)
        (fun j y => pd j a y + DΦ (unitE j) ψ y) χ (fun j => pd j χ) x +
      magConjIntegrand τ F P (fun y => a y + Φ ψ y)
        (fun j y => pd j a y + DΦ (unitE j) ψ y) χ (fun j => pd j χ) x =
      (La x + Ca x) + (Lf x + Cf x) := by
    intro x
    simp only [La, Ca, Lf, Cf, magLeadIntegrand, magConjIntegrand, Fin.sum_univ_three]
    ring
  -- `a`-pieces are the `Φ (ι a)` pieces a.e.
  have hae : ∀ᵐ x, La x = magLeadIntegrand τ F (Φ (habEmbedDot τ F a))
        (fun j => DΦ (unitE j) (habEmbedDot τ F a)) χ (fun j => pd j χ) x ∧
      Ca x = magConjIntegrand τ F P (Φ (habEmbedDot τ F a))
        (fun j => DΦ (unitE j) (habEmbedDot τ F a)) χ (fun j => pd j χ) x := by
    filter_upwards [hR.1 a, hR.2.1 (unitE 0) a, hR.2.1 (unitE 1) a, hR.2.1 (unitE 2) a]
      with x h0 h1 h2 h3
    simp only [La, Ca, magLeadIntegrand, magConjIntegrand, Fin.sum_univ_three, h0, h1, h2, h3,
      pd_schwartz]
    exact ⟨trivial, trivial⟩
  have iLa : Integrable La := (integral_magLead_Phi hR hχ (habEmbedDot τ F a)).1.congr
    (hae.mono fun x h => h.1.symm)
  have iCa : Integrable Ca := ((pair_magConj hR hP hχ).2 (habEmbedDot τ F a)).congr
    (hae.mono fun x h => h.2.symm)
  obtain ⟨iLf, eLf⟩ := integral_magLead_Phi hR hχ ψ
  have iCf : Integrable Cf := (pair_magConj hR hP hχ).2 ψ
  rw [integral_congr_ae (Eventually.of_forall hpt),
    integral_add (f := fun x => La x + Ca x) (g := fun x => Lf x + Cf x)
      (iLa.add iCa) (iLf.add iCf),
    integral_add iLa iCa, integral_add iLf iCf]
  -- the values
  have vLa : ∫ x, La x = -∫ x, habDeltaZeta τ F a x * χ x := integral_magLead τ F a hχ
  have hfix := habCGO_identityP_of_fixed τ F B ℓ ψ hψ (habEmbedDot τ F (conjTest hχ.1 hχ.2))
  have hS := habS_identity hR hχ.1 hχ.2 ψ
  rw [hfix, map_add, hℓ χ hχ, magP_identity hR hP hB hχ ψ] at hS
  have vLf : ∫ x, Lf x = -∑ m, ∫ x, (2 * habZeta τ F m * χ x - fderiv ℝ χ x (unitE m)) *
      DΦ (unitE m) ψ x := by
    rw [eLf, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [pd, unitE]; ring
  rw [vLa, vLf, ← hS]
  ring

end Eqn

/-! ## Section 7: undoing the conjugation -/

section Undo

variable {τ : ℝ} {F : HabFrame} {P : MagPot}

/-- `u = e^{x·ζ} f`. -/
def cgoU (τ : ℝ) (F : HabFrame) (f : R3 → ℂ) : R3 → ℂ := fun y => habCGOExp τ F y * f y

/-- `∇u = e^{x·ζ}(Df + ζ f)`. -/
def cgoG (τ : ℝ) (F : HabFrame) (f : R3 → ℂ) (Df : Fin 3 → R3 → ℂ) : Fin 3 → R3 → ℂ :=
  fun j y => habCGOExp τ F y * (Df j y + habZeta τ F j * f y)

theorem isTest_exp_mul (τ : ℝ) (F : HabFrame) {θ : R3 → ℂ} (hθ : IsTest θ) :
    IsTest fun y => habCGOExp τ F y * θ y :=
  ⟨(contDiff_habCGOExp τ F).mul hθ.1, hθ.2.mul_left⟩

/-- **Back from the conjugated form.** `∫ magIntegrand(e f, e(Df + ζ f), θ, ∇θ) =
∫ (lead + conj)(f, Df, e θ)`. -/
theorem integral_magIntegrand_cgo (f : R3 → ℂ) (Df : Fin 3 → R3 → ℂ) {θ : R3 → ℂ}
    (hθ : IsTest θ) :
    ∫ x, magIntegrand P (cgoU τ F f) (cgoG τ F f Df) θ (fun j => pd j θ) x =
      ∫ x, (magLeadIntegrand τ F f Df (fun y => habCGOExp τ F y * θ y)
          (fun j => pd j (fun y => habCGOExp τ F y * θ y)) x +
        magConjIntegrand τ F P f Df (fun y => habCGOExp τ F y * θ y)
          (fun j => pd j (fun y => habCGOExp τ F y * θ y)) x) := by
  set χ := fun y => habCGOExp τ F y * θ y with hχdef
  have hχd : Differentiable ℝ χ := (isTest_exp_mul τ F hθ).1.differentiable (by simp)
  have hθeq : θ = fun y => habCGOExp τ F.neg y * χ y := by
    funext y
    have h := habCGOExp_mul_neg τ F y
    simp only [hχdef]
    linear_combination (-θ y) * h
  have hpd : (fun j => pd j θ) =
      fun j y => habCGOExp τ F.neg y * (pd j χ y - habZeta τ F j * χ y) := by
    funext j y
    conv_lhs => rw [hθeq]
    exact pd_expNeg_mul τ F hχd j y
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [hpd]
  conv_lhs => rw [hθeq]
  exact magIntegrand_conj τ F P f Df χ (fun j => pd j χ) x

/-- **Weak gradient of `e^{x·ζ} f`.** -/
theorem weak_cgo {f : R3 → ℂ} {Df : Fin 3 → R3 → ℂ}
    (hf : ∀ c : R3 → ℂ, Continuous c → HasCompactSupport c → Integrable fun x => c x * f x)
    (hDf : ∀ j (c : R3 → ℂ), Continuous c → HasCompactSupport c →
      Integrable fun x => c x * Df j x)
    (hw : ∀ χ, IsTest χ → ∀ j, ∫ x, f x * pd j χ x = -∫ x, Df j x * χ x)
    {φ : R3 → ℂ} (hφ : IsTest φ) (j : Fin 3) :
    ∫ x, cgoU τ F f x * pd j φ x = -∫ x, cgoG τ F f Df j x * φ x := by
  set χ := fun y => habCGOExp τ F y * φ y with hχdef
  have hχ : IsTest χ := isTest_exp_mul τ F hφ
  have hs' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ := hχ.1
  have hpχ : ∀ x, pd j χ x = habCGOExp τ F x * (pd j φ x + habZeta τ F j * φ x) :=
    pd_exp_mul τ F (hφ.1.differentiable (by simp)) j
  have hcd : Continuous fun x => pd j χ x := continuous_fderiv_apply hs' _
  have hcdc : HasCompactSupport fun x => pd j χ x := hasCompactSupport_fderiv_apply hχ.2 _
  have i1 : Integrable fun x => pd j χ x * f x := hf _ hcd hcdc
  have i2 : Integrable fun x => habZeta τ F j * (χ x * f x) :=
    (hf _ hs'.continuous hχ.2).const_mul _
  have i3 : Integrable fun x => χ x * Df j x := hDf j _ hs'.continuous hχ.2
  have e1 : (fun x => cgoU τ F f x * pd j φ x) =
      fun x => pd j χ x * f x - habZeta τ F j * (χ x * f x) := by
    funext x; rw [hpχ]; simp only [cgoU, hχdef]; ring
  have e2 : (fun x => cgoG τ F f Df j x * φ x) =
      fun x => χ x * Df j x + habZeta τ F j * (χ x * f x) := by
    funext x; simp only [cgoG, hχdef]; ring
  rw [e1, e2, integral_sub i1 i2, integral_add i3 i2]
  have := hw χ hχ j
  have e3 : ∫ x, pd j χ x * f x = ∫ x, f x * pd j χ x :=
    integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  have e4 : ∫ x, χ x * Df j x = ∫ x, Df j x * χ x :=
    integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  rw [e3, e4, this]; ring

/-- `Lᵖ` on a ball from `Lᵖ` of every compactly supported continuous cut-off. -/
theorem memLp_ball_of_cut {h : R3 → ℂ} {p : ℝ≥0∞} {R : ℝ} (hR : 0 < R)
    (hh : ∀ c : R3 → ℂ, Continuous c → HasCompactSupport c → MemLp (fun x => c x * h x) p volume) :
    MemLp h p (volume.restrict (ball (0 : R3) R)) := by
  let b : ContDiffBump (0 : R3) := ⟨R, R + 1, hR, by linarith⟩
  have hb := hh (fun x => (b x : ℂ)) (Complex.continuous_ofReal.comp b.continuous)
    (b.hasCompactSupport.comp_left Complex.ofReal_zero)
  refine (hb.restrict _).ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  rw [b.one_of_mem_closedBall (ball_subset_closedBall hx), Complex.ofReal_one, one_mul]

theorem cut_cgoU {f : R3 → ℂ} {p : ℝ≥0∞}
    (hf : ∀ c : R3 → ℂ, Continuous c → HasCompactSupport c → MemLp (fun x => c x * f x) p volume)
    (c : R3 → ℂ) (hc : Continuous c) (hcs : HasCompactSupport c) :
    MemLp (fun x => c x * cgoU τ F f x) p volume := by
  have := hf (fun x => c x * habCGOExp τ F x) (hc.mul (contDiff_habCGOExp τ F).continuous)
    hcs.mul_right
  refine this.ae_eq (Eventually.of_forall fun x => ?_)
  simp only [cgoU]; ring

theorem cut_cgoG {f : R3 → ℂ} {Df : Fin 3 → R3 → ℂ} {p : ℝ≥0∞}
    (hf : ∀ c : R3 → ℂ, Continuous c → HasCompactSupport c → MemLp (fun x => c x * f x) p volume)
    (hDf : ∀ j (c : R3 → ℂ), Continuous c → HasCompactSupport c →
      MemLp (fun x => c x * Df j x) p volume)
    (j : Fin 3) (c : R3 → ℂ) (hc : Continuous c) (hcs : HasCompactSupport c) :
    MemLp (fun x => c x * cgoG τ F f Df j x) p volume := by
  have hce : Continuous fun x => c x * habCGOExp τ F x :=
    hc.mul (contDiff_habCGOExp τ F).continuous
  have := (hDf j _ hce hcs.mul_right).add
    ((hf _ hce hcs.mul_right).const_mul (habZeta τ F j))
  refine this.ae_eq (Eventually.of_forall fun x => ?_)
  simp only [cgoG, Pi.add_apply]; ring

end Undo

/-! ## Section 8: the magnetic CGO solution is a weak solution in `B` -/

section Sol

variable {τ : ℝ} {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
variable {P : MagPot} {R₀ : ℝ}

/-- The amplitude plus the correction: `f = a + Φψ`. -/
def cgoF (Φ : HabXDotSp τ F → R3 → ℂ) (a : 𝓢(R3, ℂ)) (ψ : HabXDotSp τ F) : R3 → ℂ :=
  fun y => a y + Φ ψ y

/-- Its gradient `Df = ∇a + DΦψ`. -/
def cgoDF (DΦ : R3 → HabXDotSp τ F → R3 → ℂ) (a : 𝓢(R3, ℂ)) (ψ : HabXDotSp τ F) :
    Fin 3 → R3 → ℂ :=
  fun j y => pd j a y + DΦ (unitE j) ψ y

theorem memLp_cut_Phi (hR : HabRealise6 τ F Φ DΦ) (ψ : HabXDotSp τ F) (c : R3 → ℂ)
    (hc : Continuous c) (hcs : HasCompactSupport c) :
    MemLp (fun x => c x * Φ ψ x) 2 volume ∧ MemLp (fun x => c x * Φ ψ x) 6 volume ∧
      ∀ j : Fin 3, MemLp (fun x => c x * DΦ (unitE j) ψ x) 2 volume := by
  refine ⟨?_, hR.2.2.2.2.2 ψ c hc hcs, fun j => ?_⟩
  · obtain ⟨L, hL⟩ := hR.2.2.1 c hc hcs
    exact (Lp.memLp (L ψ)).ae_eq (hL ψ)
  · obtain ⟨L, hL⟩ := hR.2.2.2.1 (unitE j) c hc hcs
    exact (Lp.memLp (L ψ)).ae_eq (hL ψ)

theorem cont_pd_schwartz (a : 𝓢(R3, ℂ)) (j : Fin 3) : Continuous fun x => pd j a x := by
  simp only [pd_schwartz]; exact (∂_{unitE j} a : 𝓢(R3, ℂ)).continuous

theorem memLp_cut_cont {k c : R3 → ℂ} (hk : Continuous k) (hc : Continuous c)
    (hcs : HasCompactSupport c) (p : ℝ≥0∞) : MemLp (fun x => c x * k x) p volume :=
  (hc.mul hk).memLp_of_hasCompactSupport hcs.mul_right

theorem cgoF_facts (hR : HabRealise6 τ F Φ DΦ) (a : 𝓢(R3, ℂ)) (ψ : HabXDotSp τ F) :
    (∀ c : R3 → ℂ, Continuous c → HasCompactSupport c →
      Integrable fun x => c x * cgoF Φ a ψ x) ∧
    (∀ j (c : R3 → ℂ), Continuous c → HasCompactSupport c →
      Integrable fun x => c x * cgoDF DΦ a ψ j x) ∧
    (∀ χ, IsTest χ → ∀ j, ∫ x, cgoF Φ a ψ x * pd j χ x = -∫ x, cgoDF DΦ a ψ j x * χ x) ∧
    (∀ p : ℝ≥0∞, p = 2 ∨ p = 6 → ∀ c : R3 → ℂ, Continuous c → HasCompactSupport c →
      MemLp (fun x => c x * cgoF Φ a ψ x) p volume) ∧
    (∀ j (c : R3 → ℂ), Continuous c → HasCompactSupport c →
      MemLp (fun x => c x * cgoDF DΦ a ψ j x) 2 volume) := by
  have iF : ∀ c : R3 → ℂ, Continuous c → HasCompactSupport c →
      Integrable fun x => c x * cgoF Φ a ψ x := fun c hc hcs => by
    have := (integrable_cont_mul a.continuous hc hcs).add
      ((pair_L2 hR.2.2.1 (hc.memLp_of_hasCompactSupport hcs) hcs).2 ψ)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [cgoF, Pi.add_apply]; ring
  have iDF : ∀ j (c : R3 → ℂ), Continuous c → HasCompactSupport c →
      Integrable fun x => c x * cgoDF DΦ a ψ j x := fun j c hc hcs => by
    have := (integrable_cont_mul (cont_pd_schwartz a j) hc hcs).add
      ((pair_L2 (hR.2.2.2.1 (unitE j)) (hc.memLp_of_hasCompactSupport hcs) hcs).2 ψ)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [cgoDF, Pi.add_apply]; ring
  refine ⟨iF, iDF, fun χ hχ j => ?_, fun p hp c hc hcs => ?_, fun j c hc hcs => ?_⟩
  · have hs' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ := hχ.1
    have hd := continuous_fderiv_apply hs' (unitE j)
    have hdc := hasCompactSupport_fderiv_apply hχ.2 (unitE j)
    -- the Schwartz part, through `Φ (ι a)`
    have wa : ∫ x, a x * pd j χ x = -∫ x, pd j a x * χ x := by
      have h5 := hR.2.2.2.2.1 (habEmbedDot τ F a) (unitE j) χ hχ.1 hχ.2
      have l : ∫ x, a x * pd j χ x = ∫ x, Φ (habEmbedDot τ F a) x * fderiv ℝ χ x (unitE j) :=
        integral_congr_ae ((hR.1 a).mono fun x hx => by dsimp only; rw [hx]; rfl)
      have r : ∫ x, pd j a x * χ x = ∫ x, DΦ (unitE j) (habEmbedDot τ F a) x * χ x :=
        integral_congr_ae ((hR.2.1 (unitE j) a).mono fun x hx => by
          dsimp only; rw [hx, pd_schwartz])
      rw [l, r, h5]
    have wp := hR.2.2.2.2.1 ψ (unitE j) χ hχ.1 hχ.2
    have i1 : Integrable fun x => a x * pd j χ x := integrable_cont_mul a.continuous hd hdc
    have i2 : Integrable fun x => Φ ψ x * pd j χ x :=
      ((pair_L2 hR.2.2.1 (hd.memLp_of_hasCompactSupport hdc) hdc).2 ψ).congr
        (Eventually.of_forall fun x => by simp only [pd, unitE]; ring)
    have i3 : Integrable fun x => pd j a x * χ x :=
      integrable_cont_mul (cont_pd_schwartz a j) hs'.continuous hχ.2
    have i4 : Integrable fun x => DΦ (unitE j) ψ x * χ x :=
      ((pair_L2 (hR.2.2.2.1 (unitE j)) (hs'.continuous.memLp_of_hasCompactSupport hχ.2)
        hχ.2).2 ψ).congr (Eventually.of_forall fun x => by ring)
    have l : ∫ x, cgoF Φ a ψ x * pd j χ x =
        (∫ x, a x * pd j χ x) + ∫ x, Φ ψ x * pd j χ x := by
      rw [← integral_add i1 i2]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [cgoF]; ring)
    have r : ∫ x, cgoDF DΦ a ψ j x * χ x =
        (∫ x, pd j a x * χ x) + ∫ x, DΦ (unitE j) ψ x * χ x := by
      rw [← integral_add i3 i4]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [cgoDF]; ring)
    have wp' : ∫ x, Φ ψ x * pd j χ x = -∫ x, DΦ (unitE j) ψ x * χ x := wp
    rw [l, r, wa, wp']; ring
  · obtain ⟨h2, h6, -⟩ := memLp_cut_Phi hR ψ c hc hcs
    have hpa := memLp_cut_cont a.continuous hc hcs p
    rcases hp with rfl | rfl
    · exact (hpa.add h2).ae_eq (Eventually.of_forall fun x => by
        simp only [cgoF, Pi.add_apply]; ring)
    · exact (hpa.add h6).ae_eq (Eventually.of_forall fun x => by
        simp only [cgoF, Pi.add_apply]; ring)
  · obtain ⟨-, -, hD⟩ := memLp_cut_Phi hR ψ c hc hcs
    exact ((memLp_cut_cont (cont_pd_schwartz a j) hc hcs 2).add (hD j)).ae_eq
      (Eventually.of_forall fun x => by simp only [cgoDF, Pi.add_apply]; ring)

/-- **MS5b: the magnetic CGO solution.** Given `B` realising the Schwartz bilinear form, a source
functional `ℓ` (named input `hℓ`) and the fixed point `ψ`, `u = e^{x·ζ}(a + Φψ)` is a weak
solution of `L_{A,q} u = 0` in `B` in MS0's sense. -/
theorem isMagSolB_cgo (hR6 : HabRealise6 τ F Φ DΦ) (hP : MagCoeff P R₀)
    {B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
      ∫ x, magBilinIntegrand τ F P u (sGrad u) v (sGrad v) x)
    (a : 𝓢(R3, ℂ)) (ℓ : StrongDual ℂ (HabXDotSp τ F))
    (hℓ : ∀ (χ : R3 → ℂ) (hχ : IsTest χ), conj (ℓ (habEmbedDot τ F (conjTest hχ.1 hχ.2))) =
      (∫ x, magConjIntegrand τ F P a (fun j => pd j a) χ (fun j => pd j χ) x) -
        ∫ x, habDeltaZeta τ F a x * χ x)
    (ψ : HabXDotSp τ F)
    (hψ : ψ = habCGOSrcDot τ F ℓ + habCGOOpDot τ F (habSesqOfBilinP τ F B) ψ) :
    IsMagSolB P (cgoU τ F (cgoF Φ a ψ)) (cgoG τ F (cgoF Φ a ψ) (cgoDF DΦ a ψ)) := by
  obtain ⟨iF, iDF, wF, mF, mDF⟩ := cgoF_facts hR6 a ψ
  have m2 := mF 2 (Or.inl rfl)
  have m6 := mF 6 (Or.inr rfl)
  refine isMagSolB_of_smooth (R := 2) (by norm_num) (fun j => (hP.memLp_A le_rfl j).restrict _)
    (fun j => (hP.memLp_g le_rfl j).restrict _) ((hP.memLp_g0 le_rfl).restrict _)
    ⟨⟨memLp_ball_of_cut one_pos (cut_cgoU m2), fun j =>
      memLp_ball_of_cut one_pos (cut_cgoG m2 mDF j), fun φ hφ j =>
      weak_cgo iF iDF wF ⟨hφ.1, hφ.2.1⟩ j⟩, memLp_ball_of_cut one_pos (cut_cgoU m6)⟩
    (memLp_ball_of_cut two_pos (cut_cgoU m6)) (fun j => memLp_ball_of_cut two_pos
      (cut_cgoG m2 mDF j)) fun θ hθ hts => ?_
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_,
    integral_magIntegrand_cgo _ _ hθ]
  · exact magCGO_conj_eq hR6 hP hB a ℓ hℓ ψ hψ (isTest_exp_mul τ F hθ)
  · have hxt : x ∉ tsupport θ := fun h => hx (hts h)
    have h0 : θ x = 0 := image_eq_zero_of_notMem_tsupport hxt
    have h1 : ∀ j, pd j θ x = 0 := fun j => by simp [pd, fderiv_of_notMem_tsupport ℝ hxt]
    simp [magIntegrand, h0, h1]

/-- **MS5b headline: magnetic CGO solutions at one frame.** For coefficients as in Theorem A
there is `C` such that at every frame where the bilinear smallness `HabMagBilinSmall` holds with
`Cε ≤ 1/2`, every amplitude `a` and every source functional `ℓ` with the named identity `hℓ`
give `ψ` with `‖ψ‖ ≤ 2‖ℓ‖` and a weak solution `u = e^{x·ζ}(a + Φψ)` of `L_{A,q} u = 0` in `B`.
Only this frame is used: nothing needs every frame to be good. -/
theorem exists_magCGO_sol (hP : MagCoeff P R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (ε : ℝ), 0 ≤ ε → C * ε ≤ 1 / 2 →
      HabMagBilinSmall τ F P (ENNReal.ofReal (ε ^ 2)) →
      ∃ (Φ : HabXDotSp τ F → R3 → ℂ) (DΦ : R3 → HabXDotSp τ F → R3 → ℂ),
        HabRealise6 τ F Φ DΦ ∧
        ∀ (a : 𝓢(R3, ℂ)) (ℓ : StrongDual ℂ (HabXDotSp τ F)),
          (∀ (χ : R3 → ℂ) (hχ : IsTest χ),
            conj (ℓ (habEmbedDot τ F (conjTest hχ.1 hχ.2))) =
              (∫ x, magConjIntegrand τ F P a (fun j => pd j a) χ (fun j => pd j χ) x) -
                ∫ x, habDeltaZeta τ F a x * χ x) →
          ∃ ψ : HabXDotSp τ F, ‖ψ‖ ≤ 2 * ‖ℓ‖ ∧
            IsMagSolB P (cgoU τ F (cgoF Φ a ψ)) (cgoG τ F (cgoF Φ a ψ) (cgoDF DΦ a ψ)) := by
  obtain ⟨C, hC, hBex⟩ := exists_magBilin_dot hP.magIntCoeff hP.A0 hP.g00 hP.gj0
  refine ⟨C, hC, fun τ hτ F ε hε hCε hsmall => ?_⟩
  obtain ⟨B, hBn, hB⟩ := hBex τ hτ F ε hε hsmall
  obtain ⟨Φ, DΦ, hR6⟩ := exists_habRealise6 hτ F
  refine ⟨Φ, DΦ, hR6, fun a ℓ hℓ => ?_⟩
  obtain ⟨ψ, hψ, hψn⟩ := exists_habCGO_fixed_dot τ F
    ((norm_habSesqOfBilinP_le τ F B).trans (hBn.trans hCε)) ℓ
  exact ⟨ψ, hψn, isMagSolB_cgo hR6 hP hB a ℓ hℓ ψ hψ⟩

end Sol

end MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
