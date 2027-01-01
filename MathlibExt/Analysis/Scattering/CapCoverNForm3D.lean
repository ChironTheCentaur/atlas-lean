/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CapCoverTrueFam3D
public import MathlibExt.Analysis.Scattering.ChordLaunchTransfer3D
public import MathlibExt.Analysis.Scattering.UnitFamLaunch3D
public import MathlibExt.Analysis.Scattering.CapFieldBdry3D
public import MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D

/-!
# Normal-operator vanishing on caps from global shell chord data (`CapSplit.nForm`)

Discharges `GlobalTensorRigidity3D.CapSplit.nForm` (with `toCap := CapFieldBdry3D.capRead` and
`fam := CapCoverTrueFam3D.famOfClamp`) for every smooth curved `C⁴` convex shell metric `G` and
any normal operator family `Nt` satisfying `GlobalTensorRigidity3D.NormalKernelCoVAE`.

* `aestronglyMeasurable_capRead` & `memLp_conjDown_capRead`: on any admissible cap whose region
  sits inside a compact subset of `capH`, `capRead c g` is a.e. strongly measurable and its
  exponentially conjugated version `conjDown c.ch F (capRead c g)` lies in `L²(c.ch.measureF r)`
  for every `F > 0` (absorbing the boundary weight `x^{2r - 4}` with `exp (-2F / x)`).
* `ambientGeo_eq_unitMetric`: time-rescaling uniqueness (`UnitFamFlow3D.curve_unique`) identifying
  `(ambientGeo hUM).Y p u (s * τ)` with the band flow `hUM.γ (p, s • u) τ`.
* `nonreturn_and_escape` & `chord_extend_of_clamp`: extends every clamped cap geodesic `[a, b]`
  from `GeneralFamily3D.HasClamp` forward and backward to a full `ball 0 R` chord `[a_R, b_R]`
  remaining outside `closedBall 0 ρ` off `(a', b') ⊆ (a, b)`.
* `ae_BF_eq_zero_of_chordNull`: transfers `ShellData.nullF g` from `UnitFamLaunch3D.unitFam hUM`
  to a.e. cap launch `(z, lam, θ)` via the smooth 6D-to-6D cylindrical launch diffeomorphism
  `L̃₀ (z, (lam, θ, s)) = (Ψ z, s • uvec c z lam θ)`, Fubini in `s`, `ChordLaunchTransfer3D`,
  `CapFieldBdry3D.inner_symPair_frameRead`, and `LocalInjectivity3D.BF_conj`.
* `nForm_of_hasClamp` & `capFamAndNForm_of_curved`: packages
  `CapCoverTrueFam3D.capHasClamp_of_curved` with `ae_BF_eq_zero_of_chordNull` and
  `NormalKernelCoVAE` to discharge `ηfam`, `fam`, `fam_true`, and `nForm` simultaneously for every
  `m : Fin 4 → ℝ`.

No mathematical novelty is claimed; this formalizes the ray-transform transfer step of
Stefanov–Uhlmann–Vasy (J. Anal. Math. 136 (2018), arXiv:1410.5145).
-/

@[expose] public section

set_option autoImplicit false

open Set Filter Topology Real MeasureTheory Metric
open scoped ENNReal InnerProductSpace ContDiff

noncomputable section

namespace MathlibExt.Analysis.Scattering.CapCoverNForm3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 Sym6 ScatChart CurveFamily symPair toSym6
  unsym inner_toSym6)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (Form3D Ψ Φ xc ρc s₀ x₀ e frame scale
  region contDiff_Ψ contDiff_frame contDiff_xc fderiv_Ψ_injective)
open MathlibExt.Analysis.Scattering.CapToEuclid3D (capH isOpen_capH isInvPair_cap Ψ_mem_capH
  chrMap)
open MathlibExt.Analysis.Scattering.LocalInjectivity3D (ChartClass ChartAt TrueFam rayI conjDown
  BF_conj)
open MathlibExt.Analysis.Scattering.GeneralFamily3D (AmbientGeo HasClamp gl gv uvec launchW good
  famG trueFam_famG famG_geodesic_interval sum_velf σf σ'f γf velf γf_eq cd cd_spec
  mem_capH_of_height)
open MathlibExt.Analysis.Scattering.TrueFamFamilyCore3D (clamp_eq_self clampK_eq_one)
open MathlibExt.Analysis.Scattering.UnitFamChr3D (UnitMetric)
open MathlibExt.Analysis.Scattering.AmbientGeoUnit3D (ambientGeo spd spd_pos)
open MathlibExt.Analysis.Scattering.UnitFamLaunch3D (unitFam unitFam_isGGeodesicOn)
open MathlibExt.Analysis.Scattering.CapFieldBdry3D (symBil symBil_apply frameRead capRead
  inner_symPair_frameRead)
open MathlibExt.Analysis.Scattering.ChordLaunchTransfer3D (map_restrict_absolutelyContinuous
  ae_comp_of_map_ac integral_reparam_eq)
open MathlibExt.Analysis.Scattering.ShellConvexExtension3D (sphereForm)
open MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D (L2Loc ShellData ShellReg ChordNull
  NormalKernelCoVAE)
open MathlibExt.Analysis.Scattering.TensorLayerStripping3D (Omega)
open MathlibExt.Analysis.Scattering.UCOnTau3D (shellXt)
open MathlibExt.Analysis.Scattering.ShellClassBridge3D (ShellScalings shellCollar)
open MathlibExt.Analysis.Scattering.TauChartFamily3D (sphereMarg)
open MathlibExt.Analysis.Scattering.CapCoverTrueFam3D (riccati_escape exists_global_upper_and_chr
  ambientGeo_energy_const xc_Φ_eq famOfClamp famOfClamp_eq_famG trueFam_famOfClamp
  capHasClamp_of_curved)

/-! ## Section 1: Algebraic, weight, and compactness preliminaries -/

section Prelims

/-- Pointwise identity `⟪symPair v, s⟫_ℂ = symBil s v v`. -/
lemma inner_symPair_eq_symBil (s : Sym6) (v : E3) :
    ⟪symPair v, s⟫_ℂ = symBil s v v := by
  rw [symPair, inner_toSym6 _ (fun i j => by rw [mul_comm]), symBil_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.conj_ofReal, Complex.real_smul]

/-- For `F > 0` and any exponent `r : ℝ`, the boundary weight `e^{-2F/x} x^{2r - 4}` is uniformly
bounded on `(0, Xmax]`. -/
lemma exp_neg_div_mul_rpow_le {F r Xmax : ℝ} (hF : 0 < F) :
    ∃ C ≥ 0, ∀ x, 0 < x → x ≤ Xmax → rexp (-2 * F / x) * x ^ (2 * r - 4) ≤ C := by
  obtain ⟨k, hk⟩ := exists_nat_ge (4 - 2 * r)
  set C₁ : ℝ := (k.factorial : ℝ) / (2 * F) ^ k
  set C₂ : ℝ := max 1 (Xmax ^ (2 * r - 4))
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := le_trans zero_le_one (le_max_left _ _)
  refine ⟨max C₁ C₂, le_trans hC₁ (le_max_left _ _), fun x hx0 hxX => ?_⟩
  rcases le_or_gt x 1 with hx1 | hx1
  · have hpow : x ^ (2 * r - 4) ≤ x ^ (-(k : ℝ)) := by
      have hexp : -(k : ℝ) ≤ 2 * r - 4 := by linarith
      exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hexp
    have hfac : (2 * F / x) ^ k / (k.factorial : ℝ) ≤ rexp (2 * F / x) :=
      Real.pow_div_factorial_le_exp (2 * F / x) (by positivity) k
    have hexp_inv : rexp (-2 * F / x) = (rexp (2 * F / x))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have h2F_pos : 0 < (2 * F / x) ^ k := by positivity
    have h1 : rexp (-2 * F / x) * (2 * F / x) ^ k ≤ (k.factorial : ℝ) := by
      rw [hexp_inv, inv_mul_le_iff₀ (Real.exp_pos _)]
      exact (div_le_iff₀ hfac_pos).1 hfac
    have h2 : x ^ (-(k : ℝ)) = (x ^ k)⁻¹ := by
      rw [Real.rpow_neg hx0.le, Real.rpow_natCast]
    have h3 : rexp (-2 * F / x) * (x ^ k)⁻¹ ≤ C₁ := by
      rw [show C₁ = (k.factorial : ℝ) / (2 * F) ^ k from rfl, le_div_iff₀ (by positivity)]
      have heq : rexp (-2 * F / x) * (x ^ k)⁻¹ * (2 * F) ^ k =
          rexp (-2 * F / x) * (2 * F / x) ^ k := by
        rw [div_pow, div_eq_mul_inv]; ring
      linarith
    calc rexp (-2 * F / x) * x ^ (2 * r - 4)
        ≤ rexp (-2 * F / x) * x ^ (-(k : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ = rexp (-2 * F / x) * (x ^ k)⁻¹ := by rw [h2]
      _ ≤ C₁ := h3
      _ ≤ max C₁ C₂ := le_max_left _ _
  · have he1 : rexp (-2 * F / x) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hx0.le)
    have hxr : x ^ (2 * r - 4) ≤ C₂ := by
      rcases le_or_gt 0 (2 * r - 4) with hr | hr
      · exact (Real.rpow_le_rpow hx0.le hxX hr).trans (le_max_right _ _)
      · have : x ^ (2 * r - 4) ≤ 1 ^ (2 * r - 4) :=
          Real.rpow_le_rpow_of_nonpos zero_lt_one hx1.le hr.le
        rw [Real.one_rpow] at this
        exact this.trans (le_max_left _ _)
    calc rexp (-2 * F / x) * x ^ (2 * r - 4)
        ≤ 1 * x ^ (2 * r - 4) :=
          mul_le_mul_of_nonneg_right he1 (Real.rpow_nonneg hx0.le _)
      _ = x ^ (2 * r - 4) := one_mul _
      _ ≤ C₂ := hxr
      _ ≤ max C₁ C₂ := le_max_right _ _

/-- Under the cap-hemisphere condition `(r + l₂ η)² < s₀² + d² r²`, the cap region `c.ch.region`
lies inside a compact subset `Kcap` of `E3`. -/
lemma region_subset_compact_of_cap {K : ChartClass} (c : ChartAt K)
    (hρ : (c.rr + K.l₂ * c.η) ^ 2 < s₀ c.rr c.d c.η ^ 2 + c.d ^ 2 * c.rr ^ 2) :
    ∃ Kcap : Set E3, IsCompact Kcap ∧ c.ch.region ⊆ Kcap := by
  set ρ := c.rr + K.l₂ * c.η
  set s0 := s₀ c.rr c.d c.η
  set p := c.d • x₀ c.O c.rr
  have hr : 0 < c.rr := K.rlo_pos.trans_le c.mem.rr_mem.1
  have hd : 0 < c.d := K.dlo_pos.trans_le c.mem.d_mem.1
  have hs0 : 0 < s0 := c.s₀_pos
  have hρ0 : 0 ≤ ρ := by have := K.l₂_pos; have := c.η_pos; positivity
  set Keuc : Set E3 := Metric.closedBall (0 : E3) ρ ∩ {q | s0 ≤ ‖q + p‖}
  have hKeuc_comp : IsCompact Keuc :=
    (isCompact_closedBall (0 : E3) ρ).inter_right
      (isClosed_le continuous_const (continuous_id.add continuous_const).norm)
  -- Shrink `s0` slightly to `slo < s0` while preserving `ρ² < slo² + d² r²`
  set A := max 0 (ρ ^ 2 - c.d ^ 2 * c.rr ^ 2)
  have hA_lt : A < s0 ^ 2 := max_lt (sq_pos_of_pos hs0) (by linarith)
  have hsqA_lt : √A < s0 := by
    rw [← Real.sqrt_sq hs0.le]
    exact Real.sqrt_lt_sqrt (le_max_left _ _) hA_lt
  set slo := (s0 + √A) / 2 with hslo_def
  have hslo_pos : 0 < slo := by have := Real.sqrt_nonneg A; linarith [hslo_def]
  have hslo_lt : slo < s0 := by linarith [hslo_def, hsqA_lt]
  have hρ_lt_slo : ρ ^ 2 < slo ^ 2 + c.d ^ 2 * c.rr ^ 2 := by
    have h1 : √A < slo := by linarith [hslo_def, hsqA_lt]
    have h2 : A < slo ^ 2 := by
      have := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg A) two_ne_zero
      rwa [Real.sq_sqrt (le_max_left _ _)] at this
    have h3 : ρ ^ 2 - c.d ^ 2 * c.rr ^ 2 ≤ A := le_max_right _ _
    linarith
  have hKeuc_sub : Keuc ⊆ capH c.O c.rr c.d := by
    intro q hq
    set ρ' := √(slo ^ 2 + c.d ^ 2 * c.rr ^ 2)
    have hρ'sq : ρ' ^ 2 = slo ^ 2 + c.d ^ 2 * c.rr ^ 2 := Real.sq_sqrt (by positivity)
    have hρlt : ρ < ρ' := by
      rw [← Real.sqrt_sq hρ0]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hρ_lt_slo
    have hqρ : ‖q‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hq.1
    exact mem_capH_of_height hr.le hd.le hslo_pos.le hρ'sq.le (hqρ.trans_lt hρlt)
      (hslo_lt.trans_le hq.2)
  have hΦc : ContinuousOn (Φ c.O c.rr c.d c.η) Keuc :=
    ((isInvPair_cap hs0).smooth_inv.continuousOn).mono hKeuc_sub
  refine ⟨Φ c.O c.rr c.d c.η '' Keuc, hKeuc_comp.image_of_continuousOn hΦc, fun z hz => ?_⟩
  refine ⟨Ψ c.O c.rr c.d c.η z, ⟨?_, ?_⟩, (isInvPair_cap hs0).left z⟩
  · simpa [Metric.mem_closedBall, dist_zero_right] using hz.2.le
  · change s0 ≤ ‖Ψ c.O c.rr c.d c.η z + p‖
    rw [PolarCapScatChart3D.norm_Ψ_add hs0,
      PolarCapScatChart3D.ρc_eq (r := c.rr) (d := c.d) (η := c.η) z]
    linarith [hz.1]

/-- For `c.η ≤ min (K.rlo / 2) (K.dlo * K.rlo / (4 + 2 * K.l₂ + K.l₂ ^ 2))`, the cap-hemisphere
inequality `(c.rr + K.l₂ * c.η)² < s₀² + c.d² c.rr²` holds. -/
lemma rho_sq_lt_cap_of_le {K : ChartClass} (c : ChartAt K)
    (hηr2 : c.η ≤ K.rlo / 2)
    (hηcap : c.η ≤ K.dlo * K.rlo / (4 + 2 * K.l₂ + K.l₂ ^ 2)) :
    (c.rr + K.l₂ * c.η) ^ 2 < s₀ c.rr c.d c.η ^ 2 + c.d ^ 2 * c.rr ^ 2 := by
  have hrlo : 0 < K.rlo := K.rlo_pos
  have hdlo : 0 < K.dlo := K.dlo_pos
  have hl₂ : 0 < K.l₂ := K.l₂_pos
  have hr_lo : K.rlo ≤ c.rr := c.mem.rr_mem.1
  have hd_lo : K.dlo ≤ c.d := c.mem.d_mem.1
  have hd_pos : 0 < c.d := hdlo.trans_le hd_lo
  have hd_le1 : c.d ≤ 1 := c.mem.d_mem.2.trans K.dhi_le_one
  have hr_pos : 0 < c.rr := hrlo.trans_le hr_lo
  have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 + 2 * K.l₂ + K.l₂ ^ 2)).1 hηcap
  have h2 : K.l₂ ^ 2 * c.η ^ 2 ≤ K.l₂ ^ 2 * c.rr * c.η := by
    have hηr : c.η ≤ c.rr := by linarith only [hηr2, hr_lo, hrlo]
    have hmul := mul_le_mul_of_nonneg_left hηr (mul_nonneg (sq_nonneg K.l₂) c.η_pos.le)
    linarith only [hmul]
  have h3 : (4 + 2 * K.l₂ + K.l₂ ^ 2) * c.η ≤ c.d * c.rr := by
    have h3' := h1.trans (mul_le_mul hd_lo hr_lo hrlo.le hd_pos.le)
    linarith only [h3']
  have h5 : (4 + 2 * K.l₂ + K.l₂ ^ 2) * c.rr * c.η ≤ c.d * c.rr ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h3 hr_pos.le
    linarith only [hmul]
  have h4 : 2 * (1 + c.d + K.l₂) * c.rr * c.η + K.l₂ ^ 2 * c.η ^ 2 ≤
      (4 + 2 * K.l₂ + K.l₂ ^ 2) * c.rr * c.η := by
    have hle : 2 * (1 + c.d + K.l₂) ≤ 4 + 2 * K.l₂ := by linarith only [hd_le1]
    have hmul := mul_le_mul_of_nonneg_right hle (mul_nonneg hr_pos.le c.η_pos.le)
    linarith only [hmul, h2]
  have h6 : 0 < c.d * c.rr ^ 2 := by positivity
  have hexp : s₀ c.rr c.d c.η ^ 2 + c.d ^ 2 * c.rr ^ 2 - (c.rr + K.l₂ * c.η) ^ 2 =
      2 * c.d * c.rr ^ 2 + 2 * c.d ^ 2 * c.rr ^ 2 + c.η ^ 2 -
      (2 * (1 + c.d + K.l₂) * c.rr * c.η + K.l₂ ^ 2 * c.η ^ 2) := by
    simp only [s₀]; ring
  have hsq1 : 0 ≤ 2 * c.d ^ 2 * c.rr ^ 2 := by positivity
  have hsq2 : 0 ≤ c.η ^ 2 := sq_nonneg c.η
  linarith only [hexp, h4, h5, h6, hsq1, hsq2]

end Prelims

/-! ## Section 2: `AEStronglyMeasurable (capRead c g)` and `MemLp` of `conjDown` -/

section MeasMemLp

/-- `g` with `ShellReg Mset g` and `g = 0` a.e. off `Mset` belongs to `L²(volume)` globally. -/
lemma memLp_global_of_shellReg {Mset : Set E3} {g : E3 → Sym6} (hreg : ShellReg Mset g)
    (h0 : ∀ᵐ z ∂volume, z ∉ Mset → g z = 0) : MemLp g 2 volume := by
  have hle : eLpNorm g 2 volume ≤ eLpNorm g 2 (volume.restrict Mset) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hreg.1,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hreg.1.restrict]
    simp only [ENNReal.toReal_ofNat]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    calc ∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) ∂volume
        = ∫⁻ z, Mset.indicator (fun y => ‖g y‖ₑ ^ (2 : ℝ)) z ∂volume := by
          refine lintegral_congr_ae ?_
          filter_upwards [h0] with z hz
          by_cases hM : z ∈ Mset
          · simp [Set.indicator_of_mem hM]
          · simp [Set.indicator_of_notMem hM, hz hM]
      _ ≤ ∫⁻ z in Mset, ‖g z‖ₑ ^ (2 : ℝ) ∂volume := lintegral_indicator_le _ _
  exact lt_of_le_of_lt hle hreg.2.eLpNorm_lt_top

/-- `g ∘ Ψ` is `L²_loc` on all of `E3`. -/
lemma l2Loc_comp_Ψ {O : E3 ≃ₗᵢ[ℝ] E3} {r d η : ℝ} (hs : 0 < s₀ r d η)
    {Mset : Set E3} {g : E3 → Sym6} (hreg : ShellReg Mset g)
    (h0 : ∀ᵐ z ∂volume, z ∉ Mset → g z = 0) :
    L2Loc univ (fun z => g (Ψ O r d η z)) := by
  have hgL2 : MemLp g 2 volume := memLp_global_of_shellReg hreg h0
  have hgLoc : L2Loc (capH O r d) g := fun K _ _ => hgL2.restrict K
  have hinv := isInvPair_cap (O := O) (r := r) (d := d) (η := η) hs
  have himg : Φ O r d η '' capH O r d = univ := by
    ext w
    simp only [mem_image, mem_univ, iff_true]
    exact ⟨Ψ O r d η w, Ψ_mem_capH hs w, hinv.left w⟩
  have hcomp := CapFieldBdry3D.L2Loc.comp_inv (U := capH O r d) (Ψ := Φ O r d η) (Φ := Ψ O r d η)
    isOpen_capH (hinv.smooth_inv.of_le (by norm_num))
    (fun q hq => hinv.right q hq)
    (contDiff_Ψ (n := 0)).continuous.continuousOn
    (by rw [himg]; exact isOpen_univ) hgLoc
  rwa [himg] at hcomp

/-- Uncurried `frameRead` as a function of `(p, s)` where `s = g (Ψ p)`. -/
def frameReadPair (O : E3 ≃ₗᵢ[ℝ] E3) (r d η : ℝ) (q : E3 × Sym6) : Sym6 :=
  toSym6 fun i j => symBil q.2 (fderiv ℝ (Ψ O r d η) q.1 (frame r d η q.1 i))
    (fderiv ℝ (Ψ O r d η) q.1 (frame r d η q.1 j))

/-- `frameReadPair` is continuous in `(p, s)`. -/
lemma continuous_frameRead_pair (O : E3 ≃ₗᵢ[ℝ] E3) (r d η : ℝ) (hs : 0 < s₀ r d η) :
    Continuous (frameReadPair O r d η) := by
  have hDΨ : Continuous fun p : E3 => fderiv ℝ (Ψ O r d η) p :=
    (contDiff_Ψ (O := O) (r := r) (d := d) (η := η) (n := 2)).continuous_fderiv (by norm_num)
  have hv : ∀ i : Fin 3, Continuous fun p : E3 => fderiv ℝ (Ψ O r d η) p (frame r d η p i) :=
    fun i => hDΨ.clm_apply (contDiff_frame (r := r) (d := d) (η := η) (n := 1) hs i).continuous
  have hentry : ∀ i j : Fin 3, Continuous fun q : E3 × Sym6 =>
      symBil q.2 (fderiv ℝ (Ψ O r d η) q.1 (frame r d η q.1 i))
        (fderiv ℝ (Ψ O r d η) q.1 (frame r d η q.1 j)) := by
    intro i j
    simp_rw [symBil_apply]
    have hterm : ∀ k l : Fin 3, Continuous fun q : E3 × Sym6 =>
        ((fderiv ℝ (Ψ O r d η) q.1 (frame r d η q.1 i)) k *
          (fderiv ℝ (Ψ O r d η) q.1 (frame r d η q.1 j)) l) • unsym q.2 k l := by
      intro k l
      have ha : Continuous fun q : E3 × Sym6 =>
          (fderiv ℝ (Ψ O r d η) q.1 (frame r d η q.1 i)) k :=
        (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).continuous.comp ((hv i).comp continuous_fst)
      have hb : Continuous fun q : E3 × Sym6 =>
          (fderiv ℝ (Ψ O r d η) q.1 (frame r d η q.1 j)) l :=
        (EuclideanSpace.proj l : E3 →L[ℝ] ℝ).continuous.comp ((hv j).comp continuous_fst)
      have hu : Continuous fun q : E3 × Sym6 => unsym q.2 k l := by
        fin_cases k <;> fin_cases l <;> simp only [unsym] <;>
          first
          | exact ((EuclideanSpace.proj _ : Sym6 →L[ℂ] ℂ).continuous.comp
              continuous_snd).div_const _
          | exact (EuclideanSpace.proj _ : Sym6 →L[ℂ] ℂ).continuous.comp continuous_snd
      exact (ha.mul hb).smul hu
    simp_rw [Fin.sum_univ_three]
    exact (((hterm 0 0).add (hterm 0 1)).add (hterm 0 2)).add
      (((hterm 1 0).add (hterm 1 1)).add (hterm 1 2)) |>.add
      (((hterm 2 0).add (hterm 2 1)).add (hterm 2 2))
  exact ChordNullSubCore3D.continuous_toSym6.comp
    (continuous_pi fun i => continuous_pi fun j => hentry i j)

/-- Pointwise norm bound `‖frameRead g p‖ ≤ C * ‖g (Ψ p)‖` on a compact set `Kcap`. -/
lemma exists_frameRead_norm_bound (O : E3 ≃ₗᵢ[ℝ] E3) (r d η : ℝ) (hs : 0 < s₀ r d η)
    {Kcap : Set E3} (hK : IsCompact Kcap) :
    ∃ Cf ≥ 0, ∀ (g : E3 → Sym6), ∀ p ∈ Kcap,
      ‖frameRead O r d η g p‖ ≤ Cf * ‖g (Ψ O r d η p)‖ := by
  have hDΨ : Continuous fun p : E3 => fderiv ℝ (Ψ O r d η) p :=
    (contDiff_Ψ (O := O) (r := r) (d := d) (η := η) (n := 2)).continuous_fderiv (by norm_num)
  have hci : ∀ i : Fin 3, Continuous fun p : E3 =>
      ‖fderiv ℝ (Ψ O r d η) p (frame r d η p i)‖ := fun i =>
    (hDΨ.clm_apply (contDiff_frame (r := r) (d := d) (η := η) (n := 1) hs i).continuous).norm
  have hcont : Continuous fun p : E3 =>
      ∑ i : Fin 3, ‖fderiv ℝ (Ψ O r d η) p (frame r d η p i)‖ := by
    simp_rw [Fin.sum_univ_three]
    exact ((hci 0).add (hci 1)).add (hci 2)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  set M₀ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  refine ⟨108 * M₀ ^ 2, by positivity, fun g p hp => ?_⟩
  have hvi : ∀ i : Fin 3, ‖fderiv ℝ (Ψ O r d η) p (frame r d η p i)‖ ≤ M₀ := by
    intro i
    have hsum := hM p hp
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg _)] at hsum
    have hle : ‖fderiv ℝ (Ψ O r d η) p (frame r d η p i)‖ ≤
        ∑ j : Fin 3, ‖fderiv ℝ (Ψ O r d η) p (frame r d η p j)‖ :=
      Finset.single_le_sum (f := fun j : Fin 3 => ‖fderiv ℝ (Ψ O r d η) p (frame r d η p j)‖)
        (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    exact hle.trans (hsum.trans (le_max_left _ _))
  have hunsym : ∀ k l : Fin 3, ‖unsym (g (Ψ O r d η p)) k l‖ ≤ ‖g (Ψ O r d η p)‖ := by
    intro k l
    have hsqrt2 : (1 : ℝ) ≤ √2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hcoord : ∀ idx : Fin 6, ‖g (Ψ O r d η p) idx‖ ≤ ‖g (Ψ O r d η p)‖ :=
      fun idx => PiLp.norm_apply_le _ idx
    have hdiv : ∀ idx : Fin 6, ‖g (Ψ O r d η p) idx / ((√2 : ℝ) : ℂ)‖ ≤ ‖g (Ψ O r d η p)‖ := by
      intro idx
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact (div_le_self (norm_nonneg _) hsqrt2).trans (hcoord idx)
    fin_cases k <;> fin_cases l <;> simp only [unsym]
    · exact hcoord 0
    · exact hdiv 3
    · exact hdiv 4
    · exact hdiv 3
    · exact hcoord 1
    · exact hdiv 5
    · exact hdiv 4
    · exact hdiv 5
    · exact hcoord 2
  have hbil : ∀ i j : Fin 3,
      ‖symBil (g (Ψ O r d η p)) (fderiv ℝ (Ψ O r d η) p (frame r d η p i))
        (fderiv ℝ (Ψ O r d η) p (frame r d η p j))‖ ≤ 9 * M₀ ^ 2 * ‖g (Ψ O r d η p)‖ := by
    intro i j
    rw [symBil_apply]
    set a := fderiv ℝ (Ψ O r d η) p (frame r d η p i)
    set b := fderiv ℝ (Ψ O r d η) p (frame r d η p j)
    have hterm : ∀ k l : Fin 3, ‖(a k * b l) • unsym (g (Ψ O r d η p)) k l‖ ≤
        M₀ ^ 2 * ‖g (Ψ O r d η p)‖ := by
      intro k l
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have ha : |a k| ≤ M₀ := (PiLp.norm_apply_le a k).trans (hvi i)
      have hb : |b l| ≤ M₀ := (PiLp.norm_apply_le b l).trans (hvi j)
      calc |a k| * |b l| * ‖unsym (g (Ψ O r d η p)) k l‖
          ≤ M₀ * M₀ * ‖g (Ψ O r d η p)‖ :=
            mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hM₀) (hunsym k l) (norm_nonneg _)
              (by positivity)
        _ = M₀ ^ 2 * ‖g (Ψ O r d η p)‖ := by ring
    calc ‖∑ k : Fin 3, ∑ l : Fin 3, (a k * b l) • unsym (g (Ψ O r d η p)) k l‖
        ≤ ∑ k : Fin 3, ‖∑ l : Fin 3, (a k * b l) • unsym (g (Ψ O r d η p)) k l‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k : Fin 3, ∑ l : Fin 3, ‖(a k * b l) • unsym (g (Ψ O r d η p)) k l‖ :=
          Finset.sum_le_sum fun k _ => norm_sum_le _ _
      _ ≤ ∑ _k : Fin 3, ∑ _l : Fin 3, M₀ ^ 2 * ‖g (Ψ O r d η p)‖ :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hterm k l
      _ = 9 * M₀ ^ 2 * ‖g (Ψ O r d η p)‖ := by simp; ring
  have hfr_le : ∀ k : Fin 6, ‖frameRead O r d η g p k‖ ≤ 18 * M₀ ^ 2 * ‖g (Ψ O r d η p)‖ := by
    intro k
    have hcn : 0 ≤ ScatTensorDefs3D.symCoef k := by
      fin_cases k <;> simp [ScatTensorDefs3D.symCoef]
    have hcoef : ScatTensorDefs3D.symCoef k ≤ 2 := by
      have h2 : √2 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      fin_cases k <;> simp [ScatTensorDefs3D.symCoef, h2]
    change ‖((ScatTensorDefs3D.symCoef k : ℝ) : ℂ) *
        symBil (g (Ψ O r d η p))
          (fderiv ℝ (Ψ O r d η) p (frame r d η p (ScatTensorDefs3D.symIdx k).1))
          (fderiv ℝ (Ψ O r d η) p (frame r d η p (ScatTensorDefs3D.symIdx k).2))‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcn]
    calc ScatTensorDefs3D.symCoef k *
          ‖symBil (g (Ψ O r d η p))
            (fderiv ℝ (Ψ O r d η) p (frame r d η p (ScatTensorDefs3D.symIdx k).1))
            (fderiv ℝ (Ψ O r d η) p (frame r d η p (ScatTensorDefs3D.symIdx k).2))‖
        ≤ 2 * (9 * M₀ ^ 2 * ‖g (Ψ O r d η p)‖) :=
          mul_le_mul hcoef (hbil _ _) (norm_nonneg _) (by norm_num)
      _ = 18 * M₀ ^ 2 * ‖g (Ψ O r d η p)‖ := by ring
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ∑ k : Fin 6, ‖frameRead O r d η g p k‖ ^ 2
      ≤ ∑ _k : Fin 6, (18 * M₀ ^ 2 * ‖g (Ψ O r d η p)‖) ^ 2 :=
        Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hfr_le k) 2
    _ = 6 * (18 * M₀ ^ 2 * ‖g (Ψ O r d η p)‖) ^ 2 := by simp
    _ ≤ (108 * M₀ ^ 2 * ‖g (Ψ O r d η p)‖) ^ 2 := by
        have hnn : 0 ≤ (M₀ ^ 2 * ‖g (Ψ O r d η p)‖) ^ 2 := sq_nonneg _
        nlinarith

/-- **`capRead c g` is a.e. strongly measurable** on `E3`. -/
theorem aestronglyMeasurable_capRead {K : ChartClass} (c : ChartAt K)
    {Mset : Set E3} {g : E3 → Sym6} (hreg : ShellReg Mset g)
    (h0 : ∀ᵐ z ∂volume, z ∉ Mset → g z = 0) :
    AEStronglyMeasurable (capRead c g) volume := by
  have hloc := l2Loc_comp_Ψ (O := c.O) (r := c.rr) (d := c.d) (η := c.η) c.s₀_pos hreg h0
  have huniv : (⋃ n : ℕ, Metric.closedBall (0 : E3) (n : ℝ)) = univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true, Metric.mem_closedBall, dist_zero_right]
    exact exists_nat_ge ‖x‖
  have hgΨ : AEStronglyMeasurable (fun z => g (Ψ c.O c.rr c.d c.η z)) volume := by
    rw [← Measure.restrict_univ (μ := (volume : Measure E3)), ← huniv,
      aestronglyMeasurable_iUnion_iff]
    exact fun n => (hloc (Metric.closedBall 0 (n : ℝ)) (isCompact_closedBall _ _)
      (subset_univ _)).aestronglyMeasurable
  have hfr_eq : frameRead c.O c.rr c.d c.η g =
      fun z => frameReadPair c.O c.rr c.d c.η (z, g (Ψ c.O c.rr c.d c.η z)) := rfl
  have hfr : AEStronglyMeasurable (frameRead c.O c.rr c.d c.η g) volume := by
    rw [hfr_eq]
    exact (continuous_frameRead_pair c.O c.rr c.d c.η c.s₀_pos).comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk hgΨ)
  have hM : MeasurableSet c.M :=
    (isClosed_le (contDiff_Ψ (n := 0)).continuous.norm continuous_const).measurableSet
  rw [capRead]
  exact hfr.indicator (hM.inter c.ch.isOpen_region.measurableSet)

/-- **`conjDown c.ch F (capRead c g)` is in `L²(c.ch.measureF K.r)`** for every `F > 0`, provided
the cap hemisphere condition holds. -/
theorem memLp_conjDown_capRead {K : ChartClass} (c : ChartAt K)
    (hρ : (c.rr + K.l₂ * c.η) ^ 2 < s₀ c.rr c.d c.η ^ 2 + c.d ^ 2 * c.rr ^ 2)
    {Mset : Set E3} {g : E3 → Sym6} (hreg : ShellReg Mset g)
    (h0 : ∀ᵐ z ∂volume, z ∉ Mset → g z = 0) {F : ℝ} (hF : 0 < F) :
    MemLp (conjDown c.ch F (capRead c g)) 2 (c.ch.measureF K.r) := by
  have hasm_vol : AEStronglyMeasurable (conjDown c.ch F (capRead c g)) volume := by
    have hcr := aestronglyMeasurable_capRead c hreg h0
    have hexp : Measurable fun y : E3 => ((rexp (-F / c.ch.x y) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp
          (measurable_const.div (contDiff_xc (r := c.rr) (d := c.d) (η := c.η)
            (n := 0)).continuous.measurable))
    exact hexp.aestronglyMeasurable.smul hcr
  have hasm : AEStronglyMeasurable (conjDown c.ch F (capRead c g)) (c.ch.measureF K.r) :=
    hasm_vol.mono_ac (withDensity_absolutelyContinuous _ _)
  obtain ⟨Kcap, hKcomp, hKsub⟩ := region_subset_compact_of_cap c hρ
  obtain ⟨Cf, hCf0, hCf⟩ := exists_frameRead_norm_bound c.O c.rr c.d c.η c.s₀_pos hKcomp
  have hloc := l2Loc_comp_Ψ (O := c.O) (r := c.rr) (d := c.d) (η := c.η) c.s₀_pos hreg h0
  have hL2K : MemLp (fun z => g (Ψ c.O c.rr c.d c.η z)) 2 (volume.restrict Kcap) :=
    hloc Kcap hKcomp (subset_univ _)
  set Xmax := (1 + K.l₂) * c.η
  obtain ⟨Cw, hCw0, hCw⟩ := exp_neg_div_mul_rpow_le (r := K.r) (Xmax := Xmax) hF
  have hxc_le : ∀ z ∈ c.ch.region, xc c.rr c.d c.η z ≤ Xmax := by
    intro z hz
    have hp : ‖c.d • x₀ c.O c.rr‖ = c.d * c.rr := by
      have hr : 0 < c.rr := K.rlo_pos.trans_le c.mem.rr_mem.1
      have hd : 0 < c.d := K.dlo_pos.trans_le c.mem.d_mem.1
      simp only [norm_smul, PolarCapScatChart3D.norm_x₀ hr.le, Real.norm_of_nonneg hd.le]
    have htri : ‖Ψ c.O c.rr c.d c.η z + c.d • x₀ c.O c.rr‖ ≤
        ‖Ψ c.O c.rr c.d c.η z‖ + ‖c.d • x₀ c.O c.rr‖ := norm_add_le _ _
    rw [PolarCapScatChart3D.norm_Ψ_add c.s₀_pos,
      PolarCapScatChart3D.ρc_eq (r := c.rr) (d := c.d) (η := c.η) z, hp] at htri
    simp only [s₀, Xmax] at htri ⊢
    linarith [hz.2]
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hasm]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, one_div]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  rw [ScatChart.measureF, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    ((c.ch.measurable_dens K.r).coe_nnreal_ennreal)
    (Filter.Eventually.of_forall fun _ => ENNReal.coe_lt_top)]
  have hpt : ∀ z : E3, ((c.ch.dens K.r z : ℝ≥0∞) *
        ‖conjDown c.ch F (capRead c g) z‖ₑ ^ 2) ≤
      Kcap.indicator (fun y => ENNReal.ofReal (Cw * Cf ^ 2) *
        ‖g (Ψ c.O c.rr c.d c.η y)‖ₑ ^ 2) z := by
    intro z
    by_cases hz : z ∈ c.ch.region
    · rw [Set.indicator_of_mem (hKsub hz)]
      have hcr_le : ‖capRead c g z‖ ≤ Cf * ‖g (Ψ c.O c.rr c.d c.η z)‖ := by
        rw [capRead]
        by_cases hMz : z ∈ c.M
        · have hmem : z ∈ c.M ∩ c.ch.region := ⟨hMz, hz⟩
          rw [Set.indicator_of_mem hmem]; exact hCf g z (hKsub hz)
        · have hnot : z ∉ c.M ∩ c.ch.region := fun h => hMz h.1
          rw [Set.indicator_of_notMem hnot, norm_zero]; positivity
      have hcd_le : ‖conjDown c.ch F (capRead c g) z‖ ≤
          rexp (-F / xc c.rr c.d c.η z) * (Cf * ‖g (Ψ c.O c.rr c.d c.η z)‖) := by
        unfold conjDown
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left hcr_le (Real.exp_pos _).le
      have hsq : ‖conjDown c.ch F (capRead c g) z‖ ^ 2 ≤
          rexp (-2 * F / xc c.rr c.d c.η z) * Cf ^ 2 * ‖g (Ψ c.O c.rr c.d c.η z)‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hcd_le 2
        have h2 : (rexp (-F / xc c.rr c.d c.η z)) ^ 2 = rexp (-2 * F / xc c.rr c.d c.η z) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        calc ‖conjDown c.ch F (capRead c g) z‖ ^ 2
            ≤ (rexp (-F / xc c.rr c.d c.η z) * (Cf * ‖g (Ψ c.O c.rr c.d c.η z)‖)) ^ 2 := h1
          _ = (rexp (-F / xc c.rr c.d c.η z)) ^ 2 * Cf ^ 2 *
                ‖g (Ψ c.O c.rr c.d c.η z)‖ ^ 2 := by ring
          _ = _ := by rw [h2]
      have hdens : ((c.ch.dens K.r z : ℝ≥0∞)) =
          ENNReal.ofReal (xc c.rr c.d c.η z ^ (2 * K.r - 4)) := by
        change ENNReal.ofReal (c.ch.region.indicator (c.ch.weight K.r) z) = _
        rw [Set.indicator_of_mem hz]; rfl
      have hxpos : 0 < xc c.rr c.d c.η z := hz.1
      have hmul : xc c.rr c.d c.η z ^ (2 * K.r - 4) * ‖conjDown c.ch F (capRead c g) z‖ ^ 2 ≤
          Cw * Cf ^ 2 * ‖g (Ψ c.O c.rr c.d c.η z)‖ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hxpos.le (2 * K.r - 4))
        have h2 := hCw (xc c.rr c.d c.η z) hxpos (hxc_le z hz)
        have h3 := mul_le_mul_of_nonneg_right h2 (by positivity :
          0 ≤ Cf ^ 2 * ‖g (Ψ c.O c.rr c.d c.η z)‖ ^ 2)
        linarith
      rw [hdens, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hxpos.le _),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hmul
    · have hd0 : c.ch.dens K.r z = 0 := by simp [ScatChart.dens, Set.indicator_of_notMem hz]
      simp [hd0]
  have hfin : ∫⁻ z in Kcap, ‖g (Ψ c.O c.rr c.d c.η z)‖ₑ ^ 2 ∂volume < ⊤ := by
    have hlt := hL2K.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hL2K.aestronglyMeasurable] at hlt
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, one_div] at hlt
    by_contra htop
    have heq : ∫⁻ z in Kcap, ‖g (Ψ c.O c.rr c.d c.η z)‖ₑ ^ 2 ∂volume = ⊤ :=
      top_le_iff.1 (not_lt.1 htop)
    rw [heq, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
    exact lt_irrefl ⊤ hlt
  refine ne_of_lt ?_
  change ∫⁻ z, ((c.ch.dens K.r z : ℝ≥0∞) *
      ‖conjDown c.ch F (capRead c g) z‖ₑ ^ 2) ∂volume < ⊤
  calc ∫⁻ z, ((c.ch.dens K.r z : ℝ≥0∞) *
          ‖conjDown c.ch F (capRead c g) z‖ₑ ^ 2) ∂volume
      ≤ ∫⁻ z, Kcap.indicator (fun y => ENNReal.ofReal (Cw * Cf ^ 2) *
          ‖g (Ψ c.O c.rr c.d c.η y)‖ₑ ^ 2) z ∂volume := lintegral_mono hpt
    _ = ∫⁻ z in Kcap, ENNReal.ofReal (Cw * Cf ^ 2) *
          ‖g (Ψ c.O c.rr c.d c.η z)‖ₑ ^ 2 ∂volume :=
        lintegral_indicator hKcomp.measurableSet _
    _ = ENNReal.ofReal (Cw * Cf ^ 2) *
          ∫⁻ z in Kcap, ‖g (Ψ c.O c.rr c.d c.η z)‖ₑ ^ 2 ∂volume :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

end MeasMemLp

/-! ## Section 3: Time rescaling and full-ball chord extension -/

section ChordExtend

/-- **Time-rescaling uniqueness**: for `(p, s • u) ∈ hUM.sprayData.band`, the band
geodesic `hUM.γ (p, s • u)` is `(ambientGeo hUM).Y p u` at time `s * τ`. -/
theorem ambientGeo_eq_unitMetric {G : Form3D} {Rrest cG : ℝ} (hUM : UnitMetric G Rrest cG)
    {p u : E3} {s : ℝ} (hband : (p, s • u) ∈ hUM.sprayData.band) (τ : ℝ) :
    (ambientGeo hUM).Y p u (s * τ) = hUM.γ (p, s • u) τ ∧
      s • (ambientGeo hUM).Yd p u (s * τ) = hUM.vel (p, s • u) τ := by
  set f : ℝ → E3 × E3 := fun t =>
    ((ambientGeo hUM).Y p u (s * t), s • (ambientGeo hUM).Yd p u (s * t))
  set g : ℝ → E3 × E3 := fun t => hUM.sprayData.sflow t (p, s • u)
  have hf_band : ∀ t, f t ∈ hUM.sprayData.band := by
    intro t
    have hE := ambientGeo_energy_const hUM p u (s * t)
    change G (f t).1 (f t).2 (f t).2 ∈ Icc (1 / 4 : ℝ) 4
    have h1 : G (f t).1 (f t).2 (f t).2 = G p (s • u) (s • u) := by
      simp only [f, map_smul, smul_apply, smul_eq_mul, hE]
    rw [h1]
    exact hband
  have hf_deriv : ∀ t, HasDerivAt f (hUM.sprayData.spray (f t)) t := by
    intro t
    have hl : HasDerivAt (fun r => s * r) s t := by simpa using (hasDerivAt_id t).const_mul s
    have h1 : HasDerivAt (fun r => (ambientGeo hUM).Y p u (s * r))
        (s • (ambientGeo hUM).Yd p u (s * t)) t :=
      ((ambientGeo hUM).hasDerivAt_Y p u (s * t)).scomp t hl
    have h2 : HasDerivAt (fun r => s • (ambientGeo hUM).Yd p u (s * r))
        (-chrMap G ((ambientGeo hUM).Y p u (s * t)) (s • (ambientGeo hUM).Yd p u (s * t))
          (s • (ambientGeo hUM).Yd p u (s * t))) t := by
      have h2a := (((ambientGeo hUM).hasDerivAt_Yd p u (s * t)).scomp t hl).const_smul s
      refine h2a.congr_deriv ?_
      simp only [map_smul, smul_apply, smul_neg, smul_smul]
    have hρ1 : hUM.sprayData.ρ (hUM.sprayData.energy (f t)) = 1 :=
      hUM.sprayData.ρ_one _ (hf_band t)
    have hsp : hUM.sprayData.spray (f t) =
        (s • (ambientGeo hUM).Yd p u (s * t),
          -chrMap G ((ambientGeo hUM).Y p u (s * t)) (s • (ambientGeo hUM).Yd p u (s * t))
            (s • (ambientGeo hUM).Yd p u (s * t))) := by
      change hUM.sprayData.ρ (hUM.sprayData.energy (f t)) •
        ((f t).2, -chrMap G (f t).1 (f t).2 (f t).2) = _
      rw [hρ1, one_smul]
    rw [hsp]
    exact h1.prodMk h2
  have hg_deriv : ∀ t, HasDerivAt g (hUM.sprayData.spray (g t)) t :=
    hUM.sprayData.isGlobalFlow_sflow.hasDerivAt (p, s • u)
  have h0 : f 0 = g 0 := by
    simp only [f, g, mul_zero, (ambientGeo hUM).Y_zero, (ambientGeo hUM).Yd_zero,
      hUM.sprayData.isGlobalFlow_sflow.zero]
  have heq : f = g := UnitFamFlow3D.curve_unique hUM.sprayData.spray_lipschitz hf_deriv hg_deriv h0
  have hτ := congrFun heq τ
  exact ⟨congrArg Prod.fst hτ, congrArg Prod.snd hτ⟩

/-- Combining `hfull` on `[τlo, R]` with Euclidean `G = euclid3D` on `{‖z‖ ≥ R - 1}` removes the
upper radius ceiling `‖z‖ ≤ R`. -/
lemma sphereForm_ge_all {G : Form3D} {τlo R κf C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hfar : ∀ z : E3, R - 1 ≤ ‖z‖ → G z = OuterShellBoundaryRigidityConditional3D.euclid3D z)
    (hfull : ∀ z : E3, τlo ≤ ‖z‖ → ‖z‖ ≤ R → ∀ v : E3,
      κf * ‖v‖ ^ 2 - C₁ * inner ℝ z v ^ 2 ≤ sphereForm G z v) :
    ∀ z : E3, τlo ≤ ‖z‖ → ∀ v : E3,
      min κf 1 * ‖v‖ ^ 2 - C₁ * inner ℝ z v ^ 2 ≤ sphereForm G z v := by
  intro z hz v
  rcases le_or_gt ‖z‖ R with hzR | hzR
  · have h1 := hfull z hz hzR v
    have h2 : min κf 1 ≤ κf := min_le_left _ _
    nlinarith [sq_nonneg ‖v‖]
  · have hev : G =ᶠ[𝓝 z] OuterShellBoundaryRigidityConditional3D.euclid3D := by
      have hopen : IsOpen {y : E3 | R - 1 < ‖y‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds (show R - 1 < ‖z‖ by linarith)] with y hy
      exact hfar y hy.le
    have hchr : ShellGlobalChart3D.chrBil G z = 0 :=
      ShellConvexExtensionBuild3D.chrBil_of_eq_euclid hev
    have hsf : sphereForm G z v = ‖v‖ ^ 2 := by simp [sphereForm, hchr]
    rw [hsf]
    have h2 : min κf 1 ≤ 1 := min_le_right _ _
    nlinarith [sq_nonneg ‖v‖, sq_nonneg (inner ℝ z v)]

/-- **Non-return + escape from a non-negative first derivative**: if `f(0) = ρ² ≥ τlo²`,
`f'(0) ≥ 0`, and `f'' + (C₁/2)(f')² ≥ c₀ > 0` whenever `f ≥ τlo²`, then `f(t) ≥ ρ²` for ALL
`t ≥ 0` AND `f` exceeds any `M` at some `T ≥ 0`. -/
lemma nonreturn_and_escape {f f' f'' : ℝ → ℝ} {ρ2 τ2 C₁ c₀ M : ℝ}
    (hτ2 : 0 ≤ τ2) (hτρ : τ2 ≤ ρ2) (hC₁ : 0 ≤ C₁) (hc₀ : 0 < c₀)
    (hf0 : f 0 = ρ2) (hf'0 : 0 ≤ f' 0)
    (hf : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t)
    (hf' : ∀ t, 0 ≤ t → HasDerivAt f' (f'' t) t)
    (hric : ∀ t, 0 ≤ t → τ2 ≤ f t → c₀ ≤ f'' t + C₁ / 2 * f' t ^ 2) :
    (∀ t, 0 ≤ t → ρ2 ≤ f t) ∧ ∃ T, 0 ≤ T ∧ M < f T := by
  set k := (C₁ + 1) / 2
  have hk : 0 < k := by positivity
  set h : ℝ → ℝ := fun t => f' t * rexp (k * (f t - ρ2))
  have hh_deriv : ∀ t, 0 ≤ t → HasDerivAt h
      ((f'' t + k * f' t ^ 2) * rexp (k * (f t - ρ2))) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => rexp (k * (f s - ρ2)))
        (k * f' t * rexp (k * (f t - ρ2))) t := by
      have ha := (((hf t ht).sub_const ρ2).const_mul k).exp
      refine ha.congr_deriv ?_; ring
    have h2 := (hf' t ht).mul h1
    refine h2.congr_deriv ?_; ring
  have hstay : ∀ t, 0 ≤ t → ρ2 ≤ f t := by
    by_contra hbad
    push Not at hbad
    obtain ⟨t₁, ht₁0, ht₁lt⟩ := hbad
    set S := {t : ℝ | 0 ≤ t ∧ f t < ρ2}
    have hSn : S.Nonempty := ⟨t₁, ht₁0, ht₁lt⟩
    have hSb : BddBelow S := ⟨0, fun _ ht => ht.1⟩
    set t₀ := sInf S
    have ht₀0 : 0 ≤ t₀ := le_csInf hSn fun _ ht => ht.1
    have hge_before : ∀ t ∈ Icc 0 t₀, ρ2 ≤ f t := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · by_contra hlt'
        rcases eq_or_lt_of_le ht₀0 with h0 | hpos
        · rw [← h0, hf0] at hlt'; exact hlt' le_rfl
        · have hopen' : {s | f s < ρ2} ∈ 𝓝 t₀ :=
            (hf t₀ ht₀0).continuousAt.preimage_mem_nhds (Iio_mem_nhds (not_le.1 hlt'))
          obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1 hopen'
          set s := max 0 (t₀ - δ / 2)
          have hs0 : 0 ≤ s := le_max_left _ _
          have hslt : s < t₀ := max_lt hpos (by linarith)
          have hdist : dist s t₀ < δ := by
            rw [Real.dist_eq, abs_of_neg (by linarith)]
            have : t₀ - δ / 2 ≤ s := le_max_right _ _
            linarith
          have hsS : s ∈ S := ⟨hs0, hδs hdist⟩
          exact (not_le.2 hslt) (csInf_le hSb hsS)
      · by_contra hlt'
        exact (not_le.2 hlt) (csInf_le hSb ⟨ht.1, not_le.1 hlt'⟩)
    have hmono_h : MonotoneOn h (Icc 0 t₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t₀)
        (fun s hs => (hh_deriv s hs.1).continuousAt.continuousWithinAt)
        (fun s hs => (hh_deriv s (interior_subset hs).1).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      have hs' := interior_subset hs
      rw [(hh_deriv s hs'.1).deriv]
      have h1 := hric s hs'.1 (hτρ.trans (hge_before s hs'))
      have h2 : c₀ ≤ f'' s + k * f' s ^ 2 := by
        have hle : C₁ / 2 ≤ k := by simp only [k]; linarith
        nlinarith [sq_nonneg (f' s)]
      exact mul_nonneg (by linarith) (Real.exp_pos _).le
    have hh0 : 0 ≤ h 0 := by
      simp only [h, hf0, sub_self, mul_zero, Real.exp_zero, mul_one]; exact hf'0
    have hht₀ : 0 ≤ h t₀ := hh0.trans (hmono_h ⟨le_rfl, ht₀0⟩ ⟨ht₀0, le_rfl⟩ ht₀0)
    have hf't₀ : 0 ≤ f' t₀ :=
      nonneg_of_mul_nonneg_left hht₀ (Real.exp_pos _)
    have hft₀ : f t₀ = ρ2 := by
      refine le_antisymm ?_ (hge_before t₀ ⟨ht₀0, le_rfl⟩)
      by_contra hgt
      have hopen : {s | ρ2 < f s} ∈ 𝓝 t₀ :=
        (hf t₀ ht₀0).continuousAt.preimage_mem_nhds (Ioi_mem_nhds (not_le.1 hgt))
      obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1 hopen
      obtain ⟨s, hsS, hslt⟩ := Real.lt_sInf_add_pos hSn hδ
      have hdist : dist s t₀ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (csInf_le hSb hsS))]
        linarith
      exact (not_lt.2 (hδs hdist).le) hsS.2
    -- At `t₀`, `f(t₀) = ρ2`, `f'(t₀) ≥ 0`, and `h'(t₀) > 0`, so `f > ρ2` on `(t₀, t₀ + δ)`!
    have hh't₀ : 0 < (f'' t₀ + k * f' t₀ ^ 2) * rexp (k * (f t₀ - ρ2)) := by
      have h1 := hric t₀ ht₀0 (hτρ.trans_eq hft₀.symm)
      have h2 : c₀ ≤ f'' t₀ + k * f' t₀ ^ 2 := by
        have hle : C₁ / 2 ≤ k := by simp only [k]; linarith
        nlinarith [sq_nonneg (f' t₀)]
      exact mul_pos (by linarith) (Real.exp_pos _)
    have hgt_h : ∀ᶠ s in 𝓝[>] t₀, h t₀ < h s := by
      have htend := (hh_deriv t₀ ht₀0).tendsto_slope_zero_right
      have hpos_ev := htend.eventually (Ioi_mem_nhds hh't₀)
      rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hpos_ev ⊢
      obtain ⟨δ, hδ, hδs⟩ := hpos_ev
      refine ⟨δ, hδ, fun s hs => ?_⟩
      have hst : 0 < s - t₀ := sub_pos.2 hs.2
      have hmem : s - t₀ ∈ Metric.ball (0 : ℝ) δ ∩ Ioi 0 := by
        refine ⟨?_, hst⟩
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hst]
        have := hs.1
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos hst] at this
        exact this
      have hsl : 0 < (s - t₀)⁻¹ * (h (t₀ + (s - t₀)) - h t₀) := by
        have h1 := hδs hmem
        simpa only [Set.mem_ofPred_eq, Set.mem_Ioi, smul_eq_mul] using h1
      have hts : t₀ + (s - t₀) = s := by ring
      rw [hts] at hsl
      have hdiff := (mul_pos_iff_of_pos_left (inv_pos.2 hst)).1 hsl
      change h t₀ < h s
      linarith
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hgt_h
    obtain ⟨δ, hδ, hδh⟩ := hgt_h
    have hf_gt : ∀ s ∈ Ioc t₀ (t₀ + δ / 2), ρ2 ≤ f s := by
      have hmono_f : MonotoneOn f (Icc t₀ (t₀ + δ / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun s hs => (hf s (ht₀0.trans hs.1)).continuousAt.continuousWithinAt)
          (fun s hs =>
            (hf s (ht₀0.trans (interior_subset hs).1)).differentiableAt.differentiableWithinAt) ?_
        intro s hs
        have hs' := interior_subset hs
        rw [(hf s (ht₀0.trans hs'.1)).deriv]
        have hst : t₀ < s := by
          rw [interior_Icc] at hs; exact hs.1
        have hball : s ∈ Metric.ball t₀ δ ∩ Ioi t₀ := by
          refine ⟨?_, hst⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hst)]
          linarith [hs'.2]
        have hhpos : 0 < h s := lt_of_le_of_lt hht₀ (hδh hball)
        exact (pos_of_mul_pos_left hhpos (Real.exp_pos _).le).le
      intro s hs
      rw [← hft₀]
      exact hmono_f ⟨le_rfl, by linarith⟩ ⟨hs.1.le, hs.2⟩ hs.1.le
    obtain ⟨s, hsS, hslt⟩ := Real.lt_sInf_add_pos hSn (half_pos hδ)
    have hge_s : t₀ ≤ s := csInf_le hSb hsS
    rcases eq_or_lt_of_le hge_s with rfl | hlt_s
    · exact absurd hsS.2 (by rw [hft₀]; exact lt_irrefl _)
    · exact (not_lt.2 (hf_gt s ⟨hlt_s, hslt.le⟩)) hsS.2
  refine ⟨hstay, ?_⟩
  exact riccati_escape hC₁ hc₀ (fun t ht => (hτ2.trans hτρ).trans (hstay t ht)) hf hf'
    (fun t ht => hric t ht (hτρ.trans (hstay t ht)))

/-- **Full-ball chord extension of any clamped cap geodesic**: given `z ∈ c.ch.region`,
`lam ∈ support K.χ`, and `hC : HasClamp c (ambientGeo hUMc)`, finds `a_R ≤ a' < 0 < b' ≤ b_R`
such that `R < ‖gl a_R‖`, `R < ‖gl b_R‖`, `(a', b') ⊆ (a, b)` where `[a, b]` is the clamp
interval, `‖gl t‖ < ρ` on `(a', b')`, and `ρ ≤ ‖gl t‖` on `Icc a_R b_R \ Ioo a' b'`. -/
theorem chord_extend_of_clamp {K : ChartClass} (c : ChartAt K)
    {Rrest cG τlo R κf C₁ : ℝ} (hUMc : UnitMetric c.G Rrest cG)
    (hG4 : ContDiff ℝ 4 c.G) (hτlo : 0 < τlo) (hκf : 0 < κf) (hC₁ : 0 ≤ C₁)
    (hfull_all : ∀ y : E3, τlo ≤ ‖y‖ → ∀ w : E3,
      κf * ‖w‖ ^ 2 - C₁ * inner ℝ y w ^ 2 ≤ sphereForm c.G y w)
    (hτ_le_ρ : τlo ≤ c.rr + K.l₂ * c.η)
    (hC : HasClamp c (ambientGeo hUMc))
    {z : E3} (hz : z ∈ c.ch.region) {lam θ : ℝ} (hlam : lam ∈ Function.support K.χ) :
    ∃ a_R a' b' b_R : ℝ, a_R ≤ a' ∧ a' < 0 ∧ 0 < b' ∧ b' ≤ b_R ∧
      (cd hC z lam θ).1 ≤ a' ∧ b' ≤ (cd hC z lam θ).2.1 ∧
      R < ‖gl c (ambientGeo hUMc) z lam θ a_R‖ ∧
      R < ‖gl c (ambientGeo hUMc) z lam θ b_R‖ ∧
      (∀ t ∈ Ioo a' b', ‖gl c (ambientGeo hUMc) z lam θ t‖ < c.rr + K.l₂ * c.η) ∧
      (∀ t, t ∉ Ioo a' b' →
        c.rr + K.l₂ * c.η ≤ ‖gl c (ambientGeo hUMc) z lam θ t‖) := by
  set A := ambientGeo hUMc
  set q := gl c A z lam θ
  set v := gv c A z lam θ
  set ρ := c.rr + K.l₂ * c.η
  have hρpos : 0 < ρ := hτlo.trans_le hτ_le_ρ
  have hxpos : 0 < xc c.rr c.d c.η z := hz.1
  have D := cd_spec hC hxpos.ne' lam θ
  set a := (cd hC z lam θ).1
  set b := (cd hC z lam θ).2.1
  -- Positive uniform speed lower bound `v₀ > 0` via energy conservation
  obtain ⟨B, hB, -, -, hGup, -⟩ := exists_global_upper_and_chr hUMc hG4
  have hu_ne : uvec c z lam θ ≠ 0 := by
    intro h0
    have hlw : launchW c z lam θ = 0 := fderiv_Ψ_injective c.s₀_pos z h0
    have h1 := GeneralFamily3D.frame_indep (c := c) hxpos.ne' _ hlw 1
    have h2 := GeneralFamily3D.frame_indep (c := c) hxpos.ne' _ hlw 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h1 h2
    have hsc := Real.cos_sq_add_sin_sq θ
    rw [h1, h2] at hsc; norm_num at hsc
  set E₀ := c.G (Ψ c.O c.rr c.d c.η z) (uvec c z lam θ) (uvec c z lam θ)
  have hE₀_pos : 0 < E₀ := hUMc.pos _ _ hu_ne
  set v₀ := √(E₀ / B)
  have hv₀_pos : 0 < v₀ := Real.sqrt_pos.2 (div_pos hE₀_pos hB)
  have hspd_lo : ∀ t, v₀ ≤ ‖v t‖ := by
    intro t
    have hE := ambientGeo_energy_const hUMc (Ψ c.O c.rr c.d c.η z) (uvec c z lam θ) t
    change c.G (q t) (v t) (v t) = E₀ at hE
    have hup := hGup (q t) (v t)
    have hdiv : E₀ / B ≤ ‖v t‖ ^ 2 := by rw [div_le_iff₀ hB]; linarith
    calc v₀ = √(E₀ / B) := rfl
      _ ≤ √(‖v t‖ ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = ‖v t‖ := Real.sqrt_sq (norm_nonneg _)
  -- On `[a, b]`, `xc (Φ (q t)) > 0` by connectedness, so `Φ (q t) ∉ region` forces `ρ ≤ ‖q t‖`
  have hxc_pos_ab : ∀ t ∈ Icc a b, 0 < xc c.rr c.d c.η (Φ c.O c.rr c.d c.η (q t)) := by
    have hc : ContinuousOn (fun t => xc c.rr c.d c.η (Φ c.O c.rr c.d c.η (q t))) (Icc a b) := by
      refine (contDiff_xc (n := 0)).continuous.continuousOn.comp
        (((isInvPair_cap c.s₀_pos).smooth_inv.continuousOn.comp
          (GeneralFamily3D.continuous_gl (c := c) (A := A) z lam θ).continuousOn
          fun t ht => (D.hgood t ⟨by linarith [ht.1, D.hδ], by linarith [ht.2, D.hδ]⟩).1))
        (mapsTo_univ _ _)
    intro t ht
    by_contra hle
    have hne := (D.hgood t ⟨by linarith [ht.1, D.hδ], by linarith [ht.2, D.hδ]⟩).2
    have hlt : xc c.rr c.d c.η (Φ c.O c.rr c.d c.η (q t)) < 0 := lt_of_le_of_ne (not_lt.1 hle) hne
    have h0val : xc c.rr c.d c.η (Φ c.O c.rr c.d c.η (q 0)) = xc c.rr c.d c.η z := by
      simp only [q, gl, A.Y_zero, (isInvPair_cap c.s₀_pos).left]
    have h0mem : (0 : ℝ) ∈ Icc a b := ⟨D.ha, D.hb⟩
    rcases le_total t 0 with ht0 | h0t
    · have hsub : Icc t 0 ⊆ Icc a b := fun s hs => ⟨ht.1.trans hs.1, hs.2.trans D.hb⟩
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht0 (hc.mono hsub)
        ⟨hlt.le, by rw [h0val]; exact hxpos.le⟩
      exact (D.hgood s ⟨by linarith [(hsub hs).1, D.hδ], by linarith [(hsub hs).2, D.hδ]⟩).2 hs0
    · have hsub : Icc 0 t ⊆ Icc a b := fun s hs => ⟨D.ha.trans hs.1, hs.2.trans ht.2⟩
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' h0t (hc.mono hsub)
        ⟨hlt.le, by rw [h0val]; exact hxpos.le⟩
      exact (D.hgood s ⟨by linarith [(hsub hs).1, D.hδ], by linarith [(hsub hs).2, D.hδ]⟩).2 hs0
  have hqb_ge : ρ ≤ ‖q b‖ := by
    have hnot := D.hout hlam b ⟨by linarith [D.ha, D.hb, D.hδ], by linarith [D.hδ]⟩
      (fun h => lt_irrefl b h.2)
    have hcap := (D.hgood b ⟨by linarith [D.ha, D.hb, D.hδ], by linarith [D.hδ]⟩).1
    have hxp := hxc_pos_ab b ⟨D.ha.trans D.hb, le_rfl⟩
    by_contra hlt
    apply hnot
    refine ⟨hxp, ?_⟩
    rw [(isInvPair_cap c.s₀_pos).right _ hcap]
    exact not_le.1 hlt
  have hqa_ge : ρ ≤ ‖q a‖ := by
    have hnot := D.hout hlam a ⟨by linarith [D.hδ], by linarith [D.ha, D.hb, D.hδ]⟩
      (fun h => lt_irrefl a h.1)
    have hcap := (D.hgood a ⟨by linarith [D.hδ], by linarith [D.ha, D.hb, D.hδ]⟩).1
    have hxp := hxc_pos_ab a ⟨le_rfl, D.ha.trans D.hb⟩
    by_contra hlt
    apply hnot
    refine ⟨hxp, ?_⟩
    rw [(isInvPair_cap c.s₀_pos).right _ hcap]
    exact not_le.1 hlt
  -- Helper for one half-direction `(q_dir, v_dir)` with `‖q_dir 0‖ < ρ ≤ ‖q_dir T‖`
  have hhalf : ∀ (qd vd : ℝ → E3) (T : ℝ), 0 ≤ T →
      (∀ t, HasDerivAt qd (vd t) t) →
      (∀ t, HasDerivAt vd (-chrMap c.G (qd t) (vd t) (vd t)) t) →
      (∀ t, v₀ ≤ ‖vd t‖) → ‖qd 0‖ < ρ → ρ ≤ ‖qd T‖ →
      ∃ t' t_R : ℝ, 0 < t' ∧ t' ≤ T ∧ t' ≤ t_R ∧ R < ‖qd t_R‖ ∧
        (∀ t ∈ Ico 0 t', ‖qd t‖ < ρ) ∧ (∀ t, t' ≤ t → ρ ≤ ‖qd t‖) := by
    intro qd vd T hT hqd hvd hvlo h0lt hTge
    have hcq : Continuous fun t => ‖qd t‖ :=
      (continuous_iff_continuousAt.2 fun t => (hqd t).continuousAt).norm
    set Z := {t : ℝ | 0 ≤ t ∧ ρ ≤ ‖qd t‖}
    have hZc : IsClosed Z :=
      (isClosed_le continuous_const continuous_id).inter (isClosed_le continuous_const hcq)
    have hZn : Z.Nonempty := ⟨T, hT, hTge⟩
    have hZb : BddBelow Z := ⟨0, fun _ ht => ht.1⟩
    set t' := sInf Z
    have ht'Z : t' ∈ Z := hZc.csInf_mem hZn hZb
    have ht'T : t' ≤ T := csInf_le hZb ⟨hT, hTge⟩
    have ht'0 : 0 < t' := lt_of_le_of_ne ht'Z.1 (fun h => by linarith [h ▸ ht'Z.2])
    have hbefore : ∀ t ∈ Ico 0 t', ‖qd t‖ < ρ := by
      intro t ht; by_contra hge
      exact (not_le.2 ht.2) (csInf_le hZb ⟨ht.1, not_lt.1 hge⟩)
    have ht'ρ : ‖qd t'‖ = ρ := by
      refine le_antisymm ?_ ht'Z.2
      exact le_of_tendsto (hcq.continuousAt.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [Ioo_mem_nhdsLT ht'0] with t ht; exact (hbefore t ⟨ht.1.le, ht.2⟩).le)
    -- Derivative of `‖qd (t' + s)‖²` at `s = 0` is `≥ 0` (approaching from `< ρ²` on `[0, t')`)
    set fd : ℝ → ℝ := fun s => ‖qd (t' + s)‖ ^ 2
    set fd' : ℝ → ℝ := fun s => 2 * inner ℝ (qd (t' + s)) (vd (t' + s))
    set fd'' : ℝ → ℝ := fun s => 2 * sphereForm c.G (qd (t' + s)) (vd (t' + s))
    have hfd : ∀ s, HasDerivAt fd (fd' s) s := by
      intro s
      have h1 : HasDerivAt (fun r => qd (t' + r)) (vd (t' + s)) s :=
        ((hqd (t' + s)).scomp s ((hasDerivAt_id s).const_add t')).congr_deriv (one_smul _ _)
      simpa [fd, fd', real_inner_comm] using h1.norm_sq
    have hfd' : ∀ s, HasDerivAt fd' (fd'' s) s := by
      intro s
      have h1 : HasDerivAt (fun r => qd (t' + r)) (vd (t' + s)) s :=
        ((hqd (t' + s)).scomp s ((hasDerivAt_id s).const_add t')).congr_deriv (one_smul _ _)
      have h2 : HasDerivAt (fun r => vd (t' + r))
          (-chrMap c.G (qd (t' + s)) (vd (t' + s)) (vd (t' + s))) s :=
        ((hvd (t' + s)).scomp s ((hasDerivAt_id s).const_add t')).congr_deriv (one_smul _ _)
      have h3 := (h1.inner ℝ h2).const_mul 2
      refine h3.congr_deriv ?_
      simp only [fd'', sphereForm, inner_neg_right, real_inner_self_eq_norm_sq,
        show chrMap c.G (qd (t' + s)) (vd (t' + s)) (vd (t' + s)) =
          ShellGlobalChart3D.chrBil c.G (qd (t' + s)) (vd (t' + s)) (vd (t' + s)) from rfl]
      ring
    have hfd'0 : 0 ≤ fd' 0 := by
      by_contra hneg
      have htend := (hfd 0).tendsto_slope_zero_left
      have hev := htend.eventually (Iio_mem_nhds (not_le.1 hneg))
      rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
      obtain ⟨δ, hδ, hδs⟩ := hev
      set s := -(min (δ / 2) (t' / 2))
      have hsneg : s < 0 := by simp only [s]; linarith [lt_min (half_pos hδ) (half_pos ht'0)]
      have hsball : s ∈ Metric.ball (0 : ℝ) δ ∩ Iio 0 := by
        refine ⟨?_, hsneg⟩
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_neg hsneg]
        simp only [s]; linarith [min_le_left (δ / 2) (t' / 2)]
      have hsl : s⁻¹ * (fd s - fd 0) < 0 := by
        simpa only [Set.mem_ofPred_eq, Set.mem_Iio, smul_eq_mul, zero_add] using hδs hsball
      have hnum : 0 < fd s - fd 0 := by
        have hinv : s⁻¹ < 0 := inv_lt_zero.2 hsneg
        nlinarith
      have ht's_mem : t' + s ∈ Ico 0 t' := by
        refine ⟨?_, by linarith⟩
        simp only [s]; linarith [min_le_right (δ / 2) (t' / 2)]
      have hlt' := hbefore (t' + s) ht's_mem
      have hsq_lt : fd s < fd 0 := by
        simp only [fd, add_zero, ht'ρ]
        exact pow_lt_pow_left₀ hlt' (norm_nonneg _) two_ne_zero
      linarith
    have hric_d : ∀ s, 0 ≤ s → τlo ^ 2 ≤ fd s →
        2 * κf * v₀ ^ 2 ≤ fd'' s + C₁ / 2 * fd' s ^ 2 := by
      intro s _ hτs
      have hqτ : τlo ≤ ‖qd (t' + s)‖ := by
        simp only [fd] at hτs
        nlinarith [norm_nonneg (qd (t' + s))]
      have hsf := hfull_all (qd (t' + s)) hqτ (vd (t' + s))
      have hv2 : v₀ ^ 2 ≤ ‖vd (t' + s)‖ ^ 2 := pow_le_pow_left₀ hv₀_pos.le (hvlo (t' + s)) 2
      simp only [fd'', fd']
      nlinarith
    obtain ⟨hstay, S, hS0, hSgt⟩ := nonreturn_and_escape (sq_nonneg τlo)
      (pow_le_pow_left₀ hτlo.le hτ_le_ρ 2) hC₁ (show 0 < 2 * κf * v₀ ^ 2 by positivity)
      (by simp only [fd, add_zero, ht'ρ]) hfd'0 (fun s _ => hfd s) (fun s _ => hfd' s)
      hric_d (M := (max R 0) ^ 2)
    refine ⟨t', t' + S, ht'0, ht'T, by linarith, ?_, hbefore, fun t ht => ?_⟩
    · have h1 : (max R 0) ^ 2 < ‖qd (t' + S)‖ ^ 2 := hSgt
      have h2 : max R 0 < ‖qd (t' + S)‖ := by
        nlinarith [norm_nonneg (qd (t' + S)), le_max_right R 0]
      exact (le_max_left R 0).trans_lt h2
    · have h1 := hstay (t - t') (sub_nonneg.2 ht)
      simp only [fd, add_sub_cancel] at h1
      nlinarith [norm_nonneg (qd t)]
  have hq0_lt : ‖q 0‖ < ρ := by simpa [q, gl, A.Y_zero] using hz.2
  obtain ⟨b', b_R, hb'0, hb'b, hb'R, hbR_gt, hlt_fwd, hge_fwd⟩ :=
    hhalf q v b D.hb (fun t => A.hasDerivAt_Y _ _ t) (fun t => A.hasDerivAt_Yd _ _ t)
      hspd_lo hq0_lt hqb_ge
  have hq_rev : ∀ t, HasDerivAt (fun s => q (-s)) (-v (-t)) t := fun t =>
    ((A.hasDerivAt_Y _ _ (-t)).scomp t (hasDerivAt_neg t)).congr_deriv
      (by simp only [v, gv, neg_smul, one_smul])
  have hv_rev : ∀ t, HasDerivAt (fun s => -v (-s))
      (-chrMap c.G (q (-t)) (-v (-t)) (-v (-t))) t := fun t => by
    have h1 := ((A.hasDerivAt_Yd (Ψ c.O c.rr c.d c.η z) (uvec c z lam θ) (-t)).scomp t
      (hasDerivAt_neg t)).neg
    refine h1.congr_deriv ?_
    simp only [map_neg, neg_apply, neg_neg, smul_neg, one_smul, neg_smul, q, v, gl, gv]
  obtain ⟨a'pos, a_Rpos, ha'0, ha'a, ha'R, haR_gt, hlt_bwd, hge_bwd⟩ :=
    hhalf (fun s => q (-s)) (fun s => -v (-s)) (-a) (neg_nonneg.2 D.ha) hq_rev hv_rev
      (fun t => by simpa using hspd_lo (-t)) (by simpa using hq0_lt) (by simpa using hqa_ge)
  refine ⟨-a_Rpos, -a'pos, b', b_R, by linarith, by linarith, hb'0, hb'R, by linarith, hb'b,
    haR_gt, hbR_gt, ?_, ?_⟩
  · intro t ht
    rcases le_or_gt 0 t with h0t | ht0
    · exact hlt_fwd t ⟨h0t, ht.2⟩
    · simpa using hlt_bwd (-t) ⟨by linarith, by linarith [ht.1]⟩
  · intro t hnot
    rcases le_or_gt t (-a'pos) with hle | hgt
    · simpa using hge_bwd (-t) (by linarith)
    · have hbs : b' ≤ t := by by_contra hlt; exact hnot ⟨hgt, not_le.1 hlt⟩
      exact hge_fwd t hbs

end ChordExtend

/-! ## Section 4: 6D-to-6D launch diffeomorphism and `BF = 0` a.e. -> `CapSplit.nForm` -/

section LaunchTransfer

/-- Cylindrical packing `((lam, θ), s) ↦ (lam, θ, s)` in `E3`. -/
def pack3 (q : (ℝ × ℝ) × ℝ) : E3 := WithLp.toLp 2 ![q.1.1, q.1.2, q.2]

lemma measurePreserving_pack3 : MeasurePreserving pack3 volume volume := by
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  have h2 := (volume_preserving_piFinTwo (fun _ => ℝ)).symm
  have h3 : MeasurePreserving (fun q : (ℝ × ℝ) × ℝ => (q.2, q.1)) volume volume :=
    Measure.measurePreserving_swap
  have h4 := ((MeasurePreserving.id (volume : Measure ℝ)).prod h2).comp h3
  have h5 := (PiLp.volume_preserving_toLp (Fin 3)).comp (h1.comp h4)
  have heq : pack3 = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm ∘
      Prod.map id (MeasurableEquiv.piFinTwo (fun _ => ℝ)).symm ∘
      fun q : (ℝ × ℝ) × ℝ => (q.2, q.1) := by
    funext q; ext i
    fin_cases i <;> rfl
  rw [heq]
  exact h5

/-- 6D packing `((z, (lam, θ)), s) ↦ (z, (lam, θ, s))`. -/
def pack6 (q : (E3 × ℝ × ℝ) × ℝ) : E3 × E3 := (q.1.1, pack3 (q.1.2, q.2))

lemma measurePreserving_pack6 : MeasurePreserving pack6 volume volume := by
  have h1 := MeasureTheory.measurePreserving_prodAssoc (volume : Measure E3)
    (volume : Measure (ℝ × ℝ)) (volume : Measure ℝ)
  have h2 := (MeasurePreserving.id (volume : Measure E3)).prod measurePreserving_pack3
  exact h2.comp h1

/-- Cylindrical velocity map `w = (lam, θ, s) ↦ (s * lam, s * cos θ, s * sin θ)`. -/
def cyl (w : E3) : E3 :=
  WithLp.toLp 2 ![w 2 * w 0, w 2 * Real.cos (w 1), w 2 * Real.sin (w 1)]

lemma contDiff_cyl : ContDiff ℝ 1 cyl := by
  have h0 : ContDiff ℝ 1 fun w : E3 => w 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0 : E3 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ 1 fun w : E3 => w 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1 : E3 →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ 1 fun w : E3 => w 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2 : E3 →L[ℝ] ℝ).contDiff
  have hpi : ContDiff ℝ 1 fun w : E3 =>
      ![w 2 * w 0, w 2 * Real.cos (w 1), w 2 * Real.sin (w 1)] := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact h2.mul h0
    · exact h2.mul (Real.contDiff_cos.comp h1)
    · exact h2.mul (Real.contDiff_sin.comp h1)
  exact ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff).comp hpi

lemma cyl_injOn : InjOn cyl {w : E3 | w 1 ∈ Ioo 0 (2 * Real.pi) ∧ 0 < w 2} := by
  intro w₁ hw₁ w₂ hw₂ heq
  have h0 : w₁ 2 * w₁ 0 = w₂ 2 * w₂ 0 := congrArg (fun v : E3 => v 0) heq
  have h1 : w₁ 2 * Real.cos (w₁ 1) = w₂ 2 * Real.cos (w₂ 1) := congrArg (fun v : E3 => v 1) heq
  have h2 : w₁ 2 * Real.sin (w₁ 1) = w₂ 2 * Real.sin (w₂ 1) := congrArg (fun v : E3 => v 2) heq
  have hsq : w₁ 2 ^ 2 = w₂ 2 ^ 2 := by
    have := Real.cos_sq_add_sin_sq (w₁ 1)
    have := Real.cos_sq_add_sin_sq (w₂ 1)
    nlinarith [congrArg (· ^ 2) h1, congrArg (· ^ 2) h2]
  have hs : w₁ 2 = w₂ 2 := by nlinarith [hw₁.2, hw₂.2]
  have hlam : w₁ 0 = w₂ 0 := mul_left_cancel₀ hw₂.2.ne' (by rwa [hs] at h0)
  have hcos : Real.cos (w₁ 1) = Real.cos (w₂ 1) := mul_left_cancel₀ hw₂.2.ne' (by rwa [hs] at h1)
  have hsin : Real.sin (w₁ 1) = Real.sin (w₂ 1) := mul_left_cancel₀ hw₂.2.ne' (by rwa [hs] at h2)
  have hθ : w₁ 1 = w₂ 1 := by
    have hcos_sub : Real.cos (w₁ 1 - w₂ 1) = 1 := by
      rw [Real.cos_sub, hcos, hsin, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    rw [Real.cos_eq_one_iff] at hcos_sub
    obtain ⟨k, hk⟩ := hcos_sub
    have hlt1 : -(2 * Real.pi) < w₁ 1 - w₂ 1 := by linarith [hw₁.1.1, hw₂.1.2]
    have hlt2 : w₁ 1 - w₂ 1 < 2 * Real.pi := by linarith [hw₁.1.2, hw₂.1.1]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hk0 : k = 0 := by
      have h1' : (-1 : ℝ) < (k : ℝ) := by nlinarith
      have h2' : (k : ℝ) < 1 := by nlinarith
      have h1i : (-1 : ℤ) < k := by exact_mod_cast h1'
      have h2i : k < (1 : ℤ) := by exact_mod_cast h2'
      omega
    subst hk0
    simp only [Int.cast_zero, zero_mul] at hk
    linarith
  ext i
  fin_cases i
  · exact hlam
  · exact hθ
  · exact hs

lemma fderiv_cyl_injective {w : E3} (hs : 0 < w 2) : Function.Injective (fderiv ℝ cyl w) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h0 : HasFDerivAt (fun x : E3 => cyl x 0)
      (w 2 • EuclideanSpace.proj (𝕜 := ℝ) 0 + w 0 • EuclideanSpace.proj (𝕜 := ℝ) 2) w := by
    have ha := (EuclideanSpace.proj (𝕜 := ℝ) 2 : E3 →L[ℝ] ℝ).hasFDerivAt (x := w)
    have hb := (EuclideanSpace.proj (𝕜 := ℝ) 0 : E3 →L[ℝ] ℝ).hasFDerivAt (x := w)
    refine (ha.mul hb).congr_fderiv ?_
    ext u; simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
  have h1 : HasFDerivAt (fun x : E3 => cyl x 1)
      ((-w 2 * Real.sin (w 1)) • EuclideanSpace.proj (𝕜 := ℝ) 1 +
        Real.cos (w 1) • EuclideanSpace.proj (𝕜 := ℝ) 2) w := by
    have ha := (EuclideanSpace.proj (𝕜 := ℝ) 2 : E3 →L[ℝ] ℝ).hasFDerivAt (x := w)
    have hb := (Real.hasDerivAt_cos (w 1)).comp_hasFDerivAt w
      ((EuclideanSpace.proj (𝕜 := ℝ) 1 : E3 →L[ℝ] ℝ).hasFDerivAt (x := w))
    refine (ha.mul hb).congr_fderiv ?_
    ext u
    simp only [add_apply, smul_apply, PiLp.proj_apply, Function.comp_apply, smul_eq_mul]
    ring
  have h2 : HasFDerivAt (fun x : E3 => cyl x 2)
      ((w 2 * Real.cos (w 1)) • EuclideanSpace.proj (𝕜 := ℝ) 1 +
        Real.sin (w 1) • EuclideanSpace.proj (𝕜 := ℝ) 2) w := by
    have ha := (EuclideanSpace.proj (𝕜 := ℝ) 2 : E3 →L[ℝ] ℝ).hasFDerivAt (x := w)
    have hb := (Real.hasDerivAt_sin (w 1)).comp_hasFDerivAt w
      ((EuclideanSpace.proj (𝕜 := ℝ) 1 : E3 →L[ℝ] ℝ).hasFDerivAt (x := w))
    refine (ha.mul hb).congr_fderiv ?_
    ext u
    simp only [add_apply, smul_apply, PiLp.proj_apply, Function.comp_apply, smul_eq_mul]
    ring
  have hcyl := (contDiff_cyl.differentiable one_ne_zero w).hasFDerivAt
  have he0 : w 2 * v 0 + w 0 * v 2 = 0 := by
    have hc : HasFDerivAt (fun x : E3 => cyl x 0)
        ((EuclideanSpace.proj (𝕜 := ℝ) 0 : E3 →L[ℝ] ℝ).comp (fderiv ℝ cyl w)) w :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0 : E3 →L[ℝ] ℝ).hasFDerivAt.comp w hcyl
    have := congrArg (fun L : E3 →L[ℝ] ℝ => L v) (h0.unique hc)
    simpa [hv] using this
  have he1 : -w 2 * Real.sin (w 1) * v 1 + Real.cos (w 1) * v 2 = 0 := by
    have hc : HasFDerivAt (fun x : E3 => cyl x 1)
        ((EuclideanSpace.proj (𝕜 := ℝ) 1 : E3 →L[ℝ] ℝ).comp (fderiv ℝ cyl w)) w :=
      (EuclideanSpace.proj (𝕜 := ℝ) 1 : E3 →L[ℝ] ℝ).hasFDerivAt.comp w hcyl
    have := congrArg (fun L : E3 →L[ℝ] ℝ => L v) (h1.unique hc)
    simpa [hv] using this
  have he2 : w 2 * Real.cos (w 1) * v 1 + Real.sin (w 1) * v 2 = 0 := by
    have hc : HasFDerivAt (fun x : E3 => cyl x 2)
        ((EuclideanSpace.proj (𝕜 := ℝ) 2 : E3 →L[ℝ] ℝ).comp (fderiv ℝ cyl w)) w :=
      (EuclideanSpace.proj (𝕜 := ℝ) 2 : E3 →L[ℝ] ℝ).hasFDerivAt.comp w hcyl
    have := congrArg (fun L : E3 →L[ℝ] ℝ => L v) (h2.unique hc)
    simpa [hv] using this
  have hsc := Real.cos_sq_add_sin_sq (w 1)
  have hv2 : v 2 = 0 := by
    have hcomb : Real.cos (w 1) * (-w 2 * Real.sin (w 1) * v 1 + Real.cos (w 1) * v 2) +
        Real.sin (w 1) * (w 2 * Real.cos (w 1) * v 1 + Real.sin (w 1) * v 2) = 0 := by
      rw [he1, he2]; ring
    have hsimp : (Real.cos (w 1) ^ 2 + Real.sin (w 1) ^ 2) * v 2 = 0 := by linarith
    rw [hsc, one_mul] at hsimp
    exact hsimp
  have hv1 : v 1 = 0 := by
    rw [hv2, mul_zero, add_zero] at he1 he2
    have hsq : (w 2 * v 1) ^ 2 = 0 := by
      have : (-w 2 * Real.sin (w 1) * v 1) ^ 2 + (w 2 * Real.cos (w 1) * v 1) ^ 2 = 0 := by
        rw [he1, he2]; ring
      nlinarith
    have hmul : w 2 * v 1 = 0 := sq_eq_zero_iff.1 hsq
    exact (mul_eq_zero.1 hmul).resolve_left hs.ne'
  have hv0 : v 0 = 0 := by
    rw [hv2, mul_zero, add_zero] at he0
    exact (mul_eq_zero.1 he0).resolve_left hs.ne'
  ext i
  fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2

/-- **The 6D-to-6D launch diffeomorphism** `(z, (lam, θ, s)) ↦ (Ψ z, s • uvec c z lam θ)`. -/
def launchMap {K : ChartClass} (c : ChartAt K) (p : E3 × E3) : E3 × E3 :=
  (Ψ c.O c.rr c.d c.η p.1,
    fderiv ℝ (Ψ c.O c.rr c.d c.η) p.1 (∑ i : Fin 3, cyl p.2 i • frame c.rr c.d c.η p.1 i))

lemma launchMap_apply_pack6 {K : ChartClass} (c : ChartAt K) (z : E3) (lam θ s : ℝ) :
    launchMap c (pack6 ((z, (lam, θ)), s)) = (Ψ c.O c.rr c.d c.η z, s • uvec c z lam θ) := by
  refine Prod.ext rfl ?_
  simp only [launchMap, pack6, pack3, uvec, launchW, cyl, ← map_smul, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]
  fin_cases i <;> simp

lemma contDiff_launchMap {K : ChartClass} (c : ChartAt K) : ContDiff ℝ 1 (launchMap c) := by
  have hΨ : ContDiff ℝ 2 (Ψ c.O c.rr c.d c.η) := contDiff_Ψ
  have hDΨ : ContDiff ℝ 1 fun p : E3 × E3 => fderiv ℝ (Ψ c.O c.rr c.d c.η) p.1 :=
    (hΨ.fderiv_right (by norm_num)).comp contDiff_fst
  have hsum : ContDiff ℝ 1 fun p : E3 × E3 =>
      ∑ i : Fin 3, cyl p.2 i • frame c.rr c.d c.η p.1 i :=
    ContDiff.sum fun i _ =>
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_cyl.comp contDiff_snd)).smul
        ((contDiff_frame (n := 1) c.s₀_pos i).comp contDiff_fst))
  exact (hΨ.of_le (by norm_num) |>.comp contDiff_fst).prodMk (hDΨ.clm_apply hsum)

lemma launchMap_injOn {K : ChartClass} (c : ChartAt K) :
    InjOn (launchMap c)
      {p : E3 × E3 | p.1 ∈ c.ch.region ∧ p.2 1 ∈ Ioo 0 (2 * Real.pi) ∧ 0 < p.2 2} := by
  intro p₁ hp₁ p₂ hp₂ heq
  have hz : p₁.1 = p₂.1 := by
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg (Φ c.O c.rr c.d c.η) h1
    simpa only [launchMap, (isInvPair_cap c.s₀_pos).left] using h2
  have hv : p₁.2 = p₂.2 := by
    have h2 := congrArg Prod.snd heq
    simp only [launchMap, hz] at h2
    have hsum : (∑ i : Fin 3, cyl p₁.2 i • frame c.rr c.d c.η p₂.1 i) -
        (∑ i : Fin 3, cyl p₂.2 i • frame c.rr c.d c.η p₂.1 i) = 0 :=
      fderiv_Ψ_injective c.s₀_pos p₂.1 (by rw [map_sub, h2, sub_self])
    have hsum0 : ∑ i : Fin 3, (cyl p₁.2 i - cyl p₂.2 i) • frame c.rr c.d c.η p₂.1 i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]; exact hsum
    have hcyl : cyl p₁.2 = cyl p₂.2 := by
      ext i
      exact sub_eq_zero.1 (GeneralFamily3D.frame_indep hp₂.1.1.ne' _ hsum0 i)
    exact cyl_injOn ⟨hp₁.2.1, hp₁.2.2⟩ ⟨hp₂.2.1, hp₂.2.2⟩ hcyl
  exact Prod.ext hz hv

lemma fderiv_launchMap_det_ne_zero {K : ChartClass} (c : ChartAt K) {p : E3 × E3}
    (hp1 : p.1 ∈ c.ch.region) (hp2 : 0 < p.2 2) :
    (fderiv ℝ (launchMap c) p).det ≠ 0 := by
  have hL := (contDiff_launchMap c).differentiable one_ne_zero p
  have hinj : Function.Injective (fderiv ℝ (launchMap c) p) := by
    refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
    -- First component gives `DΨ(p.1) q.1 = 0`, so `q.1 = 0`
    have hfst : HasFDerivAt (fun x : E3 × E3 => (launchMap c x).1)
        ((fderiv ℝ (Ψ c.O c.rr c.d c.η) p.1).comp (ContinuousLinearMap.fst ℝ E3 E3)) p :=
      ((contDiff_Ψ (n := 1)).differentiable one_ne_zero p.1).hasFDerivAt.comp p
        (ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt
    have hfst_eq :=
      hfst.unique ((ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt.comp p hL.hasFDerivAt)
    have hq1 : q.1 = 0 := by
      have := congrArg (fun L : E3 × E3 →L[ℝ] E3 => L q) hfst_eq
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', hq, map_zero] at this
      exact fderiv_Ψ_injective c.s₀_pos p.1 this
    -- With `q.1 = 0`, differentiate along `w ↦ launchMap c (p.1, w)` at `w = p.2`
    set g : E3 → E3 := fun w =>
      fderiv ℝ (Ψ c.O c.rr c.d c.η) p.1 (∑ i : Fin 3, cyl w i • frame c.rr c.d c.η p.1 i)
    set Lin : E3 →L[ℝ] E3 :=
      (fderiv ℝ (Ψ c.O c.rr c.d c.η) p.1).comp
        (∑ i : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (frame c.rr c.d c.η p.1 i))
    have hg_eq : g = Lin ∘ cyl := by
      funext w
      simp only [g, Lin, Function.comp_apply, ContinuousLinearMap.comp_apply,
        sum_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply]
    have hg_deriv : HasFDerivAt g (Lin.comp (fderiv ℝ cyl p.2)) p.2 := by
      rw [hg_eq]
      exact Lin.hasFDerivAt.comp p.2 (contDiff_cyl.differentiable one_ne_zero p.2).hasFDerivAt
    have hinj_slice : HasFDerivAt (fun w => (p.1, w)) (ContinuousLinearMap.inr ℝ E3 E3) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have hsnd := ((ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt.comp p hL.hasFDerivAt).comp p.2
      hinj_slice
    change HasFDerivAt g _ p.2 at hsnd
    have hderiv_eq := hg_deriv.unique hsnd
    have hLin_zero : Lin (fderiv ℝ cyl p.2 q.2) = 0 := by
      have := congrArg (fun L : E3 →L[ℝ] E3 => L q.2) hderiv_eq
      have hq_inr : (ContinuousLinearMap.inr ℝ E3 E3) q.2 = q := by
        ext <;> simp [hq1]
      simpa only [ContinuousLinearMap.comp_apply, hq_inr, hq, map_zero] using this
    have hsum_zero : ∑ i : Fin 3, (fderiv ℝ cyl p.2 q.2) i • frame c.rr c.d c.η p.1 i = 0 := by
      have h1 := fderiv_Ψ_injective c.s₀_pos p.1 hLin_zero
      have h2 : (∑ i : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
          (frame c.rr c.d c.η p.1 i)) (fderiv ℝ cyl p.2 q.2) =
          ∑ i : Fin 3, (fderiv ℝ cyl p.2 q.2) i • frame c.rr c.d c.η p.1 i := by
        simp only [Fin.sum_univ_three, add_apply, ContinuousLinearMap.smulRight_apply,
          PiLp.proj_apply]
      rw [← h2]
      exact h1
    have hcyl_zero : fderiv ℝ cyl p.2 q.2 = 0 := by
      ext i
      exact GeneralFamily3D.frame_indep hp1.1.ne' _ hsum_zero i
    have hq2 : q.2 = 0 := (injective_iff_map_eq_zero _).1 (fderiv_cyl_injective hp2) q.2 hcyl_zero
    exact Prod.ext hq1 hq2
  set hequiv := LinearEquiv.ofInjectiveEndo (fderiv ℝ (launchMap c) p).toLinearMap hinj
  have hcoe : (hequiv : E3 × E3 →ₗ[ℝ] E3 × E3) =
      (fderiv ℝ (launchMap c) p).toLinearMap :=
    LinearMap.ext fun x => congrFun (LinearEquiv.coe_ofInjectiveEndo _ hinj) x
  rw [ContinuousLinearMap.det, ← hcoe]
  exact (LinearEquiv.isUnit_det' hequiv).ne_zero

/-- **Null-set avoidance along a bounded-density geodesic family**: for any `N` of Lebesgue measure
zero, a.e. launch `m` avoids `N` for a.e. `t ∈ ℝ`. -/
lemma ae_ae_not_mem_of_density {Λ : Type*} [MeasurableSpace Λ] {ν : Measure Λ} [SFinite ν]
    {γ : Λ → ℝ → E3} (hγ : Measurable fun p : Λ × ℝ => γ p.1 p.2)
    (hdens : ∀ T : ℝ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t, |t| ≤ T → ν.map (fun m => γ m t) ≤ C • volume)
    {N : Set E3} (hN : volume N = 0) :
    ∀ᵐ m ∂ν, ∀ᵐ t ∂volume, γ m t ∉ N := by
  obtain ⟨M, hNM, hMm, hM0⟩ := exists_measurable_superset_of_null hN
  have hIcc : ∀ n : ℕ, ∀ᵐ m ∂ν, ∀ᵐ t ∂(volume.restrict (Icc (-(n : ℝ)) n)), γ m t ∉ M := by
    intro n
    obtain ⟨C, hCtop, hC⟩ := hdens (n : ℝ)
    set μt := (volume : Measure ℝ).restrict (Icc (-(n : ℝ)) n)
    have hnull : (ν.prod μt) ((fun p : Λ × ℝ => γ p.1 p.2) ⁻¹' M) = 0 := by
      rw [Measure.prod_apply_symm (hγ hMm)]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right (hγ hMm))).2 ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have ht_abs : |t| ≤ (n : ℝ) := abs_le.2 ⟨ht.1, ht.2⟩
      have hmeas_t : Measurable fun m => γ m t := hγ.comp (measurable_id.prodMk measurable_const)
      have hpre : {m | γ m t ∈ M} = (fun m => γ m t) ⁻¹' M := rfl
      have hle := hC t ht_abs M
      rw [Measure.map_apply hmeas_t hMm, smul_apply, smul_eq_mul, hM0, mul_zero] at hle
      exact le_antisymm hle bot_le
    exact Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.1 hnull)
  filter_upwards [ae_all_iff.2 hIcc] with m hm
  have huniv : (⋃ n : ℕ, Icc (-(n : ℝ)) n) = univ := by
    ext t
    simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge |t|
    exact ⟨n, neg_le.1 ((neg_le_abs t).trans hn), (le_abs_self t).trans hn⟩
  have hmem : ∀ᵐ t ∂volume, γ m t ∉ M := by
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← huniv]
    exact (ae_restrict_iUnion_iff _ _).2 hm
  filter_upwards [hmem] with t ht hN'
  exact ht (hNM hN')

/-- **`BF = 0` a.e. on one cap from `D.nullF g`**: transfers global `ChordNull` data via the 6D
launch diffeomorphism `launchMap` and full-ball chord extension `chord_extend_of_clamp`. -/
theorem ae_BF_eq_zero_of_chordNull {K : ChartClass} (c : ChartAt K)
    {R : ℝ} {G : Form3D} (D : ShellData R G) (hGc : c.G = G)
    {Rrest cG τlo κf C₁ : ℝ} (hUMc : UnitMetric c.G Rrest cG)
    (hG4 : ContDiff ℝ 4 c.G) (hτlo : 0 < τlo) (hκf : 0 < κf) (hC₁ : 0 ≤ C₁)
    (hfull_all : ∀ y : E3, τlo ≤ ‖y‖ → ∀ w : E3,
      κf * ‖w‖ ^ 2 - C₁ * inner ℝ y w ^ 2 ≤ sphereForm c.G y w)
    (hτ_le_ρ : τlo ≤ c.rr + K.l₂ * c.η) (hρ_lt_R : c.rr + K.l₂ * c.η < R)
    (hC : HasClamp c (ambientGeo hUMc))
    {σ dep F : ℝ} {g : E3 → Sym6} (hr_eq : c.rr = σ ∨ c.rr = D.R₀)
    (hzero_above : ∀ᵐ z ∂volume, z ∈ Omega (shellXt R) σ → g z = 0)
    (hnull : D.nullF g (σ - dep)) :
    ∀ᵐ m ∂(volume : Measure (E3 × ℝ × ℝ)), K.χ m.2.1 ≠ 0 →
      m.2.2 ∈ Ioc 0 (2 * Real.pi) → m.1 ∈ c.ch.region →
      (famG hC).BF F (conjDown c.ch F (capRead c g)) m.1 m.2.1 m.2.2 = 0 := by
  -- Step 1: `g = 0` a.e. on `{‖y‖ > c.rr}`
  have hg_above : ∀ᵐ y ∂volume, c.rr < ‖y‖ → g y = 0 := by
    rcases hr_eq with hrr | hrr
    · filter_upwards [hzero_above, hnull.2.1] with y hy1 hy2 hlt
      rw [hrr] at hlt
      by_cases hyR : ‖y‖ < R
      · exact hy1 (by simp [Omega, shellXt, hyR, hlt])
      · refine hy2 fun hyM => ?_
        have hb := D.Mset_sub hyM
        rw [Metric.mem_closedBall, dist_zero_right] at hb
        linarith [D.R₀_lt]
    · filter_upwards [hnull.2.1] with y hy hlt
      rw [hrr] at hlt
      refine hy fun hyM => ?_
      have hb := D.Mset_sub hyM
      rw [Metric.mem_closedBall, dist_zero_right] at hb
      linarith
  set Ng : Set E3 := {y : E3 | c.rr < ‖y‖ ∧ g y ≠ 0}
  have hNg0 : volume Ng = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hg_above] with y hy hmem
    exact hmem.2 (hy hmem.1)
  -- Step 2: Pull `ChordNull` and `Ng`-avoidance back along `launchMap c`
  have hUM : UnitMetric G Rrest cG := hGc ▸ hUMc
  have hchord_ae : ∀ᵐ m ∂hUMc.ν, ∀ a b,
      ShellGlobalChart3D.IsChord R c.G (hUMc.γ m) (hUMc.vel m) a b →
      ShellGlobalChart3D.IgRay R g (hUMc.γ m) (hUMc.vel m) a b = 0 := by
    subst hGc
    exact hnull.2.2 (E3 × E3) (unitFam hUMc)
  have : SFinite hUMc.ν := (unitFam hUMc).sFinite
  have hmiss_ae : ∀ᵐ m ∂hUMc.ν, ∀ᵐ τ ∂volume, hUMc.γ m τ ∉ Ng :=
    ae_ae_not_mem_of_density hUMc.measurable_γ hUMc.density hNg0
  have hboth_ae : ∀ᵐ m ∂hUMc.ν,
      (∀ a b, ShellGlobalChart3D.IsChord R c.G (hUMc.γ m) (hUMc.vel m) a b →
        ShellGlobalChart3D.IgRay R g (hUMc.γ m) (hUMc.vel m) a b = 0) ∧
      (∀ᵐ τ ∂volume, hUMc.γ m τ ∉ Ng) :=
    hchord_ae.and hmiss_ae
  set S : Set (E3 × E3) :=
    {p : E3 × E3 | p.1 ∈ c.ch.region ∧ p.2 1 ∈ Ioo 0 (2 * Real.pi) ∧ 0 < p.2 2} ∩
      launchMap c ⁻¹' hUMc.sprayData.band
  have hS_meas : MeasurableSet S := by
    refine MeasurableSet.inter ?_ ((contDiff_launchMap c).continuous.measurable
      hUMc.sprayData.measurableSet_band)
    exact (c.ch.isOpen_region.measurableSet.preimage measurable_fst).inter
      (((isOpen_Ioo.measurableSet.preimage
        ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable)).inter
        (isOpen_Ioi.measurableSet.preimage
          ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.measurable))).preimage measurable_snd)
  have : (volume : Measure (E3 × E3)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hac_vol : ((volume : Measure (E3 × E3)).restrict S).map (launchMap c) ≪ volume := by
    refine map_restrict_absolutelyContinuous volume hS_meas
      (contDiff_launchMap c).continuous.measurable
      (fun p _ =>
        ((contDiff_launchMap c).differentiable one_ne_zero p).hasFDerivAt.hasFDerivWithinAt)
      ((launchMap_injOn c).mono inter_subset_left)
      (fun p hp => fderiv_launchMap_det_ne_zero c hp.1.1 hp.1.2.2)
  have hac_ν : ((volume : Measure (E3 × E3)).restrict S).map (launchMap c) ≪ hUMc.ν := by
    refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
    have h1 : (volume : Measure (E3 × E3)) (N ∩ hUMc.sprayData.band) = 0 := by
      have hν : hUMc.ν N = (volume : Measure (E3 × E3)) (N ∩ hUMc.sprayData.band) :=
        Measure.restrict_apply hN
      exact hν.symm.trans hN0
    have h2 := hac_vol h1
    rw [Measure.map_apply (contDiff_launchMap c).continuous.measurable
      (hN.inter hUMc.sprayData.measurableSet_band),
      Measure.restrict_apply ((contDiff_launchMap c).continuous.measurable
        (hN.inter hUMc.sprayData.measurableSet_band))] at h2
    rw [Measure.map_apply (contDiff_launchMap c).continuous.measurable hN,
      Measure.restrict_apply ((contDiff_launchMap c).continuous.measurable hN)]
    have heq : launchMap c ⁻¹' N ∩ S = launchMap c ⁻¹' (N ∩ hUMc.sprayData.band) ∩ S := by
      ext p; simp only [mem_inter_iff, mem_preimage]
      exact ⟨fun ⟨h1', h2'⟩ => ⟨⟨h1', h2'.2⟩, h2'⟩, fun ⟨⟨h1', _⟩, h2'⟩ => ⟨h1', h2'⟩⟩
    rwa [heq]
  have hS_ae : ∀ᵐ p ∂(volume : Measure (E3 × E3)), p ∈ S →
      (∀ a b, ShellGlobalChart3D.IsChord R c.G (hUMc.γ (launchMap c p))
          (hUMc.vel (launchMap c p)) a b →
        ShellGlobalChart3D.IgRay R g (hUMc.γ (launchMap c p))
          (hUMc.vel (launchMap c p)) a b = 0) ∧
      (∀ᵐ τ ∂volume, hUMc.γ (launchMap c p) τ ∉ Ng) := by
    rw [← ae_restrict_iff' hS_meas]
    exact ae_comp_of_map_ac (contDiff_launchMap c).continuous.measurable hac_ν hboth_ae
  -- Step 3: Pull back along `pack6` and apply Fubini to pick one good speed `s > 0`
  have hpack_ae : ∀ᵐ q ∂(volume : Measure ((E3 × ℝ × ℝ) × ℝ)), pack6 q ∈ S →
      (∀ a b, ShellGlobalChart3D.IsChord R c.G (hUMc.γ (launchMap c (pack6 q)))
          (hUMc.vel (launchMap c (pack6 q))) a b →
        ShellGlobalChart3D.IgRay R g (hUMc.γ (launchMap c (pack6 q)))
          (hUMc.vel (launchMap c (pack6 q))) a b = 0) ∧
      (∀ᵐ τ ∂volume, hUMc.γ (launchMap c (pack6 q)) τ ∉ Ng) :=
    measurePreserving_pack6.quasiMeasurePreserving.ae hS_ae
  have hfib := Measure.ae_ae_of_ae_prod hpack_ae
  -- Boundary `{θ = 2π}` has measure zero in `Ioc 0 (2π)`
  have hθ_ne : ∀ᵐ m ∂(volume : Measure (E3 × ℝ × ℝ)), m.2.2 ≠ 2 * Real.pi := by
    have h1 : ∀ᵐ θ : ℝ ∂volume, θ ≠ 2 * Real.pi := by
      rw [ae_iff]; simp
    have h2 : ∀ᵐ q : ℝ × ℝ ∂volume, q.2 ≠ 2 * Real.pi :=
      Measure.quasiMeasurePreserving_snd.ae h1
    exact Measure.quasiMeasurePreserving_snd.ae h2
  filter_upwards [hfib, hθ_ne] with m hm hθne hχ hθ hz
  set z := m.1
  set lam := m.2.1
  set θ := m.2.2
  have hθo : θ ∈ Ioo 0 (2 * Real.pi) := ⟨hθ.1, lt_of_le_of_ne hθ.2 hθne⟩
  have hxpos : 0 < xc c.rr c.d c.η z := hz.1
  have hu_ne : uvec c z lam θ ≠ 0 := by
    intro h0
    have hlw := fderiv_Ψ_injective c.s₀_pos z h0
    have h1 := GeneralFamily3D.frame_indep (c := c) hxpos.ne' _ hlw 1
    have h2 := GeneralFamily3D.frame_indep (c := c) hxpos.ne' _ hlw 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h1 h2
    have hsc := Real.cos_sq_add_sin_sq θ
    rw [h1, h2] at hsc; norm_num at hsc
  set sp := spd (G := c.G) (Ψ c.O c.rr c.d c.η z) (uvec c z lam θ)
  have hsp : 0 < sp := spd_pos hUMc hu_ne
  set J : Set ℝ := Ioo (sp⁻¹ / 2) (2 * sp⁻¹)
  have hJ_pos : volume J ≠ 0 := by
    rw [Real.volume_Ioo]
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    have : 0 < sp⁻¹ := inv_pos.2 hsp
    linarith
  have hJ_ne : (ae (volume.restrict J)).NeBot :=
    ae_neBot.2 (by rw [Ne, Measure.restrict_eq_zero]; exact hJ_pos)
  obtain ⟨s, hs_ae, hsJ⟩ :=
    ((ae_restrict_of_ae hm).and
      (ae_restrict_mem (isOpen_Ioo.measurableSet : MeasurableSet J))).exists
  have hs_pos : 0 < s := lt_trans (by positivity) hsJ.1
  have hband_s : (Ψ c.O c.rr c.d c.η z, s • uvec c z lam θ) ∈ hUMc.sprayData.band := by
    change c.G (Ψ c.O c.rr c.d c.η z) (s • uvec c z lam θ) (s • uvec c z lam θ) ∈ Icc (1 / 4 : ℝ) 4
    simp only [map_smul, smul_apply, smul_eq_mul]
    have hsp2 : sp ^ 2 = c.G (Ψ c.O c.rr c.d c.η z) (uvec c z lam θ) (uvec c z lam θ) :=
      Real.sq_sqrt (hUMc.pos _ _ hu_ne).le
    rw [← hsp2]
    have h1 : 1 / 2 < s * sp := by
      have := mul_lt_mul_of_pos_right hsJ.1 hsp
      rwa [div_mul_eq_mul_div, inv_mul_cancel₀ hsp.ne'] at this
    have h2 : s * sp < 2 := by
      have := mul_lt_mul_of_pos_right hsJ.2 hsp
      rwa [mul_assoc, inv_mul_cancel₀ hsp.ne', mul_one] at this
    constructor <;> nlinarith
  have hpack_mem : pack6 ((z, (lam, θ)), s) ∈ S := by
    refine ⟨⟨hz, ?_, ?_⟩, ?_⟩
    · simpa [pack6, pack3] using hθo
    · simpa [pack6, pack3] using hs_pos
    · rw [mem_preimage, launchMap_apply_pack6]; exact hband_s
  obtain ⟨hch_s, hmiss_s⟩ := hs_ae hpack_mem
  rw [launchMap_apply_pack6] at hch_s hmiss_s
  -- Step 4: Extend the clamped geodesic to `[a_R, b_R]` and equate `rayI` to `IgRay`
  obtain ⟨a_R, a', b', b_R, ha_R, ha'0, hb'0, hb_R, ha_le, hb_le,
      haR_gt, hbR_gt, hlt_in, hge_out⟩ :=
    chord_extend_of_clamp (R := R) c hUMc hG4 hτlo hκf hC₁ hfull_all hτ_le_ρ hC hz hχ
  set ml : E3 × E3 := (Ψ c.O c.rr c.d c.η z, s • uvec c z lam θ)
  have hres : ∀ τ, gl c (ambientGeo hUMc) z lam θ (s * τ) = hUMc.γ ml τ ∧
      s • gv c (ambientGeo hUMc) z lam θ (s * τ) = hUMc.vel ml τ :=
    fun τ => ambientGeo_eq_unitMetric hUMc hband_s τ
  have hres_inv : ∀ t, gl c (ambientGeo hUMc) z lam θ t = hUMc.γ ml (s⁻¹ * t) ∧
      gv c (ambientGeo hUMc) z lam θ t = s⁻¹ • hUMc.vel ml (s⁻¹ * t) := by
    intro t
    have h1 := hres (s⁻¹ * t)
    rw [mul_inv_cancel_left₀ hs_pos.ne'] at h1
    refine ⟨h1.1, ?_⟩
    have := congrArg (s⁻¹ • ·) h1.2
    simpa only [smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul] using this
  -- `IgRay R g (hUMc.γ ml) (hUMc.vel ml) (s⁻¹ * a_R) (s⁻¹ * b_R) = 0`
  have hisChord : ShellGlobalChart3D.IsChord R c.G (hUMc.γ ml) (hUMc.vel ml)
      (s⁻¹ * a_R) (s⁻¹ * b_R) := by
    refine ⟨mul_le_mul_of_nonneg_left (by linarith only [ha_R, ha'0, hb'0, hb_R])
      (inv_pos.2 hs_pos).le, unitFam_isGGeodesicOn hUMc hband_s _ _, ?_, ?_⟩
    · rw [← (hres_inv a_R).1]; exact haR_gt
    · rw [← (hres_inv b_R).1]; exact hbR_gt
  have hIg0 : ShellGlobalChart3D.IgRay R g (hUMc.γ ml) (hUMc.vel ml)
      (s⁻¹ * a_R) (s⁻¹ * b_R) = 0 := hch_s _ _ hisChord
  -- Reduce `rayI` to the rescaled `IgRay`
  rw [BF_conj]
  suffices hray0 : rayI (famG hC) (capRead c g) z lam θ = 0 by rw [hray0, mul_zero]
  have hD := cd_spec hC hxpos.ne' lam θ
  -- Outside `Icc a' b'`, `(famG hC).γ z lam θ t ∉ c.ch.region`
  have hγ_ab : ∀ t ∈ Icc (cd hC z lam θ).1 (cd hC z lam θ).2.1,
      (famG hC).γ z lam θ t = Φ c.O c.rr c.d c.η (gl c (ambientGeo hUMc) z lam θ t) := by
    intro t ht
    change γf hC z lam θ t = _
    rw [γf_eq hC hxpos.ne', σf, clamp_eq_self hD.ha hD.hb ht]
  have hγ_out : ∀ t ∉ Icc a' b', (famG hC).γ z lam θ t ∉ c.ch.region := by
    intro t ht hreg
    have hIoo := GeneralFamily3D.mem_Ioo_of_reg hC hxpos.ne' hχ hreg
    have hγeq := hγ_ab t ⟨hIoo.1.le, hIoo.2.le⟩
    have hcap := (hD.hgood t ⟨by linarith [hIoo.1, hD.hδ], by linarith [hIoo.2, hD.hδ]⟩).1
    have hlt : ‖gl c (ambientGeo hUMc) z lam θ t‖ < c.rr + K.l₂ * c.η := by
      have h2 := hreg.2
      rw [hγeq, (isInvPair_cap c.s₀_pos).right _ hcap] at h2
      exact h2
    have hge := hge_out t (fun h => ht ⟨h.1.le, h.2.le⟩)
    linarith
  -- On `Icc a' b'`, `(famG hC).γ z lam θ t = Φ (gl t)` and frame integrand matches Euclidean `g`
  have hγ_in : ∀ t ∈ Icc a' b',
      c.ch.region.indicator (fun _ => (1 : ℂ)) ((famG hC).γ z lam θ t) *
          ⟪symPair ((famG hC).vel z lam θ t), capRead c g ((famG hC).γ z lam θ t)⟫_ℂ =
        (Metric.closedBall (0 : E3) c.rr).indicator (fun _ => (1 : ℂ))
          (gl c (ambientGeo hUMc) z lam θ t) *
          ⟪symPair (gv c (ambientGeo hUMc) z lam θ t), g (gl c (ambientGeo hUMc) z lam θ t)⟫_ℂ := by
    intro t ht
    have htab : t ∈ Icc (cd hC z lam θ).1 (cd hC z lam θ).2.1 :=
      ⟨ha_le.trans ht.1, ht.2.trans hb_le⟩
    have hγt := hγ_ab t htab
    have hcap := (hD.hgood t ⟨by linarith [htab.1, hD.hδ], by linarith [htab.2, hD.hδ]⟩).1
    have hΨΦ : Ψ c.O c.rr c.d c.η ((famG hC).γ z lam θ t) = gl c (ambientGeo hUMc) z lam θ t := by
      rw [hγt, (isInvPair_cap c.s₀_pos).right _ hcap]
    have hvel_push : fderiv ℝ (Ψ c.O c.rr c.d c.η) ((famG hC).γ z lam θ t)
        (∑ i, (famG hC).vel z lam θ t i • frame c.rr c.d c.η ((famG hC).γ z lam θ t) i) =
        gv c (ambientGeo hUMc) z lam θ t := by
      change fderiv ℝ (Ψ c.O c.rr c.d c.η) (γf hC z lam θ t)
        (∑ i, velf hC z lam θ t i • frame c.rr c.d c.η (γf hC z lam θ t) i) = _
      rw [sum_velf hC hxpos.ne', σf, σ'f, clamp_eq_self hD.ha hD.hb htab,
        clampK_eq_one htab, one_smul, γf_eq hC hxpos.ne', σf, clamp_eq_self hD.ha hD.hb htab]
      exact (isInvPair_cap c.s₀_pos).fderiv_comp_inv hcap _
    by_cases hM : (famG hC).γ z lam θ t ∈ c.M
    · have hM_euc : gl c (ambientGeo hUMc) z lam θ t ∈ Metric.closedBall (0 : E3) c.rr := by
        simpa [Metric.mem_closedBall, dist_zero_right, ChartAt.M, hΨΦ] using hM
      have hreg_t : (famG hC).γ z lam θ t ∈ c.ch.region := by
        refine ⟨?_, ?_⟩
        · have hne := (hD.hgood t ⟨by linarith [htab.1, hD.hδ], by linarith [htab.2, hD.hδ]⟩).2
          rw [← hγt] at hne
          have hopen_good : ContinuousOn (fun s => xc c.rr c.d c.η
              (Φ c.O c.rr c.d c.η (gl c (ambientGeo hUMc) z lam θ s)))
              (Icc (cd hC z lam θ).1 (cd hC z lam θ).2.1) :=
            (contDiff_xc (n := 0)).continuous.continuousOn.comp
              (((isInvPair_cap c.s₀_pos).smooth_inv.continuousOn.comp
                (GeneralFamily3D.continuous_gl (c := c) (A := ambientGeo hUMc) z lam θ).continuousOn
                fun s hs => (hD.hgood s ⟨by linarith [hs.1, hD.hδ], by linarith [hs.2, hD.hδ]⟩).1))
              (mapsTo_univ _ _)
          by_contra hle
          have hlt0 : xc c.rr c.d c.η
              (Φ c.O c.rr c.d c.η (gl c (ambientGeo hUMc) z lam θ t)) < 0 := by
            rw [← hγt]; exact lt_of_le_of_ne (not_lt.1 hle) hne
          have h0val : xc c.rr c.d c.η (Φ c.O c.rr c.d c.η (gl c (ambientGeo hUMc) z lam θ 0)) =
              xc c.rr c.d c.η z := by
            simp only [gl, (ambientGeo hUMc).Y_zero, (isInvPair_cap c.s₀_pos).left]
          rcases le_total t 0 with ht0 | h0t
          · have hsub : Icc t 0 ⊆ Icc (cd hC z lam θ).1 (cd hC z lam θ).2.1 :=
              fun s hs => ⟨htab.1.trans hs.1, hs.2.trans hD.hb⟩
            obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht0 (hopen_good.mono hsub)
              ⟨hlt0.le, by rw [h0val]; exact hxpos.le⟩
            exact (hD.hgood s ⟨by linarith [(hsub hs).1, hD.hδ],
              by linarith [(hsub hs).2, hD.hδ]⟩).2 hs0
          · have hsub : Icc 0 t ⊆ Icc (cd hC z lam θ).1 (cd hC z lam θ).2.1 :=
              fun s hs => ⟨hD.ha.trans hs.1, hs.2.trans htab.2⟩
            obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' h0t (hopen_good.mono hsub)
              ⟨hlt0.le, by rw [h0val]; exact hxpos.le⟩
            exact (hD.hgood s ⟨by linarith [(hsub hs).1, hD.hδ],
              by linarith [(hsub hs).2, hD.hδ]⟩).2 hs0
        · rw [hΨΦ]
          have hle : ‖gl c (ambientGeo hUMc) z lam θ t‖ ≤ c.rr := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hM_euc
          linarith [mul_pos K.l₂_pos c.η_pos]
      rw [Set.indicator_of_mem hreg_t, Set.indicator_of_mem hM_euc, one_mul, one_mul]
      have hmem_cap : (famG hC).γ z lam θ t ∈ c.M ∩ c.ch.region := ⟨hM, hreg_t⟩
      have hcr : capRead c g ((famG hC).γ z lam θ t) =
          frameRead c.O c.rr c.d c.η g ((famG hC).γ z lam θ t) :=
        Set.indicator_of_mem hmem_cap _
      rw [hcr, inner_symPair_frameRead, hΨΦ, hvel_push, inner_symPair_eq_symBil]
    · have hnotM : gl c (ambientGeo hUMc) z lam θ t ∉ Metric.closedBall (0 : E3) c.rr := by
        intro hmem
        exact hM (by simpa [ChartAt.M, hΨΦ, Metric.mem_closedBall, dist_zero_right] using hmem)
      have hnot_cap : (famG hC).γ z lam θ t ∉ c.M ∩ c.ch.region := fun h => hM h.1
      have hcr0 : capRead c g ((famG hC).γ z lam θ t) = 0 :=
        Set.indicator_of_notMem hnot_cap _
      simp [Set.indicator_of_notMem hnotM, hcr0]
  -- Assemble: `rayI = s⁻¹ * ∫_{s⁻¹ a'}^{s⁻¹ b'} 1_{B(0, c.rr)} ⟪vel ⊗ vel, g⟫ = s⁻¹ * IgRay = 0`
  have hW_out : ∀ t ∉ Icc a' b',
      (Metric.closedBall (0 : E3) c.rr).indicator (fun _ => (1 : ℂ))
        (gl c (ambientGeo hUMc) z lam θ t) = 0 := by
    intro t ht
    refine Set.indicator_of_notMem ?_ _
    simp only [Metric.mem_closedBall, dist_zero_right, not_le]
    have hge := hge_out t (fun h => ht ⟨h.1.le, h.2.le⟩)
    linarith [mul_pos K.l₂_pos c.η_pos]
  have hray_euc : rayI (famG hC) (capRead c g) z lam θ =
      ∫ t, (Metric.closedBall (0 : E3) c.rr).indicator (fun _ => (1 : ℂ))
        (gl c (ambientGeo hUMc) z lam θ t) *
        ⟪symPair (gv c (ambientGeo hUMc) z lam θ t), g (gl c (ambientGeo hUMc) z lam θ t)⟫_ℂ := by
    unfold rayI
    congr 1; funext t
    by_cases ht : t ∈ Icc a' b'
    · exact hγ_in t ht
    · rw [Set.indicator_of_notMem (hγ_out t ht), hW_out t ht, zero_mul, zero_mul]
  have hreparam := integral_reparam_eq
    (W := (Metric.closedBall (0 : E3) c.rr).indicator (fun _ => (1 : ℂ)))
    (g := g) (u := hUMc.γ ml) (v := hUMc.vel ml)
    (cγ := gl c (ambientGeo hUMc) z lam θ) (cv := gv c (ambientGeo hUMc) z lam θ)
    (α := s⁻¹) (c := 0) (a := a') (b := b')
    (inv_pos.2 hs_pos) (by linarith)
    (fun t _ => by simpa [add_zero] using hres_inv t) hW_out
  simp only [add_zero] at hreparam
  have hdom :
      ∫ τ in Icc (s⁻¹ * a') (s⁻¹ * b'),
        (Metric.closedBall (0 : E3) c.rr).indicator (fun _ => (1 : ℂ)) (hUMc.γ ml τ) *
          ⟪symPair (hUMc.vel ml τ), g (hUMc.γ ml τ)⟫_ℂ =
      ∫ τ in Icc (s⁻¹ * a_R) (s⁻¹ * b_R),
        (Metric.closedBall (0 : E3) c.rr).indicator (fun _ => (1 : ℂ)) (hUMc.γ ml τ) *
          ⟪symPair (hUMc.vel ml τ), g (hUMc.γ ml τ)⟫_ℂ := by
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
    congr 1; funext τ
    by_cases hτ : τ ∈ Icc (s⁻¹ * a') (s⁻¹ * b')
    · have hτR : τ ∈ Icc (s⁻¹ * a_R) (s⁻¹ * b_R) :=
        ⟨(mul_le_mul_of_nonneg_left ha_R (inv_pos.2 hs_pos).le).trans hτ.1,
          hτ.2.trans (mul_le_mul_of_nonneg_left hb_R (inv_pos.2 hs_pos).le)⟩
      rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτR]
    · rw [Set.indicator_of_notMem hτ]
      have hst : s * τ ∉ Icc a' b' := by
        intro hmem
        refine hτ ⟨?_, ?_⟩
        · have := mul_le_mul_of_nonneg_left hmem.1 (inv_pos.2 hs_pos).le
          rwa [inv_mul_cancel_left₀ hs_pos.ne'] at this
        · have := mul_le_mul_of_nonneg_left hmem.2 (inv_pos.2 hs_pos).le
          rwa [inv_mul_cancel_left₀ hs_pos.ne'] at this
      have hW0 : (Metric.closedBall (0 : E3) c.rr).indicator (fun _ => (1 : ℂ))
          (hUMc.γ ml τ) = 0 := by
        rw [← (hres τ).1]; exact hW_out (s * τ) hst
      by_cases hτR : τ ∈ Icc (s⁻¹ * a_R) (s⁻¹ * b_R)
      · rw [Set.indicator_of_mem hτR, hW0, zero_mul]
      · rw [Set.indicator_of_notMem hτR]
  have hball :
      ∫ τ in Icc (s⁻¹ * a_R) (s⁻¹ * b_R),
        (Metric.closedBall (0 : E3) c.rr).indicator (fun _ => (1 : ℂ)) (hUMc.γ ml τ) *
          ⟪symPair (hUMc.vel ml τ), g (hUMc.γ ml τ)⟫_ℂ =
      ShellGlobalChart3D.IgRay R g (hUMc.γ ml) (hUMc.vel ml) (s⁻¹ * a_R) (s⁻¹ * b_R) := by
    unfold ShellGlobalChart3D.IgRay
    refine setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards [hmiss_s] with τ hτ _
    by_cases hM : hUMc.γ ml τ ∈ Metric.closedBall (0 : E3) c.rr
    · have hB : hUMc.γ ml τ ∈ Metric.ball (0 : E3) R := by
        rw [Metric.mem_closedBall, dist_zero_right] at hM
        rw [Metric.mem_ball, dist_zero_right]
        linarith [mul_pos K.l₂_pos c.η_pos]
      rw [Set.indicator_of_mem hM, Set.indicator_of_mem hB]
    · have hgt : c.rr < ‖hUMc.γ ml τ‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hM
      have hg0 : g (hUMc.γ ml τ) = 0 := by
        by_contra hne
        exact hτ ⟨hgt, hne⟩
      simp [Set.indicator_of_notMem hM, hg0]
  rw [hray_euc.trans hreparam, hdom, hball, hIg0, mul_zero]

/-- **`CapSplit.nForm` from any `HasClamp` family and `NormalKernelCoVAE`**: combines
`aestronglyMeasurable_capRead`, `memLp_conjDown_capRead`, `ae_BF_eq_zero_of_chordNull`, and
`NormalKernelCoVAE` on every admissible cap `c ∈ caps m η σ`. -/
theorem nForm_of_hasClamp {ι : Type*} {R : ℝ} {G : Form3D} (D : ShellData R G)
    (hG4 : ContDiff ℝ 4 G) {τlo κf C₁ : ℝ} (hτ : 0 < τlo) (hκf : 0 < κf) (hC₁ : 0 ≤ C₁)
    (hfar : ∀ z : E3, R - 1 ≤ ‖z‖ → G z = OuterShellBoundaryRigidityConditional3D.euclid3D z)
    (hfull : ∀ z : E3, τlo ≤ ‖z‖ → ‖z‖ ≤ R → ∀ v : E3,
      κf * ‖v‖ ^ 2 - C₁ * inner ℝ z v ^ 2 ≤ sphereForm G z v)
    {Kof : (ι → ℝ) → ChartClass} {Nt : ∀ m, LocalInjectivity3D.NormalOps (Kof m)}
    {Rrest cGum : (ι → ℝ) → ℝ} (hUM : ∀ m, UnitMetric (Kof m).G (Rrest m) (cGum m))
    {ηfam : (ι → ℝ) → ℝ} (hηfam : ∀ m, 0 < ηfam m)
    (hClamp : ∀ m (c : ChartAt (Kof m)), c.η ≤ ηfam m →
      HasClamp c (ambientGeo (c.metric_eq.symm ▸ hUM m)))
    (hCoV : ∀ m, (∀ i, 0 < m i) → NormalKernelCoVAE (Kof m) (Nt m))
    {caps : ∀ m, ℝ → ℝ → Set (ChartAt (Kof m))} (depth : (ι → ℝ) → ℝ → ℝ)
    (hcaps : ∀ m η σ c, c ∈ caps m η σ → (∀ i, 0 < m i) ∧ c.η = η ∧ c.G = G ∧
      c.rr ≤ D.R₀ ∧ (c.rr = σ ∨ c.rr = D.R₀) ∧ τlo ≤ c.rr - c.η / 2) :
    ∀ m, ∃ F₁, ∀ F, F₁ ≤ F → 0 < F → ∃ ηN > 0, ∀ η σ (g : E3 → Sym6), η ≤ ηN →
      (∀ᵐ z ∂volume, z ∈ Omega (shellXt R) σ → g z = 0) →
      D.nullF g (σ - depth m η) → ∀ c ∈ caps m η σ,
      AEStronglyMeasurable (capRead c g) volume ∧
      ∃ hmem : MemLp (conjDown c.ch F (capRead c g)) 2 (c.ch.measureF (Kof m).r),
        Nt m c F (famOfClamp (hUM m) (ηfam m) (hClamp m) c) (hmem.toLp _) = 0 := by
  have hfull_all_G := sphereForm_ge_all hC₁ hfar hfull
  intro m
  by_cases hm : ∀ i, 0 < m i
  · obtain ⟨F₀, hF₀⟩ := hCoV m hm
    refine ⟨F₀, fun F hFF hFpos => ?_⟩
    obtain ⟨η₁, hη₁, hN₁⟩ := hF₀ F hFF
    set K := Kof m
    set ηcap := min (K.rlo / 2) (K.dlo * K.rlo / (4 + 2 * K.l₂ + K.l₂ ^ 2))
    set ηR := (R - D.R₀) / (2 * K.l₂)
    have hηcap_pos : 0 < ηcap :=
      lt_min (half_pos K.rlo_pos) (div_pos (mul_pos K.dlo_pos K.rlo_pos)
        (by have := K.l₂_pos; positivity))
    have hηR_pos : 0 < ηR :=
      div_pos (sub_pos.2 D.R₀_lt) (mul_pos two_pos K.l₂_pos)
    refine ⟨min (min η₁ (ηfam m)) (min ηcap ηR),
      lt_min (lt_min hη₁ (hηfam m)) (lt_min hηcap_pos hηR_pos),
      fun η σ g hηN hzero hnull c hc => ?_⟩
    obtain ⟨_, hηeq, hGc, hrr_le, hrr_eq, hτ_le⟩ := hcaps m η σ c hc
    have hcη₁ : c.η ≤ η₁ := hηeq.symm ▸ hηN.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hcηfam : c.η ≤ ηfam m :=
      hηeq.symm ▸ hηN.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hcηcap : c.η ≤ ηcap :=
      hηeq.symm ▸ hηN.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hcηR : c.η ≤ ηR :=
      hηeq.symm ▸ hηN.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hρ_cap := rho_sq_lt_cap_of_le c (hcηcap.trans (min_le_left _ _))
      (hcηcap.trans (min_le_right _ _))
    have hmeas := aestronglyMeasurable_capRead c hnull.1 hnull.2.1
    have hmem := memLp_conjDown_capRead c hρ_cap hnull.1 hnull.2.1 hFpos
    refine ⟨hmeas, hmem, ?_⟩
    have hfam_eq := famOfClamp_eq_famG (hUM m) (hClamp m) hcηfam
    have hfam_true := trueFam_famOfClamp (hUM m) (hClamp m) hcηfam
    have hfull_all_c : ∀ y : E3, τlo ≤ ‖y‖ → ∀ w : E3,
        min κf 1 * ‖w‖ ^ 2 - C₁ * inner ℝ y w ^ 2 ≤ sphereForm c.G y w := hGc.symm ▸ hfull_all_G
    have hτ_le_ρ : τlo ≤ c.rr + K.l₂ * c.η := by linarith [mul_pos K.l₂_pos c.η_pos, c.η_pos]
    have hρ_lt_R : c.rr + K.l₂ * c.η < R := by
      have h1 : K.l₂ * c.η ≤ (R - D.R₀) / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hcηR K.l₂_pos.le
        have h2 : K.l₂ * ηR = (R - D.R₀) / 2 := by
          simp only [ηR]; field_simp [K.l₂_pos.ne']
        linarith
      linarith [D.R₀_lt]
    have hBF0 := ae_BF_eq_zero_of_chordNull (F := F) c D hGc (c.metric_eq.symm ▸ hUM m)
      (hGc.symm ▸ hG4) hτ (lt_min hκf one_pos) hC₁ hfull_all_c hτ_le_ρ hρ_lt_R
      (hClamp m c hcηfam) hrr_eq hzero hnull
    refine hN₁ c hcη₁ (famOfClamp (hUM m) (ηfam m) (hClamp m) c) hfam_true (hmem.toLp _)
      (conjDown c.ch F (capRead c g)) hmem.coeFn_toLp ?_
    rw [hfam_eq]
    exact hBF0
  · exact ⟨0, fun F _ _ => ⟨1, one_pos, fun η σ g _ _ _ c hc => absurd (hcaps m η σ c hc).1 hm⟩⟩

/-- **Combined curved `CapSplit.ηfam`, `fam`, `fam_true`, and `nForm`**: constructs the class
family `Kof` (all 11 exports of `ShellRestCurved3D.exists_kof`), the launch-pinned family
`fam` (`TrueFam` for `c.η ≤ ηfam m`), and simultaneously discharges `CapSplit.nForm` for ANY
normal operator family `Nt` satisfying `NormalKernelCoVAE` and ANY admissible cap cover `caps`. -/
theorem capFamAndNForm_of_curved (sc : ShellScalings) {R : ℝ} {G : Form3D} (D : ShellData R G)
    (hGm : ThinCapDefs3D.SmoothMetric G) (hG4 : ContDiff ℝ 4 G) {τlo r₁ : ℝ}
    (hτ : 0 < τlo) (hτ₁ : τlo ≤ r₁)
    (hfar : ∀ z : E3, R - 1 ≤ ‖z‖ → G z = OuterShellBoundaryRigidityConditional3D.euclid3D z)
    (htan : ∃ κ > 0, ∀ z : E3, τlo ≤ ‖z‖ → ‖z‖ ≤ R → ∀ v : E3, inner ℝ z v = 0 →
      κ * ‖v‖ ^ 2 ≤ sphereForm G z v)
    (hfull : ∃ κf > 0, ∃ C₁ ≥ 0, ∀ z : E3, τlo ≤ ‖z‖ → ‖z‖ ≤ R → ∀ v : E3,
      κf * ‖v‖ ^ 2 - C₁ * inner ℝ z v ^ 2 ≤ sphereForm G z v) :
    ∃ d > 0, d ≤ 1 ∧ ∃ κ' > 0, ∃ cG > 0, ∃ Kof : (Fin 4 → ℝ) → ChartClass,
      (∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) → r₁ + m 2 ≤ R - m 3 →
        (Kof m).r = 0 ∧ (Kof m).κmin = κ' ∧ (Kof m).cG = cG ∧ (Kof m).rlo = r₁ + m 2 ∧
        (Kof m).rhi = R - m 3 ∧ (Kof m).dlo = d ∧ (Kof m).dhi = d ∧ (Kof m).G = G ∧
        (Kof m).l₂ = sc.l₂ ∧ (Kof m).ηbar = min (m 2 / 2) (m 3 / (2 * sc.l₂)) ∧
        ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r : ℝ), r ∈ UniformLayerStep3D.ChartClass (sphereMarg d r₁ R) m →
          (Kof m).Mem O r d G (shellCollar r₁ R m) (shellXt R)) ∧
      ∃ ηfam : (Fin 4 → ℝ) → ℝ, (∀ m, 0 < ηfam m) ∧
        ∃ fam : ∀ m (c : ChartAt (Kof m)), CurveFamily c.ch,
          (∀ m (c : ChartAt (Kof m)), c.η ≤ ηfam m → TrueFam (Kof m) (fam m c)) ∧
          ∀ (Nt : ∀ m, LocalInjectivity3D.NormalOps (Kof m)),
            (∀ m, (∀ i, 0 < m i) → NormalKernelCoVAE (Kof m) (Nt m)) →
            ∀ (caps : ∀ m, ℝ → ℝ → Set (ChartAt (Kof m))) (depth : (Fin 4 → ℝ) → ℝ → ℝ),
              (∀ m η σ c, c ∈ caps m η σ → (∀ i, 0 < m i) ∧ c.η = η ∧ c.G = G ∧
                c.rr ≤ D.R₀ ∧ (c.rr = σ ∨ c.rr = D.R₀) ∧ τlo ≤ c.rr - c.η / 2) →
              ∀ m, ∃ F₁, ∀ F, F₁ ≤ F → 0 < F → ∃ ηN > 0, ∀ η σ (g : E3 → Sym6), η ≤ ηN →
                (∀ᵐ z ∂volume, z ∈ Omega (shellXt R) σ → g z = 0) →
                D.nullF g (σ - depth m η) → ∀ c ∈ caps m η σ,
                AEStronglyMeasurable (capRead c g) volume ∧
                ∃ hmem : MemLp (conjDown c.ch F (capRead c g)) 2 (c.ch.measureF (Kof m).r),
                  Nt m c F (fam m c) (hmem.toLp _) = 0 := by
  have hR : 0 < R := D.R₀_nonneg.trans_lt D.R₀_lt
  obtain ⟨κf, hκf, C₁, hC₁, hfullv⟩ := hfull
  obtain ⟨d, hd0, hd1, κ', hκ'0, cG, hcG, Kof, hKof, Rrest, cGum, hUM, ηfam, hηfam, hClamp⟩ :=
    capHasClamp_of_curved sc hGm hG4 hτ hτ₁ hR hfar htan ⟨κf, hκf, C₁, hC₁, hfullv⟩
  refine ⟨d, hd0, hd1, κ', hκ'0, cG, hcG, Kof, hKof, ηfam, hηfam,
    fun m => famOfClamp (hUM m) (ηfam m) (hClamp m),
    fun m _ hc => trueFam_famOfClamp (hUM m) (hClamp m) hc,
    fun Nt hCoV caps depth hcaps =>
      nForm_of_hasClamp D hG4 hτ hκf hC₁ hfar hfullv hUM hηfam hClamp hCoV depth hcaps⟩

end LaunchTransfer

end MathlibExt.Analysis.Scattering.CapCoverNForm3D
