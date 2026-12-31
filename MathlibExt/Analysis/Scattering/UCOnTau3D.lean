/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GlueCapsWeak3D
public import MathlibExt.Analysis.Scattering.TauChartFamily3D
public import MathlibExt.Analysis.Scattering.CollarPoincareDensity3D

/-!
# Unique continuation on each `Ω_τ` (tensor rigidity, plan item UCOnTau)

`TauChartFamily3D.localStepAE_of_cutoff` takes `UCOnAE` as a hypothesis. Here it is proved for
the weak `dsF` of #1691, per level `τ`, from three facts:

* **5e-reg's unique continuation** (`wdsF_uniqueContinuation`), which needs `Ω_τ` open,
  preconnected and inside one chart with a `C²` coframe;
* **extension by `0` beyond `∂M`**: a potential vanishing outside `M` vanishes on the collar
  `Ω_σ \ closure M` of the extended manifold, so the collar clause of the local step holds for
  free (`collar_zero_of_extByZero`);
* **`Ω_τ` connected**: for the spherical shell of #1624 (`x̃ = ‖z‖` on `‖z‖ < R`), `Ω_τ` is the
  open annulus `τ < ‖z‖ < R`, which is connected (`isPreconnected_annulus`).

A weak field is a pair `(v, Dv)` of frame components and their weak gradients (`WField`). The weak
`d^s` is additive (`wds_add`), admissibility is closed under subtraction (`AdmOn.sub`), and a
weak gradient vanishes a.e. where its field does (`weakGrad_ae_zero`), so `UCOnAE` holds with the
whole pair vanishing (`ucOnTau`). `ucOnTau_shell` is the shell instance, and
`collar_shell_nonempty` gives the nonempty open collar there.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy (J. Anal.
Math. 136 (2018), arXiv:1410.5145).
-/

@[expose] public section

set_option autoImplicit false

-- as in `KillingWeakScatBridge3D`: bilinear-form-valued integrability needs a deeper search
set_option maxSynthPendingDepth 3

noncomputable section

namespace MathlibExt.Analysis.Scattering.UCOnTau3D

open Set MeasureTheory Filter
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 ScatChart Vec3C Sym6 toSym6)
open MathlibExt.Analysis.Scattering.KillingWeakRegularity3D
open MathlibExt.Analysis.Scattering.KillingScatFrameBridge3D
open MathlibExt.Analysis.Scattering.KillingWeakScatBridge3D
open MathlibExt.Analysis.Scattering.GlueCapsWeak3D
open MathlibExt.Analysis.Scattering.TensorLayerStripping3D
open MathlibExt.Analysis.Scattering.TauChartFamily3D

/-! ## Weak fields -/

/-- A weak field at a point: frame components and their weak gradients. -/
abbrev WField := Vec3C × (Fin 3 → E3 →L[ℝ] ℂ)

variable (ch : ScatChart)

/-- The weak `dsF` of a weak field. -/
def wds (F : ℝ) (w : E3 → WField) : E3 → Sym6 :=
  fun z => wdsF ch F (fun y => (w y).1) (fun j y => (w y).2 j) z

/-- Admissible on `U`: locally integrable components and gradients, related weakly. -/
def AdmOn (U : Set E3) (w : E3 → WField) : Prop :=
  ∀ j, LocallyIntegrableOn (fun z => (w z).1 j) U ∧ LocallyIntegrableOn (fun z => (w z).2 j) U ∧
    HasWeakGradOn (fun z => (w z).1 j) (fun z => (w z).2 j) U

/-- The weak `d^s` is additive. -/
theorem wds_add (F : ℝ) (u w : E3 → WField) : wds ch F (u + w) = wds ch F u + wds ch F w := by
  funext z
  have h := wdsF_sub (ch := ch) F (fun y => ((u + w) y).1) (fun y => (w y).1)
    (fun j y => ((u + w) y).2 j) (fun j y => (w y).2 j) z
  have e1 : ((fun y => ((u + w) y).1) - fun y => (w y).1) = fun y => (u y).1 := by
    funext y; simp
  have e2 : ((fun j y => ((u + w) y).2 j) - fun j y => (w y).2 j) = fun j y => (u y).2 j := by
    funext j y; simp
  rw [e1, e2] at h
  simp only [wds, Pi.add_apply]
  rw [h]; abel

variable {ch}

/-- Admissibility is closed under subtraction. -/
theorem AdmOn.sub {U : Set E3} {u w : E3 → WField} (hu : AdmOn U u) (hw : AdmOn U w) :
    AdmOn U (u - w) := fun j => by
  obtain ⟨a₁, b₁, c₁⟩ := hu j
  obtain ⟨a₂, b₂, c₂⟩ := hw j
  have e1 : (fun z => ((u - w) z).1 j) = fun z => (u z).1 j - (w z).1 j := by funext z; simp
  have e2 : (fun z => ((u - w) z).2 j) = fun z => (u z).2 j - (w z).2 j := by funext z; simp
  rw [e1, e2]
  exact ⟨a₁.sub a₂, b₁.sub b₂, HasWeakGradOn.sub' c₁ c₂ a₁ a₂ b₁ b₂⟩

/-- Admissibility passes to subsets. -/
theorem AdmOn.mono {U V : Set E3} {w : E3 → WField} (hw : AdmOn U w) (hVU : V ⊆ U) :
    AdmOn V w := fun j => by
  obtain ⟨a, b, c⟩ := hw j
  exact ⟨a.mono_set hVU, b.mono_set hVU, fun ψ h1 h2 h3 => c ψ h1 h2 (h3.trans hVU)⟩

/-- **A weak gradient vanishes a.e. where its field does.** -/
theorem weakGrad_ae_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {U : Set E3} (hU : IsOpen U) {w : E3 → V} {G : E3 → E3 →L[ℝ] V}
    (hG : LocallyIntegrableOn G U) (hwG : HasWeakGradOn w G U)
    (hw0 : ∀ᵐ x, x ∈ U → w x = 0) : ∀ᵐ x, x ∈ U → G x = 0 := by
  refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hG fun g hg hgc hgs => ?_
  refine ContinuousLinearMap.ext fun u => ?_
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast le_top)
  have hI : Integrable fun x => g x • G x := integrable_smul_of_tsupport hg1.continuous hgc hgs hG
  rw [ContinuousLinearMap.integral_apply hI]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply]
  rw [← neg_neg (∫ x, g x • G x u), ← hwG g hg hgc hgs u, neg_eq_zero]
  refine integral_eq_zero_of_ae (hw0.mono fun x hx => ?_)
  by_cases hxU : x ∈ U
  · simp [hx hxU]
  · have : fderiv ℝ g x = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h => hxU (hgs h)
    simp [this]

/-! ## UCOnTau -/

/-- **UCOnTau.** If `Ω_τ` is open, preconnected and inside one chart with a `C²` coframe, and `C`
is a nonempty open subset of `Ω_τ` (the collar), then the weak `d^s` has unique continuation on
`Ω_τ` from `C`: every field admissible on a set containing `Ω_τ`, with `d^s u = 0` a.e. on `Ω_τ`
and `u = 0` a.e. on `C`, has `u = 0` (field and gradient) a.e. on `Ω_τ`. -/
theorem ucOnTau {θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)} {Ut : Set E3} {xt : E3 → ℝ} {τ F : ℝ}
    {C : Set E3} (hU : IsOpen (Omega xt τ)) (hUr : Omega xt τ ⊆ ch.region)
    (hθc : ∀ i, ContDiffOn ℝ 2 (fun z => θ z i) (Omega xt τ)) (hθ : IsCoframe ch θ (Omega xt τ))
    (hUc : IsPreconnected (Omega xt τ)) (hUt : Omega xt τ ⊆ Ut)
    (hCo : IsOpen C) (hCU : C ⊆ Omega xt τ) (hCne : C.Nonempty) :
    UCOnAE volume xt (wds ch F) (AdmOn Ut) τ C := by
  intro u hu hd hc
  have hu' := hu.mono hUt
  have hd' : ∀ᵐ z ∂volume.restrict (Omega xt τ),
      wdsF ch F (fun y => (u y).1) (fun j y => (u y).2 j) z = 0 :=
    (ae_restrict_iff' hU.measurableSet).2 hd
  have hc' : ∀ᵐ z ∂volume.restrict C, (fun y => (u y).1) z = 0 :=
    (ae_restrict_iff' hCo.measurableSet).2 (hc.mono fun z h hz => by simp [h hz])
  have h1 := wdsF_uniqueContinuation (F := F) (v := fun y => (u y).1)
    (Dv := fun j y => (u y).2 j) (hU := hU) (hUr := hUr) (hθc := hθc)
    (hv := fun j => (hu' j).1) (hD := fun j => (hu' j).2.1) (hvD := fun j => (hu' j).2.2)
    hθ hUc hd' hCo hCU hCne hc'
  have h1' := (ae_restrict_iff' hU.measurableSet).1 h1
  have h2 : ∀ j, ∀ᵐ z, z ∈ Omega xt τ → (u z).2 j = 0 := fun j =>
    weakGrad_ae_zero hU (hu' j).2.1 (hu' j).2.2 (h1'.mono fun z h hz => by simp [h hz])
  rw [← ae_all_iff] at h2
  filter_upwards [h1', h2] with z ha hb hz
  exact Prod.ext (ha hz) (funext fun j => hb j hz)

/-! ## Extension by zero beyond `∂M` -/

/-- **The collar clause from extension by `0`.** A field vanishing a.e. outside `M` vanishes a.e.
on the collar `Ω_σ \ closure M` of the extended manifold. -/
theorem collar_zero_of_extByZero {Mset : Set E3} {xt : E3 → ℝ} {σ : ℝ} {w : E3 → WField}
    (hw : ∀ᵐ z, z ∉ Mset → w z = 0) : ∀ᵐ z, z ∈ Omega xt σ \ closure Mset → w z = 0 :=
  hw.mono fun _ h hz => h fun hm => hz.2 (subset_closure hm)

/-- The collar `Ω_σ \ closure M` is open when `Ω_σ` is, and lies in `Ω_σ`. -/
theorem collar_isOpen {Mset : Set E3} {xt : E3 → ℝ} {σ : ℝ} (h : IsOpen (Omega xt σ)) :
    IsOpen (Omega xt σ \ closure Mset) :=
  h.sdiff isClosed_closure

/-! ## The spherical shell of #1624: `Ω_τ` is an annulus, hence connected -/

/-- **An open annulus in `ℝ³` is preconnected**: the image of `(a, b) × S²` under `(r, u) ↦ r u`. -/
theorem isPreconnected_annulus {a b : ℝ} (ha : 0 ≤ a) :
    IsPreconnected {z : E3 | a < ‖z‖ ∧ ‖z‖ < b} := by
  have hS : IsPreconnected (Metric.sphere (0 : E3) 1) := by
    refine (isConnected_sphere ?_ 0 zero_le_one).isPreconnected
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  have hP := (isPreconnected_Ioo (a := a) (b := b)).prod hS
  have himg : (fun p : ℝ × E3 => p.1 • p.2) '' (Ioo a b ×ˢ Metric.sphere (0 : E3) 1) =
      {z : E3 | a < ‖z‖ ∧ ‖z‖ < b} := by
    ext z
    constructor
    · rintro ⟨⟨r, u⟩, ⟨hr, hu⟩, rfl⟩
      have hu1 : ‖u‖ = 1 := by simpa using hu
      have hr0 : 0 < r := lt_of_le_of_lt ha hr.1
      simp only [mem_ofPred_eq, norm_smul, hu1, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
      exact hr
    · rintro ⟨h1, h2⟩
      have hz : 0 < ‖z‖ := lt_of_le_of_lt ha h1
      refine ⟨(‖z‖, ‖z‖⁻¹ • z), ⟨⟨h1, h2⟩, ?_⟩, ?_⟩
      · simp [norm_smul, hz.ne']
      · simp [smul_smul, hz.ne']
  rw [← himg]
  exact hP.image _ (continuous_fst.smul continuous_snd).continuousOn

/-- The shell's boundary defining function: `‖z‖` on `‖z‖ < R`, `0` outside. -/
def shellXt (R : ℝ) (z : E3) : ℝ := if ‖z‖ < R then ‖z‖ else 0

/-- For `0 ≤ τ`, `Ω_τ` of the shell is the annulus `τ < ‖z‖ < R`. -/
theorem omega_shell {R τ : ℝ} (hτ : 0 ≤ τ) :
    Omega (shellXt R) τ = {z : E3 | τ < ‖z‖ ∧ ‖z‖ < R} := by
  ext z
  simp only [Omega, shellXt, mem_ofPred_eq]
  split_ifs with h
  · exact ⟨fun h' => ⟨h', h⟩, fun h' => h'.1⟩
  · exact ⟨fun h' => absurd h' (not_lt.2 hτ), fun h' => absurd h'.2 h⟩

theorem isOpen_omega_shell {R τ : ℝ} (hτ : 0 ≤ τ) : IsOpen (Omega (shellXt R) τ) := by
  rw [omega_shell hτ]
  exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem isPreconnected_omega_shell {R τ : ℝ} (hτ : 0 ≤ τ) :
    IsPreconnected (Omega (shellXt R) τ) := by
  rw [omega_shell hτ]; exact isPreconnected_annulus hτ

/-- **The collar of the shell is nonempty.** With `M` inside the closed ball of radius `R₀ < R`,
for `0 ≤ σ < R` the collar `Ω_σ \ closure M` contains points of norm in `(max σ R₀, R)`. -/
theorem collar_shell_nonempty {R R₀ σ : ℝ} {Mset : Set E3} (hM : Mset ⊆ Metric.closedBall 0 R₀)
    (hσ : 0 ≤ σ) (hσR : σ < R) (hR₀ : R₀ < R) :
    (Omega (shellXt R) σ \ closure Mset).Nonempty := by
  set t := (max σ R₀ + R) / 2
  have ht1 : max σ R₀ < t := by have := max_lt hσR hR₀; simp only [t]; linarith
  have ht2 : t < R := by have := max_lt hσR hR₀; simp only [t]; linarith
  have ht0 : 0 ≤ t := le_trans hσ (le_of_lt (lt_of_le_of_lt (le_max_left _ _) ht1))
  obtain ⟨u, hu⟩ : ∃ u : E3, ‖u‖ = 1 := by
    refine ⟨EuclideanSpace.single 0 1, ?_⟩; simp
  refine ⟨t • u, ?_, ?_⟩
  · rw [omega_shell hσ]
    simp only [mem_ofPred_eq, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg ht0]
    exact ⟨lt_of_le_of_lt (le_max_left _ _) ht1, ht2⟩
  · intro hc
    have := (Metric.isClosed_closedBall.closure_subset_iff.2 hM) hc
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hu, mul_one, Real.norm_eq_abs,
      abs_of_nonneg ht0] at this
    linarith [le_max_right σ R₀]

/-- **UCOnTau on the shell.** On the shell of #1624 with `0 ≤ τ < σ < R`, `M ⊆ closedBall 0 R₀`,
`R₀ < R`, and a `C²` coframe on `Ω_τ ⊆ region`, the weak `d^s` has unique continuation on `Ω_τ`
from the collar `Ω_σ \ closure M`. -/
theorem ucOnTau_shell {θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)} {Ut Mset : Set E3} {R R₀ τ σ F : ℝ}
    (hτ : 0 ≤ τ) (hτσ : τ < σ) (hσR : σ < R) (hR₀ : R₀ < R)
    (hM : Mset ⊆ Metric.closedBall 0 R₀) (hUr : Omega (shellXt R) τ ⊆ ch.region)
    (hθc : ∀ i, ContDiffOn ℝ 2 (fun z => θ z i) (Omega (shellXt R) τ))
    (hθ : IsCoframe ch θ (Omega (shellXt R) τ)) (hUt : Omega (shellXt R) τ ⊆ Ut) :
    UCOnAE volume (shellXt R) (wds ch F) (AdmOn Ut) τ (Omega (shellXt R) σ \ closure Mset) :=
  ucOnTau (isOpen_omega_shell hτ) hUr hθc hθ (isPreconnected_omega_shell hτ) hUt
    (collar_isOpen (isOpen_omega_shell (hτ.trans hτσ.le)))
    (sdiff_subset.trans (Omega_anti _ hτσ.le))
    (collar_shell_nonempty hM (hτ.trans hτσ.le) hσR hR₀)

/-! ## The cutoff on the shell (R2): `CutoffAt` is proved, not assumed -/

/-- The weak boundary condition: admissible on `Ut` and zero outside `M` (extension by `0`). -/
def ExtBdry (Ut Mset : Set E3) (w : E3 → WField) : Prop :=
  AdmOn Ut w ∧ ∀ᵐ z, z ∉ Mset → w z = 0

/-- The radial cutoff `χ = smoothTransition ((‖z‖² − a)/(b − a))`: `0` on `‖z‖² ≤ a`, `1` on
`‖z‖² ≥ b`. -/
def radCut (a b : ℝ) (z : E3) : ℝ := Real.smoothTransition ((‖z‖ ^ 2 - a) / (b - a))

theorem contDiff_radCut (a b : ℝ) {n : ℕ∞} : ContDiff ℝ n (radCut a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const |>.div_const _)

theorem radCut_eq_one {a b : ℝ} (hab : a < b) {z : E3} (hz : b ≤ ‖z‖ ^ 2) : radCut a b z = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)

theorem radCut_eq_zero {a b : ℝ} (hab : a < b) {z : E3} (hz : ‖z‖ ^ 2 ≤ a) : radCut a b z = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- On the open set `‖z‖² > b` the cutoff is locally `1`, so its derivative vanishes. -/
theorem fderiv_radCut_eq_zero {a b : ℝ} (hab : a < b) {z : E3} (hz : b < ‖z‖ ^ 2) :
    fderiv ℝ (radCut a b) z = 0 := by
  have ho : IsOpen {y : E3 | b < ‖y‖ ^ 2} := isOpen_lt continuous_const (by fun_prop)
  have he : radCut a b =ᶠ[nhds z] fun _ => (1 : ℝ) :=
    Filter.eventually_of_mem (ho.mem_nhds hz) fun y hy => radCut_eq_one hab (le_of_lt hy)
  rw [he.fderiv_eq]; exact fderiv_const_apply _

/-- The cut-off weak field `(χ v, χ Dv + ∇χ ⊗ v)`. -/
def cutField (χ : E3 → ℝ) (v : E3 → WField) : E3 → WField := fun z =>
  ((χ z : ℂ) • (v z).1, fun j => cutGrad χ (fun y => (v y).1) (fun j y => (v y).2 j) j z)

/-- The cutoff keeps admissibility (on an open `Ut`, for a `C¹` cutoff). -/
theorem AdmOn.cut {Ut : Set E3} (hUt : IsOpen Ut) {χ : E3 → ℝ} (hχ : ContDiff ℝ 1 χ)
    {v : E3 → WField} (hv : AdmOn Ut v) : AdmOn Ut (cutField χ v) := fun j => by
  obtain ⟨a, b, c⟩ := hv j
  have hcl := hUt.isLocallyClosed
  have hχc : ContinuousOn (fun z => (χ z : ℂ)) Ut :=
    (Complex.continuous_ofReal.comp hχ.continuous).continuousOn
  have hdc : Continuous fun z => (fderiv ℝ χ z).smulRight (1 : ℂ) :=
    (ContinuousLinearMap.smulRightL ℝ E3 ℂ |>.flip 1).continuous.comp
      (hχ.continuous_fderiv one_ne_zero)
  refine ⟨?_, ?_, ?_⟩
  · have e : (fun z => (cutField χ v z).1 j) = fun z => (χ z : ℂ) • (v z).1 j := by
      funext z; simp [cutField]
    rw [e]; exact a.continuousOn_smul hcl hχc
  · have e : (fun z => (cutField χ v z).2 j) = fun z =>
        χ z • (v z).2 j + (v z).1 j • (fderiv ℝ χ z).smulRight (1 : ℂ) := by
      funext z
      simp only [cutField, cutGrad]
      congr 1
      ext u
      simp [mul_comm]
    rw [e]
    refine LocallyIntegrableOn.add ?_ (a.smul_continuousOn hcl hdc.continuousOn)
    exact b.continuousOn_smul hcl hχ.continuous.continuousOn
  · exact hasWeakGradOn_cutoff hUt hχ.contDiffOn (fun j => (hv j).1) (fun j => (hv j).2.1)
      (fun j => (hv j).2.2) j

/-- The cutoff keeps the extension by `0`. -/
theorem cutField_eq_zero {χ : E3 → ℝ} {v : E3 → WField} {z : E3} (hz : v z = 0) :
    cutField χ v z = 0 := by
  have h1 : (v z).1 = 0 := by rw [hz]; rfl
  have h2 : ∀ j, (v z).2 j = 0 := fun j => by rw [hz]; rfl
  refine Prod.ext ?_ (funext fun j => ?_)
  · simp [cutField, h1]
  · simp only [cutField, cutGrad, h1, h2]
    ext u
    simp

/-- Where `χ = 1` and `∇χ = 0`, the cut-off field is the field. -/
theorem cutField_eq_self {χ : E3 → ℝ} {v : E3 → WField} {z : E3} (h1 : χ z = 1)
    (h0 : fderiv ℝ χ z = 0) : cutField χ v z = v z := by
  refine Prod.ext (by simp [cutField, h1]) (funext fun j => ?_)
  simp [cutField, cutGrad, h1, h0]

/-- **The cutoff on the shell exists** (`CutoffAt` of `TauChartFamily3D`). For `0 ≤ τ`, `0 < ε`,
the radial cutoff with `a = (τ + ε/3)²`, `b = (τ + 2ε/3)²` is `1` on `Ω_{τ+ε}` with vanishing
derivative there, so `u = χ v` agrees with `v`, field and weak `d^s`, on `Ω_{τ+ε}`; `u` keeps the
boundary condition. -/
theorem cutoffAt_shell {Ut Mset : Set E3} (hUt : IsOpen Ut) {R τ ε F : ℝ} (hτ : 0 ≤ τ)
    (hε : 0 < ε) {v : E3 → WField} (hv : ExtBdry Ut Mset v) :
    CutoffAt volume (shellXt R) (wds ch F) (ExtBdry Ut Mset) τ ε v := by
  set a := (τ + ε / 3) ^ 2
  set b := (τ + 2 * ε / 3) ^ 2
  have hab : a < b := by simp only [a, b]; nlinarith
  have hin : ∀ z ∈ Omega (shellXt R) (τ + ε), b < ‖z‖ ^ 2 := fun z hz => by
    rw [omega_shell (by linarith)] at hz
    have : τ + 2 * ε / 3 < ‖z‖ := by linarith [hz.1]
    simp only [b]; nlinarith
  refine ⟨cutField (radCut a b) v, ⟨hv.1.cut hUt (contDiff_radCut a b),
    hv.2.mono fun z h hz => cutField_eq_zero (h hz)⟩, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun z hz =>
      cutField_eq_self (radCut_eq_one hab (hin z hz).le) (fderiv_radCut_eq_zero hab (hin z hz))
  · exact Filter.Eventually.of_forall fun z hz =>
      wdsF_cutoff_eq F (radCut_eq_one hab (hin z hz).le) (fderiv_radCut_eq_zero hab (hin z hz))

/-- The cutoff is supported in `Ω_τ`: it vanishes where `‖z‖ ≤ τ + ε/3`. -/
theorem radCut_support_shell {τ ε : ℝ} (hτ : 0 ≤ τ) (hε : 0 < ε) {z : E3}
    (hz : ‖z‖ ≤ τ + ε / 3) : radCut ((τ + ε / 3) ^ 2) ((τ + 2 * ε / 3) ^ 2) z = 0 :=
  radCut_eq_zero (by nlinarith) (pow_le_pow_left₀ (norm_nonneg _) hz 2)

/-! ## UCOnTau in Euclidean coordinates on the whole annulus (plan owner, 22:00Z)

#1691's core `killing_weak_uniqueContinuation` is chart-free. A Euclidean weak field is a covector
`w` with its weak gradient `G`; its symmetric derivative is `G(u,v) + G(v,u) − 2 w(Γ(u,v))`
(twice `d^s w`), with `Γ` the Euclidean Christoffel symbols of the metric (`C³` for a `C⁴`
metric; `C¹` is used). One application of the UC on the whole connected `Ω_τ`, from the outer
collar, gives `UCOnAE`; no chart and no chaining along cap overlaps. The fields are the true,
unconjugated ones (`F = 0`), so caps with different `e^{F/x}` glue (`glue_euclid`). -/

/-- A Euclidean weak field at a point: a covector and its weak gradient. -/
abbrev EField := (E3 →L[ℝ] ℂ) × (E3 →L[ℝ] E3 →L[ℝ] ℂ)

/-- Twice the Euclidean `d^s` of a weak field. -/
def edsE (Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3) (w : E3 → EField) : E3 → E3 → E3 → ℂ :=
  fun z u v => (w z).2 u v + (w z).2 v u - 2 * (w z).1 (Γ z u v)

theorem edsE_add (Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3) (u w : E3 → EField) :
    edsE Γ (u + w) = edsE Γ u + edsE Γ w := by
  funext z a b
  simp only [edsE, Pi.add_apply, Prod.fst_add, Prod.snd_add, ContinuousLinearMap.add_apply]
  ring

/-- Euclidean admissibility on `U`: `w ∈ W^{1,1}_loc(U)` with gradient `G`. -/
def AdmE (U : Set E3) (w : E3 → EField) : Prop :=
  LocallyIntegrableOn (fun z => (w z).1) U ∧ LocallyIntegrableOn (fun z => (w z).2) U ∧
    HasWeakGradOn (fun z => (w z).1) (fun z => (w z).2) U

theorem AdmE.sub {U : Set E3} {u w : E3 → EField} (hu : AdmE U u) (hw : AdmE U w) :
    AdmE U (u - w) := by
  obtain ⟨a₁, b₁, c₁⟩ := hu
  obtain ⟨a₂, b₂, c₂⟩ := hw
  refine ⟨a₁.sub a₂, b₁.sub b₂, fun ψ h1 h2 h3 e => ?_⟩
  have hI : ∀ f : E3 → (E3 →L[ℝ] ℂ), LocallyIntegrableOn f U →
      Integrable fun x => fderiv ℝ ψ x e • f x := fun f hf =>
    integrable_smul_of_tsupport (((h1.of_le (by exact_mod_cast le_top) : ContDiff ℝ 1 ψ)
      |>.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (h2.fderiv_apply (𝕜 := ℝ) e) ((tsupport_fderiv_apply_subset ℝ e).trans h3) hf
  have hJ : ∀ g : E3 → (E3 →L[ℝ] E3 →L[ℝ] ℂ), LocallyIntegrableOn g U →
      Integrable fun x => ψ x • g x e := fun g hg =>
    integrable_smul_of_tsupport h1.continuous h2 h3 (fun x hx => by
      obtain ⟨t, ht, hi'⟩ := hg x hx
      exact ⟨t, ht, (ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℂ) e).integrable_comp hi'⟩)
  simp only [Pi.sub_apply, Prod.fst_sub, Prod.snd_sub, ContinuousLinearMap.sub_apply, smul_sub]
  rw [integral_sub (hI _ a₁) (hI _ a₂), integral_sub (hJ _ b₁) (hJ _ b₂),
    c₁ ψ h1 h2 h3 e, c₂ ψ h1 h2 h3 e]
  abel

theorem AdmE.mono {U V : Set E3} {w : E3 → EField} (hw : AdmE U w) (hVU : V ⊆ U) : AdmE V w :=
  ⟨hw.1.mono_set hVU, hw.2.1.mono_set hVU, fun ψ h1 h2 h3 => hw.2.2 ψ h1 h2 (h3.trans hVU)⟩

/-- **Euclidean unique continuation on an open preconnected `U`** for the full weak field. -/
theorem euclid_uc {Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3} {U W : Set E3} (hΓ : ContDiffOn ℝ 1 Γ U)
    (hU : IsOpen U) (hUc : IsPreconnected U) {w : E3 → EField} (hw : AdmE U w)
    (hd : ∀ᵐ z, z ∈ U → edsE Γ w z = 0) (hWo : IsOpen W) (hWU : W ⊆ U) (hWne : W.Nonempty)
    (hW : ∀ᵐ z, z ∈ W → w z = 0) : ∀ᵐ z, z ∈ U → w z = 0 := by
  have hK : ∀ᵐ x ∂volume.restrict U, ∀ u v,
      (w x).2 u v + (w x).2 v u = 2 * (w x).1 (Γ x u v) := by
    rw [ae_restrict_iff' hU.measurableSet]
    filter_upwards [hd] with x hx hxU u v
    have := congrFun (congrFun (hx hxU) u) v
    simp only [edsE] at this
    exact sub_eq_zero.1 this
  have hW' : ∀ᵐ x ∂volume.restrict W, (w x).1 = 0 :=
    (ae_restrict_iff' hWo.measurableSet).2 (hW.mono fun z h hz => by rw [h hz]; rfl)
  have h1 := (ae_restrict_iff' hU.measurableSet).1
    (killing_weak_uniqueContinuation hΓ hU hUc hw.1 hw.2.1 hw.2.2 hK hWo hWU hWne hW')
  have h2 := weakGrad_ae_zero hU hw.2.1 hw.2.2 h1
  filter_upwards [h1, h2] with z ha hb hz
  exact Prod.ext (ha hz) (hb hz)

/-- **UCOnTau (Euclidean).** On a connected open `Ω_τ` with `Γ` `C¹` there, the Euclidean `d^s` of
the unconjugated field has unique continuation on `Ω_τ` from any nonempty open `C ⊆ Ω_τ`. -/
theorem ucOnTau_euclid {Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3} {Ut : Set E3} {xt : E3 → ℝ} {τ : ℝ}
    {C : Set E3} (hU : IsOpen (Omega xt τ)) (hΓ : ContDiffOn ℝ 1 Γ (Omega xt τ))
    (hUc : IsPreconnected (Omega xt τ)) (hUt : Omega xt τ ⊆ Ut)
    (hCo : IsOpen C) (hCU : C ⊆ Omega xt τ) (hCne : C.Nonempty) :
    UCOnAE volume xt (edsE Γ) (AdmE Ut) τ C := fun u hu hd hc =>
  euclid_uc hΓ hU hUc (hu.mono hUt) hd hCo hCU hCne hc

/-- **UCOnTau on the shell, Euclidean.** `0 ≤ τ < σ < R`, `M ⊆ closedBall 0 R₀`, `R₀ < R`,
`Γ` `C¹` on the annulus `Ω_τ`: unique continuation on `Ω_τ` from the collar `Ω_σ \ closure M`.
No chart hypothesis. -/
theorem ucOnTau_shell_euclid {Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3} {Ut Mset : Set E3} {R R₀ τ σ : ℝ}
    (hτ : 0 ≤ τ) (hτσ : τ < σ) (hσR : σ < R) (hR₀ : R₀ < R) (hM : Mset ⊆ Metric.closedBall 0 R₀)
    (hΓ : ContDiffOn ℝ 1 Γ (Omega (shellXt R) τ)) (hUt : Omega (shellXt R) τ ⊆ Ut) :
    UCOnAE volume (shellXt R) (edsE Γ) (AdmE Ut) τ (Omega (shellXt R) σ \ closure Mset) :=
  ucOnTau_euclid (isOpen_omega_shell hτ) hΓ (isPreconnected_omega_shell hτ) hUt
    (collar_isOpen (isOpen_omega_shell (hτ.trans hτσ.le)))
    (sdiff_subset.trans (Omega_anti _ hτσ.le))
    (collar_shell_nonempty hM (hτ.trans hτσ.le) hσR hR₀)

/-- **Gluing unconjugated cap fields (GlueCaps, Euclidean, `F = 0`).** Two Euclidean fields with
equal `d^s` a.e. on a connected open overlap `U`, agreeing on a nonempty open `W ⊆ U`, agree a.e.
on `U`. Each cap's own `e^{F/x}` has been removed, so this is the same single UC. -/
theorem glue_euclid {Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3} {U W : Set E3} (hΓ : ContDiffOn ℝ 1 Γ U)
    (hU : IsOpen U) (hUc : IsPreconnected U) {w₁ w₂ : E3 → EField} (h₁ : AdmE U w₁)
    (h₂ : AdmE U w₂) (heq : ∀ᵐ z, z ∈ U → edsE Γ w₁ z = edsE Γ w₂ z) (hWo : IsOpen W)
    (hWU : W ⊆ U) (hWne : W.Nonempty) (hW : ∀ᵐ z, z ∈ W → w₁ z = w₂ z) :
    ∀ᵐ z, z ∈ U → w₁ z = w₂ z := by
  have hsub : ∀ z, edsE Γ (w₁ - w₂) z = edsE Γ w₁ z - edsE Γ w₂ z := fun z => by
    have := congrFun (edsE_add Γ (w₁ - w₂) w₂) z
    rw [sub_add_cancel, Pi.add_apply] at this
    rw [this]; abel
  have h := euclid_uc hΓ hU hUc (h₁.sub h₂) (heq.mono fun z h hz => by rw [hsub, h hz, sub_self])
    hWo hWU hWne (hW.mono fun z h hz => by simp [h hz])
  exact h.mono fun z h hz => sub_eq_zero.1 (h hz)

/-! ## Control: on two disjoint annuli unique continuation fails -/

/-- The union of the annuli `1 < ‖z‖ < 2` and `3 < ‖z‖ < 4` (not connected). -/
def twoAnnuli : Set E3 :=
  {z : E3 | 1 < ‖z‖ ∧ ‖z‖ < 2} ∪ {z : E3 | 3 < ‖z‖ ∧ ‖z‖ < 4}

/-- The field `χ(z) c`, `χ = radCut 4 9`, `c = dz₀`: `0` on the inner annulus, `c` on the outer. -/
def twoAnnuliField (z : E3) : EField :=
  ((radCut 4 9 z : ℂ) • (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 3))), 0)

/-- **UC needs connectedness.** With `Γ = 0`, the field `twoAnnuliField` is admissible on
`twoAnnuli` with `d^s = 0` there and vanishes on the open inner annulus, yet it does not vanish
a.e. on `twoAnnuli`. Every hypothesis of `euclid_uc` holds except `IsPreconnected`. -/
theorem euclid_uc_needs_connected :
    IsOpen twoAnnuli ∧ AdmE twoAnnuli twoAnnuliField ∧
      (∀ z, edsE (fun _ => 0) twoAnnuliField z = 0) ∧
      (∀ z ∈ {z : E3 | 1 < ‖z‖ ∧ ‖z‖ < 2}, twoAnnuliField z = 0) ∧
      ¬ ∀ᵐ z, z ∈ twoAnnuli → twoAnnuliField z = 0 := by
  set c : E3 →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 3))
  have hA : IsOpen {z : E3 | 1 < ‖z‖ ∧ ‖z‖ < 2} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hB : IsOpen {z : E3 | 3 < ‖z‖ ∧ ‖z‖ < 4} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hO : IsOpen twoAnnuli := hA.union hB
  have hf : ContDiff ℝ 1 fun z => (radCut 4 9 z : ℂ) • c :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_radCut 4 9)).smul contDiff_const
  have hloc : ∀ z ∈ twoAnnuli, (fun y => (radCut 4 9 y : ℂ) • c) =ᶠ[nhds z]
      fun _ => (radCut 4 9 z : ℂ) • c := by
    rintro z (hz | hz)
    · have hin : IsOpen {y : E3 | ‖y‖ ^ 2 < 4} := isOpen_lt (by fun_prop) continuous_const
      have hz4 : ‖z‖ ^ 2 < 4 := by nlinarith [hz.1, hz.2, norm_nonneg z]
      filter_upwards [hin.mem_nhds hz4] with y hy
      rw [radCut_eq_zero (by norm_num) hy.le, radCut_eq_zero (by norm_num) hz4.le]
    · have hout : IsOpen {y : E3 | 9 < ‖y‖ ^ 2} := isOpen_lt continuous_const (by fun_prop)
      have hz9 : 9 < ‖z‖ ^ 2 := by nlinarith [hz.1, hz.2, norm_nonneg z]
      filter_upwards [hout.mem_nhds hz9] with y hy
      rw [radCut_eq_one (by norm_num) hy.le, radCut_eq_one (by norm_num) hz9.le]
  have hd0 : ∀ z ∈ twoAnnuli, fderiv ℝ (fun y => (radCut 4 9 y : ℂ) • c) z = 0 := fun z hz => by
    rw [(hloc z hz).fderiv_eq]; exact fderiv_const_apply _
  refine ⟨hO, ⟨?_, ?_, ?_⟩, fun z => ?_, fun z hz => ?_, fun h => ?_⟩
  · exact hf.continuous.continuousOn.locallyIntegrableOn hO.measurableSet
  · exact continuousOn_const.locallyIntegrableOn hO.measurableSet
  · exact (MathlibExt.Analysis.Scattering.CollarPoincareDensity3D.hasWeakGradOn_of_contDiff hf twoAnnuli).congr fun z hz => hd0 z hz
  · funext u v; simp [edsE, twoAnnuliField]
  · have hz4 : ‖z‖ ^ 2 ≤ 4 := by nlinarith [hz.1, hz.2, norm_nonneg z]
    simp [twoAnnuliField, radCut_eq_zero (by norm_num : (4 : ℝ) < 9) hz4]
  · -- the outer annulus has positive measure, and the field is `c ≠ 0` there
    have hne : ({z : E3 | 3 < ‖z‖ ∧ ‖z‖ < 4}).Nonempty := by
      refine ⟨(7 / 2 : ℝ) • EuclideanSpace.single 0 1, ?_⟩
      simp only [mem_ofPred_eq, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_eq_abs]
      norm_num
    have hpos := hB.measure_pos volume hne
    have h0 : volume {z : E3 | 3 < ‖z‖ ∧ ‖z‖ < 4} = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 (h.mono fun z hz hzB => ?_)
      have hz9 : 9 ≤ ‖z‖ ^ 2 := by nlinarith [hzB.1, hzB.2, norm_nonneg z]
      have := congrArg (fun p : EField => p.1 (EuclideanSpace.single 0 1)) (hz (Or.inr hzB))
      simp [twoAnnuliField, radCut_eq_one (by norm_num : (4 : ℝ) < 9) hz9] at this
    exact hpos.ne' h0

end MathlibExt.Analysis.Scattering.UCOnTau3D
