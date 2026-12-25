/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovStabilityModes3D
public import MathlibExt.Analysis.Scattering.CurvedPestovModeEstimateAlpha3D

/-!
# Tail estimate with a source term under `α`-controlled curvature (TENSOR-TOMO-POS-3D, rung 3)

The `α`-version of `wNormSq_quad_add_mode_one_le` (AH104): `g = e^{2μ}δ` on `Ω ⊆ ℝ³` open convex,
curvature `α`-controlled with `α > 3/8` (`AlphaControlledOn`, which allows `K > 0`), `w` admissible
and `G − X w` a quadratic form on every fibre sphere over `Ω`. Then

  `‖G − X w + X w₁‖² ≤ 2 ‖G‖² + (2/3 + 12/(32α − 12)) ‖∇ᵥ G‖²`.

This is an analogue of Paternain–Salo–Uhlmann (Math. Ann. 2015, arXiv:1404.7009) Thm 9.1, which is
stated for closed Anosov manifolds, for `n = 3`, `m = 2` on a convex domain with boundary
(`w = 0` over `∂Ω`) and with a source term; steps 2–3 below follow our own route.
AH104 telescoped PSU Lemma 5.3 over all modes, which needs `K ≤ 0`
(the `α`-threshold of Lemma 5.3 tends to `1`). Here one Pestov identity is applied to the whole
tail `u = w − w₁`, as in PSU §9:

1. Pestov for `u` and `α`-control: `‖∇ᵥ X u‖² − 2‖X u‖² ≥ α ‖𝐗 ∇ᵥ u‖²`.
2. One test field (in place of PSU Lemma 4.3): for `ψ = (X u)₂`, `⟨𝐗∇ᵥu, ∇ᵥψ⟩ = 8 ‖ψ‖²` (only
   `u₁ = 0` is used; PSU Lemma 4.4 for the tail is replaced by moving every derivative onto `u`),
   so `‖𝐗∇ᵥu‖² ≥ ‖∇ᵥ(4/3 ψ)‖²`-type bound `(32/3) ‖ψ‖²`.
3. Mode split of the vertical energy: `‖∇ᵥ X u‖² − 2‖X u‖² ≤ 4‖ψ‖² + ‖∇ᵥ G‖²`, because the
   modes `≥ 3` of `X u` and `G` agree over `Ω` (`G − X u` has modes `0, 2` only).
4. Hence `(32α/3 − 4) ‖ψ‖² ≤ ‖∇ᵥ G‖²`, and `G − X w + X w₁ = G₀ + G₂ − ψ` over `Ω`.

## Main results
* `normSq_covX_vgrad_ge_mode_two`: step 2.
* `alpha_mul_normSq_covX_le`: step 1.
* `vEnergy_tail_split`: the mode split used in step 3.
* `wNormSq_quad_add_mode_one_le_alpha`: the tail estimate; `wNormSq_quad_add_mode_one_le_half`
  is the case `α = 1/2` (constant `11/3`).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovStability3D

open MeasureTheory Set Filter Topology Metric
open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

noncomputable section

local notation "P3" => CurvedPestovTensorTomography3D.Phase 3
local notation "E3" => CurvedPestovTensorTomography3D.Ed 3

/-! ### Bookkeeping -/

/-- The integral of a pointwise linear combination of integrable terms with known integrals. -/
lemma setIntegral_eq_of_pointwise {S : Set P3} {T : P3 → ℝ} {n : ℕ} (F : Fin n → P3 → ℝ)
    (c v : Fin n → ℝ) (hFi : ∀ i, Integrable (F i) (volume.restrict S))
    (hv : ∀ i, ∫ p in S, F i p = v i) (hpt : ∀ p, T p = ∑ i, c i * F i p) :
    ∫ p in S, T p = ∑ i, c i * v i := by
  rw [integral_congr_ae (Eventually.of_forall hpt),
    integral_finsetSum _ fun i _ => (hFi i).const_mul _]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, hv i]

/-! ### Fibre modes: self-adjointness, idempotence, regularity -/

/-- The sphere projection is self-adjoint: `∫ h · P h' = ∫ P h · P h'`. -/
lemma integral_mul_sphProj_mixed (k : ℕ) {h h' : E3 → ℝ}
    (hm : MemLp (fun s : sphere (0 : E3) 1 => h s) 2 sphMeas) :
    ∫ s, h s * sphProj k h' s ∂sphMeas = ∫ s, sphProj k h s * sphProj k h' s ∂sphMeas := by
  have e1 : ∫ s, h s * sphProj k h' s ∂sphMeas =
      inner ℝ (toL2 h) ((harmL2 k).starProjection (toL2 h')) := by
    rw [← polyL2_sphProjPoly, inner_toL2_polyL2 hm]; rfl
  have e2 : ∫ s, sphProj k h s * sphProj k h' s ∂sphMeas =
      inner ℝ ((harmL2 k).starProjection (toL2 h)) ((harmL2 k).starProjection (toL2 h')) := by
    rw [← polyL2_sphProjPoly, ← polyL2_sphProjPoly, inner_polyL2]; rfl
  rw [e1, e2, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)]

/-- **Self-adjointness of `fibreProj k` over `Ω`** in `L²(Ω × ℝ³, e^{3μ}|ξ|²)`. -/
lemma setIntegral_mul_fibreProj {μ : E3 → ℝ} (hμ : Continuous μ) (Ω : Set E3) (k : ℕ)
    {f g : P3 → ℝ} (hf : Continuous f) (hg : Continuous g) (hfc : HasCompactSupport f)
    {a : ℝ} (ha : 0 < a) (hfz : ∀ x ξ, ‖ξ‖ < a → f (x, ξ) = 0)
    (hgz : ∀ x ξ, ‖ξ‖ < a → g (x, ξ) = 0) :
    ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * nsq p.2 * (f p * fibreProj k g p) =
      ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * nsq p.2 * (fibreProj k f p * fibreProj k g p) := by
  have hfk := continuous_fibreProj hf ha hfz k
  have hgk := continuous_fibreProj hg ha hgz k
  have c1 : Continuous fun p : P3 => Real.exp (3 * μ p.1) * nsq p.2 * (f p * fibreProj k g p) :=
    (continuous_wWeight hμ).mul (hf.mul hgk)
  have c2 : Continuous fun p : P3 =>
      Real.exp (3 * μ p.1) * nsq p.2 * (fibreProj k f p * fibreProj k g p) :=
    (continuous_wWeight hμ).mul (hfk.mul hgk)
  have s1 : HasCompactSupport fun p : P3 =>
      Real.exp (3 * μ p.1) * nsq p.2 * (f p * fibreProj k g p) :=
    hfc.mono fun p hp h0 => hp (by simp [h0])
  have s2 : HasCompactSupport fun p : P3 =>
      Real.exp (3 * μ p.1) * nsq p.2 * (fibreProj k f p * fibreProj k g p) :=
    (hasCompactSupport_fibreProj hfc k).mono fun p hp h0 => hp (by simp [h0])
  have i1 := (c1.integrable_of_hasCompactSupport (μ := volume) s1).integrableOn (s := Ω ×ˢ univ)
  have i2 := (c2.integrable_of_hasCompactSupport (μ := volume) s2).integrableOn (s := Ω ×ˢ univ)
  rw [Measure.volume_eq_prod] at i1 i2 ⊢
  rw [setIntegral_prod _ i1, setIntegral_prod _ i2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Measure.restrict_univ]
  refine integral_eq_of_sphere (integrable_slice c1 s1 x) (integrable_slice c2 s2 x)
    fun r hr => ?_
  have hn : ∀ t : sphere (0 : E3) 1, nsq (r • (t : E3)) = r ^ 2 := fun t => by
    rw [nsq_eq_norm_sq, norm_smul_sphere hr t]
  simp only [hn, fibreProj_smul_sphere k g x hr, fibreProj_smul_sphere k f x hr]
  rw [integral_const_mul, integral_const_mul]
  congr 1
  exact integral_mul_sphProj_mixed k (h := fun η => f (x, r • η)) (h' := fun η => g (x, r • η))
    (memLp_sphere_slice hf x r)

/-- **Idempotence of the fibre modes.** -/
lemma fibreProj_fibreProj (j k : ℕ) (w : P3 → ℝ) (p : P3) :
    fibreProj j (fibreProj k w) p = if j = k then fibreProj k w p else 0 := by
  by_cases hp : p.2 = 0
  · obtain ⟨x, ξ⟩ := p
    simp only at hp
    subst hp
    by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp [fibreProj, hj, hk]
  · have hr : 0 < ‖p.2‖ := norm_pos_iff.2 hp
    rw [fibreProj_of_ne hp, sphProj, sphProjPoly_fibreProj j k w p.1 hr]
    split_ifs with h
    · subst h; rw [fibreProj_of_ne hp, sphProj]
    · simp [evalE]

/-- `∇ᵥ` of a fibre mode of a `C¹` function vanishing near `ξ = 0` is `C¹` (the mode is smooth
along the fibre spheres; only the radial coefficients carry the regularity of the function). -/
lemma contDiff_vgrad_fibreProj {g : P3 → ℝ} (hg : ContDiff ℝ 1 g) {a : ℝ} (ha : 0 < a)
    (hz : ∀ x ξ, ‖ξ‖ < a → g (x, ξ) = 0) (k : ℕ) (i : Fin 3) :
    ContDiff ℝ 1 (fun p => vgrad (fibreProj k g) p i) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : ‖p.2‖ < a
  · have hU : IsOpen {q : P3 | ‖q.2‖ < a} :=
      isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
    have h0 : (fun q => vgrad (fibreProj k g) q i) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [hU.mem_nhds hp] with q hq
      have hq0 : fibreProj k g =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [hU.mem_nhds hq] with q' hq'
        exact fibreProj_annulus hz k q'.1 q'.2 hq'
      simp [vgrad, dd_eq_zero_of_eventually hq0]
    exact contDiffAt_const.congr_of_eventuallyEq h0
  · have hp0 : p.2 ≠ 0 := fun h => hp (by simpa [h] using ha)
    have hU : IsOpen {q : P3 | q.2 ≠ 0} := isOpen_ne.preimage continuous_snd
    have he : (fun q => vgrad (fibreProj k g) q i) =ᶠ[𝓝 p] fun q =>
        ∑ b, radCoef k (harmBasis k b) g (q.1, ‖q.2‖) *
          evalE (vgradPoly k (harmBasis k b) i) q.2 := by
      filter_upwards [hU.mem_nhds hp0] with q hq
      exact vgrad_fibreProj k hg hq i
    refine ContDiffAt.congr_of_eventuallyEq ?_ he
    refine ContDiffAt.sum fun b _ => ContDiffAt.mul ?_
      ((contDiff_evalE _).comp contDiff_snd).contDiffAt
    have hn : ContDiffAt ℝ 1 (fun q : P3 => ‖q.2‖) p :=
      (contDiffAt_norm ℝ hp0).comp p contDiffAt_snd
    have hpair : ContDiffAt ℝ 1 (fun q : P3 => (q.1, ‖q.2‖)) p := contDiffAt_fst.prodMk hn
    have hs : ContDiffAt ℝ 1 (fun q : P3 => sphCoef (harmBasis k b) g (q.1, ‖q.2‖)) p :=
      ((contDiff_sphCoef hg (harmBasis k b)).contDiffAt).comp p hpair
    have hinv : ContDiffAt ℝ 1 (fun q : P3 => (‖q.2‖⁻¹) ^ k) p :=
      (hn.inv (norm_ne_zero_iff.mpr hp0)).pow k
    exact hs.mul hinv

lemma contDiff_divV_vgrad_one {u : P3 → ℝ} (hu : ContDiff ℝ 3 u) :
    ContDiff ℝ 1 (divV (vgrad u)) := by
  have h1 : ∀ e, ContDiff ℝ 2 (fun p => dd e u p) := fun e =>
    (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hs : ∀ i : Fin 3, ContDiff ℝ 2 fun p : P3 => p.2 i := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).comp contDiff_snd
  have hP : ∀ k, ContDiff ℝ 2 fun p : P3 => projM p.2 (vgrad u p) k := fun k => by
    have := h1 (eξ 0); have := h1 (eξ 1); have := h1 (eξ 2)
    have := hs 0; have := hs 1; have := hs 2; have := hs k; have := h1 (eξ k)
    simp only [projM, vgrad, nsq, Fin.sum_univ_three]; fun_prop
  have e : divV (vgrad u) = fun q => ∑ k, dd (eξ k) (fun p => projM p.2 (vgrad u p) k) q := rfl
  rw [e]
  exact ContDiff.sum fun k _ =>
    ((hP k).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma divV_vgrad_eq_zero_of_slice {u : P3 → ℝ} (hu : ContDiff ℝ 2 u) {x : E3}
    (hx : ∀ ξ, u (x, ξ) = 0) (ξ : E3) : divV (vgrad u) (x, ξ) = 0 := by
  have h0 : ∀ k, dd (eξ k) (fun p => projM p.2 (vgrad u p) k) (x, ξ) = 0 := fun k => by
    rw [dd_eξ_eq _ ((contDiff_projM_vgrad hu k).differentiable one_ne_zero)]
    have : (fun ξ' => projM ((x, ξ') : P3).2 (vgrad u (x, ξ')) k) = fun _ => 0 :=
      funext fun ξ' => by
        simp [projM, vgrad_eq_zero_of_slice (hu.differentiable (by norm_num)) hx ξ']
    simp [this]
  simp [divV, h0]

/-! ### Step 2: one test field for the tail -/

/-- **The `l = 2` test field** (replaces PSU Lemma 4.3 for `m = 2`). For `u` admissible with
`u₁ = 0` and `ψ = (X u)₂`: `‖𝐗 ∇ᵥ u‖² ≥ (32/3) ‖ψ‖²`. The proof computes
`⟨𝐗∇ᵥu, ∇ᵥψ⟩ = 8 ‖ψ‖²` with every derivative moved onto `u` (`u ∈ C³`, `ψ ∈ C²`), then expands
`‖𝐗∇ᵥu − (4/3)∇ᵥψ‖² ≥ 0`. -/
theorem normSq_covX_vgrad_ge_mode_two {μ : E3 → ℝ} (hμ : ContDiff ℝ 3 μ) {Ω : Set E3}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) {u : P3 → ℝ} (hA : PestovAdmissible Ω u)
    (hu1 : ∀ p, fibreProj 1 u p = 0) :
    32 / 3 * wNormSq μ Ω (fibreProj 2 (geoX μ u)) ≤
      ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * ∑ i, covX μ (vgrad u) p i ^ 2 := by
  have hμ2 : ContDiff ℝ 2 μ := hμ.of_le (by norm_num)
  have hμ1 : Differentiable ℝ μ := hμ.differentiable (by norm_num)
  have hdμ := dμ_differentiable_of_contDiff hμ2
  obtain ⟨hu3, hc, hb, b, hb0, hz⟩ := hA
  have hu2 : ContDiff ℝ 2 u := hu3.of_le (by norm_num)
  have hu1' : ContDiff ℝ 1 u := hu3.of_le (by norm_num)
  have hcont := hμ.continuous
  -- the functions
  set Y : P3 → ℝ := geoX μ u with hYdef
  have hY : ContDiff ℝ 2 Y := contDiff_geoX_three hμ hu3
  have hYc : HasCompactSupport Y := hasCompactSupport_geoX μ hc
  have hYz : ∀ x ξ, ‖ξ‖ < b → Y (x, ξ) = 0 := geoX_eq_zero_of_annulus μ hz
  set ψ : P3 → ℝ := fibreProj 2 Y with hψdef
  have hψ : ContDiff ℝ 2 ψ := contDiff_fibreProj hY hb0 hYz 2
  have hψc : HasCompactSupport ψ := hasCompactSupport_fibreProj hYc 2
  have hψz : ∀ x ξ, ‖ξ‖ < b → ψ (x, ξ) = 0 := fibreProj_annulus hYz 2
  have hψe : ∀ p, divV (vgrad ψ) p = -((2 : ℝ) * (2 + 1)) * nsq p.2 * ψ p := fun p => by
    have := divV_vgrad_fibreProj (hY.of_le (by norm_num)) hb0 hYz 2 p
    simpa using this
  set Xψ : P3 → ℝ := geoX μ ψ with hXψdef
  have hXψ : ContDiff ℝ 1 Xψ := contDiff_geoX hμ2 hψ
  have hXψc : HasCompactSupport Xψ := hasCompactSupport_geoX μ hψc
  have hXψz : ∀ x ξ, ‖ξ‖ < b → Xψ (x, ξ) = 0 := geoX_eq_zero_of_annulus μ hψz
  set A : P3 → ℝ := fibreProj 3 Xψ with hAdef
  set B : P3 → ℝ := fibreProj 1 Xψ with hBdef
  have hA1 : ContDiff ℝ 1 A := contDiff_fibreProj hXψ hb0 hXψz 3
  have hB1 : ContDiff ℝ 1 B := contDiff_fibreProj hXψ hb0 hXψz 1
  have hAc : HasCompactSupport A := hasCompactSupport_fibreProj hXψc 3
  have hBc : HasCompactSupport B := hasCompactSupport_fibreProj hXψc 1
  have hAe : ∀ p, divV (vgrad A) p = -((3 : ℝ) * (3 + 1)) * nsq p.2 * A p := fun p => by
    have := divV_vgrad_fibreProj hXψ hb0 hXψz 3 p
    simpa using this
  have hBe : ∀ p, divV (vgrad B) p = -((1 : ℝ) * (1 + 1)) * nsq p.2 * B p := fun p => by
    have := divV_vgrad_fibreProj hXψ hb0 hXψz 1 p
    simpa using this
  have hsplit : ∀ p, Xψ p = A p + B p := fun p => by
    have := geoX_fibreProj_eq_add hμ2 hY hb0 hYz (k := 2) (by norm_num) p
    simpa using this
  set L : P3 → ℝ := divV (vgrad u) with hLdef
  have hL : ContDiff ℝ 1 L := contDiff_divV_vgrad_one hu3
  -- pointwise identities
  have hcov : ∀ p i, covX μ (vgrad u) p i = vgrad Y p i - hgrad μ u p i := fun p i => by
    linarith [comm_vgrad_geoX hμ1 hdμ hu2 p i]
  have hdivH : ∀ p, divV (hgrad μ u) p =
      (divV (vgrad Y) p - geoX μ L p) / 2 - nsq p.2 * Y p := fun p => by
    have := comm_lapV_geoX hμ2 hu3 p
    linarith
  -- fluxes
  have D1 := setIntegral_vflux Ω hμ2 (hY.of_le (by norm_num)) (contDiff_vgrad hψ) hYc
  have D2 := setIntegral_vflux Ω hμ2 (hψ.of_le (by norm_num)) (contDiff_hgrad hμ2 hu2) hψc
  have D3 := setIntegral_vflux Ω hμ2 (hψ.of_le (by norm_num)) (contDiff_vgrad hY) hψc
  have hF4 : ContDiff ℝ 1 (fun p => ψ p * L p) := (hψ.of_le (by norm_num)).mul hL
  have hF4c : HasCompactSupport (fun p => ψ p * L p) := hψc.mul_right
  have hF4b : ∀ x ∈ frontier Ω, ∀ ξ, ψ (x, ξ) * L (x, ξ) = 0 := fun x hx ξ => by
    rw [hLdef, divV_vgrad_eq_zero_of_slice hu2 (hb x hx) ξ, mul_zero]
  have D4 := setIntegral_weighted_geoX_eq_zero hμ2 hΩo hΩc hF4 hF4c hF4b
  have D5 := setIntegral_vflux Ω hμ2 hA1 (contDiff_vgrad hu2) hAc
  have D6 := setIntegral_vflux Ω hμ2 hu1' (contDiff_vgrad_fibreProj hXψ hb0 hXψz 3) hc
  have D7 := setIntegral_vflux Ω hμ2 hB1 (contDiff_vgrad hu2) hBc
  have D8 := setIntegral_vflux Ω hμ2 hu1' (contDiff_vgrad_fibreProj hXψ hb0 hXψz 1) hc
  have hn1 : ContDiff ℝ 1 (fun p : P3 => nsq p.2) := by
    have hs : ∀ i : Fin 3, ContDiff ℝ 1 fun p : P3 => p.2 i := fun i =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).comp contDiff_snd
    have := hs 0; have := hs 1; have := hs 2
    simp only [nsq, Fin.sum_univ_three]; fun_prop
  have hF9 : ContDiff ℝ 1 (fun p => nsq p.2 * (u p * ψ p)) :=
    hn1.mul (hu1'.mul (hψ.of_le (by norm_num)))
  have hF9c : HasCompactSupport (fun p => nsq p.2 * (u p * ψ p)) := hc.mul_right.mul_left
  have hF9b : ∀ x ∈ frontier Ω, ∀ ξ, nsq ((x, ξ) : P3).2 * (u (x, ξ) * ψ (x, ξ)) = 0 :=
    fun x hx ξ => by rw [hb x hx ξ]; ring
  have D9 := setIntegral_weighted_geoX_eq_zero hμ2 hΩo hΩc hF9 hF9c hF9b
  have D10 := setIntegral_vflux Ω hμ2 (hψ.of_le (by norm_num)) (contDiff_vgrad hψ) hψc
  -- the three scalar pairings
  have K1 : ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * nsq p.2 * (Y p * ψ p) =
      wNormSq μ Ω ψ := by
    rw [hψdef, setIntegral_mul_fibreProj hcont Ω 2 hY.continuous hY.continuous hYc hb0 hYz hYz]
    simp only [wNormSq, sq]
  have K2 : ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * nsq p.2 * (u p * B p) = 0 := by
    rw [hBdef, setIntegral_mul_fibreProj hcont Ω 1 hu3.continuous hXψ.continuous hc hb0 hz
      hXψz]
    simp [hu1]
  have K3 : ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * nsq p.2 * (ψ p * ψ p) =
      wNormSq μ Ω ψ := by simp only [wNormSq, sq]
  have IK1 := integrableOn_wmul hcont Ω hY.continuous hψ.continuous hYc
  have IK2 := integrableOn_wmul hcont Ω hu3.continuous hB1.continuous hc
  have IK3 := integrableOn_wmul hcont Ω hψ.continuous hψ.continuous hψc
  -- the energy term
  have hZ := admissibleField_vgrad hu2 hc hb
  have IQ : Integrable (fun p => Real.exp (3 * μ p.1) * ∑ i, covX μ (vgrad u) p i ^ 2)
      (volume.restrict (Ω ×ˢ univ)) := by
    have h3 : Continuous (fun p : P3 => μ p.1) := (contDiff_mu_fst hμ2).continuous
    have hE : Continuous (fun p : P3 => Real.exp (3 * μ p.1)) :=
      Real.continuous_exp.comp (continuous_const.mul h3)
    have hCv := continuous_covX hμ2 hZ.contDiff
    refine (Continuous.integrable_of_hasCompactSupport ?_ ?_).restrict
    · simp only [Fin.sum_univ_three]; exact hE.mul (by fun_prop)
    · exact hasCompactSupport_of_vanish' hZ.compact fun p hp => by
        have hv := fun i => vanish_of_notMem_tsupport (μ := μ) hp i
        simp [covX, (hv _).1, (hv _).2]
  set Q := ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * ∑ i, covX μ (vgrad u) p i ^ 2 with hQ
  set a₂ := wNormSq μ Ω ψ with ha₂
  -- the square
  obtain ⟨F, hF⟩ : ∃ F : Fin 14 → P3 → ℝ, F = ![
    fun p => Real.exp (3 * μ p.1) * ∑ i, covX μ (vgrad u) p i ^ 2,
    fun p => Real.exp (3 * μ p.1) * (∑ i, vgrad Y p i * vgrad ψ p i + Y p * divV (vgrad ψ) p),
    fun p => Real.exp (3 * μ p.1) *
      (∑ i, vgrad ψ p i * hgrad μ u p i + ψ p * divV (hgrad μ u) p),
    fun p => Real.exp (3 * μ p.1) * (∑ i, vgrad ψ p i * vgrad Y p i + ψ p * divV (vgrad Y) p),
    fun p => Real.exp (3 * μ p.1) * geoX μ (fun p => ψ p * L p) p,
    fun p => Real.exp (3 * μ p.1) * (∑ i, vgrad A p i * vgrad u p i + A p * divV (vgrad u) p),
    fun p => Real.exp (3 * μ p.1) * (∑ i, vgrad u p i * vgrad A p i + u p * divV (vgrad A) p),
    fun p => Real.exp (3 * μ p.1) * (∑ i, vgrad B p i * vgrad u p i + B p * divV (vgrad u) p),
    fun p => Real.exp (3 * μ p.1) * (∑ i, vgrad u p i * vgrad B p i + u p * divV (vgrad B) p),
    fun p => Real.exp (3 * μ p.1) * geoX μ (fun p => nsq p.2 * (u p * ψ p)) p,
    fun p => Real.exp (3 * μ p.1) * (∑ i, vgrad ψ p i * vgrad ψ p i + ψ p * divV (vgrad ψ) p),
    fun p => Real.exp (3 * μ p.1) * nsq p.2 * (Y p * ψ p),
    fun p => Real.exp (3 * μ p.1) * nsq p.2 * (u p * B p),
    fun p => Real.exp (3 * μ p.1) * nsq p.2 * (ψ p * ψ p)] := ⟨_, rfl⟩
  obtain ⟨c, hcc⟩ : ∃ c : Fin 14 → ℝ, c = ![1, -4 / 3, 8 / 3, -4 / 3, 4 / 3, -4 / 3, 4 / 3,
    -4 / 3, 4 / 3, 16, 16 / 9, -64 / 3, -40 / 3, 32 / 3] := ⟨_, rfl⟩
  obtain ⟨v, hvv⟩ : ∃ v : Fin 14 → ℝ, v = ![Q, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, a₂, 0, a₂] :=
    ⟨_, rfl⟩
  have hFi : ∀ i, Integrable (F i) (volume.restrict (Ω ×ˢ univ)) := by
    intro i; rw [hF]; fin_cases i
    exacts [IQ, D1.1, D2.1, D3.1, D4.1, D5.1, D6.1, D7.1, D8.1, D9.1, D10.1, IK1, IK2, IK3]
  have hFv : ∀ i, ∫ p in Ω ×ˢ univ, F i p = v i := by
    intro i; rw [hF, hvv]; fin_cases i
    exacts [rfl, D1.2, D2.2, D3.2, D4.2, D5.2, D6.2, D7.2, D8.2, D9.2, D10.2, K1, K2, K3]
  have hpt : ∀ p, Real.exp (3 * μ p.1) * ∑ i, (covX μ (vgrad u) p i - 4 / 3 * vgrad ψ p i) ^ 2 =
      ∑ i, c i * F i p := by
    intro p
    have hψd : DifferentiableAt ℝ ψ p := (hψ.differentiable (by norm_num)) p
    have hLd : DifferentiableAt ℝ L p := (hL.differentiable one_ne_zero) p
    have hud : DifferentiableAt ℝ (fun q => u q * ψ q) p :=
      ((hu1'.differentiable one_ne_zero) p).mul hψd
    have g4 : geoX μ (fun p => ψ p * L p) p = Xψ p * L p + ψ p * geoX μ L p := geoX_mul hψd hLd
    have g9 : geoX μ (fun p => nsq p.2 * (u p * ψ p)) p =
        nsq p.2 * (Y p * ψ p + u p * Xψ p) := by
      have e : (fun p : P3 => nsq p.2 * (u p * ψ p)) = fun p => 1 * nsq p.2 * (u p * ψ p) :=
        funext fun p => by ring
      rw [e, geoX_const_nsq_mul 1 hud, geoX_mul ((hu1'.differentiable one_ne_zero) p) hψd]
      ring
    rw [hF, hcc]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [g4, g9, hsplit p, hdivH p, hψe p, hAe p, hBe p]
    simp only [hcov]
    ring
  have hS := setIntegral_eq_of_pointwise F c v hFi hFv hpt
  have hS0 : 0 ≤ ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) *
      ∑ i, (covX μ (vgrad u) p i - 4 / 3 * vgrad ψ p i) ^ 2 :=
    integral_nonneg fun p => mul_nonneg (Real.exp_pos _).le
      (Finset.sum_nonneg fun i _ => sq_nonneg _)
  rw [hS, hcc, hvv] at hS0
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    at hS0
  linarith

/-! ### Step 3: splitting off the modes `0, 1, 2` -/

lemma vgrad_sub {f g : P3 → ℝ} {q : P3} (hf : DifferentiableAt ℝ f q)
    (hg : DifferentiableAt ℝ g q) (i : Fin 3) :
    vgrad (fun p => f p - g p) q i = vgrad f q i - vgrad g q i := by
  simp only [vgrad, dd, fderiv_fun_sub hf hg, sub_apply, Fin.sum_univ_three]
  ring

/-- The part of `H` in fibre degrees `≥ 3`. -/
def tailPart (H : P3 → ℝ) : P3 → ℝ := fun p =>
  H p - fibreProj 0 H p - fibreProj 1 H p - fibreProj 2 H p

/-- `∫ e^{3μ} |ξ|² H · H_k = ‖H_k‖²` over `Ω`. -/
lemma setIntegral_mul_fibreProj_self {μ : E3 → ℝ} (hμ : Continuous μ) (Ω : Set E3) (k : ℕ)
    {H : P3 → ℝ} (hH : Continuous H) (hHc : HasCompactSupport H) {a : ℝ} (ha : 0 < a)
    (hz : ∀ x ξ, ‖ξ‖ < a → H (x, ξ) = 0) :
    ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * (nsq p.2 * (H p * fibreProj k H p)) =
      wNormSq μ Ω (fibreProj k H) := by
  have h := setIntegral_mul_fibreProj hμ Ω k hH hH hHc ha hz hz
  rw [wNormSq_eq]
  calc _ = ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * nsq p.2 * (H p * fibreProj k H p) :=
        integral_congr_ae (Eventually.of_forall fun p => by ring)
    _ = _ := h.trans (integral_congr_ae (Eventually.of_forall fun p => by ring))

/-- **Vertical energy and norm of the tail** over `Ω`: with `R = H − H₀ − H₁ − H₂`,
`‖∇ᵥH‖² = ‖∇ᵥR‖² + 2‖H₁‖² + 6‖H₂‖²` and `‖H‖² = ‖R‖² + ‖H₀‖² + ‖H₁‖² + ‖H₂‖²`. -/
theorem vEnergy_tail_split {μ : E3 → ℝ} (hμ : ContDiff ℝ 2 μ) (Ω : Set E3) {H : P3 → ℝ}
    (hH : ContDiff ℝ 2 H) (hHc : HasCompactSupport H) {a : ℝ} (ha : 0 < a)
    (hz : ∀ x ξ, ‖ξ‖ < a → H (x, ξ) = 0) :
    (∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * ∑ i, vgrad H p i ^ 2) =
      (∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * ∑ i, vgrad (tailPart H) p i ^ 2) +
        2 * wNormSq μ Ω (fibreProj 1 H) + 6 * wNormSq μ Ω (fibreProj 2 H) ∧
    wNormSq μ Ω H = wNormSq μ Ω (tailPart H) + wNormSq μ Ω (fibreProj 0 H) +
      wNormSq μ Ω (fibreProj 1 H) + wNormSq μ Ω (fibreProj 2 H) := by
  set H' : ℕ → P3 → ℝ := fun k => fibreProj k H with hH'
  set R := tailPart H with hR
  have hC : ∀ k : ℕ, ContDiff ℝ 2 (H' k) := fun k => contDiff_fibreProj hH ha hz k
  have hCc : ∀ k : ℕ, HasCompactSupport (H' k) := fun k => hasCompactSupport_fibreProj hHc k
  have hEig : ∀ k : ℕ, IsVertEigen ((k : ℝ) * (k + 1)) (H' k) := fun k p =>
    divV_vgrad_fibreProj (hH.of_le (by norm_num)) ha hz k p
  have hRC : ContDiff ℝ 2 R := ((hH.sub (hC 0)).sub (hC 1)).sub (hC 2)
  have hRc : HasCompactSupport R :=
    ((hHc.sub (hCc 0)).sub (hCc 1)).sub (hCc 2)
  have hcont := hμ.continuous
  have E : ∀ k : ℕ, _ := fun k => setIntegral_vflux Ω hμ (hRC.of_le (by norm_num))
    (contDiff_vgrad (hC k)) hRc
  have Gf : ∀ j k : ℕ, _ := fun j k => setIntegral_vflux Ω hμ ((hC j).of_le (by norm_num))
    (contDiff_vgrad (hC k)) (hCc j)
  have IS : ∀ k : ℕ, _ := fun k => integrable_weighted_mul hμ Ω hH.continuous (hC k).continuous hHc
  have Sv : ∀ k : ℕ, _ := fun k => setIntegral_mul_fibreProj_self hcont Ω k hH.continuous hHc ha hz
  have IO : ∀ j k : ℕ, _ := fun j k =>
    integrable_weighted_mul hμ Ω (hC j).continuous (hC k).continuous (hCc j)
  have Od : ∀ k : ℕ, ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * (nsq p.2 * (H' k p * H' k p)) =
      wNormSq μ Ω (H' k) := fun k => (wNormSq_eq μ Ω (H' k)).symm
  have Oo : ∀ j k : ℕ, ((j : ℝ) * (j + 1)) ≠ ((k : ℝ) * (k + 1)) →
      ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * (nsq p.2 * (H' j p * H' k p)) = 0 :=
    fun j k hjk => integral_mode_orthogonal Ω hμ hjk (hC j) (hC k) (hCc j) (hCc k) (hEig j)
      (hEig k)
  have IR : Integrable (fun p => Real.exp (3 * μ p.1) * ∑ i, vgrad R p i ^ 2)
      (volume.restrict (Ω ×ˢ univ)) := by
    have h3 : Continuous (fun p : P3 => μ p.1) := (contDiff_mu_fst hμ).continuous
    have hE : Continuous (fun p : P3 => Real.exp (3 * μ p.1)) :=
      Real.continuous_exp.comp (continuous_const.mul h3)
    have hv : ∀ i, Continuous fun p => vgrad R p i := fun i => (contDiff_vgrad hRC i).continuous
    refine integrable_of_continuous_vanish Ω hRc.isCompact ?_ fun p hp => ?_
    · simp only [Fin.sum_univ_three]; exact hE.mul (by fun_prop)
    · simp [vgrad_eq_zero_of_notMem hp]
  have IH := integrable_weighted_mul hμ Ω hH.continuous hH.continuous hHc
  set V : (P3 → ℝ) → ℝ := fun f => ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * ∑ i, vgrad f p i ^ 2
    with hV
  have hd : ∀ f : P3 → ℝ, ContDiff ℝ 2 f → ∀ p, DifferentiableAt ℝ f p :=
    fun f hf p => (hf.differentiable (by norm_num)) p
  have hvR : ∀ p i, vgrad R p i =
      vgrad H p i - vgrad (H' 0) p i - vgrad (H' 1) p i - vgrad (H' 2) p i := by
    intro p i
    have d1 : DifferentiableAt ℝ (fun q => H q - H' 0 q) p := (hd _ hH p).sub (hd _ (hC 0) p)
    have d2 : DifferentiableAt ℝ (fun q => H q - H' 0 q - H' 1 q) p := d1.sub (hd _ (hC 1) p)
    have e : R = fun q => (H q - H' 0 q - H' 1 q) - H' 2 q := rfl
    rw [e, vgrad_sub d2 (hd _ (hC 2) p), vgrad_sub d1 (hd _ (hC 1) p),
      vgrad_sub (hd _ hH p) (hd _ (hC 0) p)]
  have hRp : ∀ p, R p = H p - H' 0 p - H' 1 p - H' 2 p := fun p => rfl
  constructor
  · obtain ⟨F, hF⟩ : ∃ F : Fin 25 → P3 → ℝ, F = ![fun p => Real.exp (3 * μ p.1) *
    ∑ i, vgrad R p i ^ 2,
    fun p => Real.exp (3 * μ p.1) *
      (∑ i, vgrad R p i * vgrad (H' 0) p i + R p * divV (vgrad (H' 0)) p),
    fun p => Real.exp (3 * μ p.1) *
      (∑ i, vgrad R p i * vgrad (H' 1) p i + R p * divV (vgrad (H' 1)) p),
    fun p => Real.exp (3 * μ p.1) *
      (∑ i, vgrad R p i * vgrad (H' 2) p i + R p * divV (vgrad (H' 2)) p),
    fun p => Real.exp (3 * μ p.1) *
      (∑ i, vgrad (H' 0) p i * vgrad (H' 0) p i + H' 0 p * divV (vgrad (H' 0)) p),
    fun p => Real.exp (3 * μ p.1) *
      (∑ i, vgrad (H' 0) p i * vgrad (H' 1) p i + H' 0 p * divV (vgrad (H' 1)) p),
    fun p => Real.exp (3 * μ p.1) *
      (∑ i, vgrad (H' 0) p i * vgrad (H' 2) p i + H' 0 p * divV (vgrad (H' 2)) p),
    fun p => Real.exp (3 * μ p.1) *
      (∑ i, vgrad (H' 1) p i * vgrad (H' 0) p i + H' 1 p * divV (vgrad (H' 0)) p),
    fun p => Real.exp (3 * μ p.1) *
      (∑ i, vgrad (H' 1) p i * vgrad (H' 1) p i + H' 1 p * divV (vgrad (H' 1)) p),
    fun p => Real.exp (3 * μ p.1) *
      (∑ i, vgrad (H' 1) p i * vgrad (H' 2) p i + H' 1 p * divV (vgrad (H' 2)) p),
    fun p => Real.exp (3 * μ p.1) *
      (∑ i, vgrad (H' 2) p i * vgrad (H' 0) p i + H' 2 p * divV (vgrad (H' 0)) p),
    fun p => Real.exp (3 * μ p.1) *
      (∑ i, vgrad (H' 2) p i * vgrad (H' 1) p i + H' 2 p * divV (vgrad (H' 1)) p),
    fun p => Real.exp (3 * μ p.1) *
      (∑ i, vgrad (H' 2) p i * vgrad (H' 2) p i + H' 2 p * divV (vgrad (H' 2)) p),
    fun p => Real.exp (3 * μ p.1) * (nsq p.2 * (H p * H' 0 p)),
    fun p => Real.exp (3 * μ p.1) * (nsq p.2 * (H p * H' 1 p)),
    fun p => Real.exp (3 * μ p.1) * (nsq p.2 * (H p * H' 2 p)),
    fun p => Real.exp (3 * μ p.1) * (nsq p.2 * (H' 0 p * H' 0 p)),
    fun p => Real.exp (3 * μ p.1) * (nsq p.2 * (H' 0 p * H' 1 p)),
    fun p => Real.exp (3 * μ p.1) * (nsq p.2 * (H' 0 p * H' 2 p)),
    fun p => Real.exp (3 * μ p.1) * (nsq p.2 * (H' 1 p * H' 0 p)),
    fun p => Real.exp (3 * μ p.1) * (nsq p.2 * (H' 1 p * H' 1 p)),
    fun p => Real.exp (3 * μ p.1) * (nsq p.2 * (H' 1 p * H' 2 p)),
    fun p => Real.exp (3 * μ p.1) * (nsq p.2 * (H' 2 p * H' 0 p)),
    fun p => Real.exp (3 * μ p.1) * (nsq p.2 * (H' 2 p * H' 1 p)),
    fun p => Real.exp (3 * μ p.1) * (nsq p.2 * (H' 2 p * H' 2 p))] := ⟨_, rfl⟩
    obtain ⟨c, hcc⟩ : ∃ c : Fin 25 → ℝ, c = ![1,
    2,
    2,
    2,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    2 * 0,
    2 * 2,
    2 * 6,
    -0,
    -2,
    -6,
    -0,
    -2,
    -6,
    -0,
    -2,
    -6] := ⟨_, rfl⟩
    obtain ⟨v, hvv⟩ : ∃ v : Fin 25 → ℝ, v = ![V R,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    wNormSq μ Ω (H' 0),
    wNormSq μ Ω (H' 1),
    wNormSq μ Ω (H' 2),
    wNormSq μ Ω (H' 0),
    0,
    0,
    0,
    wNormSq μ Ω (H' 1),
    0,
    0,
    0,
    wNormSq μ Ω (H' 2)] := ⟨_, rfl⟩
    have hFi : ∀ i, Integrable (F i) (volume.restrict (Ω ×ˢ univ)) := by
      intro i; rw [hF]; fin_cases i
      exacts [IR,
    (E 0).1,
    (E 1).1,
    (E 2).1,
    (Gf 0 0).1,
    (Gf 0 1).1,
    (Gf 0 2).1,
    (Gf 1 0).1,
    (Gf 1 1).1,
    (Gf 1 2).1,
    (Gf 2 0).1,
    (Gf 2 1).1,
    (Gf 2 2).1,
    IS 0,
    IS 1,
    IS 2,
    IO 0 0,
    IO 0 1,
    IO 0 2,
    IO 1 0,
    IO 1 1,
    IO 1 2,
    IO 2 0,
    IO 2 1,
    IO 2 2]
    have hFv : ∀ i, ∫ p in Ω ×ˢ univ, F i p = v i := by
      intro i; rw [hF, hvv]; fin_cases i
      exacts [rfl,
    (E 0).2,
    (E 1).2,
    (E 2).2,
    (Gf 0 0).2,
    (Gf 0 1).2,
    (Gf 0 2).2,
    (Gf 1 0).2,
    (Gf 1 1).2,
    (Gf 1 2).2,
    (Gf 2 0).2,
    (Gf 2 1).2,
    (Gf 2 2).2,
    Sv 0,
    Sv 1,
    Sv 2,
    Od 0,
    Oo 0 1 (by norm_num),
    Oo 0 2 (by norm_num),
    Oo 1 0 (by norm_num),
    Od 1,
    Oo 1 2 (by norm_num),
    Oo 2 0 (by norm_num),
    Oo 2 1 (by norm_num),
    Od 2]
    have hpt : ∀ p, Real.exp (3 * μ p.1) * ∑ i, vgrad H p i ^ 2 = ∑ i, c i * F i p := by
      intro p
      rw [hF, hcc]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ]
      rw [hEig 0 p, hEig 1 p, hEig 2 p, hRp p]
      simp only [hvR]
      push_cast
      ring
    have h := setIntegral_eq_of_pointwise F c v hFi hFv hpt
    have hsum : ∑ i, c i * v i =
        V R + 2 * wNormSq μ Ω (H' 1) + 6 * wNormSq μ Ω (H' 2) := by
      rw [hcc, hvv]
      generalize V R = VR
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      ring
    rw [h, hsum]
  · obtain ⟨F, hF⟩ : ∃ F : Fin 13 → P3 → ℝ, F = ![fun p => Real.exp (3 * μ p.1) *
    (nsq p.2 * (H p * H p)),
    fun p => Real.exp (3 * μ p.1) * (nsq p.2 * (H p * H' 0 p)),
    fun p => Real.exp (3 * μ p.1) * (nsq p.2 * (H p * H' 1 p)),
    fun p => Real.exp (3 * μ p.1) * (nsq p.2 * (H p * H' 2 p)),
    fun p => Real.exp (3 * μ p.1) * (nsq p.2 * (H' 0 p * H' 0 p)),
    fun p => Real.exp (3 * μ p.1) * (nsq p.2 * (H' 0 p * H' 1 p)),
    fun p => Real.exp (3 * μ p.1) * (nsq p.2 * (H' 0 p * H' 2 p)),
    fun p => Real.exp (3 * μ p.1) * (nsq p.2 * (H' 1 p * H' 0 p)),
    fun p => Real.exp (3 * μ p.1) * (nsq p.2 * (H' 1 p * H' 1 p)),
    fun p => Real.exp (3 * μ p.1) * (nsq p.2 * (H' 1 p * H' 2 p)),
    fun p => Real.exp (3 * μ p.1) * (nsq p.2 * (H' 2 p * H' 0 p)),
    fun p => Real.exp (3 * μ p.1) * (nsq p.2 * (H' 2 p * H' 1 p)),
    fun p => Real.exp (3 * μ p.1) * (nsq p.2 * (H' 2 p * H' 2 p))] := ⟨_, rfl⟩
    obtain ⟨c, hcc⟩ : ∃ c : Fin 13 → ℝ, c = ![1,
    -2,
    -2,
    -2,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1] := ⟨_, rfl⟩
    obtain ⟨v, hvv⟩ : ∃ v : Fin 13 → ℝ, v = ![wNormSq μ Ω H,
    wNormSq μ Ω (H' 0),
    wNormSq μ Ω (H' 1),
    wNormSq μ Ω (H' 2),
    wNormSq μ Ω (H' 0),
    0,
    0,
    0,
    wNormSq μ Ω (H' 1),
    0,
    0,
    0,
    wNormSq μ Ω (H' 2)] := ⟨_, rfl⟩
    have hFi : ∀ i, Integrable (F i) (volume.restrict (Ω ×ˢ univ)) := by
      intro i; rw [hF]; fin_cases i
      exacts [IH,
    IS 0,
    IS 1,
    IS 2,
    IO 0 0,
    IO 0 1,
    IO 0 2,
    IO 1 0,
    IO 1 1,
    IO 1 2,
    IO 2 0,
    IO 2 1,
    IO 2 2]
    have hFv : ∀ i, ∫ p in Ω ×ˢ univ, F i p = v i := by
      intro i; rw [hF, hvv]; fin_cases i
      exacts [(wNormSq_eq μ Ω H).symm,
    Sv 0,
    Sv 1,
    Sv 2,
    Od 0,
    Oo 0 1 (by norm_num),
    Oo 0 2 (by norm_num),
    Oo 1 0 (by norm_num),
    Od 1,
    Oo 1 2 (by norm_num),
    Oo 2 0 (by norm_num),
    Oo 2 1 (by norm_num),
    Od 2]
    have hpt : ∀ p, Real.exp (3 * μ p.1) * (nsq p.2 * (R p * R p)) = ∑ i, c i * F i p := by
      intro p
      rw [hF, hcc]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ]
      rw [hRp p]
      ring
    have h := setIntegral_eq_of_pointwise F c v hFi hFv hpt
    rw [wNormSq_eq μ Ω R, h, hcc, hvv]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    ring

/-! ### Assembly -/

/-- A fibre-quadratic function has no degree-one mode over `Ω`. -/
lemma IsFibreQuad.mode_one {F : P3 → ℝ} {Ω : Set E3} (hF : IsFibreQuad F Ω) {p : P3}
    (hp : p.1 ∈ Ω) : fibreProj 1 F p = 0 := by
  obtain ⟨x, ξ⟩ := p
  by_cases h0 : ξ = 0
  · subst h0; simp [fibreProj]
  have hr : 0 < ‖ξ‖ := norm_pos_iff.2 h0
  obtain ⟨B, hB⟩ := hF x hp ‖ξ‖ hr
  have hq : ∀ s ∈ sphere (0 : E3) 1, (fun η => F (x, ‖ξ‖ • η)) s =
      evalE (quadPoly fun i j => ‖ξ‖ ^ 2 * B i j) s := fun s hs => by
    have h1 : ‖s‖ = 1 := by simpa using hs
    simp only
    rw [hB _ (by rw [norm_smul, h1, norm_norm, mul_one]), evalE_quadPoly]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [PiLp.smul_apply, smul_eq_mul]; ring
  obtain ⟨-, h2, -⟩ := sphProj_of_quad hq
  rw [fibreProj_of_ne (by exact h0), sphProj, h2]; simp [evalE]

/-- `∇ᵥ` only sees a neighbourhood of the point. -/
lemma vgrad_congr_of_eventuallyEq {f g : P3 → ℝ} {p : P3} (h : f =ᶠ[𝓝 p] g) (i : Fin 3) :
    vgrad f p i = vgrad g p i := by
  simp only [vgrad, dd, h.fderiv_eq]

/-- The vertical energy of the tail of `G` over `Ω` is at most the full vertical energy. -/
lemma setIntegral_vgrad_tail_le {μ : E3 → ℝ} (hμ : ContDiff ℝ 2 μ) (Ω : Set E3) {G : P3 → ℝ}
    (hG : ContDiff ℝ 2 G) (hGc : HasCompactSupport G) {a : ℝ} (ha : 0 < a)
    (hGz : ∀ x ξ, ‖ξ‖ < a → G (x, ξ) = 0) :
    (∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * ∑ i, vgrad (tailPart G) p i ^ 2) ≤
      vEnergy (fun x => Real.exp (3 * μ x)) 0 G G := by
  have h := (vEnergy_tail_split hμ Ω hG hGc ha hGz).1
  have n1 := wNormSq_nonneg μ Ω (fibreProj 1 G)
  have n2 := wNormSq_nonneg μ Ω (fibreProj 2 G)
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by norm_num)
  have hc : Continuous fun x : E3 => Real.exp (3 * μ x) :=
    Real.continuous_exp.comp (continuous_const.mul hμ.continuous)
  have e : (∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * ∑ i, vgrad G p i ^ 2) =
      ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * nsq p.2 ^ 0 * ∑ i, vgrad G p i * vgrad G p i :=
    integral_congr_ae (Eventually.of_forall fun p => by simp only [pow_zero, mul_one, sq])
  have hle : (∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * nsq p.2 ^ 0 *
      ∑ i, vgrad G p i * vgrad G p i) ≤ vEnergy (fun x => Real.exp (3 * μ x)) 0 G G :=
    setIntegral_le_integral (integrable_vEnergy hc 0 hG1 hGc hG1)
      (Eventually.of_forall fun p => by
        simp only [pow_zero, mul_one, Pi.zero_apply]
        exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ => mul_self_nonneg _))
  linarith

/-- **Step 1: Pestov for the tail with `α`-control**,
`α ‖𝐗∇ᵥu‖² ≤ ‖∇ᵥ X u‖² − 2 ‖X u‖²` over `Ω`. -/
theorem alpha_mul_normSq_covX_le {μ : E3 → ℝ} (hμ : ContDiff ℝ 2 μ) {Ω : Set E3}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) {α : ℝ} (hαc : AlphaControlledOn μ Ω α)
    {u : P3 → ℝ} (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport u)
    (hb : ∀ x ∈ frontier Ω, ∀ ξ, u (x, ξ) = 0) :
    α * (∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * ∑ i, covX μ (vgrad u) p i ^ 2) ≤
      (∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * ∑ i, vgrad (geoX μ u) p i ^ 2) -
        2 * wNormSq μ Ω (geoX μ u) := by
  have hX1 : ContDiff ℝ 1 (geoX μ u) := contDiff_geoX hμ hu
  have h3 : Continuous (fun p : P3 => μ p.1) := (contDiff_mu_fst hμ).continuous
  have hE : Continuous (fun p : P3 => Real.exp (3 * μ p.1)) :=
    Real.continuous_exp.comp (continuous_const.mul h3)
  have hZ := admissibleField_vgrad hu hc hb
  have hVc : ∀ j, Continuous (fun p => vgrad u p j) := fun j => (contDiff_vgrad hu j).continuous
  have IV : Integrable (fun p => Real.exp (3 * μ p.1) * ∑ i, vgrad (geoX μ u) p i ^ 2)
      (volume.restrict (Ω ×ˢ univ)) := by
    have hc' : ∀ i, Continuous fun q => vgrad (geoX μ u) q i := continuous_vgrad hX1
    refine integrable_of_continuous_vanish Ω (hasCompactSupport_geoX μ hc).isCompact ?_
      fun p hp => ?_
    · simp only [Fin.sum_univ_three]; exact hE.mul (by fun_prop)
    · simp [(geoX_vgrad_hgrad_eq_zero (μ := μ) hp).2.1]
  have IQ : Integrable (fun p => Real.exp (3 * μ p.1) * ∑ i, covX μ (vgrad u) p i ^ 2)
      (volume.restrict (Ω ×ˢ univ)) := by
    have hc' : ∀ i, Continuous fun q => covX μ (vgrad u) q i := continuous_covX hμ hZ.contDiff
    refine integrable_of_continuous_vanish Ω hZ.compact.isCompact ?_ fun p hp => ?_
    · simp only [Fin.sum_univ_three]; exact hE.mul (by fun_prop)
    · have h1 : ∀ i, vgrad u p i = 0 := fun i => (vanish_of_notMem_tsupport (μ := μ) hp i).1
      have h2 : ∀ i, geoX μ (fun q => vgrad u q i) p = 0 :=
        fun i => (vanish_of_notMem_tsupport (μ := μ) hp i).2
      simp [covX, h1, h2]
  have IC : Integrable (fun p => Real.exp (3 * μ p.1) * curvForm μ p.1 p.2 (vgrad u p))
      (volume.restrict (Ω ×ˢ univ)) :=
    integrable_of_continuous_vanish Ω hc.isCompact
      (hE.mul (continuous_curvForm hμ hVc)) fun p hp => by
        have : vgrad u p = 0 := funext (geoX_vgrad_hgrad_eq_zero (μ := μ) hp).2.1
        simp [this, curvForm]
  have IN := integrable_weighted_mul hμ Ω hX1.continuous hX1.continuous
    (hasCompactSupport_geoX μ hc)
  have P := pestov_integrated_convex hμ hΩo hΩc hu hc hb
  have e : ∀ p : P3, Real.exp (3 * μ p.1) * (∑ i, vgrad (geoX μ u) p i ^ 2 -
        ∑ i, covX μ (vgrad u) p i ^ 2 +
        curvForm μ p.1 p.2 (vgrad u p) - 2 * nsq p.2 * geoX μ u p ^ 2) =
      ((Real.exp (3 * μ p.1) * ∑ i, vgrad (geoX μ u) p i ^ 2 -
        Real.exp (3 * μ p.1) * ∑ i, covX μ (vgrad u) p i ^ 2) +
        Real.exp (3 * μ p.1) * curvForm μ p.1 p.2 (vgrad u p)) -
        2 * (Real.exp (3 * μ p.1) * (nsq p.2 * (geoX μ u p * geoX μ u p))) := fun p => by ring
  have I0 : Integrable (fun p => Real.exp (3 * μ p.1) * ∑ i, vgrad (geoX μ u) p i ^ 2 -
      Real.exp (3 * μ p.1) * ∑ i, covX μ (vgrad u) p i ^ 2) (volume.restrict (Ω ×ˢ univ)) :=
    IV.sub IQ
  have I1 : Integrable (fun p => (Real.exp (3 * μ p.1) * ∑ i, vgrad (geoX μ u) p i ^ 2 -
      Real.exp (3 * μ p.1) * ∑ i, covX μ (vgrad u) p i ^ 2) +
      Real.exp (3 * μ p.1) * curvForm μ p.1 p.2 (vgrad u p)) (volume.restrict (Ω ×ˢ univ)) :=
    I0.add IC
  rw [integral_congr_ae (Eventually.of_forall e), integral_sub I1 (IN.const_mul 2),
    integral_add I0 IC, integral_sub IV IQ, integral_const_mul] at P
  have hctl := hαc _ hZ
  rw [wNormSq_eq μ Ω (geoX μ u)]
  linarith

/-- **Analogue of PSU Thm 9.1 (closed Anosov case) on a convex domain with boundary, with a source
term, `n = 3`, `m = 2`, under `α`-controlled curvature.**
`g = e^{2μ}δ`, `Ω` open convex, `AlphaControlledOn μ Ω α` with `α > 3/8` (so `K > 0` is
allowed), `w` admissible and `G − X w` a quadratic form on every fibre sphere over `Ω`. Then
`F + X w₁`, `F = G − X w`, is bounded by the source. At `α = 1/2` the constant is `11/3`. -/
theorem wNormSq_quad_add_mode_one_le_alpha {μ : E3 → ℝ} (hμ : ContDiff ℝ 3 μ)
    {Ω : Set E3} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) {α : ℝ} (hα : 3 / 8 < α)
    (hαc : AlphaControlledOn μ Ω α) {w G : P3 → ℝ}
    (hw : PestovAdmissible Ω w) (hG : ContDiff ℝ 2 G) (hGc : HasCompactSupport G)
    {a : ℝ} (ha : 0 < a) (hGz : ∀ x ξ, ‖ξ‖ < a → G (x, ξ) = 0)
    (hF : IsFibreQuad (fun p => G p - geoX μ w p) Ω) :
    wNormSq μ Ω (fun p => G p - geoX μ w p + geoX μ (fibreProj 1 w) p) ≤
      2 * wNormSq μ Ω G +
        (2 / 3 + 12 / (32 * α - 12)) * vEnergy (fun x => Real.exp (3 * μ x)) 0 G G := by
  have hμ2 : ContDiff ℝ 2 μ := hμ.of_le (by norm_num)
  have hμ1 : ContDiff ℝ 1 μ := hμ.of_le (by norm_num)
  have hA := hw
  obtain ⟨hw3, hwc, hwb, b, hb, hwz⟩ := hw
  have hw2 : ContDiff ℝ 2 w := hw3.of_le (by norm_num)
  set E := vEnergy (fun x => Real.exp (3 * μ x)) 0 G G with hE
  have hA1 := pestovAdmissible_fibreProj hA 1
  have hw13 : ContDiff ℝ 3 (fibreProj 1 w) := hA1.1
  have hw12 : ContDiff ℝ 2 (fibreProj 1 w) := hw13.of_le (by norm_num)
  have hz1 := fibreProj_annulus hwz 1
  have hXc : Continuous (geoX μ w) := (contDiff_geoX hμ2 hw2).continuous
  have hX1c : Continuous (geoX μ (fibreProj 1 w)) := (contDiff_geoX hμ2 hw12).continuous
  have hXz := geoX_eq_zero_of_annulus μ hwz
  set F : P3 → ℝ := fun p => G p - geoX μ w p with hFdef
  have hFz : ∀ x ξ, ‖ξ‖ < min a b → F (x, ξ) = 0 := fun x ξ h => by
    simp only [hFdef]
    rw [hGz x ξ (h.trans_le (min_le_left _ _)), hXz x ξ (h.trans_le (min_le_right _ _)), sub_zero]
  have hFk : ∀ k p, fibreProj k F p = fibreProj k G p - fibreProj k (geoX μ w) p :=
    fun k p => fibreProj_sub k hG.continuous hXc p
  have hGk : ∀ k, Continuous (fibreProj k G) := fun k => continuous_fibreProj hG.continuous ha hGz k
  have hGkc : ∀ k, HasCompactSupport (fibreProj k G) := fun k => hasCompactSupport_fibreProj hGc k
  have hsplit := modeSplitX_fibreProj hμ2 Ω w hA
  -- the tail `u = w − w₁`
  set u : P3 → ℝ := fun q => w q - fibreProj 1 w q with hu
  have hzu : ∀ x ξ, ‖ξ‖ < b → u (x, ξ) = 0 := fun x ξ h => by
    simp only [hu]; rw [hwz x ξ h, hz1 x ξ h, sub_zero]
  have hAu : PestovAdmissible Ω u := ⟨hw3.sub hw13, hwc.sub hA1.2.1, fun x hx ξ => by
    simp only [hu]; rw [hwb x hx ξ, hA1.2.2.1 x hx ξ, sub_zero], b, hb, hzu⟩
  have hu2 : ContDiff ℝ 2 u := hAu.1.of_le (by norm_num)
  have hu1 : ∀ p, fibreProj 1 u p = 0 := fun p => by
    rw [hu, fibreProj_sub 1 hw2.continuous hw12.continuous, fibreProj_fibreProj]
    simp
  have hY : geoX μ u = fun q => geoX μ w q - geoX μ (fibreProj 1 w) q := by
    funext q
    have h1 := geoX_add (μ := μ) (q := q)
      ((hw2.sub hw12).differentiable two_ne_zero q) (hw12.differentiable two_ne_zero q)
    simp only [sub_add_cancel] at h1
    exact eq_sub_of_add_eq h1.symm
  -- the low modes of `Y = X u`
  have hY0 : ∀ p, fibreProj 0 (geoX μ u) p = 0 :=
    fibreProj_zero_geoX_eq_zero hμ2 hu2 hb hzu hu1
  have hX1m1 : ∀ p, fibreProj 1 (geoX μ (fibreProj 1 w)) p = 0 := by
    intro p
    have hz2 := geoX_eq_zero_of_annulus μ hz1
    have e : geoX μ (fibreProj 1 w) = fibreProj 2 (geoX μ (fibreProj 1 w)) +
        fibreProj 0 (geoX μ (fibreProj 1 w)) :=
      funext fun q => geoX_fibreProj_eq_add hμ2 hw2 hb hwz (k := 1) le_rfl q
    rw [e, fibreProj_add 1 (continuous_fibreProj hX1c hb hz2 2)
      (continuous_fibreProj hX1c hb hz2 0), fibreProj_fibreProj, fibreProj_fibreProj]
    simp
  have hY1 : ∀ p ∈ Ω ×ˢ (univ : Set E3), fibreProj 1 (geoX μ u) p = fibreProj 1 G p := by
    intro p hp
    rw [hY, fibreProj_sub 1 hXc hX1c, hX1m1 p, sub_zero]
    have h := hF.mode_one hp.1
    have h' := hFk 1 p
    linarith
  have hY2 : ∀ p ∈ Ω ×ˢ (univ : Set E3),
      fibreProj 2 (geoX μ u) p = modeXminus μ fibreProj 3 w p := by
    intro p hp
    rw [hY, fibreProj_sub 2 hXc hX1c]
    have e3 : fibreProj 2 (geoX μ w) p =
        fibreProj 2 (geoX μ (fibreProj 1 w)) p + modeXminus μ fibreProj 3 w p := hsplit 1 p hp
    linarith
  -- `F + X w₁ = G₀ + (G₂ − X₋ w₃)` over `Ω` (as in AH104)
  have hpt : ∀ p ∈ Ω ×ˢ (univ : Set E3), F p + geoX μ (fibreProj 1 w) p =
      fibreProj 0 G p + (fibreProj 2 G p + -modeXminus μ fibreProj 3 w p) := by
    intro p hp
    have e1 := (hF.modes (lt_min ha hb) hFz hp.1).2
    have e2 := geoX_fibreProj_eq_add hμ2 hw2 hb hwz (k := 1) le_rfl p
    have e3 : fibreProj 2 (geoX μ w) p =
        fibreProj 2 (geoX μ (fibreProj 1 w)) p + modeXminus μ fibreProj 3 w p := hsplit 1 p hp
    have e4 : fibreProj 0 (geoX μ w) p = fibreProj 0 (geoX μ (fibreProj 1 w)) p := by
      have h0 := hY0 p
      rw [hY, fibreProj_sub 0 hXc hX1c] at h0
      linarith
    rw [e1, e2, hFk, hFk, e3, e4]; simp only [Nat.reduceAdd, Nat.reduceSub]; ring
  -- the tails of `X u` and `G` agree over `Ω`
  have hT : ∀ p ∈ Ω ×ˢ (univ : Set E3), tailPart (geoX μ u) p = tailPart G p := by
    intro p hp
    have h1 := hpt p hp
    have hYp : geoX μ u p = geoX μ w p - geoX μ (fibreProj 1 w) p := congrFun hY p
    simp only [tailPart]
    rw [hY0 p, hY1 p hp, hY2 p hp, hYp]
    simp only [hFdef] at h1
    linarith
  have hO : IsOpen (Ω ×ˢ (univ : Set E3)) := hΩo.prod isOpen_univ
  have hVT : (∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * ∑ i, vgrad (tailPart (geoX μ u)) p i ^ 2) =
      ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * ∑ i, vgrad (tailPart G) p i ^ 2 := by
    refine setIntegral_congr_fun hO.measurableSet fun p hp => ?_
    have hev : tailPart (geoX μ u) =ᶠ[𝓝 p] tailPart G :=
      Filter.eventually_of_mem (hO.mem_nhds hp) hT
    simp only [vgrad_congr_of_eventuallyEq hev]
  -- steps 1–3
  set a₂ := wNormSq μ Ω (fibreProj 2 (geoX μ u)) with ha₂
  have hQ := normSq_covX_vgrad_ge_mode_two hμ hΩo hΩc hAu hu1
  have hP := alpha_mul_normSq_covX_le hμ2 hΩo hΩc hαc hu2 hAu.2.1 hAu.2.2.1
  have hS := vEnergy_tail_split hμ2 Ω (contDiff_geoX_three hμ hAu.1)
    (hasCompactSupport_geoX μ hAu.2.1) hb (geoX_eq_zero_of_annulus μ hzu)
  have hRG := setIntegral_vgrad_tail_le hμ2 Ω hG hGc ha hGz
  have n0 := wNormSq_nonneg μ Ω (tailPart (geoX μ u))
  have n1 := wNormSq_nonneg μ Ω (fibreProj 0 (geoX μ u))
  have hα0 : 0 < α := by linarith
  have hαQ := mul_le_mul_of_nonneg_left hQ hα0.le
  have hkey : (32 * α - 12) * a₂ ≤ 3 * E := by
    rw [hVT] at hS
    nlinarith [hS.1, hS.2]
  have hd : 0 < 32 * α - 12 := by linarith
  have ha2 : a₂ ≤ 3 * E / (32 * α - 12) := by
    rw [le_div_iff₀ hd]; linarith
  -- step 4
  have hM : wNormSq μ Ω (modeXminus μ fibreProj 3 w) = a₂ :=
    wNormSq_congr_on hΩo.measurableSet fun p hp => (hY2 p hp).symm
  have hXm3 : Continuous (modeXminus μ fibreProj 3 w) ∧
      HasCompactSupport (modeXminus μ fibreProj 3 w) := by
    obtain ⟨-, -, -, -, -, h6, -, h8, -⟩ := mode_inputs_fibreProj hμ hA (k := 3) (by norm_num)
    exact ⟨h6.continuous, h8⟩
  obtain ⟨c1, c2⟩ := hXm3
  have hG2 : wNormSq μ Ω (fibreProj 2 G) ≤ E / 6 := by
    have := sum_mul_wNormSq_fibreProj_le hμ1 Ω hG hGc ha hGz {2}
    simp only [Finset.sum_singleton, Nat.cast_ofNat] at this
    linarith
  have hG0 : wNormSq μ Ω (fibreProj 0 G) ≤ wNormSq μ Ω G :=
    wNormSq_fibreProj_le hμ.continuous Ω hG.continuous hGc ha hGz 0
  have h5 : wNormSq μ Ω (-modeXminus μ fibreProj 3 w) =
      wNormSq μ Ω (modeXminus μ fibreProj 3 w) := wNormSq_neg μ Ω _
  have hc : (2 / 3 + 12 / (32 * α - 12)) * E = 2 / 3 * E + 4 * (3 * E / (32 * α - 12)) := by
    ring
  calc _ = wNormSq μ Ω fun p =>
        fibreProj 0 G p + (fibreProj 2 G + -modeXminus μ fibreProj 3 w) p :=
        wNormSq_congr_on hΩo.measurableSet hpt
    _ ≤ 2 * wNormSq μ Ω (fibreProj 0 G) +
        2 * wNormSq μ Ω (fibreProj 2 G + -modeXminus μ fibreProj 3 w) :=
        wNormSq_add_le hμ.continuous Ω (hGk 0) ((hGk 2).add c1.neg) (hGkc 0) ((hGkc 2).add c2.neg)
    _ ≤ 2 * wNormSq μ Ω (fibreProj 0 G) + 2 * (2 * wNormSq μ Ω (fibreProj 2 G) +
        2 * wNormSq μ Ω (-modeXminus μ fibreProj 3 w)) := by
        gcongr
        exact wNormSq_add_le hμ.continuous Ω (hGk 2) c1.neg (hGkc 2) c2.neg
    _ ≤ _ := by rw [h5, hM, hc]; linarith

/-- **The case `α = 1/2`**: the constant is `2/3 + 12/4 = 11/3`. -/
theorem wNormSq_quad_add_mode_one_le_half {μ : E3 → ℝ} (hμ : ContDiff ℝ 3 μ)
    {Ω : Set E3} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hαc : AlphaControlledOn μ Ω (1 / 2)) {w G : P3 → ℝ}
    (hw : PestovAdmissible Ω w) (hG : ContDiff ℝ 2 G) (hGc : HasCompactSupport G)
    {a : ℝ} (ha : 0 < a) (hGz : ∀ x ξ, ‖ξ‖ < a → G (x, ξ) = 0)
    (hF : IsFibreQuad (fun p => G p - geoX μ w p) Ω) :
    wNormSq μ Ω (fun p => G p - geoX μ w p + geoX μ (fibreProj 1 w) p) ≤
      2 * wNormSq μ Ω G + 11 / 3 * vEnergy (fun x => Real.exp (3 * μ x)) 0 G G := by
  have h := wNormSq_quad_add_mode_one_le_alpha hμ hΩo hΩc (by norm_num) hαc hw hG hGc ha hGz hF
  have e : (2 / 3 + 12 / (32 * (1 / 2 : ℝ) - 12)) = 11 / 3 := by norm_num
  rwa [e] at h

end

end MathlibExt.Analysis.Scattering.CurvedPestovStability3D
