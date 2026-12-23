/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FibreSphericalHarmonicsRegular3D

/-!
# Decay of the modes `X₊ u_k` (AH84 rung 5, piece H4b)

`modeDecay_fibreProj : ModeDecay μ fibreProj Ω` for `μ ∈ C²`.

Route: with `v_k = fibreProj k u`,
* Bessel on every fibre sphere, integrated in polar coordinates:
  `‖X₊ v_k‖² ≤ ‖X v_k‖²` and `Σ_k ‖(∂ₓ u)_k‖² ≤ ‖∂ₓ u‖²` (weights constant on fibre spheres);
* `X v = e^{-μ} (Σᵢ ξᵢ ∂_{xᵢ} v + ∇μ · ∇ᵥ v)` with `∇ᵥ = vgrad`, so
  `(X v)² ≤ 2 e^{-2μ} (|ξ|² |∂ₓ v|² + |∇μ|² |∇ᵥ v|²)`;
* `∂ₓ` commutes with the modes, and the vertical eigen relation
  `divV (vgrad v_k) = −k(k+1) |ξ|² v_k` with a vertical integration by parts gives
  `Σ_k ‖∇ᵥ v_k‖² ≤ ‖∇ᵥ u‖²`;
* so `Σ_k ‖X₊ v_k‖² < ∞` and the terms tend to `0`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

noncomputable section

open MeasureTheory MvPolynomial Metric Set Module Filter Topology

/-! ### Bessel on the sphere -/

lemma inner_toL2_polyL2 {h : Ed 3 → ℝ} (hm : MemLp (fun s : sphere (0 : Ed 3) 1 => h s) 2 sphMeas)
    (P : MvPolynomial (Fin 3) ℝ) :
    inner ℝ (toL2 h) (polyL2 P) = ∫ s, h s * evalE P s ∂sphMeas := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toL2 hm, coeFn_polyL2 P] with s h1 h2
  simp only [h1, h2, RCLike.inner_apply, conj_trivial]; ring

lemma inner_toL2_self {h : Ed 3 → ℝ} (hm : MemLp (fun s : sphere (0 : Ed 3) 1 => h s) 2 sphMeas) :
    inner ℝ (toL2 h) (toL2 h) = ∫ s, h s ^ 2 ∂sphMeas := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toL2 hm] with s h1
  simp only [h1, RCLike.inner_apply, conj_trivial]; ring

lemma integral_sphProj_sq (k : ℕ) (h : Ed 3 → ℝ) :
    ∫ s, sphProj k h s ^ 2 ∂sphMeas = ‖(harmL2 k).starProjection (toL2 h)‖ ^ 2 := by
  rw [← polyL2_sphProjPoly, ← real_inner_self_eq_norm_sq, inner_polyL2]
  simp only [sphProj, sq]

/-- **Bessel on the sphere.** -/
lemma sum_integral_sphProj_sq_le (s : Finset ℕ) {h : Ed 3 → ℝ}
    (hm : MemLp (fun s : sphere (0 : Ed 3) 1 => h s) 2 sphMeas) :
    ∑ k ∈ s, ∫ t, sphProj k h t ^ 2 ∂sphMeas ≤ ∫ t, h t ^ 2 ∂sphMeas := by
  set x := toL2 h
  set P : ℕ → Lp ℝ 2 sphMeas := fun k => (harmL2 k).starProjection x
  have hP : ∀ k, P k ∈ harmL2 k := fun k => Submodule.starProjection_apply_mem _ _
  set y := ∑ k ∈ s, P k
  have hy : ‖y‖ ^ 2 = ∑ k ∈ s, ‖P k‖ ^ 2 := by
    have := orthogonalFamily_harmL2.norm_sum (fun k => (⟨P k, hP k⟩ : harmL2 k)) s
    simpa using this
  have hxy : inner ℝ x y = ∑ k ∈ s, ‖P k‖ ^ 2 := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : inner ℝ x (P k) = inner ℝ (P k) (P k) := by
      have he : (harmL2 k).starProjection (P k) = P k :=
        Submodule.starProjection_eq_self_iff.mpr (hP k)
      calc inner ℝ x (P k) = inner ℝ x ((harmL2 k).starProjection (P k)) := by rw [he]
        _ = inner ℝ (P k) (P k) := by
          rw [← Submodule.inner_starProjection_left_eq_right]
    rw [h1, real_inner_self_eq_norm_sq]
  have hcs : inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  have hsum : ∑ k ∈ s, ‖P k‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← hy] at hxy ⊢
    rw [hxy] at hcs
    nlinarith [norm_nonneg x, norm_nonneg y]
  simp only [integral_sphProj_sq]
  rw [← inner_toL2_self hm, real_inner_self_eq_norm_sq]
  exact hsum


lemma norm_smul_sphere {r : ℝ} (hr : 0 < r) (s : sphere (0 : Ed 3) 1) : ‖r • (s : Ed 3)‖ = r := by
  rw [norm_smul, mem_sphere_zero_iff_norm.mp s.2, mul_one, Real.norm_of_nonneg hr.le]

lemma fibreProj_smul_sphere (k : ℕ) (h : Phase 3 → ℝ) (x : Ed 3) {r : ℝ} (hr : 0 < r)
    (s : sphere (0 : Ed 3) 1) :
    fibreProj k h (x, r • (s : Ed 3)) = sphProj k (fun η => h (x, r • η)) s := by
  have hn := norm_smul_sphere hr s
  have hne : r • (s : Ed 3) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hn; exact hr.ne hn
  rw [fibreProj_of_ne (p := (x, r • (s : Ed 3))) hne]
  simp only [hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

lemma continuous_fibreProj {h : Phase 3 → ℝ} (hh : Continuous h) {a : ℝ} (ha : 0 < a)
    (hz : ∀ x ξ, ‖ξ‖ < a → h (x, ξ) = 0) (k : ℕ) : Continuous (fibreProj k h) :=
  (contDiff_fibreProj (n := 0) (contDiff_zero.mpr hh) ha hz k).continuous


/-- The polar integrand `(s, r) ↦ G (r s)`. -/
def polarFn (G : Ed 3 → ℝ) (p : sphere (0 : Ed 3) 1 × Ioi (0 : ℝ)) : ℝ := G (p.2.1 • (p.1 : Ed 3))

lemma polarFn_comp (G : Ed 3 → ℝ) (x : ({(0 : Ed 3)}ᶜ : Set (Ed 3))) :
    polarFn G (homeomorphUnitSphereProd (Ed 3) x) = G x := by
  have hx : (x : Ed 3) ≠ 0 := x.2
  have hn : ‖(x : Ed 3)‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp only [polarFn, homeomorphUnitSphereProd_apply_fst_coe,
    homeomorphUnitSphereProd_apply_snd_coe, smul_smul, mul_inv_cancel₀ hn, one_smul]

lemma measurePreserving_polar :
    MeasurePreserving (homeomorphUnitSphereProd (Ed 3)) ((volume : Measure (Ed 3)).comap (↑))
      (sphMeas.prod (Measure.volumeIoiPow 2)) := by
  have := (volume : Measure (Ed 3)).measurePreserving_homeomorphUnitSphereProd
  rw [finrank_Ed3] at this
  exact this

lemma integrable_polarFn {G : Ed 3 → ℝ} (hG : Integrable G) :
    Integrable (polarFn G) (sphMeas.prod (Measure.volumeIoiPow 2)) := by
  have hmp := measurePreserving_polar
  rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
  have : polarFn G ∘ homeomorphUnitSphereProd (Ed 3) = G ∘ (↑) := funext fun x => polarFn_comp G x
  rw [this, ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
  exact hG.integrableOn

/-- **Fibre polar coordinates.** `∫_{ℝ³} G = ∫_{r > 0} r² ∫_{S²} G (r s) dσ dr`. -/
lemma integral_eq_polar {G : Ed 3 → ℝ} (hG : Integrable G) :
    ∫ ξ, G ξ = ∫ r, (∫ s, G (r.1 • (s : Ed 3)) ∂sphMeas) ∂(Measure.volumeIoiPow 2) := by
  have hmp := measurePreserving_polar
  calc ∫ ξ, G ξ = ∫ x : ({(0 : Ed 3)}ᶜ : Set (Ed 3)), G x ∂((volume : Measure (Ed 3)).comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl G, restrict_compl_singleton]
    _ = ∫ x : ({(0 : Ed 3)}ᶜ : Set (Ed 3)), polarFn G (homeomorphUnitSphereProd (Ed 3) x)
          ∂((volume : Measure (Ed 3)).comap (↑)) := by simp only [polarFn_comp]
    _ = ∫ p, polarFn G p ∂(sphMeas.prod (Measure.volumeIoiPow 2)) :=
        hmp.integral_comp (Homeomorph.measurableEmbedding _) _
    _ = _ := integral_prod_symm _ (integrable_polarFn hG)

lemma integrable_polar_outer {G : Ed 3 → ℝ} (hG : Integrable G) :
    Integrable (fun r : Ioi (0 : ℝ) => ∫ s, G (r.1 • (s : Ed 3)) ∂sphMeas)
      (Measure.volumeIoiPow 2) :=
  (integrable_polarFn hG).integral_prod_right

/-- Comparison in polar coordinates. -/
lemma integral_le_of_sphere {G H : Ed 3 → ℝ} (hG : Integrable G) (hH : Integrable H)
    (h : ∀ r : ℝ, 0 < r → ∫ s, G (r • (s : Ed 3)) ∂sphMeas ≤ ∫ s, H (r • (s : Ed 3)) ∂sphMeas) :
    ∫ ξ, G ξ ≤ ∫ ξ, H ξ := by
  rw [integral_eq_polar hG, integral_eq_polar hH]
  exact integral_mono (integrable_polar_outer hG) (integrable_polar_outer hH) fun r => h r.1 r.2

lemma integral_eq_of_sphere {G H : Ed 3 → ℝ} (hG : Integrable G) (hH : Integrable H)
    (h : ∀ r : ℝ, 0 < r → ∫ s, G (r • (s : Ed 3)) ∂sphMeas = ∫ s, H (r • (s : Ed 3)) ∂sphMeas) :
    ∫ ξ, G ξ = ∫ ξ, H ξ :=
  le_antisymm (integral_le_of_sphere hG hH fun r hr => (h r hr).le)
    (integral_le_of_sphere hH hG fun r hr => (h r hr).ge)

/-- Slices of a continuous compactly supported function on phase space. -/
lemma integrable_slice {F : Phase 3 → ℝ} (hF : Continuous F) (hFc : HasCompactSupport F) (x : Ed 3) :
    Integrable fun ξ : Ed 3 => F (x, ξ) := by
  refine (hF.comp (Continuous.prodMk_right x)).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (hFc.isCompact.image continuous_snd) fun ξ hξ => ?_
  by_contra hne
  exact hξ ⟨(x, ξ), subset_tsupport _ hne, rfl⟩

/-- **Comparison on phase space through fibre spheres.** -/
lemma integral_phase_le {F G : Phase 3 → ℝ} (hF : Continuous F) (hFc : HasCompactSupport F)
    (hG : Continuous G) (hGc : HasCompactSupport G)
    (h : ∀ x : Ed 3, ∀ r : ℝ, 0 < r →
      ∫ s, F (x, r • (s : Ed 3)) ∂sphMeas ≤ ∫ s, G (x, r • (s : Ed 3)) ∂sphMeas) :
    ∫ q, F q ≤ ∫ q, G q := by
  have hFi : Integrable F (volume.prod volume) := hF.integrable_of_hasCompactSupport hFc
  have hGi : Integrable G (volume.prod volume) := hG.integrable_of_hasCompactSupport hGc
  rw [Measure.volume_eq_prod, integral_prod _ hFi, integral_prod _ hGi]
  exact integral_mono hFi.integral_prod_left hGi.integral_prod_left fun x =>
    integral_le_of_sphere (integrable_slice hF hFc x) (integrable_slice hG hGc x) (h x)

lemma integral_phase_eq {F G : Phase 3 → ℝ} (hF : Continuous F) (hFc : HasCompactSupport F)
    (hG : Continuous G) (hGc : HasCompactSupport G)
    (h : ∀ x : Ed 3, ∀ r : ℝ, 0 < r →
      ∫ s, F (x, r • (s : Ed 3)) ∂sphMeas = ∫ s, G (x, r • (s : Ed 3)) ∂sphMeas) :
    ∫ q, F q = ∫ q, G q :=
  le_antisymm (integral_phase_le hF hFc hG hGc fun x r hr => (h x r hr).le)
    (integral_phase_le hG hGc hF hFc fun x r hr => (h x r hr).ge)



/-! ### Weighted Bessel on phase space -/

lemma integral_mul_sphProj {k : ℕ} {h : Ed 3 → ℝ}
    (hm : MemLp (fun s : sphere (0 : Ed 3) 1 => h s) 2 sphMeas) :
    ∫ s, h s * sphProj k h s ∂sphMeas = ∫ s, sphProj k h s ^ 2 ∂sphMeas := by
  rw [integral_sphProj_sq, sphProj, ← inner_toL2_polyL2 hm, polyL2_sphProjPoly,
    ← real_inner_self_eq_norm_sq]
  have hP := Submodule.starProjection_apply_mem (harmL2 k) (toL2 h)
  have he : (harmL2 k).starProjection ((harmL2 k).starProjection (toL2 h)) =
      (harmL2 k).starProjection (toL2 h) := Submodule.starProjection_eq_self_iff.mpr hP
  conv_lhs => rw [← he]
  rw [← Submodule.inner_starProjection_left_eq_right]

variable {ω : Ed 3 → ℝ} {φ : ℝ → ℝ}

lemma hasCompactSupport_mul_sq {f g : Phase 3 → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport fun q => f q * g q ^ 2 :=
  hg.mono fun q hq h0 => hq (by simp [h0])

lemma memLp_sphere_slice {h : Phase 3 → ℝ} (hh : Continuous h) (x : Ed 3) (r : ℝ) :
    MemLp (fun s : sphere (0 : Ed 3) 1 => (fun η => h (x, r • η)) s) 2 sphMeas :=
  memLp_fibre hh x r

lemma integrable_sphere {g : Ed 3 → ℝ} (hg : Continuous g) :
    Integrable (fun s : sphere (0 : Ed 3) 1 => g s) sphMeas :=
  (ContinuousMap.memLp (μ := sphMeas) (p := 1) ℝ ⟨fun s => g s, by fun_prop⟩).integrable le_rfl

/-- **Weighted Bessel inequality.** For `h` continuous, compactly supported, vanishing for
`‖ξ‖ < a`, and a weight `ω(x) φ(|ξ|) ≥ 0` constant on fibre spheres,
`Σ_{k ∈ s} ∫ ω φ (fibreProj k h)² ≤ ∫ ω φ h²`. -/
theorem sum_integral_weight_fibreProj_sq_le (hω : Continuous ω) (hω0 : ∀ x, 0 ≤ ω x)
    (hφ : Continuous φ) (hφ0 : ∀ r, 0 ≤ φ r) (s : Finset ℕ) {h : Phase 3 → ℝ}
    (hh : Continuous h) (hhc : HasCompactSupport h) {a : ℝ} (ha : 0 < a)
    (hz : ∀ x ξ, ‖ξ‖ < a → h (x, ξ) = 0) :
    ∑ k ∈ s, ∫ q, ω q.1 * φ ‖q.2‖ * fibreProj k h q ^ 2 ≤ ∫ q, ω q.1 * φ ‖q.2‖ * h q ^ 2 := by
  have hc : ∀ k, Continuous (fibreProj k h) := continuous_fibreProj hh ha hz
  have hcs : ∀ k, HasCompactSupport (fibreProj k h) := hasCompactSupport_fibreProj hhc
  have hW : Continuous fun q : Phase 3 => ω q.1 * φ ‖q.2‖ := by fun_prop
  have hint : ∀ k ∈ s, Integrable fun q : Phase 3 => ω q.1 * φ ‖q.2‖ * fibreProj k h q ^ 2 :=
    fun k _ => (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      (hasCompactSupport_mul_sq (hcs k))
  rw [← integral_finsetSum s hint]
  refine integral_phase_le (by fun_prop) ?_ (by fun_prop) ?_ fun x r hr => ?_
  · have := HasCompactSupport.finset_sum (s := s) fun k _ =>
      hasCompactSupport_mul_sq (f := fun q : Phase 3 => ω q.1 * φ ‖q.2‖) (hcs k)
    convert this using 1; ext q; simp [Finset.sum_apply]
  · exact hasCompactSupport_mul_sq hhc
  · have hsl := memLp_sphere_slice hh x r
    have e1 : ∀ t : sphere (0 : Ed 3) 1, (∑ k ∈ s, ω (x, r • (t : Ed 3)).1 *
        φ ‖(x, r • (t : Ed 3)).2‖ * fibreProj k h (x, r • (t : Ed 3)) ^ 2) =
        ω x * φ r * ∑ k ∈ s, sphProj k (fun η => h (x, r • η)) t ^ 2 := by
      intro t
      simp only [norm_smul_sphere hr t, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [fibreProj_smul_sphere k h x hr t]
    have e2 : ∀ t : sphere (0 : Ed 3) 1, ω (x, r • (t : Ed 3)).1 * φ ‖(x, r • (t : Ed 3)).2‖ *
        h (x, r • (t : Ed 3)) ^ 2 = ω x * φ r * (fun η => h (x, r • η)) t ^ 2 := by
      intro t; simp only [norm_smul_sphere hr t]
    simp only [e1, e2]
    rw [integral_const_mul, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hω0 x) (hφ0 r))
    rw [integral_finsetSum s fun k _ => integrable_sphere (g := fun η => sphProj k _ η ^ 2)
      ((continuous_evalE _).pow 2)]
    exact sum_integral_sphProj_sq_le s hsl


lemma hasCompactSupport_mul_mul {f g g' : Phase 3 → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport fun q => f q * g q * g' q :=
  hg.mono fun q hq h0 => hq (by simp [h0])

/-- `∫ ω φ · h · fibreProj k h = ∫ ω φ (fibreProj k h)²`. -/
theorem integral_weight_mul_fibreProj (hω : Continuous ω) (hφ : Continuous φ) (k : ℕ)
    {h : Phase 3 → ℝ} (hh : Continuous h) (hhc : HasCompactSupport h) {a : ℝ} (ha : 0 < a)
    (hz : ∀ x ξ, ‖ξ‖ < a → h (x, ξ) = 0) :
    ∫ q, ω q.1 * φ ‖q.2‖ * h q * fibreProj k h q =
      ∫ q, ω q.1 * φ ‖q.2‖ * fibreProj k h q ^ 2 := by
  have hc := continuous_fibreProj hh ha hz k
  refine integral_phase_eq (by fun_prop) (hasCompactSupport_mul_mul hhc) (by fun_prop)
    (hasCompactSupport_mul_sq (hasCompactSupport_fibreProj hhc k)) fun x r hr => ?_
  have e : ∀ t : sphere (0 : Ed 3) 1, ω (x, r • (t : Ed 3)).1 * φ ‖(x, r • (t : Ed 3)).2‖ *
      h (x, r • (t : Ed 3)) * fibreProj k h (x, r • (t : Ed 3)) =
      ω x * φ r * ((fun η => h (x, r • η)) t * sphProj k (fun η => h (x, r • η)) t) := by
    intro t; simp only [norm_smul_sphere hr t, fibreProj_smul_sphere k h x hr t]; ring
  have e' : ∀ t : sphere (0 : Ed 3) 1, ω (x, r • (t : Ed 3)).1 * φ ‖(x, r • (t : Ed 3)).2‖ *
      fibreProj k h (x, r • (t : Ed 3)) ^ 2 =
      ω x * φ r * sphProj k (fun η => h (x, r • η)) t ^ 2 := by
    intro t; simp only [norm_smul_sphere hr t, fibreProj_smul_sphere k h x hr t]
  simp only [e, e']
  rw [integral_const_mul, integral_const_mul]
  exact congrArg _ (integral_mul_sphProj (h := fun η => h (x, r • η)) (memLp_sphere_slice hh x r))

/-- Modes of different degrees are orthogonal for weights constant on fibre spheres. -/
theorem integral_weight_fibreProj_mul_fibreProj (hω : Continuous ω) (hφ : Continuous φ)
    {j k : ℕ} (hjk : j ≠ k) {h : Phase 3 → ℝ} (hh : Continuous h) (hhc : HasCompactSupport h)
    {a : ℝ} (ha : 0 < a) (hz : ∀ x ξ, ‖ξ‖ < a → h (x, ξ) = 0) :
    ∫ q, ω q.1 * φ ‖q.2‖ * fibreProj j h q * fibreProj k h q = 0 := by
  have hcj := continuous_fibreProj hh ha hz j
  have hck := continuous_fibreProj hh ha hz k
  have := integral_phase_eq
    (F := fun q => ω q.1 * φ ‖q.2‖ * fibreProj j h q * fibreProj k h q)
    (G := fun _ => (0 : ℝ)) (by fun_prop)
    (hasCompactSupport_mul_mul (hasCompactSupport_fibreProj hhc j)) continuous_const
    HasCompactSupport.zero fun x r hr => by
      have e : ∀ t : sphere (0 : Ed 3) 1, ω (x, r • (t : Ed 3)).1 * φ ‖(x, r • (t : Ed 3)).2‖ *
          fibreProj j h (x, r • (t : Ed 3)) * fibreProj k h (x, r • (t : Ed 3)) =
          ω x * φ r * (sphProj j (fun η => h (x, r • η)) t *
            sphProj k (fun η => h (x, r • η)) t) := by
        intro t
        simp only [norm_smul_sphere hr t, fibreProj_smul_sphere j h x hr t,
          fibreProj_smul_sphere k h x hr t]; ring
      simp only [e]
      rw [integral_const_mul, integral_sphProj_mul_sphProj_eq_zero hjk, mul_zero, integral_zero]
  simpa using this


/-! ### Base derivatives commute with the modes -/

/-- The sphere measure pushed to `Ed 3`. -/
def sphMeasE : Measure (Ed 3) := sphMeas.map (fun s : sphere (0 : Ed 3) 1 => (s : Ed 3))

lemma sphCoef_eq_setIntegral (Y : MvPolynomial (Fin 3) ℝ) (u : Phase 3 → ℝ) (q : Ed 3 × ℝ) :
    sphCoef Y u q = ∫ a in sphere (0 : Ed 3) 1, u (q.1, q.2 • a) * evalE Y a ∂sphMeasE := by
  have hemb : MeasurableEmbedding (fun s : sphere (0 : Ed 3) 1 => (s : Ed 3)) :=
    MeasurableEmbedding.subtype_coe (isClosed_sphere).measurableSet
  have hae : ∀ᵐ a ∂sphMeasE, a ∈ sphere (0 : Ed 3) 1 :=
    (ae_map_iff hemb.measurable.aemeasurable (isClosed_sphere).measurableSet).mpr
      (Eventually.of_forall fun s => s.2)
  rw [Measure.restrict_eq_self_of_ae_mem hae, sphMeasE, hemb.integral_map]
  rfl

instance : IsFiniteMeasure sphMeasE := by unfold sphMeasE; infer_instance

/-- Differentiating a sphere coefficient in the base point. -/
lemma hasDerivAt_sphCoef_line {u : Phase 3 → ℝ} (hu : ContDiff ℝ 1 u)
    (Y : MvPolynomial (Fin 3) ℝ) (x v : Ed 3) (r : ℝ) :
    HasDerivAt (fun t : ℝ => sphCoef Y u (x + t • v, r))
      (sphCoef Y (fun p => fderiv ℝ u p (v, 0)) (x, r)) 0 := by
  set f : Ed 3 → Ed 3 → ℝ := fun x' a => u (x', r • a) * evalE Y a
  have hf : ContDiff ℝ 1 f.uncurry := by
    have h1 : ContDiff ℝ 1 (fun p : Ed 3 × Ed 3 => u (p.1, r • p.2)) :=
      hu.comp (contDiff_fst.prodMk ((contDiff_const (c := r)).smul contDiff_snd))
    exact h1.mul ((contDiff_evalE Y).comp contDiff_snd)
  have hF := hasFDerivAt_integral_of_contDiffOn (μ := sphMeasE) (f := f) (x₀ := x)
    (u := univ) univ_mem (isCompact_sphere 0 1) (measure_ne_top _ _) subset_rfl hf.contDiffOn
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hF' : HasFDerivAt (fun x' => ∫ a in sphere (0 : Ed 3) 1, f x' a ∂sphMeasE)
      (∫ a in sphere (0 : Ed 3) 1, fderiv ℝ (fun x' => f x' a) x ∂sphMeasE) (x + (0 : ℝ) • v) := by
    simpa using hF
  have hc := hF'.comp_hasDerivAt (0 : ℝ) hline
  have heq : (fun t : ℝ => sphCoef Y u (x + t • v, r)) =
      (fun x' => ∫ a in sphere (0 : Ed 3) 1, f x' a ∂sphMeasE) ∘ fun t : ℝ => x + t • v := by
    funext t; simp only [Function.comp, sphCoef_eq_setIntegral, f]
  rw [heq]
  convert hc using 1
  rw [sphCoef_eq_setIntegral, ContinuousLinearMap.integral_apply]
  · refine setIntegral_congr_fun (isClosed_sphere).measurableSet fun a _ => ?_
    simp only [f]
    have hd : HasFDerivAt (fun x' : Ed 3 => u (x', r • a))
        ((fderiv ℝ u (x, r • a)).comp ((ContinuousLinearMap.id ℝ (Ed 3)).prod 0)) x := by
      have := (hu.differentiable one_ne_zero (x, r • a)).hasFDerivAt
      exact this.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const _ x))
    rw [(hd.mul_const (evalE Y a)).fderiv]
    simp [mul_comm]
  · have hg : ContDiff ℝ 1 (Function.uncurry fun (a : Ed 3) (x' : Ed 3) => f x' a) := by
      have h1 : ContDiff ℝ 1 (fun p : Ed 3 × Ed 3 => u (p.2, r • p.1)) :=
        hu.comp (contDiff_snd.prodMk ((contDiff_const (c := r)).smul contDiff_fst))
      exact h1.mul ((contDiff_evalE Y).comp contDiff_fst)
    have := ContDiff.fderiv (f := fun (a : Ed 3) (x' : Ed 3) => f x' a) (g := fun _ => x)
      (n := 0) hg contDiff_const (by norm_num)
    exact this.continuous.continuousOn.integrableOn_compact (isCompact_sphere 0 1)

lemma dd_eq_zero_of_annulus {u : Phase 3 → ℝ} {a : ℝ} (hz : ∀ x ξ, ‖ξ‖ < a → u (x, ξ) = 0)
    (e : Phase 3) {p : Phase 3} (hp : ‖p.2‖ < a) : dd e u p = 0 := by
  have hopen : IsOpen {q : Phase 3 | ‖q.2‖ < a} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hev : u =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact hz q.1 q.2 hq
  simp [dd, hev.fderiv_eq]

/-- **Base derivatives commute with modes.** -/
theorem dd_ex_fibreProj {u : Phase 3 → ℝ} (hu : ContDiff ℝ 1 u) {a : ℝ} (ha : 0 < a)
    (hz : ∀ x ξ, ‖ξ‖ < a → u (x, ξ) = 0) (k : ℕ) (j : Fin 3) (q : Phase 3) :
    dd (ex j) (fibreProj k u) q = fibreProj k (dd (ex j) u) q := by
  have hkz : ∀ x ξ, ‖ξ‖ < a → fibreProj k u (x, ξ) = 0 := fun x ξ hξ =>
    fibreProj_eq_zero_of_sphere k fun s hs => hz _ _ (by
      rw [norm_smul, mem_sphere_zero_iff_norm.mp hs, Real.norm_of_nonneg (norm_nonneg _),
        mul_one]; exact hξ)
  by_cases hqa : ‖q.2‖ < a
  · rw [dd_eq_zero_of_annulus hkz _ hqa]
    refine (fibreProj_eq_zero_of_sphere k fun s hs => ?_).symm
    refine dd_eq_zero_of_annulus hz _ ?_
    simp only
    rw [norm_smul, mem_sphere_zero_iff_norm.mp hs, Real.norm_of_nonneg (norm_nonneg _), mul_one]
    exact hqa
  have hq0 : q.2 ≠ 0 := by
    intro h; rw [h, norm_zero] at hqa; exact hqa ha
  have hdiff : DifferentiableAt ℝ (fibreProj k u) q :=
    ((contDiff_fibreProj hu ha hz k).differentiable one_ne_zero) q
  set v : Ed 3 := EuclideanSpace.single j 1
  have hline : HasDerivAt (fun t : ℝ => q + t • ex j) (ex j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ex j)).const_add q
  have h1 : HasDerivAt (fun t : ℝ => fibreProj k u (q + t • ex j)) (dd (ex j) (fibreProj k u) q)
      0 := by
    have : HasFDerivAt (fibreProj k u) (fderiv ℝ (fibreProj k u) q) (q + (0 : ℝ) • ex j) := by
      simpa using hdiff.hasFDerivAt
    exact this.comp_hasDerivAt (0 : ℝ) hline
  have hpt : ∀ t : ℝ, q + t • ex j = (q.1 + t • v, q.2) := by
    intro t; simp [ex, v, Prod.ext_iff]
  have h2 : HasDerivAt (fun t : ℝ => fibreProj k u (q + t • ex j))
      (fibreProj k (dd (ex j) u) q) 0 := by
    have hcont : Continuous (dd (ex j) u) :=
      (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
    rw [fibreProj_eq_sum_sphCoef k hcont hq0]
    have heq : (fun t : ℝ => fibreProj k u (q + t • ex j)) = fun t => ∑ b,
        sphCoef (harmBasis k b) u (q.1 + t • v, ‖q.2‖) *
          evalE (harmBasis k b) (‖q.2‖⁻¹ • q.2) := by
      funext t
      rw [hpt t, fibreProj_eq_sum_sphCoef k hu.continuous (p := (q.1 + t • v, q.2)) hq0]
    rw [heq]
    refine HasDerivAt.fun_sum fun b _ => ?_
    exact (hasDerivAt_sphCoef_line hu _ q.1 v ‖q.2‖).mul_const _
  exact h1.unique h2

end

end MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D
