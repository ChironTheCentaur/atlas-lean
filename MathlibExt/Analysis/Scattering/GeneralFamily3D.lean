/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FamilyChart3D
public import MathlibExt.Analysis.Scattering.TrueFamFamilyCore3D

/-!
# A true family on every class chart, from ambient geodesics and clamp data (5d step 6)

The witness family of `TrueFamWitnessFamily3D` (straight lines pulled back by `Φ = Ψ⁻¹`,
reparametrised by a clamp) with the straight line replaced by an AMBIENT `G`-geodesic:

* `AmbientGeo G`: for every start `p` and velocity `u`, a curve `Y p u` with velocity `Yd p u`,
  `Y(0) = p`, `Yd(0) = u`, solving `Y'' = -Γ^G(Y)(Y', Y')` for all time. Supplier: the flow of
  the truncated spray of #1800 (`UnitFamChr3D.geodesic`, `energy_const`), time-rescaled.
* `ClampData c A z λ θ a b δ`: the clamped geodesic stays in `good = capH ∩ {x ∘ Φ ≠ 0}` on
  `[a - 2δ, b + 2δ]`, and for launches in `supp χ` its region times lie in `(a, b)`. Supplier:
  `CapConfineDip3D.capConfine_fwd/bwd` + `no_return` (#1795); NOT proved here (hypothesis `hC`).

Given both, `famG` is a `CurveFamily` on `c.ch` with `TrueFam K (famG …)` (`trueFam_famG`).

No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

open Set Filter Topology Real

noncomputable section

namespace MathlibExt.Analysis.Scattering.GeneralFamily3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D
open MathlibExt.Analysis.Scattering.LocalInjectivity3D
open MathlibExt.Analysis.Scattering.TrueFamFamilyCore3D
open MathlibExt.Analysis.Scattering.CapToEuclid3D (capH isOpen_capH isInvPair_cap IsInvPair
  chrMap)
open MathlibExt.Analysis.Scattering.FamilyChart3D

/-- **Ambient geodesics of `G`** from every start and velocity, for all time. -/
structure AmbientGeo (G : Form3D) where
  /-- Position. -/
  Y : E3 → E3 → ℝ → E3
  /-- Velocity. -/
  Yd : E3 → E3 → ℝ → E3
  Y_zero : ∀ p u, Y p u 0 = p
  Yd_zero : ∀ p u, Yd p u 0 = u
  hasDerivAt_Y : ∀ p u t, HasDerivAt (Y p u) (Yd p u t) t
  hasDerivAt_Yd : ∀ p u t, HasDerivAt (Yd p u) (-chrMap G (Y p u t) (Yd p u t) (Yd p u t)) t

variable {K : ChartClass} (c : ChartAt K) (A : AmbientGeo c.G)

/-- The box launch velocity `Σ (λ, cos θ, sin θ)_i V_i(z)`. -/
def launchW (z : E3) (lam θ : ℝ) : E3 :=
  ∑ i, (WithLp.toLp 2 ![lam, Real.cos θ, Real.sin θ] : E3) i • frame c.rr c.d c.η z i

/-- Its ambient image `u = DΨ_z W`. -/
def uvec (z : E3) (lam θ : ℝ) : E3 := fderiv ℝ (Ψ c.O c.rr c.d c.η) z (launchW c z lam θ)

/-- The ambient geodesic of a launch. -/
def gl (z : E3) (lam θ s : ℝ) : E3 := A.Y (Ψ c.O c.rr c.d c.η z) (uvec c z lam θ) s

/-- Its velocity. -/
def gv (z : E3) (lam θ s : ℝ) : E3 := A.Yd (Ψ c.O c.rr c.d c.η z) (uvec c z lam θ) s

/-- The set where the frame is usable: `capH ∩ {x ∘ Φ ≠ 0}`. -/
def good : Set E3 :=
  {q | q ∈ capH c.O c.rr c.d ∧ xc c.rr c.d c.η (Φ c.O c.rr c.d c.η q) ≠ 0}

/-- **Clamp data** for a launch. -/
structure ClampData (z : E3) (lam θ a b δ : ℝ) : Prop where
  ha : a ≤ 0
  hb : 0 ≤ b
  hδ : 0 < δ
  hgood : ∀ s ∈ Icc (a - 2 * δ) (b + 2 * δ), gl c A z lam θ s ∈ good c
  hout : lam ∈ Function.support K.χ → ∀ s ∈ Icc (a - 2 * δ) (b + 2 * δ), s ∉ Ioo a b →
    Φ c.O c.rr c.d c.η (gl c A z lam θ s) ∉ c.ch.region

/-- The clamp-data hypothesis: every launch with `x(z) ≠ 0` has clamp data. -/
def HasClamp : Prop :=
  ∀ z lam θ, xc c.rr c.d c.η z ≠ 0 → ∃ a b δ, ClampData c A z lam θ a b δ

variable {c A} (hC : HasClamp c A)

/-- The chosen clamp data (`(0, 0, 1)` when `x(z) = 0`, where it is not used). -/
def cd (z : E3) (lam θ : ℝ) : ℝ × ℝ × ℝ :=
  if h : xc c.rr c.d c.η z ≠ 0 then
    ((hC z lam θ h).choose, (hC z lam θ h).choose_spec.choose,
      (hC z lam θ h).choose_spec.choose_spec.choose)
  else (0, 0, 1)

lemma cd_spec {z : E3} (h : xc c.rr c.d c.η z ≠ 0) (lam θ : ℝ) :
    ClampData c A z lam θ (cd hC z lam θ).1 (cd hC z lam θ).2.1 (cd hC z lam θ).2.2 := by
  rw [cd, dite_eq_left_of_eq_true (eq_true h)]
  exact (hC z lam θ h).choose_spec.choose_spec.choose_spec

/-- The clamp of a launch. -/
def σf (z : E3) (lam θ t : ℝ) : ℝ :=
  clamp (cd hC z lam θ).1 (cd hC z lam θ).2.1 (cd hC z lam θ).2.2 t

/-- Its derivative. -/
def σ'f (z : E3) (lam θ t : ℝ) : ℝ :=
  clampK (cd hC z lam θ).1 (cd hC z lam θ).2.1 (cd hC z lam θ).2.2 t

/-- The curves. -/
def γf (z : E3) (lam θ t : ℝ) : E3 :=
  if xc c.rr c.d c.η z = 0 then z else Φ c.O c.rr c.d c.η (gl c A z lam θ (σf hC z lam θ t))

/-- The frame velocities. -/
def velf (z : E3) (lam θ t : ℝ) : E3 :=
  if xc c.rr c.d c.η z = 0 then WithLp.toLp 2 ![lam, Real.cos θ, Real.sin θ] else
    WithLp.toLp 2 fun i => σ'f hC z lam θ t *
      fderiv ℝ (Φ c.O c.rr c.d c.η) (gl c A z lam θ (σf hC z lam θ t))
        (gv c A z lam θ (σf hC z lam θ t)) i / scale c.rr c.d c.η (γf hC z lam θ t) i

lemma hasDerivAt_gl (z : E3) (lam θ s : ℝ) :
    HasDerivAt (gl c A z lam θ) (gv c A z lam θ s) s := A.hasDerivAt_Y _ _ s

lemma continuous_gl (z : E3) (lam θ : ℝ) : Continuous (gl c A z lam θ) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_gl z lam θ s).continuousAt

lemma continuous_gv (z : E3) (lam θ : ℝ) : Continuous (gv c A z lam θ) :=
  continuous_iff_continuousAt.2 fun s => (A.hasDerivAt_Yd _ _ s).continuousAt

lemma frame_indep {w : E3} (hw : xc c.rr c.d c.η w ≠ 0) (a : Fin 3 → ℝ)
    (ha : ∑ k, a k • frame c.rr c.d c.η w k = 0) (k : Fin 3) : a k = 0 := by
  have hsc : scale c.rr c.d c.η w k ≠ 0 := by
    unfold scale
    split_ifs
    · exact div_ne_zero (pow_ne_zero 2 hw) (ρc_pos c.s₀_pos _).ne'
    · exact hw
  have h := congrArg (fun v : E3 => v k) ha
  have hk : (∑ j, a j • frame c.rr c.d c.η w j) k = a k * scale c.rr c.d c.η w k := by
    simp only [frame]
    fin_cases k <;> simp [Fin.sum_univ_three, e_apply]
  simp only at h
  rw [hk] at h
  exact (mul_eq_zero.1 h).resolve_right hsc

section Facts

variable {z : E3} (hx : xc c.rr c.d c.η z ≠ 0) (lam θ : ℝ)
include hx

lemma σf_mem (t : ℝ) : σf hC z lam θ t ∈ Icc ((cd hC z lam θ).1 - 2 * (cd hC z lam θ).2.2)
    ((cd hC z lam θ).2.1 + 2 * (cd hC z lam θ).2.2) := by
  have D := cd_spec hC hx lam θ
  unfold σf
  rcases lt_or_ge t (cd hC z lam θ).1 with h | h
  · have := clamp_left D.ha D.hb D.hδ h
    exact ⟨this.1.le, by linarith [D.hb, D.ha, D.hδ]⟩
  rcases le_or_gt t (cd hC z lam θ).2.1 with h' | h'
  · rw [clamp_eq_self D.ha D.hb ⟨h, h'⟩]
    exact ⟨by linarith [D.hδ], by linarith [D.hδ]⟩
  · have := clamp_right D.ha D.hb D.hδ h'
    exact ⟨by linarith [D.hb, D.ha, D.hδ], this.2.le⟩

lemma σf_not_mem {t : ℝ} (ht : t ∉ Ioo (cd hC z lam θ).1 (cd hC z lam θ).2.1) :
    σf hC z lam θ t ∉ Ioo (cd hC z lam θ).1 (cd hC z lam θ).2.1 := by
  have D := cd_spec hC hx lam θ
  rcases lt_or_ge t (cd hC z lam θ).1 with h | h
  · exact fun hm => absurd hm.1 (not_lt.2 (clamp_left D.ha D.hb D.hδ h).2.le)
  rcases le_or_gt t (cd hC z lam θ).2.1 with h' | h'
  · rw [σf, clamp_eq_self D.ha D.hb ⟨h, h'⟩]; exact ht
  · exact fun hm => absurd hm.2 (not_lt.2 (clamp_right D.ha D.hb D.hδ h').1.le)

lemma gl_good (t : ℝ) : gl c A z lam θ (σf hC z lam θ t) ∈ good c :=
  (cd_spec hC hx lam θ).hgood _ (σf_mem hC hx lam θ t)

lemma γf_eq (t : ℝ) :
    γf hC z lam θ t = Φ c.O c.rr c.d c.η (gl c A z lam θ (σf hC z lam θ t)) := by
  simp only [γf, hx, ↓reduceIte]

lemma scale_γf_ne (t : ℝ) (i : Fin 3) : scale c.rr c.d c.η (γf hC z lam θ t) i ≠ 0 := by
  have hg := (gl_good hC hx lam θ t).2
  rw [← γf_eq hC hx] at hg
  unfold scale
  split_ifs
  · exact div_ne_zero (pow_ne_zero 2 hg) (ρc_pos c.s₀_pos _).ne'
  · exact hg

omit hx in
lemma hasFDerivAt_Φ {q : E3} (hq : q ∈ capH c.O c.rr c.d) :
    HasFDerivAt (Φ c.O c.rr c.d c.η) (fderiv ℝ (Φ c.O c.rr c.d c.η) q) q :=
  (((isInvPair_cap c.s₀_pos).smooth_inv.contDiffAt (isOpen_capH.mem_nhds hq)).differentiableAt
    (by norm_num)).hasFDerivAt

lemma sum_velf (t : ℝ) : ∑ i, velf hC z lam θ t i • frame c.rr c.d c.η (γf hC z lam θ t) i =
    σ'f hC z lam θ t • fderiv ℝ (Φ c.O c.rr c.d c.η) (gl c A z lam θ (σf hC z lam θ t))
      (gv c A z lam θ (σf hC z lam θ t)) := by
  have hv : ∀ i, velf hC z lam θ t i • frame c.rr c.d c.η (γf hC z lam θ t) i =
      (σ'f hC z lam θ t • fderiv ℝ (Φ c.O c.rr c.d c.η) (gl c A z lam θ (σf hC z lam θ t))
        (gv c A z lam θ (σf hC z lam θ t))) i • e i := by
    intro i
    rw [frame, smul_smul]
    congr 1
    simp only [velf, hx, ↓reduceIte, PiLp.smul_apply, smul_eq_mul]
    exact div_mul_cancel₀ _ (scale_γf_ne hC hx lam θ t i)
  simp only [hv]
  exact CapToEuclid3D.sum_smul_e _

lemma hasDerivAt_γf (t : ℝ) : HasDerivAt (γf hC z lam θ)
    (∑ i, velf hC z lam θ t i • frame c.rr c.d c.η (γf hC z lam θ t) i) t := by
  rw [sum_velf hC hx]
  have hΦ := hasFDerivAt_Φ (c := c) (gl_good hC hx lam θ t).1
  have hσ : HasDerivAt (σf hC z lam θ) (σ'f hC z lam θ t) t := hasDerivAt_clamp t
  have hl := (hasDerivAt_gl (A := A) z lam θ (σf hC z lam θ t)).scomp t hσ
  have h := hΦ.comp_hasDerivAt t hl
  have hfun : γf hC z lam θ = Φ c.O c.rr c.d c.η ∘ (gl c A z lam θ ∘ σf hC z lam θ) := by
    funext s; exact γf_eq hC hx lam θ s
  rw [hfun]
  simpa [map_smul] using h

end Facts

lemma frame_eq_zero {w : E3} (hw : xc c.rr c.d c.η w = 0) (i : Fin 3) :
    frame c.rr c.d c.η w i = 0 := by
  simp only [frame, scale, hw]
  split_ifs <;> simp

/-- **The family** on `c.ch`. -/
def famG : CurveFamily c.ch where
  γ := γf hC
  vel := velf hC
  χ := K.χ
  start z lam θ := by
    by_cases hx : xc c.rr c.d c.η z = 0
    · simp only [γf, hx, ↓reduceIte]
    · have D := cd_spec hC hx lam θ
      rw [γf_eq hC hx, σf, clamp_eq_self D.ha D.hb ⟨D.ha, D.hb⟩, gl, A.Y_zero]
      exact (isInvPair_cap c.s₀_pos).left z
  hasDerivAt_γ z lam θ t := by
    by_cases hx : xc c.rr c.d c.η z = 0
    · have hc : γf hC z lam θ = fun _ => z := by funext s; simp only [γf, hx, ↓reduceIte]
      change HasDerivAt (γf hC z lam θ) (∑ i, velf hC z lam θ t i • frame c.rr c.d c.η
        (γf hC z lam θ t) i) t
      rw [hc]
      simp only [frame_eq_zero hx, smul_zero, Finset.sum_const_zero]
      exact hasDerivAt_const t z
    · exact hasDerivAt_γf hC hx lam θ t

/-- `famG` is launched by `Launch`. -/
theorem launch_famG : Launch (K := K) (famG hC) := by
  refine ⟨rfl, fun z lam θ => ?_⟩
  change velf hC z lam θ 0 = _
  by_cases hx : xc c.rr c.d c.η z = 0
  · simp only [velf, hx, ↓reduceIte]
  · have D := cd_spec hC hx lam θ
    have h0 : σf hC z lam θ 0 = 0 := by rw [σf, clamp_eq_self D.ha D.hb ⟨D.ha, D.hb⟩]
    have h0' : σ'f hC z lam θ 0 = 1 := by rw [σ'f, clampK_eq_one ⟨D.ha, D.hb⟩]
    have hγ0 : γf hC z lam θ 0 = z := by
      rw [γf_eq hC hx, h0, gl, A.Y_zero]; exact (isInvPair_cap c.s₀_pos).left z
    ext i
    simp only [velf, hx, ↓reduceIte, h0, h0', one_mul, hγ0, gl, gv, A.Y_zero, A.Yd_zero]
    rw [uvec, (isInvPair_cap c.s₀_pos).fderiv_inv_comp]
    have hsc : scale c.rr c.d c.η z i ≠ 0 := by
      have := scale_γf_ne hC hx lam θ 0 i; rwa [hγ0] at this
    have hW : launchW c z lam θ i =
        (WithLp.toLp 2 ![lam, Real.cos θ, Real.sin θ] : E3) i * scale c.rr c.d c.η z i := by
      simp only [launchW, frame]
      fin_cases i <;> simp [Fin.sum_univ_three, e_apply]
    rw [hW, mul_div_cancel_right₀ _ hsc]

lemma not_mem_reg_of_x {w : E3} (hw : xc c.rr c.d c.η w = 0) : w ∉ c.ch.region :=
  fun h => absurd (show 0 < xc c.rr c.d c.η w from h.1) (by rw [hw]; exact lt_irrefl 0)

/-- The curve of a launch in `supp χ` is in the region only at times of `(a, b)`. -/
theorem mem_Ioo_of_reg {z : E3} (hx : xc c.rr c.d c.η z ≠ 0) {lam θ : ℝ}
    (hlam : lam ∈ Function.support K.χ) {t : ℝ} (hr : γf hC z lam θ t ∈ c.ch.region) :
    t ∈ Ioo (cd hC z lam θ).1 (cd hC z lam θ).2.1 := by
  by_contra ht
  rw [γf_eq hC hx] at hr
  exact (cd_spec hC hx lam θ).hout hlam _ (σf_mem hC hx lam θ t) (σf_not_mem hC hx lam θ ht) hr

lemma velf_eq_sum {z : E3} (hx : xc c.rr c.d c.η z ≠ 0) (lam θ t : ℝ) :
    velf hC z lam θ t = ∑ i, (σ'f hC z lam θ t *
      fderiv ℝ (Φ c.O c.rr c.d c.η) (gl c A z lam θ (σf hC z lam θ t))
        (gv c A z lam θ (σf hC z lam θ t)) i /
        scale c.rr c.d c.η (γf hC z lam θ t) i) • e i := by
  rw [← CapToEuclid3D.sum_smul_e (velf hC z lam θ t)]
  simp only [velf, hx, ↓reduceIte]

lemma continuous_γf {z : E3} (hx : xc c.rr c.d c.η z ≠ 0) (lam θ : ℝ) :
    Continuous (γf hC z lam θ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_γf hC hx lam θ t).continuousAt

lemma continuous_fderiv_gl {z : E3} (hx : xc c.rr c.d c.η z ≠ 0) (lam θ : ℝ) :
    Continuous fun t => fderiv ℝ (Φ c.O c.rr c.d c.η) (gl c A z lam θ (σf hC z lam θ t)) := by
  have hc : ContinuousOn (fderiv ℝ (Φ c.O c.rr c.d c.η)) (capH c.O c.rr c.d) :=
    (isInvPair_cap c.s₀_pos).smooth_inv.continuousOn_fderiv_of_isOpen isOpen_capH (by norm_num)
  have hσ : Continuous (σf hC z lam θ) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_clamp t).continuousAt
  exact hc.comp_continuous ((continuous_gl (A := A) z lam θ).comp hσ)
    fun t => (gl_good hC hx lam θ t).1

theorem continuous_velf (z : E3) (lam θ : ℝ) : Continuous (velf hC z lam θ) := by
  by_cases hx : xc c.rr c.d c.η z = 0
  · have : velf hC z lam θ = fun _ => WithLp.toLp 2 ![lam, Real.cos θ, Real.sin θ] := by
      funext t; simp only [velf, hx, ↓reduceIte]
    rw [this]; exact continuous_const
  · rw [funext (velf_eq_sum hC hx lam θ)]
    refine continuous_finsetSum _ fun i _ => ?_
    have hσ : Continuous (σf hC z lam θ) :=
      continuous_iff_continuousAt.2 fun t => (hasDerivAt_clamp t).continuousAt
    have hcomp : Continuous fun t => σ'f hC z lam θ t *
        fderiv ℝ (Φ c.O c.rr c.d c.η) (gl c A z lam θ (σf hC z lam θ t))
          (gv c A z lam θ (σf hC z lam θ t)) i /
          scale c.rr c.d c.η (γf hC z lam θ t) i := by
      refine Continuous.div ?_ ((contDiff_scale (n := 0) c.s₀_pos i).continuous.comp
        (continuous_γf hC hx lam θ)) fun t => scale_γf_ne hC hx lam θ t i
      refine continuous_clampK.mul ?_
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        ((continuous_fderiv_gl hC hx lam θ).clm_apply ((continuous_gv (A := A) z lam θ).comp hσ))
    exact hcomp.smul continuous_const

/-- **`famG` solves the frame geodesic ODE at every time of the clamp interval `(a, b)`**, in or
out of the region. -/
theorem hasDerivAt_velf_geod {z : E3} (hx : xc c.rr c.d c.η z ≠ 0) (lam θ : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (cd hC z lam θ).1 (cd hC z lam θ).2.1) :
    HasDerivAt (velf hC z lam θ) (WithLp.toLp 2 fun k => -∑ i, ∑ j,
      c.ch.Γ (γf hC z lam θ t) k i j * velf hC z lam θ t i * velf hC z lam θ t j) t := by
  set a := (cd hC z lam θ).1
  set b := (cd hC z lam θ).2.1
  have hev : ∀ᶠ s in 𝓝 t, s ∈ Ioo a b := isOpen_Ioo.mem_nhds ht
  have hσ : ∀ s ∈ Ioo a b, σf hC z lam θ s = s := fun s hs => by
    have D := cd_spec hC hx lam θ
    exact clamp_eq_self D.ha D.hb ⟨hs.1.le, hs.2.le⟩
  have hσ' : ∀ s ∈ Ioo a b, σ'f hC z lam θ s = 1 := fun s hs =>
    clampK_eq_one ⟨hs.1.le, hs.2.le⟩
  -- the ambient geodesic after `Ψ`
  have hline : ∀ᶠ s in 𝓝 t, fderiv ℝ (Ψ c.O c.rr c.d c.η) (γf hC z lam θ s)
      (∑ i, velf hC z lam θ s i • frame c.rr c.d c.η (γf hC z lam θ s) i) =
        gv c A z lam θ s := by
    filter_upwards [hev] with s hs
    rw [sum_velf hC hx, hσ' s hs, one_smul, γf_eq hC hx, hσ s hs]
    have := (gl_good hC hx lam θ s).1
    rw [hσ s hs] at this
    exact (isInvPair_cap c.s₀_pos).fderiv_comp_inv this _
  have hq : gl c A z lam θ t ∈ capH c.O c.rr c.d := by
    have := (gl_good hC hx lam θ t).1; rwa [hσ t ht] at this
  have hΨγ : Ψ c.O c.rr c.d c.η (γf hC z lam θ t) = gl c A z lam θ t := by
    rw [γf_eq hC hx, hσ t ht]; exact (isInvPair_cap c.s₀_pos).right _ hq
  have hU : HasDerivAt (gv c A z lam θ)
      (-chrMap c.G (Ψ c.O c.rr c.d c.η (γf hC z lam θ t)) (gv c A z lam θ t)
        (gv c A z lam θ t)) t := by
    rw [hΨγ]; exact A.hasDerivAt_Yd _ _ t
  -- `vel` is differentiable at `t`
  set F : ℝ → E3 := fun s => ∑ i, (fderiv ℝ (Φ c.O c.rr c.d c.η) (gl c A z lam θ s)
    (gv c A z lam θ s) i / scale c.rr c.d c.η (Φ c.O c.rr c.d c.η (gl c A z lam θ s)) i) • e i
  have hvF : velf hC z lam θ =ᶠ[𝓝 t] F := by
    filter_upwards [hev] with s hs
    rw [velf_eq_sum hC hx, γf_eq hC hx, hσ s hs, hσ' s hs]
    simp only [one_mul, F]
  have hΦ2 : ContDiffAt ℝ 2 (Φ c.O c.rr c.d c.η) (gl c A z lam θ t) :=
    (isInvPair_cap c.s₀_pos).smooth_inv.contDiffAt (isOpen_capH.mem_nhds hq)
  have hDΦ : DifferentiableAt ℝ (fderiv ℝ (Φ c.O c.rr c.d c.η)) (gl c A z lam θ t) :=
    (hΦ2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hl : DifferentiableAt ℝ (gl c A z lam θ) t := (hasDerivAt_gl z lam θ t).differentiableAt
  have hvl : DifferentiableAt ℝ (gv c A z lam θ) t := (A.hasDerivAt_Yd _ _ t).differentiableAt
  have hFd : DifferentiableAt ℝ F t := by
    refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.smul_const ?_ _
    refine DifferentiableAt.div ?_ ?_ ?_
    · exact (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp t
        ((hDΦ.comp t hl).clm_apply hvl)
    · exact ((contDiff_scale (n := 1) c.s₀_pos i).differentiable one_ne_zero _).comp t
        ((hΦ2.differentiableAt (by norm_num)).comp t hl)
    · have := scale_γf_ne hC hx lam θ t i
      rwa [γf_eq hC hx, hσ t ht] at this
  have hvd : DifferentiableAt ℝ (velf hC z lam θ) t := hFd.congr_of_eventuallyEq hvF
  have hxt : xc c.rr c.d c.η (γf hC z lam θ t) ≠ 0 := by
    have hg := (gl_good hC hx lam θ t).2
    rwa [← γf_eq hC hx] at hg
  exact hasDerivAt_vel_chart c.s₀_pos c.mem.metric (hasDerivAt_γf hC hx lam θ t) hline hU
    hvd.hasDerivAt hxt

/-- **`famG` is geodesic while in the region, for launches in `supp χ`.** -/
theorem isGeodesicOn_famG :
    IsGeodesicOn (famG hC) (Function.support K.χ) c.ch.region := by
  intro z lam θ hlam
  refine ⟨continuous_velf hC z lam θ, fun t hr => ?_⟩
  change γf hC z lam θ t ∈ c.ch.region at hr
  have hx : xc c.rr c.d c.η z ≠ 0 := by
    intro h0
    have : γf hC z lam θ t = z := by simp only [γf, h0, ↓reduceIte]
    rw [this] at hr
    exact not_mem_reg_of_x h0 hr
  exact hasDerivAt_velf_geod hC hx lam θ (mem_Ioo_of_reg hC hx hlam hr)

/-- **No re-entry on a non-geodesic path** (REVIEW_1795_NFORM_SECOND): for a launch in `supp χ`
with `x(z) ≠ 0` there is an interval `(a, b) ∋ 0` on which the curve of `famG` solves the frame
geodesic ODE at EVERY time (in or out of the region) and is the pull-back `Φ ∘ Y` of the ambient
geodesic, and outside which the curve is never in the region. -/
theorem famG_geodesic_interval {z : E3} (hx : xc c.rr c.d c.η z ≠ 0) {lam θ : ℝ}
    (hlam : lam ∈ Function.support K.χ) :
    ∃ a b, a ≤ 0 ∧ 0 ≤ b ∧
      (∀ t, (famG hC).γ z lam θ t ∈ c.ch.region → t ∈ Ioo a b) ∧
      (∀ t ∈ Icc a b, (famG hC).γ z lam θ t = Φ c.O c.rr c.d c.η (gl c A z lam θ t)) ∧
      (∀ t ∈ Ioo a b, HasDerivAt ((famG hC).vel z lam θ) (WithLp.toLp 2 fun k => -∑ i, ∑ j,
        c.ch.Γ ((famG hC).γ z lam θ t) k i j * (famG hC).vel z lam θ t i *
          (famG hC).vel z lam θ t j) t) := by
  have D := cd_spec hC hx lam θ
  refine ⟨(cd hC z lam θ).1, (cd hC z lam θ).2.1, D.ha, D.hb,
    fun t hr => mem_Ioo_of_reg hC hx hlam hr, fun t ht => ?_,
    fun t ht => hasDerivAt_velf_geod hC hx lam θ ht⟩
  change γf hC z lam θ t = _
  rw [γf_eq hC hx, σf, clamp_eq_self D.ha D.hb ht]

/-- **`famG` escapes compact subsets of the region**, for launches in `supp χ`. -/
theorem escapesOn_famG : EscapesOn (famG hC) (Function.support K.χ) := by
  intro L _ hLr z lam θ hlam
  by_cases hx : xc c.rr c.d c.η z = 0
  · refine ⟨0, fun t _ hL => ?_⟩
    have : (famG hC).γ z lam θ t = z := by
      change γf hC z lam θ t = z; simp only [γf, hx, ↓reduceIte]
    rw [this] at hL
    exact not_mem_reg_of_x hx (hLr hL)
  · refine ⟨|(cd hC z lam θ).1| + |(cd hC z lam θ).2.1|, fun t ht hL => ?_⟩
    have hm := mem_Ioo_of_reg hC hx hlam (hLr hL)
    have : |t| ≤ |(cd hC z lam θ).1| + |(cd hC z lam θ).2.1| := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (cd hC z lam θ).1, abs_nonneg (cd hC z lam θ).2.1, hm.1]
      · linarith [le_abs_self (cd hC z lam θ).2.1, abs_nonneg (cd hC z lam θ).1, hm.2]
    linarith

/-- **`famG` is a single arc** for launches in `supp χ` (from `famG_geodesic_interval`). -/
theorem singleArcOn_famG : SingleArcOn (famG hC) (Function.support K.χ) c.ch.region := by
  intro z lam θ hlam t₁ t₂ h₁ h₂ s hs
  have hx : xc c.rr c.d c.η z ≠ 0 := by
    intro h0
    have : (famG hC).γ z lam θ t₁ = z := by
      change γf hC z lam θ t₁ = z; simp only [γf, h0, ↓reduceIte]
    rw [this] at h₁
    exact not_mem_reg_of_x h0 h₁
  obtain ⟨a, b, -, -, hin, -, hode⟩ := famG_geodesic_interval hC hx hlam
  exact hode s ⟨(hin t₁ h₁).1.trans_le hs.1, hs.2.trans_lt (hin t₂ h₂).2⟩

/-- **`TrueFam` on every class chart**, from ambient geodesics and clamp data. -/
theorem trueFam_famG : TrueFam K (famG hC) :=
  ⟨isGeodesicOn_famG hC, escapesOn_famG hC, launch_famG hC, singleArcOn_famG hC⟩

include hC in
theorem trueFam_nonempty_of_clamp : ∃ fam : CurveFamily c.ch, TrueFam K fam :=
  ⟨famG hC, trueFam_famG hC⟩

end MathlibExt.Analysis.Scattering.GeneralFamily3D

/-! ## Clamp data from an interval of good times -/

namespace MathlibExt.Analysis.Scattering.GeneralFamily3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D
open MathlibExt.Analysis.Scattering.LocalInjectivity3D
open MathlibExt.Analysis.Scattering.CapToEuclid3D (capH isOpen_capH isInvPair_cap)

variable {K : ChartClass} {c : ChartAt K} {A : AmbientGeo c.G}

lemma isOpen_good : IsOpen (good c) := by
  have hc : ContinuousOn (fun q => xc c.rr c.d c.η (Φ c.O c.rr c.d c.η q)) (capH c.O c.rr c.d) :=
    (contDiff_xc (n := 0)).continuous.comp_continuousOn
      (isInvPair_cap c.s₀_pos).smooth_inv.continuousOn
  exact hc.isOpen_inter_preimage isOpen_capH isOpen_ne

/-- **Clamp data from an interval of good times.** If the ambient geodesic of a launch is in `good`
on `[a, b]` (`a ≤ 0 ≤ b`) and, for launches in `supp χ`, its pull-back is outside the region at the
times of `[a - ε, b + ε] \ (a, b)`, then the launch has clamp data on `[a, b]`. -/
theorem exists_clampData_of_interval {z : E3} {lam θ a b ε : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hε : 0 < ε) (hgood : ∀ s ∈ Icc a b, gl c A z lam θ s ∈ good c)
    (hout : lam ∈ Function.support K.χ → ∀ s ∈ Icc (a - ε) (b + ε), s ∉ Ioo a b →
      Φ c.O c.rr c.d c.η (gl c A z lam θ s) ∉ c.ch.region) :
    ∃ δ, ClampData c A z lam θ a b δ := by
  have hU : IsOpen (gl c A z lam θ ⁻¹' good c) := isOpen_good.preimage (continuous_gl z lam θ)
  obtain ⟨ρ, hρ, hth⟩ := (isCompact_Icc (a := a) (b := b)).exists_thickening_subset_open hU hgood
  have hab : a ≤ b := ha.trans hb
  refine ⟨min (ρ / 4) (ε / 2), ⟨ha, hb, lt_min (by positivity) (by positivity), ?_, ?_⟩⟩
  · intro s hs
    have hδ1 : min (ρ / 4) (ε / 2) ≤ ρ / 4 := min_le_left _ _
    have hδ0 : 0 < min (ρ / 4) (ε / 2) := lt_min (by positivity) (by positivity)
    apply hth
    rw [Metric.mem_thickening_iff]
    refine ⟨max a (min s b), ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor
    · rcases le_total s b with h | h
      · rw [min_eq_left h]
        rcases le_total a s with h' | h'
        · rw [max_eq_right h']; linarith [hs.1, hs.2, hδ1, hδ0]
        · rw [max_eq_left h']; linarith [hs.1, hs.2, hδ1, hδ0]
      · rw [min_eq_right h, max_eq_right hab]; linarith [hs.1, hs.2, hδ1, hδ0]
    · rcases le_total s b with h | h
      · rw [min_eq_left h]
        rcases le_total a s with h' | h'
        · rw [max_eq_right h']; linarith [hs.1, hs.2, hδ1, hδ0]
        · rw [max_eq_left h']; linarith [hs.1, hs.2, hδ1, hδ0]
      · rw [min_eq_right h, max_eq_right hab]; linarith [hs.1, hs.2, hδ1, hδ0]
  · intro hlam s hs hn
    have hδ2 : min (ρ / 4) (ε / 2) ≤ ε / 2 := min_le_right _ _
    exact hout hlam s ⟨by linarith [hs.1, hs.2, hδ2], by linarith [hs.1, hs.2, hδ2]⟩ hn

end MathlibExt.Analysis.Scattering.GeneralFamily3D

namespace MathlibExt.Analysis.Scattering.GeneralFamily3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D
open MathlibExt.Analysis.Scattering.CapToEuclid3D (capH)

/-- **The cap half-space from height and radius**: a point with `‖q‖ < ρ` above the cap floor
(`‖q + d x₀‖ > s`) lies in `capH` when `ρ² ≤ s² + d² r²` (`d, r ≥ 0`). -/
theorem mem_capH_of_height {O : E3 ≃ₗᵢ[ℝ] E3} {r d s ρ : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hs : 0 ≤ s) (hρ : ρ ^ 2 ≤ s ^ 2 + d ^ 2 * r ^ 2) {q : E3} (hq : ‖q‖ < ρ)
    (hh : s < ‖q + d • x₀ O r‖) : q ∈ capH O r d := by
  change 0 < (O.symm (q + d • x₀ O r)) 0
  set p := O.symm (q + d • x₀ O r)
  have hq' : O.symm q = p - (d * r) • e 0 := by
    simp only [p, map_add, x₀, map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul]
    abel
  have hnq : ‖q‖ ^ 2 = ‖p‖ ^ 2 - 2 * (d * r) * p 0 + (d * r) ^ 2 := by
    rw [← LinearIsometryEquiv.norm_map O.symm q, hq', @norm_sub_sq_real, norm_smul,
      real_inner_smul_right]
    have he : ‖e 0‖ = 1 := by simp [e]
    have hi : inner ℝ p (e 0) = p 0 := by simp [e, PiLp.inner_apply]
    rw [he, hi, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; ring
  have hnp : s < ‖p‖ := by
    rw [LinearIsometryEquiv.norm_map]; exact hh
  by_contra h0
  push Not at h0
  have h1 : s ^ 2 < ‖p‖ ^ 2 := by nlinarith
  have h2 : 0 ≤ -(2 * (d * r) * p 0) := by nlinarith [mul_nonneg hd hr]
  have h3 : ‖q‖ ^ 2 < ρ ^ 2 := by nlinarith [norm_nonneg q]
  nlinarith

end MathlibExt.Analysis.Scattering.GeneralFamily3D

namespace MathlibExt.Analysis.Scattering.GeneralFamily3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D
open MathlibExt.Analysis.Scattering.LocalInjectivity3D
open MathlibExt.Analysis.Scattering.CapToEuclid3D (isInvPair_cap Ψ_mem_capH)

variable {K : ChartClass} {c : ChartAt K} {A : AmbientGeo c.G}

/-- **Exit times of a kept launch**: an interval `[a, b] ∋ 0` of good times, outside of which (on a
margin `ε`) the pulled-back geodesic is not in the region. The supplier is capConfine + no_return
(#1795), for charts with `η` below a class height (REVIEW_1799 coordinator note 04:23Z). -/
def ExitTimes (c : ChartAt K) (A : AmbientGeo c.G) (z : E3) (lam θ : ℝ) : Prop :=
  ∃ a b ε, a ≤ 0 ∧ 0 ≤ b ∧ 0 < ε ∧ (∀ s ∈ Icc a b, gl c A z lam θ s ∈ good c) ∧
    ∀ s ∈ Icc (a - ε) (b + ε), s ∉ Ioo a b → Φ c.O c.rr c.d c.η (gl c A z lam θ s) ∉ c.ch.region

/-- **`HasClamp` from exit times of the kept launches.** Launches outside `supp χ` take the tiny
clamp `a = b = 0` (the start `Ψ z` is good since `x(z) ≠ 0`). -/
theorem hasClamp_of_exits
    (hex : ∀ z lam θ, xc c.rr c.d c.η z ≠ 0 → lam ∈ Function.support K.χ → ExitTimes c A z lam θ) :
    HasClamp c A := by
  intro z lam θ hx
  by_cases hlam : lam ∈ Function.support K.χ
  · obtain ⟨a, b, ε, ha, hb, hε, hg, ho⟩ := hex z lam θ hx hlam
    obtain ⟨δ, hδ⟩ := exists_clampData_of_interval ha hb hε hg (fun _ => ho)
    exact ⟨a, b, δ, hδ⟩
  · have hg0 : ∀ s ∈ Icc (0 : ℝ) 0, gl c A z lam θ s ∈ good c := by
      intro s hs
      obtain rfl : s = 0 := le_antisymm hs.2 hs.1
      rw [gl, A.Y_zero]
      exact ⟨Ψ_mem_capH c.s₀_pos z, by rw [(isInvPair_cap c.s₀_pos).left]; exact hx⟩
    obtain ⟨δ, hδ⟩ := exists_clampData_of_interval (le_refl 0) (le_refl 0) one_pos hg0
      (fun h => absurd h hlam)
    exact ⟨0, 0, δ, hδ⟩

/-- **`TrueFam` on a class chart from exit times of the kept launches.** -/
theorem trueFam_of_exits
    (hex : ∀ z lam θ, xc c.rr c.d c.η z ≠ 0 → lam ∈ Function.support K.χ → ExitTimes c A z lam θ) :
    ∃ fam : CurveFamily c.ch, TrueFam K fam :=
  trueFam_nonempty_of_clamp (hasClamp_of_exits hex)

end MathlibExt.Analysis.Scattering.GeneralFamily3D
