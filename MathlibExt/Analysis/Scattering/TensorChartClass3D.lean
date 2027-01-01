/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PolarCapScatChart3D

/-!
# The shared chart class `K` of tensor rigidity (CHART_CLASS.md, plan owner 22:25Z)

The one definition of the chart class, imported by 5d (local injectivity on a cap), the uniform
chart constants, the uniform layer step and the end theorem. No other thread adds fields; a new
field goes through the plan owner. Every field is independent of the height `η` (the
`η`-dependent margins are 5d's `η₀(K)`).

* **1. Shell geometry:** `r ∈ [rlo, rhi]`, `0 < rlo`; `d ∈ [dlo, dhi]`, `0 < dlo ≤ dhi ≤ 1`.
* **2. Scalings:** `l₂, lt, lw, lℓ > 0` with the lateral room `lt + lw + 2 < l₂`, strict (the
  four-square-half-plane condition of REVIEW_1715 L1; F10 withdrawn, plan owner 00:05Z).
* **3. The metric `G`** in Euclidean coordinates, on the collar `Ucol` of the closed chart region
  (`{x > −x_ext}`): `‖G‖_{C⁴} ≤ B` and `G ≥ c_G · I` with `c_G > 0`.
* **4. g-convexity (critical):** the level sets of the foliation `x̃` are strictly `G`-convex on the
  collar, in unit-normal form: `Hess_G x̃ (u, u) ≥ κ_min · |dx̃| · G(u, u)` for `u` tangent to the
  level set (`dx̃ u = 0`), `κ_min > 0`. So that rescaling `x̃` cannot meet it for free
  (REVIEW_CHART_CLASS K2), `x̃` is normalized: `‖x̃‖_{C²} ≤ B_x` and `|dx̃| ≥ c_x > 0` on the collar
  (Euclidean norms; comparable to the `G`-norms by fields 3).
  `Hess_G f (u, v) = D²f(u, v) − df(Γ_G(u, v))` with the coordinate Christoffel symbols `chr` of
  `PolarCapScatChart3D`.
* **6. The collar holds the caps (K6):** `η̄ > 0`, and for every `η ∈ (0, η̄]` the cap image
  `Ψ_η '' closure(region η)` (`η₂ = λ₂ η`) lies in `Ucol` (`Mem.cap_sub`; consumers:
  `Mem.c4_cap`, `Mem.coercive_cap`). 5d's `η₀(K)` is also `≤ η̄`.
* **5. Chart margins, `η → 0` limits:** `m₁ ≤ s₀Lim = (1 + d) r − 1`, `m₄ ≤ hcLim =
  ((1 + d) r)² + d² r² − r²`. The RELATIVE `H_az` margin (`≥ 1 + m₂`, F8) and the angular margin
  (`≥ m₃`) are carried, with these constants, by 5d's `ChartClassBounds`, as in #1716.

`ChartClass.Mem K O rr d G Ucol x̃` is membership of the cap `(O, rr, d, G)` with the collar `Ucol`
and foliation `x̃` supplied by the chart family. The collar is tied to the cap (REVIEW_CHART_CLASS
K4): it contains the ball of radius `x_ext` about the cap's boundary point `x₀ = rr · O e₀`, so it
is never empty and `x_ext` is used (`not_mem_empty_collar`). The chart family keeps its collar
where `x̃` is smooth (K5: for `shellXt R`, strictly inside `‖z‖ < R`). Outputs such as `η₀(K)`
are functions of `K`, never fields.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy (J. Anal.
Math. 136 (2018), arXiv:1410.5145).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.TensorChartClass3D

open Set
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (Form3D chr e x₀ Ψ region)

/-- **The chart class `K`.** Fields 1, 2, the constants of fields 3, 4, 5. -/
structure ChartClass where
  rlo : ℝ
  rhi : ℝ
  dlo : ℝ
  dhi : ℝ
  l₂ : ℝ
  lt : ℝ
  lw : ℝ
  lℓ : ℝ
  B : ℝ
  cG : ℝ
  xext : ℝ
  κmin : ℝ
  Bx : ℝ
  cx : ℝ
  m₁ : ℝ
  m₂ : ℝ
  m₃ : ℝ
  m₄ : ℝ
  /-- The largest cap height `η` the class admits (K6, plan owner 00:55Z). -/
  ηbar : ℝ
  rlo_pos : 0 < rlo
  rlo_le : rlo ≤ rhi
  dlo_pos : 0 < dlo
  dlo_le : dlo ≤ dhi
  /-- Thin caps (REVIEW_1718): `d ≤ 1`. -/
  dhi_le_one : dhi ≤ 1
  lt_pos : 0 < lt
  lw_pos : 0 < lw
  lℓ_pos : 0 < lℓ
  /-- Lateral room for four square half-planes (REVIEW_1715 L1), strict. -/
  lateral_room : lt + lw + 2 < l₂
  B_nonneg : 0 ≤ B
  cG_pos : 0 < cG
  xext_pos : 0 < xext
  /-- The g-convexity margin (critical). -/
  κmin_pos : 0 < κmin
  cx_pos : 0 < cx
  m₁_pos : 0 < m₁
  m₂_pos : 0 < m₂
  m₃_pos : 0 < m₃
  m₄_pos : 0 < m₄
  ηbar_pos : 0 < ηbar
  /-- **The d-ceiling** (REVIEW_1783_SECOND C2): the bend margin of the lower bend bound is
  positive at `η → 0`, `d / ((1 + d) r) < κ_min c_G` for every admitted `d, r`. `d` is a chart
  choice of the cap cover, so the cover meets it by taking `d` small. -/
  d_ceiling : dhi / ((1 + dhi) * rlo) < κmin * cG

namespace ChartClass

variable (K : ChartClass)

theorem l₂_pos : 0 < K.l₂ := by linarith [K.lt_pos, K.lw_pos, K.lateral_room]

theorem dhi_pos : 0 < K.dhi := K.dlo_pos.trans_le K.dlo_le

/-- The `η → 0` limit of `s₀ − 1`. -/
def s₀Lim (rr d : ℝ) : ℝ := (1 + d) * rr - 1

/-- The `η → 0` limit of the hc margin `s₀² + d² r² − (r + η₂′)²` (REVIEW_1679 N1). -/
def hcLim (rr d : ℝ) : ℝ := ((1 + d) * rr) ^ 2 + d ^ 2 * rr ^ 2 - rr ^ 2

/-- The `G`-Hessian `Hess_G f (u, v) = D²f(u, v) − df(Γ_G(u, v))`. -/
def hessG (G : Form3D) (f : E3 → ℝ) (z u v : E3) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ f y u) z v -
    ∑ m, (∑ a, ∑ b, chr G z m a b * u a * v b) * fderiv ℝ f z (e m)

/-- **Membership** of the cap `(O, rr, d, G)`, with the collar `Ucol` of its closed chart region
and the foliation `x̃` of the family, in the class: fields 1, 3, 4, 5 (field 2 is `K` itself). -/
structure Mem (O : E3 ≃ₗᵢ[ℝ] E3) (rr d : ℝ) (G : Form3D) (Ucol : Set E3) (xt : E3 → ℝ) :
    Prop where
  rr_mem : rr ∈ Icc K.rlo K.rhi
  collar_ball : Metric.ball (x₀ O rr) K.xext ⊆ Ucol
  d_mem : d ∈ Icc K.dlo K.dhi
  smooth : ContDiff ℝ 4 G
  /-- `G` is a metric everywhere (`C³`, symmetric, coercive at each point), as `polarCapChart`
  needs; the uniform constants are those on the collar. -/
  metric : MathlibExt.Analysis.Scattering.ThinCapDefs3D.SmoothMetric G
  symm : ∀ z u w, G z u w = G z w u
  c4 : ∀ z ∈ Ucol, ∀ m ≤ 4, ‖iteratedFDeriv ℝ m G z‖ ≤ K.B
  coercive : ∀ z ∈ Ucol, ∀ u, K.cG * ‖u‖ ^ 2 ≤ G z u u
  xt_smooth : ContDiffOn ℝ 2 xt Ucol
  xt_c2 : ∀ z ∈ Ucol, ∀ m ≤ 2, ‖iteratedFDeriv ℝ m xt z‖ ≤ K.Bx
  xt_grad : ∀ z ∈ Ucol, K.cx ≤ ‖fderiv ℝ xt z‖
  convex : ∀ z ∈ Ucol, ∀ u, fderiv ℝ xt z u = 0 →
    K.κmin * ‖fderiv ℝ xt z‖ * G z u u ≤ hessG G xt z u u
  s₀_margin : K.m₁ ≤ s₀Lim rr d
  hc_margin : K.m₄ ≤ hcLim rr d
  /-- **The collar contains every cap point** (REVIEW_1718 K6, plan owner 00:55Z): for each
  admitted height `η ∈ (0, η̄]`, the image under `Ψ_η` of the closed chart region with
  `η₂ = λ₂ η` lies in `Ucol`. So fields 3-4 hold at every point of every admitted cap. -/
  cap_sub : ∀ η ∈ Ioc 0 K.ηbar, Ψ O rr d η '' closure (region O rr d η (K.l₂ * η)) ⊆ Ucol

variable {K}

theorem Mem.d_pos {O : E3 ≃ₗᵢ[ℝ] E3} {rr d : ℝ} {G : Form3D} {Ucol : Set E3} {xt : E3 → ℝ}
    (h : K.Mem O rr d G Ucol xt) : 0 < d := K.dlo_pos.trans_le h.d_mem.1

theorem Mem.d_le_one {O : E3 ≃ₗᵢ[ℝ] E3} {rr d : ℝ} {G : Form3D} {Ucol : Set E3} {xt : E3 → ℝ}
    (h : K.Mem O rr d G Ucol xt) : d ≤ 1 := h.d_mem.2.trans K.dhi_le_one

theorem Mem.rr_pos {O : E3 ≃ₗᵢ[ℝ] E3} {rr d : ℝ} {G : Form3D} {Ucol : Set E3} {xt : E3 → ℝ}
    (h : K.Mem O rr d G Ucol xt) : 0 < rr := K.rlo_pos.trans_le h.rr_mem.1

/-- On the collar, `G` is positive definite (from coercivity). -/
theorem Mem.pos {O : E3 ≃ₗᵢ[ℝ] E3} {rr d : ℝ} {G : Form3D} {Ucol : Set E3} {xt : E3 → ℝ}
    (h : K.Mem O rr d G Ucol xt) {z : E3} (hz : z ∈ Ucol) {u : E3} (hu : u ≠ 0) : 0 < G z u u :=
  lt_of_lt_of_le (mul_pos K.cG_pos (pow_pos (norm_pos_iff.2 hu) 2)) (h.coercive z hz u)

/-- Shrinking the class keeps membership: bigger margin constants are harder to meet. -/
theorem Mem.of_le {K' : ChartClass} {O : E3 ≃ₗᵢ[ℝ] E3} {rr d : ℝ} {G : Form3D} {Ucol : Set E3}
    {xt : E3 → ℝ} (h : K.Mem O rr d G Ucol xt) (hr : Icc K.rlo K.rhi ⊆ Icc K'.rlo K'.rhi)
    (hd : Icc K.dlo K.dhi ⊆ Icc K'.dlo K'.dhi) (hB : K.B ≤ K'.B) (hc : K'.cG ≤ K.cG)
    (hκ : K'.κmin ≤ K.κmin) (hBx : K.Bx ≤ K'.Bx) (hcx : K'.cx ≤ K.cx) (h₁ : K'.m₁ ≤ K.m₁)
    (h₄ : K'.m₄ ≤ K.m₄) (hx : K'.xext ≤ K.xext) (hl : K'.l₂ = K.l₂) (hη : K'.ηbar ≤ K.ηbar) :
    K'.Mem O rr d G Ucol xt where
  rr_mem := hr h.rr_mem
  collar_ball := (Metric.ball_subset_ball hx).trans h.collar_ball
  d_mem := hd h.d_mem
  smooth := h.smooth
  metric := h.metric
  symm := h.symm
  c4 z hz m hm := (h.c4 z hz m hm).trans hB
  coercive z hz u := le_trans (mul_le_mul_of_nonneg_right hc (by positivity)) (h.coercive z hz u)
  xt_smooth := h.xt_smooth
  xt_c2 z hz m hm := (h.xt_c2 z hz m hm).trans hBx
  xt_grad z hz := hcx.trans (h.xt_grad z hz)
  convex z hz u hu := by
    have hG : 0 ≤ G z u u := by
      rcases eq_or_ne u 0 with rfl | hu0
      · simp
      · exact (h.pos hz hu0).le
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ (norm_nonneg _)) hG)
      (h.convex z hz u hu)
  s₀_margin := h₁.trans h.s₀_margin
  hc_margin := h₄.trans h.hc_margin
  cap_sub η hη' := by rw [hl]; exact h.cap_sub η ⟨hη'.1, hη'.2.trans hη⟩

/-- Every point of an admitted cap is a collar point (K6). -/
theorem Mem.mem_of_region {O : E3 ≃ₗᵢ[ℝ] E3} {rr d : ℝ} {G : Form3D} {Ucol : Set E3}
    {xt : E3 → ℝ} (h : K.Mem O rr d G Ucol xt) {η : ℝ} (hη : η ∈ Ioc 0 K.ηbar) {w : E3}
    (hw : w ∈ region O rr d η (K.l₂ * η)) : Ψ O rr d η w ∈ Ucol :=
  h.cap_sub η hη ⟨w, subset_closure hw, rfl⟩

/-- **The `C⁴` bound of `G` holds at every cap point** (K6). -/
theorem Mem.c4_cap {O : E3 ≃ₗᵢ[ℝ] E3} {rr d : ℝ} {G : Form3D} {Ucol : Set E3}
    {xt : E3 → ℝ} (h : K.Mem O rr d G Ucol xt) {η : ℝ} (hη : η ∈ Ioc 0 K.ηbar) {w : E3}
    (hw : w ∈ region O rr d η (K.l₂ * η)) {m : ℕ} (hm : m ≤ 4) :
    ‖iteratedFDeriv ℝ m G (Ψ O rr d η w)‖ ≤ K.B :=
  h.c4 _ (h.mem_of_region hη hw) m hm

/-- **Coercivity of `G` at every cap point** (K6). -/
theorem Mem.coercive_cap {O : E3 ≃ₗᵢ[ℝ] E3} {rr d : ℝ} {G : Form3D} {Ucol : Set E3}
    {xt : E3 → ℝ} (h : K.Mem O rr d G Ucol xt) {η : ℝ} (hη : η ∈ Ioc 0 K.ηbar) {w : E3}
    (hw : w ∈ region O rr d η (K.l₂ * η)) (u : E3) :
    K.cG * ‖u‖ ^ 2 ≤ G (Ψ O rr d η w) u u :=
  h.coercive _ (h.mem_of_region hη hw) u

/-- **Control (K6): a collar that misses one cap point is not admitted.** -/
theorem not_mem_of_cap_point_outside {O : E3 ≃ₗᵢ[ℝ] E3} {rr d : ℝ} {G : Form3D}
    {Ucol : Set E3} {xt : E3 → ℝ} {η : ℝ} (hη : η ∈ Ioc 0 K.ηbar) {w : E3}
    (hw : w ∈ region O rr d η (K.l₂ * η)) (hout : Ψ O rr d η w ∉ Ucol) :
    ¬ K.Mem O rr d G Ucol xt := fun h => hout (h.mem_of_region hη hw)

/-- **Control: a metric degenerate in one direction is in no class.** If `G z u u = 0` for some
`u ≠ 0` at a collar point, coercivity fails. -/
theorem not_mem_of_flat {O : E3 ≃ₗᵢ[ℝ] E3} {rr d : ℝ} {G : Form3D} {Ucol : Set E3}
    {xt : E3 → ℝ} {z : E3} (hz : z ∈ Ucol) {u : E3} (hu : u ≠ 0) (hflat : G z u u = 0) :
    ¬ K.Mem O rr d G Ucol xt := fun h => (h.pos hz hu).ne' hflat

/-- **Control (K4): no cap is in a class with an empty collar.** -/
theorem not_mem_empty_collar {O : E3 ≃ₗᵢ[ℝ] E3} {rr d : ℝ} {G : Form3D} {xt : E3 → ℝ} :
    ¬ K.Mem O rr d G ∅ xt := fun h =>
  h.collar_ball (Metric.mem_ball_self K.xext_pos)

end ChartClass

end MathlibExt.Analysis.Scattering.TensorChartClass3D
