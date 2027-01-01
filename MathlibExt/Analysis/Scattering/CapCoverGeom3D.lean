/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CapFieldBdry3D
public import MathlibExt.Analysis.Scattering.CapCoverRotations3D

/-!
# `CapGeom` for one cap of the cover (CAP_COVER_PLAN §5, item D)

For a chart `c` of a class `K` with cap point `u = O e₀` at radius `r = c.rr`, height `η`, depth
`d`, and `a = (1 + d)/(4 d r_hi)`, the **piece** of `c` is the cone-annulus

`pieceOf c = {r − η/4 < ‖z‖ < r + l₂ η/4, (1 − a η/4) ‖z‖ < ⟪u, z⟫}`.

`capGeom_pieceOf` proves every condition of `CapFieldBdry3D.CapGeom c G Mset (pieceOf c) Ω_σ`
from numeric conditions on the chart and two facts about the shell:
* `hband`: `Mset` contains the band `τlo ≤ ‖z‖ < R₀` (the end theorem's `hMband`, REVIEW_HOLE);
* `Mset ⊆ closedBall 0 R₀`.
The chart's radius is the level (`r = σ`, with room `r + l₂ η ≤ R`) or the top radius `r = R₀ ≤ σ`.

The cutoff is `exists_cutoff_coneP` between the piece and the cone-annulus
`{r − η/2 < ‖z‖ < r + l₂ η/2, (1 − a η) ‖z‖ < ⟪u, z⟫}`, which lies in the cap region by (P1)
(`corner_ok`). Off `M` its support is above `R₀ ≥ r` up to the null sphere `‖z‖ = R₀`, hence in the
collar image.

No mathematical novelty is claimed.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric

noncomputable section

namespace MathlibExt.Analysis.Scattering.CapCoverGeom3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (Ψ s₀ e region Form3D)
open MathlibExt.Analysis.Scattering.CapCoverCones3D (cone coneP coneP_subset_image_region corner_ok)
open MathlibExt.Analysis.Scattering.CapCoverRotations3D (exists_cutoff_coneP)
open MathlibExt.Analysis.Scattering.TensorLayerStripping3D (Omega)
open MathlibExt.Analysis.Scattering.UCOnTau3D (shellXt)

variable {K : LocalInjectivity3D.ChartClass}

/-- The cone slope `a = (1 + d)/(4 d r_hi)` of a chart (CAP_COVER_PLAN §5). -/
def slope (c : LocalInjectivity3D.ChartAt K) : ℝ := (1 + c.d) / (4 * c.d * K.rhi)

/-- **The piece of a cap**: the cone-annulus around `O e₀` with radii `(r − η/4, r + l₂ η/4)`
and cone parameter `1 − a η/4`. -/
def pieceOf (c : LocalInjectivity3D.ChartAt K) : Set E3 :=
  coneP (c.O (e 0)) (1 - slope c * c.η / 4) (c.rr - c.η / 4) (c.rr + K.l₂ * c.η / 4)

/-- The support cone-annulus of the cap's cutoff. -/
def suppOf (c : LocalInjectivity3D.ChartAt K) : Set E3 :=
  coneP (c.O (e 0)) (1 - slope c * c.η) (c.rr - c.η / 2) (c.rr + K.l₂ * c.η / 2)

theorem norm_Oe0 (c : LocalInjectivity3D.ChartAt K) : ‖c.O (e 0)‖ = 1 := by
  rw [c.O.norm_map]; simp [e]

theorem slope_pos (c : LocalInjectivity3D.ChartAt K) : 0 < slope c := by
  have := c.mem.d_pos
  have : 0 < K.rhi := c.mem.rr_pos.trans_le c.mem.rr_mem.2
  unfold slope; positivity

/-- **(P1) for the support**: for `η ≤ (1 + d) r/2` and `a η ≤ 1`, the support cone-annulus lies in
the image of the cap region. -/
theorem suppOf_subset (c : LocalInjectivity3D.ChartAt K) (hηr : c.η ≤ (1 + c.d) * c.rr / 2)
    (hγ : slope c * c.η ≤ 1) : suppOf c ⊆ Ψ c.O c.rr c.d c.η '' c.ch.region := by
  have hd := c.mem.d_pos
  have hr := c.mem.rr_pos
  have he := c.η_pos
  have hl := K.l₂_pos
  have hrη : 0 ≤ c.rr - c.η / 2 := by nlinarith [c.mem.d_le_one]
  have hγ' : 0 ≤ 1 - (1 + c.d) / (4 * c.d * K.rhi) * c.η := by
    simp only [slope] at hγ; linarith
  have h := coneP_subset_image_region (O := c.O) (η₂ := K.l₂ * c.η)
    (γ := 1 - (1 + c.d) / (4 * c.d * K.rhi) * c.η) (δ := c.η / 2) (h := K.l₂ * c.η / 2)
    c.s₀_pos hγ' hd.le hr.le hrη (by nlinarith [mul_pos hl he])
    (corner_ok hd c.mem.d_le_one hr c.mem.rr_mem.2 he.le hηr)
  exact h

theorem pieceOf_subset_suppOf (c : LocalInjectivity3D.ChartAt K) : pieceOf c ⊆ suppOf c := by
  have he := c.η_pos
  have hl := K.l₂_pos
  have ha := slope_pos c
  rintro z ⟨⟨h1, h2⟩, h3⟩
  simp only [cone, mem_ofPred_eq] at h3
  refine ⟨⟨by linarith, by nlinarith⟩, ?_⟩
  simp only [cone, mem_ofPred_eq]
  have : (1 - slope c * c.η) * ‖z‖ ≤ (1 - slope c * c.η / 4) * ‖z‖ :=
    mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
  linarith

/-- A point of the region image with `‖z‖ > r` is in the collar image. -/
theorem mem_collar_of (c : LocalInjectivity3D.ChartAt K) {z : E3}
    (hz : z ∈ Ψ c.O c.rr c.d c.η '' c.ch.region) (hr : c.rr < ‖z‖) :
    z ∈ Ψ c.O c.rr c.d c.η '' c.collar := by
  obtain ⟨w, hw, rfl⟩ := hz
  refine ⟨w, ⟨hw, fun hM => ?_⟩, rfl⟩
  have : ‖Ψ c.O c.rr c.d c.η w‖ ≤ c.rr := hM
  linarith

/-- A point of the collar image has `r < ‖z‖ < r + l₂ η`. -/
theorem norm_of_mem_collar (c : LocalInjectivity3D.ChartAt K) {z : E3}
    (hz : z ∈ Ψ c.O c.rr c.d c.η '' c.collar) : c.rr < ‖z‖ ∧ ‖z‖ < c.rr + K.l₂ * c.η := by
  obtain ⟨w, ⟨hw, hM⟩, rfl⟩ := hz
  refine ⟨?_, hw.2⟩
  by_contra h
  exact hM (not_lt.1 h)

/-- **`CapGeom` for one cap of the cover.** `τlo ≥ 0`, `Mset ⊇ {τlo ≤ ‖z‖ < R₀}`,
`Mset ⊆ closedBall 0 R₀`; the chart has `η ≤ ηKorn`, `η ≤ (1 + d) r/2`, `a η ≤ 1`,
`τlo ≤ r − η/2`, `r ≤ R₀`, `r ≤ σ`, and either `r = σ` with room `r + l₂ η ≤ R`, or `r = R₀`. -/
theorem capGeom_pieceOf (c : LocalInjectivity3D.ChartAt K) {G : Form3D} {Mset : Set E3}
    {τlo R₀ R σ : ℝ} (hG : c.G = G) (hK : c.η ≤ CapFieldBdry3D.ηKorn K)
    (hηr : c.η ≤ (1 + c.d) * c.rr / 2) (hγ : slope c * c.η ≤ 1) (hτ0 : 0 ≤ τlo)
    (hτ : τlo ≤ c.rr - c.η / 2) (hband : {z : E3 | τlo ≤ ‖z‖ ∧ ‖z‖ < R₀} ⊆ Mset)
    (hMsub : Mset ⊆ closedBall 0 R₀) (hrR₀ : c.rr ≤ R₀) (hσ : c.rr ≤ σ)
    (htop : (c.rr = σ ∧ c.rr + K.l₂ * c.η ≤ R) ∨ c.rr = R₀) :
    CapFieldBdry3D.CapGeom c G Mset (pieceOf c) (Omega (shellXt R) σ) := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := CapFieldBdry3D.chartAt_korn c hK
  have he := c.η_pos
  have hl := K.l₂_pos
  have ha := slope_pos c
  have hsub := suppOf_subset c hηr hγ
  obtain ⟨χ, hχ, hχc, hχs, hχ1⟩ := exists_cutoff_coneP (norm_Oe0 c)
    (γ₁ := 1 - slope c * c.η / 4) (γ₂ := 1 - slope c * c.η) (a₁ := c.rr - c.η / 4)
    (a₂ := c.rr - c.η / 2) (b₁ := c.rr + K.l₂ * c.η / 4) (b₂ := c.rr + K.l₂ * c.η / 2)
    (by linarith) (by nlinarith) (by nlinarith) (by linarith) (by linarith) (by nlinarith)
    (by nlinarith)
  refine ⟨k1, k2, k3, k4, k5, hG, χ, hχ, hχc, hχs.trans hsub, ?_,
    (pieceOf_subset_suppOf c).trans hsub, hχ1, ?_, ?_⟩
  · -- off `M`, the support is above `R₀ ≥ r`, up to the null sphere `‖z‖ = R₀`
    have h0 : ∀ᵐ z ∂(volume : Measure E3), z ∉ sphere (0 : E3) R₀ := by
      rw [ae_iff]
      exact measure_mono_null (fun z hz => not_not.1 hz)
        (Measure.addHaar_sphere (volume : Measure E3) (0 : E3) R₀)
    filter_upwards [h0] with z hz hzs
    obtain ⟨hzt, hzM⟩ := hzs
    have hzS := hχs hzt
    have hlo : τlo ≤ ‖z‖ := by linarith [hzS.1.1]
    have hR : R₀ < ‖z‖ := by
      rcases lt_trichotomy ‖z‖ R₀ with h | h | h
      · exact absurd (hband ⟨hlo, h⟩) hzM
      · exact absurd (mem_sphere_zero_iff_norm.2 h) hz
      · exact h
    exact mem_collar_of c (hsub ((hχs hzt))) (by linarith)
  · -- above the level, the piece is in the collar image
    rintro z ⟨hzΩ, hzP⟩
    have hzS := pieceOf_subset_suppOf c hzP
    have hr0 := c.mem.rr_pos
    simp only [Omega, shellXt, mem_ofPred_eq] at hzΩ
    split_ifs at hzΩ with h
    · exact mem_collar_of c (hsub hzS) (by linarith)
    · linarith
  · -- the collar image is in `Ω_σ` (level caps, room) or off `M` (top caps)
    intro z hz
    obtain ⟨h1, h2⟩ := norm_of_mem_collar c hz
    rcases htop with ⟨hrσ, hroom⟩ | hr
    · left
      have hzR : ‖z‖ < R := by linarith
      simp only [Omega, shellXt, mem_ofPred_eq, hzR, ↓reduceIte]
      linarith
    · right
      intro hzM
      have := hMsub hzM
      rw [mem_closedBall, dist_zero_right] at this
      linarith

end MathlibExt.Analysis.Scattering.CapCoverGeom3D
