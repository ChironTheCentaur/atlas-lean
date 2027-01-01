/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchWeightAssembly3D

/-!
# The launch coordinates on the box maps, as `Cmp` pairs in `Δ` (K2B-4c, step 3, part h)

The entry point of the concrete feed (`Δ`-half). The true launch point is the box map
`U = boxU ψ z a t` (`diag(s)⁻¹ ψ(z, z + diag(s)Δ)`), the frozen one `V = frozenPsi(own) 0`.
Under the hypotheses of `box_model_le` / `box_model_fderiv_le`, with

* `δ = t (2M₂ ‖Δ‖² + M₃/(2a) ‖Δ‖³)` (`box_model_le`: `‖U Δ − V Δ‖ ≤ δ`),
* `δ′ = t (4M₂ ‖Δ‖ + M₃/a ‖Δ‖²)` (`norm_boxU'_sub_le`: `‖U′ − V′‖ ≤ δ′`),
* `L = 1 + 2K‖Δ‖` (`norm_frozenV'_le`), `K = |A₁| + 2|B| + |A₂|`, `s = |Δ′|` (`frozen_cylS`),

and the smallness `δ ≤ s/2`, `box_coord_cmps` gives the four coordinate pairs `λ, s, cos θ,
sin θ` with the constants of `cmp_cylL`, `cmp_cylS`, `cmp_dir`, and `box_bend_cmp` the bend
`κ = bendForm(own)(cos θ, sin θ)` at both ends (`cmp_bend`, `4K′·4δ/s`, `K′ = |A₁|+|B|+|A₂|`).
These are the inputs of `rel_ownBendWeight`, `rel_conj` and `rel_tensor`.

Route for the conjugation (REVIEW_1788_SECOND C1): `rel_conj`'s `ηe` carries `F·2(1+|λ|)δ`;
the feed takes `δ = O(x·d)` (`δ/|Δ| = t·O(|Δ| + |Δ|²)`, `x = t`) and puts the `(1+|λ|)`
growth into the envelope, where `W′`'s Gaussian pays it. C2: the box family gives `κ₀ ≥ m`
(`κ₀ > 0`), which implies the `m ≤ |κ₀|` used here.
-/

@[expose] public section

noncomputable section

open Set

open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA frozenPsi)
open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D (cylS cylL)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (ownA₁ ownA₂ ownB box_model_le)
open MathlibExt.Analysis.Scattering.LaunchCoordCompare3D (abs_cylS_sub_le frozen_cylS)
open MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D (boxU boxU' frozenV' sD lD dirD
  hasFDerivAt_boxU hasFDerivAt_frozenV norm_frozenV'_le norm_boxU'_sub_le abs_dir_le)
open MathlibExt.Analysis.Scattering.LaunchFactorCmp3D (cmp_cylS cmp_cylL cmp_dir)
open MathlibExt.Analysis.Scattering.LaunchWeightAssembly3D (cmp_bend bendD)
open MathlibExt.Analysis.Scattering.LaunchCmpCalc3D (Cmp)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchBoxFeed3D

variable {ψ : E3 × E3 → E3} {z Δ : E3} {a t M₂ M₃ : ℝ}

/-- The box hypotheses, bundled. -/
structure BoxHyp (ψ : E3 × E3 → E3) (z Δ : E3) (a t M₂ M₃ : ℝ) : Prop where
  ha : 0 < a
  ht : 0 < t
  hat : a * t ≤ 1
  hψ0 : ψ (z, z) = 0
  hψ1 : ∀ v : E3, fderiv ℝ ψ (z, z) ((0 : E3), v) = v
  hM₂ : ‖iteratedFDeriv ℝ 2 ψ (z, z)‖ ≤ M₂
  hψ : ∀ r ∈ Icc (0 : ℝ) 1,
    ContDiffAt ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))
  hM₃ : ∀ r ∈ Icc (0 : ℝ) 1,
    ‖iteratedFDeriv ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))‖ ≤ M₃

/-- The frozen launch point. -/
def boxV (ψ : E3 × E3 → E3) (z : E3) (a : ℝ) (Δ : E3) : E3 :=
  frozenPsi (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) 0 Δ

theorem BoxHyp.differentiableAt (h : BoxHyp ψ z Δ a t M₂ M₃) :
    DifferentiableAt ℝ ψ (z, z + diagLin (boxScaleA a t) Δ) := by
  have hpt : (z, z) + (1 : ℝ) • ((0 : E3), diagLin (boxScaleA a t) Δ) =
      (z, z + diagLin (boxScaleA a t) Δ) := by ext <;> simp
  have := h.hψ 1 ⟨zero_le_one, le_rfl⟩
  rw [hpt] at this
  exact this.differentiableAt (by norm_num)

theorem BoxHyp.hU (h : BoxHyp ψ z Δ a t M₂ M₃) :
    HasFDerivAt (boxU ψ z a t) (boxU' ψ z a t Δ) Δ := hasFDerivAt_boxU h.differentiableAt

theorem BoxHyp.hV (_h : BoxHyp ψ z Δ a t M₂ M₃) :
    HasFDerivAt (boxV ψ z a) (frozenV' (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ) Δ :=
  hasFDerivAt_frozenV _ _ _ Δ

theorem BoxHyp.hδ (h : BoxHyp ψ z Δ a t M₂ M₃) :
    ‖boxU ψ z a t Δ - boxV ψ z a Δ‖ ≤ t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3) :=
  box_model_le h.ha h.ht h.hat h.hψ0 h.hψ1 h.hM₂ h.hψ h.hM₃

theorem BoxHyp.hδ' (h : BoxHyp ψ z Δ a t M₂ M₃) :
    ‖boxU' ψ z a t Δ - frozenV' (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ‖ ≤
      t * (4 * M₂ * ‖Δ‖ + M₃ / a * ‖Δ‖ ^ 2) :=
  norm_boxU'_sub_le h.ha h.ht h.hat h.hψ1 h.hM₂ h.hψ h.hM₃

theorem boxV_cylS (ψ : E3 × E3 → E3) (z : E3) (a : ℝ) (Δ : E3) :
    cylS (boxV ψ z a Δ) = √(Δ 1 ^ 2 + Δ 2 ^ 2) := frozen_cylS _ _ _ Δ

/-- **The four launch coordinates on the box maps.** -/
theorem box_coord_cmps (h : BoxHyp ψ z Δ a t M₂ M₃) (hΔ : 0 < √(Δ 1 ^ 2 + Δ 2 ^ 2))
    (hsmall : t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3) ≤ √(Δ 1 ^ 2 + Δ 2 ^ 2) / 2) :
    let U := boxU ψ z a t
    let V := boxV ψ z a
    let U' := boxU' ψ z a t Δ
    let V' := frozenV' (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ
    let δ := t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3)
    let δ' := t * (4 * M₂ * ‖Δ‖ + M₃ / a * ‖Δ‖ ^ 2)
    let L := 1 + 2 * (|ownA₁ a ψ z| + 2 * |ownB a ψ z| + |ownA₂ a ψ z|) * ‖Δ‖
    let s := √(Δ 1 ^ 2 + Δ 2 ^ 2)
    Cmp (fun y => cylL (U y)) (fun y => cylL (V y)) ((lD (U Δ)).comp U') ((lD (V Δ)).comp V') Δ
        (2 * (1 + |cylL (V Δ)|) * δ / s)
        (32 * (1 + |cylL (V Δ)|) * δ / s ^ 2 * (L + δ') + (1 + |cylL (V Δ)|) / s * δ')
        |cylL (V Δ)| ((1 + |cylL (V Δ)|) / s * L) ∧
    Cmp (fun y => cylS (U y)) (fun y => cylS (V y)) ((sD (U Δ)).comp U') ((sD (V Δ)).comp V') Δ
        δ (8 * δ / s * (L + δ') + δ') s L ∧
    ∀ i : Fin 3, i ≠ 0 →
      Cmp (fun y => U y i / cylS (U y)) (fun y => V y i / cylS (V y)) ((dirD (U Δ) i).comp U')
        ((dirD (V Δ) i).comp V') Δ (4 * δ / s)
        (48 * δ / s ^ 2 * (L + δ') + 2 / s * δ') 1 (2 / s * L) := by
  intro U V U' V' δ δ' L s
  have hv : 0 < cylS (V Δ) := by simpa [V, boxV_cylS] using hΔ
  have hsV : cylS (V Δ) = s := boxV_cylS ψ z a Δ
  have hδs : δ ≤ cylS (V Δ) / 2 := by rw [hsV]; exact hsmall
  have hL : ‖V'‖ ≤ L := norm_frozenV'_le _ _ _ Δ
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · have := cmp_cylL h.hU h.hV hv h.hδ hδs hL h.hδ'
    rwa [hsV] at this
  · have := cmp_cylS h.hU h.hV hv h.hδ hδs hL h.hδ'
    rwa [hsV] at this
  · have := cmp_dir h.hU h.hV hv h.hδ hδs hL h.hδ' i hi
    rwa [hsV] at this

/-- The true direction is a unit direction too (`cylS(U Δ) ≥ s/2 > 0`). -/
theorem abs_boxU_dir_le (h : BoxHyp ψ z Δ a t M₂ M₃) (hΔ : 0 < √(Δ 1 ^ 2 + Δ 2 ^ 2))
    (hsmall : t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3) ≤ √(Δ 1 ^ 2 + Δ 2 ^ 2) / 2)
    (i : Fin 3) (hi : i ≠ 0) :
    |boxU ψ z a t Δ i / cylS (boxU ψ z a t Δ)| ≤ 1 := by
  have h1 := (abs_cylS_sub_le (boxU ψ z a t Δ) (boxV ψ z a Δ)).trans h.hδ
  rw [boxV_cylS] at h1
  have hpos : 0 < cylS (boxU ψ z a t Δ) := by
    have := (abs_le.1 h1).1
    linarith
  exact abs_dir_le hpos i hi

/-- **The bend at both launch ends**, from the direction pairs (own coefficients at `z`). -/
theorem box_bend_cmp (h : BoxHyp ψ z Δ a t M₂ M₃) (hΔ : 0 < √(Δ 1 ^ 2 + Δ 2 ^ 2))
    (hsmall : t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3) ≤ √(Δ 1 ^ 2 + Δ 2 ^ 2) / 2) :
    let U := boxU ψ z a t
    let V := boxV ψ z a
    let U' := boxU' ψ z a t Δ
    let V' := frozenV' (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ
    let δ := t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3)
    let δ' := t * (4 * M₂ * ‖Δ‖ + M₃ / a * ‖Δ‖ ^ 2)
    let L := 1 + 2 * (|ownA₁ a ψ z| + 2 * |ownB a ψ z| + |ownA₂ a ψ z|) * ‖Δ‖
    let s := √(Δ 1 ^ 2 + Δ 2 ^ 2)
    let A₁ := ownA₁ a ψ z
    let A₂ := ownA₂ a ψ z
    let B := ownB a ψ z
    let K' := |A₁| + |B| + |A₂|
    let η := 4 * δ / s
    let η' := 48 * δ / s ^ 2 * (L + δ') + 2 / s * δ'
    let Ld := 2 / s * L
    Cmp (fun y => bendForm A₁ A₂ B (U y 1 / cylS (U y)) (U y 2 / cylS (U y)))
      (fun y => bendForm A₁ A₂ B (V y 1 / cylS (V y)) (V y 2 / cylS (V y)))
      (bendD A₁ A₂ B (U Δ 1 / cylS (U Δ)) (U Δ 2 / cylS (U Δ)) ((dirD (U Δ) 1).comp U')
        ((dirD (U Δ) 2).comp U'))
      (bendD A₁ A₂ B (V Δ 1 / cylS (V Δ)) (V Δ 2 / cylS (V Δ)) ((dirD (V Δ) 1).comp V')
        ((dirD (V Δ) 2).comp V')) Δ
      (4 * K' * η) (4 * K' * (η * (Ld + η') + η')) (2 * K') (4 * K' * Ld) := by
  intro U V U' V' δ δ' L s A₁ A₂ B K' η η' Ld
  obtain ⟨-, -, hdir⟩ := box_coord_cmps h hΔ hsmall
  exact cmp_bend A₁ A₂ B (hdir 1 (by decide)) (hdir 2 (by decide))
    (abs_boxU_dir_le h hΔ hsmall 1 (by decide)) (abs_boxU_dir_le h hΔ hsmall 2 (by decide))

end MathlibExt.Analysis.Scattering.LaunchBoxFeed3D
