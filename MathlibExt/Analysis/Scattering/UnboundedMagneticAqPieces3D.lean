/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ1A3D

/-!
# Unbounded magnetic stability: the pieces of Haberman's Lemma aq

Haberman, arXiv 1512.01580, Lemma aq (`magnetic-paper.tex` l.688-822). The pairing
`qPair g₀ g b v = ⟨q, b v̄⟩`, `q = g₀ + Σⱼ ∂ⱼ gⱼ`, is split into seven pieces: high modulation `HM`,
the low-low pieces `I`-`V` and the high-high residual `HH`. All sums are finite (Haberman's
`P₁ = P_{≤1}`, `Q₁ = Q_{≤1}`): a frequency ladder `k ≤ K` for `q`, a modulation ladder `j ≤ J` for
`v` (bottom shell `habTail τ F J`), and smooth frequency cuts of `b` at `μ_j`, `B`, `λ_k`, `N = 2^K`.
Interface: `ms4/uniform/AQ_PIECES_INTERFACE.md` (shared with the averaged thread, which bounds
`II`, `IV`, `V`).
-/

@[expose] public noncomputable section

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate ContDiff

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ1A3D
open Real Filter Topology LineDeriv

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### The objects -/

/-- The Fourier cut of `v` to a set `S` of frequencies: `𝓕⁻ (1_S v̂)`. -/
def vCut (S : Set R3) (v : 𝓢(R3, ℂ)) : R3 → ℂ := 𝓕⁻ (S.indicator ⇑(𝓕 v : 𝓢(R3, ℂ)))

/-- The cut of `∂ⱼ v` (the derivative is taken before the cut, on the Fourier side). -/
def vCutD (S : Set R3) (v : 𝓢(R3, ℂ)) (j : Fin 3) : R3 → ℂ := vCut S (∂_{habE j} v)

/-- The trilinear pairing `∫ f β w̄`. -/
def tri (f β w : R3 → ℂ) : ℂ := ∫ x, f x * β x * conj (w x)

/-- One piece of `⟨q, b v̄⟩`: `q = g₀ + Σ ∂ⱼ gⱼ` against `β · conj (vCut S v)`, with `dβ` standing
for `∇β`: `∫ g₀ β w̄ − Σⱼ ∫ gⱼ (dβⱼ w̄ + β ∂ⱼw̄)`. -/
def aqP (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) (β : R3 → ℂ) (dβ : Fin 3 → R3 → ℂ) (S : Set R3)
    (v : 𝓢(R3, ℂ)) : ℂ :=
  tri g0 β (vCut S v) - ∑ j, (tri (g j) (dβ j) (vCut S v) + tri (g j) β (vCutD S v j))

/-- The frequency ladder: `k = 0` is `P_{≤1}`, `k ≥ 1` the dyadic piece at `2^k`. -/
def qLad (k : ℕ) (f : R3 → ℂ) : R3 → ℂ := if k = 0 then lpLow 1 f else lpPiece ((2 : ℝ) ^ k) f

/-- The modulation ladder: shells `habLev τ j` for `j < J`, the bottom `Q_{≤ habLev τ J}` at `J`. -/
def modSet (τ : ℝ) (F : HabFrame) (J j : ℕ) : Set R3 :=
  if j < J then habShell τ F (habLev τ j) else habTail τ F J

/-- Haberman's cut `A(λ, τ) = λ^{2-2ε} τ^{-1+2ε}` (H:l.751). -/
def cutA (ε lam τ : ℝ) : ℝ := lam ^ (2 - 2 * ε) * τ ^ (-1 + 2 * ε)

/-- Haberman's cut `B(μ, λ, τ) = min (λ, μ^{1/2} τ^{1/2-2ε} λ^{2ε})` (H:l.773). -/
def cutB (ε mu lam τ : ℝ) : ℝ := min lam (mu ^ (1 / 2 : ℝ) * τ ^ (1 / 2 - 2 * ε) * lam ^ (2 * ε))

/-- Haberman's amplitude size `‖b‖∞ + τ⁻¹‖∇b‖∞ + τ⁻²‖∇²b‖∞ + ‖∇b‖₂` (H:l.689-691). -/
def ampNorm (τ : ℝ) (b : R3 → ℂ) : ℝ≥0∞ :=
  eLpNorm b ⊤ volume + ENNReal.ofReal τ⁻¹ * eLpNorm (fderiv ℝ b) ⊤ volume +
    ENNReal.ofReal (τ ^ 2)⁻¹ * eLpNorm (iteratedFDeriv ℝ 2 b) ⊤ volume +
    eLpNorm (fderiv ℝ b) 2 volume

/-- The `b`-cut between two scales, with its derivative cut. -/
def bBand (c1 c2 : ℝ) (b : R3 → ℂ) : R3 → ℂ := lpLow c2 b - lpLow c1 b

/-- Whether the pair `(k, j)` goes to piece `I` (`μ_j ≥ A(λ_k, τ)`). -/
def isI (ε τ : ℝ) (k j : ℕ) : Prop := cutA ε ((2 : ℝ) ^ k) τ ≤ habLev τ j

instance (ε τ : ℝ) (k j : ℕ) : Decidable (isI ε τ k j) := Classical.dec _

/-- The `(k, j)` term with `b`-cut `β` (and derivative cut `dβ`). -/
def aqKJ (τ : ℝ) (F : HabFrame) (J : ℕ) (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) (β : R3 → ℂ)
    (dβ : Fin 3 → R3 → ℂ) (v : 𝓢(R3, ℂ)) (k j : ℕ) : ℂ :=
  aqP (qLad k g0) (fun i => qLad k (g i)) β dβ (modSet τ F J j) v


/-! ### Integrability of the pieces -/

/-- The inverse Fourier transform of an integrable function is bounded. -/
theorem memLp_top_fourierInv {G : R3 → ℂ} (hG : Integrable G) : MemLp (𝓕⁻ G) ⊤ volume := by
  refine memLp_top_of_bound
    (HabermanAveragedBourgain3D.continuous_fourierInv_of_integrable hG).aestronglyMeasurable
    (∫ ξ, ‖G ξ‖) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.fourierInv_eq_fourier_neg]
  exact Real.norm_fourier_le_integral_norm G (-x)

theorem memLp_top_vCut {S : Set R3} (hS : MeasurableSet S) (v : 𝓢(R3, ℂ)) :
    MemLp (vCut S v) ⊤ volume :=
  memLp_top_fourierInv ((𝓕 v : 𝓢(R3, ℂ)).integrable.indicator hS)

theorem memLp_top_lpLow {c : ℝ} (hc : 0 < c) {b : R3 → ℂ} (hb : Integrable b) :
    MemLp (lpLow c b) ⊤ volume :=
  memLp_top_fourierInv (integrable_piece hc lpBump hb)

theorem memLp_top_bBand {c1 c2 : ℝ} (h1 : 0 < c1) (h2 : 0 < c2) {b : R3 → ℂ}
    (hb : Integrable b) : MemLp (bBand c1 c2 b) ⊤ volume :=
  (memLp_top_lpLow h2 hb).sub (memLp_top_lpLow h1 hb)

theorem integrable_qLad (k : ℕ) {f : R3 → ℂ} (hf : Integrable f) : Integrable (qLad k f) := by
  unfold qLad
  split_ifs
  · exact integrable_mcut one_pos lpBump hf
  · exact integrable_mcut (by positivity) dBump hf

theorem integrable_tri {f β w : R3 → ℂ} (hf : Integrable f) (hβ : MemLp β ⊤ volume)
    (hw : MemLp w ⊤ volume) : Integrable (fun x => f x * β x * conj (w x)) := by
  have hwc : MemLp (fun x => conj (w x)) ⊤ volume :=
    memLp_iff.2 (by
      rw [eLpNorm_conj]; exact hw.eLpNorm_lt_top)
  have h1 : MemLp (β * f) 1 volume := hβ.mul (memLp_one_iff_integrable.2 hf)
  have h2 : MemLp ((fun x => conj (w x)) * (β * f)) 1 volume := hwc.mul h1
  refine (memLp_one_iff_integrable.1 h2).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.mul_apply]; ring

/-! ### Multilinearity -/

theorem tri_sum_left {ι : Type*} (s : Finset ι) {f : ι → R3 → ℂ} {β w : R3 → ℂ}
    (hf : ∀ k, Integrable (f k)) (hβ : MemLp β ⊤ volume) (hw : MemLp w ⊤ volume) :
    tri (∑ k ∈ s, f k) β w = ∑ k ∈ s, tri (f k) β w := by
  unfold tri
  rw [← integral_finsetSum s fun k _ => integrable_tri (hf k) hβ hw]
  congr 1; funext x
  rw [Finset.sum_apply, Finset.sum_mul, Finset.sum_mul]

theorem tri_sum_right {ι : Type*} (s : Finset ι) {f β : R3 → ℂ} {w : ι → R3 → ℂ}
    (hf : Integrable f) (hβ : MemLp β ⊤ volume) (hw : ∀ k, MemLp (w k) ⊤ volume) :
    tri f β (∑ k ∈ s, w k) = ∑ k ∈ s, tri f β (w k) := by
  unfold tri
  rw [← integral_finsetSum s fun k _ => integrable_tri hf hβ (hw k)]
  congr 1; funext x
  rw [Finset.sum_apply, map_sum, Finset.mul_sum]

theorem tri_add_mid {f β1 β2 w : R3 → ℂ} (hf : Integrable f) (h1 : MemLp β1 ⊤ volume)
    (h2 : MemLp β2 ⊤ volume) (hw : MemLp w ⊤ volume) :
    tri f (β1 + β2) w = tri f β1 w + tri f β2 w := by
  unfold tri
  rw [← integral_add (integrable_tri hf h1 hw) (integrable_tri hf h2 hw)]
  congr 1; funext x; simp only [Pi.add_apply]; ring

/-! ### Sums of cuts -/

theorem fourierInv_finsetSum {ι : Type*} (s : Finset ι) {G : ι → R3 → ℂ}
    (hG : ∀ j, Integrable (G j)) : 𝓕⁻ (∑ j ∈ s, G j) = ∑ j ∈ s, 𝓕⁻ (G j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext x; simp [Real.fourierInv_eq_fourier_neg, Real.fourier_eq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      fourierInv_add_of_integrable (hG a) (integrable_finsetSum' s fun j _ => hG j), ih]

theorem vCut_univ (v : 𝓢(R3, ℂ)) : vCut univ v = ⇑v := by
  rw [vCut, indicator_univ, ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]

theorem vCut_univ_split (τ : ℝ) (F : HabFrame) (v : 𝓢(R3, ℂ)) :
    vCut univ v = vCut (habLow τ F) v + vCut (habLow τ F)ᶜ v := by
  have hS := measurableSet_habLow τ F
  rw [vCut, vCut, vCut, ← fourierInv_add_of_integrable
    ((𝓕 v : 𝓢(R3, ℂ)).integrable.indicator hS) ((𝓕 v : 𝓢(R3, ℂ)).integrable.indicator hS.compl),
    indicator_self_add_compl, indicator_univ]

theorem measurableSet_modSet (τ : ℝ) (F : HabFrame) (J j : ℕ) :
    MeasurableSet (modSet τ F J j) := by
  unfold modSet; split_ifs
  · exact measurableSet_habShell τ F _
  · exact measurableSet_habTail τ F J

theorem vCut_low_eq_sum (τ : ℝ) (F : HabFrame) (J : ℕ) (v : 𝓢(R3, ℂ)) :
    vCut (habLow τ F) v = ∑ j ∈ Finset.range (J + 1), vCut (modSet τ F J j) v := by
  set H : 𝓢(R3, ℂ) := 𝓕 v
  have hind : (habLow τ F).indicator ⇑H =
      ∑ j ∈ Finset.range (J + 1), (modSet τ F J j).indicator ⇑H := by
    rw [indicator_habLow_eq τ F H J, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp [modSet, Finset.mem_range.1 hj]
    · simp [modSet]
  rw [vCut, hind, fourierInv_finsetSum _ fun j =>
    H.integrable.indicator (measurableSet_modSet τ F J j)]
  rfl

theorem qLad_sum (K : ℕ) {f : R3 → ℂ} (hf : Integrable f) :
    ∑ k ∈ Finset.range (K + 1), qLad k f = lpLow ((2 : ℝ) ^ K) f := by
  rw [lpLow_eq_pieces f hf K, Finset.sum_range_succ', add_comm]
  simp [qLad, lowH_eq, pieceH_eq]

/-! ### The pairing as a multilinear form -/

/-- `aqP` with the cut of `v` and of `∇v` given as functions. -/
def aqW (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) (β : R3 → ℂ) (dβ : Fin 3 → R3 → ℂ) (w : R3 → ℂ)
    (dw : Fin 3 → R3 → ℂ) : ℂ :=
  tri g0 β w - ∑ j, (tri (g j) (dβ j) w + tri (g j) β (dw j))

theorem aqP_eq (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) (β : R3 → ℂ) (dβ : Fin 3 → R3 → ℂ)
    (S : Set R3) (v : 𝓢(R3, ℂ)) : aqP g0 g β dβ S v = aqW g0 g β dβ (vCut S v) (vCutD S v) := rfl

theorem tri_add_right {f β w1 w2 : R3 → ℂ} (hf : Integrable f) (hβ : MemLp β ⊤ volume)
    (h1 : MemLp w1 ⊤ volume) (h2 : MemLp w2 ⊤ volume) :
    tri f β (w1 + w2) = tri f β w1 + tri f β w2 := by
  unfold tri
  rw [← integral_add (integrable_tri hf hβ h1) (integrable_tri hf hβ h2)]
  congr 1; funext x; simp only [Pi.add_apply, map_add]; ring

theorem aqW_sum_q {ι : Type*} (s : Finset ι) {f0 : ι → R3 → ℂ} {f : ι → Fin 3 → R3 → ℂ}
    {β : R3 → ℂ} {dβ : Fin 3 → R3 → ℂ} {w : R3 → ℂ} {dw : Fin 3 → R3 → ℂ}
    (hf0 : ∀ k, Integrable (f0 k)) (hf : ∀ k i, Integrable (f k i)) (hβ : MemLp β ⊤ volume)
    (hdβ : ∀ i, MemLp (dβ i) ⊤ volume) (hw : MemLp w ⊤ volume) (hdw : ∀ i, MemLp (dw i) ⊤ volume) :
    aqW (∑ k ∈ s, f0 k) (fun i => ∑ k ∈ s, f k i) β dβ w dw =
      ∑ k ∈ s, aqW (f0 k) (f k) β dβ w dw := by
  simp only [aqW]
  rw [tri_sum_left s hf0 hβ hw, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tri_sum_left s (fun k => hf k i) (hdβ i) hw, tri_sum_left s (fun k => hf k i) hβ (hdw i),
    Finset.sum_add_distrib]

theorem aqW_sum_w {ι : Type*} (s : Finset ι) {f0 : R3 → ℂ} {f : Fin 3 → R3 → ℂ}
    {β : R3 → ℂ} {dβ : Fin 3 → R3 → ℂ} {w : ι → R3 → ℂ} {dw : ι → Fin 3 → R3 → ℂ}
    (hf0 : Integrable f0) (hf : ∀ i, Integrable (f i)) (hβ : MemLp β ⊤ volume)
    (hdβ : ∀ i, MemLp (dβ i) ⊤ volume) (hw : ∀ k, MemLp (w k) ⊤ volume)
    (hdw : ∀ k i, MemLp (dw k i) ⊤ volume) :
    aqW f0 f β dβ (∑ k ∈ s, w k) (fun i => ∑ k ∈ s, dw k i) =
      ∑ k ∈ s, aqW f0 f β dβ (w k) (dw k) := by
  simp only [aqW]
  rw [tri_sum_right s hf0 hβ hw, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tri_sum_right s (hf i) (hdβ i) hw, tri_sum_right s (hf i) hβ (fun k => hdw k i),
    Finset.sum_add_distrib]

theorem aqW_add_w {f0 : R3 → ℂ} {f : Fin 3 → R3 → ℂ} {β : R3 → ℂ} {dβ : Fin 3 → R3 → ℂ}
    {w1 w2 : R3 → ℂ} {dw1 dw2 : Fin 3 → R3 → ℂ} (hf0 : Integrable f0)
    (hf : ∀ i, Integrable (f i)) (hβ : MemLp β ⊤ volume) (hdβ : ∀ i, MemLp (dβ i) ⊤ volume)
    (h1 : MemLp w1 ⊤ volume) (h2 : MemLp w2 ⊤ volume) (hd1 : ∀ i, MemLp (dw1 i) ⊤ volume)
    (hd2 : ∀ i, MemLp (dw2 i) ⊤ volume) :
    aqW f0 f β dβ (w1 + w2) (fun i => dw1 i + dw2 i) =
      aqW f0 f β dβ w1 dw1 + aqW f0 f β dβ w2 dw2 := by
  simp only [aqW]
  rw [tri_add_right hf0 hβ h1 h2]
  have : ∀ i, tri (f i) (dβ i) (w1 + w2) + tri (f i) β (dw1 i + dw2 i) =
      (tri (f i) (dβ i) w1 + tri (f i) β (dw1 i)) + (tri (f i) (dβ i) w2 + tri (f i) β (dw2 i)) :=
    fun i => by rw [tri_add_right (hf i) (hdβ i) h1 h2, tri_add_right (hf i) hβ (hd1 i) (hd2 i)]; ring
  simp only [this, Finset.sum_add_distrib]; ring

theorem aqW_add_mid {f0 : R3 → ℂ} {f : Fin 3 → R3 → ℂ} {β1 β2 : R3 → ℂ}
    {dβ1 dβ2 : Fin 3 → R3 → ℂ} {w : R3 → ℂ} {dw : Fin 3 → R3 → ℂ} (hf0 : Integrable f0)
    (hf : ∀ i, Integrable (f i)) (h1 : MemLp β1 ⊤ volume) (h2 : MemLp β2 ⊤ volume)
    (hd1 : ∀ i, MemLp (dβ1 i) ⊤ volume) (hd2 : ∀ i, MemLp (dβ2 i) ⊤ volume)
    (hw : MemLp w ⊤ volume) (hdw : ∀ i, MemLp (dw i) ⊤ volume) :
    aqW f0 f (β1 + β2) (fun i => dβ1 i + dβ2 i) w dw =
      aqW f0 f β1 dβ1 w dw + aqW f0 f β2 dβ2 w dw := by
  simp only [aqW]
  rw [tri_add_mid hf0 h1 h2 hw]
  have : ∀ i, tri (f i) (dβ1 i + dβ2 i) w + tri (f i) (β1 + β2) (dw i) =
      (tri (f i) (dβ1 i) w + tri (f i) β1 (dw i)) + (tri (f i) (dβ2 i) w + tri (f i) β2 (dw i)) :=
    fun i => by rw [tri_add_mid (hf i) (hd1 i) (hd2 i) hw, tri_add_mid (hf i) h1 h2 (hdw i)]; ring
  simp only [this, Finset.sum_add_distrib]; ring

variable (τ : ℝ) (F : HabFrame) (K J : ℕ) (ε : ℝ) (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ)
  (b : R3 → ℂ) (db : Fin 3 → R3 → ℂ) (v : 𝓢(R3, ℂ))

/-- **HM**: the high-modulation piece, `⟨q, b · conj (Q_h v)⟩`. -/
def aqHM : ℂ := aqP g0 g b db (habLow τ F)ᶜ v

/-- **I**: `μ ≥ A(λ, τ)`, amplitude `b_{≤N}`. -/
def aqI : ℂ := ∑ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (J + 1),
  if isI ε τ k j then aqKJ τ F J g0 g (lpLow ((2 : ℝ) ^ K) b)
    (fun i => lpLow ((2 : ℝ) ^ K) (db i)) v k j else 0

/-- **II**: `μ < A`, amplitude `b_{≤μ}`. -/
def aqII : ℂ := ∑ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (J + 1),
  if isI ε τ k j then 0 else
    aqKJ τ F J g0 g (lpLow (habLev τ j) b) (fun i => lpLow (habLev τ j) (db i)) v k j

/-- **IV**: `μ < A`, amplitude `b_{(μ, B)}`. -/
def aqIV : ℂ := ∑ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (J + 1),
  if isI ε τ k j then 0 else
    aqKJ τ F J g0 g (bBand (habLev τ j) (cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ) b)
      (fun i => bBand (habLev τ j) (cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ) (db i)) v k j

/-- **V**: `μ < A`, amplitude `b_{[B, λ)}`. -/
def aqV : ℂ := ∑ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (J + 1),
  if isI ε τ k j then 0 else
    aqKJ τ F J g0 g (bBand (cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ) ((2 : ℝ) ^ k) b)
      (fun i => bBand (cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ) ((2 : ℝ) ^ k) (db i)) v k j

/-- **III**: `μ < A`, amplitude `b_{[λ, N]}`. -/
def aqIII : ℂ := ∑ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (J + 1),
  if isI ε τ k j then 0 else
    aqKJ τ F J g0 g (bBand ((2 : ℝ) ^ k) ((2 : ℝ) ^ K) b)
      (fun i => bBand ((2 : ℝ) ^ k) ((2 : ℝ) ^ K) (db i)) v k j

/-- **HH**: the residual of the low-modulation part after the low-low part `q_{≤N}`, `b_{≤N}`. -/
def aqHH : ℂ := aqP g0 g b db (habLow τ F) v -
  aqP (lpLow ((2 : ℝ) ^ K) g0) (fun i => lpLow ((2 : ℝ) ^ K) (g i)) (lpLow ((2 : ℝ) ^ K) b)
    (fun i => lpLow ((2 : ℝ) ^ K) (db i)) (habLow τ F) v

/-! ### Moving the derivative off the cut of `v` (Fourier side) -/

/-- Parseval in the form `∫ φ conj(𝓕⁻ H) = ∫ 𝓕φ conj H` (Fubini; `φ`, `H` integrable). -/
theorem integral_mul_conj_fourierInv {φ H : R3 → ℂ} (hφ : Integrable φ) (hH : Integrable H) :
    ∫ x, φ x * conj (𝓕⁻ H x) = ∫ ξ, 𝓕 φ ξ * conj (H ξ) := by
  set G : R3 → R3 → ℂ := fun x ξ => phase (-inner ℝ ξ x) * (φ x * conj (H ξ))
  have hG : Integrable (Function.uncurry G) (volume.prod volume) := by
    have h0 : Integrable (fun q : R3 × R3 => φ q.1 * conj (H q.2)) (volume.prod volume) :=
      hφ.mul_prod (Complex.conjCLE.toContinuousLinearMap.integrable_comp hH)
    refine h0.bdd_mul (c := 1) ?_ ?_
    · exact (continuous_phase.comp (by fun_prop :
        Continuous fun q : R3 × R3 => -inner ℝ q.2 q.1)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun q => (norm_phase _).le
  have h1 : ∀ x, φ x * conj (𝓕⁻ H x) = ∫ ξ, G x ξ := by
    intro x
    rw [fourierInv_eq_phase, ← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [G, map_mul, conj_phase]
    ring
  have h2 : ∀ ξ, ∫ x, G x ξ = 𝓕 φ ξ * conj (H ξ) := by
    intro ξ
    rw [fourier_eq_phase, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [G, real_inner_comm x ξ]; ring
  calc ∫ x, φ x * conj (𝓕⁻ H x) = ∫ x, ∫ ξ, G x ξ :=
        integral_congr_ae (Filter.Eventually.of_forall h1)
    _ = ∫ ξ, ∫ x, G x ξ := integral_integral_swap hG
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall h2)

/-- **IBP against a cut of `v`**: if `𝓕 D = 2πi⟨·, eᵢ⟩ 𝓕 φ` then
`∫ φ conj(vCut S (∂ᵢ v)) = −∫ D conj(vCut S v)`. -/
theorem integral_mul_conj_vCutD (i : Fin 3) {φ D : R3 → ℂ} (hφ : Integrable φ)
    (hD : Integrable D)
    (hDF : ∀ ξ, 𝓕 D ξ = (2 * π * Complex.I) * (inner ℝ ξ (habE i) : ℝ) * 𝓕 φ ξ)
    {S : Set R3} (hS : MeasurableSet S) (v : 𝓢(R3, ℂ)) :
    ∫ x, φ x * conj (vCut S (∂_{habE i} v) x) = -∫ x, D x * conj (vCut S v x) := by
  rw [vCut, vCut, integral_mul_conj_fourierInv hφ
      ((𝓕 (∂_{habE i} v) : 𝓢(R3, ℂ)).integrable.indicator hS),
    integral_mul_conj_fourierInv hD ((𝓕 v : 𝓢(R3, ℂ)).integrable.indicator hS), ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  by_cases h : ξ ∈ S
  · simp only [indicator_of_mem h, fourier_lineDeriv_apply, hDF, map_mul, Complex.conj_ofReal]
    rw [Complex.conj_I, map_ofNat]
    ring
  · simp [indicator_of_notMem h]

/-- **`aqW_ibp`** (shared with the averaged thread): when `dβ = ∇β` in the Fourier sense for each
`fᵢ β`, `aqW f₀ f β dβ (vCut S v) (vCutD S v) = ∫ (f₀ + Σᵢ ∂ᵢfᵢ) β w̄`, `w = vCut S v`. Here `df i`
stands for `∂ᵢ fᵢ`, and `hDF` is the Fourier form of the product rule for `fᵢ β`. -/
theorem aqW_ibp {f0 : R3 → ℂ} {f df : Fin 3 → R3 → ℂ} {β : R3 → ℂ} {dβ : Fin 3 → R3 → ℂ}
    (hf : ∀ i, Integrable (f i)) (hdf : ∀ i, Integrable (df i))
    (hβ : MemLp β ⊤ volume) (hdβ : ∀ i, MemLp (dβ i) ⊤ volume)
    (hDF : ∀ i ξ, 𝓕 (fun x => df i x * β x + f i x * dβ i x) ξ =
      (2 * π * Complex.I) * (inner ℝ ξ (habE i) : ℝ) * 𝓕 (fun x => f i x * β x) ξ)
    {S : Set R3} (hS : MeasurableSet S) (v : 𝓢(R3, ℂ)) :
    aqW f0 f β dβ (vCut S v) (vCutD S v) =
      tri f0 β (vCut S v) + ∑ i, tri (df i) β (vCut S v) := by
  have hw := memLp_top_vCut hS v
  have hint : ∀ {a : R3 → ℂ} {c : R3 → ℂ}, Integrable a → MemLp c ⊤ volume →
      Integrable (fun x => a x * c x) := fun {a c} ha hc => by
    have := (hc.mul (memLp_one_iff_integrable.2 ha) : MemLp (c * a) 1 volume)
    exact (memLp_one_iff_integrable.1 this).congr
      (Filter.Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  have key : ∀ i, tri (f i) β (vCutD S v i) =
      -(tri (df i) β (vCut S v) + tri (f i) (dβ i) (vCut S v)) := by
    intro i
    have h := integral_mul_conj_vCutD i (hint (hf i) hβ)
      ((hint (hdf i) hβ).add (hint (hf i) (hdβ i))) (hDF i) hS v
    unfold tri vCutD
    rw [h, ← integral_add (integrable_tri (hdf i) hβ hw) (integrable_tri (hf i) (hdβ i) hw)]
    congr 2; funext x; simp only [Pi.add_apply]; ring
  simp only [aqW, key]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-! ### Band-limited factors: derivatives and the Fourier product rule -/


theorem hasFDerivAt_fourierInv {G : R3 → ℂ} (hG : Integrable G)
    (hvG : Integrable (fun ξ => ‖ξ‖ * ‖G ξ‖)) (x : R3) :
    ∃ L : R3 →L[ℝ] ℂ, HasFDerivAt (𝓕⁻ G) L x ∧
      ∀ e, L e = 𝓕⁻ (fun ξ => (2 * π * Complex.I) * (inner ℝ ξ e : ℝ) * G ξ) x := by
  set G' : R3 → ℂ := fun ξ => G (-ξ)
  have hG' : Integrable G' := hG.comp_neg
  have hvG' : Integrable (fun ξ => ‖ξ‖ * ‖G' ξ‖) := by
    have := hvG.comp_neg; simpa [G', norm_neg] using this
  have hfun : 𝓕⁻ G = 𝓕 G' := Real.fourierInv_eq_fourier_comp_neg G
  rw [hfun]
  refine ⟨_, hasFDerivAt_fourier hG' hvG' x, fun e => ?_⟩
  have hint : Integrable (fun ξ : R3 => 𝐞 (-inner ℝ ξ x) •
      VectorFourier.fourierSMulRight (innerSL ℝ) G' ξ) := by
    refine (hvG'.const_mul (2 * π * ‖(innerSL ℝ : R3 →L[ℝ] R3 →L[ℝ] ℝ)‖)).mono' ?_ ?_
    · exact ((Real.continuous_fourierChar.comp (by fun_prop :
        Continuous fun ξ : R3 => -inner ℝ ξ x)).aestronglyMeasurable).smul
        hG'.aestronglyMeasurable.fourierSMulRight
    · refine Filter.Eventually.of_forall fun ξ => ?_
      rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
      exact (VectorFourier.norm_fourierSMulRight_le _ _ _).trans (le_of_eq (by ring))
  rw [Real.fourier_eq, ContinuousLinearMap.integral_apply hint,
    Real.fourierInv_eq_fourier_comp_neg, Real.fourier_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp [G', Circle.smul_def, inner_neg_left]
  rw [show ((innerSL ℝ) ξ) e = inner ℝ ξ e from rfl]
  ring

/-- `‖L‖ ≤ Σⱼ ‖L eⱼ‖` on `ℝ³`. -/
theorem opNorm_le_sum_basis (L : R3 →L[ℝ] ℂ) :
    ‖L‖ ≤ ∑ j, ‖L (EuclideanSpace.single j (1 : ℝ))‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun j _ => norm_nonneg _) fun e => ?_
  have he : e = ∑ j, e j • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  calc ‖L e‖ = ‖∑ j, e j • L (EuclideanSpace.single j (1 : ℝ))‖ := by
        conv_lhs => rw [he]
        simp [map_sum, map_smul]
    _ ≤ ∑ j, ‖e j • L (EuclideanSpace.single j (1 : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖e‖ * ‖L (EuclideanSpace.single j (1 : ℝ))‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul]
        gcongr
        exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le e j :)
    _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The multiplier `2πi⟨ξ, e⟩` applied to `G`. -/
def dMul (e : R3) (G : R3 → ℂ) : R3 → ℂ := fun ξ => (2 * π * Complex.I) * (inner ℝ ξ e : ℝ) * G ξ

theorem integrable_dMul (e : R3) {G : R3 → ℂ} (hvG : Integrable (fun ξ => ‖ξ‖ * ‖G ξ‖))
    (hGm : AEStronglyMeasurable G volume) : Integrable (dMul e G) := by
  refine (hvG.const_mul (2 * π * ‖e‖)).mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
  · exact (aestronglyMeasurable_const.mul (Complex.continuous_ofReal.comp
      (by fun_prop : Continuous fun ξ : R3 => inner ℝ ξ e)).aestronglyMeasurable).mul hGm
  · simp only [dMul, norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_ofNat,
      Complex.norm_of_nonneg pi_pos.le, mul_one]
    have := abs_real_inner_le_norm ξ e
    rw [Real.norm_eq_abs]
    calc 2 * π * |inner ℝ ξ e| * ‖G ξ‖ ≤ 2 * π * (‖ξ‖ * ‖e‖) * ‖G ξ‖ := by gcongr
      _ = _ := by ring

/-- **Fourier product rule** for band-limited factors `f₁ = 𝓕⁻G₁ ∈ L¹`, `f₂ = 𝓕⁻G₂`: with
`∂ᵉfₖ = 𝓕⁻(dMul e Gₖ)`, `𝓕(∂ᵉf₁ f₂ + f₁ ∂ᵉf₂) = 2πi⟨·, e⟩ 𝓕(f₁ f₂)`. -/
theorem fourier_deriv_mul {G1 G2 : R3 → ℂ} (h1 : Integrable G1)
    (hv1 : Integrable (fun ξ => ‖ξ‖ * ‖G1 ξ‖)) (h2 : Integrable G2)
    (hv2 : Integrable (fun ξ => ‖ξ‖ * ‖G2 ξ‖)) (hf1 : Integrable (𝓕⁻ G1))
    (hd1 : ∀ e, Integrable (𝓕⁻ (dMul e G1))) (e ξ : R3) :
    𝓕 (fun x => 𝓕⁻ (dMul e G1) x * 𝓕⁻ G2 x + 𝓕⁻ G1 x * 𝓕⁻ (dMul e G2) x) ξ =
      (2 * π * Complex.I) * (inner ℝ ξ e : ℝ) * 𝓕 (fun x => 𝓕⁻ G1 x * 𝓕⁻ G2 x) ξ := by
  choose L1 hL1 hL1e using hasFDerivAt_fourierInv h1 hv1
  choose L2 hL2 hL2e using hasFDerivAt_fourierInv h2 hv2
  have hL1e' : ∀ x e, L1 x e = 𝓕⁻ (dMul e G1) x := hL1e
  have hL2e' : ∀ x e, L2 x e = 𝓕⁻ (dMul e G2) x := hL2e
  set f1 := 𝓕⁻ G1
  set f2 := 𝓕⁻ G2
  set φ : R3 → ℂ := fun x => f1 x * f2 x
  have hφd : ∀ x, HasFDerivAt φ (f1 x • L2 x + f2 x • L1 x) x := fun x => (hL1 x).mul (hL2 x)
  have hfd : fderiv ℝ φ = fun x => f1 x • L2 x + f2 x • L1 x := funext fun x => (hφd x).fderiv
  have hdiff : Differentiable ℝ φ := fun x => (hφd x).differentiableAt
  -- bounds
  have hf2b : ∀ x, ‖f2 x‖ ≤ ∫ ξ, ‖G2 ξ‖ := fun x => by
    show ‖𝓕⁻ G2 x‖ ≤ _
    rw [Real.fourierInv_eq_fourier_neg]; exact Real.norm_fourier_le_integral_norm _ _
  have hL2b : ∀ x, ‖L2 x‖ ≤ ∑ j, ∫ ξ, ‖dMul (EuclideanSpace.single j (1 : ℝ)) G2 ξ‖ := fun x =>
    (opNorm_le_sum_basis _).trans (Finset.sum_le_sum fun j _ => by
      rw [hL2e x, Real.fourierInv_eq_fourier_neg]; exact Real.norm_fourier_le_integral_norm _ _)
  have hφ : Integrable φ := by
    refine hf1.mul_bdd (c := ∫ ξ, ‖G2 ξ‖) ?_ (Filter.Eventually.of_forall hf2b)
    exact (HabermanAveragedBourgain3D.continuous_fourierInv_of_integrable h2).aestronglyMeasurable
  have hφ' : Integrable (fderiv ℝ φ) := by
    set c2 := ∑ j, ∫ ξ, ‖dMul (EuclideanSpace.single j (1 : ℝ)) G2 ξ‖
    set c1 := ∫ ξ, ‖G2 ξ‖
    have hsum : Integrable (fun x => c2 * ‖f1 x‖ +
        c1 * ∑ j, ‖𝓕⁻ (dMul (EuclideanSpace.single j (1 : ℝ)) G1) x‖) :=
      (hf1.norm.const_mul c2).add ((integrable_finsetSum _ fun j _ => (hd1 _).norm).const_mul c1)
    refine hsum.mono' (measurable_fderiv ℝ φ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [hfd]
    calc ‖f1 x • L2 x + f2 x • L1 x‖ ≤ ‖f1 x‖ * ‖L2 x‖ + ‖f2 x‖ * ‖L1 x‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_smul, norm_smul]
      _ ≤ ‖f1 x‖ * c2 + c1 * ∑ j, ‖𝓕⁻ (dMul (EuclideanSpace.single j (1 : ℝ)) G1) x‖ := by
          gcongr
          · exact hL2b x
          · exact hf2b x
          · refine (opNorm_le_sum_basis _).trans (le_of_eq ?_)
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hL1e x]; rfl
      _ = _ := by ring
  have hF := congrArg (fun T => T ξ e) (fourier_fderiv hφ hdiff hφ')
  simp only [VectorFourier.fourierSMulRight_apply] at hF
  have hint : Integrable (fun x : R3 => 𝐞 (-inner ℝ x ξ) • fderiv ℝ φ x) :=
    (hφ'.norm).mono' (((Real.continuous_fourierChar.comp (by fun_prop :
        Continuous fun x : R3 => -inner ℝ x ξ)).aestronglyMeasurable).smul
        (measurable_fderiv ℝ φ).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul])
  rw [Real.fourier_eq, ContinuousLinearMap.integral_apply hint] at hF
  have hlhs : 𝓕 (fun x => 𝓕⁻ (dMul e G1) x * 𝓕⁻ G2 x + 𝓕⁻ G1 x * 𝓕⁻ (dMul e G2) x) ξ =
      ∫ x, (𝐞 (-inner ℝ x ξ) • fderiv ℝ φ x) e := by
    rw [Real.fourier_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    rw [hfd]
    simp only [Circle.smul_def, f1, f2]
    simp
    rw [hL1e', hL2e']
    ring
  rw [hlhs, hF]
  rw [show ((-innerSL ℝ) ξ) e = -inner ℝ ξ e from rfl]
  simp only [smul_eq_mul, φ, f1, f2, Complex.real_smul]
  push_cast
  ring

/-- The Schwartz multiplier `2πi⟨η, e⟩ m(η)`. -/
def mDer (e : R3) (m : 𝓢(R3, ℂ)) : 𝓢(R3, ℂ) := 𝓕 (∂_{e} (𝓕⁻ m))

theorem mDer_apply (e : R3) (m : 𝓢(R3, ℂ)) (η : R3) :
    mDer e m η = (2 * π * Complex.I) * (inner ℝ η e : ℝ) * m η := by
  rw [mDer, fourier_lineDeriv_apply, FourierTransform.fourier_fourierInv_eq]

theorem moment_piece {c : ℝ} (hc : 0 < c) (m : 𝓢(R3, ℂ)) {h : R3 → ℂ} (hh : Integrable h) :
    Integrable (fun ξ => ‖ξ‖ * ‖m (c⁻¹ • ξ) * 𝓕 h ξ‖) := by
  have hm : Integrable (fun ξ : R3 => ‖c⁻¹ • ξ‖ ^ 1 * ‖m (c⁻¹ • ξ)‖) :=
    (m.integrable_pow_mul volume 1).comp_smul (inv_ne_zero hc.ne')
  refine ((hm.const_mul (c * ∫ v, ‖h v‖))).mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
  · exact (continuous_norm.aestronglyMeasurable).mul
      (integrable_piece hc m hh).aestronglyMeasurable.norm
  · rw [Real.norm_of_nonneg (by positivity), pow_one, norm_smul,
      Real.norm_of_nonneg (inv_pos.2 hc).le, norm_mul]
    have hF := Real.norm_fourier_le_integral_norm h ξ
    have : ‖ξ‖ = c * (c⁻¹ * ‖ξ‖) := by field_simp
    rw [this]
    have h0 : 0 ≤ c⁻¹ * ‖ξ‖ * ‖m (c⁻¹ • ξ)‖ := by positivity
    calc c * (c⁻¹ * ‖ξ‖) * (‖m (c⁻¹ • ξ)‖ * ‖𝓕 h ξ‖)
        = c * (c⁻¹ * ‖ξ‖ * ‖m (c⁻¹ • ξ)‖) * ‖𝓕 h ξ‖ := by ring
      _ ≤ c * (c⁻¹ * ‖ξ‖ * ‖m (c⁻¹ • ξ)‖) * ∫ v, ‖h v‖ := by gcongr
      _ = _ := by field_simp

theorem dMul_piece (e : R3) {c : ℝ} (hc : 0 < c) (m : 𝓢(R3, ℂ)) (h : R3 → ℂ) :
    dMul e (fun ξ => m (c⁻¹ • ξ) * 𝓕 h ξ) =
      fun ξ => (c : ℂ) * (mDer e m (c⁻¹ • ξ) * 𝓕 h ξ) := by
  funext ξ
  rw [dMul, mDer_apply, real_inner_smul_left]
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  push_cast
  field_simp

theorem fourierInv_const_mul (a : ℂ) (G : R3 → ℂ) :
    𝓕⁻ (fun ξ => a * G ξ) = fun x => a * 𝓕⁻ G x := by
  funext x
  rw [Real.fourierInv_eq, Real.fourierInv_eq, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [Circle.smul_def, smul_eq_mul]; ring

theorem integrable_fourierInv_dMul_piece (e : R3) {c : ℝ} (hc : 0 < c) (m : 𝓢(R3, ℂ))
    {h : R3 → ℂ} (hh : Integrable h) :
    Integrable (𝓕⁻ (dMul e (fun ξ => m (c⁻¹ • ξ) * 𝓕 h ξ))) := by
  rw [dMul_piece e hc m h, fourierInv_const_mul]
  exact (integrable_mcut hc (mDer e m) hh).const_mul _

/-- The derivative `∂ᵢ (mcut m c f) = 𝓕⁻(2πiξᵢ m(ξ/c) f̂)` of a band-limited piece. -/
def mcutD (m : 𝓢(R3, ℂ)) (c : ℝ) (f : R3 → ℂ) (i : Fin 3) : R3 → ℂ :=
  𝓕⁻ (dMul (habE i) (fun ξ => m (c⁻¹ • ξ) * 𝓕 f ξ))

theorem memLp_top_mcut {c : ℝ} (hc : 0 < c) (m : 𝓢(R3, ℂ)) {h : R3 → ℂ} (hh : Integrable h) :
    MemLp (mcut m c h) ⊤ volume :=
  memLp_top_fourierInv (integrable_piece hc m hh)

/-- **`aqW_ibp_mcut`**: `aqW_ibp` for ladder pieces `fᵢ = mcut m_q c_q gᵢ` against an amplitude cut
`β = mcut m c h` whose derivative cut is `mcut m c (dhᵢ)`, `𝓕(dhᵢ) = 2πiξᵢ ĥ` (`dh = ∇h`). -/
theorem aqW_ibp_mcut {cq c : ℝ} (hcq : 0 < cq) (hc : 0 < c) (mq m : 𝓢(R3, ℂ)) (f0 : R3 → ℂ)
    {g : Fin 3 → R3 → ℂ} (hg : ∀ i, Integrable (g i)) {h : R3 → ℂ} (hh : Integrable h)
    {dh : Fin 3 → R3 → ℂ} (hdh : ∀ i, Integrable (dh i))
    (hdhF : ∀ i ξ, 𝓕 (dh i) ξ = dMul (habE i) (𝓕 h) ξ) {S : Set R3} (hS : MeasurableSet S)
    (v : 𝓢(R3, ℂ)) :
    aqW f0 (fun i => mcut mq cq (g i)) (mcut m c h) (fun i => mcut m c (dh i)) (vCut S v)
      (vCutD S v) =
      tri f0 (mcut m c h) (vCut S v) + ∑ i, tri (mcutD mq cq (g i) i) (mcut m c h) (vCut S v) := by
  have hβd : ∀ i, mcut m c (dh i) = 𝓕⁻ (dMul (habE i) (fun ξ => m (c⁻¹ • ξ) * 𝓕 h ξ)) := by
    intro i; rw [mcut]; congr 1; funext ξ; rw [hdhF]; simp only [dMul]; ring
  refine aqW_ibp (fun i => integrable_mcut hcq mq (hg i))
    (fun i => integrable_fourierInv_dMul_piece _ hcq mq (hg i)) (memLp_top_mcut hc m hh)
    (fun i => memLp_top_mcut hc m (hdh i)) (fun i ξ => ?_) hS v
  rw [hβd i]
  exact fourier_deriv_mul (integrable_piece hcq mq (hg i)) (moment_piece hcq mq (hg i))
    (integrable_piece hc m hh) (moment_piece hc m hh) (integrable_mcut hcq mq (hg i))
    (fun e => integrable_fourierInv_dMul_piece e hcq mq (hg i)) (habE i) ξ

/-- `𝓕(∂_e b) = 2πi⟨ξ, e⟩ b̂` for `b ∈ L¹` differentiable with `∇b ∈ L¹`. -/
theorem fourier_fderiv_apply {b : R3 → ℂ} (hb : Integrable b) (hbd : Differentiable ℝ b)
    (hb' : Integrable (fderiv ℝ b)) (e ξ : R3) :
    𝓕 (fun x => fderiv ℝ b x e) ξ = dMul e (𝓕 b) ξ := by
  have hF := congrArg (fun T => T ξ e) (fourier_fderiv hb hbd hb')
  simp only [VectorFourier.fourierSMulRight_apply] at hF
  have hint : Integrable (fun x : R3 => 𝐞 (-inner ℝ x ξ) • fderiv ℝ b x) :=
    (hb'.norm).mono' (((Real.continuous_fourierChar.comp (by fun_prop :
        Continuous fun x : R3 => -inner ℝ x ξ)).aestronglyMeasurable).smul
        hb'.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by
        rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul])
  rw [Real.fourier_eq, ContinuousLinearMap.integral_apply hint] at hF
  rw [Real.fourier_eq]
  have : ∫ x, 𝐞 (-inner ℝ x ξ) • fderiv ℝ b x e = ∫ x, (𝐞 (-inner ℝ x ξ) • fderiv ℝ b x) e :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [Circle.smul_def])
  rw [this, hF, show ((-innerSL ℝ) ξ) e = -inner ℝ ξ e from rfl, dMul, Real.fourier_eq]
  simp only [smul_eq_mul, Complex.real_smul]
  push_cast
  ring

/-! ### The decomposition -/

open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D in
/-- Product rule for MS0's `pd` on `b · conj v`, `b` differentiable. -/
theorem pd_bmul_conj (j : Fin 3) {b : R3 → ℂ} (hb : Differentiable ℝ b) (v : 𝓢(R3, ℂ))
    (x : R3) :
    pd j (fun y => b y * conj (v y)) x =
      pd j b x * conj (v x) + b x * conj ((∂_{habE j} v) x) := by
  have hv : DifferentiableAt ℝ (fun y => conj (v y)) x :=
    (Complex.conjCLE.toContinuousLinearMap.differentiableAt).comp x v.differentiableAt
  have hcv : fderiv ℝ (fun y => conj (v y)) x =
      Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ v x) :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x
      v.differentiableAt.hasFDerivAt).fderiv
  simp only [pd]
  rw [fderiv_fun_mul (hb x) hv, hcv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  simp only [habE]
  simp
  ring

open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D in
/-- **`qPair_eq_pieces`**: `⟨q, b v̄⟩ = HM + I + II + III + IV + V + HH` (Haberman's Lemma aq split,
H:l.715-748), for any ladders `K`, `J` and any `ε`. `db` is `∇b` (`pd i b = db i`). -/
theorem qPair_eq_pieces {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (K J : ℕ) (ε : ℝ)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} {b : R3 → ℂ} {db : Fin 3 → R3 → ℂ}
    (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) (hb : Integrable b)
    (hbt : MemLp b ⊤ volume) (hdb : ∀ i, Integrable (db i)) (hdbt : ∀ i, MemLp (db i) ⊤ volume)
    (hbd : Differentiable ℝ b) (hpd : ∀ i x, pd i b x = db i x) (v : 𝓢(R3, ℂ)) :
    qPair g0 g b v = aqHM τ F g0 g b db v + aqI τ F K J ε g0 g b db v +
      aqII τ F K J ε g0 g b db v + aqIII τ F K J ε g0 g b db v + aqIV τ F K J ε g0 g b db v +
      aqV τ F K J ε g0 g b db v + aqHH τ F K g0 g b db v := by
  set N : ℝ := (2 : ℝ) ^ K
  have hN : 0 < N := by positivity
  have hS : ∀ S : Set R3, MeasurableSet S → ∀ u : 𝓢(R3, ℂ), MemLp (vCut S u) ⊤ volume :=
    fun S h u => memLp_top_vCut h u
  have hSD : ∀ S : Set R3, MeasurableSet S → ∀ (u : 𝓢(R3, ℂ)) (i : Fin 3),
      MemLp (vCutD S u i) ⊤ volume := fun S h u i => memLp_top_vCut h _
  have hL := measurableSet_habLow τ F
  -- step A: qPair as the pairing over all frequencies
  have hA : qPair g0 g b v = aqP g0 g b db univ v := by
    rw [aqP_eq, aqW]
    simp only [vCutD, vCut_univ]
    unfold qPair tri
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_add (integrable_tri (hg i) (hdbt i) (v.memLp ⊤))
      (integrable_tri (hg i) hbt ((∂_{habE i} v).memLp ⊤))]
    congr 1; funext x
    rw [pd_bmul_conj i hbd v x, hpd]; ring
  -- step B: low and high modulation
  have hB : aqP g0 g b db univ v = aqP g0 g b db (habLow τ F) v + aqHM τ F g0 g b db v := by
    rw [aqHM, aqP_eq, aqP_eq, aqP_eq]
    have hdw : vCutD univ v = fun i => vCutD (habLow τ F) v i + vCutD (habLow τ F)ᶜ v i := by
      funext i; simp only [vCutD]; rw [vCut_univ_split τ F]
    rw [vCut_univ_split τ F v, hdw]
    exact aqW_add_w hg0 hg hbt hdbt (hS _ hL v) (hS _ hL.compl v) (fun i => hSD _ hL v i)
      (fun i => hSD _ hL.compl v i)
  -- step D: the low-low part as a double sum
  have hlb : MemLp (lpLow N b) ⊤ volume := memLp_top_lpLow hN hb
  have hldb : ∀ i, MemLp (lpLow N (db i)) ⊤ volume := fun i => memLp_top_lpLow hN (hdb i)
  have hD : aqP (lpLow N g0) (fun i => lpLow N (g i)) (lpLow N b) (fun i => lpLow N (db i))
      (habLow τ F) v = ∑ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (J + 1),
        aqKJ τ F J g0 g (lpLow N b) (fun i => lpLow N (db i)) v k j := by
    rw [aqP_eq, ← qLad_sum K hg0]
    rw [show (fun i => lpLow N (g i)) = fun i => ∑ k ∈ Finset.range (K + 1), qLad k (g i) from
      funext fun i => (qLad_sum K (hg i)).symm]
    rw [aqW_sum_q _ (fun k => integrable_qLad k hg0) (fun k i => integrable_qLad k (hg i)) hlb
      hldb (hS _ hL v) (hSD _ hL v)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdw : vCutD (habLow τ F) v =
        fun i => ∑ j ∈ Finset.range (J + 1), vCutD (modSet τ F J j) v i := by
      funext i; simp only [vCutD]; rw [vCut_low_eq_sum τ F J]
    rw [vCut_low_eq_sum τ F J v, hdw, aqW_sum_w _ (integrable_qLad k hg0)
      (fun i => integrable_qLad k (hg i)) hlb hldb
      (fun j => hS _ (measurableSet_modSet τ F J j) v)
      (fun j i => hSD _ (measurableSet_modSet τ F J j) v i)]
    rfl
  -- step E: the amplitude split inside one (k, j) term
  have hE : ∀ k j, aqKJ τ F J g0 g (lpLow N b) (fun i => lpLow N (db i)) v k j =
      (if isI ε τ k j then aqKJ τ F J g0 g (lpLow N b) (fun i => lpLow N (db i)) v k j else 0) +
      (if isI ε τ k j then 0 else
        aqKJ τ F J g0 g (lpLow (habLev τ j) b) (fun i => lpLow (habLev τ j) (db i)) v k j) +
      (if isI ε τ k j then 0 else
        aqKJ τ F J g0 g (bBand ((2 : ℝ) ^ k) N b) (fun i => bBand ((2 : ℝ) ^ k) N (db i)) v k j) +
      (if isI ε τ k j then 0 else
        aqKJ τ F J g0 g (bBand (habLev τ j) (cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ) b)
          (fun i => bBand (habLev τ j) (cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ) (db i)) v k j) +
      (if isI ε τ k j then 0 else
        aqKJ τ F J g0 g (bBand (cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ) ((2 : ℝ) ^ k) b)
          (fun i => bBand (cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ) ((2 : ℝ) ^ k) (db i)) v k j) := by
    intro k j
    split_ifs with hc
    · ring
    set mu := habLev τ j
    set lam : ℝ := (2 : ℝ) ^ k
    set B := cutB ε mu lam τ
    have hmu : 0 < mu := habLev_pos hτ j
    have hlam : 0 < lam := by positivity
    have hB : 0 < B := lt_min hlam (by positivity)
    have hsplit : ∀ h : R3 → ℂ, lpLow N h =
        lpLow mu h + bBand mu B h + bBand B lam h + bBand lam N h := fun h => by
      funext x; simp only [bBand, Pi.add_apply, Pi.sub_apply]; ring
    have hM := measurableSet_modSet τ F J j
    have hq0 := integrable_qLad k hg0
    have hq := fun i => integrable_qLad k (hg i)
    simp only [aqKJ, aqP_eq]
    rw [hsplit b, show (fun i => lpLow N (db i)) = fun i =>
      lpLow mu (db i) + bBand mu B (db i) + bBand B lam (db i) + bBand lam N (db i) from
      funext fun i => hsplit (db i)]
    have h1 := memLp_top_lpLow hmu hb
    have h2 := memLp_top_bBand hmu hB hb
    have h3 := memLp_top_bBand hB hlam hb
    have h4 := memLp_top_bBand hlam hN hb
    have d1 := fun i => memLp_top_lpLow hmu (hdb i)
    have d2 := fun i => memLp_top_bBand hmu hB (hdb i)
    have d3 := fun i => memLp_top_bBand hB hlam (hdb i)
    have d4 := fun i => memLp_top_bBand hlam hN (hdb i)
    have hw := hS _ hM v
    have hdw := hSD _ hM v
    rw [aqW_add_mid hq0 hq ((h1.add h2).add h3) h4 (fun i => ((d1 i).add (d2 i)).add (d3 i)) d4 hw hdw,
      aqW_add_mid hq0 hq (h1.add h2) h3 (fun i => (d1 i).add (d2 i)) d3 hw hdw,
      aqW_add_mid hq0 hq h1 h2 d1 d2 hw hdw]
    ring
  -- step F: collect
  rw [hA, hB]
  have hC : aqP g0 g b db (habLow τ F) v = aqHH τ F K g0 g b db v +
      aqP (lpLow N g0) (fun i => lpLow N (g i)) (lpLow N b) (fun i => lpLow N (db i))
        (habLow τ F) v := by
    rw [aqHH]; ring
  rw [hC, hD]
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => hE k j]
  simp only [Finset.sum_add_distrib, aqI, aqII, aqIII, aqIV, aqV]
  ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D
