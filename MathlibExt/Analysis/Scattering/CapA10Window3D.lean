/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CapFieldBdry3D

/-!
# A10 per cap (ruling (iv), k2b5/win3/RULING_EXIT_FRAME.md)

For a cap `c` and a family `fam` on its chart, the launch `p = (w, λ, θ)` is read through `Ψ`:
`capΦ c fam (p, t) = Ψ (γ_p t)`, and the chord window `ϑ_w` (`ShellChordWindowBand3D.shellWindow`)
is taken against the spheres `‖z‖² = R² + xw/4, R² + xw/2` of NullG's radius `R`.

* `capBFw`: the windowed cap transform (the cap's `B_F` with `ϑ_w` under the integral).
* `CapWindowAt`: the named window inputs at a launch (exits: owner "Prove exit slopes for tensor
  rigidity"; start inside, radial convexity), plus the push-forward geodesic and the lens input
  (L) of k2b5/win3/A10_CAP_GAP.md, all NAMED, none derived here.
* `capBFw_capRead_eq_zero`: `NullG R G g` kills the windowed cap transform of
  `e^{-F/x} · capRead c g` at every launch with the inputs.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped InnerProductSpace
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 Sym6 symPair)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (Ψ frame Form3D)
open MathlibExt.Analysis.Scattering.CapFieldBdry3D (capRead frameRead symBil)

namespace MathlibExt.Analysis.Scattering.CapA10Window3D

variable {K : LocalInjectivity3D.ChartClass}

/-- The cap curves read in the ordinary picture: `Φ((w, λ, θ), t) = Ψ(γ_{w,λ,θ}(t))`. -/
def capΦ (c : LocalInjectivity3D.ChartAt K) (fam : ScatTensorDefs3D.CurveFamily c.ch)
    (q : (E3 × ℝ × ℝ) × ℝ) : E3 :=
  Ψ c.O c.rr c.d c.η (fam.γ q.1.1 q.1.2.1 q.1.2.2 q.2)

/-- The pushed velocity `DΨ(Σ velᵢ Vᵢ)` of a cap curve. -/
def capVel (c : LocalInjectivity3D.ChartAt K) (fam : ScatTensorDefs3D.CurveFamily c.ch)
    (w : E3) (lam θ t : ℝ) : E3 :=
  fderiv ℝ (Ψ c.O c.rr c.d c.η) (fam.γ w lam θ t)
    (∑ i, fam.vel w lam θ t i • frame c.rr c.d c.η (fam.γ w lam θ t) i)

/-- **The windowed cap transform**: the cap's `B_F` with the chord window `ϑ_w` of the launch
(levels against NullG's radius `R`, thickness `xw`). -/
def capBFw (R xw : ℝ) (c : LocalInjectivity3D.ChartAt K) (fam : ScatTensorDefs3D.CurveFamily c.ch)
    (F : ℝ) (u : E3 → Sym6) (w : E3) (lam θ : ℝ) : ℂ :=
  ∫ t : ℝ, (ShellChordWindowBand3D.shellWindow (capΦ c fam) R xw (w, lam, θ) t : ℂ) *
    (c.ch.region.indicator (fun _ => (1 : ℂ)) (fam.γ w lam θ t) *
      ((Real.exp (F / c.ch.x (fam.γ w lam θ t) - F / c.ch.x w) : ℝ) : ℂ) *
      ⟪symPair (fam.vel w lam θ t), u (fam.γ w lam θ t)⟫_ℂ)

/-- **The named inputs at a cap launch** (none derived here):
* `hexf`, `hexb`: exits of `Ψ ∘ γ` through `R² + xw/2` (owner "Prove exit slopes for tensor
  rigidity", on the cut support, `η ≤ η_exit`);
* `h0`: the start inside `R² + xw/4`;
* `rad`: `‖Ψ ∘ γ‖²` is `C²` with `(‖Ψ ∘ γ‖²)″ ≥ 0` beyond `R`;
* `geo`: `Ψ ∘ γ` is a `G`-geodesic with velocity `capVel` (the cap metric is the pull-back);
* `lens`: (L) of A10_CAP_GAP.md: wherever `Ψ ∘ γ` meets `supp g` inside the ball `R`, the curve is
  in the cap `M ∩ region`. -/
structure CapWindowAt (R xw : ℝ) (G : Form3D) (g : E3 → Sym6) (c : LocalInjectivity3D.ChartAt K)
    (fam : ScatTensorDefs3D.CurveFamily c.ch) (w : E3) (lam θ : ℝ) : Prop where
  hexf : ∃ t, 0 ≤ t ∧ R ^ 2 + xw / 2 ≤ ‖capΦ c fam ((w, lam, θ), t)‖ ^ 2
  hexb : ∃ t, 0 ≤ t ∧ R ^ 2 + xw / 2 ≤ ‖capΦ c fam ((w, lam, θ), -t)‖ ^ 2
  h0 : ‖capΦ c fam ((w, lam, θ), 0)‖ ^ 2 < R ^ 2 + xw / 4
  rad : ∃ φ' φ'' : ℝ → ℝ,
    (∀ s, HasDerivAt (fun t => ‖capΦ c fam ((w, lam, θ), t)‖ ^ 2) (φ' s) s) ∧
    (∀ s, HasDerivAt φ' (φ'' s) s) ∧ ∀ s, R ^ 2 < ‖capΦ c fam ((w, lam, θ), s)‖ ^ 2 → 0 ≤ φ'' s
  geo : ∀ a b, ShellGlobalChart3D.IsGGeodesicOn G (fun t => capΦ c fam ((w, lam, θ), t))
    (capVel c fam w lam θ) a b
  lens : ∀ t, ‖capΦ c fam ((w, lam, θ), t)‖ < R → g (capΦ c fam ((w, lam, θ), t)) ≠ 0 →
    fam.γ w lam θ t ∈ c.M ∩ c.ch.region

/-- `⟪symPair b, s⟫ = s(b, b)` in the bilinear form of `s`. -/
theorem inner_symPair_eq_symBil (b : E3) (s : Sym6) :
    ⟪symPair b, s⟫_ℂ = symBil s b b := by
  rw [symPair, ScatTensorDefs3D.inner_toSym6 _ (fun i j => by rw [mul_comm]),
    CapFieldBdry3D.symBil_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.conj_ofReal, Complex.real_smul]

/-- **A10 per cap**: `NullG R G g` kills the windowed cap transform of `e^{-F/x} · capRead c g` at
every launch carrying the named inputs, provided the cap sits strictly inside the ball
(`rr < R`). -/
theorem capBFw_capRead_eq_zero {R xw : ℝ} {G : Form3D} {g : E3 → Sym6}
    (hg : ShellGlobalChart3D.NullG R G g) (c : LocalInjectivity3D.ChartAt K)
    (fam : ScatTensorDefs3D.CurveFamily c.ch) (hΦ : Continuous (capΦ c fam)) (hx : 0 < xw)
    (hrR : c.rr < R) (F : ℝ) {w : E3} {lam θ : ℝ} (hw : CapWindowAt R xw G g c fam w lam θ) :
    capBFw R xw c fam F (LocalInjectivity3D.conjDown c.ch F (capRead c g)) w lam θ = 0 := by
  obtain ⟨hexf, hexb, h0, ⟨φ', φ'', hd, hd', hconv⟩, hgeo, hlens⟩ := hw
  set p : E3 × ℝ × ℝ := (w, lam, θ)
  -- the cap integrand, as `e^{-F/x(w)} · 1_ball(Ψγ) ⟪symPair (DΨ vel), g(Ψγ)⟫`
  have hpt : ∀ t, c.ch.region.indicator (fun _ => (1 : ℂ)) (fam.γ w lam θ t) *
        ((Real.exp (F / c.ch.x (fam.γ w lam θ t) - F / c.ch.x w) : ℝ) : ℂ) *
        ⟪symPair (fam.vel w lam θ t),
          LocalInjectivity3D.conjDown c.ch F (capRead c g) (fam.γ w lam θ t)⟫_ℂ =
      ((Real.exp (-F / c.ch.x w) : ℝ) : ℂ) *
        ((Metric.ball (0 : E3) R).indicator (fun _ => (1 : ℂ)) (capΦ c fam (p, t)) *
          ⟪symPair (capVel c fam w lam θ t), g (capΦ c fam (p, t))⟫_ℂ) := by
    intro t
    have he : ((Real.exp (F / c.ch.x (fam.γ w lam θ t) - F / c.ch.x w) : ℝ) : ℂ) *
        ((Real.exp (-F / c.ch.x (fam.γ w lam θ t)) : ℝ) : ℂ) =
        ((Real.exp (-F / c.ch.x w) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    simp only [LocalInjectivity3D.conjDown, inner_smul_right]
    by_cases hin : fam.γ w lam θ t ∈ c.M ∩ c.ch.region
    · have hb : capΦ c fam (p, t) ∈ Metric.ball (0 : E3) R := by
        have : ‖capΦ c fam (p, t)‖ ≤ c.rr := hin.1
        simpa using this.trans_lt hrR
      rw [indicator_of_mem hin.2, indicator_of_mem hb, capRead, indicator_of_mem hin,
        CapFieldBdry3D.inner_symPair_frameRead, inner_symPair_eq_symBil]
      change _ = _ * (1 * symBil (g (Ψ c.O c.rr c.d c.η (fam.γ w lam θ t))) _ _)
      calc _ = (((Real.exp (F / c.ch.x (fam.γ w lam θ t) - F / c.ch.x w) : ℝ) : ℂ) *
            ((Real.exp (-F / c.ch.x (fam.γ w lam θ t)) : ℝ) : ℂ)) * symBil
              (g (Ψ c.O c.rr c.d c.η (fam.γ w lam θ t))) (capVel c fam w lam θ t)
              (capVel c fam w lam θ t) := by simp only [capVel]; ring
        _ = _ := by rw [he]; ring
    · rw [capRead, indicator_of_notMem hin, inner_zero_right, mul_zero, mul_zero]
      by_cases hb : capΦ c fam (p, t) ∈ Metric.ball (0 : E3) R
      · by_cases hg0 : g (capΦ c fam (p, t)) = 0
        · rw [hg0, inner_zero_right, mul_zero, mul_zero]
        · exact absurd (hlens t (by simpa using hb) hg0) hin
      · rw [indicator_of_notMem hb, zero_mul, mul_zero]
  have hcut : ∀ t, R < ‖capΦ c fam (p, t)‖ →
      c.ch.region.indicator (fun _ => (1 : ℂ)) (fam.γ w lam θ t) *
        ((Real.exp (F / c.ch.x (fam.γ w lam θ t) - F / c.ch.x w) : ℝ) : ℂ) *
        ⟪symPair (fam.vel w lam θ t),
          LocalInjectivity3D.conjDown c.ch F (capRead c g) (fam.γ w lam θ t)⟫_ℂ = 0 := by
    intro t ht
    rw [hpt t]
    have : capΦ c fam (p, t) ∉ Metric.ball (0 : E3) R := by
      simp only [Metric.mem_ball, dist_zero_right, not_lt]; exact ht.le
    rw [indicator_of_notMem this, zero_mul, mul_zero]
  rw [capBFw, ShellChordWindowBand3D.shellWindow_chord (Φ := capΦ c fam) (p := p) hΦ hx
    hd hd' hconv hexf hexb h0 hcut]
  have hb0 : ShellChordWindowBand3D.bwdR (capΦ c fam) (p, 0) < R ^ 2 + xw / 2 := by
    simp only [ShellChordWindowBand3D.bwdR, neg_zero]; linarith
  have hf0 : ShellChordWindowBand3D.fwdR (capΦ c fam) (p, 0) < R ^ 2 + xw / 2 := by
    simp only [ShellChordWindowBand3D.fwdR]; linarith
  have ha := ShellChordWindowBand3D.hitTime_eq (f := ShellChordWindowBand3D.bwdR (capΦ c fam))
    (c := R ^ 2 + xw / 2) (p := p) (ShellChordWindowBand3D.continuous_bwdR hΦ) hexb hb0
  have hb := ShellChordWindowBand3D.hitTime_eq (f := ShellChordWindowBand3D.fwdR (capΦ c fam))
    (c := R ^ 2 + xw / 2) (p := p) (ShellChordWindowBand3D.continuous_fwdR hΦ) hexf hf0
  have hout : ∀ z : E3, ‖z‖ ^ 2 = R ^ 2 + xw / 2 → R < ‖z‖ := by
    intro z hz
    by_contra hn
    push Not at hn
    rcases le_or_gt 0 R with hR | hR
    · have := pow_le_pow_left₀ (norm_nonneg z) hn 2; linarith
    · linarith [norm_nonneg z]
  obtain ⟨h1, h2, h3, h4⟩ := ShellChordWindowBand3D.shellEnds_order (Φ := capΦ c fam) (R := R)
    (p := p) hΦ hx hexf hexb h0
  have hea : (ShellChordWindowBand3D.shellEnds (capΦ c fam) R xw p).1 =
      -ShellChordWindowBand3D.hitTime (ShellChordWindowBand3D.bwdR (capΦ c fam)) (R ^ 2 + xw / 2)
        p := rfl
  have heb : (ShellChordWindowBand3D.shellEnds (capΦ c fam) R xw p).2.2.2 =
      ShellChordWindowBand3D.hitTime (ShellChordWindowBand3D.fwdR (capΦ c fam)) (R ^ 2 + xw / 2)
        p := rfl
  have hRa : R < ‖capΦ c fam (p, (ShellChordWindowBand3D.shellEnds (capΦ c fam) R xw p).1)‖ := by
    rw [hea]; exact hout _ ha
  have hRb : R < ‖capΦ c fam (p,
      (ShellChordWindowBand3D.shellEnds (capΦ c fam) R xw p).2.2.2)‖ := by
    rw [heb]; exact hout _ hb
  have hI := hg _ _ _ _ ⟨by linarith, hgeo _ _, hRa, hRb⟩
  simp only [hpt]
  rw [integral_const_mul]
  simp only [ShellGlobalChart3D.IgRay] at hI
  rw [hI, mul_zero]

end MathlibExt.Analysis.Scattering.CapA10Window3D
