/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.PartialDataNonlinearHelmholtzIncreasingStability3D

/-!
# 3D Time-Harmonic Westervelt Nonlinear Acoustics: Wavenumber-Increasing Stability & Partial Data

We formalize **uniform-in-wavenumber (`k`-increasing) `H⁻¹(Q_L)` stability**, **local partial-data
`Γ × Γ` increasing stability**, **exact `Γ × Γ` uniqueness**, and a **concrete 3D nonlinear
ultrasound witness** for the **non-polynomial rational time-harmonic Westervelt equation** on the
3D cube `Q_L = (-L/2, L/2]³`:
$$-(1 - a(x)\,u)\,\Delta u - k^2 u = 0 \quad \Longleftrightarrow \quad
  -\Delta u - k^2 u - \frac{k^2 a(x)\,u^2}{1 - a(x)\,u} = 0.$$

Unlike polynomial Kerr nonlinearities, Westervelt nonlinear acoustics has:
1. **A genuine rational quasilinear nonlinearity** `F_W(k, a, u) = -k² a u² / (1 - a u)` with a
   shock-formation denominator `1 - a u`, requiring strict shock-free control `1 - a u ≥ 1 / 2`
   and an exact algebraic PDE equivalence (`westervelt_pde_iff_rational_helmholtz`);
2. **A wavenumber-amplified nonlinearity `k² a u²`** whose quadratic coefficient scales with `k²`,
   so the polynomial-in-`k` Banach contraction radius scales as `O((1 + k)⁻⁴)` while dividing the
   2nd-order higher-order linearization identity by `2 ε² k²` **cancels `k²` identically** from the
   linearization residual and improves the data prefactor by `1 / k² ≤ (L / π)²`!

## Headline Results
1. `westervelt_pde_iff_rational_helmholtz`: exact pointwise PDE equivalence on `1 - a(x) u(x) ≠ 0`.
2. `weakWesterveltSolH1_unique_of_weak_pde`: realizable weak `H¹(Q_L) ∩ C(closedBox3 L)` Banach
   existence, strict shock-free non-degeneracy (`1 - a u ≥ 1 / 2`), and full weak `H¹` uniqueness.
3. `westervelt_increasing_stability_3D`: full-data uniform-in-`k` `H⁻¹(Q_L)` increasing stability
   `C₁ (1 + k)⁶ δ^{1/3} + C₂ / (3 k + log(1/δ) / (32 L))` with `C₁, C₂` independent of `k, δ`.
4. `partialData_westervelt_folded_increasing_stability_3D` &
   `partialData_westervelt_interior_increasing_stability_3D`: local partial-data `Γ × Γ` (single
   inaccessible face `Γ₀ = {x_0 = -L / 2}`) folded & unweighted interior `H⁻¹(Q_L)` uniform-in-`k`
   increasing stability `C₁ (1 + k)⁶ δ^{1/3} + C₂ / (k + log(1/δ) / (32 L))^{2/5}`.
5. `partialData_westervelt_uniqueness_3D`: exact `Γ × Γ` uniqueness `a = b` on `closedBox3 L` at
   any spectral-gap wavenumber `k ≥ π / L`.
6. `concrete_westervelt_ultrasound_witness_3D`: non-vacuous 3D nonlinear ultrasound witness
   (`a = slBump3D` vs `b = 0`) across `k_M = halfIntWavenumber 1 M` (`M ≥ 4`) proving PDE
   equivalence, face-vanishing shock-free weak `H¹` realization + uniqueness, and genuine `Γ × Γ`
   Westervelt weak `H¹` DtN separation.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real
open scoped BigOperators RealInnerProductSpace _root_.InnerProductSpace
open scoped ENNReal NNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D (VanishesBoxBdryR)
open MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D
open MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D
open MathlibExt.Analysis.Scattering.SemilinearCalderon3D
open MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D
open MathlibExt.Analysis.Scattering.NonlinearHelmholtzIncreasingStability3D
open MathlibExt.Analysis.Scattering.PartialDataNonlinearHelmholtzIncreasingStability3D

namespace MathlibExt.Analysis.Scattering.WesterveltHelmholtzIncreasingStability3D

/-! ### Section 1: Physical Westervelt Rational Nonlinearity, Exact PDE Equivalence, Realizable
Weak `H¹ ∩ C` Forward Problem, Full Weak `H¹` Uniqueness, and Weak DtN Map -/

/-- Exact rational Westervelt acoustic nonlinearity `F_W(k, a, u)(x) = -k² a(x) u(x)² / (1 - a u)`
for the time-harmonic Westervelt equation `-(1 - a(x) u) Δu - k² u = 0`. -/
def westerveltNonlin (k : ℝ) (a u : R3 → ℝ) (x : R3) : ℝ :=
  -(k ^ 2 * a x * (u x) ^ 2 / (1 - a x * u x))

/-- **Exact Pointwise PDE Equivalence for Time-Harmonic Westervelt Nonlinear Acoustics:**
Whenever `1 - a(x) u(x) ≠ 0` (in particular whenever `|a(x) u(x)| < 1`, i.e., below shock
formation), the quasilinear Westervelt PDE `-(1 - a(x) u) Δu - k² u = 0` is algebraically
equivalent to the rational nonlinear Helmholtz PDE `-helmOpR k u + westerveltNonlin k a u = 0`
(i.e. `-Δu - k² u - k² a(x) u² / (1 - a(x) u) = 0`). -/
theorem westervelt_pde_iff_rational_helmholtz {k : ℝ} {a u : R3 → ℝ} {x : R3}
    (hden : 1 - a x * u x ≠ 0) :
    -(1 - a x * u x) * laplacianR u x - k ^ 2 * u x = 0 ↔
      -helmOpR k u x + westerveltNonlin k a u x = 0 := by
  unfold helmOpR westerveltNonlin
  have hrew : -(laplacianR u x + k ^ 2 * u x) +
        -(k ^ 2 * a x * (u x) ^ 2 / (1 - a x * u x)) =
      (-(1 - a x * u x) * laplacianR u x - k ^ 2 * u x) / (1 - a x * u x) := by
    rw [eq_div_iff hden]
    have hmul : k ^ 2 * a x * (u x) ^ 2 / (1 - a x * u x) * (1 - a x * u x) =
        k ^ 2 * a x * (u x) ^ 2 := div_mul_cancel₀ _ hden
    linarith [show (-(laplacianR u x + k ^ 2 * u x) +
        -(k ^ 2 * a x * (u x) ^ 2 / (1 - a x * u x))) * (1 - a x * u x) =
      -(laplacianR u x + k ^ 2 * u x) * (1 - a x * u x) -
        (k ^ 2 * a x * (u x) ^ 2 / (1 - a x * u x) * (1 - a x * u x)) by ring]
  rw [hrew, div_eq_zero_iff]
  exact ⟨fun h => Or.inl h, fun h => h.resolve_right hden⟩

/-- Continuous box-clamped extension of a continuous acoustic nonlinearity coefficient `a` on
`closedBox3 L`: equals `a` IDENTICALLY on `closedBox3 L` and preserves `|a| ≤ M_a` globally on
`ℝ³` so the rational denominator `1 - a_ext u` never vanishes outside `Q_L`. -/
def westExtCoeff {L : ℝ} (hL : 0 < L) {a : R3 → ℝ} (ha : Continuous a) : R3 → ℝ :=
  extBox3 hL ⟨fun x : closedBox3 L => a x.1, ha.comp continuous_subtype_val⟩

lemma continuous_westExtCoeff {L : ℝ} (hL : 0 < L) {a : R3 → ℝ} (ha : Continuous a) :
    Continuous (westExtCoeff hL ha) :=
  continuous_extBox3 hL _

lemma westExtCoeff_eq_on {L : ℝ} (hL : 0 < L) {a : R3 → ℝ} (ha : Continuous a)
    {x : R3} (hx : x ∈ closedBox3 L) :
    westExtCoeff hL ha x = a x :=
  extBox3_eq_on hL _ hx

lemma abs_westExtCoeff_le {L M_a : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) {a : R3 → ℝ}
    (ha : Continuous a) (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a) (x : R3) :
    |westExtCoeff hL ha x| ≤ M_a := by
  have hnorm : ‖(⟨fun y : closedBox3 L => a y.1, ha.comp continuous_subtype_val⟩ :
      C(closedBox3 L, ℝ))‖ ≤ M_a := by
    rw [ContinuousMap.norm_le _ hMa]
    intro y; exact ha_b y.1 y.2
  exact (abs_extBox3_le_norm hL _ x).trans hnorm

/-- Globally continuous extension of `westerveltNonlin k a (extBox3 hL u)` that coincides
IDENTICALLY with `westerveltNonlin k a (extBox3 hL u)` at every point `x ∈ closedBox3 L`. -/
def westerveltNonlinExt {L : ℝ} (hL : 0 < L) (k : ℝ) {a : R3 → ℝ} (ha : Continuous a)
    (u : C(closedBox3 L, ℝ)) (x : R3) : ℝ :=
  westerveltNonlin k (westExtCoeff hL ha) (extBox3 hL u) x

lemma westerveltNonlinExt_eq_on {L : ℝ} (hL : 0 < L) (k : ℝ) {a : R3 → ℝ} (ha : Continuous a)
    (u : C(closedBox3 L, ℝ)) {x : R3} (hx : x ∈ closedBox3 L) :
    westerveltNonlinExt hL k ha u x = westerveltNonlin k a (extBox3 hL u) x := by
  unfold westerveltNonlinExt westerveltNonlin
  rw [westExtCoeff_eq_on hL ha hx]

lemma continuous_westerveltNonlinExt {L M_a k r : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (_hr : 0 ≤ r)
    (h2Mr : 2 * M_a * r ≤ 1 / 2) {a : R3 → ℝ} (ha : Continuous a)
    (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a) {u : C(closedBox3 L, ℝ)} (hu : ‖u‖ ≤ 2 * r) :
    Continuous (westerveltNonlinExt hL k ha u) := by
  unfold westerveltNonlinExt westerveltNonlin
  have hnum : Continuous (fun x : R3 => k ^ 2 * westExtCoeff hL ha x * (extBox3 hL u x) ^ 2) :=
    (continuous_const.mul (continuous_westExtCoeff hL ha)).mul ((continuous_extBox3 hL u).pow 2)
  have hden : Continuous (fun x : R3 => 1 - westExtCoeff hL ha x * extBox3 hL u x) :=
    continuous_const.sub ((continuous_westExtCoeff hL ha).mul (continuous_extBox3 hL u))
  have hne : ∀ x : R3, 1 - westExtCoeff hL ha x * extBox3 hL u x ≠ 0 := fun x => by
    have h1 : |westExtCoeff hL ha x * extBox3 hL u x| ≤ 1 / 2 := by
      rw [abs_mul]
      calc |westExtCoeff hL ha x| * |extBox3 hL u x|
          ≤ M_a * (2 * r) := mul_le_mul (abs_westExtCoeff_le hL hMa ha ha_b x)
            ((abs_extBox3_le_norm hL u x).trans hu) (abs_nonneg _) hMa
        _ = 2 * M_a * r := by ring
        _ ≤ 1 / 2 := h2Mr
    linarith [(abs_le.mp h1).2]
  exact (hnum.div hden hne).neg

/-- Pointwise bound `|westerveltNonlin k a u x| ≤ 2 k² M_a (2 r)²` on `|a| ≤ M_a`, `|u| ≤ 2 r`,
`2 M_a r ≤ 1 / 2`. -/
lemma abs_westerveltNonlin_le {k M_a r : ℝ} (hMa : 0 ≤ M_a) (_hr : 0 ≤ r)
    (h2Mr : 2 * M_a * r ≤ 1 / 2) {a u : R3 → ℝ} {x : R3}
    (ha : |a x| ≤ M_a) (hu : |u x| ≤ 2 * r) :
    |westerveltNonlin k a u x| ≤ 2 * k ^ 2 * M_a * (2 * r) ^ 2 := by
  unfold westerveltNonlin
  have hprod : |a x * u x| ≤ 1 / 2 := by
    rw [abs_mul]
    calc |a x| * |u x| ≤ M_a * (2 * r) := mul_le_mul ha hu (abs_nonneg _) hMa
      _ = 2 * M_a * r := by ring
      _ ≤ 1 / 2 := h2Mr
  have hden : 1 / 2 ≤ 1 - a x * u x := by linarith [(abs_le.mp hprod).2]
  have hden_pos : 0 < 1 - a x * u x := by linarith
  rw [abs_neg, abs_div, abs_of_pos hden_pos, abs_mul, abs_mul, abs_pow, abs_pow, sq_abs]
  rw [div_le_iff₀ hden_pos]
  have hnum : k ^ 2 * |a x| * |u x| ^ 2 ≤ k ^ 2 * M_a * (2 * r) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left ha (sq_nonneg k)
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hrhs := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ 2 * k ^ 2 * M_a * (2 * r) ^ 2)
  linarith

/-- Exact rational Lipschitz bound
`|westerveltNonlin k a u x - westerveltNonlin k a v x| ≤ 20 k² M_a r |u x - v x|`
on `|a| ≤ M_a`, `|u|, |v| ≤ 2 r`, `2 M_a r ≤ 1 / 2`. -/
lemma abs_westerveltNonlin_sub_le {k M_a r : ℝ} (hMa : 0 ≤ M_a) (hr : 0 ≤ r)
    (h2Mr : 2 * M_a * r ≤ 1 / 2) {a u v : R3 → ℝ} {x : R3}
    (ha : |a x| ≤ M_a) (hu : |u x| ≤ 2 * r) (hv : |v x| ≤ 2 * r) :
    |westerveltNonlin k a u x - westerveltNonlin k a v x| ≤
      20 * k ^ 2 * M_a * r * |u x - v x| := by
  unfold westerveltNonlin
  have hau : |a x * u x| ≤ 1 / 2 := by
    rw [abs_mul]
    calc |a x| * |u x| ≤ M_a * (2 * r) := mul_le_mul ha hu (abs_nonneg _) hMa
      _ = 2 * M_a * r := by ring
      _ ≤ 1 / 2 := h2Mr
  have hav : |a x * v x| ≤ 1 / 2 := by
    rw [abs_mul]
    calc |a x| * |v x| ≤ M_a * (2 * r) := mul_le_mul ha hv (abs_nonneg _) hMa
      _ = 2 * M_a * r := by ring
      _ ≤ 1 / 2 := h2Mr
  have hdu : 1 / 2 ≤ 1 - a x * u x := by linarith [(abs_le.mp hau).2]
  have hdv : 1 / 2 ≤ 1 - a x * v x := by linarith [(abs_le.mp hav).2]
  have hdu_pos : 0 < 1 - a x * u x := by linarith
  have hdv_pos : 0 < 1 - a x * v x := by linarith
  have hdiff : -(k ^ 2 * a x * (u x) ^ 2 / (1 - a x * u x)) -
        -(k ^ 2 * a x * (v x) ^ 2 / (1 - a x * v x)) =
      -(k ^ 2 * a x * (u x - v x) * (u x + v x - a x * u x * v x)) /
        ((1 - a x * u x) * (1 - a x * v x)) := by
    field_simp [hdu_pos.ne', hdv_pos.ne']; ring
  rw [hdiff, abs_div, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg k),
    abs_of_pos (mul_pos hdu_pos hdv_pos), div_le_iff₀ (mul_pos hdu_pos hdv_pos)]
  have hmid : |u x + v x - a x * u x * v x| ≤ 5 * r := by
    have h1 : |u x + v x - a x * u x * v x| ≤ |u x| + |v x| + |a x * u x| * |v x| := by
      have ht1 := abs_sub (u x + v x) (a x * u x * v x)
      have ht2 := abs_add_le (u x) (v x)
      rw [abs_mul] at ht1; linarith
    have h2 : |a x * u x| * |v x| ≤ (1 / 2) * (2 * r) :=
      mul_le_mul hau hv (abs_nonneg _) (by norm_num)
    linarith
  have hnum : k ^ 2 * |a x| * |u x - v x| * |u x + v x - a x * u x * v x| ≤
      5 * k ^ 2 * M_a * r * |u x - v x| := by
    have h1 : k ^ 2 * |a x| ≤ k ^ 2 * M_a := mul_le_mul_of_nonneg_left ha (sq_nonneg k)
    have h2 : k ^ 2 * |a x| * |u x - v x| ≤ k ^ 2 * M_a * |u x - v x| :=
      mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have h3 := mul_le_mul h2 hmid (abs_nonneg _) (by positivity)
    linarith
  have hden_ge : 1 / 4 ≤ (1 - a x * u x) * (1 - a x * v x) := by nlinarith
  have hrhs : 5 * k ^ 2 * M_a * r * |u x - v x| ≤
      20 * k ^ 2 * M_a * r * |u x - v x| * ((1 - a x * u x) * (1 - a x * v x)) := by
    have hnn : 0 ≤ 20 * k ^ 2 * M_a * r * |u x - v x| := by positivity
    have h4 := mul_le_mul_of_nonneg_left hden_ge hnn
    linarith
  exact hnum.trans hrhs

/-- Exact cubic remainder bound for the Westervelt rational nonlinearity:
`|westerveltNonlin k a u x + k² a(x) u(x)²| ≤ 2 k² M_a² (2 r)³`. -/
lemma abs_westerveltNonlin_add_quad_le {k M_a r : ℝ} (hMa : 0 ≤ M_a) (hr : 0 ≤ r)
    (h2Mr : 2 * M_a * r ≤ 1 / 2) {a u : R3 → ℝ} {x : R3}
    (ha : |a x| ≤ M_a) (hu : |u x| ≤ 2 * r) :
    |westerveltNonlin k a u x + k ^ 2 * a x * (u x) ^ 2| ≤
      2 * k ^ 2 * M_a ^ 2 * (2 * r) ^ 3 := by
  unfold westerveltNonlin
  have hau : |a x * u x| ≤ 1 / 2 := by
    rw [abs_mul]
    calc |a x| * |u x| ≤ M_a * (2 * r) := mul_le_mul ha hu (abs_nonneg _) hMa
      _ = 2 * M_a * r := by ring
      _ ≤ 1 / 2 := h2Mr
  have hden : 1 / 2 ≤ 1 - a x * u x := by linarith [(abs_le.mp hau).2]
  have hden_pos : 0 < 1 - a x * u x := by linarith
  have hrem : -(k ^ 2 * a x * (u x) ^ 2 / (1 - a x * u x)) + k ^ 2 * a x * (u x) ^ 2 =
      -(k ^ 2 * (a x) ^ 2 * (u x) ^ 3) / (1 - a x * u x) := by
    field_simp [hden_pos.ne']; ring
  rw [hrem, abs_div, abs_neg, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, sq_abs,
    abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  have hnum : k ^ 2 * |a x| ^ 2 * |u x| ^ 3 ≤ k ^ 2 * M_a ^ 2 * (2 * r) ^ 3 := by
    have h1 : k ^ 2 * |a x| ^ 2 ≤ k ^ 2 * M_a ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ha 2) (sq_nonneg k)
    exact mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) hu 3) (by positivity) (by positivity)
  have hrhs := mul_le_mul_of_nonneg_left hden
    (by positivity : 0 ≤ 2 * k ^ 2 * M_a ^ 2 * (2 * r) ^ 3)
  linarith

/-- Explicit polynomial-in-`k` small-data contraction radius for 3D Westervelt nonlinear acoustics:
`R_k = 1 / (40 (helmGreenSupConst L k * k² * M_a + M_a + 1))` (`~ c / (1 + k)⁴`). -/
def westerveltRadius (L M_a k : ℝ) : ℝ :=
  1 / (40 * (helmGreenSupConst L k * k ^ 2 * M_a + M_a + 1))

lemma westerveltRadius_pos {L M_a k : ℝ} (hMa : 0 ≤ M_a) (hk : 0 ≤ k) :
    0 < westerveltRadius L M_a k := by
  unfold westerveltRadius
  have hG := helmGreenSupConst_nonneg L hk
  positivity

lemma westerveltRadius_two_mul_Ma_le_half {L M_a k : ℝ} (hMa : 0 ≤ M_a) (hk : 0 ≤ k) :
    2 * M_a * westerveltRadius L M_a k ≤ 1 / 2 := by
  unfold westerveltRadius
  have hG := helmGreenSupConst_nonneg L hk
  have hden_pos : 0 < 40 * (helmGreenSupConst L k * k ^ 2 * M_a + M_a + 1) := by positivity
  rw [mul_one_div, div_le_div_iff₀ hden_pos (by norm_num)]
  nlinarith [mul_nonneg (mul_nonneg hG (sq_nonneg k)) hMa]

lemma westerveltRadius_inv_le_poly {L M_a k : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hk : 0 ≤ k) :
    (westerveltRadius L M_a k)⁻¹ ≤
      40 * (helmGreenPolyCoeff L * M_a + M_a + 1) * (1 + k) ^ 4 := by
  unfold westerveltRadius
  rw [one_div, inv_inv]
  have hG := helmGreenSupConst_le_poly hL hk
  have hk2 : k ^ 2 ≤ (1 + k) ^ 2 := by nlinarith
  have h1k4 : (1 : ℝ) ≤ (1 + k) ^ 4 := by
    have h1 : (1 : ℝ) ≤ 1 + k := by linarith
    simpa using pow_le_pow_left₀ zero_le_one h1 4
  have hGk2 : helmGreenSupConst L k * k ^ 2 ≤ helmGreenPolyCoeff L * (1 + k) ^ 4 := by
    have h1 := mul_le_mul hG hk2 (sq_nonneg k)
      (mul_nonneg (helmGreenPolyCoeff_nonneg L) (sq_nonneg (1 + k)))
    have hrew : helmGreenPolyCoeff L * (1 + k) ^ 2 * (1 + k) ^ 2 =
        helmGreenPolyCoeff L * (1 + k) ^ 4 := by ring
    linarith
  have hGk2M : helmGreenSupConst L k * k ^ 2 * M_a ≤
      helmGreenPolyCoeff L * M_a * (1 + k) ^ 4 := by
    have := mul_le_mul_of_nonneg_right hGk2 hMa
    linarith
  have hM1 : M_a + 1 ≤ (M_a + 1) * (1 + k) ^ 4 := by
    simpa using mul_le_mul_of_nonneg_left h1k4 (by linarith : 0 ≤ M_a + 1)
  nlinarith

lemma westervelt_selfmap_const_le {L M_a k : ℝ} (hMa : 0 ≤ M_a) (hk : 0 ≤ k) :
    8 * helmGreenSupConst L k * k ^ 2 * M_a * westerveltRadius L M_a k ≤ 1 / 2 := by
  unfold westerveltRadius
  have hG := helmGreenSupConst_nonneg L hk
  have hden_pos : 0 < 40 * (helmGreenSupConst L k * k ^ 2 * M_a + M_a + 1) := by positivity
  have hrew : 8 * helmGreenSupConst L k * k ^ 2 * M_a *
        (1 / (40 * (helmGreenSupConst L k * k ^ 2 * M_a + M_a + 1))) =
      (8 * helmGreenSupConst L k * k ^ 2 * M_a) /
        (40 * (helmGreenSupConst L k * k ^ 2 * M_a + M_a + 1)) := by ring
  rw [hrew, div_le_div_iff₀ hden_pos (by norm_num)]
  nlinarith [mul_nonneg (mul_nonneg hG (sq_nonneg k)) hMa]

lemma westervelt_contraction_const_le {L M_a k : ℝ} (hMa : 0 ≤ M_a) (hk : 0 ≤ k) :
    20 * helmGreenSupConst L k * k ^ 2 * M_a * westerveltRadius L M_a k ≤ 1 / 2 := by
  unfold westerveltRadius
  have hG := helmGreenSupConst_nonneg L hk
  have hden_pos : 0 < 40 * (helmGreenSupConst L k * k ^ 2 * M_a + M_a + 1) := by positivity
  have hrew : 20 * helmGreenSupConst L k * k ^ 2 * M_a *
        (1 / (40 * (helmGreenSupConst L k * k ^ 2 * M_a + M_a + 1))) =
      (20 * helmGreenSupConst L k * k ^ 2 * M_a) /
        (40 * (helmGreenSupConst L k * k ^ 2 * M_a + M_a + 1)) := by ring
  rw [hrew, div_le_div_iff₀ hden_pos (by norm_num)]
  nlinarith [mul_nonneg (mul_nonneg hG (sq_nonneg k)) hMa]

/-- **Strict Banach Fixed-Point Existence & Uniqueness for 3D Time-Harmonic Westervelt**
`-Δ u - k² u - k² a u² / (1 - a u) = 0` on `C(closedBox3 L, ℝ)` at any spectral-gap `k`. -/
theorem exists_unique_westervelt_fixedPoint_CB
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a)
    {a : R3 → ℝ} (ha_c : Continuous a) (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a)
    (u₀ : C(closedBox3 L, ℝ)) (hu₀ : ‖u₀‖ ≤ westerveltRadius L M_a k) :
    ∃! u : C(closedBox3 L, ℝ),
      ‖u‖ ≤ 2 * westerveltRadius L M_a k ∧
      ∀ x : closedBox3 L,
        u x = u₀ x - helmGreenC L k (westerveltNonlinExt hL k ha_c u) x.1 := by
  set R := westerveltRadius L M_a k
  have hR_pos : 0 < R := westerveltRadius_pos hMa hk.1.le
  have h2MR : 2 * M_a * R ≤ 1 / 2 := westerveltRadius_two_mul_Ma_le_half hMa hk.1.le
  let B : Set C(closedBox3 L, ℝ) := Metric.closedBall 0 (2 * R)
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  have hfc : ∀ v : B, Continuous (westerveltNonlinExt hL k ha_c v.1) := fun v =>
    continuous_westerveltNonlinExt hL hMa hR_pos.le h2MR ha_c ha_b (mem_closedBall_zero_iff.mp v.2)
  let Traw : B → C(closedBox3 L, ℝ) := fun v =>
    u₀ - helmGreenCB hL hk (westerveltNonlinExt hL k ha_c v.1) (hfc v)
  have hT_mem : ∀ v : B, Traw v ∈ B := fun v => by
    have hv_bd : ‖v.1‖ ≤ 2 * R := mem_closedBall_zero_iff.mp v.2
    have hf_bd : ∀ x ∈ closedBox3 L,
        |westerveltNonlinExt hL k ha_c v.1 x| ≤ 2 * k ^ 2 * M_a * (2 * R) ^ 2 := fun x hx => by
      rw [westerveltNonlinExt_eq_on hL k ha_c v.1 hx]
      exact abs_westerveltNonlin_le hMa hR_pos.le h2MR (ha_b x hx)
        ((abs_extBox3_le_norm hL v.1 x).trans hv_bd)
    have hG_bd := norm_helmGreenCB_le hL hk (by positivity) (hfc v) hf_bd
    have hself := westervelt_selfmap_const_le (L := L) hMa hk.1.le
    have hG_le : ‖helmGreenCB hL hk (westerveltNonlinExt hL k ha_c v.1) (hfc v)‖ ≤ R := by
      calc _ ≤ helmGreenSupConst L k * (2 * k ^ 2 * M_a * (2 * R) ^ 2) := hG_bd
        _ = (8 * helmGreenSupConst L k * k ^ 2 * M_a * R) * R := by ring
        _ ≤ (1 / 2) * R := mul_le_mul_of_nonneg_right hself hR_pos.le
        _ ≤ R := by linarith
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_sub_le _ _).trans (by linarith)
  let T : B → B := fun v => ⟨Traw v, hT_mem v⟩
  have hcontr : ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) T := by
    refine ⟨NNReal.coe_lt_coe.mp (by norm_num : (1 / 2 : ℝ) < 1),
      LipschitzWith.of_dist_le_mul fun v₁ v₂ => ?_⟩
    change dist (Traw v₁) (Traw v₂) ≤ (1 / 2 : ℝ) * dist v₁.1 v₂.1
    rw [dist_eq_norm, dist_eq_norm]
    have hv1 : ‖v₁.1‖ ≤ 2 * R := mem_closedBall_zero_iff.mp v₁.2
    have hv2 : ‖v₂.1‖ ≤ 2 * R := mem_closedBall_zero_iff.mp v₂.2
    have hdiff_eq : Traw v₁ - Traw v₂ =
        helmGreenCB hL hk
          (fun x => westerveltNonlinExt hL k ha_c v₂.1 x - westerveltNonlinExt hL k ha_c v₁.1 x)
          ((hfc v₂).sub (hfc v₁)) := by
      ext x
      simp only [Traw, ContinuousMap.sub_apply, helmGreenCB, ContinuousMap.coe_mk]
      rw [sub_sub_sub_cancel_left, ← helmGreenC_sub hL hk (hfc v₂) (hfc v₁)]
    rw [hdiff_eq]
    have hf_bd : ∀ x ∈ closedBox3 L,
        |westerveltNonlinExt hL k ha_c v₂.1 x - westerveltNonlinExt hL k ha_c v₁.1 x| ≤
          20 * k ^ 2 * M_a * R * ‖v₁.1 - v₂.1‖ := fun x hx => by
      rw [westerveltNonlinExt_eq_on hL k ha_c v₂.1 hx, westerveltNonlinExt_eq_on hL k ha_c v₁.1 hx]
      have h1 := abs_westerveltNonlin_sub_le (k := k) hMa hR_pos.le h2MR (ha_b x hx)
        ((abs_extBox3_le_norm hL v₂.1 x).trans hv2) ((abs_extBox3_le_norm hL v₁.1 x).trans hv1)
      have hsub : |extBox3 hL v₂.1 x - extBox3 hL v₁.1 x| ≤ ‖v₁.1 - v₂.1‖ := by
        rw [extBox3_eq_on hL v₂.1 hx, extBox3_eq_on hL v₁.1 hx, abs_sub_comm]
        exact ContinuousMap.norm_coe_le_norm (v₁.1 - v₂.1) ⟨x, hx⟩
      exact h1.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
    have hG := norm_helmGreenCB_le hL hk (by positivity) ((hfc v₂).sub (hfc v₁)) hf_bd
    have hfac := westervelt_contraction_const_le (L := L) hMa hk.1.le
    calc ‖helmGreenCB hL hk _ _‖
        ≤ helmGreenSupConst L k * (20 * k ^ 2 * M_a * R * ‖v₁.1 - v₂.1‖) := hG
      _ = (20 * helmGreenSupConst L k * k ^ 2 * M_a * R) * ‖v₁.1 - v₂.1‖ := by ring
      _ ≤ (1 / 2) * ‖v₁.1 - v₂.1‖ := mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
  have h0_mem : (0 : C(closedBox3 L, ℝ)) ∈ B := by
    rw [Metric.mem_closedBall, dist_self]; positivity
  have : Nonempty B := ⟨⟨0, h0_mem⟩⟩
  let uB : B := hcontr.fixedPoint T
  have hfp : T uB = uB := hcontr.fixedPoint_isFixedPt
  refine ⟨uB.1, ⟨mem_closedBall_zero_iff.mp uB.2, fun x => ?_⟩, ?_⟩
  · have hx := congrArg (fun (w : B) => w.1 x) hfp.symm
    simpa [T, Traw, helmGreenCB] using hx
  · intro w ⟨hw_bd, hw_eq⟩
    have hw_mem : w ∈ B := mem_closedBall_zero_iff.mpr hw_bd
    have hTw : T ⟨w, hw_mem⟩ = ⟨w, hw_mem⟩ := by
      apply Subtype.ext; ext x
      simpa [T, Traw, helmGreenCB] using (hw_eq x).symm
    exact congrArg Subtype.val (hcontr.fixedPoint_unique hTw)

/-- Unique small continuous solution `u ∈ C(closedBox3 L, ℝ)` to the 3D Westervelt PDE
`-(1 - a u) Δu - k² u = 0` with Dirichlet boundary trace `g`. -/
def weakWesterveltSolC
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a)
    {a : R3 → ℝ} (ha_c : Continuous a) (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k) :
    C(closedBox3 L, ℝ) :=
  (exists_unique_westervelt_fixedPoint_CB hL hk hMa ha_c ha_b
    (weakHelmLiftCB hL hk g hg) hsm).choose

lemma weakWesterveltSolC_norm_le
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a)
    {a : R3 → ℝ} (ha_c : Continuous a) (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k) :
    ‖weakWesterveltSolC hL hk hMa ha_c ha_b hg hsm‖ ≤ 2 * westerveltRadius L M_a k :=
  (exists_unique_westervelt_fixedPoint_CB hL hk hMa ha_c ha_b
    (weakHelmLiftCB hL hk g hg) hsm).choose_spec.1.1

lemma weakWesterveltSolC_eq
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a)
    {a : R3 → ℝ} (ha_c : Continuous a) (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k) (x : closedBox3 L) :
    weakWesterveltSolC hL hk hMa ha_c ha_b hg hsm x =
      weakHelmLiftCB hL hk g hg x -
        helmGreenC L k (westerveltNonlinExt hL k ha_c
          (weakWesterveltSolC hL hk hMa ha_c ha_b hg hsm)) x.1 :=
  (exists_unique_westervelt_fixedPoint_CB hL hk hMa ha_c ha_b
    (weakHelmLiftCB hL hk g hg) hsm).choose_spec.1.2 x

/-- **Strict Shock-Free Non-Degeneracy of the Westervelt Solution:**
`1 - a(x) u(x) ≥ 1 / 2 > 0` everywhere on `closedBox3 L`. -/
theorem weakWesterveltSolC_denom_ge_half
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a)
    {a : R3 → ℝ} (ha_c : Continuous a) (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k) (x : closedBox3 L) :
    1 / 2 ≤ 1 - a x.1 * weakWesterveltSolC hL hk hMa ha_c ha_b hg hsm x := by
  have hu :=
    (ContinuousMap.norm_coe_le_norm (weakWesterveltSolC hL hk hMa ha_c ha_b hg hsm) x).trans
    (weakWesterveltSolC_norm_le hL hk hMa ha_c ha_b hg hsm)
  have hprod : |a x.1 * weakWesterveltSolC hL hk hMa ha_c ha_b hg hsm x| ≤ 1 / 2 := by
    rw [abs_mul]
    calc |a x.1| * |weakWesterveltSolC hL hk hMa ha_c ha_b hg hsm x|
        ≤ M_a * (2 * westerveltRadius L M_a k) := mul_le_mul (ha_b x.1 x.2) hu (abs_nonneg _) hMa
      _ = 2 * M_a * westerveltRadius L M_a k := by ring
      _ ≤ 1 / 2 := westerveltRadius_two_mul_Ma_le_half hMa hk.1.le
  linarith [(abs_le.mp hprod).2]

lemma continuous_westerveltNonlinExt_sol
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a)
    {a : R3 → ℝ} (ha_c : Continuous a) (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k) :
    Continuous (westerveltNonlinExt hL k ha_c (weakWesterveltSolC hL hk hMa ha_c ha_b hg hsm)) :=
  continuous_westerveltNonlinExt hL hMa (westerveltRadius_pos hMa hk.1.le).le
    (westerveltRadius_two_mul_Ma_le_half hMa hk.1.le) ha_c ha_b
    (weakWesterveltSolC_norm_le hL hk hMa ha_c ha_b hg hsm)

/-- Realizable `H¹(Q_L)` weak solution `u = u₀ - G_k^{H¹₀}(F_W(k, a, u))` to the 3D Westervelt
PDE `-Δ u - k² u - k² a u² / (1 - a u) = 0` with boundary trace `g`. -/
def weakWesterveltSolH1
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a)
    {a : R3 → ℝ} (ha_c : Continuous a) (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k) : H1Box3 L :=
  weakHelmLiftH1 hL k g hg -
    (helmGreenH10 hL k (westerveltNonlinExt hL k ha_c
      (weakWesterveltSolC hL hk hMa ha_c ha_b hg hsm))).1

theorem weakWesterveltSolH1_sub_mem
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a)
    {a : R3 → ℝ} (ha_c : Continuous a) (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k) :
    weakWesterveltSolH1 hL hk hMa ha_c ha_b hg hsm -
      embH1 L hL g (hg.of_le (by norm_num)) ∈ H10Box3 L hL := by
  unfold weakWesterveltSolH1
  have h1 := weakHelmLiftH1_sub_mem hL k hg
  have h2 := (helmGreenH10 hL k (westerveltNonlinExt hL k ha_c
    (weakWesterveltSolC hL hk hMa ha_c ha_b hg hsm))).2
  have heq : (weakHelmLiftH1 hL k g hg -
      (helmGreenH10 hL k (westerveltNonlinExt hL k ha_c
        (weakWesterveltSolC hL hk hMa ha_c ha_b hg hsm))).1) -
      embH1 L hL g (hg.of_le (by norm_num)) =
      (weakHelmLiftH1 hL k g hg - embH1 L hL g (hg.of_le (by norm_num))) -
      (helmGreenH10 hL k (westerveltNonlinExt hL k ha_c
        (weakWesterveltSolC hL hk hMa ha_c ha_b hg hsm))).1 := by abel
  rw [heq]; exact (H10Box3 L hL).sub_mem h1 h2

theorem weakWesterveltSolH1_weak_pde
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a)
    {a : R3 → ℝ} (ha_c : Continuous a) (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k)
    (φ : H10Box3 L hL) :
    let u := weakWesterveltSolC hL hk hMa ha_c ha_b hg hsm
    let f := westerveltNonlinExt hL k ha_c u
    ⟪h1GradLp L (weakWesterveltSolH1 hL hk hMa ha_c ha_b hg hsm), h1GradLp L φ.1⟫_ℝ -
      k ^ 2 * ⟪h1ValLp L (weakWesterveltSolH1 hL hk hMa ha_c ha_b hg hsm), h1ValLp L φ.1⟫_ℝ +
      ⟪(memLp_two_μBox3_of_continuous L
        (continuous_westerveltNonlinExt_sol hL hk hMa ha_c ha_b hg hsm)).toLp f,
        h1ValLp L φ.1⟫_ℝ = 0 := by
  intro u f
  unfold weakWesterveltSolH1
  rw [map_sub, map_sub, inner_sub_left, inner_sub_left]
  have h0 := weakHelmLiftH1_helmholtz hL hk hg φ
  have hG := helmGreenH10_weak_helmholtz hL hk
    (continuous_westerveltNonlinExt_sol hL hk hMa ha_c ha_b hg hsm) φ
  linarith

theorem h1ValLp_weakWesterveltSolH1_eq
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a)
    {a : R3 → ℝ} (ha_c : Continuous a) (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k) :
    let u := weakWesterveltSolC hL hk hMa ha_c ha_b hg hsm
    h1ValLp L (weakWesterveltSolH1 hL hk hMa ha_c ha_b hg hsm) =
      (memLp_two_μBox3_of_continuous L (continuous_extBox3 hL u)).toLp (extBox3 hL u) := by
  intro u
  unfold weakWesterveltSolH1
  have hfc := continuous_westerveltNonlinExt_sol hL hk hMa ha_c ha_b hg hsm
  rw [map_sub, h1ValLp_weakHelmLiftH1_eq hL hk hg, h1ValLp_helmGreenH10_eq hL hk hfc]
  apply Lp.ext
  filter_upwards [
    Lp.coeFn_sub
      ((memLp_two_μBox3_of_continuous L (continuous_weakHelmLiftC hL hk hg)).toLp
        (weakHelmLiftC L k g))
      ((memLp_two_μBox3_of_continuous L (continuous_helmGreenC hL hk hfc)).toLp
        (helmGreenC L k (westerveltNonlinExt hL k ha_c u))),
    (memLp_two_μBox3_of_continuous L (continuous_weakHelmLiftC hL hk hg)).coeFn_toLp,
    (memLp_two_μBox3_of_continuous L (continuous_helmGreenC hL hk hfc)).coeFn_toLp,
    (memLp_two_μBox3_of_continuous L (continuous_extBox3 hL u)).coeFn_toLp,
    ae_restrict_mem (measurableSet_boxSetND b3 L)] with x h1 h2 h3 h4 hx
  rw [h1, Pi.sub_apply, h2, h3, h4]
  have hxcl : x ∈ closedBox3 L := boxSetND_subset_closedBox3 L hx
  rw [extBox3_eq_on hL u hxcl]
  exact (weakWesterveltSolC_eq hL hk hMa ha_c ha_b hg hsm ⟨x, hxcl⟩).symm

/-- **Full Weak-`H¹` Small-Solution Uniqueness for the 3D Westervelt PDE:**
ANY weak `H¹(Q_L) ∩ C(closedBox3 L)` solution `(w, v)` with `‖v‖ ≤ 2 westerveltRadius L M_a k`,
matching trace `w - embH1 g ∈ H10Box3 L hL`, `h1ValLp L w = toLp (extBox3 hL v)`, and solving the
weak Westervelt PDE MUST coincide with `(weakWesterveltSolH1, weakWesterveltSolC)`! -/
theorem weakWesterveltSolH1_unique_of_weak_pde
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a)
    {a : R3 → ℝ} (ha_c : Continuous a) (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k)
    {w : H1Box3 L} {v : C(closedBox3 L, ℝ)}
    (hv_bd : ‖v‖ ≤ 2 * westerveltRadius L M_a k)
    (hw_tr : w - embH1 L hL g (hg.of_le (by norm_num)) ∈ H10Box3 L hL)
    (hw_val : h1ValLp L w =
      (memLp_two_μBox3_of_continuous L (continuous_extBox3 hL v)).toLp (extBox3 hL v))
    (hw_pde : ∀ φ : H10Box3 L hL,
      ⟪h1GradLp L w, h1GradLp L φ.1⟫_ℝ - k ^ 2 * ⟪h1ValLp L w, h1ValLp L φ.1⟫_ℝ +
        ⟪(memLp_two_μBox3_of_continuous L
          (continuous_westerveltNonlinExt hL hMa (westerveltRadius_pos hMa hk.1.le).le
            (westerveltRadius_two_mul_Ma_le_half hMa hk.1.le) ha_c ha_b hv_bd)).toLp
          (westerveltNonlinExt hL k ha_c v),
          h1ValLp L φ.1⟫_ℝ = 0) :
    v = weakWesterveltSolC hL hk hMa ha_c ha_b hg hsm ∧
    w = weakWesterveltSolH1 hL hk hMa ha_c ha_b hg hsm := by
  let f := westerveltNonlinExt hL k ha_c v
  have hf_c : Continuous f :=
    continuous_westerveltNonlinExt hL hMa (westerveltRadius_pos hMa hk.1.le).le
      (westerveltRadius_two_mul_Ma_le_half hMa hk.1.le) ha_c ha_b hv_bd
  let z1 : H1Box3 L := w - weakHelmLiftH1 hL k g hg + (helmGreenH10 hL k f).1
  have hz_mem : z1 ∈ H10Box3 L hL := by
    have h1 : w - weakHelmLiftH1 hL k g hg =
        (w - embH1 L hL g (hg.of_le (by norm_num))) -
        (weakHelmLiftH1 hL k g hg - embH1 L hL g (hg.of_le (by norm_num))) := by abel
    have h2 : w - weakHelmLiftH1 hL k g hg ∈ H10Box3 L hL := by
      rw [h1]; exact (H10Box3 L hL).sub_mem hw_tr (weakHelmLiftH1_sub_mem hL k hg)
    exact (H10Box3 L hL).add_mem h2 (helmGreenH10 hL k f).2
  let fc : R3 → ℝ := fun x => extBox3 hL v x - weakHelmLiftC L k g x + helmGreenC L k f x
  have hfc_c : Continuous fc :=
    ((continuous_extBox3 hL v).sub (continuous_weakHelmLiftC hL hk hg)).add
      (continuous_helmGreenC hL hk hf_c)
  have hz_val : h1ValLp L z1 = (memLp_two_μBox3_of_continuous L hfc_c).toLp fc := by
    dsimp only [z1]
    rw [map_add, map_sub, hw_val, h1ValLp_weakHelmLiftH1_eq hL hk hg,
      h1ValLp_helmGreenH10_eq hL hk hf_c]
    apply Lp.ext
    filter_upwards [
      Lp.coeFn_add
        ((memLp_two_μBox3_of_continuous L (continuous_extBox3 hL v)).toLp (extBox3 hL v) -
          (memLp_two_μBox3_of_continuous L (continuous_weakHelmLiftC hL hk hg)).toLp
            (weakHelmLiftC L k g))
        ((memLp_two_μBox3_of_continuous L (continuous_helmGreenC hL hk hf_c)).toLp
          (helmGreenC L k f)),
      Lp.coeFn_sub
        ((memLp_two_μBox3_of_continuous L (continuous_extBox3 hL v)).toLp (extBox3 hL v))
        ((memLp_two_μBox3_of_continuous L (continuous_weakHelmLiftC hL hk hg)).toLp
          (weakHelmLiftC L k g)),
      (memLp_two_μBox3_of_continuous L (continuous_extBox3 hL v)).coeFn_toLp,
      (memLp_two_μBox3_of_continuous L (continuous_weakHelmLiftC hL hk hg)).coeFn_toLp,
      (memLp_two_μBox3_of_continuous L (continuous_helmGreenC hL hk hf_c)).coeFn_toLp,
      (memLp_two_μBox3_of_continuous L hfc_c).coeFn_toLp] with x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.add_apply, h2, Pi.sub_apply, h3, h4, h5, h6]
  have hz_pde : ∀ φ : H10Box3 L hL,
      ⟪h1GradLp L z1, h1GradLp L φ.1⟫_ℝ - k ^ 2 * ⟪h1ValLp L z1, h1ValLp L φ.1⟫_ℝ = 0 := by
    intro φ
    dsimp only [z1]
    rw [map_add, map_sub, map_add, map_sub, inner_add_left, inner_sub_left,
      inner_add_left, inner_sub_left]
    have h1 := hw_pde φ
    have h2 := weakHelmLiftH1_helmholtz hL hk hg φ
    have h3 := helmGreenH10_weak_helmholtz hL hk hf_c φ
    linarith
  have ⟨hz0, hfc0⟩ := eq_zero_of_H10_weak_helmholtz_zero hL hk ⟨z1, hz_mem⟩ hfc_c hz_val hz_pde
  have hv_fp : ∀ x : closedBox3 L,
      v x = weakHelmLiftCB hL hk g hg x - helmGreenC L k (westerveltNonlinExt hL k ha_c v) x.1 := by
    intro x
    have h0 := hfc0 x.1 x.2
    dsimp only [fc, f] at h0
    rw [extBox3_eq_on hL v x.2] at h0
    change v x = weakHelmLiftC L k g x.1 - helmGreenC L k (westerveltNonlinExt hL k ha_c v) x.1
    linarith
  have hv_eq : v = weakWesterveltSolC hL hk hMa ha_c ha_b hg hsm :=
    (exists_unique_westervelt_fixedPoint_CB hL hk hMa ha_c ha_b
      (weakHelmLiftCB hL hk g hg) hsm).choose_spec.2 v ⟨hv_bd, hv_fp⟩
  refine ⟨hv_eq, ?_⟩
  have hw_eq : w = weakHelmLiftH1 hL k g hg - (helmGreenH10 hL k f).1 := by
    have h1 : w - (weakHelmLiftH1 hL k g hg - (helmGreenH10 hL k f).1) = 0 := by
      have h2 : w - (weakHelmLiftH1 hL k g hg - (helmGreenH10 hL k f).1) =
          w - weakHelmLiftH1 hL k g hg + (helmGreenH10 hL k f).1 := by abel
      rw [h2]; exact hz0
    exact sub_eq_zero.mp h1
  rw [hw_eq]
  unfold weakWesterveltSolH1
  dsimp only [f]
  rw [hv_eq]

/-- **Realizable Weak `H¹(Q_L)` Westervelt Dirichlet-to-Neumann (DtN) Pairing** for
`-(1 - a u) Δu - k² u = 0`:
`Λ_{a,k}^W(g; h) = ⟪∇ u_g, ∇ h⟫_{L²} - k² ⟪u_g, h⟫_{L²} + ∫_{Q_L} F_W(k, a, u_g) h`. -/
def weakWesterveltDtN
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a)
    {a : R3 → ℝ} (ha_c : Continuous a) (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k)
    (h : H1Box3 L) : ℝ :=
  let u := weakWesterveltSolC hL hk hMa ha_c ha_b hg hsm
  let f := westerveltNonlinExt hL k ha_c u
  ⟪h1GradLp L (weakWesterveltSolH1 hL hk hMa ha_c ha_b hg hsm), h1GradLp L h⟫_ℝ -
    k ^ 2 * ⟪h1ValLp L (weakWesterveltSolH1 hL hk hMa ha_c ha_b hg hsm), h1ValLp L h⟫_ℝ +
    ⟪(memLp_two_μBox3_of_continuous L
      (continuous_westerveltNonlinExt_sol hL hk hMa ha_c ha_b hg hsm)).toLp f, h1ValLp L h⟫_ℝ

/-- `weakWesterveltDtN` depends ONLY on the boundary trace of the test function `h`. -/
theorem weakWesterveltDtN_congr_test
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a)
    {a : R3 → ℝ} (ha_c : Continuous a) (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k)
    {h₁ h₂ : H1Box3 L} (hh : h₁ - h₂ ∈ H10Box3 L hL) :
    weakWesterveltDtN hL hk hMa ha_c ha_b hg hsm h₁ =
      weakWesterveltDtN hL hk hMa ha_c ha_b hg hsm h₂ := by
  have hpde := weakWesterveltSolH1_weak_pde hL hk hMa ha_c ha_b hg hsm ⟨h₁ - h₂, hh⟩
  unfold weakWesterveltDtN
  dsimp only at hpde ⊢
  rw [map_sub, map_sub, inner_sub_right, inner_sub_right, inner_sub_right] at hpde
  linarith

/-- **Helmholtz-Test Identity for `weakWesterveltDtN`:**
For ANY `C²` linear Helmholtz test function `h` (`Δh + k² h = 0` on `closedBox3 L`):
`Λ_{a,k}^W(g; h) = (⟪∇ u₀, ∇ h⟫ - k² ⟪u₀, h⟫) + ∫_{Q_L} westerveltNonlin k a (extBox3 u_g) h`,
with the literal un-clamped physical Westervelt rational nonlinearity inside `Q_L`! -/
theorem weakWesterveltDtN_helmholtz_test_eq
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a)
    {a : R3 → ℝ} (ha_c : Continuous a) (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a)
    {g h : R3 → ℝ} (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
    (hh_helm : ∀ x ∈ closedBox3 L, helmOpR k h x = 0)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k) :
    let u := weakWesterveltSolC hL hk hMa ha_c ha_b hg hsm
    weakWesterveltDtN hL hk hMa ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) =
      (⟪h1GradLp L (weakHelmLiftH1 hL k g hg),
          h1GradLp L (embH1 L hL h (hh.of_le (by norm_num)))⟫_ℝ -
        k ^ 2 * ⟪h1ValLp L (weakHelmLiftH1 hL k g hg),
          h1ValLp L (embH1 L hL h (hh.of_le (by norm_num)))⟫_ℝ) +
      ∫ x in boxSetND b3 L, westerveltNonlin k a (extBox3 hL u) x * h x := by
  intro u
  unfold weakWesterveltDtN weakWesterveltSolH1
  dsimp only
  rw [map_sub, map_sub, inner_sub_left, inner_sub_left]
  have horth : ⟪h1GradLp L (helmGreenH10 hL k (westerveltNonlinExt hL k ha_c u)).1,
        h1GradLp L (embH1 L hL h (hh.of_le (by norm_num)))⟫_ℝ -
      k ^ 2 * ⟪h1ValLp L (helmGreenH10 hL k (westerveltNonlinExt hL k ha_c u)).1,
        h1ValLp L (embH1 L hL h (hh.of_le (by norm_num)))⟫_ℝ = 0 := by
    rw [real_inner_comm (h1GradLp L (embH1 L hL h (hh.of_le (by norm_num)))),
      real_inner_comm (h1ValLp L (embH1 L hL h (hh.of_le (by norm_num)))),
      ← weakHelmLiftH1_eq_of_helmholtz hL hh hh_helm]
    exact weakHelmLiftH1_helmholtz hL hk hh (helmGreenH10 hL k _)
  have hint : ⟪(memLp_two_μBox3_of_continuous L
        (continuous_westerveltNonlinExt_sol hL hk hMa ha_c ha_b hg hsm)).toLp
        (westerveltNonlinExt hL k ha_c u),
      h1ValLp L (embH1 L hL h (hh.of_le (by norm_num)))⟫_ℝ =
      ∫ x in boxSetND b3 L, westerveltNonlin k a (extBox3 hL u) x * h x := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L
      (continuous_westerveltNonlinExt_sol hL hk hMa ha_c ha_b hg hsm)).coeFn_toLp,
      h1ValLp_embH1_coeFn L hL h (hh.of_le (by norm_num)),
      ae_restrict_mem (measurableSet_boxSetND b3 L)] with x h1 h2 hx
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm,
      westerveltNonlinExt_eq_on hL k ha_c u (boxSetND_subset_closedBox3 L hx)]
  rw [hint]; linarith

/-! ### Section 2: 2nd-Order Higher-Order Linearization with Exact `k²` Cancellation -/

/-- Uniform linear-approximation bounds for `weakWesterveltSolC`:
if `‖u₀‖ ≤ r ≤ westerveltRadius L M_a k`, then `‖u‖ ≤ 2 r` and
`‖u - u₀‖ ≤ 2 * helmGreenSupConst L k * k² * M_a * (2 r)²`. -/
theorem weakWesterveltSolC_approx_bounds
    {L M_a k r : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a) (hr : 0 ≤ r)
    {a : R3 → ℝ} (ha_c : Continuous a) (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k)
    (hgr : ‖weakHelmLiftCB hL hk g hg‖ ≤ r) (hrR : r ≤ westerveltRadius L M_a k) :
    let u := weakWesterveltSolC hL hk hMa ha_c ha_b hg hsm
    ‖u‖ ≤ 2 * r ∧
    ‖u - weakHelmLiftCB hL hk g hg‖ ≤
      2 * helmGreenSupConst L k * k ^ 2 * M_a * (2 * r) ^ 2 := by
  intro u
  set R := westerveltRadius L M_a k
  have hR_pos : 0 < R := westerveltRadius_pos hMa hk.1.le
  have h2MR : 2 * M_a * R ≤ 1 / 2 := westerveltRadius_two_mul_Ma_le_half hMa hk.1.le
  have h2Mr : 2 * M_a * r ≤ 1 / 2 := by nlinarith
  have hu_le2R : ‖u‖ ≤ 2 * R := weakWesterveltSolC_norm_le hL hk hMa ha_c ha_b hg hsm
  have hfc := continuous_westerveltNonlinExt_sol hL hk hMa ha_c ha_b hg hsm
  have hdiff_eq : u - weakHelmLiftCB hL hk g hg =
      -helmGreenCB hL hk (westerveltNonlinExt hL k ha_c u) hfc := by
    ext x
    simp only [ContinuousMap.sub_apply, ContinuousMap.neg_apply, helmGreenCB, ContinuousMap.coe_mk]
    linarith [weakWesterveltSolC_eq hL hk hMa ha_c ha_b hg hsm x]
  have hu_le2r : ‖u‖ ≤ 2 * r := by
    have hF_bd : ∀ x ∈ closedBox3 L,
        |westerveltNonlinExt hL k ha_c u x| ≤ 4 * k ^ 2 * M_a * R * ‖u‖ := fun x hx => by
      rw [westerveltNonlinExt_eq_on hL k ha_c u hx]
      unfold westerveltNonlin
      have hux : |extBox3 hL u x| ≤ ‖u‖ := abs_extBox3_le_norm hL u x
      have hu2R : |extBox3 hL u x| ≤ 2 * R := hux.trans hu_le2R
      have hau : |a x * extBox3 hL u x| ≤ 1 / 2 := by
        rw [abs_mul]
        calc |a x| * |extBox3 hL u x| ≤ M_a * (2 * R) :=
              mul_le_mul (ha_b x hx) hu2R (abs_nonneg _) hMa
          _ = 2 * M_a * R := by ring
          _ ≤ 1 / 2 := h2MR
      have hden : 1 / 2 ≤ 1 - a x * extBox3 hL u x := by linarith [(abs_le.mp hau).2]
      have hden_pos : 0 < 1 - a x * extBox3 hL u x := by linarith
      rw [abs_neg, abs_div, abs_of_pos hden_pos, abs_mul, abs_mul, abs_pow, abs_pow, sq_abs,
        div_le_iff₀ hden_pos]
      have hsq : |extBox3 hL u x| ^ 2 ≤ (2 * R) * ‖u‖ := by
        rw [sq]; exact mul_le_mul hu2R hux (abs_nonneg _) (by positivity)
      have hnum : k ^ 2 * |a x| * |extBox3 hL u x| ^ 2 ≤ 2 * k ^ 2 * M_a * R * ‖u‖ := by
        have h1 := mul_le_mul_of_nonneg_left (ha_b x hx) (sq_nonneg k)
        have h2 := mul_le_mul h1 hsq (by positivity) (by positivity)
        linarith
      have hrhs := mul_le_mul_of_nonneg_left hden
        (by positivity : 0 ≤ 4 * k ^ 2 * M_a * R * ‖u‖)
      linarith
    have hG := norm_helmGreenCB_le hL hk (by positivity) hfc hF_bd
    have hself := westervelt_selfmap_const_le (L := L) hMa hk.1.le
    have hG_half : ‖u - weakHelmLiftCB hL hk g hg‖ ≤ (1 / 2) * ‖u‖ := by
      rw [hdiff_eq, norm_neg]
      calc ‖helmGreenCB hL hk _ _‖
          ≤ helmGreenSupConst L k * (4 * k ^ 2 * M_a * R * ‖u‖) := hG
        _ = (8 * helmGreenSupConst L k * k ^ 2 * M_a * R) * ((1 / 2) * ‖u‖) := by ring
        _ ≤ (1 / 2) * ((1 / 2) * ‖u‖) := mul_le_mul_of_nonneg_right hself (by positivity)
        _ ≤ (1 / 2) * ‖u‖ := by linarith [norm_nonneg u]
    have htri : ‖u‖ ≤ ‖weakHelmLiftCB hL hk g hg‖ + ‖u - weakHelmLiftCB hL hk g hg‖ := by
      simpa using norm_add_le (weakHelmLiftCB hL hk g hg) (u - weakHelmLiftCB hL hk g hg)
    linarith
  refine ⟨hu_le2r, ?_⟩
  rw [hdiff_eq, norm_neg]
  have hF2 : ∀ x ∈ closedBox3 L,
      |westerveltNonlinExt hL k ha_c u x| ≤ 2 * k ^ 2 * M_a * (2 * r) ^ 2 := fun x hx => by
    rw [westerveltNonlinExt_eq_on hL k ha_c u hx]
    exact abs_westerveltNonlin_le hMa hr h2Mr (ha_b x hx)
      ((abs_extBox3_le_norm hL u x).trans hu_le2r)
  have hG2 := norm_helmGreenCB_le hL hk (by positivity) hfc hF2
  linarith

/-- Uniform polynomial-in-`k` linearization error coefficient `C_err^W(L, M_a, k)` for Westervelt
after dividing out the exact leading factor `k²`. -/
def westErrConst (L M_a k : ℝ) : ℝ :=
  8 * helmGreenSupConst L k * k ^ 2 * M_a ^ 2 + 4 * M_a ^ 2

lemma westErrConst_nonneg {L M_a k : ℝ} (hk : 0 ≤ k) : 0 ≤ westErrConst L M_a k := by
  unfold westErrConst
  have hG := helmGreenSupConst_nonneg L hk
  positivity

/-- `k`-independent polynomial prefactor for
`westErrConst L M_a k ≤ westErrPolyCoeff L M_a * (1 + k)⁴`. -/
def westErrPolyCoeff (L M_a : ℝ) : ℝ :=
  (8 * helmGreenPolyCoeff L + 4) * M_a ^ 2

lemma westErrPolyCoeff_nonneg (L M_a : ℝ) : 0 ≤ westErrPolyCoeff L M_a := by
  unfold westErrPolyCoeff
  have hG := helmGreenPolyCoeff_nonneg L
  positivity

lemma westErrConst_le_poly {L M_a k : ℝ} (hL : 0 < L) (hk : 0 ≤ k) :
    westErrConst L M_a k ≤ westErrPolyCoeff L M_a * (1 + k) ^ 4 := by
  unfold westErrConst westErrPolyCoeff
  have hG := helmGreenSupConst_le_poly hL hk
  have hk2 : k ^ 2 ≤ (1 + k) ^ 2 := by nlinarith
  have h1k4 : (1 : ℝ) ≤ (1 + k) ^ 4 := by
    simpa using pow_le_pow_left₀ zero_le_one (by linarith : (1 : ℝ) ≤ 1 + k) 4
  have hGk2 : helmGreenSupConst L k * k ^ 2 ≤ helmGreenPolyCoeff L * (1 + k) ^ 4 := by
    have h1 := mul_le_mul hG hk2 (sq_nonneg k)
      (mul_nonneg (helmGreenPolyCoeff_nonneg L) (sq_nonneg (1 + k)))
    have hrew : helmGreenPolyCoeff L * (1 + k) ^ 2 * (1 + k) ^ 2 =
        helmGreenPolyCoeff L * (1 + k) ^ 4 := by ring
    linarith
  have h1 : 8 * helmGreenSupConst L k * k ^ 2 * M_a ^ 2 ≤
      8 * helmGreenPolyCoeff L * M_a ^ 2 * (1 + k) ^ 4 := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGk2 (by norm_num : (0 : ℝ) ≤ 8))
      (sq_nonneg M_a)
    linarith
  have h2 : 4 * M_a ^ 2 ≤ 4 * M_a ^ 2 * (1 + k) ^ 4 := by
    simpa using mul_le_mul_of_nonneg_left h1k4 (by positivity : 0 ≤ 4 * M_a ^ 2)
  linarith

/-- Single-coefficient pointwise cubic residual bound
`|westerveltNonlin k a (extBox3 hL u_a) x + k² a(x) (u₀ x)²| ≤
  k² (4 helmGreenSupConst L k * k² * M_a² + 2 M_a²) (2 r)³`. -/
private lemma west_single_linearization_err_le
    {L M_a k r : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a) (hr : 0 ≤ r)
    {a : R3 → ℝ} (ha_c : Continuous a) (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k)
    (hgr : ‖weakHelmLiftCB hL hk g hg‖ ≤ r) (hrR : r ≤ westerveltRadius L M_a k)
    {x : R3} (hx : x ∈ closedBox3 L) :
    let ua := weakWesterveltSolC hL hk hMa ha_c ha_b hg hsm
    |westerveltNonlin k a (extBox3 hL ua) x + k ^ 2 * a x * (weakHelmLiftC L k g x) ^ 2| ≤
      k ^ 2 * (4 * helmGreenSupConst L k * k ^ 2 * M_a ^ 2 + 2 * M_a ^ 2) * (2 * r) ^ 3 := by
  intro ua
  have h2MR : 2 * M_a * westerveltRadius L M_a k ≤ 1 / 2 :=
    westerveltRadius_two_mul_Ma_le_half hMa hk.1.le
  have h2Mr : 2 * M_a * r ≤ 1 / 2 := by nlinarith
  have ⟨hua_bd, hua_apx⟩ :=
    weakWesterveltSolC_approx_bounds hL hk hMa hr ha_c ha_b hg hsm hgr hrR
  have hua_x : |extBox3 hL ua x| ≤ 2 * r := (abs_extBox3_le_norm hL ua x).trans hua_bd
  have hu0_x : |weakHelmLiftC L k g x| ≤ 2 * r := by
    have h1 := (ContinuousMap.norm_coe_le_norm (weakHelmLiftCB hL hk g hg) ⟨x, hx⟩).trans hgr
    have h2 : |weakHelmLiftC L k g x| ≤ r := by simpa [weakHelmLiftCB] using h1
    linarith
  have hua0_x : |extBox3 hL ua x - weakHelmLiftC L k g x| ≤
      2 * helmGreenSupConst L k * k ^ 2 * M_a * (2 * r) ^ 2 := by
    rw [extBox3_eq_on hL ua hx]
    have h1 := (ContinuousMap.norm_coe_le_norm (ua - weakHelmLiftCB hL hk g hg) ⟨x, hx⟩).trans
      hua_apx
    simpa [weakHelmLiftCB] using h1
  have hsplit : westerveltNonlin k a (extBox3 hL ua) x + k ^ 2 * a x * (weakHelmLiftC L k g x) ^ 2 =
      (westerveltNonlin k a (extBox3 hL ua) x + k ^ 2 * a x * (extBox3 hL ua x) ^ 2) -
      k ^ 2 * a x * ((extBox3 hL ua x - weakHelmLiftC L k g x) *
        (extBox3 hL ua x + weakHelmLiftC L k g x)) := by ring
  rw [hsplit]
  have ht1 := abs_westerveltNonlin_add_quad_le (k := k) hMa hr h2Mr (ha_b x hx) hua_x
  have ht2 : |k ^ 2 * a x * ((extBox3 hL ua x - weakHelmLiftC L k g x) *
        (extBox3 hL ua x + weakHelmLiftC L k g x))| ≤
      k ^ 2 * (4 * helmGreenSupConst L k * k ^ 2 * M_a ^ 2) * (2 * r) ^ 3 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg k)]
    have hsum : |extBox3 hL ua x + weakHelmLiftC L k g x| ≤ 4 * r :=
      (abs_add_le _ _).trans (by linarith)
    have hG_nn := helmGreenSupConst_nonneg L hk.1.le
    have h1 : k ^ 2 * |a x| ≤ k ^ 2 * M_a := mul_le_mul_of_nonneg_left (ha_b x hx) (sq_nonneg k)
    have h2 : |extBox3 hL ua x - weakHelmLiftC L k g x| *
          |extBox3 hL ua x + weakHelmLiftC L k g x| ≤
        (2 * helmGreenSupConst L k * k ^ 2 * M_a * (2 * r) ^ 2) * (4 * r) :=
      mul_le_mul hua0_x hsum (abs_nonneg _) (by positivity)
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith [show k ^ 2 * M_a *
        (2 * helmGreenSupConst L k * k ^ 2 * M_a * (2 * r) ^ 2 * (4 * r)) =
      k ^ 2 * (4 * helmGreenSupConst L k * k ^ 2 * M_a ^ 2) * (2 * r) ^ 3 by ring]
  exact (abs_sub _ _).trans (by linarith)

/-- Pointwise `O(k² r³)` difference residual bound for `F_W(k, a, u_a) - F_W(k, b, u_b)`. -/
theorem westerveltNonlin_diff_linearization_err_le
    {L M_a k r : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a) (hr : 0 ≤ r)
    {a b : R3 → ℝ} (ha_c : Continuous a) (hb_c : Continuous b)
    (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a) (hb_b : ∀ x ∈ closedBox3 L, |b x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k)
    (hgr : ‖weakHelmLiftCB hL hk g hg‖ ≤ r) (hrR : r ≤ westerveltRadius L M_a k)
    {x : R3} (hx : x ∈ closedBox3 L) :
    let ua := weakWesterveltSolC hL hk hMa ha_c ha_b hg hsm
    let ub := weakWesterveltSolC hL hk hMa hb_c hb_b hg hsm
    |(westerveltNonlin k a (extBox3 hL ua) x - westerveltNonlin k b (extBox3 hL ub) x) -
        (-(k ^ 2 * (a x - b x) * (weakHelmLiftC L k g x) ^ 2))| ≤
      k ^ 2 * westErrConst L M_a k * (2 * r) ^ 3 := by
  intro ua ub
  have h1 := west_single_linearization_err_le hL hk hMa hr ha_c ha_b hg hsm hgr hrR hx
  have h2 := west_single_linearization_err_le hL hk hMa hr hb_c hb_b hg hsm hgr hrR hx
  have hrew : (westerveltNonlin k a (extBox3 hL ua) x - westerveltNonlin k b (extBox3 hL ub) x) -
        (-(k ^ 2 * (a x - b x) * (weakHelmLiftC L k g x) ^ 2)) =
      (westerveltNonlin k a (extBox3 hL ua) x + k ^ 2 * a x * (weakHelmLiftC L k g x) ^ 2) -
      (westerveltNonlin k b (extBox3 hL ub) x + k ^ 2 * b x * (weakHelmLiftC L k g x) ^ 2) := by
    ring
  rw [hrew]
  unfold westErrConst
  exact (abs_sub _ _).trans (by linarith)

private lemma west_helmOpR_smul_sum_eq_zero {L k ε : ℝ} {m : ℕ}
    {f : Fin m → R3 → ℝ} (hf_cd : ∀ i : Fin m, ContDiff ℝ 2 (f i))
    (hf_helm : ∀ i : Fin m, ∀ x ∈ closedBox3 L, helmOpR k (f i) x = 0)
    (S : Finset (Fin m)) {y : R3} (hy : y ∈ closedBox3 L) :
    helmOpR k (fun x => ε * ∑ i ∈ S, f i x) y = 0 := by
  have hdir : ∀ d : Fin 3, dirDerivR b3 d (dirDerivR b3 d (fun x => ε * ∑ i ∈ S, f i x)) y =
      ε * ∑ i ∈ S, dirDerivR b3 d (dirDerivR b3 d (f i)) y := fun d => by
    have hd1 : dirDerivR b3 d (fun x => ε * ∑ i ∈ S, f i x) =
        fun z => ε * ∑ i ∈ S, dirDerivR b3 d (f i) z := by
      ext z; unfold dirDerivR
      have hfd : HasFDerivAt (fun x => ε * ∑ i ∈ S, f i x)
          (ε • ∑ i ∈ S, fderiv ℝ (f i) z) z :=
        (HasFDerivAt.fun_sum fun i _ =>
          ((hf_cd i).differentiable (by norm_num) z).hasFDerivAt).const_mul ε
      rw [hfd.fderiv]; simp [sum_apply]
    rw [hd1]
    have hfd2 : HasFDerivAt (fun z => ε * ∑ i ∈ S, dirDerivR b3 d (f i) z)
        (ε • ∑ i ∈ S, fderiv ℝ (dirDerivR b3 d (f i)) y) y := by
      have hcd1 : ∀ i, ContDiff ℝ 1 (dirDerivR b3 d (f i)) := fun i => by
        unfold dirDerivR
        exact (ContinuousLinearMap.apply ℝ ℝ (b3 d)).contDiff.comp
          ((hf_cd i).fderiv_right (by norm_num))
      exact (HasFDerivAt.fun_sum fun i (_ : i ∈ S) =>
        ((hcd1 i).differentiable (by norm_num) y).hasFDerivAt).const_mul ε
    change (fderiv ℝ (fun z => ε * ∑ i ∈ S, dirDerivR b3 d (f i) z) y) (b3 d) = _
    rw [hfd2.fderiv]; simp [sum_apply, dirDerivR]
  unfold helmOpR laplacianR
  simp_rw [hdir, ← Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := S)]
  have hcomb : ε * ∑ i ∈ S, ∑ d : Fin 3, dirDerivR b3 d (dirDerivR b3 d (f i)) y +
      k ^ 2 * (ε * ∑ i ∈ S, f i y) =
      ε * ∑ i ∈ S, helmOpR k (f i) y := by
    unfold helmOpR laplacianR
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hcomb, Finset.sum_eq_zero fun i _ => hf_helm i y hy, mul_zero]

/-- **2nd-Order Higher-Order Linearization Bound for 3D Westervelt with Exact `k²` Cancellation:**
Dividing the 4-subset (`S ⊆ Fin 2`) alternating DtN difference by `2 k² ε²` cancels `k²`
identically from the linearization residual and gains `1 / k²` on the measurement error:
`|∫_{Q_L} (a - b) f₀ (f₁ f₂)| ≤ (2 / (k² ε²)) δ + 2 L³ B westErrConst(L, M_a, k) (4 B)³ ε`! -/
theorem westervelt_second_order_linearization_bound
    {L M_a k B ε δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMa : 0 ≤ M_a) (hB : 0 ≤ B) (hε : 0 < ε) (_hδ : 0 ≤ δ)
    {a b : R3 → ℝ} (ha_c : Continuous a) (hb_c : Continuous b)
    (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a) (hb_b : ∀ x ∈ closedBox3 L, |b x| ≤ M_a)
    {f₀ : R3 → ℝ} (hf₀_cd : ContDiff ℝ 2 f₀)
    (hf₀_helm : ∀ x ∈ closedBox3 L, helmOpR k f₀ x = 0)
    (hf₀_b : ∀ x ∈ closedBox3 L, |f₀ x| ≤ B)
    {f : Fin 2 → R3 → ℝ} (hf_cd : ∀ i : Fin 2, ContDiff ℝ 2 (f i))
    (hf_helm : ∀ i : Fin 2, ∀ x ∈ closedBox3 L, helmOpR k (f i) x = 0)
    (hf_b : ∀ i : Fin 2, ∀ x ∈ closedBox3 L, |f i x| ≤ B)
    (hsmall_eps : ε * 2 * B ≤ westerveltRadius L M_a k)
    (hDtN : ∀ (S : Finset (Fin 2)),
      let gS : R3 → ℝ := fun x => ε * ∑ i ∈ S, f i x
      have hgS : ContDiff ℝ 2 gS := contDiff_const.mul (ContDiff.sum fun i _ => hf_cd i)
      have hS_sm : ‖weakHelmLiftCB hL hk gS hgS‖ ≤ westerveltRadius L M_a k := by
        rw [ContinuousMap.norm_le _ (westerveltRadius_pos hMa hk.1.le).le]
        intro x
        change |weakHelmLiftC L k gS x.1| ≤ _
        rw [weakHelmLiftC_eq_of_helmholtz
          (fun y hy => west_helmOpR_smul_sum_eq_zero hf_cd hf_helm S hy) x.1]
        rw [abs_mul, abs_of_pos hε]
        have hsum_le : |∑ i ∈ S, f i x.1| ≤ 2 * B := by
          calc |∑ i ∈ S, f i x.1|
              ≤ ∑ i ∈ S, |f i x.1| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i ∈ S, B := Finset.sum_le_sum fun i _ => hf_b i x.1 x.2
            _ = (S.card : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 2 * B := mul_le_mul_of_nonneg_right
                (by exact_mod_cast (by simpa using Finset.card_le_univ S : S.card ≤ 2)) hB
        calc ε * |∑ i ∈ S, f i x.1| ≤ ε * (2 * B) := mul_le_mul_of_nonneg_left hsum_le hε.le
          _ = ε * 2 * B := by ring
          _ ≤ westerveltRadius L M_a k := hsmall_eps
      |weakWesterveltDtN hL hk hMa ha_c ha_b hgS hS_sm
          (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num))) -
        weakWesterveltDtN hL hk hMa hb_c hb_b hgS hS_sm
          (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num)))| ≤ δ) :
    |∫ x in boxSetND b3 L, (a x - b x) * f₀ x * ∏ i : Fin 2, f i x| ≤
      (2 / (k ^ 2 * ε ^ 2)) * δ +
        2 * (L ^ 3 * B * westErrConst L M_a k * (4 * B) ^ 3) * ε := by
  have hhelmS : ∀ (S : Finset (Fin 2)), ∀ y ∈ closedBox3 L,
      helmOpR k (fun x => ε * ∑ i ∈ S, f i x) y = 0 :=
    fun S _ hy => west_helmOpR_smul_sum_eq_zero hf_cd hf_helm S hy
  have hgS_cd : ∀ S : Finset (Fin 2), ContDiff ℝ 2 (fun x => ε * ∑ i ∈ S, f i x) :=
    fun S => contDiff_const.mul (ContDiff.sum fun i _ => hf_cd i)
  have hS_norm : ∀ S : Finset (Fin 2),
      ‖weakHelmLiftCB hL hk (fun x => ε * ∑ i ∈ S, f i x) (hgS_cd S)‖ ≤ ε * 2 * B := by
    intro S
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    change |weakHelmLiftC L k (fun w => ε * ∑ i ∈ S, f i w) x.1| ≤ _
    rw [weakHelmLiftC_eq_of_helmholtz (hhelmS S) x.1, abs_mul, abs_of_pos hε]
    have hsum_le : |∑ i ∈ S, f i x.1| ≤ 2 * B := by
      calc |∑ i ∈ S, f i x.1|
          ≤ ∑ i ∈ S, |f i x.1| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ S, B := Finset.sum_le_sum fun i _ => hf_b i x.1 x.2
        _ = (S.card : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * B := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (by simpa using Finset.card_le_univ S : S.card ≤ 2)) hB
    calc ε * |∑ i ∈ S, f i x.1| ≤ ε * (2 * B) := mul_le_mul_of_nonneg_left hsum_le hε.le
      _ = ε * 2 * B := by ring
  have hS_sm : ∀ S : Finset (Fin 2),
      ‖weakHelmLiftCB hL hk (fun x => ε * ∑ i ∈ S, f i x) (hgS_cd S)‖ ≤
        westerveltRadius L M_a k := fun S => (hS_norm S).trans hsmall_eps
  set errS : Finset (Fin 2) → ℝ := fun S =>
    let ua := weakWesterveltSolC hL hk hMa ha_c ha_b (hgS_cd S) (hS_sm S)
    let ub := weakWesterveltSolC hL hk hMa hb_c hb_b (hgS_cd S) (hS_sm S)
    ∫ x in boxSetND b3 L,
      ((westerveltNonlinExt hL k ha_c ua x - westerveltNonlinExt hL k hb_c ub x) -
        (-(k ^ 2 * (a x - b x) * (ε * ∑ i ∈ S, f i x) ^ 2))) * f₀ x
  set mainS : Finset (Fin 2) → ℝ := fun S =>
    ∫ x in boxSetND b3 L, (-(k ^ 2 * (a x - b x) * (ε * ∑ i ∈ S, f i x) ^ 2)) * f₀ x
  have hvol_box : (volume (boxSetND b3 L)).toReal = L ^ 3 := by
    rw [volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity)]
  have hX : MeasurableSet (boxSetND b3 L) := measurableSet_boxSetND b3 L
  have hDtN_eq : ∀ S : Finset (Fin 2),
      weakWesterveltDtN hL hk hMa ha_c ha_b (hgS_cd S) (hS_sm S)
          (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num))) -
        weakWesterveltDtN hL hk hMa hb_c hb_b (hgS_cd S) (hS_sm S)
          (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num))) =
      mainS S + errS S := fun S => by
    rw [weakWesterveltDtN_helmholtz_test_eq hL hk hMa ha_c ha_b (hgS_cd S) hf₀_cd hf₀_helm
        (hS_sm S),
      weakWesterveltDtN_helmholtz_test_eq hL hk hMa hb_c hb_b (hgS_cd S) hf₀_cd hf₀_helm
        (hS_sm S)]
    dsimp only [mainS, errS]
    set ua := weakWesterveltSolC hL hk hMa ha_c ha_b (hgS_cd S) (hS_sm S)
    set ub := weakWesterveltSolC hL hk hMa hb_c hb_b (hgS_cd S) (hS_sm S)
    have hca := continuous_westerveltNonlinExt_sol hL hk hMa ha_c ha_b (hgS_cd S) (hS_sm S)
    have hcb := continuous_westerveltNonlinExt_sol hL hk hMa hb_c hb_b (hgS_cd S) (hS_sm S)
    have hi1 : IntegrableOn (fun x => westerveltNonlinExt hL k ha_c ua x * f₀ x)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L (hca.mul hf₀_cd.continuous)
    have hi2 : IntegrableOn (fun x => westerveltNonlinExt hL k hb_c ub x * f₀ x)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L (hcb.mul hf₀_cd.continuous)
    have hi_m : IntegrableOn
        (fun x => (-(k ^ 2 * (a x - b x) * (ε * ∑ i ∈ S, f i x) ^ 2)) * f₀ x)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L
        ((((continuous_const.mul (ha_c.sub hb_c)).mul ((hgS_cd S).continuous.pow 2)).neg).mul
          hf₀_cd.continuous)
    have hi_e : IntegrableOn
        (fun x => ((westerveltNonlinExt hL k ha_c ua x - westerveltNonlinExt hL k hb_c ub x) -
          (-(k ^ 2 * (a x - b x) * (ε * ∑ i ∈ S, f i x) ^ 2))) * f₀ x)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L
        (((hca.sub hcb).sub
          (((continuous_const.mul (ha_c.sub hb_c)).mul ((hgS_cd S).continuous.pow 2)).neg)).mul
          hf₀_cd.continuous)
    have heq1 : ∫ x in boxSetND b3 L, westerveltNonlin k a (extBox3 hL ua) x * f₀ x =
        ∫ x in boxSetND b3 L, westerveltNonlinExt hL k ha_c ua x * f₀ x :=
      setIntegral_congr_fun hX fun x hx => by
        rw [westerveltNonlinExt_eq_on hL k ha_c ua (boxSetND_subset_closedBox3 L hx)]
    have heq2 : ∫ x in boxSetND b3 L, westerveltNonlin k b (extBox3 hL ub) x * f₀ x =
        ∫ x in boxSetND b3 L, westerveltNonlinExt hL k hb_c ub x * f₀ x :=
      setIntegral_congr_fun hX fun x hx => by
        rw [westerveltNonlinExt_eq_on hL k hb_c ub (boxSetND_subset_closedBox3 L hx)]
    rw [heq1, heq2]
    have hcancel :
        ((⟪h1GradLp L (weakHelmLiftH1 hL k (fun x => ε * ∑ i ∈ S, f i x) (hgS_cd S)),
              h1GradLp L (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num)))⟫_ℝ -
            k ^ 2 * ⟪h1ValLp L (weakHelmLiftH1 hL k (fun x => ε * ∑ i ∈ S, f i x) (hgS_cd S)),
              h1ValLp L (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num)))⟫_ℝ) +
          ∫ x in boxSetND b3 L, westerveltNonlinExt hL k ha_c ua x * f₀ x) -
        ((⟪h1GradLp L (weakHelmLiftH1 hL k (fun x => ε * ∑ i ∈ S, f i x) (hgS_cd S)),
              h1GradLp L (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num)))⟫_ℝ -
            k ^ 2 * ⟪h1ValLp L (weakHelmLiftH1 hL k (fun x => ε * ∑ i ∈ S, f i x) (hgS_cd S)),
              h1ValLp L (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num)))⟫_ℝ) +
          ∫ x in boxSetND b3 L, westerveltNonlinExt hL k hb_c ub x * f₀ x) =
        (∫ x in boxSetND b3 L, westerveltNonlinExt hL k ha_c ua x * f₀ x) -
        (∫ x in boxSetND b3 L, westerveltNonlinExt hL k hb_c ub x * f₀ x) := by ring
    rw [hcancel, ← integral_sub hi1 hi2, ← integral_add hi_m hi_e]
    refine setIntegral_congr_fun hX fun x _ => by ring
  have herr_bd : ∀ S : Finset (Fin 2),
      |errS S| ≤ k ^ 2 * L ^ 3 * B * westErrConst L M_a k * (4 * B) ^ 3 * ε ^ 3 := fun S => by
    dsimp only [errS]
    set ua := weakWesterveltSolC hL hk hMa ha_c ha_b (hgS_cd S) (hS_sm S)
    set ub := weakWesterveltSolC hL hk hMa hb_c hb_b (hgS_cd S) (hS_sm S)
    have hca := continuous_westerveltNonlinExt_sol hL hk hMa ha_c ha_b (hgS_cd S) (hS_sm S)
    have hcb := continuous_westerveltNonlinExt_sol hL hk hMa hb_c hb_b (hgS_cd S) (hS_sm S)
    have hpt : ∀ x ∈ boxSetND b3 L,
        |((westerveltNonlinExt hL k ha_c ua x - westerveltNonlinExt hL k hb_c ub x) -
            (-(k ^ 2 * (a x - b x) * (ε * ∑ i ∈ S, f i x) ^ 2))) * f₀ x| ≤
          k ^ 2 * B * westErrConst L M_a k * (4 * B) ^ 3 * ε ^ 3 := fun x hx => by
      have hxcl := boxSetND_subset_closedBox3 L hx
      rw [westerveltNonlinExt_eq_on hL k ha_c ua hxcl, westerveltNonlinExt_eq_on hL k hb_c ub hxcl]
      have hres := westerveltNonlin_diff_linearization_err_le hL hk hMa (by positivity)
        ha_c hb_c ha_b hb_b (hgS_cd S) (hS_sm S) (hS_norm S) hsmall_eps hxcl
      dsimp only at hres
      rw [weakHelmLiftC_eq_of_helmholtz (hhelmS S) x] at hres
      rw [abs_mul]
      have hpow : (2 * (ε * 2 * B)) ^ 3 = (4 * B) ^ 3 * ε ^ 3 := by ring
      calc _ ≤ (k ^ 2 * westErrConst L M_a k * (2 * (ε * 2 * B)) ^ 3) * B :=
            mul_le_mul hres (hf₀_b x hxcl) (abs_nonneg _)
              (mul_nonneg (mul_nonneg (sq_nonneg k) (westErrConst_nonneg hk.1.le)) (by positivity))
        _ = k ^ 2 * B * westErrConst L M_a k * ((2 * (ε * 2 * B)) ^ 3) := by ring
        _ = _ := by rw [hpow]; ring
    have hi_e : IntegrableOn
        (fun x => |((westerveltNonlinExt hL k ha_c ua x - westerveltNonlinExt hL k hb_c ub x) -
            (-(k ^ 2 * (a x - b x) * (ε * ∑ i ∈ S, f i x) ^ 2))) * f₀ x|)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L
        ((((hca.sub hcb).sub
          (((continuous_const.mul (ha_c.sub hb_c)).mul ((hgS_cd S).continuous.pow 2)).neg)).mul
          hf₀_cd.continuous).abs)
    calc |∫ x in boxSetND b3 L, _|
        ≤ ∫ x in boxSetND b3 L, |_ * f₀ x| := abs_integral_le_integral_abs
      _ ≤ ∫ _x in boxSetND b3 L, k ^ 2 * B * westErrConst L M_a k * (4 * B) ^ 3 * ε ^ 3 :=
          setIntegral_mono_on hi_e (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
            hX hpt
      _ = k ^ 2 * L ^ 3 * B * westErrConst L M_a k * (4 * B) ^ 3 * ε ^ 3 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, hvol_box]; ring
  have hmain_alt : ∑ S : Finset (Fin 2), (-1 : ℝ) ^ (2 - S.card) * mainS S =
      -(2 * k ^ 2 * ε ^ 2) *
        ∫ x in boxSetND b3 L, (a x - b x) * f₀ x * ∏ i : Fin 2, f i x := by
    have hpull : ∑ S : Finset (Fin 2), (-1 : ℝ) ^ (2 - S.card) * mainS S =
        ∫ x in boxSetND b3 L,
          ∑ S : Finset (Fin 2), (-1 : ℝ) ^ (2 - S.card) *
            ((-(k ^ 2 * (a x - b x) * (ε * ∑ i ∈ S, f i x) ^ 2)) * f₀ x) := by
      simp_rw [mainS, ← integral_const_mul]
      rw [← sl_integral_finset_sum]
      intro S _
      exact integrableOn_boxSetND_of_continuousR b3 L
        (continuous_const.mul ((((continuous_const.mul (ha_c.sub hb_c)).mul
          ((hgS_cd S).continuous.pow 2)).neg).mul hf₀_cd.continuous))
    rw [hpull, ← integral_const_mul]
    refine setIntegral_congr_fun hX fun x _ => ?_
    have hinc := fin_inclusion_exclusion_pow 2 (fun i => f i x)
    have hfac2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hfac2] at hinc
    have hfactor : ∑ S : Finset (Fin 2), (-1 : ℝ) ^ (2 - S.card) *
          ((-(k ^ 2 * (a x - b x) * (ε * ∑ i ∈ S, f i x) ^ 2)) * f₀ x) =
        (-(k ^ 2 * (a x - b x) * f₀ x * ε ^ 2)) *
          ∑ S : Finset (Fin 2), (-1 : ℝ) ^ (2 - S.card) * (∑ i ∈ S, f i x) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by rw [mul_pow]; ring
    rw [hfactor, hinc]; ring
  have hcomb_alt :
      -(2 * k ^ 2 * ε ^ 2) *
        ∫ x in boxSetND b3 L, (a x - b x) * f₀ x * ∏ i : Fin 2, f i x =
      (∑ S : Finset (Fin 2), (-1 : ℝ) ^ (2 - S.card) *
        (weakWesterveltDtN hL hk hMa ha_c ha_b (hgS_cd S) (hS_sm S)
            (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num))) -
          weakWesterveltDtN hL hk hMa hb_c hb_b (hgS_cd S) (hS_sm S)
            (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num))))) -
      (∑ S : Finset (Fin 2), (-1 : ℝ) ^ (2 - S.card) * errS S) := by
    rw [← hmain_alt, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => by rw [hDtN_eq S]; ring
  have hcard_pow : ((Finset.univ : Finset (Finset (Fin 2))).card : ℝ) = 4 := by
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]; norm_num
  have hsum_dtn : |∑ S : Finset (Fin 2), (-1 : ℝ) ^ (2 - S.card) *
        (weakWesterveltDtN hL hk hMa ha_c ha_b (hgS_cd S) (hS_sm S)
            (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num))) -
          weakWesterveltDtN hL hk hMa hb_c hb_b (hgS_cd S) (hS_sm S)
            (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num))))| ≤ 4 * δ := by
    calc _ ≤ ∑ S : Finset (Fin 2), |(-1 : ℝ) ^ (2 - S.card) * _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S : Finset (Fin 2), δ := Finset.sum_le_sum fun S _ => by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hDtN S
      _ = 4 * δ := by rw [Finset.sum_const, nsmul_eq_mul, hcard_pow]
  have hsum_err : |∑ S : Finset (Fin 2), (-1 : ℝ) ^ (2 - S.card) * errS S| ≤
      4 * (k ^ 2 * L ^ 3 * B * westErrConst L M_a k * (4 * B) ^ 3 * ε ^ 3) := by
    calc _ ≤ ∑ S : Finset (Fin 2), |(-1 : ℝ) ^ (2 - S.card) * errS S| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S : Finset (Fin 2),
            k ^ 2 * L ^ 3 * B * westErrConst L M_a k * (4 * B) ^ 3 * ε ^ 3 :=
          Finset.sum_le_sum fun S _ => by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact herr_bd S
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard_pow]
  have hfac_pos : 0 < 2 * k ^ 2 * ε ^ 2 := by have := hk.1; positivity
  have htot : (2 * k ^ 2 * ε ^ 2) *
        |∫ x in boxSetND b3 L, (a x - b x) * f₀ x * ∏ i : Fin 2, f i x| ≤
      4 * δ + 4 * (k ^ 2 * L ^ 3 * B * westErrConst L M_a k * (4 * B) ^ 3 * ε ^ 3) := by
    have habs : (2 * k ^ 2 * ε ^ 2) *
          |∫ x in boxSetND b3 L, (a x - b x) * f₀ x * ∏ i : Fin 2, f i x| =
        |-(2 * k ^ 2 * ε ^ 2) *
          ∫ x in boxSetND b3 L, (a x - b x) * f₀ x * ∏ i : Fin 2, f i x| := by
      rw [abs_mul, abs_neg, abs_of_pos hfac_pos]
    rw [habs, hcomb_alt]
    exact (abs_sub _ _).trans (add_le_add hsum_dtn hsum_err)
  have hdiv := (le_div_iff₀' hfac_pos).mpr htot
  refine hdiv.trans_eq ?_
  have hk_ne : k ≠ 0 := hk.1.ne'
  have hε_ne : ε ≠ 0 := hε.ne'
  field_simp [hk_ne, hε_ne]
  ring

/-! ### Section 3: Full-Data Westervelt Fourier Probes (Regimes A & B) and Headline Theorem 1
(`westervelt_increasing_stability_3D`) -/

private lemma west_rpow_seven_mul_exp_neg_div_8_le {t : ℝ} (ht : 0 < t) :
    t ^ 7 * Real.exp (-t / 8) ≤ 10569646080 := by
  have h7 := Real.pow_div_factorial_le_exp (t / 8) (by positivity) 7
  have hlb : t ^ 7 / 10569646080 ≤ Real.exp (t / 8) := by
    have hrew : (t / 8) ^ 7 / (Nat.factorial 7 : ℝ) = t ^ 7 / 10569646080 := by
      norm_num [Nat.factorial]; ring
    linarith
  have hneg : Real.exp (-t / 8) = (Real.exp (t / 8))⁻¹ := by
    rw [show (-t / 8 : ℝ) = -(t / 8) by ring, Real.exp_neg]
  rw [hneg]
  have hinv := inv_anti₀ (by positivity : 0 < t ^ 7 / 10569646080) hlb
  rw [inv_div] at hinv
  calc t ^ 7 * (Real.exp (t / 8))⁻¹
      ≤ t ^ 7 * (10569646080 / t ^ 7) := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 10569646080 := mul_div_cancel₀ _ (pow_pos ht 7).ne'

/-- Unified full-data Westervelt Fourier bound from any 3-tuple of Helmholtz exponential probes
summing to `ξ` with vanishing evanescent sum `∑ bv j = 0`. -/
theorem west_fourier_bound_of_decomp
    {L M_a k B Λ ε δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMa : 0 ≤ M_a) (hB1 : 1 ≤ B) (hΛ : 0 ≤ Λ) (hε : 0 < ε) (hδ : 0 ≤ δ)
    {a b : R3 → ℝ} (ha_c : Continuous a) (hb_c : Continuous b)
    (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a) (hb_b : ∀ x ∈ closedBox3 L, |b x| ≤ M_a)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k),
      |weakWesterveltDtN hL hk hMa ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakWesterveltDtN hL hk hMa hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    (ξ : R3) (av bv : Fin 3 → R3)
    (hsum_a : ∑ j : Fin 3, av j = ξ)
    (hsum_b : ∑ j : Fin 3, bv j = 0)
    (horth : ∀ j : Fin 3, ⟪av j, bv j⟫_ℝ = 0)
    (hhelm_norm : ∀ j : Fin 3, ‖av j‖ ^ 2 - ‖bv j‖ ^ 2 = k ^ 2)
    (hexp_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, Real.exp ⟪bv j, x⟫_ℝ ≤ B)
    (hgrad0 : 2 * (‖av 0‖ ^ 2 + ‖bv 0‖ ^ 2) ≤ Λ ^ 2)
    (hsmall_eps : ε * 2 * B ≤ westerveltRadius L M_a k) :
    let H : ℝ := Real.sqrt (L ^ 3) * (1 + Λ) * B
    ‖boxFourier3D L (fun x => a x - b x) (-ξ)‖ ≤
      8 * ((2 / (k ^ 2 * ε ^ 2)) * (δ * H) +
        2 * (L ^ 3 * B * westErrConst L M_a k * (4 * B) ^ 3) * ε) := by
  intro H
  have hB0 : 0 ≤ B := by linarith
  have hprobe_cd : ∀ (j : Fin 3) (s : Bool), ContDiff ℝ 2 (helmExpProbe (av j) (bv j) s) :=
    fun j s => by
      cases s
      · exact contDiff_harmSinExp _ _
      · exact contDiff_harmCosExp _ _
  have hprobe_helm : ∀ (j : Fin 3) (s : Bool), ∀ x ∈ closedBox3 L,
      helmOpR k (helmExpProbe (av j) (bv j) s) x = 0 := fun j s x _ => by
    cases s
    · exact helmOpR_harmSinExp_eq_zero (horth j) (hhelm_norm j) x
    · exact helmOpR_harmCosExp_eq_zero (horth j) (hhelm_norm j) x
  have hprobe_b : ∀ (j : Fin 3) (s : Bool), ∀ x ∈ closedBox3 L,
      |helmExpProbe (av j) (bv j) s x| ≤ B := fun j s x hx => by
    cases s
    · unfold helmExpProbe harmSinExp
      simp only [Bool.false_eq_true, ↓reduceIte, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact ((mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le).trans_eq
        (mul_one _)).trans (hexp_b j x hx)
    · unfold helmExpProbe harmCosExp
      simp only [↓reduceIte, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact ((mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le).trans_eq
        (mul_one _)).trans (hexp_b j x hx)
  have hH1_0 : ∀ s : Bool,
      ‖embH1 L hL (helmExpProbe (av 0) (bv 0) s) ((hprobe_cd 0 s).of_le (by norm_num))‖ ≤ H := by
    intro s
    have hgrad_pt : ∀ x ∈ closedBox3 L,
        ∑ d : Fin 3, (gradVec (helmExpProbe (av 0) (bv 0) s) x d) ^ 2 ≤ Λ ^ 2 * B ^ 2 := by
      intro x hx
      have hc2 : (harmCosExp (av 0) (bv 0) x) ^ 2 ≤ B ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hprobe_b 0 true x hx) 2
        simpa [helmExpProbe, sq_abs] using h
      have hs2 : (harmSinExp (av 0) (bv 0) x) ^ 2 ≤ B ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hprobe_b 0 false x hx) 2
        simpa [helmExpProbe, sq_abs] using h
      have hsq_d : ∀ d : Fin 3,
          (gradVec (helmExpProbe (av 0) (bv 0) s) x d) ^ 2 ≤
            2 * (bv 0 d ^ 2 + av 0 d ^ 2) * B ^ 2 := fun d => by
        have hgd : gradVec (helmExpProbe (av 0) (bv 0) s) x d =
            dirDerivR b3 d (helmExpProbe (av 0) (bv 0) s) x := by
          simp [gradVec, dirDerivR, b3, EuclideanSpace.basisFun_apply]
        rw [hgd]
        cases s
        · change (dirDerivR b3 d (harmSinExp (av 0) (bv 0)) x) ^ 2 ≤ _
          rw [dirDerivR_harmSinExp]
          have h1 : (bv 0 d * harmSinExp (av 0) (bv 0) x +
              av 0 d * harmCosExp (av 0) (bv 0) x) ^ 2 ≤
              2 * ((bv 0 d * harmSinExp (av 0) (bv 0) x) ^ 2 +
                (av 0 d * harmCosExp (av 0) (bv 0) x) ^ 2) := by
            nlinarith [sq_nonneg (bv 0 d * harmSinExp (av 0) (bv 0) x -
              av 0 d * harmCosExp (av 0) (bv 0) x)]
          have h2 : (bv 0 d * harmSinExp (av 0) (bv 0) x) ^ 2 ≤ bv 0 d ^ 2 * B ^ 2 := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_left hs2 (sq_nonneg _)
          have h3 : (av 0 d * harmCosExp (av 0) (bv 0) x) ^ 2 ≤ av 0 d ^ 2 * B ^ 2 := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_left hc2 (sq_nonneg _)
          linarith
        · change (dirDerivR b3 d (harmCosExp (av 0) (bv 0)) x) ^ 2 ≤ _
          rw [dirDerivR_harmCosExp]
          have h1 : (bv 0 d * harmCosExp (av 0) (bv 0) x -
              av 0 d * harmSinExp (av 0) (bv 0) x) ^ 2 ≤
              2 * ((bv 0 d * harmCosExp (av 0) (bv 0) x) ^ 2 +
                (av 0 d * harmSinExp (av 0) (bv 0) x) ^ 2) := by
            nlinarith [sq_nonneg (bv 0 d * harmCosExp (av 0) (bv 0) x +
              av 0 d * harmSinExp (av 0) (bv 0) x)]
          have h2 : (bv 0 d * harmCosExp (av 0) (bv 0) x) ^ 2 ≤ bv 0 d ^ 2 * B ^ 2 := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_left hc2 (sq_nonneg _)
          have h3 : (av 0 d * harmSinExp (av 0) (bv 0) x) ^ 2 ≤ av 0 d ^ 2 * B ^ 2 := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_left hs2 (sq_nonneg _)
          linarith
      calc ∑ d : Fin 3, (gradVec (helmExpProbe (av 0) (bv 0) s) x d) ^ 2
          ≤ ∑ d : Fin 3, 2 * (bv 0 d ^ 2 + av 0 d ^ 2) * B ^ 2 :=
            Finset.sum_le_sum fun d _ => hsq_d d
        _ = 2 * ((∑ d : Fin 3, av 0 d ^ 2) + (∑ d : Fin 3, bv 0 d ^ 2)) * B ^ 2 := by
            rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]; ring
        _ = 2 * (‖av 0‖ ^ 2 + ‖bv 0‖ ^ 2) * B ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq (av 0), EuclideanSpace.norm_sq_eq (bv 0)]
            simp only [Real.norm_eq_abs, sq_abs]
        _ ≤ Λ ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_right hgrad0 (sq_nonneg B)
    have hvol : (volume (boxSetND b3 L)).toReal = L ^ 3 := by
      rw [volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity)]
    have hval_sq : h1ValNormSq L (embH1 L hL (helmExpProbe (av 0) (bv 0) s)
        ((hprobe_cd 0 s).of_le (by norm_num))) ≤ L ^ 3 * B ^ 2 := by
      rw [h1ValNormSq_embH1 hL ((hprobe_cd 0 s).of_le (by norm_num))]
      calc ∫ x in boxSetND b3 L, (helmExpProbe (av 0) (bv 0) s x) ^ 2
          ≤ ∫ _x in boxSetND b3 L, B ^ 2 := by
            refine setIntegral_mono_on
              (integrableOn_boxSetND_of_continuousR b3 L ((hprobe_cd 0 s).continuous.pow 2))
              (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
              (measurableSet_boxSetND b3 L) fun x hx => ?_
            have h := pow_le_pow_left₀ (abs_nonneg _)
              (hprobe_b 0 s x (boxSetND_subset_closedBox3 L hx)) 2
            rwa [sq_abs] at h
        _ = L ^ 3 * B ^ 2 := by rw [setIntegral_const, smul_eq_mul, Measure.real, hvol]
    have hgrad_sq : h1GradNormSq L (embH1 L hL (helmExpProbe (av 0) (bv 0) s)
        ((hprobe_cd 0 s).of_le (by norm_num))) ≤ L ^ 3 * Λ ^ 2 * B ^ 2 := by
      rw [h1GradNormSq_embH1 hL ((hprobe_cd 0 s).of_le (by norm_num))]
      have hcont_g : Continuous (fun x => ∑ d : Fin 3,
          (gradVec (helmExpProbe (av 0) (bv 0) s) x d) ^ 2) := by
        refine sl_cont_finset_sum Finset.univ fun d _ => ?_
        have hgd : ∀ x : R3, gradVec (helmExpProbe (av 0) (bv 0) s) x d =
            dirDerivR b3 d (helmExpProbe (av 0) (bv 0) s) x := fun x => by
          simp [gradVec, dirDerivR, b3, EuclideanSpace.basisFun_apply]
        simp_rw [hgd]
        exact (continuous_dirDerivR b3 d ((hprobe_cd 0 s).of_le (by norm_num))).pow 2
      calc ∫ x in boxSetND b3 L, ∑ d : Fin 3, (gradVec (helmExpProbe (av 0) (bv 0) s) x d) ^ 2
          ≤ ∫ _x in boxSetND b3 L, Λ ^ 2 * B ^ 2 :=
            setIntegral_mono_on (integrableOn_boxSetND_of_continuousR b3 L hcont_g)
              (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
              (measurableSet_boxSetND b3 L) fun x hx => hgrad_pt x (boxSetND_subset_closedBox3 L hx)
        _ = L ^ 3 * Λ ^ 2 * B ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, hvol]; ring
    have htot_sq : ‖embH1 L hL (helmExpProbe (av 0) (bv 0) s)
        ((hprobe_cd 0 s).of_le (by norm_num))‖ ^ 2 ≤ H ^ 2 := by
      rw [h1_norm_sq_eq L _]
      have hH2 : H ^ 2 = L ^ 3 * (1 + Λ) ^ 2 * B ^ 2 := by
        dsimp only [H]
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      rw [hH2]
      nlinarith [sq_nonneg B, pow_pos hL 3]
    have hH_nn : 0 ≤ H := by dsimp only [H]; positivity
    calc ‖embH1 L hL (helmExpProbe (av 0) (bv 0) s) ((hprobe_cd 0 s).of_le (by norm_num))‖
        = Real.sqrt (‖embH1 L hL (helmExpProbe (av 0) (bv 0) s)
            ((hprobe_cd 0 s).of_le (by norm_num))‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (H ^ 2) := Real.sqrt_le_sqrt htot_sq
      _ = H := Real.sqrt_sq hH_nn
  have hbranch : ∀ σ : Fin 3 → Bool,
      |∫ x in boxSetND b3 L, (a x - b x) * ∏ j : Fin 3, helmExpProbe (av j) (bv j) (σ j) x| ≤
        (2 / (k ^ 2 * ε ^ 2)) * (δ * H) +
          2 * (L ^ 3 * B * westErrConst L M_a k * (4 * B) ^ 3) * ε := by
    intro σ
    have hprod_eq : ∀ x : R3, (a x - b x) * ∏ j : Fin 3, helmExpProbe (av j) (bv j) (σ j) x =
        (a x - b x) * helmExpProbe (av 0) (bv 0) (σ 0) x *
          ∏ i : Fin 2, helmExpProbe (av i.succ) (bv i.succ) (σ i.succ) x := fun x => by
      rw [Fin.prod_univ_succ]; ring
    simp_rw [hprod_eq]
    refine westervelt_second_order_linearization_bound hL hk hMa hB0 hε (mul_nonneg hδ (by
        dsimp only [H]; positivity)) ha_c hb_c ha_b hb_b
      (hprobe_cd 0 (σ 0)) (hprobe_helm 0 (σ 0)) (hprobe_b 0 (σ 0))
      (fun i => hprobe_cd i.succ (σ i.succ))
      (fun i => hprobe_helm i.succ (σ i.succ))
      (fun i => hprobe_b i.succ (σ i.succ))
      hsmall_eps (fun S => ?_)
    dsimp only
    exact (hDtN _ _ _ (hprobe_cd 0 (σ 0)) _).trans
      (mul_le_mul_of_nonneg_left (hH1_0 (σ 0)) hδ)
  have hX : MeasurableSet (boxSetND b3 L) := measurableSet_boxSetND b3 L
  have hrew_f : boxFourier3D L (fun x => a x - b x) (-ξ) =
      ∑ σ : Fin 3 → Bool,
        (∏ j : Fin 3, if σ j then (1 : ℂ) else Complex.I) *
          ((∫ x in boxSetND b3 L, (a x - b x) *
            ∏ j : Fin 3, helmExpProbe (av j) (bv j) (σ j) x : ℝ) : ℂ) := by
    unfold boxFourier3D
    have hpt : ∀ x : R3, Complex.exp (Complex.I * (⟪-(-ξ), x⟫_ℝ : ℂ)) * ((a x - b x : ℝ) : ℂ) =
        ∑ σ : Fin 3 → Bool,
          (∏ j : Fin 3, if σ j then (1 : ℂ) else Complex.I) *
            (((a x - b x) * ∏ j : Fin 3, helmExpProbe (av j) (bv j) (σ j) x : ℝ) : ℂ) := fun x => by
      rw [neg_neg, ← hsum_a, cexp_I_sum_eq_harmExp_bool_sum av bv hsum_b x, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_; push_cast; ring
    have heq1 : ∫ x in boxSetND b3 L,
          Complex.exp (Complex.I * (⟪-(-ξ), x⟫_ℝ : ℂ)) * ((a x - b x : ℝ) : ℂ) =
        ∫ x in boxSetND b3 L, ∑ σ : Fin 3 → Bool,
          (∏ j : Fin 3, if σ j then (1 : ℂ) else Complex.I) *
            (((a x - b x) * ∏ j : Fin 3, helmExpProbe (av j) (bv j) (σ j) x : ℝ) : ℂ) :=
      setIntegral_congr_fun hX fun x _ => hpt x
    rw [heq1, sl_integral_finset_sum]
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [integral_const_mul]; congr 1; exact integral_ofReal
    · intro σ _
      exact integrableOn_boxSetND_of_continuousC b3 L
        (continuous_const.mul (Complex.continuous_ofReal.comp
          ((ha_c.sub hb_c).mul (sl_cont_finset_prod Finset.univ fun j _ =>
            (hprobe_cd j (σ j)).continuous))))
  rw [hrew_f]
  have hcard : ((Finset.univ : Finset (Fin 3 → Bool)).card : ℝ) = 8 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_num
  calc ‖∑ σ : Fin 3 → Bool, _‖
      ≤ ∑ σ : Fin 3 → Bool, ‖(∏ j : Fin 3, if σ j then (1 : ℂ) else Complex.I) *
          ((∫ x in boxSetND b3 L, (a x - b x) *
            ∏ j : Fin 3, helmExpProbe (av j) (bv j) (σ j) x : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Fin 3 → Bool, ((2 / (k ^ 2 * ε ^ 2)) * (δ * H) +
          2 * (L ^ 3 * B * westErrConst L M_a k * (4 * B) ^ 3) * ε) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [norm_mul, norm_prod]
        have hunit : ∏ j : Fin 3, ‖if σ j then (1 : ℂ) else Complex.I‖ = 1 := by
          refine Finset.prod_eq_one fun j _ => ?_; cases σ j <;> simp
        rw [hunit, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact hbranch σ
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]

/-- `k`-independent prefactor for Westervelt Regime A (`‖ξ‖ ≤ 3 k`) unconditional Hölder
stability. -/
def westLowFreqConst (L M_a : ℝ) : ℝ :=
  max (16 * (2 * (L / Real.pi) ^ 2 * Real.sqrt (L ^ 3) + 64 * L ^ 3 * westErrPolyCoeff L M_a))
    (160 * M_a * L ^ 3 * (helmGreenPolyCoeff L * M_a + M_a + 1))

lemma westLowFreqConst_nonneg {L M_a : ℝ} (hL : 0 < L) (_hMa : 0 ≤ M_a) :
    0 ≤ westLowFreqConst L M_a := by
  unfold westLowFreqConst
  have := westErrPolyCoeff_nonneg L M_a
  exact le_trans (by positivity) (le_max_left _ _)

/-- **FULL-DATA REGIME A (Unconditional Polynomial-in-`k` Hölder Fourier Stability for
3D Westervelt on `‖ξ‖ ≤ 3 k`):**
For EVERY `δ > 0`, EVERY spectral-gap wavenumber `k ≥ π / L`, and EVERY `ξ` with `‖ξ‖ ≤ 3 k`,
three real Helmholtz plane waves yield ZERO exponential blowup:
`‖boxFourier3D L (a - b) (-ξ)‖ ≤ westLowFreqConst L M_a * (1 + k)⁴ * δ^{1/3}`! -/
theorem west_fourier_holder_bound_low_freq
    {L M_a k δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hk_ge : Real.pi / L ≤ k)
    (hMa : 0 ≤ M_a) (hδ : 0 < δ)
    {a b : R3 → ℝ} (ha_c : Continuous a) (hb_c : Continuous b)
    (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a) (hb_b : ∀ x ∈ closedBox3 L, |b x| ≤ M_a)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k),
      |weakWesterveltDtN hL hk hMa ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakWesterveltDtN hL hk hMa hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {ξ : R3} (hξ : ‖ξ‖ ≤ 3 * k) :
    ‖boxFourier3D L (fun x => a x - b x) (-ξ)‖ ≤
      westLowFreqConst L M_a * (1 + k) ^ 4 * δ ^ (1 / 3 : ℝ) := by
  set R_k := westerveltRadius L M_a k
  have hRk_pos : 0 < R_k := westerveltRadius_pos hMa hk.1.le
  set ε₀ : ℝ := δ ^ (1 / 3 : ℝ)
  have hε₀_pos : 0 < ε₀ := Real.rpow_pos_of_pos hδ _
  have hinv_k2 : 1 / k ^ 2 ≤ (L / Real.pi) ^ 2 := by
    have h1 : (Real.pi / L) ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (by positivity) hk_ge 2
    have h2 : 1 / k ^ 2 ≤ 1 / (Real.pi / L) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) h1
    have h3 : 1 / (Real.pi / L) ^ 2 = (L / Real.pi) ^ 2 := by
      field_simp [Real.pi_pos.ne', hL.ne']
    linarith
  by_cases hsm : ε₀ * 2 ≤ R_k
  · have hξ_cast : ‖ξ‖ ≤ ((3 : ℕ) : ℝ) * k := by push_cast; exact hξ
    obtain ⟨av, hav_norm, hav_sum⟩ := exists_sphere_sum_eq 3 (by omega) hk.1 ξ hξ_cast
    have hfb := west_fourier_bound_of_decomp hL hk hMa le_rfl (by linarith [hk.1] : 0 ≤ 2 * k)
      hε₀_pos hδ.le ha_c hb_c ha_b hb_b hDtN ξ av (fun _ => 0) hav_sum
      (by simp) (fun j => by simp) (fun j => by simp [hav_norm j])
      (fun j x _ => by simp) (by rw [hav_norm 0, norm_zero]; nlinarith)
      (by simpa [mul_one] using hsm)
    dsimp only at hfb
    have hδ_pow : δ / ε₀ ^ 2 = ε₀ := by
      have h1 : ε₀ ^ 2 = δ ^ (2 / 3 : ℝ) := by
        dsimp only [ε₀]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; congr 1; norm_num
      calc δ / ε₀ ^ 2 = δ ^ (1 : ℝ) / δ ^ (2 / 3 : ℝ) := by rw [Real.rpow_one, h1]
        _ = δ ^ ((1 : ℝ) - 2 / 3) := (Real.rpow_sub hδ _ _).symm
        _ = ε₀ := by dsimp only [ε₀]; congr 1; norm_num
    have h12k : 1 + 2 * k ≤ 2 * (1 + k) ^ 4 := by
      have h1 : (1 : ℝ) ≤ (1 + k) ^ 3 := by
        simpa using pow_le_pow_left₀ zero_le_one (by linarith [hk.1] : (1 : ℝ) ≤ 1 + k) 3
      have h2 : 1 + 2 * k ≤ 2 * (1 + k) := by linarith [hk.1]
      have h3 : 2 * (1 + k) ≤ 2 * (1 + k) * (1 + k) ^ 3 :=
        le_mul_of_one_le_right (by linarith [hk.1]) h1
      have h4 : 2 * (1 + k) * (1 + k) ^ 3 = 2 * (1 + k) ^ 4 := by ring
      linarith
    have hErr := westErrConst_le_poly (M_a := M_a) hL hk.1.le
    have hrew : 8 * ((2 / (k ^ 2 * ε₀ ^ 2)) * (δ * (Real.sqrt (L ^ 3) * (1 + 2 * k) * 1)) +
          2 * (L ^ 3 * 1 * westErrConst L M_a k * (4 * 1) ^ 3) * ε₀) =
        16 * ((1 / k ^ 2) * (1 + 2 * k) * Real.sqrt (L ^ 3) +
          64 * L ^ 3 * westErrConst L M_a k) * ε₀ := by
      have ht1 : (2 / (k ^ 2 * ε₀ ^ 2)) * (δ * (Real.sqrt (L ^ 3) * (1 + 2 * k) * 1)) =
          2 * ((1 / k ^ 2) * (1 + 2 * k) * Real.sqrt (L ^ 3)) * (δ / ε₀ ^ 2) := by ring
      rw [ht1, hδ_pow]; ring
    rw [hrew] at hfb
    have hA : (1 / k ^ 2) * (1 + 2 * k) * Real.sqrt (L ^ 3) ≤
        2 * (L / Real.pi) ^ 2 * Real.sqrt (L ^ 3) * (1 + k) ^ 4 := by
      have h1 := mul_le_mul hinv_k2 h12k (by linarith [hk.1]) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (L ^ 3))
      linarith
    have hB : 64 * L ^ 3 * westErrConst L M_a k ≤
        64 * L ^ 3 * westErrPolyCoeff L M_a * (1 + k) ^ 4 := by
      have := mul_le_mul_of_nonneg_left hErr (by positivity : 0 ≤ 64 * L ^ 3)
      linarith
    have hcoeff_le : 16 * (2 * (L / Real.pi) ^ 2 * Real.sqrt (L ^ 3) +
        64 * L ^ 3 * westErrPolyCoeff L M_a) ≤ westLowFreqConst L M_a := le_max_left _ _
    calc ‖boxFourier3D L (fun x => a x - b x) (-ξ)‖
        ≤ 16 * ((1 / k ^ 2) * (1 + 2 * k) * Real.sqrt (L ^ 3) +
            64 * L ^ 3 * westErrConst L M_a k) * ε₀ := hfb
      _ ≤ 16 * ((2 * (L / Real.pi) ^ 2 * Real.sqrt (L ^ 3) +
            64 * L ^ 3 * westErrPolyCoeff L M_a) * (1 + k) ^ 4) * ε₀ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hε₀_pos.le
          linarith
      _ = (16 * (2 * (L / Real.pi) ^ 2 * Real.sqrt (L ^ 3) +
            64 * L ^ 3 * westErrPolyCoeff L M_a)) * (1 + k) ^ 4 * ε₀ := by ring
      _ ≤ westLowFreqConst L M_a * (1 + k) ^ 4 * ε₀ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcoeff_le (by positivity)) hε₀_pos.le
  · push Not at hsm
    have htriv : ‖boxFourier3D L (fun x => a x - b x) (-ξ)‖ ≤ 2 * M_a * L ^ 3 := by
      unfold boxFourier3D
      calc ‖∫ x in boxSetND b3 L,
              Complex.exp (Complex.I * (⟪-(-ξ), x⟫_ℝ : ℂ)) * ((a x - b x : ℝ) : ℂ)‖
          ≤ ∫ x in boxSetND b3 L,
              ‖Complex.exp (Complex.I * (⟪-(-ξ), x⟫_ℝ : ℂ)) * ((a x - b x : ℝ) : ℂ)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _x in boxSetND b3 L, 2 * M_a := by
            refine setIntegral_mono_on
              (integrableOn_boxSetND_of_continuousR b3 L
                ((Complex.continuous_exp.comp
                  (continuous_const.mul (Complex.continuous_ofReal.comp
                    (innerSL ℝ (-(-ξ))).continuous))).mul
                  (Complex.continuous_ofReal.comp (ha_c.sub hb_c))).norm)
              (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
              (measurableSet_boxSetND b3 L) fun x hx => ?_
            rw [norm_mul, show Complex.I * (⟪-(-ξ), x⟫_ℝ : ℂ) = (⟪-(-ξ), x⟫_ℝ : ℂ) * Complex.I
              by ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
            have hxcl := boxSetND_subset_closedBox3 L hx
            exact (abs_sub _ _).trans (by linarith [ha_b x hxcl, hb_b x hxcl])
        _ = 2 * M_a * L ^ 3 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
              ENNReal.toReal_ofReal (by positivity)]; ring
    have h1_le : 1 ≤ R_k⁻¹ * 2 * ε₀ := by
      have h1 : R_k / R_k ≤ (ε₀ * 2) / R_k := div_le_div_of_nonneg_right hsm.le hRk_pos.le
      rw [div_self hRk_pos.ne'] at h1; exact h1.trans_eq (by ring)
    have hRinv := westerveltRadius_inv_le_poly hL hMa hk.1.le
    have hcoeff_le : 160 * M_a * L ^ 3 * (helmGreenPolyCoeff L * M_a + M_a + 1) ≤
        westLowFreqConst L M_a := le_max_right _ _
    calc ‖boxFourier3D L (fun x => a x - b x) (-ξ)‖
        ≤ 2 * M_a * L ^ 3 := htriv
      _ = (2 * M_a * L ^ 3) * 1 := (mul_one _).symm
      _ ≤ (2 * M_a * L ^ 3) * (R_k⁻¹ * 2 * ε₀) := mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = 4 * M_a * L ^ 3 * R_k⁻¹ * ε₀ := by ring
      _ ≤ 4 * M_a * L ^ 3 *
            (40 * (helmGreenPolyCoeff L * M_a + M_a + 1) * (1 + k) ^ 4) * ε₀ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hRinv (by positivity)) hε₀_pos.le
      _ = (160 * M_a * L ^ 3 * (helmGreenPolyCoeff L * M_a + M_a + 1)) * (1 + k) ^ 4 * ε₀ := by
          ring
      _ ≤ westLowFreqConst L M_a * (1 + k) ^ 4 * ε₀ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcoeff_le (by positivity)) hε₀_pos.le

/-- **FULL-DATA REGIME B (High-Frequency Evanescent Helmholtz CGOs + 1 Real Plane Wave for
3D Westervelt on `‖ξ‖ > 3 k`):**
Pairs two evanescent Helmholtz CGOs (`r_cgo = (‖ξ‖ - k) / 2`, `η = √(r_cgo² - k²) ≤ ‖ξ‖ / 2`)
with one real plane wave `(k / ‖ξ‖) • ξ`, recovering `boxFourier3D L (a - b) (-ξ)` with growth
`B = exp(√3 L ‖ξ‖ / 4)`! -/
theorem west_fourier_cgo_bound_high_freq
    {L M_a k ε δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMa : 0 ≤ M_a) (hε : 0 < ε) (hδ : 0 ≤ δ)
    {a b : R3 → ℝ} (ha_c : Continuous a) (hb_c : Continuous b)
    (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a) (hb_b : ∀ x ∈ closedBox3 L, |b x| ≤ M_a)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k),
      |weakWesterveltDtN hL hk hMa ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakWesterveltDtN hL hk hMa hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {ξ : R3} (hξ : 3 * k < ‖ξ‖)
    (hsmall_eps :
      ε * 2 * Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 4) ≤ westerveltRadius L M_a k) :
    let B : ℝ := Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 4)
    let H : ℝ := Real.sqrt (L ^ 3) * (1 + ‖ξ‖) * B
    ‖boxFourier3D L (fun x => a x - b x) (-ξ)‖ ≤
      8 * ((2 / (k ^ 2 * ε ^ 2)) * (δ * H) +
        2 * (L ^ 3 * B * westErrConst L M_a k * (4 * B) ^ 3) * ε) := by
  intro B H
  have hξ_pos : 0 < ‖ξ‖ := lt_trans (by linarith [hk.1]) hξ
  set u : R3 := (‖ξ‖⁻¹) • ξ
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hξ_pos), inv_mul_cancel₀ hξ_pos.ne']
  set r_cgo : ℝ := (‖ξ‖ - k) / 2
  have hrcgo_gt_k : k < r_cgo := by dsimp only [r_cgo]; linarith
  have hrcgo_pos : 0 < r_cgo := hk.1.trans hrcgo_gt_k
  have hrcgo_le : r_cgo ≤ ‖ξ‖ / 2 := by dsimp only [r_cgo]; linarith [hk.1]
  set η : ℝ := Real.sqrt (r_cgo ^ 2 - k ^ 2)
  have hη_sq : η ^ 2 = r_cgo ^ 2 - k ^ 2 := by
    dsimp only [η]; exact Real.sq_sqrt (by nlinarith [hk.1, hrcgo_gt_k])
  have hη_nn : 0 ≤ η := Real.sqrt_nonneg _
  have hη_le : η ≤ ‖ξ‖ / 2 := by
    have h1 : η ^ 2 ≤ (‖ξ‖ / 2) ^ 2 := by
      rw [hη_sq]; have h2 := pow_le_pow_left₀ hrcgo_pos.le hrcgo_le 2; nlinarith [sq_nonneg k]
    nlinarith [norm_nonneg ξ]
  obtain ⟨w0, huw0, hw0_norm⟩ := exists_ortho_same_norm_R3 u
  have hw0_one : ‖w0‖ = 1 := hw0_norm.trans hu_norm
  set v_cgo : R3 := r_cgo • u
  set w_cgo : R3 := η • w0
  set v_ext : R3 := k • u
  have hvcgo_norm : ‖v_cgo‖ = r_cgo := by
    dsimp only [v_cgo]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrcgo_pos, hu_norm, mul_one]
  have hwcgo_norm : ‖w_cgo‖ = η := by
    dsimp only [w_cgo]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη_nn, hw0_one, mul_one]
  have hvext_norm : ‖v_ext‖ = k := by
    dsimp only [v_ext]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk.1, hu_norm, mul_one]
  have hvw_orth : ⟪v_cgo, w_cgo⟫_ℝ = 0 := by
    dsimp only [v_cgo, w_cgo]; rw [inner_smul_left, inner_smul_right, huw0]; simp
  let av : Fin 3 → R3 := ![v_cgo, v_cgo, v_ext]
  let bv : Fin 3 → R3 := ![w_cgo, -w_cgo, 0]
  have hsum_a : ∑ j : Fin 3, av j = ξ := by
    rw [Fin.sum_univ_three]
    change v_cgo + v_cgo + v_ext = ξ
    have hvc : v_cgo = (r_cgo * ‖ξ‖⁻¹) • ξ := by dsimp only [v_cgo, u]; rw [smul_smul]
    have hve : v_ext = (k * ‖ξ‖⁻¹) • ξ := by dsimp only [v_ext, u]; rw [smul_smul]
    rw [hvc, hve, ← add_smul, ← add_smul]
    have hcoeff : r_cgo * ‖ξ‖⁻¹ + r_cgo * ‖ξ‖⁻¹ + k * ‖ξ‖⁻¹ = 1 := by
      dsimp only [r_cgo]; field_simp [hξ_pos.ne']; ring
    rw [hcoeff, one_smul]
  have hsum_b : ∑ j : Fin 3, bv j = 0 := by
    rw [Fin.sum_univ_three]; change w_cgo + -w_cgo + 0 = 0; simp
  have horth : ∀ j : Fin 3, ⟪av j, bv j⟫_ℝ = 0 := fun j => by
    fin_cases j
    · exact hvw_orth
    · change ⟪v_cgo, -w_cgo⟫_ℝ = 0; rw [inner_neg_right, hvw_orth, neg_zero]
    · change ⟪v_ext, (0 : R3)⟫_ℝ = 0; simp
  have hhelm_norm : ∀ j : Fin 3, ‖av j‖ ^ 2 - ‖bv j‖ ^ 2 = k ^ 2 := fun j => by
    fin_cases j
    · change ‖v_cgo‖ ^ 2 - ‖w_cgo‖ ^ 2 = k ^ 2; rw [hvcgo_norm, hwcgo_norm, hη_sq]; ring
    · change ‖v_cgo‖ ^ 2 - ‖-w_cgo‖ ^ 2 = k ^ 2; rw [norm_neg, hvcgo_norm, hwcgo_norm, hη_sq]; ring
    · change ‖v_ext‖ ^ 2 - ‖(0 : R3)‖ ^ 2 = k ^ 2; simp [hvext_norm]
  have hbox_norm : ∀ x ∈ closedBox3 L, ‖x‖ ≤ Real.sqrt 3 * L / 2 := fun x hx => by
    have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 3 * L / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have hcb : ∀ d : Fin 3, |x d| ≤ L / 2 := fun d => by
        rcases hx with ⟨t, ht, rfl⟩
        have heq : (boxCoordEquiv b3 t) d = t d := by rw [← sl_inner_b3 d, boxCoordEquiv_inner]
        rw [heq]
        exact abs_le.mpr ⟨by linarith [(ht d (Set.mem_univ d)).1], (ht d (Set.mem_univ d)).2⟩
      have s0 : ‖x 0‖ ^ 2 ≤ (L / 2) ^ 2 := by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcb 0) 2
      have s1 : ‖x 1‖ ^ 2 ≤ (L / 2) ^ 2 := by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcb 1) 2
      have s2 : ‖x 2‖ ^ 2 ≤ (L / 2) ^ 2 := by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcb 2) 2
      have hr : (Real.sqrt 3 * L / 2) ^ 2 = 3 * (L / 2) ^ 2 := by
        rw [mul_div_assoc, mul_pow, Real.sq_sqrt (by norm_num)]
      linarith
    calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
      _ ≤ Real.sqrt ((Real.sqrt 3 * L / 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt 3 * L / 2 := Real.sqrt_sq (by positivity)
  have hexp_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, Real.exp ⟪bv j, x⟫_ℝ ≤ B := fun j x hx => by
    dsimp only [B]; refine Real.exp_le_exp.mpr ?_
    have hbv_le : ‖bv j‖ ≤ ‖ξ‖ / 2 := by
      fin_cases j
      · change ‖w_cgo‖ ≤ ‖ξ‖ / 2; rw [hwcgo_norm]; exact hη_le
      · change ‖-w_cgo‖ ≤ ‖ξ‖ / 2; rw [norm_neg, hwcgo_norm]; exact hη_le
      · change ‖(0 : R3)‖ ≤ ‖ξ‖ / 2; rw [norm_zero]; positivity
    calc ⟪bv j, x⟫_ℝ ≤ |⟪bv j, x⟫_ℝ| := le_abs_self _
      _ ≤ ‖bv j‖ * ‖x‖ := abs_real_inner_le_norm (bv j) x
      _ ≤ (‖ξ‖ / 2) * (Real.sqrt 3 * L / 2) :=
          mul_le_mul hbv_le (hbox_norm x hx) (norm_nonneg x) (by positivity)
      _ = Real.sqrt 3 * L * ‖ξ‖ / 4 := by ring
  have hgrad0 : 2 * (‖av 0‖ ^ 2 + ‖bv 0‖ ^ 2) ≤ ‖ξ‖ ^ 2 := by
    change 2 * (‖v_cgo‖ ^ 2 + ‖w_cgo‖ ^ 2) ≤ ‖ξ‖ ^ 2
    rw [hvcgo_norm, hwcgo_norm]
    have h1 := pow_le_pow_left₀ hrcgo_pos.le hrcgo_le 2
    have h2 := pow_le_pow_left₀ hη_nn hη_le 2
    linarith [show (‖ξ‖ / 2) ^ 2 = ‖ξ‖ ^ 2 / 4 by ring]
  exact west_fourier_bound_of_decomp hL hk hMa (Real.one_le_exp (by positivity)) (norm_nonneg ξ)
    hε hδ ha_c hb_c ha_b hb_b hDtN ξ av bv hsum_a hsum_b horth hhelm_norm hexp_b hgrad0 hsmall_eps

private lemma west_abs_integral_mul_le_embH1 {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    {f φ : R3 → ℝ} (hf_c : Continuous f) (hf_b : ∀ x ∈ closedBox3 L, |f x| ≤ M)
    (hφ : ContDiff ℝ 2 φ) :
    |∫ x in boxSetND b3 L, f x * φ x| ≤
      M * Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
  have hL2_le : ‖h1ValLp L (embH1 L hL φ (hφ.of_le (by norm_num)))‖ ≤
      ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
    have hsq := h1_norm_sq_eq L (embH1 L hL φ (hφ.of_le (by norm_num)))
    unfold h1ValNormSq h1GradNormSq at hsq
    nlinarith [norm_nonneg (h1ValLp L (embH1 L hL φ (hφ.of_le (by norm_num)))),
      norm_nonneg (embH1 L hL φ (hφ.of_le (by norm_num))),
      sq_nonneg ‖h1GradLp L (embH1 L hL φ (hφ.of_le (by norm_num)))‖]
  have hsq := sq_integral_mul_le_boxSetND b3 L hf_c hφ.continuous
  have hf_l2 : ∫ x in boxSetND b3 L, f x ^ 2 ≤ M ^ 2 * L ^ 3 := by
    calc ∫ x in boxSetND b3 L, f x ^ 2
        ≤ ∫ _x in boxSetND b3 L, M ^ 2 :=
          setIntegral_mono_on
            (integrableOn_boxSetND_of_continuousR b3 L (hf_c.pow 2))
            (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
            (measurableSet_boxSetND b3 L) fun x hx => by
              have h := pow_le_pow_left₀ (abs_nonneg _) (hf_b x (boxSetND_subset_closedBox3 L hx)) 2
              rwa [sq_abs] at h
      _ = M ^ 2 * L ^ 3 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
            ENNReal.toReal_ofReal (by positivity)]; ring
  have hφ_l2 : ∫ x in boxSetND b3 L, φ x ^ 2 =
      ‖h1ValLp L (embH1 L hL φ (hφ.of_le (by norm_num)))‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine (integral_congr_ae ?_).symm
    filter_upwards [h1ValLp_embH1_coeFn L hL φ (hφ.of_le (by norm_num))] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  have hsq2 : (∫ x in boxSetND b3 L, f x * φ x) ^ 2 ≤
      (M * Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖) ^ 2 := by
    have h1 : (M * Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖) ^ 2 =
        M ^ 2 * L ^ 3 * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    rw [hφ_l2] at hsq
    rw [h1]
    exact hsq.trans (mul_le_mul hf_l2 (pow_le_pow_left₀ (norm_nonneg _) hL2_le 2)
      (sq_nonneg _) (by positivity))
  have habs_sq : |∫ x in boxSetND b3 L, f x * φ x| ^ 2 ≤
      (M * Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖) ^ 2 := by
    rwa [sq_abs]
  nlinarith [abs_nonneg (∫ x in boxSetND b3 L, f x * φ x),
    show 0 ≤ M * Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ by positivity]

/-- **HEADLINE THEOREM 1 (Full-Data Uniform-in-`k` Wavenumber-Increasing `H⁻¹(Q_L)` Stability for
the 3D Time-Harmonic Westervelt Nonlinear Acoustics Equation):**
For ANY cube side `L > 0`, bound `M_a ≥ 0`, ANY spectral-gap wavenumber `k ≥ π / L`, ANY noise
level `0 < δ ≤ 1 / 4`, ANY continuous acoustic nonlinearity parameters `a, b` with `|a|, |b| ≤ M_a`,
and ANY `C²` test `φ` supported in `Q_L`, if the realizable weak `H¹` Westervelt DtN maps satisfy
`|Λ_{a,k}^W(g; h) - Λ_{b,k}^W(g; h)| ≤ δ ‖h‖_{H¹}`, then writing `D = 32 L`:
$$\left|\int_{Q_L} (a - b)\,\varphi\right| \le
  \left(C_{\mathrm{holder}}\,(1 + k)^6\,\delta^{1/3} +
    \frac{C_{\mathrm{log}}}{3 k + \log(1/\delta) / (32 L)}\right) \|\varphi\|_{H^1(Q_L)},$$
where **`C_holder` and `C_log` depend ONLY on `(L, M_a)` — completely independent of BOTH `k`
and `δ`**, with ZERO `e^{c k}` exponential blowup! -/
theorem westervelt_increasing_stability_3D
    {L M_a k δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hk_ge : Real.pi / L ≤ k)
    (hMa : 0 ≤ M_a) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    {a b : R3 → ℝ} (ha_c : Continuous a) (hb_c : Continuous b)
    (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a) (hb_b : ∀ x ∈ closedBox3 L, |b x| ≤ M_a)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k),
      |weakWesterveltDtN hL hk hMa ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakWesterveltDtN hL hk hMa hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_supp : ∀ x : R3, x ∉ boxSetND b3 L → φ x = 0) :
    let D : ℝ := 32 * L
    let c_r : ℝ := 40 * (helmGreenPolyCoeff L * M_a + M_a + 1)
    let A₀ : ℝ := 2 * c_r * (1 + 1 / D) ^ 4 * 10569646080
    let t₀ : ℝ := max 1 (A₀ + 1)
    let K_cgo : ℝ := 16 * ((L / Real.pi) ^ 2 * Real.sqrt (L ^ 3) +
      64 * L ^ 3 * westErrPolyCoeff L M_a)
    let K_tot : ℝ := max (westLowFreqConst L M_a) K_cgo * (1 + 1 / D) ^ 4
    let C_holder : ℝ := westLowFreqConst L M_a * (3 / Real.pi) ^ (3 / 2 : ℝ)
    let C_log : ℝ := max
      ((2 / D) * (10569646080 * K_tot / (D * Real.pi) ^ (3 / 2 : ℝ)) +
        4 * M_a * Real.sqrt (L ^ 3))
      (4 * M_a * Real.sqrt (L ^ 3) * t₀ / D)
    |∫ x in boxSetND b3 L, (a x - b x) * φ x| ≤
      (C_holder * (1 + k) ^ 6 * δ ^ (1 / 3 : ℝ) +
        C_log / (3 * k + Real.log (1 / δ) / D)) *
        ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
  intro D c_r A₀ t₀ K_cgo K_tot C_holder C_log
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hGC_nn : 0 ≤ helmGreenPolyCoeff L := helmGreenPolyCoeff_nonneg L
  have hcr_nn : 0 ≤ c_r := by dsimp only [c_r]; positivity
  have hEC_nn : 0 ≤ westErrPolyCoeff L M_a := westErrPolyCoeff_nonneg L M_a
  have hLF_nn : 0 ≤ westLowFreqConst L M_a := westLowFreqConst_nonneg hL hMa
  have hA₀_nn : 0 ≤ A₀ := by dsimp only [A₀]; positivity
  have ht₀_ge1 : 1 ≤ t₀ := le_max_left _ _
  have hKcgo_nn : 0 ≤ K_cgo := by dsimp only [K_cgo]; positivity
  have hKtot_nn : 0 ≤ K_tot := by
    dsimp only [K_tot]; exact mul_nonneg (le_trans hLF_nn (le_max_left _ _)) (by positivity)
  have hCh_nn : 0 ≤ C_holder := by dsimp only [C_holder]; positivity
  have hφ_nn : 0 ≤ ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := norm_nonneg _
  set t : ℝ := Real.log (1 / δ)
  have ht_ge1 : 1 ≤ t := by
    have h4 : (4 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
    have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    simpa [t] using Real.log_le_log (Real.exp_pos 1) (he4.trans h4)
  have ht_pos : 0 < t := by linarith
  have hden_pos : 0 < 3 * k + t / D := by have := hk.1; positivity
  have hdiff_bd : ∀ x ∈ closedBox3 L, |a x - b x| ≤ 2 * M_a := fun x hx =>
    (abs_sub _ _).trans (by linarith [ha_b x hx, hb_b x hx])
  have hHolder_nn : 0 ≤ C_holder * (1 + k) ^ 6 * δ ^ (1 / 3 : ℝ) := by
    have := Real.rpow_pos_of_pos hδ_pos (1 / 3 : ℝ); positivity
  have hinv_k2 : 1 / k ^ 2 ≤ (L / Real.pi) ^ 2 := by
    have h1 : (Real.pi / L) ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (by positivity) hk_ge 2
    have h2 : 1 / k ^ 2 ≤ 1 / (Real.pi / L) ^ 2 := one_div_le_one_div_of_le (by positivity) h1
    have h3 : 1 / (Real.pi / L) ^ 2 = (L / Real.pi) ^ 2 := by
      field_simp [Real.pi_pos.ne', hL.ne']
    linarith
  by_cases hhigh_k : t / D ≤ 3 * k
  · -- **CASE 1 (High-wavenumber regime `t / D ≤ 3 k`): PURE REGIME A (Real Plane Waves)!**
    set R_cut : ℝ := 3 * k
    have hR_pos : 0 < R_cut := by dsimp only [R_cut]; linarith [hk.1]
    set ε_R : ℝ := westLowFreqConst L M_a * (1 + k) ^ 4 * δ ^ (1 / 3 : ℝ)
    have hε_R_nn : 0 ≤ ε_R := by
      have := Real.rpow_pos_of_pos hδ_pos (1 / 3 : ℝ); dsimp only [ε_R]; positivity
    have hlow : ∀ ξ : R3, ‖ξ‖ ≤ R_cut → ‖boxFourier3D L (fun x => a x - b x) (-ξ)‖ ≤ ε_R :=
      fun ξ hξ => west_fourier_holder_bound_low_freq hL hk hk_ge hMa hδ_pos ha_c hb_c ha_b hb_b
        hDtN hξ
    have hstab := h_minus_1_stability_of_boxFourier_ball_bound hL (by positivity : 0 ≤ 2 * M_a)
      hR_pos hε_R_nn (ha_c.sub hb_c) hdiff_bd hlow hφ hφ_supp
    have hlow_term : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) ≤
        C_holder * (1 + k) ^ 6 * δ ^ (1 / 3 : ℝ) := by
      have hR_eq : (R_cut / Real.pi) ^ (3 / 2 : ℝ) =
          (3 / Real.pi) ^ (3 / 2 : ℝ) * k ^ (3 / 2 : ℝ) := by
        dsimp only [R_cut]; rw [mul_div_right_comm, Real.mul_rpow (by positivity) hk.1.le]
      have hk32 : k ^ (3 / 2 : ℝ) ≤ (1 + k) ^ 2 := by
        have h1 : k ^ (3 / 2 : ℝ) ≤ (1 + k) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow hk.1.le (by linarith) (by norm_num)
        have h2 : (1 + k) ^ (3 / 2 : ℝ) ≤ (1 + k) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [hk.1]) (by norm_num)
        rw [Real.rpow_two] at h2; exact h1.trans h2
      rw [hR_eq]; dsimp only [ε_R, C_holder]
      have h1 := mul_le_mul_of_nonneg_left hk32
        (by have := Real.rpow_pos_of_pos hδ_pos (1 / 3 : ℝ); positivity :
          0 ≤ westLowFreqConst L M_a * (1 + k) ^ 4 * δ ^ (1 / 3 : ℝ) * (3 / Real.pi) ^ (3 / 2 : ℝ))
      linarith [show westLowFreqConst L M_a * (1 + k) ^ 4 * δ ^ (1 / 3 : ℝ) *
          ((3 / Real.pi) ^ (3 / 2 : ℝ) * k ^ (3 / 2 : ℝ)) =
        westLowFreqConst L M_a * (1 + k) ^ 4 * δ ^ (1 / 3 : ℝ) * (3 / Real.pi) ^ (3 / 2 : ℝ) *
          k ^ (3 / 2 : ℝ) by ring,
        show westLowFreqConst L M_a * (1 + k) ^ 4 * δ ^ (1 / 3 : ℝ) * (3 / Real.pi) ^ (3 / 2 : ℝ) *
          (1 + k) ^ 2 =
        westLowFreqConst L M_a * (3 / Real.pi) ^ (3 / 2 : ℝ) * (1 + k) ^ 6 * δ ^ (1 / 3 : ℝ) by
          ring]
    have htail_term : 2 * M_a * Real.sqrt (L ^ 3) / R_cut ≤ C_log / (3 * k + t / D) := by
      have hden_le : 3 * k + t / D ≤ 2 * R_cut := by dsimp only [R_cut]; linarith
      have h1 : 2 * M_a * Real.sqrt (L ^ 3) / R_cut =
          (4 * M_a * Real.sqrt (L ^ 3)) / (2 * R_cut) := by field_simp [hR_pos.ne']; ring
      have h2 : 4 * M_a * Real.sqrt (L ^ 3) ≤ C_log := by
        have hnn : 0 ≤ (2 / D) * (10569646080 * K_tot / (D * Real.pi) ^ (3 / 2 : ℝ)) := by
          positivity
        exact le_trans (by linarith) (le_max_left _ _)
      rw [h1]
      exact (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le).trans
        (div_le_div_of_nonneg_right h2 hden_pos.le)
    exact hstab.trans (mul_le_mul_of_nonneg_right (add_le_add hlow_term htail_term) hφ_nn)
  · -- **CASE 2 (Low-noise regime `3 k < t / D`): Hybrid Regime A + Regime B!**
    push Not at hhigh_k
    have h3k_le : 3 * k + t / D ≤ 2 * (t / D) := by linarith
    by_cases ht_big : t₀ ≤ t
    · -- **Subcase 2a (`t ≥ t₀`):** `R_cut = t / D`, `ε = exp(-t / 4)`, `B ≤ exp(t / 64)`!
      have ht_A₀ : A₀ + 1 ≤ t := (le_max_right _ _).trans ht_big
      set R_cut : ℝ := t / D
      have hR_pos : 0 < R_cut := div_pos ht_pos hD_pos
      set ε : ℝ := Real.exp (-t / 4)
      have hε_pos : 0 < ε := Real.exp_pos _
      have hδ_eq : δ = Real.exp (-t) := by
        dsimp only [t]; rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ_pos), one_div, inv_inv]
      have hk_lt_tD : k < t / D := by linarith [hk.1]
      have h1k_le : 1 + k ≤ (1 + 1 / D) * t := by
        have h1 : (1 + 1 / D) * t = t + t / D := by ring
        linarith only [ht_ge1, hk_lt_tD, h1]
      have h1k4 : (1 + k) ^ 4 ≤ (1 + 1 / D) ^ 4 * t ^ 4 := by
        have h := pow_le_pow_left₀ (by linarith [hk.1]) h1k_le 4
        rwa [mul_pow] at h
      set ε_R : ℝ := K_tot * t ^ 4 * Real.exp (-t / 8)
      have hε_R_nn : 0 ≤ ε_R := by dsimp only [ε_R]; positivity
      have hlow : ∀ ξ : R3, ‖ξ‖ ≤ R_cut → ‖boxFourier3D L (fun x => a x - b x) (-ξ)‖ ≤ ε_R := by
        intro ξ hξ
        by_cases hξ_lo : ‖ξ‖ ≤ 3 * k
        · have hA := west_fourier_holder_bound_low_freq hL hk hk_ge hMa hδ_pos ha_c hb_c ha_b hb_b
            hDtN hξ_lo
          have hδ13 : δ ^ (1 / 3 : ℝ) ≤ Real.exp (-t / 8) := by
            rw [hδ_eq, ← Real.exp_mul]
            refine Real.exp_le_exp.mpr ?_; linarith
          have hLF_K : westLowFreqConst L M_a * (1 + 1 / D) ^ 4 ≤ K_tot := by
            dsimp only [K_tot]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          calc ‖boxFourier3D L (fun x => a x - b x) (-ξ)‖
              ≤ westLowFreqConst L M_a * (1 + k) ^ 4 * δ ^ (1 / 3 : ℝ) := hA
            _ ≤ westLowFreqConst L M_a * ((1 + 1 / D) ^ 4 * t ^ 4) * Real.exp (-t / 8) :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1k4 hLF_nn) hδ13
                  (Real.rpow_pos_of_pos hδ_pos _).le (by positivity)
            _ = (westLowFreqConst L M_a * (1 + 1 / D) ^ 4) * t ^ 4 * Real.exp (-t / 8) := by ring
            _ ≤ K_tot * t ^ 4 * Real.exp (-t / 8) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hLF_K (by positivity)) (Real.exp_pos _).le
        · push Not at hξ_lo
          set B : ℝ := Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 4)
          have hsqrt3_le2 : Real.sqrt 3 ≤ 2 := by
            calc Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
              _ = 2 := by norm_num
          have hB_exp : Real.sqrt 3 * L * ‖ξ‖ / 4 ≤ t / 64 := by
            have h1 : Real.sqrt 3 * L * ‖ξ‖ / 4 ≤ 2 * L * (t / D) / 4 := by
              have ha := mul_le_mul_of_nonneg_right hsqrt3_le2 hL.le
              have hb := mul_le_mul ha hξ (norm_nonneg ξ) (by positivity)
              exact div_le_div_of_nonneg_right hb (by norm_num)
            have h2 : 2 * L * (t / D) / 4 = t / 64 := by
              dsimp only [D]; field_simp [hL.ne']; ring
            linarith
          have hB_le64 : B ≤ Real.exp (t / 64) := Real.exp_le_exp.mpr hB_exp
          have hB_le8 : B ≤ Real.exp (t / 8) :=
            hB_le64.trans (Real.exp_le_exp.mpr (by linarith))
          have hB4_le8 : B ^ 4 ≤ Real.exp (t / 8) := by
            dsimp only [B]; rw [← Real.exp_nat_mul]
            refine Real.exp_le_exp.mpr ?_; push_cast; linarith
          have hεB : ε * B ≤ Real.exp (-t / 8) := by
            calc ε * B ≤ Real.exp (-t / 4) * Real.exp (t / 8) :=
                  mul_le_mul_of_nonneg_left hB_le8 hε_pos.le
              _ = Real.exp (-t / 8) := by rw [← Real.exp_add]; congr 1; ring
          have hsmall : ε * 2 * B ≤ westerveltRadius L M_a k := by
            have hRk_pos := westerveltRadius_pos (L := L) hMa hk.1.le
            have hRinv := westerveltRadius_inv_le_poly hL hMa hk.1.le
            have ht4_exp : t ^ 4 * Real.exp (-t / 8) ≤ 10569646080 / t := by
              rw [le_div_iff₀ ht_pos]
              have h57 : t ^ 4 * t ≤ t ^ 7 := by
                have h := pow_le_pow_right₀ ht_ge1 (by norm_num : 5 ≤ 7)
                linarith only [h, show t ^ 4 * t = t ^ 5 by ring]
              have h1 := mul_le_mul_of_nonneg_right h57 (Real.exp_pos (-t / 8)).le
              have h2 := west_rpow_seven_mul_exp_neg_div_8_le ht_pos
              linarith only [h1, h2, show t ^ 4 * Real.exp (-t / 8) * t =
                t ^ 4 * t * Real.exp (-t / 8) by ring]
            have hprod1 : (westerveltRadius L M_a k)⁻¹ * (ε * 2 * B) ≤ 1 := by
              have h1 : (westerveltRadius L M_a k)⁻¹ ≤ c_r * ((1 + 1 / D) ^ 4 * t ^ 4) :=
                hRinv.trans (mul_le_mul_of_nonneg_left h1k4 hcr_nn)
              have h2 : ε * 2 * B ≤ 2 * Real.exp (-t / 8) := by linarith
              calc (westerveltRadius L M_a k)⁻¹ * (ε * 2 * B)
                  ≤ (c_r * ((1 + 1 / D) ^ 4 * t ^ 4)) * (2 * Real.exp (-t / 8)) :=
                    mul_le_mul h1 h2 (by positivity) (by positivity)
                _ = 2 * c_r * (1 + 1 / D) ^ 4 * (t ^ 4 * Real.exp (-t / 8)) := by ring
                _ ≤ 2 * c_r * (1 + 1 / D) ^ 4 * (10569646080 / t) :=
                    mul_le_mul_of_nonneg_left ht4_exp (by positivity)
                _ = A₀ / t := by dsimp only [A₀]; ring
                _ ≤ 1 := by rw [div_le_one ht_pos]; linarith only [ht_A₀]
            have h2 := mul_le_mul_of_nonneg_left hprod1 hRk_pos.le
            rwa [← mul_assoc, mul_inv_cancel₀ hRk_pos.ne', one_mul, mul_one] at h2
          have hB_cgo := west_fourier_cgo_bound_high_freq hL hk hMa hε_pos hδ_pos.le
            ha_c hb_c ha_b hb_b hDtN hξ_lo hsmall
          dsimp only at hB_cgo
          have hδε : δ / ε ^ 2 = Real.exp (-t / 2) := by
            rw [hδ_eq]; dsimp only [ε]; rw [← Real.exp_nat_mul, ← Real.exp_sub]
            congr 1; push_cast; ring
          have hδεB : (δ / ε ^ 2) * B ≤ Real.exp (-t / 8) := by
            calc (δ / ε ^ 2) * B
                ≤ Real.exp (-t / 2) * Real.exp (t / 8) := by
                  rw [hδε]; exact mul_le_mul_of_nonneg_left hB_le8 (Real.exp_pos _).le
              _ = Real.exp (-3 * t / 8) := by rw [← Real.exp_add]; congr 1; ring
              _ ≤ Real.exp (-t / 8) := Real.exp_le_exp.mpr (by linarith)
          have hB4ε : B ^ 4 * ε ≤ Real.exp (-t / 8) := by
            calc B ^ 4 * ε ≤ Real.exp (t / 8) * Real.exp (-t / 4) :=
                  mul_le_mul_of_nonneg_right hB4_le8 hε_pos.le
              _ = Real.exp (-t / 8) := by rw [← Real.exp_add]; congr 1; ring
          have h1ξ4 : 1 + ‖ξ‖ ≤ (1 + 1 / D) ^ 4 * t ^ 4 := by
            have h1 : 1 + ‖ξ‖ ≤ (1 + 1 / D) * t := by
              have hrew : (1 + 1 / D) * t = t + t / D := by ring
              linarith only [ht_ge1, hξ, hrew]
            have hge1 : 1 ≤ (1 + 1 / D) * t := by
              have : (1 : ℝ) ≤ 1 + 1 / D := by linarith [div_pos zero_lt_one hD_pos]
              simpa using mul_le_mul this ht_ge1 zero_le_one (by positivity)
            have hpow : (1 + 1 / D) * t ≤ ((1 + 1 / D) * t) ^ 4 := by
              have h := pow_le_pow_right₀ hge1 (by norm_num : 1 ≤ 4)
              rwa [pow_one] at h
            rw [mul_pow] at hpow; exact h1.trans hpow
          have ht1 : (2 / (k ^ 2 * ε ^ 2)) * (δ * (Real.sqrt (L ^ 3) * (1 + ‖ξ‖) * B)) ≤
              2 * (L / Real.pi) ^ 2 * Real.sqrt (L ^ 3) *
                ((1 + 1 / D) ^ 4 * t ^ 4) * Real.exp (-t / 8) := by
            have hrew : (2 / (k ^ 2 * ε ^ 2)) * (δ * (Real.sqrt (L ^ 3) * (1 + ‖ξ‖) * B)) =
                2 * Real.sqrt (L ^ 3) * ((1 / k ^ 2) * (1 + ‖ξ‖) * ((δ / ε ^ 2) * B)) := by ring
            rw [hrew]
            have h1 := mul_le_mul hinv_k2 h1ξ4 (by positivity) (by positivity)
            have h2 := mul_le_mul h1 hδεB (by positivity) (by positivity)
            have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * Real.sqrt (L ^ 3))
            linarith
          have ht2 : 2 * (L ^ 3 * B * westErrConst L M_a k * (4 * B) ^ 3) * ε ≤
              2 * (64 * L ^ 3 * westErrPolyCoeff L M_a) *
                ((1 + 1 / D) ^ 4 * t ^ 4) * Real.exp (-t / 8) := by
            have hErr : westErrConst L M_a k ≤
                westErrPolyCoeff L M_a * ((1 + 1 / D) ^ 4 * t ^ 4) :=
              (westErrConst_le_poly hL hk.1.le).trans (mul_le_mul_of_nonneg_left h1k4 hEC_nn)
            have hrew : 2 * (L ^ 3 * B * westErrConst L M_a k * (4 * B) ^ 3) * ε =
                2 * (64 * L ^ 3) * (westErrConst L M_a k * (B ^ 4 * ε)) := by ring
            rw [hrew]
            have h1 := mul_le_mul hErr hB4ε (by positivity) (by positivity)
            have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (64 * L ^ 3))
            linarith
          have hKcgo_K : K_cgo * (1 + 1 / D) ^ 4 ≤ K_tot := by
            dsimp only [K_tot]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
          have hsum : 8 * ((2 / (k ^ 2 * ε ^ 2)) * (δ * (Real.sqrt (L ^ 3) * (1 + ‖ξ‖) * B)) +
                2 * (L ^ 3 * B * westErrConst L M_a k * (4 * B) ^ 3) * ε) ≤
              K_tot * t ^ 4 * Real.exp (-t / 8) := by
            have h1 := mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (by norm_num : (0 : ℝ) ≤ 8)
            have h2 : 8 * (2 * (L / Real.pi) ^ 2 * Real.sqrt (L ^ 3) *
                  ((1 + 1 / D) ^ 4 * t ^ 4) * Real.exp (-t / 8) +
                2 * (64 * L ^ 3 * westErrPolyCoeff L M_a) *
                  ((1 + 1 / D) ^ 4 * t ^ 4) * Real.exp (-t / 8)) =
                (K_cgo * (1 + 1 / D) ^ 4) * t ^ 4 * Real.exp (-t / 8) := by
              dsimp only [K_cgo]; ring
            rw [h2] at h1
            exact h1.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hKcgo_K (by positivity)) (Real.exp_pos _).le)
          exact hB_cgo.trans hsum
      have hstab := h_minus_1_stability_of_boxFourier_ball_bound hL (by positivity : 0 ≤ 2 * M_a)
        hR_pos hε_R_nn (ha_c.sub hb_c) hdiff_bd hlow hφ hφ_supp
      have hRpi32 : (R_cut / Real.pi) ^ (3 / 2 : ℝ) ≤ t ^ 2 / (D * Real.pi) ^ (3 / 2 : ℝ) := by
        have hrew : R_cut / Real.pi = t / (D * Real.pi) := by dsimp only [R_cut]; rw [div_div]
        rw [hrew, Real.div_rpow ht_pos.le (by positivity)]
        have ht32 : t ^ (3 / 2 : ℝ) ≤ t ^ 2 := by
          have := Real.rpow_le_rpow_of_exponent_le ht_ge1 (by norm_num : (3 / 2 : ℝ) ≤ 2)
          rwa [Real.rpow_two] at this
        exact div_le_div_of_nonneg_right ht32 (by positivity)
      have hlow_t : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) ≤
          (10569646080 * K_tot / (D * Real.pi) ^ (3 / 2 : ℝ)) / t := by
        rw [le_div_iff₀ ht_pos]
        calc ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) * t
            ≤ (K_tot * t ^ 4 * Real.exp (-t / 8)) * (t ^ 2 / (D * Real.pi) ^ (3 / 2 : ℝ)) * t :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRpi32 hε_R_nn) ht_pos.le
          _ = (K_tot / (D * Real.pi) ^ (3 / 2 : ℝ)) * (t ^ 7 * Real.exp (-t / 8)) := by ring
          _ ≤ (K_tot / (D * Real.pi) ^ (3 / 2 : ℝ)) * 10569646080 :=
              mul_le_mul_of_nonneg_left
                (west_rpow_seven_mul_exp_neg_div_8_le ht_pos) (by positivity)
          _ = 10569646080 * K_tot / (D * Real.pi) ^ (3 / 2 : ℝ) := by ring
      have htot_log : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) +
            2 * M_a * Real.sqrt (L ^ 3) / R_cut ≤ C_log / (3 * k + t / D) := by
        have h1 : (10569646080 * K_tot / (D * Real.pi) ^ (3 / 2 : ℝ)) / t +
              2 * M_a * Real.sqrt (L ^ 3) / R_cut =
            ((2 / D) * (10569646080 * K_tot / (D * Real.pi) ^ (3 / 2 : ℝ)) +
              4 * M_a * Real.sqrt (L ^ 3)) / (2 * (t / D)) := by
          dsimp only [R_cut]; field_simp [ht_pos.ne', hD_pos.ne']; ring
        have hC_ge : (2 / D) * (10569646080 * K_tot / (D * Real.pi) ^ (3 / 2 : ℝ)) +
            4 * M_a * Real.sqrt (L ^ 3) ≤ C_log := le_max_left _ _
        calc ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) + 2 * M_a * Real.sqrt (L ^ 3) / R_cut
            ≤ (10569646080 * K_tot / (D * Real.pi) ^ (3 / 2 : ℝ)) / t +
                2 * M_a * Real.sqrt (L ^ 3) / R_cut := add_le_add hlow_t le_rfl
          _ = ((2 / D) * (10569646080 * K_tot / (D * Real.pi) ^ (3 / 2 : ℝ)) +
                4 * M_a * Real.sqrt (L ^ 3)) / (2 * (t / D)) := h1
          _ ≤ ((2 / D) * (10569646080 * K_tot / (D * Real.pi) ^ (3 / 2 : ℝ)) +
                4 * M_a * Real.sqrt (L ^ 3)) / (3 * k + t / D) :=
              div_le_div_of_nonneg_left (by positivity) hden_pos h3k_le
          _ ≤ C_log / (3 * k + t / D) := div_le_div_of_nonneg_right hC_ge hden_pos.le
      have htot_comb : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) +
            2 * M_a * Real.sqrt (L ^ 3) / R_cut ≤
          C_holder * (1 + k) ^ 6 * δ ^ (1 / 3 : ℝ) + C_log / (3 * k + t / D) := by linarith
      exact hstab.trans (mul_le_mul_of_nonneg_right htot_comb hφ_nn)
    · -- **Subcase 2b (`t < t₀`):** Trivial Cauchy–Schwarz bound `2 M_a √(L³) ‖φ‖_{H¹}`!
      push Not at ht_big
      have hcs : |∫ x in boxSetND b3 L, (a x - b x) * φ x| ≤
          2 * M_a * Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ :=
        west_abs_integral_mul_le_embH1 hL (by positivity) (ha_c.sub hb_c) hdiff_bd hφ
      have hden_le_t0 : 3 * k + t / D ≤ 2 * (t₀ / D) := by
        have : 2 * (t / D) ≤ 2 * (t₀ / D) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht_big.le hD_pos.le) zero_le_two
        linarith
      have hC_ge : 4 * M_a * Real.sqrt (L ^ 3) * t₀ / D ≤ C_log := le_max_right _ _
      have hcoef : 2 * M_a * Real.sqrt (L ^ 3) ≤ C_log / (3 * k + t / D) := by
        rw [le_div_iff₀ hden_pos]
        calc 2 * M_a * Real.sqrt (L ^ 3) * (3 * k + t / D)
            ≤ 2 * M_a * Real.sqrt (L ^ 3) * (2 * (t₀ / D)) :=
              mul_le_mul_of_nonneg_left hden_le_t0 (by positivity)
          _ = 4 * M_a * Real.sqrt (L ^ 3) * t₀ / D := by ring
          _ ≤ C_log := hC_ge
      calc |∫ x in boxSetND b3 L, (a x - b x) * φ x|
          ≤ 2 * M_a * Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := hcs
        _ ≤ (C_holder * (1 + k) ^ 6 * δ ^ (1 / 3 : ℝ) + C_log / (3 * k + t / D)) *
              ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ :=
            mul_le_mul_of_nonneg_right (by linarith) hφ_nn

/-! ### Section 4: Local Partial-Data `Γ × Γ` Westervelt Probes (Regimes A & B) and Headline
Theorems 2 & 3 (Folded & Unweighted Interior `H⁻¹(Q_L)` Uniform-in-`k` Increasing Stability) -/

private lemma west_mem_closedBox3_coord {L : ℝ} {x : R3} (hx : x ∈ closedBox3 L) (j : Fin 3) :
    -L / 2 ≤ x j ∧ x j ≤ L / 2 := by
  rcases hx with ⟨t, ht, rfl⟩
  have h1 := ht j (Set.mem_univ j)
  have heq : (boxCoordEquiv b3 t) j = t j := by rw [← sl_inner_b3 j, boxCoordEquiv_inner]
  rw [heq]; exact ⟨by linarith [h1.1], h1.2⟩

private lemma west_mem_closedBox3_of_coord {L : ℝ} {x : R3}
    (h : ∀ j : Fin 3, -L / 2 ≤ x j ∧ x j ≤ L / 2) : x ∈ closedBox3 L := by
  refine ⟨fun j => x j, fun j _ => ⟨by linarith [(h j).1], (h j).2⟩, ?_⟩
  ext j; rw [← sl_inner_b3 j, boxCoordEquiv_inner]

/-- **Unified `Γ × Γ` Weighted `(1 - cos(2 α (x 0 + L / 2)))` Westervelt Fourier Bound:**
From any 3-tuple of face-vanishing Helmholtz probes with vertical frequencies `(α, α, α_f)`,
the noisy `Γ × Γ` Westervelt weak `H¹` DtN bound directly controls
`‖∫_{Q_L} (a - b) sin(α_f (x 0 + L/2)) (1 - cos(2 α (x 0 + L/2))) e^{i ⟪η', x⟫}‖`! -/
theorem pdWest_weighted_one_sub_cos_of_decomp
    {L M_a k B Λ ε δ α α_f : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMa : 0 ≤ M_a) (hB1 : 1 ≤ B) (hΛ : 0 ≤ Λ) (hε : 0 < ε) (hδ : 0 ≤ δ)
    {a b : R3 → ℝ} (ha_c : Continuous a) (hb_c : Continuous b)
    (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a) (hb_b : ∀ x ∈ closedBox3 L, |b x| ≤ M_a)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_f : VanishesFace0 L g) (_hh_f : VanishesFace0 L h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k),
      |weakWesterveltDtN hL hk hMa ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakWesterveltDtN hL hk hMa hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    (η' : R3) (av bv : Fin 3 → R3)
    (hav0 : ∀ j : Fin 3, av j 0 = 0)
    (hbv0 : ∀ j : Fin 3, bv j 0 = 0)
    (hsum_a : ∑ j : Fin 3, av j = η')
    (hsum_b : ∑ j : Fin 3, bv j = 0)
    (horth : ∀ j : Fin 3, ⟪av j, bv j⟫_ℝ = 0)
    (hhelm_norm : ∀ j : Fin 3,
      (if j.1 < 2 then α else α_f) ^ 2 + ‖av j‖ ^ 2 - ‖bv j‖ ^ 2 = k ^ 2)
    (hexp_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, Real.exp ⟪bv j, x⟫_ℝ ≤ B)
    (hgrad0 : α ^ 2 + 2 * (‖av 0‖ ^ 2 + ‖bv 0‖ ^ 2) ≤ Λ ^ 2)
    (hsmall_eps : ε * 2 * B ≤ westerveltRadius L M_a k) :
    let W : R3 → ℝ := fun x => (a x - b x) * Real.sin (α_f * (x 0 + L / 2))
    let H : ℝ := Real.sqrt (L ^ 3) * (1 + Λ) * B
    ‖∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
        ((1 - Real.cos (2 * α * (x 0 + L / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪η', x⟫_ℝ : ℂ))‖ ≤
      16 * ((2 / (k ^ 2 * ε ^ 2)) * (δ * H) +
        2 * (L ^ 3 * B * westErrConst L M_a k * (4 * B) ^ 3) * ε) := by
  intro W H
  have hB0 : 0 ≤ B := by linarith
  let a₀v : Fin 3 → ℝ := fun j => if j.1 < 2 then α else α_f
  have ha₀_0 : a₀v 0 = α := rfl
  have hsin_prod : ∀ x : R3,
      ∏ j : Fin 3, Real.sin (a₀v j * (x 0 + L / 2)) =
        Real.sin (α * (x 0 + L / 2)) ^ 2 * Real.sin (α_f * (x 0 + L / 2)) := fun x => by
    rw [Fin.prod_univ_three]
    change Real.sin (α * (x 0 + L / 2)) * Real.sin (α * (x 0 + L / 2)) *
      Real.sin (α_f * (x 0 + L / 2)) = _
    ring
  have hbranch : ∀ σ : Fin 3 → Bool,
      |∫ x in boxSetND b3 L, (a x - b x) *
          ∏ j : Fin 3, faceHelmProbe L (a₀v j) (av j) (bv j) (σ j) x| ≤
        (2 / (k ^ 2 * ε ^ 2)) * (δ * H) +
          2 * (L ^ 3 * B * westErrConst L M_a k * (4 * B) ^ 3) * ε := by
    intro σ
    have hprod_eq : ∀ x : R3,
        (a x - b x) * ∏ j : Fin 3, faceHelmProbe L (a₀v j) (av j) (bv j) (σ j) x =
        (a x - b x) * faceHelmProbe L (a₀v 0) (av 0) (bv 0) (σ 0) x *
          ∏ i : Fin 2, faceHelmProbe L (a₀v i.succ) (av i.succ) (bv i.succ) (σ i.succ) x :=
      fun x => by rw [Fin.prod_univ_succ]; ring
    simp_rw [hprod_eq]
    have hH1_0 : ‖embH1 L hL (faceHelmProbe L (a₀v 0) (av 0) (bv 0) (σ 0))
        ((contDiff_faceHelmProbe L (a₀v 0) (av 0) (bv 0) (σ 0)).of_le (by norm_num))‖ ≤ H := by
      rw [ha₀_0]
      exact norm_embH1_faceHelmProbe_le hL hB0 hΛ (hav0 0) (hbv0 0) (hexp_b 0) hgrad0 (σ 0)
    refine westervelt_second_order_linearization_bound hL hk hMa hB0 hε
      (mul_nonneg hδ (by dsimp only [H]; positivity)) ha_c hb_c ha_b hb_b
      (contDiff_faceHelmProbe L (a₀v 0) (av 0) (bv 0) (σ 0))
      (fun x _ => helmOpR_faceHelmProbe_eq_zero (hav0 0) (hbv0 0) (horth 0) (hhelm_norm 0) (σ 0) x)
      (fun x hx => abs_faceHelmProbe_le (σ 0) (hexp_b 0 x hx))
      (fun i => contDiff_faceHelmProbe L (a₀v i.succ) (av i.succ) (bv i.succ) (σ i.succ))
      (fun i x _ => helmOpR_faceHelmProbe_eq_zero (hav0 i.succ) (hbv0 i.succ)
        (horth i.succ) (hhelm_norm i.succ) (σ i.succ) x)
      (fun i x hx => abs_faceHelmProbe_le (σ i.succ) (hexp_b i.succ x hx))
      hsmall_eps (fun S => ?_)
    dsimp only
    have hgS_f : VanishesFace0 L
        (fun x => ε * ∑ i ∈ S, faceHelmProbe L (a₀v i.succ) (av i.succ) (bv i.succ) (σ i.succ) x) :=
      fun x hx => by
        change ε * ∑ i ∈ S,
          faceHelmProbe L (a₀v i.succ) (av i.succ) (bv i.succ) (σ i.succ) x = 0
        have h0 : ∀ i ∈ S, faceHelmProbe L (a₀v i.succ) (av i.succ) (bv i.succ) (σ i.succ) x = 0 :=
          fun i _ => faceHelmProbe_vanishesFace0 L (a₀v i.succ) (av i.succ) (bv i.succ) (σ i.succ)
            x hx
        rw [Finset.sum_eq_zero h0, mul_zero]
    have hh_f := faceHelmProbe_vanishesFace0 L (a₀v 0) (av 0) (bv 0) (σ 0)
    exact (hDtN _ _ _ (contDiff_faceHelmProbe L (a₀v 0) (av 0) (bv 0) (σ 0)) hgS_f hh_f _).trans
      (mul_le_mul_of_nonneg_left hH1_0 hδ)
  have hX : MeasurableSet (boxSetND b3 L) := measurableSet_boxSetND b3 L
  have htrig : ∀ t : ℝ, 1 - Real.cos (2 * t) = 2 * Real.sin t ^ 2 := fun t => by
    have h1 := Real.cos_two_mul' t
    have h2 := Real.sin_sq_add_cos_sq t
    linarith
  have hpt : ∀ x : R3,
      ((W x : ℝ) : ℂ) * ((1 - Real.cos (2 * α * (x 0 + L / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪η', x⟫_ℝ : ℂ)) =
      (2 : ℂ) * ∑ σ : Fin 3 → Bool,
        (∏ j : Fin 3, if σ j then (1 : ℂ) else Complex.I) *
          (((a x - b x) * ∏ j : Fin 3,
            faceHelmProbe L (a₀v j) (av j) (bv j) (σ j) x : ℝ) : ℂ) := fun x => by
    have hcos_eq : 1 - Real.cos (2 * α * (x 0 + L / 2)) = 2 * Real.sin (α * (x 0 + L / 2)) ^ 2 := by
      have harg : 2 * α * (x 0 + L / 2) = 2 * (α * (x 0 + L / 2)) := by ring
      rw [harg, htrig]
    have hprod_face : ∀ σ : Fin 3 → Bool,
        ∏ j : Fin 3, faceHelmProbe L (a₀v j) (av j) (bv j) (σ j) x =
          (∏ j : Fin 3, Real.sin (a₀v j * (x 0 + L / 2))) *
          ∏ j : Fin 3, helmExpProbe (av j) (bv j) (σ j) x := fun σ => by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      cases σ j <;> rfl
    have hexp_eq := cexp_I_sum_eq_harmExp_bool_sum av bv hsum_b x
    rw [hsum_a] at hexp_eq
    rw [hcos_eq, hexp_eq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hprod_face σ, hsin_prod x]; dsimp only [W]; push_cast; ring
  have hrew : ∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
        ((1 - Real.cos (2 * α * (x 0 + L / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪η', x⟫_ℝ : ℂ)) =
      (2 : ℂ) * ∑ σ : Fin 3 → Bool,
        (∏ j : Fin 3, if σ j then (1 : ℂ) else Complex.I) *
          ((∫ x in boxSetND b3 L, (a x - b x) *
            ∏ j : Fin 3, faceHelmProbe L (a₀v j) (av j) (bv j) (σ j) x : ℝ) : ℂ) := by
    rw [setIntegral_congr_fun hX fun x _ => hpt x, integral_const_mul, sl_integral_finset_sum]
    · congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [integral_const_mul]; congr 1; exact integral_ofReal
    · intro σ _
      exact integrableOn_boxSetND_of_continuousC b3 L
        (continuous_const.mul (Complex.continuous_ofReal.comp
          ((ha_c.sub hb_c).mul (sl_cont_finset_prod Finset.univ fun j _ =>
            (contDiff_faceHelmProbe L (a₀v j) (av j) (bv j) (σ j)).continuous))))
  rw [hrew, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hcard : ((Finset.univ : Finset (Fin 3 → Bool)).card : ℝ) = 8 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_num
  have hsum_le : ‖∑ σ : Fin 3 → Bool,
        (∏ j : Fin 3, if σ j then (1 : ℂ) else Complex.I) *
          ((∫ x in boxSetND b3 L, (a x - b x) *
            ∏ j : Fin 3, faceHelmProbe L (a₀v j) (av j) (bv j) (σ j) x : ℝ) : ℂ)‖ ≤
      8 * ((2 / (k ^ 2 * ε ^ 2)) * (δ * H) +
        2 * (L ^ 3 * B * westErrConst L M_a k * (4 * B) ^ 3) * ε) := by
    calc ‖∑ σ : Fin 3 → Bool,
          (∏ j : Fin 3, if σ j then (1 : ℂ) else Complex.I) *
            ((∫ x in boxSetND b3 L, (a x - b x) *
              ∏ j : Fin 3, faceHelmProbe L (a₀v j) (av j) (bv j) (σ j) x : ℝ) : ℂ)‖
        ≤ ∑ σ : Fin 3 → Bool, ‖(∏ j : Fin 3, if σ j then (1 : ℂ) else Complex.I) *
            ((∫ x in boxSetND b3 L, (a x - b x) *
              ∏ j : Fin 3, faceHelmProbe L (a₀v j) (av j) (bv j) (σ j) x : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _σ : Fin 3 → Bool, ((2 / (k ^ 2 * ε ^ 2)) * (δ * H) +
            2 * (L ^ 3 * B * westErrConst L M_a k * (4 * B) ^ 3) * ε) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [norm_mul, norm_prod]
          have hunit : ∏ j : Fin 3, ‖if σ j then (1 : ℂ) else Complex.I‖ = 1 := by
            refine Finset.prod_eq_one fun j _ => ?_; cases σ j <;> simp
          rw [hunit, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact hbranch σ
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  linarith

private def pdWestFillA (L k : ℝ) : R3 :=
  Real.sqrt (k ^ 2 - (Real.pi / (2 * L)) ^ 2) • b3 1

private lemma pdWestFillA_coord0 (L k : ℝ) : pdWestFillA L k 0 = 0 := by
  simp [pdWestFillA, b3, EuclideanSpace.basisFun_apply]

private lemma pdWestFillA_norm_sq {L k : ℝ} (hL : 0 < L) (hk_ge : Real.pi / L ≤ k) :
    (Real.pi / (2 * L)) ^ 2 + ‖pdWestFillA L k‖ ^ 2 = k ^ 2 := by
  unfold pdWestFillA
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), b3.orthonormal.1 1, mul_one]
  have hle : Real.pi / (2 * L) ≤ k := by
    have h1 : Real.pi / (2 * L) ≤ Real.pi / L :=
      div_le_div_of_nonneg_left Real.pi_pos.le hL (by linarith)
    linarith
  have hsq : (Real.pi / (2 * L)) ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
  rw [Real.sq_sqrt (by linarith)]; ring

private lemma norm_pdWestFillA_le {L k : ℝ} (hL : 0 < L) (hk_ge : Real.pi / L ≤ k) :
    ‖pdWestFillA L k‖ ≤ k := by
  have hsq := pdWestFillA_norm_sq hL hk_ge
  have hk_nn : 0 ≤ k := le_trans (by positivity) hk_ge
  nlinarith [norm_nonneg (pdWestFillA L k), sq_nonneg (Real.pi / (2 * L))]

/-- Explicit `k`-independent low-frequency Hölder constant for partial-data `Γ × Γ` 3D Westervelt
stability. -/
def pdWestLowFreqConst (L M_a : ℝ) : ℝ :=
  max (32 * (3 * (L / Real.pi) ^ 2 * Real.sqrt (L ^ 3) + 64 * L ^ 3 * westErrPolyCoeff L M_a))
    (320 * M_a * L ^ 3 * (helmGreenPolyCoeff L * M_a + M_a + 1))

lemma pdWestLowFreqConst_nonneg {L M_a : ℝ} (hL : 0 < L) (_hMa : 0 ≤ M_a) :
    0 ≤ pdWestLowFreqConst L M_a := by
  unfold pdWestLowFreqConst
  have := westErrPolyCoeff_nonneg L M_a
  exact le_trans (by positivity) (le_max_left _ _)

/-- **PARTIAL-DATA REGIME A (Zero-Growth Real Face-Vanishing Probes for 3D Westervelt on
`|α| ≤ k / 2`, `‖η'‖ ≤ k / 2`):**
Unconditional polynomial-in-`k` Hölder stability `pdWestLowFreqConst L M_a * (1 + k)⁴ * δ^{1/3}`! -/
theorem pdWest_one_sub_cos_holder_low_freq
    {L M_a k δ α : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hk_ge : Real.pi / L ≤ k)
    (hMa : 0 ≤ M_a) (hδ_pos : 0 < δ)
    {a b : R3 → ℝ} (ha_c : Continuous a) (hb_c : Continuous b)
    (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a) (hb_b : ∀ x ∈ closedBox3 L, |b x| ≤ M_a)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_f : VanishesFace0 L g) (_hh_f : VanishesFace0 L h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k),
      |weakWesterveltDtN hL hk hMa ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakWesterveltDtN hL hk hMa hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {η' : R3} (hη'0 : η' 0 = 0) (hα : |α| ≤ k / 2) (hη' : ‖η'‖ ≤ k / 2) :
    let W : R3 → ℝ := fun x => (a x - b x) * Real.sin ((Real.pi / (2 * L)) * (x 0 + L / 2))
    ‖∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
        ((1 - Real.cos (2 * α * (x 0 + L / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪η', x⟫_ℝ : ℂ))‖ ≤
      pdWestLowFreqConst L M_a * (1 + k) ^ 4 * δ ^ (1 / 3 : ℝ) := by
  intro W
  set ε₀ : ℝ := δ ^ (1 / 3 : ℝ)
  have hε₀_pos : 0 < ε₀ := Real.rpow_pos_of_pos hδ_pos _
  set R_k : ℝ := westerveltRadius L M_a k
  have hRk_pos : 0 < R_k := westerveltRadius_pos hMa hk.1.le
  have hinv_k2 : 1 / k ^ 2 ≤ (L / Real.pi) ^ 2 := by
    have h1 : (Real.pi / L) ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (by positivity) hk_ge 2
    have h2 : 1 / k ^ 2 ≤ 1 / (Real.pi / L) ^ 2 := one_div_le_one_div_of_le (by positivity) h1
    have h3 : 1 / (Real.pi / L) ^ 2 = (L / Real.pi) ^ 2 := by
      field_simp [Real.pi_pos.ne', hL.ne']
    linarith
  by_cases hsm : ε₀ * 2 ≤ R_k
  · set v_fill : R3 := pdWestFillA L k
    set ζ' : R3 := η' - v_fill
    have hζ0 : ζ' 0 = 0 := by change η' 0 - v_fill 0 = 0; rw [hη'0, pdWestFillA_coord0, sub_zero]
    have hζ_norm : ‖ζ'‖ ≤ (3 / 2 : ℝ) * k :=
      (norm_sub_le η' v_fill).trans (by linarith [norm_pdWestFillA_le hL hk_ge])
    set r_tan : ℝ := Real.sqrt (k ^ 2 - α ^ 2)
    have hα_sq : α ^ 2 ≤ k ^ 2 / 4 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg α) hα 2; rw [sq_abs] at h1; linarith
    have hrtan_sq : r_tan ^ 2 = k ^ 2 - α ^ 2 := Real.sq_sqrt (by nlinarith)
    have hζ_le_2r : ‖ζ'‖ ≤ 2 * r_tan := by
      have hsq : ‖ζ'‖ ^ 2 ≤ (2 * r_tan) ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hζ_norm 2; nlinarith [hrtan_sq, hα_sq]
      nlinarith [norm_nonneg ζ', Real.sqrt_nonneg (k ^ 2 - α ^ 2)]
    obtain ⟨u, v, hu0, hv0, huv_sum, hu_norm, hv_norm⟩ :=
      exists_tan_pair_sum_eq (Real.sqrt_nonneg _) hζ0 hζ_le_2r
    let av : Fin 3 → R3 := ![u, v, v_fill]
    let bv : Fin 3 → R3 := fun _ => 0
    have hav0 : ∀ j : Fin 3, av j 0 = 0 := fun j => by
      fin_cases j
      · exact hu0
      · exact hv0
      · exact pdWestFillA_coord0 L k
    have hsum_a : ∑ j : Fin 3, av j = η' := by
      rw [Fin.sum_univ_three]; change u + v + v_fill = η'; rw [huv_sum]; dsimp only [ζ']; abel
    have hhelm_norm : ∀ j : Fin 3,
        (if j.1 < 2 then α else Real.pi / (2 * L)) ^ 2 + ‖av j‖ ^ 2 - ‖bv j‖ ^ 2 = k ^ 2 := by
      intro j
      simp only [bv, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      fin_cases j
      · change α ^ 2 + ‖u‖ ^ 2 = k ^ 2; rw [hu_norm, hrtan_sq]; ring
      · change α ^ 2 + ‖v‖ ^ 2 = k ^ 2; rw [hv_norm, hrtan_sq]; ring
      · change (Real.pi / (2 * L)) ^ 2 + ‖v_fill‖ ^ 2 = k ^ 2
        exact pdWestFillA_norm_sq hL hk_ge
    have hgrad0 : α ^ 2 + 2 * (‖av 0‖ ^ 2 + ‖bv 0‖ ^ 2) ≤ (2 * (1 + k)) ^ 2 := by
      change α ^ 2 + 2 * (‖u‖ ^ 2 + ‖(0 : R3)‖ ^ 2) ≤ (2 * (1 + k)) ^ 2
      rw [hu_norm, hrtan_sq, norm_zero]; nlinarith [sq_nonneg α, hk.1]
    have hfb := pdWest_weighted_one_sub_cos_of_decomp (B := 1) (Λ := 2 * (1 + k)) (ε := ε₀)
      (α := α) (α_f := Real.pi / (2 * L)) hL hk hMa le_rfl (by linarith [hk.1]) hε₀_pos hδ_pos.le
      ha_c hb_c ha_b hb_b hDtN η' av bv hav0 (fun _ => rfl) hsum_a
      (by simp [bv]) (fun _ => by simp [bv]) hhelm_norm (fun _ _ _ => by simp [bv]) hgrad0
      (by simpa [R_k] using hsm)
    dsimp only at hfb
    have hδ_div : δ / ε₀ ^ 2 = ε₀ := by
      have h1 : ε₀ ^ 2 = δ ^ (2 / 3 : ℝ) := by
        dsimp only [ε₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul hδ_pos.le]; congr 1; norm_num
      calc δ / ε₀ ^ 2 = δ ^ (1 : ℝ) / δ ^ (2 / 3 : ℝ) := by rw [Real.rpow_one, h1]
        _ = δ ^ ((1 : ℝ) - 2 / 3) := (Real.rpow_sub hδ_pos _ _).symm
        _ = ε₀ := by dsimp only [ε₀]; congr 1; norm_num
    have h12k : 1 + 2 * (1 + k) ≤ 3 * (1 + k) ^ 4 := by
      have h1 : (1 : ℝ) ≤ (1 + k) ^ 3 := by
        simpa using pow_le_pow_left₀ zero_le_one (by linarith [hk.1] : (1 : ℝ) ≤ 1 + k) 3
      have h2 : 1 + 2 * (1 + k) ≤ 3 * (1 + k) := by linarith [hk.1]
      have h3 : 3 * (1 + k) ≤ 3 * (1 + k) * (1 + k) ^ 3 :=
        le_mul_of_one_le_right (by linarith [hk.1]) h1
      have h4 : 3 * (1 + k) * (1 + k) ^ 3 = 3 * (1 + k) ^ 4 := by ring
      linarith
    have hErr := westErrConst_le_poly (M_a := M_a) hL hk.1.le
    have hrew : 16 * ((2 / (k ^ 2 * ε₀ ^ 2)) * (δ * (Real.sqrt (L ^ 3) * (1 + 2 * (1 + k)) * 1)) +
          2 * (L ^ 3 * 1 * westErrConst L M_a k * (4 * 1) ^ 3) * ε₀) =
        32 * ((1 / k ^ 2) * (1 + 2 * (1 + k)) * Real.sqrt (L ^ 3) +
          64 * L ^ 3 * westErrConst L M_a k) * ε₀ := by
      have ht1 : (2 / (k ^ 2 * ε₀ ^ 2)) * (δ * (Real.sqrt (L ^ 3) * (1 + 2 * (1 + k)) * 1)) =
          2 * ((1 / k ^ 2) * (1 + 2 * (1 + k)) * Real.sqrt (L ^ 3)) * (δ / ε₀ ^ 2) := by ring
      rw [ht1, hδ_div]; ring
    rw [hrew] at hfb
    have hA : (1 / k ^ 2) * (1 + 2 * (1 + k)) * Real.sqrt (L ^ 3) ≤
        3 * (L / Real.pi) ^ 2 * Real.sqrt (L ^ 3) * (1 + k) ^ 4 := by
      have h1 := mul_le_mul hinv_k2 h12k (by linarith [hk.1]) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (L ^ 3))
      linarith
    have hB : 64 * L ^ 3 * westErrConst L M_a k ≤
        64 * L ^ 3 * westErrPolyCoeff L M_a * (1 + k) ^ 4 := by
      have := mul_le_mul_of_nonneg_left hErr (by positivity : 0 ≤ 64 * L ^ 3)
      linarith
    have hcoeff_le : 32 * (3 * (L / Real.pi) ^ 2 * Real.sqrt (L ^ 3) +
        64 * L ^ 3 * westErrPolyCoeff L M_a) ≤ pdWestLowFreqConst L M_a := le_max_left _ _
    calc ‖∫ x in boxSetND b3 L, _‖
        ≤ 32 * ((1 / k ^ 2) * (1 + 2 * (1 + k)) * Real.sqrt (L ^ 3) +
            64 * L ^ 3 * westErrConst L M_a k) * ε₀ := hfb
      _ ≤ 32 * ((3 * (L / Real.pi) ^ 2 * Real.sqrt (L ^ 3) +
            64 * L ^ 3 * westErrPolyCoeff L M_a) * (1 + k) ^ 4) * ε₀ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hε₀_pos.le
          linarith
      _ = (32 * (3 * (L / Real.pi) ^ 2 * Real.sqrt (L ^ 3) +
            64 * L ^ 3 * westErrPolyCoeff L M_a)) * (1 + k) ^ 4 * ε₀ := by ring
      _ ≤ pdWestLowFreqConst L M_a * (1 + k) ^ 4 * ε₀ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcoeff_le (by positivity)) hε₀_pos.le
  · push Not at hsm
    have hvol : volume (boxSetND b3 L) = ENNReal.ofReal (L ^ 3) := volume_boxSetND b3 hL
    have hW_c : Continuous W :=
      (ha_c.sub hb_c).mul (contDiff_sin_x0_shift L (Real.pi / (2 * L))).continuous
    have hfc : Continuous (fun x : R3 => ((W x : ℝ) : ℂ) *
        ((1 - Real.cos (2 * α * (x 0 + L / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪η', x⟫_ℝ : ℂ))) :=
      ((Complex.continuous_ofReal.comp hW_c).mul
        (Complex.continuous_ofReal.comp (continuous_const.sub
          (Real.continuous_cos.comp (continuous_const.mul
            (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).add continuous_const)))))).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (innerSL ℝ η').continuous)))
    have htriv : ‖∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
        ((1 - Real.cos (2 * α * (x 0 + L / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪η', x⟫_ℝ : ℂ))‖ ≤ 4 * M_a * L ^ 3 := by
      refine (norm_integral_le_integral_norm _).trans
        ((setIntegral_mono_on (integrableOn_boxSetND_of_continuousR b3 L hfc.norm)
          (integrableOn_boxSetND_of_continuousR b3 L (f := fun _ => 4 * M_a) continuous_const)
          (measurableSet_boxSetND b3 L) fun x hx => ?_).trans_eq ?_)
      · have hcl := boxSetND_subset_closedBox3 L hx
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        have he1 : ‖Complex.exp (Complex.I * (⟪η', x⟫_ℝ : ℂ))‖ = 1 := by
          rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
        rw [he1, mul_one]
        have hW_bd : |W x| ≤ 2 * M_a := by
          dsimp only [W]; rw [abs_mul]
          have h1 : |a x - b x| ≤ 2 * M_a :=
            (abs_sub _ _).trans (by linarith [ha_b x hcl, hb_b x hcl])
          exact (mul_le_mul h1 (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans_eq
            (mul_one _)
        have hcos_bd : |1 - Real.cos (2 * α * (x 0 + L / 2))| ≤ 2 := by
          have := Real.abs_cos_le_one (2 * α * (x 0 + L / 2))
          rw [abs_le] at this ⊢; constructor <;> linarith
        calc |W x| * |1 - Real.cos (2 * α * (x 0 + L / 2))|
            ≤ (2 * M_a) * 2 := mul_le_mul hW_bd hcos_bd (abs_nonneg _) (by positivity)
          _ = 4 * M_a := by ring
      · rw [setIntegral_const, smul_eq_mul, Measure.real, hvol,
          ENNReal.toReal_ofReal (by positivity)]; ring
    have h1_le : (1 : ℝ) ≤ R_k⁻¹ * 2 * ε₀ := by
      have h1 : R_k / R_k ≤ (ε₀ * 2) / R_k := div_le_div_of_nonneg_right hsm.le hRk_pos.le
      rw [div_self hRk_pos.ne'] at h1; exact h1.trans_eq (by ring)
    have hRinv := westerveltRadius_inv_le_poly hL hMa hk.1.le
    have hcoeff_le : 320 * M_a * L ^ 3 * (helmGreenPolyCoeff L * M_a + M_a + 1) ≤
        pdWestLowFreqConst L M_a := le_max_right _ _
    calc ‖∫ x in boxSetND b3 L, _‖
        ≤ 4 * M_a * L ^ 3 := htriv
      _ = (4 * M_a * L ^ 3) * 1 := (mul_one _).symm
      _ ≤ (4 * M_a * L ^ 3) * (R_k⁻¹ * 2 * ε₀) := mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = 8 * M_a * L ^ 3 * R_k⁻¹ * ε₀ := by ring
      _ ≤ 8 * M_a * L ^ 3 *
            (40 * (helmGreenPolyCoeff L * M_a + M_a + 1) * (1 + k) ^ 4) * ε₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRinv (by positivity)) hε₀_pos.le
      _ = (320 * M_a * L ^ 3 * (helmGreenPolyCoeff L * M_a + M_a + 1)) * (1 + k) ^ 4 * ε₀ := by
          ring
      _ ≤ pdWestLowFreqConst L M_a * (1 + k) ^ 4 * ε₀ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcoeff_le (by positivity)) hε₀_pos.le

private lemma west_abs_sum_le_two_norm {v : R3} (hv0 : v 0 = 0) :
    |v 1| + |v 2| ≤ 2 * ‖v‖ := by
  have hn : ‖v‖ ^ 2 = v 1 ^ 2 + v 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs, hv0]
  have hsq : (|v 1| + |v 2|) ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
    nlinarith [sq_nonneg (|v 1| - |v 2|), sq_abs (v 1), sq_abs (v 2)]
  nlinarith [abs_nonneg (v 1), abs_nonneg (v 2), norm_nonneg v]

/-- **PARTIAL-DATA REGIME B (`k`-Free Evanescent Exponent Bound for 3D Westervelt for ARBITRARY
`α, η'`):**
Growth factor `B = exp(L (|α| + ‖η'‖))` has ZERO `k`-dependence! -/
theorem pdWest_one_sub_cos_cgo_bound
    {L M_a k ε δ α : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hk_ge : Real.pi / L ≤ k)
    (hMa : 0 ≤ M_a) (hε : 0 < ε) (hδ : 0 ≤ δ)
    {a b : R3 → ℝ} (ha_c : Continuous a) (hb_c : Continuous b)
    (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a) (hb_b : ∀ x ∈ closedBox3 L, |b x| ≤ M_a)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_f : VanishesFace0 L g) (_hh_f : VanishesFace0 L h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k),
      |weakWesterveltDtN hL hk hMa ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakWesterveltDtN hL hk hMa hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {η' : R3} (hη'0 : η' 0 = 0)
    (hsmall_eps : ε * 2 * Real.exp (L * (|α| + ‖η'‖)) ≤ westerveltRadius L M_a k) :
    let W : R3 → ℝ := fun x => (a x - b x) * Real.sin ((Real.pi / (2 * L)) * (x 0 + L / 2))
    let B : ℝ := Real.exp (L * (|α| + ‖η'‖))
    let H : ℝ := Real.sqrt (L ^ 3) * (1 + 2 * (1 + k + |α| + ‖η'‖)) * B
    ‖∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
        ((1 - Real.cos (2 * α * (x 0 + L / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪η', x⟫_ℝ : ℂ))‖ ≤
      16 * ((2 / (k ^ 2 * ε ^ 2)) * (δ * H) +
        2 * (L ^ 3 * B * westErrConst L M_a k * (4 * B) ^ 3) * ε) := by
  intro W B H
  have hB1 : 1 ≤ B := Real.one_le_exp (by positivity)
  have hΛ_nn : 0 ≤ 2 * (1 + k + |α| + ‖η'‖) := by have := hk.1; positivity
  set v_fill : R3 := pdWestFillA L k
  set ζ' : R3 := η' - v_fill
  have hζ0 : ζ' 0 = 0 := by change η' 0 - v_fill 0 = 0; rw [hη'0, pdWestFillA_coord0, sub_zero]
  have hζ_norm : ‖ζ'‖ ≤ ‖η'‖ + k :=
    (norm_sub_le η' v_fill).trans (by linarith [norm_pdWestFillA_le hL hk_ge])
  by_cases hsub : α ^ 2 + ‖ζ'‖ ^ 2 / 4 ≤ k ^ 2
  · set r_tan : ℝ := Real.sqrt (k ^ 2 - α ^ 2)
    have hrtan_sq : r_tan ^ 2 = k ^ 2 - α ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg ‖ζ'‖])
    have hζ_le_2r : ‖ζ'‖ ≤ 2 * r_tan := by
      have hsq : ‖ζ'‖ ^ 2 ≤ (2 * r_tan) ^ 2 := by nlinarith [hrtan_sq]
      nlinarith [norm_nonneg ζ', Real.sqrt_nonneg (k ^ 2 - α ^ 2)]
    obtain ⟨u, v, hu0, hv0, huv_sum, hu_norm, hv_norm⟩ :=
      exists_tan_pair_sum_eq (Real.sqrt_nonneg _) hζ0 hζ_le_2r
    let av : Fin 3 → R3 := ![u, v, v_fill]
    let bv : Fin 3 → R3 := fun _ => 0
    have hav0 : ∀ j : Fin 3, av j 0 = 0 := fun j => by
      fin_cases j
      · exact hu0
      · exact hv0
      · exact pdWestFillA_coord0 L k
    have hsum_a : ∑ j : Fin 3, av j = η' := by
      rw [Fin.sum_univ_three]; change u + v + v_fill = η'; rw [huv_sum]; dsimp only [ζ']; abel
    have hhelm_norm : ∀ j : Fin 3,
        (if j.1 < 2 then α else Real.pi / (2 * L)) ^ 2 + ‖av j‖ ^ 2 - ‖bv j‖ ^ 2 = k ^ 2 := by
      intro j
      simp only [bv, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      fin_cases j
      · change α ^ 2 + ‖u‖ ^ 2 = k ^ 2; rw [hu_norm, hrtan_sq]; ring
      · change α ^ 2 + ‖v‖ ^ 2 = k ^ 2; rw [hv_norm, hrtan_sq]; ring
      · change (Real.pi / (2 * L)) ^ 2 + ‖v_fill‖ ^ 2 = k ^ 2
        exact pdWestFillA_norm_sq hL hk_ge
    have hgrad0 : α ^ 2 + 2 * (‖av 0‖ ^ 2 + ‖bv 0‖ ^ 2) ≤ (2 * (1 + k + |α| + ‖η'‖)) ^ 2 := by
      change α ^ 2 + 2 * (‖u‖ ^ 2 + ‖(0 : R3)‖ ^ 2) ≤ _
      rw [hu_norm, hrtan_sq, norm_zero]
      nlinarith [sq_nonneg α, hk.1, abs_nonneg α, norm_nonneg η']
    exact pdWest_weighted_one_sub_cos_of_decomp (B := B) (Λ := 2 * (1 + k + |α| + ‖η'‖))
      (ε := ε) (α := α) (α_f := Real.pi / (2 * L)) hL hk hMa hB1 hΛ_nn hε hδ ha_c hb_c ha_b hb_b
      hDtN η' av bv hav0 (fun _ => rfl) hsum_a (by simp [bv]) (fun _ => by simp [bv])
      hhelm_norm (fun _ _ _ => by simp [bv, hB1]) hgrad0 hsmall_eps
  · push Not at hsub
    set u_half : R3 := (1 / 2 : ℝ) • ζ'
    have hu0 : u_half 0 = 0 := by change (1 / 2 : ℝ) * ζ' 0 = 0; rw [hζ0, mul_zero]
    have hu_norm : ‖u_half‖ = ‖ζ'‖ / 2 := by
      dsimp only [u_half]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; ring
    set η_ev : ℝ := Real.sqrt (α ^ 2 + ‖ζ'‖ ^ 2 / 4 - k ^ 2)
    have hηev_sq : η_ev ^ 2 = α ^ 2 + ‖ζ'‖ ^ 2 / 4 - k ^ 2 := Real.sq_sqrt (by linarith)
    have hηev_nn : 0 ≤ η_ev := Real.sqrt_nonneg _
    have hηev_le : η_ev ≤ |α| + ‖η'‖ := by
      have hsq : η_ev ^ 2 ≤ (|α| + ‖η'‖) ^ 2 := by
        rw [hηev_sq]
        have hζsq : ‖ζ'‖ ^ 2 ≤ (‖η'‖ + k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hζ_norm 2
        have hmir : (‖η'‖ + k) ^ 2 / 4 - k ^ 2 ≤ ‖η'‖ ^ 2 / 2 := by
          nlinarith [sq_nonneg (‖η'‖ - k), norm_nonneg η', hk.1]
        nlinarith [sq_abs α, abs_nonneg α, norm_nonneg η']
      nlinarith [abs_nonneg α, norm_nonneg η']
    set w_unit : R3 :=
      if ζ' = 0 then b3 1 else (‖ζ'‖⁻¹) • WithLp.toLp 2 ![0, -ζ' 2, ζ' 1]
    have hw_unit0 : w_unit 0 = 0 := by
      dsimp only [w_unit]; split_ifs
      · simp [b3, EuclideanSpace.basisFun_apply]
      · simp
    have hw_unit_norm : ‖w_unit‖ = 1 := by
      dsimp only [w_unit]; split_ifs with hz
      · exact b3.orthonormal.1 1
      · have hpos : 0 < ‖ζ'‖ := norm_pos_iff.mpr hz
        have hrot_sq : ‖(WithLp.toLp 2 ![0, -ζ' 2, ζ' 1] : R3)‖ ^ 2 = ‖ζ'‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_three, Fin.sum_univ_three]
          simp [Real.norm_eq_abs, sq_abs, hζ0]; ring
        have hrot : ‖(WithLp.toLp 2 ![0, -ζ' 2, ζ' 1] : R3)‖ = ‖ζ'‖ := by
          nlinarith [norm_nonneg (WithLp.toLp 2 ![0, -ζ' 2, ζ' 1] : R3), norm_nonneg ζ']
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), hrot,
          inv_mul_cancel₀ hpos.ne']
    have hw_unit_orth : ⟪ζ', w_unit⟫_ℝ = 0 := by
      dsimp only [w_unit]; split_ifs with hz
      · rw [hz, inner_zero_left]
      · rw [inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_three]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          star_trivial, hζ0]
        ring
    set w_tan : R3 := η_ev • w_unit
    have hwt0 : w_tan 0 = 0 := by change η_ev * w_unit 0 = 0; rw [hw_unit0, mul_zero]
    have hwt_norm : ‖w_tan‖ = η_ev := by
      dsimp only [w_tan]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hηev_nn, hw_unit_norm, mul_one]
    have huw_orth : ⟪u_half, w_tan⟫_ℝ = 0 := by
      dsimp only [u_half, w_tan]
      rw [inner_smul_left, inner_smul_right, hw_unit_orth]; simp
    let av : Fin 3 → R3 := ![u_half, u_half, v_fill]
    let bv : Fin 3 → R3 := ![w_tan, -w_tan, 0]
    have hav0 : ∀ j : Fin 3, av j 0 = 0 := fun j => by
      fin_cases j
      · exact hu0
      · exact hu0
      · exact pdWestFillA_coord0 L k
    have hbv0 : ∀ j : Fin 3, bv j 0 = 0 := fun j => by
      fin_cases j
      · exact hwt0
      · change -w_tan 0 = 0; rw [hwt0, neg_zero]
      · rfl
    have hsum_a : ∑ j : Fin 3, av j = η' := by
      rw [Fin.sum_univ_three]; change u_half + u_half + v_fill = η'
      have h2u : u_half + u_half = ζ' := by
        dsimp only [u_half]; rw [← add_smul]; norm_num
      rw [h2u]; dsimp only [ζ']; abel
    have hsum_b : ∑ j : Fin 3, bv j = 0 := by
      rw [Fin.sum_univ_three]; change w_tan + -w_tan + 0 = 0; simp
    have horth : ∀ j : Fin 3, ⟪av j, bv j⟫_ℝ = 0 := fun j => by
      fin_cases j
      · exact huw_orth
      · change ⟪u_half, -w_tan⟫_ℝ = 0; rw [inner_neg_right, huw_orth, neg_zero]
      · change ⟪v_fill, (0 : R3)⟫_ℝ = 0; simp
    have hhelm_norm : ∀ j : Fin 3,
        (if j.1 < 2 then α else Real.pi / (2 * L)) ^ 2 + ‖av j‖ ^ 2 - ‖bv j‖ ^ 2 = k ^ 2 := by
      intro j
      fin_cases j
      · change α ^ 2 + ‖u_half‖ ^ 2 - ‖w_tan‖ ^ 2 = k ^ 2
        rw [hu_norm, hwt_norm, hηev_sq]; ring
      · change α ^ 2 + ‖u_half‖ ^ 2 - ‖-w_tan‖ ^ 2 = k ^ 2
        rw [norm_neg, hu_norm, hwt_norm, hηev_sq]; ring
      · change (Real.pi / (2 * L)) ^ 2 + ‖v_fill‖ ^ 2 - ‖(0 : R3)‖ ^ 2 = k ^ 2
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
        exact pdWestFillA_norm_sq hL hk_ge
    have hexp_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, Real.exp ⟪bv j, x⟫_ℝ ≤ B := fun j x hx => by
      dsimp only [B]; refine Real.exp_le_exp.mpr ?_
      have hbv_le : ‖bv j‖ ≤ η_ev := by
        fin_cases j
        · change ‖w_tan‖ ≤ η_ev; rw [hwt_norm]
        · change ‖-w_tan‖ ≤ η_ev; rw [norm_neg, hwt_norm]
        · change ‖(0 : R3)‖ ≤ η_ev; simp [hηev_nn]
      have hinner_le : |⟪bv j, x⟫_ℝ| ≤ (L / 2) * (|bv j 1| + |bv j 2|) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        simp only [star_trivial, hbv0 j, mul_zero, zero_add]
        have h1c := west_mem_closedBox3_coord hx 1
        have h2c := west_mem_closedBox3_coord hx 2
        have hb1 : |x 1| ≤ L / 2 := abs_le.mpr ⟨by linarith [h1c.1], h1c.2⟩
        have hb2 : |x 2| ≤ L / 2 := abs_le.mpr ⟨by linarith [h2c.1], h2c.2⟩
        calc |x 1 * bv j 1 + x 2 * bv j 2|
            ≤ |x 1 * bv j 1| + |x 2 * bv j 2| := abs_add_le _ _
          _ = |x 1| * |bv j 1| + |x 2| * |bv j 2| := by rw [abs_mul, abs_mul]
          _ ≤ (L / 2) * |bv j 1| + (L / 2) * |bv j 2| :=
              add_le_add (mul_le_mul_of_nonneg_right hb1 (abs_nonneg _))
                (mul_le_mul_of_nonneg_right hb2 (abs_nonneg _))
          _ = (L / 2) * (|bv j 1| + |bv j 2|) := by ring
      calc ⟪bv j, x⟫_ℝ ≤ |⟪bv j, x⟫_ℝ| := le_abs_self _
        _ ≤ (L / 2) * (|bv j 1| + |bv j 2|) := hinner_le
        _ ≤ (L / 2) * (2 * ‖bv j‖) :=
            mul_le_mul_of_nonneg_left (west_abs_sum_le_two_norm (hbv0 j)) (by positivity)
        _ = L * ‖bv j‖ := by ring
        _ ≤ L * (|α| + ‖η'‖) := mul_le_mul_of_nonneg_left (hbv_le.trans hηev_le) hL.le
    have hgrad0 : α ^ 2 + 2 * (‖av 0‖ ^ 2 + ‖bv 0‖ ^ 2) ≤ (2 * (1 + k + |α| + ‖η'‖)) ^ 2 := by
      change α ^ 2 + 2 * (‖u_half‖ ^ 2 + ‖w_tan‖ ^ 2) ≤ _
      rw [hu_norm, hwt_norm, hηev_sq]
      have hζsq : ‖ζ'‖ ^ 2 ≤ (‖η'‖ + k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hζ_norm 2
      have hk_nn : 0 ≤ k := hk.1.le
      have hα_nn : 0 ≤ |α| := abs_nonneg α
      have hη_nn : 0 ≤ ‖η'‖ := norm_nonneg η'
      have ha2 : α ^ 2 = |α| ^ 2 := (sq_abs α).symm
      have hexp : (2 * (1 + k + |α| + ‖η'‖)) ^ 2 =
          4 + 8 * k + 8 * |α| + 8 * ‖η'‖ + 4 * k ^ 2 + 4 * |α| ^ 2 + 4 * ‖η'‖ ^ 2 +
            8 * k * |α| + 8 * k * ‖η'‖ + 8 * |α| * ‖η'‖ := by ring
      have hlhs : α ^ 2 + 2 * ((‖ζ'‖ / 2) ^ 2 + (α ^ 2 + ‖ζ'‖ ^ 2 / 4 - k ^ 2)) =
          3 * α ^ 2 + ‖ζ'‖ ^ 2 - 2 * k ^ 2 := by ring
      have hζexp : (‖η'‖ + k) ^ 2 = ‖η'‖ ^ 2 + 2 * k * ‖η'‖ + k ^ 2 := by ring
      have hnn1 : 0 ≤ k * |α| := mul_nonneg hk_nn hα_nn
      have hnn2 : 0 ≤ k * ‖η'‖ := mul_nonneg hk_nn hη_nn
      have hnn3 : 0 ≤ |α| * ‖η'‖ := mul_nonneg hα_nn hη_nn
      have hnn4 : 0 ≤ k ^ 2 := sq_nonneg k
      have hnn5 : 0 ≤ |α| ^ 2 := sq_nonneg |α|
      have hnn6 : 0 ≤ ‖η'‖ ^ 2 := sq_nonneg ‖η'‖
      linarith only [hζsq, hk_nn, hα_nn, hη_nn, ha2, hexp, hlhs, hζexp,
        hnn1, hnn2, hnn3, hnn4, hnn5, hnn6]
    exact pdWest_weighted_one_sub_cos_of_decomp (B := B) (Λ := 2 * (1 + k + |α| + ‖η'‖))
      (ε := ε) (α := α) (α_f := Real.pi / (2 * L)) hL hk hMa hB1 hΛ_nn hε hδ ha_c hb_c ha_b hb_b
      hDtN η' av bv hav0 hbv0 hsum_a hsum_b horth hhelm_norm hexp_b hgrad0 hsmall_eps

private lemma west_weighted_diff_c1_and_deriv {L M_a M_da : ℝ} (hL : 0 < L)
    (hMa : 0 ≤ M_a) (hMda : 0 ≤ M_da)
    {a b : R3 → ℝ} (ha_cd : ContDiff ℝ 1 a) (hb_cd : ContDiff ℝ 1 b)
    (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a) (hb_b : ∀ x ∈ closedBox3 L, |b x| ≤ M_a)
    (ha_db : ∀ x ∈ closedBox3 L, |dirDerivR b3 0 a x| ≤ M_da)
    (hb_db : ∀ x ∈ closedBox3 L, |dirDerivR b3 0 b x| ≤ M_da) :
    let W : R3 → ℝ := fun x => (a x - b x) * Real.sin ((Real.pi / (2 * L)) * (x 0 + L / 2))
    ContDiff ℝ 1 W ∧
    (∀ x ∈ closedBox3 L, |W x| ≤ 2 * M_a) ∧
    (∀ x ∈ closedBox3 L, |dirDerivR b3 0 W x| ≤ 2 * M_da + (Real.pi / L) * M_a) := by
  intro W
  have hsin_cd : ContDiff ℝ 1 (fun x : R3 => Real.sin ((Real.pi / (2 * L)) * (x 0 + L / 2))) :=
    (contDiff_sin_x0_shift L (Real.pi / (2 * L))).of_le (by norm_num)
  have hW_cd : ContDiff ℝ 1 W := (ha_cd.sub hb_cd).mul hsin_cd
  have hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ 2 * M_a := fun x hx => by
    dsimp only [W]; rw [abs_mul]
    have h1 : |a x - b x| ≤ 2 * M_a := (abs_sub _ _).trans (by linarith [ha_b x hx, hb_b x hx])
    exact (mul_le_mul h1 (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans_eq
      (mul_one _)
  refine ⟨hW_cd, hW_b, fun x hx => ?_⟩
  have hfd_ab : HasFDerivAt (fun y : R3 => a y - b y) (fderiv ℝ a x - fderiv ℝ b x) x :=
    ((ha_cd.differentiable (by norm_num) x).hasFDerivAt).sub
      ((hb_cd.differentiable (by norm_num) x).hasFDerivAt)
  have hlin_fd : HasFDerivAt (fun y : R3 => (Real.pi / (2 * L)) * (y 0 + L / 2))
      ((Real.pi / (2 * L)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x := by
    have h1 : HasFDerivAt (fun y : R3 => y 0 + L / 2)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.add_const (L / 2)
    exact h1.const_mul (Real.pi / (2 * L))
  have hsin_fd := (Real.hasDerivAt_sin ((Real.pi / (2 * L)) * (x 0 + L / 2))).comp_hasFDerivAt
    x hlin_fd
  have hW_fd : HasFDerivAt W _ x := hfd_ab.mul hsin_fd
  have hfdeq := hW_fd.fderiv
  have hdd : dirDerivR b3 0 W x =
      (dirDerivR b3 0 a x - dirDerivR b3 0 b x) * Real.sin ((Real.pi / (2 * L)) * (x 0 + L / 2)) +
      (a x - b x) * (Real.pi / (2 * L)) * Real.cos ((Real.pi / (2 * L)) * (x 0 + L / 2)) := by
    have h0 : dirDerivR b3 0 W x = (fderiv ℝ W x) (b3 0) := rfl
    rw [h0, hfdeq]
    simp only [add_apply, smul_apply, sub_apply, smul_eq_mul]
    have hp0 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) (b3 0) = 1 := by
      simp [b3, EuclideanSpace.basisFun_apply]
    rw [hp0]; unfold dirDerivR; ring
  rw [hdd]
  have ht1 : |(dirDerivR b3 0 a x - dirDerivR b3 0 b x) *
        Real.sin ((Real.pi / (2 * L)) * (x 0 + L / 2))| ≤ 2 * M_da := by
    rw [abs_mul]
    have h1 : |dirDerivR b3 0 a x - dirDerivR b3 0 b x| ≤ 2 * M_da :=
      (abs_sub _ _).trans (by linarith [ha_db x hx, hb_db x hx])
    exact (mul_le_mul h1 (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans_eq
      (mul_one _)
  have ht2 : |(a x - b x) * (Real.pi / (2 * L)) *
        Real.cos ((Real.pi / (2 * L)) * (x 0 + L / 2))| ≤ (Real.pi / L) * M_a := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / (2 * L))]
    have h1 : |a x - b x| ≤ 2 * M_a := (abs_sub _ _).trans (by linarith [ha_b x hx, hb_b x hx])
    calc |a x - b x| * (Real.pi / (2 * L)) * |Real.cos ((Real.pi / (2 * L)) * (x 0 + L / 2))|
        ≤ (2 * M_a) * (Real.pi / (2 * L)) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity))
            (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ = (Real.pi / L) * M_a := by field_simp [hL.ne']
  exact (abs_add_le _ _).trans (add_le_add ht1 ht2)

private lemma west_norm_boxFourier3D_pdFoldCoord0_le_sub {L : ℝ} (hL : 0 < L)
    {W : R3 → ℝ} (hW : Continuous W) (ξ : R3) (m_osc : ℕ) :
    let ξ' : R3 := WithLp.toLp 2 ![0, ξ 1, ξ 2]
    ‖boxFourier3D L (fun z => W (pdFoldCoord0 L z)) (-ξ)‖ ≤
      ‖∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
          ((1 - Real.cos (2 * (ξ 0 / 4) * (x 0 + L / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))‖ +
      ‖∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
          ((1 - Real.cos (2 * (Real.pi * (m_osc : ℝ) / L) * (x 0 + L / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))‖ +
      ‖∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
          ((Real.cos ((2 * Real.pi * (m_osc : ℝ) / L) * (x 0 + L / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))‖ := by
  intro ξ'
  rw [boxFourier3D_pdFoldCoord0_neg_eq hL hW ξ]
  have hX : MeasurableSet (boxSetND b3 L) := measurableSet_boxSetND b3 L
  have hcont_c : ∀ β : ℝ, Continuous (fun x : R3 =>
      ((W x : ℝ) : ℂ) * ((Real.cos (β * (x 0 + L / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))) := fun β =>
    ((Complex.continuous_ofReal.comp hW).mul
      (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
        (continuous_const.mul
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).add continuous_const))))).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (innerSL ℝ ξ').continuous)))
  have hcont_1mc : ∀ β : ℝ, Continuous (fun x : R3 =>
      ((W x : ℝ) : ℂ) * ((1 - Real.cos (β * (x 0 + L / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))) := fun β =>
    ((Complex.continuous_ofReal.comp hW).mul
      (Complex.continuous_ofReal.comp (continuous_const.sub (Real.continuous_cos.comp
        (continuous_const.mul
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).add continuous_const)))))).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (innerSL ℝ ξ').continuous)))
  have hβ1 : 2 * (ξ 0 / 4) = ξ 0 / 2 := by ring
  have hβ2 : 2 * (Real.pi * (m_osc : ℝ) / L) = 2 * Real.pi * (m_osc : ℝ) / L := by ring
  rw [hβ1, hβ2]
  set I0 : ℂ := ∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
    ((Real.cos ((ξ 0 / 2) * (x 0 + L / 2)) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))
  set I1 : ℂ := ∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
    ((1 - Real.cos ((ξ 0 / 2) * (x 0 + L / 2)) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))
  set I2 : ℂ := ∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
    ((1 - Real.cos ((2 * Real.pi * (m_osc : ℝ) / L) * (x 0 + L / 2)) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))
  set I3 : ℂ := ∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
    ((Real.cos ((2 * Real.pi * (m_osc : ℝ) / L) * (x 0 + L / 2)) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))
  have hid : I0 = I2 + I3 - I1 := by
    have h1 : I2 + I3 = ∫ x in boxSetND b3 L,
        (((W x : ℝ) : ℂ) *
          ((1 - Real.cos ((2 * Real.pi * (m_osc : ℝ) / L) * (x 0 + L / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) +
         ((W x : ℝ) : ℂ) * ((Real.cos ((2 * Real.pi * (m_osc : ℝ) / L) * (x 0 + L / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))) :=
      (integral_add (integrableOn_boxSetND_of_continuousC b3 L (hcont_1mc _))
        (integrableOn_boxSetND_of_continuousC b3 L (hcont_c _))).symm
    have h2 : I2 + I3 - I1 = ∫ x in boxSetND b3 L,
        ((((W x : ℝ) : ℂ) *
          ((1 - Real.cos ((2 * Real.pi * (m_osc : ℝ) / L) * (x 0 + L / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) +
         ((W x : ℝ) : ℂ) * ((Real.cos ((2 * Real.pi * (m_osc : ℝ) / L) * (x 0 + L / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))) -
         ((W x : ℝ) : ℂ) * ((1 - Real.cos ((ξ 0 / 2) * (x 0 + L / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))) := by
      rw [h1]
      exact (integral_sub
        (integrableOn_boxSetND_of_continuousC b3 L ((hcont_1mc _).add (hcont_c _)))
        (integrableOn_boxSetND_of_continuousC b3 L (hcont_1mc _))).symm
    rw [h2]; refine setIntegral_congr_fun hX fun x _ => ?_; push_cast; ring
  have hI0_le : ‖I0‖ ≤ ‖I1‖ + ‖I2‖ + ‖I3‖ := by
    rw [hid]
    calc ‖I2 + I3 - I1‖ ≤ ‖I2 + I3‖ + ‖I1‖ := norm_sub_le _ _
      _ ≤ (‖I2‖ + ‖I3‖) + ‖I1‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = ‖I1‖ + ‖I2‖ + ‖I3‖ := by ring
  exact hI0_le

private lemma west_abs_coord0_le_norm (ξ : R3) : |ξ 0| ≤ ‖ξ‖ := by
  have h := norm_le_pi_norm ξ 0
  have h2 : ‖ξ‖ = Real.sqrt (∑ j : Fin 3, ‖ξ j‖ ^ 2) := EuclideanSpace.norm_eq ξ
  have hsq : |ξ 0| ^ 2 ≤ ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs]; linarith [sq_nonneg |ξ 1|, sq_nonneg |ξ 2|]
  nlinarith [abs_nonneg (ξ 0), norm_nonneg ξ]

private lemma west_norm_tan_le (ξ : R3) : ‖(WithLp.toLp 2 ![0, ξ 1, ξ 2] : R3)‖ ≤ ‖ξ‖ := by
  have hsq : ‖(WithLp.toLp 2 ![0, ξ 1, ξ 2] : R3)‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, zero_add,
      Matrix.cons_val, add_le_add_iff_right, le_add_iff_nonneg_left]
    exact sq_nonneg (ξ 0)
  nlinarith [norm_nonneg (WithLp.toLp 2 ![0, ξ 1, ξ 2] : R3), norm_nonneg ξ]

private lemma west_osc_tail_balance {L M_a M_dW S : ℝ} (hL : 0 < L) (_hMa : 0 ≤ M_a)
    (hMdW : 0 ≤ M_dW) (hS1 : 1 ≤ S) :
    let M_osc : ℕ := Nat.floor S
    let R_cut : ℝ := (Real.pi / L) * S ^ (2 / 5 : ℝ)
    (L ^ 4 * M_dW / (2 * Real.pi * (M_osc : ℝ))) * (R_cut / Real.pi) ^ (3 / 2 : ℝ) +
      2 * M_a * Real.sqrt (L ^ 3) / R_cut ≤
    (L ^ 4 * M_dW * (L⁻¹) ^ (3 / 2 : ℝ) / Real.pi +
      2 * M_a * Real.sqrt (L ^ 3) * L / Real.pi) / S ^ (2 / 5 : ℝ) := by
  intro M_osc R_cut
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS1
  have hM_ge_half : S / 2 ≤ (M_osc : ℝ) := by
    have hlt := Nat.lt_floor_add_one S
    have hge1 : (1 : ℝ) ≤ (M_osc : ℝ) := by exact_mod_cast Nat.le_floor (by exact_mod_cast hS1)
    linarith
  have hM_pos : (0 : ℝ) < (M_osc : ℝ) := by linarith
  have hRpi_eq : (R_cut / Real.pi) ^ (3 / 2 : ℝ) = (L⁻¹) ^ (3 / 2 : ℝ) * S ^ (3 / 5 : ℝ) := by
    have h1 : R_cut / Real.pi = L⁻¹ * S ^ (2 / 5 : ℝ) := by
      dsimp only [R_cut]; field_simp [Real.pi_pos.ne', hL.ne']
    rw [h1, Real.mul_rpow (inv_pos.mpr hL).le (Real.rpow_pos_of_pos hS_pos _).le,
      ← Real.rpow_mul hS_pos.le]
    norm_num
  have hosc_term : (L ^ 4 * M_dW / (2 * Real.pi * (M_osc : ℝ))) * (R_cut / Real.pi) ^ (3 / 2 : ℝ) ≤
      (L ^ 4 * M_dW * (L⁻¹) ^ (3 / 2 : ℝ) / Real.pi) / S ^ (2 / 5 : ℝ) := by
    rw [hRpi_eq]
    have hdiv_le : 1 / (2 * Real.pi * (M_osc : ℝ)) ≤ 1 / (Real.pi * S) :=
      one_div_le_one_div_of_le (mul_pos Real.pi_pos hS_pos) (by nlinarith [Real.pi_pos])
    have hpow : S ^ (3 / 5 : ℝ) / S = 1 / S ^ (2 / 5 : ℝ) := by
      rw [div_eq_div_iff hS_pos.ne' (Real.rpow_pos_of_pos hS_pos _).ne', one_mul,
        ← Real.rpow_add hS_pos]
      norm_num
    calc (L ^ 4 * M_dW / (2 * Real.pi * (M_osc : ℝ))) * ((L⁻¹) ^ (3 / 2 : ℝ) * S ^ (3 / 5 : ℝ))
        = (L ^ 4 * M_dW * (L⁻¹) ^ (3 / 2 : ℝ) * S ^ (3 / 5 : ℝ)) *
            (1 / (2 * Real.pi * (M_osc : ℝ))) := by ring
      _ ≤ (L ^ 4 * M_dW * (L⁻¹) ^ (3 / 2 : ℝ) * S ^ (3 / 5 : ℝ)) * (1 / (Real.pi * S)) :=
          mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ = (L ^ 4 * M_dW * (L⁻¹) ^ (3 / 2 : ℝ) / Real.pi) * (S ^ (3 / 5 : ℝ) / S) := by ring
      _ = (L ^ 4 * M_dW * (L⁻¹) ^ (3 / 2 : ℝ) / Real.pi) / S ^ (2 / 5 : ℝ) := by rw [hpow]; ring
  have htail_eq : 2 * M_a * Real.sqrt (L ^ 3) / R_cut =
      (2 * M_a * Real.sqrt (L ^ 3) * L / Real.pi) / S ^ (2 / 5 : ℝ) := by
    dsimp only [R_cut]; field_simp [Real.pi_pos.ne', hL.ne',
      (Real.rpow_pos_of_pos hS_pos (2 / 5 : ℝ)).ne']
  rw [htail_eq, add_div]; exact add_le_add hosc_term le_rfl

/-- Factored Case-2a CGO mode bound for partial-data 3D Westervelt (`D = 32 L`, `ε = exp(-t / 4)`,
`B ≤ exp(t / 32)` → `B⁴ ≤ exp(t / 8)`). -/
private lemma pdWest_cgo_mode_case2a
    {L M_a k δ α : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hk_pi : Real.pi / L ≤ k)
    (hMa : 0 ≤ M_a) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    {a b : R3 → ℝ} (ha_c : Continuous a) (hb_c : Continuous b)
    (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a) (hb_b : ∀ x ∈ closedBox3 L, |b x| ≤ M_a)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_f : VanishesFace0 L g) (_hh_f : VanishesFace0 L h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k),
      |weakWesterveltDtN hL hk hMa ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakWesterveltDtN hL hk hMa hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {ξ' : R3} (hξ'0 : ξ' 0 = 0)
    (hk_lt : k < 2 * Real.log (1 / δ) / (32 * L))
    (ht_A₀ : 2 * (40 * (helmGreenPolyCoeff L * M_a + M_a + 1)) * (1 + 2 / (32 * L)) ^ 4 *
        10569646080 + 1 ≤ Real.log (1 / δ))
    (hle : |α| + ‖ξ'‖ ≤ Real.log (1 / δ) / (32 * L)) :
    let D : ℝ := 32 * L
    let W : R3 → ℝ := fun x => (a x - b x) * Real.sin ((Real.pi / (2 * L)) * (x 0 + L / 2))
    let K_cgo : ℝ := 32 * ((L / Real.pi) ^ 2 * Real.sqrt (L ^ 3) +
      64 * L ^ 3 * westErrPolyCoeff L M_a)
    ‖∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
        ((1 - Real.cos (2 * α * (x 0 + L / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))‖ ≤
      K_cgo * (3 + 6 / D) ^ 4 * Real.log (1 / δ) ^ 4 * Real.exp (-Real.log (1 / δ) / 8) := by
  intro D W K_cgo
  set t : ℝ := Real.log (1 / δ)
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hGC_nn : 0 ≤ helmGreenPolyCoeff L := helmGreenPolyCoeff_nonneg L
  have hEC_nn : 0 ≤ westErrPolyCoeff L M_a := westErrPolyCoeff_nonneg L M_a
  set c_r : ℝ := 40 * (helmGreenPolyCoeff L * M_a + M_a + 1)
  have hcr_nn : 0 ≤ c_r := by dsimp only [c_r]; positivity
  set A₀ : ℝ := 2 * c_r * (1 + 2 / D) ^ 4 * 10569646080
  have ht_ge1 : 1 ≤ t := by
    have h4 : (4 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
    have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    simpa [t] using Real.log_le_log (Real.exp_pos 1) (he4.trans h4)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
  have hδ_eq : δ = Real.exp (-t) := by
    dsimp only [t]; rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ_pos), one_div, inv_inv]
  have hinv_k2 : 1 / k ^ 2 ≤ (L / Real.pi) ^ 2 := by
    have h1 : (Real.pi / L) ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (by positivity) hk_pi 2
    have h2 : 1 / k ^ 2 ≤ 1 / (Real.pi / L) ^ 2 := one_div_le_one_div_of_le (by positivity) h1
    have h3 : 1 / (Real.pi / L) ^ 2 = (L / Real.pi) ^ 2 := by
      field_simp [Real.pi_pos.ne', hL.ne']
    linarith
  set ε : ℝ := Real.exp (-t / 4)
  have hε_pos : 0 < ε := Real.exp_pos _
  have h1k_le : 1 + k ≤ (1 + 2 / D) * t := by
    have h1 : (1 + 2 / D) * t = t + 2 * t / D := by ring
    linarith only [ht_ge1, hk_lt, h1]
  have h1k4 : (1 + k) ^ 4 ≤ (1 + 2 / D) ^ 4 * t ^ 4 := by
    have h1 := pow_le_pow_left₀ (by linarith only [hk.1]) h1k_le 4
    rwa [mul_pow] at h1
  have h1k4_3 : (1 + k) ^ 4 ≤ (3 + 6 / D) ^ 4 * t ^ 4 := by
    have h26 : 2 / D ≤ 6 / D := div_le_div_of_nonneg_right (by norm_num) hD_pos.le
    have h3 : (1 + 2 / D) ^ 4 ≤ (3 + 6 / D) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [h26]) 4
    exact h1k4.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  set B : ℝ := Real.exp (L * (|α| + ‖ξ'‖))
  have hB_exp : L * (|α| + ‖ξ'‖) ≤ t / 32 := by
    have h1 : L * (|α| + ‖ξ'‖) ≤ L * (t / D) := mul_le_mul_of_nonneg_left hle hL.le
    have h2 : L * (t / D) = t / 32 := by dsimp only [D]; field_simp [hL.ne']
    linarith only [h1, h2]
  have hB_le32 : B ≤ Real.exp (t / 32) := Real.exp_le_exp.mpr hB_exp
  have hB_le8 : B ≤ Real.exp (t / 8) := hB_le32.trans (Real.exp_le_exp.mpr (by linarith))
  have hB4_le8 : B ^ 4 ≤ Real.exp (t / 8) := by
    dsimp only [B]; rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_; push_cast; linarith only [hB_exp]
  have hεB : ε * B ≤ Real.exp (-t / 8) := by
    calc ε * B ≤ Real.exp (-t / 4) * Real.exp (t / 8) := mul_le_mul_of_nonneg_left hB_le8 hε_pos.le
      _ = Real.exp (-t / 8) := by rw [← Real.exp_add]; congr 1; ring
  have hsmall : ε * 2 * B ≤ westerveltRadius L M_a k := by
    have hRk_pos := westerveltRadius_pos (L := L) hMa hk.1.le
    have hRinv := westerveltRadius_inv_le_poly hL hMa hk.1.le
    have ht4_exp : t ^ 4 * Real.exp (-t / 8) ≤ 10569646080 / t := by
      rw [le_div_iff₀ ht_pos]
      have h57 : t ^ 4 * t ≤ t ^ 7 := by
        have h := pow_le_pow_right₀ ht_ge1 (by norm_num : 5 ≤ 7)
        linarith only [h, show t ^ 4 * t = t ^ 5 by ring]
      have h1 := mul_le_mul_of_nonneg_right h57 (Real.exp_pos (-t / 8)).le
      have h2 := west_rpow_seven_mul_exp_neg_div_8_le ht_pos
      linarith only [h1, h2, show t ^ 4 * Real.exp (-t / 8) * t =
        t ^ 4 * t * Real.exp (-t / 8) by ring]
    have hprod1 : (westerveltRadius L M_a k)⁻¹ * (ε * 2 * B) ≤ 1 := by
      have h1 : (westerveltRadius L M_a k)⁻¹ ≤ c_r * ((1 + 2 / D) ^ 4 * t ^ 4) :=
        hRinv.trans (mul_le_mul_of_nonneg_left h1k4 hcr_nn)
      have h2 : ε * 2 * B ≤ 2 * Real.exp (-t / 8) := by linarith only [hεB]
      calc (westerveltRadius L M_a k)⁻¹ * (ε * 2 * B)
          ≤ (c_r * ((1 + 2 / D) ^ 4 * t ^ 4)) * (2 * Real.exp (-t / 8)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 2 * c_r * (1 + 2 / D) ^ 4 * (t ^ 4 * Real.exp (-t / 8)) := by ring
        _ ≤ 2 * c_r * (1 + 2 / D) ^ 4 * (10569646080 / t) :=
            mul_le_mul_of_nonneg_left ht4_exp (by positivity)
        _ = A₀ / t := by dsimp only [A₀]; ring
        _ ≤ 1 := by rw [div_le_one ht_pos]; linarith only [ht_A₀]
    have h2 := mul_le_mul_of_nonneg_left hprod1 hRk_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hRk_pos.ne', one_mul, mul_one] at h2
  have hfb := pdWest_one_sub_cos_cgo_bound hL hk hk_pi hMa hε_pos hδ_pos.le
    ha_c hb_c ha_b hb_b hDtN hξ'0 hsmall
  dsimp only at hfb
  have hδε : δ / ε ^ 2 = Real.exp (-t / 2) := by
    rw [hδ_eq]; dsimp only [ε]; rw [← Real.exp_nat_mul, ← Real.exp_sub]
    congr 1; push_cast; ring
  have hδεB : (δ / ε ^ 2) * B ≤ Real.exp (-t / 8) := by
    calc (δ / ε ^ 2) * B
        ≤ Real.exp (-t / 2) * Real.exp (t / 8) := by
          rw [hδε]; exact mul_le_mul_of_nonneg_left hB_le8 (Real.exp_pos _).le
      _ = Real.exp (-3 * t / 8) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-t / 8) := Real.exp_le_exp.mpr (by linarith)
  have hB4ε : B ^ 4 * ε ≤ Real.exp (-t / 8) := by
    calc B ^ 4 * ε ≤ Real.exp (t / 8) * Real.exp (-t / 4) :=
          mul_le_mul_of_nonneg_right hB4_le8 hε_pos.le
      _ = Real.exp (-t / 8) := by rw [← Real.exp_add]; congr 1; ring
  have hlin_le : 1 + 2 * (1 + k + |α| + ‖ξ'‖) ≤ (3 + 6 / D) ^ 4 * t ^ 4 := by
    have h1 : 1 + 2 * (1 + k + |α| + ‖ξ'‖) ≤ (3 + 6 / D) * t := by
      have h2 : (3 + 6 / D) * t = 3 * t + 6 * t / D := by ring
      have h3 : 2 * (t / D) = 2 * t / D := by ring
      have h4 : 2 * (2 * t / D) = 4 * t / D := by ring
      have h5 : 4 * t / D + 2 * t / D = 6 * t / D := by ring
      have h6 : 1 + 2 * (1 + k + |α| + ‖ξ'‖) = 3 + 2 * k + 2 * (|α| + ‖ξ'‖) := by ring
      linarith only [ht_ge1, hk_lt, hle, h2, h3, h4, h5, h6]
    have hge1 : 1 ≤ (3 + 6 / D) * t := by
      have h3 : (1 : ℝ) ≤ 3 + 6 / D := by
        linarith only [div_pos (by norm_num : (0 : ℝ) < 6) hD_pos]
      simpa using mul_le_mul h3 ht_ge1 zero_le_one (by positivity)
    have hpow : (3 + 6 / D) * t ≤ ((3 + 6 / D) * t) ^ 4 := by
      have h := pow_le_pow_right₀ hge1 (by norm_num : 1 ≤ 4)
      rwa [pow_one] at h
    rw [mul_pow] at hpow; exact h1.trans hpow
  have ht1 : (2 / (k ^ 2 * ε ^ 2)) *
        (δ * (Real.sqrt (L ^ 3) * (1 + 2 * (1 + k + |α| + ‖ξ'‖)) * B)) ≤
      2 * (L / Real.pi) ^ 2 * Real.sqrt (L ^ 3) *
        ((3 + 6 / D) ^ 4 * t ^ 4) * Real.exp (-t / 8) := by
    have hrew : (2 / (k ^ 2 * ε ^ 2)) *
          (δ * (Real.sqrt (L ^ 3) * (1 + 2 * (1 + k + |α| + ‖ξ'‖)) * B)) =
        2 * Real.sqrt (L ^ 3) *
          ((1 / k ^ 2) * (1 + 2 * (1 + k + |α| + ‖ξ'‖)) * ((δ / ε ^ 2) * B)) := by ring
    rw [hrew]
    have hlin_nn : 0 ≤ 1 + 2 * (1 + k + |α| + ‖ξ'‖) := by have := hk.1; positivity
    have h1 := mul_le_mul hinv_k2 hlin_le hlin_nn (by positivity)
    have h2 := mul_le_mul h1 hδεB (by positivity) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * Real.sqrt (L ^ 3))
    linarith
  have ht2 : 2 * (L ^ 3 * B * westErrConst L M_a k * (4 * B) ^ 3) * ε ≤
      2 * (64 * L ^ 3 * westErrPolyCoeff L M_a) *
        ((3 + 6 / D) ^ 4 * t ^ 4) * Real.exp (-t / 8) := by
    have hErr : westErrConst L M_a k ≤
        westErrPolyCoeff L M_a * ((3 + 6 / D) ^ 4 * t ^ 4) :=
      (westErrConst_le_poly hL hk.1.le).trans (mul_le_mul_of_nonneg_left h1k4_3 hEC_nn)
    have hrew : 2 * (L ^ 3 * B * westErrConst L M_a k * (4 * B) ^ 3) * ε =
        2 * (64 * L ^ 3) * (westErrConst L M_a k * (B ^ 4 * ε)) := by ring
    rw [hrew]
    have h1 := mul_le_mul hErr hB4ε (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (64 * L ^ 3))
    linarith
  have hsum_eq : 16 * (2 * (L / Real.pi) ^ 2 * Real.sqrt (L ^ 3) *
        ((3 + 6 / D) ^ 4 * t ^ 4) * Real.exp (-t / 8) +
      2 * (64 * L ^ 3 * westErrPolyCoeff L M_a) *
        ((3 + 6 / D) ^ 4 * t ^ 4) * Real.exp (-t / 8)) =
      K_cgo * (3 + 6 / D) ^ 4 * t ^ 4 * Real.exp (-t / 8) := by
    dsimp only [K_cgo]; ring
  exact hfb.trans
    ((mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (by norm_num : (0 : ℝ) ≤ 16)).trans_eq hsum_eq)

/-- **HEADLINE THEOREM 2 (Global Folded Weighted `H⁻¹(Q_L)` Uniform-in-`k` Wavenumber-Increasing
Stability from Local Partial-Data `Γ × Γ` 3D Westervelt DtN Measurements):**
For ANY cube side `L > 0` and bounds `M_a, M_da ≥ 0`, there exist **explicit `k`-independent and
`δ`-independent constants `C₁, C₂ ≥ 0`** such that for EVERY spectral-gap wavenumber `k ≥ 2 π / L`,
EVERY noise level `0 < δ ≤ 1 / 4`, EVERY pair of `C¹` acoustic nonlinearity parameters `a, b` with
`|a|, |b| ≤ M_a` and `|∂₀ a|, |∂₀ b| ≤ M_da`, and EVERY `C²` test `φ` supported in `Q_L`, writing
`W(x) = (a(x) - b(x)) * sin((π / (2 L)) (x 0 + L / 2))` and `D = 32 L`:
$$\left|\int_{Q_L} W(\mathrm{pdFoldCoord0}_L(z))\,\varphi(z)\,dz\right| \le
  \left(C_1 (1 + k)^6 \delta^{1/3} +
    \frac{C_2}{(k + \log(1/\delta) / (32 L))^{2/5}}\right) \|\varphi\|_{H^1(Q_L)}.$$ -/
theorem partialData_westervelt_folded_increasing_stability_3D
    {L M_a M_da : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hMda : 0 ≤ M_da) :
    let D : ℝ := 32 * L
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {k δ : ℝ} (hk : IsHelmholtzSpectralGap L k) (_hk_ge : 2 * Real.pi / L ≤ k)
        (_hδ_pos : 0 < δ) (_hδ_le : δ ≤ 1 / 4)
        {a b : R3 → ℝ} (ha_cd : ContDiff ℝ 1 a) (hb_cd : ContDiff ℝ 1 b)
        (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a) (hb_b : ∀ x ∈ closedBox3 L, |b x| ≤ M_a)
        (_ha_db : ∀ x ∈ closedBox3 L, |dirDerivR b3 0 a x| ≤ M_da)
        (_hb_db : ∀ x ∈ closedBox3 L, |dirDerivR b3 0 b x| ≤ M_da)
        (_hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
          (_hg_f : VanishesFace0 L g) (_hh_f : VanishesFace0 L h)
          (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k),
          |weakWesterveltDtN hL hk hMa ha_cd.continuous ha_b hg hsm
              (embH1 L hL h (hh.of_le (by norm_num))) -
            weakWesterveltDtN hL hk hMa hb_cd.continuous hb_b hg hsm
              (embH1 L hL h (hh.of_le (by norm_num)))| ≤
          δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
        {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ)
        (_hφ_supp : ∀ x : R3, x ∉ boxSetND b3 L → φ x = 0),
        let W : R3 → ℝ := fun x => (a x - b x) * Real.sin ((Real.pi / (2 * L)) * (x 0 + L / 2))
        |∫ z in boxSetND b3 L, W (pdFoldCoord0 L z) * φ z| ≤
          (C₁ * (1 + k) ^ 6 * δ ^ (1 / 3 : ℝ) +
            C₂ / (k + Real.log (1 / δ) / D) ^ (2 / 5 : ℝ)) *
          ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
  intro D
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hGC_nn : 0 ≤ helmGreenPolyCoeff L := helmGreenPolyCoeff_nonneg L
  have hEC_nn : 0 ≤ westErrPolyCoeff L M_a := westErrPolyCoeff_nonneg L M_a
  have hLF_nn : 0 ≤ pdWestLowFreqConst L M_a := pdWestLowFreqConst_nonneg hL hMa
  set M_dW : ℝ := 2 * M_da + (Real.pi / L) * M_a
  have hMdW_nn : 0 ≤ M_dW := by dsimp only [M_dW]; positivity
  set c_r : ℝ := 40 * (helmGreenPolyCoeff L * M_a + M_a + 1)
  set A₀ : ℝ := 2 * c_r * (1 + 2 / D) ^ 4 * 10569646080
  set t₀ : ℝ := max 1 (max (2 * Real.pi * D / L) (A₀ + 1))
  have ht₀_ge1 : 1 ≤ t₀ := le_max_left _ _
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one ht₀_ge1
  set K_cgo : ℝ := 32 * ((L / Real.pi) ^ 2 * Real.sqrt (L ^ 3) +
    64 * L ^ 3 * westErrPolyCoeff L M_a)
  have hKcgo_nn : 0 ≤ K_cgo := by dsimp only [K_cgo]; positivity
  set C_bal : ℝ := L ^ 4 * M_dW * (L⁻¹) ^ (3 / 2 : ℝ) / Real.pi +
    2 * M_a * Real.sqrt (L ^ 3) * L / Real.pi
  have hCbal_nn : 0 ≤ C_bal := by dsimp only [C_bal]; positivity
  set C_cgo_eff : ℝ := 2 * K_cgo * (3 + 6 / D) ^ 4 * (1 / D) ^ (3 / 2 : ℝ) *
    10569646080 * (L / (2 * Real.pi * D))
  have hCcgo_nn : 0 ≤ C_cgo_eff := by dsimp only [C_cgo_eff]; positivity
  set C₁ : ℝ := 2 * pdWestLowFreqConst L M_a
  set C₂ : ℝ := max
    ((C_bal + C_cgo_eff) * (6 * Real.pi / L) ^ (2 / 5 : ℝ))
    (2 * M_a * Real.sqrt (L ^ 3) * (3 * t₀ / D) ^ (2 / 5 : ℝ))
  have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂_nn : 0 ≤ C₂ := le_trans (by positivity) (le_max_left _ _)
  refine ⟨C₁, C₂, hC₁_nn, hC₂_nn, ?_⟩
  intro k δ hk hk_ge hδ_pos hδ_le a b ha_cd hb_cd ha_b hb_b ha_db hb_db hDtN φ hφ hφ_supp W
  have hk_pi : Real.pi / L ≤ k := by
    have : Real.pi / L ≤ 2 * Real.pi / L :=
      div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hL.le
    linarith
  obtain ⟨hW_cd, hW_b, hW_db⟩ :=
    west_weighted_diff_c1_and_deriv hL hMa hMda ha_cd hb_cd ha_b hb_b ha_db hb_db
  have hW_fold_cont : Continuous (fun z => W (pdFoldCoord0 L z)) :=
    hW_cd.continuous.comp (continuous_pdFoldCoord0 L)
  have hW_fold_bd : ∀ z ∈ closedBox3 L, |W (pdFoldCoord0 L z)| ≤ 2 * M_a := fun z hz =>
    hW_b _ (pdFoldCoord0_mem_closedBox3 hz)
  set t : ℝ := Real.log (1 / δ)
  have ht_ge1 : 1 ≤ t := by
    have h4 : (4 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
    have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    simpa [t] using Real.log_le_log (Real.exp_pos 1) (he4.trans h4)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
  have hden_pos : 0 < k + t / D := by have := hk.1; positivity
  have hden25_pos : 0 < (k + t / D) ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hden_pos _
  have hHolder_nn : 0 ≤ C₁ * (1 + k) ^ 6 * δ ^ (1 / 3 : ℝ) := by
    have := Real.rpow_pos_of_pos hδ_pos (1 / 3 : ℝ); positivity
  have hφ_nn : 0 ≤ ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := norm_nonneg _
  by_cases hregime : t / D ≤ k / 2
  · -- **CASE 1 (High-`k` Regime `t / D ≤ k / 2`):** Pure Regime A!
    set S : ℝ := L * k / (2 * Real.pi)
    have hS1 : 1 ≤ S := by
      dsimp only [S]; rw [one_le_div (by positivity : (0 : ℝ) < 2 * Real.pi)]
      have h1 := mul_le_mul_of_nonneg_left hk_ge hL.le
      have h2 : L * (2 * Real.pi / L) = 2 * Real.pi := by field_simp [hL.ne']
      linarith
    have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS1
    set M_osc : ℕ := Nat.floor S
    have hM_ge1 : 1 ≤ M_osc := Nat.le_floor (by exact_mod_cast hS1)
    have hM_le_S : (M_osc : ℝ) ≤ S := Nat.floor_le hS_pos.le
    set R_cut : ℝ := (Real.pi / L) * S ^ (2 / 5 : ℝ)
    have hR_pos : 0 < R_cut := by dsimp only [R_cut]; positivity
    have hS25_le_S : S ^ (2 / 5 : ℝ) ≤ S := by
      have h := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num : (2 / 5 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at h
    have hR_le_k2 : R_cut ≤ k / 2 := by
      have h1 : (Real.pi / L) * S = k / 2 := by
        dsimp only [S]; field_simp [Real.pi_pos.ne', hL.ne']
      calc R_cut = (Real.pi / L) * S ^ (2 / 5 : ℝ) := rfl
        _ ≤ (Real.pi / L) * S := mul_le_mul_of_nonneg_left hS25_le_S (by positivity)
        _ = k / 2 := h1
    set ε_R : ℝ := 2 * pdWestLowFreqConst L M_a * (1 + k) ^ 4 * δ ^ (1 / 3 : ℝ) +
      L ^ 4 * M_dW / (2 * Real.pi * (M_osc : ℝ))
    have hε_R_nn : 0 ≤ ε_R := by
      have := Real.rpow_pos_of_pos hδ_pos (1 / 3 : ℝ)
      have : (0 : ℝ) < (M_osc : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp only [ε_R]; positivity
    have hlow : ∀ ξ : R3, ‖ξ‖ ≤ R_cut →
        ‖boxFourier3D L (fun z => W (pdFoldCoord0 L z)) (-ξ)‖ ≤ ε_R := fun ξ hξ => by
      set ξ' : R3 := WithLp.toLp 2 ![0, ξ 1, ξ 2]
      have hξ'0 : ξ' 0 = 0 := rfl
      have hξ'_le : ‖ξ'‖ ≤ k / 2 := ((west_norm_tan_le ξ).trans hξ).trans hR_le_k2
      have hα1_le : |ξ 0 / 4| ≤ k / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith [(west_abs_coord0_le_norm ξ).trans (hξ.trans hR_le_k2)]
      have hα2_le : |Real.pi * (M_osc : ℝ) / L| ≤ k / 2 := by
        rw [abs_of_nonneg (by positivity)]
        have h1 : Real.pi * S / L = k / 2 := by dsimp only [S]; field_simp [Real.pi_pos.ne', hL.ne']
        have h2 : Real.pi * (M_osc : ℝ) / L ≤ Real.pi * S / L :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le_S Real.pi_pos.le) hL.le
        linarith
      have hsub := west_norm_boxFourier3D_pdFoldCoord0_le_sub hL hW_cd.continuous ξ M_osc
      have hb1 := pdWest_one_sub_cos_holder_low_freq hL hk hk_pi hMa hδ_pos ha_cd.continuous
        hb_cd.continuous ha_b hb_b hDtN hξ'0 hα1_le hξ'_le
      have hb2 := pdWest_one_sub_cos_holder_low_freq hL hk hk_pi hMa hδ_pos ha_cd.continuous
        hb_cd.continuous ha_b hb_b hDtN hξ'0 hα2_le hξ'_le
      have hibp := pdBoxIntegral_mul_cos_two_pi_m_le hL hMdW_nn hW_cd hW_db hξ'0 hM_ge1
      dsimp only at hsub hb1 hb2
      have hsum_le : ‖boxFourier3D L (fun z => W (pdFoldCoord0 L z)) (-ξ)‖ ≤
          pdWestLowFreqConst L M_a * (1 + k) ^ 4 * δ ^ (1 / 3 : ℝ) +
          pdWestLowFreqConst L M_a * (1 + k) ^ 4 * δ ^ (1 / 3 : ℝ) +
          L ^ 4 * M_dW / (2 * Real.pi * (M_osc : ℝ)) := by linarith
      exact hsum_le.trans_eq (by dsimp only [ε_R]; ring)
    have hstab := h_minus_1_stability_of_boxFourier_ball_bound hL (by positivity : 0 ≤ 2 * M_a)
      hR_pos hε_R_nn hW_fold_cont hW_fold_bd hlow hφ hφ_supp
    have hRpi_le : R_cut / Real.pi ≤ 1 + k := by
      have h1 : R_cut / Real.pi ≤ (k / 2) / Real.pi :=
        div_le_div_of_nonneg_right hR_le_k2 Real.pi_pos.le
      have h2 : (k / 2) / Real.pi ≤ k := by
        rw [div_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
        have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        simpa using mul_le_mul_of_nonneg_left h2pi
          hk.1.le
      linarith
    have hRpi32_le : (R_cut / Real.pi) ^ (3 / 2 : ℝ) ≤ (1 + k) ^ 2 := by
      have h1 := Real.rpow_le_rpow (by positivity) hRpi_le (by norm_num : (0 : ℝ) ≤ 3 / 2)
      have h2 : (1 + k) ^ (3 / 2 : ℝ) ≤ (1 + k) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [hk.1]) (by norm_num)
      rw [Real.rpow_two] at h2; exact h1.trans h2
    have hnoise_term : (2 * pdWestLowFreqConst L M_a * (1 + k) ^ 4 * δ ^ (1 / 3 : ℝ)) *
          (R_cut / Real.pi) ^ (3 / 2 : ℝ) ≤ C₁ * (1 + k) ^ 6 * δ ^ (1 / 3 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hRpi32_le
        (by have := Real.rpow_pos_of_pos hδ_pos (1 / 3 : ℝ); positivity :
          0 ≤ 2 * pdWestLowFreqConst L M_a * (1 + k) ^ 4 * δ ^ (1 / 3 : ℝ))
      exact h1.trans_eq (by dsimp only [C₁]; ring)
    have hbal := west_osc_tail_balance hL hMa hMdW_nn hS1
    have hden_le : k + t / D ≤ (6 * Real.pi / L) * S := by
      have h1 : (6 * Real.pi / L) * S = 3 * k := by
        dsimp only [S]; field_simp [Real.pi_pos.ne', hL.ne']; ring
      linarith [hk.1]
    have hS25_inv : 1 / S ^ (2 / 5 : ℝ) ≤
        (6 * Real.pi / L) ^ (2 / 5 : ℝ) / (k + t / D) ^ (2 / 5 : ℝ) := by
      have hrp := Real.rpow_le_rpow hden_pos.le hden_le (by norm_num : (0 : ℝ) ≤ 2 / 5)
      rw [Real.mul_rpow (by positivity) hS_pos.le] at hrp
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hS_pos _) hden25_pos, one_mul]; linarith
    have hasymp : C_bal / S ^ (2 / 5 : ℝ) ≤ C₂ / (k + t / D) ^ (2 / 5 : ℝ) := by
      have h1 : C_bal / S ^ (2 / 5 : ℝ) = C_bal * (1 / S ^ (2 / 5 : ℝ)) := by ring
      have h2 : C_bal ≤ C_bal + C_cgo_eff := by linarith
      have h3 : (C_bal + C_cgo_eff) * (6 * Real.pi / L) ^ (2 / 5 : ℝ) ≤ C₂ := le_max_left _ _
      rw [h1]
      calc C_bal * (1 / S ^ (2 / 5 : ℝ))
          ≤ C_bal * ((6 * Real.pi / L) ^ (2 / 5 : ℝ) / (k + t / D) ^ (2 / 5 : ℝ)) :=
            mul_le_mul_of_nonneg_left hS25_inv hCbal_nn
        _ = (C_bal * (6 * Real.pi / L) ^ (2 / 5 : ℝ)) / (k + t / D) ^ (2 / 5 : ℝ) := by ring
        _ ≤ ((C_bal + C_cgo_eff) * (6 * Real.pi / L) ^ (2 / 5 : ℝ)) / (k + t / D) ^ (2 / 5 : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) hden25_pos.le
        _ ≤ C₂ / (k + t / D) ^ (2 / 5 : ℝ) := div_le_div_of_nonneg_right h3 hden25_pos.le
    have hcoeff : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) + 2 * M_a * Real.sqrt (L ^ 3) / R_cut ≤
        C₁ * (1 + k) ^ 6 * δ ^ (1 / 3 : ℝ) + C₂ / (k + t / D) ^ (2 / 5 : ℝ) := by
      dsimp only [ε_R]; rw [add_mul, add_assoc]
      exact add_le_add hnoise_term (hbal.trans hasymp)
    exact hstab.trans (mul_le_mul_of_nonneg_right hcoeff hφ_nn)
  · -- **CASE 2 (Low-Noise Regime `k / 2 < t / D`):**
    push Not at hregime
    have hk_lt : k < 2 * t / D := by linarith only [hregime, show 2 * (t / D) = 2 * t / D by ring]
    by_cases ht_big : t₀ ≤ t
    · -- **Subcase 2a (`t ≥ t₀`):** Regime B with `k`-free evanescent exponent!
      have ht_2pi : 2 * Real.pi * D / L ≤ t :=
        (le_max_left _ _).trans ((le_max_right _ _).trans ht_big)
      have ht_A₀ : A₀ + 1 ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht_big)
      set S_t : ℝ := (L / (2 * Real.pi)) * (t / D)
      have hSt1 : 1 ≤ S_t := by
        dsimp only [S_t]
        have h1 : 1 = (L / (2 * Real.pi)) * ((2 * Real.pi * D / L) / D) := by
          field_simp [hL.ne', Real.pi_pos.ne', hD_pos.ne']
        rw [h1]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right ht_2pi hD_pos.le) (by positivity)
      have hSt_pos : 0 < S_t := lt_of_lt_of_le zero_lt_one hSt1
      set M_osc : ℕ := Nat.floor S_t
      have hM_ge1 : 1 ≤ M_osc := Nat.le_floor (by exact_mod_cast hSt1)
      have hM_le_St : (M_osc : ℝ) ≤ S_t := Nat.floor_le hSt_pos.le
      set R_cut : ℝ := (Real.pi / L) * S_t ^ (2 / 5 : ℝ)
      have hR_pos : 0 < R_cut := by dsimp only [R_cut]; positivity
      have hSt25_le_St : S_t ^ (2 / 5 : ℝ) ≤ S_t := by
        have h := Real.rpow_le_rpow_of_exponent_le hSt1 (by norm_num : (2 / 5 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at h
      have hR_le_t2D : R_cut ≤ t / (2 * D) := by
        have h1 : (Real.pi / L) * S_t = t / (2 * D) := by
          dsimp only [S_t]; field_simp [Real.pi_pos.ne', hL.ne', hD_pos.ne']
        calc R_cut = (Real.pi / L) * S_t ^ (2 / 5 : ℝ) := rfl
          _ ≤ (Real.pi / L) * S_t := mul_le_mul_of_nonneg_left hSt25_le_St (by positivity)
          _ = t / (2 * D) := h1
      set ε_R : ℝ := 2 * K_cgo * (3 + 6 / D) ^ 4 * t ^ 4 * Real.exp (-t / 8) +
        L ^ 4 * M_dW / (2 * Real.pi * (M_osc : ℝ))
      have hε_R_nn : 0 ≤ ε_R := by
        have : (0 : ℝ) < (M_osc : ℝ) := Nat.cast_pos.mpr (by omega)
        dsimp only [ε_R]; positivity
      have hlow : ∀ ξ : R3, ‖ξ‖ ≤ R_cut →
          ‖boxFourier3D L (fun z => W (pdFoldCoord0 L z)) (-ξ)‖ ≤ ε_R := fun ξ hξ => by
        set ξ' : R3 := WithLp.toLp 2 ![0, ξ 1, ξ 2]
        have hξ'0 : ξ' 0 = 0 := rfl
        have hξ'_le : ‖ξ'‖ ≤ t / (2 * D) := ((west_norm_tan_le ξ).trans hξ).trans hR_le_t2D
        have hα1_le : |ξ 0 / 4| ≤ t / (2 * D) := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith [(west_abs_coord0_le_norm ξ).trans (hξ.trans hR_le_t2D)]
        have hα2_le : |Real.pi * (M_osc : ℝ) / L| ≤ t / (2 * D) := by
          rw [abs_of_nonneg (by positivity)]
          have h1 : Real.pi * S_t / L = t / (2 * D) := by
            dsimp only [S_t]; field_simp [Real.pi_pos.ne', hL.ne', hD_pos.ne']
          have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le_St Real.pi_pos.le)
            hL.le
          linarith
        have hsum1 : |ξ 0 / 4| + ‖ξ'‖ ≤ t / D := by
          have hhalf : t / (2 * D) + t / (2 * D) = t / D := by ring
          linarith
        have hsum2 : |Real.pi * (M_osc : ℝ) / L| + ‖ξ'‖ ≤ t / D := by
          have hhalf : t / (2 * D) + t / (2 * D) = t / D := by ring
          linarith
        have hsub := west_norm_boxFourier3D_pdFoldCoord0_le_sub hL hW_cd.continuous ξ M_osc
        have hb1 := pdWest_cgo_mode_case2a hL hk hk_pi hMa hδ_pos hδ_le ha_cd.continuous
          hb_cd.continuous ha_b hb_b hDtN hξ'0 hk_lt ht_A₀ hsum1
        have hb2 := pdWest_cgo_mode_case2a hL hk hk_pi hMa hδ_pos hδ_le ha_cd.continuous
          hb_cd.continuous ha_b hb_b hDtN hξ'0 hk_lt ht_A₀ hsum2
        have hibp := pdBoxIntegral_mul_cos_two_pi_m_le hL hMdW_nn hW_cd hW_db hξ'0 hM_ge1
        dsimp only at hsub hb1 hb2
        have hsum_le : ‖boxFourier3D L (fun z => W (pdFoldCoord0 L z)) (-ξ)‖ ≤
            K_cgo * (3 + 6 / D) ^ 4 * t ^ 4 * Real.exp (-t / 8) +
            K_cgo * (3 + 6 / D) ^ 4 * t ^ 4 * Real.exp (-t / 8) +
            L ^ 4 * M_dW / (2 * Real.pi * (M_osc : ℝ)) := by linarith
        exact hsum_le.trans_eq (by dsimp only [ε_R]; ring)
      have hstab := h_minus_1_stability_of_boxFourier_ball_bound hL (by positivity : 0 ≤ 2 * M_a)
        hR_pos hε_R_nn hW_fold_cont hW_fold_bd hlow hφ hφ_supp
      have hRpi_le : R_cut / Real.pi ≤ (1 / D) * t := by
        have h1 : R_cut / Real.pi ≤ (t / (2 * D)) / Real.pi :=
          div_le_div_of_nonneg_right hR_le_t2D Real.pi_pos.le
        have h2 : (t / (2 * D)) / Real.pi ≤ (1 / D) * t := by
          rw [div_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * D * Real.pi)]
          have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
          have hrew : (1 / D) * t * (2 * D * Real.pi) = t * (2 * Real.pi) := by
            field_simp [hD_pos.ne']
          rw [hrew]; simpa using mul_le_mul_of_nonneg_left h2pi ht_pos.le
        linarith
      have hRpi32 : (R_cut / Real.pi) ^ (3 / 2 : ℝ) ≤ (1 / D) ^ (3 / 2 : ℝ) * t ^ 2 := by
        have h1 := Real.rpow_le_rpow (by positivity) hRpi_le (by norm_num : (0 : ℝ) ≤ 3 / 2)
        rw [Real.mul_rpow (by positivity) ht_pos.le] at h1
        have ht32 : t ^ (3 / 2 : ℝ) ≤ t ^ 2 := by
          have := Real.rpow_le_rpow_of_exponent_le ht_ge1 (by norm_num : (3 / 2 : ℝ) ≤ 2)
          rwa [Real.rpow_two] at this
        exact h1.trans (mul_le_mul_of_nonneg_left ht32 (by positivity))
      have hcgo_term : (2 * K_cgo * (3 + 6 / D) ^ 4 * t ^ 4 * Real.exp (-t / 8)) *
            (R_cut / Real.pi) ^ (3 / 2 : ℝ) ≤ C_cgo_eff / S_t ^ (2 / 5 : ℝ) := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hSt_pos _)]
        have hSt_rew : S_t = (L / (2 * Real.pi * D)) * t := by
          dsimp only [S_t]; field_simp [Real.pi_pos.ne', hD_pos.ne']
        calc (2 * K_cgo * (3 + 6 / D) ^ 4 * t ^ 4 * Real.exp (-t / 8)) *
              (R_cut / Real.pi) ^ (3 / 2 : ℝ) * S_t ^ (2 / 5 : ℝ)
            ≤ (2 * K_cgo * (3 + 6 / D) ^ 4 * t ^ 4 * Real.exp (-t / 8)) *
                ((1 / D) ^ (3 / 2 : ℝ) * t ^ 2) * S_t :=
              mul_le_mul (mul_le_mul_of_nonneg_left hRpi32 (by positivity)) hSt25_le_St
                (Real.rpow_pos_of_pos hSt_pos _).le (by positivity)
          _ = 2 * K_cgo * (3 + 6 / D) ^ 4 * (1 / D) ^ (3 / 2 : ℝ) *
                (L / (2 * Real.pi * D)) * (t ^ 7 * Real.exp (-t / 8)) := by
              rw [hSt_rew]; ring
          _ ≤ 2 * K_cgo * (3 + 6 / D) ^ 4 * (1 / D) ^ (3 / 2 : ℝ) *
                (L / (2 * Real.pi * D)) * 10569646080 :=
              mul_le_mul_of_nonneg_left
                (west_rpow_seven_mul_exp_neg_div_8_le ht_pos) (by positivity)
          _ = C_cgo_eff := by dsimp only [C_cgo_eff]; ring
      have hbal := west_osc_tail_balance hL hMa hMdW_nn hSt1
      have hden_le : k + t / D ≤ (6 * Real.pi / L) * S_t := by
        have h1 : (6 * Real.pi / L) * S_t = 3 * t / D := by
          dsimp only [S_t]; field_simp [Real.pi_pos.ne', hL.ne', hD_pos.ne']; ring
        have h2 : 2 * t / D + t / D = 3 * t / D := by ring
        linarith only [hk_lt, h1, h2]
      have hSt25_inv : 1 / S_t ^ (2 / 5 : ℝ) ≤
          (6 * Real.pi / L) ^ (2 / 5 : ℝ) / (k + t / D) ^ (2 / 5 : ℝ) := by
        have hrp := Real.rpow_le_rpow hden_pos.le hden_le (by norm_num : (0 : ℝ) ≤ 2 / 5)
        rw [Real.mul_rpow (by positivity) hSt_pos.le] at hrp
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hSt_pos _) hden25_pos, one_mul]; linarith
      have hasymp : (C_bal + C_cgo_eff) / S_t ^ (2 / 5 : ℝ) ≤ C₂ / (k + t / D) ^ (2 / 5 : ℝ) := by
        have h1 : (C_bal + C_cgo_eff) / S_t ^ (2 / 5 : ℝ) =
            (C_bal + C_cgo_eff) * (1 / S_t ^ (2 / 5 : ℝ)) := by ring
        have h3 : (C_bal + C_cgo_eff) * (6 * Real.pi / L) ^ (2 / 5 : ℝ) ≤ C₂ := le_max_left _ _
        rw [h1]
        calc (C_bal + C_cgo_eff) * (1 / S_t ^ (2 / 5 : ℝ))
            ≤ (C_bal + C_cgo_eff) * ((6 * Real.pi / L) ^ (2 / 5 : ℝ) / (k + t / D) ^ (2 / 5 : ℝ)) :=
              mul_le_mul_of_nonneg_left hSt25_inv (by positivity)
          _ = ((C_bal + C_cgo_eff) * (6 * Real.pi / L) ^ (2 / 5 : ℝ)) / (k + t / D) ^ (2 / 5 : ℝ) :=
              by ring
          _ ≤ C₂ / (k + t / D) ^ (2 / 5 : ℝ) := div_le_div_of_nonneg_right h3 hden25_pos.le
      have hcoeff : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) + 2 * M_a * Real.sqrt (L ^ 3) / R_cut ≤
          C₁ * (1 + k) ^ 6 * δ ^ (1 / 3 : ℝ) + C₂ / (k + t / D) ^ (2 / 5 : ℝ) := by
        have hcomb : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) + 2 * M_a * Real.sqrt (L ^ 3) / R_cut ≤
            (C_bal + C_cgo_eff) / S_t ^ (2 / 5 : ℝ) := by
          dsimp only [ε_R]; rw [add_mul, add_assoc]
          have h1 := add_le_add hcgo_term hbal
          linarith only [h1, show C_cgo_eff / S_t ^ (2 / 5 : ℝ) + C_bal / S_t ^ (2 / 5 : ℝ) =
            (C_bal + C_cgo_eff) / S_t ^ (2 / 5 : ℝ) by ring]
        linarith only [hcomb, hasymp, hHolder_nn]
      exact hstab.trans (mul_le_mul_of_nonneg_right hcoeff hφ_nn)
    · -- **Subcase 2b (`t < t₀`):** Trivial Cauchy–Schwarz bound `2 M_a √(L³) ‖φ‖_{H¹}`!
      push Not at ht_big
      have hcs : |∫ z in boxSetND b3 L, W (pdFoldCoord0 L z) * φ z| ≤
          2 * M_a * Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ :=
        west_abs_integral_mul_le_embH1 hL (by positivity) hW_fold_cont hW_fold_bd hφ
      have hden_le_t0 : k + t / D ≤ 3 * t₀ / D := by
        have h1 : 3 * (t / D) ≤ 3 * t₀ / D := by
          have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht_big.le hD_pos.le)
            (by norm_num : (0 : ℝ) ≤ 3)
          linarith [show 3 * (t₀ / D) = 3 * t₀ / D by ring]
        linarith only [hk_lt, h1, show 2 * t / D + t / D = 3 * (t / D) by ring]
      have hrp_le : (k + t / D) ^ (2 / 5 : ℝ) ≤ (3 * t₀ / D) ^ (2 / 5 : ℝ) :=
        Real.rpow_le_rpow hden_pos.le hden_le_t0 (by norm_num)
      have hC_ge : 2 * M_a * Real.sqrt (L ^ 3) * (3 * t₀ / D) ^ (2 / 5 : ℝ) ≤ C₂ := le_max_right _ _
      have hcoef : 2 * M_a * Real.sqrt (L ^ 3) ≤ C₂ / (k + t / D) ^ (2 / 5 : ℝ) := by
        rw [le_div_iff₀ hden25_pos]
        exact (mul_le_mul_of_nonneg_left hrp_le (by positivity)).trans hC_ge
      calc |∫ z in boxSetND b3 L, W (pdFoldCoord0 L z) * φ z|
          ≤ 2 * M_a * Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := hcs
        _ ≤ (C₁ * (1 + k) ^ 6 * δ ^ (1 / 3 : ℝ) + C₂ / (k + t / D) ^ (2 / 5 : ℝ)) *
              ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ :=
            mul_le_mul_of_nonneg_right (by linarith) hφ_nn

/-! ### Section 4b: Headline Theorem 3 — Unweighted Interior `H⁻¹(Q_L)` Increasing Stability -/

private lemma west_continuous_boxPoint_coord (y : Fin 2 → ℝ) :
    Continuous (fun t : ℝ => boxPoint b3 0 t y) := by
  have heq : (fun t : ℝ => boxPoint b3 0 t y) = fun t => boxPoint b3 0 0 y + t • b3 0 :=
    funext fun t => boxPoint_eq_add_smul b3 0 t y
  rw [heq]; exact continuous_const.add (continuous_id.smul continuous_const)

private lemma west_boxPoint_coord0 (t : ℝ) (y : Fin 2 → ℝ) : (boxPoint b3 0 t y) 0 = t := by
  simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 0 t y

private lemma west_boxPoint_coord1 (t : ℝ) (y : Fin 2 → ℝ) : (boxPoint b3 0 t y) 1 = y 0 := by
  simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_succAbove b3 0 t y 0

private lemma west_boxPoint_coord2 (t : ℝ) (y : Fin 2 → ℝ) : (boxPoint b3 0 t y) 2 = y 1 := by
  simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_succAbove b3 0 t y 1

private lemma west_pdFoldCoord0_boxPoint (L t : ℝ) (y : Fin 2 → ℝ) :
    pdFoldCoord0 L (boxPoint b3 0 t y) = boxPoint b3 0 (|2 * t| - L / 2) y := by
  ext j; fin_cases j
  · change |2 * (boxPoint b3 0 t y) 0| - L / 2 = (boxPoint b3 0 (|2 * t| - L / 2) y) 0
    rw [west_boxPoint_coord0, west_boxPoint_coord0]
  · change (boxPoint b3 0 t y) 1 = (boxPoint b3 0 (|2 * t| - L / 2) y) 1
    rw [west_boxPoint_coord1, west_boxPoint_coord1]
  · change (boxPoint b3 0 t y) 2 = (boxPoint b3 0 (|2 * t| - L / 2) y) 2
    rw [west_boxPoint_coord2, west_boxPoint_coord2]

private lemma west_integral_boxSetND_eq_iterated_real {L : ℝ} (hL : 0 < L)
    {f : R3 → ℝ} (hf : Continuous f) :
    ∫ x in boxSetND b3 L, f x =
      ∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), f (boxPoint b3 0 t y) := by
  have hC := integral_boxSetND_eq_iterated b3 hL 0 (Complex.continuous_ofReal.comp hf)
  have hl : (∫ x in boxSetND b3 L, ((f x : ℝ) : ℂ)) = ((∫ x in boxSetND b3 L, f x : ℝ) : ℂ) :=
    integral_ofReal
  have hr_in : ∀ y : Fin 2 → ℝ,
      (∫ t in (-L / 2)..(L / 2), ((f (boxPoint b3 0 t y) : ℝ) : ℂ)) =
        ((∫ t in (-L / 2)..(L / 2), f (boxPoint b3 0 t y) : ℝ) : ℂ) := fun _ =>
    intervalIntegral.integral_ofReal
  have hC' : ∫ x in boxSetND b3 L, ((f x : ℝ) : ℂ) =
      ∫ y in boxCube 2 L, ((∫ t in (-L / 2)..(L / 2), f (boxPoint b3 0 t y) : ℝ) : ℂ) :=
    hC.trans (setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => hr_in y)
  have hr : (∫ y in boxCube 2 L, ((∫ t in (-L / 2)..(L / 2), f (boxPoint b3 0 t y) : ℝ) : ℂ)) =
      ((∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), f (boxPoint b3 0 t y) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hl, hr] at hC'
  exact Complex.ofReal_injective hC'

private lemma west_contDiff_unfoldCoordMap (L : ℝ) :
    ContDiff ℝ 2 (fun z : R3 => (WithLp.toLp 2 ![2 * z 0 - L / 2, z 1, z 2] : R3)) := by
  have heq : (fun z : R3 => (WithLp.toLp 2 ![2 * z 0 - L / 2, z 1, z 2] : R3)) =
      fun z => z + (z 0 - L / 2) • b3 0 := by
    ext z j; fin_cases j
    · change 2 * z 0 - L / 2 = z 0 + (z 0 - L / 2) * (b3 0) 0
      simp [b3, EuclideanSpace.basisFun_apply]; ring
    · change z 1 = z 1 + (z 0 - L / 2) * (b3 0) 1; simp [b3, EuclideanSpace.basisFun_apply]
    · change z 2 = z 2 + (z 0 - L / 2) * (b3 0) 2; simp [b3, EuclideanSpace.basisFun_apply]
  rw [heq]
  exact contDiff_id.add
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).sub contDiff_const).smul contDiff_const)

private lemma west_contDiff_unfoldHelmTest2 {L η : ℝ} (hL : 0 < L) (hη : 0 < η) (hηL : η < L)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ_supp : ∀ x : R3, x ∉ boxSetND b3 L → φ x = 0)
    (hφ_eta : ∀ x : R3, x 0 ≤ -L / 2 + η → φ x = 0) :
    ContDiff ℝ 2 (unfoldHelmTest L η 2 φ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz_lo : z 0 < η / 2
  · have hopen : IsOpen {w : R3 | w 0 < η / 2} :=
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const
    have hev : unfoldHelmTest L η 2 φ =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hz_lo) fun w hw => by
        unfold unfoldHelmTest; split_ifs
        · have hle : (WithLp.toLp 2 ![2 * w 0 - L / 2, w 1, w 2] : R3) 0 ≤ -L / 2 + η := by
            change 2 * w 0 - L / 2 ≤ -L / 2 + η; linarith [show w 0 < η / 2 from hw]
          rw [hφ_eta _ hle, mul_zero, zero_div]
        · rfl
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  · push Not at hz_lo
    by_cases hz_hi : L / 2 < z 0
    · have hopen : IsOpen {w : R3 | L / 2 < w 0} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
      have hev : unfoldHelmTest L η 2 φ =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (hopen.mem_nhds hz_hi) fun w hw => by
          unfold unfoldHelmTest; split_ifs
          · have hnot : (WithLp.toLp 2 ![2 * w 0 - L / 2, w 1, w 2] : R3) ∉ boxSetND b3 L := by
              intro hmem
              have h0 := (west_mem_closedBox3_coord (boxSetND_subset_closedBox3 L hmem) 0).2
              change 2 * w 0 - L / 2 ≤ L / 2 at h0; linarith [show L / 2 < w 0 from hw]
            rw [hφ_supp _ hnot, mul_zero, zero_div]
          · rfl
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
    · push Not at hz_hi
      have hopen : IsOpen {w : R3 | η / 4 < w 0 ∧ w 0 < 3 * L / 4} :=
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const)
      have hmem : z ∈ {w : R3 | η / 4 < w 0 ∧ w 0 < 3 * L / 4} := ⟨by linarith, by linarith⟩
      have hev : unfoldHelmTest L η 2 φ =ᶠ[𝓝 z] fun w =>
          2 * φ (WithLp.toLp 2 ![2 * w 0 - L / 2, w 1, w 2]) /
            Real.sin ((Real.pi / L) * w 0) :=
        Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun w hw => by
          unfold unfoldHelmTest
          simp only [hw.1, hw.2, and_self, ↓reduceIte, show (2 - 1 : ℕ) = 1 by rfl, pow_one]
      have hz_pos : 0 < z 0 := by linarith
      have hsin_pos : 0 < Real.sin ((Real.pi / L) * z 0) := by
        refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
        have h1 : (Real.pi / L) * z 0 ≤ (Real.pi / L) * (L / 2) :=
          mul_le_mul_of_nonneg_left hz_hi (by positivity)
        have h2 : (Real.pi / L) * (L / 2) = Real.pi / 2 := by field_simp [hL.ne']
        linarith [Real.pi_pos]
      have hnum : ContDiffAt ℝ 2 (fun w : R3 =>
          2 * φ (WithLp.toLp 2 ![2 * w 0 - L / 2, w 1, w 2])) z :=
        contDiffAt_const.mul ((hφ.comp (west_contDiff_unfoldCoordMap L)).contDiffAt)
      have hden : ContDiffAt ℝ 2 (fun w : R3 => Real.sin ((Real.pi / L) * w 0)) z :=
        (Real.contDiff_sin.comp
          (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)).contDiffAt
      exact (hnum.div hden hsin_pos.ne').congr_of_eventuallyEq hev

private lemma west_unfoldHelmTest2_supp {L η : ℝ} (hL : 0 < L) (hη : 0 < η)
    {φ : R3 → ℝ} (hφ_supp : ∀ x : R3, x ∉ boxSetND b3 L → φ x = 0) :
    ∀ z : R3, z ∉ boxSetND b3 L → unfoldHelmTest L η 2 φ z = 0 := by
  intro z hz
  unfold unfoldHelmTest; split_ifs with hstrip
  · set x : R3 := WithLp.toLp 2 ![2 * z 0 - L / 2, z 1, z 2]
    by_cases hx : x ∈ boxSetND b3 L
    · exfalso; apply hz; intro j
      have hj := hx j; rw [Set.mem_Ioc, sl_inner_b3] at hj ⊢
      fin_cases j
      · change -L / 2 < z 0 ∧ z 0 ≤ L / 2
        change -L / 2 < x 0 ∧ x 0 ≤ L / 2 at hj
        simp only [x, Matrix.cons_val_zero] at hj
        constructor <;> linarith [hstrip.1]
      · change -L / 2 < z 1 ∧ z 1 ≤ L / 2
        change -L / 2 < x 1 ∧ x 1 ≤ L / 2 at hj
        simpa [x] using hj
      · change -L / 2 < z 2 ∧ z 2 ≤ L / 2
        change -L / 2 < x 2 ∧ x 2 ≤ L / 2 at hj
        simpa [x] using hj
    · rw [hφ_supp x hx, mul_zero, zero_div]
  · rfl

private lemma west_integral_pdFoldCoord0_mul_unfoldHelmTest2_eq {L η : ℝ} (hL : 0 < L)
    (hη : 0 < η) (hηL : η < L) {g φ : R3 → ℝ} (hg : Continuous g) (hφ : ContDiff ℝ 2 φ)
    (hφ_supp : ∀ x : R3, x ∉ boxSetND b3 L → φ x = 0)
    (hφ_eta : ∀ x : R3, x 0 ≤ -L / 2 + η → φ x = 0) :
    let W : R3 → ℝ := fun x => g x * Real.sin ((Real.pi / (2 * L)) * (x 0 + L / 2))
    ∫ z in boxSetND b3 L, W (pdFoldCoord0 L z) * unfoldHelmTest L η 2 φ z =
      ∫ x in boxSetND b3 L, g x * φ x := by
  intro W
  have hψ_cd := west_contDiff_unfoldHelmTest2 hL hη hηL hφ hφ_supp hφ_eta
  have hW_c : Continuous W := hg.mul (contDiff_sin_x0_shift L (Real.pi / (2 * L))).continuous
  have hlhs_c : Continuous (fun z : R3 => W (pdFoldCoord0 L z) * unfoldHelmTest L η 2 φ z) :=
    (hW_c.comp (continuous_pdFoldCoord0 L)).mul hψ_cd.continuous
  have hrhs_c : Continuous (fun x : R3 => g x * φ x) := hg.mul hφ.continuous
  rw [west_integral_boxSetND_eq_iterated_real hL hlhs_c,
    west_integral_boxSetND_eq_iterated_real hL hrhs_c]
  refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
  have h_ic : Continuous (fun t : ℝ =>
      W (pdFoldCoord0 L (boxPoint b3 0 t y)) * unfoldHelmTest L η 2 φ (boxPoint b3 0 t y)) :=
    hlhs_c.comp (west_continuous_boxPoint_coord y)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (a := -L / 2) (b := 0) (c := L / 2)
    (h_ic.intervalIntegrable _ _) (h_ic.intervalIntegrable _ _)]
  have hzero_neg : ∫ t in (-L / 2)..0,
      W (pdFoldCoord0 L (boxPoint b3 0 t y)) * unfoldHelmTest L η 2 φ (boxPoint b3 0 t y) = 0 := by
    calc ∫ t in (-L / 2)..0,
          W (pdFoldCoord0 L (boxPoint b3 0 t y)) * unfoldHelmTest L η 2 φ (boxPoint b3 0 t y)
        = ∫ _t in (-L / 2)..0, (0 : ℝ) := intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le (by linarith : -L / 2 ≤ 0)] at ht
          have h0 : (boxPoint b3 0 t y) 0 = t := west_boxPoint_coord0 t y
          have hnot : ¬(η / 4 < (boxPoint b3 0 t y) 0 ∧ (boxPoint b3 0 t y) 0 < 3 * L / 4) := by
            rw [h0]; intro h; linarith [h.1, ht.2]
          simp [unfoldHelmTest, hnot]
      _ = 0 := intervalIntegral.integral_zero
  rw [hzero_neg, zero_add]
  have hcongr_pos : ∫ t in (0 : ℝ)..(L / 2),
      W (pdFoldCoord0 L (boxPoint b3 0 t y)) * unfoldHelmTest L η 2 φ (boxPoint b3 0 t y) =
      ∫ t in (0 : ℝ)..(L / 2), 2 * (g (boxPoint b3 0 (2 * t - L / 2) y) *
        φ (boxPoint b3 0 (2 * t - L / 2) y)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ L / 2)] at ht
    have h0 : (boxPoint b3 0 t y) 0 = t := west_boxPoint_coord0 t y
    have hbp_eq : (WithLp.toLp 2 ![2 * (boxPoint b3 0 t y) 0 - L / 2,
        (boxPoint b3 0 t y) 1, (boxPoint b3 0 t y) 2] : R3) =
        boxPoint b3 0 (2 * t - L / 2) y := by
      ext j; fin_cases j
      · change 2 * (boxPoint b3 0 t y) 0 - L / 2 = (boxPoint b3 0 (2 * t - L / 2) y) 0
        rw [west_boxPoint_coord0, west_boxPoint_coord0]
      · change (boxPoint b3 0 t y) 1 = (boxPoint b3 0 (2 * t - L / 2) y) 1
        rw [west_boxPoint_coord1, west_boxPoint_coord1]
      · change (boxPoint b3 0 t y) 2 = (boxPoint b3 0 (2 * t - L / 2) y) 2
        rw [west_boxPoint_coord2, west_boxPoint_coord2]
    have hfold_eq : pdFoldCoord0 L (boxPoint b3 0 t y) = boxPoint b3 0 (2 * t - L / 2) y := by
      rw [west_pdFoldCoord0_boxPoint, abs_of_nonneg (by linarith [ht.1] : 0 ≤ 2 * t)]
    unfold unfoldHelmTest
    split_ifs with hstrip
    · rw [hbp_eq, hfold_eq]; dsimp only [W]
      have harg : (Real.pi / (2 * L)) * ((boxPoint b3 0 (2 * t - L / 2) y) 0 + L / 2) =
          (Real.pi / L) * t := by
        rw [west_boxPoint_coord0]; field_simp [hL.ne']; ring
      have ht_pos : 0 < t := by rw [h0] at hstrip; linarith [hstrip.1]
      have hsin_pos : 0 < Real.sin ((Real.pi / L) * t) := by
        refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
        have h1 : (Real.pi / L) * t ≤ (Real.pi / L) * (L / 2) :=
          mul_le_mul_of_nonneg_left ht.2 (by positivity)
        have h2 : (Real.pi / L) * (L / 2) = Real.pi / 2 := by field_simp [hL.ne']
        linarith [Real.pi_pos]
      rw [harg, h0, show (2 - 1 : ℕ) = 1 by rfl, pow_one]
      have hrew : g (boxPoint b3 0 (2 * t - L / 2) y) * Real.sin ((Real.pi / L) * t) *
            (2 * φ (boxPoint b3 0 (2 * t - L / 2) y) / Real.sin ((Real.pi / L) * t)) =
          2 * (g (boxPoint b3 0 (2 * t - L / 2) y) * φ (boxPoint b3 0 (2 * t - L / 2) y)) *
            (Real.sin ((Real.pi / L) * t) / Real.sin ((Real.pi / L) * t)) := by ring
      rw [hrew, div_self hsin_pos.ne', mul_one]
    · have hle : (boxPoint b3 0 (2 * t - L / 2) y) 0 ≤ -L / 2 + η := by
        have hlt3 : t < 3 * L / 4 := by linarith [ht.2]
        have hnot_lo : ¬(η / 4 < t) := fun h => hstrip (by rw [h0]; exact ⟨h, hlt3⟩)
        rw [west_boxPoint_coord0]; linarith
      rw [hφ_eta _ hle, mul_zero, mul_zero, mul_zero]
  rw [hcongr_pos, intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_mul_sub
    (f := fun u : ℝ => g (boxPoint b3 0 u y) * φ (boxPoint b3 0 u y))
    (a := (0 : ℝ)) (b := L / 2) (c := (2 : ℝ)) (by norm_num : (2 : ℝ) ≠ 0) (L / 2)
  have hlim1 : (2 : ℝ) * 0 - L / 2 = -L / 2 := by ring
  have hlim2 : (2 : ℝ) * (L / 2) - L / 2 = L / 2 := by ring
  rw [hlim1, hlim2] at hsub
  rw [show 2 * ∫ t in (0 : ℝ)..(L / 2),
      g (boxPoint b3 0 (2 * t - L / 2) y) * φ (boxPoint b3 0 (2 * t - L / 2) y) =
      2 * ((2 : ℝ)⁻¹ * ∫ u in (-L / 2)..(L / 2),
        g (boxPoint b3 0 u y) * φ (boxPoint b3 0 u y)) by rw [hsub, smul_eq_mul]]
  ring

private lemma west_norm_embH1_unfoldHelmTest2_le {L η : ℝ} (hL : 0 < L) (hη : 0 < η) (hηL : η < L)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ_supp : ∀ x : R3, x ∉ boxSetND b3 L → φ x = 0)
    (hφ_eta : ∀ x : R3, x 0 ≤ -L / 2 + η → φ x = 0) :
    let ψ := unfoldHelmTest L η 2 φ
    ‖embH1 L hL ψ ((west_contDiff_unfoldHelmTest2 hL hη hηL hφ hφ_supp hφ_eta).of_le
        (by norm_num))‖ ≤
      (4 * (L / η) + (2 * Real.pi / L) * (L / η) ^ 2) *
        ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
  intro ψ
  have hψ_cd := west_contDiff_unfoldHelmTest2 hL hη hηL hφ hφ_supp hφ_eta
  have hψ1 : ContDiff ℝ 1 ψ := hψ_cd.of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  set C_u : ℝ := 4 * (L / η) + (2 * Real.pi / L) * (L / η) ^ 2
  have hCu_nn : 0 ≤ C_u := by dsimp only [C_u]; positivity
  set Fφ : R3 → ℝ := fun x => φ x ^ 2 + ∑ j : Fin 3, dirDerivR b3 j φ x ^ 2
  have hFφ_nn : ∀ x : R3, 0 ≤ Fφ x := fun x =>
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hFφ_zero : ∀ x : R3, x 0 < -L / 2 + η → Fφ x = 0 := fun x hx => by
    have hopen : IsOpen {w : R3 | w 0 < -L / 2 + η} :=
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const
    have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hx) fun w hw => hφ_eta w (le_of_lt hw)
    have hφx : φ x = 0 := hev.self_of_nhds
    have hfd0 : fderiv ℝ φ x = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
    have hdj0 : ∀ j : Fin 3, dirDerivR b3 j φ x = 0 := fun j => by
      unfold dirDerivR; rw [hfd0]; simp
    dsimp only [Fφ]; simp [hφx, hdj0]
  have hpt_sq : ∀ z : R3,
      ψ z ^ 2 + ∑ j : Fin 3, dirDerivR b3 j ψ z ^ 2 ≤
        2 * C_u ^ 2 * Fφ (WithLp.toLp 2 ![2 * z 0 - L / 2, z 1, z 2]) := by
    intro z
    set x : R3 := WithLp.toLp 2 ![2 * z 0 - L / 2, z 1, z 2]
    by_cases hz_band : η / 2 ≤ z 0 ∧ z 0 ≤ L / 2
    · set u : ℝ := (Real.pi / L) * z 0
      set s : ℝ := Real.sin u
      have hz_pos : 0 < z 0 := by linarith [hz_band.1]
      have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
      have hu_le : u ≤ Real.pi / 2 := by
        dsimp only [u]
        have h1 : (Real.pi / L) * z 0 ≤ (Real.pi / L) * (L / 2) :=
          mul_le_mul_of_nonneg_left hz_band.2 (by positivity)
        have h2 : (Real.pi / L) * (L / 2) = Real.pi / 2 := by field_simp [hL.ne']
        linarith
      have hs_ge : η / L ≤ s := by
        have hj := Real.mul_le_sin hu_nn hu_le
        have h1 : 2 / Real.pi * u = 2 * z 0 / L := by
          dsimp only [u]; field_simp [Real.pi_pos.ne', hL.ne']
        have h2 : η / L ≤ 2 * z 0 / L := div_le_div_of_nonneg_right (by linarith [hz_band.1]) hL.le
        linarith
      have hs_pos : 0 < s := lt_of_lt_of_le (div_pos hη hL) hs_ge
      have hinv_s : s⁻¹ ≤ L / η := by
        rw [inv_eq_one_div, div_le_div_iff₀ hs_pos hη, one_mul]
        have := mul_le_mul_of_nonneg_left hs_ge hL.le
        have hLcan : L * (η / L) = η := mul_div_cancel₀ _ hL.ne'
        linarith
      have hopen : IsOpen {w : R3 | η / 4 < w 0 ∧ w 0 < 3 * L / 4} :=
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const)
      have hmem : z ∈ {w : R3 | η / 4 < w 0 ∧ w 0 < 3 * L / 4} :=
        ⟨by linarith [hz_band.1], by linarith [hz_band.2]⟩
      have hev : ψ =ᶠ[𝓝 z] fun w : R3 =>
          (2 * φ (WithLp.toLp 2 ![2 * w 0 - L / 2, w 1, w 2])) *
            (Real.sin ((Real.pi / L) * w 0))⁻¹ :=
        Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun w hw => by
          change unfoldHelmTest L η 2 φ w = _
          unfold unfoldHelmTest
          simp only [hw.1, hw.2, and_self, ↓reduceIte, show (2 - 1 : ℕ) = 1 by rfl, pow_one]
          rw [div_eq_mul_inv]
      have hval : |ψ z| ≤ (2 * (L / η)) * |φ x| := by
        change |unfoldHelmTest L η 2 φ z| ≤ (2 * (L / η)) * |φ x|
        unfold unfoldHelmTest
        simp only [hmem.1, hmem.2, and_self, ↓reduceIte, show (2 - 1 : ℕ) = 1 by rfl, pow_one]
        change |2 * φ x / s| ≤ (2 * (L / η)) * |φ x|
        rw [abs_div, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hs_pos]
        calc 2 * |φ x| / s = 2 * s⁻¹ * |φ x| := by ring
          _ ≤ 2 * (L / η) * |φ x| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hinv_s zero_le_two) (abs_nonneg _)
      have hM_fd : HasFDerivAt
          (fun w : R3 => (WithLp.toLp 2 ![2 * w 0 - L / 2, w 1, w 2] : R3))
          (ContinuousLinearMap.id ℝ R3 +
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (b3 0)) z := by
        have hlin : (fun w : R3 => (WithLp.toLp 2 ![2 * w 0 - L / 2, w 1, w 2] : R3)) =
            fun w : R3 => (ContinuousLinearMap.id ℝ R3 +
              (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (b3 0)) w + (-L / 2) • b3 0 := by
          ext w j; fin_cases j
          · simp [b3, EuclideanSpace.basisFun_apply]; ring
          · simp [b3, EuclideanSpace.basisFun_apply]
          · simp [b3, EuclideanSpace.basisFun_apply]
        rw [hlin]
        exact ((ContinuousLinearMap.id ℝ R3 +
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (b3 0)).hasFDerivAt).add_const _
      have hnum_fd :=
        ((hφ1.differentiable (by norm_num) x).hasFDerivAt.comp z hM_fd).const_mul (2 : ℝ)
      have hu_fd : HasFDerivAt (fun w : R3 => (Real.pi / L) * w 0)
          ((Real.pi / L) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_mul (Real.pi / L)
      have hden_inv_fd := ((Real.hasDerivAt_sin u).inv hs_pos.ne').comp_hasFDerivAt z hu_fd
      have hψ_fd := (hnum_fd.mul hden_inv_fd).congr_of_eventuallyEq hev
      have hdj : ∀ j : Fin 3, |dirDerivR b3 j ψ z| ≤
          if j = 0 then (4 * (L / η)) * |dirDerivR b3 0 φ x| +
              ((2 * Real.pi / L) * (L / η) ^ 2) * |φ x|
          else (2 * (L / η)) * |dirDerivR b3 j φ x| := fun j => by
        have hdd : dirDerivR b3 j ψ z = (fderiv ℝ ψ z) (b3 j) := rfl
        rw [hdd, hψ_fd.fderiv]
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
          Function.comp_apply]
        have hproj : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) (b3 j) =
            if j = 0 then 1 else 0 := by
          change (b3 j) 0 = _; fin_cases j <;> simp [b3, EuclideanSpace.basisFun_apply]
        rw [hproj]
        by_cases hj : j = 0
        · subst hj; simp only [↓reduceIte, one_smul, mul_one]
          have h2v : (fderiv ℝ φ x) (b3 0 + b3 0) = 2 * dirDerivR b3 0 φ x := by
            rw [map_add]; unfold dirDerivR; ring
          rw [h2v]
          change |2 * φ x * (-(Real.cos u) / s ^ 2 * (Real.pi / L)) +
              s⁻¹ * (2 * (2 * dirDerivR b3 0 φ x))| ≤ _
          have hfrac : 2 * φ x * (-(Real.cos u) / s ^ 2 * (Real.pi / L)) +
              s⁻¹ * (2 * (2 * dirDerivR b3 0 φ x)) =
              4 * dirDerivR b3 0 φ x / s - 2 * (Real.pi / L) * Real.cos u * φ x / s ^ 2 := by
            field_simp [hs_pos.ne']; ring
          rw [hfrac]
          have ha1 : |4 * dirDerivR b3 0 φ x / s| ≤ (4 * (L / η)) * |dirDerivR b3 0 φ x| := by
            rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hs_pos]
            calc 4 * |dirDerivR b3 0 φ x| / s = 4 * s⁻¹ * |dirDerivR b3 0 φ x| := by ring
              _ ≤ 4 * (L / η) * |dirDerivR b3 0 φ x| :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_s (by norm_num))
                    (abs_nonneg _)
          have ha2 : |2 * (Real.pi / L) * Real.cos u * φ x / s ^ 2| ≤
              ((2 * Real.pi / L) * (L / η) ^ 2) * |φ x| := by
            rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two,
              abs_of_pos (div_pos Real.pi_pos hL), abs_pow, abs_of_pos hs_pos]
            have hpow : (s ^ 2)⁻¹ ≤ (L / η) ^ 2 := by
              rw [← inv_pow]; exact pow_le_pow_left₀ (inv_pos.mpr hs_pos).le hinv_s 2
            have hnum_le : 2 * (Real.pi / L) * |Real.cos u| * |φ x| ≤
                (2 * Real.pi / L) * |φ x| := by
              have h1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one u)
                (by positivity : 0 ≤ 2 * (Real.pi / L))
              have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (φ x))
              exact h2.trans_eq (by ring)
            calc 2 * (Real.pi / L) * |Real.cos u| * |φ x| / s ^ 2
                = (s ^ 2)⁻¹ * (2 * (Real.pi / L) * |Real.cos u| * |φ x|) := by ring
              _ ≤ (L / η) ^ 2 * ((2 * Real.pi / L) * |φ x|) :=
                  mul_le_mul hpow hnum_le (by positivity) (by positivity)
              _ = _ := by ring
          exact (abs_sub _ _).trans (add_le_add ha1 ha2)
        · simp only [hj, ↓reduceIte, zero_smul, add_zero, mul_zero, zero_add]
          change |s⁻¹ * (2 * (fderiv ℝ φ x) (b3 j))| ≤ _
          have hfrac : s⁻¹ * (2 * (fderiv ℝ φ x) (b3 j)) = 2 * dirDerivR b3 j φ x / s := by
            unfold dirDerivR; rw [div_eq_mul_inv]; ring
          rw [hfrac, abs_div, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hs_pos]
          calc 2 * |dirDerivR b3 j φ x| / s = 2 * s⁻¹ * |dirDerivR b3 j φ x| := by ring
            _ ≤ 2 * (L / η) * |dirDerivR b3 j φ x| :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_s zero_le_two)
                  (abs_nonneg _)
      have hA_le : 4 * (L / η) ≤ C_u := by
        dsimp only [C_u]; linarith [(by positivity : 0 ≤ (2 * Real.pi / L) * (L / η) ^ 2)]
      have hB_le : (2 * Real.pi / L) * (L / η) ^ 2 ≤ C_u := by
        dsimp only [C_u]; linarith [(by positivity : 0 ≤ 4 * (L / η))]
      have h2_le : 2 * (L / η) ≤ C_u := by linarith [(by positivity : 0 ≤ L / η)]
      have hv_sq : ψ z ^ 2 ≤ C_u ^ 2 * φ x ^ 2 := by
        have h1 : |ψ z| ≤ C_u * |φ x| :=
          hval.trans (mul_le_mul_of_nonneg_right h2_le (abs_nonneg _))
        have := pow_le_pow_left₀ (abs_nonneg _) h1 2; rwa [sq_abs, mul_pow, sq_abs] at this
      have hd0_sq : dirDerivR b3 0 ψ z ^ 2 ≤
          C_u ^ 2 * dirDerivR b3 0 φ x ^ 2 + C_u ^ 2 * φ x ^ 2 := by
        have h0 := hdj 0; simp only [↓reduceIte] at h0
        have hsq := pow_le_pow_left₀ (abs_nonneg _) h0 2; rw [sq_abs] at hsq
        set A0 : ℝ := 4 * (L / η)
        set B0 : ℝ := (2 * Real.pi / L) * (L / η) ^ 2
        have hcs : (A0 * |dirDerivR b3 0 φ x| + B0 * |φ x|) ^ 2 ≤
            (A0 + B0) * (A0 * |dirDerivR b3 0 φ x| ^ 2 + B0 * |φ x| ^ 2) := by
          have hA0 : 0 ≤ A0 := by dsimp only [A0]; positivity
          have hB0 : 0 ≤ B0 := by dsimp only [B0]; positivity
          nlinarith [mul_nonneg (mul_nonneg hA0 hB0) (sq_nonneg (|dirDerivR b3 0 φ x| - |φ x|))]
        have h1 : A0 * |dirDerivR b3 0 φ x| ^ 2 + B0 * |φ x| ^ 2 ≤
            C_u * dirDerivR b3 0 φ x ^ 2 + C_u * φ x ^ 2 := by
          rw [sq_abs, sq_abs]
          exact add_le_add (mul_le_mul_of_nonneg_right hA_le (sq_nonneg _))
            (mul_le_mul_of_nonneg_right hB_le (sq_nonneg _))
        calc dirDerivR b3 0 ψ z ^ 2
            ≤ C_u * (A0 * |dirDerivR b3 0 φ x| ^ 2 + B0 * |φ x| ^ 2) := hsq.trans hcs
          _ ≤ C_u * (C_u * dirDerivR b3 0 φ x ^ 2 + C_u * φ x ^ 2) :=
              mul_le_mul_of_nonneg_left h1 hCu_nn
          _ = C_u ^ 2 * dirDerivR b3 0 φ x ^ 2 + C_u ^ 2 * φ x ^ 2 := by ring
      have hdj_sq : ∀ j : Fin 3, j ≠ 0 →
          dirDerivR b3 j ψ z ^ 2 ≤ C_u ^ 2 * dirDerivR b3 j φ x ^ 2 := fun j hj => by
        have h := hdj j; simp only [hj, ↓reduceIte] at h
        have h1 : |dirDerivR b3 j ψ z| ≤ C_u * |dirDerivR b3 j φ x| :=
          h.trans (mul_le_mul_of_nonneg_right h2_le (abs_nonneg _))
        have := pow_le_pow_left₀ (abs_nonneg _) h1 2; rwa [sq_abs, mul_pow, sq_abs] at this
      rw [Fin.sum_univ_three]; dsimp only [Fφ]; rw [Fin.sum_univ_three]
      have h1 := hdj_sq 1 (by decide)
      have h2 := hdj_sq 2 (by decide)
      nlinarith [sq_nonneg C_u, sq_nonneg (dirDerivR b3 0 φ x),
        sq_nonneg (dirDerivR b3 1 φ x), sq_nonneg (dirDerivR b3 2 φ x)]
    · have hzero_nbhd : ψ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        by_cases hlo : z 0 < η / 2
        · have hopen : IsOpen {w : R3 | w 0 < η / 2} :=
            isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const
          refine Filter.eventuallyEq_of_mem (hopen.mem_nhds hlo) fun w hw => ?_
          change unfoldHelmTest L η 2 φ w = 0; unfold unfoldHelmTest; split_ifs
          · have hle : (WithLp.toLp 2 ![2 * w 0 - L / 2, w 1, w 2] : R3) 0 ≤ -L / 2 + η := by
              change 2 * w 0 - L / 2 ≤ -L / 2 + η; linarith [show w 0 < η / 2 from hw]
            rw [hφ_eta _ hle, mul_zero, zero_div]
          · rfl
        · have hhi : L / 2 < z 0 := by by_contra hle; exact hz_band ⟨by linarith, by linarith⟩
          have hopen : IsOpen {w : R3 | L / 2 < w 0} :=
            isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
          refine Filter.eventuallyEq_of_mem (hopen.mem_nhds hhi) fun w hw => ?_
          change unfoldHelmTest L η 2 φ w = 0; unfold unfoldHelmTest; split_ifs
          · have hnot : (WithLp.toLp 2 ![2 * w 0 - L / 2, w 1, w 2] : R3) ∉ boxSetND b3 L := by
              intro hmem
              have h0 := (west_mem_closedBox3_coord (boxSetND_subset_closedBox3 L hmem) 0).2
              change 2 * w 0 - L / 2 ≤ L / 2 at h0; linarith [show L / 2 < w 0 from hw]
            rw [hφ_supp _ hnot, mul_zero, zero_div]
          · rfl
      have hψ0 : ψ z = 0 := hzero_nbhd.self_of_nhds
      have hfd0 : fderiv ℝ ψ z = 0 := by rw [hzero_nbhd.fderiv_eq, fderiv_const_apply]
      have hdj0 : ∀ j : Fin 3, dirDerivR b3 j ψ z = 0 := fun j => by
        unfold dirDerivR; rw [hfd0]; simp
      simp only [hψ0, hdj0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, add_zero]
      exact mul_nonneg (by positivity) (hFφ_nn x)
  have hFφ_cont : Continuous Fφ :=
    (hφ1.continuous.pow 2).add (sl_cont_finset_sum _ fun j _ =>
      (((ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp
        (hφ1.continuous_fderiv (by norm_num))).pow 2))
  have hFψ_cont : Continuous (fun z : R3 => ψ z ^ 2 + ∑ j : Fin 3, dirDerivR b3 j ψ z ^ 2) :=
    (hψ1.continuous.pow 2).add (sl_cont_finset_sum _ fun j _ =>
      (((ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp
        (hψ1.continuous_fderiv (by norm_num))).pow 2))
  have hFrhs_cont : Continuous (fun z : R3 =>
      2 * C_u ^ 2 * Fφ (WithLp.toLp 2 ![2 * z 0 - L / 2, z 1, z 2])) :=
    continuous_const.mul (hFφ_cont.comp (west_contDiff_unfoldCoordMap L).continuous)
  have hsq_int : ∫ z in boxSetND b3 L, (ψ z ^ 2 + ∑ j : Fin 3, dirDerivR b3 j ψ z ^ 2) ≤
      C_u ^ 2 * ∫ x in boxSetND b3 L, Fφ x := by
    have hmono := setIntegral_mono_on
      (integrableOn_boxSetND_of_continuousR b3 L hFψ_cont)
      (integrableOn_boxSetND_of_continuousR b3 L hFrhs_cont)
      (measurableSet_boxSetND b3 L) fun z _ => hpt_sq z
    refine hmono.trans_eq ?_
    rw [west_integral_boxSetND_eq_iterated_real hL hFrhs_cont,
      west_integral_boxSetND_eq_iterated_real hL hFφ_cont, ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
    have hbase_c : Continuous (fun t : ℝ => Fφ (boxPoint b3 0 (2 * t - L / 2) y)) :=
      hFφ_cont.comp ((west_continuous_boxPoint_coord y).comp
        ((continuous_const.mul continuous_id).sub continuous_const))
    have heq_f : ∀ t : ℝ, 2 * C_u ^ 2 *
        Fφ (WithLp.toLp 2 ![2 * (boxPoint b3 0 t y) 0 - L / 2,
          (boxPoint b3 0 t y) 1, (boxPoint b3 0 t y) 2]) =
        2 * C_u ^ 2 * Fφ (boxPoint b3 0 (2 * t - L / 2) y) := fun t => by
      congr 2; ext j; fin_cases j
      · change 2 * (boxPoint b3 0 t y) 0 - L / 2 = (boxPoint b3 0 (2 * t - L / 2) y) 0
        rw [west_boxPoint_coord0, west_boxPoint_coord0]
      · change (boxPoint b3 0 t y) 1 = (boxPoint b3 0 (2 * t - L / 2) y) 1
        rw [west_boxPoint_coord1, west_boxPoint_coord1]
      · change (boxPoint b3 0 t y) 2 = (boxPoint b3 0 (2 * t - L / 2) y) 2
        rw [west_boxPoint_coord2, west_boxPoint_coord2]
    simp_rw [heq_f]
    rw [intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hbase_c.intervalIntegrable (-L / 2) 0) (hbase_c.intervalIntegrable 0 (L / 2))]
    have hzero : ∫ t in (-L / 2)..0, Fφ (boxPoint b3 0 (2 * t - L / 2) y) = 0 := by
      calc ∫ t in (-L / 2)..0, Fφ (boxPoint b3 0 (2 * t - L / 2) y)
          = ∫ _t in (-L / 2)..0, (0 : ℝ) := intervalIntegral.integral_congr fun t ht => by
            rw [Set.uIcc_of_le (by linarith : -L / 2 ≤ 0)] at ht
            exact hFφ_zero _ (by rw [west_boxPoint_coord0]; linarith [ht.2])
        _ = 0 := intervalIntegral.integral_zero
    rw [hzero, zero_add]
    have hsub := intervalIntegral.integral_comp_mul_sub
      (f := fun u : ℝ => Fφ (boxPoint b3 0 u y))
      (a := (0 : ℝ)) (b := L / 2) (c := (2 : ℝ)) (by norm_num : (2 : ℝ) ≠ 0) (L / 2)
    have hlim1 : (2 : ℝ) * 0 - L / 2 = -L / 2 := by ring
    have hlim2 : (2 : ℝ) * (L / 2) - L / 2 = L / 2 := by ring
    rw [hlim1, hlim2] at hsub
    rw [hsub, smul_eq_mul]; ring
  have hnorm_eq : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 1 g),
      ‖embH1 L hL g hg‖ ^ 2 =
        ∫ x in boxSetND b3 L, (g x ^ 2 + ∑ j : Fin 3, dirDerivR b3 j g x ^ 2) := fun g hg => by
    rw [h1_norm_sq_eq L (embH1 L hL g hg), h1ValNormSq_embH1 hL hg, h1GradNormSq_embH1 hL hg]
    have hi1 : IntegrableOn (fun x : R3 => g x ^ 2) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L (f := fun x => g x ^ 2) (hg.continuous.pow 2)
    have hgd : ∀ (x : R3) (j : Fin 3), gradVec g x j = dirDerivR b3 j g x := fun x j => by
      simp [gradVec, dirDerivR, b3, EuclideanSpace.basisFun_apply]
    simp_rw [hgd]
    have hi2 : IntegrableOn (fun x : R3 => ∑ j : Fin 3, dirDerivR b3 j g x ^ 2)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L
        (f := fun x => ∑ j : Fin 3, dirDerivR b3 j g x ^ 2)
        (sl_cont_finset_sum Finset.univ fun j _ => (continuous_dirDerivR b3 j hg).pow 2)
    exact (integral_add hi1 hi2).symm
  have hsq : ‖embH1 L hL ψ hψ1‖ ^ 2 ≤ (C_u * ‖embH1 L hL φ hφ1‖) ^ 2 := by
    rw [mul_pow, hnorm_eq ψ hψ1, hnorm_eq φ hφ1]; exact hsq_int
  calc ‖embH1 L hL ψ hψ1‖ = Real.sqrt (‖embH1 L hL ψ hψ1‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((C_u * ‖embH1 L hL φ hφ1‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = C_u * ‖embH1 L hL φ hφ1‖ := Real.sqrt_sq (mul_nonneg hCu_nn (norm_nonneg _))

/-- **HEADLINE THEOREM 3 (Unweighted Interior `H⁻¹(Q_L)` Uniform-in-`k` Wavenumber-Increasing
Stability from Local Partial-Data `Γ × Γ` 3D Westervelt DtN Measurements):**
For ANY cube side `L > 0` and bounds `M_a, M_da ≥ 0`, there exist **explicit `k`-independent,
`δ`-independent, AND `η`-independent constants `C₁, C₂ ≥ 0`** such that for EVERY spectral-gap
wavenumber `k ≥ 2 π / L`, EVERY noise level `0 < δ ≤ 1 / 4`, EVERY margin `η > 0`, and EVERY
`C²` test `φ` supported in `Q_L` vanishing within distance `η` of the single inaccessible face
`Γ₀ = {x 0 = -L / 2}`:
$$\left|\int_{Q_L} (a - b)\,\varphi\right| \le
  \left(4\frac{L}{\eta} + \frac{2\pi}{L}\left(\frac{L}{\eta}\right)^2\right)
  \left(C_1 (1 + k)^6 \delta^{1/3} +
    \frac{C_2}{(k + \log(1/\delta) / (32 L))^{2/5}}\right) \|\varphi\|_{H^1(Q_L)}.$$ -/
theorem partialData_westervelt_interior_increasing_stability_3D
    {L M_a M_da : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hMda : 0 ≤ M_da) :
    let D : ℝ := 32 * L
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {k δ η : ℝ} (hk : IsHelmholtzSpectralGap L k) (_hk_ge : 2 * Real.pi / L ≤ k)
        (_hδ_pos : 0 < δ) (_hδ_le : δ ≤ 1 / 4) (_hη : 0 < η)
        {a b : R3 → ℝ} (ha_cd : ContDiff ℝ 1 a) (hb_cd : ContDiff ℝ 1 b)
        (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a) (hb_b : ∀ x ∈ closedBox3 L, |b x| ≤ M_a)
        (_ha_db : ∀ x ∈ closedBox3 L, |dirDerivR b3 0 a x| ≤ M_da)
        (_hb_db : ∀ x ∈ closedBox3 L, |dirDerivR b3 0 b x| ≤ M_da)
        (_hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
          (_hg_f : VanishesFace0 L g) (_hh_f : VanishesFace0 L h)
          (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k),
          |weakWesterveltDtN hL hk hMa ha_cd.continuous ha_b hg hsm
              (embH1 L hL h (hh.of_le (by norm_num))) -
            weakWesterveltDtN hL hk hMa hb_cd.continuous hb_b hg hsm
              (embH1 L hL h (hh.of_le (by norm_num)))| ≤
          δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
        {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ)
        (_hφ_supp : ∀ x : R3, x ∉ boxSetND b3 L → φ x = 0)
        (_hφ_eta : ∀ x : R3, x 0 ≤ -L / 2 + η → φ x = 0),
        |∫ x in boxSetND b3 L, (a x - b x) * φ x| ≤
          (4 * (L / η) + (2 * Real.pi / L) * (L / η) ^ 2) *
          (C₁ * (1 + k) ^ 6 * δ ^ (1 / 3 : ℝ) +
            C₂ / (k + Real.log (1 / δ) / D) ^ (2 / 5 : ℝ)) *
          ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
  intro D
  obtain ⟨C₁, C₂, hC₁_nn, hC₂_nn, hfold_all⟩ :=
    partialData_westervelt_folded_increasing_stability_3D hL hMa hMda
  refine ⟨C₁, C₂, hC₁_nn, hC₂_nn, ?_⟩
  intro k δ η hk hk_ge hδ_pos hδ_le hη a b ha_cd hb_cd ha_b hb_b ha_db hb_db hDtN
    φ hφ hφ_supp hφ_eta
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hlog_nn : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ_pos]; linarith)
  have hbr_nn : 0 ≤ C₁ * (1 + k) ^ 6 * δ ^ (1 / 3 : ℝ) +
      C₂ / (k + Real.log (1 / δ) / D) ^ (2 / 5 : ℝ) := by
    have := Real.rpow_pos_of_pos hδ_pos (1 / 3 : ℝ)
    have : 0 < k + Real.log (1 / δ) / D := by have := hk.1; positivity
    positivity
  by_cases hηL : η < L
  · have hψ_cd := west_contDiff_unfoldHelmTest2 hL hη hηL hφ hφ_supp hφ_eta
    have hψ_supp := west_unfoldHelmTest2_supp hL hη hφ_supp
    have hint_eq := west_integral_pdFoldCoord0_mul_unfoldHelmTest2_eq hL hη hηL
      (g := fun x => a x - b x) (ha_cd.continuous.sub hb_cd.continuous) hφ hφ_supp hφ_eta
    rw [← hint_eq]
    have hfold := hfold_all hk hk_ge hδ_pos hδ_le ha_cd hb_cd ha_b hb_b ha_db hb_db hDtN
      hψ_cd hψ_supp
    have hnorm := west_norm_embH1_unfoldHelmTest2_le hL hη hηL hφ hφ_supp hφ_eta
    calc |∫ z in boxSetND b3 L, _ * unfoldHelmTest L η 2 φ z|
        ≤ (C₁ * (1 + k) ^ 6 * δ ^ (1 / 3 : ℝ) +
            C₂ / (k + Real.log (1 / δ) / D) ^ (2 / 5 : ℝ)) *
            ‖embH1 L hL (unfoldHelmTest L η 2 φ) (hψ_cd.of_le (by norm_num))‖ := hfold
      _ ≤ (C₁ * (1 + k) ^ 6 * δ ^ (1 / 3 : ℝ) +
            C₂ / (k + Real.log (1 / δ) / D) ^ (2 / 5 : ℝ)) *
            ((4 * (L / η) + (2 * Real.pi / L) * (L / η) ^ 2) *
              ‖embH1 L hL φ (hφ.of_le (by norm_num))‖) :=
          mul_le_mul_of_nonneg_left hnorm hbr_nn
      _ = _ := by ring
  · push Not at hηL
    have hzero : ∫ x in boxSetND b3 L, (a x - b x) * φ x = 0 := by
      calc ∫ x in boxSetND b3 L, (a x - b x) * φ x
          = ∫ _x in boxSetND b3 L, (0 : ℝ) :=
            setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => by
              have h0 := (west_mem_closedBox3_coord (boxSetND_subset_closedBox3 L hx) 0).2
              rw [hφ_eta x (by linarith), mul_zero]
        _ = 0 := MeasureTheory.integral_zero _ _
    rw [hzero, abs_zero]
    exact mul_nonneg (mul_nonneg (by positivity) hbr_nn) (norm_nonneg _)

/-! ### Section 5: Headline Theorems 4 & 5 — Exact `Γ × Γ` Uniqueness & 3D Ultrasound Witness -/

/-- **HEADLINE THEOREM 4 (Exact `Γ × Γ` Uniqueness for 3D Time-Harmonic Westervelt Nonlinear
Acoustics at ANY Spectral-Gap Wavenumber `k ≥ π / L`):**
If two `C¹` acoustic nonlinearity parameters `a, b` with `|a|, |b| ≤ M_a` on `closedBox3 L` have
identical realizable weak `H¹` Westervelt DtN maps on face-vanishing data `g, h` (`VanishesFace0`),
then `a x = b x` for EVERY `x ∈ closedBox3 L`! -/
theorem partialData_westervelt_uniqueness_3D
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hk_ge : Real.pi / L ≤ k)
    (hMa : 0 ≤ M_a)
    {a b : R3 → ℝ} (ha_cd : ContDiff ℝ 1 a) (hb_cd : ContDiff ℝ 1 b)
    (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a) (hb_b : ∀ x ∈ closedBox3 L, |b x| ≤ M_a)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_f : VanishesFace0 L g) (_hh_f : VanishesFace0 L h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k),
      weakWesterveltDtN hL hk hMa ha_cd.continuous ha_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) =
      weakWesterveltDtN hL hk hMa hb_cd.continuous hb_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))) :
    ∀ x ∈ closedBox3 L, a x = b x := by
  let W : R3 → ℝ := fun x => (a x - b x) * Real.sin ((Real.pi / (2 * L)) * (x 0 + L / 2))
  have hW_cd : ContDiff ℝ 1 W :=
    (ha_cd.sub hb_cd).mul ((contDiff_sin_x0_shift L (Real.pi / (2 * L))).of_le (by norm_num))
  have hW_dcont : Continuous (dirDerivR b3 0 W) := continuous_dirDerivR b3 0 hW_cd
  obtain ⟨M_dW, hMdW_bd⟩ :=
    (isCompact_closedBox3 L).exists_bound_of_continuousOn hW_dcont.continuousOn
  set M_d : ℝ := max 0 M_dW
  have hMd_nn : 0 ≤ M_d := le_max_left _ _
  have hW_db : ∀ x ∈ closedBox3 L, |dirDerivR b3 0 W x| ≤ M_d := fun x hx => by
    have h1 : |dirDerivR b3 0 W x| ≤ M_dW := by simpa [Real.norm_eq_abs] using hMdW_bd x hx
    exact h1.trans (le_max_right _ _)
  have hmode0 : ∀ (α : ℝ) (η' : R3), η' 0 = 0 →
      ∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
        ((1 - Real.cos (2 * α * (x 0 + L / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪η', x⟫_ℝ : ℂ)) = 0 := fun α η' hη'0 => by
    set B : ℝ := Real.exp (L * (|α| + ‖η'‖))
    have hB_pos : 0 < B := Real.exp_pos _
    set C_err : ℝ := 32 * (L ^ 3 * B * westErrConst L M_a k * (4 * B) ^ 3)
    have hCerr_nn : 0 ≤ C_err := by
      have := westErrConst_nonneg (L := L) (M_a := M_a) hk.1.le; dsimp only [C_err]; positivity
    have hRk_pos : 0 < westerveltRadius L M_a k := westerveltRadius_pos hMa hk.1.le
    have hnorm0 : ‖∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
        ((1 - Real.cos (2 * α * (x 0 + L / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪η', x⟫_ℝ : ℂ))‖ = 0 := by
      apply le_antisymm _ (norm_nonneg _)
      by_contra hpos; push Not at hpos
      set I_val := ‖∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
        ((1 - Real.cos (2 * α * (x 0 + L / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪η', x⟫_ℝ : ℂ))‖
      set ε : ℝ := min (westerveltRadius L M_a k / (2 * B)) (I_val / (2 * (C_err + 1)))
      have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
      have hsmall : ε * 2 * B ≤ westerveltRadius L M_a k := by
        have h1 : ε ≤ westerveltRadius L M_a k / (2 * B) := min_le_left _ _
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * B)
        have h3 : westerveltRadius L M_a k / (2 * B) * (2 * B) = westerveltRadius L M_a k :=
          div_mul_cancel₀ _ (by positivity)
        linarith
      have hbd := pdWest_one_sub_cos_cgo_bound hL hk hk_ge hMa hε_pos le_rfl ha_cd.continuous
        hb_cd.continuous ha_b hb_b
        (fun g h hg hh hgf hhf hsm => by rw [hDtN g h hg hh hgf hhf hsm, sub_self, abs_zero]; simp)
        hη'0 hsmall
      dsimp only at hbd
      have hrew : 16 * ((2 / (k ^ 2 * ε ^ 2)) * (0 *
            (Real.sqrt (L ^ 3) * (1 + 2 * (1 + k + |α| + ‖η'‖)) * B)) +
          2 * (L ^ 3 * B * westErrConst L M_a k * (4 * B) ^ 3) * ε) = C_err * ε := by
        dsimp only [C_err]; ring
      rw [hrew] at hbd
      have hle_half : C_err * ε ≤ I_val / 2 := by
        have h1 : ε ≤ I_val / (2 * (C_err + 1)) := min_le_right _ _
        calc C_err * ε ≤ C_err * (I_val / (2 * (C_err + 1))) :=
              mul_le_mul_of_nonneg_left h1 hCerr_nn
          _ ≤ (C_err + 1) * (I_val / (2 * (C_err + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = I_val / 2 := by field_simp [(by positivity : 0 < C_err + 1).ne']
      linarith
    exact norm_eq_zero.mp hnorm0
  have hfour0 : ∀ ξ : R3, boxFourier3D L (fun z => W (pdFoldCoord0 L z)) (-ξ) = 0 := fun ξ => by
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    by_contra hpos; push Not at hpos
    set I_f := ‖boxFourier3D L (fun z => W (pdFoldCoord0 L z)) (-ξ)‖
    set ξ' : R3 := WithLp.toLp 2 ![0, ξ 1, ξ 2]
    have hξ'0 : ξ' 0 = 0 := rfl
    set M_osc : ℕ := Nat.floor (L ^ 4 * M_d / (Real.pi * I_f)) + 1
    have hM_ge1 : 1 ≤ M_osc := Nat.succ_le_succ (Nat.zero_le _)
    have hM_gt : L ^ 4 * M_d / (Real.pi * I_f) < (M_osc : ℝ) := by
      dsimp only [M_osc]; push_cast; exact Nat.lt_floor_add_one _
    have hsub := west_norm_boxFourier3D_pdFoldCoord0_le_sub hL hW_cd.continuous ξ M_osc
    have hm1 := hmode0 (ξ 0 / 4) ξ' hξ'0
    have hm2 := hmode0 (Real.pi * (M_osc : ℝ) / L) ξ' hξ'0
    have hibp := pdBoxIntegral_mul_cos_two_pi_m_le hL hMd_nn hW_cd hW_db hξ'0 hM_ge1
    dsimp only at hsub
    rw [hm1, hm2, norm_zero, zero_add, zero_add] at hsub
    have hlt_half : L ^ 4 * M_d / (2 * Real.pi * (M_osc : ℝ)) < I_f / 2 := by
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
      have h1 := mul_lt_mul_of_pos_left hM_gt (by positivity : 0 < Real.pi * I_f)
      have h2 : Real.pi * I_f * (L ^ 4 * M_d / (Real.pi * I_f)) = L ^ 4 * M_d :=
        mul_div_cancel₀ _ (by positivity)
      linarith
    linarith
  have hfold_zero : ∀ z ∈ closedBox3 L, W (pdFoldCoord0 L z) = 0 :=
    eq_zero_on_closedBox3_of_boxFourier_eq_zero hL
      (f := fun z => W (pdFoldCoord0 L z))
      (hW_cd.continuous.comp (continuous_pdFoldCoord0 L)) hfour0
  have hW_zero : ∀ x ∈ closedBox3 L, W x = 0 := fun x hx => by
    set z : R3 := WithLp.toLp 2 ![(x 0 + L / 2) / 2, x 1, x 2]
    have hx0 := west_mem_closedBox3_coord hx 0
    have hx1 := west_mem_closedBox3_coord hx 1
    have hx2 := west_mem_closedBox3_coord hx 2
    have hz_mem : z ∈ closedBox3 L := west_mem_closedBox3_of_coord fun j => by
      fin_cases j
      · change -L / 2 ≤ (x 0 + L / 2) / 2 ∧ (x 0 + L / 2) / 2 ≤ L / 2
        constructor <;> linarith [hx0.1, hx0.2]
      · exact hx1
      · exact hx2
    have hfold_z : pdFoldCoord0 L z = x := by
      ext j; fin_cases j
      · change |2 * ((x 0 + L / 2) / 2)| - L / 2 = x 0
        rw [show 2 * ((x 0 + L / 2) / 2) = x 0 + L / 2 by ring, abs_of_nonneg (by linarith [hx0.1])]
        ring
      · rfl
      · rfl
    rw [← hfold_z]; exact hfold_zero z hz_mem
  have hgt : ∀ x ∈ closedBox3 L, -L / 2 < x 0 → a x = b x := fun x hx hx_gt => by
    have hWx := hW_zero x hx
    dsimp only [W] at hWx
    have hsin_pos : 0 < Real.sin ((Real.pi / (2 * L)) * (x 0 + L / 2)) := by
      have hx0 := west_mem_closedBox3_coord hx 0
      refine Real.sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) (by linarith)) ?_
      have h1 : (Real.pi / (2 * L)) * (x 0 + L / 2) ≤ (Real.pi / (2 * L)) * L :=
        mul_le_mul_of_nonneg_left (by linarith [hx0.2]) (by positivity)
      have h2 : (Real.pi / (2 * L)) * L = Real.pi / 2 := by field_simp [hL.ne']
      linarith [Real.pi_pos]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hWx).resolve_right hsin_pos.ne')
  intro x hx
  have hx0 := west_mem_closedBox3_coord hx 0
  by_cases hgt0 : -L / 2 < x 0
  · exact hgt x hx hgt0
  · have hx0_eq : x 0 = -L / 2 := le_antisymm (not_lt.mp hgt0) hx0.1
    set seq : ℕ → R3 := fun n => x + (L / ((n : ℝ) + 2)) • b3 0
    have hb30_0 : (b3 0) 0 = 1 := by simp [b3, EuclideanSpace.basisFun_apply]
    have hseq_mem : ∀ n : ℕ, seq n ∈ closedBox3 L := fun n => by
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hstep_le : L / ((n : ℝ) + 2) ≤ L :=
        div_le_self hL.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact west_mem_closedBox3_of_coord fun j => by
        fin_cases j
        · change -L / 2 ≤ x 0 + L / ((n : ℝ) + 2) * (b3 0) 0 ∧
            x 0 + L / ((n : ℝ) + 2) * (b3 0) 0 ≤ L / 2
          rw [hb30_0, mul_one, hx0_eq]
          constructor <;> linarith [div_pos hL hn]
        · change -L / 2 ≤ x 1 + L / ((n : ℝ) + 2) * (b3 0) 1 ∧
            x 1 + L / ((n : ℝ) + 2) * (b3 0) 1 ≤ L / 2
          simp only [b3, EuclideanSpace.basisFun_apply]
          simpa using west_mem_closedBox3_coord hx 1
        · change -L / 2 ≤ x 2 + L / ((n : ℝ) + 2) * (b3 0) 2 ∧
            x 2 + L / ((n : ℝ) + 2) * (b3 0) 2 ≤ L / 2
          simp only [b3, EuclideanSpace.basisFun_apply]
          simpa using west_mem_closedBox3_coord hx 2
    have hseq_gt : ∀ n : ℕ, -L / 2 < (seq n) 0 := fun n => by
      change -L / 2 < x 0 + L / ((n : ℝ) + 2) * (b3 0) 0
      rw [hb30_0, mul_one, hx0_eq]
      linarith [div_pos hL (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    have hseq_eq : ∀ n : ℕ, a (seq n) = b (seq n) := fun n => hgt (seq n) (hseq_mem n) (hseq_gt n)
    have hstep_tend : Tendsto (fun n : ℕ => L / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hseq_tend : Tendsto seq atTop (𝓝 x) := by
      have h1 : Tendsto (fun n : ℕ => x + (L / ((n : ℝ) + 2)) • b3 0) atTop
          (𝓝 (x + (0 : ℝ) • b3 0)) :=
        tendsto_const_nhds.add (hstep_tend.smul tendsto_const_nhds)
      simpa [seq] using h1
    have ha_tend : Tendsto (fun n => a (seq n)) atTop (𝓝 (a x)) :=
      (ha_cd.continuous.tendsto x).comp hseq_tend
    have hb_tend : Tendsto (fun n => b (seq n)) atTop (𝓝 (b x)) :=
      (hb_cd.continuous.tendsto x).comp hseq_tend
    have ha_eq_hb : Tendsto (fun n => a (seq n)) atTop (𝓝 (b x)) := by
      simpa [hseq_eq] using hb_tend
    exact tendsto_nhds_unique ha_tend ha_eq_hb

/-- **HEADLINE THEOREM 5 (Non-Vacuous Concrete 3D Nonlinear Ultrasound Westervelt Witness Across
the Unbounded Spectral-Gap Sequence `k_M = π √(M + 1/2)` for ALL `M ≥ 4`):**
On `Q_1` with `M_a = 1`, for the genuine non-polynomial rational 3D Westervelt PDE
`-(1 - slBump3D(x) u) Δu - k_M² u = 0` vs. the linear acoustic Helmholtz PDE `-Δu - k_M² u = 0`,
for **EVERY `M ≥ 4`**:
1. Exact pointwise Westervelt PDE equivalence holds wherever `|a(x) u(x)| < 1`, `2 π ≤ k_M`,
   and `a 0 = 1 ≠ 0 = b 0`;
2. An explicit nonzero face-vanishing trace `c * (x 0 + 1 / 2) * cornerSqTrace 1 x` (`c > 0`,
   vanishing on `Γ₀ = {x 0 = -1 / 2}`) admits a realizable weak `H¹(Q_1) ∩ C(closedBox3 1)`
   Westervelt solution with **boundary trace realization**, **strict shock-free non-degeneracy**
   (`1 - a(x) u(x) ≥ 1 / 2 > 0` everywhere on `closedBox3 1`), AND **full weak-`H¹` small-solution
   uniqueness**;
3. There exist `C²` traces `g, h` **BOTH vanishing on the inaccessible face `x 0 = -1 / 2`** at
   which the Westervelt nonlinear acoustic and linear Helmholtz weak `H¹` DtN maps are
   **STRICTLY DISTINCT**! -/
theorem concrete_westervelt_ultrasound_witness_3D {M : ℕ} (hM : 4 ≤ M) :
    let hL : (0 : ℝ) < 1 := by norm_num
    let k : ℝ := halfIntWavenumber 1 M
    let hk : IsHelmholtzSpectralGap 1 k := isHelmholtzSpectralGap_halfIntWavenumber hL M
    let hMa : (0 : ℝ) ≤ 1 := by norm_num
    let a : R3 → ℝ := slBump3D
    let b : R3 → ℝ := fun _ => 0
    let ha_cd : ContDiff ℝ 1 a := slBump3D_contDiff.of_le (by norm_num)
    let hb_cd : ContDiff ℝ 1 b := contDiff_const
    let ha_c : Continuous a := ha_cd.continuous
    let hb_c : Continuous b := hb_cd.continuous
    let ha_b : ∀ x ∈ closedBox3 1, |a x| ≤ 1 := fun x _ => by
      dsimp only [a]; unfold slBump3D
      have h0 : 0 ≤ slBump1D (x 0) := slBump1D.nonneg
      have h1 : 0 ≤ slBump1D (x 1) := slBump1D.nonneg
      have h2 : 0 ≤ slBump1D (x 2) := slBump1D.nonneg
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul (mul_le_mul slBump1D.le_one slBump1D.le_one h1 zero_le_one)
        slBump1D.le_one h2 (mul_nonneg zero_le_one zero_le_one)).trans_eq (by norm_num)
    let hb_b : ∀ x ∈ closedBox3 1, |b x| ≤ 1 := fun _ _ => by simp [b]
    ((2 * Real.pi / 1 ≤ k ∧ a 0 = 1 ∧ b 0 = 0) ∧
      (∀ (u : R3 → ℝ) (x : R3), |a x * u x| < 1 →
        (-(1 - a x * u x) * laplacianR u x - k ^ 2 * u x = 0 ↔
          -helmOpR k u x + westerveltNonlin k a u x = 0))) ∧
    (∃ c : ℝ, 0 < c ∧
      VanishesFace0 1 (fun x : R3 => c * (x 0 + 1 / 2) * cornerSqTrace 1 x) ∧
      ∃ (hg : ContDiff ℝ 2 (fun x : R3 => c * (x 0 + 1 / 2) * cornerSqTrace 1 x))
        (hsm : ‖weakHelmLiftCB hL hk (fun x : R3 => c * (x 0 + 1 / 2) * cornerSqTrace 1 x) hg‖ ≤
          westerveltRadius 1 1 k),
        weakWesterveltSolH1 hL hk hMa ha_c ha_b hg hsm -
          embH1 1 hL (fun x : R3 => c * (x 0 + 1 / 2) * cornerSqTrace 1 x)
            (hg.of_le (by norm_num)) ∈ H10Box3 1 hL ∧
        (∀ x : closedBox3 1,
          1 / 2 ≤ 1 - a x.1 * weakWesterveltSolC hL hk hMa ha_c ha_b hg hsm x) ∧
        ∀ (w : H1Box3 1) (v : C(closedBox3 1, ℝ)),
          ‖v‖ ≤ 2 * westerveltRadius 1 1 k →
          w - embH1 1 hL (fun x : R3 => c * (x 0 + 1 / 2) * cornerSqTrace 1 x)
            (hg.of_le (by norm_num)) ∈ H10Box3 1 hL →
          h1ValLp 1 w =
            (memLp_two_μBox3_of_continuous 1 (continuous_extBox3 hL v)).toLp (extBox3 hL v) →
          (∀ (hv_bd : ‖v‖ ≤ 2 * westerveltRadius 1 1 k) (φ : H10Box3 1 hL),
            ⟪h1GradLp 1 w, h1GradLp 1 φ.1⟫_ℝ - k ^ 2 * ⟪h1ValLp 1 w, h1ValLp 1 φ.1⟫_ℝ +
              ⟪(memLp_two_μBox3_of_continuous 1
                (continuous_westerveltNonlinExt hL hMa (westerveltRadius_pos hMa hk.1.le).le
                  (westerveltRadius_two_mul_Ma_le_half hMa hk.1.le) ha_c ha_b hv_bd)).toLp
                (westerveltNonlinExt hL k ha_c v), h1ValLp 1 φ.1⟫_ℝ = 0) →
          v = weakWesterveltSolC hL hk hMa ha_c ha_b hg hsm ∧
          w = weakWesterveltSolH1 hL hk hMa ha_c ha_b hg hsm) ∧
    (∃ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
       VanishesFace0 1 g ∧ VanishesFace0 1 h ∧
       ∃ (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius 1 1 k),
         weakWesterveltDtN hL hk hMa ha_c ha_b hg hsm
             (embH1 1 hL h (hh.of_le (by norm_num))) ≠
           weakWesterveltDtN hL hk hMa hb_c hb_b hg hsm
             (embH1 1 hL h (hh.of_le (by norm_num)))) := by
  intro hL k hk hMa a b ha_cd hb_cd ha_c hb_c ha_b hb_b
  have hb0 : slBump1D 0 = 1 := slBump1D.one_of_mem_closedBall (by simp [slBump1D])
  have ha0 : a 0 = 1 := by simp [a, slBump3D, hb0]
  have hb0_eq : b 0 = 0 := rfl
  have hk_ge2 : 2 * Real.pi / 1 ≤ k := by
    have hge := halfIntWavenumber_ge_sqrt hL M
    have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hsqrt : (2 : ℝ) ≤ Real.sqrt (M : ℝ) := by
      calc (2 : ℝ) = Real.sqrt 4 := by norm_num
        _ ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt hM4
    have h1 : 2 * Real.pi ≤ Real.pi * Real.sqrt (M : ℝ) := by nlinarith [Real.pi_pos]
    have h2 : Real.pi / 1 * Real.sqrt (M : ℝ) = Real.pi * Real.sqrt (M : ℝ) := by ring
    linarith
  have hk_pi : Real.pi / 1 ≤ k := by linarith [Real.pi_pos]
  refine ⟨⟨⟨hk_ge2, ha0, hb0_eq⟩, fun u x hlt =>
      westervelt_pde_iff_rational_helmholtz (by linarith [(abs_lt.mp hlt).2])⟩, ?_, ?_⟩
  · let g₀ : R3 → ℝ := fun x => (x 0 + 1 / 2) * cornerSqTrace 1 x
    have hg₀ : ContDiff ℝ 2 g₀ :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).add contDiff_const).mul
        ((contDiff_cornerSqTrace 1).of_le (by norm_num))
    set M_lift : ℝ := ‖weakHelmLiftCB hL hk g₀ hg₀‖
    set c : ℝ := westerveltRadius 1 1 k / (M_lift + 1)
    have hc_pos : 0 < c := div_pos (westerveltRadius_pos hMa hk.1.le) (by positivity)
    let g_face : R3 → ℝ := fun x => c * (x 0 + 1 / 2) * cornerSqTrace 1 x
    have hg_eq : g_face = fun x => c * g₀ x := funext fun x => by dsimp only [g_face, g₀]; ring
    have hg : ContDiff ℝ 2 g_face := by rw [hg_eq]; exact contDiff_const.mul hg₀
    have hg_face0 : VanishesFace0 1 g_face := fun x hx => by
      dsimp only [g_face]; rw [hx]; ring
    have hsm : ‖weakHelmLiftCB hL hk g_face hg‖ ≤ westerveltRadius 1 1 k := by
      have hlin : weakHelmLiftCB hL hk g_face hg = c • weakHelmLiftCB hL hk g₀ hg₀ := by
        ext ⟨x, hx⟩
        change weakHelmLiftC 1 k g_face x = c * weakHelmLiftC 1 k g₀ x
        unfold weakHelmLiftC
        have hhop : helmOpR k g_face = fun y => c * helmOpR k g₀ y := funext fun y => by
          rw [hg_eq]; unfold helmOpR laplacianR
          have hdd : ∀ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (fun w => c * g₀ w)) y =
              c * dirDerivR b3 j (dirDerivR b3 j g₀) y := fun j => by
            have h1 : dirDerivR b3 j (fun w => c * g₀ w) = fun w => c * dirDerivR b3 j g₀ w := by
              ext w; unfold dirDerivR
              have hfd := ((hg₀.differentiable (by norm_num) w).hasFDerivAt).const_mul c
              rw [hfd.fderiv]; simp only [smul_apply, smul_eq_mul]
            rw [h1]
            have hd1 : DifferentiableAt ℝ (dirDerivR b3 j g₀) y := by
              have hcd1 : ContDiff ℝ 1 (dirDerivR b3 j g₀) := by
                have heq : dirDerivR b3 j g₀ =
                    fun w => (ContinuousLinearMap.apply ℝ ℝ (b3 j)) (fderiv ℝ g₀ w) := rfl
                rw [heq]
                exact (ContinuousLinearMap.apply ℝ ℝ (b3 j)).contDiff.comp
                  (hg₀.fderiv_right (by norm_num))
              exact hcd1.differentiable (by norm_num) y
            have hfd := hd1.hasFDerivAt.const_mul c
            change (fderiv ℝ (fun w => c * dirDerivR b3 j g₀ w) y) (b3 j) =
              c * (fderiv ℝ (dirDerivR b3 j g₀) y) (b3 j)
            rw [hfd.fderiv]; simp only [smul_apply, smul_eq_mul]
          simp_rw [hdd, ← Finset.mul_sum]; ring
        rw [hhop, helmGreenC_smul, hg_eq]; ring
      rw [hlin, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
      dsimp only [c]
      calc westerveltRadius 1 1 k / (M_lift + 1) * M_lift
          ≤ westerveltRadius 1 1 k / (M_lift + 1) * (M_lift + 1) :=
            mul_le_mul_of_nonneg_left (by linarith)
              (div_pos (westerveltRadius_pos hMa hk.1.le) (by positivity)).le
        _ = westerveltRadius 1 1 k := div_mul_cancel₀ _ (by positivity)
    refine ⟨c, hc_pos, hg_face0, hg, hsm,
      weakWesterveltSolH1_sub_mem hL hk hMa ha_c ha_b hg hsm,
      weakWesterveltSolC_denom_ge_half hL hk hMa ha_c ha_b hg hsm,
      fun w v hv hw hval hpde =>
        weakWesterveltSolH1_unique_of_weak_pde hL hk hMa ha_c ha_b hg hsm hv hw hval (hpde hv)⟩
  · by_contra hno
    push Not at hno
    have huniq := partialData_westervelt_uniqueness_3D hL hk hk_pi hMa ha_cd hb_cd ha_b hb_b
      fun g h hg hh hgf hhf hsm => hno g h hg hh hgf hhf hsm
    have h0mem : (0 : R3) ∈ closedBox3 1 :=
      west_mem_closedBox3_of_coord fun j => by simp; norm_num
    have heq := huniq 0 h0mem
    rw [ha0, hb0_eq] at heq
    norm_num at heq

end MathlibExt.Analysis.Scattering.WesterveltHelmholtzIncreasingStability3D
