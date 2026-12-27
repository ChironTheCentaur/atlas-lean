/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D

/-!
# Periodic Metamaterial Bloch Tomography in 3D

Track J, rung J4. Born-level tomography of a defect inside a periodic (unit-cubic lattice `ℤ³`)
medium, with every statement pinned to an exact Lean theorem.

## Main results

1. **Bloch–Floquet and the Brillouin zone.** `IsBloch k u` means `u (x + n) = e^{i k·n} u x` for all
   `n ∈ ℤ³`. `isBloch_iff_exists_periodic`: Bloch waves are exactly `e^{i k·x} p(x)` with `p`
   cell-periodic. `isBloch_add_recVec`: the quasi-momentum only matters modulo the reciprocal
   lattice
   `2πℤ³`. `exists_recVec_of_isBloch`: a NONZERO Bloch function determines `k` modulo `2πℤ³`.
   `existsUnique_brillouinZone`, `existsUnique_isBloch_brillouinZone`: every nonzero Bloch function
   has exactly one quasi-momentum in the Brillouin zone `[-π, π)³`.
2. **Bragg orders.** For a trigonometric periodic contrast `q = ∑_{G ∈ S} c_G e^{2πi G·x}`, the Born
   source `q · e^{i k_in·x}` is the finite sum of harmonics with wavevectors `k_in + 2πG`
   (`perContrast_mul_pw`) and is Bloch with the incident quasi-momentum (`isBloch_bornSource`).
   Selection rule (`isBloch_pw_iff`): a plane wave `e^{i k·x}` is Bloch with quasi-momentum `k_in`
   iff `k − k_in ∈ 2πℤ³`. Finite `N³`-cell crystal (`braggData_grid`): on the frequency grid
   `ξ = (2π/N) m` its Born data is `N³ c_G` at the Bragg points `m = N G` and EXACTLY zero
   elsewhere.
3. **Rayleigh (grating) harmonics: propagating vs evanescent.** For a 2D-periodic layer, the order
   `G ∈ ℤ²` has transverse wavevector `κ_G = k_∥ + 2πG` and the outgoing harmonic
   `exp(i(κ_G·x_∥ + √(k² − |κ_G|²) z) − √(|κ_G|² − k²) z)`. Every order solves the literal 3D
   Helmholtz equation (`helmholtz_rayleighHarmonic`); it has modulus one if `|κ_G| ≤ k`
   (`norm_rayleighHarmonic_propagating`) and decays like `e^{-γ z}`, `γ > 0`, otherwise
   (`norm_rayleighHarmonic_evanescent`, `tendsto_rayleighHarmonic_evanescent`); all orders share the
   transverse quasi-momentum (`rayleighHarmonic_add_tlat`); only finitely many orders propagate
   (`finite_propagatingOrders`).
4. **Defect contrast inversion (Born level).** For the finite crystal plus an integrable defect
   `δq`:
   `bornData_crystal_offBragg` — off the Bragg grid the periodic background is exactly invisible and
   the data IS the defect's Fourier datum; `defectRecon_eq` / `norm_defectRecon_sub_le` — with a
   known
   background, closed-form recovery at every grid point with `δ`-stability;
   `crystalContrast_bragg_ambiguity` — with an UNKNOWN background, a box-restricted Bragg harmonic
   of
   the defect is exactly indistinguishable from a background change (honest non-uniqueness);
   `voxelDefect_unique_of_offBragg_data` — band-limited defects with off-Bragg modes are recovered
   uniquely, in closed form, from off-Bragg data even when the two backgrounds are unknown and
   different.
5. **One-defect witness** (`one_defect_witness`): a single unit-cell defect of strength `a ≠ 0` in
   an
   `N³` crystal (`N ≥ 2`) with any trigonometric background is detected at `ξ = (2π/N) e₀`, where
   the pristine crystal gives exactly `0`.

## Scope

Everything is Born (single-scattering) level, as the brief allows. Not proved: Bloch band structure
of the full periodic Helmholtz operator, multiple scattering in the crystal, recovery of a general
(non-band-limited) defect from its grid Fourier coefficients (only coefficient-level recovery).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D

open MeasureTheory Set Real Filter Topology _root_.InnerProductSpace Laplacian

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering (R3)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
  (ComplexVec3 cdot cdot_self evalR cgoPlaneWave laplacian_cgoPlaneWave)

/-! ### Section 1: plane waves, Bloch–Floquet, Brillouin zone -/

/-- Plane wave `e^{i ⟨k, x⟩}` on `ℝ³`. -/
def pw (k x : R3) : ℂ := Complex.exp (Complex.I * (inner ℝ k x : ℝ))

/-- Lattice translation `n ∈ ℤ³ ↦ n ∈ ℝ³` (unit cubic lattice). -/
def latVec (n : Fin 3 → ℤ) : R3 := WithLp.toLp 2 (fun j => (n j : ℝ))

/-- Reciprocal lattice vector `2π m`, `m ∈ ℤ³`. -/
def recVec (m : Fin 3 → ℤ) : R3 := WithLp.toLp 2 (fun j => 2 * π * m j)

/-- `p` is periodic under every lattice translation. -/
def IsPeriodicCell (p : R3 → ℂ) : Prop := ∀ x n, p (x + latVec n) = p x

/-- Bloch–Floquet condition with quasi-momentum `k`: `u (x + n) = e^{i k·n} u x`. -/
def IsBloch (k : R3) (u : R3 → ℂ) : Prop := ∀ x n, u (x + latVec n) = pw k (latVec n) * u x

theorem pw_add (k x y : R3) : pw k (x + y) = pw k x * pw k y := by
  simp only [pw, inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem pw_ne_zero (k x : R3) : pw k x ≠ 0 := Complex.exp_ne_zero _

theorem pw_mul_pw (a b x : R3) : pw a x * pw b x = pw (a + b) x := by
  simp only [pw, inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem pw_zero_left (x : R3) : pw 0 x = 1 := by simp [pw]

theorem pw_neg_mul_pw (k x : R3) : pw (-k) x * pw k x = 1 := by
  rw [pw_mul_pw, neg_add_cancel, pw_zero_left]

theorem inner_recVec_latVec (m n : Fin 3 → ℤ) :
    inner ℝ (recVec m) (latVec n) = ((∑ j, m j * n j : ℤ) : ℝ) * (2 * π) := by
  rw [PiLp.inner_apply]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [recVec, latVec, RCLike.inner_apply, conj_trivial]
  ring

theorem pw_recVec_latVec (m n : Fin 3 → ℤ) : pw (recVec m) (latVec n) = 1 := by
  rw [pw, inner_recVec_latVec, Complex.exp_eq_one_iff]
  exact ⟨∑ j, m j * n j, by push_cast; ring⟩

theorem pw_add_recVec_latVec (k : R3) (m n : Fin 3 → ℤ) :
    pw (k + recVec m) (latVec n) = pw k (latVec n) := by
  rw [← pw_mul_pw, pw_recVec_latVec, mul_one]

theorem isBloch_pw (k : R3) : IsBloch k (pw k) := fun x n => by
  rw [pw_add, mul_comm]

theorem isBloch_iff_isPeriodicCell (k : R3) (u : R3 → ℂ) :
    IsBloch k u ↔ IsPeriodicCell (fun x => pw (-k) x * u x) := by
  constructor
  · intro h x n
    simp only
    rw [h, pw_add]
    linear_combination (pw (-k) x * u x) * pw_neg_mul_pw k (latVec n)
  · intro h x n
    have h1 := h x n
    simp only at h1
    have h2 : u (x + latVec n) =
        pw k (x + latVec n) * (pw (-k) (x + latVec n) * u (x + latVec n)) := by
      rw [← mul_assoc, mul_comm (pw k _), pw_neg_mul_pw, one_mul]
    rw [h2, h1, pw_add]
    linear_combination (pw k (latVec n) * u x) * pw_neg_mul_pw k x

theorem isBloch_iff_exists_periodic (k : R3) (u : R3 → ℂ) :
    IsBloch k u ↔ ∃ p : R3 → ℂ, IsPeriodicCell p ∧ ∀ x, u x = pw k x * p x := by
  rw [isBloch_iff_isPeriodicCell]
  constructor
  · intro h
    refine ⟨_, h, fun x => ?_⟩
    rw [← mul_assoc, mul_comm (pw k x), pw_neg_mul_pw, one_mul]
  · rintro ⟨p, hp, hu⟩ x n
    simp only [hu, ← mul_assoc, pw_neg_mul_pw, one_mul]
    exact hp x n

theorem isBloch_add_recVec (k : R3) (m : Fin 3 → ℤ) (u : R3 → ℂ) :
    IsBloch (k + recVec m) u ↔ IsBloch k u := by
  simp only [IsBloch, pw_add_recVec_latVec]

theorem inner_latVec_single (k : R3) (j : Fin 3) : inner ℝ k (latVec (Pi.single j 1)) = k j := by
  simp [latVec, PiLp.inner_apply, Pi.single_apply]

theorem recVec_apply (m : Fin 3 → ℤ) (j : Fin 3) : recVec m j = 2 * π * m j := rfl

theorem exists_recVec_of_isBloch {k k' : R3} {u : R3 → ℂ} (hu : u ≠ 0) (h : IsBloch k u)
    (h' : IsBloch k' u) : ∃ m : Fin 3 → ℤ, k' = k + recVec m := by
  obtain ⟨x, hx⟩ : ∃ x, u x ≠ 0 := by
    by_contra hc; push Not at hc; exact hu (funext hc)
  have hj : ∀ j : Fin 3, ∃ m : ℤ, k' j = k j + 2 * π * m := by
    intro j
    have e := (h x (Pi.single j 1)).symm.trans (h' x (Pi.single j 1))
    have e2 := mul_right_cancel₀ hx e
    simp only [pw, inner_latVec_single] at e2
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp e2
    refine ⟨-m, ?_⟩
    have := congrArg Complex.im hm
    simp at this
    push_cast; linarith
  choose m hm using hj
  refine ⟨m, ?_⟩
  ext j
  simp [hm j, recVec_apply]

/-- The first Brillouin zone `[-π, π)³` of the unit cubic lattice. -/
def brillouinZone : Set R3 := {k | ∀ j, k j ∈ Ico (-π) π}

theorem existsUnique_brillouinZone (k : R3) : ∃! m : Fin 3 → ℤ, k - recVec m ∈ brillouinZone := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hj : ∀ j : Fin 3, ∃! m : ℤ, k j - m • (2 * π) ∈ Ico (-π) (-π + 2 * π) :=
    fun j => existsUnique_sub_zsmul_mem_Ico h2π (k j) (-π)
  have hI : -π + 2 * π = π := by ring
  choose m hm huniq using hj
  refine ⟨m, fun j => ?_, fun m' hm' => funext fun j => huniq j (m' j) ?_⟩
  · have := hm j
    rw [hI, zsmul_eq_mul] at this
    simpa [recVec_apply, mul_comm] using this
  · have := hm' j
    change k j - m' j • (2 * π) ∈ Ico (-π) (-π + 2 * π)
    rw [hI, zsmul_eq_mul]
    simpa [recVec_apply, mul_comm] using this

theorem recVec_add (m m' : Fin 3 → ℤ) : recVec (m + m') = recVec m + recVec m' := by
  ext j; simp [recVec_apply]; ring

theorem recVec_neg (m : Fin 3 → ℤ) : recVec (-m) = -recVec m := by
  ext j; simp [recVec_apply]

theorem existsUnique_isBloch_brillouinZone {k : R3} {u : R3 → ℂ} (hu : u ≠ 0) (h : IsBloch k u) :
    ∃! k₀, k₀ ∈ brillouinZone ∧ IsBloch k₀ u := by
  obtain ⟨m, hm, -⟩ := existsUnique_brillouinZone k
  refine ⟨k - recVec m, ⟨hm, ?_⟩, ?_⟩
  · rw [← isBloch_add_recVec _ m]; simpa using h
  · rintro k₁ ⟨hk₁, hb⟩
    obtain ⟨m₁, rfl⟩ := exists_recVec_of_isBloch hu h hb
    have huniq := (existsUnique_brillouinZone k).unique hm
      (y₂ := -m₁) (by simpa [recVec_neg, sub_neg_eq_add] using hk₁)
    subst huniq
    simp [recVec_neg, sub_eq_add_neg]

/-! ### Section 2: Bragg orders and the finite crystal -/

/-- The finite crystal `[0, N]³` made of `N³` unit cells. -/
def box (N : ℕ) : Set R3 := {x | ∀ j, x j ∈ Icc (0 : ℝ) N}

/-- Dual-grid frequency `(2π / N) m` of the `N³` crystal. -/
def gridVec (N : ℕ) (m : Fin 3 → ℤ) : R3 := WithLp.toLp 2 (fun j => 2 * π / N * m j)

theorem integral_Icc_cexp_grid {N : ℕ} (hN : 0 < N) (m : ℤ) :
    ∫ t in Icc (0 : ℝ) N, Complex.exp (Complex.I * ((2 * π / N * m * t : ℝ) : ℂ)) =
      if m = 0 then (N : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity)]
  split_ifs with hm
  · subst hm; simp
  · have hN' : (N : ℝ) ≠ 0 := by positivity
    set c : ℂ := Complex.I * ((2 * π / N * m : ℝ) : ℂ) with hc
    have hc0 : c ≠ 0 := by
      simp [hc, Real.pi_ne_zero, hN.ne', hm]
    have hfun : (fun t : ℝ => Complex.exp (Complex.I * ((2 * π / N * m * t : ℝ) : ℂ))) =
        fun t : ℝ => Complex.exp (c * t) := by
      funext t; rw [hc]; push_cast; ring_nf
    rw [hfun, integral_exp_mul_complex hc0]
    have h1 : Complex.exp (c * (N : ℝ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      refine ⟨m, ?_⟩
      have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      rw [hc]; push_cast; field_simp
    push_cast at h1 ⊢; simp [h1]

theorem pw_toLp (k : R3) (y : Fin 3 → ℝ) :
    pw k (WithLp.toLp 2 y) = ∏ j, Complex.exp (Complex.I * ((k j * y j : ℝ) : ℂ)) := by
  rw [pw, ← Complex.exp_sum]
  congr 1
  simp [PiLp.inner_apply, Finset.mul_sum, mul_comm]

theorem setIntegral_box (N : ℕ) (f : R3 → ℂ) :
    ∫ x in box N, f x = ∫ y in univ.pi (fun _ : Fin 3 => Icc (0 : ℝ) N), f (WithLp.toLp 2 y) := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding f (box N)]
  congr 2
  ext y; simp only [box, mem_preimage, mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies]

theorem integral_box_pw_grid {N : ℕ} (hN : 0 < N) (m : Fin 3 → ℤ) :
    ∫ x in box N, pw (gridVec N m) x = if m = 0 then (N : ℂ) ^ 3 else 0 := by
  rw [setIntegral_box, volume_pi, Measure.restrict_pi_pi]
  simp_rw [pw_toLp]
  rw [integral_fintype_prod_eq_prod
    (fun j (t : ℝ) => Complex.exp (Complex.I * ((gridVec N m j * t : ℝ) : ℂ)))]
  simp only [gridVec]
  simp_rw [integral_Icc_cexp_grid hN]
  split_ifs with hm
  · subst hm; simp
  · obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
      by_contra h; push Not at h; exact hm (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])


theorem continuous_pw (k : R3) : Continuous (pw k) := by
  unfold pw; fun_prop

theorem box_eq_image (N : ℕ) :
    box N = WithLp.toLp 2 '' univ.pi (fun _ : Fin 3 => Icc (0 : ℝ) N) := by
  ext x
  constructor
  · intro hx; exact ⟨WithLp.ofLp x, fun j _ => hx j, rfl⟩
  · rintro ⟨y, hy, rfl⟩ j; exact hy j (mem_univ j)

theorem isCompact_box (N : ℕ) : IsCompact (box N) := by
  rw [box_eq_image]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

theorem measurableSet_box (N : ℕ) : MeasurableSet (box N) :=
  (isCompact_box N).isClosed.measurableSet

theorem gridVec_sub (N : ℕ) (a b : Fin 3 → ℤ) : gridVec N (a - b) = gridVec N a - gridVec N b := by
  ext j; simp [gridVec]; ring

theorem gridVec_nsmul {N : ℕ} (hN : 0 < N) (G : Fin 3 → ℤ) : gridVec N (N • G) = recVec G := by
  have : (N : ℝ) ≠ 0 := by positivity
  ext j; simp [gridVec, recVec_apply]; field_simp

/-- Trigonometric periodic contrast `∑_{G ∈ S} c_G e^{2πi G·x}`. -/
def perContrast (S : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ) (x : R3) : ℂ :=
  ∑ G ∈ S, c G * pw (recVec G) x

theorem isPeriodicCell_perContrast (S : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ) :
    IsPeriodicCell (perContrast S c) := fun x n => by
  simp only [perContrast, pw_add, pw_recVec_latVec, mul_one]

theorem perContrast_mul_pw (S : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ) (kin x : R3) :
    perContrast S c x * pw kin x = ∑ G ∈ S, c G * pw (kin + recVec G) x := by
  rw [perContrast, Finset.sum_mul]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [mul_assoc, pw_mul_pw, add_comm]

theorem isBloch_bornSource (S : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ) (kin : R3) :
    IsBloch kin (fun x => perContrast S c x * pw kin x) := fun x n => by
  simp only [isPeriodicCell_perContrast S c x n, pw_add]
  ring

theorem isBloch_pw_iff (k kin : R3) : IsBloch kin (pw k) ↔ ∃ m : Fin 3 → ℤ, k = kin + recVec m := by
  constructor
  · intro h
    have hne : pw k ≠ 0 := fun h0 => pw_ne_zero k 0 (congrFun h0 0)
    obtain ⟨m, hm⟩ := exists_recVec_of_isBloch hne (isBloch_pw k) h
    exact ⟨-m, by rw [recVec_neg, hm]; abel⟩
  · rintro ⟨m, rfl⟩
    exact (isBloch_add_recVec kin m _).mp (isBloch_pw _)

theorem integrableOn_box_pw_mul (N : ℕ) {f : R3 → ℂ} (hf : Continuous f) :
    IntegrableOn f (box N) := hf.continuousOn.integrableOn_compact (isCompact_box N)

theorem braggData_grid {N : ℕ} (hN : 0 < N) (S : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ)
    (m : Fin 3 → ℤ) :
    ∫ x in box N, perContrast S c x * pw (-gridVec N m) x =
      (N : ℂ) ^ 3 * ∑ G ∈ S, if m = N • G then c G else 0 := by
  simp_rw [perContrast_mul_pw]
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun G _ => ?_
    rw [integral_const_mul, ← gridVec_nsmul hN G, ← sub_eq_neg_add, ← gridVec_sub,
      integral_box_pw_grid hN]
    by_cases h : m = N • G
    · simp [h, mul_comm]
    · have h' : N • G - m ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      simp only [h, h', ite_false, mul_zero]
  · intro G _
    exact (integrableOn_box_pw_mul N (continuous_pw _)).const_mul _

/-! ### Section 3: Rayleigh grating harmonics, propagating vs evanescent -/

/-- Transverse wavevector `κ_G = k_∥ + 2π G` of the order `G ∈ ℤ²` (coordinates `0, 1`). -/
def kap (kin : R3) (G : Fin 2 → ℤ) (j : Fin 2) : ℝ := kin (Fin.castSucc j) + 2 * π * G j

/-- `|κ_G|²`. -/
def kapSq (kin : R3) (G : Fin 2 → ℤ) : ℝ := kap kin G 0 ^ 2 + kap kin G 1 ^ 2

/-- Complex wavevector of the order-`G` Rayleigh harmonic: real part
`(κ₀, κ₁, √(k² − |κ|²))`, imaginary part `(0, 0, √(|κ|² − k²))` (one of the two roots is `0`). -/
def rayleighVec (k : ℝ) (kin : R3) (G : Fin 2 → ℤ) : ComplexVec3 :=
  ⟨WithLp.toLp 2 ![kap kin G 0, kap kin G 1, √(k ^ 2 - kapSq kin G)],
    WithLp.toLp 2 ![0, 0, √(kapSq kin G - k ^ 2)]⟩

/-- The order-`G` outgoing Rayleigh harmonic `exp(i ζ_G · x)`. -/
def rayleighHarmonic (k : ℝ) (kin : R3) (G : Fin 2 → ℤ) (x : R3) : ℂ :=
  cgoPlaneWave (rayleighVec k kin G) x

theorem sqrt_mul_sqrt_sub_eq_zero (a b : ℝ) : √(a - b) * √(b - a) = 0 := by
  rcases le_total a b with h | h
  · rw [Real.sqrt_eq_zero'.mpr (by linarith), zero_mul]
  · rw [Real.sqrt_eq_zero'.mpr (by linarith : b - a ≤ 0), mul_zero]

theorem sq_sqrt_sub_sub_sq_sqrt (a b : ℝ) : √(a - b) ^ 2 - √(b - a) ^ 2 = a - b := by
  rcases le_total a b with h | h
  · rw [Real.sqrt_eq_zero'.mpr (by linarith), Real.sq_sqrt (by linarith)]; ring
  · rw [Real.sqrt_eq_zero'.mpr (by linarith : b - a ≤ 0), Real.sq_sqrt (by linarith)]; ring

theorem cdot_rayleighVec (k : ℝ) (kin : R3) (G : Fin 2 → ℤ) :
    cdot (rayleighVec k kin G) (rayleighVec k kin G) = (k : ℂ) ^ 2 := by
  rw [cdot_self]
  simp only [rayleighVec, EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three,
    Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, RCLike.inner_apply, conj_trivial]
  have h1 := sq_sqrt_sub_sub_sq_sqrt (k ^ 2) (kapSq kin G)
  have h2 := sqrt_mul_sqrt_sub_eq_zero (k ^ 2) (kapSq kin G)
  have hk : kapSq kin G = kap kin G 0 ^ 2 + kap kin G 1 ^ 2 := rfl
  have hre : kap kin G 0 ^ 2 + kap kin G 1 ^ 2 + √(k ^ 2 - kapSq kin G) ^ 2 -
      (0 ^ 2 + 0 ^ 2 + √(kapSq kin G - k ^ 2) ^ 2) = k ^ 2 := by
    linarith
  have him : 2 * (0 * kap kin G 0 + 0 * kap kin G 1 +
      √(kapSq kin G - k ^ 2) * √(k ^ 2 - kapSq kin G)) = 0 := by
    rw [mul_comm (√_) (√_), h2]; ring
  rw [hre, him]
  push_cast
  ring

/-- **Every Rayleigh order solves the literal 3D Helmholtz equation** `Δu + k²u = 0`. -/
theorem helmholtz_rayleighHarmonic (k : ℝ) (kin : R3) (G : Fin 2 → ℤ) (x : R3) :
    Δ (rayleighHarmonic k kin G) x + (k : ℂ) ^ 2 * rayleighHarmonic k kin G x = 0 := by
  have := laplacian_cgoPlaneWave (rayleighVec k kin G) x
  rwa [cdot_rayleighVec] at this

theorem norm_cgoPlaneWave (ζ : ComplexVec3) (x : R3) :
    ‖cgoPlaneWave ζ x‖ = Real.exp (-inner ℝ ζ.im x) := by
  simp [cgoPlaneWave, evalR, Complex.norm_exp, mul_add, ← mul_assoc]

theorem inner_rayleighVec_im (k : ℝ) (kin : R3) (G : Fin 2 → ℤ) (x : R3) :
    inner ℝ (rayleighVec k kin G).im x = √(kapSq kin G - k ^ 2) * x 2 := by
  simp [rayleighVec, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem norm_rayleighHarmonic (k : ℝ) (kin : R3) (G : Fin 2 → ℤ) (x : R3) :
    ‖rayleighHarmonic k kin G x‖ = Real.exp (-(√(kapSq kin G - k ^ 2) * x 2)) := by
  rw [rayleighHarmonic, norm_cgoPlaneWave, inner_rayleighVec_im]

/-- **Propagating orders** (`|κ_G| ≤ k`) have unit modulus everywhere. -/
theorem norm_rayleighHarmonic_propagating {k : ℝ} {kin : R3} {G : Fin 2 → ℤ}
    (h : kapSq kin G ≤ k ^ 2) (x : R3) : ‖rayleighHarmonic k kin G x‖ = 1 := by
  rw [norm_rayleighHarmonic, Real.sqrt_eq_zero'.mpr (by linarith)]; simp

/-- **Evanescent orders** (`|κ_G| > k`) decay like `e^{-γ z}` with `γ = √(|κ_G|² − k²) > 0`. -/
theorem norm_rayleighHarmonic_evanescent {k : ℝ} {kin : R3} {G : Fin 2 → ℤ}
    (h : k ^ 2 < kapSq kin G) (x : R3) :
    0 < √(kapSq kin G - k ^ 2) ∧
      ‖rayleighHarmonic k kin G x‖ = Real.exp (-(√(kapSq kin G - k ^ 2) * x 2)) :=
  ⟨Real.sqrt_pos.mpr (by linarith), norm_rayleighHarmonic k kin G x⟩

theorem tendsto_rayleighHarmonic_evanescent {k : ℝ} {kin : R3} {G : Fin 2 → ℤ}
    (h : k ^ 2 < kapSq kin G) (a b : ℝ) :
    Tendsto (fun z : ℝ => ‖rayleighHarmonic k kin G (WithLp.toLp 2 ![a, b, z])‖) atTop (𝓝 0) := by
  have hγ : 0 < √(kapSq kin G - k ^ 2) := Real.sqrt_pos.mpr (by linarith)
  simp_rw [norm_rayleighHarmonic]
  refine Real.tendsto_exp_atBot.comp ?_
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hγ)

/-- Transverse lattice translation `(n₀, n₁, 0)`. -/
def tlat (n : Fin 2 → ℤ) : R3 := WithLp.toLp 2 ![(n 0 : ℝ), n 1, 0]

/-- **All Rayleigh orders share the incident transverse quasi-momentum** (transverse Bragg law). -/
theorem rayleighHarmonic_add_tlat (k : ℝ) (kin : R3) (G n : Fin 2 → ℤ) (x : R3) :
    rayleighHarmonic k kin G (x + tlat n) =
      Complex.exp (Complex.I * ((kin 0 * n 0 + kin 1 * n 1 : ℝ) : ℂ)) *
        rayleighHarmonic k kin G x := by
  have hsplit : evalR (rayleighVec k kin G) (x + tlat n) =
      evalR (rayleighVec k kin G) x + ((kap kin G 0 * n 0 + kap kin G 1 * n 1 : ℝ) : ℂ) := by
    simp [evalR, inner_add_right, rayleighVec, tlat, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  rw [rayleighHarmonic, rayleighHarmonic, cgoPlaneWave, cgoPlaneWave, hsplit, mul_add,
    Complex.exp_add, mul_comm]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨G 0 * n 0 + G 1 * n 1, ?_⟩
  simp only [kap, Fin.castSucc_zero, Fin.castSucc_one]
  push_cast
  ring_nf

/-- **Only finitely many Rayleigh orders propagate.** -/
theorem finite_propagatingOrders (k : ℝ) (kin : R3) :
    {G : Fin 2 → ℤ | kapSq kin G ≤ k ^ 2}.Finite := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  let lo : Fin 2 → ℤ := fun j => ⌊(-|k| - kin (Fin.castSucc j)) / (2 * π)⌋
  let hi : Fin 2 → ℤ := fun j => ⌈(|k| - kin (Fin.castSucc j)) / (2 * π)⌉
  refine (Set.finite_Icc lo hi).subset fun G hG => ?_
  have hb : ∀ j : Fin 2, |kap kin G j| ≤ |k| := by
    intro j
    have hs : kap kin G j ^ 2 ≤ k ^ 2 := by
      simp only [kapSq, mem_ofPred_eq] at hG
      revert j
      rw [Fin.forall_fin_two]
      exact ⟨by nlinarith [sq_nonneg (kap kin G 1)], by nlinarith [sq_nonneg (kap kin G 0)]⟩
    exact sq_le_sq.mp hs
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have := (abs_le.mp (hb j)).1
    simp only [kap] at this
    have h1 : (-|k| - kin (Fin.castSucc j)) / (2 * π) ≤ G j := by
      rw [div_le_iff₀ h2π]; linarith
    exact Int.floor_le_iff.mpr (by linarith)
  · have := (abs_le.mp (hb j)).2
    simp only [kap] at this
    have h1 : (G j : ℝ) ≤ (|k| - kin (Fin.castSucc j)) / (2 * π) := by
      rw [le_div_iff₀ h2π]; linarith
    exact_mod_cast h1.trans (Int.le_ceil _)

/-! ### Section 4: defect contrast inversion (Born level) -/

/-- Born far-field datum at momentum transfer `ξ = k_out − k_in`: `∫ q(x) e^{-i ξ·x} dx`. -/
def bornData (q : R3 → ℂ) (ξ : R3) : ℂ := ∫ x, q x * pw (-ξ) x

/-- Finite defective crystal: periodic background on `[0, N]³` plus a defect `δq`. -/
def crystalContrast (N : ℕ) (S : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ) (δq : R3 → ℂ)
    (x : R3) : ℂ :=
  (box N).indicator (perContrast S c) x + δq x

theorem norm_pw (k x : R3) : ‖pw k x‖ = 1 := by
  rw [pw, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem integrable_mul_pw {q : R3 → ℂ} (hq : Integrable q) (ξ : R3) :
    Integrable (fun x => q x * pw (-ξ) x) := by
  exact hq.mul_bdd (continuous_pw _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (norm_pw _ x).le)

theorem bornData_crystal_grid {N : ℕ} (hN : 0 < N) (S : Finset (Fin 3 → ℤ))
    (c : (Fin 3 → ℤ) → ℂ) {δq : R3 → ℂ} (hδ : Integrable δq) (m : Fin 3 → ℤ) :
    bornData (crystalContrast N S c δq) (gridVec N m) =
      (N : ℂ) ^ 3 * (∑ G ∈ S, if m = N • G then c G else 0) + bornData δq (gridVec N m) := by
  have hind :
      Integrable (fun x => (box N).indicator (perContrast S c) x * pw (-gridVec N m) x) := by
    have : (fun x => (box N).indicator (perContrast S c) x * pw (-gridVec N m) x) =
        (box N).indicator (fun x => perContrast S c x * pw (-gridVec N m) x) := by
      funext x; by_cases hx : x ∈ box N <;> simp [hx]
    rw [this, integrable_indicator_iff (measurableSet_box N)]
    refine integrableOn_box_pw_mul N ?_
    unfold perContrast pw
    fun_prop
  simp only [bornData, crystalContrast, add_mul]
  rw [integral_add hind (integrable_mul_pw hδ _), ← braggData_grid hN S c m]
  congr 1
  rw [← integral_indicator (measurableSet_box N)]
  congr 1; funext x; by_cases hx : x ∈ box N <;> simp [hx]

/-- Off the Bragg grid the periodic background is exactly invisible. -/
theorem bornData_crystal_offBragg {N : ℕ} (hN : 0 < N) (S : Finset (Fin 3 → ℤ))
    (c : (Fin 3 → ℤ) → ℂ) {δq : R3 → ℂ} (hδ : Integrable δq) {m : Fin 3 → ℤ}
    (hm : ∀ G : Fin 3 → ℤ, m ≠ N • G) :
    bornData (crystalContrast N S c δq) (gridVec N m) = bornData δq (gridVec N m) := by
  rw [bornData_crystal_grid hN S c hδ m,
    Finset.sum_eq_zero fun G _ => by simp only [hm G, ite_false], mul_zero, zero_add]

/-- Known-background closed-form defect inversion on the whole grid. -/
def defectRecon (N : ℕ) (S : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ)
    (D : (Fin 3 → ℤ) → ℂ) (m : Fin 3 → ℤ) : ℂ :=
  D m - (N : ℂ) ^ 3 * ∑ G ∈ S, if m = N • G then c G else 0

theorem defectRecon_eq {N : ℕ} (hN : 0 < N) (S : Finset (Fin 3 → ℤ))
    (c : (Fin 3 → ℤ) → ℂ) {δq : R3 → ℂ} (hδ : Integrable δq) (m : Fin 3 → ℤ) :
    defectRecon N S c (fun m => bornData (crystalContrast N S c δq) (gridVec N m)) m =
      bornData δq (gridVec N m) := by
  simp only [defectRecon, bornData_crystal_grid hN S c hδ m]
  ring

theorem norm_defectRecon_sub_le {N : ℕ} (S : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ)
    {D D' : (Fin 3 → ℤ) → ℂ} {ε : ℝ} (m : Fin 3 → ℤ) (h : ‖D' m - D m‖ ≤ ε) :
    ‖defectRecon N S c D' m - defectRecon N S c D m‖ ≤ ε := by
  simpa [defectRecon] using h

/-- Unknown background: a box-restricted Bragg harmonic in the defect is indistinguishable
from a change of the background coefficient. -/
theorem crystalContrast_bragg_ambiguity (N : ℕ) {S : Finset (Fin 3 → ℤ)}
    (c : (Fin 3 → ℤ) → ℂ) (δq : R3 → ℂ) {G : Fin 3 → ℤ} (hG : G ∈ S) (a : ℂ) :
    crystalContrast N S (Function.update c G (c G + a)) δq =
      crystalContrast N S c
        (fun x => δq x + (box N).indicator (fun x => a * pw (recVec G) x) x) := by
  funext x
  simp only [crystalContrast]
  have hp : perContrast S (Function.update c G (c G + a)) x =
      perContrast S c x + a * pw (recVec G) x := by
    simp only [perContrast]
    rw [← Finset.add_sum_erase S _ hG, ← Finset.add_sum_erase S _ hG]
    have : ∑ G' ∈ S.erase G, Function.update c G (c G + a) G' * pw (recVec G') x =
        ∑ G' ∈ S.erase G, c G' * pw (recVec G') x :=
      Finset.sum_congr rfl fun G' hG' => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hG')]
    rw [this, Function.update_self]; ring
  by_cases hx : x ∈ box N
  · simp only [indicator_of_mem hx, hp]; ring
  · simp only [indicator_of_notMem hx]; ring

theorem bornData_bragg_ambiguity (N : ℕ) {S : Finset (Fin 3 → ℤ)}
    (c : (Fin 3 → ℤ) → ℂ) (δq : R3 → ℂ) {G : Fin 3 → ℤ} (hG : G ∈ S) (a : ℂ) (ξ : R3) :
    bornData (crystalContrast N S (Function.update c G (c G + a)) δq) ξ =
      bornData (crystalContrast N S c
        (fun x => δq x + (box N).indicator (fun x => a * pw (recVec G) x) x)) ξ := by
  rw [crystalContrast_bragg_ambiguity N c δq hG a]

theorem zero_mem_box (N : ℕ) : (0 : R3) ∈ box N := fun j => by simp

theorem braggDefect_ne_zero (N : ℕ) (G : Fin 3 → ℤ) {a : ℂ} (ha : a ≠ 0) :
    (box N).indicator (fun x => a * pw (recVec G) x) ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [indicator_of_mem (zero_mem_box N), pw, ha] at this

/-! ### Section 5: band-limited defects and the one-defect witness -/

/-- Band-limited defect `1_{[0,N]³} ∑_{m ∈ T} d_m e^{i (2π/N) m·x}`. -/
def voxelDefect (N : ℕ) (T : Finset (Fin 3 → ℤ)) (d : (Fin 3 → ℤ) → ℂ) (x : R3) : ℂ :=
  (box N).indicator (fun x => ∑ m ∈ T, d m * pw (gridVec N m) x) x

theorem continuous_gridSum (N : ℕ) (T : Finset (Fin 3 → ℤ)) (d : (Fin 3 → ℤ) → ℂ) :
    Continuous (fun x => ∑ m ∈ T, d m * pw (gridVec N m) x) := by
  unfold pw; fun_prop

theorem integrable_voxelDefect (N : ℕ) (T : Finset (Fin 3 → ℤ)) (d : (Fin 3 → ℤ) → ℂ) :
    Integrable (voxelDefect N T d) := by
  unfold voxelDefect
  rw [integrable_indicator_iff (measurableSet_box N)]
  exact integrableOn_box_pw_mul N (continuous_gridSum N T d)

theorem bornData_voxelDefect {N : ℕ} (hN : 0 < N) (T : Finset (Fin 3 → ℤ))
    (d : (Fin 3 → ℤ) → ℂ) (m : Fin 3 → ℤ) :
    bornData (voxelDefect N T d) (gridVec N m) = (N : ℂ) ^ 3 * (if m ∈ T then d m else 0) := by
  have h1 : bornData (voxelDefect N T d) (gridVec N m) =
      ∫ x in box N, (∑ m' ∈ T, d m' * pw (gridVec N m') x) * pw (-gridVec N m) x := by
    rw [bornData, ← integral_indicator (measurableSet_box N)]
    congr 1; funext x; by_cases hx : x ∈ box N <;> simp [voxelDefect, hx]
  rw [h1]
  simp_rw [Finset.sum_mul, mul_assoc, pw_mul_pw]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    have : ∀ m' ∈ T, d m' * ∫ x in box N, pw (gridVec N m' + -gridVec N m) x =
        (N : ℂ) ^ 3 * (if m = m' then d m' else 0) := by
      intro m' _
      rw [← sub_eq_add_neg, ← gridVec_sub, integral_box_pw_grid hN]
      by_cases h : m = m'
      · simp [h, mul_comm]
      · have h' : m' - m ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
        simp only [h, h', ite_false, mul_zero]
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, Finset.sum_ite_eq]
  · intro m' _
    exact (integrableOn_box_pw_mul N (continuous_pw _)).const_mul _

/-- **Background-blind defect inversion.** Two band-limited defects whose modes avoid the Bragg
grid, sitting in possibly *different unknown* periodic backgrounds, that produce the same Born data
at every off-Bragg grid frequency are equal. The coefficients are read off in closed form:
`d m = N⁻³ · data(m)`. -/
theorem voxelDefect_unique_of_offBragg_data {N : ℕ} (hN : 0 < N)
    {S S' : Finset (Fin 3 → ℤ)} (c c' : (Fin 3 → ℤ) → ℂ)
    {T T' : Finset (Fin 3 → ℤ)} (d d' : (Fin 3 → ℤ) → ℂ)
    (hT : ∀ m ∈ T, ∀ G : Fin 3 → ℤ, m ≠ N • G) (hT' : ∀ m ∈ T', ∀ G : Fin 3 → ℤ, m ≠ N • G)
    (hdata : ∀ m : Fin 3 → ℤ, (∀ G : Fin 3 → ℤ, m ≠ N • G) →
      bornData (crystalContrast N S c (voxelDefect N T d)) (gridVec N m) =
        bornData (crystalContrast N S' c' (voxelDefect N T' d')) (gridVec N m)) :
    voxelDefect N T d = voxelDefect N T' d' := by
  have hN3 : (N : ℂ) ^ 3 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hN.ne')
  have hcoef : ∀ m ∈ T ∪ T', (if m ∈ T then d m else 0) = (if m ∈ T' then d' m else 0) := by
    intro m hm
    have hob : ∀ G : Fin 3 → ℤ, m ≠ N • G := by
      rcases Finset.mem_union.mp hm with h | h
      · exact hT m h
      · exact hT' m h
    have := hdata m hob
    rw [bornData_crystal_offBragg hN S c (integrable_voxelDefect N T d) hob,
      bornData_crystal_offBragg hN S' c' (integrable_voxelDefect N T' d') hob,
      bornData_voxelDefect hN, bornData_voxelDefect hN] at this
    exact mul_left_cancel₀ hN3 this
  have hsum : ∀ (U : Finset (Fin 3 → ℤ)) (e : (Fin 3 → ℤ) → ℂ), U ⊆ T ∪ T' → ∀ x,
      ∑ m ∈ U, e m * pw (gridVec N m) x =
        ∑ m ∈ T ∪ T', (if m ∈ U then e m else 0) * pw (gridVec N m) x := by
    intro U e hU x
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hU]
  funext x
  simp only [voxelDefect]
  congr 1
  funext y
  rw [hsum T d Finset.subset_union_left y, hsum T' d' Finset.subset_union_right y]
  exact Finset.sum_congr rfl fun m hm => by rw [hcoef m hm]

/-- The unit cell `n₀ + [0, 1]³`. -/
def cellSet (n₀ : Fin 3 → ℤ) : Set R3 := {x | ∀ j, x j ∈ Icc (n₀ j : ℝ) (n₀ j + 1)}

/-- A single-cell defect of strength `a` in the cell `n₀ + [0, 1]³`. -/
def cellDefect (a : ℂ) (n₀ : Fin 3 → ℤ) : R3 → ℂ := (cellSet n₀).indicator fun _ => a

theorem cellSet_eq_image (n₀ : Fin 3 → ℤ) :
    cellSet n₀ = WithLp.toLp 2 '' univ.pi (fun j => Icc (n₀ j : ℝ) (n₀ j + 1)) := by
  ext x
  constructor
  · intro hx; exact ⟨WithLp.ofLp x, fun j _ => hx j, rfl⟩
  · rintro ⟨y, hy, rfl⟩ j; exact hy j (mem_univ j)

theorem isCompact_cellSet (n₀ : Fin 3 → ℤ) : IsCompact (cellSet n₀) := by
  rw [cellSet_eq_image]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

theorem integrable_cellDefect (a : ℂ) (n₀ : Fin 3 → ℤ) : Integrable (cellDefect a n₀) := by
  unfold cellDefect
  rw [integrable_indicator_iff (isCompact_cellSet n₀).isClosed.measurableSet]
  exact continuous_const.continuousOn.integrableOn_compact (isCompact_cellSet n₀)

theorem bornData_cellDefect (a : ℂ) (n₀ : Fin 3 → ℤ) (ξ : R3) :
    bornData (cellDefect a n₀) ξ =
      a * ∏ j, ∫ t in Icc (n₀ j : ℝ) (n₀ j + 1),
        Complex.exp (Complex.I * ((-ξ j * t : ℝ) : ℂ)) := by
  have h1 : bornData (cellDefect a n₀) ξ = ∫ x in cellSet n₀, a * pw (-ξ) x := by
    rw [bornData, ← integral_indicator (isCompact_cellSet n₀).isClosed.measurableSet]
    congr 1; funext x; by_cases hx : x ∈ cellSet n₀ <;> simp [cellDefect, hx]
  rw [h1, integral_const_mul]
  congr 1
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding _ (cellSet n₀)]
  have hpre : WithLp.toLp 2 ⁻¹' cellSet n₀ = univ.pi (fun j => Icc (n₀ j : ℝ) (n₀ j + 1)) := by
    ext y; simp only [cellSet, mem_preimage, mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies]
  rw [hpre, volume_pi, Measure.restrict_pi_pi]
  simp_rw [pw_toLp]
  rw [integral_fintype_prod_eq_prod
    (fun j (t : ℝ) => Complex.exp (Complex.I * (((-ξ) j * t : ℝ) : ℂ)))]
  simp

theorem integral_cell_cexp_ne_zero {N : ℕ} (hN : 2 ≤ N) (n : ℤ) :
    ∫ t in Icc (n : ℝ) (n + 1), Complex.exp (Complex.I * ((-(2 * π / N * 1) * t : ℝ) : ℂ)) ≠ 0 := by
  have hNpos : (0 : ℝ) < N := by positivity
  set c : ℂ := -(Complex.I * ((2 * π / N : ℝ) : ℂ)) with hc
  have hc0 : c ≠ 0 := by
    have : N ≠ 0 := by omega
    simp [hc, Real.pi_ne_zero, this]
  have hfun : (fun t : ℝ => Complex.exp (Complex.I * ((-(2 * π / N * 1) * t : ℝ) : ℂ))) =
      fun t : ℝ => Complex.exp (c * t) := by
    funext t; rw [hc]; push_cast; ring_nf
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), hfun,
    integral_exp_mul_complex hc0]
  refine div_ne_zero ?_ hc0
  rw [sub_ne_zero]
  intro h
  have h2 : Complex.exp c = 1 := by
    have : Complex.exp (c * ((n + 1 : ℝ) : ℂ)) = Complex.exp c * Complex.exp (c * (n : ℝ)) := by
      rw [← Complex.exp_add]; push_cast; ring_nf
    rw [this] at h
    exact (mul_eq_right₀ (Complex.exp_ne_zero _)).mp h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h2
  have him := congrArg Complex.im hk
  simp only [hc, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_natCast, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.div_natCast_im,
    Complex.re_ofNat, Complex.ofReal_im, mul_zero, Complex.im_ofNat, Complex.ofReal_re, zero_mul,
    add_zero, zero_div, Complex.I_im, Complex.div_natCast_re, Complex.mul_re, sub_zero, one_mul,
    zero_add, Complex.intCast_re, mul_one, Complex.intCast_im, sub_self] at him
  have hk' : (k : ℝ) * N = -1 := by
    field_simp at him
    nlinarith [Real.pi_pos]
  have hkz : k * (N : ℤ) = -1 := by exact_mod_cast hk'
  have : (N : ℤ) ∣ 1 := ⟨-k, by linarith⟩
  have := Int.eq_one_of_dvd_one (by positivity) this
  omega

theorem single_ne_nsmul {N : ℕ} (hN : 2 ≤ N) (G : Fin 3 → ℤ) :
    (Pi.single 0 1 : Fin 3 → ℤ) ≠ N • G := by
  intro h
  have h0 := congrFun h 0
  simp only [Pi.single_eq_same, Pi.smul_apply, nsmul_eq_mul] at h0
  have : (N : ℤ) ∣ 1 := ⟨G 0, h0⟩
  have := Int.eq_one_of_dvd_one (by positivity) this
  omega

theorem bornData_cellDefect_single_ne_zero {N : ℕ} (hN : 2 ≤ N) {a : ℂ} (ha : a ≠ 0)
    (n₀ : Fin 3 → ℤ) : bornData (cellDefect a n₀) (gridVec N (Pi.single 0 1)) ≠ 0 := by
  rw [bornData_cellDefect]
  refine mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
  by_cases hj : j = 0
  · subst hj
    have := integral_cell_cexp_ne_zero hN (n₀ 0)
    simpa [gridVec] using this
  · have hg : gridVec N (Pi.single 0 1) j = 0 := by
      simp [gridVec, Pi.single_apply, hj]
    rw [show (gridVec N (Pi.single 0 1)).ofLp j = 0 from hg]
    simp

/-- **One-defect witness.** In an `N × N × N` crystal (`N ≥ 2`) with ANY trigonometric periodic
background, a single unit-cell defect of strength `a ≠ 0` is detected at the off-Bragg frequency
`ξ = (2π/N) e₀`: the pristine crystal gives exactly zero there, while the defective crystal gives
exactly the defect's own (nonzero) Born datum. -/
theorem one_defect_witness {N : ℕ} (hN : 2 ≤ N) (S : Finset (Fin 3 → ℤ))
    (c : (Fin 3 → ℤ) → ℂ) {a : ℂ} (ha : a ≠ 0) (n₀ : Fin 3 → ℤ) :
    (∀ G : Fin 3 → ℤ, (Pi.single 0 1 : Fin 3 → ℤ) ≠ N • G) ∧
      bornData (crystalContrast N S c fun _ => 0) (gridVec N (Pi.single 0 1)) = 0 ∧
      bornData (crystalContrast N S c (cellDefect a n₀)) (gridVec N (Pi.single 0 1)) =
        bornData (cellDefect a n₀) (gridVec N (Pi.single 0 1)) ∧
      bornData (cellDefect a n₀) (gridVec N (Pi.single 0 1)) ≠ 0 := by
  have hN0 : 0 < N := by omega
  refine ⟨single_ne_nsmul hN, ?_, ?_, bornData_cellDefect_single_ne_zero hN ha n₀⟩
  · rw [bornData_crystal_offBragg (δq := fun _ => (0 : ℂ)) hN0 S c
      (by exact integrable_zero R3 ℂ volume) (single_ne_nsmul hN)]
    simp [bornData]
  · exact bornData_crystal_offBragg hN0 S c (integrable_cellDefect a n₀) (single_ne_nsmul hN)

end MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D
