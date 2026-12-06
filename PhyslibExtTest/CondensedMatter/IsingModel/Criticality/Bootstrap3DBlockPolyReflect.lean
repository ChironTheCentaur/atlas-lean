/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBlockPolyReflect

/-!
# Tests for `Bootstrap3DBlockPolyReflect` (`P46-C2b-4`)

Verifies:
1. Sound `SInterval` enclosure of `√2` at scale `S = 10¹²`.
2. Direct zero-witness `evenQuadL_nonneg_on_rect_cone` via `by decide` on the real `Λ = 3` 3D Ising
   mixed-correlator functional `mixedCert1Alpha` across the 2D rectangle
   `[5181/10000, 5182/10000] × [999/1000, 1001/1000]` and infinite physical cone `0 ≤ C ≤ 2 p²`,
   `p ≥ 5`.
3. Full `O(L²)` depth-1 witness-checked pipeline (`checkRadLogW`, `checkRadDerivW`,
   `checkRadTaylorW`, `checkCasimirTableW`, `checkStripW`, `checkRpTableW`,
   `evenQuadL_nonneg_on_rect_cone_witness`, and `oddPsiL_nonneg_on_rect_cone_witness`) on the same
   real `Λ = 3` 2D rectangle and physical cone — verifying BOTH `ℤ₂`-even `2 × 2` PSD and BOTH
   `ℤ₂`-odd `s = ±1` signs in milliseconds via kernel `by decide`.
4. Standard axiom hygiene (`[propext, Classical.choice, Quot.sound]`) for every public theorem.
-/

open StatMech.Ising.Criticality.Bootstrap3D

namespace Bootstrap3DBlockPolyReflectTest

/-- Scale `S = 10¹²` for outward-rounded `SInterval` certification. -/
def testScale : ℕ := 1000000000000

/-- Tight outward-rounded enclosure of `√2` at scale `10¹²`. -/
def sqrt2I12 : SInterval := ⟨1414213562373, 1414213562374⟩

theorem sqrt2I12_mem : sqrt2I12.Mem testScale (Real.sqrt 2) :=
  SInterval.mem_sqrt2 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Integer numerator representation of the `Λ = 3` 3D Ising mixed-correlator certificate
`mixedCert1Alpha` (`Dα = 100`, derivative keys `[(0, 1), (0, 3), (1, 1)]` / `[(0, 0), (0, 2),
(1, 0)]`). -/
def cert1IntList : Fin 5 → List ℤ
  | ⟨0, _⟩ => [-1000, 73, 0]
  | ⟨1, _⟩ => [343, 18, 1]
  | ⟨2, _⟩ => [139, 64, -1]
  | ⟨3, _⟩ => [244, 67, 2]
  | ⟨4, _⟩ => [-81, -12, 0]

def radLogW3 : List SInterval :=
  [⟨2828427124746, 2828427124748⟩, ⟨-2828427124748, -2828427124746⟩, ⟨19798989873222,
  19798989873236⟩, ⟨-76367532368196, -76367532368142⟩]

def radDerivW3 : List WPolyI :=
  [[[⟨1000000000000, 1000000000000⟩]], [[⟨0, 0⟩, ⟨2828427124746, 2828427124748⟩]], [[⟨0, 0⟩,
  ⟨-2828427124748, -2828427124746⟩, ⟨7999999999998, 8000000000011⟩]], [[⟨0, 0⟩,
  ⟨19798989873222, 19798989873236⟩, ⟨-24000000000032, -23999999999995⟩, ⟨22627416997962,
  22627416998016⟩]]]

def radTaylorW3 : List WPolyI :=
  [[[⟨1000000000000, 1000000000000⟩]], [[⟨0, 0⟩, ⟨2828427124746, 2828427124748⟩]], [[⟨0, 0⟩,
  ⟨-1414213562374, -1414213562373⟩, ⟨3999999999999, 4000000000006⟩]], [[⟨0, 0⟩, ⟨3299831645537,
  3299831645540⟩, ⟨-4000000000006, -3999999999999⟩, ⟨3771236166327, 3771236166336⟩]]]

def eqTableW3 : List (List WPolyI) :=
  [[[[⟨1000000000000, 1000000000000⟩]], [[⟨0, 0⟩, ⟨2828427124746, 2828427124748⟩]], [[⟨0, 0⟩,
  ⟨-1414213562374, -1414213562373⟩, ⟨3999999999999, 4000000000006⟩]], [[⟨0, 0⟩, ⟨3299831645537,
  3299831645540⟩, ⟨-4000000000006, -3999999999999⟩, ⟨3771236166327, 3771236166336⟩]]], [[[⟨0,
  0⟩, ⟨4949747468302, 4949747468309⟩, ⟨-2000000000003, -1999999999999⟩], [⟨2000000000000,
  2000000000000⟩]], [[⟨0, 0⟩, ⟨-707106781201, -707106781163⟩, ⟨17999999999984, 18000000000034⟩,
  ⟨-5656854249504, -5656854249490⟩], [⟨-4000000000000, -4000000000000⟩, ⟨5656854249492,
  5656854249496⟩]]]]

def pmTableW3 : List (List WPolyI) :=
  [[[[⟨1000000000000, 1000000000000⟩]], [[⟨0, 0⟩, ⟨2828427124746, 2828427124748⟩]], [[⟨0, 0⟩,
  ⟨-1414213562374, -1414213562373⟩, ⟨3999999999999, 4000000000006⟩]], [[⟨0, 0⟩, ⟨3299831645537,
  3299831645540⟩, ⟨-4000000000006, -3999999999999⟩, ⟨3771236166327, 3771236166336⟩]]],
  [[[⟨-233192410000, -231168640000⟩, ⟨4949747468302, 4949747468309⟩, ⟨-2000000000003,
  -1999999999999⟩], [⟨2000000000000, 2000000000000⟩]], [[⟨-4047540000, 4047540000⟩,
  ⟨-1366674518931, -1360950432929⟩, ⟨17999999999984, 18000000000034⟩, ⟨-5656854249504,
  -5656854249490⟩], [⟨-4000000000000, -4000000000000⟩, ⟨5656854249492, 5656854249496⟩]]]]

def stripW3 : List WPolyI :=
  [[[⟨1000000000000, 1000000000000⟩]], [[⟨961600000000, 965800000000⟩, ⟨2828427124746,
  2828427124748⟩]], [[⟨1423937280000, 1432184820000⟩, ⟨1305601960781, 1317481354709⟩,
  ⟨3999999999999, 4000000000006⟩]], [[⟨2355002402816, 2370647793056⟩, ⟨5961487013685,
  5990754276504⟩, ⟨-153600000007, -136799999993⟩, ⟨3771236166327, 3771236166336⟩]]]

def ddTableW3 : List (List WPolyI) :=
  [[[[⟨1000000000000, 1000000000000⟩]], [[⟨961600000000, 965800000000⟩, ⟨2828427124746,
  2828427124748⟩]], [[⟨1423937280000, 1432184820000⟩, ⟨1305601960781, 1317481354709⟩,
  ⟨3999999999999, 4000000000006⟩]], [[⟨2355002402816, 2370647793056⟩, ⟨5961487013685,
  5990754276504⟩, ⟨-153600000007, -136799999993⟩, ⟨3771236166327, 3771236166336⟩]]],
  [[[⟨1419813510000, 1436308590000⟩, ⟨4943807771337, 4955687165273⟩, ⟨-2000000000003,
  -1999999999999⟩], [⟨2000000000000, 2000000000000⟩]], [[⟨6083874403088, 6235631984510⟩,
  ⟨8021323074368, 8182939852909⟩, ⟨16051599999973, 16093600000042⟩, ⟨-5656854249504,
  -5656854249490⟩], [⟨-2076800000000, -2068400000000⟩, ⟨5656854249492, 5656854249496⟩]]]]

def rpTableW3 : List (List WPolyI) :=
  [[[[⟨1000000000000, 1000000000000⟩]], [[⟨-4200000000, 4200000000⟩, ⟨2828427124746,
  2828427124748⟩]], [[⟨-10275720000, 10266900000⟩, ⟨-1426092956301, -1402334168446⟩,
  ⟨3999999999999, 4000000000006⟩]], [[⟨-20357528436, 20328555328⟩, ⟨3270767520358,
  3328870823994⟩, ⟨-4016800000013, -3983199999992⟩, ⟨3771236166327, 3771236166336⟩]]],
  [[[⟨454013510000, 474708590000⟩, ⟨4943807771337, 4955687165273⟩, ⟨-2000000000003,
  -1999999999999⟩], [⟨2000000000000, 2000000000000⟩]], [[⟨829431206866, 1027978033294⟩,
  ⟨503425493065, 709158776837⟩, ⟨17974799999972, 18025200000045⟩, ⟨-5656854249504,
  -5656854249490⟩], [⟨-4008400000000, -3991600000000⟩, ⟨5656854249492, 5656854249496⟩]]]]

def cert1M11W : WPolyI :=
  [[⟨2093508715030656, 2094033840806800⟩, ⟨-6463675986944, -5684389097916⟩, ⟨-5383545600008322,
  -5382844799998248⟩, ⟨1651801440851226, 1651801440855168⟩]]

def cert1M12W : WPolyI :=
  [[⟨-334898922004896, -333255362443392⟩, ⟨2834090339618733, 2840354300083900⟩,
  ⟨-3246736800005137, -3243343199998895⟩, ⟨746704760932719, 746704760934556⟩],
  [⟨-20153600000000, -20136800000000⟩, ⟨11313708498984, 11313708498992⟩]]

def cert1M22W : WPolyI :=
  [[⟨-1373981761152000, -1370018238848000⟩, ⟨3091377124586038, 3100054739007336⟩,
  ⟨-2109744000003388, -2106255999999366⟩, ⟨395979797464308, 395979797465308⟩],
  [⟨-24016000000000, -23984000000000⟩, ⟨11313708498984, 11313708498992⟩]]

def cert1PPosW : WPolyI :=
  [[⟨-684558552582848, -627637906953776⟩, ⟨10228443702969278, 10306512966516364⟩,
  ⟨-12559464000022704, -12532499999992852⟩, ⟨2952877918233986, 2952877918241144⟩],
  [⟨-20204000000000, -20086400000000⟩, ⟨11313708498976, 11313708499000⟩]]

def cert1PNegW : WPolyI :=
  [[⟨-237488739466592, -180568093837520⟩, ⟨92685416256398, 170754679803484⟩, ⟨-63660000014976,
  -36695999985124⟩, ⟨33941125493406, 33941125500564⟩], [⟨-60494400000000, -60376800000000⟩,
  ⟨33941125496952, 33941125496976⟩]]

/-- **Direct zero-witness `evenQuadL` uniform 2D-rectangle + physical-cone PSD theorem** for
`mixedCert1Alpha` across `[5181/10000, 5182/10000] × [999/1000, 1001/1000]` and `0 ≤ C ≤ 2 p²`,
`p ≥ 5`. -/
theorem cert1_evenQuadL_direct_rect_cone {ds de C p : ℝ}
    (hs0 : (5181 : ℝ) / 10000 ≤ ds) (hs1 : ds ≤ (5182 : ℝ) / 10000)
    (he0 : (9990 : ℝ) / 10000 ≤ de) (he1 : de ≤ (10010 : ℝ) / 10000)
    (hp : (5 : ℝ) ≤ p) (hC0 : 0 ≤ C) (hC1 : C ≤ 2 * p ^ 2) (x y : ℝ) :
    0 ≤ evenQuadL (by decide : Odd 3) (mixedVecOfIntList 3 100 cert1IntList) ds de C p x y := by
  have hs0' : ((5181 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) ≤ ds := by push_cast; exact hs0
  have hs1' : ds ≤ ((5182 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) := by push_cast; exact hs1
  have he0' : ((9990 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) ≤ de := by push_cast; exact he0
  have he1' : de ≤ ((10010 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) := by push_cast; exact he1
  have hp' : ((5 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ≤ p := by norm_num; exact hp
  have hC0' : 2 * (((0 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) * p ^ 2 ≤ C := by simpa using hC0
  have hC1' : C ≤ 2 * (((2 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) * p ^ 2 := by
    have : 2 * (((2 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) * p ^ 2 = 2 * p ^ 2 := by norm_num
    linarith
  have hcert : allPsdEvenRectConeI testScale 3 sqrt2I12 cert1IntList
      5181 5182 9990 10010 10000 5 2 1 [0, 1, 2] = true := by decide
  exact evenQuadL_nonneg_on_rect_cone testScale 3 (by decide) (by decide) sqrt2I12 sqrt2I12_mem
    100 (by decide) cert1IntList 5181 5182 9990 10010 10000 (by decide) 0 2 5 2 1 [0, 1, 2]
    (by decide) (by decide) rfl rfl hcert hs0' hs1' he0' he1' hp' (by linarith) hC0' hC1' x y

/-- Verified radial Taylor table `radTaylorW3` (reusable globally across all rectangles). -/
theorem radTaylorW3_encloses :
    ∀ k ≤ 3, WPolyEncloses testScale k (radTaylorW3.getD k WPolyI.zero)
      (fun _ p => radialPowTaylorRec k p) := by
  have hlog := checkRadLogW_mem (by decide : 0 < testScale) sqrt2I12_mem (L := 3)
    (radLogW := radLogW3) (by decide)
  have hderiv := checkRadDerivW_encloses (by decide : 0 < testScale) hlog (radDerivW := radDerivW3)
    (by decide)
  exact checkRadTaylorW_encloses (by decide : 0 < testScale) hderiv (radTaylorW := radTaylorW3)
    (by decide)

/-- Verified equal-external 2D Casimir table `eqTableW3` (reusable globally across all rectangles).
-/
theorem eqTableW3_encloses :
    ∀ n m, 2 * n + m ≤ 3 →
      WPolyEncloses testScale (2 * n + m) ((eqTableW3.getD n []).getD m WPolyI.zero)
        (fun C p => eqBlockTaylor C (fun k => radialPowTaylorRec k p) n m) :=
  checkCasimirTableW_encloses (by decide : 0 < testScale)
    (SInterval.mem_zero testScale) (SInterval.mem_zero testScale)
    radTaylorW3_encloses (tableW := eqTableW3) (by decide)

/-- **Witness-checked `O(L²)` `evenQuadL` uniform 2D-rectangle + physical-cone PSD theorem** for
`mixedCert1Alpha` via `evenQuadL_nonneg_on_rect_cone_witness`. -/
theorem cert1_evenQuadL_witness_rect_cone {ds de C p : ℝ}
    (hs0 : (5181 : ℝ) / 10000 ≤ ds) (hs1 : ds ≤ (5182 : ℝ) / 10000)
    (he0 : (9990 : ℝ) / 10000 ≤ de) (he1 : de ≤ (10010 : ℝ) / 10000)
    (hp : (5 : ℝ) ≤ p) (hC0 : 0 ≤ C) (hC1 : C ≤ 2 * p ^ 2) (x y : ℝ) :
    0 ≤ evenQuadL (by decide : Odd 3) (mixedVecOfIntList 3 100 cert1IntList) ds de C p x y := by
  have hs0' : ((5181 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) ≤ ds := by push_cast; exact hs0
  have hs1' : ds ≤ ((5182 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) := by push_cast; exact hs1
  have he0' : ((9990 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) ≤ de := by push_cast; exact he0
  have he1' : de ≤ ((10010 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) := by push_cast; exact he1
  have hp' : ((5 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ≤ p := by norm_num; exact hp
  have hC0' : 2 * (((0 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) * p ^ 2 ≤ C := by simpa using hC0
  have hC1' : C ≤ 2 * (((2 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) * p ^ 2 := by
    have : 2 * (((2 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) * p ^ 2 = 2 * p ^ 2 := by norm_num
    linarith
  exact evenQuadL_nonneg_on_rect_cone_witness testScale 3 (by decide) (by decide)
    100 (by decide) cert1IntList eqTableW3 eqTableW3_encloses cert1M11W cert1M12W cert1M22W
    5181 5182 9990 10010 10000 (by decide) 0 2 5 2 1 [0, 1, 2]
    (by decide) (by decide) rfl rfl (by decide) (by decide)
    hs0' hs1' he0' he1' hp' (by linarith) hC0' hC1' x y

/-- **Witness-checked `O(L²)` `oddPsiL` (BOTH `s = +1` and `s = -1`) uniform 2D-rectangle +
physical-cone theorem** for `mixedCert1Alpha` via `oddPsiL_nonneg_on_rect_cone_witness`. -/
theorem cert1_oddPsiL_witness_rect_cone {ds de C p : ℝ}
    (hs0 : (5181 : ℝ) / 10000 ≤ ds) (hs1 : ds ≤ (5182 : ℝ) / 10000)
    (he0 : (9990 : ℝ) / 10000 ≤ de) (he1 : de ≤ (10010 : ℝ) / 10000)
    (hp : (5 : ℝ) ≤ p) (hC0 : 0 ≤ C) (hC1 : C ≤ 2 * p ^ 2) :
    0 ≤ oddPsiL (by decide : Odd 3) (mixedVecOfIntList 3 100 cert1IntList) ds de C 1 p ∧
    0 ≤ oddPsiL (by decide : Odd 3) (mixedVecOfIntList 3 100 cert1IntList) ds de C (-1) p := by
  have hs0' : ((5181 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) ≤ ds := by push_cast; exact hs0
  have hs1' : ds ≤ ((5182 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) := by push_cast; exact hs1
  have he0' : ((9990 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) ≤ de := by push_cast; exact he0
  have he1' : de ≤ ((10010 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) := by push_cast; exact he1
  have hp' : ((5 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ≤ p := by norm_num; exact hp
  have hC0' : 2 * (((0 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) * p ^ 2 ≤ C := by simpa using hC0
  have hC1' : C ≤ 2 * (((2 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) * p ^ 2 := by
    have : 2 * (((2 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) * p ^ 2 = 2 * p ^ 2 := by norm_num
    linarith
  have hdsI : (rectSideI testScale 5181 5182 10000).Mem testScale ds :=
    SInterval.mem_ofRat_bounds (by decide : 0 < testScale) 5181 5182
      (by decide : 0 < 10000) hs0' hs1'
  have hdeI : (rectSideI testScale 9990 10010 10000).Mem testScale de :=
    SInterval.mem_ofRat_bounds (by decide : 0 < testScale) 9990 10010
      (by decide : 0 < 10000) he0' he1'
  have hδI := SInterval.mem_sub hdeI hdsI
  have hhalf : (((rectSideI testScale 9990 10010 10000).sub
      (rectSideI testScale 5181 5182 10000)).divNat 2).Mem testScale ((de - ds) / 2) := by
    simpa using SInterval.mem_divNat (by decide : 0 < testScale) hδI (by decide : 0 < 2)
  have hneghalf := SInterval.mem_neg hhalf
  have hpPm : ((((rectSideI testScale 9990 10010 10000).sub
      (rectSideI testScale 5181 5182 10000)).mul testScale
      ((rectSideI testScale 9990 10010 10000).sub
        (rectSideI testScale 5181 5182 10000))).neg.divNat 4).Mem testScale
      (-((de - ds) ^ 2) / 4) := by
    simpa [sq] using SInterval.mem_divNat (by decide : 0 < testScale)
      (SInterval.mem_neg (SInterval.mem_mul (by decide : 0 < testScale) hδI hδI))
      (by decide : 0 < 4)
  have hpDd : ((((rectSideI testScale 9990 10010 10000).sub
      (rectSideI testScale 5181 5182 10000)).mul testScale
      ((rectSideI testScale 9990 10010 10000).sub
        (rectSideI testScale 5181 5182 10000))).divNat 4).Mem testScale
      ((de - ds) ^ 2 / 4) := by
    simpa [sq] using SInterval.mem_divNat (by decide : 0 < testScale)
      (SInterval.mem_mul (by decide : 0 < testScale) hδI hδI) (by decide : 0 < 4)
  have hpmT := checkCasimirTableW_encloses (by decide : 0 < testScale)
    (SInterval.mem_zero testScale) hpPm radTaylorW3_encloses (tableW := pmTableW3) (by decide)
  have hstrip := checkStripW_encloses (by decide : 0 < testScale) hneghalf radTaylorW3_encloses
    (stripW := stripW3) (by decide)
  have hddT := checkCasimirTableW_encloses (by decide : 0 < testScale) hδI hpDd hstrip
    (tableW := ddTableW3) (by decide)
  have hrpT := checkRpTableW_encloses (by decide : 0 < testScale) hhalf hddT
    (rpTableW := rpTableW3) (by decide)
  exact oddPsiL_nonneg_on_rect_cone_witness testScale 3 (by decide) (by decide)
    100 (by decide) cert1IntList pmTableW3 rpTableW3
    5181 5182 9990 10010 10000 (by decide) 0 2 5 2 1 [0, 1, 2]
    (by decide) (by decide) rfl rfl cert1PPosW cert1PNegW
    (by decide) (by decide) (by decide)
    hs0' hs1' he0' he1' hpmT hrpT hp' (by linarith) hC0' hC1'

/--
info: 'Bootstrap3DBlockPolyReflectTest.cert1_evenQuadL_direct_rect_cone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cert1_evenQuadL_direct_rect_cone

/--
info: 'Bootstrap3DBlockPolyReflectTest.cert1_evenQuadL_witness_rect_cone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cert1_evenQuadL_witness_rect_cone

/--
info: 'Bootstrap3DBlockPolyReflectTest.cert1_oddPsiL_witness_rect_cone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cert1_oddPsiL_witness_rect_cone

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.evenQuadL_nonneg_on_rect_cone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms StatMech.Ising.Criticality.Bootstrap3D.evenQuadL_nonneg_on_rect_cone

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.oddPsiL_nonneg_on_rect_cone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms StatMech.Ising.Criticality.Bootstrap3D.oddPsiL_nonneg_on_rect_cone

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.evenQuadL_nonneg_on_rect_cone_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms StatMech.Ising.Criticality.Bootstrap3D.evenQuadL_nonneg_on_rect_cone_witness

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.oddPsiL_nonneg_on_rect_cone_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms StatMech.Ising.Criticality.Bootstrap3D.oddPsiL_nonneg_on_rect_cone_witness

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.checkCasimirTableW_encloses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms StatMech.Ising.Criticality.Bootstrap3D.checkCasimirTableW_encloses

end Bootstrap3DBlockPolyReflectTest
