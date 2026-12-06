/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DRadialHeadCert

/-!
# Tests for `Bootstrap3DRadialHeadCert` (`P46-C2b-5`)

Verifies:
1. Per-row zero-allocation `checkCasimirRowStepW_encloses` on the `Λ = 3` equal-external 2D Casimir
   table `eqTableW3`.
2. Dyadic repeated-squaring `Real.rpow` certification (`checkDyadicRoots` + `isoKappaI_mem`) at
   scale `S = 10¹²`, `M = 16`.
3. Extended physical-cone positivity on `w ∈ [-1/16, 1], p ≥ 5` for `mixedCert1Alpha` across the 2D
   rectangle `[5181/10000, 5182/10000] × [9990/10000, 10010/10000]`.
4. **End-to-end 100% kernel `by decide` 2D-rectangle exclusion**
   `¬ isingMixedL 3 (by decide) ds de` across the entire 2D rectangle
   `[5181/10000, 5182/10000] × [9990/10000, 10010/10000]` via `not_isingMixedL_on_rect_of_cert`
   (simultaneously certifying identity, isolated `(ε, σ)` with dyadic `isoKappaI`, even continuum
   `ℓ = 0, 2`, odd continuum `ℓ = 0, 1, 2, 3` with pole-cancelling `tMixTableTM2`, and the infinite
   extended physical cone).
5. Standard axiom hygiene (`[propext, Classical.choice, Quot.sound]`).
-/

open StatMech.Ising.Criticality.Bootstrap3D
open StatMech.Ising.Criticality.Bootstrap

namespace Bootstrap3DRadialHeadCertTest

/-- Scale `S = 10¹²`. -/
def testScale : ℕ := 1000000000000

/-- Tight outward-rounded enclosure of `√2` at scale `10¹²`. -/
def sqrt2I12 : SInterval := ⟨1414213562373, 1414213562374⟩

theorem sqrt2I12_mem : sqrt2I12.Mem testScale (Real.sqrt 2) :=
  SInterval.mem_sqrt2 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Verified dyadic roots `isoBase ^ (1 / 2^k)` (`k = 0..16`) at scale `10¹²`. -/
def isoRoots12 : List SInterval :=
  [⟨1457106781186, 1457106781187⟩, ⟨1207106781186, 1207106781187⟩,
   ⟨1098684113467, 1098684113469⟩, ⟨1048181336156, 1048181336158⟩,
   ⟨1023807274908, 1023807274910⟩, ⟨1011833620170, 1011833620172⟩,
   ⟨1005899408574, 1005899408576⟩, ⟨1002945366694, 1002945366696⟩,
   ⟨1001471600542, 1001471600544⟩, ⟨1000735529768, 1000735529770⟩,
   ⟨1000367697283, 1000367697285⟩, ⟨1000183831744, 1000183831746⟩,
   ⟨1000091911648, 1000091911650⟩, ⟨1000045954768, 1000045954770⟩,
   ⟨1000022977120, 1000022977122⟩, ⟨1000011488494, 1000011488496⟩,
   ⟨1000005744230, 1000005744232⟩]

theorem isoRoots12_valid : checkDyadicRoots testScale 16 sqrt2I12 isoRoots12 = true := by decide

theorem isoKappaI_cert1_mem {ds de : ℝ}
    (hs0 : (5181 : ℝ) / 10000 ≤ ds) (hs1 : ds ≤ (5182 : ℝ) / 10000)
    (he0 : (9990 : ℝ) / 10000 ≤ de) (he1 : de ≤ (10010 : ℝ) / 10000) :
    (isoKappaI testScale 16 isoRoots12 5181 5182 9990 10010 10000).Mem testScale
      ((4 * rhoCoord (1 / 2)) ^ (ds - de)) :=
  isoKappaI_mem (by decide) sqrt2I12_mem isoRoots12_valid (by decide) (by decide)
    (by push_cast; exact hs0) (by push_cast; exact hs1)
    (by push_cast; exact he0) (by push_cast; exact he1)

/-- Integer numerators (`Dα = 100`) of the `Λ = 3` 3D Ising certificate `mixedCert1Alpha`. -/
def cert1IntList : Fin 5 → List ℤ
  | ⟨0, _⟩ => [-1000, 73, 0]
  | ⟨1, _⟩ => [343, 18, 1]
  | ⟨2, _⟩ => [139, 64, -1]
  | ⟨3, _⟩ => [244, 67, 2]
  | ⟨4, _⟩ => [-81, -12, 0]

def radLogW3 : List SInterval :=
  [⟨2828427124746, 2828427124748⟩, ⟨-2828427124748, -2828427124746⟩,
   ⟨19798989873222, 19798989873236⟩, ⟨-76367532368196, -76367532368142⟩]

def radDerivW3 : List WPolyI :=
  [[[⟨1000000000000, 1000000000000⟩]],
   [[⟨0, 0⟩, ⟨2828427124746, 2828427124748⟩]],
   [[⟨0, 0⟩, ⟨-2828427124748, -2828427124746⟩, ⟨7999999999998, 8000000000011⟩]],
   [[⟨0, 0⟩, ⟨19798989873222, 19798989873236⟩, ⟨-24000000000032, -23999999999995⟩,
     ⟨22627416997962, 22627416998016⟩]]]

def radTaylorW3 : List WPolyI :=
  [[[⟨1000000000000, 1000000000000⟩]],
   [[⟨0, 0⟩, ⟨2828427124746, 2828427124748⟩]],
   [[⟨0, 0⟩, ⟨-1414213562374, -1414213562373⟩, ⟨3999999999999, 4000000000006⟩]],
   [[⟨0, 0⟩, ⟨3299831645537, 3299831645540⟩, ⟨-4000000000006, -3999999999999⟩,
     ⟨3771236166327, 3771236166336⟩]]]

def eqTableW3 : List (List WPolyI) :=
  [[[[⟨1000000000000, 1000000000000⟩]],
    [[⟨0, 0⟩, ⟨2828427124746, 2828427124748⟩]],
    [[⟨0, 0⟩, ⟨-1414213562374, -1414213562373⟩, ⟨3999999999999, 4000000000006⟩]],
    [[⟨0, 0⟩, ⟨3299831645537, 3299831645540⟩, ⟨-4000000000006, -3999999999999⟩,
      ⟨3771236166327, 3771236166336⟩]]],
   [[[⟨0, 0⟩, ⟨4949747468302, 4949747468309⟩, ⟨-2000000000003, -1999999999999⟩],
     [⟨2000000000000, 2000000000000⟩]],
    [[⟨0, 0⟩, ⟨-707106781201, -707106781163⟩, ⟨17999999999984, 18000000000034⟩,
      ⟨-5656854249504, -5656854249490⟩],
     [⟨-4000000000000, -4000000000000⟩, ⟨5656854249492, 5656854249496⟩]]]]

def pmTableW3 : List (List WPolyI) :=
  [[[[⟨1000000000000, 1000000000000⟩]],
    [[⟨0, 0⟩, ⟨2828427124746, 2828427124748⟩]],
    [[⟨0, 0⟩, ⟨-1414213562374, -1414213562373⟩, ⟨3999999999999, 4000000000006⟩]],
    [[⟨0, 0⟩, ⟨3299831645537, 3299831645540⟩, ⟨-4000000000006, -3999999999999⟩,
      ⟨3771236166327, 3771236166336⟩]]],
   [[[⟨-233192410000, -231168640000⟩, ⟨4949747468302, 4949747468309⟩,
      ⟨-2000000000003, -1999999999999⟩],
     [⟨2000000000000, 2000000000000⟩]],
    [[⟨-4047540000, 4047540000⟩, ⟨-1366674518931, -1360950432929⟩,
      ⟨17999999999984, 18000000000034⟩, ⟨-5656854249504, -5656854249490⟩],
     [⟨-4000000000000, -4000000000000⟩, ⟨5656854249492, 5656854249496⟩]]]]

def stripW3 : List WPolyI :=
  [[[⟨1000000000000, 1000000000000⟩]],
   [[⟨961600000000, 965800000000⟩, ⟨2828427124746, 2828427124748⟩]],
   [[⟨1423937280000, 1432184820000⟩, ⟨1305601960781, 1317481354709⟩,
     ⟨3999999999999, 4000000000006⟩]],
   [[⟨2355002402816, 2370647793056⟩, ⟨5961487013685, 5990754276504⟩,
     ⟨-153600000007, -136799999993⟩, ⟨3771236166327, 3771236166336⟩]]]

def ddTableW3 : List (List WPolyI) :=
  [[[[⟨1000000000000, 1000000000000⟩]],
    [[⟨961600000000, 965800000000⟩, ⟨2828427124746, 2828427124748⟩]],
    [[⟨1423937280000, 1432184820000⟩, ⟨1305601960781, 1317481354709⟩,
      ⟨3999999999999, 4000000000006⟩]],
    [[⟨2355002402816, 2370647793056⟩, ⟨5961487013685, 5990754276504⟩,
      ⟨-153600000007, -136799999993⟩, ⟨3771236166327, 3771236166336⟩]]],
   [[[⟨1419813510000, 1436308590000⟩, ⟨4943807771337, 4955687165273⟩,
      ⟨-2000000000003, -1999999999999⟩],
     [⟨2000000000000, 2000000000000⟩]],
    [[⟨6083874403088, 6235631984510⟩, ⟨8021323074368, 8182939852909⟩,
      ⟨16051599999973, 16093600000042⟩, ⟨-5656854249504, -5656854249490⟩],
     [⟨-2076800000000, -2068400000000⟩, ⟨5656854249492, 5656854249496⟩]]]]

def rpTableW3 : List (List WPolyI) :=
  [[[[⟨1000000000000, 1000000000000⟩]],
    [[⟨-4200000000, 4200000000⟩, ⟨2828427124746, 2828427124748⟩]],
    [[⟨-10275720000, 10266900000⟩, ⟨-1426092956301, -1402334168446⟩,
      ⟨3999999999999, 4000000000006⟩]],
    [[⟨-20357528436, 20328555328⟩, ⟨3270767520358, 3328870823994⟩,
      ⟨-4016800000013, -3983199999992⟩, ⟨3771236166327, 3771236166336⟩]]],
   [[[⟨454013510000, 474708590000⟩, ⟨4943807771337, 4955687165273⟩,
      ⟨-2000000000003, -1999999999999⟩],
     [⟨2000000000000, 2000000000000⟩]],
    [[⟨829431206866, 1027978033294⟩, ⟨503425493065, 709158776837⟩,
      ⟨17974799999972, 18025200000045⟩, ⟨-5656854249504, -5656854249490⟩],
     [⟨-4008400000000, -3991600000000⟩, ⟨5656854249492, 5656854249496⟩]]]]

def cert1M11W : WPolyI :=
  [[⟨2093508715030656, 2094033840806800⟩, ⟨-6463675986944, -5684389097916⟩,
    ⟨-5383545600008322, -5382844799998248⟩, ⟨1651801440851226, 1651801440855168⟩]]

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
  [[⟨-237488739466592, -180568093837520⟩, ⟨92685416256398, 170754679803484⟩,
    ⟨-63660000014976, -36695999985124⟩, ⟨33941125493406, 33941125500564⟩],
   [⟨-60494400000000, -60376800000000⟩, ⟨33941125496952, 33941125496976⟩]]

/-- Verified `radTaylorW3` (row 0 of `eqTableW3`). -/
theorem radTaylorW3_encloses :
    ∀ k ≤ 3, WPolyEncloses testScale k (radTaylorW3.getD k WPolyI.zero)
      (fun _ p => radialPowTaylorRec k p) := by
  have hlog := checkRadLogW_mem (by decide : 0 < testScale) sqrt2I12_mem (L := 3)
    (radLogW := radLogW3) (by decide)
  have hderiv := checkRadDerivW_encloses (by decide : 0 < testScale) hlog (radDerivW := radDerivW3)
    (by decide)
  exact checkRadTaylorW_encloses (by decide : 0 < testScale) hderiv (radTaylorW := radTaylorW3)
    (by decide)

/-- Per-row zero-allocation verification of `eqTableW3` via `checkCasimirRowStepW_encloses`. -/
theorem eqTableW3_encloses_per_row :
    ∀ n m, 2 * n + m ≤ 3 →
      WPolyEncloses testScale (2 * n + m) ((eqTableW3.getD n []).getD m WPolyI.zero)
        (fun C p => eqBlockTaylor C (fun k => radialPowTaylorRec k p) n m) := by
  have hrow0 : ∀ m, 2 * 0 + m ≤ 3 →
      WPolyEncloses testScale (2 * 0 + m) ((eqTableW3.getD 0 []).getD m WPolyI.zero)
        (fun C p => (casimirTransversePair C 0 0 (fun k => radialPowTaylorRec k p) 0).1 m) := by
    intro m hm
    have h0eq : eqTableW3.getD 0 [] = radTaylorW3 := rfl
    rw [h0eq]
    simpa [casimirTransversePair] using radTaylorW3_encloses m (by omega)
  have hrow1 := checkCasimirRowStepW_encloses (S := testScale) (L := 3) (q1 := 0) (by decide)
    (SInterval.mem_zero testScale) (SInterval.mem_zero testScale)
    (row1 := eqTableW3.getD 0 []) (row2 := []) (rowOut := eqTableW3.getD 1 [])
    hrow0 (fun _ _ => by simpa [casimirTransversePair] using WPolyEncloses.zero testScale _)
    (by decide)
  intro n m hnm
  match n with
  | 0 => exact hrow0 m hnm
  | 1 => exact hrow1 m hnm
  | _ + 2 => omega

/-- Even-continuum box partition for `ℓ = 0, 2` on `[3, 5]` (`K = 2`, 5 boxes per spin via
exact `det2x2` cubic/quartic cancellation). -/
def cert1EvenSpins : List (List EvenHeadBox) :=
  [ [⟨96, 102, 32, 2⟩, ⟨102, 114, 32, 2⟩, ⟨114, 130, 32, 2⟩,
     ⟨130, 154, 32, 2⟩, ⟨154, 160, 32, 2⟩],
    [⟨96, 100, 32, 2⟩, ⟨100, 108, 32, 2⟩, ⟨108, 120, 32, 2⟩,
     ⟨120, 136, 32, 2⟩, ⟨136, 160, 32, 2⟩] ]

/-- Odd-continuum box partition for `ℓ = 0, 1, 2, 3` (`isPole = true` at unitarity bounds). -/
def cert1OddSpins : List (List OddHeadBox) :=
  [ [⟨48, 56, 16, 3, false⟩, ⟨56, 80, 16, 3, false⟩],
    [⟨256, 268, 128, 4, true⟩, ⟨268, 270, 128, 4, false⟩, ⟨270, 273, 128, 4, false⟩,
     ⟨273, 277, 128, 4, false⟩, ⟨277, 281, 128, 4, false⟩, ⟨281, 287, 128, 4, false⟩,
     ⟨287, 295, 128, 4, false⟩, ⟨295, 303, 128, 4, false⟩, ⟨303, 315, 128, 4, false⟩,
     ⟨315, 331, 128, 4, false⟩, ⟨331, 355, 128, 4, false⟩, ⟨355, 387, 128, 4, false⟩,
     ⟨387, 435, 128, 3, false⟩, ⟨435, 499, 128, 3, false⟩, ⟨499, 595, 128, 3, false⟩,
     ⟨595, 640, 128, 2, false⟩],
    [⟨96, 102, 32, 3, true⟩, ⟨102, 104, 32, 3, false⟩, ⟨104, 107, 32, 3, false⟩,
     ⟨107, 111, 32, 3, false⟩, ⟨111, 119, 32, 3, false⟩, ⟨119, 135, 32, 3, false⟩,
     ⟨135, 160, 32, 2, false⟩],
    [⟨64, 72, 16, 2, true⟩, ⟨72, 76, 16, 2, false⟩, ⟨76, 80, 16, 2, false⟩] ]

private def evBoxOk (ℓ : ℕ) (b : EvenHeadBox) : Bool :=
  checkEvenHeadBoxTM2 testScale 3 sqrt2I12 cert1IntList 518100 518102 999999 1000001 1000000 ℓ b

private def odBoxOk (ℓ : ℕ) (b : OddHeadBox) : Bool :=
  checkOddHeadBoxTM2 testScale 3 sqrt2I12 cert1IntList 518100 518102 999999 1000001 1000000 ℓ b

private theorem cert1_id_ok :
    checkIdRectI testScale 3 cert1IntList 518100 518102 999999 1000001 1000000 = true := by
  decide +kernel

private theorem cert1_iso_ok :
    checkIsoRectTM2 testScale 3 16 sqrt2I12 isoRoots12 cert1IntList
      518100 518102 999999 1000001 1000000 5 1 3 5 = true := by
  decide +kernel

-- Even spin ℓ = 0 (5 boxes)
private theorem cert1_e0_0 : evBoxOk 0 ⟨96, 102, 32, 2⟩ = true := by decide +kernel
private theorem cert1_e0_1 : evBoxOk 0 ⟨102, 114, 32, 2⟩ = true := by decide +kernel
private theorem cert1_e0_2 : evBoxOk 0 ⟨114, 130, 32, 2⟩ = true := by decide +kernel
private theorem cert1_e0_3 : evBoxOk 0 ⟨130, 154, 32, 2⟩ = true := by decide +kernel
private theorem cert1_e0_4 : evBoxOk 0 ⟨154, 160, 32, 2⟩ = true := by decide +kernel

-- Even spin ℓ = 2 (5 boxes)
private theorem cert1_e2_0 : evBoxOk 2 ⟨96, 100, 32, 2⟩ = true := by decide +kernel
private theorem cert1_e2_1 : evBoxOk 2 ⟨100, 108, 32, 2⟩ = true := by decide +kernel
private theorem cert1_e2_2 : evBoxOk 2 ⟨108, 120, 32, 2⟩ = true := by decide +kernel
private theorem cert1_e2_3 : evBoxOk 2 ⟨120, 136, 32, 2⟩ = true := by decide +kernel
private theorem cert1_e2_4 : evBoxOk 2 ⟨136, 160, 32, 2⟩ = true := by decide +kernel

private theorem cert1_even_ok :
    checkEvenContinuumTM2 testScale 3 sqrt2I12 cert1IntList
      518100 518102 999999 1000001 1000000 5 1 cert1EvenSpins = true := by
  refine checkEvenContinuumTM2_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 =>
    refine checkEvenSpinBoxesTM2_cons (by decide) cert1_e0_0
      (checkEvenSpinBoxesTM2_cons (by decide) cert1_e0_1
        (checkEvenSpinBoxesTM2_cons (by decide) cert1_e0_2
          (checkEvenSpinBoxesTM2_cons (by decide) cert1_e0_3
            (checkEvenSpinBoxesTM2_cons (by decide) cert1_e0_4 (by decide)))))
  | 1 =>
    refine checkEvenSpinBoxesTM2_cons (by decide) cert1_e2_0
      (checkEvenSpinBoxesTM2_cons (by decide) cert1_e2_1
        (checkEvenSpinBoxesTM2_cons (by decide) cert1_e2_2
          (checkEvenSpinBoxesTM2_cons (by decide) cert1_e2_3
            (checkEvenSpinBoxesTM2_cons (by decide) cert1_e2_4 (by decide)))))
  | _ + 2 => simp [cert1EvenSpins] at hidx

-- Odd spin ℓ = 0 (2 boxes)
private theorem cert1_o0_0 : odBoxOk 0 ⟨48, 56, 16, 3, false⟩ = true := by decide +kernel
private theorem cert1_o0_1 : odBoxOk 0 ⟨56, 80, 16, 3, false⟩ = true := by decide +kernel

-- Odd spin ℓ = 1 (16 boxes, pole-cancelled at Δ = 2)
private theorem cert1_o1_0 : odBoxOk 1 ⟨256, 268, 128, 4, true⟩ = true := by decide +kernel
private theorem cert1_o1_1 : odBoxOk 1 ⟨268, 270, 128, 4, false⟩ = true := by decide +kernel
private theorem cert1_o1_2 : odBoxOk 1 ⟨270, 273, 128, 4, false⟩ = true := by decide +kernel
private theorem cert1_o1_3 : odBoxOk 1 ⟨273, 277, 128, 4, false⟩ = true := by decide +kernel
private theorem cert1_o1_4 : odBoxOk 1 ⟨277, 281, 128, 4, false⟩ = true := by decide +kernel
private theorem cert1_o1_5 : odBoxOk 1 ⟨281, 287, 128, 4, false⟩ = true := by decide +kernel
private theorem cert1_o1_6 : odBoxOk 1 ⟨287, 295, 128, 4, false⟩ = true := by decide +kernel
private theorem cert1_o1_7 : odBoxOk 1 ⟨295, 303, 128, 4, false⟩ = true := by decide +kernel
private theorem cert1_o1_8 : odBoxOk 1 ⟨303, 315, 128, 4, false⟩ = true := by decide +kernel
private theorem cert1_o1_9 : odBoxOk 1 ⟨315, 331, 128, 4, false⟩ = true := by decide +kernel
private theorem cert1_o1_10 : odBoxOk 1 ⟨331, 355, 128, 4, false⟩ = true := by decide +kernel
private theorem cert1_o1_11 : odBoxOk 1 ⟨355, 387, 128, 4, false⟩ = true := by decide +kernel
private theorem cert1_o1_12 : odBoxOk 1 ⟨387, 435, 128, 3, false⟩ = true := by decide +kernel
private theorem cert1_o1_13 : odBoxOk 1 ⟨435, 499, 128, 3, false⟩ = true := by decide +kernel
private theorem cert1_o1_14 : odBoxOk 1 ⟨499, 595, 128, 3, false⟩ = true := by decide +kernel
private theorem cert1_o1_15 : odBoxOk 1 ⟨595, 640, 128, 2, false⟩ = true := by decide +kernel

-- Odd spin ℓ = 2 (7 boxes, pole-cancelled at Δ = 3)
private theorem cert1_o2_0 : odBoxOk 2 ⟨96, 102, 32, 3, true⟩ = true := by decide +kernel
private theorem cert1_o2_1 : odBoxOk 2 ⟨102, 104, 32, 3, false⟩ = true := by decide +kernel
private theorem cert1_o2_2 : odBoxOk 2 ⟨104, 107, 32, 3, false⟩ = true := by decide +kernel
private theorem cert1_o2_3 : odBoxOk 2 ⟨107, 111, 32, 3, false⟩ = true := by decide +kernel
private theorem cert1_o2_4 : odBoxOk 2 ⟨111, 119, 32, 3, false⟩ = true := by decide +kernel
private theorem cert1_o2_5 : odBoxOk 2 ⟨119, 135, 32, 3, false⟩ = true := by decide +kernel
private theorem cert1_o2_6 : odBoxOk 2 ⟨135, 160, 32, 2, false⟩ = true := by decide +kernel

-- Odd spin ℓ = 3 (3 boxes, pole-cancelled at Δ = 4)
private theorem cert1_o3_0 : odBoxOk 3 ⟨64, 72, 16, 2, true⟩ = true := by decide +kernel
private theorem cert1_o3_1 : odBoxOk 3 ⟨72, 76, 16, 2, false⟩ = true := by decide +kernel
private theorem cert1_o3_2 : odBoxOk 3 ⟨76, 80, 16, 2, false⟩ = true := by decide +kernel

private theorem cert1_odd_ok :
    checkOddContinuumTM2 testScale 3 sqrt2I12 cert1IntList
      518100 518102 999999 1000001 1000000 5 1 cert1OddSpins = true := by
  refine checkOddContinuumTM2_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 =>
    refine checkOddSpinBoxesTM2_cons (by decide) cert1_o0_0
      (checkOddSpinBoxesTM2_cons (by decide) cert1_o0_1 (by decide))
  | 1 =>
    refine checkOddSpinBoxesTM2_cons (by decide) cert1_o1_0
      (checkOddSpinBoxesTM2_cons (by decide) cert1_o1_1
        (checkOddSpinBoxesTM2_cons (by decide) cert1_o1_2
          (checkOddSpinBoxesTM2_cons (by decide) cert1_o1_3
            (checkOddSpinBoxesTM2_cons (by decide) cert1_o1_4
              (checkOddSpinBoxesTM2_cons (by decide) cert1_o1_5
                (checkOddSpinBoxesTM2_cons (by decide) cert1_o1_6
                  (checkOddSpinBoxesTM2_cons (by decide) cert1_o1_7
                    (checkOddSpinBoxesTM2_cons (by decide) cert1_o1_8
                      (checkOddSpinBoxesTM2_cons (by decide) cert1_o1_9
                        (checkOddSpinBoxesTM2_cons (by decide) cert1_o1_10
                          (checkOddSpinBoxesTM2_cons (by decide) cert1_o1_11
                            (checkOddSpinBoxesTM2_cons (by decide) cert1_o1_12
                              (checkOddSpinBoxesTM2_cons (by decide) cert1_o1_13
                                (checkOddSpinBoxesTM2_cons (by decide) cert1_o1_14
                                  (checkOddSpinBoxesTM2_cons (by decide) cert1_o1_15
                                    (by decide))))))))))))))))
  | 2 =>
    refine checkOddSpinBoxesTM2_cons (by decide) cert1_o2_0
      (checkOddSpinBoxesTM2_cons (by decide) cert1_o2_1
        (checkOddSpinBoxesTM2_cons (by decide) cert1_o2_2
          (checkOddSpinBoxesTM2_cons (by decide) cert1_o2_3
            (checkOddSpinBoxesTM2_cons (by decide) cert1_o2_4
              (checkOddSpinBoxesTM2_cons (by decide) cert1_o2_5
                (checkOddSpinBoxesTM2_cons (by decide) cert1_o2_6 (by decide)))))))
  | 3 =>
    refine checkOddSpinBoxesTM2_cons (by decide) cert1_o3_0
      (checkOddSpinBoxesTM2_cons (by decide) cert1_o3_1
        (checkOddSpinBoxesTM2_cons (by decide) cert1_o3_2 (by decide)))
  | _ + 4 => simp [cert1OddSpins] at hℓ

/-- **First-ever 100% kernel `decide +kernel` 2D-rectangle exclusion of `isingMixedL`:**
for EVERY `(ds, de) ∈ [518100/1000000, 518102/1000000] × [999999/1000000, 1000001/1000000]`,
no unitary `Λ = 3` 3D Ising mixed-correlator crossing solution exists
(`¬ isingMixedL 3 _ ds de`). -/
theorem cert1_not_isingMixedL_on_rect.{u, v} {ds de : ℝ}
    (hs0 : (518100 : ℝ) / 1000000 ≤ ds) (hs1 : ds ≤ (518102 : ℝ) / 1000000)
    (he0 : (999999 : ℝ) / 1000000 ≤ de) (he1 : de ≤ (1000001 : ℝ) / 1000000) :
    ¬ isingMixedL.{u, v} 3 (by decide) ds de := by
  have hs0' : ((518100 : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) ≤ ds := by push_cast; exact hs0
  have hs1' : ds ≤ ((518102 : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) := by push_cast; exact hs1
  have he0' : ((999999 : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) ≤ de := by push_cast; exact he0
  have he1' : de ≤ ((1000001 : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) := by push_cast; exact he1
  have hconeE : ∀ ds' de' C p : ℝ,
      ((518100 : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) ≤ ds' →
      ds' ≤ ((518102 : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) →
      ((999999 : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) ≤ de' →
      de' ≤ ((1000001 : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) →
      ((5 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ≤ p →
      2 * (((-1 : ℤ) : ℝ) / ((16 : ℕ) : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      ∀ x y : ℝ, 0 ≤ evenQuadL (by decide : Odd 3)
        (mixedVecOfIntList 3 100 cert1IntList) ds' de' C p x y := by
    intro ds' de' C p hs0'' hs1'' he0'' he1'' hp hC0 hC1 x y
    have hs0_big : ((5181 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) ≤ ds' := by norm_num at hs0'' ⊢; linarith
    have hs1_big : ds' ≤ ((5182 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) := by norm_num at hs1'' ⊢; linarith
    have he0_big : ((9990 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) ≤ de' := by norm_num at he0'' ⊢; linarith
    have he1_big : de' ≤ ((10010 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) := by norm_num at he1'' ⊢; linarith
    have hC1' : C ≤ 2 * (((16 : ℤ) : ℝ) / ((16 : ℕ) : ℝ)) * p ^ 2 := by
      have : 2 * (((16 : ℤ) : ℝ) / ((16 : ℕ) : ℝ)) * p ^ 2 = 2 * p ^ 2 := by norm_num
      linarith
    exact evenQuadL_nonneg_on_rect_cone_witness testScale 3 (by decide) (by decide)
      100 (by decide) cert1IntList eqTableW3 eqTableW3_encloses_per_row
      cert1M11W cert1M12W cert1M22W 5181 5182 9990 10010 10000 (by decide)
      (-1) 16 5 16 1 [-1, 0, 8, 16] (by decide) (by decide) rfl rfl (by decide) (by decide)
      hs0_big hs1_big he0_big he1_big hp (by norm_num at hp; linarith) hC0 hC1' x y
  have hconeO : ∀ ds' de' C p : ℝ,
      ((518100 : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) ≤ ds' →
      ds' ≤ ((518102 : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) →
      ((999999 : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) ≤ de' →
      de' ≤ ((1000001 : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) →
      ((5 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ≤ p →
      2 * (((-1 : ℤ) : ℝ) / ((16 : ℕ) : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL (by decide : Odd 3) (mixedVecOfIntList 3 100 cert1IntList) ds' de' C 1 p ∧
      0 ≤ oddPsiL (by decide : Odd 3) (mixedVecOfIntList 3 100 cert1IntList) ds' de' C (-1) p := by
    intro ds' de' C p hs0'' hs1'' he0'' he1'' hp hC0 hC1
    have hs0_big : ((5181 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) ≤ ds' := by norm_num at hs0'' ⊢; linarith
    have hs1_big : ds' ≤ ((5182 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) := by norm_num at hs1'' ⊢; linarith
    have he0_big : ((9990 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) ≤ de' := by norm_num at he0'' ⊢; linarith
    have he1_big : de' ≤ ((10010 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) := by norm_num at he1'' ⊢; linarith
    have hC1' : C ≤ 2 * (((16 : ℤ) : ℝ) / ((16 : ℕ) : ℝ)) * p ^ 2 := by
      have : 2 * (((16 : ℤ) : ℝ) / ((16 : ℕ) : ℝ)) * p ^ 2 = 2 * p ^ 2 := by norm_num
      linarith
    have hdsI : (rectSideI testScale 5181 5182 10000).Mem testScale ds' :=
      SInterval.mem_ofRat_bounds (by decide : 0 < testScale) 5181 5182
        (by decide : 0 < 10000) hs0_big hs1_big
    have hdeI : (rectSideI testScale 9990 10010 10000).Mem testScale de' :=
      SInterval.mem_ofRat_bounds (by decide : 0 < testScale) 9990 10010
        (by decide : 0 < 10000) he0_big he1_big
    have hδI := SInterval.mem_sub hdeI hdsI
    have hhalf : (((rectSideI testScale 9990 10010 10000).sub
        (rectSideI testScale 5181 5182 10000)).divNat 2).Mem testScale ((de' - ds') / 2) := by
      simpa using SInterval.mem_divNat (by decide : 0 < testScale) hδI (by decide : 0 < 2)
    have hneghalf := SInterval.mem_neg hhalf
    have hpPm : ((((rectSideI testScale 9990 10010 10000).sub
        (rectSideI testScale 5181 5182 10000)).mul testScale
        ((rectSideI testScale 9990 10010 10000).sub
          (rectSideI testScale 5181 5182 10000))).neg.divNat 4).Mem testScale
        (-((de' - ds') ^ 2) / 4) := by
      simpa [sq] using SInterval.mem_divNat (by decide : 0 < testScale)
        (SInterval.mem_neg (SInterval.mem_mul (by decide : 0 < testScale) hδI hδI))
        (by decide : 0 < 4)
    have hpDd : ((((rectSideI testScale 9990 10010 10000).sub
        (rectSideI testScale 5181 5182 10000)).mul testScale
        ((rectSideI testScale 9990 10010 10000).sub
          (rectSideI testScale 5181 5182 10000))).divNat 4).Mem testScale
        ((de' - ds') ^ 2 / 4) := by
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
      100 (by decide) cert1IntList pmTableW3 rpTableW3 5181 5182 9990 10010 10000 (by decide)
      (-1) 16 5 16 1 [-1, 0, 8, 16] (by decide) (by decide) rfl rfl
      cert1PPosW cert1PNegW (by decide) (by decide) (by decide)
      hs0_big hs1_big he0_big he1_big hpmT hrpT hp (by norm_num at hp; linarith) hC0 hC1'
  exact not_isingMixedL_on_rect_of_cert (S := testScale) (L := 3) (M := 16)
    (by decide) (by decide) sqrt2I12_mem isoRoots12_valid (Dα := 100) (by decide) cert1IntList
    (sLoN := 518100) (sHiN := 518102) (eLoN := 999999) (eHiN := 1000001) (Dr := 1000000)
    (by decide)
    (wStart := -1) (p0N := 5) (Dw := 16) (Dp := 1) (Keps := 3) (Ksig := 5)
    (by decide) (by decide) (by decide) (by decide)
    cert1EvenSpins cert1OddSpins
    cert1_id_ok cert1_iso_ok cert1_even_ok cert1_odd_ok
    hconeE hconeO hs0' hs1' he0' he1'

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.checkCasimirRowStepW_encloses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms StatMech.Ising.Criticality.Bootstrap3D.checkCasimirRowStepW_encloses

/-- info: 'StatMech.Ising.Criticality.Bootstrap3D.isoKappaI_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms StatMech.Ising.Criticality.Bootstrap3D.isoKappaI_mem

/-- info: 'StatMech.Ising.Criticality.Bootstrap3D.evenHeadMatTM2_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms StatMech.Ising.Criticality.Bootstrap3D.evenHeadMatTM2_spec

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.oddHeadValTM2_spec_pole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms StatMech.Ising.Criticality.Bootstrap3D.oddHeadValTM2_spec_pole

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.not_isingMixedL_on_rect_of_cert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms StatMech.Ising.Criticality.Bootstrap3D.not_isingMixedL_on_rect_of_cert

/--
info: 'Bootstrap3DRadialHeadCertTest.cert1_not_isingMixedL_on_rect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Bootstrap3DRadialHeadCertTest.cert1_not_isingMixedL_on_rect

end Bootstrap3DRadialHeadCertTest
