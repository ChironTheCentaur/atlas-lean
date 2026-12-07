/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHalfPoleIsoCert

/-!
# Pure-kernel tests for `P46-C2b-6` bi-centered arbitrary-`Λ` verifier stack

Verifies in pure Lean 4 kernel (`decide +kernel`, zero `sorry`/`axiom`/`maxHeartbeats`):
1. Shared `Λ = 7`, `S = 10¹⁵`, `M = 25` dyadic roots & per-row `eqTableW` table.
2. **Full end-to-end 2D strip exclusion** (`stripL7_excluded`:
   `[517/1000, 5184/10000] × [38/25, ∞)`) via `not_isingMixedODE_on_strip_single_bi_c3`.
3. **Full mixed-correlator half-pole `Quad2` / `WPolyC3` / `WPolyQ2` pipeline** touching the
   scalar unitarity bound `Δ_ε = 1/2` (`botB1HP`: `[517/1000, 5184/10000] × [1/2, 504/1000]`):
   all 4 centered Casimir tables (`pmT`, `strip`, `ddT`, `rpT`), `mat`, `psi`, even/odd physical
   cones, identity, full `checkIsoQuad2HalfPoleSubGrid` at `Δ_ε = 1/2`, and representative even
   and odd (including `ℓ = 1, Δ = 2` pole) `TM2Quad2` continuum boxes.
4. Standard axiom hygiene (`[propext, Classical.choice, Quot.sound]`).
-/

open StatMech.Ising.Criticality.Bootstrap3D
open StatMech.Ising.Criticality.Bootstrap

namespace Bootstrap3DFastDiagODECertTest

def s15_scale : ℕ := 1000000000000000

def s15_sqrt2I : SInterval := ⟨1414213562373095, 1414213562373096⟩

theorem s15_sqrt2I_mem : s15_sqrt2I.Mem s15_scale (Real.sqrt 2) :=
  SInterval.mem_sqrt2 (by decide) (by decide) (by decide) (by decide) (by decide)

def s15_roots : List SInterval :=
  [⟨1457106781186547, 1457106781186548⟩, ⟨1207106781186547, 1207106781186548⟩,
   ⟨1098684113467809, 1098684113467811⟩, ⟨1048181336156969, 1048181336156971⟩,
   ⟨1023807274909183, 1023807274909185⟩, ⟨1011833620171410, 1011833620171412⟩,
   ⟨1005899408574937, 1005899408574939⟩, ⟨1002945366694984, 1002945366694986⟩,
   ⟨1001471600543412, 1001471600543414⟩, ⟨1000735529769684, 1000735529769686⟩,
   ⟨1000367697284195, 1000367697284197⟩, ⟨1000183831745042, 1000183831745044⟩,
   ⟨1000091911648645, 1000091911648647⟩, ⟨1000045954768402, 1000045954768404⟩,
   ⟨1000022977120226, 1000022977120228⟩, ⟨1000011488494120, 1000011488494122⟩,
   ⟨1000005744230561, 1000005744230563⟩, ⟨1000002872111155, 1000002872111157⟩,
   ⟨1000001436054546, 1000001436054548⟩, ⟨1000000718027015, 1000000718027017⟩,
   ⟨1000000359013443, 1000000359013445⟩, ⟨1000000179506705, 1000000179506707⟩,
   ⟨1000000089753348, 1000000089753350⟩, ⟨1000000044876672, 1000000044876674⟩,
   ⟨1000000022438335, 1000000022438337⟩, ⟨1000000011219167, 1000000011219169⟩]

theorem s15_roots_valid :
    checkDyadicRoots s15_scale 25 s15_sqrt2I s15_roots = true := by
  decide +kernel

def eqL7_radLogW : List SInterval :=
  [⟨2828427124746190, 2828427124746192⟩, ⟨-2828427124746192, -2828427124746190⟩,
   ⟨19798989873223330, 19798989873223344⟩, ⟨-76367532368147184, -76367532368147130⟩,
   ⟨907925107043526990, 907925107043527632⟩, ⟨-6406387437550124880, -6406387437550120350⟩,
   ⟨106278149212338089250, 106278149212338164400⟩,
   ⟨-1105674589470157645680, -1105674589470156863850⟩]

private def eqL7_rd_0 : WPolyI :=
  [[⟨1000000000000000, 1000000000000000⟩]]

private def eqL7_rd_1 : WPolyI :=
  [[⟨0, 0⟩, ⟨2828427124746190, 2828427124746192⟩]]

private def eqL7_rd_2 : WPolyI :=
  [[⟨0, 0⟩, ⟨-2828427124746192, -2828427124746190⟩, ⟨7999999999999999, 8000000000000011⟩]]

private def eqL7_rd_3 : WPolyI :=
  [[⟨0, 0⟩, ⟨19798989873223330, 19798989873223344⟩, ⟨-24000000000000033, -23999999999999997⟩,
    ⟨22627416997969517, 22627416997969568⟩]]

private def eqL7_rd_4 : WPolyI :=
  [[⟨0, 0⟩, ⟨-76367532368147184, -76367532368147130⟩, ⟨247999999999999982, 248000000000000335⟩,
    ⟨-135764501987817404, -135764501987817102⟩, ⟨63999999999999987, 64000000000000177⟩]]

private def eqL7_rd_5 : WPolyI :=
  [[⟨0, 0⟩, ⟨907925107043526990, 907925107043527632⟩,
    ⟨-1640000000000002208, -1639999999999999885⟩, ⟨1923330444827408996, 1923330444827413189⟩,
    ⟨-640000000000001756, -639999999999999870⟩, ⟨181019335983756123, 181019335983756789⟩]]

private def eqL7_rd_6 : WPolyI :=
  [[⟨0, 0⟩, ⟨-6406387437550124880, -6406387437550120350⟩,
    ⟨22567999999999998439, 22568000000000030361⟩, ⟨-19007030278294436159, -19007030278294394861⟩,
    ⟨11839999999999997755, 11840000000000032359⟩, ⟨-2715290039756351791, -2715290039756341848⟩,
    ⟨511999999999999860, 512000000000002106⟩]]

private def eqL7_rd_7 : WPolyI :=
  [[⟨0, 0⟩, ⟨106278149212338089250, 106278149212338164400⟩,
    ⟨-233688000000000314359, -233687999999999983868⟩,
    ⟨310923336969099144404, 310923336969099817223⟩,
    ⟨-161280000000000439589, -161279999999999969993⟩,
    ⟨63356767594314643582, 63356767594314874694⟩, ⟨-10752000000000044098, -10751999999999997068⟩,
    ⟨1448154687870048884, 1448154687870056261⟩]]

def eqL7_radDerivW : List WPolyI :=
  [eqL7_rd_0, eqL7_rd_1, eqL7_rd_2, eqL7_rd_3, eqL7_rd_4, eqL7_rd_5, eqL7_rd_6, eqL7_rd_7]

private def eqL7_rt_0 : WPolyI :=
  [[⟨1000000000000000, 1000000000000000⟩]]

private def eqL7_rt_1 : WPolyI :=
  [[⟨0, 0⟩, ⟨2828427124746190, 2828427124746192⟩]]

private def eqL7_rt_2 : WPolyI :=
  [[⟨0, 0⟩, ⟨-1414213562373096, -1414213562373095⟩, ⟨3999999999999999, 4000000000000006⟩]]

private def eqL7_rt_3 : WPolyI :=
  [[⟨0, 0⟩, ⟨3299831645537221, 3299831645537224⟩, ⟨-4000000000000006, -3999999999999999⟩,
    ⟨3771236166328252, 3771236166328262⟩]]

private def eqL7_rt_4 : WPolyI :=
  [[⟨0, 0⟩, ⟨-3181980515339466, -3181980515339463⟩, ⟨10333333333333332, 10333333333333348⟩,
    ⟨-5656854249492392, -5656854249492379⟩, ⟨2666666666666666, 2666666666666675⟩]]

private def eqL7_rt_5 : WPolyI :=
  [[⟨0, 0⟩, ⟨7566042558696058, 7566042558696064⟩, ⟨-13666666666666686, -13666666666666665⟩,
    ⟨16027753706895074, 16027753706895110⟩, ⟨-5333333333333348, -5333333333333332⟩,
    ⟨1508494466531301, 1508494466531307⟩]]

private def eqL7_rt_6 : WPolyI :=
  [[⟨0, 0⟩, ⟨-8897760329930729, -8897760329930722⟩, ⟨31344444444444442, 31344444444444487⟩,
    ⟨-26398653164297828, -26398653164297770⟩, ⟨16444444444444441, 16444444444444490⟩,
    ⟨-3771236166328267, -3771236166328252⟩, ⟨711111111111110, 711111111111115⟩]]

private def eqL7_rt_7 : WPolyI :=
  [[⟨0, 0⟩, ⟨21086934367527398, 21086934367527414⟩, ⟨-46366666666666730, -46366666666666663⟩,
    ⟨61691138287519671, 61691138287519806⟩, ⟨-32000000000000088, -31999999999999994⟩,
    ⟨12570787221094175, 12570787221094222⟩, ⟨-2133333333333343, -2133333333333332⟩,
    ⟨287332279339295, 287332279339297⟩]]

def eqL7_radTaylorW : List WPolyI :=
  [eqL7_rt_0, eqL7_rt_1, eqL7_rt_2, eqL7_rt_3, eqL7_rt_4, eqL7_rt_5, eqL7_rt_6, eqL7_rt_7]

private def eqL7_r1_0 : WPolyI :=
  [[⟨0, 0⟩, ⟨4949747468305829, 4949747468305836⟩, ⟨-2000000000000003, -1999999999999999⟩],
   [⟨2000000000000000, 2000000000000000⟩]]

private def eqL7_r1_1 : WPolyI :=
  [[⟨0, 0⟩, ⟨-707106781186561, -707106781186523⟩, ⟨17999999999999984, 18000000000000034⟩,
    ⟨-5656854249492393, -5656854249492378⟩],
   [⟨-4000000000000000, -4000000000000000⟩, ⟨5656854249492380, 5656854249492384⟩]]

private def eqL7_r1_2 : WPolyI :=
  [[⟨0, 0⟩, ⟨32880465325174365, 32880465325174531⟩, ⟨-25000000000000171, -24999999999999852⟩,
    ⟨33941125496954241, 33941125496954388⟩, ⟨-8000000000000025, -7999999999999998⟩],
   [⟨16000000000000000, 16000000000000000⟩, ⟨-14142135623730960, -14142135623730950⟩,
    ⟨7999999999999998, 8000000000000012⟩],
   [⟨0, 0⟩]]

private def eqL7_r1_3 : WPolyI :=
  [[⟨0, 0⟩, ⟨-10253048327205244, -10253048327204550⟩, ⟨142333333333332685, 142333333333334132⟩,
    ⟨-80138768534475928, -80138768534474998⟩, ⟨42666666666666602, 42666666666666844⟩,
    ⟨-7542472332656535, -7542472332656505⟩],
   [⟨-32000000000000000, -32000000000000000⟩, ⟨57511351536505862, 57511351536505904⟩,
    ⟨-24000000000000036, -23999999999999994⟩, ⟨7542472332656504, 7542472332656524⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def eqL7_r1_4 : WPolyI :=
  [[⟨0, 0⟩, ⟨178632850597250133, 178632850597252848⟩, ⟨-189583333333336455, -189583333333330389⟩,
    ⟨318198051533944491, 318198051533948898⟩, ⟨-131333333333334277, -131333333333332713⟩,
    ⟨39597979746446586, 39597979746446867⟩, ⟨-5333333333333363, -5333333333333325⟩],
   [⟨96000000000000000, 96000000000000000⟩, ⟨-132700372602675540, -132700372602675378⟩,
    ⟨100666666666666644, 100666666666666816⟩, ⟨-26398653164297832, -26398653164297766⟩,
    ⟨5333333333333332, 5333333333333350⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def eqL7_r1_5 : WPolyI :=
  [[⟨0, 0⟩, ⟨-77693357582876801, -77693357582866484⟩, ⟨859949999999988420, 859950000000012497⟩,
    ⟨-644928524894220561, -644928524894201617⟩, ⟨467999999999996755, 468000000000004465⟩,
    ⟨-143306974320474781, -143306974320472942⟩, ⟨28799999999999901, 28800000000000216⟩,
    ⟨-3016988933062619, -3016988933062597⟩],
   [⟨-192000000000000000, -192000000000000000⟩, ⟨397441151478918640, 397441151478919224⟩,
    ⟨-260666666666667164, -260666666666666498⟩, ⟨115022703073011696, 115022703073011980⟩,
    ⟨-21333333333333396, -21333333333333328⟩, ⟨3016988933062602, 3016988933062614⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def eqL7_row1 : List WPolyI :=
  [eqL7_r1_0, eqL7_r1_1, eqL7_r1_2, eqL7_r1_3, eqL7_r1_4, eqL7_r1_5]

private def eqL7_r2_0 : WPolyI :=
  [[⟨0, 0⟩, ⟨11534679368105515, 11534679368105597⟩, ⟨-3125000000000054, -3124999999999948⟩,
    ⟨-3535533905932758, -3535533905932724⟩, ⟨999999999999999, 1000000000000004⟩],
   [⟨4500000000000000, 4500000000000000⟩, ⟨3535533905932733, 3535533905932742⟩,
    ⟨-2000000000000003, -1999999999999999⟩],
   [⟨1000000000000000, 1000000000000000⟩]]

private def eqL7_r2_1 : WPolyI :=
  [[⟨0, 0⟩, ⟨-11269514325161113, -11269514325160038⟩, ⟨80374999999999143, 80375000000000933⟩,
    ⟨-10960155108391912, -10960155108391085⟩, ⟨-14000000000000097, -13999999999999941⟩,
    ⟨2828427124746189, 2828427124746201⟩],
   [⟨-19000000000000000, -19000000000000000⟩, ⟨14849242404917459, 14849242404917558⟩,
    ⟨17999999999999971, 18000000000000048⟩, ⟨-5656854249492393, -5656854249492378⟩],
   [⟨-4000000000000000, -4000000000000000⟩, ⟨2828427124746190, 2828427124746192⟩]]

private def eqL7_r2_2 : WPolyI :=
  [[⟨0, 0⟩, ⟨307039022643341479, 307039022643350714⟩, ⟨-221687500000008949, -221687499999991262⟩,
    ⟨161927452891714468, 161927452891724626⟩, ⟨6499999999998673, 6500000000001309⟩,
    ⟨-26870057685089019, -26870057685088680⟩, ⟨3999999999999993, 4000000000000023⟩],
   [⟨134000000000000000, 134000000000000000⟩, ⟨-36415999231107612, -36415999231106864⟩,
    ⟨-21000000000000381, -20999999999999632⟩, ⟨39597979746446589, 39597979746446810⟩,
    ⟨-8000000000000025, -7999999999999998⟩],
   [⟨20000000000000000, 20000000000000000⟩, ⟨-12727922061357864, -12727922061357855⟩,
    ⟨3999999999999999, 4000000000000006⟩],
   [⟨0, 0⟩]]

private def eqL7_r2_3 : WPolyI :=
  [[⟨0, 0⟩, ⟨-283262557125980250, -283262557125915868⟩,
    ⟨1767437499999934123, 1767437500000067720⟩, ⟨-714590327954149585, -714590327954062055⟩,
    ⟨107333333333319517, 107333333333347450⟩, ⟨59396969619667615, 59396969619672531⟩,
    ⟨-33333333333333723, -33333333333333079⟩, ⟨3771236166328246, 3771236166328274⟩],
   [⟨-388000000000000000, -388000000000000000⟩, ⟨475529310347951089, 475529310347955810⟩,
    ⟨109666666666664101, 109666666666669321⟩, ⟨-119736748280923138, -119736748280921186⟩,
    ⟨53333333333333230, 53333333333333580⟩, ⟨-7542472332656535, -7542472332656505⟩],
   [⟨-64000000000000000, -64000000000000000⟩, ⟨65525228389953401, 65525228389953448⟩,
    ⟨-20000000000000030, -19999999999999995⟩, ⟨3771236166328252, 3771236166328262⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def eqL7_row2 : List WPolyI :=
  [eqL7_r2_0, eqL7_r2_1, eqL7_r2_2, eqL7_r2_3]

private def eqL7_r3_0 : WPolyI :=
  [[⟨0, 0⟩, ⟨33605986345453633, 33605986345455180⟩, ⟨-6677083333334625, -6677083333332043⟩,
    ⟨-17265190573972172, -17265190573970931⟩, ⟨5305555555555428, 5305555555555698⟩,
    ⟨707106781186535, 707106781186563⟩, ⟨-222222222222224, -222222222222221⟩],
   [⟨12944444444444444, 12944444444444445⟩, ⟨16175067619642192, 16175067619642355⟩,
    ⟨-9861111111111184, -9861111111111049⟩, ⟨-1414213562373112, -1414213562373081⟩,
    ⟨666666666666666, 666666666666669⟩],
   [⟨4555555555555555, 4555555555555556⟩, ⟨707106781186545, 707106781186550⟩,
    ⟨-666666666666668, -666666666666666⟩],
   [⟨222222222222222, 222222222222223⟩]]

private def eqL7_r3_1 : WPolyI :=
  [[⟨0, 0⟩, ⟨-59201778685297173, -59201778685262508⟩, ⟨321489583333300890, 321489583333366066⟩,
    ⟨9457553198351496, 9457553198388641⟩, ⟨-106166666666671788, -106166666666661816⟩,
    ⟨18541911151113233, 18541911151114659⟩, ⟨3333333333333262, 3333333333333417⟩,
    ⟨-628539361054713, -628539361054707⟩],
   [⟨-81000000000000002, -80999999999999999⟩, ⟨25033544239505569, 25033544239508691⟩,
    ⟨132416666666665171, 132416666666668300⟩, ⟨-34962501958668704, -34962501958667731⟩,
    ⟨-8000000000000078, -7999999999999942⟩, ⟨1885618083164126, 1885618083164134⟩],
   [⟨-29333333333333335, -29333333333333332⟩, ⟨16420590807554245, 16420590807554310⟩,
    ⟨5999999999999984, 6000000000000022⟩, ⟨-1885618083164131, -1885618083164126⟩],
   [⟨-1333333333333335, -1333333333333332⟩, ⟨628539361054708, 628539361054710⟩]]

private def eqL7_row3 : List WPolyI :=
  [eqL7_r3_0, eqL7_r3_1]

def eqL7_eqTableW : List (List WPolyI) :=
  [eqL7_radTaylorW, eqL7_row1, eqL7_row2, eqL7_row3]

private theorem eqL7_radLog_ok :
    checkRadLogW s15_sqrt2I 7 eqL7_radLogW = true := by decide +kernel

private theorem eqL7_radDeriv_ok :
    checkRadDerivW s15_scale 7 eqL7_radLogW eqL7_radDerivW = true := by
  decide +kernel

private theorem eqL7_radTaylor_ok :
    checkRadTaylorW 7 eqL7_radDerivW eqL7_radTaylorW = true := by
  decide +kernel

theorem eqL7_radTaylor_encloses :
    ∀ k ≤ 7, WPolyEncloses s15_scale k (eqL7_radTaylorW.getD k WPolyI.zero)
      (fun _ p => radialPowTaylorRec k p) :=
  checkRadTaylorW_encloses (by decide : 0 < s15_scale)
    (checkRadDerivW_encloses (by decide : 0 < s15_scale)
      (checkRadLogW_mem (by decide : 0 < s15_scale) s15_sqrt2I_mem eqL7_radLog_ok)
      eqL7_radDeriv_ok)
    eqL7_radTaylor_ok

private theorem eqL7_step0_ok :
    checkCasimirRowStepW s15_scale 7 SInterval.zero SInterval.zero 0
      eqL7_radTaylorW [] eqL7_row1 = true := by decide +kernel

private theorem eqL7_step1_ok :
    checkCasimirRowStepW s15_scale 7 SInterval.zero SInterval.zero 1
      eqL7_row1 eqL7_radTaylorW eqL7_row2 = true := by decide +kernel

private theorem eqL7_step2_ok :
    checkCasimirRowStepW s15_scale 7 SInterval.zero SInterval.zero 2
      eqL7_row2 eqL7_row1 eqL7_row3 = true := by decide +kernel

theorem eqL7_eqTableW_encloses :
    ∀ n m, 2 * n + m ≤ 7 →
      WPolyEncloses s15_scale (2 * n + m) ((eqL7_eqTableW.getD n []).getD m WPolyI.zero)
        (fun C p => eqBlockTaylor C (fun k => radialPowTaylorRec k p) n m) := by
  have hrow0 : ∀ m, 2 * 0 + m ≤ 7 →
      WPolyEncloses s15_scale (2 * 0 + m) (eqL7_radTaylorW.getD m WPolyI.zero)
        (fun C p => (casimirTransversePair C 0 0 (fun k => radialPowTaylorRec k p) 0).1 m) := by
    intro m hm
    simpa [casimirTransversePair] using eqL7_radTaylor_encloses m (by omega)
  have hrow1 := checkCasimirRowStepW_encloses (S := s15_scale) (L := 7) (q1 := 0)
    (by decide) (SInterval.mem_zero s15_scale) (SInterval.mem_zero s15_scale)
    (row1 := eqL7_radTaylorW) (row2 := []) (rowOut := eqL7_row1) hrow0
    (fun _ _ => by simpa [casimirTransversePair] using WPolyEncloses.zero s15_scale _) eqL7_step0_ok
  have hrow2 := checkCasimirRowStepW_encloses (S := s15_scale) (L := 7) (q1 := 1)
    (by decide) (SInterval.mem_zero s15_scale) (SInterval.mem_zero s15_scale)
    (row1 := eqL7_row1) (row2 := eqL7_radTaylorW) (rowOut := eqL7_row2) hrow1
    (fun m hm => by simpa [casimirTransversePair] using hrow0 m (by omega)) eqL7_step1_ok
  have hrow3 := checkCasimirRowStepW_encloses (S := s15_scale) (L := 7) (q1 := 2)
    (by decide) (SInterval.mem_zero s15_scale) (SInterval.mem_zero s15_scale)
    (row1 := eqL7_row2) (row2 := eqL7_row1) (rowOut := eqL7_row3) hrow2
    (fun m hm => by simpa [casimirTransversePair] using hrow1 m (by omega)) eqL7_step2_ok
  intro n m hnm
  match n with
  | 0 => exact hrow0 m hnm
  | 1 => exact hrow1 m hnm
  | 2 => exact hrow2 m hnm
  | 3 => exact hrow3 m hnm
  | _ + 4 => omega

private def stripL7_alpha0 : List ℤ :=
  [10000000000, 990000000, -6508333, 19663, -2490000000, 24666667, -70000, -18041667, 82639,
   -31806]

private def stripL7_m11_w0 : WPolyI :=
  [[⟨45271903268500197231460, 45271903268539330625080⟩,
    ⟨138034009232255245733322959, 138034009232258555752337965⟩,
    ⟨-138105555522689385409690544, -138105555522683265017195740⟩,
    ⟨-1314832967090559688595043, -1314832967086989689988640⟩,
    ⟨16458093286667666081853337, 16458093286668683126430176⟩,
    ⟨2542527459267886377689263, 2542527459268052776680568⟩,
    ⟨-1608844102092813621061110, -1608844102092792796146083⟩,
    ⟨138432002922873476286576, 138432002922874514691984⟩],
   [⟨34373232457335577568365995, 34373232457335579858688970⟩,
    ⟨-5123369773930895095761102, -5123369773930642908234814⟩,
    ⟨-14471597019637256321609267, -14471597019637026336111387⟩,
    ⟨-304211523010242167645757, -304211523010171500311138⟩,
    ⟨1590568840166397225227437, 1590568840166407080901362⟩,
    ⟨-183622213015867285327440, -183622213015866543524400⟩],
   [⟨2160850708126095476688694, 2160850708126095592811637⟩,
    ⟨-337216594080565204864937, -337216594080561928739133⟩,
    ⟨-505587107635201071892150, -505587107635199517837590⟩,
    ⟨88059028221329957972352, 88059028221330191474112⟩],
   [⟨41071978367999958928021, 41071978368000075050965⟩,
    ⟨-14393752500748396507200, -14393752500748350706560⟩]]

private def stripL7_m11_w1 : WPolyI :=
  [[⟨-25319435372216539084067476, -25319435372216430487470316⟩,
    ⟨227318234780669012892859318, 227318234780670870341364886⟩,
    ⟨-38754101084956346110895299, -38754101084953259995021072⟩,
    ⟨-62301168563627585961557285, -62301168563626032764091987⟩,
    ⟨-4353926219580411328957595, -4353926219580002128558227⟩,
    ⟨7546411945406341796571820, 7546411945406393574742203⟩,
    ⟨-851044864000004792827392, -851044863999998554391232⟩, ⟨0, 0⟩],
   [⟨19524445967688174985178400, 19524445967688184970380896⟩,
    ⟨30310492792187907265320200, 30310492792188031790589239⟩,
    ⟨-979633675826442367018113, -979633675826341415915139⟩,
    ⟨-5496667006364661007100540, -5496667006364638682918807⟩,
    ⟨800268031999999754132352, 800268032000002523737920⟩, ⟨0, 0⟩],
   [⟨645651091634795437377024, 645651091634795624178432⟩,
    ⟨1073874686632472200204816, 1073874686632473371754650⟩,
    ⟨-251467776000000407735424, -251467775999999891332416⟩, ⟨0, 0⟩],
   [⟨20355839999999979644160, 20355840000000071245440⟩, ⟨0, 0⟩]]

private def stripL7_m11_w2 : WPolyI :=
  [[⟨-84946456375236996001128048, -84946456375236940786752672⟩,
    ⟨97243851205833585270157244, 97243851205834210155275455⟩,
    ⟨77571235683425502339914679, 77571235683426259464163295⟩,
    ⟨-8651454640084739425597685, -8651454640084344569844718⟩,
    ⟨-14134487744870453894158828, -14134487744870383645311992⟩,
    ⟨2478927662182271885732352, 2478927662182281817006848⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-21364503723152672302934016, -21364503723152669390932992⟩,
    ⟨4241799160701151570273243, 4241799160701183915338291⟩,
    ⟨7284819090124795659819446, 7284819090124812926431324⟩,
    ⟨-1552241530138056574226304, -1552241530138052458224384⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-753945801062400000000000, -753945801062400000000000⟩,
    ⟨269266624314509255512320, 269266624314509445912576⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def stripL7_m11_wr : WPolyI :=
  [[⟨-59850753653828844, 59852209025785644⟩, ⟨-52267194288754807, 52267713434806486⟩,
    ⟨-32705738026855937, 32705738026855937⟩, ⟨-7502471412614735, 7502471412614735⟩,
    ⟨-1502143655822599, 1502143655822599⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-6012929836430496, 6012929836430496⟩, ⟨-2122309403811205, 2122309403811205⟩,
    ⟨-578802027477506, 578802027477506⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-43538255338752, 43538255338752⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def stripL7_m11 : WPolyC3 :=
  ⟨stripL7_m11_w0, stripL7_m11_w1, stripL7_m11_w2, stripL7_m11_wr⟩

private def stripL7_ws : List ℤ := [-19, 1590, 3200]

private def stripL7_scBoxes : List EvenHeadBox :=
  [⟨152, 177, 100, 7⟩, ⟨177, 227, 100, 7⟩, ⟨227, 277, 100, 6⟩, ⟨277, 377, 100, 6⟩,
   ⟨377, 477, 100, 6⟩, ⟨477, 577, 100, 5⟩, ⟨577, 677, 100, 5⟩, ⟨677, 777, 100, 4⟩,
   ⟨777, 877, 100, 4⟩, ⟨877, 977, 100, 3⟩, ⟨977, 1077, 100, 3⟩, ⟨1077, 1177, 100, 2⟩,
   ⟨1177, 1377, 100, 2⟩, ⟨1377, 1400, 100, 1⟩]

private def stripL7_sp2_boxes : List EvenHeadBox :=
  [⟨12, 13, 4, 6⟩, ⟨13, 15, 4, 6⟩, ⟨15, 17, 4, 6⟩, ⟨17, 21, 4, 5⟩, ⟨21, 25, 4, 5⟩, ⟨25, 29, 4, 4⟩,
   ⟨29, 33, 4, 4⟩, ⟨33, 37, 4, 3⟩, ⟨37, 41, 4, 3⟩, ⟨41, 45, 4, 2⟩, ⟨45, 53, 4, 2⟩, ⟨53, 56, 4, 1⟩]

private def stripL7_sp4_boxes : List EvenHeadBox :=
  [⟨20, 21, 4, 5⟩, ⟨21, 23, 4, 5⟩, ⟨23, 25, 4, 5⟩, ⟨25, 29, 4, 4⟩, ⟨29, 33, 4, 4⟩, ⟨33, 37, 4, 3⟩,
   ⟨37, 41, 4, 3⟩, ⟨41, 45, 4, 2⟩, ⟨45, 49, 4, 2⟩, ⟨49, 56, 4, 1⟩]

private def stripL7_sp6_boxes : List EvenHeadBox :=
  [⟨14, 15, 2, 4⟩, ⟨15, 16, 2, 4⟩, ⟨8, 9, 1, 3⟩, ⟨9, 10, 1, 3⟩, ⟨10, 11, 1, 2⟩, ⟨11, 12, 1, 2⟩,
   ⟨12, 13, 1, 1⟩, ⟨13, 14, 1, 1⟩]

private def stripL7_sp8_boxes : List EvenHeadBox :=
  [⟨18, 19, 2, 3⟩, ⟨19, 21, 2, 3⟩, ⟨21, 23, 2, 2⟩, ⟨23, 25, 2, 2⟩, ⟨25, 28, 2, 1⟩]

private def stripL7_sp10_boxes : List EvenHeadBox :=
  [⟨44, 47, 4, 2⟩, ⟨47, 53, 4, 2⟩, ⟨53, 56, 4, 1⟩]

private def stripL7_sp12_boxes : List EvenHeadBox :=
  [⟨13, 14, 1, 1⟩]

private def stripL7_spinSpins : List (List EvenHeadBox) :=
  [stripL7_sp2_boxes, stripL7_sp4_boxes, stripL7_sp6_boxes, stripL7_sp8_boxes, stripL7_sp10_boxes,
   stripL7_sp12_boxes]

private def stripL7_hsI : SInterval := rectHalfI s15_scale 2585 2592 5000
private def stripL7_boxOk (ℓ : ℕ) (b : EvenHeadBox) : Bool :=
  checkSingleBoxBiC3 s15_scale 7 s15_sqrt2I stripL7_m11 stripL7_hsI ℓ 14 1 b

private theorem stripL7_mat_ok :
    WPolyC3.checkEncloses 7
      (channelPairC3 s15_scale 7 (derivKeysOdd 7) stripL7_alpha0
        (rectMidI s15_scale 2585 2592 5000) stripL7_hsI eqL7_eqTableW)
      stripL7_m11 = true := by decide +kernel

private theorem stripL7_id_ok :
    checkSingleIdC3 s15_scale 7 stripL7_alpha0 2585 2592 5000 = true := by
  decide +kernel

private theorem stripL7_cone_0 :
    allNonnegConeSliceC3 s15_scale 7 stripL7_hsI stripL7_m11
      (-19) (1590) 14 3200 1 = true := by decide +kernel

private theorem stripL7_cone_1 :
    allNonnegConeSliceC3 s15_scale 7 stripL7_hsI stripL7_m11
      (1590) (3200) 14 3200 1 = true := by decide +kernel

private theorem stripL7_cone_ok :
    allNonnegConePartitionC3 s15_scale 7 stripL7_hsI stripL7_m11
      14 3200 1 stripL7_ws = true :=
  allNonnegConePartitionC3_cons (by decide) stripL7_cone_0
    (allNonnegConePartitionC3_pair (by decide) stripL7_cone_1)

private theorem stripL7_sc_0 :
    stripL7_boxOk 0 ⟨152, 177, 100, 7⟩ = true := by decide +kernel
private theorem stripL7_sc_1 :
    stripL7_boxOk 0 ⟨177, 227, 100, 7⟩ = true := by decide +kernel
private theorem stripL7_sc_2 :
    stripL7_boxOk 0 ⟨227, 277, 100, 6⟩ = true := by decide +kernel
private theorem stripL7_sc_3 :
    stripL7_boxOk 0 ⟨277, 377, 100, 6⟩ = true := by decide +kernel
private theorem stripL7_sc_4 :
    stripL7_boxOk 0 ⟨377, 477, 100, 6⟩ = true := by decide +kernel
private theorem stripL7_sc_5 :
    stripL7_boxOk 0 ⟨477, 577, 100, 5⟩ = true := by decide +kernel
private theorem stripL7_sc_6 :
    stripL7_boxOk 0 ⟨577, 677, 100, 5⟩ = true := by decide +kernel
private theorem stripL7_sc_7 :
    stripL7_boxOk 0 ⟨677, 777, 100, 4⟩ = true := by decide +kernel
private theorem stripL7_sc_8 :
    stripL7_boxOk 0 ⟨777, 877, 100, 4⟩ = true := by decide +kernel
private theorem stripL7_sc_9 :
    stripL7_boxOk 0 ⟨877, 977, 100, 3⟩ = true := by decide +kernel
private theorem stripL7_sc_10 :
    stripL7_boxOk 0 ⟨977, 1077, 100, 3⟩ = true := by decide +kernel
private theorem stripL7_sc_11 :
    stripL7_boxOk 0 ⟨1077, 1177, 100, 2⟩ = true := by decide +kernel
private theorem stripL7_sc_12 :
    stripL7_boxOk 0 ⟨1177, 1377, 100, 2⟩ = true := by decide +kernel
private theorem stripL7_sc_13 :
    stripL7_boxOk 0 ⟨1377, 1400, 100, 1⟩ = true := by decide +kernel

private theorem stripL7_sc_ok :
    checkSingleSpinBoxesBiC3 s15_scale 7 s15_sqrt2I stripL7_m11 stripL7_hsI
      0 14 1 38 25 stripL7_scBoxes = true :=
  checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sc_0
    (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sc_1
      (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sc_2
        (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sc_3
          (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sc_4
            (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sc_5
              (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sc_6
                (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sc_7
                  (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sc_8
                    (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sc_9
                      (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sc_10
                        (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sc_11
                          (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sc_12
                          (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sc_13
                          (checkSingleSpinBoxesBiC3_nil (by decide)))))))))))))))

private theorem stripL7_sp2_0 :
    stripL7_boxOk 2 ⟨12, 13, 4, 6⟩ = true := by decide +kernel
private theorem stripL7_sp2_1 :
    stripL7_boxOk 2 ⟨13, 15, 4, 6⟩ = true := by decide +kernel
private theorem stripL7_sp2_2 :
    stripL7_boxOk 2 ⟨15, 17, 4, 6⟩ = true := by decide +kernel
private theorem stripL7_sp2_3 :
    stripL7_boxOk 2 ⟨17, 21, 4, 5⟩ = true := by decide +kernel
private theorem stripL7_sp2_4 :
    stripL7_boxOk 2 ⟨21, 25, 4, 5⟩ = true := by decide +kernel
private theorem stripL7_sp2_5 :
    stripL7_boxOk 2 ⟨25, 29, 4, 4⟩ = true := by decide +kernel
private theorem stripL7_sp2_6 :
    stripL7_boxOk 2 ⟨29, 33, 4, 4⟩ = true := by decide +kernel
private theorem stripL7_sp2_7 :
    stripL7_boxOk 2 ⟨33, 37, 4, 3⟩ = true := by decide +kernel
private theorem stripL7_sp2_8 :
    stripL7_boxOk 2 ⟨37, 41, 4, 3⟩ = true := by decide +kernel
private theorem stripL7_sp2_9 :
    stripL7_boxOk 2 ⟨41, 45, 4, 2⟩ = true := by decide +kernel
private theorem stripL7_sp2_10 :
    stripL7_boxOk 2 ⟨45, 53, 4, 2⟩ = true := by decide +kernel
private theorem stripL7_sp2_11 :
    stripL7_boxOk 2 ⟨53, 56, 4, 1⟩ = true := by decide +kernel
private theorem stripL7_sp2_ok :
    checkSingleSpinBoxesBiC3 s15_scale 7 s15_sqrt2I stripL7_m11 stripL7_hsI
      2 14 1 3 1 stripL7_sp2_boxes = true :=
  checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp2_0
    (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp2_1
      (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp2_2
        (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp2_3
          (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp2_4
            (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp2_5
              (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp2_6
                (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp2_7
                  (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp2_8
                    (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp2_9
                      (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp2_10
                        (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp2_11
                          (checkSingleSpinBoxesBiC3_nil (by decide)))))))))))))

private theorem stripL7_sp4_0 :
    stripL7_boxOk 4 ⟨20, 21, 4, 5⟩ = true := by decide +kernel
private theorem stripL7_sp4_1 :
    stripL7_boxOk 4 ⟨21, 23, 4, 5⟩ = true := by decide +kernel
private theorem stripL7_sp4_2 :
    stripL7_boxOk 4 ⟨23, 25, 4, 5⟩ = true := by decide +kernel
private theorem stripL7_sp4_3 :
    stripL7_boxOk 4 ⟨25, 29, 4, 4⟩ = true := by decide +kernel
private theorem stripL7_sp4_4 :
    stripL7_boxOk 4 ⟨29, 33, 4, 4⟩ = true := by decide +kernel
private theorem stripL7_sp4_5 :
    stripL7_boxOk 4 ⟨33, 37, 4, 3⟩ = true := by decide +kernel
private theorem stripL7_sp4_6 :
    stripL7_boxOk 4 ⟨37, 41, 4, 3⟩ = true := by decide +kernel
private theorem stripL7_sp4_7 :
    stripL7_boxOk 4 ⟨41, 45, 4, 2⟩ = true := by decide +kernel
private theorem stripL7_sp4_8 :
    stripL7_boxOk 4 ⟨45, 49, 4, 2⟩ = true := by decide +kernel
private theorem stripL7_sp4_9 :
    stripL7_boxOk 4 ⟨49, 56, 4, 1⟩ = true := by decide +kernel
private theorem stripL7_sp4_ok :
    checkSingleSpinBoxesBiC3 s15_scale 7 s15_sqrt2I stripL7_m11 stripL7_hsI
      4 14 1 5 1 stripL7_sp4_boxes = true :=
  checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp4_0
    (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp4_1
      (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp4_2
        (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp4_3
          (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp4_4
            (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp4_5
              (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp4_6
                (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp4_7
                  (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp4_8
                    (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp4_9
                      (checkSingleSpinBoxesBiC3_nil (by decide)))))))))))

private theorem stripL7_sp6_0 :
    stripL7_boxOk 6 ⟨14, 15, 2, 4⟩ = true := by decide +kernel
private theorem stripL7_sp6_1 :
    stripL7_boxOk 6 ⟨15, 16, 2, 4⟩ = true := by decide +kernel
private theorem stripL7_sp6_2 :
    stripL7_boxOk 6 ⟨8, 9, 1, 3⟩ = true := by decide +kernel
private theorem stripL7_sp6_3 :
    stripL7_boxOk 6 ⟨9, 10, 1, 3⟩ = true := by decide +kernel
private theorem stripL7_sp6_4 :
    stripL7_boxOk 6 ⟨10, 11, 1, 2⟩ = true := by decide +kernel
private theorem stripL7_sp6_5 :
    stripL7_boxOk 6 ⟨11, 12, 1, 2⟩ = true := by decide +kernel
private theorem stripL7_sp6_6 :
    stripL7_boxOk 6 ⟨12, 13, 1, 1⟩ = true := by decide +kernel
private theorem stripL7_sp6_7 :
    stripL7_boxOk 6 ⟨13, 14, 1, 1⟩ = true := by decide +kernel
private theorem stripL7_sp6_ok :
    checkSingleSpinBoxesBiC3 s15_scale 7 s15_sqrt2I stripL7_m11 stripL7_hsI
      6 14 1 7 1 stripL7_sp6_boxes = true :=
  checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp6_0
    (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp6_1
      (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp6_2
        (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp6_3
          (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp6_4
            (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp6_5
              (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp6_6
                (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp6_7
                  (checkSingleSpinBoxesBiC3_nil (by decide)))))))))

private theorem stripL7_sp8_0 :
    stripL7_boxOk 8 ⟨18, 19, 2, 3⟩ = true := by decide +kernel
private theorem stripL7_sp8_1 :
    stripL7_boxOk 8 ⟨19, 21, 2, 3⟩ = true := by decide +kernel
private theorem stripL7_sp8_2 :
    stripL7_boxOk 8 ⟨21, 23, 2, 2⟩ = true := by decide +kernel
private theorem stripL7_sp8_3 :
    stripL7_boxOk 8 ⟨23, 25, 2, 2⟩ = true := by decide +kernel
private theorem stripL7_sp8_4 :
    stripL7_boxOk 8 ⟨25, 28, 2, 1⟩ = true := by decide +kernel
private theorem stripL7_sp8_ok :
    checkSingleSpinBoxesBiC3 s15_scale 7 s15_sqrt2I stripL7_m11 stripL7_hsI
      8 14 1 9 1 stripL7_sp8_boxes = true :=
  checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp8_0
    (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp8_1
      (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp8_2
        (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp8_3
          (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp8_4
            (checkSingleSpinBoxesBiC3_nil (by decide))))))

private theorem stripL7_sp10_0 :
    stripL7_boxOk 10 ⟨44, 47, 4, 2⟩ = true := by decide +kernel
private theorem stripL7_sp10_1 :
    stripL7_boxOk 10 ⟨47, 53, 4, 2⟩ = true := by decide +kernel
private theorem stripL7_sp10_2 :
    stripL7_boxOk 10 ⟨53, 56, 4, 1⟩ = true := by decide +kernel
private theorem stripL7_sp10_ok :
    checkSingleSpinBoxesBiC3 s15_scale 7 s15_sqrt2I stripL7_m11 stripL7_hsI
      10 14 1 11 1 stripL7_sp10_boxes = true :=
  checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp10_0
    (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp10_1
      (checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp10_2
        (checkSingleSpinBoxesBiC3_nil (by decide))))

private theorem stripL7_sp12_0 :
    stripL7_boxOk 12 ⟨13, 14, 1, 1⟩ = true := by decide +kernel
private theorem stripL7_sp12_ok :
    checkSingleSpinBoxesBiC3 s15_scale 7 s15_sqrt2I stripL7_m11 stripL7_hsI
      12 14 1 13 1 stripL7_sp12_boxes = true :=
  checkSingleSpinBoxesBiC3_cons (by decide) (by decide) stripL7_sp12_0
    (checkSingleSpinBoxesBiC3_nil (by decide))

private theorem stripL7_sp_all_ok :
    (List.range stripL7_spinSpins.length).all (fun idx =>
      let ℓ := 2 * (idx + 1)
      checkSingleSpinBoxesBiC3 s15_scale 7 s15_sqrt2I stripL7_m11 stripL7_hsI ℓ 14 1
        ((ℓ + 1 : ℕ) : ℤ) 1 (stripL7_spinSpins.getD idx [])) = true := by
  simp only [List.all_eq_true, List.mem_range]
  intro idx hidx
  match idx with
  | 0 => exact stripL7_sp2_ok
  | 1 => exact stripL7_sp4_ok
  | 2 => exact stripL7_sp6_ok
  | 3 => exact stripL7_sp8_ok
  | 4 => exact stripL7_sp10_ok
  | 5 => exact stripL7_sp12_ok
  | _ + 6 => simp [stripL7_spinSpins] at hidx

theorem stripL7_excluded.{u, v} {ds de : ℝ}
    (hs0 : (2585 : ℝ) / 5000 ≤ ds) (hs1 : ds ≤ (2592 : ℝ) / 5000)
    (he0 : (38 : ℝ) / 25 ≤ de) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  not_isingMixedODE_on_strip_single_bi_c3 s15_scale 7 (by decide) (by decide) s15_sqrt2I_mem
    10000000000 (by decide) stripL7_alpha0 eqL7_eqTableW stripL7_m11
    2585 2592 5000 (by decide) (by decide)
    38 25 (by decide) (by decide)
    (-19) 3200 14 3200 1 stripL7_ws
    (by decide) (by decide) (by decide) (by decide) (by norm_num) rfl rfl
    stripL7_scBoxes stripL7_spinSpins
    eqL7_eqTableW_encloses stripL7_mat_ok stripL7_cone_ok stripL7_id_ok stripL7_sc_ok
    (by decide) stripL7_sp_all_ok
    (by push_cast; exact hs0) (by push_cast; exact hs1) (by push_cast; exact he0)

private def botB1HP_a0 : List ℤ :=
  [-1215984223, 2551865892, -96575348, 1015629, -309119094, 7059118, -106703, -8889695, -112373,
   -89521]

private def botB1HP_a1 : List ℤ :=
  [911472689, 293363917, -2466795, 44727, 207317925, -7690556, -45821, 8394287, 75311, -73059]

private def botB1HP_a2 : List ℤ :=
  [-2531018774, 300051090, -11043796, 21215, -471673436, -8820318, 155470, 23871134, -5655,
   -315919]

private def botB1HP_a3 : List ℤ :=
  [-173964639, 371504934, -20432254, 289049, 120817810, 16841671, -232358, -9936845, 103830,
   -59097]

private def botB1HP_a4 : List ℤ :=
  [557183698, -607177831, -34877561, -226121, -116271805, 17197646, 275165, -19936905, 205674,
   873693]

private def botB1HP_alpha : Fin 5 → List ℤ
  | ⟨0, _⟩ => botB1HP_a0
  | ⟨1, _⟩ => botB1HP_a1
  | ⟨2, _⟩ => botB1HP_a2
  | ⟨3, _⟩ => botB1HP_a3
  | ⟨4, _⟩ => botB1HP_a4

private def botB1HP_rtayC3 : List WPolyC3 := eqL7_radTaylorW.map WPolyC3.const

private def botB1HP_pmT_r1_0_w0 : WPolyI :=
  [[⟨-246490000000, -246490000000⟩, ⟨4949747468305832, 4949747468305836⟩,
    ⟨-2000000000000003, -1999999999999999⟩],
   [⟨2000000000000000, 2000000000000000⟩]]

private def botB1HP_pmT_r1_0_w1 : WPolyI :=
  [[⟨31400000000000, 31400000000000⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_pmT_r1_0_w2 : WPolyI :=
  [[⟨-1000000000000000, -1000000000000000⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_pmT_r1_0_wr : WPolyI :=
  [[⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_pmT_r1_0 : WPolyC3 :=
  ⟨botB1HP_pmT_r1_0_w0, botB1HP_pmT_r1_0_w1, botB1HP_pmT_r1_0_w2, botB1HP_pmT_r1_0_wr⟩

private def botB1HP_pmT_r1_1_w0 : WPolyI :=
  [[⟨0, 0⟩, ⟨-707803960188540, -707803960188511⟩, ⟨17999999999999987, 18000000000000034⟩,
    ⟨-5656854249492393, -5656854249492378⟩],
   [⟨-4000000000000000, -4000000000000000⟩, ⟨5656854249492380, 5656854249492384⟩]]

private def botB1HP_pmT_r1_1_w1 : WPolyI :=
  [[⟨0, 0⟩, ⟨88812611717030, 88812611717031⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_pmT_r1_1_w2 : WPolyI :=
  [[⟨0, 0⟩, ⟨-2828427124746192, -2828427124746190⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_pmT_r1_1_wr : WPolyI :=
  [[⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_pmT_r1_1 : WPolyC3 :=
  ⟨botB1HP_pmT_r1_1_w0, botB1HP_pmT_r1_1_w1, botB1HP_pmT_r1_1_w2, botB1HP_pmT_r1_1_wr⟩

private def botB1HP_pmT_r1_2_w0 : WPolyI :=
  [[⟨-985960000000, -985960000000⟩, ⟨32880813914675389, 32880813914675522⟩,
    ⟨-25000985960000169, -25000985959999859⟩, ⟨33941125496954241, 33941125496954385⟩,
    ⟨-8000000000000025, -7999999999999998⟩],
   [⟨16000000000000000, 16000000000000000⟩, ⟨-14142135623730960, -14142135623730950⟩,
    ⟨7999999999999998, 8000000000000012⟩],
   [⟨0, 0⟩]]

private def botB1HP_pmT_r1_2_w1 : WPolyI :=
  [[⟨125600000000000, 125600000000000⟩, ⟨-44406305858517, -44406305858514⟩,
    ⟨125599999999999, 125600000000001⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_pmT_r1_2_w2 : WPolyI :=
  [[⟨-4000000000000000, -4000000000000000⟩, ⟨1414213562373091, 1414213562373100⟩,
    ⟨-4000000000000006, -3999999999999999⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_pmT_r1_2_wr : WPolyI :=
  [[⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_pmT_r1_2 : WPolyC3 :=
  ⟨botB1HP_pmT_r1_2_w0, botB1HP_pmT_r1_2_w1, botB1HP_pmT_r1_2_w2, botB1HP_pmT_r1_2_wr⟩

private def botB1HP_pmT_r1_3_w0 : WPolyI :=
  [[⟨0, 0⟩, ⟨-10256650418715448, -10256650418714879⟩, ⟨142334319293332710, 142334319293334129⟩,
    ⟨-80139698106478561, -80139698106477636⟩, ⟨42666666666666602, 42666666666666844⟩,
    ⟨-7542472332656535, -7542472332656505⟩],
   [⟨-32000000000000000, -32000000000000000⟩, ⟨57511351536505862, 57511351536505904⟩,
    ⟨-24000000000000036, -23999999999999994⟩, ⟨7542472332656504, 7542472332656524⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_pmT_r1_3_w1 : WPolyI :=
  [[⟨0, 0⟩, ⟨458865160537986, 458865160537997⟩, ⟨-125600000000003, -125599999999997⟩,
    ⟨118416815622707, 118416815622708⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_pmT_r1_3_w2 : WPolyI :=
  [[⟨0, 0⟩, ⟨-14613540144522002, -14613540144521971⟩, ⟨3999999999999985, 4000000000000020⟩,
    ⟨-3771236166328262, -3771236166328252⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_pmT_r1_3_wr : WPolyI :=
  [[⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_pmT_r1_3 : WPolyC3 :=
  ⟨botB1HP_pmT_r1_3_w0, botB1HP_pmT_r1_3_w1, botB1HP_pmT_r1_3_w2, botB1HP_pmT_r1_3_wr⟩

private def botB1HP_pmT_r1_4_w0 : WPolyI :=
  [[⟨-3943840000000, -3943840000000⟩, ⟨178635029281631667, 178635029281633925⟩,
    ⟨-189589824236669748, -189589824236663801⟩, ⟨318199445891948450, 318199445891952830⟩,
    ⟨-131333990640000944, -131333990639999380⟩, ⟨39597979746446587, 39597979746446865⟩,
    ⟨-5333333333333363, -5333333333333325⟩],
   [⟨96000000000000000, 96000000000000000⟩, ⟨-132700372602675540, -132700372602675378⟩,
    ⟨100666666666666644, 100666666666666816⟩, ⟨-26398653164297832, -26398653164297766⟩,
    ⟨5333333333333332, 5333333333333350⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_pmT_r1_4_w1 : WPolyI :=
  [[⟨502400000000000, 502400000000000⟩, ⟨-277539411615744, -277539411615701⟩,
    ⟨826866666666656, 826866666666678⟩, ⟨-177625223434064, -177625223434059⟩,
    ⟨83733333333333, 83733333333334⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_pmT_r1_4_w2 : WPolyI :=
  [[⟨-16000000000000000, -16000000000000000⟩, ⟨8838834764831785, 8838834764831908⟩,
    ⟨-26333333333333414, -26333333333333286⟩, ⟨5656854249492359, 5656854249492412⟩,
    ⟨-2666666666666675, -2666666666666666⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_pmT_r1_4_wr : WPolyI :=
  [[⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_pmT_r1_4 : WPolyC3 :=
  ⟨botB1HP_pmT_r1_4_w0, botB1HP_pmT_r1_4_w1, botB1HP_pmT_r1_4_w2, botB1HP_pmT_r1_4_wr⟩

private def botB1HP_pmT_r1_5_w0 : WPolyI :=
  [[⟨0, 0⟩, ⟨-77709630902747417, -77709630902738780⟩, ⟨859957312536655360, 859957312536679013⟩,
    ⟨-644936193863242255, -644936193863223409⟩, ⟨468001314613330091, 468001314613337800⟩,
    ⟨-143307346149275830, -143307346149273999⟩, ⟨28799999999999901, 28800000000000213⟩,
    ⟨-3016988933062619, -3016988933062597⟩],
   [⟨-192000000000000000, -192000000000000000⟩, ⟨397441151478918640, 397441151478919224⟩,
    ⟨-260666666666667164, -260666666666666498⟩, ⟨115022703073011696, 115022703073011980⟩,
    ⟨-21333333333333396, -21333333333333328⟩, ⟨3016988933062602, 3016988933062614⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_pmT_r1_5_w1 : WPolyI :=
  [[⟨0, 0⟩, ⟨2073034378494947, 2073034378495103⟩, ⟨-931533333333377, -931533333333290⟩,
    ⟨976938728887329, 976938728887346⟩, ⟨-167466666666669, -167466666666665⟩,
    ⟨47366726249082, 47366726249084⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_pmT_r1_5_w2 : WPolyI :=
  [[⟨0, 0⟩, ⟨-66020203136784234, -66020203136783780⟩, ⟨29666666666666433, 29666666666666938⟩,
    ⟨-31112698372208224, -31112698372208016⟩, ⟨5333333333333314, 5333333333333366⟩,
    ⟨-1508494466531307, -1508494466531301⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_pmT_r1_5_wr : WPolyI :=
  [[⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_pmT_r1_5 : WPolyC3 :=
  ⟨botB1HP_pmT_r1_5_w0, botB1HP_pmT_r1_5_w1, botB1HP_pmT_r1_5_w2, botB1HP_pmT_r1_5_wr⟩

private def botB1HP_pmT_row1 : List WPolyC3 :=
  [botB1HP_pmT_r1_0, botB1HP_pmT_r1_1, botB1HP_pmT_r1_2, botB1HP_pmT_r1_3, botB1HP_pmT_r1_4,
   botB1HP_pmT_r1_5]

private def botB1HP_pmT_r2_0_w0 : WPolyI :=
  [[⟨-616209810670, -616209810669⟩, ⟨11534417925979790, 11534417925979846⟩,
    ⟨-3124753510000049, -3124753509999953⟩, ⟨-3535533905932757, -3535533905932725⟩,
    ⟨999999999999999, 1000000000000004⟩],
   [⟨4499753510000000, 4499753510000000⟩, ⟨3535533905932735, 3535533905932742⟩,
    ⟨-2000000000000003, -1999999999999999⟩],
   [⟨1000000000000000, 1000000000000000⟩]]

private def botB1HP_pmT_r2_0_w1 : WPolyI :=
  [[⟨78496130107000, 78496130107000⟩, ⟨33304729393885, 33304729393888⟩,
    ⟨-31400000000001, -31399999999999⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨31400000000000, 31400000000000⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_pmT_r2_0_w2 : WPolyI :=
  [[⟨-2499630265000000, -2499630265000000⟩, ⟨-1060660171779824, -1060660171779819⟩,
    ⟨999999999999999, 1000000000000002⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-1000000000000000, -1000000000000000⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_pmT_r2_0_wr : WPolyI :=
  [[⟨-309024, 322310⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_pmT_r2_0 : WPolyC3 :=
  ⟨botB1HP_pmT_r2_0_w0, botB1HP_pmT_r2_0_w1, botB1HP_pmT_r2_0_w2, botB1HP_pmT_r2_0_wr⟩

private def botB1HP_pmT_r2_1_w0 : WPolyI :=
  [[⟨246489999998, 246490000001⟩, ⟨-11272913029833739, -11272913029832925⟩,
    ⟨80373767549999189, 80373767550000902⟩, ⟨-10959457929389925, -10959457929389112⟩,
    ⟨-14000000000000096, -13999999999999941⟩, ⟨2828427124746189, 2828427124746201⟩],
   [⟨-18999507020000000, -18999507020000000⟩, ⟨14848545225915480, 14848545225915571⟩,
    ⟨17999999999999972, 18000000000000048⟩, ⟨-5656854249492393, -5656854249492378⟩],
   [⟨-4000000000000000, -4000000000000000⟩, ⟨2828427124746190, 2828427124746192⟩]]

private def botB1HP_pmT_r2_1_w1 : WPolyI :=
  [[⟨-31400000000000, -31400000000000⟩, ⟨432950536410180, 432950536410204⟩,
    ⟨156999999999994, 157000000000006⟩, ⟨-88812611717031, -88812611717030⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-62800000000000, -62800000000000⟩, ⟨88812611717030, 88812611717031⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_pmT_r2_1_w2 : WPolyI :=
  [[⟨1000000000000000, 1000000000000000⟩, ⟨-13787536464634745, -13787536464634682⟩,
    ⟨-5000000000000027, -4999999999999979⟩, ⟨2828427124746189, 2828427124746197⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨2000000000000000, 2000000000000000⟩, ⟨-2828427124746192, -2828427124746190⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_pmT_r2_1_wr : WPolyI :=
  [[⟨-1262667, 1262667⟩, ⟨-874050, 911629⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_pmT_r2_1 : WPolyC3 :=
  ⟨botB1HP_pmT_r2_1_w0, botB1HP_pmT_r2_1_w1, botB1HP_pmT_r2_1_w2, botB1HP_pmT_r2_1_wr⟩

private def botB1HP_pmT_r2_2_w0 : WPolyI :=
  [[⟨-10352458485362, -10352458485351⟩, ⟨307039501932425498, 307039501932432793⟩,
    ⟨-221691320534251338, -221691320534234267⟩, ⟨161924664175706610, 161924664175716631⟩,
    ⟨6500985959998676, 6500985960001307⟩, ⟨-26870057685089017, -26870057685088682⟩,
    ⟨3999999999999993, 4000000000000023⟩],
   [⟨133997042120000000, 133997042120000000⟩, ⟨-36414256283602619, -36414256283601919⟩,
    ⟨-21000985960000380, -21000985959999638⟩, ⟨39597979746446589, 39597979746446808⟩,
    ⟨-8000000000000025, -7999999999999998⟩],
   [⟨20000000000000000, 20000000000000000⟩, ⟨-12727922061357864, -12727922061357855⟩,
    ⟨3999999999999999, 4000000000000006⟩],
   [⟨0, 0⟩]]

private def botB1HP_pmT_r2_2_w1 : WPolyI :=
  [[⟨1318769040856000, 1318769040856000⟩, ⟨-61053197700382, -61053197700205⟩,
    ⟨486684520427953, 486684520428047⟩, ⟨355250446868116, 355250446868128⟩,
    ⟨-125600000000001, -125599999999999⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨376800000000000, 376800000000000⟩, ⟨-222031529292579, -222031529292574⟩,
    ⟨125599999999999, 125600000000001⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_pmT_r2_2_w2 : WPolyI :=
  [[⟨-41997042120000000, -41997042120000000⟩, ⟨1944020764011267, 1944020764011781⟩,
    ⟨-15498521060000259, -15498521059999761⟩, ⟨-11313708498984838, -11313708498984705⟩,
    ⟨3999999999999999, 4000000000000013⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-12000000000000000, -12000000000000000⟩, ⟨7071067811865471, 7071067811865484⟩,
    ⟨-4000000000000006, -3999999999999999⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_pmT_r2_2_wr : WPolyI :=
  [[⟨-4997523, 5103812⟩, ⟨-4027172, 4008382⟩, ⟨-1236093, 1289238⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩,
    ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_pmT_r2_2 : WPolyC3 :=
  ⟨botB1HP_pmT_r2_2_w0, botB1HP_pmT_r2_2_w1, botB1HP_pmT_r2_2_w2, botB1HP_pmT_r2_2_wr⟩

private def botB1HP_pmT_r2_3_w0 : WPolyI :=
  [[⟨2957879999974, 2957880000017⟩, ⟨-283313000537862663, -283313000537810731⟩,
    ⟨1767433432854178942, 1767433432854308536⟩, ⟨-714588352556360876, -714588352556274384⟩,
    ⟨107329389493319551, 107329389493347414⟩, ⟨59397899191670270, 59397899191675148⟩,
    ⟨-33333333333333720, -33333333333333079⟩, ⟨3771236166328246, 3771236166328274⟩],
   [⟨-387994084240000000, -387994084240000000⟩, ⟨475519433645423095, 475519433645427590⟩,
    ⟨109669624546664143, 109669624546669304⟩, ⟨-119737677852925770, -119737677852923824⟩,
    ⟨53333333333333230, 53333333333333580⟩, ⟨-7542472332656535, -7542472332656505⟩],
   [⟨-64000000000000000, -64000000000000000⟩, ⟨65525228389953401, 65525228389953448⟩,
    ⟨-20000000000000030, -19999999999999995⟩, ⟨3771236166328252, 3771236166328262⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_pmT_r2_3_w1 : WPolyI :=
  [[⟨-376800000000000, -376800000000000⟩, ⟨6425862174597382, 6425862174598505⟩,
    ⟨518115479571689, 518115479572311⟩, ⟨-251650327478743, -251650327478644⟩,
    ⟨502399999999992, 502400000000009⟩, ⟨-118416815622709, -118416815622706⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-753600000000000, -753600000000000⟩, ⟨1258178665991255, 1258178665991276⟩,
    ⟨-376800000000004, -376799999999996⟩, ⟨118416815622707, 118416815622708⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_pmT_r2_3_w2 : WPolyI :=
  [[⟨12000000000000000, 12000000000000000⟩, ⟨-204638901377131174, -204638901377127798⟩,
    ⟨-16501478940001847, -16501478939998174⟩, ⟨8015271211450866, 8015271211452144⟩,
    ⟨-16000000000000127, -15999999999999915⟩, ⟨3771236166328252, 3771236166328268⟩, ⟨0, 0⟩,
    ⟨0, 0⟩],
   [⟨24000000000000000, 24000000000000000⟩, ⟨-40069384267237738, -40069384267237673⟩,
    ⟨11999999999999983, 12000000000000032⟩, ⟨-3771236166328262, -3771236166328252⟩, ⟨0, 0⟩,
    ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_pmT_r2_3_wr : WPolyI :=
  [[⟨-20202669, 20202669⟩, ⟨-16940515, 17284991⟩, ⟨-6339899, 6286754⟩, ⟨-1165400, 1215505⟩,
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_pmT_r2_3 : WPolyC3 :=
  ⟨botB1HP_pmT_r2_3_w0, botB1HP_pmT_r2_3_w1, botB1HP_pmT_r2_3_w2, botB1HP_pmT_r2_3_wr⟩

private def botB1HP_pmT_row2 : List WPolyC3 :=
  [botB1HP_pmT_r2_0, botB1HP_pmT_r2_1, botB1HP_pmT_r2_2, botB1HP_pmT_r2_3]

private def botB1HP_pmT_r3_0_w0 : WPolyI :=
  [[⟨-1903386423247, -1903386423240⟩, ⟨33604961149834308, 33604961149835473⟩,
    ⟨-6675785847488561, -6675785847486103⟩, ⟨-17265132475721995, -17265132475720778⟩,
    ⟨5305473392222098, 5305473392222363⟩, ⟨707106781186535, 707106781186562⟩,
    ⟨-222222222222224, -222222222222221⟩],
   [⟨12943335249570664, 12943335249570665⟩, ⟨16175009521392044, 16175009521392184⟩,
    ⟨-9860946784444513, -9860946784444386⟩, ⟨-1414213562373111, -1414213562373082⟩,
    ⟨666666666666666, 666666666666669⟩],
   [⟨4555473392222222, 4555473392222223⟩, ⟨707106781186546, 707106781186550⟩,
    ⟨-666666666666668, -666666666666666⟩],
   [⟨222222222222222, 222222222222223⟩]]

private def botB1HP_pmT_r3_0_w1 : WPolyI :=
  [[⟨242461438388537, 242461438388538⟩, ⟨130598624163906, 130598624163944⟩,
    ⟨-165283531182455, -165283531182434⟩, ⟨-7401050976420, -7401050976418⟩,
    ⟨10466666666666, 10466666666667⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨141297420071333, 141297420071334⟩, ⟨7401050976418, 7401050976421⟩,
    ⟨-20933333333334, -20933333333333⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨10466666666666, 10466666666667⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_pmT_r3_0_w2 : WPolyI :=
  [[⟨-7720661144204440, -7720661144204438⟩, ⟨-4159249950604503, -4159249950604407⟩,
    ⟨5263642398888851, 5263642398888932⟩, ⟨235702260395508, 235702260395524⟩,
    ⟨-333333333333335, -333333333333333⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-4499753510000000, -4499753510000000⟩, ⟨-235702260395518, -235702260395513⟩,
    ⟨666666666666666, 666666666666668⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-333333333333334, -333333333333333⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_pmT_r3_0_wr : WPolyI :=
  [[⟨-2497247, 2553341⟩, ⟨-919207, 916075⟩, ⟨-214873, 206016⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-206016, 214874⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_pmT_r3_0 : WPolyC3 :=
  ⟨botB1HP_pmT_r3_0_w0, botB1HP_pmT_r3_0_w1, botB1HP_pmT_r3_0_w2, botB1HP_pmT_r3_0_wr⟩

private def botB1HP_pmT_r3_1_w0 : WPolyI :=
  [[⟨1615858636414, 1615858636480⟩, ⟨-59216306557955533, -59216306557928486⟩,
    ⟨321480569341067305, 321480569341129933⟩, ⟨9463024088267712, 9463024088304272⟩,
    ⟨-106166173686671762, -106166173686661839⟩, ⟨18541678758112585, 18541678758113991⟩,
    ⟨3333333333333263, 3333333333333416⟩, ⟨-628539361054713, -628539361054707⟩],
   [⟨-80996138343585775, -80996138343585772⟩, ⟨25028605916882943, 25028605916885771⟩,
    ⟨132415845033331876, 132415845033334938⟩, ⟨-34962037172667376, -34962037172666417⟩,
    ⟨-8000000000000078, -7999999999999942⟩, ⟨1885618083164126, 1885618083164134⟩],
   [⟨-29333004680000002, -29333004679999999⟩, ⟨16420358414553585, 16420358414553646⟩,
    ⟨5999999999999985, 6000000000000022⟩, ⟨-1885618083164131, -1885618083164126⟩],
   [⟨-1333333333333335, -1333333333333332⟩, ⟨628539361054708, 628539361054710⟩]]

private def botB1HP_pmT_r3_1_w1 : WPolyI :=
  [[⟨-205839284587113, -205839284587110⟩, ⟨1850643521460170, 1850643521460868⟩,
    ⟨1148277975626698, 1148277975627081⟩, ⟨-696925003139279, -696925003139232⟩,
    ⟨-62800000000004, -62799999999995⟩, ⟨29604203905676, 29604203905678⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-491928173476002, -491928173475999⟩, ⟨629082035855397, 629082035855426⟩,
    ⟨104666666666662, 104666666666672⟩, ⟨-59208407811354, -59208407811353⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-41866666666668, -41866666666665⟩, ⟨29604203905676, 29604203905677⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_pmT_r3_1_w2 : WPolyI :=
  [[⟨6555062575555553, 6555062575555558⟩, ⟨-58932482347110727, -58932482347108699⟩,
    ⟨-36569197954445476, -36569197954443456⟩, ⟨22194599008242165, 22194599008242740⟩,
    ⟨1999999999999964, 2000000000000041⟩, ⟨-942809041582067, -942809041582063⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨15666173686666666, 15666173686666667⟩, ⟨-20033994954616914, -20033994954616837⟩,
    ⟨-3333333333333356, -3333333333333314⟩, ⟨1885618083164126, 1885618083164132⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨1333333333333332, 1333333333333335⟩, ⟨-942809041582064, -942809041582063⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_pmT_r3_1_wr : WPolyI :=
  [[⟨-26945570, 26927855⟩, ⟨-17493067, 17773860⟩, ⟨-4134309, 4143166⟩, ⟨-607753, 582700⟩, ⟨0, 0⟩,
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-1271526, 1253810⟩, ⟨-582700, 607753⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_pmT_r3_1 : WPolyC3 :=
  ⟨botB1HP_pmT_r3_1_w0, botB1HP_pmT_r3_1_w1, botB1HP_pmT_r3_1_w2, botB1HP_pmT_r3_1_wr⟩

private def botB1HP_pmT_row3 : List WPolyC3 :=
  [botB1HP_pmT_r3_0, botB1HP_pmT_r3_1]

private def botB1HP_pmT : List (List WPolyC3) :=
  [botB1HP_rtayC3, botB1HP_pmT_row1, botB1HP_pmT_row2, botB1HP_pmT_row3]

private def botB1HP_st_0_w0 : WPolyI :=
  [[⟨1000000000000000, 1000000000000000⟩]]

private def botB1HP_st_0_w1 : WPolyI :=
  [[⟨0, 0⟩]]

private def botB1HP_st_0_w2 : WPolyI :=
  [[⟨0, 0⟩]]

private def botB1HP_st_0_wr : WPolyI :=
  [[⟨0, 0⟩]]

private def botB1HP_st_0 : WPolyC3 :=
  ⟨botB1HP_st_0_w0, botB1HP_st_0_w1, botB1HP_st_0_w2, botB1HP_st_0_wr⟩

private def botB1HP_st_1_w0 : WPolyI :=
  [[⟨-31400000000000, -31400000000000⟩, ⟨2828427124746190, 2828427124746192⟩]]

private def botB1HP_st_1_w1 : WPolyI :=
  [[⟨2000000000000000, 2000000000000000⟩, ⟨0, 0⟩]]

private def botB1HP_st_1_w2 : WPolyI :=
  [[⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_st_1_wr : WPolyI :=
  [[⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_st_1 : WPolyC3 :=
  ⟨botB1HP_st_1_w0, botB1HP_st_1_w1, botB1HP_st_1_w2, botB1HP_st_1_wr⟩

private def botB1HP_st_2_w0 : WPolyI :=
  [[⟨-30907020000000, -30907020000000⟩, ⟨-1503026174090127, -1503026174090125⟩,
    ⟨3999999999999999, 4000000000000006⟩],
   [⟨0, 0⟩]]

private def botB1HP_st_2_w1 : WPolyI :=
  [[⟨1937200000000000, 1937200000000000⟩, ⟨5656854249492380, 5656854249492384⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_st_2_w2 : WPolyI :=
  [[⟨2000000000000000, 2000000000000000⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_st_2_wr : WPolyI :=
  [[⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_st_2 : WPolyC3 :=
  ⟨botB1HP_st_2_w0, botB1HP_st_2_w1, botB1HP_st_2_w2, botB1HP_st_2_wr⟩

private def botB1HP_st_3_w0 : WPolyI :=
  [[⟨-40885866524000, -40885866524000⟩, ⟨3256819697682662, 3256819697682668⟩,
    ⟨-4125600000000007, -4125599999999998⟩, ⟨3771236166328252, 3771236166328262⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_st_3_w1 : WPolyI :=
  [[⟨2542052626666664, 2542052626666672⟩, ⟨2650801901312127, 2650801901312134⟩,
    ⟨7999999999999998, 8000000000000012⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_st_3_w2 : WPolyI :=
  [[⟨3937200000000000, 3937200000000000⟩, ⟨5656854249492380, 5656854249492384⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_st_3_wr : WPolyI :=
  [[⟨-26244000, 26244000⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_st_3 : WPolyC3 :=
  ⟨botB1HP_st_3_w0, botB1HP_st_3_w1, botB1HP_st_3_w2, botB1HP_st_3_wr⟩

private def botB1HP_st_4_w0 : WPolyI :=
  [[⟨-61007845733792, -61007845733776⟩, ⟨-3357528796048033, -3357528796048027⟩,
    ⟨10335305253333330, 10335305253333350⟩, ⟨-5775271065115100, -5775271065115086⟩,
    ⟨2666666666666666, 2666666666666675⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_st_4_w1 : WPolyI :=
  [[⟨3772680893618656, 3772680893618672⟩, ⟨11050059379841572, 11050059379841610⟩,
    ⟨-251200000000014, -251199999999986⟩, ⟨7542472332656504, 7542472332656524⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_st_4_w2 : WPolyI :=
  [[⟨7145919293333328, 7145919293333344⟩, ⟨8307656150804507, 8307656150804518⟩,
    ⟨7999999999999998, 8000000000000012⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_st_4_wr : WPolyI :=
  [[⟨-77943376, 77943376⟩, ⟨-74229242, 74229242⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_st_4 : WPolyC3 :=
  ⟨botB1HP_st_4_w0, botB1HP_st_4_w1, botB1HP_st_4_w2, botB1HP_st_4_wr⟩

private def botB1HP_st_5_w0 : WPolyI :=
  [[⟨-97229423902880, -97229423902848⟩, ⟨7449233885464292, 7449233885464347⟩,
    ⟨-14031048719429356, -14031048719429329⟩, ⟨16088821258711703, 16088821258711742⟩,
    ⟨-5417066666666682, -5417066666666665⟩, ⟨1508494466531301, 1508494466531307⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_st_5_w1 : WPolyI :=
  [[⟨5988193855484416, 5988193855484448⟩, ⟨7104220504680312, 7104220504680394⟩,
    ⟨23086077173333305, 23086077173333402⟩, ⟨-4008069797573695, -4008069797573648⟩,
    ⟨5333333333333332, 5333333333333350⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_st_5_w2 : WPolyI :=
  [[⟨12897666853618656, 12897666853618688⟩, ⟨21243333613810198, 21243333613810270⟩,
    ⟨7748799999999984, 7748800000000026⟩, ⟨7542472332656504, 7542472332656524⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_st_5_wr : WPolyI :=
  [[⟨-180565344, 180565344⟩, ⟨-257571780, 257571780⟩, ⟨-104976001, 104976001⟩, ⟨0, 0⟩, ⟨0, 0⟩,
    ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_st_5 : WPolyC3 :=
  ⟨botB1HP_st_5_w0, botB1HP_st_5_w1, botB1HP_st_5_w2, botB1HP_st_5_wr⟩

private def botB1HP_st_6_w0 : WPolyI :=
  [[⟨-161540205853056, -161540205852928⟩, ⟨-9360633224100167, -9360633224100041⟩,
    ⟨31373717320938604, 31373717320938720⟩, ⟨-26881278381795169, -26881278381795106⟩,
    ⟨16529492391111106, 16529492391111159⟩, ⟨-3818602892577351, -3818602892577334⟩,
    ⟨711111111111110, 711111111111115⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_st_6_w1 : WPolyI :=
  [[⟨9916575069996032, 9916575069996096⟩, ⟨28958091608001384, 28958091608001570⟩,
    ⟨-2393086932192126, -2393086932191910⟩, ⟨30683730164068539, 30683730164068693⟩,
    ⟨-5500800000000031, -5500799999999981⟩, ⟨3016988933062602, 3016988933062614⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_st_6_w2 : WPolyI :=
  [[⟨23424678251325312, 23424678251325376⟩, ⟨33002390918589482, 33002390918589649⟩,
    ⟨33501543839999944, 33501543840000119⟩, ⟨3534402535082809, 3534402535082876⟩,
    ⟨5333333333333332, 5333333333333350⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_st_6_wr : WPolyI :=
  [[⟨-384781376, 384781376⟩, ⟨-707545279, 707545279⟩, ⟨-416749506, 416749506⟩,
    ⟨-98972322, 98972322⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_st_6 : WPolyC3 :=
  ⟨botB1HP_st_6_w0, botB1HP_st_6_w1, botB1HP_st_6_w2, botB1HP_st_6_wr⟩

private def botB1HP_st_7_w0 : WPolyI :=
  [[⟨-276201443967488, -276201443967360⟩, ⟨20741861093831731, 20741861093832214⟩,
    ⟨-47495859882313374, -47495859882313105⟩, ⟨62025896286033953, 62025896286034157⟩,
    ⟨-32460547092952980, -32460547092952881⟩, ⟨12642580968069909, 12642580968069958⟩,
    ⟨-2155662222222233, -2155662222222220⟩, ⟨287332279339295, 287332279339297⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_st_7_w1 : WPolyI :=
  [[⟨16909205710149760, 16909205710149888⟩, ⟨20801591807113445, 20801591807113825⟩,
    ⟨71343751211907317, 71343751211907834⟩, ⟨-21900692421160916, -21900692421160551⟩,
    ⟨29335962559999955, 29335962560000130⟩, ⟨-4620216852092098, -4620216852092056⟩,
    ⟨1422222222222220, 1422222222222230⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_st_7_w2 : WPolyI :=
  [[⟨42884822036972032, 42884822036972160⟩, ⟨74199262020137037, 74199262020137424⟩,
    ⟨36358056907807814, 36358056907808254⟩, ⟨36732290143370173, 36732290143370430⟩,
    ⟨-167466666666699, -167466666666631⟩, ⟨3016988933062602, 3016988933062614⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_st_7_wr : WPolyI :=
  [[⟨-789929728, 789929728⟩, ⟨-1684391956, 1684391956⟩, ⟨-1305222883, 1305222883⟩,
    ⟨-442401362, 442401362⟩, ⟨-69984001, 69984001⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_st_7 : WPolyC3 :=
  ⟨botB1HP_st_7_w0, botB1HP_st_7_w1, botB1HP_st_7_w2, botB1HP_st_7_wr⟩

private def botB1HP_stripC3 : List WPolyC3 :=
  [botB1HP_st_0, botB1HP_st_1, botB1HP_st_2, botB1HP_st_3, botB1HP_st_4, botB1HP_st_5,
   botB1HP_st_6, botB1HP_st_7]

private def botB1HP_ddT_r1_0_w0 : WPolyI :=
  [[⟨-30907020000000, -30907020000000⟩, ⟨4949747468305832, 4949747468305837⟩,
    ⟨-2000000000000003, -1999999999999999⟩],
   [⟨2000000000000000, 2000000000000000⟩]]

private def botB1HP_ddT_r1_0_w1 : WPolyI :=
  [[⟨1937200000000000, 1937200000000000⟩, ⟨-2, 2⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_ddT_r1_0_w2 : WPolyI :=
  [[⟨2000000000000000, 2000000000000000⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_ddT_r1_0_wr : WPolyI :=
  [[⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_ddT_r1_0 : WPolyC3 :=
  ⟨botB1HP_ddT_r1_0_w0, botB1HP_ddT_r1_0_w1, botB1HP_ddT_r1_0_w2, botB1HP_ddT_r1_0_wr⟩

private def botB1HP_ddT_r1_1_w0 : WPolyI :=
  [[⟨-123643559572000, -123643559572000⟩, ⟨-949947105404445, -949947105404405⟩,
    ⟨18062799999999986, 18062800000000036⟩, ⟨-5656854249492393, -5656854249492378⟩],
   [⟨-4062800000000000, -4062800000000000⟩, ⟨5656854249492380, 5656854249492384⟩]]

private def botB1HP_ddT_r1_1_w1 : WPolyI :=
  [[⟨7751757879999992, 7751757880000004⟩, ⟨15378723962669965, 15378723962670013⟩,
    ⟨-4000000000000020, -3999999999999985⟩, ⟨0, 0⟩],
   [⟨4000000000000000, 4000000000000000⟩, ⟨0, 0⟩]]

private def botB1HP_ddT_r1_1_w2 : WPolyI :=
  [[⟨7811600000000000, 7811600000000000⟩, ⟨5656854249492374, 5656854249492390⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_ddT_r1_1_wr : WPolyI :=
  [[⟨-157464000, 157464000⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_ddT_r1_1 : WPolyC3 :=
  ⟨botB1HP_ddT_r1_1_w0, botB1HP_ddT_r1_1_w1, botB1HP_ddT_r1_1_w2, botB1HP_ddT_r1_1_wr⟩

private def botB1HP_ddT_r1_2_w0 : WPolyI :=
  [[⟨-367988035258752, -367988035258703⟩, ⟨32443678863268667, 32443678863268871⟩,
    ⟨-25627014040000186, -25627014039999844⟩, ⟨34118750720388301, 34118750720388448⟩,
    ⟨-8000000000000025, -7999999999999998⟩],
   [⟨16063785960000000, 16063785960000000⟩, ⟨-14319760847165022, -14319760847165010⟩,
    ⟨7999999999999998, 8000000000000012⟩],
   [⟨0, 0⟩]]

private def botB1HP_ddT_r1_2_w1 : WPolyI :=
  [[⟨22881369601711948, 22881369601712080⟩, ⟨27360104972456637, 27360104972457015⟩,
    ⟨39874399999999853, 39874400000000196⟩, ⟨-11313708498984816, -11313708498984726⟩, ⟨0, 0⟩],
   [⟨-4125600000000000, -4125600000000000⟩, ⟨11313708498984760, 11313708498984768⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_ddT_r1_2_w2 : WPolyI :=
  [[⟨35252315759999960, 35252315760000032⟩, ⟨29165609139532745, 29165609139532901⟩,
    ⟨3999999999999957, 4000000000000048⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨4000000000000000, 4000000000000000⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_ddT_r1_2_wr : WPolyI :=
  [[⟨-1410078336, 1410184626⟩, ⟨-668063175, 668063175⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_ddT_r1_2 : WPolyC3 :=
  ⟨botB1HP_ddT_r1_2_w0, botB1HP_ddT_r1_2_w1, botB1HP_ddT_r1_2_w2, botB1HP_ddT_r1_2_wr⟩

private def botB1HP_ddT_r1_3_w0 : WPolyI :=
  [[⟨-980089527655206, -980089527654756⟩, ⟨-12433971993630680, -12433971993629549⟩,
    ⟨142272832548092616, 142272832548094234⟩, ⟨-81146241039271591, -81146241039270635⟩,
    ⟨42917866666666600, 42917866666666847⟩, ⟨-7542472332656535, -7542472332656505⟩],
   [⟨-32460543653048000, -32460543653048000⟩, ⟨57780578087664864, 57780578087664916⟩,
    ⟨-24251200000000038, -24251199999999992⟩, ⟨7542472332656504, 7542472332656524⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_ddT_r1_3_w1 : WPolyI :=
  [[⟨60869115111419789, 60869115111420708⟩, ⟨137121721117408234, 137121721117410422⟩,
    ⟨3043726266665530, 3043726266667755⟩, ⟨64229431643202660, 64229431643203491⟩,
    ⟨-16000000000000086, -15999999999999960⟩, ⟨0, 0⟩],
   [⟨29335305253333328, 29335305253333344⟩, ⟨-17325813195345282, -17325813195345252⟩,
    ⟨15999999999999996, 16000000000000024⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_ddT_r1_3_w2 : WPolyI :=
  [[⟨98095237016186325, 98095237016186981⟩, ⟨113334930902782404, 113334930902783647⟩,
    ⟨51371999999999600, 51372000000000464⟩, ⟨-3771236166328352, -3771236166328162⟩, ⟨0, 0⟩,
    ⟨0, 0⟩],
   [⟨-125600000000000, -125600000000000⟩, ⟨11313708498984760, 11313708498984768⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_ddT_r1_3_wr : WPolyI :=
  [[⟨-7848782253, 7848991496⟩, ⟨-5779440621, 5779741254⟩, ⟨-1312200006, 1312200006⟩, ⟨0, 0⟩,
    ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-52488000, 52488000⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_ddT_r1_3 : WPolyC3 :=
  ⟨botB1HP_ddT_r1_3_w0, botB1HP_ddT_r1_3_w1, botB1HP_ddT_r1_3_w2, botB1HP_ddT_r1_3_wr⟩

private def botB1HP_ddT_r1_4_w0 : WPolyI :=
  [[⟨-2438529516644717, -2438529516641529⟩, ⟨175104140829154436, 175104140829160132⟩,
    ⟨-195190604848715168, -195190604848707838⟩, ⟨319605222652995175, 319605222652999747⟩,
    ⟨-132508229226667641, -132508229226666023⟩, ⟨39834813377691995, 39834813377692288⟩,
    ⟨-5333333333333363, -5333333333333325⟩],
   [⟨96551815454628416, 96551815454628448⟩, ⟨-134300423160146946, -134300423160146750⟩,
    ⟨101173010506666636, 101173010506666824⟩, ⟨-26635486795543248, -26635486795543180⟩,
    ⟨5333333333333332, 5333333333333350⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_ddT_r1_4_w1 : WPolyI :=
  [[⟨150691674496047272, 150691674496052001⟩, ⟨219286332155655796, 219286332155666905⟩,
    ⟨354984432379605357, 354984432379616754⟩, ⟨-90631558342286897, -90631558342281644⟩,
    ⟨75001599999999513, 75001600000000684⟩, ⟨-15084944665313100, -15084944665312980⟩, ⟨0, 0⟩],
   [⟨-35627648719429376, -35627648719429312⟩, ⟨102006579146312688, 102006579146312856⟩,
    ⟨-32502400000000076, -32502399999999964⟩, ⟨15084944665313008, 15084944665313048⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_ddT_r1_4_w2 : WPolyI :=
  [[⟨291593454084171081, 291593454084174821⟩, ⟨345361335746089814, 345361335746097196⟩,
    ⟨137007291119997148, 137007291120002927⟩, ⟨63755764380711336, 63755764380713158⟩,
    ⟨-10666666666666799, -10666666666666565⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨30543038586666656, 30543038586666688⟩, ⟨-6012104696360522, -6012104696360484⟩,
    ⟨15999999999999996, 16000000000000024⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_ddT_r1_4_wr : WPolyI :=
  [[⟨-36838381059, 36839185988⟩, ⟨-33063006205, 33063447716⟩, ⟨-11187116778, 11187541938⟩,
    ⟨-1633043313, 1633043313⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-260862752, 260862752⟩, ⟨-148458484, 148458484⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_ddT_r1_4 : WPolyC3 :=
  ⟨botB1HP_ddT_r1_4_w0, botB1HP_ddT_r1_4_w1, botB1HP_ddT_r1_4_w2, botB1HP_ddT_r1_4_wr⟩

private def botB1HP_ddT_r1_5_w0 : WPolyI :=
  [[⟨-5846676497383400, -5846676497368072⟩, ⟨-91333864394067502, -91333864394038849⟩,
    ⟨858318621629186935, 858318621629218699⟩, ⟨-654669399322198758, -654669399322178357⟩,
    ⟨470967375359996605, 470967375360004628⟩, ⟨-144363858609925362, -144363858609923435⟩,
    ⟨28967466666666558, 28967466666666891⟩, ⟨-3016988933062619, -3016988933062597⟩],
   [⟨-194629976689254656, -194629976689254528⟩, ⟨400063539664561364, 400063539664562170⟩,
    ⟨-263412918452192528, -263412918452191802⟩, ⟨115618505439135782, 115618505439136076⟩,
    ⟨-21500800000000064, -21500799999999994⟩, ⟨3016988933062602, 3016988933062614⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_ddT_r1_5_w1 : WPolyI :=
  [[⟨360954466813779707, 360954466813800793⟩, ⟨853593882467387288, 853593882467437563⟩,
    ⟨94519432839640101, 94519432839692849⟩, ⟨619579350492987926, 619579350493014667⟩,
    ⟨-190009600000004054, -190009599999996476⟩, ⟨67506937570635089, 67506937570636281⟩,
    ⟨-10666666666666755, -10666666666666620⟩, ⟨0, 0⟩],
   [⟨167568106163160768, 167568106163161024⟩, ⟨-168598302072768136, -168598302072767452⟩,
    ⟨175176954346666522, 175176954346667052⟩, ⟨-38186028925773486, -38186028925773312⟩,
    ⟨10666666666666664, 10666666666666700⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_ddT_r1_5_w2 : WPolyI :=
  [[⟨719198531837577990, 719198531837595246⟩, ⟨960363790874170043, 960363790874206623⟩,
    ⟨593826098597494114, 593826098597525173⟩, ⟨53743271216020319, 53743271216032272⟩,
    ⟨63999999999998930, 64000000000001239⟩, ⟨-12067955732250534, -12067955732250330⟩, ⟨0, 0⟩,
    ⟨0, 0⟩],
   [⟨-3793143466096064, -3793143466095936⟩, ⟨99765710616280404, 99765710616280656⟩,
    ⟨-16502400000000080, -16502399999999940⟩, ⟨15084944665313008, 15084944665313048⟩, ⟨0, 0⟩,
    ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_ddT_r1_5_wr : WPolyI :=
  [[⟨-156936972449, 156938494869⟩, ⟨-161035206770, 161037538277⟩, ⟨-66524999472, 66525411282⟩,
    ⟨-14045961744, 14046362589⟩, ⟨-1469664011, 1469664011⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-1092808192, 1092808192⟩, ⟨-812060528, 812060528⟩, ⟨-209952002, 209952002⟩, ⟨0, 0⟩, ⟨0, 0⟩,
    ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_ddT_r1_5 : WPolyC3 :=
  ⟨botB1HP_ddT_r1_5_w0, botB1HP_ddT_r1_5_w1, botB1HP_ddT_r1_5_w2, botB1HP_ddT_r1_5_wr⟩

private def botB1HP_ddT_row1 : List WPolyC3 :=
  [botB1HP_ddT_r1_0, botB1HP_ddT_r1_1, botB1HP_ddT_r1_2, botB1HP_ddT_r1_3, botB1HP_ddT_r1_4,
   botB1HP_ddT_r1_5]

private def botB1HP_ddT_r2_0_w0 : WPolyI :=
  [[⟨-60473763814683, -60473763814675⟩, ⟨11379431592351214, 11379431592351292⟩,
    ⟨-3062692980000053, -3062692979999950⟩, ⟨-3535533905932757, -3535533905932725⟩,
    ⟨999999999999999, 1000000000000004⟩],
   [⟨4437692980000000, 4437692980000000⟩, ⟨3535533905932735, 3535533905932743⟩,
    ⟨-2000000000000003, -1999999999999999⟩],
   [⟨1000000000000000, 1000000000000000⟩]]

private def botB1HP_ddT_r2_0_w1 : WPolyI :=
  [[⟨3704642400427985, 3704642400428012⟩, ⟨9877291783682349, 9877291783682475⟩,
    ⟨-3937200000000049, -3937199999999955⟩, ⟨-8, 8⟩, ⟨0, 0⟩],
   [⟨3937200000000000, 3937200000000000⟩, ⟨-2, 2⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_ddT_r2_0_w2 : WPolyI :=
  [[⟨9313078939999994, 9313078940000006⟩, ⟨707106781186520, 707106781186575⟩,
    ⟨-2000000000000012, -1999999999999990⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨2000000000000000, 2000000000000000⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_ddT_r2_0_wr : WPolyI :=
  [[⟨-439936705, 439949992⟩, ⟨-111343863, 111343863⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_ddT_r2_0 : WPolyC3 :=
  ⟨botB1HP_ddT_r2_0_w0, botB1HP_ddT_r2_0_w1, botB1HP_ddT_r2_0_w2, botB1HP_ddT_r2_0_wr⟩

private def botB1HP_ddT_r2_1_w0 : WPolyI :=
  [[⟨-489994688219110, -489994688218826⟩, ⟨-12394047639900565, -12394047639899273⟩,
    ⟨80157661539571106, 80157661539572989⟩, ⟨-10672908478315519, -10672908478314691⟩,
    ⟨-14031400000000097, -14031399999999940⟩, ⟨2828427124746189, 2828427124746201⟩],
   [⟨-19264943559572000, -19264943559572000⟩, ⟨14561995774841057, 14561995774841163⟩,
    ⟨18062799999999971, 18062800000000050⟩, ⟨-5656854249492393, -5656854249492378⟩],
   [⟨-4031400000000000, -4031400000000000⟩, ⟨2828427124746190, 2828427124746192⟩]]

private def botB1HP_ddT_r2_1_w1 : WPolyI :=
  [[⟨30430212062708801, 30430212062709578⟩, ⟨70688933553966706, 70688933553969138⟩,
    ⟨13935442119998866, 13935442120001171⟩, ⟨-18207151087416513, -18207151087415870⟩,
    ⟨1999999999999972, 2000000000000034⟩, ⟨0, 0⟩],
   [⟨16751757879999992, 16751757880000004⟩, ⟨18207151087416141, 18207151087416219⟩,
    ⟨-4000000000000020, -3999999999999985⟩, ⟨0, 0⟩],
   [⟨2000000000000000, 2000000000000000⟩, ⟨0, 0⟩]]

private def botB1HP_ddT_r2_1_w2 : WPolyI :=
  [[⟨48992369882139750, 48992369882140266⟩, ⟨59508774345777793, 59508774345779159⟩,
    ⟨-5811600000000425, -5811599999999584⟩, ⟨-5656854249492446, -5656854249492325⟩, ⟨0, 0⟩,
    ⟨0, 0⟩],
   [⟨7811600000000000, 7811600000000000⟩, ⟨5656854249492374, 5656854249492390⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_ddT_r2_1_wr : WPolyI :=
  [[⟨-8790926600, 8790924656⟩, ⟨-4417740372, 4417702793⟩, ⟨-551124003, 551124003⟩, ⟨0, 0⟩, ⟨0, 0⟩,
    ⟨0, 0⟩],
   [⟨-157464000, 157464000⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_ddT_r2_1 : WPolyC3 :=
  ⟨botB1HP_ddT_r2_1_w0, botB1HP_ddT_r2_1_w1, botB1HP_ddT_r2_1_w2, botB1HP_ddT_r2_1_wr⟩

private def botB1HP_ddT_r2_2_w0 : WPolyI :=
  [[⟨-2429551351122242, -2429551351117177⟩, ⟨302956300911044991, 302956300911058711⟩,
    ⟨-225067662851653828, -225067662851634315⟩, ⟨162021484841220551, 162021484841230863⟩,
    ⟨7157921059998650, 7157921060001338⟩, ⟨-26958870296806053, -26958870296805708⟩,
    ⟨3999999999999993, 4000000000000023⟩],
   [⟨133715703734313248, 133715703734313297⟩, ⟨-37253139624741949, -37253139624741100⟩,
    ⟨-21752614040000405, -21752614039999617⟩, ⟨39775604969880649, 39775604969880871⟩,
    ⟨-8000000000000025, -7999999999999998⟩],
   [⟨20094692980000000, 20094692980000000⟩, ⟨-12816734673074895, -12816734673074885⟩,
    ⟨3999999999999999, 4000000000000006⟩],
   [⟨0, 0⟩]]

private def botB1HP_ddT_r2_2_w1 : WPolyI :=
  [[⟨149551715647367112, 149551715647377616⟩, ⟨255850955667302922, 255850955667330638⟩,
    ⟨214095965759985945, 214095965760014098⟩, ⟨-5617419979113137, -5617419979102643⟩,
    ⟨-41811600000000917, -41811599999999197⟩, ⟨5656854249492333, 5656854249492447⟩, ⟨0, 0⟩],
   [⟨17219011721711920, 17219011721712112⟩, ⟨52904761706889186, 52904761706889966⟩,
    ⟨47874399999999774, 47874400000000285⟩, ⟨-11313708498984816, -11313708498984726⟩, ⟨0, 0⟩],
   [⟨-6062800000000000, -6062800000000000⟩, ⟨5656854249492380, 5656854249492384⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_ddT_r2_2_w2 : WPolyI :=
  [[⟨327542304541975588, 327542304541983792⟩, ⟨264647779859014434, 264647779859032504⟩,
    ⟨76373199999993382, 76373200000006750⟩, ⟨-23508754890042094, -23508754890038818⟩,
    ⟨-6000000000000147, -5999999999999870⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨56440715759999960, 56440715760000032⟩, ⟨26337182014786519, 26337182014786745⟩,
    ⟨3999999999999957, 4000000000000048⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨2000000000000000, 2000000000000000⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_ddT_r2_2_wr : WPolyI :=
  [[⟨-96146919331, 96147921699⟩, ⟨-65870769452, 65870710152⟩, ⟨-15217039745, 15216774020⟩,
    ⟨-1336126347, 1336126347⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-1768080613, 1768186903⟩, ⟨-668063175, 668063175⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_ddT_r2_2 : WPolyC3 :=
  ⟨botB1HP_ddT_r2_2_w0, botB1HP_ddT_r2_2_w1, botB1HP_ddT_r2_2_w2, botB1HP_ddT_r2_2_wr⟩

private def botB1HP_ddT_r2_3_w0 : WPolyI :=
  [[⟨-9749033272168670, -9749033272114021⟩, ⟨-307762519856162426, -307762519856043246⟩,
    ⟨1764263092993375482, 1764263092993531274⟩, ⟨-719034902583590455, -719034902583500013⟩,
    ⟨107180915878416478, 107180915878445158⟩, ⟨60388245664506384, 60388245664511470⟩,
    ⟨-33458933333333733, -33458933333333067⟩, ⟨3771236166328246, 3771236166328274⟩],
   [⟨-393281646336007000, -393281646336006356⟩, ⟨473940360496709095, 473940360496714871⟩,
    ⟨109606165881423947, 109606165881429519⟩, ⟨-121040262824775575, -121040262824773587⟩,
    ⟨53584533333333228, 53584533333333583⟩, ⟨-7542472332656535, -7542472332656505⟩],
   [⟨-64545257786524000, -64545257786524000⟩, ⟨65837466888966962, 65837466888967016⟩,
    ⟨-20125600000000031, -20125599999999994⟩, ⟨3771236166328252, 3771236166328262⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_ddT_r2_3_w1 : WPolyI :=
  [[⟨602192239793441488, 602192239793538625⟩, ⟨1536065741448214104, 1536065741448453171⟩,
    ⟨194723878729908598, 194723878730156909⟩, ⟨283106473417060121, 283106473417168705⟩,
    ⟨10412621106654677, 10412621106678694⟩, ⟨-63108997378188376, -63108997378185616⟩,
    ⟨7999999999999912, 8000000000000119⟩, ⟨0, 0⟩],
   [⟨334843599342469997, 334843599342471800⟩, ⟨98477343143620595, 98477343143626437⟩,
    ⟨3043726266664435, 3043726266668851⟩, ⟨83085612474843770, 83085612474844951⟩,
    ⟨-16000000000000086, -15999999999999960⟩, ⟨0, 0⟩],
   [⟨34793252626666664, 34793252626666672⟩, ⟨-19976615096657409, -19976615096657386⟩,
    ⟨7999999999999998, 8000000000000012⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_ddT_r2_3_w2 : WPolyI :=
  [[⟨1177703130213067151, 1177703130213148084⟩, ⟨1544541822160344097, 1544541822160516036⟩,
    ⟨472524180192304537, 472524180192443062⟩, ⟨-612384189870653, -612384189826326⟩,
    ⟨-44642533333336640, -44642533333330157⟩, ⟨-1885618083164322, -1885618083163938⟩, ⟨0, 0⟩,
    ⟨0, 0⟩],
   [⟨98384482669519525, 98384482669520461⟩, ⟨173353588804471176, 173353588804473323⟩,
    ⟨51371999999999432, 51372000000000632⟩, ⟨-3771236166328352, -3771236166328162⟩, ⟨0, 0⟩,
    ⟨0, 0⟩],
   [⟨-4062800000000000, -4062800000000000⟩, ⟨5656854249492380, 5656854249492384⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_ddT_r2_3_wr : WPolyI :=
  [[⟨-782077353084, 782079618732⟩, ⟨-643184488500, 643187424405⟩, ⟨-200962055680, 200962005352⟩,
    ⟨-30427112095, 30426560933⟩, ⟨-2125764014, 2125764014⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-12811095733, 12811092396⟩, ⟨-7407911419, 7408212052⟩, ⟨-1312200006, 1312200006⟩, ⟨0, 0⟩,
    ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-26244000, 26244000⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_ddT_r2_3 : WPolyC3 :=
  ⟨botB1HP_ddT_r2_3_w0, botB1HP_ddT_r2_3_w1, botB1HP_ddT_r2_3_w2, botB1HP_ddT_r2_3_wr⟩

private def botB1HP_ddT_row2 : List WPolyC3 :=
  [botB1HP_ddT_r2_0, botB1HP_ddT_r2_1, botB1HP_ddT_r2_2, botB1HP_ddT_r2_3]

private def botB1HP_ddT_r3_0_w0 : WPolyI :=
  [[⟨-159686208529308, -159686208528813⟩, ⟨32937244577578781, 32937244577580696⟩,
    ⟨-6457416826212027, -6457416826209300⟩, ⟨-17154058612825555, -17154058612824314⟩,
    ⟨5274319882222096, 5274319882222365⟩, ⟨707106781186535, 707106781186562⟩,
    ⟨-222222222222224, -222222222222221⟩],
   [⟨12681472845377322, 12681472845377328⟩, ⟨16063935658495581, 16063935658495746⟩,
    ⟨-9798639764444516, -9798639764444383⟩, ⟨-1414213562373111, -1414213562373082⟩,
    ⟨666666666666666, 666666666666669⟩],
   [⟨4524319882222222, 4524319882222223⟩, ⟨707106781186546, 707106781186550⟩,
    ⟨-666666666666668, -666666666666666⟩],
   [⟨222222222222222, 222222222222223⟩]]

private def botB1HP_ddT_r3_0_w1 : WPolyI :=
  [[⟨9681442091929600, 9681442091930842⟩, ⟨42322043225655037, 42322043225658941⟩,
    ⟨-13733975338065030, -13733975338061199⟩, ⟨-7085869913818926, -7085869913817718⟩,
    ⟨1979066666666589, 1979066666666750⟩, ⟨-4, 4⟩, ⟨0, 0⟩],
   [⟨16500547560285320, 16500547560285345⟩, ⟨7085869913818235, 7085869913818399⟩,
    ⟨-3958133333333379, -3958133333333292⟩, ⟨-6, 6⟩, ⟨0, 0⟩],
   [⟨1979066666666666, 1979066666666667⟩, ⟨-1, 1⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_ddT_r3_0_w2 : WPolyI :=
  [[⟨30813878282441680, 30813878282442650⟩, ⟨17363793935457668, 17363793935460276⟩,
    ⟨-16340363737778688, -16340363737776884⟩, ⟨471404520790852, 471404520791212⟩,
    ⟨666666666666656, 666666666666680⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨15812585959999996, 15812585960000004⟩, ⟨-471404520791058, -471404520791006⟩,
    ⟨-1333333333333342, -1333333333333326⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨666666666666666, 666666666666667⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_ddT_r3_0_wr : WPolyI :=
  [[⟨-13251374394, 13251444800⟩, ⟨-7120520837, 7120538800⟩, ⟨-1272557361, 1272560313⟩,
    ⟨-86600782, 86600782⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-387538153, 387547010⟩, ⟨-74229242, 74229242⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_ddT_r3_0 : WPolyC3 :=
  ⟨botB1HP_ddT_r3_0_w0, botB1HP_ddT_r3_0_w1, botB1HP_ddT_r3_0_w2, botB1HP_ddT_r3_0_wr⟩

private def botB1HP_ddT_r3_1_w0 : WPolyI :=
  [[⟨-1948838005147448, -1948838005128360⟩, ⟨-64181574518711109, -64181574518659158⟩,
    ⟨319442877842100275, 319442877842172260⟩, ⟨11124571771800641, 11124571771838348⟩,
    ⟨-106018280310973651, -106018280310963508⟩, ⟨18431360172468252, 18431360172469705⟩,
    ⟨3340311111111038, 3340311111111196⟩, ⟨-628539361054713, -628539361054707⟩],
   [⟨-82114215671289897, -82114215671289648⟩, ⟨23278270230126546, 23278270230130050⟩,
    ⟨132410672608602004, 132410672608605260⟩, ⟨-34741400001378764, -34741400001377791⟩,
    ⟨-8020933333333412, -8020933333333275⟩, ⟨1885618083164126, 1885618083164134⟩],
   [⟨-29475725630968446, -29475725630968444⟩, ⟨16310039828909272, 16310039828909339⟩,
    ⟨6020933333333318, 6020933333333356⟩, ⟨-1885618083164131, -1885618083164126⟩],
   [⟨-1340311111111113, -1340311111111110⟩, ⟨628539361054708, 628539361054710⟩]]

private def botB1HP_ddT_r3_1_w1 : WPolyI :=
  [[⟨120326150572303070, 120326150572343543⟩, ⟨311718432012388405, 311718432012497931⟩,
    ⟨130319972882251272, 130319972882364389⟩, ⟨-104999216061193989, -104999216061150268⟩,
    ⟨-9513502928892931, -9513502928884877⟩, ⟨7011859404053768, 7011859404054499⟩,
    ⟨-444444444444466, -444444444444424⟩, ⟨0, 0⟩],
   [⟨70061172711265236, 70061172711266108⟩, ⟨110644018068414283, 110644018068418183⟩,
    ⟨485139191109764, 485139191112471⟩, ⟨-14023718808108540, -14023718808107973⟩,
    ⟨1333333333333314, 1333333333333356⟩, ⟨0, 0⟩],
   [⟨9028363737777774, 9028363737777781⟩, ⟨7011859404054105, 7011859404054143⟩,
    ⟨-1333333333333340, -1333333333333328⟩, ⟨0, 0⟩],
   [⟨444444444444444, 444444444444445⟩, ⟨0, 0⟩]]

private def botB1HP_ddT_r3_1_w2 : WPolyI :=
  [[⟨238064498162485391, 238064498162519933⟩, ⟨346041995468145534, 346041995468226051⟩,
    ⟨3464546136319632, 3464546136382495⟩, ⟨-75017610098269881, -75017610098252572⟩,
    ⟨3937199999998988, 3937200000001024⟩, ⟨1885618083164084, 1885618083164176⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨57086285174759778, 57086285174760231⟩, ⟨73524829115755471, 73524829115757020⟩,
    ⟨-6541066666667042, -6541066666666300⟩, ⟨-3771236166328298, -3771236166328216⟩, ⟨0, 0⟩,
    ⟨0, 0⟩],
   [⟨2603866666666666, 2603866666666668⟩, ⟨1885618083164124, 1885618083164130⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_ddT_r3_1_wr : WPolyI :=
  [[⟨-357084822145, 357084677565⟩, ⟨-247372192132, 247372042376⟩, ⟨-61294871504, 61294993968⟩,
    ⟨-7411659005, 7411717461⟩, ⟨-384912003, 384912003⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-9043034005, 9043014996⟩, ⟨-3655761728, 3655736675⟩, ⟨-367416002, 367416002⟩, ⟨0, 0⟩, ⟨0, 0⟩,
    ⟨0, 0⟩],
   [⟨-52488000, 52488000⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_ddT_r3_1 : WPolyC3 :=
  ⟨botB1HP_ddT_r3_1_w0, botB1HP_ddT_r3_1_w1, botB1HP_ddT_r3_1_w2, botB1HP_ddT_r3_1_wr⟩

private def botB1HP_ddT_row3 : List WPolyC3 :=
  [botB1HP_ddT_r3_0, botB1HP_ddT_r3_1]

private def botB1HP_ddT : List (List WPolyC3) :=
  [botB1HP_stripC3, botB1HP_ddT_row1, botB1HP_ddT_row2, botB1HP_ddT_row3]

private def botB1HP_rpT_r0_0_w0 : WPolyI :=
  [[⟨1000000000000000, 1000000000000000⟩]]

private def botB1HP_rpT_r0_0_w1 : WPolyI :=
  [[⟨0, 0⟩]]

private def botB1HP_rpT_r0_0_w2 : WPolyI :=
  [[⟨0, 0⟩]]

private def botB1HP_rpT_r0_0_wr : WPolyI :=
  [[⟨0, 0⟩]]

private def botB1HP_rpT_r0_0 : WPolyC3 :=
  ⟨botB1HP_rpT_r0_0_w0, botB1HP_rpT_r0_0_w1, botB1HP_rpT_r0_0_w2, botB1HP_rpT_r0_0_wr⟩

private def botB1HP_rpT_r0_1_w0 : WPolyI :=
  [[⟨0, 0⟩, ⟨2828427124746190, 2828427124746192⟩]]

private def botB1HP_rpT_r0_1_w1 : WPolyI :=
  [[⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r0_1_w2 : WPolyI :=
  [[⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r0_1_wr : WPolyI :=
  [[⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r0_1 : WPolyC3 :=
  ⟨botB1HP_rpT_r0_1_w0, botB1HP_rpT_r0_1_w1, botB1HP_rpT_r0_1_w2, botB1HP_rpT_r0_1_wr⟩

private def botB1HP_rpT_r0_2_w0 : WPolyI :=
  [[⟨0, 0⟩, ⟨-1414213562373097, -1414213562373094⟩, ⟨3999999999999999, 4000000000000006⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r0_2_w1 : WPolyI :=
  [[⟨0, 0⟩, ⟨-4, 4⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r0_2_w2 : WPolyI :=
  [[⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r0_2_wr : WPolyI :=
  [[⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r0_2 : WPolyC3 :=
  ⟨botB1HP_rpT_r0_2_w0, botB1HP_rpT_r0_2_w1, botB1HP_rpT_r0_2_w2, botB1HP_rpT_r0_2_wr⟩

private def botB1HP_rpT_r0_3_w0 : WPolyI :=
  [[⟨0, 0⟩, ⟨3299831645537219, 3299831645537227⟩, ⟨-4000000000000008, -3999999999999997⟩,
    ⟨3771236166328252, 3771236166328262⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r0_3_w1 : WPolyI :=
  [[⟨-8, 8⟩, ⟨-8, 9⟩, ⟨-14, 14⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r0_3_w2 : WPolyI :=
  [[⟨0, 0⟩, ⟨-8, 8⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r0_3_wr : WPolyI :=
  [[⟨-209952000, 209952000⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r0_3 : WPolyC3 :=
  ⟨botB1HP_rpT_r0_3_w0, botB1HP_rpT_r0_3_w1, botB1HP_rpT_r0_3_w2, botB1HP_rpT_r0_3_wr⟩

private def botB1HP_rpT_r0_4_w0 : WPolyI :=
  [[⟨-12, 23⟩, ⟨-3181980515339468, -3181980515339459⟩, ⟨10333333333333328, 10333333333333352⟩,
    ⟨-5656854249492393, -5656854249492378⟩, ⟨2666666666666666, 2666666666666675⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r0_4_w1 : WPolyI :=
  [[⟨-22, 12⟩, ⟨-44, 43⟩, ⟨-32, 32⟩, ⟨-20, 20⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r0_4_w2 : WPolyI :=
  [[⟨-32, 32⟩, ⟨-25, 23⟩, ⟨-28, 28⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r0_4_wr : WPolyI :=
  [[⟨-631858444, 632071024⟩, ⟨-593833934, 593833934⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r0_4 : WPolyC3 :=
  ⟨botB1HP_rpT_r0_4_w0, botB1HP_rpT_r0_4_w1, botB1HP_rpT_r0_4_w2, botB1HP_rpT_r0_4_wr⟩

private def botB1HP_rpT_r0_5_w0 : WPolyI :=
  [[⟨-46, 24⟩, ⟨7566042558696023, 7566042558696127⟩, ⟨-13666666666666692, -13666666666666659⟩,
    ⟨16027753706895071, 16027753706895113⟩, ⟨-5333333333333349, -5333333333333331⟩,
    ⟨1508494466531301, 1508494466531307⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r0_5_w1 : WPolyI :=
  [[⟨-57, 79⟩, ⟨-110, 74⟩, ⟨-107, 106⟩, ⟨-48, 49⟩, ⟨-18, 18⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r0_5_w2 : WPolyI :=
  [[⟨-67, 67⟩, ⟨-154, 152⟩, ⟨-89, 89⟩, ⟨-40, 40⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r0_5_wr : WPolyI :=
  [[⟨-1477703027, 1478553348⟩, ⟨-1638707075, 1639308342⟩, ⟨-839808004, 839808004⟩, ⟨0, 0⟩, ⟨0, 0⟩,
    ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r0_5 : WPolyC3 :=
  ⟨botB1HP_rpT_r0_5_w0, botB1HP_rpT_r0_5_w1, botB1HP_rpT_r0_5_w2, botB1HP_rpT_r0_5_wr⟩

private def botB1HP_rpT_r0_6_w0 : WPolyI :=
  [[⟨-116, 84⟩, ⟨-8897760329930889, -8897760329930640⟩, ⟨31344444444444392, 31344444444444579⟩,
    ⟨-26398653164297833, -26398653164297766⟩, ⟨16444444444444438, 16444444444444493⟩,
    ⟨-3771236166328269, -3771236166328250⟩, ⟨711111111111110, 711111111111115⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r0_6_w1 : WPolyI :=
  [[⟨-102, 229⟩, ⟨-260, 330⟩, ⟨-259, 215⟩, ⟨-163, 162⟩, ⟨-53, 53⟩, ⟨-12, 12⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r0_6_w2 : WPolyI :=
  [[⟨-202, 236⟩, ⟨-334, 338⟩, ⟨-366, 365⟩, ⟨-137, 136⟩, ⟨-36, 36⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r0_6_wr : WPolyI :=
  [[⟨-3172121090, 3174530332⟩, ⟨-4424848751, 4426953189⟩, ⟨-2127307250, 2128157570⟩,
    ⟨-791778576, 791778576⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r0_6 : WPolyC3 :=
  ⟨botB1HP_rpT_r0_6_w0, botB1HP_rpT_r0_6_w1, botB1HP_rpT_r0_6_w2, botB1HP_rpT_r0_6_wr⟩

private def botB1HP_rpT_r0_7_w0 : WPolyI :=
  [[⟨-113, 157⟩, ⟨21086934367527006, 21086934367527783⟩, ⟨-46366666666667000, -46366666666666525⟩,
    ⟨61691138287519621, 61691138287519894⟩, ⟨-32000000000000094, -31999999999999988⟩,
    ⟨12570787221094173, 12570787221094224⟩, ⟨-2133333333333345, -2133333333333330⟩,
    ⟨287332279339295, 287332279339297⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r0_7_w1 : WPolyI :=
  [[⟨-416, 457⟩, ⟨-543, 834⟩, ⟨-622, 748⟩, ⟨-405, 367⟩, ⟨-184, 183⟩, ⟨-46, 46⟩, ⟨-10, 10⟩,
    ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r0_7_w2 : WPolyI :=
  [[⟨-499, 563⟩, ⟨-947, 1055⟩, ⟨-859, 862⟩, ⟨-529, 528⟩, ⟨-140, 140⟩, ⟨-24, 24⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r0_7_wr : WPolyI :=
  [[⟨-6551073646, 6557025889⟩, ⟨-9677453024, 9683766332⟩, ⟨-6861202686, 6863753650⟩,
    ⟨-2104616829, 2105418518⟩, ⟨-559872004, 559872004⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r0_7 : WPolyC3 :=
  ⟨botB1HP_rpT_r0_7_w0, botB1HP_rpT_r0_7_w1, botB1HP_rpT_r0_7_w2, botB1HP_rpT_r0_7_wr⟩

private def botB1HP_rpT_row0 : List WPolyC3 :=
  [botB1HP_rpT_r0_0, botB1HP_rpT_r0_1, botB1HP_rpT_r0_2, botB1HP_rpT_r0_3, botB1HP_rpT_r0_4,
   botB1HP_rpT_r0_5, botB1HP_rpT_r0_6, botB1HP_rpT_r0_7]

private def botB1HP_rpT_r1_0_w0 : WPolyI :=
  [[⟨492980000000, 492980000000⟩, ⟨4949747468305832, 4949747468305837⟩,
    ⟨-2000000000000003, -1999999999999999⟩],
   [⟨2000000000000000, 2000000000000000⟩]]

private def botB1HP_rpT_r1_0_w1 : WPolyI :=
  [[⟨-62800000000000, -62800000000000⟩, ⟨-2, 2⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r1_0_w2 : WPolyI :=
  [[⟨2000000000000000, 2000000000000000⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r1_0_wr : WPolyI :=
  [[⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r1_0 : WPolyC3 :=
  ⟨botB1HP_rpT_r1_0_w0, botB1HP_rpT_r1_0_w1, botB1HP_rpT_r1_0_w2, botB1HP_rpT_r1_0_wr⟩

private def botB1HP_rpT_r1_1_w0 : WPolyI :=
  [[⟨985960000000, 985960000000⟩, ⟨-705712423182612, -705712423182570⟩,
    ⟨17999999999999985, 18000000000000037⟩, ⟨-5656854249492393, -5656854249492378⟩],
   [⟨-4000000000000000, -4000000000000000⟩, ⟨5656854249492380, 5656854249492384⟩]]

private def botB1HP_rpT_r1_1_w1 : WPolyI :=
  [[⟨-125600000000008, -125599999999996⟩, ⟨-177625223434094, -177625223434030⟩, ⟨-22, 21⟩,
    ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r1_1_w2 : WPolyI :=
  [[⟨4000000000000000, 4000000000000000⟩, ⟨5656854249492370, 5656854249492394⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r1_1_wr : WPolyI :=
  [[⟨-236196000, 236196000⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r1_1 : WPolyC3 :=
  ⟨botB1HP_rpT_r1_1_w0, botB1HP_rpT_r1_1_w1, botB1HP_rpT_r1_1_w2, botB1HP_rpT_r1_1_wr⟩

private def botB1HP_rpT_r1_2_w0 : WPolyI :=
  [[⟨3943839999967, 3943840000018⟩, ⟨32882556862180301, 32882556862180510⟩,
    ⟨-24998028080000189, -24998028079999840⟩, ⟨33941125496954239, 33941125496954388⟩,
    ⟨-8000000000000025, -7999999999999998⟩],
   [⟨16000000000000000, 16000000000000000⟩, ⟨-14142135623730962, -14142135623730949⟩,
    ⟨7999999999999998, 8000000000000012⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r1_2_w1 : WPolyI :=
  [[⟨-502400000000053, -502399999999919⟩, ⟨-266437835151347, -266437835150851⟩,
    ⟨-251200000000235, -251199999999766⟩, ⟨-60, 60⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨-8, 8⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r1_2_w2 : WPolyI :=
  [[⟨15999999999999952, 16000000000000048⟩, ⟨8485281374238430, 8485281374238720⟩,
    ⟨7999999999999921, 8000000000000090⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r1_2_wr : WPolyI :=
  [[⟨-2195776460, 2196095330⟩, ⟨-890750901, 890750901⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r1_2 : WPolyC3 :=
  ⟨botB1HP_rpT_r1_2_w0, botB1HP_rpT_r1_2_w1, botB1HP_rpT_r1_2_w2, botB1HP_rpT_r1_2_wr⟩

private def botB1HP_rpT_r1_3_w0 : WPolyI :=
  [[⟨7887679999855, 7887680000313⟩, ⟨-10241661070173235, -10241661070172089⟩,
    ⟨142335305253332606, 142335305253334244⟩, ⟨-80136909390470668, -80136909390469704⟩,
    ⟨42666666666666599, 42666666666666848⟩, ⟨-7542472332656535, -7542472332656505⟩],
   [⟨-32000000000000000, -32000000000000000⟩, ⟨57511351536505857, 57511351536505911⟩,
    ⟨-24000000000000039, -23999999999999991⟩, ⟨7542472332656504, 7542472332656524⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r1_3_w1 : WPolyI :=
  [[⟨-1004800000000517, -1004799999999489⟩, ⟨-1450605991379508, -1450605991376673⟩,
    ⟨-251200000001592, -251199999998459⟩, ⟨-236833631246007, -236833631244826⟩, ⟨-90, 90⟩,
    ⟨0, 0⟩],
   [⟨-16, 16⟩, ⟨-31, 33⟩, ⟨-28, 28⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r1_3_w2 : WPolyI :=
  [[⟨31999999999999461, 32000000000000459⟩, ⟨46197643037519962, 46197643037522279⟩,
    ⟨7999999999999106, 8000000000000907⟩, ⟨7542472332656314, 7542472332656714⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨-16, 16⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r1_3_wr : WPolyI :=
  [[⟨-12084275715, 12086176161⟩, ⟨-8807889760, 8808791660⟩, ⟨-1679616009, 1679616009⟩, ⟨0, 0⟩,
    ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-419904000, 419904000⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r1_3 : WPolyC3 :=
  ⟨botB1HP_rpT_r1_3_w0, botB1HP_rpT_r1_3_w1, botB1HP_rpT_r1_3_w2, botB1HP_rpT_r1_3_wr⟩

private def botB1HP_rpT_r1_4_w0 : WPolyI :=
  [[⟨23663039998320, 23663040001535⟩, ⟨178651267742551383, 178651267742557218⟩,
    ⟨-189566407686670585, -189566407686663147⟩, ⟨318198981105947014, 318198981105951629⟩,
    ⟨-131332018720000978, -131332018719999349⟩, ⟨39597979746446579, 39597979746446874⟩,
    ⟨-5333333333333363, -5333333333333325⟩],
   [⟨95999999999999976, 96000000000000043⟩, ⟨-132700372602675562, -132700372602675360⟩,
    ⟨100666666666666633, 100666666666666826⟩, ⟨-26398653164297834, -26398653164297765⟩,
    ⟨5333333333333332, 5333333333333350⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r1_4_w1 : WPolyI :=
  [[⟨-3014400000003146, -3014399999997269⟩, ⟨-2346133159532146, -2346133159517789⟩,
    ⟨-2156133333341222, -2156133333325171⟩, ⟨-118416815626583, -118416815618884⟩,
    ⟨-167466666667539, -167466666665794⟩, ⟨-90, 90⟩, ⟨0, 0⟩],
   [⟨-76, 56⟩, ⟨-182, 178⟩, ⟨-118, 118⟩, ⟨-40, 40⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r1_4_w2 : WPolyI :=
  [[⟨95999999999996744, 96000000000002988⟩, ⟨74717616545371336, 74717616545385376⟩,
    ⟨68666666666660516, 68666666666672919⟩, ⟨3771236166326202, 3771236166330316⟩,
    ⟨5333333333333071, 5333333333333611⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-64, 64⟩, ⟨-80, 78⟩, ⟨-56, 56⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r1_4_wr : WPolyI :=
  [[⟨-52430383310, 52440415943⟩, ⟨-47140763137, 47146739676⟩, ⟨-17202910841, 17203761161⟩,
    ⟨-2375335728, 2375335728⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-1178518363, 1178943523⟩, ⟨-1187667865, 1187667865⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r1_4 : WPolyC3 :=
  ⟨botB1HP_rpT_r1_4_w0, botB1HP_rpT_r1_4_w1, botB1HP_rpT_r1_4_w2, botB1HP_rpT_r1_4_wr⟩

private def botB1HP_rpT_r1_5_w0 : WPolyI :=
  [[⟨47326079991898, 47326080007360⟩, ⟨-77623976652540126, -77623976652511042⟩,
    ⟨859969226219985140, 859969226220017585⟩, ⟨-644911327812172716, -644911327812152030⟩,
    ⟨467999999999996568, 468000000000004658⟩, ⟨-143306230662872721, -143306230662870780⟩,
    ⟨28799999999999890, 28800000000000225⟩, ⟨-3016988933062619, -3016988933062597⟩],
   [⟨-192000000000000174, -191999999999999912⟩, ⟨397441151478918513, 397441151478919422⟩,
    ⟨-260666666666667199, -260666666666666461⟩, ⟨115022703073011691, 115022703073011989⟩,
    ⟨-21333333333333398, -21333333333333326⟩, ⟨3016988933062602, 3016988933062614⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r1_5_w1 : WPolyI :=
  [[⟨-6028800000014457, -6028799999985265⟩, ⟨-8838335076073865, -8838335076007072⟩,
    ⟨-2449200000037331, -2449199999963393⟩, ⟨-2190711089039556, -2190711089000213⟩, ⟨-5832, 5785⟩,
    ⟨-94733452499095, -94733452497237⟩, ⟨-105, 106⟩, ⟨0, 0⟩],
   [⟨-283, 368⟩, ⟨-752, 699⟩, ⟨-557, 556⟩, ⟨-176, 178⟩, ⟨-36, 36⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r1_5_w2 : WPolyI :=
  [[⟨191999999999984371, 192000000000015816⟩, ⟨281475639364289282, 281475639364359866⟩,
    ⟨77999999999966177, 78000000000033269⟩, ⟨69767869077058847, 69767869077086662⟩, ⟨-2797, 2800⟩,
    ⟨3016988933062356, 3016988933062860⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-230, 230⟩, ⟨-523, 521⟩, ⟨-288, 287⟩, ⟨-80, 80⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r1_5_wr : WPolyI :=
  [[⟨-207653237456, 207690661598⟩, ⟨-215511330436, 215542130142⟩, ⟨-88090958261, 88099410359⟩,
    ⟨-22736699161, 22736699161⟩, ⟨-2729376014, 2729376014⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-5729187555, 5730037877⟩, ⟨-3927187237, 3928389771⟩, ⟨-1679616005, 1679616005⟩, ⟨0, 0⟩,
    ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r1_5 : WPolyC3 :=
  ⟨botB1HP_rpT_r1_5_w0, botB1HP_rpT_r1_5_w1, botB1HP_rpT_r1_5_w2, botB1HP_rpT_r1_5_wr⟩

private def botB1HP_rpT_row1 : List WPolyC3 :=
  [botB1HP_rpT_r1_0, botB1HP_rpT_r1_1, botB1HP_rpT_r1_2, botB1HP_rpT_r1_3, botB1HP_rpT_r1_4,
   botB1HP_rpT_r1_5]

private def botB1HP_rpT_r2_0_w0 : WPolyI :=
  [[⟨1848735757317, 1848735757325⟩, ⟨11534853662856017, 11534853662856096⟩,
    ⟨-3125492980000054, -3125492979999949⟩, ⟨-3535533905932757, -3535533905932725⟩,
    ⟨999999999999999, 1000000000000004⟩],
   [⟨4500492980000000, 4500492980000000⟩, ⟨3535533905932735, 3535533905932743⟩,
    ⟨-2000000000000003, -1999999999999999⟩],
   [⟨1000000000000000, 1000000000000000⟩]]

private def botB1HP_rpT_r2_0_w1 : WPolyI :=
  [[⟨-235515479572015, -235515479571988⟩, ⟨-22203152929326, -22203152929188⟩,
    ⟨62799999999949, 62800000000051⟩, ⟨-8, 8⟩, ⟨0, 0⟩],
   [⟨-62800000000000, -62800000000000⟩, ⟨-2, 2⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r2_0_w2 : WPolyI :=
  [[⟨7501478939999994, 7501478940000006⟩, ⟨707106781186516, 707106781186579⟩,
    ⟨-2000000000000012, -1999999999999990⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨2000000000000000, 2000000000000000⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r2_0_wr : WPolyI :=
  [[⟨-518668705, 518681992⟩, ⟨-111343863, 111343863⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r2_0 : WPolyC3 :=
  ⟨botB1HP_rpT_r2_0_w0, botB1HP_rpT_r2_0_w1, botB1HP_rpT_r2_0_w2, botB1HP_rpT_r2_0_wr⟩

private def botB1HP_rpT_r2_1_w0 : WPolyI :=
  [[⟨6655473029107, 6655473029395⟩, ⟨-11260973710539356, -11260973710538057⟩,
    ⟨80375492979999102, 80375492980000994⟩, ⟨-10961549466395870, -10961549466395038⟩,
    ⟨-14000000000000098, -13999999999999939⟩, ⟨2828427124746189, 2828427124746201⟩],
   [⟨-19000000000000000, -19000000000000000⟩, ⟨14850636762921404, 14850636762921513⟩,
    ⟨17999999999999970, 18000000000000051⟩, ⟨-5656854249492393, -5656854249492378⟩],
   [⟨-4000000000000000, -4000000000000000⟩, ⟨2828427124746190, 2828427124746192⟩]]

private def botB1HP_rpT_r2_1_w1 : WPolyI :=
  [[⟨-847861918288412, -847861918287615⟩, ⟨-1087998276376347, -1087998276373618⟩,
    ⟨-62800000001318, -62799999998667⟩, ⟨177625223433692, 177625223434431⟩, ⟨-36, 36⟩, ⟨0, 0⟩],
   [⟨-8, 4⟩, ⟨-177625223434114, -177625223434010⟩, ⟨-22, 21⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r2_1_w2 : WPolyI :=
  [[⟨27005915759999717, 27005915760000313⟩, ⟨34652415352151824, 34652415352153601⟩,
    ⟨1999999999999442, 2000000000000559⟩, ⟨-5656854249492462, -5656854249492309⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨5656854249492370, 5656854249492394⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r2_1_wr : WPolyI :=
  [[⟨-10116897060, 10117320765⟩, ⟨-4672361519, 4672323940⟩, ⟨-629856004, 629856004⟩, ⟨0, 0⟩,
    ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-236196000, 236196000⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r2_1 : WPolyC3 :=
  ⟨botB1HP_rpT_r2_1_w0, botB1HP_rpT_r2_1_w1, botB1HP_rpT_r2_1_w2, botB1HP_rpT_r2_1_wr⟩

private def botB1HP_rpT_r2_2_w0 : WPolyI :=
  [[⟨45848355143807, 45848355148890⟩, ⟨307060722941242475, 307060722941256257⟩,
    ⟨-221676900686980590, -221676900686960989⟩, ⟨161928847249718324, 161928847249728674⟩,
    ⟨6498028079998644, 6498028080001342⟩, ⟨-26870057685089023, -26870057685088677⟩,
    ⟨3999999999999993, 4000000000000023⟩],
   [⟨134005915759999967, 134005915760000018⟩, ⟨-36416696410109616, -36416696410108760⟩,
    ⟨-20998028080000408, -20998028079999613⟩, ⟨39597979746446587, 39597979746446811⟩,
    ⟨-8000000000000025, -7999999999999998⟩],
   [⟨20000000000000000, 20000000000000000⟩, ⟨-12727922061357865, -12727922061357854⟩,
    ⟨3999999999999999, 4000000000000006⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r2_2_w1 : WPolyI :=
  [[⟨-5840709591445306, -5840709591434080⟩, ⟨-2764445779653001, -2764445779621500⟩,
    ⟨-1350261918304838, -1350261918271391⟩, ⟨-177625223440364, -177625223427703⟩,
    ⟨251199999998949, 251200000001052⟩, ⟨-69, 69⟩, ⟨0, 0⟩],
   [⟨-753600000000081, -753599999999887⟩, ⟨88812611716487, 88812611717562⟩,
    ⟨-251200000000354, -251199999999645⟩, ⟨-60, 60⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨-4, 4⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r2_2_w2 : WPolyI :=
  [[⟨186029578799994996, 186029578800005212⟩, ⟨88049435016754413, 88049435016779398⟩,
    ⟨43005915759990191, 43005915760009871⟩, ⟨5656854249489932, 5656854249494836⟩,
    ⟨-8000000000000217, -7999999999999806⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨23999999999999952, 24000000000000048⟩, ⟨-2828427124746410, -2828427124745968⟩,
    ⟨7999999999999921, 8000000000000090⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r2_2_wr : WPolyI :=
  [[⟨-106066749179, 106072977349⟩, ⟨-72921007490, 72922224499⟩, ⟨-16332365141, 16331886836⟩,
    ⟨-1558814073, 1558814073⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-2947438737, 2947757607⟩, ⟨-890750901, 890750901⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r2_2 : WPolyC3 :=
  ⟨botB1HP_rpT_r2_2_w0, botB1HP_rpT_r2_2_w1, botB1HP_rpT_r2_2_w2, botB1HP_rpT_r2_2_wr⟩

private def botB1HP_rpT_r2_3_w0 : WPolyI :=
  [[⟨127192728442727, 127192728497575⟩, ⟨-283091309239900831, -283091309239781067⟩,
    ⟨1767468147652343073, 1767468147652499675⟩, ⟨-714589165760017632, -714589165759926776⟩,
    ⟨107335962559985757, 107335962560014544⟩, ⟨59395110475662244, 59395110475667346⟩,
    ⟨-33333333333333734, -33333333333333066⟩, ⟨3771236166328246, 3771236166328274⟩],
   [⟨-388000000000000234, -387999999999999580⟩, ⟨475547669395002518, 475547669395008335⟩,
    ⟨109664694746663929, 109664694746669538⟩, ⟨-119734889136917885, -119734889136915887⟩,
    ⟨53333333333333227, 53333333333333584⟩, ⟨-7542472332656535, -7542472332656505⟩],
   [⟨-64000000000000000, -64000000000000000⟩, ⟨65525228389953397, 65525228389953453⟩,
    ⟨-20000000000000032, -19999999999999993⟩, ⟨3771236166328252, 3771236166328262⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r2_3_w1 : WPolyI :=
  [[⟨-16203390692663033, -16203390692553426⟩, ⟨-21815436924257147, -21815436923980892⟩,
    ⟨-3904252421680939, -3904252421380524⟩, ⟨-148079396717918, -148079396582969⟩,
    ⟨-334933333348551, -334933333318032⟩, ⟨236833631243645, 236833631247185⟩, ⟨-134, 133⟩,
    ⟨0, 0⟩],
   [⟨-1002, 950⟩, ⟨-2338732108552457, -2338732108544311⟩, ⟨251199999996766, 251200000003178⟩,
    ⟨-236833631246267, -236833631244566⟩, ⟨-90, 90⟩, ⟨0, 0⟩],
   [⟨-8, 8⟩, ⟨-24, 25⟩, ⟨-14, 14⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r2_3_w2 : WPolyI :=
  [[⟨516094652159945398, 516094652160053442⟩, ⟨694812588100887412, 694812588101135306⟩,
    ⟨124351080613226054, 124351080613441654⟩, ⟨4719622639890199, 4719622639962096⟩,
    ⟨10666666666661299, 10666666666672057⟩, ⟨-7542472332656838, -7542472332656202⟩, ⟨0, 0⟩,
    ⟨0, 0⟩],
   [⟨-763, 683⟩, ⟨74481914284980831, 74481914284985224⟩, ⟨-8000000000001298, -7999999999998711⟩,
    ⟨7542472332656314, 7542472332656714⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨-8, 8⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r2_3_wr : WPolyI :=
  [[⟨-841161646480, 841199671749⟩, ⟨-691236928852, 691259821966⟩, ⟨-216283961052, 216283701714⟩,
    ⟨-33926122674, 33924970245⟩, ⟨-2466936017, 2466936017⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-20455369500, 20457482526⟩, ⟨-11289996834, 11290898734⟩, ⟨-1679616009, 1679616009⟩, ⟨0, 0⟩,
    ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-209952000, 209952000⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r2_3 : WPolyC3 :=
  ⟨botB1HP_rpT_r2_3_w0, botB1HP_rpT_r2_3_w1, botB1HP_rpT_r2_3_w2, botB1HP_rpT_r2_3_wr⟩

private def botB1HP_rpT_row2 : List WPolyC3 :=
  [botB1HP_rpT_r2_0, botB1HP_rpT_r2_1, botB1HP_rpT_r2_2, botB1HP_rpT_r2_3]

private def botB1HP_rpT_r3_0_w0 : WPolyI :=
  [[⟨5902464412158, 5902464412720⟩, ⟨33607842997095140, 33607842997097059⟩,
    ⟨-6680171345784030, -6680171345781297⟩, ⟨-17265074377471844, -17265074377470601⟩,
    ⟨5305719882222095, 5305719882222366⟩, ⟨707106781186535, 707106781186562⟩,
    ⟨-222222222222224, -222222222222221⟩],
   [⟨12947402364949322, 12947402364949328⟩, ⟨16174951423141868, 16174951423142035⟩,
    ⟨-9861439764444517, -9861439764444382⟩, ⟨-1414213562373111, -1414213562373082⟩,
    ⟨666666666666666, 666666666666669⟩],
   [⟨4555719882222222, 4555719882222223⟩, ⟨707106781186546, 707106781186550⟩,
    ⟨-666666666666668, -666666666666666⟩],
   [⟨222222222222222, 222222222222223⟩]]

private def botB1HP_rpT_r3_0_w1 : WPolyI :=
  [[⟨-751957034022300, -751957034020976⟩, ⟨-236507011272878, -236507011268790⟩,
    ⟨393382541934863, 393382541938922⟩, ⟨-14802101953477, -14802101952203⟩,
    ⟨-20933333333419, -20933333333248⟩, ⟨-4, 4⟩, ⟨0, 0⟩],
   [⟨-376810319714680, -376810319714655⟩, ⟨14802101952748, 14802101952930⟩,
    ⟨41866666666619, 41866666666714⟩, ⟨-6, 6⟩, ⟨0, 0⟩],
   [⟨-20933333333334, -20933333333333⟩, ⟨-1, 1⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r3_0_w2 : WPolyI :=
  [[⟨23954139920301655, 23954139920302681⟩, ⟨7530908457633629, 7530908457636520⟩,
    ⟨-12528763737778785, -12528763737776783⟩, ⟨471404520790836, 471404520791228⟩,
    ⟨666666666666656, 666666666666680⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨12000985959999996, 12000985960000004⟩, ⟨-471404520791062, -471404520791002⟩,
    ⟨-1333333333333342, -1333333333333326⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨666666666666666, 666666666666667⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r3_0_wr : WPolyI :=
  [[⟨-13896622765, 13896906240⟩, ⟨-7152454259, 7152472222⟩, ⟨-1351289362, 1351292314⟩,
    ⟨-86600782, 86600782⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-466270153, 466279010⟩, ⟨-74229242, 74229242⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩]]

private def botB1HP_rpT_r3_0 : WPolyC3 :=
  ⟨botB1HP_rpT_r3_0_w0, botB1HP_rpT_r3_0_w1, botB1HP_rpT_r3_0_w2, botB1HP_rpT_r3_0_wr⟩

private def botB1HP_rpT_r3_1_w0 : WPolyI :=
  [[⟨32895070403771, 32895070423664⟩, ⟨-59160796290720048, -59160796290667796⟩,
    ⟨321495957555041178, 321495957555113330⟩, ⟨9445216888667724, 9445216888705505⟩,
    ⟨-106166666666671883, -106166666666661722⟩, ⟨18542375937114539, 18542375937115995⟩,
    ⟨3333333333333260, 3333333333333419⟩, ⟨-628539361054713, -628539361054707⟩],
   [⟨-80999671265657051, -80999671265656798⟩, ⟨25045512593604396, 25045512593607913⟩,
    ⟨132416995319998444, 132416995320001710⟩, ⟨-34963431530671342, -34963431530670365⟩,
    ⟨-8000000000000079, -7999999999999941⟩, ⟨1885618083164126, 1885618083164134⟩],
   [⟨-29333661986666669, -29333661986666666⟩, ⟨16421055593555559, 16421055593555628⟩,
    ⟨5999999999999984, 6000000000000023⟩, ⟨-1885618083164131, -1885618083164126⟩],
   [⟨-1333333333333336, -1333333333333332⟩, ⟨628539361054708, 628539361054710⟩]]

private def botB1HP_rpT_r3_1_w1 : WPolyI :=
  [[⟨-4190754106658995, -4190754106615791⟩, ⟨-5220858085548515, -5220858085431182⟩,
    ⟨-811966650947980, -811966650824259⟩, ⟨1571519012529808, 1571519012578054⟩, ⟨-4485, 4472⟩,
    ⟨-59208407811759, -59208407810948⟩, ⟨-24, 24⟩, ⟨0, 0⟩],
   [⟨-41887306096462, -41887306095575⟩, ⟨-1524645689705533, -1524645689700996⟩,
    ⟨-41866666668249, -41866666665078⟩, ⟨118416815622379, 118416815623036⟩, ⟨-24, 24⟩, ⟨0, 0⟩],
   [⟨41866666666661, 41866666666671⟩, ⟨-59208407811380, -59208407811328⟩, ⟨-8, 8⟩, ⟨0, 0⟩],
   [⟨-2, 1⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r3_1_w2 : WPolyI :=
  [[⟨133501631339571356, 133501631339610547⟩, ⟨166291133715857426, 166291133715952635⟩,
    ⟨25854209391072681, 25854209391149423⟩, ⟨-50050235339999816, -50050235339978498⟩,
    ⟨-1252, 1252⟩, ⟨1885618083164076, 1885618083164184⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨1335305253333079, 1335305253333608⟩, ⟨48557454357483138, 48557454357485250⟩,
    ⟨1333333333332833, 1333333333333836⟩, ⟨-3771236166328310, -3771236166328204⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-1333333333333335, -1333333333333330⟩, ⟨1885618083164122, 1885618083164132⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r3_1_wr : WPolyI :=
  [[⟨-366991991462, 366997232431⟩, ⟨-253251956716, 253252557822⟩, ⟨-63179226348, 63178923761⟩,
    ⟨-7656090951, 7656149407⟩, ⟨-411156004, 411156004⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-10937863792, 10938270268⟩, ⟨-3899738402, 3899713349⟩, ⟨-419904003, 419904003⟩, ⟨0, 0⟩,
    ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-78732001, 78732001⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_rpT_r3_1 : WPolyC3 :=
  ⟨botB1HP_rpT_r3_1_w0, botB1HP_rpT_r3_1_w1, botB1HP_rpT_r3_1_w2, botB1HP_rpT_r3_1_wr⟩

private def botB1HP_rpT_row3 : List WPolyC3 :=
  [botB1HP_rpT_r3_0, botB1HP_rpT_r3_1]

private def botB1HP_rpT : List (List WPolyC3) :=
  [botB1HP_rpT_row0, botB1HP_rpT_row1, botB1HP_rpT_row2, botB1HP_rpT_row3]

private def botB1HP_m11_w0 : WPolyI :=
  [[⟨13418155570663381950549512, 13418155570664409883596800⟩,
    ⟨195483064526180607261182643, 195483064526187413724076019⟩,
    ⟨-435272512865202376408076485, -435272512865190936945506861⟩,
    ⟨366958115794921765232998883, 366958115794929500198249459⟩,
    ⟨-218898548774742981983168512, -218898548774740036951179009⟩,
    ⟨89186664081727634523089096, 89186664081728354087341231⟩,
    ⟨-19049229820710507788336456, -19049229820710366582951444⟩,
    ⟨1527536644730662789407792, 1527536644730674430158608⟩],
   [⟨32855995919522894013450964, 32855995919522897650569571⟩,
    ⟨-15567207390243242811515484, -15567207390242871847618746⟩,
    ⟨-6859945148005290097138795, -6859945148004919164395058⟩,
    ⟨2319745555700882102487929, 2319745555701002262908789⟩,
    ⟨302674940659191136117183, 302674940659209566721735⟩,
    ⟨-76748849599397702223600, -76748849599396393826640⟩],
   [⟨5227347813703505108131805, 5227347813703505434970828⟩,
    ⟨-2680109591061147997947911, -2680109591061141916744050⟩,
    ⟨-18042564825601710395174, -18042564825598193229742⟩,
    ⟨60512682297005687880576, 60512682297006171973296⟩],
   [⟨115600973887999884399026, 115600973888000211238049⟩,
    ⟨-40512579941504659615200, -40512579941504530704960⟩]]

private def botB1HP_m11_w1 : WPolyI :=
  [[⟨27372462156163869644166664, 27372462156165066014452024⟩,
    ⟨350805085486332525518788775, 350805085486337221497073541⟩,
    ⟨-488920405959246320074420378, -488920405959238275681315883⟩,
    ⟨432312944492642787274242278, 432312944492648197094107376⟩,
    ⟨-306458172250146482359465337, -306458172250144020383327150⟩,
    ⟨113815809414097384569338328, 113815809414097885414975798⟩,
    ⟨-14904762752000083575650496, -14904762751999974592454976⟩, ⟨0, 0⟩],
   [⟨15420496116419075195699808, 15420496116419084529786528⟩,
    ⟨2625743829994288687212660, 2625743829994437011678778⟩,
    ⟨6006247271846514075266377, 6006247271846642201951381⟩,
    ⟨-1911195495914617805149515, -1911195495914585020506148⟩,
    ⟨200384895999998073368640, 200384896000002438282816⟩, ⟨0, 0⟩],
   [⟨2488922929579279130463936, 2488922929579279517738112⟩,
    ⟨-108342122738870906481598, -108342122738868657815623⟩,
    ⟨87027071999999591512512, 87027072000000560241408⟩, ⟨0, 0⟩],
   [⟨57293439999999942706560, 57293440000000200527040⟩, ⟨0, 0⟩]]

private def botB1HP_m11_w2 : WPolyI :=
  [[⟨-57136313658616365803202672, -57136313658615317188003824⟩,
    ⟨238080327393119707587865891, 238080327393122960848691894⟩,
    ⟨-270335685554643845465302577, -270335685554640242588900317⟩,
    ⟨274525557440743903500685135, 274525557440747204507643294⟩,
    ⟨-233220543040051876722733720, -233220543040051110256342751⟩,
    ⟨62952165845877267678605184, 62952165845877521079110016⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-12647591766918522857127936, -12647591766918518543582208⟩,
    ⟨-15253583455023366076320750, -15253583455023329710949778⟩,
    ⟨2675720004710388602056077, 2675720004710414684623565⟩,
    ⟨-812923806267887778385152, -812923806267881739184512⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-504301814323200000000000, -504301814323200000000000⟩,
    ⟨-366150345165047616325632, -366150345165047357418240⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_m11_wr : WPolyI :=
  [[⟨-216661961492817336, 216659982469439736⟩, ⟨-504335659738124492, 504334953800259014⟩,
    ⟨-569328080709853916, 569328080709853916⟩, ⟨-185121308812047788, 185121308812047788⟩,
    ⟨-50749824321372065, 50749824321372065⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-6815794711757664, 6815794711757664⟩, ⟨-3088211254215400, 3088211254215400⟩,
    ⟨-867958407771651, 867958407771651⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-59203576606464, 59203576606464⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_m11 : WPolyC3 :=
  ⟨botB1HP_m11_w0, botB1HP_m11_w1, botB1HP_m11_w2, botB1HP_m11_wr⟩

private def botB1HP_m12_w0 : WPolyI :=
  [[⟨-44233178371912831067494, -44233178371732556342260⟩,
    ⟨36114323917210613306400938, 36114323917213686910715443⟩,
    ⟨-81818012993058471575887122, -81818012993052831279665769⟩,
    ⟨78765388751899700392904516, 78765388751903191968880247⟩,
    ⟨-49137269867183158659011768, -49137269867182029659217281⟩,
    ⟨19906237281861422043688454, 19906237281861644652968789⟩,
    ⟨-4250587199683226754955019, -4250587199683189921812519⟩,
    ⟨334981395034181703759120, 334981395034184110962000⟩],
   [⟨6093485206995145197148052, 6093485206995149414187485⟩,
    ⟨-4968524653661059161687355, -4968524653660827068421381⟩,
    ⟨4503914930851887087774627, 4503914930852104811570654⟩,
    ⟨-4926892092482529832016117, -4926892092482463628091213⟩,
    ⟨1823332352111997367717463, 1823332352112007534769461⟩,
    ⟨-180624668576478259468320, -180624668576477530400640⟩],
   [⟨1360362821154057508150355, 1360362821154057929892668⟩,
    ⟨282642007860006693363357, 282642007860010570062923⟩,
    ⟨-557015977008001265957009, -557015977007999338747657⟩,
    ⟨68309230352660220691440, 68309230352660401823640⟩],
   [⟨107903793743999892096206, 107903793744000313838519⟩,
    ⟨-13372124623290070873200, -13372124623290028323360⟩]]

private def botB1HP_m12_w1 : WPolyI :=
  [[⟨326997266366894454696922, 326997266367181340423380⟩,
    ⟨42056546369711275606512001, 42056546369712864441629979⟩,
    ⟨-100795750807523266349760939, -100795750807520333869542601⟩,
    ⟨111217732611315310605496327, 111217732611317112840443472⟩,
    ⟨-69231923096524760162969909, -69231923096524118936845569⟩,
    ⟨23067721797978288385750336, 23067721797978403542125589⟩,
    ⟨-2805262912000015478556960, -2805262911999995519887200⟩, ⟨0, 0⟩],
   [⟨-667849631322018720940992, -667849631322010930882656⟩,
    ⟨-12488744674678862822594683, -12488744674678759756429759⟩,
    ⟨14633700626500509208043878, 14633700626500595566652040⟩,
    ⟨-6093418667525548326179144, -6093418667525526234630236⟩,
    ⟨890793919999999734751680, 890793920000002805005920⟩, ⟨0, 0⟩],
   [⟨-1343549682691987267212960, -1343549682691987122307200⟩,
    ⟨713540875262643705845485, 713540875262644672322453⟩,
    ⟨-176345280000000292884480, -176345279999999913363840⟩, ⟨0, 0⟩],
   [⟨18911039999999981088960, 18911040000000066188640⟩, ⟨0, 0⟩]]

private def botB1HP_m12_w2 : WPolyI :=
  [[⟨-2956273300314131022172256, -2956273300313971905469352⟩,
    ⟨44799815939951069800572474, 44799815939951811263404422⟩,
    ⟨-79813834775758639114317723, -79813834775757602903685555⟩,
    ⟨71814822832195545311043485, 71814822832196259940312570⟩,
    ⟨-46724872988544147823052593, -46724872988543972529209298⟩,
    ⟨10641949725574430158887360, 10641949725574472531837760⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨4449286323933322027959040, 4449286323933326286753280⟩,
    ⟨-9748016081709889335988440, -9748016081709862149414754⟩,
    ⟨8486429495039996103553198, 8486429495040014143529555⟩,
    ⟨-2020765912614030434597760, -2020765912614025076232960⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-542489991552000000000000, -542489991552000000000000⟩,
    ⟨169157138896740618835200, 169157138896740738447360⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_m12_wr : WPolyI :=
  [[⟨-347629989890565192, 347643691995163080⟩, ⟨-704387114511784252, 704391610031907572⟩,
    ⟨-649205330743632119, 649205330743632119⟩, ⟨-232149601983346279, 232149601983346279⟩,
    ⟨-57026866207680179, 57026866207680179⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-35986701321392640, 35986701321392640⟩, ⟨-19578838169127877, 19578838169127877⟩,
    ⟨-6246470908800010, 6246470908800010⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-196193845440000, 196193845440000⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_m12 : WPolyC3 :=
  ⟨botB1HP_m12_w0, botB1HP_m12_w1, botB1HP_m12_w2, botB1HP_m12_wr⟩

private def botB1HP_m22_w0 : WPolyI :=
  [[⟨-3351102454557660197138336, -3351102454557621144558656⟩,
    ⟨13030016539794770087191561, 13030016539798361074134253⟩,
    ⟨-33731817891679399083035864, -33731817891672561358476152⟩,
    ⟨37105003863932334918469490, 37105003863936378979897036⟩,
    ⟨-22879500503222968487873137, -22879500503221801938649215⟩,
    ⟨8639099908614706735996294, 8639099908614897956492299⟩,
    ⟨-1884688072192016285432341, -1884688072191991131731530⟩,
    ⟨171910533506721189778704, 171910533506722501830576⟩],
   [⟨-528029499664335521371272, -528029499664334554127491⟩,
    ⟨-5497576103946336112899706, -5497576103946038702638734⟩,
    ⟨8521008607423165895693133, 8521008607423460000142756⟩,
    ⟨-4917558411041725518437070, -4917558411041633609000172⟩,
    ⟨1596210603775995626365018, 1596210603776008626090582⟩,
    ⟨-214162618757362852378320, -214162618757361974250480⟩],
   [⟨-528178693600493696817629, -528178693600493433384408⟩,
    ⟨1067523526491298649921947, 1067523526491303917255380⟩,
    ⟨-690033051648001754090412, -690033051647999011942886⟩,
    ⟨140086429144097240670048, 140086429144097612130288⟩],
   [⟨93609035519999906390964, 93609035520000169824185⟩,
    ⟨-33062729169093161680800, -33062729169093056475840⟩]]

private def botB1HP_m22_w1 : WPolyI :=
  [[⟨-683158344572366081504864, -683158344572276846818736⟩,
    ⟨24202456538934058676668503, 24202456538935556142038973⟩,
    ⟨-65194419455717760165292557, -65194419455715122390025472⟩,
    ⟨56035236035845223165799185, 56035236035846644971223913⟩,
    ⟨-30899218030974187082554308, -30899218030973792069019999⟩,
    ⟨9274600702591532097471469, 9274600702591589979191506⟩,
    ⟨-1096084096000006183361088, -1096084095999998070725568⟩, ⟨0, 0⟩],
   [⟨1399650028858453705196160, 1399650028858458966569952⟩,
    ⟨-16039320378872732136666244, -16039320378872611965581416⟩,
    ⟨14228672054385621760387665, 14228672054385722241110075⟩,
    ⟨-5275749354647801427583779, -5275749354647776848443280⟩,
    ⟨721909887999999714317568, 721909888000002308570880⟩, ⟨0, 0⟩],
   [⟨-1705893071204352145813824, -1705893071204351848645632⟩,
    ⟨1419713951111374606468254, 1419713951111376557202257⟩,
    ⟨-313789824000000540821376, -313789823999999816347584⟩, ⟨0, 0⟩],
   [⟨46757759999999953242240, 46757760000000163652160⟩, ⟨0, 0⟩]]

private def botB1HP_m22_w2 : WPolyI :=
  [[⟨5924836689267805357476624, 5924836689267851356819632⟩,
    ⟨43538690963741739477662824, 43538690963742147664448973⟩,
    ⟨-48644938248531877051107294, -48644938248531302513874898⟩,
    ⟨37163872282160054417069479, 37163872282160388456956503⟩,
    ⟨-17330142206976059777787209, -17330142206975985469908760⟩,
    ⟨3629356227773117483211648, 3629356227773131983956352⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨5991004816108256582685696, 5991004816108257980562432⟩,
    ⟨-13649032305539123334853688, -13649032305539097595690053⟩,
    ⟨6751510904831995765377735, 6751510904832011949190070⟩,
    ⟨-1154337859170753699336576, -1154337859170750638436096⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-1189366834176000000000000, -1189366834176000000000000⟩,
    ⟨245389449820907882983680, 245389449820908056500224⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_m22_wr : WPolyI :=
  [[⟨-694594250338049616, 694683001968107088⟩, ⟨-897751930218442845, 897783340068019921⟩,
    ⟨-725299669661575944, 725299669661575944⟩, ⟨-248580680744469772, 248580680744469772⟩,
    ⟨-59729237834538813, 59729237834538813⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-105290032644504960, 105290032644504960⟩, ⟨-37588286996880063, 37588286996880063⟩,
    ⟨-9358156068442383, 9358156068442383⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-925421596919424, 925421596919424⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_m22 : WPolyC3 :=
  ⟨botB1HP_m22_w0, botB1HP_m22_w1, botB1HP_m22_w2, botB1HP_m22_wr⟩

private def botB1HP_pPos_w00 : WPolyI :=
  [[⟨14523634851484633084020097, 14523634851490366421904127⟩,
    ⟨35134777981899751352865866, 35134777981920117665597008⟩,
    ⟨-67157298303145361391616036, -67157298303112292498180850⟩,
    ⟨42361313143006792133588530, 42361313143025389651448047⟩,
    ⟨-41690981492075581327825380, -41690981492070153832769465⟩,
    ⟨27308132596351010996636957, 27308132596351944206388031⟩,
    ⟨-7658359466534482306074956, -7658359466534347603423263⟩,
    ⟨728010713086613346201120, 728010713086620582906720⟩],
   [⟨11193604940485572218631979, 11193604940485635745612289⟩,
    ⟨15901966733587641516723265, 15901966733589032349685994⟩,
    ⟨-18029222327054437951980014, -18029222327053094460241824⟩,
    ⟨-859322177517891090410051, -859322177517491212611557⟩,
    ⟨3695376459647976161660824, 3695376459648033471878344⟩,
    ⟨-671440903456343053264560, -671440903456339303252560⟩],
   [⟨4419973535209590747734458, 4419973535209592737489474⟩,
    ⟨-508239382123654329019550, -508239382123629048520377⟩,
    ⟨-2005363173312007862759103, -2005363173311994522005348⟩,
    ⟨562453324705247826762720, 562453324705249334478720⟩],
   [⟨342593700863999028347338, 342593700864001060652194⟩,
    ⟨-169712868258211050259200, -169712868258210510236160⟩]]

private def botB1HP_pPos_ws : WPolyI :=
  [[⟨7665649929132729011119824, 7665649929145633546585057⟩,
    ⟨30120426184428309345196210, 30120426184458771620387125⟩,
    ⟨-3587521212581715145739477, -3587521212548654529123566⟩,
    ⟨31966532330726034864480806, 31966532330741230081896655⟩,
    ⟨-50352543543796378099306206, -50352543543792392027083035⟩,
    ⟨20828780785207957790126920, 20828780785208566734161791⟩,
    ⟨-2653908352000041185457600, -2653908351999968970953280⟩, ⟨0, 0⟩],
   [⟨-4449806502184797457599080, -4449806502184620136287668⟩,
    ⟨14490835936238666738772651, 14490835936239593430069327⟩,
    ⟨7723222236529167491307559, 7723222236529818871585318⟩,
    ⟨-6498504116192001465391582, -6498504116191855316744012⟩,
    ⟨783043839999993772587360, 783043840000008343657920⟩, ⟨0, 0⟩],
   [⟨59043423119046590951367, 59043423119049720865984⟩,
    ⟨2412328077320451689314565, 2412328077320460298574142⟩,
    ⟨-473112960000001450797600, -473112959999999050589760⟩, ⟨0, 0⟩],
   [⟨120005119999999794895200, 120005120000000462567760⟩, ⟨0, 0⟩]]

private def botB1HP_pPos_we : WPolyI :=
  [[⟨8061802434305096815579541, 8061802434318001351044774⟩,
    ⟨30418309386901786722323779, 30418309386932248997514694⟩,
    ⟨-4076484809290581732135341, -4076484809257521115519430⟩,
    ⟨32143012765755091309631857, 32143012765770286527047706⟩,
    ⟨-50381998823387728990264567, -50381998823383742918041396⟩,
    ⟨20841727228399237049263720, 20841727228399845993298591⟩,
    ⟨-2653908352000041256175040, -2653908351999969041670720⟩, ⟨0, 0⟩],
   [⟨-4069531891037096675570028, -4069531891036919354258616⟩,
    ⟨14476002963109365432043998, 14476002963110292123340674⟩,
    ⟨7643162888460187205406692, 7643162888460838585684451⟩,
    ⟨-6488920965397394511298222, -6488920965397248362650652⟩,
    ⟨783043839999993772587360, 783043840000008343657920⟩, ⟨0, 0⟩],
   [⟨106940948428326597996416, 106940948428329727911033⟩,
    ⟨2403899049967611953579765, 2403899049967620562839342⟩,
    ⟨-473112960000001450797600, -473112959999999050589760⟩, ⟨0, 0⟩],
   [⟨120005119999999837445040, 120005120000000505117600⟩, ⟨0, 0⟩]]

private def botB1HP_pPos_wss : WPolyI :=
  [[⟨-14521979564784539024940735, -14521979564769829371674055⟩,
    ⟨-17755682791610141442404012, -17755682791577314580769248⟩,
    ⟨2420811437228181569694594, 2420811437257200448846102⟩,
    ⟨22105435853184873567118604, 22105435853196112468359225⟩,
    ⟨-19162326637361127485671505, -19162326637358921800992725⟩,
    ⟨4869940613808720196913040, 4869940613808953018725200⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-14902253564409608010755972, -14902253564409478563557180⟩,
    ⟨-7308124204633510305443023, -7308124204633025222631183⟩,
    ⟨5122269482399880459124489, 5122269482400125254868139⟩,
    ⟨-590906396483534731926720, -590906396483496217343040⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-1979681954160001277737264, -1979681954159998662859527⟩,
    ⟨214192260673628744461680, 214192260673630109133120⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_pPos_wse : WPolyI :=
  [[⟨-4574290441547264380555357, -4574290441524402682353751⟩,
    ⟨-16772579146065583293354995, -16772579146014881585172699⟩,
    ⟨-26144520629271324609221016, -26144520629227748168118672⟩,
    ⟨55496429051783649533469496, 55496429051799510949064908⟩,
    ⟨-40260110943457509329953635, -40260110943454591936331732⟩,
    ⟨10564495443622587586404960, 10564495443622863610264800⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-5819635591414087508488180, -5819635591413889119322060⟩,
    ⟨-15524848534959600052863051, -15524848534958888734684511⟩,
    ⟨5148729388607829832562003, 5148729388608176312159348⟩,
    ⟨-571421022609908624520000, -571421022609858659568960⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-902605895520001954250226, -902605895519997804540832⟩,
    ⟨-108496201763564997600960, -108496201763563087105440⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_pPos_wee : WPolyI :=
  [[⟨-15295416346238466532718414, -15295416346223756879451734⟩,
    ⟨-17993352902894384622184060, -17993352902861557760549296⟩,
    ⟨2580681131263525159655673, 2580681131292544038807181⟩,
    ⟨22151159816014691113835681, 22151159816025930015076302⟩,
    ⟨-19221651848049127683280145, -19221651848046921998601365⟩,
    ⟨4869940613808720196913040, 4869940613808953018725200⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-15139740430659205532510180, -15139740430659076085311388⟩,
    ⟨-7272688280910119244451305, -7272688280909634161639465⟩,
    ⟨5125781439263880113288165, 5125781439264124909031815⟩,
    ⟨-590906396483534731926720, -590906396483496217343040⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-1973721731760001457744944, -1973721731759998842867207⟩,
    ⟨214192260673628744461680, 214192260673630109133120⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_pPos_wr : WPolyI :=
  [[⟨-97909947942194068840, 97909774526784788307⟩, ⟨-89377031111240402497, 89378055443130445024⟩,
    ⟨-36180162377206938588, 36181080612306633333⟩, ⟨-8719167744764342130, 8720252693731423776⟩,
    ⟨-1176166027072170436, 1176166027072170436⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-2139052641369341190, 2139080699810143553⟩, ⟨-898605546248549564, 898556572524915430⟩,
    ⟨-170054311797683112, 170054311797683112⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-11004324443349847, 11004324443349847⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_pPos : WPolyQ2 :=
  ⟨botB1HP_pPos_w00, botB1HP_pPos_ws, botB1HP_pPos_we, botB1HP_pPos_wss,
   botB1HP_pPos_wse, botB1HP_pPos_wee, botB1HP_pPos_wr⟩

private def botB1HP_pNeg_w00 : WPolyI :=
  [[⟨-6643207101698322023453700, -6643207101692588685569670⟩,
    ⟨8925201711419968549615653, 8925201711440334862346795⟩,
    ⟨-86410013353217416760442113, -86410013353184347867006927⟩,
    ⟨164712552432062387324105023, 164712552432080984841964540⟩,
    ⟨-122360204830685781939818263, -122360204830680354444762348⟩,
    ⟨44462178208530404999709547, 44462178208531338209460621⟩,
    ⟨-8197918676198483757615878, -8197918676198349054964185⟩,
    ⟨611914867050111046535520, 611914867050118283241120⟩],
   [⟨-4339234157349417109561237, -4339234157349353582580927⟩,
    ⟨-28889298051992604038869348, -28889298051991213205906619⟩,
    ⟨39570571182017014820380622, 39570571182018358312118812⟩,
    ⟨-15101542135353890911154188, -15101542135353491033355694⟩,
    ⟨1954608692799974300269137, 1954608692800031610486657⟩,
    ⟨-51057770849572276485360, -51057770849568526473360⟩],
   [⟨-4509483901523753563681305, -4509483901523751573926289⟩,
    ⟨589925068384412392766482, 589925068384437673265655⟩,
    ⟨1296832193279994010067936, 1296832193280007350821691⟩,
    ⟨-289216403294608089448560, -289216403294606581732560⟩],
   [⟨-470142045888001305187305, -470142045887999272882449⟩,
    ⟨116224369765050311843040, 116224369765050851866080⟩]]

private def botB1HP_pNeg_ws : WPolyI :=
  [[⟨-946117755789477215201998, -946117755776572679736765⟩,
    ⟨23505067304802477326186344, 23505067304832939601377259⟩,
    ⟨-84321861655287904101615028, -84321861655254843484999117⟩,
    ⟨108786562537439522087640849, 108786562537454717305056698⟩,
    ⟨-68631572643857315275489080, -68631572643853329203265909⟩,
    ⟨22745650091398948709955654, 22745650091399557653990525⟩,
    ⟨-2956617472000041956773440, -2956617471999969742269120⟩, ⟨0, 0⟩],
   [⟨8278198382740290155138670, 8278198382740467476450082⟩,
    ⟨-11683047022169604396121449, -11683047022168677704824773⟩,
    ⟨10296213103241802799747557, 10296213103242454180025316⟩,
    ⟨-5320982621728583078441096, -5320982621728436929793526⟩,
    ⟨998543999999994196099680, 998544000000008767170240⟩, ⟨0, 0⟩],
   [⟨1869210280466812508852917, 1869210280466815638767534⟩,
    ⟨-766899117898489110334908, -766899117898480501075331⟩,
    ⟨120422399999998844341440, 120422400000001244549280⟩, ⟨0, 0⟩],
   [⟨-82183040000000457840000, -82183039999999790167440⟩, ⟨0, 0⟩]]

private def botB1HP_pNeg_we : WPolyI :=
  [[⟨-1239045492969068946957453, -1239045492956164411492220⟩,
    ⟨23925993436014033173310025, 23925993436044495448500940⟩,
    ⟨-83915975020333624162689798, -83915975020300563546073887⟩,
    ⟨108556573507389020467403778, 108556573507404215684819627⟩,
    ⟨-68684635229919692500157659, -68684635229915706427934488⟩,
    ⟨22778076564954080707586694, 22778076564954689651621565⟩,
    ⟨-2956617472000042027490880, -2956617471999969812986560⟩, ⟨0, 0⟩],
   [⟨8236706581908884856539590, 8236706581909062177851002⟩,
    ⟨-11501980952093995896203554, -11501980952093069204906878⟩,
    ⟨10348165354242800726385830, 10348165354243452106663589⟩,
    ⟨-5364884329852366952397656, -5364884329852220803750086⟩,
    ⟨998543999999994196099680, 998544000000008767170240⟩, ⟨0, 0⟩],
   [⟨1859594223104054576795986, 1859594223104057706710603⟩,
    ⟨-748392857429537893163628, -748392857429529283904051⟩,
    ⟨120422399999998844341440, 120422400000001244549280⟩, ⟨0, 0⟩],
   [⟨-82183040000000415290160, -82183039999999747617600⟩, ⟨0, 0⟩]]

private def botB1HP_pNeg_wss : WPolyI :=
  [[⟨5610843718751078407810037, 5610843718765788061076717⟩,
    ⟨-4350251276688901620616874, -4350251276656074758982110⟩,
    ⟨-31859353198409558215145967, -31859353198380539335994459⟩,
    ⟨39679258875311420914869884, 39679258875322659816110505⟩,
    ⟨-21953079116561131151040181, -21953079116558925466361401⟩,
    ⟨5049510437459586746899440, 5049510437459819568711600⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨1060978283964421634690655, 1060978283964551081889447⟩,
    ⟨-4690830438223477184380677, -4690830438222992101568837⟩,
    ⟨3102227037407879774290273, 3102227037408124570033923⟩,
    ⟨-883385673309249048012000, -883385673309210533428320⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨752198471471998801070626, 752198471472001415948363⟩,
    ⟨-205500617256370025671200, -205500617256368660999760⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_pNeg_wse : WPolyI :=
  [[⟨-8306703832918563679844843, -8306703832895701981643237⟩,
    ⟨17300586690070154681147544, 17300586690120856389329840⟩,
    ⟨-37689140058476836893210860, -37689140058433260452108516⟩,
    ⟨64836770269900317943097560, 64836770269916179358692972⟩,
    ⟨-47338499290529518790808415, -47338499290526601397186512⟩,
    ⟨12164401356137862239936160, 12164401356138138263796000⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-753234841141554192566740, -753234841141355803400620⟩,
    ⟨2013507731653979322945238, 2013507731654690641123778⟩,
    ⟨9554300625599832953952127, 9554300625600179433549472⟩,
    ⟨-4563058488260761831382400, -4563058488260711866431360⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨878823310559997584851754, 878823310560001734561148⟩,
    ⟨767741470516005634746720, 767741470516007545242240⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_pNeg_wee : WPolyI :=
  [[⟨4725832406811978777194152, 4725832406826688430460832⟩,
    ⟨-5158788840389917641141052, -5158788840357090779506288⟩,
    ⟨-31679714372875709493795494, -31679714372846690614643986⟩,
    ⟨39806613145551412403051437, 39806613145562651304292058⟩,
    ⟨-22005637622225130995616181, -22005637622222925310937401⟩,
    ⟨5049510437459586746899440, 5049510437459819568711600⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨826323266886460733882393, 826323266886590181081185⟩,
    ⟨-4828426076676015454429405, -4828426076675530371617565⟩,
    ⟨3143013014879879731736189, 3143013014880124527479839⟩,
    ⟨-883385673309249048012000, -883385673309210533428320⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨739112569199998924345186, 739112569200001539222923⟩,
    ⟨-205500617256370025671200, -205500617256368660999760⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_pNeg_wr : WPolyI :=
  [[⟨-97910118773776756906, 97909603695202100241⟩, ⟨-89377103367541892567, 89377983186828954954⟩,
    ⟨-36180125639115079382, 36181117350398492539⟩, ⟨-8719158201368025733, 8720262237127740173⟩,
    ⟨-1176166027072170436, 1176166027072170436⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-2139108967526801690, 2139024373652683053⟩, ⟨-898600092458821948, 898562026314643046⟩,
    ⟨-170054311797683112, 170054311797683112⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨-11004324443349847, 11004324443349847⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
   [⟨0, 0⟩, ⟨0, 0⟩]]

private def botB1HP_pNeg : WPolyQ2 :=
  ⟨botB1HP_pNeg_w00, botB1HP_pNeg_ws, botB1HP_pNeg_we, botB1HP_pNeg_wss,
   botB1HP_pNeg_wse, botB1HP_pNeg_wee, botB1HP_pNeg_wr⟩

private def botB1HP_ws : List ℤ := [-12, 1594, 3200]

private def botB1HP_δ0I : SInterval :=
  SInterval.ofRat s15_scale (2500 + 2520 - (2585 + 2592)) (2 * 5000)
private def botB1HP_hδI : SInterval :=
  SInterval.ofRat s15_scale (2520 - 2500 + (2592 - 2585)) (2 * 5000)
private def botB1HP_hsI : SInterval := rectHalfI s15_scale 2585 2592 5000
private def botB1HP_hσI : SInterval :=
  SInterval.ofRat s15_scale (2592 - 2585 + (2520 - 2500)) (4 * 5000)
private def botB1HP_heI : SInterval := rectHalfI s15_scale 2500 2520 5000

private theorem botB1HP_pmT_ok :
    checkPmTableC3 s15_scale 7 botB1HP_δ0I botB1HP_hδI eqL7_radTaylorW botB1HP_pmT = true := by
  decide +kernel

private theorem botB1HP_strip_ok :
    checkStripC3 s15_scale 7 botB1HP_δ0I botB1HP_hδI eqL7_radTaylorW botB1HP_stripC3 = true := by
  decide +kernel

private theorem botB1HP_ddT_ok :
    checkDdTableC3 s15_scale 7 botB1HP_δ0I botB1HP_hδI botB1HP_stripC3 botB1HP_ddT = true := by
  decide +kernel

private theorem botB1HP_rpT_ok :
    checkRpTableC3 s15_scale 7 botB1HP_δ0I botB1HP_hδI botB1HP_ddT botB1HP_rpT = true := by
  decide +kernel

private theorem botB1HP_mat_ok :
    checkEvenMatC3 s15_scale 7 2585 2592 2500 2520 5000
      botB1HP_alpha eqL7_eqTableW botB1HP_m11 botB1HP_m12 botB1HP_m22 = true := by decide +kernel

private theorem botB1HP_psi_ok :
    checkOddPsiQ2 s15_scale 7 2585 2592 2500 2520 5000
      botB1HP_alpha botB1HP_pmT botB1HP_rpT botB1HP_pPos botB1HP_pNeg = true := by
  decide +kernel

private theorem botB1HP_id_ok :
    checkIdRectC3 s15_scale 7 botB1HP_alpha 2585 2592 2500 2520 5000 = true := by
  decide +kernel

private theorem botB1HP_cE_0 :
    allPsdConeSliceC3 s15_scale 7 botB1HP_hsI botB1HP_hσI botB1HP_heI
      botB1HP_m11 botB1HP_m12 botB1HP_m22 (-12) (1594) 18 3200 1 = true := by
  decide +kernel
private theorem botB1HP_cP_0 :
    allNonnegConeSliceQ2 s15_scale 7 botB1HP_hsI botB1HP_heI
      botB1HP_pPos (-12) (1594) 18 3200 1 = true := by decide +kernel
private theorem botB1HP_cN_0 :
    allNonnegConeSliceQ2 s15_scale 7 botB1HP_hsI botB1HP_heI
      botB1HP_pNeg (-12) (1594) 18 3200 1 = true := by decide +kernel
private theorem botB1HP_cE_1 :
    allPsdConeSliceC3 s15_scale 7 botB1HP_hsI botB1HP_hσI botB1HP_heI
      botB1HP_m11 botB1HP_m12 botB1HP_m22 (1594) (3200) 18 3200 1 = true := by
  decide +kernel
private theorem botB1HP_cP_1 :
    allNonnegConeSliceQ2 s15_scale 7 botB1HP_hsI botB1HP_heI
      botB1HP_pPos (1594) (3200) 18 3200 1 = true := by decide +kernel
private theorem botB1HP_cN_1 :
    allNonnegConeSliceQ2 s15_scale 7 botB1HP_hsI botB1HP_heI
      botB1HP_pNeg (1594) (3200) 18 3200 1 = true := by decide +kernel

private theorem botB1HP_coneE_ok :
    allPsdConePartitionC3 s15_scale 7 botB1HP_hsI botB1HP_hσI botB1HP_heI
      botB1HP_m11 botB1HP_m12 botB1HP_m22 18 3200 1 botB1HP_ws = true :=
  allPsdConePartitionC3_cons (by decide) botB1HP_cE_0
    (allPsdConePartitionC3_pair (by decide) botB1HP_cE_1)

private theorem botB1HP_coneP_ok :
    allNonnegConePartitionQ2 s15_scale 7 botB1HP_hsI botB1HP_heI
      botB1HP_pPos 18 3200 1 botB1HP_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) botB1HP_cP_0
    (allNonnegConePartitionQ2_pair (by decide) botB1HP_cP_1)

private theorem botB1HP_coneN_ok :
    allNonnegConePartitionQ2 s15_scale 7 botB1HP_hsI botB1HP_heI
      botB1HP_pNeg 18 3200 1 botB1HP_ws = true :=
  allNonnegConePartitionQ2_cons (by decide) botB1HP_cN_0
    (allNonnegConePartitionQ2_pair (by decide) botB1HP_cN_1)

private def botB1HP_isoCellOk (i j : ℕ) : Bool :=
  checkIsoQuad2HalfPoleCell s15_scale 7 25 s15_sqrt2I s15_roots
    botB1HP_m11 botB1HP_m12 botB1HP_m22 botB1HP_pPos botB1HP_pNeg
    2585 2592 2500 2520 5000
    ((2585 * (1 : ℤ) + (i : ℤ) * (2592 - 2585)) * (1 : ℤ))
    ((2585 * (1 : ℤ) + ((i + 1 : ℕ) : ℤ) * (2592 - 2585)) * (1 : ℤ))
    ((2500 * (1 : ℤ) + (j : ℤ) * (2520 - 2500)) * (1 : ℤ))
    ((2500 * (1 : ℤ) + ((j + 1 : ℕ) : ℤ) * (2520 - 2500)) * (1 : ℤ))
    (5000 * 1 * 1) 18 1 9 18 true false

private theorem botB1HP_iso_0_0 :
    botB1HP_isoCellOk 0 0 = true := by decide +kernel

private theorem botB1HP_iso_ok :
    checkIsoQuad2HalfPoleSubGrid s15_scale 7 25 s15_sqrt2I s15_roots
      botB1HP_m11 botB1HP_m12 botB1HP_m22 botB1HP_pPos botB1HP_pNeg
      2585 2592 2500 2520 5000 18 1 9 18 1 1
      true false = true := by
  refine checkIsoQuad2HalfPoleSubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact botB1HP_iso_0_0
    | _ + 1 => omega
  | _ + 1 => omega


private def botB1HP_evBoxOk (ℓ : ℕ) (b : EvenHeadBox) : Bool :=
  checkEvenBoxBiQ2 s15_scale 7 s15_sqrt2I botB1HP_m11 botB1HP_m12 botB1HP_m22
    botB1HP_hsI botB1HP_heI ℓ 18 1 b

private theorem botB1HP_ev0_0 :
    botB1HP_evBoxOk 0 ⟨12, 13, 4, 8⟩ = true := by decide +kernel

private theorem botB1HP_ev16_0 :
    botB1HP_evBoxOk 16 ⟨17, 18, 1, 1⟩ = true := by decide +kernel

private def botB1HP_odBoxOk (ℓ : ℕ) (b : OddHeadBox) : Bool :=
  checkOddBoxBiQ2 s15_scale 7 s15_sqrt2I botB1HP_pPos botB1HP_pNeg
    2585 2592 2500 2520 5000 ℓ 18 1 b

private theorem botB1HP_od0_0 :
    botB1HP_odBoxOk 0 ⟨12, 13, 4, 15, false⟩ = true := by decide +kernel

private theorem botB1HP_od1_0 :
    botB1HP_odBoxOk 1 ⟨256, 257, 128, 16, true⟩ = true := by decide +kernel

private theorem botB1HP_od16_0 :
    botB1HP_odBoxOk 16 ⟨68, 69, 4, 2, true⟩ = true := by decide +kernel

private theorem botB1HP_tables_and_iso_enclose :
    checkIsoQuad2HalfPoleSubGrid s15_scale 7 25 s15_sqrt2I s15_roots
      botB1HP_m11 botB1HP_m12 botB1HP_m22 botB1HP_pPos botB1HP_pNeg
      2585 2592 2500 2520 5000 18 1 9 18 1 1 true false = true :=
  botB1HP_iso_ok

/--
info: 'Bootstrap3DFastDiagODECertTest.stripL7_excluded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms stripL7_excluded

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.not_isingMixedODE_on_rect_bi_quad2_halfpole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms StatMech.Ising.Criticality.Bootstrap3D.not_isingMixedODE_on_rect_bi_quad2_halfpole

end Bootstrap3DFastDiagODECertTest
