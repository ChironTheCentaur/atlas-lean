# fasttm: compiled hot path for the P46-C2B tile emitter

Drop-in GMP (C) replacement for the pure-Python interval Taylor-model arithmetic that dominates tile emission.
Nothing in the emitted Lean changes: the extension reproduces the Python integer arithmetic exactly (floor for
`lo`, ceil for `hi`, scale `S`), so the emitter makes the same decisions and writes the same bytes.

Replaced (via `fastpatch.py`, monkeypatching module attributes):

| stage | function | module |
|---|---|---|
| 1 | `horner_tm2`, `even_head_scalar_go` | `emit_l15_fast_cert`, `emit_c3_cert` |
| 2 | `diag_ode_even_tm2`, `collapse_with_cpows` | `emit_l15_fast_cert`, `emit_c3_cert` |
| 3 | `tm2_quad_mul` | `verify_bi_q2_l15` |

## Use
    sudo apt-get install -y libgmp-dev && bash fasttm/build.sh
    python3 -I fasttm/run_fast.py <emitters_dir> <entry_script.py> [args...]      # e.g. run_boxes.py / retry_box.py
`FASTTM_CHECK=1` runs both paths and raises `AssertionError` on any difference. `FASTTM_STAGES=12` disables stage 3.

## Evidence (2026-12-12/13, cloud container, Xeon 2.3 GHz, shared with 2 SDPB jobs)
- Profile of an L=15 tile (bot_b6_top1, s[.5177,.517875] e[1.398,1.398125]), 540 s: 89% in `even_head_scalar_go`
  -> `horner_tm2` -> `TM2.mul` -> `SI.mul` (pure-Python 117-bit interval multiply).
- Check mode: every compiled call bit-identical to Python over >40k live calls (stages 1-3, L=15 top1/top2 tiles).
  `test_fasttm.py` repeats this and plants a one-ulp error in the reference: the check raises (control is red).
- End to end, L=11 (bot_b6_q1 cert, rect s[.517,.5177] e[1.3955,1.396], depth 3): 30/30 modules byte-identical
  (sha256 sets equal), 1100 s -> 733 s.
- End to end, L=15 corner test tile (`l15test/boxes_top2.json` TopCor, d193804): 110 modules, 2 leaves, 13 883 s
  here (stages 1-2) vs 12.4 h on p46-w1. Stage 3 adds ~35% throughput on L=15 (mid tile). Net ~4x on L=15 leaves.
- Not measured: Lean build time of the emitted modules (unchanged by this tool).
