# Mock test of run_pB.sh (no Lean, no bucket)
kit/ and bin/ replace the kit's prep/dump/cell/build scripts and gsutil/lake with stubs (gs://mock -> /tmp/claude-0/pbmock/bucket).
Run 2027-01-01 in the cloud container, 3-4 slices, NW=2 ND=1. Results:
- every cell run exactly once across two workers (no duplicate calls); count-row modules only for slices >= 4; 3-sweep cells last;
  a cell the normal search fails (mock heavy list) is rerun with LCUT_HEAVY=1.
- STOP file: dumper and worker make 0 calls. DEADLINE = now + 60 s (inside MARGIN): 0 calls.
- sync, wipe local state, init: 0 cells rerun for synced cells; module outputs restored (0 modules rebuilt).
- planted: one cell record deleted from the mock bucket -> that cell reruns (plus exactly the 4 cells run after the last sync).
- first attempt had the gsutil stub not executable, so the real gsutil ran and every cell reran: the test saw it (51 calls, expect 0).
- heavy retry (2027-01-01): a mock GEN failure on the heavy list is retried once at once with LCUT_HEAVY=1 and closes (no wait for step 3).
