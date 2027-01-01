#!/usr/bin/env python3
"""Flush every worker outbox of this container every 10 min (a cell can run for an hour, and cell_driver
flushes only between cells). usage: flusher.py WORKDIR [WORKDIR ...]   (R2820_ROOT as for work.py)"""
import os, sys, time, importlib
GEN = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, GEN)
while True:
    for w in sys.argv[1:]:
        os.environ['R2820_WORK'] = w
        import ledger
        importlib.reload(ledger)
        try:
            n = ledger.flush(age=55 * 60)  # cell_driver flushes at 45 min between cells; this covers long cells
            if n: print(time.strftime('%H:%M'), w, 'FLUSH', n, flush=True)
        except Exception as e:
            print(time.strftime('%H:%M'), w, 'flush error', e, flush=True)
    # then free the disk of every cell whose batch is flushed and verified (purge.py)
    import subprocess
    r = subprocess.run(['python3', '-I', GEN + '/purge.py'], capture_output=True, text=True)
    print(time.strftime('%H:%M'), (r.stdout + r.stderr).strip()[-300:], flush=True)
    time.sleep(600)
