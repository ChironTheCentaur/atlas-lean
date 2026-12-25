#!/usr/bin/env python3
"""Pack the loose per-cell files of the old kit (ROOT/cells/<F>/<T>/<cid>.done and mods/<cid>.tgz) into one
batch tar per file and type plus ledger lines (writer `legacy`), then delete the loose copies, but only after
the tar read back member for member. Run only when every worker runs a kit with ledger.py (older drivers
skip a cell only on its loose .done). usage: bundle_legacy.py [--dry]"""
import os, sys, glob, json, tarfile, subprocess, time
ROOT = os.environ.get('R2820_ROOT', '/mnt/project-files/board-1215-sidework/BB7-rootb/c2820')
dry = '--dry' in sys.argv
os.makedirs(ROOT + '/batches', exist_ok=True); os.makedirs(ROOT + '/ledger', exist_ok=True)
tot = 0
for S in sorted(glob.glob(ROOT + '/cells/*/*')):
    F, T = S.split('/')[-2:]
    dones = sorted(d for d in glob.glob(S + '/T*.done'))
    pairs = [(d, '%s/mods/%s.tgz' % (S, os.path.basename(d)[:-5])) for d in dones]
    pairs = [(d, m) for d, m in pairs if os.path.exists(m)]
    if not pairs:
        continue
    names = []
    for d, m in pairs:
        names += [os.path.relpath(d, S), os.path.relpath(m, S)]
    print(F, T, len(pairs), 'cells', flush=True)
    if dry:
        tot += len(pairs); continue
    bt = '%s/batches/legacy_%s_%s_%d.tar' % (ROOT, F, T, int(time.time()))
    subprocess.run(['tar', 'cf', bt + '.part', '-C', S] + names, check=True)
    with tarfile.open(bt + '.part') as tf:
        mem = sorted(x.name for x in tf.getmembers())
        assert mem == sorted(names), (F, T, len(mem), len(names))
        for x in tf.getmembers():
            assert tf.extractfile(x).read() == open('%s/%s' % (S, x.name), 'rb').read(), x.name
    os.replace(bt + '.part', bt)
    with open(ROOT + '/ledger/legacy.jsonl', 'a') as fh:
        for d, m in pairs:
            r = json.load(open(d)); r.update(file=F, type=T, cid=os.path.basename(d)[:-5], batch=os.path.basename(bt))
            fh.write(json.dumps(r) + '\n')
        fh.flush(); os.fsync(fh.fileno())
    for d, m in pairs:
        os.remove(d); os.remove(m)
    tot += len(pairs)
print('bundled', tot, 'cells', '(dry)' if dry else '')
