"""Hosts of build_cells.sh with a need flag (T2f G4b): `cid 1` when a later cell of the same key has no valid .ok
(the .ok sha equal to its module and its .olean present), so the host module must carry `cellAt`; `cid 0` otherwise.
usage: share_need.py HOSTS.txt LOGDIR SRCPREFIX OLEANPREFIX"""
import sys, os, hashlib
hosts, log, src, ole = sys.argv[1:5]
def valid(c):
    f, o, k = '%s_%s.lean' % (src, c), '%s_%s.olean' % (ole, c), os.path.join(log, c + '.ok')
    if not (os.path.exists(f) and os.path.exists(o) and os.path.exists(k)):
        return False
    return open(k).read().strip() == hashlib.sha256(open(f, 'rb').read()).hexdigest()
P = [l.split() for l in open(hosts)]
need = {h for c, h in P if c != h and not valid(c)}
for c, h in P:
    if c == h:
        print(c, 1 if c in need else 0)
