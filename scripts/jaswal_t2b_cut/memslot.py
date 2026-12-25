#!/usr/bin/env python3
"""Container-wide memory slots for the Lean builds of several cell workers (FIFO, so big requests don't starve).
usage: memslot.py GB -- CMD...   waits until the running jobs' reserved GB + GB <= T2BCUT_MEMBUDGET (default 16: reservations are p90 peaks and seldom coincide) and no
earlier waiter is still queued, runs CMD, releases. State: /tmp/t2bcut_mem.json under an fcntl lock; entries of dead
pids are dropped, so a killed job frees its slot. Exit status is CMD's."""
import sys, os, json, time, fcntl, subprocess
i = sys.argv.index('--')
gb, cmd = float(sys.argv[1]), sys.argv[i + 1:]
BUD = float(os.environ.get('T2BCUT_MEMBUDGET', '16'))
ST, LK = '/tmp/t2bcut_mem.json', '/tmp/t2bcut_mem.lock'
me = os.getpid()


def alive(p):
    try:
        os.kill(p, 0); return True
    except OSError:
        return False


def txn(f):
    with open(LK, 'a') as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        try:
            st = json.load(open(ST))
        except Exception:
            st = {'run': {}, 'queue': []}
        st['run'] = {p: g for p, g in st['run'].items() if alive(int(p))}
        st['queue'] = [q for q in st['queue'] if alive(q[0])]
        r = f(st)
        json.dump(st, open(ST + '.tmp', 'w')); os.replace(ST + '.tmp', ST)
        return r


def enqueue(st):
    st['queue'].append([me, min(gb, BUD)])


def try_take(st):
    if not st['queue'] or st['queue'][0][0] != me:
        return False
    if sum(st['run'].values()) + min(gb, BUD) > BUD:
        return False
    st['queue'].pop(0); st['run'][str(me)] = min(gb, BUD)
    return True


def release(st):
    st['run'].pop(str(me), None)


txn(enqueue)
while not txn(try_take):
    time.sleep(3)
try:
    rc = subprocess.run(cmd).returncode
finally:
    txn(release)
sys.exit(rc)
