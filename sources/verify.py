#!/usr/bin/env python3
"""Finite checks for the tolerance law of target.md / proof.md.

Accuracy.  Every check on the enumerated signs (means, Gram matrices, correlations,
causality, solvency, gain, gap, mistake counts, few-pattern lemma) is decided in integers or
exact rationals; float arrays there only carry integers small enough to be exact.  So are the
phase-one deadlines, the counting bound for prefixes, the tail of the tower errors and the
pathwise inequality.  The checks whose names contain "floating point" are different: they
are decided, in whole or in part, by floating-point logarithms.  They are the union bound
of the block instance, the log* bookkeeping, the second-phase parameters and the constants.
These are numerical estimates that illustrate steps proved in proof.md, not exact proofs.

The blocks prescribed by the proof
are astronomically long (first second-phase epoch: at least 2^255 blocks), so the
second phase is checked on scaled-down instances of the same recipe.  The theorem for all
T rests on proof.md, not on this script.
"""
import math
import sys
import time
from fractions import Fraction as Fr

import numpy as np

T0 = time.time()
FAILS = 0


def check(name, ok, info=""):
    global FAILS
    ok = bool(ok)
    FAILS += (not ok)
    print(f"[{'PASS' if ok else 'FAIL'}] {name} {info} ({time.time()-T0:.1f}s)", flush=True)


PAT = np.array([[1, 1, 1], [-1, 1, 1], [1, -1, 1], [1, 1, -1]], dtype=np.int8)


def dim(i):
    return 2 ** (i - 1) + 1


def par(x):
    x = np.array(x, dtype=np.int64)
    for s in (32, 16, 8, 4, 2, 1):
        x ^= x >> s
    return (1 - 2 * (x & 1)).astype(np.int8)


def fields(idx, widths):
    out, s = [], 0
    for w in widths:
        out.append((idx >> s) & ((1 << w) - 1))
        s += w
    return out


def phase1(u, A, q1, z1, ys, repair=True):
    """Seeds, warm-up and exact epochs. Rows = dates, columns = atoms."""
    rows, th = [], []
    zero = np.zeros(len(u), dtype=np.int8)
    for s in (par(u & 1), par(u >> 1), par(A & 1), par((A >> 1) & 1), par(A >> 2),
              par(z1 & 1), par(z1 >> 1), par(q1 ^ (A >> 2))):
        rows.append(s)
        th.append(zero)
    for j in range(4):
        w, pat = par(A & j) * par(z1 & 3), PAT[u ^ j]
        for h in range(3):
            rows.append(w * pat[:, h])
            th.append(rows[-1])
    q, z, d = q1, z1, 2
    for y in ys:
        for b in range(1 << d):
            for j in range(4):
                w = par(q) * par(A & (j if b == 0 else 4 + j)) * par(z & b)
                k0 = u ^ j
                G = (z == 0) if b == 0 else (y == b - 1)
                pred = np.where((k0 == 2) & G, 0, k0) if repair else k0
                real = np.where((k0 == 0) & (y == b), 2, pred)
                for h in range(3):
                    rows.append(w * PAT[real, h])
                    th.append(w * PAT[pred, h])
        q, z, d = y & 1, z | ((y >> 1) << d), 2 * d - 1
    return np.array(rows, dtype=np.int8), np.array(th, dtype=np.int8)


def gram(r):
    G = np.zeros((r.shape[0],) * 2, dtype=np.int64)
    for s in range(0, r.shape[1], 1 << 15):
        X = r[:, s:s + (1 << 15)].astype(np.float32)          # |integer sums| < 2^24: exact
        G += np.rint(X @ X.T).astype(np.int64)
    return G


def causal(r, th):
    n = r.shape[1]
    pid, k, ok = np.zeros(n, dtype=np.int64), 1, True
    for t in range(r.shape[0]):
        size = np.bincount(pid, minlength=k)
        ths = np.rint(np.bincount(pid, weights=th[t], minlength=k)).astype(np.int64)
        ok &= bool(np.all(ths[pid] == th[t].astype(np.int64) * size[pid]))
        key = 2 * pid + (r[t] > 0)
        present = np.bincount(key, minlength=2 * k) > 0
        pid, k = (np.cumsum(present) - 1)[key], int(present.sum())
    return ok


def accounts(tag, r, th):
    """Solvency, gain and gap at every date; affine in c, so c=0 and c=1/2 decide."""
    T, n = r.shape
    z = np.zeros(n, dtype=np.int32)
    gain, tvt, tvr, mis, pt, pr = z.copy(), z.copy(), z.copy(), z.copy(), z, z
    solv = late = gap = True
    for t in range(1, T + 1):
        x, v = r[t - 1].astype(np.int32), th[t - 1].astype(np.int32)
        gain += v * x
        tvt += np.abs(v - pt)
        tvr += np.abs(x - pr)
        mis += (v != 0) & (v != x)
        pt, pr = v, x
        p0, p1 = gain, 2 * gain - tvt - np.abs(v)              # P at c=0 ; 2P at c=1/2
        q1 = 2 * t - tvr - 1                                   # 2Q at c=1/2
        solv &= p0.min() >= 0 and p1.min() >= 0
        if t >= 20:
            late &= p0.min() >= 3 and p1.min() >= 6
        # claimed: Q-P <= 8 + 2c + 2(1-2c) M
        gap &= bool(np.all(t - p0 <= 8 + 2 * mis) and np.all(q1 - p1 <= 18))
    check(f"{tag}: solvent at every date for all c", solv)
    check(f"{tag}: gain >= 3 from date 20 on for all c", late)
    check(f"{tag}: gap <= 8+2c+2(1-2c)M at every date for all c", gap)
    return mis


# ---------------------------------------------------------------- 1. exact phase
W1 = [2, 3, 1, 2]
idx = np.arange(1 << 18, dtype=np.int64)
f = fields(idx, W1 + [dim(i) for i in (1, 2, 3)])
r, th = phase1(*f[:4], f[4:])
check("exact phase through epoch 3: 548 dates, 2^18 atoms", r.shape == (548, 1 << 18))
check("  all means are 0", not r.sum(axis=1, dtype=np.int64).any())
check("  Gram matrix is the identity", np.array_equal(gram(r), (1 << 18) * np.eye(548, dtype=np.int64)))
check("  rule depends on the strict past only", causal(r, th))
mis = accounts("  exact phase", r, th)
miss = (th != 0) & (th != r)
per = [miss[a:b].sum(axis=0) for a, b in ((0, 20), (20, 68), (68, 164), (164, 548))]
check("  exactly one mistake in each of dates 21-68, 69-164, 165-548, none before",
      not per[0].any() and all(np.all(p == 1) for p in per[1:]) and np.all(mis == 3))
fl = np.argwhere(miss)
t_, a_ = fl[:, 0], fl[:, 1]
check("  every mistake is the middle of a constant predicted triple",
      np.all((t_ - 20) % 3 == 1) and np.all(th[t_ - 1, a_] == th[t_, a_]) and np.all(th[t_ + 1, a_] == th[t_, a_])
      and np.all(r[t_ - 1, a_] == th[t_, a_]) and np.all(r[t_ + 1, a_] == th[t_, a_]))
del r, th, fl, miss, per
g = fields(np.arange(1 << 13), W1 + [2, 3])
bad = gram(phase1(*g[:4], g[4:], repair=False)[0])
check("  negative control: without the repair the law is not pairwise fair",
      not np.array_equal(bad, (1 << 13) * np.eye(164, dtype=np.int64)))

# ---------------------------------------------------------------- 2. second phase, block rule
# rho = 1/4 on the 2^13 states left by two exact epochs: x = rho^2 H = 512, K = 2^(x/64) = 256.
H, rho, K = 1 << 13, Fr(1, 4), 256
u, A, q1, z1, y1, y2 = fields(np.arange(H), W1 + [2, 3])
early, _ = phase1(u, A, q1, z1, [y1, y2])
D = early.shape[0]
s = par(A & 1).astype(np.int64)
xi = np.unique(np.arange(H) >> 3, return_inverse=True)[1]     # H/8 values
check("state = rotation x sign x remainder, uniform", len(np.unique(xi)) == H // 8
      and np.all(np.bincount(4 * xi * 2 + 2 * u + (s > 0)) == 1))
rng = np.random.default_rng(20261225)
wp = rng.integers(0, 2, size=(4 * K, 4, H // 8)) * 2 - 1       # w'(u, remainder)
w = wp[:, u, xi] * s                                           # carriers
x = rho ** 2 * H
check("block count K = 2^floor(x/64); union bound < 1 (floating point)",
      K == 2 ** (x // 64) and math.log(64 * K * K + 32 * K * D) < float(x) / 16, f"x={x}")
n4 = H // 4
trip = np.repeat(np.arange(4 * K), 3)
pos = np.tile(np.arange(3), 4 * K)
G2 = np.zeros((12 * K, 12 * K), dtype=np.int64)               # sum over states and labels
C2 = np.zeros((D, 12 * K), dtype=np.int64)
eta = 0
for a in range(4):
    sel = u == a
    X = w[:, sel].astype(np.float32)
    B = np.rint(X @ X.T).astype(np.int64)
    E = np.rint(early[:, sel].astype(np.float32) @ X.T).astype(np.int64)
    eta = max(eta, int(np.abs(B - n4 * np.eye(4 * K, dtype=np.int64)).max()), int(np.abs(E).max()))
    pred = PAT[a ^ (trip % 4), pos].astype(np.int64)
    flip = ((a ^ (trip % 4)) == 0) & (pos == 1)                # sign reversed iff label = block
    fi = flip.astype(np.int64)
    # sum over the K labels of the product of the two reversal factors
    fac = K - 2 * (fi[:, None] + fi[None, :]) + 4 * np.outer(fi, fi) * (trip[:, None] == trip[None, :])
    G2 += B[np.ix_(trip, trip)] * np.outer(pred, pred) * fac
    C2 += E[:, trip] * pred[None, :] * (K - 2 * fi)[None, :]
tot = H * K
check("diagonal of the Gram matrix", np.all(np.diag(G2) == tot))
np.fill_diagonal(G2, 0)
m = max(int(np.abs(G2).max()), int(np.abs(C2).max()))
check("conditional carrier correlations <= rho", Fr(eta, n4) <= rho, f"max {eta/n4:.4f}")
check("all pair correlations of 3236 dates <= rho = 1/4 (exact integers)", Fr(m, tot) <= rho, f"max {m/tot:.4f}")
same = np.abs(G2[trip[:, None] == trip[None, :]]).max()
check("same-triple correlation is at most 1/(2K)", Fr(int(same), tot) <= Fr(1, 2 * K), f"max*2K={2*K*same/tot}")
check("means vanish", np.all(w.reshape(4 * K, H) @ np.stack([(u == a).astype(np.int64) for a in range(4)], 1) == 0))
del G2, C2, w, wp

# ---------------------------------------------------------------- 3. absorption, full enumeration
# one exact epoch, then second-phase epochs with 4 and 8 labels; label 0 absorbs in both.
Ks, abso = (4, 8), (1, 1)
n = 1 << 15
u, A, q1, z1, y1, l1, l2 = fields(np.arange(n), W1 + [2, 2, 3])
r, th = phase1(u, A, q1, z1, [y1])
rows, ths = list(r), list(th)
s = par(A & 1)
state = np.arange(n) & 1023
absorbed = np.zeros(n, dtype=bool)
absprob, epochs = [Fr(0)], []
for e, (kk, lab) in enumerate(zip(Ks, (l1, l2))):
    size = 1024 if e == 0 else 4096
    tab = rng.integers(0, 2, size=(4 * kk, size // 8)) * 2 - 1
    tab4 = rng.integers(0, 2, size=(4 * kk, 4, size // 8)) * 2 - 1
    st = state if e == 0 else (np.arange(n) & 4095)
    start = len(rows)
    for tr in range(4 * kk):
        b, j = divmod(tr, 4)
        c_ = tab4[tr, u, st >> 3].astype(np.int8) * s
        k0 = u ^ j
        real = np.where((k0 == 0) & (lab == b), 2, k0)
        for h in range(3):
            rows.append(np.where(absorbed, s, c_ * PAT[real, h]))
            ths.append(np.where(absorbed, s, c_ * PAT[k0, h]))
    epochs.append((start, len(rows), absorbed.copy()))
    absorbed = absorbed | (lab < abso[e])
    absprob.append(Fr(int(absorbed.sum()), n))
r, th = np.array(rows, dtype=np.int8), np.array(ths, dtype=np.int8)
check("absorption instance: 212 dates, 2^15 atoms", r.shape == (212, n), f"absorbed mass {absprob}")
check("  means vanish", not r.sum(axis=1, dtype=np.int64).any())
G = gram(r)
check("  exact phase uncorrelated", np.array_equal(G[:68, :68], n * np.eye(68, dtype=np.int64)))
ok, worst = True, 0
for e, (a0, a1, was) in enumerate(epochs):
    live = ~was
    p = absprob[e]
    # measured conditional correlation given 'not absorbed', any earlier or same-epoch date
    X = r[:a1, live].astype(np.float32)
    L = np.rint(X @ X[a0:].T).astype(np.int64)
    for t in range(a0, a1):
        L[t, t - a0] = 0
    e_live = Fr(int(np.abs(L).max()), int(live.sum()))
    block = np.abs(G[:a1, a0:a1]).copy()
    for t in range(a0, a1):
        block[t, t - a0] = 0
    ok &= Fr(int(block.max()), n) <= p + (1 - p) * e_live
    worst = max(worst, block.max() / n)
check("  |corr| <= p + (1-p) * live correlation, epoch by epoch", ok, f"max corr {worst:.3f}")
check("  rule depends on the strict past only", causal(r, th))
mis = accounts("  absorption instance", r, th)
miss = (th != 0) & (th != r)
check("  one mistake in dates 21-68, then one per live and none per absorbed epoch, on every path",
      not miss[:20].any() and np.all(miss[20:68].sum(axis=0) == 1)
      and all(np.array_equal(miss[a0:a1].sum(axis=0), (~w_).astype(np.int64)) for a0, a1, w_ in epochs)
      and np.array_equal(mis, 1 + sum((~w_).astype(np.int32) for _, _, w_ in epochs)))
check("  expected mistakes = 1 + sum(1-p)", Fr(int(mis.sum()), n) == 1 + sum(1 - p for p in absprob[:2]))

# Lemma 2 on this law: event = {few patterns}, windows of dates
cm = np.abs(G - np.diag(np.diag(G)))
ok = True
for (a0, a1) in ((0, 68), (68, 116), (116, 212), (0, 212)):
    rh = Fr(int(cm[a0:a1, a0:a1].max()), n)
    pats, inv, cnt = np.unique(r[a0:a1].T, axis=0, return_inverse=True, return_counts=True)
    for R in (1, 2, 3):
        top = np.sort(cnt)[-R:].sum()
        # exact form: some class of identical rows on the R most likely patterns
        sel = pats[np.argsort(cnt)[-R:]]
        mm = np.unique(sel.T, axis=0, return_counts=True)[1].max()
        ok &= mm * 2 ** R >= a1 - a0 and Fr(int(top), n) <= rh + Fr(1, int(mm))
check("few-pattern lemma P(E) <= rho + 1/m' on the enumerated law", ok)


# ---------------------------------------------------------------- 4. arithmetic
def ls(v):
    k = 0
    while v > 1:
        v, k = math.log2(v), k + 1
    return k


def ell(v):
    return math.log2(math.log2(max(v, 2)))


nn, prod, ok = [], 1, True
for i in range(1, 13):
    nn.append(2 ** (3 * 2 ** (i - 1) - 1))
    prev = nn[-2] if i > 1 else 0
    ok &= nn[-1] == 2 ** (i + 1) * prod and 2 * (nn[-1] - prev) >= nn[-1]
    for d in range(1, i + 1):
        q = math.prod(nn[d - 1:i - 1])
        ok &= q * 2 ** i * 4 ** (d - 1) <= nn[-1] - prev and q * 2 ** (i + 1) * 4 ** (d - 1) <= nn[-1]
    prod *= nn[-1]
check("phase-one deadlines and both first-hit bounds, i <= 12", ok)

ok = True
for a in range(0, 5):
    L0 = 3 * 2 ** a
    L1 = 2 ** (2 * L0 ** 2 + 1)
    v0 = 4 * L0 ** 2 + 5
    e2 = 2 * L1 ** 2 + 1                                       # L_2 = 2^e2
    ok &= ls(L1) + 1 <= 2 + ls(v0)                             # log* m_1
    ok &= 2 + ls(e2) <= 3 + ls(v0)                             # log* m_2
    ok &= 3 + ls(2 * e2 + 2) <= 4 + ls(v0)                     # log* m_3
    lo = 1 if a == 0 else nn[a - 1]
    hi = nn[a] - 1
    for xinv in (lo, (lo + hi) // 2, hi):
        ok &= L0 <= 2 * math.log2(xinv) + 3 and ls(v0) <= ls(xinv) + 4
    # counting bound: prefixes with at most L0 mistakes among the first 2^L0 dates
    if a <= 2:
        M0 = 2 ** L0
        ok &= sum(math.comb(M0, i) for i in range(L0 + 1)) <= 2 ** (2 * L0 ** 2)
check("tower deadlines: log* bookkeeping (floating point) and counting bound (exact)", ok)
# L_1 >= 2^19 and L_i/2 grows by at least 1, so the terms 2^(1-L_i/2) at least halve and
# their sum is at most twice the first one, 2 * 2^(1-2^18) = 4 / 2^(2^18).
L1 = 2 ** (2 * 3 ** 2 + 1)
check("tail of tower errors <= 4/2^(2^18) < 1/100 (exact integers)", L1 == 2 ** 19 and 400 < 2 ** (L1 // 2))

ok, seen = True, []
for rho in (Fr(1), Fr(9, 10), Fr(1, 2), Fr(1, 4), Fr(1, 10), Fr(1, 16), Fr(1, 100), Fr(1, 256)):
    I = 3
    while 2 ** I < 4 * math.log2(1 / rho) - 1e-12:
        I += 1
    H1 = 2 ** (2 ** I + I + 7)
    x1 = rho ** 2 * H1
    e1 = x1.numerator // x1.denominator // 64                  # log2 K_1
    N = [2 ** dim(i) for i in range(1, I + 1)]
    D1 = 20 + 12 * sum(N)
    ok &= I <= 3 + ell(1 / rho) + 1e-9 and x1 >= 2 ** 14 and D1 <= 2 ** e1 and 12 * N[-1] > 1 / rho
    ok &= Fr(1, 2 ** (e1 + 1)) <= rho
    ok &= math.log(96) + 2 * e1 * math.log(2) < float(x1) / 16
    # next epoch: log2 x_2 >= log2 x_1 + e1 - 3 >= x_1/128
    ok &= math.log2(x1) + e1 - 3 >= float(x1) / 128
    ok &= x1 / 128 >= 1 / rho
    seen.append((str(rho), I, e1))
check("second-phase parameters at eight tolerances (partly floating point)", ok, f"(rho, I, log2 K_1) = {seen}")
low = 2 * (math.log2(3) + 12 / 7 + 0.01 + 6)
upp = 8 + 2 * 5.01
check("constants: lower and upper offset below 19 (floating point)", low < 19 and upp < 19, f"{low:.3f}, {upp:.3f}")

R = np.random.default_rng(7)
ok = True
for _ in range(20000):                                         # positions in quarters, c = k/8
    mlen = int(R.integers(1, 9))
    rr = [int(v) for v in R.choice((-4, 4), mlen)]
    tt = [int(v) for v in R.integers(-4, 5, mlen)]
    tv = lambda v: sum(abs(p - q) for p, q in zip(v, [0] + v)) + abs(v[-1])
    er = sum(abs(p - q) for p, q in zip(rr, tt))
    ok &= all(8 * er - k * (tv(rr) - tv(tt)) >= (8 - 2 * k) * er for k in range(5))
check("pathwise inequality Q-P >= (1-2c) sum|r-theta| (20000 cases)", ok)

print("ALL CHECKS PASSED" if not FAILS else f"{FAILS} CHECK(S) FAILED")
sys.exit(1 if FAILS else 0)
