"""Enumerate the exact first phase of the law and check the constants.

The first phase through epoch 3 has 548 dates on 2^18 equally likely
inputs. A sign is stored as one integer whose bit w is 1 when the sign is
-1 on input w, so a product of two signs is one exclusive or.
"""
# Standard Library
from fractions import Fraction
from math import log2

# First Party
from ouropen_emit import Emitter


class FirstPhase:
    """Signs and predictions of the first phase on all inputs."""

    def __init__(self, epochs):
        self.width = [2**(i - 1) + 1 for i in range(1, epochs + 1)]
        self.bits = 8 + sum(self.width)
        self.size = 1 << self.bits
        self.full = (1 << self.size) - 1
        coords = [self.coordinate(k) for k in range(self.bits)]
        self.u, self.a, self.q = coords[:2], coords[2:5], coords[5]
        self.z, self.y, at = coords[6:8], [], 8
        for d in self.width:
            self.y.append(coords[at:at + d])
            at += d
        self.signs, self.rule = [], []
        self.seeds()
        q, z = self.q, self.z
        for y in self.y:
            self.epoch(q, z, y)
            q, z = y[0], z + y[1:]

    def coordinate(self, k):
        """The inputs whose bit k is 1."""
        run = ((1 << (1 << k)) - 1) << (1 << k)
        length = 2 << k
        while length < self.size:
            run |= run << length
            length *= 2
        return run

    def walsh(self, b, bits):
        out = 0
        for k, x in enumerate(bits):
            if b >> k & 1:
                out ^= x
        return out

    def equal(self, b, bits):
        out = self.full
        for k, x in enumerate(bits):
            out &= x if b >> k & 1 else self.full ^ x
        return out

    def triple(self, carrier, true, guess):
        """Append a triple. Entry p is negated for the class p + 1."""
        for p in range(3):
            self.signs.append(carrier ^ true[p + 1])
            self.rule.append(carrier ^ guess[p + 1])

    def seeds(self):
        u, a, z = self.u, self.a, self.z
        self.signs += [u[0], u[1], a[0], a[1], a[2], z[0], z[1],
                       self.q ^ a[2]]
        self.rule += [None] * 8
        for j in range(4):
            classes = [self.equal(k ^ j, u) for k in range(4)]
            self.triple(self.walsh(j, a) ^ z[0] ^ z[1], classes, classes)

    def epoch(self, q, z, y):
        n = 1 << len(y)
        for b in range(n):
            repair = self.equal(0, z) if b == 0 else self.equal(b - 1, y)
            hit = self.equal(b, y)
            for j in range(4):
                alpha = j if b == 0 else 4 + j
                carrier = q ^ self.walsh(alpha, self.a) ^ self.walsh(b, z)
                base = [self.equal(k ^ j, self.u) for k in range(4)]
                guess = [base[0] | base[2] & repair, base[1],
                         base[2] & ~repair, base[3]]
                true = list(guess)
                true[0] = guess[0] & ~(base[0] & hit)
                true[2] = guess[2] | base[0] & hit
                self.triple(carrier, true, guess)


def on_every_input(law):
    """Test each property on every input and return one result for each.

    The first 20 dates have no mistake. Epoch i has 12 * 2**width dates.
    """
    size, dates = law.size, len(law.signs)
    rows = [format(s, f'0{size}b') for s in law.signs]
    plays = [None if s is None else format(s, f'0{size}b') for s in law.rule]
    ends = [20]
    for d in law.width:
        ends.append(ends[-1] + 12 * 2**d)
    held = dict(causal=True, solvent=True, gap_bound=True,
                one_mistake_in_each_epoch=ends[-1] == dates)
    seen = {}
    for w in range(size):
        r = [1 if row[w] == '0' else -1 for row in rows]
        th = [0 if row is None else (1 if row[w] == '0' else -1)
              for row in plays]
        past = 1
        gain = vr = vt = mistakes = 0
        wrong = []
        for t in range(dates):
            if seen.setdefault(past, th[t]) != th[t]:
                held['causal'] = False
            past = 2 * past + (r[t] == 1)
            vr += abs(r[t] - (r[t - 1] if t else 0))
            vt += abs(th[t] - (th[t - 1] if t else 0))
            gain += th[t] * r[t]
            n = t + 1
            if th[t] != 0 and th[t] != r[t]:
                mistakes += 1
                wrong.append(n)
            # Twice the net gain at c = 1/2, the smallest over all costs.
            solvent = 2 * gain - vt - abs(th[t])
            if solvent < 0 or (n >= 20 and solvent < 6):
                held['solvent'] = False
            # Both sides are affine in c, so c = 0 and c = 1/2 suffice.
            zero = n - gain
            half = 2 * zero - (vr + 1) + (vt + abs(th[t]))
            if n >= 9 and (zero > 8 + 2 * mistakes or half > 18):
                held['gap_bound'] = False
            if n <= 8 and (zero > 8 or half > 16):
                held['gap_bound'] = False
        # Exactly one mistake in each epoch on this input, and no other.
        if len(wrong) != len(law.width) or not all(
                a < n <= b for a, n, b in zip(ends, wrong, ends[1:])):
            held['one_mistake_in_each_epoch'] = False
    return held


def log_star(x):
    k = 0
    while x > 1:
        x, k = log2(x), k + 1
    return k


out = Emitter()
law = FirstPhase(3)
half = law.size // 2
out.check('three_epochs_548_dates', len(law.signs) == 548)
out.check('inputs_two_to_the_18', law.size == 2**18)
out.check('means_vanish', all(s.bit_count() == half for s in law.signs))
out.check('all_pairs_uncorrelated',
          all((s ^ t).bit_count() == half
              for i, s in enumerate(law.signs) for t in law.signs[:i]))
short = FirstPhase(2)
out.check('two_epochs_164_dates', len(short.signs) == 164)
out.check('two_epochs_on_all_inputs', short.size == 2**13)
for name, holds in on_every_input(short).items():
    out.check(f'two_epochs_{name}', holds)

log3 = log2(3)
out.check('lower_constant', log3 + 12 / 7 + 6.01 < 9.31 < 9.4)
out.check('claim_a_sum',
          Fraction(3, 2) / (1 - Fraction(1, 8)) == Fraction(12, 7))
out.check('exact_case_lower', 2 * (log3 + 12 / 7) < 6.6)
out.check('hoeffding_exponent', 1 / 16 - 0.6931472 / 32 > 1 / 25)
out.check('hoeffding_count', 96 * 2.718281**(-2**14 / 25) < 1)
out.check('deadlines',
          [2**(3 * 2**(i - 1) - 1) for i in (1, 2, 3)] == [4, 32, 2048])
out.check('log_star_values',
          [log_star(x) for x in (1, 2, 4, 16, 65536)] == [0, 1, 2, 3, 4])
out.emit('dates_three', str(len(law.signs)),
         note='Dates of the exact phase through epoch 3.')
out.emit('dates_two', str(len(short.signs)),
         note='Dates of the exact phase through epoch 2.')
out.save()
