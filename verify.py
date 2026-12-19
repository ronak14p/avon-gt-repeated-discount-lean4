#!/usr/bin/env python3
"""Independent exact checks and deterministic TeX vector graphics. Standard library only."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from hashlib import sha256

ROOT = Path(__file__).resolve().parent
ZERO, ONE = F(0), F(1)
if not __debug__:
    raise SystemExit("Assertions must be enabled")


def solve(rows, d, policy):
    """Solve (I-dP)v = u by Gauss-Jordan. Each branch lists (probability, state)."""
    n = len(rows)
    matrix = []
    for i, a in enumerate(policy):
        u, branch = rows[i][a]
        row = [F(i == j) for j in range(n)] + [F(u)]
        assert sum(p for p, _ in branch) == 1
        for p, j in branch:
            assert 0 <= p <= 1
            row[j] -= d*p
        matrix.append(row)
    for j in range(n):
        pivot = next(i for i in range(j, n) if matrix[i][j])
        matrix[j], matrix[pivot] = matrix[pivot], matrix[j]
        scale = matrix[j][j]
        matrix[j] = [x/scale for x in matrix[j]]
        for i in range(n):
            if i != j and matrix[i][j]:
                f = matrix[i][j]
                matrix[i] = [x-f*y for x, y in zip(matrix[i], matrix[j])]
    return [row[-1] for row in matrix]


counts = dict(machines=0, inequalities=0, policies=0, tft=0, roots=0, power_tests=0)


def evaluate(rows, d, enumerate_all=False):
    v = solve(rows, d, [0]*len(rows))
    gains = []
    for i, pair in enumerate(rows):
        for a, (u, branches) in enumerate(pair):
            diff = u + d*sum(p*v[j] for p, j in branches) - v[i]
            if a == 0:
                assert diff == 0
            else:
                gains.append(diff)
    counts['machines'] += 1
    counts['inequalities'] += len(gains)
    if enumerate_all:
        best = v[:]
        for policy in product((0, 1), repeat=len(v)):
            best = list(map(max, best, solve(rows, d, policy)))
            counts['policies'] += 1
        assert (best == v) == (max(gains) <= 0)
    return v, gains


def w(b, k, d):
    r = d*(1-b)
    return d*(1-r**k)/(1-r) if r != 1 else d*k


def reset(k, d, B, g, h, a, q, b, e, exhaustive=False):
    R = F(7, 3)
    rows = []
    for i in range(k+1):
        pay = (R-B, R-B-h) if i else (R, R+g)
        rate = (b, e) if i else (a, q)
        rows.append([(u, [(p, k), (1-p, max(0, i-1))]) for u, p in zip(pay, rate)])
    v, gains = evaluate(rows, d, exhaustive)
    W = w(b, k, d)
    den = 1+(a-b)*W
    assert den > 0 and d*(v[0]-v[k]) == W*B/den
    assert gains[0] == g-(q-a)*W*B/den
    for i in range(1, k+1):
        assert gains[i] == -h+(b-e)*(W-w(b, i-1, d))*B/den
    assert max(gains[1:]) == gains[1]
    lower = (q-a)*B+(b-a)*g
    upper = (b-e)*B+(b-a)*h
    ok = max(gains) <= 0
    assert ok == (g <= lower*W and upper*W <= h)
    return ok


def copy(d, B, g, h):
    rows = []
    for i, j in product((0, 1), repeat=2):
        pair = []
        for a in (i, 1-i):
            u = (-B if a else -B-h) if j else (g if a else ZERO)
            pair.append((u, [(ONE, 2*j+a)]))
        rows.append(pair)
    _, gains = evaluate(rows, d, True)
    assert (max(gains) <= 0) == (d == g/(B+g) == h/(B+h))
    counts['tft'] += 1


b, x, y = F(1, 4), F(9, 10), F(23, 25)
C = 1+(1-b)*x
z = y/C
floor = x/C


def bracket(k, target):
    lo, hi = ZERO, ONE
    assert w(b, k, lo) < target < w(b, k, hi)
    for _ in range(80):
        mid = (lo+hi)/2
        if w(b, k, mid) < target:
            lo = mid
        else:
            hi = mid
    assert w(b, k, lo) < target <= w(b, k, hi) and hi-lo == F(1, 2**80)
    counts['roots'] += 1
    return lo, hi


def checks():
    assert (floor, z) == (F(36, 67), F(184, 335))
    for d in sorted({F(i, 20) for i in range(1, 20)} | {F(1, 3), F(2, 3), F(3, 7)}):
        for B, g, h in product((ONE, F(2)), (F(1, 2), ONE, F(3, 2)), (F(1, 2), ONE)):
            copy(d, B, g, h)
            for a, q in [(ZERO, ONE), (F(1, 10), F(9, 10)), (F(1, 4), F(1, 3))]:
                A = (q-a)*B-a*g
                assert reset(1, d, B, g, h, a, q, ONE, ONE) == (g <= d*(A+g))
                for k in (1, 2, 4):
                    assert reset(k, d, B, g, h, a, q, ZERO, ZERO) == (g <= A*w(ZERO, k, d))
    for k, d, yy in product(range(1, 9), sorted({F(i, 50) for i in range(1, 50)}
                              | {z, floor, F(9, 10), F(23, 25), F(11, 20), F(27, 50)}),
                              (x, y, F(6, 5))):
        args = [(F(9, 82), F(1, 4)), (F(1, 10), yy/(10-2*yy))]
        results = [reset(k, d, ONE, g, h, F(1, 20), F(3, 20), b, F(3, 20), k <= 3)
                   for g, h in args]
        assert all(results) == (x <= w(b, k, d) <= yy)
    for bb, xx, yy, n in product([F(1, 10), b, F(1, 2), F(3, 4)],
                                  [F(1, 2), x, F(3, 2), F(2)], [y, ONE, F(5, 3), F(9, 4)], range(1, 31)):
        c = 1+(1-bb)*xx
        zz = yy/c
        if xx < yy and zz < 1:
            assert (xx <= w(bb, n, zz)) == (yy*((1-bb)*zz)**n <= c*(yy-xx))
            counts['power_tests'] += 1
    assert w(b, 3, z) < x <= w(b, 4, z)
    pairs = [(bracket(k, x), bracket(k, y)) for k in range(1, 10)]
    for j, (low, high) in enumerate(pairs[:-1], 1):
        assert floor < low[0] < high[0]
        assert (pairs[j][1][1] < low[0]) == (j < 4)
        assert (pairs[j][1][0] > low[1]) == (j >= 4)
    return pairs


def dec(v, n=4):
    t = round(v*10**n)
    return f"{t//10**n}.{t%10**n:0{n}d}"


class Picture:
    def __init__(self, height):
        self.src = [r'\setlength{\unitlength}{1pt}', rf'\begin{{picture}}(402,{height})']
    def bar(self, X, Y, width, height, color):
        self.src.append(rf'\put({dec(X)},{dec(Y)}){{\color{{{color}}}\rule{{{dec(width)}pt}}{{{dec(height)}pt}}}}')
    def text(self, X, Y, s, align=''):
        self.src.append(rf'\put({dec(X)},{dec(Y)}){{\makebox(0,0)[{align}]{{\footnotesize {s}}}}}')
    def finish(self):
        return '\n'.join(self.src+[r'\end{picture}', ''])


def noise():
    f = Picture(174)
    for j in range(5):
        f.bar(36, 24+32*j, 349, F(2, 5), 'grid')
        f.text(30, 24+32*j, f'{10*j}\\%', 'r')
    for j in range(6):
        f.text(36+69*j, 13, dec(F(j, 5), 1) if j < 5 else r'$1^-$')
    for n, color in [(None, 'pale'), (4, 'sea'), (2, 'jade'), (1, 'ink')]:
        for j in range(345):
            d = F(2*j+1, 690)
            W = w(ZERO, n, d) if n else d/(1-d)
            cap = (1-F(1, 2)/W)*F(2, 5)
            if cap > 0:
                assert (1-F(5, 2)*cap)*W == F(1, 2)
                f.bar(36+j, 24, F(101, 100), 320*cap, color)
    for pos, col, label in [(44,'ink','$k=1$'),(123,'jade','$k=2$'),(199,'sea','$k=4$'),(280,'pale','Grim')]:
        f.bar(pos, 162, 10, 6, col)
        f.text(pos+15, 165, label, 'l')
    f.text(394, 13, r'$\delta$')
    return f.finish()


def intervals(pairs):
    f = Picture(202)
    for y0, L, R, start, end, ticks in [
        (143, F(1, 2), ONE, 1, 3, [F(i, 10) for i in range(5, 11)]),
        (21, F(535, 1000), F(575, 1000), 3, 8, [F(i, 1000) for i in range(535, 576, 10)])]:
        def X(t):
            return 38+340*(t-L)/(R-L)
        for tick in ticks:
            f.bar(X(tick), y0, F(1, 2), (end-start+1)*14+8, 'grid')
            f.text(X(tick), y0-8, dec(tick, 1 if start == 1 else 3))
        for k in range(start, end+1):
            yl = y0+8+14*(end-k)
            lo, hi = [sum(a)/2 for a in pairs[k-1]]
            f.text(30, yl+3, f'$k={k}$','r')
            f.bar(X(lo), yl, X(hi)-X(lo), 6, 'ink' if k < 4 else 'jade')
        f.bar(X(floor), y0, F(6, 5), (end-start+1)*14+8, 'rust')
        f.text(393, y0-8, r'$\delta$')
    f.text(38, 119, r'Enlargement near the accumulation point', 'l')
    return f.finish()


def main():
    pairs = checks()
    tab = []
    for k, pair in enumerate(pairs[:6], 1):
        assert all(dec(lo, 6) == dec(hi, 6) for lo, hi in pair)
        tab.append(f"{k} & {dec(pair[0][0],6)} & {dec(pair[1][0],6)} & " +
                   ("separate" if k < 4 else "overlap") + r" \\")
    assets = {'phase.tex': noise(), 'windows.tex': intervals(pairs),
              'endpoints.tex': '\n'.join(tab)+'\n'}
    print('PASS exact Fraction checks')
    print(' '.join(f'{k}={v}' for k, v in counts.items()))
    print(f'first=1 first_overlap=4 components=4 infimum={floor} overlap_cut={z}')
    for name, src in assets.items():
        raw = src.encode('ascii')
        (ROOT/name).write_bytes(raw)
        print(sha256(raw).hexdigest(), name)


if __name__ == '__main__':
    main()
