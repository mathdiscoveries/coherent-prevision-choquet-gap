"""Hermetic exact computations for the coherent-prevision Choquet-gap paper.

Probability and gap calculations use exact fractions (`fractions.Fraction`).
For decimal output, dec divides at 40-digit precision in Decimal and then
rounds down or up to four decimal places. Credal sets are
polytopes given by their vertex lists, so a lower probability is the minimum
of a linear function over the vertices. Nothing here reads the manuscript.
"""

# Standard Library
from decimal import ROUND_CEILING
from decimal import ROUND_FLOOR
from decimal import Decimal
from decimal import localcontext
from fractions import Fraction as Fr
from math import factorial
from math import lcm

# First Party
from ouropen_emit import Emitter

QUANT = Decimal('0.0001')
N_MAX = 9  # attainment family checked on n = 2..N_MAX states
R_MAX = 3  # replicated family checked in full for r = 1..R_MAX
R_MONO = 7 * 7  # a_r monotonicity checked for r = 0..R_MONO

WITNESS_LINES = 9  # lines printed in the Section 6 witness box


def witness():
    """Return the gap from the Section 6 witness calculation (r = 2)."""
    r = 2; a = Fr(r, r + 1); n = r + 2  # noqa: E702
    f = [1 - a**j for j in range(r + 1)] + [Fr(1)]
    V = [[a**(r-j)*(i == j) + (1 - a**(r-j))*(i == n-1) for i in range(n)]
         for j in range(r + 1)]
    L = min(sum(p * x for p, x in zip(v, f)) for v in V)
    C = sum((f[i] - f[i-1]) * min(sum(v[i:]) for v in V) for i in range(1, n))
    return L - C  # equals (r/(r+1))**(r+1)


def a_r(r):
    """The extremal constant (r/(r+1))^(r+1); a_0 = 0."""
    return Fr(r, r + 1)**(r + 1)


def dec(x, rounding):
    """Four-decimal rendering of an exact rational, rounded as stated."""
    with localcontext() as ctx:
        ctx.prec = 40
        val = Decimal(x.numerator) / Decimal(x.denominator)
        return val.quantize(QUANT, rounding=rounding)


def inv_e_bounds():
    """Rational bounds lo < 1/e < hi from the exponential series of e."""
    K = 9
    s = sum(Fr(1, factorial(k)) for k in range(K + 1))
    tail = Fr(1, factorial(K) * K)  # sum_{k>K} 1/k! < 1/(K! K)
    return 1 / (s + tail), 1 / s


def lower_prob(V, A):
    """min over the vertices V of p(A); exact for the polytope conv(V)."""
    return min(sum(v[i] for i in A) for v in V)


def lower_prev(V, f):
    return min(sum(p * x for p, x in zip(v, f)) for v in V)


def choquet(n, P, f):
    """Canonical Choquet integral over the sorted distinct values of f."""
    vals = sorted(set(f))
    out = vals[0] * P(tuple(range(n)))
    for lo, hi in zip(vals, vals[1:]):
        out += (hi - lo) * P(tuple(i for i in range(n) if f[i] >= hi))
    return out


def events(n):
    for mask in range(1 << n):
        yield tuple(i for i in range(n) if mask >> i & 1)


def tv(p, q):
    return sum(abs(x - y) for x, y in zip(p, q)) / 2


def family(r):
    """Explicit construction on n = r + 2 states (Section 3)."""
    a = Fr(r, r + 1)
    n = r + 2
    f = [1 - a**j for j in range(r + 1)] + [Fr(1)]
    V = []
    for j in range(r + 1):
        v = [Fr(0)] * n
        v[j] += a**(r - j)
        v[n - 1] += 1 - a**(r - j)
        V.append(v)
    q = [a**r] + [a**(r - j) * (1 - a) for j in range(1, r + 1)] + [Fr(0)]
    return a, n, f, V, q


def check_family(e, r):
    """Check every identity of the attainment theorem on n = r + 2 states."""
    a, n, f, V, q = family(r)
    P = lambda A: lower_prob(V, A)  # noqa: E731
    L = lower_prev(V, f)
    C = choquet(n, P, f)
    target = a_r(r)
    e.check(f'family_r{r}_prob', all(x >= 0 for x in q) and sum(q) == 1)
    e.check(f'family_r{r}_L', L == 1 - a**r, f'L={L}')
    e.check(f'family_r{r}_C', C == 1 - a**r - a**(r + 1), f'C={C}')
    e.check(f'family_r{r}_gap', L - C == target, f'gap={L - C}')
    n_ev = 0
    for A in events(n):
        n_ev += 1
        e.check(f'family_r{r}_core_{A}', sum(q[i] for i in A) >= P(A))
    Eq = sum(x * y for x, y in zip(q, f))
    e.check(f'family_r{r}_Eq', Eq == C, f'Eq={Eq}')
    mix = [sum(v[i] for v in V) / (r + 1) for i in range(n)]
    e.check(f'family_r{r}_tv', tv(mix, q) == target, f'tv={tv(mix, q)}')
    # Lower bound on TV: E_p f - E_q f <= TV(p, q) at every vertex.
    e.check(f'family_r{r}_tvlb',
            all(sum(x * y for x, y in zip(v, f)) - Eq >= target for v in V))
    return n_ev


def lift(V, f, num, den):
    """Cyclic replication: block i of size den[i], value num[i]/den[i]."""
    n = len(f)
    blocks = []
    pos = 0
    for i in range(n):
        blocks.append(list(range(pos, pos + den[i])))
        pos += den[i]
    N = pos
    Vt = []
    for v in V:
        w = [Fr(0)] * N
        for i in range(n):
            for w_idx in blocks[i]:
                w[w_idx] = v[i] / den[i]
        Vt.append(w)
    ft = [Fr(0)] * N
    for i in range(n):
        for w_idx in blocks[i]:
            ft[w_idx] = Fr(num[i], den[i])
    return N, blocks, Vt, ft


def check_replication(e, r):
    """Lift the family of size r + 2 and check every replication identity."""
    a, n, f, V, _ = family(r)
    den = [(r + 1)**j for j in range(r + 1)] + [1]
    num = [(r + 1)**j - r**j for j in range(r + 1)] + [1]
    e.check(f'rep_r{r}_values', all(Fr(num[i], den[i]) == f[i] for i in range(n)))
    N, blocks, Vt, ft = lift(V, f, num, den)
    e.check(f'rep_r{r}_N', N == 2 + sum((r + 1)**j for j in range(1, r + 1)))
    L = lower_prev(V, f)
    C = choquet(n, lambda A: lower_prob(V, A), f)
    Ct = choquet(N, lambda A: lower_prob(Vt, A), ft)
    e.check(f'rep_r{r}_choquet', Ct == C, f'{Ct} vs {C}')
    e.check(f'rep_r{r}_Lt', lower_prev(Vt, ft) == L)
    D = lcm(*den)
    avg = [Fr(0)] * N
    for s in range(D):
        B = []
        for i in range(n):
            for t, w_idx in enumerate(blocks[i]):
                if (t - s) % den[i] < num[i]:
                    B.append(w_idx)
        Bset = set(B)
        for i in range(n):
            hit = sum(1 for w_idx in blocks[i] if w_idx in Bset)
            e.check(f'rep_r{r}_count_{s}_{i}', hit == num[i])
        e.check(f'rep_r{r}_PB_{s}', lower_prob(Vt, B) == L)
        for w_idx in B:
            avg[w_idx] += Fr(1, D)
    e.check(f'rep_r{r}_average', avg == ft)
    return N, L - C


def main() -> None:
    e = Emitter()

    # Extremal constants a_r = (r/(r+1))^(r+1) and the 1/e comparison.
    lo, hi = inv_e_bounds()
    e.check('inv_e_bounds', lo < hi and hi - lo < Fr(QUANT))
    seq = [a_r(r) for r in range(R_MONO + 1)]
    e.check('a_r_increasing', all(x < y for x, y in zip(seq, seq[1:])))
    e.check('a_r_below_inv_e', seq[-1] < lo)
    # Direct form of the Section 3 claim: a_49 lies below 0.3678, the
    # four-decimal lower bound printed for 1/e.
    e.check('a_49_below_3678', a_r(R_MONO) < Fr(3678, 10000)
            and dec(lo, ROUND_FLOOR) == Decimal('0.3678'))
    e.emit('mono_rmax', len(seq) - 1,
           note='input_param: a_r increasing and below 1/e for r <= this')
    e.emit('inv_e_lo', dec(lo, ROUND_FLOOR), tex=str(dec(lo, ROUND_FLOOR)),
           note='1/e rounded down to four decimals')
    e.emit('inv_e_hi', dec(hi, ROUND_CEILING), tex=str(dec(hi, ROUND_CEILING)),
           note='1/e rounded up to four decimals')
    rows = []
    for n in range(2, N_MAX):
        x = a_r(n - 2)
        rows.append(f'{n} & ${x.numerator}/{x.denominator}$ & '
                    f'{dec(x, ROUND_FLOOR)} & {dec(x, ROUND_CEILING)} \\\\')
    e.emit_table('bound_rows', '\n'.join(rows))
    e.emit('ub_k3', a_r(1), tex='1/4', note='((k-2)/(k-1))^(k-1) at k=3')
    e.emit('ub_k4', a_r(2), note='((k-2)/(k-1))^(k-1) at k=4')
    e.emit('ub_k5', a_r(3), note='((k-2)/(k-1))^(k-1) at k=5')
    e.emit('ub_k4_lo', dec(a_r(2), ROUND_FLOOR),
           tex=str(dec(a_r(2), ROUND_FLOOR)), note='8/27 rounded down')
    e.emit('ub_k4_hi', dec(a_r(2), ROUND_CEILING),
           tex=str(dec(a_r(2), ROUND_CEILING)), note='8/27 rounded up')
    e.emit('table_nmax', N_MAX - 1, note='last n in the bound table')

    # Attainment family, every event checked.
    total_events = 0
    for r in range(N_MAX - 1):
        total_events += check_family(e, r)
    e.emit('attain_nmax', N_MAX, note='family checked for n = 2..N_MAX')
    e.emit('attain_events', total_events, note='events checked for core')

    # Four-state pure-event example: M = conv{(1/2,0,0,1/2),(0,1/2,1/2,0)}.
    h = Fr(1, 2)
    V4 = [[h, 0, 0, h], [0, h, h, 0]]
    f4 = [Fr(0), h, h, Fr(1)]
    P4 = lambda A: lower_prob(V4, A)  # noqa: E731
    L4 = lower_prev(V4, f4)
    C4 = choquet(4, P4, f4)
    e.check('ex4_L', L4 == h)
    e.check('ex4_C', C4 == Fr(1, 4))
    e.check('ex4_E_lower', P4((1, 3)) == h and P4((2, 3)) == h)
    e.check('ex4_decomp', all(
        f4[i] == h * ((i in (1, 3)) + (i in (2, 3))) for i in range(4)))
    e.emit('ex4_gap', L4 - C4, tex='1/4', note='E - C on the 4-state example')

    # Replicated family: exact pure-event gaps.
    for r in range(1, R_MAX + 1):
        N, gap = check_replication(e, r)
        e.check(f'rep_r{r}_gap', gap == a_r(r))
        e.emit(f'rep_states_r{r}', N, note=f'N_r at r={r}')
        e.emit(f'rep_gap_r{r}', gap, note=f'pure-event gap at r={r}')
    r4 = R_MAX + 1
    e.emit(f'rep_states_r{r4}', 2 + sum((r4 + 1)**j for j in range(1, r4 + 1)),
           note='N_r at r=4 from the closed formula')
    e.emit('rep_rmax', R_MAX, note='replication checked in full up to r')

    # Evaluate the Section 6 witness as a function.
    out = witness()
    e.check('witness_output', out == a_r(2), f'{out}')
    e.emit('witness_out', out, note='printed by the witness box')
    e.emit('witness_lines', WITNESS_LINES,
           note='input_param: lines in the Section 6 witness box')
    e.save()


if __name__ == '__main__':
    main()
