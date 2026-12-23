#!/usr/bin/env python3
"""Independent finite checks. No asymptotic inference uses these samples."""
from fractions import Fraction
from math import comb, isqrt, lcm, prod


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def primes(n):
    return [p for p in range(2, n + 1)
            if all(p % j for j in range(2, isqrt(p) + 1))]


def block(u, k):
    return prod(range(u + 1, u + k + 1))


def vp(value, p):
    count = 0
    while value % p == 0:
        value //= p
        count += 1
    return count


def carries(n, m, k, p, strict=False):
    q = p
    differences = []
    while q <= m + k:
        def carry(u):
            return int(u % q + k % q >= q + int(strict))
        differences.append(carry(m) - carry(n))
        q *= p
    return differences


def grid():
    count = tested = single = 0
    failures = {}
    ps = primes(128)
    for k in range(2, 27):
        for n in range(29):
            lo = block(n, k)
            for m in range(n + k, n + 2*k + 15):
                count += 1
                hi = block(m, k)
                r = Fraction(hi, lo)
                check(r == Fraction(comb(m+k, k), comb(n+k, k)), k, n, m)
                den = 1
                check(m+k <= 128)
                for p in ps:
                    if p > m+k:
                        break
                    v = vp(hi, p) - vp(lo, p)
                    terms = carries(n, m, k, p)
                    tested += 1
                    check(v == sum(terms), k, n, m, p)
                    den *= p**max(0, -v)
                    if terms[0] == -1 and not any(terms[1:]):
                        check(v == -1)
                        single += 1
                    if terms[0] == -1 and v >= 0:
                        failures.setdefault("discard higher powers", (k, n, m, p))
                    if "strict carries" not in failures and v != sum(carries(n, m, k, p, True)):
                        failures["strict carries"] = (k, n, m, p)
                check(den == r.denominator, k, n, m)
    check(len(failures) == 2 and single > 0)
    print(f"PASS {count} ratios, {tested} valuations, {single} one-carry witnesses")
    for label, (k, n, m, p) in failures.items():
        print(f"Rejected {label}: {k=}, {n=}, {m=}, {p=}")


def central():
    cases = 0
    for M in range(2, 101):
        for s in range(M):
            k = M - s
            r = Fraction(comb(2*M, M), comb(M+s, s))
            check(r == Fraction(block(M+s, k), block(s, k)))
            if k == 1:
                check(r == 2)
            elif r.denominator == 1:
                check(prod(range(k-1, 2*k-1)) % (s+1) == 0)
            cases += 1
    bad = None
    for s in range(1, 7):
        k = lcm(*range(1, 2*s+1))
        M = k + s
        check(comb(2*M, M) % comb(M+s, s) == 0, k, s)
        if comb(2*M-1, k) % comb(k+s, k):
            bad = s, k
    check(bad is not None)
    print(f"PASS {cases} central identities, 6 lcm lengths up to {k}")
    print("Rejected shift m=k+2s-1 at s,k =", bad)


def phases():
    count = 0
    for b in [Fraction(i, 7) for i in range(7, 42)] + [Fraction(10**6)]:
        for j in range(-128, 129):
            z = Fraction(j, 64)
            x = Fraction(1 if 0 < (z + Fraction(1, 8)) % 1 <= Fraction(3, 4)
                         else 3, 8) / b
            y = (b*x + z) % 1
            check(0 < y < 1-x and x >= 1/(8*b), b, z)
            check(x + (1 - 1/(16*b)) > 1)
            count += 1
    print(f"PASS {count} rational phase tests including boundary shifts")


def relations():
    count = 0
    ps = primes(128)
    for k in range(2, 15):
        for n in range(17):
            for m in range(n+k, n+2*k+9):
                if block(m, k) % block(n, k):
                    continue
                for a, b in [(1, 1), (2, 1), (3, 2), (5, 3), (2, 5)]:
                    W = max(abs(b*(m+1)-a*(n+k)), abs(b*(m+k)-a*(n+1)))
                    unmatched = [n+i for i in range(1, k+1)
                                 if not any(a*(n+i) == b*(m+j)
                                            for j in range(1, k+1))]
                    check(len(unmatched) >= (k-1)/2)
                    rest = prod(unmatched)
                    for p in ps:
                        if p <= W:
                            rest //= p**vp(rest, p)
                    check(rest == 1, n, k, m, a, b, W)
                    count += 1
    print(f"PASS {count} linear-relation checks")


if __name__ == "__main__":
    grid()
    central()
    phases()
    relations()
