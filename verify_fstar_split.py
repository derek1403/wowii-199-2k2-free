"""Section 6 certificate. Lemma 6.2 excludes the equality case."""
import sys


def scan(c):
    for k in range(c + 4, c*c + 1):
        a = k - 2*c
        lo = max(1, -a, (a + 1)//2)
        if a >= 0:
            lo = max(lo, (k - k*(c-1)//(k-c) + 1)//2)
        for s in range(lo, (k-c)//2 + 1):
            m, D = k-s, k-2*s
            if m < c+3:
                continue
            for p in range(c, D+1):
                j, e = p-c, k-p
                g, L = e-s, max(0, c-e)
                if g == 1:
                    continue
                if a >= 0 and (e < c or 4*e*j > a*a):
                    continue
                for q in range(max(1, 2*p-m), p):
                    v = p-q
                    u = g-v
                    if (c+1)*D < c*p + (c-2)*v:
                        continue
                    if c*p*g > p*k + 2*c*e*v:
                        continue
                    F = min(p-c*g + e*(2*v+u),
                            (c+1)*D + 2*v + 2*s*u - c*m,
                            (2*v+u)*j)
                    if F < 0 or (2*v+u)*(4*e*j-a*a) + 4*c*e*u > 4*L*F:
                        continue
                    yield k, m, p, q, v, u


if __name__ == "__main__":
    last = int(sys.argv[1]) if len(sys.argv) > 1 else 31
    if last < 31:
        raise SystemExit("The proof requires all c from 3 through 31")
    total = exceptional = 0
    for c in range(3, last+1):
        for k, m, p, q, v, u in scan(c):
            total += 1
            if p == c and u == 0:
                exceptional += 1
            else:
                raise SystemExit(
                    f"Survivor: {c=} {k=} {m=} {p=} {q=} {v=} {u=}")
    print(f"3 <= c <= {last}: {total} before the exceptional case, "
          f"{exceptional} excluded by Lemma 6.2 (Section 6), 0 survivors")
